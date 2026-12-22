/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.EllipticPDE.DirichletExistence
import PaperLib.Analysis.EllipticPDE.NonDivergence
import PaperLib.Analysis.EllipticPDE.RegularDomains
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.WeakInteriorLp
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.LocalRepresentative
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.MetricSpace.Holder

/-!
# Interior `C^{1,α}` Regularity for Distributional Solutions of Poisson's Equation

This module establishes interior `C^{1,α}` a priori estimates and `C¹` regularity on Euclidean
balls for continuous distributional solutions of `-Δu = F` with bounded measurable right-hand
side `F`.

Given `u ∈ C⁰(B(x₀, R))` and `F ∈ L¹_loc(B(x₀, R))` satisfying `∫ Δφ · u = -∫ φ · F` for all
test functions `φ ∈ 𝓓(B(x₀, R), ℝ)` and boundedness `|u| ≤ Mu`, `|F| ≤ MF` on `B(x₀, R)`:

1. Solve the homogeneous Dirichlet problem `Δw = -F` in `W^{2,p}(B(x₀, R))` for `p = n + 1 > n`
   via `TauCeti.PDE.DirichletW2p.calderonZygmund_dirichlet_w2p_existsUnique_volume`.
2. Extract `C^{1,α}` bounds (`α = 1 / (n + 1)`) for the classical representative `w_cl` of `w` via
   coordinatewise `W^{1,p}` Morrey embedding (`TauCeti.W1p.exists_dist_preciseRepresentative_le`)
   and `TauCeti.HasWeakFDerivOn.exists_contDiffOn_one_ae_eq`.
3. By subtraction, `h = u - w_cl` is continuous and weakly harmonic on `B(x₀, R)`, hence harmonic
   by Weyl's lemma (`TauCeti.WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq`). Applying interior
   `L¹` harmonic bounds to `h` and `fderiv ℝ h` yields uniform `C²` (hence Lipschitz and
   `C^{1,α}`) control on `closedBall x₀ r` (`0 < r < R`).

## Main declarations

* `EllipticPDE.exists_c1r_of_distributional_laplacian_ball`: interior `C¹` regularity and uniform
  `C^{1, (n+1)⁻¹}` gradient estimate on concentric inner closed balls for distributional
  solutions of `-Δu = F`.
* `EllipticPDE.exists_c1r_of_energy_laplacian_ball`: the corresponding statement for `C¹` weak
  solutions in energy/gradient form `∫ ⟨∇u, ∇φ⟩ = ∫ F φ`.
* `EllipticPDE.c1r_harmonic_witness_ball`: non-vacuity witness on a coordinate harmonic function.

## References

* Wenguo Liang, Zhengce Zhang, *Gradient estimates and Liouville-type theorems for the
  semilinear elliptic equation involving the nonlinear gradient source*, arXiv:2609.13738 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ENNReal Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TopologicalSpace
open TauCeti TauCeti.MeasureTheory TauCeti.PDE TauCeti.PDE.DirichletW2p
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace EllipticPDE

section C1AlphaBall

private lemma nonneg_of_forall_ball_abs_le {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {R M : ℝ}
    (hR : 0 < R) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ x ∈ ball x₀ R, |f x| ≤ M) :
    0 ≤ M :=
  (abs_nonneg (f x₀)).trans (hf x₀ (mem_ball_self hR))

private lemma strongNonDivergenceOp_one_zero_zero_eq_trace {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (w : Wkp volume Omega p 2) (x : EuclideanSpace ℝ (Fin n)) :
    strongNonDivergenceOp (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 w x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (Wkp.iteratedGradient 1 w x) := by
  rw [strongNonDivergenceOp_apply, Pi.zero_apply, Pi.zero_apply, inner_zero_left, zero_mul,
    add_zero, add_zero, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j *
      ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
      ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ := by
    refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans ?_
    · simp [hji.symm]
    · simp
  rw [hrow, EuclideanSpace.basisFun_apply, real_inner_comm]
  rfl

private lemma setIntegral_norm_subset_le_mul_norm {E G : Type*} [MeasurableSpace E]
    {μ : Measure E} {B S : Set E} (hSB : S ⊆ B) [IsFiniteMeasure (μ.restrict B)]
    [NormedAddCommGroup G] {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp G p (μ.restrict B)) :
    ∫ z in S, ‖f z‖ ∂μ ≤ (μ.real B) ^ (1 - 1 / p.toReal) * ‖f‖ := by
  have hint_mono : ∫ z in S, ‖f z‖ ∂μ ≤ ∫ z in B, ‖f z‖ ∂μ :=
    setIntegral_mono_set ((Lp.memLp f).integrable Fact.out).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ hz ↦ hSB hz)
  have hl1 : ∫ z in B, ‖f z‖ ∂μ ≤
      ((μ.restrict B) Set.univ ^ (1 - 1 / p.toReal)).toReal * ‖f‖ := by
    simpa [Measure.restrict_apply_univ] using Lp.integral_norm_le_mul_norm f
  have hpow : ((μ.restrict B Set.univ) ^ (1 - 1 / p.toReal)).toReal =
      (μ.real B) ^ (1 - 1 / p.toReal) := by
    rw [Measure.restrict_apply_univ, ← ENNReal.toReal_rpow, measureReal_def]
  exact hint_mono.trans (hl1.trans_eq (by rw [hpow]))

private lemma solve_wkp2_poisson_ball {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ R, isOpen_ball⟩
    let p : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)
    have : Fact (1 ≤ p) :=
      ⟨by rw [show p = ((n + 1 : ℕ) : ℝ≥0∞) from rfl]; exact Nat.one_le_cast.2 (Nat.succ_pos n)⟩
    ∃ C_cz : ℝ, 0 < C_cz ∧
      ∀ (F : EuclideanSpace ℝ (Fin n) → ℝ) (MF : ℝ),
        LocallyIntegrableOn F (ball x₀ R) volume →
        (∀ x ∈ ball x₀ R, |F x| ≤ MF) →
        ∃ w : Wkp volume B p 2,
          ‖w‖ ≤ C_cz * ((volume.real (ball x₀ R)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) * MF) ∧
          ∀ φ : 𝓓(B, ℝ),
            ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * Wkp.value 2 w x =
              -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * F x := by
  intro B p hpFact
  have hp_lt : (1 : ℝ≥0∞) < p := by
    rw [show p = ((n + 1 : ℕ) : ℝ≥0∞) from rfl, ← Nat.cast_one]
    exact (Nat.cast_lt (α := ℝ≥0∞)).2 (by omega)
  have hp_top : p ≠ ⊤ := ENNReal.natCast_ne_top (n + 1)
  obtain ⟨C_cz, hC_cz, hCZ⟩ := calderonZygmund_dirichlet_w2p_existsUnique_volume hn hp_lt hp_top
    (Omega := B) (isC11Domain_ball hn x₀ hR) (a := fun _ ↦ 1) (b := 0) (c := 0) (lam := 1)
    (Lam := 1) (β := 0) (γ := 0) continuousOn_const (uniformlyEllipticOn_const_one_one _)
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
    (Eventually.of_forall fun _ ↦ le_rfl)
  refine ⟨C_cz, hC_cz, fun F MF hFloc hFbdd ↦ ?_⟩
  have hMF0 : 0 ≤ MF := nonneg_of_forall_ball_abs_le hR hFbdd
  have hfin : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hFlp : MemLp (fun x ↦ -F x) p (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine MemLp.of_bound hFloc.aestronglyMeasurable.neg MF ?_
    change ∀ᵐ x ∂volume.restrict (ball x₀ R), ‖-F x‖ ≤ MF
    rw [ae_restrict_iff' measurableSet_ball]
    exact Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_neg]
      exact hFbdd x hx
  let fLp : Lp ℝ p (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) :=
    hFlp.toLp (fun x ↦ -F x)
  obtain ⟨w, ⟨hw0, hweq⟩, -⟩ := (hCZ fLp).1
  have hw_le : ‖w‖ ≤ C_cz * ‖fLp‖ := (hCZ fLp).2 w hw0 hweq
  have hnorm_fLp : ‖fLp‖ ≤
      (measureUnivNNReal (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) : ℝ) ^ p.toReal⁻¹ *
        MF := by
    simpa using Lp.norm_le_of_ae_bound hMF0 (by
      filter_upwards [hFlp.coeFn_toLp, ae_restrict_mem measurableSet_ball] with x hx hxb
      rw [hx, Real.norm_eq_abs, abs_neg]
      exact hFbdd x hxb)
  have hmeas_univ :
      (measureUnivNNReal (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) : ℝ) =
        volume.real (ball x₀ R) := by
    rw [← ENNReal.coe_toReal, coe_measureUnivNNReal, Measure.restrict_apply_univ,
      ← measureReal_def]
    rfl
  have hptoReal : p.toReal⁻¹ = ((n + 1 : ℕ) : ℝ)⁻¹ := by simp only [p, ENNReal.toReal_natCast]
  refine ⟨w, hw_le.trans ?_, fun φ ↦ ?_⟩
  · rw [hmeas_univ, hptoReal] at hnorm_fLp
    exact mul_le_mul_of_nonneg_left hnorm_fLp hC_cz.le
  · have htrace :
        (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (Wkp.iteratedGradient 1 w x))
        =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))] fun x ↦ -F x := by
      filter_upwards [hweq, hFlp.coeFn_toLp] with x hx1 hx2
      rw [← strongNonDivergenceOp_one_zero_zero_eq_trace, hx1, hx2]
    have hlap := (Wkp.forall_integral_laplacian_smul_value_eq_iff w hFloc.neg).2 htrace φ
    simp only [smul_eq_mul] at hlap ⊢
    rw [hlap, ← integral_neg]
    congr 1 with x
    simp [mul_neg]

private lemma morrey_dist_le_ball {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {r R C_m : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hC_m : 0 ≤ C_m)
    (hMor : ∀ {B : Opens (EuclideanSpace ℝ (Fin n))} (v : W1p volume B p)
      {x y : EuclideanSpace ℝ (Fin n)}, closedBall x (2 * dist x y) ⊆ (B : Set _) →
      dist (preciseRepresentative volume (W1p.value v) x)
        (preciseRepresentative volume (W1p.value v) y) ≤
        C_m * (eLpNorm (W1p.gradient v) p (volume.restrict (ball x (2 * dist x y)))).toReal *
          dist x y ^ (((1 : ℝ≥0∞) - finrank ℝ (EuclideanSpace ℝ (Fin n)) / p).toNNReal : ℝ))
    (v : W1p volume (⟨ball x₀ R, isOpen_ball⟩ : Opens _) p) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closedBall x₀ r) (hxy : 2 * dist x y < R - r) :
    dist (preciseRepresentative volume (W1p.value v) x)
      (preciseRepresentative volume (W1p.value v) y) ≤
      C_m * ‖W1p.gradient v‖ *
        dist x y ^ (((1 : ℝ≥0∞) - finrank ℝ (EuclideanSpace ℝ (Fin n)) / p).toNNReal : ℝ) := by
  have hcb_sub : closedBall x (2 * dist x y) ⊆ ball x₀ R := fun z hz ↦ by
    have hdx : dist x x₀ ≤ r := mem_closedBall.1 hx
    have hzx : dist z x ≤ 2 * dist x y := mem_closedBall.1 hz
    rw [mem_ball]
    linarith [dist_triangle z x x₀]
  have hM0 := hMor v hcb_sub
  have heLp_mono : (eLpNorm (W1p.gradient v) p (volume.restrict (ball x (2 * dist x y)))).toReal ≤
      ‖W1p.gradient v‖ := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne
      (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_closedBall.trans hcb_sub) le_rfl))
  calc dist (preciseRepresentative volume (W1p.value v) x)
        (preciseRepresentative volume (W1p.value v) y)
      ≤ C_m * (eLpNorm (W1p.gradient v) p (volume.restrict (ball x (2 * dist x y)))).toReal *
          dist x y ^ (((1 : ℝ≥0∞) - finrank ℝ _ / p).toNNReal : ℝ) := hM0
    _ ≤ C_m * ‖W1p.gradient v‖ *
          dist x y ^ (((1 : ℝ≥0∞) - finrank ℝ _ / p).toNNReal : ℝ) := by
        gcongr

private lemma harmonic_c1r_of_weaklyHarmonic_ball {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
      ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn h (ball x₀ R) →
        WeaklyHarmonicOn volume (⟨ball x₀ R, isOpen_ball⟩ : Opens _) h →
        IntegrableOn h (ball x₀ R) volume →
        ContDiffOn ℝ 2 h (ball x₀ R) ∧
          (∀ x ∈ closedBall x₀ r, ‖fderiv ℝ h x‖ ≤ L * ∫ z in ball x₀ R, ‖h z‖) ∧
          HolderOnWith ((L + 2 * K) * ∫ z in ball x₀ R, ‖h z‖).toNNReal α
            (fderiv ℝ h) (closedBall x₀ r) := by
  let E := EuclideanSpace ℝ (Fin n)
  let B : Opens E := ⟨ball x₀ R, isOpen_ball⟩
  let r₁ : ℝ := (r + R) / 2
  have hrr₁ : r < r₁ := by dsimp [r₁]; linarith
  have hr₁R : r₁ < R := by dsimp [r₁]; linarith
  have hr₁_pos : 0 < r₁ := hr.trans hrr₁
  obtain ⟨C_h1, hH1⟩ :=
    WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq_norm_and_norm_fderiv_le_integral_norm
      (μ := volume) (Ω := B) (F := ℝ) x₀ hr₁R (by simp [B])
  obtain ⟨C_h2, hH2⟩ :=
    WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq_norm_and_norm_fderiv_le_integral_norm
      (μ := volume) (Ω := B) (F := E →L[ℝ] ℝ) x₀ hrr₁ (by simp [B, ball_subset_ball hr₁R.le])
  let V_r1 : ℝ := volume.real (ball x₀ r₁)
  let L : ℝ := (C_h2 : ℝ) * V_r1 * (C_h1 : ℝ)
  refine ⟨(C_h1 : ℝ), L, C_h1.coe_nonneg, by positivity, fun {h} hh_cont hh_weak hh_int ↦ ?_⟩
  have hI_nn : 0 ≤ ∫ z in ball x₀ R, ‖h z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨hv_har, hhv_har, hh_hv, hv_bnd⟩ := hH1 hh_weak hh_int
  have hh_eq_hv : EqOn h hv_har (ball x₀ R) :=
    Measure.eqOn_open_of_ae_eq hh_hv isOpen_ball hh_cont hhv_har.contDiffOn.continuousOn
  have hh_har : HarmonicOnNhd h (ball x₀ R) := fun x hx ↦
    (harmonicAt_congr_nhds (eventually_of_mem (isOpen_ball.mem_nhds hx) hh_eq_hv)).2
      (hhv_har x hx)
  have hh_cd2 : ContDiffOn ℝ 2 h (ball x₀ R) := hh_har.contDiffOn.of_le (by simp)
  have hDf_weak : WeaklyHarmonicOn volume B (fderiv ℝ h) :=
    (hasWeakFDerivOn_of_differentiableOn
      ((hh_cd2.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).locallyIntegrableOn
        measurableSet_ball)
      (fun x hx ↦ (hh_cd2.differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds hx))).weaklyHarmonicOn hh_weak
  have hDf_int : IntegrableOn (fderiv ℝ h) (ball x₀ r₁) volume :=
    (((hh_cd2.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono
      (closedBall_subset_ball hr₁R)).integrableOn_compact
      (isCompact_closedBall x₀ r₁)).mono_set ball_subset_closedBall
  obtain ⟨V_har, hV_har, hDf_V, hDf_bnd⟩ := hH2 hDf_weak hDf_int
  have hDf_eq_V : EqOn (fderiv ℝ h) V_har (ball x₀ R) :=
    Measure.eqOn_open_of_ae_eq hDf_V isOpen_ball
      (hh_cd2.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num))
      hV_har.contDiffOn.continuousOn
  have hV_ball :
      (∫ z in ball x₀ r₁, ‖fderiv ℝ h z‖) ≤ V_r1 * ((C_h1 : ℝ) * ∫ z in ball x₀ R, ‖h z‖) := by
    have hb : ∀ z ∈ ball x₀ r₁, ‖fderiv ℝ h z‖ ≤ (C_h1 : ℝ) * ∫ w in ball x₀ R, ‖h w‖ := by
      intro z hz
      have heq : fderiv ℝ h z = fderiv ℝ hv_har z :=
        Filter.EventuallyEq.fderiv_eq
          (eventually_of_mem (isOpen_ball.mem_nhds (ball_subset_ball hr₁R.le hz)) hh_eq_hv)
      rw [heq]
      exact (hv_bnd z (ball_subset_closedBall hz)).2
    calc ∫ z in ball x₀ r₁, ‖fderiv ℝ h z‖
        ≤ ∫ _ in ball x₀ r₁, ((C_h1 : ℝ) * ∫ w in ball x₀ R, ‖h w‖) :=
          setIntegral_mono_ae_restrict hDf_int.norm
            (integrableOn_const (hs := measure_ball_lt_top.ne))
            ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hb))
      _ = V_r1 * ((C_h1 : ℝ) * ∫ w in ball x₀ R, ‖h w‖) := by simp [smul_eq_mul, V_r1]
  have hDf_sup : ∀ x ∈ closedBall x₀ r, ‖fderiv ℝ h x‖ ≤ L * ∫ z in ball x₀ R, ‖h z‖ := by
    intro x hx
    rw [congrArg norm (hDf_eq_V (closedBall_subset_ball hrR hx))]
    calc ‖V_har x‖ ≤ (C_h2 : ℝ) * ∫ z in ball x₀ r₁, ‖fderiv ℝ h z‖ := (hDf_bnd x hx).1
      _ ≤ (C_h2 : ℝ) * (V_r1 * ((C_h1 : ℝ) * ∫ z in ball x₀ R, ‖h z‖)) := by gcongr
      _ = L * ∫ z in ball x₀ R, ‖h z‖ := by dsimp [L]; ring
  have hh_sup : ∀ x ∈ closedBall x₀ r,
      ‖fderiv ℝ h x‖ ≤ (C_h1 : ℝ) * ∫ z in ball x₀ R, ‖h z‖ := by
    intro x hx
    have hcz : x ∈ closedBall x₀ r₁ := closedBall_subset_closedBall hrr₁.le hx
    have heq : fderiv ℝ h x = fderiv ℝ hv_har x :=
      Filter.EventuallyEq.fderiv_eq
        (eventually_of_mem (isOpen_ball.mem_nhds (closedBall_subset_ball hr₁R hcz)) hh_eq_hv)
    rw [heq]
    exact (hv_bnd x hcz).2
  have hh_lip :
      LipschitzOnWith (L * ∫ z in ball x₀ R, ‖h z‖).toNNReal (fderiv ℝ h) (closedBall x₀ r) :=
    LipschitzOnWith.of_dist_le' fun x hx y hy ↦ by
      rw [dist_comm, dist_eq_norm, dist_comm x y, dist_eq_norm]
      exact (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ ((hh_cd2.fderiv_of_isOpen isOpen_ball (m := 1) le_rfl).differentiableOn
          one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hrR hz)))
        (fun z hz ↦ by
          have heqv : fderiv ℝ h =ᶠ[𝓝 z] V_har :=
            eventually_of_mem (isOpen_ball.mem_nhds (closedBall_subset_ball hrR hz)) hDf_eq_V
          rw [heqv.fderiv_eq]
          calc ‖fderiv ℝ V_har z‖ ≤ (C_h2 : ℝ) * ∫ w in ball x₀ r₁, ‖fderiv ℝ h w‖ :=
                (hDf_bnd z hz).2
            _ ≤ (C_h2 : ℝ) * (V_r1 * ((C_h1 : ℝ) * ∫ w in ball x₀ R, ‖h w‖)) := by gcongr
            _ = L * ∫ w in ball x₀ R, ‖h w‖ := by dsimp [L]; ring) hx hy
  have hh_hol :
      HolderOnWith ((L + 2 * (C_h1 : ℝ)) * ∫ z in ball x₀ R, ‖h z‖).toNNReal α
        (fderiv ℝ h) (closedBall x₀ r) := by
    have hH := hh_lip.holderOnWith_of_norm_le
      (M := ((C_h1 : ℝ) * ∫ z in ball x₀ R, ‖h z‖).toNNReal) (fun x hx ↦ by
        rw [Real.coe_toNNReal _ (by positivity)]
        exact hh_sup x hx) hα1
    refine hH.mono_const ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    linarith
  exact ⟨hh_cd2, hDf_sup, hh_hol⟩

/-- **Interior `C^{1,α}` regularity and quantitative gradient estimate for distributional solutions
of Poisson's equation on balls.** Let `n ≥ 1`, `x₀ ∈ ℝⁿ`, and `0 < r < R`. Then there exists a
constant `C > 0`, depending only on `(n, x₀, r, R)`, such that for every `u ∈ C⁰(B(x₀, R))` and
`F ∈ L¹_loc(B(x₀, R))` satisfying `|u| ≤ Mu` and `|F| ≤ MF` on `B(x₀, R)` and the distributional
equation `∫ Δφ · u = -∫ φ · F` for all test functions `φ ∈ 𝓓(B(x₀, R), ℝ)`:

1. `u` is `C¹` on `B(x₀, R)`;
2. `fderiv ℝ u` is `α`-Hölder on `closedBall x₀ r` with `α = 1 / (n + 1)` and constant
   `C * (Mu + MF)`; and
3. `‖fderiv ℝ u x‖ ≤ C * (Mu + MF)` for every `x ∈ closedBall x₀ r`. -/
theorem exists_c1r_of_distributional_laplacian_ball {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ (C : ℝ) (α : ℝ≥0), 0 < C ∧ 0 < α ∧ α < 1 ∧
      ∀ {u F : EuclideanSpace ℝ (Fin n) → ℝ} {Mu MF : ℝ},
        ContinuousOn u (ball x₀ R) →
        LocallyIntegrableOn F (ball x₀ R) volume →
        (∀ x ∈ ball x₀ R, |u x| ≤ Mu) →
        (∀ x ∈ ball x₀ R, |F x| ≤ MF) →
        (∀ φ : 𝓓((⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
          ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x =
            -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * F x) →
        ContDiffOn ℝ 1 u (ball x₀ R) ∧
          HolderOnWith (C * (Mu + MF)).toNNReal α (fderiv ℝ u) (closedBall x₀ r) ∧
          ∀ x ∈ closedBall x₀ r, ‖fderiv ℝ u x‖ ≤ C * (Mu + MF) := by
  let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ R, isOpen_ball⟩
  set p : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)
  set α : ℝ≥0 := ((1 : ℝ≥0∞) - finrank ℝ (EuclideanSpace ℝ (Fin n)) / p).toNNReal
  have hR : 0 < R := hr.trans hrR
  have hp1 : (1 : ℝ≥0∞) ≤ p := by
    rw [show p = ((n + 1 : ℕ) : ℝ≥0∞) from rfl]
    exact Nat.one_le_cast.2 (Nat.succ_pos n)
  have hpFact : Fact (1 ≤ p) := ⟨hp1⟩
  have hp_dim : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞) < p := by
    rw [finrank_euclideanSpace_fin, show p = ((n + 1 : ℕ) : ℝ≥0∞) from rfl]
    exact (Nat.cast_lt (α := ℝ≥0∞)).2 (Nat.lt_succ_self n)
  have hα_pos : 0 < α := ENNReal.toNNReal_one_sub_div_pos hp_dim
  have hα_lt : α < 1 := by
    have hdiv_pos : (0 : ℝ≥0∞) < finrank ℝ (EuclideanSpace ℝ (Fin n)) / p := by
      rw [finrank_euclideanSpace_fin]
      exact ENNReal.div_pos (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top (n + 1))
    have hsub_lt : (1 : ℝ≥0∞) - finrank ℝ (EuclideanSpace ℝ (Fin n)) / p < 1 :=
      ENNReal.sub_lt_self one_ne_top one_ne_zero hdiv_pos.ne'
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (lt_trans hsub_lt ENNReal.one_lt_top).ne]
    simpa using hsub_lt
  obtain ⟨C_cz, hC_cz, hSolve⟩ := solve_wkp2_poisson_ball hn x₀ hR
  obtain ⟨C_m, hC_m, hMor⟩ :=
    W1p.exists_dist_preciseRepresentative_le (mu := volume) (E := EuclideanSpace ℝ (Fin n)) hp_dim
  obtain ⟨C_h, L_h, hCh_nn, hLh_nn, hHarm⟩ :=
    harmonic_c1r_of_weaklyHarmonic_ball x₀ hr hrR hα_lt.le
  let δ : ℝ := (R - r) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set V_B : ℝ := volume.real (ball x₀ R)
  have hVB_pos : 0 < V_B := ENNReal.toReal_pos (measure_ball_pos volume x₀ hR).ne'
    measure_ball_lt_top.ne
  set V_δ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) δ)
  have hVδ_pos : 0 < V_δ := ENNReal.toReal_pos (measure_ball_pos volume 0 hδ).ne'
    measure_ball_lt_top.ne
  set V_p : ℝ := V_B ^ (1 - 1 / p.toReal)
  have hVp_pos : 0 < V_p := Real.rpow_pos_of_pos hVB_pos _
  set K_w : ℝ := C_cz * (V_B ^ (((n + 1 : ℕ) : ℝ)⁻¹) + 1)
  have hKw_pos : 0 < K_w := by positivity
  set C_pt : ℝ := C_m * δ ^ (α : ℝ) + V_δ⁻¹ * V_p
  have hCpt_pos : 0 < C_pt := by positivity
  set C_hol : ℝ := C_m + 2 * C_pt * δ ^ (-(α : ℝ))
  set M_vol : ℝ := V_B + V_p * K_w
  set C_total : ℝ := (n : ℝ) * C_pt * K_w + L_h * M_vol +
    ((n : ℝ) * C_hol * K_w + (L_h + 2 * C_h) * M_vol) + 1
  refine ⟨C_total, α, by positivity, hα_pos, hα_lt, fun {u F Mu MF}
      hu_cont hFloc hu_bdd hF_bdd hu_eq ↦ ?_⟩
  have hMu0 : 0 ≤ Mu := nonneg_of_forall_ball_abs_le hR hu_bdd
  have hMF0 : 0 ≤ MF := nonneg_of_forall_ball_abs_le hR hF_bdd
  have hBfin : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  -- Step 1: Solve `Δw = -F` in `W^{2,p}(B)` with `‖w‖ ≤ K_w * MF`.
  obtain ⟨w, hw_norm, hw_eq⟩ := hSolve F MF hFloc hF_bdd
  have hw_norm' : ‖w‖ ≤ K_w * MF := by
    refine hw_norm.trans ?_
    have hpow : V_B ^ (((n + 1 : ℕ) : ℝ)⁻¹) ≤ V_B ^ (((n + 1 : ℕ) : ℝ)⁻¹) + 1 := by linarith
    dsimp [K_w, V_B]
    nlinarith [mul_le_mul_of_nonneg_left hpow hC_cz.le, hMF0]
  -- Step 2: Decompose weak gradient `G` of `w` into `n` scalar `W^{1,p}` coordinates.
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let w₁ : W1p volume B p := Wkp.lowerOrder 1 w
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := W1p.gradient w₁
  let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Wkp.iteratedGradient 1 w
  have hw_fderiv : HasWeakFDerivOn volume B (Wkp.value 2 w) (fun x ↦ innerSL ℝ (G x)) := by
    have h0 := Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 w)
    rwa [← Wkp.value_succ, Wkp.iteratedGradient_zero] at h0
  have hG_fderiv : HasWeakFDerivOn volume B G H := by
    have h0 := Wkp.hasWeakFDerivOn_iteratedGradient 0 w
    rwa [Wkp.iteratedGradient_zero] at h0
  have hG_norm : ‖W1p.gradient w₁‖ ≤ ‖w‖ :=
    (W1p.norm_gradient_le w₁).trans (Wkp.norm_lowerOrder_le 1 w)
  have hH_norm : ‖Wkp.iteratedGradient 1 w‖ ≤ ‖w‖ := Wkp.norm_iteratedGradient_le 1 w
  have hcoord : ∀ i : Fin n, ∃ wi : W1p volume B p,
      W1p.value wi =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))] (fun x ↦ ⟪b i, G x⟫_ℝ) ∧
      ‖W1p.value wi‖ ≤ ‖w‖ ∧ ‖W1p.gradient wi‖ ≤ ‖w‖ := by
    intro i
    let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (b i)
    have hℓ_norm : ‖ℓ‖ ≤ 1 := by simp [ℓ, innerSL_apply_norm]
    have hmem_v : MemLp (fun x ↦ ℓ (G x)) p (volume.restrict (B : Set _)) :=
      (Lp.memLp (W1p.gradient w₁)).of_le_mul (c := 1) (ℓ.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _)) (Eventually.of_forall fun x ↦ by
          rw [one_mul]
          exact (ℓ.le_opNorm (G x)).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ_norm))
    have hmem_D : MemLp (fun x ↦ ℓ.comp (H x)) p (volume.restrict (B : Set _)) :=
      (Lp.memLp (Wkp.iteratedGradient 1 w)).of_le_mul (c := 1)
        ((ContinuousLinearMap.compL ℝ _ _ ℝ ℓ).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _))
        (Eventually.of_forall fun x ↦ by
          rw [one_mul]
          exact (ℓ.opNorm_comp_le (H x)).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ_norm))
    obtain ⟨wi, hwi_v, hwi_g⟩ :=
      W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hmem_v hmem_D (hG_fderiv.clm_comp ℓ)
    have hnorm_v : ‖W1p.value wi‖ ≤ ‖w‖ := by
      have h1 : ‖W1p.value wi‖ ≤ ‖W1p.gradient w₁‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne
          (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
        filter_upwards [hwi_v] with x hx
        rw [hx]
        exact (ℓ.le_opNorm (G x)).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ_norm)
      exact h1.trans hG_norm
    have hnorm_g : ‖W1p.gradient wi‖ ≤ ‖w‖ := by
      have h1 : ‖W1p.gradient wi‖ ≤ ‖Wkp.iteratedGradient 1 w‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne
          (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
        filter_upwards [hwi_g] with x hx
        rw [hx, LinearIsometryEquiv.norm_map]
        exact (ℓ.opNorm_comp_le (H x)).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ_norm)
      exact h1.trans hH_norm
    exact ⟨wi, by simpa [ℓ, innerSL_apply_apply] using hwi_v, hnorm_v, hnorm_g⟩
  choose wi hwi_v hwi_nv hwi_ng using hcoord
  let gi : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i ↦ preciseRepresentative volume (W1p.value (wi i))
  -- Step 3: Pointwise and `α`-Hölder estimates on `gi` over `closedBall x₀ r`.
  have hgi_pt :
      ∀ i (x : EuclideanSpace ℝ (Fin n)), x ∈ closedBall x₀ r → ‖gi i x‖ ≤ C_pt * ‖w‖ := by
    intro i x hx
    have hball_sub : ball x δ ⊆ (B : Set (EuclideanSpace ℝ (Fin n))) := fun z hz ↦ by
      rw [mem_ball] at hz
      have hdx : dist x x₀ ≤ r := mem_closedBall.1 hx
      dsimp [δ] at hz
      change z ∈ ball x₀ R
      rw [mem_ball]
      linarith [dist_triangle z x x₀]
    have hdist_mor : ∀ y ∈ ball x δ, dist (gi i x) (gi i y) ≤ C_m * δ ^ (α : ℝ) * ‖w‖ := by
      intro y hy
      have hyx : dist x y < δ := by simpa [dist_comm] using mem_ball.1 hy
      have hxy2 : 2 * dist x y < R - r := by dsimp [δ] at hyx; linarith
      have hM := morrey_dist_le_ball hC_m.le hMor (wi i) hx hxy2
      have hM1 : dist (gi i x) (gi i y) ≤ C_m * ‖w‖ * dist x y ^ (α : ℝ) :=
        hM.trans (by gcongr; exact hwi_ng i)
      have hrpow_le : dist x y ^ (α : ℝ) ≤ δ ^ (α : ℝ) :=
        Real.rpow_le_rpow dist_nonneg hyx.le α.coe_nonneg
      calc dist (gi i x) (gi i y) ≤ C_m * ‖w‖ * dist x y ^ (α : ℝ) := hM1
        _ ≤ C_m * ‖w‖ * δ ^ (α : ℝ) := by gcongr
        _ = C_m * δ ^ (α : ℝ) * ‖w‖ := by ring
    have hL1_wi : ∫ y in ball x δ, ‖W1p.value (wi i) y‖ ≤ V_p * ‖w‖ :=
      (setIntegral_norm_subset_le_mul_norm hball_sub (W1p.value (wi i))).trans
        (mul_le_mul_of_nonneg_left (hwi_nv i) hVp_pos.le)
    have hball_vol : volume.real (ball x δ) = V_δ := Measure.addHaar_real_ball_center volume x δ
    have hgi_ae : gi i =ᵐ[volume.restrict (ball x δ)] W1p.value (wi i) :=
      ae_restrict_of_ae_restrict_of_subset hball_sub (W1p.ae_eq_preciseRepresentative (wi i)).symm
    have hmono : ∫ _ in ball x δ, ‖gi i x‖ ≤
        ∫ y in ball x δ, (C_m * δ ^ (α : ℝ) * ‖w‖ + ‖W1p.value (wi i) y‖) := by
      refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ball_lt_top.ne))
        ((integrableOn_const (hs := measure_ball_lt_top.ne)).add
          (((Lp.memLp (W1p.value (wi i))).integrable Fact.out).norm.mono_measure
            (Measure.restrict_mono hball_sub le_rfl))) ?_
      filter_upwards [hgi_ae, ae_restrict_mem measurableSet_ball] with y hy hyb
      have h1 : ‖gi i x‖ ≤ dist (gi i x) (gi i y) + ‖gi i y‖ := by
        rw [dist_eq_norm]
        exact norm_le_norm_sub_add (gi i x) (gi i y)
      have h2 := hdist_mor y hyb
      rw [hy] at h1 h2
      linarith [h1, h2]
    rw [setIntegral_const, smul_eq_mul,
      integral_add (integrableOn_const (hs := measure_ball_lt_top.ne))
        (((Lp.memLp _).integrable Fact.out).norm.mono_measure
          (Measure.restrict_mono hball_sub le_rfl)),
      setIntegral_const, smul_eq_mul, hball_vol] at hmono
    calc ‖gi i x‖ = V_δ⁻¹ * (V_δ * ‖gi i x‖) := by field_simp [hVδ_pos.ne']
      _ ≤ V_δ⁻¹ * (V_δ * (C_m * δ ^ (α : ℝ) * ‖w‖) + V_p * ‖w‖) := by gcongr; linarith
      _ = C_pt * ‖w‖ := by dsimp [C_pt]; field_simp [hVδ_pos.ne']
  have hgi_holder : ∀ i, HolderOnWith (C_hol * ‖w‖).toNNReal α (gi i) (closedBall x₀ r) := by
    intro i
    have hδnn : (0 : ℝ≥0) < δ.toNNReal := Real.toNNReal_pos.2 hδ
    have hloc : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r,
        dist x y < (δ.toNNReal : ℝ) →
        dist (gi i x) (gi i y) ≤ ((C_m * ‖w‖).toNNReal : ℝ) * dist x y ^ (α : ℝ) := by
      intro x hx y hy hxy
      have hxy' : dist x y < δ := by simpa [Real.coe_toNNReal _ hδ.le] using hxy
      have hxy2 : 2 * dist x y < R - r := by dsimp [δ] at hxy'; linarith
      have hM := morrey_dist_le_ball hC_m.le hMor (wi i) hx hxy2
      rw [Real.coe_toNNReal _ (by positivity)]
      exact hM.trans (by gcongr; exact hwi_ng i)
    have hdiam : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r,
        dist (gi i x) (gi i y) ≤ ((2 * C_pt * ‖w‖).toNNReal : ℝ) := fun x hx y hy ↦ by
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hgi_pt i x hx, hgi_pt i y hy])
    refine (HolderOnWith.of_dist_lt_of_dist_le hδnn hloc hdiam).mono_const ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_rpow,
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ hδ.le, Real.coe_toNNReal _ (by positivity)]
    dsimp [C_hol]
    linarith [mul_le_mul_of_nonneg_right
      (mul_nonneg (by positivity : 0 ≤ C_m + 2 * C_pt * δ ^ (-(α : ℝ))) (norm_nonneg w)) le_rfl]
  -- Step 4: Reassemble `G* = ∑ i, gi i • b i` and extract `C¹` representative `w_cl` of `w`.
  let Gstar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ ∑ i, gi i x • b i
  let Dstar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun x ↦ innerSL ℝ (Gstar x)
  have hGstar_cont : ContinuousOn Gstar B := by
    change ContinuousOn (fun x ↦ ∑ i ∈ Finset.univ, gi i x • b i) B
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert i s his ih =>
      simp only [Finset.sum_insert his]
      exact ((W1p.continuousOn_preciseRepresentative hp_dim (wi i)).smul continuousOn_const).add ih
  have hG_ae : G =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))] Gstar := by
    have hcoord_ae : ∀ i : Fin n,
        (fun x ↦ ⟪b i, G x⟫_ℝ) =ᵐ[volume.restrict (B : Set _)] gi i := fun i ↦
      (hwi_v i).symm.trans (W1p.ae_eq_preciseRepresentative (wi i))
    filter_upwards [(ae_all_iff).2 hcoord_ae] with x hx
    calc G x = ∑ i, ⟪b i, G x⟫_ℝ • b i := (b.sum_repr' (G x)).symm
      _ = ∑ i, gi i x • b i := Finset.sum_congr rfl fun i _ ↦ by rw [hx i]
  obtain ⟨w_cl, hw_cl_c1, hw_cl_ae, hw_cl_fderiv⟩ :=
    (hw_fderiv.congr_ae_deriv (hG_ae.mono fun x hx ↦ by
      dsimp [Dstar]; rw [hx])).exists_contDiffOn_one_ae_eq
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.comp_continuousOn hGstar_cont)
  have hw_cl_fderiv_eq : ∀ x ∈ B, fderiv ℝ w_cl x = Dstar x := fun x hx ↦
    (hw_cl_fderiv x hx).fderiv
  have hDstar_norm : ∀ x ∈ closedBall x₀ r, ‖Dstar x‖ ≤ (n : ℝ) * C_pt * ‖w‖ := fun x hx ↦ by
    rw [show ‖Dstar x‖ = ‖Gstar x‖ from innerSL_apply_norm ℝ (Gstar x)]
    calc ‖Gstar x‖ ≤ ∑ i : Fin n, ‖gi i x • b i‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, ‖gi i x‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, b.orthonormal.norm_eq_one i, mul_one]
      _ ≤ ∑ _i : Fin n, C_pt * ‖w‖ := Finset.sum_le_sum fun i _ ↦ hgi_pt i x hx
      _ = (n : ℝ) * C_pt * ‖w‖ := by simp [mul_assoc]
  have hDstar_holder :
      HolderOnWith ((n : ℝ) * C_hol * ‖w‖).toNNReal α Dstar (closedBall x₀ r) := by
    have hDstar_sum : ∀ x, Dstar x = ∑ i : Fin n, gi i x • innerSL ℝ (b i) := fun x ↦ by
      dsimp [Dstar, Gstar]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), hDstar_sum x, hDstar_sum y, dist_eq_norm,
      ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin n, (gi i x • innerSL ℝ (b i) - gi i y • innerSL ℝ (b i))‖
        ≤ ∑ i : Fin n, ‖(gi i x - gi i y) • innerSL ℝ (b i)‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by rw [sub_smul])
      _ = ∑ i : Fin n, dist (gi i x) (gi i y) := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, innerSL_apply_norm, b.orthonormal.norm_eq_one i, mul_one,
            Real.norm_eq_abs, Real.dist_eq]
      _ ≤ ∑ _i : Fin n, ((C_hol * ‖w‖).toNNReal : ℝ) * dist x y ^ (α : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (hgi_holder i).dist_le hx hy
      _ = (n : ℝ) * C_hol * ‖w‖ * dist x y ^ (α : ℝ) := by
          rw [Real.coe_toNNReal _ (by positivity)]
          simp [mul_assoc]
  -- Step 5: `h = u - w_cl` is continuous and weakly harmonic on `B`, hence `C²` with bounds!
  let h : EuclideanSpace ℝ (Fin n) → ℝ := u - w_cl
  have hh_cont : ContinuousOn h (ball x₀ R) := hu_cont.sub hw_cl_c1.continuousOn
  have hh_weak : WeaklyHarmonicOn volume B h := by
    refine weaklyHarmonicOn_iff.2 ⟨hh_cont.locallyIntegrableOn measurableSet_ball, fun φ ↦ ?_⟩
    have hint1 : Integrable (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x) volume := by
      simpa only [TestFunction.laplacianCLM_apply, smul_eq_mul] using
        (LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) 𝓓(B, ℝ) φ).integrable_smul
          (hu_cont.locallyIntegrableOn measurableSet_ball)
    have hint2 : Integrable (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * w_cl x) volume := by
      simpa only [TestFunction.laplacianCLM_apply, smul_eq_mul] using
        (LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) 𝓓(B, ℝ) φ).integrable_smul
          (hw_cl_c1.continuousOn.locallyIntegrableOn measurableSet_ball)
    have hΔw : ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * w_cl x =
        -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * F x := by
      rw [← hw_eq φ]
      refine integral_congr_ae ?_
      filter_upwards [ae_imp_of_ae_restrict hw_cl_ae] with x hx
      by_cases hxB : x ∈ (B : Set (EuclideanSpace ℝ (Fin n)))
      · rw [hx hxB]
      · have h0 : Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hsupp ↦
            hxB (φ.tsupport_subset (tsupport_laplacian_subset _ hsupp))
        simp [h0]
    simp only [h, Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub hint1 hint2, hu_eq φ, hΔw, sub_self]
  have hw_cl_L1 : ∫ z in ball x₀ R, ‖w_cl z‖ ≤ V_p * ‖w‖ := by
    have heq_int : ∫ z in ball x₀ R, ‖w_cl z‖ = ∫ z in ball x₀ R, ‖Wkp.value 2 w z‖ :=
      integral_congr_ae (hw_cl_ae.symm.mono fun _ hz ↦ congrArg norm hz)
    rw [heq_int]
    exact (setIntegral_norm_subset_le_mul_norm subset_rfl (Wkp.value 2 w)).trans
      (mul_le_mul_of_nonneg_left (Wkp.norm_value_le 2 w) hVp_pos.le)
  have hu_int : IntegrableOn u (ball x₀ R) volume :=
    (MemLp.of_bound (hu_cont.aestronglyMeasurable measurableSet_ball) Mu
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hu_bdd))).integrable le_rfl
  have hw_cl_int : IntegrableOn w_cl (ball x₀ R) volume :=
    ((Lp.memLp (Wkp.value 2 w)).integrable Fact.out).congr hw_cl_ae
  have hh_int : IntegrableOn h (ball x₀ R) volume := hu_int.sub hw_cl_int
  have hh_L1_tot : ∫ z in ball x₀ R, ‖h z‖ ≤ M_vol * (Mu + MF) := by
    have hu_L1 : ∫ z in ball x₀ R, ‖u z‖ ≤ V_B * Mu := by
      calc ∫ z in ball x₀ R, ‖u z‖ ≤ ∫ _ in ball x₀ R, Mu :=
            setIntegral_mono_ae_restrict hu_int.norm
              (integrableOn_const (hs := measure_ball_lt_top.ne))
              ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hu_bdd))
        _ = V_B * Mu := by simp [smul_eq_mul, V_B]
    have hh_L1 : ∫ z in ball x₀ R, ‖h z‖ ≤ V_B * Mu + V_p * ‖w‖ := by
      calc ∫ z in ball x₀ R, ‖h z‖ ≤ ∫ z in ball x₀ R, (‖u z‖ + ‖w_cl z‖) :=
            setIntegral_mono_ae_restrict hh_int.norm (hu_int.norm.add hw_cl_int.norm)
              (Eventually.of_forall fun z ↦ norm_sub_le (u z) (w_cl z))
        _ = (∫ z in ball x₀ R, ‖u z‖) + ∫ z in ball x₀ R, ‖w_cl z‖ :=
            integral_add hu_int.norm hw_cl_int.norm
        _ ≤ V_B * Mu + V_p * ‖w‖ := add_le_add hu_L1 hw_cl_L1
    calc ∫ z in ball x₀ R, ‖h z‖ ≤ V_B * Mu + V_p * ‖w‖ := hh_L1
      _ ≤ V_B * (Mu + MF) + V_p * (K_w * (Mu + MF)) := by
          gcongr
          · linarith
          · exact hw_norm'.trans (mul_le_mul_of_nonneg_left (by linarith) hKw_pos.le)
      _ = M_vol * (Mu + MF) := by dsimp [M_vol]; ring
  obtain ⟨hh_cd2, hh_sup, hh_holder⟩ := hHarm hh_cont hh_weak hh_int
  have hh_sup' : ∀ x ∈ closedBall x₀ r, ‖fderiv ℝ h x‖ ≤ L_h * M_vol * (Mu + MF) := by
    intro x hx
    calc ‖fderiv ℝ h x‖ ≤ L_h * ∫ z in ball x₀ R, ‖h z‖ := hh_sup x hx
      _ ≤ L_h * (M_vol * (Mu + MF)) := mul_le_mul_of_nonneg_left hh_L1_tot hLh_nn
      _ = L_h * M_vol * (Mu + MF) := by ring
  have hh_holder' :
      HolderOnWith ((L_h + 2 * C_h) * M_vol * (Mu + MF)).toNNReal α (fderiv ℝ h)
        (closedBall x₀ r) := by
    refine hh_holder.mono_const ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    calc (L_h + 2 * C_h) * ∫ z in ball x₀ R, ‖h z‖
        ≤ (L_h + 2 * C_h) * (M_vol * (Mu + MF)) := mul_le_mul_of_nonneg_left hh_L1_tot
          (by positivity)
      _ = (L_h + 2 * C_h) * M_vol * (Mu + MF) := by ring
  -- Step 6: Combine `u = h + w_cl` on `B`.
  have hu_eq_add : EqOn u (h + w_cl) (ball x₀ R) := fun x _ ↦ by simp [h]
  have hu_c1 : ContDiffOn ℝ 1 u (ball x₀ R) :=
    ((hh_cd2.of_le one_le_two).add hw_cl_c1).congr hu_eq_add
  have hfd_eq : EqOn (fderiv ℝ u) (fderiv ℝ h + fderiv ℝ w_cl) (ball x₀ R) := fun x hx ↦ by
    have hev : u =ᶠ[𝓝 x] h + w_cl := eventually_of_mem (isOpen_ball.mem_nhds hx) hu_eq_add
    rw [hev.fderiv_eq, fderiv_add
      ((hh_cd2.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hx))
      ((hw_cl_c1.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hx))]
    rfl
  have hfd_w_sup : ∀ x ∈ closedBall x₀ r, ‖fderiv ℝ w_cl x‖ ≤ (n : ℝ) * C_pt * K_w * (Mu + MF) := by
    intro x hx
    rw [hw_cl_fderiv_eq x (closedBall_subset_ball hrR hx)]
    calc ‖Dstar x‖ ≤ (n : ℝ) * C_pt * ‖w‖ := hDstar_norm x hx
      _ ≤ (n : ℝ) * C_pt * (K_w * MF) := by gcongr
      _ ≤ (n : ℝ) * C_pt * K_w * (Mu + MF) := by
          have : 0 ≤ (n : ℝ) * C_pt * K_w := by positivity
          nlinarith
  have hfd_w_holder : HolderOnWith ((n : ℝ) * C_hol * K_w * (Mu + MF)).toNNReal α
      (fderiv ℝ w_cl) (closedBall x₀ r) := by
    have h1 : HolderOnWith ((n : ℝ) * C_hol * ‖w‖).toNNReal α (fderiv ℝ w_cl) (closedBall x₀ r) :=
      fun x hx y hy ↦ by
        rw [hw_cl_fderiv_eq x (closedBall_subset_ball hrR hx),
          hw_cl_fderiv_eq y (closedBall_subset_ball hrR hy)]
        exact hDstar_holder x hx y hy
    refine h1.mono_const ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    calc (n : ℝ) * C_hol * ‖w‖ ≤ (n : ℝ) * C_hol * (K_w * MF) := by gcongr
      _ ≤ (n : ℝ) * C_hol * K_w * (Mu + MF) := by
          have : 0 ≤ (n : ℝ) * C_hol * K_w := by positivity
          nlinarith
  refine ⟨hu_c1, ?_, ?_⟩
  · have hsum : HolderOnWith (((L_h + 2 * C_h) * M_vol * (Mu + MF)).toNNReal +
        ((n : ℝ) * C_hol * K_w * (Mu + MF)).toNNReal) α (fderiv ℝ h + fderiv ℝ w_cl)
        (closedBall x₀ r) := hh_holder'.add hfd_w_holder
    have hcongr : HolderOnWith (((L_h + 2 * C_h) * M_vol * (Mu + MF)).toNNReal +
        ((n : ℝ) * C_hol * K_w * (Mu + MF)).toNNReal) α (fderiv ℝ u) (closedBall x₀ r) :=
      fun x hx y hy ↦ by
        rw [hfd_eq (closedBall_subset_ball hrR hx), hfd_eq (closedBall_subset_ball hrR hy)]
        exact hsum x hx y hy
    refine hcongr.mono_const ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    have h0 : 0 ≤ L_h * M_vol := mul_nonneg hLh_nn (by dsimp [M_vol]; positivity)
    have h1 : 0 ≤ (n : ℝ) * C_pt * K_w := by positivity
    have h2 : 0 ≤ Mu + MF := add_nonneg hMu0 hMF0
    have hcoeff : (L_h + 2 * C_h) * M_vol + (n : ℝ) * C_hol * K_w ≤ C_total := by
      dsimp [C_total]
      linarith
    calc (L_h + 2 * C_h) * M_vol * (Mu + MF) + (n : ℝ) * C_hol * K_w * (Mu + MF)
        = ((L_h + 2 * C_h) * M_vol + (n : ℝ) * C_hol * K_w) * (Mu + MF) := by ring
      _ ≤ C_total * (Mu + MF) := mul_le_mul_of_nonneg_right hcoeff h2
  · intro x hx
    rw [hfd_eq (closedBall_subset_ball hrR hx), Pi.add_apply]
    calc ‖fderiv ℝ h x + fderiv ℝ w_cl x‖ ≤ ‖fderiv ℝ h x‖ + ‖fderiv ℝ w_cl x‖ := norm_add_le _ _
      _ ≤ L_h * M_vol * (Mu + MF) + (n : ℝ) * C_pt * K_w * (Mu + MF) :=
          add_le_add (hh_sup' x hx) (hfd_w_sup x hx)
      _ ≤ C_total * (Mu + MF) := by
          have h1 : 0 ≤ (n : ℝ) * C_hol * K_w := by dsimp [C_hol]; positivity
          have h2 : 0 ≤ (L_h + 2 * C_h) * M_vol :=
            mul_nonneg (by positivity) (by dsimp [M_vol]; positivity)
          have h3 : 0 ≤ Mu + MF := add_nonneg hMu0 hMF0
          have hcoeff : L_h * M_vol + (n : ℝ) * C_pt * K_w ≤ C_total := by
            dsimp [C_total]
            linarith
          calc L_h * M_vol * (Mu + MF) + (n : ℝ) * C_pt * K_w * (Mu + MF)
              = (L_h * M_vol + (n : ℝ) * C_pt * K_w) * (Mu + MF) := by ring
            _ ≤ C_total * (Mu + MF) := mul_le_mul_of_nonneg_right hcoeff h3

/-- **Interior `C^{1,α}` gradient estimate for `C¹` weak solutions of Poisson's equation in
gradient/energy form on balls.** If `u ∈ C¹(B(x₀, R))` and `F ∈ L¹_loc(B(x₀, R))` satisfy
`∫ ⟨∇u, ∇φ⟩ = ∫ F · φ` for every test function `φ ∈ 𝓓(B(x₀, R), ℝ)` and `|u| ≤ Mu`,
`|F| ≤ MF` on `B(x₀, R)`, then `fderiv ℝ u` is `α`-Hölder (`α = 1 / (n + 1)`) and uniformly
bounded by `C * (Mu + MF)` on `closedBall x₀ r`. -/
theorem exists_c1r_of_energy_laplacian_ball {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ (C : ℝ) (α : ℝ≥0), 0 < C ∧ 0 < α ∧ α < 1 ∧
      ∀ {u F : EuclideanSpace ℝ (Fin n) → ℝ} {Mu MF : ℝ},
        ContDiffOn ℝ 1 u (ball x₀ R) →
        LocallyIntegrableOn F (ball x₀ R) volume →
        (∀ x ∈ ball x₀ R, |u x| ≤ Mu) →
        (∀ x ∈ ball x₀ R, |F x| ≤ MF) →
        (∀ φ : 𝓓((⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
          ∫ x, ⟪∇ u x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
            ∫ x, F x * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) →
        HolderOnWith (C * (Mu + MF)).toNNReal α (fderiv ℝ u) (closedBall x₀ r) ∧
          ∀ x ∈ closedBall x₀ r, ‖fderiv ℝ u x‖ ≤ C * (Mu + MF) := by
  obtain ⟨C, α, hC, hα0, hα1, hmain⟩ :=
    exists_c1r_of_distributional_laplacian_ball hn x₀ hr hrR
  refine ⟨C, α, hC, hα0, hα1, fun {u F Mu MF} hu_c1 hFloc hu_bdd hF_bdd hu_weak ↦ ?_⟩
  have hdist : ∀ φ : 𝓓((⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x =
        -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * F x := by
    intro φ
    have hweak := (hasWeakFDerivOn_gradient_of_contDiffOn hu_c1
      (μ := volume) (Ω := ⟨ball x₀ R, isOpen_ball⟩)).integral_laplacian_smul_eq_neg_integral_inner
      φ
    simp only [smul_eq_mul] at hweak
    rw [hweak]
    have hcomm : (∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, ∇ u x⟫_ℝ) =
        ∫ x, ⟪∇ u x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
    rw [hcomm, hu_weak φ, neg_inj]
    congr 1 with x
    ring
  exact ⟨(hmain hu_c1.continuousOn hFloc hu_bdd hF_bdd hdist).2.1,
    (hmain hu_c1.continuousOn hFloc hu_bdd hF_bdd hdist).2.2⟩

/-- Non-vacuity witness: the affine coordinate function `x ↦ x 0` is a smooth harmonic function
on the unit ball `B(0, 1)` in `ℝ²`, satisfying the hypotheses and conclusions of
`EllipticPDE.exists_c1r_of_distributional_laplacian_ball`. -/
theorem c1r_harmonic_witness_ball :
    ∃ (C : ℝ) (α : ℝ≥0), 0 < C ∧ 0 < α ∧ α < 1 ∧
      HolderOnWith (C * (1 + 0)).toNNReal α
        (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)) (closedBall 0 (1 / 2)) ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
        ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x‖ ≤ C * (1 + 0) := by
  obtain ⟨C, α, hC, hα0, hα1, hmain⟩ :=
    exists_c1r_of_distributional_laplacian_ball (n := 2) Nat.zero_lt_two 0
      (r := 1 / 2) (R := 1) (by norm_num) (by norm_num)
  let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hu_cd2 : ContDiffOn ℝ 2 (ℓ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ : Opens _) := ℓ.contDiff.contDiffOn
  have hu_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |ℓ x| ≤ 1 := fun x hx ↦ by
    have hx' : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
    simpa [ℓ] using (PiLp.norm_apply_le x 0).trans hx'.le
  have hΔ : ∀ x, Δ (ℓ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := fun x ↦ by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply]
    have hfd : fderiv ℝ (ℓ : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ ℓ := funext fun _ ↦ ℓ.fderiv
    rw [hfd, fderiv_const_apply]
    simp
  have hu_eq : ∀ φ : 𝓓((⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ : Opens _), ℝ),
      ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * ℓ x =
        -∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * (0 : ℝ) := fun φ ↦ by
    have hzero := hu_cd2.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
    simp only [smul_eq_mul, hΔ, mul_zero, integral_zero, neg_zero] at hzero ⊢
    exact hzero
  have hres := hmain (F := fun _ ↦ 0) (Mu := 1) (MF := 0) hu_cd2.continuousOn
    (continuousOn_const.locallyIntegrableOn measurableSet_ball) hu_bdd
    (fun _ _ ↦ by simp) hu_eq
  refine ⟨C, α, hC, hα0, hα1, ?_, ?_⟩
  · simpa [ℓ] using hres.2.1
  · simpa [ℓ] using hres.2.2

end C1AlphaBall

end EllipticPDE
