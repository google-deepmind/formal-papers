module

public import PaperLib.Analysis.PDE.DirichletCapacity.WholeSpace

import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
import PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.CapacityScaling
import PaperLib.Analysis.Sobolev.SharpSobolev.PolyaSzego
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.SchwarzRearrangement
import TauCeti.MeasureTheory.Function.SchwarzRearrangement.Lipschitz

/-!
# Isoperimetric Inequality and Near-Additivity for Whole-Space Dirichlet 2-Capacity

This module establishes the Pólya--Szegő isoperimetric inequality, the sharp volume-power lower
bound for whole-space Newtonian ($2$-)capacity of compact subsets of $\mathbb{R}^d$ ($d \ge 3$),
and asymptotic near-additivity for finitely many well-separated closed Euclidean balls, under
standard Lean axioms.

## Main declarations

* `MeasureTheory.dirichletCapacity_isoperimetric`: Pólya--Szegő isoperimetric inequality
  $\mathrm{cap}(B^*; \mathbb{R}^d) \le \mathrm{cap}(K; \mathbb{R}^d)$ for compact $K$, where
  $B^*$ is the centered closed ball of equal Lebesgue measure.
* `MeasureTheory.newtonianCap_isoperimetric_volume_real`: explicit sharp lower bound
  $d(d - 2)\omega_d^{2/d}|K|^{(d-2)/d} \le \mathrm{cap}(K; \mathbb{R}^d)$ for compact $K$ in
  $\mathbb{R}^d$ ($d \ge 3$).
* `MeasureTheory.exists_sep_near_additive_dirichletCapacity_balls`: for prescribed radii
  $r_1, \dots, r_k > 0$ and $\varepsilon > 0$, sufficiently large pairwise center separation
  guarantees $(1 - \varepsilon)\sum_j \mathrm{cap}(\overline{B}(x_j, r_j); \mathbb{R}^d) \le
  \mathrm{cap}(\bigcup_j \overline{B}(x_j, r_j); \mathbb{R}^d)$.

## References

* Michiel van den Berg, Andrea Malchiodi, *On some variational problems involving capacity,
  torsional rigidity, perimeter and measure*, arXiv:2109.04915 (2021) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Metric Module Set TopologicalSpace
open scoped BigOperators ContDiff Convolution Distributions ENNReal InnerProductSpace NNReal
  RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Pólya--Szegő Isoperimetric Inequality -/

section Isoperimetric

private lemma testFun_integrable_norm_fderiv_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Integrable (fun x ↦ ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2) volume := by
  have hcont : Continuous fun x ↦ ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2 :=
    ((φ.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).continuous_fderiv
      one_ne_zero).norm.pow 2
  have hsupp : HasCompactSupport fun x ↦ ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2 := by
    simpa only [Function.comp_def] using
      (φ.hasCompactSupport.fderiv ℝ).norm.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma fderiv_max_zero_norm_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : Continuous φ) (x : E) :
    ‖fderiv ℝ (fun y ↦ max (φ y) 0) x‖ ^ 2 ≤ ‖fderiv ℝ φ x‖ ^ 2 := by
  by_cases hx : 0 < φ x
  · have hloc : (fun y ↦ max (φ y) 0) =ᶠ[𝓝 x] φ :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const hφ).mem_nhds hx) fun y hy ↦
        max_eq_left (le_of_lt hy)
    rw [hloc.fderiv_eq]
  · have hmin : IsLocalMin (fun y ↦ max (φ y) 0) x :=
      Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [max_eq_right (not_lt.mp hx)]; exact le_max_right _ _
    rw [hmin.fderiv_eq_zero, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _

private lemma lipschitzWith_max_zero {E : Type*} [PseudoMetricSpace E] {K : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith K φ) : LipschitzWith K (fun y ↦ max (φ y) 0) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 : dist (max (φ x) 0) (max (φ y) 0) ≤ dist (φ x) (φ y) := by
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total (φ x) 0 with hx | hx <;> rcases le_total (φ y) 0 with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy, abs_sub_comm]
      exact (by linarith : φ y ≤ φ y - φ x).trans (le_abs_self _)
    · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
      exact (by linarith : φ x ≤ φ x - φ y).trans (le_abs_self _)
    · rw [max_eq_left hx, max_eq_left hy]
  exact h1.trans (hφ.dist_le_mul x y)

private lemma fderiv_const_mul_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} {c : ℝ} (hc : c ≠ 0) (x : E) :
    fderiv ℝ (fun y ↦ c * v y) x = c • fderiv ℝ v x := by
  by_cases hv : DifferentiableAt ℝ v x
  · exact (hv.hasFDerivAt.const_mul c).fderiv
  · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ c * v y) x := fun hmul ↦ by
      have hdiv : (fun y ↦ c⁻¹ * (c * v y)) = v := funext fun y ↦ inv_mul_cancel_left₀ hc (v y)
      exact hv (hdiv ▸ hmul.const_mul c⁻¹)
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hv,
      smul_zero]

private lemma integrable_norm_fderiv_sq_of_lip_cpt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℝ≥0} {v : E → ℝ} (hv : LipschitzWith K v) (hvc : HasCompactSupport v) :
    Integrable (fun x ↦ ‖fderiv ℝ v x‖ ^ 2) volume := by
  obtain ⟨R, hR⟩ := hvc.isCompact.isBounded.subset_closedBall (0 : E)
  have hbound : ∀ x : E,
      ‖‖fderiv ℝ v x‖ ^ 2‖ ≤ (Metric.closedBall (0 : E) (R + 1)).indicator
        (fun _ ↦ (K : ℝ) ^ 2) x := fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ Metric.closedBall (0 : E) (R + 1)
    · rw [indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hv) 2
    · rw [indicator_of_notMem hx]
      have hloc : v =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_closedBall (x := (0 : E)) (ε := R)).isOpen_compl.mem_nhds
          fun h ↦ hx (closedBall_subset_closedBall (by linarith) h)] with y hy
        exact image_eq_zero_of_notMem_tsupport fun ht ↦ hy (hR ht)
      rw [hloc.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero]
  exact ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
    measurableSet_closedBall).mono'
    ((measurable_fderiv ℝ v).norm.pow_const 2).aestronglyMeasurable (.of_forall hbound)

private lemma dirichletCapacity_closedBall_symmetrizedRadius_le_of_testFunction {d : ℕ}
    (hd : 3 ≤ d) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKpos : 0 < volume K)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (hφ : ∀ x ∈ K, 1 ≤ φ x) :
    dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall 0
          ((volume.real K / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^
            ((d : ℝ)⁻¹))) ⊤ ≤
      ENNReal.ofReal (∫ x, ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 ∂volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hdim : 1 ≤ finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  set ω₀ := volume.real (Metric.ball (0 : E) 1)
  have hω₀ : 0 < ω₀ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hKreal : 0 < volume.real K :=
    ENNReal.toReal_pos hKpos.ne' hK.measure_lt_top.ne
  set R := (volume.real K / ω₀) ^ ((d : ℝ)⁻¹)
  have hR : 0 < R := Real.rpow_pos_of_pos (div_pos hKreal hω₀) _
  have hballR : volume (Metric.ball (0 : E) R) = volume K := by
    rw [Measure.addHaar_ball volume 0 hR.le, finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal
      measure_ball_lt_top.ne, ← ENNReal.ofReal_toReal hK.measure_lt_top.ne, ← ENNReal.ofReal_mul
      (pow_nonneg hR.le _)]
    refine congrArg ENNReal.ofReal ?_
    change R ^ d * ω₀ = volume.real K
    dsimp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hKreal.le hω₀.le),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one,
      div_mul_cancel₀ _ hω₀.ne']
  let u : E → ℝ := fun x ↦ max (φ x) 0
  obtain ⟨L₀, hL₀⟩ := φ.contDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by simp)
  have hu_lip : LipschitzWith L₀ u := lipschitzWith_max_zero hL₀
  have hu_cpt : HasCompactSupport u :=
    φ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ max t 0) (max_self 0)
  have hu_en : ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂volume ≤
      ∫ x, ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2 ∂volume :=
    integral_mono (integrable_norm_fderiv_sq_of_lip_cpt hu_lip hu_cpt)
      (testFun_integrable_norm_fderiv_sq φ)
      fun x ↦ fderiv_max_zero_norm_sq_le φ.contDiff.continuous x
  let v : E → ℝ :=
    fun x ↦ (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x).toReal
  have hv_lip : LipschitzWith L₀ v :=
    TauCeti.lipschitzWith_toReal_schwarzRearrangement volume hu_lip
  have hv_cpt : HasCompactSupport v :=
    TauCeti.hasCompactSupport_toReal_schwarzRearrangement volume
      ((measure_mono (show {y : E | 0 < u y} ⊆ tsupport u from
        fun _ hy ↦ subset_tsupport u (LT.lt.ne' hy))).trans_lt
        hu_cpt.isCompact.measure_lt_top).ne
  have hv_fin : ∀ x : E,
      TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x ≠ ⊤ :=
    TauCeti.schwarzRearrangement_ofReal_ne_top_of_continuous_hasCompactSupport
      hu_lip.continuous hu_cpt
  have hv_int : Integrable (fun x ↦ ‖fderiv ℝ v x‖ ^ 2) volume :=
    integrable_norm_fderiv_sq_of_lip_cpt hv_lip hv_cpt
  have hv_ball : ∀ x ∈ Metric.ball (0 : E) R, 1 ≤ v x := fun x hx ↦ by
    have hltK : volume (Metric.ball (0 : E) ‖x‖) < volume K := by
      rw [← hballR, Measure.addHaar_ball volume 0 (norm_nonneg x),
        Measure.addHaar_ball volume 0 hR.le, finrank_euclideanSpace_fin]
      exact ENNReal.mul_lt_mul_left
        (Metric.measure_ball_pos (volume : Measure E) 0 one_pos).ne'
        measure_ball_lt_top.ne ((ENNReal.ofReal_lt_ofReal_iff (pow_pos hR d)).mpr
          (pow_lt_pow_left₀ (mem_ball_zero_iff.mp hx) (norm_nonneg x) (by omega)))
    have hs_lt : ∀ s : ℝ, 0 < s → s < 1 → s < v x := fun s hs0 hs1 ↦ by
      have hsub : K ⊆ {y : E | ENNReal.ofReal s < ENNReal.ofReal (u y)} := fun y hy ↦
        (ENNReal.ofReal_lt_ofReal_iff
          (hs0.trans (hs1.trans_le ((hφ y hy).trans (le_max_left (φ y) 0))))).mpr
          (hs1.trans_le ((hφ y hy).trans (le_max_left (φ y) 0)))
      have hlt_sr : ENNReal.ofReal s <
          TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x :=
        (TauCeti.lt_schwarzRearrangement_iff volume).mpr (hltK.trans_le (measure_mono hsub))
      exact (ENNReal.ofReal_lt_iff_lt_toReal hs0.le (hv_fin x)).mp hlt_sr
    by_contra hnot
    push Not at hnot
    set s : ℝ := max ((v x + 1) / 2) (1 / 2)
    have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_right ((v x + 1) / 2) (1 / 2))
    have hs1 : s < 1 := max_lt (by linarith) (by norm_num)
    exact (hs_lt s hs0 hs1).not_ge
      (le_trans (by linarith : v x ≤ (v x + 1) / 2) (le_max_left ((v x + 1) / 2) (1 / 2)))
  have hv_cball : ∀ x ∈ Metric.closedBall (0 : E) R, 1 ≤ v x := by
    have hcl : Metric.closedBall (0 : E) R ⊆ {x : E | 1 ≤ v x} := by
      rw [← closure_ball (0 : E) hR.ne']
      exact (isClosed_le continuous_const hv_lip.continuous).closure_subset_iff.mpr hv_ball
    exact fun x hx ↦ hcl hx
  set I := ∫ x, ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2 ∂volume
  have hdelta : ∀ δ : ℝ, 0 < δ →
      dirichletCapacity (volume : Measure E) (Metric.closedBall 0 R) ⊤ ≤
        ENNReal.ofReal ((1 + δ) ^ 2 * I) := fun δ hδ ↦ by
    let w : E → ℝ := fun x ↦ (1 + δ) * v x
    let cδ : ℝ≥0 := ⟨1 + δ, by linarith⟩
    have hw_lip : LipschitzWith (cδ * L₀) w := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq, show (1 + δ) * v x - (1 + δ) * v y = (1 + δ) * (v x - v y) by ring,
        abs_mul, abs_of_pos (by linarith : 0 < 1 + δ), NNReal.coe_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hv_lip.dist_le_mul x y)
        (by linarith)
    have hw_cpt : HasCompactSupport w := hv_cpt.mul_left
    let η : ℝ := δ / ((cδ * L₀ : ℝ≥0) + 1)
    have hη_pos : 0 < η := div_pos hδ (by positivity)
    let ρ : ContDiffBump (0 : E) := ⟨η / 2, η, half_pos hη_pos, half_lt_self hη_pos⟩
    let k : E → ℝ := ρ.normed volume
    let ψfun : E → ℝ := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w
    have hk_cd : ContDiff ℝ (⊤ : ℕ∞) k := ρ.contDiff_normed
    have hk_cpt : HasCompactSupport k := ρ.hasCompactSupport_normed
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψfun :=
      hk_cpt.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hk_cd
        hw_lip.continuous.locallyIntegrable
    have hψ_cpt : HasCompactSupport ψfun :=
      hk_cpt.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hw_cpt
    let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨ψfun, hψ_cd, hψ_cpt, Set.subset_univ _⟩
    have hψ_ge : ∀ x ∈ Metric.closedBall (0 : E) R, 1 ≤ ψ x := fun x hx ↦ by
      have hdist : dist (ψ x) (w x) ≤ ((cδ * L₀ : ℝ≥0) : ℝ) * ρ.rOut :=
        hw_lip.dist_normed_convolution_le ρ x
      have hρ_le : ((cδ * L₀ : ℝ≥0) : ℝ) * ρ.rOut ≤ δ := by
        change ((cδ * L₀ : ℝ≥0) : ℝ) * η ≤ δ
        dsimp only [η]
        rw [← mul_div_assoc, mul_comm ((cδ * L₀ : ℝ≥0) : ℝ) δ, mul_div_assoc]
        exact mul_le_of_le_one_right hδ.le (div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one)
          (by positivity))
      have hwx : 1 + δ ≤ w x := by
        dsimp only [w]
        nlinarith [hv_cball x hx]
      have habs : w x - ψ x ≤ δ :=
        (le_abs_self _).trans (by rw [abs_sub_comm, ← Real.dist_eq]; exact hdist.trans hρ_le)
      linarith
    have hcap_ψ := dirichletCapacity_le_of_testFunction (mu := volume) ψ hψ_ge
    have hfderiv_eq : fderiv ℝ ψfun =
        k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ w := by
      ext1 x
      exact hw_lip.fderiv_normed_convolution ρ x
    have hDw_int : Integrable (fun x ↦ ‖fderiv ℝ w x‖ ^ 2) volume :=
      integrable_norm_fderiv_sq_of_lip_cpt hw_lip hw_cpt
    have hDw_memLp : MemLp (fderiv ℝ w) 2 volume :=
      (memLp_two_iff_integrable_sq_norm (measurable_fderiv ℝ w).aestronglyMeasurable).2 hDw_int
    have h_eLp_le : eLpNorm (fderiv ℝ ψfun) 2 volume ≤ eLpNorm (fderiv ℝ w) 2 volume := by
      rw [hfderiv_eq]
      exact TauCeti.eLpNorm_normed_convolution_le (by norm_num) ρ hDw_memLp
    have h_lint_le : ∫⁻ x in ((⊤ : Opens E) : Set E), ‖fderiv ℝ (ψ : E → ℝ) x‖ₑ ^ 2 ∂volume ≤
        ∫⁻ x, ‖fderiv ℝ w x‖ₑ ^ 2 ∂volume := by
      simp only [Opens.coe_top, Measure.restrict_univ]
      have hrhs : ∫⁻ x, ‖fderiv ℝ w x‖ₑ ^ 2 ∂volume = eLpNorm (fderiv ℝ w) 2 volume ^ (2 : ℝ) := by
        simpa [ENNReal.toReal_ofNat] using
          lintegral_rpow_enorm_eq_eLpNorm_rpow (μ := volume) (f := fderiv ℝ w)
            (p := 2) two_ne_zero (by norm_num) (measurable_fderiv ℝ w).aestronglyMeasurable
      have hlhs : ∫⁻ x, ‖fderiv ℝ ψfun x‖ₑ ^ 2 ∂volume =
          eLpNorm (fderiv ℝ ψfun) 2 volume ^ (2 : ℝ) := by
        have hm : AEStronglyMeasurable (fderiv ℝ ψfun) volume :=
          ((hψ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).continuous_fderiv
            one_ne_zero).aestronglyMeasurable
        simpa [ENNReal.toReal_ofNat] using
          lintegral_rpow_enorm_eq_eLpNorm_rpow (μ := volume) (f := fderiv ℝ ψfun)
            (p := 2) two_ne_zero (by norm_num) hm
      change ∫⁻ x, ‖fderiv ℝ ψfun x‖ₑ ^ 2 ∂volume ≤ ∫⁻ x, ‖fderiv ℝ w x‖ₑ ^ 2 ∂volume
      rw [hlhs, hrhs]
      exact ENNReal.rpow_le_rpow h_eLp_le (by norm_num)
    have hw_lint : ∫⁻ x, ‖fderiv ℝ w x‖ₑ ^ 2 ∂volume =
        ENNReal.ofReal (∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂volume) := by
      rw [ofReal_integral_eq_lintegral_ofReal hDw_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      simp only [ENNReal.ofReal_pow (norm_nonneg _), ← Real.eNorm_of_nonneg (norm_nonneg _),
        eNorm_norm]
    have hw_sq_le : ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂volume ≤ (1 + δ) ^ 2 * I := by
      have h2 : ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂volume =
          (1 + δ) ^ 2 * ∫ x, ‖fderiv ℝ v x‖ ^ 2 ∂volume := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [show w = fun y ↦ (1 + δ) * v y from rfl,
          fderiv_const_mul_eq_smul (by linarith : 1 + δ ≠ 0), norm_smul,
          Real.norm_of_nonneg (by linarith), mul_pow]
      have h4 : ∫ x, ‖fderiv ℝ v x‖ ^ 2 ∂volume ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂volume :=
        TauCeti.integral_norm_fderiv_toReal_schwarzRearrangement_sq_le hdim hu_lip hu_cpt
      rw [h2]
      exact mul_le_mul_of_nonneg_left (h4.trans hu_en) (sq_nonneg _)
    exact hcap_ψ.trans (h_lint_le.trans (hw_lint.le.trans (ENNReal.ofReal_le_ofReal hw_sq_le)))
  have htend : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal ((1 + δ) ^ 2 * I)) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal I)) := by
    have hc : Continuous fun δ : ℝ ↦ ENNReal.ofReal ((1 + δ) ^ 2 * I) :=
      ENNReal.continuous_ofReal.comp (((continuous_const.add continuous_id).pow 2).mul_const I)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend
    (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun δ hδ ↦ hdelta δ hδ))

/-- **Pólya--Szegő isoperimetric inequality for whole-space Dirichlet $2$-capacity.** For
$d \ge 3$ and any compact $K \subseteq \mathbb{R}^d$, the centered closed ball of equal Lebesgue
measure has whole-space Dirichlet $2$-capacity at most that of $K$. -/
theorem dirichletCapacity_isoperimetric {d : ℕ} (hd : 3 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall 0
          ((volume.real K / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^
            ((d : ℝ)⁻¹))) ⊤ ≤
      dirichletCapacity volume K ⊤ := by
  let E := EuclideanSpace ℝ (Fin d)
  rcases eq_or_ne (volume K) 0 with hK0 | hKpos
  · have hdim : 3 ≤ finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
    have hd_nz : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hR0 : (volume.real K / volume.real (Metric.ball (0 : E) 1)) ^ ((d : ℝ)⁻¹) = 0 := by
      rw [show volume.real K = 0 by simp [measureReal_def, hK0], zero_div,
        Real.zero_rpow (inv_ne_zero hd_nz)]
    rw [hR0, Metric.closedBall_zero,
      dirichletCapacity_singleton_eq_zero (volume : Measure E) hdim (U := ⊤) (mem_univ 0)]
    exact bot_le
  · rw [dirichletCapacity_def]
    refine le_sInf fun c ⟨φ, hφ, hc⟩ ↦ ?_
    rw [hc, TauCeti.Wiener.setLIntegral_enorm_fderiv_sq_eq_ofReal_integral]
    exact dirichletCapacity_closedBall_symmetrizedRadius_le_of_testFunction hd hK
      (pos_iff_ne_zero.mpr hKpos) φ hφ

/-- **Sharp volume-power lower bound for whole-space Newtonian capacity.** For $d \ge 3$ and any
compact $K \subseteq \mathbb{R}^d$,
$d(d-2)\omega_d^{2/d} |K|^{(d-2)/d} \le \mathrm{cap}(K; \mathbb{R}^d)$, where
$\omega_d = |B(0, 1)|$. -/
theorem newtonianCap_isoperimetric_volume_real {d : ℕ} (hd : 3 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    (d : ℝ) * ((d : ℝ) - 2) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ ((2 : ℝ) / d) *
        volume.real K ^ (((d : ℝ) - 2) / d) ≤
      (dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d))) K ⊤).toReal := by
  let E := EuclideanSpace ℝ (Fin d)
  set ω₀ := volume.real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω₀ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  set R := (volume.real K / ω₀) ^ ((d : ℝ)⁻¹)
  have hR_nn : 0 ≤ R := Real.rpow_nonneg (div_nonneg measureReal_nonneg hω_pos.le) _
  have hcap_le : (dirichletCapacity (volume : Measure E) (Metric.closedBall 0 R) ⊤).toReal ≤
      (dirichletCapacity (volume : Measure E) K ⊤).toReal :=
    ENNReal.toReal_mono (dirichletCapacity_lt_top_of_isBounded hK.isBounded).ne
      (dirichletCapacity_isoperimetric hd hK)
  have hball_cap : (dirichletCapacity (volume : Measure E) (Metric.closedBall 0 R) ⊤).toReal =
      R ^ (d - 2) * ((d : ℝ) * ((d : ℝ) - 2) * ω₀) := by
    have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
    rw [dirichletCapacity_closedBall_top hd 0 hR_nn,
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hR_nn _) (by positivity))]
  have hexp : (d : ℝ)⁻¹ * (d - 2 : ℕ) = ((d : ℝ) - 2) / d := by
    rw [Nat.cast_sub (by omega : 2 ≤ d)]; ring
  have hpow_eq : R ^ (d - 2) * ((d : ℝ) * ((d : ℝ) - 2) * ω₀) =
      (d : ℝ) * ((d : ℝ) - 2) * ω₀ ^ ((2 : ℝ) / d) * volume.real K ^ (((d : ℝ) - 2) / d) := by
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg measureReal_nonneg hω_pos.le), hexp,
      Real.div_rpow measureReal_nonneg hω_pos.le]
    have hω_pow : ω₀ / ω₀ ^ (((d : ℝ) - 2) / d) = ω₀ ^ ((2 : ℝ) / d) := by
      calc ω₀ / ω₀ ^ (((d : ℝ) - 2) / d)
          = ω₀ ^ (1 : ℝ) / ω₀ ^ (((d : ℝ) - 2) / d) := by rw [Real.rpow_one]
        _ = ω₀ ^ (1 - ((d : ℝ) - 2) / d) := (Real.rpow_sub hω_pos 1 _).symm
        _ = ω₀ ^ ((2 : ℝ) / d) := by congr 1; field_simp [hd0]; ring
    calc volume.real K ^ (((d : ℝ) - 2) / d) / ω₀ ^ (((d : ℝ) - 2) / d) *
          ((d : ℝ) * ((d : ℝ) - 2) * ω₀)
        = (d : ℝ) * ((d : ℝ) - 2) * (ω₀ / ω₀ ^ (((d : ℝ) - 2) / d)) *
            volume.real K ^ (((d : ℝ) - 2) / d) := by ring
      _ = _ := by rw [hω_pow]
  linarith

end Isoperimetric

/-! ### 2. Near-Additivity for Well-Separated Closed Balls -/

section NearAdditivity

private lemma cauchy_schwarz_setIntegral_sq {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) s volume)
    (hg : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) s volume)
    (hfg : IntegrableOn (fun x ↦ ⟪f x, g x⟫_ℝ) s volume) {A B C : ℝ}
    (hA : ∫ x in s, ‖f x‖ ^ 2 ≤ A) (hB : ∫ x in s, ‖g x‖ ^ 2 ≤ B)
    (hC : C ≤ ∫ x in s, ⟪f x, g x⟫_ℝ) (hC_pos : 0 < C) : C ^ 2 ≤ A * B := by
  set b := ∫ x in s, ‖g x‖ ^ 2
  set a := ∫ x in s, ‖f x‖ ^ 2
  set c := ∫ x in s, ⟪f x, g x⟫_ℝ
  have hb_nn : 0 ≤ b := setIntegral_nonneg hs fun _ _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ a - 2 * t * c + t ^ 2 * b := fun t ↦ by
    have hnn := setIntegral_nonneg (μ := volume) hs (fun x _ ↦ sq_nonneg ‖f x - t • g x‖)
    have hsub : IntegrableOn (fun x ↦ ‖f x‖ ^ 2 - 2 * t * ⟪f x, g x⟫_ℝ) s volume :=
      hf.sub (hfg.const_mul (2 * t))
    have heq : (fun x ↦ ‖f x - t • g x‖ ^ 2) =
        fun x ↦ (‖f x‖ ^ 2 - 2 * t * ⟪f x, g x⟫_ℝ) + t ^ 2 * ‖g x‖ ^ 2 := by
      ext x
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [heq, MeasureTheory.integral_add hsub (hg.const_mul (t ^ 2)),
      MeasureTheory.integral_sub (f := fun x ↦ ‖f x‖ ^ 2)
        (g := fun x ↦ 2 * t * ⟪f x, g x⟫_ℝ) hf (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
  · have hq := hquad (a / (2 * c) + 1)
    have : 2 * (a / (2 * c) + 1) * c = a + 2 * c := by field_simp [(hC_pos.trans_le hC).ne']
    rw [← hb0, mul_zero, add_zero] at hq
    linarith
  · have hq := hquad (c / b)
    rw [show a - 2 * (c / b) * c + (c / b) ^ 2 * b = a - c ^ 2 / b by
      field_simp [hb_pos.ne']; ring] at hq
    exact (pow_le_pow_left₀ hC_pos.le hC 2).trans (((div_le_iff₀ hb_pos).mp (by linarith)).trans
      (mul_le_mul hA hB hb_nn ((setIntegral_nonneg hs fun _ _ ↦ sq_nonneg _).trans hA)))

private lemma sphere_zero_one_hausdorffMeasure_real {d : ℕ} :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.sphere 0 1) =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have h := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanSpace ℝ (Fin d))
  rw [finrank_euclideanSpace_fin] at h
  rw [measureReal_def, h, ENNReal.toReal_mul]
  rfl

private lemma tendsto_sphere_integral_of_pinch {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {lo hi : ℝ → ℝ} {c : ℝ}
    (hf_cont : ∀ᶠ R in atTop, ContinuousOn f (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R))
    (hpinch : ∀ᶠ R in atTop, ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      lo R ≤ R ^ (d - 1) * f (R • u) ∧ R ^ (d - 1) * f (R • u) ≤ hi R)
    (hlo : Tendsto lo atTop (𝓝 c)) (hhi : Tendsto hi atTop (𝓝 c)) :
    Tendsto (fun R ↦ ∫ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R, f y ∂μHE[d - 1])
      atTop (𝓝 (c * ((d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)))) := by
  let M₀ := (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.sphere 0 1)
  have hmeas_lt : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (Metric.sphere 0 1) < ⊤ := by
    have h := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanSpace ℝ (Fin d))
    rw [finrank_euclideanSpace_fin] at h
    rw [h]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top (n := d)) measure_ball_lt_top
  have hev : ∀ᶠ R in atTop, lo R * M₀ ≤
      ∫ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R, f y ∂μHE[d - 1] ∧
      ∫ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R, f y ∂μHE[d - 1] ≤ hi R * M₀ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hf_cont, hpinch] with R hR hfR hpin
    rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (d - 1) 0 hR, smul_eq_mul,
      ← integral_const_mul (R ^ (d - 1))]
    simp only [zero_add]
    have hg_cont : ContinuousOn (fun u ↦ R ^ (d - 1) * f (R • u)) (Metric.sphere 0 1) :=
      continuousOn_const.mul (hfR.comp (continuousOn_id.const_smul R) fun u hu ↦ by
        simp [mem_sphere_zero_iff_norm.mp hu, norm_smul, abs_of_pos hR])
    have hg_int := IntegrableOn.of_bound hmeas_lt
      (hg_cont.aestronglyMeasurable isClosed_sphere.measurableSet) (max |lo R| |hi R|)
      ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [neg_abs_le (lo R), le_max_left |lo R| |hi R|, (hpin u hu).1],
          by linarith [le_abs_self (hi R), le_max_right |lo R| |hi R|, (hpin u hu).2]⟩)
    refine ⟨?_, ?_⟩
    · simpa [M₀, smul_eq_mul, mul_comm M₀ (lo R)] using setIntegral_mono_on
        (integrableOn_const hmeas_lt.ne) hg_int isClosed_sphere.measurableSet
        fun u hu ↦ (hpin u hu).1
    · simpa [M₀, smul_eq_mul, mul_comm M₀ (hi R)] using setIntegral_mono_on hg_int
        (integrableOn_const hmeas_lt.ne) isClosed_sphere.measurableSet fun u hu ↦ (hpin u hu).2
  change Tendsto _ _ (𝓝 (c * _))
  rw [← sphere_zero_one_hausdorffMeasure_real]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.mul_const M₀) (hhi.mul_const M₀)
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

private lemma integrable_ball_indicator_norm_rpow_one_sub {d : ℕ} (hd : 3 ≤ d) {R : ℝ}
    (hR : 0 < R) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable ((Metric.ball x₀ R).indicator fun y ↦ ‖y - x₀‖ ^ (1 - (d : ℝ))) volume ∧
      ∫ y, (Metric.ball x₀ R).indicator (fun y ↦ ‖y - x₀‖ ^ (1 - (d : ℝ))) y =
        (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * R := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  have hdim : 1 ≤ finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  let g : ℝ → ℝ := fun ρ ↦ if ρ < R then ρ ^ (1 - (d : ℝ)) else 0
  have hind_eq : (fun z : E ↦ g ‖z‖) =
      (Metric.ball (0 : E) R).indicator (fun z ↦ ‖z‖ ^ (1 - (d : ℝ))) := by
    ext z; dsimp only [g]
    by_cases hz : ‖z‖ < R
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz h),
        Set.indicator_of_mem (mem_ball_zero_iff.mpr hz)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz),
        Set.indicator_of_notMem (fun h ↦ hz (mem_ball_zero_iff.mp h))]
  have hrad_eq : Set.EqOn (fun ρ : ℝ ↦ ρ ^ (d - 1) • g ρ)
      ((Set.Ioo 0 R).indicator (fun _ ↦ (1 : ℝ))) (Set.Ioi 0) := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hρ
    dsimp only [g]
    by_cases hlt : ρ < R
    · have hmem : ρ ∈ Set.Ioo 0 R := ⟨hρ0, hlt⟩
      rw [indicator_of_mem hmem, smul_eq_mul, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
        ← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), ← Real.rpow_add hρ0]
      simp
    · have hnot : ρ ∉ Set.Ioo 0 R := fun h ↦ hlt h.2
      rw [indicator_of_notMem hnot, smul_eq_mul,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), mul_zero]
  have h1_int : IntegrableOn ((Set.Ioo 0 R).indicator (fun _ ↦ (1 : ℝ))) (Set.Ioi 0) volume :=
    ((integrableOn_const (by simp : volume (Set.Ioo 0 R) ≠ ⊤)).integrable_indicator
      measurableSet_Ioo).integrableOn
  have hrad_int : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (d - 1) • g ρ) (Set.Ioi 0) volume :=
    h1_int.congr_fun hrad_eq.symm measurableSet_Ioi
  have hrad_val : ∫ ρ in Set.Ioi 0, ρ ^ (d - 1) • g ρ = R := by
    rw [setIntegral_congr_fun measurableSet_Ioi hrad_eq,
      setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hR.le]
  have hg_int : Integrable ((Metric.ball (0 : E) R).indicator (fun z ↦ ‖z‖ ^ (1 - (d : ℝ)))) := by
    rw [← hind_eq, integrable_fun_norm_addHaar (volume : Measure E), finrank_euclideanSpace_fin]
    exact hrad_int
  have hg_val : ∫ z : E, (Metric.ball (0 : E) R).indicator (fun z ↦ ‖z‖ ^ (1 - (d : ℝ))) z =
      (d : ℝ) * volume.real (Metric.ball (0 : E) 1) * R := by
    rw [← hind_eq, integral_fun_norm_addHaar (volume : Measure E) g, finrank_euclideanSpace_fin,
      nsmul_eq_mul, smul_eq_mul, hrad_val, mul_assoc]
  have hshift : (Metric.ball x₀ R).indicator (fun y ↦ ‖y - x₀‖ ^ (1 - (d : ℝ))) =
      fun y ↦ (Metric.ball (0 : E) R).indicator (fun z ↦ ‖z‖ ^ (1 - (d : ℝ))) (y - x₀) := by
    ext y
    by_cases hy : y ∈ Metric.ball x₀ R
    · have hy' : y - x₀ ∈ Metric.ball (0 : E) R := by simpa [mem_ball, dist_eq_norm] using hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    · have hy' : y - x₀ ∉ Metric.ball (0 : E) R := by simpa [mem_ball, dist_eq_norm] using hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  rw [hshift]
  exact ⟨hg_int.comp_sub_right x₀, by rw [integral_sub_right_eq_self _ x₀, hg_val]⟩

private lemma integrableOn_compl_closedBall_norm_rpow_two_sub {d : ℕ} (hd : 3 ≤ d) {R : ℝ}
    (hR : 0 < R) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x₀‖ ^ (2 - 2 * (d : ℝ)))
      (Metric.closedBall x₀ R)ᶜ volume ∧
      ∫ y in (Metric.closedBall x₀ R)ᶜ, ‖y - x₀‖ ^ (2 - 2 * (d : ℝ)) =
        ((d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / ((d : ℝ) - 2)) *
          R ^ (2 - (d : ℝ)) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdim : 1 ≤ finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  let g : ℝ → ℝ := fun ρ ↦ if R < ρ then ρ ^ (2 - 2 * (d : ℝ)) else 0
  have hind_eq : (fun z : E ↦ g ‖z‖) =
      (Metric.closedBall (0 : E) R)ᶜ.indicator (fun z ↦ ‖z‖ ^ (2 - 2 * (d : ℝ))) := by
    ext z; dsimp only [g]
    by_cases hz : R < ‖z‖
    · have hz' : z ∈ (Metric.closedBall (0 : E) R)ᶜ := by
        simpa [mem_closedBall_zero_iff] using hz
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz h), Set.indicator_of_mem hz']
    · have hz' : z ∉ (Metric.closedBall (0 : E) R)ᶜ := by
        simpa [mem_closedBall_zero_iff] using hz
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz), Set.indicator_of_notMem hz']
  have hrad_eq : Set.EqOn (fun ρ : ℝ ↦ ρ ^ (d - 1) • g ρ)
      ((Set.Ioi R).indicator (fun ρ ↦ ρ ^ (1 - (d : ℝ)))) (Set.Ioi 0) := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hρ
    dsimp only [g]
    by_cases hgt : R < ρ
    · rw [indicator_of_mem hgt, smul_eq_mul, ite_eq_left_iff.mpr (fun h ↦ absurd hgt h),
        ← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), ← Real.rpow_add hρ0]
      congr 1; ring
    · rw [indicator_of_notMem hgt, smul_eq_mul,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hgt), mul_zero]
  have hIoi_int : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (1 - (d : ℝ))) (Set.Ioi R) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hR
  have hrad_int : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (d - 1) • g ρ) (Set.Ioi 0) volume :=
    ((hIoi_int.integrable_indicator measurableSet_Ioi).integrableOn).congr_fun
      hrad_eq.symm measurableSet_Ioi
  have hIoi_val : ∫ ρ in Set.Ioi R, ρ ^ (1 - (d : ℝ)) =
      ((d : ℝ) - 2)⁻¹ * R ^ (2 - (d : ℝ)) := by
    let F : ℝ → ℝ := fun ρ ↦ -((d : ℝ) - 2)⁻¹ * ρ ^ (2 - (d : ℝ))
    have hderiv : ∀ ρ ∈ Set.Ici R, HasDerivAt F (ρ ^ (1 - (d : ℝ))) ρ := fun ρ hρ ↦ by
      have hρ0 : 0 < ρ := lt_of_lt_of_le hR hρ
      refine ((Real.hasDerivAt_rpow_const (Or.inl hρ0.ne')).const_mul
        (-((d : ℝ) - 2)⁻¹)).congr_deriv ?_
      rw [show (2 - (d : ℝ)) - 1 = 1 - (d : ℝ) by ring, ← mul_assoc,
        show -((d : ℝ) - 2)⁻¹ * (2 - (d : ℝ)) = 1 by
          field_simp [(by linarith : (d : ℝ) - 2 ≠ 0)]; ring, one_mul]
    have htend : Tendsto F atTop (𝓝 0) := by
      have ht0 : Tendsto (fun ρ : ℝ ↦ ρ ^ (2 - (d : ℝ))) atTop (𝓝 0) := by
        simpa [show -((d : ℝ) - 2) = 2 - (d : ℝ) by ring] using
          tendsto_rpow_neg_atTop (by linarith : 0 < (d : ℝ) - 2)
      simpa [F, mul_zero] using ht0.const_mul (-((d : ℝ) - 2)⁻¹)
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hIoi_int htend]
    dsimp only [F]; ring
  have hrad_val : ∫ ρ in Set.Ioi 0, ρ ^ (d - 1) • g ρ =
      ((d : ℝ) - 2)⁻¹ * R ^ (2 - (d : ℝ)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hrad_eq,
      setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hR.le), hIoi_val]
  have hg_int : Integrable
      ((Metric.closedBall (0 : E) R)ᶜ.indicator (fun z ↦ ‖z‖ ^ (2 - 2 * (d : ℝ)))) := by
    rw [← hind_eq, integrable_fun_norm_addHaar (volume : Measure E), finrank_euclideanSpace_fin]
    exact hrad_int
  have hg_val : ∫ z : E,
      (Metric.closedBall (0 : E) R)ᶜ.indicator (fun z ↦ ‖z‖ ^ (2 - 2 * (d : ℝ))) z =
      ((d : ℝ) * volume.real (Metric.ball (0 : E) 1) / ((d : ℝ) - 2)) * R ^ (2 - (d : ℝ)) := by
    rw [← hind_eq, integral_fun_norm_addHaar (volume : Measure E) g, finrank_euclideanSpace_fin,
      nsmul_eq_mul, smul_eq_mul, hrad_val]
    ring
  have hshift : (Metric.closedBall x₀ R)ᶜ.indicator (fun y ↦ ‖y - x₀‖ ^ (2 - 2 * (d : ℝ))) =
      fun y ↦ (Metric.closedBall (0 : E) R)ᶜ.indicator
        (fun z ↦ ‖z‖ ^ (2 - 2 * (d : ℝ))) (y - x₀) := by
    ext y
    by_cases hy : y ∈ (Metric.closedBall x₀ R)ᶜ
    · have hy' : y - x₀ ∈ (Metric.closedBall (0 : E) R)ᶜ := by
        simpa [mem_closedBall, dist_eq_norm] using hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    · have hy' : y - x₀ ∉ (Metric.closedBall (0 : E) R)ᶜ := by
        simpa [mem_closedBall, dist_eq_norm] using hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff isClosed_closedBall.isOpen_compl.measurableSet, hshift]
    exact hg_int.comp_sub_right x₀
  · rw [← integral_indicator isClosed_closedBall.isOpen_compl.measurableSet, hshift,
      integral_sub_right_eq_self _ x₀, hg_val]

private def ballGrad {d : ℕ} (r : ℝ) (x₀ y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (-((d : ℝ) - 2) * r ^ (d - 2) * (‖y - x₀‖ ^ 2) ^ (-(d : ℝ) / 2)) • (y - x₀)

private lemma norm_ballGrad_eq {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {x₀ y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ x₀) :
    ‖ballGrad r x₀ y‖ = ((d : ℝ) - 2) * r ^ (d - 2) * ‖y - x₀‖ ^ (1 - (d : ℝ)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hny : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hrpow : (‖y - x₀‖ ^ 2) ^ (-(d : ℝ) / 2) = ‖y - x₀‖ ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hny.le]
    congr 1; norm_num; ring
  have hneg : -((d : ℝ) - 2) * r ^ (d - 2) * (‖y - x₀‖ ^ 2) ^ (-(d : ℝ) / 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hr.le _))
      (Real.rpow_nonneg (sq_nonneg _) _)
  rw [ballGrad, norm_smul, Real.norm_eq_abs, abs_of_nonpos hneg]
  simp only [neg_mul, neg_neg, hrpow, mul_assoc]
  rw [← Real.rpow_add_one hny.ne']
  congr 2; congr 1; ring

private lemma norm_sq_ballGrad_eq {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {x₀ y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ x₀) :
    ‖ballGrad r x₀ y‖ ^ 2 =
      ((d : ℝ) - 2) ^ 2 * r ^ (2 * (d - 2)) * ‖y - x₀‖ ^ (2 - 2 * (d : ℝ)) := by
  rw [norm_ballGrad_eq hd hr hy, mul_pow, mul_pow, ← pow_mul, mul_comm (d - 2) 2,
    ← Real.rpow_natCast (‖y - x₀‖ ^ (1 - (d : ℝ))) 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1; congr 1; ring

private lemma contDiffAt_ballGrad {d : ℕ} (r : ℝ) {x₀ y : EuclideanSpace ℝ (Fin d)}
    (hy : y ≠ x₀) : ContDiffAt ℝ 1 (ballGrad r x₀) y := by
  have hsq : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - x₀‖ ^ 2) := by
    rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - x₀‖ ^ 2) =
        fun z ↦ ⟪z - x₀, z - x₀⟫_ℝ from funext fun z ↦ (real_inner_self_eq_norm_sq _).symm]
    exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
  have hnz : ‖y - x₀‖ ^ 2 ≠ 0 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy)) |>.ne'
  have hrpow : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦
      -((d : ℝ) - 2) * r ^ (d - 2) * (‖z - x₀‖ ^ 2) ^ (-(d : ℝ) / 2)) y :=
    contDiffAt_const.mul
      ((hsq.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt.rpow_const_of_ne hnz)
  exact hrpow.smul (contDiffAt_id.sub contDiffAt_const)

private lemma fderivDivergence_ballGrad {d : ℕ} (r : ℝ) {x₀ y : EuclideanSpace ℝ (Fin d)}
    (hy : y ≠ x₀) : fderivDivergence (ballGrad r x₀) y = 0 := by
  set s := ‖y - x₀‖ ^ 2
  have hs_pos : 0 < s := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
  have hsub_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y := (hasFDerivAt_id y).sub_const x₀
  have hs_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - x₀‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (y - x₀)) y := by
    refine (hsub_fd.inner ℝ hsub_fd).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (real_inner_self_eq_norm_sq _).symm) |>.congr_fderiv ?_
    ext v
    simp [fderivInnerCLM, ContinuousLinearMap.prod_apply, real_inner_comm, inner_sub_right]
    ring
  have hp_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖z - x₀‖ ^ 2) ^ (-(d : ℝ) / 2))
      ((-(d : ℝ) * s ^ (-(d : ℝ) / 2 - 1)) • innerSL ℝ (y - x₀)) y := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne') (p := -(d : ℝ) / 2)).comp_hasFDerivAt
      y hs_fd).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coe_innerSL_apply, s]
    ring
  set c := -((d : ℝ) - 2) * r ^ (d - 2)
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun z ↦ (ballGrad r x₀ z).ofLp j) y (EuclideanSpace.single j 1) =
        c * (s ^ (-(d : ℝ) / 2) - (d : ℝ) * s ^ (-(d : ℝ) / 2 - 1) * (y j - x₀ j) ^ 2) :=
    fun j ↦ by
      have hj_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (z - x₀) j)
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j) y :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).hasFDerivAt.comp y hsub_fd
      have hmul_fd := ((hasFDerivAt_const c y).fun_mul hp_fd).fun_mul hj_fd
      have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ (ballGrad r x₀ z).ofLp j) =
          fun z ↦ c * (‖z - x₀‖ ^ 2) ^ (-(d : ℝ) / 2) * (z - x₀) j := rfl
      rw [heq, hmul_fd.fderiv]
      dsimp only [s]
      simp only [add_apply, zero_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        PiLp.proj_apply, coe_innerSL_apply, EuclideanSpace.inner_single_right, conj_trivial,
        mul_zero, add_zero]
      rw [show (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)).ofLp j = 1 by simp,
        show (y - x₀).ofLp j = y.ofLp j - x₀.ofLp j from rfl]
      ring
  rw [fderivDivergence_apply]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hsum_sq : ∑ j : Fin d, (y j - x₀ j) ^ 2 = s := by
    dsimp only [s]; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hsum_sq, mul_assoc (d : ℝ), ← Real.rpow_add_one hs_pos.ne', sub_add_cancel, sub_self,
    mul_zero]

private lemma tendsto_flux_ballGrad {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun R : ℝ ↦ ∫ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R,
        ⟪-ballGrad r x₀ y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[d - 1])
      atTop (𝓝 ((dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall x₀ r) ⊤).toReal)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  set c := ((d : ℝ) - 2) * r ^ (d - 2)
  have hc_nn : 0 ≤ c := by positivity
  have hcap_eq : (dirichletCapacity (volume : Measure E) (Metric.closedBall x₀ r) ⊤).toReal =
      c * ((d : ℝ) * volume.real (Metric.ball (0 : E) 1)) := by
    rw [dirichletCapacity_closedBall_top hd x₀ hr.le,
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr.le _) (by positivity))]
    dsimp only [c]; ring
  rw [hcap_eq]
  have hlim_aux : ∀ a b : ℝ, Tendsto (fun R : ℝ ↦ c * R ^ (d - 1) * (R + a) ^ (-(d : ℝ)) *
      (R + b)) atTop (𝓝 c) := fun a b ↦ by
    have ha : Tendsto (fun R : ℝ ↦ a / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hb : Tendsto (fun R : ℝ ↦ b / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim1 : Tendsto (fun R : ℝ ↦ c * ((1 + a / R) ^ (-(d : ℝ)) * (1 + b / R)))
        atTop (𝓝 c) := by
      have hbase : Tendsto (fun R : ℝ ↦ (1 + a / R) ^ (-(d : ℝ))) atTop (𝓝 1) := by
        simpa only [add_zero, Real.one_rpow] using
          ((ha.const_add (1 : ℝ)).rpow_const (p := -(d : ℝ))
            (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0)))
      simpa only [mul_one, add_zero] using
        (hbase.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hb)).const_mul c
    refine hlim1.congr' ((eventually_gt_atTop (max |a| |b| + 1)).mono fun R hR ↦ ?_)
    have hR0 : 0 < R := lt_of_le_of_lt (by positivity) hR
    have hRa : 0 < R + a := by linarith [neg_abs_le a, le_max_left |a| |b|]
    have h1a : 1 + a / R = R⁻¹ * (R + a) := by field_simp [hR0.ne']
    have h1b : 1 + b / R = R⁻¹ * (R + b) := by field_simp [hR0.ne']
    rw [h1a, h1b, Real.mul_rpow (inv_nonneg.2 hR0.le) hRa.le,
      show (R⁻¹) ^ (-(d : ℝ)) = R ^ (d : ℝ) by
        rw [← Real.rpow_neg_one, ← Real.rpow_mul hR0.le, neg_one_mul, neg_neg],
      show R ^ (d : ℝ) * (R + a) ^ (-(d : ℝ)) * (R⁻¹ * (R + b)) =
          R ^ (d - 1) * (R + a) ^ (-(d : ℝ)) * (R + b) by
        rw [Real.rpow_natCast, show R ^ d = R ^ (d - 1) * R by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]]
        field_simp [hR0.ne']]
    ring
  refine tendsto_sphere_integral_of_pinch
    (lo := fun R ↦ c * R ^ (d - 1) * (R + ‖x₀‖) ^ (-(d : ℝ)) * (R - ‖x₀‖))
    (hi := fun R ↦ c * R ^ (d - 1) * (R - ‖x₀‖) ^ (-(d : ℝ)) * (R + ‖x₀‖)) ?_ ?_
    (by simpa [sub_eq_add_neg] using hlim_aux ‖x₀‖ (-‖x₀‖))
    (by simpa [sub_eq_add_neg] using hlim_aux (-‖x₀‖) ‖x₀‖)
  · filter_upwards [eventually_gt_atTop (‖x₀‖ + 1)] with R hR y hy
    have hny : ‖y‖ = R := mem_sphere_zero_iff_norm.mp hy
    have hyx : y ≠ x₀ := fun h ↦ by linarith [hny, show ‖y‖ = ‖x₀‖ from congrArg norm h]
    have hy0 : y ≠ 0 := fun h ↦ by linarith [hny, h ▸ norm_zero, norm_nonneg x₀]
    exact (((contDiffAt_ballGrad r hyx).continuousAt.neg).inner
      ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hy0)).smul
        continuousAt_id)).continuousWithinAt
  · filter_upwards [eventually_gt_atTop (‖x₀‖ + 1)] with R hR u hu
    have hR0 : 0 < R := lt_of_le_of_lt (by positivity) hR
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hnormRu : ‖R • u‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR0.le, hu1, mul_one]
    have hlo_n : R - ‖x₀‖ ≤ ‖R • u - x₀‖ :=
      calc R - ‖x₀‖ = ‖R • u‖ - ‖x₀‖ := by rw [hnormRu]
        _ ≤ ‖R • u - x₀‖ := norm_sub_norm_le (R • u) x₀
    have hRu_x : 0 < ‖R • u - x₀‖ := lt_of_lt_of_le (by linarith) hlo_n
    have hhi_n : ‖R • u - x₀‖ ≤ R + ‖x₀‖ := (norm_sub_le (R • u) x₀).trans_eq (by rw [hnormRu])
    have hrpow_n : (‖R • u - x₀‖ ^ 2) ^ (-(d : ℝ) / 2) = ‖R • u - x₀‖ ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRu_x.le]; congr 1; norm_num; ring
    have hval : R ^ (d - 1) * ⟪-ballGrad r x₀ (R • u), ‖R • u‖⁻¹ • (R • u)⟫_ℝ =
        c * R ^ (d - 1) * ‖R • u - x₀‖ ^ (-(d : ℝ)) * (R - ⟪x₀, u⟫_ℝ) := by
      rw [show ‖R • u‖⁻¹ • (R • u) = u by
          rw [hnormRu, smul_smul, inv_mul_cancel₀ hR0.ne', one_smul],
        inner_neg_left, ballGrad, inner_smul_left, hrpow_n, inner_sub_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hu1, one_pow, mul_one]
      simp only [RCLike.conj_to_real]
      dsimp only [c]; ring
    have hinner_b : |⟪x₀, u⟫_ℝ| ≤ ‖x₀‖ := by simpa [hu1] using abs_real_inner_le_norm x₀ u
    have hRsub_nn : 0 ≤ R - ‖x₀‖ := by linarith
    have hinn_lo : R - ‖x₀‖ ≤ R - ⟪x₀, u⟫_ℝ := by linarith [le_abs_self ⟪x₀, u⟫_ℝ]
    have hinn_hi : R - ⟪x₀, u⟫_ℝ ≤ R + ‖x₀‖ := by linarith [neg_abs_le ⟪x₀, u⟫_ℝ]
    have hd_np : -(d : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg d)
    have hpow_lo : (R + ‖x₀‖) ^ (-(d : ℝ)) ≤ ‖R • u - x₀‖ ^ (-(d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hRu_x hhi_n hd_np
    have hpow_hi : ‖R • u - x₀‖ ^ (-(d : ℝ)) ≤ (R - ‖x₀‖) ^ (-(d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hlo_n hd_np
    have hfac : 0 ≤ c * R ^ (d - 1) := by positivity
    rw [hval]
    refine ⟨?_, ?_⟩
    · rw [mul_assoc (c * R ^ (d - 1)), mul_assoc (c * R ^ (d - 1))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hpow_lo hinn_lo hRsub_nn (Real.rpow_nonneg (by positivity) _)) hfac
    · rw [mul_assoc (c * R ^ (d - 1)), mul_assoc (c * R ^ (d - 1))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hpow_hi hinn_hi (hRsub_nn.trans hinn_lo) (Real.rpow_nonneg (by positivity) _))
        hfac

private lemma ballGrad_cross_integral_le {d : ℕ} (hd : 3 ≤ d) {r₁ r₂ D : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D) (x₁ x₂ : EuclideanSpace ℝ (Fin d))
    (hsep : D ≤ ‖x₁ - x₂‖) {K_out : Set (EuclideanSpace ℝ (Fin d))} (hKm : MeasurableSet K_out)
    (hK₁ : K_out ⊆ (Metric.closedBall x₁ r₁)ᶜ) (hK₂ : K_out ⊆ (Metric.closedBall x₂ r₂)ᶜ) :
    let ω₀ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    let c₁ := ((d : ℝ) - 2) * r₁ ^ (d - 2)
    let c₂ := ((d : ℝ) - 2) * r₂ ^ (d - 2)
    let C := 2 * ((d : ℝ) * ω₀ * c₁ * c₂ * (2 : ℝ) ^ ((d : ℝ) - 2)) +
      (d : ℝ) * ((d : ℝ) - 2) * ω₀ * (r₁ ^ (2 * (d - 2)) + r₂ ^ (2 * (d - 2))) *
        (4 : ℝ) ^ ((d : ℝ) - 2)
    IntegrableOn (fun y ↦ ⟪ballGrad r₁ x₁ y, ballGrad r₂ x₂ y⟫_ℝ) K_out volume ∧
      ∫ y in K_out, ⟪ballGrad r₁ x₁ y, ballGrad r₂ x₂ y⟫_ℝ ≤ C * D ^ (2 - (d : ℝ)) := by
  intro ω₀ c₁ c₂ C
  let E := EuclideanSpace ℝ (Fin d)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2_nn : 0 ≤ (d : ℝ) - 2 := by linarith
  have h1d : 1 - (d : ℝ) ≤ 0 := by linarith
  have hc₁_nn : 0 ≤ c₁ := mul_nonneg hd2_nn (pow_nonneg hr₁.le _)
  have hc₂_nn : 0 ≤ c₂ := mul_nonneg hd2_nn (pow_nonneg hr₂.le _)
  let kNear := c₁ * c₂ * (D / 2) ^ (1 - (d : ℝ))
  let nearFn : E → E → ℝ := fun z y ↦
    (Metric.ball z (D / 2)).indicator (fun y ↦ kNear * ‖y - z‖ ^ (1 - (d : ℝ))) y
  let farFn : ℝ → E → E → ℝ := fun r z y ↦
    (Metric.closedBall z (D / 4))ᶜ.indicator (fun y ↦ ‖ballGrad r z y‖ ^ 2) y
  have hnear : ∀ z : E, Integrable (nearFn z) volume ∧
      ∫ y, nearFn z y = (d : ℝ) * ω₀ * c₁ * c₂ * (2 : ℝ) ^ ((d : ℝ) - 2) * D ^ (2 - (d : ℝ)) :=
    fun z ↦ by
      have hraw := integrable_ball_indicator_norm_rpow_one_sub hd (by linarith : 0 < D / 2) z
      have hfn : nearFn z = fun y ↦
          kNear * (Metric.ball z (D / 2)).indicator (fun y ↦ ‖y - z‖ ^ (1 - (d : ℝ))) y := by
        ext y; by_cases hy : y ∈ Metric.ball z (D / 2) <;> simp [nearFn, hy]
      have hD2 : (D / 2) ^ (1 - (d : ℝ)) * (D / 2) =
          (2 : ℝ) ^ ((d : ℝ) - 2) * D ^ (2 - (d : ℝ)) := by
        rw [← Real.rpow_add_one (by linarith : D / 2 ≠ 0),
          show 1 - (d : ℝ) + 1 = 2 - (d : ℝ) by ring, Real.div_rpow hD.le (by norm_num),
          div_eq_mul_inv, mul_comm, ← Real.rpow_neg (by norm_num), neg_sub]
      refine ⟨hfn ▸ hraw.1.const_mul kNear, ?_⟩
      rw [hfn, integral_const_mul, hraw.2]
      calc kNear * ((d : ℝ) * ω₀ * (D / 2))
          = (d : ℝ) * ω₀ * c₁ * c₂ * ((D / 2) ^ (1 - (d : ℝ)) * (D / 2)) := by
              dsimp only [kNear]; ring
        _ = _ := by rw [hD2]; ring
  have hfar : ∀ {r : ℝ} (hr : 0 < r) (z : E), Integrable (farFn r z) volume ∧
      ∫ y, farFn r z y = (d : ℝ) * ((d : ℝ) - 2) * ω₀ * r ^ (2 * (d - 2)) *
        (4 : ℝ) ^ ((d : ℝ) - 2) * D ^ (2 - (d : ℝ)) := fun {r} hr z ↦ by
    have hraw := integrableOn_compl_closedBall_norm_rpow_two_sub hd (by linarith : 0 < D / 4) z
    have hfeq : farFn r z = (Metric.closedBall z (D / 4))ᶜ.indicator
        (fun y ↦ ((d : ℝ) - 2) ^ 2 * r ^ (2 * (d - 2)) * ‖y - z‖ ^ (2 - 2 * (d : ℝ))) := by
      ext y
      dsimp only [farFn]
      by_cases hy : y ∈ (Metric.closedBall z (D / 4))ᶜ
      · have hyz : y ≠ z := fun h ↦ hy (by simpa [h] using by linarith)
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, norm_sq_ballGrad_eq hd hr hyz]
      · simp [hy]
    have hD4 : (D / 4) ^ (2 - (d : ℝ)) = (4 : ℝ) ^ ((d : ℝ) - 2) * D ^ (2 - (d : ℝ)) := by
      rw [Real.div_rpow hD.le (by norm_num), div_eq_mul_inv, mul_comm,
        ← Real.rpow_neg (by norm_num), neg_sub]
    refine ⟨?_, ?_⟩
    · rw [hfeq]
      exact IntegrableOn.integrable_indicator (Integrable.const_mul hraw.1 _)
        isClosed_closedBall.isOpen_compl.measurableSet
    · rw [hfeq, integral_indicator isClosed_closedBall.isOpen_compl.measurableSet,
        integral_const_mul, hraw.2, hD4]
      field_simp [(by linarith : (d : ℝ) - 2 ≠ 0)]; ring
  have hbound : ∀ y ∈ K_out,
      ‖⟪ballGrad r₁ x₁ y, ballGrad r₂ x₂ y⟫_ℝ‖ ≤
        nearFn x₁ y + nearFn x₂ y + farFn r₁ x₁ y + farFn r₂ x₂ y := fun y hy ↦ by
    have hyx₁ : y ≠ x₁ := fun h ↦ hK₁ hy (by rw [h]; exact mem_closedBall_self hr₁.le)
    have hyx₂ : y ≠ x₂ := fun h ↦ hK₂ hy (by rw [h]; exact mem_closedBall_self hr₂.le)
    have h1_nn : 0 ≤ nearFn x₁ y := indicator_nonneg (fun _ _ ↦ by positivity) _
    have h2_nn : 0 ≤ nearFn x₂ y := indicator_nonneg (fun _ _ ↦ by positivity) _
    have h3_nn : 0 ≤ farFn r₁ x₁ y := indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    have h4_nn : 0 ≤ farFn r₂ x₂ y := indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    have hcs : ‖⟪ballGrad r₁ x₁ y, ballGrad r₂ x₂ y⟫_ℝ‖ ≤
        ‖ballGrad r₁ x₁ y‖ * ‖ballGrad r₂ x₂ y‖ :=
      (Real.norm_eq_abs _).trans_le (abs_real_inner_le_norm _ _)
    by_cases hyb₁ : y ∈ Metric.ball x₁ (D / 2)
    · have hdx₁ : ‖y - x₁‖ < D / 2 := by simpa [mem_ball, dist_eq_norm] using hyb₁
      have hdx₂ : D / 2 ≤ ‖y - x₂‖ := by
        have htri : ‖x₁ - x₂‖ ≤ ‖y - x₁‖ + ‖y - x₂‖ := by
          rw [norm_sub_rev y x₁]; exact norm_sub_le_norm_sub_add_norm_sub x₁ y x₂
        linarith
      have hpow : ‖y - x₂‖ ^ (1 - (d : ℝ)) ≤ (D / 2) ^ (1 - (d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hdx₂ h1d
      have hle : ‖ballGrad r₁ x₁ y‖ * ‖ballGrad r₂ x₂ y‖ ≤ nearFn x₁ y := by
        rw [norm_ballGrad_eq hd hr₁ hyx₁, norm_ballGrad_eq hd hr₂ hyx₂,
          show nearFn x₁ y = kNear * ‖y - x₁‖ ^ (1 - (d : ℝ)) from indicator_of_mem hyb₁ _]
        dsimp only [kNear]
        calc (c₁ * ‖y - x₁‖ ^ (1 - (d : ℝ))) * (c₂ * ‖y - x₂‖ ^ (1 - (d : ℝ)))
            = c₁ * c₂ * ‖y - x₂‖ ^ (1 - (d : ℝ)) * ‖y - x₁‖ ^ (1 - (d : ℝ)) := by ring
          _ ≤ c₁ * c₂ * (D / 2) ^ (1 - (d : ℝ)) * ‖y - x₁‖ ^ (1 - (d : ℝ)) := by gcongr
      linarith
    · by_cases hyb₂ : y ∈ Metric.ball x₂ (D / 2)
      · have hdx₂ : ‖y - x₂‖ < D / 2 := by simpa [mem_ball, dist_eq_norm] using hyb₂
        have hdx₁ : D / 2 ≤ ‖y - x₁‖ := by
          have htri : ‖x₁ - x₂‖ ≤ ‖y - x₁‖ + ‖y - x₂‖ := by
            rw [norm_sub_rev y x₁]; exact norm_sub_le_norm_sub_add_norm_sub x₁ y x₂
          linarith
        have hpow : ‖y - x₁‖ ^ (1 - (d : ℝ)) ≤ (D / 2) ^ (1 - (d : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hdx₁ h1d
        have hle : ‖ballGrad r₁ x₁ y‖ * ‖ballGrad r₂ x₂ y‖ ≤ nearFn x₂ y := by
          rw [norm_ballGrad_eq hd hr₁ hyx₁, norm_ballGrad_eq hd hr₂ hyx₂,
            show nearFn x₂ y = kNear * ‖y - x₂‖ ^ (1 - (d : ℝ)) from indicator_of_mem hyb₂ _]
          dsimp only [kNear]
          calc (c₁ * ‖y - x₁‖ ^ (1 - (d : ℝ))) * (c₂ * ‖y - x₂‖ ^ (1 - (d : ℝ)))
              = c₁ * c₂ * ‖y - x₁‖ ^ (1 - (d : ℝ)) * ‖y - x₂‖ ^ (1 - (d : ℝ)) := by ring
            _ ≤ c₁ * c₂ * (D / 2) ^ (1 - (d : ℝ)) * ‖y - x₂‖ ^ (1 - (d : ℝ)) := by gcongr
        linarith
      · have hy3 : y ∈ (Metric.closedBall x₁ (D / 4))ᶜ := by
          rw [mem_compl_iff, mem_closedBall]
          have := not_lt.mp (by simpa [mem_ball] using hyb₁ : ¬ dist y x₁ < D / 2)
          linarith
        have hy4 : y ∈ (Metric.closedBall x₂ (D / 4))ᶜ := by
          rw [mem_compl_iff, mem_closedBall]
          have := not_lt.mp (by simpa [mem_ball] using hyb₂ : ¬ dist y x₂ < D / 2)
          linarith
        have hle : ‖ballGrad r₁ x₁ y‖ * ‖ballGrad r₂ x₂ y‖ ≤ farFn r₁ x₁ y + farFn r₂ x₂ y := by
          rw [show farFn r₁ x₁ y = ‖ballGrad r₁ x₁ y‖ ^ 2 from indicator_of_mem hy3 _,
            show farFn r₂ x₂ y = ‖ballGrad r₂ x₂ y‖ ^ 2 from indicator_of_mem hy4 _]
          nlinarith [sq_nonneg (‖ballGrad r₁ x₁ y‖ - ‖ballGrad r₂ x₂ y‖)]
        linarith
  have h1 := hnear x₁; have h2 := hnear x₂; have h3 := hfar hr₁ x₁; have h4 := hfar hr₂ x₂
  have hdom : Integrable (fun y ↦ nearFn x₁ y + nearFn x₂ y + farFn r₁ x₁ y + farFn r₂ x₂ y)
      volume := ((h1.1.add h2.1).add h3.1).add h4.1
  have hmeas_inner : ContinuousOn (fun y ↦ ⟪ballGrad r₁ x₁ y, ballGrad r₂ x₂ y⟫_ℝ) K_out :=
    fun y hy ↦ (((contDiffAt_ballGrad r₁
        (fun h ↦ hK₁ hy (by rw [h]; exact mem_closedBall_self hr₁.le))).continuousAt).inner
      ((contDiffAt_ballGrad r₂
        (fun h ↦ hK₂ hy (by rw [h]; exact mem_closedBall_self hr₂.le))).continuousAt)
      ).continuousWithinAt
  have hint_inner : IntegrableOn (fun y ↦ ⟪ballGrad r₁ x₁ y, ballGrad r₂ x₂ y⟫_ℝ) K_out volume :=
    hdom.integrableOn.mono' (hmeas_inner.aestronglyMeasurable hKm)
      ((ae_restrict_mem hKm).mono hbound)
  have hsum_int : ∫ y, (nearFn x₁ y + nearFn x₂ y + farFn r₁ x₁ y + farFn r₂ x₂ y) ≤
      C * D ^ (2 - (d : ℝ)) := by
    rw [integral_add (f := fun y ↦ nearFn x₁ y + nearFn x₂ y + farFn r₁ x₁ y) (g := farFn r₂ x₂)
        ((h1.1.add h2.1).add h3.1) h4.1,
      integral_add (f := fun y ↦ nearFn x₁ y + nearFn x₂ y) (g := farFn r₁ x₁)
        (h1.1.add h2.1) h3.1,
      integral_add h1.1 h2.1, h1.2, h2.2, h3.2, h4.2]
    dsimp only [C]; linarith
  refine ⟨hint_inner, ?_⟩
  calc ∫ y in K_out, ⟪ballGrad r₁ x₁ y, ballGrad r₂ x₂ y⟫_ℝ
      ≤ ∫ y in K_out, (nearFn x₁ y + nearFn x₂ y + farFn r₁ x₁ y + farFn r₂ x₂ y) :=
        setIntegral_mono_on hint_inner hdom.integrableOn hKm
          fun y hy ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hbound y hy)
    _ ≤ ∫ y, (nearFn x₁ y + nearFn x₂ y + farFn r₁ x₁ y + farFn r₂ x₂ y) :=
        setIntegral_le_integral hdom (Eventually.of_forall fun y ↦
          add_nonneg (add_nonneg (add_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _)
            (indicator_nonneg (fun _ _ ↦ by positivity) _))
            (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _))
            (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _))
    _ ≤ C * D ^ (2 - (d : ℝ)) := hsum_int

private lemma integrableOn_norm_sq_ballGrad_compl {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖ballGrad r x₀ y‖ ^ 2)
      (Metric.closedBall x₀ r)ᶜ volume ∧
      ∫ y in (Metric.closedBall x₀ r)ᶜ, ‖ballGrad r x₀ y‖ ^ 2 =
        (dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (Metric.closedBall x₀ r) ⊤).toReal := by
  let E := EuclideanSpace ℝ (Fin d)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hraw := integrableOn_compl_closedBall_norm_rpow_two_sub hd hr x₀
  have heq : Set.EqOn (fun y : E ↦ ‖ballGrad r x₀ y‖ ^ 2)
      (fun y : E ↦ ((d : ℝ) - 2) ^ 2 * r ^ (2 * (d - 2)) * ‖y - x₀‖ ^ (2 - 2 * (d : ℝ)))
      (Metric.closedBall x₀ r)ᶜ := fun y hy ↦
    norm_sq_ballGrad_eq hd hr fun h ↦ hy (h ▸ mem_closedBall_self hr.le)
  have hrpow : r ^ (2 * (d - 2)) * r ^ (2 - (d : ℝ)) = r ^ (d - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d),
      ← Real.rpow_natCast r (d - 2), Nat.cast_sub (by omega : 2 ≤ d)]
    congr 1; norm_num; ring
  have hcap_eq : ((d : ℝ) - 2) ^ 2 * r ^ (2 * (d - 2)) *
      (((d : ℝ) * volume.real (Metric.ball (0 : E) 1) / ((d : ℝ) - 2)) * r ^ (2 - (d : ℝ))) =
      (dirichletCapacity (volume : Measure E) (Metric.closedBall x₀ r) ⊤).toReal := by
    rw [dirichletCapacity_closedBall_top hd x₀ hr.le,
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr.le _) (by positivity))]
    calc ((d : ℝ) - 2) ^ 2 * r ^ (2 * (d - 2)) *
          (((d : ℝ) * volume.real (Metric.ball (0 : E) 1) / ((d : ℝ) - 2)) * r ^ (2 - (d : ℝ)))
        = ((d : ℝ) - 2) ^ 2 / ((d : ℝ) - 2) * (d : ℝ) *
            volume.real (Metric.ball (0 : E) 1) * (r ^ (2 * (d - 2)) * r ^ (2 - (d : ℝ))) := by
              ring
      _ = (d : ℝ) * ((d : ℝ) - 2) * volume.real (Metric.ball (0 : E) 1) * r ^ (d - 2) := by
            rw [hrpow]; field_simp [hd2.ne']
      _ = r ^ (d - 2) * ((d : ℝ) * ((d : ℝ) - 2) * volume.real (Metric.ball (0 : E) 1)) := by
            ring
  refine ⟨IntegrableOn.congr_fun (Integrable.const_mul hraw.1 _) heq.symm
    isClosed_closedBall.isOpen_compl.measurableSet, ?_⟩
  rw [setIntegral_congr_fun isClosed_closedBall.isOpen_compl.measurableSet heq,
    integral_const_mul, hraw.2]
  exact hcap_eq

private lemma fderivDivergence_smul_eq {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F x) : fderivDivergence
      (fun y ↦ φ y • F y) x = ⟪gradient φ x, F x⟫_ℝ + φ x * fderivDivergence F x := by
  have hterm : ∀ j : Fin d, fderiv ℝ (fun y ↦ (φ y • F y) j) x (EuclideanSpace.single j 1) =
      fderiv ℝ φ x (EuclideanSpace.single j 1) * F x j +
        φ x * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) := fun j ↦ by
    have hFj : HasFDerivAt (fun y ↦ F y j)
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).comp (fderiv ℝ F x)) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).hasFDerivAt.comp x
        hF.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [show (fun y ↦ (φ y • F y) j) = fun y ↦ φ y * F y j from rfl,
      (hφ.hasFDerivAt.fun_mul hFj).fderiv, hFj.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [fderivDivergence_apply, fderivDivergence_apply]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := inner_gradient_left (f := φ) (x := x) (y := EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_right] at h
  rw [show gradient φ x j = fderiv ℝ φ x (EuclideanSpace.single j 1) by simpa using h,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma continuous_fderivDivergence {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) :
    Continuous (fderivDivergence F) := by
  rw [show fderivDivergence F = ∑ j : Fin d,
      fun x ↦ fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) by
    ext x; simp [fderivDivergence_apply]]
  exact Finset.sum_induction _ Continuous (fun _ _ hg hh ↦ hg.add hh) continuous_const fun j _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).contDiff.comp hF).continuous_fderiv
      one_ne_zero).clm_apply continuous_const

private lemma fderivDivergence_eventuallyEq {d : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h : F =ᶠ[𝓝 x] G) :
    fderivDivergence F x = fderivDivergence G x := by
  simp only [fderivDivergence_apply]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single j 1)) (h.fun_comp (fun y : EuclideanSpace ℝ (Fin d) ↦ y j)).fderiv_eq

private lemma gradient_eq_zero_of_eqOn_open {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ U) {c : ℝ} (hc : ∀ y ∈ U, f y = c) : gradient f x = 0 := by
  simp [gradient, Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) hc)]

private lemma near_additive_lower_bound_of_balls {d : ℕ} (hd : 3 ≤ d) {k : ℕ} (hk : 1 ≤ k)
    (r : Fin k → ℝ) (hr : ∀ j, 0 < r j) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (x : Fin k → EuclideanSpace ℝ (Fin d))
    (hcross : ∫ y in (⋃ j : Fin k, Metric.closedBall (x j) (r j))ᶜ,
        ‖∑ j : Fin k, ballGrad (r j) (x j) y‖ ^ 2 ≤
      (1 + ε / (1 - ε)) * ∑ j : Fin k,
        (dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (Metric.closedBall (x j) (r j)) ⊤).toReal) :
    (1 - ε) * ∑ j, (dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall (x j) (r j)) ⊤).toReal ≤
      (dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (⋃ j, Metric.closedBall (x j) (r j)) ⊤).toReal := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  have hd1 : 1 ≤ d := by omega
  let K := ⋃ j : Fin k, Metric.closedBall (x j) (r j)
  have hK_cpt : IsCompact K := isCompact_iUnion fun j ↦ isCompact_closedBall (x j) (r j)
  set η := ε / (1 - ε)
  set S := ∑ j : Fin k, (dirichletCapacity (volume : Measure E)
    (Metric.closedBall (x j) (r j)) ⊤).toReal
  have hS_pos : 0 < S := by
    let j₀ : Fin k := ⟨0, hk⟩
    have hj₀ : 0 < (dirichletCapacity (volume : Measure E)
        (Metric.closedBall (x j₀) (r j₀)) ⊤).toReal := by
      have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
      have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
      have hω : 0 < volume.real (Metric.ball (0 : E) 1) :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
      rw [dirichletCapacity_closedBall_top hd (x j₀) (hr j₀).le,
        ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (hr j₀).le _) (by positivity))]
      exact mul_pos (pow_pos (hr j₀) _) (by positivity)
    exact Finset.sum_pos' (fun _ _ ↦ ENNReal.toReal_nonneg) ⟨j₀, Finset.mem_univ _, hj₀⟩
  let gradV : E → E := fun y ↦ ∑ j : Fin k, ballGrad (r j) (x j) y
  have hK_meas : MeasurableSet Kᶜ := hK_cpt.isClosed.isOpen_compl.measurableSet
  have hgradV_cont : ∀ s : Set E, (s ⊆ Kᶜ) → ContinuousOn gradV s := fun s hs ↦ by
    rw [show gradV = fun y ↦ ∑ j : Fin k, ballGrad (r j) (x j) y from rfl]
    refine continuousOn_finsetSum Finset.univ fun j _ y hy ↦ ?_
    have hnot : y ≠ x j := fun h ↦ hs hy (mem_iUnion.mpr ⟨j, h ▸ mem_closedBall_self (hr j).le⟩)
    exact (contDiffAt_ballGrad (r j) hnot).continuousAt.continuousWithinAt
  have hgradV_int : IntegrableOn (fun y ↦ ‖gradV y‖ ^ 2) Kᶜ volume := by
    have hcomp_int : ∀ j : Fin k, IntegrableOn (fun y ↦ ‖ballGrad (r j) (x j) y‖ ^ 2) Kᶜ volume :=
      fun j ↦ (integrableOn_norm_sq_ballGrad_compl hd (hr j) (x j)).1.mono_set
        (compl_subset_compl.mpr (subset_iUnion (fun i ↦ Metric.closedBall (x i) (r i)) j))
    have hsum_int : IntegrableOn (fun y ↦ (k : ℝ) * ∑ j : Fin k, ‖ballGrad (r j) (x j) y‖ ^ 2)
        Kᶜ volume :=
      (integrable_finsetSum Finset.univ fun j _ ↦ hcomp_int j).const_mul _
    refine hsum_int.mono' ((hgradV_cont Kᶜ Subset.rfl).norm.pow 2 |>.aestronglyMeasurable hK_meas)
      ((ae_restrict_mem hK_meas).mono fun y _ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sum_le Finset.univ fun j ↦ ballGrad (r j) (x j) y) 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ ‖ballGrad (r j) (x j) y‖) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hcs
    exact hsq.trans (by linarith)
  have hcap_le : ∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ y ∈ K, 1 ≤ φ y) →
      (1 - ε) * S ≤ ∫ y, ‖fderiv ℝ (φ : E → ℝ) y‖ ^ 2 ∂volume := fun φ hφ ↦ by
    set I_φ := ∫ y, ‖fderiv ℝ (φ : E → ℝ) y‖ ^ 2 ∂volume
    have hdelta : ∀ δ : ℝ, 0 < δ → S ^ 2 ≤ ((1 + 2 * δ) ^ 2 * I_φ) * ((1 + η) * S) :=
      fun δ hδ ↦ by
        have hτ : (1 : ℝ) < (1 + 2 * δ) * ((1 + δ)⁻¹ - 0) := by
          rw [sub_zero, ← div_eq_mul_inv, one_lt_div (by linarith)]; linarith
        obtain ⟨μ, hμc, _, _, hμ0, hμ1, hμd, _⟩ :=
          TauCeti.exists_contDiff_antitone_cutoff_abs_deriv_le (inv_pos.2 (by linarith))
            zero_le_one hτ
        let ψ : E → ℝ := fun y ↦ 1 - μ (φ y)
        let W : Set E := {y | (1 + δ)⁻¹ < φ y}
        have hW_open : IsOpen W := isOpen_lt continuous_const φ.continuous
        have hKW : K ⊆ W := fun y hy ↦ (inv_lt_one_of_one_lt₀ (by linarith)).trans_le (hφ y hy)
        have hψ_cd : ContDiff ℝ ∞ ψ := (contDiff_const.sub hμc).comp φ.contDiff
        have hψ_cpt : HasCompactSupport ψ :=
          φ.hasCompactSupport.comp_left (g := fun t ↦ 1 - μ t) (by simp [hμ1 0 le_rfl])
        have hψ_one : ∀ y ∈ W, ψ y = 1 := fun y hy ↦ by simp [ψ, hμ0 _ (le_of_lt hy)]
        have hψ_grad : ∀ y, ‖gradient ψ y‖ ≤ (1 + 2 * δ) * ‖fderiv ℝ (φ : E → ℝ) y‖ := fun y ↦ by
          have hder := ((contDiff_const (c := (1 : ℝ))).sub hμc |>.differentiable (by simp)
            (φ y)).hasDerivAt.comp_hasFDerivAt y
            (φ.contDiff.differentiable (by simp) y).hasFDerivAt
          have hdg : |deriv (fun t ↦ 1 - μ t) (φ y)| ≤ 1 + 2 * δ := by
            rw [show deriv (fun s ↦ 1 - μ s) (φ y) = -deriv μ (φ y) from
              ((hμc.differentiable (by simp) (φ y)).hasDerivAt.const_sub 1).deriv, abs_neg]
            exact hμd (φ y)
          rw [gradient, show ψ = (fun t ↦ 1 - μ t) ∘ φ from rfl, hder.fderiv,
            (InnerProductSpace.toDual ℝ E).symm.norm_map, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hdg (norm_nonneg _)
        set E_set := tsupport ψ \ W
        have hE_cpt : IsCompact E_set := hψ_cpt.isCompact.diff hW_open
        have hE_meas : MeasurableSet E_set := hE_cpt.measurableSet
        have hE_sub_K : E_set ⊆ Kᶜ := fun y hy hKy ↦ hy.2 (hKW hKy)
        obtain ⟨R₁, hR₁⟩ := (hψ_cpt.isCompact.union hK_cpt).isBounded.subset_closedBall (0 : E)
        set R₀ := max R₁ 1 + 1
        have hflux_j : ∀ j : Fin k,
            ∫ y in E_set, ⟪gradient ψ y, ballGrad (r j) (x j) y⟫_ℝ =
              (dirichletCapacity (volume : Measure E) (Metric.closedBall (x j) (r j)) ⊤).toReal :=
          fun j ↦ by
            let Wj : E → E := fun y ↦
              if y ∈ Metric.closedBall (x j) (r j) then 0 else (ψ y - 1) • ballGrad (r j) (x j) y
            have hWj0 : ∀ ⦃y⦄, y ∈ W → Wj =ᶠ[𝓝 y] fun _ ↦ 0 := fun y hyW ↦
              Filter.eventually_of_mem (hW_open.mem_nhds hyW) fun z hz ↦ by
                dsimp only [Wj]
                split_ifs
                · rfl
                · rw [hψ_one z hz, sub_self, zero_smul]
            have hWjev : ∀ ⦃y⦄, y ∉ Metric.closedBall (x j) (r j) →
                Wj =ᶠ[𝓝 y] fun z ↦ (ψ z - 1) • ballGrad (r j) (x j) z := fun y hyB ↦
              Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hyB) fun z hz ↦
                ite_eq_right_iff.mpr fun h ↦ absurd h hz
            have hWj_cd : ContDiff ℝ 1 Wj := contDiff_iff_contDiffAt.2 fun y ↦ by
              by_cases hyW : y ∈ W
              · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq (hWj0 hyW)
              · have hyB : y ∉ Metric.closedBall (x j) (r j) := fun h ↦
                  hyW (hKW (mem_iUnion.mpr ⟨j, h⟩))
                have hyx : y ≠ x j := fun h ↦ hyB (h ▸ mem_closedBall_self (hr j).le)
                exact (((hψ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt.sub
                  contDiffAt_const).smul (contDiffAt_ballGrad (r j) hyx)).congr_of_eventuallyEq
                  (hWjev hyB)
            have hdiv_eq : ∀ y, fderivDivergence Wj y =
                if y ∈ E_set then ⟪gradient ψ y, ballGrad (r j) (x j) y⟫_ℝ else 0 := fun y ↦ by
              by_cases hyW : y ∈ W
              · have hnotE : y ∉ E_set := fun h ↦ h.2 hyW
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotE), fderivDivergence_eventuallyEq
                  (hWj0 hyW), show fderivDivergence (fun _ ↦ (0 : E)) y = 0 from by
                  simp [fderivDivergence_apply]]
              · have hyB : y ∉ Metric.closedBall (x j) (r j) := fun h ↦
                  hyW (hKW (mem_iUnion.mpr ⟨j, h⟩))
                have hyx : y ≠ x j := fun h ↦ hyB (h ▸ mem_closedBall_self (hr j).le)
                have hgrad_sub : gradient (fun z ↦ ψ z - 1) y = gradient ψ y := by
                  rw [gradient, show (fun z ↦ ψ z - 1) = fun z ↦ ψ z + (-1 : ℝ) from rfl,
                    fderiv_add_const]; rfl
                rw [fderivDivergence_eventuallyEq (hWjev hyB),
                  fderivDivergence_smul_eq
                    (((hψ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable
                      one_ne_zero).sub_const 1).differentiableAt
                    ((contDiffAt_ballGrad (r j) hyx).differentiableAt one_ne_zero),
                  fderivDivergence_ballGrad (r j) hyx, mul_zero, add_zero, hgrad_sub]
                by_cases hyts : y ∈ tsupport ψ
                · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hyts, hyW⟩ h]
                · have hnotE : y ∉ E_set := fun h ↦ hyts h.1
                  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotE,
                    gradient_eq_zero_of_eqOn_open (isClosed_tsupport ψ).isOpen_compl
                      hyts fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz, inner_zero_left]
            have hball_eq : ∀ R > R₀,
                ∫ y in E_set, ⟪gradient ψ y, ballGrad (r j) (x j) y⟫_ℝ =
                  ∫ y in Metric.sphere (0 : E) R,
                    ⟪-ballGrad (r j) (x j) y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[d - 1] := fun R hR ↦ by
              have hdiv_int : IntegrableOn (fderivDivergence Wj) (Metric.ball (0 : E) R) volume :=
                ((continuous_fderivDivergence hWj_cd).continuousOn.integrableOn_compact
                  (μ := volume) (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
              have hgg :=
                PaperLib.MeasureTheory.integral_fderivDivergence_ball_eq_sphere hd1 (0 : E)
                  (lt_of_le_of_lt (by positivity) hR)
                  hWj_cd.continuous.continuousOn hWj_cd.contDiffOn hdiv_int
              simp only [sub_zero] at hgg
              have hE_ball : E_set ⊆ Metric.ball (0 : E) R := fun y hy ↦
                mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.1 (hR₁ (Or.inl hy.1))).trans_lt
                  (by linarith [le_max_left R₁ 1]))
              have hsdiff := setIntegral_sdiff hE_meas hdiv_int hE_ball
              have hcompl_zero : ∫ y in Metric.ball (0 : E) R \ E_set,
                  fderivDivergence Wj y = 0 :=
                setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
                  rw [hdiv_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hy.2]
              have hE_int : ∫ y in E_set, fderivDivergence Wj y =
                  ∫ y in E_set, ⟪gradient ψ y, ballGrad (r j) (x j) y⟫_ℝ :=
                setIntegral_congr_fun hE_meas fun y hy ↦ by
                  rw [hdiv_eq, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
              have hball : ∫ y in E_set, ⟪gradient ψ y, ballGrad (r j) (x j) y⟫_ℝ =
                  ∫ y in Metric.ball (0 : E) R, fderivDivergence Wj y := by linarith
              rw [hball, hgg]
              refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
              have hny : R₀ < ‖y‖ := (mem_sphere_zero_iff_norm.mp hy) ▸ hR
              have hyK : y ∉ K := fun h ↦
                (mem_closedBall_zero_iff.1 (hR₁ (Or.inr h))).not_gt
                  (by linarith [le_max_left R₁ 1])
              have hyB : y ∉ Metric.closedBall (x j) (r j) := fun h ↦
                hyK (mem_iUnion.mpr ⟨j, h⟩)
              have hyts : y ∉ tsupport ψ := fun h ↦
                (mem_closedBall_zero_iff.1 (hR₁ (Or.inl h))).not_gt
                  (by linarith [le_max_left R₁ 1])
              dsimp only [Wj]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hyB),
                image_eq_zero_of_notMem_tsupport hyts, zero_sub, neg_one_smul]
            exact tendsto_nhds_unique
              (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨R₀ + 1, fun R hR ↦
                hball_eq R (by linarith)⟩))
              (tendsto_flux_ballGrad hd (hr j) (x j))
        have hψ_cont : Continuous (gradient ψ) :=
          (InnerProductSpace.toDual ℝ E).symm.continuous.comp
            ((hψ_cd.of_le (by simp)).continuous_fderiv one_ne_zero)
        have hC_eq : ∫ y in E_set, ⟪gradient ψ y, gradV y⟫_ℝ = S := by
          have hint_j : ∀ j : Fin k,
              IntegrableOn (fun y ↦ ⟪gradient ψ y, ballGrad (r j) (x j) y⟫_ℝ) E_set volume :=
            fun j ↦ (hψ_cont.continuousOn.inner fun y hy ↦
              (contDiffAt_ballGrad (r j) (fun h ↦ hE_sub_K hy
                (mem_iUnion.mpr ⟨j, by rw [h]; exact mem_closedBall_self (hr j).le⟩)
                )).continuousAt.continuousWithinAt).integrableOn_compact hE_cpt
          have heq_sum : (fun y ↦ ⟪gradient ψ y, gradV y⟫_ℝ) =
              fun y ↦ ∑ j : Fin k, ⟪gradient ψ y, ballGrad (r j) (x j) y⟫_ℝ := by
            ext y; dsimp only [gradV]; rw [inner_sum]
          rw [heq_sum, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
          exact Finset.sum_congr rfl fun j _ ↦ hflux_j j
        have hφ_int : Integrable (fun y ↦ ‖fderiv ℝ (φ : E → ℝ) y‖ ^ 2) volume :=
          testFun_integrable_norm_fderiv_sq φ
        have hA_le : ∫ y in E_set, ‖gradient ψ y‖ ^ 2 ≤ (1 + 2 * δ) ^ 2 * I_φ :=
          ((setIntegral_mono_on ((hψ_cont.norm.pow 2).continuousOn.integrableOn_compact hE_cpt)
            (hφ_int.const_mul _).integrableOn hE_meas fun y _ ↦ by
              rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hψ_grad y) 2).trans_eq
            (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hφ_int (Eventually.of_forall fun _ ↦ sq_nonneg _))
              (sq_nonneg _))
        have hB_le : ∫ y in E_set, ‖gradV y‖ ^ 2 ≤ (1 + η) * S :=
          (setIntegral_mono_set hgradV_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
            hE_sub_K.eventuallySubset).trans hcross
        have hgradV_E := hgradV_cont E_set hE_sub_K
        exact cauchy_schwarz_setIntegral_sq hE_meas
          ((hψ_cont.norm.pow 2).continuousOn.integrableOn_compact hE_cpt)
          ((hgradV_E.norm.pow 2).integrableOn_compact hE_cpt)
          ((hψ_cont.continuousOn.inner hgradV_E).integrableOn_compact hE_cpt)
          hA_le hB_le hC_eq.ge hS_pos
    have hlim_δ : Tendsto (fun δ : ℝ ↦ (1 + 2 * δ) ^ 2 * ((1 + η) * I_φ)) (𝓝[>] (0 : ℝ))
        (𝓝 ((1 + η) * I_φ)) := by
      simpa using ((by fun_prop : Continuous fun δ : ℝ ↦
        (1 + 2 * δ) ^ 2 * ((1 + η) * I_φ)).tendsto 0).mono_left nhdsWithin_le_nhds
    have hS_le : S ≤ (1 + η) * I_φ := ge_of_tendsto hlim_δ
      (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun δ hδ ↦
        le_of_mul_le_mul_right (by linarith [hdelta δ hδ]) hS_pos))
    have hprod_eq : (1 - ε) * (1 + η) = 1 := by
      dsimp only [η]; field_simp [(sub_pos.mpr hε1).ne']; ring
    calc (1 - ε) * S ≤ (1 - ε) * ((1 + η) * I_φ) :=
          mul_le_mul_of_nonneg_left hS_le (sub_nonneg.mpr hε1.le)
      _ = I_φ := by rw [← mul_assoc, hprod_eq, one_mul]
  have hcap_enn : ENNReal.ofReal ((1 - ε) * S) ≤ dirichletCapacity (volume : Measure E) K ⊤ := by
    rw [dirichletCapacity_def]
    refine le_sInf fun c ⟨φ, hφ, hc⟩ ↦ ?_
    rw [hc, TauCeti.Wiener.setLIntegral_enorm_fderiv_sq_eq_ofReal_integral]
    exact ENNReal.ofReal_le_ofReal (hcap_le φ hφ)
  exact (ENNReal.ofReal_le_iff_le_toReal
    (dirichletCapacity_lt_top_of_isBounded hK_cpt.isBounded).ne).mp hcap_enn

/-- **Asymptotic additivity of Dirichlet $2$-capacity for well-separated closed balls.** For
dimension $d \ge 3$, prescribed radii $r_1, \dots, r_k > 0$, and tolerance $\varepsilon > 0$,
there exists a threshold $D > 0$ such that any centers $x_1, \dots, x_k \in \mathbb{R}^d$ with
pairwise distances $\|x_i - x_j\| \ge D$ ($i \ne j$) satisfy
$(1 - \varepsilon)\sum_{j=1}^k \mathrm{cap}(\overline{B}(x_j, r_j); \mathbb{R}^d) \le
\mathrm{cap}(\bigcup_{j=1}^k \overline{B}(x_j, r_j); \mathbb{R}^d)$. -/
theorem exists_sep_near_additive_dirichletCapacity_balls {d : ℕ} (hd : 3 ≤ d) {k : ℕ}
    (r : Fin k → ℝ) (hr : ∀ j, 0 < r j) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : Fin k → EuclideanSpace ℝ (Fin d),
      (∀ i j, i ≠ j → D ≤ ‖x i - x j‖) →
        (1 - ε) * ∑ j, (dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (Metric.closedBall (x j) (r j)) ⊤).toReal ≤
          (dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d)))
            (⋃ j, Metric.closedBall (x j) (r j)) ⊤).toReal := by
  let E := EuclideanSpace ℝ (Fin d)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, one_pos, fun _ _ ↦ ?_⟩; simp
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨1, one_pos, fun x _ ↦ ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε1)
      (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).trans ENNReal.toReal_nonneg
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  set ω₀ := volume.real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω₀ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set S₀ : ℝ := ∑ j : Fin k, r j ^ (d - 2) * ((d : ℝ) * ((d : ℝ) - 2) * ω₀)
  have hS₀_pos : 0 < S₀ :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (pow_nonneg (hr j).le _) (by positivity))
      ⟨⟨0, hk⟩, Finset.mem_univ _, mul_pos (pow_pos (hr ⟨0, hk⟩) _) (by positivity)⟩
  set η : ℝ := ε / (1 - ε)
  have hη : 0 < η := div_pos hε (sub_pos.mpr hε1)
  let C_pair : Fin k → Fin k → ℝ := fun i j ↦
    let cᵢ := ((d : ℝ) - 2) * r i ^ (d - 2)
    let cⱼ := ((d : ℝ) - 2) * r j ^ (d - 2)
    2 * ((d : ℝ) * ω₀ * cᵢ * cⱼ * (2 : ℝ) ^ ((d : ℝ) - 2)) +
      (d : ℝ) * ((d : ℝ) - 2) * ω₀ * (r i ^ (2 * (d - 2)) + r j ^ (2 * (d - 2))) *
        (4 : ℝ) ^ ((d : ℝ) - 2)
  set C_cross : ℝ := ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, C_pair i j
  have htend : Tendsto (fun D : ℝ ↦ C_cross * D ^ (2 - (d : ℝ))) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun D : ℝ ↦ D ^ (2 - (d : ℝ))) atTop (𝓝 0) := by
      simpa [show -((d : ℝ) - 2) = 2 - (d : ℝ) by ring] using
        tendsto_rpow_neg_atTop (by linarith : 0 < (d : ℝ) - 2)
    simpa [mul_zero] using ht0.const_mul C_cross
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 (htend.eventually (Iio_mem_nhds (mul_pos hη hS₀_pos)))
  set D := max D₀ 1
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_right D₀ 1)
  refine ⟨D, hD, fun x hsep ↦ ?_⟩
  refine near_additive_lower_bound_of_balls hd hk r hr hε hε1 x ?_
  let K := ⋃ j : Fin k, Metric.closedBall (x j) (r j)
  have hK_cpt : IsCompact K := isCompact_iUnion fun j ↦ isCompact_closedBall (x j) (r j)
  have hKm : MeasurableSet Kᶜ := hK_cpt.isClosed.isOpen_compl.measurableSet
  have hS_eq : (∑ j : Fin k, (dirichletCapacity (volume : Measure E)
      (Metric.closedBall (x j) (r j)) ⊤).toReal) = S₀ := Finset.sum_congr rfl fun j _ ↦ by
    rw [dirichletCapacity_closedBall_top hd (x j) (hr j).le,
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (hr j).le _) (by positivity))]
  rw [hS_eq]
  have hK_sub : ∀ j : Fin k, Kᶜ ⊆ (Metric.closedBall (x j) (r j))ᶜ := fun j ↦
    compl_subset_compl.mpr (subset_iUnion (fun i ↦ Metric.closedBall (x i) (r i)) j)
  have hdiag : ∀ i : Fin k,
      IntegrableOn (fun y ↦ ‖ballGrad (r i) (x i) y‖ ^ 2) Kᶜ volume ∧
      ∫ y in Kᶜ, ‖ballGrad (r i) (x i) y‖ ^ 2 ≤ r i ^ (d - 2) * ((d : ℝ) * ((d : ℝ) - 2) * ω₀) :=
    fun i ↦ by
      have hraw := integrableOn_norm_sq_ballGrad_compl hd (hr i) (x i)
      have hle : ∫ y in Kᶜ, ‖ballGrad (r i) (x i) y‖ ^ 2 ≤
          ∫ y in (Metric.closedBall (x i) (r i))ᶜ, ‖ballGrad (r i) (x i) y‖ ^ 2 :=
        setIntegral_mono_set hraw.1 (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (hK_sub i).eventuallySubset
      rw [hraw.2, dirichletCapacity_closedBall_top hd (x i) (hr i).le,
        ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (hr i).le _) (by positivity))] at hle
      exact ⟨hraw.1.mono_set (hK_sub i), hle⟩
  have hoff : ∀ i : Fin k, ∀ j ∈ Finset.univ.erase i,
      IntegrableOn (fun y ↦ ⟪ballGrad (r i) (x i) y, ballGrad (r j) (x j) y⟫_ℝ) Kᶜ volume ∧
      ∫ y in Kᶜ, ⟪ballGrad (r i) (x i) y, ballGrad (r j) (x j) y⟫_ℝ ≤
        C_pair i j * D ^ (2 - (d : ℝ)) := fun i j hj ↦
    ballGrad_cross_integral_le hd (hr i) (hr j) hD (x i) (x j)
      (hsep i j (Finset.ne_of_mem_erase hj).symm) hKm (hK_sub i) (hK_sub j)
  have hexp_pt : (fun y ↦ ‖∑ j : Fin k, ballGrad (r j) (x j) y‖ ^ 2) =
      fun y ↦ ∑ i : Fin k, ‖ballGrad (r i) (x i) y‖ ^ 2 +
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          ⟪ballGrad (r i) (x i) y, ballGrad (r j) (x j) y⟫_ℝ := by
    ext y
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ ⟪ballGrad (r i) (x i) y, ballGrad (r j) (x j) y⟫_ℝ) (Finset.mem_univ i),
      real_inner_self_eq_norm_sq]
  have hint_diag : IntegrableOn (fun y ↦ ∑ i : Fin k, ‖ballGrad (r i) (x i) y‖ ^ 2) Kᶜ volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hdiag i).1
  have hint_off : IntegrableOn (fun y ↦ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      ⟪ballGrad (r i) (x i) y, ballGrad (r j) (x j) y⟫_ℝ) Kᶜ volume :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum (Finset.univ.erase i) fun j hj ↦ (hoff i j hj).1
  rw [hexp_pt, MeasureTheory.integral_add hint_diag hint_off,
    integral_finsetSum Finset.univ fun i _ ↦ (hdiag i).1,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum (Finset.univ.erase i) fun j hj ↦ (hoff i j hj).1]
  have h1 : (∑ i : Fin k, ∫ y in Kᶜ, ‖ballGrad (r i) (x i) y‖ ^ 2) ≤ S₀ :=
    Finset.sum_le_sum fun i _ ↦ (hdiag i).2
  have h2 : (∑ i : Fin k, ∫ y in Kᶜ, ∑ j ∈ Finset.univ.erase i,
        ⟪ballGrad (r i) (x i) y, ballGrad (r j) (x j) y⟫_ℝ) ≤
      C_cross * D ^ (2 - (d : ℝ)) := by
    calc (∑ i : Fin k, ∫ y in Kᶜ, ∑ j ∈ Finset.univ.erase i,
          ⟪ballGrad (r i) (x i) y, ballGrad (r j) (x j) y⟫_ℝ)
        = ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
            ∫ y in Kᶜ, ⟪ballGrad (r i) (x i) y, ballGrad (r j) (x j) y⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j hj ↦ (hoff i j hj).1
      _ ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, C_pair i j * D ^ (2 - (d : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ (hoff i j hj).2
      _ = C_cross * D ^ (2 - (d : ℝ)) := by simp_rw [← Finset.sum_mul, C_cross]
  have hD_bound : C_cross * D ^ (2 - (d : ℝ)) ≤ η * S₀ := (hD₀ D (le_max_left D₀ 1)).le
  linarith

end NearAdditivity

end MeasureTheory

end
