module

public import
PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.BoundaryTangentialBase
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Holder.Algebra

import PaperLib.Analysis.Holder.HadamardComposition
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear

/-!
# Helpers for Higher-Order Boundary Tangential Difference-Quotient Bootstrap Step

Provides extracted modular helper lemmas (`step_hcont_jet4`, `step_hftc_jet4`,
`step_hdecomp_jet4`, `step_hG_loc_ex`, `step_hpde_eq`, `step_hrhs_bd`) supporting
`boundary_tangential_diffQuot_step` in `BoundaryTangentialStep`.

## Main declarations

* `TauCeti.PDE.step_hcont_jet4`
* `TauCeti.PDE.step_hftc_jet4`
* `TauCeti.PDE.step_hdecomp_jet4`
* `TauCeti.PDE.step_hG_loc_ex`
* `TauCeti.PDE.step_hpde_eq`
* `TauCeti.PDE.step_hrhs_bd`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open PaperLib.Analysis.Holder
open PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction Interval

variable {n : ℕ}

section TangentialStepHelpers

/-- Continuity of `y ↦ jet4Of u y t` on `EuclideanSpace ℝ (Fin n)` with respect to the
normed product topology. -/
lemma step_hcont_jet4 {τ : ℝ} {hτ : 0 < τ}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (t : Icc (0 : ℝ) τ) :
    @Continuous (EuclideanSpace ℝ (Fin n)) (BootJet4 n)
      (PiLp.topologicalSpace 2 _) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fun y ↦ jet4Of u y t) := by
  have hmetric : ∀ y (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ y', dist y' y < δ →
      dist (jet4Of u y' t) (jet4Of u y t) < ε := by
    intro y ε hε
    let K : ℝ := ((n : ℝ) + 6) * ‖u‖
    have hK : 0 ≤ K := by positivity
    refine ⟨(ε / (K + 1)) ^ (2 : ℕ), by positivity, fun y' hy' ↦ ?_⟩
    rw [dist_eq_norm] at hy' ⊢
    have h1 := holder_jet4Of_le_of_parabolicC2 u y' y t t
    have hpd : parabolicDist (y', t.val) (y, t.val) = ‖y' - y‖ := by
      rw [parabolicDist_def, sub_self, abs_zero, Real.sqrt_zero, add_zero]
    rw [hpd, ← Real.sqrt_eq_rpow] at h1
    have hsq : Real.sqrt ‖y' - y‖ < ε / (K + 1) :=
      (Real.sqrt_lt' (by positivity)).mpr hy'
    calc ‖jet4Of u y' t - jet4Of u y t‖
        ≤ K * Real.sqrt ‖y' - y‖ := h1
      _ ≤ (K + 1) * Real.sqrt ‖y' - y‖ :=
          mul_le_mul_of_nonneg_right (lt_add_one K).le (Real.sqrt_nonneg _)
      _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hsq (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact Metric.continuous_iff.mpr hmetric

/-- Fundamental theorem of calculus for `jet4Of` along tangential coordinate increments. -/
lemma step_hftc_jet4 (hn : 0 < n) {τ : ℝ} {hτ : 0 < τ}
    {r_cut r_mid r_hi h₀ : ℝ}
    (hrc2 : r_cut < r_mid) (hrc3 : r_mid < r_hi)
    (hh₀_1 : h₀ ≤ (r_hi - r_mid) / 2)
    {s : Fin n} (hs : s ≠ lastIdx hn) {h : ℝ} (hh_le : |h| ≤ h₀)
    (u u_s : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hu_s : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ,
        u_s (slabMk y t) = spatialFDerivL u (slabMk y t) (EuclideanSpace.single s 1))
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_cut)
    (hx_last : 0 ≤ x (lastIdx hn)) (t : Icc (0 : ℝ) τ) :
    jet4Of u (x + h • EuclideanSpace.single s 1) t - jet4Of u x t =
      h • ∫ θ in (0 : ℝ)..1, jet4Of u_s (x + (θ * h) • EuclideanSpace.single s 1) t := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  let U_op : Set (EuclideanSpace ℝ (Fin n)) :=
    ball (0 : EuclideanSpace ℝ (Fin n)) r_hi ∩ {y | 0 < y (lastIdx hn)}
  have hU_op : IsOpen U_op :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx hn)).continuous)
  have hshift_in_hi : ∀ x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_cut,
      ∀ θ ∈ Icc (0 : ℝ) 1,
      x' + (θ * h) • e_s ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi := fun x' hx' θ hθ ↦ by
    rw [mem_closedBall, dist_zero_right] at hx'
    rw [mem_ball, dist_zero_right]
    calc ‖x' + (θ * h) • e_s‖ ≤ ‖x'‖ + ‖(θ * h) • e_s‖ := norm_add_le _ _
      _ = ‖x'‖ + |θ| * |h| := by rw [norm_smul, Real.norm_eq_abs, abs_mul, he_norm, mul_one]
      _ ≤ r_cut + 1 * h₀ := by gcongr; rw [abs_of_nonneg hθ.1]; exact hθ.2
      _ < r_hi := by linarith [hh₀_1, hrc2, hrc3]
  by_cases hxp : 0 < x (lastIdx hn)
  · have hγ_d : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt
        (fun τ : ℝ ↦ jet4Of u (x + (τ * h) • e_s) t)
        (h • jet4Of u_s (x + (θ * h) • e_s) t) θ := fun θ hθ ↦ by
      have hmem : x + (θ * h) • e_s ∈ U_op :=
        ⟨hshift_in_hi x hx θ hθ, by simpa [e_s, hs.symm] using hxp⟩
      have hd_j := hasDerivAt_jet4Of_of_single_coordDeriv hU_op s
        (fun y hy t' ↦ hu_s y hy.1 hy.2.le t') hmem t
      have hτ' : HasDerivAt (fun τ : ℝ ↦ (τ - θ) * h) h θ := by
        simpa using ((hasDerivAt_id θ).sub_const θ).mul_const h
      refine (hd_j.scomp_of_eq θ hτ' (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ ?_)
      dsimp only [Function.comp_def]
      rw [add_assoc, ← add_smul, show θ * h + (τ - θ) * h = τ * h by ring]
    have hcont_c : @Continuous ℝ (BootJet4 n) _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (fun θ : ℝ ↦ h • jet4Of u_s (x + (θ * h) • e_s) t) :=
      ((step_hcont_jet4 u_s t).comp (continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const))).const_smul h
    have hcont_u : @ContinuousOn ℝ (BootJet4 n) _
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (fun θ : ℝ ↦ jet4Of u (x + (θ * h) • e_s) t) (Icc 0 1) :=
      ((step_hcont_jet4 u t).comp (continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const))).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont_u
      (fun θ hθ ↦ hγ_d θ ⟨hθ.1.le, hθ.2.le⟩) (hcont_c.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_smul,
      (show x + ((1 : ℝ) * h) • e_s = x + h • e_s by rw [one_mul]),
      (show x + ((0 : ℝ) * h) • e_s = x by rw [zero_mul, zero_smul, add_zero])] at hftc
    exact hftc.symm
  · have hx_dist : ‖x‖ ≤ r_cut := by simpa [mem_closedBall, dist_zero_right] using hx
    let e_last : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx hn) 1
    have he_last_norm : ‖e_last‖ = 1 := by simp [e_last]
    let δ_s : ℝ := (r_mid - r_cut) / 2
    have hδ_s : 0 < δ_s := half_pos (sub_pos.mpr hrc2)
    let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ x + (δ_s / ((m : ℝ) + 2)) • e_last
    have hseq_pos : ∀ m : ℕ, 0 < (seq m) (lastIdx hn) := fun m ↦ by
      simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_last, PiLp.single_apply,
        ↓reduceIte, mul_one]
      have hpos : 0 < δ_s / ((m : ℝ) + 2) := by positivity
      linarith [hx_last, hpos]
    have hseq_lim : Tendsto seq atTop (𝓝 x) := by
      have h0 : Tendsto (fun m : ℕ ↦ δ_s / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add (h0.smul_const e_last)
    have hcont_L : @Continuous (EuclideanSpace ℝ (Fin n)) (BootJet4 n)
        (PiLp.topologicalSpace 2 _) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (fun z ↦ jet4Of u (z + h • e_s) t - jet4Of u z t) :=
      ((step_hcont_jet4 u t).comp (continuous_id.add continuous_const)).sub (step_hcont_jet4 u t)
    have hcont_p : @Continuous (EuclideanSpace ℝ (Fin n) × ℝ) (BootJet4 n)
        instTopologicalSpaceProd PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (Function.uncurry fun z (θ : ℝ) ↦ jet4Of u_s (z + (θ * h) • e_s) t) :=
      (step_hcont_jet4 u_s t).comp (continuous_fst.add
        ((continuous_snd.mul (continuous_const (y := h))).smul (continuous_const (y := e_s))))
    have hcont_R : @Continuous (EuclideanSpace ℝ (Fin n)) (BootJet4 n)
        (PiLp.topologicalSpace 2 _) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (fun z ↦ h • ∫ θ in (0 : ℝ)..1, jet4Of u_s (z + (θ * h) • e_s) t) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hcont_p 0 1).const_smul h
    have hseq_mid : ∀ m : ℕ,
        seq m ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_mid := fun m ↦ by
      rw [mem_closedBall, dist_zero_right]
      have hm_lt : δ_s / ((m : ℝ) + 2) ≤ δ_s :=
        div_le_self hδ_s.le (by linarith [show (0 : ℝ) ≤ m by positivity])
      calc ‖seq m‖ ≤ ‖x‖ + ‖(δ_s / ((m : ℝ) + 2)) • e_last‖ := norm_add_le _ _
        _ ≤ r_cut + δ_s := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he_last_norm, mul_one]
            linarith
        _ ≤ r_mid := by dsimp only [δ_s]; linarith
    have hpos_mid : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_mid,
        0 < z (lastIdx hn) →
        jet4Of u (z + h • e_s) t - jet4Of u z t =
          h • ∫ θ in (0 : ℝ)..1, jet4Of u_s (z + (θ * h) • e_s) t := fun z hz hz_pos ↦ by
      have hγ_d : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt
          (fun τ : ℝ ↦ jet4Of u (z + (τ * h) • e_s) t)
          (h • jet4Of u_s (z + (θ * h) • e_s) t) θ := fun θ hθ ↦ by
        have hzm : z + (θ * h) • e_s ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi := by
          rw [mem_closedBall, dist_zero_right] at hz
          rw [mem_ball, dist_zero_right]
          calc ‖z + (θ * h) • e_s‖ ≤ ‖z‖ + ‖(θ * h) • e_s‖ := norm_add_le _ _
            _ = ‖z‖ + |θ| * |h| := by
                rw [norm_smul, Real.norm_eq_abs, abs_mul, he_norm, mul_one]
            _ ≤ r_mid + 1 * h₀ := by gcongr; rw [abs_of_nonneg hθ.1]; exact hθ.2
            _ < r_hi := by linarith [hh₀_1, hrc3]
        have hmem : z + (θ * h) • e_s ∈ U_op :=
          ⟨hzm, by simpa [e_s, hs.symm] using hz_pos⟩
        have hd_j := hasDerivAt_jet4Of_of_single_coordDeriv hU_op s
          (fun y hy t' ↦ hu_s y hy.1 hy.2.le t') hmem t
        have hτ' : HasDerivAt (fun τ : ℝ ↦ (τ - θ) * h) h θ := by
          simpa using ((hasDerivAt_id θ).sub_const θ).mul_const h
        refine (hd_j.scomp_of_eq θ hτ' (by ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun τ ↦ ?_)
        dsimp only [Function.comp_def]
        rw [add_assoc, ← add_smul, show θ * h + (τ - θ) * h = τ * h by ring]
      have hcont_c : @Continuous ℝ (BootJet4 n) _
          PseudoMetricSpace.toUniformSpace.toTopologicalSpace
          (fun θ : ℝ ↦ h • jet4Of u_s (z + (θ * h) • e_s) t) :=
        ((step_hcont_jet4 u_s t).comp (continuous_const.add
          ((continuous_id.mul continuous_const).smul continuous_const))).const_smul h
      have hcont_u : @ContinuousOn ℝ (BootJet4 n) _
          PseudoMetricSpace.toUniformSpace.toTopologicalSpace
          (fun θ : ℝ ↦ jet4Of u (z + (θ * h) • e_s) t) (Icc 0 1) :=
        ((step_hcont_jet4 u t).comp (continuous_const.add
          ((continuous_id.mul continuous_const).smul continuous_const))).continuousOn
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont_u
        (fun θ hθ ↦ hγ_d θ ⟨hθ.1.le, hθ.2.le⟩) (hcont_c.intervalIntegrable 0 1)
      rw [intervalIntegral.integral_smul,
        (show z + ((1 : ℝ) * h) • e_s = z + h • e_s by rw [one_mul]),
        (show z + ((0 : ℝ) * h) • e_s = z by rw [zero_mul, zero_smul, add_zero])] at hftc
      exact hftc.symm
    let L : BootJet4 n := jet4Of u (x + h • e_s) t - jet4Of u x t
    let R : BootJet4 n := h • ∫ θ in (0 : ℝ)..1, jet4Of u_s (x + (θ * h) • e_s) t
    have htL : @Tendsto ℕ (BootJet4 n)
        (fun m ↦ jet4Of u (seq m + h • e_s) t - jet4Of u (seq m) t) atTop
        (@nhds (BootJet4 n) PseudoMetricSpace.toUniformSpace.toTopologicalSpace L) :=
      (hcont_L.continuousAt (x := x)).tendsto.comp hseq_lim
    have htR : @Tendsto ℕ (BootJet4 n)
        (fun m ↦ jet4Of u (seq m + h • e_s) t - jet4Of u (seq m) t) atTop
        (@nhds (BootJet4 n) PseudoMetricSpace.toUniformSpace.toTopologicalSpace R) :=
      ((hcont_R.continuousAt (x := x)).tendsto.comp hseq_lim).congr'
        (Eventually.of_forall fun m ↦ (hpos_mid (seq m) (hseq_mid m) (hseq_pos m)).symm)
    have hdist_le : ∀ ε : ℝ, 0 < ε → dist L R < ε := fun ε hε ↦ by
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htL) (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htR) (ε / 2) (half_pos hε)
      let N := max N₁ N₂
      calc dist L R ≤ dist L (jet4Of u (seq N + h • e_s) t - jet4Of u (seq N) t) +
            dist (jet4Of u (seq N + h • e_s) t - jet4Of u (seq N) t) R := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add
            (by rw [dist_comm]; exact hN₁ N (le_max_left _ _)) (hN₂ N (le_max_right _ _))
        _ = ε := add_halves ε
    change L = R
    exact dist_le_zero.mp (le_of_forall_pos_lt_add fun ε hε ↦ by
      rw [zero_add]
      exact hdist_le ε hε)

/-- Basis decomposition of `(0, jet4Of u z t)` in `EuclideanSpace ℝ (Fin n) × BootJet4 n`. -/
lemma step_hdecomp_jet4 {τ : ℝ} {hτ : 0 < τ}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (z : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    ((0 : EuclideanSpace ℝ (Fin n)), jet4Of u z t) =
      u (slabMk z t) • ((0, 1, 0, 0) : EuclideanSpace ℝ (Fin n) × BootJet4 n) +
      ∑ i : Fin n, spatialFDerivL u (slabMk z t) (EuclideanSpace.single i 1) •
        ((0, 0, EuclideanSpace.single i 1, 0) : EuclideanSpace ℝ (Fin n) × BootJet4 n) +
      ∑ i : Fin n, ∑ j : Fin n,
        spatialSecondFDerivL u (slabMk z t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) •
          ((0, 0, 0, Matrix.single i j 1) : EuclideanSpace ℝ (Fin n) × BootJet4 n) := by
  have hgrad : gradient (fun z' ↦ u (slabMk z' t)) z =
      ∑ i : Fin n, spatialFDerivL u (slabMk z t) (EuclideanSpace.single i 1) •
        EuclideanSpace.single i (1 : ℝ) := by
    ext k'
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply]
    rw [Finset.sum_eq_single k']
    · simp only [↓reduceIte, mul_one]
      rw [← gradOfCLM_fderiv, (u.hasSpatialFDerivAt t z).fderiv, gradOfCLM_apply]
    · intro i _ hik; simp [hik.symm]
    · intro hk'; exact (hk' (Finset.mem_univ k')).elim
  have hhess : hessianMatrix (fun z' ↦ u (slabMk z' t)) z =
      ∑ i : Fin n, ∑ j : Fin n, spatialSecondFDerivL u (slabMk z t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) •
        Matrix.single i j (1 : ℝ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [and_self, ↓reduceIte, mul_one, hessianMatrix_apply]
        have hfd_eq : fderiv ℝ (fun z' ↦ u (slabMk z' t)) =
            fun z' ↦ spatialFDerivL u (slabMk z' t) :=
          funext fun z' ↦ (u.hasSpatialFDerivAt t z').fderiv
        rw [hfd_eq, (u.hasSpatialSecondFDerivAt t z).fderiv]
      · intro j' _ hj'; simp [hj']
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro i' _ hi'; simp [hi']
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hfst : ∀ {A B : Type} [AddCommMonoid A] [AddCommMonoid B] (f : Fin n → A × B),
      (∑ i : Fin n, f i).1 = ∑ i : Fin n, (f i).1 :=
    fun f ↦ map_sum (AddMonoidHom.fst _ _) f Finset.univ
  have hsnd : ∀ {A B : Type} [AddCommMonoid A] [AddCommMonoid B] (f : Fin n → A × B),
      (∑ i : Fin n, f i).2 = ∑ i : Fin n, (f i).2 :=
    fun f ↦ map_sum (AddMonoidHom.snd _ _) f Finset.univ
  apply Prod.ext
  · simp only [Prod.fst_add, hfst]
    simp
  · apply Prod.ext
    · simp only [jet4Of_apply, Prod.snd_add, Prod.fst_add, hsnd, hfst]
      simp
    · apply Prod.ext
      · simp only [jet4Of_apply, Prod.snd_add, Prod.fst_add, hsnd, hfst]
        simp [hgrad]
      · simp only [jet4Of_apply, Prod.snd_add, hsnd]
        simp [hhess]

/-- Uniform `C^{0, 1/2}` cutoff bounds for shifted `evalTangLowerGrid` evaluations. -/
lemma step_hG_loc_ex (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ)
    {r_cut h₀ R_x M_norm_W : ℝ}
    (hRx_nn : 0 ≤ R_x) (hMW_nn : 0 ≤ M_norm_W)
    (hRx_ge : r_cut + 1 + h₀ ≤ R_x)
    (χs_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (χ_s : EuclideanSpace ℝ (Fin n) → ℝ)
    (hχshs_eq : ∀ p, χs_hs p = χ_s p.val.space)
    (hχs_01 : ∀ x, 0 ≤ χ_s x ∧ χ_s x ≤ 1)
    (hχs_supp : tsupport χ_s ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_cut)
    (W : List (Fin n) → ℕ →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (k : ℕ) (L : List (Fin n))
    (hW_mem_le_A : ∀ (l : Fin (L.length + 1)) (σ : Fin l.val → Fin n) (j : Fin k),
      ‖W (List.ofFn σ) j.val‖ ≤ M_norm_W)
    (hW_mem_le_B : ∀ (l : Fin L.length) (σ : Fin l.val → Fin n),
      ‖W (List.ofFn σ) k‖ ≤ M_norm_W)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ h₀) :
    (∀ p, ‖χ_s p.val.space • evalTangLowerGrid hn W L.length k
      (hsEvenAbs hn p.val.space + v) (slabTime p)‖ ≤ R_x + ((n : ℝ) + 2) * M_norm_W) ∧
    (∀ p q, ‖χ_s p.val.space • evalTangLowerGrid hn W L.length k
          (hsEvenAbs hn p.val.space + v) (slabTime p) -
        χ_s q.val.space • evalTangLowerGrid hn W L.length k
          (hsEvenAbs hn q.val.space + v) (slabTime q)‖ ≤
      (2 * (R_x + ((n : ℝ) + 2) * M_norm_W) + ‖χs_hs‖ * (R_x + ((n : ℝ) + 2) * M_norm_W) +
        (1 + ((n : ℝ) + 6) * M_norm_W)) * dist p q ^ (1 / 2 : ℝ)) := by
  let R_G : ℝ := R_x + ((n : ℝ) + 2) * M_norm_W
  have hRG_nn : 0 ≤ R_G := by positivity
  let H_G_raw : ℝ := 1 + ((n : ℝ) + 6) * M_norm_W
  have hHG_raw_nn : 0 ≤ H_G_raw := by positivity
  have hhs_lip : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n),
      ‖hsEvenAbs hn y₁ - hsEvenAbs hn y₂‖ ≤ ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    simpa [dist_eq_norm] using (lipschitzWith_hsEvenAbs hn).dist_le_mul y₁ y₂
  have hbd : ∀ p, p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r_cut + 1) →
      ‖evalTangLowerGrid hn W L.length k (hsEvenAbs hn p.val.space + v) (slabTime p)‖ ≤ R_G :=
    fun p hp ↦ by
    rw [evalTangLowerGrid_apply, Prod.norm_def]
    have hx1 : ‖hsEvenAbs hn p.val.space + v‖ ≤ R_x := by
      rw [mem_closedBall, dist_zero_right] at hp
      calc ‖hsEvenAbs hn p.val.space + v‖
          ≤ ‖hsEvenAbs hn p.val.space‖ + ‖v‖ := norm_add_le _ _
        _ = ‖p.val.space‖ + ‖v‖ := by rw [hsEvenAbs_norm_eq]
        _ ≤ (r_cut + 1) + h₀ := by linarith
        _ ≤ R_x := hRx_ge
    refine max_le (hx1.trans (by dsimp only [R_G]; nlinarith)) ?_
    rw [Prod.norm_def]
    refine max_le (pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun l ↦
      pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun σ ↦
      pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun j ↦ ?_)
      (pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun l ↦
        pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun σ ↦ ?_)
    · dsimp only
      split_ifs
      · exact (norm_jet4Of_le_of_parabolicC2 _ _ _).trans
          (by dsimp only [R_G]; nlinarith [hW_mem_le_A l σ j, hRx_nn])
      · simpa using hRG_nn
    · dsimp only
      split_ifs
      · exact (norm_jet4Of_le_of_parabolicC2 _ _ _).trans
          (by dsimp only [R_G]; nlinarith [hW_mem_le_B l σ, hRx_nn])
      · simpa using hRG_nn
  have hhold : ∀ p q, dist p q < 1 →
      p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r_cut + 1) →
      q.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r_cut + 1) →
      ‖evalTangLowerGrid hn W L.length k (hsEvenAbs hn p.val.space + v) (slabTime p) -
        evalTangLowerGrid hn W L.length k (hsEvenAbs hn q.val.space + v) (slabTime q)‖ ≤
        H_G_raw * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := fun p q h1 _ _ ↦ by
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
    have hle_rpow : dist p q ≤ dist p q ^ (1 / 2 : ℝ) := by
      calc dist p q = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ dist p q ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h1.le (by norm_num) (by norm_num)
    have hdx : ‖(hsEvenAbs hn p.val.space + v) - (hsEvenAbs hn q.val.space + v)‖ ≤ dist p q := by
      rw [show (hsEvenAbs hn p.val.space + v) - (hsEvenAbs hn q.val.space + v) =
          hsEvenAbs hn p.val.space - hsEvenAbs hn q.val.space by abel]
      refine (hhs_lip p.val.space q.val.space).trans ?_
      rw [dist_slab_eq_parabolicDist, parabolicDist_def]
      exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    rw [evalTangLowerGrid_apply, evalTangLowerGrid_apply, Prod.norm_def]
    refine max_le ((hdx.trans hle_rpow).trans (by
      dsimp only [H_G_raw]
      exact le_mul_of_one_le_left (Real.rpow_nonneg dist_nonneg _) (by nlinarith))) ?_
    rw [Prod.norm_def]
    have hpd : ∀ u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
        ‖jet4Of u (hsEvenAbs hn p.val.space + v) (slabTime p) -
          jet4Of u (hsEvenAbs hn q.val.space + v) (slabTime q)‖ ≤
          ((n : ℝ) + 6) * ‖u‖ * dist p q ^ (1 / 2 : ℝ) := fun u ↦ by
      have hj := holder_jet4Of_le_of_parabolicC2 u (hsEvenAbs hn p.val.space + v)
        (hsEvenAbs hn q.val.space + v) (slabTime p) (slabTime q)
      have hpd0 : parabolicDist (hsEvenAbs hn p.val.space + v, (slabTime p).val)
            (hsEvenAbs hn q.val.space + v, (slabTime q).val) ≤ dist p q := by
        rw [dist_slab_eq_parabolicDist, parabolicDist_def, parabolicDist_def]
        simp only [coe_slabTime,
          show (hsEvenAbs hn p.val.space + v) - (hsEvenAbs hn q.val.space + v) =
            hsEvenAbs hn p.val.space - hsEvenAbs hn q.val.space by abel]
        linarith [hhs_lip p.val.space q.val.space]
      exact hj.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hpd0 (by norm_num))
        (by positivity))
    refine max_le (pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun l ↦
      pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun σ ↦
      pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun j ↦ ?_)
      (pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun l ↦
        pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun σ ↦ ?_)
    · simp only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply]
      split_ifs
      · refine (hpd _).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
        dsimp only [H_G_raw]; nlinarith [hW_mem_le_A l σ j]
      · simp only [sub_self, norm_zero]
        exact mul_nonneg hHG_raw_nn (Real.rpow_nonneg dist_nonneg _)
    · simp only [Prod.snd_sub, Pi.sub_apply]
      split_ifs
      · refine (hpd _).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
        dsimp only [H_G_raw]; nlinarith [hW_mem_le_B l σ]
      · simp only [sub_self, norm_zero]
        exact mul_nonneg hHG_raw_nn (Real.rpow_nonneg dist_nonneg _)
  simpa only [Real.one_rpow, div_one, show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num] using
    holder_cutoff_smul_of_bound (hπ := lipschitzWith_slabSpace) 0 r_cut (hδ := zero_lt_one)
      hRG_nn hHG_raw_nn χs_hs χ_s (fun p ↦ hχshs_eq p) hχs_01 hχs_supp
      (fun p ↦ evalTangLowerGrid hn W L.length k (hsEvenAbs hn p.val.space + v) (slabTime p))
      hbd hhold

private lemma step_symm_doubleSum_eq (A S : Fin n → Fin n → ℝ) (hS : ∀ i j, S j i = S i j) :
    ∑ i : Fin n, ∑ j : Fin n, ((1 / 2 : ℝ) * (A i j + A j i)) * S i j =
      ∑ i : Fin n, ∑ j : Fin n, A i j * S i j := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, ((1 / 2 : ℝ) * (A i j + A j i)) * S i j =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, A i j * S i j) +
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, A j i * S i j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i : Fin n, ∑ j : Fin n, A j i * S i j =
      ∑ i : Fin n, ∑ j : Fin n, A i j * S i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hS i j]
  rw [h1, h2]; ring

/-- Pointwise linearized PDE identity for the localized tangential difference quotient `u_h` on
`(closedBall 0 r_out ∩ {y | 0 ≤ y (lastIdx hn)}) × [0, τ]`. -/
lemma step_hpde_eq (hn : 0 < n) {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    {τ : ℝ} (hτ : 0 < τ) {r_out r_cut r_mid r_hi h₀ : ℝ}
    (hrc1 : r_out < r_cut) (hrc2 : r_cut < r_mid) (hrc3 : r_mid < r_hi)
    (hh₀_3 : h₀ ≤ (r_mid - r_cut) / 2)
    (W W_succ : List (Fin n) → ℕ →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (k : ℕ) (L : List (Fin n)) (hk : k = 0 → 0 < L.length)
    (hw_dt : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, W_succ L k (slabMk y t) = timeDerivL (W L k) (slabMk y t))
    (hw_pde : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ,
        W_succ L k (slabMk y t) =
          fderiv ℝ F_ext (bootJetOf (W [] 0) y t) (0, jet4Of (W L k) y t) +
          lowerPDEForcing F_ext k L hk (evalTangLowerGrid hn W L.length k y t))
    {s : Fin n} (hs : s ≠ lastIdx hn) {h : ℝ} (hh_le : |h| ≤ h₀)
    (χ χ_s : EuclideanSpace ℝ (Fin n) → ℝ)
    (hχs_1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out, χ_s x = 1)
    (w_χ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hwχ_eq : ∀ p, w_χ p = χ p.val.space) (hwχ_dt : timeDerivL w_χ = 0)
    (χ_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hχhs_eq : ∀ p, χ_hs p = χ p.val.space)
    (dχ_hs : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdχ_hs : ∀ i p, dχ_hs i p = spatialFDerivL w_χ p (EuclideanSpace.single i 1))
    (ddχ_hs : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hddχ_hs : ∀ i j p, ddχ_hs i j p =
      spatialSecondFDerivL w_χ p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (Y₀_loc Y₀_h_loc : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →
      EuclideanSpace ℝ (Fin n) × BootJet4 n)
    (hY₀_loc_def : ∀ p, Y₀_loc p = χ_s p.val.space • bootJetOf (W [] 0) (hsEvenAbs hn p.val.space)
      (slabTime p))
    (hY₀_h_loc_def : ∀ p, Y₀_h_loc p = χ_s p.val.space •
      bootJetOf (W [] 0) (hsEvenAbs hn p.val.space + h • EuclideanSpace.single s 1)
        (slabTime p))
    (G_loc_1 G_loc_2 : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → LowerGrid n L.length k)
    (hG1_def : ∀ p, G_loc_1 p = χ_s p.val.space • evalTangLowerGrid hn W L.length k
      (hsEvenAbs hn p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
    (hG2_def : ∀ p, G_loc_2 p = χ_s p.val.space • evalTangLowerGrid hn W L.length k
      (hsEvenAbs hn p.val.space) (slabTime p))
    (B₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₂ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (A_hs a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hB₁_eq : ∀ p, B₁ p = fderiv ℝ F_ext (Y₀_loc p) (0, 1, 0, 0))
    (hB₂_eq : ∀ i p, B₂ i p = fderiv ℝ F_ext (Y₀_loc p) (0, 0, EuclideanSpace.single i 1, 0))
    (hA_eq : ∀ i j p, A_hs i j p = fderiv ℝ F_ext (bootJetOf (W [] 0) p.val.space (slabTime p))
      (0, 0, 0, Matrix.single i j 1))
    (ha_def : ∀ i j, a i j = (1 / 2 : ℝ) • (A_hs i j + A_hs j i))
    (dF₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dF₂ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dF_R : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdF₁_eq : ∀ p, dF₁ p = h⁻¹ * (fderiv ℝ F_ext (Y₀_h_loc p) (0, 1, 0, 0) -
      fderiv ℝ F_ext (Y₀_loc p) (0, 1, 0, 0)))
    (hdF₂_eq : ∀ i p, dF₂ i p = h⁻¹ *
      (fderiv ℝ F_ext (Y₀_h_loc p) (0, 0, EuclideanSpace.single i 1, 0) -
        fderiv ℝ F_ext (Y₀_loc p) (0, 0, EuclideanSpace.single i 1, 0)))
    (hdFR_eq : ∀ i j p, dF_R i j p = h⁻¹ *
      (fderiv ℝ F_ext (Y₀_h_loc p) (0, 0, 0, Matrix.single i j 1) -
        fderiv ℝ F_ext (Y₀_loc p) (0, 0, 0, Matrix.single i j 1)))
    (dG : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdG_eval : ∀ p, dG p = h⁻¹ * (lowerPDEForcing F_ext k L hk (G_loc_1 p) -
      lowerPDEForcing F_ext k L hk (G_loc_2 p)))
    (dw : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hdw_def : dw = h⁻¹ •
      (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) (W L k) - W L k))
    (dw_val : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdw_val_def : dw_val = valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) dw)
    (dw_dx : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdw_dx_def : ∀ i, dw_dx i =
      HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
        (spatialFDerivHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) dw))
    (w_sh_val : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hw_sh_val_eq : ∀ p, w_sh_val p =
      W L k (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p)))
    (w_sh_dx : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hw_sh_dx_eq : ∀ i p, w_sh_dx i p =
      spatialFDerivL (W L k) (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        (EuclideanSpace.single i 1))
    (w_sh_dxx : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hw_sh_dxx_eq : ∀ i j p, w_sh_dxx i j p =
      spatialSecondFDerivL (W L k)
        (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (u_h : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hu_def : u_h = ContinuousLinearMap.compParabolicC2Holder₂
      (ContinuousLinearMap.mul ℝ ℝ) (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) w_χ dw) :
    ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        timeDerivL u_h (slabMk y t) -
          ∑ i : Fin n, ∑ j : Fin n, a i j (slabMk y t) *
            spatialSecondFDerivL u_h (slabMk y t)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          (χ_hs * (B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i +
              dF₁ * w_sh_val + ∑ i : Fin n, dF₂ i * w_sh_dx i +
              ∑ i : Fin n, ∑ j : Fin n, dF_R i j * w_sh_dxx i j + dG) -
            ∑ i : Fin n, ∑ j : Fin n, a i j *
              (dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val))
            (slabMk y t) := by
  intro y hy_in hy_last t
  let w := W L k
  let w₀ := W [] 0
  let p := slabMk y t
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  let B₁_v : EuclideanSpace ℝ (Fin n) × BootJet4 n := (0, 1, 0, 0)
  let B₂_v : Fin n → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun i ↦ (0, 0, EuclideanSpace.single i 1, 0)
  let v_R : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun i j ↦ (0, 0, 0, Matrix.single i j 1)
  let commTerm : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i j ↦
    dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val
  have hy_cut : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_cut :=
    mem_closedBall.mpr ((mem_closedBall.mp hy_in).trans hrc1.le)
  have hy_hi : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi :=
    closedBall_subset_ball (hrc2.trans hrc3) hy_cut
  have hy_shift : y + h • e_s ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi := by
    rw [mem_closedBall, dist_zero_right] at hy_cut
    rw [mem_ball, dist_zero_right]
    calc ‖y + h • e_s‖ ≤ ‖y‖ + ‖h • e_s‖ := norm_add_le _ _
      _ = ‖y‖ + |h| * ‖e_s‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ r_cut + h₀ * 1 := by rw [he_norm]; gcongr
      _ < r_hi := by linarith [hh₀_3, hrc2, hrc3]
  have hy_sh_last : 0 ≤ (y + h • e_s) (lastIdx hn) := by simp [hy_last, e_s, hs.symm]
  have hχs_one : χ_s y = 1 := hχs_1 y hy_in
  have heven_y : hsEvenAbs hn y = y := hsEvenAbs_of_nonneg hn hy_last
  have hY₀_p : Y₀_loc p = bootJetOf w₀ y t := by
    rw [hY₀_loc_def]; simp [p, hχs_one, heven_y, w₀]
  have hY₀_hp : Y₀_h_loc p = bootJetOf w₀ (y + h • e_s) t := by
    rw [hY₀_h_loc_def]; simp [p, hχs_one, heven_y, w₀, e_s]
  have hG1_p : G_loc_1 p = evalTangLowerGrid hn W L.length k (y + h • e_s) t := by
    rw [hG1_def]; simp [p, hχs_one, heven_y, e_s]
  have hG2_p : G_loc_2 p = evalTangLowerGrid hn W L.length k y t := by
    rw [hG2_def]; simp [p, hχs_one, heven_y]
  have hdw_val_p : ∀ q, dw_val q = dw q := fun q ↦ by rw [hdw_val_def, valueHolderL_apply]
  have hdw_dx_p : ∀ i q, dw_dx i q = spatialFDerivL dw q (EuclideanSpace.single i 1) := fun i q ↦ by
    rw [hdw_dx_def, HolderSpace.compLeftL_apply, ContinuousLinearMap.apply_apply,
      spatialFDerivHolderL_apply]
  let A_v : Fin n → Fin n → ℝ := fun i j ↦ A_hs i j p
  let U_v : Fin n → Fin n → ℝ := fun i j ↦
    spatialSecondFDerivL u_h p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  let D_v : Fin n → Fin n → ℝ := fun i j ↦
    spatialSecondFDerivL dw p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  let C_v : Fin n → Fin n → ℝ := fun i j ↦ commTerm i j p
  have ha_ev : ∀ i j, a i j p = (1 / 2 : ℝ) * (A_v i j + A_v j i) := fun i j ↦ by
    simp only [ha_def, HolderSpace.smul_apply, HolderSpace.add_apply, smul_eq_mul, A_v]
  have hut : timeDerivL u_h p = χ y * timeDerivL dw p := by
    rw [hu_def, ContinuousLinearMap.timeDerivL_compParabolicC2Holder₂,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply', hwχ_eq, space_slabMk,
      hwχ_dt, HolderSpace.zero_apply, zero_mul, add_zero]
  have huxx : ∀ i j, U_v i j = χ y * D_v i j + C_v i j := fun i j ↦ by
    dsimp only [U_v, D_v, C_v, commTerm]
    rw [hu_def, ContinuousLinearMap.spatialSecondFDerivL_compParabolicC2Holder₂]
    simp only [ContinuousLinearMap.mul_apply', hwχ_eq, p, space_slabMk, hdχ_hs, hddχ_hs,
      hdw_val_p, hdw_dx_p, HolderSpace.add_apply, HolderSpace.mul_apply]
    ring
  have hsymm_U : ∀ i j, U_v j i = U_v i j := fun i j ↦ by
    simpa [U_v, p, u_h.fderiv_fderiv_eq t y] using
      ((u_h.contDiff_spatialSlice t).contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have hsymm_C : ∀ i j, C_v j i = C_v i j := fun i j ↦ by
    have hsymm_wχ : spatialSecondFDerivL w_χ p
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
        spatialSecondFDerivL w_χ p
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      simpa [p, w_χ.fderiv_fderiv_eq t y] using
        ((w_χ.contDiff_spatialSlice t).contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    simp only [C_v, commTerm, HolderSpace.add_apply, HolderSpace.mul_apply, hddχ_hs, hsymm_wχ]
    ring
  have ha_U : ∑ i : Fin n, ∑ j : Fin n, a i j p * U_v i j =
      ∑ i : Fin n, ∑ j : Fin n, A_v i j * U_v i j := by
    simp_rw [ha_ev]; exact step_symm_doubleSum_eq A_v U_v hsymm_U
  have ha_C : ∑ i : Fin n, ∑ j : Fin n, a i j p * C_v i j =
      ∑ i : Fin n, ∑ j : Fin n, A_v i j * C_v i j := by
    simp_rw [ha_ev]; exact step_symm_doubleSum_eq A_v C_v hsymm_C
  have hdt_dw : timeDerivL dw p =
      h⁻¹ * (fderiv ℝ F_ext (bootJetOf w₀ (y + h • e_s) t) (0, jet4Of w (y + h • e_s) t) -
        fderiv ℝ F_ext (bootJetOf w₀ y t) (0, jet4Of w y t)) + dG p := by
    have hdt : timeDerivL dw p =
        h⁻¹ * (timeDerivL (W L k) (slabMk (y + h • e_s) t) - timeDerivL (W L k) (slabMk y t)) := by
      simp [hdw_def, p, e_s, HolderSpace.smul_apply, HolderSpace.sub_apply,
        timeDerivL_translateLIE, slabSpaceMap_slabMk, smul_eq_mul]
    have h1 : timeDerivL (W L k) (slabMk (y + h • e_s) t) =
        fderiv ℝ F_ext (bootJetOf w₀ (y + h • e_s) t) (0, jet4Of w (y + h • e_s) t) +
        lowerPDEForcing F_ext k L hk (evalTangLowerGrid hn W L.length k (y + h • e_s) t) := by
      rw [← hw_dt _ hy_shift hy_sh_last t, hw_pde _ hy_shift hy_sh_last t]
    have h2 : timeDerivL (W L k) (slabMk y t) =
        fderiv ℝ F_ext (bootJetOf w₀ y t) (0, jet4Of w y t) +
        lowerPDEForcing F_ext k L hk (evalTangLowerGrid hn W L.length k y t) := by
      rw [← hw_dt _ hy_hi hy_last t, hw_pde _ hy_hi hy_last t]
    rw [hdt, h1, h2, hdG_eval, hG1_p, hG2_p]
    ring
  have hdw_jet4 : ((0 : EuclideanSpace ℝ (Fin n)), jet4Of dw y t) =
      dw_val p • B₁_v + ∑ i : Fin n, dw_dx i p • B₂_v i +
      ∑ i : Fin n, ∑ j : Fin n, D_v i j • v_R i j := by
    simpa only [hdw_val_p, hdw_dx_p, D_v, p, B₁_v, B₂_v, v_R] using step_hdecomp_jet4 dw y t
  have hsh_jet4 : ((0 : EuclideanSpace ℝ (Fin n)), jet4Of w (y + h • e_s) t) =
      w_sh_val p • B₁_v + ∑ i : Fin n, w_sh_dx i p • B₂_v i +
      ∑ i : Fin n, ∑ j : Fin n, w_sh_dxx i j p • v_R i j := by
    simpa only [hw_sh_val_eq, hw_sh_dx_eq, hw_sh_dxx_eq, p, space_slabMk, slabTime_slabMk,
      B₁_v, B₂_v, v_R, e_s, w] using step_hdecomp_jet4 w (y + h • e_s) t
  have hdiff_jet : h⁻¹ • (((0 : EuclideanSpace ℝ (Fin n)), jet4Of w (y + h • e_s) t) -
      (0, jet4Of w y t)) = (0, jet4Of dw y t) := by
    rw [step_hdecomp_jet4 w (y + h • e_s) t, step_hdecomp_jet4 w y t, hdw_jet4]
    simp only [hdw_val_p, hdw_dx_p, D_v, p, hdw_def, add_sub_add_comm, ← Finset.sum_sub_distrib,
      ← sub_smul, smul_add, Finset.smul_sum, smul_smul, B₁_v, B₂_v, v_R, e_s, w]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (· • _) ?_)
      (Finset.sum_congr rfl fun i _ ↦ congrArg (· • _) ?_))
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg (· • _) ?_)
    · simp [translateLIE_apply, slabSpaceMap_slabMk, smul_eq_mul]
    · simp [spatialFDerivL_translateLIE, slabSpaceMap_slabMk, smul_eq_mul]
    · simp [spatialSecondFDerivL_translateLIE, slabSpaceMap_slabMk, smul_eq_mul]
  have hlin_split : h⁻¹ * (fderiv ℝ F_ext (bootJetOf w₀ (y + h • e_s) t)
        (0, jet4Of w (y + h • e_s) t) -
        fderiv ℝ F_ext (bootJetOf w₀ y t) (0, jet4Of w y t)) =
      B₁ p * dw_val p + ∑ i : Fin n, B₂ i p * dw_dx i p +
      ∑ i : Fin n, ∑ j : Fin n, A_v i j * D_v i j +
      dF₁ p * w_sh_val p + ∑ i : Fin n, dF₂ i p * w_sh_dx i p +
      ∑ i : Fin n, ∑ j : Fin n, dF_R i j p * w_sh_dxx i j p := by
    have h1 : fderiv ℝ F_ext (bootJetOf w₀ (y + h • e_s) t) (0, jet4Of w (y + h • e_s) t) -
        fderiv ℝ F_ext (bootJetOf w₀ y t) (0, jet4Of w y t) =
        fderiv ℝ F_ext (bootJetOf w₀ y t)
          ((0, jet4Of w (y + h • e_s) t) - (0, jet4Of w y t)) +
        (fderiv ℝ F_ext (bootJetOf w₀ (y + h • e_s) t) -
          fderiv ℝ F_ext (bootJetOf w₀ y t)) (0, jet4Of w (y + h • e_s) t) := by
      rw [map_sub, _root_.sub_apply]; ring
    rw [h1, mul_add, ← smul_eq_mul, ← map_smul, hdiff_jet, hdw_jet4, hsh_jet4]
    simp only [map_add, map_sum, map_smul, _root_.sub_apply, smul_eq_mul, mul_add,
      Finset.mul_sum]
    have hA_p : ∀ i j, fderiv ℝ F_ext (bootJetOf w₀ y t) (v_R i j) = A_v i j := fun i j ↦ by
      simp [A_v, hA_eq, p, w₀, v_R]
    have hB1_p : fderiv ℝ F_ext (bootJetOf w₀ y t) B₁_v = B₁ p := by rw [← hY₀_p, hB₁_eq]
    have hB2_p : ∀ i, fderiv ℝ F_ext (bootJetOf w₀ y t) (B₂_v i) = B₂ i p := fun i ↦ by
      rw [← hY₀_p, hB₂_eq]
    have ht1 : h⁻¹ * (w_sh_val p * (fderiv ℝ F_ext (bootJetOf w₀ (y + h • e_s) t) B₁_v - B₁ p)) =
        dF₁ p * w_sh_val p := by
      rw [hdF₁_eq, hY₀_hp, hY₀_p, hB1_p]; ring
    have ht2 : ∀ i, h⁻¹ * (w_sh_dx i p *
        (fderiv ℝ F_ext (bootJetOf w₀ (y + h • e_s) t) (B₂_v i) - B₂ i p)) =
        dF₂ i p * w_sh_dx i p := fun i ↦ by
      rw [hdF₂_eq, hY₀_hp, hY₀_p, hB2_p]; ring
    have ht3 : ∀ i j, h⁻¹ * (w_sh_dxx i j p *
        (fderiv ℝ F_ext (bootJetOf w₀ (y + h • e_s) t) (v_R i j) - A_v i j)) =
        dF_R i j p * w_sh_dxx i j p := fun i j ↦ by
      rw [hdFR_eq, hY₀_hp, hY₀_p, hA_p]; ring
    rw [hB1_p]
    simp_rw [hB2_p, hA_p, ht1, ht2, ht3]
    have hc1 : dw_val p * B₁ p = B₁ p * dw_val p := mul_comm _ _
    have hc2 : ∑ i, dw_dx i p * B₂ i p = ∑ i, B₂ i p * dw_dx i p :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hc3 : ∑ i, ∑ j, D_v i j * A_v i j = ∑ i, ∑ j, A_v i j * D_v i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hc1, hc2, hc3]
    ring
  have hsum_U : ∑ i : Fin n, ∑ j : Fin n, A_v i j * U_v i j =
      χ y * (∑ i : Fin n, ∑ j : Fin n, A_v i j * D_v i j) +
        ∑ i : Fin n, ∑ j : Fin n, A_v i j * C_v i j := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, A_v i j * U_v i j =
        ∑ i : Fin n, ∑ j : Fin n, (χ y * (A_v i j * D_v i j) + A_v i j * C_v i j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [huxx i j]; ring
    rw [h1]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs_ev : (χ_hs * (B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i +
        dF₁ * w_sh_val + ∑ i : Fin n, dF₂ i * w_sh_dx i +
        ∑ i : Fin n, ∑ j : Fin n, dF_R i j * w_sh_dxx i j + dG) -
      ∑ i : Fin n, ∑ j : Fin n, a i j * commTerm i j) p =
      χ y * (B₁ p * dw_val p + ∑ i : Fin n, B₂ i p * dw_dx i p +
        dF₁ p * w_sh_val p + ∑ i : Fin n, dF₂ i p * w_sh_dx i p +
        ∑ i : Fin n, ∑ j : Fin n, dF_R i j p * w_sh_dxx i j p + dG p) -
      ∑ i : Fin n, ∑ j : Fin n, A_v i j * C_v i j := by
    simp only [HolderSpace.sub_apply, HolderSpace.mul_apply, HolderSpace.sum_apply,
      HolderSpace.add_apply, hχhs_eq, p, space_slabMk]
    rw [show (∑ i : Fin n, ∑ j : Fin n, a i j (slabMk y t) * commTerm i j (slabMk y t)) =
      ∑ i : Fin n, ∑ j : Fin n, a i j p * C_v i j from rfl, ha_C]
  change timeDerivL u_h p - ∑ i : Fin n, ∑ j : Fin n, a i j p * U_v i j =
    (χ_hs * (B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i +
      dF₁ * w_sh_val + ∑ i : Fin n, dF₂ i * w_sh_dx i +
      ∑ i : Fin n, ∑ j : Fin n, dF_R i j * w_sh_dxx i j + dG) -
      ∑ i : Fin n, ∑ j : Fin n, a i j * commTerm i j) p
  rw [hut, ha_U, hsum_U, hdt_dw, hlin_split, hrhs_ev]
  ring

/-- Uniform Hölder norm bound on the forcing `rhs_h` for `boundary_tangential_diffQuot_step`. -/
lemma step_hrhs_bd {τ : ℝ}
    {M_a nw w_sh_bd C_dF1 C_dG : ℝ} (hMa_nn : 0 ≤ M_a)
    (C_dF2 : Fin n → ℝ) (C_dFR : Fin n → Fin n → ℝ)
    (χ_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dχ_hs : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (ddχ_hs : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₂ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (ha_norm : ∀ i j, ‖a i j‖ ≤ M_a)
    (dF₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dF₂ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dF_R : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dG : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dw_val : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dw_dx : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (w_sh_val : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (w_sh_dx : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (w_sh_dxx : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdw_val_bd : ‖dw_val‖ ≤ 25 * nw + 1)
    (hdw_dx_bd : ∀ i, ‖dw_dx i‖ ≤ 25 * nw + 1)
    (hw_sh_val_bd : ‖w_sh_val‖ ≤ w_sh_bd)
    (hw_sh_dx_bd : ∀ i, ‖w_sh_dx i‖ ≤ w_sh_bd)
    (hw_sh_dxx_bd : ∀ i j, ‖w_sh_dxx i j‖ ≤ nw)
    (hdF₁_norm : ‖dF₁‖ ≤ C_dF1) (hdF₂_norm : ∀ i, ‖dF₂ i‖ ≤ C_dF2 i)
    (hdFR_norm : ∀ i j, ‖dF_R i j‖ ≤ C_dFR i j) (hdG_norm : ‖dG‖ ≤ C_dG) :
    ‖χ_hs * (B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i +
        dF₁ * w_sh_val + ∑ i : Fin n, dF₂ i * w_sh_dx i +
        ∑ i : Fin n, ∑ j : Fin n, dF_R i j * w_sh_dxx i j + dG) -
      ∑ i : Fin n, ∑ j : Fin n, a i j *
        (dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val)‖ ≤
      ‖χ_hs‖ * (‖B₁‖ * (25 * nw + 1) + ∑ i : Fin n, ‖B₂ i‖ * (25 * nw + 1) +
          C_dF1 * w_sh_bd + ∑ i : Fin n, C_dF2 i * w_sh_bd +
          ∑ i : Fin n, ∑ j : Fin n, C_dFR i j * nw + C_dG) +
        ∑ i : Fin n, ∑ j : Fin n,
          M_a * (‖dχ_hs i‖ * (25 * nw + 1) + ‖dχ_hs j‖ * (25 * nw + 1) +
            ‖ddχ_hs i j‖ * (25 * nw + 1)) := by
  have h1 : ‖χ_hs * (B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i +
      dF₁ * w_sh_val + ∑ i : Fin n, dF₂ i * w_sh_dx i +
      ∑ i : Fin n, ∑ j : Fin n, dF_R i j * w_sh_dxx i j + dG)‖ ≤
      ‖χ_hs‖ * (‖B₁‖ * (25 * nw + 1) + ∑ i : Fin n, ‖B₂ i‖ * (25 * nw + 1) +
        C_dF1 * w_sh_bd + ∑ i : Fin n, C_dF2 i * w_sh_bd +
        ∑ i : Fin n, ∑ j : Fin n, C_dFR i j * nw + C_dG) := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hdw_val_bd (norm_nonneg _)))
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_left (hdw_dx_bd i) (norm_nonneg _))))))
        ((norm_mul_le _ _).trans (mul_le_mul hdF₁_norm hw_sh_val_bd (norm_nonneg _)
          (le_trans (norm_nonneg _) hdF₁_norm)))))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          (norm_mul_le _ _).trans (mul_le_mul (hdF₂_norm i) (hw_sh_dx_bd i) (norm_nonneg _)
            (le_trans (norm_nonneg _) (hdF₂_norm i)))))))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
          (norm_mul_le _ _).trans (mul_le_mul (hdFR_norm i j) (hw_sh_dxx_bd i j)
            (norm_nonneg _) (le_trans (norm_nonneg _) (hdFR_norm i j)))))))) hdG_norm)
  have h2 : ‖∑ i : Fin n, ∑ j : Fin n, a i j *
      (dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val)‖ ≤
      ∑ i : Fin n, ∑ j : Fin n,
        M_a * (‖dχ_hs i‖ * (25 * nw + 1) + ‖dχ_hs j‖ * (25 * nw + 1) +
          ‖ddχ_hs i j‖ * (25 * nw + 1)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
        (norm_mul_le _ _).trans ?_))
    have hcomm_ij : ‖dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val‖ ≤
        ‖dχ_hs i‖ * (25 * nw + 1) + ‖dχ_hs j‖ * (25 * nw + 1) +
          ‖ddχ_hs i j‖ * (25 * nw + 1) := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hdw_dx_bd j) (norm_nonneg _)))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hdw_dx_bd i) (norm_nonneg _)))))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hdw_val_bd (norm_nonneg _))))
    exact mul_le_mul (ha_norm i j) hcomm_ij (norm_nonneg _) hMa_nn
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- Uniform `C^{0, 1/2}` cutoff bounds for the fundamental-theorem jet increment `dJ₀_raw`. -/
lemma step_hdJ0_loc (hn : 0 < n) {τ : ℝ} {hτ : 0 < τ}
    {r_cut h : ℝ}
    (χs_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (χ_s : EuclideanSpace ℝ (Fin n) → ℝ)
    (hχshs_eq : ∀ p, χs_hs p = χ_s p.val.space)
    (hχs_01 : ∀ x, 0 ≤ χ_s x ∧ χ_s x ≤ 1)
    (hχs_supp : tsupport χ_s ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_cut)
    (u_s : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (e_s : EuclideanSpace ℝ (Fin n)) (he_norm : ‖e_s‖ = 1) :
    let M_d0 : ℝ := 1 + ((n : ℝ) + 2) * ‖u_s‖
    let H_d0_raw : ℝ := ((n : ℝ) + 6) * ‖u_s‖
    let H_d0 : ℝ := 2 * M_d0 + ‖χs_hs‖ * M_d0 + H_d0_raw
    let dJ₀_raw : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →
        EuclideanSpace ℝ (Fin n) × BootJet4 n := fun p ↦
      (e_s, ∫ θ in (0 : ℝ)..1, jet4Of u_s (hsEvenAbs hn p.val.space + (θ * h) • e_s) (slabTime p))
    (∀ p, ‖χ_s p.val.space • dJ₀_raw p‖ ≤ M_d0) ∧
      (∀ p q, ‖χ_s p.val.space • dJ₀_raw p - χ_s q.val.space • dJ₀_raw q‖ ≤
        H_d0 * dist p q ^ (1 / 2 : ℝ)) := by
  intro M_d0 H_d0_raw H_d0 dJ₀_raw
  have hMd0_r : 0 ≤ ((n : ℝ) + 2) * ‖u_s‖ :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg n) (by norm_num)) (norm_nonneg u_s)
  have hMd0_nn : 0 ≤ M_d0 := add_nonneg zero_le_one hMd0_r
  have hHd0_raw_nn : 0 ≤ H_d0_raw :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg n) (by norm_num)) (norm_nonneg u_s)
  have hhs_lip : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n),
      ‖hsEvenAbs hn y₁ - hsEvenAbs hn y₂‖ ≤ ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    simpa [dist_eq_norm] using (lipschitzWith_hsEvenAbs hn).dist_le_mul y₁ y₂
  have hbd : ∀ p, p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r_cut + 1) →
      ‖dJ₀_raw p‖ ≤ M_d0 := fun p _ ↦ by
    dsimp only [dJ₀_raw]
    rw [Prod.norm_def]
    refine max_le (he_norm.le.trans (le_add_of_nonneg_right hMd0_r)) ?_
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ((n : ℝ) + 2) * ‖u_s‖)
      (fun θ _ ↦ norm_jet4Of_le_of_parabolicC2 u_s
        (hsEvenAbs hn p.val.space + (θ * h) • e_s) (slabTime p))
    simp only [sub_zero, abs_one, mul_one] at hle
    exact hle.trans (le_add_of_nonneg_left zero_le_one)
  have hhold : ∀ p q, dist p q < 1 →
      p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r_cut + 1) →
      q.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r_cut + 1) →
      ‖dJ₀_raw p - dJ₀_raw q‖ ≤ H_d0_raw * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) :=
    fun p q _ _ _ ↦ by
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
    dsimp only [dJ₀_raw]
    rw [Prod.norm_def, Prod.fst_sub, sub_self, norm_zero]
    have hcont1 : @Continuous ℝ (BootJet4 n) _
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (fun θ : ℝ ↦ jet4Of u_s (hsEvenAbs hn p.val.space + (θ * h) • e_s) (slabTime p)) :=
      (step_hcont_jet4 u_s (slabTime p)).comp (continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const))
    have hcont2 : @Continuous ℝ (BootJet4 n) _
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (fun θ : ℝ ↦ jet4Of u_s (hsEvenAbs hn q.val.space + (θ * h) • e_s) (slabTime q)) :=
      (step_hcont_jet4 u_s (slabTime q)).comp (continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const))
    have hi1 := @Continuous.intervalIntegrable (BootJet4 n) _ MeasureTheory.volume _ _ hcont1 0 1
    have hi2 := @Continuous.intervalIntegrable (BootJet4 n) _ MeasureTheory.volume _ _ hcont2 0 1
    rw [Prod.snd_sub, ← intervalIntegral.integral_sub hi1 hi2]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := H_d0_raw * dist p q ^ (1 / 2 : ℝ)) fun θ _ ↦ by
      have hj := holder_jet4Of_le_of_parabolicC2 u_s
        (hsEvenAbs hn p.val.space + (θ * h) • e_s)
        (hsEvenAbs hn q.val.space + (θ * h) • e_s) (slabTime p) (slabTime q)
      have hpd : parabolicDist (hsEvenAbs hn p.val.space + (θ * h) • e_s, (slabTime p).val)
          (hsEvenAbs hn q.val.space + (θ * h) • e_s, (slabTime q).val) ≤ dist p q := by
        rw [dist_slab_eq_parabolicDist, parabolicDist_def, parabolicDist_def]
        simp only [coe_slabTime,
          show (hsEvenAbs hn p.val.space + (θ * h) • e_s) -
            (hsEvenAbs hn q.val.space + (θ * h) • e_s) =
            hsEvenAbs hn p.val.space - hsEvenAbs hn q.val.space by abel]
        linarith [hhs_lip p.val.space q.val.space]
      exact hj.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hpd (by norm_num)) hHd0_raw_nn)
    simp only [sub_zero, abs_one, mul_one] at hle
    exact max_le (mul_nonneg hHd0_raw_nn (Real.rpow_nonneg dist_nonneg _)) hle
  simpa only [Real.one_rpow, div_one, show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num] using
    holder_cutoff_smul_of_bound (hπ := lipschitzWith_slabSpace) 0 r_cut (hδ := zero_lt_one)
      hMd0_nn hHd0_raw_nn χs_hs χ_s (fun p ↦ hχshs_eq p) hχs_01 hχs_supp dJ₀_raw hbd hhold

end TangentialStepHelpers

end TauCeti.PDE

end
