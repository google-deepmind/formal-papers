module

public import PaperLib.Analysis.HyperbolicHarmonic.EuclideanPoisson

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Mean-Value Properties, Boundary Uniqueness, and Bounded Poisson Representation

This module completes on top of
`PaperLib.Analysis.HyperbolicHarmonic.EuclideanPoisson`:

* **Spherical and Möbius-invariant mean-value properties**:
  for hyperbolic harmonic functions on `Metric.ball (0 : E) 1`, origin spherical averaging
  `u 0 = ∫ w, u (r • w) ∂uniformSphereMeasure E` via Haar averaging on `O(dim E)` and the maximum
  principle for `Δ_h`, followed by Möbius-invariant spherical averaging
  `u z = ∫ w, u (realBallMobius z (r • w)) ∂uniformSphereMeasure E`.
* **Bounded representation theorems**:
  `σ^0`-almost everywhere boundary uniqueness for both `genPoissonIntegral 1 (dim E / 2)` and
  `hyperbolicPoissonIntegral`, bounded `L^∞` Poisson representation for Euclidean harmonic functions
  via radial dilations and Hilbert weak sequential compactness in `L^2(S^{n - 1}, σ^0)`, and
  bounded `L^∞` hyperbolic Poisson representation for hyperbolic harmonic functions via `O(dim E)`
  approximate-identity Haar convolution, the radial integrating-factor derivative bound,
  Arzelà–Ascoli boundary extension, and Hilbert weak sequential compactness in
  `L^2(S^{n - 1}, σ^0)`.

## Main declarations

* `InnerProductSpace.meanValue_origin_of_isHyperbolicHarmonic`,
  `InnerProductSpace.invariantMeanValue_of_isHyperbolicHarmonic`:
  origin and Möbius-invariant spherical mean-value properties for `Δ_h`-harmonic functions.
* `InnerProductSpace.ae_eq_of_genPoissonIntegral_one_half_dim_eq`,
  `InnerProductSpace.exists_genPoissonIntegral_one_half_dim_eq_of_harmonicOnNhd`,
  `InnerProductSpace.exists_mem_Icc_genPoissonIntegral_one_half_dim_eq_of_harmonicOnNhd`,
  `InnerProductSpace.ae_eq_of_hyperbolicPoissonIntegral_eq`,
  `InnerProductSpace.exists_hyperbolicPoissonIntegral_eq_of_isHyperbolicHarmonic`,
  `InnerProductSpace.exists_mem_Icc_hyperbolicPoissonIntegral_eq_of_isHyperbolicHarmonic`:
  `σ^0`-a.e. boundary uniqueness and bounded integral representation theorems for Euclidean and
  hyperbolic harmonic functions on `Metric.ball (0 : E) 1`.

## References

* Adel Khalfallah, Bojana Purtić, Miodrag Mateljević, *Schwarz-Pick Lemma for Harmonic and
  Hyperbolic Harmonic Functions*, arXiv:2111.02618 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace InnerProductSpace

open Filter Function Laplacian MeasureTheory Metric ProbabilityTheory Real Set
open scoped BoundedContinuousFunction ContDiff ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. Orthogonal Haar Averaging and Mean-Value Properties -/

section HaarAndRepresentation

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable abbrev SnR (n : ℕ) := sphere (0 : Rn n) 1

private noncomputable def orthHaar (n : ℕ) : Measure (Matrix.orthogonalGroup (Fin n) ℝ) :=
  Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ :
    TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin n) ℝ))

private lemma isProbabilityMeasure_orthHaar (n : ℕ) : IsProbabilityMeasure (orthHaar n) :=
  ⟨Measure.haarMeasure_self⟩

private lemma isMulLeftInvariant_orthHaar (n : ℕ) :
    Measure.IsMulLeftInvariant (orthHaar n) :=
  Measure.isMulLeftInvariant_haarMeasure _

private lemma isHaarMeasure_orthHaar (n : ℕ) : Measure.IsHaarMeasure (orthHaar n) :=
  Measure.isHaarMeasure_haarMeasure _

private lemma secondCountable_orthGroup (n : ℕ) :
    SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

private noncomputable def orthAct {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    Rn n ≃ₗᵢ[ℝ] Rn n :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv U

private lemma orthAct_mul {n : ℕ} (U V : Matrix.orthogonalGroup (Fin n) ℝ) (x : Rn n) :
    orthAct (U * V) x = orthAct U (orthAct V x) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply U V x

private lemma orthAct_inv {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) (x : Rn n) :
    orthAct U⁻¹ x = (orthAct U).symm x :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply U x

private lemma orthAct_mem_ball {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    {x : Rn n} (hx : x ∈ ball (0 : Rn n) 1) :
    orthAct U x ∈ ball (0 : Rn n) 1 := by
  simpa [mem_ball_zero_iff, (orthAct U).norm_map] using hx

private lemma continuous_orthAct {n : ℕ} :
    Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × Rn n ↦ orthAct p.1 p.2 :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Rn n) (F := Rn n)).continuous.comp
    (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv.prodMap continuous_id)

private lemma integrable_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma smul_mem_ball_of_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (w : sphere (0 : E) 1) :
    r • (w : E) ∈ ball (0 : E) 1 := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0, norm_eq_of_mem_sphere w, mul_one]
  exact hr1

private lemma exists_radius_seq :
    ∃ rSeq : ℕ → ℝ, (∀ m, 0 < rSeq m) ∧ (∀ m, rSeq m < 1) ∧ Tendsto rSeq atTop (𝓝[<] (1 : ℝ)) := by
  refine ⟨fun m ↦ 1 - ((m : ℝ) + 2)⁻¹, fun m ↦ ?_, fun m ↦ ?_, ?_⟩
  · have : ((m : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  · have : (0 : ℝ) < ((m : ℝ) + 2)⁻¹ := by positivity
    linarith
  · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun m ↦ mem_Iio.mpr (by
        have hpos : (0 : ℝ) < ((m : ℝ) + 2)⁻¹ := by positivity
        linarith))
    have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0

private lemma exists_orth_transfer_continuousAt {n : ℕ} (w₀ : SnR n) :
    ∃ V : SnR n → Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ w : SnR n, orthAct (V w) (w₀ : Rn n) = w) ∧ V w₀ = 1 ∧ ContinuousAt V w₀ := by
  classical
  let E_clm := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  let reflOp : Rn n → (Rn n →L[ℝ] Rn n) := fun p ↦
    (2 / ‖p‖ ^ 2 : ℝ) • (innerSL ℝ p).smulRight p - ContinuousLinearMap.id ℝ (Rn n)
  have hrefl_inner : ∀ {p : Rn n}, p ≠ 0 → ∀ x y : Rn n,
      ⟪reflOp p x, reflOp p y⟫ = ⟪x, y⟫ := fun {p} hp x y ↦ by
    have hp_ne : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    simp only [reflOp, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm x p,
      real_inner_comm y p, conj_trivial]
    field_simp [hp_ne]; ring
  have hrefl_cont : ∀ {p₀ : Rn n}, p₀ ≠ 0 → ContinuousAt reflOp p₀ := fun {p₀} hp₀ ↦ by
    have hsc : ContinuousAt (fun p : Rn n ↦ (2 / ‖p‖ ^ 2 : ℝ)) p₀ :=
      continuousAt_const.div (continuous_norm.continuousAt.pow 2)
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp₀))
    have hsm : Continuous fun p : Rn n ↦ (innerSL ℝ p).smulRight p :=
      (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := Rn n) (F := Rn n)).continuous.comp
        ((innerSL ℝ).continuous.prodMk continuous_id)
    exact (hsc.smul hsm.continuousAt).sub continuousAt_const
  let sgn : SnR n → ℝ := fun w ↦ if 0 ≤ ⟪(w₀ : Rn n), (w : Rn n)⟫ then 1 else -1
  have hsgn_sq : ∀ w : SnR n, sgn w ^ 2 = 1 := fun w ↦ by dsimp only [sgn]; split_ifs <;> norm_num
  let u₁ : SnR n → Rn n := fun w ↦ sgn w • (w₀ : Rn n)
  have hu₁_norm : ∀ w : SnR n, ‖u₁ w‖ = 1 := fun w ↦ by
    dsimp only [u₁, sgn]; split_ifs <;> simp [norm_eq_of_mem_sphere w₀]
  have hsum_norm_sq : ∀ w : SnR n, ‖u₁ w + (w : Rn n)‖ ^ 2 =
      2 + 2 * |⟪(w₀ : Rn n), (w : Rn n)⟫| := fun w ↦ by
    have h1 : ⟪u₁ w, (w : Rn n)⟫ = |⟪(w₀ : Rn n), (w : Rn n)⟫| := by
      rw [real_inner_smul_left]; dsimp only [sgn]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push Not at h; rw [neg_one_mul, abs_of_neg h]
    rw [norm_add_sq_real, hu₁_norm w, norm_eq_of_mem_sphere w, h1]
    ring
  have hsum_ne : ∀ w : SnR n, u₁ w + (w : Rn n) ≠ 0 := fun w h0 ↦ by
    have := hsum_norm_sq w
    rw [h0, norm_zero, zero_pow two_ne_zero] at this
    linarith [abs_nonneg ⟪(w₀ : Rn n), (w : Rn n)⟫]
  let T : SnR n → (Rn n →L[ℝ] Rn n) := fun w ↦
    sgn w • (reflOp (u₁ w + (w : Rn n))).comp (reflOp (w₀ : Rn n))
  have hT_orth : ∀ w : SnR n, E_clm.symm (T w) ∈ Matrix.orthogonalGroup (Fin n) ℝ := fun w ↦ by
    rw [Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM]
    intro x y
    change ⟪E_clm (E_clm.symm (T w)) x, E_clm (E_clm.symm (T w)) y⟫ = ⟪x, y⟫
    rw [E_clm.apply_symm_apply]
    simp only [T, smul_apply, ContinuousLinearMap.comp_apply, real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc, ← sq, hsgn_sq w, one_mul]
    rw [hrefl_inner (hsum_ne w), hrefl_inner (ne_zero_of_mem_sphere one_ne_zero w₀)]
  let V : SnR n → Matrix.orthogonalGroup (Fin n) ℝ := fun w ↦ ⟨_, hT_orth w⟩
  have hV_apply : ∀ w : SnR n, ∀ x : Rn n, orthAct (V w) x = T w x := fun w x ↦ by
    have h1 : E_clm (V w : Matrix (Fin n) (Fin n) ℝ) = T w := E_clm.apply_symm_apply (T w)
    have h2 := DFunLike.congr_fun h1 x
    rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply] at h2
    simpa only [orthAct, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] using h2
  have hsgn0 : sgn w₀ = 1 := by simp [sgn]
  have hw₀_norm : ‖(w₀ : Rn n)‖ = 1 := norm_eq_of_mem_sphere w₀
  have hV0 : V w₀ = 1 := by
    apply Subtype.ext; apply E_clm.injective
    change E_clm (E_clm.symm (T w₀)) = E_clm 1
    rw [E_clm.apply_symm_apply, map_one]
    apply ContinuousLinearMap.ext; intro x
    have hu0 : u₁ w₀ + (w₀ : Rn n) = (2 : ℝ) • (w₀ : Rn n) := by
      simp [u₁, hsgn0, two_smul]
    have h2w₀ : ‖(2 : ℝ) • (w₀ : Rn n)‖ ^ 2 = 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hw₀_norm, mul_one]; norm_num
    have hr0_x : reflOp (w₀ : Rn n) x = (2 * ⟪(w₀ : Rn n), x⟫) • (w₀ : Rn n) - x := by
      simp [reflOp, hw₀_norm, smul_smul]
    have hr2_id : ∀ y : Rn n, reflOp ((2 : ℝ) • (w₀ : Rn n)) y = reflOp (w₀ : Rn n) y := fun y ↦ by
      simp only [reflOp, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, ContinuousLinearMap.id_apply, h2w₀, hw₀_norm, one_pow, div_one,
        real_inner_smul_left, smul_smul]
      congr 2; ring
    have hr_inv : reflOp (w₀ : Rn n) (reflOp (w₀ : Rn n) x) = x := by
      rw [hr0_x, map_sub, map_smul, hr0_x]
      simp only [reflOp, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, ContinuousLinearMap.id_apply, hw₀_norm, one_pow, div_one,
        real_inner_self_eq_norm_sq, mul_one, smul_smul]
      module
    simp only [T, hsgn0, one_smul, ContinuousLinearMap.comp_apply, hu0, hr2_id, hr_inv,
      one_apply_eq_self]
  have hVw : ∀ w : SnR n, orthAct (V w) (w₀ : Rn n) = w := fun w ↦ by
    rw [hV_apply w w₀]
    have hr0 : reflOp (w₀ : Rn n) (w₀ : Rn n) = (w₀ : Rn n) := by
      simp [reflOp, hw₀_norm, two_smul]
    have h_inner_sum : ⟪u₁ w + (w : Rn n), u₁ w⟫ =
        1 + |⟪(w₀ : Rn n), (w : Rn n)⟫| := by
      have huu : ⟪u₁ w, u₁ w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁_norm w, one_pow]
      have hwu : ⟪(w : Rn n), u₁ w⟫ = |⟪(w₀ : Rn n), (w : Rn n)⟫| := by
        rw [real_inner_comm, real_inner_smul_left]; dsimp only [sgn]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push Not at h; rw [neg_one_mul, abs_of_neg h]
      rw [inner_add_left, huu, hwu]
    have hcoeff : (2 / ‖u₁ w + (w : Rn n)‖ ^ 2 : ℝ) * ⟪u₁ w + (w : Rn n), u₁ w⟫ = 1 := by
      rw [hsum_norm_sq w, h_inner_sum]
      have hpos : 0 < 2 + 2 * |⟪(w₀ : Rn n), (w : Rn n)⟫| := by
        linarith [abs_nonneg ⟪(w₀ : Rn n), (w : Rn n)⟫]
      field_simp [hpos.ne']
    have hsgn_refl : sgn w • reflOp (u₁ w + (w : Rn n)) (w₀ : Rn n) =
        reflOp (u₁ w + (w : Rn n)) (u₁ w) := (map_smul _ (sgn w) _).symm
    change sgn w • reflOp (u₁ w + (w : Rn n)) (reflOp (w₀ : Rn n) (w₀ : Rn n)) = (w : Rn n)
    rw [hr0, hsgn_refl]
    simp only [reflOp, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, ContinuousLinearMap.id_apply, smul_smul, hcoeff, one_smul,
      add_sub_cancel_left]
  have hcont_V : ContinuousAt V w₀ := by
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    refine Matrix.continuous_toEuclideanCLM_symm.continuousAt.comp ?_
    have hc_cont : Continuous fun w : SnR n ↦ ⟪(w₀ : Rn n), (w : Rn n)⟫ :=
      (innerSL ℝ (w₀ : Rn n)).continuous.comp continuous_subtypeVal
    have hc_pos : 0 < ⟪(w₀ : Rn n), (w₀ : Rn n)⟫ := by
      rw [real_inner_self_eq_norm_sq, hw₀_norm, one_pow]; exact zero_lt_one
    have hev_sgn : sgn =ᶠ[𝓝 w₀] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const hc_cont).mem_nhds hc_pos] with w hw
      have hw' : 0 ≤ ⟪(w₀ : Rn n), (w : Rn n)⟫ := le_of_lt hw
      simp [sgn, hw']
    have hsgn_cont : ContinuousAt sgn w₀ :=
      continuousAt_const.congr hev_sgn.symm
    have hu₁_cont : ContinuousAt u₁ w₀ := hsgn_cont.smul continuousAt_const
    have hcomp_cont : Continuous fun p : (Rn n →L[ℝ] Rn n) × (Rn n →L[ℝ] Rn n) ↦ p.1.comp p.2 :=
      (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := Rn n) (F := Rn n) (G := Rn n)).continuous
    have hr1_c : ContinuousAt (fun w ↦ reflOp (u₁ w + (w : Rn n))) w₀ :=
      ContinuousAt.comp (g := reflOp) (f := fun w : SnR n ↦ u₁ w + (w : Rn n))
        (hrefl_cont (hsum_ne w₀)) (hu₁_cont.add continuous_subtypeVal.continuousAt)
    exact hsgn_cont.smul (hcomp_cont.continuousAt.comp (hr1_c.prodMk continuousAt_const))
  exact ⟨V, hVw, hV0, hcont_V⟩

private lemma isHyperbolicHarmonic_orthConv {n : ℕ} {h : Rn n → ℝ}
    (hh : IsHyperbolicHarmonic h) {ψ : Matrix.orthogonalGroup (Fin n) ℝ → ℝ} (hψ : Continuous ψ) :
    IsHyperbolicHarmonic (fun z ↦ ∫ U, h (orthAct U⁻¹ z) * ψ U ∂orthHaar n) := by
  have : IsProbabilityMeasure (orthHaar n) := isProbabilityMeasure_orthHaar n
  have : CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) := inferInstance
  have hψ_int : Integrable ψ (orthHaar n) := integrable_compact hψ
  have hcd_h : ContDiffOn ℝ 2 h (ball (0 : Rn n) 1) := hh.contDiffOn
  have hF_eq : (fun z ↦ ∫ U, h (orthAct U⁻¹ z) * ψ U ∂orthHaar n) =
      fun z ↦ ∫ U, ψ U • h (orthAct U⁻¹ z) ∂orthHaar n :=
    funext fun _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  rw [hF_eq]
  -- Embed `U ↦ U⁻¹` continuously into `P = Rn n →L[ℝ] Rn n` via `ι U = orthAct U⁻¹`.
  let actM : Rn n × (Rn n →L[ℝ] Rn n) → Rn n := fun p ↦ p.2 p.1
  have hactM_cd : ContDiff ℝ ∞ actM :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Rn n) (F := Rn n)).contDiff.comp
      (contDiff_snd.prodMk contDiff_fst)
  let W : Set (Rn n × (Rn n →L[ℝ] Rn n)) := {p | ‖actM p‖ < 1}
  have hW_open : IsOpen W := isOpen_lt (hactM_cd.continuous.norm) continuous_const
  let F : Rn n × (Rn n →L[ℝ] Rn n) → ℝ := fun p ↦ h (actM p)
  have hF_cd : ContDiffOn ℝ 2 F W :=
    hcd_h.comp (hactM_cd.contDiffOn.of_le (by norm_num)) fun _ hp ↦ mem_ball_zero_iff.mpr hp
  let ι : Matrix.orthogonalGroup (Fin n) ℝ → (Rn n →L[ℝ] Rn n) :=
    fun U ↦ ((orthAct U⁻¹ : Rn n ≃ₗᵢ[ℝ] Rn n) : Rn n →L[ℝ] Rn n)
  have hι_cont : Continuous ι :=
    Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv.comp continuous_inv
  have hmem_W : ∀ x ∈ ball (0 : Rn n) 1, ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      (x, ι U) ∈ W := fun x hx U ↦ by
    change ‖orthAct U⁻¹ x‖ < 1
    simpa [orthAct] using orthAct_mem_ball U⁻¹ hx
  have hact_eq : ∀ (x : Rn n) (U : Matrix.orthogonalGroup (Fin n) ℝ),
      F (x, ι U) = h (orthAct U⁻¹ x) := fun _ _ ↦ rfl
  have hconv_cd : ContDiffOn ℝ 2 (fun z ↦ ∫ U, ψ U • h (orthAct U⁻¹ z) ∂orthHaar n)
      (ball (0 : Rn n) 1) := by
    have hres := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := (2 : ℕ∞))
      hψ_int hι_cont hW_open (by exact_mod_cast hF_cd) hmem_W
    simpa only [hact_eq, show ((2 : ℕ∞) : WithTop ℕ∞) = 2 from rfl] using hres
  refine ⟨hconv_cd, fun z hz ↦ ?_⟩
  have hlap_eq : Δ (fun z ↦ ∫ U, ψ U • h (orthAct U⁻¹ z) ∂orthHaar n) z =
      ∫ U, ψ U • Δ (fun x ↦ h (orthAct U⁻¹ x)) z ∂orthHaar n := by
    simpa only [hact_eq] using TauCeti.laplacian_integral_smul_of_contDiffOn hψ_int hι_cont
      hW_open hF_cd (hmem_W z hz)
  have hD1 : ContDiffOn ℝ 1 (fun p : Rn n × (Rn n →L[ℝ] Rn n) ↦
      fderiv ℝ (fun x ↦ F (x, p.2)) p.1) W :=
    ContDiffOn.fderiv_partial_of_isOpen (m := 1) hF_cd hW_open
  have hD2 : ContDiffOn ℝ 0 (fun p : Rn n × (Rn n →L[ℝ] Rn n) ↦
      fderiv ℝ (fderiv ℝ (fun x ↦ F (x, p.2))) p.1) W :=
    ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hD1) hW_open
  have hint_fd : Integrable (fun U ↦ ψ U • fderiv ℝ (fun x ↦ h (orthAct U⁻¹ x)) z)
      (orthHaar n) := by
    simpa only [hact_eq] using TauCeti.integrable_smul_of_continuousOn hψ_int hι_cont
      hD1.continuousOn (hmem_W z hz)
  have hint_fd_z : Integrable (fun U ↦ ψ U • fderiv ℝ (fun x ↦ h (orthAct U⁻¹ x)) z z)
      (orthHaar n) := by
    simpa only [ContinuousLinearMap.apply_apply, smul_apply] using
      (ContinuousLinearMap.apply ℝ ℝ z).integrable_comp hint_fd
  have hint_d2 : Integrable
      (fun U ↦ ψ U • fderiv ℝ (fderiv ℝ (fun x ↦ h (orthAct U⁻¹ x))) z) (orthHaar n) := by
    simpa only [hact_eq] using TauCeti.integrable_smul_of_continuousOn hψ_int hι_cont
      hD2.continuousOn (hmem_W z hz)
  have hint_lap : Integrable (fun U ↦ ψ U • Δ (fun x ↦ h (orthAct U⁻¹ x)) z) (orthHaar n) := by
    simpa only [map_smul, TauCeti.laplacian_eq_traceL] using
      (TauCeti.traceL (E := Rn n) (F := ℝ)).integrable_comp hint_d2
  have hfd_eq : fderiv ℝ (fun z ↦ ∫ U, ψ U • h (orthAct U⁻¹ z) ∂orthHaar n) z z =
      ∫ U, ψ U • fderiv ℝ (fun x ↦ h (orthAct U⁻¹ x)) z z ∂orthHaar n := by
    have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hψ_int hι_cont hW_open
      (hF_cd.of_le (by norm_num)) (hmem_W z hz)
    simp only [hact_eq] at hfd
    rw [hfd.fderiv, ContinuousLinearMap.integral_apply hint_fd]; rfl
  rw [hyperbolicLaplacian_def, hlap_eq, hfd_eq,
    ← integral_smul (𝕜 := ℝ) ((1 - ‖z‖ ^ 2) ^ 2),
    ← integral_smul (𝕜 := ℝ) (2 * ((Module.finrank ℝ (Rn n) : ℝ) - 2) * (1 - ‖z‖ ^ 2))]
  have hadd := integral_add (hint_lap.smul ((1 - ‖z‖ ^ 2) ^ 2))
    (hint_fd_z.smul (2 * ((Module.finrank ℝ (Rn n) : ℝ) - 2) * (1 - ‖z‖ ^ 2)))
  change (∫ U, (1 - ‖z‖ ^ 2) ^ 2 • (ψ U • Δ (fun x ↦ h (orthAct U⁻¹ x)) z) ∂orthHaar n) +
      (∫ U, (2 * ((Module.finrank ℝ (Rn n) : ℝ) - 2) * (1 - ‖z‖ ^ 2)) •
        (ψ U • fderiv ℝ (fun x ↦ h (orthAct U⁻¹ x)) z z) ∂orthHaar n) = _
  have hadd' :
      ∫ U, ((1 - ‖z‖ ^ 2) ^ 2 • (ψ U • Δ (fun x ↦ h (orthAct U⁻¹ x)) z) +
        (2 * ((Module.finrank ℝ (Rn n) : ℝ) - 2) * (1 - ‖z‖ ^ 2)) •
          (ψ U • fderiv ℝ (fun x ↦ h (orthAct U⁻¹ x)) z z)) ∂orthHaar n =
      (∫ U, (1 - ‖z‖ ^ 2) ^ 2 • (ψ U • Δ (fun x ↦ h (orthAct U⁻¹ x)) z) ∂orthHaar n) +
        (∫ U, (2 * ((Module.finrank ℝ (Rn n) : ℝ) - 2) * (1 - ‖z‖ ^ 2)) •
          (ψ U • fderiv ℝ (fun x ↦ h (orthAct U⁻¹ x)) z z) ∂orthHaar n) := hadd
  rw [← hadd']
  have hzero : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      (1 - ‖z‖ ^ 2) ^ 2 • (ψ U • Δ (fun x ↦ h (orthAct U⁻¹ x)) z) +
        (2 * ((Module.finrank ℝ (Rn n) : ℝ) - 2) * (1 - ‖z‖ ^ 2)) •
          (ψ U • fderiv ℝ (fun x ↦ h (orthAct U⁻¹ x)) z z) = 0 := fun U ↦ by
    rw [smul_comm _ (ψ U), smul_comm _ (ψ U), ← smul_add, ← hyperbolicLaplacian_def]
    have h_hh : hyperbolicLaplacian (fun x ↦ h (orthAct U⁻¹ x)) z = 0 := by
      change hyperbolicLaplacian (h ∘ orthAct U⁻¹) z = 0
      rw [hyperbolicLaplacian_comp_linearIsometryEquiv]
      exact hh.hyperbolicLaplacian_eq_zero (orthAct_mem_ball U⁻¹ hz)
    rw [h_hh, smul_zero]
  refine (integral_congr_ae (ae_of_all _ fun U ↦ by
    simpa only [smul_eq_mul] using hzero U)).trans ?_
  exact integral_zero (α := Matrix.orthogonalGroup (Fin n) ℝ) (G := ℝ) (μ := orthHaar n)

private lemma meanValue_origin_rn {n : ℕ} [NeZero n] {h : Rn n → ℝ}
    (hh : IsHyperbolicHarmonic h) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    h 0 = ∫ w : SnR n, h (r • (w : Rn n)) ∂TauCeti.Probability.uniformSphereMeasure (Rn n) := by
  have : IsProbabilityMeasure (orthHaar n) := isProbabilityMeasure_orthHaar n
  have : Measure.IsMulLeftInvariant (orthHaar n) := isMulLeftInvariant_orthHaar n
  have : Nontrivial (Rn n) := ⟨⟨0, EuclideanSpace.single ⟨0, NeZero.pos n⟩ (1 : ℝ), fun h0 ↦ by
    simpa using congrArg (fun v : Rn n ↦ v ⟨0, NeZero.pos n⟩) h0⟩⟩
  let σ := TauCeti.Probability.uniformSphereMeasure (Rn n)
  let g : Rn n → ℝ := fun z ↦ ∫ U, h (orthAct U⁻¹ z) * (1 : ℝ) ∂orthHaar n
  have hg_hh : IsHyperbolicHarmonic g := isHyperbolicHarmonic_orthConv hh continuous_const
  have hg_inv : ∀ (V : Matrix.orthogonalGroup (Fin n) ℝ) (z : Rn n), g (orthAct V z) = g z :=
    fun V z ↦ by
      dsimp only [g]
      rw [← integral_mul_left_eq_self (fun U ↦ h (orthAct U⁻¹ (orthAct V z)) * 1) V]
      congr 1; ext U
      rw [mul_inv_rev, orthAct_mul, orthAct_inv V, LinearIsometryEquiv.symm_apply_apply]
  let w₀ : SnR n := ⟨EuclideanSpace.single ⟨0, NeZero.pos n⟩ (1 : ℝ), by simp⟩
  have hg_const : ∀ x ∈ sphere (0 : Rn n) r, g x = g (r • (w₀ : Rn n)) := fun x hx ↦ by
    let u : SnR n := ⟨r⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
        mem_sphere_zero_iff_norm.mp hx, inv_mul_cancel₀ hr0.ne']⟩
    obtain ⟨V, hVw, -, -⟩ := exists_orth_transfer_continuousAt w₀
    have hVx : orthAct (V u) (r • (w₀ : Rn n)) = x := by
      rw [map_smul, hVw u]
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    rw [← hVx, hg_inv]
  have heq_cb := eqOn_closedBall_of_isHyperbolicHarmonicOn (E := Rn n) (F := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact NeZero.pos n) hr0 hr1
    (hg_hh.continuousOn.mono (closedBall_subset_ball hr1)) continuousOn_const
    (hg_hh.mono (ball_subset_ball hr1.le)) (isHyperbolicHarmonicOn_const _ _) hg_const
  have hconst_w : ∀ w : SnR n, g (r • (w : Rn n)) = h 0 := fun w ↦ by
    have hmem : r • (w : Rn n) ∈ sphere (0 : Rn n) r := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere w,
        mul_one]
    have h0_eq : h 0 = g (r • (w₀ : Rn n)) := by
      rw [show h 0 = g 0 by simp [g]]; exact heq_cb (mem_closedBall_self hr0.le)
    rw [hg_const _ hmem, h0_eq]
  have hint_prod : Integrable (fun p : SnR n × Matrix.orthogonalGroup (Fin n) ℝ ↦
      h (orthAct p.2⁻¹ (r • (p.1 : Rn n)))) (σ.prod (orthHaar n)) :=
    integrable_compact (hh.continuousOn.comp_continuous
      (continuous_orthAct.comp
        (((ContinuousInv.continuous_inv (G := Matrix.orthogonalGroup (Fin n) ℝ)).comp
          continuous_snd).prodMk
          ((continuous_const (y := r)).smul (continuous_subtypeVal.comp continuous_fst))))
      fun p ↦ orthAct_mem_ball p.2⁻¹ (smul_mem_ball_of_mem_sphere hr0.le hr1 p.1))
  have hU_sph : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      ∫ w : SnR n, h (orthAct U⁻¹ (r • (w : Rn n))) ∂σ =
        ∫ w : SnR n, h (r • (w : Rn n)) ∂σ := fun U ↦ by
    let eU : SnR n ≃ₜ SnR n :=
      { toFun := Subtype.map (orthAct U⁻¹) fun y hy ↦ by simpa using hy
        invFun := Subtype.map (orthAct U⁻¹).symm fun y hy ↦ by simpa using hy
        left_inv y := Subtype.ext ((orthAct U⁻¹).symm_apply_apply y)
        right_inv y := Subtype.ext ((orthAct U⁻¹).apply_symm_apply y)
        continuous_toFun := (orthAct U⁻¹).continuous.subtype_map _
        continuous_invFun := (orthAct U⁻¹).symm.continuous.subtype_map _ }
    have hmap : σ.map eU.toMeasurableEquiv = σ := (orthAct U⁻¹).map_uniformSphereMeasure
    conv_rhs => rw [← hmap, integral_map_equiv eU.toMeasurableEquiv]
    congr 1; ext w
    change h (orthAct U⁻¹ (r • (w : Rn n))) = h (r • (orthAct U⁻¹ (w : Rn n)))
    rw [map_smul]
  calc h 0
      = ∫ w : SnR n, h 0 ∂σ := by simp [σ]
    _ = ∫ w : SnR n, g (r • (w : Rn n)) ∂σ := by simp_rw [hconst_w]
    _ = ∫ w : SnR n, ∫ U, h (orthAct U⁻¹ (r • (w : Rn n))) ∂orthHaar n ∂σ := by simp [g]
    _ = ∫ U, ∫ w : SnR n, h (orthAct U⁻¹ (r • (w : Rn n))) ∂σ ∂orthHaar n :=
        integral_integral_swap hint_prod
    _ = ∫ U, ∫ w : SnR n, h (r • (w : Rn n)) ∂σ ∂orthHaar n := by simp_rw [hU_sph]
    _ = ∫ w : SnR n, h (r • (w : Rn n)) ∂σ := by simp

/-- **Spherical mean-value property at the origin for hyperbolic harmonic functions**:
in positive dimension `1 ≤ Module.finrank ℝ E`, if `u` is hyperbolic harmonic on `ball (0 : E) 1`
and `0 < r < 1`, then `u 0 = ∫ w, u (r • w) ∂uniformSphereMeasure E`. -/
theorem meanValue_origin_of_isHyperbolicHarmonic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 1 ≤ Module.finrank ℝ E) {u : E → ℝ} (hu : IsHyperbolicHarmonic u)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    u 0 = ∫ w : sphere (0 : E) 1, u (r • (w : E)) ∂TauCeti.Probability.uniformSphereMeasure E := by
  let n : ℕ := Module.finrank ℝ E
  have : NeZero n := ⟨by omega⟩
  let L : E ≃ₗᵢ[ℝ] Rn n := (stdOrthonormalBasis ℝ E).repr
  have huL : IsHyperbolicHarmonic (u ∘ L.symm) := hu.comp_linearIsometryEquiv L.symm
  have hm := meanValue_origin_rn huL hr0 hr1
  rw [Function.comp_apply, map_zero] at hm
  rw [hm]
  let eL : sphere (0 : E) 1 ≃ₜ SnR n :=
    { toFun := Subtype.map L fun y hy ↦ by simpa using hy
      invFun := Subtype.map L.symm fun y hy ↦ by simpa using hy
      left_inv y := Subtype.ext (L.symm_apply_apply y)
      right_inv y := Subtype.ext (L.apply_symm_apply y)
      continuous_toFun := L.continuous.subtype_map _
      continuous_invFun := L.symm.continuous.subtype_map _ }
  have hmap : (TauCeti.Probability.uniformSphereMeasure E).map eL.toMeasurableEquiv =
      TauCeti.Probability.uniformSphereMeasure (Rn n) := L.map_uniformSphereMeasure
  rw [← hmap, integral_map_equiv eL.toMeasurableEquiv]
  congr 1; ext w
  change u (L.symm (r • L (w : E))) = u (r • (w : E))
  rw [map_smul, L.symm_apply_apply]

/-- **Möbius-invariant spherical mean-value property for hyperbolic harmonic functions**:
in positive dimension `1 ≤ Module.finrank ℝ E`, if `u` is hyperbolic harmonic on `ball (0 : E) 1`,
`z ∈ ball (0 : E) 1`, and `0 < r < 1`, then
`u z = ∫ w, u (realBallMobius z (r • w)) ∂uniformSphereMeasure E`. -/
theorem invariantMeanValue_of_isHyperbolicHarmonic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 1 ≤ Module.finrank ℝ E) {u : E → ℝ} (hu : IsHyperbolicHarmonic u)
    {z : E} (hz : z ∈ ball (0 : E) 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    u z = ∫ w : sphere (0 : E) 1,
      u (realBallMobius z (r • (w : E))) ∂TauCeti.Probability.uniformSphereMeasure E := by
  simpa only [Function.comp_apply, realBallMobius_zero_right] using
    meanValue_origin_of_isHyperbolicHarmonic hd (hu.comp_realBallMobius hz) hr0 hr1

/-! ### 3. Boundary Uniqueness, Radial Dilations, and Bounded Representation -/

private lemma surjective_inclusionInDoubleDual_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e := InnerProductSpace.toDual ℝ H
  refine ⟨e.symm (Φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap), ?_⟩
  ext ℓ
  set y : H := e.symm ℓ
  rw [← e.apply_symm_apply ℓ]
  change (e y) (e.symm (Φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap)) = Φ (e y)
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
    ← InnerProductSpace.toDual_apply_apply, e.apply_symm_apply]
  rfl

private lemma exists_weakLimit_L2_bound_genPoisson {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α β : ℝ) {M : ℝ} (hM : 0 ≤ M) {g : ℕ → sphere (0 : E) 1 → ℝ}
    (hg_cont : ∀ k, Continuous (g k)) (hg_bd : ∀ k w, |g k w| ≤ M) :
    ∃ (f : sphere (0 : E) 1 → ℝ) (φ : ℕ → ℕ), Measurable f ∧ (∀ w, |f w| ≤ M) ∧ StrictMono φ ∧
      ∀ x ∈ ball (0 : E) 1,
        Tendsto (fun m ↦ genPoissonIntegral α β (g (φ m)) x) atTop
          (𝓝 (genPoissonIntegral α β f x)) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  let K : Set (Lp ℝ 2 σ) := {u | ∀ᵐ w ∂σ, |u w| ≤ M}
  have hK_closed : IsClosed K := by
    rw [← isSeqClosed_iff_isClosed]
    intro uSeq u huSeq hu_lim
    obtain ⟨φ, -, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hu_lim).exists_seq_tendsto_ae
    filter_upwards [ae_all_iff.mpr fun m ↦ huSeq (φ m), hφ_ae] with w hw_bd hw_lim
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hw_lim)
      (Eventually.of_forall hw_bd)
  have hK_conv : Convex ℝ K := by
    intro u hu v hv a b ha hb hab
    filter_upwards [hu, hv, Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u,
      Lp.coeFn_smul b v] with w hwu hwv hadd hsm1 hsm2
    rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc |a * u w + b * v w|
        ≤ |a * u w| + |b * v w| := abs_add_le _ _
      _ = a * |u w| + b * |v w| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * M + b * M := by nlinarith
      _ = M := by rw [← add_mul, hab, one_mul]
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Lp ℝ 2 σ)]
    refine ⟨M, fun u hu ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    have hconst_mem : MemLp (fun _ : sphere (0 : E) 1 ↦ M) 2 σ := memLp_const M
    have hle : ‖u‖ ≤ ‖hconst_mem.toLp (fun _ : sphere (0 : E) 1 ↦ M)‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [hu, hconst_mem.coeFn_toLp] with w hwu hwc
      rw [hwc, Real.norm_eq_abs, Real.norm_of_nonneg hM]; exact hwu
    have hcnorm : ‖hconst_mem.toLp (fun _ : sphere (0 : E) 1 ↦ M)‖ ≤ M := by
      have hsq : ‖hconst_mem.toLp (fun _ : sphere (0 : E) 1 ↦ M)‖ ^ 2 ≤ M ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : (fun w : sphere (0 : E) 1 ↦
            ⟪(hconst_mem.toLp (fun _ ↦ M)) w, (hconst_mem.toLp (fun _ ↦ M)) w⟫) =ᵐ[σ]
            fun _ ↦ M ^ 2 := by
          filter_upwards [hconst_mem.coeFn_toLp] with w hw
          rw [hw, real_inner_self_eq_norm_sq, Real.norm_of_nonneg hM]
        rw [integral_congr_ae heq, integral_const, smul_eq_mul]
        have huniv : σ.real univ ≤ 1 := by
          rcases subsingleton_or_nontrivial E with hE | hE
          · have : IsEmpty (sphere (0 : E) 1) := ⟨fun y ↦ by
              have h0 : (y : E) = 0 := Subsingleton.elim _ _
              have h1 : ‖(y : E)‖ = 1 := norm_eq_of_mem_sphere y
              rw [h0, norm_zero] at h1; norm_num at h1⟩
            have h0 : univ = (∅ : Set (sphere (0 : E) 1)) := Set.eq_empty_of_isEmpty univ
            simp [Measure.real_def, h0]
          · have : IsProbabilityMeasure σ := inferInstance
            simp [Measure.real_def]
        nlinarith [sq_nonneg M, MeasureTheory.measureReal_nonneg (μ := σ) (s := univ)]
      nlinarith [norm_nonneg (hconst_mem.toLp (fun _ : sphere (0 : E) 1 ↦ M))]
    exact hle.trans hcnorm
  have hK_wseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      surjective_inclusionInDoubleDual_hilbert hK_closed hK_conv hK_bdd)
  have hg_mem : ∀ k, MemLp (g k) 2 σ := fun k ↦
    MemLp.of_bound (hg_cont k).aestronglyMeasurable M
      (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hg_bd k w)
  let gLp : ℕ → Lp ℝ 2 σ := fun k ↦ (hg_mem k).toLp (g k)
  have hgLp_mem : ∀ k, gLp k ∈ K := fun k ↦ by
    filter_upwards [(hg_mem k).coeFn_toLp] with w hw; rw [hw]; exact hg_bd k w
  obtain ⟨-, ⟨u, huK, rfl⟩, φ, hφ_mono, hφ_weak⟩ :=
    hK_wseq (fun k ↦ mem_image_of_mem (toWeakSpace ℝ (Lp ℝ 2 σ)) (hgLp_mem k))
  let f₀ : sphere (0 : E) 1 → ℝ := (Lp.aestronglyMeasurable u).mk u
  let f : sphere (0 : E) 1 → ℝ := fun w ↦ max (-M) (min M (f₀ w))
  have hf_ae : f =ᵐ[σ] u := by
    filter_upwards [(Lp.aestronglyMeasurable u).ae_eq_mk, huK] with w hw1 hw2
    have hle : -M ≤ f₀ w ∧ f₀ w ≤ M := abs_le.mp (by dsimp only [f₀]; rwa [← hw1])
    dsimp only [f]; rw [min_eq_right hle.2, max_eq_right hle.1]; exact hw1.symm
  refine ⟨f, φ,
    measurable_const.max (measurable_const.min (Lp.aestronglyMeasurable u).measurable_mk),
    fun w ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
    hφ_mono, fun x hx ↦ ?_⟩
  have hPx_cont := continuous_genPoissonKernel_on_sphere α β hx
  obtain ⟨Cp, hCp⟩ := isCompact_univ.exists_bound_of_continuousOn hPx_cont.continuousOn
  have hPx_mem : MemLp (fun w : sphere (0 : E) 1 ↦ genPoissonKernel α β x (w : E)) 2 σ :=
    MemLp.of_bound hPx_cont.aestronglyMeasurable Cp (ae_of_all _ fun w ↦ hCp w (mem_univ w))
  let PxLp : Lp ℝ 2 σ := hPx_mem.toLp (fun w : sphere (0 : E) 1 ↦ genPoissonKernel α β x (w : E))
  have hweak_ev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hφ_weak) (innerSL ℝ PxLp)
  have hinner_eq : ∀ k : ℕ, innerSL ℝ PxLp (gLp k) = genPoissonIntegral α β (g k) x := fun k ↦ by
    rw [innerSL_apply_apply, L2.inner_def, genPoissonIntegral_def]
    refine integral_congr_ae ?_
    filter_upwards [hPx_mem.coeFn_toLp, (hg_mem k).coeFn_toLp] with w h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hinner_u : innerSL ℝ PxLp u = genPoissonIntegral α β f x := by
    rw [innerSL_apply_apply, L2.inner_def, genPoissonIntegral_def]
    refine integral_congr_ae ?_
    filter_upwards [hPx_mem.coeFn_toLp, hf_ae] with w h1 h2
    rw [h1, ← h2, RCLike.inner_apply, conj_trivial, mul_comm]
  simpa only [hinner_eq, hinner_u] using hweak_ev

private lemma ae_zero_of_integral_mul_continuous_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {d : sphere (0 : E) 1 → ℝ}
    (hd_int : Integrable d (TauCeti.Probability.uniformSphereMeasure E))
    (htest : ∀ φ : sphere (0 : E) 1 → ℝ, Continuous φ →
      ∫ y : sphere (0 : E) 1, d y * φ y ∂TauCeti.Probability.uniformSphereMeasure E = 0) :
    d =ᵐ[TauCeti.Probability.uniformSphereMeasure E] 0 := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  let μ_plus : Measure (sphere (0 : E) 1) := σ.withDensity (fun y ↦ ENNReal.ofReal (max 0 (d y)))
  let μ_minus : Measure (sphere (0 : E) 1) := σ.withDensity (fun y ↦ ENNReal.ofReal (max 0 (-d y)))
  have hfin_d : ∫⁻ y : sphere (0 : E) 1, ENNReal.ofReal |d y| ∂σ < ⊤ := by
    have h_enorm : (fun y : sphere (0 : E) 1 ↦ ENNReal.ofReal |d y|) = fun y ↦ ‖d y‖ₑ := by
      ext y; rw [← Real.norm_eq_abs, ← Real.eNorm_eq_ofReal (norm_nonneg (d y)), eNorm_norm]
    rw [h_enorm]; exact hd_int.hasFiniteIntegral
  have hfin_plus : IsFiniteMeasure μ_plus := by
    constructor; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (max_le (abs_nonneg _)
      (le_abs_self _))).trans_lt hfin_d
  have hfin_minus : IsFiniteMeasure μ_minus := by
    constructor; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (max_le (abs_nonneg _)
      (neg_le_abs _))).trans_lt hfin_d
  have h_pos_int : Integrable (fun y : sphere (0 : E) 1 ↦ max 0 (d y)) σ :=
    hd_int.norm.mono (aestronglyMeasurable_const.sup hd_int.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_eq_abs]
        exact le_trans (max_le (abs_nonneg _) (le_abs_self (d y))) (by simp))
  have h_neg_int : Integrable (fun y : sphere (0 : E) 1 ↦ max 0 (-d y)) σ :=
    hd_int.norm.mono (aestronglyMeasurable_const.sup hd_int.neg.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_eq_abs]
        exact le_trans (max_le (abs_nonneg _) (neg_le_abs (d y))) (by simp))
  have hmeas_eq : μ_plus = μ_minus := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
    have hi_p : Integrable (fun y : sphere (0 : E) 1 ↦ max 0 (d y) * φ y) σ :=
      h_pos_int.mul_bdd φ.continuous.aestronglyMeasurable (ae_of_all _ fun y ↦ hM y (mem_univ y))
    have hi_m : Integrable (fun y : sphere (0 : E) 1 ↦ max 0 (-d y) * φ y) σ :=
      h_neg_int.mul_bdd φ.continuous.aestronglyMeasurable (ae_of_all _ fun y ↦ hM y (mem_univ y))
    have h_lhs : ∫ y : sphere (0 : E) 1, φ y ∂μ_plus =
        ∫ y : sphere (0 : E) 1, max 0 (d y) * φ y ∂σ := by
      rw [integral_withDensity_eq_integral_toReal_smul₀
        (aemeasurable_const.max hd_int.aestronglyMeasurable.aemeasurable).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_left _ _)]
    have h_rhs : ∫ y : sphere (0 : E) 1, φ y ∂μ_minus =
        ∫ y : sphere (0 : E) 1, max 0 (-d y) * φ y ∂σ := by
      have hm_neg : AEMeasurable (fun y : sphere (0 : E) 1 ↦ ENNReal.ofReal (max 0 (-d y))) σ :=
        (aemeasurable_const.max hd_int.neg.aestronglyMeasurable.aemeasurable).ennreal_ofReal
      rw [integral_withDensity_eq_integral_toReal_smul₀ hm_neg
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_left _ _)]
    rw [h_lhs, h_rhs, ← sub_eq_zero, ← integral_sub hi_p hi_m]
    have hsub_eq : (fun y : sphere (0 : E) 1 ↦ max 0 (d y) * φ y - max 0 (-d y) * φ y) =
        fun y ↦ d y * φ y := by
      ext y; by_cases hy : 0 ≤ d y
      · rw [max_eq_right hy, max_eq_left (by linarith), zero_mul, sub_zero]
      · push Not at hy; rw [max_eq_left hy.le, max_eq_right (by linarith), zero_mul, zero_sub]; ring
    rw [hsub_eq]; exact htest φ φ.continuous
  have hd_set : ∀ s : Set (sphere (0 : E) 1), MeasurableSet s →
      ∫ y in s, d y ∂σ = 0 := fun s hs ↦ by
    have hl : ∫⁻ y in s, ENNReal.ofReal (max 0 (d y)) ∂σ =
        ∫⁻ y in s, ENNReal.ofReal (max 0 (-d y)) ∂σ := by
      have hmu := congrArg (fun μ : Measure (sphere (0 : E) 1) ↦ μ s) hmeas_eq
      change σ.withDensity (fun y ↦ ENNReal.ofReal (max 0 (d y))) s =
        σ.withDensity (fun y ↦ ENNReal.ofReal (max 0 (-d y))) s at hmu
      rwa [withDensity_apply _ hs, withDensity_apply _ hs] at hmu
    have h1 : ∫ y in s, max 0 (d y) ∂σ = (∫⁻ y in s, ENNReal.ofReal (max 0 (d y)) ∂σ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_left _ _)
        h_pos_int.aestronglyMeasurable.restrict
    have h2 : ∫ y in s, max 0 (-d y) ∂σ = (∫⁻ y in s, ENNReal.ofReal (max 0 (-d y)) ∂σ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_left _ _)
        h_neg_int.aestronglyMeasurable.restrict
    have hsub : (fun y : sphere (0 : E) 1 ↦ max 0 (d y) - max 0 (-d y)) = d := by
      ext y; by_cases hy : 0 ≤ d y
      · rw [max_eq_right hy, max_eq_left (by linarith), sub_zero]
      · push Not at hy; rw [max_eq_left hy.le, max_eq_right (by linarith), zero_sub, neg_neg]
    rw [← hsub, integral_sub h_pos_int.integrableOn h_neg_int.integrableOn, h1, h2, hl, sub_self]
  let d₀ : sphere (0 : E) 1 → ℝ := hd_int.aestronglyMeasurable.mk d
  have hd₀_ae : d =ᵐ[σ] d₀ := hd_int.aestronglyMeasurable.ae_eq_mk
  have hd₀_meas : Measurable d₀ := hd_int.aestronglyMeasurable.measurable_mk
  have hd₀_int : Integrable d₀ σ := hd_int.congr hd₀_ae
  have h_pos_0 : ∫ y in {y | 0 < d₀ y}, d₀ y ∂σ = 0 := by
    have hm : MeasurableSet {y : sphere (0 : E) 1 | 0 < d₀ y} :=
      measurableSet_lt measurable_const hd₀_meas
    rw [← setIntegral_congr_ae hm (hd₀_ae.mono fun y hy _ ↦ hy)]
    exact hd_set _ hm
  have h_neg_0 : ∫ y in {y | d₀ y < 0}, (-d₀ y) ∂σ = 0 := by
    have hm : MeasurableSet {y : sphere (0 : E) 1 | d₀ y < 0} :=
      measurableSet_lt hd₀_meas measurable_const
    rw [integral_neg, ← setIntegral_congr_ae hm (hd₀_ae.mono fun y hy _ ↦ hy),
      hd_set _ hm, neg_zero]
  have h_ae_pos : ∀ᵐ y ∂σ.restrict {y | 0 < d₀ y}, d₀ y = 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hd₀_int.integrableOn).mp h_pos_0
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const hd₀_meas)] with y hy
    exact le_of_lt hy
  have h_ae_neg : ∀ᵐ y ∂σ.restrict {y | d₀ y < 0}, -d₀ y = 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hd₀_int.neg.integrableOn).mp h_neg_0
    filter_upwards [ae_restrict_mem (measurableSet_lt hd₀_meas measurable_const)] with y hy
    exact neg_nonneg.mpr (le_of_lt hy)
  have h_pos_ae : ∀ᵐ y ∂σ, 0 < d₀ y → d₀ y = 0 :=
    (ae_restrict_iff' (measurableSet_lt measurable_const hd₀_meas)).mp h_ae_pos
  have h_neg_ae : ∀ᵐ y ∂σ, d₀ y < 0 → -d₀ y = 0 :=
    (ae_restrict_iff' (measurableSet_lt hd₀_meas measurable_const)).mp h_ae_neg
  filter_upwards [hd₀_ae, h_pos_ae, h_neg_ae] with y hy hpy hny
  rw [hy]
  rcases lt_trichotomy (d₀ y) 0 with hlt | heq | hgt
  · linarith [hny hlt]
  · exact heq
  · exact hpy hgt

private lemma ae_eq_of_genPoissonIntegral_eq_core {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α β : ℝ) {f₁ f₂ : sphere (0 : E) 1 → ℝ}
    (hf₁ : Integrable f₁ (TauCeti.Probability.uniformSphereMeasure E))
    (hf₂ : Integrable f₂ (TauCeti.Probability.uniformSphereMeasure E))
    (heq : EqOn (genPoissonIntegral α β f₁) (genPoissonIntegral α β f₂) (ball (0 : E) 1))
    (hunif : ∀ φ : sphere (0 : E) 1 → ℝ, Continuous φ →
      TendstoUniformly (fun r : ℝ ↦ fun x : sphere (0 : E) 1 ↦
        genPoissonIntegral α β φ (r • (x : E))) φ (𝓝[<] 1))
    (hcont_int : ∀ (φ : sphere (0 : E) 1 → ℝ) (r : ℝ), Continuous φ → 0 ≤ r → r < 1 →
      Continuous (fun y : sphere (0 : E) 1 ↦ genPoissonIntegral α β φ (r • (y : E)))) :
    f₁ =ᶠ[ae (TauCeti.Probability.uniformSphereMeasure E)] f₂ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  let d : sphere (0 : E) 1 → ℝ := f₁ - f₂
  have hd_int : Integrable d σ := hf₁.sub hf₂
  have hd_zero : ∀ x ∈ ball (0 : E) 1, genPoissonIntegral α β d x = 0 := fun x hx ↦ by
    dsimp only [d]; rw [genPoissonIntegral_sub α β hx hf₁ hf₂, heq hx, sub_self]
  have hd_ae : d =ᵐ[σ] 0 := by
    refine ae_zero_of_integral_mul_continuous_eq_zero hd_int fun φ hφ ↦ ?_
    have hP_unif := Metric.tendstoUniformly_iff.mp (hunif φ hφ)
    have hI_r : ∀ r : ℝ, 0 ≤ r → r < 1 →
        ∫ y : sphere (0 : E) 1, d y * genPoissonIntegral α β φ (r • (y : E)) ∂σ = 0 :=
      fun r hr0 hr1 ↦ by
        let K : sphere (0 : E) 1 → sphere (0 : E) 1 → ℝ := fun y w ↦
          d y * (genPoissonKernel α β (r • (y : E)) (w : E) * φ w)
        have hker_symm : ∀ y w : sphere (0 : E) 1,
            genPoissonKernel α β (r • (y : E)) (w : E) =
              genPoissonKernel α β (r • (w : E)) (y : E) := fun y w ↦ by
          rw [genPoissonKernel_def, genPoissonKernel_def, norm_smul, norm_smul,
            norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere w, mul_one]
          congr 2
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
            norm_smul, norm_smul, norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere w, mul_one,
            real_inner_smul_left, real_inner_smul_left, real_inner_comm (y : E) (w : E)]
        have hP_cont : Continuous (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
            genPoissonKernel α β (r • (p.1 : E)) (p.2 : E) * φ p.2) := by
          have h1 : Continuous (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
              genPoissonKernel α β (r • (p.1 : E)) (p.2 : E)) := by
            have hnorm_pos : ∀ p : sphere (0 : E) 1 × sphere (0 : E) 1,
                0 < ‖r • (p.1 : E) - (p.2 : E)‖ := fun p ↦ by
              have h1 : ‖r • (p.1 : E)‖ = r := by
                rw [norm_smul, Real.norm_of_nonneg hr0, norm_eq_of_mem_sphere p.1, mul_one]
              have hle : 1 - r ≤ ‖r • (p.1 : E) - (p.2 : E)‖ := by
                simpa only [norm_eq_of_mem_sphere p.2, h1, norm_sub_rev] using
                  norm_sub_norm_le (p.2 : E) (r • (p.1 : E))
              linarith
            have hne : ∀ p : sphere (0 : E) 1 × sphere (0 : E) 1,
                ‖r • (p.1 : E) - (p.2 : E)‖ ^ (2 * β) ≠ 0 :=
              fun p ↦ (Real.rpow_pos_of_pos (hnorm_pos p) _).ne'
            have hc1 : Continuous (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
                (1 - ‖r • (p.1 : E)‖ ^ 2) ^ α) := by
              refine (continuous_const.sub (((continuous_const.smul
                (continuous_subtypeVal.comp continuous_fst)).norm).pow 2)).rpow_const
                fun p ↦ Or.inl ?_
              change 1 - ‖r • (p.1 : E)‖ ^ 2 ≠ 0
              have h1 : ‖r • (p.1 : E)‖ = r := by
                rw [norm_smul, Real.norm_of_nonneg hr0, norm_eq_of_mem_sphere p.1, mul_one]
              rw [h1]; nlinarith
            have hc2 : Continuous (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
                ‖r • (p.1 : E) - (p.2 : E)‖ ^ (2 * β)) :=
              (((continuous_const.smul (continuous_subtypeVal.comp continuous_fst)).sub
                (continuous_subtypeVal.comp continuous_snd)).norm).rpow_const
                fun p ↦ Or.inl (hnorm_pos p).ne'
            have hdiv : Continuous (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
                (1 - ‖r • (p.1 : E)‖ ^ 2) ^ α / ‖r • (p.1 : E) - (p.2 : E)‖ ^ (2 * β)) :=
              hc1.div hc2 hne
            simp_rw [genPoissonKernel_def]; exact hdiv
          exact h1.mul (hφ.comp continuous_snd)
        obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (univ : Set (sphere (0 : E) 1 ×
          sphere (0 : E) 1))).exists_bound_of_continuousOn hP_cont.continuousOn
        have hint_K : Integrable (uncurry K) (σ.prod σ) := by
          have hmeas_K : AEStronglyMeasurable (uncurry K) (σ.prod σ) :=
            (hd_int.aestronglyMeasurable.comp_fst).mul hP_cont.aestronglyMeasurable
          have hbd_K : Integrable (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ |d p.1| * C)
              (σ.prod σ) := (hd_int.norm.mul_const C).comp_fst σ
          refine hbd_K.mono' hmeas_K (ae_of_all _ fun p ↦ ?_)
          rw [uncurry_apply_pair, norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hC p (mem_univ p)) (abs_nonneg _)
        have hswap := integral_integral_swap hint_K
        calc ∫ y : sphere (0 : E) 1, d y * genPoissonIntegral α β φ (r • (y : E)) ∂σ
            = ∫ y : sphere (0 : E) 1, ∫ w : sphere (0 : E) 1, K y w ∂σ ∂σ := by
                congr 1; ext y; rw [genPoissonIntegral_def, integral_const_mul]
          _ = ∫ w : sphere (0 : E) 1, ∫ y : sphere (0 : E) 1, K y w ∂σ ∂σ := hswap
          _ = ∫ w : sphere (0 : E) 1, φ w * genPoissonIntegral α β d (r • (w : E)) ∂σ := by
                congr 1; ext w
                have heq_in : (fun y : sphere (0 : E) 1 ↦ K y w) =
                    fun y : sphere (0 : E) 1 ↦
                      φ w * (genPoissonKernel α β (r • (w : E)) (y : E) * d y) := by
                  ext y; dsimp only [K]; rw [hker_symm y w]; ring
                rw [heq_in, integral_const_mul, genPoissonIntegral_def]
          _ = 0 := by
                have hzero_in : ∀ w : sphere (0 : E) 1,
                    φ w * genPoissonIntegral α β d (r • (w : E)) = 0 := fun w ↦ by
                  rw [hd_zero _ (smul_mem_ball_of_mem_sphere hr0 hr1 w), mul_zero]
                simp [hzero_in]
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    have hD_pos : 0 < (∫ y : sphere (0 : E) 1, |d y| ∂σ) + 1 := by
      linarith [integral_nonneg (μ := σ) (fun y : sphere (0 : E) 1 ↦ abs_nonneg (d y))]
    set δ : ℝ := ε / ((∫ y : sphere (0 : E) 1, |d y| ∂σ) + 1)
    have hδ : 0 < δ := div_pos hε hD_pos
    obtain ⟨r, hr_mem, hr_unif⟩ :=
      (Filter.Eventually.and (Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)) (hP_unif δ hδ)).exists
    have hPc := hcont_int φ r hφ hr_mem.1 hr_mem.2
    have hdiff : ∫ y : sphere (0 : E) 1, d y * φ y ∂σ =
        ∫ y : sphere (0 : E) 1,
          d y * (φ y - genPoissonIntegral α β φ (r • (y : E))) ∂σ := by
      have hi1 : Integrable (fun y : sphere (0 : E) 1 ↦ d y * φ y) σ := by
        obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
        exact hd_int.mul_bdd hφ.aestronglyMeasurable (ae_of_all _ fun y ↦ hM y (mem_univ y))
      have hi2 : Integrable (fun y : sphere (0 : E) 1 ↦
          d y * genPoissonIntegral α β φ (r • (y : E))) σ := by
        obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hPc.continuousOn
        exact hd_int.mul_bdd hPc.aestronglyMeasurable (ae_of_all _ fun y ↦ hM y (mem_univ y))
      rw [show (fun y ↦ d y * (φ y - genPoissonIntegral α β φ (r • (y : E)))) =
          fun y ↦ d y * φ y - d y * genPoissonIntegral α β φ (r • (y : E)) by
        ext y; ring, integral_sub hi1 hi2, hI_r r hr_mem.1 hr_mem.2, sub_zero]
    rw [Real.dist_eq, sub_zero, hdiff, ← Real.norm_eq_abs]
    have hi_diff : Integrable (fun y : sphere (0 : E) 1 ↦
        d y * (φ y - genPoissonIntegral α β φ (r • (y : E)))) σ := by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hφ.sub hPc).continuousOn
      exact hd_int.mul_bdd (hφ.sub hPc).aestronglyMeasurable (ae_of_all _ fun y ↦ hM y (mem_univ y))
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hi_diff.norm
      (hd_int.norm.mul_const δ) fun y ↦ ?_).trans ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (hr_unif y).le (abs_nonneg _)
    · rw [integral_mul_const]
      have hInt_eq : ∫ y : sphere (0 : E) 1, ‖d y‖ ∂σ = ∫ y : sphere (0 : E) 1, |d y| ∂σ := rfl
      rw [hInt_eq, show δ = ε / ((∫ y : sphere (0 : E) 1, |d y| ∂σ) + 1) from rfl]
      rw [mul_div_assoc', div_le_iff₀ hD_pos]
      nlinarith [integral_nonneg (μ := σ) (fun y : sphere (0 : E) 1 ↦ abs_nonneg (d y))]
  filter_upwards [hd_ae] with y hy; exact sub_eq_zero.mp hy

section EuclideanUniquenessAndRep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **`σ^0`-almost everywhere boundary uniqueness for `genPoissonIntegral 1 (dim E / 2)`**:
if `f₁, f₂ : sphere (0 : E) 1 → ℝ` are integrable against `uniformSphereMeasure E` and have equal
Euclidean Poisson integrals on `ball (0 : E) 1`, then `f₁ =ᵐ[uniformSphereMeasure E] f₂`. -/
theorem ae_eq_of_genPoissonIntegral_one_half_dim_eq (hd : 1 ≤ Module.finrank ℝ E)
    {f₁ f₂ : sphere (0 : E) 1 → ℝ}
    (hf₁ : Integrable f₁ (TauCeti.Probability.uniformSphereMeasure E))
    (hf₂ : Integrable f₂ (TauCeti.Probability.uniformSphereMeasure E))
    (heq : EqOn (genPoissonIntegral 1 ((Module.finrank ℝ E : ℝ) / 2) f₁)
      (genPoissonIntegral 1 ((Module.finrank ℝ E : ℝ) / 2) f₂) (ball (0 : E) 1)) :
    f₁ =ᶠ[ae (TauCeti.Probability.uniformSphereMeasure E)] f₂ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact ae_eq_of_genPoissonIntegral_eq_core 1 ((Module.finrank ℝ E : ℝ) / 2) hf₁ hf₂ heq
    (fun φ hφ ↦ tendsto_uniformly_genPoissonIntegral_one_half_dim_smul hd hφ)
    fun φ r hφ hr0 hr1 ↦
      (contDiffOn_genPoissonIntegral_one_half_dim
        (integrable_compact hφ)).continuousOn.comp_continuous
        ((continuous_const (y := r)).smul continuous_subtypeVal)
        fun y ↦ smul_mem_ball_of_mem_sphere hr0 hr1 y

/-- **Bounded Euclidean Poisson integral representation (signed `L^∞` bound)**:
in dimension `1 ≤ Module.finrank ℝ E`, every function `u : E → ℝ` harmonic on `ball (0 : E) 1`
satisfying `|u x| ≤ M` (`0 ≤ M`) on `ball (0 : E) 1` is `genPoissonIntegral 1 (dim E / 2) f`
for a measurable `f : sphere (0 : E) 1 → ℝ` with `∀ w, |f w| ≤ M`. -/
theorem exists_genPoissonIntegral_one_half_dim_eq_of_harmonicOnNhd
    (hd : 1 ≤ Module.finrank ℝ E) {u : E → ℝ} {M : ℝ}
    (hu : HarmonicOnNhd u (ball (0 : E) 1)) (hM : 0 ≤ M)
    (hbdd : ∀ x ∈ ball (0 : E) 1, |u x| ≤ M) :
    ∃ f : sphere (0 : E) 1 → ℝ, Measurable f ∧ (∀ w, |f w| ≤ M) ∧
      ∀ x ∈ ball (0 : E) 1,
        u x = genPoissonIntegral 1 ((Module.finrank ℝ E : ℝ) / 2) f x := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨rSeq, hr_pos, hr_lt, hr_lim⟩ := exists_radius_seq
  let g : ℕ → sphere (0 : E) 1 → ℝ := fun k w ↦ u (rSeq k • (w : E))
  have hg_cont : ∀ k, Continuous (g k) := fun k ↦
    (hu.continuousOn).comp_continuous ((continuous_const (y := rSeq k)).smul continuous_subtypeVal)
      fun w ↦ smul_mem_ball_of_mem_sphere (hr_pos k).le (hr_lt k) w
  have hg_bd : ∀ k w, |g k w| ≤ M :=
    fun k w ↦ hbdd _ (smul_mem_ball_of_mem_sphere (hr_pos k).le (hr_lt k) w)
  have hrep_k : ∀ k, ∀ x ∈ ball (0 : E) 1,
      u (rSeq k • x) = genPoissonIntegral 1 ((Module.finrank ℝ E : ℝ) / 2) (g k) x := by
    intro k x hx
    let v : E → ℝ := fun y ↦ u (rSeq k • y)
    have hv_harm : HarmonicOnNhd v (ball (0 : E) 1) := by
      have hpre : ball (0 : E) 1 ⊆ (fun y : E ↦ rSeq k • y) ⁻¹' ball (0 : E) 1 := fun y hy ↦ by
        rw [mem_preimage, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hr_pos k).le]
        have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
        nlinarith [hr_lt k, norm_nonneg y]
      exact ((TauCeti.harmonicOnNhd_comp_smul_right_iff (rSeq k) (hr_pos k).ne').mpr hu).mono hpre
    have hv_cont : ContinuousOn v (closedBall (0 : E) 1) :=
      hu.continuousOn.comp (continuous_const.smul continuous_id).continuousOn fun y hy ↦ by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hr_pos k).le]
        have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
        have hmul : rSeq k * ‖y‖ ≤ rSeq k * 1 := mul_le_mul_of_nonneg_left hy1 (hr_pos k).le
        linarith [hr_lt k]
    exact eqOn_genPoissonIntegral_one_half_dim_of_harmonicOnNhd_continuousOn hd hv_harm hv_cont hx
  obtain ⟨f, φ, hf_meas, hf_bd, hφ_mono, hφ_lim⟩ :=
    exists_weakLimit_L2_bound_genPoisson 1 ((Module.finrank ℝ E : ℝ) / 2) hM hg_cont hg_bd
  refine ⟨f, hf_meas, hf_bd, fun x hx ↦ ?_⟩
  have hu_lim : Tendsto (fun m ↦ u (rSeq (φ m) • x)) atTop (𝓝 (u x)) := by
    have ht : Tendsto (fun r : ℝ ↦ r • x) (𝓝[<] 1) (𝓝 ((1 : ℝ) • x)) :=
      (continuous_id.smul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [one_smul] at ht
    exact (hu.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)).tendsto.comp
      (ht.comp (hr_lim.comp hφ_mono.tendsto_atTop))
  have heq : (fun m ↦ u (rSeq (φ m) • x)) =
      fun m ↦ genPoissonIntegral 1 ((Module.finrank ℝ E : ℝ) / 2) (g (φ m)) x :=
    funext fun m ↦ hrep_k (φ m) x hx
  rw [heq] at hu_lim
  exact tendsto_nhds_unique hu_lim (hφ_lim x hx)

/-- **Bounded Euclidean Poisson integral representation (interval `Icc a b` form)**:
in dimension `1 ≤ Module.finrank ℝ E`, every function `u : E → ℝ` harmonic on `ball (0 : E) 1`
with values in `Icc a b` on `ball (0 : E) 1` (`a ≤ b`) is `genPoissonIntegral 1 (dim E / 2) f`
for a measurable `f : sphere (0 : E) 1 → ℝ` with `∀ w, f w ∈ Icc a b`. -/
theorem exists_mem_Icc_genPoissonIntegral_one_half_dim_eq_of_harmonicOnNhd
    (hd : 1 ≤ Module.finrank ℝ E) {u : E → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : HarmonicOnNhd u (ball (0 : E) 1)) (hbdd : ∀ x ∈ ball (0 : E) 1, u x ∈ Icc a b) :
    ∃ f : sphere (0 : E) 1 → ℝ, Measurable f ∧ (∀ w, f w ∈ Icc a b) ∧
      ∀ x ∈ ball (0 : E) 1,
        u x = genPoissonIntegral 1 ((Module.finrank ℝ E : ℝ) / 2) f x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let c : ℝ := (a + b) / 2
  let M : ℝ := (b - a) / 2
  have hM : 0 ≤ M := by dsimp only [M]; linarith
  let v : E → ℝ := fun x ↦ u x - c
  have hv_harm : HarmonicOnNhd v (ball (0 : E) 1) := fun x hx ↦ (hu x hx).sub (harmonicAt_const c)
  have hv_bd : ∀ x ∈ ball (0 : E) 1, |v x| ≤ M := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hbdd x hx
    exact abs_le.mpr ⟨by dsimp only [v, c, M]; linarith, by dsimp only [v, c, M]; linarith⟩
  obtain ⟨g, hg_meas, hg_bd, hg_rep⟩ :=
    exists_genPoissonIntegral_one_half_dim_eq_of_harmonicOnNhd hd hv_harm hM hv_bd
  refine ⟨fun w ↦ g w + c, hg_meas.add_const c, fun w ↦ ?_, fun x hx ↦ ?_⟩
  · have hgw := abs_le.mp (hg_bd w)
    exact ⟨by dsimp only [c, M] at *; linarith, by dsimp only [c, M] at *; linarith⟩
  · have : CompactSpace (sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
    have hg_int : Integrable g (TauCeti.Probability.uniformSphereMeasure E) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable M
        (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hg_bd w)
    have hconst : genPoissonIntegral 1 ((Module.finrank ℝ E : ℝ) / 2) (fun _ ↦ c) x = c := by
      rw [genPoissonIntegral_def, integral_mul_const, integral_genPoissonKernel_one_half_dim hd hx,
        one_mul]
    rw [show (fun w : sphere (0 : E) 1 ↦ g w + c) = g + fun _ ↦ c from rfl,
      genPoissonIntegral_add 1 ((Module.finrank ℝ E : ℝ) / 2) hx hg_int (integrable_const c),
      ← hg_rep x hx, hconst]
    simp [v]

end EuclideanUniquenessAndRep

section HyperbolicUniquenessAndRep

/-- **`σ^0`-almost everywhere boundary uniqueness for `hyperbolicPoissonIntegral`**:
in dimension `2 ≤ Module.finrank ℝ E`, if `f₁, f₂ : sphere (0 : E) 1 → ℝ` are integrable
against `uniformSphereMeasure E` and have equal hyperbolic Poisson integrals on `ball (0 : E) 1`,
then `f₁ =ᵐ[uniformSphereMeasure E] f₂`. -/
theorem ae_eq_of_hyperbolicPoissonIntegral_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) {f₁ f₂ : sphere (0 : E) 1 → ℝ}
    (hf₁ : Integrable f₁ (TauCeti.Probability.uniformSphereMeasure E))
    (hf₂ : Integrable f₂ (TauCeti.Probability.uniformSphereMeasure E))
    (heq : EqOn (hyperbolicPoissonIntegral f₁) (hyperbolicPoissonIntegral f₂) (ball (0 : E) 1)) :
    f₁ =ᶠ[ae (TauCeti.Probability.uniformSphereMeasure E)] f₂ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  refine ae_eq_of_genPoissonIntegral_eq_core
    ((Module.finrank ℝ E : ℝ) - 1) ((Module.finrank ℝ E : ℝ) - 1) hf₁ hf₂ heq
    (fun φ hφ ↦ tendsto_uniformly_hyperbolicPoissonIntegral_smul hd hφ)
    fun φ r hφ hr0 hr1 ↦ ?_
  change Continuous (fun y : sphere (0 : E) 1 ↦ hyperbolicPoissonIntegral φ (r • (y : E)))
  exact (contDiffOn_hyperbolicPoissonIntegral (integrable_compact hφ)).continuousOn.comp_continuous
    ((continuous_const (y := r)).smul continuous_subtypeVal)
    fun y ↦ smul_mem_ball_of_mem_sphere hr0 hr1 y

private lemma exists_orthApproxId (n : ℕ) :
    ∃ ψ : ℕ → Matrix.orthogonalGroup (Fin n) ℝ → ℝ,
      (∀ k, Continuous (ψ k)) ∧ (∀ k U, 0 ≤ ψ k U) ∧
      (∀ k, ∫ U, ψ k U ∂orthHaar n = 1) ∧
      (∀ k U, ψ k U ≠ 0 → ∀ z : Rn n, ‖orthAct U⁻¹ z - z‖ ≤ ((k : ℝ) + 1)⁻¹ * ‖z‖) := by
  have : IsProbabilityMeasure (orthHaar n) := isProbabilityMeasure_orthHaar n
  have : Measure.IsHaarMeasure (orthHaar n) := isHaarMeasure_orthHaar n
  let dU : Matrix.orthogonalGroup (Fin n) ℝ → ℝ := fun U ↦
    ∑ i : Fin n, ∑ j : Fin n,
      ‖(U : Matrix (Fin n) (Fin n) ℝ) i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j‖
  have hdU_cont : Continuous dU :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_subtypeVal.matrix_elem i j).sub continuous_const).norm
  have hdU_one : dU 1 = 0 := by simp [dU]
  let φ : ℕ → Matrix.orthogonalGroup (Fin n) ℝ → ℝ := fun k U ↦
    max 0 (1 - ((k : ℝ) + 1) * dU U)
  have hφ_cont : ∀ k, Continuous (φ k) := fun k ↦
    continuous_const.max (continuous_const.sub (continuous_const.mul hdU_cont))
  have hφ_nn : ∀ k U, 0 ≤ φ k U := fun _ _ ↦ le_max_left _ _
  have hφ_int_pos : ∀ k, 0 < ∫ U, φ k U ∂orthHaar n := fun k ↦ by
    let s : Set (Matrix.orthogonalGroup (Fin n) ℝ) := {U | (1 / 2 : ℝ) < φ k U}
    have hopen : IsOpen s := isOpen_lt continuous_const (hφ_cont k)
    have hpos_m : 0 < (orthHaar n) s :=
      hopen.measure_pos (orthHaar n) ⟨1, by simp [s, φ, hdU_one]; norm_num⟩
    have h1_le : (1 / 2 : ℝ) * (orthHaar n).real s ≤ ∫ U in s, φ k U ∂orthHaar n := by
      have h := setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
        (integrable_compact (μ := orthHaar n) (hφ_cont k)).integrableOn hopen.measurableSet
        fun U hU ↦ (mem_ofPred.mp hU).le
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
    have h2_le : ∫ U in s, φ k U ∂orthHaar n ≤ ∫ U, φ k U ∂orthHaar n :=
      setIntegral_le_integral (integrable_compact (hφ_cont k)) (ae_of_all _ (hφ_nn k))
    have hreal_pos : 0 < (orthHaar n).real s :=
      ENNReal.toReal_pos hpos_m.ne' (measure_ne_top _ _)
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hreal_pos]
  let ψ : ℕ → Matrix.orthogonalGroup (Fin n) ℝ → ℝ := fun k U ↦
    (∫ V, φ k V ∂orthHaar n)⁻¹ * φ k U
  refine ⟨ψ, fun k ↦ continuous_const.mul (hφ_cont k),
    fun k U ↦ mul_nonneg (inv_nonneg.mpr (hφ_int_pos k).le) (hφ_nn k U),
    fun k ↦ by rw [integral_const_mul, inv_mul_cancel₀ (hφ_int_pos k).ne'], ?_⟩
  intro k U hne z
  have hφ_pos : 0 < φ k U := (hφ_nn k U).lt_of_ne' fun h0 ↦ hne (by simp [ψ, h0])
  have hdU_lt : dU U < ((k : ℝ) + 1)⁻¹ := by
    have h1 : 0 < 1 - ((k : ℝ) + 1) * dU U := by
      dsimp only [φ] at hφ_pos
      rcases max_choice 0 (1 - ((k : ℝ) + 1) * dU U) with h0 | h1 <;> linarith
    rw [inv_eq_one_div, lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; linarith
  have hcoord : ∀ i : Fin n, ‖(orthAct U⁻¹ z - z) i‖ ≤
      (∑ j : Fin n, ‖(U : Matrix (Fin n) (Fin n) ℝ) j i -
        (1 : Matrix (Fin n) (Fin n) ℝ) j i‖) * ‖z‖ := fun i ↦ by
    have hsub : (orthAct U⁻¹ z - z) i =
        ∑ j : Fin n, ((U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ).val i j -
          (1 : Matrix (Fin n) (Fin n) ℝ) i j) * z j := by
      simp only [PiLp.sub_apply, orthAct, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
        Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsub]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul]
    have hinv_entry :
        ‖(U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ).val i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j‖ =
          ‖(U : Matrix (Fin n) (Fin n) ℝ) j i - (1 : Matrix (Fin n) (Fin n) ℝ) j i‖ := by
      have hUinv : (U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ).val =
          Matrix.conjTranspose (U : Matrix (Fin n) (Fin n) ℝ) := rfl
      rw [hUinv, Matrix.conjTranspose_apply, star_trivial,
        show (U : Matrix (Fin n) (Fin n) ℝ) j i - (1 : Matrix (Fin n) (Fin n) ℝ) i j =
          (U : Matrix (Fin n) (Fin n) ℝ) j i - (1 : Matrix (Fin n) (Fin n) ℝ) j i by
            simp [Matrix.one_apply, eq_comm]]
    rw [hinv_entry]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z j) (norm_nonneg _)
  have hnorm_sum : ∀ v : Rn n, ‖v‖ ≤ ∑ i : Fin n, ‖v i‖ := fun v ↦ by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    calc ∑ i : Fin n, ‖v i‖ ^ 2
        ≤ ∑ i : Fin n, ‖v i‖ * ∑ j : Fin n, ‖v j‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)) (norm_nonneg _)
      _ = (∑ i : Fin n, ‖v i‖) ^ 2 := by rw [← Finset.sum_mul, sq]
  have hnorm_le : ‖orthAct U⁻¹ z - z‖ ≤ dU U * ‖z‖ :=
    (hnorm_sum _).trans ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by
      rw [← Finset.sum_mul, Finset.sum_comm]))
  exact hnorm_le.trans (mul_le_mul_of_nonneg_right hdU_lt.le (norm_nonneg z))

private lemma eq_hyperbolicPoissonIntegral_of_tendsto_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) {h : E → ℝ} {f : sphere (0 : E) 1 → ℝ}
    (hh : IsHyperbolicHarmonic h) (hf : Continuous f)
    {rSeq : ℕ → ℝ} (hr_pos : ∀ m, 0 < rSeq m) (hr_lt : ∀ m, rSeq m < 1)
    (hr_lim : Tendsto rSeq atTop (𝓝[<] (1 : ℝ)))
    (hunif : ∀ ε > 0, ∀ᶠ m in atTop,
      ∀ w : sphere (0 : E) 1, dist (h (rSeq m • (w : E))) (f w) < ε) :
    ∀ z ∈ ball (0 : E) 1, h z = hyperbolicPoissonIntegral f z := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hPf : IsHyperbolicHarmonic (hyperbolicPoissonIntegral f) :=
    isHyperbolicHarmonic_hyperbolicPoissonIntegral (by omega) (integrable_compact hf)
  have hP_unif :=
    Metric.tendstoUniformly_iff.mp (tendsto_uniformly_hyperbolicPoissonIntegral_smul hd hf)
  intro z hz
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hmem : ∀ᶠ m in atTop,
      (∀ w : sphere (0 : E) 1,
        dist (f w) (hyperbolicPoissonIntegral f (rSeq m • (w : E))) < ε / 2) ∧
      (∀ w : sphere (0 : E) 1, dist (h (rSeq m • (w : E))) (f w) < ε / 2) ∧ ‖z‖ < rSeq m := by
    filter_upwards [hr_lim.eventually (hP_unif (ε / 2) (half_pos hε)),
      hunif (ε / 2) (half_pos hε),
      hr_lim.eventually (Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hz))] with m h1 h2 h3
    exact ⟨h1, h2, h3.1⟩
  obtain ⟨m, hP_m, hh_m, hzr⟩ := hmem.exists
  set R : ℝ := rSeq m
  have hR0 : 0 < R := hr_pos m
  have hR1 : R < 1 := hr_lt m
  have hbd_sph : ∀ w ∈ sphere (0 : E) R, |h w - hyperbolicPoissonIntegral f w| ≤ ε := by
    intro w hw
    let u : sphere (0 : E) 1 := ⟨R⁻¹ • w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le,
        mem_sphere_zero_iff_norm.mp hw, inv_mul_cancel₀ hR0.ne']⟩
    have hRu : R • (u : E) = w := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
    have h1 := hh_m u; have h2 := hP_m u; rw [hRu] at h1 h2
    rw [← Real.dist_eq]
    exact (dist_triangle (h w) (f u) (hyperbolicPoissonIntegral f w)).trans (by linarith)
  have hsub1 := hh.sub hPf
  have hsub2 := hPf.sub hh
  have h1 : (h - hyperbolicPoissonIntegral f) z ≤ ε :=
    le_of_hyperbolicLaplacian_nonneg_on_closedBall (by omega) hR0 hR1
      (hsub1.continuousOn.mono (closedBall_subset_ball hR1))
      (hsub1.1.mono (ball_subset_ball hR1.le))
      (fun x hx ↦ (hsub1.2 x (ball_subset_ball hR1.le hx)).ge)
      (fun w hw ↦ (le_abs_self _).trans (hbd_sph w hw)) z (mem_closedBall_zero_iff.mpr hzr.le)
  have h2 : (hyperbolicPoissonIntegral f - h) z ≤ ε :=
    le_of_hyperbolicLaplacian_nonneg_on_closedBall (by omega) hR0 hR1
      (hsub2.continuousOn.mono (closedBall_subset_ball hR1))
      (hsub2.1.mono (ball_subset_ball hR1.le))
      (fun x hx ↦ (hsub2.2 x (ball_subset_ball hR1.le hx)).ge)
      (fun w hw ↦ by
        have := hbd_sph w hw; rw [abs_sub_comm] at this
        exact (le_abs_self _).trans this) z (mem_closedBall_zero_iff.mpr hzr.le)
  simp only [Pi.sub_apply] at h1 h2
  rw [Real.dist_eq, abs_le]; exact ⟨by linarith, h1⟩

private lemma exists_continuous_rep_of_orthConv {n : ℕ} (hn : 2 ≤ n)
    {h : Rn n → ℝ} {M : ℝ} (hh : IsHyperbolicHarmonic h)
    (hbdd : ∀ z ∈ ball (0 : Rn n) 1, |h z| ≤ M)
    {ψ : Matrix.orthogonalGroup (Fin n) ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hF_bdd : ∀ z ∈ ball (0 : Rn n) 1,
      |∫ U, h (orthAct U⁻¹ z) * ψ U ∂orthHaar n| ≤ M) :
    ∃ g : SnR n → ℝ, Continuous g ∧ (∀ w, |g w| ≤ M) ∧
      ∀ z ∈ ball (0 : Rn n) 1,
        (∫ U, h (orthAct U⁻¹ z) * ψ U ∂orthHaar n) = hyperbolicPoissonIntegral g z := by
  have : NeZero n := ⟨by omega⟩
  have : IsProbabilityMeasure (orthHaar n) := isProbabilityMeasure_orthHaar n
  have : Measure.IsMulLeftInvariant (orthHaar n) := isMulLeftInvariant_orthHaar n
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) := secondCountable_orthGroup n
  let F : Rn n → ℝ := fun z ↦ ∫ U, h (orthAct U⁻¹ z) * ψ U ∂orthHaar n
  have hF_hh : IsHyperbolicHarmonic F := isHyperbolicHarmonic_orthConv hh hψ_cont
  obtain ⟨rSeq, hr_pos, hr_lt, hr_tendsto⟩ := exists_radius_seq
  let fk : ℕ → (SnR n →ᵇ ℝ) := fun j ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun w : SnR n ↦ F (rSeq j • (w : Rn n)),
        hF_hh.continuousOn.comp_continuous
          ((continuous_const (y := rSeq j)).smul continuous_subtypeVal)
          fun w ↦ smul_mem_ball_of_mem_sphere (hr_pos j).le (hr_lt j) w⟩
  have hfk_mem : ∀ f ∈ range fk, ∀ w : SnR n, f w ∈ Icc (-M) M := by
    rintro _ ⟨j, rfl⟩ w
    exact abs_le.mp (hF_bdd _ (smul_mem_ball_of_mem_sphere (hr_pos j).le (hr_lt j) w))
  have hfk_equi : Equicontinuous ((↑) : range fk → SnR n → ℝ) := by
    intro w₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨V, hVw, hV0, hV_cont⟩ := exists_orth_transfer_continuousAt w₀
    let Φ : Matrix.orthogonalGroup (Fin n) ℝ → ℝ := fun U ↦
      M * ∫ W, |ψ (U * W) - ψ W| ∂orthHaar n
    have hΦ_cont : Continuous Φ := by
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hψ_cont.continuousOn
      refine continuous_const.mul (continuous_of_dominated (bound := fun _ ↦ 2 * B)
        (fun U ↦ ((hψ_cont.comp (continuous_const.mul continuous_id)).sub
          hψ_cont).abs.aestronglyMeasurable)
        (fun U ↦ ae_of_all _ fun W ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          have h1 : |ψ (U * W)| ≤ B := by simpa [Real.norm_eq_abs] using hB (U * W) (mem_univ _)
          have h2 : |ψ W| ≤ B := by simpa [Real.norm_eq_abs] using hB W (mem_univ _)
          exact (abs_sub _ _).trans (by linarith))
        (integrable_const _)
        (ae_of_all _ fun W ↦ ((hψ_cont.comp (continuous_id.mul continuous_const)).sub
          continuous_const).abs))
    have hΦ_zero : Φ (V w₀) = 0 := by simp [Φ, hV0]
    filter_upwards [(hΦ_cont.continuousAt.comp hV_cont).eventually
      (Iio_mem_nhds (by change Φ (V w₀) < ε; rwa [hΦ_zero]))] with w hw
    rintro ⟨_, j, rfl⟩
    have hball : rSeq j • (w₀ : Rn n) ∈ ball (0 : Rn n) 1 :=
      smul_mem_ball_of_mem_sphere (hr_pos j).le (hr_lt j) w₀
    have hFV : F (rSeq j • (w : Rn n)) =
        ∫ W, h (orthAct W⁻¹ (rSeq j • (w₀ : Rn n))) * ψ (V w * W) ∂orthHaar n := by
      have hrw : rSeq j • (w : Rn n) = orthAct (V w) (rSeq j • (w₀ : Rn n)) := by
        rw [← hVw w, ← map_smul]
      rw [hrw]; dsimp only [F]
      rw [← integral_mul_left_eq_self
        (fun U ↦ h (orthAct U⁻¹ (orthAct (V w) (rSeq j • (w₀ : Rn n)))) * ψ U) (V w)]
      congr 1; ext W
      rw [mul_inv_rev, orthAct_mul, orthAct_inv (V w), LinearIsometryEquiv.symm_apply_apply]
    have hact_cont : Continuous fun W : Matrix.orthogonalGroup (Fin n) ℝ ↦
        h (orthAct W⁻¹ (rSeq j • (w₀ : Rn n))) :=
      hh.continuousOn.comp_continuous
        (continuous_orthAct.comp ((ContinuousInv.continuous_inv
          (G := Matrix.orthogonalGroup (Fin n) ℝ)).prodMk continuous_const))
        fun W ↦ orthAct_mem_ball W⁻¹ hball
    have hψ_shift : Continuous fun W : Matrix.orthogonalGroup (Fin n) ℝ ↦ ψ (V w * W) :=
      hψ_cont.comp ((continuous_const (y := V w)).mul continuous_id)
    have hi1 : Integrable (fun W ↦ h (orthAct W⁻¹ (rSeq j • (w₀ : Rn n))) * ψ (V w * W))
        (orthHaar n) := integrable_compact (hact_cont.mul hψ_shift)
    have hi2 : Integrable (fun W ↦ h (orthAct W⁻¹ (rSeq j • (w₀ : Rn n))) * ψ W)
        (orthHaar n) := integrable_compact (hact_cont.mul hψ_cont)
    have hi_abs : Integrable (fun W ↦ |ψ (V w * W) - ψ W|) (orthHaar n) :=
      integrable_compact (hψ_shift.sub hψ_cont).abs
    have hle_Φ : |F (rSeq j • (w : Rn n)) - F (rSeq j • (w₀ : Rn n))| ≤ Φ (V w) := by
      rw [hFV, show F (rSeq j • (w₀ : Rn n)) =
          ∫ W, h (orthAct W⁻¹ (rSeq j • (w₀ : Rn n))) * ψ W ∂orthHaar n from rfl,
        ← integral_sub hi1 hi2, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono (hi1.sub hi2).norm
        (hi_abs.const_mul M) fun W ↦ ?_).trans (by rw [integral_const_mul]))
      rw [Pi.sub_apply, show h (orthAct W⁻¹ (rSeq j • (w₀ : Rn n))) * ψ (V w * W) -
          h (orthAct W⁻¹ (rSeq j • (w₀ : Rn n))) * ψ W =
          h (orthAct W⁻¹ (rSeq j • (w₀ : Rn n))) * (ψ (V w * W) - ψ W) by ring,
        norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbdd _ (orthAct_mem_ball W⁻¹ hball)) (abs_nonneg _)
    have hdist_le : dist (fk j w) (fk j w₀) ≤ Φ (V w) := by simpa [fk, Real.dist_eq] using hle_Φ
    exact (by simpa [dist_comm] using hdist_le : dist (fk j w₀) (fk j w) ≤ Φ (V w)).trans_lt hw
  have hcomp := BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc
    (range fk) (fun f w hf ↦ hfk_mem f hf w) hfk_equi
  obtain ⟨g, -, φ, hφ_mono, hφ_lim⟩ := hcomp.isSeqCompact fun j ↦ subset_closure ⟨j, rfl⟩
  have hg_bd : ∀ w : SnR n, |g w| ≤ M := fun w ↦ by
    have hpw : Tendsto (fun m ↦ fk (φ m) w) atTop (𝓝 (g w)) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦
        (Metric.tendsto_atTop.mp hφ_lim ε hε).imp fun _ hN m hm ↦
          (BoundedContinuousFunction.dist_coe_le_dist w).trans_lt (hN m hm)
    exact abs_le.mpr ⟨ge_of_tendsto' hpw fun m ↦ (hfk_mem _ ⟨φ m, rfl⟩ w).1,
      le_of_tendsto' hpw fun m ↦ (hfk_mem _ ⟨φ m, rfl⟩ w).2⟩
  refine ⟨g, g.continuous, hg_bd, eq_hyperbolicPoissonIntegral_of_tendsto_sphere
    (by rw [finrank_euclideanSpace_fin]; exact hn) hF_hh g.continuous
    (fun m ↦ hr_pos (φ m)) (fun m ↦ hr_lt (φ m)) (hr_tendsto.comp hφ_mono.tendsto_atTop) ?_⟩
  intro ε hε
  filter_upwards [hφ_lim.eventually (Metric.ball_mem_nhds g hε)] with m hm w
  exact (BoundedContinuousFunction.dist_coe_le_dist w).trans_lt hm

private lemma exists_hyperbolicPoissonIntegral_eq_rn {n : ℕ} (hn : 2 ≤ n)
    {h : Rn n → ℝ} {M : ℝ} (hh : IsHyperbolicHarmonic h) (hM : 0 ≤ M)
    (hbdd : ∀ z ∈ ball (0 : Rn n) 1, |h z| ≤ M) :
    ∃ f : SnR n → ℝ, Measurable f ∧ (∀ w, |f w| ≤ M) ∧
      ∀ z ∈ ball (0 : Rn n) 1, h z = hyperbolicPoissonIntegral f z := by
  have : IsProbabilityMeasure (orthHaar n) := isProbabilityMeasure_orthHaar n
  obtain ⟨ψ, hψ_cont, hψ_nn, hψ_int, hψ_supp⟩ := exists_orthApproxId n
  let F : ℕ → Rn n → ℝ := fun k z ↦ ∫ U, h (orthAct U⁻¹ z) * ψ k U ∂orthHaar n
  have hF_bdd : ∀ k, ∀ z ∈ ball (0 : Rn n) 1, |F k z| ≤ M := fun k z hz ↦ by
    have hcont_U : Continuous fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
        h (orthAct U⁻¹ z) * ψ k U :=
      (hh.continuousOn.comp_continuous
        (continuous_orthAct.comp ((ContinuousInv.continuous_inv
          (G := Matrix.orthogonalGroup (Fin n) ℝ)).prodMk continuous_const))
        fun U ↦ orthAct_mem_ball U⁻¹ hz).mul (hψ_cont k)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      (integrable_compact hcont_U).norm ((integrable_compact (hψ_cont k)).const_mul M)
      fun U ↦ ?_).trans (by rw [integral_const_mul, hψ_int k, mul_one]))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hψ_nn k U)]
    exact mul_le_mul_of_nonneg_right (hbdd _ (orthAct_mem_ball U⁻¹ hz)) (hψ_nn k U)
  have hF_tendsto : ∀ z ∈ ball (0 : Rn n) 1, Tendsto (fun k ↦ F k z) atTop (𝓝 (h z)) := by
    intro z hz
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (hh.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk_lt : ((k : ℝ) + 1)⁻¹ < δ := by
      have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      rw [one_div] at h1; exact h1.trans_lt hN
    have hψ_i : Integrable (ψ k) (orthHaar n) := integrable_compact (hψ_cont k)
    have hint_diff : Integrable (fun U ↦ (h (orthAct U⁻¹ z) - h z) * ψ k U) (orthHaar n) :=
      integrable_compact (((hh.continuousOn.comp_continuous
        (continuous_orthAct.comp ((ContinuousInv.continuous_inv
          (G := Matrix.orthogonalGroup (Fin n) ℝ)).prodMk continuous_const))
        fun U ↦ orthAct_mem_ball U⁻¹ hz).sub continuous_const).mul (hψ_cont k))
    have hsub : F k z - h z = ∫ U, (h (orthAct U⁻¹ z) - h z) * ψ k U ∂orthHaar n := by
      have h1 : Integrable (fun U ↦ h (orthAct U⁻¹ z) * ψ k U) (orthHaar n) :=
        (hint_diff.add (hψ_i.const_mul (h z))).congr (ae_of_all _ fun U ↦ by
          simp only [Pi.add_apply]; ring)
      calc F k z - h z
          = (∫ U, h (orthAct U⁻¹ z) * ψ k U ∂orthHaar n) -
              ∫ U, h z * ψ k U ∂orthHaar n := by rw [integral_const_mul, hψ_int k, mul_one]
        _ = ∫ U, (h (orthAct U⁻¹ z) * ψ k U - h z * ψ k U) ∂orthHaar n :=
            (integral_sub h1 (hψ_i.const_mul (h z))).symm
        _ = _ := by congr 1; ext U; ring
    rw [Real.dist_eq, hsub, ← Real.norm_eq_abs]
    refine ((norm_integral_le_integral_norm _).trans
      ((integral_mono hint_diff.norm (hψ_i.const_mul (ε / 2)) fun U ↦ ?_).trans
        (by rw [integral_const_mul, hψ_int k, mul_one]))).trans_lt (half_lt_self hε)
    by_cases h0 : ψ k U = 0
    · simp [h0]
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hψ_nn k U)]
      have hdist : dist (orthAct U⁻¹ z) z < δ := by
        rw [dist_eq_norm]
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        exact (hψ_supp k U h0 z).trans_lt (by nlinarith [norm_nonneg z])
      exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hδ hdist).le) (hψ_nn k U)
  choose g hg_cont hg_bd hg_rep using
    fun k ↦ exists_continuous_rep_of_orthConv hn hh hbdd (hψ_cont k) (hF_bdd k)
  obtain ⟨f, φ, hf_meas, hf_bd, hφ_mono, hφ_lim⟩ :=
    exists_weakLimit_L2_bound_genPoisson ((n : ℝ) - 1) ((n : ℝ) - 1) hM hg_cont hg_bd
  refine ⟨f, hf_meas, hf_bd, fun z hz ↦ tendsto_nhds_unique
    ((hF_tendsto z hz).comp hφ_mono.tendsto_atTop) ?_⟩
  have heq : ((fun k ↦ F k z) ∘ φ) = fun m ↦ hyperbolicPoissonIntegral (g (φ m)) z :=
    funext fun m ↦ hg_rep (φ m) z hz
  rw [heq]
  simpa only [hyperbolicPoissonIntegral_euclideanSpace_eq] using hφ_lim z hz

/-- **Bounded hyperbolic Poisson integral representation (signed `L^∞` bound)**:
in dimension `2 ≤ Module.finrank ℝ E`, every function `u : E → ℝ` hyperbolic harmonic on
`ball (0 : E) 1` satisfying `|u x| ≤ M` (`0 ≤ M`) on `ball (0 : E) 1` equals
`hyperbolicPoissonIntegral f` for a measurable `f : sphere (0 : E) 1 → ℝ` with
`∀ w, |f w| ≤ M`. -/
theorem exists_hyperbolicPoissonIntegral_eq_of_isHyperbolicHarmonic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) {u : E → ℝ} {M : ℝ}
    (hu : IsHyperbolicHarmonic u) (hM : 0 ≤ M)
    (hbdd : ∀ x ∈ ball (0 : E) 1, |u x| ≤ M) :
    ∃ f : sphere (0 : E) 1 → ℝ, Measurable f ∧ (∀ w, |f w| ≤ M) ∧
      ∀ x ∈ ball (0 : E) 1, u x = hyperbolicPoissonIntegral f x := by
  let n : ℕ := Module.finrank ℝ E
  let L : E ≃ₗᵢ[ℝ] Rn n := (stdOrthonormalBasis ℝ E).repr
  have huL : IsHyperbolicHarmonic (u ∘ L.symm) := hu.comp_linearIsometryEquiv L.symm
  have hbddL : ∀ z ∈ ball (0 : Rn n) 1, |(u ∘ L.symm) z| ≤ M := fun z hz ↦
    hbdd _ (by rwa [mem_ball_zero_iff, L.symm.norm_map, ← mem_ball_zero_iff])
  obtain ⟨g, hg_meas, hg_bd, hg_rep⟩ := exists_hyperbolicPoissonIntegral_eq_rn hd huL hM hbddL
  let eL : sphere (0 : E) 1 → SnR n := fun w ↦ ⟨L (w : E), by
    rw [mem_sphere_zero_iff_norm, L.norm_map]; exact norm_eq_of_mem_sphere w⟩
  have heL_cont : Continuous eL := L.continuous.subtype_map fun w hw ↦ by
    rw [mem_sphere_zero_iff_norm, L.norm_map]; exact mem_sphere_zero_iff_norm.mp hw
  refine ⟨g ∘ eL, hg_meas.comp heL_cont.measurable, fun w ↦ hg_bd _, fun x hx ↦ ?_⟩
  have hLx : L x ∈ ball (0 : Rn n) 1 := by rwa [mem_ball_zero_iff, L.norm_map, ← mem_ball_zero_iff]
  have h1 := hg_rep (L x) hLx
  simp only [Function.comp_apply, L.symm_apply_apply] at h1
  rw [h1, hyperbolicPoissonIntegral_def, hyperbolicPoissonIntegral_def,
    ← genPoissonIntegral_comp_linearIsometryEquiv _ _ L g x]
  simp only [finrank_euclideanSpace_fin]; rfl

/-- **Bounded hyperbolic Poisson integral representation (interval `Icc a b` form)**:
in dimension `2 ≤ Module.finrank ℝ E`, every function `u : E → ℝ` hyperbolic harmonic on
`ball (0 : E) 1` with values in `Icc a b` (`a ≤ b`) equals `hyperbolicPoissonIntegral f` for a
measurable `f : sphere (0 : E) 1 → ℝ` with `∀ w, f w ∈ Icc a b`. -/
theorem exists_mem_Icc_hyperbolicPoissonIntegral_eq_of_isHyperbolicHarmonic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) {u : E → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : IsHyperbolicHarmonic u) (hbdd : ∀ x ∈ ball (0 : E) 1, u x ∈ Icc a b) :
    ∃ f : sphere (0 : E) 1 → ℝ, Measurable f ∧ (∀ w, f w ∈ Icc a b) ∧
      ∀ x ∈ ball (0 : E) 1, u x = hyperbolicPoissonIntegral f x := by
  let c : ℝ := (a + b) / 2
  let M : ℝ := (b - a) / 2
  have hM : 0 ≤ M := by dsimp only [M]; linarith
  let v : E → ℝ := fun x ↦ u x - c
  have hv_hh : IsHyperbolicHarmonic v := hu.sub (isHyperbolicHarmonic_const c)
  have hv_bd : ∀ x ∈ ball (0 : E) 1, |v x| ≤ M := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hbdd x hx
    exact abs_le.mpr ⟨by dsimp only [v, c, M]; linarith, by dsimp only [v, c, M]; linarith⟩
  obtain ⟨g, hg_meas, hg_bd, hg_rep⟩ :=
    exists_hyperbolicPoissonIntegral_eq_of_isHyperbolicHarmonic hd hv_hh hM hv_bd
  refine ⟨fun w ↦ g w + c, hg_meas.add_const c, fun w ↦ ?_, fun x hx ↦ ?_⟩
  · have hgw := abs_le.mp (hg_bd w)
    exact ⟨by dsimp only [c, M] at *; linarith, by dsimp only [c, M] at *; linarith⟩
  · have : CompactSpace (sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
    have hg_int : Integrable g (TauCeti.Probability.uniformSphereMeasure E) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable M
        (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hg_bd w)
    rw [show (fun w : sphere (0 : E) 1 ↦ g w + c) = g + fun _ ↦ c from rfl,
      hyperbolicPoissonIntegral_add hx hg_int (integrable_const c),
      ← hg_rep x hx, hyperbolicPoissonIntegral_const (by omega) c hx]
    simp [v]

end HyperbolicUniquenessAndRep

end HaarAndRepresentation

end InnerProductSpace

