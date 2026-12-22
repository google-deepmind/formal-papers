module

public import PaperLib.Analysis.Sobolev.Duality.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.W1p.ContDiff
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Strauss Radial Decay Lemma and Compact Embedding of $H^1_r(\mathbb{R}^3)$

Radial subspace `H¹_r(ℝ³) ⊂ H¹(ℝ³)`, radial `C¹_c` density via `O(3)` Haar averaging, Strauss
radial decay, `L^p` interpolation (`2 ≤ p ≤ 6`), uniform radial tail decay, Strauss's compact
embedding `H¹_r(ℝ³) ↪ L^p(ℝ³)` (`2 < p < 6`), and infinite-dimensionality of `H¹_r(ℝ³)`.
Reference: W. A. Strauss, *Existence of solitary waves in higher dimensions*, Comm. Math. Phys. 55
(1977), 149–162.
-/

@[expose] public section
noncomputable section
namespace TauCeti
open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "H¹ℝ³" =>
  W1p (volume : Measure (EuclideanSpace ℝ (Fin 3))) (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2

private lemma volume_restrict_top_eq :
    (volume : Measure ℝ³).restrict ((⊤ : Opens ℝ³) : Set ℝ³) = volume := by simp [Opens.coe_top]

private lemma ae_top_iff {P : ℝ³ → Prop} :
    (∀ᵐ x ∂((volume : Measure ℝ³).restrict ((⊤ : Opens ℝ³) : Set ℝ³)), P x) ↔
      ∀ᵐ x ∂(volume : Measure ℝ³), P x := by rw [volume_restrict_top_eq]

private lemma ae_eq_top_iff {F : Type*} {f g : ℝ³ → F} :
    (f =ᵐ[(volume : Measure ℝ³).restrict ((⊤ : Opens ℝ³) : Set ℝ³)] g) ↔ (f =ᵐ[volume] g) :=
  ae_top_iff

private lemma integral_top_eq {f : ℝ³ → ℝ} :
    (∫ x in ((⊤ : Opens ℝ³) : Set ℝ³), f x) = ∫ x, f x := by rw [volume_restrict_top_eq]

private lemma memLp_top_iff {F : Type*} [NormedAddCommGroup F] {f : ℝ³ → F} {p : ℝ≥0∞} :
    MemLp f p ((volume : Measure ℝ³).restrict ((⊤ : Opens ℝ³) : Set ℝ³)) ↔ MemLp f p volume := by
  rw [volume_restrict_top_eq]

private lemma w1p_norm_sq_eq (u : H¹ℝ³) : ‖u‖ ^ 2 = ‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2 := by
  rw [← Submodule.norm_coe u, Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← W1p.value_coe, ← W1p.gradient_coe]

private lemma rpow_sub_two_mul_sq {x p : ℝ} (hx : 0 ≤ x) (hp : 2 < p) :
    x ^ (p - 2) * x ^ 2 = x ^ p := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · rw [← Real.rpow_two, ← Real.rpow_add hpos]; congr 1; ring

private lemma integrable_rpow_vol_of_memLp {f : ℝ³ → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) : Integrable (fun x ↦ |f x| ^ p) volume := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using (integrable_norm_rpow_iff
    hf.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top).mpr hf

private lemma integral_rpow_eq_eLpNorm_rpow {s : Set ℝ³} {f : ℝ³ → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict s)) :
    ∫ x in s, |f x| ^ p = (eLpNorm f (ENNReal.ofReal p) (volume.restrict s)).toReal ^ p := by
  have hI : 0 ≤ ∫ x in s, |f x| ^ p := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), Real.rpow_inv_rpow hI hp.ne']

private lemma value_sub_ae_vol (u v : H¹ℝ³) :
    ∀ᵐ x ∂(volume : Measure ℝ³), W1p.value (u - v) x = W1p.value u x - W1p.value v x :=
  ae_top_iff.mp (W1p.value_sub_ae (mu := volume) (Omega := ⊤) (p := 2) u v)

private lemma gradient_sub_ae_vol (u v : H¹ℝ³) :
    ∀ᵐ x ∂(volume : Measure ℝ³), W1p.gradient (u - v) x = W1p.gradient u x - W1p.gradient v x := by
  have h : W1p.gradient (u - v) = W1p.gradient u - W1p.gradient v := map_sub W1p.gradient u v
  exact ae_top_iff.mp (h ▸ Lp.coeFn_sub (W1p.gradient u) (W1p.gradient v))

private lemma hasCompactSupport_of_eq_zero_outside {E : Type*} [SeminormedAddCommGroup E]
    [ProperSpace E] {f : E → ℝ} (c : E) (R : ℝ) (hz : ∀ x, R < dist x c → f x = 0) :
    HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c R) fun x hx ↦
    by_contra fun hnot ↦ hx (hz x (not_le.mp hnot))

/-- A function `u ∈ W^{1,2}(ℝ³)` is radial if precomposition with every linear isometry
equivalence `Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³` leaves `u` invariant. -/
def IsRadialW1p (u : H¹ℝ³) : Prop := ∀ Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³,
  W1p.compAffineIsometryEquivL (U := ⊤) (V := ⊤) Q.toAffineIsometryEquiv (by simp) u = u

/-- Unfolding identity for `TauCeti.IsRadialW1p`. -/
theorem isRadialW1p_def (u : H¹ℝ³) : IsRadialW1p u ↔ ∀ Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³,
    W1p.compAffineIsometryEquivL (U := ⊤) (V := ⊤) Q.toAffineIsometryEquiv (by simp) u = u :=
  Iff.rfl

/-- Characterization of `TauCeti.IsRadialW1p` by a.e. orthogonal invariance of `u.value`. -/
theorem isRadialW1p_iff_value_ae (u : H¹ℝ³) :
    IsRadialW1p u ↔ ∀ Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³, (fun x ↦ W1p.value u (Q x)) =ᵐ[volume] W1p.value u := by
  refine ⟨fun hu Q ↦ ?_, fun h Q ↦ W1p.ext_value (Lp.ext (ae_eq_top_iff.mpr ?_))⟩
  · have hval := ae_eq_top_iff.mp (W1p.value_compAffineIsometryEquivL_ae (U := ⊤) (V := ⊤) (p := 2)
      Q.toAffineIsometryEquiv (by simp) u)
    rw [hu Q] at hval; exact hval.symm
  · exact (ae_eq_top_iff.mp (W1p.value_compAffineIsometryEquivL_ae (U := ⊤) (V := ⊤) (p := 2)
      Q.toAffineIsometryEquiv (by simp) u)).trans (h Q)

/-- Zero is radial in `H¹(ℝ³)`. -/
@[simp] theorem isRadialW1p_zero : IsRadialW1p (0 : H¹ℝ³) := fun Q ↦
  map_zero (W1p.compAffineIsometryEquivL (U := ⊤) (V := ⊤) (p := 2)
    Q.toAffineIsometryEquiv (by simp))

/-- Radiality in `H¹(ℝ³)` is preserved under addition. -/
theorem IsRadialW1p.add {u v : H¹ℝ³} (hu : IsRadialW1p u) (hv : IsRadialW1p v) :
    IsRadialW1p (u + v) := fun Q ↦ by rw [map_add, hu Q, hv Q]

/-- Radiality in `H¹(ℝ³)` is preserved under negation. -/
theorem IsRadialW1p.neg {u : H¹ℝ³} (hu : IsRadialW1p u) : IsRadialW1p (-u) :=
  fun Q ↦ by rw [map_neg, hu Q]

/-- Radiality in `H¹(ℝ³)` is preserved under subtraction. -/
theorem IsRadialW1p.sub {u v : H¹ℝ³} (hu : IsRadialW1p u) (hv : IsRadialW1p v) :
    IsRadialW1p (u - v) := fun Q ↦ by rw [map_sub, hu Q, hv Q]

/-- Radiality in `H¹(ℝ³)` is preserved under scalar multiplication. -/
theorem IsRadialW1p.smul {u : H¹ℝ³} (c : ℝ) (hu : IsRadialW1p u) :
    IsRadialW1p (c • u) := fun Q ↦ by rw [map_smul, hu Q]

/-- The set of radial functions in `H¹(ℝ³)` is norm-closed. -/
theorem isClosed_setOf_isRadialW1p : IsClosed {u : H¹ℝ³ | IsRadialW1p u} := by
  have heq : {u : H¹ℝ³ | IsRadialW1p u} = ⋂ Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³, {u | W1p.compAffineIsometryEquivL
      (U := ⊤) (V := ⊤) (p := 2) Q.toAffineIsometryEquiv (by simp) u = u} := by
    ext u; simp [IsRadialW1p]
  rw [heq]; exact isClosed_iInter fun Q ↦ isClosed_eq (W1p.compAffineIsometryEquivL (U := ⊤)
    (V := ⊤) (p := 2) Q.toAffineIsometryEquiv (by simp)).continuous continuous_id

/-- Radiality in `H¹(ℝ³)` is weakly sequentially closed. -/
theorem isRadialW1p_of_tendsto_toWeakSpace {u : ℕ → H¹ℝ³} {u₀ : H¹ℝ³}
    (hrad : ∀ n, IsRadialW1p (u n))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ H¹ℝ³ (u n)) atTop (𝓝 (toWeakSpace ℝ H¹ℝ³ u₀))) :
    IsRadialW1p u₀ := fun Q ↦ by
  let A := W1p.compAffineIsometryEquivL (U := ⊤) (V := ⊤) (p := 2)
    Q.toAffineIsometryEquiv (by simp)
  refine sub_eq_zero.mp (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun f ↦ ?_)
  have hsub := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (f.comp A)).sub
    ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) f)
  simp only [show ∀ n, (f.comp A) (u n) - f (u n) = 0 from fun n ↦ by simp [A, hrad n Q]] at hsub
  rw [map_sub]; exact tendsto_nhds_unique hsub tendsto_const_nhds

/-- The canonical element of `W^{1,2}(ℝ³)` represented by a compactly supported `C¹` function. -/
def w1pOfC1Compact {φ : ℝ³ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) : H¹ℝ³ :=
  (W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := volume) (p := 2) hφ hsupp).choose

/-- The value component of `w1pOfC1Compact hφ hsupp` agrees almost everywhere with `φ`. -/
theorem w1pOfC1Compact_value_ae {φ : ℝ³ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    W1p.value (w1pOfC1Compact hφ hsupp) =ᵐ[volume] φ :=
  (W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := volume) (p := 2)
    hφ hsupp).choose_spec.1

/-- The weak gradient of `w1pOfC1Compact hφ hsupp` agrees almost everywhere with `∇ φ`. -/
theorem w1pOfC1Compact_gradient_ae {φ : ℝ³ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) : W1p.gradient (w1pOfC1Compact hφ hsupp) =ᵐ[volume] ∇ φ :=
  (W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := volume) (p := 2)
    hφ hsupp).choose_spec.2.1

/-- The squared `H¹(ℝ³)` norm of `w1pOfC1Compact hφ hsupp` equals `∫ φ² + ∫ ‖∇ φ‖²`. -/
theorem norm_sq_w1pOfC1Compact {φ : ℝ³ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    ‖w1pOfC1Compact hφ hsupp‖ ^ 2 = (∫ x, φ x ^ 2) + (∫ x, ‖∇ φ x‖ ^ 2) := by
  rw [w1p_norm_sq_eq, ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
    integral_top_eq, integral_top_eq]
  exact congrArg₂ (· + ·) (integral_congr_ae ((w1pOfC1Compact_value_ae hφ hsupp).mono fun _ hx ↦ by
      dsimp only; rw [hx, Real.norm_eq_abs, sq_abs]))
    (integral_congr_ae ((w1pOfC1Compact_gradient_ae hφ hsupp).mono fun _ hx ↦ by
      dsimp only; rw [hx]))

/-- A radially invariant `C¹_c` function defines a radial element of `H¹(ℝ³)`. -/
theorem isRadialW1p_w1pOfC1Compact {φ : ℝ³ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) (hrad : ∀ Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³, ∀ x, φ (Q x) = φ x) :
    IsRadialW1p (w1pOfC1Compact hφ hsupp) :=
  (isRadialW1p_iff_value_ae _).mpr fun Q ↦ by
    filter_upwards [Q.measurePreserving.quasiMeasurePreserving.ae
      (w1pOfC1Compact_value_ae hφ hsupp), w1pOfC1Compact_value_ae hφ hsupp] with x hx1 hx2
    rw [hx1, hrad Q x, hx2]

private abbrev O3 := Matrix.unitaryGroup (Fin 3) ℝ

private abbrev o3Equiv : O3 ≃* (ℝ³ ≃ₗᵢ[ℝ] ℝ³) := Matrix.UnitaryGroup.toLinearIsometryEquiv

private local instance instMeasurableSpaceO3 : MeasurableSpace O3 := borel O3

private local instance instBorelSpaceO3 : BorelSpace O3 := ⟨rfl⟩

private def haarO3 : Measure O3 := Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩

private local instance : IsProbabilityMeasure haarO3 := ⟨Measure.haarMeasure_self⟩

private local instance : haarO3.IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure _

private def radialAvg (ψ : ℝ³ → ℝ) (x : ℝ³) : ℝ := ∫ U : O3, ψ (o3Equiv U⁻¹ x) ∂haarO3

private lemma radialAvg_invariant (ψ : ℝ³ → ℝ) (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (x : ℝ³) :
    radialAvg ψ (Q x) = radialAvg ψ x := by
  obtain ⟨V, rfl⟩ := o3Equiv.surjective Q
  have hrew : ∀ U : O3, ψ (o3Equiv U⁻¹ (o3Equiv V x)) = ψ (o3Equiv (V⁻¹ * U)⁻¹ x) := fun U ↦ by
    rw [← Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, mul_inv_rev, inv_inv]
  unfold radialAvg; simp_rw [hrew]
  exact MeasureTheory.integral_mul_left_eq_self (fun U : O3 ↦ ψ (o3Equiv U⁻¹ x)) V⁻¹

private lemma hasCompactSupport_radialAvg {ψ : ℝ³ → ℝ} (hsupp : HasCompactSupport ψ) :
    HasCompactSupport (radialAvg ψ) := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ³)
  refine hasCompactSupport_of_eq_zero_outside 0 R fun x hx ↦ ?_
  rw [dist_zero_right] at hx; unfold radialAvg
  simp_rw [show ∀ U : O3, ψ (o3Equiv U⁻¹ x) = 0 from fun U ↦ image_eq_zero_of_notMem_tsupport
    fun hm ↦ hx.not_ge (by simpa [mem_closedBall_zero_iff] using hR hm)]; simp

private lemma continuous_o3_clm_pos : Continuous (fun U : O3 ↦ (o3Equiv U : ℝ³ →L[ℝ] ℝ³)) :=
  Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv

private lemma continuous_o3_clm : Continuous (fun U : O3 ↦ (o3Equiv U⁻¹ : ℝ³ →L[ℝ] ℝ³)) :=
  continuous_o3_clm_pos.comp continuous_inv

private lemma continuous_o3_act_pos : Continuous (fun p : O3 × ℝ³ ↦ o3Equiv p.1 p.2) :=
  (continuous_o3_clm_pos.comp continuous_fst).clm_apply continuous_snd

private lemma continuous_o3_act : Continuous (fun p : O3 × ℝ³ ↦ o3Equiv p.1⁻¹ p.2) :=
  (continuous_o3_clm.comp continuous_fst).clm_apply continuous_snd

private lemma hasFDerivAt_and_contDiff_integral_isometry {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (act : α → ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hact : Continuous (fun p : α × ℝ³ ↦ act p.1 p.2))
    (hclm : Continuous (fun a : α ↦ (act a : ℝ³ →L[ℝ] ℝ³)))
    {ψ : ℝ³ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) :
    (∀ x, HasFDerivAt (fun y ↦ ∫ a : α, ψ (act a y) ∂μ)
      (∫ a : α, (fderiv ℝ ψ (act a x)).comp (act a : ℝ³ →L[ℝ] ℝ³) ∂μ) x) ∧
      ContDiff ℝ 1 (fun y ↦ ∫ a : α, ψ (act a y) ∂μ) := by
  obtain ⟨B, hB⟩ := (hψ.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
    (hsupp.fderiv ℝ).norm
  have hFc : ∀ y, Continuous (fun a : α ↦ ψ (act a y)) :=
    fun y ↦ hψ.continuous.comp (hact.comp (continuous_id.prodMk continuous_const))
  have hF'c : ∀ y, Continuous (fun a : α ↦
      (fderiv ℝ ψ (act a y)).comp (act a : ℝ³ →L[ℝ] ℝ³)) := fun y ↦
    (ContinuousLinearMap.compL ℝ ℝ³ ℝ³ ℝ).continuous₂.comp (((hψ.continuous_fderiv
      one_ne_zero).comp (hact.comp (continuous_id.prodMk continuous_const))).prodMk hclm)
  have hdom : ∀ a y, ‖(fderiv ℝ ψ (act a y)).comp (act a : ℝ³ →L[ℝ] ℝ³)‖ ≤ max B 0 := fun a y ↦
    ((fderiv ℝ ψ (act a y)).opNorm_comp_le _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (act a).toLinearIsometry.norm_toContinuousLinearMap_le).trans
      ((hB ⟨act a y, rfl⟩).trans (le_max_left _ _)))
  have hfd : ∀ x, HasFDerivAt (fun y ↦ ∫ a : α, ψ (act a y) ∂μ)
      (∫ a : α, (fderiv ℝ ψ (act a x)).comp (act a : ℝ³ →L[ℝ] ℝ³) ∂μ) x := fun x ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F := fun y a ↦ ψ (act a y))
      (F' := fun y a ↦ (fderiv ℝ ψ (act a y)).comp (act a : ℝ³ →L[ℝ] ℝ³))
      (bound := fun _ ↦ max B 0) (s := univ) univ_mem
      (Eventually.of_forall fun y ↦ (hFc y).aestronglyMeasurable)
      ((hFc x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hF'c x).aestronglyMeasurable) (Eventually.of_forall fun a y _ ↦ hdom a y)
      (integrable_const _) (Eventually.of_forall fun a y _ ↦
        ((hψ.differentiable one_ne_zero _).hasFDerivAt).comp y (act a : ℝ³ →L[ℝ] ℝ³).hasFDerivAt)
  refine ⟨hfd, contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hfd x).differentiableAt, ?_⟩⟩
  rw [funext fun x ↦ (hfd x).fderiv]
  exact continuous_of_dominated (bound := fun _ : α ↦ max B 0)
    (fun x ↦ (hF'c x).aestronglyMeasurable) (fun x ↦ Eventually.of_forall fun a ↦ hdom a x)
    (integrable_const _) (Eventually.of_forall fun a ↦
      (ContinuousLinearMap.compL ℝ ℝ³ ℝ³ ℝ).continuous₂.comp
        (((hψ.continuous_fderiv one_ne_zero).comp (act a).continuous).prodMk continuous_const))

private lemma contDiff_radialAvg {ψ : ℝ³ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hsupp : HasCompactSupport ψ) : ContDiff ℝ 1 (radialAvg ψ) :=
  (hasFDerivAt_and_contDiff_integral_isometry (μ := haarO3) (fun U : O3 ↦ o3Equiv U⁻¹)
    continuous_o3_act continuous_o3_clm hψ hsupp).2

private lemma gradient_radialAvg {ψ : ℝ³ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hsupp : HasCompactSupport ψ) (x : ℝ³) :
    ∇ (radialAvg ψ) x = ∫ U : O3, o3Equiv U (∇ ψ (o3Equiv U⁻¹ x)) ∂haarO3 := by
  have hfd : HasFDerivAt (radialAvg ψ)
      (∫ U : O3, (fderiv ℝ ψ (o3Equiv U⁻¹ x)).comp (o3Equiv U⁻¹ : ℝ³ →L[ℝ] ℝ³) ∂haarO3) x :=
    (hasFDerivAt_and_contDiff_integral_isometry (μ := haarO3) (fun U : O3 ↦ o3Equiv U⁻¹)
      continuous_o3_act continuous_o3_clm hψ hsupp).1 x
  have hcont : Continuous (fun U : O3 ↦
      (fderiv ℝ ψ (o3Equiv U⁻¹ x)).comp (o3Equiv U⁻¹ : ℝ³ →L[ℝ] ℝ³)) :=
    (ContinuousLinearMap.compL ℝ ℝ³ ℝ³ ℝ).continuous₂.comp (((hψ.continuous_fderiv
      one_ne_zero).comp (continuous_o3_act.comp (continuous_id.prodMk continuous_const))).prodMk
      continuous_o3_clm)
  have hint : Integrable _ haarO3 :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [gradient, hfd.fderiv]; change (InnerProductSpace.toDual ℝ ℝ³).symm.toContinuousLinearMap _ = _
  rw [← (InnerProductSpace.toDual ℝ ℝ³).symm.toContinuousLinearMap.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ext_inner_right ℝ fun v ↦ ?_)
  change ⟪(InnerProductSpace.toDual ℝ ℝ³).symm _, v⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ ψ (o3Equiv U⁻¹ x)) (o3Equiv U⁻¹ v) = _
  rw [← inner_gradient_left, Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply U v]
  exact ((o3Equiv U).inner_map_eq_flip _ _).symm

private lemma lintegral_norm_sq_avg_sub_le {α F : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [CompleteSpace F]
    (act : α → ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hact : Continuous (fun p : α × ℝ³ ↦ act p.1 p.2))
    (coeff : α → F ≃ₗᵢ[ℝ] F) (hcoeff : Continuous (fun p : α × F ↦ coeff p.1 p.2))
    {φ_avg ψ_f u_f : ℝ³ → F} (hψ : Continuous ψ_f) (hu : Measurable u_f)
    (hu_inv : ∀ a : α, (fun x ↦ coeff a (u_f (act a x))) =ᵐ[volume] u_f)
    (havg : ∀ x, φ_avg x = ∫ a : α, coeff a (ψ_f (act a x)) ∂μ) :
    ∫⁻ x : ℝ³, ENNReal.ofReal (‖φ_avg x - u_f x‖ ^ 2) ∂volume ≤
      ∫⁻ y : ℝ³, ENNReal.ofReal (‖ψ_f y - u_f y‖ ^ 2) ∂volume := by
  have hmeas_eq : MeasurableSet {p : α × ℝ³ | coeff p.1 (u_f (act p.1 p.2)) = u_f p.2} :=
    measurableSet_eq_fun (hcoeff.measurable.comp (measurable_fst.prodMk (hu.comp hact.measurable)))
      (hu.comp measurable_snd)
  have hswap : ∀ᵐ x ∂(volume : Measure ℝ³), ∀ᵐ a ∂μ, coeff a (u_f (act a x)) = u_f x :=
    (Measure.ae_ae_comm hmeas_eq).mp (Eventually.of_forall hu_inv)
  have hpt : ∀ᵐ x ∂(volume : Measure ℝ³), ENNReal.ofReal (‖φ_avg x - u_f x‖ ^ 2) ≤
      ∫⁻ a : α, ENNReal.ofReal (‖ψ_f (act a x) - u_f (act a x)‖ ^ 2) ∂μ := by
    filter_upwards [hswap] with x hx
    have hcont : Continuous (fun a : α ↦ coeff a (ψ_f (act a x))) := hcoeff.comp
      (continuous_id.prodMk (hψ.comp (hact.comp (continuous_id.prodMk continuous_const))))
    have hint : Integrable _ μ :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsub : φ_avg x - u_f x = ∫ a : α, (coeff a (ψ_f (act a x)) - u_f x) ∂μ := by
      rw [havg x, integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
    let hn : α → ℝ := fun a ↦ ‖coeff a (ψ_f (act a x)) - u_f x‖
    have hnc : Continuous hn := (hcont.sub continuous_const).norm
    have hi1 : Integrable hn μ :=
      hnc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun a : α ↦ hn a ^ 2) μ :=
      (hnc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    set c : ℝ := ∫ a : α, hn a ∂μ
    have hsub_i : Integrable (fun a ↦ hn a ^ 2 - 2 * c * hn a) μ := hi2.sub (hi1.const_mul (2 * c))
    have hnn : 0 ≤ ∫ a : α, (hn a - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [show (fun a : α ↦ (hn a - c) ^ 2) = fun a ↦ (hn a ^ 2 - 2 * c * hn a) + c ^ 2 by
      ext a; ring, integral_add hsub_i (integrable_const _), integral_sub hi2 (hi1.const_mul _),
      integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul] at hnn
    have hsq : ‖φ_avg x - u_f x‖ ^ 2 ≤ ∫ a : α, hn a ^ 2 ∂μ :=
      (pow_le_pow_left₀ (norm_nonneg _) (hsub ▸ norm_integral_le_integral_norm _) 2).trans
        (by dsimp only [c] at hnn ⊢; nlinarith)
    refine (ENNReal.ofReal_le_ofReal hsq).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr_ae (hx.mono fun a ha ↦ by
      dsimp only [hn]; rw [← ha, ← map_sub, (coeff a).norm_map])
  have hact' : Measurable (fun p : ℝ³ × α ↦ act p.2 p.1) := hact.measurable.comp measurable_swap
  calc ∫⁻ x, ENNReal.ofReal (‖φ_avg x - u_f x‖ ^ 2) ∂volume
      ≤ ∫⁻ x, ∫⁻ a : α, ENNReal.ofReal (‖ψ_f (act a x) - u_f (act a x)‖ ^ 2) ∂μ ∂volume :=
        lintegral_mono_ae hpt
    _ = ∫⁻ a : α, ∫⁻ x, ENNReal.ofReal (‖ψ_f (act a x) - u_f (act a x)‖ ^ 2) ∂volume ∂μ :=
        lintegral_lintegral_swap (((hψ.measurable.comp hact').sub (hu.comp hact')).norm.pow_const
          2).ennreal_ofReal.aemeasurable
    _ = ∫⁻ a : α, ∫⁻ y, ENNReal.ofReal (‖ψ_f y - u_f y‖ ^ 2) ∂volume ∂μ :=
        lintegral_congr fun a ↦ (act a).measurePreserving.lintegral_comp_emb
          (act a).toHomeomorph.measurableEmbedding (fun y ↦ ENNReal.ofReal (‖ψ_f y - u_f y‖ ^ 2))
    _ = ∫⁻ y, ENNReal.ofReal (‖ψ_f y - u_f y‖ ^ 2) ∂volume := by simp

private lemma norm_sq_lp_le_of_avg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F]
    (v₁ v₂ uL : Lp F 2 ((volume : Measure ℝ³).restrict ((⊤ : Opens ℝ³) : Set ℝ³)))
    (coeff : O3 → F ≃ₗᵢ[ℝ] F) (hcoeff : Continuous (fun p : O3 × F ↦ coeff p.1 p.2))
    (φ_avg ψ_f : ℝ³ → F) (hψ : Continuous ψ_f)
    (h1 : (v₁ : ℝ³ → F) =ᵐ[volume] fun x ↦ φ_avg x - uL x)
    (h2 : (v₂ : ℝ³ → F) =ᵐ[volume] fun x ↦ ψ_f x - uL x)
    (hu_inv : ∀ U : O3, (fun x ↦ coeff U (uL (o3Equiv U⁻¹ x))) =ᵐ[volume] uL)
    (havg : ∀ x, φ_avg x = ∫ U : O3, coeff U (ψ_f (o3Equiv U⁻¹ x)) ∂haarO3) :
    ‖v₁‖ ^ 2 ≤ ‖v₂‖ ^ 2 := by
  have hm_u : AEStronglyMeasurable (uL : ℝ³ → F) volume :=
    (memLp_top_iff.mp (Lp.memLp uL)).aestronglyMeasurable
  let u_mk : ℝ³ → F := hm_u.mk (uL : ℝ³ → F)
  have hnorm_eq : ∀ (v : Lp F 2 ((volume : Measure ℝ³).restrict ((⊤ : Opens ℝ³) : Set ℝ³)))
      (g : ℝ³ → F) (_ : (v : ℝ³ → F) =ᵐ[volume] g),
      ENNReal.ofReal (‖v‖ ^ 2) = ∫⁻ x : ℝ³, ENNReal.ofReal (‖g x‖ ^ 2) ∂volume := fun v g hg ↦ by
    have hm : MemLp (v : ℝ³ → F) 2 volume := memLp_top_iff.mp (Lp.memLp v)
    have hi : Integrable (fun x : ℝ³ ↦ ‖v x‖ ^ 2) volume := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (integrable_norm_rpow_iff hm.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top).mpr hm
    rw [← Lp.integral_norm_sq_eq_norm_sq v, integral_top_eq,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr_ae (hg.mono fun _ hx ↦ congrArg (fun z ↦ ENNReal.ofReal (‖z‖ ^ 2)) hx)
  rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
    hnorm_eq v₁ _ (by filter_upwards [h1, hm_u.ae_eq_mk] with _ hx hmx; rw [hx, hmx]),
    hnorm_eq v₂ _ (by filter_upwards [h2, hm_u.ae_eq_mk] with _ hx hmx; rw [hx, hmx])]
  exact lintegral_norm_sq_avg_sub_le (μ := haarO3) (u_f := u_mk)
    (fun U : O3 ↦ o3Equiv U⁻¹) continuous_o3_act coeff hcoeff hψ
    hm_u.stronglyMeasurable_mk.measurable (fun U ↦ by
      filter_upwards [hu_inv U, (o3Equiv U⁻¹).measurePreserving.quasiMeasurePreserving.ae
        hm_u.ae_eq_mk, hm_u.ae_eq_mk] with x h1x h2x h3x
      dsimp only [u_mk]; rw [← h2x]; exact h1x.trans h3x) havg

private lemma norm_radialAvg_sub_le {u : H¹ℝ³} (hu : IsRadialW1p u) (ψ : 𝓓((⊤ : Opens ℝ³), ℝ)) :
    let hφ := contDiff_radialAvg (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport
    let hsupp := hasCompactSupport_radialAvg ψ.hasCompactSupport
    ‖w1pOfC1Compact hφ hsupp - u‖ ≤ ‖W1p.ofTestFunctionₗ volume ⊤ 2 ψ - u‖ := by
  intro hφ hsupp; set vφ := w1pOfC1Compact hφ hsupp
  set vψ := W1p.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) ψ
  have hv_le : ‖W1p.value (vφ - u)‖ ^ 2 ≤ ‖W1p.value (vψ - u)‖ ^ 2 :=
    norm_sq_lp_le_of_avg _ _ (W1p.value u) (fun _ ↦ LinearIsometryEquiv.refl ℝ ℝ) continuous_snd
      (radialAvg (ψ : ℝ³ → ℝ)) (ψ : ℝ³ → ℝ) ψ.contDiff.continuous
      (by filter_upwards [value_sub_ae_vol vφ u, w1pOfC1Compact_value_ae hφ hsupp]
            with _ h1 h2; rw [h1, h2])
      (by filter_upwards [value_sub_ae_vol vψ u, W1p.value_ofTestFunctionₗ_top_ae
            (mu := volume) (p := 2) ψ] with _ h1 h2; rw [h1, h2])
      (fun U ↦ (isRadialW1p_iff_value_ae u).mp hu (o3Equiv U⁻¹)) (fun _ ↦ rfl)
  have hg_le : ‖W1p.gradient (vφ - u)‖ ^ 2 ≤ ‖W1p.gradient (vψ - u)‖ ^ 2 :=
    norm_sq_lp_le_of_avg _ _ (W1p.gradient u) o3Equiv continuous_o3_act_pos
      (∇ (radialAvg (ψ : ℝ³ → ℝ))) (∇ (ψ : ℝ³ → ℝ))
      ((InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp
        (ψ.contDiff.continuous_fderiv (by simp)))
      (by filter_upwards [gradient_sub_ae_vol vφ u, w1pOfC1Compact_gradient_ae hφ hsupp]
            with _ h1 h2; rw [h1, h2])
      (by filter_upwards [gradient_sub_ae_vol vψ u, W1p.gradient_ofTestFunctionₗ_top_ae
            (mu := volume) (p := 2) ψ] with _ h1 h2; rw [h1, h2])
      (fun U ↦ by
        have hrg := ae_eq_top_iff.mp (W1p.gradient_compAffineIsometryEquivL_ae (U := ⊤) (V := ⊤)
          (p := 2) (o3Equiv U⁻¹).toAffineIsometryEquiv (by simp) u)
        rw [hu (o3Equiv U⁻¹)] at hrg
        have hsymm : (o3Equiv U⁻¹).toAffineIsometryEquiv.linearIsometryEquiv.symm = o3Equiv U :=
          LinearIsometryEquiv.ext fun y ↦ (o3Equiv U⁻¹).injective (by
            change o3Equiv U⁻¹ ((o3Equiv U⁻¹).symm y) = o3Equiv U⁻¹ (o3Equiv U y)
            rw [LinearIsometryEquiv.apply_symm_apply,
              ← Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, inv_mul_cancel, map_one]; rfl)
        exact hrg.symm.mono fun _ hx ↦ by rw [hsymm] at hx; exact hx)
      (fun x ↦ gradient_radialAvg (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport x)
  have hsq : ‖vφ - u‖ ^ 2 ≤ ‖vψ - u‖ ^ 2 := by rw [w1p_norm_sq_eq, w1p_norm_sq_eq]; linarith
  nlinarith [norm_nonneg (vφ - u), norm_nonneg (vψ - u)]

/-- **Density of radial `C¹_c` functions in `H¹_r(ℝ³)`.** Every radial `u ∈ H¹(ℝ³)` can be
approximated in `H¹(ℝ³)` norm by a radially invariant compactly supported `C¹` function. -/
theorem exists_radial_c1_compactSupport_approx {u : H¹ℝ³} (hu : IsRadialW1p u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : ℝ³ → ℝ) (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ),
      (∀ Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³, ∀ x, φ (Q x) = φ x) ∧ ‖w1pOfC1Compact hφ hsupp - u‖ < ε := by
  obtain ⟨ψ, hψ_dist⟩ := Metric.denseRange_iff.mp
    (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (E := ℝ³) (p := 2) ENNReal.ofNat_ne_top)
    u ε hε
  rw [dist_eq_norm, norm_sub_rev] at hψ_dist
  exact ⟨radialAvg (ψ : ℝ³ → ℝ), contDiff_radialAvg (ψ.contDiff.of_le (by simp))
    ψ.hasCompactSupport, hasCompactSupport_radialAvg ψ.hasCompactSupport,
    radialAvg_invariant (ψ : ℝ³ → ℝ), (norm_radialAvg_sub_le hu ψ).trans_lt hψ_dist⟩

/-- The explicit Strauss radial decay constant `(2 √π)⁻¹` in dimension three. -/
def straussConst : ℝ := (2 * Real.sqrt Real.pi)⁻¹

/-- Unfolding identity for `TauCeti.straussConst`. -/
theorem straussConst_def : straussConst = (2 * Real.sqrt Real.pi)⁻¹ := rfl

/-- `TauCeti.straussConst` is strictly positive. -/
theorem straussConst_pos : 0 < straussConst := by
  rw [straussConst_def]; have := Real.pi_pos; positivity

/-- **Pointwise Strauss radial decay for `C¹_c` functions in `ℝ³`.** -/
theorem strauss_radial_c1_le {φ : ℝ³ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hrad : ∀ Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³, ∀ x, φ (Q x) = φ x) (x : ℝ³) :
    ‖x‖ * |φ x| ≤ straussConst * ‖w1pOfC1Compact hφ hsupp‖ := by
  let e₀ : ℝ³ := EuclideanSpace.single 0 (1 : ℝ); have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let g : ℝ → ℝ := fun t ↦ φ (t • e₀)
  have hrad_pt : ∀ y : ℝ³, φ y = g ‖y‖ := fun y ↦ by
    have hnorm : ‖‖y‖ • e₀‖ = ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), he₀, mul_one]
    exact ((hrad (Submodule.reflection (ℝ ∙ (‖y‖ • e₀ - y))ᗮ) (‖y‖ • e₀)).symm.trans
      (by rw [Submodule.reflection_sub hnorm])).symm
  have hrad_grad : ∀ (t : ℝ) (ω : sphere (0 : ℝ³) 1), ‖∇ φ (t • ω.val)‖ = ‖∇ φ (t • e₀)‖ :=
    fun t ω ↦ by
      let Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := Submodule.reflection (ℝ ∙ (e₀ - ω.val))ᗮ
      have hQt : Q (t • e₀) = t • ω.val := by
        rw [map_smul, Submodule.reflection_sub
            (by rw [he₀, mem_sphere_zero_iff_norm.mp ω.property])]
      have h1 := ((hφ.differentiable one_ne_zero (Q (t • e₀))).hasFDerivAt).comp (t • e₀)
        Q.toContinuousLinearMap.hasFDerivAt
      rw [show φ ∘ Q = φ from funext (hrad Q)] at h1
      rw [← hQt, norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv, h1.fderiv]
      exact (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ Q).symm
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ³)
  set r : ℝ := ‖x‖; set R : ℝ := max (r + 1) (R₀ + 1)
  have hrR : r ≤ R := le_trans (by linarith) (le_max_left _ _)
  have hgR : g R = 0 := by
    change φ (R • e₀) = 0; refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have h1 := hR₀ hmem
    rw [mem_closedBall_zero_iff, norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)] at h1
    linarith [le_max_right (r + 1) (R₀ + 1)]
  have hH_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ s ^ 2 * g s ^ 2)
      (2 * t * g t ^ 2 + 2 * t ^ 2 * g t * fderiv ℝ φ (t • e₀) e₀) t := fun t ↦ by
    have hgd : HasDerivAt g (fderiv ℝ φ (t • e₀) e₀) t :=
      ((hφ.differentiable one_ne_zero (t • e₀)).hasFDerivAt).comp_hasDerivAt t
        (by simpa using (hasDerivAt_id t).smul_const e₀)
    convert (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t).mul
      (by convert hgd.pow 2 using 1; ring :
        HasDerivAt (fun s ↦ g s ^ 2) (2 * g t * fderiv ℝ φ (t • e₀) e₀) t) using 1; ring
  have hg_cont : Continuous g := hφ.continuous.comp (continuous_id.smul continuous_const)
  have hH'_cont : Continuous (fun t : ℝ ↦
      2 * t * g t ^ 2 + 2 * t ^ 2 * g t * fderiv ℝ φ (t • e₀) e₀) := by
    have : Continuous (fun t : ℝ ↦ fderiv ℝ φ (t • e₀) e₀) := ((hφ.continuous_fderiv
      one_ne_zero).comp (continuous_id.smul continuous_const)).clm_apply continuous_const
    fun_prop
  have hreq : r ^ 2 * g r ^ 2 =
      ∫ t in Ioc r R, -(2 * t * g t ^ 2 + 2 * t ^ 2 * g t * fderiv ℝ φ (t • e₀) e₀) := by
    have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hH_deriv t)
      (hH'_cont.intervalIntegrable r R)).symm
    rw [hgR, zero_pow two_ne_zero, mul_zero, zero_sub, intervalIntegral.integral_of_le hrR] at hftc
    rw [integral_neg, neg_eq_iff_eq_neg.mpr hftc.symm]
  have hgrad_cont : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  have hi_val : Integrable (fun y : ℝ³ ↦ φ y ^ 2) volume :=
    (hφ.continuous.pow 2).integrable_of_hasCompactSupport (hsupp.comp_left (zero_pow two_ne_zero))
  have hi_grad : Integrable (fun y : ℝ³ ↦ ‖∇ φ y‖ ^ 2) volume :=
    (hgrad_cont.norm.pow 2).integrable_of_hasCompactSupport (hsupp.mono' fun y hy ↦
      by_contra fun h ↦ hy (by simp [gradient, fderiv_of_notMem_tsupport ℝ h]))
  have hi_rad : Integrable (fun t : ℝ ↦ t ^ 2 * (g t ^ 2 + ‖∇ φ (t • e₀)‖ ^ 2)) volume := by
    have : Continuous (fun t : ℝ ↦ ‖∇ φ (t • e₀)‖ ^ 2) :=
      (hgrad_cont.comp (continuous_id.smul continuous_const)).norm.pow 2
    refine (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (hasCompactSupport_of_eq_zero_outside 0 R₀ fun t ht ↦ ?_)
    have hnot' : t • e₀ ∉ tsupport φ := fun hm ↦
      ht.not_ge (by simpa [dist_zero_right, mem_closedBall_zero_iff, norm_smul, he₀] using hR₀ hm)
    simp [g, image_eq_zero_of_notMem_tsupport hnot', gradient, fderiv_of_notMem_tsupport ℝ hnot']
  have hr_sq_le : r ^ 2 * g r ^ 2 ≤
      ∫ t in Ioi (0 : ℝ), t ^ 2 * (g t ^ 2 + ‖∇ φ (t • e₀)‖ ^ 2) := by
    refine (?_ : r ^ 2 * g r ^ 2 ≤ ∫ t in Ioc r R, _).trans (setIntegral_mono_set
      hi_rad.integrableOn (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun t ht ↦ lt_of_le_of_lt (norm_nonneg x) ht.1))
    rw [hreq]; refine setIntegral_mono_on hH'_cont.neg.integrableOn_Ioc hi_rad.integrableOn
      measurableSet_Ioc fun t ht ↦ ?_
    have hd_le : |fderiv ℝ φ (t • e₀) e₀| ≤ ‖∇ φ (t • e₀)‖ := by
      rw [norm_gradient_eq_norm_fderiv]
      simpa only [he₀, mul_one, Real.norm_eq_abs] using (fderiv ℝ φ (t • e₀)).le_opNorm e₀
    nlinarith [sq_abs (fderiv ℝ φ (t • e₀) e₀) ▸ pow_le_pow_left₀ (abs_nonneg _) hd_le 2,
      sq_nonneg (t * (g t + fderiv ℝ φ (t • e₀) e₀)),
      mul_nonneg ((norm_nonneg x).trans ht.1.le) (sq_nonneg (g t)), sq_nonneg t]
  have hsph : (volume : Measure ℝ³).toSphere.real univ = 4 * Real.pi := by
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, Measure.real,
      EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]; ring
  have hnorm_sq : ‖w1pOfC1Compact hφ hsupp‖ ^ 2 =
      4 * Real.pi * ∫ t in Ioi (0 : ℝ), t ^ 2 * (g t ^ 2 + ‖∇ φ (t • e₀)‖ ^ 2) := by
    have hi_sum : Integrable (fun y : ℝ³ ↦ φ y ^ 2 + ‖∇ φ y‖ ^ 2) volume := hi_val.add hi_grad
    rw [norm_sq_w1pOfC1Compact hφ hsupp, ← integral_add hi_val hi_grad,
      TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hi_sum,
      finrank_euclideanSpace_fin, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hconst : ∀ ω : sphere (0 : ℝ³) 1,
        φ (t • ω.val) ^ 2 + ‖∇ φ (t • ω.val)‖ ^ 2 = g t ^ 2 + ‖∇ φ (t • e₀)‖ ^ 2 := fun ω ↦ by
      rw [hrad_pt (t • ω.val), show ‖t • ω.val‖ = t by
        rw [norm_smul, Real.norm_of_nonneg ht.out.le, mem_sphere_zero_iff_norm.mp ω.property,
            mul_one],
        hrad_grad t ω]
    simp_rw [hconst]; rw [integral_const, smul_eq_mul, smul_eq_mul, hsph]; ring
  have hsq_final : (‖x‖ * |φ x|) ^ 2 ≤ (straussConst * ‖w1pOfC1Compact hφ hsupp‖) ^ 2 := by
    rw [mul_pow, sq_abs, hrad_pt x, mul_pow, straussConst_def, inv_pow, mul_pow,
      Real.sq_sqrt Real.pi_pos.le, show (2 : ℝ) ^ 2 * Real.pi = 4 * Real.pi by ring,
      hnorm_sq, inv_mul_cancel_left₀ (by positivity : (4 * Real.pi : ℝ) ≠ 0)]; exact hr_sq_le
  nlinarith [mul_nonneg (norm_nonneg x) (abs_nonneg (φ x)),
    mul_nonneg straussConst_pos.le (norm_nonneg (w1pOfC1Compact hφ hsupp))]

/-- **Strauss Radial Decay Lemma in `H¹_r(ℝ³)`.** Every radial `u ∈ H¹(ℝ³)` satisfies
`‖x‖ * |u(x)| ≤ (2 √π)⁻¹ ‖u‖_{H¹}` for Lebesgue-almost every `x ∈ ℝ³`. -/
theorem strauss_radial_ae_le {u : H¹ℝ³} (hu : IsRadialW1p u) :
    ∀ᵐ x ∂(volume : Measure ℝ³), ‖x‖ * |W1p.value u x| ≤ straussConst * ‖u‖ := by
  choose φ hφ hsupp hrad hdist using fun k : ℕ ↦
    exists_radial_c1_compactSupport_approx hu (show 0 < ((k : ℝ) + 1)⁻¹ by positivity)
  have hlim : Tendsto (fun k ↦ w1pOfC1Compact (hφ k) (hsupp k)) atTop (𝓝 u) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]; rw [one_div] at hN
    exact (hdist n).trans ((inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN)
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((W1p.value.continuous.tendsto u).comp hlim)).exists_seq_tendsto_ae
  have hns' : ∀ᵐ x ∂(volume : Measure ℝ³),
      Tendsto (fun k ↦ W1p.value (w1pOfC1Compact (hφ (ns k)) (hsupp (ns k))) x)
        atTop (𝓝 (W1p.value u x)) := by
    simpa only [Function.comp_apply] using ae_top_iff.mp hns
  filter_upwards [hns', ae_all_iff.2 fun k ↦ w1pOfC1Compact_value_ae (hφ k) (hsupp k)] with x hx hv
  exact le_of_tendsto_of_tendsto' (by simpa only [hv] using tendsto_const_nhds.mul hx.abs)
    (tendsto_const_nhds.mul ((hlim.comp hmono.tendsto_atTop).norm))
    fun k ↦ strauss_radial_c1_le (hφ (ns k)) (hsupp (ns k)) (hrad (ns k)) x

private lemma memLp_value_six (u : H¹ℝ³) :
    MemLp (W1p.value u : ℝ³ → ℝ) 6 volume ∧ (eLpNorm (W1p.value u : ℝ³ → ℝ) 6 volume).toReal ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℝ³) 2 : ℝ) * ‖u‖ := by
  have : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hexp : (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ ℝ³ : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    have h3 : (Module.finrank ℝ ℝ³ : ℝ≥0∞) = ENNReal.ofReal 3 := by
      rw [finrank_euclideanSpace_fin]; norm_num
    rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, h3,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
  let S := W1p.sobolevEmbeddingTopL (E := ℝ³) (mu := volume) (p := 2) (pstar := 6)
    ENNReal.ofNat_ne_top hexp
  have hae := ae_eq_top_iff.mp (W1p.coeFn_sobolevEmbeddingTopL ENNReal.ofNat_ne_top hexp u)
  have hSn : ‖S u‖ = (eLpNorm (S u : ℝ³ → ℝ) 6 volume).toReal := by
    simpa only [volume_restrict_top_eq] using Lp.norm_def (S u)
  refine ⟨(memLp_top_iff.mp (Lp.memLp (S u))).ae_eq hae, ?_⟩; rw [← eLpNorm_congr_ae hae, ← hSn]
  exact (W1p.norm_sobolevEmbeddingTopL_le ENNReal.ofNat_ne_top hexp u).trans
    (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) (NNReal.coe_nonneg _))

private lemma toReal_eLpNorm_le_two_six {μ : Measure ℝ³} {f : ℝ³ → ℝ}
    (hf2 : MemLp f 2 μ) (hf6 : MemLp f 6 μ) {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm f 2 μ).toReal ^ (1 - 3 * (p - 2) / (2 * p)) *
        (eLpNorm f 6 μ).toReal ^ (3 * (p - 2) / (2 * p)) := by
  set θ : ℝ := 3 * (p - 2) / (2 * p); have hp_pos : 0 < p := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by positivity)
  have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.2 (by rw [div_le_one (by positivity)]; linarith)
  have hexp : (ENNReal.ofReal p)⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (6 : ℝ≥0∞)⁻¹ := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, ← ENNReal.ofReal_inv_of_pos hp_pos,
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_mul h1θ0, ← ENNReal.ofReal_mul hθ0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; dsimp only [θ]; field_simp [hp_pos.ne']; ring
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg h1θ0 hf2.eLpNorm_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hθ0 hf6.eLpNorm_ne_top))
    (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hθ0, sub_nonneg.1 h1θ0⟩ hexp)
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hr

private lemma setIntegral_rpow_le_two_six {s : Set ℝ³} {f : ℝ³ → ℝ}
    (hf2 : MemLp f 2 (volume.restrict s)) (hf6 : MemLp f 6 (volume.restrict s))
    {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    ∫ x in s, |f x| ^ p ≤ (∫ x in s, |f x| ^ (2 : ℝ)) ^ ((6 - p) / 4) *
      (∫ x in s, |f x| ^ (6 : ℝ)) ^ ((p - 2) / 4) := by
  have hp_pos : 0 < p := by linarith
  have hm_p : MemLp f (ENNReal.ofReal p) (volume.restrict s) := hf2.of_le_of_le hf6 two_ne_zero
    (by rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hp2)
    (by rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num]; exact ENNReal.ofReal_le_ofReal hp6)
  rw [integral_rpow_eq_eLpNorm_rpow hp_pos hm_p,
    integral_rpow_eq_eLpNorm_rpow two_pos (by simpa using hf2),
    integral_rpow_eq_eLpNorm_rpow (by norm_num : (0 : ℝ) < 6) (by simpa using hf6)]
  simp only [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num,
    show ENNReal.ofReal (6 : ℝ) = 6 by norm_num]
  refine (Real.rpow_le_rpow ENNReal.toReal_nonneg (toReal_eLpNorm_le_two_six hf2 hf6 hp2 hp6)
    hp_pos.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul ENNReal.toReal_nonneg,
    ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul ENNReal.toReal_nonneg]
  congr 2 <;> field_simp [hp_pos.ne'] <;> ring

/-- **Whole-space `L^p` integrability (`2 ≤ p ≤ 6`) in `H¹(ℝ³)`.** -/
theorem memLp_value_of_two_le_le_six {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (u : H¹ℝ³) :
    MemLp (W1p.value u : ℝ³ → ℝ) (ENNReal.ofReal p) volume :=
  (memLp_top_iff.mp (Lp.memLp (W1p.value u))).of_le_of_le (memLp_value_six u).1 two_ne_zero
    (by rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hp2)
    (by rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num]; exact ENNReal.ofReal_le_ofReal hp6)

private lemma exists_toReal_eLpNorm_value_le {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H¹ℝ³,
      (eLpNorm (W1p.value u : ℝ³ → ℝ) (ENNReal.ofReal p) volume).toReal ≤ C * ‖u‖ := by
  obtain ⟨Cs, hCs_def⟩ : ∃ Cs : ℝ,
      Cs = max (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℝ³) 2 : ℝ) 1 := ⟨_, rfl⟩
  have hCs_pos : 0 < Cs := by rw [hCs_def]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set θ : ℝ := 3 * (p - 2) / (2 * p)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by positivity)
  have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.2 (by rw [div_le_one (by positivity)]; linarith)
  refine ⟨Cs ^ θ, by positivity, fun u ↦ ?_⟩; rcases eq_or_ne u 0 with rfl | hu
  · have h0 : (W1p.value (0 : H¹ℝ³) : ℝ³ → ℝ) =ᵐ[volume] 0 := by
      simpa only [map_zero] using ae_eq_top_iff.mp (Lp.coeFn_zero ℝ 2 _)
    rw [eLpNorm_congr_ae h0]; simp
  have hv2 : (eLpNorm (W1p.value u : ℝ³ → ℝ) 2 volume).toReal ≤ ‖u‖ := by
    have hn : ‖W1p.value u‖ = (eLpNorm (W1p.value u : ℝ³ → ℝ) 2 volume).toReal := by
      simpa only [volume_restrict_top_eq] using Lp.norm_def (W1p.value u)
    exact hn ▸ W1p.norm_value_le u
  have hv6 : (eLpNorm (W1p.value u : ℝ³ → ℝ) 6 volume).toReal ≤ Cs * ‖u‖ :=
    (memLp_value_six u).2.trans
      (mul_le_mul_of_nonneg_right (by rw [hCs_def]; exact le_max_left _ _) (norm_nonneg u))
  refine (toReal_eLpNorm_le_two_six (memLp_top_iff.mp (Lp.memLp (W1p.value u)))
    (memLp_value_six u).1 hp2 hp6).trans ((mul_le_mul
      (Real.rpow_le_rpow ENNReal.toReal_nonneg hv2 h1θ0)
      (Real.rpow_le_rpow ENNReal.toReal_nonneg hv6 hθ0)
      (by positivity) (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow hCs_pos.le (norm_nonneg u), mul_left_comm,
    ← Real.rpow_add (norm_pos_iff.mpr hu), sub_add_cancel, Real.rpow_one]

/-- **Whole-space `H¹(ℝ³) ↪ L^p(ℝ³)` integral bound (`2 ≤ p ≤ 6`).** -/
theorem exists_integral_rpow_value_le_of_two_le_le_six {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H¹ℝ³, ∫ x : ℝ³, |W1p.value u x| ^ p ≤ C * ‖u‖ ^ p := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_toReal_eLpNorm_value_le hp2 hp6
  have hp_pos : 0 < p := by linarith
  refine ⟨C₀ ^ p, by positivity, fun u ↦ ?_⟩
  have hi := integral_rpow_eq_eLpNorm_rpow (s := univ) hp_pos
    (by rw [Measure.restrict_univ]; exact memLp_value_of_two_le_le_six hp2 hp6 u)
  rw [Measure.restrict_univ] at hi; rw [hi, ← Real.mul_rpow hC₀.le (norm_nonneg u)]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg (hbd u) hp_pos.le

/-- **Whole-space `eLpNorm` Sobolev bound (`2 ≤ p ≤ 6`) in `H¹(ℝ³)`.** -/
theorem exists_eLpNorm_value_le_of_two_le_le_six {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ u : H¹ℝ³,
      eLpNorm (W1p.value u : ℝ³ → ℝ) (ENNReal.ofReal p) volume ≤ C * ‖u‖ₑ := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_toReal_eLpNorm_value_le hp2 hp6
  refine ⟨Real.toNNReal C₀, Real.toNNReal_pos.mpr hC₀, fun u ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal (memLp_value_of_two_le_le_six hp2 hp6 u).eLpNorm_ne_top]
  exact (ENNReal.ofReal_le_ofReal (hbd u)).trans_eq
    (by rw [ENNReal.ofReal_mul hC₀.le, ← ofReal_norm]; rfl)

/-- **Uniform radial tail decay.** For `2 < p`, `R > 0`, and radial `u ∈ H¹_r(ℝ³)`, `|u|ᵖ` is
integrable on `{x | R ≤ ‖x‖}` with `∫_{‖x‖ ≥ R} |u|ᵖ ≤ (straussConst / R)^(p - 2) * ‖u‖ᵖ`. -/
theorem radial_tail_integral_le {p R : ℝ} (hp : 2 < p) (hR : 0 < R) {u : H¹ℝ³}
    (hu : IsRadialW1p u) :
    IntegrableOn (fun x : ℝ³ ↦ |W1p.value u x| ^ p) {x | R ≤ ‖x‖} volume ∧
      ∫ x in {x : ℝ³ | R ≤ ‖x‖}, |W1p.value u x| ^ p ≤ (straussConst / R) ^ (p - 2) * ‖u‖ ^ p := by
  set S : Set ℝ³ := {x | R ≤ ‖x‖}
  have hval2 : Integrable (fun x : ℝ³ ↦ |W1p.value u x| ^ 2) volume := by
    simpa only [Real.rpow_two] using integrable_rpow_vol_of_memLp two_pos
      (by simpa using memLp_top_iff.mp (Lp.memLp (W1p.value u)))
  have hmeas_u : AEStronglyMeasurable (W1p.value u : ℝ³ → ℝ) (volume.restrict S) :=
    (memLp_top_iff.mp (Lp.memLp (W1p.value u))).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self
  have hpt : ∀ᵐ x ∂(volume.restrict S),
      |W1p.value u x| ^ p ≤ ((straussConst / R) * ‖u‖) ^ (p - 2) * |W1p.value u x| ^ 2 := by
    rw [ae_restrict_iff' (isClosed_le continuous_const continuous_norm).measurableSet]
    filter_upwards [strauss_radial_ae_le hu] with x hx hxS
    have hux : |W1p.value u x| ≤ (straussConst / R) * ‖u‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR, mul_comm]
      exact (mul_le_mul_of_nonneg_right hxS (abs_nonneg _)).trans hx
    rw [← rpow_sub_two_mul_sq (abs_nonneg _) hp]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) hux (by linarith)) (sq_nonneg _)
  have hint_dom := hval2.integrableOn (s := S).const_mul (((straussConst / R) * ‖u‖) ^ (p - 2))
  have hint_p : IntegrableOn (fun x : ℝ³ ↦ |W1p.value u x| ^ p) S volume :=
    hint_dom.mono' (hmeas_u.norm.aemeasurable.pow_const p).aestronglyMeasurable
      (hpt.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (by positivity)])
  have hmono : ∫ x in S, |W1p.value u x| ^ p ≤
      ((straussConst / R) * ‖u‖) ^ (p - 2) * ∫ x in S, |W1p.value u x| ^ 2 := by
    rw [← integral_const_mul]; exact integral_mono_ae hint_p hint_dom hpt
  have htail2 : ∫ x in S, |W1p.value u x| ^ 2 ≤ ‖u‖ ^ 2 :=
    (setIntegral_le_integral hval2 (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans <| by
      have hsq := Lp.integral_norm_sq_eq_norm_sq (W1p.value u)
      rw [integral_top_eq] at hsq; simp only [Real.norm_eq_abs] at hsq; rw [hsq]
      exact pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_value_le u) 2
  refine ⟨hint_p, hmono.trans ((mul_le_mul_of_nonneg_left htail2 (Real.rpow_nonneg
    (mul_nonneg (div_nonneg straussConst_pos.le hR.le) (norm_nonneg u)) _)).trans_eq ?_)⟩
  rw [Real.mul_rpow (div_nonneg straussConst_pos.le hR.le) (norm_nonneg u), mul_assoc,
    rpow_sub_two_mul_sq (norm_nonneg u) hp]

/-- **Weak-to-strong `L^p` convergence for radial sequences (`2 < p < 6`).** -/
theorem tendsto_integral_rpow_sub_of_weak_isRadialW1p {u : ℕ → H¹ℝ³} {u₀ : H¹ℝ³}
    (hrad : ∀ n, IsRadialW1p (u n))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ H¹ℝ³ (u n)) atTop (𝓝 (toWeakSpace ℝ H¹ℝ³ u₀)))
    {p : ℝ} (hp2 : 2 < p) (hp6 : p < 6) :
    Tendsto (fun n ↦ ∫ x : ℝ³, |W1p.value (u n) x - W1p.value u₀ x| ^ p) atTop (𝓝 0) := by
  let d : ℕ → H¹ℝ³ := fun n ↦ u n - u₀
  have hd_rad : ∀ n, IsRadialW1p (d n) :=
    fun n ↦ (hrad n).sub (isRadialW1p_of_tendsto_toWeakSpace hrad hweak)
  have hd_weak : Tendsto (fun n ↦ toWeakSpace ℝ H¹ℝ³ (d n)) atTop (𝓝 (toWeakSpace ℝ H¹ℝ³ 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
    simpa only [d, map_sub, map_zero, sub_self] using
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) f).sub
        (tendsto_const_nhds (x := f u₀))
  simp_rw [show ∀ n, (∫ x : ℝ³, |W1p.value (u n) x - W1p.value u₀ x| ^ p) =
      ∫ x : ℝ³, |W1p.value (d n) x| ^ p from fun n ↦
    integral_congr_ae ((value_sub_ae_vol (u n) u₀).mono fun _ hx ↦ by dsimp only [d]; rw [← hx])]
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp
    (Filter.Tendsto.isBounded_range_of_toWeakSpace (𝕜 := ℝ) hd_weak)
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = max M₀ 1 := ⟨max M₀ 1, rfl⟩
  have hM_le : ∀ n, ‖d n‖ ≤ M := fun n ↦ by
    rw [hM_def]; exact (hM₀ (d n) (mem_range_self n)).trans (le_max_left _ _)
  obtain ⟨C₆, hC₆_pos, hC₆⟩ := exists_integral_rpow_value_le_of_two_le_le_six (p := 6)
    (by norm_num) le_rfl
  refine tendsto_order.2 ⟨fun b hb ↦ Eventually.of_forall fun n ↦
      hb.trans_le (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), fun ε hε ↦ ?_⟩
  have hp2_pos : 0 < p - 2 := by linarith
  have htail_lim : Tendsto (fun R : ℝ ↦ (straussConst / R) ^ (p - 2) * M ^ p) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := straussConst).div_atTop tendsto_id).rpow_const
      (p := p - 2) (Or.inr hp2_pos.le)
    rw [Real.zero_rpow hp2_pos.ne'] at h1; simpa only [zero_mul, id_eq] using h1.mul_const (M ^ p)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = max R₀ 1 := ⟨max R₀ 1, rfl⟩
  have hR_pos : 0 < R := by rw [hR_def]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htail_eps : (straussConst / R) ^ (p - 2) * M ^ p < ε / 2 :=
    hR₀ R (by rw [hR_def]; exact le_max_left _ _)
  have hball_l2 : Tendsto (fun n ↦ ∫ x in ball (0 : ℝ³) R, |W1p.value (d n) x| ^ (2 : ℝ))
      atTop (𝓝 0) := by
    let B : Opens ℝ³ := ⟨ball 0 R, isOpen_ball⟩
    obtain ⟨resL, hres_def⟩ : ∃ resL : H¹ℝ³ →L[ℝ] Lp ℝ 2 (volume.restrict (B : Set ℝ³)),
        resL = (W1p.value (mu := volume) (Omega := B) (p := 2)).comp
          (W1p.restrictL (le_top : B ≤ ⊤)) := ⟨_, rfl⟩
    have hres_c : IsCompactOperator resL := hres_def ▸ W1p.isCompactOperator_value_restrictL
      (mu := volume) (p := 2) ((isCompact_closedBall (0 : ℝ³) R).of_isClosed_subset
        isClosed_closure closure_ball_subset_closedBall) (subset_univ _)
    obtain ⟨K, hK, hKsub⟩ := hres_c.image_closedBall_subset_compact M
    have hrt : Tendsto (fun n ↦ resL (d n)) atTop (𝓝 0) :=
      TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (𝕜 := ℝ) hK (u := fun n ↦ resL (d n))
        (Eventually.of_forall fun n ↦ hKsub ⟨d n, by simpa using hM_le n, rfl⟩)
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ by
          simpa only [ContinuousLinearMap.comp_apply, map_zero] using
            (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hd_weak) (f.comp resL))
    have hne : ∀ n, ∫ x in ball (0 : ℝ³) R, |W1p.value (d n) x| ^ (2 : ℝ) = ‖resL (d n)‖ ^ 2 :=
      fun n ↦ by
        rw [← Lp.integral_norm_sq_eq_norm_sq (resL (d n))]
        exact integral_congr_ae ((W1p.value_restrictL_ae (le_top : B ≤ ⊤) (d n)).symm.mono
          fun _ hx ↦ by dsimp only; rw [hres_def, ContinuousLinearMap.comp_apply,
            ← hx, Real.norm_eq_abs, Real.rpow_two])
    simp_rw [hne]; simpa only [norm_zero, zero_pow two_ne_zero] using (hrt.norm).pow 2
  have hθ : 0 < (6 - p) / 4 := by linarith
  have hball_p_tendsto : Tendsto (fun n ↦
      (∫ x in ball (0 : ℝ³) R, |W1p.value (d n) x| ^ (2 : ℝ)) ^ ((6 - p) / 4) *
        (C₆ * M ^ (6 : ℝ)) ^ ((p - 2) / 4)) atTop (𝓝 0) := by
    have h1 := hball_l2.rpow_const (p := (6 - p) / 4) (Or.inr hθ.le)
    rw [Real.zero_rpow hθ.ne'] at h1; simpa only [zero_mul] using h1.mul_const _
  filter_upwards [hball_p_tendsto.eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [← integral_add_compl (s := ball (0 : ℝ³) R) measurableSet_ball
    (integrable_rpow_vol_of_memLp (by linarith) (memLp_value_of_two_le_le_six hp2.le hp6.le (d n)))]
  have hball_le : ∫ x in ball (0 : ℝ³) R, |W1p.value (d n) x| ^ p ≤
      (∫ x in ball (0 : ℝ³) R, |W1p.value (d n) x| ^ (2 : ℝ)) ^ ((6 - p) / 4) *
        (C₆ * M ^ (6 : ℝ)) ^ ((p - 2) / 4) := by
    have hm2 : MemLp (W1p.value (d n) : ℝ³ → ℝ) 2 (volume.restrict (ball 0 R)) :=
      (memLp_top_iff.mp (Lp.memLp (W1p.value (d n)))).mono_measure Measure.restrict_le_self
    have hm6 : MemLp (W1p.value (d n) : ℝ³ → ℝ) 6 (volume.restrict (ball 0 R)) :=
      (memLp_value_six (d n)).1.mono_measure Measure.restrict_le_self
    have hi6 := integrable_rpow_vol_of_memLp (by norm_num : (0 : ℝ) < 6)
      (by simpa using (memLp_value_six (d n)).1)
    have h6_bd : ∫ x in ball (0 : ℝ³) R, |W1p.value (d n) x| ^ (6 : ℝ) ≤ C₆ * M ^ (6 : ℝ) :=
      (setIntegral_le_integral hi6 (Eventually.of_forall fun _ ↦ by positivity)).trans
        ((hC₆ (d n)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hM_le n) (by norm_num)) hC₆_pos.le))
    exact (setIntegral_rpow_le_two_six hm2 hm6 hp2.le hp6.le).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) h6_bd
        (show 0 ≤ (p - 2) / 4 by linarith)) (by positivity))
  have htail_le : ∫ x in (ball (0 : ℝ³) R)ᶜ, |W1p.value (d n) x| ^ p ≤
      (straussConst / R) ^ (p - 2) * M ^ p := by
    rw [show (ball (0 : ℝ³) R)ᶜ = {x | R ≤ ‖x‖} by ext x; simp]
    exact (radial_tail_integral_le hp2 hR_pos (hd_rad n)).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hM_le n) (by linarith))
        (Real.rpow_nonneg (div_nonneg straussConst_pos.le hR_pos.le) _))
  exact (add_le_add hball_le htail_le).trans_lt ((add_lt_add hn htail_eps).trans_eq (add_halves ε))

/-- **Strauss Compact Embedding `H¹_r(ℝ³) ↪ L^p(ℝ³)` (`2 < p < 6`).** -/
theorem exists_subseq_tendsto_Lp_of_isRadialW1p {u : ℕ → H¹ℝ³}
    (hbdd : IsBounded (range u)) (hrad : ∀ n, IsRadialW1p (u n)) :
    ∃ (u₀ : H¹ℝ³) (φ : ℕ → ℕ), IsRadialW1p u₀ ∧ StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H¹ℝ³ (u (φ n))) atTop (𝓝 (toWeakSpace ℝ H¹ℝ³ u₀)) ∧
      ∀ p : ℝ, 2 < p → p < 6 →
        Tendsto (fun n ↦ ∫ x : ℝ³, |W1p.value (u (φ n)) x - W1p.value u₀ x| ^ p) atTop (𝓝 0) := by
  obtain ⟨u₀, φ, hφ, hweak⟩ := W1p.exists_subseq_tendsto_toWeakSpace (mu := volume)
    (Omega := (⊤ : Opens ℝ³)) (p := 2) (by norm_num) ENNReal.ofNat_ne_top hbdd
  exact ⟨u₀, φ, isRadialW1p_of_tendsto_toWeakSpace (fun n ↦ hrad (φ n)) hweak, hφ, hweak,
    fun p hp2 hp6 ↦ tendsto_integral_rpow_sub_of_weak_isRadialW1p
      (fun n ↦ hrad (φ n)) hweak hp2 hp6⟩

private def radialShellBump (i : ℕ) (x : ℝ³) : ℝ :=
  Real.smoothTransition (‖x‖ ^ 2 - (2 * (i : ℝ) + 1) ^ 2) *
    Real.smoothTransition ((2 * (i : ℝ) + 3) ^ 2 - ‖x‖ ^ 2)

private lemma contDiff_radialShellBump (i : ℕ) : ContDiff ℝ 1 (radialShellBump i) := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ³ ↦ ‖x‖ ^ 2) := contDiff_id.norm_sq ℝ
  exact ((Real.smoothTransition.contDiff.comp (hsq.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub hsq))).of_le (by simp)

private lemma hasCompactSupport_radialShellBump (i : ℕ) :
    HasCompactSupport (radialShellBump i) :=
  hasCompactSupport_of_eq_zero_outside 0 (2 * (i : ℝ) + 3) fun x hx ↦ by
    rw [dist_zero_right] at hx; simp [radialShellBump, Real.smoothTransition.zero_of_nonpos
      (show (2 * (i : ℝ) + 3) ^ 2 - ‖x‖ ^ 2 ≤ 0 by nlinarith [norm_nonneg x])]

private lemma lp_coeFn_sum {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℝ 2 ((volume : Measure ℝ³).restrict ((⊤ : Opens ℝ³) : Set ℝ³))) :
    ((∑ i ∈ s, f i : Lp ℝ 2 _) : ℝ³ → ℝ) =ᵐ[volume] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact (ae_eq_top_iff.mp (Lp.coeFn_zero ℝ 2 _)).mono fun _ hx ↦ by
      simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert a s ha ih =>
    filter_upwards [ae_eq_top_iff.mp (Lp.coeFn_add (f a) (∑ i ∈ s, f i)), ih] with x hx hih
    simp only [Finset.sum_insert ha, hx, Pi.add_apply, hih]

private lemma exists_mem_of_open_ae {U : Set ℝ³} (hU : IsOpen U) (hne : U.Nonempty)
    {P : ℝ³ → Prop} (hae : ∀ᵐ x ∂(volume : Measure ℝ³), P x) : ∃ x ∈ U, P x := by
  by_contra hnone; push Not at hnone
  exact (hU.measure_pos volume hne).ne' (measure_mono_null (fun x hx ↦ hnone x hx) (ae_iff.mp hae))

/-- **Infinite-dimensionality of `H¹_r(ℝ³)`.** For every `m : ℕ`, there exist `m` linearly
independent radial functions in `H¹(ℝ³)`, supported on pairwise disjoint spherical shells. -/
theorem exists_linearIndependent_radialW1p (m : ℕ) :
    ∃ v : Fin m → H¹ℝ³, (∀ i, IsRadialW1p (v i)) ∧ LinearIndependent ℝ v := by
  let v : Fin m → H¹ℝ³ := fun i ↦
    w1pOfC1Compact (contDiff_radialShellBump i.val) (hasCompactSupport_radialShellBump i.val)
  refine ⟨v, fun i ↦ isRadialW1p_w1pOfC1Compact _ _
    (fun Q x ↦ by simp [radialShellBump, Q.norm_map]),
    Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_⟩
  have hsum_ae : ∀ᵐ x ∂(volume : Measure ℝ³), ∑ i : Fin m, c i * radialShellBump i.val x = 0 := by
    have h0_ae : ((∑ i : Fin m, c i • W1p.value (v i) : Lp ℝ 2 _) : ℝ³ → ℝ) =ᵐ[volume] 0 := by
      rw [show ∑ i : Fin m, c i • W1p.value (v i) = 0 by
        simp only [← map_smul, ← map_sum, hc, map_zero]]
      exact ae_eq_top_iff.mp (Lp.coeFn_zero ℝ 2 _)
    have h2 : ∀ᵐ x ∂(volume : Measure ℝ³), ∀ i : Fin m,
        (c i • W1p.value (v i)) x = c i * radialShellBump i.val x := ae_all_iff.2 fun i ↦ by
      filter_upwards [ae_eq_top_iff.mp (Lp.coeFn_smul (c i) (W1p.value (v i))),
        w1pOfC1Compact_value_ae (contDiff_radialShellBump i.val)
          (hasCompactSupport_radialShellBump i.val)] with x hsx hvx
      rw [hsx, Pi.smul_apply, smul_eq_mul, hvx]
    filter_upwards [h0_ae, lp_coeFn_sum Finset.univ (fun i : Fin m ↦ c i • W1p.value (v i)), h2]
      with x hx0 hx1 hx2
    rw [← Finset.sum_congr rfl fun i _ ↦ hx2 i, ← hx1, hx0]; rfl
  have hU_ne : {x : ℝ³ | 2 * (j.val : ℝ) + 1 < ‖x‖ ∧ ‖x‖ < 2 * (j.val : ℝ) + 3}.Nonempty :=
    ⟨(2 * (j.val : ℝ) + 2) • EuclideanSpace.single 0 (1 : ℝ), by
      have hn : ‖(2 * (j.val : ℝ) + 2) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³)‖ =
          2 * (j.val : ℝ) + 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
      exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨x, ⟨hx1, hx2⟩, hxsum⟩ := exists_mem_of_open_ae
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)) hU_ne hsum_ae
  have hx1' : 2 * (j.val : ℝ) + 1 < ‖x‖ := hx1; have hx2' : ‖x‖ < 2 * (j.val : ℝ) + 3 := hx2
  have hoff : ∀ i : Fin m, i ≠ j → radialShellBump i.val x = 0 := fun i hij ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      simp [radialShellBump, Real.smoothTransition.zero_of_nonpos
        (show (2 * (i.val : ℝ) + 3) ^ 2 - ‖x‖ ^ 2 ≤ 0 by nlinarith [norm_nonneg x])]
    · have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hgt
      simp [radialShellBump, Real.smoothTransition.zero_of_nonpos
        (show ‖x‖ ^ 2 - (2 * (i.val : ℝ) + 1) ^ 2 ≤ 0 by nlinarith [norm_nonneg x])]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [hoff i hij, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ j) h)] at hxsum
  exact (mul_eq_zero.mp hxsum).resolve_right (mul_pos
    (Real.smoothTransition.pos_of_pos (by nlinarith))
    (Real.smoothTransition.pos_of_pos (by nlinarith))).ne'

/-- Non-vacuity witness: there exists a nonzero radial function in `H¹(ℝ³)`. -/
theorem exists_isRadialW1p_ne_zero : ∃ u : H¹ℝ³, IsRadialW1p u ∧ u ≠ 0 := by
  obtain ⟨v, hrad, hlin⟩ := exists_linearIndependent_radialW1p 1
  exact ⟨v 0, hrad 0, hlin.ne_zero 0⟩

/-- Non-tautology witness: there exists a function in `H¹(ℝ³)` that is not radial. -/
theorem exists_not_isRadialW1p : ∃ u : H¹ℝ³, ¬ IsRadialW1p u := by
  let e₀ : ℝ³ := EuclideanSpace.single 0 (1 : ℝ); have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let ψ : ℝ³ → ℝ := fun x ↦ Real.smoothTransition (1 - ‖x - e₀‖ ^ 2)
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ³ ↦ ‖x - e₀‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hψ : ContDiff ℝ 1 ψ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub hsq)).of_le (by simp)
  have hsupp : HasCompactSupport ψ := hasCompactSupport_of_eq_zero_outside e₀ 1 fun x hx ↦ by
    rw [dist_eq_norm] at hx; simp [ψ, Real.smoothTransition.zero_of_nonpos
      (show 1 - ‖x - e₀‖ ^ 2 ≤ 0 by nlinarith [norm_nonneg (x - e₀)])]
  refine ⟨w1pOfC1Compact hψ hsupp, fun hrad ↦ ?_⟩
  have hae : ∀ᵐ x ∂(volume : Measure ℝ³), ψ (-x) = ψ x := by
    filter_upwards [(isRadialW1p_iff_value_ae _).mp hrad (LinearIsometryEquiv.neg ℝ),
      (LinearIsometryEquiv.neg ℝ (E := ℝ³)).measurePreserving.quasiMeasurePreserving.ae
        (w1pOfC1Compact_value_ae hψ hsupp), w1pOfC1Compact_value_ae hψ hsupp] with x hn h1x h2x
    change W1p.value (w1pOfC1Compact hψ hsupp) (-x) = W1p.value (w1pOfC1Compact hψ hsupp) x at hn
    change W1p.value (w1pOfC1Compact hψ hsupp) (-x) = ψ (-x) at h1x; rw [← h1x, hn, h2x]
  obtain ⟨x, hx, heq⟩ := exists_mem_of_open_ae (isOpen_ball (x := e₀) (ε := 1 / 2))
    ⟨e₀, mem_ball_self (by norm_num)⟩ hae
  rw [mem_ball, dist_eq_norm] at hx
  have hpos : 0 < ψ x := Real.smoothTransition.pos_of_pos (by nlinarith [norm_nonneg (x - e₀)])
  have htri : ‖(2 : ℝ) • e₀‖ ≤ ‖x - e₀‖ + ‖-x - e₀‖ := by
    rw [← norm_neg, show -((2 : ℝ) • e₀) = (x - e₀) + (-x - e₀) by module]; exact norm_add_le _ _
  have h2 : ‖(2 : ℝ) • e₀‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀, mul_one]
  linarith [Real.smoothTransition.zero_of_nonpos (show 1 - ‖-x - e₀‖ ^ 2 ≤ 0 by nlinarith)]
end TauCeti
