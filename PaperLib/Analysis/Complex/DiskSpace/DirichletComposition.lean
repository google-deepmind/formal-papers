/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.DirichletIso
public import TauCeti.Analysis.Complex.Conformal.Moebius

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Determinant
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity

/-!
# Generalized Counting Function, Change of Variables, and Composition Operators on $D^2(\mathbb{D})$

Defines the generalized Nevanlinna-type counting function `Complex.nevanlinnaWeightCount U h φ w`
$$N_{\varphi, h}(w) = \sum_{z \in U \cap \varphi^{-1}(\{w\})} h(z)$$
for holomorphic maps $\varphi: ℂ \to ℂ$ on open sets $U \subseteq ℂ$, establishes its almost
everywhere measurability and the exact non-univalent holomorphic change-of-variables formula

$$\int_U g(\varphi(z))\, \|\varphi'(z)\|_e^2\, h(z)\,\mathrm{d}V(z)
  = \int_{\mathbb{C}} g(w)\, N_{\varphi, h}(w)\,\mathrm{d}V(w)$$
via the weighted area formula with multiplicity away from the critical locus, specializes to the
unweighted valence counting function `Complex.valenceCount φ` and classical Nevanlinna counting
function `Complex.classicalCountingFunction φ` ($h(z) = \log(1/\|z\|)$ on $\mathbb{D}$), proves the
exact Carleson-type boundedness criterion for composition
operators on `Complex.DiskDirichletSpace 2`, constructs bounded composition operators
`Complex.DiskDirichletSpace.compOpOfInjOn` for univalent holomorphic self-maps of $\mathbb{D}$, and
proves Cowen's sharp operator-norm formula:
$$\|C_\varphi\|_{D^2 \to D^2}
  \le \left(\frac{L + 2 + \sqrt{L (L + 4)}}{2}\right)^{1/2},
  \qquad L = \log\frac{1}{1 - \|\varphi(0)\|^2},$$
with **exact equality** for every disc automorphism $\tau_a(z) = (z - a) / (1 - \bar a z)$
($a \in \mathbb{D}$).

## Main declarations

* `Complex.nevanlinnaWeightCount`, `Complex.nevanlinnaWeightCount_def`,
  `Complex.nevanlinnaWeightCount_of_notMem_image`,
  `Complex.nevanlinnaWeightCount_apply_of_injOn`,
  `Complex.aemeasurable_nevanlinnaWeightCount`,
  `Complex.lintegral_comp_enorm_deriv_sq_mul_eq_nevanlinnaWeightCount`,
  `Complex.lintegral_diskAreaMeasure_comp_enorm_deriv_sq_mul_eq`:
  generalized counting function $N_{\varphi, h}(w)$ and exact non-univalent holomorphic
  change-of-variables formula.
* `Complex.valenceCount`, `Complex.valenceCount_def`,
  `Complex.classicalCountingFunction`, `Complex.classicalCountingFunction_def`:
  unweighted valence counting function $n_\varphi(w) = N_{\varphi, 1}(w)$ and classical Nevanlinna
  counting function $N_\varphi(w) = \sum_{\varphi(z) = w} \log(1/\|z\|)$ on $\mathbb{D}$.
* `Complex.DiskDirichletSpace.lintegral_deriv_comp_sq_eq_valenceCount`,
  `Complex.DiskDirichletSpace.exists_compOp_iff_bddAbove_valenceIntegral`:
  exact area-energy identity and Carleson-type boundedness characterization for $C_\varphi$ on
  `DiskDirichletSpace 2`.
* `Complex.DiskDirichletSpace.univalentCompNorm`,
  `Complex.DiskDirichletSpace.univalentCompNorm_def`,
  `Complex.DiskDirichletSpace.memLp_deriv_comp_of_injOn`,
  `Complex.DiskDirichletSpace.compOpOfInjOn`,
  `Complex.DiskDirichletSpace.compOpOfInjOn_def`,
  `Complex.DiskDirichletSpace.compOpOfInjOn_apply_of_mem`,
  `Complex.DiskDirichletSpace.compOpOfInjOn_apply_of_notMem`,
  `Complex.DiskDirichletSpace.compOpOfInjOn_id`,
  `Complex.DiskDirichletSpace.compOpOfInjOn_comp`,
  `Complex.DiskDirichletSpace.norm_compOpOfInjOn_le`,
  `Complex.DiskDirichletSpace.norm_compOpOfInjOn_eq_one_of_apply_zero`:
  bounded composition operator $C_\varphi: D^2(\mathbb{D}) \to D^2(\mathbb{D})$ for univalent
  self-maps $\varphi$, Cowen's sharp upper bound, and isometric specialization at $\varphi(0) = 0$.
* `Complex.DiskDirichletSpace.logKernel`,
  `Complex.DiskDirichletSpace.logKernel_def`,
  `Complex.DiskDirichletSpace.logKernel_apply_of_mem`,
  `Complex.DiskDirichletSpace.logKernel_apply_of_notMem`,
  `Complex.DiskDirichletSpace.norm_derivBergman_logKernel_sq`,
  `Complex.DiskDirichletSpace.norm_compOp_moebius_eq`:
  logarithmic reproducing kernel in $D_0^2(\mathbb{D})$ and exact Cowen operator-norm equality for
  disc automorphisms $\tau_a$.

## References

* Maria Kourou, Eleftherios K. Theodosiadis, Konstantinos Zarvalis, *Eigenvalues for
  Infinitesimal Generators of Semigroups of Composition Operators*, arXiv:2508.00666 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### 1. Generalized Counting Function and Non-Univalent Holomorphic Change of Variables -/

section NonUnivalentChangeOfVariables

/-- **Generalized counting function** $N_{\varphi, h}(w) = \sum_{z \in U \cap \varphi^{-1}(\{w\})}
h(z)$ in `ℝ≥0∞` for a map `φ : ℂ → ℂ` on a domain `U : Set ℂ` with nonnegative weight
`h : ℂ → ℝ≥0∞`. -/
def nevanlinnaWeightCount (U : Set ℂ) (h : ℂ → ℝ≥0∞) (φ : ℂ → ℂ) (w : ℂ) : ℝ≥0∞ :=
  ∑' z : ↥(U ∩ φ ⁻¹' {w}), h z

/-- Definitional expansion of `Complex.nevanlinnaWeightCount`. -/
theorem nevanlinnaWeightCount_def (U : Set ℂ) (h : ℂ → ℝ≥0∞) (φ : ℂ → ℂ) (w : ℂ) :
    nevanlinnaWeightCount U h φ w = ∑' z : ↥(U ∩ φ ⁻¹' {w}), h z :=
  rfl

/-- When `w ∉ φ '' U`, `nevanlinnaWeightCount U h φ w = 0`. -/
@[simp, grind =]
theorem nevanlinnaWeightCount_of_notMem_image {U : Set ℂ} (h : ℂ → ℝ≥0∞) {φ : ℂ → ℂ} {w : ℂ}
    (hw : w ∉ φ '' U) : nevanlinnaWeightCount U h φ w = 0 := by
  have hempty : IsEmpty ↥(U ∩ φ ⁻¹' {w}) :=
    ⟨fun ⟨z, hzU, hφz⟩ ↦ hw ⟨z, hzU, hφz⟩⟩
  rw [nevanlinnaWeightCount_def, tsum_empty]

/-- When `φ` is injective on `U` and `z ∈ U`, `nevanlinnaWeightCount U h φ (φ z) = h z`. -/
theorem nevanlinnaWeightCount_apply_of_injOn {U : Set ℂ} (h : ℂ → ℝ≥0∞) {φ : ℂ → ℂ}
    (hinj : InjOn φ U) {z : ℂ} (hz : z ∈ U) :
    nevanlinnaWeightCount U h φ (φ z) = h z := by
  rw [nevanlinnaWeightCount_def]
  exact tsum_eq_single (⟨z, hz, rfl⟩ : ↥(U ∩ φ ⁻¹' {φ z})) fun z' hz' ↦
    False.elim (hz' (Subtype.ext (hinj z'.property.1 hz z'.property.2)))

/-- Unweighted **valence counting function**
$n_\varphi(w) = |\{z \in \mathbb{D} : \varphi(z) = w\}|$ in `ℝ≥0∞` on the open unit disc
`Metric.ball (0 : ℂ) 1`. -/
def valenceCount (φ : ℂ → ℂ) (w : ℂ) : ℝ≥0∞ :=
  nevanlinnaWeightCount (ball (0 : ℂ) 1) 1 φ w

/-- Definitional expansion of `Complex.valenceCount`. -/
theorem valenceCount_def (φ : ℂ → ℂ) (w : ℂ) :
    valenceCount φ w = nevanlinnaWeightCount (ball (0 : ℂ) 1) 1 φ w :=
  rfl

/-- `valenceCount φ w` vanishes outside `φ '' ball 0 1`. -/
@[simp, grind =]
theorem valenceCount_of_notMem_image {φ : ℂ → ℂ} {w : ℂ}
    (hw : w ∉ φ '' ball (0 : ℂ) 1) : valenceCount φ w = 0 :=
  nevanlinnaWeightCount_of_notMem_image 1 hw

/-- For an injective map `φ` on `ball 0 1` and `z ∈ ball 0 1`, `valenceCount φ (φ z) = 1`. -/
theorem valenceCount_apply_of_injOn {φ : ℂ → ℂ} (hinj : InjOn φ (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : valenceCount φ (φ z) = 1 :=
  nevanlinnaWeightCount_apply_of_injOn 1 hinj hz

/-- **Classical Nevanlinna counting function** on the unit disc:
$$N_\varphi(w) = \sum_{z \in \mathbb{D} \cap \varphi^{-1}(\{w\})} \log\frac{1}{\|z\|}.$$ -/
def classicalCountingFunction (φ : ℂ → ℂ) (w : ℂ) : ℝ≥0∞ :=
  nevanlinnaWeightCount (ball (0 : ℂ) 1) (fun z ↦ ENNReal.ofReal (Real.log (1 / ‖z‖))) φ w

/-- Definitional expansion of `Complex.classicalCountingFunction`. -/
theorem classicalCountingFunction_def (φ : ℂ → ℂ) (w : ℂ) :
    classicalCountingFunction φ w =
      nevanlinnaWeightCount (ball (0 : ℂ) 1) (fun z ↦ ENNReal.ofReal (Real.log (1 / ‖z‖))) φ w :=
  rfl

/-- `classicalCountingFunction φ w` vanishes outside `φ '' ball 0 1`. -/
@[simp, grind =]
theorem classicalCountingFunction_of_notMem_image {φ : ℂ → ℂ} {w : ℂ}
    (hw : w ∉ φ '' ball (0 : ℂ) 1) : classicalCountingFunction φ w = 0 :=
  nevanlinnaWeightCount_of_notMem_image _ hw

private lemma fderiv_real_det_eq_norm_deriv_sq {φ : ℂ → ℂ} {z : ℂ} (hd : DifferentiableAt ℂ φ z) :
    (fderiv ℝ φ z).det = ‖deriv φ z‖ ^ 2 := by
  have hfd : HasFDerivAt φ
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv φ z)).restrictScalars ℝ) z :=
    hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [hfd.fderiv, ContinuousLinearMap.det_restrictScalars_smulRight_one]

private lemma normDet_fderiv_real_eq_norm_deriv_sq {φ : ℂ → ℂ} {z : ℂ}
    (hd : DifferentiableAt ℂ φ z) :
    (fderiv ℝ φ z).normDet = ‖deriv φ z‖ ^ 2 := by
  rw [LinearMap.normDet_eq_abs_det]
  change |(fderiv ℝ φ z).det| = ‖deriv φ z‖ ^ 2
  rw [fderiv_real_det_eq_norm_deriv_sq hd, abs_of_nonneg (sq_nonneg _)]

private lemma injective_fderiv_real_of_deriv_ne_zero {φ : ℂ → ℂ} {z : ℂ}
    (hd : DifferentiableAt ℂ φ z) (hne : deriv φ z ≠ 0) :
    Function.Injective (fderiv ℝ φ z) := by
  have hdet : (fderiv ℝ φ z).det ≠ 0 := by
    rw [fderiv_real_det_eq_norm_deriv_sq hd]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  exact ((fderiv ℝ φ z).toContinuousLinearEquivOfDetNeZero hdet).injective

/-- For any holomorphic map `φ` on an open set `U ⊆ ℂ`, the image `φ '' {z ∈ U | deriv φ z = 0}`
of its critical locus in `U` is countable, hence has planar Lebesgue measure zero. -/
theorem volume_image_critical_eq_zero {U : Set ℂ} (hU : IsOpen U) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ U) :
    volume (φ '' {z ∈ U | deriv φ z = 0}) = 0 := by
  have han : AnalyticOnNhd ℂ φ U := hφ.analyticOnNhd hU
  have hloc : ∀ z ∈ U, ∃ r > 0, ball z r ⊆ U := fun z hz ↦
    Metric.isOpen_iff.mp hU z hz
  choose rad hrad_pos hrad_sub using hloc
  let rfun : ℂ → ℝ := fun z ↦
    @dite _ (z ∈ U) (Classical.propDecidable _) (fun h ↦ rad z h / 2) (fun _ ↦ 1)
  have hnhds : ∀ z ∈ U, ball z (rfun z) ∈ 𝓝[U] z := fun z hz ↦ by
    rw [show rfun z = rad z hz / 2 from dite_eq_left hz]
    exact nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (half_pos (hrad_pos z hz))))
  obtain ⟨S, hSU, hS_cnt, hS_cov⟩ :=
    TopologicalSpace.countable_cover_nhdsWithin hnhds
  have hcnt : (φ '' {z ∈ U | deriv φ z = 0}).Countable := by
    have himg_sub : φ '' {z ∈ U | deriv φ z = 0} ⊆
        ⋃ c ∈ S, φ '' {z ∈ ball c (rfun c) | deriv φ z = 0} := by
      rintro w ⟨z, ⟨hzU, hdz⟩, rfl⟩
      obtain ⟨c, hcS, hzc⟩ := mem_iUnion₂.mp (hS_cov hzU)
      exact mem_iUnion₂.mpr ⟨c, hcS, z, ⟨hzc, hdz⟩, rfl⟩
    refine (hS_cnt.biUnion fun c hcS ↦ ?_).mono himg_sub
    have hcU : c ∈ U := hSU hcS
    rw [show rfun c = rad c hcU / 2 from dite_eq_left hcU]
    set r := rad c hcU
    have hr0 : 0 < r := hrad_pos c hcU
    have hball_U : ball c r ⊆ U := hrad_sub c hcU
    by_cases hzero : ∀ z ∈ ball c r, deriv φ z = 0
    · have hconst : ∀ z ∈ ball c r, φ z = φ c := fun z hz ↦
        isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
          (hφ.mono hball_U) hzero hz (mem_ball_self hr0)
      refine (countable_singleton (φ c)).mono ?_
      rintro _ ⟨z, ⟨hzB, _⟩, rfl⟩
      exact mem_singleton_iff.mpr (hconst z (ball_subset_ball (half_lt_self hr0).le hzB))
    · obtain ⟨z₁, hz₁B, hdz₁⟩ : ∃ z₁ ∈ ball c r, deriv φ z₁ ≠ 0 := by
        by_contra! hall; exact hzero hall
      have hfin : {z ∈ closedBall c (r / 2) | deriv φ z = 0}.Finite :=
        (han.deriv.mono hball_U).finite_setOf_mem_and_eq_zero_of_isCompact
          (convex_ball c r).isPreconnected hz₁B hdz₁ (isCompact_closedBall c (r / 2))
          (closedBall_subset_ball (half_lt_self hr0))
      have hsub_fin : {z ∈ ball c (r / 2) | deriv φ z = 0}.Finite :=
        hfin.subset fun z hz ↦ ⟨ball_subset_closedBall hz.1, hz.2⟩
      exact hsub_fin.countable.image φ
  exact hcnt.measure_zero volume

/-- For any holomorphic map `φ` on an open set `U ⊆ ℂ` and measurable `h : ℂ → ℝ≥0∞`, the
generalized counting function `nevanlinnaWeightCount U h φ` is `AEMeasurable` with respect to
planar Lebesgue `volume`. -/
theorem aemeasurable_nevanlinnaWeightCount {U : Set ℂ} (hU : IsOpen U) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ U) {h : ℂ → ℝ≥0∞} (hh : Measurable h) :
    AEMeasurable (nevanlinnaWeightCount U h φ) volume := by
  let U_reg : Set ℂ := U ∩ {z | deriv φ z ≠ 0}
  have hU_reg_meas : MeasurableSet U_reg :=
    hU.measurableSet.inter ((measurable_deriv φ) (measurableSet_singleton 0).compl)
  have hd_real : ∀ z ∈ U_reg, DifferentiableAt ℝ φ z :=
    fun z hz ↦ (hφ.differentiableAt (hU.mem_nhds hz.1)).restrictScalars ℝ
  have hinj_real : ∀ z ∈ U_reg, Function.Injective (fderiv ℝ φ z) :=
    fun z hz ↦ injective_fderiv_real_of_deriv_ne_zero (hφ.differentiableAt (hU.mem_nhds hz.1)) hz.2
  have hm_reg : Measurable (nevanlinnaWeightCount U_reg h φ) :=
    TauCeti.measurable_tsum_fiber_of_injective_fderiv hU_reg_meas hd_real hinj_real hh
  refine hm_reg.aemeasurable.congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_image_critical_eq_zero hU hφ)] with w hw
  dsimp only [nevanlinnaWeightCount]
  refine tsum_congr_set_coe h ?_
  ext z
  simp only [U_reg, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
  exact ⟨fun ⟨⟨hzU, _⟩, hφz⟩ ↦ ⟨hzU, hφz⟩,
    fun ⟨hzU, hφz⟩ ↦ ⟨⟨hzU, fun hd0 ↦ hw ⟨z, ⟨hzU, hd0⟩, hφz⟩⟩, hφz⟩⟩

/-- **Exact non-univalent holomorphic change-of-variables formula**.
Let `U ⊆ ℂ` be open, `φ : ℂ → ℂ` be holomorphic on `U`, and `h, g : ℂ → ℝ≥0∞` be measurable.
Then
$$\int_U g(\varphi(z))\, \|\varphi'(z)\|_e^2\, h(z)\,\mathrm{d}V(z)
  = \int_{\mathbb{C}} g(w)\, N_{\varphi, h}(w)\,\mathrm{d}V(w).$$ -/
theorem lintegral_comp_enorm_deriv_sq_mul_eq_nevanlinnaWeightCount {U : Set ℂ} (hU : IsOpen U)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ U) {h g : ℂ → ℝ≥0∞}
    (hh : Measurable h) (hg : Measurable g) :
    ∫⁻ z in U, g (φ z) * ‖deriv φ z‖ₑ ^ 2 * h z =
      ∫⁻ w, g w * nevanlinnaWeightCount U h φ w := by
  let φ₀ : ℂ → ℂ := U.indicator φ
  have hφ₀_meas : Measurable φ₀ := by
    classical
    have hm := hφ.continuousOn.measurable_piecewise (g := 0) continuousOn_const hU.measurableSet
    rwa [piecewise_eq_indicator] at hm
  let F : ℂ → ℝ≥0∞ := fun z ↦ g (φ₀ z) * h z
  have hF_meas : Measurable F := (hg.comp hφ₀_meas).mul hh
  let G : Set ℂ := {z : ℂ | deriv φ z ≠ 0}
  have hG_meas : MeasurableSet G := (measurable_deriv φ) (measurableSet_singleton 0).compl
  let U_reg : Set ℂ := U ∩ G
  have hU_reg_meas : MeasurableSet U_reg := hU.measurableSet.inter hG_meas
  have hcrit_zero : ∫⁻ z in U \ G, g (φ z) * ‖deriv φ z‖ₑ ^ 2 * h z = 0 := by
    refine (setLIntegral_congr_fun (hU.measurableSet.diff hG_meas) fun z hz ↦ ?_).trans
      lintegral_zero
    have hd0 : deriv φ z = 0 := not_not.mp hz.2
    simp [hd0]
  rw [← lintegral_inter_add_sdiff _ U hG_meas, hcrit_zero, add_zero]
  have hlhs_congr : ∫⁻ z in U_reg, g (φ z) * ‖deriv φ z‖ₑ ^ 2 * h z =
      ∫⁻ z in U_reg, ENNReal.ofReal (fderiv ℝ φ z).normDet * F z :=
    setLIntegral_congr_fun hU_reg_meas fun z hz ↦ by
      have hd : DifferentiableAt ℂ φ z := hφ.differentiableAt (hU.mem_nhds hz.1)
      rw [normDet_fderiv_real_eq_norm_deriv_sq hd, ← ofReal_norm,
        ENNReal.ofReal_pow (norm_nonneg _) 2]
      dsimp only [F, φ₀]
      rw [indicator_of_mem hz.1]; ring
  rw [hlhs_congr]
  have hd_real : ∀ z ∈ U_reg, DifferentiableAt ℝ φ z :=
    fun z hz ↦ (hφ.differentiableAt (hU.mem_nhds hz.1)).restrictScalars ℝ
  have hinj_real : ∀ z ∈ U_reg, Function.Injective (fderiv ℝ φ z) :=
    fun z hz ↦ injective_fderiv_real_of_deriv_ne_zero (hφ.differentiableAt (hU.mem_nhds hz.1)) hz.2
  have harea := TauCeti.lintegral_normDet_fderiv_mul_eq_lintegral_tsum_of_injective_fderiv
    hU_reg_meas hd_real hinj_real hF_meas
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at harea
  rw [harea]
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_image_critical_eq_zero hU hφ)] with w hw
  have hreg_eq : (∑' z : ↥(U_reg ∩ φ ⁻¹' {w}), F z) =
      ∑' z : ↥(U ∩ φ ⁻¹' {w}), F z := by
    refine tsum_congr_set_coe F ?_
    ext z
    simp only [U_reg, G, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨⟨hzU, _⟩, hφz⟩ ↦ ⟨hzU, hφz⟩,
      fun ⟨hzU, hφz⟩ ↦ ⟨⟨hzU, fun hd0 ↦ hw ⟨z, ⟨hzU, hd0⟩, hφz⟩⟩, hφz⟩⟩
  rw [hreg_eq]
  have hpull : ∀ z : ↥(U ∩ φ ⁻¹' {w}), F z = g w * h z := fun z ↦ by
    dsimp only [F, φ₀]
    rw [indicator_of_mem z.property.1, z.property.2]
  simp_rw [hpull, ENNReal.tsum_mul_left, nevanlinnaWeightCount_def]

/-- Unit-disc `Complex.diskAreaMeasure` specialization of the non-univalent holomorphic
change-of-variables formula: for any holomorphic self-map `φ` of
`Metric.ball (0 : ℂ) 1` and measurable `h, g : ℂ → ℝ≥0∞`,
$$\int_{\mathbb{D}} g(\varphi(z))\, \|\varphi'(z)\|_e^2\, h(z)\,\mathrm{d}A(z)
  = \int_{\mathbb{D}} g(w)\, N_{\varphi, h}(w)\,\mathrm{d}A(w).$$ -/
theorem lintegral_diskAreaMeasure_comp_enorm_deriv_sq_mul_eq {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {h g : ℂ → ℝ≥0∞} (hh : Measurable h) (hg : Measurable g) :
    ∫⁻ z, g (φ z) * ‖deriv φ z‖ₑ ^ 2 * h z ∂diskAreaMeasure =
      ∫⁻ w, g w * nevanlinnaWeightCount (ball (0 : ℂ) 1) h φ w ∂diskAreaMeasure := by
  rw [diskAreaMeasure_def, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [lintegral_comp_enorm_deriv_sq_mul_eq_nevanlinnaWeightCount isOpen_ball hφ hh hg]
  have hsupp : Function.support
      (fun w ↦ g w * nevanlinnaWeightCount (ball (0 : ℂ) 1) h φ w) ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    by_contra hnot
    have hnot_img : w ∉ φ '' ball (0 : ℂ) 1 := fun ⟨z, hz, hφz⟩ ↦ hnot (hφz ▸ hmaps hz)
    exact hw (by simp [hnot_img])
  exact (setLIntegral_eq_of_support_subset hsupp).symm

end NonUnivalentChangeOfVariables

/-! ### 2. Composition Operators on $D^2(\mathbb{D})$: Boundedness Criterion and Cowen's Formula -/

namespace DiskDirichletSpace

section BoundednessCriterion

private lemma deriv_comp_eq_derivBergman_mul (f : DiskDirichletSpace 2) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (f ∘ φ) z = f.derivBergman (φ z) * deriv φ z := by
  have hf_at : HasDerivAt f (f.derivBergman (φ z)) (φ z) :=
    f.deriv_eq_derivBergman (hmaps hz) ▸
      (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
  exact (hf_at.comp z (hφ.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv

/-- **Exact Dirichlet area-energy identity via `valenceCount`**.
For any `f : DiskDirichletSpace 2` and any holomorphic self-map `φ` of `Metric.ball (0 : ℂ) 1`,
$$\int_{\mathbb{D}} \|(f \circ \varphi)'(z)\|_e^2\,\mathrm{d}A(z)
  = \int_{\mathbb{D}} \|f'(w)\|_e^2\, n_\varphi(w)\,\mathrm{d}A(w).$$ -/
theorem lintegral_deriv_comp_sq_eq_valenceCount (f : DiskDirichletSpace 2) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ∫⁻ z, ‖deriv (f ∘ φ) z‖ₑ ^ 2 ∂diskAreaMeasure =
      ∫⁻ w, ‖f.derivBergman w‖ₑ ^ 2 * valenceCount φ w ∂diskAreaMeasure := by
  have hlhs : ∫⁻ z, ‖deriv (f ∘ φ) z‖ₑ ^ 2 ∂diskAreaMeasure =
      ∫⁻ z, ‖f.derivBergman (φ z)‖ₑ ^ 2 * ‖deriv φ z‖ₑ ^ 2 * 1 ∂diskAreaMeasure :=
    lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
      dsimp only
      rw [deriv_comp_eq_derivBergman_mul f hφ hmaps hz, eNorm_mul, mul_pow, mul_one])
  have hg_meas : Measurable (fun w : ℂ ↦ ‖f.derivBergman w‖ₑ ^ 2) := by
    classical
    have hm := f.derivBergman.continuousOn.measurable_piecewise (g := 0) continuousOn_const
      isOpen_ball.measurableSet
    have heq : (f.derivBergman : ℂ → ℂ) = (ball (0 : ℂ) 1).indicator f.derivBergman := by
      ext w; by_cases hw : w ∈ ball (0 : ℂ) 1
      · simp [hw]
      · simp [hw, f.derivBergman.apply_of_notMem hw]
    rw [piecewise_eq_indicator, ← heq] at hm
    exact hm.eNorm.pow_const 2
  rw [hlhs]
  simp_rw [valenceCount_def]
  exact lintegral_diskAreaMeasure_comp_enorm_deriv_sq_mul_eq hφ hmaps
    (measurable_const : Measurable (1 : ℂ → ℝ≥0∞)) hg_meas

/-- **Carleson-type characterization of bounded composition operators on $D^2(\mathbb{D})$**.
Let `φ` be a holomorphic self-map of `Metric.ball (0 : ℂ) 1`. There exists a bounded linear
operator `T : DiskDirichletSpace 2 →L[ℂ] DiskDirichletSpace 2` acting by precomposition
`T f z = f (φ z)` on `Metric.ball (0 : ℂ) 1` if and only if there exists a constant `C : ℝ≥0` such
that for every `f : DiskDirichletSpace 2` with `‖f‖ ≤ 1`,
$$\int_{\mathbb{D}} \|f'(w)\|_e^2\, n_\varphi(w)\,\mathrm{d}A(w) \le C.$$ -/
theorem exists_compOp_iff_bddAbove_valenceIntegral {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    (∃ T : DiskDirichletSpace 2 →L[ℂ] DiskDirichletSpace 2,
      ∀ (f : DiskDirichletSpace 2) ⦃z : ℂ⦄, z ∈ ball (0 : ℂ) 1 → T f z = f (φ z)) ↔
      ∃ C : ℝ≥0, ∀ f : DiskDirichletSpace 2, ‖f‖ ≤ 1 →
        ∫⁻ w, ‖f.derivBergman w‖ₑ ^ 2 * valenceCount φ w ∂diskAreaMeasure ≤ (C : ℝ≥0∞) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, hT⟩
    refine ⟨Real.toNNReal (‖T‖ ^ 2), fun f hf1 ↦ ?_⟩
    have hTf_eq : EqOn (T f) (f ∘ φ) (ball (0 : ℂ) 1) := fun z hz ↦ hT f hz
    have hderiv_eq : EqOn (deriv (T f)) (deriv (f ∘ φ)) (ball (0 : ℂ) 1) := fun z hz ↦
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hTf_eq).deriv_eq
    have hlint_eq : ∫⁻ w, ‖f.derivBergman w‖ₑ ^ 2 * valenceCount φ w ∂diskAreaMeasure =
        ∫⁻ z, ‖(T f).derivBergman z‖ₑ ^ 2 ∂diskAreaMeasure := by
      rw [← lintegral_deriv_comp_sq_eq_valenceCount f hφ hmaps]
      refine lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
      dsimp only; rw [← hderiv_eq hz, (T f).deriv_eq_derivBergman hz]
    rw [hlint_eq]
    have hint := (T f).derivBergman.integrable_norm_rpow
    have hlint_real : ∫⁻ z, ‖(T f).derivBergman z‖ₑ ^ 2 ∂diskAreaMeasure =
        ENNReal.ofReal (‖(T f).derivBergman‖ ^ (2 : ℝ)) := by
      rw [DiskBergmanSpace.norm_rpow_eq_integral,
        ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun z ↦ ?_
      rw [← ofReal_norm, Real.rpow_two, ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [hlint_real, Real.rpow_two, ENNReal.ofReal, ENNReal.coe_le_coe]
    refine Real.toNNReal_le_toNNReal ?_
    have h1 : ‖(T f).derivBergman‖ ≤ ‖T f‖ := (T f).norm_derivBergman_le
    have h2 : ‖T f‖ ≤ ‖T‖ := (T.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg T) hf1)
    exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
  · rintro ⟨C, hC⟩
    have hmemLp : ∀ f : DiskDirichletSpace 2,
        MemLp (deriv (f ∘ φ)) (ENNReal.ofReal 2) diskAreaMeasure := fun f ↦ by
      have hdf_meas : AEStronglyMeasurable (deriv (f ∘ φ)) diskAreaMeasure :=
        aestronglyMeasurable_diskAreaMeasure_of_continuousOn
          (((f.differentiableOn.comp hφ hmaps).analyticOnNhd isOpen_ball).deriv.continuousOn)
      rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofReal_ne_top hdf_meas,
        ENNReal.toReal_ofReal zero_le_two]
      have hpow2 : ∫⁻ z, ‖deriv (f ∘ φ) z‖ₑ ^ (2 : ℝ) ∂diskAreaMeasure =
          ∫⁻ z, ‖deriv (f ∘ φ) z‖ₑ ^ 2 ∂diskAreaMeasure :=
        lintegral_congr fun z ↦ by norm_cast
      rw [hpow2, lintegral_deriv_comp_sq_eq_valenceCount f hφ hmaps]
      by_cases hf0 : f = 0
      · subst hf0; simp
      · have hfn_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
        let g : DiskDirichletSpace 2 := (‖f‖⁻¹ : ℝ) • f
        have hg1 : ‖g‖ ≤ 1 := by
          dsimp only [g]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfn_pos.le),
            inv_mul_cancel₀ hfn_pos.ne']
        have hscale : ∫⁻ w, ‖f.derivBergman w‖ₑ ^ 2 * valenceCount φ w ∂diskAreaMeasure =
            ENNReal.ofReal (‖f‖ ^ 2) *
              ∫⁻ w, ‖g.derivBergman w‖ₑ ^ 2 * valenceCount φ w ∂diskAreaMeasure := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun w ↦ ?_
          have hgw : f.derivBergman w = (‖f‖ : ℂ) * g.derivBergman w := by
            dsimp only [g]
            rw [derivBergman_real_smul, DiskBergmanSpace.real_smul_apply, ← mul_assoc,
              ← Complex.ofReal_mul, mul_inv_cancel₀ hfn_pos.ne', Complex.ofReal_one, one_mul]
          rw [hgw, eNorm_mul, mul_pow, ← ofReal_norm, Complex.norm_of_nonneg hfn_pos.le,
            ← ENNReal.ofReal_pow hfn_pos.le 2, mul_assoc]
        rw [hscale]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hC g hg1).trans_lt ENNReal.coe_lt_top)
    have hφ0_mem : φ 0 ∈ ball (0 : ℂ) 1 := hmaps (mem_ball_self zero_lt_one)
    let M₀ : ℝ := 1 + (1 - ‖φ 0‖ ^ 2) ^ (-(2 / (2 : ℝ)))
    have hM₀_pos : 0 < M₀ := by
      dsimp only [M₀]
      have : 0 < 1 - ‖φ 0‖ ^ 2 := by nlinarith [norm_nonneg (φ 0), mem_ball_zero_iff.mp hφ0_mem]
      positivity
    let B_op : ℝ := Real.sqrt (M₀ ^ 2 + (C : ℝ))
    have hB_nn : 0 ≤ B_op := Real.sqrt_nonneg _
    refine ⟨LinearMap.mkContinuous
      { toFun := fun f ↦ mkOfDifferentiableOn 2 (f ∘ φ)
          (f.differentiableOn.comp hφ hmaps) (hmemLp f)
        map_add' := fun f₁ f₂ ↦ ext fun z hz ↦ by simp [hz]
        map_smul' := fun c f ↦ ext fun z hz ↦ by simp [hz] }
      B_op (fun f ↦ ?_), fun f z hz ↦
        mkOfDifferentiableOn_apply_of_mem 2 (f ∘ φ) (f.differentiableOn.comp hφ hmaps)
          (hmemLp f) hz⟩
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hf0 : f = 0
    · subst hf0
      have hz_eq : mkOfDifferentiableOn 2 ((0 : DiskDirichletSpace 2) ∘ φ)
          ((0 : DiskDirichletSpace 2).differentiableOn.comp hφ hmaps) (hmemLp 0) = 0 := by
        ext z hz; simp [hz]
      rw [hz_eq, norm_zero, mul_zero]
    · have hfn_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      let h_elt : DiskDirichletSpace 2 := mkOfDifferentiableOn 2 (f ∘ φ)
        (f.differentiableOn.comp hφ hmaps) (hmemLp f)
      have hh0_le : ‖h_elt 0‖ ^ 2 ≤ M₀ ^ 2 * ‖f‖ ^ 2 := by
        have h1 : h_elt 0 = f (φ 0) :=
          mkOfDifferentiableOn_apply_of_mem 2 _ _ _ (mem_ball_self zero_lt_one)
        rw [h1, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_eval_le hφ0_mem) 2
      have hhd_le : ‖h_elt.derivBergman‖ ^ 2 ≤ (C : ℝ) * ‖f‖ ^ 2 := by
        let g : DiskDirichletSpace 2 := (‖f‖⁻¹ : ℝ) • f
        have hg1 : ‖g‖ ≤ 1 := by
          dsimp only [g]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfn_pos.le),
            inv_mul_cancel₀ hfn_pos.ne']
        have hlint_h : ENNReal.ofReal (‖h_elt.derivBergman‖ ^ (2 : ℝ)) =
            ENNReal.ofReal (‖f‖ ^ 2) *
              ∫⁻ w, ‖g.derivBergman w‖ₑ ^ 2 * valenceCount φ w ∂diskAreaMeasure := by
          rw [DiskBergmanSpace.norm_rpow_eq_integral,
            ofReal_integral_eq_lintegral_ofReal h_elt.derivBergman.integrable_norm_rpow
              (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
          have hc1 : ∫⁻ z, ENNReal.ofReal (‖h_elt.derivBergman z‖ ^ (2 : ℝ)) ∂diskAreaMeasure =
              ∫⁻ z, ‖deriv (f ∘ φ) z‖ₑ ^ 2 ∂diskAreaMeasure :=
            lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
              dsimp only [h_elt]
              rw [derivBergman_mkOfDifferentiableOn,
                DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz,
                Real.rpow_two, ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm])
          rw [hc1, lintegral_deriv_comp_sq_eq_valenceCount f hφ hmaps,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun w ↦ ?_
          have hgw : f.derivBergman w = (‖f‖ : ℂ) * g.derivBergman w := by
            dsimp only [g]
            rw [derivBergman_real_smul, DiskBergmanSpace.real_smul_apply, ← mul_assoc,
              ← Complex.ofReal_mul, mul_inv_cancel₀ hfn_pos.ne', Complex.ofReal_one, one_mul]
          rw [hgw, eNorm_mul, mul_pow, ← ofReal_norm, Complex.norm_of_nonneg hfn_pos.le,
            ← ENNReal.ofReal_pow hfn_pos.le 2, mul_assoc]
        have hle_enn : ENNReal.ofReal (‖h_elt.derivBergman‖ ^ (2 : ℝ)) ≤
            ENNReal.ofReal ((C : ℝ) * ‖f‖ ^ 2) := by
          rw [hlint_h, mul_comm (C : ℝ), ENNReal.ofReal_mul (sq_nonneg ‖f‖),
            ENNReal.ofReal_coe_nnreal]
          exact mul_le_mul_of_nonneg_left (hC g hg1) zero_le
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
        rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
          ENNReal.toReal_ofReal (mul_nonneg C.coe_nonneg (sq_nonneg _)), Real.rpow_two] at hto
      have hsq_sum : ‖h_elt‖ ^ 2 ≤ (B_op * ‖f‖) ^ 2 := by
        have hn := h_elt.norm_rpow_eq
        simp only [Real.rpow_two] at hn
        rw [hn, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ M₀ ^ 2 + (C : ℝ))]
        linarith
      exact le_of_sq_le_sq hsq_sum (mul_nonneg hB_nn (norm_nonneg f))

end BoundednessCriterion

/-! ### 3. Univalent Composition Operators and Cowen's Exact Möbius Norm Formula on $D^2$ -/

section UnivalentAndMoebius

/-- Cowen's sharp operator-norm quantity for univalent / Möbius composition operators on
`DiskDirichletSpace 2`:
$$\mathrm{univalentCompNorm}(w)
  = \sqrt{\frac{L + 2 + \sqrt{L (L + 4)}}{2}}, \qquad L = \log\frac{1}{1 - \|w\|^2}.$$ -/
def univalentCompNorm (w : ℂ) : ℝ :=
  let L := Real.log (1 / (1 - ‖w‖ ^ 2))
  Real.sqrt ((L + 2 + Real.sqrt (L * (L + 4))) / 2)

/-- Definitional expansion of `DiskDirichletSpace.univalentCompNorm`. -/
theorem univalentCompNorm_def (w : ℂ) :
    univalentCompNorm w =
      Real.sqrt ((Real.log (1 / (1 - ‖w‖ ^ 2)) + 2 +
        Real.sqrt (Real.log (1 / (1 - ‖w‖ ^ 2)) * (Real.log (1 / (1 - ‖w‖ ^ 2)) + 4))) / 2) :=
  rfl

/-- At `w = 0`, `univalentCompNorm 0 = 1`. -/
@[simp, grind =]
theorem univalentCompNorm_zero : univalentCompNorm 0 = 1 := by
  rw [univalentCompNorm_def]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    div_one, Real.log_one, zero_add, zero_mul, Real.sqrt_zero, add_zero]
  norm_num

private lemma quadratic_opt_le {L x y : ℝ} (hL : 0 ≤ L) :
    (x + Real.sqrt L * y) ^ 2 + y ^ 2 ≤
      ((L + 2 + Real.sqrt (L * (L + 4))) / 2) * (x ^ 2 + y ^ 2) := by
  set S := Real.sqrt (L * (L + 4))
  have hS_sq : S ^ 2 = L * (L + 4) := Real.sq_sqrt (by positivity)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hL_sq : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL
  have hSL_ge : L ≤ S := by
    have : L ^ 2 ≤ S ^ 2 := by rw [hS_sq]; nlinarith
    exact le_of_sq_le_sq this hS_nn
  let u := Real.sqrt ((S + L) / 2)
  let v := Real.sqrt ((S - L) / 2)
  have hu_sq : u ^ 2 = (S + L) / 2 := Real.sq_sqrt (by linarith)
  have hv_sq : v ^ 2 = (S - L) / 2 := Real.sq_sqrt (by linarith)
  have huv : u * v = Real.sqrt L := by
    dsimp only [u, v]
    rw [← Real.sqrt_mul (by linarith : 0 ≤ (S + L) / 2)]
    congr 1
    calc ((S + L) / 2) * ((S - L) / 2) = (S ^ 2 - L ^ 2) / 4 := by ring
      _ = (L * (L + 4) - L ^ 2) / 4 := by rw [hS_sq]
      _ = L := by ring
  have hid : ((L + 2 + S) / 2) * (x ^ 2 + y ^ 2) - ((x + Real.sqrt L * y) ^ 2 + y ^ 2) =
      (u * x - v * y) ^ 2 := by
    calc ((L + 2 + S) / 2) * (x ^ 2 + y ^ 2) - ((x + Real.sqrt L * y) ^ 2 + y ^ 2)
        = ((S + L) / 2) * x ^ 2 - 2 * Real.sqrt L * x * y +
            (((S - L) / 2 + L) - Real.sqrt L ^ 2) * y ^ 2 := by ring
      _ = u ^ 2 * x ^ 2 - 2 * (u * v) * x * y + v ^ 2 * y ^ 2 := by
          rw [hu_sq, hv_sq, huv, hL_sq]; ring
      _ = (u * x - v * y) ^ 2 := by ring
  have hnn : 0 ≤ (u * x - v * y) ^ 2 := sq_nonneg _
  linarith

private lemma one_sub_star_mul_mem_slitPlane {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : 1 - star w * z ∈ slitPlane := by
  refine Or.inl ?_
  have hmul : ‖star w * z‖ < 1 := by
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg w, norm_nonneg z, mem_ball_zero_iff.mp hw, mem_ball_zero_iff.mp hz]
  have hre := Complex.re_le_norm (star w * z)
  simp only [sub_re, one_re]; linarith

/-- Reproducing identity for $D_0^2(\mathbb{D})$ via Cauchy's integral formula on concentric
circles: for every `f : DiskDirichletSpace 2` and `w ∈ Metric.ball (0 : ℂ) 1`,
$$\int_{\mathbb{D}} \overline{\bar w (1 - \bar w z)^{-1}}\, f'(z)\,\mathrm{d}A(z) = f(w) - f(0).$$
-/
theorem integral_star_logKernelDeriv_mul_derivBergman (f : DiskDirichletSpace 2)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∫ z, star (star w * (1 - star w * z)⁻¹) * f.derivBergman z ∂diskAreaMeasure =
      f w - f 0 := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
  let K : ℂ → ℂ := fun z ↦ star w * (1 - star w * z)⁻¹
  let g : DiskBergmanSpace 2 := f.derivBergman
  have hK_cont : ContinuousOn K (ball (0 : ℂ) 1) := fun z hz ↦
    continuousWithinAt_const.mul ((continuousWithinAt_const.sub
      (continuousWithinAt_const.mul continuousWithinAt_id)).inv₀
      (slitPlane_ne_zero (one_sub_star_mul_mem_slitPlane hw hz)))
  have hK_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖K z‖ ≤ ‖w‖ / (1 - ‖w‖) := fun z hz ↦ by
    have hlo : 1 - ‖w‖ ≤ ‖1 - star w * z‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (star w * z)
      have h2 : ‖star w * z‖ ≤ ‖w‖ := by
        rw [norm_mul, norm_star]
        exact mul_le_of_le_one_right (norm_nonneg w) (mem_ball_zero_iff.mp hz).le
      simp only [norm_one] at h1; linarith
    dsimp only [K]
    rw [norm_mul, norm_star, norm_inv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (norm_nonneg w) h1w hlo
  have hg_int1 : Integrable (g : ℂ → ℂ) diskAreaMeasure :=
    g.memLp.integrable (by norm_num)
  have hprod_int : Integrable (fun z ↦ star (K z) * g z) diskAreaMeasure := by
    refine (hg_int1.norm.const_mul (‖w‖ / (1 - ‖w‖))).mono'
      ((aestronglyMeasurable_diskAreaMeasure_of_continuousOn
        (continuous_star.comp_continuousOn hK_cont)).mul g.memLp.aestronglyMeasurable) ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right (hK_bound z hz) (norm_nonneg _)
  rw [integral_diskAreaMeasure_eq_integral_circleAverage hprod_int]
  have hcircle : ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.circleAverage (fun z ↦ star (K z) * g z) 0 t = w * g (((t ^ 2 : ℝ) : ℂ) * w) := by
    intro t ⟨ht0, ht1⟩
    let c_t : ℂ := ((t ^ 2 : ℝ) : ℂ) * w
    have hct_ball : c_t ∈ ball (0 : ℂ) t := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (sq_nonneg t)]
      calc t ^ 2 * ‖w‖ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hw_lt.le (sq_nonneg t)
        _ < t := by nlinarith
    have hdiff_cl : DiffContOnCl ℂ (fun z ↦ w * g z) (ball (0 : ℂ) t) :=
      ⟨(differentiableOn_const w).mul (g.differentiableOn.mono (ball_subset_ball ht1.le)),
        continuousOn_const.mul (g.continuousOn.mono
          (closure_ball_subset_closedBall.trans (closedBall_subset_ball ht1)))⟩
    have hcauchy := hdiff_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hct_ball
    rw [← hcauchy, circleIntegral, Real.circleAverage_def]
    simp only [deriv_circleMap, circleMap_zero]
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set z : ℂ := (t : ℂ) * exp ((θ : ℂ) * I)
    have hzn : ‖z‖ = t := by
      rw [norm_mul, Complex.norm_of_nonneg ht0.le, norm_exp_ofReal_mul_I, mul_one]
    have hz_conj : z * star z = ((t ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.conj_mul', hzn]; norm_cast
    have hz_sub_ne : z - c_t ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have : ‖c_t‖ = t := h ▸ hzn
      exact (mem_ball_zero_iff.mp hct_ball).ne this
    have hK_eq : star (K z) = w * z * (z - c_t)⁻¹ := by
      dsimp only [K, c_t]
      rw [star_mul', star_star, star_inv₀, star_sub, star_one, star_mul', star_star]
      have h1 : (1 - w * star z) * z = z - ((t ^ 2 : ℝ) : ℂ) * w := by
        calc (1 - w * star z) * z = z - w * (z * star z) := by ring
          _ = z - ((t ^ 2 : ℝ) : ℂ) * w := by rw [hz_conj]; ring
      have h1_ne : 1 - w * star z ≠ 0 := fun h0 ↦
        hz_sub_ne (by dsimp [c_t]; rw [← h1, h0, zero_mul])
      have hsub_ne' : z - ((t ^ 2 : ℝ) : ℂ) * w ≠ 0 := hz_sub_ne
      apply mul_right_cancel₀ hsub_ne'
      rw [mul_assoc (w * z), inv_mul_cancel₀ hsub_ne', mul_one, ← h1]
      field_simp [h1_ne]
    rw [Complex.real_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hK_eq]
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    push_cast
    field_simp [hpi_ne, Complex.I_ne_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hcircle t ht],
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have htw_ball : ∀ t ∈ Icc (0 : ℝ) 1, ((t ^ 2 : ℝ) : ℂ) * w ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (sq_nonneg t)]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht2).trans_lt hw_lt
  have hderiv_ftc : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (((s ^ 2 : ℝ) : ℂ) * w))
        ((2 * t) • (w * g (((t ^ 2 : ℝ) : ℂ) * w))) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hsq_d : HasDerivAt (fun s : ℝ ↦ (((s ^ 2 : ℝ) : ℂ) * w)) (((2 * t : ℝ) : ℂ) * w) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 : ℝ)) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have h2 := (Complex.ofRealCLM.hasFDerivAt.comp t h1.hasFDerivAt).hasDerivAt
      simpa [mul_assoc] using h2.mul_const w
    have hf_d : HasDerivAt f (g (((t ^ 2 : ℝ) : ℂ) * w)) (((t ^ 2 : ℝ) : ℂ) * w) :=
      f.deriv_eq_derivBergman (htw_ball t ht) ▸
        (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (htw_ball t ht))).hasDerivAt
    have hcomp := ((hf_d.hasFDerivAt.restrictScalars ℝ).comp t hsq_d.hasFDerivAt).hasDerivAt
    have hval : ((ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ (g (((t ^ 2 : ℝ) : ℂ) * w)))).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (((2 * t : ℝ) : ℂ) * w))) 1 =
        (2 * t) • (w * g (((t ^ 2 : ℝ) : ℂ) * w)) := by
      rw [Complex.real_smul]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      push_cast; ring
    rw [hval] at hcomp
    exact hcomp
  have hcont_ftc : ContinuousOn
      (fun t : ℝ ↦ (2 * t) • (w * g (((t ^ 2 : ℝ) : ℂ) * w))) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (continuous_const.mul continuous_id).continuousOn.smul
      (continuousOn_const.mul (g.continuousOn.comp
        ((Complex.continuous_ofReal.comp (continuous_pow 2)).mul continuous_const).continuousOn
        htw_ball))
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ftc hcont_ftc.intervalIntegrable
  simpa using hftc

/-- Holomorphicity on `Metric.ball (0 : ℂ) 1` of the logarithmic reproducing kernel
`z ↦ -Complex.log (1 - star w * z)` for `w ∈ Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_logKernelFun {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun z ↦ -Complex.log (1 - star w * z)) (ball (0 : ℂ) 1) := fun _ hz ↦
  (((differentiableAt_const 1).sub
    ((differentiableAt_const (star w)).mul differentiableAt_id)).clog
    (one_sub_star_mul_mem_slitPlane hw hz)).neg.differentiableWithinAt

private lemma hasDerivAt_logKernelFun {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun u ↦ -Complex.log (1 - star w * u))
      (star w * (1 - star w * z)⁻¹) z := by
  have hlin : HasDerivAt (fun u : ℂ ↦ 1 - star w * u) (-star w) z := by
    simpa using ((hasDerivAt_id z).const_mul (star w)).const_sub 1
  have hlog := (Complex.hasDerivAt_log (one_sub_star_mul_mem_slitPlane hw hz)).comp z hlin
  have hneg : HasDerivAt (fun u ↦ -Complex.log (1 - star w * u))
      (-((1 - star w * z)⁻¹ * -star w)) z := hlog.neg
  exact hneg.congr_deriv (by ring)

/-- $L^2(\mathbb{D})$-membership of the derivative of `z ↦ -Complex.log (1 - star w * z)` for
`w ∈ Metric.ball (0 : ℂ) 1`. -/
theorem memLp_deriv_logKernelFun {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    MemLp (deriv (fun z ↦ -Complex.log (1 - star w * z))) (ENNReal.ofReal 2) diskAreaMeasure := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
  have hderiv_eq : ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun u ↦ -Complex.log (1 - star w * u)) z = star w * (1 - star w * z)⁻¹ :=
    fun z hz ↦ (hasDerivAt_logKernelFun hw hz).deriv
  have hcont : ContinuousOn (deriv (fun u ↦ -Complex.log (1 - star w * u))) (ball (0 : ℂ) 1) :=
    ((differentiableOn_logKernelFun hw).analyticOnNhd isOpen_ball).deriv.continuousOn
  refine MemLp.of_bound (aestronglyMeasurable_diskAreaMeasure_of_continuousOn hcont)
    (‖w‖ / (1 - ‖w‖)) ?_
  filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
  rw [hderiv_eq z hz, norm_mul, norm_star, norm_inv, ← div_eq_mul_inv]
  have hlo : 1 - ‖w‖ ≤ ‖1 - star w * z‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (star w * z)
    have h2 : ‖star w * z‖ ≤ ‖w‖ := by
      rw [norm_mul, norm_star]
      exact mul_le_of_le_one_right (norm_nonneg w) (mem_ball_zero_iff.mp hz).le
    simp only [norm_one] at h1; linarith
  exact div_le_div_of_nonneg_left (norm_nonneg w) h1w hlo

/-- The logarithmic reproducing kernel $k_w(z) = -\log(1 - \bar w z)$ in `DiskDirichletSpace 2`
for `w ∈ Metric.ball (0 : ℂ) 1`. -/
def logKernel {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : DiskDirichletSpace 2 :=
  mkOfDifferentiableOn 2 (fun z ↦ -Complex.log (1 - star w * z))
    (differentiableOn_logKernelFun hw) (memLp_deriv_logKernelFun hw)

/-- Definitional expansion of `DiskDirichletSpace.logKernel`. -/
theorem logKernel_def {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (z : ℂ) :
    logKernel hw z = (ball (0 : ℂ) 1).indicator (fun u ↦ -Complex.log (1 - star w * u)) z :=
  rfl

@[simp, grind =]
theorem logKernel_apply_of_mem {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    logKernel hw z = -Complex.log (1 - star w * z) :=
  mkOfDifferentiableOn_apply_of_mem 2 _ _ _ hz

/-- Outside `ball 0 1`, `logKernel hw` vanishes. -/
@[grind =]
theorem logKernel_apply_of_notMem {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    logKernel hw z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem 2 _ _ _ hz

/-- `logKernel hw` vanishes at the origin. -/
@[grind =]
theorem logKernel_apply_zero {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    logKernel hw 0 = 0 := by
  rw [logKernel_apply_of_mem hw (mem_ball_self zero_lt_one)]
  simp

/-- Diagonal evaluation `logKernel hw w = Real.log (1 / (1 - ‖w‖ ^ 2))`. -/
theorem logKernel_apply_self {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    logKernel hw w = ((Real.log (1 / (1 - ‖w‖ ^ 2)) : ℝ) : ℂ) := by
  have h1w2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]
  rw [logKernel_apply_of_mem hw hw,
    show 1 - star w * w = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.star_def, mul_comm, Complex.mul_conj']; push_cast; ring,
    ← Complex.ofReal_log h1w2.le, one_div, Real.log_inv]
  push_cast; ring

/-- Exact squared $A^2$-norm of the derivative of `logKernel hw`:
`‖(logKernel hw).derivBergman‖ ^ 2 = Real.log (1 / (1 - ‖w‖ ^ 2))`. -/
theorem norm_derivBergman_logKernel_sq {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖(logKernel hw).derivBergman‖ ^ 2 = Real.log (1 / (1 - ‖w‖ ^ 2)) := by
  have hrep := integral_star_logKernelDeriv_mul_derivBergman (logKernel hw) hw
  rw [logKernel_apply_self hw, logKernel_apply_zero hw, sub_zero] at hrep
  have hderiv_ae : ∀ z ∈ ball (0 : ℂ) 1,
      (logKernel hw).derivBergman z = star w * (1 - star w * z)⁻¹ := fun z hz ↦ by
    rw [← (logKernel hw).deriv_eq_derivBergman hz]
    have heq : EqOn (logKernel hw : ℂ → ℂ) (fun u ↦ -Complex.log (1 - star w * u))
        (ball (0 : ℂ) 1) := fun _ hu ↦ logKernel_apply_of_mem hw hu
    rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq).deriv_eq,
      (hasDerivAt_logKernelFun hw hz).deriv]
  have hint_eq : ∫ z, star (star w * (1 - star w * z)⁻¹) * (logKernel hw).derivBergman z
        ∂diskAreaMeasure =
      (((∫ z, ‖(logKernel hw).derivBergman z‖ ^ 2 ∂diskAreaMeasure) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    dsimp only
    rw [← hderiv_ae z hz, Complex.star_def, Complex.conj_mul']; norm_cast
  rw [hint_eq] at hrep
  have hre := Complex.ofReal_injective hrep
  rw [← Real.rpow_two, DiskBergmanSpace.norm_rpow_eq_integral]
  simpa only [Real.rpow_two] using hre

/-- Sharp Hilbert-space evaluation bound for `f w - f 0` in `DiskDirichletSpace 2`:
`‖f w - f 0‖ ≤ Real.sqrt (Real.log (1 / (1 - ‖w‖ ^ 2))) * ‖f.derivBergman‖` for all
`w ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_sub_apply_zero_le_sqrt_log (f : DiskDirichletSpace 2) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    ‖f w - f 0‖ ≤ Real.sqrt (Real.log (1 / (1 - ‖w‖ ^ 2))) * ‖f.derivBergman‖ := by
  have hderiv_ae : ∀ z ∈ ball (0 : ℂ) 1,
      (logKernel hw).derivBergman z = star w * (1 - star w * z)⁻¹ := fun z hz ↦ by
    rw [← (logKernel hw).deriv_eq_derivBergman hz]
    have heq : EqOn (logKernel hw : ℂ → ℂ) (fun u ↦ -Complex.log (1 - star w * u))
        (ball (0 : ℂ) 1) := fun _ hu ↦ logKernel_apply_of_mem hw hu
    rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq).deriv_eq,
      (hasDerivAt_logKernelFun hw hz).deriv]
  have hrep := integral_star_logKernelDeriv_mul_derivBergman f hw
  have hcongr : ∫ z, star (star w * (1 - star w * z)⁻¹) * f.derivBergman z ∂diskAreaMeasure =
      ∫ z, star ((logKernel hw).derivBergman z) * f.derivBergman z ∂diskAreaMeasure :=
    integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
      dsimp only; rw [hderiv_ae z hz])
  rw [hcongr] at hrep
  -- Apply `integral_mul_norm_le_Lp_mul_Lq` (`Real.HolderConjugate.two_two`):
  have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
    Real.HolderConjugate.two_two (logKernel hw).derivBergman.memLp f.derivBergman.memLp
  rw [← DiskBergmanSpace.norm_rpow_eq_integral, ← DiskBergmanSpace.norm_rpow_eq_integral,
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)] at hcs
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_one_div_cancel, Real.rpow_one]
    at hcs
  have hnorm_k : ‖(logKernel hw).derivBergman‖ = Real.sqrt (Real.log (1 / (1 - ‖w‖ ^ 2))) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_derivBergman_logKernel_sq hw]
  rw [hnorm_k] at hcs
  calc ‖f w - f 0‖
      = ‖∫ z, star ((logKernel hw).derivBergman z) * f.derivBergman z ∂diskAreaMeasure‖ := by
        rw [hrep]
    _ ≤ ∫ z, ‖star ((logKernel hw).derivBergman z) * f.derivBergman z‖ ∂diskAreaMeasure :=
        norm_integral_le_integral_norm _
    _ = ∫ z, ‖(logKernel hw).derivBergman z‖ * ‖f.derivBergman z‖ ∂diskAreaMeasure := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only; rw [norm_mul, norm_star]
    _ ≤ Real.sqrt (Real.log (1 / (1 - ‖w‖ ^ 2))) * ‖f.derivBergman‖ := hcs

/-- For any `f : DiskDirichletSpace 2` and any univalent (`InjOn`) holomorphic self-map `φ` of
`Metric.ball (0 : ℂ) 1`, `deriv (f ∘ φ)` belongs to `MemLp · (ENNReal.ofReal 2) diskAreaMeasure`. -/
theorem memLp_deriv_comp_of_injOn (f : DiskDirichletSpace 2) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hinj : InjOn φ (ball (0 : ℂ) 1)) :
    MemLp (deriv (f ∘ φ)) (ENNReal.ofReal 2) diskAreaMeasure := by
  have hint_sq : Integrable (fun z ↦ ‖deriv (f ∘ φ) z‖ ^ 2) diskAreaMeasure :=
    (integrable_norm_rpow_mul_norm_deriv_sq_of_injOn (p := 2) hφ hmaps hinj
      f.derivBergman.integrable_norm_rpow).congr (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
        dsimp only
        rw [deriv_comp_eq_derivBergman_mul f hφ hmaps hz, norm_mul, mul_pow, Real.rpow_two])
  have hmeas := aestronglyMeasurable_diskAreaMeasure_of_continuousOn
    (((f.differentiableOn.comp hφ hmaps).analyticOnNhd isOpen_ball).deriv.continuousOn)
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal zero_le_two]
  have hle : ∫⁻ z, ‖deriv (f ∘ φ) z‖ₑ ^ (2 : ℝ) ∂diskAreaMeasure ≤
      ∫⁻ z, ‖‖deriv (f ∘ φ) z‖ ^ 2‖ₑ ∂diskAreaMeasure :=
    lintegral_mono fun z ↦ by
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  exact hle.trans_lt hint_sq.2

private lemma norm_derivBergman_comp_le_of_injOn (f : DiskDirichletSpace 2) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hinj : InjOn φ (ball (0 : ℂ) 1)) :
    ‖(mkOfDifferentiableOn 2 (f ∘ φ) (f.differentiableOn.comp hφ hmaps)
        (memLp_deriv_comp_of_injOn f hφ hmaps hinj)).derivBergman‖ ^ 2 ≤
      ‖f.derivBergman‖ ^ 2 := by
  let g_b := (mkOfDifferentiableOn 2 (f ∘ φ) (f.differentiableOn.comp hφ hmaps)
    (memLp_deriv_comp_of_injOn f hφ hmaps hinj)).derivBergman
  have h1 : ‖g_b‖ ^ 2 =
      ∫ z, ‖f.derivBergman (φ z)‖ ^ (2 : ℝ) * ‖deriv φ z‖ ^ 2 ∂diskAreaMeasure := by
    rw [← Real.rpow_two, DiskBergmanSpace.norm_rpow_eq_integral]
    exact integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
      dsimp only [g_b]
      rw [derivBergman_mkOfDifferentiableOn,
        DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz,
        deriv_comp_eq_derivBergman_mul f hφ hmaps hz, norm_mul,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Real.rpow_two ‖deriv φ z‖])
  rw [h1, ← Real.rpow_two ‖f.derivBergman‖, DiskBergmanSpace.norm_rpow_eq_integral]
  exact integral_norm_rpow_mul_norm_deriv_sq_le_of_injOn hφ hmaps hinj
    f.derivBergman.integrable_norm_rpow

/-- Bounded composition operator `C_φ f = f ∘ φ` on `DiskDirichletSpace 2` induced by a univalent
(`InjOn`) holomorphic self-map `φ` of `Metric.ball (0 : ℂ) 1`. -/
def compOpOfInjOn {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hinj : InjOn φ (ball (0 : ℂ) 1)) :
    DiskDirichletSpace 2 →L[ℂ] DiskDirichletSpace 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfDifferentiableOn 2 (f ∘ φ)
        (f.differentiableOn.comp hφ hmaps) (memLp_deriv_comp_of_injOn f hφ hmaps hinj)
      map_add' := fun f₁ f₂ ↦ ext fun z hz ↦ by simp [hz]
      map_smul' := fun c f ↦ ext fun z hz ↦ by simp [hz] }
    (univalentCompNorm (φ 0))
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hw : φ 0 ∈ ball (0 : ℂ) 1 := hmaps (mem_ball_self zero_lt_one)
      have h1w2 : 0 < 1 - ‖φ 0‖ ^ 2 := by nlinarith [norm_nonneg (φ 0), mem_ball_zero_iff.mp hw]
      let L : ℝ := Real.log (1 / (1 - ‖φ 0‖ ^ 2))
      have hL_nn : 0 ≤ L :=
        Real.log_nonneg ((one_le_div h1w2).mpr (by nlinarith [norm_nonneg (φ 0)]))
      let g_elt : DiskDirichletSpace 2 := mkOfDifferentiableOn 2 (f ∘ φ)
        (f.differentiableOn.comp hφ hmaps) (memLp_deriv_comp_of_injOn f hφ hmaps hinj)
      have hg0_le : ‖g_elt 0‖ ≤ ‖f 0‖ + Real.sqrt L * ‖f.derivBergman‖ := by
        rw [show g_elt 0 = f (φ 0) from
          mkOfDifferentiableOn_apply_of_mem 2 _ _ _ (mem_ball_self zero_lt_one)]
        calc ‖f (φ 0)‖ = ‖f 0 + (f (φ 0) - f 0)‖ := by rw [add_sub_cancel]
          _ ≤ ‖f 0‖ + ‖f (φ 0) - f 0‖ := norm_add_le _ _
          _ ≤ ‖f 0‖ + Real.sqrt L * ‖f.derivBergman‖ :=
              add_le_add le_rfl (norm_sub_apply_zero_le_sqrt_log f hw)
      have hgd_le : ‖g_elt.derivBergman‖ ^ 2 ≤ ‖f.derivBergman‖ ^ 2 :=
        norm_derivBergman_comp_le_of_injOn f hφ hmaps hinj
      have hsq : ‖g_elt‖ ^ 2 ≤ (univalentCompNorm (φ 0) * ‖f‖) ^ 2 := by
        have hn_g := g_elt.norm_rpow_eq
        have hn_f := f.norm_rpow_eq
        simp only [Real.rpow_two] at hn_g hn_f
        rw [hn_g, mul_pow, univalentCompNorm_def,
          Real.sq_sqrt (by positivity : 0 ≤ (L + 2 + Real.sqrt (L * (L + 4))) / 2), hn_f]
        have hg0_sq : ‖g_elt 0‖ ^ 2 ≤ (‖f 0‖ + Real.sqrt L * ‖f.derivBergman‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hg0_le 2
        linarith [quadratic_opt_le hL_nn (x := ‖f 0‖) (y := ‖f.derivBergman‖)]
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)))

/-- Definitional expansion of `DiskDirichletSpace.compOpOfInjOn`. -/
theorem compOpOfInjOn_def {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hinj : InjOn φ (ball (0 : ℂ) 1)) (f : DiskDirichletSpace 2) :
    compOpOfInjOn hφ hmaps hinj f =
      mkOfDifferentiableOn 2 (f ∘ φ) (f.differentiableOn.comp hφ hmaps)
        (memLp_deriv_comp_of_injOn f hφ hmaps hinj) :=
  rfl

@[simp, grind =]
theorem compOpOfInjOn_apply_of_mem {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hinj : InjOn φ (ball (0 : ℂ) 1)) (f : DiskDirichletSpace 2)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compOpOfInjOn hφ hmaps hinj f z = f (φ z) := by
  rw [compOpOfInjOn_def]; exact mkOfDifferentiableOn_apply_of_mem 2 _ _ _ hz

/-- Outside `ball 0 1`, `compOpOfInjOn hφ hmaps hinj f` vanishes. -/
@[grind =]
theorem compOpOfInjOn_apply_of_notMem {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hinj : InjOn φ (ball (0 : ℂ) 1)) (f : DiskDirichletSpace 2)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    compOpOfInjOn hφ hmaps hinj f z = 0 := by
  rw [compOpOfInjOn_def]; exact mkOfDifferentiableOn_apply_of_notMem 2 _ _ _ hz

/-- Composition with the identity map is the identity operator on `DiskDirichletSpace 2`. -/
@[simp]
theorem compOpOfInjOn_id :
    compOpOfInjOn differentiableOn_id (mapsTo_id (ball (0 : ℂ) 1))
        (injOn_id (ball (0 : ℂ) 1)) =
      ContinuousLinearMap.id ℂ (DiskDirichletSpace 2) := by
  ext f z hz; simp only [compOpOfInjOn_apply_of_mem _ _ _ _ hz, id_eq, ContinuousLinearMap.coe_id']

/-- Semigroup law for univalent composition operators on `DiskDirichletSpace 2`:
`C_{ψ ∘ φ} = C_φ ∘ C_ψ`. -/
@[simp]
theorem compOpOfInjOn_comp {φ ψ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hφ_inj : InjOn φ (ball (0 : ℂ) 1))
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hψ_inj : InjOn ψ (ball (0 : ℂ) 1)) :
    compOpOfInjOn (hψ.comp hφ hφ_maps) (hψ_maps.comp hφ_maps) (hψ_inj.comp hφ_inj hφ_maps) =
      (compOpOfInjOn hφ hφ_maps hφ_inj).comp (compOpOfInjOn hψ hψ_maps hψ_inj) := by
  ext f z hz
  simp only [ContinuousLinearMap.comp_apply, compOpOfInjOn_apply_of_mem _ _ _ _ hz,
    compOpOfInjOn_apply_of_mem _ _ _ _ (hφ_maps hz), Function.comp_apply]

/-- **Sharp upper operator-norm bound** for univalent composition operators on
`DiskDirichletSpace 2`:
`‖compOpOfInjOn hφ hmaps hinj‖ ≤ univalentCompNorm (φ 0)`. -/
theorem norm_compOpOfInjOn_le {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hinj : InjOn φ (ball (0 : ℂ) 1)) :
    ‖compOpOfInjOn hφ hmaps hinj‖ ≤ univalentCompNorm (φ 0) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Whenever a univalent self-map `φ` of `ball 0 1` fixes the origin (`φ 0 = 0`), its composition
operator on `DiskDirichletSpace 2` has operator norm equal to `1`. -/
theorem norm_compOpOfInjOn_eq_one_of_apply_zero {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hinj : InjOn φ (ball (0 : ℂ) 1)) (h0 : φ 0 = 0) :
    ‖compOpOfInjOn hφ hmaps hinj‖ = 1 := by
  apply le_antisymm
  · have hhi := norm_compOpOfInjOn_le hφ hmaps hinj
    rwa [h0, univalentCompNorm_zero] at hhi
  · let e0 : DiskDirichletSpace 2 := monomial 2 0
    have he0_norm : ‖e0‖ = 1 := by
      have hn := e0.norm_rpow_eq
      simp only [e0, monomial_apply_of_mem 2 0 (mem_ball_self zero_lt_one), pow_zero, norm_one,
        derivBergman_monomial_zero, norm_zero, Real.rpow_two] at hn
      have hn' : ‖e0‖ ^ 2 = 1 ^ 2 := by dsimp [e0]; linarith
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hn'
    have hTe0 : compOpOfInjOn hφ hmaps hinj e0 = e0 := by
      ext z hz
      rw [compOpOfInjOn_apply_of_mem _ _ _ _ hz, monomial_apply_of_mem 2 0 (hmaps hz),
        monomial_apply_of_mem 2 0 hz, pow_zero, pow_zero]
    have hle := (compOpOfInjOn hφ hmaps hinj).le_opNorm e0
    rwa [hTe0, he0_norm, mul_one] at hle

/-- **Cowen's Exact Operator-Norm Formula for Disc Automorphisms on $D^2(\mathbb{D})$.**
For any `a ∈ Metric.ball (0 : ℂ) 1`, let $\tau_a(z) = (z - a) / (1 - \bar a z)$ be the Möbius disc
automorphism sending $a \mapsto 0$ and $0 \mapsto -a$. Then
$$\|C_{\tau_a}\|_{D^2 \to D^2}
  = \sqrt{\frac{L + 2 + \sqrt{L (L + 4)}}{2}},
  \qquad L = \log\frac{1}{1 - \|a\|^2}.$$ -/
theorem norm_compOp_moebius_eq {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    let ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    let τ : ℂ → ℂ := fun z ↦ (z - a) / (1 - (starRingEnd ℂ) a * z)
    ‖compOpOfInjOn (φ := τ)
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt)
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt)
      (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt).injOn‖ =
      univalentCompNorm (-a) := by
  intro ha_lt τ
  set T := compOpOfInjOn (φ := τ)
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt)
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt)
    (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt).injOn
  have hτ0 : τ 0 = -a := by simp [τ]
  apply le_antisymm
  · have hhi := norm_compOpOfInjOn_le (φ := τ)
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt)
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt)
      (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt).injOn
    rwa [hτ0] at hhi
  · by_cases ha0 : a = 0
    · subst ha0
      have hτ0' : τ 0 = 0 := by simp [hτ0]
      have h1 := norm_compOpOfInjOn_eq_one_of_apply_zero (φ := τ)
        (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt)
        (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt)
        (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt).injOn hτ0'
      simpa only [neg_zero, univalentCompNorm_zero] using h1.ge
    · let w : ℂ := -a
      have hw : w ∈ ball (0 : ℂ) 1 := by simpa [w] using ha
      have hw_ne : w ≠ 0 := neg_ne_zero.mpr ha0
      have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have h1w2_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]
      let L : ℝ := Real.log (1 / (1 - ‖w‖ ^ 2))
      have hL_pos : 0 < L := Real.log_pos ((one_lt_div h1w2_pos).mpr (by nlinarith))
      set S := Real.sqrt (L * (L + 4))
      have hS_sq : S ^ 2 = L * (L + 4) := Real.sq_sqrt (by positivity)
      have hSL_gt : L < S := by
        have : L ^ 2 < S ^ 2 := by rw [hS_sq]; nlinarith
        nlinarith [Real.sqrt_nonneg (L * (L + 4))]
      let x : ℝ := Real.sqrt ((S - L) / 2)
      let y : ℝ := Real.sqrt ((S + L) / 2)
      have hx_pos : 0 < x := Real.sqrt_pos.mpr (by linarith)
      have hy_pos : 0 < y := Real.sqrt_pos.mpr (by linarith)
      have hx_sq : x ^ 2 = (S - L) / 2 := Real.sq_sqrt (by linarith)
      have hy_sq : y ^ 2 = (S + L) / 2 := Real.sq_sqrt (by linarith)
      have hxy : x * y = Real.sqrt L := by
        dsimp only [x, y]
        rw [← Real.sqrt_mul (by linarith : 0 ≤ (S - L) / 2)]
        congr 1
        calc ((S - L) / 2) * ((S + L) / 2) = (S ^ 2 - L ^ 2) / 4 := by ring
          _ = (L * (L + 4) - L ^ 2) / 4 := by rw [hS_sq]
          _ = L := by ring
      let f_test : DiskDirichletSpace 2 :=
        x • monomial 2 0 + (y / Real.sqrt L) • logKernel hw
      have hf0 : f_test 0 = (x : ℂ) := by
        simp [f_test, mem_ball_self zero_lt_one]
      have hfw : f_test w = ((x + y * Real.sqrt L : ℝ) : ℂ) := by
        have hsqrt_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
        have hmul_L : (y / Real.sqrt L) * L = y * Real.sqrt L := by
          calc (y / Real.sqrt L) * L = (y / Real.sqrt L) * (Real.sqrt L * Real.sqrt L) := by
                rw [Real.mul_self_sqrt hL_pos.le]
            _ = y * Real.sqrt L := by field_simp [hsqrt_ne]
        simp only [f_test, add_apply, real_smul_apply, monomial_apply_of_mem 2 0 hw, pow_zero,
          mul_one, logKernel_apply_self hw]
        change (x : ℂ) + (((y / Real.sqrt L) : ℝ) : ℂ) * (L : ℂ) = _
        rw [← Complex.ofReal_mul, hmul_L, Complex.ofReal_add]
      have hfd_sq : ‖f_test.derivBergman‖ ^ 2 = y ^ 2 := by
        have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
        simp only [f_test, derivBergman_add, derivBergman_real_smul, derivBergman_monomial_zero,
          smul_zero, zero_add]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hy_pos.le hsqrt_pos.le), mul_pow,
          div_pow, Real.sq_sqrt hL_pos.le, norm_derivBergman_logKernel_sq hw]
        change (y ^ 2 / L) * L = y ^ 2
        exact div_mul_cancel₀ (y ^ 2) hL_pos.ne'
      have hf_norm_sq : ‖f_test‖ ^ 2 = x ^ 2 + y ^ 2 := by
        have hn := f_test.norm_rpow_eq
        simp only [Real.rpow_two] at hn
        rw [hn, hf0, Complex.norm_of_nonneg hx_pos.le, hfd_sq]
      have hf_pos : 0 < ‖f_test‖ := by
        have : 0 < ‖f_test‖ ^ 2 := by rw [hf_norm_sq]; positivity
        nlinarith [norm_nonneg f_test]
      have hτ_bij : BijOn τ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
        refine ⟨TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt,
          (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt).injOn, ?_⟩
        intro u hu
        refine ⟨(u - (-a)) / (1 - (starRingEnd ℂ) (-a) * u),
          TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using ha_lt) hu, ?_⟩
        simpa [τ] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
          (a := -a) (by simpa using ha_lt) hu
      have hTd_sq : ‖(T f_test).derivBergman‖ ^ 2 = y ^ 2 := by
        have hτ_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
        have hchain : ∀ z ∈ ball (0 : ℂ) 1,
            (T f_test).derivBergman z = f_test.derivBergman (τ z) * deriv τ z := fun z hz ↦ by
          rw [← (T f_test).deriv_eq_derivBergman hz]
          have heq : EqOn (T f_test : ℂ → ℂ) (f_test ∘ τ) (ball (0 : ℂ) 1) :=
            fun _ hu ↦ compOpOfInjOn_apply_of_mem _ _ _ _ hu
          rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq).deriv_eq]
          have hf_at : HasDerivAt f_test (f_test.derivBergman (τ z)) (τ z) :=
            f_test.deriv_eq_derivBergman (hτ_bij.mapsTo hz) ▸
              (f_test.differentiableOn.differentiableAt
                (isOpen_ball.mem_nhds (hτ_bij.mapsTo hz))).hasDerivAt
          exact (hf_at.comp z (hτ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
        have h1 : ‖(T f_test).derivBergman‖ ^ 2 =
            ∫ z, ‖f_test.derivBergman (τ z)‖ ^ (2 : ℝ) * ‖deriv τ z‖ ^ 2 ∂diskAreaMeasure := by
          rw [← Real.rpow_two, DiskBergmanSpace.norm_rpow_eq_integral]
          exact integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
            dsimp only
            rw [hchain z hz, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
              Real.rpow_two ‖deriv τ z‖])
        rw [h1, integral_norm_rpow_mul_norm_deriv_sq_eq_of_bijOn hτ_diff hτ_bij,
          ← DiskBergmanSpace.norm_rpow_eq_integral, Real.rpow_two, hfd_sq]
      have hT0_sq : ‖(T f_test) 0‖ ^ 2 = (x + y * Real.sqrt L) ^ 2 := by
        have h1 : (T f_test) 0 = f_test (τ 0) :=
          compOpOfInjOn_apply_of_mem _ _ _ _ (mem_ball_self zero_lt_one)
        rw [h1, hτ0, show -a = w from rfl, hfw, Complex.norm_of_nonneg (by positivity)]
      have hTf_norm_sq : ‖T f_test‖ ^ 2 = univalentCompNorm w ^ 2 * ‖f_test‖ ^ 2 := by
        have hn := (T f_test).norm_rpow_eq
        simp only [Real.rpow_two] at hn
        rw [hn, hT0_sq, hTd_sq, hf_norm_sq, univalentCompNorm_def,
          Real.sq_sqrt (by positivity : 0 ≤ (L + 2 + S) / 2)]
        have hL_sq : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL_pos.le
        have hL_mul : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
        calc (x + y * Real.sqrt L) ^ 2 + y ^ 2
            = x ^ 2 + 2 * ((x * y) * Real.sqrt L) + y ^ 2 * (Real.sqrt L) ^ 2 + y ^ 2 := by ring
          _ = (S - L) / 2 + 2 * L + ((S + L) / 2) * L + (S + L) / 2 := by
              rw [hx_sq, hy_sq, hxy, hL_mul, hL_sq]
          _ = ((L + 2 + S) / 2) * ((S - L) / 2 + (S + L) / 2) := by
              have : S * S = L * (L + 4) := by rw [← sq, hS_sq]
              nlinarith
          _ = (L + 2 + S) / 2 * (x ^ 2 + y ^ 2) := by rw [hx_sq, hy_sq]
      have hTf_le : ‖T f_test‖ ^ 2 ≤ (‖T‖ * ‖f_test‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f_test) 2
      rw [hTf_norm_sq, mul_pow] at hTf_le
      have hsq_le : univalentCompNorm w ^ 2 ≤ ‖T‖ ^ 2 :=
        le_of_mul_le_mul_right hTf_le (sq_pos_of_pos hf_pos)
      exact le_of_sq_le_sq hsq_le (norm_nonneg T)

end UnivalentAndMoebius

end DiskDirichletSpace

end Complex
