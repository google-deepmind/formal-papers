module

public import PaperLib.Analysis.PDE.SecondOrderHyperbolic.Existence
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Convex

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.Bochner.TemporalPoincare
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Fréchet Differentiability of Affine-Parameter Second-Order Hyperbolic Solution Maps

Unconditional Fréchet differentiability with respect to an affine bilinear-form parameter
$q \in Q$ of the strong solution map $q \mapsto u(q)$ for
$$\rho \, u''(t) + (A_0 + A_{\mathrm{lin}}(q)) \, u(t) = g(t)$$
on $(0, T)$ over a real Gelfand triple $\iota : V \to H$, proved under pure standard Lean axioms
in both $L^2((0, T]; H)$ (under $H^1((0, T]; H)$ forcing and uniformly bounded compatible initial
data) and $L^2((0, T]; V)$ (under $H^2((0, T]; H)$ forcing and zero initial data).

## Main declarations

* `SecondOrderHyperbolic.affineStrongSolU`: parameter-to-displacement map
  $q \mapsto u(q) \in L^2((0, T]; V)$ on an open coercivity ball $B(q_0, \delta) \subset Q$.
* `SecondOrderHyperbolic.affineStrongSolH`, `SecondOrderHyperbolic.affineStrongSolH_eq`:
  parameter-to-state map $q \mapsto \iota \circ u(q) \in L^2((0, T]; H)$.
* `SecondOrderHyperbolic.linSolMap`, `SecondOrderHyperbolic.linSolMapH`,
  `SecondOrderHyperbolic.linSolMapH_apply`: bounded linear sensitivity operators
  $d \mapsto \tilde{u}(d)$ into $L^2((0, T]; V)$ and $L^2((0, T]; H)$ solving
  $\rho \tilde{u}'' + A(q_0)\tilde{u} = -(A_{\mathrm{lin}}(d)) u(q_0)$ with zero initial data.
* `SecondOrderHyperbolic.hasFDerivAt_affineWeakSol_L2H`: unconditional Fréchet
  differentiability of `affineStrongSolH` at $q_0$ into $L^2((0, T]; H)$ with derivative
  `linSolMapH`.
* `SecondOrderHyperbolic.memLp_const_add_primitive_H`: $L^2((0, T]; E)$ membership of primitive
  forcing trajectories $t \mapsto g_1 + \int_0^t g''(s)\,\mathrm{d}s$.
* `SecondOrderHyperbolic.hasFDerivAt_affineStrongSol_V`: unconditional Fréchet
  differentiability of `affineStrongSolU` at $q_0$ into $L^2((0, T]; V)$ with derivative
  `linSolMap`.
* `SecondOrderHyperbolic.linSolMap_has_H1V_rep`: $H^1((0, T]; V)$ primitive representation of
  `linSolMap d` under zero initial data and $H^2((0, T]; H)$ forcing.
* `SecondOrderHyperbolic.hasFDerivAt_affineWeakSol_L2H_oneDim`,
  `SecondOrderHyperbolic.hasFDerivAt_affineStrongSol_V_oneDim`: 1D positive witnesses under
  standard Lean axioms.

## References

* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
  Springer, 1972, Ch. 3, §8.
* B. Kaltenbacher, A. Neubauer, and O. Scherzer, *Iterative Regularization Methods for Nonlinear
  Ill-Posed Problems*, De Gruyter, 2008, Ch. 4.
* Benedikt Klein, Mario Ohlberger, Thomas Schuster, *Adaptive Reduced-Basis Trust-Region Methods
  for Defect Identification in Elastic Materials*, arXiv:2605.19896 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace SecondOrderHyperbolic

open MeasureTheory Set Filter Topology TopologicalSpace TauCeti PaperLib.Analysis.Bochner
open scoped ENNReal InnerProductSpace

universe u v w

/-! ### Part 1: Private Bochner and affine-perturbation helpers -/

section Helpers

private lemma intervalIntegrable_of_memLp_Ioc {E : Type*} [NormedAddCommGroup E]
    {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) : IntervalIntegrable w volume 0 t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hw.integrable one_le_two)).mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)

private lemma continuousOn_primitive_of_memLp_Ioc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T) {w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, w s) (Icc 0 T) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hint : IntegrableOn w (Ioo 0 T) := by
    change Integrable w (volume.restrict (Ioo 0 T))
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hw.integrable one_le_two
  exact TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    hint (left_mem_Icc.mpr hT)

private lemma memLp_two_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) :
    MemLp f 2 (volume.restrict (Ioc 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact (hf.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
    Ioc_subset_Icc_self).mono_exponent le_top

private lemma norm_Lp_le_sqrt_mul_of_ae_eq {E : Type*} [NormedAddCommGroup E]
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) {x : Lp E 2 (volume.restrict (Ioc 0 T))}
    {f : ℝ → E} (hae : (x : ℝ → E) =ᵐ[volume.restrict (Ioc 0 T)] f)
    (hbd : ∀ t ∈ Icc (0 : ℝ) T, ‖f t‖ ≤ M) :
    ‖x‖ ≤ Real.sqrt T * M := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← intervalIntegral.integral_of_le hT, mul_pow,
    Real.sq_sqrt hT]
  have hf := (Lp.memLp x).ae_eq hae
  have hint : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  have hcongr : ∫ t in (0 : ℝ)..T, ‖x t‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    exact integral_congr_ae (hae.mono fun _ ht ↦ by dsimp only; rw [ht])
  rw [hcongr]
  exact integral_norm_sq_le_mul_sq hT hint hbd

private lemma norm_le_sqrt_div_of_mul_sq_le {a b x R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (h : a * x ^ 2 ≤ R * b ^ 2) : |x| ≤ Real.sqrt (a⁻¹ * R) * |b| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_abs, sq_abs, Real.sq_sqrt (by positivity), ← mul_le_mul_iff_right₀ ha]
  calc a * x ^ 2 ≤ R * b ^ 2 := h
    _ = a * (a⁻¹ * R * b ^ 2) := by field_simp [ha.ne']

private lemma IsWeakSolution.congr_forcing {V : Type u} {H : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f₁ f₂ : ℝ → StrongDual ℝ V} (hf : f₁ =ᵐ[volume.restrict (Ioc 0 T)] f₂)
    {u₀ : V} {u₁ : H} {u : ℝ → V} {v : ℝ → H} {aDual : ℝ → StrongDual ℝ V}
    (hsol : IsWeakSolution ι aForm ρ T f₁ u₀ u₁ u v aDual) :
    IsWeakSolution ι aForm ρ T f₂ u₀ u₁ u v aDual := by
  refine ⟨hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1, hsol.2.2.2.2.1, ?_⟩
  filter_upwards [hsol.2.2.2.2.2, hf] with t ht hft φ; rw [← hft]; exact ht φ

private lemma isLittleO_of_norm_le_const_mul_sq {Q E : Type*} [NormedAddCommGroup Q]
    [NormedAddCommGroup E] {f : Q → E} {δ K : ℝ}
    (hδ : 0 < δ) (hbd : ∀ d : Q, ‖d‖ < δ → ‖f d‖ ≤ K * ‖d‖ ^ 2) :
    f =o[𝓝 (0 : Q)] id := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  have hM : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  refine Metric.eventually_nhds_iff.mpr ⟨min δ (c / max K 1), lt_min hδ (div_pos hc hM),
    fun d hd ↦ ?_⟩
  rw [dist_zero_right] at hd
  have hd_c : K * ‖d‖ ≤ c := (mul_le_mul_of_nonneg_right (le_max_left K 1) (norm_nonneg d)).trans
    ((mul_lt_mul_of_pos_left (hd.trans_le (min_le_right _ _)) hM).le.trans_eq
      (mul_div_cancel₀ c hM.ne'))
  calc ‖f d‖ ≤ K * ‖d‖ ^ 2 := hbd d (hd.trans_le (min_le_left _ _))
    _ = (K * ‖d‖) * ‖d‖ := by ring
    _ ≤ c * ‖d‖ := mul_le_mul_of_nonneg_right hd_c (norm_nonneg d)

private lemma integral_aLin_sq_le_integral {V Q : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (aLin : Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) {T : ℝ} (hT : 0 ≤ T) (d : Q) {z : ℝ → V}
    (hz : MemLp z 2 (volume.restrict (Ioc 0 T))) :
    ∫ t in (0 : ℝ)..T, ‖(-(aLin d)) (z t)‖ ^ 2 ≤
      ‖aLin‖ ^ 2 * ‖d‖ ^ 2 * ∫ t in (0 : ℝ)..T, ‖z t‖ ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hT
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((memLp_two_iff_integrable_sq_norm
        ((-(aLin d)).comp_memLp' hz).aestronglyMeasurable).mp ((-(aLin d)).comp_memLp' hz)))
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz)).const_mul _)
    fun t _ ↦ ?_
  have h1 : ‖(-(aLin d)) (z t)‖ ≤ ‖aLin‖ * ‖d‖ * ‖z t‖ := by
    simpa [norm_neg] using ((aLin d).le_opNorm (z t)).trans
      (mul_le_mul_of_nonneg_right (aLin.le_opNorm d) (norm_nonneg _))
  simpa [mul_pow, mul_assoc] using pow_le_pow_left₀ (norm_nonneg _) h1 2

private lemma integral_aLin_sq_le {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (aLin : Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) {T M : ℝ} (hT : 0 ≤ T) (d : Q) {z : ℝ → V}
    (hz : MemLp z 2 (volume.restrict (Ioc 0 T))) (hz_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖z t‖ ≤ M) :
    ∫ t in (0 : ℝ)..T, ‖(-(aLin d)) (z t)‖ ^ 2 ≤ T * (‖aLin‖ * M) ^ 2 * ‖d‖ ^ 2 := by
  have hint : IntervalIntegrable (fun t ↦ ‖z t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz)
  exact (integral_aLin_sq_le_integral aLin hT d hz).trans
    ((mul_le_mul_of_nonneg_left (integral_norm_sq_le_mul_sq hT hint hz_bd)
      (by positivity)).trans_eq (by ring))

private lemma integrate_weak_variational_eq {V : Type u}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f bDual : ℝ → StrongDual ℝ V} {v : ℝ → V}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hb : MemLp bDual 2 (volume.restrict (Ioc 0 T)))
    (hv : MemLp v 2 (volume.restrict (Ioc 0 T)))
    (hpde : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ φ : V, ρ * bDual s φ + aForm (v s) φ = f s φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (φ : V) :
    ρ * (∫ s in (0 : ℝ)..t, bDual s) φ + aForm (∫ s in (0 : ℝ)..t, v s) φ =
      (∫ s in (0 : ℝ)..t, f s) φ := by
  have hint_eq : ∫ s in (0 : ℝ)..t, (ρ * bDual s φ + aForm (v s) φ) =
      ∫ s in (0 : ℝ)..t, f s φ := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
      hpde).mono fun _ h ↦ h φ)
  have hi_b : IntervalIntegrable (fun s ↦ bDual s φ) volume 0 t :=
    intervalIntegrable_of_memLp_Ioc ht
      ((ContinuousLinearMap.apply ℝ ℝ φ : StrongDual ℝ V →L[ℝ] ℝ).comp_memLp' hb)
  have hi_v : IntervalIntegrable (fun s ↦ aForm (v s) φ) volume 0 t :=
    intervalIntegrable_of_memLp_Ioc ht ((aForm.flip φ).comp_memLp' hv)
  have hb_comm : (∫ s in (0 : ℝ)..t, bDual s) φ = ∫ s in (0 : ℝ)..t, bDual s φ :=
    ((ContinuousLinearMap.apply ℝ ℝ φ : StrongDual ℝ V →L[ℝ] ℝ).intervalIntegral_comp_comm
      (intervalIntegrable_of_memLp_Ioc ht hb)).symm
  have hv_comm : aForm (∫ s in (0 : ℝ)..t, v s) φ = ∫ s in (0 : ℝ)..t, aForm (v s) φ :=
    ((aForm.flip φ).intervalIntegral_comp_comm (intervalIntegrable_of_memLp_Ioc ht hv)).symm
  have hf_comm : (∫ s in (0 : ℝ)..t, f s) φ = ∫ s in (0 : ℝ)..t, f s φ :=
    ((ContinuousLinearMap.apply ℝ ℝ φ : StrongDual ℝ V →L[ℝ] ℝ).intervalIntegral_comp_comm
      (intervalIntegrable_of_memLp_Ioc ht hf)).symm
  rw [hb_comm, hv_comm, hf_comm, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi_b.const_mul ρ) hi_v]
  exact hint_eq

end Helpers

/-! ### Part 2: Affine-parameter solution maps and Fréchet differentiability -/

section AffineSensitivity

variable {V : Type u} {H : Type v} {Q : Type w}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [UniformConvexSpace V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- **Affine-parameter strong solution map into `L²(0, T; V)`** for `q ∈ Metric.ball q₀ δ`
(extended by `0` outside the coercivity ball). -/
@[expose] def affineStrongSolU
    {ι : V →L[ℝ] H} {a₀ : V →L[ℝ] V →L[ℝ] ℝ} {aLin : Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha₀_symm : ∀ x y, a₀ x y = a₀ y x) (haLin_symm : ∀ d x y, aLin d x y = aLin d y x)
    {q₀ : Q} {δ : ℝ} (hδ : 0 < δ)
    (hcoer : ∀ q ∈ Metric.ball q₀ δ, ∀ x, α * ‖x‖ ^ 2 ≤ (a₀ + aLin q) x x + lam * ‖ι x‖ ^ 2)
    (u₀ u₁ : V)
    (hw₀ : ∀ q ∈ Metric.ball q₀ δ, ∃ w₀ : H, ∀ φ : V, (a₀ + aLin q) u₀ φ = ⟪w₀, ι φ⟫_ℝ)
    (g₀ : H) {g' : ℝ → H} (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    (q : Q) : Lp V 2 (volume.restrict (Ioc 0 T)) := by
  classical
  let _ := hδ
  exact if hq : q ∈ Metric.ball q₀ δ then
    let ex := existsUnique_isStrongSolution hT hρ hα hlam hι_inj hι_dense
      (fun x y ↦ by simp [ha₀_symm x y, haLin_symm q x y]) (hcoer q hq) u₀ u₁ (hw₀ q hq) g₀ hg'
    ex.choose_spec.choose_spec.choose_spec.1.memLp_displacement.toLp ex.choose
  else 0

/-- **Affine-parameter strong solution map into `L²(0, T; H)`** obtained by composing
`affineStrongSolU` with `ι.compLp`. -/
@[expose] def affineStrongSolH
    {ι : V →L[ℝ] H} {a₀ : V →L[ℝ] V →L[ℝ] ℝ} {aLin : Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha₀_symm : ∀ x y, a₀ x y = a₀ y x) (haLin_symm : ∀ d x y, aLin d x y = aLin d y x)
    {q₀ : Q} {δ : ℝ} (hδ : 0 < δ)
    (hcoer : ∀ q ∈ Metric.ball q₀ δ, ∀ x, α * ‖x‖ ^ 2 ≤ (a₀ + aLin q) x x + lam * ‖ι x‖ ^ 2)
    (u₀ u₁ : V)
    (hw₀ : ∀ q ∈ Metric.ball q₀ δ, ∃ w₀ : H, ∀ φ : V, (a₀ + aLin q) u₀ φ = ⟪w₀, ι φ⟫_ℝ)
    (g₀ : H) {g' : ℝ → H} (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    (q : Q) : Lp H 2 (volume.restrict (Ioc 0 T)) :=
  ι.compLp (affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer u₀ u₁
    hw₀ g₀ hg' q)

/-- Simplification of `affineStrongSolH` as `ι.compLp` applied to `affineStrongSolU`. -/
@[simp] theorem affineStrongSolH_eq
    {ι : V →L[ℝ] H} {a₀ : V →L[ℝ] V →L[ℝ] ℝ} {aLin : Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha₀_symm : ∀ x y, a₀ x y = a₀ y x) (haLin_symm : ∀ d x y, aLin d x y = aLin d y x)
    {q₀ : Q} {δ : ℝ} (hδ : 0 < δ)
    (hcoer : ∀ q ∈ Metric.ball q₀ δ, ∀ x, α * ‖x‖ ^ 2 ≤ (a₀ + aLin q) x x + lam * ‖ι x‖ ^ 2)
    (u₀ u₁ : V)
    (hw₀ : ∀ q ∈ Metric.ball q₀ δ, ∃ w₀ : H, ∀ φ : V, (a₀ + aLin q) u₀ φ = ⟪w₀, ι φ⟫_ℝ)
    (g₀ : H) {g' : ℝ → H} (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    (q : Q) :
    affineStrongSolH hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg'
        q =
      ι.compLp (affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer u₀ u₁
        hw₀ g₀ hg' q) :=
  rfl

private lemma affineStrongSolU_spec
    {ι : V →L[ℝ] H} {a₀ : V →L[ℝ] V →L[ℝ] ℝ} {aLin : Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha₀_symm : ∀ x y, a₀ x y = a₀ y x) (haLin_symm : ∀ d x y, aLin d x y = aLin d y x)
    {q₀ : Q} {δ : ℝ} (hδ : 0 < δ)
    (hcoer : ∀ q ∈ Metric.ball q₀ δ, ∀ x, α * ‖x‖ ^ 2 ≤ (a₀ + aLin q) x x + lam * ‖ι x‖ ^ 2)
    (u₀ u₁ : V)
    (hw₀ : ∀ q ∈ Metric.ball q₀ δ, ∃ w₀ : H, ∀ φ : V, (a₀ + aLin q) u₀ φ = ⟪w₀, ι φ⟫_ℝ)
    (g₀ : H) {g' : ℝ → H} (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    {q : Q} (hq : q ∈ Metric.ball q₀ δ) :
    ∃ u v : ℝ → V, ∃ aH : ℝ → H,
      IsStrongSolution ι (a₀ + aLin q) ρ T (fun t ↦ g₀ + ∫ s in (0 : ℝ)..t, g' s) u₀ u₁ u v aH ∧
      MemLp v ∞ (volume.restrict (Ioc 0 T)) ∧
      MemLp aH ∞ (volume.restrict (Ioc 0 T)) ∧
      (∀ w₀ : H, (∀ φ : V, (a₀ + aLin q) u₀ φ = ⟪w₀, ι φ⟫_ℝ) → ∀ s ∈ Icc (0 : ℝ) T,
        ρ * ‖aH s‖ ^ 2 + (α / 2) * ‖v s‖ ^ 2 ≤
          energyEstimateConst ‖ι‖ ‖a₀ + aLin q‖ ρ α lam T *
            (ρ * ‖ρ⁻¹ • (g₀ - w₀)‖ ^ 2 + ‖u₁‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖g' t‖ ^ 2)) ∧
      ((affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer
        u₀ u₁ hw₀ g₀ hg' q : ℝ → V) =ᵐ[volume.restrict (Ioc 0 T)] u) := by
  dsimp only [affineStrongSolU]; rw [dite_eq_left hq]
  set ex := existsUnique_isStrongSolution hT hρ hα hlam hι_inj hι_dense
    (fun x y ↦ by simp [ha₀_symm x y, haLin_symm q x y]) (hcoer q hq) u₀ u₁ (hw₀ q hq) g₀ hg'
  obtain ⟨v, aH, hsol, hv_top, haH_top, hstab, -⟩ := ex.choose_spec
  exact ⟨ex.choose, v, aH, hsol, hv_top, haH_top, hstab, hsol.memLp_displacement.coeFn_toLp⟩

omit [UniformConvexSpace V] [SeparableSpace V] in
private lemma linSol_mkContinuous_proofs
    {ι : V →L[ℝ] H} {aForm₀ : V →L[ℝ] V →L[ℝ] ℝ} {aLin : Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (ha0_symm : ∀ x y, aForm₀ x y = aForm₀ y x)
    (hcoer0 : ∀ x, α * ‖x‖ ^ 2 ≤ aForm₀ x x + lam * ‖ι x‖ ^ 2)
    {u₀ : V} {u₀_sol v₀_sol : ℝ → V}
    (hv₀ : MemLp v₀_sol 2 (volume.restrict (Ioc 0 T)))
    (hu₀_prim : ∀ t ∈ Icc (0 : ℝ) T, u₀_sol t = u₀ + ∫ s in (0 : ℝ)..t, v₀_sol s)
    {u_t : Q → ℝ → V} {v_t : Q → ℝ → H} {aDual_t : Q → ℝ → StrongDual ℝ V}
    (hwk : ∀ d : Q, IsWeakSolution ι aForm₀ ρ T
      (fun t ↦ ι.gelfandDual ((0 : ℝ → H) t) +
        (-(aLin d u₀) + ∫ s in (0 : ℝ)..t, ((-(aLin d)) ∘ v₀_sol) s))
      0 0 (u_t d) (v_t d) (aDual_t d))
    (hstab : ∀ (d : Q), ∀ s ∈ Icc (0 : ℝ) T,
      ρ * ‖v_t d s‖ ^ 2 + (α / 2) * ‖u_t d s‖ ^ 2 ≤
        energyEstimateConst ‖ι‖ ‖aForm₀‖ ρ α lam T *
          (ρ * ‖(0 : H)‖ ^ 2 + ‖(0 : V)‖ ^ 2 + ‖-(aLin d u₀)‖ ^ 2 +
            (∫ t in (0 : ℝ)..T, ‖(0 : ℝ → H) t‖ ^ 2) +
            (∫ t in (0 : ℝ)..T, ‖((-(aLin d)) ∘ v₀_sol) t‖ ^ 2))) :
    (∀ d₁ d₂ : Q, (hwk (d₁ + d₂)).1.toLp (u_t (d₁ + d₂)) =
      (hwk d₁).1.toLp (u_t d₁) + (hwk d₂).1.toLp (u_t d₂)) ∧
    (∀ (c : ℝ) (d : Q), (hwk (c • d)).1.toLp (u_t (c • d)) =
      (RingHom.id ℝ) c • (hwk d).1.toLp (u_t d)) ∧
    Continuous (fun d : Q ↦ (hwk d).1.toLp (u_t d)) := by
  have h_sol_t : ∀ d : Q, IsWeakSolution ι aForm₀ ρ T (fun t ↦ -(aLin d (u₀_sol t)))
      0 0 (u_t d) (v_t d) (aDual_t d) := fun d ↦ by
    refine (hwk d).congr_forcing ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    have hut := hu₀_prim t (Ioc_subset_Icc_self ht)
    have hcomm := (-(aLin d)).intervalIntegral_comp_comm
      (intervalIntegrable_of_memLp_Ioc (Ioc_subset_Icc_self ht) hv₀)
    simp only [neg_apply] at hcomm
    simp only [Pi.zero_apply, map_zero, zero_add, Function.comp_apply, neg_apply]
    rw [hcomm, hut, map_add, neg_add]
  have hmap_add : ∀ d₁ d₂ : Q, (hwk (d₁ + d₂)).1.toLp (u_t (d₁ + d₂)) =
      (hwk d₁).1.toLp (u_t d₁) + (hwk d₂).1.toLp (u_t d₂) := fun d₁ d₂ ↦ Lp.ext (by
    have hsum0 := (h_sol_t d₁).add (h_sol_t d₂)
    rw [add_zero, add_zero] at hsum0
    have hsum : IsWeakSolution ι aForm₀ ρ T (fun t ↦ -(aLin (d₁ + d₂) (u₀_sol t)))
        0 0 (u_t d₁ + u_t d₂) (v_t d₁ + v_t d₂) (aDual_t d₁ + aDual_t d₂) :=
      hsum0.congr_forcing (Eventually.of_forall fun t ↦ by
        ext φ; simp only [Pi.add_apply, map_add, add_apply, neg_apply]; ring)
    have hu_eq := (unique_isWeakSolution hT hρ hα hlam hι_inj ha0_symm hcoer0
      (h_sol_t (d₁ + d₂)) hsum).1
    filter_upwards [(hwk (d₁ + d₂)).1.coeFn_toLp,
      Lp.coeFn_add ((hwk d₁).1.toLp (u_t d₁)) ((hwk d₂).1.toLp (u_t d₂)),
      (hwk d₁).1.coeFn_toLp, (hwk d₂).1.coeFn_toLp,
      ae_restrict_mem measurableSet_Ioc] with t h1 h2 h3 h4 ht
    rw [h1, h2, Pi.add_apply, h3, h4]; exact hu_eq t (Ioc_subset_Icc_self ht))
  have hmap_smul : ∀ (c : ℝ) (d : Q), (hwk (c • d)).1.toLp (u_t (c • d)) =
      (RingHom.id ℝ) c • (hwk d).1.toLp (u_t d) := fun c d ↦ Lp.ext (by
    rw [RingHom.id_apply]
    have hsm0 := (h_sol_t d).smul c
    rw [smul_zero, smul_zero] at hsm0
    have hsm : IsWeakSolution ι aForm₀ ρ T (fun t ↦ -(aLin (c • d) (u₀_sol t)))
        0 0 (c • u_t d) (c • v_t d) (c • aDual_t d) :=
      hsm0.congr_forcing (Eventually.of_forall fun t ↦ by
        ext φ; simp only [Pi.smul_apply, map_smul, smul_apply, neg_apply, smul_eq_mul]; ring)
    have hu_eq := (unique_isWeakSolution hT hρ hα hlam hι_inj ha0_symm hcoer0
      (h_sol_t (c • d)) hsm).1
    filter_upwards [(hwk (c • d)).1.coeFn_toLp,
      Lp.coeFn_smul c ((hwk d).1.toLp (u_t d)), (hwk d).1.coeFn_toLp,
      ae_restrict_mem measurableSet_Ioc] with t h1 h2 h3 ht
    rw [h1, h2, Pi.smul_apply, h3]; exact hu_eq t (Ioc_subset_Icc_self ht))
  let C₀ := energyEstimateConst ‖ι‖ ‖aForm₀‖ ρ α lam T
  let K₀ := Real.sqrt T * Real.sqrt ((2 / α) * C₀ * (‖aLin‖ ^ 2 *
    (‖u₀‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖v₀_sol t‖ ^ 2)))
  have h_bd : ∀ d : Q, ‖(hwk d).1.toLp (u_t d)‖ ≤ K₀ * ‖d‖ := fun d ↦ by
    have hpt : ∀ s ∈ Icc (0 : ℝ) T, ‖u_t d s‖ ≤ Real.sqrt ((2 / α) * C₀ * (‖aLin‖ ^ 2 *
        (‖u₀‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖v₀_sol t‖ ^ 2))) * ‖d‖ := fun s hs ↦ by
      have hst := hstab d s hs
      have h0_le : ‖-(aLin d u₀)‖ ^ 2 ≤ ‖aLin‖ ^ 2 * ‖d‖ ^ 2 * ‖u₀‖ ^ 2 := by
        have h1 : ‖-(aLin d u₀)‖ ≤ ‖aLin‖ * ‖d‖ * ‖u₀‖ := by
          simpa [norm_neg] using ((aLin d).le_opNorm u₀).trans
            (mul_le_mul_of_nonneg_right (aLin.le_opNorm d) (norm_nonneg _))
        simpa [mul_pow, mul_assoc] using pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h'_le := integral_aLin_sq_le_integral aLin hT.le d hv₀
      have hC_nn : 0 ≤ C₀ := (energyEstimateConst_pos _ _ _ _ _ _).le
      have hv_nn : 0 ≤ ρ * ‖v_t d s‖ ^ 2 := by positivity
      simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, mul_zero,
        intervalIntegral.integral_zero, add_zero, zero_add, Function.comp_apply] at hst
      change _ ≤ C₀ * _ at hst
      have hsum : ‖-(aLin d u₀)‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖(-(aLin d)) (v₀_sol t)‖ ^ 2 ≤
          ‖aLin‖ ^ 2 * (‖u₀‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖v₀_sol t‖ ^ 2) * ‖d‖ ^ 2 :=
        (add_le_add h0_le h'_le).trans_eq (by ring)
      have hsq : (α / 2) * ‖u_t d s‖ ^ 2 ≤ (C₀ * (‖aLin‖ ^ 2 *
          (‖u₀‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖v₀_sol t‖ ^ 2))) * ‖d‖ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hsum hC_nn]
      have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖v₀_sol t‖ ^ 2 :=
        intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
      simpa only [abs_norm, mul_assoc, inv_div] using
        norm_le_sqrt_div_of_mul_sq_le (by positivity : 0 < α / 2) (by positivity) hsq
    exact (norm_Lp_le_sqrt_mul_of_ae_eq hT.le (by positivity) (hwk d).1.coeFn_toLp hpt).trans_eq
      (by dsimp [K₀]; ring)
  exact ⟨hmap_add, hmap_smul,
    (LinearMap.mkContinuous
      { toFun := fun d ↦ (hwk d).1.toLp (u_t d)
        map_add' := hmap_add
        map_smul' := hmap_smul }
      K₀ h_bd).continuous⟩

/-- **Bounded linear Fréchet-derivative operator into `L²(0, T; V)`** sending `d : Q` to the
weak solution `u_tilde(d)` of `ρ u_tilde'' + (a₀ + aLin q₀) u_tilde = -(aLin d)(u(q₀))` with
zero initial data `u_tilde(0) = 0, u_tilde'(0) = 0`. -/
@[expose] def linSolMap
    {ι : V →L[ℝ] H} {a₀ : V →L[ℝ] V →L[ℝ] ℝ} {aLin : Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha₀_symm : ∀ x y, a₀ x y = a₀ y x) (haLin_symm : ∀ d x y, aLin d x y = aLin d y x)
    {q₀ : Q} {δ : ℝ} (hδ : 0 < δ)
    (hcoer : ∀ q ∈ Metric.ball q₀ δ, ∀ x, α * ‖x‖ ^ 2 ≤ (a₀ + aLin q) x x + lam * ‖ι x‖ ^ 2)
    (u₀ u₁ : V)
    (hw₀ : ∀ q ∈ Metric.ball q₀ δ, ∃ w₀ : H, ∀ φ : V, (a₀ + aLin q) u₀ φ = ⟪w₀, ι φ⟫_ℝ)
    (g₀ : H) {g' : ℝ → H} (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T))) :
    Q →L[ℝ] Lp V 2 (volume.restrict (Ioc 0 T)) :=
  have hq₀ : q₀ ∈ Metric.ball q₀ δ := Metric.mem_ball_self hδ
  have ha0_symm : ∀ x y, (a₀ + aLin q₀) x y = (a₀ + aLin q₀) y x :=
    fun x y ↦ congrArg₂ (· + ·) (ha₀_symm x y) (haLin_symm q₀ x y)
  let ex0 := existsUnique_isStrongSolution hT hρ hα hlam hι_inj hι_dense ha0_symm
    (hcoer q₀ hq₀) u₀ u₁ (hw₀ q₀ hq₀) g₀ hg'
  let wex := fun d : Q ↦
    existsUnique_isWeakSolution hT hρ hα hlam hι_inj hι_dense ha0_symm (hcoer q₀ hq₀) (0 : V)
      (0 : H) (MemLp.zero (ε := H)) (-(aLin d u₀))
      ((-(aLin d)).comp_memLp' ex0.choose_spec.choose_spec.choose_spec.1.1)
  have hp :
      (∀ d₁ d₂ : Q,
        (wex (d₁ + d₂)).choose_spec.choose_spec.choose_spec.1.1.toLp (wex (d₁ + d₂)).choose =
          (wex d₁).choose_spec.choose_spec.choose_spec.1.1.toLp (wex d₁).choose +
          (wex d₂).choose_spec.choose_spec.choose_spec.1.1.toLp (wex d₂).choose) ∧
      (∀ (c : ℝ) (d : Q),
        (wex (c • d)).choose_spec.choose_spec.choose_spec.1.1.toLp (wex (c • d)).choose =
          (RingHom.id ℝ) c • (wex d).choose_spec.choose_spec.choose_spec.1.1.toLp (wex d).choose) ∧
      Continuous (fun d : Q ↦
        (wex d).choose_spec.choose_spec.choose_spec.1.1.toLp (wex d).choose) := by
    exact linSol_mkContinuous_proofs hT hρ hα hlam hι_inj ha0_symm (hcoer q₀ hq₀)
      ex0.choose_spec.choose_spec.choose_spec.1.1
      ex0.choose_spec.choose_spec.choose_spec.1.2.2.1
      (fun d ↦ (wex d).choose_spec.choose_spec.choose_spec.1)
      (fun d ↦ (wex d).choose_spec.choose_spec.choose_spec.2.2.2.1)
  { toLinearMap :=
      { toFun := fun d ↦ (wex d).choose_spec.choose_spec.choose_spec.1.1.toLp (wex d).choose
        map_add' := hp.1
        map_smul' := hp.2.1 }
    cont := hp.2.2 }

/-- **Bounded linear Fréchet-derivative operator into `L²(0, T; H)`** given by
`ι.compLpL ∘ linSolMap`. -/
@[expose] def linSolMapH
    {ι : V →L[ℝ] H} {a₀ : V →L[ℝ] V →L[ℝ] ℝ} {aLin : Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha₀_symm : ∀ x y, a₀ x y = a₀ y x) (haLin_symm : ∀ d x y, aLin d x y = aLin d y x)
    {q₀ : Q} {δ : ℝ} (hδ : 0 < δ)
    (hcoer : ∀ q ∈ Metric.ball q₀ δ, ∀ x, α * ‖x‖ ^ 2 ≤ (a₀ + aLin q) x x + lam * ‖ι x‖ ^ 2)
    (u₀ u₁ : V)
    (hw₀ : ∀ q ∈ Metric.ball q₀ δ, ∃ w₀ : H, ∀ φ : V, (a₀ + aLin q) u₀ φ = ⟪w₀, ι φ⟫_ℝ)
    (g₀ : H) {g' : ℝ → H} (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T))) :
    Q →L[ℝ] Lp H 2 (volume.restrict (Ioc 0 T)) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  (ι.compLpL 2 (volume.restrict (Ioc 0 T))).comp
    (linSolMap hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg')

/-- Application formula for `linSolMapH`. -/
@[simp] theorem linSolMapH_apply
    {ι : V →L[ℝ] H} {a₀ : V →L[ℝ] V →L[ℝ] ℝ} {aLin : Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha₀_symm : ∀ x y, a₀ x y = a₀ y x) (haLin_symm : ∀ d x y, aLin d x y = aLin d y x)
    {q₀ : Q} {δ : ℝ} (hδ : 0 < δ)
    (hcoer : ∀ q ∈ Metric.ball q₀ δ, ∀ x, α * ‖x‖ ^ 2 ≤ (a₀ + aLin q) x x + lam * ‖ι x‖ ^ 2)
    (u₀ u₁ : V)
    (hw₀ : ∀ q ∈ Metric.ball q₀ δ, ∃ w₀ : H, ∀ φ : V, (a₀ + aLin q) u₀ φ = ⟪w₀, ι φ⟫_ℝ)
    (g₀ : H) {g' : ℝ → H} (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    (d : Q) :
    linSolMapH hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg' d =
      ι.compLp
        (linSolMap hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg' d) :=
  rfl

private lemma linSolMap_spec
    {ι : V →L[ℝ] H} {a₀ : V →L[ℝ] V →L[ℝ] ℝ} {aLin : Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha₀_symm : ∀ x y, a₀ x y = a₀ y x) (haLin_symm : ∀ d x y, aLin d x y = aLin d y x)
    {q₀ : Q} {δ : ℝ} (hδ : 0 < δ)
    (hcoer : ∀ q ∈ Metric.ball q₀ δ, ∀ x, α * ‖x‖ ^ 2 ≤ (a₀ + aLin q) x x + lam * ‖ι x‖ ^ 2)
    (u₀ u₁ : V)
    (hw₀ : ∀ q ∈ Metric.ball q₀ δ, ∃ w₀ : H, ∀ φ : V, (a₀ + aLin q) u₀ φ = ⟪w₀, ι φ⟫_ℝ)
    (g₀ : H) {g' : ℝ → H} (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    {u₀_s v₀_s : ℝ → V} {aH₀_s : ℝ → H}
    (hsol0_s : IsStrongSolution ι (a₀ + aLin q₀) ρ T
      (fun t ↦ g₀ + ∫ s in (0 : ℝ)..t, g' s) u₀ u₁ u₀_s v₀_s aH₀_s) (d : Q) :
    ∃ u_t : ℝ → V, ∃ v_t : ℝ → H, ∃ aDual_t : ℝ → StrongDual ℝ V,
      IsWeakSolution ι (a₀ + aLin q₀) ρ T (fun t ↦ -(aLin d (u₀_s t))) 0 0 u_t v_t aDual_t ∧
      ((linSolMap hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg' d :
        ℝ → V) =ᵐ[volume.restrict (Ioc 0 T)] u_t) := by
  dsimp only [linSolMap, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  have hq₀ : q₀ ∈ Metric.ball q₀ δ := Metric.mem_ball_self hδ
  have ha0_symm : ∀ x y, (a₀ + aLin q₀) x y = (a₀ + aLin q₀) y x :=
    fun x y ↦ congrArg₂ (· + ·) (ha₀_symm x y) (haLin_symm q₀ x y)
  set ex0 := existsUnique_isStrongSolution hT hρ hα hlam hι_inj hι_dense ha0_symm
    (hcoer q₀ hq₀) u₀ u₁ (hw₀ q₀ hq₀) g₀ hg'
  set hsol0 := ex0.choose_spec.choose_spec.choose_spec.1
  have hu_eq := (unique_isStrongSolution hT hρ hα hlam hι_inj hι_dense ha0_symm
    (hcoer q₀ hq₀) hsol0 hsol0_s).1
  set wex := existsUnique_isWeakSolution hT hρ hα hlam hι_inj hι_dense ha0_symm (hcoer q₀ hq₀)
    (0 : V) (0 : H) (MemLp.zero (ε := H)) (-(aLin d u₀)) ((-(aLin d)).comp_memLp' hsol0.1)
  obtain ⟨v_t, aDual_t, hwk, -, -, -, -⟩ := wex.choose_spec
  refine ⟨wex.choose, v_t, aDual_t, hwk.congr_forcing ((ae_restrict_mem measurableSet_Ioc).mono
    fun t ht ↦ ?_), hwk.1.coeFn_toLp⟩
  have hcomm := (-(aLin d)).intervalIntegral_comp_comm
    (intervalIntegrable_of_memLp_Ioc (Ioc_subset_Icc_self ht) hsol0.1)
  simp only [neg_apply] at hcomm
  simp only [Pi.zero_apply, map_zero, zero_add, Function.comp_apply, neg_apply]
  rw [hcomm, ← hu_eq t (Ioc_subset_Icc_self ht), hsol0.2.2.1 t (Ioc_subset_Icc_self ht),
    map_add, neg_add]

omit [UniformConvexSpace V] [CompleteSpace V] [SeparableSpace V] in
private lemma opNorm_affine_ball_le (a₀ : V →L[ℝ] V →L[ℝ] ℝ)
    (aLin : Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) {q₀ d : Q} {δ : ℝ} (hd : ‖d‖ < δ) :
    ‖a₀ + aLin (q₀ + d)‖ ≤ ‖a₀‖ + ‖aLin‖ * (‖q₀‖ + δ) := by
  have h1 : ‖aLin (q₀ + d)‖ ≤ ‖aLin‖ * (‖q₀‖ + δ) :=
    (aLin.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le q₀ d).trans (add_le_add_right hd.le _))
        (norm_nonneg _))
  exact (norm_add_le a₀ _).trans (add_le_add_right h1 _)

omit [UniformConvexSpace V] [SeparableSpace V] in
private lemma strong_diff_weak_sol
    {ι : V →L[ℝ] H} {a₀ : V →L[ℝ] V →L[ℝ] ℝ} {aLin : Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {ρ T : ℝ} (d : Q) {q₀ : Q} {g : ℝ → H} {u₀ u₁ : V}
    {u_q v_q : ℝ → V} {aH_q : ℝ → H} {u₀_s v₀_s : ℝ → V} {aH₀_s : ℝ → H}
    (hq : IsStrongSolution ι (a₀ + aLin (q₀ + d)) ρ T g u₀ u₁ u_q v_q aH_q)
    (h0 : IsStrongSolution ι (a₀ + aLin q₀) ρ T g u₀ u₁ u₀_s v₀_s aH₀_s) :
    IsWeakSolution ι (a₀ + aLin q₀) ρ T (fun s ↦ -(aLin d (u_q s)))
      0 0 (u_q - u₀_s) (ι ∘ (v_q - v₀_s)) (ι.gelfandDual ∘ (aH_q - aH₀_s)) ∧
    IsWeakSolution ι (a₀ + aLin q₀) ρ T
      (fun s ↦ ι.gelfandDual (0 : H) + (-(aLin d u₀) + ∫ r in (0 : ℝ)..s, -(aLin d (v_q r))))
      0 0 (u_q - u₀_s) (ι ∘ (v_q - v₀_s)) (ι.gelfandDual ∘ (aH_q - aH₀_s)) := by
  have hwq := hq.toIsWeakSolution; have hw0 := h0.toIsWeakSolution
  have hraw : IsWeakSolution ι (a₀ + aLin q₀) ρ T (fun s ↦ -(aLin d (u_q s)))
      0 0 (u_q - u₀_s) (ι ∘ (v_q - v₀_s)) (ι.gelfandDual ∘ (aH_q - aH₀_s)) := by
    refine ⟨hwq.1.sub hw0.1, ι.comp_memLp' (hq.1.sub h0.1),
      ι.gelfandDual.comp_memLp' (hq.2.1.sub h0.2.1), fun s hs ↦ ?_, fun s hs ↦ ?_, ?_⟩
    · rw [Pi.sub_apply, map_sub, hwq.2.2.2.1 s hs, hw0.2.2.2.1 s hs, add_sub_add_left_eq_sub,
        map_zero, zero_add, ← intervalIntegral.integral_sub
          (intervalIntegrable_of_memLp_Ioc hs hwq.2.1)
          (intervalIntegrable_of_memLp_Ioc hs hw0.2.1)]
      exact intervalIntegral.integral_congr fun r _ ↦ by
        simp only [Function.comp_apply, Pi.sub_apply, map_sub]
    · rw [Function.comp_apply, Pi.sub_apply, map_sub, map_sub]
      change ι.gelfandDual ((ι ∘ v_q) s) - ι.gelfandDual ((ι ∘ v₀_s) s) = _
      rw [hwq.2.2.2.2.1 s hs, hw0.2.2.2.2.1 s hs, add_sub_add_left_eq_sub,
        map_zero, zero_add, ← intervalIntegral.integral_sub
          (intervalIntegrable_of_memLp_Ioc hs hwq.2.2.1)
          (intervalIntegrable_of_memLp_Ioc hs hw0.2.2.1)]
      exact intervalIntegral.integral_congr fun r _ ↦ by
        simp only [Function.comp_apply, Pi.sub_apply, map_sub]
    · filter_upwards [hwq.2.2.2.2.2, hw0.2.2.2.2.2] with s hsq hs0 φ
      have e1 := hsq φ; have e2 := hs0 φ
      simp only [Function.comp_def, Pi.sub_apply, map_sub, map_add,
        ContinuousLinearMap.gelfandDual_apply, add_apply, sub_apply, neg_apply] at e1 e2 ⊢
      linarith
  refine ⟨hraw, hraw.congr_forcing ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)⟩
  have hcomm := (-(aLin d)).intervalIntegral_comp_comm
    (intervalIntegrable_of_memLp_Ioc (Ioc_subset_Icc_self hs) hq.1)
  simp only [neg_apply] at hcomm
  rw [hq.2.2.1 s (Ioc_subset_Icc_self hs), map_add, neg_add, ← hcomm, map_zero, zero_add]

omit [UniformConvexSpace V] [SeparableSpace V] in
private lemma integrate_strong_solution_zero
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ} {g' : ℝ → H}
    (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    {z z' : ℝ → V} {z'' : ℝ → H}
    (hz : IsStrongSolution ι aForm ρ T g' 0 0 z z' z'') :
    IsStrongSolution ι aForm ρ T (fun t ↦ 0 + ∫ s in (0 : ℝ)..t, g' s)
      0 0 (fun t ↦ ∫ s in (0 : ℝ)..t, z s) z (ι ∘ z') := by
  refine ⟨hz.memLp_displacement, ι.comp_memLp' hz.1, fun _ _ ↦ (zero_add _).symm,
    fun t ht ↦ ?_, (ae_restrict_mem measurableSet_Ioc).mono fun t ht φ ↦ ?_⟩
  · rw [hz.2.2.1 t ht, zero_add, map_zero, zero_add, Function.comp_def]
    exact (ι.intervalIntegral_comp_comm (intervalIntegrable_of_memLp_Ioc ht hz.1)).symm
  · have htI := Ioc_subset_Icc_self ht
    have hwk := hz.toIsWeakSolution
    have hint := integrate_weak_variational_eq (ι.gelfandDual.comp_memLp' hg')
      hwk.2.2.1 hwk.1 hwk.2.2.2.2.2 htI φ
    have h1 : (∫ s in (0 : ℝ)..t, ι.gelfandDual (z'' s)) φ = ⟪ι (z' t), ι φ⟫_ℝ := by
      rw [ι.gelfandDual.intervalIntegral_comp_comm (intervalIntegrable_of_memLp_Ioc htI hz.2.1),
        ContinuousLinearMap.gelfandDual_apply, hz.2.2.2.1 t htI, map_zero, zero_add]
    have h2 : (∫ s in (0 : ℝ)..t, ι.gelfandDual (g' s)) φ =
        ⟪0 + ∫ s in (0 : ℝ)..t, g' s, ι φ⟫_ℝ := by
      rw [zero_add,
        ι.gelfandDual.intervalIntegral_comp_comm (intervalIntegrable_of_memLp_Ioc htI hg'),
        ContinuousLinearMap.gelfandDual_apply]
    dsimp only [Function.comp_apply] at hint ⊢
    rw [h1, h2] at hint; exact hint

/-- **Unconditional Fréchet differentiability of `affineStrongSolH` into `L²(0, T; H)`** at `q₀`
under `H¹(0, T; H)` forcing and compatible initial data uniformly bounded on `Metric.ball q₀ δ`,
proved under pure standard Lean axioms by integrating the error equation in time. -/
theorem hasFDerivAt_affineWeakSol_L2H
    {ι : V →L[ℝ] H} {a₀ : V →L[ℝ] V →L[ℝ] ℝ} {aLin : Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha₀_symm : ∀ x y, a₀ x y = a₀ y x) (haLin_symm : ∀ d x y, aLin d x y = aLin d y x)
    {q₀ : Q} {δ : ℝ} (hδ : 0 < δ)
    (hcoer : ∀ q ∈ Metric.ball q₀ δ, ∀ x, α * ‖x‖ ^ 2 ≤ (a₀ + aLin q) x x + lam * ‖ι x‖ ^ 2)
    (u₀ u₁ : V) (w₀ : Q → H)
    (hw₀_eq : ∀ q ∈ Metric.ball q₀ δ, ∀ φ : V, (a₀ + aLin q) u₀ φ = ⟪w₀ q, ι φ⟫_ℝ)
    (hw₀_bd : ∃ Mw₀ : ℝ, ∀ q ∈ Metric.ball q₀ δ, ‖w₀ q‖ ≤ Mw₀)
    (g₀ : H) {g' : ℝ → H} (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T))) :
    HasFDerivAt
      (affineStrongSolH hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer u₀ u₁
        (fun q hq ↦ ⟨w₀ q, hw₀_eq q hq⟩) g₀ hg')
      (linSolMapH hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer u₀ u₁
        (fun q hq ↦ ⟨w₀ q, hw₀_eq q hq⟩) g₀ hg')
      q₀ := by
  set μ := volume.restrict (Ioc (0 : ℝ) T)
  set hw₀ : ∀ q ∈ Metric.ball q₀ δ, ∃ w : H, ∀ φ : V, (a₀ + aLin q) u₀ φ = ⟪w, ι φ⟫_ℝ :=
    fun q hq ↦ ⟨w₀ q, hw₀_eq q hq⟩
  have hq₀ : q₀ ∈ Metric.ball q₀ δ := Metric.mem_ball_self hδ
  set ha0_symm : ∀ x y, (a₀ + aLin q₀) x y = (a₀ + aLin q₀) y x :=
    fun x y ↦ by simp [ha₀_symm x y, haLin_symm q₀ x y]
  obtain ⟨Mw₀, hMw₀⟩ := hw₀_bd
  let A_max := ‖a₀‖ + ‖aLin‖ * (‖q₀‖ + δ)
  let C_ball := energyEstimateConst ‖ι‖ A_max ρ α lam T
  have hg'_nn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖g' t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  let E_unif := C_ball *
    (ρ * (ρ⁻¹ * (‖g₀‖ + max Mw₀ 0)) ^ 2 + ‖u₁‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖g' t‖ ^ 2)
  have hE_unif_nn : 0 ≤ E_unif :=
    mul_nonneg (energyEstimateConst_pos _ _ _ _ _ _).le (by positivity)
  let M_v := Real.sqrt ((2 / α) * E_unif)
  let C₀ := energyEstimateConst ‖ι‖ ‖a₀ + aLin q₀‖ ρ α lam T
  have hC₀_nn : 0 ≤ C₀ := (energyEstimateConst_pos _ _ _ _ _ _).le
  let C_r := Real.sqrt ((2 / α) * C₀ * (‖aLin‖ ^ 2 * (‖u₀‖ ^ 2 + T * M_v ^ 2)))
  let C_H := Real.sqrt (ρ⁻¹ * (C₀ * T * (‖aLin‖ * C_r) ^ 2))
  obtain ⟨u₀_s, v₀_s, aH₀_s, hsol0, -, -, -, hu₀_ae⟩ := affineStrongSolU_spec hT hρ hα hlam hι_inj
    hι_dense ha₀_symm haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg' hq₀
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine isLittleO_of_norm_le_const_mul_sq hδ (K := Real.sqrt T * C_H) fun d hd ↦ ?_
  have hqd : q₀ + d ∈ Metric.ball q₀ δ := by
    rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  obtain ⟨u_q, v_q, aH_q, hsolq, -, -, hstabq, huq_ae⟩ := affineStrongSolU_spec hT hρ hα hlam hι_inj
    hι_dense ha₀_symm haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg' hqd
  obtain ⟨u_t, v_t, aDual_t, hsolt, hut_ae⟩ := linSolMap_spec hT hρ hα hlam hι_inj hι_dense
    ha₀_symm haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg' hsol0 d
  have hvq_bd : ∀ s ∈ Icc (0 : ℝ) T, ‖v_q s‖ ≤ M_v := fun s hs ↦ by
    have hwq_bd : ‖ρ⁻¹ • (g₀ - w₀ (q₀ + d))‖ ≤ ρ⁻¹ * (‖g₀‖ + max Mw₀ 0) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add_right ((hMw₀ _ hqd).trans (le_max_left _ _)) _)) (inv_nonneg.mpr hρ.le)
    have hst := hstabq (w₀ (q₀ + d)) (hw₀_eq _ hqd) s hs
    have hnn : 0 ≤ ρ * ‖aH_q s‖ ^ 2 := by positivity
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwq_bd 2) hρ.le
    have hsq_le : (α / 2) * ‖v_q s‖ ^ 2 ≤ E_unif * 1 ^ 2 := by
      have h1 : (α / 2) * ‖v_q s‖ ^ 2 ≤
          energyEstimateConst ‖ι‖ ‖a₀ + aLin (q₀ + d)‖ ρ α lam T *
            (ρ * ‖ρ⁻¹ • (g₀ - w₀ (q₀ + d))‖ ^ 2 + ‖u₁‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖g' t‖ ^ 2) := by
        linarith
      have h2 : energyEstimateConst ‖ι‖ ‖a₀ + aLin (q₀ + d)‖ ρ α lam T *
            (ρ * ‖ρ⁻¹ • (g₀ - w₀ (q₀ + d))‖ ^ 2 + ‖u₁‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖g' t‖ ^ 2) ≤
          E_unif :=
        mul_le_mul (energyEstimateConst_mono_normA (opNorm_affine_ball_le a₀ aLin hd))
          (by linarith) (by positivity) (energyEstimateConst_pos _ _ _ _ _ _).le
      simpa only [one_pow, mul_one] using h1.trans h2
    simpa only [M_v, abs_norm, abs_one, mul_one, inv_div] using
      norm_le_sqrt_div_of_mul_sq_le (by positivity : 0 < α / 2) hE_unif_nn hsq_le
  obtain ⟨hdiff_raw, hdiff_h1⟩ := strong_diff_weak_sol d hsolq hsol0
  have hr_bd : ∀ s ∈ Icc (0 : ℝ) T, ‖(u_q - u₀_s) s‖ ≤ C_r * ‖d‖ := fun s hs ↦ by
    have hbd := (energy_bound_of_isWeakSolution hT hρ hα hlam hι_inj hι_dense ha0_symm
      (hcoer q₀ hq₀) (MemLp.zero (ε := H)) (-(aLin d u₀))
      ((-(aLin d)).comp_memLp' hsolq.1) hdiff_h1).2.2 s hs
    have h0_le : ‖-(aLin d u₀)‖ ^ 2 ≤ ‖aLin‖ ^ 2 * ‖u₀‖ ^ 2 * ‖d‖ ^ 2 := by
      have h1 : ‖-(aLin d u₀)‖ ≤ ‖aLin‖ * ‖u₀‖ * ‖d‖ := by
        simpa [norm_neg, mul_comm, mul_left_comm, mul_assoc] using ((aLin d).le_opNorm u₀).trans
          (mul_le_mul_of_nonneg_right (aLin.le_opNorm d) (norm_nonneg _))
      simpa [mul_pow, mul_assoc] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h'_le := integral_aLin_sq_le aLin hT.le d hsolq.1 hvq_bd
    have hnn : 0 ≤ ρ * ‖ι ((v_q - v₀_s) s)‖ ^ 2 := by positivity
    simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, mul_zero,
      intervalIntegral.integral_zero, add_zero, zero_add, Function.comp_apply] at hbd
    change _ ≤ C₀ * _ at hbd
    have hsum : ‖-(aLin d u₀)‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖(-(aLin d)) (v_q t)‖ ^ 2 ≤
        ‖aLin‖ ^ 2 * (‖u₀‖ ^ 2 + T * M_v ^ 2) * ‖d‖ ^ 2 :=
      (add_le_add h0_le h'_le).trans_eq (by ring)
    have hsq : (α / 2) * ‖(u_q - u₀_s) s‖ ^ 2 ≤
        (C₀ * (‖aLin‖ ^ 2 * (‖u₀‖ ^ 2 + T * M_v ^ 2))) * ‖d‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hsum hC₀_nn]
    simpa only [C_r, abs_norm, inv_div, mul_assoc] using
      norm_le_sqrt_div_of_mul_sq_le (by positivity : 0 < α / 2) (by positivity) hsq
  let e := u_q - u₀_s - u_t
  let w_e := (ι ∘ (v_q - v₀_s)) - v_t
  let aDual_e := (ι.gelfandDual ∘ (aH_q - aH₀_s)) - aDual_t
  have herr_sub : IsWeakSolution ι (a₀ + aLin q₀) ρ T
      ((fun s ↦ -(aLin d (u_q s))) - (fun s ↦ -(aLin d (u₀_s s)))) 0 0 e w_e aDual_e := by
    simpa only [sub_self] using hdiff_raw.sub hsolt
  have herr : IsWeakSolution ι (a₀ + aLin q₀) ρ T (fun s ↦ -(aLin d (u_q s - u₀_s s)))
      0 0 e w_e aDual_e :=
    herr_sub.congr_forcing (Eventually.of_forall fun s ↦ by
      ext φ; simp only [Pi.sub_apply, sub_apply, neg_apply, map_sub]; ring)
  let W : ℝ → V := fun t ↦ ∫ s in (0 : ℝ)..t, e s
  have hW_sol : IsWeakSolution ι (a₀ + aLin q₀) ρ T
      (fun t ↦ ι.gelfandDual (0 : H) + (0 + ∫ s in (0 : ℝ)..t, -(aLin d ((u_q - u₀_s) s))))
      0 0 W (ι ∘ e) (ι.gelfandDual ∘ w_e) := by
    refine ⟨memLp_two_of_continuousOn_Icc (continuousOn_primitive_of_memLp_Ioc hT.le herr.1),
      ι.comp_memLp' herr.1, ι.gelfandDual.comp_memLp' herr.2.1, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
    · simp only [W, map_zero, zero_add, Function.comp_def]
      exact (ι.intervalIntegral_comp_comm (intervalIntegrable_of_memLp_Ioc ht herr.1)).symm
    · simp only [Function.comp_def, map_zero, zero_add]
      rw [herr.2.2.2.1 t ht, map_zero, zero_add]
      exact (ι.gelfandDual.intervalIntegral_comp_comm
        (intervalIntegrable_of_memLp_Ioc ht herr.2.1)).symm
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht φ ↦ ?_
      have htI := Ioc_subset_Icc_self ht
      have hwe := congr($(herr.2.2.2.2.1 t htI) φ); simp only [map_zero, zero_add] at hwe
      have hint := integrate_weak_variational_eq ((-(aLin d)).comp_memLp' hdiff_h1.1)
        herr.2.2.1 herr.1 herr.2.2.2.2.2 htI φ
      simp only [Function.comp_def, map_zero, zero_add] at hint ⊢; rw [hwe]; exact hint
  have hιe_bd : ∀ s ∈ Icc (0 : ℝ) T, ‖ι (e s)‖ ≤ C_H * ‖d‖ ^ 2 := fun s hs ↦ by
    have hbd := (energy_bound_of_isWeakSolution hT hρ hα hlam hι_inj hι_dense ha0_symm
      (hcoer q₀ hq₀) (MemLp.zero (ε := H)) (0 : StrongDual ℝ V)
      ((-(aLin d)).comp_memLp' hdiff_h1.1) hW_sol).2.2 s hs
    have h'_le := integral_aLin_sq_le aLin hT.le d hdiff_h1.1 hr_bd
    have hnn : 0 ≤ (α / 2) * ‖W s‖ ^ 2 := by positivity
    simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, mul_zero,
      intervalIntegral.integral_zero, add_zero, zero_add, Function.comp_apply] at hbd
    change _ ≤ C₀ * _ at hbd
    have hsq : ρ * ‖ι (e s)‖ ^ 2 ≤ (C₀ * T * (‖aLin‖ * C_r) ^ 2) * (‖d‖ ^ 2) ^ 2 := by
      have h1 : ρ * ‖ι (e s)‖ ^ 2 ≤
          C₀ * ∫ t in (0 : ℝ)..T, ‖(-(aLin d)) ((u_q - u₀_s) t)‖ ^ 2 := by linarith
      exact h1.trans ((mul_le_mul_of_nonneg_left h'_le hC₀_nn).trans_eq (by ring))
    simpa only [C_H, abs_norm, abs_pow, mul_assoc] using
      norm_le_sqrt_div_of_mul_sq_le hρ (by positivity) hsq
  have hsub_ae : ((affineStrongSolH hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer
      u₀ u₁ hw₀ g₀ hg' (q₀ + d) - affineStrongSolH hT hρ hα hlam hι_inj hι_dense ha₀_symm
      haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg' q₀ - linSolMapH hT hρ hα hlam hι_inj hι_dense
      ha₀_symm haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg' d : Lp H 2 μ) : ℝ → H) =ᵐ[μ]
      fun t ↦ ι (e t) := by
    simp only [affineStrongSolH_eq, linSolMapH_apply]
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
    rw [show (ι.compLp (affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer
        u₀ u₁ hw₀ g₀ hg' (q₀ + d)) - ι.compLp (affineStrongSolU hT hρ hα hlam hι_inj hι_dense
        ha₀_symm haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg' q₀) - ι.compLp (linSolMap hT hρ hα hlam
        hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg' d)) =
        ι.compLp (affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer
          u₀ u₁ hw₀ g₀ hg' (q₀ + d) - affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm
          haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg' q₀ - linSolMap hT hρ hα hlam hι_inj hι_dense
          ha₀_symm haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg' d) by
      change (ι.compLpₗ 2 μ _) - (ι.compLpₗ 2 μ _) - (ι.compLpₗ 2 μ _) = (ι.compLpₗ 2 μ _)
      rw [← map_sub, ← map_sub]]
    filter_upwards [ι.coeFn_compLp' _,
      Lp.coeFn_sub (affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer
        u₀ u₁ hw₀ g₀ hg' (q₀ + d) - affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm
        haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg' q₀) (linSolMap hT hρ hα hlam hι_inj hι_dense
        ha₀_symm haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg' d),
      Lp.coeFn_sub (affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer
        u₀ u₁ hw₀ g₀ hg' (q₀ + d)) (affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm
        haLin_symm hδ hcoer u₀ u₁ hw₀ g₀ hg' q₀),
      huq_ae, hu₀_ae, hut_ae] with t hc hs1 hs2 h1 h2 h3
    rw [hc, hs1, Pi.sub_apply, hs2, Pi.sub_apply, h1, h2, h3]; rfl
  exact (norm_Lp_le_sqrt_mul_of_ae_eq hT.le (by positivity) hsub_ae hιe_bd).trans_eq (by ring)

/-- For `T ≥ 0`, a constant `g₁ : H`, and `g'' ∈ L²(0, T; H)`, the primitive trajectory
`t ↦ g₁ + ∫₀ᵗ g''` lies in `L²(0, T; H)`. -/
theorem memLp_const_add_primitive_H {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (g₁ : E) {g'' : ℝ → E}
    (hg'' : MemLp g'' 2 (volume.restrict (Ioc 0 T))) :
    MemLp (fun t ↦ g₁ + ∫ s in (0 : ℝ)..t, g'' s) 2 (volume.restrict (Ioc 0 T)) :=
  memLp_two_of_continuousOn_Icc
    (continuousOn_const.add (continuousOn_primitive_of_memLp_Ioc hT hg''))

/-- **Unconditional Fréchet differentiability of `affineStrongSolU` into `L²(0, T; V)`** at `q₀`
for zero initial data `(u₀, u₁) = (0, 0)` and $H^2(0, T; H)$ forcing
`g(t) = ∫₀ᵗ (g₁ + ∫₀ˢ g'')`, proved under pure standard Lean axioms by differentiating the
parameter difference in time to obtain `‖u'(q₀ + d) - u'(q₀)‖_{L^∞(V)} = O(‖d‖)` and applying the
$H^1(V^*)$ energy bound directly to `e = u(q₀ + d) - u(q₀) - u_tilde(d)`. -/
theorem hasFDerivAt_affineStrongSol_V
    {ι : V →L[ℝ] H} {a₀ : V →L[ℝ] V →L[ℝ] ℝ} {aLin : Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha₀_symm : ∀ x y, a₀ x y = a₀ y x) (haLin_symm : ∀ d x y, aLin d x y = aLin d y x)
    {q₀ : Q} {δ : ℝ} (hδ : 0 < δ)
    (hcoer : ∀ q ∈ Metric.ball q₀ δ, ∀ x, α * ‖x‖ ^ 2 ≤ (a₀ + aLin q) x x + lam * ‖ι x‖ ^ 2)
    (g₁ : H) {g'' : ℝ → H} (hg'' : MemLp g'' 2 (volume.restrict (Ioc 0 T))) :
    let hw₀ : ∀ q ∈ Metric.ball q₀ δ, ∃ w₀ : H, ∀ φ : V, (a₀ + aLin q) 0 φ = ⟪w₀, ι φ⟫_ℝ :=
      fun _ _ ↦ ⟨0, fun _ ↦ by simp only [map_zero, zero_apply, inner_zero_left]⟩
    let hg' : MemLp (fun t ↦ g₁ + ∫ s in (0 : ℝ)..t, g'' s) 2 (volume.restrict (Ioc 0 T)) :=
      memLp_const_add_primitive_H hT.le g₁ hg''
    HasFDerivAt
      (affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer 0 0 hw₀ 0 hg')
      (linSolMap hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer 0 0 hw₀ 0 hg')
      q₀ := by
  intro hw₀ hg'
  set μ := volume.restrict (Ioc (0 : ℝ) T)
  have hq₀ : q₀ ∈ Metric.ball q₀ δ := Metric.mem_ball_self hδ
  set ha0_symm : ∀ x y, (a₀ + aLin q₀) x y = (a₀ + aLin q₀) y x :=
    fun x y ↦ by simp [ha₀_symm x y, haLin_symm q₀ x y]
  let g' : ℝ → H := fun t ↦ g₁ + ∫ s in (0 : ℝ)..t, g'' s
  let A_max := ‖a₀‖ + ‖aLin‖ * (‖q₀‖ + δ)
  let C_ball := energyEstimateConst ‖ι‖ A_max ρ α lam T
  have hg''_nn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖g'' t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  let E_unif_z := C_ball * (ρ * ‖ρ⁻¹ • g₁‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖g'' t‖ ^ 2)
  have hE_unif_nn : 0 ≤ E_unif_z :=
    mul_nonneg (energyEstimateConst_pos _ _ _ _ _ _).le (by positivity)
  let M_z' := Real.sqrt ((2 / α) * E_unif_z)
  let C₀ := energyEstimateConst ‖ι‖ ‖a₀ + aLin q₀‖ ρ α lam T
  have hC₀_nn : 0 ≤ C₀ := (energyEstimateConst_pos _ _ _ _ _ _).le
  let C_v := Real.sqrt ((2 / α) * C₀ * T * (‖aLin‖ * M_z') ^ 2)
  let C_V := Real.sqrt ((2 / α) * C₀ * T * (‖aLin‖ * C_v) ^ 2)
  obtain ⟨z₀, z'₀, z''₀, hz₀_sol, -, -, -⟩ := existsUnique_isStrongSolution hT hρ hα hlam hι_inj
    hι_dense ha0_symm (hcoer q₀ hq₀) 0 0 (hw₀ q₀ hq₀) g₁ hg''
  obtain ⟨u₀_s, v₀_s, aH₀_s, hsol0, -, -, -, hu₀_ae⟩ := affineStrongSolU_spec hT hρ hα hlam hι_inj
    hι_dense ha₀_symm haLin_symm hδ hcoer 0 0 hw₀ 0 hg' hq₀
  have hv₀_eq : ∀ t ∈ Icc (0 : ℝ) T, v₀_s t = z₀ t :=
    (unique_isStrongSolution hT hρ hα hlam hι_inj hι_dense ha0_symm (hcoer q₀ hq₀) hsol0
      (integrate_strong_solution_zero hg' hz₀_sol)).2.1
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine isLittleO_of_norm_le_const_mul_sq hδ (K := Real.sqrt T * C_V) fun d hd ↦ ?_
  have hqd : q₀ + d ∈ Metric.ball q₀ δ := by
    rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  set haq_symm : ∀ x y, (a₀ + aLin (q₀ + d)) x y = (a₀ + aLin (q₀ + d)) y x :=
    fun x y ↦ by simp [ha₀_symm x y, haLin_symm q₀ x y, haLin_symm d x y]
  obtain ⟨z_q, z'_q, z''_q, hzq_sol, -, -, hz'_stab, -⟩ := existsUnique_isStrongSolution hT hρ hα
    hlam hι_inj hι_dense haq_symm (hcoer (q₀ + d) hqd) 0 0 (hw₀ (q₀ + d) hqd) g₁ hg''
  obtain ⟨u_q, v_q, aH_q, hsolq, -, -, -, huq_ae⟩ :=
    affineStrongSolU_spec hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer
      0 0 hw₀ 0 hg' hqd
  obtain ⟨u_t, v_t, aDual_t, hsolt, hut_ae⟩ :=
    linSolMap_spec hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer 0 0 hw₀ 0 hg' hsol0 d
  have hvq_eq : ∀ t ∈ Icc (0 : ℝ) T, v_q t = z_q t :=
    (unique_isStrongSolution hT hρ hα hlam hι_inj hι_dense haq_symm (hcoer (q₀ + d) hqd) hsolq
      (integrate_strong_solution_zero hg' hzq_sol)).2.1
  have hz'q_bd : ∀ s ∈ Icc (0 : ℝ) T, ‖z'_q s‖ ≤ M_z' := fun s hs ↦ by
    have hst := hz'_stab 0 (fun _ ↦ by simp) s hs
    have hnn : 0 ≤ ρ * ‖z''_q s‖ ^ 2 := by positivity
    simp only [sub_zero, norm_zero, zero_pow two_ne_zero, add_zero] at hst
    have hsq : (α / 2) * ‖z'_q s‖ ^ 2 ≤ E_unif_z * 1 ^ 2 := by
      have h1 : (α / 2) * ‖z'_q s‖ ^ 2 ≤
          energyEstimateConst ‖ι‖ ‖a₀ + aLin (q₀ + d)‖ ρ α lam T *
            (ρ * ‖ρ⁻¹ • g₁‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖g'' t‖ ^ 2) := by linarith
      have h2 : energyEstimateConst ‖ι‖ ‖a₀ + aLin (q₀ + d)‖ ρ α lam T *
            (ρ * ‖ρ⁻¹ • g₁‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖g'' t‖ ^ 2) ≤ E_unif_z :=
        mul_le_mul_of_nonneg_right
          (energyEstimateConst_mono_normA (opNorm_affine_ball_le a₀ aLin hd))
          (by positivity)
      simpa only [one_pow, mul_one] using h1.trans h2
    simpa only [M_z', abs_norm, abs_one, mul_one, inv_div] using
      norm_le_sqrt_div_of_mul_sq_le (by positivity : 0 < α / 2) hE_unif_nn hsq
  have hv_diff_bd : ∀ s ∈ Icc (0 : ℝ) T, ‖(v_q - v₀_s) s‖ ≤ C_v * ‖d‖ := fun s hs ↦ by
    obtain ⟨-, hz_diff_h1⟩ := strong_diff_weak_sol d hzq_sol hz₀_sol
    have hbd := (energy_bound_of_isWeakSolution hT hρ hα hlam hι_inj hι_dense ha0_symm
      (hcoer q₀ hq₀) (MemLp.zero (ε := H)) (0 : StrongDual ℝ V)
      ((-(aLin d)).comp_memLp' hzq_sol.1)
      (by simpa only [Pi.zero_apply, map_zero, neg_zero, Function.comp_apply,
        neg_apply] using hz_diff_h1)).2.2 s hs
    have h'_le := integral_aLin_sq_le aLin hT.le d hzq_sol.1 hz'q_bd
    have hnn : 0 ≤ ρ * ‖ι ((z'_q - z'₀) s)‖ ^ 2 := by positivity
    simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, mul_zero,
      intervalIntegral.integral_zero, add_zero, zero_add, Function.comp_apply] at hbd
    change _ ≤ C₀ * _ at hbd
    have hsq : (α / 2) * ‖(z_q - z₀) s‖ ^ 2 ≤ (C₀ * T * (‖aLin‖ * M_z') ^ 2) * ‖d‖ ^ 2 := by
      have h1 : (α / 2) * ‖(z_q - z₀) s‖ ^ 2 ≤
          C₀ * ∫ t in (0 : ℝ)..T, ‖(-(aLin d)) (z'_q t)‖ ^ 2 := by linarith
      exact h1.trans ((mul_le_mul_of_nonneg_left h'_le hC₀_nn).trans_eq (by ring))
    rw [Pi.sub_apply, hvq_eq s hs, hv₀_eq s hs]
    simpa only [C_v, Pi.sub_apply, abs_norm, inv_div, mul_assoc] using
      norm_le_sqrt_div_of_mul_sq_le (by positivity : 0 < α / 2) (by positivity) hsq
  obtain ⟨hdiff_raw, -⟩ := strong_diff_weak_sol d hsolq hsol0
  let e := u_q - u₀_s - u_t
  have herr_sub : IsWeakSolution ι (a₀ + aLin q₀) ρ T
      ((fun s ↦ -(aLin d (u_q s))) - (fun s ↦ -(aLin d (u₀_s s))))
      0 0 e ((ι ∘ (v_q - v₀_s)) - v_t) ((ι.gelfandDual ∘ (aH_q - aH₀_s)) - aDual_t) := by
    simpa only [sub_self] using hdiff_raw.sub hsolt
  have herr_h1 : IsWeakSolution ι (a₀ + aLin q₀) ρ T
      (fun s ↦ ι.gelfandDual (0 : H) + (0 + ∫ r in (0 : ℝ)..s, -(aLin d ((v_q - v₀_s) r))))
      0 0 e ((ι ∘ (v_q - v₀_s)) - v_t) ((ι.gelfandDual ∘ (aH_q - aH₀_s)) - aDual_t) := by
    refine herr_sub.congr_forcing ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    have hsI := Ioc_subset_Icc_self hs
    have hsub_u : u_q s - u₀_s s = ∫ r in (0 : ℝ)..s, (v_q - v₀_s) r := by
      rw [hsolq.2.2.1 s hsI, hsol0.2.2.1 s hsI, zero_add, zero_add,
        ← intervalIntegral.integral_sub (intervalIntegrable_of_memLp_Ioc hsI hsolq.1)
          (intervalIntegrable_of_memLp_Ioc hsI hsol0.1)]; rfl
    have hcomm := (-(aLin d)).intervalIntegral_comp_comm
      (intervalIntegrable_of_memLp_Ioc hsI (hsolq.1.sub hsol0.1))
    simp only [neg_apply] at hcomm
    ext φ
    have hLHS : (((fun s ↦ -(aLin d (u_q s))) - (fun s ↦ -(aLin d (u₀_s s)))) s) φ =
        (-(aLin d (u_q s - u₀_s s))) φ := by
      simp only [Pi.sub_apply, sub_apply, neg_apply, map_sub]; ring
    rw [hLHS, hsub_u, ← hcomm, map_zero, zero_add, zero_add]
  have he_bd : ∀ s ∈ Icc (0 : ℝ) T, ‖e s‖ ≤ C_V * ‖d‖ ^ 2 := fun s hs ↦ by
    have hbd := (energy_bound_of_isWeakSolution hT hρ hα hlam hι_inj hι_dense ha0_symm
      (hcoer q₀ hq₀) (MemLp.zero (ε := H)) (0 : StrongDual ℝ V)
      ((-(aLin d)).comp_memLp' (hsolq.1.sub hsol0.1)) herr_h1).2.2 s hs
    have h'_le := integral_aLin_sq_le aLin hT.le d (hsolq.1.sub hsol0.1) hv_diff_bd
    simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, mul_zero,
      intervalIntegral.integral_zero, add_zero, zero_add, Function.comp_apply] at hbd
    change _ ≤ C₀ * _ at hbd
    have hnn : 0 ≤ ρ * ‖(ι ((v_q - v₀_s) s) - v_t s)‖ ^ 2 := by positivity
    have hbd' : ρ * ‖(ι ((v_q - v₀_s) s) - v_t s)‖ ^ 2 + (α / 2) * ‖e s‖ ^ 2 ≤
        C₀ * ∫ t in (0 : ℝ)..T, ‖(-(aLin d)) ((v_q - v₀_s) t)‖ ^ 2 := hbd
    have hsq : (α / 2) * ‖e s‖ ^ 2 ≤ (C₀ * T * (‖aLin‖ * C_v) ^ 2) * (‖d‖ ^ 2) ^ 2 := by
      have h1 : (α / 2) * ‖e s‖ ^ 2 ≤
          C₀ * ∫ t in (0 : ℝ)..T, ‖(-(aLin d)) ((v_q - v₀_s) t)‖ ^ 2 := by linarith
      exact h1.trans ((mul_le_mul_of_nonneg_left h'_le hC₀_nn).trans_eq (by ring))
    simpa only [C_V, abs_norm, abs_pow, inv_div, mul_assoc] using
      norm_le_sqrt_div_of_mul_sq_le (by positivity : 0 < α / 2) (by positivity) hsq
  have hsub_ae : ((affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer
      0 0 hw₀ 0 hg' (q₀ + d) - affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm
      haLin_symm hδ hcoer 0 0 hw₀ 0 hg' q₀ - linSolMap hT hρ hα hlam hι_inj hι_dense ha₀_symm
      haLin_symm hδ hcoer 0 0 hw₀ 0 hg' d : Lp V 2 μ) : ℝ → V) =ᵐ[μ] e := by
    filter_upwards [Lp.coeFn_sub (affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm
        hδ hcoer 0 0 hw₀ 0 hg' (q₀ + d) - affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm
        haLin_symm hδ hcoer 0 0 hw₀ 0 hg' q₀) (linSolMap hT hρ hα hlam hι_inj hι_dense ha₀_symm
        haLin_symm hδ hcoer 0 0 hw₀ 0 hg' d),
      Lp.coeFn_sub (affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer
        0 0 hw₀ 0 hg' (q₀ + d)) (affineStrongSolU hT hρ hα hlam hι_inj hι_dense ha₀_symm
        haLin_symm hδ hcoer 0 0 hw₀ 0 hg' q₀), huq_ae, hu₀_ae, hut_ae] with t hs1 hs2 h1 h2 h3
    rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, h1, h2, h3]; rfl
  exact (norm_Lp_le_sqrt_mul_of_ae_eq hT.le (by positivity) hsub_ae he_bd).trans_eq (by ring)

/-- **$H^1((0, T]; V)$ primitive representation of `linSolMap d`** under zero initial data
`(u₀, u₁) = (0, 0)` and $H^2((0, T]; H)$ forcing `g(t) = ∫₀ᵗ (g₁ + ∫₀ˢ g'')`: for every direction
`d : Q`, there exists `w_d ∈ L²((0, T]; V)` such that `linSolMap ... d =ᵐ fun t ↦ ∫₀ᵗ w_d`. -/
theorem linSolMap_has_H1V_rep
    {ι : V →L[ℝ] H} {a₀ : V →L[ℝ] V →L[ℝ] ℝ} {aLin : Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha₀_symm : ∀ x y, a₀ x y = a₀ y x) (haLin_symm : ∀ d x y, aLin d x y = aLin d y x)
    {q₀ : Q} {δ : ℝ} (hδ : 0 < δ)
    (hcoer : ∀ q ∈ Metric.ball q₀ δ, ∀ x, α * ‖x‖ ^ 2 ≤ (a₀ + aLin q) x x + lam * ‖ι x‖ ^ 2)
    (g₁ : H) {g'' : ℝ → H} (hg'' : MemLp g'' 2 (volume.restrict (Ioc 0 T))) (d : Q) :
    let hw₀ : ∀ q ∈ Metric.ball q₀ δ, ∃ w₀ : H, ∀ φ : V, (a₀ + aLin q) 0 φ = ⟪w₀, ι φ⟫_ℝ :=
      fun _ _ ↦ ⟨0, fun _ ↦ by simp only [map_zero, zero_apply, inner_zero_left]⟩
    let hg' : MemLp (fun t ↦ g₁ + ∫ s in (0 : ℝ)..t, g'' s) 2 (volume.restrict (Ioc 0 T)) :=
      memLp_const_add_primitive_H hT.le g₁ hg''
    ∃ w_d : ℝ → V, MemLp w_d 2 (volume.restrict (Ioc 0 T)) ∧
      ((linSolMap hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer 0 0 hw₀ 0 hg' d :
        ℝ → V) =ᵐ[volume.restrict (Ioc 0 T)] fun t ↦ ∫ s in (0 : ℝ)..t, w_d s) := by
  intro hw₀ hg'
  set μ := volume.restrict (Ioc (0 : ℝ) T)
  have hq₀ : q₀ ∈ Metric.ball q₀ δ := Metric.mem_ball_self hδ
  set ha0_symm : ∀ x y, (a₀ + aLin q₀) x y = (a₀ + aLin q₀) y x :=
    fun x y ↦ by simp [ha₀_symm x y, haLin_symm q₀ x y]
  obtain ⟨z₀, z'₀, z''₀, hz₀_sol, -, -, -, -⟩ := existsUnique_isStrongSolution hT hρ hα hlam hι_inj
    hι_dense ha0_symm (hcoer q₀ hq₀) 0 0 (hw₀ q₀ hq₀) g₁ hg''
  have hsol0 := integrate_strong_solution_zero hg' hz₀_sol
  obtain ⟨u_t, v_t, aDual_t, hsolt, hut_ae⟩ :=
    linSolMap_spec hT hρ hα hlam hι_inj hι_dense ha₀_symm haLin_symm hδ hcoer 0 0 hw₀ 0 hg' hsol0 d
  obtain ⟨w_d, v_w, aDual_w, hwk_raw, -, -, -, -⟩ :=
    existsUnique_isWeakSolution hT hρ hα hlam hι_inj hι_dense ha0_symm (hcoer q₀ hq₀) (0 : V)
      (0 : H) (MemLp.zero (ε := H)) (0 : StrongDual ℝ V) ((-(aLin d)).comp_memLp' hz₀_sol.1)
  have hwk_w : IsWeakSolution ι (a₀ + aLin q₀) ρ T (fun t ↦ -(aLin d (z₀ t)))
      0 0 w_d v_w aDual_w := by
    refine hwk_raw.congr_forcing ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    have htI := Ioc_subset_Icc_self ht
    have hcomm := (-(aLin d)).intervalIntegral_comp_comm
      (intervalIntegrable_of_memLp_Ioc htI hz₀_sol.1)
    simp only [Pi.zero_apply, map_zero, zero_add, Function.comp_apply, neg_apply] at hcomm ⊢
    rw [hcomm, hz₀_sol.2.2.1 t htI, zero_add]
  let hat_u : ℝ → V := fun t ↦ ∫ s in (0 : ℝ)..t, w_d s
  let hat_v : ℝ → H := fun t ↦ ι (w_d t)
  let hat_aDual : ℝ → StrongDual ℝ V := fun t ↦ ι.gelfandDual (v_w t)
  have hhat_sol : IsWeakSolution ι (a₀ + aLin q₀) ρ T
      (fun t ↦ -(aLin d (∫ s in (0 : ℝ)..t, z₀ s))) 0 0 hat_u hat_v hat_aDual := by
    refine ⟨memLp_two_of_continuousOn_Icc (continuousOn_primitive_of_memLp_Ioc hT.le hwk_w.1),
      ι.comp_memLp' hwk_w.1, ι.gelfandDual.comp_memLp' hwk_w.2.1, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
    · simp only [hat_u, hat_v, map_zero, zero_add]
      exact (ι.intervalIntegral_comp_comm (intervalIntegrable_of_memLp_Ioc ht hwk_w.1)).symm
    · simp only [hat_v, hat_aDual, map_zero, zero_add]
      have hvw := hwk_w.2.2.2.1 t ht; simp only [map_zero, zero_add] at hvw
      rw [hvw]
      exact (ι.gelfandDual.intervalIntegral_comp_comm
        (intervalIntegrable_of_memLp_Ioc ht hwk_w.2.1)).symm
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht φ ↦ ?_
      have htI := Ioc_subset_Icc_self ht
      have hint := integrate_weak_variational_eq
        ((-(aLin d)).comp_memLp' hz₀_sol.memLp_displacement)
        hwk_w.2.2.1 hwk_w.1 hwk_w.2.2.2.2.2 htI φ
      have hvw := congr($(hwk_w.2.2.2.2.1 t htI) φ); simp only [map_zero, zero_add] at hvw
      have hcomm := (-(aLin d)).intervalIntegral_comp_comm
        (intervalIntegrable_of_memLp_Ioc htI hz₀_sol.memLp_displacement)
      simp only [Function.comp_apply, neg_apply] at hint hcomm
      dsimp only [hat_u, hat_aDual]
      rw [hvw, hint, hcomm]
  have hu_eq := (unique_isWeakSolution hT hρ hα hlam hι_inj ha0_symm (hcoer q₀ hq₀)
    hsolt hhat_sol).1
  refine ⟨w_d, hwk_w.1, ?_⟩
  filter_upwards [hut_ae, ae_restrict_mem measurableSet_Ioc] with t ht htm
  rw [ht, hu_eq t (Ioc_subset_Icc_self htm)]

end AffineSensitivity

/-! ### Part 3: Pure standard-axiom 1D witnesses -/

section Witnesses

/-- **1D positive witness for `hasFDerivAt_affineWeakSol_L2H`** with `a_Q(q)(x, y) = (1 + q) x y`
around `q₀ = 0`, `δ = 1 / 2`, initial data `(u₀, u₁) = (1, 0)`, and `g ≡ 1`. -/
theorem hasFDerivAt_affineWeakSol_L2H_oneDim :
    let aLin1 : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    let hcoer1 : ∀ q ∈ Metric.ball (0 : ℝ) (1 / 2), ∀ x : ℝ,
        (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ (ContinuousLinearMap.mul ℝ ℝ + aLin1 q) x x +
          (0 : ℝ) * ‖ContinuousLinearMap.id ℝ ℝ x‖ ^ 2 := fun q hq x ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hq
      have h1q : 1 / 2 ≤ 1 + q := by linarith [abs_lt.mp hq]
      simp only [aLin1, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul,
        zero_mul, add_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg x]
    let hw₀ : ∀ q ∈ Metric.ball (0 : ℝ) (1 / 2), ∃ w₀ : ℝ,
        ∀ φ : ℝ, (ContinuousLinearMap.mul ℝ ℝ + aLin1 q) 1 φ =
          ⟪w₀, ContinuousLinearMap.id ℝ ℝ φ⟫_ℝ :=
      fun q _ ↦ ⟨1 + q, fun φ ↦ by
        simp only [aLin1, add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.mul_apply',
          smul_eq_mul, one_mul, Real.inner_apply]; ring⟩
    HasFDerivAt
      (affineStrongSolH (ι := ContinuousLinearMap.id ℝ ℝ) (a₀ := ContinuousLinearMap.mul ℝ ℝ)
        (aLin := aLin1) (T := 1) (ρ := 1) (α := 1 / 2) (lam := 0) (q₀ := 0) (δ := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) le_rfl Function.injective_id denseRange_id
        mul_comm (fun d x y ↦ by simp [aLin1, mul_comm x y]) (by norm_num) hcoer1
        1 0 hw₀ 1 (MemLp.zero (ε := ℝ)))
      (linSolMapH (ι := ContinuousLinearMap.id ℝ ℝ) (a₀ := ContinuousLinearMap.mul ℝ ℝ)
        (aLin := aLin1) (T := 1) (ρ := 1) (α := 1 / 2) (lam := 0) (q₀ := 0) (δ := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) le_rfl Function.injective_id denseRange_id
        mul_comm (fun d x y ↦ by simp [aLin1, mul_comm x y]) (by norm_num) hcoer1
        1 0 hw₀ 1 (MemLp.zero (ε := ℝ)))
      0 := by
  intro aLin1 hcoer1 hw₀
  exact hasFDerivAt_affineWeakSol_L2H (ι := ContinuousLinearMap.id ℝ ℝ)
    (a₀ := ContinuousLinearMap.mul ℝ ℝ) (aLin := aLin1)
    (T := 1) (ρ := 1) (α := 1 / 2) (lam := 0) (q₀ := 0) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) le_rfl Function.injective_id denseRange_id
    mul_comm (fun d x y ↦ by simp [aLin1, mul_comm x y]) (by norm_num) hcoer1
    1 0 (fun q ↦ 1 + q)
    (fun q _ φ ↦ by
      simp only [aLin1, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.mul_apply',
        smul_eq_mul, one_mul, Real.inner_apply]; ring)
    ⟨3 / 2, fun q hq ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hq
      rw [Real.norm_eq_abs, abs_of_pos (by linarith [abs_lt.mp hq])]
      linarith [abs_lt.mp hq]⟩
    1 (MemLp.zero (ε := ℝ))

/-- **1D positive witness for `hasFDerivAt_affineStrongSol_V`** with `a_Q(q)(x, y) = (1 + q) x y`
around `q₀ = 0`, `δ = 1 / 2`, zero initial data, and linear forcing `g(t) = t`. -/
theorem hasFDerivAt_affineStrongSol_V_oneDim :
    let aLin1 : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    let hcoer1 : ∀ q ∈ Metric.ball (0 : ℝ) (1 / 2), ∀ x : ℝ,
        (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ (ContinuousLinearMap.mul ℝ ℝ + aLin1 q) x x +
          (0 : ℝ) * ‖ContinuousLinearMap.id ℝ ℝ x‖ ^ 2 := fun q hq x ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hq
      have h1q : 1 / 2 ≤ 1 + q := by linarith [abs_lt.mp hq]
      simp only [aLin1, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul,
        zero_mul, add_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg x]
    let hw₀ : ∀ q ∈ Metric.ball (0 : ℝ) (1 / 2), ∃ w₀ : ℝ,
        ∀ φ : ℝ, (ContinuousLinearMap.mul ℝ ℝ + aLin1 q) 0 φ =
          ⟪w₀, ContinuousLinearMap.id ℝ ℝ φ⟫_ℝ :=
      fun _ _ ↦ ⟨0, fun _ ↦ by simp only [map_zero, zero_apply, inner_zero_left]⟩
    let hg' : MemLp (fun t ↦ (1 : ℝ) + ∫ _ in (0 : ℝ)..t, (0 : ℝ)) 2
        (volume.restrict (Ioc 0 1)) :=
      memLp_const_add_primitive_H zero_le_one (1 : ℝ) (MemLp.zero (ε := ℝ))
    HasFDerivAt
      (affineStrongSolU (ι := ContinuousLinearMap.id ℝ ℝ) (a₀ := ContinuousLinearMap.mul ℝ ℝ)
        (aLin := aLin1) (T := 1) (ρ := 1) (α := 1 / 2) (lam := 0) (q₀ := 0) (δ := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) le_rfl Function.injective_id denseRange_id
        mul_comm (fun d x y ↦ by simp [aLin1, mul_comm x y]) (by norm_num) hcoer1
        0 0 hw₀ 0 hg')
      (linSolMap (ι := ContinuousLinearMap.id ℝ ℝ) (a₀ := ContinuousLinearMap.mul ℝ ℝ)
        (aLin := aLin1) (T := 1) (ρ := 1) (α := 1 / 2) (lam := 0) (q₀ := 0) (δ := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) le_rfl Function.injective_id denseRange_id
        mul_comm (fun d x y ↦ by simp [aLin1, mul_comm x y]) (by norm_num) hcoer1
        0 0 hw₀ 0 hg')
      0 := by
  intro aLin1 hcoer1
  exact hasFDerivAt_affineStrongSol_V (ι := ContinuousLinearMap.id ℝ ℝ)
    (a₀ := ContinuousLinearMap.mul ℝ ℝ) (aLin := aLin1)
    (T := 1) (ρ := 1) (α := 1 / 2) (lam := 0) (q₀ := 0) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) le_rfl Function.injective_id denseRange_id
    mul_comm (fun d x y ↦ by simp [aLin1, mul_comm x y]) (by norm_num) hcoer1
    1 (MemLp.zero (ε := ℝ))

end Witnesses

end SecondOrderHyperbolic
