module

public import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LogDeriv

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Meromorphic.LogDeriv
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Herglotz.Basic
import TauCeti.Analysis.Complex.Herglotz.WeakConvergence

/-!
# The Differentiated Poisson--Jensen Formula and Nevanlinna's Lemma on the Logarithmic Derivative

Complex differentiated Poisson--Jensen formula on boundary-free disks, explicit two-radius bounds
for Nevanlinna proximity and characteristic functions of logarithmic and iterated derivatives,
unconditional `O(log r)` logarithmic-derivative bounds and order stability under differentiation,
Borel's monotone growth lemma, Nevanlinna's lemma on the logarithmic derivative on `ℂ`, and
exponential sharpness witnesses.

## Main declarations

* `ValueDistribution.blaschkeDenom`, `ValueDistribution.logDeriv_eq_circleAverage_add_sum`,
  `ValueDistribution.logDeriv_eventuallyEq_circleAverage_add_sum`
* `ValueDistribution.circleAverage_posLog_norm_sum_div_sub_le`,
  `ValueDistribution.sum_abs_divisor_closedBall_le_characteristic`,
  `ValueDistribution.proximity_logDeriv_top_le`, `ValueDistribution.characteristic_deriv_top_le`
* `ValueDistribution.exists_proximity_iteratedDeriv_div_and_characteristic_le`,
  `ValueDistribution.isBigO_proximity_iteratedDeriv_div_log`,
  `ValueDistribution.nevanlinnaOrder_iteratedDeriv_le`
* `ValueDistribution.exists_measurableSet_volume_lt_top_of_monotoneOn`,
  `ValueDistribution.exists_measurableSet_volume_lt_top_proximity_iteratedDeriv_div_le`,
  `ValueDistribution.exists_measurableSet_volume_lt_top_proximity_logDeriv_le`

## References

* Catalin Badea, *The Gleason--Kahane--Zelazko theorem: a gentle introduction*, arXiv:2610.39769
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Filter Function MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ComplexConjugate ENNReal NNReal

namespace ValueDistribution

/-! ### Section 1: Blaschke Denominators and the Differentiated Poisson--Jensen Formula -/

/-- Affine disk Blaschke denominator `((R' : ℂ) ^ 2 - conj u * z) / R'`. -/
noncomputable def blaschkeDenom (R' : ℝ) (u z : ℂ) : ℂ := ((R' : ℂ) ^ 2 - conj u * z) / (R' : ℂ)

/-- Explicit formula for `ValueDistribution.blaschkeDenom`. -/
theorem blaschkeDenom_def (R' : ℝ) (u : ℂ) : blaschkeDenom R' u = fun z ↦ ((R' : ℂ) ^ 2 - conj u *
    z) / (R' : ℂ) := rfl

@[simp, grind =]
theorem blaschkeDenom_apply (R' : ℝ) (u z : ℂ) : blaschkeDenom R' u z = ((R' : ℂ) ^ 2 - conj u * z)
    / (R' : ℂ) := rfl

/-- `blaschkeDenom R' u` is entire. -/
theorem analyticAt_blaschkeDenom (R' : ℝ) (u z : ℂ) : AnalyticAt ℂ (blaschkeDenom R' u) z := by
  change AnalyticAt ℂ (fun w ↦ ((R' : ℂ) ^ 2 - conj u * w) * ((R' : ℂ))⁻¹) z
  fun_prop

/-- If `0 < R'` and `‖u‖ < R'`, then `R' < R' ^ 2 / max ‖u‖ (R' / 2)`. -/
theorem lt_sq_div_max_norm_half {R' : ℝ} (hR' : 0 < R') {u : ℂ} (hu : ‖u‖ < R') : R' < R' ^ 2 / max
    ‖u‖ (R' / 2) := by
  rw [lt_div_iff₀ (lt_max_of_lt_right (half_pos hR')), sq]
  exact mul_lt_mul_of_pos_left (max_lt hu (half_lt_self hR')) hR'

/-- Nonvanishing of `blaschkeDenom R' u` on `ball 0 (R' ^ 2 / max ‖u‖ (R' / 2))`. -/
theorem blaschkeDenom_ne_zero_of_mem_ball {R' : ℝ} (hR' : 0 < R') {u z : ℂ} (hz : z ∈ ball (0 : ℂ)
    (R' ^ 2 / max ‖u‖ (R' / 2))) : (R' : ℂ) ^ 2 - conj u * z ≠ 0 ∧ blaschkeDenom R' u z ≠ 0 := by
  have hm_pos : 0 < max ‖u‖ (R' / 2) := lt_max_of_lt_right (half_pos hR')
  have hprod_lt : ‖conj u * z‖ < ‖((R' : ℂ) ^ 2)‖ := by
    rw [norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR'.le]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)).trans_lt <| (mul_comm _
      _).trans_lt ((lt_div_iff₀ hm_pos).mp (by simpa using hz))
  have hsub_ne : (R' : ℂ) ^ 2 - conj u * z ≠ 0 := fun h0 ↦ lt_irrefl _ (sub_eq_zero.mp h0 ▸
    hprod_lt)
  exact ⟨hsub_ne, div_ne_zero hsub_ne (Complex.ofReal_ne_zero.mpr hR'.ne')⟩

/-- Nonvanishing of `blaschkeDenom R' u` on `closedBall 0 R'` when `‖u‖ < R'`. -/
theorem blaschkeDenom_ne_zero_of_mem_closedBall {R' : ℝ} (hR' : 0 < R') {u z : ℂ} (hu : ‖u‖ < R')
    (hz : z ∈ closedBall (0 : ℂ) R') : blaschkeDenom R' u z ≠ 0 :=
    (blaschkeDenom_ne_zero_of_mem_ball hR' <| mem_ball_zero_iff.mpr <| (mem_closedBall_zero_iff.mp
    hz).trans_lt (lt_sq_div_max_norm_half hR' hu)).2

/-- On `sphere 0 R'` (`0 < R'`), `‖blaschkeDenom R' u ζ‖ = ‖ζ - u‖`. -/
theorem norm_blaschkeDenom_eq_norm_sub {R' : ℝ} (hR' : 0 < R') (u : ℂ) {ζ : ℂ} (hζ : ζ ∈ sphere (0 :
    ℂ) R') : ‖blaschkeDenom R' u ζ‖ = ‖ζ - u‖ := by
  have hζ_norm : ‖ζ‖ = R' := by simpa using hζ
  have hnum : (R' : ℂ) ^ 2 - conj u * ζ = ζ * conj (ζ - u) := by
    rw [show (R' : ℂ) ^ 2 = ζ * conj ζ by rw [mul_comm, Complex.conj_mul', hζ_norm], map_sub]
    ring
  rw [blaschkeDenom_apply, hnum, norm_div, norm_mul, RCLike.norm_conj, hζ_norm, Complex.norm_real,
    Real.norm_of_nonneg hR'.le, mul_div_cancel_left₀ _ hR'.ne']

/-- Logarithmic derivative of `blaschkeDenom R' u` on `ball 0 (R' ^ 2 / max ‖u‖ (R' / 2))`. -/
theorem logDeriv_blaschkeDenom {R' : ℝ} (hR' : 0 < R') {u w : ℂ} (hw : w ∈ ball (0 : ℂ) (R' ^ 2 /
    max ‖u‖ (R' / 2))) : logDeriv (blaschkeDenom R' u) w = -conj u / ((R' : ℂ) ^ 2 - conj u * w) :=
    by
  obtain ⟨hsub_ne, _⟩ := blaschkeDenom_ne_zero_of_mem_ball hR' hw
  have hd : HasDerivAt (blaschkeDenom R' u) (-conj u / (R' : ℂ)) w := by
    simpa [blaschkeDenom_def] using ((hasDerivAt_const w ((R' : ℂ) ^ 2)).sub ((hasDerivAt_id
      w).const_mul (conj u))).div_const _
  rw [logDeriv_apply, hd.deriv, blaschkeDenom_apply]
  field_simp [Complex.ofReal_ne_zero.mpr hR'.ne', hsub_ne]

/-- Bound `‖conj u / ((R' : ℂ) ^ 2 - conj u * w)‖ ≤ 1 / (R' - r)` for `‖u‖ < R'`, `‖w‖ ≤ r`. -/
theorem norm_conj_div_sq_sub_conj_mul_le {R' r : ℝ} {u w : ℂ} (hu : ‖u‖ < R') (hwr : ‖w‖ ≤ r) (hrR'
    : r < R') : ‖conj u / ((R' : ℂ) ^ 2 - conj u * w)‖ ≤ 1 / (R' - r) := by
  have hR' : 0 < R' := (norm_nonneg u).trans_lt hu
  have hRr_pos : 0 < R' - r := sub_pos.mpr hrR'
  have huw : ‖conj u * w‖ ≤ R' * r := by
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_mul_of_nonneg_right hu.le (norm_nonneg w)).trans (mul_le_mul_of_nonneg_left hwr
      hR'.le)
  have hden_ge : R' * (R' - r) ≤ ‖(R' : ℂ) ^ 2 - conj u * w‖ := by
    have h1 := norm_sub_norm_le ((R' : ℂ) ^ 2) (conj u * w)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR'.le] at h1
    linarith [sq R']
  rw [norm_div, RCLike.norm_conj, div_le_div_iff₀ (lt_of_lt_of_le (mul_pos hR' hRr_pos) hden_ge)
    hRr_pos, one_mul]
  exact (mul_le_mul_of_nonneg_right hu.le hRr_pos.le).trans hden_ge

/-- Differentiated Herglotz--Riesz formula for zero-free analytic functions on `closedBall 0 R'`. -/
theorem logDeriv_eq_circleAverage_of_analyticOnNhd_ne_zero {R' : ℝ} (hR' : 0 < R') {G : ℂ → ℂ}
    (hG_an : AnalyticOnNhd ℂ G (closedBall 0 R')) (hG_ne : ∀ z ∈ closedBall (0 : ℂ) R', G z ≠ 0) {w
    : ℂ} (hw : w ∈ ball (0 : ℂ) R') : logDeriv G w = circleAverage (fun ζ ↦ (2 * ζ / (ζ - w) ^ 2) •
    (Real.log ‖G ζ‖ : ℂ)) 0 R' := by
  have hV_open : IsOpen {z : ℂ | AnalyticAt ℂ G z ∧ G z ≠ 0} := isOpen_iff_eventually.mpr fun _
    ⟨hz_an, hz_ne⟩ ↦ hz_an.eventually_analyticAt.and (hz_an.continuousAt.eventually_ne hz_ne)
  obtain ⟨ε, hε, hthick⟩ := (isCompact_closedBall (0 : ℂ) R').exists_thickening_subset_open hV_open
    fun z hz ↦ ⟨hG_an z hz, hG_ne z hz⟩
  rw [thickening_closedBall hε hR'.le (0 : ℂ), add_comm] at hthick
  let U := ball (0 : ℂ) (R' + ε)
  have hCB_U : closedBall (0 : ℂ) R' ⊆ U := closedBall_subset_ball (by linarith)
  have hU_sc : IsSimplyConnected U := by
    have : ContractibleSpace U := Convex.contractibleSpace (convex_ball 0 (R' + ε))
      (nonempty_ball.mpr (by linarith))
    exact SimplyConnectedSpace.ofContractible U
  have hG_diff : DifferentiableOn ℂ G U := fun z hz ↦ (hthick
    hz).1.differentiableAt.differentiableWithinAt
  obtain ⟨H, hH_diff, hH_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hU_sc isOpen_ball
    hG_diff (by { rintro ⟨z, hz, h0⟩; exact (hthick hz).2 h0 })
  have hH_re : ∀ z ∈ U, (H z).re = Real.log ‖G z‖ := fun z hz ↦ by
    have hexp : Complex.exp (H z) = G z := hH_exp hz
    rw [← hexp, Complex.norm_exp, Real.log_exp]
  have hH_dc : DiffContOnCl ℂ H (ball 0 R') := ⟨hH_diff.mono (ball_subset_closedBall.trans hCB_U),
    hH_diff.continuousOn.mono ((closure_ball 0 hR'.ne').trans_subset hCB_U)⟩
  have hH_eq : ∀ x ∈ ball (0 : ℂ) R', circleAverage (fun ζ ↦ herglotzRieszKernel 0 x ζ • (Real.log
    ‖G ζ‖ : ℂ)) 0 R' + (H 0).im * Complex.I = H x := fun x hx ↦ by
    have hcongr : EqOn (fun ζ ↦ herglotzRieszKernel 0 x ζ • (Real.log ‖G ζ‖ : ℂ))
        (fun ζ ↦ herglotzRieszKernel 0 x ζ • ((H ζ).re : ℂ)) (sphere 0 |R'|) := fun ζ hζ ↦ by
      dsimp only
      rw [hH_re ζ (hCB_U (sphere_subset_closedBall (by simpa [abs_of_pos hR'] using hζ)))]
    rw [circleAverage_congr_sphere hcongr]
    exact hH_dc.circleAverage_herglotzRieszKernel_smul_re_add hx
  have hlog_int : CircleIntegrable (fun ζ : ℂ ↦ (Real.log ‖G ζ‖ : ℂ)) 0 R' := by
    refine (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.log ?_ ?_)).circleIntegrable'
    · exact continuous_norm.comp_continuousOn (hG_an.continuousOn.mono
        (by { simpa [abs_of_pos hR'] using sphere_subset_closedBall }))
    · exact fun ζ hζ ↦ norm_ne_zero_iff.mpr (hG_ne ζ (sphere_subset_closedBall
        (by { simpa [abs_of_pos hR'] using hζ })))
  have hw_ns : w ∉ sphere (0 : ℂ) |R'| := by
    rw [abs_of_pos hR', mem_sphere_zero_iff_norm]
    exact (mem_ball_zero_iff.mp hw).ne
  have hd_H : HasDerivAt H (circleAverage (fun ζ ↦ (2 * ζ / (ζ - w) ^ 2) • (Real.log ‖G ζ‖ : ℂ)) 0
    R') w := ((hasDerivAt_circleAverage_herglotzRieszKernel_smul hlog_int hw_ns).add_const ((H 0).im
    * Complex.I)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun x
    hx ↦ (hH_eq x hx).symm)
  rw [← TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hH_diff hH_exp (hCB_U
    (ball_subset_closedBall hw)), hd_H.deriv]

private lemma norm_lt_of_mem_divisor_toFinset {R' : ℝ} {f : ℂ → ℂ}
    (hf : MeromorphicOn f (closedBall 0 R'))
    (hsphere : ∀ ζ ∈ sphere (0 : ℂ) R', meromorphicOrderAt f ζ = 0)
    (hD : (divisor f (closedBall 0 R')).support.Finite) {u : ℂ} (hu : u ∈ hD.toFinset) :
    ‖u‖ < R' := by
  have hu_supp : divisor f (closedBall 0 R') u ≠ 0 := hD.mem_toFinset.mp hu
  have hu_CB : u ∈ closedBall (0 : ℂ) R' :=
    (divisor f (closedBall 0 R')).supportWithinDomain hu_supp
  refine (mem_closedBall_zero_iff.mp hu_CB).lt_of_ne fun heq ↦ hu_supp ?_
  rw [hf.divisor_apply hu_CB, hsphere u (by simpa using heq)]; simp

/-- Differentiated Poisson--Jensen formula on boundary-free disks (pointwise analytic form). -/
theorem logDeriv_eq_circleAverage_add_sum_of_analyticAt {R' : ℝ} (hR' : 0 < R') {f : ℂ → ℂ} (hf :
    MeromorphicOn f (closedBall 0 R')) (hord : ∀ u : closedBall (0 : ℂ) R', meromorphicOrderAt f u ≠
    ⊤) (hsphere : ∀ ζ ∈ sphere (0 : ℂ) R', meromorphicOrderAt f ζ = 0) (hD : (divisor f (closedBall
    0 R')).support.Finite) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R') (hw_an : AnalyticAt ℂ f w) (hw_ne : f
    w ≠ 0) : logDeriv f w = circleAverage (fun ζ ↦ (2 * ζ / (ζ - w) ^ 2) • (Real.log ‖f ζ‖ : ℂ)) 0
    R' + ∑ u ∈ hD.toFinset, (divisor f (closedBall 0 R') u : ℂ) * ((w - u)⁻¹ + conj u / ((R' : ℂ) ^
    2 - conj u * w)) := by
  let CB := closedBall (0 : ℂ) R'
  let D := divisor f CB
  let S := hD.toFinset
  have hS_lt : ∀ u ∈ S, ‖u‖ < R' := fun _ hu ↦ norm_lt_of_mem_divisor_toFinset hf hsphere hD hu
  obtain ⟨g, hg_an, hg_ne, hfg_cod⟩ := hf.extract_zeros_poles hord hD
  let G : ℂ → ℂ := fun z ↦ g z * ∏ u ∈ S, blaschkeDenom R' u z ^ D u
  have hG_an : AnalyticOnNhd ℂ G CB := fun z hz ↦ (hg_an z hz).mul <| Finset.analyticAt_fun_prod S
    fun u hu ↦ (analyticAt_blaschkeDenom R' u z).fun_zpow (blaschkeDenom_ne_zero_of_mem_closedBall
    hR' (hS_lt u hu) hz)
  have hG_ne : ∀ z ∈ CB, G z ≠ 0 := fun z hz ↦ mul_ne_zero (hg_ne ⟨z, hz⟩) <|
    Finset.prod_ne_zero_iff.mpr fun u hu ↦ zpow_ne_zero _ (blaschkeDenom_ne_zero_of_mem_closedBall
    hR' (hS_lt u hu) hz)
  have hG_ld := logDeriv_eq_circleAverage_of_analyticOnNhd_ne_zero hR' hG_an hG_ne hw
  have hfinprod_eq : factorizedRational D = fun z ↦ ∏ u ∈ S, (z - u) ^ D u := by
    ext z
    rw [factorizedRational, finprod_eq_prod_of_mulSupport_subset _ (s := S), Finset.prod_apply]
    · rfl
    intro u hu
    rw [Function.FactorizedRational.mulSupport] at hu
    exact Finset.mem_coe.mpr (hD.mem_toFinset.mpr hu)
  have hsphere_abs : sphere (0 : ℂ) |R'| = sphere (0 : ℂ) R' := by rw [abs_of_pos hR']
  have havg_eq : circleAverage (fun ζ ↦ (2 * ζ / (ζ - w) ^ 2) • (Real.log ‖G ζ‖ : ℂ)) 0 R' =
    circleAverage (fun ζ ↦ (2 * ζ / (ζ - w) ^ 2) • (Real.log ‖f ζ‖ : ℂ)) 0 R' := by
    refine circleAverage_congr_codiscreteWithin ?_ hR'.ne'
    filter_upwards [codiscreteWithin_mono (hsphere_abs ▸ sphere_subset_closedBall) hfg_cod,
      self_mem_codiscreteWithin (sphere (0 : ℂ) |R'|)] with ζ hζ_eq hζ_sph
    have hnorm_eq : ‖f ζ‖ = ‖G ζ‖ := by
      rw [hζ_eq, Pi.smul_apply', smul_eq_mul, hfinprod_eq, norm_mul, norm_mul, mul_comm _ ‖g ζ‖]
      congr 1
      rw [norm_prod, norm_prod]
      exact Finset.prod_congr rfl fun u _ ↦ by
        rw [norm_zpow, norm_zpow, norm_blaschkeDenom_eq_norm_sub hR' u (hsphere_abs ▸ hζ_sph)]
    simp [hnorm_eq]
  rw [havg_eq] at hG_ld
  have hw_CB : w ∈ CB := ball_subset_closedBall hw
  have hw_not_S : w ∉ S := fun hwS ↦ by
    have hsupp : D w ≠ 0 := Function.mem_support.mp (hD.mem_toFinset.mp hwS)
    rw [hf.divisor_apply hw_CB, hw_an.meromorphicOrderAt_eq, hw_an.analyticOrderAt_eq_zero.mpr
      hw_ne] at hsupp
    exact hsupp (by simp)
  have hw_sub_ne : ∀ u ∈ S, w - u ≠ 0 := fun u hu ↦ sub_ne_zero.mpr fun hwu ↦ hw_not_S (hwu ▸ hu)
  have hDw0 : D w = 0 := not_not.mp (mt hD.mem_toFinset.mpr hw_not_S)
  have hPg_an : AnalyticAt ℂ (factorizedRational D • g) w :=
    (Function.FactorizedRational.analyticAt (by omega)).smul (hg_an w hw_CB)
  have hw_acc : AccPt w (𝓟 CB) := accPt_iff_frequently_nhdsNE.mpr <| compl_notMem <|
    mem_nhdsWithin.mpr ⟨ball 0 R', isOpen_ball, hw, fun _ hx ↦ ball_subset_closedBall hx.1⟩
  have hnhds : f =ᶠ[𝓝 w] (factorizedRational D • g) :=
    (hw_an.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hPg_an.continuousAt).mp <| (hf w
    hw_CB).eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin hPg_an.meromorphicAt hw_CB hw_acc
    hfg_cod
  have hnhds_G : (factorizedRational D • g) =ᶠ[𝓝 w] fun z ↦ G z * ∏ u ∈ S, ((z - u) / blaschkeDenom
    R' u z) ^ D u := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    simp only [Pi.smul_apply', smul_eq_mul, hfinprod_eq, G]
    rw [mul_assoc, mul_comm (g z)]
    congr 1
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun u hu ↦ by
      rw [div_zpow, mul_div_cancel₀ _ (zpow_ne_zero _ (blaschkeDenom_ne_zero_of_mem_closedBall hR'
        (hS_lt u hu) (ball_subset_closedBall hz)))]
  rw [(logDeriv_congr_nhds (hnhds.trans hnhds_G)).eq_of_nhds]
  have hrat_ne : ∀ u ∈ S, ((w - u) / blaschkeDenom R' u w) ^ D u ≠ 0 := fun u hu ↦ zpow_ne_zero _
    (div_ne_zero (hw_sub_ne u hu) (blaschkeDenom_ne_zero_of_mem_closedBall hR' (hS_lt u hu) hw_CB))
  have hrat_diff : ∀ u ∈ S, DifferentiableAt ℂ (fun z ↦ ((z - u) / blaschkeDenom R' u z) ^ D u) w :=
    fun u hu ↦ by
    have hq_ne := blaschkeDenom_ne_zero_of_mem_closedBall hR' (hS_lt u hu) hw_CB
    exact ((differentiableAt_fun_id.sub_const u).div (analyticAt_blaschkeDenom R' u
      w).differentiableAt hq_ne).zpow (.inl (div_ne_zero (hw_sub_ne u hu) hq_ne))
  have hprod_diff : DifferentiableAt ℂ (fun z ↦ ∏ u ∈ S, ((z - u) / blaschkeDenom R' u z) ^ D u) w
    := by
    rw [show (fun z ↦ ∏ u ∈ S, ((z - u) / blaschkeDenom R' u z) ^ D u) =
      ∏ u ∈ S, fun z ↦ ((z - u) / blaschkeDenom R' u z) ^ D u from funext fun _ ↦ by simp]
    exact DifferentiableAt.finsetProd hrat_diff
  rw [logDeriv_fun_mul w (hG_ne w hw_CB) (Finset.prod_ne_zero_iff.mpr hrat_ne) (hG_an w
    hw_CB).differentiableAt hprod_diff, hG_ld]
  congr 1
  rw [logDeriv_fun_prod (f := fun u z ↦ ((z - u) / blaschkeDenom R' u z) ^ D u) hrat_ne hrat_diff]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hq_ne := blaschkeDenom_ne_zero_of_mem_closedBall hR' (hS_lt u hu) hw_CB
  have hd_div : DifferentiableAt ℂ (fun z ↦ (z - u) / blaschkeDenom R' u z) w :=
    (differentiableAt_fun_id.sub_const u).div (analyticAt_blaschkeDenom R' u w).differentiableAt
    hq_ne
  rw [logDeriv_fun_zpow hd_div (D u), logDeriv_fun_div w (hw_sub_ne u hu) hq_ne
    (differentiableAt_fun_id.sub_const u) (analyticAt_blaschkeDenom R' u w).differentiableAt, (show
    logDeriv (fun z : ℂ ↦ z - u) w = (w - u)⁻¹ by rw [logDeriv_apply, deriv_sub_const, deriv_id'',
    one_div]), logDeriv_blaschkeDenom hR' (mem_ball_zero_iff.mpr <| (mem_ball_zero_iff.mp hw).trans
    (lt_sq_div_max_norm_half hR' (hS_lt u hu))), neg_div, sub_neg_eq_add]

/-- Differentiated Poisson--Jensen formula on boundary-free disks (`MeromorphicNFAt` form). -/
theorem logDeriv_eq_circleAverage_add_sum {R' : ℝ} (hR' : 0 < R') {f : ℂ → ℂ} (hf : MeromorphicOn f
    (closedBall 0 R')) (hord : ∀ u : closedBall (0 : ℂ) R', meromorphicOrderAt f u ≠ ⊤) (hsphere : ∀
    ζ ∈ sphere (0 : ℂ) R', meromorphicOrderAt f ζ = 0) (hD : (divisor f (closedBall 0
    R')).support.Finite) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R') (hw_nf : MeromorphicNFAt f w) (hw_ord :
    meromorphicOrderAt f w = 0) : logDeriv f w = circleAverage (fun ζ ↦ (2 * ζ / (ζ - w) ^ 2) •
    (Real.log ‖f ζ‖ : ℂ)) 0 R' + ∑ u ∈ hD.toFinset, (divisor f (closedBall 0 R') u : ℂ) * ((w - u)⁻¹
    + conj u / ((R' : ℂ) ^ 2 - conj u * w)) := logDeriv_eq_circleAverage_add_sum_of_analyticAt hR'
    hf hord hsphere hD hw (hw_nf.meromorphicOrderAt_nonneg_iff_analyticAt.mp hw_ord.symm.le)
    (hw_nf.meromorphicOrderAt_eq_zero_iff.mp hw_ord)

/-- Differentiated Poisson--Jensen formula on boundary-free disks (codiscrete form). -/
theorem logDeriv_eventuallyEq_circleAverage_add_sum {R' : ℝ} (hR' : 0 < R') {f : ℂ → ℂ} (hf :
    MeromorphicOn f (closedBall 0 R')) (hord : ∀ u : closedBall (0 : ℂ) R', meromorphicOrderAt f u ≠
    ⊤) (hsphere : ∀ ζ ∈ sphere (0 : ℂ) R', meromorphicOrderAt f ζ = 0) (hD : (divisor f (closedBall
    0 R')).support.Finite) : logDeriv f =ᶠ[codiscreteWithin (ball 0 R')] fun w ↦ circleAverage (fun
    ζ ↦ (2 * ζ / (ζ - w) ^ 2) • (Real.log ‖f ζ‖ : ℂ)) 0 R' + ∑ u ∈ hD.toFinset, (divisor f
    (closedBall 0 R') u : ℂ) * ((w - u)⁻¹ + conj u / ((R' : ℂ) ^ 2 - conj u * w)) := by
  have hf_ball : MeromorphicOn f (ball 0 R') := fun x hx ↦ hf x (ball_subset_closedBall hx)
  filter_upwards [hf_ball.analyticAt_mem_codiscreteWithin,
    hf_ball.eventually_codiscreteWithin_apply_ne_zero (fun x hx ↦ hord ⟨x, ball_subset_closedBall
    hx⟩), self_mem_codiscreteWithin (ball 0 R')] with w hw_an hw_ne hw_ball
  exact logDeriv_eq_circleAverage_add_sum_of_analyticAt hR' hf hord hsphere hD hw_ball hw_an hw_ne

/-! ### Section 2: Circle Average Estimates and Two-Radius Radial Bounds -/

/-- Circle average of `log⁺ ‖w - u‖⁻¹` on `sphere 0 r` (`1 ≤ r ≤ R`, `‖u‖ ≤ R`). -/
theorem circleAverage_posLog_inv_norm_sub_le {r R : ℝ} (hr1 : 1 ≤ r) (hrR : r ≤ R) {u : ℂ} (hu : ‖u‖
    ≤ R) : circleAverage (fun w ↦ log⁺ ‖w - u‖⁻¹) 0 r ≤ Real.log (2 * R) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have h1 : CircleIntegrable (fun w : ℂ ↦ log⁺ ‖w - u‖) 0 r :=
    MeromorphicOn.circleIntegrable_posLog_norm (fun _ _ ↦ by fun_prop)
  rw [show (fun w : ℂ ↦ log⁺ ‖w - u‖⁻¹) = fun w ↦ log⁺ ‖w - u‖ - Real.log ‖w - u‖ from funext fun w
    ↦ (by linarith [posLog_sub_posLog_inv (x := ‖w - u‖)]), circleAverage_fun_sub h1 (by fun_prop),
    circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr0.ne']
  have havg_le : circleAverage (fun w : ℂ ↦ log⁺ ‖w - u‖) 0 r ≤ Real.log (2 * R) :=
    (circleAverage_mono_on_of_le_circle h1 fun w hw ↦ by
      have hw_norm : ‖w‖ = r := by simpa [abs_of_pos hr0] using hw
      exact posLog_le_posLog (by linarith [norm_nonneg (w - u)]) ((norm_sub_le w u).trans
        (by linarith))).trans_eq (posLog_eq_log (by { rw [abs_of_nonneg (by linarith)]; linarith }))
  linarith [Real.log_nonneg hr1, posLog_nonneg (x := r⁻¹ * ‖(0 : ℂ) - u‖)]

private lemma half_mul_abs_sin_le_norm_circleMap_sub_nonneg {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (θ :
    ℝ) : r / 2 * |Real.sin (θ / 2)| ≤ ‖circleMap 0 r θ - (a : ℂ)‖ := by
  have hsq : (r / 2 * |Real.sin (θ / 2)|) ^ 2 ≤ ‖circleMap 0 r θ - (a : ℂ)‖ ^ 2 := by
    have hc2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul_eq_one_sub (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at h
    have hnormSq : ‖circleMap 0 r θ - (a : ℂ)‖ ^ 2 = (r - a) ^ 2 + 4 * r * a * Real.sin (θ / 2) ^ 2
      := by
      rw [Complex.sq_norm, Complex.normSq_apply, (show (circleMap 0 r θ - (a : ℂ)).re = r * Real.cos
        θ - a by simp [circleMap]), (show (circleMap 0 r θ - (a : ℂ)).im = r * Real.sin θ by simp
        [circleMap])]
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ - 2 * r * a * hc2
    rw [hnormSq, mul_pow, sq_abs]
    have hs_le : Real.sin (θ / 2) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2), sq_nonneg (Real.cos (θ / 2))]
    rcases le_or_gt (r / 2) a with har | har
    · nlinarith [sq_nonneg (r - a), sq_nonneg (Real.sin (θ / 2))]
    · nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * r) ha) (sq_nonneg (Real.sin
        (θ / 2)))]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)

private lemma intervalIntegrable_and_integral_norm_circleMap_sub_nonneg_le {r a : ℝ} (hr : 0 < r)
    (ha : 0 ≤ a) : IntervalIntegrable (fun θ ↦ ‖circleMap 0 r θ - (a : ℂ)‖ ^ (-(1 / 2 : ℝ))) volume
    0 (2 * π) ∧ ∫ θ in 0..2 * π, ‖circleMap 0 r θ - (a : ℂ)‖ ^ (-(1 / 2 : ℝ)) ≤ 8 * π / √r := by
  let f : ℝ → ℝ := fun θ ↦ ‖circleMap 0 r θ - (a : ℂ)‖ ^ (-(1 / 2 : ℝ))
  let g₁ : ℝ → ℝ := fun θ ↦ (r / (2 * π)) ^ (-(1 / 2 : ℝ)) * θ ^ (-(1 / 2 : ℝ))
  have hg₁_int : IntervalIntegrable g₁ volume 0 π := (intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul _
  have hf_meas : Measurable f := (show Continuous fun θ : ℝ ↦ ‖circleMap 0 r θ - (a : ℂ)‖ by
    fun_prop).measurable.pow_const _
  have hle₁ : ∀ θ ∈ Ioc (0 : ℝ) π, f θ ≤ g₁ θ := fun θ hθ ↦ by
    have hsin : θ / π ≤ Real.sin (θ / 2) := by
      simpa [(show 2 / π * (θ / 2) = θ / π by ring)] using Real.mul_le_sin (x := θ / 2)
        (by linarith [hθ.1]) (by linarith [hθ.2])
    have hbound : r / (2 * π) * θ ≤ ‖circleMap 0 r θ - (a : ℂ)‖ := (show r / (2 * π) * θ = r / 2 *
      (θ / π) by ring).le.trans <| (mul_le_mul_of_nonneg_left (hsin.trans (le_abs_self _))
      (by positivity)).trans (half_mul_abs_sin_le_norm_circleMap_sub_nonneg hr ha θ)
    exact (Real.rpow_le_rpow_of_nonpos (mul_pos (div_pos hr (mul_pos zero_lt_two Real.pi_pos)) hθ.1)
      hbound (by norm_num)).trans_eq (Real.mul_rpow (by positivity) hθ.1.le)
  have hf_int₁ : IntervalIntegrable f volume 0 π := by
    refine hg₁_int.mono_fun' hf_meas.aestronglyMeasurable ?_
    rw [uIoc_of_le Real.pi_pos.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hle₁ θ hθ
  have hsymm : ∀ θ : ℝ, f (2 * π - θ) = f θ := fun θ ↦ by
    change ‖circleMap 0 r (2 * π - θ) - (a : ℂ)‖ ^ (-(1 / 2 : ℝ)) = ‖circleMap 0 r θ - (a : ℂ)‖ ^
      (-(1 / 2 : ℝ))
    have hconj : conj (circleMap 0 r θ - (a : ℂ)) = circleMap 0 r (2 * π - θ) - (a : ℂ) := by
      rw [map_sub, Complex.conj_ofReal, conj_circleMap_zero]
      have hper := periodic_circleMap 0 r (-θ)
      rw [neg_add_eq_sub] at hper
      rw [← hper]
    rw [← hconj, RCLike.norm_conj]
  have hf_int₂ : IntervalIntegrable f volume π (2 * π) := by
    have hcomp := hf_int₁.comp_sub_left (2 * π)
    rw [show (2 * π - 0 : ℝ) = 2 * π by ring, show (2 * π - π : ℝ) = π by ring] at hcomp
    simpa only [hsymm] using hcomp.symm
  refine ⟨hf_int₁.trans hf_int₂, ?_⟩
  have hint_eq : ∫ θ in π..2 * π, f θ = ∫ θ in 0..π, f θ := by
    have h := intervalIntegral.integral_comp_sub_left f (2 * π) (a := π) (b := 2 * π)
    rw [show (2 * π - 2 * π : ℝ) = 0 by ring, show (2 * π - π : ℝ) = π by ring] at h
    simpa only [hsymm] using h
  have hint₁_le : ∫ θ in 0..π, f θ ≤ 4 * π / √r := by
    have hg₁_eval : ∫ θ in 0..π, g₁ θ = 2 * √2 * π / √r := by
      change ∫ θ in 0..π, (r / (2 * π)) ^ (-(1 / 2 : ℝ)) * θ ^ (-(1 / 2 : ℝ)) = 2 * √2 * π / √r
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)), (show (-(1 / 2
        : ℝ) + 1) = 1 / 2 by ring), Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow,
        Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_div hr.le,
        Real.sqrt_mul zero_le_two, one_div_div]
      field_simp [Real.sqrt_ne_zero'.mpr hr, Real.sqrt_ne_zero'.mpr Real.pi_pos]
      rw [Real.sq_sqrt Real.pi_pos.le]
    have hsqrt2 : √2 ≤ 2 := (Real.sqrt_le_left zero_le_two).mpr (by norm_num)
    exact (intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le hf_int₁ hg₁_int fun θ hθ ↦
      hle₁ θ ⟨hθ.1, hθ.2.le⟩).trans <| hg₁_eval.le.trans <| div_le_div_of_nonneg_right
      (by { nlinarith [Real.pi_pos] }) (Real.sqrt_nonneg r)
  change ∫ θ in 0..2 * π, f θ ≤ 8 * π / √r
  rw [← intervalIntegral.integral_add_adjacent_intervals hf_int₁ hf_int₂, hint_eq]
  exact (add_le_add hint₁_le hint₁_le).trans_eq (by ring)

private lemma circleIntegrable_and_circleAverage_norm_sub_rpow_neg_half_le {r : ℝ} (hr : 0 < r) (u :
    ℂ) : CircleIntegrable (fun w ↦ ‖w - u‖ ^ (-(1 / 2 : ℝ))) 0 r ∧ circleAverage (fun w ↦ ‖w - u‖ ^
    (-(1 / 2 : ℝ))) 0 r ≤ 4 / √r := by
  let h : ℂ → ℝ := fun w ↦ ‖w - u‖ ^ (-(1 / 2 : ℝ))
  let h₀ : ℂ → ℝ := fun w ↦ ‖w - (‖u‖ : ℂ)‖ ^ (-(1 / 2 : ℝ))
  obtain ⟨hh₀_int, hh₀_le⟩ := intervalIntegrable_and_integral_norm_circleMap_sub_nonneg_le hr
    (norm_nonneg u)
  have hrot : ∀ θ : ℝ, h (circleMap 0 r (θ + Complex.arg u)) = h₀ (circleMap 0 r θ) := fun θ ↦ by
    change ‖circleMap 0 r (θ + Complex.arg u) - u‖ ^ (-(1 / 2 : ℝ)) = ‖circleMap 0 r θ - (‖u‖ : ℂ)‖
      ^ (-(1 / 2 : ℝ))
    have hmul : circleMap 0 1 (Complex.arg u) * (circleMap 0 r θ - (‖u‖ : ℂ)) = circleMap 0 r (θ +
      Complex.arg u) - u := by
      have hc1 : circleMap 0 1 (Complex.arg u) * circleMap 0 r θ =
          circleMap 0 r (θ + Complex.arg u) := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_add]
        rw [add_mul, Complex.exp_add]; ring
      have hc2 : circleMap 0 1 (Complex.arg u) * (‖u‖ : ℂ) = u := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
        rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I u
      rw [mul_sub, hc1, hc2]
    rw [← hmul, norm_mul, norm_circleMap_zero, abs_one, one_mul]
  have hh_int : CircleIntegrable h 0 r := by
    rw [circleIntegrable_def]
    have hper : Function.Periodic (fun θ ↦ h (circleMap 0 r θ)) (2 * π) := (periodic_circleMap 0
      r).comp h
    have hper_int := hper.intervalIntegrable_iff (t₁ := Complex.arg u) (t₂ := 0)
    rw [zero_add] at hper_int
    refine hper_int.mp ?_
    have hh_rot : IntervalIntegrable (fun θ ↦ h (circleMap 0 r (θ + Complex.arg u)))
        volume 0 (2 * π) := by simpa only [hrot] using hh₀_int
    simpa only [neg_add_cancel_right, zero_sub, neg_neg, sub_neg_eq_add, zero_add,
      add_comm (2 * π) (Complex.arg u)] using hh_rot.comp_add_right (-Complex.arg u)
  refine ⟨hh_int, ?_⟩
  change circleAverage h 0 r ≤ 4 / √r
  rw [circleAverage_eq_integral_add (Complex.arg u), smul_eq_mul, intervalIntegral.integral_congr
    fun θ _ ↦ hrot θ]
  exact (mul_le_mul_of_nonneg_left hh₀_le (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
    (by { field_simp [Real.pi_ne_zero]; ring })

/-- Circle-integrability of `fun w ↦ ‖w - u‖ ^ (-(1 / 2 : ℝ))` on `sphere 0 r` (`0 < r`). -/
theorem circleIntegrable_norm_sub_rpow_neg_half {r : ℝ} (hr : 0 < r) (u : ℂ) : CircleIntegrable (fun
    w ↦ ‖w - u‖ ^ (-(1 / 2 : ℝ))) 0 r :=
    (circleIntegrable_and_circleAverage_norm_sub_rpow_neg_half_le hr u).1

/-- Scale-homogeneous bound `circleAverage (fun w ↦ ‖w - u‖ ^ (-(1 / 2 : ℝ))) 0 r ≤ 4 / √r`. -/
theorem circleAverage_norm_sub_rpow_neg_half_le {r : ℝ} (hr : 0 < r) (u : ℂ) : circleAverage (fun w
    ↦ ‖w - u‖ ^ (-(1 / 2 : ℝ))) 0 r ≤ 4 / √r :=
    (circleIntegrable_and_circleAverage_norm_sub_rpow_neg_half_le hr u).2

private lemma posLog_le_two_mul_sqrt {x : ℝ} (hx : 0 ≤ x) : log⁺ x ≤ 2 * √x := by
  have hle : log⁺ √x ≤ |√x| := posLog_le_abs √x
  rw [abs_of_nonneg (Real.sqrt_nonneg x)] at hle
  calc log⁺ x = log⁺ ((√x) ^ 2) := by rw [Real.sq_sqrt hx]
    _ = 2 * log⁺ √x := by rw [posLog_pow, Nat.cast_ofNat]
    _ ≤ 2 * √x := by linarith

private lemma sqrt_finset_sum_le {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) :
    √(∑ a ∈ s, f a) ≤ ∑ a ∈ s, √(f a) := by
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun a _ ↦ Real.sqrt_nonneg _)]
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hs_ih := ih (fun x hx ↦ hf x (Finset.mem_cons_of_mem hx))
    have hprod_nn : 0 ≤ 2 * √(f a) * ∑ x ∈ s, √(f x) := mul_nonneg (mul_nonneg zero_le_two
      (Real.sqrt_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    have hfa := Real.sq_sqrt (hf a (Finset.mem_cons_self a s))
    linarith [add_sq (√(f a)) (∑ x ∈ s, √(f x))]

/-- Uniform multi-pole Cauchy sum bound without separation constants (`1 ≤ r`). -/
theorem circleAverage_posLog_norm_sum_div_sub_le {r : ℝ} (hr1 : 1 ≤ r) (S : Finset ℂ) (m : ℂ → ℤ) :
    circleAverage (fun w ↦ log⁺ ‖∑ u ∈ S, (m u : ℂ) / (w - u)‖) 0 r ≤ 2 * log⁺ (∑ u ∈ S, |(m u :
    ℝ)|) + 8 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  let M : ℝ := ∑ u ∈ S, |(m u : ℝ)|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hM0 : M = 0
  · have hm0 : ∀ u ∈ S, m u = 0 := fun u hu ↦ by
      have habs0 := le_antisymm ((Finset.single_le_sum (f := fun u : ℂ ↦ |(m u : ℝ)|) (fun _ _ ↦
        abs_nonneg _) hu).trans_eq hM0) (abs_nonneg _)
      exact_mod_cast abs_eq_zero.mp habs0
    have hsum0 : (fun w : ℂ ↦ log⁺ ‖∑ u ∈ S, (m u : ℂ) / (w - u)‖) = fun _ ↦ 0 := by
      ext w
      have h0 : (∑ u ∈ S, (m u : ℂ) / (w - u)) = 0 := Finset.sum_eq_zero fun u hu ↦ by simp [hm0 u
        hu]
      simp [h0]
    rw [hsum0, circleAverage_const]
    linarith [posLog_nonneg (x := M)]
  have hM_pos : 0 < M := hM_nn.lt_of_ne' hM0
  have hsqrt_le : ∀ z : ℤ, √|(z : ℝ)| ≤ |(z : ℝ)| := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz]
    have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    rw [Real.sqrt_le_left (abs_nonneg _)]
    nlinarith
  have hint_lhs : CircleIntegrable (fun w : ℂ ↦ log⁺ ‖∑ u ∈ S, (m u : ℂ) / (w - u)‖) 0 r := (show
    Meromorphic fun w : ℂ ↦ ∑ u ∈ S, (m u : ℂ) / (w - u) from fun z ↦ MeromorphicAt.fun_sum fun u _
    ↦ (MeromorphicAt.const (m u : ℂ) z).div ((MeromorphicAt.id z).sub (.const u
    z))).meromorphicOn.circleIntegrable_posLog_norm
  have hint_u : ∀ u ∈ S, CircleIntegrable (fun w : ℂ ↦ (2 * (|(m u : ℝ)| / M)) • ‖w - u‖ ^ (-(1 / 2
    : ℝ))) 0 r := fun u _ ↦ (circleIntegrable_norm_sub_rpow_neg_half hr0 u).const_smul (a := 2 *
    (|(m u : ℝ)| / M))
  have hpw : ∀ w ∈ sphere (0 : ℂ) |r|, log⁺ ‖∑ u ∈ S, (m u : ℂ) / (w - u)‖ ≤ 2 * log⁺ M + ∑ u ∈ S,
    (2 * (|(m u : ℝ)| / M)) • ‖w - u‖ ^ (-(1 / 2 : ℝ)) := fun w _ ↦ by
    have htri : ‖∑ u ∈ S, (m u : ℂ) / (w - u)‖ ≤ M ^ 2 * ∑ u ∈ S, (|(m u : ℝ)| / M ^ 2) * ‖w - u‖⁻¹
      := (norm_sum_le S _).trans_eq <| by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [norm_div, Complex.norm_intCast, div_eq_mul_inv]
      field_simp [hM_pos.ne']
    have hcomb_nn : 0 ≤ ∑ u ∈ S, (|(m u : ℝ)| / M ^ 2) * ‖w - u‖⁻¹ := Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg M)) (inv_nonneg.mpr (norm_nonneg _))
    have hsubadd : √(∑ u ∈ S, (|(m u : ℝ)| / M ^ 2) * ‖w - u‖⁻¹) ≤ ∑ u ∈ S, (|(m u : ℝ)| / M) * ‖w -
      u‖ ^ (-(1 / 2 : ℝ)) := (sqrt_finset_sum_le S _ fun _ _ ↦ mul_nonneg (div_nonneg (abs_nonneg _)
      (sq_nonneg M)) (inv_nonneg.mpr (norm_nonneg _))).trans <| Finset.sum_le_sum fun u _ ↦ by
      rw [Real.sqrt_mul (div_nonneg (abs_nonneg _) (sq_nonneg M)), Real.sqrt_div (abs_nonneg _),
        Real.sqrt_sq hM_nn, Real.sqrt_eq_rpow (‖w - u‖⁻¹), Real.inv_rpow (norm_nonneg _), ←
        Real.rpow_neg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hsqrt_le (m u)) hM_nn)
        (Real.rpow_nonneg (norm_nonneg _) _)
    have h1 := posLog_le_posLog (by linarith [norm_nonneg (∑ u ∈ S, (m u : ℂ) / (w - u))]) htri
    have h2 : log⁺ (M ^ 2 * ∑ u ∈ S, (|(m u : ℝ)| / M ^ 2) * ‖w - u‖⁻¹) ≤ 2 * log⁺ M + log⁺ (∑ u ∈
      S, (|(m u : ℝ)| / M ^ 2) * ‖w - u‖⁻¹) := by
      have hm := posLog_mul (x := M ^ 2) (y := ∑ u ∈ S, (|(m u : ℝ)| / M ^ 2) * ‖w - u‖⁻¹)
      rwa [posLog_pow, Nat.cast_ofNat] at hm
    have h3 : 2 * ∑ u ∈ S, (|(m u : ℝ)| / M) * ‖w - u‖ ^ (-(1 / 2 : ℝ)) = ∑ u ∈ S, (2 * (|(m u : ℝ)|
      / M)) • ‖w - u‖ ^ (-(1 / 2 : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_eq_mul]; ring
    linarith [posLog_le_two_mul_sqrt hcomb_nn]
  have h4_le : 4 / √r ≤ 4 := div_le_self (by norm_num) (Real.one_le_sqrt.mpr hr1)
  have havg_sum : ∑ u ∈ S, circleAverage (fun w ↦ (2 * (|(m u : ℝ)| / M)) • ‖w - u‖ ^ (-(1 / 2 :
    ℝ))) 0 r ≤ 8 := by
    refine (Finset.sum_le_sum (g := fun u : ℂ ↦ 2 * (|(m u : ℝ)| / M) * 4) fun u _ ↦ ?_).trans_eq ?_
    · rw [circleAverage_fun_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left ((circleAverage_norm_sub_rpow_neg_half_le hr0 u).trans h4_le)
        (mul_nonneg zero_le_two (div_nonneg (abs_nonneg _) hM_nn))
    · have h8 : (∑ u ∈ S, 2 * (|(m u : ℝ)| / M) * 4) = 8 * ∑ u ∈ S, |(m u : ℝ)| / M := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h8, ← Finset.sum_div, div_self hM_pos.ne', mul_one]
  refine (circleAverage_mono hint_lhs ((circleIntegrable_const _ 0 r).add (CircleIntegrable.fun_sum
    S hint_u)) hpw).trans ?_
  rw [circleAverage_add (circleIntegrable_const _ 0 r) (CircleIntegrable.fun_sum S hint_u),
    circleAverage_const, circleAverage_fun_sum hint_u]
  linarith

/-- Unconditional two-radius divisor mass estimate on `closedBall 0 R'` (`1 ≤ R' < R`). -/
theorem sum_abs_divisor_closedBall_le_characteristic {f : ℂ → ℂ} (hf : Meromorphic f) {R' R : ℝ}
    (hR'1 : 1 ≤ R') (hR'R : R' < R) (hD : (divisor f (closedBall 0 R')).support.Finite) : (∑ u ∈
    hD.toFinset, |(divisor f (closedBall 0 R') u : ℝ)|) ≤ R / (R - R') * (logCounting f ⊤ R +
    logCounting f⁻¹ ⊤ R) ∧ (∑ u ∈ hD.toFinset, |(divisor f (closedBall 0 R') u : ℝ)|) ≤ R / (R - R')
    * (2 * characteristic f ⊤ R + max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|)
    := by
  have hR'0 : 0 < R' := zero_lt_one.trans_le hR'1
  have hR0 : 0 < R := hR'0.trans hR'R
  have hsub_pos : 0 < R - R' := sub_pos.mpr hR'R
  let D := divisor f univ
  have hlog_ge : (R - R') / R ≤ Real.log (R / R') := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hR'0 hR0)
    have h2 : Real.log (R' / R) = -Real.log (R / R') := by rw [← Real.log_inv, inv_div]
    have h3 : R' / R - 1 = -((R - R') / R) := by field_simp [hR0.ne']; ring
    linarith
  have hpos_le := Function.locallyFinsuppWithin.sum_toClosedBall_le_logCounting (D := D⁺)
    (posPart_nonneg D) hR'1 hR'R
  have hneg_le := Function.locallyFinsuppWithin.sum_toClosedBall_le_logCounting (D := D⁻)
    (negPart_nonneg D) hR'1 hR'R
  have hpos_fin : (D⁺.toClosedBall R').support.Finite := Function.locallyFinsuppWithin.finiteSupport
    _ (isCompact_closedBall 0 |R'|)
  have hneg_fin : (D⁻.toClosedBall R').support.Finite := Function.locallyFinsuppWithin.finiteSupport
    _ (isCompact_closedBall 0 |R'|)
  let U : Finset ℂ := hD.toFinset ∪ hpos_fin.toFinset ∪ hneg_fin.toFinset
  have hsum_D : (∑ u ∈ hD.toFinset, |(divisor f (closedBall 0 R') u : ℝ)|) = ∑ u ∈ U, |(divisor f
    (closedBall 0 R') u : ℝ)| := Finset.sum_subset (Finset.subset_union_left.trans
    Finset.subset_union_left) fun u _ hu ↦ by
    simp [not_not.mp (mt hD.mem_toFinset.mpr hu)]
  have hsum_split : (∑ u ∈ U, |(divisor f (closedBall 0 R') u : ℝ)|) = (∑ᶠ u, ((D⁺.toClosedBall R' u
    : ℤ) : ℝ)) + ∑ᶠ u, ((D⁻.toClosedBall R' u : ℤ) : ℝ) := by
    rw [finsum_eq_sum_of_support_subset _ (s := U), finsum_eq_sum_of_support_subset _ (s := U), ←
      Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ closedBall (0 : ℂ) R'
      · have hu_abs : u ∈ closedBall (0 : ℂ) |R'| := by rwa [abs_of_pos hR'0]
        rw [hf.meromorphicOn.divisor_apply hu,
          Function.locallyFinsuppWithin.toClosedBall_eval_within _ hu_abs,
          Function.locallyFinsuppWithin.toClosedBall_eval_within _ hu_abs, ←
          hf.meromorphicOn.divisor_apply (mem_univ u)]
        have habs : |D u| = D⁺ u + D⁻ u := by
          change |D u| = max (D u) 0 + max (-D u) 0
          rcases le_or_gt 0 (D u) with h0 | h0
          · rw [abs_of_nonneg h0, max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), add_zero]
          · rw [abs_of_neg h0, max_eq_right h0.le, max_eq_left (neg_nonneg.mpr h0.le), zero_add]
        exact_mod_cast habs
      · have hu_abs : u ∉ closedBall (0 : ℂ) |R'| := by rwa [abs_of_pos hR'0]
        simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu,
          Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu_abs]
    · exact fun u hu ↦ Finset.mem_coe.mpr <| Finset.mem_union_right _ <| hneg_fin.mem_toFinset.mpr
        fun h0 ↦ Function.mem_support.mp hu (by simp [h0])
    · exact fun u hu ↦ Finset.mem_coe.mpr <| Finset.mem_union_left _ <| Finset.mem_union_right _ <|
        hpos_fin.mem_toFinset.mpr fun h0 ↦ Function.mem_support.mp hu (by simp [h0])
  have hN_sum : (∑ u ∈ hD.toFinset, |(divisor f (closedBall 0 R') u : ℝ)|) * Real.log (R / R') ≤
    logCounting f ⊤ R + logCounting f⁻¹ ⊤ R := by
    rw [hsum_D, hsum_split, add_mul]
    have hN0 : D⁺.logCounting R = logCounting f⁻¹ ⊤ R := by rw [logCounting_inv, logCounting_zero]
    linarith [show D⁻.logCounting R = logCounting f ⊤ R from rfl]
  have hfirst : (∑ u ∈ hD.toFinset, |(divisor f (closedBall 0 R') u : ℝ)|) ≤ R / (R - R') *
    (logCounting f ⊤ R + logCounting f⁻¹ ⊤ R) := ((le_div_iff₀ (div_pos hsub_pos hR0)).mpr <|
    (mul_le_mul_of_nonneg_left hlog_ge (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans
    hN_sum).trans_eq (by { field_simp [hsub_pos.ne', hR0.ne'] })
  refine ⟨hfirst, hfirst.trans <| mul_le_mul_of_nonneg_left ?_ (div_nonneg hR0.le hsub_pos.le)⟩
  have hNT1 : logCounting f ⊤ R ≤ characteristic f ⊤ R := le_add_of_nonneg_left (proximity_nonneg (f
    := f) (a := ⊤) R)
  have hNT2 : logCounting f⁻¹ ⊤ R ≤ characteristic f⁻¹ ⊤ R := le_add_of_nonneg_left
    (proximity_nonneg (f := f⁻¹) (a := ⊤) R)
  linarith [characteristic_sub_characteristic_inv_le hf (R := R), neg_abs_le (characteristic f ⊤ R -
    characteristic f⁻¹ ⊤ R)]

private lemma posLog_add_le (x y : ℝ) : log⁺ (x + y) ≤ log⁺ x + log⁺ y + Real.log 2 := by
  simpa [Fin.sum_univ_two, add_assoc, add_comm, add_left_comm] using posLog_sum Finset.univ ![x, y]

private lemma posLog_norm_add3_le (a b c : ℂ) : log⁺ ‖a + b + c‖ ≤ log⁺ ‖a‖ + log⁺ ‖b‖ + log⁺ ‖c‖ +
    Real.log 3 := by
  simpa [Fin.sum_univ_three, add_assoc, add_comm, add_left_comm] using posLog_norm_sum_le
    Finset.univ ![a, b, c]

/-- Explicit two-radius radial bound for `proximity (logDeriv f) ⊤ r` (`1 ≤ r < R`). -/
theorem proximity_logDeriv_top_le {f : ℂ → ℂ} (hf : Meromorphic f) {r R : ℝ} (hr1 : 1 ≤ r) (hrR : r
    < R) : proximity (logDeriv f) ⊤ r ≤ 4 * log⁺ (characteristic f ⊤ R) + 4 * log⁺ (max |Real.log ‖f
    0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) + 4 * Real.log R + 6 * log⁺ (1 / (R - r)) + 28
    := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hR1 : 1 ≤ R := hr1.trans hrR.le
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hRr_pos : 0 < R - r := sub_pos.mpr hrR
  let c₀ : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hc₀_nn : 0 ≤ c₀ := le_max_of_le_left (abs_nonneg _)
  have hTR_nn : 0 ≤ characteristic f ⊤ R := characteristic_nonneg hR1
  by_cases htop : ∃ z : ℂ, meromorphicOrderAt f z = ⊤
  · have hld_zero : logDeriv f =ᶠ[codiscrete ℂ] (0 : ℂ → ℂ) := by
      filter_upwards [hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp htop] with z hz
      simp [logDeriv_apply, hz]
    rw [proximity_congr_codiscrete hld_zero hr0.ne']
    simp only [proximity_top, Pi.zero_apply, norm_zero, posLog_zero, circleAverage_const]
    linarith [Real.log_nonneg hR1, posLog_nonneg (x := characteristic f ⊤ R), posLog_nonneg (x :=
      c₀), posLog_nonneg (x := 1 / (R - r))]
  push Not at htop
  let R₁ : ℝ := (r + R) / 2
  have hR₁_def : R₁ = (r + R) / 2 := rfl
  have hD₁_fin : (divisor f (closedBall 0 R₁)).support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport _ (isCompact_closedBall 0 R₁)
  obtain ⟨R', hR'_mem, hR'_not_bad⟩ := (Ioo_infinite (show (r + R₁) / 2 < R₁ by
    linarith)).exists_notMem_finset (hD₁_fin.toFinset.image fun u : ℂ ↦ ‖u‖)
  have hrR' : r < R' := by linarith [hR'_mem.1]
  have hR'R₁ : R' < R₁ := hR'_mem.2
  have hR'R : R' < R := by linarith
  have hR'1 : 1 ≤ R' := hr1.trans hrR'.le
  have hR'0 : 0 < R' := zero_lt_one.trans_le hR'1
  have hR'r_ge : (R - r) / 4 ≤ R' - r := by linarith [hR'_mem.1]
  have hRR'_ge : (R - r) / 2 ≤ R - R' := by linarith
  have hsphere : ∀ ζ ∈ sphere (0 : ℂ) R', meromorphicOrderAt f ζ = 0 := fun ζ hζ ↦ by
    have hζ_norm : ‖ζ‖ = R' := by simpa using hζ
    by_contra hne
    have hsupp : divisor f (closedBall 0 R₁) ζ ≠ 0 := by
      rw [hf.meromorphicOn.divisor_apply (mem_closedBall_zero_iff.mpr (by linarith))]
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (htop ζ)
      rw [← hn, WithTop.untop₀_coe]
      rintro rfl
      exact hne hn.symm
    exact hR'_not_bad (hζ_norm ▸ Finset.mem_image_of_mem _ (hD₁_fin.mem_toFinset.mpr hsupp))
  have hD_fin : (divisor f (closedBall 0 R')).support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport _ (isCompact_closedBall 0 R')
  let D := divisor f (closedBall 0 R')
  let S := hD_fin.toFinset
  have hS_lt : ∀ u ∈ S, ‖u‖ < R' := fun _ hu ↦
    norm_lt_of_mem_divisor_toFinset hf.meromorphicOn hsphere hD_fin hu
  let J : ℂ → ℂ := fun w ↦ circleAverage (fun ζ ↦ (2 * ζ / (ζ - w) ^ 2) • (Real.log ‖f ζ‖ : ℂ)) 0 R'
  let S₁ : ℂ → ℂ := fun w ↦ ∑ u ∈ S, (D u : ℂ) / (w - u)
  let S₂ : ℂ → ℂ := fun w ↦ ∑ u ∈ S, (D u : ℂ) * (conj u / ((R' : ℂ) ^ 2 - conj u * w))
  have hsphere_sub_ball : sphere (0 : ℂ) |r| ⊆ ball (0 : ℂ) R' := fun w hw ↦ by
    rw [abs_of_pos hr0, mem_sphere_zero_iff_norm] at hw
    rw [mem_ball_zero_iff, hw]
    exact hrR'
  have hcod_sph : logDeriv f =ᶠ[codiscreteWithin (sphere 0 |r|)] fun w ↦ J w + S₁ w + S₂ w := by
    filter_upwards [codiscreteWithin_mono hsphere_sub_ball
      (logDeriv_eventuallyEq_circleAverage_add_sum hR'0 hf.meromorphicOn (fun u ↦ htop u) hsphere
      hD_fin)] with w hw
    rw [hw]
    simp only [J, S₁, S₂, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by
      change (D u : ℂ) * ((w - u)⁻¹ + conj u / ((R' : ℂ) ^ 2 - conj u * w)) = _
      rw [mul_add, ← div_eq_mul_inv]
  have hJ_bound : ∀ w ∈ sphere (0 : ℂ) |r|, ‖J w‖ ≤ 32 * R * (1 / (R - r)) ^ 2 * (2 * characteristic
    f ⊤ R + c₀) := fun w hw ↦ by
    have hw_norm : ‖w‖ = r := by simpa [abs_of_pos hr0] using hw
    have hlog_int : CircleIntegrable (fun ζ : ℂ ↦ |Real.log ‖f ζ‖|) 0 R' :=
      hf.meromorphicOn.circleIntegrable_log_norm.abs
    have hker_le : ∀ ζ ∈ sphere (0 : ℂ) |R'|, ‖(2 * ζ / (ζ - w) ^ 2) • (Real.log ‖f ζ‖ : ℂ)‖ ≤ 2 *
      R' / (R' - r) ^ 2 * |Real.log ‖f ζ‖| := fun ζ hζ ↦ by
      have hζ_norm : ‖ζ‖ = R' := by simpa [abs_of_pos hR'0] using hζ
      have hR'r_pos : 0 < R' - r := sub_pos.mpr hrR'
      rw [norm_smul, norm_div, norm_mul, Complex.norm_ofNat, hζ_norm, norm_pow, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos
        hR'r_pos) (pow_le_pow_left₀ hR'r_pos.le (by linarith [norm_sub_norm_le ζ w]) 2)) (abs_nonneg
        _)
    have hcont_ker : ContinuousOn (fun ζ : ℂ ↦ ‖2 * ζ / (ζ - w) ^ 2‖) (sphere 0 |R'|) :=
      continuous_norm.comp_continuousOn <| ContinuousOn.div (by fun_prop) (by fun_prop) fun ζ hζ ↦
      pow_ne_zero 2 <| sub_ne_zero.mpr fun h ↦ by
      have hζ_norm : ‖ζ‖ = R' := by simpa [abs_of_pos hR'0] using hζ
      rw [h, hw_norm] at hζ_norm
      linarith
    have hnorm_int : CircleIntegrable (fun ζ : ℂ ↦ ‖(2 * ζ / (ζ - w) ^ 2) • (Real.log ‖f ζ‖ : ℂ)‖) 0
      R' := (circleIntegrable_congr (fun ζ _ ↦ by simp : EqOn _ _ _)).mp (hlog_int.continuousOn_mul
      hcont_ker)
    have havg_abs_log : circleAverage (fun ζ : ℂ ↦ |Real.log ‖f ζ‖|) 0 R' = proximity f ⊤ R' +
      proximity f⁻¹ ⊤ R' := by
      rw [show (fun ζ : ℂ ↦ |Real.log ‖f ζ‖|) = fun ζ ↦ log⁺ ‖f ζ‖ + log⁺ ‖f ζ‖⁻¹ from funext fun ζ
        ↦ abs_log_eq_posLog_add_posLog_inv ‖f ζ‖, circleAverage_fun_add
        hf.meromorphicOn.circleIntegrable_posLog_norm
        (by simpa using hf.inv.meromorphicOn.circleIntegrable_posLog_norm (R := R'))]
      simp [proximity_top]
    have hm1 : proximity f ⊤ R' ≤ characteristic f ⊤ R' := le_add_of_nonneg_right
      (logCounting_nonneg (f := f) (e := ⊤) hR'1)
    have hm2 : proximity f⁻¹ ⊤ R' ≤ characteristic f⁻¹ ⊤ R' := le_add_of_nonneg_right
      (logCounting_nonneg (f := f⁻¹) (e := ⊤) hR'1)
    have hm_le_T : proximity f ⊤ R' + proximity f⁻¹ ⊤ R' ≤ 2 * characteristic f ⊤ R + c₀ := by
      linarith [characteristic_sub_characteristic_inv_le hf (R := R'), neg_abs_le (characteristic f
        ⊤ R' - characteristic f⁻¹ ⊤ R'), characteristic_monotoneOn hf hR'0 hR0 hR'R.le]
    have hfac_le : 2 * R' / (R' - r) ^ 2 ≤ 32 * R * (1 / (R - r)) ^ 2 :=
      (div_le_div₀ (by positivity) (show 2 * R' ≤ 2 * R by linarith) (by positivity)
        (pow_le_pow_left₀ (by positivity) hR'r_ge 2)).trans_eq (by field_simp [hRr_pos.ne']; ring)
    have hmono := circleAverage_mono hnorm_int
      (hlog_int.const_smul (a := 2 * R' / (R' - r) ^ 2)) fun ζ hζ ↦ by
        simpa only [Pi.smul_apply, smul_eq_mul] using hker_le ζ hζ
    refine (norm_circleAverage_le_circleAverage_norm.trans hmono).trans ?_
    rw [circleAverage_smul, smul_eq_mul, havg_abs_log]
    exact mul_le_mul hfac_le hm_le_T (add_nonneg (proximity_nonneg R') (proximity_nonneg R'))
      (by positivity)
  let M : ℝ := ∑ u ∈ S, |(D u : ℝ)|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM_le : M ≤ 2 * R * (1 / (R - r)) * (2 * characteristic f ⊤ R + c₀) :=
    (sum_abs_divisor_closedBall_le_characteristic hf hR'1 hR'R hD_fin).2.trans <|
    mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_left hR0.le (by positivity) hRR'_ge).trans_eq
    (by field_simp [hRr_pos.ne'])) (by positivity)
  have hS₂_bound : ∀ w ∈ sphere (0 : ℂ) |r|, ‖S₂ w‖ ≤ 4 * M * (1 / (R - r)) := fun w hw ↦ by
    have hw_norm : ‖w‖ = r := by simpa [abs_of_pos hr0] using hw
    have hsum_le : ∑ u ∈ S, ‖(D u : ℂ) * (conj u / ((R' : ℂ) ^ 2 - conj u * w))‖ ≤ ∑ u ∈ S, |(D u :
      ℝ)| * (4 * (1 / (R - r))) := Finset.sum_le_sum fun u hu ↦ by
      rw [norm_mul, Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_left ((norm_conj_div_sq_sub_conj_mul_le (hS_lt u hu) hw_norm.le
        hrR').trans ((one_div_le_one_div_of_le (by positivity) hR'r_ge).trans_eq
        (by field_simp [hRr_pos.ne']))) (abs_nonneg _)
    exact (norm_sum_le S _).trans (hsum_le.trans_eq (by rw [← Finset.sum_mul]; ring))
  have hposLog_R : log⁺ R = Real.log R := posLog_eq_log (by rw [abs_of_nonneg hR0.le]; exact hR1)
  have hposLog_2 : log⁺ (2 : ℝ) = Real.log 2 := posLog_eq_log (by norm_num)
  have hposLog_4 : log⁺ (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, posLog_pow, Nat.cast_ofNat, hposLog_2]
  have hposLog_32 : log⁺ (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, posLog_pow, Nat.cast_ofNat, hposLog_2]
  have hposLog_M : log⁺ M ≤ 3 * Real.log 2 + Real.log R + log⁺ (1 / (R - r)) + log⁺ (characteristic
      f ⊤ R) + log⁺ c₀ := by
    linarith [posLog_le_posLog (neg_one_lt_zero.le.trans hM_nn) hM_le,
      posLog_mul (x := 2 * R * (1 / (R - r))) (y := 2 * characteristic f ⊤ R + c₀),
      posLog_mul (x := 2 * R) (y := 1 / (R - r)), posLog_mul (x := 2) (y := R),
      posLog_add_le (2 * characteristic f ⊤ R) c₀,
      posLog_mul (x := 2) (y := characteristic f ⊤ R)]
  have hJ_posLog : ∀ w ∈ sphere (0 : ℂ) |r|, log⁺ ‖J w‖ ≤ 7 * Real.log 2 + Real.log R + 2 * log⁺ (1
      / (R - r)) + log⁺ (characteristic f ⊤ R) + log⁺ c₀ := fun w hw ↦ by
    have hpow2 : log⁺ ((1 / (R - r)) ^ 2) = 2 * log⁺ (1 / (R - r)) := by
      rw [posLog_pow, Nat.cast_ofNat]
    linarith [posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) (hJ_bound w hw),
      posLog_mul (x := 32 * R * (1 / (R - r)) ^ 2) (y := 2 * characteristic f ⊤ R + c₀),
      posLog_mul (x := 32 * R) (y := (1 / (R - r)) ^ 2), posLog_mul (x := 32) (y := R),
      posLog_add_le (2 * characteristic f ⊤ R) c₀,
      posLog_mul (x := 2) (y := characteristic f ⊤ R)]
  have hS₂_posLog : ∀ w ∈ sphere (0 : ℂ) |r|, log⁺ ‖S₂ w‖ ≤ 2 * Real.log 2 + log⁺ M + log⁺ (1 / (R -
      r)) := fun w hw ↦ by
    linarith [posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) (hS₂_bound w hw),
      posLog_mul (x := 4 * M) (y := 1 / (R - r)), posLog_mul (x := 4) (y := M)]
  let B_J : ℝ := 7 * Real.log 2 + Real.log R + 2 * log⁺ (1 / (R - r)) + log⁺ (characteristic f ⊤ R)
    + log⁺ c₀
  let B_S₂ : ℝ := 2 * Real.log 2 + log⁺ M + log⁺ (1 / (R - r))
  have hS₁_int : CircleIntegrable (fun w : ℂ ↦ log⁺ ‖S₁ w‖) 0 r := (show Meromorphic S₁ from fun z ↦
    MeromorphicAt.fun_sum fun u _ ↦ (MeromorphicAt.const (D u : ℂ) z).div ((MeromorphicAt.id z).sub
    (.const u z))).meromorphicOn.circleIntegrable_posLog_norm
  have hcod_posLog : (fun w : ℂ ↦ log⁺ ‖logDeriv f w‖) =ᶠ[codiscreteWithin (sphere 0 |r|)] fun w ↦
    log⁺ ‖J w + S₁ w + S₂ w‖ := hcod_sph.mono fun w hw ↦ congrArg (fun z ↦ log⁺ ‖z‖) hw
  have hsum_int : CircleIntegrable (fun w : ℂ ↦ log⁺ ‖J w + S₁ w + S₂ w‖) 0 r :=
    (circleIntegrable_congr_codiscreteWithin hcod_posLog).mp
    hf.logDeriv.meromorphicOn.circleIntegrable_posLog_norm
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlog3_le : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have havg_S₁ := circleAverage_posLog_norm_sum_div_sub_le hr1 S D
  rw [proximity_top, circleAverage_congr_codiscreteWithin hcod_posLog hr0.ne']
  refine (circleAverage_mono hsum_int
    ((circleIntegrable_const (B_J + B_S₂ + Real.log 3) 0 r).add hS₁_int) fun w hw ↦ ?_).trans ?_
  · dsimp only [Pi.add_apply]
    linarith [posLog_norm_add3_le (J w) (S₁ w) (S₂ w), hJ_posLog w hw, hS₂_posLog w hw]
  rw [circleAverage_add (circleIntegrable_const _ 0 r) hS₁_int, circleAverage_const]
  dsimp only [B_J, B_S₂]
  linarith

/-- Pole multiplicity doubling: `(divisor (deriv f) univ)⁻ ≤ 2 • (divisor f univ)⁻`. -/
theorem negPart_divisor_deriv_le {f : ℂ → ℂ} (hf : Meromorphic f) : (divisor (deriv f) univ)⁻ ≤ 2 •
    (divisor f univ)⁻ := fun z ↦ by
  have hz : z ∈ (univ : Set ℂ) := mem_univ z
  change max (-(divisor (deriv f) univ z)) 0 ≤ 2 * max (-(divisor f univ z)) 0
  rcases le_or_gt 0 (meromorphicOrderAt f z) with h0 | hneg
  · obtain ⟨g, hg_an, hfg⟩ := (hf z).meromorphicOrderAt_nonneg_iff.mp h0
    have hd0 : 0 ≤ meromorphicOrderAt (deriv f) z := (meromorphicOrderAt_congr
      hfg.nhdsNE_deriv).symm ▸ hg_an.deriv.meromorphicOrderAt_nonneg
    have hdiv_nn : 0 ≤ divisor (deriv f) univ z := by
      rw [hf.deriv.meromorphicOn.divisor_apply hz]
      cases hm : meromorphicOrderAt (deriv f) z with
      | top => simp
      | coe n => rw [hm] at hd0; simpa using hd0
    omega
  · lift meromorphicOrderAt f z to ℤ using (fun htop ↦ by simp [htop] at hneg) with n hn
    have hn_lt : n < 0 := by exact_mod_cast (hn.symm ▸ hneg : (n : WithTop ℤ) < 0)
    rw [hf.meromorphicOn.divisor_apply hz, ← hn, hf.deriv.meromorphicOn.divisor_apply hz,
      meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (Int.cast_ne_zero.mpr hn_lt.ne) hn.symm]
    simp only [WithTop.untop₀_coe]
    omega

/-- For `Meromorphic f` and `1 ≤ r`, `logCounting (deriv f) ⊤ r ≤ 2 * logCounting f ⊤ r`. -/
theorem logCounting_deriv_top_le {f : ℂ → ℂ} (hf : Meromorphic f) {r : ℝ} (hr1 : 1 ≤ r) :
    logCounting (deriv f) ⊤ r ≤ 2 * logCounting f ⊤ r := by
  simp only [logCounting_top]
  have hle := Function.locallyFinsuppWithin.logCounting_le (negPart_divisor_deriv_le hf) hr1
  have hadd : ((divisor f univ)⁻ + (divisor f univ)⁻).logCounting r =
      2 * (divisor f univ)⁻.logCounting r := by
    rw [Function.locallyFinsuppWithin.logCounting.map_add, Pi.add_apply, two_mul]
  rwa [two_smul, hadd] at hle

/-- Submultiplicative proximity decomposition for `deriv f` (`r ≠ 0`). -/
theorem proximity_deriv_top_le {f : ℂ → ℂ} (hf : Meromorphic f) {r : ℝ} (hr0 : r ≠ 0) : proximity
    (deriv f) ⊤ r ≤ proximity (logDeriv f) ⊤ r + proximity f ⊤ r := by
  by_cases htop : ∃ z : ℂ, meromorphicOrderAt f z = ⊤
  · have hd0 : deriv f =ᶠ[codiscrete ℂ] 0 := by
      simpa [deriv_const] using
        (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp htop).codiscrete_deriv
    rw [proximity_congr_codiscrete hd0 hr0, proximity_top]
    simp only [Pi.zero_apply, norm_zero, posLog_zero, circleAverage_const]
    exact add_nonneg (proximity_nonneg (f := logDeriv f) (a := ⊤) r) (proximity_nonneg (f := f) (a
      := ⊤) r)
  push Not at htop
  have hmul : logDeriv f * f =ᶠ[codiscrete ℂ] deriv f := by
    filter_upwards [hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
      (fun z _ ↦ htop z)] with z hz
    rw [Pi.mul_apply, logDeriv_apply, div_mul_cancel₀ _ hz]
  rw [← proximity_congr_codiscrete hmul hr0]
  exact proximity_mul_top_le hf.logDeriv hf r

/-- `characteristic (deriv f) ⊤ r ≤ 2 * characteristic f ⊤ r + proximity (logDeriv f) ⊤ r`. -/
theorem characteristic_deriv_top_le_add_proximity_logDeriv {f : ℂ → ℂ} (hf : Meromorphic f) {r : ℝ}
    (hr1 : 1 ≤ r) : characteristic (deriv f) ⊤ r ≤ 2 * characteristic f ⊤ r + proximity (logDeriv f)
    ⊤ r := by
  have hm_nn : 0 ≤ proximity f ⊤ r := proximity_nonneg r
  simp only [characteristic, Pi.add_apply]
  linarith [proximity_deriv_top_le hf (zero_lt_one.trans_le hr1).ne', logCounting_deriv_top_le hf
    hr1]

/-- Explicit two-radius radial bound for `characteristic (deriv f) ⊤ r` (`1 ≤ r < R`). -/
theorem characteristic_deriv_top_le {f : ℂ → ℂ} (hf : Meromorphic f) {r R : ℝ} (hr1 : 1 ≤ r) (hrR :
    r < R) : characteristic (deriv f) ⊤ r ≤ 2 * characteristic f ⊤ r + 4 * log⁺ (characteristic f ⊤
    R) + 4 * log⁺ (max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) + 4 * Real.log
    R + 6 * log⁺ (1 / (R - r)) + 28 := by
  linarith [characteristic_deriv_top_le_add_proximity_logDeriv hf hr1, proximity_logDeriv_top_le hf
    hr1 hrR]

/-- Every `k`-th complex derivative `iteratedDeriv k f` of a meromorphic function is meromorphic. -/
theorem meromorphic_iteratedDeriv {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ) :
    Meromorphic (iteratedDeriv k f) := by
  rw [iteratedDeriv_eq_iterate]; exact hf.iterated_deriv

/-- Simultaneous two-radius radial bounds for `proximity (iteratedDeriv k f / f) ⊤ r` and
`characteristic (iteratedDeriv k f) ⊤ r` (`1 ≤ r < R`). -/
theorem exists_proximity_iteratedDeriv_div_and_characteristic_le {f : ℂ → ℂ} (hf : Meromorphic f) (k
    : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ ⦃r R : ℝ⦄, 1 ≤ r → r < R → proximity (fun z ↦
    iteratedDeriv k f z / f z) ⊤ r ≤ A * (log⁺ (characteristic f ⊤ R) + Real.log R + log⁺ (1 / (R -
    r))) + B ∧ characteristic (iteratedDeriv k f) ⊤ r ≤ 2 ^ k * characteristic f ⊤ R + A * (log⁺
    (characteristic f ⊤ R) + Real.log R + log⁺ (1 / (R - r))) + B := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, 1, le_rfl, fun r R hr1 hrR ↦ ⟨?_, ?_⟩⟩
    · have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
      simp only [iteratedDeriv_zero, zero_mul, zero_add]
      by_cases htop : ∃ z : ℂ, meromorphicOrderAt f z = ⊤
      · have h0 : (fun z ↦ f z / f z) =ᶠ[codiscrete ℂ] (0 : ℂ → ℂ) := by
          filter_upwards [hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp htop]
            with z hz; simp [hz]
        rw [proximity_congr_codiscrete h0 hr0, proximity_top]
        simp [circleAverage_const]
      · push Not at htop
        have h1 : (fun z ↦ f z / f z) =ᶠ[codiscrete ℂ] fun _ : ℂ ↦ (1 : ℂ) := by
          filter_upwards [hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
            (fun z _ ↦ htop z)] with z hz; exact div_self hz
        rw [proximity_congr_codiscrete h1 hr0, proximity_const]
        simp
    · simp only [iteratedDeriv_zero, pow_zero, one_mul, zero_mul, add_zero]
      linarith [characteristic_monotoneOn hf (zero_lt_one.trans_le hr1) ((zero_lt_one.trans_le
        hr1).trans hrR) hrR.le]
  | succ k ih =>
    obtain ⟨A, hA, B, hB, hAB⟩ := ih
    let g : ℂ → ℂ := iteratedDeriv k f
    have hg : Meromorphic g := meromorphic_iteratedDeriv hf k
    let cg : ℝ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
    let B_g : ℝ := A * Real.log 2 + B
    let A' : ℝ := 3 * A + 14
    let B' : ℝ := 4 * log⁺ A + 4 * log⁺ B_g + 4 * log⁺ cg + (2 * A + 4 * (k : ℝ) + 20) * Real.log 2
      + 3 * B + 28
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hB'_ge1 : 1 ≤ B' := by
      dsimp only [B']
      nlinarith [posLog_nonneg (x := A), posLog_nonneg (x := B_g), posLog_nonneg (x := cg)]
    refine ⟨A', by positivity, B', hB'_ge1, fun r R hr1 hrR ↦ ?_⟩
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hR1 : 1 ≤ R := hr1.trans hrR.le
    let X : ℝ := log⁺ (characteristic f ⊤ R) + Real.log R + log⁺ (1 / (R - r))
    have hX_nn : 0 ≤ X := add_nonneg (add_nonneg posLog_nonneg (Real.log_nonneg hR1)) posLog_nonneg
    by_cases htop_g : ∃ z : ℂ, meromorphicOrderAt g z = ⊤
    · have hg0 := hg.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp htop_g
      have hg'0 : iteratedDeriv (k + 1) f =ᶠ[codiscrete ℂ] (0 : ℂ → ℂ) := by
        rw [iteratedDeriv_succ]
        simpa [deriv_const] using hg0.codiscrete_deriv
      have hdiv0 : (fun z ↦ iteratedDeriv (k + 1) f z / f z) =ᶠ[codiscrete ℂ] (0 : ℂ → ℂ) :=
        hg'0.mono fun z hz ↦ by simp [hz]
      refine ⟨?_, ?_⟩
      · rw [proximity_congr_codiscrete hdiv0 hr0.ne', proximity_top]
        simp only [Pi.zero_apply, norm_zero, posLog_zero, circleAverage_const]
        exact add_nonneg (mul_nonneg (by positivity) hX_nn) (zero_le_one.trans hB'_ge1)
      · rw [characteristic_congr_codiscrete hg'0 hr0.ne', characteristic_zero]
        exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (characteristic_nonneg hR1))
          (mul_nonneg (by positivity) hX_nn)) (zero_le_one.trans hB'_ge1)
    push Not at htop_g
    let R_m : ℝ := (r + R) / 2
    have hRm_def : R_m = (r + R) / 2 := rfl
    have hrRm : r < R_m := by linarith
    have hRmR : R_m < R := by linarith
    have hRm1 : 1 ≤ R_m := hr1.trans hrRm.le
    have hcod_tel : (fun z ↦ iteratedDeriv (k + 1) f z / f z) =ᶠ[codiscrete ℂ] logDeriv g * fun z ↦
      g z / f z := by
      filter_upwards [hg.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero (fun z _ ↦ htop_g
        z)] with z hz
      rw [iteratedDeriv_succ, Pi.mul_apply, logDeriv_apply, div_mul_div_cancel₀ hz]
    have hposLog_2 : log⁺ (2 : ℝ) = Real.log 2 := posLog_eq_log (by norm_num)
    have hinv_half : log⁺ (1 / ((R - r) / 2)) ≤ log⁺ (1 / (R - r)) + Real.log 2 := by
      rw [one_div_div, div_eq_mul_one_div]; linarith [posLog_mul (x := 2) (y := 1 / (R - r))]
    have hinv_gap : log⁺ (1 / (R_m - r)) ≤ log⁺ (1 / (R - r)) + Real.log 2 := by
      rwa [show R_m - r = (R - r) / 2 by linarith [hRm_def]]
    have hinv_gap2 : log⁺ (1 / (R - R_m)) ≤ log⁺ (1 / (R - r)) + Real.log 2 := by
      rwa [show R - R_m = (R - r) / 2 by linarith [hRm_def]]
    have hlog_Rm : Real.log R_m ≤ Real.log R := Real.log_le_log (zero_lt_one.trans_le hRm1) hRmR.le
    have hTg_Rm : characteristic g ⊤ R_m ≤ 2 ^ k * characteristic f ⊤ R + A * X + B_g := by
      have h2 := (hAB hRm1 hRmR).2
      dsimp only [X, B_g]
      nlinarith
    have hposLog_X : log⁺ X ≤ X := (posLog_le_abs X).trans_eq (abs_of_nonneg hX_nn)
    have hposLog_Tg : log⁺ (characteristic g ⊤ R_m) ≤ log⁺ (characteristic f ⊤ R) + X + log⁺ A +
      log⁺ B_g + ((k : ℝ) + 3) * Real.log 2 := by
      have hTg_nn := characteristic_nonneg (f := g) (a := ⊤) hRm1
      have h4 : log⁺ ((2 : ℝ) ^ k * characteristic f ⊤ R) ≤ (k : ℝ) * Real.log 2 + log⁺
        (characteristic f ⊤ R) := by
        have hm := posLog_mul (x := (2 : ℝ) ^ k) (y := characteristic f ⊤ R)
        rwa [posLog_pow, hposLog_2] at hm
      linarith [posLog_le_posLog (by linarith) hTg_Rm, posLog_add_le (2 ^ k * characteristic f ⊤ R +
        A * X) B_g, posLog_add_le (2 ^ k * characteristic f ⊤ R) (A * X), posLog_mul (x := A) (y :=
        X)]
    have hprox_g' := proximity_logDeriv_top_le hg hr1 hrRm
    have hprox_gk : proximity (fun z ↦ g z / f z) ⊤ r ≤ A * X + B := (hAB hr1 hrR).1
    have hprox_tel : proximity (fun z ↦ iteratedDeriv (k + 1) f z / f z) ⊤ r ≤ proximity (logDeriv
      g) ⊤ r + proximity (fun z ↦ g z / f z) ⊤ r := by
      rw [proximity_congr_codiscrete hcod_tel hr0.ne']
      exact proximity_mul_top_le hg.logDeriv (hg.div hf) r
    have hchar_g' : characteristic (iteratedDeriv (k + 1) f) ⊤ r ≤ 2 * characteristic g ⊤ R_m +
      proximity (logDeriv g) ⊤ r := by
      rw [iteratedDeriv_succ]
      linarith [characteristic_deriv_top_le_add_proximity_logDeriv hg hr1, characteristic_monotoneOn
        hg hr0 (zero_lt_one.trans_le hRm1) hrRm.le]
    have hX_def : X = log⁺ (characteristic f ⊤ R) + Real.log R + log⁺ (1 / (R - r)) := rfl
    have hpow : 2 * ((2 : ℝ) ^ k * characteristic f ⊤ R) =
        (2 : ℝ) ^ (k + 1) * characteristic f ⊤ R := by rw [pow_succ']; ring
    dsimp only [A', B', B_g] at hTg_Rm hposLog_Tg ⊢
    refine ⟨?_, ?_⟩ <;> nlinarith [posLog_nonneg (x := characteristic f ⊤ R),
      Real.log_nonneg hR1, posLog_nonneg (x := 1 / (R - r)), hX_def]

/-- Two-radius radial bound for `proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r`. -/
theorem exists_proximity_iteratedDeriv_div_top_le {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ) : ∃ A :
    ℝ, 0 ≤ A ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ ⦃r R : ℝ⦄, 1 ≤ r → r < R → proximity (fun z ↦ iteratedDeriv k f z
    / f z) ⊤ r ≤ A * (log⁺ (characteristic f ⊤ R) + Real.log R + log⁺ (1 / (R - r))) + B := by
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_proximity_iteratedDeriv_div_and_characteristic_le hf k
  exact ⟨A, hA, B, hB, fun r R hr1 hrR ↦ (hAB hr1 hrR).1⟩

/-- Two-radius radial bound for `characteristic (iteratedDeriv k f) ⊤ r`. -/
theorem exists_characteristic_iteratedDeriv_top_le {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ) : ∃ A :
    ℝ, 0 ≤ A ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ ⦃r R : ℝ⦄, 1 ≤ r → r < R → characteristic (iteratedDeriv k f) ⊤ r
    ≤ 2 ^ k * characteristic f ⊤ R + A * (log⁺ (characteristic f ⊤ R) + Real.log R + log⁺ (1 / (R -
    r))) + B := by
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_proximity_iteratedDeriv_div_and_characteristic_le hf k
  exact ⟨A, hA, B, hB, fun r R hr1 hrR ↦ (hAB hr1 hrR).2⟩

/-! ### Section 3: Finite-Order Unconditional Bounds, Borel's Lemma, and Nevanlinna's Lemma -/

private lemma characteristic_two_mul_bounds {f : ℂ → ℂ} {C τ R₀ r : ℝ} (hτ : 0 ≤ τ)
    (hR₀ : ∀ b, R₀ ≤ b → ‖characteristic f ⊤ b‖ ≤ C * ‖b ^ τ‖) (hr2 : 2 ≤ r) (hrR₀ : R₀ ≤ r) :
    characteristic f ⊤ (2 * r) ≤ C * (2 * r) ^ τ ∧
      log⁺ (characteristic f ⊤ (2 * r)) + Real.log (2 * r) + log⁺ (1 / (2 * r - r)) ≤
        log⁺ C + (τ + 1) * Real.log 2 + (τ + 1) * Real.log r := by
  have h2r1 : (1 : ℝ) ≤ 2 * r := by linarith
  have hT : characteristic f ⊤ (2 * r) ≤ C * (2 * r) ^ τ := by
    have hb := hR₀ (2 * r) (by linarith)
    rwa [Real.norm_of_nonneg (characteristic_nonneg h2r1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hb
  have hlog : Real.log (2 * r) = Real.log 2 + Real.log r := Real.log_mul two_ne_zero (by positivity)
  have h3 : log⁺ ((2 * r) ^ τ) = τ * (Real.log 2 + Real.log r) := by
    rw [posLog_rpow (by linarith) hτ,
      posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; linarith), hlog]
  have hinv : log⁺ (1 / (2 * r - r)) = 0 := by
    rw [show 2 * r - r = r by ring, posLog_eq_zero_iff, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hT_nn : 0 ≤ characteristic f ⊤ (2 * r) := characteristic_nonneg h2r1
  exact ⟨hT, by
    linarith [posLog_le_posLog (neg_one_lt_zero.le.trans hT_nn) hT,
      posLog_mul (x := C) (y := (2 * r) ^ τ)]⟩

/-- Unconditional `O(log r)` logarithmic-derivative bound for finite-order meromorphic functions. -/
theorem isBigO_proximity_iteratedDeriv_div_log {f : ℂ → ℂ} (hf : Meromorphic f) (hord :
    IsFiniteNevanlinnaOrder f) (k : ℕ) : proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ =O[atTop]
    Real.log := by
  obtain ⟨σ, hσ, hσ_le⟩ := hord
  obtain ⟨C, _, hC_ev⟩ := (hσ_le (σ + 1) (by linarith)).exists_pos
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (Asymptotics.isBigOWith_iff.mp hC_ev)
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_proximity_iteratedDeriv_div_top_le hf k
  refine IsBigO.of_bound (A * (σ + 2 + log⁺ C + (σ + 2) * Real.log 2) + B) ?_
  filter_upwards [Filter.eventually_ge_atTop (max (Real.exp 1) R₀)] with r hr
  have hr_exp : Real.exp 1 ≤ r := (le_max_left _ _).trans hr
  have hr2 : 2 ≤ r := (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]).trans
    hr_exp
  have hlog_ge1 : 1 ≤ Real.log r := by simpa using Real.log_le_log (Real.exp_pos 1) hr_exp
  have ⟨_, hsum⟩ :=
    characteristic_two_mul_bounds (by linarith) hR₀ hr2 ((le_max_right _ _).trans hr)
  have hprox := hAB (by linarith) (show r < 2 * r by linarith)
  rw [Real.norm_of_nonneg (proximity_nonneg r), Real.norm_of_nonneg (zero_le_one.trans hlog_ge1)]
  nlinarith [add_nonneg (mul_nonneg hA (add_nonneg (posLog_nonneg (x := C)) (mul_nonneg
    (by linarith : 0 ≤ σ + 2) (Real.log_nonneg one_le_two)))) (zero_le_one.trans hB)]

/-- Special case `k = 1` of `isBigO_proximity_iteratedDeriv_div_log`. -/
theorem isBigO_proximity_logDeriv_log {f : ℂ → ℂ} (hf : Meromorphic f) (hord :
    IsFiniteNevanlinnaOrder f) : proximity (logDeriv f) ⊤ =O[atTop] Real.log := by
  have h1 := isBigO_proximity_iteratedDeriv_div_log hf hord 1
  rwa [show (fun z ↦ iteratedDeriv 1 f z / f z) = logDeriv f from funext fun z ↦ by rw
    [iteratedDeriv_one, logDeriv_apply]] at h1

/-- Unconditional order stability: `nevanlinnaOrder (iteratedDeriv k f) ≤ nevanlinnaOrder f`. -/
theorem nevanlinnaOrder_iteratedDeriv_le {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ) : nevanlinnaOrder
    (iteratedDeriv k f) ≤ nevanlinnaOrder f := by
  rcases eq_or_ne (nevanlinnaOrder f) ⊤ with htop | hne
  · simp [htop]
  lift nevanlinnaOrder f to ℝ≥0 using hne with σ hσ
  refine nevanlinnaOrder_le_coe_iff.mpr fun σ' hσ' ↦ ?_
  let τ : ℝ := ((σ : ℝ) + σ') / 2
  have hστ : (σ : ℝ) < τ := by dsimp only [τ]; linarith
  have hτσ' : τ < σ' := by dsimp only [τ]; linarith
  have hτ_pos : 0 < τ := σ.coe_nonneg.trans_lt hστ
  have hσ'_pos : 0 < σ' := hτ_pos.trans hτσ'
  obtain ⟨C, _, hC_ev⟩ := ((nevanlinnaOrder_le_coe_iff.mp hσ.ge) τ hστ).exists_pos
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (Asymptotics.isBigOWith_iff.mp hC_ev)
  obtain ⟨A, hA, B, _, hAB⟩ := exists_characteristic_iteratedDeriv_top_le hf k
  have hrpow_O : (fun r : ℝ ↦ r ^ τ) =O[atTop] fun r : ℝ ↦ r ^ σ' := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_of_nonneg
      (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow_of_exponent_le hr hτσ'.le
  let D₁ : ℝ := (2 : ℝ) ^ k * C * (2 : ℝ) ^ τ
  let D₂ : ℝ := A * (τ + 1)
  let D₃ : ℝ := A * (log⁺ C + (τ + 1) * Real.log 2) + B
  have hmaj_O : (fun r : ℝ ↦ D₁ * r ^ τ + D₂ * Real.log r + D₃ * 1) =O[atTop] fun r : ℝ ↦ r ^ σ' :=
    ((hrpow_O.const_mul_left D₁).add ((isLittleO_log_rpow_atTop hσ'_pos).isBigO.const_mul_left
    D₂)).add ((isLittleO_const_left.mpr <| .inr <| tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop
    hσ'_pos)).isBigO.const_mul_left D₃)
  refine (IsBigO.of_norm_eventuallyLE ?_).trans hmaj_O
  filter_upwards [Filter.eventually_ge_atTop (max 2 R₀)] with r hr
  have hr2 : 2 ≤ r := (le_max_left _ _).trans hr
  have hr1 : 1 ≤ r := by linarith
  have ⟨hT_2r, hsum⟩ :=
    characteristic_two_mul_bounds hτ_pos.le hR₀ hr2 ((le_max_right _ _).trans hr)
  have hchar := hAB hr1 (show r < 2 * r by linarith)
  have h2k_T : (2 : ℝ) ^ k * characteristic f ⊤ (2 * r) ≤ D₁ * r ^ τ := (mul_le_mul_of_nonneg_left
    hT_2r (by positivity)).trans_eq
    (by rw [Real.mul_rpow zero_le_two (by positivity)]; dsimp only [D₁]; ring)
  have hle : characteristic (iteratedDeriv k f) ⊤ r ≤ D₁ * r ^ τ + D₂ * Real.log r + D₃ * 1 := by
    dsimp only [D₂, D₃]; nlinarith
  simpa only [Real.norm_of_nonneg (characteristic_nonneg hr1)] using hle

/-- Special case `k = 1` of `nevanlinnaOrder_iteratedDeriv_le`. -/
theorem nevanlinnaOrder_deriv_le {f : ℂ → ℂ} (hf : Meromorphic f) : nevanlinnaOrder (deriv f) ≤
    nevanlinnaOrder f := by
  simpa [iteratedDeriv_one] using nevanlinnaOrder_iteratedDeriv_le hf 1

/-- Any subset `E ⊆ ℝ` with `volume E < ⊤` is avoided frequently as `r → +∞`. -/
theorem frequently_notMem_atTop_of_volume_lt_top {E : Set ℝ} (hE : volume E < ⊤) : ∃ᶠ r in atTop, r
    ∉ E := by
  by_contra hnot
  have hev : ∀ᶠ r in atTop, r ∈ E := by simpa [Filter.not_frequently] using hnot
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  exact lt_irrefl ⊤ (((Real.volume_Ici (a := M)).symm.trans_le (measure_mono hM)).trans_lt hE)

private lemma borel_step_volume_le {r₀ B : ℝ} {φ : ℝ → ℝ} (hmono : MonotoneOn φ (Ici r₀)) (hφ₀ : 0 <
    φ r₀) {ε η : ℝ} (hε : 0 < ε) : ∀ (n k : ℕ) (a : ℝ) (S : Set ℝ), r₀ ≤ a → S ⊆ {r ∈ Ici r₀ | 2 * φ
    r < φ (r + 1 / φ r)} ∩ Icc a B → (∀ x ∈ S, η ≤ 1 / φ x) → B - a < (n : ℝ) * η → (2 : ℝ) ^ k * φ
    r₀ ≤ φ a → volume S ≤ ENNReal.ofReal (ε / 2 ^ (k + 1) + 2 / (2 ^ k * φ r₀)) := by
  intro n
  induction n with
  | zero =>
    intro k a S _ hS _ hlen _
    rw [Nat.cast_zero, zero_mul] at hlen
    simp [Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by linarith [(hS hx).2.1, (hS hx).2.2]]
  | succ n ih =>
    intro k a S ha hS hstep hlen hφa
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    have hbdd : BddBelow S := ⟨a, fun y hy ↦ (hS hy).2.1⟩
    obtain ⟨x, hxS, hx_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) (div_pos hε
      (by positivity) : 0 < ε / 2 ^ (k + 2)))
    have hax : a ≤ x := (hS hxS).2.1
    have hφx_ge : (2 : ℝ) ^ k * φ r₀ ≤ φ x := hφa.trans (hmono ha (ha.trans hax) hax)
    have hφx_pos : 0 < φ x := lt_of_lt_of_le (mul_pos (by positivity) hφ₀) hφx_ge
    let a' : ℝ := x + 1 / φ x
    have hvol_S' := ih (k + 1) a' (S ∩ Ici a')
      (by { dsimp only [a']; linarith [one_div_pos.mpr hφx_pos] }) (fun y hy ↦ ⟨(hS hy.1).1, hy.2,
      (hS hy.1).2.2⟩) (fun y hy ↦ hstep y hy.1)
      (by have := hstep x hxS; push_cast at hlen; dsimp only [a']; linarith)
      (by have := (hS hxS).1.2; rw [pow_succ']; linarith)
    have hcov : S ⊆ Icc (x - ε / 2 ^ (k + 2)) a' ∪ (S ∩ Ici a') := fun y hy ↦ (lt_or_ge y a').imp
      (fun hlt ↦ ⟨by linarith [csInf_le hbdd hy], hlt.le⟩) (fun hge ↦ ⟨hy, hge⟩)
    have hinv_le : 1 / φ x ≤ 1 / ((2 : ℝ) ^ k * φ r₀) := one_div_le_one_div_of_le (mul_pos
      (by positivity) hφ₀) hφx_ge
    calc volume S
      _ ≤ volume (Icc (x - ε / 2 ^ (k + 2)) a') + volume (S ∩ Ici a') := (measure_mono hcov).trans
        (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (ε / 2 ^ (k + 2) + 1 / φ x) + ENNReal.ofReal (ε / 2 ^ (k + 2) + 2 / (2 ^ (k
        + 1) * φ r₀)) := by
          rw [Real.volume_Icc, (show a' - (x - ε / 2 ^ (k + 2)) = ε / 2 ^ (k + 2) + 1 / φ x by
            dsimp only [a']; ring)]
          exact add_le_add le_rfl hvol_S'
      _ = ENNReal.ofReal ((ε / 2 ^ (k + 2) + 1 / φ x) + (ε / 2 ^ (k + 2) + 2 / (2 ^ (k + 1) * φ
        r₀))) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (ε / 2 ^ (k + 1) + 2 / (2 ^ k * φ r₀)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ε / 2 ^ (k + 2) + ε / 2 ^ (k + 2) = ε / 2 ^ (k + 1) := by
            rw [pow_succ _ (k + 1)]
            ring
          have h2 : 1 / ((2 : ℝ) ^ k * φ r₀) + 2 / (2 ^ (k + 1) * φ r₀) = 2 / (2 ^ k * φ r₀) := by
            rw [pow_succ']
            field_simp [hφ₀.ne']
            ring
          linarith

/-- Borel's monotone growth lemma on `Ici r₀` outside a Borel set of volume `≤ 2 / φ r₀`. -/
theorem exists_measurableSet_volume_lt_top_of_monotoneOn {r₀ : ℝ} {φ : ℝ → ℝ} (hmono : MonotoneOn φ
    (Ici r₀)) (hφ₀ : 0 < φ r₀) : ∃ E : Set ℝ, MeasurableSet E ∧ volume E ≤ ENNReal.ofReal (2 / φ r₀)
    ∧ volume E < ⊤ ∧ ∀ ⦃r : ℝ⦄, r₀ ≤ r → r ∉ E → φ (r + 1 / φ r) ≤ 2 * φ r := by
  let E : Set ℝ := {r ∈ Ici r₀ | 2 * φ r < φ (r + 1 / φ r)}
  let φ_ext : ℝ → ℝ := fun r ↦ φ (max r r₀)
  have hφ_ext_meas : Measurable φ_ext := (show Monotone φ_ext from fun x y hxy ↦ hmono (le_max_right
    _ _) (le_max_right _ _) (max_le_max_right r₀ hxy)).measurable
  have hE_eq : E = Ici r₀ ∩ {r : ℝ | 2 * φ_ext r < φ_ext (r + 1 / φ_ext r)} := by
    ext r
    change r ∈ Ici r₀ ∧ 2 * φ r < φ (r + 1 / φ r) ↔ r ∈ Ici r₀ ∧ 2 * φ_ext r < φ_ext (r + 1 / φ_ext
      r)
    refine and_congr_right fun hr ↦ ?_
    have hr' : r₀ ≤ r := hr
    have h1 : φ_ext r = φ r := congrArg φ (max_eq_left hr')
    have hpos : 0 < φ r := hφ₀.trans_le (hmono le_rfl hr' hr')
    have h2 : φ_ext (r + 1 / φ_ext r) = φ (r + 1 / φ r) := by
      rw [h1]; exact congrArg φ (max_eq_left (by linarith [one_div_pos.mpr hpos]))
    rw [h2, h1]
  have hE_meas : MeasurableSet E := hE_eq ▸ measurableSet_Ici.inter (measurableSet_lt
    (measurable_const.mul hφ_ext_meas) (hφ_ext_meas.comp (measurable_id.add (measurable_const.div
    hφ_ext_meas))))
  have hfin_bound : ∀ N : ℕ, volume (E ∩ Icc r₀ (r₀ + N)) ≤ ENNReal.ofReal (2 / φ r₀) := fun N ↦ by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    let B : ℝ := r₀ + N
    have hr₀B1 : r₀ ≤ B + 1 := by dsimp only [B]; linarith [Nat.cast_nonneg (α := ℝ) N]
    let η : ℝ := 1 / φ (B + 1)
    let n : ℕ := ⌊(B - r₀) / η⌋₊ + 1
    have hη_pos : 0 < η := one_div_pos.mpr (hφ₀.trans_le (hmono le_rfl hr₀B1 hr₀B1))
    have hvol := borel_step_volume_le hmono hφ₀ (ε := 2 * (δ : ℝ)) (η := η) (by positivity) n 0 r₀
      (E ∩ Icc r₀ B) le_rfl Subset.rfl (fun x hx ↦ one_div_le_one_div_of_le (hφ₀.trans_le (hmono
      le_rfl hx.2.1 hx.2.1)) (hmono hx.2.1 hr₀B1 (hx.2.2.trans (by linarith)))) ((div_lt_iff₀
      hη_pos).mp (by { dsimp only [n]; push_cast; exact Nat.lt_floor_add_one _ })) (by simp)
    rwa [(show (2 * (δ : ℝ)) / 2 ^ (0 + 1) + 2 / (2 ^ 0 * φ r₀) = 2 / φ r₀ + (δ : ℝ) by ring),
      ENNReal.ofReal_add (by positivity) δ.coe_nonneg, ENNReal.ofReal_coe_nnreal] at hvol
  have hE_union : (⋃ N : ℕ, E ∩ Icc r₀ (r₀ + N)) = E := by
    ext r
    simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    refine ⟨fun ⟨_, hxE, _⟩ ↦ hxE, fun hxE ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (r - r₀)
    exact ⟨N, hxE, hxE.1, by linarith⟩
  have hvol_E : volume E ≤ ENNReal.ofReal (2 / φ r₀) := by
    rw [← hE_union]
    exact le_of_tendsto (tendsto_measure_iUnion_atTop fun i j hij x hx ↦ ⟨hx.1, hx.2.1, hx.2.2.trans
      (by gcongr)⟩) (Filter.Eventually.of_forall hfin_bound)
  refine ⟨E, hE_meas, hvol_E, hvol_E.trans_lt ENNReal.ofReal_lt_top, fun r hr hnE ↦ ?_⟩
  by_contra hlt
  exact hnE ⟨hr, lt_of_not_ge hlt⟩

/-- Nevanlinna's lemma on the logarithmic derivative for arbitrary meromorphic functions on `ℂ`. -/
theorem exists_measurableSet_volume_lt_top_proximity_iteratedDeriv_div_le {f : ℂ → ℂ} (hf :
    Meromorphic f) (k : ℕ) : ∃ E : Set ℝ, MeasurableSet E ∧ volume E ≤ 2 ∧ volume E < ⊤ ∧ ∃ C : ℝ, 1
    ≤ C ∧ ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E → proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r ≤ C * (log⁺
    (characteristic f ⊤ r) + Real.log r + 1) ∧ characteristic (iteratedDeriv k f) ⊤ r ≤ 2 ^ (k + 1)
    * characteristic f ⊤ r + C * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by
  let φ : ℝ → ℝ := fun r ↦ max 1 (characteristic f ⊤ r)
  have hφ_mono : MonotoneOn φ (Ici 1) := fun x hx y hy hxy ↦ max_le_max_left 1
    (characteristic_monotoneOn hf (zero_lt_one.trans_le hx) (zero_lt_one.trans_le hy) hxy)
  obtain ⟨E, hE_meas, hE_le, hE_lt, hE_growth⟩ := exists_measurableSet_volume_lt_top_of_monotoneOn
    hφ_mono (zero_lt_one.trans_le (le_max_left 1 _))
  have hvol_le2 : volume E ≤ 2 := hE_le.trans ((ENNReal.ofReal_le_ofReal (div_le_self zero_le_two
    (le_max_left 1 _))).trans_eq (by norm_num))
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_proximity_iteratedDeriv_div_and_characteristic_le hf k
  let C : ℝ := 2 * A + (2 : ℝ) ^ (k + 1) + B + 1
  have hC_ge1 : 1 ≤ C := by
    dsimp only [C]
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) by positivity]
  refine ⟨E, hE_meas, hvol_le2, hE_lt, C, hC_ge1, fun r hr1 hnE ↦ ?_⟩
  have hφr_ge1 : 1 ≤ φ r := le_max_left 1 _
  let R : ℝ := r + 1 / φ r
  have hrR : r < R := by dsimp only [R]; linarith [one_div_pos.mpr (zero_lt_one.trans_le hφr_ge1)]
  have hR_le_2r : R ≤ 2 * r := by
    dsimp only [R]
    linarith [one_div_le_one_div_of_le zero_lt_one hφr_ge1]
  have hTR_le : characteristic f ⊤ R ≤ 2 * φ r := (le_max_right 1 _).trans (hE_growth hr1 hnE)
  have hposLog_φ : log⁺ (φ r) = log⁺ (characteristic f ⊤ r) := by
    dsimp only [φ]
    rcases le_total 1 (characteristic f ⊤ r) with hge | hle
    · rw [max_eq_right hge]
    · rw [max_eq_left hle, (posLog_eq_zero_iff 1).mpr (by norm_num), eq_comm, posLog_eq_zero_iff,
        abs_of_nonneg (characteristic_nonneg hr1)]
      exact hle
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hposLog_TR : log⁺ (characteristic f ⊤ R) ≤ log⁺ (characteristic f ⊤ r) + 1 := by
    have hTR_nn := characteristic_nonneg (f := f) (a := ⊤) (hr1.trans hrR.le)
    linarith [posLog_le_posLog (by linarith) hTR_le, posLog_mul (x := 2) (y := φ r), posLog_eq_log
      (by norm_num : (1 : ℝ) ≤ |2|)]
  have hlog_R : Real.log R ≤ Real.log r + 1 := by
    have h1 := Real.log_le_log (zero_lt_one.trans_le (hr1.trans hrR.le)) hR_le_2r
    rw [Real.log_mul two_ne_zero (zero_lt_one.trans_le hr1).ne'] at h1
    linarith
  have hinv_Rr : log⁺ (1 / (R - r)) = log⁺ (characteristic f ⊤ r) := by
    rw [show 1 / (R - r) = φ r by dsimp only [R]; simp, hposLog_φ]
  obtain ⟨hp, hc⟩ := hAB hr1 hrR
  have hφ_le_T : φ r ≤ characteristic f ⊤ r + 1 := max_le
    (by { linarith [characteristic_nonneg (f := f) (a := ⊤) hr1] }) (by linarith)
  have h2k_TR : (2 : ℝ) ^ k * characteristic f ⊤ R ≤ (2 : ℝ) ^ (k + 1) * characteristic f ⊤ r + (2 :
    ℝ) ^ (k + 1) := (mul_le_mul_of_nonneg_left (hTR_le.trans
    (by linarith : 2 * φ r ≤ 2 * (characteristic f ⊤ r + 1))) (by positivity)).trans_eq
    (by { rw [pow_succ']; ring })
  dsimp only [C]
  refine ⟨?_, ?_⟩ <;> nlinarith [posLog_nonneg (x := characteristic f ⊤ r),
    Real.log_nonneg hr1, (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))]

/-- Special case `k = 1` of Nevanlinna's lemma on the logarithmic derivative. -/
theorem exists_measurableSet_volume_lt_top_proximity_logDeriv_le {f : ℂ → ℂ} (hf : Meromorphic f) :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E ≤ 2 ∧ volume E < ⊤ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ ⦃r : ℝ⦄, 1 ≤ r →
    r ∉ E → proximity (logDeriv f) ⊤ r ≤ C * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) ∧
    characteristic (deriv f) ⊤ r ≤ 2 * characteristic f ⊤ r + C * (log⁺ (characteristic f ⊤ r) +
    Real.log r + 1) := by
  obtain ⟨E, hEm, hE2, hEt, C, hC, hEC⟩ :=
    exists_measurableSet_volume_lt_top_proximity_iteratedDeriv_div_le hf 1
  refine ⟨E, hEm, hE2, hEt, C, hC, fun r hr1 hnE ↦ ?_⟩
  have hp : proximity (logDeriv f) ⊤ r ≤ C * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by
    have h1 := (hEC hr1 hnE).1
    rwa [show (fun z ↦ iteratedDeriv 1 f z / f z) = logDeriv f from funext fun z ↦ by rw
      [iteratedDeriv_one, logDeriv_apply]] at h1
  exact ⟨hp, (characteristic_deriv_top_le_add_proximity_logDeriv hf hr1).trans (by linarith)⟩

/-! ### Section 4: Concrete Exponential Sharpness Witnesses -/

/-- `logDeriv Complex.exp` is identically `1` on `ℂ`. -/
theorem logDeriv_cexp : logDeriv Complex.exp = fun _ : ℂ ↦ (1 : ℂ) := by
  ext z
  rw [logDeriv_apply, Complex.deriv_exp, div_self (Complex.exp_ne_zero z)]

/-- For `f = Complex.exp`, `proximity (logDeriv Complex.exp) ⊤ r = 0` for every `r : ℝ`. -/
theorem proximity_logDeriv_cexp_top (r : ℝ) : proximity (logDeriv Complex.exp) ⊤ r = 0 := by
  rw [logDeriv_cexp, proximity_const]
  simp

/-- For `g(z) = Complex.exp (z ^ 2)`, `logDeriv g z = 2 * z` for every `z : ℂ`. -/
theorem logDeriv_cexp_sq : logDeriv (fun z : ℂ ↦ Complex.exp (z ^ 2)) = fun z ↦ 2 * z := by
  ext z
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2)) (Complex.exp (z ^ 2) * (2 * z)) z := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp (z ^ 2)).comp z (hasDerivAt_pow 2 z)
  rw [logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- Sharpness witness for `O(log r)` in Nevanlinna's lemma: `g(z) = Complex.exp (z ^ 2)`. -/
theorem proximity_logDeriv_cexp_sq_top {r : ℝ} (hr : 1 / 2 ≤ r) : proximity (logDeriv (fun z : ℂ ↦
    Complex.exp (z ^ 2))) ⊤ r = Real.log (2 * r) := by
  have hr0 : 0 < r := by linarith
  rw [logDeriv_cexp_sq, proximity_top]
  have hsphere : EqOn (fun w : ℂ ↦ log⁺ ‖2 * w‖) (fun _ : ℂ ↦ Real.log (2 * r)) (sphere (0 : ℂ) |r|)
    := fun w hw ↦ by
    have hw_norm : ‖w‖ = r := by simpa [abs_of_pos hr0] using hw
    change log⁺ ‖2 * w‖ = Real.log (2 * r)
    rw [norm_mul, Complex.norm_ofNat, hw_norm]
    exact posLog_eq_log (by { rw [abs_of_nonneg (by positivity)]; linarith })
  rw [circleAverage_congr_sphere hsphere, circleAverage_const]

end ValueDistribution
