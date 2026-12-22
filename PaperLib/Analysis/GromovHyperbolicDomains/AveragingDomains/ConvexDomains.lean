module

public import PaperLib.Analysis.GromovHyperbolicDomains.AveragingDomains.Basic
public import Mathlib.Analysis.Convex.Basic

import PaperLib.Analysis.GromovHyperbolicDomains.AveragingDomains.Sufficiency
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Order.Interval.Finite

/-!
# Weighted $L^s(\mu)$-Averaging Domains: Convex Domains, Balls, and Planar Cusp Counterexample

This module proves that every bounded nonempty open proper convex domain in a finite-dimensional
real normed space is $L^s(\nu)$-averaging for all $1 \le s$ and all Muckenhoupt $A_r(\mu)$
weights ($1 < r$), specializes this to unweighted Haar measures and open balls, and provides a
sharp non-convex counterexample via the bounded open connected planar cubic cusp.

## Main declarations

- `Metric.le_boundaryDist_affineCombination_of_convex`: concavity of boundary distance on open
  convex domains.
- `MeasureTheory.isLsAveraging_withDensity_of_convex`, `MeasureTheory.isLsAveraging_of_convex`,
  `MeasureTheory.isLsAveraging_ball`, `MeasureTheory.isLsAveraging_unitBall`: convex-domain
  weighted and unweighted $L^s$-averaging theorems and open-ball specializations.
- `MeasureTheory.cubicCuspPlane`, `MeasureTheory.isOpen_cubicCuspPlane`,
  `MeasureTheory.isBounded_cubicCuspPlane`, `MeasureTheory.cubicCuspPlane_compl_nonempty`,
  `MeasureTheory.isConnected_cubicCuspPlane`, `MeasureTheory.not_isLsAveraging_cubicCuspPlane_two`:
  bounded open connected planar cubic cusp failing $L^2$-averaging.
-/

public section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal Pointwise

namespace Metric

section ConvexBoundaryDist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Concavity of boundary distance on convex open domains**: if $\Omega \subsetneq E$ is open
and convex, $x_0, z \in \Omega$, and $t \in [0, 1]$, then
$(1 - t)\,\delta_\Omega(x_0) + t\,\delta_\Omega(z) \le \delta_\Omega((1 - t) x_0 + t z)$. -/
theorem le_boundaryDist_affineCombination_of_convex {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) (hΩ_compl : Ωᶜ.Nonempty) {x₀ z : E} (hx₀ : x₀ ∈ Ω) (hz : z ∈ Ω)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * boundaryDist Ω x₀ + t * boundaryDist Ω z ≤
      boundaryDist Ω ((1 - t) • x₀ + t • z) := by
  have hδ₀ := boundaryDist_pos_of_isOpen hΩ_open hΩ_compl hx₀
  have hδz := boundaryDist_pos_of_isOpen hΩ_open hΩ_compl hz
  let R : ℝ := (1 - t) * boundaryDist Ω x₀ + t * boundaryDist Ω z
  have hR_pos : 0 < R := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa [R] using hδ₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hδ₀.le) (mul_pos ht_pos hδz)
  let p : E := (1 - t) • x₀ + t • z
  have hball_sub : ball p R ⊆ Ω := fun v hv ↦ by
    rw [mem_ball] at hv
    let u : E := R⁻¹ • (v - p)
    have hu_norm : ‖u‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_lt_iff₀ hR_pos]
      simpa only [mul_one, dist_eq_norm] using hv
    have ha : x₀ + boundaryDist Ω x₀ • u ∈ Ω := by
      by_contra hnot; have hle := boundaryDist_le_dist_of_notMem (x := x₀) hnot
      have hlt : dist x₀ (x₀ + boundaryDist Ω x₀ • u) < boundaryDist Ω x₀ := by
        simp only [dist_self_add_right, norm_smul, Real.norm_of_nonneg hδ₀.le]
        exact (mul_lt_iff_lt_one_right hδ₀).mpr hu_norm
      linarith
    have hb : z + boundaryDist Ω z • u ∈ Ω := by
      by_contra hnot; have hle := boundaryDist_le_dist_of_notMem (x := z) hnot
      have hlt : dist z (z + boundaryDist Ω z • u) < boundaryDist Ω z := by
        simp only [dist_self_add_right, norm_smul, Real.norm_of_nonneg hδz.le]
        exact (mul_lt_iff_lt_one_right hδz).mpr hu_norm
      linarith
    have hv_eq : (1 - t) • (x₀ + boundaryDist Ω x₀ • u) + t • (z + boundaryDist Ω z • u) = v := by
      calc (1 - t) • (x₀ + boundaryDist Ω x₀ • u) + t • (z + boundaryDist Ω z • u)
        _ = p + R • (R⁻¹ • (v - p)) := by simp only [p, R, u, smul_add, smul_smul]; module
        _ = v := by rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul, add_sub_cancel]
    exact hv_eq ▸ hΩ_conv ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [boundaryDist_def, le_infDist hΩ_compl]
  intro y hy; by_contra! hlt; exact hy (hball_sub (mem_ball_comm.mp hlt))

end ConvexBoundaryDist

end Metric

namespace MeasureTheory

section ConvexDomains

private lemma quasihyperbolicDist_le_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_compl : Ωᶜ.Nonempty) {x₀ z : E} (hx₀ : x₀ ∈ Ω) (hz : z ∈ Ω) {D : ℝ}
    (hD_pos : 0 < D) (hdist : dist z x₀ ≤ D) :
    quasihyperbolicDist Ω z x₀ ≤
      (2 * D / boundaryDist Ω x₀) *
        (1 + max 0 (Real.log (boundaryDist Ω x₀ / boundaryDist Ω z))) := by
  let r₀ := boundaryDist Ω x₀
  have hr₀ := boundaryDist_pos_of_isOpen hΩ_open hΩ_compl hx₀
  let δ := boundaryDist Ω z
  have hδ := boundaryDist_pos_of_isOpen hΩ_open hΩ_compl hz
  let γ : ℝ → E := fun t ↦ (1 - t) • x₀ + t • z
  have hγ_pc1 : TauCeti.IsPiecewiseC1On γ 0 1 := TauCeti.IsPiecewiseC1On.of_contDiffOn
    (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).contDiffOn
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦
    hΩ_conv hx₀ hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hderiv : ∀ t : ℝ, deriv γ t = z - x₀ := fun t ↦ by
    have hd := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x₀).add
      ((hasDerivAt_id t).smul_const z)
    change HasDerivAt γ ((0 - 1) • x₀ + 1 • z) t at hd
    rw [hd.deriv]; module
  have hint_f := (intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On hΩ_open hΩ_compl
    hγ_pc1 (uIcc_of_le (zero_le_one' ℝ) ▸ hγ_mem)).1
  rw [quasihyperbolicDist_comm]
  refine (quasihyperbolicDist_le_quasihyperbolicLength (by simp [γ]) (by simp [γ])
    hγ_pc1 hγ_mem).trans ?_
  rw [quasihyperbolicLength_def, TauCeti.densityLength_def, uIcc_of_le (zero_le_one' ℝ),
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rcases le_or_gt (r₀ / 2) δ with hδ_ge | hδ_lt
  · have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, quasihyperbolicDensity Ω (γ t) * ‖deriv γ t‖ ≤ 2 * D / r₀ :=
      fun t ht ↦ by
        have ht_cc := Ioc_subset_Icc_self ht
        have hlb : r₀ / 2 ≤ boundaryDist Ω (γ t) :=
          (by nlinarith [ht_cc.1, ht_cc.2] : r₀ / 2 ≤ (1 - t) * r₀ + t * δ).trans
            (Metric.le_boundaryDist_affineCombination_of_convex hΩ_open hΩ_conv hΩ_compl hx₀ hz
              ht_cc)
        rw [quasihyperbolicDensity_def, hderiv t, ← dist_eq_norm]
        exact (mul_le_mul (inv_anti₀ (half_pos hr₀) hlb) hdist dist_nonneg (by positivity)).trans_eq
          (by ring)
    refine (setIntegral_mono_on hint_f (integrableOn_const (hs := by simp))
      measurableSet_Ioc hpt).trans ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]
    exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (le_max_left _ _)) (by positivity))
  · have hr₀δ : 0 < r₀ - δ := by linarith
    let g : ℝ → ℝ := fun t ↦ D / ((1 - t) * r₀ + t * δ)
    have hpos_t : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (1 - t) * r₀ + t * δ := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa using hr₀
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hr₀.le) (mul_pos ht_pos hδ)
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      continuousOn_const.div (by fun_prop) fun t ht ↦ (hpos_t t ht).ne'
    let F : ℝ → ℝ := fun t ↦ -(D / (r₀ - δ)) * Real.log ((1 - t) * r₀ + t * δ)
    have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (g t) t := fun t ht ↦ by
      have hlin : (fun u : ℝ ↦ (1 - u) * r₀ + u * δ) = fun u ↦ r₀ - (r₀ - δ) * u := by
        ext u; ring
      have hld := (hasDerivAt_const t r₀).sub ((hasDerivAt_id t).const_mul (r₀ - δ))
      change HasDerivAt (fun u : ℝ ↦ r₀ - (r₀ - δ) * u) (0 - (r₀ - δ) * 1) t at hld
      have hld' : HasDerivAt (fun u : ℝ ↦ (1 - u) * r₀ + u * δ) (-(r₀ - δ)) t := by
        rw [hlin]; simpa using hld
      refine ((hld'.log (hpos_t t ht).ne').const_mul (-(D / (r₀ - δ)))).congr_deriv ?_
      dsimp [g]; field_simp [hr₀δ.ne', (hpos_t t ht).ne']
    have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, quasihyperbolicDensity Ω (γ t) * ‖deriv γ t‖ ≤ g t :=
      fun t ht ↦ by
        have ht_cc := Ioc_subset_Icc_self ht
        have hconc := Metric.le_boundaryDist_affineCombination_of_convex hΩ_open hΩ_conv hΩ_compl
          hx₀ hz ht_cc
        rw [quasihyperbolicDensity_def, hderiv t, ← dist_eq_norm]
        exact (mul_le_mul (inv_anti₀ (hpos_t t ht_cc) hconc) hdist dist_nonneg
          (inv_nonneg.mpr (hpos_t t ht_cc).le)).trans_eq (by dsimp [g]; ring)
    have hIoc_le : ∫ t in Ioc (0 : ℝ) 1, quasihyperbolicDensity Ω (γ t) * ‖deriv γ t‖ ≤ F 1 - F 0 :=
      (setIntegral_mono_on hint_f (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc hpt).trans_eq <| by
        rw [← intervalIntegral.integral_of_le zero_le_one]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hF_deriv t (uIcc_of_le (zero_le_one' ℝ) ▸ ht))
          (uIcc_of_le (zero_le_one' ℝ) ▸ hg_cont).intervalIntegrable
    have hF_eval : F 1 - F 0 = (D / (r₀ - δ)) * Real.log (r₀ / δ) := by
      dsimp [F]; simp only [sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero]
      rw [Real.log_div hr₀.ne' hδ.ne']; ring
    have hcoef : D / (r₀ - δ) ≤ 2 * D / r₀ :=
      (div_le_div_of_nonneg_left hD_pos.le (half_pos hr₀) (by linarith)).trans_eq (by ring)
    calc ∫ t in Ioc (0 : ℝ) 1, quasihyperbolicDensity Ω (γ t) * ‖deriv γ t‖
      _ ≤ (D / (r₀ - δ)) * Real.log (r₀ / δ) := hIoc_le.trans_eq hF_eval
      _ ≤ (2 * D / r₀) * Real.log (r₀ / δ) :=
          mul_le_mul_of_nonneg_right hcoef (Real.log_nonneg ((one_le_div hδ).mpr (by linarith)))
      _ ≤ (2 * D / r₀) * (1 + max 0 (Real.log (r₀ / δ))) :=
          mul_le_mul_of_nonneg_left (by linarith [le_max_right (0 : ℝ) (Real.log (r₀ / δ))])
            (by positivity)

/-- **Weighted $L^s(\nu)$-averaging property for convex domains**: every bounded nonempty open
proper convex domain $\Omega \subsetneq E$ is $L^s(\mu.withDensity\,w)$-averaging for all
$1 \le s$ and all $w \in A_r(\mu)$ ($1 < r$). -/
theorem isLsAveraging_withDensity_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Set E} {s r : ℝ} {w : E → ℝ≥0∞} (hs : 1 ≤ s)
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_compl : Ωᶜ.Nonempty) (hΩ_conv : Convex ℝ Ω) (hr : 1 < r)
    (hw : IsMuckenhouptWeight μ r w) :
    IsLsAveraging (μ.withDensity w) Ω s := by
  have : Nontrivial E := nontrivial_of_nonempty_of_compl_nonempty hΩ_ne hΩ_compl
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  have hΩ_conn : IsConnected Ω := (hΩ_conv.isPathConnected ⟨x₀, hx₀⟩).isConnected
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  let ν := μ.withDensity w
  obtain ⟨R, hR, hΩ_ball⟩ := hΩ_bdd.subset_ball_lt 0 x₀
  have hdist : ∀ z ∈ Ω, dist z x₀ ≤ R := fun z hz ↦ (mem_ball.mp (hΩ_ball hz)).le
  let r₀ := boundaryDist Ω x₀
  have hr₀ := boundaryDist_pos_of_isOpen hΩ_open hΩ_compl hx₀
  obtain ⟨C_cf, δ_cf, _, hδ_cf, hcf⟩ := hw.isMuckenhouptInfty hr |>.exists_subset_bound
  let q : ℝ := (2 : ℝ)⁻¹ ^ δ_cf
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ_cf
  let S : ℕ → Set E := fun k ↦ Ω \ ((fun y : E ↦ x₀ + (1 - (2 : ℝ)⁻¹ ^ k) • (y - x₀)) '' Ω)
  have hS_meas : ∀ k ≥ 1, MeasurableSet (S k) := fun k hk ↦ by
    let c : ℝ := 1 - (2 : ℝ)⁻¹ ^ k
    have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ 2⁻¹ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk |>.trans_eq (pow_one _)
    have hc_pos : 0 < c := by dsimp [c]; linarith
    let e : E ≃ₜ E := (Homeomorph.smul (Units.mk0 c hc_pos.ne')).trans (Homeomorph.addLeft x₀)
    have himg : (fun y : E ↦ x₀ + c • (y - x₀)) '' Ω =
        (fun y : E ↦ x₀ + c • y) '' ((fun y : E ↦ y - x₀) '' Ω) := by ext z; simp [image_image]
    have hopen : IsOpen ((fun y : E ↦ x₀ + c • (y - x₀)) '' Ω) := by
      rw [himg]; exact e.isOpenMap _ ((Homeomorph.subRight x₀).isOpenMap _ hΩ_open)
    exact hΩ_open.measurableSet.diff hopen.measurableSet
  have hμS_le : ∀ k ≥ 1,
      μ (S k) ≤ ENNReal.ofReal ((finrank ℝ E : ℝ) * (2 : ℝ)⁻¹ ^ k) * μ Ω := fun k hk ↦ by
    let c : ℝ := 1 - (2 : ℝ)⁻¹ ^ k
    have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ 2⁻¹ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk |>.trans_eq (pow_one _)
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have hc_le1 : c ≤ 1 := by dsimp [c]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k]
    let T_img := (fun y : E ↦ x₀ + c • (y - x₀)) '' Ω
    have hT_sub : T_img ⊆ Ω := by
      rintro z ⟨y, hy, rfl⟩
      dsimp only
      rw [show x₀ + c • (y - x₀) = (1 - c) • x₀ + c • y by module]
      exact hΩ_conv hx₀ hy (sub_nonneg.mpr hc_le1) hc_pos.le (by ring)
    have hT_meas : μ T_img = ENNReal.ofReal (c ^ finrank ℝ E) * μ Ω := by
      have himg_eq : T_img = (fun y : E ↦ x₀ + y) '' (c • ((fun y : E ↦ -x₀ + y) '' Ω)) := by
        ext z
        simp only [T_img, mem_image]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨c • (-x₀ + y), Set.smul_mem_smul_set ⟨y, hy, rfl⟩, by
            simp only [show -x₀ + y = y - x₀ by abel]⟩
        · rintro ⟨w, ⟨u, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
          exact ⟨y, hy, by simp only [show y - x₀ = -x₀ + y by abel]⟩
      rw [himg_eq, image_add_left, measure_preimage_add, Measure.addHaar_smul μ c,
        abs_of_pos (pow_pos hc_pos _), image_add_left, measure_preimage_add]
    have hT_ms : MeasurableSet T_img := (hΩ_open.measurableSet.inter (hS_meas k hk).compl).congr
      (by ext z; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, T_img, not_and, not_not, S]
          exact ⟨fun ⟨_, h⟩ ↦ h ‹_›, fun h ↦ ⟨hT_sub h, fun _ ↦ h⟩⟩)
    have hΩ_top : μ Ω ≠ ∞ := hΩ_bdd.measure_lt_top.ne
    have hT_top : μ T_img ≠ ∞ := ((measure_mono hT_sub).trans_lt hΩ_bdd.measure_lt_top).ne
    rw [measure_sdiff hT_sub hT_ms.nullMeasurableSet hT_top, hT_meas]
    conv_lhs => arg 1; rw [← one_mul (μ Ω), ← ENNReal.ofReal_one]
    rw [← ENNReal.sub_mul (fun _ _ ↦ hΩ_top), ← ENNReal.ofReal_sub _ (pow_nonneg hc_pos.le _)]
    have hpow := pow_sub_pow_le_mul_sub_of_le_one hc_pos.le hc_le1 le_rfl (finrank ℝ E)
    simp only [one_pow, c, sub_sub_cancel] at hpow
    gcongr
  let C_pre : ℝ≥0∞ := (C_cf : ℝ≥0∞) * ν (ball x₀ R) * (μ Ω / μ (ball x₀ R)) ^ δ_cf *
    ENNReal.ofReal (finrank ℝ E : ℝ) ^ δ_cf
  have hC_pre_top : C_pre < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (hw.withDensity_ball_lt_top hr hR measure_ball_lt_top))
      (ENNReal.rpow_lt_top_of_nonneg hδ_cf.le
        (ENNReal.div_lt_top hΩ_bdd.measure_lt_top.ne (measure_ball_pos μ x₀ hR).ne').ne))
    (ENNReal.rpow_lt_top_of_nonneg hδ_cf.le ENNReal.ofReal_ne_top)
  have hνS_le : ∀ k ≥ 1, ν (S k) ≤ C_pre * ENNReal.ofReal (q ^ k) := fun k hk ↦ by
    have hνB_top := (hw.withDensity_ball_lt_top (x := x₀) hr hR measure_ball_lt_top).ne
    have hνS_bd := (ENNReal.div_le_iff_le_mul (.inl (hw.withDensity_ball_pos
      (measure_ball_pos μ x₀ hR)).ne') (.inl hνB_top)).mp
      (hcf x₀ hR (hS_meas k hk) (sdiff_subset.trans hΩ_ball))
    have hratio : μ (S k) / μ (ball x₀ R) ≤
        ENNReal.ofReal ((finrank ℝ E : ℝ) * (2 : ℝ)⁻¹ ^ k) * (μ Ω / μ (ball x₀ R)) := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm]
      gcongr; exact hμS_le k hk
    have hpow : (μ (S k) / μ (ball x₀ R)) ^ δ_cf ≤
        ENNReal.ofReal (finrank ℝ E : ℝ) ^ δ_cf * ENNReal.ofReal (q ^ k) *
          (μ Ω / μ (ball x₀ R)) ^ δ_cf := by
      calc (μ (S k) / μ (ball x₀ R)) ^ δ_cf
        _ ≤ (ENNReal.ofReal ((finrank ℝ E : ℝ) * (2 : ℝ)⁻¹ ^ k) *
              (μ Ω / μ (ball x₀ R))) ^ δ_cf := ENNReal.rpow_le_rpow hratio hδ_cf.le
        _ = ENNReal.ofReal ((finrank ℝ E : ℝ) * (2 : ℝ)⁻¹ ^ k) ^ δ_cf *
              (μ Ω / μ (ball x₀ R)) ^ δ_cf := ENNReal.mul_rpow_of_nonneg _ _ hδ_cf.le
        _ = _ := by
            dsimp [q]
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ hδ_cf.le,
              ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (by norm_num) k) hδ_cf.le,
              ← Real.rpow_natCast (2 : ℝ)⁻¹, ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ),
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
    calc ν (S k)
      _ ≤ (C_cf : ℝ≥0∞) * (μ (S k) / μ (ball x₀ R)) ^ δ_cf * ν (ball x₀ R) := hνS_bd
      _ ≤ (C_cf : ℝ≥0∞) * (ENNReal.ofReal (finrank ℝ E : ℝ) ^ δ_cf * ENNReal.ofReal (q ^ k) *
            (μ Ω / μ (ball x₀ R)) ^ δ_cf) * ν (ball x₀ R) := by gcongr
      _ = C_pre * ENNReal.ofReal (q ^ k) := by dsimp [C_pre]; ring
  let A : ℕ → Set E := fun k ↦
    if k = 0 then {z ∈ Ω | (2 : ℝ)⁻¹ * r₀ ≤ boundaryDist Ω z}
    else {z ∈ Ω | (2 : ℝ)⁻¹ ^ (k + 1) * r₀ ≤ boundaryDist Ω z ∧
      boundaryDist Ω z < (2 : ℝ)⁻¹ ^ k * r₀}
  have hA0_eq : A 0 = {z ∈ Ω | (2 : ℝ)⁻¹ * r₀ ≤ boundaryDist Ω z} := rfl
  have hA_eq : ∀ k : ℕ, 1 ≤ k → A k = {z ∈ Ω | (2 : ℝ)⁻¹ ^ (k + 1) * r₀ ≤ boundaryDist Ω z ∧
      boundaryDist Ω z < (2 : ℝ)⁻¹ ^ k * r₀} := fun k hk ↦ by
    dsimp [A]; split_ifs with h <;> [exact absurd h (by omega); rfl]
  have hcov_A : Ω ⊆ ⋃ k : ℕ, A k := fun z hz ↦ by
    by_cases h0 : (2 : ℝ)⁻¹ * r₀ ≤ boundaryDist Ω z
    · exact mem_iUnion.mpr ⟨0, by rw [hA0_eq]; exact ⟨hz, h0⟩⟩
    · push Not at h0
      have hδz := boundaryDist_pos_of_isOpen hΩ_open hΩ_compl hz
      have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * r₀) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_const r₀
      have hex : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ k * r₀ ≤ boundaryDist Ω z :=
        ((htend.eventually (gt_mem_nhds hδz)).mono fun _ h ↦ h.le).exists
      classical
      set m := Nat.find hex
      have hm_gt1 : 1 ≤ m - 1 := by
        by_contra hlt
        have hm_spec : (2 : ℝ)⁻¹ ^ m * r₀ ≤ boundaryDist Ω z := Nat.find_spec hex
        have : m = 0 ∨ m = 1 := by omega
        rcases this with hm0 | hm1
        · rw [hm0, pow_zero, one_mul] at hm_spec; linarith
        · rw [hm1, pow_one] at hm_spec; linarith
      refine mem_iUnion.mpr ⟨m - 1, ?_⟩
      rw [hA_eq (m - 1) hm_gt1]
      exact ⟨hz, by rw [Nat.sub_add_cancel (by omega)]; exact Nat.find_spec hex,
        not_le.mp (Nat.find_min hex (Nat.sub_lt (by omega) Nat.one_pos))⟩
  have hA_sub_S : ∀ k ≥ 1, A k ⊆ S k := fun k hk z hz ↦ by
    rw [hA_eq k hk] at hz
    refine ⟨hz.1, fun ⟨y, hy, hyeq⟩ ↦ ?_⟩
    have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    have hconc := Metric.le_boundaryDist_affineCombination_of_convex hΩ_open hΩ_conv hΩ_compl hx₀ hy
      (t := 1 - (2 : ℝ)⁻¹ ^ k) ⟨by linarith, by linarith⟩
    change x₀ + (1 - (2 : ℝ)⁻¹ ^ k) • (y - x₀) = z at hyeq
    rw [show (1 - (1 - (2 : ℝ)⁻¹ ^ k)) • x₀ + (1 - (2 : ℝ)⁻¹ ^ k) • y =
      x₀ + (1 - (2 : ℝ)⁻¹ ^ k) • (y - x₀) by module, hyeq] at hconc
    linarith [hz.2.2, mul_nonneg (sub_nonneg.mpr hpow_le) (boundaryDist_nonneg Ω y)]
  let M_const : ℝ := 2 * R / r₀
  have hM_nn : 0 ≤ M_const := by positivity
  have hterm_0 : ∫⁻ z in A 0, ENNReal.ofReal (quasihyperbolicDist Ω z x₀) ^ s ∂ν ≤
      ENNReal.ofReal (M_const * (1 + Real.log 2)) ^ s * ν Ω := by
    have hνA0 : ν (A 0) ≤ ν Ω := measure_mono fun z hz ↦ by rw [hA0_eq] at hz; exact hz.1
    refine (setLIntegral_mono measurable_const fun z hz ↦ ?_).trans (by
      rw [setLIntegral_const]; gcongr)
    rw [hA0_eq] at hz
    have hk := quasihyperbolicDist_le_of_convex hΩ_open hΩ_conv hΩ_compl hx₀ hz.1 hR (hdist z hz.1)
    have hδz := boundaryDist_pos_of_isOpen hΩ_open hΩ_compl hz.1
    have hlog := Real.log_le_log (div_pos hr₀ hδz)
      ((div_le_iff₀ hδz).mpr (by have h2 := hz.2; dsimp [r₀] at h2; linarith :
        r₀ ≤ 2 * boundaryDist Ω z))
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hk.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (max_le (Real.log_nonneg one_le_two) hlog) 1) hM_nn))) hs0.le
  have hterm_k : ∀ k : ℕ, 1 ≤ k →
      ∫⁻ z in A k, ENNReal.ofReal (quasihyperbolicDist Ω z x₀) ^ s ∂ν ≤
        C_pre * ENNReal.ofReal ((M_const * (1 + (k + 1 : ℝ) * Real.log 2)) ^ s * q ^ k) :=
    fun k hk ↦ by
      have hpt : ∀ z ∈ A k, ENNReal.ofReal (quasihyperbolicDist Ω z x₀) ^ s ≤
          ENNReal.ofReal ((M_const * (1 + (k + 1 : ℝ) * Real.log 2)) ^ s) := fun z hz ↦ by
        rw [hA_eq k hk] at hz
        have hk_cvx := quasihyperbolicDist_le_of_convex hΩ_open hΩ_conv hΩ_compl hx₀ hz.1 hR
          (hdist z hz.1)
        have hδz := boundaryDist_pos_of_isOpen hΩ_open hΩ_compl hz.1
        have hratio_le : r₀ / boundaryDist Ω z ≤ 2 ^ (k + 1) := by
          rw [div_le_iff₀ hδz]
          calc r₀ = (2 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ ^ (k + 1) * r₀) := by
                rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
            _ ≤ (2 : ℝ) ^ (k + 1) * boundaryDist Ω z :=
                mul_le_mul_of_nonneg_left hz.2.1 (by positivity)
        have hlog : Real.log (r₀ / boundaryDist Ω z) ≤ (k + 1 : ℝ) * Real.log 2 := by
          refine (Real.log_le_log (div_pos hr₀ hδz) hratio_le).trans_eq ?_
          rw [Real.log_pow]; push_cast; rfl
        rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM_nn
          (add_nonneg zero_le_one (mul_nonneg (by positivity) (Real.log_nonneg one_le_two))))
          hs0.le]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hk_cvx.trans
          (mul_le_mul_of_nonneg_left (add_le_add_right
            (max_le (mul_nonneg (by positivity) (Real.log_nonneg one_le_two)) hlog) 1)
            hM_nn))) hs0.le
      calc ∫⁻ z in A k, ENNReal.ofReal (quasihyperbolicDist Ω z x₀) ^ s ∂ν
        _ ≤ ENNReal.ofReal ((M_const * (1 + (k + 1 : ℝ) * Real.log 2)) ^ s) * ν (A k) :=
            (setLIntegral_mono measurable_const hpt).trans_eq (setLIntegral_const _ _)
        _ ≤ ENNReal.ofReal ((M_const * (1 + (k + 1 : ℝ) * Real.log 2)) ^ s) *
              (C_pre * ENNReal.ofReal (q ^ k)) := by
            gcongr; exact (measure_mono (hA_sub_S k hk)).trans (hνS_le k hk)
        _ = C_pre * ENNReal.ofReal ((M_const * (1 + (k + 1 : ℝ) * Real.log 2)) ^ s * q ^ k) := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hM_nn
              (add_nonneg zero_le_one (mul_nonneg (by positivity) (Real.log_nonneg one_le_two))))
              _), mul_left_comm]
  have hsum_real : Summable (fun k : ℕ ↦
      (M_const * (1 + (k + 1 : ℝ) * Real.log 2)) ^ s * q ^ k) := by
    let B : ℝ := M_const * (1 + Real.log 2)
    refine ((summable_nat_add_one_rpow_mul_pow (α := s) (q := q) hq0.le hq1).mul_left
      (B ^ s)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hbase : M_const * (1 + (k + 1 : ℝ) * Real.log 2) ≤ B * (k + 1 : ℝ) := by
      dsimp [B]; nlinarith [Real.log_nonneg one_le_two]
    have hpow := (Real.mul_rpow (mul_nonneg hM_nn (add_nonneg zero_le_one
      (Real.log_nonneg one_le_two))) (by positivity : (0 : ℝ) ≤ k + 1)).symm ▸
      Real.rpow_le_rpow (mul_nonneg hM_nn (by positivity)) hbase hs0.le
    calc (M_const * (1 + (k + 1 : ℝ) * Real.log 2)) ^ s * q ^ k
      _ ≤ (B ^ s * (k + 1 : ℝ) ^ s) * q ^ k := mul_le_mul_of_nonneg_right hpow (pow_nonneg hq0.le _)
      _ = B ^ s * ((k + 1 : ℝ) ^ s * q ^ k) := by ring
  have hsum_tail : (∑' k : ℕ, ∫⁻ z in A (k + 1), ENNReal.ofReal (quasihyperbolicDist Ω z x₀) ^ s
      ∂ν) < ⊤ := by
    have hle_sum : (∑' k : ℕ, ∫⁻ z in A (k + 1),
        ENNReal.ofReal (quasihyperbolicDist Ω z x₀) ^ s ∂ν) ≤
        C_pre * ∑' k : ℕ, ENNReal.ofReal ((M_const * (1 + ((k + 1 : ℕ) + 1 : ℝ) * Real.log 2)) ^ s *
          q ^ (k + 1)) := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun k ↦ by
        simpa only [Nat.cast_add, Nat.cast_one] using hterm_k (k + 1) (Nat.le_add_left 1 k)
    have htsum_lt : (∑' k : ℕ, ENNReal.ofReal
        ((M_const * (1 + ((k + 1 : ℕ) + 1 : ℝ) * Real.log 2)) ^ s * q ^ (k + 1))) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((summable_nat_add_iff 1).mpr hsum_real)]
      exact ENNReal.ofReal_lt_top
    exact hle_sum.trans_lt (ENNReal.mul_lt_top hC_pre_top htsum_lt)
  have hνΩ_top := (set_ball_subset_of_isOpen_isBounded hΩ_open hΩ_bdd hΩ_compl hr hw hx₀).2
  have hk_int : ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z x₀) ^ s ∂ν < ⊤ := by
    calc ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z x₀) ^ s ∂ν
      _ ≤ ∑' k : ℕ, ∫⁻ z in A k, ENNReal.ofReal (quasihyperbolicDist Ω z x₀) ^ s ∂ν :=
          (lintegral_mono_set hcov_A).trans (lintegral_iUnion_le _ _)
      _ = (∫⁻ z in A 0, ENNReal.ofReal (quasihyperbolicDist Ω z x₀) ^ s ∂ν) +
            ∑' k : ℕ, ∫⁻ z in A (k + 1), ENNReal.ofReal (quasihyperbolicDist Ω z x₀) ^ s ∂ν :=
          tsum_eq_zero_add' CompleteLattice.summable
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hterm_0.trans_lt (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg hs0.le ENNReal.ofReal_ne_top) hνΩ_top), hsum_tail⟩
  exact isLsAveraging_of_lintegral_quasihyperbolicDist_rpow_lt_top hs hΩ_open hΩ_conn hΩ_bdd
    hΩ_compl hr hw hx₀ hk_int

/-- **Unweighted $L^s(\mu)$-averaging property for convex domains**: every bounded nonempty open
proper convex domain $\Omega \subsetneq E$ is $L^s(\mu)$-averaging for all $1 \le s$. -/
theorem isLsAveraging_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {Ω : Set E} {s : ℝ} (hs : 1 ≤ s) (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_compl : Ωᶜ.Nonempty)
    (hΩ_conv : Convex ℝ Ω) :
    IsLsAveraging μ Ω s := by
  have hw := isMuckenhouptWeight_const μ one_lt_two one_pos ENNReal.one_lt_top
  have h1 : (fun _ : E ↦ (1 : ℝ≥0∞)) = 1 := rfl
  simpa only [h1, withDensity_one] using isLsAveraging_withDensity_of_convex hs hΩ_open hΩ_ne
    hΩ_bdd hΩ_compl hΩ_conv one_lt_two hw

/-- Every open ball $B(c, R)$ ($R > 0$) is $L^s(\mu)$-averaging for all $1 \le s$ in any
finite-dimensional real normed space equipped with an additive Haar measure. -/
theorem isLsAveraging_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (c : E) {R s : ℝ} (hR : 0 < R) (hs : 1 ≤ s) :
    IsLsAveraging μ (ball c R) s := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact isLsAveraging_of_subsingleton μ (ball c R) hs isBounded_ball.measure_lt_top.ne
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hcompl : (ball c R)ᶜ.Nonempty := ⟨c + (R / ‖v‖) • v, by
      rw [mem_compl_iff, mem_ball, not_lt, dist_self_add_left, norm_smul,
        Real.norm_of_nonneg (div_pos hR (norm_pos_iff.mpr hv)).le,
        div_mul_cancel₀ _ (norm_pos_iff.mpr hv).ne']⟩
    exact isLsAveraging_of_convex μ hs isOpen_ball ⟨c, mem_ball_self hR⟩ isBounded_ball hcompl
      (convex_ball c R)

/-- The unit open ball $B(0, 1)$ is $L^s(\mu)$-averaging for all $1 \le s$. -/
theorem isLsAveraging_unitBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {s : ℝ} (hs : 1 ≤ s) :
    IsLsAveraging μ (ball (0 : E) 1) s :=
  isLsAveraging_ball μ 0 one_pos hs

end ConvexDomains

section PlanarCuspCounterexample

/-- The bounded open connected planar cubic cusp
$\{(x, y) \in \mathbb{R}^2 : 0 < x < 1,\; |y| < x^3\}$ modeled in `Fin 2 → ℝ`. -/
@[expose]
def cubicCuspPlane : Set (Fin 2 → ℝ) :=
  {p | p 0 ∈ Ioo (0 : ℝ) 1 ∧ |p 1| < p 0 ^ (3 : ℕ)}

/-- `MeasureTheory.cubicCuspPlane` is open in `Fin 2 → ℝ`. -/
theorem isOpen_cubicCuspPlane : IsOpen cubicCuspPlane :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter
    (isOpen_lt (continuous_abs.comp (continuous_apply 1)) ((continuous_apply 0).pow 3))

/-- `MeasureTheory.cubicCuspPlane` is bounded in `Fin 2 → ℝ`. -/
theorem isBounded_cubicCuspPlane : Bornology.IsBounded cubicCuspPlane := by
  refine (isBounded_iff_subset_ball (0 : Fin 2 → ℝ)).mpr ⟨2, fun p hp ↦ ?_⟩
  rw [mem_ball_zero_iff, pi_norm_lt_iff two_pos, Fin.forall_fin_two]
  have hp1 : |p 0| < 2 := by rw [abs_of_pos hp.1.1]; linarith [hp.1.2]
  have hp3 : p 0 ^ (3 : ℕ) < 1 := pow_lt_one₀ hp.1.1.le hp.1.2 (by norm_num)
  exact ⟨hp1, hp.2.trans (by linarith)⟩

/-- `MeasureTheory.cubicCuspPlane` has nonempty complement. -/
theorem cubicCuspPlane_compl_nonempty : cubicCuspPlaneᶜ.Nonempty :=
  ⟨0, fun h ↦ absurd h.1.1 (lt_irrefl 0)⟩

/-- `MeasureTheory.cubicCuspPlane` is connected (path-connected through $(0, 1) \times \{0\}$). -/
theorem isConnected_cubicCuspPlane : IsConnected cubicCuspPlane := by
  let z₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
  have hz₀ : z₀ ∈ cubicCuspPlane := by simp [cubicCuspPlane, z₀]; norm_num
  refine IsPathConnected.isConnected ⟨z₀, hz₀, fun p hp ↦ ?_⟩
  let q₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then p 0 else 0
  have h1 : JoinedIn cubicCuspPlane z₀ q₀ := by
    refine ⟨⟨⟨fun t : unitInterval ↦ fun i : Fin 2 ↦
      if i = 0 then (1 - (t : ℝ)) * (1 / 2 : ℝ) + (t : ℝ) * p 0 else 0,
      continuous_pi fun i ↦ by split_ifs <;> fun_prop⟩,
      by ext i; fin_cases i <;> simp [z₀],
      by ext i; fin_cases i <;> simp [q₀]⟩, fun t ↦ ?_⟩
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    have hx : 0 < (1 - (t : ℝ)) * (1 / 2 : ℝ) + (t : ℝ) * p 0 := by
      rcases eq_or_lt_of_le ht0 with h | h
      · rw [← h]; norm_num
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) (by norm_num))
          (mul_pos h hp.1.1)
    have hx1 : (1 - (t : ℝ)) * (1 / 2 : ℝ) + (t : ℝ) * p 0 < 1 := by
      rcases eq_or_lt_of_le ht0 with h | h
      · rw [← h]; norm_num
      · exact sub_pos.mp (by
          have : 1 - ((1 - (t : ℝ)) * (1 / 2 : ℝ) + (t : ℝ) * p 0) =
              (1 - (t : ℝ)) * (1 / 2 : ℝ) + (t : ℝ) * (1 - p 0) := by ring
          rw [this]
          exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) (by norm_num))
            (mul_pos h (sub_pos.mpr hp.1.2)))
    exact ⟨⟨hx, hx1⟩, by simpa using pow_pos hx 3⟩
  have h2 : JoinedIn cubicCuspPlane q₀ p := by
    refine ⟨⟨⟨fun t : unitInterval ↦ fun i : Fin 2 ↦ if i = 0 then p 0 else (t : ℝ) * p 1,
      continuous_pi fun i ↦ by split_ifs <;> fun_prop⟩,
      by ext i; fin_cases i <;> simp [q₀],
      by ext i; fin_cases i <;> simp⟩, fun t ↦ ?_⟩
    dsimp only [cubicCuspPlane, mem_ofPred_eq, ContinuousMap.coe_mk]
    refine ⟨by simpa using hp.1, ?_⟩
    change |if (1 : Fin 2) = 0 then p 0 else (t : ℝ) * p 1| <
      (if (0 : Fin 2) = 0 then p 0 else (t : ℝ) * p 1) ^ (3 : ℕ)
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    rw [abs_mul, abs_of_nonneg t.property.1]
    exact (mul_le_mul_of_nonneg_right t.property.2 (abs_nonneg _)).trans_lt (by simpa using hp.2)
  exact h1.trans h2

/-- The bounded open connected planar cubic cusp
$\{(x, y) \in \mathbb{R}^2 : 0 < x < 1,\; |y| < x^3\}$ fails `IsLsAveraging volume _ 2`. -/
theorem not_isLsAveraging_cubicCuspPlane_two :
    ¬ IsLsAveraging (volume : Measure (Fin 2 → ℝ)) cubicCuspPlane 2 := by
  intro havg
  let z₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
  have hz₀ : z₀ ∈ cubicCuspPlane := by simp [cubicCuspPlane, z₀]; norm_num
  have hw := isMuckenhouptWeight_const (volume : Measure (Fin 2 → ℝ)) one_lt_two one_pos
    ENNReal.one_lt_top
  have h1 : (fun _ : Fin 2 → ℝ ↦ (1 : ℝ≥0∞)) = 1 := rfl
  have hlt := lintegral_quasihyperbolicDist_rpow_lt_top_of_isLsAveraging (μ := volume)
    (w := fun _ ↦ 1) (s := 2) (r := 2) (by norm_num) isOpen_cubicCuspPlane
    isConnected_cubicCuspPlane isBounded_cubicCuspPlane cubicCuspPlane_compl_nonempty one_lt_two
    hw hz₀ (by simpa only [h1, withDensity_one] using havg)
  rw [h1, withDensity_one] at hlt
  have hbd_le : ∀ p ∈ cubicCuspPlane, boundaryDist cubicCuspPlane p ≤ 2 * p 0 ^ (3 : ℕ) := by
    intro p hp
    let b : Fin 2 → ℝ := fun i ↦ if i = 0 then p 0 else p 0 ^ (3 : ℕ)
    have hnot : b ∉ cubicCuspPlane := fun h ↦ by
      have h3 := h.2
      simp only [b, Fin.isValue, one_ne_zero, ↓reduceIte] at h3
      rw [abs_of_pos (pow_pos hp.1.1 3)] at h3
      exact lt_irrefl _ h3
    refine (boundaryDist_le_dist_of_notMem hnot).trans ?_
    have hp3 : 0 < p 0 ^ (3 : ℕ) := pow_pos hp.1.1 3
    rw [dist_pi_le_iff (by positivity), Fin.forall_fin_two]
    simp only [b, Real.dist_eq, Fin.isValue, ↓reduceIte, one_ne_zero, sub_self, abs_zero]
    exact ⟨by positivity, by
      rw [abs_le]; constructor <;> linarith [(abs_lt.mp hp.2).1, (abs_lt.mp hp.2).2]⟩
  have hk_lb : ∀ z ∈ cubicCuspPlane, (z 0) ^ (-2 : ℝ) / 4 - 1 ≤
      quasihyperbolicDist cubicCuspPlane z₀ z := by
    intro z hz_mem
    have hk_all : ∀ (γ : ℝ → Fin 2 → ℝ), γ 0 = z₀ → γ 1 = z →
        TauCeti.IsPiecewiseC1On γ 0 1 → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cubicCuspPlane) →
        (z 0) ^ (-2 : ℝ) / 4 - 1 ≤ quasihyperbolicLength cubicCuspPlane γ 0 1 := by
      intro γ hγ0 hγ1 hγ_pc1 hγ_mem
      let f : ℝ → ℝ := fun t ↦ ((γ t 0) ^ (2 : ℕ))⁻¹ / 2
      have hsub_uIcc : uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := uIcc_of_le zero_le_one
      have hint_γ := intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On
        isOpen_cubicCuspPlane cubicCuspPlane_compl_nonempty hγ_pc1 (hsub_uIcc ▸ hγ_mem)
      obtain ⟨p_bk, _, hC1⟩ := hγ_pc1.exists_breakpoints
      have hind : f 1 - f 0 ≤ 2 * quasihyperbolicLength cubicCuspPlane γ 0 1 := by
        refine TauCeti.Icc_induction_of_disjoint_Ioo (p := p_bk)
          (Q := fun c d ↦ f d - f c ≤ 2 * quasihyperbolicLength cubicCuspPlane γ c d)
          (fun c d hcd hsub hdisj ↦ ?_) (fun c m d hcm hmd hsub h₁ h₂ ↦ ?_) zero_le_one Subset.rfl
        · rcases hcd.eq_or_lt with rfl | hlt
          · simp
          have hsubu : Icc c d ⊆ uIcc 0 1 := hsub_uIcc ▸ hsub
          have hc1 := hC1 c d hsubu hdisj
          have hdcont := hc1.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
          let f' : ℝ → ℝ := fun t ↦ -((γ t 0) ^ (3 : ℕ))⁻¹ * (derivWithin γ (Icc c d) t) 0
          have hf_cont : ContinuousOn f (Icc c d) := by
            have hg := (continuous_apply 0).continuousOn.comp hc1.continuousOn (mapsTo_univ _ _)
            exact ((hg.pow 2).inv₀ fun t ht ↦
              pow_ne_zero 2 (hγ_mem t (hsub ht)).1.1.ne').div_const 2
          have hf'_cont : ContinuousOn f' (Icc c d) := by
            have hg := (continuous_apply 0).continuousOn.comp hc1.continuousOn (mapsTo_univ _ _)
            have h1 := ((hg.pow 3).inv₀ fun t ht ↦
              pow_ne_zero 3 (hγ_mem t (hsub ht)).1.1.ne').neg
            exact h1.mul ((continuous_apply 0).continuousOn.comp hdcont (mapsTo_univ _ _))
          have hf_deriv : ∀ t ∈ Ioo c d, HasDerivAt f (f' t) t := fun t ht ↦ by
            have hnhds : Icc c d ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
            have hγt := ((hc1.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt
            have h1t := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
              0).hasFDerivAt.comp_hasDerivAt t hγt
            have hx_pos := (hγ_mem t (hsub (Ioo_subset_Icc_self ht))).1.1
            have hpow := ((h1t.pow 2).inv (pow_ne_zero 2 hx_pos.ne')).div_const 2
            refine hpow.congr_deriv ?_
            dsimp [f']; rw [derivWithin_of_mem_nhds hnhds]
            field_simp [hx_pos.ne']
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hf_cont hf_deriv
            (hf'_cont.intervalIntegrable_of_Icc hlt.le)
          have hpt : ∀ t ∈ Ioo c d,
              f' t ≤ 2 * (quasihyperbolicDensity cubicCuspPlane (γ t) * ‖deriv γ t‖) :=
            fun t ht ↦ by
              have hnhds : Icc c d ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
              have hmem := hγ_mem t (hsub (Ioo_subset_Icc_self ht))
              have hδ := boundaryDist_pos_of_isOpen isOpen_cubicCuspPlane
                cubicCuspPlane_compl_nonempty hmem
              have hbd := hbd_le (γ t) hmem
              have hinv : ((γ t 0) ^ (3 : ℕ))⁻¹ ≤ 2 * (boundaryDist cubicCuspPlane (γ t))⁻¹ := by
                rw [← inv_inv (2 : ℝ), ← mul_inv]; exact inv_anti₀ (by positivity) (by linarith)
              have hnorm1 : |(deriv γ t) 0| ≤ ‖deriv γ t‖ := norm_le_pi_norm (deriv γ t) 0
              have hf'_le : f' t ≤ |f' t| := le_abs_self _
              refine hf'_le.trans ?_
              dsimp [f']
              rw [derivWithin_of_mem_nhds hnhds, abs_mul, abs_neg,
                abs_of_pos (inv_pos.mpr (pow_pos hmem.1.1 3)), quasihyperbolicDensity_def]
              calc ((γ t 0) ^ (3 : ℕ))⁻¹ * |(deriv γ t) 0|
                _ ≤ (2 * (boundaryDist cubicCuspPlane (γ t))⁻¹) * ‖deriv γ t‖ :=
                    mul_le_mul hinv hnorm1 (abs_nonneg _) (by positivity)
                _ = _ := by ring
          have hint_sub : IntervalIntegrable
              (fun t ↦ 2 * (quasihyperbolicDensity cubicCuspPlane (γ t) * ‖deriv γ t‖))
              volume c d :=
            ((hint_γ.mono_set (uIcc_of_le hlt.le ▸ hsubu)).const_mul 2)
          have hint_le : ∫ t in c..d, f' t ≤
              ∫ t in c..d, 2 * (quasihyperbolicDensity cubicCuspPlane (γ t) * ‖deriv γ t‖) := by
            rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
              ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
            exact setIntegral_mono_on
              ((hf'_cont.intervalIntegrable_of_Icc hlt.le).1.mono_set Ioo_subset_Ioc_self)
              (hint_sub.1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo hpt
          rw [← hftc]; refine hint_le.trans_eq ?_
          rw [intervalIntegral.integral_const_mul, quasihyperbolicLength_def,
            TauCeti.densityLength_def, intervalIntegral.integral_of_le hlt.le, uIcc_of_le hlt.le,
            ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        · have hadd := quasihyperbolicLength_add (mem_uIcc_of_le hcm hmd)
            (hint_γ.mono_set (uIcc_of_le (hcm.trans hmd) ▸ hsub_uIcc ▸ hsub))
          linarith
      have hf10 : (f 1 - f 0) / 2 = (z 0) ^ (-2 : ℝ) / 4 - 1 := by
        have hz01 : z₀ 0 = 1 / 2 := rfl
        dsimp [f]; rw [hγ0, hγ1, hz01, ← Real.rpow_natCast, Real.rpow_neg hz_mem.1.1.le]
        norm_num; ring
      linarith
    have hfin : quasihyperbolicEDist cubicCuspPlane z₀ z ≠ ⊤ :=
      (quasihyperbolicEDist_lt_top isOpen_cubicCuspPlane isConnected_cubicCuspPlane
        cubicCuspPlane_compl_nonempty hz₀ hz_mem).ne
    rw [quasihyperbolicDist_def, ← ENNReal.ofReal_le_iff_le_toReal hfin, quasihyperbolicEDist_def]
    refine le_iInf fun γ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ le_iInf fun hγ ↦ le_iInf fun hm ↦ ?_
    exact ENNReal.ofReal_le_ofReal (hk_all γ h0 h1 hγ hm)
  let a : ℕ → Fin 2 → ℝ := fun n i ↦
    if i = 0 then (2 : ℝ) ^ (-(n + 3 : ℤ)) else -((2 : ℝ) ^ (-(3 * (n + 3) : ℤ)))
  let b : ℕ → Fin 2 → ℝ := fun n i ↦
    if i = 0 then (2 : ℝ) ^ (-(n + 2 : ℤ)) else (2 : ℝ) ^ (-(3 * (n + 3) : ℤ))
  let R : ℕ → Set (Fin 2 → ℝ) := fun n ↦ Set.univ.pi fun i ↦ Ioo (a n i) (b n i)
  have hR_sub : ∀ n : ℕ, R n ⊆ cubicCuspPlane := fun n p hp ↦ by
    have hp0 := hp 0 (mem_univ 0)
    have hp1 := hp 1 (mem_univ 1)
    dsimp [a, b] at hp0 hp1
    have hpow_hi : (2 : ℝ) ^ (-(n + 2 : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ one_le_two (by omega)
    have hp0_pos : 0 < p 0 := lt_trans (by positivity) hp0.1
    refine ⟨⟨hp0_pos, hp0.2.trans_le hpow_hi⟩, ?_⟩
    have habs : |p 1| < (2 : ℝ) ^ (-(3 * (n + 3) : ℤ)) := abs_lt.mpr hp1
    have hpow3 : (2 : ℝ) ^ (-(3 * (n + 3) : ℤ)) = ((2 : ℝ) ^ (-(n + 3 : ℤ))) ^ (3 : ℕ) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
    exact habs.trans (hpow3 ▸ pow_lt_pow_left₀ hp0.1 (by positivity) (by norm_num))
  have hR_disj : Pairwise fun m n ↦ Disjoint (R m) (R n) := fun m n hmn ↦ by
    wlog hlt : m < n generalizing m n
    · exact (this n m hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    refine Set.disjoint_left.mpr fun p hpm hpn ↦ ?_
    have h1 := (hpn 0 (mem_univ 0)).2
    have h2 := (hpm 0 (mem_univ 0)).1
    dsimp [a, b] at h1 h2
    have hle : (2 : ℝ) ^ (-(n + 2 : ℤ)) ≤ (2 : ℝ) ^ (-(m + 3 : ℤ)) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    linarith
  have hR_meas : ∀ n : ℕ, MeasurableSet (R n) := fun _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hR_vol : ∀ n : ℕ,
      (volume : Measure (Fin 2 → ℝ)) (R n) = ENNReal.ofReal ((2 : ℝ) ^ (-(4 * (n + 2 : ℤ) + 3))) :=
    fun n ↦ by
      rw [show R n = Set.univ.pi (fun i ↦ Ioo (a n i) (b n i)) from rfl,
        Real.volume_pi_Ioo, Fin.prod_univ_two,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr (by
          dsimp [a, b]; exact zpow_le_zpow_right₀ one_le_two (by omega)))]
      congr 1
      dsimp [a, b]
      have hsub : (2 : ℝ) ^ (-(n + 2 : ℤ)) - (2 : ℝ) ^ (-(n + 3 : ℤ)) =
          (2 : ℝ) ^ (-(n + 3 : ℤ)) := by
        rw [show -(n + 2 : ℤ) = -(n + 3 : ℤ) + 1 by omega, zpow_add₀ two_ne_zero, zpow_one]
        ring
      have hlen : (2 : ℝ) ^ (-(3 * (n + 3) : ℤ)) - -((2 : ℝ) ^ (-(3 * (n + 3) : ℤ))) =
          2 * (2 : ℝ) ^ (-(3 * (n + 3) : ℤ)) := by ring
      have hexp1 : (-(n + 3 : ℤ)) + (-(3 * (n + 3) : ℤ) + 1) = -(4 * (n + 2 : ℤ) + 3) := by omega
      rw [hsub, hlen, mul_comm 2 ((2 : ℝ) ^ _), ← mul_assoc, mul_assoc ((2 : ℝ) ^ _),
        ← zpow_add_one₀ two_ne_zero, ← zpow_add₀ two_ne_zero, hexp1]
  have hR_int : ∀ n : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (-9 : ℤ)) ≤
        ∫⁻ z in R n, ENNReal.ofReal (quasihyperbolicDist cubicCuspPlane z z₀) ^ (2 : ℝ) ∂volume :=
    fun n ↦ by
      have hpt : ∀ z ∈ R n,
          ENNReal.ofReal ((2 : ℝ) ^ (4 * (n + 2 : ℤ) - 6)) ≤
            ENNReal.ofReal (quasihyperbolicDist cubicCuspPlane z z₀) ^ (2 : ℝ) := fun z hz ↦ by
        have hz_mem := hR_sub n hz
        have hlb := hk_lb z hz_mem
        rw [quasihyperbolicDist_comm] at hlb
        have hx_pos : 0 < z 0 := hz_mem.1.1
        have hx_lt : z 0 < (2 : ℝ) ^ (-(n + 2 : ℤ)) := by
          have := (hz 0 (mem_univ 0)).2; simpa [b] using this
        have hx_inv : (2 : ℝ) ^ (2 * (n + 2 : ℤ)) ≤ z 0 ^ (-2 : ℝ) := by
          have h1 : z 0 ^ (2 : ℕ) ≤ ((2 : ℝ) ^ (-(n + 2 : ℤ))) ^ (2 : ℕ) :=
            pow_le_pow_left₀ hx_pos.le hx_lt.le 2
          have h2 : ((2 : ℝ) ^ (-(n + 2 : ℤ))) ^ (2 : ℕ) = (2 : ℝ) ^ (-(2 * (n + 2 : ℤ))) := by
            rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
          rw [h2] at h1
          have h3 : ((2 : ℝ) ^ (-(2 * (n + 2 : ℤ))))⁻¹ ≤ (z 0 ^ (2 : ℕ))⁻¹ :=
            inv_anti₀ (pow_pos hx_pos 2) h1
          rw [← zpow_neg, neg_neg, ← Real.rpow_natCast, ← Real.rpow_neg hx_pos.le] at h3
          simpa using h3
        have hge4 : (2 : ℝ) ^ (2 * (n + 2 : ℤ) - 2) ≥ 4 := by
          have : (2 : ℤ) ≤ 2 * (n + 2 : ℤ) - 2 := by omega
          exact (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ)) ▸ zpow_le_zpow_right₀ one_le_two this
        have hsub_ge : (2 : ℝ) ^ (2 * (n + 2 : ℤ) - 3) ≤ z 0 ^ (-2 : ℝ) / 4 - 1 := by
          have hdiv : (2 : ℝ) ^ (2 * (n + 2 : ℤ) - 2) ≤ z 0 ^ (-2 : ℝ) / 4 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, le_div_iff₀ (by positivity),
              ← zpow_add₀ two_ne_zero]
            simpa [show (2 * (n + 2 : ℤ) - 2) + 2 = 2 * (n + 2 : ℤ) by omega] using hx_inv
          have hhalf : (2 : ℝ) ^ (2 * (n + 2 : ℤ) - 2) = 2 * (2 : ℝ) ^ (2 * (n + 2 : ℤ) - 3) := by
            rw [show 2 * (n + 2 : ℤ) - 2 = 1 + (2 * (n + 2 : ℤ) - 3) by omega,
              zpow_add₀ two_ne_zero, zpow_one]
          linarith
        have hsq : (2 : ℝ) ^ (4 * (n + 2 : ℤ) - 6) ≤
            quasihyperbolicDist cubicCuspPlane z z₀ ^ (2 : ℕ) := by
          have h1 := pow_le_pow_left₀ (by positivity) (hsub_ge.trans hlb) 2
          have h2 : ((2 : ℝ) ^ (2 * (n + 2 : ℤ) - 3)) ^ (2 : ℕ) =
              (2 : ℝ) ^ (4 * (n + 2 : ℤ) - 6) := by
            rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
          rwa [h2] at h1
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (quasihyperbolicDist_nonneg _ _ _)]
        exact ENNReal.ofReal_le_ofReal hsq
      have hm1 : ENNReal.ofReal ((2 : ℝ) ^ (4 * (n + 2 : ℤ) - 6)) *
          (volume : Measure (Fin 2 → ℝ)) (R n) ≤
          ∫⁻ z in R n,
            ENNReal.ofReal (quasihyperbolicDist cubicCuspPlane z z₀) ^ (2 : ℝ) ∂volume := by
        rw [← setLIntegral_const (R n)]
        exact setLIntegral_mono_ae' (hR_meas n) (.of_forall hpt)
      refine le_trans ?_ hm1
      have hexp2 : (4 * (n + 2 : ℤ) - 6) + -(4 * (n + 2 : ℤ) + 3) = -9 := by omega
      rw [hR_vol n, ← ENNReal.ofReal_mul (by positivity), ← zpow_add₀ two_ne_zero, hexp2]
  have hsum_top : (⊤ : ℝ≥0∞) ≤
      ∫⁻ z in cubicCuspPlane,
        ENNReal.ofReal (quasihyperbolicDist cubicCuspPlane z z₀) ^ (2 : ℝ) ∂volume := by
    calc (⊤ : ℝ≥0∞)
      _ = ∑' _ : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-9 : ℤ)) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne').symm
      _ ≤ ∑' n : ℕ, ∫⁻ z in R n,
            ENNReal.ofReal (quasihyperbolicDist cubicCuspPlane z z₀) ^ (2 : ℝ) ∂volume :=
          tsum_le_tsum hR_int
      _ = ∫⁻ z in ⋃ n : ℕ, R n,
            ENNReal.ofReal (quasihyperbolicDist cubicCuspPlane z z₀) ^ (2 : ℝ) ∂volume :=
          (lintegral_iUnion hR_meas hR_disj _).symm
      _ ≤ ∫⁻ z in cubicCuspPlane,
            ENNReal.ofReal (quasihyperbolicDist cubicCuspPlane z z₀) ^ (2 : ℝ) ∂volume :=
          lintegral_mono_set (iUnion_subset hR_sub)
  exact hlt.ne (top_unique hsum_top)

end PlanarCuspCounterexample

end MeasureTheory
