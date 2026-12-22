module

public import PaperLib.Probability.JumpDirichletHeatKernel.StableKilledKernel
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Canonical Isotropic Stable Exit Process

This module completes the analytic and probabilistic construction of the canonical isotropic
$\alpha$-stable (and Brownian, $\alpha = 2$) exit process: joint continuity and joint
measurability of `ProbabilityTheory.stableKilledKernel`, symmetry via dyadic discrete-skeleton
approximation, exhaustion and dyadic skeleton survival convergence, and the complete realization
theorem `ProbabilityTheory.isIsotropicStableExitProcess_canonical`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Function

namespace ProbabilityTheory

@[expose] public section

section ExitProcessHelpers

private lemma le_of_doubleIntegral_le_of_continuousOn {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {x₀ y₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ U)
    (hf : ContinuousOn (Function.uncurry f) (U ×ˢ U))
    (hg : ContinuousOn (Function.uncurry g) (U ×ˢ U))
    (hint : ∀ r > 0, Metric.closedBall x₀ r ⊆ U → Metric.closedBall y₀ r ⊆ U →
      (∫ x in Metric.ball x₀ r, ∫ y in Metric.ball y₀ r, f x y) ≤
        ∫ x in Metric.ball x₀ r, ∫ y in Metric.ball y₀ r, g x y) :
    f x₀ y₀ ≤ g x₀ y₀ := by
  by_contra hlt
  rw [not_le] at hlt
  set ε : ℝ := (f x₀ y₀ - g x₀ y₀) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hfg : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f p.1 p.2 - g p.1 p.2) (x₀, y₀) :=
    (hf.continuousAt ((hU.prod hU).mem_nhds ⟨hx₀, hy₀⟩)).sub
      (hg.continuousAt ((hU.prod hU).mem_nhds ⟨hx₀, hy₀⟩))
  have hev := hfg.tendsto.eventually (Ioi_mem_nhds (by dsimp [ε]; linarith : ε < f x₀ y₀ - g x₀ y₀))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := hev
  obtain ⟨rx, hrx, hrx_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨ry, hry, hry_sub⟩ := Metric.isOpen_iff.mp hU y₀ hy₀
  set r : ℝ := min r₁ (min rx ry) / 2
  have hr : 0 < r := half_pos (lt_min hr₁ (lt_min hrx hry))
  have hcbx : Metric.closedBall x₀ r ⊆ U :=
    (Metric.closedBall_subset_ball (by
      dsimp [r]; linarith [min_le_right r₁ (min rx ry), min_le_left rx ry])).trans hrx_sub
  have hcby : Metric.closedBall y₀ r ⊆ U :=
    (Metric.closedBall_subset_ball (by
      dsimp [r]; linarith [min_le_right r₁ (min rx ry), min_le_right rx ry])).trans hry_sub
  let Bx := Metric.ball x₀ r
  let By := Metric.ball y₀ r
  have hcomp : IsCompact (Metric.closedBall x₀ r ×ˢ Metric.closedBall y₀ r) :=
    (isCompact_closedBall x₀ r).prod (isCompact_closedBall y₀ r)
  have hprod_sub : Metric.closedBall x₀ r ×ˢ Metric.closedBall y₀ r ⊆ U ×ˢ U :=
    Set.prod_mono hcbx hcby
  have hball_prod_sub : Bx ×ˢ By ⊆ Metric.closedBall x₀ r ×ˢ Metric.closedBall y₀ r :=
    Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  have hf_prod : Integrable (Function.uncurry f)
      ((volume.restrict Bx).prod (volume.restrict By)) := by
    have h1 : IntegrableOn (Function.uncurry f) (Bx ×ˢ By) (volume.prod volume) :=
      ((hf.mono hprod_sub).integrableOn_compact hcomp).mono_set hball_prod_sub
    rwa [IntegrableOn, ← Measure.prod_restrict] at h1
  have hg_prod : Integrable (Function.uncurry g)
      ((volume.restrict Bx).prod (volume.restrict By)) := by
    have h1 : IntegrableOn (Function.uncurry g) (Bx ×ˢ By) (volume.prod volume) :=
      ((hg.mono hprod_sub).integrableOn_compact hcomp).mono_set hball_prod_sub
    rwa [IntegrableOn, ← Measure.prod_restrict] at h1
  have hvx : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real Bx :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
  have hvy : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real By :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume y₀ hr).ne' measure_ball_lt_top.ne
  have hdiff : ∀ x ∈ Bx, ∀ y ∈ By, g x y + ε ≤ f x y := by
    intro x hx y hy
    have hdist : dist (x, y) (x₀, y₀) < r₁ := by
      rw [Prod.dist_eq]
      exact max_lt
        (lt_of_lt_of_le (Metric.mem_ball.mp hx)
          (by dsimp [r]; linarith [min_le_left r₁ (min rx ry)]))
        (lt_of_lt_of_le (Metric.mem_ball.mp hy)
          (by dsimp [r]; linarith [min_le_left r₁ (min rx ry)]))
    have := hr₁_sub hdist
    linarith
  have hge_y : ∀ x ∈ Bx, (∫ y in By, g x y) +
        ε * (volume : Measure (EuclideanSpace ℝ (Fin d))).real By ≤
      ∫ y in By, f x y := by
    intro x hx
    have hfx : IntegrableOn (f x) By volume := by
      have hc : ContinuousOn (f x) (Metric.closedBall y₀ r) :=
        (hf.mono hprod_sub).comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy ↦ ⟨Metric.ball_subset_closedBall hx, hy⟩)
      exact (hc.integrableOn_compact (isCompact_closedBall y₀ r)).mono_set
        Metric.ball_subset_closedBall
    have hgx : IntegrableOn (g x) By volume := by
      have hc : ContinuousOn (g x) (Metric.closedBall y₀ r) :=
        (hg.mono hprod_sub).comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy ↦ ⟨Metric.ball_subset_closedBall hx, hy⟩)
      exact (hc.integrableOn_compact (isCompact_closedBall y₀ r)).mono_set
        Metric.ball_subset_closedBall
    have hcy : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ ε) By volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    calc (∫ y in By, g x y) + ε * (volume : Measure (EuclideanSpace ℝ (Fin d))).real By
        = (∫ y in By, g x y) + ∫ _ in By, ε := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = ∫ y in By, (g x y + ε) := (integral_add hgx hcy).symm
      _ ≤ ∫ y in By, f x y :=
            setIntegral_mono_on (hgx.add hcy) hfx Metric.isOpen_ball.measurableSet (hdiff x hx)
  have hcx : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦
        ε * (volume : Measure (EuclideanSpace ℝ (Fin d))).real By) Bx volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hge : (∫ x in Bx, ∫ y in By, g x y) +
        (ε * (volume : Measure (EuclideanSpace ℝ (Fin d))).real By) *
          (volume : Measure (EuclideanSpace ℝ (Fin d))).real Bx ≤
      ∫ x in Bx, ∫ y in By, f x y := by
    calc (∫ x in Bx, ∫ y in By, g x y) +
          (ε * (volume : Measure (EuclideanSpace ℝ (Fin d))).real By) *
            (volume : Measure (EuclideanSpace ℝ (Fin d))).real Bx
        = (∫ x in Bx, ∫ y in By, g x y) +
            ∫ _ in Bx, (ε * (volume : Measure (EuclideanSpace ℝ (Fin d))).real By) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = ∫ x in Bx, ((∫ y in By, g x y) +
            ε * (volume : Measure (EuclideanSpace ℝ (Fin d))).real By) :=
          (integral_add hg_prod.integral_prod_left hcx).symm
      _ ≤ ∫ x in Bx, ∫ y in By, f x y :=
          setIntegral_mono_on (hg_prod.integral_prod_left.add hcx) hf_prod.integral_prod_left
            Metric.isOpen_ball.measurableSet hge_y
  have hle := hint r hr hcbx hcby
  have hpos : 0 < (ε * (volume : Measure (EuclideanSpace ℝ (Fin d))).real By) *
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real Bx := by positivity
  linarith

private lemma dyadicGrid_antitone {d : ℕ} {α t : ℝ}
    (U B : Set (EuclideanSpace ℝ (Fin d))) :
    Antitone (fun n : ℕ ↦ {ω : StablePathSpace d |
      (∀ k : Fin (2 ^ n - 1),
        stablePathEval d α (((k : ℝ) + 1) * (t / (2 : ℝ) ^ n)) ω ∈ U) ∧
      stablePathEval d α t ω ∈ B}) := by
  refine antitone_nat_of_succ_le fun n ω hω ↦ ⟨fun k ↦ ?_, hω.2⟩
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have hk_lt : k.val + 1 < 2 ^ n := by omega
  have hk'_lt : 2 * k.val + 1 < 2 ^ (n + 1) - 1 := by
    have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega
  have hmem := hω.1 ⟨2 * k.val + 1, hk'_lt⟩
  have htime : ((((2 * k.val + 1 : ℕ) : ℝ) + 1) * (t / (2 : ℝ) ^ (n + 1))) =
      ((k : ℝ) + 1) * (t / (2 : ℝ) ^ n) := by
    rw [pow_succ]; push_cast; field_simp; ring
  rwa [htime] at hmem

private lemma dyadicGrid_sandwich {d : ℕ} {α t : ℝ} (ht : 0 < t)
    {U V B : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V) (hUV : closure U ⊆ V)
    (hBV : B ⊆ V) (ω : StablePathSpace d) :
    (ENNReal.ofReal t < trueExitTime d α U ω ∧ stablePathEval d α t ω ∈ B →
      ∀ n : ℕ, (∀ k : Fin (2 ^ n - 1),
          stablePathEval d α (((k : ℝ) + 1) * (t / (2 : ℝ) ^ n)) ω ∈ U) ∧
        stablePathEval d α t ω ∈ B) ∧
    ((∀ n : ℕ, (∀ k : Fin (2 ^ n - 1),
          stablePathEval d α (((k : ℝ) + 1) * (t / (2 : ℝ) ^ n)) ω ∈ U) ∧
        stablePathEval d α t ω ∈ B) →
      ENNReal.ofReal t < trueExitTime d α V ω ∧ stablePathEval d α t ω ∈ B) := by
  constructor
  · rintro ⟨hgt, hB⟩ n
    refine ⟨fun k ↦ ?_, hB⟩
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have hk_lt : ((k : ℝ) + 1) < (2 : ℝ) ^ n := by
      have : k.val + 1 < 2 ^ n := by omega
      exact_mod_cast this
    have htime_lt : ((k : ℝ) + 1) * (t / (2 : ℝ) ^ n) < t := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    by_contra hnot
    have hle : trueExitTime d α U ω ≤ ENNReal.ofReal (((k : ℝ) + 1) * (t / (2 : ℝ) ^ n)) :=
      sInf_le ⟨_, by positivity, rfl, hnot⟩
    exact not_lt.mpr (le_trans hle (ENNReal.ofReal_le_ofReal htime_lt.le)) hgt
  · intro hall
    have hBt : stablePathEval d α t ω ∈ B := (hall 0).2
    refine ⟨?_, hBt⟩
    have hbefore : ∀ s : ℝ, 0 ≤ s → s < t → stablePathEval d α s ω ∈ V := by
      intro s hs hst
      apply hUV
      by_contra hnotCl
      have hrc := (continuousWithinAt_stablePathEval d α ω hs).tendsto
        (isClosed_closure.isOpen_compl.mem_nhds hnotCl)
      rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hrc
      obtain ⟨δ, hδ, hball⟩ := hrc
      have hlim : Tendsto (fun n : ℕ ↦ t * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := t)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds (lt_min hδ (sub_pos.mpr hst)))).exists
      have hstep_eq : t / (2 : ℝ) ^ n = t * (1 / 2 : ℝ) ^ n := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      set h : ℝ := t / (2 : ℝ) ^ n
      have hh_pos : 0 < h := by positivity
      have hh_lt_δ : h < δ := lt_of_lt_of_le (hstep_eq.symm ▸ hn) (min_le_left _ _)
      have hh_lt_rem : h < t - s := lt_of_lt_of_le (hstep_eq.symm ▸ hn) (min_le_right _ _)
      set k : ℕ := ⌊s / h⌋₊
      have hk_le : (k : ℝ) ≤ s / h := Nat.floor_le (div_nonneg hs hh_pos.le)
      have hk_gt : s / h < (k : ℝ) + 1 := Nat.lt_floor_add_one (s / h)
      have hkh_gt : s < ((k : ℝ) + 1) * h := by
        rwa [div_lt_iff₀ hh_pos] at hk_gt
      have hkh_le : ((k : ℝ) + 1) * h ≤ s + h := by
        have h1 : (k : ℝ) * h ≤ s := (le_div_iff₀ hh_pos).mp hk_le
        linarith
      have hk_lt_pow : k + 1 < 2 ^ n := by
        have hltR : ((k + 1 : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
          have h2 : ((k : ℝ) + 1) * h < (2 : ℝ) ^ n * h := by
            have hmul : (2 : ℝ) ^ n * h = t := by dsimp [h]; field_simp
            linarith
          have h3 : (k : ℝ) + 1 < (2 : ℝ) ^ n := lt_of_mul_lt_mul_right h2 hh_pos.le
          exact_mod_cast h3
        exact_mod_cast hltR
      have hk_fin : k < 2 ^ n - 1 := by omega
      have hmemU : stablePathEval d α (((k : ℝ) + 1) * h) ω ∈ U := (hall n).1 ⟨k, hk_fin⟩
      have hmemBall : ((k : ℝ) + 1) * h ∈ Metric.ball s δ ∩ Ici s := by
        refine ⟨?_, hkh_gt.le⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hkh_gt)]
        linarith
      exact hball hmemBall (subset_closure hmemU)
    have hrc_t := (continuousWithinAt_stablePathEval d α ω ht.le).tendsto (hV.mem_nhds (hBV hBt))
    rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hrc_t
    obtain ⟨δ, hδ, hball_t⟩ := hrc_t
    have hle_V : ENNReal.ofReal (t + δ) ≤ trueExitTime d α V ω := by
      rw [trueExitTime_def]
      refine le_sInf ?_
      rintro r ⟨s, hs, rfl, hnotV⟩
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra hlt_td
      rw [not_le] at hlt_td
      rcases lt_trichotomy s t with hst | rfl | hts
      · exact hnotV (hbefore s hs hst)
      · exact hnotV (hBV hBt)
      · have hs_mem : s ∈ Metric.ball t δ ∩ Ici t := by
          refine ⟨?_, hts.le⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
          linarith
        exact hnotV (hball_t hs_mem)
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hle_V


end ExitProcessHelpers

section JointContinuityAndMeasurability

/-- Joint continuity of $(t, x, y) \mapsto p_D(t, x, y)$ on $(0, \infty) \times D \times D$
via Chung–Zhao small-time semigroup approximation. -/
theorem continuousOn_stableKilledKernel {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      stableKilledKernel d α D q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ (D ×ˢ D)) := by
  intro ⟨t₀, x₀, y₀⟩ ⟨ht₀, hx₀, hy₀⟩
  change 0 < t₀ at ht₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro η hη
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp hD x₀ hx₀
  set r : ℝ := r₂ / 2
  have hr : 0 < r := half_pos hr₂
  have hball_x : ∀ x ∈ Metric.ball x₀ r, Metric.ball x r ⊆ D := by
    intro x hx z hz
    apply hr₂_sub
    rw [Metric.mem_ball] at hx hz ⊢
    calc dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle z x x₀
      _ < r + r := add_lt_add hz hx
      _ = r₂ := by dsimp [r]; ring
  let M : ℝ := isotropicStableKernel d α (t₀ / 4) 0 0
  have hM : 0 < M := isotropicStableKernel_pos hα0 hα2 (by linarith) 0 0
  obtain ⟨ε₁, hε₁, htail₁⟩ := exists_small_ball_exitTime_le (d := d) hα0 hα2 hr
    (by positivity : 0 < η / (3 * M))
  set ε : ℝ := min ε₁ (t₀ / 4)
  have hε : 0 < ε := lt_min hε₁ (by linarith)
  have hε_le₁ : ε ≤ ε₁ := min_le_left _ _
  have hε_le_t : ε ≤ t₀ / 4 := min_le_right _ _
  have htail : (stablePathMeasure d α 0).real
      {ω | stableExitTime d α (Metric.ball 0 r) ω ≤ ENNReal.ofReal ε} < η / (3 * M) :=
    lt_of_le_of_lt (measureReal_mono fun ω hω ↦ le_trans hω (ENNReal.ofReal_le_ofReal hε_le₁))
      htail₁
  let g : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    ∫ z in D, isotropicStableKernel d α ε q.2.1 z * stableKilledKernel d α D (q.1 - ε) z q.2.2
  have happrox : ∀ (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      t₀ / 2 < t → x ∈ Metric.ball x₀ r → y ∈ D →
      |stableKilledKernel d α D t x y - g (t, x, y)| < η / 3 := by
    intro t x y ht_half hx_ball hy
    have hrem : 0 < t - ε := by linarith
    have hrem_ge : t₀ / 4 ≤ t - ε := by linarith
    have hxD : x ∈ D := hball_x x hx_ball (Metric.mem_ball_self hr)
    have hM_bound : ∀ z, stableKilledKernel d α D (t - ε) z y ≤ M := fun z ↦
      (stableKilledKernel_le_ambient D (t - ε) z y).trans
        ((isotropicStableKernel_le_onDiag hα0 hα2 (t - ε) z y).trans
          (isotropicStableKernel_onDiag_antitone hα0 hα2 (by linarith) hrem_ge))
    have hck : stableKilledKernel d α D t x y =
        ∫ z in D, stableKilledKernel d α D ε x z * stableKilledKernel d α D (t - ε) z y := by
      simpa only [add_sub_cancel] using
        stableKilledKernel_chapman_kolmogorov hα0 hα2 hD hε hrem x y
    have hint1 : IntegrableOn (fun z ↦
        isotropicStableKernel d α ε x z * stableKilledKernel d α D (t - ε) z y) D volume := by
      refine ((integrable_isotropicStableKernel hα0 hα2 hε x).mul_const M).integrableOn.mono'
        (((measurable_isotropicStableKernel hα0 hα2).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
          (measurable_stableKilledKernel_left hα0 hα2 hD hrem y)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (isotropicStableKernel_nonneg α ε x z)
        (stableKilledKernel_nonneg hα0 hα2 D (t - ε) z y))]
      exact mul_le_mul_of_nonneg_left (hM_bound z) (isotropicStableKernel_nonneg α ε x z)
    have hint2 := integrableOn_stableKilledKernel_mul hα0 hα2 hD hε hrem x y
    have hdiff_nn : ∀ z, 0 ≤ (isotropicStableKernel d α ε x z - stableKilledKernel d α D ε x z) *
        stableKilledKernel d α D (t - ε) z y := fun z ↦
      mul_nonneg (sub_nonneg.mpr (stableKilledKernel_le_ambient D ε x z))
        (stableKilledKernel_nonneg hα0 hα2 D (t - ε) z y)
    have hdiff_eq : g (t, x, y) - stableKilledKernel d α D t x y =
        ∫ z in D, (isotropicStableKernel d α ε x z - stableKilledKernel d α D ε x z) *
          stableKilledKernel d α D (t - ε) z y := by
      dsimp only [g]
      rw [hck, ← integral_sub hint1 hint2]
      refine setIntegral_congr_fun hD.measurableSet fun z _ ↦ ?_
      ring
    have habs_eq : |stableKilledKernel d α D t x y - g (t, x, y)| =
        ∫ z in D, (isotropicStableKernel d α ε x z - stableKilledKernel d α D ε x z) *
          stableKilledKernel d α D (t - ε) z y := by
      rw [abs_sub_comm, hdiff_eq, abs_of_nonneg (integral_nonneg hdiff_nn)]
    have hdiff_int : IntegrableOn (fun z ↦
        isotropicStableKernel d α ε x z - stableKilledKernel d α D ε x z) D volume :=
      (integrable_isotropicStableKernel hα0 hα2 hε x).integrableOn.sub
        (integrableOn_stableKilledKernel hα0 hα2 hD hε x)
    have hsurv_eq : (∫ z in D, stableKilledKernel d α D ε x z) =
        1 - (stablePathMeasure d α x).real {ω | stableExitTime d α D ω ≤ ENNReal.ofReal ε} := by
      rw [← stablePathMeasure_killed_transition_law hα0 hα2 hε hD hD.measurableSet Subset.rfl x]
      have hae : {ω | ENNReal.ofReal ε < stableExitTime d α D ω ∧
            stablePathEval d α ε ω ∈ D} =ᵐ[stablePathMeasure d α x]
          {ω | stableExitTime d α D ω ≤ ENNReal.ofReal ε}ᶜ := by
        filter_upwards [stableExitTime_ae_eq_trueExitTime hα0 hα2 hD x] with ω hω
        change (ENNReal.ofReal ε < stableExitTime d α D ω ∧ stablePathEval d α ε ω ∈ D) ↔
          ¬ stableExitTime d α D ω ≤ ENNReal.ofReal ε
        rw [not_le]
        refine ⟨And.left, fun hgt ↦ ⟨hgt, ?_⟩⟩
        by_contra hnot
        have hle : trueExitTime d α D ω ≤ ENNReal.ofReal ε := sInf_le ⟨ε, hε.le, rfl, hnot⟩
        rw [← hω] at hle
        exact not_lt.mpr hle hgt
      rw [measureReal_congr hae,
        probReal_compl_eq_one_sub (measurableSet_le (measurable_stableExitTime d α D)
          measurable_const)]
    have htail_x := stablePathMeasure_exitTime_le_of_ball_subset (d := d) (r := r) (ε := ε)
      hα0 hα2 hD (hball_x x hx_ball)
    calc |stableKilledKernel d α D t x y - g (t, x, y)|
        = ∫ z in D, (isotropicStableKernel d α ε x z - stableKilledKernel d α D ε x z) *
            stableKilledKernel d α D (t - ε) z y := habs_eq
      _ ≤ ∫ z in D, (isotropicStableKernel d α ε x z - stableKilledKernel d α D ε x z) * M := by
          refine setIntegral_mono_on (hint1.sub hint2 |> fun h ↦ h.congr (ae_of_all _ fun z ↦ by
              dsimp only [Pi.sub_apply]; ring))
            (hdiff_int.mul_const M) hD.measurableSet fun z _ ↦
            mul_le_mul_of_nonneg_left (hM_bound z)
              (sub_nonneg.mpr (stableKilledKernel_le_ambient D ε x z))
      _ = (∫ z in D, (isotropicStableKernel d α ε x z - stableKilledKernel d α D ε x z)) * M :=
          integral_mul_const _ _
      _ = ((∫ z in D, isotropicStableKernel d α ε x z) -
            ∫ z in D, stableKilledKernel d α D ε x z) * M := by
          rw [integral_sub (integrable_isotropicStableKernel hα0 hα2 hε x).integrableOn
            (integrableOn_stableKilledKernel hα0 hα2 hD hε x)]
      _ ≤ (1 - ∫ z in D, stableKilledKernel d α D ε x z) * M :=
          mul_le_mul_of_nonneg_right
            (sub_le_sub_right (setIntegral_isotropicStableKernel_le_one hα0 hα2 hε D x) _) hM.le
      _ = (stablePathMeasure d α x).real
            {ω | stableExitTime d α D ω ≤ ENNReal.ofReal ε} * M := by rw [hsurv_eq, sub_sub_cancel]
      _ ≤ (stablePathMeasure d α 0).real
            {ω | stableExitTime d α (Metric.ball 0 r) ω ≤ ENNReal.ofReal ε} * M :=
          mul_le_mul_of_nonneg_right htail_x hM.le
      _ < (η / (3 * M)) * M := mul_lt_mul_of_pos_right htail hM
      _ = η / 3 := by field_simp
  have hL1 : ∀ᶠ x in 𝓝 x₀,
      (∫ z, |isotropicStableKernel d α ε x z - isotropicStableKernel d α ε x₀ z|) <
        η / (6 * M) := by
    have h1 := (tendsto_integral_abs_sub_isotropicStableKernel (d := d) hα0 hα2 hε x₀).comp
      ((tendsto_const_nhds (x := ε)).prodMk_nhds tendsto_id)
    exact h1.eventually (Iio_mem_nhds (by positivity : 0 < η / (6 * M)))
  have hContTY : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g (p.1, x₀, p.2))
      (t₀, y₀) := by
    refine continuousAt_of_dominated
      (bound := fun z ↦ isotropicStableKernel d α ε x₀ z * M) ?_ ?_
      ((integrable_isotropicStableKernel hα0 hα2 hε x₀).mul_const M).integrableOn ?_
    · filter_upwards [(isOpen_Ioi.prod hD).mem_nhds
        ⟨half_lt_self ht₀, hy₀⟩] with ⟨t, y⟩ ⟨ht_half, _⟩
      change t₀ / 2 < t at ht_half
      have hrem : 0 < t - ε := by linarith
      exact (((measurable_isotropicStableKernel hα0 hα2).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
        (measurable_stableKilledKernel_left hα0 hα2 hD hrem y)).aestronglyMeasurable
    · filter_upwards [(isOpen_Ioi.prod hD).mem_nhds
        ⟨half_lt_self ht₀, hy₀⟩] with ⟨t, y⟩ ⟨ht_half, _⟩
      change t₀ / 2 < t at ht_half
      refine ae_of_all _ fun z ↦ ?_
      have hrem_ge : t₀ / 4 ≤ t - ε := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg (isotropicStableKernel_nonneg α ε x₀ z)
        (stableKilledKernel_nonneg hα0 hα2 D (t - ε) z y))]
      exact mul_le_mul_of_nonneg_left
        ((stableKilledKernel_le_ambient D (t - ε) z y).trans
          ((isotropicStableKernel_le_onDiag hα0 hα2 (t - ε) z y).trans
            (isotropicStableKernel_onDiag_antitone hα0 hα2 (by linarith) hrem_ge)))
        (isotropicStableKernel_nonneg α ε x₀ z)
    · refine ae_restrict_of_forall_mem hD.measurableSet fun z hz ↦ ?_
      have hsub_cont : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1 - ε, p.2))
          (t₀, y₀) := (continuous_fst.sub continuous_const).prodMk continuous_snd |>.continuousAt
      have hk_cont := (continuousOn_stableKilledKernel_time_right hα0 hα2 hD hz).continuousAt
        ((isOpen_Ioi.prod hD).mem_nhds (x := (t₀ - ε, y₀)) ⟨show 0 < t₀ - ε by linarith, hy₀⟩)
      exact continuousAt_const.mul
        (ContinuousAt.comp (x := (t₀, y₀))
          (f := fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1 - ε, p.2)) hk_cont hsub_cont)
  have hTY_ev : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin d) in 𝓝 (t₀, y₀),
      |g (p.1, x₀, p.2) - g (t₀, x₀, y₀)| < η / 6 := by
    have h1 := (Metric.continuousAt_iff.mp hContTY) (η / 6) (by positivity)
    obtain ⟨δ, hδ, hball_ty⟩ := h1
    filter_upwards [Metric.ball_mem_nhds (t₀, y₀) hδ] with p hp
    simpa only [Real.dist_eq] using hball_ty hp
  have hcomb : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) in 𝓝 (t₀, x₀, y₀),
      t₀ / 2 < q.1 ∧ q.2.1 ∈ Metric.ball x₀ r ∧ q.2.2 ∈ D ∧
      (∫ z, |isotropicStableKernel d α ε q.2.1 z - isotropicStableKernel d α ε x₀ z|) <
        η / (6 * M) ∧
      |g (q.1, x₀, q.2.2) - g (t₀, x₀, y₀)| < η / 6 := by
    have h1 : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) in 𝓝 (t₀, x₀, y₀),
        t₀ / 2 < q.1 :=
      continuous_fst.continuousAt.eventually (Ioi_mem_nhds (half_lt_self ht₀))
    have h2 : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) in 𝓝 (t₀, x₀, y₀),
        q.2.1 ∈ Metric.ball x₀ r :=
      (continuous_fst.comp continuous_snd).continuousAt.eventually (Metric.ball_mem_nhds x₀ hr)
    have h3 : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) in 𝓝 (t₀, x₀, y₀),
        q.2.2 ∈ D :=
      (continuous_snd.comp continuous_snd).continuousAt.eventually (hD.mem_nhds hy₀)
    have h4 : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) in 𝓝 (t₀, x₀, y₀),
        (∫ z, |isotropicStableKernel d α ε q.2.1 z - isotropicStableKernel d α ε x₀ z|) <
          η / (6 * M) := by
      have hproj : ContinuousAt
          (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.2.1) (t₀, x₀, y₀) :=
        (continuous_fst.comp continuous_snd).continuousAt
      exact hproj.eventually hL1
    have h5 : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) in 𝓝 (t₀, x₀, y₀),
        |g (q.1, x₀, q.2.2) - g (t₀, x₀, y₀)| < η / 6 := by
      have hproj : ContinuousAt
          (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (q.1, q.2.2))
          (t₀, x₀, y₀) :=
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
      exact hproj.eventually hTY_ev
    filter_upwards [h1, h2, h3, h4, h5] with q hq1 hq2 hq3 hq4 hq5
    exact ⟨hq1, hq2, hq3, hq4, hq5⟩
  rw [Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ, hδ, hδ_sub⟩ := hcomb
  refine ⟨δ, hδ, fun ⟨t, x, y⟩ hdist ↦ ?_⟩
  obtain ⟨ht_half, hx_ball, hy, hL1_x, hTY_ty⟩ := hδ_sub hdist
  have hrem : 0 < t - ε := by linarith
  have hrem_ge : t₀ / 4 ≤ t - ε := by linarith
  have hM_bound : ∀ z, stableKilledKernel d α D (t - ε) z y ≤ M := fun z ↦
    (stableKilledKernel_le_ambient D (t - ε) z y).trans
      ((isotropicStableKernel_le_onDiag hα0 hα2 (t - ε) z y).trans
        (isotropicStableKernel_onDiag_antitone hα0 hα2 (by linarith) hrem_ge))
  have hint_x : IntegrableOn (fun z ↦
      isotropicStableKernel d α ε x z * stableKilledKernel d α D (t - ε) z y) D volume := by
    refine ((integrable_isotropicStableKernel hα0 hα2 hε x).mul_const M).integrableOn.mono'
      (((measurable_isotropicStableKernel hα0 hα2).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
        (measurable_stableKilledKernel_left hα0 hα2 hD hrem y)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (isotropicStableKernel_nonneg α ε x z)
      (stableKilledKernel_nonneg hα0 hα2 D (t - ε) z y))]
    exact mul_le_mul_of_nonneg_left (hM_bound z) (isotropicStableKernel_nonneg α ε x z)
  have hint_x₀ : IntegrableOn (fun z ↦
      isotropicStableKernel d α ε x₀ z * stableKilledKernel d α D (t - ε) z y) D volume := by
    refine ((integrable_isotropicStableKernel hα0 hα2 hε x₀).mul_const M).integrableOn.mono'
      (((measurable_isotropicStableKernel hα0 hα2).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
        (measurable_stableKilledKernel_left hα0 hα2 hD hrem y)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (isotropicStableKernel_nonneg α ε x₀ z)
      (stableKilledKernel_nonneg hα0 hα2 D (t - ε) z y))]
    exact mul_le_mul_of_nonneg_left (hM_bound z) (isotropicStableKernel_nonneg α ε x₀ z)
  have hgx_diff : |g (t, x, y) - g (t, x₀, y)| < η / 6 := by
    dsimp only [g]
    rw [← integral_sub hint_x hint_x₀]
    have habs_int : Integrable (fun z ↦
        |isotropicStableKernel d α ε x z - isotropicStableKernel d α ε x₀ z| * M) volume :=
      (((integrable_isotropicStableKernel hα0 hα2 hε x).sub
        (integrable_isotropicStableKernel hα0 hα2 hε x₀)).abs).mul_const M
    calc |∫ z in D, (isotropicStableKernel d α ε x z * stableKilledKernel d α D (t - ε) z y -
            isotropicStableKernel d α ε x₀ z * stableKilledKernel d α D (t - ε) z y)|
        ≤ ∫ z in D, |isotropicStableKernel d α ε x z * stableKilledKernel d α D (t - ε) z y -
            isotropicStableKernel d α ε x₀ z * stableKilledKernel d α D (t - ε) z y| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z in D, |isotropicStableKernel d α ε x z - isotropicStableKernel d α ε x₀ z| * M := by
          refine setIntegral_mono_on (hint_x.sub hint_x₀).abs habs_int.integrableOn
            hD.measurableSet fun z _ ↦ ?_
          rw [← sub_mul, abs_mul,
            abs_of_nonneg (stableKilledKernel_nonneg hα0 hα2 D (t - ε) z y)]
          exact mul_le_mul_of_nonneg_left (hM_bound z) (abs_nonneg _)
      _ ≤ ∫ z, |isotropicStableKernel d α ε x z - isotropicStableKernel d α ε x₀ z| * M :=
          setIntegral_le_integral habs_int (ae_of_all _ fun _ ↦ mul_nonneg (abs_nonneg _) hM.le)
      _ = (∫ z, |isotropicStableKernel d α ε x z - isotropicStableKernel d α ε x₀ z|) * M :=
          integral_mul_const _ _
      _ < (η / (6 * M)) * M := mul_lt_mul_of_pos_right hL1_x hM
      _ = η / 6 := by field_simp
  have ha1 := happrox t x y ht_half hx_ball hy
  have ha0 := happrox t₀ x₀ y₀ (half_lt_self ht₀) (Metric.mem_ball_self hr) hy₀
  rw [Real.dist_eq]
  have htri : |stableKilledKernel d α D t x y - stableKilledKernel d α D t₀ x₀ y₀| ≤
      |stableKilledKernel d α D t x y - g (t, x, y)| +
      |g (t, x, y) - g (t, x₀, y)| +
      |g (t, x₀, y) - g (t₀, x₀, y₀)| +
      |g (t₀, x₀, y₀) - stableKilledKernel d α D t₀ x₀ y₀| := by
    have h1 := abs_sub_le (stableKilledKernel d α D t x y) (g (t, x, y))
      (stableKilledKernel d α D t₀ x₀ y₀)
    have h2 := abs_sub_le (g (t, x, y)) (g (t, x₀, y)) (stableKilledKernel d α D t₀ x₀ y₀)
    have h3 := abs_sub_le (g (t, x₀, y)) (g (t₀, x₀, y₀)) (stableKilledKernel d α D t₀ x₀ y₀)
    linarith
  rw [abs_sub_comm (g (t₀, x₀, y₀))] at htri
  linarith

/-- Joint measurability of $(t, x, y) \mapsto p_D(t, x, y)$ on $\mathbb{R} \times \mathbb{R}^d
\times \mathbb{R}^d$ for every open set $D$. -/
theorem measurable_stableKilledKernel {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      stableKilledKernel d α D q.1 q.2.1 q.2.2) := by
  refine measurable_of_continuousOn_isOpen (isOpen_Ioi.prod (hD.prod hD))
    (continuousOn_stableKilledKernel hα0 hα2 hD) fun ⟨t, x, y⟩ hnot ↦ ?_
  by_cases ht : 0 < t
  · have hxy : x ∉ D ∨ y ∉ D := by
      by_contra hall
      push Not at hall
      exact hnot ⟨ht, hall.1, hall.2⟩
    exact stableKilledKernel_of_notMem d α D t hxy
  · exact stableKilledKernel_of_nonpos d α D (not_lt.mp ht) x y

end JointContinuityAndMeasurability

section Symmetry

private lemma stableKilledKernel_doubleIntegral_symm {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (ht : 0 < t) {D A B : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hA_fin : volume A < ⊤) (hB_fin : volume B < ⊤)
    (hA_cl : IsCompact (closure A)) (hB_cl : IsCompact (closure B))
    (hA_sub : closure A ⊆ D) (hB_sub : closure B ⊆ D) :
    (∫ x in A, ∫ y in B, stableKilledKernel d α D t x y) =
      ∫ y in B, ∫ x in A, stableKilledKernel d α D t y x := by
  have hU_open : ∀ i, IsOpen (canonExh D i) := canonExh_isOpen D
  have hU_cl : ∀ i, closure (canonExh D i) ⊆ canonExh D (i + 1) := canonExh_closure_subset D
  have hU_sub : ∀ i, canonExh D i ⊆ D := fun i ↦ canonExh_subset hD i
  have hU_union : (⋃ i, canonExh D i) = D := iUnion_canonExh hD
  have hU_mono : Monotone (canonExh D) :=
    monotone_nat_of_le_succ fun i ↦ subset_closure.trans (hU_cl i)
  have hcomp_cov : ∃ i₀ : ℕ, closure A ∪ closure B ⊆ canonExh D i₀ := by
    have hK_sub : closure A ∪ closure B ⊆ ⋃ i, canonExh D i := by
      rw [hU_union]; exact Set.union_subset hA_sub hB_sub
    obtain ⟨s, hs⟩ := (hA_cl.union hB_cl).elim_finite_subcover (canonExh D) hU_open hK_sub
    refine ⟨s.sup id, hs.trans (Set.iUnion₂_subset fun i hi ↦ ?_)⟩
    exact hU_mono (Finset.le_sup (f := id) hi)
  obtain ⟨i₀, hi₀⟩ := hcomp_cov
  let S : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin d)) → Set (StablePathSpace d) := fun i n C ↦
    {ω | (∀ k : Fin (2 ^ n - 1),
        stablePathEval d α (((k : ℝ) + 1) * (t / (2 : ℝ) ^ n)) ω ∈ canonExh D i) ∧
      stablePathEval d α t ω ∈ C}
  have hS_meas : ∀ i n {C}, MeasurableSet C → MeasurableSet (S i n C) := by
    intro i n C hC
    have h1 : {ω : StablePathSpace d | ∀ k : Fin (2 ^ n - 1),
        stablePathEval d α (((k : ℝ) + 1) * (t / (2 : ℝ) ^ n)) ω ∈ canonExh D i} =
        ⋂ k : Fin (2 ^ n - 1),
          stablePathEval d α (((k : ℝ) + 1) * (t / (2 : ℝ) ^ n)) ⁻¹' canonExh D i := by ext; simp
    exact (h1 ▸ MeasurableSet.iInter fun k ↦
      measurable_stablePathEval d α _ (hU_open i).measurableSet).inter
      (measurable_stablePathEval d α t hC)
  have hinter_symm : ∀ i : ℕ,
      (∫ x in A, (stablePathMeasure d α x).real (⋂ n, S i n B)) =
        ∫ y in B, (stablePathMeasure d α y).real (⋂ n, S i n A) := by
    intro i
    have hstep : ∀ n : ℕ,
        (∫ x in A, (stablePathMeasure d α x).real (S i n B)) =
          ∫ y in B, (stablePathMeasure d α y).real (S i n A) := by
      intro n
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      have htn : ((((2 ^ n - 1 : ℕ) : ℝ) + 1) * (t / (2 : ℝ) ^ n)) = t := by
        have hnat : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ n := by
          have : (2 ^ n - 1) + 1 = 2 ^ n := Nat.sub_add_cancel h1
          exact_mod_cast this
        rw [hnat, mul_div_cancel₀ _ (by positivity)]
      have hsk := stablePathMeasure_killed_skeleton_symm (d := d) (h := t / (2 : ℝ) ^ n)
        hα0 hα2 (by positivity) (hU_open i).measurableSet hA hB hA_fin hB_fin (2 ^ n - 1)
      simpa only [S, htn] using hsk
    have hlimL : Tendsto (fun n ↦ ∫ x in A, (stablePathMeasure d α x).real (S i n B)) atTop
        (𝓝 (∫ x in A, (stablePathMeasure d α x).real (⋂ n, S i n B))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (measurable_stablePathMeasure_real (hS_meas i n hB)).aestronglyMeasurable)
        (integrableOn_const (hs := hA_fin.ne))
        (fun n ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
        (ae_of_all _ fun x ↦ ?_)
      have h1 := tendsto_measure_iInter_atTop (μ := stablePathMeasure d α x)
        (fun n ↦ (hS_meas i n hB).nullMeasurableSet) (dyadicGrid_antitone (canonExh D i) B)
        ⟨0, measure_ne_top _ _⟩
      simpa only [Measure.real, Function.comp_def] using
        (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h1
    have hlimR : Tendsto (fun n ↦ ∫ y in B, (stablePathMeasure d α y).real (S i n A)) atTop
        (𝓝 (∫ y in B, (stablePathMeasure d α y).real (⋂ n, S i n A))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (measurable_stablePathMeasure_real (hS_meas i n hA)).aestronglyMeasurable)
        (integrableOn_const (hs := hB_fin.ne))
        (fun n ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
        (ae_of_all _ fun y ↦ ?_)
      have h1 := tendsto_measure_iInter_atTop (μ := stablePathMeasure d α y)
        (fun n ↦ (hS_meas i n hA).nullMeasurableSet) (dyadicGrid_antitone (canonExh D i) A)
        ⟨0, measure_ne_top _ _⟩
      simpa only [Measure.real, Function.comp_def] using
        (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h1
    simp_rw [hstep] at hlimL
    exact tendsto_nhds_unique hlimL hlimR
  have hexh_tendsto : ∀ {X Y : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet X → MeasurableSet Y → volume X < ⊤ → Y ⊆ D →
      Tendsto (fun i ↦ ∫ x in X, (stablePathMeasure d α x).real
        {ω | ENNReal.ofReal t < stableExitTime d α (canonExh D i) ω ∧
          stablePathEval d α t ω ∈ Y}) atTop
        (𝓝 (∫ x in X, ∫ y in Y, stableKilledKernel d α D t x y)) := by
    intro X Y _ hY hX_fin hYD
    have hrhs : ∀ x, (∫ y in Y, stableKilledKernel d α D t x y) =
        (stablePathMeasure d α x).real
          {ω | ENNReal.ofReal t < stableExitTime d α D ω ∧ stablePathEval d α t ω ∈ Y} :=
      fun x ↦ (stablePathMeasure_killed_transition_law hα0 hα2 ht hD hY hYD x).symm
    simp_rw [hrhs]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun i ↦ (measurable_stablePathMeasure_real
        ((measurableSet_lt measurable_const (measurable_stableExitTime d α _)).inter
          (measurable_stablePathEval d α t hY))).aestronglyMeasurable)
      (integrableOn_const (hs := hX_fin.ne))
      (fun i ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
      (ae_of_all _ fun x ↦ ?_)
    let E : ℕ → Set (StablePathSpace d) := fun i ↦
      {ω | ENNReal.ofReal t < trueExitTime d α (canonExh D i) ω ∧ stablePathEval d α t ω ∈ Y}
    have hE_mono : Monotone E := by
      intro i j hij ω hω
      refine ⟨lt_of_lt_of_le hω.1 ?_, hω.2⟩
      rw [trueExitTime_def, trueExitTime_def]
      exact sInf_le_sInf fun r ⟨s, hs, hr, hnot⟩ ↦ ⟨s, hs, hr, fun hm ↦ hnot (hU_mono hij hm)⟩
    have hE_eq : ∀ i, (stablePathMeasure d α x).real
        {ω | ENNReal.ofReal t < stableExitTime d α (canonExh D i) ω ∧
          stablePathEval d α t ω ∈ Y} =
        (stablePathMeasure d α x).real (E i) := by
      intro i
      refine measureReal_congr ?_
      filter_upwards [stableExitTime_ae_eq_trueExitTime hα0 hα2 (hU_open i) x] with ω hω
      change (ENNReal.ofReal t < stableExitTime d α (canonExh D i) ω ∧ _) ↔
        (ENNReal.ofReal t < trueExitTime d α (canonExh D i) ω ∧ _)
      rw [hω]
    have hU_ae : (⋃ i, E i) =ᵐ[stablePathMeasure d α x]
        {ω | ENNReal.ofReal t < stableExitTime d α D ω ∧ stablePathEval d α t ω ∈ Y} := by
      have hall := ae_all_iff.mpr fun i ↦ stableExitTime_ae_eq_trueExitTime hα0 hα2 (hU_open i) x
      filter_upwards [hall, stableExitTime_exhaustion_ae hα0 hα2 hD (canonExh D) hU_open hU_cl
        hU_sub hU_union x] with ω hUi hsup
      rw [Set.mem_iUnion, ← hsup, lt_iSup_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hgt, hYω⟩
        exact ⟨⟨i, by rwa [hUi i]⟩, hYω⟩
      · rintro ⟨⟨i, hgt⟩, hYω⟩
        exact ⟨i, by rwa [← hUi i], hYω⟩
    simp_rw [hE_eq]
    have h1 := tendsto_measure_iUnion_atTop (μ := stablePathMeasure d α x) hE_mono
    have h2 : (stablePathMeasure d α x).real (⋃ i, E i) =
        (stablePathMeasure d α x).real
          {ω | ENNReal.ofReal t < stableExitTime d α D ω ∧ stablePathEval d α t ω ∈ Y} :=
      measureReal_congr hU_ae
    rw [← h2]
    simpa only [Measure.real, Function.comp_def] using
      (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h1
  have hsand : ∀ {X Y : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet X → MeasurableSet Y → volume X < ⊤ →
      ∀ i ≥ i₀, Y ⊆ canonExh D (i + 1) →
      (∫ x in X, (stablePathMeasure d α x).real
        {ω | ENNReal.ofReal t < stableExitTime d α (canonExh D i) ω ∧
          stablePathEval d α t ω ∈ Y}) ≤
      (∫ x in X, (stablePathMeasure d α x).real (⋂ n, S i n Y)) ∧
      (∫ x in X, (stablePathMeasure d α x).real (⋂ n, S i n Y)) ≤
      (∫ x in X, (stablePathMeasure d α x).real
        {ω | ENNReal.ofReal t < stableExitTime d α (canonExh D (i + 1)) ω ∧
          stablePathEval d α t ω ∈ Y}) := by
    intro X Y hX hY hX_fin i _ hY_sub
    have hint_f : ∀ E : Set (StablePathSpace d), MeasurableSet E →
        IntegrableOn (fun x ↦ (stablePathMeasure d α x).real E) X volume := fun E hE ↦
      (integrableOn_const (C := (1 : ℝ)) (hs := hX_fin.ne)).mono'
        (measurable_stablePathMeasure_real hE).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    have hI_meas : MeasurableSet (⋂ n, S i n Y) := MeasurableSet.iInter fun n ↦ hS_meas i n hY
    have hm_i : MeasurableSet {ω | ENNReal.ofReal t < stableExitTime d α (canonExh D i) ω ∧
        stablePathEval d α t ω ∈ Y} :=
      (measurableSet_lt measurable_const (measurable_stableExitTime d α _)).inter
        (measurable_stablePathEval d α t hY)
    have hm_i1 : MeasurableSet {ω | ENNReal.ofReal t < stableExitTime d α (canonExh D (i + 1)) ω ∧
        stablePathEval d α t ω ∈ Y} :=
      (measurableSet_lt measurable_const (measurable_stableExitTime d α _)).inter
        (measurable_stablePathEval d α t hY)
    refine ⟨setIntegral_mono_on (hint_f _ hm_i) (hint_f _ hI_meas) hX fun x _ ↦ ?_,
      setIntegral_mono_on (hint_f _ hI_meas) (hint_f _ hm_i1) hX fun x _ ↦ ?_⟩
    · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [stableExitTime_ae_eq_trueExitTime hα0 hα2 (hU_open i) x] with ω hω hmem
      rw [hω] at hmem
      exact Set.mem_iInter.mpr
        ((dyadicGrid_sandwich ht (hU_open (i + 1)) (hU_cl i) hY_sub ω).1 hmem)
    · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [stableExitTime_ae_eq_trueExitTime hα0 hα2 (hU_open (i + 1)) x] with ω hω hmem
      have h1 := (dyadicGrid_sandwich ht (hU_open (i + 1)) (hU_cl i) hY_sub ω).2
        (Set.mem_iInter.mp hmem)
      rwa [← hω] at h1
  have hlim_L : Tendsto (fun i ↦ ∫ x in A, (stablePathMeasure d α x).real (⋂ n, S i n B)) atTop
      (𝓝 (∫ x in A, ∫ y in B, stableKilledKernel d α D t x y)) := by
    have hlo := hexh_tendsto hA hB hA_fin (subset_closure.trans hB_sub)
    have hhi := hlo.comp (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop i₀] with i hi
      have hB_in : B ⊆ canonExh D (i + 1) :=
        (subset_closure.trans (Set.subset_union_right.trans hi₀)).trans (hU_mono (by omega))
      exact (hsand hA hB hA_fin i hi hB_in).1
    · filter_upwards [eventually_ge_atTop i₀] with i hi
      have hB_in : B ⊆ canonExh D (i + 1) :=
        (subset_closure.trans (Set.subset_union_right.trans hi₀)).trans (hU_mono (by omega))
      exact (hsand hA hB hA_fin i hi hB_in).2
  have hlim_R : Tendsto (fun i ↦ ∫ y in B, (stablePathMeasure d α y).real (⋂ n, S i n A)) atTop
      (𝓝 (∫ y in B, ∫ x in A, stableKilledKernel d α D t y x)) := by
    have hlo := hexh_tendsto hB hA hB_fin (subset_closure.trans hA_sub)
    have hhi := hlo.comp (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop i₀] with i hi
      have hA_in : A ⊆ canonExh D (i + 1) :=
        (subset_closure.trans (Set.subset_union_left.trans hi₀)).trans (hU_mono (by omega))
      exact (hsand hB hA hB_fin i hi hA_in).1
    · filter_upwards [eventually_ge_atTop i₀] with i hi
      have hA_in : A ⊆ canonExh D (i + 1) :=
        (subset_closure.trans (Set.subset_union_left.trans hi₀)).trans (hU_mono (by omega))
      exact (hsand hB hA hB_fin i hi hA_in).2
  simp_rw [hinter_symm] at hlim_L
  exact tendsto_nhds_unique hlim_L hlim_R

/-- Spatial symmetry $p_D(t, x, y) = p_D(t, y, x)$ for every open $D \subseteq \mathbb{R}^d$ and
$t > 0$. -/
theorem stableKilledKernel_symm {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    stableKilledKernel d α D t x y = stableKilledKernel d α D t y x := by
  by_cases hx : x ∈ D
  · by_cases hy : y ∈ D
    · have hc₁ : ContinuousOn (Function.uncurry (stableKilledKernel d α D t)) (D ×ˢ D) :=
        (continuousOn_stableKilledKernel hα0 hα2 hD).comp
          (continuous_const.prodMk continuous_id).continuousOn fun ⟨a, b⟩ hab ↦ ⟨ht, hab⟩
      have hc₂ : ContinuousOn (Function.uncurry (fun a b ↦ stableKilledKernel d α D t b a))
          (D ×ˢ D) :=
        hc₁.comp continuous_swap.continuousOn fun ⟨a, b⟩ hab ↦ ⟨hab.2, hab.1⟩
      have hdouble : ∀ r > 0, Metric.closedBall x r ⊆ D → Metric.closedBall y r ⊆ D →
          (∫ a in Metric.ball x r, ∫ b in Metric.ball y r, stableKilledKernel d α D t a b) =
            ∫ a in Metric.ball x r, ∫ b in Metric.ball y r, stableKilledKernel d α D t b a := by
        intro r _ hcbx hcby
        have hsym := stableKilledKernel_doubleIntegral_symm hα0 hα2 ht hD
          Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet
          measure_ball_lt_top measure_ball_lt_top
          ((isCompact_closedBall x r).of_isClosed_subset isClosed_closure
            Metric.closure_ball_subset_closedBall)
          ((isCompact_closedBall y r).of_isClosed_subset isClosed_closure
            Metric.closure_ball_subset_closedBall)
          (Metric.closure_ball_subset_closedBall.trans hcbx)
          (Metric.closure_ball_subset_closedBall.trans hcby)
        rw [hsym]
        let μA : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Metric.ball x r)
        let μB : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Metric.ball y r)
        have hfinA : IsFiniteMeasure μA := ⟨by simpa [μA] using measure_ball_lt_top⟩
        have hfinB : IsFiniteMeasure μB := ⟨by simpa [μB] using measure_ball_lt_top⟩
        have hint : Integrable (Function.uncurry (stableKilledKernel d α D t)) (μB.prod μA) := by
          refine (integrable_const (isotropicStableKernel d α t 0 0)).mono'
            ((measurable_stableKilledKernel hα0 hα2 hD).comp
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (ae_of_all _ fun ⟨b, a⟩ ↦ ?_)
          dsimp only [Function.uncurry]
          rw [Real.norm_of_nonneg (stableKilledKernel_nonneg hα0 hα2 D t b a)]
          exact (stableKilledKernel_le_ambient D t b a).trans
            (isotropicStableKernel_le_onDiag hα0 hα2 t b a)
        exact integral_integral_swap hint
      refine le_antisymm ?_ ?_
      · exact le_of_doubleIntegral_le_of_continuousOn hD hx hy hc₁ hc₂ fun r hr h1 h2 ↦
          (hdouble r hr h1 h2).le
      · exact le_of_doubleIntegral_le_of_continuousOn hD hx hy hc₂ hc₁ fun r hr h1 h2 ↦
          (hdouble r hr h1 h2).ge
    · rw [stableKilledKernel_of_notMem d α D t (Or.inr hy),
        stableKilledKernel_of_notMem d α D t (Or.inl hy)]
  · rw [stableKilledKernel_of_notMem d α D t (Or.inl hx),
      stableKilledKernel_of_notMem d α D t (Or.inr hx)]

end Symmetry

section ExhaustionAndMainTheorem

/-- Exhaustion survival convergence and dyadic discrete-skeleton survival convergence for
`stableKilledKernel` along every compact-closure bounded open exhaustion $U_i \nearrow D$. -/
theorem tendsto_survivalProb_exhaustion_and_skeleton {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hU_open : ∀ i, IsOpen (U i)) (hU_cl : ∀ i, closure (U i) ⊆ U (i + 1))
    (hU_sub : ∀ i, U i ⊆ D) (hU_union : (⋃ i, U i) = D)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun i ↦ survivalProb (stableKilledKernel d α (U i)) (U i) t x volume) atTop
        (𝓝 (survivalProb (stableKilledKernel d α D) D t x volume)) ∧
      ∃ u : ℕ → ℝ,
        (∀ i, Tendsto
          (fun n : ℕ ↦
            discreteChainIntegral (isotropicStableKernel d α) (U i) (t / (2 : ℝ) ^ n) (2 ^ n)
              x volume)
          atTop (𝓝 (u i))) ∧
        Tendsto u atTop (𝓝 (survivalProb (stableKilledKernel d α D) D t x volume)) := by
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun i ↦ subset_closure.trans (hU_cl i)
  have hsurv_eq : ∀ {V : Set (EuclideanSpace ℝ (Fin d))}, IsOpen V →
      survivalProb (stableKilledKernel d α V) V t x volume =
        (stablePathMeasure d α x).real {ω | ENNReal.ofReal t < trueExitTime d α V ω} := by
    intro V hV
    rw [survivalProb_apply, ← stablePathMeasure_killed_transition_law hα0 hα2 ht hV
      hV.measurableSet Subset.rfl x]
    refine measureReal_congr ?_
    filter_upwards [stableExitTime_ae_eq_trueExitTime hα0 hα2 hV x] with ω hω
    rw [hω]
    refine ⟨And.left, fun hgt ↦ ⟨hgt, ?_⟩⟩
    by_contra hnot
    exact not_lt.mpr (sInf_le ⟨t, ht.le, rfl, hnot⟩ : trueExitTime d α V ω ≤ ENNReal.ofReal t) hgt
  have hsurv_tend : Tendsto (fun i ↦ survivalProb (stableKilledKernel d α (U i)) (U i) t x volume)
      atTop (𝓝 (survivalProb (stableKilledKernel d α D) D t x volume)) := by
    simp_rw [hsurv_eq (hU_open _), hsurv_eq hD]
    let E : ℕ → Set (StablePathSpace d) := fun i ↦ {ω | ENNReal.ofReal t < trueExitTime d α (U i) ω}
    have hE_mono : Monotone E := by
      intro i j hij ω hω
      refine lt_of_lt_of_le (show ENNReal.ofReal t < trueExitTime d α (U i) ω from hω) ?_
      rw [trueExitTime_def, trueExitTime_def]
      exact sInf_le_sInf fun r ⟨s, hs, hr, hnot⟩ ↦ ⟨s, hs, hr, fun hm ↦ hnot (hU_mono hij hm)⟩
    have hE_union : (⋃ i, E i) =ᵐ[stablePathMeasure d α x]
        {ω | ENNReal.ofReal t < trueExitTime d α D ω} := by
      have hall := ae_all_iff.mpr fun i ↦ stableExitTime_ae_eq_trueExitTime hα0 hα2 (hU_open i) x
      filter_upwards [hall, stableExitTime_ae_eq_trueExitTime hα0 hα2 hD x,
        stableExitTime_exhaustion_ae hα0 hα2 hD U hU_open hU_cl hU_sub hU_union x] with
        ω hUi hDω hsup
      rw [Set.mem_iUnion, ← hDω, ← hsup, lt_iSup_iff]
      refine ⟨fun ⟨i, hgt⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hgt⟩ ↦ ⟨i, ?_⟩⟩
      · rw [hUi i]; exact hgt
      · change ENNReal.ofReal t < trueExitTime d α (U i) ω
        rwa [← hUi i]
    rw [← measureReal_congr hE_union]
    have h1 := tendsto_measure_iUnion_atTop (μ := stablePathMeasure d α x) hE_mono
    simpa only [Measure.real, Function.comp_def] using
      (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h1
  let G : ℕ → ℕ → Set (StablePathSpace d) := fun i n ↦
    {ω | (∀ k : Fin (2 ^ n - 1),
        stablePathEval d α (((k : ℝ) + 1) * (t / (2 : ℝ) ^ n)) ω ∈ U i) ∧
      stablePathEval d α t ω ∈ U i}
  have hG_eq : ∀ i n,
      discreteChainIntegral (isotropicStableKernel d α) (U i) (t / (2 : ℝ) ^ n) (2 ^ n) x volume =
        (stablePathMeasure d α x).real (G i n) := by
    intro i n
    rw [discreteChainIntegral_eq_stablePathMeasure hα0 hα2 (by positivity)
      (hU_open i).measurableSet (2 ^ n) x]
    congr 1; ext ω
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    change (∀ k : Fin (2 ^ n),
        stablePathEval d α (((k : ℝ) + 1) * (t / (2 : ℝ) ^ n)) ω ∈ U i) ↔ _
    constructor
    · intro hall
      refine ⟨fun k ↦ hall ⟨k.val, by omega⟩, ?_⟩
      have hlast := hall ⟨2 ^ n - 1, by omega⟩
      have htn : ((((2 ^ n - 1 : ℕ) : ℝ) + 1) * (t / (2 : ℝ) ^ n)) = t := by
        have hnat : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ n := by
          have : (2 ^ n - 1) + 1 = 2 ^ n := Nat.sub_add_cancel h1
          exact_mod_cast this
        rw [hnat, mul_div_cancel₀ _ (by positivity)]
      rwa [htn] at hlast
    · rintro ⟨hinit, hlast⟩ k
      by_cases hk : k.val < 2 ^ n - 1
      · exact hinit ⟨k.val, hk⟩
      · have hkeq : k.val = 2 ^ n - 1 := by omega
        have htn : (((k : ℝ) + 1) * (t / (2 : ℝ) ^ n)) = t := by
          have hnat : ((k : ℕ) : ℝ) + 1 = (2 : ℝ) ^ n := by
            have : k.val + 1 = 2 ^ n := by omega
            exact_mod_cast this
          rw [hnat, mul_div_cancel₀ _ (by positivity)]
        rwa [htn]
  have hG_meas : ∀ i n, MeasurableSet (G i n) := by
    intro i n
    have h1 : {ω : StablePathSpace d | ∀ k : Fin (2 ^ n - 1),
        stablePathEval d α (((k : ℝ) + 1) * (t / (2 : ℝ) ^ n)) ω ∈ U i} =
        ⋂ k : Fin (2 ^ n - 1),
          stablePathEval d α (((k : ℝ) + 1) * (t / (2 : ℝ) ^ n)) ⁻¹' U i := by ext; simp
    exact (h1 ▸ MeasurableSet.iInter fun k ↦
      measurable_stablePathEval d α _ (hU_open i).measurableSet).inter
      (measurable_stablePathEval d α t (hU_open i).measurableSet)
  let u : ℕ → ℝ := fun i ↦ (stablePathMeasure d α x).real (⋂ n, G i n)
  refine ⟨hsurv_tend, u, fun i ↦ ?_, ?_⟩
  · simp_rw [hG_eq i]
    have h1 := tendsto_measure_iInter_atTop (μ := stablePathMeasure d α x)
      (fun n ↦ (hG_meas i n).nullMeasurableSet) (dyadicGrid_antitone (U i) (U i))
      ⟨0, measure_ne_top _ _⟩
    simpa only [Measure.real, Function.comp_def, u] using
      (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsurv_tend
      (hsurv_tend.comp (tendsto_add_atTop_nat 1)) (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [hsurv_eq (hU_open i)]
      refine measureReal_mono fun ω hgt ↦ Set.mem_iInter.mpr ?_
      have hmem : stablePathEval d α t ω ∈ U i := by
        by_contra hnot
        exact not_lt.mpr (sInf_le ⟨t, ht.le, rfl, hnot⟩ : trueExitTime d α (U i) ω ≤
          ENNReal.ofReal t) hgt
      exact (dyadicGrid_sandwich ht (hU_open (i + 1)) (hU_cl i)
        (subset_closure.trans (hU_cl i)) ω).1 ⟨hgt, hmem⟩
    · rw [Function.comp_apply, hsurv_eq (hU_open (i + 1))]
      refine measureReal_mono fun ω hmem ↦ ?_
      exact ((dyadicGrid_sandwich ht (hU_open (i + 1)) (hU_cl i)
        (subset_closure.trans (hU_cl i)) ω).2 (Set.mem_iInter.mp hmem)).1

/-- The canonical pair `(isotropicStableKernel d α, stableKilledKernel d α)` forms a conservative
killed heat-kernel family on $\mathbb{R}^d$. -/
theorem isConservativeKilledHeatKernelFamily_canonical {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) :
    IsConservativeKilledHeatKernelFamily (isotropicStableKernel d α)
      (stableKilledKernel d α) := by
  refine ⟨hd, ⟨fun D hD ↦ ?_, fun D₁ hD₁ D₂ hD₂ hsub t ht x y ↦
      stableKilledKernel_mono_domain hα0 hα2 hD₁ hD₂ hsub ht x y⟩,
    stableKilledKernel_univ hα0 hα2,
    fun D hD ↦ stableKilledKernel_of_not_isOpen d α hD,
    fun D t ht x y ↦ stableKilledKernel_of_nonpos d α D ht x y,
    fun t ht x ↦ ?_,
    fun D hD ↦ continuousOn_stableKilledKernel hα0 hα2 hD⟩
  · exact ⟨hD.measurableSet,
      fun t ht x y ↦ stableKilledKernel_symm hα0 hα2 hD ht x y,
      fun t _ x y ↦ stableKilledKernel_nonneg hα0 hα2 D t x y,
      measurable_stableKilledKernel hα0 hα2 hD,
      fun t ht x ↦ integrableOn_stableKilledKernel hα0 hα2 hD ht x,
      fun s hs t ht x y ↦ integrableOn_stableKilledKernel_mul hα0 hα2 hD hs ht x y,
      fun s hs t ht x y ↦ stableKilledKernel_chapman_kolmogorov hα0 hα2 hD hs ht x y,
      fun t ht x ↦ survivalProb_stableKilledKernel_le_one hα0 hα2 hD ht x,
      fun t _ x y hxy ↦ stableKilledKernel_of_notMem d α D t hxy⟩
  · rw [survivalProb_apply, setIntegral_univ]
    exact integral_isotropicStableKernel_eq_one hα0 hα2 ht x

/-- Canonical (under standard Lean axioms) realization of
`ProbabilityTheory.IsIsotropicStableExitProcess` on
$\mathbb{R}^d$ for every $d \ge 1$ and $\alpha \in (0, 2]$. -/
theorem isIsotropicStableExitProcess_canonical {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) :
    IsIsotropicStableExitProcess α
      (isotropicStableKernel d α)
      (stableKilledKernel d α)
      (if α = 2 then 0 else stableSubDensity α)
      (stablePathMeasure d α)
      (stablePathEval d α)
      (stableExitTime d α) := by
  refine ⟨hd, hα0, hα2,
    isConservativeKilledHeatKernelFamily_canonical hd hα0 hα2,
    fun t _ x y v ↦ isotropicStableKernel_translate α t x y v,
    fun t _ L x y ↦ isotropicStableKernel_linearIsometryEquiv L α t x y,
    fun t ht ↦ ?_,
    ?_,
    fun x ↦ inferInstance,
    fun t ht ↦ funext fun ω ↦ stablePathEval_of_neg d α ht ω,
    fun t _ ↦ measurable_stablePathEval d α t,
    fun x ↦ ?_,
    fun m r s t hs ht hr0 hrs A hA B hB x ↦
      stablePathMeasure_cylinder_markov hα0 hα2 m r s t hs ht hr0 hrs A hA B hB x,
    fun D hD ↦ stableExitTime_of_not_isOpen d α hD,
    fun D _ ↦ measurable_stableExitTime d α D,
    fun D hD x ↦ stableExitTime_ae_eq_trueExitTime hα0 hα2 hD x,
    fun D hD hbdd x ↦ stableExitTime_lt_top_ae hd hα0 hα2 hD hbdd x,
    fun D hD B hB hBD t ht x ↦
      stablePathMeasure_killed_transition_law hα0 hα2 ht hD hB hBD x,
    fun D hD U hU_open _ hU_cl hU_sub hU_union t ht x ↦
      tendsto_survivalProb_exhaustion_and_skeleton hα0 hα2 hD U hU_open hU_cl hU_sub hU_union ht x⟩
  · obtain ⟨M, hM, hle⟩ := exists_isotropicStableKernel_le (d := d) hα0 hα2 ht
    exact ⟨M, hM, fun x y ↦ hle t le_rfl x y⟩
  · rcases hα2.eq_or_lt with rfl | hαlt
    · exact Or.inl ⟨rfl, isotropicStableKernel_two d, by simp⟩
    · have hne : α ≠ 2 := hαlt.ne
      refine Or.inr ⟨hαlt,
        fun t ht s ↦ by simp [hne, stableSubDensity_of_nonpos_left α ht s],
        fun t s hs ↦ by simp [hne, stableSubDensity_of_nonpos_right hα0 hαlt t hs],
        fun t ht ↦ ⟨by simpa [hne] using measurable_stableSubDensity α t,
          fun s ↦ by simpa [hne] using stableSubDensity_nonneg α t s,
          by simpa [hne] using integrableOn_stableSubDensity α t,
          by simpa [hne] using setIntegral_stableSubDensity_Ioi hα0 hαlt ht,
          fun u hu ↦ by simpa [hne] using laplace_stableSubDensity hα0 hαlt ht hu,
          fun x y ↦ by simpa [hne] using isotropicStableKernel_of_lt_two (d := d) hαlt ht x y⟩⟩
  · filter_upwards [stablePathEval_zero_ae hα0 hα2 x] with ω h0
    exact ⟨h0, fun t₀ ht₀ ↦ continuousWithinAt_stablePathEval d α ω ht₀⟩

end ExhaustionAndMainTheorem

end

end ProbabilityTheory
