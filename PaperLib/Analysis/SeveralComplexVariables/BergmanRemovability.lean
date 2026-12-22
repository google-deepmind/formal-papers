module

public import PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Removable Singularities for L² Holomorphic Functions and Bergman Kernel Invariance

This module proves $L^2$-removability of isolated points in one complex variable and of complex
hyperplanes in several complex variables, and deduces invariance of the reproducing Bergman kernel
under removing a complex hyperplane or a finite union of complex hyperplanes.

## Main declarations

* `Complex.exists_analyticOnNhd_ball_of_memLp_sdiff_singleton`: one-dimensional $L^2$-removable
  singularity theorem on a punctured open disc `Metric.ball c R \ {c}`.
* `Complex.piLpMeasure_coord_mem_eq_zero`, `Complex.piLpMeasure_hyperplane_eq_zero`: nullity of
  coordinate preimages and complex hyperplanes under `Complex.piLpMeasure`.
* `Complex.exists_differentiableOn_piLp_of_memLp_sdiff_hyperplane`: $L^2$-removability of a
  complex hyperplane `{z | z j = c}` for holomorphic functions on an open set in `PiLp 2`.
* `Complex.bergmanKernel_sdiff_hyperplane`, `Complex.bergmanKernel_sdiff_iUnion_hyperplanes`:
  invariance of `Complex.bergmanKernel` on `PiLp 2` when removing a complex hyperplane or a finite
  union of complex hyperplanes.
* `Complex.exists_analyticOnNhd_unitBall_const_witness`,
  `Complex.bergmanKernel_sdiff_hyperplane_unitBall_witness`,
  `Complex.inv_differentiableOn_punctured_unitBall_not_memLp`: positive and sharpness witnesses
  on the punctured unit disc and unit ball.

## References

* Rasha Almughrabi, *Bergman Kernels of Two Dimensional Monomial Polyhedra*, arXiv:2303.14268
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Topology

namespace Complex

/-! ### One-dimensional L² removability on punctured discs -/

private lemma norm_mul_le_of_ball_memLp {c : ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball c R \ {c})) {s : Set ℂ} (hs : s ⊆ ball c R \ {c})
    (hm : MemLp f 2 (volume.restrict s)) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hcb : closedBall z r ⊆ s) :
    r * ‖f z‖ ≤ (Real.sqrt Real.pi)⁻¹ * (eLpNorm f 2 (volume.restrict s)).toReal := by
  have hcb_diff : closedBall z r ⊆ ball c R \ {c} := hcb.trans hs
  have hmean := integral_ball_eq_measureReal_smul (volume : Measure ℂ) hf hcb_diff
  have hvol : volume (ball z r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (sq_nonneg r), NNReal.coe_real_pi]
  have hvol_real : volume.real (ball z r) = r ^ 2 * Real.pi := by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]
  have hl1 : (r ^ 2 * Real.pi) * ‖f z‖ ≤ ∫ w in ball z r, ‖f w‖ ∂volume := by
    calc (r ^ 2 * Real.pi) * ‖f z‖
        = ‖volume.real (ball z r) • f z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by rw [hvol_real]; positivity), hvol_real]
      _ = ‖∫ w in ball z r, f w ∂volume‖ := by rw [hmean]
      _ ≤ ∫ w in ball z r, ‖f w‖ ∂volume := norm_integral_le_integral_norm _
  have hle : volume.restrict (ball z r) ≤ volume.restrict s :=
    Measure.restrict_mono (ball_subset_closedBall.trans hcb) le_rfl
  have hfm : AEStronglyMeasurable f (volume.restrict (ball z r)) :=
    hm.aestronglyMeasurable.mono_measure hle
  have hbound := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two hfm
  have hpow : ((volume.restrict (ball z r)) univ) ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
      ENNReal.ofReal (r * Real.sqrt Real.pi) := by
    have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hexp, Measure.restrict_apply MeasurableSet.univ, univ_inter, hvol,
      ENNReal.ofReal_rpow_of_pos (by positivity)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [hpow] at hbound
  have htwo_le : eLpNorm f 2 (volume.restrict (ball z r)) ≤ eLpNorm f 2 (volume.restrict s) :=
    eLpNorm_mono_measure f hle
  have htwo_ne_top : eLpNorm f 2 (volume.restrict s) ≠ ⊤ := hm.eLpNorm_ne_top
  have hone := ENNReal.toReal_mono (ENNReal.mul_ne_top htwo_ne_top ENNReal.ofReal_ne_top)
    (hbound.trans (mul_le_mul_of_nonneg_right htwo_le (by positivity)))
  have he1 : (eLpNorm f 1 (volume.restrict (ball z r))).toReal =
      ∫ w in ball z r, ‖f w‖ ∂volume :=
    (eLpNorm_one_eq_lintegral_eNorm hfm).symm ▸ (integral_norm_eq_lintegral_eNorm hfm).symm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), he1] at hone
  have hmul : (r * Real.pi) * (r * ‖f z‖) ≤
      (r * Real.pi) * ((Real.sqrt Real.pi)⁻¹ * (eLpNorm f 2 (volume.restrict s)).toReal) := by
    calc (r * Real.pi) * (r * ‖f z‖) = (r ^ 2 * Real.pi) * ‖f z‖ := by ring
      _ ≤ ∫ w in ball z r, ‖f w‖ ∂volume := hl1
      _ ≤ (eLpNorm f 2 (volume.restrict s)).toReal * (r * Real.sqrt Real.pi) := hone
      _ = (r * Real.pi) * ((Real.sqrt Real.pi)⁻¹ * (eLpNorm f 2 (volume.restrict s)).toReal) := by
          have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          calc (eLpNorm f 2 (volume.restrict s)).toReal * (r * Real.sqrt Real.pi)
              = (r * (Real.sqrt Real.pi * Real.sqrt Real.pi)) *
                  ((Real.sqrt Real.pi)⁻¹ * (eLpNorm f 2 (volume.restrict s)).toReal) := by
                field_simp [hsq]
            _ = (r * Real.pi) * ((Real.sqrt Real.pi)⁻¹ *
                  (eLpNorm f 2 (volume.restrict s)).toReal) := by
                rw [Real.mul_self_sqrt Real.pi_pos.le]
  exact le_of_mul_le_mul_left hmul (mul_pos hr Real.pi_pos)

private lemma eLpNorm_toReal_sq_eq_setIntegral {s : Set ℂ} {f : ℂ → ℂ}
    (hm : MemLp f 2 (volume.restrict s)) :
    (eLpNorm f 2 (volume.restrict s)).toReal ^ 2 = ∫ w in s, ‖f w‖ ^ 2 ∂volume := by
  rw [← Lp.norm_toLp f hm, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner _ _)]
  exact integral_congr_ae (hm.coeFn_toLp.mono fun w hw ↦ by
    dsimp only; rw [hw, ← norm_sq_eq_re_inner (𝕜 := ℂ)])

private lemma tendsto_sub_mul_punctured_nhds {c : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball c R \ {c}))
    (hm : MemLp f 2 (volume.restrict (ball c R \ {c}))) :
    Tendsto (fun z ↦ (z - c) * f z) (𝓝[≠] c) (𝓝 0) := by
  let s : ℕ → Set ℂ := fun n ↦ ball c (R / (n + 1 : ℝ)) \ {c}
  have hs_anti : Antitone s := fun m n hmn ↦ sdiff_subset_sdiff_left (ball_subset_ball (by
    gcongr))
  have hs_meas : ∀ n, MeasurableSet (s n) := fun _ ↦
    measurableSet_ball.diff (measurableSet_singleton c)
  have hs0 : s 0 = ball c R \ {c} := by simp [s]
  have hint0 : IntegrableOn (fun w ↦ ‖f w‖ ^ 2) (s 0) volume := by
    rw [hs0]; exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hs_inter : ⋂ n, s n = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
    rw [mem_iInter] at hw
    have hpos : 0 < dist w c := dist_pos.mpr (hw 0).2
    obtain ⟨N, hN⟩ := exists_nat_gt (R / dist w c)
    have hwN : dist w c < R / (N + 1 : ℝ) := (hw N).1
    have hlt : R / dist w c < (N + 1 : ℝ) := hN.trans (by linarith)
    have hgt : R / (N + 1 : ℝ) < dist w c := (div_lt_comm₀ hpos (by positivity)).mp hlt
    linarith
  have htend := tendsto_setIntegral_of_antitone hs_meas hs_anti ⟨0, hint0⟩
  rw [hs_inter, setIntegral_empty] at htend
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  let η : ℝ := (ε * Real.sqrt Real.pi / 2) ^ 2
  have hη : 0 < η := sq_pos_of_pos (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend η hη
  have hNN := hN N le_rfl
  refine ⟨R / (2 * (N + 1 : ℝ)), by positivity, fun z hz_ne hz_dist ↦ ?_⟩
  have hne : z ≠ c := hz_ne
  let r : ℝ := ‖z - c‖ / 2
  have hr : 0 < r := half_pos (norm_sub_pos_iff.mpr hne)
  have hcb : closedBall z r ⊆ s N := fun w hw ↦ by
    refine ⟨?_, fun hwc ↦ ?_⟩
    · rw [mem_ball]
      have h1 : dist w z ≤ r := mem_closedBall.mp hw
      have h2 : dist z c < R / (2 * (N + 1 : ℝ)) := hz_dist
      calc dist w c ≤ dist w z + dist z c := dist_triangle w z c
        _ ≤ ‖z - c‖ / 2 + dist z c := add_le_add h1 le_rfl
        _ = (3 / 2 : ℝ) * dist z c := by rw [dist_eq_norm]; ring
        _ < (3 / 2 : ℝ) * (R / (2 * (N + 1 : ℝ))) := by gcongr
        _ = (3 / 4 : ℝ) * (R / (N + 1 : ℝ)) := by
          have hposN : (N : ℝ) + 1 ≠ 0 := by positivity
          field_simp; norm_num
        _ < R / (N + 1 : ℝ) := by
          have hposN : 0 < R / (N + 1 : ℝ) := by positivity
          linarith
    · rw [hwc] at hw
      have h1 : dist c z ≤ r := mem_closedBall.mp hw
      rw [dist_comm, dist_eq_norm] at h1
      dsimp only [r] at h1
      linarith [norm_sub_pos_iff.mpr hne]
  have hmN : MemLp f 2 (volume.restrict (s N)) :=
    hm.mono_measure (Measure.restrict_mono (hs0 ▸ hs_anti (Nat.zero_le N)) le_rfl)
  have hbound := norm_mul_le_of_ball_memLp hf (hs0 ▸ hs_anti (Nat.zero_le N)) hmN hr hcb
  have hsq_lt :
      (eLpNorm f 2 (volume.restrict (s N))).toReal ^ 2 < (ε * Real.sqrt Real.pi / 2) ^ 2 := by
    rw [eLpNorm_toReal_sq_eq_setIntegral hmN]
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (hs_meas N) fun _ _ ↦
      sq_nonneg _)] using hNN
  have hnorm_lt : (eLpNorm f 2 (volume.restrict (s N))).toReal < ε * Real.sqrt Real.pi / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hprod_lt : r * ‖f z‖ < ε / 2 := by
    calc r * ‖f z‖
        ≤ (Real.sqrt Real.pi)⁻¹ * (eLpNorm f 2 (volume.restrict (s N))).toReal := hbound
      _ < (Real.sqrt Real.pi)⁻¹ * (ε * Real.sqrt Real.pi / 2) :=
          mul_lt_mul_of_pos_left hnorm_lt (inv_pos.mpr hsqrt_pos)
      _ = ε / 2 := by
          field_simp [hsqrt_pos.ne']
  rw [dist_zero_right, norm_mul]
  calc ‖z - c‖ * ‖f z‖ = 2 * (r * ‖f z‖) := by dsimp only [r]; ring
    _ < 2 * (ε / 2) := by linarith
    _ = ε := by ring

/-- **One-dimensional $L^2$-removable singularity theorem**: a holomorphic function `f : ℂ → ℂ`
on a punctured open disc `Metric.ball c R \ {c}` that belongs to `L²(volume.restrict (ball c R \
{c}))` extends to a complex-analytic function `F` on `Metric.ball c R`. -/
theorem exists_analyticOnNhd_ball_of_memLp_sdiff_singleton {c : ℂ} {R : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball c R \ {c}))
    (hm : MemLp f 2 (volume.restrict (ball c R \ {c}))) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball c R) ∧ EqOn F f (ball c R \ {c}) := by
  let g : ℂ → ℂ := Function.update (fun z ↦ (z - c) * f z) c 0
  have hgc : g c = 0 := Function.update_self c 0 _
  have hg_tend : Tendsto g (𝓝[≠] c) (𝓝 (g c)) := by
    rw [hgc]
    refine (tendsto_sub_mul_punctured_nhds hR hf hm).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (Function.update_of_ne hz 0 (fun z ↦ (z - c) * f z)).symm
  have hg_cont : ContinuousAt g c := continuousWithinAt_compl_self.mp hg_tend
  have hg_diff : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ g z := by
    have hmem : ball c R \ {c} ∈ 𝓝[≠] c :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨ball c R, ball_mem_nhds c hR, Subset.rfl⟩
    have hopen : IsOpen (ball c R \ {c}) := isOpen_ball.sdiff isClosed_singleton
    have hmul_diff : DifferentiableOn ℂ (fun z ↦ (z - c) * f z) (ball c R \ {c}) :=
      (differentiableOn_id.sub_const c).mul hf
    filter_upwards [hmem] with z hz
    have hcongr : g =ᶠ[𝓝 z] fun w ↦ (w - c) * f w := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact Function.update_of_ne hw.2 _ _
    exact (hmul_diff.differentiableAt (hopen.mem_nhds hz)).congr_of_eventuallyEq hcongr
  have hg_anal : AnalyticAt ℂ g c :=
    analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hg_diff hg_cont
  have hd_anal : AnalyticAt ℂ (dslope g c) c := hg_anal.dslope c
  let F : ℂ → ℂ := Function.update f c (dslope g c c)
  have hF_eq : EqOn F f (ball c R \ {c}) := fun _ hz ↦ Function.update_of_ne hz.2 _ _
  refine ⟨F, fun z hz ↦ ?_, hF_eq⟩
  rcases eq_or_ne z c with hzc | hzc
  · rw [hzc]
    refine hd_anal.congr ?_
    filter_upwards with w
    rcases eq_or_ne w c with hwc | hwc
    · rw [hwc]; exact (Function.update_self c _ f).symm
    · have hFw : F w = f w := Function.update_of_ne hwc _ f
      have hgw : g w = (w - c) * f w := Function.update_of_ne hwc 0 (fun z ↦ (z - c) * f z)
      rw [dslope_of_ne g hwc, slope_def_module, hFw, hgw, hgc, sub_zero, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hwc), one_mul]
  · have hopen : IsOpen (ball c R \ {c}) := isOpen_ball.sdiff isClosed_singleton
    have hF_diff : DifferentiableOn ℂ F (ball c R \ {c}) := hf.congr hF_eq
    exact (hF_diff.analyticOnNhd hopen) z ⟨hz, hzc⟩

/-! ### Measure-zero coordinate hyperplanes in `PiLp 2` -/

/-- For a finite family of `SigmaFinite` measures `μ`, any coordinate preimage `{z | z j ∈ s}`
over a `μ j`-null set `s` has zero `Complex.piLpMeasure μ`-measure. -/
theorem piLpMeasure_coord_mem_eq_zero {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, SigmaFinite (μ i)]
    (j : ι) {s : Set (E j)} (hs : μ j s = 0) :
    piLpMeasure μ {z : PiLp 2 E | z j ∈ s} = 0 := by
  classical
  rw [piLpMeasure_def]
  change (Measure.pi μ).map (MeasurableEquiv.toLp 2 (∀ i, E i)) {z : PiLp 2 E | z j ∈ s} = 0
  rw [(MeasurableEquiv.toLp 2 (∀ i, E i)).map_apply]
  have hpre : (MeasurableEquiv.toLp 2 (∀ i, E i)) ⁻¹' {z : PiLp 2 E | z j ∈ s} =
      Set.univ.pi (fun i ↦ if h : i = j then h ▸ s else Set.univ) := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, MeasurableEquiv.toLp_apply, mem_univ_pi]
    constructor
    · intro hx i
      by_cases h : i = j
      · subst h; simpa using hx
      · simp [h]
    · intro hx
      simpa using hx j
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hs])

/-- Every complex coordinate hyperplane `{z : PiLp 2 (fun _ : Fin n ↦ ℂ) | z j = c}` has zero
measure under `Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))`. -/
theorem piLpMeasure_hyperplane_eq_zero {n : ℕ} (j : Fin n) (c : ℂ) :
    piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))
      {z : PiLp 2 (fun _ : Fin n ↦ ℂ) | z j = c} = 0 := by
  simpa using piLpMeasure_coord_mem_eq_zero (fun _ : Fin n ↦ (volume : Measure ℂ)) j
    (measure_singleton c)

/-! ### Multivariate L² hyperplane removability on `PiLp 2` -/

private noncomputable def circleCauchySlice {W : Type*} (c : ℂ) (r : ℝ)
    (g : ℂ × W → ℂ) (p : ℂ × W) : ℂ :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ in C(c, r), (ζ - p.1)⁻¹ • g (ζ, p.2)

private lemma exists_differentiableOn_prod_of_memLp_sdiff {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace W] [BorelSpace W] {ν : Measure W} [SigmaFinite ν] [ν.IsOpenPosMeasure]
    (c : ℂ) {V : Set (ℂ × W)} (hV : IsOpen V) {g : ℂ × W → ℂ}
    (hg : DifferentiableOn ℂ g (V \ {p : ℂ × W | p.1 = c}))
    (hgm : MemLp g 2 ((volume.prod ν).restrict (V \ {p : ℂ × W | p.1 = c}))) :
    ∃ G : ℂ × W → ℂ, DifferentiableOn ℂ G V ∧ EqOn G g (V \ {p : ℂ × W | p.1 = c}) := by
  classical
  have hH_closed : IsClosed {p : ℂ × W | p.1 = c} :=
    isClosed_singleton.preimage continuous_fst
  have hVH_open : IsOpen (V \ {p : ℂ × W | p.1 = c}) := hV.sdiff hH_closed
  have hga : AnalyticOnNhd ℂ g (V \ {p : ℂ × W | p.1 = c}) :=
    hg.analyticOnNhd_of_finiteDimensional hVH_open
  have hlocal : ∀ p₀ ∈ V, ∃ B : Set (ℂ × W), IsOpen B ∧ p₀ ∈ B ∧ B ⊆ V ∧
      ∃ G₀ : ℂ × W → ℂ, DifferentiableOn ℂ G₀ B ∧ EqOn G₀ g (B \ {p | p.1 = c}) := by
    intro p₀ hp₀
    rcases eq_or_ne p₀.1 c with hp₀c | hp₀ne
    · obtain ⟨R, hR, hRball⟩ := Metric.isOpen_iff.mp hV p₀ hp₀
      have hprod_sub : ball c R ×ˢ ball p₀.2 R ⊆ V := by
        rintro ⟨w, y⟩ ⟨hw, hy⟩
        apply hRball
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hp₀c ▸ hw, hy⟩
      let r : ℝ := R / 2
      have hr : 0 < r := half_pos hR
      have hrR : r < R := half_lt_self hR
      let B : Set (ℂ × W) := ball c r ×ˢ ball p₀.2 R
      have hB_open : IsOpen B := isOpen_ball.prod isOpen_ball
      have hp₀B : p₀ ∈ B := by
        refine ⟨?_, mem_ball_self hR⟩
        rw [hp₀c]; exact mem_ball_self hr
      have hB_sub : B ⊆ V := (Set.prod_mono (ball_subset_ball hrR.le) Subset.rfl).trans hprod_sub
      let G₀ : ℂ × W → ℂ := circleCauchySlice c r g
      have hG₀_anal : AnalyticOnNhd ℂ G₀ B := by
        have hint : AnalyticOnNhd ℂ
            (fun p : ℂ × W ↦ ∮ ζ in C(c, r), (ζ - p.1)⁻¹ • g (ζ, p.2)) B :=
          TauCeti.analyticOnNhd_circleIntegral
            (f := fun q : (ℂ × W) × ℂ ↦ (q.2 - q.1.1)⁻¹ • g (q.2, q.1.2))
            (s := B) (c := c) (R := r) fun q ⟨hqB, hqsp⟩ ↦ by
              rw [abs_of_pos hr] at hqsp
              have hqsp_norm : ‖q.2 - c‖ = r := mem_sphere_iff_norm.mp hqsp
              have hne : q.2 - q.1.1 ≠ 0 := sub_ne_zero.mpr fun heq ↦
                (heq ▸ mem_ball_iff_norm.mp hqB.1).ne hqsp_norm
              have hq_in : (q.2, q.1.2) ∈ V \ {p : ℂ × W | p.1 = c} := by
                refine ⟨hprod_sub ⟨mem_ball_iff_norm.mpr (hqsp_norm ▸ hrR), hqB.2⟩, fun hqc ↦ ?_⟩
                change q.2 = c at hqc
                rw [hqc, sub_self, norm_zero] at hqsp_norm
                exact hr.ne hqsp_norm
              refine ((analyticAt_snd.sub (analyticAt_fst.comp analyticAt_fst)).inv hne).smul ?_
              exact (hga (q.2, q.1.2) hq_in).comp_of_eq
                (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst)) rfl
        exact analyticOnNhd_const.smul hint
      have hsub_prod : (ball c R \ {c}) ×ˢ ball p₀.2 R ⊆ V \ {p : ℂ × W | p.1 = c} := by
        rintro ⟨w, y⟩ ⟨⟨hwR, hwc⟩, hy⟩
        exact ⟨hprod_sub ⟨hwR, hy⟩, hwc⟩
      have hgm_prod : MemLp g 2
          ((volume.restrict (ball c R \ {c})).prod (ν.restrict (ball p₀.2 R))) := by
        rw [Measure.prod_restrict]
        exact hgm.mono_measure (Measure.restrict_mono hsub_prod le_rfl)
      have hsq_int : Integrable (fun q : ℂ × W ↦ ‖g q‖ ^ 2)
          ((volume.restrict (ball c R \ {c})).prod (ν.restrict (ball p₀.2 R))) :=
        (memLp_two_iff_integrable_sq_norm hgm_prod.aestronglyMeasurable).mp hgm_prod
      have hae_y : ∀ᵐ y ∂(ν.restrict (ball p₀.2 R)),
          Integrable (fun w : ℂ ↦ ‖g (w, y)‖ ^ 2) (volume.restrict (ball c R \ {c})) :=
        hsq_int.prod_left_ae
      have hG₀_eq : EqOn G₀ g (B \ {p : ℂ × W | p.1 = c}) := by
        rintro ⟨w₀, y₀⟩ ⟨⟨hw₀, hy₀⟩, hw₀c⟩
        have hslice_ae :
            (fun y ↦ G₀ (w₀, y)) =ᵐ[ν.restrict (ball p₀.2 R)] (fun y ↦ g (w₀, y)) := by
          filter_upwards [ae_restrict_mem measurableSet_ball, hae_y] with y hyB hyint
          have hslice_diff : DifferentiableOn ℂ (fun w ↦ g (w, y)) (ball c R \ {c}) := by
            intro w hw
            exact (hg.differentiableAt (hVH_open.mem_nhds (hsub_prod ⟨hw, hyB⟩))).comp w
              (differentiableAt_id.prodMk (differentiableAt_const y)) |>.differentiableWithinAt
          have hslice_mem : MemLp (fun w ↦ g (w, y)) 2 (volume.restrict (ball c R \ {c})) :=
            (memLp_two_iff_integrable_sq_norm
              (hslice_diff.continuousOn.aestronglyMeasurable
                (measurableSet_ball.diff (measurableSet_singleton c)))).mpr hyint
          obtain ⟨F_y, hFy_anal, hFy_eq⟩ :=
            exists_analyticOnNhd_ball_of_memLp_sdiff_singleton hR hslice_diff hslice_mem
          have hcauchy : (2 * Real.pi * I : ℂ)⁻¹ •
              ∮ ζ in C(c, r), (ζ - w₀)⁻¹ • F_y ζ = F_y w₀ := by
            have hcauchy0 := (hFy_anal.differentiableOn.mono
              (closedBall_subset_ball hrR)).circleIntegral_sub_inv_smul hw₀
            rw [hcauchy0, inv_smul_smul₀ two_pi_I_ne_zero]
          have hint_eq : (∮ ζ in C(c, r), (ζ - w₀)⁻¹ • g (ζ, y)) =
              ∮ ζ in C(c, r), (ζ - w₀)⁻¹ • F_y ζ := by
            refine circleIntegral.integral_congr hr.le fun ζ hζ ↦ ?_
            have hζ_mem : ζ ∈ ball c R \ {c} := ⟨sphere_subset_ball hrR hζ, fun hζc ↦ by
              rw [mem_sphere_iff_norm, hζc, sub_self, norm_zero] at hζ; exact hr.ne hζ⟩
            rw [hFy_eq hζ_mem]
          dsimp only [G₀, circleCauchySlice]
          rw [hint_eq, hcauchy, hFy_eq ⟨ball_subset_ball hrR.le hw₀, hw₀c⟩]
        have hcont₁ : ContinuousOn (fun y ↦ G₀ (w₀, y)) (ball p₀.2 R) :=
          hG₀_anal.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun y hy ↦ ⟨hw₀, hy⟩
        have hcont₂ : ContinuousOn (fun y ↦ g (w₀, y)) (ball p₀.2 R) :=
          hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun y hy ↦ hsub_prod ⟨⟨ball_subset_ball hrR.le hw₀, hw₀c⟩, hy⟩
        exact Measure.eqOn_open_of_ae_eq hslice_ae isOpen_ball hcont₁ hcont₂ hy₀
      exact ⟨B, hB_open, hp₀B, hB_sub, G₀, hG₀_anal.differentiableOn, hG₀_eq⟩
    · refine ⟨V \ {p | p.1 = c}, hVH_open, ⟨hp₀, hp₀ne⟩, sdiff_subset, g, hg, ?_⟩
      intro _ _; rfl
  choose B hB_open hp₀B hBV G₀ hG₀_diff hG₀_eq using hlocal
  let G : ℂ × W → ℂ := fun p ↦ if hp : p ∈ V then G₀ p hp p else g p
  have hG_at : ∀ {q : ℂ × W} (hqV : q ∈ V), G q = G₀ q hqV q := fun hqV ↦ by
    dsimp only [G]; split_ifs; rfl
  refine ⟨G, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hGp_eq : EqOn G (G₀ p hp) (B p hp) := by
      intro q hq
      have hqV : q ∈ V := hBV p hp hq
      rw [hG_at hqV]
      rcases eq_or_ne q.1 c with hqc | hqne
      · have hopen_int : IsOpen (B p hp ∩ B q hqV) := (hB_open p hp).inter (hB_open q hqV)
        have hq_int : q ∈ B p hp ∩ B q hqV := ⟨hq, hp₀B q hqV⟩
        obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp hopen_int q hq_int
        let u : ℕ → ℂ × W := fun k ↦ (q.1 + (δ / (k + 2 : ℝ) : ℝ), q.2)
        have hu_mem : ∀ k, u k ∈ (B p hp ∩ B q hqV) \ {x : ℂ × W | x.1 = c} := fun k ↦ by
          refine ⟨hδball ?_, ?_⟩
          · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            refine ⟨?_, by simp [u, hδ]⟩
            dsimp only [u]
            rw [dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by positivity)]
            exact div_lt_self hδ (by linarith)
          · rw [mem_ofPred_eq]; dsimp only [u]
            intro hmem
            rw [hqc, add_eq_left, Complex.ofReal_eq_zero] at hmem
            have hpos : (0 : ℝ) < δ / (k + 2 : ℝ) := by positivity
            linarith
        have hu_lim : Tendsto u atTop (𝓝 q) := by
          have h1 : Tendsto (fun k : ℕ ↦ q.1 + (δ / (k + 2 : ℝ) : ℝ)) atTop (𝓝 q.1) := by
            have h0 : Tendsto (fun k : ℕ ↦ ((δ / (k + 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) :=
              Complex.continuous_ofReal.continuousAt.tendsto.comp
                (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add
                  tendsto_const_nhds))
            simpa using tendsto_const_nhds.add h0
          exact h1.prodMk_nhds tendsto_const_nhds
        have hc1 : ContinuousAt (G₀ q hqV) q :=
          ((hG₀_diff q hqV).continuousOn.continuousAt ((hB_open q hqV).mem_nhds (hp₀B q hqV)))
        have hc2 : ContinuousAt (G₀ p hp) q :=
          ((hG₀_diff p hp).continuousOn.continuousAt ((hB_open p hp).mem_nhds hq))
        refine tendsto_nhds_unique (hc1.tendsto.comp hu_lim) ?_
        refine (hc2.tendsto.comp hu_lim).congr fun k ↦ ?_
        have hk := hu_mem k
        dsimp only [Function.comp_apply]
        rw [hG₀_eq p hp ⟨hk.1.1, hk.2⟩, hG₀_eq q hqV ⟨hk.1.2, hk.2⟩]
      · rw [hG₀_eq q hqV ⟨hp₀B q hqV, hqne⟩, hG₀_eq p hp ⟨hq, hqne⟩]
    exact (((hG₀_diff p hp).congr hGp_eq).differentiableAt
      ((hB_open p hp).mem_nhds (hp₀B p hp))).differentiableWithinAt
  · rw [hG_at hp.1]
    exact hG₀_eq p hp.1 ⟨hp₀B p hp.1, hp.2⟩

/-- **$L^2$-removability of complex hyperplanes in `PiLp 2`**: a holomorphic function on
`U \ {z | z j = c}` for open `U ⊆ PiLp 2 (fun _ : Fin n ↦ ℂ)` that belongs to
`L²((piLpMeasure _).restrict (U \ {z | z j = c}))` extends to a holomorphic function on `U`. -/
theorem exists_differentiableOn_piLp_of_memLp_sdiff_hyperplane {n : ℕ} (j : Fin n) (c : ℂ)
    {U : Set (PiLp 2 (fun _ : Fin n ↦ ℂ))} (hU : IsOpen U)
    {f : PiLp 2 (fun _ : Fin n ↦ ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (U \ {z | z j = c}))
    (hm : MemLp f 2 ((piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict
      (U \ {z | z j = c}))) :
    ∃ F : PiLp 2 (fun _ : Fin n ↦ ℂ) → ℂ,
      DifferentiableOn ℂ F U ∧ EqOn F f (U \ {z | z j = c}) := by
  rcases n with _ | m
  · exact Fin.elim0 j
  · let eLin : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] ℂ × (Fin m → ℂ) :=
      { toFun := fun x ↦ (x j, fun k ↦ x (j.succAbove k))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun p ↦ j.insertNth p.1 p.2
        left_inv := (Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ ℂ) j).right_inv
        right_inv := (Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ ℂ) j).left_inv }
    let eFin : (Fin (m + 1) → ℂ) ≃L[ℂ] ℂ × (Fin m → ℂ) := eLin.toContinuousLinearEquiv
    let L : PiLp 2 (fun _ : Fin (m + 1) ↦ ℂ) ≃L[ℂ] ℂ × (Fin m → ℂ) :=
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (m + 1) ↦ ℂ)).trans eFin
    let μ := piLpMeasure (fun _ : Fin (m + 1) ↦ (volume : Measure ℂ))
    let ν : Measure (ℂ × (Fin m → ℂ)) :=
      (volume : Measure ℂ).prod (volume : Measure (Fin m → ℂ))
    have hmp : MeasurePreserving L μ ν := by
      have hvol : (volume : Measure (Fin m → ℂ)) = Measure.pi (fun _ ↦ (volume : Measure ℂ)) :=
        volume_pi
      have hfromLp : MeasurePreserving (MeasurableEquiv.toLp 2 (∀ _ : Fin (m + 1), ℂ)).symm μ
          (Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure ℂ))) :=
        MeasurePreserving.symm (MeasurableEquiv.toLp 2 (∀ _ : Fin (m + 1), ℂ))
          ⟨WithLp.measurable_toLp 2 _, (piLpMeasure_def _).symm⟩
      have hpi := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℂ)) j
      have hL_eq : (L : PiLp 2 (fun _ : Fin (m + 1) ↦ ℂ) → ℂ × (Fin m → ℂ)) =
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) j ∘
            (MeasurableEquiv.toLp 2 (∀ _ : Fin (m + 1), ℂ)).symm := rfl
      dsimp only [ν]
      rw [hL_eq, hvol]
      exact hpi.comp hfromLp
    let V : Set (ℂ × (Fin m → ℂ)) := L.symm ⁻¹' U
    have hV_open : IsOpen V := hU.preimage L.symm.continuous
    let g : ℂ × (Fin m → ℂ) → ℂ := f ∘ L.symm
    have hL_pre : L.symm ⁻¹' (U \ {z | z j = c}) = V \ {p : ℂ × (Fin m → ℂ) | p.1 = c} := by
      ext p
      have hp1 : (L.symm p) j = p.1 :=
        Fin.insertNth_apply_same (α := fun _ ↦ ℂ) j p.1 p.2
      simp [V, hp1]
    have hg_diff : DifferentiableOn ℂ g (V \ {p : ℂ × (Fin m → ℂ) | p.1 = c}) := by
      refine hf.comp L.symm.differentiable.differentiableOn fun p hp ↦ ?_
      rw [← hL_pre] at hp
      exact hp
    have hmp_res : MeasurePreserving L.symm
        (ν.restrict (V \ {p : ℂ × (Fin m → ℂ) | p.1 = c}))
        (μ.restrict (U \ {z | z j = c})) := by
      have hL_pre' : (L.symm : ℂ × (Fin m → ℂ) → PiLp 2 (fun _ : Fin (m + 1) ↦ ℂ)) ⁻¹'
          (U \ {z | z j = c}) = V \ {p : ℂ × (Fin m → ℂ) | p.1 = c} := hL_pre
      have hsymm_mp : MeasurePreserving
          (L.symm.toHomeomorph.toMeasurableEquiv :
            (ℂ × (Fin m → ℂ)) ≃ᵐ PiLp 2 (fun _ : Fin (m + 1) ↦ ℂ)) ν μ := by
        have hme : (L.symm.toHomeomorph.toMeasurableEquiv :
            (ℂ × (Fin m → ℂ)) ≃ᵐ PiLp 2 (fun _ : Fin (m + 1) ↦ ℂ)) =
            L.toHomeomorph.toMeasurableEquiv.symm := rfl
        rw [hme]
        exact (MeasurePreserving.symm L.toHomeomorph.toMeasurableEquiv hmp)
      refine ⟨L.symm.continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
      rw [Measure.map_apply L.symm.continuous.measurable hs,
        Measure.restrict_apply (L.symm.continuous.measurable hs),
        Measure.restrict_apply hs, ← hL_pre', ← preimage_inter]
      exact hsymm_mp.measure_preimage (hs.inter (hU.sdiff (isClosed_singleton.preimage
        (PiLp.continuous_apply 2 _ j))).measurableSet).nullMeasurableSet
    have hgm : MemLp g 2 (ν.restrict (V \ {p : ℂ × (Fin m → ℂ) | p.1 = c})) :=
      hm.comp_measurePreserving hmp_res
    obtain ⟨G, hGd, hGeq⟩ := exists_differentiableOn_prod_of_memLp_sdiff c hV_open hg_diff hgm
    refine ⟨G ∘ L, hGd.comp L.differentiable.differentiableOn fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp [V, hz]
    · have hLz : L z ∈ V \ {p : ℂ × (Fin m → ℂ) | p.1 = c} := by
        simpa [← hL_pre] using hz
      simpa [g] using hGeq hLz

/-! ### Invariance of the Bergman kernel under hyperplane removal -/

/-- Removing a complex coordinate hyperplane `{x | x j = c}` from an open set `U ⊆ PiLp 2`
leaves `Complex.bergmanKernel` unchanged on `U \ {x | x j = c}`. -/
theorem bergmanKernel_sdiff_hyperplane {n : ℕ}
    {U : Set (PiLp 2 (fun _ : Fin n ↦ ℂ))} (hU : IsOpen U) (j : Fin n) (c : ℂ)
    {z w : PiLp 2 (fun _ : Fin n ↦ ℂ)}
    (hz : z ∈ U \ {x | x j = c}) (hw : w ∈ U \ {x | x j = c}) :
    bergmanKernel (piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ)))
        (U \ {x | x j = c}) z w =
      bergmanKernel (piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) U z w := by
  let μ := piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))
  let H : Set (PiLp 2 (fun _ : Fin n ↦ ℂ)) := {x | x j = c}
  have hH_closed : IsClosed H := isClosed_singleton.preimage (PiLp.continuous_apply 2 _ j)
  have hV_open : IsOpen (U \ H) := hU.sdiff hH_closed
  have hH_null : μ H = 0 := piLpMeasure_hyperplane_eq_zero j c
  have hUV_ae : (U \ H : Set (PiLp 2 (fun _ : Fin n ↦ ℂ))) =ᵐ[μ] U :=
    ae_eq_set.mpr ⟨measure_mono_null (fun _ hx ↦ (hx.2 hx.1.1).elim) hH_null,
      measure_mono_null (fun _ hx ↦ Classical.not_not.mp fun hxH ↦ hx.2 ⟨hx.1, hxH⟩) hH_null⟩
  have hres_eq : μ.restrict (U \ H) = μ.restrict U := Measure.restrict_congr_set hUV_ae
  let g : PiLp 2 (fun _ : Fin n ↦ ℂ) → ℂ := fun x ↦ bergmanKernel μ U x w
  have hg_diff : DifferentiableOn ℂ g (U \ H) :=
    (differentiableOn_bergmanKernel_left (μ := μ) hU hw.1).mono sdiff_subset
  have hg_mem : MemLp g 2 (μ.restrict (U \ H)) :=
    (memLp_bergmanKernel_left (μ := μ) hU hw.1).mono_measure (hres_eq ▸ le_rfl)
  refine eq_bergmanKernel_of_reproducing hV_open hw hg_diff hg_mem (fun f hf hm ↦ ?_) z hz
  obtain ⟨F, hFd, hFeq⟩ := exists_differentiableOn_piLp_of_memLp_sdiff_hyperplane j c hU hf hm
  have hFeq_ae : F =ᵐ[μ.restrict (U \ H)] f := by
    filter_upwards [ae_restrict_mem hV_open.measurableSet] with x hx
    exact hFeq hx
  have hFeq_ae_U : F =ᵐ[μ.restrict U] f := hres_eq ▸ hFeq_ae
  have hFm : MemLp F 2 (μ.restrict U) := by
    rw [← hres_eq]
    exact hm.ae_eq hFeq_ae.symm
  have hrep_U := integral_bergmanKernel_mul_eq (μ := μ) hU hw.1 hFd hFm
  have hcongr : (∫ x in U \ H, conj (g x) * f x ∂μ) =
      ∫ x in U, bergmanKernel μ U w x * F x ∂μ := by
    rw [hres_eq]
    refine integral_congr_ae ?_
    filter_upwards [hFeq_ae_U] with x hx
    dsimp only [g]
    rw [← bergmanKernel_conj_symm μ U x w, hx]
  rw [hcongr, hrep_U, hFeq hw]

/-- Removing any finite union of complex coordinate hyperplanes `⋃ k, {x | x (j k) = c k}` from
an open set `U ⊆ PiLp 2` leaves `Complex.bergmanKernel` unchanged on
`U \ ⋃ k, {x | x (j k) = c k}`. -/
theorem bergmanKernel_sdiff_iUnion_hyperplanes {n : ℕ} {ι : Type*} [Finite ι]
    {U : Set (PiLp 2 (fun _ : Fin n ↦ ℂ))} (hU : IsOpen U)
    (j : ι → Fin n) (c : ι → ℂ) {z w : PiLp 2 (fun _ : Fin n ↦ ℂ)}
    (hz : z ∈ U \ ⋃ k, {x | x (j k) = c k}) (hw : w ∈ U \ ⋃ k, {x | x (j k) = c k}) :
    bergmanKernel (piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ)))
        (U \ ⋃ k, {x | x (j k) = c k}) z w =
      bergmanKernel (piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) U z w := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let S : Finset ι → Set (PiLp 2 (fun _ : Fin n ↦ ℂ)) :=
    fun s ↦ ⋃ k ∈ s, {x | x (j k) = c k}
  have hS_univ : S Finset.univ = ⋃ k, {x | x (j k) = c k} := by
    ext x; simp [S]
  have hind : ∀ s : Finset ι,
      IsOpen (U \ S s) ∧
        (z ∈ U \ S s → w ∈ U \ S s →
          bergmanKernel (piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) (U \ S s) z w =
            bergmanKernel (piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) U z w) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : U \ S ∅ = U := by simp [S]
      rw [h0]; exact ⟨hU, fun _ _ ↦ rfl⟩
    | insert a s ha ih =>
      have hstep : U \ S (insert a s) = (U \ S s) \ {x | x (j a) = c a} := by
        ext x
        simp [S, Finset.mem_insert, not_or, and_left_comm, and_comm]
      have hclosed : IsClosed {x : PiLp 2 (fun _ : Fin n ↦ ℂ) | x (j a) = c a} :=
        isClosed_singleton.preimage (PiLp.continuous_apply 2 _ (j a))
      rw [hstep]
      refine ⟨ih.1.sdiff hclosed, fun hza hwa ↦ ?_⟩
      exact (bergmanKernel_sdiff_hyperplane ih.1 (j a) (c a) hza hwa).trans
        (ih.2 hza.1 hwa.1)
  rw [← hS_univ]
  exact (hind Finset.univ).2 (hS_univ ▸ hz) (hS_univ ▸ hw)

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive one-dimensional witness: the constant function `1` on `Metric.ball (0 : ℂ) 1 \ {0}`
is holomorphic and `L²`-integrable and admits a complex-analytic extension to
`Metric.ball 0 1`. -/
theorem exists_analyticOnNhd_unitBall_const_witness :
    DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) (ball (0 : ℂ) 1 \ {0}) ∧
      MemLp (fun _ : ℂ ↦ (1 : ℂ)) 2 (volume.restrict (ball (0 : ℂ) 1 \ {0})) ∧
      ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) ∧
        EqOn F (fun _ : ℂ ↦ (1 : ℂ)) (ball (0 : ℂ) 1 \ {0}) := by
  have hd : DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) (ball (0 : ℂ) 1 \ {0}) :=
    differentiableOn_const 1
  have hm : MemLp (fun _ : ℂ ↦ (1 : ℂ)) 2 (volume.restrict (ball (0 : ℂ) 1 \ {0})) := by
    have hfin : volume (ball (0 : ℂ) 1 \ {0}) < ⊤ :=
      (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1 \ {0})) :=
      ⟨by simpa using hfin⟩
    exact memLp_const 1
  exact ⟨hd, hm, exists_analyticOnNhd_ball_of_memLp_sdiff_singleton zero_lt_one hd hm⟩

/-- Positive multivariate Bergman-kernel witness: on `PiLp 2 (fun _ : Fin 2 ↦ ℂ)`, removing the
hyperplane `{x | x 0 = 0}` from the unit ball `ball 0 1` leaves the diagonal Bergman kernel at
`z₀ = (1/2, 0)` unchanged and strictly positive in real part. -/
theorem bergmanKernel_sdiff_hyperplane_unitBall_witness :
    let μ := piLpMeasure (fun _ : Fin 2 ↦ (volume : Measure ℂ))
    let z₀ : PiLp 2 (fun _ : Fin 2 ↦ ℂ) := WithLp.toLp 2 ![(1 / 2 : ℂ), 0]
    z₀ ∈ ball (0 : PiLp 2 (fun _ : Fin 2 ↦ ℂ)) 1 \ {x | x 0 = 0} ∧
      bergmanKernel μ (ball (0 : PiLp 2 (fun _ : Fin 2 ↦ ℂ)) 1 \ {x | x 0 = 0}) z₀ z₀ =
        bergmanKernel μ (ball (0 : PiLp 2 (fun _ : Fin 2 ↦ ℂ)) 1) z₀ z₀ ∧
      0 < (bergmanKernel μ (ball (0 : PiLp 2 (fun _ : Fin 2 ↦ ℂ)) 1 \ {x | x 0 = 0}) z₀ z₀).re
    := by
  intro μ z₀
  have hz_ball : z₀ ∈ ball (0 : PiLp 2 (fun _ : Fin 2 ↦ ℂ)) 1 := by
    rw [mem_ball_zero_iff, PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin 2, ‖z₀ i‖ ^ 2 = (1 / 4 : ℝ) := by
      simp [z₀, Fin.sum_univ_two]; norm_num
    rw [hsum, Real.sqrt_div (by norm_num), Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hz_ne : z₀ 0 ≠ 0 := by simp [z₀]
  have hz : z₀ ∈ ball (0 : PiLp 2 (fun _ : Fin 2 ↦ ℂ)) 1 \ {x | x 0 = 0} := ⟨hz_ball, hz_ne⟩
  have heq := bergmanKernel_sdiff_hyperplane (n := 2) isOpen_ball 0 0 hz hz
  refine ⟨hz, heq, ?_⟩
  rw [heq]
  exact re_bergmanKernel_self_pos isOpen_ball isBounded_ball hz_ball

/-- Sharpness witness: `z ↦ z⁻¹` is complex differentiable on `Metric.ball (0 : ℂ) 1 \ {0}`,
does not extend analytically to `Metric.ball 0 1`, and is not in
`L²(volume.restrict (Metric.ball 0 1 \ {0}))`. -/
theorem inv_differentiableOn_punctured_unitBall_not_memLp :
    DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) (ball (0 : ℂ) 1 \ {0}) ∧
      (¬ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) ∧
        EqOn F (fun z : ℂ ↦ z⁻¹) (ball (0 : ℂ) 1 \ {0})) ∧
      ¬ MemLp (fun z : ℂ ↦ z⁻¹) 2 (volume.restrict (ball (0 : ℂ) 1 \ {0})) := by
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) (ball (0 : ℂ) 1 \ {0}) :=
    differentiableOn_inv.mono fun _ hz ↦ hz.2
  have hno_ext : ¬ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) ∧
      EqOn F (fun z : ℂ ↦ z⁻¹) (ball (0 : ℂ) 1 \ {0}) := by
    rintro ⟨F, hFa, hFeq⟩
    have hFc : ContinuousAt F 0 :=
      (hFa 0 (mem_ball_self zero_lt_one)).continuousAt
    have hmul : Tendsto (fun z : ℂ ↦ z * F z) (𝓝 0) (𝓝 (0 * F 0)) :=
      continuousAt_id.tendsto.mul hFc.tendsto
    rw [zero_mul] at hmul
    let u : ℕ → ℂ := fun k ↦ ((1 / (k + 2 : ℝ) : ℝ) : ℂ)
    have hu_mem : ∀ k, u k ∈ ball (0 : ℂ) 1 \ {0} := fun k ↦ by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)]
        refine (div_lt_one (by positivity)).mpr ?_
        linarith [Nat.cast_nonneg (α := ℝ) k]
      · dsimp only [u]
        rw [mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    have hu_lim : Tendsto u atTop (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have h1 : Tendsto (fun k ↦ u k * F (u k)) atTop (𝓝 0) := hmul.comp hu_lim
    have h1_const : ∀ k, u k * F (u k) = 1 := fun k ↦ by
      rw [hFeq (hu_mem k), mul_inv_cancel₀ (hu_mem k).2]
    simp_rw [h1_const] at h1
    exact one_ne_zero (tendsto_const_nhds_iff.mp h1)
  refine ⟨hd, hno_ext, fun hm ↦ hno_ext ?_⟩
  exact exists_analyticOnNhd_ball_of_memLp_sdiff_singleton zero_lt_one hd hm

end Complex
