module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.Analysis.Complex.Poisson.Integral

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Topology.ConnectedComponents

/-!
# Planar Subharmonic Comparison, Poisson Majorization, and Log-Subharmonic Functions

Develops planar subharmonic comparison and permanence infrastructure on top of
`Complex.IsPlurisubharmonicOn` (`PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic`),
harmonic functions (`InnerProductSpace.HarmonicOnNhd`), and the planar Poisson integral
(`TauCeti.planarPoissonIntegral`), and introduces logarithmically subharmonic functions
(`Complex.IsLogSubharmonicOn`) together with their permanence and Borel measurability API.

## Main declarations

* `Complex.HarmonicOnNhd.isPlurisubharmonicOn`,
  `Complex.IsPlurisubharmonicOn.sub_harmonicOnNhd`,
  `Complex.IsPlurisubharmonicOn.comp_convexOn_continuousOn_harmonicOnNhd`,
  `Complex.IsPlurisubharmonicOn.comp_convexOn_harmonicOnNhd`: harmonic subharmonicity,
  subtraction of harmonic functions, and convex post-composition of harmonic functions.
* `Complex.IsPlurisubharmonicOn.le_of_forall_frontier_limsup_le`,
  `Complex.IsPlurisubharmonicOn.le_planarPoissonIntegral`: bounded open `limsup`-boundary
  maximum principle and planar Poisson integral comparison on closed discs.
* `Complex.IsLogSubharmonicOn`, `Complex.isLogSubharmonicOn_def`,
  `Complex.isLogSubharmonicOn_iff`, `Complex.IsLogSubharmonicOn.nonneg`,
  `Complex.IsLogSubharmonicOn.isPlurisubharmonicOn_log`,
  `Complex.IsLogSubharmonicOn.upperSemicontinuousOn`,
  `Complex.IsLogSubharmonicOn.congr`, `Complex.IsLogSubharmonicOn.mono`,
  `Complex.isLogSubharmonicOn_empty`, `Complex.isLogSubharmonicOn_const_nonneg`,
  `Complex.IsLogSubharmonicOn.mul`, `Complex.IsLogSubharmonicOn.const_mul`,
  `Complex.IsLogSubharmonicOn.rpow`, `Complex.IsLogSubharmonicOn.sup`,
  `Complex.IsLogSubharmonicOn.max`, `Complex.DifferentiableOn.isLogSubharmonicOn_norm`:
  logarithmically subharmonic functions and algebraic, lattice, and holomorphic permanence.
* `Complex.IsLogSubharmonicOn.measurableOn`, `Complex.IsLogSubharmonicOn.aemeasurable`,
  `Complex.IsLogSubharmonicOn.aestronglyMeasurable`,
  `Complex.IsLogSubharmonicOn.measurable_indicator`,
  `Complex.IsLogSubharmonicOn.radial_measurableOn`,
  `Complex.IsLogSubharmonicOn.radial_aestronglyMeasurable`: Borel and radial measurability from
  upper semicontinuity.

## References

* Yuerang Li, Zipeng Wang, *On the converse of the Shimorin--Peláez--Rättyä--Wick theorem*,
  arXiv:2604.10464 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Complex

/-! ### Harmonic subharmonicity, subtraction, and convex post-composition -/

section HarmonicComparison

private lemma neZero_volume_restrict_two_pi :
    NeZero (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
  ⟨fun h ↦ by
    have h0 := Measure.ext_iff.1 h (Ioc 0 (2 * Real.pi)) measurableSet_Ioc
    simp only [Measure.restrict_apply_self, Real.volume_Ioc, FunLike.coe_zero, Pi.zero_apply,
      ENNReal.ofReal_eq_zero] at h0
    linarith [Real.pi_pos]⟩

private lemma average_restrict_two_pi_eq_circleAverage (g : ℂ → ℝ) :
    (⨍ θ, g (circleMap 0 1 θ) ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) =
      Real.circleAverage g 0 1 := by
  rw [Real.circleAverage_eq_intervalAverage, ← uIoc_of_le Real.two_pi_pos.le]

private lemma harmonicOnNhd_affine_slice {h : ℂ → ℝ} {U : Set ℂ} (hh : HarmonicOnNhd h U)
    {z v : ℂ} (hD : (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U) :
    HarmonicOnNhd (fun ζ : ℂ ↦ h (z + ζ • v)) (closedBall (0 : ℂ) |(1 : ℝ)|) := by
  intro ζ hζ
  rw [abs_one] at hζ
  let γ : ℂ → ℂ := fun ξ ↦ z + ξ • v
  have hw₀ : γ ζ ∈ U := hD (mem_image_of_mem _ hζ)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_setOfPred_harmonicAt h) (γ ζ) (hh (γ ζ) hw₀)
  obtain ⟨F, hF_an, hF_re⟩ :=
    HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq fun y hy ↦ hball hy
  have hγ_an : AnalyticAt ℂ γ ζ := by
    have hγ_eq : γ = fun ξ : ℂ ↦ z + v * ξ := funext fun ξ ↦ by simp [γ, smul_eq_mul, mul_comm]
    rw [hγ_eq]
    exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hcomp_an : AnalyticAt ℂ (fun ξ ↦ F (γ ξ)) ζ :=
    (hF_an (γ ζ) (mem_ball_self hr)).comp hγ_an
  have heq : (fun ξ : ℂ ↦ (F (γ ξ)).re) =ᶠ[𝓝 ζ] fun ξ ↦ h (γ ξ) := by
    filter_upwards [hγ_an.continuousAt.preimage_mem_nhds (ball_mem_nhds (γ ζ) hr)] with ξ hξ
    exact hF_re hξ
  exact (harmonicAt_congr_nhds heq).1 hcomp_an.harmonicAt_re

/-- **Harmonic functions are subharmonic.** If `h : ℂ → ℝ` is harmonic in a neighborhood of `U`,
then `z ↦ (h z : EReal)` is plurisubharmonic on `U`. -/
theorem HarmonicOnNhd.isPlurisubharmonicOn {h : ℂ → ℝ} {U : Set ℂ} (hh : HarmonicOnNhd h U) :
    IsPlurisubharmonicOn (fun z ↦ (h z : EReal)) U := by
  refine (isPlurisubharmonicOn_coe_iff hh.continuousOn).2 fun z _ v hD ↦ ?_
  have hslice : HarmonicOnNhd (fun ζ : ℂ ↦ h (z + ζ • v)) (closedBall (0 : ℂ) |(1 : ℝ)|) :=
    harmonicOnNhd_affine_slice hh hD
  have havg := InnerProductSpace.HarmonicOnNhd.circleAverage_eq hslice
  simp only [zero_smul, add_zero] at havg
  exact havg.ge

/-- **Subtracting a harmonic function preserves subharmonicity.** If `u : ℂ → EReal` is
plurisubharmonic on `U` and `h : ℂ → ℝ` is harmonic in a neighborhood of `U`, then
`z ↦ u z - (h z : EReal)` is plurisubharmonic on `U`. -/
theorem IsPlurisubharmonicOn.sub_harmonicOnNhd {u : ℂ → EReal} {h : ℂ → ℝ} {U : Set ℂ}
    (hu : IsPlurisubharmonicOn u U) (hh : HarmonicOnNhd h U) :
    IsPlurisubharmonicOn (fun z ↦ u z - (h z : EReal)) U :=
  (hu.add (HarmonicOnNhd.isPlurisubharmonicOn hh.neg)).congr fun z _ ↦ by
    simp only [Pi.add_apply, Pi.neg_apply, EReal.coe_neg, sub_eq_add_neg]

/-- **Convex post-composition of a harmonic function (continuous-on form).** If `h : ℂ → ℝ` is
harmonic in a neighborhood of `U`, maps `U` into a set `S : Set ℝ`, and `g : ℝ → ℝ` is convex and
continuous on `S`, then `z ↦ (g (h z) : EReal)` is plurisubharmonic on `U`. -/
theorem IsPlurisubharmonicOn.comp_convexOn_continuousOn_harmonicOnNhd {h : ℂ → ℝ} {U : Set ℂ}
    {S : Set ℝ} {g : ℝ → ℝ} (hh : HarmonicOnNhd h U) (hmap : MapsTo h U S)
    (hg : ConvexOn ℝ S g) (hg_cont : ContinuousOn g S) :
    IsPlurisubharmonicOn (fun z ↦ (g (h z) : EReal)) U := by
  have hcomp_cont : ContinuousOn (fun z ↦ g (h z)) U := hg_cont.comp hh.continuousOn hmap
  refine (isPlurisubharmonicOn_coe_iff hcomp_cont).2 fun z _ v hD ↦ ?_
  let γ : ℝ → ℝ := fun θ ↦ h (z + circleMap 0 1 θ • v)
  have hγ_mem : ∀ θ : ℝ, z + circleMap 0 1 θ • v ∈ U := fun θ ↦
    hD (mem_image_of_mem _ (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)))
  have hγ_cont : Continuous γ :=
    hh.continuousOn.comp_continuous (by fun_prop) hγ_mem
  have hIcc_ne : (Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, Real.two_pi_pos.le⟩
  obtain ⟨θ₁, -, hmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hγ_cont.continuousOn
  obtain ⟨θ₂, -, hmax⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hγ_cont.continuousOn
  have haS : γ θ₁ ∈ S := hmap (hγ_mem θ₁)
  have hbS : γ θ₂ ∈ S := hmap (hγ_mem θ₂)
  have hIcc_S : Icc (γ θ₁) (γ θ₂) ⊆ S := hg.1.ordConnected.out haS hbS
  have hg_ab : ConvexOn ℝ (Icc (γ θ₁) (γ θ₂)) g := hg.subset hIcc_S (convex_Icc _ _)
  have hg_comp_cont : Continuous (g ∘ γ) :=
    continuousOn_univ.1 (hg_cont.comp hγ_cont.continuousOn fun θ _ ↦ hmap (hγ_mem θ))
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have : NeZero μ := neZero_volume_restrict_two_pi
  have hjensen := hg_ab.map_average_le (μ := μ) (hg_cont.mono hIcc_S) isClosed_Icc
    (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦
      ⟨hmin (Ioc_subset_Icc_self hθ), hmax (Ioc_subset_Icc_self hθ)⟩)
    (hγ_cont.intervalIntegrable 0 (2 * Real.pi)).1
    (hg_comp_cont.intervalIntegrable 0 (2 * Real.pi)).1
  rw [show μ = volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)) from rfl,
    average_restrict_two_pi_eq_circleAverage (fun ζ ↦ h (z + ζ • v)),
    average_restrict_two_pi_eq_circleAverage (fun ζ ↦ g (h (z + ζ • v)))] at hjensen
  have havg_h : Real.circleAverage (fun ζ ↦ h (z + ζ • v)) 0 1 = h z := by
    simpa using InnerProductSpace.HarmonicOnNhd.circleAverage_eq (harmonicOnNhd_affine_slice hh hD)
  simpa only [havg_h] using hjensen

/-- **Convex post-composition of a harmonic function (open-domain form).** If `h : ℂ → ℝ` is
harmonic in a neighborhood of `U`, maps `U` into an open set `S : Set ℝ`, and `g : ℝ → ℝ` is convex
on `S`, then `z ↦ (g (h z) : EReal)` is plurisubharmonic on `U`. -/
theorem IsPlurisubharmonicOn.comp_convexOn_harmonicOnNhd {h : ℂ → ℝ} {U : Set ℂ}
    {S : Set ℝ} {g : ℝ → ℝ} (hh : HarmonicOnNhd h U) (hS_open : IsOpen S)
    (hmap : MapsTo h U S) (hg : ConvexOn ℝ S g) :
    IsPlurisubharmonicOn (fun z ↦ (g (h z) : EReal)) U :=
  IsPlurisubharmonicOn.comp_convexOn_continuousOn_harmonicOnNhd hh hmap hg
    (hg.continuousOn hS_open)

end HarmonicComparison

/-! ### Bounded open `limsup` maximum principle and Poisson integral comparison -/

section MaximumAndPoisson

private lemma upperSemicontinuousOn_closure_piecewise_limsup {u : ℂ → EReal} {U : Set ℂ}
    [∀ z, Decidable (z ∈ U)] (hU : IsOpen U) (hu : IsPlurisubharmonicOn u U)
    (hfr : ∀ ζ ∈ frontier U, Filter.limsup u (𝓝[U] ζ) ≤ 0) :
    (∀ z ∈ closure U, U.piecewise u (fun w ↦ Filter.limsup u (𝓝[U] w)) z < ⊤) ∧
      UpperSemicontinuousOn (U.piecewise u (fun w ↦ Filter.limsup u (𝓝[U] w))) (closure U) := by
  set uExt : ℂ → EReal := U.piecewise u (fun w ↦ Filter.limsup u (𝓝[U] w))
  have hmem : ∀ {z : ℂ}, z ∈ U → uExt z = u z := fun hzU ↦ piecewise_eq_of_mem _ _ _ hzU
  have hnot : ∀ {z : ℂ}, z ∉ U → uExt z = Filter.limsup u (𝓝[U] z) :=
    fun hzU ↦ piecewise_eq_of_notMem _ _ _ hzU
  have htop : ∀ z ∈ closure U, uExt z < ⊤ := fun z hz ↦ by
    by_cases hzU : z ∈ U
    · rw [hmem hzU]
      exact hu.lt_top hzU
    · rw [hnot hzU]
      have hz_fr : z ∈ frontier U := hU.frontier_eq ▸ ⟨hz, hzU⟩
      exact (hfr z hz_fr).trans_lt (EReal.coe_lt_top 0)
  refine ⟨htop, fun z hz y hy ↦ ?_⟩
  by_cases hzU : z ∈ U
  · have hy' : u z < y := hmem hzU ▸ hy
    have hnhds : ∀ᶠ w in 𝓝 z, u w < y := by
      have hw := hu.upperSemicontinuousOn z hzU y hy'
      rwa [nhdsWithin_eq_nhds.2 (hU.mem_nhds hzU)] at hw
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hU.mem_nhds hzU, hnhds] with w hwU hwy _
    rwa [hmem hwU]
  · have hy' : Filter.limsup u (𝓝[U] z) < y := hnot hzU ▸ hy
    obtain ⟨c, hzc, hcy⟩ := exists_between hy'
    have hev : ∀ᶠ w in 𝓝[U] z, u w < c := eventually_lt_of_limsup_lt hzc
    obtain ⟨V, hVc, hV_open, hVz⟩ :=
      _root_.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hV_open.mem_nhds hVz] with w hwV _
    by_cases hwU : w ∈ U
    · rw [hmem hwU]
      exact (hVc hwV hwU).trans hcy
    · rw [hnot hwU]
      have hle : Filter.limsup u (𝓝[U] w) ≤ c := by
        refine limsup_le_of_le isCobounded_le_of_bot ?_
        rw [eventually_nhdsWithin_iff]
        filter_upwards [hV_open.mem_nhds hwV] with x hxV hxU using (hVc hxV hxU).le
      exact hle.trans_lt hcy

/-- **Bounded open `limsup`-boundary maximum principle.** Let `U ⊆ ℂ` be bounded and open, and let
`u : ℂ → EReal` be plurisubharmonic on `U`. If `Filter.limsup u (𝓝[U] ζ) ≤ 0` for every boundary
point `ζ ∈ frontier U`, then `u z ≤ 0` for all `z ∈ U`. -/
theorem IsPlurisubharmonicOn.le_of_forall_frontier_limsup_le {u : ℂ → EReal} {U : Set ℂ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hu : IsPlurisubharmonicOn u U)
    (hfr : ∀ ζ ∈ frontier U, Filter.limsup u (𝓝[U] ζ) ≤ 0) :
    ∀ z ∈ U, u z ≤ 0 := by
  classical
  by_contra! hnot
  obtain ⟨z₀, hz₀U, hz₀_pos⟩ := hnot
  obtain ⟨_, husc⟩ := upperSemicontinuousOn_closure_piecewise_limsup hU hu hfr
  set uExt : ℂ → EReal := U.piecewise u (fun w ↦ Filter.limsup u (𝓝[U] w))
  have hmem : ∀ {z : ℂ}, z ∈ U → uExt z = u z := fun hzU ↦ piecewise_eq_of_mem _ _ _ hzU
  have hnot_mem : ∀ {z : ℂ}, z ∉ U → uExt z = Filter.limsup u (𝓝[U] z) :=
    fun hzU ↦ piecewise_eq_of_notMem _ _ _ hzU
  obtain ⟨x₀, hx₀K, hx₀_max⟩ :=
    husc.exists_isMaxOn ⟨z₀, subset_closure hz₀U⟩ hb.isCompact_closure
  have hx₀_pos : (0 : EReal) < uExt x₀ :=
    hz₀_pos.trans_le ((hmem hz₀U).symm.trans_le
      (isMaxOn_iff.1 hx₀_max z₀ (subset_closure hz₀U)))
  have hx₀U : x₀ ∈ U := by
    by_contra hx₀_notU
    have hx₀_fr : x₀ ∈ frontier U := hU.frontier_eq ▸ ⟨hx₀K, hx₀_notU⟩
    have hle0 : uExt x₀ ≤ 0 := (hnot_mem hx₀_notU).trans_le (hfr x₀ hx₀_fr)
    exact hx₀_pos.not_ge hle0
  let C : Set ℂ := connectedComponentIn U x₀
  have hC_open : IsOpen C := hU.connectedComponentIn
  have hx₀C : x₀ ∈ C := mem_connectedComponentIn hx₀U
  have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.2 hx₀U
  have hCU : C ⊆ U := connectedComponentIn_subset U x₀
  have hC_const : ∀ z ∈ C, u z = u x₀ := by
    refine (hu.mono hCU).eq_of_le_of_isConnected hC_open hC_conn hx₀C fun z hzC ↦ ?_
    have hz_max : uExt z ≤ uExt x₀ := isMaxOn_iff.1 hx₀_max z (subset_closure (hCU hzC))
    rwa [hmem (hCU hzC), hmem hx₀U] at hz_max
  have hC_ne_univ : C ≠ univ := fun huniv ↦
    NormedSpace.unbounded_univ ℝ ℂ (huniv ▸ hb.subset hCU)
  obtain ⟨ζ, hζ_fr⟩ := nonempty_frontier_iff.2 ⟨⟨x₀, hx₀C⟩, hC_ne_univ⟩
  have hζ_notU : ζ ∉ U := TauCeti.frontier_connectedComponentIn_subset_compl hU x₀ hζ_fr
  have hζ_clC : ζ ∈ closure C := hζ_fr.1
  have hζ_frU : ζ ∈ frontier U :=
    hU.frontier_eq ▸ ⟨closure_mono hCU hζ_clC, hζ_notU⟩
  have : (𝓝[C] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ_clC
  have hC_limsup : Filter.limsup u (𝓝[C] ζ) = u x₀ := by
    have hev : u =ᶠ[𝓝[C] ζ] fun _ ↦ u x₀ :=
      eventually_nhdsWithin_of_forall fun w hwC ↦ hC_const w hwC
    rw [limsup_congr hev, limsup_const]
  have hle_limsup : u x₀ ≤ Filter.limsup u (𝓝[U] ζ) := by
    rw [← hC_limsup]
    exact limsup_le_limsup_of_le (nhdsWithin_mono ζ hCU)
  have hx₀_le0 : u x₀ ≤ 0 := hle_limsup.trans (hfr ζ hζ_frU)
  have hx₀_pos' : (0 : EReal) < u x₀ := hmem hx₀U ▸ hx₀_pos
  exact hx₀_pos'.not_ge hx₀_le0

/-- **Planar Poisson integral comparison.** If `u : ℂ → EReal` is plurisubharmonic on `U`,
`0 < R`, `closedBall c R ⊆ U`, and `g : ℂ → ℝ` is continuous on `sphere c R` with
`u ζ ≤ (g ζ : EReal)` for all `ζ ∈ sphere c R`, then
`u z ≤ (TauCeti.planarPoissonIntegral g c R z : EReal)` for every `z ∈ ball c R`. -/
theorem IsPlurisubharmonicOn.le_planarPoissonIntegral {u : ℂ → EReal} {U : Set ℂ}
    {c : ℂ} {R : ℝ} {g : ℂ → ℝ} (hR : 0 < R) (hRU : closedBall c R ⊆ U)
    (hu : IsPlurisubharmonicOn u U) (hg : ContinuousOn g (sphere c R))
    (hbd : ∀ ζ ∈ sphere c R, u ζ ≤ (g ζ : EReal)) :
    ∀ z ∈ ball c R, u z ≤ (TauCeti.planarPoissonIntegral g c R z : EReal) := by
  let H : ℂ → ℝ := TauCeti.planarPoissonIntegral g c R
  have hg_abs : ContinuousOn g (sphere c |R|) := by rwa [abs_of_pos hR]
  have hH_harm : HarmonicOnNhd H (ball c R) :=
    (TauCeti.harmonicOnNhd_planarPoissonIntegral hg_abs.circleIntegrable').mono fun z hz ↦ by
      rw [mem_compl_iff, mem_sphere_iff_norm, abs_of_pos hR]
      exact (mem_ball_iff_norm.1 hz).ne
  have hdiff_psh : IsPlurisubharmonicOn (fun z ↦ u z - (H z : EReal)) (ball c R) :=
    (hu.mono (ball_subset_closedBall.trans hRU)).sub_harmonicOnNhd hH_harm
  have hfr : ∀ ζ ∈ frontier (ball c R),
      Filter.limsup (fun z ↦ u z - (H z : EReal)) (𝓝[ball c R] ζ) ≤ 0 := by
    intro ζ hζ
    rw [frontier_ball c hR.ne'] at hζ
    have hζ_cl : ζ ∈ closure (ball c R) := by
      rw [closure_ball c hR.ne']; exact sphere_subset_closedBall hζ
    have : (𝓝[ball c R] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ_cl
    have hζ_abs : ζ ∈ sphere c |R| := by rwa [abs_of_pos hR]
    have hlim_H : Tendsto H (𝓝[ball c R] ζ) (𝓝 (g ζ)) := by
      simpa only [abs_of_pos hR] using TauCeti.tendsto_planarPoissonIntegral hg_abs hζ_abs
    have hlim_negH : Filter.limsup (fun z ↦ (-(H z) : EReal)) (𝓝[ball c R] ζ) =
        (-(g ζ) : EReal) := by
      have ht : Tendsto (fun z ↦ (-(H z) : EReal)) (𝓝[ball c R] ζ) (𝓝 ((-(g ζ) : ℝ) : EReal)) :=
        (continuous_coe_real_ereal.comp continuous_neg).continuousAt.tendsto.comp hlim_H
      simpa using ht.limsup_eq
    have hlim_u : Filter.limsup u (𝓝[ball c R] ζ) ≤ (g ζ : EReal) := by
      have husc_ζ := hu.upperSemicontinuousOn.limsup_le ζ (hRU (sphere_subset_closedBall hζ))
      exact (limsup_le_limsup_of_le (nhdsWithin_mono ζ (ball_subset_closedBall.trans hRU))).trans
        (husc_ζ.trans (hbd ζ hζ))
    have hsum_eq : (fun z ↦ u z - (H z : EReal)) =
        u + fun z ↦ (-(H z) : EReal) := funext fun z ↦ by
      simp only [Pi.add_apply, sub_eq_add_neg]
    rw [hsum_eq]
    have hadd_le : Filter.limsup (u + fun z ↦ (-(H z) : EReal)) (𝓝[ball c R] ζ) ≤
        Filter.limsup u (𝓝[ball c R] ζ) +
          Filter.limsup (fun z ↦ (-(H z) : EReal)) (𝓝[ball c R] ζ) :=
      EReal.limsup_add_le (.inr (by rw [hlim_negH]; exact EReal.coe_ne_top _))
        (.inr (by rw [hlim_negH]; exact EReal.coe_ne_bot _))
    refine hadd_le.trans ?_
    rw [hlim_negH]
    have hzero : (g ζ : EReal) + -(g ζ : EReal) = 0 := by
      rw [← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
    exact (add_le_add_left hlim_u _).trans_eq hzero
  intro z hz
  have hle0 := hdiff_psh.le_of_forall_frontier_limsup_le isOpen_ball isBounded_ball hfr z hz
  have hadd := add_le_add_left hle0 (H z : EReal)
  rwa [EReal.sub_add_cancel, zero_add] at hadd

end MaximumAndPoisson

/-! ### Logarithmically subharmonic functions and permanence laws -/

section LogSubharmonic

/-- A function `φ : ℂ → ℝ` is **logarithmically subharmonic on `U`** if `0 ≤ φ z` for every
`z ∈ U` and `z ↦ ENNReal.log (ENNReal.ofReal (φ z))` is plurisubharmonic on `U` (mapping `0` to
`⊥`). -/
def IsLogSubharmonicOn (φ : ℂ → ℝ) (U : Set ℂ) : Prop :=
  (∀ z ∈ U, 0 ≤ φ z) ∧ IsPlurisubharmonicOn (fun z ↦ ENNReal.log (ENNReal.ofReal (φ z))) U

/-- Explicit unfolding of `Complex.IsLogSubharmonicOn`. -/
theorem isLogSubharmonicOn_def (φ : ℂ → ℝ) (U : Set ℂ) :
    IsLogSubharmonicOn φ U =
      ((∀ z ∈ U, 0 ≤ φ z) ∧
        IsPlurisubharmonicOn (fun z ↦ ENNReal.log (ENNReal.ofReal (φ z))) U) :=
  rfl

/-- Equivalence characterization of `Complex.IsLogSubharmonicOn`. -/
@[simp, grind =]
theorem isLogSubharmonicOn_iff {φ : ℂ → ℝ} {U : Set ℂ} :
    IsLogSubharmonicOn φ U ↔
      (∀ z ∈ U, 0 ≤ φ z) ∧
        IsPlurisubharmonicOn (fun z ↦ ENNReal.log (ENNReal.ofReal (φ z))) U :=
  Iff.rfl

/-- A logarithmically subharmonic function on `U` is nonnegative at every point of `U`. -/
theorem IsLogSubharmonicOn.nonneg {φ : ℂ → ℝ} {U : Set ℂ}
    (hφ : IsLogSubharmonicOn φ U) {z : ℂ} (hz : z ∈ U) : 0 ≤ φ z :=
  hφ.1 z hz

/-- The extended logarithm `z ↦ ENNReal.log (ENNReal.ofReal (φ z))` of a logarithmically
subharmonic function on `U` is plurisubharmonic on `U`. -/
theorem IsLogSubharmonicOn.isPlurisubharmonicOn_log {φ : ℂ → ℝ} {U : Set ℂ}
    (hφ : IsLogSubharmonicOn φ U) :
    IsPlurisubharmonicOn (fun z ↦ ENNReal.log (ENNReal.ofReal (φ z))) U :=
  hφ.2

/-- A logarithmically subharmonic function on `U` is upper semicontinuous within `U`. -/
theorem IsLogSubharmonicOn.upperSemicontinuousOn {φ : ℂ → ℝ} {U : Set ℂ}
    (hφ : IsLogSubharmonicOn φ U) : UpperSemicontinuousOn φ U := by
  intro z hz b hzb
  by_cases hb : 0 < b
  · have hlog_lt : ENNReal.log (ENNReal.ofReal (φ z)) < ENNReal.log (ENNReal.ofReal b) :=
      ENNReal.log_lt_log_iff.2 ((ENNReal.ofReal_lt_ofReal_iff hb).2 hzb)
    filter_upwards [hφ.isPlurisubharmonicOn_log.upperSemicontinuousOn z hz _ hlog_lt] with w hw
    exact (ENNReal.ofReal_lt_ofReal_iff hb).1 (ENNReal.log_lt_log_iff.1 hw)
  · exact absurd (hzb.trans_le' (hφ.nonneg hz)) hb

/-- Logarithmic subharmonicity depends only on the values of `φ` on `U`. -/
theorem IsLogSubharmonicOn.congr {φ₁ φ₂ : ℂ → ℝ} {U : Set ℂ}
    (hφ : IsLogSubharmonicOn φ₁ U) (h : EqOn φ₁ φ₂ U) :
    IsLogSubharmonicOn φ₂ U :=
  ⟨fun z hz ↦ h hz ▸ hφ.nonneg hz,
    hφ.isPlurisubharmonicOn_log.congr fun z hz ↦ by dsimp only; rw [h hz]⟩

/-- Restriction of a logarithmically subharmonic function to a subset `U' ⊆ U` remains
logarithmically subharmonic. -/
theorem IsLogSubharmonicOn.mono {φ : ℂ → ℝ} {U U' : Set ℂ}
    (hφ : IsLogSubharmonicOn φ U) (hsub : U' ⊆ U) :
    IsLogSubharmonicOn φ U' :=
  ⟨fun _ hz ↦ hφ.nonneg (hsub hz), hφ.isPlurisubharmonicOn_log.mono hsub⟩

/-- Every function is vacuously logarithmically subharmonic on the empty set. -/
theorem isLogSubharmonicOn_empty (φ : ℂ → ℝ) : IsLogSubharmonicOn φ ∅ :=
  ⟨fun _ hz ↦ hz.elim, isPlurisubharmonicOn_empty _⟩

/-- Every nonnegative real constant function `z ↦ c` (`0 ≤ c`) is logarithmically subharmonic on
every set `U`. -/
theorem isLogSubharmonicOn_const_nonneg {c : ℝ} (hc : 0 ≤ c) (U : Set ℂ) :
    IsLogSubharmonicOn (fun _ : ℂ ↦ c) U :=
  ⟨fun _ _ ↦ hc, isPlurisubharmonicOn_const (ENNReal.log_lt_top_iff.2 ENNReal.ofReal_lt_top) U⟩

/-- Pointwise products of logarithmically subharmonic functions on `U` are logarithmically
subharmonic on `U`. -/
theorem IsLogSubharmonicOn.mul {φ₁ φ₂ : ℂ → ℝ} {U : Set ℂ}
    (hφ₁ : IsLogSubharmonicOn φ₁ U) (hφ₂ : IsLogSubharmonicOn φ₂ U) :
    IsLogSubharmonicOn (fun z ↦ φ₁ z * φ₂ z) U := by
  refine ⟨fun z hz ↦ mul_nonneg (hφ₁.nonneg hz) (hφ₂.nonneg hz), ?_⟩
  refine (hφ₁.isPlurisubharmonicOn_log.add hφ₂.isPlurisubharmonicOn_log).congr fun z hz ↦ ?_
  simp only [Pi.add_apply, ← ENNReal.log_mul_add, ← ENNReal.ofReal_mul (hφ₁.nonneg hz)]

/-- Scaling a logarithmically subharmonic function on `U` by a nonnegative constant `0 ≤ c`
preserves logarithmic subharmonicity. -/
theorem IsLogSubharmonicOn.const_mul {φ : ℂ → ℝ} {U : Set ℂ}
    (hφ : IsLogSubharmonicOn φ U) {c : ℝ} (hc : 0 ≤ c) :
    IsLogSubharmonicOn (fun z ↦ c * φ z) U :=
  (isLogSubharmonicOn_const_nonneg hc U).mul hφ

/-- Nonnegative real powers `z ↦ φ z ^ p` (`0 ≤ p`) of a logarithmically subharmonic function on `U`
are logarithmically subharmonic on `U`. -/
theorem IsLogSubharmonicOn.rpow {φ : ℂ → ℝ} {U : Set ℂ}
    (hφ : IsLogSubharmonicOn φ U) {p : ℝ} (hp : 0 ≤ p) :
    IsLogSubharmonicOn (fun z ↦ φ z ^ p) U := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simpa only [Real.rpow_zero] using isLogSubharmonicOn_const_nonneg zero_le_one U
  · refine ⟨fun z hz ↦ Real.rpow_nonneg (hφ.nonneg hz) p, ?_⟩
    refine (hφ.isPlurisubharmonicOn_log.const_mul hp_pos.le).congr fun z hz ↦ ?_
    dsimp only
    rw [← ENNReal.log_rpow, ENNReal.ofReal_rpow_of_nonneg (hφ.nonneg hz) hp_pos.le]

/-- Pointwise supremum `φ₁ ⊔ φ₂` of two logarithmically subharmonic functions on `U` is
logarithmically subharmonic on `U`. -/
theorem IsLogSubharmonicOn.sup {φ₁ φ₂ : ℂ → ℝ} {U : Set ℂ}
    (hφ₁ : IsLogSubharmonicOn φ₁ U) (hφ₂ : IsLogSubharmonicOn φ₂ U) :
    IsLogSubharmonicOn (φ₁ ⊔ φ₂) U := by
  refine ⟨fun z hz ↦ le_sup_of_le_left (hφ₁.nonneg hz), ?_⟩
  have hmono : Monotone fun x : ℝ ↦ ENNReal.log (ENNReal.ofReal x) := fun _ _ h ↦
    ENNReal.log_le_log (ENNReal.ofReal_le_ofReal h)
  refine (hφ₁.isPlurisubharmonicOn_log.sup hφ₂.isPlurisubharmonicOn_log).congr fun z _ ↦ ?_
  simpa only [Pi.sup_apply] using (hmono.map_sup (φ₁ z) (φ₂ z)).symm

/-- Pointwise maximum `fun z ↦ max (φ₁ z) (φ₂ z)` of two logarithmically subharmonic functions on
`U` is logarithmically subharmonic on `U`. -/
theorem IsLogSubharmonicOn.max {φ₁ φ₂ : ℂ → ℝ} {U : Set ℂ}
    (hφ₁ : IsLogSubharmonicOn φ₁ U) (hφ₂ : IsLogSubharmonicOn φ₂ U) :
    IsLogSubharmonicOn (fun z ↦ max (φ₁ z) (φ₂ z)) U :=
  hφ₁.sup hφ₂

/-- The modulus `z ↦ ‖f z‖` of a complex differentiable function `f : ℂ → ℂ` on an open set `U` is
logarithmically subharmonic on `U`. -/
theorem DifferentiableOn.isLogSubharmonicOn_norm {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    IsLogSubharmonicOn (fun z ↦ ‖f z‖) U :=
  ⟨fun _ _ ↦ norm_nonneg _, isPlurisubharmonicOn_log_ofReal_norm hU hf⟩

/-! ### Borel and radial measurability from upper semicontinuity -/

/-- A logarithmically subharmonic function on `U` is Borel measurable on the subtype `U`. -/
theorem IsLogSubharmonicOn.measurableOn {φ : ℂ → ℝ} {U : Set ℂ}
    (hφ : IsLogSubharmonicOn φ U) : Measurable (U.domRestrict φ) :=
  (upperSemicontinuous_restrict_iff.2 hφ.upperSemicontinuousOn).measurable

/-- A logarithmically subharmonic function on a measurable set `U` is almost everywhere measurable
with respect to `μ.restrict U`. -/
theorem IsLogSubharmonicOn.aemeasurable {φ : ℂ → ℝ} {U : Set ℂ}
    (hφ : IsLogSubharmonicOn φ U) (hU : MeasurableSet U) (μ : Measure ℂ) :
    AEMeasurable φ (μ.restrict U) :=
  aemeasurable_restrict_of_measurable_subtype hU hφ.measurableOn

/-- A logarithmically subharmonic function on a measurable set `U` is almost everywhere strongly
measurable with respect to `μ.restrict U`. -/
theorem IsLogSubharmonicOn.aestronglyMeasurable {φ : ℂ → ℝ} {U : Set ℂ}
    (hφ : IsLogSubharmonicOn φ U) (hU : MeasurableSet U) (μ : Measure ℂ) :
    AEStronglyMeasurable φ (μ.restrict U) :=
  (hφ.aemeasurable hU μ).aestronglyMeasurable

/-- The zero-extension `U.indicator φ` of a logarithmically subharmonic function on a measurable
set `U` is globally Borel measurable on `ℂ`. -/
theorem IsLogSubharmonicOn.measurable_indicator {φ : ℂ → ℝ} {U : Set ℂ}
    (hφ : IsLogSubharmonicOn φ U) (hU : MeasurableSet U) :
    Measurable (U.indicator φ) := by
  have hemb := MeasurableEmbedding.subtypeVal hU
  have heq : U.indicator φ = Function.extend Subtype.val (U.domRestrict φ) (fun _ ↦ 0) := by
    ext z
    by_cases hz : z ∈ U
    · simp only [indicator_of_mem hz]
      exact (Subtype.val_injective.extend_apply (U.domRestrict φ) (fun _ ↦ 0) ⟨z, hz⟩).symm
    · rw [indicator_of_notMem hz, Function.extend_apply' _ _ _ (by
        rintro ⟨⟨w, hw⟩, rfl⟩; exact hz hw)]
  rw [heq]
  exact hemb.measurable_extend hφ.measurableOn measurable_const

private lemma upperSemicontinuousOn_measurable_domRestrict_comp {X Y β : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β] {f : Y → β} {U : Set Y}
    (hf : UpperSemicontinuousOn f U) {γ : X → Y} {S : Set X}
    (hγ : ContinuousOn γ S) (hmap : MapsTo γ S U) :
    Measurable (S.domRestrict (f ∘ γ)) :=
  (upperSemicontinuous_restrict_iff.2 (hf.comp hγ hmap)).measurable

private lemma upperSemicontinuousOn_aestronglyMeasurable_comp {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]
    {f : Y → ℝ} {U : Set Y} (hf : UpperSemicontinuousOn f U) {γ : X → Y} {S : Set X}
    (hS : MeasurableSet S) (hγ : ContinuousOn γ S) (hmap : MapsTo γ S U) (μ : Measure X) :
    AEStronglyMeasurable (f ∘ γ) (μ.restrict S) :=
  (aemeasurable_restrict_of_measurable_subtype hS
    (upperSemicontinuousOn_measurable_domRestrict_comp hf hγ hmap)).aestronglyMeasurable

/-- The radial slice `r ↦ φ (r : ℂ)` of a logarithmically subharmonic function on `U` is Borel
measurable on any set `S ⊆ ℝ` mapped into `U`. -/
theorem IsLogSubharmonicOn.radial_measurableOn {φ : ℂ → ℝ} {U : Set ℂ}
    (hφ : IsLogSubharmonicOn φ U) {S : Set ℝ} (hmap : MapsTo (fun r : ℝ ↦ (r : ℂ)) S U) :
    Measurable (S.domRestrict fun r : ℝ ↦ φ (r : ℂ)) :=
  upperSemicontinuousOn_measurable_domRestrict_comp hφ.upperSemicontinuousOn
    continuous_ofReal.continuousOn hmap

/-- The radial slice `r ↦ φ (r : ℂ)` of a logarithmically subharmonic function on `U` is almost
everywhere strongly measurable on any measurable set `S ⊆ ℝ` mapped into `U`. -/
theorem IsLogSubharmonicOn.radial_aestronglyMeasurable {φ : ℂ → ℝ} {U : Set ℂ}
    (hφ : IsLogSubharmonicOn φ U) {S : Set ℝ} (hS : MeasurableSet S)
    (hmap : MapsTo (fun r : ℝ ↦ (r : ℂ)) S U) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun r : ℝ ↦ φ (r : ℂ)) (μ.restrict S) :=
  upperSemicontinuousOn_aestronglyMeasurable_comp hφ.upperSemicontinuousOn hS
    continuous_ofReal.continuousOn hmap μ

end LogSubharmonic

end Complex
