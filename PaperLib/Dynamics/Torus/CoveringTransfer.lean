module

public import PaperLib.Dynamics.Ergodic.SmoothPesin.RiemannianSurface
public import PaperLib.Dynamics.Torus.CoveringLift
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Local Coordinate Charts, Jacobian Bounds, and Fiber-Sum Transfer on the Two-Torus

This module establishes local `C^1` coordinate charts, Haar volume preservation on small balls,
uniform Jacobian bounds, fiberwise reciprocal-Jacobian summation, and the global fiber-sum
change-of-variables integral identity for `C^1` local diffeomorphisms of `UnitAddTorus (Fin 2)`:

1. **Local coordinate charts, Haar volumes, and Jacobian bounds (`UnitAddTorus`)**:
   - `UnitAddTorus.torusMk_volume_image_ball`: `torusMk` preserves Haar measure and Borel
     measurability on subsets of open balls of radius `1 / 4`.
   - `UnitAddTorus.exists_local_chart_diffeo_fin_two`: local `C^1` coordinate lift representation
     around any point for a `C^1` local diffeomorphism of `UnitAddTorus (Fin 2)`.
   - `UnitAddTorus.exists_mfderiv_norm_bound_fin_two`,
     `UnitAddTorus.exists_absDet_bounds_fin_two`: uniform positive bounds on `‖mfderiv‖` and
     `|det mfderiv|`.
   - `UnitAddTorus.sum_inv_abs_det_mfderiv_fiber`: for conservative `C^1` local diffeomorphisms,
     `∑ᶠ z ∈ f ⁻¹' {y}, |det D_z f|⁻¹ = 1` at every `y`.
   - `UnitAddTorus.exists_absDet_gt_one_of_isCoveringMap_not_bijective`: for non-bijective
     conservative `C^1` covering endomorphisms, `∃ d₀ > 1, ∀ y, d₀ ≤ |det D_y f|`.
2. **Change-of-variables fiber-sum integral transfer (`UnitAddTorus`)**:
   - `UnitAddTorus.integral_eq_integral_finsum_fiber_div_absDet`: for any bounded measurable
     observable `φ` and `C^1` local diffeomorphism
     `g : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)`,
     `∫ y, φ y ∂volume = ∫ x, (∑ᶠ y ∈ g ⁻¹' {x}, φ y / |det D_y g|) ∂volume`.

## Main declarations

- `UnitAddTorus.torusMk_volume_image_ball`, `UnitAddTorus.exists_local_chart_diffeo_fin_two`,
  `UnitAddTorus.exists_mfderiv_norm_bound_fin_two`, `UnitAddTorus.exists_absDet_bounds_fin_two`,
  `UnitAddTorus.sum_inv_abs_det_mfderiv_fiber`,
  `UnitAddTorus.exists_absDet_gt_one_of_isCoveringMap_not_bijective`.
- `UnitAddTorus.integral_eq_integral_finsum_fiber_div_absDet`.

## References

* Victor Janeiro, *Existence of robust non-uniformly hyperbolic endomorphism in homotopy
  classes*, arXiv:2301.02180 (2023) (source licensed under CC BY 4.0).
-/

public section

open PaperLib Bundle Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace UnitAddTorus

private abbrev T2 := UnitAddTorus (Fin 2)

private noncomputable abbrev M2 := Manifold.unitTorusModel (Fin 2)

private noncomputable abbrev TS2 (x : T2) := TangentSpace M2 x

private abbrev R2 := Fin 2 → ℝ

private abbrev S1 := UnitAddCircle

private noncomputable abbrev mkT2 : R2 → T2 := torusMk

private noncomputable abbrev volT2 : Measure T2 := volume

private noncomputable abbrev volR2 : Measure R2 := volume

private noncomputable abbrev torusMfderiv (g : T2 → T2) (y : T2) := mfderiv M2 M2 g y

private noncomputable abbrev torusAbsDet (g : T2 → T2) (y : T2) : ℝ :=
  |(torusMfderiv g y).toLinearMap.det|

private noncomputable abbrev circleChart (x : S1) := extChartAt 𝓘(ℝ, ℝ) x

/-! ### 1. Local coordinate charts, Haar volumes, and Jacobian bounds -/

private lemma torusMk_injOn_cube_half (a : R2) :
    InjOn mkT2 (univ.pi fun i : Fin 2 ↦ Ioo (a i - 1 / 2) (a i + 1 / 2)) := by
  intro x hx y hy hxy
  obtain ⟨m, hm⟩ := torusMk_eq_iff.mp hxy
  ext i
  have hxi := hx i trivial
  have hyi := hy i trivial
  have hmi : (m i : ℝ) = y i - x i := by
    have := congrFun hm i
    dsimp at this
    linarith
  have hm0 : m i = 0 := by
    have hlt1 : |(m i : ℝ)| < 1 := by
      rw [hmi, abs_lt]
      exact ⟨by linarith [hxi.2, hyi.1], by linarith [hxi.1, hyi.2]⟩
    exact_mod_cast Int.abs_lt_one_iff.mp (by exact_mod_cast hlt1)
  have := congrFun hm i
  simp [hm0] at this
  exact this.symm

private lemma torusMk_inj_of_mem_ball_quarter {c u₁ u₂ : R2}
    (h1 : u₁ ∈ ball c (1 / 4)) (h2 : u₂ ∈ ball c (1 / 4)) (hmk : mkT2 u₁ = mkT2 u₂) : u₁ = u₂ := by
  refine torusMk_injOn_cube_half c (fun i _ ↦ ?_) (fun i _ ↦ ?_) hmk
  · rw [mem_ball, dist_pi_lt_iff (by positivity)] at h1
    have d1 := abs_lt.mp (by simpa [Real.dist_eq] using h1 i : |u₁ i - c i| < 1 / 4)
    exact ⟨by linarith, by linarith⟩
  · rw [mem_ball, dist_pi_lt_iff (by positivity)] at h2
    have d2 := abs_lt.mp (by simpa [Real.dist_eq] using h2 i : |u₂ i - c i| < 1 / 4)
    exact ⟨by linarith, by linarith⟩

/-- A measurable subset `S` of an open ball `ball a (1 / 4)` in `Fin 2 → ℝ` maps under `torusMk`
to a measurable subset of `UnitAddTorus (Fin 2)` of the same Haar volume. -/
theorem torusMk_volume_image_ball {a : Fin 2 → ℝ} {S : Set (Fin 2 → ℝ)}
    (hS_sub : S ⊆ Metric.ball a (1 / 4)) (hS_meas : MeasurableSet S) :
    MeasurableSet (torusMk '' S) ∧
      (volume : Measure (UnitAddTorus (Fin 2))) (torusMk '' S) =
        (volume : Measure (Fin 2 → ℝ)) S := by
  let Q : Set R2 := univ.pi fun i : Fin 2 ↦ Ioc (a i - 1 / 2) (a i + 1 / 2)
  let Q₀ : Set R2 := univ.pi fun i : Fin 2 ↦ Ioo (a i - 1 / 2) (a i + 1 / 2)
  have hball_sub : ball a (1 / 4) ⊆ Q₀ := fun x hx i _ ↦ by
    rw [mem_ball, dist_pi_lt_iff (by positivity)] at hx
    have hi := abs_lt.mp (by simpa [Real.dist_eq] using hx i : |x i - a i| < 1 / 4)
    exact ⟨by linarith, by linarith⟩
  have hemb : IsOpenEmbedding (Q₀.domRestrict mkT2) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_torusMk.comp continuous_subtypeVal)
      (injOn_iff_injective.mp (torusMk_injOn_cube_half a))
      (isOpenQuotientMap_torusMk.isOpenMap.domRestrict (isOpen_set_pi finite_univ fun _ _ ↦
        isOpen_Ioo))
  have himg_meas : MeasurableSet (mkT2 '' S) := by
    rw [show mkT2 '' S = (Q₀.domRestrict mkT2) '' (Subtype.val ⁻¹' S) by
      ext w
      simp only [mem_image, mem_preimage, domRestrict_apply, Subtype.exists]
      exact ⟨fun ⟨x, hxS, hxw⟩ ↦ ⟨x, hball_sub (hS_sub hxS), hxS, hxw⟩,
        fun ⟨x, _, hxS, hxw⟩ ↦ ⟨x, hxS, hxw⟩⟩]
    exact hemb.measurableEmbedding.measurableSet_image.mpr
      (continuous_subtypeVal.measurable hS_meas)
  have hpre_inter : mkT2 ⁻¹' (mkT2 '' S) ∩ Q = S := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_image, Q, Set.mem_pi, mem_univ,
      forall_true_left, mem_Ioc]
    refine ⟨?_, fun hxS ↦ ⟨⟨x, hxS, rfl⟩, fun i ↦
      ⟨(hball_sub (hS_sub hxS) i trivial).1, (hball_sub (hS_sub hxS) i trivial).2.le⟩⟩⟩
    rintro ⟨⟨s, hsS, hst⟩, hxQ⟩
    obtain ⟨m, hm⟩ := torusMk_eq_iff.mp hst
    have hxs : x = s := by
      ext i
      have hsi := hball_sub (hS_sub hsS) i trivial
      have hmi : (m i : ℝ) = x i - s i := by
        have := congrFun hm i
        dsimp at this
        linarith
      have hm0 : m i = 0 := by
        have hlt1 : |(m i : ℝ)| < 1 := by
          rw [hmi, abs_lt]
          exact ⟨by linarith [(hxQ i).1, hsi.2], by linarith [(hxQ i).2, hsi.1]⟩
        exact_mod_cast Int.abs_lt_one_iff.mp (by exact_mod_cast hlt1)
      have hi := congrFun hm i
      change x i = s i + (m i : ℝ) at hi
      rw [hm0, Int.cast_zero, add_zero] at hi
      exact hi
    rwa [hxs]
  have hmp : MeasurePreserving mkT2 (volR2.restrict Q) volT2 := by
    change MeasurePreserving torusMk ((volume : Measure R2).restrict Q) (volume : Measure T2)
    rw [volume_pi, Measure.restrict_pi_pi, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    refine measurePreserving_pi
      (μ := fun i : Fin 2 ↦ (volume : Measure ℝ).restrict (Ioc (a i - 1 / 2) (a i + 1 / 2)))
      (ν := fun _ : Fin 2 ↦ AddCircle.haarAddCircle) (f :=
        fun _ : Fin 2 ↦ ((↑) : ℝ → S1)) fun i ↦ ?_
    have heq : a i - 2⁻¹ + 1 = a i + 2⁻¹ := by ring
    simpa [heq,
      AddCircle.volume_eq_smul_haarAddCircle] using UnitAddCircle.measurePreserving_mk (a i - 1 / 2)
  refine ⟨himg_meas, ?_⟩
  rw [← hmp.measure_preimage himg_meas.nullMeasurableSet,
    Measure.restrict_apply (continuous_torusMk.measurable himg_meas), hpre_inter]

/-- Local `C^1` coordinate diffeomorphism representation around any point `z : UnitAddTorus (Fin 2)`
for a `C^1` local diffeomorphism `f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)`. -/
theorem exists_local_chart_diffeo_fin_two
    {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hcd : ContMDiff (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) 1 f)
    (hbij : ∀ x : UnitAddTorus (Fin 2),
      Function.Bijective
        (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) f x))
    (z : UnitAddTorus (Fin 2)) :
    ∃ (a b : Fin 2 → ℝ) (δ : ℝ) (e : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ)),
      0 < δ ∧ δ < 1 / 4 ∧ torusMk a = z ∧ torusMk b = f z ∧
      Metric.ball a δ ⊆ e.source ∧ e.target ⊆ Metric.ball b (1 / 4) ∧
      ContDiffOn ℝ 1 e (Metric.ball a δ) ∧
      (∀ u ∈ Metric.ball a δ, f (torusMk u) = torusMk (e u)) ∧
      (∀ u ∈ Metric.ball a δ,
        fderiv ℝ e u =
          LinearMap.toContinuousLinearMap
            (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
              f (torusMk u)).toLinearMap) := by
  let a : R2 := fun i ↦ circleChart (z i) (z i)
  let b : R2 := fun i ↦ circleChart (f z i) (f z i)
  have ha_mk : mkT2 a = z := by ext i; exact AddCircle.coe_extChartAt_self (z i)
  have hb_mk : mkT2 b = f z := by ext i; exact AddCircle.coe_extChartAt_self (f z i)
  let φ : T2 → R2 := fun w i ↦ circleChart (f z i) (w i)
  let U₀ : Set T2 := {w | ∀ i : Fin 2, w i ∈ (circleChart (f z i)).source}
  have hU₀_open : IsOpen U₀ := by
    rw [show U₀ = ⋂ i : Fin 2, (fun w : T2 ↦ w i) ⁻¹' (circleChart (f z i)).source by
      ext w; simp [U₀]]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_extChartAt_source (f z i)).preimage (continuous_apply i)
  have hfz_U₀ : f z ∈ U₀ := fun i ↦ mem_extChartAt_source (f z i)
  have hφ_left : ∀ w ∈ U₀, mkT2 (φ w) = w := fun w hw ↦ by
    ext i
    have htgt := (circleChart (f z i)).map_source (hw i)
    change (circleChart (f z i) (w i) : S1) = w i
    rw [← AddCircle.extChartAt_symm_apply (f z i) htgt]
    exact (circleChart (f z i)).left_inv (hw i)
  have hφ_cd : ContMDiffOn M2 𝓘(ℝ, R2) 1 φ U₀ := contMDiffOn_pi_module_iff.2 fun i ↦
    ((contMDiffOn_extChartAt (I := 𝓘(ℝ, ℝ)) (x := f z i)).of_le le_top).comp
      (contMDiff_apply (Ii := fun _ : Fin 2 ↦ 𝓘(ℝ, ℝ)) (i := i)).contMDiffOn
      fun _ hw ↦ by simpa [extChartAt_source] using hw i
  let ψ : R2 → R2 := φ ∘ f ∘ mkT2
  have hmk_cd : ContMDiff 𝓘(ℝ, R2) M2 1 mkT2 := contMDiff_pi_iff.2 fun i ↦
    ((AddCircle.contMDiff_coe (1 : ℝ) ω).of_le le_top).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contMDiff
  have hφ_mf : ∀ w ∈ U₀, mfderiv M2 𝓘(ℝ, R2) φ w = ContinuousLinearMap.id ℝ R2 := fun w hw ↦ by
    have hcomp_id : φ ∘ mkT2 =ᶠ[𝓝 (φ w)] id := by
      have hnhd : (mkT2 ⁻¹' U₀) ∩ (univ.pi fun i : Fin 2 ↦
          (circleChart (f z i)).target) ∈ 𝓝 (φ w) :=
        inter_mem (continuous_torusMk.continuousAt.preimage_mem_nhds (by
          change U₀ ∈ 𝓝 (mkT2 (φ w))
          rw [hφ_left w hw]
          exact hU₀_open.mem_nhds hw))
          ((isOpen_set_pi finite_univ fun i _ ↦ isOpen_extChartAt_target (f z i)).mem_nhds
            fun i _ ↦ (circleChart (f z i)).map_source (hw i))
      filter_upwards [hnhd] with v hv
      ext i
      have hsymm : (v i : S1) = (circleChart (f z i)).symm (v i) :=
        (AddCircle.extChartAt_symm_apply (f z i) (hv.2 i trivial)).symm
      change circleChart (f z i) (v i : S1) = v i
      rw [hsymm, (circleChart (f z i)).right_inv (hv.2 i trivial)]
    have hmd_φ : MDifferentiableAt M2 𝓘(ℝ, R2) φ (mkT2 (φ w)) := by
      rw [hφ_left w hw]
      exact (hφ_cd.contMDiffAt (hU₀_open.mem_nhds hw)).mdifferentiableAt one_ne_zero
    have hmf := ((hmd_φ.hasMFDerivAt.comp (φ w)
      (AddCircle.hasMFDerivAt_coe_pi (fun _ ↦ (1 : ℝ)) (φ w))).congr_of_eventuallyEq
      hcomp_id.symm).mfderiv
    rw [mfderiv_id, hφ_left w hw] at hmf
    ext v
    exact congrArg (fun L : R2 →L[ℝ] R2 ↦ L v) hmf.symm
  have hfderiv_eq : ∀ u : R2, f (mkT2 u) ∈ U₀ →
      fderiv ℝ ψ u = LinearMap.toContinuousLinearMap (torusMfderiv f (mkT2 u)).toLinearMap :=
    fun u hu ↦ by
    have hmd_φ := (hφ_cd.contMDiffAt (hU₀_open.mem_nhds hu)).mdifferentiableAt one_ne_zero
    have hmd_f := hcd.mdifferentiable one_ne_zero (mkT2 u)
    have hcov := AddCircle.hasMFDerivAt_coe_pi (fun _ ↦ (1 : ℝ)) u
    have hcomp := mfderiv_comp u hmd_φ (hmd_f.comp u hcov.mdifferentiableAt)
    have hcomp2 := mfderiv_comp u hmd_f hcov.mdifferentiableAt
    have hcomp_all : mfderiv 𝓘(ℝ, R2) 𝓘(ℝ, R2) ψ u =
        LinearMap.toContinuousLinearMap (torusMfderiv f (mkT2 u)).toLinearMap := by
      dsimp only [Function.comp_apply] at hcomp
      ext v : 1
      have hv1 : (mfderiv 𝓘(ℝ, R2) 𝓘(ℝ, R2) ψ u) v =
          (mfderiv M2 𝓘(ℝ, R2) φ (f (mkT2 u))) ((mfderiv M2 M2 f (mkT2 u)) ((mfderiv 𝓘(ℝ,
            R2) M2 mkT2 u) v)) := by
        change (mfderiv 𝓘(ℝ, R2) 𝓘(ℝ, R2) (φ ∘ (f ∘ mkT2)) u) v = _
        rw [hcomp, hcomp2]
        rfl
      have hcov_v : (mfderiv 𝓘(ℝ, R2) M2 mkT2 u) v = (v : TS2 (mkT2 u)) :=
        ContinuousLinearMap.ext_iff.mp hcov.mfderiv v
      rw [hv1, hcov_v, hφ_mf _ hu]
      rfl
    exact mfderiv_eq_fderiv.symm.trans hcomp_all
  have hfa_U₀ : (f ∘ mkT2) a ∈ U₀ := by
    change f (mkT2 a) ∈ U₀
    rw [ha_mk]
    exact hfz_U₀
  have hψ_cd : ContDiffAt ℝ 1 ψ a := contMDiffAt_iff_contDiffAt.mp
    ((hφ_cd.contMDiffAt (hU₀_open.mem_nhds hfa_U₀)).comp a ((hcd.comp hmk_cd) a))
  let La : R2 ≃L[ℝ] R2 := (LinearEquiv.ofBijective (fderiv ℝ ψ a).toLinearMap
    (by
      rw [hfderiv_eq a hfa_U₀, ha_mk]
      exact hbij z)).toContinuousLinearEquiv
  have hψ_fd : HasFDerivAt ψ (La : R2 →L[ℝ] R2) a := by
    have heq : (La : R2 →L[ℝ] R2) = fderiv ℝ ψ a := by ext v; rfl
    rw [heq]
    exact (hψ_cd.differentiableAt one_ne_zero).hasFDerivAt
  let e₀ := hψ_cd.toOpenPartialHomeomorph ψ hψ_fd one_ne_zero
  have he₀_coe : (e₀ : R2 → R2) = ψ := hψ_cd.toOpenPartialHomeomorph_coe hψ_fd one_ne_zero
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem
    (e₀.open_source.mem_nhds (hψ_cd.mem_toOpenPartialHomeomorph_source hψ_fd one_ne_zero))
    ((hcd.continuous.comp continuous_torusMk).continuousAt.preimage_mem_nhds (hU₀_open.mem_nhds
      hfa_U₀)))
    (hψ_cd.continuousAt.preimage_mem_nhds (by
      rw [show ψ a = b by simp [ψ, φ, ha_mk, b]]
      exact ball_mem_nhds b (by norm_num : (0 : ℝ) < 1 / 4))))
  let δ : ℝ := min (δ₀ / 2) (1 / 8)
  have hball_sub : ball a δ ⊆ ball a δ₀ := ball_subset_ball ((min_le_left _ _).trans (by linarith))
  let e := e₀.restrOpen (ball a δ) isOpen_ball
  refine ⟨a, b, δ, e, lt_min (by positivity) (by positivity),
    (min_le_right _ _).trans_lt (by norm_num),
    ha_mk, hb_mk, fun u hu ↦ ⟨(hδ₀_sub (hball_sub hu)).1.1, hu⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [← e.right_inv hw]
    simpa [e, he₀_coe] using (hδ₀_sub (hball_sub (e.map_target hw).2)).2
  · intro u hu
    have hcd_ball : ContMDiffOn 𝓘(ℝ, R2) 𝓘(ℝ, R2) 1 ψ (ball a δ) :=
      hφ_cd.comp (hcd.comp hmk_cd).contMDiffOn fun v hv ↦ (hδ₀_sub (hball_sub hv)).1.2
    exact ((contMDiffOn_iff_contDiffOn.mp hcd_ball).congr (fun v _ ↦
      by simp [e, he₀_coe])).contDiffWithinAt hu
  · intro u hu
    have heu : e u = φ (f (mkT2 u)) := by simp [e, he₀_coe, ψ]
    rw [heu]
    exact (hφ_left (f (mkT2 u)) (hδ₀_sub (hball_sub hu)).1.2).symm
  · intro u hu
    have hcongr : e =ᶠ[𝓝 u] ψ :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) fun v _ ↦ by simp [e, he₀_coe]
    rw [hcongr.fderiv_eq, hfderiv_eq u (hδ₀_sub (hball_sub hu)).1.2]

/-- Uniform upper bound on the Riemannian operator norm `‖mfderiv M2 M2 f y‖` for any `C^1` local
diffeomorphism `f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)`. -/
theorem exists_mfderiv_norm_bound_fin_two
    {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hcd : ContMDiff (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) 1 f)
    (hbij : ∀ x : UnitAddTorus (Fin 2),
      Function.Bijective
        (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) f x)) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ y : UnitAddTorus (Fin 2),
        ‖mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) f y‖ ≤ M := by
  have hloc : ∀ z : T2, ∃ (U : Set T2) (Mz : ℝ), IsOpen U ∧ z ∈ U ∧ 0 ≤ Mz ∧
      ∀ y ∈ U, ‖torusMfderiv f y‖ ≤ Mz := fun z ↦ by
    obtain ⟨a, _, δ, e, hδ_pos, _, ha_mk, _, _, _, hcd_e, _, hdf⟩ :=
      exists_local_chart_diffeo_fin_two hcd hbij z
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall a (δ / 2)).bddAbove_image
      (((hcd_e.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
        (closedBall_subset_ball (half_lt_self hδ_pos))).norm)
    refine ⟨mkT2 '' ball a (δ / 2), Real.sqrt 2 * max M₀ 0,
      isOpenQuotientMap_torusMk.isOpenMap _ isOpen_ball, ⟨a, mem_ball_self (half_pos hδ_pos),
        ha_mk⟩,
      by positivity, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hle : ‖fderiv ℝ e u‖ ≤ max M₀ 0 :=
      (hM₀ (mem_image_of_mem _ (ball_subset_closedBall hu))).trans (le_max_left _ _)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hLw_pi : @norm R2 _ (fun i ↦ ((torusMfderiv f (mkT2 u)) w) i) ≤ max M₀ 0 * ‖w‖ := by
      have hrew : (fun i ↦ ((torusMfderiv f (mkT2 u)) w) i) =
          (fderiv ℝ e u) (fun i ↦ w i) := by
        have hdf_u := hdf u (ball_subset_ball (half_lt_self hδ_pos).le hu)
        exact congrArg (fun L : R2 →L[ℝ] R2 ↦ L (fun i ↦ w i)) hdf_u.symm
      rw [hrew]
      exact ((fderiv ℝ e u).le_opNorm _).trans (mul_le_mul hle
        (Manifold.norm_pi_le_norm_unitAddTorus_tangentSpace (mkT2 u) w) (norm_nonneg _)
          (le_max_right _ _))
    have hLw_ts : ‖(torusMfderiv f (mkT2 u)) w‖ ≤
        Real.sqrt 2 * @norm R2 _ (fun i ↦ ((torusMfderiv f (mkT2 u)) w) i) := by
      simpa only [Fintype.card_fin, Nat.cast_ofNat] using
        Manifold.norm_unitAddTorus_tangentSpace_le (f (mkT2 u)) ((torusMfderiv f (mkT2 u)) w)
    linarith [mul_le_mul_of_nonneg_left hLw_pi (show (0 : ℝ) ≤ Real.sqrt 2 by positivity),
      show Real.sqrt 2 * (max M₀ 0 * ‖w‖) = (Real.sqrt 2 * max M₀ 0) * ‖w‖ by ring]
  choose U Mz hU_open hzU _ hMz using hloc
  obtain ⟨T, hT⟩ :=
    isCompact_univ.elim_finite_subcover U hU_open fun y _ ↦ mem_iUnion.mpr ⟨y, hzU y⟩
  have hT_ne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : T2) ∈ ⋃ z ∈ T, U z := hT trivial
    simp [hemp] at h0
  refine ⟨max 1 (T.sup' hT_ne Mz), le_max_left _ _, fun y ↦ ?_⟩
  obtain ⟨z, hzT, hyU⟩ := mem_iUnion₂.mp (hT trivial)
  exact (hMz z y hyU).trans ((Finset.le_sup' Mz hzT).trans (le_max_right _ _))

/-- Uniform positive lower and upper bounds on `|(mfderiv M2 M2 f y).toLinearMap.det|` for any `C^1`
local diffeomorphism `f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)`. -/
theorem exists_absDet_bounds_fin_two
    {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hcd : ContMDiff (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) 1 f)
    (hbij : ∀ x : UnitAddTorus (Fin 2),
      Function.Bijective
        (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) f x)) :
    ∃ d_min d_max : ℝ, 0 < d_min ∧
      ∀ y : UnitAddTorus (Fin 2),
        d_min ≤ |(mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
          f y).toLinearMap.det| ∧
        |(mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
          f y).toLinearMap.det| ≤ d_max := by
  have hloc : ∀ z : T2, ∃ (U : Set T2) (dlo dhi : ℝ), IsOpen U ∧ z ∈ U ∧ 0 < dlo ∧
      ∀ y ∈ U, dlo ≤ torusAbsDet f y ∧ torusAbsDet f y ≤ dhi := fun z ↦ by
    obtain ⟨a, _, δ, e, hδ_pos, _, ha_mk, _, _, _, hcd_e, _, hdf⟩ :=
      exists_local_chart_diffeo_fin_two hcd hbij z
    have hcont_det : ContinuousOn (fun u ↦ |(fderiv ℝ e u).det|) (closedBall a (δ / 2)) :=
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        ((hcd_e.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
          (closedBall_subset_ball (half_lt_self hδ_pos)))).abs
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_closedBall a (δ / 2)).exists_isMinOn
      ⟨a, mem_closedBall_self (half_pos hδ_pos).le⟩ hcont_det
    obtain ⟨u₁, hu₁_mem, hu₁_max⟩ := (isCompact_closedBall a (δ / 2)).exists_isMaxOn
      ⟨a, mem_closedBall_self (half_pos hδ_pos).le⟩ hcont_det
    have hbij_u₀ := hbij (mkT2 u₀)
    have hdet_pos : 0 < |(fderiv ℝ e u₀).det| := by
      have hdf_u₀ := hdf u₀ (closedBall_subset_ball (half_lt_self hδ_pos) hu₀_mem)
      rw [hdf_u₀]
      exact abs_pos.mpr
        ((LinearEquiv.ofBijective (torusMfderiv f (mkT2 u₀)).toLinearMap
          hbij_u₀).isUnit_det').ne_zero
    refine ⟨mkT2 '' ball a (δ / 2), |(fderiv ℝ e u₀).det|, |(fderiv ℝ e u₁).det|,
      isOpenQuotientMap_torusMk.isOpenMap _ isOpen_ball,
      ⟨a, mem_ball_self (half_pos hδ_pos), ha_mk⟩, hdet_pos, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hdet_eq : |(fderiv ℝ e u).det| = torusAbsDet f (mkT2 u) :=
      congrArg (fun L : R2 →L[ℝ] R2 ↦ |L.toLinearMap.det|)
        (hdf u (ball_subset_ball (half_lt_self hδ_pos).le hu))
    rw [← hdet_eq]
    exact ⟨hu₀_min (ball_subset_closedBall hu), hu₁_max (ball_subset_closedBall hu)⟩
  choose U dlo dhi hU_open hzU hdlo_pos hbd using hloc
  obtain ⟨T, hT⟩ :=
    isCompact_univ.elim_finite_subcover U hU_open fun y _ ↦ mem_iUnion.mpr ⟨y, hzU y⟩
  have hT_ne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : T2) ∈ ⋃ z ∈ T, U z := hT trivial
    simp [hemp] at h0
  refine ⟨T.inf' hT_ne dlo, T.sup' hT_ne dhi,
    (Finset.lt_inf'_iff hT_ne).mpr fun z _ ↦ hdlo_pos z, fun y ↦ ?_⟩
  obtain ⟨z, hzT, hyU⟩ := mem_iUnion₂.mp (hT trivial)
  exact ⟨(Finset.inf'_le dlo hzT).trans (hbd z y hyU).1,
    (hbd z y hyU).2.trans (Finset.le_sup' dhi hzT)⟩

/-- For every `C^1` conservative local diffeomorphism
`f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)`, the reciprocal Jacobian determinants sum to `1`
over every fiber: `∑ᶠ z ∈ f ⁻¹' {y}, |det D_z f|⁻¹ = 1`. -/
theorem sum_inv_abs_det_mfderiv_fiber
    {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hcd : ContMDiff (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) 1 f)
    (hbij : ∀ x : UnitAddTorus (Fin 2),
      Function.Bijective
        (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) f x))
    (hmp : MeasurePreserving f (volume : Measure (UnitAddTorus (Fin 2)))
      (volume : Measure (UnitAddTorus (Fin 2))))
    (y : UnitAddTorus (Fin 2)) :
    ∑ᶠ z ∈ f ⁻¹' {y},
      |(mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
        f z).toLinearMap.det|⁻¹ = 1 := by
  let J : T2 → ℝ := torusAbsDet f
  have hJ_pos : ∀ z, 0 < J z := fun z ↦ abs_pos.mpr
    ((LinearEquiv.ofBijective (torusMfderiv f z).toLinearMap (hbij z)).isUnit_det').ne_zero
  have hcov : IsCoveringMap f := isCoveringMap_of_contMDiff_bijective hcd hbij
  have hfin : (f ⁻¹' {y}).Finite := finite_fiber_of_isCoveringMap hcov y
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  obtain ⟨O, hO, hdisj⟩ := hfin.t2_separation
  let by₀ : R2 := fun i ↦ circleChart (y i) (y i)
  have hby₀_mk : mkT2 by₀ = y := by ext i; exact AddCircle.coe_extChartAt_self (y i)
  have hchart_data : ∀ z ∈ hfin.toFinset,
      ∃ (az : R2) (δz : ℝ) (ez : OpenPartialHomeomorph R2 R2),
        0 < δz ∧ δz < 1 / 4 ∧ mkT2 az = z ∧ ball az δz ⊆ ez.source ∧ ez.target ⊆ ball by₀ (1 / 4) ∧
        mkT2 '' ball az δz ⊆ O z ∧ ContDiffOn ℝ 1 ez (ball az δz) ∧
        (∀ u ∈ ball az δz, f (mkT2 u) = mkT2 (ez u)) ∧
        (∀ u ∈ ball az δz, |(fderiv ℝ ez u).det| = J (mkT2 u)) := by
    intro z hz
    have hfz : f z = y := by simpa using (hfin.mem_toFinset.mp hz)
    obtain ⟨az, bz, δ₀, e₀, hδ₀_pos, hδ₀_lt, haz_mk, hbz_mk, hsrc, htgt, hcd_e, hfe, hdet⟩ :=
      exists_local_chart_diffeo_fin_two hcd hbij z
    obtain ⟨m, hm⟩ := torusMk_eq_iff.mp (hbz_mk.trans (hfz.trans hby₀_mk.symm))
    let mvec : R2 := fun i ↦ (m i : ℝ)
    let e₁ := e₀.trans (Homeomorph.addRight mvec).toOpenPartialHomeomorph
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp
      ((continuous_torusMk.continuousAt (x := (az : R2))).preimage_mem_nhds
        (by rw [haz_mk]; exact (hO z).2.mem_nhds (hO z).1))
    let δz := min δ₀ δ₁
    have hsub₀ : ball az δz ⊆ ball az δ₀ := ball_subset_ball (min_le_left _ _)
    let ez := e₁.restrOpen (ball az δz) isOpen_ball
    refine ⟨az, δz, ez, lt_min hδ₀_pos hδ₁_pos, (min_le_left _ _).trans_lt hδ₀_lt, haz_mk,
      fun u hu ↦ ⟨⟨hsrc (hsub₀ hu), trivial⟩, hu⟩, ?_,
      by rintro _ ⟨u, hu, rfl⟩; exact hδ₁_sub (ball_subset_ball (min_le_right _ _) hu),
      (hcd_e.mono hsub₀).add contDiffOn_const, ?_, ?_⟩
    · intro w hw
      have he₀_mem := htgt (e₀.map_source (hsrc (hsub₀ hw.2)))
      rw [mem_ball] at he₀_mem ⊢
      rw [hm, ← ez.right_inv hw]
      change dist (e₀ (e₁.symm w) + mvec) (bz + mvec) < 1 / 4
      rwa [dist_add_right]
    · intro u hu
      change f (mkT2 u) = torusMk (e₀ u + fun i ↦ (m i : ℝ))
      rw [hfe u (hsub₀ hu), torusMk_add_intCast]
    · intro u hu
      have hfd : fderiv ℝ (fun x ↦ e₀ x + mvec) u = fderiv ℝ e₀ u := fderiv_add_const mvec
      change |(fderiv ℝ (fun x ↦ e₀ x + mvec) u).det| = J (mkT2 u)
      rw [hfd]
      exact congrArg (fun L ↦ |L.toLinearMap.det|) (hdet u (hsub₀ hu))
  choose az δz ez hδz_pos hδz_lt haz_mk hez_src hez_tgt hWz_O hcd_z hfe_z hdet_z using hchart_data
  let Wz : T2 → Set T2 :=
    fun z ↦ if hz : z ∈ hfin.toFinset then mkT2 '' ball (az z hz) (δz z hz) else ∅
  have himg_ball : ∀ (z : T2) (hz : z ∈ hfin.toFinset) {r₀ : ℝ}, r₀ ≤ δz z hz →
      f '' (mkT2 '' ball (az z hz) r₀) = mkT2 '' ((ez z hz) '' ball (az z hz) r₀) :=
        fun z hz r₀ hr₀ ↦ by
    ext w
    simp only [mem_image, exists_exists_and_eq_and]
    exact exists_congr fun u ↦ and_congr_right fun hu ↦
      by rw [hfe_z z hz u (ball_subset_ball hr₀ hu)]
  have hWz_open : ∀ z ∈ hfin.toFinset, IsOpen (Wz z) := fun z hz ↦ by
    simp only [Wz, dite_eq_left hz]
    exact isOpenQuotientMap_torusMk.isOpenMap _ isOpen_ball
  have hz_mem_Wz : ∀ z ∈ hfin.toFinset, z ∈ Wz z := fun z hz ↦ by
    simp only [Wz, dite_eq_left hz]
    exact ⟨az z hz, mem_ball_self (hδz_pos z hz), haz_mk z hz⟩
  have hWz_disj : ∀ z₁ ∈ hfin.toFinset, ∀ z₂ ∈ hfin.toFinset, z₁ ≠ z₂ → Disjoint (Wz z₁) (Wz z₂) :=
    fun z₁ hz₁ z₂ hz₂ hne ↦ by
      simp only [Wz, dite_eq_left hz₁, dite_eq_left hz₂]
      exact (hdisj (hfin.mem_toFinset.mp hz₁) (hfin.mem_toFinset.mp hz₂) hne).mono (hWz_O z₁ hz₁)
        (hWz_O z₂ hz₂)
  let V₀ : Set T2 := (⋂ z ∈ hfin.toFinset, f '' Wz z) \ (f '' (⋃ z ∈ hfin.toFinset, Wz z)ᶜ)
  have hV₀_open : IsOpen V₀ := (isOpen_biInter_finset fun z hz ↦ by
    simp only [Wz, dite_eq_left hz]
    rw [himg_ball z hz le_rfl]
    exact isOpenQuotientMap_torusMk.isOpenMap _ ((ez z hz).isOpen_image_of_subset_source
      isOpen_ball (hez_src z hz))).sdiff
    ((isClosed_compl_iff.mpr (isOpen_biUnion fun z hz ↦
      hWz_open z hz)).isCompact.image hcd.continuous).isClosed
  have hy_V₀ : y ∈ V₀ :=
    ⟨mem_iInter₂.mpr fun z hz ↦ ⟨z, hz_mem_Wz z hz, by simpa using (hfin.mem_toFinset.mp hz)⟩,
    fun ⟨w, hwK, hfw⟩ ↦
      hwK (mem_biUnion (hfin.mem_toFinset.mpr hfw) (hz_mem_Wz w (hfin.mem_toFinset.mpr hfw)))⟩
  have hsandwich : ∀ η : ℝ, 0 < η → (∀ z ∈ hfin.toFinset, η < J z) →
      (∑ z ∈ hfin.toFinset, (J z + η)⁻¹) ≤ 1 ∧ 1 ≤ (∑ z ∈ hfin.toFinset, (J z - η)⁻¹) := by
    intro η hη hη_lt
    have hball_z : ∀ z (hz : z ∈ hfin.toFinset), ∃ rz > 0, rz ≤ δz z hz ∧
        ∀ u ∈ ball (az z hz) rz, J z - η ≤ J (mkT2 u) ∧ J (mkT2 u) ≤ J z + η := fun z hz ↦ by
      have hcat : ContinuousAt (fun u ↦ J (mkT2 u)) (az z hz) :=
        ((ContinuousLinearMap.continuous_det.continuousAt.comp
          (((hcd_z z hz).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (hδz_pos z hz)))
            |>.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt)).abs).congr
          (by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (hδz_pos z hz))] with u hu
            dsimp only [Function.comp_apply]
            exact hdet_z z hz u hu)
      have h1' : (fun u ↦ J (mkT2 u)) (az z hz) ∈ Ioo (J z - η) (J z + η) := by
        dsimp only
        rw [haz_mk z hz]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨rz₀, hrz₀_pos, hrz₀_sub⟩ :=
        Metric.mem_nhds_iff.mp (hcat.eventually (isOpen_Ioo.mem_nhds h1'))
      refine ⟨min rz₀ (δz z hz), lt_min hrz₀_pos (hδz_pos z hz), min_le_right _ _, fun u hu ↦ ?_⟩
      have hmem := hrz₀_sub (ball_subset_ball (min_le_left _ _) hu)
      exact ⟨hmem.1.le, hmem.2.le⟩
    choose rz hrz_pos hrz_le hJ_bound using hball_z
    let Rz : T2 → Set T2 :=
      fun z ↦ if hz : z ∈ hfin.toFinset then f '' (mkT2 '' ball (az z hz) (rz z hz)) else univ
    let V₁ : Set T2 := V₀ ∩ (⋂ z ∈ hfin.toFinset, Rz z)
    have hV₁_open : IsOpen V₁ := hV₀_open.inter (isOpen_biInter_finset fun z hz ↦ by
      simp only [Rz, dite_eq_left hz]
      rw [himg_ball z hz (hrz_le z hz)]
      exact isOpenQuotientMap_torusMk.isOpenMap _
        ((ez z hz).isOpen_image_of_subset_source isOpen_ball ((ball_subset_ball (hrz_le z
          hz)).trans (hez_src z hz))))
    have hy_V₁ : y ∈ V₁ := ⟨hy_V₀, mem_iInter₂.mpr fun z hz ↦ by
      simp only [Rz, dite_eq_left hz]
      exact ⟨z, ⟨az z hz, mem_ball_self (hrz_pos z hz), haz_mk z hz⟩,
        by simpa using (hfin.mem_toFinset.mp hz)⟩⟩
    obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.mem_nhds_iff.mp
      ((continuous_torusMk.continuousAt (x := (by₀ : R2))).preimage_mem_nhds
        (by change V₁ ∈ 𝓝 (mkT2 by₀); rw [hby₀_mk]; exact hV₁_open.mem_nhds hy_V₁))
    let ε := min (ε₀ / 2) (1 / 8)
    have hε_lt : ε < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
    let Tε : Set R2 := ball by₀ ε
    let Bε : Set T2 := mkT2 '' Tε
    obtain ⟨hBε_meas, hBε_vol⟩ :=
      torusMk_volume_image_ball (ball_subset_ball hε_lt.le) isOpen_ball.measurableSet
    have hBε_pos : 0 < volT2 Bε := by
      rw [hBε_vol]
      exact measure_ball_pos volume by₀ (lt_min (by positivity) (by positivity))
    have hBε_top : volT2 Bε < ⊤ := measure_lt_top _ _
    have hBε_sub_V₁ : Bε ⊆ V₁ := by
      rintro _ ⟨v, hv, rfl⟩
      exact hε₀_sub (ball_subset_ball ((min_le_left _ _).trans (by linarith)) hv)
    have hvol_sum : volT2 Bε = ∑ z ∈ hfin.toFinset, volT2 (Wz z ∩ f ⁻¹' Bε) := by
      have hpre_union : f ⁻¹' Bε = ⋃ z ∈ hfin.toFinset, (Wz z ∩ f ⁻¹' Bε) := by
        ext w
        simp only [mem_preimage, mem_iUnion, mem_inter_iff]
        refine ⟨fun hwf ↦ ?_, fun ⟨z, _, _, hwf⟩ ↦ hwf⟩
        by_contra hnot
        push Not at hnot
        exact (hBε_sub_V₁ hwf).1.2 ⟨w, fun hmem ↦ by
          simp only [mem_iUnion, exists_prop] at hmem
          obtain ⟨z, hz, hwz⟩ := hmem
          exact hnot z hz hwz hwf, rfl⟩
      calc volT2 Bε = volT2 (f ⁻¹' Bε) :=
        (hmp.measure_preimage hBε_meas.nullMeasurableSet).symm
        _ = volT2 (⋃ z ∈ hfin.toFinset, (Wz z ∩ f ⁻¹' Bε)) := congrArg _ hpre_union
        _ = ∑ z ∈ hfin.toFinset, volT2 (Wz z ∩ f ⁻¹' Bε) := measure_biUnion_finset
              (fun z₁ hz₁ z₂ hz₂ hne ↦
                (hWz_disj z₁ hz₁ z₂ hz₂ hne).mono inter_subset_left inter_subset_left)
              fun z hz ↦ (hWz_open z hz).measurableSet.inter (hcd.continuous.measurable hBε_meas)
    have hpiece : ∀ z (hz : z ∈ hfin.toFinset),
        (J z - η) * (volT2 (Wz z ∩ f ⁻¹' Bε)).toReal ≤ (volT2 Bε).toReal ∧
        (volT2 Bε).toReal ≤ (J z + η) * (volT2 (Wz z ∩ f ⁻¹' Bε)).toReal := fun z hz ↦ by
      let Sz : Set R2 := ball (az z hz) (rz z hz) ∩ (ez z hz) ⁻¹' Tε
      have hSz_meas : MeasurableSet Sz := (((ez z hz).continuousOn.mono
        ((ball_subset_ball (hrz_le z hz)).trans (hez_src z hz))).isOpen_inter_preimage isOpen_ball
          isOpen_ball).measurableSet
      have hSz_sub : Sz ⊆ ball (az z hz) (1 / 4) :=
        inter_subset_left.trans ((ball_subset_ball (hrz_le z hz)).trans (ball_subset_ball (hδz_lt z
          hz).le))
      have hRz_inv : ∀ v ∈ Tε, ∃ u' ∈ ball (az z hz) (rz z hz), ez z hz u' = v := fun v hv ↦ by
        have hmem_Rz := mem_iInter₂.mp (hBε_sub_V₁ ⟨v, hv, rfl⟩).2 z hz
        simp only [Rz, dite_eq_left hz, mem_image] at hmem_Rz
        obtain ⟨_, ⟨u', hu', rfl⟩, hfw'⟩ := hmem_Rz
        have hu'δ := ball_subset_ball (hrz_le z hz) hu'
        refine ⟨u', hu',
          torusMk_inj_of_mem_ball_quarter (hez_tgt z hz ((ez z hz).map_source (hez_src z hz hu'δ)))
          (ball_subset_ball hε_lt.le hv) (by rw [← hfe_z z hz u' hu'δ, hfw'])⟩
      have hWz_eq : Wz z ∩ f ⁻¹' Bε = mkT2 '' Sz := by
        ext w
        simp only [Wz, dite_eq_left hz, mem_inter_iff, mem_image, mem_preimage, Sz, Tε]
        refine ⟨?_, fun ⟨u, ⟨hu_r, hu_T⟩, hwu⟩ ↦ ?_⟩
        · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, hfv⟩⟩
          obtain ⟨u', hu', heu'⟩ := hRz_inv v hv
          have hu'δ := ball_subset_ball (hrz_le z hz) hu'
          have hu_eq : u = u' := (ez z hz).injOn (hez_src z hz hu) (hez_src z hz hu'δ)
            (torusMk_inj_of_mem_ball_quarter (hez_tgt z hz ((ez z hz).map_source (hez_src z hz hu)))
              (hez_tgt z hz ((ez z hz).map_source (hez_src z hz hu'δ))) (by rw [← hfe_z z hz u hu,
                heu', hfv]))
          exact ⟨u, ⟨hu_eq ▸ hu', by rw [hu_eq, heu']; exact hv⟩, rfl⟩
        · have huδ := ball_subset_ball (hrz_le z hz) hu_r
          refine ⟨⟨u, huδ, hwu⟩, ?_⟩
          rw [← hwu, hfe_z z hz u huδ]
          exact ⟨ez z hz u, hu_T, rfl⟩
      have hjac : (∫⁻ u in Sz, ENNReal.ofReal |(fderiv ℝ (ez z hz) u).det| ∂volR2) = volR2 Tε := by
        have hez_img : (ez z hz) '' Sz = Tε := by
          ext v
          refine ⟨fun ⟨u, ⟨_, huT⟩, h⟩ ↦ h ▸ huT, fun hv ↦ ?_⟩
          obtain ⟨u', hu', heu'⟩ := hRz_inv v hv
          exact ⟨u', ⟨hu', by change ez z hz u' ∈ Tε; rw [heu']; exact hv⟩, heu'⟩
        rw [← hez_img]
        refine lintegral_abs_det_fderiv_eq_addHaar_image (μ := volR2) hSz_meas (fun u hu ↦ ?_)
          ((ez z hz).injOn.mono (inter_subset_left.trans ((ball_subset_ball (hrz_le z hz)).trans
            (hez_src z hz))))
        exact (((hcd_z z hz).contDiffAt (isOpen_ball.mem_nhds
          (ball_subset_ball (hrz_le z hz) hu.1))).differentiableAt
            one_ne_zero).hasFDerivAt.hasFDerivWithinAt
      have hSz_vol := hWz_eq ▸ (torusMk_volume_image_ball hSz_sub hSz_meas).2
      have hSz_fin : volR2 Sz < ⊤ := (measure_mono hSz_sub).trans_lt measure_ball_lt_top
      have hlower_real := ENNReal.toReal_mono measure_ball_lt_top.ne
        (show ENNReal.ofReal (J z - η) * volR2 Sz ≤ volR2 Tε by
          rw [← hjac, ← setLIntegral_const]
          refine setLIntegral_mono' hSz_meas fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
          rw [hdet_z z hz u (ball_subset_ball (hrz_le z hz) hu.1)]
          exact (hJ_bound z hz u hu.1).1)
      have hupper_real := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSz_fin.ne)
        (show volR2 Tε ≤ ENNReal.ofReal (J z + η) * volR2 Sz by
          rw [← hjac, ← setLIntegral_const]
          refine setLIntegral_mono' hSz_meas fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
          rw [hdet_z z hz u (ball_subset_ball (hrz_le z hz) hu.1)]
          exact (hJ_bound z hz u hu.1).2)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hη_lt z hz]), ← hSz_vol,
        ← hBε_vol] at hlower_real
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hη, hη_lt z hz]), ← hSz_vol,
        ← hBε_vol] at hupper_real
      exact ⟨hlower_real, hupper_real⟩
    have hBε_real_pos : 0 < (volT2 Bε).toReal := ENNReal.toReal_pos hBε_pos.ne' hBε_top.ne
    have hvol_sum_real : (volT2 Bε).toReal =
      ∑ z ∈ hfin.toFinset, (volT2 (Wz z ∩ f ⁻¹' Bε)).toReal := by
      rw [hvol_sum, ENNReal.toReal_sum]
      exact fun z _ ↦ ((measure_mono inter_subset_right).trans_lt
        (by rw [hmp.measure_preimage hBε_meas.nullMeasurableSet]; exact hBε_top)).ne
    have hsum1 := Finset.sum_le_sum fun z hz ↦ show (volT2 Bε).toReal * (J z + η)⁻¹ ≤
        (volT2 (Wz z ∩ f ⁻¹' Bε)).toReal by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith [hη, hη_lt z hz] : 0 < J z + η), mul_comm]
      exact (hpiece z hz).2
    have hsum2 := Finset.sum_le_sum fun z hz ↦ show (volT2 (Wz z ∩ f ⁻¹' Bε)).toReal ≤
        (volT2 Bε).toReal * (J z - η)⁻¹ by
      rw [← div_eq_mul_inv, le_div_iff₀ (by linarith [hη_lt z hz] : 0 < J z - η), mul_comm]
      exact (hpiece z hz).1
    rw [← Finset.mul_sum, ← hvol_sum_real] at hsum1 hsum2
    exact ⟨le_of_mul_le_mul_left (by simpa using hsum1) hBε_real_pos,
      le_of_mul_le_mul_left (by simpa using hsum2) hBε_real_pos⟩
  have hne : hfin.toFinset.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h1 := (hsandwich 1 zero_lt_one (by simp [hempty])).2
    simp [hempty] at h1
    linarith
  let Jmin := hfin.toFinset.inf' hne J
  have hJmin_pos : 0 < Jmin := (Finset.lt_inf'_iff hne).mpr fun z _ ↦ hJ_pos z
  let S := ∑ z ∈ hfin.toFinset, (J z)⁻¹
  have hlim : ∀ (σ ε : ℝ), 0 < ε → ∃ η : ℝ, 0 < η ∧ (∀ z ∈ hfin.toFinset, η < J z) ∧
      |(∑ z ∈ hfin.toFinset, (J z + σ * η)⁻¹) - S| < ε := fun σ ε hε ↦ by
    have htend : Tendsto (fun η : ℝ ↦ ∑ z ∈ hfin.toFinset, (J z + σ * η)⁻¹) (𝓝 0) (𝓝 S) := by
      dsimp only [S]
      induction hfin.toFinset using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have ht0 : Tendsto (fun η : ℝ ↦ (J a + σ * η)⁻¹) (𝓝 0) (𝓝 (J a)⁻¹) := by
          have hne0 : J a + σ * 0 ≠ 0 := by simpa using (hJ_pos a).ne'
          simpa using ((tendsto_const_nhds (x := J a)).add
            ((tendsto_const_nhds (x := σ)).mul tendsto_id)).inv₀ hne0
        exact ht0.add ih
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
      Metric.eventually_nhds_iff.mp (tendsto_nhds.mp htend ε hε)
    let η := min (δ₁ / 2) (Jmin / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    refine ⟨η, hη_pos, fun z hz ↦
      (min_le_right _ _).trans_lt ((half_lt_self hJmin_pos).trans_le (Finset.inf'_le J hz)), ?_⟩
    simpa [Real.dist_eq] using hδ₁_sub (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos))
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    obtain ⟨η, hη_pos, hη_lt, hdist⟩ := hlim 1 (S - 1) (by linarith)
    rw [one_mul, abs_lt] at hdist
    have := (hsandwich η hη_pos hη_lt).1
    linarith
  · by_contra hlt
    push Not at hlt
    obtain ⟨η, hη_pos, hη_lt, hdist⟩ := hlim (-1) (1 - S) (by linarith)
    rw [← show (∑ z ∈ hfin.toFinset, (J z - η)⁻¹) = ∑ z ∈ hfin.toFinset, (J z + -1 * η)⁻¹ by
      simp [sub_eq_add_neg], abs_lt] at hdist
    have := (hsandwich η hη_pos hη_lt).2
    linarith

/-- For any non-bijective conservative `C^1` covering endomorphism
`f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)`, the Jacobian determinant satisfies a uniform
lower bound `∃ d₀ : ℝ, 1 < d₀ ∧ ∀ y, d₀ ≤ |det D_y f|`. -/
theorem exists_absDet_gt_one_of_isCoveringMap_not_bijective
    {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hcd : ContMDiff (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) 1 f)
    (hbij : ∀ x : UnitAddTorus (Fin 2),
      Function.Bijective
        (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) f x))
    (hmp : MeasurePreserving f (volume : Measure (UnitAddTorus (Fin 2)))
      (volume : Measure (UnitAddTorus (Fin 2))))
    (hf_nbij : ¬ Function.Bijective f) :
    ∃ d₀ : ℝ, 1 < d₀ ∧
      ∀ y : UnitAddTorus (Fin 2),
        d₀ ≤ |(mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
          f y).toLinearMap.det| := by
  obtain ⟨d_min, d_max, hd_min_pos, hd_bounds⟩ := exists_absDet_bounds_fin_two hcd hbij
  have hcov : IsCoveringMap f := isCoveringMap_of_contMDiff_bijective hcd hbij
  have hd_max_ge2 : 2 ≤ d_max := by
    have hfin := finite_fiber_of_isCoveringMap hcov (0 : T2)
    have hcard := two_le_ncard_fiber_of_isCoveringMap_not_bijective hcov hf_nbij (0 : T2)
    have hsum1 := sum_inv_abs_det_mfderiv_fiber hcd hbij hmp (0 : T2)
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum1
    have hfin_ge : 2 ≤ hfin.toFinset.card := by
      rwa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hd_max_pos : 0 < d_max := hd_min_pos.trans_le ((hd_bounds 0).1.trans (hd_bounds 0).2)
    have hle : (hfin.toFinset.card : ℝ) * d_max⁻¹ ≤ 1 := by
      calc (hfin.toFinset.card : ℝ) * d_max⁻¹
          = ∑ _z ∈ hfin.toFinset, d_max⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ hfin.toFinset, (torusAbsDet f z)⁻¹ := Finset.sum_le_sum fun z _ ↦
            inv_anti₀ (hd_min_pos.trans_le (hd_bounds z).1) (hd_bounds z).2
        _ = 1 := hsum1
    have h2 : (2 : ℝ) * d_max⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hfin_ge) (inv_nonneg.mpr hd_max_pos.le)).trans
        hle
    rw [← div_eq_mul_inv, div_le_one hd_max_pos] at h2
    exact h2
  have hden_pos : 0 < 1 - d_max⁻¹ := by
    have : d_max⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    linarith
  have hden_lt : 1 - d_max⁻¹ < 1 := by
    have : 0 < d_max⁻¹ := inv_pos.mpr (by linarith)
    linarith
  refine ⟨(1 - d_max⁻¹)⁻¹, (one_lt_inv₀ hden_pos).mpr hden_lt, fun y ↦ ?_⟩
  let x := f y
  have hfin := finite_fiber_of_isCoveringMap hcov x
  have hcard := two_le_ncard_fiber_of_isCoveringMap_not_bijective hcov hf_nbij x
  have hy_mem : y ∈ hfin.toFinset := hfin.mem_toFinset.mpr rfl
  have hex_other : ∃ z ∈ hfin.toFinset, z ≠ y := by
    by_contra! hall
    have hsub : hfin.toFinset ⊆ {y} := fun z hz ↦ Finset.mem_singleton.mpr (hall z hz)
    have hle1 := Finset.card_le_card hsub
    rw [Finset.card_singleton, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset] at hle1
    omega
  obtain ⟨z, hz_mem, hzy⟩ := hex_other
  have hpair_sub : ({y, z} : Finset T2) ⊆ hfin.toFinset := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hy_mem
    · rw [Finset.mem_singleton] at hw'
      exact hw' ▸ hz_mem
  have hsum1 := sum_inv_abs_det_mfderiv_fiber hcd hbij hmp x
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum1
  have hpair_le : (torusAbsDet f y)⁻¹ + (torusAbsDet f z)⁻¹ ≤ 1 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w ↦ (torusAbsDet f w)⁻¹)
      hpair_sub fun w _ _ ↦ inv_nonneg.mpr (abs_nonneg _)
    rw [Finset.sum_pair hzy.symm] at hle
    exact hle.trans_eq hsum1
  have hz_inv : d_max⁻¹ ≤ (torusAbsDet f z)⁻¹ :=
    inv_anti₀ (hd_min_pos.trans_le (hd_bounds z).1) (hd_bounds z).2
  have hy_inv_le : (torusAbsDet f y)⁻¹ ≤ 1 - d_max⁻¹ := by linarith
  exact (inv_le_comm₀ (hd_min_pos.trans_le (hd_bounds y).1) hden_pos).mp hy_inv_le

/-! ### 2. Change-of-variables fiber-sum integral transfer -/

/-- **Jacobian fiber-sum change-of-variables formula on `UnitAddTorus (Fin 2)`**: for any `C^1`
local diffeomorphism `g : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)` and any bounded measurable
observable `φ : UnitAddTorus (Fin 2) → ℝ`,
`∫ y, φ y ∂volume = ∫ x, (∑ᶠ y ∈ g ⁻¹' {x}, φ y / |det D_y g|) ∂volume`. -/
theorem integral_eq_integral_finsum_fiber_div_absDet
    {g : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hcd : ContMDiff (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) 1 g)
    (hbij : ∀ y : UnitAddTorus (Fin 2),
      Function.Bijective
        (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) g y))
    {φ : UnitAddTorus (Fin 2) → ℝ} (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ C : ℝ, ∀ y : UnitAddTorus (Fin 2), |φ y| ≤ C) :
    ∫ y : UnitAddTorus (Fin 2), φ y ∂(volume : Measure (UnitAddTorus (Fin 2))) =
      ∫ x : UnitAddTorus (Fin 2),
        (∑ᶠ y ∈ g ⁻¹' {x},
          φ y / |(mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
            g y).toLinearMap.det|) ∂(volume : Measure (UnitAddTorus (Fin 2))) := by
  classical
  obtain ⟨C₀, hC₀⟩ := hφ_bdd
  let C : ℝ := max C₀ 0
  have hC : ∀ y, |φ y| ≤ C := fun y ↦ (hC₀ y).trans (le_max_left _ _)
  obtain ⟨d_min, _, hd_min_pos, hd_bounds⟩ := exists_absDet_bounds_fin_two hcd hbij
  have hφ_int : Integrable φ volT2 :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable C (Eventually.of_forall fun y ↦ hC y)
  have hcov : IsCoveringMap g := isCoveringMap_of_contMDiff_bijective hcd hbij
  choose a b δ e hδ_pos hδ_lt ha_mk _ he_src he_tgt hcd_e hge hdf using
    exists_local_chart_diffeo_fin_two hcd hbij
  let W : T2 → Set T2 := fun z ↦ mkT2 '' ball (a z) (δ z)
  have hW_open : ∀ z : T2, IsOpen (W z) := fun z ↦
    isOpenQuotientMap_torusMk.isOpenMap _ isOpen_ball
  have hz_W : ∀ z : T2, z ∈ W z := fun z ↦ ⟨a z, mem_ball_self (hδ_pos z), ha_mk z⟩
  obtain ⟨T, hT_cov⟩ :=
    isCompact_univ.elim_finite_subcover W hW_open fun y _ ↦ mem_iUnion.mpr ⟨y, hz_W y⟩
  let pts : Fin T.card → T2 := fun k ↦ (T.equivFin.symm k).val
  let m : ℕ := T.card
  let Q : Fin m → Set T2 := fun k ↦ W (pts k) \ ⋃ j ∈ Finset.Iio k, W (pts j)
  have hQ_meas : ∀ k : Fin m, MeasurableSet (Q k) := fun k ↦
    (hW_open (pts k)).measurableSet.diff
      (MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ ↦ (hW_open (pts j)).measurableSet)
  have hQ_sub : ∀ k : Fin m, Q k ⊆ W (pts k) := fun _ ↦ sdiff_subset
  have hQ_disj : Pairwise (Disjoint on Q) := fun j k hne ↦ by
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · refine Set.disjoint_left.mpr fun x hxj hxk ↦ hxk.2 ?_
      exact mem_biUnion (Finset.mem_Iio.mpr hjk) (hQ_sub j hxj)
    · refine Set.disjoint_right.mpr fun x hxk hxj ↦ hxj.2 ?_
      exact mem_biUnion (Finset.mem_Iio.mpr hkj) (hQ_sub k hxk)
  have hQ_univ : (⋃ k : Fin m, Q k) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨z, hzT, hxz⟩ := mem_iUnion₂.mp (hT_cov (mem_univ x))
    let k₀ : Fin m := T.equivFin ⟨z, hzT⟩
    have hpts_k₀ : pts k₀ = z := by simp [pts, k₀]
    let S_idx : Finset (Fin m) := Finset.univ.filter fun j ↦ x ∈ W (pts j)
    have hS_ne : S_idx.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, by
      rw [hpts_k₀]
      exact hxz⟩⟩
    let k_min := S_idx.min' hS_ne
    refine ⟨k_min, (Finset.mem_filter.mp (Finset.min'_mem S_idx hS_ne)).2, ?_⟩
    intro hmem
    obtain ⟨j, hj_lt, hxj⟩ := mem_iUnion₂.mp hmem
    have hj_mem : j ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
    have := Finset.min'_le S_idx j hj_mem
    exact (Finset.mem_Iio.mp hj_lt).not_ge this
  have hsetInt_mk : ∀ (c : R2) {U : Set R2}, U ⊆ ball c (1 / 4) → MeasurableSet U →
      ∀ (ψ₀ : T2 → ℝ),
        ∫ x in mkT2 '' U, ψ₀ x ∂volT2 = ∫ v in U, ψ₀ (mkT2 v) ∂volR2 := by
    intro c U hU_sub hU_meas ψ₀
    let B : Set R2 := ball c (1 / 4)
    have hB_open : IsOpen B := isOpen_ball
    have hemb_B : MeasurableEmbedding (Subtype.val : B → R2) :=
      MeasurableEmbedding.subtypeVal hB_open.measurableSet
    have hemb_mk : IsOpenEmbedding (B.domRestrict mkT2) :=
      IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_torusMk.comp continuous_subtypeVal)
        (fun ⟨u₁, h1⟩ ⟨u₂, h2⟩ h ↦ Subtype.ext (torusMk_inj_of_mem_ball_quarter h1 h2 h))
        (isOpenQuotientMap_torusMk.isOpenMap.domRestrict hB_open)
    let μB : Measure B := volR2.comap Subtype.val
    let νB : Measure T2 := volT2.restrict (mkT2 '' B)
    have hmp_sub : MeasurePreserving (Subtype.val : B → R2) μB (volR2.restrict B) := by
      refine ⟨continuous_subtypeVal.measurable, Measure.ext fun A hA ↦ ?_⟩
      rw [Measure.map_apply continuous_subtypeVal.measurable hA,
        Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hs ↦ hemb_B.measurableSet_image.mpr hs) _ (continuous_subtypeVal.measurable hA),
        Measure.restrict_apply hA]
      congr 1
      ext u
      simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right,
        mem_inter_iff]
      exact ⟨fun ⟨huB, huA⟩ ↦ ⟨huA, huB⟩, fun ⟨huA, huB⟩ ↦ ⟨huB, huA⟩⟩
    have hmp_mk : MeasurePreserving (B.domRestrict mkT2) μB νB := by
      refine ⟨hemb_mk.continuous.measurable, Measure.ext fun A hA ↦ ?_⟩
      rw [Measure.map_apply hemb_mk.continuous.measurable hA,
        Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hs ↦ hemb_B.measurableSet_image.mpr hs) _ (hemb_mk.continuous.measurable hA),
        Measure.restrict_apply hA]
      let S' : Set R2 := Subtype.val '' ((B.domRestrict mkT2) ⁻¹' A)
      have hS'_sub : S' ⊆ B := by rintro _ ⟨⟨u, hu⟩, _, rfl⟩; exact hu
      have hS'_meas : MeasurableSet S' :=
        hemb_B.measurableSet_image.mpr (hemb_mk.continuous.measurable hA)
      have himg_S' : mkT2 '' S' = A ∩ (mkT2 '' B) := by
        ext y
        constructor
        · rintro ⟨u, ⟨⟨v, hvB⟩, hvA, rfl⟩, rfl⟩
          exact ⟨hvA, v, hvB, rfl⟩
        · rintro ⟨hyA, v, hvB, rfl⟩
          exact ⟨v, ⟨⟨v, hvB⟩, hyA, rfl⟩, rfl⟩
      rw [← himg_S']
      exact (torusMk_volume_image_ball hS'_sub hS'_meas).2.symm
    have hmkU_meas : MeasurableSet (mkT2 '' U) :=
      (torusMk_volume_image_ball hU_sub hU_meas).1
    have hmkU_sub : mkT2 '' U ⊆ mkT2 '' B := image_mono hU_sub
    have hpre_mk : (B.domRestrict mkT2) ⁻¹' (mkT2 '' U) = Subtype.val ⁻¹' U := by
      ext ⟨u, huB⟩
      simp only [mem_preimage, domRestrict_apply, mem_image]
      exact ⟨fun ⟨v, hvU, hvu⟩ ↦ (torusMk_inj_of_mem_ball_quarter (hU_sub hvU) huB hvu) ▸ hvU,
        fun huU ↦ ⟨u, huU, rfl⟩⟩
    have h1 := (hmp_mk.setIntegral_preimage_emb hemb_mk.measurableEmbedding ψ₀ (mkT2 '' U)).symm
    have h2 := (hmp_sub.setIntegral_preimage_emb hemb_B (fun v ↦ ψ₀ (mkT2 v)) U).symm
    have hres_mk : νB.restrict (mkT2 '' U) = volT2.restrict (mkT2 '' U) := by
      dsimp [νB]
      rw [Measure.restrict_restrict hmkU_meas, inter_eq_left.mpr hmkU_sub]
    have hres_sub : (volR2.restrict B).restrict U = volR2.restrict U := by
      rw [Measure.restrict_restrict hU_meas, inter_eq_left.mpr hU_sub]
    change ∫ x, ψ₀ x ∂(νB.restrict (mkT2 '' U)) = _ at h1
    change ∫ v, ψ₀ (mkT2 v) ∂((volR2.restrict B).restrict U) = _ at h2
    rw [hres_mk, hpre_mk] at h1
    rw [hres_sub] at h2
    exact h1.trans h2.symm
  let Sk : Fin m → Set R2 := fun k ↦ ball (a (pts k)) (δ (pts k)) ∩ mkT2 ⁻¹' Q k
  let Tk : Fin m → Set R2 := fun k ↦ (e (pts k)) '' Sk k
  let ψ : Fin m → T2 → ℝ := fun k x ↦ ∑ᶠ y ∈ g ⁻¹' {x} ∩ Q k, φ y / torusAbsDet g y
  have hpiece_eq : ∀ k : Fin m, Integrable (ψ k) volT2 ∧
      ∫ x, ψ k x ∂volT2 = ∫ y in Q k, φ y ∂volT2 := fun k ↦ by
    let z := pts k
    let ez := e z
    have hSk_sub : Sk k ⊆ ball (a z) (1 / 4) :=
      inter_subset_left.trans (ball_subset_ball (hδ_lt z).le)
    have hSk_src : Sk k ⊆ ez.source := inter_subset_left.trans (he_src z)
    have hSk_meas : MeasurableSet (Sk k) :=
      isOpen_ball.measurableSet.inter (continuous_torusMk.measurable (hQ_meas k))
    have hQk_eq : Q k = mkT2 '' Sk k := by
      ext y
      refine ⟨fun hy ↦ ?_, ?_⟩
      · obtain ⟨u, hu, rfl⟩ := hQ_sub k hy
        exact ⟨u, ⟨hu, hy⟩, rfl⟩
      · rintro ⟨u, ⟨_, huQ⟩, rfl⟩
        exact huQ
    have hTk_sub : Tk k ⊆ ball (b z) (1 / 4) := by
      refine (image_mono hSk_src).trans ?_
      rw [ez.image_source_eq_target]
      exact he_tgt z
    have hTk_eq : Tk k = ez.target ∩ ez.symm ⁻¹' Sk k := by
      ext v
      refine ⟨?_, fun ⟨hv_tgt, hv_pre⟩ ↦ ⟨ez.symm v, hv_pre, ez.right_inv hv_tgt⟩⟩
      rintro ⟨u, hu, rfl⟩
      refine ⟨ez.map_source (hSk_src hu), ?_⟩
      change ez.symm (ez u) ∈ Sk k
      rwa [ez.left_inv (hSk_src hu)]
    have hTk_meas : MeasurableSet (Tk k) := by
      rw [hTk_eq, show ez.target ∩ ez.symm ⁻¹' Sk k =
          Subtype.val '' ((ez.target.domRestrict ez.symm) ⁻¹' Sk k) by
        ext v
        exact ⟨fun ⟨hv1, hv2⟩ ↦ ⟨⟨v, hv1⟩, hv2, rfl⟩,
          fun ⟨⟨w, hw1⟩, hw2, hwv⟩ ↦ hwv ▸ ⟨hw1, hw2⟩⟩]
      have hemb_t : MeasurableEmbedding (Subtype.val : ez.target → R2) :=
        MeasurableEmbedding.subtypeVal ez.open_target.measurableSet
      exact hemb_t.measurableSet_image.mpr
        ((continuousOn_iff_continuous_domRestrict.mp ez.continuousOn_symm).measurable hSk_meas)
    let invz : R2 → R2 := ez.target.piecewise ez.symm (fun _ ↦ 0)
    have hinvz_meas : Measurable invz :=
      ez.continuousOn_symm.measurable_piecewise continuous_const.continuousOn
        ez.open_target.measurableSet
    let χ : R2 → ℝ := (Tk k).indicator fun v ↦
      φ (mkT2 (invz v)) / |(fderiv ℝ ez (invz v)).det|
    have hχ_meas : Measurable χ := by
      have hnum : Measurable fun v ↦ φ (mkT2 (invz v)) :=
        hφ_meas.comp (continuous_torusMk.measurable.comp hinvz_meas)
      have hden : Measurable fun v ↦ |(fderiv ℝ ez (invz v)).det| :=
        continuous_abs.measurable.comp
          (ContinuousLinearMap.continuous_det.measurable.comp
            ((measurable_fderiv ℝ ez).comp hinvz_meas))
      exact (hnum.div hden).indicator hTk_meas
    have hψ_on : ∀ v ∈ Tk k, ψ k (mkT2 v) = χ v := fun v hv ↦ by
      obtain ⟨u, hu, rfl⟩ := hv
      have hu_src := hSk_src hu
      have hu_ball : u ∈ ball (a z) (δ z) := hu.1
      have hy₀_mem : mkT2 u ∈ g ⁻¹' {mkT2 (ez u)} ∩ Q k :=
        ⟨hge z u hu_ball, hu.2⟩
      have hfib_eq : g ⁻¹' {mkT2 (ez u)} ∩ Q k = {mkT2 u} := by
        ext y
        refine ⟨fun ⟨hyg, hyQ⟩ ↦ ?_, fun hy ↦ hy.symm ▸ hy₀_mem⟩
        obtain ⟨u', hu', rfl⟩ := hQk_eq ▸ hyQ
        have hmk : mkT2 (ez u') = mkT2 (ez u) :=
          (hge z u' hu'.1).symm.trans hyg
        have heq_e : ez u' = ez u := torusMk_inj_of_mem_ball_quarter
          (he_tgt z (ez.map_source (hSk_src hu'))) (he_tgt z (ez.map_source hu_src)) hmk
        exact congrArg mkT2 (ez.injOn (hSk_src hu') hu_src heq_e)
      have hinvz_eq : invz (ez u) = u := by
        change ez.target.piecewise ez.symm (fun _ ↦ 0) (ez u) = u
        rw [piecewise_eq_of_mem _ _ _ (ez.map_source hu_src), ez.left_inv hu_src]
      have hdet_eq : |(fderiv ℝ ez u).det| = torusAbsDet g (mkT2 u) :=
        congrArg (fun L : R2 →L[ℝ] R2 ↦ |L.toLinearMap.det|) (hdf z u hu_ball)
      have hmem_T : (e (pts k)) u ∈ Tk k := mem_image_of_mem (e (pts k)) hu
      dsimp only [ψ]
      rw [hfib_eq, finsum_mem_singleton]
      change φ (mkT2 u) / torusAbsDet g (mkT2 u) = χ (ez u)
      rw [show χ (ez u) = φ (mkT2 (invz (ez u))) / |(fderiv ℝ ez (invz (ez u))).det| from
        indicator_of_mem hmem_T _, hinvz_eq, hdet_eq]
    have hψ_off : ∀ x ∉ mkT2 '' Tk k, ψ k x = 0 := fun x hx ↦ by
      have hemp : g ⁻¹' {x} ∩ Q k = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro y ⟨hyg, hyQ⟩
        obtain ⟨u, hu, rfl⟩ := hQk_eq ▸ hyQ
        exact hx ⟨ez u, mem_image_of_mem ez hu, (hge z u hu.1).symm.trans hyg⟩
      dsimp only [ψ]
      simp [hemp]
    have hψ_bdd : ∀ x : T2, |ψ k x| ≤ C / d_min := fun x ↦ by
      by_cases hx : x ∈ mkT2 '' Tk k
      · obtain ⟨v, hv, rfl⟩ := hx
        obtain ⟨u, hu, rfl⟩ := hv
        have hy₀_mem : mkT2 u ∈ g ⁻¹' {mkT2 (ez u)} ∩ Q k :=
          ⟨hge z u hu.1, hu.2⟩
        have hfib_eq : g ⁻¹' {mkT2 (ez u)} ∩ Q k = {mkT2 u} := by
          ext y
          refine ⟨fun ⟨hyg, hyQ⟩ ↦ ?_, fun hy ↦ hy.symm ▸ hy₀_mem⟩
          obtain ⟨u', hu', rfl⟩ := hQk_eq ▸ hyQ
          have hmk : mkT2 (ez u') = mkT2 (ez u) :=
            (hge z u' hu'.1).symm.trans hyg
          exact congrArg mkT2 (ez.injOn (hSk_src hu') (hSk_src hu)
            (torusMk_inj_of_mem_ball_quarter (he_tgt z (ez.map_source (hSk_src hu')))
              (he_tgt z (ez.map_source (hSk_src hu))) hmk))
        dsimp only [ψ]
        rw [hfib_eq, finsum_mem_singleton, abs_div, abs_abs]
        exact div_le_div₀ (by positivity) (hC (mkT2 u)) hd_min_pos (hd_bounds (mkT2 u)).1
      · rw [hψ_off x hx, abs_zero]
        exact div_nonneg (le_max_right _ _) hd_min_pos.le
    have hψ_meas : Measurable (ψ k) := fun A hA ↦ by
      have hpre_eq : ψ k ⁻¹' A =
          (if (0 : ℝ) ∈ A then (mkT2 '' Tk k)ᶜ else ∅) ∪ mkT2 '' (Tk k ∩ χ ⁻¹' A) := by
        ext x
        simp only [mem_preimage, mem_union, mem_image, mem_inter_iff]
        by_cases hx : x ∈ mkT2 '' Tk k
        · obtain ⟨v, hv, rfl⟩ := hx
          refine ⟨fun hmem ↦ Or.inr ⟨v, ⟨hv, by rwa [← hψ_on v hv]⟩, rfl⟩, ?_⟩
          rintro (h0 | ⟨v', ⟨hv', hv'A⟩, hmk⟩)
          · by_cases hA0 : (0 : ℝ) ∈ A
            · simp only [hA0, ↓reduceIte] at h0
              exact False.elim (h0 ⟨v, hv, rfl⟩)
            · simp only [hA0, ↓reduceIte] at h0
              exact False.elim h0
          · have hv_eq := torusMk_inj_of_mem_ball_quarter (hTk_sub hv') (hTk_sub hv) hmk
            rwa [hψ_on v hv, ← hv_eq]
        · rw [hψ_off x hx]
          refine ⟨fun h0 ↦ Or.inl ?_, ?_⟩
          · simp only [h0, ↓reduceIte]
            exact hx
          · rintro (h0 | ⟨v, ⟨hv, _⟩, rfl⟩)
            · by_cases hA0 : (0 : ℝ) ∈ A
              · exact hA0
              · simp only [hA0, ↓reduceIte] at h0
                exact False.elim h0
            · exact False.elim (hx ⟨v, hv, rfl⟩)
      rw [hpre_eq]
      refine MeasurableSet.union ?_
        (torusMk_volume_image_ball (inter_subset_left.trans hTk_sub)
          (hTk_meas.inter (hχ_meas hA))).1
      split_ifs
      · exact (torusMk_volume_image_ball hTk_sub hTk_meas).1.compl
      · exact MeasurableSet.empty
    have hψ_int : Integrable (ψ k) volT2 :=
      Integrable.of_bound hψ_meas.aestronglyMeasurable (C / d_min) (Eventually.of_forall hψ_bdd)
    refine ⟨hψ_int, ?_⟩
    calc ∫ x, ψ k x ∂volT2
        = ∫ x in mkT2 '' Tk k, ψ k x ∂volT2 :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hψ_off).symm
      _ = ∫ v in Tk k, ψ k (mkT2 v) ∂volR2 := hsetInt_mk (b z) hTk_sub hTk_meas (ψ k)
      _ = ∫ u in Sk k, |(fderiv ℝ ez u).det| • ψ k (mkT2 (ez u)) ∂volR2 := by
          refine integral_image_eq_integral_abs_det_fderiv_smul (μ := volR2) hSk_meas
            (fun u hu ↦ ?_) (ez.injOn.mono hSk_src) (fun v ↦ ψ k (mkT2 v))
          exact (((hcd_e z).contDiffAt (isOpen_ball.mem_nhds hu.1)).differentiableAt
            one_ne_zero).hasFDerivAt.hasFDerivWithinAt
      _ = ∫ u in Sk k, φ (mkT2 u) ∂volR2 := by
          refine setIntegral_congr_fun hSk_meas fun u hu ↦ ?_
          have hinvz_eq : invz (ez u) = u := by
            change ez.target.piecewise ez.symm (fun _ ↦ 0) (ez u) = u
            rw [piecewise_eq_of_mem _ _ _ (ez.map_source (hSk_src hu)), ez.left_inv (hSk_src hu)]
          have hdet_eq : |(fderiv ℝ ez u).det| = torusAbsDet g (mkT2 u) :=
            congrArg (fun L : R2 →L[ℝ] R2 ↦ |L.toLinearMap.det|) (hdf z u hu.1)
          have hdet_ne : |(fderiv ℝ ez u).det| ≠ 0 := by
            rw [hdet_eq]
            exact (hd_min_pos.trans_le (hd_bounds (mkT2 u)).1).ne'
          have hmem_T : (e (pts k)) u ∈ Tk k := mem_image_of_mem (e (pts k)) hu
          rw [hψ_on (ez u) hmem_T]
          change |(fderiv ℝ ez u).det| • χ (ez u) = φ (mkT2 u)
          rw [show χ (ez u) = φ (mkT2 (invz (ez u))) / |(fderiv ℝ ez (invz (ez u))).det| from
            indicator_of_mem hmem_T _, hinvz_eq, smul_eq_mul]
          exact mul_div_cancel₀ _ hdet_ne
      _ = ∫ y in mkT2 '' Sk k, φ y ∂volT2 := (hsetInt_mk (a z) hSk_sub hSk_meas φ).symm
      _ = ∫ y in Q k, φ y ∂volT2 := by rw [← hQk_eq]
  have hsum_eq : ∀ x : T2,
      (∑ᶠ y ∈ g ⁻¹' {x}, φ y / torusAbsDet g y) = ∑ k : Fin m, ψ k x := fun x ↦ by
    have hfin := finite_fiber_of_isCoveringMap hcov x
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have hsub_fin : ∀ k : Fin m, (g ⁻¹' {x} ∩ Q k).Finite := fun k ↦ hfin.subset inter_subset_left
    have hpart : hfin.toFinset = Finset.univ.biUnion fun k ↦ (hsub_fin k).toFinset := by
      ext y
      constructor
      · intro hy
        rw [Finite.mem_toFinset] at hy
        obtain ⟨k, hk⟩ := mem_iUnion.mp (hQ_univ ▸ mem_univ y : y ∈ ⋃ k : Fin m, Q k)
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, (hsub_fin k).mem_toFinset.mpr ⟨hy, hk⟩⟩
      · intro hy
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hy
        exact hfin.mem_toFinset.mpr ((hsub_fin k).mem_toFinset.mp hk).1
    have hdisj_fin : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
        fun k ↦ (hsub_fin k).toFinset := fun k₁ _ k₂ _ hne ↦
      Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
        rw [Finite.mem_toFinset] at hy₁ hy₂
        exact (hQ_disj hne).le_bot ⟨hy₁.2, hy₂.2⟩
    conv_lhs => rw [hpart, Finset.sum_biUnion hdisj_fin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (finsum_mem_eq_finite_toFinset_sum _ (hsub_fin k)).symm
  calc ∫ y : T2, φ y ∂volT2
      = ∫ y in ⋃ k : Fin m, Q k, φ y ∂volT2 := by rw [hQ_univ, setIntegral_univ]
    _ = ∑ k : Fin m, ∫ y in Q k, φ y ∂volT2 :=
        integral_iUnion_fintype hQ_meas hQ_disj fun k ↦ hφ_int.integrableOn
    _ = ∑ k : Fin m, ∫ x, ψ k x ∂volT2 :=
        Finset.sum_congr rfl fun k _ ↦ (hpiece_eq k).2.symm
    _ = ∫ x, (∑ k : Fin m, ψ k x) ∂volT2 :=
        (integral_finsetSum Finset.univ fun k _ ↦ (hpiece_eq k).1).symm
    _ = ∫ x, (∑ᶠ y ∈ g ⁻¹' {x}, φ y / torusAbsDet g y) ∂volT2 := by
        simp_rw [hsum_eq]

end UnitAddTorus
