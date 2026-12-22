module

public import PaperLib.Analysis.StokesOseenExterior.TranslatingSphere.DragLaw

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Three-Dimensional Exterior Stokes Liouville Theorem and Sphere Uniqueness

This module formalizes the three-dimensional spherical flux divergence identity, the exterior
Stokes Liouville theorem, and the exterior uniqueness of Stokes' translating-sphere velocity field:

1. **Three-dimensional annulus divergence identity**
   (`TauCeti.PDE.setIntegral_annulus_pointwiseDiv_three`): for any $C^1$ vector field $W$ on
   $\{x \in \mathbb{R}^3 : \|x\| > a\}$ and $0 < a < r_1 \le R$, the volume integral of
   $\mathrm{div}\,W$ over the annulus $\{r_1 \le \|x\| \le R\}$ equals the outward spherical flux
   difference $\mathrm{Flux}(R) - \mathrm{Flux}(r_1)$.
2. **Exterior Stokes Liouville theorem** (`TauCeti.PDE.exterior_three_stokes_liouville`): any
   homogeneous classical Stokes flow $(w, q)$ on $\{x \in \mathbb{R}^3 : \|x\| > a\}$ with
   $w \in C^1(\{\|x\| \ge a\})$, $q \in C^0(\{\|x\| \ge a\})$, no-slip vanishing on $\|x\| = a$,
   and vanishing subquadratic far-field stress-velocity flux satisfies $D w = 0$ on $\|x\| > a$
   and $w = 0$ on $\|x\| \ge a$.
3. **Exterior uniqueness of Stokes' translating-sphere flow**
   (`TauCeti.PDE.eq_stokesSphereVel_of_exterior_stokes`): any exterior homogeneous classical Stokes
   flow satisfying the no-slip boundary condition and vanishing spherical difference flux agrees
   with `TauCeti.PDE.stokesSphereVel` and its derivative throughout the exterior domain.

## Main declarations

* `TauCeti.PDE.setIntegral_annulus_pointwiseDiv_three`: 3D spherical flux divergence formula on
  annuli $\{r_1 \le \|x\| \le R\}$.
* `TauCeti.PDE.exterior_three_stokes_liouville`: three-dimensional exterior Stokes Liouville
  theorem under vanishing far-field stress-velocity flux.
* `TauCeti.PDE.eq_stokesSphereVel_of_exterior_stokes`: exterior uniqueness of Stokes'
  translating-sphere velocity field `TauCeti.PDE.stokesSphereVel`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

private lemma sphere_three_real_univ :
    (volume : Measure Vec3).toSphere.real Set.univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, ← unitSphereArea_def,
    unitSphereArea_three]

/-! ### 3D spherical flux divergence identity, exterior Liouville theorem, and uniqueness -/

section ExteriorUniqueness

private def sphereInt (f : Vec3 → ℝ) (r : ℝ) : ℝ :=
  ∫ (z : Metric.sphere (0 : Vec3) 1), f (r • (z : Vec3)) ∂(volume : Measure Vec3).toSphere

private def sphereFlux (W : Vec3 → Vec3) (r : ℝ) : ℝ :=
  r ^ 2 * ∫ (z : Metric.sphere (0 : Vec3) 1),
    ⟪W (r • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere

private def sphereFluxDeriv (W : Vec3 → Vec3) (r : ℝ) : ℝ :=
  2 * r * (∫ (z : Metric.sphere (0 : Vec3) 1),
      ⟪W (r • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere) +
    r ^ 2 * (∫ (z : Metric.sphere (0 : Vec3) 1),
      ⟪fderiv ℝ W (r • (z : Vec3)) (z : Vec3), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere)

private def smoothCutoff (r₁ R ε s : ℝ) : ℝ :=
  Real.smoothTransition ((s - r₁) / ε) * Real.smoothTransition ((R - s) / ε)

private lemma contDiff_smoothCutoff (r₁ R ε : ℝ) : ContDiff ℝ ∞ (smoothCutoff r₁ R ε) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε))

private lemma setIntegral_annulus_eq_intervalIntegral_sphere {r₁ R : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁R : r₁ ≤ R) {f : Vec3 → ℝ}
    (hf : ContinuousOn f {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R}) :
    (∫ x in {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R}, f x) = ∫ r in r₁..R, r ^ 2 * sphereInt f r := by
  let A : Set Vec3 := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  have hA_ball : A ⊆ ball (0 : Vec3) (R + 1) :=
    fun _ hx ↦ by rw [mem_ball_zero_iff]; linarith [hx.2]
  have hg_int : IntegrableOn (A.indicator f) (ball 0 (R + 1)) volume :=
    ((hf.integrableOn_compact (isCompact_annulus r₁ R)).integrable_indicator
      (isClosed_annulus r₁ R).measurableSet).integrableOn
  rw [show (∫ x in A, f x) = ∫ x in ball 0 (R + 1), A.indicator f x by
    rw [setIntegral_indicator (isClosed_annulus r₁ R).measurableSet,
      inter_eq_right.mpr hA_ball], TauCeti.setIntegral_ball_zero_eq_integral_Ioo hg_int]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, smul_eq_mul]
  change (∫ s in Ioo 0 (R + 1), s ^ 2 * sphereInt (A.indicator f) s) = _
  have hinner : ∀ s ∈ Ioo (0 : ℝ) (R + 1),
      s ^ 2 * sphereInt (A.indicator f) s =
        (Icc r₁ R).indicator (fun s ↦ s ^ 2 * sphereInt f s) s := by
    intro s hs
    have hmem : ∀ z : Metric.sphere (0 : Vec3) 1, s • (z : Vec3) ∈ A ↔ s ∈ Icc r₁ R := fun z ↦ by
      simp only [A, mem_ofPred_eq, mem_Icc, norm_smul, norm_eq_of_mem_sphere z, mul_one,
        Real.norm_of_nonneg hs.1.le]
    by_cases hsI : s ∈ Icc r₁ R
    · rw [indicator_of_mem hsI]; dsimp only [sphereInt]
      simp_rw [indicator_of_mem ((hmem _).mpr hsI)]
    · rw [indicator_of_notMem hsI]; dsimp only [sphereInt]
      simp_rw [indicator_of_notMem ((not_congr (hmem _)).mpr hsI)]; simp
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, setIntegral_indicator measurableSet_Icc,
    show Ioo (0 : ℝ) (R + 1) ∩ Icc r₁ R = Icc r₁ R from
      inter_eq_right.mpr fun _ hs ↦ ⟨hr₁_pos.trans_le hs.1, by linarith [hs.2]⟩,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr₁R]

private lemma continuousOn_sphereInt_annulus {r₁ R : ℝ} (hr₁_pos : 0 < r₁) {f : Vec3 → ℝ}
    (hf : ContinuousOn f {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R}) :
    ContinuousOn (sphereInt f) (Icc r₁ R) := by
  obtain ⟨C, hC⟩ := (isCompact_annulus r₁ R).exists_bound_of_continuousOn hf
  have hmem : ∀ r ∈ Icc r₁ R, ∀ z : Metric.sphere (0 : Vec3) 1,
      r • (z : Vec3) ∈ {x : Vec3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R} := fun r hr z ↦ by
    simpa [norm_smul, norm_eq_of_mem_sphere z, Real.norm_of_nonneg (hr₁_pos.trans_le hr.1).le]
      using ⟨hr.1, hr.2⟩
  refine continuousOn_of_dominated (bound := fun _ ↦ C)
    (fun r hr ↦ (hf.comp_continuous (continuous_subtypeVal.const_smul r)
      (hmem r hr)).aestronglyMeasurable)
    (fun r hr ↦ ae_of_all _ fun z ↦ hC _ (hmem r hr z)) (integrable_const C)
    (ae_of_all _ fun z ↦ hf.comp (continuous_id.smul continuous_const).continuousOn
      fun r hr ↦ hmem r hr z)

private lemma continuousOn_sphereFlux_annulus {a r₁ R : ℝ} (ha : 0 < a) (har₁ : a < r₁)
    {W : Vec3 → Vec3} (hW : ContDiffOn ℝ 1 W {x | a < ‖x‖}) :
    ContinuousOn (sphereFlux W) (Icc r₁ R) := by
  have hr₁_pos : 0 < r₁ := ha.trans har₁
  let A : Set Vec3 := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  have hf_rad : ContinuousOn (fun x : Vec3 ↦ ⟪W x, ‖x‖⁻¹ • x⟫_ℝ) A :=
    (hW.continuousOn.mono (show A ⊆ {x | a < ‖x‖} from fun _ hx ↦ har₁.trans_le hx.1)).inner
      ((continuous_norm.continuousOn.inv₀ fun _ (hx : r₁ ≤ _ ∧ _) ↦
        (hr₁_pos.trans_le hx.1).ne').smul continuousOn_id)
  refine ((continuousOn_pow 2).mul (continuousOn_sphereInt_annulus hr₁_pos hf_rad)).congr
    fun r hr ↦ ?_
  have hr_pos : 0 < r := hr₁_pos.trans_le hr.1
  exact congrArg (r ^ 2 * ·) (integral_congr_ae (ae_of_all _ fun z ↦ by
    simp [norm_smul, norm_eq_of_mem_sphere z, Real.norm_of_nonneg hr_pos.le,
      inv_smul_smul₀ hr_pos.ne']))

private lemma hasDerivAt_sphereFlux {a r : ℝ} (har : a < r) (ha : 0 < a)
    {W : Vec3 → Vec3} (hW : ContDiffOn ℝ 1 W {x | a < ‖x‖}) :
    HasDerivAt (sphereFlux W) (sphereFluxDeriv W r) r := by
  let Ω : Set Vec3 := {x | a < ‖x‖}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  let δ : ℝ := (r - a) / 2
  have hI_nhds : Icc (r - δ) (r + δ) ∈ 𝓝 r :=
    Icc_mem_nhds (by dsimp [δ]; linarith) (by dsimp [δ]; linarith)
  let K : Set Vec3 := {x | r - δ ≤ ‖x‖ ∧ ‖x‖ ≤ r + δ}
  have hK_Ω : K ⊆ Ω := fun _ hx ↦ by dsimp [K, Ω, δ] at hx ⊢; linarith [hx.1]
  obtain ⟨M, hM⟩ := (isCompact_annulus (r - δ) (r + δ)).exists_bound_of_continuousOn
    ((hW.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hK_Ω)
  have hmem : ∀ s ∈ Icc (r - δ) (r + δ), ∀ z : Metric.sphere (0 : Vec3) 1, s • (z : Vec3) ∈ K :=
    fun s hs z ↦ by
      have hs0 : 0 ≤ s := by dsimp [δ] at hs; linarith [hs.1]
      exact ⟨by simpa [norm_smul, norm_eq_of_mem_sphere z, Real.norm_of_nonneg hs0] using hs.1,
        by simpa [norm_smul, norm_eq_of_mem_sphere z, Real.norm_of_nonneg hs0] using hs.2⟩
  have hr_mem : r ∈ Icc (r - δ) (r + δ) := ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
    (μ := (volume : Measure Vec3).toSphere)
    (F := fun s (z : Metric.sphere (0 : Vec3) 1) ↦ ⟪W (s • (z : Vec3)), (z : Vec3)⟫_ℝ)
    (F' := fun s (z : Metric.sphere (0 : Vec3) 1) ↦
      ⟪fderiv ℝ W (s • (z : Vec3)) (z : Vec3), (z : Vec3)⟫_ℝ)
    (bound := fun _ ↦ M) hI_nhds
    (Filter.Eventually.mono hI_nhds fun s hs ↦
      (((hW.continuousOn.comp_continuous (continuous_subtypeVal.const_smul s)
        fun z ↦ hK_Ω (hmem s hs z)).inner continuous_subtypeVal)).aestronglyMeasurable)
    (((hW.continuousOn.comp_continuous (continuous_subtypeVal.const_smul r)
      fun z ↦ hK_Ω (hmem r hr_mem z)).inner
      continuous_subtypeVal).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((((hW.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp_continuous
      (continuous_subtypeVal.const_smul r) fun z ↦ hK_Ω (hmem r hr_mem z)).clm_apply
      continuous_subtypeVal).inner continuous_subtypeVal).aestronglyMeasurable
    (ae_of_all _ fun z s hs ↦ by
      rw [Real.norm_eq_abs]
      have hcs := (abs_real_inner_le_norm (fderiv ℝ W (s • (z : Vec3)) (z : Vec3)) (z : Vec3)).trans
        (mul_le_mul_of_nonneg_right ((fderiv ℝ W (s • (z : Vec3))).le_opNorm _) (norm_nonneg _))
      rw [norm_eq_of_mem_sphere z, mul_one, mul_one] at hcs
      exact hcs.trans (hM _ (hmem s hs z)))
    (integrable_const M)
    (ae_of_all _ fun z s hs ↦ by
      have hdW := (hW.contDiffAt (hΩ.mem_nhds (hK_Ω (hmem s hs z)))).differentiableAt one_ne_zero
      have hsmul : HasDerivAt (fun t : ℝ ↦ t • (z : Vec3)) (z : Vec3) s := by
        simpa using (hasDerivAt_id s).smul_const (z : Vec3)
      have hcomp := hdW.hasFDerivAt.comp_hasDerivAt s hsmul
      have hin := (innerSL ℝ (z : Vec3)).hasFDerivAt.comp_hasDerivAt s hcomp
      simpa [Function.comp_def, real_inner_comm] using hin)).2
  rw [show sphereFlux W = fun s ↦ s ^ 2 * ∫ (z : Metric.sphere (0 : Vec3) 1),
    ⟪W (s • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere from rfl, sphereFluxDeriv]
  simpa [Nat.cast_ofNat, pow_one] using (hasDerivAt_pow 2 r).fun_mul hd_int

private lemma continuousOn_sphereFluxDeriv {a : ℝ} (ha : 0 < a) {W : Vec3 → Vec3}
    (hW : ContDiffOn ℝ 1 W {x | a < ‖x‖}) :
    ContinuousOn (sphereFluxDeriv W) (Ioi a) := by
  intro r (har : a < r)
  let δ : ℝ := (r - a) / 2
  have hI_nhds : Icc (r - δ) (r + δ) ∈ 𝓝 r :=
    Icc_mem_nhds (by dsimp [δ]; linarith) (by dsimp [δ]; linarith)
  have hr₁_pos : 0 < r - δ := by dsimp [δ]; linarith
  let A : Set Vec3 := {x | r - δ ≤ ‖x‖ ∧ ‖x‖ ≤ r + δ}
  have hA_sub : A ⊆ {x | a < ‖x‖} := fun _ hx ↦ by dsimp [A, δ] at hx ⊢; linarith [hx.1]
  have hΩ : IsOpen {x : Vec3 | a < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hinv : ContinuousOn (fun x : Vec3 ↦ ‖x‖⁻¹ • x) A :=
    (continuous_norm.continuousOn.inv₀ fun _ (hx : r - δ ≤ _ ∧ _) ↦
      (hr₁_pos.trans_le hx.1).ne').smul continuousOn_id
  have hc1 : ContinuousOn (sphereInt fun x ↦ ⟪W x, ‖x‖⁻¹ • x⟫_ℝ) (Icc (r - δ) (r + δ)) :=
    continuousOn_sphereInt_annulus hr₁_pos ((hW.continuousOn.mono hA_sub).inner hinv)
  have hc2 : ContinuousOn (sphereInt fun x ↦ ⟪fderiv ℝ W x (‖x‖⁻¹ • x), ‖x‖⁻¹ • x⟫_ℝ)
      (Icc (r - δ) (r + δ)) :=
    continuousOn_sphereInt_annulus hr₁_pos
      ((((hW.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hA_sub).clm_apply hinv).inner hinv)
  have hcomb : ContinuousOn (sphereFluxDeriv W) (Icc (r - δ) (r + δ)) := by
    refine ((((continuousOn_const (c := (2 : ℝ))).mul continuousOn_id).mul hc1).add
      ((continuousOn_pow 2).mul hc2)).congr fun s hs ↦ ?_
    have hs0 : 0 < s := hr₁_pos.trans_le hs.1
    dsimp only [sphereFluxDeriv, sphereInt, Pi.add_apply, Pi.mul_apply, id_eq]
    congr 2
    · exact integral_congr_ae (ae_of_all _ fun z ↦ by
        simp [norm_smul, norm_eq_of_mem_sphere z, Real.norm_of_nonneg hs0.le,
          inv_smul_smul₀ hs0.ne'])
    · exact integral_congr_ae (ae_of_all _ fun z ↦ by
        simp [norm_smul, norm_eq_of_mem_sphere z, Real.norm_of_nonneg hs0.le,
          inv_smul_smul₀ hs0.ne'])
  exact (hcomb.continuousAt hI_nhds).continuousWithinAt

private lemma smoothTransition_annulus_ibp {a r₁ R ε : ℝ} (ha : 0 < a) (har₁ : a < r₁)
    (hr₁R : r₁ ≤ R) (hε : 0 < ε) {W : Vec3 → Vec3} (hW : ContDiffOn ℝ 1 W {x | a < ‖x‖}) :
    (∫ r in r₁..R, deriv (smoothCutoff r₁ R ε) r * sphereFlux W r) +
      (∫ r in r₁..R, smoothCutoff r₁ R ε r * (r ^ 2 * sphereInt (pointwiseDiv W) r)) = 0 := by
  let Ω : Set Vec3 := {x | a < ‖x‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hr₁_pos : 0 < r₁ := ha.trans har₁
  let A : Set Vec3 := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  have hA_sub : A ⊆ Ω := fun _ hx ↦ har₁.trans_le hx.1
  have hdiv_cont : ContinuousOn (pointwiseDiv W) Ω := continuousOn_pointwiseDiv hΩ_open hW
  have hχ_cd := contDiff_smoothCutoff r₁ R ε
  let Φ : Vec3 → ℝ := fun x ↦ smoothCutoff r₁ R ε ‖x‖
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_iff_contDiffAt.mpr fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : Vec3) hr₁_pos] with y hy
      rw [mem_ball_zero_iff] at hy
      have hnp : (‖y‖ - r₁) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      simp [Φ, smoothCutoff, Real.smoothTransition.zero_of_nonpos hnp]
    · exact hχ_cd.contDiffAt.comp x (contDiffAt_norm ℝ hx0)
  have hΦ_supp : Function.support Φ ⊆ A := fun x hx ↦
    ⟨not_lt.mp fun hlt ↦ Function.mem_support.mp hx (by
      have hnp : (‖x‖ - r₁) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      simp [Φ, smoothCutoff, Real.smoothTransition.zero_of_nonpos hnp]),
     not_lt.mp fun hgt ↦ Function.mem_support.mp hx (by
      have hnp : (R - ‖x‖) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      simp [Φ, smoothCutoff, Real.smoothTransition.zero_of_nonpos hnp])⟩
  let Z : Vec3 → Vec3 := fun x ↦ Φ x • W x
  have hZ_cd : ContDiff ℝ 1 Z := hW.contDiff_smul_of_tsupport_subset hΩ_open
    (hΦ_cd.of_le (by simp)).contDiffOn
    ((closure_minimal hΦ_supp (isClosed_annulus r₁ R)).trans hA_sub)
  have hZ_tsupp : tsupport Z ⊆ A :=
    closure_minimal (Function.support_smul_subset_left Φ W |>.trans hΦ_supp)
      (isClosed_annulus r₁ R)
  have hdivZ_int_zero : (∫ x in A, pointwiseDiv Z x) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxA ↦ by
      rw [pointwiseDiv_def, fderiv_of_notMem_tsupport ℝ fun hxZ ↦ hxA (hZ_tsupp hxZ),
        ContinuousLinearMap.toLinearMap_zero, map_zero]]
    exact integral_pointwiseDiv_eq_zero_of_hasCompactSupport hZ_cd
      ((HasCompactSupport.of_support_subset_isCompact (isCompact_annulus r₁ R)
        hΦ_supp).smul_right)
  have hdivZ_cont : Continuous (pointwiseDiv Z) := by
    simpa [continuousOn_univ] using continuousOn_pointwiseDiv isOpen_univ hZ_cd.contDiffOn
  rw [setIntegral_annulus_eq_intervalIntegral_sphere hr₁_pos hr₁R
    hdivZ_cont.continuousOn] at hdivZ_int_zero
  have hslice_eq : ∀ r ∈ Icc r₁ R,
      r ^ 2 * sphereInt (pointwiseDiv Z) r =
        deriv (smoothCutoff r₁ R ε) r * sphereFlux W r +
          smoothCutoff r₁ R ε r * (r ^ 2 * sphereInt (pointwiseDiv W) r) := by
    intro r hr
    have hr_pos : 0 < r := hr₁_pos.trans_le hr.1
    have hpt : ∀ z : Metric.sphere (0 : Vec3) 1,
        pointwiseDiv Z (r • (z : Vec3)) =
          deriv (smoothCutoff r₁ R ε) r * ⟪W (r • (z : Vec3)), (z : Vec3)⟫_ℝ +
            smoothCutoff r₁ R ε r * pointwiseDiv W (r • (z : Vec3)) := fun z ↦ by
      let x := r • (z : Vec3)
      have hx_norm : ‖x‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere z, mul_one, Real.norm_of_nonneg hr_pos.le]
      have hnorm_grad : HasGradientAt (fun y : Vec3 ↦ ‖y‖) (z : Vec3) x :=
        hasGradientAt_iff_hasFDerivAt.mpr
          ((TauCeti.hasFDerivAt_norm_of_ne (norm_pos_iff.mp (hx_norm ▸ hr_pos))).congr_fderiv
            (by ext v; simp [x, hx_norm, smul_apply, innerSL_apply_apply]; field_simp))
      have hΦ_grad : ∇ Φ x = deriv (smoothCutoff r₁ R ε) r • (z : Vec3) := by
        simpa [Φ, Function.comp_def, hx_norm] using
          ((hχ_cd.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasGradientAt hnorm_grad).gradient
      have hx_Ω : x ∈ Ω := by rw [mem_ofPred_eq, hx_norm]; exact har₁.trans_le hr.1
      rw [show Z = fun y ↦ Φ y • W y from rfl,
        pointwiseDiv_smul (hΦ_cd.differentiable (by simp) x)
          ((hW.contDiffAt (hΩ_open.mem_nhds hx_Ω)).differentiableAt one_ne_zero),
        hΦ_grad, real_inner_smul_left, real_inner_comm (z : Vec3)]
      dsimp only [Φ, x]; rw [hx_norm]
    have hmem_r : ∀ z : Metric.sphere (0 : Vec3) 1, r • (z : Vec3) ∈ Ω := fun z ↦ by
      rw [mem_ofPred_eq, norm_smul, norm_eq_of_mem_sphere z, mul_one, Real.norm_of_nonneg hr_pos.le]
      exact har₁.trans_le hr.1
    have hint_f1 : Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦
        deriv (smoothCutoff r₁ R ε) r * ⟪W (r • (z : Vec3)), (z : Vec3)⟫_ℝ)
        (volume : Measure Vec3).toSphere :=
      (continuous_const.mul ((hW.continuousOn.comp_continuous (continuous_subtypeVal.const_smul r)
        hmem_r).inner continuous_subtypeVal)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint_f2 : Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦
        smoothCutoff r₁ R ε r * pointwiseDiv W (r • (z : Vec3)))
        (volume : Measure Vec3).toSphere :=
      (continuous_const.mul (hdiv_cont.comp_continuous (continuous_subtypeVal.const_smul r)
        hmem_r)).integrable_of_hasCompactSupport (.of_compactSpace _)
    dsimp only [sphereInt, sphereFlux]; simp_rw [hpt]
    rw [integral_add hint_f1 hint_f2, integral_const_mul, integral_const_mul]; ring
  have hint_s1 : IntervalIntegrable
      (fun r ↦ deriv (smoothCutoff r₁ R ε) r * sphereFlux W r) volume r₁ R :=
    ((hχ_cd.continuous_deriv (by simp)).continuousOn.mul
      (continuousOn_sphereFlux_annulus ha har₁ hW)).intervalIntegrable_of_Icc hr₁R
  have hint_s2 : IntervalIntegrable
      (fun r ↦ smoothCutoff r₁ R ε r * (r ^ 2 * sphereInt (pointwiseDiv W) r)) volume r₁ R :=
    (hχ_cd.continuous.continuousOn.mul ((continuousOn_pow 2).mul
      (continuousOn_sphereInt_annulus hr₁_pos (hdiv_cont.mono hA_sub)))).intervalIntegrable_of_Icc
      hr₁R
  rw [intervalIntegral.integral_congr fun r hr ↦ hslice_eq r (by rwa [uIcc_of_le hr₁R] at hr),
    intervalIntegral.integral_add hint_s1 hint_s2] at hdivZ_int_zero
  exact hdivZ_int_zero

private lemma eq_of_ibp_against_smoothCutoff {a : ℝ} {F F' G : ℝ → ℝ}
    (hF : ∀ r, a < r → HasDerivAt F (F' r) r)
    (hF' : ContinuousOn F' (Ioi a)) (hG : ContinuousOn G (Ioi a))
    (hibp : ∀ r₁ R ε, a < r₁ → r₁ ≤ R → 0 < ε →
      (∫ s in r₁..R, deriv (smoothCutoff r₁ R ε) s * F s) +
        (∫ s in r₁..R, smoothCutoff r₁ R ε s * G s) = 0) :
    ∀ r, a < r → F' r = G r := by
  intro r har
  by_contra hne
  have hsq : 0 < (G r - F' r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
  have hcont : ContinuousAt (fun s ↦ (G r - F' r) * (G s - F' s)) r :=
    continuousAt_const.mul ((hG.continuousAt (isOpen_Ioi.mem_nhds har)).sub
      (hF'.continuousAt (isOpen_Ioi.mem_nhds har)))
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.preimage_mem_nhds (Ioi_mem_nhds (by rw [← sq]; exact half_lt_self hsq)))
  let δ := min (δ₀ / 2) ((r - a) / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos (sub_pos.mpr har))
  have har₁ : a < r - δ := by linarith [min_le_right (δ₀ / 2) ((r - a) / 2)]
  have hrle : r - δ ≤ r + δ := by linarith
  let χ := smoothCutoff (r - δ) (r + δ) (δ / 2)
  have hχ_cd := contDiff_smoothCutoff (r - δ) (r + δ) (δ / 2)
  have hI_sub : Icc (r - δ) (r + δ) ⊆ Ioi a := fun _ hs ↦ har₁.trans_le hs.1
  have h_ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := r - δ) (b := r + δ) (u := χ) (v := F) (u' := deriv χ) (v' := F')
    (fun s _ ↦ (hχ_cd.differentiable (by simp) s).hasDerivAt)
    (fun s hs ↦ hF s (hI_sub (by rwa [uIcc_of_le hrle] at hs)))
    ((hχ_cd.continuous_deriv (by simp)).intervalIntegrable _ _)
    ((hF'.mono hI_sub).intervalIntegrable_of_Icc hrle)
  have hχ_ends : χ (r - δ) = 0 ∧ χ (r + δ) = 0 := by simp [χ, smoothCutoff]
  rw [hχ_ends.1, hχ_ends.2, zero_mul, zero_mul, sub_self, zero_sub] at h_ibp1
  have hzero := hibp (r - δ) (r + δ) (δ / 2) har₁ hrle (half_pos hδ)
  have hi_G : IntervalIntegrable (fun s ↦ χ s * G s) volume (r - δ) (r + δ) :=
    (hχ_cd.continuous.continuousOn.mul (hG.mono hI_sub)).intervalIntegrable_of_Icc hrle
  have hi_F' : IntervalIntegrable (fun s ↦ χ s * F' s) volume (r - δ) (r + δ) :=
    (hχ_cd.continuous.continuousOn.mul (hF'.mono hI_sub)).intervalIntegrable_of_Icc hrle
  have hint0 : (∫ s in (r - δ)..(r + δ), (G r - F' r) * (χ s * (G s - F' s))) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      show (fun s ↦ χ s * (G s - F' s)) = fun s ↦ χ s * G s - χ s * F' s from
        funext fun _ ↦ mul_sub _ _ _, intervalIntegral.integral_sub hi_G hi_F']
    have h0 : (∫ s in (r - δ)..(r + δ), χ s * G s) -
        (∫ s in (r - δ)..(r + δ), χ s * F' s) = 0 := by dsimp only [χ] at h_ibp1 ⊢; linarith
    rw [h0, mul_zero]
  let ψ : ℝ → ℝ := fun s ↦ (G r - F' r) * (χ s * (G s - F' s))
  have hψ_cont : ContinuousOn ψ (Icc (r - δ) (r + δ)) :=
    continuousOn_const.mul (hχ_cd.continuous.continuousOn.mul
      ((hG.mono hI_sub).sub (hF'.mono hI_sub)))
  have hψ_nn : ∀ s ∈ Icc (r - δ) (r + δ), 0 ≤ ψ s := fun s hs ↦ by
    have hdist : s ∈ ball r δ₀ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have := min_le_left (δ₀ / 2) ((r - a) / 2)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hp : 0 < (G r - F' r) * (G s - F' s) := (half_pos hsq).trans (hball hdist)
    have hχ_nn : 0 ≤ χ s :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    dsimp [ψ]; nlinarith
  have hmid_ge : ∀ s ∈ Icc (r - δ / 2) (r + δ / 2), (G r - F' r) ^ 2 / 2 ≤ ψ s := fun s hs ↦ by
    have hdist : s ∈ ball r δ₀ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have := min_le_left (δ₀ / 2) ((r - a) / 2)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hL : 1 ≤ (s - (r - δ)) / (δ / 2) := (le_div_iff₀ (half_pos hδ)).mpr (by linarith [hs.1])
    have hR : 1 ≤ (r + δ - s) / (δ / 2) := (le_div_iff₀ (half_pos hδ)).mpr (by linarith [hs.2])
    have hχ1 : χ s = 1 := by
      simp [χ, smoothCutoff, Real.smoothTransition.one_of_one_le hL,
        Real.smoothTransition.one_of_one_le hR]
    dsimp [ψ]; rw [hχ1, one_mul]; exact (hball hdist).le
  rw [intervalIntegral.integral_of_le hrle] at hint0
  have hle1 : (∫ _ in Ioc (r - δ / 2) (r + δ / 2), (G r - F' r) ^ 2 / 2) ≤
      ∫ s in Ioc (r - δ / 2) (r + δ / 2), ψ s :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((hψ_cont.integrableOn_compact isCompact_Icc).mono_set
        (Ioc_subset_Icc_self.trans fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩))
      measurableSet_Ioc fun s hs ↦ hmid_ge s (Ioc_subset_Icc_self hs)
  have hle2 : (∫ s in Ioc (r - δ / 2) (r + δ / 2), ψ s) ≤ ∫ s in Ioc (r - δ) (r + δ), ψ s :=
    setIntegral_mono_set
      ((hψ_cont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hψ_nn s (Ioc_subset_Icc_self hs))
      (Ioc_subset_Ioc (by linarith) (by linarith)).eventuallySubset
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)] at hle1
  linarith [mul_pos (show 0 < r + δ / 2 - (r - δ / 2) by linarith) (half_pos hsq)]

/-- **Three-dimensional spherical flux / annulus divergence identity.** For $0 < a < r_1 \le R$
and any vector field $W \in C^1(\{x \in \mathbb{R}^3 : \|x\| > a\}; \mathbb{R}^3)$,
$\int_{\{r_1 \le \|x\| \le R\}} \mathrm{div}\,W(x)\,dx = \mathrm{Flux}(R) - \mathrm{Flux}(r_1)$
where $\mathrm{Flux}(r) = r^2 \int_{S^2} \langle W(r z), z \rangle \, d\sigma(z)$. -/
theorem setIntegral_annulus_pointwiseDiv_three {a r₁ R : ℝ} (ha : 0 < a) (har₁ : a < r₁)
    (hr₁R : r₁ ≤ R) {W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hW : ContDiffOn ℝ 1 W {x | a < ‖x‖}) :
    (∫ x in {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R}, pointwiseDiv W x) =
      R ^ 2 * (∫ (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        ⟪W (R • (z : EuclideanSpace ℝ (Fin 3))), (z : EuclideanSpace ℝ (Fin 3))⟫_ℝ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) -
      r₁ ^ 2 * (∫ (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        ⟪W (r₁ • (z : EuclideanSpace ℝ (Fin 3))), (z : EuclideanSpace ℝ (Fin 3))⟫_ℝ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) := by
  let Ω : Set Vec3 := {x | a < ‖x‖}
  have hdiv_cont : ContinuousOn (pointwiseDiv W) Ω :=
    continuousOn_pointwiseDiv (isOpen_lt continuous_const continuous_norm) hW
  have hDiv_Ioi : ContinuousOn (fun r ↦ r ^ 2 * sphereInt (pointwiseDiv W) r) (Ioi a) := by
    intro r (har : a < r)
    let δ : ℝ := (r - a) / 2
    have hI : Icc (r - δ) (r + δ) ∈ 𝓝 r :=
      Icc_mem_nhds (by dsimp [δ]; linarith) (by dsimp [δ]; linarith)
    exact (((continuousOn_pow 2).mul
      (continuousOn_sphereInt_annulus (by dsimp [δ]; linarith)
        (hdiv_cont.mono fun _ hx ↦ by dsimp [Ω, δ] at hx ⊢; linarith [hx.1]))).continuousAt
      hI).continuousWithinAt
  have hderiv_eq : ∀ r, a < r →
      HasDerivAt (sphereFlux W) (r ^ 2 * sphereInt (pointwiseDiv W) r) r := fun r har ↦ by
    rw [← eq_of_ibp_against_smoothCutoff (fun s hs ↦ hasDerivAt_sphereFlux hs ha hW)
      (continuousOn_sphereFluxDeriv ha hW) hDiv_Ioi
      (fun s₁ s₂ ε hs₁ hs₁₂ hε ↦ smoothTransition_annulus_ibp ha hs₁ hs₁₂ hε hW) r har]
    exact hasDerivAt_sphereFlux har ha hW
  rw [setIntegral_annulus_eq_intervalIntegral_sphere (ha.trans har₁) hr₁R
    (hdiv_cont.mono fun _ hx ↦ har₁.trans_le hx.1)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ hderiv_eq r (by rw [uIcc_of_le hr₁R] at hr; exact har₁.trans_le hr.1))
    ((hDiv_Ioi.mono
      (show Icc r₁ R ⊆ Ioi a from fun _ hs ↦ har₁.trans_le hs.1)).intervalIntegrable_of_Icc hr₁R)

private lemma tendsto_flux_inner_three {a ν : ℝ} (ha : 0 < a)
    {w : Vec3 → Vec3} {q : Vec3 → ℝ}
    (hw1 : ContDiffOn ℝ 1 w {x | a ≤ ‖x‖}) (hq_cont : ContinuousOn q {x | a ≤ ‖x‖})
    (hbc : ∀ x, ‖x‖ = a → w x = 0) :
    Tendsto (sphereFlux (fun x ↦ ν • (fderiv ℝ w x).adjoint (w x) - q x • w x))
      (𝓝[>] a) (𝓝 0) := by
  let Ωbar : Set Vec3 := {x | a ≤ ‖x‖}
  let K : Set Vec3 := {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ a + 1}
  have hsub : K ⊆ Ωbar := fun _ hx ↦ hx.1
  have hadj : ContinuousOn (fun x ↦ (fderivWithin ℝ w Ωbar x).adjoint (w x)) Ωbar :=
    (((ContinuousLinearMap.adjoint : (Vec3 →L[ℝ] Vec3) ≃ₗᵢ⋆[ℝ] _).continuous).comp_continuousOn
      (hw1.continuousOn_fderivWithin (uniqueDiffOn_Ici_norm ha) le_rfl)).clm_apply
      hw1.continuousOn
  have hinv : ContinuousOn (fun x : Vec3 ↦ ‖x‖⁻¹ • x) K :=
    (continuous_norm.continuousOn.inv₀ fun _ (hx : a ≤ _ ∧ _) ↦ (ha.trans_le hx.1).ne').smul
      continuousOn_id
  let G : Vec3 → ℝ := fun x ↦ ⟪ν • (fderivWithin ℝ w Ωbar x).adjoint (w x) - q x • w x, ‖x‖⁻¹ • x⟫_ℝ
  have hF_cont : ContinuousOn (fun r ↦ r ^ 2 * sphereInt G r) (Icc a (a + 1)) :=
    (continuousOn_pow 2).mul
      (continuousOn_sphereInt_annulus ha ((((hadj.const_smul ν).sub
        (hq_cont.smul hw1.continuousOn)).mono hsub).inner hinv))
  have hF_a : (fun r ↦ r ^ 2 * sphereInt G r) a = 0 := by
    have h0 : ∀ z : Metric.sphere (0 : Vec3) 1, G (a • (z : Vec3)) = 0 := fun z ↦ by
      have hn : ‖a • (z : Vec3)‖ = a := by
        rw [norm_smul, norm_eq_of_mem_sphere z, mul_one, Real.norm_of_nonneg ha.le]
      simp [G, hbc _ hn]
    simp [sphereInt, h0]
  have htend : Tendsto (fun r ↦ r ^ 2 * sphereInt G r) (𝓝[>] a) (𝓝 0) := by
    rw [← hF_a]
    exact (hF_cont a ⟨le_rfl, by linarith⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one a))))
        fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩))
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (har : a < r)
  have hr0 : 0 < r := ha.trans har
  dsimp only [sphereFlux, sphereInt]
  refine congrArg (r ^ 2 * ·) (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
  have hn : ‖r • (z : Vec3)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere z, mul_one, Real.norm_of_nonneg hr0.le]
  have hfd : fderivWithin ℝ w Ωbar (r • (z : Vec3)) = fderiv ℝ w (r • (z : Vec3)) :=
    fderivWithin_of_mem_nhds (Filter.mem_of_superset
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (by rw [mem_ofPred_eq, hn]; exact har))
      fun _ (hy : a < _) ↦ show a ≤ _ from hy.le)
  simp [G, hfd, hn, inv_smul_smul₀ hr0.ne']

private lemma tendsto_flux_outer_three {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    {w : Vec3 → Vec3} {q : Vec3 → ℝ}
    (hw2 : ContDiffOn ℝ 2 w {x | a < ‖x‖}) (hq_cont : ContinuousOn q {x | a ≤ ‖x‖})
    (hdecay : Tendsto (fun R : ℝ ↦
      R ^ 2 * sSup ((fun x ↦ (ν * ‖fderiv ℝ w x‖ + |q x|) * ‖w x‖) '' Metric.sphere 0 R))
      atTop (𝓝 0)) :
    Tendsto (sphereFlux (fun x ↦ ν • (fderiv ℝ w x).adjoint (w x) - q x • w x)) atTop (𝓝 0) := by
  let Ω : Set Vec3 := {x | a < ‖x‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using hdecay.const_mul (4 * Real.pi))
  filter_upwards [eventually_gt_atTop a] with R hRa
  have hR_pos : 0 < R := ha.trans hRa
  let g_bd : Vec3 → ℝ := fun x ↦ (ν * ‖fderiv ℝ w x‖ + |q x|) * ‖w x‖
  have hs_sub : Metric.sphere (0 : Vec3) R ⊆ Ω := fun x hx ↦ by
    rw [mem_sphere, dist_zero_right] at hx; rw [mem_ofPred_eq, hx]; exact hRa
  have hbdd : BddAbove (g_bd '' Metric.sphere 0 R) :=
    (isCompact_sphere 0 R).bddAbove_image (((continuousOn_const.mul
      (((hw2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).continuousOn_fderiv_of_isOpen
        hΩ_open le_rfl).mono hs_sub).norm).add
      (hq_cont.mono fun _ hx ↦ show a ≤ _ from (hs_sub hx).le).abs).mul
      (hw2.continuousOn.mono hs_sub).norm)
  have hpt_le : ∀ z : Metric.sphere (0 : Vec3) 1,
      ‖⟪ν • (fderiv ℝ w (R • (z : Vec3))).adjoint (w (R • (z : Vec3))) -
        q (R • (z : Vec3)) • w (R • (z : Vec3)), (z : Vec3)⟫_ℝ‖ ≤
        sSup (g_bd '' Metric.sphere 0 R) := fun z ↦ by
    rw [Real.norm_eq_abs]
    exact (abs_inner_stress_energy_le hν _ (norm_eq_of_mem_sphere z)).trans
      (le_csSup hbdd (mem_image_of_mem g_bd (by
        rw [mem_sphere, dist_zero_right, norm_smul, norm_eq_of_mem_sphere z, mul_one,
          Real.norm_of_nonneg hR_pos.le])))
  have hint_abs := (norm_integral_le_of_norm_le_const (ae_of_all _ hpt_le)).trans_eq
    (by rw [sphere_three_real_univ])
  dsimp only [sphereFlux]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hR_pos), ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hint_abs (sq_nonneg R)).trans_eq (by ring)

/-- **Three-dimensional exterior Stokes Liouville theorem.** Let $a > 0$ and $\nu > 0$. If $(w, q)$
solves the homogeneous classical Stokes system on $\{x \in \mathbb{R}^3 : \|x\| > a\}$, extends as
$w \in C^1(\{x : \|x\| \ge a\}; \mathbb{R}^3)$ and $q \in C^0(\{x : \|x\| \ge a\}; \mathbb{R})$
with $w(x) = 0$ on $\|x\| = a$, and satisfies
$R^2 \sup_{\|x\| = R} (\nu \|D w(x)\| + |q(x)|) \|w(x)\| \to 0$ as $R \to +\infty$, then
$D w(x) = 0$ for all $\|x\| > a$ and $w(x) = 0$ for all $\|x\| \ge a$. -/
theorem exterior_three_stokes_liouville {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw2 : ContDiffOn ℝ 2 w {x | a < ‖x‖})
    (hq_diff : DifferentiableOn ℝ q {x | a < ‖x‖})
    (hw1 : ContDiffOn ℝ 1 w {x | a ≤ ‖x‖})
    (hq_cont : ContinuousOn q {x | a ≤ ‖x‖})
    (hdiv : ∀ x, a < ‖x‖ → pointwiseDiv w x = 0)
    (hstokes : ∀ x, a < ‖x‖ → stokesResidual ν w q x = 0)
    (hbc : ∀ x, ‖x‖ = a → w x = 0)
    (hdecay : Tendsto (fun R : ℝ ↦
      R ^ 2 * sSup ((fun x ↦ (ν * ‖fderiv ℝ w x‖ + |q x|) * ‖w x‖) '' Metric.sphere 0 R))
      atTop (𝓝 0)) :
    (∀ x, a < ‖x‖ → fderiv ℝ w x = 0) ∧ (∀ x, a ≤ ‖x‖ → w x = 0) := by
  have hstokes' : ∀ x, a < ‖x‖ → -(ν • Δ w x) + ∇ q x = 0 := fun x hx ↦ by
    rw [← stokesResidual_def]; exact hstokes x hx
  have hW_cd1 : ContDiffOn ℝ 1 (fun x ↦ ν • (fderiv ℝ w x).adjoint (w x) - q x • w x)
      {x | a < ‖x‖} := contDiffOn_stress_energy hw2 hq_diff hstokes'
  have hrank : 1 < Module.rank ℝ Vec3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  exact exterior_stokes_liouville_of_annulus_flux (μ := (volume : Measure Vec3)) hrank ha hν hw2
    hq_diff hw1.continuousOn hdiv hstokes' hbc
    (fun har₁ hr₁R ↦ setIntegral_annulus_pointwiseDiv_three ha har₁ hr₁R hW_cd1)
    (tendsto_flux_inner_three ha hw1 hq_cont hbc)
    (tendsto_flux_outer_three ha hν hw2 hq_cont hdecay)

/-- **Exterior uniqueness of Stokes' translating-sphere velocity.** Among homogeneous classical
Stokes flows $(u, p)$ on $\{x \in \mathbb{R}^3 : \|x\| > a\}$ ($a > 0$, $\nu > 0$) extending as
$u \in C^1(\{x : \|x\| \ge a\}; \mathbb{R}^3)$ and $p \in C^0(\{x : \|x\| \ge a\}; \mathbb{R})$
with no-slip boundary condition $u = 0$ on $\|x\| = a$, Stokes' sphere velocity
$u^{\mathrm{sph}}_{a, U}$ is uniquely determined under vanishing spherical difference flux
$R^2 \sup_{\|x\| = R} (\nu \|D(u - u^{\mathrm{sph}}_{a, U})(x)\| +
|(p - p^{\mathrm{sph}}_{a, \nu, U})(x)|) \|(u - u^{\mathrm{sph}}_{a, U})(x)\| \to 0$ as
$R \to +\infty$. -/
theorem eq_stokesSphereVel_of_exterior_stokes {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    (U : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsHomogeneousStokesOn {x | a < ‖x‖} ν u p)
    (hu1 : ContDiffOn ℝ 1 u {x | a ≤ ‖x‖})
    (hp_cont : ContinuousOn p {x | a ≤ ‖x‖})
    (hbc : ∀ x, ‖x‖ = a → u x = 0)
    (hdecay : Tendsto (fun R : ℝ ↦
      R ^ 2 * sSup ((fun x ↦ (ν * ‖fderiv ℝ (u - stokesSphereVel a U) x‖ +
        |(p - stokesSpherePress a ν U) x|) * ‖(u - stokesSphereVel a U) x‖) ''
        Metric.sphere 0 R))
      atTop (𝓝 0)) :
    (∀ x, a < ‖x‖ → fderiv ℝ u x = fderiv ℝ (stokesSphereVel a U) x) ∧
      (∀ x, a ≤ ‖x‖ → u x = stokesSphereVel a U x) := by
  let Ω : Set Vec3 := {x | a < ‖x‖}; let Ωbar : Set Vec3 := {x | a ≤ ‖x‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hΩ_sub : Ω ⊆ ({0}ᶜ : Set Vec3) :=
    fun _ hx ↦ mem_compl_singleton_iff.mpr (norm_pos_iff.mp (ha.trans hx))
  have hΩbar_sub : Ωbar ⊆ ({0}ᶜ : Set Vec3) :=
    fun _ hx ↦ mem_compl_singleton_iff.mpr (norm_pos_iff.mp (ha.trans_le hx))
  have hsph_stokes : IsClassicalStokesSolutionOn Ω ν 0
      (stokesSphereVel a U) (stokesSpherePress a ν U) :=
    isHomogeneousStokesOn_iff.mp ((isHomogeneousStokesOn_stokesSphere a hν U).mono hΩ_sub)
  have hdiff_stokes := (isHomogeneousStokesOn_iff.mp hu).sub hΩ_open hsph_stokes
  rw [sub_self] at hdiff_stokes
  obtain ⟨hfd_zero, hw_zero⟩ := exterior_three_stokes_liouville ha hν
    hdiff_stokes.contDiffOn_vel hdiff_stokes.differentiableOn_press
    (hu1.sub (((contDiffOn_stokesSphereVel a U).mono hΩbar_sub).of_le (by simp)))
    (hp_cont.sub ((contDiffOn_stokesSpherePress a ν U).continuousOn.mono hΩbar_sub))
    (fun _ hx ↦ hdiff_stokes.pointwiseDiv_eq_zero hx)
    (fun _ hx ↦ hdiff_stokes.stokesResidual_eq hx)
    (fun x hx ↦ by simp [hbc x hx, stokesSphereVel_eq_zero_of_norm_eq ha U hx]) hdecay
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ sub_eq_zero.mp (hw_zero x hx)⟩
  have hu_diff : DifferentiableAt ℝ u x :=
    ((isHomogeneousStokesOn_iff.mp hu).contDiffOn_vel.contDiffAt
      (hΩ_open.mem_nhds hx)).differentiableAt (by norm_num)
  have hsph_diff : DifferentiableAt ℝ (stokesSphereVel a U) x :=
    (hsph_stokes.contDiffOn_vel.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt (by norm_num)
  have hfd := hfd_zero x hx
  rwa [fderiv_sub hu_diff hsph_diff, sub_eq_zero] at hfd

end ExteriorUniqueness

end TauCeti.PDE

end
