module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Planar Subharmonic Bridges and Boundary Gluing Criteria

This module connects `Complex.IsPlurisubharmonicOn` on the complex plane `ℂ` to
`TauCeti.SubharmonicOn`, `InnerProductSpace.HarmonicOnNhd`, and the real Laplacian `Δ`, and
establishes harmonic-majorant, local-minorization, collar disk, general `C²`-boundary
normal-derivative, and radial-derivative disk gluing criteria for extended-real and continuous
real-valued subharmonic functions on `ℂ`.

## Main declarations

* `Complex.re_leviForm_eq_norm_sq_mul_laplacian_div_four`,
  `Complex.isPlurisubharmonicOn_coe_iff_laplacian_nonneg`,
  `Complex.isPlurisubharmonicOn_coe_of_laplacian_nonneg`: unconditional planar identity
  `(TauCeti.leviForm u z v v).re = ‖v‖ ^ 2 * Δ u z / 4` and the `C²` Laplacian criterion.
* `Complex.isPlurisubharmonicOn_coe_of_harmonicOnNhd`,
  `Complex.isPlurisubharmonicOn_coe_of_subharmonicOn`,
  `Complex.subharmonicOn_of_isPlurisubharmonicOn_coe`,
  `Complex.isPlurisubharmonicOn_coe_iff_subharmonicOn`: bridges on `ℂ` between
  `InnerProductSpace.HarmonicOnNhd`, `TauCeti.SubharmonicOn`, and `Complex.IsPlurisubharmonicOn`.
* `Complex.isPlurisubharmonicOn_of_forall_le_circleAverage`,
  `Complex.isPlurisubharmonicOn_of_locally_minorized`,
  `Complex.isPlurisubharmonicOn_glue_disk`,
  `Complex.isPlurisubharmonicOn_glue_of_normalDeriv_le`,
  `Complex.isPlurisubharmonicOn_glue_of_normalDeriv_add_nonpos`,
  `Complex.isPlurisubharmonicOn_glue_disk_of_radialDeriv_le`,
  `Complex.isPlurisubharmonicOn_glue_ellipse_witness`: harmonic-majorant characterization
  via upper Lipschitz envelopes, local minorant criterion, collar disk gluing for `EReal`-valued
  functions, general `C²`-boundary normal-derivative gluing (in both same-normal and outer-normal
  sum forms, with a bounded non-circular ellipse witness), and radial-derivative disk gluing for
  continuous real-valued functions.

## References

* Adi Glücksam, Shira Tanny, *On the (Dis)connection Between Growth and Primitive Periodic
  Points*, arXiv:2503.20034 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ENNReal Gradient Real Topology

namespace Complex

/-! ### Planar circle-average, Poisson-extension, and deficit-shift helpers -/

private lemma circleMap_zero_one_mul_eq (z v : ℂ) (θ : ℝ) :
    z + circleMap 0 1 θ • v = circleMap z ‖v‖ (θ + v.arg) := by
  rw [smul_eq_mul, circleMap, circleMap, zero_add, Complex.ofReal_one, one_mul]
  calc
    z + Complex.exp (θ * I) * v
      = z + Complex.exp (θ * I) * (‖v‖ * Complex.exp (v.arg * I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
    _ = z + ‖v‖ * Complex.exp ((θ + v.arg : ℝ) * I) := by
          rw [Complex.ofReal_add, add_mul, Complex.exp_add]; ring

private lemma circleAverage_add_smul_eq (f : ℂ → ℝ) (z v : ℂ) :
    Real.circleAverage (fun ζ : ℂ ↦ f (z + ζ • v)) 0 1 = Real.circleAverage f z ‖v‖ := by
  rw [Real.circleAverage_def, Real.circleAverage_eq_integral_add v.arg]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ congrArg f (circleMap_zero_one_mul_eq z v θ)

private lemma image_add_smul_closedBall_one (z v : ℂ) :
    (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 = closedBall z ‖v‖ := by
  ext w
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, smul_eq_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg v) (mem_closedBall_zero_iff.1 hζ)
  · intro hw
    rcases eq_or_ne v 0 with rfl | hv
    · have hwz : w = z := by simpa [mem_closedBall, dist_eq_norm] using hw
      exact ⟨0, mem_closedBall_self zero_le_one, by simp [hwz]⟩
    · refine ⟨(w - z) / v, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_div, div_le_one (norm_pos_iff.2 hv)]
        simpa [mem_closedBall, dist_eq_norm] using hw
      · dsimp only; rw [smul_eq_mul, div_mul_cancel₀ _ hv, add_sub_cancel]

private lemma exists_planarPoissonExtension_disk {g : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ContinuousOn g (sphere c R)) :
    ∃ P : ℂ → ℝ, ContinuousOn P (closedBall c R) ∧ HarmonicOnNhd P (ball c R) ∧
      (∀ w ∈ ball c R, P w = TauCeti.planarPoissonIntegral g c R w) ∧
      (∀ ζ ∈ sphere c R, P ζ = g ζ) ∧ P c = Real.circleAverage g c R := by
  classical
  have hg_abs : ContinuousOn g (sphere c |R|) := by rwa [abs_of_pos hR]
  let P : ℂ → ℝ := (ball c R).piecewise (TauCeti.planarPoissonIntegral g c R) g
  have hPb : ∀ w ∈ ball c R, P w = TauCeti.planarPoissonIntegral g c R w :=
    fun w hw ↦ piecewise_eq_of_mem _ _ _ hw
  have hPs : ∀ ζ ∈ sphere c R, P ζ = g ζ := fun ζ hζ ↦
    piecewise_eq_of_notMem _ _ _ (by rw [mem_ball, mem_sphere.1 hζ]; exact lt_irrefl R)
  have hhar := TauCeti.harmonicOnNhd_planarPoissonIntegral hg_abs.circleIntegrable'
  have hhar_ball : HarmonicOnNhd P (ball c R) := fun w hw ↦ by
    have hwc : w ∈ (sphere c |R|)ᶜ := by
      simp only [mem_compl_iff, mem_sphere, abs_of_pos hR]; exact (mem_ball.1 hw).ne
    have heq : P =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral g c R := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy using hPb y hy
    exact (harmonicAt_congr_nhds heq).2 (hhar w hwc)
  refine ⟨P, ?_, hhar_ball, hPb, hPs, ?_⟩
  · intro ζ hζ
    by_cases hζb : ζ ∈ ball c R
    · exact (hhar_ball ζ hζb).1.continuousAt.continuousWithinAt
    · have hζs : ζ ∈ sphere c R := mem_sphere.2 (le_antisymm (mem_closedBall.1 hζ)
        (not_lt.1 (by simpa [mem_ball] using hζb)))
      rw [ContinuousWithinAt, hPs ζ hζs, ← ball_union_sphere, nhdsWithin_union]
      have ht := TauCeti.tendsto_planarPoissonIntegral hg_abs (by rwa [abs_of_pos hR])
      rw [abs_of_pos hR] at ht
      exact (ht.congr' (eventually_nhdsWithin_iff.2
        (Eventually.of_forall fun w hw ↦ (hPb w hw).symm))).sup
        ((hg ζ hζs).tendsto.congr' (eventually_nhdsWithin_iff.2
          (Eventually.of_forall fun w hw ↦ (hPs w hw).symm)))
  · rw [hPb c (mem_ball_self hR), TauCeti.planarPoissonIntegral_def]
    refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
    have hζR : ‖ζ - c‖ = R := by simpa [mem_sphere, dist_eq_norm, abs_of_pos hR] using hζ
    simp [poissonKernel_def, hζR, hR.ne']

private lemma lintegral_Ioc_circleMap_add_right (g : ℂ → ℝ≥0∞) (z : ℂ) (ρ η : ℝ) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * π), g (circleMap z ρ (θ + η))) =
      ∫⁻ θ in Ioc (0 : ℝ) (2 * π), g (circleMap z ρ θ) := by
  have hpre : (fun θ : ℝ ↦ θ + η) ⁻¹' Ioc η (η + 2 * π) = Ioc (0 : ℝ) (2 * π) := by
    ext θ; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  have hshift := (measurePreserving_add_right volume η).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight η) (fun θ ↦ g (circleMap z ρ θ)) (Ioc η (η + 2 * π))
  rw [hpre] at hshift
  rw [hshift]
  have hper : Function.Periodic (fun θ : ℝ ↦ g (circleMap z ρ θ)) (2 * π) :=
    fun θ ↦ congrArg g (periodic_circleMap z ρ θ)
  have hfd := (isAddFundamentalDomain_Ioc Real.two_pi_pos η).setLIntegral_eq
    (isAddFundamentalDomain_Ioc Real.two_pi_pos 0) (fun θ ↦ g (circleMap z ρ θ))
    (fun v θ ↦ hper.map_vadd_zmultiples v θ)
  rw [zero_add] at hfd
  exact hfd

private lemma deficit_lintegral_le_of_higher_bound {u : ℂ → EReal} {U : Set ℂ}
    (hu_top : ∀ w ∈ U, u w < ⊤) {z v : ℂ} (hz : z ∈ U)
    (hD : (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U) {M M' : ℝ} (hMM' : M ≤ M')
    (hM_θ : ∀ θ ∈ Ioc (0 : ℝ) (2 * π), u (z + circleMap 0 1 θ • v) ≤ M) (hM'_z : u z ≤ M')
    (hM'_ineq : (ENNReal.ofReal (2 * π))⁻¹ * (∫⁻ θ in Ioc (0 : ℝ) (2 * π),
        ((M' : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) ≤ ((M' : EReal) - u z).toENNReal) :
    (ENNReal.ofReal (2 * π))⁻¹ * (∫⁻ θ in Ioc (0 : ℝ) (2 * π),
        ((M : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) ≤ ((M : EReal) - u z).toENNReal := by
  rcases eq_bot_or_bot_lt (u z) with hz_bot | hz_bot
  · simp [hz_bot]
  · lift u z to ℝ using ⟨(hu_top z hz).ne, hz_bot.ne'⟩ with rz
    let d : ℝ := M' - M
    have hd : 0 ≤ d := sub_nonneg.2 hMM'
    have hpoint : ∀ θ ∈ Ioc (0 : ℝ) (2 * π),
        ((M' : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal =
          ((M : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal + ENNReal.ofReal d := fun θ hθ ↦ by
      have ha_top := hu_top _ (hD (mem_image_of_mem _
        (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ))))
      rcases eq_bot_or_bot_lt (u (z + circleMap 0 1 θ • v)) with hbot | hbot
      · rw [hbot]; simp
      · lift u (z + circleMap 0 1 θ • v) to ℝ using ⟨ha_top.ne, hbot.ne'⟩ with r hr
        have hrM : r ≤ M := EReal.coe_le_coe_iff.1 (hr ▸ hM_θ θ hθ)
        rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
          ← ENNReal.ofReal_add (sub_nonneg.2 hrM) hd]
        congr 1; dsimp [d]; ring
    have hshift : (ENNReal.ofReal (2 * π))⁻¹ * (∫⁻ θ in Ioc (0 : ℝ) (2 * π),
        ((M' : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) =
        (ENNReal.ofReal (2 * π))⁻¹ * (∫⁻ θ in Ioc (0 : ℝ) (2 * π),
          ((M : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) + ENNReal.ofReal d := by
      rw [setLIntegral_congr_fun measurableSet_Ioc hpoint, lintegral_add_right _ measurable_const,
        setLIntegral_const, Real.volume_Ioc, sub_zero, mul_add, mul_comm (ENNReal.ofReal d),
        ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
          ENNReal.ofReal_ne_top, one_mul]
    rw [hshift, ← EReal.coe_sub, EReal.real_coe_toENNReal] at hM'_ineq
    have hrz_M : rz ≤ M := by
      have := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (EReal.coe_le_coe_iff.1 hM'_z))).1
        (le_add_self.trans hM'_ineq)
      linarith
    have hrhs : ENNReal.ofReal (M' - rz) =
        ((M : EReal) - (rz : EReal)).toENNReal + ENNReal.ofReal d := by
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ← ENNReal.ofReal_add (sub_nonneg.2 hrz_M) hd]
      congr 1; linarith
    rw [hrhs] at hM'_ineq
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hM'_ineq

/-! ### Bridges on `ℂ` with `Laplacian`, `HarmonicOnNhd`, and `TauCeti.SubharmonicOn` -/

section PlanarBridges

/-- On the complex plane `ℂ`, the real diagonal of `TauCeti.leviForm u z` at `v` equals
`‖v‖ ^ 2 * Δ u z / 4` unconditionally. -/
theorem re_leviForm_eq_norm_sq_mul_laplacian_div_four (u : ℂ → ℝ) (z v : ℂ) :
    (TauCeti.leviForm u z v v).re = ‖v‖ ^ 2 * Δ u z / 4 := by
  let H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ u) z
  have hv_decomp : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
  have hIv_decomp : I * v = (-v.im) • (1 : ℂ) + v.re • I := by apply Complex.ext <;> simp
  have hH_sum : H v v + H (I * v) (I * v) = (v.re ^ 2 + v.im ^ 2) * (H 1 1 + H I I) := by
    have h1 : H v v = H (v.re • (1 : ℂ) + v.im • I) (v.re • (1 : ℂ) + v.im • I) := by
      rw [← hv_decomp]
    have h2 : H (I * v) (I * v) =
        H ((-v.im) • (1 : ℂ) + v.re • I) ((-v.im) • (1 : ℂ) + v.re • I) := by rw [← hIv_decomp]
    rw [h1, h2]; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
  have hΔ : Δ u z = H 1 1 + H I I := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u Complex.orthonormalBasisOneI) z,
      Fin.sum_univ_two]
    simp [H, iteratedFDeriv_two_apply, Complex.orthonormalBasisOneI]
  have hnorm : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [TauCeti.re_leviForm_apply]
  change (H v v + H (I * v) (I * v)) / 4 = ‖v‖ ^ 2 * Δ u z / 4
  rw [hH_sum, hΔ, hnorm]

/-- **`C²` Laplacian criterion on `ℂ`.** For an open set `U ⊆ ℂ` and `u : ℂ → ℝ` of class `C²` on
`U`, `z ↦ (u z : EReal)` is plurisubharmonic on `U` if and only if `0 ≤ Δ u z` for all `z ∈ U`. -/
theorem isPlurisubharmonicOn_coe_iff_laplacian_nonneg {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) U ↔ ∀ z ∈ U, 0 ≤ Δ u z := by
  rw [isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hu]
  constructor
  · intro h z hz
    have h1 := h z hz 1
    rw [re_leviForm_eq_norm_sq_mul_laplacian_div_four] at h1
    norm_num at h1; linarith
  · intro h z hz v
    rw [re_leviForm_eq_norm_sq_mul_laplacian_div_four]
    exact div_nonneg (mul_nonneg (sq_nonneg ‖v‖) (h z hz)) (by norm_num)

/-- If `u : ℂ → ℝ` is `C²` on an open set `U ⊆ ℂ` and satisfies `0 ≤ Δ u z` on `U`, then
`z ↦ (u z : EReal)` is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_coe_of_laplacian_nonneg {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hΔ : ∀ z ∈ U, 0 ≤ Δ u z) :
    IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) U :=
  (isPlurisubharmonicOn_coe_iff_laplacian_nonneg hU hu).2 hΔ

/-- Every real-valued harmonic function `h` on a subset `U ⊆ ℂ` (`HarmonicOnNhd h U`) defines a
plurisubharmonic function `z ↦ (h z : EReal)` on `U`. -/
theorem isPlurisubharmonicOn_coe_of_harmonicOnNhd {h : ℂ → ℝ} {U : Set ℂ}
    (hh : HarmonicOnNhd h U) :
    IsPlurisubharmonicOn (fun z ↦ (h z : EReal)) U :=
  (isPlurisubharmonicOn_coe_of_laplacian_nonneg (isOpen_setOfPred_harmonicAt h)
    (fun _ hz ↦ hz.1.contDiffWithinAt) (fun _ hz ↦ (hz.2.eq_of_nhds).ge)).mono hh

/-- Every continuous subharmonic function in the sense of `TauCeti.SubharmonicOn` on a subset
`U ⊆ ℂ` is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_coe_of_subharmonicOn {u : ℂ → ℝ} {U : Set ℂ}
    (hu : TauCeti.SubharmonicOn u U) :
    IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) U := by
  refine (isPlurisubharmonicOn_coe_iff hu.continuousOn).2 fun z _ v hD ↦ ?_
  rw [circleAverage_add_smul_eq]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hR : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hcb : closedBall z ‖v‖ ⊆ U := by rwa [image_add_smul_closedBall_one] at hD
    obtain ⟨P, hP_cont, hP_har, -, hP_sph, hP_z⟩ :=
      exists_planarPoissonExtension_disk hR
        (hu.continuousOn.mono (sphere_subset_closedBall.trans hcb))
    exact ((hu.mono (ball_subset_closedBall.trans hcb)).le_of_le_sphere
      (hu.continuousOn.mono hcb) hP_har hP_cont
      (fun ζ hζ ↦ (hP_sph ζ hζ).ge) z (mem_closedBall_self hR.le)).trans_eq hP_z

/-- Every continuous real-valued plurisubharmonic function on an open set `U ⊆ ℂ` is subharmonic
in the sense of `TauCeti.SubharmonicOn`. -/
theorem subharmonicOn_of_isPlurisubharmonicOn_coe {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hu_cont : ContinuousOn u U)
    (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) U) :
    TauCeti.SubharmonicOn u U := by
  refine ⟨hu_cont, fun z hz ↦ ?_⟩
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hrU : closedBall z r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans hεU
  have hS_eq : {w : ℂ | 0 ≤ ‖w - z‖ ∧ ‖w - z‖ ≤ r} = closedBall z r := by
    ext w; simp [mem_closedBall, dist_eq_norm]
  have hpolar_u := TauCeti.integral_annulus_eq_integral_circleMap (f := u) (z₀ := z) le_rfl
    hr.1.le (hS_eq.symm ▸ (hu_cont.mono hrU).integrableOn_compact (isCompact_closedBall z r))
  have hpolar_c := TauCeti.integral_annulus_eq_integral_circleMap (f := fun _ : ℂ ↦ u z)
    (z₀ := z) le_rfl hr.1.le
    (hS_eq.symm ▸ continuousOn_const.integrableOn_compact (isCompact_closedBall z r))
  rw [hS_eq] at hpolar_u hpolar_c
  have hslice_eq : ∀ s : ℝ, (∫ θ in -π..π, u (circleMap z s θ)) =
      (2 * π) * Real.circleAverage u z s := fun s ↦ by
    have hper : Function.Periodic (fun θ : ℝ ↦ u (circleMap z s θ)) (2 * π) :=
      fun θ ↦ congrArg u (periodic_circleMap z s θ)
    have h1 := hper.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at h1
    rw [h1, Real.circleAverage_def, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  have hint_c : IntervalIntegrable (fun s : ℝ ↦ s • ∫ θ in -π..π, u z) volume 0 r :=
    (by fun_prop : Continuous fun s : ℝ ↦ s • ∫ θ in -π..π, u z).intervalIntegrable 0 r
  have hint_u : IntervalIntegrable
      (fun s : ℝ ↦ s • ∫ θ in -π..π, u (circleMap z s θ)) volume 0 r := by
    have hset : {w : ℂ | ‖w - z‖ ∈ Icc 0 r} = closedBall z r := by
      ext w; simp [mem_closedBall, dist_eq_norm]
    have hcont : ContinuousOn (fun s : ℝ ↦ s • ∫ θ in -π..π, u (circleMap z s θ)) (uIcc 0 r) := by
      rw [uIcc_of_le hr.1.le]; simp_rw [hslice_eq, smul_eq_mul]
      exact continuousOn_id.mul (continuousOn_const.mul
        (Real.ContinuousOn.circleAverage (hset.symm ▸ hu_cont.mono hrU) fun _ hs ↦ hs.1))
    exact hcont.intervalIntegrable
  have hle_int : (∫ w in closedBall z r, u z) ≤ ∫ w in closedBall z r, u w := by
    rw [hpolar_c, hpolar_u]
    refine intervalIntegral.integral_mono_on hr.1.le hint_c hint_u fun s hs ↦ ?_
    simp only [smul_eq_mul, hslice_eq, intervalIntegral.integral_const, sub_neg_eq_add]
    have havg : u z ≤ Real.circleAverage u z s := by
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · simp
      · have hD : (fun ζ : ℂ ↦ z + ζ • (1 : ℂ)) '' closedBall (0 : ℂ) s ⊆ U := by
          rintro _ ⟨ζ, hζ, rfl⟩
          exact hrU (by simpa [mem_closedBall, dist_eq_norm] using
            (mem_closedBall_zero_iff.1 hζ).trans hs.2)
        have h1 := hu.le_circleAverage_of_pos hu_cont hz hs_pos hD
        rw [show (fun ζ : ℂ ↦ u (z + ζ • (1 : ℂ))) = fun ζ ↦ u (ζ + z) from
          funext fun ζ ↦ by simp [add_comm], Real.circleAverage_map_add_const] at h1
        exact h1
    rw [show π + π = 2 * π by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left havg Real.two_pi_pos.le) hs.1
  have hae : (ball z r : Set ℂ) =ᵐ[volume] closedBall z r := ae_eq_set.2
    ⟨by rw [Set.sdiff_eq_empty.2 ball_subset_closedBall, measure_empty],
      by rw [closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume z r⟩
  rw [setIntegral_congr_set hae.symm, setIntegral_congr_set hae.symm, setIntegral_const,
    smul_eq_mul] at hle_int
  have hvol_pos : 0 < volume.real (ball z r) :=
    ENNReal.toReal_pos (measure_ball_pos volume z hr.1).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀' hvol_pos]
  exact hle_int

/-- **Equivalence between `Complex.IsPlurisubharmonicOn` and `TauCeti.SubharmonicOn` on `ℂ`.**
For an open set `U ⊆ ℂ` and `u : ℂ → ℝ` continuous on `U`, `z ↦ (u z : EReal)` is plurisubharmonic
on `U` if and only if `TauCeti.SubharmonicOn u U`. -/
theorem isPlurisubharmonicOn_coe_iff_subharmonicOn {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hu_cont : ContinuousOn u U) :
    IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) U ↔ TauCeti.SubharmonicOn u U :=
  ⟨subharmonicOn_of_isPlurisubharmonicOn_coe hU hu_cont,
    isPlurisubharmonicOn_coe_of_subharmonicOn⟩

end PlanarBridges

/-! ### Harmonic-majorant characterization and disk gluing criteria -/

section Gluing

private lemma exists_antitone_continuous_approx_sphere {v : ℂ → EReal} {z : ℂ} {ρ M : ℝ}
    (hρ : 0 < ρ) (hv_usc : UpperSemicontinuousOn v (sphere z ρ))
    (hM : ∀ ζ ∈ sphere z ρ, v ζ ≤ (M : EReal)) :
    ∃ ψ : ℕ → ℂ → ℝ, (∀ n, Continuous (ψ n)) ∧ (∀ n x, ψ (n + 1) x ≤ ψ n x) ∧
      (∀ n, ∀ ζ ∈ sphere z ρ, v ζ ≤ (ψ n ζ : EReal) ∧ ψ n ζ ≤ M) ∧
      (∀ ζ ∈ sphere z ρ, ⨅ n : ℕ, (ψ n ζ : EReal) = v ζ) := by
  let K : Set ℂ := sphere z ρ
  have hKne : K.Nonempty := ⟨z + ρ, by simp [K, abs_of_pos hρ]⟩
  let g : ℕ → ℂ → ℝ := fun n y ↦ (max (((M - (n : ℝ) : ℝ) : EReal)) (v y)).toReal
  have hg_coe : ∀ n, ∀ y ∈ K, ((g n y : ℝ) : EReal) = max (((M - (n : ℝ) : ℝ) : EReal)) (v y) :=
    fun n y hy ↦ EReal.coe_toReal
      (max_lt (EReal.coe_lt_top _) ((hM y hy).trans_lt (EReal.coe_lt_top M))).ne
      ((EReal.bot_lt_coe (M - n)).trans_le (le_max_left _ _)).ne'
  have hg_le_M : ∀ n, ∀ y ∈ K, g n y ≤ M := fun n y hy ↦ by
    rw [← EReal.coe_le_coe_iff, hg_coe n y hy]
    exact max_le (EReal.coe_le_coe_iff.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])) (hM y hy)
  have hv_le_g : ∀ n, ∀ y ∈ K, v y ≤ (g n y : EReal) := fun n y hy ↦ by
    rw [hg_coe n y hy]; exact le_max_right _ _
  let ψ : ℕ → ℂ → ℝ := fun n x ↦ sSup ((fun y : ℂ ↦ g n y - ((n + 1 : ℕ) : ℝ) * dist x y) '' K)
  have hbdd : ∀ n x, BddAbove ((fun y : ℂ ↦ g n y - ((n + 1 : ℕ) : ℝ) * dist x y) '' K) :=
    fun n x ↦ ⟨M, fun _ ⟨y, hy, hEq⟩ ↦ by
      rw [← hEq]; linarith [hg_le_M n y hy, mul_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ))
        (dist_nonneg (x := x) (y := y))]⟩
  have hg_le_ψ : ∀ n, ∀ ζ ∈ K, g n ζ ≤ ψ n ζ := fun n ζ hζ ↦ by
    have h1 : g n ζ - ((n + 1 : ℕ) : ℝ) * dist ζ ζ ≤ ψ n ζ := le_csSup (hbdd n ζ) ⟨ζ, hζ, rfl⟩
    rwa [dist_self, mul_zero, sub_zero] at h1
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · intro n
    refine Metric.continuous_iff.2 fun x ε hε ↦ ⟨ε / ((n + 1 : ℕ) : ℝ), div_pos hε (by positivity),
      fun x' hx' ↦ ?_⟩
    have hlip : ∀ a b : ℂ, ψ n a ≤ ψ n b + ((n + 1 : ℕ) : ℝ) * dist a b := fun a b ↦
      csSup_le (hKne.image _) fun _ ⟨y, hy, hEq⟩ ↦ by
        rw [← hEq]
        have h1 : g n y - ((n + 1 : ℕ) : ℝ) * dist b y ≤ ψ n b := le_csSup (hbdd n b) ⟨y, hy, rfl⟩
        have htri : dist b y ≤ dist a b + dist a y := by
          simpa [dist_comm a b] using dist_triangle b a y
        nlinarith [show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity]
    have h1 := hlip x' x; have h2 := hlip x x'; rw [dist_comm x x'] at h2
    have hmul := (lt_div_iff₀' (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).1 hx'
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  · intro n x
    refine csSup_le (hKne.image _) fun _ ⟨y, hy, hEq⟩ ↦ by
      rw [← hEq]; refine le_trans ?_ (le_csSup (hbdd n x) ⟨y, hy, rfl⟩)
      have hga : g (n + 1) y ≤ g n y := by
        rw [← EReal.coe_le_coe_iff, hg_coe (n + 1) y hy, hg_coe n y hy]
        exact max_le_max_right _ (EReal.coe_le_coe_iff.2 (by push_cast; linarith))
      nlinarith [dist_nonneg (x := x) (y := y),
        show ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) by push_cast; linarith]
  · intro n ζ hζ
    refine ⟨(hv_le_g n ζ hζ).trans (EReal.coe_le_coe_iff.2 (hg_le_ψ n ζ hζ)),
      csSup_le (hKne.image _) fun _ ⟨y, hy, hEq⟩ ↦ by
        rw [← hEq]; linarith [hg_le_M n y hy, mul_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ))
          (dist_nonneg (x := ζ) (y := y))]⟩
  · intro ζ hζ
    refine le_antisymm ?_ (le_iInf fun n ↦
      (hv_le_g n ζ hζ).trans (EReal.coe_le_coe_iff.2 (hg_le_ψ n ζ hζ)))
    by_contra! hlt
    obtain ⟨q, hqv, hqinf⟩ := EReal.exists_rat_btwn_of_lt hlt
    let b : ℝ := (q : ℝ)
    have hvb : v ζ < (b : EReal) := by exact_mod_cast hqv
    have hbinf : (b : EReal) < ⨅ n : ℕ, (ψ n ζ : EReal) := by exact_mod_cast hqinf
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (hv_usc ζ hζ (b : EReal) hvb))
    obtain ⟨N, hN⟩ := exists_nat_gt (max (M - b) ((M - b) / δ))
    have hN1 : M - (N : ℝ) ≤ b := by linarith [(le_max_left _ _).trans_lt hN]
    have hN2 : (M - b) / δ ≤ ((N + 1 : ℕ) : ℝ) := by
      have := (le_max_right _ _).trans_lt hN; push_cast; linarith
    have hψN : ψ N ζ ≤ b := csSup_le (hKne.image _) fun _ ⟨y, hy, hEq⟩ ↦ by
      rw [← hEq]
      by_cases hyδ : dist y ζ < δ
      · have hgy : g N y ≤ b := by
          rw [← EReal.coe_le_coe_iff, hg_coe N y hy]
          exact max_le (EReal.coe_le_coe_iff.2 hN1) (hδ hyδ hy).le
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (N + 1 : ℕ))
          (dist_nonneg (x := ζ) (y := y))]
      · have hδle : δ ≤ dist ζ y := by rw [dist_comm]; exact not_lt.1 hyδ
        nlinarith [hg_le_M N y hy, (div_le_iff₀ hδ_pos).1 hN2,
          show (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) by positivity]
    exact not_lt.2 ((iInf_le (fun n ↦ (ψ n ζ : EReal)) N).trans
      (EReal.coe_le_coe_iff.2 hψN)) hbinf

/-- **Harmonic-majorant characterization of plurisubharmonicity on `ℂ`.** If `v : ℂ → EReal`
satisfies `v < ⊤` and is upper semicontinuous on `Ω ⊆ ℂ`, and whenever `closedBall z ρ ⊆ Ω`
(`0 < ρ`) and `ψ : ℂ → ℝ` is continuous with `v ≤ ψ` on `sphere z ρ` one has
`v z ≤ Real.circleAverage ψ z ρ`, then `v` is plurisubharmonic on `Ω`. -/
theorem isPlurisubharmonicOn_of_forall_le_circleAverage {v : ℂ → EReal} {Ω : Set ℂ}
    (hv_top : ∀ z ∈ Ω, v z < ⊤) (hv_usc : UpperSemicontinuousOn v Ω)
    (hmaj : ∀ z ∈ Ω, ∀ ρ : ℝ, 0 < ρ → closedBall z ρ ⊆ Ω →
      ∀ ψ : ℂ → ℝ, Continuous ψ → (∀ ζ ∈ sphere z ρ, v ζ ≤ (ψ ζ : EReal)) →
        v z ≤ ((Real.circleAverage ψ z ρ : ℝ) : EReal)) :
    IsPlurisubharmonicOn v Ω := by
  refine ⟨hv_top, hv_usc, fun z hz ξ hD M hM ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [smul_zero, add_zero, setLIntegral_const, Real.volume_Ioc, sub_zero]
    rw [mul_comm ((M : EReal) - v z).toENNReal, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
      one_mul]
  · let ρ : ℝ := ‖ξ‖
    have hρ : 0 < ρ := norm_pos_iff.2 hξ
    have hcb : closedBall z ρ ⊆ Ω := by rwa [image_add_smul_closedBall_one] at hD
    have hM_sph : ∀ ζ ∈ sphere z ρ, v ζ ≤ (M : EReal) := fun ζ hζ ↦ by
      let w : ℂ := (ζ - z) / ξ
      have hw1 : ‖w‖ = 1 := by
        rw [norm_div, show ‖ζ - z‖ = ρ from by simpa [mem_sphere, dist_eq_norm] using hζ,
          div_self hρ.ne']
      let α : ℝ := if 0 < w.arg then w.arg else w.arg + 2 * π
      have hα_mem : α ∈ Ioc (0 : ℝ) (2 * π) := by
        have h1 := Complex.neg_pi_lt_arg w; have h2 := Complex.arg_le_pi w
        dsimp only [α]; split_ifs with h
        · exact ⟨h, by linarith [Real.pi_pos]⟩
        · push Not at h; exact ⟨by linarith [Real.pi_pos], by linarith⟩
      have hexp : Complex.exp (α * I) = w := by
        dsimp only [α]; split_ifs with h
        · simpa [hw1] using Complex.norm_mul_exp_arg_mul_I w
        · rw [Complex.ofReal_add, add_mul, Complex.exp_add,
            show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring,
            Complex.exp_two_pi_mul_I, mul_one]
          simpa [hw1] using Complex.norm_mul_exp_arg_mul_I w
      have hθ_eq : z + circleMap 0 1 α • ξ = ζ := by
        rw [smul_eq_mul, circleMap, zero_add, Complex.ofReal_one, one_mul, hexp,
          div_mul_cancel₀ _ hξ, add_sub_cancel]
      exact hθ_eq ▸ hM α hα_mem
    obtain ⟨ψ, hψ_cont, hψ_anti, hψ_bounds, hψ_inf⟩ :=
      exists_antitone_continuous_approx_sphere hρ
        (hv_usc.mono (sphere_subset_closedBall.trans hcb)) hM_sph
    rw [show (∫⁻ θ in Ioc (0 : ℝ) (2 * π),
        ((M : EReal) - v (z + circleMap 0 1 θ • ξ)).toENNReal) =
        ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ((M : EReal) - v (circleMap z ρ θ)).toENNReal by
      simp_rw [circleMap_zero_one_mul_eq]
      exact lintegral_Ioc_circleMap_add_right (fun w ↦ ((M : EReal) - v w).toENNReal) z ρ ξ.arg]
    have hsup_eq : ∀ θ : ℝ, ((M : EReal) - v (circleMap z ρ θ)).toENNReal =
        ⨆ n : ℕ, ((M : EReal) - (ψ n (circleMap z ρ θ) : EReal)).toENNReal := fun θ ↦ by
      rw [← hψ_inf _ (circleMap_mem_sphere z hρ.le θ), EReal.coe_sub_iInf, EReal.toENNReal_iSup]
    have hm : ∀ n : ℕ, Measurable fun θ : ℝ ↦
        ((M : EReal) - (ψ n (circleMap z ρ θ) : EReal)).toENNReal := fun n ↦ by
      rw [show (fun θ : ℝ ↦ ((M : EReal) - (ψ n (circleMap z ρ θ) : EReal)).toENNReal) =
          fun θ : ℝ ↦ ENNReal.ofReal (M - ψ n (circleMap z ρ θ)) from
        funext fun θ ↦ by rw [← EReal.coe_sub, EReal.real_coe_toENNReal]]
      exact ENNReal.continuous_ofReal.measurable.comp
        (continuous_const.sub ((hψ_cont n).comp (continuous_circleMap z ρ))).measurable
    have hmono : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * π)),
        Monotone fun n : ℕ ↦ ((M : EReal) - (ψ n (circleMap z ρ θ) : EReal)).toENNReal :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦ monotone_nat_of_le_succ fun n ↦
        EReal.toENNReal_le_toENNReal
          (EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.2 (hψ_anti n _)))
    simp_rw [hsup_eq]
    rw [lintegral_iSup' (fun n ↦ (hm n).aemeasurable) hmono, ENNReal.mul_iSup]
    refine iSup_le fun n ↦ ?_
    have hγ_cont : Continuous fun θ : ℝ ↦ ψ n (circleMap z ρ θ) :=
      (hψ_cont n).comp (continuous_circleMap z ρ)
    have hlint : (∫⁻ θ in Ioc (0 : ℝ) (2 * π),
        ((M : EReal) - (ψ n (circleMap z ρ θ) : EReal)).toENNReal) =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), (M - ψ n (circleMap z ρ θ))) := by
      simp_rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
      have hint : IntegrableOn (fun θ : ℝ ↦ M - ψ n (circleMap z ρ θ)) (Ioc (0 : ℝ) (2 * π)) :=
        ((continuous_const.sub hγ_cont).intervalIntegrable 0 (2 * π)).1
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * π))]
          fun θ : ℝ ↦ M - ψ n (circleMap z ρ θ) :=
        ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦
          sub_nonneg.2 (hψ_bounds n _ (circleMap_mem_sphere z hρ.le θ)).2
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [hlint, ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.2 Real.two_pi_pos.le),
      intervalIntegral.integral_sub intervalIntegrable_const (hγ_cont.intervalIntegrable 0 (2 * π)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul,
      show (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ψ n (circleMap z ρ θ) =
        Real.circleAverage (ψ n) z ρ by rw [Real.circleAverage_def, smul_eq_mul]]
    have hvle := hmaj z hz ρ hρ hcb (ψ n) (hψ_cont n) fun ζ hζ ↦ (hψ_bounds n ζ hζ).1
    rcases eq_bot_or_bot_lt (v z) with hz_bot | hz_bot
    · simp [hz_bot]
    · lift v z to ℝ using ⟨(hv_top z hz).ne, hz_bot.ne'⟩ with rz
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (EReal.coe_le_coe_iff.1 hvle) M)

private lemma exists_mem_ball_dist_gt (z x₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ ball x₀ δ, dist x₀ z < dist y z := by
  by_cases hxz : x₀ = z
  · subst hxz
    refine ⟨x₀ + (δ / 2 : ℝ), ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hδ).le]; exact half_lt_self hδ
    · rw [dist_self, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hδ).le]; exact half_pos hδ
  · have hpos : 0 < ‖x₀ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
    let t : ℝ := δ / (2 * ‖x₀ - z‖)
    have ht_pos : 0 < t := div_pos hδ (mul_pos two_pos hpos)
    refine ⟨x₀ + t • (x₀ - z), ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
        show t * ‖x₀ - z‖ = δ / 2 by dsimp [t]; field_simp [hpos.ne']]
      exact half_lt_self hδ
    · rw [dist_eq_norm, dist_eq_norm, show x₀ + t • (x₀ - z) - z = (1 + t) • (x₀ - z) by
        rw [add_smul, one_smul]; abel, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith

private lemma le_of_le_sphere_of_interior_max_open {D : ℂ → EReal} {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {M : EReal} (hD_usc : UpperSemicontinuousOn D (closedBall z ρ))
    (hD_sph : ∀ w ∈ sphere z ρ, D w ≤ M)
    (hloc_max : ∀ x₀ ∈ ball z ρ, (∀ w ∈ closedBall z ρ, D w ≤ D x₀) → M < D x₀ →
      ∃ δ > 0, ball x₀ δ ⊆ ball z ρ ∧ ∀ w ∈ ball x₀ δ, D x₀ ≤ D w) :
    ∀ w ∈ closedBall z ρ, D w ≤ M := by
  by_contra! hgt
  obtain ⟨w₁, hw₁_cb, hw₁_gt⟩ := hgt
  obtain ⟨x_max, hx_max_cb, hmax⟩ := hD_usc.exists_isMaxOn (nonempty_closedBall.2 hρ.le)
    (isCompact_closedBall z ρ)
  let M_max : EReal := D x_max
  have hM_gt : M < M_max := hw₁_gt.trans_le (isMaxOn_iff.1 hmax w₁ hw₁_cb)
  let A : Set ℂ := closedBall z ρ ∩ D ⁻¹' Ici M_max
  have hA_closed : IsClosed A := by
    obtain ⟨F, hF_closed, hF_eq⟩ := upperSemicontinuousOn_iff_preimage_Ici.1 hD_usc M_max
    change IsClosed (closedBall z ρ ∩ D ⁻¹' Ici M_max)
    rw [hF_eq]; exact isClosed_closedBall.inter hF_closed
  have hA_comp : IsCompact A :=
    (isCompact_closedBall z ρ).of_isClosed_subset hA_closed inter_subset_left
  obtain ⟨x₀, hx₀A, hx₀_far⟩ := hA_comp.exists_isMaxOn
    ⟨x_max, hx_max_cb, show M_max ≤ D x_max from le_rfl⟩
    (continuous_id.dist continuous_const).continuousOn
  have hx₀_eq : D x₀ = M_max := le_antisymm (isMaxOn_iff.1 hmax x₀ hx₀A.1) hx₀A.2
  have hx₀_ball : x₀ ∈ ball z ρ := by
    by_contra hnot
    have hx₀_sph : x₀ ∈ sphere z ρ := mem_sphere.2 (le_antisymm (mem_closedBall.1 hx₀A.1)
      (not_lt.1 (by simpa [mem_ball] using hnot)))
    exact (hM_gt.trans_le (hx₀_eq.symm ▸ hD_sph x₀ hx₀_sph)).false
  obtain ⟨δ, hδ_pos, hball_z, hge⟩ := hloc_max x₀ hx₀_ball
    (fun w hw ↦ (isMaxOn_iff.1 hmax w hw).trans_eq hx₀_eq.symm) (hx₀_eq.symm ▸ hM_gt)
  obtain ⟨y, hy_ball, hy_far⟩ := exists_mem_ball_dist_gt z x₀ hδ_pos
  have hyA : y ∈ A := ⟨ball_subset_closedBall (hball_z hy_ball), hx₀_eq ▸ hge y hy_ball⟩
  exact hy_far.not_ge (isMaxOn_iff.1 hx₀_far y hyA)

/-- **Local plurisubharmonic minorant criterion on `ℂ`.** If `v : ℂ → EReal` satisfies `v < ⊤`
and is upper semicontinuous on `Ω ⊆ ℂ`, and every point `x ∈ Ω` admits a ball `ball x δ ⊆ Ω` and
a plurisubharmonic function `g` on `ball x δ` touching `v` from below at `x` (`g ≤ v` on
`ball x δ` and `g x = v x`), then `v` is plurisubharmonic on `Ω`. -/
theorem isPlurisubharmonicOn_of_locally_minorized {v : ℂ → EReal} {Ω : Set ℂ}
    (hv_top : ∀ z ∈ Ω, v z < ⊤) (hv_usc : UpperSemicontinuousOn v Ω)
    (hloc : ∀ x ∈ Ω, ∃ δ > 0, ball x δ ⊆ Ω ∧
      ∃ g : ℂ → EReal, IsPlurisubharmonicOn g (ball x δ) ∧
        (∀ y ∈ ball x δ, g y ≤ v y) ∧ g x = v x) :
    IsPlurisubharmonicOn v Ω := by
  refine isPlurisubharmonicOn_of_forall_le_circleAverage hv_top hv_usc
    fun z _ ρ hρ hcb ψ hψ_cont hψ_le ↦ ?_
  obtain ⟨P, hP_cont, hP_har, -, hP_sph, hP_z⟩ :=
    exists_planarPoissonExtension_disk hρ hψ_cont.continuousOn
  rw [← hP_z]
  let D : ℂ → EReal := fun w ↦ v w + ((-P w : ℝ) : EReal)
  have hD_usc : UpperSemicontinuousOn D (closedBall z ρ) :=
    (hv_usc.mono hcb).add' ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn
      hP_cont.neg).upperSemicontinuousOn fun _ _ ↦
        EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hD_le : ∀ w ∈ closedBall z ρ, D w ≤ 0 := by
    refine le_of_le_sphere_of_interior_max_open hρ hD_usc (fun w hw ↦ ?_) fun x₀ hx₀ hmax _ ↦ ?_
    · have hvP : v w ≤ (P w : EReal) := (hψ_le w hw).trans_eq (congrArg _ (hP_sph w hw).symm)
      have hsum : (P w : EReal) + ((-P w : ℝ) : EReal) = 0 := by
        rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
      exact (add_le_add hvP le_rfl).trans_eq hsum
    · obtain ⟨δ₁, hδ₁, hball_z⟩ := Metric.isOpen_iff.1 isOpen_ball x₀ hx₀
      obtain ⟨δ₂, hδ₂, -, g, hg_psh, hg_le, hg_eq⟩ := hloc x₀ (hcb (ball_subset_closedBall hx₀))
      let δ : ℝ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      have hbz : ball x₀ δ ⊆ ball z ρ := (ball_subset_ball (min_le_left _ _)).trans hball_z
      have hbg : ball x₀ δ ⊆ ball x₀ δ₂ := ball_subset_ball (min_le_right _ _)
      let G : ℂ → EReal := fun w ↦ g w + ((-P w : ℝ) : EReal)
      have hG_psh : IsPlurisubharmonicOn G (ball x₀ δ) :=
        (hg_psh.mono hbg).add (isPlurisubharmonicOn_coe_of_harmonicOnNhd (hP_har.mono hbz).neg)
      have hG_x₀ : G x₀ = D x₀ := by simp [G, D, hg_eq]
      have hG_const := hG_psh.eq_of_le_of_isConnected isOpen_ball
        ⟨⟨x₀, mem_ball_self hδ⟩, (convex_ball x₀ δ).isPreconnected⟩ (mem_ball_self hδ)
        fun w hw ↦ ((add_le_add (hg_le w (hbg hw)) le_rfl).trans
          (hmax w (ball_subset_closedBall (hbz hw)))).trans_eq hG_x₀.symm
      exact ⟨δ, hδ, hbz, fun w hw ↦ (hG_x₀ ▸ (hG_const w hw).symm).trans_le
        (add_le_add (hg_le w (hbg hw)) le_rfl)⟩
  have h1 := add_le_add (hD_le z (mem_closedBall_self hρ.le)) (le_refl (P z : EReal))
  have hcancel : D z + (P z : EReal) = v z := by
    dsimp only [D]
    rw [EReal.coe_neg, EReal.neg_coe_add_cancel_right]
  simpa [hcancel] using h1

/-- **Repaired collar disk gluing lemma.** Let `Ω ⊆ ℂ` be open, let `u` be plurisubharmonic on `Ω`,
and let `v : ℂ → EReal` agree with `u` on `Ω \ ball c R`, be plurisubharmonic on `Ω ∩ ball c R`,
upper semicontinuous on `Ω` with `v < ⊤`, and satisfy `u z ≤ v z` on an inner boundary collar
`{z ∈ Ω ∩ ball c R | r₀ ≤ ‖z - c‖}` for some `r₀ < R`. Then `v` is plurisubharmonic on `Ω`. -/
theorem isPlurisubharmonicOn_glue_disk {u v : ℂ → EReal} {Ω : Set ℂ} {c : ℂ} {R : ℝ}
    (hΩ : IsOpen Ω) (hu : IsPlurisubharmonicOn u Ω)
    (hagree : ∀ z ∈ Ω \ ball c R, v z = u z)
    (hv_ball : IsPlurisubharmonicOn v (Ω ∩ ball c R))
    (hv_usc : UpperSemicontinuousOn v Ω) (hv_top : ∀ z ∈ Ω, v z < ⊤)
    (hcollar : ∃ r₀ < R, ∀ z ∈ Ω ∩ ball c R, r₀ ≤ ‖z - c‖ → u z ≤ v z) :
    IsPlurisubharmonicOn v Ω := by
  obtain ⟨r₀, hr₀, hcol⟩ := hcollar
  refine isPlurisubharmonicOn_of_locally_minorized hv_top hv_usc fun x hx ↦ ?_
  by_cases hxb : x ∈ ball c R
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hΩ.inter isOpen_ball) x ⟨hx, hxb⟩
    exact ⟨δ, hδ, hball.trans inter_subset_left, v, hv_ball.mono hball, fun _ _ ↦ le_rfl, rfl⟩
  · by_cases hxs : x ∈ sphere c R
    · obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 hΩ x hx
      let δ : ℝ := min δ₁ (R - r₀)
      have hδ : 0 < δ := lt_min hδ₁ (sub_pos.2 hr₀)
      have hball_Ω : ball x δ ⊆ Ω := (ball_subset_ball (min_le_left _ _)).trans hball₁
      refine ⟨δ, hδ, hball_Ω, u, hu.mono hball_Ω, fun y hy ↦ ?_, (hagree x ⟨hx, hxb⟩).symm⟩
      by_cases hyb : y ∈ ball c R
      · refine hcol y ⟨hball_Ω hy, hyb⟩ ?_
        have htri := dist_triangle x y c; rw [dist_comm x y] at htri; rw [← dist_eq_norm]
        linarith [mem_sphere.1 hxs, (mem_ball.1 hy).trans_le (min_le_right _ _)]
      · exact (hagree y ⟨hball_Ω hy, hyb⟩).symm.le
    · have hx_out : x ∈ Ω \ closedBall c R :=
        ⟨hx, fun hcb ↦ hxs (mem_sphere.2 (le_antisymm (mem_closedBall.1 hcb)
          (not_lt.1 (by simpa [mem_ball] using hxb))))⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hΩ.sdiff isClosed_closedBall) x hx_out
      have hball_Ω : ball x δ ⊆ Ω := hball.trans sdiff_subset
      refine ⟨δ, hδ, hball_Ω, u, hu.mono hball_Ω, fun y hy ↦ ?_, (hagree x ⟨hx, hxb⟩).symm⟩
      exact (hagree y ⟨hball_Ω hy, fun hyb ↦ (hball hy).2 (ball_subset_closedBall hyb)⟩).symm.le

private lemma hasDerivWithinAt_nonneg_of_isLocalMax_Iic {g : ℝ → ℝ} {R d : ℝ}
    (hmax : IsLocalMax g R) (hd : HasDerivWithinAt g d (Iic R) R) : 0 ≤ d := by
  have hsub : Iio R ⊆ Iic R \ {R} := fun _ hx ↦ ⟨hx.le, hx.ne⟩
  have ht := (hasDerivWithinAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono R hsub)
  have : (𝓝[<] R).NeBot := nhdsLT_neBot R
  refine ge_of_tendsto ht ?_
  filter_upwards [nhdsWithin_le_nhds hmax, self_mem_nhdsWithin] with r hr_le hr_lt
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.2 hr_le) (sub_neg.2 hr_lt).le

private lemma hasDerivWithinAt_nonpos_of_isLocalMax_Ici {g : ℝ → ℝ} {R d : ℝ}
    (hmax : IsLocalMax g R) (hd : HasDerivWithinAt g d (Ici R) R) : d ≤ 0 := by
  have hsub : Ioi R ⊆ Ici R \ {R} := fun _ hx ↦ ⟨hx.le, hx.ne'⟩
  have ht := (hasDerivWithinAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono R hsub)
  have : (𝓝[>] R).NeBot := nhdsGT_neBot R
  refine le_of_tendsto ht ?_
  filter_upwards [nhdsWithin_le_nhds hmax, self_mem_nhdsWithin] with r hr_le hr_gt
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr_le) (sub_pos.2 hr_gt).le

/-- **Repaired boundary radial-derivative disk gluing criterion.** Let `Ω ⊆ ℂ` be open and let
`f : ℂ → ℝ` be continuous on `Ω`, plurisubharmonic on `Ω ∩ ball c R` (`0 < R`) and on
`Ω \ closedBall c R`. If at every boundary point `ξ ∈ Ω ∩ sphere c R` the inner radial derivative
`d₁` along `Iic R` is at most the outer radial derivative `d₂` along `Ici R`, then
`z ↦ (f z : EReal)` is plurisubharmonic on `Ω`. -/
theorem isPlurisubharmonicOn_glue_disk_of_radialDeriv_le {f : ℂ → ℝ} {Ω : Set ℂ} {c : ℂ} {R : ℝ}
    (hΩ : IsOpen Ω) (hR : 0 < R) (hf_cont : ContinuousOn f Ω)
    (hf_in : IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) (Ω ∩ ball c R))
    (hf_out : IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) (Ω \ closedBall c R))
    (hrd : ∀ ξ ∈ Ω ∩ sphere c R, ∃ d₁ d₂ : ℝ, d₁ ≤ d₂ ∧
      HasDerivWithinAt (fun r : ℝ ↦ f (c + r • (R⁻¹ • (ξ - c)))) d₁ (Iic R) R ∧
      HasDerivWithinAt (fun r : ℝ ↦ f (c + r • (R⁻¹ • (ξ - c)))) d₂ (Ici R) R) :
    IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) Ω := by
  refine (isPlurisubharmonicOn_coe_iff hf_cont).2 fun z _ v hD ↦ ?_
  rw [circleAverage_add_smul_eq]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · let ρ : ℝ := ‖v‖
    have hρ : 0 < ρ := norm_pos_iff.2 hv
    have hcb : closedBall z ρ ⊆ Ω := by rwa [image_add_smul_closedBall_one] at hD
    obtain ⟨P, hP_cont, hP_har, -, hP_sph, hP_z⟩ :=
      exists_planarPoissonExtension_disk hρ (hf_cont.mono (sphere_subset_closedBall.trans hcb))
    rw [← hP_z]
    suffices ∀ ε : ℝ, 0 < ε → f z - P z ≤ ε * (‖z - c‖ + ρ) by
      by_contra! hlt
      have hpos : 0 < ‖z - c‖ + ρ := add_pos_of_nonneg_of_pos (norm_nonneg _) hρ
      have h1 := this ((f z - P z) / (2 * (‖z - c‖ + ρ))) (div_pos (sub_pos.2 hlt) (by positivity))
      rw [show (f z - P z) / (2 * (‖z - c‖ + ρ)) * (‖z - c‖ + ρ) = (f z - P z) / 2 by
        field_simp [hpos.ne']] at h1
      linarith
    intro ε hε
    let D : ℂ → ℝ := fun w ↦ f w + ε * max 0 (‖w - c‖ - R) - P w
    have hD_cont : ContinuousOn D (closedBall z ρ) :=
      ((hf_cont.mono hcb).add (continuousOn_const.mul (continuous_const.max
        ((continuous_id.sub continuous_const).norm.sub continuous_const)).continuousOn)).sub hP_cont
    have hD_le : ∀ w ∈ closedBall z ρ, (D w : EReal) ≤ ((ε * (‖z - c‖ + ρ) : ℝ) : EReal) := by
      refine le_of_le_sphere_of_interior_max_open hρ
        ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn hD_cont).upperSemicontinuousOn
        (fun w hw ↦ ?_) (fun x₀ hx₀ hmax _ ↦ ?_)
      · rw [EReal.coe_le_coe_iff]
        have hwc : ‖w - c‖ ≤ ‖z - c‖ + ρ := by
          have := dist_triangle w z c; rw [mem_sphere.1 hw, dist_eq_norm, dist_eq_norm] at this
          linarith
        dsimp only [D]; rw [hP_sph w hw, add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left (max_le (by positivity) (by linarith)) hε.le
      · by_cases hx₀_sph : x₀ ∈ sphere c R
        · exfalso
          obtain ⟨d₁, d₂, hd12, hd₁, hd₂⟩ := hrd x₀ ⟨hcb (ball_subset_closedBall hx₀), hx₀_sph⟩
          let u₀ : ℂ := R⁻¹ • (x₀ - c)
          have hx₀_norm : ‖x₀ - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hx₀_sph
          have hu₀_norm : ‖u₀‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), hx₀_norm,
              inv_mul_cancel₀ hR.ne']
          let γ : ℝ → ℂ := fun r ↦ c + r • u₀
          have hγR : γ R = x₀ := by
            dsimp only [γ, u₀]; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
          have hγ_norm : ∀ r : ℝ, 0 ≤ r → ‖γ r - c‖ = r := fun r hr ↦ by
            rw [show γ r - c = r • u₀ from add_sub_cancel_left c _, norm_smul,
              Real.norm_of_nonneg hr, hu₀_norm, mul_one]
          have hPγ : HasDerivAt (fun r : ℝ ↦ P (γ r)) (fderiv ℝ P x₀ u₀) R := by
            have hP_at : HasFDerivAt P (fderiv ℝ P x₀) (γ R) := by
              rw [hγR]; exact ((hP_har x₀ hx₀).1.differentiableAt two_ne_zero).hasFDerivAt
            exact hP_at.comp_hasDerivAt R (by simpa only [one_smul, id_eq] using
              ((hasDerivAt_id R).smul_const u₀).const_add c)
          have hloc_max : IsLocalMax (fun r : ℝ ↦ D (γ r)) R := by
            have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
            exact (((hγ_cont.tendsto R).eventually (hγR.symm ▸ isOpen_ball.mem_nhds hx₀)).mono
              fun _ h ↦ ball_subset_closedBall h).mono fun r hr ↦ by
                dsimp only; rw [hγR]; exact EReal.coe_le_coe_iff.1 (hmax (γ r) hr)
          have hDx₀ : D (γ R) = f (γ R) - P (γ R) := by
            rw [hγR]; dsimp only [D]; rw [hx₀_norm, sub_self, max_self, mul_zero, add_zero]
          have hd_left : HasDerivWithinAt (fun r : ℝ ↦ D (γ r))
              (d₁ - fderiv ℝ P x₀ u₀) (Iic R) R :=
            (hd₁.sub hPγ.hasDerivWithinAt).congr_of_eventuallyEq (by
              filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hR), self_mem_nhdsWithin]
                with r hr_pos hr_le
              dsimp only [D]
              rw [hγ_norm r hr_pos.le, max_eq_left (sub_nonpos.2 hr_le), mul_zero, add_zero]
              rfl) hDx₀
          have hd_right : HasDerivWithinAt (fun r : ℝ ↦ D (γ r))
              (d₂ + ε - fderiv ℝ P x₀ u₀) (Ici R) R := by
            have hlin : HasDerivWithinAt (fun r : ℝ ↦ ε * (r - R)) ε (Ici R) R := by
              simpa using (((hasDerivAt_id R).sub_const R).const_mul ε).hasDerivWithinAt
            refine ((hd₂.add hlin).sub hPγ.hasDerivWithinAt).congr_of_eventuallyEq (by
              filter_upwards [self_mem_nhdsWithin] with r hr_ge
              dsimp only [D]
              rw [hγ_norm r (hR.le.trans hr_ge), max_eq_right (sub_nonneg.2 hr_ge)]
              rfl) ?_
            change D (γ R) = f (γ R) + ε * (R - R) - P (γ R)
            rw [hDx₀, sub_self, mul_zero, add_zero]
          linarith [hasDerivWithinAt_nonneg_of_isLocalMax_Iic hloc_max hd_left,
            hasDerivWithinAt_nonpos_of_isLocalMax_Ici hloc_max hd_right]
        · suffices ∃ δ > 0, ball x₀ δ ⊆ ball z ρ ∧
              IsPlurisubharmonicOn (fun w ↦ (D w : EReal)) (ball x₀ δ) by
            obtain ⟨δ, hδ, hbz, hD_psh⟩ := this
            have hconst := hD_psh.eq_of_le_of_isConnected isOpen_ball
              ⟨⟨x₀, mem_ball_self hδ⟩, (convex_ball x₀ δ).isPreconnected⟩ (mem_ball_self hδ)
              fun w hw ↦ hmax w (ball_subset_closedBall (hbz hw))
            exact ⟨δ, hδ, hbz, fun w hw ↦ (hconst w hw).ge⟩
          by_cases hx₀_in : x₀ ∈ ball c R
          · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter isOpen_ball) x₀
              ⟨hx₀, hx₀_in⟩
            refine ⟨δ, hδ, hball.trans inter_subset_left,
              ((hf_in.mono fun w hw ↦ ⟨hcb (ball_subset_closedBall (hball hw).1), (hball hw).2⟩).add
                (isPlurisubharmonicOn_coe_of_harmonicOnNhd
                  (hP_har.mono (hball.trans inter_subset_left)).neg)).congr fun w hw ↦ ?_⟩
            have hwc : ‖w - c‖ < R := by simpa [mem_ball, dist_eq_norm] using (hball hw).2
            dsimp only [D, Pi.add_apply, Pi.neg_apply]
            rw [← EReal.coe_add, EReal.coe_eq_coe_iff, max_eq_left (sub_nonpos.2 hwc.le),
              mul_zero, add_zero, sub_eq_add_neg]
          · have hx₀_out : x₀ ∈ Ω \ closedBall c R :=
              ⟨hcb (ball_subset_closedBall hx₀), fun hcb_c ↦ hx₀_sph (mem_sphere.2 (le_antisymm
                (mem_closedBall.1 hcb_c) (not_lt.1 (by simpa [mem_ball] using hx₀_in))))⟩
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
              (isOpen_ball.inter (hΩ.sdiff isClosed_closedBall)) x₀ ⟨hx₀, hx₀_out⟩
            have hlin_psh : IsPlurisubharmonicOn (fun w : ℂ ↦ ((ε * (‖w - c‖ - R) : ℝ) : EReal))
                (ball x₀ δ) := by
              have hn : IsPlurisubharmonicOn (fun w : ℂ ↦ ((‖w - c‖ : ℝ) : EReal)) (ball x₀ δ) :=
                (isPlurisubharmonicOn_norm_rpow (f := fun w : ℂ ↦ w - c) (p := 1) isOpen_ball
                  (differentiable_id.sub (differentiable_const c)).differentiableOn one_pos).congr
                  fun w _ ↦ by simp
              exact ((hn.add (isPlurisubharmonicOn_coe_const (-R) (ball x₀ δ))).const_mul hε.le)
                |>.congr fun w _ ↦ by
                  simp only [Pi.add_apply, ← EReal.coe_add, ← EReal.coe_mul, sub_eq_add_neg]
            refine ⟨δ, hδ, hball.trans inter_subset_left,
              (((hf_out.mono (hball.trans inter_subset_right)).add hlin_psh).add
                (isPlurisubharmonicOn_coe_of_harmonicOnNhd
                  (hP_har.mono (hball.trans inter_subset_left)).neg)).congr fun w hw ↦ ?_⟩
            have hwc : R < ‖w - c‖ := not_le.1 (by
              simpa [mem_closedBall, dist_eq_norm] using (hball hw).2.2)
            dsimp only [D, Pi.add_apply, Pi.neg_apply]
            rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff,
              max_eq_right (sub_nonneg.2 hwc.le)]; ring
    have h0 := EReal.coe_le_coe_iff.1 (hD_le z (mem_closedBall_self hρ.le))
    have hnn : 0 ≤ ε * max 0 (‖z - c‖ - R) := mul_nonneg hε.le (le_max_left _ _)
    dsimp only [D] at h0; linarith

private lemma laplacian_exp_mul_sub_one {ρ : ℂ → ℝ} {A : ℝ} {z : ℂ}
    (hρ : ContDiffAt ℝ 2 ρ z) :
    Δ (fun w ↦ Real.exp (A * ρ w) - 1) z =
      A * Real.exp (A * ρ z) * (A * ‖∇ ρ z‖ ^ 2 + Δ ρ z) := by
  have hexp : ContDiffAt ℝ 2 (fun w ↦ Real.exp (A * ρ w)) z :=
    Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul hρ)
  have hsub : (fun w ↦ Real.exp (A * ρ w) - 1) =
      (fun w ↦ Real.exp (A * ρ w)) + (fun _ ↦ (-1 : ℝ)) := by
    ext w; dsimp only [Pi.add_apply]; ring
  rw [hsub, hexp.laplacian_add contDiffAt_const, InnerProductSpace.laplacian_const, Pi.zero_apply,
    add_zero]
  have hF : ContDiffAt ℝ 2 (fun w : ℝ ↦ Real.exp (A * w)) (ρ z) :=
    (Real.contDiff_exp.comp ((contDiff_const (c := A)).mul contDiff_id)).contDiffAt
  have hcomp := hF.laplacian_comp hρ
  have hfun : (fun w ↦ Real.exp (A * w)) ∘ ρ = fun w ↦ Real.exp (A * ρ w) := rfl
  rw [hfun] at hcomp
  rw [hcomp]
  have hd1 : deriv (fun w : ℝ ↦ Real.exp (A * w)) = fun w : ℝ ↦ A * Real.exp (A * w) := by
    ext w
    have := ((hasDerivAt_id w).const_mul A).exp
    simpa [mul_comm] using this.deriv
  have hd2 : deriv (deriv fun w : ℝ ↦ Real.exp (A * w)) =
      fun w : ℝ ↦ A ^ 2 * Real.exp (A * w) := by
    rw [hd1]; ext w
    have := (((hasDerivAt_id w).const_mul A).exp).const_mul A
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using this.deriv
  rw [hd2, hd1]; ring

/-- **General `C²`-boundary normal-derivative gluing criterion on `ℂ`.** Let `Ω, Ω₁ ⊆ ℂ` be open,
and let `f : ℂ → ℝ` be continuous on `Ω`, plurisubharmonic on `Ω ∩ Ω₁` and on
`Ω \ closure Ω₁`. Suppose every boundary point `ξ ∈ Ω ∩ frontier Ω₁` admits an open neighborhood
`U` of `ξ` and a `C²` defining function `ρ : ℂ → ℝ` on `U` (`∀ z ∈ U, z ∈ Ω₁ ↔ ρ z < 0`,
`∇ ρ ξ ≠ 0`) such that at every point `η ∈ U ∩ Ω ∩ frontier Ω₁` with `∇ ρ η ≠ 0` and outward unit
normal `n η = ‖∇ ρ η‖⁻¹ • ∇ ρ η`, the one-sided directional derivatives of `f` along
`t ↦ η + (t : ℂ) * n η` from inside (`Iic 0`, `d₁`) and outside (`Ici 0`, `d₂`) satisfy
`d₁ ≤ d₂`. Then `z ↦ (f z : EReal)` is plurisubharmonic on `Ω`. -/
theorem isPlurisubharmonicOn_glue_of_normalDeriv_le {f : ℂ → ℝ} {Ω Ω₁ : Set ℂ}
    (hΩ : IsOpen Ω) (hΩ₁ : IsOpen Ω₁) (hf_cont : ContinuousOn f Ω)
    (hf_in : IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) (Ω ∩ Ω₁))
    (hf_out : IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) (Ω \ closure Ω₁))
    (hbd : ∀ ξ ∈ Ω ∩ frontier Ω₁, ∃ U : Set ℂ, IsOpen U ∧ ξ ∈ U ∧
      ∃ ρ : ℂ → ℝ, ContDiffOn ℝ 2 ρ U ∧ (∀ z ∈ U, z ∈ Ω₁ ↔ ρ z < 0) ∧ ∇ ρ ξ ≠ 0 ∧
        ∀ η ∈ U ∩ Ω ∩ frontier Ω₁, ∇ ρ η ≠ 0 →
          let n := ‖∇ ρ η‖⁻¹ • ∇ ρ η
          ∃ d₁ d₂ : ℝ, d₁ ≤ d₂ ∧
            HasDerivWithinAt (fun t : ℝ ↦ f (η + (t : ℂ) * n)) d₁ (Iic 0) 0 ∧
            HasDerivWithinAt (fun t : ℝ ↦ f (η + (t : ℂ) * n)) d₂ (Ici 0) 0) :
    IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) Ω := by
  refine isPlurisubharmonicOn_of_locally_minorized
    (fun _ _ ↦ EReal.coe_lt_top _)
    ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn hf_cont).upperSemicontinuousOn
    fun ξ hξ ↦ ?_
  by_cases hξ_in : ξ ∈ Ω₁
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hΩ.inter hΩ₁) ξ ⟨hξ, hξ_in⟩
    exact ⟨δ, hδ, hball.trans inter_subset_left, fun z ↦ (f z : EReal), hf_in.mono hball,
      fun _ _ ↦ le_rfl, rfl⟩
  · by_cases hξ_cl : ξ ∈ closure Ω₁
    · have hξ_fr : ξ ∈ Ω ∩ frontier Ω₁ := ⟨hξ, hξ_cl, by rwa [hΩ₁.interior_eq]⟩
      obtain ⟨U, hU, hξU, ρ, hρ_c2, hρ_in, hgrad_ξ, hnd⟩ := hbd ξ hξ_fr
      have hρ_at : ContDiffAt ℝ 2 ρ ξ := hρ_c2.contDiffAt (hU.mem_nhds hξU)
      have hgrad_cont : ContinuousAt (fun z ↦ ∇ ρ z) ξ := by
        have hfd : ContinuousAt (fderiv ℝ ρ) ξ :=
          (hρ_c2.continuousOn_fderiv_of_isOpen hU (by norm_num)).continuousAt (hU.mem_nhds hξU)
        have hdual : (fun z ↦ ∇ ρ z) = fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ ρ z) :=
          funext fun z ↦ by
            apply (InnerProductSpace.toDual ℝ ℂ).injective
            simp [toDual_gradient]
        rw [hdual]
        exact (InnerProductSpace.toDual ℝ ℂ).symm.continuous.continuousAt.comp hfd
      let A : ℝ := max 1 ((|Δ ρ ξ| + 1) / (‖∇ ρ ξ‖ ^ 2 / 2))
      have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hgrad_pos : 0 < ‖∇ ρ ξ‖ ^ 2 / 2 := by
        have := norm_pos_iff.2 hgrad_ξ
        positivity
      have hcond_ξ : 0 < A * ‖∇ ρ ξ‖ ^ 2 + Δ ρ ξ := by
        have hmul : |Δ ρ ξ| + 1 ≤ A * (‖∇ ρ ξ‖ ^ 2 / 2) :=
          (div_le_iff₀ hgrad_pos).1 (le_max_right _ _)
        have h1 : |Δ ρ ξ| + 1 ≤ A * ‖∇ ρ ξ‖ ^ 2 := by
          nlinarith [mul_pos hA_pos hgrad_pos]
        linarith [neg_abs_le (Δ ρ ξ)]
      let h : ℂ → ℝ := fun z ↦ Real.exp (A * ρ z) - 1
      have hh_c2 : ContDiffOn ℝ 2 h U :=
        ((Real.contDiff_exp.contDiffOn.comp (contDiffOn_const.mul hρ_c2) (mapsTo_univ _ _)).sub
          contDiffOn_const)
      have hΔh_cont : ContinuousAt (Δ h) ξ :=
        (hh_c2.continuousOn_laplacian hU).continuousAt (hU.mem_nhds hξU)
      have hΔh_pos : 0 < Δ h ξ := by
        rw [laplacian_exp_mul_sub_one hρ_at]
        exact mul_pos (mul_pos hA_pos (Real.exp_pos _)) hcond_ξ
      have hev_UΩ : ∀ᶠ z in 𝓝 ξ, z ∈ U ∩ Ω := (hU.inter hΩ).mem_nhds ⟨hξU, hξ⟩
      have hev : ∀ᶠ z in 𝓝 ξ, z ∈ U ∩ Ω ∧ ∇ ρ z ≠ 0 ∧ 0 < Δ h z :=
        (hev_UΩ.and (hgrad_cont.norm.eventually_ne (norm_pos_iff.2 hgrad_ξ).ne')).and
          (hΔh_cont.eventually (Ioi_mem_nhds hΔh_pos)) |>.mono
            fun z ⟨⟨hzUΩ, hgn⟩, hΔz⟩ ↦ ⟨hzUΩ, fun hz0 ↦ hgn (by simp [hz0]), hΔz⟩
      obtain ⟨δ, hδ_pos, hball_ev⟩ := Metric.eventually_nhds_iff_ball.1 hev
      have hball_U : ball ξ δ ⊆ U := fun z hz ↦ (hball_ev z hz).1.1
      have hball_Ω : ball ξ δ ⊆ Ω := fun z hz ↦ (hball_ev z hz).1.2
      have hh_psh : IsPlurisubharmonicOn (fun z ↦ (h z : EReal)) (ball ξ δ) :=
        isPlurisubharmonicOn_coe_of_laplacian_nonneg isOpen_ball (hh_c2.mono hball_U)
          fun z hz ↦ (hball_ev z hz).2.2.le
      have hf_glue : IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) (ball ξ δ) := by
        refine (isPlurisubharmonicOn_coe_iff (hf_cont.mono hball_Ω)).2 fun z _ v hD ↦ ?_
        rw [circleAverage_add_smul_eq]
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · let r₀ : ℝ := ‖v‖
          have hr₀ : 0 < r₀ := norm_pos_iff.2 hv
          have hcb : closedBall z r₀ ⊆ ball ξ δ := by rwa [image_add_smul_closedBall_one] at hD
          obtain ⟨P, hP_cont, hP_har, -, hP_sph, hP_z⟩ :=
            exists_planarPoissonExtension_disk hr₀
              (hf_cont.mono (sphere_subset_closedBall.trans (hcb.trans hball_Ω)))
          rw [← hP_z]
          have hmax_cont : ContinuousOn (fun w ↦ max 0 (h w)) (closedBall z r₀) :=
            (continuous_const.max continuous_id).comp_continuousOn
              (hh_c2.continuousOn.mono (hcb.trans hball_U))
          have hbdd_h : ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ closedBall z r₀, max 0 (h w) ≤ M := by
            obtain ⟨w₀, _, hw₀_max⟩ := (isCompact_closedBall z r₀).exists_isMaxOn
              (nonempty_closedBall.2 hr₀.le) hmax_cont
            exact ⟨max 0 (h w₀), le_max_left _ _, fun w hw ↦ hw₀_max hw⟩
          obtain ⟨M, hM_nn, hM_le⟩ := hbdd_h
          suffices ∀ ε : ℝ, 0 < ε → f z - P z ≤ ε * M by
            by_contra! hlt
            rcases eq_or_lt_of_le hM_nn with rfl | hM_pos
            · have := this 1 zero_lt_one; linarith
            · have h1 := this ((f z - P z) / (2 * M)) (div_pos (sub_pos.2 hlt) (by positivity))
              rw [show (f z - P z) / (2 * M) * M = (f z - P z) / 2 by field_simp [hM_pos.ne']] at h1
              linarith
          intro ε hε
          let D : ℂ → ℝ := fun w ↦ f w + ε * max 0 (h w) - P w
          have hD_cont : ContinuousOn D (closedBall z r₀) :=
            ((hf_cont.mono (hcb.trans hball_Ω)).add (continuousOn_const.mul hmax_cont)).sub hP_cont
          have hD_le : ∀ w ∈ closedBall z r₀, (D w : EReal) ≤ ((ε * M : ℝ) : EReal) := by
            refine le_of_le_sphere_of_interior_max_open hr₀
              ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn
                hD_cont).upperSemicontinuousOn
              (fun w hw ↦ ?_) (fun x₀ hx₀ hmax _ ↦ ?_)
            · rw [EReal.coe_le_coe_iff]
              dsimp only [D]; rw [hP_sph w hw, add_sub_cancel_left]
              exact mul_le_mul_of_nonneg_left (hM_le w (sphere_subset_closedBall hw)) hε.le
            · have hx₀_ball : x₀ ∈ ball ξ δ := hcb (ball_subset_closedBall hx₀)
              have hx₀_U : x₀ ∈ U := hball_U hx₀_ball
              by_cases hx₀_fr : x₀ ∈ frontier Ω₁
              · exfalso
                have hgrad_x₀ : ∇ ρ x₀ ≠ 0 := (hball_ev x₀ hx₀_ball).2.1
                obtain ⟨d₁, d₂, hd12, hd₁, hd₂⟩ :=
                  hnd x₀ ⟨⟨hx₀_U, hball_Ω hx₀_ball⟩, hx₀_fr⟩ hgrad_x₀
                let n : ℂ := ‖∇ ρ x₀‖⁻¹ • ∇ ρ x₀
                let γ : ℝ → ℂ := fun t ↦ x₀ + (t : ℂ) * n
                have hγ0 : γ 0 = x₀ := by simp [γ]
                have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
                have hγ_deriv : HasDerivAt γ n 0 := by
                  simpa only [γ, zero_add, Complex.ofReal_zero, zero_mul, id_eq,
                    Complex.ofReal_one, one_mul] using
                    (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const n).const_add x₀
                have hρ_x₀ : ρ x₀ = 0 := by
                  by_contra hne
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · have hx₀_in := (hρ_in x₀ hx₀_U).2 hlt
                    exact hx₀_fr.2 (by rwa [hΩ₁.interior_eq])
                  · have hρ_cont : ContinuousAt ρ x₀ :=
                      hρ_c2.continuousOn.continuousAt (hU.mem_nhds hx₀_U)
                    have hUx₀ : ∀ᶠ w in 𝓝 x₀, w ∈ U := hU.mem_nhds hx₀_U
                    have hnhds : ∀ᶠ w in 𝓝 x₀, w ∉ Ω₁ :=
                      (hUx₀.and (hρ_cont.eventually (Ioi_mem_nhds hgt))).mono
                        fun w ⟨hwU, hwpos⟩ hw_in ↦ hwpos.not_gt ((hρ_in w hwU).1 hw_in)
                    exact (mem_closure_iff_frequently.1 hx₀_fr.1) hnhds
                have hh_x₀ : h x₀ = 0 := by simp [h, hρ_x₀]
                have hρ_d : HasDerivAt (fun t : ℝ ↦ ρ (γ t)) ‖∇ ρ x₀‖ 0 := by
                  have hgrad := ((hρ_c2.differentiableOn (by norm_num)).hasGradientAt
                    (hU.mem_nhds hx₀_U))
                  have hfd_γ0 : HasFDerivAt ρ (InnerProductSpace.toDual ℝ ℂ (∇ ρ x₀)) (γ 0) :=
                    hγ0.symm ▸ hgrad.hasFDerivAt
                  have hcomp := hfd_γ0.comp_hasDerivAt 0 hγ_deriv
                  have hinner : InnerProductSpace.toDual ℝ ℂ (∇ ρ x₀) n = ‖∇ ρ x₀‖ := by
                    simp only [toDual_apply_apply, n, inner_smul_right,
                      real_inner_self_eq_norm_sq]
                    rw [sq, ← mul_assoc, inv_mul_cancel₀ (norm_pos_iff.2 hgrad_x₀).ne', one_mul]
                  rw [← hinner]
                  exact hcomp
                have hh_d : HasDerivAt (fun t : ℝ ↦ h (γ t)) (A * ‖∇ ρ x₀‖) 0 := by
                  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (A * ρ (γ t)) - 1)
                      (Real.exp (A * ρ (γ 0)) * (A * ‖∇ ρ x₀‖)) 0 :=
                    ((hρ_d.const_mul A).exp).sub_const 1
                  simpa [h, hγ0, hρ_x₀, mul_comm, mul_assoc] using he
                have hρ_pos_d : 0 < ‖∇ ρ x₀‖ := norm_pos_iff.2 hgrad_x₀
                have hρ_neg_Iio : ∀ᶠ t in 𝓝[<] (0 : ℝ), ρ (γ t) < 0 := by
                  have hslope := (hasDerivAt_iff_tendsto_slope.1 hρ_d).mono_left
                    (nhdsWithin_mono 0 fun _ ht ↦ mem_compl_singleton_iff.2 (mem_Iio.1 ht).ne)
                  have hlt_sl := hslope.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < ‖∇ ρ x₀‖))
                  filter_upwards [hlt_sl, self_mem_nhdsWithin] with t ht_sl ht_lt
                  have htn : t < 0 := mem_Iio.1 ht_lt
                  rw [slope_def_field, sub_zero, hγ0, hρ_x₀, sub_zero,
                    lt_div_iff_of_neg htn, zero_mul] at ht_sl
                  exact ht_sl
                have hρ_pos_Ioi : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ρ (γ t) := by
                  have hslope := (hasDerivAt_iff_tendsto_slope.1 hρ_d).mono_left
                    (nhdsWithin_mono 0 fun _ ht ↦ mem_compl_singleton_iff.2 (mem_Ioi.1 ht).ne')
                  have hlt_sl := hslope.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < ‖∇ ρ x₀‖))
                  filter_upwards [hlt_sl, self_mem_nhdsWithin] with t ht_sl ht_gt
                  have htp : 0 < t := mem_Ioi.1 ht_gt
                  rw [slope_def_field, sub_zero, hγ0, hρ_x₀, sub_zero,
                    lt_div_iff₀ htp, zero_mul] at ht_sl
                  exact ht_sl
                have hγ_ball : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ ball z r₀ :=
                  (hγ_cont.tendsto 0).eventually
                    (show ball z r₀ ∈ 𝓝 (γ 0) by rw [hγ0]; exact isOpen_ball.mem_nhds hx₀)
                have hloc_max : IsLocalMax (fun t : ℝ ↦ D (γ t)) 0 :=
                  (hγ_ball.mono fun _ h ↦ ball_subset_closedBall h).mono fun t ht ↦ by
                    dsimp only; rw [hγ0]
                    exact EReal.coe_le_coe_iff.1 (hmax (γ t) ht)
                have hPγ : HasDerivAt (fun t : ℝ ↦ P (γ t)) (fderiv ℝ P x₀ n) 0 := by
                  have hP_at : HasFDerivAt P (fderiv ℝ P x₀) (γ 0) := by
                    rw [hγ0]
                    exact ((hP_har x₀ hx₀).1.differentiableAt two_ne_zero).hasFDerivAt
                  exact hP_at.comp_hasDerivAt 0 hγ_deriv
                have hDx₀ : D (γ 0) = f (γ 0) - P (γ 0) := by
                  rw [hγ0]; dsimp only [D]; rw [hh_x₀, max_self, mul_zero, add_zero]
                have hd₁' : HasDerivWithinAt (fun t : ℝ ↦ f (γ t)) d₁ (Iic 0) 0 := by
                  simpa only [γ, n, smul_eq_mul] using hd₁
                have hd₂' : HasDerivWithinAt (fun t : ℝ ↦ f (γ t)) d₂ (Ici 0) 0 := by
                  simpa only [γ, n, smul_eq_mul] using hd₂
                have hd_left : HasDerivWithinAt (fun t : ℝ ↦ D (γ t))
                    (d₁ - fderiv ℝ P x₀ n) (Iic 0) 0 := by
                  have h_lt : ∀ᶠ t in 𝓝[<] (0 : ℝ), D (γ t) = f (γ t) - P (γ t) := by
                    filter_upwards [hρ_neg_Iio] with t ht_ρ
                    dsimp only [D]
                    have hh_neg : h (γ t) ≤ 0 := by
                      have hmul : A * ρ (γ t) ≤ 0 :=
                        mul_nonpos_of_nonneg_of_nonpos hA_pos.le ht_ρ.le
                      dsimp only [h]; linarith [Real.exp_le_one_iff.2 hmul]
                    rw [max_eq_left hh_neg, mul_zero, add_zero]
                  have h_ev : (fun t : ℝ ↦ D (γ t)) =ᶠ[𝓝[Iic 0] (0 : ℝ)]
                      fun t : ℝ ↦ f (γ t) - P (γ t) := by
                    have h1 := eventually_nhdsWithin_iff.1 h_lt
                    refine eventually_nhdsWithin_iff.2 (h1.mono fun t ht hle ↦ ?_)
                    rcases eq_or_lt_of_le (mem_Iic.1 hle) with rfl | hlt
                    · exact hDx₀
                    · exact ht (mem_Iio.2 hlt)
                  exact (hd₁'.sub hPγ.hasDerivWithinAt).congr_of_eventuallyEq h_ev hDx₀
                have hd_right : HasDerivWithinAt (fun t : ℝ ↦ D (γ t))
                    (d₂ + ε * (A * ‖∇ ρ x₀‖) - fderiv ℝ P x₀ n) (Ici 0) 0 := by
                  have hh_mul : HasDerivWithinAt (fun t : ℝ ↦ ε * h (γ t))
                      (ε * (A * ‖∇ ρ x₀‖)) (Ici 0) 0 :=
                    (hh_d.const_mul ε).hasDerivWithinAt
                  have h_gt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
                      D (γ t) = f (γ t) + ε * h (γ t) - P (γ t) := by
                    filter_upwards [hρ_pos_Ioi] with t ht_ρ
                    dsimp only [D]
                    have hh_nn : 0 ≤ h (γ t) := by
                      have hmul : 0 ≤ A * ρ (γ t) := mul_nonneg hA_pos.le ht_ρ.le
                      dsimp only [h]; linarith [Real.one_le_exp hmul]
                    rw [max_eq_right hh_nn]
                  have hDx₀' : D (γ 0) = f (γ 0) + ε * h (γ 0) - P (γ 0) := by
                    rw [hDx₀, hγ0, hh_x₀, mul_zero, add_zero]
                  have h_ev : (fun t : ℝ ↦ D (γ t)) =ᶠ[𝓝[Ici 0] (0 : ℝ)]
                      fun t : ℝ ↦ f (γ t) + ε * h (γ t) - P (γ t) := by
                    have h1 := eventually_nhdsWithin_iff.1 h_gt
                    refine eventually_nhdsWithin_iff.2 (h1.mono fun t ht hge ↦ ?_)
                    rcases eq_or_lt_of_le (mem_Ici.1 hge) with rfl | hgt
                    · exact hDx₀'
                    · exact ht (mem_Ioi.2 hgt)
                  exact ((hd₂'.add hh_mul).sub hPγ.hasDerivWithinAt).congr_of_eventuallyEq
                    h_ev hDx₀'
                have hge0 := hasDerivWithinAt_nonneg_of_isLocalMax_Iic hloc_max hd_left
                have hle0 := hasDerivWithinAt_nonpos_of_isLocalMax_Ici hloc_max hd_right
                have hεA : 0 < ε * (A * ‖∇ ρ x₀‖) := mul_pos hε (mul_pos hA_pos hρ_pos_d)
                linarith
              · suffices ∃ δ' > 0, ball x₀ δ' ⊆ ball z r₀ ∧
                    IsPlurisubharmonicOn (fun w ↦ (D w : EReal)) (ball x₀ δ') by
                  obtain ⟨δ', hδ', hbz, hD_psh⟩ := this
                  have hconst := hD_psh.eq_of_le_of_isConnected isOpen_ball
                    ⟨⟨x₀, mem_ball_self hδ'⟩, (convex_ball x₀ δ').isPreconnected⟩
                    (mem_ball_self hδ') fun w hw ↦ hmax w (ball_subset_closedBall (hbz hw))
                  exact ⟨δ', hδ', hbz, fun w hw ↦ (hconst w hw).ge⟩
                have hh_max_psh : IsPlurisubharmonicOn
                    (fun w : ℂ ↦ ((ε * max 0 (h w) : ℝ) : EReal)) (ball ξ δ) := by
                  have hm := hh_psh.max (isPlurisubharmonicOn_coe_const 0 (ball ξ δ))
                  have h1 : IsPlurisubharmonicOn (fun w : ℂ ↦ ((max 0 (h w) : ℝ) : EReal))
                      (ball ξ δ) := by
                    refine hm.congr fun w _ ↦ ?_
                    rcases le_total 0 (h w) with hw | hw
                    · simp [hw]
                    · simp [hw]
                  exact (h1.const_mul hε.le).congr fun w _ ↦ by
                    simp only [← EReal.coe_mul]
                by_cases hx₀_in : x₀ ∈ Ω₁
                · obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter hΩ₁) x₀
                    ⟨hx₀, hx₀_in⟩
                  have hbz : ball x₀ δ' ⊆ ball z r₀ := hball.trans inter_subset_left
                  have hf_sub := hf_in.mono fun w hw ↦
                    ⟨hball_Ω (hcb (ball_subset_closedBall (hbz hw))), (hball hw).2⟩
                  have hm_sub := hh_max_psh.mono (hbz.trans ball_subset_closedBall |>.trans hcb)
                  have hp_sub := isPlurisubharmonicOn_coe_of_harmonicOnNhd (hP_har.mono hbz).neg
                  refine ⟨δ', hδ', hbz, ((hf_sub.add hm_sub).add hp_sub).congr fun w _ ↦ ?_⟩
                  dsimp only [D, Pi.add_apply, Pi.neg_apply]
                  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff, sub_eq_add_neg]
                · have hx₀_out : x₀ ∈ Ω \ closure Ω₁ := by
                    refine ⟨hball_Ω hx₀_ball, fun hcl ↦ hx₀_fr ⟨hcl, ?_⟩⟩
                    rwa [hΩ₁.interior_eq]
                  obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.1
                    (isOpen_ball.inter (hΩ.sdiff isClosed_closure)) x₀ ⟨hx₀, hx₀_out⟩
                  have hbz : ball x₀ δ' ⊆ ball z r₀ := hball.trans inter_subset_left
                  have hf_sub := hf_out.mono (hball.trans inter_subset_right)
                  have hm_sub := hh_max_psh.mono (hbz.trans ball_subset_closedBall |>.trans hcb)
                  have hp_sub := isPlurisubharmonicOn_coe_of_harmonicOnNhd (hP_har.mono hbz).neg
                  refine ⟨δ', hδ', hbz, ((hf_sub.add hm_sub).add hp_sub).congr fun w _ ↦ ?_⟩
                  dsimp only [D, Pi.add_apply, Pi.neg_apply]
                  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff, sub_eq_add_neg]
          have h0 := EReal.coe_le_coe_iff.1 (hD_le z (mem_closedBall_self hr₀.le))
          have hnn : 0 ≤ ε * max 0 (h z) := mul_nonneg hε.le (le_max_left _ _)
          dsimp only [D] at h0; linarith
      exact ⟨δ, hδ_pos, hball_Ω, fun z ↦ (f z : EReal), hf_glue, fun _ _ ↦ le_rfl, rfl⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hΩ.sdiff isClosed_closure) ξ ⟨hξ, hξ_cl⟩
      exact ⟨δ, hδ, hball.trans sdiff_subset, fun z ↦ (f z : EReal), hf_out.mono hball,
        fun _ _ ↦ le_rfl, rfl⟩

/-- **General `C²`-boundary gluing criterion in outer-normal sum form (`∂f/∂n₁ + ∂f/∂n₂ ≤ 0`).**
Equivalent formulation of `Complex.isPlurisubharmonicOn_glue_of_normalDeriv_le` using the outer
unit normal `n₁ = ‖∇ ρ η‖⁻¹ • ∇ ρ η` to `Ω₁` and the outer unit normal `n₂ = -n₁` to `Ω \ Ω₁`,
both differentiated along `Iic 0` at `0`. -/
theorem isPlurisubharmonicOn_glue_of_normalDeriv_add_nonpos {f : ℂ → ℝ} {Ω Ω₁ : Set ℂ}
    (hΩ : IsOpen Ω) (hΩ₁ : IsOpen Ω₁) (hf_cont : ContinuousOn f Ω)
    (hf_in : IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) (Ω ∩ Ω₁))
    (hf_out : IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) (Ω \ closure Ω₁))
    (hbd : ∀ ξ ∈ Ω ∩ frontier Ω₁, ∃ U : Set ℂ, IsOpen U ∧ ξ ∈ U ∧
      ∃ ρ : ℂ → ℝ, ContDiffOn ℝ 2 ρ U ∧ (∀ z ∈ U, z ∈ Ω₁ ↔ ρ z < 0) ∧ ∇ ρ ξ ≠ 0 ∧
        ∀ η ∈ U ∩ Ω ∩ frontier Ω₁, ∇ ρ η ≠ 0 →
          let n₁ := ‖∇ ρ η‖⁻¹ • ∇ ρ η
          ∃ d₁ d₂ : ℝ, d₁ + d₂ ≤ 0 ∧
            HasDerivWithinAt (fun t : ℝ ↦ f (η + (t : ℂ) * n₁)) d₁ (Iic 0) 0 ∧
            HasDerivWithinAt (fun t : ℝ ↦ f (η + (t : ℂ) * (-n₁))) d₂ (Iic 0) 0) :
    IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) Ω := by
  refine isPlurisubharmonicOn_glue_of_normalDeriv_le hΩ hΩ₁ hf_cont hf_in hf_out fun ξ hξ ↦ ?_
  obtain ⟨U, hU, hξU, ρ, hρ_c2, hρ_in, hgrad_ξ, hnd⟩ := hbd ξ hξ
  refine ⟨U, hU, hξU, ρ, hρ_c2, hρ_in, hgrad_ξ, fun η hη hgrad_η ↦ ?_⟩
  obtain ⟨d₁, d₂, hsum, hd₁, hd₂⟩ := hnd η hη hgrad_η
  refine ⟨d₁, -d₂, by linarith, hd₁, ?_⟩
  have hneg : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1) (Ici 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ ↦ -t) (Ici (0 : ℝ)) (Iic (0 : ℝ)) :=
    fun t ht ↦ neg_nonpos.2 (mem_Ici.1 ht)
  have hcomp := (show HasDerivWithinAt (fun s : ℝ ↦ f (η + (s : ℂ) * (-(‖∇ ρ η‖⁻¹ • ∇ ρ η))))
      d₂ (Iic 0) (-0) by simpa using hd₂).comp (0 : ℝ) hneg hmaps
  have hfun : (fun s : ℝ ↦ f (η + (s : ℂ) * (-(‖∇ ρ η‖⁻¹ • ∇ ρ η)))) ∘ (fun t : ℝ ↦ -t) =
      fun t : ℝ ↦ f (η + (t : ℂ) * (‖∇ ρ η‖⁻¹ • ∇ ρ η)) := by
    ext t; simp [Function.comp_apply, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
  rw [hfun, mul_neg_one] at hcomp
  exact hcomp

/-- **Bounded non-disk `C²`-domain witness for `isPlurisubharmonicOn_glue_of_normalDeriv_le`.**
For the bounded ellipse `Ω₁ = {z : ℂ | z.re ^ 2 + 4 * z.im ^ 2 < 1}` and
`f z = max 0 (z.re ^ 2 + 4 * z.im ^ 2 - 1)`, `z ↦ (f z : EReal)` is globally plurisubharmonic on
`ℂ`. -/
theorem isPlurisubharmonicOn_glue_ellipse_witness :
    IsPlurisubharmonicOn (fun z : ℂ ↦ ((max 0 (z.re ^ 2 + 4 * z.im ^ 2 - 1) : ℝ) : EReal))
      Set.univ := by
  let ρ : ℂ → ℝ := fun z ↦ z.re ^ 2 + 4 * z.im ^ 2 - 1
  let Ω₁ : Set ℂ := {z : ℂ | ρ z < 0}
  let f : ℂ → ℝ := fun z ↦ max 0 (ρ z)
  have hρ_c2 : ContDiff ℝ 2 ρ :=
    ((Complex.reCLM.contDiff.pow 2).add (contDiff_const.mul (Complex.imCLM.contDiff.pow 2))).sub
      contDiff_const
  have hΩ₁ : IsOpen Ω₁ := isOpen_lt hρ_c2.continuous continuous_const
  have hf_cont : Continuous f := continuous_const.max hρ_c2.continuous
  have hgrad_eq : ∀ z : ℂ, ∇ ρ z = ⟨2 * z.re, 8 * z.im⟩ := fun z ↦ by
    have hfd : HasFDerivAt ρ (InnerProductSpace.toDual ℝ ℂ ⟨2 * z.re, 8 * z.im⟩) z := by
      have hre : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
        simpa [pow_one] using (Complex.reCLM.hasFDerivAt (x := z)).pow 2
      have him : HasFDerivAt (fun w : ℂ ↦ (4 : ℝ) * w.im ^ 2) ((8 * z.im) • Complex.imCLM) z := by
        have h1 := ((Complex.imCLM.hasFDerivAt (x := z)).pow 2).const_mul (4 : ℝ)
        have heq : (8 * z.im) • Complex.imCLM =
            (4 : ℝ) • ((2 : ℕ) • Complex.imCLM z ^ (2 - 1)) • Complex.imCLM := by
          ext v; simp [Complex.imCLM_apply]; ring
        rw [heq]; exact h1
      have hsum := (hre.add him).sub (hasFDerivAt_const (1 : ℝ) z)
      have heq : InnerProductSpace.toDual ℝ ℂ ⟨2 * z.re, 8 * z.im⟩ =
          (2 * z.re) • Complex.reCLM + (8 * z.im) • Complex.imCLM - 0 := by
        ext v
        simp [toDual_apply_apply, Complex.inner, Complex.reCLM_apply, Complex.imCLM_apply]
        ring
      rw [heq]; exact hsum
    exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient
  have hρ_psh : IsPlurisubharmonicOn (fun z ↦ (ρ z : EReal)) Set.univ := by
    refine isPlurisubharmonicOn_coe_of_laplacian_nonneg isOpen_univ hρ_c2.contDiffOn fun z _ ↦ ?_
    have hre_c2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ w.re ^ 2) z :=
      (Complex.reCLM.contDiff.pow 2).contDiffAt
    have him_c2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ (4 : ℝ) * w.im ^ 2) z :=
      (contDiff_const.mul (Complex.imCLM.contDiff.pow 2)).contDiffAt
    have hΔ_eq : Δ ρ z = Δ (fun w : ℂ ↦ w.re ^ 2) z + Δ (fun w : ℂ ↦ (4 : ℝ) * w.im ^ 2) z := by
      have hsplit : ρ =
          (fun w : ℂ ↦ w.re ^ 2 + (4 : ℝ) * w.im ^ 2) + fun _ ↦ (-1 : ℝ) := by
        ext w; dsimp only [ρ, Pi.add_apply]; ring
      have hadd : (fun w : ℂ ↦ w.re ^ 2 + (4 : ℝ) * w.im ^ 2) =
          (fun w : ℂ ↦ w.re ^ 2) + fun w : ℂ ↦ (4 : ℝ) * w.im ^ 2 := rfl
      rw [hsplit, (hre_c2.add him_c2).laplacian_add contDiffAt_const,
        InnerProductSpace.laplacian_const, Pi.zero_apply, add_zero, hadd,
        hre_c2.laplacian_add him_c2]
    have hΔre : Δ (fun w : ℂ ↦ w.re ^ 2) z = 2 := by
      have hsq : ContDiffAt ℝ 2 (fun x : ℝ ↦ x ^ 2) z.re :=
        (contDiff_id.pow 2 : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2)).contDiffAt
      have h := hsq.laplacian_comp (Complex.reCLM.contDiff.contDiffAt (x := z))
      have hfun : (fun x : ℝ ↦ x ^ 2) ∘ Complex.re = fun w : ℂ ↦ w.re ^ 2 := rfl
      rw [hfun] at h; rw [h]
      have hΔ1 : Δ Complex.re z = 0 := by
        rw [TauCeti.laplacian_eq_traceL]
        have hf : fderiv ℝ Complex.re = fun _ ↦ Complex.reCLM :=
          funext fun w ↦ Complex.reCLM.hasFDerivAt.fderiv
        simp [hf]
      have hg1 : ∇ Complex.re z = 1 := by
        refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
        have heq : InnerProductSpace.toDual ℝ ℂ (1 : ℂ) = Complex.reCLM := by
          ext v; simp [toDual_apply_apply, Complex.inner, Complex.reCLM_apply]
        rw [heq]; exact Complex.reCLM.hasFDerivAt (x := z)
      have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
        ext x; simp [pow_one]
      have hd2 : deriv (deriv fun x : ℝ ↦ x ^ 2) z.re = 2 := by
        rw [hd1]; simp
      rw [hΔ1, hg1, hd2]; norm_num
    have hΔim : Δ (fun w : ℂ ↦ (4 : ℝ) * w.im ^ 2) z = 8 := by
      have hsq : ContDiffAt ℝ 2 (fun x : ℝ ↦ (4 : ℝ) * x ^ 2) z.im :=
        (contDiff_const.mul (contDiff_id.pow 2) :
          ContDiff ℝ 2 (fun x : ℝ ↦ (4 : ℝ) * x ^ 2)).contDiffAt
      have h := hsq.laplacian_comp (Complex.imCLM.contDiff.contDiffAt (x := z))
      have hfun : (fun x : ℝ ↦ (4 : ℝ) * x ^ 2) ∘ Complex.im = fun w : ℂ ↦ (4 : ℝ) * w.im ^ 2 :=
        rfl
      rw [hfun] at h; rw [h]
      have hΔ1 : Δ Complex.im z = 0 := by
        rw [TauCeti.laplacian_eq_traceL]
        have hf : fderiv ℝ Complex.im = fun _ ↦ Complex.imCLM :=
          funext fun w ↦ Complex.imCLM.hasFDerivAt.fderiv
        simp [hf]
      have hg1 : ∇ Complex.im z = I := by
        refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
        have heq : InnerProductSpace.toDual ℝ ℂ I = Complex.imCLM := by
          ext v; simp [toDual_apply_apply, Complex.inner, Complex.imCLM_apply]
        rw [heq]; exact Complex.imCLM.hasFDerivAt (x := z)
      have hd1 : deriv (fun x : ℝ ↦ (4 : ℝ) * x ^ 2) = fun x : ℝ ↦ 8 * x := by
        ext x
        simp only [deriv_const_mul_field', deriv_pow_field, Nat.cast_ofNat]
        ring
      have hd2 : deriv (deriv fun x : ℝ ↦ (4 : ℝ) * x ^ 2) z.im = 8 := by
        rw [hd1]; simp
      rw [hΔ1, hg1, hd2]; norm_num
    rw [hΔ_eq, hΔre, hΔim]; norm_num
  refine isPlurisubharmonicOn_glue_of_normalDeriv_le isOpen_univ hΩ₁ hf_cont.continuousOn ?_ ?_ ?_
  · refine (isPlurisubharmonicOn_coe_const 0 (Set.univ ∩ Ω₁)).congr fun z hz ↦ ?_
    have hlt : ρ z < 0 := hz.2
    exact congrArg ((↑) : ℝ → EReal) (max_eq_left hlt.le).symm
  · refine (hρ_psh.mono (subset_univ _)).congr fun z hz ↦ ?_
    have hge : 0 ≤ ρ z := not_lt.1 fun hlt ↦ hz.2 (subset_closure hlt)
    exact congrArg ((↑) : ℝ → EReal) (max_eq_right hge).symm
  · intro ξ hξ
    have hρ_zero : ∀ η ∈ frontier Ω₁, ρ η = 0 := fun η hη ↦ by
      have hle : ρ η ≤ 0 := by
        by_contra! hgt
        have hopen : IsOpen {w : ℂ | 0 < ρ w} := isOpen_lt continuous_const hρ_c2.continuous
        have hnhds : ∀ᶠ w in 𝓝 η, w ∉ Ω₁ :=
          Filter.mem_of_superset (hopen.mem_nhds hgt) fun w hw hlt ↦
            hw.not_gt (show ρ w < 0 from hlt)
        exact (mem_closure_iff_frequently.1 hη.1) hnhds
      have hge : 0 ≤ ρ η := not_lt.1 fun hlt ↦ hη.2 (by rwa [hΩ₁.interior_eq])
      exact le_antisymm hle hge
    have hgrad_ne : ∀ η ∈ frontier Ω₁, ∇ ρ η ≠ 0 := fun η hη h0 ↦ by
      have h0' := hgrad_eq η
      rw [h0] at h0'
      have hre0 : η.re = 0 := by
        have := congrArg Complex.re h0'; simp at this; linarith
      have him0 : η.im = 0 := by
        have := congrArg Complex.im h0'; simp at this; linarith
      have hρ0 := hρ_zero η hη
      dsimp only [ρ] at hρ0; rw [hre0, him0] at hρ0; norm_num at hρ0
    refine ⟨Set.univ, isOpen_univ, mem_univ ξ, ρ, hρ_c2.contDiffOn, fun _ _ ↦ Iff.rfl,
      hgrad_ne ξ hξ.2, fun η hη hgrad_η ↦ ?_⟩
    let n : ℂ := ‖∇ ρ η‖⁻¹ • ∇ ρ η
    let γ : ℝ → ℂ := fun t ↦ η + (t : ℂ) * n
    have hγ0 : γ 0 = η := by simp [γ]
    have hγ_deriv : HasDerivAt γ n 0 := by
      simpa only [γ, zero_add, Complex.ofReal_zero, zero_mul, id_eq, Complex.ofReal_one,
        one_mul] using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const n).const_add η
    have hρ_η : ρ η = 0 := hρ_zero η hη.2
    have hρ_d : HasDerivAt (fun t : ℝ ↦ ρ (γ t)) ‖∇ ρ η‖ 0 := by
      have hfd : HasFDerivAt ρ (InnerProductSpace.toDual ℝ ℂ (∇ ρ η)) (γ 0) :=
        hγ0.symm ▸ (hρ_c2.differentiable (by norm_num) η).hasGradientAt.hasFDerivAt
      have hcomp := hfd.comp_hasDerivAt 0 hγ_deriv
      have hinner : InnerProductSpace.toDual ℝ ℂ (∇ ρ η) n = ‖∇ ρ η‖ := by
        simp only [toDual_apply_apply, n, inner_smul_right, real_inner_self_eq_norm_sq]
        rw [sq, ← mul_assoc, inv_mul_cancel₀ (norm_pos_iff.2 hgrad_η).ne', one_mul]
      rw [← hinner]; exact hcomp
    have hρ_pos_d : 0 < ‖∇ ρ η‖ := norm_pos_iff.2 hgrad_η
    have hf0 : f (γ 0) = 0 := by change max 0 (ρ (γ 0)) = 0; rw [hγ0, hρ_η, max_self]
    refine ⟨0, ‖∇ ρ η‖, hρ_pos_d.le, ?_, ?_⟩
    · have hρ_neg_Iio : ∀ᶠ t in 𝓝[<] (0 : ℝ), ρ (γ t) < 0 := by
        have hslope := (hasDerivAt_iff_tendsto_slope.1 hρ_d).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ mem_compl_singleton_iff.2 (mem_Iio.1 ht).ne)
        have hlt_sl := hslope.eventually (lt_mem_nhds hρ_pos_d)
        filter_upwards [hlt_sl, self_mem_nhdsWithin] with t ht_sl ht_lt
        rw [slope_def_field, sub_zero, hγ0, hρ_η, sub_zero,
          lt_div_iff_of_neg (mem_Iio.1 ht_lt), zero_mul] at ht_sl
        exact ht_sl
      have hev : (fun t : ℝ ↦ f (γ t)) =ᶠ[𝓝[Iic 0] (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
        refine eventually_nhdsWithin_iff.2 ((eventually_nhdsWithin_iff.1 hρ_neg_Iio).mono
          fun t ht hle ↦ ?_)
        rcases eq_or_lt_of_le (mem_Iic.1 hle) with rfl | hlt
        · exact hf0
        · exact max_eq_left (ht (mem_Iio.2 hlt)).le
      exact (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr_of_eventuallyEq hev hf0
    · have hρ_pos_Ioi : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ρ (γ t) := by
        have hslope := (hasDerivAt_iff_tendsto_slope.1 hρ_d).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ mem_compl_singleton_iff.2 (mem_Ioi.1 ht).ne')
        have hlt_sl := hslope.eventually (lt_mem_nhds hρ_pos_d)
        filter_upwards [hlt_sl, self_mem_nhdsWithin] with t ht_sl ht_gt
        rw [slope_def_field, sub_zero, hγ0, hρ_η, sub_zero,
          lt_div_iff₀ (mem_Ioi.1 ht_gt), zero_mul] at ht_sl
        exact ht_sl
      have hf0' : f (γ 0) = ρ (γ 0) := by rw [hf0, hγ0, hρ_η]
      have hev : (fun t : ℝ ↦ f (γ t)) =ᶠ[𝓝[Ici 0] (0 : ℝ)] fun t ↦ ρ (γ t) := by
        refine eventually_nhdsWithin_iff.2 ((eventually_nhdsWithin_iff.1 hρ_pos_Ioi).mono
          fun t ht hge ↦ ?_)
        rcases eq_or_lt_of_le (mem_Ici.1 hge) with rfl | hgt
        · exact hf0'
        · exact max_eq_right (ht (mem_Ioi.2 hgt)).le
      exact hρ_d.hasDerivWithinAt.congr_of_eventuallyEq hev hf0'

end Gluing

end Complex
