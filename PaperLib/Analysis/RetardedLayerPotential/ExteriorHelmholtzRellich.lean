module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Rellich's Lemma for Exterior Helmholtz Solutions in `ℝ³`

Spherical-harmonic mode ODE reduction, radial ODE decay uniqueness, and Rellich's exterior
uniqueness theorem for classical `C²` solutions of the homogeneous Helmholtz equation
`Δ w + k² w = 0` on `{x : EuclideanSpace ℝ (Fin 3) | R₀ < ‖x‖}` satisfying the `L²`-sphere
decay condition `r² ∫_{S²} ‖w(r θ)‖² dσ(θ) → 0` as `r → ∞`, under standard Lean axioms.

## Main declarations

* `RetardedLayerPotential.sphericalHarmonicMode_ode`: projecting a real `C²` exterior Helmholtz
  solution `Δ u + k² u = 0` on `{x | R₀ < ‖x‖}` against any degree-`n` harmonic polynomial
  `p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ n` yields a `C²` radial mode function
  `a : ℝ → ℝ` on `(R₀, ∞)` solving `a'' + (2 / r) a' + (k² - n (n + 1) / r²) a = 0`.
* `RetardedLayerPotential.eq_zero_of_radial_spherical_ode_decay`: if `a ∈ C²((R₀, ∞))` solves
  `a'' + (2 / r) a' + (k² - N / r²) a = 0` with `k ≠ 0`, `N ≥ 0`, `R₀ ≥ 0`, and `r a(r) → 0` as
  `r → ∞`, then `a(r) = 0` for all `r > R₀`.
* `RetardedLayerPotential.eq_zero_of_ball_compl_helmholtz_of_tendsto_sphere_l2`: Rellich's
  theorem on `{x : EuclideanSpace ℝ (Fin 3) | R₀ < ‖x‖}`: every `C²` complex solution of
  `Δ w + k² w = 0` with `k ≠ 0` and `r² ∫_{S²} ‖w(r θ)‖² dσ(θ) → 0` vanishes identically on
  `{x | R₀ < ‖x‖}`.
-/

public section

noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Distributions RealInnerProductSpace

namespace RetardedLayerPotential

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma contDiff_eval_euclidean (p : MvPolynomial (Fin 3) ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun x : E3 ↦ MvPolynomial.eval x p) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap p).contDiff

private lemma fderiv_eval_apply_self_of_isHomogeneous {n : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p.IsHomogeneous n) (x : E3) :
    fderiv ℝ (fun y : E3 ↦ MvPolynomial.eval (fun i ↦ y i) p) x x =
      (n : ℝ) * MvPolynomial.eval (fun i ↦ x i) p := by
  let H : E3 → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) p
  have hH_cd : ContDiff ℝ 1 H := contDiff_eval_euclidean p
  have h1 : HasDerivAt (fun t : ℝ ↦ H (t • x)) (fderiv ℝ H ((1 : ℝ) • x) x) 1 := by
    have hdx : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    exact ((hH_cd.differentiable one_ne_zero ((1 : ℝ) • x)).hasFDerivAt).comp_hasDerivAt 1 hdx
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ n * H x) ((n : ℝ) * H x) 1 := by
    simpa using ((hasDerivAt_pow n (1 : ℝ)).mul_const (H x))
  have heq : (fun t : ℝ ↦ H (t • x)) = fun t : ℝ ↦ t ^ n * H x := by
    ext t
    have hsm := hp.eval_smul t (fun i ↦ x i)
    simpa [H, Pi.smul_def, smul_eq_mul] using hsm
  rw [heq] at h1
  simpa [H] using (h1.unique h2)

private lemma laplacian_radial_mul_harmonic {n : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ n)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) {x : E3} (hx : x ≠ 0) :
    Δ (fun y : E3 ↦ η ‖y‖ * MvPolynomial.eval (fun i ↦ y i) p) x =
      (deriv (deriv η) ‖x‖ + ((2 * (n : ℝ) + 2) / ‖x‖) * deriv η ‖x‖) *
        MvPolynomial.eval (fun i ↦ x i) p := by
  let H : E3 → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) p
  have hp_hom : p.IsHomogeneous n := (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1
  have hp_lap : MvPolynomial.laplacian p = 0 := (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).2
  have hH_cd : ContDiff ℝ 2 H := contDiff_eval_euclidean p
  have hΔH : Δ H x = 0 := by
    have hlap := congrFun (MvPolynomial.laplacian_eval_euclidean p) x
    change Δ H x = MvPolynomial.eval x (MvPolynomial.laplacian p) at hlap
    rw [hlap, hp_lap, map_zero]
  have hη_cd : ContDiffAt ℝ 2 η ‖x‖ := hη.contDiffAt.of_le (by simp)
  have hrad_cd : ContDiffAt ℝ 2 (fun y : E3 ↦ η ‖y‖) x :=
    hη_cd.comp x (contDiffAt_norm ℝ hx)
  have hΔrad : Δ (fun y : E3 ↦ η ‖y‖) x =
      deriv (deriv η) ‖x‖ + (2 / ‖x‖) * deriv η ‖x‖ := by
    rw [hη_cd.laplacian_comp_norm hx, finrank_euclideanSpace_fin]
    ring
  have hgrad_rad : fderiv ℝ (fun y : E3 ↦ η ‖y‖) x =
      (deriv η ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x := by
    have h1 : HasDerivAt η (deriv η ‖x‖) ‖x‖ :=
      (hη_cd.differentiableAt (by norm_num)).hasDerivAt
    have h2 : HasFDerivAt (fun y : E3 ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x :=
      TauCeti.hasFDerivAt_norm_of_ne hx
    have h3 : HasFDerivAt (η ∘ norm) (deriv η ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
      h1.comp_hasFDerivAt x h2
    change fderiv ℝ (η ∘ norm) x = (deriv η ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x
    rw [h3.fderiv, smul_smul]
  have hinner : ⟪∇ (fun y : E3 ↦ η ‖y‖) x, ∇ H x⟫_ℝ =
      deriv η ‖x‖ * ‖x‖⁻¹ * ((n : ℝ) * H x) := by
    rw [inner_gradient_left, hgrad_rad]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [real_inner_comm, inner_gradient_left, fderiv_eval_apply_self_of_isHomogeneous hp_hom x]
  rw [hrad_cd.laplacian_fun_mul hH_cd.contDiffAt, hΔH, hΔrad, hinner]
  have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hx_norm]
  ring

private lemma contDiffOn_spherical_mode {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {u : E3 → ℝ} (hu_diff : ContDiffOn ℝ 2 u {x | R₀ < ‖x‖})
    (p : MvPolynomial (Fin 3) ℝ) :
    ContDiffOn ℝ 2
      (fun r : ℝ ↦ ∫ θ : sphere (0 : E3) 1,
        u (r • (θ : E3)) * MvPolynomial.sphereEval p θ ∂(volume : Measure E3).toSphere)
      (Ioi R₀) := by
  let S := sphere (0 : E3) 1
  let μ : Measure S := (volume : Measure E3).toSphere
  let g : S → ℝ := fun θ ↦ MvPolynomial.sphereEval p θ
  have hg : Integrable g μ :=
    (MvPolynomial.sphereEval p).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let W : Set (ℝ × E3) := {q | R₀ < ‖q.1 • q.2‖}
  have hW : IsOpen W :=
    isOpen_lt continuous_const (continuous_fst.smul continuous_snd).norm
  let F : ℝ × E3 → ℝ := fun q ↦ u (q.1 • q.2)
  have hF : ContDiffOn ℝ (2 : ℕ∞) F W := by
    have hsmul : ContDiff ℝ (2 : ℕ∞) (fun q : ℝ × E3 ↦ q.1 • q.2) :=
      contDiff_fst.smul contDiff_snd
    exact hu_diff.comp hsmul.contDiffOn fun _ hq ↦ hq
  have hUW : ∀ r ∈ Ioi R₀, ∀ θ : S, (r, (θ : E3)) ∈ W := by
    intro r hr θ
    have hr_pos : 0 < r := hR₀.trans_lt hr
    have hθ : ‖(θ : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    change R₀ < ‖r • (θ : E3)‖
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hθ, mul_one]
    exact hr
  have hcd := TauCeti.contDiffOn_integral_smul_of_contDiffOn hg continuous_subtypeVal hW hF hUW
  refine hcd.congr fun r _ ↦ ?_
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only [g, F]
  rw [smul_eq_mul, mul_comm]

private lemma sphericalHarmonicMode_ode_pointwise
    {R₀ k : ℝ} (hR₀ : 0 ≤ R₀)
    {u : E3 → ℝ} (hu_diff : ContDiffOn ℝ 2 u {x | R₀ < ‖x‖})
    (hu_pde : ∀ x : E3, R₀ < ‖x‖ → Δ u x + k ^ 2 * u x = 0)
    {n : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ n)
    (a : ℝ → ℝ)
    (ha_eq : a = fun r ↦ ∫ θ : sphere (0 : E3) 1,
      u (r • (θ : E3)) * MvPolynomial.sphereEval p θ ∂(volume : Measure E3).toSphere)
    (ha_diff : ContDiffOn ℝ 2 a (Ioi R₀))
    {r₁ : ℝ} (hr₁ : R₀ < r₁) :
    deriv (deriv a) r₁ + (2 / r₁) * deriv a r₁ +
      (k ^ 2 - (n * (n + 1) : ℝ) / r₁ ^ 2) * a r₁ = 0 := by
  let L : ℝ → ℝ := fun r ↦
    deriv (deriv a) r + (2 / r) * deriv a r + (k ^ 2 - (n * (n + 1) : ℝ) / r ^ 2) * a r
  change L r₁ = 0
  have ha_cont : ContinuousOn a (Ioi R₀) := ha_diff.continuousOn
  have ha'_diff : ContDiffOn ℝ 1 (deriv a) (Ioi R₀) :=
    ha_diff.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have ha''_cont : ContinuousOn (deriv (deriv a)) (Ioi R₀) :=
    (ha'_diff.deriv_of_isOpen isOpen_Ioi (by norm_num) :
      ContDiffOn ℝ 0 (deriv (deriv a)) (Ioi R₀)).continuousOn
  have hL_cont : ContinuousOn L (Ioi R₀) := by
    have hne : ∀ r ∈ Ioi R₀, r ≠ 0 := fun r hr ↦ (hR₀.trans_lt hr).ne'
    have hne2 : ∀ r ∈ Ioi R₀, r ^ 2 ≠ 0 := fun r hr ↦ pow_ne_zero 2 (hne r hr)
    exact (ha''_cont.add
      ((continuousOn_const.div continuousOn_id hne).mul ha'_diff.continuousOn)).add
      ((continuousOn_const.sub (continuousOn_const.div (continuousOn_pow 2) hne2)).mul ha_cont)
  have hr₁_pos : 0 < r₁ := hR₀.trans_lt hr₁
  let A : ℝ := (R₀ + r₁) / 2
  let B : ℝ := r₁ + 1
  have hR₀A : R₀ < A := by dsimp [A]; linarith
  have hAr₁ : A < r₁ := by dsimp [A]; linarith
  have hr₁B : r₁ < B := by dsimp [B]; linarith
  have hAB : A < B := hAr₁.trans hr₁B
  have hIcc_sub : Icc A B ⊆ Ioi R₀ := fun r hr ↦ hR₀A.trans_le hr.1
  let H : E3 → ℝ := fun x ↦ MvPolynomial.eval (fun i ↦ x i) p
  have hp_hom : p.IsHomogeneous n := (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1
  have hH_cd : ContDiff ℝ ∞ H := contDiff_eval_euclidean p
  have hint_zero : ∀ {δ : ℝ} (hδ : 0 < δ), A < r₁ - δ → r₁ + δ < B →
      ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → (∀ r ∉ Ioo (r₁ - δ) (r₁ + δ), η r = 0) →
        ∫ r in A..B, r ^ (n + 2) * L r * η r = 0 := by
    intro δ hδ hAδ hδB η hη hη_supp
    let ψ : E3 → ℝ := fun x ↦ η ‖x‖ * H x
    have hη_zero_ball : ∀ x ∈ ball (0 : E3) (r₁ - δ), ψ x = 0 := by
      intro x hx
      have hnot : ‖x‖ ∉ Ioo (r₁ - δ) (r₁ + δ) :=
        fun hmem ↦ (mem_ball_zero_iff.mp hx).not_ge hmem.1.le
      simp [ψ, hη_supp ‖x‖ hnot]
    have hψ_cd : ContDiff ℝ ∞ ψ := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x = 0
      · subst hx
        have hev : ψ =ᶠ[𝓝 (0 : E3)] 0 := by
          have hr_pos : 0 < r₁ - δ := hR₀.trans_lt (hR₀A.trans hAδ)
          filter_upwards [ball_mem_nhds (0 : E3) hr_pos] with y hy
          exact hη_zero_ball y hy
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
      · exact ((hη.contDiffAt).comp x (contDiffAt_norm ℝ hx)).mul (hH_cd.contDiffAt)
    let K : Set E3 := {x : E3 | r₁ - δ ≤ ‖x‖ ∧ ‖x‖ ≤ r₁ + δ}
    have hK_closed : IsClosed K :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hK_cpt : IsCompact K :=
      (isCompact_closedBall (0 : E3) (r₁ + δ)).of_isClosed_subset hK_closed fun x hx ↦
        mem_closedBall_zero_iff.mpr hx.2
    have hψ_suppK : Function.support ψ ⊆ K := by
      intro x hx
      by_contra hxK
      have hnot : ‖x‖ ∉ Ioo (r₁ - δ) (r₁ + δ) := fun hmem ↦ hxK ⟨hmem.1.le, hmem.2.le⟩
      exact hx (by simp [ψ, hη_supp ‖x‖ hnot])
    have hψ_tsupp : tsupport ψ ⊆ K := closure_minimal hψ_suppK hK_closed
    have hψ_cpt : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact hK_cpt hψ_suppK
    let Ω : TopologicalSpace.Opens E3 :=
      ⟨{x : E3 | R₀ < ‖x‖}, isOpen_lt continuous_const continuous_norm⟩
    have hψ_Ω : tsupport ψ ⊆ (Ω : Set E3) := fun x hx ↦
      hR₀A.trans (hAδ.trans_le (hψ_tsupp hx).1)
    let φ : 𝓓(Ω, ℝ) := ⟨ψ, hψ_cd.of_le (by simp), hψ_cpt, hψ_Ω⟩
    have hgreen := hu_diff.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
    have hψ_sub_ball : tsupport ψ ⊆ ball (0 : E3) B := fun x hx ↦
      mem_ball_zero_iff.mpr ((hψ_tsupp hx).2.trans_lt hδB)
    have hΔψ_sub_ball : tsupport (Δ ψ) ⊆ ball (0 : E3) B :=
      (TauCeti.tsupport_laplacian_subset ψ).trans hψ_sub_ball
    have hrhs : ∫ x : E3, ψ x * Δ u x = -∫ x : E3, k ^ 2 * ψ x * u x := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hxΩ : x ∈ (Ω : Set E3)
      · have hpde : Δ u x = -(k ^ 2 * u x) := eq_neg_of_add_eq_zero_left (hu_pde x hxΩ)
        dsimp only
        rw [hpde]
        ring
      · have hx0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (hψ_Ω hm)
        simp [hx0]
    have hint1 : Integrable (fun x : E3 ↦ Δ ψ x * u x) := by
      have hc : Continuous (fun x : E3 ↦ Δ ψ x * u x) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : x ∈ (Ω : Set E3)
        · exact ((hψ_cd.of_le (by simp)).continuous_laplacian.continuousAt).mul
            (hu_diff.continuousOn.continuousAt (Ω.isOpen.mem_nhds hx))
        · have hev : (fun y : E3 ↦ Δ ψ y * u y) =ᶠ[𝓝 x] 0 := by
            have hnot : x ∉ tsupport (Δ ψ) :=
              fun hm ↦ hx (hψ_Ω (TauCeti.tsupport_laplacian_subset ψ hm))
            filter_upwards [(isClosed_tsupport (Δ ψ)).isOpen_compl.mem_nhds hnot] with y hy
            simp [image_eq_zero_of_notMem_tsupport hy]
          exact continuousAt_const.congr hev.symm
      exact hc.integrable_of_hasCompactSupport (hψ_cpt.laplacian.mul_right)
    have hint2 : Integrable (fun x : E3 ↦ k ^ 2 * ψ x * u x) := by
      have hc : Continuous (fun x : E3 ↦ k ^ 2 * ψ x * u x) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : x ∈ (Ω : Set E3)
        · exact (continuousAt_const.mul hψ_cd.continuous.continuousAt).mul
            (hu_diff.continuousOn.continuousAt (Ω.isOpen.mem_nhds hx))
        · have hev : (fun y : E3 ↦ k ^ 2 * ψ y * u y) =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds
              fun hm ↦ hx (hψ_Ω hm)] with y hy
            simp [image_eq_zero_of_notMem_tsupport hy]
          exact continuousAt_const.congr hev.symm
      exact hc.integrable_of_hasCompactSupport ((hψ_cpt.mul_left).mul_right)
    have hint_prod : Integrable (fun x : E3 ↦ (Δ ψ x + k ^ 2 * ψ x) * u x) :=
      (hint1.add hint2).congr (ae_of_all _ fun x ↦ by simp only [Pi.add_apply]; ring)
    have hcomb : ∫ x : E3, (Δ ψ x + k ^ 2 * ψ x) * u x = 0 := by
      have h12 : ∫ x : E3, Δ ψ x * u x = -∫ x : E3, k ^ 2 * ψ x * u x := by
        simpa [φ, TestFunction.coe_mk, smul_eq_mul] using hgreen.trans hrhs
      calc ∫ x : E3, (Δ ψ x + k ^ 2 * ψ x) * u x
          = ∫ x : E3, (Δ ψ x * u x + k ^ 2 * ψ x * u x) := by
              refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); ring
        _ = (∫ x : E3, Δ ψ x * u x) + ∫ x : E3, k ^ 2 * ψ x * u x := integral_add hint1 hint2
        _ = 0 := by linarith
    have hball_zero : ∫ x in ball (0 : E3) B, (Δ ψ x + k ^ 2 * ψ x) * u x = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
      · exact hcomb
      · have h1 : Δ ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hΔψ_sub_ball hm)
        have h2 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ_sub_ball hm)
        simp [h1, h2]
    let Rfun : ℝ → ℝ := fun r ↦
      deriv (deriv η) r + ((2 * (n : ℝ) + 2) / r) * deriv η r + k ^ 2 * η r
    have hpolar :
        ∫ s in Ioo 0 B, s ^ 2 * (Rfun s * s ^ n * a s) = 0 := by
      have hsp := TauCeti.setIntegral_ball_zero_eq_integral_Ioo (μ := volume)
        (R := B) hint_prod.integrableOn
      rw [hball_zero, finrank_euclideanSpace_fin] at hsp
      have hcongr : ∫ s in Ioo 0 B,
          s ^ (3 - 1) • ∫ θ : sphere (0 : E3) 1,
            (Δ ψ (s • (θ : E3)) + k ^ 2 * ψ (s • (θ : E3))) * u (s • (θ : E3))
            ∂(volume : Measure E3).toSphere =
          ∫ s in Ioo 0 B, s ^ 2 * (Rfun s * s ^ n * a s) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hs_pos : 0 < s := hs.1
        have hsm : (3 - 1 : ℕ) = 2 := rfl
        rw [hsm, smul_eq_mul]
        congr 1
        have hθ_int : ∫ θ : sphere (0 : E3) 1,
            (Δ ψ (s • (θ : E3)) + k ^ 2 * ψ (s • (θ : E3))) * u (s • (θ : E3))
            ∂(volume : Measure E3).toSphere =
            (Rfun s * s ^ n) * a s := by
          rw [ha_eq, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
          have hθ_norm : ‖(θ : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
          have hst_ne : s • (θ : E3) ≠ 0 := by
            rw [ne_eq, smul_eq_zero]
            exact not_or.mpr ⟨hs_pos.ne', by
              intro h0
              have : (1 : ℝ) = 0 := by simpa [h0] using hθ_norm.symm
              linarith⟩
          have hnorm_st : ‖s • (θ : E3)‖ = s := by
            rw [norm_smul, Real.norm_of_nonneg hs_pos.le, hθ_norm, mul_one]
          have hlap := laplacian_radial_mul_harmonic hp hη hst_ne
          dsimp only [ψ] at hlap ⊢
          rw [hlap, hnorm_st]
          have heval : H (s • (θ : E3)) = s ^ n * MvPolynomial.sphereEval p θ := by
            have hsmul := hp_hom.eval_smul s (fun i ↦ (θ : E3) i)
            simpa [H, MvPolynomial.sphereEval_apply, Pi.smul_def, smul_eq_mul] using hsmul
          change (_ * H (s • (θ : E3)) + k ^ 2 * (η s * H (s • (θ : E3)))) * u (s • (θ : E3)) =
            Rfun s * s ^ n * (u (s • (θ : E3)) * MvPolynomial.sphereEval p θ)
          rw [heval]
          dsimp only [Rfun]
          ring
        exact hθ_int
      exact hcongr.symm.trans hsp.symm
    have hRfun_zero : ∀ s ∉ Ioo A B, Rfun s = 0 := by
      intro s hs
      have hnot : s ∉ Icc (r₁ - δ) (r₁ + δ) := fun hmem ↦
        hs ⟨hAδ.trans_le hmem.1, hmem.2.trans_lt hδB⟩
      have hev : η =ᶠ[𝓝 s] fun _ ↦ 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with t ht
        exact hη_supp t fun hm ↦ ht ⟨hm.1.le, hm.2.le⟩
      have h1 : deriv η s = 0 := by rw [hev.deriv_eq, deriv_const]
      have h2 : deriv (deriv η) s = 0 := by
        have hev' : deriv η =ᶠ[𝓝 s] fun _ ↦ 0 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with t ht
          have hevt : η =ᶠ[𝓝 t] fun _ ↦ 0 := by
            filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with u hu
            exact hη_supp u fun hm ↦ hu ⟨hm.1.le, hm.2.le⟩
          rw [hevt.deriv_eq, deriv_const]
        rw [hev'.deriv_eq, deriv_const]
      simp [Rfun, h1, h2, hη_supp s fun hm ↦ hnot ⟨hm.1.le, hm.2.le⟩]
    have hAB_int : ∫ s in A..B, a s * s ^ (n + 2) * Rfun s = 0 := by
      rw [intervalIntegral.integral_of_le hAB.le, integral_Ioc_eq_integral_Ioo]
      have hsub : Ioo A B ⊆ Ioo 0 B := fun s hs ↦ ⟨(hR₀.trans_lt hR₀A).trans hs.1, hs.2⟩
      rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub]
      · refine (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_).trans hpolar
        ring
      · intro s hs
        rw [hRfun_zero s hs.2, mul_zero]
    have hηA : η A = 0 := hη_supp A fun hm ↦ by linarith [hm.1]
    have hηB : η B = 0 := hη_supp B fun hm ↦ by linarith [hm.2]
    have hη'A : deriv η A = 0 := by
      have hev : η =ᶠ[𝓝 A] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds hAδ] with t ht
        exact hη_supp t fun hm ↦ by linarith [mem_Iio.mp ht, hm.1]
      rw [hev.deriv_eq, deriv_const]
    have hη'B : deriv η B = 0 := by
      have hev : η =ᶠ[𝓝 B] fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds hδB] with t ht
        exact hη_supp t fun hm ↦ by linarith [mem_Ioi.mp ht, hm.2]
      rw [hev.deriv_eq, deriv_const]
    have ha_hd : ∀ r ∈ uIcc A B, HasDerivAt a (deriv a r) r := fun r hr ↦ by
      rw [uIcc_of_le hAB.le] at hr
      exact ((ha_diff.contDiffAt (isOpen_Ioi.mem_nhds (hIcc_sub hr))).differentiableAt
        (by norm_num)).hasDerivAt
    have ha'_hd : ∀ r ∈ uIcc A B, HasDerivAt (deriv a) (deriv (deriv a) r) r := fun r hr ↦ by
      rw [uIcc_of_le hAB.le] at hr
      exact ((ha'_diff.contDiffAt (isOpen_Ioi.mem_nhds (hIcc_sub hr))).differentiableAt
        one_ne_zero).hasDerivAt
    have hη_hd : ∀ r ∈ uIcc A B, HasDerivAt η (deriv η r) r := fun r _ ↦
      (hη.differentiable (by norm_num) r).hasDerivAt
    have hη'_cd : ContDiff ℝ 1 (deriv η) := by
      rw [← contDiffOn_univ]
      exact (hη.of_le (by simp) : ContDiff ℝ 2 η).contDiffOn.deriv_of_isOpen isOpen_univ
        (by norm_num)
    have hη'_cont : Continuous (deriv η) := hη'_cd.continuous
    have hη''_cont : Continuous (deriv (deriv η)) := hη'_cd.continuous_deriv le_rfl
    have hη'_hd : ∀ r ∈ uIcc A B, HasDerivAt (deriv η) (deriv (deriv η) r) r := fun r _ ↦
      (hη'_cd.differentiable one_ne_zero r).hasDerivAt
    let F₁ : ℝ → ℝ := fun r ↦ a r / r ^ n
    let F₁' : ℝ → ℝ := fun r ↦
      (deriv a r * r ^ n - a r * ((n : ℝ) * r ^ (n - 1))) / (r ^ n) ^ 2
    let G₁ : ℝ → ℝ := fun r ↦ r ^ (2 * n + 2) * deriv η r
    let G₁' : ℝ → ℝ := fun r ↦
      ((2 * n + 2 : ℕ) : ℝ) * r ^ (2 * n + 1) * deriv η r +
        r ^ (2 * n + 2) * deriv (deriv η) r
    have hF₁_hd : ∀ r ∈ uIcc A B, HasDerivAt F₁ (F₁' r) r := fun r hr ↦ by
      rw [uIcc_of_le hAB.le] at hr
      have hr_pos : 0 < r := hR₀.trans_lt (hIcc_sub hr)
      exact (ha_hd r (by rwa [uIcc_of_le hAB.le])).div (hasDerivAt_pow n r)
        (pow_ne_zero n hr_pos.ne')
    have hG₁_hd : ∀ r ∈ uIcc A B, HasDerivAt G₁ (G₁' r) r := fun r hr ↦ by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * n + 2))
          (((2 * n + 2 : ℕ) : ℝ) * r ^ (2 * n + 2 - 1)) r := hasDerivAt_pow (2 * n + 2) r
      have hpow' : HasDerivAt (fun t : ℝ ↦ t ^ (2 * n + 2))
          (((2 * n + 2 : ℕ) : ℝ) * r ^ (2 * n + 1)) r := hpow
      exact hpow'.mul (hη'_hd r hr)
    have hF₁'_int : IntervalIntegrable F₁' volume A B := by
      have hcont : ContinuousOn F₁' (Icc A B) := by
        have hne : ∀ r ∈ Icc A B, (r ^ n) ^ 2 ≠ 0 :=
          fun r hr ↦ pow_ne_zero 2 (pow_ne_zero n (hR₀.trans_lt (hIcc_sub hr)).ne')
        exact (((ha'_diff.continuousOn.mono hIcc_sub).mul (continuousOn_pow n)).sub
          ((ha_cont.mono hIcc_sub).mul (continuousOn_const.mul (continuousOn_pow (n - 1))))).div
          ((continuousOn_pow n).pow 2) hne
      exact hcont.intervalIntegrable_of_Icc hAB.le
    have hG₁'_int : IntervalIntegrable G₁' volume A B :=
      (((continuous_const.mul (continuous_pow _)).mul hη'_cont).add
        ((continuous_pow _).mul hη''_cont)).intervalIntegrable A B
    have hibp₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF₁_hd hG₁_hd hF₁'_int hG₁'_int
    simp only [G₁, hη'A, hη'B, mul_zero, sub_self, zero_sub] at hibp₁
    let F₂ : ℝ → ℝ := fun r ↦ r ^ (n + 2) * deriv a r - (n : ℝ) * r ^ (n + 1) * a r
    let F₂' : ℝ → ℝ := fun r ↦
      r ^ (n + 2) * deriv (deriv a) r + 2 * r ^ (n + 1) * deriv a r -
        (n * (n + 1) : ℝ) * r ^ n * a r
    have hF₂_hd : ∀ r ∈ uIcc A B, HasDerivAt F₂ (F₂' r) r := fun r hr ↦ by
      have hsub1 : n + 2 - 1 = n + 1 := rfl
      have hsub2 : n + 1 - 1 = n := rfl
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (n + 2) * deriv a t)
          (((n + 2 : ℕ) : ℝ) * r ^ (n + 1) * deriv a r + r ^ (n + 2) * deriv (deriv a) r) r := by
        have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (n + 2))
            (((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) r := by
          have hp0 := hasDerivAt_pow (n + 2) r
          rwa [hsub1] at hp0
        exact hpow.mul (ha'_hd r hr)
      have h2 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t ^ (n + 1) * a t)
          ((n : ℝ) * (((n + 1 : ℕ) : ℝ) * r ^ n) * a r +
            (n : ℝ) * r ^ (n + 1) * deriv a r) r := by
        have hpow : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t ^ (n + 1))
            ((n : ℝ) * (((n + 1 : ℕ) : ℝ) * r ^ n)) r := by
          have hp0 := (hasDerivAt_pow (n + 1) r).const_mul (n : ℝ)
          rwa [hsub2] at hp0
        exact hpow.mul (ha_hd r hr)
      refine (h1.sub h2).congr_deriv ?_
      push_cast
      ring
    have hF₂'_int : IntervalIntegrable F₂' volume A B := by
      have hcont : ContinuousOn F₂' (Icc A B) :=
        (((continuousOn_pow (n + 2)).mul (ha''_cont.mono hIcc_sub)).add
          ((continuousOn_const.mul (continuousOn_pow (n + 1))).mul
            (ha'_diff.continuousOn.mono hIcc_sub))).sub
          ((continuousOn_const.mul (continuousOn_pow n)).mul (ha_cont.mono hIcc_sub))
      exact hcont.intervalIntegrable_of_Icc hAB.le
    have hη'_int : IntervalIntegrable (deriv η) volume A B := hη'_cont.intervalIntegrable A B
    have hibp₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF₂_hd hη_hd hF₂'_int hη'_int
    simp only [hηA, hηB, mul_zero, sub_self, zero_sub] at hibp₂
    have hstep1 : ∫ r in A..B, F₁ r * G₁' r = ∫ r in A..B, F₂' r * η r := by
      rw [hibp₁]
      have hcongr : ∫ r in A..B, F₁' r * G₁ r = ∫ r in A..B, F₂ r * deriv η r := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hAB.le] at hr
        have hr_ne : r ≠ 0 := (hR₀.trans_lt (hIcc_sub hr)).ne'
        dsimp only [F₁', G₁, F₂]
        rcases n with _ | m
        · simp
          ring
        · have hsub : (m + 1) - 1 = m := rfl
          rw [hsub]
          have hm1 : r ^ (m + 1) = r ^ m * r := by rw [pow_succ]
          have hm2 : r ^ (m + 2) = r ^ m * r ^ 2 := by rw [pow_add]
          have hexp : 2 * (m + 1) + 2 = (m + m) + 4 := by omega
          have h2m4 : r ^ (2 * (m + 1) + 2) = (r ^ m) ^ 2 * r ^ 4 := by
            rw [hexp, pow_add, pow_add]
            ring
          have hrpow_ne : r ^ (m + 1) ≠ 0 := pow_ne_zero _ hr_ne
          field_simp [hrpow_ne]
          rw [h2m4, hm1, hm2]
          ring
      rw [hcongr, hibp₂, neg_neg]
    have hk_int : IntervalIntegrable (fun r ↦ k ^ 2 * r ^ (n + 2) * a r * η r) volume A B := by
      have hcont : ContinuousOn (fun r ↦ k ^ 2 * r ^ (n + 2) * a r * η r) (Icc A B) :=
        ((continuousOn_const.mul (continuousOn_pow (n + 2))).mul (ha_cont.mono hIcc_sub)).mul
          hη.continuous.continuousOn
      exact hcont.intervalIntegrable_of_Icc hAB.le
    have hFG_int : IntervalIntegrable (fun r ↦ F₁ r * G₁' r) volume A B := by
      have hcont : ContinuousOn (fun r ↦ F₁ r * G₁' r) (Icc A B) := by
        have hne : ∀ r ∈ Icc A B, r ^ n ≠ 0 :=
          fun r hr ↦ pow_ne_zero n (hR₀.trans_lt (hIcc_sub hr)).ne'
        exact ((ha_cont.mono hIcc_sub).div (continuousOn_pow n) hne).mul
          (((continuousOn_const.mul (continuousOn_pow (2 * n + 1))).mul hη'_cont.continuousOn).add
            ((continuousOn_pow (2 * n + 2)).mul hη''_cont.continuousOn))
      exact hcont.intervalIntegrable_of_Icc hAB.le
    have hF₂'_eta_int : IntervalIntegrable (fun r ↦ F₂' r * η r) volume A B := by
      have hcont : ContinuousOn (fun r ↦ F₂' r * η r) (Icc A B) :=
        (((continuousOn_pow (n + 2)).mul (ha''_cont.mono hIcc_sub)).add
          ((continuousOn_const.mul (continuousOn_pow (n + 1))).mul
            (ha'_diff.continuousOn.mono hIcc_sub))).sub
          ((continuousOn_const.mul (continuousOn_pow n)).mul (ha_cont.mono hIcc_sub))
          |>.mul hη.continuous.continuousOn
      exact hcont.intervalIntegrable_of_Icc hAB.le
    have hsplit1 : ∫ r in A..B, a r * r ^ (n + 2) * Rfun r =
        (∫ r in A..B, k ^ 2 * r ^ (n + 2) * a r * η r) + ∫ r in A..B, F₁ r * G₁' r := by
      rw [← intervalIntegral.integral_add hk_int hFG_int]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hAB.le] at hr
      have hr_ne : r ≠ 0 := (hR₀.trans_lt (hIcc_sub hr)).ne'
      have hrn_ne : r ^ n ≠ 0 := pow_ne_zero n hr_ne
      dsimp only [Rfun, F₁, G₁']
      have h2n2 : r ^ (2 * n + 2) = r ^ (n + 2) * r ^ n := by
        rw [← pow_add]; congr 1; omega
      have h2n1 : r ^ (2 * n + 1) = r ^ (n + 1) * r ^ n := by
        rw [← pow_add]; congr 1; omega
      have hn2 : r ^ (n + 2) = r * r ^ (n + 1) := by rw [pow_succ']
      field_simp [hr_ne, hrn_ne]
      push_cast
      rw [h2n2, h2n1, hn2]
      ring
    have hsplit2 : ∫ r in A..B, r ^ (n + 2) * L r * η r =
        (∫ r in A..B, k ^ 2 * r ^ (n + 2) * a r * η r) + ∫ r in A..B, F₂' r * η r := by
      rw [← intervalIntegral.integral_add hk_int hF₂'_eta_int]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hAB.le] at hr
      have hr_ne : r ≠ 0 := (hR₀.trans_lt (hIcc_sub hr)).ne'
      have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
      dsimp only [L, F₂']
      have hpow1 : r ^ (n + 2) = r ^ (n + 1) * r := by rw [pow_succ]
      have hpow2 : r ^ (n + 2) = r ^ n * r ^ 2 := by rw [pow_add]
      field_simp [hr_ne, hr2_ne]
      ring
    rw [hsplit2, ← hstep1, ← hsplit1, hAB_int]
  rcases lt_trichotomy (L r₁) 0 with hneg | hzero | hpos
  · have hpos' : 0 < -(r₁ ^ (n + 2) * L r₁) :=
      neg_pos.mpr (mul_neg_of_pos_of_neg (pow_pos hr₁_pos (n + 2)) hneg)
    have hcont_g : ContinuousAt (fun r : ℝ ↦ -(r ^ (n + 2) * L r)) r₁ :=
      ((continuous_pow (n + 2)).continuousOn.continuousAt (isOpen_Ioi.mem_nhds hr₁)).mul
        (hL_cont.continuousAt (isOpen_Ioi.mem_nhds hr₁)) |>.neg
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp hcont_g.tendsto
      (-(r₁ ^ (n + 2) * L r₁) / 2) (half_pos hpos')
    let δ₀ : ℝ := min δ (min (r₁ - A) (B - r₁) / 2)
    have hδ₀_pos : 0 < δ₀ := by
      have h1 : 0 < r₁ - A := sub_pos.mpr hAr₁
      have h2 : 0 < B - r₁ := sub_pos.mpr hr₁B
      exact lt_min hδ_pos (by positivity)
    have hAδ₀ : A < r₁ - δ₀ := by
      have h1 : δ₀ ≤ min (r₁ - A) (B - r₁) / 2 := min_le_right _ _
      have h2 : min (r₁ - A) (B - r₁) ≤ r₁ - A := min_le_left _ _
      linarith
    have hδ₀B : r₁ + δ₀ < B := by
      have h1 : δ₀ ≤ min (r₁ - A) (B - r₁) / 2 := min_le_right _ _
      have h2 : min (r₁ - A) (B - r₁) ≤ B - r₁ := min_le_right _ _
      linarith
    obtain ⟨η, hη, hη_nn, _, hη_supp, hη_one, _⟩ :=
      TauCeti.exists_contDiff_plateau (a := r₁ - δ₀) (b := r₁ + δ₀) (half_pos hδ₀_pos)
    have hint0 := hint_zero hδ₀_pos hAδ₀ hδ₀B η hη hη_supp
    have hint_pos : 0 < ∫ r in A..B, -(r ^ (n + 2) * L r * η r) := by
      refine intervalIntegral.integral_pos hAB ?_ ?_ ⟨r₁, ⟨hAr₁.le, hr₁B.le⟩, ?_⟩
      · exact (((continuousOn_pow (n + 2)).mul (hL_cont.mono hIcc_sub)).mul
          hη.continuous.continuousOn).neg
      · intro r _
        by_cases hr_mem : r ∈ Ioo (r₁ - δ₀) (r₁ + δ₀)
        · have hdist : dist r r₁ < δ := by
            rw [Real.dist_eq, abs_lt]
            have hle : δ₀ ≤ δ := min_le_left _ _
            constructor <;> linarith [hr_mem.1, hr_mem.2]
          have hval := hδ_lt hdist
          rw [Real.dist_eq, abs_lt] at hval
          have hr_neg : 0 ≤ -(r ^ (n + 2) * L r) := by linarith [hval.1]
          simpa [neg_mul] using mul_nonneg hr_neg (hη_nn r)
        · simp [hη_supp r hr_mem]
      · have hη_r₁ : η r₁ = 1 := hη_one r₁ ⟨by linarith, by linarith⟩
        simpa [hη_r₁] using hpos'
    rw [intervalIntegral.integral_neg, hint0, neg_zero] at hint_pos
    exact (lt_irrefl 0 hint_pos).elim
  · exact hzero
  · have hpos' : 0 < r₁ ^ (n + 2) * L r₁ := mul_pos (pow_pos hr₁_pos (n + 2)) hpos
    have hcont_g : ContinuousAt (fun r : ℝ ↦ r ^ (n + 2) * L r) r₁ :=
      ((continuous_pow (n + 2)).continuousOn.continuousAt (isOpen_Ioi.mem_nhds hr₁)).mul
        (hL_cont.continuousAt (isOpen_Ioi.mem_nhds hr₁))
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp hcont_g.tendsto
      ((r₁ ^ (n + 2) * L r₁) / 2) (half_pos hpos')
    let δ₀ : ℝ := min δ (min (r₁ - A) (B - r₁) / 2)
    have hδ₀_pos : 0 < δ₀ := by
      have h1 : 0 < r₁ - A := sub_pos.mpr hAr₁
      have h2 : 0 < B - r₁ := sub_pos.mpr hr₁B
      exact lt_min hδ_pos (by positivity)
    have hAδ₀ : A < r₁ - δ₀ := by
      have h1 : δ₀ ≤ min (r₁ - A) (B - r₁) / 2 := min_le_right _ _
      have h2 : min (r₁ - A) (B - r₁) ≤ r₁ - A := min_le_left _ _
      linarith
    have hδ₀B : r₁ + δ₀ < B := by
      have h1 : δ₀ ≤ min (r₁ - A) (B - r₁) / 2 := min_le_right _ _
      have h2 : min (r₁ - A) (B - r₁) ≤ B - r₁ := min_le_right _ _
      linarith
    obtain ⟨η, hη, hη_nn, _, hη_supp, hη_one, _⟩ :=
      TauCeti.exists_contDiff_plateau (a := r₁ - δ₀) (b := r₁ + δ₀) (half_pos hδ₀_pos)
    have hint0 := hint_zero hδ₀_pos hAδ₀ hδ₀B η hη hη_supp
    have hint_pos : 0 < ∫ r in A..B, r ^ (n + 2) * L r * η r := by
      refine intervalIntegral.integral_pos hAB ?_ ?_ ⟨r₁, ⟨hAr₁.le, hr₁B.le⟩, ?_⟩
      · exact ((continuousOn_pow (n + 2)).mul (hL_cont.mono hIcc_sub)).mul
          hη.continuous.continuousOn
      · intro r _
        by_cases hr_mem : r ∈ Ioo (r₁ - δ₀) (r₁ + δ₀)
        · have hdist : dist r r₁ < δ := by
            rw [Real.dist_eq, abs_lt]
            have hle : δ₀ ≤ δ := min_le_left _ _
            constructor <;> linarith [hr_mem.1, hr_mem.2]
          have hval := hδ_lt hdist
          rw [Real.dist_eq, abs_lt] at hval
          have hr_nonneg : 0 ≤ r ^ (n + 2) * L r := by linarith [hval.1]
          exact mul_nonneg hr_nonneg (hη_nn r)
        · simp [hη_supp r hr_mem]
      · have hη_r₁ : η r₁ = 1 := hη_one r₁ ⟨by linarith, by linarith⟩
        simpa [hη_r₁] using hpos'
    linarith

/-- Projecting a real `C²` exterior solution of `Δ u + k² u = 0` on `{x | R₀ < ‖x‖}` against
any degree-`n` harmonic polynomial `p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ n` gives a `C²`
radial mode function `a : ℝ → ℝ` on `(R₀, ∞)` solving the radial spherical Bessel ODE
`a''(r) + (2 / r) a'(r) + (k² - n (n + 1) / r²) a(r) = 0`. -/
theorem sphericalHarmonicMode_ode
    {R₀ k : ℝ} (hR₀ : 0 ≤ R₀)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu_diff : ContDiffOn ℝ 2 u {x | R₀ < ‖x‖})
    (hu_pde : ∀ x : EuclideanSpace ℝ (Fin 3), R₀ < ‖x‖ → Δ u x + k ^ 2 * u x = 0)
    {n : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ n) :
    let a : ℝ → ℝ := fun r ↦
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        u (r • (θ : EuclideanSpace ℝ (Fin 3))) * MvPolynomial.sphereEval p θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    ContDiffOn ℝ 2 a (Set.Ioi R₀) ∧
      ∀ r : ℝ, R₀ < r →
        deriv (deriv a) r + (2 / r) * deriv a r +
          (k ^ 2 - (n * (n + 1) : ℝ) / r ^ 2) * a r = 0 := by
  dsimp only
  have ha_diff := contDiffOn_spherical_mode hR₀ hu_diff p
  refine ⟨ha_diff, fun r hr ↦ sphericalHarmonicMode_ode_pointwise hR₀ hu_diff hu_pde hp
    _ rfl ha_diff hr⟩

/-- If `a ∈ C²((R₀, ∞))` solves `a''(r) + (2 / r) a'(r) + (k² - N / r²) a(r) = 0` for `r > R₀`
with `R₀ ≥ 0`, `k ≠ 0`, `N ≥ 0`, and `r a(r) → 0` as `r → ∞`, then `a(r) = 0` for all
`r > R₀`. -/
theorem eq_zero_of_radial_spherical_ode_decay
    {R₀ k : ℝ} (hR₀ : 0 ≤ R₀) (hk : k ≠ 0) (N : ℝ) (hN : 0 ≤ N)
    {a : ℝ → ℝ}
    (ha_diff : ContDiffOn ℝ 2 a (Set.Ioi R₀))
    (ha_ode : ∀ r : ℝ, R₀ < r →
      deriv (deriv a) r + (2 / r) * deriv a r + (k ^ 2 - N / r ^ 2) * a r = 0)
    (ha_decay : Filter.Tendsto (fun r : ℝ ↦ r * a r) Filter.atTop (𝓝 0)) :
    ∀ r : ℝ, R₀ < r → a r = 0 := by
  let b : ℝ → ℝ := fun r ↦ r * a r
  let E : ℝ → ℝ := fun r ↦ (deriv b r) ^ 2 + k ^ 2 * (b r) ^ 2
  let Φ : ℝ → ℝ := fun r ↦ E r * Real.exp (-N / (|k| * r))
  have ha'_diff : ContDiffOn ℝ 1 (deriv a) (Ioi R₀) :=
    ha_diff.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hb_hd : ∀ r ∈ Ioi R₀, HasDerivAt b (a r + r * deriv a r) r := fun r hr ↦ by
    have ha := ((ha_diff.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt
      (by norm_num)).hasDerivAt
    have hmul : HasDerivAt b (1 * a r + r * deriv a r) r := (hasDerivAt_id r).mul ha
    exact hmul.congr_deriv (by ring)
  have hb_deriv_eq : ∀ r ∈ Ioi R₀, deriv b r = a r + r * deriv a r :=
    fun r hr ↦ (hb_hd r hr).deriv
  have hb'_hd : ∀ r ∈ Ioi R₀, HasDerivAt (deriv b) (2 * deriv a r + r * deriv (deriv a) r) r :=
    fun r hr ↦ by
      have hev : deriv b =ᶠ[𝓝 r] fun s ↦ a s + s * deriv a s := by
        filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
        exact hb_deriv_eq s hs
      have ha := ((ha_diff.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt
        (by norm_num)).hasDerivAt
      have ha' := ((ha'_diff.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt
        one_ne_zero).hasDerivAt
      have hsum : HasDerivAt (fun s ↦ a s + s * deriv a s)
          (deriv a r + (1 * deriv a r + r * deriv (deriv a) r)) r :=
        ha.add ((hasDerivAt_id r).mul ha')
      exact (hsum.congr_of_eventuallyEq hev).congr_deriv (by ring)
  have hΦ_mono : MonotoneOn Φ (Ioi R₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi R₀) ?_ ?_ ?_
    · have hb_cont : ContinuousOn b (Ioi R₀) :=
        continuousOn_id.mul ha_diff.continuousOn
      have hb'_cont : ContinuousOn (deriv b) (Ioi R₀) :=
        (ha_diff.continuousOn.add (continuousOn_id.mul ha'_diff.continuousOn)).congr
          fun r hr ↦ hb_deriv_eq r hr
      have hE_cont : ContinuousOn E (Ioi R₀) :=
        (hb'_cont.pow 2).add (continuousOn_const.mul (hb_cont.pow 2))
      have hexp_cont : ContinuousOn (fun r ↦ Real.exp (-N / (|k| * r))) (Ioi R₀) :=
        Real.continuous_exp.comp_continuousOn
          (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
            fun r hr ↦ mul_ne_zero (abs_ne_zero.mpr hk) (hR₀.trans_lt hr).ne')
      exact hE_cont.mul hexp_cont
    · intro r hr
      rw [interior_Ioi] at hr
      have hr_pos : 0 < r := hR₀.trans_lt hr
      have hE_d : DifferentiableAt ℝ E r :=
        ((hb'_hd r hr).differentiableAt.pow 2).add
          (((hb_hd r hr).differentiableAt.pow 2).const_mul _)
      have hexp_d : DifferentiableAt ℝ (fun t ↦ Real.exp (-N / (|k| * t))) r :=
        ((differentiableAt_const _).div
          ((differentiableAt_id).const_mul |k|)
          (mul_ne_zero (abs_ne_zero.mpr hk) hr_pos.ne')).exp
      exact (hE_d.mul hexp_d).differentiableWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      have hr_pos : 0 < r := hR₀.trans_lt hr
      have hE_hd : HasDerivAt E
          (2 * deriv b r * (2 * deriv a r + r * deriv (deriv a) r) +
            2 * k ^ 2 * b r * deriv b r) r :=
        (((hb'_hd r hr).pow 2).add
          (((hb_hd r hr).pow 2).const_mul (k ^ 2))).congr_deriv (by
          rw [← hb_deriv_eq r hr]
          simp only [Nat.cast_ofNat]
          ring)
      have hE_simp : 2 * deriv b r * (2 * deriv a r + r * deriv (deriv a) r) +
          2 * k ^ 2 * b r * deriv b r = (2 * N / r ^ 2) * (b r * deriv b r) := by
        have hode : r * (deriv (deriv a) r + (2 / r) * deriv a r) =
            -(k ^ 2 - N / r ^ 2) * b r := by
          have hode0 : deriv (deriv a) r + 2 / r * deriv a r = -(k ^ 2 - N / r ^ 2) * a r := by
            linarith [ha_ode r hr]
          dsimp only [b]
          rw [hode0]
          ring
        have heq1 : 2 * deriv a r + r * deriv (deriv a) r =
            r * (deriv (deriv a) r + (2 / r) * deriv a r) := by
          field_simp [hr_pos.ne']
          ring
        rw [heq1, hode]
        field_simp [hr_pos.ne']
        ring
      have hE_hd' : HasDerivAt E ((2 * N / r ^ 2) * (b r * deriv b r)) r :=
        hE_hd.congr_deriv hE_simp
      have hexp_hd : HasDerivAt (fun t ↦ Real.exp (-N / (|k| * t)))
          (Real.exp (-N / (|k| * r)) * (N / (|k| * r ^ 2))) r := by
        have harg : HasDerivAt (fun t : ℝ ↦ (-N / |k|) * t⁻¹) ((-N / |k|) * (-(r ^ 2)⁻¹)) r :=
          (hasDerivAt_inv hr_pos.ne').const_mul (-N / |k|)
        have heq_arg : (fun t : ℝ ↦ (-N / |k|) * t⁻¹) = fun t ↦ -N / (|k| * t) := by
          ext t; ring
        rw [heq_arg] at harg
        refine harg.exp.congr_deriv ?_
        have hk_ne : |k| ≠ 0 := abs_ne_zero.mpr hk
        field_simp [hk_ne, hr_pos.ne']
      have hΦ_hd : HasDerivAt Φ
          ((2 * N / r ^ 2) * (b r * deriv b r) * Real.exp (-N / (|k| * r)) +
            E r * (Real.exp (-N / (|k| * r)) * (N / (|k| * r ^ 2)))) r :=
        hE_hd'.mul hexp_hd
      rw [hΦ_hd.deriv]
      have hsq : ((2 * N / r ^ 2) * (b r * deriv b r)) * Real.exp (-N / (|k| * r)) +
          E r * (Real.exp (-N / (|k| * r)) * (N / (|k| * r ^ 2))) =
          Real.exp (-N / (|k| * r)) * (N / (|k| * r ^ 2)) * (deriv b r + |k| * b r) ^ 2 := by
        have hk_ne : |k| ≠ 0 := abs_ne_zero.mpr hk
        dsimp only [E]
        field_simp [hk_ne, hr_pos.ne']
        rw [← sq_abs k]
        ring
      rw [hsq]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hN (by positivity)))
        (sq_nonneg _)
  intro r₁ hr₁
  by_contra ha_ne
  have hr₁_pos : 0 < r₁ := hR₀.trans_lt hr₁
  have hb₁_ne : b r₁ ≠ 0 := mul_ne_zero hr₁_pos.ne' ha_ne
  have hc₁_pos : 0 < Φ r₁ := by
    have hE₁ : 0 < E r₁ := add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (pow_pos (abs_pos.mpr hk) 2 |>.trans_eq (sq_abs k))
        (sq_pos_iff.mpr hb₁_ne))
    exact mul_pos hE₁ (Real.exp_pos _)
  set c₁ : ℝ := Φ r₁
  have hE_ge : ∀ r : ℝ, r₁ ≤ r → c₁ ≤ E r := by
    intro r hr
    have hr_pos : 0 < r := hr₁_pos.trans_le hr
    have hmono : c₁ ≤ Φ r := hΦ_mono hr₁ (hr₁.trans_le hr) hr
    have hexp_le : Real.exp (-N / (|k| * r)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hN) (by positivity)
    have hE_nn : 0 ≤ E r := add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact hmono.trans (mul_le_of_le_one_right hE_nn hexp_le)
  have hkb_tend : Tendsto (fun r ↦ k ^ 2 * (b r) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun r ↦ (b r) ^ 2) atTop (𝓝 0) := by
      simpa using ha_decay.pow 2
    simpa using hsq.const_mul (k ^ 2)
  rw [Metric.tendsto_atTop] at hkb_tend ha_decay
  obtain ⟨R₁, hR₁⟩ := hkb_tend (c₁ / 2) (half_pos hc₁_pos)
  obtain ⟨R₂, hR₂⟩ := ha_decay 1 zero_lt_one
  let r₂ : ℝ := max r₁ (max R₁ R₂)
  have hr₂_ge1 : r₁ ≤ r₂ := le_max_left _ _
  have hr₂_R1 : R₁ ≤ r₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hr₂_R2 : R₂ ≤ r₂ := (le_max_right _ _).trans (le_max_right _ _)
  let δ : ℝ := Real.sqrt (c₁ / 2)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (half_pos hc₁_pos)
  have hderiv_lb : ∀ r : ℝ, r₂ ≤ r → δ ≤ |deriv b r| := by
    intro r hr
    have h1 := hR₁ r (hr₂_R1.trans hr)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg (b r)))] at h1
    have h2 := hE_ge r (hr₂_ge1.trans hr)
    have hsq : c₁ / 2 ≤ (deriv b r) ^ 2 := by
      dsimp only [E] at h2
      linarith
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  let r₃ : ℝ := r₂ + (|b r₂| + 1) / δ
  have hr₂₃ : r₂ < r₃ := by
    dsimp only [r₃]
    have : 0 < (|b r₂| + 1) / δ := div_pos (by positivity) hδ_pos
    linarith
  have hmvt : ∃ c ∈ Ioo r₂ r₃, deriv b c = (b r₃ - b r₂) / (r₃ - r₂) := by
    refine exists_hasDerivAt_eq_slope b (deriv b) hr₂₃ ?_ ?_
    · exact continuousOn_id.mul (ha_diff.continuousOn.mono fun r hr ↦ hr₁.trans_le
        (hr₂_ge1.trans hr.1))
    · intro r hr
      exact (hb_hd r (hr₁.trans_le (hr₂_ge1.trans hr.1.le))).congr_deriv
        (hb_deriv_eq r (hr₁.trans_le (hr₂_ge1.trans hr.1.le))).symm
  obtain ⟨c, hc, hc_eq⟩ := hmvt
  have hslope : δ * (r₃ - r₂) ≤ |b r₃ - b r₂| := by
    have h3 : δ ≤ |(b r₃ - b r₂) / (r₃ - r₂)| := hc_eq ▸ hderiv_lb c hc.1.le
    rw [abs_div, abs_of_pos (sub_pos.mpr hr₂₃)] at h3
    exact (le_div_iff₀ (sub_pos.mpr hr₂₃)).mp h3
  have hbr₃_ge : 1 ≤ |b r₃| := by
    have hsub : |b r₃ - b r₂| ≤ |b r₃| + |b r₂| := abs_sub _ _
    have hrhs : δ * (r₃ - r₂) = |b r₂| + 1 := by
      dsimp only [r₃]
      field_simp [hδ_pos.ne']
      ring
    linarith
  have hbr₃_lt : |b r₃| < 1 := by
    have h := hR₂ r₃ (hr₂_R2.trans hr₂₃.le)
    rw [Real.dist_eq, sub_zero] at h
    exact h
  linarith

private lemma inner_toLp_sphere_eq_integral
    (μ : Measure (sphere (0 : E3) 1)) [IsFiniteMeasure μ]
    (f g : C(sphere (0 : E3) 1, ℝ)) :
    ⟪ContinuousMap.toLp 2 μ ℝ f, ContinuousMap.toLp 2 μ ℝ g⟫_ℝ = ∫ θ, f θ * g θ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g] with θ h1 h2
  rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]

private lemma eq_zero_of_ball_compl_helmholtz_real
    {R₀ k : ℝ} (hR₀ : 0 ≤ R₀) (hk : k ≠ 0)
    {u : E3 → ℝ}
    (hu_diff : ContDiffOn ℝ 2 u {x | R₀ < ‖x‖})
    (hu_pde : ∀ x : E3, R₀ < ‖x‖ → Δ u x + k ^ 2 * u x = 0)
    (hu_decay : Tendsto
      (fun r : ℝ ↦ r ^ 2 * ∫ θ : sphere (0 : E3) 1,
        (u (r • (θ : E3))) ^ 2 ∂(volume : Measure E3).toSphere)
      atTop (𝓝 0)) :
    ∀ x : E3, R₀ < ‖x‖ → u x = 0 := by
  let μ : Measure (sphere (0 : E3) 1) := (volume : Measure E3).toSphere
  have hmode : ∀ (n : ℕ) (p : MvPolynomial (Fin 3) ℝ),
      p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ n →
      ∀ r : ℝ, R₀ < r →
        ∫ θ : sphere (0 : E3) 1, u (r • (θ : E3)) * MvPolynomial.sphereEval p θ ∂μ = 0 := by
    intro n p hp
    obtain ⟨ha_diff, ha_ode⟩ := sphericalHarmonicMode_ode hR₀ hu_diff hu_pde hp
    let a : ℝ → ℝ := fun r ↦
      ∫ θ : sphere (0 : E3) 1, u (r • (θ : E3)) * MvPolynomial.sphereEval p θ ∂μ
    let Y : C(sphere (0 : E3) 1, ℝ) := MvPolynomial.sphereEval p
    let C : ℝ := ∫ θ : sphere (0 : E3) 1, (Y θ) ^ 2 ∂μ
    have ha_sq_le : ∀ r : ℝ, R₀ < r →
        (r * a r) ^ 2 ≤ (r ^ 2 * ∫ θ : sphere (0 : E3) 1, (u (r • (θ : E3))) ^ 2 ∂μ) * C := by
      intro r hr
      have hr_pos : 0 < r := hR₀.trans_lt hr
      have hfr_cont : Continuous fun θ : sphere (0 : E3) 1 ↦ u (r • (θ : E3)) := by
        refine hu_diff.continuousOn.comp_continuous (continuous_subtypeVal.const_smul r)
          fun θ ↦ ?_
        have hθ : ‖(θ : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
        change R₀ < ‖r • (θ : E3)‖
        rwa [norm_smul, Real.norm_of_nonneg hr_pos.le, hθ, mul_one]
      let fr : C(sphere (0 : E3) 1, ℝ) := ⟨fun θ ↦ u (r • (θ : E3)), hfr_cont⟩
      let lp_fr := ContinuousMap.toLp 2 μ ℝ fr
      let lp_Y := ContinuousMap.toLp 2 μ ℝ Y
      have hinner_a : ⟪lp_fr, lp_Y⟫_ℝ = a r := inner_toLp_sphere_eq_integral μ fr Y
      have hnorm_fr : ‖lp_fr‖ ^ 2 = ∫ θ : sphere (0 : E3) 1, (u (r • (θ : E3))) ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, inner_toLp_sphere_eq_integral μ fr fr]
        refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        dsimp only [fr, ContinuousMap.coe_mk]
        ring
      have hnorm_Y : ‖lp_Y‖ ^ 2 = C := by
        rw [← real_inner_self_eq_norm_sq, inner_toLp_sphere_eq_integral μ Y Y]
        refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        ring
      have hcs : (a r) ^ 2 ≤ (∫ θ : sphere (0 : E3) 1, (u (r • (θ : E3))) ^ 2 ∂μ) * C := by
        rw [← hinner_a, ← hnorm_fr, ← hnorm_Y, ← mul_pow]
        exact (sq_abs _).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm lp_fr lp_Y) 2)
      calc (r * a r) ^ 2 = r ^ 2 * (a r) ^ 2 := by ring
        _ ≤ r ^ 2 * ((∫ θ : sphere (0 : E3) 1, (u (r • (θ : E3))) ^ 2 ∂μ) * C) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg r)
        _ = (r ^ 2 * ∫ θ : sphere (0 : E3) 1, (u (r • (θ : E3))) ^ 2 ∂μ) * C := by ring
    have ha_decay : Tendsto (fun r : ℝ ↦ r * a r) atTop (𝓝 0) := by
      have hsq_tend : Tendsto (fun r : ℝ ↦ (r * a r) ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero'
          (g := fun r : ℝ ↦
            (r ^ 2 * ∫ θ : sphere (0 : E3) 1, (u (r • (θ : E3))) ^ 2 ∂μ) * C)
          (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
        · filter_upwards [eventually_gt_atTop R₀] with r hr
          exact ha_sq_le r hr
        · simpa using hu_decay.mul_const C
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsqrt : Tendsto (fun r : ℝ ↦ Real.sqrt ((r * a r) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hsq_tend
      simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hsqrt
    exact eq_zero_of_radial_spherical_ode_decay hR₀ hk ((n : ℝ) * ((n : ℝ) + 1))
      (by positivity) ha_diff ha_ode ha_decay
  have hsphere_zero : ∀ r : ℝ, R₀ < r → ∀ θ : sphere (0 : E3) 1, u (r • (θ : E3)) = 0 := by
    intro r hr
    have hfr_cont : Continuous fun θ : sphere (0 : E3) 1 ↦ u (r • (θ : E3)) := by
      refine hu_diff.continuousOn.comp_continuous (continuous_subtypeVal.const_smul r)
        fun θ ↦ ?_
      have hr_pos : 0 < r := hR₀.trans_lt hr
      have hθ : ‖(θ : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
      change R₀ < ‖r • (θ : E3)‖
      rwa [norm_smul, Real.norm_of_nonneg hr_pos.le, hθ, mul_one]
    let fr : C(sphere (0 : E3) 1, ℝ) := ⟨fun θ ↦ u (r • (θ : E3)), hfr_cont⟩
    let g : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ fr
    have hg_orth :
        g ∈ (⨆ d : ℕ, MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.iSup_induction (motive := fun w ↦ ⟪w, g⟫_ℝ = 0) _ hv (fun d x hx ↦ ?_)
        (inner_zero_left (𝕜 := ℝ) g)
        fun x y hx hy ↦ by rw [inner_add_left (𝕜 := ℝ), hx, hy, add_zero]
      rcases MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hx with ⟨Y, hY, rfl⟩
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, rfl⟩
      rw [inner_toLp_sphere_eq_integral μ (MvPolynomial.sphereEval p) fr]
      have hcomm : ∫ θ : sphere (0 : E3) 1, MvPolynomial.sphereEval p θ * fr θ ∂μ =
          ∫ θ : sphere (0 : E3) 1, u (r • (θ : E3)) * MvPolynomial.sphereEval p θ ∂μ :=
        integral_congr_ae (ae_of_all _ fun θ ↦ mul_comm _ _)
      exact hcomm.trans (hmode d p hp r hr)
    rw [MvPolynomial.orthogonal_iSup_sphericalHarmonicToSphereLpSubmodule_eq_bot,
      Submodule.mem_bot] at hg_orth
    have : μ.IsOpenPosMeasure := MvPolynomial.instIsOpenPosMeasureToSphereVolume
    have hfr_zero : fr = 0 :=
      ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μ (hg_orth.trans (map_zero _).symm)
    intro θ
    exact congrArg (fun f : C(sphere (0 : E3) 1, ℝ) ↦ f θ) hfr_zero
  intro x hx
  have hx_pos : 0 < ‖x‖ := hR₀.trans_lt hx
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  let θ : sphere (0 : E3) 1 :=
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx_ne)⟩
  have hsmul : ‖x‖ • (θ : E3) = x := by
    simp [θ, smul_smul, mul_inv_cancel₀ hx_pos.ne']
  rw [← hsmul]
  exact hsphere_zero ‖x‖ hx θ

/-- **Rellich's theorem on the exterior of a closed ball in `ℝ³`**: any `C²` complex-valued
solution `w` of `Δ w + k² w = 0` on `{x | R₀ < ‖x‖}` (`R₀ ≥ 0`, `k ≠ 0`) satisfying the `L²`
sphere decay condition `r² ∫_{S²} ‖w(r θ)‖² dσ(θ) → 0` as `r → ∞` vanishes identically on
`{x | R₀ < ‖x‖}`. -/
theorem eq_zero_of_ball_compl_helmholtz_of_tendsto_sphere_l2
    {R₀ k : ℝ} (hR₀ : 0 ≤ R₀) (hk : k ≠ 0)
    {w : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hw_diff : ContDiffOn ℝ 2 w {x | R₀ < ‖x‖})
    (hw_pde : ∀ x : EuclideanSpace ℝ (Fin 3), R₀ < ‖x‖ → Δ w x + ((k : ℂ) ^ 2) * w x = 0)
    (hw_decay : Filter.Tendsto
      (fun r : ℝ ↦
        r ^ 2 * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖w (r • (θ : EuclideanSpace ℝ (Fin 3)))‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
      Filter.atTop (𝓝 0)) :
    ∀ x : EuclideanSpace ℝ (Fin 3), R₀ < ‖x‖ → w x = 0 := by
  let Ω : Set E3 := {x | R₀ < ‖x‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hcomp_zero : ∀ (L : ℂ →L[ℝ] ℝ),
      (∀ z : ℂ, ‖L z‖ ≤ ‖z‖) →
      (∀ z : ℂ, L (((k : ℂ) ^ 2) * z) = k ^ 2 * L z) →
      ∀ x : E3, R₀ < ‖x‖ → L (w x) = 0 := by
    intro L hL_norm hL_mul
    let u : E3 → ℝ := L ∘ w
    have hu_diff : ContDiffOn ℝ 2 u Ω := L.contDiff.comp_contDiffOn hw_diff
    have hu_pde : ∀ x : E3, R₀ < ‖x‖ → Δ u x + k ^ 2 * u x = 0 := by
      intro x hx
      have hwx : ContDiffAt ℝ 2 w x := hw_diff.contDiffAt (hΩ_open.mem_nhds hx)
      have hΔ : Δ u x = L (Δ w x) := hwx.laplacian_CLM_comp_left
      dsimp only [u, Function.comp_apply]
      rw [hΔ, ← hL_mul (w x), ← map_add, hw_pde x hx, map_zero]
    have hu_decay : Tendsto
        (fun r : ℝ ↦ r ^ 2 * ∫ θ : sphere (0 : E3) 1,
          (u (r • (θ : E3))) ^ 2 ∂(volume : Measure E3).toSphere)
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun r ↦ ?_) ?_ hw_decay
      · exact mul_nonneg (sq_nonneg r) (integral_nonneg fun _ ↦ sq_nonneg _)
      · filter_upwards [eventually_gt_atTop R₀] with r hr
        have hr_pos : 0 < r := hR₀.trans_lt hr
        have hcw : Continuous fun θ : sphere (0 : E3) 1 ↦ w (r • (θ : E3)) := by
          refine hw_diff.continuousOn.comp_continuous
            (continuous_subtypeVal.const_smul r) fun θ ↦ ?_
          have hθ : ‖(θ : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
          change R₀ < ‖r • (θ : E3)‖
          rwa [norm_smul, Real.norm_of_nonneg hr_pos.le, hθ, mul_one]
        have hcont_w : Continuous fun θ : sphere (0 : E3) 1 ↦ ‖w (r • (θ : E3))‖ ^ 2 :=
          (continuous_pow 2).comp hcw.norm
        have hcont_u : Continuous fun θ : sphere (0 : E3) 1 ↦ (u (r • (θ : E3))) ^ 2 :=
          (continuous_pow 2).comp (L.continuous.comp hcw)
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
        refine integral_mono
          (hcont_u.integrable_of_hasCompactSupport (.of_compactSpace _))
          (hcont_w.integrable_of_hasCompactSupport (.of_compactSpace _)) fun θ ↦ ?_
        have hbd := hL_norm (w (r • (θ : E3)))
        rw [Real.norm_eq_abs] at hbd
        simpa [u, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbd 2
    exact eq_zero_of_ball_compl_helmholtz_real hR₀ hk hu_diff hu_pde hu_decay
  have hcmul (z : ℂ) : ((k : ℂ) ^ 2) * z = (k ^ 2 : ℝ) • z := by
    rw [Complex.real_smul]
    push_cast
    rfl
  intro x hx
  have hre := hcomp_zero Complex.reCLM (fun z ↦ Complex.abs_re_le_norm z) (fun z ↦ by
    rw [hcmul, map_smul, smul_eq_mul]) x hx
  have him := hcomp_zero Complex.imCLM (fun z ↦ Complex.abs_im_le_norm z) (fun z ↦ by
    rw [hcmul, map_smul, smul_eq_mul]) x hx
  exact Complex.ext (by simpa using hre) (by simpa using him)

end RetardedLayerPotential
