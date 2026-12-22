module

public import PaperLib.Analysis.RetardedLayerPotential.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Exterior Helmholtz Energy, Flux Cancellation, and Sommerfeld Energy Decay in `ℝ³`

Boundary-vanishing `H¹` gradient integrability, zero radial radiation flux on exterior spheres,
and quadratic `L²` sphere decay (Rellich's theorem) for exterior solutions of the homogeneous
three-dimensional Helmholtz equation under standard Lean axioms.

## Main declarations

* `RetardedLayerPotential.integrableOn_sq_norm_gradient_of_exteriorHelmholtz`: local `L²` gradient
  integrability up to the boundary on `(ball 0 R \ closure D) ∩ {x | w x ≠ 0}` for exterior `C²`
  Helmholtz solutions vanishing on `frontier D`.
* `RetardedLayerPotential.integral_sphere_radiationFlux_eq_zero`: vanishing of the radial radiation
  flux integral `∫ θ, (u₁ ⟪θ, ∇ u₂⟫ - u₂ ⟪θ, ∇ u₁⟫) ∂toSphere` on every enclosing sphere
  `r > R₀`.
* `RetardedLayerPotential.tendsto_sq_mul_integral_sphere_norm_sq_of_exteriorHelmholtz_sommerfeld`:
  `r ^ 2 * ∫ θ, ‖w (r • θ)‖ ^ 2 → 0` as `r → ∞` for exterior `C²` Helmholtz solutions satisfying
  `SatisfiesOutgoingSommerfeld`.
-/

public section

noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace RetardedLayerPotential

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Divergence, gradient, Laplacian, and smooth cutoff calculus in `ℝ³` -/

private def divergence (F : E3 → E3) (x : E3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y ↦ (F y).ofLp i) x (EuclideanSpace.single i 1)

private lemma differentiableAt_coord {F : E3 → E3} {x : E3} (hF : DifferentiableAt ℝ F x)
    (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ (F y).ofLp i) x :=
  ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp x hF.hasFDerivAt).differentiableAt

private lemma divergence_congr_nhds {F G : E3 → E3} {x : E3} (h : F =ᶠ[𝓝 x] G) :
    divergence F x = divergence G x :=
  Finset.sum_congr rfl fun i _ ↦ by
    have hc : (fun y ↦ (F y).ofLp i) =ᶠ[𝓝 x] fun y ↦ (G y).ofLp i :=
      h.mono fun y hy ↦ congrArg (fun z : E3 ↦ z.ofLp i) hy
    rw [hc.fderiv_eq]

private lemma divergence_eq_zero_of_eventuallyEq_zero {F : E3 → E3} {x : E3}
    (h : F =ᶠ[𝓝 x] 0) : divergence F x = 0 :=
  (divergence_congr_nhds h).trans (by simp [divergence])

private lemma integral_divergence_eq_zero_of_hasCompactSupport
    {F : E3 → E3} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (divergence F) ∧ ∫ x, divergence F x = 0 := by
  let e : E3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u ↦ e (F (e.symm u))
  have hf : ContDiff ℝ 1 f := e.contDiff.comp (hF.comp e.symm.contDiff)
  have hfc : HasCompactSupport f := by
    change HasCompactSupport ((e ∘ F) ∘ e.toHomeomorph.symm)
    exact (hc.comp_left (map_zero e)).comp_homeomorph e.toHomeomorph.symm
  obtain ⟨hfi, hfz⟩ := MeasureTheory.integral_divergence_eq_zero hf hfc
  have hdiv_eq : ∀ u : Fin 3 → ℝ,
      (∑ j : Fin 3, fderiv ℝ f u (Pi.single j 1) j) = divergence F (e.symm u) := fun u ↦ by
    rw [divergence]
    have hfd : DifferentiableAt ℝ f u := hf.differentiable one_ne_zero u
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let pj : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    let qj : E3 →L[ℝ] ℝ := EuclideanSpace.proj j
    have hproj := pj.hasFDerivAt.comp u hfd.hasFDerivAt
    have hchain := ((qj.contDiff.comp hF).differentiable one_ne_zero (e.symm u)).hasFDerivAt.comp
      u e.symm.hasFDerivAt
    have happ := DFunLike.congr_fun (hproj.unique hchain) (Pi.single j 1)
    have hsingle : e.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by ext k; simp [e]
    simpa [pj, qj, Function.comp_def, ContinuousLinearMap.comp_apply, hsingle] using happ
  let me : (Fin 3 → ℝ) ≃ᵐ E3 := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp : MeasurePreserving me volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have hme_eq : ∀ u : Fin 3 → ℝ, me u = e.symm u := fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · rw [← hmp.integrable_comp_emb me.measurableEmbedding]
    exact hfi.congr (ae_of_all _ fun u ↦ by simp only [Function.comp_apply, hme_eq, hdiv_eq])
  · rw [← hmp.integral_comp me.measurableEmbedding]
    simpa only [Function.comp_def, hme_eq, ← hdiv_eq] using hfz

private lemma gradient_coord_eq_fderiv (f : E3 → ℝ) (x : E3) (i : Fin 3) :
    (∇ f x).ofLp i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [show (∇ f x).ofLp i = ⟪∇ f x, EuclideanSpace.single i 1⟫_ℝ by
    rw [PiLp.inner_apply]; simp [PiLp.single_apply], inner_gradient_left]

private lemma divergence_add_at {F G : E3 → E3} {x : E3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y ↦ F y + G y) x = divergence F x + divergence G x := by
  simp only [divergence, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [PiLp.add_apply, fderiv_fun_add (differentiableAt_coord hF i) (differentiableAt_coord hG i)]

private lemma divergence_sub_at {F G : E3 → E3} {x : E3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y ↦ F y - G y) x = divergence F x - divergence G x := by
  simp only [divergence, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [PiLp.sub_apply, fderiv_fun_sub (differentiableAt_coord hF i) (differentiableAt_coord hG i)]

private lemma divergence_smul_at {a : E3 → ℝ} {W : E3 → E3} {x : E3}
    (ha : DifferentiableAt ℝ a x) (hW : DifferentiableAt ℝ W x) :
    divergence (fun y ↦ a y • W y) x = ⟪∇ a x, W x⟫_ℝ + a x * divergence W x := by
  have hinner : ⟪∇ a x, W x⟫_ℝ =
      ∑ i : Fin 3, fderiv ℝ a x (EuclideanSpace.single i 1) * (W x).ofLp i := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, gradient_coord_eq_fderiv, mul_comm]
  rw [divergence, hinner, divergence, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (fun y ↦ (a y • W y).ofLp i) = fun y ↦ a y * (W y).ofLp i := by ext y; simp
  rw [hcoord, (ha.hasFDerivAt.fun_mul (differentiableAt_coord hW i).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma differentiableAt_gradient {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (∇ f) x :=
  (toDual ℝ E3).symm.differentiableAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma divergence_smul_gradient_at {a f : E3 → ℝ} {x : E3}
    (ha : DifferentiableAt ℝ a x) (hf : ContDiffAt ℝ 2 f x) :
    divergence (fun y ↦ a y • ∇ f y) x = ⟪∇ a x, ∇ f x⟫_ℝ + a x * Δ f x := by
  have hdiv_grad : divergence (∇ f) x = Δ f x := by
    have hf' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have hlap : Δ f x = ∑ i : Fin 3, fderiv ℝ
        (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf']
      exact Finset.sum_congr rfl fun i _ ↦ by simp [b, EuclideanSpace.basisFun_apply]
    rw [divergence, hlap]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun y ↦ (∇ f y).ofLp i) = fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) from
      funext fun y ↦ gradient_coord_eq_fderiv f y i]
  rw [divergence_smul_at ha (differentiableAt_gradient hf), hdiv_grad]

private lemma contDiffOn_grad_re_im {Ω : Set E3} (hΩ : IsOpen Ω) {w : E3 → ℂ}
    (hw : ContDiffOn ℝ 2 w Ω) :
    ContDiffOn ℝ 1 (∇ fun y ↦ (w y).re) Ω ∧ ContDiffOn ℝ 1 (∇ fun y ↦ (w y).im) Ω :=
  ⟨(toDual ℝ E3).symm.contDiff.comp_contDiffOn
    ((Complex.reCLM.contDiff.comp_contDiffOn hw).fderiv_of_isOpen hΩ (by norm_num)),
   (toDual ℝ E3).symm.contDiff.comp_contDiffOn
    ((Complex.imCLM.contDiff.comp_contDiffOn hw).fderiv_of_isOpen hΩ (by norm_num))⟩

private lemma laplacian_re_im_of_helmholtz {k : ℝ} {w : E3 → ℂ} {Ω : Set E3}
    (hΩ : IsOpen Ω) (hw_diff : ContDiffOn ℝ 2 w Ω)
    (hw_pde : ∀ x ∈ Ω, Δ w x + ((k : ℂ) ^ 2) * w x = 0) {x : E3} (hx : x ∈ Ω) :
    Δ (fun y ↦ (w y).re) x = -(k ^ 2 * (w x).re) ∧
      Δ (fun y ↦ (w y).im) x = -(k ^ 2 * (w x).im) := by
  have hw_at : ContDiffAt ℝ 2 w x := hw_diff.contDiffAt (hΩ.mem_nhds hx)
  have hΔw : Δ w x = -(((k : ℂ) ^ 2) * w x) := eq_neg_of_add_eq_zero_left (hw_pde x hx)
  have hre : Δ (fun y ↦ (w y).re) x = (Δ w x).re := by
    simpa [Function.comp_def] using hw_at.laplacian_CLM_comp_left (l := Complex.reCLM)
  have him : Δ (fun y ↦ (w y).im) x = (Δ w x).im := by
    simpa [Function.comp_def] using hw_at.laplacian_CLM_comp_left (l := Complex.imCLM)
  rw [hre, him, hΔw]; simp [← Complex.ofReal_pow]

private lemma gradient_comp_norm_sq {ρ : ℝ → ℝ} {x : E3} (hρ : DifferentiableAt ℝ ρ (‖x‖ ^ 2)) :
    ∇ (fun y : E3 ↦ ρ (‖y‖ ^ 2)) x = (2 * deriv ρ (‖x‖ ^ 2)) • x := by
  have hnorm : HasFDerivAt (fun y : E3 ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa using TauCeti.hasFDerivAt_norm_sq_sub (0 : E3) x
  have hd := hρ.hasDerivAt.comp_hasFDerivAt x hnorm
  have hdual : (toDual ℝ E3).symm (innerSL ℝ x) = x := ext_inner_right ℝ fun y ↦ by simp
  rw [gradient, show (fun y : E3 ↦ ρ (‖y‖ ^ 2)) = ρ ∘ fun y : E3 ↦ ‖y‖ ^ 2 from rfl, hd.fderiv,
    map_smul, map_nsmul, hdual, ← Nat.cast_smul_eq_nsmul ℝ 2 x, smul_smul, Nat.cast_ofNat, mul_comm]

private lemma complex_sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma gradient_norm_sq_complex {w : E3 → ℂ} {x : E3} (hw : DifferentiableAt ℝ w x) :
    ∇ (fun y : E3 ↦ ‖w y‖ ^ 2) x =
      (2 : ℝ) • ((w x).re • ∇ (fun y ↦ (w y).re) x + (w x).im • ∇ (fun y ↦ (w y).im) x) := by
  have hu₁ : DifferentiableAt ℝ (fun y ↦ (w y).re) x := Complex.reCLM.differentiableAt.comp x hw
  have hu₂ : DifferentiableAt ℝ (fun y ↦ (w y).im) x := Complex.imCLM.differentiableAt.comp x hw
  have hd : HasFDerivAt (fun y : E3 ↦ (w y).re ^ 2 + (w y).im ^ 2)
      ((2 * (w x).re) • fderiv ℝ (fun y ↦ (w y).re) x +
        (2 * (w x).im) • fderiv ℝ (fun y ↦ (w y).im) x) x := by
    simpa [pow_one] using (hu₁.hasFDerivAt.pow 2).fun_add (hu₂.hasFDerivAt.pow 2)
  rw [show (fun y : E3 ↦ ‖w y‖ ^ 2) = fun y ↦ (w y).re ^ 2 + (w y).im ^ 2 from
    funext fun y ↦ complex_sq_norm_eq (w y), gradient, hd.fderiv, map_add, map_smul, map_smul]
  simp only [gradient, smul_add, smul_smul]

private def epsCut (ε s : ℝ) : ℝ := Real.smoothTransition (s / ε - 1)

private lemma epsCut_zero (ε : ℝ) : epsCut ε 0 = 0 := by
  simp [epsCut, Real.smoothTransition.zero_of_nonpos]

private lemma epsCut_nonneg (ε s : ℝ) : 0 ≤ epsCut ε s := Real.smoothTransition.nonneg _

private lemma epsCut_le_one (ε s : ℝ) : epsCut ε s ≤ 1 := Real.smoothTransition.le_one _

private lemma epsCut_of_lt {ε s : ℝ} (hε : 0 < ε) (hs : s < ε) : epsCut ε s = 0 := by
  rw [epsCut, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hε).mpr hs.le))]

private lemma epsCut_contDiff (ε : ℝ) : ContDiff ℝ ∞ (epsCut ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const ε).sub contDiff_const)

private lemma deriv_epsCut_eq (ε s : ℝ) :
    deriv (epsCut ε) s = ε⁻¹ * deriv Real.smoothTransition (s / ε - 1) := by
  have htr := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (s / ε - 1)
  have hlin : HasDerivAt (fun t : ℝ ↦ t / ε - 1) ε⁻¹ s := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id s).div_const ε).sub_const 1
  have h := htr.hasDerivAt.comp s hlin
  rw [mul_comm] at h; exact h.deriv

private lemma deriv_epsCut_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 ≤ deriv (epsCut ε) s := by
  rw [deriv_epsCut_eq]
  exact mul_nonneg (inv_nonneg.mpr hε.le) Real.smoothTransition.monotone.deriv_nonneg

private lemma deriv_epsCut_zero (ε : ℝ) : deriv (epsCut ε) 0 = 0 := by
  rw [deriv_epsCut_eq, zero_div, zero_sub,
    Real.smoothTransition.deriv_of_nonpos (by norm_num), mul_zero]

private lemma abs_deriv_epsCut_mul_self_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ s ≥ 0, |deriv (epsCut ε) s * s| ≤ 2 * C := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  refine ⟨max L 0, le_max_right L 0, fun ε hε s hs ↦ ?_⟩
  rw [deriv_epsCut_eq]
  rcases lt_or_ge (s / ε - 1) 0 with hneg | hge0
  · simp [Real.smoothTransition.deriv_of_nonpos hneg.le]
  · rcases lt_or_ge 1 (s / ε - 1) with hgt1 | hle1
    · simp [Real.smoothTransition.deriv_of_one_le hgt1.le]
    · have hse : s / ε ≤ 2 := by linarith
      rw [show ε⁻¹ * deriv Real.smoothTransition (s / ε - 1) * s =
          deriv Real.smoothTransition (s / ε - 1) * (s / ε) by ring,
        abs_mul, abs_of_nonneg (div_nonneg hs hε.le)]
      have hL' : |deriv Real.smoothTransition (s / ε - 1)| ≤ max L 0 := by
        simpa [Real.norm_eq_abs] using (hL (s / ε - 1)).trans (le_max_left L 0)
      nlinarith [abs_nonneg (deriv Real.smoothTransition (s / ε - 1))]

private lemma epsCut_monotone {s : ℝ} (hs : 0 ≤ s) :
    Monotone (fun n : ℕ ↦ epsCut (n + 1 : ℝ)⁻¹ s) := fun m n hmn ↦
  Real.smoothTransition.monotone (by simp only [div_inv_eq_mul]; gcongr)

private lemma tendsto_epsCut_arg {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ s * ((n : ℝ) + 1) - 1) atTop atTop := by
  simpa [sub_eq_add_neg] using ((tendsto_natCast_atTop_atTop.atTop_add
    (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop hs).atTop_add
    (tendsto_const_nhds (x := (-1 : ℝ)))

private lemma epsCut_tendsto {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ ↦ epsCut (n + 1 : ℝ)⁻¹ s) atTop (𝓝 (if s = 0 then 0 else 1)) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simpa using tendsto_const_nhds.congr fun n ↦ (epsCut_zero _).symm
  · simp only [hs_pos.ne', ↓reduceIte, epsCut, div_inv_eq_mul]
    exact tendsto_const_nhds.congr' (((tendsto_epsCut_arg hs_pos).eventually_ge_atTop 1).mono
      fun n hn ↦ (Real.smoothTransition.one_of_one_le hn).symm)

private lemma deriv_epsCut_eventually_zero {s : ℝ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, deriv (epsCut (n + 1 : ℝ)⁻¹) s = 0 := by
  filter_upwards [(tendsto_epsCut_arg hs).eventually_gt_atTop 1] with n hn
  rw [deriv_epsCut_eq, div_inv_eq_mul, Real.smoothTransition.deriv_of_one_le hn.le, mul_zero]

private lemma gradient_epsCut_norm_sq {w : E3 → ℂ} {x : E3} (hw : DifferentiableAt ℝ w x)
    (ε : ℝ) :
    ∇ (fun y ↦ epsCut ε (‖w y‖ ^ 2)) x =
      (2 * deriv (epsCut ε) (‖w x‖ ^ 2)) •
        ((w x).re • ∇ (fun y ↦ (w y).re) x + (w x).im • ∇ (fun y ↦ (w y).im) x) := by
  have hd := ((epsCut_contDiff ε).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
    (hw.norm_sq ℝ).hasFDerivAt
  rw [gradient, show (fun y ↦ epsCut ε (‖w y‖ ^ 2)) = epsCut ε ∘ fun y ↦ ‖w y‖ ^ 2 from rfl,
    hd.fderiv, map_smul]
  change deriv (epsCut ε) (‖w x‖ ^ 2) • ∇ (fun y ↦ ‖w y‖ ^ 2) x = _
  rw [gradient_norm_sq_complex hw, smul_smul, mul_comm]

private lemma divergence_indicator_epsCut_smul_at {D : Set E3} {w : E3 → ℂ} {ρ : E3 → ℝ}
    {W : E3 → E3} {ε : ℝ} {x : E3} (hx : x ∈ (closure D)ᶜ)
    (hw_da : DifferentiableAt ℝ w x) (hρ_da : DifferentiableAt ℝ ρ x)
    (hW_da : DifferentiableAt ℝ W x) :
    let V : E3 → E3 := fun y ↦
      (w y).re • ∇ (fun z ↦ (w z).re) y + (w y).im • ∇ (fun z ↦ (w z).im) y
    divergence ((closure D)ᶜ.indicator (fun y ↦ epsCut ε (‖w y‖ ^ 2) • (ρ y • W y))) x =
      epsCut ε (‖w x‖ ^ 2) * ⟪∇ ρ x, W x⟫_ℝ +
        ρ x * (2 * deriv (epsCut ε) (‖w x‖ ^ 2)) * ⟪V x, W x⟫_ℝ +
        epsCut ε (‖w x‖ ^ 2) * ρ x * divergence W x := by
  intro V
  have hopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
  let G : E3 → E3 := (closure D)ᶜ.indicator (fun y ↦ epsCut ε (‖w y‖ ^ 2) • (ρ y • W y))
  have hdiv_eq : divergence G x = divergence (fun y ↦ (ρ y * epsCut ε (‖w y‖ ^ 2)) • W y) x :=
    divergence_congr_nhds (eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ by
      simp [G, Set.indicator_of_mem hy, smul_smul, mul_comm])
  have hb_da : DifferentiableAt ℝ (fun y : E3 ↦ epsCut ε (‖w y‖ ^ 2)) x :=
    ((epsCut_contDiff ε).differentiable (by simp) _).comp x (hw_da.norm_sq ℝ)
  have hgrad_prod : ∇ (fun y : E3 ↦ ρ y * epsCut ε (‖w y‖ ^ 2)) x =
      epsCut ε (‖w x‖ ^ 2) • ∇ ρ x + ρ x • ∇ (fun y : E3 ↦ epsCut ε (‖w y‖ ^ 2)) x := by
    rw [gradient, (hρ_da.hasFDerivAt.fun_mul hb_da.hasFDerivAt).fderiv, map_add, map_smul,
      map_smul, add_comm]; rfl
  change divergence G x = _
  rw [hdiv_eq, divergence_smul_at (hρ_da.fun_mul hb_da) hW_da, hgrad_prod, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, gradient_epsCut_norm_sq hw_da ε,
    real_inner_smul_left]
  dsimp only [V]; ring

private lemma eventually_mem_closure_or_epsCut_eq_zero
    {D : Set E3} (hD_open : IsOpen D) {w : E3 → ℂ}
    (hw_cont : ContinuousOn w (interior D)ᶜ) (hw_bdry : ∀ x ∈ frontier D, w x = 0)
    {ε : ℝ} (hε : 0 < ε) {x₀ : E3} (hx₀ : x₀ ∈ closure D) :
    ∀ᶠ y in 𝓝 x₀, y ∈ closure D ∨ epsCut ε (‖w y‖ ^ 2) = 0 := by
  by_cases hxD : x₀ ∈ D
  · exact eventually_of_mem (hD_open.mem_nhds hxD) fun y hy ↦ Or.inl (subset_closure hy)
  · have hxf : x₀ ∈ frontier D := ⟨hx₀, by rwa [hD_open.interior_eq]⟩
    have hw_c : ContinuousWithinAt w Dᶜ x₀ := by
      have h := hw_cont x₀ (by rwa [hD_open.interior_eq]); rwa [hD_open.interior_eq] at h
    have hnorm : Tendsto (fun y : E3 ↦ ‖w y‖ ^ 2) (𝓝[Dᶜ] x₀) (𝓝 (0 : ℝ)) := by
      have h0 : ‖w x₀‖ ^ 2 = 0 := by simp [hw_bdry x₀ hxf]
      simpa [h0] using (hw_c.norm.fun_pow 2).tendsto
    filter_upwards [eventually_nhdsWithin_iff.mp (hnorm.eventually (Iio_mem_nhds hε))] with y hy
    by_cases hyD : y ∈ D
    · exact Or.inl (subset_closure hyD)
    · exact Or.inr (epsCut_of_lt hε (hy hyD))

private lemma contDiff_one_indicator_epsCut
    {D : Set E3} (hD_open : IsOpen D) {w : E3 → ℂ}
    (hw_cont : ContinuousOn w (interior D)ᶜ) (hw_bdry : ∀ x ∈ frontier D, w x = 0)
    {ε : ℝ} (hε : 0 < ε) {H : E3 → E3} (hH : ContDiffOn ℝ 1 H (closure D)ᶜ)
    (hw_diff : ContDiffOn ℝ 2 w (closure D)ᶜ) :
    let T : E3 → E3 := (closure D)ᶜ.indicator (fun x ↦ epsCut ε (‖w x‖ ^ 2) • H x)
    ContDiff ℝ 1 T ∧ ∀ x ∈ closure D, T =ᶠ[𝓝 x] 0 := by
  intro T
  have hzero : ∀ x ∈ closure D, T =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    filter_upwards [eventually_mem_closure_or_epsCut_eq_zero hD_open hw_cont hw_bdry hε hx] with
      y hy
    rcases hy with hy_cl | hy_cut
    · simp [T, Set.indicator_of_notMem (notMem_compl_iff.mpr hy_cl)]
    · by_cases hy_c : y ∈ (closure D)ᶜ <;> simp [T, hy_c, hy_cut]
  refine ⟨contDiff_iff_contDiffAt.mpr fun x ↦ ?_, hzero⟩
  by_cases hx : x ∈ (closure D)ᶜ
  · have hopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
    have hT_on := ((epsCut_contDiff ε).of_le (by simp)).comp_contDiffOn
      ((hw_diff.of_le one_le_two).norm_sq ℝ) |>.smul hH
    exact (hT_on.contDiffAt (hopen.mem_nhds hx)).congr_of_eventuallyEq
      (eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ Set.indicator_of_mem hy _)
  · exact contDiffAt_const.congr_of_eventuallyEq (hzero x (not_notMem.mp hx))

private lemma continuous_indicator_epsCut_real
    {D : Set E3} (hD_open : IsOpen D) {w : E3 → ℂ}
    (hw_cont : ContinuousOn w (interior D)ᶜ) (hw_bdry : ∀ x ∈ frontier D, w x = 0)
    {ε : ℝ} (hε : 0 < ε) {h : E3 → ℝ} (hh : ContinuousOn h (closure D)ᶜ) :
    Continuous ((closure D)ᶜ.indicator (fun x ↦ epsCut ε (‖w x‖ ^ 2) * h x)) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ (closure D)ᶜ
  · have hopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
    have hw_c : ContinuousOn (fun y ↦ ‖w y‖ ^ 2) (closure D)ᶜ :=
      ((hw_cont.mono (compl_subset_compl.mpr interior_subset_closure)).norm).pow 2
    exact (((((epsCut_contDiff ε).continuous.comp_continuousOn hw_c).mul hh).continuousAt
      (hopen.mem_nhds hx))).congr
      (eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ by simp [Set.indicator_of_mem hy])
  · have hzero : (closure D)ᶜ.indicator (fun y ↦ epsCut ε (‖w y‖ ^ 2) * h y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [eventually_mem_closure_or_epsCut_eq_zero hD_open hw_cont hw_bdry hε
        (not_notMem.mp hx)] with y hy
      rcases hy with hy_cl | hy_cut
      · simp [Set.indicator_of_notMem (notMem_compl_iff.mpr hy_cl)]
      · by_cases hy_c : y ∈ (closure D)ᶜ <;> simp [hy_c, hy_cut]
    exact continuousAt_const.congr hzero.symm

/-! ### Local `L²` gradient integrability up to the boundary -/

private lemma divergence_energyFlux_at {k : ℝ} {w : E3 → ℂ} {D : Set E3}
    (hw_diff : ContDiffOn ℝ 2 w (closure D)ᶜ)
    (hw_pde : ∀ x ∈ (closure D)ᶜ, Δ w x + ((k : ℂ) ^ 2) * w x = 0)
    {x : E3} (hx : x ∈ (closure D)ᶜ) :
    let u₁ : E3 → ℝ := fun y ↦ (w y).re
    let u₂ : E3 → ℝ := fun y ↦ (w y).im
    divergence (fun y ↦ u₁ y • ∇ u₁ y + u₂ y • ∇ u₂ y) x =
      ‖∇ u₁ x‖ ^ 2 + ‖∇ u₂ x‖ ^ 2 - k ^ 2 * ‖w x‖ ^ 2 := by
  intro u₁ u₂
  have hopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
  have hw_at := hw_diff.contDiffAt (hopen.mem_nhds hx)
  have hu₁_at : ContDiffAt ℝ 2 u₁ x := Complex.reCLM.contDiff.contDiffAt.comp x hw_at
  have hu₂_at : ContDiffAt ℝ 2 u₂ x := Complex.imCLM.contDiff.contDiffAt.comp x hw_at
  have hdu₁ := hu₁_at.differentiableAt (by norm_num)
  have hdu₂ := hu₂_at.differentiableAt (by norm_num)
  rw [divergence_add_at (hdu₁.fun_smul (differentiableAt_gradient hu₁_at))
      (hdu₂.fun_smul (differentiableAt_gradient hu₂_at)),
    divergence_smul_gradient_at hdu₁ hu₁_at, divergence_smul_gradient_at hdu₂ hu₂_at,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  obtain ⟨hΔ₁, hΔ₂⟩ := laplacian_re_im_of_helmholtz hopen hw_diff hw_pde hx
  rw [hΔ₁, hΔ₂, complex_sq_norm_eq (w x)]; dsimp only [u₁, u₂]; ring

private lemma abs_four_mul_inner_energyFlux_le (a b : ℝ) (x : E3) (u₁ u₂ : ℝ) (g₁ g₂ : E3) :
    |4 * a * b * ⟪x, u₁ • g₁ + u₂ • g₂⟫_ℝ| ≤
      (1 / 2 : ℝ) * a ^ 2 * (‖g₁‖ ^ 2 + ‖g₂‖ ^ 2) +
        8 * b ^ 2 * ‖x‖ ^ 2 * (u₁ ^ 2 + u₂ ^ 2) := by
  have h1 : |⟪x, u₁ • g₁ + u₂ • g₂⟫_ℝ| ≤ ‖x‖ * (|u₁| * ‖g₁‖ + |u₂| * ‖g₂‖) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc |u₁ * ⟪x, g₁⟫_ℝ + u₂ * ⟪x, g₂⟫_ℝ|
        ≤ |u₁| * |⟪x, g₁⟫_ℝ| + |u₂| * |⟪x, g₂⟫_ℝ| := by
            simpa [abs_mul] using abs_add_le (u₁ * ⟪x, g₁⟫_ℝ) (u₂ * ⟪x, g₂⟫_ℝ)
      _ ≤ |u₁| * (‖x‖ * ‖g₁‖) + |u₂| * (‖x‖ * ‖g₂‖) := by
            gcongr <;> exact abs_real_inner_le_norm _ _
      _ = ‖x‖ * (|u₁| * ‖g₁‖ + |u₂| * ‖g₂‖) := by ring
  have h2 : |4 * a * b * ⟪x, u₁ • g₁ + u₂ • g₂⟫_ℝ| ≤
      (|a| * ‖g₁‖) * (4 * |b| * ‖x‖ * |u₁|) + (|a| * ‖g₂‖) * (4 * |b| * ‖x‖ * |u₂|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * |a| * |b|)]
  have hsq : ∀ (u : ℝ) (g : E3), (|a| * ‖g‖) * (4 * |b| * ‖x‖ * |u|) ≤
      (1 / 2 : ℝ) * a ^ 2 * ‖g‖ ^ 2 + 8 * b ^ 2 * ‖x‖ ^ 2 * u ^ 2 := fun u g ↦ by
    have h := two_mul_le_add_sq (|a| * ‖g‖) (4 * |b| * ‖x‖ * |u|)
    have hp1 : (|a| * ‖g‖) ^ 2 = a ^ 2 * ‖g‖ ^ 2 := by rw [mul_pow, sq_abs]
    have hp2 : (4 * |b| * ‖x‖ * |u|) ^ 2 = 16 * b ^ 2 * ‖x‖ ^ 2 * u ^ 2 := by
      simp only [mul_pow, sq_abs]; ring
    linarith [h, hp1, hp2]
  linarith [hsq u₁ g₁, hsq u₂ g₂]

private lemma measurableSet_ball_sdiff_closure_inter_ne {D : Set E3} {w : E3 → ℂ} (R : ℝ)
    (hw_diff : ContDiffOn ℝ 2 w (closure D)ᶜ) :
    MeasurableSet ((Metric.ball (0 : E3) R \ closure D) ∩ {x | w x ≠ 0}) := by
  rw [show (Metric.ball (0 : E3) R \ closure D) ∩ {x | w x ≠ 0} =
      Metric.ball 0 R ∩ ((closure D)ᶜ ∩ {x | w x ≠ 0}) by
    ext x; simp [sdiff_eq_compl_inter, and_assoc, and_left_comm]]
  exact (isOpen_ball.inter (hw_diff.continuousOn.isOpen_inter_preimage
    isClosed_closure.isOpen_compl isOpen_ne)).measurableSet

/-- For a solution `w` of `Δ w + k² w = 0` on `(closure D)ᶜ` continuous on `(interior D)ᶜ` and
vanishing on `frontier D`, the squared gradient norm `‖∇ (Re w)‖² + ‖∇ (Im w)‖²` is integrable on
`(ball 0 R \ closure D) ∩ {x | w x ≠ 0}` for every radius `R`. -/
theorem integrableOn_sq_norm_gradient_of_exteriorHelmholtz
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_open : IsOpen D) (_hD_bdd : Bornology.IsBounded D)
    {k : ℝ} {w : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hw_cont : ContinuousOn w (interior D)ᶜ)
    (hw_diff : ContDiffOn ℝ 2 w (closure D)ᶜ)
    (hw_pde : ∀ x ∈ (closure D)ᶜ, Δ w x + ((k : ℂ) ^ 2) * w x = 0)
    (hw_bdry : ∀ x ∈ frontier D, w x = 0)
    (R : ℝ) :
    IntegrableOn
      (fun x ↦ ‖∇ (fun y ↦ (w y).re) x‖ ^ 2 + ‖∇ (fun y ↦ (w y).im) x‖ ^ 2)
      ((Metric.ball 0 R \ closure D) ∩ {x | w x ≠ 0}) volume := by
  classical
  by_cases hR : R ≤ 0
  · rw [Metric.ball_eq_empty.mpr hR, empty_sdiff, empty_inter]; exact integrableOn_empty
  have hR_pos : 0 < R := lt_of_not_ge hR
  obtain ⟨χ, hχ_cd, _, _, hχ_zero, hχ_one, -⟩ :=
    TauCeti.exists_contDiff_antitone_cutoff (a := R ^ 2) (b := (R + 1) ^ 2) (v := 1)
      (by nlinarith) zero_le_one
  let u₁ : E3 → ℝ := fun y ↦ (w y).re
  let u₂ : E3 → ℝ := fun y ↦ (w y).im
  let V : E3 → E3 := fun y ↦ u₁ y • ∇ u₁ y + u₂ y • ∇ u₂ y
  let G : E3 → ℝ := fun y ↦ ‖∇ u₁ y‖ ^ 2 + ‖∇ u₂ y‖ ^ 2
  have hopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨hgrad₁_cd1, hgrad₂_cd1⟩ := contDiffOn_grad_re_im hopen hw_diff
  have hG_cont : ContinuousOn G (closure D)ᶜ :=
    (hgrad₁_cd1.continuousOn.norm.pow 2).add (hgrad₂_cd1.continuousOn.norm.pow 2)
  have hχ_cd1 : ContDiff ℝ 1 (fun x : E3 ↦ χ (‖x‖ ^ 2) ^ 2) :=
    ((hχ_cd.of_le (by simp)).comp (contDiff_norm_sq ℝ)).pow 2
  have hV_cd1 : ContDiffOn ℝ 1 V (closure D)ᶜ :=
    (((Complex.reCLM.contDiff.comp_contDiffOn hw_diff).of_le one_le_two).smul hgrad₁_cd1).add
      (((Complex.imCLM.contDiff.comp_contDiffOn hw_diff).of_le one_le_two).smul hgrad₂_cd1)
  let M_fn : E3 → ℝ := fun x ↦
    (χ (‖x‖ ^ 2) ^ 2 * k ^ 2 + 8 * deriv χ (‖x‖ ^ 2) ^ 2 * ‖x‖ ^ 2) * ‖w x‖ ^ 2
  have hM_nn : ∀ x, 0 ≤ M_fn x := fun x ↦ by dsimp only [M_fn]; positivity
  have hχ_deriv_zero : ∀ x : E3, R + 1 < ‖x‖ → χ (‖x‖ ^ 2) = 0 ∧ deriv χ (‖x‖ ^ 2) = 0 :=
    fun x hx ↦ by
      have hsq : (R + 1) ^ 2 < ‖x‖ ^ 2 := by nlinarith
      have hev : χ =ᶠ[𝓝 (‖x‖ ^ 2)] fun _ ↦ (0 : ℝ) :=
        eventuallyEq_of_mem (Ioi_mem_nhds hsq) fun t ht ↦ hχ_zero t ht.le
      exact ⟨hχ_zero _ hsq.le, by rw [hev.deriv_eq, deriv_const]⟩
  have hM_int : IntegrableOn M_fn (closure D)ᶜ volume := by
    have hw_c : ContinuousOn w Dᶜ := by rwa [← hD_open.interior_eq]
    have hM_cont : ContinuousOn M_fn Dᶜ :=
      ((((hχ_cd.continuous.comp (continuous_norm.pow 2)).pow 2).mul continuous_const).add
        ((continuous_const.mul (((hχ_cd.continuous_deriv (by simp)).comp
          (continuous_norm.pow 2)).pow 2)).mul (continuous_norm.pow 2))).continuousOn.mul
        (hw_c.norm.pow 2)
    have hM_K : IntegrableOn M_fn (Metric.closedBall (0 : E3) (R + 1) ∩ Dᶜ) volume :=
      (hM_cont.mono Set.inter_subset_right).integrableOn_compact
        ((isCompact_closedBall (0 : E3) (R + 1)).inter_right hD_open.isClosed_compl)
    refine (hM_K.of_forall_sdiff_eq_zero hD_open.isClosed_compl.measurableSet
      fun x hx ↦ ?_).mono_set (compl_subset_compl.mpr subset_closure)
    obtain ⟨h1, h2⟩ := hχ_deriv_zero x (by
      by_contra hle; exact hx.2 ⟨mem_closedBall_zero_iff.mpr (not_lt.mp hle), hx.1⟩)
    simp [M_fn, h1, h2]
  let M_R : ℝ := ∫ x in (closure D)ᶜ, M_fn x
  let S : Set E3 := Metric.ball 0 R \ closure D
  have hS_meas : MeasurableSet S := measurableSet_ball.diff isClosed_closure.measurableSet
  have hbound_eps : ∀ ε > 0, ∫ x in S, epsCut ε (‖w x‖ ^ 2) * G x ≤ 2 * M_R := fun ε hε ↦ by
    let F : E3 → E3 := (closure D)ᶜ.indicator
      (fun x ↦ epsCut ε (‖w x‖ ^ 2) • (χ (‖x‖ ^ 2) ^ 2 • V x))
    obtain ⟨hF_cd1, hF_zero⟩ := contDiff_one_indicator_epsCut hD_open hw_cont hw_bdry hε
      (hχ_cd1.contDiffOn.smul hV_cd1) hw_diff
    have hF_cpt : HasCompactSupport F :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1)) fun x hx ↦ by
        by_contra hnot
        have hχ0 := (hχ_deriv_zero x (not_le.mp (mem_closedBall_zero_iff.not.mp hnot))).1
        by_cases hxc : x ∈ (closure D)ᶜ <;> simp [F, hxc, hχ0] at hx
    obtain ⟨hdiv_int, hdiv_zero⟩ := integral_divergence_eq_zero_of_hasCompactSupport hF_cd1 hF_cpt
    change Integrable (divergence F) volume at hdiv_int; change ∫ x, divergence F x = 0 at hdiv_zero
    have hdiv_compl_int : ∫ x in (closure D)ᶜ, divergence F x = 0 :=
      hdiv_zero ▸ setIntegral_eq_integral_of_forall_compl_eq_zero (s := (closure D)ᶜ) fun x hx ↦
        divergence_eq_zero_of_eventuallyEq_zero (hF_zero x (not_notMem.mp hx))
    let g_eps : E3 → ℝ := (closure D)ᶜ.indicator
      (fun x ↦ epsCut ε (‖w x‖ ^ 2) * ((1 / 2 : ℝ) * χ (‖x‖ ^ 2) ^ 2 * G x))
    have hg_cont : Continuous g_eps := continuous_indicator_epsCut_real hD_open hw_cont hw_bdry hε
      ((continuousOn_const.mul hχ_cd1.continuous.continuousOn).mul hG_cont)
    have hg_cpt : HasCompactSupport g_eps :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1)) fun x hx ↦ by
        by_contra hnot
        have hχ0 := (hχ_deriv_zero x (not_le.mp (mem_closedBall_zero_iff.not.mp hnot))).1
        by_cases hxc : x ∈ (closure D)ᶜ <;> simp [g_eps, hxc, hχ0] at hx
    have hg_int : Integrable g_eps volume := hg_cont.integrable_of_hasCompactSupport hg_cpt
    have hpt_le : ∀ x ∈ (closure D)ᶜ, g_eps x ≤ (divergence F + M_fn) x := fun x hx ↦ by
      have hw_da := (hw_diff.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by norm_num)
      have hV_at := (hV_cd1.contDiffAt (hopen.mem_nhds hx)).differentiableAt one_ne_zero
      have hdiv_val : divergence F x = _ := divergence_indicator_epsCut_smul_at (W := V)
        (ρ := fun y : E3 ↦ χ (‖y‖ ^ 2) ^ 2) (ε := ε) hx hw_da
        (hχ_cd1.differentiable one_ne_zero x) hV_at
      have hgrad_a : ∇ (fun y : E3 ↦ χ (‖y‖ ^ 2) ^ 2) x =
          (4 * χ (‖x‖ ^ 2) * deriv χ (‖x‖ ^ 2)) • x := by
        have hχ1 := (hχ_cd.differentiable (by simp) (‖x‖ ^ 2)).hasDerivAt
        rw [show (fun y : E3 ↦ χ (‖y‖ ^ 2) ^ 2) = fun y ↦ (fun t ↦ χ t ^ 2) (‖y‖ ^ 2) from rfl,
          gradient_comp_norm_sq (ρ := fun t ↦ χ t ^ 2) (hχ1.differentiableAt.pow 2),
          show deriv (fun t : ℝ ↦ χ t ^ 2) (‖x‖ ^ 2) = 2 * χ (‖x‖ ^ 2) * deriv χ (‖x‖ ^ 2) by
            simpa [pow_one, mul_comm, mul_assoc] using (hχ1.fun_pow 2).deriv]
        ext i; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      dsimp only [Pi.add_apply]
      rw [hdiv_val, hgrad_a, real_inner_smul_left, real_inner_self_eq_norm_sq,
        divergence_energyFlux_at hw_diff hw_pde hx]
      have hb_nn := epsCut_nonneg ε (‖w x‖ ^ 2)
      have hterm_b : 0 ≤ χ (‖x‖ ^ 2) ^ 2 * (2 * deriv (epsCut ε) (‖w x‖ ^ 2)) * ‖V x‖ ^ 2 :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg zero_le_two
          (deriv_epsCut_nonneg hε _))) (sq_nonneg _)
      have hyoung := abs_four_mul_inner_energyFlux_le (χ (‖x‖ ^ 2)) (deriv χ (‖x‖ ^ 2)) x
        (u₁ x) (u₂ x) (∇ u₁ x) (∇ u₂ x)
      rw [← complex_sq_norm_eq (w x)] at hyoung
      have hyoung_eps := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hyoung) hb_nn
      have hM_cut : epsCut ε (‖w x‖ ^ 2) * M_fn x ≤ M_fn x :=
        mul_le_of_le_one_left (hM_nn x) (epsCut_le_one _ _)
      simp only [g_eps, Set.indicator_of_mem hx, M_fn] at hM_cut ⊢
      dsimp only [G] at hyoung_eps ⊢; linarith
    have hint_le : ∫ x in (closure D)ᶜ, g_eps x ≤ M_R := by
      have h1 := setIntegral_mono_on hg_int.integrableOn
        (hdiv_int.integrableOn.add hM_int) hopen.measurableSet hpt_le
      simp only [Pi.add_apply] at h1
      rwa [integral_add hdiv_int.integrableOn hM_int, hdiv_compl_int, zero_add] at h1
    have hg_nn : ∀ x, 0 ≤ g_eps x := fun x ↦ by
      by_cases hxc : x ∈ (closure D)ᶜ
      · simp only [g_eps, Set.indicator_of_mem hxc]
        have := epsCut_nonneg ε (‖w x‖ ^ 2); positivity
      · simp [g_eps, hxc]
    have hball_le : ∫ x in S, g_eps x ≤ ∫ x in (closure D)ᶜ, g_eps x :=
      setIntegral_mono_set hg_int.integrableOn (Eventually.of_forall hg_nn)
        (sdiff_subset_compl (Metric.ball (0 : E3) R) (closure D)).eventuallySubset
    have hcongr : ∫ x in S, epsCut ε (‖w x‖ ^ 2) * G x = 2 * ∫ x in S, g_eps x := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun hS_meas fun x hx ↦ ?_
      have hx_norm : ‖x‖ ^ 2 ≤ R ^ 2 := by
        have := mem_ball_zero_iff.mp hx.1; nlinarith [norm_nonneg x]
      simp only [g_eps, Set.indicator_of_mem (mem_compl hx.2), hχ_one (‖x‖ ^ 2) hx_norm,
        one_pow, mul_one]; ring
    linarith
  let W : Set E3 := S ∩ {x | w x ≠ 0}
  have hW_meas : MeasurableSet W := measurableSet_ball_sdiff_closure_inter_ne R hw_diff
  have hG_meas_S : AEStronglyMeasurable G (volume.restrict S) :=
    (hG_cont.mono (sdiff_subset_compl _ _)).aestronglyMeasurable hS_meas
  have hG_meas_W : AEStronglyMeasurable G (volume.restrict W) :=
    (hG_cont.mono (inter_subset_left.trans (sdiff_subset_compl _ _))).aestronglyMeasurable hW_meas
  have hw_meas_S : AEStronglyMeasurable w (volume.restrict S) :=
    (hw_cont.mono ((sdiff_subset_compl _ _).trans
      (compl_subset_compl.mpr interior_subset_closure))).aestronglyMeasurable hS_meas
  let seq : ℕ → E3 → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (epsCut (n + 1 : ℝ)⁻¹ (‖w x‖ ^ 2) * G x)
  have hseq_meas : ∀ n, AEMeasurable (seq n) (volume.restrict S) := fun n ↦
    (((epsCut_contDiff _).continuous.measurable.comp_aemeasurable
      (hw_meas_S.norm.pow 2).aemeasurable).mul hG_meas_S.aemeasurable).ennreal_ofReal
  have hseq_mono : Monotone seq := fun m n hmn x ↦ ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (epsCut_monotone (sq_nonneg _) hmn) (by dsimp [G]; positivity))
  let lim_fn : E3 → ℝ≥0∞ := W.indicator (fun y ↦ ENNReal.ofReal (G y))
  have hseq_tendsto : ∀ x ∈ S, Tendsto (fun n ↦ seq n x) atTop (𝓝 (lim_fn x)) := fun x hxS ↦ by
    by_cases hx : w x = 0
    · simp [lim_fn, Set.indicator_of_notMem (fun h : x ∈ W ↦ h.2 hx), seq, hx, epsCut_zero]
    · have hcut := epsCut_tendsto (sq_nonneg ‖w x‖)
      rw [ite_eq_right_iff.mpr fun h ↦
        False.elim ((sq_pos_iff.mpr (norm_ne_zero_iff.mpr hx)).ne' h)] at hcut
      have hxW : x ∈ W := ⟨hxS, hx⟩
      dsimp only [lim_fn]; rw [Set.indicator_of_mem hxW]
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa using hcut.mul tendsto_const_nhds)).congr fun _ ↦ rfl
  have hmct := lintegral_tendsto_of_tendsto_of_monotone hseq_meas
    (Eventually.of_forall fun x m n hmn ↦ hseq_mono hmn x)
    (ae_restrict_of_forall_mem hS_meas hseq_tendsto)
  have hseq_int_le : ∀ n, ∫⁻ x in S, seq n x ≤ ENNReal.ofReal (2 * M_R) := fun n ↦ by
    have hε : 0 < (n + 1 : ℝ)⁻¹ := by positivity
    have hfun_int : IntegrableOn
        ((closure D)ᶜ.indicator (fun x ↦ epsCut (n + 1 : ℝ)⁻¹ (‖w x‖ ^ 2) * G x)) S volume :=
      ((continuous_indicator_epsCut_real hD_open hw_cont hw_bdry hε
        hG_cont).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E3) R)).mono_set (sdiff_subset.trans ball_subset_closedBall)
    have hint_S := hfun_int.congr_fun (fun x hx ↦ Set.indicator_of_mem (mem_compl hx.2) _) hS_meas
    rw [← ofReal_integral_eq_lintegral_ofReal hint_S
      (Eventually.of_forall fun x ↦ mul_nonneg (epsCut_nonneg _ _) (by dsimp [G]; positivity))]
    exact ENNReal.ofReal_le_ofReal (hbound_eps _ hε)
  have hlim_eq : ∫⁻ x in S, lim_fn x = ∫⁻ x in W, ENNReal.ofReal (G x) := by
    rw [setLIntegral_indicator hW_meas, inter_eq_self_of_subset_left inter_subset_left]
  refine ⟨hG_meas_W, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, show (∫⁻ x in W, ‖G x‖ₑ ∂volume) =
      ∫⁻ x in W, ENNReal.ofReal (G x) from lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by dsimp [G]; positivity)], ← hlim_eq]
  exact lt_of_le_of_lt (le_of_tendsto hmct (Eventually.of_forall hseq_int_le)) ENNReal.ofReal_lt_top

/-! ### Vanishing of radial radiation flux and Sommerfeld energy decay -/

private lemma divergence_currentFlux_at {k : ℝ} {w : E3 → ℂ} {D : Set E3}
    (hw_diff : ContDiffOn ℝ 2 w (closure D)ᶜ)
    (hw_pde : ∀ x ∈ (closure D)ᶜ, Δ w x + ((k : ℂ) ^ 2) * w x = 0)
    {x : E3} (hx : x ∈ (closure D)ᶜ) :
    let u₁ : E3 → ℝ := fun y ↦ (w y).re
    let u₂ : E3 → ℝ := fun y ↦ (w y).im
    divergence (fun y ↦ u₁ y • ∇ u₂ y - u₂ y • ∇ u₁ y) x = 0 := by
  intro u₁ u₂
  have hopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
  have hw_at := hw_diff.contDiffAt (hopen.mem_nhds hx)
  have hu₁_at : ContDiffAt ℝ 2 u₁ x := Complex.reCLM.contDiff.contDiffAt.comp x hw_at
  have hu₂_at : ContDiffAt ℝ 2 u₂ x := Complex.imCLM.contDiff.contDiffAt.comp x hw_at
  rw [divergence_sub_at ((hu₁_at.differentiableAt (by norm_num)).fun_smul
      (differentiableAt_gradient hu₂_at))
      ((hu₂_at.differentiableAt (by norm_num)).fun_smul (differentiableAt_gradient hu₁_at)),
    divergence_smul_gradient_at (hu₁_at.differentiableAt (by norm_num)) hu₂_at,
    divergence_smul_gradient_at (hu₂_at.differentiableAt (by norm_num)) hu₁_at,
    real_inner_comm (∇ u₁ x) (∇ u₂ x)]
  obtain ⟨hΔ₁, hΔ₂⟩ := laplacian_re_im_of_helmholtz hopen hw_diff hw_pde hx
  rw [hΔ₁, hΔ₂]; dsimp only [u₁, u₂]; ring

private lemma abs_inner_energy_current_le (u₁ u₂ : ℝ) (g₁ g₂ : E3) :
    |⟪u₁ • g₁ + u₂ • g₂, u₁ • g₂ - u₂ • g₁⟫_ℝ| ≤
      (u₁ ^ 2 + u₂ ^ 2) * (‖g₁‖ ^ 2 + ‖g₂‖ ^ 2) := by
  have hV : ‖u₁ • g₁ + u₂ • g₂‖ ≤ |u₁| * ‖g₁‖ + |u₂| * ‖g₂‖ :=
    (norm_add_le _ _).trans (by simp [norm_smul])
  have hJ : ‖u₁ • g₂ - u₂ • g₁‖ ≤ |u₁| * ‖g₂‖ + |u₂| * ‖g₁‖ :=
    (norm_sub_le _ _).trans (by simp [norm_smul])
  have hcs := (abs_real_inner_le_norm (u₁ • g₁ + u₂ • g₂) (u₁ • g₂ - u₂ • g₁)).trans
    (mul_le_mul hV hJ (norm_nonneg _) (by positivity))
  have hsq₁ : 2 * (|u₁| * |u₂|) ≤ u₁ ^ 2 + u₂ ^ 2 := by
    simpa [sq_abs, mul_assoc] using two_mul_le_add_sq |u₁| |u₂|
  have hsq₂ : 2 * (‖g₁‖ * ‖g₂‖) ≤ ‖g₁‖ ^ 2 + ‖g₂‖ ^ 2 := by
    simpa [mul_assoc] using two_mul_le_add_sq ‖g₁‖ ‖g₂‖
  have h1 : 2 * ((|u₁| * ‖g₁‖ + |u₂| * ‖g₂‖) * (|u₁| * ‖g₂‖ + |u₂| * ‖g₁‖)) =
      (u₁ ^ 2 + u₂ ^ 2) * (2 * (‖g₁‖ * ‖g₂‖)) + (2 * (|u₁| * |u₂|)) * (‖g₁‖ ^ 2 + ‖g₂‖ ^ 2) := by
    rw [← sq_abs u₁, ← sq_abs u₂]; ring
  linarith [mul_le_mul_of_nonneg_left hsq₂ (by positivity : 0 ≤ u₁ ^ 2 + u₂ ^ 2),
    mul_le_mul_of_nonneg_right hsq₁ (by positivity : 0 ≤ ‖g₁‖ ^ 2 + ‖g₂‖ ^ 2)]

private lemma integral_toSphere_neg (f : E3 → ℝ) :
    ∫ θ : Metric.sphere (0 : E3) 1, f (-(θ : E3)) ∂(volume : Measure E3).toSphere =
      ∫ θ : Metric.sphere (0 : E3) 1, f (θ : E3) ∂(volume : Measure E3).toSphere := by
  let negIso : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.neg ℝ
  have hmem : ∀ x ∈ Metric.sphere (0 : E3) 1, negIso x ∈ Metric.sphere (0 : E3) 1 :=
    fun x hx ↦ by simpa [negIso] using hx
  let g : Metric.sphere (0 : E3) 1 → Metric.sphere (0 : E3) 1 := Subtype.map negIso hmem
  have hg_inv : Function.Involutive g := fun θ ↦ Subtype.ext (neg_neg (θ : E3))
  let e : Metric.sphere (0 : E3) 1 ≃ᵐ Metric.sphere (0 : E3) 1 :=
    { toFun := g, invFun := g, left_inv := hg_inv, right_inv := hg_inv
      measurable_toFun := (negIso.continuous.subtype_map hmem).measurable
      measurable_invFun := (negIso.continuous.subtype_map hmem).measurable }
  have hmap : (volume : Measure E3).toSphere.map e = (volume : Measure E3).toSphere := by
    change (volume : Measure E3).toSphere.map g = (volume : Measure E3).toSphere
    rw [LinearIsometryEquiv.map_toSphere negIso volume, show (negIso : E3 → E3) = Neg.neg from rfl,
      (Measure.measurePreserving_neg (volume : Measure E3)).map_eq]
  have hcoe : ∀ θ : Metric.sphere (0 : E3) 1, (e θ : E3) = -(θ : E3) := fun _ ↦ rfl
  simpa [hcoe] using (MeasurePreserving.mk e.measurable hmap).integral_comp'
    (fun θ : Metric.sphere (0 : E3) 1 ↦ f (θ : E3))

private lemma integral_toSphere_eq_zero_of_odd {f : E3 → ℝ} (hodd : ∀ θ, f (-θ) = -f θ) :
    ∫ θ : Metric.sphere (0 : E3) 1, f (θ : E3) ∂(volume : Measure E3).toSphere = 0 := by
  have h : ∫ θ : Metric.sphere (0 : E3) 1, f (θ : E3) ∂(volume : Measure E3).toSphere =
      -∫ θ : Metric.sphere (0 : E3) 1, f (θ : E3) ∂(volume : Measure E3).toSphere := by
    rw [← integral_neg]; simp_rw [← hodd]; exact (integral_toSphere_neg f).symm
  linarith

private def radialEta (r δ s : ℝ) : ℝ := 1 - Real.smoothTransition ((s - (r ^ 2 - δ)) / (2 * δ))

private lemma radialEta_contDiff (r δ : ℝ) : ContDiff ℝ ∞ (radialEta r δ) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (2 * δ)))

private lemma radialEta_abs_le_one (r δ s : ℝ) : |radialEta r δ s| ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg ((s - (r ^ 2 - δ)) / (2 * δ))
  have h1 := Real.smoothTransition.le_one ((s - (r ^ 2 - δ)) / (2 * δ))
  rw [abs_le]; constructor <;> dsimp only [radialEta] <;> linarith

private lemma radialEta_zero_of_ge {r δ s : ℝ} (hδ : 0 < δ) (hs : r ^ 2 + δ ≤ s) :
    radialEta r δ s = 0 := by
  have hge : 1 ≤ (s - (r ^ 2 - δ)) / (2 * δ) := (one_le_div (by positivity)).mpr (by linarith)
  simp [radialEta, Real.smoothTransition.one_of_one_le hge]

private lemma radialEta_one_of_le {r δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ r ^ 2 - δ) :
    radialEta r δ s = 1 := by
  have hle : (s - (r ^ 2 - δ)) / (2 * δ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  simp [radialEta, Real.smoothTransition.zero_of_nonpos hle]

private lemma radialEta_deriv_eq (r δ t : ℝ) :
    deriv (radialEta r δ) t =
      -(2 * δ)⁻¹ * deriv Real.smoothTransition ((t - (r ^ 2 - δ)) / (2 * δ)) := by
  have htr := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((t - (r ^ 2 - δ)) / (2 * δ))
  have haff : HasDerivAt (fun u : ℝ ↦ (u - (r ^ 2 - δ)) / (2 * δ)) (2 * δ)⁻¹ t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const _).div_const (2 * δ)
  have hsub := (hasDerivAt_const t (1 : ℝ)).fun_sub (htr.hasDerivAt.comp t haff)
  change HasDerivAt (radialEta r δ) (0 - deriv Real.smoothTransition ((t - (r ^ 2 - δ)) / (2 * δ)) *
    (2 * δ)⁻¹) t at hsub
  rw [hsub.deriv]; ring

private lemma radialEta_deriv_nonpos {r δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    deriv (radialEta r δ) t ≤ 0 := by
  rw [radialEta_deriv_eq]
  nlinarith [Real.smoothTransition.monotone.deriv_nonneg (x := (t - (r ^ 2 - δ)) / (2 * δ)),
    inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * δ)]

private lemma radialEta_deriv_of_lt {r δ t : ℝ} (hδ : 0 < δ) (ht : t < r ^ 2 - δ) :
    deriv (radialEta r δ) t = 0 := by
  have hlt : (t - (r ^ 2 - δ)) / (2 * δ) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  simp [radialEta_deriv_eq, Real.smoothTransition.deriv_of_nonpos hlt.le]

private lemma radialEta_deriv_of_gt {r δ t : ℝ} (hδ : 0 < δ) (ht : r ^ 2 + δ < t) :
    deriv (radialEta r δ) t = 0 := by
  have hgt : 1 < (t - (r ^ 2 - δ)) / (2 * δ) := (one_lt_div (by positivity)).mpr (by linarith)
  simp [radialEta_deriv_eq, Real.smoothTransition.deriv_of_one_le hgt.le]

private lemma continuousOn_currentFlux {D : Set E3} {w : E3 → ℂ}
    (hw_diff : ContDiffOn ℝ 2 w (closure D)ᶜ) :
    ContinuousOn
      (fun x ↦ (w x).re • ∇ (fun y ↦ (w y).im) x - (w x).im • ∇ (fun y ↦ (w y).re) x)
      (closure D)ᶜ := by
  obtain ⟨hg₁, hg₂⟩ := contDiffOn_grad_re_im isClosed_closure.isOpen_compl hw_diff
  exact ((Complex.reCLM.continuous.comp_continuousOn hw_diff.continuousOn).smul
    hg₂.continuousOn).sub
    ((Complex.imCLM.continuous.comp_continuousOn hw_diff.continuousOn).smul hg₁.continuousOn)

private lemma continuous_cutoff_currentFlux {D : Set E3} {a₀ r δ : ℝ}
    (hR₀ : closure D ⊆ Metric.ball 0 a₀) (hδ : 0 < δ) (hδ_1 : δ < r ^ 2 - a₀ ^ 2)
    {w : E3 → ℂ} (hw_diff : ContDiffOn ℝ 2 w (closure D)ᶜ) :
    let J : E3 → E3 :=
      fun x ↦ (w x).re • ∇ (fun y ↦ (w y).im) x - (w x).im • ∇ (fun y ↦ (w y).re) x
    Continuous (fun x : E3 ↦ 2 * deriv (radialEta r δ) (‖x‖ ^ 2) * ⟪x, J x⟫_ℝ) := by
  intro J; rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ (closure D)ᶜ
  · exact ((continuous_const.mul (((radialEta_contDiff r δ).continuous_deriv (by simp)).comp
      (continuous_norm.pow 2))).continuousOn.mul (continuous_id.continuousOn.inner
      (continuousOn_currentFlux hw_diff))).continuousAt (isClosed_closure.isOpen_compl.mem_nhds hx)
  · have hx_norm : ‖x‖ < a₀ := mem_ball_zero_iff.mp (hR₀ (not_notMem.mp hx))
    have hsq : ‖x‖ ^ 2 < r ^ 2 - δ := by nlinarith [norm_nonneg x]
    have hev : (fun y : E3 ↦ 2 * deriv (radialEta r δ) (‖y‖ ^ 2) * ⟪y, J y⟫_ℝ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds hsq] with
        y (hy : ‖y‖ ^ 2 < r ^ 2 - δ)
      simp [radialEta_deriv_of_lt hδ hy]
    exact continuousAt_const.congr hev.symm

private lemma continuousAt_sphere_currentFlux {D : Set E3} {a₀ s₀ : ℝ}
    (ha₀ : 0 ≤ a₀) (hs₀ : a₀ < s₀) {w : E3 → ℂ}
    (hw_diff : ContDiffOn ℝ 2 w (closure D)ᶜ) (hR₀ : closure D ⊆ Metric.ball 0 a₀) :
    let J : E3 → E3 :=
      fun x ↦ (w x).re • ∇ (fun y ↦ (w y).im) x - (w x).im • ∇ (fun y ↦ (w y).re) x
    ContinuousAt
      (fun s : ℝ ↦
        ∫ θ : Metric.sphere (0 : E3) 1,
          ⟪(θ : E3), J (s • (θ : E3))⟫_ℝ ∂(volume : Measure E3).toSphere) s₀ := by
  intro J
  let r₁ : ℝ := (a₀ + s₀) / 2
  let r₂ : ℝ := s₀ + 1
  have hr₁ : a₀ < r₁ ∧ r₁ < s₀ := ⟨by dsimp [r₁]; linarith, by dsimp [r₁]; linarith⟩
  have hr₂ : s₀ < r₂ := by dsimp [r₂]; linarith
  let A : Set E3 := Metric.closedBall 0 r₂ \ Metric.ball 0 r₁
  have hA_sub : A ⊆ (closure D)ᶜ := fun x hx hxd ↦ by
    linarith [mem_ball_zero_iff.mp (hR₀ hxd), not_lt.mp (mem_ball_zero_iff.not.mp hx.2), hr₁.1]
  have hJ_cont : ContinuousOn J (closure D)ᶜ := continuousOn_currentFlux hw_diff
  obtain ⟨B, hB⟩ := ((isCompact_closedBall 0 r₂).diff isOpen_ball).exists_bound_of_continuousOn
    (hJ_cont.mono hA_sub)
  have hmemA : ∀ s ∈ Ioo r₁ r₂, ∀ θ : Metric.sphere (0 : E3) 1, s • (θ : E3) ∈ A := fun s hs θ ↦ by
    have hnorm : ‖s • (θ : E3)‖ = s := by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one,
        Real.norm_of_nonneg (by linarith [ha₀, hr₁.1, hs.1])]
    exact ⟨mem_closedBall_zero_iff.mpr (by rw [hnorm]; exact hs.2.le),
      fun h ↦ by linarith [mem_ball_zero_iff.mp h, hs.1]⟩
  have hnhds : Ioo r₁ r₂ ∈ 𝓝 s₀ := Ioo_mem_nhds hr₁.2 hr₂
  refine continuousAt_of_dominated (bound := fun _ ↦ max B 0) ?_ ?_ (integrable_const _) ?_
  · refine eventually_of_mem hnhds fun s hs ↦ (continuous_subtypeVal.inner (hJ_cont.comp_continuous
      (continuous_const.fun_smul continuous_subtypeVal) fun θ ↦
        hA_sub (hmemA s hs θ))).aestronglyMeasurable
  · refine eventually_of_mem hnhds fun s hs ↦ ae_of_all _ fun θ ↦ ?_
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_eq_of_mem_sphere θ, one_mul]
    exact (hB _ (hmemA s hs θ)).trans (le_max_left _ _)
  · refine ae_of_all _ fun θ ↦ continuousAt_const.inner ((hJ_cont.continuousAt
      (isClosed_closure.isOpen_compl.mem_nhds (hA_sub (hmemA s₀ ⟨hr₁.2, hr₂⟩ θ)))).comp_of_eq
      ((continuous_id.fun_smul continuous_const).continuousAt (x := s₀)) rfl)

private lemma integral_ball_deriv_cutoff_currentFlux_eq_zero
    {D : Set E3} (hD_open : IsOpen D)
    {k a₀ r δ : ℝ} (ha₀ : 0 ≤ a₀) (hR₀ : closure D ⊆ Metric.ball 0 a₀) (hr : a₀ < r)
    (hδ_pos : 0 < δ) (hδ_1 : δ < r ^ 2 - a₀ ^ 2) (hδ_2 : δ < 1)
    {w : E3 → ℂ} (hw_cont : ContinuousOn w (interior D)ᶜ)
    (hw_diff : ContDiffOn ℝ 2 w (closure D)ᶜ)
    (hw_pde : ∀ x ∈ (closure D)ᶜ, Δ w x + ((k : ℂ) ^ 2) * w x = 0)
    (hw_bdry : ∀ x ∈ frontier D, w x = 0) :
    let J : E3 → E3 :=
      fun x ↦ (w x).re • ∇ (fun y ↦ (w y).im) x - (w x).im • ∇ (fun y ↦ (w y).re) x
    ∫ x in Metric.ball 0 (r + 1), 2 * deriv (radialEta r δ) (‖x‖ ^ 2) * ⟪x, J x⟫_ℝ = 0 := by
  intro J
  let u₁ : E3 → ℝ := fun y ↦ (w y).re
  let u₂ : E3 → ℝ := fun y ↦ (w y).im
  let V : E3 → E3 := fun y ↦ u₁ y • ∇ u₁ y + u₂ y • ∇ u₂ y
  have hr_pos : 0 < r := lt_of_le_of_lt ha₀ hr
  have hopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
  have hη_cd : ContDiff ℝ ∞ (radialEta r δ) := radialEta_contDiff r δ
  obtain ⟨hg₁_cd1, hg₂_cd1⟩ := contDiffOn_grad_re_im hopen hw_diff
  have hJ_cd1 : ContDiffOn ℝ 1 J (closure D)ᶜ :=
    (((Complex.reCLM.contDiff.comp_contDiffOn hw_diff).of_le one_le_two).smul hg₂_cd1).sub
      (((Complex.imCLM.contDiff.comp_contDiffOn hw_diff).of_le one_le_two).smul hg₁_cd1)
  let S : Set E3 := Metric.ball 0 (r + 1) \ closure D
  have hS_meas : MeasurableSet S := measurableSet_ball.diff isClosed_closure.measurableSet
  have hS_sub : S ⊆ (closure D)ᶜ := sdiff_subset_compl _ _
  let T0 : E3 → ℝ := fun x ↦ 2 * deriv (radialEta r δ) (‖x‖ ^ 2) * ⟪x, J x⟫_ℝ
  have hT0_cl : ∀ x ∈ closure D, T0 x = 0 := fun x hx ↦ by
    have hx_norm : ‖x‖ < a₀ := mem_ball_zero_iff.mp (hR₀ hx)
    simp [T0, radialEta_deriv_of_lt hδ_pos (by nlinarith [norm_nonneg x] : ‖x‖ ^ 2 < r ^ 2 - δ)]
  have hT0_cont : Continuous T0 := continuous_cutoff_currentFlux hR₀ hδ_pos hδ_1 hw_diff
  have hT0_int : IntegrableOn T0 S volume :=
    (hT0_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (r + 1))).mono_set
      (sdiff_subset.trans ball_subset_closedBall)
  have hw_cS : ContinuousOn w S :=
    hw_cont.mono (hS_sub.trans (compl_subset_compl.mpr interior_subset_closure))
  let A : ℕ → E3 → ℝ := fun n x ↦ epsCut (n + 1 : ℝ)⁻¹ (‖w x‖ ^ 2) * T0 x
  let B : ℕ → E3 → ℝ := fun n x ↦
    radialEta r δ (‖x‖ ^ 2) * (2 * deriv (epsCut (n + 1 : ℝ)⁻¹) (‖w x‖ ^ 2) * ⟪V x, J x⟫_ℝ)
  have heps_eq : ∀ n : ℕ, IntegrableOn (B n) S volume ∧
      (∫ x in S, A n x) + (∫ x in S, B n x) = 0 := fun n ↦ by
    have hε : 0 < (n + 1 : ℝ)⁻¹ := by positivity
    let ρx : E3 → ℝ := fun x ↦ radialEta r δ (‖x‖ ^ 2)
    let G : E3 → E3 := (closure D)ᶜ.indicator (fun x ↦ epsCut (n + 1 : ℝ)⁻¹ (‖w x‖ ^ 2) •
      (ρx x • J x))
    have hη_cd1 : ContDiff ℝ 1 ρx := (hη_cd.of_le (by simp)).comp (contDiff_norm_sq ℝ)
    obtain ⟨hG_cd1, hG_cl⟩ := contDiff_one_indicator_epsCut hD_open hw_cont hw_bdry hε
      (hη_cd1.contDiffOn.smul hJ_cd1) hw_diff
    have hG_out : ∀ x : E3, r + 1 ≤ ‖x‖ → G =ᶠ[𝓝 x] 0 := fun x hx ↦ by
      refine eventually_of_mem ((isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds
        (by nlinarith [hr_pos, hδ_2] : r ^ 2 + δ < ‖x‖ ^ 2)) fun (y : E3) hy ↦ ?_
      change r ^ 2 + δ < ‖y‖ ^ 2 at hy
      by_cases hyc : y ∈ (closure D)ᶜ
      · simp [G, ρx, hyc, radialEta_zero_of_ge hδ_pos hy.le]
      · simp [G, hyc]
    have hG_cpt : HasCompactSupport G :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r + 1)) fun x hx ↦ by
        by_contra hnot
        exact hx (hG_out x (not_le.mp (mem_closedBall_zero_iff.not.mp hnot)).le).eq_of_nhds
    obtain ⟨hdiv_int, hdiv_zero⟩ := integral_divergence_eq_zero_of_hasCompactSupport hG_cd1 hG_cpt
    have hdiv_S_zero : ∫ x in S, divergence G x = 0 := by
      rw [← hdiv_zero]; refine setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun x hx ↦
        divergence_eq_zero_of_eventuallyEq_zero ?_
      by_cases hxb : x ∈ Metric.ball 0 (r + 1)
      · exact hG_cl x (by simpa [S, hxb] using hx)
      · exact hG_out x (not_lt.mp (mem_ball_zero_iff.not.mp hxb))
    have hdiv_split : ∀ x ∈ S, divergence G x = A n x + B n x := fun x hxS ↦ by
      have hx : x ∈ (closure D)ᶜ := hS_sub hxS
      have hw_da := (hw_diff.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by norm_num)
      have hJ_at := (hJ_cd1.contDiffAt (hopen.mem_nhds hx)).differentiableAt one_ne_zero
      have hdiv_val : divergence G x = _ := divergence_indicator_epsCut_smul_at (W := J) (ρ := ρx)
        (ε := (n + 1 : ℝ)⁻¹) hx hw_da (hη_cd1.differentiable one_ne_zero x) hJ_at
      have hgrad_a : ∇ ρx x = (2 * deriv (radialEta r δ) (‖x‖ ^ 2)) • x :=
        gradient_comp_norm_sq (hη_cd.differentiable (by simp) _)
      rw [hdiv_val, hgrad_a, real_inner_smul_left,
        divergence_currentFlux_at hw_diff hw_pde hx, mul_zero, add_zero]
      dsimp only [A, B, T0, ρx]; ring
    have hA_int : IntegrableOn (A n) S volume := by
      refine hT0_int.norm.mono ((((epsCut_contDiff _).continuous.comp_continuousOn
        (hw_cS.norm.pow 2)).mul hT0_cont.continuousOn).aestronglyMeasurable hS_meas)
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [A]; rw [Real.norm_eq_abs, abs_mul, norm_norm, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (by rw [abs_of_nonneg (epsCut_nonneg _ _)]; exact epsCut_le_one _ _)
    have hB_int : IntegrableOn (B n) S volume :=
      (hdiv_int.integrableOn.sub hA_int).congr_fun (fun x hx ↦ by
        change divergence G x - A n x = B n x; rw [hdiv_split x hx]; ring) hS_meas
    refine ⟨hB_int, ?_⟩
    rw [← hdiv_S_zero, setIntegral_congr_fun hS_meas hdiv_split, integral_add hA_int hB_int]
  have hA_lim : Tendsto (fun n : ℕ ↦ ∫ x in S, A n x) atTop (𝓝 (∫ x in S, T0 x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖T0 x‖) (fun n ↦
      (((epsCut_contDiff _).continuous.comp_continuousOn (hw_cS.norm.pow 2)).mul
        hT0_cont.continuousOn).aestronglyMeasurable hS_meas) hT0_int.norm
      (fun n ↦ ae_of_all _ fun x ↦ by
        dsimp only [A]; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (by rw [abs_of_nonneg (epsCut_nonneg _ _)]; exact epsCut_le_one _ _))
      (ae_of_all _ fun x ↦ ?_)
    by_cases hwx : w x = 0
    · simp [A, T0, J, hwx, epsCut_zero]
    · have hcut := epsCut_tendsto (sq_nonneg ‖w x‖)
      rw [ite_eq_right_iff.mpr fun h ↦
        False.elim ((sq_pos_iff.mpr (norm_ne_zero_iff.mpr hwx)).ne' h)] at hcut
      simpa [A] using hcut.mul_const (T0 x)
  let W : Set E3 := S ∩ {x | w x ≠ 0}
  have hW_meas : MeasurableSet W := measurableSet_ball_sdiff_closure_inter_ne (r + 1) hw_diff
  have hgrad_int := integrableOn_sq_norm_gradient_of_exteriorHelmholtz hD_open
    (Metric.isBounded_ball.subset (subset_closure.trans hR₀)) hw_cont hw_diff hw_pde hw_bdry (r + 1)
  obtain ⟨C_tr, hC_tr, hderiv_le⟩ := abs_deriv_epsCut_mul_self_le
  have hB_lim : Tendsto (fun n : ℕ ↦ ∫ x in S, B n x) atTop (𝓝 0) := by
    have hSW_eq : ∀ n : ℕ, ∫ x in S, B n x = ∫ x in W, B n x := fun n ↦ by
      have h0 : ∫ x in S \ W, B n x = 0 := setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        simp [B, by_contra fun hne ↦ hx.2 ⟨hx.1, hne⟩, deriv_epsCut_zero]
      rw [← union_sdiff_cancel (inter_subset_left : W ⊆ S),
        setIntegral_union disjoint_sdiff_self_right (hS_meas.diff hW_meas)
          ((heps_eq n).1.mono_set inter_subset_left) ((heps_eq n).1.mono_set sdiff_subset),
        h0, add_zero]
    simp_rw [hSW_eq]; rw [← integral_zero (μ := volume.restrict W) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (4 * C_tr) * (‖∇ u₁ x‖ ^ 2 + ‖∇ u₂ x‖ ^ 2))
      (fun n ↦ ((heps_eq n).1.mono_set inter_subset_left).aestronglyMeasurable)
      (hgrad_int.const_mul (4 * C_tr)) (fun n ↦ ae_restrict_of_forall_mem hW_meas fun x _ ↦ ?_)
      (ae_restrict_of_forall_mem hW_meas fun x hxW ↦ ?_)
    · have h1 := radialEta_abs_le_one r δ (‖x‖ ^ 2)
      have h2 := abs_inner_energy_current_le (u₁ x) (u₂ x) (∇ u₁ x) (∇ u₂ x)
      rw [← complex_sq_norm_eq (w x)] at h2
      have h3 := hderiv_le _ (by positivity : 0 < (n + 1 : ℝ)⁻¹) _ (sq_nonneg ‖w x‖)
      have hmul : |deriv (epsCut (n + 1 : ℝ)⁻¹) (‖w x‖ ^ 2)| * |⟪V x, J x⟫_ℝ| ≤
          (2 * C_tr) * (‖∇ u₁ x‖ ^ 2 + ‖∇ u₂ x‖ ^ 2) := by
        calc |deriv (epsCut (n + 1 : ℝ)⁻¹) (‖w x‖ ^ 2)| * |⟪V x, J x⟫_ℝ|
            ≤ |deriv (epsCut (n + 1 : ℝ)⁻¹) (‖w x‖ ^ 2)| *
                (‖w x‖ ^ 2 * (‖∇ u₁ x‖ ^ 2 + ‖∇ u₂ x‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ = |deriv (epsCut (n + 1 : ℝ)⁻¹) (‖w x‖ ^ 2) * ‖w x‖ ^ 2| *
                (‖∇ u₁ x‖ ^ 2 + ‖∇ u₂ x‖ ^ 2) := by
              rw [← mul_assoc, abs_mul, abs_of_nonneg (sq_nonneg ‖w x‖)]
          _ ≤ (2 * C_tr) * (‖∇ u₁ x‖ ^ 2 + ‖∇ u₂ x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
      simp only [B, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
      nlinarith [mul_nonneg (abs_nonneg (deriv (epsCut (n + 1 : ℝ)⁻¹) (‖w x‖ ^ 2)))
        (abs_nonneg ⟪V x, J x⟫_ℝ)]
    · exact tendsto_const_nhds.congr' ((deriv_epsCut_eventually_zero
        (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hxW.2))).mono fun n hn ↦ by simp [B, hn])
  have hS_zero : ∫ x in S, T0 x = 0 := tendsto_nhds_unique (by simpa using hA_lim.add hB_lim)
    (tendsto_const_nhds.congr fun n ↦ (heps_eq n).2.symm)
  have hball_eq : Metric.ball (0 : E3) (r + 1) = S ∪ (Metric.ball 0 (r + 1) ∩ closure D) := by
    ext x; simp only [S, mem_union, Set.mem_sdiff, mem_inter_iff]; tauto
  have hcl_zero : ∫ x in Metric.ball (0 : E3) (r + 1) ∩ closure D, T0 x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hT0_cl x hx.2
  rw [hball_eq, setIntegral_union (disjoint_sdiff_self_left.mono_right inter_subset_right)
    (measurableSet_ball.inter isClosed_closure.measurableSet) hT0_int
    ((hT0_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (r + 1))).mono_set
      (inter_subset_left.trans ball_subset_closedBall)), hS_zero, hcl_zero, add_zero]

private lemma integral_sphere_radiationFlux_eq_zero_of_pos
    {D : Set E3} (hD_open : IsOpen D)
    {k a₀ r : ℝ} (ha₀ : 0 ≤ a₀) (hR₀ : closure D ⊆ Metric.ball 0 a₀) (hr : a₀ < r)
    {w : E3 → ℂ} (hw_cont : ContinuousOn w (interior D)ᶜ)
    (hw_diff : ContDiffOn ℝ 2 w (closure D)ᶜ)
    (hw_pde : ∀ x ∈ (closure D)ᶜ, Δ w x + ((k : ℂ) ^ 2) * w x = 0)
    (hw_bdry : ∀ x ∈ frontier D, w x = 0) :
    (∫ θ : Metric.sphere (0 : E3) 1,
      ((w (r • (θ : E3))).re * ⟪(θ : E3), ∇ (fun y ↦ (w y).im) (r • (θ : E3))⟫_ℝ -
        (w (r • (θ : E3))).im * ⟪(θ : E3), ∇ (fun y ↦ (w y).re) (r • (θ : E3))⟫_ℝ)
      ∂(volume : Measure E3).toSphere) = 0 := by
  let J : E3 → E3 :=
    fun x ↦ (w x).re • ∇ (fun y ↦ (w y).im) x - (w x).im • ∇ (fun y ↦ (w y).re) x
  have hinner_eq : ∀ (s : ℝ) (θ : Metric.sphere (0 : E3) 1), ⟪(θ : E3), J (s • (θ : E3))⟫_ℝ =
      (w (s • (θ : E3))).re * ⟪(θ : E3), ∇ (fun y ↦ (w y).im) (s • (θ : E3))⟫_ℝ -
        (w (s • (θ : E3))).im * ⟪(θ : E3), ∇ (fun y ↦ (w y).re) (s • (θ : E3))⟫_ℝ :=
    fun s θ ↦ by simp only [J, inner_sub_right, inner_smul_right]
  simp_rw [← hinner_eq]
  let Φ : ℝ → ℝ := fun s ↦ s ^ 2 *
    ∫ θ : Metric.sphere (0 : E3) 1, ⟪(θ : E3), J (s • (θ : E3))⟫_ℝ ∂(volume : Measure E3).toSphere
  have hr_pos : 0 < r := lt_of_le_of_lt ha₀ hr
  suffices hΦ_zero : Φ r = 0 from (mul_eq_zero.mp hΦ_zero).resolve_left (pow_ne_zero 2 hr_pos.ne')
  by_contra hne
  let ε : ℝ := |Φ r| / 2
  have hε : 0 < ε := by positivity
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp
    ((continuousAt_id.pow 2).mul (continuousAt_sphere_currentFlux ha₀ hr hw_diff hR₀)) ε hε
  let δ : ℝ := min ((r ^ 2 - a₀ ^ 2) / 2) (min (1 / 2) (ρ * r / 2))
  have hdiff_pos : 0 < r ^ 2 - a₀ ^ 2 := by nlinarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_1 : δ < r ^ 2 - a₀ ^ 2 := (min_le_left _ _).trans_lt (by linarith)
  have hδ_2 : δ < 1 := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hδ_3 : δ < ρ * r := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self (mul_pos hρ_pos hr_pos)))
  let wt : ℝ → ℝ := fun s ↦ -(2 * s * deriv (radialEta r δ) (s ^ 2))
  have hwt_nn : ∀ s ≥ 0, 0 ≤ wt s := fun s hs ↦
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (radialEta_deriv_nonpos hδ_pos (s ^ 2)))
  have hwt_zero_lt : ∀ s : ℝ, s ^ 2 < r ^ 2 - δ → wt s = 0 := fun s hs ↦ by
    simp [wt, radialEta_deriv_of_lt hδ_pos hs]
  have hwt_zero_gt : ∀ s : ℝ, r ^ 2 + δ < s ^ 2 → wt s = 0 := fun s hs ↦ by
    simp [wt, radialEta_deriv_of_gt hδ_pos hs]
  have hwt_int : ∫ s in Ioo 0 (r + 1), wt s = 1 := by
    have hftc : ∫ s in (0 : ℝ)..(r + 1), 2 * s * deriv (radialEta r δ) (s ^ 2) =
        radialEta r δ ((r + 1) ^ 2) - radialEta r δ (0 ^ 2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ radialEta r δ (s ^ 2)) (fun s _ ↦ ?_) ?_
      · have hd := ((radialEta_contDiff r δ).differentiable (by simp) (s ^ 2)).hasDerivAt.comp s
          ((hasDerivAt_id s).pow 2)
        rw [show (radialEta r δ ∘ (id ^ 2)) = fun t : ℝ ↦ radialEta r δ (t ^ 2) from rfl] at hd
        simpa [mul_comm, mul_assoc, pow_one] using hd
      · exact ((continuous_const.mul continuous_id).mul (((radialEta_contDiff r δ).continuous_deriv
          (by simp)).comp (continuous_id.pow 2))).intervalIntegrable _ _
    have hη0 := radialEta_one_of_le hδ_pos (by nlinarith [sq_nonneg a₀] : 0 ^ 2 ≤ r ^ 2 - δ)
    have hη1 := radialEta_zero_of_ge hδ_pos (by nlinarith : r ^ 2 + δ ≤ (r + 1) ^ 2)
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    simp only [wt, intervalIntegral.integral_neg, hftc, hη0, hη1]; ring
  have hpolar := TauCeti.setIntegral_ball_zero_eq_integral_Ioo
    (((continuous_cutoff_currentFlux hR₀ hδ_pos hδ_1 hw_diff).continuousOn.integrableOn_compact
      (μ := volume) (isCompact_closedBall (0 : E3) (r + 1))).mono_set ball_subset_closedBall)
  rw [integral_ball_deriv_cutoff_currentFlux_eq_zero hD_open ha₀ hR₀ hr hδ_pos hδ_1 hδ_2
    hw_cont hw_diff hw_pde hw_bdry] at hpolar
  have hpolar_simp : ∫ s in Ioo 0 (r + 1), s ^ (Module.finrank ℝ E3 - 1) •
      ∫ θ : Metric.sphere (0 : E3) 1,
        2 * deriv (radialEta r δ) (‖s • (θ : E3)‖ ^ 2) * ⟪s • (θ : E3), J (s • (θ : E3))⟫_ℝ
          ∂(volume : Measure E3).toSphere =
      ∫ s in Ioo 0 (r + 1), -(wt s * Φ s) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hinner_s : ∀ θ : Metric.sphere (0 : E3) 1,
        2 * deriv (radialEta r δ) (‖s • (θ : E3)‖ ^ 2) * ⟪s • (θ : E3), J (s • (θ : E3))⟫_ℝ =
          (2 * s * deriv (radialEta r δ) (s ^ 2)) * ⟪(θ : E3), J (s • (θ : E3))⟫_ℝ := fun θ ↦ by
      have hnorm : ‖s • (θ : E3)‖ ^ 2 = s ^ 2 := by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
      rw [hnorm, real_inner_smul_left]; ring
    simp_rw [hinner_s, integral_const_mul, finrank_euclideanSpace_fin]
    dsimp only [wt, Φ, smul_eq_mul]; ring
  rw [hpolar_simp, integral_neg, eq_comm, neg_eq_zero] at hpolar
  have hwt_cont : Continuous wt := ((continuous_const.fun_mul continuous_id).fun_mul
    (((radialEta_contDiff r δ).continuous_deriv (by simp)).comp
      (continuous_id.fun_pow 2))).fun_neg
  have hwtΦ_int : IntegrableOn (fun s ↦ wt s * Φ s) (Ioo 0 (r + 1)) volume := by
    have hcont : ContinuousOn (fun s ↦ wt s * Φ s) (Icc 0 (r + 1)) := fun s hs ↦ by
      by_cases hlt : s ^ 2 < r ^ 2 - δ
      · have hev : (fun t ↦ wt t * Φ t) =ᶠ[𝓝 s] 0 := by
          filter_upwards [(isOpen_lt (continuous_pow 2 : Continuous fun t : ℝ ↦ t ^ 2)
            continuous_const).mem_nhds hlt] with t ht
          simp [hwt_zero_lt t ht]
        exact (continuousAt_const.congr hev.symm).continuousWithinAt
      · have has : a₀ < s := by have := not_lt.mp hlt; nlinarith [hs.1]
        exact (hwt_cont.continuousAt.mul ((continuousAt_id.pow 2).mul
          (continuousAt_sphere_currentFlux ha₀ has hw_diff hR₀))).continuousWithinAt
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hwt_int_on : IntegrableOn wt (Ioo 0 (r + 1)) volume :=
    (hwt_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hband : ∀ s ∈ Ioo 0 (r + 1),
      wt s * (Φ r - ε) ≤ wt s * Φ s ∧ wt s * Φ s ≤ wt s * (Φ r + ε) := fun s hs ↦ by
    rcases lt_or_ge (s ^ 2) (r ^ 2 - δ) with h1 | h1
    · simp [hwt_zero_lt s h1]
    · rcases lt_or_ge (r ^ 2 + δ) (s ^ 2) with h2 | h2
      · simp [hwt_zero_gt s h2]
      · have hdist : dist s r < ρ := by
          rw [Real.dist_eq]
          have hsr : |s - r| * (s + r) ≤ δ := by
            rw [← abs_of_pos (by linarith [hs.1] : 0 < s + r), ← abs_mul,
              show (s - r) * (s + r) = s ^ 2 - r ^ 2 by ring, abs_le]
            constructor <;> linarith
          nlinarith [hs.1]
        have hΦ_lt : |Φ s - Φ r| < ε := by simpa [Real.dist_eq] using hρ hdist
        exact ⟨mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hΦ_lt).1]) (hwt_nn s hs.1.le),
          mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hΦ_lt).2]) (hwt_nn s hs.1.le)⟩
  have hmono_lo := setIntegral_mono_on (hwt_int_on.mul_const _) hwtΦ_int measurableSet_Ioo
    fun s hs ↦ (hband s hs).1
  have hmono_hi := setIntegral_mono_on hwtΦ_int (hwt_int_on.mul_const _) measurableSet_Ioo
    fun s hs ↦ (hband s hs).2
  rw [integral_mul_const, hwt_int, one_mul, hpolar] at hmono_lo hmono_hi
  have habs_le : |Φ r| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
  dsimp only [ε] at habs_le; linarith [abs_pos.mpr hne]

/-- For a solution `w` of `Δ w + k² w = 0` on `(closure D)ᶜ` continuous on `(interior D)ᶜ` and
vanishing on `frontier D`, the radial radiation flux integral over every sphere of radius `r > R₀`
enclosing `closure D` vanishes identically. -/
theorem integral_sphere_radiationFlux_eq_zero
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_open : IsOpen D) (_hD_bdd : Bornology.IsBounded D)
    {k R₀ : ℝ} (hR₀ : closure D ⊆ Metric.ball 0 R₀)
    {w : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hw_cont : ContinuousOn w (interior D)ᶜ)
    (hw_diff : ContDiffOn ℝ 2 w (closure D)ᶜ)
    (hw_pde : ∀ x ∈ (closure D)ᶜ, Δ w x + ((k : ℂ) ^ 2) * w x = 0)
    (hw_bdry : ∀ x ∈ frontier D, w x = 0)
    {r : ℝ} (hr : R₀ < r) :
    (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ((w (r • (θ : EuclideanSpace ℝ (Fin 3)))).re *
          ⟪(θ : EuclideanSpace ℝ (Fin 3)),
            ∇ (fun y ↦ (w y).im) (r • (θ : EuclideanSpace ℝ (Fin 3)))⟫_ℝ -
        (w (r • (θ : EuclideanSpace ℝ (Fin 3)))).im *
          ⟪(θ : EuclideanSpace ℝ (Fin 3)),
            ∇ (fun y ↦ (w y).re) (r • (θ : EuclideanSpace ℝ (Fin 3)))⟫_ℝ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = 0 := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hcl_empty : closure D = ∅ := by
      rwa [Metric.ball_eq_empty.mpr (by linarith), subset_empty_iff] at hR₀
    have hpos := integral_sphere_radiationFlux_eq_zero_of_pos hD_open le_rfl
      (by simp [hcl_empty] : closure D ⊆ Metric.ball 0 0) (neg_pos.mpr hr_neg)
      hw_cont hw_diff hw_pde hw_bdry
    let f : E3 → ℝ := fun θ ↦
      (w ((-r) • θ)).re * ⟪θ, ∇ (fun y ↦ (w y).im) ((-r) • θ)⟫_ℝ -
        (w ((-r) • θ)).im * ⟪θ, ∇ (fun y ↦ (w y).re) ((-r) • θ)⟫_ℝ
    have heq : (fun θ : Metric.sphere (0 : E3) 1 ↦
        (w (r • (θ : E3))).re * ⟪(θ : E3), ∇ (fun y ↦ (w y).im) (r • (θ : E3))⟫_ℝ -
          (w (r • (θ : E3))).im * ⟪(θ : E3), ∇ (fun y ↦ (w y).re) (r • (θ : E3))⟫_ℝ) =
        fun θ : Metric.sphere (0 : E3) 1 ↦ -f (-(θ : E3)) := by
      ext θ; simp only [f, show r • (θ : E3) = (-r) • (-(θ : E3)) by simp, inner_neg_left]; ring
    have hf_zero : ∫ θ : Metric.sphere (0 : E3) 1, f (θ : E3) ∂(volume : Measure E3).toSphere = 0 :=
      hpos
    rw [heq, integral_neg, integral_toSphere_neg f, hf_zero, neg_zero]
  · simp only [zero_smul]
    exact integral_toSphere_eq_zero_of_odd (f := fun θ ↦
      (w 0).re * ⟪θ, ∇ (fun y ↦ (w y).im) 0⟫_ℝ - (w 0).im * ⟪θ, ∇ (fun y ↦ (w y).re) 0⟫_ℝ)
      fun θ ↦ by simp only [inner_neg_left]; ring
  · have hR₀' : closure D ⊆ Metric.ball 0 (max R₀ 0) := by
      rcases le_or_gt R₀ 0 with hle | _
      · have hcl_empty : closure D = ∅ := by
          rwa [Metric.ball_eq_empty.mpr hle, subset_empty_iff] at hR₀
        simp [hcl_empty]
      · exact hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
    exact integral_sphere_radiationFlux_eq_zero_of_pos hD_open (le_max_right _ _) hR₀'
      (max_lt hr hr_pos) hw_cont hw_diff hw_pde hw_bdry

/-- **Rellich–Sommerfeld sphere energy decay**: for a `C²` exterior solution `w` of
`Δ w + (ξ / c)² w = 0` on `(closure D)ᶜ` (`c > 0`, `ξ ≠ 0`) that is continuous on `(interior D)ᶜ`,
vanishes on `frontier D`, and satisfies `TauCeti.SatisfiesOutgoingSommerfeld c ξ w`, the rescaled
`L²` sphere integral `r² ∫_{S²} ‖w(r θ)‖² dσ(θ)` tends to `0` as `r → ∞`. -/
theorem tendsto_sq_mul_integral_sphere_norm_sq_of_exteriorHelmholtz_sommerfeld
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {c ξ : ℝ} (hc : 0 < c) (hξ : ξ ≠ 0)
    {w : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hw_cont : ContinuousOn w (interior D)ᶜ)
    (hw_diff : ContDiffOn ℝ 2 w (closure D)ᶜ)
    (hw_pde : ∀ x ∈ (closure D)ᶜ, Δ w x + (((ξ / c : ℝ) : ℂ) ^ 2) * w x = 0)
    (hw_bdry : ∀ x ∈ frontier D, w x = 0)
    (hw_rad : TauCeti.SatisfiesOutgoingSommerfeld c ξ w) :
    Filter.Tendsto
      (fun r : ℝ ↦
        r ^ 2 * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖w (r • (θ : EuclideanSpace ℝ (Fin 3)))‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
      Filter.atTop (𝓝 0) := by
  let k : ℝ := ξ / c
  have hk : k ≠ 0 := div_ne_zero hξ hc.ne'
  obtain ⟨R₀, hR₀⟩ := hD_bdd.isCompact_closure.isBounded.subset_ball 0
  let R₁ : ℝ := max R₀ 0
  have hR₁_nn : 0 ≤ R₁ := le_max_right _ _
  have hR₁ : closure D ⊆ Metric.ball 0 R₁ := hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  let σ : ℝ := (volume : Measure E3).toSphere.real Set.univ
  have hσ_nn : 0 ≤ σ := measureReal_nonneg
  have hopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
  let u₁ : E3 → ℝ := fun y ↦ (w y).re
  let u₂ : E3 → ℝ := fun y ↦ (w y).im
  obtain ⟨hg₁_cd1, hg₂_cd1⟩ := contDiffOn_grad_re_im hopen hw_diff
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := Real.sqrt (ε * k ^ 2 / (σ + 1))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hev_rad : {x : E3 |
      ‖x‖ * ‖fderiv ℝ w x (‖x‖⁻¹ • x) + Complex.I * ((k : ℝ) : ℂ) * w x‖ < δ} ∈ cocompact E3 :=
    (TauCeti.satisfiesOutgoingSommerfeld_iff.mp hw_rad).2.eventually (Iio_mem_nhds hδ_pos)
  obtain ⟨K, hK_cpct, hK_sub⟩ := Filter.mem_cocompact.mp hev_rad
  obtain ⟨R₂, hR₂⟩ := hK_cpct.isBounded.subset_ball 0
  refine ⟨max R₁ R₂ + 1, fun r hr ↦ ?_⟩
  have hr_gt_R₁ : R₁ < r := by linarith [le_max_left R₁ R₂]
  have hr_pos : 0 < r := lt_of_le_of_lt hR₁_nn hr_gt_R₁
  have hrθ_norm : ∀ θ : Metric.sphere (0 : E3) 1, ‖r • (θ : E3)‖ = r := fun θ ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr_pos.le]
  have hrθ_mem : ∀ θ : Metric.sphere (0 : E3) 1, r • (θ : E3) ∈ (closure D)ᶜ := fun θ hmem ↦ by
    linarith [mem_ball_zero_iff.mp (hR₁ hmem), hrθ_norm θ]
  have hrθ_outK : ∀ θ : Metric.sphere (0 : E3) 1, r • (θ : E3) ∉ K := fun θ hmem ↦ by
    linarith [mem_ball_zero_iff.mp (hR₂ hmem), hrθ_norm θ, le_max_right R₁ R₂]
  let F_rad : Metric.sphere (0 : E3) 1 → ℝ := fun θ ↦
    ‖fderiv ℝ w (r • (θ : E3)) (θ : E3) + Complex.I * ((k : ℝ) : ℂ) * w (r • (θ : E3))‖ ^ 2
  let F_flux : Metric.sphere (0 : E3) 1 → ℝ := fun θ ↦
    (w (r • (θ : E3))).re * ⟪(θ : E3), ∇ u₂ (r • (θ : E3))⟫_ℝ -
      (w (r • (θ : E3))).im * ⟪(θ : E3), ∇ u₁ (r • (θ : E3))⟫_ℝ
  let F_w : Metric.sphere (0 : E3) 1 → ℝ := fun θ ↦ ‖w (r • (θ : E3))‖ ^ 2
  have hpt : ∀ θ : Metric.sphere (0 : E3) 1, k ^ 2 * F_w θ ≤ F_rad θ - 2 * k * F_flux θ := by
    intro θ; let x : E3 := r • (θ : E3)
    have hw_da := (hw_diff.contDiffAt (hopen.mem_nhds (hrθ_mem θ))).differentiableAt (by norm_num)
    let z : ℂ := fderiv ℝ w x (θ : E3)
    have hz_re : z.re = ⟪(θ : E3), ∇ u₁ x⟫_ℝ := by
      have hfd := (Complex.reCLM.hasFDerivAt.comp x hw_da.hasFDerivAt).fderiv
      rw [real_inner_comm, inner_gradient_left]
      exact (DFunLike.congr_fun hfd (θ : E3)).symm
    have hz_im : z.im = ⟪(θ : E3), ∇ u₂ x⟫_ℝ := by
      have hfd := (Complex.imCLM.hasFDerivAt.comp x hw_da.hasFDerivAt).fderiv
      rw [real_inner_comm, inner_gradient_left]
      exact (DFunLike.congr_fun hfd (θ : E3)).symm
    have hnorm_sum : F_rad θ = (z.re - k * (w x).im) ^ 2 + (z.im + k * (w x).re) ^ 2 := by
      dsimp only [F_rad, z, x]; rw [complex_sq_norm_eq]; simp; ring
    have hsq_id : (z.re - k * (w x).im) ^ 2 + (z.im + k * (w x).re) ^ 2 =
        z.re ^ 2 + z.im ^ 2 + k ^ 2 * ((w x).re ^ 2 + (w x).im ^ 2) +
          2 * k * ((w x).re * z.im - (w x).im * z.re) := by ring
    have hflux_eq : F_flux θ = (w x).re * z.im - (w x).im * z.re := by
      dsimp [F_flux, x]; rw [hz_re, hz_im]
    rw [← hnorm_sum, ← complex_sq_norm_eq (w x), ← hflux_eq] at hsq_id
    linarith [sq_nonneg z.re, sq_nonneg z.im, hsq_id]
  have hsub_c : Continuous (fun θ : Metric.sphere (0 : E3) 1 ↦ r • (θ : E3)) :=
    continuous_const.fun_smul continuous_subtypeVal
  have hw_c : Continuous (fun θ : Metric.sphere (0 : E3) 1 ↦ w (r • (θ : E3))) :=
    hw_diff.continuousOn.comp_continuous hsub_c hrθ_mem
  have hFw_int : Integrable F_w (volume : Measure E3).toSphere :=
    (hw_c.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hFflux_int : Integrable F_flux (volume : Measure E3).toSphere :=
    (((Complex.continuous_re.comp hw_c).mul (continuous_subtypeVal.inner
      (hg₂_cd1.continuousOn.comp_continuous hsub_c hrθ_mem))).sub
      ((Complex.continuous_im.comp hw_c).mul (continuous_subtypeVal.inner
        (hg₁_cd1.continuousOn.comp_continuous hsub_c hrθ_mem)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hFrad_int : Integrable F_rad (volume : Measure E3).toSphere :=
    (((((hw_diff.fderiv_of_isOpen hopen (m := 1) (by norm_num)).continuousOn.comp_continuous
      hsub_c hrθ_mem).clm_apply continuous_subtypeVal).add
      (continuous_const.mul hw_c)).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_le := integral_mono (hFw_int.const_mul _) (hFrad_int.sub (hFflux_int.const_mul _)) hpt
  have hflux_zero : ∫ θ, F_flux θ ∂(volume : Measure E3).toSphere = 0 :=
    integral_sphere_radiationFlux_eq_zero hD_open hD_bdd hR₁ hw_cont hw_diff hw_pde hw_bdry hr_gt_R₁
  dsimp only [Pi.sub_apply] at hint_le
  rw [integral_const_mul, integral_sub hFrad_int (hFflux_int.const_mul _), integral_const_mul,
    hflux_zero, mul_zero, sub_zero] at hint_le
  have hFrad_bound : ∀ θ : Metric.sphere (0 : E3) 1, r ^ 2 * F_rad θ ≤ ε * k ^ 2 / (σ + 1) := by
    intro θ
    have hlt' : ‖r • (θ : E3)‖ *
        ‖fderiv ℝ w (r • (θ : E3)) (‖r • (θ : E3)‖⁻¹ • (r • (θ : E3))) +
          Complex.I * ((k : ℝ) : ℂ) * w (r • (θ : E3))‖ < δ := hK_sub (hrθ_outK θ)
    rw [show ‖r • (θ : E3)‖⁻¹ • (r • (θ : E3)) = (θ : E3) by
      rw [hrθ_norm θ, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul], hrθ_norm θ] at hlt'
    have hsq : r ^ 2 * F_rad θ < δ ^ 2 := by
      rw [show r ^ 2 * F_rad θ = (r * ‖fderiv ℝ w (r • (θ : E3)) (θ : E3) +
        Complex.I * ((k : ℝ) : ℂ) * w (r • (θ : E3))‖) ^ 2 by dsimp [F_rad]; ring]
      exact pow_lt_pow_left₀ hlt' (by positivity) two_ne_zero
    linarith [Real.sq_sqrt (by positivity : 0 ≤ ε * k ^ 2 / (σ + 1))]
  have hint_rad : ∫ θ, r ^ 2 * F_rad θ ∂(volume : Measure E3).toSphere ≤
      σ * (ε * k ^ 2 / (σ + 1)) :=
    (integral_mono (hFrad_int.const_mul _) (integrable_const _) hFrad_bound).trans_eq
      (by rw [integral_const, smul_eq_mul])
  have hmul_r : k ^ 2 * (r ^ 2 * ∫ θ, F_w θ ∂(volume : Measure E3).toSphere) ≤
      ∫ θ, r ^ 2 * F_rad θ ∂(volume : Measure E3).toSphere := by
    rw [integral_const_mul]
    calc k ^ 2 * (r ^ 2 * ∫ θ, F_w θ ∂(volume : Measure E3).toSphere)
        = r ^ 2 * (k ^ 2 * ∫ θ, F_w θ ∂(volume : Measure E3).toSphere) := by ring
      _ ≤ r ^ 2 * ∫ θ, F_rad θ ∂(volume : Measure E3).toSphere :=
          mul_le_mul_of_nonneg_left hint_le (sq_nonneg r)
  have hlt_eps : σ * (ε * k ^ 2 / (σ + 1)) < ε * k ^ 2 := by
    calc σ * (ε * k ^ 2 / (σ + 1)) = (σ / (σ + 1)) * (ε * k ^ 2) := by ring
      _ < 1 * (ε * k ^ 2) :=
          mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = ε * k ^ 2 := one_mul _
  have hmain : k ^ 2 * (r ^ 2 * ∫ θ, F_w θ ∂(volume : Measure E3).toSphere) < ε * k ^ 2 :=
    (hmul_r.trans hint_rad).trans_lt hlt_eps
  have hval_nn : 0 ≤ r ^ 2 * ∫ θ, F_w θ ∂(volume : Measure E3).toSphere :=
    mul_nonneg (sq_nonneg r) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nn]
  nlinarith [sq_pos_iff.mpr hk]

end RetardedLayerPotential

end
