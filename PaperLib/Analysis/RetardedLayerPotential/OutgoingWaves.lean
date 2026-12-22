module

public import PaperLib.Analysis.RetardedLayerPotential.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Outgoing Spherical Waves and Outgoing Helmholtz Single-Layer Potentials in `ℝ³`

Standard Lean axioms hyperbolic and elliptic regularity, exact wave/Helmholtz equations, and
outgoing
Sommerfeld radiation conditions for three-dimensional outgoing spherical waves, the outgoing
Helmholtz fundamental solution `outgoingHelmholtzKernel`, and general outgoing Helmholtz
single-layer potentials `helmholtzSingleLayerOn`.

## Main declarations

* `TauCeti.outgoingSphericalWave`, `TauCeti.satisfiesClassicalWaveEq_outgoingSphericalWave`: exact
  cancellation of `acousticWaveOp` on three-dimensional outgoing spherical waves with `C²` temporal
  profiles.
* `TauCeti.contDiffOn_outgoingHelmholtzKernel_offDiag`,
  `TauCeti.contDiffOn_outgoingHelmholtzKernel`, `TauCeti.outgoingHelmholtzKernel_eq_cos_sin`,
  `TauCeti.laplacian_outgoingHelmholtzKernel`,
  `TauCeti.satisfiesOutgoingSommerfeld_outgoingHelmholtzKernel`: smoothness, homogeneous Helmholtz
  PDE, and outgoing Sommerfeld radiation of `outgoingHelmholtzKernel`.
* `TauCeti.contDiffOn_helmholtzSingleLayerOn`, `TauCeti.laplacian_helmholtzSingleLayerOn`,
  `TauCeti.satisfiesOutgoingSommerfeld_helmholtzSingleLayerOn`: exterior `C^∞` regularity,
  homogeneous Helmholtz PDE on `(closure S)ᶜ`, and outgoing Sommerfeld radiation for
  `helmholtzSingleLayerOn S c ξ φ` on any bounded `S ⊆ ℝ³` and `φ ∈ L¹(S, μHE[2]; ℂ)`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace TauCeti

/-! ### Outgoing spherical waves and outgoing Helmholtz single-layer potentials -/

section OutgoingWavesAndHelmholtz

/-- Outgoing three-dimensional spherical wave centered at `y₀ ∈ ℝ³` with wave speed `c` and
temporal profile `f : ℝ → ℝ`: `u(x, t) = f (t - c⁻¹ * ‖x - y₀‖) / (4 * π * ‖x - y₀‖)`. -/
def outgoingSphericalWave (c : ℝ) (y₀ : EuclideanSpace ℝ (Fin 3)) (f : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  f (t - c⁻¹ * ‖x - y₀‖) / (4 * Real.pi * ‖x - y₀‖)

/-- Definitional unfolding of `TauCeti.outgoingSphericalWave`. -/
theorem outgoingSphericalWave_def (c : ℝ) (y₀ : EuclideanSpace ℝ (Fin 3)) (f : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    outgoingSphericalWave c y₀ f x t =
      f (t - c⁻¹ * ‖x - y₀‖) / (4 * Real.pi * ‖x - y₀‖) := by
  rw [outgoingSphericalWave]

@[simp, grind =]
theorem outgoingSphericalWave_zero (c : ℝ) (y₀ : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    outgoingSphericalWave c y₀ 0 x t = 0 := by
  simp [outgoingSphericalWave_def]

@[simp, grind =]
theorem outgoingSphericalWave_self (c : ℝ) (y₀ : EuclideanSpace ℝ (Fin 3)) (f : ℝ → ℝ) (t : ℝ) :
    outgoingSphericalWave c y₀ f y₀ t = 0 := by
  simp [outgoingSphericalWave_def]

private lemma iteratedDeriv_two_outgoing_time {c r : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    iteratedDeriv 2 (fun s ↦ f (s - c⁻¹ * r) * (4 * Real.pi * r)⁻¹) t =
      iteratedDeriv 2 f (t - c⁻¹ * r) * (4 * Real.pi * r)⁻¹ := by
  have hd1 : ∀ s, HasDerivAt (fun τ ↦ f (τ - c⁻¹ * r) * (4 * Real.pi * r)⁻¹)
      (deriv f (s - c⁻¹ * r) * (4 * Real.pi * r)⁻¹) s := fun s ↦ by
    have hf1 := ((hf.differentiable (by norm_num)) (s - c⁻¹ * r)).hasDerivAt
    simpa [mul_one] using (hf1.comp s ((hasDerivAt_id s).sub_const (c⁻¹ * r))).mul_const _
  have hd2 : HasDerivAt (fun s ↦ deriv f (s - c⁻¹ * r) * (4 * Real.pi * r)⁻¹)
      (deriv (deriv f) (t - c⁻¹ * r) * (4 * Real.pi * r)⁻¹) t := by
    have hf2 := ((hf.deriv'.differentiable one_ne_zero) (t - c⁻¹ * r)).hasDerivAt
    simpa [mul_one] using (hf2.comp t ((hasDerivAt_id t).sub_const (c⁻¹ * r))).mul_const _
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun s ↦ (hd1 s).deriv, hd2.deriv,
    iteratedDeriv_succ, iteratedDeriv_one]

private lemma hasDerivAt_comp_affine_sub (t a : ℝ) {g : ℝ → ℝ} {r : ℝ}
    (hg : HasDerivAt g (deriv g (t - a * r)) (t - a * r)) :
    HasDerivAt (fun s : ℝ ↦ g (t - a * s)) (-a * deriv g (t - a * r)) r := by
  have haff : HasDerivAt (fun s : ℝ ↦ t + -(a * s)) (0 + -(a * 1)) r :=
    (hasDerivAt_const r t).add (((hasDerivAt_id r).const_mul a).neg)
  have h1 : HasDerivAt (g ∘ fun s : ℝ ↦ t + -(a * s))
      (deriv g (t - a * r) * (0 + -(a * 1))) r := by
    have hg' : HasDerivAt g (deriv g (t - a * r)) (t + -(a * r)) := by
      simpa [sub_eq_add_neg] using hg
    exact HasDerivAt.comp r hg' haff
  have hfn : (g ∘ fun s : ℝ ↦ t + -(a * s)) = fun s : ℝ ↦ g (t - a * s) := by
    ext s; simp [sub_eq_add_neg]
  rw [hfn] at h1
  exact h1.congr_deriv (by ring)

private lemma laplacian_outgoing_radial {a : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    Δ (fun w : EuclideanSpace ℝ (Fin 3) ↦ f (t - a * ‖w‖) * (4 * Real.pi * ‖w‖)⁻¹) z =
      a ^ 2 * iteratedDeriv 2 f (t - a * ‖z‖) * (4 * Real.pi * ‖z‖)⁻¹ := by
  let G : ℝ → ℝ := fun r ↦ f (t - a * r) * (4 * Real.pi * r)⁻¹
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hG_cd : ContDiffAt ℝ 2 G ‖z‖ :=
    (hf.contDiffAt.comp ‖z‖ (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))).mul
      ((contDiffAt_const.mul contDiffAt_id).inv (mul_ne_zero (by positivity) hr_pos.ne'))
  have hdG : ∀ᶠ r in 𝓝 ‖z‖, HasDerivAt G
      (-a * deriv f (t - a * r) * (4 * Real.pi * r)⁻¹ -
        f (t - a * r) * (4 * Real.pi)⁻¹ * (r ^ 2)⁻¹) r := by
    filter_upwards [eventually_ne_nhds hr_pos.ne'] with r hr
    have hf1 := ((hf.differentiable (by norm_num)) (t - a * r)).hasDerivAt
    have h1 := hasDerivAt_comp_affine_sub t a hf1
    have h2 : HasDerivAt (fun s ↦ (4 * Real.pi * s)⁻¹) (-(4 * Real.pi)⁻¹ * (r ^ 2)⁻¹) r := by
      have hmul : (fun s : ℝ ↦ (4 * Real.pi * s)⁻¹) = fun s ↦ (4 * Real.pi)⁻¹ * s⁻¹ := by
        ext s; rw [mul_inv]
      rw [hmul]
      exact ((hasDerivAt_inv hr).const_mul (4 * Real.pi)⁻¹).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hderivG_eq : deriv G =ᶠ[𝓝 ‖z‖] fun r ↦
      -a * deriv f (t - a * r) * (4 * Real.pi * r)⁻¹ -
        f (t - a * r) * (4 * Real.pi)⁻¹ * (r ^ 2)⁻¹ :=
    hdG.mono fun _ hr ↦ hr.deriv
  have hd2G : HasDerivAt (fun r ↦
      -a * deriv f (t - a * r) * (4 * Real.pi * r)⁻¹ -
        f (t - a * r) * (4 * Real.pi)⁻¹ * (r ^ 2)⁻¹)
      (a ^ 2 * deriv (deriv f) (t - a * ‖z‖) * (4 * Real.pi * ‖z‖)⁻¹ +
        2 * a * deriv f (t - a * ‖z‖) * (4 * Real.pi)⁻¹ * (‖z‖ ^ 2)⁻¹ +
        2 * f (t - a * ‖z‖) * (4 * Real.pi)⁻¹ * (‖z‖ ^ 3)⁻¹) ‖z‖ := by
    have hf1 := ((hf.differentiable (by norm_num)) (t - a * ‖z‖)).hasDerivAt
    have hf2 := ((hf.deriv'.differentiable one_ne_zero) (t - a * ‖z‖)).hasDerivAt
    have hA1 : HasDerivAt (fun s ↦ -a * deriv f (t - a * s))
        (a ^ 2 * deriv (deriv f) (t - a * ‖z‖)) ‖z‖ :=
      ((hasDerivAt_comp_affine_sub t a hf2).const_mul (-a)).congr_deriv (by ring)
    have hA2 : HasDerivAt (fun s ↦ (4 * Real.pi * s)⁻¹)
        (-(4 * Real.pi)⁻¹ * (‖z‖ ^ 2)⁻¹) ‖z‖ := by
      have hmul : (fun s : ℝ ↦ (4 * Real.pi * s)⁻¹) = fun s ↦ (4 * Real.pi)⁻¹ * s⁻¹ := by
        ext s; rw [mul_inv]
      rw [hmul]
      exact ((hasDerivAt_inv hr_pos.ne').const_mul (4 * Real.pi)⁻¹).congr_deriv (by ring)
    have hB1 : HasDerivAt (fun s ↦ f (t - a * s) * (4 * Real.pi)⁻¹)
        (-a * deriv f (t - a * ‖z‖) * (4 * Real.pi)⁻¹) ‖z‖ :=
      ((hasDerivAt_comp_affine_sub t a hf1).mul_const (4 * Real.pi)⁻¹).congr_deriv (by ring)
    have hB2 : HasDerivAt (fun s ↦ (s ^ 2)⁻¹) (-(2 * ‖z‖) / (‖z‖ ^ 2) ^ 2) ‖z‖ := by
      have hsq : (fun s : ℝ ↦ (s ^ 2)⁻¹) = fun s ↦ s⁻¹ * s⁻¹ := by ext s; ring
      rw [hsq]
      exact ((hasDerivAt_inv hr_pos.ne').mul (hasDerivAt_inv hr_pos.ne')).congr_deriv
        (by field_simp [hr_pos.ne']; ring)
    exact ((hA1.mul hA2).sub (hB1.mul hB2)).congr_deriv (by
      field_simp [hr_pos.ne', Real.pi_ne_zero]; ring)
  change Δ (fun w : EuclideanSpace ℝ (Fin 3) ↦ G ‖w‖) z = _
  rw [hG_cd.laplacian_comp_norm hz, finrank_euclideanSpace_fin, hderivG_eq.deriv_eq,
    hderivG_eq.self_of_nhds, hd2G.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  field_simp [hr_pos.ne', Real.pi_ne_zero]
  ring

/-- Every `C²` temporal profile `f : ℝ → ℝ` makes `outgoingSphericalWave c y₀ f` a classical
solution of the three-dimensional homogeneous acoustic wave equation on `{y₀}ᶜ` for `c > 0`. -/
theorem satisfiesClassicalWaveEq_outgoingSphericalWave {c : ℝ} (hc : 0 < c)
    (y₀ : EuclideanSpace ℝ (Fin 3)) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    SatisfiesClassicalWaveEq c (outgoingSphericalWave c y₀ f) ({y₀}ᶜ) := by
  rw [satisfiesClassicalWaveEq_iff]
  refine ⟨hc, ?_, fun x hx t ↦ ?_⟩
  · intro p hp
    have hxy : p.1 - y₀ ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hp.1)
    have hr_pos : 0 < ‖p.1 - y₀‖ := norm_pos_iff.mpr hxy
    have hnorm : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ‖q.1 - y₀‖) p :=
      (contDiffAt_norm ℝ hxy).comp p (contDiffAt_fst.sub contDiffAt_const)
    have h1 : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ f (q.2 - c⁻¹ * ‖q.1 - y₀‖))
        p :=
      hf.contDiffAt.comp p (contDiffAt_snd.sub (contDiffAt_const.mul hnorm))
    have h2 : ContDiffAt ℝ 2
        (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ (4 * Real.pi * ‖q.1 - y₀‖)⁻¹) p :=
      (contDiffAt_const.mul hnorm).inv (mul_ne_zero (by positivity) hr_pos.ne')
    exact ((h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
      simp [Function.uncurry, outgoingSphericalWave_def, div_eq_mul_inv])).contDiffWithinAt
  · have hxy : x - y₀ ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hx)
    have hfun_t : outgoingSphericalWave c y₀ f x =
        fun s ↦ f (s - c⁻¹ * ‖x - y₀‖) * (4 * Real.pi * ‖x - y₀‖)⁻¹ := by
      ext s; simp [outgoingSphericalWave_def, div_eq_mul_inv]
    have hfun_x : (fun y ↦ outgoingSphericalWave c y₀ f y t) =
        fun y ↦ (fun w : EuclideanSpace ℝ (Fin 3) ↦
          f (t - c⁻¹ * ‖w‖) * (4 * Real.pi * ‖w‖)⁻¹) (y + -y₀) := by
      ext y; simp [outgoingSphericalWave_def, div_eq_mul_inv, sub_eq_add_neg]
    have hlap_shift := congrFun (laplacian_comp_add_right
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ f (t - c⁻¹ * ‖w‖) * (4 * Real.pi * ‖w‖)⁻¹) (-y₀)) x
    rw [acousticWaveOp_def, hfun_t, iteratedDeriv_two_outgoing_time hf t, hfun_x, hlap_shift]
    simp only [← sub_eq_add_neg]
    rw [laplacian_outgoing_radial hf t hxy]
    ring

/-- Joint `C^∞` smoothness of `(x, y) ↦ outgoingHelmholtzKernel c x y ξ` away from the diagonal
`{p : ℝ³ × ℝ³ | p.1 ≠ p.2}`. -/
theorem contDiffOn_outgoingHelmholtzKernel_offDiag (c ξ : ℝ) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      outgoingHelmholtzKernel c p.1 p.2 ξ) {p | p.1 ≠ p.2} := by
  intro p hp
  have hdiff : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
  have hr_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr hdiff
  have hnorm : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ‖q.1 - q.2‖) p :=
    (contDiffAt_norm ℝ hdiff).comp p (contDiffAt_fst.sub contDiffAt_snd)
  have hexp : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (-Complex.I * ((ξ / c : ℝ) : ℂ) * (‖q.1 - q.2‖ : ℂ))) p :=
    Complex.contDiff_exp.contDiffAt.comp p
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p hnorm))
  have hreal : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (4 * Real.pi * ‖q.1 - q.2‖)⁻¹) p :=
    (contDiffAt_const.mul hnorm).inv (mul_ne_zero (by positivity) hr_pos.ne')
  have hden := Complex.ofRealCLM.contDiff.contDiffAt.comp p hreal
  exact ((hexp.mul hden).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
    simp [outgoingHelmholtzKernel_def, div_eq_mul_inv])).contDiffWithinAt

/-- Spatial `C^∞` smoothness of `x ↦ outgoingHelmholtzKernel c x y ξ` on `{y}ᶜ`. -/
theorem contDiffOn_outgoingHelmholtzKernel (c : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    ContDiffOn ℝ ∞ (fun x ↦ outgoingHelmholtzKernel c x y ξ) ({y}ᶜ) :=
  (contDiffOn_outgoingHelmholtzKernel_offDiag c ξ).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn
    fun _ hx ↦ mem_compl_singleton_iff.mp hx

/-- Real-and-imaginary trigonometric decomposition of `TauCeti.outgoingHelmholtzKernel`. -/
theorem outgoingHelmholtzKernel_eq_cos_sin (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    outgoingHelmholtzKernel c x y ξ =
      ((Real.cos ((ξ / c) * ‖x - y‖) / (4 * Real.pi * ‖x - y‖) : ℝ) : ℂ) -
        Complex.I * ((Real.sin ((ξ / c) * ‖x - y‖) / (4 * Real.pi * ‖x - y‖) : ℝ) : ℂ) := by
  rw [outgoingHelmholtzKernel_def,
    show -Complex.I * ((ξ / c : ℝ) : ℂ) * (‖x - y‖ : ℂ) =
      ((-((ξ / c) * ‖x - y‖) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Pointwise homogeneous Helmholtz equation `Δ_x Φ_k(x, y) + (ξ / c)² Φ_k(x, y) = 0` for
`outgoingHelmholtzKernel c x y ξ` at every `x ≠ y` when `c > 0`. -/
theorem laplacian_outgoingHelmholtzKernel {c : ℝ} (hc : 0 < c)
    {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) (ξ : ℝ) :
    Δ (fun z ↦ outgoingHelmholtzKernel c z y ξ) x +
      (((ξ / c : ℝ) : ℂ) ^ 2) * outgoingHelmholtzKernel c x y ξ = 0 := by
  let fcos : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun z ↦ outgoingSphericalWave c y (fun τ ↦ Real.cos (ξ * τ)) z 0
  let fsin : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun z ↦ outgoingSphericalWave c y (fun τ ↦ Real.sin (ξ * τ)) z 0
  have hcos_eq : ∀ z, fcos z = Real.cos ((ξ / c) * ‖z - y‖) / (4 * Real.pi * ‖z - y‖) := fun z ↦ by
    simp only [fcos, outgoingSphericalWave_def, zero_sub, mul_neg, Real.cos_neg]
    congr 2; ring
  have hsin_eq : ∀ z, fsin z = -Real.sin ((ξ / c) * ‖z - y‖) / (4 * Real.pi * ‖z - y‖) := fun z ↦ by
    simp only [fsin, outgoingSphericalWave_def, zero_sub, mul_neg, Real.sin_neg, neg_div]
    congr 3; ring
  have hdecomp : (fun z ↦ outgoingHelmholtzKernel c z y ξ) =
      fun z ↦ (fcos z : ℂ) + Complex.I * (fsin z : ℂ) := by
    ext z
    rw [outgoingHelmholtzKernel_eq_cos_sin, hcos_eq, hsin_eq]
    push_cast
    ring
  have hw_cos := satisfiesClassicalWaveEq_outgoingSphericalWave hc y
    (f := fun τ ↦ Real.cos (ξ * τ)) (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hw_sin := satisfiesClassicalWaveEq_outgoingSphericalWave hc y
    (f := fun τ ↦ Real.sin (ξ * τ)) (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hcd_cos_x : ContDiffAt ℝ 2 fcos x :=
    hw_cos.contDiffAt_space isOpen_compl_singleton (mem_compl_singleton_iff.mpr hxy) 0
  have hcd_sin_x : ContDiffAt ℝ 2 fsin x :=
    hw_sin.contDiffAt_space isOpen_compl_singleton (mem_compl_singleton_iff.mpr hxy) 0
  have hdt_cos : iteratedDeriv 2 (fun t ↦ Real.cos (ξ * (t - c⁻¹ * ‖x - y‖)) /
      (4 * Real.pi * ‖x - y‖)) 0 = -ξ ^ 2 * fcos x := by
    have h1 : ∀ t, HasDerivAt (fun s ↦ Real.cos (ξ * (s - c⁻¹ * ‖x - y‖)) /
        (4 * Real.pi * ‖x - y‖))
        (-ξ * Real.sin (ξ * (t - c⁻¹ * ‖x - y‖)) / (4 * Real.pi * ‖x - y‖)) t := fun t ↦ by
      have hd := (Real.hasDerivAt_cos (ξ * (t - c⁻¹ * ‖x - y‖))).comp t
        (((hasDerivAt_id t).sub_const _).const_mul ξ)
      exact (hd.div_const (4 * Real.pi * ‖x - y‖)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ -ξ * Real.sin (ξ * (s - c⁻¹ * ‖x - y‖)) /
        (4 * Real.pi * ‖x - y‖))
        (-ξ ^ 2 * Real.cos (ξ * (0 - c⁻¹ * ‖x - y‖)) / (4 * Real.pi * ‖x - y‖)) 0 := by
      have hd := ((Real.hasDerivAt_sin (ξ * (0 - c⁻¹ * ‖x - y‖))).comp 0
        (((hasDerivAt_id (0 : ℝ)).sub_const _).const_mul ξ)).const_mul (-ξ)
      exact (hd.div_const (4 * Real.pi * ‖x - y‖)).congr_deriv (by ring)
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun t ↦ (h1 t).deriv, h2.deriv]
    simp only [fcos, outgoingSphericalWave_def]
    ring
  have hdt_sin : iteratedDeriv 2 (fun t ↦ Real.sin (ξ * (t - c⁻¹ * ‖x - y‖)) /
      (4 * Real.pi * ‖x - y‖)) 0 = -ξ ^ 2 * fsin x := by
    have h1 : ∀ t, HasDerivAt (fun s ↦ Real.sin (ξ * (s - c⁻¹ * ‖x - y‖)) /
        (4 * Real.pi * ‖x - y‖))
        (ξ * Real.cos (ξ * (t - c⁻¹ * ‖x - y‖)) / (4 * Real.pi * ‖x - y‖)) t := fun t ↦ by
      have hd := (Real.hasDerivAt_sin (ξ * (t - c⁻¹ * ‖x - y‖))).comp t
        (((hasDerivAt_id t).sub_const _).const_mul ξ)
      exact (hd.div_const (4 * Real.pi * ‖x - y‖)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ ξ * Real.cos (ξ * (s - c⁻¹ * ‖x - y‖)) /
        (4 * Real.pi * ‖x - y‖))
        (-ξ ^ 2 * Real.sin (ξ * (0 - c⁻¹ * ‖x - y‖)) / (4 * Real.pi * ‖x - y‖)) 0 := by
      have hd := ((Real.hasDerivAt_cos (ξ * (0 - c⁻¹ * ‖x - y‖))).comp 0
        (((hasDerivAt_id (0 : ℝ)).sub_const _).const_mul ξ)).const_mul ξ
      exact (hd.div_const (4 * Real.pi * ‖x - y‖)).congr_deriv (by ring)
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun t ↦ (h1 t).deriv, h2.deriv]
    simp only [fsin, outgoingSphericalWave_def]
    ring
  have hlap_cos : Δ fcos x = -(ξ / c) ^ 2 * fcos x := by
    have h := (satisfiesClassicalWaveEq_iff.mp hw_cos).2.2 x (mem_compl_singleton_iff.mpr hxy) 0
    have hexp_t : outgoingSphericalWave c y (fun τ ↦ Real.cos (ξ * τ)) x =
        fun t ↦ Real.cos (ξ * (t - c⁻¹ * ‖x - y‖)) / (4 * Real.pi * ‖x - y‖) := by
      ext t; simp [outgoingSphericalWave_def]
    rw [acousticWaveOp_def, hexp_t, hdt_cos] at h
    change c⁻¹ ^ 2 * (-ξ ^ 2 * fcos x) - Δ fcos x = 0 at h
    have : Δ fcos x = c⁻¹ ^ 2 * (-ξ ^ 2 * fcos x) := by linarith
    rw [this]; ring
  have hlap_sin : Δ fsin x = -(ξ / c) ^ 2 * fsin x := by
    have h := (satisfiesClassicalWaveEq_iff.mp hw_sin).2.2 x (mem_compl_singleton_iff.mpr hxy) 0
    have hexp_t : outgoingSphericalWave c y (fun τ ↦ Real.sin (ξ * τ)) x =
        fun t ↦ Real.sin (ξ * (t - c⁻¹ * ‖x - y‖)) / (4 * Real.pi * ‖x - y‖) := by
      ext t; simp [outgoingSphericalWave_def]
    rw [acousticWaveOp_def, hexp_t, hdt_sin] at h
    change c⁻¹ ^ 2 * (-ξ ^ 2 * fsin x) - Δ fsin x = 0 at h
    have : Δ fsin x = c⁻¹ ^ 2 * (-ξ ^ 2 * fsin x) := by linarith
    rw [this]; ring
  have hcd_cos_c : ContDiffAt ℝ 2 (fun z ↦ (fcos z : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hcd_cos_x
  have hcd_sin_c : ContDiffAt ℝ 2 (fun z ↦ (fsin z : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hcd_sin_x
  have hcd_Isin : ContDiffAt ℝ 2 (fun z ↦ Complex.I * (fsin z : ℂ)) x :=
    contDiffAt_const.mul hcd_sin_c
  have hlap_re : Δ (fun z ↦ (fcos z : ℂ)) x = ((Δ fcos x : ℝ) : ℂ) := by
    have hl := hcd_cos_x.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    have hfn : (Complex.ofRealCLM ∘ fcos) = fun z ↦ (fcos z : ℂ) := by ext z; simp
    rw [hfn] at hl
    simpa only [Function.comp_apply, Complex.ofRealCLM_apply] using hl
  have hlap_im : Δ (fun z ↦ Complex.I * (fsin z : ℂ)) x = Complex.I * ((Δ fsin x : ℝ) : ℂ) := by
    let lI : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
    have hl := hcd_sin_x.laplacian_CLM_comp_left (l := lI)
    have hfn : (lI ∘ fsin) = fun z ↦ Complex.I * (fsin z : ℂ) := by ext z; simp [lI]
    rw [hfn] at hl
    simpa only [Function.comp_apply, lI, smul_apply, Complex.ofRealCLM_apply,
      smul_eq_mul] using hl
  have hlap_add : Δ (fun z ↦ (fcos z : ℂ) + Complex.I * (fsin z : ℂ)) x =
      Δ (fun z ↦ (fcos z : ℂ)) x + Δ (fun z ↦ Complex.I * (fsin z : ℂ)) x :=
    hcd_cos_c.laplacian_add hcd_Isin
  have hdecomp_x : outgoingHelmholtzKernel c x y ξ = (fcos x : ℂ) + Complex.I * (fsin x : ℂ) :=
    congrFun hdecomp x
  rw [hdecomp, hlap_add, hlap_re, hlap_im, hlap_cos, hlap_sin, hdecomp_x]
  push_cast
  ring

private lemma fderiv_outgoingHelmholtzKernel_apply (c : ℝ)
    {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) (ξ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun z ↦ outgoingHelmholtzKernel c z y ξ) x v =
      outgoingHelmholtzKernel c x y ξ *
        (-Complex.I * ((ξ / c : ℝ) : ℂ) - ((‖x - y‖⁻¹ : ℝ) : ℂ)) *
        (((⟪x - y, v⟫_ℝ / ‖x - y‖ : ℝ) : ℂ)) := by
  have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hr_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hdiff
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z - y‖)
      (‖x - y‖⁻¹ • innerSL ℝ (x - y)) x := by
    have h1 := (hasFDerivAt_norm_of_ne hdiff).comp x ((hasFDerivAt_id x).sub_const y)
    exact h1.congr_fderiv (by ext w; simp)
  have hnorm_c : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ((‖z - y‖ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (‖x - y‖⁻¹ • innerSL ℝ (x - y))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hnorm
  let ψ : ℂ → ℂ := fun w ↦
    Complex.exp (-Complex.I * ((ξ / c : ℝ) : ℂ) * w) * ((((4 * Real.pi : ℝ) : ℂ))⁻¹ * w⁻¹)
  have hψ : HasDerivAt ψ
      (outgoingHelmholtzKernel c x y ξ *
        (-Complex.I * ((ξ / c : ℝ) : ℂ) - ((‖x - y‖⁻¹ : ℝ) : ℂ))) (‖x - y‖ : ℂ) := by
    have hw_ne : (‖x - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-Complex.I * ((ξ / c : ℝ) : ℂ) * w))
        ((-Complex.I * ((ξ / c : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((ξ / c : ℝ) : ℂ) * (‖x - y‖ : ℂ))) (‖x - y‖ : ℂ) := by
      simpa [mul_comm] using
        ((hasDerivAt_id (‖x - y‖ : ℂ)).const_mul (-Complex.I * ((ξ / c : ℝ) : ℂ))).cexp
    have h2 : HasDerivAt (fun w : ℂ ↦ ((((4 * Real.pi : ℝ) : ℂ))⁻¹ * w⁻¹))
        ((((4 * Real.pi : ℝ) : ℂ))⁻¹ * (-((‖x - y‖ : ℂ) ^ 2)⁻¹)) (‖x - y‖ : ℂ) :=
      (hasDerivAt_inv hw_ne).const_mul _
    refine (h1.mul h2).congr_deriv ?_
    rw [outgoingHelmholtzKernel_def]
    push_cast
    field_simp [hw_ne, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  have hcomp : (fun z ↦ outgoingHelmholtzKernel c z y ξ) =
      ψ ∘ fun z ↦ ((‖z - y‖ : ℝ) : ℂ) := by
    ext z
    simp only [Function.comp_apply, ψ, outgoingHelmholtzKernel_def, div_eq_mul_inv]
    push_cast
    ring
  have hψ_real : HasFDerivAt ψ
      ((ContinuousLinearMap.id ℂ ℂ).smulRight
        (outgoingHelmholtzKernel c x y ξ *
          (-Complex.I * ((ξ / c : ℝ) : ℂ) - ((‖x - y‖⁻¹ : ℝ) : ℂ))) |>.restrictScalars ℝ)
      (‖x - y‖ : ℂ) :=
    hψ.hasFDerivAt.restrictScalars ℝ
  rw [hcomp, (hψ_real.comp x hnorm_c).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  push_cast
  ring

private lemma radiationDefect_outgoingHelmholtzKernel_le {c : ℝ} (hc : 0 < c)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : 2 * max 1 ‖y‖ < ‖x‖) (ξ : ℝ) :
    ‖x‖ * ‖fderiv ℝ (fun z ↦ outgoingHelmholtzKernel c z y ξ) x (‖x‖⁻¹ • x) +
        Complex.I * ((ξ / c : ℝ) : ℂ) * outgoingHelmholtzKernel c x y ξ‖ ≤
      ((1 + 2 * (|ξ| / c) * ‖y‖) / Real.pi) / ‖x‖ := by
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx.le
  have hy_half : ‖y‖ < ‖x‖ / 2 := by
    have : 2 * ‖y‖ ≤ 2 * max 1 ‖y‖ := mul_le_mul_of_nonneg_left (le_max_right 1 ‖y‖) zero_le_two
    linarith
  have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
  have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (half_pos hx_pos) hxy_ge
  have hxy_ne : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hxy_pos)
  rw [fderiv_outgoingHelmholtzKernel_apply c hxy_ne ξ (‖x‖⁻¹ • x)]
  set d : ℝ := ‖x - y‖
  set α : ℝ := ⟪x - y, ‖x‖⁻¹ • x⟫_ℝ / d
  have hrew : outgoingHelmholtzKernel c x y ξ *
        (-Complex.I * ((ξ / c : ℝ) : ℂ) - ((d⁻¹ : ℝ) : ℂ)) * (α : ℂ) +
        Complex.I * ((ξ / c : ℝ) : ℂ) * outgoingHelmholtzKernel c x y ξ =
      outgoingHelmholtzKernel c x y ξ *
        (-Complex.I * ((ξ / c : ℝ) : ℂ) * ((α - 1 : ℝ) : ℂ) - ((α / d : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hrew, norm_mul]
  have hker_le : ‖outgoingHelmholtzKernel c x y ξ‖ ≤ (2 * Real.pi * ‖x‖)⁻¹ := by
    rw [norm_outgoingHelmholtzKernel]
    exact inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos, hxy_ge])
  have hα_abs : |α| ≤ 1 := by
    rw [abs_div, abs_of_pos hxy_pos]
    refine div_le_one_of_le₀ ?_ hxy_pos.le
    calc |⟪x - y, ‖x‖⁻¹ • x⟫_ℝ|
        ≤ ‖x - y‖ * ‖‖x‖⁻¹ • x‖ := abs_real_inner_le_norm _ _
      _ = d * 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
      _ = d := mul_one d
  have hα_sub_one : |α - 1| ≤ 2 * ‖y‖ * d⁻¹ := by
    have hnum : ⟪x - y, ‖x‖⁻¹ • x⟫_ℝ - d = (‖x‖ - d) - ⟪y, ‖x‖⁻¹ • x⟫_ℝ := by
      rw [inner_sub_left, inner_smul_right, real_inner_self_eq_norm_sq]
      have : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp [hx_pos.ne']
      linarith
    have hdiff_abs : |‖x‖ - d| ≤ ‖y‖ := by
      have := abs_norm_sub_norm_le x (x - y)
      simpa [sub_sub_cancel] using this
    have hy_in : |⟪y, ‖x‖⁻¹ • x⟫_ℝ| ≤ ‖y‖ := by
      calc |⟪y, ‖x‖⁻¹ • x⟫_ℝ| ≤ ‖y‖ * ‖‖x‖⁻¹ • x‖ := abs_real_inner_le_norm _ _
        _ = ‖y‖ * 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
        _ = ‖y‖ := mul_one _
    have h1 : |α - 1| = |⟪x - y, ‖x‖⁻¹ • x⟫_ℝ - d| / d := by
      dsimp [α]
      rw [div_sub_one hxy_pos.ne', abs_div, abs_of_pos hxy_pos]
    have hsub_le : |(‖x‖ - d) - ⟪y, ‖x‖⁻¹ • x⟫_ℝ| ≤ 2 * ‖y‖ :=
      (abs_sub _ _).trans (by linarith)
    rw [h1, hnum, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hsub_le (inv_nonneg.mpr hxy_pos.le)
  have hd_inv : d⁻¹ ≤ 2 / ‖x‖ := by
    rw [le_div_iff₀ hx_pos]
    have hd_ne : d ≠ 0 := hxy_pos.ne'
    have h1 : d⁻¹ * ‖x‖ ≤ d⁻¹ * (2 * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hxy_pos.le)
    have h2 : d⁻¹ * (2 * d) = 2 := by field_simp [hd_ne]
    linarith
  have hfactor_le : ‖-Complex.I * ((ξ / c : ℝ) : ℂ) * ((α - 1 : ℝ) : ℂ) - ((α / d : ℝ) : ℂ)‖ ≤
      (1 + 2 * (|ξ| / c) * ‖y‖) * (2 / ‖x‖) := by
    have htri : ‖-Complex.I * ((ξ / c : ℝ) : ℂ) * ((α - 1 : ℝ) : ℂ) - ((α / d : ℝ) : ℂ)‖ ≤
        (|ξ| / c) * |α - 1| + |α| / d := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_div, abs_of_pos hc]
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hxy_pos]
    calc ‖-Complex.I * ((ξ / c : ℝ) : ℂ) * ((α - 1 : ℝ) : ℂ) - ((α / d : ℝ) : ℂ)‖
        ≤ (|ξ| / c) * (2 * ‖y‖ * d⁻¹) + 1 * d⁻¹ :=
          htri.trans (add_le_add
            (mul_le_mul_of_nonneg_left hα_sub_one (by positivity))
            (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hα_abs (by positivity)))
      _ = (1 + 2 * (|ξ| / c) * ‖y‖) * d⁻¹ := by ring
      _ ≤ (1 + 2 * (|ξ| / c) * ‖y‖) * (2 / ‖x‖) :=
          mul_le_mul_of_nonneg_left hd_inv (by positivity)
  calc ‖x‖ * (‖outgoingHelmholtzKernel c x y ξ‖ *
        ‖-Complex.I * ((ξ / c : ℝ) : ℂ) * ((α - 1 : ℝ) : ℂ) - ((α / d : ℝ) : ℂ)‖)
      ≤ ‖x‖ * ((2 * Real.pi * ‖x‖)⁻¹ * ((1 + 2 * (|ξ| / c) * ‖y‖) * (2 / ‖x‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hker_le hfactor_le (norm_nonneg _) (by positivity))
          hx_pos.le
    _ = ((1 + 2 * (|ξ| / c) * ‖y‖) / Real.pi) / ‖x‖ := by
        field_simp [hx_pos.ne', Real.pi_ne_zero]

/-- Outgoing Sommerfeld radiation condition for `x ↦ outgoingHelmholtzKernel c x y ξ` at every
source point `y ∈ ℝ³`, wave speed `c > 0`, and real frequency `ξ ∈ ℝ`. -/
theorem satisfiesOutgoingSommerfeld_outgoingHelmholtzKernel {c : ℝ} (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    SatisfiesOutgoingSommerfeld c ξ (fun x ↦ outgoingHelmholtzKernel c x y ξ) := by
  rw [satisfiesOutgoingSommerfeld_iff, ← Metric.cobounded_eq_cocompact]
  have hfar : ∀ᶠ x : EuclideanSpace ℝ (Fin 3) in Bornology.cobounded (EuclideanSpace ℝ (Fin 3)),
      2 * max 1 ‖y‖ < ‖x‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (2 * max 1 ‖y‖))
  refine ⟨hfar.mono fun x hx ↦ ?_, ?_⟩
  · have hxy : x ≠ y := fun hEq ↦ by
      have : ‖x‖ = ‖y‖ := congrArg norm hEq
      have : (1 : ℝ) ≤ max 1 ‖y‖ := le_max_left 1 ‖y‖
      have : ‖y‖ ≤ max 1 ‖y‖ := le_max_right 1 ‖y‖
      linarith
    exact (((contDiffOn_outgoingHelmholtzKernel c y ξ).contDiffAt
      (isOpen_compl_singleton.mem_nhds hxy)).of_le (WithTop.coe_le_coe.mpr le_top) :
      ContDiffAt ℝ 1 _ x).differentiableAt one_ne_zero
  · let C : ℝ := (1 + 2 * (|ξ| / c) * ‖y‖) / Real.pi
    have htend : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ C / ‖x‖)
        (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ htend
    filter_upwards [hfar] with x hx
    exact radiationDefect_outgoingHelmholtzKernel_le hc hx ξ

private lemma map_and_integrable_closure_comap {S : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : EuclideanSpace ℝ (Fin 3) → ℂ} (hφ : IntegrableOn φ S μHE[2]) :
    let μK : Measure (closure S) :=
      ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict S).comap (↑)
    Measure.map ((↑) : closure S → EuclideanSpace ℝ (Fin 3)) μK =
        (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict S ∧
      Integrable (fun y : closure S ↦ φ y.val) μK := by
  intro μK
  have hemb := MeasurableEmbedding.subtypeVal (isClosed_closure (s := S)).measurableSet
  have hmap : Measure.map ((↑) : closure S → EuclideanSpace ℝ (Fin 3)) μK =
      (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict S := by
    rw [hemb.map_comap, Subtype.range_coe, Measure.restrict_restrict isClosed_closure.measurableSet,
      inter_eq_right.mpr subset_closure]
  refine ⟨hmap, ?_⟩
  change Integrable (φ ∘ (↑)) μK
  rwa [← hemb.integrable_map_iff, hmap]

private lemma helmholtzSingleLayerOn_eq_re_im_closure_integral
    {S : Set (EuclideanSpace ℝ (Fin 3))} (c ξ : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℂ} (hφ : IntegrableOn φ S μHE[2])
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (closure S)ᶜ) :
    let μK : Measure (closure S) :=
      ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict S).comap (↑)
    Integrable (fun y : closure S ↦ φ y.val) μK ∧
      helmholtzSingleLayerOn S c ξ φ x =
        (∫ y : closure S, (φ y.val).re • outgoingHelmholtzKernel c x y.val ξ ∂μK) +
          (∫ y : closure S,
            (φ y.val).im • (Complex.I * outgoingHelmholtzKernel c x y.val ξ) ∂μK) := by
  intro μK
  have hemb := MeasurableEmbedding.subtypeVal (isClosed_closure (s := S)).measurableSet
  obtain ⟨hmap, hφ_K⟩ := map_and_integrable_closure_comap hφ
  refine ⟨hφ_K, ?_⟩
  have hS_bdd_ker : ∀ y : closure S, x ≠ y.val := fun y hEq ↦ hx (hEq ▸ y.property)
  let W : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) := {q | q.1 ≠ q.2}
  have hF1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      outgoingHelmholtzKernel c q.1 q.2 ξ) W :=
    (contDiffOn_outgoingHelmholtzKernel_offDiag c ξ).continuousOn
  have hcont_ker : Continuous (fun y : closure S ↦ outgoingHelmholtzKernel c x y.val ξ) :=
    hF1.comp_continuous (continuous_const.prodMk continuous_subtypeVal) hS_bdd_ker
  by_cases hne : (closure S).Nonempty
  · have hd_pos : 0 < infDist x (closure S) :=
      (isClosed_closure.notMem_iff_infDist_pos hne).mp hx
    have hker_le : ∀ y : closure S,
        ‖outgoingHelmholtzKernel c x y.val ξ‖ ≤
          (4 * Real.pi * infDist x (closure S))⁻¹ := fun y ↦ by
      rw [norm_outgoingHelmholtzKernel]
      have hd : infDist x (closure S) ≤ ‖x - y.val‖ := by
        rw [← dist_eq_norm]
        exact infDist_le_dist_of_mem y.property
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hd (by positivity))
    have hre_K : Integrable (fun y : closure S ↦ (φ y.val).re) μK :=
      Complex.reCLM.integrable_comp hφ_K
    have him_K : Integrable (fun y : closure S ↦ (φ y.val).im) μK :=
      Complex.imCLM.integrable_comp hφ_K
    have hint1 : Integrable (fun y : closure S ↦
        (φ y.val).re • outgoingHelmholtzKernel c x y.val ξ) μK := by
      refine (hφ_K.norm.mul_const (4 * Real.pi * infDist x (closure S))⁻¹).mono'
        (hre_K.aestronglyMeasurable.smul hcont_ker.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (Complex.abs_re_le_norm _) (hker_le y) (norm_nonneg _) (norm_nonneg _)
    have hint2 : Integrable (fun y : closure S ↦
        (φ y.val).im • (Complex.I * outgoingHelmholtzKernel c x y.val ξ)) μK := by
      refine (hφ_K.norm.mul_const (4 * Real.pi * infDist x (closure S))⁻¹).mono'
        (him_K.aestronglyMeasurable.smul (continuous_const.mul hcont_ker).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
      exact mul_le_mul (Complex.abs_im_le_norm _) (hker_le y) (norm_nonneg _) (norm_nonneg _)
    rw [helmholtzSingleLayerOn_def, ← hmap, hemb.integral_map, ← integral_add hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Complex.real_smul, Complex.real_smul]
    calc outgoingHelmholtzKernel c x y.val ξ * φ y.val
        = outgoingHelmholtzKernel c x y.val ξ *
            (((φ y.val).re : ℂ) + ((φ y.val).im : ℂ) * Complex.I) := by
          rw [Complex.re_add_im]
      _ = ((φ y.val).re : ℂ) * outgoingHelmholtzKernel c x y.val ξ +
            ((φ y.val).im : ℂ) * (Complex.I * outgoingHelmholtzKernel c x y.val ξ) := by ring
  · have hS_emp : S = ∅ := eq_empty_of_subset subset_closure (not_nonempty_iff_eq_empty.mp hne)
    have : IsEmpty (closure S) := by simp [hS_emp]
    rw [helmholtzSingleLayerOn_def]
    simp [hS_emp, integral_of_isEmpty]

/-- For any bounded set `S ⊆ ℝ³` and `φ ∈ L¹(S, μHE[2]; ℂ)`, the Helmholtz single-layer potential
`helmholtzSingleLayerOn S c ξ φ` is `C^∞` on `(closure S)ᶜ`. -/
theorem contDiffOn_helmholtzSingleLayerOn {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS_bdd : Bornology.IsBounded S) (c ξ : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℂ} (hφ : IntegrableOn φ S μHE[2]) :
    ContDiffOn ℝ ∞ (helmholtzSingleLayerOn S c ξ φ) ((closure S)ᶜ) := by
  have : CompactSpace (closure S) := isCompact_iff_compactSpace.mp hS_bdd.isCompact_closure
  let μK : Measure (closure S) :=
    ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict S).comap (↑)
  have hφ_K : Integrable (fun y : closure S ↦ φ y.val) μK := (map_and_integrable_closure_comap hφ).2
  have hg₁ : Integrable (fun y : closure S ↦ (φ y.val).re) μK :=
    Complex.reCLM.integrable_comp hφ_K
  have hg₂ : Integrable (fun y : closure S ↦ (φ y.val).im) μK :=
    Complex.imCLM.integrable_comp hφ_K
  let W : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) := {q | q.1 ≠ q.2}
  have hW : IsOpen W := isOpen_ne_fun continuous_fst continuous_snd
  have hF₁ := contDiffOn_outgoingHelmholtzKernel_offDiag c ξ
  have hF₂ : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      Complex.I * outgoingHelmholtzKernel c q.1 q.2 ξ) W := contDiffOn_const.mul hF₁
  have hUW : ∀ x ∈ (closure S)ᶜ, ∀ y : closure S, (x, y.val) ∈ W :=
    fun x hx y hEq ↦ hx (by have hxy : x = y.val := hEq; exact hxy ▸ y.property)
  have hcd₁ := contDiffOn_integral_smul_of_contDiffOn (μ := μK) (n := (⊤ : ℕ∞))
    hg₁ continuous_subtypeVal hW hF₁ hUW
  have hcd₂ := contDiffOn_integral_smul_of_contDiffOn (μ := μK) (n := (⊤ : ℕ∞))
    hg₂ continuous_subtypeVal hW hF₂ hUW
  exact (hcd₁.add hcd₂).congr fun x hx ↦
    (helmholtzSingleLayerOn_eq_re_im_closure_integral c ξ hφ hx).2

/-- Pointwise exterior Helmholtz equation `Δ v + (ξ / c)² v = 0` on `(closure S)ᶜ` for
`v = helmholtzSingleLayerOn S c ξ φ` when `S ⊆ ℝ³` is bounded, `c > 0`, and
`φ ∈ L¹(S, μHE[2]; ℂ)`. -/
theorem laplacian_helmholtzSingleLayerOn {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS_bdd : Bornology.IsBounded S) {c : ℝ} (hc : 0 < c) (ξ : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℂ} (hφ : IntegrableOn φ S μHE[2])
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (closure S)ᶜ) :
    Δ (helmholtzSingleLayerOn S c ξ φ) x +
      (((ξ / c : ℝ) : ℂ) ^ 2) * helmholtzSingleLayerOn S c ξ φ x = 0 := by
  have : CompactSpace (closure S) := isCompact_iff_compactSpace.mp hS_bdd.isCompact_closure
  let μK : Measure (closure S) :=
    ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict S).comap (↑)
  have hdecomp_x := helmholtzSingleLayerOn_eq_re_im_closure_integral c ξ hφ hx
  have hφ_K : Integrable (fun y : closure S ↦ φ y.val) μK := hdecomp_x.1
  have hg₁ : Integrable (fun y : closure S ↦ (φ y.val).re) μK :=
    Complex.reCLM.integrable_comp hφ_K
  have hg₂ : Integrable (fun y : closure S ↦ (φ y.val).im) μK :=
    Complex.imCLM.integrable_comp hφ_K
  let W : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) := {q | q.1 ≠ q.2}
  have hW : IsOpen W := isOpen_ne_fun continuous_fst continuous_snd
  let F₁ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun q ↦ outgoingHelmholtzKernel c q.1 q.2 ξ
  let F₂ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun q ↦ Complex.I * outgoingHelmholtzKernel c q.1 q.2 ξ
  have hF₁ : ContDiffOn ℝ 2 F₁ W :=
    (contDiffOn_outgoingHelmholtzKernel_offDiag c ξ).of_le (WithTop.coe_le_coe.mpr le_top)
  have hF₂ : ContDiffOn ℝ 2 F₂ W := contDiffOn_const.mul hF₁
  have hUW : ∀ z ∈ (closure S)ᶜ, ∀ y : closure S, (z, y.val) ∈ W :=
    fun z hz y hEq ↦ hz (by have hzy : z = y.val := hEq; exact hzy ▸ y.property)
  let I₁ : EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun z ↦ ∫ y : closure S, (φ y.val).re • F₁ (z, y.val) ∂μK
  let I₂ : EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun z ↦ ∫ y : closure S, (φ y.val).im • F₂ (z, y.val) ∂μK
  have hopen : IsOpen (closure S)ᶜ := isClosed_closure.isOpen_compl
  have hcd₁ : ContDiffAt ℝ 2 I₁ x :=
    (contDiffOn_integral_smul_of_contDiffOn (μ := μK) (n := 2)
      hg₁ continuous_subtypeVal hW hF₁ hUW).contDiffAt (hopen.mem_nhds hx)
  have hcd₂ : ContDiffAt ℝ 2 I₂ x :=
    (contDiffOn_integral_smul_of_contDiffOn (μ := μK) (n := 2)
      hg₂ continuous_subtypeVal hW hF₂ hUW).contDiffAt (hopen.mem_nhds hx)
  have heq_on : EqOn (helmholtzSingleLayerOn S c ξ φ) (I₁ + I₂) (closure S)ᶜ :=
    fun z hz ↦ (helmholtzSingleLayerOn_eq_re_im_closure_integral c ξ hφ hz).2
  have hcongr_lap : Δ (helmholtzSingleLayerOn S c ξ φ) x = Δ (I₁ + I₂) x :=
    (laplacian_congr_nhds (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨(closure S)ᶜ, hopen.mem_nhds hx, heq_on⟩)).self_of_nhds
  rw [hcongr_lap, hcd₁.laplacian_add hcd₂, hdecomp_x.2]
  have hlap₁ := laplacian_integral_smul_of_contDiffOn (μ := μK) hg₁ continuous_subtypeVal
    hW hF₁ (hUW x hx)
  have hlap₂ := laplacian_integral_smul_of_contDiffOn (μ := μK) hg₂ continuous_subtypeVal
    hW hF₂ (hUW x hx)
  have hslice₁ : ∀ y : closure S,
      Δ (fun z ↦ F₁ (z, y.val)) x = -((((ξ / c : ℝ) : ℂ) ^ 2) * F₁ (x, y.val)) := fun y ↦
    eq_neg_of_add_eq_zero_left
      (laplacian_outgoingHelmholtzKernel hc (fun hEq : x = y.val ↦ hx (hEq ▸ y.property)) ξ)
  have hslice₂ : ∀ y : closure S,
      Δ (fun z ↦ F₂ (z, y.val)) x = -((((ξ / c : ℝ) : ℂ) ^ 2) * F₂ (x, y.val)) := fun y ↦ by
    have hxy : x ≠ y.val := fun hEq : x = y.val ↦ hx (hEq ▸ y.property)
    have hcd_ker : ContDiffAt ℝ 2 (fun z ↦ outgoingHelmholtzKernel c z y.val ξ) x :=
      ((contDiffOn_outgoingHelmholtzKernel c y.val ξ).contDiffAt
        (isOpen_compl_singleton.mem_nhds hxy)).of_le (WithTop.coe_le_coe.mpr le_top)
    let lI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I
    have hl := hcd_ker.laplacian_CLM_comp_left (l := lI)
    have hfn : (lI ∘ fun z ↦ outgoingHelmholtzKernel c z y.val ξ) = fun z ↦ F₂ (z, y.val) := by
      ext z; simp [lI, F₂]
    rw [hfn] at hl
    have hk := eq_neg_of_add_eq_zero_left (laplacian_outgoingHelmholtzKernel hc hxy ξ)
    dsimp [F₂]
    rw [show Δ (fun z ↦ Complex.I * outgoingHelmholtzKernel c z y.val ξ) x =
      Complex.I * Δ (fun z ↦ outgoingHelmholtzKernel c z y.val ξ) x by
        simpa only [Function.comp_apply, lI, ContinuousLinearMap.mul_apply'] using hl, hk]
    ring
  have hI₁ : Δ I₁ x = -((((ξ / c : ℝ) : ℂ) ^ 2) * I₁ x) := by
    dsimp only [I₁]
    rw [hlap₁, show (fun y : closure S ↦ (φ y.val).re • Δ (fun z ↦ F₁ (z, y.val)) x) =
      fun y : closure S ↦ -((((ξ / c : ℝ) : ℂ) ^ 2) * ((φ y.val).re • F₁ (x, y.val))) by
        ext y; rw [hslice₁ y, Complex.real_smul, Complex.real_smul]; ring,
      integral_neg, integral_const_mul]
  have hI₂ : Δ I₂ x = -((((ξ / c : ℝ) : ℂ) ^ 2) * I₂ x) := by
    dsimp only [I₂]
    rw [hlap₂, show (fun y : closure S ↦ (φ y.val).im • Δ (fun z ↦ F₂ (z, y.val)) x) =
      fun y : closure S ↦ -((((ξ / c : ℝ) : ℂ) ^ 2) * ((φ y.val).im • F₂ (x, y.val))) by
        ext y; rw [hslice₂ y, Complex.real_smul, Complex.real_smul]; ring,
      integral_neg, integral_const_mul]
  change Δ I₁ x + Δ I₂ x + (((ξ / c : ℝ) : ℂ) ^ 2) * (I₁ x + I₂ x) = 0
  rw [hI₁, hI₂]
  ring

private lemma satisfiesOutgoingSommerfeld_real_smul_kernel
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    {μK : Measure K} {g : K → ℝ} (hg : Integrable g μK)
    {c : ℝ} (hc : 0 < c) (ξ : ℝ) (α : ℂ) :
    SatisfiesOutgoingSommerfeld c ξ
      (fun x ↦ ∫ y : K, g y • (α * outgoingHelmholtzKernel c x y.val ξ) ∂μK) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let W : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) := {q | q.1 ≠ q.2}
  have hW : IsOpen W := isOpen_ne_fun continuous_fst continuous_snd
  let F : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun q ↦ α * outgoingHelmholtzKernel c q.1 q.2 ξ
  have hF : ContDiffOn ℝ 1 F W :=
    contDiffOn_const.mul
      ((contDiffOn_outgoingHelmholtzKernel_offDiag c ξ).of_le (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let R₀ : ℝ := max 1 R
  let C : ℝ := (∫ y : K, |g y| ∂μK) * (‖α‖ * ((1 + 2 * (|ξ| / c) * R₀) / Real.pi))
  rw [satisfiesOutgoingSommerfeld_iff, ← Metric.cobounded_eq_cocompact]
  have hfar : ∀ᶠ x : EuclideanSpace ℝ (Fin 3) in Bornology.cobounded (EuclideanSpace ℝ (Fin 3)),
      2 * R₀ < ‖x‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (2 * R₀))
  have hy_norm_le : ∀ y : K, ‖y.val‖ ≤ R₀ := fun y ↦
    (mem_closedBall_zero_iff.mp (hR y.property)).trans (le_max_right 1 R)
  have hxW_of_far : ∀ x : EuclideanSpace ℝ (Fin 3), 2 * R₀ < ‖x‖ → ∀ y : K, (x, y.val) ∈ W :=
    fun x hx y hEq ↦ by
      have hy1 : ‖y.val‖ ≤ R₀ := hy_norm_le y
      have hxy : ‖x‖ = ‖y.val‖ := congrArg norm (show x = y.val from hEq)
      have h1 : (1 : ℝ) ≤ R₀ := le_max_left 1 R
      linarith
  refine ⟨hfar.mono fun x hx ↦
    (hasFDerivAt_integral_smul_of_contDiffOn (μ := μK) hg continuous_subtypeVal hW hF
      (hxW_of_far x hx)).differentiableAt, ?_⟩
  have htend : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ C / ‖x‖)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ htend
  filter_upwards [hfar] with x hx
  have hx_pos : 0 < ‖x‖ :=
    lt_of_le_of_lt (mul_nonneg zero_le_two (le_max_of_le_left zero_le_one)) hx
  have hxW := hxW_of_far x hx
  have hfd := (hasFDerivAt_integral_smul_of_contDiffOn (μ := μK) hg continuous_subtypeVal
    hW hF hxW).fderiv
  have hintF : Integrable (fun y : K ↦ g y • F (x, y.val)) μK :=
    integrable_smul_of_continuousOn (μ := μK) hg continuous_subtypeVal hF.continuousOn hxW
  have hintDF : Integrable (fun y : K ↦ g y • fderiv ℝ (fun z ↦ F (z, y.val)) x) μK := by
    have hDcont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          fderiv ℝ (fun z ↦ F (z, p.2)) p.1) W :=
      (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hF) hW).continuousOn
    exact integrable_smul_of_continuousOn (μ := μK) hg continuous_subtypeVal hDcont hxW
  change ‖x‖ * ‖fderiv ℝ (fun z ↦ ∫ y : K, g y • F (z, y.val) ∂μK) x (‖x‖⁻¹ • x) +
    Complex.I * ((ξ / c : ℝ) : ℂ) * ∫ y : K, g y • F (x, y.val) ∂μK‖ ≤ C / ‖x‖
  rw [hfd]
  have hintDF_app : Integrable
      (fun y : K ↦ (g y • fderiv ℝ (fun z ↦ F (z, y.val)) x) (‖x‖⁻¹ • x)) μK :=
    (ContinuousLinearMap.apply ℝ ℂ (‖x‖⁻¹ • x)).integrable_comp hintDF
  rw [ContinuousLinearMap.integral_apply hintDF, ← integral_const_mul,
    ← integral_add hintDF_app (hintF.const_mul _)]
  have hpt : ∀ y : K,
      ‖(g y • fderiv ℝ (fun z ↦ F (z, y.val)) x) (‖x‖⁻¹ • x) +
          Complex.I * ((ξ / c : ℝ) : ℂ) * (g y • F (x, y.val))‖ ≤
        |g y| * (‖α‖ * (((1 + 2 * (|ξ| / c) * R₀) / Real.pi) / (‖x‖ ^ 2))) := by
    intro y
    have hxy_lt : 2 * max 1 ‖y.val‖ < ‖x‖ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (max_le (le_max_left 1 R) (hy_norm_le y)) zero_le_two) hx
    have hxy_ne : x ≠ y.val := fun hEq ↦ by
      have : ‖x‖ = ‖y.val‖ := congrArg norm hEq
      have : ‖y.val‖ ≤ max 1 ‖y.val‖ := le_max_right 1 ‖y.val‖
      have : (1 : ℝ) ≤ max 1 ‖y.val‖ := le_max_left 1 ‖y.val‖
      linarith
    have hdiff_ker : DifferentiableAt ℝ (fun z ↦ outgoingHelmholtzKernel c z y.val ξ) x :=
      (((contDiffOn_outgoingHelmholtzKernel c y.val ξ).contDiffAt
        (isOpen_compl_singleton.mem_nhds hxy_ne)).of_le (WithTop.coe_le_coe.mpr le_top) :
        ContDiffAt ℝ 1 _ x).differentiableAt one_ne_zero
    have hfd_mul : fderiv ℝ (fun z ↦ F (z, y.val)) x (‖x‖⁻¹ • x) =
        α * fderiv ℝ (fun z ↦ outgoingHelmholtzKernel c z y.val ξ) x (‖x‖⁻¹ • x) := by
      dsimp [F]
      rw [(hdiff_ker.hasFDerivAt.const_mul α).fderiv]
      simp
      ring
    have hrad := radiationDefect_outgoingHelmholtzKernel_le hc hxy_lt ξ
    have hrad_div :
        ‖fderiv ℝ (fun z ↦ outgoingHelmholtzKernel c z y.val ξ) x (‖x‖⁻¹ • x) +
            Complex.I * ((ξ / c : ℝ) : ℂ) * outgoingHelmholtzKernel c x y.val ξ‖ ≤
          ((1 + 2 * (|ξ| / c) * R₀) / Real.pi) / (‖x‖ ^ 2) := by
      have h1 : ((1 + 2 * (|ξ| / c) * ‖y.val‖) / Real.pi) / ‖x‖ ≤
          ((1 + 2 * (|ξ| / c) * R₀) / Real.pi) / ‖x‖ := by
        gcongr; exact hy_norm_le y
      have h2 := hrad.trans h1
      rw [le_div_iff₀ (sq_pos_of_pos hx_pos)]
      have h4 : (((1 + 2 * (|ξ| / c) * R₀) / Real.pi) / ‖x‖) * ‖x‖ =
          (1 + 2 * (|ξ| / c) * R₀) / Real.pi := div_mul_cancel₀ _ hx_pos.ne'
      have h5 := mul_le_mul_of_nonneg_right h2 hx_pos.le
      rw [h4] at h5
      nlinarith [hx_pos]
    simp only [smul_apply, Complex.real_smul]
    rw [hfd_mul]
    have hrew : (g y : ℂ) * (α * fderiv ℝ (fun z ↦ outgoingHelmholtzKernel c z y.val ξ) x
          (‖x‖⁻¹ • x)) + Complex.I * ((ξ / c : ℝ) : ℂ) * ((g y : ℂ) * F (x, y.val)) =
        (g y : ℂ) * (α * (fderiv ℝ (fun z ↦ outgoingHelmholtzKernel c z y.val ξ) x (‖x‖⁻¹ • x) +
          Complex.I * ((ξ / c : ℝ) : ℂ) * outgoingHelmholtzKernel c x y.val ξ)) := by
      dsimp [F]; ring
    rw [hrew, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hrad_div (norm_nonneg α)) (abs_nonneg _)
  have hint_maj : Integrable
      (fun y : K ↦ |g y| * (‖α‖ * (((1 + 2 * (|ξ| / c) * R₀) / Real.pi) / (‖x‖ ^ 2)))) μK :=
    hg.norm.mul_const _
  have hint_norm := (norm_integral_le_of_norm_le hint_maj (Eventually.of_forall hpt)).trans_eq
    (integral_mul_const _ _)
  calc ‖x‖ * ‖∫ y : K, ((g y • fderiv ℝ (fun z ↦ F (z, y.val)) x) (‖x‖⁻¹ • x) +
          Complex.I * ((ξ / c : ℝ) : ℂ) * (g y • F (x, y.val))) ∂μK‖
      ≤ ‖x‖ * ((∫ y : K, |g y| ∂μK) *
          (‖α‖ * (((1 + 2 * (|ξ| / c) * R₀) / Real.pi) / (‖x‖ ^ 2)))) :=
        mul_le_mul_of_nonneg_left hint_norm hx_pos.le
    _ = C / ‖x‖ := by
        dsimp [C]
        field_simp [hx_pos.ne']

/-- Outgoing Sommerfeld radiation condition for `helmholtzSingleLayerOn S c ξ φ` on any bounded
set `S ⊆ ℝ³` with `c > 0` and `φ ∈ L¹(S, μHE[2]; ℂ)`. -/
theorem satisfiesOutgoingSommerfeld_helmholtzSingleLayerOn {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS_bdd : Bornology.IsBounded S) {c : ℝ} (hc : 0 < c) (ξ : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℂ} (hφ : IntegrableOn φ S μHE[2]) :
    SatisfiesOutgoingSommerfeld c ξ (helmholtzSingleLayerOn S c ξ φ) := by
  have hK : IsCompact (closure S) := hS_bdd.isCompact_closure
  let μK : Measure (closure S) :=
    ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict S).comap (↑)
  have hφ_K : Integrable (fun y : closure S ↦ φ y.val) μK := (map_and_integrable_closure_comap hφ).2
  have hsom₁ := satisfiesOutgoingSommerfeld_real_smul_kernel hK
    (Complex.reCLM.integrable_comp hφ_K) hc ξ (1 : ℂ)
  have hsom₂ := satisfiesOutgoingSommerfeld_real_smul_kernel hK
    (Complex.imCLM.integrable_comp hφ_K) hc ξ Complex.I
  rw [satisfiesOutgoingSommerfeld_iff, ← Metric.cobounded_eq_cocompact] at hsom₁ hsom₂ ⊢
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let U : Set (EuclideanSpace ℝ (Fin 3)) := (closure S)ᶜ
  have hU_open : IsOpen U := isClosed_closure.isOpen_compl
  have hfar_U : ∀ᶠ x : EuclideanSpace ℝ (Fin 3) in Bornology.cobounded (EuclideanSpace ℝ (Fin 3)),
      x ∈ U := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (max 1 R))]
      with x hx hmem
    have : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hR hmem)
    have : R ≤ max 1 R := le_max_right 1 R
    linarith
  let I₁ : EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun x ↦ ∫ y : closure S, (φ y.val).re • ((1 : ℂ) * outgoingHelmholtzKernel c x y.val ξ) ∂μK
  let I₂ : EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun x ↦ ∫ y : closure S, (φ y.val).im • (Complex.I * outgoingHelmholtzKernel c x y.val ξ) ∂μK
  have heq_U : ∀ x ∈ U, helmholtzSingleLayerOn S c ξ φ x = I₁ x + I₂ x := fun x hx ↦ by
    simpa only [I₁, I₂, one_mul] using
      (helmholtzSingleLayerOn_eq_re_im_closure_integral c ξ hφ hx).2
  refine ⟨(hfar_U.and (hsom₁.1.and hsom₂.1)).mono fun x ⟨hxU, hd1, hd2⟩ ↦ ?_, ?_⟩
  · exact (hd1.add hd2).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hxU, fun z hz ↦ heq_U z hz⟩)
  · have htend0 : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (‖x‖ * ‖fderiv ℝ I₁ x (‖x‖⁻¹ • x) + Complex.I * ((ξ / c : ℝ) : ℂ) * I₁ x‖) +
          (‖x‖ * ‖fderiv ℝ I₂ x (‖x‖⁻¹ • x) + Complex.I * ((ξ / c : ℝ) : ℂ) * I₂ x‖))
        (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
      have hadd := hsom₁.2.add hsom₂.2
      rw [add_zero] at hadd
      exact hadd
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ htend0
    filter_upwards [hfar_U, hsom₁.1, hsom₂.1] with x hxU hd1 hd2
    have hev : helmholtzSingleLayerOn S c ξ φ =ᶠ[𝓝 x] fun z ↦ I₁ z + I₂ z :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hxU, fun z hz ↦ heq_U z hz⟩
    have hfd_add : fderiv ℝ (fun z ↦ I₁ z + I₂ z) x = fderiv ℝ I₁ x + fderiv ℝ I₂ x :=
      (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv
    rw [hev.fderiv_eq, hfd_add, heq_U x hxU, add_apply]
    have hrew : (fderiv ℝ I₁ x (‖x‖⁻¹ • x) + fderiv ℝ I₂ x (‖x‖⁻¹ • x)) +
          Complex.I * ((ξ / c : ℝ) : ℂ) * (I₁ x + I₂ x) =
        (fderiv ℝ I₁ x (‖x‖⁻¹ • x) + Complex.I * ((ξ / c : ℝ) : ℂ) * I₁ x) +
        (fderiv ℝ I₂ x (‖x‖⁻¹ • x) + Complex.I * ((ξ / c : ℝ) : ℂ) * I₂ x) := by ring
    rw [hrew]
    nlinarith [norm_add_le
      (fderiv ℝ I₁ x (‖x‖⁻¹ • x) + Complex.I * ((ξ / c : ℝ) : ℂ) * I₁ x)
      (fderiv ℝ I₂ x (‖x‖⁻¹ • x) + Complex.I * ((ξ / c : ℝ) : ℂ) * I₂ x), norm_nonneg x]

end OutgoingWavesAndHelmholtz

end TauCeti

end
