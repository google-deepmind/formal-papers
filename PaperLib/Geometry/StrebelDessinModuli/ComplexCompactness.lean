module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Complex Compactness, Primitives on Convex Domains, Montel, and Hurwitz

Under standard Lean axioms, complex analysis toolkit for moduli compactness on `OnePoint ℂ`:

* `exists_primitive_on_convex`: every holomorphic function on a convex open subset of `ℂ` has a
  global holomorphic primitive.
* `integral_comp_deriv_eq_zero_of_convex`: closed `C^1` loop integrals of holomorphic functions on
  convex open subsets of `ℂ` vanish.
* `montel_tendstoLocallyUniformlyOn`: Montel's theorem on any open `U ⊆ ℂ` for uniformly bounded
  sequences of holomorphic functions, deduced from `BoundedContinuousFunction.arzela_ascoli` and
  Cauchy's derivative bound `Complex.norm_cderiv_le`.
* `hurwitz_exists_root_of_tendstoLocallyUniformlyOn`,
  `hurwitz_injOn_of_tendstoLocallyUniformlyOn`,
  `hurwitz_disjoint_image_of_tendstoLocallyUniformlyOn`: Hurwitz root-persistence, injectivity, and
  image-disjointness under locally uniform holomorphic convergence.
* `abs_det_fderiv_of_hasDerivAt`: real Jacobian determinant `|det(Df)| = ‖f'‖²` for complex
  differentiable maps `ℂ → ℂ`.
-/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction

namespace TauCeti.RiemannSurface

/-! ### 1. Global Primitives and Loop Integrals on Convex Open Domains -/

private theorem integral_radialPrimitive_deriv_eq {Ω : Set ℂ} {f : ℂ → ℂ} {z₀ z : ℂ}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, z₀ + (t : ℂ) * (z - z₀) ∈ Ω)
    (hcont : ContinuousOn (fun t : ℝ ↦
      deriv f (z₀ + (t : ℂ) * (z - z₀)) * (t : ℂ) * (z - z₀) +
        f (z₀ + (t : ℂ) * (z - z₀))) (Set.Icc 0 1)) :
    ∫ t in (0 : ℝ)..1,
      (deriv f (z₀ + (t : ℂ) * (z - z₀)) * (t : ℂ) * (z - z₀) +
        f (z₀ + (t : ℂ) * (z - z₀))) = f z := by
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) * f (z₀ + (s : ℂ) * (z - z₀)))
        (deriv f (z₀ + (t : ℂ) * (z - z₀)) * (t : ℂ) * (z - z₀) +
          f (z₀ + (t : ℂ) * (z - z₀))) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpt : z₀ + (t : ℂ) * (z - z₀) ∈ Ω := hseg t ht
    have hf_at : HasDerivAt f (deriv f (z₀ + (t : ℂ) * (z - z₀))) (z₀ + (t : ℂ) * (z - z₀)) :=
      (hf.differentiableAt (hΩ.mem_nhds hpt)).hasDerivAt
    have harg : HasDerivAt (fun s : ℝ ↦ z₀ + (s : ℂ) * (z - z₀)) (z - z₀) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.mul_const (z - z₀)).const_add z₀
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (z₀ + (s : ℂ) * (z - z₀)))
        (deriv f (z₀ + (t : ℂ) * (z - z₀)) * (z - z₀)) t := hf_at.comp t harg
    have hprod := (Complex.ofRealCLM.hasDerivAt (x := t)).mul hcomp
    refine hprod.congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
    (hcont.intervalIntegrable_of_Icc zero_le_one)]
  simp

private theorem hasDerivAt_radialPrimitive {Ω : Set ℂ} {f : ℂ → ℂ} {z₀ z : ℂ}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hz₀ : z₀ ∈ Ω) (hz : z ∈ Ω)
    (hf : DifferentiableOn ℂ f Ω) :
    HasDerivAt (fun w ↦ ∫ t in (0 : ℝ)..1, f (z₀ + (t : ℂ) * (w - z₀)) * (w - z₀)) (f z) z := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hΩ z hz
  have hcl_sub : Metric.closedBall z (r / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hmem_seg : ∀ w ∈ Metric.closedBall z (r / 2), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      z₀ + (t : ℂ) * (w - z₀) ∈ Ω := by
    intro w hw t ht
    have hseg : z₀ + (t : ℂ) * (w - z₀) = (1 - t) • z₀ + t • w := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [hseg]
    exact hconv hz₀ (hcl_sub hw) (by linarith [ht.2]) ht.1 (by ring)
  have hf'_cont : ContinuousOn (deriv f) Ω :=
    fun w hw ↦ ((hf.analyticOnNhd hΩ) w hw).deriv.continuousAt.continuousWithinAt
  have hγ_cont : Continuous (fun p : ℂ × ℝ ↦ z₀ + (p.2 : ℂ) * (p.1 - z₀)) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul
      (continuous_fst.sub continuous_const))
  let S : Set (ℂ × ℝ) := Metric.closedBall z (r / 2) ×ˢ Set.Icc (0 : ℝ) 1
  have hS_comp : IsCompact S := (isCompact_closedBall z (r / 2)).prod isCompact_Icc
  let F' : ℂ → ℝ → ℂ := fun w t ↦
    deriv f (z₀ + (t : ℂ) * (w - z₀)) * (t : ℂ) * (w - z₀) + f (z₀ + (t : ℂ) * (w - z₀))
  have hF'_cont_prod : ContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2) S := by
    have h1 : ContinuousOn (fun p : ℂ × ℝ ↦ deriv f (z₀ + (p.2 : ℂ) * (p.1 - z₀))) S :=
      hf'_cont.comp hγ_cont.continuousOn (fun p hp ↦ hmem_seg p.1 hp.1 p.2 hp.2)
    have h2 : ContinuousOn (fun p : ℂ × ℝ ↦ f (z₀ + (p.2 : ℂ) * (p.1 - z₀))) S :=
      hf.continuousOn.comp hγ_cont.continuousOn (fun p hp ↦ hmem_seg p.1 hp.1 p.2 hp.2)
    exact ((h1.mul (Complex.continuous_ofReal.comp continuous_snd).continuousOn).mul
      (continuous_fst.sub continuous_const).continuousOn).add h2
  have hF'_uc : UniformContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2) S :=
    hS_comp.uniformContinuousOn_of_continuous hF'_cont_prod
  have hF'_cont_z : ContinuousOn (fun t : ℝ ↦ F' z t) (Set.Icc 0 1) := by
    have hγz : Continuous (fun t : ℝ ↦ z₀ + (t : ℂ) * (z - z₀)) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h1 : ContinuousOn (fun t : ℝ ↦ deriv f (z₀ + (t : ℂ) * (z - z₀))) (Set.Icc 0 1) :=
      hf'_cont.comp hγz.continuousOn
        (fun t ht ↦ hmem_seg z (Metric.mem_closedBall_self (half_pos hr_pos).le) t ht)
    have h2 : ContinuousOn (fun t : ℝ ↦ f (z₀ + (t : ℂ) * (z - z₀))) (Set.Icc 0 1) :=
      hf.continuousOn.comp hγz.continuousOn
        (fun t ht ↦ hmem_seg z (Metric.mem_closedBall_self (half_pos hr_pos).le) t ht)
    exact ((h1.mul Complex.continuous_ofReal.continuousOn).mul continuousOn_const).add h2
  have hftc : ∫ t in (0 : ℝ)..1, F' z t = f z :=
    integral_radialPrimitive_deriv_eq hΩ hf
      (fun t ht ↦ hmem_seg z (Metric.mem_closedBall_self (half_pos hr_pos).le) t ht) hF'_cont_z
  have hF_int : ∀ w ∈ Metric.closedBall z (r / 2),
      IntervalIntegrable (fun t : ℝ ↦ f (z₀ + (t : ℂ) * (w - z₀)) * (w - z₀)) volume 0 1 := by
    intro w hw
    have hc : ContinuousOn (fun t : ℝ ↦ f (z₀ + (t : ℂ) * (w - z₀)) * (w - z₀)) (Set.Icc 0 1) :=
      (hf.continuousOn.comp (continuous_const.add (Complex.continuous_ofReal.mul
        continuous_const)).continuousOn (fun t ht ↦ hmem_seg w hw t ht)).mul continuousOn_const
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have hF'_int_z : IntervalIntegrable (F' z) volume 0 1 :=
    hF'_cont_z.intervalIntegrable_of_Icc zero_le_one
  have hF_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Metric.ball z (r / 2),
      HasDerivAt (fun w : ℂ ↦ f (z₀ + (t : ℂ) * (w - z₀)) * (w - z₀)) (F' u t) u := by
    intro t ht u hu
    have hpt : z₀ + (t : ℂ) * (u - z₀) ∈ Ω := hmem_seg u (Metric.ball_subset_closedBall hu) t ht
    have hf_at : HasDerivAt f (deriv f (z₀ + (t : ℂ) * (u - z₀))) (z₀ + (t : ℂ) * (u - z₀)) :=
      (hf.differentiableAt (hΩ.mem_nhds hpt)).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ z₀ + (t : ℂ) * (w - z₀)) (t : ℂ) u := by
      simpa using (((hasDerivAt_id u).sub_const z₀).const_mul (t : ℂ)).const_add z₀
    have hcomp : HasDerivAt (fun w : ℂ ↦ f (z₀ + (t : ℂ) * (w - z₀)))
        (deriv f (z₀ + (t : ℂ) * (u - z₀)) * (t : ℂ)) u := hf_at.comp u hlin
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ f (z₀ + (t : ℂ) * (w - z₀))) u :=
      hcomp.differentiableAt
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ w - z₀) u :=
      ((hasDerivAt_id u).sub_const z₀).differentiableAt
    have hmul : HasDerivAt (fun w : ℂ ↦ f (z₀ + (t : ℂ) * (w - z₀)) * (w - z₀))
        (deriv (fun w : ℂ ↦ f (z₀ + (t : ℂ) * (w - z₀)) * (w - z₀)) u) u :=
      (h1.fun_mul h2).hasDerivAt
    rw [deriv_fun_mul h1 h2, hcomp.deriv, ((hasDerivAt_id' u).sub_const z₀).deriv, mul_one] at hmul
    exact hmul
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hF'_uc ε hε
  let δ : ℝ := min (r / 2) δ₀
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) hδ₀_pos
  filter_upwards [Metric.ball_mem_nhds z hδ_pos] with w hw
  have hw_cl : w ∈ Metric.closedBall z (r / 2) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hw)
  have hsub_int :
      (∫ t in (0 : ℝ)..1, f (z₀ + (t : ℂ) * (w - z₀)) * (w - z₀)) -
        (∫ t in (0 : ℝ)..1, f (z₀ + (t : ℂ) * (z - z₀)) * (z - z₀)) - (w - z) * f z =
      ∫ t in (0 : ℝ)..1,
        (f (z₀ + (t : ℂ) * (w - z₀)) * (w - z₀) -
          f (z₀ + (t : ℂ) * (z - z₀)) * (z - z₀) - (w - z) * F' z t) := by
    rw [← hftc, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hF_int w hw_cl)
        (hF_int z (Metric.mem_closedBall_self (half_pos hr_pos).le)),
      ← intervalIntegral.integral_sub
        ((hF_int w hw_cl).sub (hF_int z (Metric.mem_closedBall_self (half_pos hr_pos).le)))
        (hF'_int_z.const_mul (w - z))]
  have hpt_le : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖f (z₀ + (t : ℂ) * (w - z₀)) * (w - z₀) -
        f (z₀ + (t : ℂ) * (z - z₀)) * (z - z₀) - (w - z) * F' z t‖ ≤ ε * ‖w - z‖ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
    let g : ℂ → ℂ := fun u ↦ f (z₀ + (t : ℂ) * (u - z₀)) * (u - z₀) - u * F' z t
    have hg_diff : ∀ u ∈ Metric.ball z δ, HasDerivAt g (F' u t - F' z t) u := fun u hu ↦
      (hF_diff t ht_icc u (Metric.ball_subset_ball (min_le_left _ _) hu)).sub
        (by simpa using (hasDerivAt_id u).mul_const (F' z t))
    have hg_bound : ∀ u ∈ Metric.ball z δ, ‖deriv g u‖ ≤ ε := by
      intro u hu
      rw [(hg_diff u hu).deriv]
      have hu_S : (u, t) ∈ S :=
        ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hu), ht_icc⟩
      have hz_S : (z, t) ∈ S := ⟨Metric.mem_closedBall_self (half_pos hr_pos).le, ht_icc⟩
      have hdist_ut : dist (u, t) (z, t) < δ₀ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact lt_of_lt_of_le hu (min_le_right _ _)
      exact le_of_lt (by simpa only [dist_eq_norm] using hδ₀ (u, t) hu_S (z, t) hz_S hdist_ut)
    have hmvt := (convex_ball z δ).norm_image_sub_le_of_norm_deriv_le
      (fun u hu ↦ (hg_diff u hu).differentiableAt) hg_bound (Metric.mem_ball_self hδ_pos) hw
    have hgeq : g w - g z =
        f (z₀ + (t : ℂ) * (w - z₀)) * (w - z₀) -
          f (z₀ + (t : ℂ) * (z - z₀)) * (z - z₀) - (w - z) * F' z t := by
      dsimp only [g]; ring
    rwa [hgeq] at hmvt
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt_le
  rw [show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at hnorm
  simpa only [hsub_int, smul_eq_mul] using hnorm

/-- Every holomorphic function on a convex open subset of `ℂ` admits a global holomorphic
primitive. -/
theorem exists_primitive_on_convex {Ω : Set ℂ} {f : ℂ → ℂ}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hf : DifferentiableOn ℂ f Ω) :
    ∃ G : ℂ → ℂ, ∀ z ∈ Ω, HasDerivAt G (f z) z := by
  by_cases hne : Ω.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    exact ⟨fun w ↦ ∫ t in (0 : ℝ)..1, f (z₀ + (t : ℂ) * (w - z₀)) * (w - z₀),
      fun z hz ↦ hasDerivAt_radialPrimitive hΩ hconv hz₀ hz hf⟩
  · exact ⟨0, fun z hz ↦ (hne ⟨z, hz⟩).elim⟩

/-- The contour integral of a holomorphic function on a convex open subset of `ℂ` around any
closed `C^1` loop vanishes. -/
theorem integral_comp_deriv_eq_zero_of_convex {Ω : Set ℂ} {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hf : DifferentiableOn ℂ f Ω)
    (hγ_mem : ∀ t ∈ Set.Icc a b, γ t ∈ Ω)
    (hγ_diff : ∀ t ∈ Set.Icc a b, HasDerivAt γ (deriv γ t) t)
    (hγ_cont : ContinuousOn (deriv γ) (Set.Icc a b))
    (hclosed : γ a = γ b) :
    ∫ t in a..b, f (γ t) * deriv γ t = 0 := by
  obtain ⟨G, hG⟩ := exists_primitive_on_convex hΩ hconv hf
  have hcomp : ∀ t ∈ Set.uIcc a b, HasDerivAt (G ∘ γ) (f (γ t) * deriv γ t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact (hG (γ t) (hγ_mem t ht)).comp t (hγ_diff t ht)
  have hγ_c : ContinuousOn γ (Set.Icc a b) :=
    fun t ht ↦ (hγ_diff t ht).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun t ↦ f (γ t) * deriv γ t) volume a b :=
    ((hf.continuousOn.comp hγ_c hγ_mem).mul hγ_cont).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint, comp_apply, comp_apply, hclosed,
    sub_self]

/-! ### 2. Montel's Theorem on Arbitrary Open Subsets of `ℂ` -/

/-- Uniform convergence on a single closed ball `closedBall c r` for a uniformly bounded sequence
of functions holomorphic on `closedBall c (2 * r)`. -/
private theorem exists_subseq_tendstoUniformlyOn_closedBall
    {f : ℕ → ℂ → ℂ} {U : Set ℂ} {c : ℂ} {r M : ℝ}
    (hU : IsOpen U) (hr : 0 < r) (hM : 0 ≤ M)
    (hsub : Metric.closedBall c (2 * r) ⊆ U)
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hbdd : ∀ n, ∀ z ∈ U, ‖f n z‖ ≤ M) :
    ∃ (σ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono σ ∧
      TendstoUniformlyOn (fun n ↦ f (σ n)) g atTop (Metric.closedBall c r) := by
  let K : Set ℂ := Metric.closedBall c r
  have hderiv_le : ∀ n, ∀ z ∈ K, ‖deriv (f n) z‖ ≤ M / r := by
    intro n z hz
    have hzr : Metric.closedBall z r ⊆ U := by
      intro w hw
      apply hsub
      rw [Metric.mem_closedBall] at hz hw ⊢
      calc dist w c ≤ dist w z + dist z c := dist_triangle w z c
        _ ≤ r + r := add_le_add hw hz
        _ = 2 * r := by ring
    rw [← Complex.cderiv_eq_deriv hU (hf n) hr hzr]
    exact Complex.norm_cderiv_le hr fun w hw ↦
      hbdd n w (hzr (Metric.sphere_subset_closedBall hw))
  have hlip : ∀ n, ∀ x ∈ K, ∀ y ∈ K, ‖f n x - f n y‖ ≤ (M / r) * ‖x - y‖ := by
    intro n x hx y hy
    have hK_sub : K ⊆ U := (Metric.closedBall_subset_closedBall (by linarith)).trans hsub
    have hconv : Convex ℝ K := convex_closedBall c r
    exact hconv.norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (hf n).differentiableAt (hU.mem_nhds (hK_sub hz)))
      (hderiv_le n) hy hx
  let F : ℕ → (K →ᵇ ℂ) := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K ↦ f n x.val, ((hf n).continuousOn.mono
        ((Metric.closedBall_subset_closedBall (by linarith)).trans hsub)).comp_continuous
        continuous_subtypeVal (fun x ↦ x.property)⟩
  let A : Set (K →ᵇ ℂ) := Set.range F
  have hA_in : ∀ (φ : K →ᵇ ℂ) (x : K), φ ∈ A → φ x ∈ Metric.closedBall (0 : ℂ) M := by
    rintro _ x ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact hbdd n x.val (hsub (Metric.closedBall_subset_closedBall (by linarith) x.property))
  have hA_eq : Equicontinuous (fun (φ : A) (x : K) ↦ φ.val x) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let L : ℝ := M / r + 1
    have hL : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL, fun y hy φ ↦ ?_⟩
    obtain ⟨n, hn⟩ := φ.property
    rw [← hn]
    change dist (f n x.val) (f n y.val) < ε
    rw [dist_eq_norm]
    have hdist_xy : ‖x.val - y.val‖ < ε / L := by
      rw [← dist_eq_norm, dist_comm]
      exact hy
    calc ‖f n x.val - f n y.val‖ ≤ (M / r) * ‖x.val - y.val‖ :=
      hlip n x.val x.property y.val y.property
      _ ≤ L * ‖x.val - y.val‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist_xy hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  have hcomp_cl : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) M)
      (isCompact_closedBall 0 M) A hA_in hA_eq
  obtain ⟨g₀, -, σ, hσ_mono, hσ_tend⟩ :=
    hcomp_cl.tendsto_subseq (fun n ↦ subset_closure ⟨n, rfl⟩)
  let g : ℂ → ℂ := Function.extend (Subtype.val : K → ℂ) (g₀ : K → ℂ) 0
  refine ⟨σ, g, hσ_mono, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hσ_tend) ε hε] with n hn z hz
  have hdist : dist (F (σ n) ⟨z, hz⟩) (g₀ ⟨z, hz⟩) < ε :=
    lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (f := F (σ n)) (g := g₀) ⟨z, hz⟩) hn
  have hgz : g z = g₀ ⟨z, hz⟩ :=
    Function.Injective.extend_apply (Subtype.val_injective (p := (· ∈ K))) (g₀ : K → ℂ) 0 ⟨z, hz⟩
  rw [dist_comm, hgz]
  simpa only [F, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using hdist

/-- **Montel's theorem**: any uniformly bounded sequence of holomorphic functions on an open set
`U ⊆ ℂ` has a subsequence converging locally uniformly on `U` to a holomorphic function. -/
theorem montel_tendstoLocallyUniformlyOn {f : ℕ → ℂ → ℂ} {U : Set ℂ} {M : ℝ}
    (hU : IsOpen U) (hM : 0 ≤ M)
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hbdd : ∀ n, ∀ z ∈ U, ‖f n z‖ ≤ M) :
    ∃ (σ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono σ ∧ DifferentiableOn ℂ g U ∧
      TendstoLocallyUniformlyOn (fun n ↦ f (σ n)) g atTop U := by
  let BallSpec := ℚ × ℚ × ℚ
  let centerOf : BallSpec → ℂ := fun b ↦ ((b.1 : ℝ) : ℂ) + ((b.2.1 : ℝ) : ℂ) * Complex.I
  let radOf : BallSpec → ℝ := fun b ↦ (b.2.2 : ℝ)
  let Good : BallSpec → Prop := fun b ↦
    0 < radOf b ∧ Metric.closedBall (centerOf b) (2 * radOf b) ⊆ U
  obtain ⟨enum, henum⟩ := (Set.countable_univ (α := BallSpec)).exists_eq_range
    (Set.univ_nonempty (α := BallSpec))
  have hstep : ∀ (m : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        (Good (enum m) → ∃ g : ℂ → ℂ,
          TendstoUniformlyOn (fun n ↦ f ((σ ∘ τ) n)) g atTop
            (Metric.closedBall (centerOf (enum m)) (radOf (enum m)))) := by
    intro m σ _
    by_cases hG : Good (enum m)
    · obtain ⟨τ, g, hτ, hconv⟩ := exists_subseq_tendstoUniformlyOn_closedBall hU hG.1 hM hG.2
        (fun n ↦ hf (σ n)) (fun n z hz ↦ hbdd (σ n) z hz)
      exact ⟨τ, hτ, fun _ ↦ ⟨g, hconv⟩⟩
    · exact ⟨id, strictMono_id, fun h ↦ (hG h).elim⟩
  let nextChain : (m : ℕ) → (σ : {s : ℕ → ℕ // StrictMono s}) →
      {s : ℕ → ℕ // StrictMono s ∧ (∃ ρ, StrictMono ρ ∧ s = σ.val ∘ ρ) ∧
        (Good (enum m) → ∃ g : ℂ → ℂ,
          TendstoUniformlyOn (fun n ↦ f (s n)) g atTop
            (Metric.closedBall (centerOf (enum m)) (radOf (enum m))))} :=
    fun m σ ↦
      let h := hstep m σ.val σ.property
      ⟨σ.val ∘ h.choose, σ.property.comp h.choose_spec.1, ⟨h.choose, h.choose_spec.1, rfl⟩,
        h.choose_spec.2⟩
  let chain : ℕ → {s : ℕ → ℕ // StrictMono s} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m cur ↦ ⟨(nextChain m cur).val, (nextChain m cur).property.1⟩
  have hchain_sub : ∀ m, ∃ ρ, StrictMono ρ ∧ (chain (m + 1)).val = (chain m).val ∘ ρ :=
    fun m ↦ (nextChain m (chain m)).property.2.1
  have hchain_le : ∀ m k, ∃ ρ, StrictMono ρ ∧ (chain (m + k)).val = (chain m).val ∘ ρ := by
    intro m k
    induction k with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ k ih =>
      obtain ⟨ρ₁, hρ₁, h1⟩ := ih
      obtain ⟨ρ₂, hρ₂, h2⟩ := hchain_sub (m + k)
      refine ⟨ρ₁ ∘ ρ₂, hρ₁.comp hρ₂, ?_⟩
      change (chain (m + k + 1)).val = (chain m).val ∘ (ρ₁ ∘ ρ₂)
      rw [h2, h1]; rfl
  let diag : ℕ → ℕ := fun n ↦ (chain (n + 1)).val n
  have hdiag_mono : StrictMono diag := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    obtain ⟨ρ, hρ, hstep_eq⟩ := hchain_sub (n + 1)
    have hle : n + 1 ≤ ρ (n + 1) := hρ.id_le (n + 1)
    have hlt : n < ρ (n + 1) := by omega
    calc diag n = (chain (n + 1)).val n := rfl
      _ < (chain (n + 1)).val (ρ (n + 1)) := (chain (n + 1)).property hlt
      _ = diag (n + 1) := by dsimp only [diag]; rw [hstep_eq]; rfl
  have hball_conv : ∀ m, Good (enum m) → ∃ g : ℂ → ℂ,
      TendstoUniformlyOn (fun n ↦ f (diag n)) g atTop
        (Metric.closedBall (centerOf (enum m)) (radOf (enum m))) := by
    intro m hG
    obtain ⟨g, hg⟩ := (nextChain m (chain m)).property.2.2 hG
    have hex : ∀ k, ∃ j, diag (m + k) = (chain (m + 1)).val j := by
      intro k
      obtain ⟨ρ, _, hρ_eq⟩ := hchain_le (m + 1) k
      have hidx : m + 1 + k = m + k + 1 := by omega
      refine ⟨ρ (m + k), ?_⟩
      dsimp only [diag]; rw [← hidx, hρ_eq]; rfl
    choose η hη using hex
    have hη_mono : StrictMono η := by
      intro a b hab
      by_contra hle
      have h1 : diag (m + a) < diag (m + b) := hdiag_mono (by omega)
      rw [hη a, hη b] at h1
      exact not_lt.mpr ((chain (m + 1)).property.monotone (not_lt.mp hle)) h1
    refine ⟨g, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff] at hg ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hg ε hε)
    refine Filter.eventually_atTop.mpr ⟨m + N, fun n hn z hz ↦ ?_⟩
    have hidx : n = m + (n - m) := by omega
    rw [hidx, hη (n - m)]
    have hge : N ≤ η (n - m) := le_trans (by omega : N ≤ n - m) (hη_mono.id_le (n - m))
    exact hN (η (n - m)) hge z hz
  have hcover : ∀ z ∈ U, ∃ m, Good (enum m) ∧
      z ∈ Metric.ball (centerOf (enum m)) (radOf (enum m)) := by
    intro z hz
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU z hz
    obtain ⟨q_r, hqr_pos, hqr_lt⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 4 by linarith)
    obtain ⟨q_x, hqx_gt, hqx_lt⟩ := exists_rat_btwn (show z.re - (q_r : ℝ) / 2 < z.re by linarith)
    obtain ⟨q_y, hqy_gt, hqy_lt⟩ := exists_rat_btwn (show z.im - (q_r : ℝ) / 2 < z.im by linarith)
    let b : BallSpec := (q_x, q_y, q_r)
    have hb_mem : b ∈ Set.range enum := by rw [← henum]; trivial
    obtain ⟨m, hm⟩ := hb_mem
    have hdist_zc : dist z (centerOf b) < (q_r : ℝ) := by
      rw [Complex.dist_eq]
      have hre : |(z - centerOf b).re| < (q_r : ℝ) / 2 := by
        have hval : (z - centerOf b).re = z.re - (q_x : ℝ) := by
          simp [centerOf, b]
        rw [hval, abs_lt]; constructor <;> linarith
      have him : |(z - centerOf b).im| < (q_r : ℝ) / 2 := by
        have hval : (z - centerOf b).im = z.im - (q_y : ℝ) := by
          simp [centerOf, b]
        rw [hval, abs_lt]; constructor <;> linarith
      have hnorm : ‖z - centerOf b‖ ≤ |(z - centerOf b).re| + |(z - centerOf b).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      linarith
    refine ⟨m, ⟨?_, ?_⟩, ?_⟩
    · rw [hm]; exact hqr_pos
    · rw [hm]
      intro w hw
      apply hδ_sub
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hw
      calc dist w z ≤ dist w (centerOf b) + dist (centerOf b) z := dist_triangle _ _ _
        _ = dist w (centerOf b) + dist z (centerOf b) := by rw [dist_comm (centerOf b) z]
        _ ≤ 2 * (q_r : ℝ) + (q_r : ℝ) := add_le_add hw hdist_zc.le
        _ < δ := by linarith
    · rw [hm]; exact hdist_zc
  have hpoint : ∀ z ∈ U, ∃ w : ℂ, Tendsto (fun n ↦ f (diag n) z) atTop (𝓝 w) := by
    intro z hz
    obtain ⟨m, hG, hzm⟩ := hcover z hz
    obtain ⟨g, hg⟩ := hball_conv m hG
    exact ⟨g z, hg.tendsto_at (Metric.ball_subset_closedBall hzm)⟩
  let g_lim : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ f (diag n) z)
  have hpoint_tend : ∀ z ∈ U, Tendsto (fun n ↦ f (diag n) z) atTop (𝓝 (g_lim z)) := by
    intro z hz
    obtain ⟨w, hw⟩ := hpoint z hz
    dsimp only [g_lim]
    rwa [hw.limUnder_eq]
  have hloc : TendstoLocallyUniformlyOn (fun n ↦ f (diag n)) g_lim atTop U := by
    intro u hu z hz
    obtain ⟨m, hG, hzm⟩ := hcover z hz
    obtain ⟨g, hg⟩ := hball_conv m hG
    let t : Set ℂ := Metric.ball (centerOf (enum m)) (radOf (enum m))
    have ht_nhds : t ∈ 𝓝[U] z :=
      mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hzm)
    have ht_sub_cl : t ⊆ Metric.closedBall (centerOf (enum m)) (radOf (enum m)) :=
      Metric.ball_subset_closedBall
    have ht_sub_U : t ⊆ U :=
      ht_sub_cl.trans ((Metric.closedBall_subset_closedBall (by linarith [hG.1])).trans hG.2)
    have hgeq : ∀ w ∈ t, g_lim w = g w := fun w hw ↦
      tendsto_nhds_unique (hpoint_tend w (ht_sub_U hw)) (hg.tendsto_at (ht_sub_cl hw))
    have hgt : TendstoUniformlyOn (fun n ↦ f (diag n)) g_lim atTop t :=
      (hg.mono ht_sub_cl).congr_right fun w hw ↦ (hgeq w hw).symm
    exact ⟨t, ht_nhds, hgt u hu⟩
  exact ⟨diag, g_lim, hdiag_mono,
    hloc.differentiableOn (Eventually.of_forall fun n ↦ hf (diag n)) hU, hloc⟩

/-! ### 3. Hurwitz's Theorem (Root Persistence, Injectivity, and Disjoint Images) -/

private theorem tendstoLocallyUniformlyOn_sub_const {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {U : Set ℂ}
    (htend : TendstoLocallyUniformlyOn f g atTop U) (c : ℂ) :
    TendstoLocallyUniformlyOn (fun n z ↦ f n z - c) (fun z ↦ g z - c) atTop U := by
  intro u hu z hz
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨t, ht, htu⟩ :=
    htend {p : ℂ × ℂ | dist p.1 p.2 < ε} (Metric.dist_mem_uniformity hε) z hz
  refine ⟨t, ht, ?_⟩
  filter_upwards [htu] with n hn w hw
  exact hεu (by simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hn w hw)

/-- **Hurwitz root persistence**: if `f_n → f` locally uniformly on an open set `U ⊆ ℂ`, `a ∈ U`,
`f a = 0`, and `f` does not vanish identically near `a`, then for every `ε > 0`, eventually `f_n`
has a zero in `Metric.ball a ε`. -/
theorem hurwitz_exists_root_of_tendstoLocallyUniformlyOn
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {U : Set ℂ} {a : ℂ} {ε : ℝ}
    (hU : IsOpen U) (ha : a ∈ U) (hε : 0 < ε)
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (htend : TendstoLocallyUniformlyOn f g atTop U)
    (hga : g a = 0) (hne_top : analyticOrderAt g a ≠ ⊤) :
    ∀ᶠ n in atTop, ∃ z ∈ Metric.ball a ε, f n z = 0 := by
  have hg_diff : DifferentiableOn ℂ g U :=
    htend.differentiableOn (Eventually.of_forall hf) hU
  have hg_ana : AnalyticAt ℂ g a := (hg_diff.analyticOnNhd hU) a ha
  obtain ⟨h, hh_ana, hha, heq_gh⟩ := hg_ana.analyticOrderAt_ne_top.mp hne_top
  set k : ℕ := analyticOrderNatAt g a
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    have h0 : g a = (a - a) ^ 0 • h a := by
      have hself : g a = (a - a) ^ k • h a := heq_gh.self_of_nhds
      rwa [hk_eq0] at hself
    simp [hga] at h0
    exact hha h0.symm
  have hnhds : ∀ᶠ z in 𝓝 a, z ∈ U ∧ AnalyticAt ℂ h z ∧ h z ≠ 0 ∧
      g z = (z - a) ^ k * h z := by
    filter_upwards [hU.mem_nhds ha, hh_ana.eventually_analyticAt,
      hh_ana.continuousAt.eventually_ne hha, heq_gh] with z hz1 hz2 hz3 hz4
    exact ⟨hz1, hz2, hz3, by simpa only [smul_eq_mul] using hz4⟩
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hnhds
  let r : ℝ := min (r₀ / 2) (ε / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (half_pos hε)
  have hr_lt_r₀ : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
  have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  have hcl_sub : Metric.closedBall a r ⊆ Metric.ball a r₀ :=
    Metric.closedBall_subset_ball hr_lt_r₀
  have hcl_U : Metric.closedBall a r ⊆ U := fun z hz ↦ (hr₀ (hcl_sub hz)).1
  have hlog_eq : ∀ z ∈ Metric.sphere a r,
      deriv g z / g z = (k : ℂ) * (z - a)⁻¹ + deriv h z / h z := by
    intro z hz
    have hz_in : z ∈ Metric.ball a r₀ := hcl_sub (Metric.sphere_subset_closedBall hz)
    have hza : z - a ≠ 0 := by
      have := Metric.mem_sphere.mp hz
      rw [dist_eq_norm] at this
      exact norm_ne_zero_iff.mp (this.symm ▸ hr_pos.ne')
    have hhz : h z ≠ 0 := (hr₀ hz_in).2.2.1
    have hev : g =ᶠ[𝓝 z] fun w ↦ (w - a) ^ k * h w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz_in] with w hw
      exact (hr₀ hw).2.2.2
    have hpow : HasDerivAt (fun w : ℂ ↦ (w - a) ^ k) ((k : ℂ) * (z - a) ^ (k - 1)) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ (w - a) ^ k) ((k : ℂ) * (z - a) ^ (k - 1) * 1) z :=
        ((hasDerivAt_id z).sub_const a).pow k
      simpa only [mul_one] using h1
    have hprod : HasDerivAt (fun w : ℂ ↦ (w - a) ^ k * h w)
        ((k : ℂ) * (z - a) ^ (k - 1) * h z + (z - a) ^ k * deriv h z) z :=
      hpow.mul (hr₀ hz_in).2.1.differentiableAt.hasDerivAt
    have hdg : deriv g z = (k : ℂ) * (z - a) ^ (k - 1) * h z + (z - a) ^ k * deriv h z := by
      rw [hev.deriv_eq, hprod.deriv]
    have hgz : g z = (z - a) ^ k * h z := (hr₀ hz_in).2.2.2
    have hpow_split : (z - a) ^ k = (z - a) * (z - a) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk_pos]
    rw [hdg, hgz, hpow_split]
    have hpm : (z - a) ^ (k - 1) ≠ 0 := pow_ne_zero _ hza
    field_simp [hza, hpm, hhz]
  have hh_log_diff : DifferentiableOn ℂ (fun z ↦ deriv h z / h z) (Metric.closedBall a r) := by
    intro z hz
    have h1 := hr₀ (hcl_sub hz)
    exact (h1.2.1.deriv.differentiableAt.div
      h1.2.1.differentiableAt h1.2.2.1).differentiableWithinAt
  have hh_int : ∮ z in C(a, r), deriv h z / h z = 0 :=
    (hh_log_diff.diffContOnCl_ball Subset.rfl).circleIntegral_eq_zero hr_pos.le
  have hinv_int : ∮ z in C(a, r), (k : ℂ) * (z - a)⁻¹ = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr_pos)]
  have hg_int : ∮ z in C(a, r), deriv g z / g z = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have hcongr : ∮ z in C(a, r), deriv g z / g z =
        ∮ z in C(a, r), ((k : ℂ) * (z - a)⁻¹ + deriv h z / h z) :=
      circleIntegral.integral_congr hr_pos.le hlog_eq
    have hc1 : ContinuousOn (fun z : ℂ ↦ (k : ℂ) * (z - a)⁻¹) (Metric.sphere a r) := by
      refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦ ?_)
      have := Metric.mem_sphere.mp hz
      rw [dist_eq_norm] at this
      exact norm_ne_zero_iff.mp (this.symm ▸ hr_pos.ne')
    have hc2 : ContinuousOn (fun z : ℂ ↦ deriv h z / h z) (Metric.sphere a r) :=
      hh_log_diff.continuousOn.mono Metric.sphere_subset_closedBall
    rw [hcongr, circleIntegral.integral_add (hc1.circleIntegrable hr_pos.le)
      (hc2.circleIntegrable hr_pos.le), hinv_int, hh_int, add_zero]
  have hg_int_ne : ∮ z in C(a, r), deriv g z / g z ≠ 0 := by
    rw [hg_int]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hk_pos.ne')
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
  have hg_ne_sph : ∀ z ∈ Metric.sphere a r, g z ≠ 0 := by
    intro z hz
    have h1 := hr₀ (hcl_sub (Metric.sphere_subset_closedBall hz))
    rw [h1.2.2.2]
    have hza : z - a ≠ 0 := by
      have := Metric.mem_sphere.mp hz; rw [dist_eq_norm] at this
      exact norm_ne_zero_iff.mp (this.symm ▸ hr_pos.ne')
    exact mul_ne_zero (pow_ne_zero k hza) h1.2.2.1
  have hsph_U : Metric.sphere a r ⊆ U := Metric.sphere_subset_closedBall.trans hcl_U
  have htend_sph : TendstoUniformlyOn f g atTop (Metric.sphere a r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp htend _ hsph_U (isCompact_sphere a r)
  have htend'_sph : TendstoUniformlyOn (deriv ∘ f) (deriv g) atTop (Metric.sphere a r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp
      (htend.deriv (Eventually.of_forall hf) hU) _ hsph_U (isCompact_sphere a r)
  have hg_cont_sph : ContinuousOn g (Metric.sphere a r) := hg_diff.continuousOn.mono hsph_U
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := (isCompact_sphere a r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr_pos.le) (continuous_norm.comp_continuousOn hg_cont_sph)
  set m : ℝ := ‖g z_min‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hg_ne_sph z_min hz_min_mem)
  have hg'_cont_sph : ContinuousOn (deriv g) (Metric.sphere a r) :=
    fun z hz ↦ ((hg_diff.analyticOnNhd hU) z (hsph_U hz)).deriv.continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_sphere a r).exists_bound_of_continuousOn hg'_cont_sph
  have hint_tend : Tendsto (fun n ↦ ∮ z in C(a, r), deriv (f n) z / f n z) atTop
      (𝓝 (∮ z in C(a, r), deriv g z / g z)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let η : ℝ := δ / (4 * Real.pi * r + 1)
    have hη_pos : 0 < η := div_pos hδ (by positivity)
    let ε₁ : ℝ := min (m / 2) (η * m ^ 2 / (2 * (|B| + m + 1)))
    have hε₁_pos : 0 < ε₁ := lt_min (half_pos hm_pos) (by positivity)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp htend_sph ε₁ hε₁_pos,
      Metric.tendstoUniformlyOn_iff.mp htend'_sph ε₁ hε₁_pos] with n hn hn'
    have hfn_ge : ∀ z ∈ Metric.sphere a r, m / 2 ≤ ‖f n z‖ := by
      intro z hz
      have h0 : ‖g z - f n z‖ < ε₁ := by simpa only [dist_eq_norm] using hn z hz
      have h1 : ‖g z - f n z‖ < m / 2 := lt_of_lt_of_le h0 (min_le_left _ _)
      have h2 : m ≤ ‖g z‖ := hz_min hz
      have htri : ‖g z‖ ≤ ‖g z - f n z‖ + ‖f n z‖ := by
        simpa [sub_add_cancel] using norm_add_le (g z - f n z) (f n z)
      linarith
    have hdiff_le : ∀ z ∈ Metric.sphere a r,
        ‖deriv (f n) z / f n z - deriv g z / g z‖ ≤ η := by
      intro z hz
      have hgz_ne : g z ≠ 0 := hg_ne_sph z hz
      have hfnz_ne : f n z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hm_pos) (hfn_ge z hz))
      have hsub_eq : deriv (f n) z / f n z - deriv g z / g z =
          ((deriv (f n) z - deriv g z) * g z + deriv g z * (g z - f n z)) / (f n z * g z) := by
        field_simp [hfnz_ne, hgz_ne]; ring
      rw [hsub_eq, norm_div, norm_mul]
      have hnum : ‖(deriv (f n) z - deriv g z) * g z + deriv g z * (g z - f n z)‖ ≤
          ε₁ * ‖g z‖ + |B| * ε₁ := by
        have h1 : ‖deriv (f n) z - deriv g z‖ ≤ ε₁ := by
          have := hn' z hz; rw [dist_comm, dist_eq_norm] at this; exact this.le
        have h2 : ‖g z - f n z‖ ≤ ε₁ := by
          have := hn z hz; rw [dist_eq_norm] at this; exact this.le
        have h3 : ‖deriv g z‖ ≤ |B| := (hB z hz).trans (le_abs_self B)
        calc ‖(deriv (f n) z - deriv g z) * g z + deriv g z * (g z - f n z)‖
            ≤ ‖(deriv (f n) z - deriv g z) * g z‖ + ‖deriv g z * (g z - f n z)‖ := norm_add_le _ _
          _ = ‖deriv (f n) z - deriv g z‖ * ‖g z‖ + ‖deriv g z‖ * ‖g z - f n z‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ ε₁ * ‖g z‖ + |B| * ε₁ := add_le_add
              (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
              (mul_le_mul h3 h2 (norm_nonneg _) (abs_nonneg _))
      have hden : (m / 2) * ‖g z‖ ≤ ‖f n z‖ * ‖g z‖ :=
        mul_le_mul_of_nonneg_right (hfn_ge z hz) (norm_nonneg _)
      have hden_pos : 0 < (m / 2) * ‖g z‖ :=
        mul_pos (half_pos hm_pos) (lt_of_lt_of_le hm_pos (hz_min hz))
      have hgz_ge : m ≤ ‖g z‖ := hz_min hz
      have hε₁_le : ε₁ ≤ η * m ^ 2 / (2 * (|B| + m + 1)) := min_le_right _ _
      calc ‖(deriv (f n) z - deriv g z) * g z + deriv g z * (g z - f n z)‖ /
            (‖f n z‖ * ‖g z‖)
          ≤ (ε₁ * ‖g z‖ + |B| * ε₁) / ((m / 2) * ‖g z‖) :=
            div_le_div₀ (by positivity) hnum hden_pos hden
        _ = (2 * ε₁ / m) * (1 + |B| / ‖g z‖) := by
            have hgz_p : ‖g z‖ ≠ 0 := (lt_of_lt_of_le hm_pos hgz_ge).ne'
            field_simp [hm_pos.ne', hgz_p]
        _ ≤ (2 * ε₁ / m) * (1 + |B| / m) := by gcongr
        _ = 2 * ε₁ * (m + |B|) / m ^ 2 := by field_simp [hm_pos.ne']
        _ ≤ 2 * (η * m ^ 2 / (2 * (|B| + m + 1))) * (m + |B|) / m ^ 2 := by gcongr
        _ ≤ η := by
            have hpos1 : (0 : ℝ) < |B| + m + 1 := by positivity
            have hfrac : (m + |B|) / (|B| + m + 1) ≤ 1 :=
              (div_le_one hpos1).mpr (by linarith)
            have hsimp : 2 * (η * m ^ 2 / (2 * (|B| + m + 1))) * (m + |B|) / m ^ 2 =
                η * ((m + |B|) / (|B| + m + 1)) := by
              field_simp [hm_pos.ne', hpos1.ne']
            rw [hsimp]
            nlinarith
    have hfn_cont : ContinuousOn (fun z ↦ deriv (f n) z / f n z) (Metric.sphere a r) := by
      refine ContinuousOn.div ?_ ((hf n).continuousOn.mono hsph_U) fun z hz ↦
        norm_pos_iff.mp (lt_of_lt_of_le (half_pos hm_pos) (hfn_ge z hz))
      exact fun z hz ↦
        (((hf n).analyticOnNhd hU) z (hsph_U hz)).deriv.continuousAt.continuousWithinAt
    have hg_div_cont : ContinuousOn (fun z ↦ deriv g z / g z) (Metric.sphere a r) :=
      hg'_cont_sph.div hg_cont_sph hg_ne_sph
    rw [dist_eq_norm, ← circleIntegral.integral_sub (hfn_cont.circleIntegrable hr_pos.le)
      (hg_div_cont.circleIntegrable hr_pos.le)]
    have hnorm_le := circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le hdiff_le
    calc ‖∮ z in C(a, r), (deriv (f n) z / f n z - deriv g z / g z)‖
        ≤ 2 * Real.pi * r * η := hnorm_le
      _ < δ := by
          dsimp only [η]
          have hpos2 : (0 : ℝ) < 4 * Real.pi * r + 1 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hpos2]
          nlinarith [Real.pi_pos, hr_pos]
  filter_upwards [hint_tend.eventually_ne hg_int_ne] with n hne0
  by_contra hno
  push Not at hno
  have hfn_ne_cl : ∀ z ∈ Metric.closedBall a r, f n z ≠ 0 :=
    fun z hz ↦ hno z (Metric.closedBall_subset_ball hr_lt_ε hz)
  have hfn_log_diff :
      DifferentiableOn ℂ (fun z ↦ deriv (f n) z / f n z) (Metric.closedBall a r) :=
    fun z hz ↦
      ((((hf n).analyticOnNhd hU) z (hcl_U hz)).deriv.differentiableAt.div
        ((hf n).differentiableAt (hU.mem_nhds (hcl_U hz)))
        (hfn_ne_cl z hz)).differentiableWithinAt
  exact hne0 ((hfn_log_diff.diffContOnCl_ball Subset.rfl).circleIntegral_eq_zero hr_pos.le)

/-- **Hurwitz injectivity**: a nonconstant locally uniform limit of injective holomorphic functions
on a connected open domain `U ⊆ ℂ` is injective on `U`. -/
theorem hurwitz_injOn_of_tendstoLocallyUniformlyOn
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U)
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hinj : ∀ n, Set.InjOn (f n) U)
    (htend : TendstoLocallyUniformlyOn f g atTop U)
    (hnc : ∃ x ∈ U, ∃ y ∈ U, g x ≠ g y) :
    Set.InjOn g U := by
  have hg_diff : DifferentiableOn ℂ g U :=
    htend.differentiableOn (Eventually.of_forall hf) hU
  intro a ha b hb hab
  by_contra hne
  obtain ⟨r₁, hr₁_pos, hba⟩ := Metric.isOpen_iff.mp hU a ha
  obtain ⟨r₂, hr₂_pos, hbb⟩ := Metric.isOpen_iff.mp hU b hb
  let r : ℝ := min (dist a b / 2) (min r₁ r₂)
  have hr_pos : 0 < r := lt_min (half_pos (dist_pos.mpr hne)) (lt_min hr₁_pos hr₂_pos)
  have hba_sub : Metric.ball a r ⊆ U :=
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hba
  have hbb_sub : Metric.ball b r ⊆ U :=
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hbb
  have hdisj : Disjoint (Metric.ball a r) (Metric.ball b r) := by
    rw [Set.disjoint_left]
    intro z hza hzb
    have htri : dist a b < r + r := by
      calc dist a b ≤ dist a z + dist z b := dist_triangle a z b
        _ = dist z a + dist z b := by rw [dist_comm a z]
        _ < r + r := add_lt_add hza hzb
    linarith [min_le_left (dist a b / 2) (min r₁ r₂)]
  obtain ⟨x, hxU, y, hyU, hxy⟩ := hnc
  have hex_ne : ∃ w ∈ U, g w - g a ≠ 0 := by
    by_cases hxa : g x = g a
    · exact ⟨y, hyU, sub_ne_zero.mpr (hxa ▸ hxy.symm)⟩
    · exact ⟨x, hxU, sub_ne_zero.mpr hxa⟩
  obtain ⟨w, hwU, hw_ne⟩ := hex_ne
  have hsub_ana : AnalyticOnNhd ℂ (fun z ↦ g z - g a) U :=
    (hg_diff.sub (differentiableOn_const (g a))).analyticOnNhd hU
  have hnt_a : analyticOrderAt (fun z ↦ g z - g a) a ≠ ⊤ :=
    AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hsub_ana hconn hwU ha
      (fun htop ↦ hw_ne (analyticOrderAt_eq_top.mp htop).self_of_nhds)
  have hnt_b : analyticOrderAt (fun z ↦ g z - g a) b ≠ ⊤ :=
    AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hsub_ana hconn hwU hb
      (fun htop ↦ hw_ne (analyticOrderAt_eq_top.mp htop).self_of_nhds)
  have htend_sub :
      TendstoLocallyUniformlyOn (fun n z ↦ f n z - g a) (fun z ↦ g z - g a) atTop U :=
    tendstoLocallyUniformlyOn_sub_const htend (g a)
  have hfa := hurwitz_exists_root_of_tendstoLocallyUniformlyOn hU ha hr_pos
    (fun n ↦ (hf n).sub (differentiableOn_const _)) htend_sub (sub_self _) hnt_a
  have hfb := hurwitz_exists_root_of_tendstoLocallyUniformlyOn hU hb hr_pos
    (fun n ↦ (hf n).sub (differentiableOn_const _)) htend_sub (by rw [hab, sub_self]) hnt_b
  obtain ⟨n, ⟨z₁, hz₁, hf1⟩, ⟨z₂, hz₂, hf2⟩⟩ := (hfa.and hfb).exists
  have heq_f : f n z₁ = f n z₂ := (sub_eq_zero.mp hf1).trans (sub_eq_zero.mp hf2).symm
  have heq_z : z₁ = z₂ := hinj n (hba_sub hz₁) (hbb_sub hz₂) heq_f
  exact Set.disjoint_left.mp hdisj hz₁ (heq_z ▸ hz₂)

/-- **Hurwitz disjointness**: nonconstant locally uniform limits of holomorphic functions with
disjoint images on connected open sets `U₁, U₂ ⊆ ℂ` still have disjoint images. -/
theorem hurwitz_disjoint_image_of_tendstoLocallyUniformlyOn
    {f₁ f₂ : ℕ → ℂ → ℂ} {g₁ g₂ : ℂ → ℂ} {U₁ U₂ : Set ℂ}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hconn₁ : IsPreconnected U₁) (hconn₂ : IsPreconnected U₂)
    (hf₁ : ∀ n, DifferentiableOn ℂ (f₁ n) U₁) (hf₂ : ∀ n, DifferentiableOn ℂ (f₂ n) U₂)
    (hdisj : ∀ n, Disjoint (f₁ n '' U₁) (f₂ n '' U₂))
    (htend₁ : TendstoLocallyUniformlyOn f₁ g₁ atTop U₁)
    (htend₂ : TendstoLocallyUniformlyOn f₂ g₂ atTop U₂)
    (hnc₁ : ∃ x ∈ U₁, ∃ y ∈ U₁, g₁ x ≠ g₁ y)
    (hnc₂ : ∃ x ∈ U₂, ∃ y ∈ U₂, g₂ x ≠ g₂ y) :
    Disjoint (g₁ '' U₁) (g₂ '' U₂) := by
  have hg₁_diff : DifferentiableOn ℂ g₁ U₁ :=
    htend₁.differentiableOn (Eventually.of_forall hf₁) hU₁
  have hg₂_diff : DifferentiableOn ℂ g₂ U₂ :=
    htend₂.differentiableOn (Eventually.of_forall hf₂) hU₂
  rw [Set.disjoint_left]
  rintro v ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
  obtain ⟨r₁, hr₁_pos, hba_sub⟩ := Metric.isOpen_iff.mp hU₁ a ha
  obtain ⟨r₂, hr₂_pos, hbb_sub⟩ := Metric.isOpen_iff.mp hU₂ b hb
  have hex₁ : ∃ w ∈ U₁, g₁ w - g₁ a ≠ 0 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hnc₁
    by_cases hxa : g₁ x = g₁ a
    · exact ⟨y, hy, sub_ne_zero.mpr (hxa ▸ hxy.symm)⟩
    · exact ⟨x, hx, sub_ne_zero.mpr hxa⟩
  have hex₂ : ∃ w ∈ U₂, g₂ w - g₁ a ≠ 0 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hnc₂
    by_cases hxa : g₂ x = g₁ a
    · exact ⟨y, hy, sub_ne_zero.mpr (hxa ▸ hxy.symm)⟩
    · exact ⟨x, hx, sub_ne_zero.mpr hxa⟩
  obtain ⟨w₁, hw₁U, hw₁_ne⟩ := hex₁
  obtain ⟨w₂, hw₂U, hw₂_ne⟩ := hex₂
  have hnt₁ : analyticOrderAt (fun z ↦ g₁ z - g₁ a) a ≠ ⊤ :=
    AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
      ((hg₁_diff.sub (differentiableOn_const _)).analyticOnNhd hU₁) hconn₁ hw₁U ha
      (fun htop ↦ hw₁_ne (analyticOrderAt_eq_top.mp htop).self_of_nhds)
  have hnt₂ : analyticOrderAt (fun z ↦ g₂ z - g₁ a) b ≠ ⊤ :=
    AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
      ((hg₂_diff.sub (differentiableOn_const _)).analyticOnNhd hU₂) hconn₂ hw₂U hb
      (fun htop ↦ hw₂_ne (analyticOrderAt_eq_top.mp htop).self_of_nhds)
  have hfa := hurwitz_exists_root_of_tendstoLocallyUniformlyOn hU₁ ha hr₁_pos
    (fun n ↦ (hf₁ n).sub (differentiableOn_const _))
    (tendstoLocallyUniformlyOn_sub_const htend₁ (g₁ a)) (sub_self _) hnt₁
  have hfb := hurwitz_exists_root_of_tendstoLocallyUniformlyOn hU₂ hb hr₂_pos
    (fun n ↦ (hf₂ n).sub (differentiableOn_const _))
    (tendstoLocallyUniformlyOn_sub_const htend₂ (g₁ a)) (by rw [hba, sub_self]) hnt₂
  obtain ⟨n, ⟨z₁, hz₁, hf1⟩, ⟨z₂, hz₂, hf2⟩⟩ := (hfa.and hfb).exists
  have heq : f₁ n z₁ = f₂ n z₂ := (sub_eq_zero.mp hf1).trans (sub_eq_zero.mp hf2).symm
  exact Set.disjoint_left.mp (hdisj n) ⟨z₁, hba_sub hz₁, rfl⟩ ⟨z₂, hbb_sub hz₂, heq.symm⟩

/-! ### 4. Real Jacobian Determinant of a Complex-Differentiable Map -/

/-- If `f : ℂ → ℂ` has complex derivative `a` at `z`, then its real Fréchet derivative has
determinant `‖a‖ ^ 2`. -/
theorem abs_det_fderiv_of_hasDerivAt {f : ℂ → ℂ} {a z : ℂ} (hf : HasDerivAt f a z) :
    |(fderiv ℝ f z).det| = ‖a‖ ^ 2 := by
  let L : ℂ →L[ℂ] ℂ := ContinuousLinearMap.toSpanSingleton ℂ a
  have hL_eq : L.toLinearMap = a • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
    ext
    simp [L]
  have hL_det : L.toLinearMap.det = a := by
    rw [hL_eq, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
  have hdet : (L.restrictScalars ℝ).det = ‖a‖ ^ 2 := by
    change (L.toLinearMap.restrictScalars ℝ).det = ‖a‖ ^ 2
    rw [LinearMap.det_restrictScalars, hL_det, Algebra.norm_complex_eq]
    exact Complex.normSq_eq_norm_sq a
  rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv, hdet, abs_of_nonneg (sq_nonneg _)]

end TauCeti.RiemannSurface
