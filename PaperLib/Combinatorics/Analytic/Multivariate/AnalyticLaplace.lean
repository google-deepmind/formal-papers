module

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Combinatorics.Analytic.Multivariate.HolomorphicLaplace
public import PaperLib.Combinatorics.Analytic.Multivariate.LaplaceMethod
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Star
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Analytic Multivariate Laplace Asymptotics

Asymptotics of multivariate oscillatory Laplace integrals $\int_C A(x) e^{-n \varphi(x)} \, dx$
for real-analytic amplitudes and phases at an interior strict minimum of $\mathrm{Re}\,\varphi$
with non-singular complex Hessian $H$ (without requiring $\mathrm{Re}\,H$ to be positive definite),
together with shifted-phase, general-point, and imaginary-Hessian one-dimensional benchmark forms.

## Main declarations

- `Matrix.tendsto_laplace_of_analyticAt`: multivariate Laplace asymptotic formula at $0$ for
  real-analytic $A, \varphi$ with $\varphi(0) = 0$, $D\varphi(0) = 0$, $\mathrm{Re}\,\varphi > 0$ on
  $C \setminus \{0\}$, and $\det H \neq 0$.
- `Matrix.tendsto_laplace_of_analyticAt_shift`: shifted-phase form without assuming
  $\varphi(0) = 0$.
- `Matrix.tendsto_laplace_of_analyticAt_at_point`: general interior critical-point form at $x_0$.
- `Matrix.tendsto_laplace_imaginary_hessian_benchmark_dim_one`: one-dimensional imaginary-Hessian
  quartic-stabilized benchmark $\lim_{n \to \infty} \sqrt{n} \int_{[-1, 1]^1}
  \exp(-n (\frac{i}{2} x_0^2 + x_0^4)) \, dx = \sqrt{\pi} (1 - i)$.

## Formalization notes

None.

## References

* Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu, Vlady Ravelomanana, *Probability
  of a Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach*,
  arXiv:2505.06028 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Asymptotics Set Metric
open scoped Topology Matrix

namespace Matrix

private lemma norm_sq_le_sum_sq' {d : ℕ} (x : Fin d → ℝ) : ‖x‖ ^ 2 ≤ ∑ j : Fin d, x j ^ 2 := by
  by_cases hd : d = 0
  · subst hd; rw [Subsingleton.elim x 0]; simp
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd))
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin d ↦ |x j|)
    have hnorm : ‖x‖ ≤ |x j₀| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ by
      rw [Real.norm_eq_abs, ← hj₀]; exact Finset.le_sup' (fun k : Fin d ↦ |x k|) (Finset.mem_univ j)
    exact (pow_le_pow_left₀ (norm_nonneg x) hnorm 2).trans ((sq_abs (x j₀)).trans_le
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)))

private noncomputable def ofRealPiCLM (d : ℕ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

private lemma ofRealPiCLM_apply {d : ℕ} (x : Fin d → ℝ) :
    ofRealPiCLM d x = ofRealPi x := by
  ext i; simp [ofRealPiCLM]

private lemma rePi_add_I_smul_imPi {d : ℕ} (z : Fin d → ℂ) :
    ofRealPi (fun i ↦ (z i).re) +
      Complex.I • ofRealPi (fun i ↦ (z i).im) = z := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofRealPi_apply]
  rw [mul_comm Complex.I]; exact Complex.re_add_im (z i)

private lemma fderiv_complex_ofRealPi {d : ℕ} {φ : (Fin d → ℝ) → ℂ} {φℂ : (Fin d → ℂ) → ℂ}
    {R : ℝ} (hR : 0 < R) (hφℂ : AnalyticOnNhd ℂ φℂ (ball 0 R))
    (hφ_eq : ∀ x ∈ ball (0 : Fin d → ℝ) R, φℂ (ofRealPi x) = φ x) :
    (∀ x ∈ ball (0 : Fin d → ℝ) R, ∀ w : Fin d → ℝ,
      fderiv ℂ φℂ (ofRealPi x) (ofRealPi w) = fderiv ℝ φ x w) ∧
    (∀ w₁ w₂ : Fin d → ℝ,
      fderiv ℂ (fderiv ℂ φℂ) 0 (ofRealPi w₁) (ofRealPi w₂) =
        fderiv ℝ (fderiv ℝ φ) 0 w₁ w₂) := by
  have hφ_an : ∀ x ∈ ball (0 : Fin d → ℝ) R, AnalyticAt ℝ φ x := fun x hx ↦ by
    have hxℂ : ofRealPiCLM d x ∈ ball (0 : Fin d → ℂ) R := by simpa [ofRealPiCLM_apply] using hx
    refine ((AnalyticAt.restrictScalars (𝕜 := ℝ) (hφℂ _ hxℂ)).comp
      ((ofRealPiCLM d).analyticAt _)).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    dsimp only [Function.comp_def]; rw [ofRealPiCLM_apply, hφ_eq y hy]
  have hφ_fderiv : ∀ x ∈ ball (0 : Fin d → ℝ) R, ∀ w : Fin d → ℝ,
      fderiv ℂ φℂ (ofRealPi x) (ofRealPi w) = fderiv ℝ φ x w := fun x hx w ↦ by
    have hxℂ : ofRealPiCLM d x ∈ ball (0 : Fin d → ℂ) R := by simpa [ofRealPiCLM_apply] using hx
    have h1 := ((hφℂ _ hxℂ).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x
      (ofRealPiCLM d).hasFDerivAt
    have hev : (fun y ↦ φℂ (ofRealPiCLM d y)) =ᶠ[𝓝 x] φ := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy; rw [ofRealPiCLM_apply, hφ_eq y hy]
    have huniq := (h1.congr_of_eventuallyEq hev.symm).unique
      (hφ_an x hx).differentiableAt.hasFDerivAt
    simpa [ofRealPiCLM_apply] using congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℂ ↦ L w) huniq
  refine ⟨hφ_fderiv, fun w₁ w₂ ↦ ?_⟩
  let evℂ := ContinuousLinearMap.apply ℂ ℂ (ofRealPi w₂)
  let evℝ : ((Fin d → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ w₂
  have h1c := evℂ.hasFDerivAt.comp 0 (hφℂ.fderiv _ (mem_ball_self hR)).differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (fun y ↦ fderiv ℂ φℂ (ofRealPi y) (ofRealPi w₂))
      (((evℂ.comp (fderiv ℂ (fderiv ℂ φℂ) 0)).restrictScalars ℝ).comp (ofRealPiCLM d)) 0 := by
    simpa [Function.comp_def, evℂ, ofRealPiCLM_apply] using
      (h1c.restrictScalars ℝ).comp 0 (ofRealPiCLM d).hasFDerivAt
  have h2 := evℝ.hasFDerivAt.comp 0 (hφ_an 0 (mem_ball_self hR)).fderiv.differentiableAt.hasFDerivAt
  have hev : (fun y ↦ fderiv ℂ φℂ (ofRealPi y) (ofRealPi w₂)) =ᶠ[𝓝 0]
      fun y ↦ fderiv ℝ φ y w₂ := by
    filter_upwards [ball_mem_nhds 0 hR] with y hy; exact hφ_fderiv y hy w₂
  simpa [evℂ, evℝ, ofRealPiCLM_apply] using
    congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℂ ↦ L w₁) ((h1.congr_of_eventuallyEq hev.symm).unique h2)

private lemma fderiv_comp_ofRealPi {d : ℕ} {f : (Fin d → ℝ) → ℝ} {fℂ : (Fin d → ℂ) → ℂ}
    {R : ℝ} (hR : 0 < R) (hfℂ : AnalyticOnNhd ℂ fℂ (ball 0 R))
    (hf_eq : ∀ x ∈ ball (0 : Fin d → ℝ) R, fℂ (ofRealPi x) = (f x : ℂ)) :
    (∀ x ∈ ball (0 : Fin d → ℝ) R, ∀ w : Fin d → ℝ,
      fderiv ℂ fℂ (ofRealPi x) (ofRealPi w) = (fderiv ℝ f x w : ℂ)) ∧
    (∀ w₁ w₂ : Fin d → ℝ,
      fderiv ℂ (fderiv ℂ fℂ) 0 (ofRealPi w₁) (ofRealPi w₂) =
        (fderiv ℝ (fderiv ℝ f) 0 w₁ w₂ : ℂ)) := by
  have hcomp := fderiv_complex_ofRealPi hR hfℂ (φ := fun x ↦ (f x : ℂ)) hf_eq
  have hf_an : ∀ x ∈ ball (0 : Fin d → ℝ) R, AnalyticAt ℝ f x := fun x hx ↦ by
    have hxℂ : ofRealPiCLM d x ∈ ball (0 : Fin d → ℂ) R := by simpa [ofRealPiCLM_apply] using hx
    refine ((Complex.reCLM.analyticAt _).comp ((AnalyticAt.restrictScalars (𝕜 := ℝ)
      (hfℂ _ hxℂ)).comp ((ofRealPiCLM d).analyticAt _))).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy; simp [ofRealPiCLM_apply, hf_eq y hy]
  have hfd_eq : ∀ x ∈ ball (0 : Fin d → ℝ) R,
      fderiv ℝ (fun y ↦ (f y : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ f x) := fun x hx ↦
    (Complex.ofRealCLM.hasFDerivAt.comp x (hf_an x hx).differentiableAt.hasFDerivAt).fderiv
  refine ⟨fun x hx w ↦ by rw [hcomp.1 x hx w, hfd_eq x hx]; simp, fun w₁ w₂ ↦ ?_⟩
  rw [hcomp.2 w₁ w₂]
  let evℂ : ((Fin d → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ w₂
  let evℝ : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w₂
  have hc_an : AnalyticAt ℝ (fun y ↦ (f y : ℂ)) 0 :=
    (Complex.ofRealCLM.analyticAt _).comp (hf_an 0 (mem_ball_self hR))
  have h1 := evℂ.hasFDerivAt.comp 0 hc_an.fderiv.differentiableAt.hasFDerivAt
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp 0
    (evℝ.hasFDerivAt.comp 0 (hf_an 0 (mem_ball_self hR)).fderiv.differentiableAt.hasFDerivAt)
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ (f z : ℂ)) y w₂) =ᶠ[𝓝 0]
      fun y ↦ (fderiv ℝ f y w₂ : ℂ) := by
    filter_upwards [ball_mem_nhds 0 hR] with y hy; rw [hfd_eq y hy]; simp
  simpa [evℂ, evℝ] using congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℂ ↦ L w₁)
    ((h1.congr_of_eventuallyEq hev.symm).unique h2)

private lemma hessian_re_im_eq {d : ℕ} {φ : (Fin d → ℝ) → ℂ} (hφ_an : AnalyticAt ℝ φ 0)
    {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_entry : ∀ j k : Fin d,
      H j k = fderiv ℝ (fun x ↦ fderiv ℝ φ x (Pi.single k 1)) 0 (Pi.single j 1)) :
    H.IsSymm ∧
    (∀ a b : Fin d → ℝ,
      fderiv ℝ (fderiv ℝ (fun x ↦ (φ x).re)) 0 a b = a ⬝ᵥ ((H.map Complex.re) *ᵥ b)) ∧
    (∀ a b : Fin d → ℝ,
      fderiv ℝ (fderiv ℝ (fun x ↦ (φ x).im)) 0 a b = a ⬝ᵥ ((H.map Complex.im) *ᵥ b)) := by
  have hsymm : IsSymmSndFDerivAt ℝ φ 0 :=
    (hφ_an.contDiffAt : ContDiffAt ℝ 3 φ 0).isSymmSndFDerivAt (by simp; norm_num)
  have hdiff0 : DifferentiableAt ℝ (fderiv ℝ φ) 0 := hφ_an.fderiv.differentiableAt
  have hB : ∀ j k : Fin d, fderiv ℝ (fderiv ℝ φ) 0 (Pi.single j 1) (Pi.single k 1) = H j k :=
    fun j k ↦ by
      rw [hH_entry j k]
      let evk : ((Fin d → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
        ContinuousLinearMap.apply ℝ ℂ (Pi.single k (1 : ℝ))
      exact (evk.hasFDerivAt.comp 0 hdiff0.hasFDerivAt).fderiv.symm ▸ rfl
  have hH_symm : H.IsSymm := Matrix.ext fun j k ↦ by
    change H k j = H j k; rw [← hB k j, ← hB j k]; exact hsymm _ _
  have hquad : ∀ a b : Fin d → ℝ, fderiv ℝ (fderiv ℝ φ) 0 a b =
      ∑ j : Fin d, ∑ k : Fin d, H j k * (a j : ℂ) * (b k : ℂ) := fun a b ↦ by
    have hdec : ∀ v : Fin d → ℝ, v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) := fun v ↦ by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdec a, hdec b]
    simp only [map_sum, map_smul, sum_apply, smul_apply, Complex.real_smul, hB]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(congr_fun (congr_fun hH_symm.eq k) j).symm]; ring
  have hpart : ∀ L : ℂ →L[ℝ] ℝ, ∀ a b : Fin d → ℝ,
      fderiv ℝ (fderiv ℝ (fun y ↦ L (φ y))) 0 a b =
        ∑ j : Fin d, ∑ k : Fin d, a j * (L (H j k) * b k) := fun L a b ↦ by
    let post := ContinuousLinearMap.compL ℝ (Fin d → ℝ) ℂ ℝ L
    have hev : fderiv ℝ (fun y ↦ L (φ y)) =ᶠ[𝓝 (0 : Fin d → ℝ)] fun x ↦ post (fderiv ℝ φ x) :=
      hφ_an.eventually_analyticAt.mono fun x hx ↦
        (L.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv
    rw [((post.hasFDerivAt.comp 0 hdiff0.hasFDerivAt).congr_of_eventuallyEq hev).fderiv]
    change L (fderiv ℝ (fderiv ℝ φ) 0 a b) = _
    rw [hquad a b, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show H j k * (a j : ℂ) * (b k : ℂ) = (a j * b k) • H j k by
        rw [Complex.real_smul]; push_cast; ring, map_smul, smul_eq_mul]; ring
  refine ⟨hH_symm, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · simpa [dotProduct, Matrix.mulVec, Finset.mul_sum] using hpart Complex.reCLM a b
  · simpa [dotProduct, Matrix.mulVec, Finset.mul_sum] using hpart Complex.imCLM a b

private lemma hessian_re_posSemidef_of_local_min {d : ℕ} {C : Set (Fin d → ℝ)}
    (hC_nhds : C ∈ 𝓝 0) {u : (Fin d → ℝ) → ℝ} (hu_an : AnalyticAt ℝ u 0)
    (hu0 : u 0 = 0) (hdu0 : fderiv ℝ u 0 = 0)
    (hu_pos : ∀ x ∈ C, x ≠ 0 → 0 < u x) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP_symm : P.IsHermitian)
    (hP_eq : ∀ a b : Fin d → ℝ, fderiv ℝ (fderiv ℝ u) 0 a b = a ⬝ᵥ (P *ᵥ b)) :
    P.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hP_symm fun w ↦ ?_
  rw [star_trivial, ← hP_eq w w]
  let g : ℝ → ℝ := fun t ↦ u (t • w)
  have hcs : Continuous (fun t : ℝ ↦ t • w) := continuous_id.smul continuous_const
  have hg_nn : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ g t := by
    filter_upwards [(hcs.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
      (by simpa using hC_nhds)] with t ht
    by_cases hw : t • w = 0; · simp [g, hw, hu0]
    · exact (hu_pos (t • w) ht hw).le
  have hg_deriv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (fderiv ℝ u (t • w) w) t := by
    filter_upwards [(hcs.continuousAt (x := (0 : ℝ))).eventually
      (by simpa using hu_an.eventually_analyticAt)] with t ht
    exact ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).smul_const w)
  have hg'_eq : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ u (t • w) w :=
    hg_deriv.mono fun _ ht ↦ ht.deriv
  have hg'0 : deriv g 0 = 0 := by rw [hg'_eq.eq_of_nhds, zero_smul, hdu0, zero_apply]
  have hg''0 : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ u) 0 w w) 0 := by
    let ev_w : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
    have h0 : HasFDerivAt (fun x ↦ ev_w (fderiv ℝ u x))
        (ev_w.comp (fderiv ℝ (fderiv ℝ u) 0)) ((0 : ℝ) • w) := by
      rw [zero_smul]; exact ev_w.hasFDerivAt.comp 0 hu_an.fderiv.differentiableAt.hasFDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ t • w) w (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have hd0 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (t • w) w)
        (fderiv ℝ (fderiv ℝ u) 0 w w) 0 := by
      simpa [Function.comp_def, ev_w] using h0.comp_hasDerivAt (0 : ℝ) hlin
    exact hd0.congr_of_eventuallyEq hg'_eq
  by_contra hlt; push Not at hlt
  have hneg_slope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ * (deriv g t - deriv g 0) < 0 :=
    (hg''0.tendsto_slope.congr fun t ↦ by rw [slope_def_field, sub_zero, div_eq_inv_mul]).eventually
      (Iio_mem_nhds hlt)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hg_nn.and (hg_deriv.mono (fun _ ht ↦
    ht.deriv ▸ ht) |>.and (eventually_nhdsWithin_iff.mp hneg_slope)))
  let b : ℝ := δ / 2; have hb_pos : 0 < b := half_pos hδ_pos
  have hball : ∀ s ∈ Set.Icc 0 b, s ∈ Metric.ball (0 : ℝ) δ := fun s hs ↦ by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hs.1] using
      hs.2.trans_lt (half_lt_self hδ_pos)
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hb_pos
    (fun s hs ↦ (hδ (hball s hs)).2.1.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hδ (hball s ⟨hs.1.le, hs.2.le⟩)).2.1)
  have hcs := (hδ (hball c ⟨hc.1.le, hc.2.le⟩)).2.2 hc.1.ne'
  rw [hg'0, sub_zero] at hcs
  have hc_neg : deriv g c < 0 := by
    have hm := mul_lt_mul_of_pos_left hcs hc.1
    rwa [← mul_assoc, mul_inv_cancel₀ hc.1.ne', one_mul, mul_zero] at hm
  have hgb_nn : 0 ≤ g b := (hδ (hball b ⟨hb_pos.le, le_rfl⟩)).1
  have hslope_nn : 0 ≤ (g b - g 0) / (b - 0) := by
    simpa [g, hu0] using div_nonneg hgb_nn hb_pos.le
  linarith [hc_eq]

private lemma posSemidef_mulVec_eq_zero_of_quad_eq_zero {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP_psd : P.PosSemidef) {w : Fin d → ℝ} (hw : w ⬝ᵥ (P *ᵥ w) = 0) : P *ᵥ w = 0 := by
  have hP_symm : Pᵀ = P := (Matrix.isHermitian_iff_isSymm.mp hP_psd.isHermitian).eq
  let y : Fin d → ℝ := P *ᵥ w
  have ha : y ⬝ᵥ (P *ᵥ w) = 0 := by
    let a : ℝ := y ⬝ᵥ (P *ᵥ w); let b : ℝ := y ⬝ᵥ (P *ᵥ y)
    have hb_nn : 0 ≤ b := by simpa using hP_psd.dotProduct_mulVec_nonneg y
    by_contra ha_ne
    let t : ℝ := -a / (b + 1)
    have hnn : 0 ≤ (w + t • y) ⬝ᵥ (P *ᵥ (w + t • y)) := by
      simpa using hP_psd.dotProduct_mulVec_nonneg (w + t • y)
    have hwy : w ⬝ᵥ (P *ᵥ y) = a := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP_symm, dotProduct_comm]
    have h1 : (w + t • y) ⬝ᵥ (P *ᵥ (w + t • y)) = 2 * t * a + t ^ 2 * b := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hw, hwy]
      dsimp only [a, b]; ring
    have hb1 : b + 1 ≠ 0 := by linarith
    have hexp : (w + t • y) ⬝ᵥ (P *ᵥ (w + t • y)) = -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
      rw [h1, show t = -a / (b + 1) from rfl, eq_div_iff (pow_ne_zero 2 hb1)]
      calc (2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b) * (b + 1) ^ 2
          = 2 * (-a / (b + 1) * (b + 1)) * a * (b + 1) + (-a / (b + 1) * (b + 1)) ^ 2 * b := by
              ring
        _ = -(a ^ 2 * (b + 2)) := by rw [div_mul_cancel₀ _ hb1]; ring
    have hneg : -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero ha_ne) (by linarith)))
        (sq_pos_of_pos (by linarith))
    linarith
  have hy_sum : ∑ j : Fin d, y j ^ 2 = 0 := by simpa [y, dotProduct, sq] using ha
  ext j; exact sq_eq_zero_iff.mp <| le_antisymm
    (hy_sum ▸ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)) (sq_nonneg _)

private lemma add_sq_imag_posDef {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_det : H.det ≠ 0) (hP_psd : (H.map Complex.re).PosSemidef) :
    ((H.map Complex.re) + (H.map Complex.im)ᵀ * (H.map Complex.im)).PosDef := by
  let P := H.map Complex.re; let Q := H.map Complex.im
  have hP_symm : Pᵀ = P := (Matrix.isHermitian_iff_isSymm.mp hP_psd.isHermitian).eq
  have hherm : (P + Qᵀ * Q).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
    change (P + Qᵀ * Q)ᵀ = P + Qᵀ * Q
    simp [Matrix.transpose_add, Matrix.transpose_mul, hP_symm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun w hw ↦ ?_
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add]
  have hQ_dot : w ⬝ᵥ ((Qᵀ * Q) *ᵥ w) = ∑ j : Fin d, (Q *ᵥ w) j ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]; simp [dotProduct, sq]
  rw [hQ_dot]
  have hP_nn : 0 ≤ w ⬝ᵥ (P *ᵥ w) := by simpa using hP_psd.dotProduct_mulVec_nonneg w
  have hQ_nn : 0 ≤ ∑ j : Fin d, (Q *ᵥ w) j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_contra hle; push Not at hle
  have hPw : P *ᵥ w = 0 := posSemidef_mulVec_eq_zero_of_quad_eq_zero hP_psd (by linarith)
  have hQ0 : ∑ j : Fin d, (Q *ᵥ w) j ^ 2 = 0 := by linarith
  have hQw : Q *ᵥ w = 0 := funext fun j ↦ sq_eq_zero_iff.mp <| le_antisymm
    (hQ0 ▸ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)) (sq_nonneg _)
  have hHw : H *ᵥ ofRealPi w = 0 := funext fun j ↦ by
    simp only [Matrix.mulVec, dotProduct, ofRealPi_apply, Pi.zero_apply]
    have hdec : ∀ k : Fin d, H j k * (w k : ℂ) =
        ((P j k * w k : ℝ) : ℂ) + Complex.I * ((Q j k * w k : ℝ) : ℂ) := fun k ↦ by
      simp only [P, Q, Matrix.map_apply, Complex.ofReal_mul]
      rw [← mul_assoc, mul_comm Complex.I, ← add_mul, Complex.re_add_im]
    simp_rw [hdec, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum]
    change ((P *ᵥ w) j : ℂ) + Complex.I * ((Q *ᵥ w) j : ℂ) = 0
    rw [congrFun hPw j, congrFun hQw j]; simp
  exact hH_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨ofRealPi w,
    fun h0 ↦ hw (funext fun j ↦ by simpa [ofRealPi_apply] using congrFun h0 j), hHw⟩)

private lemma norm_le_of_fderiv_norm_le' {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {g : E → F} {δ M : ℝ} (hM : 0 ≤ M) (hg0 : g 0 = 0) (m : ℕ)
    (hdiff : ∀ z ∈ ball (0 : E) δ, DifferentiableAt 𝕜 g z)
    (hbound : ∀ z ∈ ball (0 : E) δ, ‖fderiv 𝕜 g z‖ ≤ M * ‖z‖ ^ m) :
    ∀ x ∈ ball (0 : E) δ, ‖g x‖ ≤ M * ‖x‖ ^ (m + 1) := fun x hx ↦ by
  have hx_lt : ‖x‖ < δ := by simpa [dist_zero_right] using hx
  have hs_ball : closedBall (0 : E) ‖x‖ ⊆ ball (0 : E) δ := fun z hz ↦ by
    simp only [mem_closedBall, mem_ball, dist_zero_right] at hz ⊢; exact hz.trans_lt hx_lt
  have hnorm := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := 𝕜)
    (fun z hz ↦ hdiff z (hs_ball hz))
    (fun z hz ↦ (hbound z (hs_ball hz)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (norm_nonneg z) (by simpa [dist_zero_right] using hz) m) hM))
    (convex_closedBall (0 : E) ‖x‖) (mem_closedBall_self (norm_nonneg x))
    (mem_closedBall_zero_iff.mpr le_rfl)
  rw [hg0, sub_zero, sub_zero] at hnorm
  exact hnorm.trans_eq (by rw [pow_succ, mul_assoc])

private lemma exists_ball_bound_pos {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {g : (Fin d → ℂ) → F} {r : ℝ} (hg : ContinuousOn g (closedBall 0 r)) :
    ∃ M > 0, ∀ z ∈ ball (0 : Fin d → ℂ) r, ‖g z‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Fin d → ℂ) r).exists_bound_of_continuousOn hg
  exact ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun z hz ↦ (hM₀ z (ball_subset_closedBall hz)).trans (le_max_left _ _)⟩

private lemma taylor_bounds_on_ball {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {fℂ : (Fin d → ℂ) → ℂ} {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hfℂ : AnalyticOnNhd ℂ fℂ (ball 0 (2 * R₁)))
    (hf_eq : ∀ x ∈ ball (0 : Fin d → ℝ) (2 * R₁), fℂ (ofRealPi x) = (f x : ℂ))
    (hf0 : f 0 = 0) (hdf0 : fderiv ℝ f 0 = 0) {M_mat : Matrix (Fin d) (Fin d) ℝ}
    (hM_symm : M_matᵀ = M_mat)
    (hM_eq : ∀ a b : Fin d → ℝ, fderiv ℝ (fderiv ℝ f) 0 a b = a ⬝ᵥ (M_mat *ᵥ b)) :
    ∃ M₃ > 0,
      (∀ x ∈ ball (0 : Fin d → ℝ) R₁,
        |f x - (1 / 2 : ℝ) * (x ⬝ᵥ (M_mat *ᵥ x))| ≤ M₃ * ‖x‖ ^ 3) ∧
      (∀ x ∈ ball (0 : Fin d → ℝ) R₁, ∀ y : Fin d → ℝ,
        |fderiv ℝ f x y - y ⬝ᵥ (M_mat *ᵥ x)| ≤ M₃ * ‖x‖ ^ 2 * ‖y‖) := by
  have hcomp := fderiv_comp_ofRealPi (by positivity) hfℂ hf_eq
  have hcb : closedBall (0 : Fin d → ℂ) R₁ ⊆ ball (0 : Fin d → ℂ) (2 * R₁) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨M₃, hM₃_pos, hM₃⟩ :=
    exists_ball_bound_pos (hfℂ.fderiv.fderiv.fderiv.continuousOn.mono hcb)
  have hfℂ_0 : fℂ 0 = 0 := by simpa [hf0] using hf_eq 0 (mem_ball_self (by positivity))
  have hdfℂ_0 : fderiv ℂ fℂ 0 = 0 := by
    ext z; rw [← rePi_add_I_smul_imPi z]
    simp only [map_add, map_smul, zero_apply, smul_eq_mul]
    rw [← ofRealPi_zero, hcomp.1 0 (mem_ball_self (by positivity)),
      hcomp.1 0 (mem_ball_self (by positivity)), hdf0]; simp
  let B := fderiv ℂ (fderiv ℂ fℂ) 0
  let D₁ : (Fin d → ℂ) → ((Fin d → ℂ) →L[ℂ] ℂ) := fun z ↦ fderiv ℂ fℂ z - B z
  let rℂ : (Fin d → ℂ) → ℂ := fun z ↦ fℂ z - (1 / 2 : ℂ) * (B z z)
  have hD₁_diff : ∀ z ∈ ball (0 : Fin d → ℂ) R₁, DifferentiableAt ℂ D₁ z := fun z hz ↦
    ((hfℂ.fderiv z (ball_subset_closedBall.trans hcb hz)).differentiableAt).sub B.differentiableAt
  have hD₂_diff : ∀ z ∈ ball (0 : Fin d → ℂ) R₁, DifferentiableAt ℂ (fderiv ℂ D₁) z :=
    fun z hz ↦ by
      have hb := ball_subset_closedBall.trans hcb hz
      refine ((hfℂ.fderiv.fderiv z hb).differentiableAt.sub
        (differentiableAt_const B)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hb] with w hw
      exact ((hfℂ.fderiv w hw).differentiableAt.hasFDerivAt.sub B.hasFDerivAt).fderiv
  have hD₁_fd0 : fderiv ℂ D₁ 0 = 0 := by
    rw [show D₁ = fderiv ℂ fℂ - ⇑B from rfl,
      ((hfℂ.fderiv 0 (mem_ball_self (by positivity))).differentiableAt.hasFDerivAt.sub
        B.hasFDerivAt).fderiv, sub_self]
  have hD₂_bound : ∀ z ∈ ball (0 : Fin d → ℂ) R₁, ‖fderiv ℂ D₁ z‖ ≤ M₃ * ‖z‖ := by
    simpa using norm_le_of_fderiv_norm_le' hM₃_pos.le hD₁_fd0 0 hD₂_diff fun z hz ↦ by
      have hb := ball_subset_closedBall.trans hcb hz
      have hev : fderiv ℂ D₁ =ᶠ[𝓝 z] fun w ↦ fderiv ℂ (fderiv ℂ fℂ) w - B := by
        filter_upwards [isOpen_ball.mem_nhds hb] with w hw
        exact ((hfℂ.fderiv w hw).differentiableAt.hasFDerivAt.sub B.hasFDerivAt).fderiv
      have hfd_eq : fderiv ℂ (fderiv ℂ D₁) z = fderiv ℂ (fderiv ℂ (fderiv ℂ fℂ)) z := by
        simpa using (((hfℂ.fderiv.fderiv z hb).differentiableAt.hasFDerivAt.sub
          (hasFDerivAt_const B z)).congr_of_eventuallyEq hev).fderiv
      rw [hfd_eq, pow_zero, mul_one]; exact hM₃ z hz
  have hD₁_bound : ∀ z ∈ ball (0 : Fin d → ℂ) R₁, ‖D₁ z‖ ≤ M₃ * ‖z‖ ^ 2 :=
    norm_le_of_fderiv_norm_le' hM₃_pos.le (by simp [D₁, hdfℂ_0]) 1 hD₁_diff fun z hz ↦ by
      simpa using hD₂_bound z hz
  have hsymm : IsSymmSndFDerivAt ℂ fℂ 0 :=
    ((hfℂ 0 (mem_ball_self (by positivity))).contDiffAt (n := 3)).isSymmSndFDerivAt
      (by simp; norm_num)
  have hB_quad : ∀ z : Fin d → ℂ, HasFDerivAt (fun w ↦ (1 / 2 : ℂ) * B w w) (B z) z := fun z ↦
    ((B.hasFDerivAt.clm_apply (hasFDerivAt_id z)).const_mul (1 / 2 : ℂ)).congr_fderiv <| by
      ext v; simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, id_eq, smul_eq_mul]
      rw [hsymm v z]; ring
  have hr_bound : ∀ z ∈ ball (0 : Fin d → ℂ) R₁, ‖rℂ z‖ ≤ M₃ * ‖z‖ ^ 3 :=
    norm_le_of_fderiv_norm_le' hM₃_pos.le (by simp [rℂ, hfℂ_0]) 2
      (fun z hz ↦ ((hfℂ z (ball_subset_closedBall.trans hcb hz)).differentiableAt).sub
        (hB_quad z).differentiableAt)
      fun z hz ↦ by
        rw [show rℂ = fℂ - fun w ↦ (1 / 2 : ℂ) * B w w from rfl,
          (((hfℂ z (ball_subset_closedBall.trans hcb hz)).differentiableAt.hasFDerivAt).sub
            (hB_quad z)).fderiv]
        exact hD₁_bound z hz
  refine ⟨M₃, hM₃_pos, fun x hx ↦ ?_, fun x hx y ↦ ?_⟩
  · have hr := hr_bound (ofRealPi x) (by simpa using hx)
    rw [norm_ofRealPi] at hr
    have hBx : B (ofRealPi x) (ofRealPi x) = ((x ⬝ᵥ (M_mat *ᵥ x) : ℝ) : ℂ) := by
      change fderiv ℂ (fderiv ℂ fℂ) 0 _ _ = _; rw [hcomp.2 x x, hM_eq x x]
    have hsub : rℂ (ofRealPi x) =
        ((f x - (1 / 2 : ℝ) * (x ⬝ᵥ (M_mat *ᵥ x)) : ℝ) : ℂ) := by
      simp only [rℂ, hf_eq x (ball_subset_ball (by linarith) hx), hBx]; push_cast; ring
    rwa [hsub, Complex.norm_real, Real.norm_eq_abs] at hr
  · have hD := (D₁ (ofRealPi x)).le_opNorm (ofRealPi y)
    have hDn := mul_le_mul_of_nonneg_right (hD₁_bound (ofRealPi x) (by simpa using hx))
      (norm_nonneg (ofRealPi y))
    simp only [norm_ofRealPi] at hD hDn
    have hBy : B (ofRealPi x) (ofRealPi y) = ((y ⬝ᵥ (M_mat *ᵥ x) : ℝ) : ℂ) := by
      change fderiv ℂ (fderiv ℂ fℂ) 0 _ _ = _
      rw [hcomp.2 x y, hM_eq x y, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_symm,
        dotProduct_comm]
    have hsub : D₁ (ofRealPi x) (ofRealPi y) =
        ((fderiv ℝ f x y - y ⬝ᵥ (M_mat *ᵥ x) : ℝ) : ℂ) := by
      change fderiv ℂ fℂ (ofRealPi x) (ofRealPi y) - B _ _ = _
      rw [hcomp.1 x (ball_subset_ball (by linarith) hx) y, hBy, Complex.ofReal_sub]
    have htot := hD.trans hDn
    rwa [hsub, Complex.norm_real, Real.norm_eq_abs] at htot

private lemma complex_taylor_second_order {d : ℕ} {gℂ : (Fin d → ℂ) → ℂ} {R₁ M₂ : ℝ}
    (hM₂ : 0 ≤ M₂) (hdiff : ∀ z ∈ ball (0 : Fin d → ℂ) R₁, DifferentiableAt ℂ gℂ z)
    (hdiff2 : ∀ z ∈ ball (0 : Fin d → ℂ) R₁, DifferentiableAt ℂ (fderiv ℂ gℂ) z)
    (hbound : ∀ z ∈ ball (0 : Fin d → ℂ) R₁, ‖fderiv ℂ (fderiv ℂ gℂ) z‖ ≤ M₂)
    {z₀ h : Fin d → ℂ} (hz₀ : z₀ ∈ ball (0 : Fin d → ℂ) R₁)
    (hz₁ : z₀ + h ∈ ball (0 : Fin d → ℂ) R₁) :
    ‖gℂ (z₀ + h) - gℂ z₀ - fderiv ℂ gℂ z₀ h‖ ≤ M₂ * ‖h‖ ^ 2 := by
  let γ : ℝ → Fin d → ℂ := fun t ↦ z₀ + (t : ℂ) • h
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ ball (0 : Fin d → ℂ) R₁ := fun t ht ↦ by
    have hconv := (convex_ball (0 : Fin d → ℂ) R₁) hz₀ hz₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
    rwa [show γ t = (1 - t) • z₀ + t • (z₀ + h) from funext fun i ↦ by
      simp [γ, Complex.real_smul]; ring]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ h t := fun t ↦ by
    simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := t)).smul_const h).const_add z₀
  let F : ℝ → ℂ := fun t ↦ gℂ (γ t) - gℂ z₀ - (t : ℂ) * fderiv ℂ gℂ z₀ h
  have hF_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt F (fderiv ℂ gℂ (γ t) h - fderiv ℂ gℂ z₀ h) t := fun t ht ↦
    ((((hdiff (γ t) (hγ_mem t ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      (hγ_deriv t)).sub_const (gℂ z₀)).sub
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (fderiv ℂ gℂ z₀ h))
  have hF_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv F t‖ ≤ M₂ * ‖h‖ ^ 2 := fun t ht ↦ by
    rw [(hF_deriv t ht).deriv]
    have hseg := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) hdiff2 hbound
      (convex_ball 0 R₁) hz₀ (hγ_mem t ht)
    have hγ_sub : ‖γ t - z₀‖ ≤ ‖h‖ := by
      rw [show γ t - z₀ = (t : ℂ) • h by simp [γ], norm_smul, Complex.norm_real,
        Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg h) ht.2
    exact (ContinuousLinearMap.le_opNorm _ h).trans ((mul_le_mul_of_nonneg_right
      (hseg.trans (mul_le_mul_of_nonneg_left hγ_sub hM₂)) (norm_nonneg h)).trans_eq (by ring))
  simpa [F, γ] using Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun t ht ↦ (hF_deriv t ht).differentiableAt) hF_bound (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)

private lemma deformed_hessian_posDef {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_symm : H.IsSymm) (hP_psd : (H.map Complex.re).PosSemidef)
    {c₀ M_P ε : ℝ} (hc₀ : 0 < c₀) (hMP_pos : 0 < M_P)
    (hε_le_one : ε ≤ 1) (hε_MP : ε * M_P ≤ 1)
    (hlow : ∀ y : Fin d → ℝ,
      c₀ * ∑ j : Fin d, y j ^ 2 ≤
        y ⬝ᵥ ((H.map Complex.re) *ᵥ y) + ∑ j : Fin d, ((H.map Complex.im) *ᵥ y) j ^ 2)
    (hMP : ∀ w : Fin d → ℝ,
      w ⬝ᵥ ((H.map Complex.re) *ᵥ w) ≤ M_P * ∑ j : Fin d, w j ^ 2) :
    let Q : Matrix (Fin d) (Fin d) ℝ := H.map Complex.im
    let T : ℝ → Matrix (Fin d) (Fin d) ℂ :=
      fun s ↦ 1 - (Complex.I * (s : ℂ)) • Q.map Complex.ofReal
    (∀ s : ℝ, (T s).IsSymm ∧ (T s * H * T s).IsSymm) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) ε, ((T s * H * T s).map Complex.re).PosSemidef) ∧
    (∀ s ∈ Set.Ioc (0 : ℝ) ε, ((T s * H * T s).map Complex.re).PosDef) := by
  intro Q T
  let P : Matrix (Fin d) (Fin d) ℝ := H.map Complex.re
  have hQ_symm : Qᵀ = Q := Matrix.ext fun j k ↦
    congr_arg Complex.im (congr_fun (congr_fun hH_symm j) k)
  have hT_symm : ∀ s : ℝ, (T s).IsSymm := fun s ↦ Matrix.ext fun j k ↦ by
    change (T s) k j = (T s) j k
    simp [T, Matrix.one_apply, eq_comm, (congr_fun (congr_fun hQ_symm j) k).symm]
  have hTHT_symm : ∀ s : ℝ, (T s * H * T s).IsSymm := fun s ↦ by
    change (T s * H * T s)ᵀ = T s * H * T s
    rw [Matrix.transpose_mul, Matrix.transpose_mul, (hT_symm s).eq, hH_symm.eq, Matrix.mul_assoc]
  have hmap_mul : ∀ A B : Matrix (Fin d) (Fin d) ℝ,
      A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := fun A B ↦
    Matrix.ext fun j k ↦ by simp [Matrix.mul_apply]
  have hre_formula : ∀ s : ℝ,
      (T s * H * T s).map Complex.re = P + (2 * s) • (Q * Q) - (s ^ 2) • (Q * P * Q) := fun s ↦ by
    let PC := P.map Complex.ofReal; let QC := Q.map Complex.ofReal; let sC : ℂ := (s : ℂ)
    have hH_split : H = PC + Complex.I • QC := Matrix.ext fun j k ↦ by
      simp only [P, Q, PC, QC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      rw [mul_comm Complex.I]; exact (Complex.re_add_im (H j k)).symm
    have hmul : T s * H * T s =
        (PC + (2 * sC) • (QC * QC) - (sC ^ 2) • (QC * PC * QC)) +
          Complex.I • (QC - sC • (QC * PC + PC * QC) - (sC ^ 2) • (QC * QC * QC)) := by
      rw [show T s = 1 - (Complex.I * sC) • QC from rfl, hH_split]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_smul,
        Matrix.mul_assoc]
      rw [show Complex.I * sC * (Complex.I * (Complex.I * sC)) = -(Complex.I * sC ^ 2) by
          rw [show Complex.I * sC * (Complex.I * (Complex.I * sC)) =
            (Complex.I * Complex.I) * (Complex.I * sC ^ 2) by ring, Complex.I_mul_I]; ring,
        show Complex.I * sC * (Complex.I * sC) = -(sC ^ 2) by
          rw [mul_mul_mul_comm, Complex.I_mul_I]; ring,
        show (Complex.I * sC) * Complex.I = -sC by rw [mul_right_comm, Complex.I_mul_I]; ring,
        show Complex.I * (Complex.I * sC) = -sC by rw [← mul_assoc, Complex.I_mul_I]; ring,
        show (2 * sC) • (QC * QC) = sC • (QC * QC) + sC • (QC * QC) by rw [two_mul, add_smul]]
      simp only [neg_smul]; abel
    have hre_p : PC + (2 * sC) • (QC * QC) - (sC ^ 2) • (QC * PC * QC) =
        (P + (2 * s) • (Q * Q) - (s ^ 2) • (Q * P * Q)).map Complex.ofReal := by
      simp only [sC, PC, QC, hmap_mul, ← Complex.ofReal_pow]
      ext j k; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have him_p : QC - sC • (QC * PC + PC * QC) - (sC ^ 2) • (QC * QC * QC) =
        (Q - s • (Q * P + P * Q) - (s ^ 2) • (Q * Q * Q)).map Complex.ofReal := by
      simp only [sC, PC, QC, hmap_mul, ← Complex.ofReal_pow]
      ext j k; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hmul, hre_p, him_p]; ext j k; simp [-Complex.ofReal_pow, Matrix.map_apply]
  have hquad_low : ∀ s ∈ Set.Icc (0 : ℝ) ε, ∀ y : Fin d → ℝ,
      s * c₀ * ∑ j : Fin d, y j ^ 2 ≤
        y ⬝ᵥ (((T s * H * T s).map Complex.re) *ᵥ y) := fun s hs y ↦ by
    rw [hre_formula s, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    let w : Fin d → ℝ := Q *ᵥ y
    have hQQ : y ⬝ᵥ ((Q * Q) *ᵥ y) = ∑ j : Fin d, w j ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_symm]
      simp [w, dotProduct, sq]
    have hQPQ : y ⬝ᵥ ((Q * P * Q) *ᵥ y) = w ⬝ᵥ (P *ᵥ w) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_symm]
    rw [hQQ, hQPQ]
    have hPy_nn : 0 ≤ y ⬝ᵥ (P *ᵥ y) := by simpa using hP_psd.dotProduct_mulVec_nonneg y
    have hw_nn : 0 ≤ ∑ j : Fin d, w j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs2_MP : s ^ 2 * M_P ≤ s := by
      nlinarith [hs.1, (mul_le_mul_of_nonneg_right hs.2 hMP_pos.le).trans hε_MP]
    linarith [mul_le_of_le_one_left hPy_nn (hs.2.trans hε_le_one),
      mul_le_mul_of_nonneg_left (hMP w) (sq_nonneg s),
      mul_le_mul_of_nonneg_right hs2_MP hw_nn, mul_le_mul_of_nonneg_left (hlow y) hs.1]
  have hherm_re : ∀ s : ℝ, ((T s * H * T s).map Complex.re).IsHermitian := fun s ↦
    Matrix.isHermitian_iff_isSymm.mpr <| Matrix.ext fun j k ↦ by
      simpa [Matrix.map_apply] using
        congr_arg Complex.re (congr_fun (congr_fun (hTHT_symm s).eq j) k)
  refine ⟨fun s ↦ ⟨hT_symm s, hTHT_symm s⟩, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hherm_re s) fun y ↦ ?_
    rw [star_trivial]
    exact (mul_nonneg (mul_nonneg hs.1 hc₀.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (hquad_low s hs y)
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (hherm_re s) fun y hy ↦ ?_
    rw [star_trivial]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, y j₀ ≠ 0 := by by_contra h; push Not at h; exact hy (funext h)
    have hsum_pos : 0 < ∑ j : Fin d, y j ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
    exact (mul_pos (mul_pos hs.1 hc₀) hsum_pos).trans_le (hquad_low s ⟨hs.1.le, hs.2⟩ y)

private lemma principalEigSqrtProd_deformed_div_det {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_det : H.det ≠ 0) {ε : ℝ} (hε_pos : 0 < ε)
    (T : ℝ → Matrix (Fin d) (Fin d) ℂ) (hT0 : T 0 = 1) (hT_cont : Continuous T)
    (hTHT_symm : ∀ s : ℝ, (T s * H * T s).IsSymm)
    (hTHT_psd : ∀ s ∈ Set.Icc (0 : ℝ) ε, ((T s * H * T s).map Complex.re).PosSemidef)
    (hTHT_posDef : ∀ s ∈ Set.Ioc (0 : ℝ) ε, ((T s * H * T s).map Complex.re).PosDef) :
    (T ε * H * T ε).principalEigSqrtProd / (T ε).det = H.principalEigSqrtProd := by
  have hTHT_det : ∀ s ∈ Set.Icc (0 : ℝ) ε, (T s * H * T s).det ≠ 0 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simpa [hT0] using hH_det
    · exact (complexGaussianIntegral_ne_zero_of_re_posDef (hTHT_symm s)
        (hTHT_posDef s ⟨hs_pos, hs.2⟩)).2
  have hT_det : ∀ s ∈ Set.Icc (0 : ℝ) ε, (T s).det ≠ 0 := fun s hs h0 ↦
    hTHT_det s hs (by simp [Matrix.det_mul, h0])
  have hE_cont : ContinuousOn (fun s ↦ (T s * H * T s).principalEigSqrtProd) (Set.Icc (0 : ℝ) ε) :=
    (continuousOn_principalEigSqrtProd d).comp
      ((hT_cont.mul continuous_const).mul hT_cont).continuousOn
      fun s hs _ hz ↦ mem_slitPlane_of_mem_charpoly_roots_of_re_posSemidef (hTHT_symm s)
        (hTHT_psd s hs) (hTHT_det s hs) hz
  have hdet_cont : Continuous (fun s ↦ (T s).det) := by
    simp_rw [Matrix.det_apply]
    exact continuous_finsetSum _ fun σ _ ↦ continuous_const.smul <| continuous_finsetProd _
      fun j _ ↦ (continuous_apply j).comp ((continuous_apply (σ j)).comp hT_cont)
  let q : ℝ → ℂ := fun s ↦ (T s * H * T s).principalEigSqrtProd / (T s).det
  have hq_sq : ∀ s ∈ Set.Icc (0 : ℝ) ε, q s ^ 2 = H.principalEigSqrtProd ^ 2 := fun s hs ↦ by
    simp only [q, div_pow, sq_principalEigSqrtProd, Matrix.det_mul]; field_simp [hT_det s hs]
  exact Complex.eq_of_continuousOn_Icc_of_sq_eq (principalEigSqrtProd_ne_zero hH_det)
    (hE_cont.div hdet_cont.continuousOn hT_det) hq_sq (by simp [hT0]) ⟨hε_pos.le, le_rfl⟩

private noncomputable def smoothCutoff {d : ℕ} (r : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, Real.smoothTransition (2 - 4 * (x j / r) ^ 2)

private lemma smoothCutoff_props {d : ℕ} {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 3 (smoothCutoff (d := d) r) ∧
    (∀ x : Fin d → ℝ, 0 ≤ smoothCutoff r x ∧ smoothCutoff r x ≤ 1) ∧
    (∀ x : Fin d → ℝ, (∀ j : Fin d, |x j| ≤ r / 2) → smoothCutoff r x = 1) ∧
    (∀ x : Fin d → ℝ, ∀ b : Fin d, (x b = -r ∨ x b = r) → smoothCutoff r x = 0) := by
  have hfac : ∀ j : Fin d,
      ContDiff ℝ 3 (fun x : Fin d → ℝ ↦ Real.smoothTransition (2 - 4 * (x j / r) ^ 2)) :=
    fun j ↦ (Real.smoothTransition.contDiff (n := (3 : ℕ∞))).comp (contDiff_const.sub
      (contDiff_const.mul (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ)
        j).contDiff.div_const r).pow 2)))
  have hprod : ∀ s : Finset (Fin d), ContDiff ℝ 3
      (fun x : Fin d → ℝ ↦ ∏ j ∈ s, Real.smoothTransition (2 - 4 * (x j / r) ^ 2)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a t hat ih => simp_rw [Finset.prod_insert hat]; exact (hfac a).mul ih
  refine ⟨hprod Finset.univ, fun x ↦ ⟨Finset.prod_nonneg fun _ _ ↦ Real.smoothTransition.nonneg _,
      Finset.prod_le_one₀ (fun _ _ ↦ Real.smoothTransition.nonneg _)
        (fun _ _ ↦ Real.smoothTransition.le_one _)⟩, fun x hx ↦ ?_, fun x b hxb ↦ ?_⟩
  · refine Finset.prod_eq_one fun j _ ↦ Real.smoothTransition.one_of_one_le ?_
    have habs : |x j / r| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith [hx j]
    linarith [show (x j / r) ^ 2 ≤ 1 / 4 from
      by simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by norm_num)]
  · refine Finset.prod_eq_zero (Finset.mem_univ b) (Real.smoothTransition.zero_of_nonpos ?_)
    have hsq : (x b / r) ^ 2 = 1 := by rcases hxb with h | h <;> simp [h, hr.ne']
    linarith

private lemma deformed_re_pos_inner {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℝ}
    (hP_psd : P.PosSemidef) {c₀ M_Q M_u3 M_v2 M_u2 M_v2C R₁ r ε : ℝ}
    (hc₀ : 0 < c₀) (hMQ : 0 ≤ M_Q) (hMu3_nn : 0 ≤ M_u3)
    (hMu2 : 0 ≤ M_u2) (hMv2C : 0 ≤ M_v2C) (hr : 0 < r) (hr_R₁ : r < R₁ / 4)
    (hMu3 : 8 * M_u3 * r ≤ c₀) (hMv2 : M_v2 ^ 2 * r ^ 2 ≤ c₀ / 8)
    (hε_pos : 0 < ε) (hε_one : ε ≤ 1) (hε_C : ε * (M_u2 + M_v2C) ≤ 1 / 4)
    (hε_Q : ε * M_Q * r < R₁ / 4) (hQ_bound : ∀ x : Fin d → ℝ, ‖Q *ᵥ x‖ ≤ M_Q * ‖x‖)
    (hlow : ∀ y : Fin d → ℝ,
      c₀ * ∑ j : Fin d, y j ^ 2 ≤ y ⬝ᵥ (P *ᵥ y) + ∑ j : Fin d, (Q *ᵥ y) j ^ 2)
    {u v : (Fin d → ℝ) → ℝ} {uℂ vℂ : (Fin d → ℂ) → ℂ}
    (huℂ : AnalyticOnNhd ℂ uℂ (ball 0 (2 * R₁))) (hvℂ : AnalyticOnNhd ℂ vℂ (ball 0 (2 * R₁)))
    (hu_eq : ∀ x ∈ ball (0 : Fin d → ℝ) (2 * R₁), uℂ (ofRealPi x) = (u x : ℂ))
    (hv_eq : ∀ x ∈ ball (0 : Fin d → ℝ) (2 * R₁), vℂ (ofRealPi x) = (v x : ℂ))
    (hu_nn : ∀ x : Fin d → ℝ, (∀ j : Fin d, |x j| ≤ r / 2) → 0 ≤ u x)
    (hu_tay : ∀ x ∈ ball (0 : Fin d → ℝ) R₁,
      |u x - (1 / 2 : ℝ) * (x ⬝ᵥ (P *ᵥ x))| ≤ M_u3 * ‖x‖ ^ 3)
    (hv_tay : ∀ x ∈ ball (0 : Fin d → ℝ) R₁, ∀ y : Fin d → ℝ,
      |fderiv ℝ v x y - y ⬝ᵥ (Q *ᵥ x)| ≤ M_v2 * ‖x‖ ^ 2 * ‖y‖)
    (hu2_bound : ∀ z ∈ ball (0 : Fin d → ℂ) (R₁ / 2), ‖fderiv ℂ (fderiv ℂ uℂ) z‖ ≤ M_u2)
    (hv2_bound : ∀ z ∈ ball (0 : Fin d → ℂ) (R₁ / 2), ‖fderiv ℂ (fderiv ℂ vℂ) z‖ ≤ M_v2C)
    {x : Fin d → ℝ} (hx_box : ∀ j : Fin d, |x j| ≤ r / 2) (hx_ne : x ≠ 0) :
    0 < (uℂ (ofRealPi x - (Complex.I * (ε : ℂ)) • ofRealPi (Q *ᵥ x)) +
      Complex.I * vℂ (ofRealPi x -
        (Complex.I * (ε : ℂ)) • ofRealPi (Q *ᵥ x))).re := by
  have hR₁_pos : 0 < R₁ := by linarith
  have hnx_le_r : ‖x‖ ≤ r := ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
    simpa [Real.norm_eq_abs] using hx_box j).trans (half_le_self hr.le)
  have hx_half_R₁ : x ∈ ball (0 : Fin d → ℝ) (R₁ / 2) := by rw [mem_ball, dist_zero_right]; linarith
  have hx_R₁ : x ∈ ball (0 : Fin d → ℝ) R₁ := ball_subset_ball (by linarith) hx_half_R₁
  have hx_2R₁ : x ∈ ball (0 : Fin d → ℝ) (2 * R₁) := ball_subset_ball (by linarith) hx_R₁
  let w := Q *ᵥ x; let z₀ := ofRealPi x
  let h : Fin d → ℂ := (-(Complex.I * (ε : ℂ))) • ofRealPi w
  have hz₀_mem : z₀ ∈ ball (0 : Fin d → ℂ) (R₁ / 2) := by simpa [z₀] using hx_half_R₁
  have hnh_eq : ‖h‖ = ε * ‖w‖ := by
    rw [show h = (-(Complex.I * (ε : ℂ))) • ofRealPi w from rfl, norm_smul, norm_neg,
      Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hε_pos.le, norm_ofRealPi]
  have hz₁_mem : z₀ + h ∈ ball (0 : Fin d → ℂ) (R₁ / 2) := by
    rw [mem_ball, dist_zero_right]
    have hnh_le : ‖h‖ ≤ ε * M_Q * r := by
      rw [hnh_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((hQ_bound x).trans (mul_le_mul_of_nonneg_left hnx_le_r hMQ)) hε_pos.le
    have hz₀_lt : ‖z₀‖ < R₁ / 4 := by simpa [z₀] using hnx_le_r.trans_lt hr_R₁
    exact (norm_add_le z₀ h).trans_lt (by linarith)
  let err_u := uℂ (z₀ + h) - uℂ z₀ - fderiv ℂ uℂ z₀ h
  let err_v := vℂ (z₀ + h) - vℂ z₀ - fderiv ℂ vℂ z₀ h
  have herr_u_le : ‖err_u‖ ≤ M_u2 * ‖h‖ ^ 2 := complex_taylor_second_order hMu2
    (fun z hz ↦ (huℂ z (ball_subset_ball (by linarith) hz)).differentiableAt)
    (fun z hz ↦ (huℂ.fderiv z (ball_subset_ball (by linarith) hz)).differentiableAt)
    hu2_bound hz₀_mem hz₁_mem
  have herr_v_le : ‖err_v‖ ≤ M_v2C * ‖h‖ ^ 2 := complex_taylor_second_order hMv2C
    (fun z hz ↦ (hvℂ z (ball_subset_ball (by linarith) hz)).differentiableAt)
    (fun z hz ↦ (hvℂ.fderiv z (ball_subset_ball (by linarith) hz)).differentiableAt)
    hv2_bound hz₀_mem hz₁_mem
  have hdf_u : fderiv ℂ uℂ z₀ h = -Complex.I * ((ε * fderiv ℝ u x w : ℝ) : ℂ) := by
    dsimp only [z₀, h]; rw [map_smul, smul_eq_mul,
      (fderiv_comp_ofRealPi (by positivity) huℂ hu_eq).1 x hx_2R₁ w]; push_cast; ring
  have hdf_v : fderiv ℂ vℂ z₀ h = -Complex.I * ((ε * fderiv ℝ v x w : ℝ) : ℂ) := by
    dsimp only [z₀, h]; rw [map_smul, smul_eq_mul,
      (fderiv_comp_ofRealPi (by positivity) hvℂ hv_eq).1 x hx_2R₁ w]; push_cast; ring
  have hre_split : (uℂ (z₀ + h) + Complex.I * vℂ (z₀ + h)).re =
      u x + ε * fderiv ℝ v x w + (err_u.re - err_v.im) := by
    have hu1 : uℂ (z₀ + h) = (u x : ℂ) + fderiv ℂ uℂ z₀ h + err_u := by
      simp only [err_u, hu_eq x hx_2R₁, z₀]; ring
    have hv1 : vℂ (z₀ + h) = (v x : ℂ) + fderiv ℂ vℂ z₀ h + err_v := by
      simp only [err_v, hv_eq x hx_2R₁, z₀]; ring
    rw [Complex.add_re, Complex.I_mul_re, hu1, hv1, Complex.add_re, Complex.add_re,
      Complex.ofReal_re, hdf_u, Complex.add_im, Complex.add_im, Complex.ofReal_im, hdf_v]
    simp; ring
  have herr_abs : |err_u.re - err_v.im| ≤ (ε / 4) * ∑ j : Fin d, w j ^ 2 := by
    have h1 : |err_u.re - err_v.im| ≤ (M_u2 + M_v2C) * ‖h‖ ^ 2 :=
      (abs_sub _ _).trans ((add_le_add (Complex.abs_re_le_norm _)
        (Complex.abs_im_le_norm _)).trans (by linarith))
    have h2 : (M_u2 + M_v2C) * ‖h‖ ^ 2 = (ε * (M_u2 + M_v2C)) * (ε * ‖w‖ ^ 2) := by
      rw [hnh_eq]; ring
    exact h1.trans (h2 ▸ (mul_le_mul hε_C (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq' w)
      hε_pos.le) (mul_nonneg hε_pos.le (sq_nonneg _)) (by norm_num)).trans_eq (by ring))
  have hv_est : fderiv ℝ v x w ≥
      (3 / 4 : ℝ) * ∑ j : Fin d, w j ^ 2 - (c₀ / 8) * ∑ j : Fin d, x j ^ 2 := by
    have hv_diff_le := (abs_sub_le_iff.mp (hv_tay x hx_R₁ w)).2
    have hw_dot : w ⬝ᵥ (Q *ᵥ x) = ∑ j : Fin d, w j ^ 2 := by simp [w, dotProduct, sq]
    have ham : M_v2 * ‖x‖ ^ 2 * ‖w‖ ≤ M_v2 ^ 2 * ‖x‖ ^ 4 + ‖w‖ ^ 2 / 4 := by
      nlinarith [sq_nonneg (M_v2 * ‖x‖ ^ 2 - ‖w‖ / 2)]
    have hx4 : ‖x‖ ^ 4 ≤ r ^ 2 * ‖x‖ ^ 2 := (by ring : ‖x‖ ^ 4 = ‖x‖ ^ 2 * ‖x‖ ^ 2).symm ▸
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnx_le_r 2) (sq_nonneg _)
    have hnorm4 : M_v2 ^ 2 * ‖x‖ ^ 4 ≤ (c₀ / 8) * ∑ j : Fin d, x j ^ 2 :=
      (by nlinarith [sq_nonneg M_v2] : M_v2 ^ 2 * ‖x‖ ^ 4 ≤ (M_v2 ^ 2 * r ^ 2) * ‖x‖ ^ 2).trans
        (mul_le_mul hMv2 (norm_sq_le_sum_sq' x) (sq_nonneg _) (by positivity))
    linarith [norm_sq_le_sum_sq' w]
  have hmain_low : (uℂ (z₀ + h) + Complex.I * vℂ (z₀ + h)).re ≥
      u x + (ε / 2) * ∑ j : Fin d, w j ^ 2 - (ε * c₀ / 8) * ∑ j : Fin d, x j ^ 2 := by
    have := (abs_le.mp herr_abs).1; have := mul_le_mul_of_nonneg_left hv_est hε_pos.le; linarith
  have hw_nn : 0 ≤ ∑ j : Fin d, w j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hfinal_low : (ε * c₀ / 8) * ∑ j : Fin d, x j ^ 2 ≤
      (uℂ (z₀ + h) + Complex.I * vℂ (z₀ + h)).re := by
    by_cases hcase : 4 * M_u3 * ‖x‖ ^ 3 ≤ x ⬝ᵥ (P *ᵥ x)
    · have hu_low := (abs_sub_le_iff.mp (hu_tay x hx_R₁)).2
      have hεP : (ε / 4) * (x ⬝ᵥ (P *ᵥ x)) ≤ u x :=
        (mul_le_mul_of_nonneg_right (by linarith : ε / 4 ≤ 1 / 4)
          (by simpa using hP_psd.dotProduct_mulVec_nonneg x)).trans (by linarith)
      have hlow_x := mul_le_mul_of_nonneg_left (hlow x) (by linarith : 0 ≤ ε / 4)
      have hW_le := mul_le_mul_of_nonneg_right (by linarith : ε / 4 ≤ ε / 2) hw_nn; linarith
    · push Not at hcase
      have hx3_le : 4 * M_u3 * ‖x‖ ^ 3 ≤ (c₀ / 2) * ∑ j : Fin d, x j ^ 2 :=
        ((by ring : 4 * M_u3 * ‖x‖ ^ 3 = (4 * M_u3 * ‖x‖) * ‖x‖ ^ 2) ▸
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnx_le_r (by positivity))
            (sq_nonneg _)).trans (mul_le_mul (by linarith) (norm_sq_le_sum_sq' x) (sq_nonneg _)
              (by positivity))
      have hε_hw := mul_le_mul_of_nonneg_left (by linarith [hlow x] :
        (c₀ / 2) * ∑ j : Fin d, x j ^ 2 ≤ ∑ j : Fin d, w j ^ 2) (by linarith : 0 ≤ ε / 2)
      have := hu_nn x hx_box; linarith
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, x j₀ ≠ 0 := by by_contra h; push Not at h; exact hx_ne (funext h)
  have hsum_pos : 0 < ∑ j : Fin d, x j ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
  refine (mul_pos (div_pos (mul_pos hε_pos hc₀) (by norm_num : (0 : ℝ) < 8)) hsum_pos).trans_le ?_
  rw [sub_eq_add_neg, ← neg_smul]; exact hfinal_low

private lemma deformed_re_pos_outer {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    {M_Q M_1 R₁ r ε δ_mid : ℝ} (hMQ : 0 ≤ M_Q) (hM1 : 0 ≤ M_1)
    (hr : 0 < r) (hr_R₁ : r < R₁ / 4) (hε_pos : 0 < ε) (hε_Q : ε * M_Q * r < R₁ / 4)
    (hε_δ : M_1 * ε * M_Q * r ≤ δ_mid / 2) (hδ_pos : 0 < δ_mid)
    (hQ_bound : ∀ x : Fin d → ℝ, ‖Q *ᵥ x‖ ≤ M_Q * ‖x‖)
    {φ : (Fin d → ℝ) → ℂ} {φℂ : (Fin d → ℂ) → ℂ}
    (hφℂ : AnalyticOnNhd ℂ φℂ (ball 0 (2 * R₁)))
    (hφ_eq : ∀ x ∈ ball (0 : Fin d → ℝ) (2 * R₁), φℂ (ofRealPi x) = φ x)
    (hφ1_bound : ∀ z ∈ ball (0 : Fin d → ℂ) (R₁ / 2), ‖fderiv ℂ φℂ z‖ ≤ M_1)
    {x : Fin d → ℝ} (hx_norm : ‖x‖ ≤ r) (hχ_mem : 0 ≤ smoothCutoff r x ∧ smoothCutoff r x ≤ 1)
    (hφ_mid : δ_mid ≤ (φ x).re) :
    0 < (φℂ (ofRealPi x -
      (Complex.I * (ε : ℂ) * (smoothCutoff r x : ℂ)) • ofRealPi (Q *ᵥ x))).re := by
  let z₀ := ofRealPi x
  let h := (-(Complex.I * (ε : ℂ) * (smoothCutoff r x : ℂ))) • ofRealPi (Q *ᵥ x)
  have hz₀_mem : z₀ ∈ ball (0 : Fin d → ℂ) (R₁ / 2) := by
    rw [mem_ball, dist_zero_right, norm_ofRealPi]; linarith
  have hnh : ‖h‖ ≤ ε * M_Q * r := by
    rw [norm_smul, norm_neg, Complex.norm_mul, Complex.norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hε_pos.le,
      Real.norm_of_nonneg hχ_mem.1, norm_ofRealPi]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hχ_mem.2 hε_pos.le)
      ((hQ_bound x).trans (mul_le_mul_of_nonneg_left hx_norm hMQ))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hz₁_mem : z₀ + h ∈ ball (0 : Fin d → ℂ) (R₁ / 2) := by
    rw [mem_ball, dist_zero_right]
    exact (norm_add_le z₀ h).trans_lt (by rw [norm_ofRealPi]; linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun z hz ↦ (hφℂ z (ball_subset_ball (by linarith) hz)).differentiableAt)
    hφ1_bound (convex_ball (0 : Fin d → ℂ) (R₁ / 2)) hz₀_mem hz₁_mem
  rw [add_sub_cancel_left] at hmvt
  have hre_diff : |(φℂ (z₀ + h)).re - (φ x).re| ≤ δ_mid / 2 := by
    rw [← hφ_eq x (by rw [mem_ball, dist_zero_right]; linarith), ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hmvt.trans
      ((mul_le_mul_of_nonneg_left hnh hM1).trans (by linarith)))
  simpa only [z₀, h, sub_eq_add_neg, neg_smul] using
    (half_pos hδ_pos).trans_le (by linarith [(abs_le.mp hre_diff).1] : δ_mid / 2 ≤ (φℂ (z₀ + h)).re)

private lemma tendsto_rpow_half_mul_exp_neg' {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(n : ℝ) * δ)) atTop (𝓝 0) := by
  have hscale := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (Tendsto.atTop_mul_const hδ tendsto_natCast_atTop_atTop)
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * Real.exp (-(n : ℝ) * δ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (δ ^ d)⁻¹ * (((n : ℝ) * δ) ^ d *
        Real.exp (-((n : ℝ) * δ)))) atTop (𝓝 0) := by simpa using hscale.const_mul (δ ^ d)⁻¹
    exact h1.congr fun n ↦ by rw [neg_mul]; field_simp [pow_ne_zero d hδ.ne']; ring
  refine squeeze_zero_norm' ?_ hpow
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_natCast n d ▸ Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr hn) (by linarith [Nat.cast_nonneg (α := ℝ) d]))) (Real.exp_pos _).le

private lemma deformed_deriv_and_hessian {d : ℕ} {φ : (Fin d → ℝ) → ℂ} {φℂ : (Fin d → ℂ) → ℂ}
    {R₁ r ε : ℝ} (hR₁ : 0 < R₁) (hr : 0 < r) (hφ_an : AnalyticAt ℝ φ 0)
    (hφℂ : AnalyticOnNhd ℂ φℂ (ball 0 (2 * R₁)))
    (hφ_eq : ∀ x ∈ ball (0 : Fin d → ℝ) (2 * R₁), φℂ (ofRealPi x) = φ x)
    (hφ0 : φ 0 = 0) (hdf0 : fderiv ℝ φ 0 = 0)
    {H : Matrix (Fin d) (Fin d) ℂ} (hH_symm : H.IsSymm)
    (hH_entry : ∀ j k : Fin d,
      H j k = fderiv ℝ (fun x ↦ fderiv ℝ φ x (Pi.single k 1)) 0 (Pi.single j 1))
    {Φ : ℝ × (Fin d → ℝ) → Fin d → ℂ} (hΦ_diff : Differentiable ℝ Φ)
    (hΦ_lin : ∀ x ∈ ball (0 : Fin d → ℝ) (r / 2),
      Φ (ε, x) = ofRealPi x -
        (Complex.I * (ε : ℂ)) • ofRealPi ((H.map Complex.im) *ᵥ x)) :
    let Q := H.map Complex.im; let Tε := 1 - (Complex.I * (ε : ℂ)) • Q.map Complex.ofReal
    Φ (ε, 0) = 0 ∧
    (Matrix.of fun b a : Fin d ↦ fderiv ℝ Φ (ε, 0) (0, Pi.single b 1) a) = Tε ∧
    φℂ (Φ (ε, 0)) = 0 ∧ fderiv ℝ (fun x ↦ φℂ (Φ (ε, x))) 0 = 0 ∧
    (∀ j k : Fin d, (Tε * H * Tε) j k =
      fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ φℂ (Φ (ε, y))) x (Pi.single k 1))
        0 (Pi.single j 1)) := by
  intro Q Tε
  let Q_clm := (Matrix.mulVecLin Q).toContinuousLinearMap
  let T_lin := ofRealPiCLM d - (Complex.I * (ε : ℂ)) • ((ofRealPiCLM d).comp Q_clm)
  have hT_lin_apply : ∀ x : Fin d → ℝ, T_lin x =
      ofRealPi x - (Complex.I * (ε : ℂ)) • ofRealPi (Q *ᵥ x) := fun x ↦ by
    simp only [T_lin, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, ofRealPiCLM_apply,
      Q_clm, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
  have hΦ0 : Φ (ε, 0) = 0 := by rw [hΦ_lin 0 (mem_ball_self (half_pos hr))]; simp
  have hΦ_nhds : (fun x ↦ Φ (ε, x)) =ᶠ[𝓝 0] T_lin := by
    filter_upwards [ball_mem_nhds 0 (half_pos hr)] with x hx; rw [hΦ_lin x hx, hT_lin_apply x]
  have hΦ_fd0 : fderiv ℝ Φ (ε, 0) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ) = T_lin := by
    have h1 : HasFDerivAt (fun x ↦ Φ (ε, x))
        ((fderiv ℝ Φ (ε, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))) 0 :=
      (hΦ_diff (ε, 0)).hasFDerivAt.comp 0
        ((hasFDerivAt_const ε (0 : Fin d → ℝ)).prodMk (hasFDerivAt_id 0))
    exact (h1.congr_of_eventuallyEq hΦ_nhds.symm).unique T_lin.hasFDerivAt
  have hQ_symm : Qᵀ = Q := Matrix.ext fun j k ↦
    congr_arg Complex.im (congr_fun (congr_fun hH_symm j) k)
  have hT_mat : (Matrix.of fun b a : Fin d ↦ fderiv ℝ Φ (ε, 0) (0, Pi.single b 1) a) = Tε := by
    ext b a
    have hev := congr_fun (congrArg (fun L : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) ↦ L (Pi.single b 1))
      hΦ_fd0) a
    have hqba : Q a b = Q b a := (congr_fun (congr_fun hQ_symm a) b).symm
    change (fderiv ℝ Φ (ε, 0) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)) (Pi.single b 1) a = Tε b a
    rw [hev, hT_lin_apply]
    simp [Tε, Matrix.one_apply, Pi.single_apply, eq_comm, hqba]
  have hcomp := fderiv_complex_ofRealPi (by positivity) hφℂ hφ_eq
  have hφℂ0 : φℂ 0 = 0 := by simpa [hφ0] using hφ_eq 0 (mem_ball_self (by positivity))
  have hdf_φℂ0 : fderiv ℂ φℂ 0 = 0 := by
    ext z; rw [← rePi_add_I_smul_imPi z]
    simp only [map_add, map_smul, zero_apply, smul_eq_mul]
    rw [← ofRealPi_zero, hcomp.1 0 (mem_ball_self (by positivity)),
      hcomp.1 0 (mem_ball_self (by positivity)), hdf0]; simp
  have hfd_psi : (fun x ↦ fderiv ℝ (fun y ↦ φℂ (Φ (ε, y))) x) =ᶠ[𝓝 0]
      fun x ↦ ((fderiv ℂ φℂ (T_lin x)).restrictScalars ℝ).comp T_lin := by
    have hT0_mem : (0 : Fin d → ℝ) ∈ T_lin ⁻¹' ball (0 : Fin d → ℂ) (2 * R₁) := by
      simp only [mem_preimage, map_zero, mem_ball, dist_self]; positivity
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)),
      (isOpen_ball.preimage T_lin.continuous).mem_nhds hT0_mem] with x hx1 hx2
    have hev_x : (fun y ↦ φℂ (Φ (ε, y))) =ᶠ[𝓝 x] fun y ↦ φℂ (T_lin y) := by
      filter_upwards [isOpen_ball.mem_nhds hx1] with y hy; rw [hΦ_lin y hy, hT_lin_apply y]
    exact ((((hφℂ (T_lin x) hx2).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x
      T_lin.hasFDerivAt).congr_of_eventuallyEq hev_x).fderiv
  refine ⟨hΦ0, hT_mat, by rw [hΦ0, hφℂ0], by rw [hfd_psi.eq_of_nhds]; simp [hdf_φℂ0], fun j k ↦ ?_⟩
  let wj := T_lin (Pi.single j 1); let wk := T_lin (Pi.single k 1)
  let ev : ((Fin d → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ wk
  have hd_ev : HasFDerivAt (fun x ↦ fderiv ℂ φℂ (T_lin x) wk)
      (((ev.comp (fderiv ℂ (fderiv ℂ φℂ) 0)).restrictScalars ℝ).comp T_lin) 0 := by
    have h1 : HasFDerivAt (ev ∘ fderiv ℂ φℂ) (ev.comp (fderiv ℂ (fderiv ℂ φℂ) 0)) (T_lin 0) := by
      rw [map_zero]; exact ev.hasFDerivAt.comp 0
        (hφℂ.fderiv 0 (mem_ball_self (by positivity))).differentiableAt.hasFDerivAt
    exact (h1.restrictScalars ℝ).comp 0 T_lin.hasFDerivAt
  have hev_k : (fun x ↦ fderiv ℝ (fun y ↦ φℂ (Φ (ε, y))) x (Pi.single k 1)) =ᶠ[𝓝 0]
      fun x ↦ fderiv ℂ φℂ (T_lin x) wk :=
    hfd_psi.mono fun x hx ↦ congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℂ ↦ L (Pi.single k 1)) hx
  have h2nd_eq : fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ φℂ (Φ (ε, y))) x (Pi.single k 1))
      0 (Pi.single j 1) = fderiv ℂ (fderiv ℂ φℂ) 0 wj wk := by
    simpa [ev, wj] using congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℂ ↦ L (Pi.single j 1))
      (hd_ev.congr_of_eventuallyEq hev_k).fderiv
  have hw_expand (idx : Fin d) :
      T_lin (Pi.single idx 1) = ∑ a : Fin d, Tε a idx • ofRealPi (Pi.single a 1) := by
    ext c; rw [hT_lin_apply]
    simp [Tε, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hT_symm (a : Fin d) : Tε a j = Tε j a := by
    simp only [Tε, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, eq_comm]; rw [show Q j a = Qᵀ a j from rfl, hQ_symm]
  have hwj_eq : wj = ∑ a : Fin d, Tε j a • ofRealPi (Pi.single a 1) := by
    rw [show wj = T_lin (Pi.single j 1) from rfl, hw_expand j]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hT_symm a]
  have hB (a b : Fin d) : fderiv ℂ (fderiv ℂ φℂ) 0 (ofRealPi (Pi.single a 1))
      (ofRealPi (Pi.single b 1)) = H a b := by
    rw [hcomp.2, hH_entry a b]
    let evb : ((Fin d → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Pi.single b 1)
    exact (evb.hasFDerivAt.comp 0 hφ_an.fderiv.differentiableAt.hasFDerivAt).fderiv.symm ▸ rfl
  rw [h2nd_eq, hwj_eq, show wk = ∑ b : Fin d, Tε b k • ofRealPi (Pi.single b 1) from
    hw_expand k]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hB, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma matrix_quad_and_op_bound {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℝ) :
    ∃ M_P > 0, ∃ M_Q > 0,
      (∀ w : Fin d → ℝ, w ⬝ᵥ (P *ᵥ w) ≤ M_P * ∑ j : Fin d, w j ^ 2) ∧
      (∀ x : Fin d → ℝ, ‖Q *ᵥ x‖ ≤ M_Q * ‖x‖) := by
  let M_P := max (∑ j : Fin d, ∑ k : Fin d, |P j k|) 1
  let M_Q := max (∑ j : Fin d, ∑ k : Fin d, |Q j k|) 1
  have hMP_pos : 0 < M_P := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMQ_pos : 0 < M_Q := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M_P, hMP_pos, M_Q, hMQ_pos, fun w ↦ ?_, fun x ↦ ?_⟩
  · have hP_sum : ∑ j : Fin d, ∑ k : Fin d, P j k * w j * w k ≤
        (∑ j : Fin d, ∑ k : Fin d, |P j k|) * ‖w‖ ^ 2 := by
      simp_rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      have hj : |w j| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w j
      have hk : |w k| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w k
      exact (le_abs_self _).trans <| by
        rw [abs_mul, abs_mul, mul_assoc]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul hj hk (abs_nonneg _) (norm_nonneg _))
          (abs_nonneg _)).trans_eq (by rw [sq])
    calc w ⬝ᵥ (P *ᵥ w) = ∑ j : Fin d, ∑ k : Fin d, P j k * w j * w k := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (∑ j : Fin d, ∑ k : Fin d, |P j k|) * ‖w‖ ^ 2 := hP_sum
      _ ≤ M_P * ∑ j : Fin d, w j ^ 2 :=
            mul_le_mul (le_max_left _ _) (norm_sq_le_sum_sq' w) (sq_nonneg _) hMP_pos.le
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hMQ_pos.le (norm_nonneg x))).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs]
    calc |(Q *ᵥ x) j| = |∑ k : Fin d, Q j k * x k| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ k : Fin d, |Q j k * x k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ k : Fin d, |Q j k|) * ‖x‖ := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x k) (abs_nonneg _)
      _ ≤ M_Q * ‖x‖ := mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun i _ ↦
          Finset.sum_nonneg fun k _ ↦ abs_nonneg (Q i k)) (Finset.mem_univ j)).trans
            (le_max_left _ _)) (norm_nonneg x)

private lemma laplace_tail_tendsto_zero {m : ℕ} {C Qr : Set (Fin (m + 1) → ℝ)} {r : ℝ}
    (hr_pos : 0 < r) (hC_compact : IsCompact C) {A φ : (Fin (m + 1) → ℝ) → ℂ}
    (hA_cont : ContinuousOn A C) (hφ_cont : ContinuousOn φ C)
    (hφ_pos : ∀ x ∈ C, x ≠ 0 → 0 < (φ x).re)
    (hQr_def : Qr = Set.pi Set.univ fun _ : Fin (m + 1) ↦ Set.Icc (-r) r) :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
      ∫ x in C \ Qr, A x * Complex.exp (-(n : ℂ) * φ x)) atTop (𝓝 0) := by
  rcases (C \ Qr).eq_empty_or_nonempty with h_emp | h_ne
  · simp [h_emp]
  · obtain ⟨MA₀, hMA₀⟩ := hC_compact.exists_bound_of_continuousOn hA_cont
    let M_A := max MA₀ 0
    let Qr_open : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun _ : Fin (m + 1) ↦ Set.Ioo (-r) r
    have hsub_tail : C \ Qr ⊆ C \ Qr_open := by
      rw [hQr_def]; exact Set.sdiff_subset_sdiff_right fun x hx j _ ↦
        ⟨(hx j (Set.mem_univ j)).1.le, (hx j (Set.mem_univ j)).2.le⟩
    obtain ⟨xmin, hxmin_mem, hxmin_min⟩ :=
      (hC_compact.diff (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)).exists_isMinOn
        (h_ne.mono hsub_tail) ((Complex.continuous_re.comp_continuousOn hφ_cont).mono
          Set.sdiff_subset)
    have hδ₀_pos : 0 < (φ xmin).re := hφ_pos xmin hxmin_mem.1 fun h0 ↦
      hxmin_mem.2 fun j _ ↦ by simp [h0, hr_pos]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ((tendsto_rpow_half_mul_exp_neg' hδ₀_pos (m + 1)).const_mul
        (M_A * volume.real (C \ Qr)) |>.trans (by simp)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    have hint_bound : ‖∫ x in C \ Qr, A x * Complex.exp (-(n : ℂ) * φ x)‖ ≤
        (M_A * Real.exp (-(n : ℝ) * (φ xmin).re)) * volume.real (C \ Qr) := by
      refine norm_setIntegral_le_of_norm_le_const
        ((measure_mono Set.sdiff_subset).trans_lt hC_compact.measure_lt_top) fun x hx ↦ ?_
      rw [norm_mul, Complex.norm_exp]
      refine mul_le_mul ((hMA₀ x hx.1).trans (le_max_left _ _)) (Real.exp_le_exp.mpr ?_)
        (Real.exp_pos _).le (le_max_right _ _)
      have hmin_x : (φ xmin).re ≤ (φ x).re := hxmin_min (hsub_tail hx)
      rw [show (-(n : ℂ) * φ x).re = -(n : ℝ) * (φ x).re by
        rw [show -(n : ℂ) = ((-(n : ℝ) : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact (mul_le_mul_of_nonneg_left hint_bound
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans_eq (by ring)

/-- Analytic multivariate Laplace asymptotic formula at $0 \in \mathbb{R}^d$: if $C$ is a compact
neighborhood of $0$, $A, \varphi$ are continuous on $C$ and real-analytic at $0$ with
$\varphi(0) = 0$, $D\varphi(0) = 0$, $\mathrm{Re}\,\varphi(x) > 0$ on $C \setminus \{0\}$, and
the complex Hessian $H_{j, k} = \partial_{x_j} \partial_{x_k} \varphi(0)$ is non-singular
($\det H \neq 0$, without requiring $\mathrm{Re}\,H$ to be positive definite), then
$\lim_{n \to \infty} n^{d / 2} \int_C A(x) e^{-n \varphi(x)} \, dx =
(2\pi)^{d / 2} A(0) / \mathrm{principalEigSqrtProd}(H)$. -/
theorem tendsto_laplace_of_analyticAt {d : ℕ} {C : Set (Fin d → ℝ)}
    (hC_compact : IsCompact C) (hC_nhds : C ∈ 𝓝 0)
    {A φ : (Fin d → ℝ) → ℂ} (hA_cont : ContinuousOn A C) (hφ_cont : ContinuousOn φ C)
    (hA_an : AnalyticAt ℝ A 0) (hφ_an : AnalyticAt ℝ φ 0)
    (hφ0 : φ 0 = 0) (hdf0 : fderiv ℝ φ 0 = 0)
    (hφ_pos : ∀ x ∈ C, x ≠ 0 → 0 < (φ x).re)
    {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_entry : ∀ j k : Fin d,
      H j k = fderiv ℝ (fun x ↦ fderiv ℝ φ x (Pi.single k 1)) 0 (Pi.single j 1))
    (hH_det : H.det ≠ 0) :
    Tendsto (fun n : ℕ ↦
      (((n : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * ∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x))
      atTop (𝓝 ((2 * Real.pi : ℂ) ^ ((d : ℝ) / 2 : ℂ) * A 0 / H.principalEigSqrtProd)) := by
  by_cases hd : d = 0
  · subst hd
    have hC_univ : C = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x 0 ▸ mem_of_mem_nhds hC_nhds
    have hE1 : H.principalEigSqrtProd = 1 := by
      have hr : H.charpoly.roots = 0 := Multiset.card_eq_zero.mp <|
        Nat.eq_zero_of_le_zero <| (Polynomial.card_roots' _).trans_eq (by simp)
      rw [principalEigSqrtProd_def, hr]; simp
    have hconst (n : ℕ) : (((n : ℝ) ^ (((0 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x) = A 0 := by
      rw [hC_univ, setIntegral_univ, Nat.cast_zero, zero_div, Real.rpow_zero, Complex.ofReal_one,
        one_mul, show (fun x : Fin 0 → ℝ ↦ A x * Complex.exp (-(n : ℂ) * φ x)) =
          fun _ ↦ A 0 * ∏ _ : Fin 0, (1 : ℂ) by ext x; rw [Subsingleton.elim x 0, hφ0]; simp,
        integral_const_mul, volume_pi,
        integral_fintype_prod_eq_prod (f := fun (_ : Fin 0) (_ : ℝ) ↦ (1 : ℂ))]; simp
    exact tendsto_const_nhds.congr fun n ↦ by
      rw [hconst n, show (2 * Real.pi : ℂ) ^ (((0 : ℕ) : ℝ) / 2 : ℂ) * A 0 /
        H.principalEigSqrtProd = A 0 by simp [hE1]]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  let u : (Fin (m + 1) → ℝ) → ℝ := fun x ↦ (φ x).re
  let v : (Fin (m + 1) → ℝ) → ℝ := fun x ↦ (φ x).im
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := H.map Complex.re
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := H.map Complex.im
  have hu_an : AnalyticAt ℝ u 0 := (Complex.reCLM.analyticAt _).comp hφ_an
  have hv_an : AnalyticAt ℝ v 0 := (Complex.imCLM.analyticAt _).comp hφ_an
  have hu0 : u 0 = 0 := by simp [u, hφ0]
  have hv0 : v 0 = 0 := by simp [v, hφ0]
  have hdu0 : fderiv ℝ u 0 = 0 :=
    (Complex.reCLM.hasFDerivAt.comp 0 hφ_an.differentiableAt.hasFDerivAt).fderiv.trans
      (by simp [hdf0])
  have hdv0 : fderiv ℝ v 0 = 0 :=
    (Complex.imCLM.hasFDerivAt.comp 0 hφ_an.differentiableAt.hasFDerivAt).fderiv.trans
      (by simp [hdf0])
  obtain ⟨hH_symm, hP_eq, hQ_eq⟩ := hessian_re_im_eq hφ_an hH_entry
  have hP_symm : Pᵀ = P :=
    Matrix.ext fun j k ↦ congr_arg Complex.re (congr_fun (congr_fun hH_symm j) k)
  have hQ_symm : Qᵀ = Q :=
    Matrix.ext fun j k ↦ congr_arg Complex.im (congr_fun (congr_fun hH_symm j) k)
  have hP_psd : P.PosSemidef := hessian_re_posSemidef_of_local_min hC_nhds hu_an hu0 hdu0
    hφ_pos (Matrix.isHermitian_iff_isSymm.mpr hP_symm) hP_eq
  obtain ⟨c₀, hc₀_pos, hlow_PQ⟩ := posDef_lower_quad (add_sq_imag_posDef hH_det hP_psd)
  have hlow (y : Fin (m + 1) → ℝ) : c₀ * ∑ j : Fin (m + 1), y j ^ 2 ≤
      y ⬝ᵥ (P *ᵥ y) + ∑ j : Fin (m + 1), (Q *ᵥ y) j ^ 2 := by
    have hQ_dot : y ⬝ᵥ ((Qᵀ * Q) *ᵥ y) = ∑ j : Fin (m + 1), (Q *ᵥ y) j ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose]; simp [dotProduct, sq]
    simpa [P, Q, Matrix.add_mulVec, dotProduct_add, hQ_dot] using hlow_PQ y
  obtain ⟨M_P, hMP_pos, M_Q, hMQ_pos, hMP_bound, hQ_bound⟩ := matrix_quad_and_op_bound P Q
  obtain ⟨R_A, Aℂ, hRA_pos, hAℂ_an, hAℂ_eq⟩ :=
    PaperLib.Analysis.Analytic.exists_complexification_of_analyticAt hA_an
  obtain ⟨R_u, uℂ, hRu_pos, huℂ_an, huℂ_eq⟩ :=
    PaperLib.Analysis.Analytic.exists_complexification_of_analyticAt
      ((Complex.ofRealCLM.analyticAt _).comp hu_an)
  obtain ⟨R_v, vℂ, hRv_pos, hvℂ_an, hvℂ_eq⟩ :=
    PaperLib.Analysis.Analytic.exists_complexification_of_analyticAt
      ((Complex.ofRealCLM.analyticAt _).comp hv_an)
  let R₁ : ℝ := min R_A (min R_u R_v) / 2
  have hR₁_pos : 0 < R₁ := half_pos (lt_min hRA_pos (lt_min hRu_pos hRv_pos))
  have h2R₁ : 2 * R₁ = min R_A (min R_u R_v) := by dsimp [R₁]; ring
  have h2R₁_A : 2 * R₁ ≤ R_A := h2R₁ ▸ min_le_left _ _
  have h2R₁_u : 2 * R₁ ≤ R_u := h2R₁ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have h2R₁_v : 2 * R₁ ≤ R_v := h2R₁ ▸ (min_le_right _ _).trans (min_le_right _ _)
  have huℂ_an' : AnalyticOnNhd ℂ uℂ (ball 0 (2 * R₁)) :=
    huℂ_an.mono (by simpa [ofRealPi_zero] using ball_subset_ball h2R₁_u)
  have hvℂ_an' : AnalyticOnNhd ℂ vℂ (ball 0 (2 * R₁)) :=
    hvℂ_an.mono (by simpa [ofRealPi_zero] using ball_subset_ball h2R₁_v)
  have hAℂ_an' : AnalyticOnNhd ℂ Aℂ (ball 0 (2 * R₁)) :=
    hAℂ_an.mono (by simpa [ofRealPi_zero] using ball_subset_ball h2R₁_A)
  let φℂ : (Fin (m + 1) → ℂ) → ℂ := fun z ↦ uℂ z + Complex.I * vℂ z
  have hφℂ_an : AnalyticOnNhd ℂ φℂ (ball 0 (2 * R₁)) :=
    huℂ_an'.add (analyticOnNhd_const.mul hvℂ_an')
  have hu_eq' : ∀ x ∈ ball (0 : Fin (m + 1) → ℝ) (2 * R₁), uℂ (ofRealPi x) = (u x : ℂ) :=
    fun x hx ↦ huℂ_eq x (ball_subset_ball h2R₁_u hx)
  have hv_eq' : ∀ x ∈ ball (0 : Fin (m + 1) → ℝ) (2 * R₁), vℂ (ofRealPi x) = (v x : ℂ) :=
    fun x hx ↦ hvℂ_eq x (ball_subset_ball h2R₁_v hx)
  have hA_eq' : ∀ x ∈ ball (0 : Fin (m + 1) → ℝ) (2 * R₁), Aℂ (ofRealPi x) = A x :=
    fun x hx ↦ hAℂ_eq x (ball_subset_ball h2R₁_A hx)
  have hφ_eq' : ∀ x ∈ ball (0 : Fin (m + 1) → ℝ) (2 * R₁), φℂ (ofRealPi x) = φ x :=
    fun x hx ↦ by
      simp only [φℂ, hu_eq' x hx, hv_eq' x hx, u, v]; rw [mul_comm Complex.I, Complex.re_add_im]
  obtain ⟨M_u3, hMu3_pos, hu_tay, -⟩ :=
    taylor_bounds_on_ball hR₁_pos huℂ_an' hu_eq' hu0 hdu0 hP_symm hP_eq
  obtain ⟨M_v2, hMv2_pos, -, hv_tay⟩ :=
    taylor_bounds_on_ball hR₁_pos hvℂ_an' hv_eq' hv0 hdv0 hQ_symm hQ_eq
  have hcb_sub : closedBall (0 : Fin (m + 1) → ℂ) (R₁ / 2) ⊆ ball 0 (2 * R₁) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨M_1, hM1_pos, hφ1_bound⟩ :=
    exists_ball_bound_pos (hφℂ_an.fderiv.continuousOn.mono hcb_sub)
  obtain ⟨M_u2, hMu2_pos, hu2_bound⟩ :=
    exists_ball_bound_pos (huℂ_an'.fderiv.fderiv.continuousOn.mono hcb_sub)
  obtain ⟨M_v2C, hMv2C_pos, hv2_bound⟩ :=
    exists_ball_bound_pos (hvℂ_an'.fderiv.fderiv.continuousOn.mono hcb_sub)
  obtain ⟨r_C, hrC_pos, hrC_sub⟩ := Metric.mem_nhds_iff.mp hC_nhds
  let r : ℝ := min (r_C / 2) (min (R₁ / 8) (min (c₀ / (8 * M_u3)) (Real.sqrt (c₀ / 8) / M_v2)))
  have hr_pos : 0 < r := lt_min (half_pos hrC_pos) (lt_min (by positivity)
    (lt_min (by positivity) (div_pos (Real.sqrt_pos.mpr (by positivity)) hMv2_pos)))
  have hr_rC : r < r_C := (min_le_left _ _).trans_lt (half_lt_self hrC_pos)
  have hr_R₁ : r < R₁ / 4 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hr_u3 : 8 * M_u3 * r ≤ c₀ := by
    have h : r ≤ c₀ / (8 * M_u3) := (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    linarith [(le_div_iff₀ (by positivity : 0 < 8 * M_u3)).mp h]
  have hr_v2 : M_v2 ^ 2 * r ^ 2 ≤ c₀ / 8 := by
    have h : r ≤ Real.sqrt (c₀ / 8) / M_v2 := (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    have hsq := pow_le_pow_left₀ (mul_nonneg hr_pos.le hMv2_pos.le) ((le_div_iff₀ hMv2_pos).mp h) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith
  let Qr : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun _ : Fin (m + 1) ↦ Set.Icc (-r) r
  have hQr_compact : IsCompact Qr := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hQr_nhds : Qr ∈ 𝓝 (0 : Fin (m + 1) → ℝ) :=
    Filter.mem_of_superset (ball_mem_nhds 0 hr_pos) fun x hx j _ ↦ by
      have hj : |x j| < r := by simpa [Real.norm_eq_abs, dist_zero_right] using
        (norm_le_pi_norm x j).trans_lt (by simpa [dist_zero_right] using hx)
      exact ⟨by linarith [(abs_lt.mp hj).1], (abs_lt.mp hj).2.le⟩
  have hQr_norm (x : Fin (m + 1) → ℝ) (hx : x ∈ Qr) : ‖x‖ ≤ r :=
    (pi_norm_le_iff_of_nonneg hr_pos.le).mpr fun j ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact hx j (Set.mem_univ j)
  have hQr_sub_C : Qr ⊆ C := fun x hx ↦ hrC_sub <| by
    rw [mem_ball, dist_zero_right]; exact (hQr_norm x hx).trans_lt hr_rC
  have hu_nn (x : Fin (m + 1) → ℝ) (hx : ∀ j : Fin (m + 1), |x j| ≤ r / 2) : 0 ≤ u x := by
    have hx_Qr : x ∈ Qr := fun j _ ↦ ⟨by linarith [(abs_le.mp (hx j)).1, hr_pos],
      (abs_le.mp (hx j)).2.trans (half_le_self hr_pos.le)⟩
    by_cases hx0 : x = 0; · simp [hx0, hu0]
    · exact (hφ_pos x (hQr_sub_C hx_Qr) hx0).le
  let K_mid : Set (Fin (m + 1) → ℝ) :=
    Qr \ Set.pi Set.univ fun _ : Fin (m + 1) ↦ Set.Ioo (-(r / 2)) (r / 2)
  have hK_mid_ne : K_mid.Nonempty := ⟨fun _ ↦ r, ⟨fun _ _ ↦ ⟨by linarith, le_rfl⟩,
    fun h ↦ by have := (h 0 (Set.mem_univ 0)).2; linarith⟩⟩
  obtain ⟨x_mid, hx_mid_mem, hx_mid_min⟩ :=
    (hQr_compact.diff (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)).exists_isMinOn
      hK_mid_ne ((Complex.continuous_re.comp_continuousOn hφ_cont).mono
        (Set.sdiff_subset.trans hQr_sub_C))
  let δ_mid : ℝ := u x_mid
  have hδ_mid_pos : 0 < δ_mid := hφ_pos x_mid (hQr_sub_C hx_mid_mem.1) fun h0 ↦
    hx_mid_mem.2 fun j _ ↦ by simp [h0, half_pos hr_pos]
  let ε : ℝ := min 1 (min (1 / M_P) (min (1 / (4 * (M_u2 + M_v2C)))
    (min (δ_mid / (2 * M_1 * M_Q * r)) (R₁ / (8 * M_Q * r)))))
  have hε_pos : 0 < ε := lt_min zero_lt_one (lt_min (one_div_pos.mpr hMP_pos)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_MP : ε * M_P ≤ 1 :=
    (le_div_iff₀ hMP_pos).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hε_C : ε * (M_u2 + M_v2C) ≤ 1 / 4 := by
    have h : ε ≤ 1 / (4 * (M_u2 + M_v2C)) := (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    linarith [(le_div_iff₀ (by positivity : 0 < 4 * (M_u2 + M_v2C))).mp h]
  have hε_δ : M_1 * ε * M_Q * r ≤ δ_mid / 2 := by
    have h : ε ≤ δ_mid / (2 * M_1 * M_Q * r) := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * M_1 * M_Q * r)).mp h]
  have hε_Q : ε * M_Q * r < R₁ / 4 := by
    have h : ε ≤ R₁ / (8 * M_Q * r) := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith [(le_div_iff₀ (by positivity : 0 < 8 * M_Q * r)).mp h]
  let Φ : ℝ × (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℂ) := fun p ↦ ofRealPi p.2 -
    (Complex.I * (p.1 : ℂ) * (smoothCutoff r p.2 : ℂ)) • ofRealPi (Q *ᵥ p.2)
  have hχ := smoothCutoff_props (d := m + 1) hr_pos
  let Q_clm : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
    (Matrix.mulVecLin Q).toContinuousLinearMap
  have hΦ_cd3 : ContDiff ℝ 3 Φ := by
    rw [show Φ = fun p : ℝ × (Fin (m + 1) → ℝ) ↦ ofRealPiCLM (m + 1) p.2 -
      (Complex.I * (p.1 : ℂ) * (smoothCutoff r p.2 : ℂ)) • ofRealPiCLM (m + 1) (Q_clm p.2) from by
        ext p j; simp [Φ, ofRealPiCLM_apply, Q_clm]]
    exact ((ofRealPiCLM (m + 1)).contDiff.comp contDiff_snd).sub
      (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).mul
        (Complex.ofRealCLM.contDiff.comp (hχ.1.comp contDiff_snd))).smul
        ((ofRealPiCLM (m + 1)).contDiff.comp (Q_clm.contDiff.comp contDiff_snd)))
  have hΦ_cd2 : ContDiff ℝ 2 Φ := hΦ_cd3.of_le (by norm_num)
  have hΦ_diff : Differentiable ℝ Φ := hΦ_cd2.differentiable (by norm_num)
  have hΦ_mem : ∀ t ∈ Set.Icc (0 : ℝ) ε, ∀ x ∈ Qr,
      Φ (t, x) ∈ ball (0 : Fin (m + 1) → ℂ) (R₁ / 2) := fun t ht x hx ↦ by
    rw [mem_ball, dist_zero_right]
    have h2 : ‖(-(Complex.I * (t : ℂ) * (smoothCutoff r x : ℂ))) • ofRealPi (Q *ᵥ x)‖ ≤
        ε * M_Q * r := by
      rw [norm_smul, norm_neg, Complex.norm_mul, Complex.norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.1,
        Real.norm_of_nonneg (hχ.2.1 x).1, norm_ofRealPi]
      exact (mul_le_mul (mul_le_mul ht.2 (hχ.2.1 x).2 (hχ.2.1 x).1 hε_pos.le)
        ((hQ_bound x).trans (mul_le_mul_of_nonneg_left (hQr_norm x hx) hMQ_pos.le))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    rw [show Φ (t, x) = ofRealPi x + (-(Complex.I * (t : ℂ) *
      (smoothCutoff r x : ℂ))) • ofRealPi (Q *ᵥ x) from by simp [Φ, sub_eq_add_neg]]
    exact (norm_add_le _ _).trans_lt (by rw [norm_ofRealPi]; linarith [hQr_norm x hx])
  have hΦ_bdry : ∀ t ∈ Set.Icc (0 : ℝ) ε, ∀ x ∈ Qr, ∀ b : Fin (m + 1),
      (x b = -r ∨ x b = r) → fderiv ℝ Φ (t, x) (1, 0) = 0 := fun t _ x _ b hxb ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ Φ (s, x)) (fderiv ℝ Φ (t, x) (1, 0)) t := by
      simpa [Function.comp_def] using ((hΦ_diff (t, x)).hasFDerivAt.comp t
        ((hasDerivAt_id t).hasFDerivAt.prodMk
          (hasDerivAt_const t x).hasFDerivAt)).hasDerivAt
    exact (hd1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      ext j; simp [Φ, hχ.2.2.2 x b hxb])).unique (hasDerivAt_const t (ofRealPi x))
  have hU_sub : ball (0 : Fin (m + 1) → ℂ) (R₁ / 2) ⊆ ball 0 (2 * R₁) :=
    ball_subset_ball (by linarith)
  have hdeform (n : ℕ) : ∫ x in Qr, (Aℂ (Φ (ε, x)) *
        (Matrix.of fun b a : Fin (m + 1) ↦ fderiv ℝ Φ (ε, x) (0, Pi.single b 1) a).det) *
        Complex.exp (-(n : ℂ) * φℂ (Φ (ε, x))) =
      ∫ x in Qr, A x * Complex.exp (-(n : ℂ) * φ x) := by
    let Fn : (Fin (m + 1) → ℂ) → ℂ := fun z ↦ Aℂ z * Complex.exp (-(n : ℂ) * φℂ z)
    have hFn_an : AnalyticOnNhd ℂ Fn (ball 0 (R₁ / 2)) :=
      (hAℂ_an'.mono hU_sub).mul ((analyticOnNhd_const.mul (hφℂ_an.mono hU_sub)).cexp)
    have hstokes := Complex.integral_cube_contour_deform_eq (U := ball 0 (R₁ / 2)) isOpen_ball
      hFn_an hΦ_cd2 hε_pos.le hr_pos.le hΦ_mem (fun x ↦ by simp [Φ]) hΦ_bdry
    rw [show (fun x : Fin (m + 1) → ℝ ↦ (Aℂ (Φ (ε, x)) *
          (Matrix.of fun b a : Fin (m + 1) ↦ fderiv ℝ Φ (ε, x) (0, Pi.single b 1) a).det) *
          Complex.exp (-(n : ℂ) * φℂ (Φ (ε, x)))) =
        fun x ↦ Fn (Φ (ε, x)) *
          (Matrix.of fun b a : Fin (m + 1) ↦ fderiv ℝ Φ (ε, x) (0, Pi.single b 1) a).det from
        funext fun x ↦ by dsimp only [Fn]; ring]
    dsimp only [Qr]; rw [hstokes]
    refine setIntegral_congr_fun hQr_compact.isClosed.measurableSet fun x hx ↦ ?_
    have hx2 : x ∈ ball (0 : Fin (m + 1) → ℝ) (2 * R₁) := by
      rw [mem_ball, dist_zero_right]; exact (hQr_norm x hx).trans_lt (by linarith)
    simp only [Fn, hA_eq' x hx2, hφ_eq' x hx2]
  let T : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    fun s ↦ 1 - (Complex.I * (s : ℂ)) • Q.map Complex.ofReal
  have hT_props :=
    deformed_hessian_posDef hH_symm hP_psd hc₀_pos hMP_pos hε_le_one hε_MP hlow hMP_bound
  have hT_cont : Continuous T := continuous_pi fun j ↦ continuous_pi fun k ↦ by
    simp only [T, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.sub
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  let Tε := T ε; let H_ψ := Tε * H * Tε
  have hHψ_symm : H_ψ.IsSymm := (hT_props.1 ε).2
  have hHψ_posDef : (H_ψ.map Complex.re).PosDef := hT_props.2.2 ε ⟨hε_pos, le_refl ε⟩
  have hE_div : H_ψ.principalEigSqrtProd / Tε.det = H.principalEigSqrtProd :=
    principalEigSqrtProd_deformed_div_det hH_det hε_pos T (by simp [T]) hT_cont
      (fun s ↦ (hT_props.1 s).2) hT_props.2.1 hT_props.2.2
  let Atilde : (Fin (m + 1) → ℝ) → ℂ := fun x ↦ Aℂ (Φ (ε, x)) *
    (Matrix.of fun b a : Fin (m + 1) ↦ fderiv ℝ Φ (ε, x) (0, Pi.single b 1) a).det
  let ψ : (Fin (m + 1) → ℝ) → ℂ := fun x ↦ φℂ (Φ (ε, x))
  have hΦ_lin : ∀ x ∈ ball (0 : Fin (m + 1) → ℝ) (r / 2), Φ (ε, x) =
      ofRealPi x - (Complex.I * (ε : ℂ)) • ofRealPi (Q *ᵥ x) := fun x hx ↦ by
    simp [Φ, hχ.2.2.1 x fun j ↦ (Real.norm_eq_abs _ ▸ norm_le_pi_norm x j).trans
      (mem_ball_zero_iff.mp hx).le]
  have hderivs := deformed_deriv_and_hessian hR₁_pos hr_pos hφ_an hφℂ_an hφ_eq' hφ0 hdf0 hH_symm
    hH_entry hΦ_diff hΦ_lin
  have hΦε_cont : Continuous (fun x ↦ Φ (ε, x)) :=
    hΦ_cd2.continuous.comp (continuous_const.prodMk continuous_id)
  have hAtilde_cont : ContinuousOn Atilde Qr :=
    ((hAℂ_an'.continuousOn.mono hU_sub).comp hΦε_cont.continuousOn
      fun x hx ↦ hΦ_mem ε ⟨hε_pos.le, le_refl ε⟩ x hx).mul <| Continuous.continuousOn <| by
      simp_rw [Matrix.det_apply]
      refine continuous_finsetSum _ fun σ _ ↦ continuous_const.smul <|
        continuous_finsetProd _ fun b _ ↦ (continuous_apply b).comp
          (((ContinuousLinearMap.apply ℝ (Fin (m + 1) → ℂ) (0, Pi.single (σ b) 1)).continuous).comp
            (((hΦ_cd2.fderiv_right (m := 1) (by norm_num)).continuous).comp
              ((continuous_const (y := ε)).prodMk continuous_id)))
  have hψ_cont : ContinuousOn ψ Qr :=
    (hφℂ_an.continuousOn.mono hU_sub).comp hΦε_cont.continuousOn
      fun x hx ↦ hΦ_mem ε ⟨hε_pos.le, le_refl ε⟩ x hx
  have hψ_cd3 : ContDiffAt ℝ 3 ψ 0 := by
    have hφℂ_cd3 : ContDiffAt ℝ 3 φℂ (Φ (ε, 0)) := by
      rw [hderivs.1]
      exact ((hφℂ_an 0 (mem_ball_self (by positivity))).contDiffAt (n := 3)).restrict_scalars ℝ
    exact hφℂ_cd3.comp 0 ((hΦ_cd3.comp (contDiff_const.prodMk contDiff_id)).contDiffAt)
  have hψ_pos : ∀ x ∈ Qr, x ≠ 0 → 0 < (ψ x).re := fun x hx hx_ne ↦ by
    by_cases hbox : ∀ j : Fin (m + 1), |x j| ≤ r / 2
    · simpa [ψ, φℂ, Φ, hχ.2.2.1 x hbox] using deformed_re_pos_inner hP_psd hc₀_pos hMQ_pos.le
        hMu3_pos.le hMu2_pos.le hMv2C_pos.le hr_pos hr_R₁ hr_u3 hr_v2 hε_pos hε_le_one hε_C
        hε_Q hQ_bound hlow huℂ_an' hvℂ_an' hu_eq' hv_eq' hu_nn hu_tay hv_tay hu2_bound hv2_bound
        hbox hx_ne
    · push Not at hbox; obtain ⟨j₀, hj₀⟩ := hbox
      exact deformed_re_pos_outer hMQ_pos.le hM1_pos.le hr_pos hr_R₁ hε_pos hε_Q hε_δ
        hδ_mid_pos hQ_bound hφℂ_an hφ_eq' hφ1_bound (hQr_norm x hx) (hχ.2.1 x)
        (hx_mid_min ⟨hx, fun h_oo ↦ by have := abs_lt.mpr (h_oo j₀ (Set.mem_univ j₀)); linarith⟩)
  have hQr_lim : Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
      ∫ x in Qr, A x * Complex.exp (-(n : ℂ) * φ x)) atTop
      (𝓝 ((2 * Real.pi : ℂ) ^ (((m + 1 : ℕ) : ℝ) / 2 : ℂ) * A 0 / H.principalEigSqrtProd)) := by
    have hlap := tendsto_laplace_of_contDiffAt_three_re_posDef hQr_compact hQr_nhds hAtilde_cont
      hψ_cont hψ_cd3 hderivs.2.2.1 hderivs.2.2.2.1 hψ_pos (fun j k ↦ hderivs.2.2.2.2 j k)
      hHψ_posDef
    have hTε_det_ne : Tε.det ≠ 0 := fun h0 ↦
      (complexGaussianIntegral_ne_zero_of_re_posDef hHψ_symm hHψ_posDef).2
        (by simp [H_ψ, Matrix.det_mul, h0])
    have hlim_eq : H_ψ.complexGaussianIntegral * Atilde 0 =
        (2 * Real.pi : ℂ) ^ (((m + 1 : ℕ) : ℝ) / 2 : ℂ) * A 0 / H.principalEigSqrtProd := by
      rw [complexGaussianIntegral_eq_div_principalEigSqrtProd hHψ_symm hHψ_posDef,
        show Atilde 0 = A 0 * Tε.det by simp [Atilde, hderivs.1, hderivs.2.1,
          ← ofRealPi_zero, hA_eq' 0 (mem_ball_self (by positivity)), Tε, T, Q], ← hE_div]
      have h1 : H_ψ.principalEigSqrtProd ≠ 0 := principalEigSqrtProd_ne_zero
        (complexGaussianIntegral_ne_zero_of_re_posDef hHψ_symm hHψ_posDef).2
      have h2 : H.principalEigSqrtProd ≠ 0 := principalEigSqrtProd_ne_zero hH_det
      field_simp [hTε_det_ne, h1, h2]
    rw [hlim_eq] at hlap; exact hlap.congr fun n ↦ by rw [← hdeform n]
  have hInt_C (n : ℕ) : IntegrableOn (fun x ↦ A x * Complex.exp (-(n : ℂ) * φ x)) C :=
    (hA_cont.mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hφ_cont))).integrableOn_compact hC_compact
  have hsplit (n : ℕ) : (∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x)) =
      (∫ x in Qr, A x * Complex.exp (-(n : ℂ) * φ x)) +
        (∫ x in C \ Qr, A x * Complex.exp (-(n : ℂ) * φ x)) := by
    conv_lhs => rw [← Set.union_sdiff_cancel hQr_sub_C]
    exact setIntegral_union Set.disjoint_sdiff_right
      (hC_compact.isClosed.measurableSet.diff hQr_compact.isClosed.measurableSet)
      ((hInt_C n).mono_set hQr_sub_C) ((hInt_C n).mono_set Set.sdiff_subset)
  simpa only [add_zero] using
    (hQr_lim.add (laplace_tail_tendsto_zero hr_pos hC_compact hA_cont hφ_cont hφ_pos rfl)).congr
      fun n ↦ by rw [← mul_add, ← hsplit n]

/-- Shifted-phase analytic multivariate Laplace asymptotic formula at $0 \in \mathbb{R}^d$,
removing the normalization $\varphi(0) = 0$ by factoring $e^{-n \varphi(0)}$. -/
theorem tendsto_laplace_of_analyticAt_shift {d : ℕ} {C : Set (Fin d → ℝ)}
    (hC_compact : IsCompact C) (hC_nhds : C ∈ 𝓝 0)
    {A φ : (Fin d → ℝ) → ℂ} (hA_cont : ContinuousOn A C) (hφ_cont : ContinuousOn φ C)
    (hA_an : AnalyticAt ℝ A 0) (hφ_an : AnalyticAt ℝ φ 0)
    (hdf0 : fderiv ℝ φ 0 = 0)
    (hφ_pos : ∀ x ∈ C, x ≠ 0 → (φ 0).re < (φ x).re)
    {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_entry : ∀ j k : Fin d,
      H j k = fderiv ℝ (fun x ↦ fderiv ℝ φ x (Pi.single k 1)) 0 (Pi.single j 1))
    (hH_det : H.det ≠ 0) :
    Tendsto (fun n : ℕ ↦
      (((n : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp ((n : ℂ) * φ 0) *
        ∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x))
      atTop (𝓝 ((2 * Real.pi : ℂ) ^ ((d : ℝ) / 2 : ℂ) * A 0 / H.principalEigSqrtProd)) := by
  let φ₀ : (Fin d → ℝ) → ℂ := fun x ↦ φ x - φ 0
  have hφ₀_fd (x : Fin d → ℝ) : fderiv ℝ φ₀ x = fderiv ℝ φ x := by
    by_cases hd : DifferentiableAt ℝ φ x
    · exact (hd.hasFDerivAt.sub_const (φ 0)).fderiv
    · rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt
        fun h ↦ hd (by simpa [φ₀] using h.add (differentiableAt_const (φ 0)))]
  have hlap := tendsto_laplace_of_analyticAt hC_compact hC_nhds hA_cont (φ := φ₀)
    (hφ_cont.sub continuousOn_const) hA_an (hφ_an.sub analyticAt_const) (sub_self _)
    (by rw [hφ₀_fd, hdf0]) (fun x hx hx0 ↦ by simpa [φ₀, sub_pos] using hφ_pos x hx hx0)
    (fun j k ↦ by simp only [hφ₀_fd]; exact hH_entry j k) hH_det
  refine hlap.congr fun n ↦ ?_
  rw [mul_assoc]; congr 1; rw [← integral_const_mul]
  refine setIntegral_congr_fun hC_compact.isClosed.measurableSet fun x _ ↦ ?_
  rw [mul_left_comm, ← Complex.exp_add]; congr 2; dsimp only [φ₀]; ring

/-- Analytic multivariate Laplace asymptotic formula at an arbitrary interior critical point
$x_0 \in \mathbb{R}^d$. -/
theorem tendsto_laplace_of_analyticAt_at_point {d : ℕ} {x₀ : Fin d → ℝ} {C : Set (Fin d → ℝ)}
    (hC_compact : IsCompact C) (hC_nhds : C ∈ 𝓝 x₀)
    {A φ : (Fin d → ℝ) → ℂ} (hA_cont : ContinuousOn A C) (hφ_cont : ContinuousOn φ C)
    (hA_an : AnalyticAt ℝ A x₀) (hφ_an : AnalyticAt ℝ φ x₀)
    (hdf0 : fderiv ℝ φ x₀ = 0)
    (hφ_pos : ∀ x ∈ C, x ≠ x₀ → (φ x₀).re < (φ x).re)
    {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_entry : ∀ j k : Fin d,
      H j k = fderiv ℝ (fun x ↦ fderiv ℝ φ x (Pi.single k 1)) x₀ (Pi.single j 1))
    (hH_det : H.det ≠ 0) :
    Tendsto (fun n : ℕ ↦
      (((n : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp ((n : ℂ) * φ x₀) *
        ∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x))
      atTop (𝓝 ((2 * Real.pi : ℂ) ^ ((d : ℝ) / 2 : ℂ) * A x₀ / H.principalEigSqrtProd)) := by
  let tr : (Fin d → ℝ) → (Fin d → ℝ) := fun y ↦ x₀ + y
  let C₀ : Set (Fin d → ℝ) := tr ⁻¹' C
  have htr_cont : Continuous tr := continuous_const.add continuous_id
  have htr_an : AnalyticAt ℝ tr 0 := analyticAt_const.add analyticAt_id
  have hC₀_compact : IsCompact C₀ := (Homeomorph.addLeft x₀).isCompact_preimage.mpr hC_compact
  have hlap := tendsto_laplace_of_analyticAt_shift (C := C₀) hC₀_compact
    (htr_cont.continuousAt.preimage_mem_nhds (by simpa [tr] using hC_nhds))
    (A := fun y ↦ A (x₀ + y)) (φ := fun y ↦ φ (x₀ + y))
    (hA_cont.comp htr_cont.continuousOn fun _ hy ↦ hy)
    (hφ_cont.comp htr_cont.continuousOn fun _ hy ↦ hy)
    (hA_an.comp_of_eq htr_an (by simp)) (hφ_an.comp_of_eq htr_an (by simp))
    (by rw [fderiv_comp_add_left x₀, add_zero, hdf0])
    (fun y hy hy0 ↦ by
      simpa using hφ_pos (x₀ + y) hy fun h ↦ hy0 (by simpa using congrArg (· - x₀) h))
    (fun j k ↦ by
      simp_rw [fderiv_comp_add_left x₀]
      rw [fderiv_comp_add_left (f := fun z ↦ fderiv ℝ φ z (Pi.single k 1)) x₀, add_zero]
      exact hH_entry j k) hH_det
  simp only [add_zero] at hlap
  refine hlap.congr fun n ↦ ?_; congr 1
  let g (x : Fin d → ℝ) : ℂ := A x * Complex.exp (-(n : ℂ) * φ x)
  have hC_meas : MeasurableSet C := hC_compact.isClosed.measurableSet
  rw [← integral_indicator (htr_cont.measurable hC_meas), ← integral_indicator hC_meas]
  change (∫ y, C₀.indicator (fun y ↦ g (x₀ + y)) y) = ∫ x, C.indicator g x
  rw [show (fun y ↦ C₀.indicator (fun z ↦ g (x₀ + z)) y) = fun y ↦ C.indicator g (x₀ + y) from
    funext fun y ↦ by by_cases hy : x₀ + y ∈ C <;> simp [C₀, tr, hy]]
  exact integral_add_left_eq_self (C.indicator g) x₀

/-- One-dimensional imaginary-Hessian quartic-stabilized Laplace benchmark on
$[-1, 1]^1 \subseteq \mathbb{R}^1$: for $\varphi(x) = \frac{i}{2} x_0^2 + x_0^4$ (whose Hessian
$H = [i]$ satisfies $\mathrm{Re}\,H = 0$ and $\det H = i \neq 0$),
$\lim_{n \to \infty} \sqrt{n} \int_{[-1, 1]^1} \exp\bigl(-n (\frac{i}{2} x_0^2 + x_0^4)\bigr) \, dx
= \sqrt{\pi} (1 - i)$. -/
theorem tendsto_laplace_imaginary_hessian_benchmark_dim_one :
    Tendsto (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      ∫ x in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1),
        Complex.exp (-(n : ℂ) * ((Complex.I / 2 : ℂ) * (x 0 : ℂ) ^ 2 + (x 0 : ℂ) ^ 4)))
      atTop (𝓝 (((Real.sqrt Real.pi : ℝ) : ℂ) * (1 - Complex.I))) := by
  let C : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1
  have hC_nhds : C ∈ 𝓝 (0 : Fin 1 → ℝ) :=
    Filter.mem_of_superset (ball_mem_nhds 0 zero_lt_one) fun x hx i _ ↦ by
      have hi : |x i| < 1 := by simpa [Real.norm_eq_abs, dist_zero_right] using
        (norm_le_pi_norm x i).trans_lt (by simpa [dist_zero_right] using hx)
      exact ⟨by linarith [(abs_lt.mp hi).1], (abs_lt.mp hi).2.le⟩
  let φ : (Fin 1 → ℝ) → ℂ := fun x ↦ (Complex.I / 2 : ℂ) * (x 0 : ℂ) ^ 2 + (x 0 : ℂ) ^ 4
  let p₀ : (Fin 1 → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
  have hφ_an : AnalyticAt ℝ φ 0 :=
    (analyticAt_const.mul ((p₀.analyticAt 0).pow 2)).add ((p₀.analyticAt 0).pow 4)
  have hφ_fd (x : Fin 1 → ℝ) :
      HasFDerivAt φ ((Complex.I * (x 0 : ℂ) + 4 * (x 0 : ℂ) ^ 3) • p₀) x :=
    (((p₀.hasFDerivAt (x := x)).pow 2).const_mul (Complex.I / 2 : ℂ) |>.add
      ((p₀.hasFDerivAt (x := x)).pow 4)).congr_fderiv (by ext v; simp [p₀, nsmul_eq_mul]; ring)
  let H : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ Complex.I
  have hH_entry : ∀ j k : Fin 1,
      H j k = fderiv ℝ (fun x ↦ fderiv ℝ φ x (Pi.single k 1)) 0 (Pi.single j 1) := by
    intro j k; simp only [Fin.eq_zero j, Fin.eq_zero k]
    have hfun : (fun x : Fin 1 → ℝ ↦ fderiv ℝ φ x (Pi.single 0 1)) =
        fun x ↦ Complex.I * (x 0 : ℂ) + 4 * (x 0 : ℂ) ^ 3 :=
      funext fun x ↦ by rw [(hφ_fd x).fderiv]; simp [p₀]
    have hpow3 : HasFDerivAt (fun x : Fin 1 → ℝ ↦ (x 0 : ℂ) ^ 3) (0 : (Fin 1 → ℝ) →L[ℝ] ℂ) 0 :=
      ((p₀.hasFDerivAt (x := 0)).pow 3).congr_fderiv (by ext v; simp [p₀])
    have hd : HasFDerivAt (fun x : Fin 1 → ℝ ↦ Complex.I * (x 0 : ℂ) + 4 * (x 0 : ℂ) ^ 3)
        (Complex.I • p₀ + (4 : ℂ) • 0) 0 :=
      (p₀.hasFDerivAt.const_mul Complex.I).add (hpow3.const_mul (4 : ℂ))
    rw [hfun, hd.fderiv]; simp [H, p₀]
  have hlap := tendsto_laplace_of_analyticAt (isCompact_univ_pi fun _ ↦ isCompact_Icc) hC_nhds
    (A := fun _ ↦ (1 : ℂ)) continuousOn_const (by fun_prop : Continuous φ).continuousOn
    analyticAt_const hφ_an (by simp [φ]) (by rw [(hφ_fd 0).fderiv]; simp)
    (fun x _ hx ↦ by
      have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
      rw [show (φ x).re = (x 0) ^ 4 by simp [φ, sq, Complex.mul_re, ← Complex.ofReal_pow]]
      positivity) hH_entry (by rw [Matrix.det_fin_one]; exact Complex.I_ne_zero)
  have hE : H.principalEigSqrtProd = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
    have hcp : H.charpoly = Polynomial.X - Polynomial.C Complex.I := by
      rw [Matrix.charpoly, Matrix.det_fin_one]; simp [H]
    rw [principalEigSqrtProd_def, hcp, Polynomial.roots_X_sub_C, Multiset.map_singleton,
      Multiset.prod_singleton, Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I,
      show (Real.pi / 2 * Complex.I) * (1 / 2 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring
  have hlim_eq : (2 * Real.pi : ℂ) ^ (((1 : ℕ) : ℝ) / 2 : ℂ) * 1 / H.principalEigSqrtProd =
      ((Real.sqrt Real.pi : ℝ) : ℂ) * (1 - Complex.I) := by
    have hnum : (2 * Real.pi : ℂ) ^ (((1 : ℕ) : ℝ) / 2 : ℂ) =
        ((Real.sqrt 2 * Real.sqrt Real.pi : ℝ) : ℂ) := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        show (((1 : ℕ) : ℝ) / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (mul_nonneg zero_le_two Real.pi_pos.le),
        ← Real.sqrt_eq_rpow, Real.sqrt_mul zero_le_two]
    rw [hnum, hE, div_eq_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      fun h0 ↦ by simpa using congr_arg Complex.re h0)]
    have hI : (1 - Complex.I) * (1 + Complex.I) = (2 : ℂ) := by ring_nf; rw [Complex.I_sq]; ring
    calc ((Real.sqrt 2 * Real.sqrt Real.pi : ℝ) : ℂ) * 1
        = ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
            ((1 - Complex.I) * (1 + Complex.I)) := by rw [hI]; push_cast; ring
      _ = _ := by ring
  rw [hlim_eq] at hlap
  exact hlap.congr fun n ↦ by simp_rw [one_mul, Real.sqrt_eq_rpow]; congr 2; norm_num

end Matrix

end
