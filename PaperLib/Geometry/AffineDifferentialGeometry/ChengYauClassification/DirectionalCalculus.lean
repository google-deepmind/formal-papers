module


public import TauCeti.Analysis.Convex.DirectionalDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.BlaschkeGeometry
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.MongeAmpere.Linearization

/-!
# Directional Calculus and Monge–Ampère Differentiation Toolkit

This file builds directional-derivative and Monge–Ampère differentiation infrastructure on
`EuclideanSpace ℝ (Fin n)` shared by the interior Pogorelov `C²` and Calabi `C³` a priori
estimates.

## Main declarations

- `TauCeti.dirFDeriv`: directional derivative `x ↦ fderiv ℝ f x v` together with calculus rules,
  commutativity of mixed partials, second-derivative tests at local maxima, and connections to
  `iteratedFDeriv`.
- `TauCeti.hessMat`: Hessian matrix of a scalar function in an orthonormal basis, smoothness and
  differentiation of its inverse (`dirDeriv_hessMat_inv_entry`), and first, second, and third
  derivatives of `log det (D² u) = f` (`mongeAmpere_first_deriv`, `mongeAmpere_second_deriv`,
  `mongeAmpere_second_deriv_diag`, `mongeAmpere_third_deriv_id`).
- `TauCeti.hessian_lower_bound_of_upper_and_det`: spectral lower bound `d / Λ^(n - 1)` from an
  upper bound `Λ` and a determinant lower bound `d`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal Real

namespace TauCeti

section DirectionalDerivatives

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Directional derivative of a scalar function `f : E → ℝ` along `v : E`. -/
def dirFDeriv (v : E) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x v

@[simp]
lemma dirDeriv_apply (v : E) (f : E → ℝ) (x : E) :
    dirFDeriv v f x = fderiv ℝ f x v := rfl

lemma dirDeriv_congr_of_eventuallyEq {v : E} {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) :
    dirFDeriv v f x = dirFDeriv v g x := by
  simp only [dirDeriv_apply, h.fderiv_eq]

lemma contDiffAt_dirDeriv {v : E} {f : E → ℝ} {x : E} {r : ℕ∞ω}
    (hf : ContDiffAt ℝ (r + 1) f x) :
    ContDiffAt ℝ r (dirFDeriv v f) x := by
  have h1 : ContDiffAt ℝ r (fderiv ℝ f) x := hf.fderiv_right le_rfl
  exact h1.clm_apply contDiffAt_const

lemma contDiffAt_dirDeriv_infty {v : E} {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (dirFDeriv v f) x :=
  contDiffAt_dirDeriv (r := ∞) (by simpa using hf)

lemma contDiffAt_eventually_nat {f : E → ℝ} {x : E} (k : ℕ) (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k f y :=
  (hf.of_le (by simp)).eventually (by simp)

lemma dirFDeriv_const (v : E) (c : ℝ) (x : E) : dirFDeriv v (fun _ ↦ c) x = 0 := by
  simp [dirDeriv_apply]

lemma dirDeriv_add {v : E} {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dirFDeriv v (fun y ↦ f y + g y) x = dirFDeriv v f x + dirFDeriv v g x := by
  simp only [dirDeriv_apply]
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (fderiv_fun_add hf hg)

lemma dirDeriv_sub {v : E} {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dirFDeriv v (fun y ↦ f y - g y) x = dirFDeriv v f x - dirFDeriv v g x := by
  simp only [dirDeriv_apply]
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (fderiv_fun_sub hf hg)

lemma dirDeriv_neg (v : E) (f : E → ℝ) (x : E) :
    dirFDeriv v (fun y ↦ -f y) x = -dirFDeriv v f x := by
  simp only [dirDeriv_apply, fderiv_fun_neg, neg_apply]

lemma dirDeriv_const_mul {v : E} (c : ℝ) {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    dirFDeriv v (fun y ↦ c * f y) x = c * dirFDeriv v f x := by
  simp only [dirDeriv_apply]
  simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (fderiv_const_mul hf c)

lemma dirDeriv_mul {v : E} {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dirFDeriv v (fun y ↦ f y * g y) x = dirFDeriv v f x * g x + f x * dirFDeriv v g x := by
  have h := (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  simpa [dirDeriv_apply, mul_comm, add_comm] using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h

lemma dirDeriv_sq {v : E} {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    dirFDeriv v (fun y ↦ (f y) ^ 2) x = 2 * f x * dirFDeriv v f x := by
  have hfn : (fun y ↦ (f y) ^ 2) = fun y ↦ f y * f y := funext fun _ ↦ sq _
  rw [hfn, dirDeriv_mul hf hf]; ring

lemma dirDeriv_sum {ι : Type*} (s : Finset ι) {v : E} {F : ι → E → ℝ} {x : E}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    dirFDeriv v (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, dirFDeriv v (F i) x := by
  simp only [dirDeriv_apply]
  have h := fderiv_fun_sum (𝕜 := ℝ) (u := s) (A := F) (x := x) hF
  rw [h, FunLike.coe_sum, Finset.sum_apply]

lemma dirDeriv_log {v : E} {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hne : f x ≠ 0) :
    dirFDeriv v (fun y ↦ Real.log (f y)) x = dirFDeriv v f x / f x := by
  have h := ((Real.hasDerivAt_log hne).comp_hasFDerivAt x hf.hasFDerivAt).fderiv
  change (fderiv ℝ (Real.log ∘ f) x) v = (fderiv ℝ f x) v / f x
  rw [h, smul_apply, smul_eq_mul, div_eq_inv_mul]

lemma dirDeriv_inv {v : E} {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hne : f x ≠ 0) :
    dirFDeriv v (fun y ↦ (f y)⁻¹) x = -dirFDeriv v f x / (f x) ^ 2 := by
  have h := ((hasDerivAt_inv hne).comp_hasFDerivAt x hf.hasFDerivAt).fderiv
  change (fderiv ℝ ((fun y : ℝ ↦ y⁻¹) ∘ f) x) v = -(fderiv ℝ f x) v / (f x) ^ 2
  rw [h, smul_apply, smul_eq_mul]
  ring

lemma dirDeriv_dirDeriv_eq_fderiv_fderiv {v w : E} {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    dirFDeriv v (dirFDeriv w f) x = fderiv ℝ (fderiv ℝ f) x v w := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv
  change (fderiv ℝ (fun y ↦ fderiv ℝ f y w) x) v = fderiv ℝ (fderiv ℝ f) x v w
  simpa [Function.comp_def] using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h

lemma dirDeriv_comm {v w : E} {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    dirFDeriv v (dirFDeriv w f) x = dirFDeriv w (dirFDeriv v f) x := by
  rw [dirDeriv_dirDeriv_eq_fderiv_fderiv hf, dirDeriv_dirDeriv_eq_fderiv_fderiv hf]
  exact hf.isSymmSndFDerivAt (by norm_num) v w

lemma dirDeriv_eq_inner_gradient (v : E) (f : E → ℝ) (x : E) :
    dirFDeriv v f x = ⟪∇ f x, v⟫_ℝ := by
  rw [dirDeriv_apply, gradient, InnerProductSpace.toDual_symm_apply]

lemma dirDeriv_dirDeriv_eq_inner_hessian {v w : E} {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    dirFDeriv v (dirFDeriv w u) x = ⟪fderiv ℝ (∇ u) x v, w⟫_ℝ := by
  rw [dirDeriv_dirDeriv_eq_fderiv_fderiv hu, fderiv_gradient, inner_hessianOperator_left]

lemma dirDeriv_dirDeriv_eq_iteratedFDeriv_two {v w : E} {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    dirFDeriv v (dirFDeriv w f) x = iteratedFDeriv ℝ 2 f x ![v, w] := by
  rw [dirDeriv_dirDeriv_eq_fderiv_fderiv hf]
  have h := congrArg (fun L ↦ L v w)
    (continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) f x)
  simpa [continuousMultilinearCurryFin2_apply] using h.symm

lemma dirDeriv_three_eq_iteratedFDeriv_three {v₁ v₂ v₃ : E} {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) :
    dirFDeriv v₁ (dirFDeriv v₂ (dirFDeriv v₃ f)) x = iteratedFDeriv ℝ 3 f x ![v₁, v₂, v₃] := by
  have hev : (fun y ↦ dirFDeriv v₂ (dirFDeriv v₃ f) y) =ᶠ[𝓝 x]
      (fun y ↦ iteratedFDeriv ℝ 2 f y ![v₂, v₃]) :=
    (hf.eventually (by simp)).mono fun y hy ↦
      dirDeriv_dirDeriv_eq_iteratedFDeriv_two (hy.of_le (by norm_num))
  rw [dirDeriv_congr_of_eventuallyEq hev, dirDeriv_apply]
  have h2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) x :=
    (hf.iteratedFDeriv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev_eval : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ 2 f y ![v₂, v₃])
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v₂, v₃]).comp
        (fderiv ℝ (iteratedFDeriv ℝ 2 f) x)) x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v₂, v₃]).hasFDerivAt.comp x
      h2.hasFDerivAt
  rw [hev_eval.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
    iteratedFDeriv_succ_apply_left, Matrix.cons_val_zero]
  congr 1

lemma abs_dirDeriv_le {v : E} {f : E → ℝ} {x : E} :
    |dirFDeriv v f x| ≤ ‖fderiv ℝ f x‖ * ‖v‖ := by
  rw [dirDeriv_apply, ← Real.norm_eq_abs]
  exact ContinuousLinearMap.le_opNorm _ _

lemma abs_dirDeriv_dirDeriv_le {v w : E} {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    |dirFDeriv v (dirFDeriv w f) x| ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ‖v‖ * ‖w‖ := by
  rw [dirDeriv_dirDeriv_eq_iteratedFDeriv_two hf, ← Real.norm_eq_abs]
  simpa [Fin.prod_univ_two, mul_assoc] using
    (iteratedFDeriv ℝ 2 f x).le_opNorm ![v, w]

lemma abs_dirDeriv_three_le {v₁ v₂ v₃ : E} {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    |dirFDeriv v₁ (dirFDeriv v₂ (dirFDeriv v₃ f)) x| ≤
      ‖iteratedFDeriv ℝ 3 f x‖ * ‖v₁‖ * ‖v₂‖ * ‖v₃‖ := by
  rw [dirDeriv_three_eq_iteratedFDeriv_three hf, ← Real.norm_eq_abs]
  simpa [Fin.prod_univ_three, mul_assoc] using
    (iteratedFDeriv ℝ 3 f x).le_opNorm ![v₁, v₂, v₃]

lemma norm_sq_gradient_eq_sum_dirDeriv_sq (b : OrthonormalBasis (Fin n) ℝ E)
    (u : E → ℝ) (x : E) :
    ‖∇ u x‖ ^ 2 = ∑ k : Fin n, (dirFDeriv (b k) u x) ^ 2 := by
  have h := b.sum_sq_norm_inner_right (∇ u x)
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dirDeriv_eq_inner_gradient, real_inner_comm, Real.norm_eq_abs, sq_abs]

lemma inner_gradient_eq_sum_dirDeriv (b : OrthonormalBasis (Fin n) ℝ E)
    (u g : E → ℝ) (x : E) :
    ⟪∇ u x, ∇ g x⟫_ℝ = ∑ k : Fin n, dirFDeriv (b k) u x * dirFDeriv (b k) g x := by
  calc ⟪∇ u x, ∇ g x⟫_ℝ
      = ⟪∑ k : Fin n, ⟪b k, ∇ u x⟫_ℝ • b k, ∇ g x⟫_ℝ := by rw [b.sum_repr']
    _ = ∑ k : Fin n, dirFDeriv (b k) u x * dirFDeriv (b k) g x := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [real_inner_smul_left, dirDeriv_eq_inner_gradient, dirDeriv_eq_inner_gradient,
          real_inner_comm (b k) (∇ u x), real_inner_comm (b k) (∇ g x)]

lemma dirDeriv_eq_zero_of_isLocalMax {f : E → ℝ} {x : E} (hmax : IsLocalMax f x)
    (hf : DifferentiableAt ℝ f x) (v : E) :
    dirFDeriv v f x = 0 := by
  let γ : ℝ → E := fun t ↦ x + t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hγ0 : γ 0 = x := by simp [γ]
  have hmax_ev : ∀ᶠ y in 𝓝 x, f y ≤ f x := hmax
  have hmax0 : IsLocalMax (f ∘ γ) 0 := by
    have h1 : ∀ᶠ y in 𝓝 (γ 0), f y ≤ f (γ 0) := by simpa [hγ0] using hmax_ev
    exact hγ.continuousAt.eventually h1
  have hd : HasDerivAt (f ∘ γ) (dirFDeriv v f x) 0 := by
    have hfd : HasFDerivAt f (fderiv ℝ f x) (γ 0) := by rw [hγ0]; exact hf.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hγ
  rw [← hd.deriv]
  exact hmax0.deriv_eq_zero

lemma dirDeriv_dirDeriv_nonpos_of_isLocalMax {f : E → ℝ} {x : E} (hmax : IsLocalMax f x)
    (hf : ContDiffAt ℝ 2 f x) (v : E) :
    dirFDeriv v (dirFDeriv v f) x ≤ 0 := by
  by_contra hlt
  push Not at hlt
  let γ : ℝ → E := fun t ↦ x + t • v
  have hγ_d : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x
  have hγ0 : γ 0 = x := by simp [γ]
  have hcont_γ : ContinuousAt γ 0 := (hγ_d 0).continuousAt
  have h_ev_cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hmax_ev : ∀ᶠ y in 𝓝 x, f y ≤ f x := hmax
  have h_ev_t : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 f (γ t) ∧ f (γ t) ≤ f x := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 f (γ t) :=
      hcont_γ.eventually (by simpa [hγ0] using h_ev_cd)
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, f (γ t) ≤ f x := by
      have h2' : ∀ᶠ y in 𝓝 (γ 0), f y ≤ f x := by simpa [hγ0] using hmax_ev
      exact hcont_γ.eventually h2'
    exact h1.and h2
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp h_ev_t
  have hd_g : HasDerivAt (fun t ↦ dirFDeriv v f (γ t)) (dirFDeriv v (dirFDeriv v f) x) 0 := by
    have h1 : DifferentiableAt ℝ (dirFDeriv v f) x :=
      (contDiffAt_dirDeriv (r := 1) (hf.of_le (by norm_num))).differentiableAt one_ne_zero
    have h1' : HasFDerivAt (dirFDeriv v f) (fderiv ℝ (dirFDeriv v f) x) (γ 0) := by
      rw [hγ0]; exact h1.hasFDerivAt
    exact h1'.comp_hasDerivAt 0 (hγ_d 0)
  have hg0 : dirFDeriv v f (γ 0) = 0 := by
    rw [hγ0]
    exact dirDeriv_eq_zero_of_isLocalMax hmax (hf.differentiableAt (by norm_num)) v
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd_g
  have hpos_slope : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      0 < t⁻¹ • (dirFDeriv v f (γ t) - dirFDeriv v f (γ 0)) := by
    simpa only [zero_add] using hslope.eventually (Ioi_mem_nhds hlt)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp hpos_slope
  set δ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by positivity
  have hδ_lt₁ : δ < δ₁ := by dsimp only [δ]; linarith [min_le_left δ₁ δ₂]
  have hδ_lt₂ : δ < δ₂ := by dsimp only [δ]; linarith [min_le_right δ₁ δ₂]
  have hcont_on : ContinuousOn (f ∘ γ) (Icc 0 δ) := fun t ht ↦ by
    have hdist : dist t 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
    exact ((hball₁ hdist).1.continuousAt.comp (hγ_d t).continuousAt).continuousWithinAt
  have hdiff_on : ∀ t ∈ Ioo 0 δ, HasDerivAt (f ∘ γ) (dirFDeriv v f (γ t)) t := fun t ht ↦ by
    have hdist : dist t 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2]
    exact ((hball₁ hdist).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ_d t)
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (f ∘ γ) (fun t ↦ dirFDeriv v f (γ t)) hδ
    hcont_on hdiff_on
  have hc_dist₂ : c ∈ ball (0 : ℝ) δ₂ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2]
  have hpos_c : 0 < c⁻¹ • (dirFDeriv v f (γ c) - dirFDeriv v f (γ 0)) :=
    hball₂ ⟨hc_dist₂, hc.1.ne'⟩
  rw [hg0, sub_zero, smul_eq_mul] at hpos_c
  have hdg_pos : 0 < dirFDeriv v f (γ c) := by
    have := mul_pos hc.1 hpos_c
    rwa [mul_inv_cancel_left₀ hc.1.ne'] at this
  have hle_δ : f (γ δ) ≤ f x := by
    have hdist : dist δ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; exact hδ_lt₁
    exact (hball₁ hdist).2
  have hsub_nonpos : (f ∘ γ) δ - (f ∘ γ) 0 ≤ 0 := by
    simp only [Function.comp_apply, hγ0]; linarith
  have hslope_nonpos : ((f ∘ γ) δ - (f ∘ γ) 0) / (δ - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hsub_nonpos (by linarith)
  linarith

end DirectionalDerivatives

section MongeAmpereDerivatives

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Hessian matrix of `u` at `x` in an orthonormal basis `b`. -/
def hessMat (b : OrthonormalBasis (Fin n) ℝ E) (u : E → ℝ) (x : E) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ dirFDeriv (b i) (dirFDeriv (b j) u) x

@[simp]
lemma hessMat_apply (b : OrthonormalBasis (Fin n) ℝ E) (u : E → ℝ) (x : E) (i j : Fin n) :
    hessMat b u x i j = dirFDeriv (b i) (dirFDeriv (b j) u) x := rfl

lemma hessMat_eq_toMatrix (b : OrthonormalBasis (Fin n) ℝ E) {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    hessMat b u x = LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (∇ u) x).toLinearMap := by
  ext i j
  rw [hessMat_apply, LinearMap.toMatrix_apply]
  have hrep : (b.toBasis.repr ((fderiv ℝ (∇ u) x) (b j))) i =
      ⟪b i, fderiv ℝ (∇ u) x (b j)⟫_ℝ := by
    simpa using b.repr_apply_apply ((fderiv ℝ (∇ u) x) (b j)) i
  rw [ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis, hrep, real_inner_comm,
    ← dirDeriv_dirDeriv_eq_inner_hessian hu, dirDeriv_comm hu]

lemma hessMat_isHermitian (b : OrthonormalBasis (Fin n) ℝ E) {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    (hessMat b u x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, hessMat_apply]
  exact dirDeriv_comm hu

lemma hessMat_det_eq (b : OrthonormalBasis (Fin n) ℝ E) {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    (hessMat b u x).det = (fderiv ℝ (∇ u) x).det := by
  rw [hessMat_eq_toMatrix b hu, LinearMap.det_toMatrix, ContinuousLinearMap.det]

lemma contDiffAt_hessMat_entry (b : OrthonormalBasis (Fin n) ℝ E) {u : E → ℝ} {x : E}
    {r : ℕ∞ω} (hu : ContDiffAt ℝ (r + 2) u x) (i j : Fin n) :
    ContDiffAt ℝ r (fun y ↦ hessMat b u y i j) x :=
  contDiffAt_dirDeriv (contDiffAt_dirDeriv (by simpa [add_assoc, one_add_one_eq_two] using hu))

lemma contDiffAt_hessMat_det (b : OrthonormalBasis (Fin n) ℝ E) {u : E → ℝ} {x : E}
    {r : ℕ∞ω} (hu : ContDiffAt ℝ (r + 2) u x) :
    ContDiffAt ℝ r (fun y ↦ (hessMat b u y).det) x := by
  have hfun : (fun y ↦ (hessMat b u y).det) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i : Fin n, hessMat b u y (σ i) i := by
    funext y
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  refine ContDiffAt.sum fun σ _ ↦ ContDiffAt.const_smul _ (contDiffAt_prod
    (f := fun i y ↦ hessMat b u y (σ i) i) fun i _ ↦ contDiffAt_hessMat_entry b hu (σ i) i)

lemma contDiffAt_hessMat_adjugate_entry (b : OrthonormalBasis (Fin n) ℝ E) {u : E → ℝ} {x : E}
    {r : ℕ∞ω} (hu : ContDiffAt ℝ (r + 2) u x) (i j : Fin n) :
    ContDiffAt ℝ r (fun y ↦ (hessMat b u y).adjugate i j) x := by
  have hfun : (fun y ↦ (hessMat b u y).adjugate i j) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ∏ p : Fin n, if σ p = j then Pi.single i (1 : ℝ) p else hessMat b u y (σ p) p := by
    funext y
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    by_cases hp : σ p = j
    · simp [hp]
    · simp [hp, Matrix.updateRow_ne]
  rw [hfun]
  refine ContDiffAt.sum fun σ _ ↦ ContDiffAt.const_smul _ (contDiffAt_prod
    (f := fun p y ↦ if σ p = j then Pi.single i (1 : ℝ) p else hessMat b u y (σ p) p)
    fun p _ ↦ ?_)
  by_cases hp : σ p = j
  · simp only [hp, ite_true]; exact contDiffAt_const
  · simp only [hp, ite_false]; exact contDiffAt_hessMat_entry b hu (σ p) p

lemma contDiffAt_hessMat_inv_entry (b : OrthonormalBasis (Fin n) ℝ E) {u : E → ℝ} {x : E}
    {r : ℕ∞ω} (hu : ContDiffAt ℝ (r + 2) u x) (hdet : (fderiv ℝ (∇ u) x).det ≠ 0) (i j : Fin n) :
    ContDiffAt ℝ r (fun y ↦ (hessMat b u y)⁻¹ i j) x := by
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by simp)
  have hdet' : (hessMat b u x).det ≠ 0 := by rwa [hessMat_det_eq b hu2]
  have hfun : (fun y ↦ (hessMat b u y)⁻¹ i j) =
      fun y ↦ (hessMat b u y).det⁻¹ * (hessMat b u y).adjugate i j := by
    funext y
    simp [Matrix.inv_def, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hfun]
  exact ((contDiffAt_hessMat_det b hu).inv hdet').mul
    (contDiffAt_hessMat_adjugate_entry b hu i j)

lemma dirDeriv_hessMat_inv_entry (b : OrthonormalBasis (Fin n) ℝ E) {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 3 u x) (hdet : (fderiv ℝ (∇ u) x).det ≠ 0) (v : E) (i j : Fin n) :
    dirFDeriv v (fun y ↦ (hessMat b u y)⁻¹ i j) x =
      -∑ p : Fin n, ∑ q : Fin n,
        (hessMat b u x)⁻¹ i p * dirFDeriv v (dirFDeriv (b p) (dirFDeriv (b q) u)) x *
          (hessMat b u x)⁻¹ q j := by
  have hu12 : ContDiffAt ℝ ((1 : ℕ∞ω) + 2) u x := hu.of_le (by norm_num)
  have hdet_mat : (hessMat b u x).det ≠ 0 := by
    rwa [hessMat_det_eq b (hu.of_le (by norm_num))]
  have hdet_ev : ∀ᶠ y in 𝓝 x, (hessMat b u y).det ≠ 0 :=
    ((contDiffAt_hessMat_det b hu12).continuousAt).eventually_ne hdet_mat
  have hdiff_inv : ∀ a c : Fin n, DifferentiableAt ℝ (fun y ↦ (hessMat b u y)⁻¹ a c) x :=
    fun a c ↦ (contDiffAt_hessMat_inv_entry b hu12 hdet a c).differentiableAt one_ne_zero
  have hdiff_mat : ∀ a c : Fin n, DifferentiableAt ℝ (fun y ↦ hessMat b u y a c) x :=
    fun a c ↦ (contDiffAt_hessMat_entry b hu12 a c).differentiableAt one_ne_zero
  have hrow : ∀ k : Fin n,
      (∑ p : Fin n, (dirFDeriv v (fun y ↦ (hessMat b u y)⁻¹ i p) x * hessMat b u x p k +
        (hessMat b u x)⁻¹ i p * dirFDeriv v (fun y ↦ hessMat b u y p k) x)) = 0 := by
    intro k
    have heq : (fun y ↦ ∑ p : Fin n, (hessMat b u y)⁻¹ i p * hessMat b u y p k) =ᶠ[𝓝 x]
        fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i k :=
      hdet_ev.mono fun y hy ↦ by
        have hmul := Matrix.nonsing_inv_mul (hessMat b u y) (isUnit_iff_ne_zero.mpr hy)
        simpa [Matrix.mul_apply] using congrFun (congrFun hmul i) k
    have hd := dirDeriv_congr_of_eventuallyEq (v := v) heq
    rw [dirFDeriv_const] at hd
    rw [dirDeriv_sum Finset.univ (F := fun p y ↦ (hessMat b u y)⁻¹ i p * hessMat b u y p k)
      fun p _ ↦ (hdiff_inv i p).fun_mul (hdiff_mat p k)] at hd
    rw [← hd]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact (dirDeriv_mul (hdiff_inv i p) (hdiff_mat p k)).symm
  have hsum : ∑ k : Fin n,
      (∑ p : Fin n, (dirFDeriv v (fun y ↦ (hessMat b u y)⁻¹ i p) x * hessMat b u x p k +
        (hessMat b u x)⁻¹ i p * dirFDeriv v (fun y ↦ hessMat b u y p k) x)) *
      (hessMat b u x)⁻¹ k j = 0 := by
    simp only [hrow, zero_mul, Finset.sum_const_zero]
  have hmul_id : ∀ p : Fin n,
      ∑ k : Fin n, hessMat b u x p k * (hessMat b u x)⁻¹ k j = if p = j then 1 else 0 := by
    intro p
    have hmul := Matrix.mul_nonsing_inv (hessMat b u x) (isUnit_iff_ne_zero.mpr hdet_mat)
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul p) j
  have hsplit :
      (∑ k : Fin n,
        (∑ p : Fin n, (dirFDeriv v (fun y ↦ (hessMat b u y)⁻¹ i p) x * hessMat b u x p k +
          (hessMat b u x)⁻¹ i p * dirFDeriv v (fun y ↦ hessMat b u y p k) x)) *
        (hessMat b u x)⁻¹ k j) =
      dirFDeriv v (fun y ↦ (hessMat b u y)⁻¹ i j) x +
        ∑ p : Fin n, ∑ q : Fin n,
          (hessMat b u x)⁻¹ i p * dirFDeriv v (dirFDeriv (b p) (dirFDeriv (b q) u)) x *
            (hessMat b u x)⁻¹ q j := by
    simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      have h1 : ∀ p : Fin n,
          ∑ k : Fin n,
            dirFDeriv v (fun y ↦ (hessMat b u y)⁻¹ i p) x * hessMat b u x p k *
              (hessMat b u x)⁻¹ k j =
          if p = j then dirFDeriv v (fun y ↦ (hessMat b u y)⁻¹ i j) x else 0 := fun p ↦ by
        simp_rw [mul_assoc, ← Finset.mul_sum, hmul_id p]
        split_ifs with hp
        · subst hp; ring
        · ring
      simp_rw [h1]; simp
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ rfl
  linarith

lemma mongeAmpere_first_deriv (b : OrthonormalBasis (Fin n) ℝ E) {u f : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 3 u x) (hdet : 0 < (fderiv ℝ (∇ u) x).det)
    (hpde : (fun y ↦ Real.log (fderiv ℝ (∇ u) y).det) =ᶠ[𝓝 x] f) (v : E) :
    dirFDeriv v f x =
      ∑ i : Fin n, ∑ j : Fin n,
        (hessMat b u x)⁻¹ i j * dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u)) x := by
  have hu12 : ContDiffAt ℝ ((1 : ℕ∞ω) + 2) u x := hu.of_le (by norm_num)
  have h1 := b.sum_inv_hessian_directional_eq hu
    (f := fun y ↦ (fderiv ℝ (∇ u) y).det) Filter.EventuallyEq.rfl v
  have hlog : dirFDeriv v f x = fderiv ℝ (fun y ↦ (fderiv ℝ (∇ u) y).det) x v /
      (fderiv ℝ (∇ u) x).det := by
    rw [← dirDeriv_congr_of_eventuallyEq hpde]
    have hdet_eq : (fun y ↦ (fderiv ℝ (∇ u) y).det) =ᶠ[𝓝 x] (fun y ↦ (hessMat b u y).det) :=
      (hu.eventually (by simp)).mono fun y hy ↦ (hessMat_det_eq b (hy.of_le (by norm_num))).symm
    have hdet_diff : DifferentiableAt ℝ (fun y ↦ (fderiv ℝ (∇ u) y).det) x :=
      ((contDiffAt_hessMat_det b hu12).differentiableAt one_ne_zero).congr_of_eventuallyEq hdet_eq
    exact dirDeriv_log hdet_diff hdet.ne'
  rw [hlog, ← h1, ← hessMat_eq_toMatrix b (hu.of_le (by norm_num))]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul]
  congr 1
  have hcd_v : ContDiffAt ℝ 2 (dirFDeriv v u) x :=
    contDiffAt_dirDeriv (r := 2) (hu.of_le (by norm_num))
  have hcomm1 : (fun y ↦ dirFDeriv (b j) (dirFDeriv v u) y) =ᶠ[𝓝 x]
      (fun y ↦ dirFDeriv v (dirFDeriv (b j) u) y) :=
    (hu.eventually (by simp)).mono fun y hy ↦ dirDeriv_comm (hy.of_le (by norm_num))
  have hstep : fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y v)) x (b i) (b j) =
      dirFDeriv (b i) (dirFDeriv (b j) (dirFDeriv v u)) x :=
    (dirDeriv_dirDeriv_eq_fderiv_fderiv hcd_v).symm
  rw [hstep, dirDeriv_congr_of_eventuallyEq hcomm1]
  exact dirDeriv_comm (contDiffAt_dirDeriv (r := 2) (hu.of_le (by norm_num)))

lemma mongeAmpere_second_deriv (b : OrthonormalBasis (Fin n) ℝ E) {u f : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 4 u x) (hdet : 0 < (fderiv ℝ (∇ u) x).det)
    (hpde : (fun y ↦ Real.log (fderiv ℝ (∇ u) y).det) =ᶠ[𝓝 x] f) (v w : E) :
    dirFDeriv w (dirFDeriv v f) x =
      (∑ i : Fin n, ∑ j : Fin n,
        (hessMat b u x)⁻¹ i j *
          dirFDeriv w (dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u))) x) -
      ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        (hessMat b u x)⁻¹ i p * (hessMat b u x)⁻¹ q j *
          dirFDeriv w (dirFDeriv (b p) (dirFDeriv (b q) u)) x *
          dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u)) x := by
  have hu3 : ContDiffAt ℝ 3 u x := hu.of_le (by norm_num)
  have hu12 : ContDiffAt ℝ ((1 : ℕ∞ω) + 2) u x := hu3.of_le (by norm_num)
  have hdet_eq : (fun y ↦ (fderiv ℝ (∇ u) y).det) =ᶠ[𝓝 x] (fun y ↦ (hessMat b u y).det) :=
    (hu.eventually (by simp)).mono fun y hy ↦ (hessMat_det_eq b (hy.of_le (by norm_num))).symm
  have hdet_cont : ContinuousAt (fun y ↦ (fderiv ℝ (∇ u) y).det) x :=
    ((contDiffAt_hessMat_det b hu12).continuousAt).congr hdet_eq.symm
  have hdet_ev : ∀ᶠ y in 𝓝 x, 0 < (fderiv ℝ (∇ u) y).det :=
    hdet_cont.eventually (Ioi_mem_nhds hdet)
  have hfirst_ev : dirFDeriv v f =ᶠ[𝓝 x]
      fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
        (hessMat b u y)⁻¹ i j * dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u)) y := by
    filter_upwards [hu.eventually (by simp), hdet_ev, hpde.eventually_nhds] with y hy hdy hpdey
    exact mongeAmpere_first_deriv b (hy.of_le (by norm_num)) hdy hpdey v
  rw [dirDeriv_congr_of_eventuallyEq hfirst_ev]
  have hdiff_inv : ∀ i j : Fin n, DifferentiableAt ℝ (fun y ↦ (hessMat b u y)⁻¹ i j) x :=
    fun i j ↦ (contDiffAt_hessMat_inv_entry b hu12 hdet.ne' i j).differentiableAt one_ne_zero
  have hdiff_u3 : ∀ i j : Fin n,
      DifferentiableAt ℝ (fun y ↦ dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u)) y) x :=
    fun i j ↦
      (contDiffAt_dirDeriv (r := 1) (contDiffAt_dirDeriv (r := 2) (contDiffAt_dirDeriv (r := 3)
        (hu.of_le (by norm_num))))).differentiableAt one_ne_zero
  have hdiff_ij : ∀ i j : Fin n, DifferentiableAt ℝ
      (fun y ↦ (hessMat b u y)⁻¹ i j * dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u)) y) x :=
    fun i j ↦ (hdiff_inv i j).fun_mul (hdiff_u3 i j)
  rw [dirDeriv_sum Finset.univ
    (F := fun i y ↦ ∑ j : Fin n,
      (hessMat b u y)⁻¹ i j * dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u)) y)
    fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hdiff_ij i j]
  have hinner : ∀ i : Fin n,
      dirFDeriv w (fun y ↦ ∑ j : Fin n,
        (hessMat b u y)⁻¹ i j * dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u)) y) x =
      (∑ j : Fin n, (hessMat b u x)⁻¹ i j *
          dirFDeriv w (dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u))) x) -
      ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        (hessMat b u x)⁻¹ i p * (hessMat b u x)⁻¹ q j *
          dirFDeriv w (dirFDeriv (b p) (dirFDeriv (b q) u)) x *
          dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u)) x := by
    intro i
    rw [dirDeriv_sum Finset.univ
      (F := fun j y ↦ (hessMat b u y)⁻¹ i j * dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u)) y)
      fun j _ ↦ hdiff_ij i j, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dirDeriv_mul (hdiff_inv i j) (hdiff_u3 i j),
      dirDeriv_hessMat_inv_entry b hu3 hdet.ne' w i j]
    have hneg_sum :
        -(∑ p : Fin n, ∑ q : Fin n,
          (hessMat b u x)⁻¹ i p * dirFDeriv w (dirFDeriv (b p) (dirFDeriv (b q) u)) x *
            (hessMat b u x)⁻¹ q j) * dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u)) x =
        -∑ p : Fin n, ∑ q : Fin n,
          (hessMat b u x)⁻¹ i p * (hessMat b u x)⁻¹ q j *
            dirFDeriv w (dirFDeriv (b p) (dirFDeriv (b q) u)) x *
            dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u)) x := by
      rw [neg_mul]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hneg_sum]; ring
  simp_rw [hinner, Finset.sum_sub_distrib]

lemma mongeAmpere_second_deriv_diag (b : OrthonormalBasis (Fin n) ℝ E) {u f : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 4 u x) {d : Fin n → ℝ} (hd_pos : ∀ i, 0 < d i)
    (hdiag : hessMat b u x = Matrix.diagonal d)
    (hpde : (fun y ↦ Real.log (fderiv ℝ (∇ u) y).det) =ᶠ[𝓝 x] f) (v w : E) :
    ∑ i : Fin n, (d i)⁻¹ * dirFDeriv w (dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b i) u))) x =
      dirFDeriv w (dirFDeriv v f) x +
        ∑ i : Fin n, ∑ j : Fin n, (d i)⁻¹ * (d j)⁻¹ *
          dirFDeriv w (dirFDeriv (b i) (dirFDeriv (b j) u)) x *
          dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u)) x := by
  have hdet_pos : 0 < (fderiv ℝ (∇ u) x).det := by
    rw [← hessMat_det_eq b (hu.of_le (by norm_num)), hdiag, Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ ↦ hd_pos i
  have hinv : (hessMat b u x)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    rw [hdiag]
    exact Matrix.inv_eq_right_inv (by
      ext i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij; exact mul_inv_cancel₀ (hd_pos i).ne'
      · simp)
  have h2 := mongeAmpere_second_deriv b hu hdet_pos hpde v w
  rw [hinv] at h2
  have hterm1 :
      (∑ i : Fin n, ∑ j : Fin n,
        Matrix.diagonal (fun k ↦ (d k)⁻¹) i j *
          dirFDeriv w (dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u))) x) =
      ∑ i : Fin n, (d i)⁻¹ * dirFDeriv w (dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b i) u))) x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.diagonal_apply]
  have hterm2 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        Matrix.diagonal (fun k ↦ (d k)⁻¹) i p * Matrix.diagonal (fun k ↦ (d k)⁻¹) q j *
          dirFDeriv w (dirFDeriv (b p) (dirFDeriv (b q) u)) x *
          dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u)) x) =
      ∑ i : Fin n, ∑ j : Fin n, (d i)⁻¹ * (d j)⁻¹ *
        dirFDeriv w (dirFDeriv (b i) (dirFDeriv (b j) u)) x *
        dirFDeriv v (dirFDeriv (b i) (dirFDeriv (b j) u)) x := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.diagonal_apply, eq_comm]
  rw [hterm1, hterm2] at h2
  linarith

/-- Third derivative of `log det (D² u) = f` at a point where `hessMat b u x = 1`. -/
lemma mongeAmpere_third_deriv_id (b : OrthonormalBasis (Fin n) ℝ E) {u f : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 5 u x) (hid : hessMat b u x = 1)
    (hpde : (fun y ↦ Real.log (fderiv ℝ (∇ u) y).det) =ᶠ[𝓝 x] f) (v₁ v₂ v₃ : E) :
    ∑ a : Fin n,
      dirFDeriv v₃ (dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b a) (dirFDeriv (b a) u)))) x =
      dirFDeriv v₃ (dirFDeriv v₂ (dirFDeriv v₁ f)) x +
        (∑ a : Fin n, ∑ c : Fin n,
          dirFDeriv v₃ (dirFDeriv (b a) (dirFDeriv (b c) u)) x *
            dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b a) (dirFDeriv (b c) u))) x) +
        (∑ a : Fin n, ∑ c : Fin n,
          dirFDeriv v₁ (dirFDeriv (b a) (dirFDeriv (b c) u)) x *
            dirFDeriv v₃ (dirFDeriv v₂ (dirFDeriv (b a) (dirFDeriv (b c) u))) x) +
        (∑ a : Fin n, ∑ c : Fin n,
          dirFDeriv v₂ (dirFDeriv (b a) (dirFDeriv (b c) u)) x *
            dirFDeriv v₃ (dirFDeriv v₁ (dirFDeriv (b a) (dirFDeriv (b c) u))) x) -
        2 * ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          dirFDeriv v₁ (dirFDeriv (b a) (dirFDeriv (b c) u)) x *
          dirFDeriv v₂ (dirFDeriv (b c) (dirFDeriv (b d) u)) x *
          dirFDeriv v₃ (dirFDeriv (b d) (dirFDeriv (b a) u)) x := by
  have hu4 : ContDiffAt ℝ 4 u x := hu.of_le (by norm_num)
  have hu3 : ContDiffAt ℝ 3 u x := hu.of_le (by norm_num)
  have hu12 : ContDiffAt ℝ ((1 : ℕ∞ω) + 2) u x := hu3.of_le (by norm_num)
  have hdet_pos : 0 < (fderiv ℝ (∇ u) x).det := by
    rw [← hessMat_det_eq b (hu.of_le (by norm_num)), hid, Matrix.det_one]; exact one_pos
  have hinv_id : (hessMat b u x)⁻¹ = 1 := by
    rw [hid]; exact Matrix.inv_eq_right_inv (by simp)
  have hdet_eq : (fun y ↦ (fderiv ℝ (∇ u) y).det) =ᶠ[𝓝 x] (fun y ↦ (hessMat b u y).det) :=
    (hu.eventually (by simp)).mono fun y hy ↦ (hessMat_det_eq b (hy.of_le (by norm_num))).symm
  have hdet_ev : ∀ᶠ y in 𝓝 x, 0 < (fderiv ℝ (∇ u) y).det :=
    (((contDiffAt_hessMat_det b hu12).continuousAt).congr hdet_eq.symm).eventually
      (Ioi_mem_nhds hdet_pos)
  have h2_ev : dirFDeriv v₂ (dirFDeriv v₁ f) =ᶠ[𝓝 x]
      fun y ↦
        (∑ i : Fin n, ∑ j : Fin n,
          (hessMat b u y)⁻¹ i j *
            dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u))) y) -
        ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          (hessMat b u y)⁻¹ i p * (hessMat b u y)⁻¹ q j *
            dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) y *
            dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) y := by
    filter_upwards [hu.eventually (by simp), hdet_ev, hpde.eventually_nhds] with y hy hdy hpdey
    exact mongeAmpere_second_deriv b (hy.of_le (by norm_num)) hdy hpdey v₁ v₂
  have hdiff_inv : ∀ i j : Fin n, DifferentiableAt ℝ (fun y ↦ (hessMat b u y)⁻¹ i j) x :=
    fun i j ↦ (contDiffAt_hessMat_inv_entry b hu12 hdet_pos.ne' i j).differentiableAt one_ne_zero
  have hdiff_u3 : ∀ (w : E) (i j : Fin n),
      DifferentiableAt ℝ (fun y ↦ dirFDeriv w (dirFDeriv (b i) (dirFDeriv (b j) u)) y) x :=
    fun w i j ↦ (contDiffAt_dirDeriv (r := 1) (contDiffAt_dirDeriv (r := 2)
      (contDiffAt_dirDeriv (r := 3) (hu4.of_le (by norm_num))))).differentiableAt one_ne_zero
  have hdiff_u4 : ∀ (w₁ w₂ : E) (i j : Fin n),
      DifferentiableAt ℝ (fun y ↦
        dirFDeriv w₂ (dirFDeriv w₁ (dirFDeriv (b i) (dirFDeriv (b j) u))) y) x :=
    fun w₁ w₂ i j ↦ (contDiffAt_dirDeriv (r := 1) (contDiffAt_dirDeriv (r := 2)
      (contDiffAt_dirDeriv (r := 3) (contDiffAt_dirDeriv (r := 4)
        (hu.of_le (by norm_num)))))).differentiableAt one_ne_zero
  have hd_inv : ∀ i j : Fin n,
      dirFDeriv v₃ (fun y ↦ (hessMat b u y)⁻¹ i j) x =
        -dirFDeriv v₃ (dirFDeriv (b i) (dirFDeriv (b j) u)) x := fun i j ↦ by
    rw [dirDeriv_hessMat_inv_entry b hu3 hdet_pos.ne' v₃ i j, hinv_id]
    simp [Matrix.one_apply, eq_comm]
  have hS1_diff : DifferentiableAt ℝ (fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
      (hessMat b u y)⁻¹ i j *
        dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u))) y) x :=
    DifferentiableAt.fun_sum (u := Finset.univ)
      (A := fun i y ↦ ∑ j : Fin n, (hessMat b u y)⁻¹ i j *
        dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u))) y)
      fun i _ ↦ DifferentiableAt.fun_sum (u := Finset.univ)
        (A := fun j y ↦ (hessMat b u y)⁻¹ i j *
          dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u))) y)
        fun j _ ↦ (hdiff_inv i j).fun_mul (hdiff_u4 v₁ v₂ i j)
  have hS2_diff : DifferentiableAt ℝ (fun y ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      (hessMat b u y)⁻¹ i p * (hessMat b u y)⁻¹ q j *
        dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) y *
        dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) y) x :=
    DifferentiableAt.fun_sum (u := Finset.univ)
      (A := fun i y ↦ ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        (hessMat b u y)⁻¹ i p * (hessMat b u y)⁻¹ q j *
          dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) y *
          dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) y)
      fun i _ ↦ DifferentiableAt.fun_sum (u := Finset.univ)
        (A := fun j y ↦ ∑ p : Fin n, ∑ q : Fin n,
          (hessMat b u y)⁻¹ i p * (hessMat b u y)⁻¹ q j *
            dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) y *
            dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) y)
        fun j _ ↦ DifferentiableAt.fun_sum (u := Finset.univ)
          (A := fun p y ↦ ∑ q : Fin n,
            (hessMat b u y)⁻¹ i p * (hessMat b u y)⁻¹ q j *
              dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) y *
              dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) y)
          fun p _ ↦ DifferentiableAt.fun_sum (u := Finset.univ)
            (A := fun q y ↦
              (hessMat b u y)⁻¹ i p * (hessMat b u y)⁻¹ q j *
                dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) y *
                dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) y)
            fun q _ ↦ (((hdiff_inv i p).fun_mul (hdiff_inv q j)).fun_mul
              (hdiff_u3 v₂ p q)).fun_mul (hdiff_u3 v₁ i j)
  have h3 := dirDeriv_congr_of_eventuallyEq (v := v₃) h2_ev
  rw [dirDeriv_sub hS1_diff hS2_diff] at h3
  have hdS1 :
      dirFDeriv v₃ (fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
        (hessMat b u y)⁻¹ i j *
          dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u))) y) x =
      (∑ a : Fin n,
        dirFDeriv v₃ (dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b a) (dirFDeriv (b a) u)))) x) -
        ∑ a : Fin n, ∑ c : Fin n,
          dirFDeriv v₃ (dirFDeriv (b a) (dirFDeriv (b c) u)) x *
            dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b a) (dirFDeriv (b c) u))) x := by
    rw [dirDeriv_sum Finset.univ
      (F := fun i y ↦ ∑ j : Fin n, (hessMat b u y)⁻¹ i j *
        dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u))) y)
      fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ (hdiff_inv i j).fun_mul (hdiff_u4 v₁ v₂ i j)]
    have hrow : ∀ i : Fin n,
        dirFDeriv v₃ (fun y ↦ ∑ j : Fin n, (hessMat b u y)⁻¹ i j *
          dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u))) y) x =
        dirFDeriv v₃ (dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b i) u)))) x -
          ∑ j : Fin n, dirFDeriv v₃ (dirFDeriv (b i) (dirFDeriv (b j) u)) x *
            dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u))) x := fun i ↦ by
      rw [dirDeriv_sum Finset.univ
        (F := fun j y ↦ (hessMat b u y)⁻¹ i j *
          dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u))) y)
        fun j _ ↦ (hdiff_inv i j).fun_mul (hdiff_u4 v₁ v₂ i j)]
      have ht : ∀ j : Fin n,
          dirFDeriv v₃ (fun y ↦ (hessMat b u y)⁻¹ i j *
            dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u))) y) x =
          (if i = j then
            dirFDeriv v₃ (dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)))) x
          else 0) -
          dirFDeriv v₃ (dirFDeriv (b i) (dirFDeriv (b j) u)) x *
            dirFDeriv v₂ (dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u))) x := fun j ↦ by
        rw [dirDeriv_mul (hdiff_inv i j) (hdiff_u4 v₁ v₂ i j), hd_inv i j, hinv_id,
          Matrix.one_apply]
        split_ifs <;> ring
      simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [hrow, Finset.sum_sub_distrib]
  have hdS2 :
      dirFDeriv v₃ (fun y ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        (hessMat b u y)⁻¹ i p * (hessMat b u y)⁻¹ q j *
          dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) y *
          dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) y) x =
      (∑ a : Fin n, ∑ c : Fin n,
        dirFDeriv v₁ (dirFDeriv (b a) (dirFDeriv (b c) u)) x *
          dirFDeriv v₃ (dirFDeriv v₂ (dirFDeriv (b a) (dirFDeriv (b c) u))) x) +
      (∑ a : Fin n, ∑ c : Fin n,
        dirFDeriv v₂ (dirFDeriv (b a) (dirFDeriv (b c) u)) x *
          dirFDeriv v₃ (dirFDeriv v₁ (dirFDeriv (b a) (dirFDeriv (b c) u))) x) -
      2 * ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        dirFDeriv v₁ (dirFDeriv (b a) (dirFDeriv (b c) u)) x *
        dirFDeriv v₂ (dirFDeriv (b c) (dirFDeriv (b d) u)) x *
        dirFDeriv v₃ (dirFDeriv (b d) (dirFDeriv (b a) u)) x := by
    have h4 : ∀ i j p q : Fin n,
        dirFDeriv v₃ (fun y ↦
          (hessMat b u y)⁻¹ i p * (hessMat b u y)⁻¹ q j *
            dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) y *
            dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) y) x =
        (-dirFDeriv v₃ (dirFDeriv (b i) (dirFDeriv (b p) u)) x * (if q = j then 1 else 0) *
            dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) x *
            dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) x) +
        ((if i = p then 1 else 0) * (-dirFDeriv v₃ (dirFDeriv (b q) (dirFDeriv (b j) u)) x) *
            dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) x *
            dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) x) +
        ((if i = p then 1 else 0) * (if q = j then 1 else 0) *
            dirFDeriv v₃ (dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u))) x *
            dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) x) +
        ((if i = p then 1 else 0) * (if q = j then 1 else 0) *
            dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) x *
            dirFDeriv v₃ (dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u))) x) := by
      intro i j p q
      rw [dirDeriv_mul (((hdiff_inv i p).fun_mul (hdiff_inv q j)).fun_mul (hdiff_u3 v₂ p q))
          (hdiff_u3 v₁ i j),
        dirDeriv_mul ((hdiff_inv i p).fun_mul (hdiff_inv q j)) (hdiff_u3 v₂ p q),
        dirDeriv_mul (hdiff_inv i p) (hdiff_inv q j),
        hd_inv i p, hd_inv q j, hinv_id, Matrix.one_apply, Matrix.one_apply]
      ring
    rw [dirDeriv_sum Finset.univ
      (F := fun i y ↦ ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        (hessMat b u y)⁻¹ i p * (hessMat b u y)⁻¹ q j *
          dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) y *
          dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) y)
      fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun p _ ↦
        DifferentiableAt.fun_sum fun q _ ↦
          (((hdiff_inv i p).fun_mul (hdiff_inv q j)).fun_mul (hdiff_u3 v₂ p q)).fun_mul
            (hdiff_u3 v₁ i j)]
    have hstep : ∀ i : Fin n,
        dirFDeriv v₃ (fun y ↦ ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          (hessMat b u y)⁻¹ i p * (hessMat b u y)⁻¹ q j *
            dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) y *
            dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) y) x =
        ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          dirFDeriv v₃ (fun y ↦
            (hessMat b u y)⁻¹ i p * (hessMat b u y)⁻¹ q j *
              dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) y *
              dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) y) x := fun i ↦ by
      rw [dirDeriv_sum Finset.univ (F := fun j y ↦ ∑ p : Fin n, ∑ q : Fin n,
          (hessMat b u y)⁻¹ i p * (hessMat b u y)⁻¹ q j *
            dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) y *
            dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) y)
        fun j _ ↦ DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
          (((hdiff_inv i p).fun_mul (hdiff_inv q j)).fun_mul (hdiff_u3 v₂ p q)).fun_mul
            (hdiff_u3 v₁ i j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dirDeriv_sum Finset.univ (F := fun p y ↦ ∑ q : Fin n,
          (hessMat b u y)⁻¹ i p * (hessMat b u y)⁻¹ q j *
            dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) y *
            dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) y)
        fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
          (((hdiff_inv i p).fun_mul (hdiff_inv q j)).fun_mul (hdiff_u3 v₂ p q)).fun_mul
            (hdiff_u3 v₁ i j)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact dirDeriv_sum Finset.univ (F := fun q y ↦
          (hessMat b u y)⁻¹ i p * (hessMat b u y)⁻¹ q j *
            dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) y *
            dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) y)
        fun q _ ↦ (((hdiff_inv i p).fun_mul (hdiff_inv q j)).fun_mul (hdiff_u3 v₂ p q)).fun_mul
          (hdiff_u3 v₁ i j)
    simp_rw [hstep, h4, Finset.sum_add_distrib]
    have hsym_u3 : ∀ (w : E) (a c : Fin n),
        dirFDeriv w (dirFDeriv (b a) (dirFDeriv (b c) u)) x =
        dirFDeriv w (dirFDeriv (b c) (dirFDeriv (b a) u)) x := fun w a c ↦
      dirDeriv_congr_of_eventuallyEq ((hu.eventually (by norm_num)).mono fun y hy ↦
        dirDeriv_comm (hy.of_le (by norm_num)))
    have hT1 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          -dirFDeriv v₃ (dirFDeriv (b i) (dirFDeriv (b p) u)) x * (if q = j then 1 else 0) *
            dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) x *
            dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) x) =
        -∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          dirFDeriv v₁ (dirFDeriv (b a) (dirFDeriv (b c) u)) x *
          dirFDeriv v₂ (dirFDeriv (b c) (dirFDeriv (b d) u)) x *
          dirFDeriv v₃ (dirFDeriv (b d) (dirFDeriv (b a) u)) x := by
      have hsimp :
          (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
            -dirFDeriv v₃ (dirFDeriv (b i) (dirFDeriv (b p) u)) x * (if q = j then 1 else 0) *
              dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) x *
              dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) x) =
          -∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
            dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) x *
            dirFDeriv v₂ (dirFDeriv (b j) (dirFDeriv (b p) u)) x *
            dirFDeriv v₃ (dirFDeriv (b p) (dirFDeriv (b i) u)) x := by
        simp_rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun p _ ↦ ?_
        have hq :
            (∑ q : Fin n,
              -dirFDeriv v₃ (dirFDeriv (b i) (dirFDeriv (b p) u)) x * (if q = j then 1 else 0) *
                dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) x *
                dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) x) =
            -dirFDeriv v₃ (dirFDeriv (b i) (dirFDeriv (b p) u)) x *
              dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b j) u)) x *
              dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) x := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro q _ hqj; simp [hqj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hq, hsym_u3 v₂ p j, hsym_u3 v₃ i p]; ring
      exact hsimp
    have hT2 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          (if i = p then 1 else 0) * (-dirFDeriv v₃ (dirFDeriv (b q) (dirFDeriv (b j) u)) x) *
            dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) x *
            dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) x) =
        -∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          dirFDeriv v₁ (dirFDeriv (b a) (dirFDeriv (b c) u)) x *
          dirFDeriv v₂ (dirFDeriv (b c) (dirFDeriv (b d) u)) x *
          dirFDeriv v₃ (dirFDeriv (b d) (dirFDeriv (b a) u)) x := by
      have h1 :
          (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
            (if i = p then 1 else 0) * (-dirFDeriv v₃ (dirFDeriv (b q) (dirFDeriv (b j) u)) x) *
              dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) x *
              dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) x) =
          -∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin n,
            dirFDeriv v₁ (dirFDeriv (b j) (dirFDeriv (b i) u)) x *
            dirFDeriv v₂ (dirFDeriv (b i) (dirFDeriv (b q) u)) x *
            dirFDeriv v₃ (dirFDeriv (b q) (dirFDeriv (b j) u)) x := by
        simp_rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [ite_true, one_mul, hsym_u3 v₁ i j]; ring
        · intro p _ hpi; simp [Ne.symm hpi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [h1]
      congr 1
      rw [Finset.sum_comm]
    have hT3 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          (if i = p then 1 else 0) * (if q = j then 1 else 0) *
            dirFDeriv v₃ (dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u))) x *
            dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u)) x) =
        ∑ a : Fin n, ∑ c : Fin n,
          dirFDeriv v₁ (dirFDeriv (b a) (dirFDeriv (b c) u)) x *
            dirFDeriv v₃ (dirFDeriv v₂ (dirFDeriv (b a) (dirFDeriv (b c) u))) x := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro q _ hqj; simp [hqj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro p _ hpi; simp [Ne.symm hpi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hT4 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          (if i = p then 1 else 0) * (if q = j then 1 else 0) *
            dirFDeriv v₂ (dirFDeriv (b p) (dirFDeriv (b q) u)) x *
            dirFDeriv v₃ (dirFDeriv v₁ (dirFDeriv (b i) (dirFDeriv (b j) u))) x) =
        ∑ a : Fin n, ∑ c : Fin n,
          dirFDeriv v₂ (dirFDeriv (b a) (dirFDeriv (b c) u)) x *
            dirFDeriv v₃ (dirFDeriv v₁ (dirFDeriv (b a) (dirFDeriv (b c) u))) x := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro q _ hqj; simp [hqj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro p _ hpi; simp [Ne.symm hpi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hT1, hT2, hT3, hT4]
    ring
  rw [hdS1, hdS2] at h3
  linarith

end MongeAmpereDerivatives

section SpectralLowerBound

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Spectral lower bound on a symmetric positive-definite operator `H : E →L[ℝ] E` from a
uniform upper bound `Λ` and a determinant lower bound `d`. -/
theorem hessian_lower_bound_of_upper_and_det (hn : 1 ≤ n)
    {H : E →L[ℝ] E} (hSym : H.toLinearMap.IsSymmetric)
    (hPos : ∀ w : E, w ≠ 0 → 0 < ⟪H w, w⟫_ℝ)
    {Λ d : ℝ} (hΛ : 0 < Λ) (hUp : ∀ w : E, ⟪H w, w⟫_ℝ ≤ Λ * ‖w‖ ^ 2)
    (_hd : 0 < d) (hDet : d ≤ H.det) (w : E) :
    (d / Λ ^ (n - 1)) * ‖w‖ ^ 2 ≤ ⟪H w, w⟫_ℝ := by
  have hHerm : (coordMatrix H).IsHermitian := (coordMatrix_isHermitian_iff H).mpr hSym
  let b : OrthonormalBasis (Fin n) ℝ E := hHerm.eigenvectorBasis
  let ev : Fin n → ℝ := hHerm.eigenvalues
  have hHb : ∀ i : Fin n, H (b i) = ev i • b i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    ext j
    have h1 := congrFun (hHerm.mulVec_eigenvectorBasis i) j
    have h2 := coordMatrix_mulVec H (b i) j
    simpa [b, ev] using h2.symm.trans h1
  have hev_pos : ∀ i, 0 < ev i := fun i ↦ by
    have h1 : ⟪H (b i), b i⟫_ℝ = ev i := by
      rw [hHb i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    rw [← h1]
    exact hPos (b i) (by intro h0; have := b.orthonormal.1 i; simp [h0] at this)
  have hev_le : ∀ i, ev i ≤ Λ := fun i ↦ by
    have h1 : ⟪H (b i), b i⟫_ℝ = ev i := by
      rw [hHb i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    have h2 := hUp (b i)
    rw [h1, b.orthonormal.1 i] at h2
    linarith
  have hprod : d ≤ ∏ i : Fin n, ev i := by
    rw [det_toLinearMap_eq_coordMatrix_det, hHerm.det_eq_prod_eigenvalues] at hDet
    simpa [ev] using hDet
  have hev_low : ∀ i : Fin n, d / Λ ^ (n - 1) ≤ ev i := fun i ↦ by
    have hsplit : ∏ j : Fin n, ev j = ev i * ∏ j ∈ Finset.univ.erase i, ev j :=
      (Finset.mul_prod_erase Finset.univ ev (Finset.mem_univ i)).symm
    have hcard : (Finset.univ.erase i).card = n - 1 := by
      have h1 := Finset.card_erase_add_one (Finset.mem_univ i)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hrest_le : ∏ j ∈ Finset.univ.erase i, ev j ≤ Λ ^ (n - 1) := by
      have hpow : ∀ s : Finset (Fin n), ∏ j ∈ s, ev j ≤ Λ ^ s.card := by
        intro s
        refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact mul_le_mul (hev_le a) ih (Finset.prod_nonneg fun j _ ↦ (hev_pos j).le) hΛ.le
      rw [← hcard]
      exact hpow (Finset.univ.erase i)
    have hmul : d ≤ ev i * Λ ^ (n - 1) := by
      calc d ≤ ∏ j : Fin n, ev j := hprod
        _ = ev i * ∏ j ∈ Finset.univ.erase i, ev j := hsplit
        _ ≤ ev i * Λ ^ (n - 1) := mul_le_mul_of_nonneg_left hrest_le (hev_pos i).le
    exact (div_le_iff₀ (pow_pos hΛ _)).mpr hmul
  have hquad : ⟪H w, w⟫_ℝ = ∑ i : Fin n, ev i * ⟪b i, w⟫_ℝ ^ 2 := by
    calc ⟪H w, w⟫_ℝ
        = ⟪H (∑ i : Fin n, ⟪b i, w⟫_ℝ • b i), w⟫_ℝ := by rw [b.sum_repr']
      _ = ∑ i : Fin n, ev i * ⟪b i, w⟫_ℝ ^ 2 := by
          rw [map_sum, sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, real_inner_smul_left, hHb i, real_inner_smul_left]
          ring
  have hnorm : ‖w‖ ^ 2 = ∑ i : Fin n, ⟪b i, w⟫_ℝ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right w).symm
  rw [hquad, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hev_low i) (sq_nonneg _)

end SpectralLowerBound

end TauCeti
