module

public import PaperLib.Analysis.PDE.ParabolicContinuation.Defs
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.PDE.Parabolic.Holder.Operator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.NonDivergence

/-!
# Maximum Principle, A Priori Bounds, and Uniqueness for Nonlinear Parabolic IBVPs

standard Lean axioms Dirichlet parabolic maximum principle, exponential a priori bounds, linear
uniqueness in
`ParabolicC2HolderSpace`, and local-in-time continuation uniqueness for smooth autonomous fully
nonlinear uniformly parabolic initial-boundary value problems on arbitrary open bounded domains
`Q ⊆ EuclideanSpace ℝ (Fin n)` with non-convex 2-jet domains `Ω_jet`.

## Main declarations

* `TauCeti.PDE.parabolic_dirichlet_max_principle_nonpos`: weak Dirichlet parabolic maximum
  principle on `closure Q × [t₀, t₁]` for degenerate-elliptic non-divergence operators with
  one-sided time derivatives (`HasDerivWithinAt`) and `c ≤ M_c`.
* `TauCeti.PDE.parabolic_dirichlet_le_exp_bound` and
  `TauCeti.PDE.parabolic_dirichlet_abs_bound`: one-sided and two-sided exponential a priori bounds
  `|w(x, t)| ≤ exp(max M_c 0 · (t - t₀)) · (M_bdy + (t - t₀) · M_rhs)`.
* `TauCeti.PDE.linear_parabolicC2_dirichlet_unique`: uniqueness for linear Dirichlet parabolic
  IBVPs in `TauCeti.ParabolicC2HolderSpace`.
* `TauCeti.PDE.smooth_nonlinear_parabolic_unique`: uniqueness for smooth solutions of autonomous
  nonlinear parabolic Dirichlet IBVPs without assuming convexity of `Ω_jet`, proved via
  connectedness in time, compact jet tubes, Hadamard linearization on `[0, 1]`, and the
  Dirichlet maximum principle.
* `TauCeti.PDE.smooth_nonlinear_parabolic_unique_reaction_ball_fin1` and
  `TauCeti.PDE.smooth_nonlinear_parabolic_unique_paraboloid_ball_fin2`: proved in Lean with standard
  axioms, positive
  witnesses in dimensions `n = 1` and `n = 2`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology PaperLib.Analysis.PDE
open ParabolicC2HolderSpace ParabolicSpaceTime
open scoped ContDiff Matrix.Norms.Elementwise NNReal

variable {n : ℕ}

/-! ### Dirichlet parabolic maximum principle and exponential a priori bounds -/
section LinearMaximumPrinciple

private lemma inner_gradient_eq_fderiv (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ v (gradient f x) = fderiv ℝ f x v := by
  rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]

private lemma gradient_sub_const_eq (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ f y - c) x = gradient f x := by
  ext i
  rw [gradient_apply_eq_fderiv, gradient_apply_eq_fderiv, fderiv_sub_const]

private lemma hessianMatrix_sub_const_eq (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (fun y ↦ f y - c) x = hessianMatrix f x := by
  have h1 : fderiv ℝ (fun y ↦ f y - c) = fderiv ℝ f := funext fun y ↦ fderiv_sub_const c
  ext i j
  rw [hessianMatrix_apply, hessianMatrix_apply, h1]

/-- **Dirichlet parabolic weak maximum principle on an open bounded spatial domain.**
Let `Q ⊆ ℝⁿ` be open and bounded, `t₀ < t₁`, and let `a` have nonnegative quadratic form and
`c ≤ M_c` on `Q × (t₀, t₁]`. If `w` is continuous on `closure Q × [t₀, t₁]`, spatially `C²` and
time-differentiable within `[t₀, t₁]` on `Q × (t₀, t₁]` with
`∂_t w - ∑ i j, a_{ij} D²_{ij} w - ⟪b, ∇w⟫ - c w ≤ 0`, and `w ≤ 0` on the parabolic boundary
`(closure Q × {t₀}) ∪ (frontier Q × [t₀, t₁])`, then `w ≤ 0` on `closure Q × [t₀, t₁]`. -/
theorem parabolic_dirichlet_max_principle_nonpos
    {Q : Set (EuclideanSpace ℝ (Fin n))} {t₀ t₁ M_c : ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {w dt_w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hQ_open : IsOpen Q) (hQ_bdd : Bornology.IsBounded Q)
    (ha : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁, ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ (a x t).toQuadraticForm' ξ)
    (hc : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁, c x t ≤ M_c)
    (hw_cont : ContinuousOn (uncurry w) (closure Q ×ˢ Icc t₀ t₁))
    (hw_c2 : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁, ContDiffAt ℝ 2 (fun y ↦ w y t) x)
    (hw_dt : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁, HasDerivWithinAt (w x) (dt_w x t) (Icc t₀ t₁) t)
    (hw_init : ∀ x ∈ closure Q, w x t₀ ≤ 0)
    (hw_lat : ∀ x ∈ frontier Q, ∀ t ∈ Icc t₀ t₁, w x t ≤ 0)
    (hw_sub : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁,
      dt_w x t - (∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ w y t) x i j) -
        inner ℝ (b x t) (gradient (fun y ↦ w y t) x) - c x t * w x t ≤ 0) :
    ∀ x ∈ closure Q, ∀ t ∈ Icc t₀ t₁, w x t ≤ 0 := by
  intro x hx t ht_mem
  rcases eq_or_lt_of_le ht_mem.1 with rfl | ht_pos
  · exact hw_init x hx
  set K : ℝ := max M_c 0 + 1
  have hK_gt : M_c < K := by dsimp only [K]; linarith [le_max_left M_c 0]
  have hS_comp : IsCompact (closure Q ×ˢ Icc t₀ t₁) :=
    hQ_bdd.isCompact_closure.prod isCompact_Icc
  -- Show `exp(-K(t - t₀)) w(x, t) ≤ ε(t - t₀)` for every `ε > 0`, then let `ε → 0⁺`.
  suffices hscaled : Real.exp (-K * (t - t₀)) * w x t ≤ 0 from
    nonpos_of_mul_nonpos_right hscaled (Real.exp_pos _)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := δ / (t - t₀)
  have hε : 0 < ε := div_pos hδ (sub_pos.mpr ht_pos)
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y s ↦ Real.exp (-K * (s - t₀)) * w y s - ε * (s - t₀)
  have hv_cont : ContinuousOn (uncurry v) (closure Q ×ˢ Icc t₀ t₁) := by
    have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        Real.exp (-K * (p.2 - t₀))) (closure Q ×ˢ Icc t₀ t₁) := by
      fun_prop
    have h2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ε * (p.2 - t₀)) (closure Q ×ˢ Icc t₀ t₁) := by
      fun_prop
    exact (h1.mul hw_cont).sub h2
  obtain ⟨⟨x₀, t_max⟩, hmax_mem, hmax⟩ :=
    hS_comp.exists_isMaxOn ⟨(x, t), hx, ht_mem⟩ hv_cont
  have hv_le : v x t ≤ v x₀ t_max :=
    hmax (show (x, t) ∈ closure Q ×ˢ Icc t₀ t₁ from ⟨hx, ht_mem⟩)
  suffices hv_nonpos : v x₀ t_max ≤ 0 by
    have hxt : v x t ≤ 0 := hv_le.trans hv_nonpos
    dsimp only [v, ε] at hxt
    rw [div_mul_cancel₀ _ (sub_pos.mpr ht_pos).ne'] at hxt
    linarith
  by_contra hpos
  push Not at hpos
  -- Rule out the initial boundary `t_max = t₀`.
  have ht_max_gt : t₀ < t_max := by
    rcases eq_or_lt_of_le hmax_mem.2.1 with h0 | hlt
    · exfalso
      have h0' : t_max = t₀ := h0.symm
      have hle0 : v x₀ t_max ≤ 0 := by
        simpa [v, h0'] using hw_init x₀ hmax_mem.1
      linarith
    · exact hlt
  have ht_max_Ioc : t_max ∈ Ioc t₀ t₁ := ⟨ht_max_gt, hmax_mem.2.2⟩
  -- Rule out the lateral boundary `x₀ ∈ frontier Q`, hence `x₀ ∈ Q`.
  have hx₀_not_fr : x₀ ∉ frontier Q := by
    intro hfr
    have hw_le : w x₀ t_max ≤ 0 := hw_lat x₀ hfr t_max hmax_mem.2
    have h1 : Real.exp (-K * (t_max - t₀)) * w x₀ t_max ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hw_le
    have h2 : 0 ≤ ε * (t_max - t₀) := mul_nonneg hε.le (sub_nonneg.mpr hmax_mem.2.1)
    dsimp only [v] at hpos
    linarith
  have hx₀_Q : x₀ ∈ Q := by
    rw [← hQ_open.interior_eq]
    by_contra hnot
    exact hx₀_not_fr ⟨hmax_mem.1, hnot⟩
  -- Positivity of `w x₀ t_max`.
  have hw_pos : 0 < w x₀ t_max := by
    have h2 : 0 < ε * (t_max - t₀) := mul_pos hε (sub_pos.mpr ht_max_gt)
    dsimp only [v] at hpos
    have h1 : 0 < Real.exp (-K * (t_max - t₀)) * w x₀ t_max := by linarith
    exact pos_of_mul_pos_right h1 (Real.exp_pos _).le
  -- Spatial local maximum at `x₀`: vanishing gradient and nonpositive principal part.
  have hloc : IsLocalMax (fun y ↦ w y t_max) x₀ := by
    refine Filter.mem_of_superset (hQ_open.mem_nhds hx₀_Q) fun y hy ↦ ?_
    have hvy : v y t_max ≤ v x₀ t_max :=
      hmax (show (y, t_max) ∈ closure Q ×ˢ Icc t₀ t₁ from ⟨subset_closure hy, hmax_mem.2⟩)
    dsimp only [v] at hvy
    exact le_of_mul_le_mul_left (by linarith) (Real.exp_pos (-K * (t_max - t₀)))
  have hgrad_zero : gradient (fun y ↦ w y t_max) x₀ = 0 := by
    ext i
    rw [gradient_apply_eq_fderiv, hloc.fderiv_eq_zero]
    simp
  have hprin_nonpos :
      ∑ i, ∑ j, a x₀ t_max i j * hessianMatrix (fun y ↦ w y t_max) x₀ i j ≤ 0 := by
    simp_rw [hessianMatrix_apply]
    exact sum_mul_fderiv_fderiv_nonpos_of_isLocalMax (ha x₀ hx₀_Q t_max ht_max_Ioc)
      (hw_c2 x₀ hx₀_Q t_max ht_max_Ioc) hloc
  -- Left time-derivative test at `t_max ∈ (t₀, t₁]`.
  have hv_dt : HasDerivWithinAt (v x₀)
      (Real.exp (-K * (t_max - t₀)) * (dt_w x₀ t_max - K * w x₀ t_max) - ε)
      (Icc t₀ t₁) t_max := by
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ -K * (s - t₀)) (-K) (Icc t₀ t₁) t_max := by
      simpa using (((hasDerivWithinAt_id t_max (Icc t₀ t₁)).sub_const t₀).const_mul (-K))
    have hexp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-K * (s - t₀)))
        (Real.exp (-K * (t_max - t₀)) * (-K)) (Icc t₀ t₁) t_max := hlin.exp
    have hprod := hexp.mul (hw_dt x₀ hx₀_Q t_max ht_max_Ioc)
    have hsub := hprod.sub (by
      simpa using ((hasDerivWithinAt_id t_max (Icc t₀ t₁)).sub_const t₀).const_mul ε)
    refine hsub.congr_deriv ?_
    ring
  have hIcc_mem : Icc t₀ t₁ ∈ 𝓝[Iio t_max] t_max :=
    mem_nhdsWithin.mpr ⟨Ioi t₀, isOpen_Ioi, ht_max_gt, fun s ⟨hs1, hs2⟩ ↦
      ⟨hs1.le, hs2.le.trans hmax_mem.2.2⟩⟩
  have hv_dt_lt : HasDerivWithinAt (v x₀)
      (Real.exp (-K * (t_max - t₀)) * (dt_w x₀ t_max - K * w x₀ t_max) - ε)
      (Iio t_max) t_max := hv_dt.mono_of_mem_nhdsWithin hIcc_mem
  have htend : Tendsto (slope (v x₀) t_max) (𝓝[Iio t_max] t_max)
      (𝓝 (Real.exp (-K * (t_max - t₀)) * (dt_w x₀ t_max - K * w x₀ t_max) - ε)) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hv_dt_lt
    rwa [Set.sdiff_singleton_eq_self (notMem_Iio.mpr le_rfl)] at h
  have hslope_nonneg : ∀ᶠ s in 𝓝[Iio t_max] t_max, 0 ≤ slope (v x₀) t_max s := by
    filter_upwards [hIcc_mem, self_mem_nhdsWithin] with s hs_Icc hs_lt
    rw [slope_def_field]
    have hnum : v x₀ s - v x₀ t_max ≤ 0 :=
      sub_nonpos.mpr (hmax (show (x₀, s) ∈ closure Q ×ˢ Icc t₀ t₁ from ⟨hmax_mem.1, hs_Icc⟩))
    have hden : s - t_max < 0 := sub_neg.mpr hs_lt
    exact div_nonneg_of_nonpos hnum hden.le
  have hdt_nonneg : 0 ≤ Real.exp (-K * (t_max - t₀)) * (dt_w x₀ t_max - K * w x₀ t_max) - ε :=
    ge_of_tendsto htend hslope_nonneg
  have hdt_gt : K * w x₀ t_max < dt_w x₀ t_max := by
    have h1 : 0 < Real.exp (-K * (t_max - t₀)) * (dt_w x₀ t_max - K * w x₀ t_max) := by linarith
    have h2 : 0 < dt_w x₀ t_max - K * w x₀ t_max := pos_of_mul_pos_right h1 (Real.exp_pos _).le
    linarith
  have hc_lt : c x₀ t_max * w x₀ t_max < K * w x₀ t_max :=
    mul_lt_mul_of_pos_right ((hc x₀ hx₀_Q t_max ht_max_Ioc).trans_lt hK_gt) hw_pos
  have hsub := hw_sub x₀ hx₀_Q t_max ht_max_Ioc
  rw [hgrad_zero, inner_zero_right] at hsub
  linarith

/-- **One-sided exponential a priori bound for Dirichlet parabolic subsolutions.**
If `w ≤ M_bdy` on the parabolic boundary and `P w ≤ M_rhs` on `Q × (t₀, t₁]` (with
`0 ≤ M_bdy`, `0 ≤ M_rhs`, degenerate-elliptic `a`, and `c ≤ M_c`), then
`w(x, t) ≤ exp(max M_c 0 · (t - t₀)) · (M_bdy + (t - t₀) · M_rhs)` on `closure Q × [t₀, t₁]`. -/
theorem parabolic_dirichlet_le_exp_bound
    {Q : Set (EuclideanSpace ℝ (Fin n))} {t₀ t₁ M_c M_bdy M_rhs : ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {w dt_w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hQ_open : IsOpen Q) (hQ_bdd : Bornology.IsBounded Q)
    (ha : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁, ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ (a x t).toQuadraticForm' ξ)
    (hc : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁, c x t ≤ M_c)
    (hM_bdy : 0 ≤ M_bdy) (hM_rhs : 0 ≤ M_rhs)
    (hw_cont : ContinuousOn (uncurry w) (closure Q ×ˢ Icc t₀ t₁))
    (hw_c2 : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁, ContDiffAt ℝ 2 (fun y ↦ w y t) x)
    (hw_dt : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁, HasDerivWithinAt (w x) (dt_w x t) (Icc t₀ t₁) t)
    (hw_init : ∀ x ∈ closure Q, w x t₀ ≤ M_bdy)
    (hw_lat : ∀ x ∈ frontier Q, ∀ t ∈ Icc t₀ t₁, w x t ≤ M_bdy)
    (hw_sub : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁,
      dt_w x t - (∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ w y t) x i j) -
        inner ℝ (b x t) (gradient (fun y ↦ w y t) x) - c x t * w x t ≤ M_rhs) :
    ∀ x ∈ closure Q, ∀ t ∈ Icc t₀ t₁,
      w x t ≤ Real.exp (max M_c 0 * (t - t₀)) * (M_bdy + (t - t₀) * M_rhs) := by
  set γ : ℝ := max M_c 0
  have hγ_nonneg : 0 ≤ γ := le_max_right M_c 0
  have hMc_le : M_c ≤ γ := le_max_left M_c 0
  let φ : ℝ → ℝ := fun s ↦ Real.exp (γ * (s - t₀)) * (M_bdy + (s - t₀) * M_rhs)
  let φ' : ℝ → ℝ := fun s ↦ γ * φ s + Real.exp (γ * (s - t₀)) * M_rhs
  let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ w y s - φ s
  let dt_u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ dt_w y s - φ' s
  have hφ_deriv : ∀ s, HasDerivWithinAt φ (φ' s) (Icc t₀ t₁) s := fun s ↦ by
    have h1 : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (γ * (r - t₀)))
        (Real.exp (γ * (s - t₀)) * γ) (Icc t₀ t₁) s := by
      simpa using (((hasDerivWithinAt_id s (Icc t₀ t₁)).sub_const t₀).const_mul γ).exp
    have h2 : HasDerivWithinAt (fun r : ℝ ↦ M_bdy + (r - t₀) * M_rhs)
        M_rhs (Icc t₀ t₁) s := by
      simpa using
        (((hasDerivWithinAt_id s (Icc t₀ t₁)).sub_const t₀).mul_const M_rhs).const_add M_bdy
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [φ, φ']
    ring
  have hφ_ge : ∀ s ∈ Icc t₀ t₁, M_bdy ≤ φ s := fun s hs ↦ by
    have hexp : 1 ≤ Real.exp (γ * (s - t₀)) :=
      Real.one_le_exp (mul_nonneg hγ_nonneg (sub_nonneg.mpr hs.1))
    have hlin : M_bdy ≤ M_bdy + (s - t₀) * M_rhs := by
      nlinarith [sub_nonneg.mpr hs.1]
    dsimp only [φ]
    nlinarith
  have hu_le := parabolic_dirichlet_max_principle_nonpos (w := u) (dt_w := dt_u)
    hQ_open hQ_bdd ha hc
    (hw_cont.sub (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      φ p.2).continuousOn)
    (fun x hx t ht_mem ↦ (hw_c2 x hx t ht_mem).sub contDiffAt_const)
    (fun x hx t ht_mem ↦ (hw_dt x hx t ht_mem).sub (hφ_deriv t))
    (fun x hx ↦ by
      dsimp only [u, φ]
      rw [sub_self, mul_zero, Real.exp_zero, one_mul, zero_mul, add_zero]
      exact sub_nonpos.mpr (hw_init x hx))
    (fun x hx t ht_mem ↦ sub_nonpos.mpr ((hw_lat x hx t ht_mem).trans (hφ_ge t ht_mem)))
    (fun x hx t ht_mem ↦ by
      have hgrad : gradient (fun y ↦ u y t) x = gradient (fun y ↦ w y t) x :=
        gradient_sub_const_eq (fun y ↦ w y t) (φ t) x
      have hhess : hessianMatrix (fun y ↦ u y t) x = hessianMatrix (fun y ↦ w y t) x :=
        hessianMatrix_sub_const_eq (fun y ↦ w y t) (φ t) x
      rw [hgrad, hhess]
      have h1 : 0 ≤ (γ - c x t) * φ t :=
        mul_nonneg (sub_nonneg.mpr ((hc x hx t ht_mem).trans hMc_le))
          (hM_bdy.trans (hφ_ge t (Ioc_subset_Icc_self ht_mem)))
      have hexp : 1 ≤ Real.exp (γ * (t - t₀)) :=
        Real.one_le_exp (mul_nonneg hγ_nonneg (sub_nonneg.mpr ht_mem.1.le))
      have h2 : M_rhs ≤ Real.exp (γ * (t - t₀)) * M_rhs := by nlinarith
      have hsub := hw_sub x hx t ht_mem
      dsimp only [u, dt_u, φ']
      linarith)
  intro x hx t ht_mem
  exact sub_nonpos.mp (hu_le x hx t ht_mem)

/-- **Two-sided exponential a priori bound for Dirichlet parabolic equations.**
Under `|w| ≤ M_bdy` on `(closure Q × {t₀}) ∪ (frontier Q × [t₀, t₁])` and `|P w| ≤ M_rhs` on
`Q × (t₀, t₁]` (with `0 ≤ M_bdy`, `0 ≤ M_rhs`, degenerate-elliptic `a`, and `c ≤ M_c`), we have
`|w(x, t)| ≤ exp(max M_c 0 · (t - t₀)) · (M_bdy + (t - t₀) · M_rhs)` on `closure Q × [t₀, t₁]`. -/
theorem parabolic_dirichlet_abs_bound
    {Q : Set (EuclideanSpace ℝ (Fin n))} {t₀ t₁ M_c M_bdy M_rhs : ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {w dt_w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hQ_open : IsOpen Q) (hQ_bdd : Bornology.IsBounded Q)
    (ha : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁, ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ (a x t).toQuadraticForm' ξ)
    (hc : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁, c x t ≤ M_c)
    (hM_bdy : 0 ≤ M_bdy) (hM_rhs : 0 ≤ M_rhs)
    (hw_cont : ContinuousOn (uncurry w) (closure Q ×ˢ Icc t₀ t₁))
    (hw_c2 : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁, ContDiffAt ℝ 2 (fun y ↦ w y t) x)
    (hw_dt : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁, HasDerivWithinAt (w x) (dt_w x t) (Icc t₀ t₁) t)
    (hw_init : ∀ x ∈ closure Q, |w x t₀| ≤ M_bdy)
    (hw_lat : ∀ x ∈ frontier Q, ∀ t ∈ Icc t₀ t₁, |w x t| ≤ M_bdy)
    (hw_rhs : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁,
      |dt_w x t - (∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ w y t) x i j) -
        inner ℝ (b x t) (gradient (fun y ↦ w y t) x) - c x t * w x t| ≤ M_rhs) :
    ∀ x ∈ closure Q, ∀ t ∈ Icc t₀ t₁,
      |w x t| ≤ Real.exp (max M_c 0 * (t - t₀)) * (M_bdy + (t - t₀) * M_rhs) := by
  have hpos := parabolic_dirichlet_le_exp_bound hQ_open hQ_bdd ha hc hM_bdy hM_rhs hw_cont hw_c2
    hw_dt (fun x hx ↦ (abs_le.mp (hw_init x hx)).2)
    (fun x hx t ht_mem ↦ (abs_le.mp (hw_lat x hx t ht_mem)).2)
    (fun x hx t ht_mem ↦ (abs_le.mp (hw_rhs x hx t ht_mem)).2)
  have hneg := parabolic_dirichlet_le_exp_bound (w := fun y s ↦ -w y s)
    (dt_w := fun y s ↦ -dt_w y s) hQ_open hQ_bdd ha hc hM_bdy hM_rhs
    (hw_cont.neg.congr fun _ _ ↦ rfl)
    (fun x hx t ht_mem ↦ (hw_c2 x hx t ht_mem).neg)
    (fun x hx t ht_mem ↦ (hw_dt x hx t ht_mem).neg)
    (fun x hx ↦ neg_le.mp (abs_le.mp (hw_init x hx)).1)
    (fun x hx t ht_mem ↦ neg_le.mp (abs_le.mp (hw_lat x hx t ht_mem)).1)
    (fun x hx t ht_mem ↦ by
      have hgrad : gradient (fun y ↦ -w y t) x = -gradient (fun y ↦ w y t) x :=
        TauCeti.gradient_neg
      have hhess : hessianMatrix (fun y ↦ -w y t) x = -hessianMatrix (fun y ↦ w y t) x :=
        hessianMatrix_neg (fun y ↦ w y t) x
      rw [hgrad, hhess, inner_neg_right]
      have hsum : (∑ i, ∑ j, a x t i j * (-hessianMatrix (fun y ↦ w y t) x) i j) =
          -(∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ w y t) x i j) := by
        simp [Matrix.neg_apply, Finset.sum_neg_distrib]
      rw [hsum]
      linarith [(abs_le.mp (hw_rhs x hx t ht_mem)).1])
  intro x hx t ht_mem
  exact abs_le.mpr ⟨neg_le.mp (hneg x hx t ht_mem), hpos x hx t ht_mem⟩

end LinearMaximumPrinciple

/-! ### Linear Dirichlet uniqueness in `ParabolicC2HolderSpace` -/
section LinearParabolicC2

/-- **Uniqueness for linear Dirichlet parabolic IBVPs in `ParabolicC2HolderSpace`.**
If `w ∈ ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht` solves the homogeneous linear
parabolic equation on `Q × (t₀, t₁]` with degenerate-elliptic `a` and `c ≤ M_c`, and vanishes on
`(closure Q × {t₀}) ∪ (frontier Q × [t₀, t₁])`, then `w` vanishes identically on
`closure Q × [t₀, t₁]`. -/
theorem linear_parabolicC2_dirichlet_unique
    {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {t₀ t₁ M_c : ℝ} {ht : t₀ < t₁}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hQ_open : IsOpen Q) (hQ_bdd : Bornology.IsBounded Q)
    (ha : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁, ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ (a x t).toQuadraticForm' ξ)
    (hc : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁, c x t ≤ M_c)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht)
    (hpde : ∀ x ∈ Q, ∀ t : Icc t₀ t₁, t.val ∈ Ioc t₀ t₁ →
      timeDerivL w (slabMk x t) -
        (∑ i, ∑ j, a x t.val i j * spatialSecondFDerivL w (slabMk x t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        spatialFDerivL w (slabMk x t) (b x t.val) - c x t.val * w (slabMk x t) = 0)
    (hinit : ∀ x ∈ closure Q, w (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) = 0)
    (hlat : ∀ x ∈ frontier Q, ∀ t : Icc t₀ t₁, w (slabMk x t) = 0) :
    ∀ x ∈ closure Q, ∀ t : Icc t₀ t₁, w (slabMk x t) = 0 := by
  let W : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := timeExtension ht.le w
  let dt_W : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := timeExtension ht.le (timeDerivL w)
  have hW_cont : ContinuousOn (uncurry W) (closure Q ×ˢ Icc t₀ t₁) := by
    have hcont := (continuous_timeExtension ht.le (valueL w).continuous).comp continuous_swap
    exact hcont.continuousOn
  have hW_slice : ∀ t : Icc t₀ t₁, (fun y ↦ W y t.val) = fun y ↦ w (slabMk y t) := fun t ↦
    funext fun y ↦ timeExtension_of_mem ht.le w y t
  have hbound := parabolic_dirichlet_abs_bound (w := W) (dt_w := dt_W) (M_bdy := 0) (M_rhs := 0)
    hQ_open hQ_bdd ha hc le_rfl le_rfl hW_cont
    (fun x _ t ht_mem ↦ by
      let t' : Icc t₀ t₁ := ⟨t, Ioc_subset_Icc_self ht_mem⟩
      rw [hW_slice t']
      exact (w.contDiff_spatialSlice t').contDiffAt)
    (fun x _ t ht_mem ↦ by
      let t' : Icc t₀ t₁ := ⟨t, Ioc_subset_Icc_self ht_mem⟩
      have hdt_val : dt_W x t = timeDerivL w (slabMk x t') :=
        timeExtension_of_mem ht.le (timeDerivL w) x t'
      rw [hdt_val]
      exact w.hasTimeDerivWithinAt x t')
    (fun x hx ↦ by
      have hval : W x t₀ = w (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) :=
        timeExtension_of_mem ht.le w x ⟨t₀, left_mem_Icc.mpr ht.le⟩
      rw [hval, hinit x hx, abs_zero])
    (fun x hx t ht_mem ↦ by
      let t' : Icc t₀ t₁ := ⟨t, ht_mem⟩
      have hval : W x t = w (slabMk x t') := timeExtension_of_mem ht.le w x t'
      rw [hval, hlat x hx t', abs_zero])
    (fun x hx t ht_mem ↦ by
      let t' : Icc t₀ t₁ := ⟨t, Ioc_subset_Icc_self ht_mem⟩
      have hval : W x t = w (slabMk x t') := timeExtension_of_mem ht.le w x t'
      have hdt_val : dt_W x t = timeDerivL w (slabMk x t') :=
        timeExtension_of_mem ht.le (timeDerivL w) x t'
      have hgrad : inner ℝ (b x t) (gradient (fun y ↦ W y t) x) =
          spatialFDerivL w (slabMk x t') (b x t) := by
        rw [hW_slice t', inner_gradient_eq_fderiv, w.fderiv_eq]
      have hhess : ∀ i j, hessianMatrix (fun y ↦ W y t) x i j =
          spatialSecondFDerivL w (slabMk x t') (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) := fun i j ↦ by
        rw [hW_slice t', hessianMatrix_apply, w.fderiv_fderiv_eq]
      simp_rw [hhess]
      rw [hdt_val, hgrad, hval, hpde x hx t' ht_mem, abs_zero])
  intro x hx t
  have h0 := hbound x hx t.val t.property
  rw [mul_zero, add_zero, mul_zero, abs_nonpos_iff] at h0
  dsimp only [W] at h0
  rwa [timeExtension_of_mem ht.le w x t] at h0

end LinearParabolicC2

/-! ### Uniqueness for smooth autonomous nonlinear parabolic Dirichlet IBVPs -/
section NonlinearUniqueness

private abbrev JetSpace (n : ℕ) :=
  EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ

private def jetMap (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : JetSpace n :=
  (p.1, u p.1 p.2, gradient (fun y ↦ u y p.2) p.1, hessianMatrix (fun y ↦ u y p.2) p.1)

private lemma hasFDerivAt_spatialSlice_of_contDiffAt
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (x, t)) :
    HasFDerivAt (fun y ↦ u y t)
      ((fderiv ℝ (uncurry u) (x, t)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
      x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  exact (hu.differentiableAt (by decide)).hasFDerivAt.comp x h1

private lemma gradient_spatialSlice_eq_fderiv_uncurry
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (x, t)) (i : Fin n) :
    gradient (fun y ↦ u y t) x i =
      fderiv ℝ (uncurry u) (x, t) (EuclideanSpace.single i 1, 0) := by
  rw [gradient_apply_eq_fderiv, (hasFDerivAt_spatialSlice_of_contDiffAt hu).fderiv]
  rfl

private lemma hessianMatrix_spatialSlice_eq_fderiv_fderiv_uncurry
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (x, t)) (i j : Fin n) :
    hessianMatrix (fun y ↦ u y t) x i j =
      fderiv ℝ (fderiv ℝ (uncurry u)) (x, t)
        (EuclideanSpace.single i 1, 0) (EuclideanSpace.single j 1, 0) := by
  have hev : ∀ᶠ z in 𝓝 (x, t), ContDiffAt ℝ 2 (uncurry u) z :=
    hu.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)
  have hslice_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (uncurry u) (y, t) :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually hev)
  have hfderiv_eq : fderiv ℝ (fun y ↦ u y t) =ᶠ[𝓝 x]
      fun y ↦ (fderiv ℝ (uncurry u) (y, t)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) :=
    hslice_ev.mono fun y hy ↦ (hasFDerivAt_spatialSlice_of_contDiffAt hy).fderiv
  have hd_fd : DifferentiableAt ℝ (fderiv ℝ (uncurry u)) (x, t) :=
    (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hcomp_inl : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (fderiv ℝ (uncurry u) (y, t)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
      (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n) × ℝ) ℝ).flip
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)).comp
        ((fderiv ℝ (fderiv ℝ (uncurry u)) (x, t)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ))) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have h2 := hd_fd.hasFDerivAt.comp x h1
    exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)).hasFDerivAt.comp x h2
  rw [hessianMatrix_apply, hfderiv_eq.fderiv_eq, hcomp_inl.fderiv]
  rfl

private lemma continuousAt_jetMap_of_contDiffAt
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry u) z) :
    ContinuousAt (jetMap u) z := by
  have hu2 : ContDiffAt ℝ 2 (uncurry u) z := hu.of_le (by simp)
  have hev : ∀ᶠ p in 𝓝 z, ContDiffAt ℝ 2 (uncurry u) p :=
    hu2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)
  let G : EuclideanSpace ℝ (Fin n) × ℝ → JetSpace n := fun p ↦
    (p.1, uncurry u p,
      WithLp.toLp 2 (fun i ↦ fderiv ℝ (uncurry u) p (EuclideanSpace.single i 1, 0)),
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (uncurry u)) p
        (EuclideanSpace.single i 1, 0) (EuclideanSpace.single j 1, 0))
  have hcongr : jetMap u =ᶠ[𝓝 z] G := hev.mono fun p hp ↦ by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · ext i
      exact gradient_spatialSlice_eq_fderiv_uncurry hp i
    · ext i j
      exact hessianMatrix_spatialSlice_eq_fderiv_fderiv_uncurry hp i j
  have hfd_cont : ContinuousAt (fderiv ℝ (uncurry u)) z :=
    (hu2.fderiv_right (m := 1) (by decide)).continuousAt
  have hfd2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ (uncurry u))) z :=
    ((hu2.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)).continuousAt
  have hG_cont : ContinuousAt G z := by
    refine continuousAt_fst.prodMk (hu2.continuousAt.prodMk (ContinuousAt.prodMk ?_ ?_))
    · have hpi : ContinuousAt
          (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ fun i : Fin n ↦
            fderiv ℝ (uncurry u) p (EuclideanSpace.single i 1, 0)) z :=
        continuousAt_pi.mpr fun i ↦
          (ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single i 1, 0)).continuous.continuousAt.comp hfd_cont
      exact (PiLp.continuous_toLp 2 _).continuousAt.comp hpi
    · exact continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1, 0)).continuous.continuousAt.comp
          ((ContinuousLinearMap.apply ℝ _
            (EuclideanSpace.single i 1, 0)).continuous.continuousAt.comp hfd2_cont)
  exact hG_cont.congr hcongr.symm

private lemma matrixPartialDeriv_apply_eq_fderiv
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {q : JetSpace n}
    (hdiff : DifferentiableAt ℝ (fun p : JetSpace n ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2) q)
    (i j : Fin n) :
    matrixPartialDeriv (F q.1 q.2.1 q.2.2.1) q.2.2.2 i j =
      fderiv ℝ (fun p : JetSpace n ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2) q
        (0, 0, 0, Matrix.single i j 1) := by
  let F_flat : JetSpace n → ℝ := fun p ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2
  rw [matrixPartialDeriv_apply]
  have h4 : HasDerivAt (fun s : ℝ ↦ q.2.2.2 + s • Matrix.single i j (1 : ℝ))
      (Matrix.single i j 1) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (Matrix.single i j (1 : ℝ))).const_add q.2.2.2
    rwa [one_smul] at h
  have hγ : HasDerivAt
      (fun s : ℝ ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2 + s • Matrix.single i j (1 : ℝ)))
      (0, 0, 0, Matrix.single i j 1) 0 :=
    (hasDerivAt_const (0 : ℝ) q.1).prodMk
      ((hasDerivAt_const (0 : ℝ) q.2.1).prodMk
        ((hasDerivAt_const (0 : ℝ) q.2.2.1).prodMk h4))
  have hfd : HasFDerivAt F_flat (fderiv ℝ F_flat q)
      (q.1, q.2.1, q.2.2.1, q.2.2.2 + (0 : ℝ) • Matrix.single i j 1) := by
    simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
  exact (hfd.comp_hasDerivAt (0 : ℝ) hγ).deriv

private lemma abs_toQuadraticForm'_le_sq_card_mul_norm (M : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    |M.toQuadraticForm' ξ| ≤ (n : ℝ) ^ 2 * ‖M‖ * ‖ξ‖ ^ 2 := by
  rw [Matrix.toQuadraticForm'_apply]
  have hsum_eq : ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) = ∑ i, ∑ j, M i j * ξ i * ξ j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_eq]
  have h1 : |∑ i, ∑ j, M i j * ξ i * ξ j| ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j * ξ i * ξ j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
  have h2 : ∀ i j : Fin n, |M i j * ξ i * ξ j| ≤ ‖M‖ * ‖ξ‖ ^ 2 := fun i j ↦ by
    have hM : |M i j| ≤ ‖M‖ := by
      have hi : ‖M i‖ ≤ ‖M‖ := norm_le_pi_norm M i
      have hj : ‖M i j‖ ≤ ‖M i‖ := norm_le_pi_norm (M i) j
      exact (Real.norm_eq_abs _).symm.trans_le (hj.trans hi)
    have hξi : |ξ i| ≤ ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
    have hξj : |ξ j| ≤ ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
    rw [abs_mul, abs_mul, sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul hM hξi (abs_nonneg _) (norm_nonneg M)) hξj (abs_nonneg _)
      (mul_nonneg (norm_nonneg M) (norm_nonneg ξ))
  calc
    |∑ i, ∑ j, M i j * ξ i * ξ j| ≤ ∑ i : Fin n, ∑ j : Fin n, ‖M‖ * ‖ξ‖ ^ 2 :=
      h1.trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h2 i j)
    _ = (n : ℝ) ^ 2 * ‖M‖ * ‖ξ‖ ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring

private lemma jet_diff_decomp (z : ℝ) (p : EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) :
    ((0 : EuclideanSpace ℝ (Fin n)), z, p, R) =
      z • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)),
            (0 : Matrix (Fin n) (Fin n) ℝ)) +
        (∑ i : Fin n, p i • ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ),
            EuclideanSpace.single i (1 : ℝ), (0 : Matrix (Fin n) (Fin n) ℝ))) +
        ∑ i : Fin n, ∑ j : Fin n, R i j • ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ),
          (0 : EuclideanSpace ℝ (Fin n)), Matrix.single i j (1 : ℝ)) := by
  have hp : p = ∑ i : Fin n, p i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr p]
    simp [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have hR : R = ∑ i : Fin n, ∑ j : Fin n, R i j • Matrix.single i j (1 : ℝ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · intro i _ hia
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [Prod.fst_sum]
  · simp [Prod.fst_sum, Prod.snd_sum]
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_sum,
      Prod.fst_sum, smul_zero, Finset.sum_const_zero, zero_add, add_zero]
    exact hp
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, smul_zero, Finset.sum_const_zero,
      zero_add]
    exact hR

/-- **Uniqueness for smooth autonomous nonlinear parabolic Dirichlet IBVPs.**
Let `Q ⊆ ℝⁿ` be open and bounded, `t₀ < t₁`, and `Ω_jet` an open (not necessarily convex) 2-jet
set on which `F(x, z, p, R)` is `C^∞`. If `u₁, u₂` are `C^∞` on `closure Q × [t₀, t₁]`, map
`closure Q × [t₀, t₁]` into `Ω_jet`, solve `∂_t uᵢ = F(x, uᵢ, ∇uᵢ, D²uᵢ)` on `Q × (t₀, t₁]`,
agree on `(closure Q × {t₀}) ∪ (frontier Q × [t₀, t₁])`, and `D_R F` is uniformly parabolic along
the 2-jet of `u₁`, then `u₁ = u₂` on `closure Q × [t₀, t₁]`. -/
theorem smooth_nonlinear_parabolic_unique
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {t₀ t₁ : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hQ_open : IsOpen Q) (hQ_bdd : Bornology.IsBounded Q) (ht : t₀ < t₁)
    (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hu₁_sm : ∀ z ∈ closure Q ×ˢ Icc t₀ t₁, ContDiffAt ℝ ∞ (uncurry u₁) z)
    (hu₂_sm : ∀ z ∈ closure Q ×ˢ Icc t₀ t₁, ContDiffAt ℝ ∞ (uncurry u₂) z)
    (hu₁_jet : ∀ x ∈ closure Q, ∀ t ∈ Icc t₀ t₁,
      (x, u₁ x t, gradient (fun y ↦ u₁ y t) x, hessianMatrix (fun y ↦ u₁ y t) x) ∈ Ω_jet)
    (hu₁_pde : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁,
      deriv (u₁ x) t =
        F x (u₁ x t) (gradient (fun y ↦ u₁ y t) x) (hessianMatrix (fun y ↦ u₁ y t) x))
    (hu₂_pde : ∀ x ∈ Q, ∀ t ∈ Ioc t₀ t₁,
      deriv (u₂ x) t =
        F x (u₂ x t) (gradient (fun y ↦ u₂ y t) x) (hessianMatrix (fun y ↦ u₂ y t) x))
    (hinit : ∀ x ∈ closure Q, u₁ x t₀ = u₂ x t₀)
    (hlat : ∀ x ∈ frontier Q, ∀ t ∈ Icc t₀ t₁, u₁ x t = u₂ x t)
    (hpar : ∀ x ∈ closure Q, ∀ t ∈ Icc t₀ t₁, ∃ lam₀ Lam₀,
      IsUniformlyParabolicMatrix lam₀ Lam₀
        (matrixPartialDeriv (F x (u₁ x t) (gradient (fun y ↦ u₁ y t) x))
          (hessianMatrix (fun y ↦ u₁ y t) x))) :
    ∀ x ∈ closure Q, ∀ t ∈ Icc t₀ t₁, u₁ x t = u₂ x t := by
  by_cases hQ_empty : (closure Q).Nonempty
  swap
  · intro x hx
    exact (hQ_empty ⟨x, hx⟩).elim
  let F_unc : JetSpace n → ℝ := fun q ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2
  let S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := closure Q ×ˢ Icc t₀ t₁
  have hS_comp : IsCompact S := hQ_bdd.isCompact_closure.prod isCompact_Icc
  have hu₁_cont : ContinuousOn (uncurry u₁) S := fun z hz ↦
    (hu₁_sm z hz).continuousAt.continuousWithinAt
  have hu₂_cont : ContinuousOn (uncurry u₂) S := fun z hz ↦
    (hu₂_sm z hz).continuousAt.continuousWithinAt
  have hJ₁_cont : ContinuousOn (jetMap u₁) S := fun z hz ↦
    (continuousAt_jetMap_of_contDiffAt (hu₁_sm z hz)).continuousWithinAt
  have hJ₂_cont : ContinuousOn (jetMap u₂) S := fun z hz ↦
    (continuousAt_jetMap_of_contDiffAt (hu₂_sm z hz)).continuousWithinAt
  have hF_diff : ∀ q ∈ Ω_jet, DifferentiableAt ℝ F_unc q := fun q hq ↦
    (hF_sm.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
  have hF_fd_cont : ContinuousOn (fderiv ℝ F_unc) Ω_jet := fun q hq ↦
    (((hF_sm.contDiffAt (hΩ.mem_nhds hq)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right
      (m := 1) (by decide)).continuousAt.continuousWithinAt
  -- Connectedness set `E ⊆ [t₀, t₁]` of times up to which `u₁` and `u₂` agree.
  let E : Set ℝ := {t ∈ Icc t₀ t₁ | ∀ s ∈ Icc t₀ t, ∀ x ∈ closure Q, u₁ x s = u₂ x s}
  have hE_nonempty : E.Nonempty := ⟨t₀, left_mem_Icc.mpr ht.le, fun s hs x hx ↦ by
    have hs0 : s = t₀ := le_antisymm hs.2 hs.1
    rw [hs0]; exact hinit x hx⟩
  have hE_bdd : BddAbove E := ⟨t₁, fun _ h ↦ h.1.2⟩
  set T_star : ℝ := sSup E
  have hT_ge : t₀ ≤ T_star := le_csSup hE_bdd hE_nonempty.choose_spec |> fun _ ↦
    le_csSup hE_bdd ⟨left_mem_Icc.mpr ht.le, fun s hs x hx ↦ by
      rw [le_antisymm hs.2 hs.1]; exact hinit x hx⟩
  have hT_le : T_star ≤ t₁ := csSup_le hE_nonempty fun _ h ↦ h.1.2
  have hT_mem : T_star ∈ Icc t₀ t₁ := ⟨hT_ge, hT_le⟩
  -- `u₁ = u₂` on `closure Q × [t₀, T_star]` by definition of `sSup` and continuity from the left.
  have hagree_T : ∀ s ∈ Icc t₀ T_star, ∀ x ∈ closure Q, u₁ x s = u₂ x s := by
    intro s hs x hx
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · rcases eq_or_lt_of_le hT_ge with h0 | hT_pos
      · rw [← h0]; exact hinit x hx
      · have hlt_eq : ∀ r ∈ Ico t₀ T_star, u₁ x r = u₂ x r := fun r hr ↦ by
          obtain ⟨t, htE, hrt⟩ := exists_lt_of_lt_csSup hE_nonempty hr.2
          exact htE.2 r ⟨hr.1, hrt.le⟩ x hx
        have hc1 : ContinuousWithinAt (u₁ x) (Ico t₀ T_star) T_star :=
          ((hu₁_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun r hr ↦ ⟨hx, hr⟩) T_star hT_mem).mono
            (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hT_le))
        have hc2 : ContinuousWithinAt (u₂ x) (Ico t₀ T_star) T_star :=
          ((hu₂_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun r hr ↦ ⟨hx, hr⟩) T_star hT_mem).mono
            (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hT_le))
        have hcl : T_star ∈ closure (Ico t₀ T_star) := by
          rw [closure_Ico hT_pos.ne]; exact right_mem_Icc.mpr hT_pos.le
        exact le_antisymm
          (hc1.closure_le hcl hc2 fun r hr ↦ (hlt_eq r hr).le)
          (hc2.closure_le hcl hc1 fun r hr ↦ (hlt_eq r hr).ge)
    · obtain ⟨t, htE, hst⟩ := exists_lt_of_lt_csSup hE_nonempty hs_lt
      exact htE.2 s ⟨hs.1, hst.le⟩ x hx
  -- Show `T_star = t₁`; otherwise extend agreement to `T_star + δ`.
  suffices hT_eq : T_star = t₁ by
    intro x hx t ht_mem
    exact hagree_T t ⟨ht_mem.1, hT_eq ▸ ht_mem.2⟩ x hx
  by_contra hne
  have hT_lt : T_star < t₁ := lt_of_le_of_ne hT_le hne
  -- Full 2-jets of `u₁` and `u₂` agree on `closure Q` at `t = T_star`.
  have hjet_eq_T : ∀ x ∈ closure Q, jetMap u₁ (x, T_star) = jetMap u₂ (x, T_star) := by
    have hQ_eq : EqOn (fun x ↦ jetMap u₁ (x, T_star)) (fun x ↦ jetMap u₂ (x, T_star)) Q := by
      intro y hy
      have hev : (fun z ↦ u₁ z T_star) =ᶠ[𝓝 y] (fun z ↦ u₂ z T_star) :=
        Filter.mem_of_superset (hQ_open.mem_nhds hy) fun z hz ↦
          hagree_T T_star ⟨hT_ge, le_rfl⟩ z (subset_closure hz)
      have hfd : fderiv ℝ (fun z ↦ u₁ z T_star) =ᶠ[𝓝 y] fderiv ℝ (fun z ↦ u₂ z T_star) := by
        filter_upwards [hQ_open.mem_nhds hy] with z hz
        have hev_z : (fun w ↦ u₁ w T_star) =ᶠ[𝓝 z] (fun w ↦ u₂ w T_star) :=
          Filter.mem_of_superset (hQ_open.mem_nhds hz) fun w hw ↦
            hagree_T T_star ⟨hT_ge, le_rfl⟩ w (subset_closure hw)
        exact hev_z.fderiv_eq
      have hval : u₁ y T_star = u₂ y T_star := hagree_T T_star ⟨hT_ge, le_rfl⟩ y (subset_closure hy)
      have hgrad : gradient (fun z ↦ u₁ z T_star) y = gradient (fun z ↦ u₂ z T_star) y := by
        ext i; rw [gradient_apply_eq_fderiv, gradient_apply_eq_fderiv, hev.fderiv_eq]
      have hhess : hessianMatrix (fun z ↦ u₁ z T_star) y =
          hessianMatrix (fun z ↦ u₂ z T_star) y := by
        ext i j; rw [hessianMatrix_apply, hessianMatrix_apply, hfd.fderiv_eq]
      exact Prod.ext rfl (Prod.ext hval (Prod.ext hgrad hhess))
    have hc1 : ContinuousOn (fun x ↦ jetMap u₁ (x, T_star)) (closure Q) :=
      hJ₁_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hT_mem⟩
    have hc2 : ContinuousOn (fun x ↦ jetMap u₂ (x, T_star)) (closure Q) :=
      hJ₂_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hT_mem⟩
    exact hQ_eq.of_subset_closure hc1 hc2 subset_closure subset_rfl
  -- Build a compact tube `K_tube ⊆ Ω_jet` around `jetMap u₁ (closure Q × {T_star})` on which
  -- `D_R F` stays positive semidefinite and `∂_z F` is bounded.
  let A_mat : JetSpace n → Matrix (Fin n) (Fin n) ℝ := fun q ↦
    Matrix.of fun i j ↦ fderiv ℝ F_unc q (0, 0, 0, Matrix.single i j 1)
  have hA_cont : ContinuousOn A_mat Ω_jet := by
    intro q hq
    refine continuousWithinAt_pi.mpr fun i ↦ continuousWithinAt_pi.mpr fun j ↦ ?_
    let dir : JetSpace n := (0, 0, 0, Matrix.single i j (1 : ℝ))
    have hdir : Continuous fun L : JetSpace n →L[ℝ] ℝ ↦ L dir :=
      continuous_iff_continuousAt.mpr fun L ↦ by fun_prop
    exact hdir.continuousAt.comp_continuousWithinAt (hF_fd_cont q hq)
  have hA_eq : ∀ q ∈ Ω_jet, A_mat q = matrixPartialDeriv (F q.1 q.2.1 q.2.2.1) q.2.2.2 := by
    intro q hq
    ext i j
    exact (matrixPartialDeriv_apply_eq_fderiv (hF_diff q hq) i j).symm
  -- Local positive-semidefinite radius around each `J₁(x, T_star)`.
  have hrad_ex : ∀ x ∈ closure Q, ∃ r > 0,
      Metric.closedBall (jetMap u₁ (x, T_star)) (2 * r) ⊆ Ω_jet ∧
      ∀ q ∈ Metric.closedBall (jetMap u₁ (x, T_star)) (2 * r),
        ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ (A_mat q).toQuadraticForm' ξ := by
    intro x hx
    set q₀ := jetMap u₁ (x, T_star)
    have hq₀ : q₀ ∈ Ω_jet := hu₁_jet x hx T_star hT_mem
    obtain ⟨lam₀, Lam₀, hpar₀⟩ := hpar x hx T_star hT_mem
    obtain ⟨hlam₀, _, _, hquad₀⟩ := isUniformlyParabolicMatrix_iff.mp hpar₀
    have hA_cont_at : ContinuousAt A_mat q₀ :=
      (hA_cont q₀ hq₀).continuousAt (hΩ.mem_nhds hq₀)
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hΩ q₀ hq₀
    set ε₀ : ℝ := lam₀ / ((n : ℝ) ^ 2 + 1)
    have hε₀ : 0 < ε₀ := div_pos hlam₀ (by positivity)
    obtain ⟨r₂, hr₂_pos, hr₂_cont⟩ := Metric.continuousAt_iff.mp hA_cont_at ε₀ hε₀
    refine ⟨min r₁ r₂ / 3, by positivity, ?_, ?_⟩
    · intro q hq
      apply hr₁_sub
      rw [Metric.mem_ball]
      have hdist : dist q q₀ ≤ 2 * (min r₁ r₂ / 3) := Metric.mem_closedBall.mp hq
      have hmin : min r₁ r₂ ≤ r₁ := min_le_left _ _
      linarith
    · intro q hq ξ
      have hdist : dist q q₀ < r₂ := by
        have h1 : dist q q₀ ≤ 2 * (min r₁ r₂ / 3) := Metric.mem_closedBall.mp hq
        have hmin : min r₁ r₂ ≤ r₂ := min_le_right _ _
        linarith
      have hnorm : ‖A_mat q - A_mat q₀‖ ≤ ε₀ := by
        have hle := (hr₂_cont hdist).le
        rwa [dist_eq_norm] at hle
      have hdiff_le : |(A_mat q - A_mat q₀).toQuadraticForm' ξ| ≤ lam₀ * ‖ξ‖ ^ 2 := by
        calc
          |(A_mat q - A_mat q₀).toQuadraticForm' ξ|
              ≤ (n : ℝ) ^ 2 * ‖A_mat q - A_mat q₀‖ * ‖ξ‖ ^ 2 :=
            abs_toQuadraticForm'_le_sq_card_mul_norm _ ξ
          _ ≤ (n : ℝ) ^ 2 * ε₀ * ‖ξ‖ ^ 2 := by gcongr
          _ ≤ lam₀ * ‖ξ‖ ^ 2 := by
            have hfrac : (n : ℝ) ^ 2 * ε₀ ≤ lam₀ := by
              dsimp only [ε₀]
              rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 + 1)]
              nlinarith
            exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
      have hq₀_lb : lam₀ * ‖ξ‖ ^ 2 ≤ (A_mat q₀).toQuadraticForm' ξ := by
        rw [hA_eq q₀ hq₀, Matrix.toQuadraticForm'_apply]
        have hsum : ξ.ofLp ⬝ᵥ (matrixPartialDeriv (F q₀.1 q₀.2.1 q₀.2.2.1) q₀.2.2.2 *ᵥ ξ.ofLp) =
            ∑ i, ∑ j, matrixPartialDeriv (F q₀.1 q₀.2.1 q₀.2.2.1) q₀.2.2.2 i j * ξ i * ξ j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum]
        exact (hquad₀ ξ).1
      have hsub_qf : (A_mat q - A_mat q₀).toQuadraticForm' ξ =
          (A_mat q).toQuadraticForm' ξ - (A_mat q₀).toQuadraticForm' ξ := by
        simp [Matrix.toQuadraticForm'_apply, Matrix.sub_mulVec, dotProduct_sub]
      rw [hsub_qf] at hdiff_le
      linarith [(abs_le.mp hdiff_le).1]
  choose r_fn hr_pos hr_sub hr_psd using hrad_ex
  -- Extract a finite subcover of the compact set `K₀ = jetMap u₁ (closure Q × {T_star})`.
  let K₀ : Set (JetSpace n) := (fun x ↦ jetMap u₁ (x, T_star)) '' closure Q
  have hK₀_comp : IsCompact K₀ :=
    hQ_bdd.isCompact_closure.image_of_continuousOn
      (hJ₁_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hT_mem⟩)
  have hK₀_cov : K₀ ⊆ ⋃ x : closure Q, Metric.ball (jetMap u₁ (x.val, T_star))
      (r_fn x.val x.property) := by
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩
  obtain ⟨s_fin, hs_cov⟩ := hK₀_comp.elim_finite_subcover
    (fun x : closure Q ↦ Metric.ball (jetMap u₁ (x.val, T_star)) (r_fn x.val x.property))
    (fun _ ↦ Metric.isOpen_ball) hK₀_cov
  have hs_nonempty : s_fin.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hQ_empty
    have hmem : jetMap u₁ (x₀, T_star) ∈ ⋃ x ∈ s_fin,
        Metric.ball (jetMap u₁ (x.val, T_star)) (r_fn x.val x.property) := hs_cov ⟨x₀, hx₀, rfl⟩
    obtain ⟨x, hx_s, _⟩ := Set.mem_iUnion₂.mp hmem
    exact ⟨x, hx_s⟩
  set r : ℝ := s_fin.inf' hs_nonempty (fun x ↦ r_fn x.val x.property)
  have hr_pos' : 0 < r := (Finset.lt_inf'_iff hs_nonempty).mpr fun x _ ↦ hr_pos x.val x.property
  let K_tube : Set (JetSpace n) :=
    ⋃ x ∈ s_fin, Metric.closedBall (jetMap u₁ (x.val, T_star)) (2 * r_fn x.val x.property)
  have hK_tube_comp : IsCompact K_tube :=
    s_fin.isCompact_biUnion fun x _ ↦ isCompact_closedBall _ _
  have hK_tube_sub : K_tube ⊆ Ω_jet := by
    intro q hq
    obtain ⟨x, _, hqx⟩ := Set.mem_iUnion₂.mp hq
    exact hr_sub x.val x.property hqx
  have hK_tube_psd : ∀ q ∈ K_tube, ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ (A_mat q).toQuadraticForm' ξ := by
    intro q hq ξ
    obtain ⟨x, _, hqx⟩ := Set.mem_iUnion₂.mp hq
    exact hr_psd x.val x.property q hqx ξ
  have hball_sub_tube : ∀ x ∈ closure Q, Metric.closedBall (jetMap u₁ (x, T_star)) r ⊆ K_tube := by
    intro x hx q hq
    have hx_mem : jetMap u₁ (x, T_star) ∈ ⋃ y ∈ s_fin,
        Metric.ball (jetMap u₁ (y.val, T_star)) (r_fn y.val y.property) := hs_cov ⟨x, hx, rfl⟩
    obtain ⟨y, hy_s, hxy⟩ := Set.mem_iUnion₂.mp hx_mem
    refine Set.mem_iUnion₂.mpr ⟨y, hy_s, Metric.mem_closedBall.mpr ?_⟩
    have hr_le : r ≤ r_fn y.val y.property :=
        Finset.inf'_le (fun z : closure Q ↦ r_fn z.val z.property) hy_s
    calc
      dist q (jetMap u₁ (y.val, T_star))
          ≤ dist q (jetMap u₁ (x, T_star)) +
              dist (jetMap u₁ (x, T_star)) (jetMap u₁ (y.val, T_star)) :=
        dist_triangle _ _ _
      _ ≤ r + r_fn y.val y.property :=
          add_le_add (Metric.mem_closedBall.mp hq) (Metric.mem_ball.mp hxy).le
      _ ≤ 2 * r_fn y.val y.property := by linarith
  -- Uniform bound on `|fderiv ℝ F_unc · (0, 1, 0, 0)|` on the compact tube `K_tube`.
  have hK_tube_nonempty : K_tube.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hQ_empty
    exact ⟨jetMap u₁ (x₀, T_star), hball_sub_tube x₀ hx₀ (Metric.mem_closedBall_self hr_pos'.le)⟩
  let dir_z : JetSpace n := ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ),
    (0 : EuclideanSpace ℝ (Fin n)), (0 : Matrix (Fin n) (Fin n) ℝ))
  have hdz_cont : ContinuousOn (fun q ↦ |fderiv ℝ F_unc q dir_z|) K_tube :=
    ContinuousOn.abs ((hF_fd_cont.mono hK_tube_sub).clm_apply continuousOn_const)
  obtain ⟨q_max, _, hq_max⟩ := hK_tube_comp.exists_isMaxOn hK_tube_nonempty hdz_cont
  set M_c : ℝ := |fderiv ℝ F_unc q_max dir_z|
  -- Uniform continuity of `jetMap u₁` and `jetMap u₂` on the compact cylinder `S`.
  have hJ₁_uc := hS_comp.uniformContinuousOn_of_continuous hJ₁_cont
  have hJ₂_uc := hS_comp.uniformContinuousOn_of_continuous hJ₂_cont
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hJ₁_uc r hr_pos'
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp hJ₂_uc r hr_pos'
  set δ : ℝ := min (min δ₁ δ₂ / 2) (t₁ - T_star)
  have hδ_pos : 0 < δ := lt_min (by positivity) (sub_pos.mpr hT_lt)
  have hTδ_le : T_star + δ ≤ t₁ := by
    have : δ ≤ t₁ - T_star := min_le_right _ _
    linarith
  have hδ_lt₁ : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_left δ₁ δ₂])
  have hδ_lt₂ : δ < δ₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_right δ₁ δ₂])
  -- Segment stays inside `K_tube` on `closure Q × [T_star, T_star + δ]`.
  let seg : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → JetSpace n := fun x t θ ↦
    jetMap u₂ (x, t) + θ • (jetMap u₁ (x, t) - jetMap u₂ (x, t))
  have hseg_mem : ∀ x ∈ closure Q, ∀ t ∈ Icc T_star (T_star + δ), ∀ θ ∈ Icc (0 : ℝ) 1,
      seg x t θ ∈ K_tube := by
    intro x hx t ht_sub θ hθ
    have ht_S : (x, t) ∈ S := ⟨hx, ht_sub.1.trans' hT_ge, ht_sub.2.trans hTδ_le⟩
    have hT_S : (x, T_star) ∈ S := ⟨hx, hT_mem⟩
    have hdist_pt : dist (x, t) (x, T_star) = t - T_star := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_sub.1),
        max_eq_right (sub_nonneg.mpr ht_sub.1)]
    have h1_ball : jetMap u₁ (x, t) ∈ Metric.closedBall (jetMap u₁ (x, T_star)) r := by
      rw [Metric.mem_closedBall]
      exact (hδ₁ (x, t) ht_S (x, T_star) hT_S (by rw [hdist_pt]; linarith [ht_sub.2])).le
    have h2_ball : jetMap u₂ (x, t) ∈ Metric.closedBall (jetMap u₁ (x, T_star)) r := by
      rw [Metric.mem_closedBall, hjet_eq_T x hx]
      exact (hδ₂ (x, t) ht_S (x, T_star) hT_S (by rw [hdist_pt]; linarith [ht_sub.2])).le
    have hseg_eq : seg x t θ = (1 - θ) • jetMap u₂ (x, t) + θ • jetMap u₁ (x, t) := by
      dsimp only [seg]; module
    rw [hseg_eq]
    exact hball_sub_tube x hx (convex_closedBall _ _ h2_ball h1_ball
      (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ))
  -- Define Hadamard-linearized coefficients and apply the Dirichlet a priori bound to `u₁ - u₂`.
  let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ u₁ x t - u₂ x t
  let dt_w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ deriv (u₁ x) t - deriv (u₂ x) t
  let a_lin : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ := fun x t ↦
    Matrix.of fun i j ↦
      ∫ θ in (0 : ℝ)..1, fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1)
  let b_lin : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) := fun x t ↦
    WithLp.toLp 2 fun i ↦
      ∫ θ in (0 : ℝ)..1, fderiv ℝ F_unc (seg x t θ) (0, 0, EuclideanSpace.single i 1, 0)
  let c_lin : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦
    ∫ θ in (0 : ℝ)..1, fderiv ℝ F_unc (seg x t θ) (0, 1, 0, 0)
  have hseg_cont : ∀ x t, Continuous (seg x t) := fun x t ↦ by
    dsimp only [seg]; fun_prop
  have hfd_seg_cont : ∀ x ∈ closure Q, ∀ t ∈ Icc T_star (T_star + δ),
      ContinuousOn (fun θ ↦ fderiv ℝ F_unc (seg x t θ)) (Icc 0 1) := fun x hx t ht_sub ↦
    hF_fd_cont.comp (hseg_cont x t).continuousOn fun θ hθ ↦
      hK_tube_sub (hseg_mem x hx t ht_sub θ hθ)
  have hw_zero := parabolic_dirichlet_abs_bound (t₀ := T_star) (t₁ := T_star + δ)
    (a := a_lin) (b := b_lin) (c := c_lin) (M_c := M_c) (M_bdy := 0) (M_rhs := 0)
    (w := w) (dt_w := dt_w)
    hQ_open hQ_bdd
    (fun x hx t ht_sub ξ ↦ by
      have ht_Icc : t ∈ Icc T_star (T_star + δ) := Ioc_subset_Icc_self ht_sub
      rw [Matrix.toQuadraticForm'_apply]
      have hsum_eq : ξ.ofLp ⬝ᵥ (a_lin x t *ᵥ ξ.ofLp) =
          ∑ i : Fin n, ∑ j : Fin n,
            (∫ θ in (0 : ℝ)..1,
              fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1) * ξ i * ξ j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, a_lin, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
        congr 1; ext θ; ring
      rw [hsum_eq]
      have hint : ∀ i j : Fin n, IntervalIntegrable
          (fun θ ↦ fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1) * ξ i * ξ j)
          MeasureTheory.volume 0 1 := fun i j ↦ by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le zero_le_one]
        exact (((hfd_seg_cont x (subset_closure hx) t ht_Icc).clm_apply
          continuousOn_const).mul continuousOn_const).mul continuousOn_const
      have hinner : ∀ i : Fin n,
          (∑ j : Fin n, ∫ θ in (0 : ℝ)..1,
            fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1) * ξ i * ξ j) =
          ∫ θ in (0 : ℝ)..1, ∑ j : Fin n,
            fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1) * ξ i * ξ j := fun i ↦
        (intervalIntegral.integral_finsetSum fun j _ ↦ hint i j).symm
      simp_rw [hinner]
      have hint_sum : ∀ i : Fin n, IntervalIntegrable
          (fun θ ↦ ∑ j : Fin n,
            fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1) * ξ i * ξ j)
          MeasureTheory.volume 0 1 := fun i ↦ by
        rw [show (fun θ ↦ ∑ j : Fin n,
            fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1) * ξ i * ξ j) =
            ∑ j : Fin n, fun θ ↦
              fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1) * ξ i * ξ j by
          ext θ; simp]
        exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint i j
      rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint_sum i]
      refine intervalIntegral.integral_nonneg zero_le_one fun θ hθ ↦ ?_
      have hqf := hK_tube_psd (seg x t θ) (hseg_mem x (subset_closure hx) t ht_Icc θ hθ) ξ
      rw [Matrix.toQuadraticForm'_apply] at hqf
      have hrew : ξ.ofLp ⬝ᵥ (A_mat (seg x t θ) *ᵥ ξ.ofLp) =
          ∑ i : Fin n, ∑ j : Fin n,
            fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1) * ξ i * ξ j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, A_mat, Matrix.of_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rwa [← hrew])
    (fun x hx t ht_sub ↦ by
      have ht_Icc : t ∈ Icc T_star (T_star + δ) := Ioc_subset_Icc_self ht_sub
      have hle : ∫ θ in (0 : ℝ)..1, fderiv ℝ F_unc (seg x t θ) (0, 1, 0, 0) ≤
          ∫ _θ in (0 : ℝ)..1, M_c := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
          fun θ hθ ↦ ?_
        · refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le zero_le_one]
          exact (hfd_seg_cont x (subset_closure hx) t ht_Icc).clm_apply continuousOn_const
        · have hmem := hseg_mem x (subset_closure hx) t ht_Icc θ hθ
          exact (le_abs_self _).trans (hq_max hmem)
      simpa [c_lin] using hle)
    le_rfl le_rfl
    ((hu₁_cont.sub hu₂_cont).mono (Set.prod_mono_right fun t ht_sub ↦
      ⟨hT_ge.trans ht_sub.1, ht_sub.2.trans hTδ_le⟩))
    (fun x hx t ht_sub ↦ by
      have hz : (x, t) ∈ S := ⟨subset_closure hx, hT_ge.trans ht_sub.1.le, ht_sub.2.trans hTδ_le⟩
      have h1 : ContDiffAt ℝ 2 (fun y ↦ u₁ y t) x :=
        ((hu₁_sm (x, t) hz).of_le (by simp)).comp x (contDiffAt_id.prodMk contDiffAt_const)
      have h2 : ContDiffAt ℝ 2 (fun y ↦ u₂ y t) x :=
        ((hu₂_sm (x, t) hz).of_le (by simp)).comp x (contDiffAt_id.prodMk contDiffAt_const)
      exact h1.sub h2)
    (fun x hx t ht_sub ↦ by
      have hz : (x, t) ∈ S := ⟨subset_closure hx, hT_ge.trans ht_sub.1.le, ht_sub.2.trans hTδ_le⟩
      have h1 : DifferentiableAt ℝ (u₁ x) t :=
        ((hu₁_sm (x, t) hz).differentiableAt (by simp)).comp t
          ((differentiableAt_const x).prodMk differentiableAt_id)
      have h2 : DifferentiableAt ℝ (u₂ x) t :=
        ((hu₂_sm (x, t) hz).differentiableAt (by simp)).comp t
          ((differentiableAt_const x).prodMk differentiableAt_id)
      exact (h1.hasDerivAt.sub h2.hasDerivAt).hasDerivWithinAt)
    (fun x hx ↦ by
      dsimp only [w]
      rw [hagree_T T_star ⟨hT_ge, le_rfl⟩ x hx, sub_self, abs_zero])
    (fun x hx t ht_sub ↦ by
      dsimp only [w]
      rw [hlat x hx t ⟨hT_ge.trans ht_sub.1, ht_sub.2.trans hTδ_le⟩, sub_self, abs_zero])
    (fun x hx t ht_sub ↦ by
      have ht_Icc : t ∈ Icc T_star (T_star + δ) := Ioc_subset_Icc_self ht_sub
      have ht_Ioc : t ∈ Ioc t₀ t₁ := ⟨hT_ge.trans_lt ht_sub.1, ht_sub.2.trans hTδ_le⟩
      have hz : (x, t) ∈ S := ⟨subset_closure hx, Ioc_subset_Icc_self ht_Ioc⟩
      have h1_c2 : ContDiffAt ℝ 2 (fun y ↦ u₁ y t) x :=
        ((hu₁_sm (x, t) hz).of_le (by simp)).comp x (contDiffAt_id.prodMk contDiffAt_const)
      have h2_c2 : ContDiffAt ℝ 2 (fun y ↦ u₂ y t) x :=
        ((hu₂_sm (x, t) hz).of_le (by simp)).comp x (contDiffAt_id.prodMk contDiffAt_const)
      have hgrad_w : gradient (fun y ↦ w y t) x =
          gradient (fun y ↦ u₁ y t) x - gradient (fun y ↦ u₂ y t) x :=
        TauCeti.gradient_sub (h1_c2.differentiableAt (by decide))
          (h2_c2.differentiableAt (by decide))
      have hhess_w : hessianMatrix (fun y ↦ w y t) x =
          hessianMatrix (fun y ↦ u₁ y t) x - hessianMatrix (fun y ↦ u₂ y t) x := by
        have hfun : (fun y ↦ w y t) = (fun y ↦ u₁ y t) + (-fun y ↦ u₂ y t) :=
          funext fun y ↦ sub_eq_add_neg _ _
        change hessianMatrix (fun y ↦ w y t) x = _
        rw [hfun]
        have hadd := hessianMatrix_add h1_c2 h2_c2.neg
        have hneg : hessianMatrix (fun y ↦ -u₂ y t) x = -hessianMatrix (fun y ↦ u₂ y t) x :=
          hessianMatrix_neg (fun y ↦ u₂ y t) x
        change hessianMatrix ((fun y ↦ u₁ y t) + fun y ↦ -u₂ y t) x = _
        rw [hadd, hneg, sub_eq_add_neg]
      -- Hadamard FTC on `[0, 1]`.
      have hftc : F_unc (jetMap u₁ (x, t)) - F_unc (jetMap u₂ (x, t)) =
          ∫ θ in (0 : ℝ)..1, fderiv ℝ F_unc (seg x t θ) (jetMap u₁ (x, t) - jetMap u₂ (x, t)) := by
        have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (F_unc ∘ seg x t)
            (fderiv ℝ F_unc (seg x t θ) (jetMap u₁ (x, t) - jetMap u₂ (x, t))) θ := fun θ hθ ↦ by
          rw [uIcc_of_le zero_le_one] at hθ
          let d := jetMap u₁ (x, t) - jetMap u₂ (x, t)
          have hγ := (((hasDerivAt_id θ).smul_const d).const_add (jetMap u₂ (x, t))).congr_deriv
            (one_smul ℝ d)
          have hmem_θ := hK_tube_sub (hseg_mem x (subset_closure hx) t ht_Icc θ hθ)
          exact (hF_diff (seg x t θ) hmem_θ).hasFDerivAt.comp_hasDerivAt θ hγ
        have hint : IntervalIntegrable
            (fun θ ↦ fderiv ℝ F_unc (seg x t θ) (jetMap u₁ (x, t) - jetMap u₂ (x, t)))
            MeasureTheory.volume 0 1 := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le zero_le_one]
          exact (hfd_seg_cont x (subset_closure hx) t ht_Icc).clm_apply continuousOn_const
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        simpa [seg] using h.symm
      have hdiff_eq : jetMap u₁ (x, t) - jetMap u₂ (x, t) =
          (0, w x t, gradient (fun y ↦ w y t) x, hessianMatrix (fun y ↦ w y t) x) := by
        refine Prod.ext (sub_self x) (Prod.ext rfl (Prod.ext hgrad_w.symm hhess_w.symm))
      have hint_c : IntervalIntegrable
          (fun θ ↦ w x t * fderiv ℝ F_unc (seg x t θ) (0, 1, 0, 0)) MeasureTheory.volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.mul
          ((hfd_seg_cont x (subset_closure hx) t ht_Icc).clm_apply continuousOn_const)
      have hint_b : ∀ i : Fin n, IntervalIntegrable
          (fun θ ↦ gradient (fun y ↦ w y t) x i *
            fderiv ℝ F_unc (seg x t θ) (0, 0, EuclideanSpace.single i 1, 0))
          MeasureTheory.volume 0 1 := fun i ↦ by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.mul
          ((hfd_seg_cont x (subset_closure hx) t ht_Icc).clm_apply continuousOn_const)
      have hint_a : ∀ i j : Fin n, IntervalIntegrable
          (fun θ ↦ hessianMatrix (fun y ↦ w y t) x i j *
            fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1))
          MeasureTheory.volume 0 1 := fun i j ↦ by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.mul
          ((hfd_seg_cont x (subset_closure hx) t ht_Icc).clm_apply continuousOn_const)
      have hint_a_row : ∀ i : Fin n, IntervalIntegrable
          (fun θ ↦ ∑ j : Fin n, hessianMatrix (fun y ↦ w y t) x i j *
            fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1))
          MeasureTheory.volume 0 1 := fun i ↦ by
        rw [show (fun θ ↦ ∑ j : Fin n, hessianMatrix (fun y ↦ w y t) x i j *
            fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1)) =
            ∑ j : Fin n, fun θ ↦ hessianMatrix (fun y ↦ w y t) x i j *
              fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1) by
          ext θ; simp]
        exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_a i j
      have hdecomp_int :
          F_unc (jetMap u₁ (x, t)) - F_unc (jetMap u₂ (x, t)) =
            (∑ i, ∑ j, a_lin x t i j * hessianMatrix (fun y ↦ w y t) x i j) +
              inner ℝ (b_lin x t) (gradient (fun y ↦ w y t) x) + c_lin x t * w x t := by
        rw [hftc, hdiff_eq]
        have hpoint : ∀ θ : ℝ,
            fderiv ℝ F_unc (seg x t θ)
              (0, w x t, gradient (fun y ↦ w y t) x, hessianMatrix (fun y ↦ w y t) x) =
            w x t * fderiv ℝ F_unc (seg x t θ) (0, 1, 0, 0) +
              (∑ i : Fin n, gradient (fun y ↦ w y t) x i *
                fderiv ℝ F_unc (seg x t θ) (0, 0, EuclideanSpace.single i 1, 0)) +
              ∑ i : Fin n, ∑ j : Fin n, hessianMatrix (fun y ↦ w y t) x i j *
                fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1) := fun θ ↦ by
          conv_lhs => rw [jet_diff_decomp]
          simp only [map_add, map_sum, map_smul, smul_eq_mul]
        simp_rw [hpoint]
        have hint_bsum : IntervalIntegrable
            (fun θ ↦ ∑ i : Fin n, gradient (fun y ↦ w y t) x i *
              fderiv ℝ F_unc (seg x t θ) (0, 0, EuclideanSpace.single i 1, 0))
            MeasureTheory.volume 0 1 := by
          rw [show (fun θ ↦ ∑ i : Fin n, gradient (fun y ↦ w y t) x i *
              fderiv ℝ F_unc (seg x t θ) (0, 0, EuclideanSpace.single i 1, 0)) =
              ∑ i : Fin n, fun θ ↦ gradient (fun y ↦ w y t) x i *
                fderiv ℝ F_unc (seg x t θ) (0, 0, EuclideanSpace.single i 1, 0) by
            ext θ; simp]
          exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_b i
        have hint_asum : IntervalIntegrable
            (fun θ ↦ ∑ i : Fin n, ∑ j : Fin n, hessianMatrix (fun y ↦ w y t) x i j *
              fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1))
            MeasureTheory.volume 0 1 := by
          rw [show (fun θ ↦ ∑ i : Fin n, ∑ j : Fin n, hessianMatrix (fun y ↦ w y t) x i j *
              fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1)) =
              ∑ i : Fin n, fun θ ↦ ∑ j : Fin n, hessianMatrix (fun y ↦ w y t) x i j *
                fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1) by
            ext θ; simp]
          exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_a_row i
        have h1 : (∫ θ in (0 : ℝ)..1,
            (w x t * fderiv ℝ F_unc (seg x t θ) (0, 1, 0, 0) +
              ∑ i : Fin n, gradient (fun y ↦ w y t) x i *
                fderiv ℝ F_unc (seg x t θ) (0, 0, EuclideanSpace.single i 1, 0)) +
              ∑ i : Fin n, ∑ j : Fin n, hessianMatrix (fun y ↦ w y t) x i j *
                fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1)) =
            (∫ θ in (0 : ℝ)..1, w x t * fderiv ℝ F_unc (seg x t θ) (0, 1, 0, 0)) +
            (∫ θ in (0 : ℝ)..1, ∑ i : Fin n, gradient (fun y ↦ w y t) x i *
              fderiv ℝ F_unc (seg x t θ) (0, 0, EuclideanSpace.single i 1, 0)) +
            (∫ θ in (0 : ℝ)..1, ∑ i : Fin n, ∑ j : Fin n,
              hessianMatrix (fun y ↦ w y t) x i j *
                fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1)) := by
          rw [intervalIntegral.integral_add (hint_c.add hint_bsum) hint_asum,
            intervalIntegral.integral_add hint_c hint_bsum]
        rw [h1]
        have hinner_a :
            (∫ θ in (0 : ℝ)..1, ∑ i : Fin n, ∑ j : Fin n,
              hessianMatrix (fun y ↦ w y t) x i j *
                fderiv ℝ F_unc (seg x t θ) (0, 0, 0, Matrix.single i j 1)) =
            ∑ i : Fin n, ∑ j : Fin n, a_lin x t i j * hessianMatrix (fun y ↦ w y t) x i j := by
          rw [intervalIntegral.integral_finsetSum fun i _ ↦ hint_a_row i]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint_a i j]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [intervalIntegral.integral_const_mul, mul_comm]
          rfl
        have hinner_b :
            (∫ θ in (0 : ℝ)..1, ∑ i : Fin n, gradient (fun y ↦ w y t) x i *
              fderiv ℝ F_unc (seg x t θ) (0, 0, EuclideanSpace.single i 1, 0)) =
            inner ℝ (b_lin x t) (gradient (fun y ↦ w y t) x) := by
          rw [intervalIntegral.integral_finsetSum fun i _ ↦ hint_b i, PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [intervalIntegral.integral_const_mul]
          simp [b_lin]
        have hinner_c :
            (∫ θ in (0 : ℝ)..1, w x t * fderiv ℝ F_unc (seg x t θ) (0, 1, 0, 0)) =
            c_lin x t * w x t := by
          rw [intervalIntegral.integral_const_mul, mul_comm]
        rw [hinner_a, hinner_b, hinner_c]
        ring
      have hres : dt_w x t = F_unc (jetMap u₁ (x, t)) - F_unc (jetMap u₂ (x, t)) := by
        dsimp only [dt_w, F_unc, jetMap]
        rw [hu₁_pde x hx t ht_Ioc, hu₂_pde x hx t ht_Ioc]
      rw [hres, hdecomp_int]
      have hzero :
          ((∑ i, ∑ j, a_lin x t i j * hessianMatrix (fun y ↦ w y t) x i j) +
            inner ℝ (b_lin x t) (gradient (fun y ↦ w y t) x) + c_lin x t * w x t) -
          (∑ i, ∑ j, a_lin x t i j * hessianMatrix (fun y ↦ w y t) x i j) -
          inner ℝ (b_lin x t) (gradient (fun y ↦ w y t) x) - c_lin x t * w x t = 0 := by ring
      rw [hzero, abs_zero])
  -- Extend agreement to `[t₀, T_star + δ]`, contradicting `T_star = sSup E`.
  have hTδ_mem_E : T_star + δ ∈ E := by
    refine ⟨⟨by linarith, hTδ_le⟩, fun s hs x hx ↦ ?_⟩
    rcases le_or_gt s T_star with hs_le | hs_gt
    · exact hagree_T s ⟨hs.1, hs_le⟩ x hx
    · have h0 := hw_zero x hx s ⟨hs_gt.le, hs.2⟩
      rw [mul_zero, add_zero, mul_zero, abs_nonpos_iff] at h0
      exact sub_eq_zero.mp h0
  have hle_sSup : T_star + δ ≤ T_star := le_csSup hE_bdd hTδ_mem_E
  linarith

end NonlinearUniqueness

/-! ### Under standard Lean axioms, positive witnesses in dimensions `n = 1` and `n = 2` -/
section Witnesses

/-- Positive witness (`n = 1`): on `Metric.ball 0 1 ⊆ ℝ¹` and `[0, 1]`, any smooth solution of
the nonlinear reaction-diffusion equation `∂_t u = ∂_x² u + u²` that vanishes on the parabolic
boundary vanishes identically on `closure (ball 0 1) × [0, 1]`. -/
theorem smooth_nonlinear_parabolic_unique_reaction_ball_fin1
    {u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (hu_sm : ∀ z ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ×ˢ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (uncurry u) z)
    (hu_pde : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      deriv (u x) t = (∑ i : Fin 1, hessianMatrix (fun y ↦ u y t) x i i) + (u x t) ^ 2)
    (hinit : ∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1), u x 0 = 0)
    (hlat : ∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1),
      ∀ t ∈ Icc (0 : ℝ) 1, u x t = 0) :
    ∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1),
      ∀ t ∈ Icc (0 : ℝ) 1, u x t = 0 := by
  let F : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) →
      Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun _ z _ R ↦ (∑ i : Fin 1, R i i) + z ^ 2
  have hF_sm : ContDiffOn ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ×
        Matrix (Fin 1) (Fin 1) ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Set.univ := by
    let diagEntry : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ := fun i ↦
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M i i
          map_add' := fun M N ↦ rfl
          map_smul' := fun c M ↦ rfl }
    have htr : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ×
          Matrix (Fin 1) (Fin 1) ℝ ↦ ∑ i : Fin 1, q.2.2.2 i i) :=
      ContDiff.sum fun i _ ↦
        (diagEntry i).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hsq : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ×
          Matrix (Fin 1) (Fin 1) ℝ ↦ q.2.1 ^ 2) :=
      (contDiff_fst.comp contDiff_snd).pow 2
    exact (htr.add hsq).contDiffOn
  have huniq := smooth_nonlinear_parabolic_unique
    (Q := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) (Ω_jet := Set.univ) (F := F)
    (t₀ := 0) (t₁ := 1) (u₁ := fun _ _ ↦ 0) (u₂ := u)
    Metric.isOpen_ball Metric.isBounded_ball zero_lt_one isOpen_univ hF_sm
    (fun _ _ ↦ contDiffAt_const) hu_sm
    (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun x _ t _ ↦ by simp [F]) hu_pde
    (fun x hx ↦ (hinit x hx).symm)
    (fun x hx t ht ↦ (hlat x hx t ht).symm)
    (fun _ _ _ _ ↦ ⟨1, 1, by
      dsimp only [F]
      rw [matrixPartialDeriv_trace_add_const]
      exact isUniformlyParabolicMatrix_one⟩)
  intro x hx t ht
  exact (huniq x hx t ht).symm

/-- Positive witness (`n = 2`): on `Metric.ball 0 1 ⊆ ℝ²` and `[0, 1]`, any smooth solution of
the heat equation `∂_t u = Δ u` agreeing with the paraboloid `‖x‖² + 4 t` on the parabolic
boundary equals `‖x‖² + 4 t` everywhere on `closure (ball 0 1) × [0, 1]`. -/
theorem smooth_nonlinear_parabolic_unique_paraboloid_ball_fin2
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu_sm : ∀ z ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ×ˢ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (uncurry u) z)
    (hu_pde : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      deriv (u x) t = ∑ i : Fin 2, hessianMatrix (fun y ↦ u y t) x i i)
    (hinit : ∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1), u x 0 = ‖x‖ ^ 2)
    (hlat : ∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      ∀ t ∈ Icc (0 : ℝ) 1, u x t = ‖x‖ ^ 2 + 4 * t) :
    ∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      ∀ t ∈ Icc (0 : ℝ) 1, u x t = ‖x‖ ^ 2 + 4 * t := by
  let u₁ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ ‖x‖ ^ 2 + 4 * t
  let F : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) →
      Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun _ _ _ R ↦ ∑ i : Fin 2, R i i
  have hF_sm : ContDiffOn ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ×
        Matrix (Fin 2) (Fin 2) ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Set.univ := by
    let diagEntry : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ := fun i ↦
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M i i
          map_add' := fun M N ↦ rfl
          map_smul' := fun c M ↦ rfl }
    exact (ContDiff.sum fun i _ ↦
      (diagEntry i).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have hu₁_sm : ContDiff ℝ ∞ (uncurry u₁) := by
    have hnorm : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖p.1‖ ^ 2) := by
      have hfn : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖p.1‖ ^ 2) =
          fun p ↦ inner ℝ p.1 p.1 := funext fun p ↦ (real_inner_self_eq_norm_sq p.1).symm
      rw [hfn]
      exact contDiff_fst.inner ℝ contDiff_fst
    exact hnorm.add (contDiff_const.mul contDiff_snd)
  have hu₁_pde : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
      deriv (u₁ x) t = ∑ i : Fin 2, hessianMatrix (fun y ↦ u₁ y t) x i i := by
    intro x t
    have hdt : deriv (u₁ x) t = 4 := by
      have h : HasDerivAt (u₁ x) 4 t := by
        simpa [u₁] using ((hasDerivAt_id t).const_mul (4 : ℝ)).const_add (‖x‖ ^ 2)
      exact h.deriv
    have hhess : ∀ i : Fin 2, hessianMatrix (fun y ↦ u₁ y t) x i i = 2 := by
      intro i
      have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ u₁ y t) =
          fun y ↦ inner ℝ y y + 4 * t := funext fun y ↦ by
        simp [u₁]
      have hfd1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ u₁ y t) =
          fun y ↦ (2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) y := by
        funext y
        rw [hfn]
        have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ z z + 4 * t)
            ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) y) y := by
          have h1 := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
          refine (h1.add_const (4 * t)).congr_fderiv ?_
          ext v
          simp [real_inner_comm]
          ring
        exact hd.fderiv
      have hfd2 : fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ u₁ y t)) x =
          (2 : ℝ) •
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap := by
        rw [hfd1]
        let L₂ :=
          (2 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap
        exact L₂.hasFDerivAt.fderiv
      rw [hessianMatrix_apply, hfd2]
      simp
    rw [hdt]
    simp_rw [hhess]
    norm_num
  have huniq := smooth_nonlinear_parabolic_unique
    (Q := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (Ω_jet := Set.univ) (F := F)
    (t₀ := 0) (t₁ := 1) (u₁ := u₁) (u₂ := u)
    Metric.isOpen_ball Metric.isBounded_ball zero_lt_one isOpen_univ hF_sm
    (fun _ _ ↦ hu₁_sm.contDiffAt) hu_sm
    (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun x _ t _ ↦ hu₁_pde x t) hu_pde
    (fun x hx ↦ by simp [u₁, hinit x hx])
    (fun x hx t ht ↦ by simpa [u₁] using (hlat x hx t ht).symm)
    (fun _ _ _ _ ↦ ⟨1, 1, by
      have hF_eq : (fun R : Matrix (Fin 2) (Fin 2) ℝ ↦ ∑ i : Fin 2, R i i) =
          fun R ↦ (∑ i : Fin 2, R i i) + 0 := funext fun _ ↦ (add_zero _).symm
      dsimp only [F]
      rw [hF_eq, matrixPartialDeriv_trace_add_const]
      exact isUniformlyParabolicMatrix_one⟩)
  intro x hx t ht
  exact (huniq x hx t ht).symm

end Witnesses

end TauCeti.PDE

end
