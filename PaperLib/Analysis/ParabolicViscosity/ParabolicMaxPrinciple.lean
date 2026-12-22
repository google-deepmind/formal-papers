/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicViscosity.ParabolicSums
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Order

/-!
# Multi-Time Parabolic Maximum Principles and First-Touching Lemmas

Parabolic maximum and minimum principles for sums of semicontinuous functions with smooth test
functions, two-variable `(x, y; t, s)` difference specialization, first-touching predicates and
backward-cone reductions under left-continuity, and a sharp counterexample showing left-continuity
cannot be dropped for discontinuous upper semicontinuous functions.

## Main declarations

* `TauCeti.PDE.mem_parabolicSuperjet_of_taylor`,
  `TauCeti.PDE.parabolic_taylor_of_contDiffAt_spatial_time`,
  `TauCeti.PDE.mem_parabolicSuperjet_of_contDiffAt_spatial_time`,
  `TauCeti.PDE.mem_parabolicSubjet_of_contDiffAt_spatial_time`: multi-time parabolic Taylor
  superjet and subjet characterizations.
* `TauCeti.PDE.parabolic_max_principle_superjet`, `TauCeti.PDE.parabolic_min_principle_subjet`,
  `TauCeti.PDE.parabolic_max_principle_of_contDiff`,
  `TauCeti.PDE.parabolic_min_principle_of_contDiff`: multi-time parabolic maximum and minimum
  principles for semicontinuous functions.
* `TauCeti.PDE.parabolic_min_principle_two_var`: two-variable `(x, y; t, s)` difference
  specialization returning `X, Y : Matrix (Fin d) (Fin d) ℝ` with
  `H - κ • H ^ 2 ≤ Matrix.fromBlocks X 0 0 (-Y) ≤ (κ⁻¹ + ‖H‖) • 1`.
* `TauCeti.PDE.TouchesFirstTimeFromBelow`, `TauCeti.PDE.TouchesFirstTimeFromAbove`: first-touching
  predicates relative to the Euclidean norm on time tuples.
* `TauCeti.PDE.backward_le_of_touchesFirstTimeFromBelow`,
  `TauCeti.PDE.backward_ge_of_touchesFirstTimeFromAbove`,
  `TauCeti.PDE.parabolic_max_principle_of_touchesFirstTimeFromBelow`,
  `TauCeti.PDE.parabolic_min_principle_of_touchesFirstTimeFromAbove`: backward-cone reduction and
  first-touching parabolic maximum/minimum principles.
* `TauCeti.PDE.exists_discontinuous_usc_counterexample_first_touching`: sharp counterexample
  showing left-continuity cannot be dropped from first-touching backward-cone reductions.
* `TauCeti.PDE.parabolic_min_principle_two_var_witness`: nontrivial `Fin 2` non-vacuity witness.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Matrix Metric Set
open scoped Gradient RealInnerProductSpace Topology MatrixOrder Matrix.Norms.L2Operator

/-! ### Part 1: Multi-Time Parabolic Taylor Superjet and Subjet Lemmas -/

section ParabolicTaylor

variable {β κ : Type*} [Fintype β] [Fintype κ]

/-- If `u - φ` attains a backward local maximum on `Ω × S` at `(x₀, t₀)` and `φ` admits the
multi-time parabolic Taylor expansion with `(a, p, A)`, then
`(a, p, A) ∈ parabolicSuperjet Ω S u x₀ t₀`. -/
theorem mem_parabolicSuperjet_of_taylor {Ω : Set (EuclideanSpace ℝ β)} {S : Set (κ → ℝ)}
    {u φ : EuclideanSpace ℝ β → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ β} {t₀ a : κ → ℝ}
    {A : Matrix β β ℝ} (hA : A.IsSymm)
    (hmax : ∃ r > 0, ∀ x ∈ Ω, ∀ t ∈ S, (∀ i, t i ≤ t₀ i) →
      ‖x - x₀‖ < r → (∑ i, (t₀ i - t i)) < r → u x t - φ x t ≤ u x₀ t₀ - φ x₀ t₀)
    (htaylor : ∀ ε > 0, ∃ δ > 0, ∀ x t, (∀ i, t i ≤ t₀ i) →
      ‖x - x₀‖ < δ → (∑ i, (t₀ i - t i)) < δ →
        |φ x t - (φ x₀ t₀ + (∑ i, a i * (t i - t₀ i)) + ⟪p, x - x₀⟫ +
          (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (A *ᵥ (x - x₀).ofLp)))| ≤
          ε * ((∑ i, (t₀ i - t i)) + ‖x - x₀‖ ^ 2)) :
    (a, p, A) ∈ parabolicSuperjet Ω S u x₀ t₀ := by
  refine ⟨hA, fun ε hε ↦ ?_⟩
  obtain ⟨r, hr, hloc⟩ := hmax
  obtain ⟨δ, hδ, hT⟩ := htaylor ε hε
  refine ⟨min r δ, lt_min hr hδ, fun x hxΩ t htS htle hdx hdt ↦ ?_⟩
  have h1 := hloc x hxΩ t htS htle (hdx.trans_le (min_le_left _ _))
    (hdt.trans_le (min_le_left _ _))
  have h2 := (abs_le.mp (hT x t htle (hdx.trans_le (min_le_right _ _))
    (hdt.trans_le (min_le_right _ _)))).2
  linarith

private lemma spatial_c2_taylor_eps [DecidableEq β] {f : EuclideanSpace ℝ β → ℝ}
    {x₀ : EuclideanSpace ℝ β} (hf : ContDiffAt ℝ 2 f x₀) :
    let H : Matrix β β ℝ :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator f x₀)
    ∀ ε > 0, ∃ δ > 0, ∀ x : EuclideanSpace ℝ β, ‖x - x₀‖ < δ →
      |f x - (f x₀ + ⟪∇ f x₀, x - x₀⟫ +
        (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (H *ᵥ (x - x₀).ofLp)))| ≤ ε * ‖x - x₀‖ ^ 2 := by
  intro H ε hε
  have hH_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) H = TauCeti.hessianOperator f x₀ :=
    (Matrix.toEuclideanCLM (n := β) (𝕜 := ℝ)).apply_symm_apply _
  obtain ⟨r₁, hr₁, hdiff_ball⟩ := Metric.eventually_nhds_iff.mp
    ((hf.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt two_ne_zero)
  have hfderiv_diff : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x₀) x₀ :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨r₂, hr₂, hfderiv_bd⟩ := Metric.eventually_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO.mp hfderiv_diff).bound hε)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx_dist ↦ ?_⟩
  set h := x - x₀; set D := fderiv ℝ f x₀; set D2 := fderiv ℝ (fderiv ℝ f) x₀
  set g : ℝ → ℝ := fun s ↦ f (x₀ + s • h) - f x₀ - s * D h - (s ^ 2 / 2) * D2 h h
  have hth_dist : ∀ s ∈ Icc (0 : ℝ) 1, dist (x₀ + s • h) x₀ < min r₁ r₂ := fun s hs ↦ by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans_lt (by rwa [one_mul])
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt g ((fderiv ℝ f (x₀ + s • h) - D - D2 (s • h)) h) s := fun s hs ↦ by
    have h1 := (hdiff_ball ((hth_dist s hs).trans_le (min_le_left _ _))).hasFDerivAt
      |>.comp_hasDerivAt s
        (by simpa only [one_smul] using ((hasDerivAt_id' s).smul_const h).const_add x₀)
    have h2 : HasDerivAt (fun r : ℝ ↦ r * D h) (D h) s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const (D h)
    have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := by
      convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
    exact (((h1.sub_const (f x₀)).sub h2).sub (hsq.mul_const _)).congr_deriv
      (by simp only [sub_apply, map_smul, smul_apply, smul_eq_mul])
  have hg_bd : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(fderiv ℝ f (x₀ + s • h) - D - D2 (s • h)) h‖ ≤ ε * ‖h‖ ^ 2 := fun s hs ↦ by
    have hfd : ‖fderiv ℝ f (x₀ + s • h) - D - D2 (s • h)‖ ≤ ε * ‖s • h‖ := by
      simpa only [add_sub_cancel_left] using
        hfderiv_bd ((hth_dist s hs).trans_le (min_le_right _ _))
    calc _ ≤ _ * ‖h‖ := ContinuousLinearMap.le_opNorm _ h
      _ ≤ (ε * ‖s • h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hfd (norm_nonneg _)
      _ = ε * (s * ‖h‖ ^ 2) := by rw [norm_smul, Real.norm_of_nonneg hs.1]; ring
      _ ≤ ε * ‖h‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hs.2) hε.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt) hg_bd (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 = f x - (f x₀ + ⟪∇ f x₀, h⟫ + (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (H *ᵥ h.ofLp))) := by
    have hgrad : D h = ⟪∇ f x₀, h⟫ := by rw [gradient, InnerProductSpace.toDual_symm_apply]
    have hhess : D2 h h = h.ofLp ⬝ᵥ (H *ᵥ h.ofLp) := by
      rw [← TauCeti.inner_hessianOperator_left, ← hH_clm, real_inner_comm,
        Matrix.inner_toEuclideanCLM]
    simp only [g, one_smul, add_sub_cancel, one_mul, one_pow, hgrad, hhess, h]; ring
  rw [hg1, show g 0 = 0 by simp [g], sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs,
    abs_of_pos zero_lt_one, mul_one] at hmvt
  exact hmvt

/-- Multi-time parabolic Taylor expansion of `φ : EuclideanSpace ℝ β → (κ → ℝ) → ℝ` when
`x ↦ φ x t₀` is `C²` at `x₀` and `t ↦ φ x t` is continuously differentiable in a neighborhood of
`(x₀, t₀)`. -/
theorem parabolic_taylor_of_contDiffAt_spatial_time [DecidableEq β] [DecidableEq κ]
    {φ : EuclideanSpace ℝ β → (κ → ℝ) → ℝ} {x₀ : EuclideanSpace ℝ β} {t₀ : κ → ℝ}
    (hφ_x : ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀)
    (hφ_t : ∀ᶠ q : EuclideanSpace ℝ β × (κ → ℝ) in 𝓝 (x₀, t₀),
      DifferentiableAt ℝ (fun t ↦ φ q.1 t) q.2)
    (hφ_t_cont : ContinuousAt
      (fun q : EuclideanSpace ℝ β × (κ → ℝ) ↦ fderiv ℝ (fun t ↦ φ q.1 t) q.2) (x₀, t₀)) :
    let a : κ → ℝ := fun i ↦ fderiv ℝ (fun t ↦ φ x₀ t) t₀ (Pi.single i 1)
    let p : EuclideanSpace ℝ β := ∇ (fun x ↦ φ x t₀) x₀
    let H : Matrix β β ℝ :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator (fun x ↦ φ x t₀) x₀)
    ∀ ε > 0, ∃ δ > 0, ∀ x t, (∀ i, t i ≤ t₀ i) →
      ‖x - x₀‖ < δ → (∑ i, (t₀ i - t i)) < δ →
        |φ x t - (φ x₀ t₀ + (∑ i, a i * (t i - t₀ i)) + ⟪p, x - x₀⟫ +
          (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (H *ᵥ (x - x₀).ofLp)))| ≤
          ε * ((∑ i, (t₀ i - t i)) + ‖x - x₀‖ ^ 2) := by
  intro a p H ε hε
  obtain ⟨δx, hδx, hxt⟩ := spatial_c2_taylor_eps hφ_x ε hε
  obtain ⟨r, hr, hr_all⟩ := Metric.eventually_nhds_iff.mp
    (hφ_t.and (Metric.tendsto_nhds.mp hφ_t_cont.tendsto ε hε))
  refine ⟨min δx r, lt_min hδx hr, fun x t htle hdx hdt ↦ ?_⟩
  set L₀ : (κ → ℝ) →L[ℝ] ℝ := fderiv ℝ (fun s ↦ φ x₀ s) t₀
  have hL₀_eq : L₀ (t - t₀) = ∑ i, a i * (t i - t₀ i) := by
    have ht_decomp : t - t₀ = ∑ i, (t i - t₀ i) • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [ht_decomp]
    simp only [map_sum, map_smul, smul_eq_mul, a]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hnorm_t : ‖t - t₀‖ ≤ ∑ i, (t₀ i - t i) := by
    refine (pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (htle i))).mpr fun i ↦ ?_
    have hi : ‖(t - t₀) i‖ = t₀ i - t i := by
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (htle i)), neg_sub]
    rw [hi]
    exact Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (htle j)) (Finset.mem_univ i)
  have htime : |φ x t - (φ x t₀ + L₀ (t - t₀))| ≤ ε * (∑ i, (t₀ i - t i)) := by
    set g : ℝ → ℝ := fun s ↦ φ x (t₀ + s • (t - t₀)) - s * L₀ (t - t₀)
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, dist (x, t₀ + s • (t - t₀)) (x₀, t₀) < r := fun s hs ↦ by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs.1]
      refine max_lt (hdx.trans_le (min_le_right _ _)) ?_
      calc s * ‖t - t₀‖ ≤ 1 * ‖t - t₀‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ = ‖t - t₀‖ := one_mul _
        _ ≤ ∑ i, (t₀ i - t i) := hnorm_t
        _ < r := hdt.trans_le (min_le_right _ _)
    have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt g ((fderiv ℝ (fun τ ↦ φ x τ) (t₀ + s • (t - t₀)) - L₀) (t - t₀)) s :=
      fun s hs ↦ by
        have h1 := (hr_all (hseg s hs)).1.hasFDerivAt.comp_hasDerivAt s
          (by simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (t - t₀)).const_add t₀)
        have h2 : HasDerivAt (fun u : ℝ ↦ u * L₀ (t - t₀)) (L₀ (t - t₀)) s := by
          simpa only [one_mul] using (hasDerivAt_id' s).mul_const (L₀ (t - t₀))
        exact (h1.sub h2).congr_deriv (by simp)
    have hg_bd : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(fderiv ℝ (fun τ ↦ φ x τ) (t₀ + s • (t - t₀)) - L₀) (t - t₀)‖ ≤
          ε * (∑ i, (t₀ i - t i)) := fun s hs ↦ by
      have hfd : ‖fderiv ℝ (fun τ ↦ φ x τ) (t₀ + s • (t - t₀)) - L₀‖ ≤ ε := by
        simpa only [dist_eq_norm] using (hr_all (hseg s hs)).2.le
      calc _ ≤ ‖fderiv ℝ (fun τ ↦ φ x τ) (t₀ + s • (t - t₀)) - L₀‖ * ‖t - t₀‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ε * ‖t - t₀‖ := mul_le_mul_of_nonneg_right hfd (norm_nonneg _)
        _ ≤ ε * (∑ i, (t₀ i - t i)) := mul_le_mul_of_nonneg_left hnorm_t hε.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt) hg_bd (convex_Icc 0 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hg1 : g 1 = φ x t - L₀ (t - t₀) := by simp [g]
    have hg0 : g 0 = φ x t₀ := by simp [g]
    rw [hg1, hg0, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_of_pos zero_lt_one,
      mul_one] at hmvt
    simpa only [sub_sub, add_comm] using hmvt
  have hsp := hxt x (hdx.trans_le (min_le_left _ _))
  set Q : ℝ := φ x₀ t₀ + ⟪p, x - x₀⟫ + (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (H *ᵥ (x - x₀).ofLp))
  have hsplit : φ x t - (φ x₀ t₀ + (∑ i, a i * (t i - t₀ i)) + ⟪p, x - x₀⟫ +
      (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (H *ᵥ (x - x₀).ofLp))) =
      (φ x t - (φ x t₀ + L₀ (t - t₀))) + (φ x t₀ - Q) := by
    rw [hL₀_eq]; dsimp only [Q]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add htime hsp).trans_eq (by ring))

private lemma isSymm_hessianMatrix [DecidableEq β] {f : EuclideanSpace ℝ β → ℝ}
    {x₀ : EuclideanSpace ℝ β} (hf : ContDiffAt ℝ 2 f x₀) :
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator f x₀)).IsSymm := by
  set H : Matrix β β ℝ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator f x₀)
  have hH_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) H = TauCeti.hessianOperator f x₀ :=
    (Matrix.toEuclideanCLM (n := β) (𝕜 := ℝ)).apply_symm_apply _
  rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff]
  intro v w
  simpa only [← Matrix.toEuclideanCLM_apply, hH_clm, ContinuousLinearMap.coe_coe] using
    hf.isSelfAdjoint_hessianOperator.isSymmetric v w

/-- If `u - φ` attains a backward local maximum on `Ω × S` at `(x₀, t₀)`, with `x ↦ φ x t₀` `C²`
at `x₀` and `t ↦ φ x t` continuously differentiable near `(x₀, t₀)`, then
`(∂_t φ(x₀, t₀), ∇_x φ(x₀, t₀), D²_x φ(x₀, t₀)) ∈ parabolicSuperjet Ω S u x₀ t₀`. -/
theorem mem_parabolicSuperjet_of_contDiffAt_spatial_time [DecidableEq β] [DecidableEq κ]
    {Ω : Set (EuclideanSpace ℝ β)} {S : Set (κ → ℝ)}
    {u φ : EuclideanSpace ℝ β → (κ → ℝ) → ℝ} {x₀ : EuclideanSpace ℝ β} {t₀ : κ → ℝ}
    (hφ_x : ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀)
    (hφ_t : ∀ᶠ q : EuclideanSpace ℝ β × (κ → ℝ) in 𝓝 (x₀, t₀),
      DifferentiableAt ℝ (fun t ↦ φ q.1 t) q.2)
    (hφ_t_cont : ContinuousAt
      (fun q : EuclideanSpace ℝ β × (κ → ℝ) ↦ fderiv ℝ (fun t ↦ φ q.1 t) q.2) (x₀, t₀))
    (hmax : ∃ r > 0, ∀ x ∈ Ω, ∀ t ∈ S, (∀ i, t i ≤ t₀ i) →
      ‖x - x₀‖ < r → (∑ i, (t₀ i - t i)) < r → u x t - φ x t ≤ u x₀ t₀ - φ x₀ t₀) :
    (fun i ↦ fderiv ℝ (fun t ↦ φ x₀ t) t₀ (Pi.single i 1),
      ∇ (fun x ↦ φ x t₀) x₀,
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator (fun x ↦ φ x t₀) x₀)) ∈
      parabolicSuperjet Ω S u x₀ t₀ :=
  mem_parabolicSuperjet_of_taylor (isSymm_hessianMatrix hφ_x) hmax
    (parabolic_taylor_of_contDiffAt_spatial_time hφ_x hφ_t hφ_t_cont)

/-- Dual subjet criterion: if `u - φ` attains a backward local minimum on `Ω × S` at `(x₀, t₀)`,
with `x ↦ φ x t₀` `C²` at `x₀` and `t ↦ φ x t` continuously differentiable near `(x₀, t₀)`, then
`(∂_t φ(x₀, t₀), ∇_x φ(x₀, t₀), D²_x φ(x₀, t₀)) ∈ parabolicSubjet Ω S u x₀ t₀`. -/
theorem mem_parabolicSubjet_of_contDiffAt_spatial_time [DecidableEq β] [DecidableEq κ]
    {Ω : Set (EuclideanSpace ℝ β)} {S : Set (κ → ℝ)}
    {u φ : EuclideanSpace ℝ β → (κ → ℝ) → ℝ} {x₀ : EuclideanSpace ℝ β} {t₀ : κ → ℝ}
    (hφ_x : ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀)
    (hφ_t : ∀ᶠ q : EuclideanSpace ℝ β × (κ → ℝ) in 𝓝 (x₀, t₀),
      DifferentiableAt ℝ (fun t ↦ φ q.1 t) q.2)
    (hφ_t_cont : ContinuousAt
      (fun q : EuclideanSpace ℝ β × (κ → ℝ) ↦ fderiv ℝ (fun t ↦ φ q.1 t) q.2) (x₀, t₀))
    (hmin : ∃ r > 0, ∀ x ∈ Ω, ∀ t ∈ S, (∀ i, t i ≤ t₀ i) →
      ‖x - x₀‖ < r → (∑ i, (t₀ i - t i)) < r → u x₀ t₀ - φ x₀ t₀ ≤ u x t - φ x t) :
    (fun i ↦ fderiv ℝ (fun t ↦ φ x₀ t) t₀ (Pi.single i 1),
      ∇ (fun x ↦ φ x t₀) x₀,
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator (fun x ↦ φ x t₀) x₀)) ∈
      parabolicSubjet Ω S u x₀ t₀ := by
  rw [mem_parabolicSubjet_iff_neg]
  have hmax : ∃ r > 0, ∀ x ∈ Ω, ∀ t ∈ S, (∀ i, t i ≤ t₀ i) →
      ‖x - x₀‖ < r → (∑ i, (t₀ i - t i)) < r → (-u x t) - (-φ x t) ≤ (-u x₀ t₀) - (-φ x₀ t₀) := by
    obtain ⟨r, hr, hloc⟩ := hmin
    exact ⟨r, hr, fun x hx t ht htle hdx hdt ↦ by linarith [hloc x hx t ht htle hdx hdt]⟩
  have hT := parabolic_taylor_of_contDiffAt_spatial_time hφ_x hφ_t hφ_t_cont
  refine mem_parabolicSuperjet_of_taylor (isSymm_hessianMatrix hφ_x).neg hmax fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hle⟩ := hT ε hε
  refine ⟨δ, hδ, fun x t htle hdx hdt ↦ ?_⟩
  have h1 := hle x t htle hdx hdt
  have hsum : (∑ i, (-fun j ↦ fderiv ℝ (fun s ↦ φ x₀ s) t₀ (Pi.single j 1)) i * (t i - t₀ i)) =
      -(∑ i, fderiv ℝ (fun s ↦ φ x₀ s) t₀ (Pi.single i 1) * (t i - t₀ i)) := by
    simp [Finset.sum_neg_distrib]
  rw [hsum, inner_neg_left, Matrix.neg_mulVec, dotProduct_neg]
  set H : Matrix β β ℝ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator (fun x ↦ φ x t₀) x₀)
  set dtTerm : ℝ := ∑ i, fderiv ℝ (fun s ↦ φ x₀ s) t₀ (Pi.single i 1) * (t i - t₀ i)
  have hrew : -φ x t - (-φ x₀ t₀ + -dtTerm + -⟪∇ (fun x ↦ φ x t₀) x₀, x - x₀⟫ +
      (1 / 2 : ℝ) * -((x - x₀).ofLp ⬝ᵥ (H *ᵥ (x - x₀).ofLp))) =
      -(φ x t - (φ x₀ t₀ + dtTerm + ⟪∇ (fun x ↦ φ x t₀) x₀, x - x₀⟫ +
        (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (H *ᵥ (x - x₀).ofLp)))) := by ring
  rw [hrew, abs_neg]; exact h1

end ParabolicTaylor

/-! ### Part 2: Parabolic Maximum and Minimum Principles -/

section MaxPrinciples

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
variable {Ω : ∀ i, Set (EuclideanSpace ℝ (α i))} {I : ι → Set ℝ}
variable {u : ∀ i, EuclideanSpace ℝ (α i) → ℝ → ℝ}
variable {φ : EuclideanSpace ℝ (Σ i, α i) → (ι → ℝ) → ℝ}
variable {x₀ : ∀ i, EuclideanSpace ℝ (α i)} {t₀ : ι → ℝ} {κ : ℝ}

/-- **Parabolic Maximum Principle I** (jet form):
if `Z(z, t) = ∑ i, u i (sigmaUnpack z i) (t i) - φ z t` attains a backward local maximum at
`(sigmaPack x₀, t₀)` and `φ` has parabolic Taylor data `(a, sigmaPack p, A)`, then for every
`κ > 0` there exist symmetric `X i` with
`(a i, p i, X i) ∈ parabolicSuperjet1Closure (Ω i) (I i) (u i) (x₀ i) (t₀ i)` and
`-(κ⁻¹ + ‖A‖) • 1 ≤ blockDiagonal' X ≤ A + κ • A ^ 2`. -/
theorem parabolic_max_principle_superjet [∀ i, LocallyCompactSpace (Ω i)]
    {p : ∀ i, EuclideanSpace ℝ (α i)} {a : ι → ℝ} {A : Matrix (Σ i, α i) (Σ i, α i) ℝ}
    (hI : ∀ i, (I i).OrdConnected) (hx₀ : ∀ i, x₀ i ∈ Ω i) (ht₀ : ∀ i, t₀ i ∈ I i)
    (hu : ∀ i, UpperSemicontinuousOn (Function.uncurry (u i)) (Ω i ×ˢ I i))
    (hA : A.IsSymm)
    (hmax : ∃ r > 0, ∀ z ∈ {z | ∀ i, sigmaUnpack z i ∈ Ω i}, ∀ t ∈ {t | ∀ i, t i ∈ I i},
      (∀ i, t i ≤ t₀ i) → ‖z - sigmaPack x₀‖ < r → (∑ i, (t₀ i - t i)) < r →
        (∑ i, u i (sigmaUnpack z i) (t i)) - φ z t ≤
          (∑ i, u i (x₀ i) (t₀ i)) - φ (sigmaPack x₀) t₀)
    (htaylor : ∀ ε > 0, ∃ δ > 0, ∀ z t, (∀ i, t i ≤ t₀ i) →
      ‖z - sigmaPack x₀‖ < δ → (∑ i, (t₀ i - t i)) < δ →
        |φ z t - (φ (sigmaPack x₀) t₀ + (∑ i, a i * (t i - t₀ i)) +
          ⟪sigmaPack p, z - sigmaPack x₀⟫ +
          (1 / 2 : ℝ) * ((z - sigmaPack x₀).ofLp ⬝ᵥ (A *ᵥ (z - sigmaPack x₀).ofLp)))| ≤
          ε * ((∑ i, (t₀ i - t i)) + ‖z - sigmaPack x₀‖ ^ 2))
    (hκ : 0 < κ) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (a i, p i, X i) ∈ parabolicSuperjet1Closure (Ω i) (I i) (u i) (x₀ i) (t₀ i)) ∧
      -((κ⁻¹ + ‖A‖) • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤
        Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤ A + κ • (A ^ 2) := by
  have hjet : (a, sigmaPack p, A) ∈
      parabolicSuperjet {z | ∀ i, sigmaUnpack z i ∈ Ω i} {t | ∀ i, t i ∈ I i}
        (fun z t ↦ ∑ i, u i (sigmaUnpack z i) (t i)) (sigmaPack x₀) t₀ := by
    refine mem_parabolicSuperjet_of_taylor hA ?_ htaylor
    obtain ⟨r, hr, hloc⟩ := hmax
    exact ⟨r, hr, fun z hz t ht htle hdz hdt ↦ by
      simpa only [sigmaUnpack_sigmaPack] using hloc z hz t ht htle hdz hdt⟩
  exact parabolic_theorem_on_sums hI hx₀ ht₀ hu hjet hκ

/-- **Parabolic Maximum Principle II** (jet form):
if `Z(z, t) = ∑ i, u i (sigmaUnpack z i) (t i) - φ z t` attains a backward local minimum at
`(sigmaPack x₀, t₀)` with `u i` lower semicontinuous and `φ` having parabolic Taylor data
`(a, sigmaPack p, A)`, then for every `κ > 0` there exist symmetric `X i` with
`(a i, p i, X i) ∈ parabolicSubjet1Closure (Ω i) (I i) (u i) (x₀ i) (t₀ i)` and
`A - κ • A ^ 2 ≤ blockDiagonal' X ≤ (κ⁻¹ + ‖A‖) • 1`. -/
theorem parabolic_min_principle_subjet [∀ i, LocallyCompactSpace (Ω i)]
    {p : ∀ i, EuclideanSpace ℝ (α i)} {a : ι → ℝ} {A : Matrix (Σ i, α i) (Σ i, α i) ℝ}
    (hI : ∀ i, (I i).OrdConnected) (hx₀ : ∀ i, x₀ i ∈ Ω i) (ht₀ : ∀ i, t₀ i ∈ I i)
    (hu : ∀ i, LowerSemicontinuousOn (Function.uncurry (u i)) (Ω i ×ˢ I i))
    (hA : A.IsSymm)
    (hmin : ∃ r > 0, ∀ z ∈ {z | ∀ i, sigmaUnpack z i ∈ Ω i}, ∀ t ∈ {t | ∀ i, t i ∈ I i},
      (∀ i, t i ≤ t₀ i) → ‖z - sigmaPack x₀‖ < r → (∑ i, (t₀ i - t i)) < r →
        (∑ i, u i (x₀ i) (t₀ i)) - φ (sigmaPack x₀) t₀ ≤
          (∑ i, u i (sigmaUnpack z i) (t i)) - φ z t)
    (htaylor : ∀ ε > 0, ∃ δ > 0, ∀ z t, (∀ i, t i ≤ t₀ i) →
      ‖z - sigmaPack x₀‖ < δ → (∑ i, (t₀ i - t i)) < δ →
        |φ z t - (φ (sigmaPack x₀) t₀ + (∑ i, a i * (t i - t₀ i)) +
          ⟪sigmaPack p, z - sigmaPack x₀⟫ +
          (1 / 2 : ℝ) * ((z - sigmaPack x₀).ofLp ⬝ᵥ (A *ᵥ (z - sigmaPack x₀).ofLp)))| ≤
          ε * ((∑ i, (t₀ i - t i)) + ‖z - sigmaPack x₀‖ ^ 2))
    (hκ : 0 < κ) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (a i, p i, X i) ∈ parabolicSubjet1Closure (Ω i) (I i) (u i) (x₀ i) (t₀ i)) ∧
      A - κ • (A ^ 2) ≤ Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤ (κ⁻¹ + ‖A‖) • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ) := by
  have hjet : (a, sigmaPack p, A) ∈
      parabolicSubjet {z | ∀ i, sigmaUnpack z i ∈ Ω i} {t | ∀ i, t i ∈ I i}
        (fun z t ↦ ∑ i, u i (sigmaUnpack z i) (t i)) (sigmaPack x₀) t₀ := by
    rw [mem_parabolicSubjet_iff_neg]
    refine mem_parabolicSuperjet_of_taylor (φ := fun z t ↦ -φ z t) hA.neg ?_ fun ε hε ↦ ?_
    · obtain ⟨r, hr, hloc⟩ := hmin
      refine ⟨r, hr, fun z hz t ht htle hdz hdt ↦ ?_⟩
      have h1 := hloc z hz t ht htle hdz hdt
      simp only [sigmaUnpack_sigmaPack]; linarith
    · obtain ⟨δ, hδ, hle⟩ := htaylor ε hε
      refine ⟨δ, hδ, fun z t htle hdz hdt ↦ ?_⟩
      have h1 := hle z t htle hdz hdt
      have hsum : (∑ i, (-a) i * (t i - t₀ i)) = -(∑ i, a i * (t i - t₀ i)) := by
        simp [Finset.sum_neg_distrib]
      rw [hsum, inner_neg_left, Matrix.neg_mulVec, dotProduct_neg]
      have hrew : -φ z t - (-φ (sigmaPack x₀) t₀ + -(∑ i, a i * (t i - t₀ i)) +
          -⟪sigmaPack p, z - sigmaPack x₀⟫ +
          (1 / 2 : ℝ) * -((z - sigmaPack x₀).ofLp ⬝ᵥ (A *ᵥ (z - sigmaPack x₀).ofLp))) =
          -(φ z t - (φ (sigmaPack x₀) t₀ + (∑ i, a i * (t i - t₀ i)) +
            ⟪sigmaPack p, z - sigmaPack x₀⟫ +
            (1 / 2 : ℝ) * ((z - sigmaPack x₀).ofLp ⬝ᵥ (A *ᵥ (z - sigmaPack x₀).ofLp)))) := by ring
      rw [hrew, abs_neg]; exact h1
  exact parabolic_theorem_on_sums_subjet hI hx₀ ht₀ hu hjet hκ

/-- **Parabolic Maximum Principle I (`C²`-in-space, `C¹`-in-time test function)**:
multi-time parabolic superjet closure conclusion at a backward local maximum of
`∑ i, u i - φ` for upper semicontinuous `u i`. -/
theorem parabolic_max_principle_of_contDiff [∀ i, LocallyCompactSpace (Ω i)]
    (hI : ∀ i, (I i).OrdConnected) (hx₀ : ∀ i, x₀ i ∈ Ω i) (ht₀ : ∀ i, t₀ i ∈ I i)
    (hu : ∀ i, UpperSemicontinuousOn (Function.uncurry (u i)) (Ω i ×ˢ I i))
    (hφ_x : ContDiffAt ℝ 2 (fun z ↦ φ z t₀) (sigmaPack x₀))
    (hφ_t : ∀ᶠ q : EuclideanSpace ℝ (Σ i, α i) × (ι → ℝ) in 𝓝 (sigmaPack x₀, t₀),
      DifferentiableAt ℝ (fun t ↦ φ q.1 t) q.2)
    (hφ_t_cont : ContinuousAt
      (fun q : EuclideanSpace ℝ (Σ i, α i) × (ι → ℝ) ↦ fderiv ℝ (fun t ↦ φ q.1 t) q.2)
      (sigmaPack x₀, t₀))
    (hmax : ∃ r > 0, ∀ z ∈ {z | ∀ i, sigmaUnpack z i ∈ Ω i}, ∀ t ∈ {t | ∀ i, t i ∈ I i},
      (∀ i, t i ≤ t₀ i) → ‖z - sigmaPack x₀‖ < r → (∑ i, (t₀ i - t i)) < r →
        (∑ i, u i (sigmaUnpack z i) (t i)) - φ z t ≤
          (∑ i, u i (x₀ i) (t₀ i)) - φ (sigmaPack x₀) t₀)
    (hκ : 0 < κ) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (fderiv ℝ (fun t ↦ φ (sigmaPack x₀) t) t₀ (Pi.single i 1),
          sigmaUnpack (∇ (fun z ↦ φ z t₀) (sigmaPack x₀)) i, X i) ∈
        parabolicSuperjet1Closure (Ω i) (I i) (u i) (x₀ i) (t₀ i)) ∧
      -((κ⁻¹ + ‖(Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
          (TauCeti.hessianOperator (fun z ↦ φ z t₀) (sigmaPack x₀))‖) •
        (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤ Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤
        (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
          (TauCeti.hessianOperator (fun z ↦ φ z t₀) (sigmaPack x₀)) +
        κ • (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
          (TauCeti.hessianOperator (fun z ↦ φ z t₀) (sigmaPack x₀))) ^ 2) := by
  have hjet := mem_parabolicSuperjet_of_contDiffAt_spatial_time
    (Ω := {z | ∀ i, sigmaUnpack z i ∈ Ω i}) (S := {t | ∀ i, t i ∈ I i})
    (u := fun z t ↦ ∑ i, u i (sigmaUnpack z i) (t i)) hφ_x hφ_t hφ_t_cont (by
      obtain ⟨r, hr, hloc⟩ := hmax
      exact ⟨r, hr, fun z hz t ht htle hdz hdt ↦ by
        simpa only [sigmaUnpack_sigmaPack] using hloc z hz t ht htle hdz hdt⟩)
  rw [← sigmaPack_sigmaUnpack (∇ (fun z ↦ φ z t₀) (sigmaPack x₀))] at hjet
  exact parabolic_theorem_on_sums hI hx₀ ht₀ hu hjet hκ

/-- **Parabolic Maximum Principle II (`C²`-in-space, `C¹`-in-time test function)**:
multi-time parabolic subjet closure conclusion at a backward local minimum of
`∑ i, u i - φ` for lower semicontinuous `u i`. -/
theorem parabolic_min_principle_of_contDiff [∀ i, LocallyCompactSpace (Ω i)]
    (hI : ∀ i, (I i).OrdConnected) (hx₀ : ∀ i, x₀ i ∈ Ω i) (ht₀ : ∀ i, t₀ i ∈ I i)
    (hu : ∀ i, LowerSemicontinuousOn (Function.uncurry (u i)) (Ω i ×ˢ I i))
    (hφ_x : ContDiffAt ℝ 2 (fun z ↦ φ z t₀) (sigmaPack x₀))
    (hφ_t : ∀ᶠ q : EuclideanSpace ℝ (Σ i, α i) × (ι → ℝ) in 𝓝 (sigmaPack x₀, t₀),
      DifferentiableAt ℝ (fun t ↦ φ q.1 t) q.2)
    (hφ_t_cont : ContinuousAt
      (fun q : EuclideanSpace ℝ (Σ i, α i) × (ι → ℝ) ↦ fderiv ℝ (fun t ↦ φ q.1 t) q.2)
      (sigmaPack x₀, t₀))
    (hmin : ∃ r > 0, ∀ z ∈ {z | ∀ i, sigmaUnpack z i ∈ Ω i}, ∀ t ∈ {t | ∀ i, t i ∈ I i},
      (∀ i, t i ≤ t₀ i) → ‖z - sigmaPack x₀‖ < r → (∑ i, (t₀ i - t i)) < r →
        (∑ i, u i (x₀ i) (t₀ i)) - φ (sigmaPack x₀) t₀ ≤
          (∑ i, u i (sigmaUnpack z i) (t i)) - φ z t)
    (hκ : 0 < κ) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (fderiv ℝ (fun t ↦ φ (sigmaPack x₀) t) t₀ (Pi.single i 1),
          sigmaUnpack (∇ (fun z ↦ φ z t₀) (sigmaPack x₀)) i, X i) ∈
        parabolicSubjet1Closure (Ω i) (I i) (u i) (x₀ i) (t₀ i)) ∧
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
          (TauCeti.hessianOperator (fun z ↦ φ z t₀) (sigmaPack x₀)) -
        κ • (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
          (TauCeti.hessianOperator (fun z ↦ φ z t₀) (sigmaPack x₀))) ^ 2) ≤
        Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤
        (κ⁻¹ + ‖(Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
          (TauCeti.hessianOperator (fun z ↦ φ z t₀) (sigmaPack x₀))‖) •
        (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ) := by
  have hjet := mem_parabolicSubjet_of_contDiffAt_spatial_time
    (Ω := {z | ∀ i, sigmaUnpack z i ∈ Ω i}) (S := {t | ∀ i, t i ∈ I i})
    (u := fun z t ↦ ∑ i, u i (sigmaUnpack z i) (t i)) hφ_x hφ_t hφ_t_cont (by
      obtain ⟨r, hr, hloc⟩ := hmin
      exact ⟨r, hr, fun z hz t ht htle hdz hdt ↦ by
        simpa only [sigmaUnpack_sigmaPack] using hloc z hz t ht htle hdz hdt⟩)
  rw [← sigmaPack_sigmaUnpack (∇ (fun z ↦ φ z t₀) (sigmaPack x₀))] at hjet
  exact parabolic_theorem_on_sums_subjet hI hx₀ ht₀ hu hjet hκ

end MaxPrinciples

/-! ### Part 3: Two-Variable `(x, y; t, s)` Difference Specialization -/

section TwoVarSpecialization

private def sumFin2Equiv (d : ℕ) : (Fin d ⊕ Fin d) ≃ (Σ _ : Fin 2, Fin d) where
  toFun
    | Sum.inl i => ⟨0, i⟩
    | Sum.inr i => ⟨1, i⟩
  invFun
    | ⟨⟨0, _⟩, i⟩ => Sum.inl i
    | ⟨⟨1, _⟩, i⟩ => Sum.inr i
  left_inv s := by rcases s with i | i <;> rfl
  right_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> rfl

private lemma reindex_isSymm {α β : Type*} (e : α ≃ β) {H : Matrix α α ℝ} (hH : H.IsSymm) :
    (Matrix.reindex e e H).IsSymm := by
  ext i j
  simpa only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using
    congrFun (congrFun hH (e.symm i)) (e.symm j)

private lemma reindex_le_iff {α β : Type*} [Finite α] [Finite β]
    (e : α ≃ β) {M N : Matrix α α ℝ} :
    Matrix.reindex e e M ≤ Matrix.reindex e e N ↔ M ≤ N := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β; classical
  rw [Matrix.le_iff, Matrix.le_iff]
  have hsub : Matrix.reindex e e N - Matrix.reindex e e M = Matrix.reindex e e (N - M) := by
    ext i j; simp [Matrix.reindex_apply]
  rw [hsub]
  constructor
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr ?_) fun v ↦ ?_
    · have hs := Matrix.isHermitian_iff_isSymm.mp h.isHermitian
      ext a b
      simpa only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply] using congrFun (congrFun hs (e a)) (e b)
    · have hpos := h.dotProduct_mulVec_nonneg (v ∘ e.symm)
      have heq : star (v ∘ e.symm) ⬝ᵥ (Matrix.reindex e e (N - M) *ᵥ (v ∘ e.symm)) =
          star v ⬝ᵥ ((N - M) *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Function.comp_apply,
          Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        rw [← Equiv.sum_comp e.symm]
      rwa [heq] at hpos
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr
        (reindex_isSymm e (Matrix.isHermitian_iff_isSymm.mp h.isHermitian))) fun w ↦ ?_
    have hpos := h.dotProduct_mulVec_nonneg (w ∘ e)
    have heq : star w ⬝ᵥ (Matrix.reindex e e (N - M) *ᵥ w) =
        star (w ∘ e) ⬝ᵥ ((N - M) *ᵥ (w ∘ e)) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Function.comp_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Equiv.symm_apply_apply]; congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    rwa [heq]

private lemma l2_opNorm_reindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (H : Matrix α α ℝ) :
    ‖Matrix.reindex e e H‖ = ‖H‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ), ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  set U : EuclideanSpace ℝ β → EuclideanSpace ℝ α := fun w ↦ WithLp.toLp 2 (w.ofLp ∘ e)
  set V : EuclideanSpace ℝ α → EuclideanSpace ℝ β := fun v ↦ WithLp.toLp 2 (v.ofLp ∘ e.symm)
  have hU_norm : ∀ w, ‖U w‖ = ‖w‖ := fun w ↦ by
    have hsq : ‖U w‖ ^ 2 = ‖w‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, U]
      exact Equiv.sum_comp e fun j ↦ (w.ofLp j) ^ 2
    nlinarith [norm_nonneg (U w), norm_nonneg w]
  have hV_norm : ∀ v, ‖V v‖ = ‖v‖ := fun v ↦ by
    have hsq : ‖V v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, V]
      exact Equiv.sum_comp e.symm fun i ↦ (v.ofLp i) ^ 2
    nlinarith [norm_nonneg (V v), norm_nonneg v]
  have hHU : ∀ w, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.reindex e e H) w‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H (U w)‖ := fun w ↦ by
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.reindex e e H) w‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H (U w)‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
        Matrix.toEuclideanCLM_apply_apply, U]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) ?_
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.reindex e e H) w),
      norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) H (U w))]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    rw [hHU w, ← hU_norm w]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) H).le_opNorm (U w)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hUV : U (V v) = v := by ext i; simp [U, V]
    have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H v‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.reindex e e H) (V v)‖ := by
      rw [hHU (V v), hUV]
    rw [h1, ← hV_norm v]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.reindex e e H)).le_opNorm (V v)

/-- **Two-variable `(x, y; t, s)` difference parabolic minimum principle**:
given locally compact `Ω₁, Ω₂ ⊆ EuclideanSpace ℝ (Fin d)`, `u₁` LSC on `Ω₁ × Ioc S₁ T₁`,
`u₂` USC on `Ω₂ × Ioc S₂ T₂`, and a test function `φ(x, y; t, s)` with parabolic Taylor data
`(a_t, a_s, p_x, p_y, H)` such that `u₁ x t - u₂ y s - φ x y t s` attains a backward local minimum
at `(x₀, y₀; t₀, s₀)`, for every `κ > 0` there exist symmetric `X, Y : Matrix (Fin d) (Fin d) ℝ`
such that `(a_t, p_x, X) ∈ parabolicSubjet1Closure Ω₁ (Ioc S₁ T₁) u₁ x₀ t₀`,
`(-a_s, -p_y, Y) ∈ parabolicSuperjet1Closure Ω₂ (Ioc S₂ T₂) u₂ y₀ s₀`, and
`H - κ • H ^ 2 ≤ Matrix.fromBlocks X 0 0 (-Y) ≤ (κ⁻¹ + ‖H‖) • 1`. -/
theorem parabolic_min_principle_two_var {d : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} [LocallyCompactSpace Ω₁] [LocallyCompactSpace Ω₂]
    {S₁ T₁ S₂ T₂ : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {x₀ y₀ p_x p_y : EuclideanSpace ℝ (Fin d)} {t₀ s₀ a_t a_s κ : ℝ}
    {H : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hx₀ : x₀ ∈ Ω₁) (hy₀ : y₀ ∈ Ω₂)
    (ht₀ : t₀ ∈ Ioc S₁ T₁) (hs₀ : s₀ ∈ Ioc S₂ T₂)
    (hu₁ : LowerSemicontinuousOn (Function.uncurry u₁) (Ω₁ ×ˢ Ioc S₁ T₁))
    (hu₂ : UpperSemicontinuousOn (Function.uncurry u₂) (Ω₂ ×ˢ Ioc S₂ T₂))
    (hH : H.IsSymm)
    (hmin : ∃ r > 0, ∀ x ∈ Ω₁, ∀ y ∈ Ω₂, ∀ t ∈ Ioc S₁ T₁, ∀ s ∈ Ioc S₂ T₂,
      t ≤ t₀ → s ≤ s₀ → ‖x - x₀‖ ^ 2 + ‖y - y₀‖ ^ 2 < r ^ 2 → (t₀ - t) + (s₀ - s) < r →
        u₁ x₀ t₀ - u₂ y₀ s₀ - φ x₀ y₀ t₀ s₀ ≤ u₁ x t - u₂ y s - φ x y t s)
    (htaylor : ∀ ε > 0, ∃ δ > 0, ∀ x y t s, t ≤ t₀ → s ≤ s₀ →
      ‖x - x₀‖ ^ 2 + ‖y - y₀‖ ^ 2 < δ ^ 2 → (t₀ - t) + (s₀ - s) < δ →
        |φ x y t s - (φ x₀ y₀ t₀ s₀ + a_t * (t - t₀) + a_s * (s - s₀) +
          ⟪p_x, x - x₀⟫ + ⟪p_y, y - y₀⟫ +
          (1 / 2 : ℝ) * (Sum.elim (x - x₀).ofLp (y - y₀).ofLp ⬝ᵥ
            (H *ᵥ Sum.elim (x - x₀).ofLp (y - y₀).ofLp)))| ≤
          ε * ((t₀ - t) + (s₀ - s) + ‖x - x₀‖ ^ 2 + ‖y - y₀‖ ^ 2))
    (hκ : 0 < κ) :
    ∃ X Y : Matrix (Fin d) (Fin d) ℝ,
      (a_t, p_x, X) ∈ parabolicSubjet1Closure Ω₁ (Ioc S₁ T₁) u₁ x₀ t₀ ∧
      (-a_s, -p_y, Y) ∈ parabolicSuperjet1Closure Ω₂ (Ioc S₂ T₂) u₂ y₀ s₀ ∧
      H - κ • (H ^ 2) ≤ Matrix.fromBlocks X 0 0 (-Y) ∧
      Matrix.fromBlocks X 0 0 (-Y) ≤
        (κ⁻¹ + ‖H‖) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) := by
  set Ω : Fin 2 → Set (EuclideanSpace ℝ (Fin d)) := ![Ω₁, Ω₂]
  set I : Fin 2 → Set ℝ := ![Ioc S₁ T₁, Ioc S₂ T₂]
  set u : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ := ![u₁, fun y s ↦ -u₂ y s]
  set x₀_vec : Fin 2 → EuclideanSpace ℝ (Fin d) := ![x₀, y₀]
  set t₀_vec : Fin 2 → ℝ := ![t₀, s₀]
  set p_vec : Fin 2 → EuclideanSpace ℝ (Fin d) := ![p_x, p_y]
  set a_vec : Fin 2 → ℝ := ![a_t, a_s]
  set e := sumFin2Equiv d
  set A : Matrix (Σ _ : Fin 2, Fin d) (Σ _ : Fin 2, Fin d) ℝ := Matrix.reindex e e H
  have : ∀ i : Fin 2, LocallyCompactSpace (Ω i) := fun i ↦ by
    fin_cases i
    · change LocallyCompactSpace Ω₁; infer_instance
    · change LocallyCompactSpace Ω₂; infer_instance
  have hI : ∀ i : Fin 2, (I i).OrdConnected := fun i ↦ by
    fin_cases i <;> exact Set.ordConnected_Ioc
  have hx₀' : ∀ i : Fin 2, x₀_vec i ∈ Ω i := fun i ↦ by fin_cases i <;> assumption
  have ht₀' : ∀ i : Fin 2, t₀_vec i ∈ I i := fun i ↦ by fin_cases i <;> assumption
  have hu' : ∀ i : Fin 2, LowerSemicontinuousOn (Function.uncurry (u i)) (Ω i ×ˢ I i) := fun i ↦ by
    fin_cases i
    · exact hu₁
    · exact hu₂.neg
  have hquad_eq : ∀ z : EuclideanSpace ℝ (Σ _ : Fin 2, Fin d),
      (z - sigmaPack x₀_vec).ofLp ⬝ᵥ (A *ᵥ (z - sigmaPack x₀_vec).ofLp) =
        Sum.elim (sigmaUnpack z 0 - x₀).ofLp (sigmaUnpack z 1 - y₀).ofLp ⬝ᵥ
          (H *ᵥ Sum.elim (sigmaUnpack z 0 - x₀).ofLp (sigmaUnpack z 1 - y₀).ofLp) := fun z ↦ by
    set w := Sum.elim (sigmaUnpack z 0 - x₀).ofLp (sigmaUnpack z 1 - y₀).ofLp
    have hcoord : ∀ s : Fin d ⊕ Fin d, (z - sigmaPack x₀_vec).ofLp (e s) = w s := fun s ↦ by
      rcases s with j | j <;> simp [e, sumFin2Equiv, w, x₀_vec, sigmaPack_apply, sigmaUnpack_apply]
    simp only [dotProduct, Matrix.mulVec, A, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [hcoord s₁]; congr 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun s₂ _ ↦ by
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hcoord s₂]
  have hnorm_eq : ∀ z : EuclideanSpace ℝ (Σ _ : Fin 2, Fin d),
      ‖z - sigmaPack x₀_vec‖ ^ 2 = ‖sigmaUnpack z 0 - x₀‖ ^ 2 + ‖sigmaUnpack z 1 - y₀‖ ^ 2 :=
    fun z ↦ by
      conv_lhs => rw [← sigmaPack_sigmaUnpack z]
      rw [← sigmaPack_sub, norm_sq_sigmaPack, Fin.sum_univ_two]
      rfl
  set φ' : EuclideanSpace ℝ (Σ _ : Fin 2, Fin d) → (Fin 2 → ℝ) → ℝ :=
    fun z t ↦ φ (sigmaUnpack z 0) (sigmaUnpack z 1) (t 0) (t 1)
  have hmin' : ∃ r > 0, ∀ z ∈ {z | ∀ i, sigmaUnpack z i ∈ Ω i}, ∀ t ∈ {t | ∀ i, t i ∈ I i},
      (∀ i, t i ≤ t₀_vec i) → ‖z - sigmaPack x₀_vec‖ < r → (∑ i, (t₀_vec i - t i)) < r →
        (∑ i, u i (x₀_vec i) (t₀_vec i)) - φ' (sigmaPack x₀_vec) t₀_vec ≤
          (∑ i, u i (sigmaUnpack z i) (t i)) - φ' z t := by
    obtain ⟨r, hr, hloc⟩ := hmin
    refine ⟨r, hr, fun z hz t ht htle hdz hdt ↦ ?_⟩
    have hsq : ‖sigmaUnpack z 0 - x₀‖ ^ 2 + ‖sigmaUnpack z 1 - y₀‖ ^ 2 < r ^ 2 := by
      rw [← hnorm_eq z]; nlinarith [norm_nonneg (z - sigmaPack x₀_vec)]
    have hdt' : (t₀ - t 0) + (s₀ - t 1) < r := by
      rw [Fin.sum_univ_two] at hdt
      simpa only [t₀_vec, Matrix.cons_val_zero, Matrix.cons_val_one] using hdt
    have h1 := hloc (sigmaUnpack z 0) (hz 0) (sigmaUnpack z 1) (hz 1) (t 0) (ht 0) (t 1) (ht 1)
      (htle 0) (htle 1) hsq hdt'
    simp only [Fin.sum_univ_two, u, x₀_vec, t₀_vec, φ', sigmaUnpack_sigmaPack, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 ⊢
    linarith
  have htaylor' : ∀ ε > 0, ∃ δ > 0, ∀ z t, (∀ i, t i ≤ t₀_vec i) →
      ‖z - sigmaPack x₀_vec‖ < δ → (∑ i, (t₀_vec i - t i)) < δ →
        |φ' z t - (φ' (sigmaPack x₀_vec) t₀_vec + (∑ i, a_vec i * (t i - t₀_vec i)) +
          ⟪sigmaPack p_vec, z - sigmaPack x₀_vec⟫ +
          (1 / 2 : ℝ) * ((z - sigmaPack x₀_vec).ofLp ⬝ᵥ (A *ᵥ (z - sigmaPack x₀_vec).ofLp)))| ≤
          ε * ((∑ i, (t₀_vec i - t i)) + ‖z - sigmaPack x₀_vec‖ ^ 2) := by
    intro ε hε
    obtain ⟨δ, hδ, hT⟩ := htaylor ε hε
    refine ⟨δ, hδ, fun z t htle hdz hdt ↦ ?_⟩
    have hsq : ‖sigmaUnpack z 0 - x₀‖ ^ 2 + ‖sigmaUnpack z 1 - y₀‖ ^ 2 < δ ^ 2 := by
      rw [← hnorm_eq z]; nlinarith [norm_nonneg (z - sigmaPack x₀_vec)]
    have hdt' : (t₀ - t 0) + (s₀ - t 1) < δ := by
      rw [Fin.sum_univ_two] at hdt
      simpa only [t₀_vec, Matrix.cons_val_zero, Matrix.cons_val_one] using hdt
    have h1 := hT (sigmaUnpack z 0) (sigmaUnpack z 1) (t 0) (t 1) (htle 0) (htle 1) hsq hdt'
    have hinner : ⟪sigmaPack p_vec, z - sigmaPack x₀_vec⟫ =
        ⟪p_x, sigmaUnpack z 0 - x₀⟫ + ⟪p_y, sigmaUnpack z 1 - y₀⟫ := by
      conv_lhs => rw [← sigmaPack_sigmaUnpack z, ← sigmaPack_sub, inner_sigmaPack]
      simp [Fin.sum_univ_two, p_vec, x₀_vec]
    rw [hquad_eq z, hnorm_eq z, hinner]
    simp only [Fin.sum_univ_two, φ', a_vec, t₀_vec, x₀_vec, sigmaUnpack_sigmaPack,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    set qTerm : ℝ := Sum.elim (sigmaUnpack z 0 - x₀).ofLp (sigmaUnpack z 1 - y₀).ofLp ⬝ᵥ
      (H *ᵥ Sum.elim (sigmaUnpack z 0 - x₀).ofLp (sigmaUnpack z 1 - y₀).ofLp)
    have hrew1 : φ (sigmaUnpack z 0) (sigmaUnpack z 1) (t 0) (t 1) -
        (φ x₀ y₀ t₀ s₀ + (a_t * (t 0 - t₀) + a_s * (t 1 - s₀)) +
          (⟪p_x, sigmaUnpack z 0 - x₀⟫ + ⟪p_y, sigmaUnpack z 1 - y₀⟫) + (1 / 2 : ℝ) * qTerm) =
        φ (sigmaUnpack z 0) (sigmaUnpack z 1) (t 0) (t 1) -
        (φ x₀ y₀ t₀ s₀ + a_t * (t 0 - t₀) + a_s * (t 1 - s₀) +
          ⟪p_x, sigmaUnpack z 0 - x₀⟫ + ⟪p_y, sigmaUnpack z 1 - y₀⟫ + (1 / 2 : ℝ) * qTerm) := by
      ring
    have hrew2 : ε * (t₀ - t 0 + (s₀ - t 1) + ‖sigmaUnpack z 0 - x₀‖ ^ 2 +
        ‖sigmaUnpack z 1 - y₀‖ ^ 2) =
        ε * (t₀ - t 0 + (s₀ - t 1) + (‖sigmaUnpack z 0 - x₀‖ ^ 2 +
          ‖sigmaUnpack z 1 - y₀‖ ^ 2)) := by ring
    rw [hrew1, ← hrew2]
    exact h1
  obtain ⟨Xvec, hX_cl, hX_lo, hX_hi⟩ := parabolic_min_principle_subjet hI hx₀' ht₀' hu'
    (reindex_isSymm e hH) hmin' htaylor' hκ
  refine ⟨Xvec 0, -Xvec 1, ?_, ?_, ?_, ?_⟩
  · simpa [Ω, I, u, x₀_vec, t₀_vec, p_vec, a_vec] using hX_cl 0
  · have h1 : (a_s, p_y, Xvec 1) ∈
        parabolicSubjet1Closure Ω₂ (Ioc S₂ T₂) (fun y s ↦ -u₂ y s) y₀ s₀ := by
      simpa [Ω, I, u, x₀_vec, t₀_vec, p_vec, a_vec] using hX_cl 1
    have h2 := mem_parabolicSubjet1Closure_iff_neg.mp h1
    have hfn : (fun x t ↦ - -u₂ x t) = u₂ := by ext x t; simp
    rwa [hfn] at h2
  · have hblk : Matrix.reindex e e (Matrix.fromBlocks (Xvec 0) 0 0 (-(-Xvec 1))) =
        Matrix.blockDiagonal' Xvec := by
      ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i <;> fin_cases j <;>
        simp [e, sumFin2Equiv, Matrix.reindex_apply, Matrix.blockDiagonal'_apply]
    have hsq_eq : Matrix.reindex e e (H - κ • (H ^ 2)) = A - κ • (A ^ 2) := by
      have hmul : Matrix.reindex e e (H * H) = A * A := by
        ext p q
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, A]
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun s _ ↦ by simp
      ext p q
      simp only [sq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply,
        Matrix.submatrix_apply]
      have hm := congrFun (congrFun hmul p) q
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hm
      rw [hm]; rfl
    rw [← reindex_le_iff e, hblk, hsq_eq]
    exact hX_lo
  · have hblk : Matrix.reindex e e (Matrix.fromBlocks (Xvec 0) 0 0 (-(-Xvec 1))) =
        Matrix.blockDiagonal' Xvec := by
      ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i <;> fin_cases j <;>
        simp [e, sumFin2Equiv, Matrix.reindex_apply, Matrix.blockDiagonal'_apply]
    have hone : Matrix.reindex e e ((κ⁻¹ + ‖H‖) •
        (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)) =
        (κ⁻¹ + ‖A‖) • (1 : Matrix (Σ _ : Fin 2, Fin d) (Σ _ : Fin 2, Fin d) ℝ) := by
      rw [show ‖A‖ = ‖H‖ from l2_opNorm_reindex e H]
      ext p q; by_cases hpq : p = q
      · subst hpq; simp [Matrix.reindex_apply]
      · simp [Matrix.reindex_apply, hpq]
    rw [← reindex_le_iff e, hblk, hone]
    exact hX_hi

end TwoVarSpecialization

/-! ### Part 4: First-Touching Predicates, Backward-Cone Reduction, and Counterexample -/

section FirstTouching

variable {ι : Type*} [Fintype ι] {β : Type*}

private lemma continuousWithinAt_finset_sum_aux {γ : Type*} [TopologicalSpace γ] {s : Set γ}
    {a : γ} {f : ι → γ → ℝ} (hf : ∀ i, ContinuousWithinAt (f i) s a) :
    ContinuousWithinAt (fun x ↦ ∑ i, f i x) s a := by
  classical
  have h : ∀ t : Finset ι, ContinuousWithinAt (fun x ↦ ∑ i ∈ t, f i x) s a := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simpa using continuousWithinAt_const
    | @insert i t hi ih =>
      exact (ContinuousWithinAt.add (hf i) ih).congr
        (fun x _ ↦ Finset.sum_insert hi) (Finset.sum_insert hi)
  exact h Finset.univ

/-- `Z` touches `c` from below for the first time at `(x₀, t₀)`:
`Z x₀ t₀ = c` and `Z x t < c` for all `(x, t) ∈ Ω × S` with Euclidean norm
`∑ i, (t i) ^ 2 < ∑ i, (t₀ i) ^ 2`. -/
def TouchesFirstTimeFromBelow (Ω : Set β) (S : Set (ι → ℝ)) (Z : β → (ι → ℝ) → ℝ)
    (c : ℝ) (x₀ : β) (t₀ : ι → ℝ) : Prop :=
  Z x₀ t₀ = c ∧
    ∀ x ∈ Ω, ∀ t ∈ S, (∑ i, t i ^ 2) < (∑ i, t₀ i ^ 2) → Z x t < c

/-- Definitional unfolding of `TauCeti.PDE.TouchesFirstTimeFromBelow`. -/
theorem touchesFirstTimeFromBelow_def (Ω : Set β) (S : Set (ι → ℝ)) (Z : β → (ι → ℝ) → ℝ)
    (c : ℝ) (x₀ : β) (t₀ : ι → ℝ) :
    TouchesFirstTimeFromBelow Ω S Z c x₀ t₀ ↔
      Z x₀ t₀ = c ∧
        ∀ x ∈ Ω, ∀ t ∈ S, (∑ i, t i ^ 2) < (∑ i, t₀ i ^ 2) → Z x t < c :=
  Iff.rfl

@[simp, grind =]
theorem touchesFirstTimeFromBelow_iff {Ω : Set β} {S : Set (ι → ℝ)} {Z : β → (ι → ℝ) → ℝ}
    {c : ℝ} {x₀ : β} {t₀ : ι → ℝ} :
    TouchesFirstTimeFromBelow Ω S Z c x₀ t₀ ↔
      Z x₀ t₀ = c ∧
        ∀ x ∈ Ω, ∀ t ∈ S, (∑ i, t i ^ 2) < (∑ i, t₀ i ^ 2) → Z x t < c :=
  Iff.rfl

/-- `Z` touches `c` from above for the first time at `(x₀, t₀)`:
`Z x₀ t₀ = c` and `c < Z x t` for all `(x, t) ∈ Ω × S` with Euclidean norm
`∑ i, (t i) ^ 2 < ∑ i, (t₀ i) ^ 2`. -/
def TouchesFirstTimeFromAbove (Ω : Set β) (S : Set (ι → ℝ)) (Z : β → (ι → ℝ) → ℝ)
    (c : ℝ) (x₀ : β) (t₀ : ι → ℝ) : Prop :=
  Z x₀ t₀ = c ∧
    ∀ x ∈ Ω, ∀ t ∈ S, (∑ i, t i ^ 2) < (∑ i, t₀ i ^ 2) → c < Z x t

/-- Definitional unfolding of `TauCeti.PDE.TouchesFirstTimeFromAbove`. -/
theorem touchesFirstTimeFromAbove_def (Ω : Set β) (S : Set (ι → ℝ)) (Z : β → (ι → ℝ) → ℝ)
    (c : ℝ) (x₀ : β) (t₀ : ι → ℝ) :
    TouchesFirstTimeFromAbove Ω S Z c x₀ t₀ ↔
      Z x₀ t₀ = c ∧
        ∀ x ∈ Ω, ∀ t ∈ S, (∑ i, t i ^ 2) < (∑ i, t₀ i ^ 2) → c < Z x t :=
  Iff.rfl

@[simp, grind =]
theorem touchesFirstTimeFromAbove_iff {Ω : Set β} {S : Set (ι → ℝ)} {Z : β → (ι → ℝ) → ℝ}
    {c : ℝ} {x₀ : β} {t₀ : ι → ℝ} :
    TouchesFirstTimeFromAbove Ω S Z c x₀ t₀ ↔
      Z x₀ t₀ = c ∧
        ∀ x ∈ Ω, ∀ t ∈ S, (∑ i, t i ^ 2) < (∑ i, t₀ i ^ 2) → c < Z x t :=
  Iff.rfl

/-- Sign duality between touching from above and touching from below. -/
theorem touchesFirstTimeFromAbove_iff_neg {Ω : Set β} {S : Set (ι → ℝ)} {Z : β → (ι → ℝ) → ℝ}
    {c : ℝ} {x₀ : β} {t₀ : ι → ℝ} :
    TouchesFirstTimeFromAbove Ω S Z c x₀ t₀ ↔
      TouchesFirstTimeFromBelow Ω S (fun x t ↦ -Z x t) (-c) x₀ t₀ := by
  simp only [touchesFirstTimeFromAbove_iff, touchesFirstTimeFromBelow_iff, neg_inj, neg_lt_neg_iff]

/-- **Backward-cone reduction for touching from below**:
if `I i ⊆ [0, ∞)` are intervals with `∃ s < t₀ i, s ∈ I i`, `Z` touches `Z x₀ t₀` from below
for the first time at `(x₀, t₀)`, and for every `x ∈ Ω` the map `t ↦ Z x t` is left-continuous
along `{t | ∀ i, t i ≤ t₀ i}` at `t₀`, then `Z x t ≤ Z x₀ t₀` on the entire backward cone
`Ω × {t ∈ Π I i | ∀ i, t i ≤ t₀ i}`. -/
theorem backward_le_of_touchesFirstTimeFromBelow [Nonempty ι] {Ω : Set β} {I : ι → Set ℝ}
    {Z : β → (ι → ℝ) → ℝ} {x₀ : β} {t₀ : ι → ℝ}
    (hI : ∀ i, (I i).OrdConnected) (hI_nn : ∀ i, ∀ s ∈ I i, 0 ≤ s)
    (ht₀ : ∀ i, t₀ i ∈ I i) (ht₀_gt : ∀ i, ∃ s ∈ I i, s < t₀ i)
    (htouch : TouchesFirstTimeFromBelow Ω {t | ∀ i, t i ∈ I i} Z (Z x₀ t₀) x₀ t₀)
    (hleft : ∀ x ∈ Ω,
      ContinuousWithinAt (Z x) {t | ∀ i, t i ≤ t₀ i} t₀)
    {x : β} (hx : x ∈ Ω) {t : ι → ℝ} (ht : ∀ i, t i ∈ I i) (htle : ∀ i, t i ≤ t₀ i) :
    Z x t ≤ Z x₀ t₀ := by
  by_cases hteq : t = t₀
  · rw [hteq]
    choose s₀ hs₀I hs₀lt using ht₀_gt
    set seq : ℕ → ι → ℝ := fun n i ↦ t₀ i - ((n : ℝ) + 1)⁻¹ * (t₀ i - s₀ i)
    have hseq_lt : ∀ n i, seq n i < t₀ i := fun n i ↦ by
      have hpos : 0 < ((n : ℝ) + 1)⁻¹ * (t₀ i - s₀ i) :=
        mul_pos (by positivity) (sub_pos.mpr (hs₀lt i))
      dsimp only [seq]; linarith
    have hseq_mem : ∀ n i, seq n i ∈ I i := fun n i ↦ by
      refine (hI i).out (hs₀I i) (ht₀ i) ⟨?_, (hseq_lt n i).le⟩
      have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hsub : 0 < t₀ i - s₀ i := sub_pos.mpr (hs₀lt i)
      dsimp only [seq]; nlinarith
    have hseq_lim : Tendsto seq atTop (𝓝 t₀) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [zero_mul, sub_zero] using
        tendsto_const_nhds.sub (hinv.mul tendsto_const_nhds)
    have hseq_within : Tendsto seq atTop (𝓝[{s | ∀ i, s i ≤ t₀ i}] t₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (Eventually.of_forall fun n i ↦ (hseq_lt n i).le)
    have hZ_lim : Tendsto (fun n ↦ Z x (seq n)) atTop (𝓝 (Z x t₀)) :=
      (hleft x hx).tendsto.comp hseq_within
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hZ_le : ∀ n, Z x (seq n) ≤ Z x₀ t₀ := fun n ↦ by
      refine (htouch.2 x hx (seq n) (hseq_mem n) ?_).le
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · have h1 := hI_nn i (seq n i) (hseq_mem n i)
        have h2 := hseq_lt n i
        nlinarith
      · have h1 := hI_nn i₀ (seq n i₀) (hseq_mem n i₀)
        have h2 := hseq_lt n i₀
        nlinarith
    exact le_of_tendsto hZ_lim (Eventually.of_forall hZ_le)
  · have hex : ∃ i, t i < t₀ i := by
      by_contra hall; push Not at hall
      exact hteq (funext fun i ↦ le_antisymm (htle i) (hall i))
    obtain ⟨i₀, hi₀⟩ := hex
    refine (htouch.2 x hx t ht ?_).le
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have h1 := hI_nn i (t i) (ht i)
      nlinarith [htle i]
    · have h1 := hI_nn i₀ (t i₀) (ht i₀)
      nlinarith

/-- **Backward-cone reduction for touching from above**:
if `I i ⊆ [0, ∞)` are intervals with `∃ s < t₀ i, s ∈ I i`, `Z` touches `Z x₀ t₀` from above
for the first time at `(x₀, t₀)`, and for every `x ∈ Ω` the map `t ↦ Z x t` is left-continuous
along `{t | ∀ i, t i ≤ t₀ i}` at `t₀`, then `Z x₀ t₀ ≤ Z x t` on the entire backward cone. -/
theorem backward_ge_of_touchesFirstTimeFromAbove [Nonempty ι] {Ω : Set β} {I : ι → Set ℝ}
    {Z : β → (ι → ℝ) → ℝ} {x₀ : β} {t₀ : ι → ℝ}
    (hI : ∀ i, (I i).OrdConnected) (hI_nn : ∀ i, ∀ s ∈ I i, 0 ≤ s)
    (ht₀ : ∀ i, t₀ i ∈ I i) (ht₀_gt : ∀ i, ∃ s ∈ I i, s < t₀ i)
    (htouch : TouchesFirstTimeFromAbove Ω {t | ∀ i, t i ∈ I i} Z (Z x₀ t₀) x₀ t₀)
    (hleft : ∀ x ∈ Ω,
      ContinuousWithinAt (Z x) {t | ∀ i, t i ≤ t₀ i} t₀)
    {x : β} (hx : x ∈ Ω) {t : ι → ℝ} (ht : ∀ i, t i ∈ I i) (htle : ∀ i, t i ≤ t₀ i) :
    Z x₀ t₀ ≤ Z x t := by
  have h1 := backward_le_of_touchesFirstTimeFromBelow hI hI_nn ht₀ ht₀_gt
    (touchesFirstTimeFromAbove_iff_neg.mp htouch)
    (fun y hy ↦ (hleft y hy).neg) hx ht htle
  linarith

/-- **First-Touching Parabolic Maximum Principle I**:
parabolic superjet closure conclusion at a first-touching point from below under left-continuity
in time. -/
theorem parabolic_max_principle_of_touchesFirstTimeFromBelow [DecidableEq ι] [Nonempty ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {Ω : ∀ i, Set (EuclideanSpace ℝ (α i))} [∀ i, LocallyCompactSpace (Ω i)]
    {I : ι → Set ℝ} {u : ∀ i, EuclideanSpace ℝ (α i) → ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Σ i, α i) → (ι → ℝ) → ℝ}
    {x₀ : ∀ i, EuclideanSpace ℝ (α i)} {t₀ : ι → ℝ} {κ : ℝ}
    (hI : ∀ i, (I i).OrdConnected) (hI_nn : ∀ i, ∀ s ∈ I i, 0 ≤ s)
    (hx₀ : ∀ i, x₀ i ∈ Ω i) (ht₀ : ∀ i, t₀ i ∈ I i) (ht₀_gt : ∀ i, ∃ s ∈ I i, s < t₀ i)
    (hu : ∀ i, UpperSemicontinuousOn (Function.uncurry (u i)) (Ω i ×ˢ I i))
    (hu_left : ∀ i, ∀ x ∈ Ω i, ContinuousWithinAt (u i x) (Iic (t₀ i)) (t₀ i))
    (hφ_x : ContDiffAt ℝ 2 (fun z ↦ φ z t₀) (sigmaPack x₀))
    (hφ_t : ∀ᶠ q : EuclideanSpace ℝ (Σ i, α i) × (ι → ℝ) in 𝓝 (sigmaPack x₀, t₀),
      DifferentiableAt ℝ (fun t ↦ φ q.1 t) q.2)
    (hφ_t_cont : ContinuousAt
      (fun q : EuclideanSpace ℝ (Σ i, α i) × (ι → ℝ) ↦ fderiv ℝ (fun t ↦ φ q.1 t) q.2)
      (sigmaPack x₀, t₀))
    (hφ_left : ∀ z ∈ {z | ∀ i, sigmaUnpack z i ∈ Ω i},
      ContinuousWithinAt (φ z) {t | ∀ i, t i ≤ t₀ i} t₀)
    (htouch : TouchesFirstTimeFromBelow {z | ∀ i, sigmaUnpack z i ∈ Ω i}
      {t | ∀ i, t i ∈ I i} (fun z t ↦ (∑ i, u i (sigmaUnpack z i) (t i)) - φ z t)
      ((∑ i, u i (x₀ i) (t₀ i)) - φ (sigmaPack x₀) t₀) (sigmaPack x₀) t₀)
    (hκ : 0 < κ) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (fderiv ℝ (fun t ↦ φ (sigmaPack x₀) t) t₀ (Pi.single i 1),
          sigmaUnpack (∇ (fun z ↦ φ z t₀) (sigmaPack x₀)) i, X i) ∈
        parabolicSuperjet1Closure (Ω i) (I i) (u i) (x₀ i) (t₀ i)) ∧
      -((κ⁻¹ + ‖(Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
          (TauCeti.hessianOperator (fun z ↦ φ z t₀) (sigmaPack x₀))‖) •
        (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤ Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤
        (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
          (TauCeti.hessianOperator (fun z ↦ φ z t₀) (sigmaPack x₀)) +
        κ • (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
          (TauCeti.hessianOperator (fun z ↦ φ z t₀) (sigmaPack x₀))) ^ 2) := by
  have hZ_left : ∀ z ∈ {z | ∀ i, sigmaUnpack z i ∈ Ω i},
      ContinuousWithinAt (fun t ↦ (∑ i, u i (sigmaUnpack z i) (t i)) - φ z t)
        {t | ∀ i, t i ≤ t₀ i} t₀ := fun z hz ↦
    ContinuousWithinAt.sub
      (continuousWithinAt_finset_sum_aux fun i ↦
        ContinuousWithinAt.comp (hu_left i (sigmaUnpack z i) (hz i))
          (f := fun p : ι → ℝ ↦ p i) ((continuous_apply i).continuousWithinAt)
          (fun t ht ↦ ht i))
      (hφ_left z hz)
  have htouch' : TouchesFirstTimeFromBelow {z | ∀ i, sigmaUnpack z i ∈ Ω i}
      {t | ∀ i, t i ∈ I i} (fun z t ↦ (∑ i, u i (sigmaUnpack z i) (t i)) - φ z t)
      ((∑ i, u i (sigmaUnpack (sigmaPack x₀) i) (t₀ i)) - φ (sigmaPack x₀) t₀)
      (sigmaPack x₀) t₀ := by
    simpa only [sigmaUnpack_sigmaPack] using htouch
  refine parabolic_max_principle_of_contDiff hI hx₀ ht₀ hu hφ_x hφ_t hφ_t_cont ?_ hκ
  refine ⟨1, zero_lt_one, fun z hz t ht htle _ _ ↦ ?_⟩
  simpa only [sigmaUnpack_sigmaPack] using
    backward_le_of_touchesFirstTimeFromBelow hI hI_nn ht₀ ht₀_gt htouch' hZ_left hz ht htle

/-- **First-Touching Parabolic Maximum Principle II**:
parabolic subjet closure conclusion at a first-touching point from above under left-continuity
in time. -/
theorem parabolic_min_principle_of_touchesFirstTimeFromAbove [DecidableEq ι] [Nonempty ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {Ω : ∀ i, Set (EuclideanSpace ℝ (α i))} [∀ i, LocallyCompactSpace (Ω i)]
    {I : ι → Set ℝ} {u : ∀ i, EuclideanSpace ℝ (α i) → ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Σ i, α i) → (ι → ℝ) → ℝ}
    {x₀ : ∀ i, EuclideanSpace ℝ (α i)} {t₀ : ι → ℝ} {κ : ℝ}
    (hI : ∀ i, (I i).OrdConnected) (hI_nn : ∀ i, ∀ s ∈ I i, 0 ≤ s)
    (hx₀ : ∀ i, x₀ i ∈ Ω i) (ht₀ : ∀ i, t₀ i ∈ I i) (ht₀_gt : ∀ i, ∃ s ∈ I i, s < t₀ i)
    (hu : ∀ i, LowerSemicontinuousOn (Function.uncurry (u i)) (Ω i ×ˢ I i))
    (hu_left : ∀ i, ∀ x ∈ Ω i, ContinuousWithinAt (u i x) (Iic (t₀ i)) (t₀ i))
    (hφ_x : ContDiffAt ℝ 2 (fun z ↦ φ z t₀) (sigmaPack x₀))
    (hφ_t : ∀ᶠ q : EuclideanSpace ℝ (Σ i, α i) × (ι → ℝ) in 𝓝 (sigmaPack x₀, t₀),
      DifferentiableAt ℝ (fun t ↦ φ q.1 t) q.2)
    (hφ_t_cont : ContinuousAt
      (fun q : EuclideanSpace ℝ (Σ i, α i) × (ι → ℝ) ↦ fderiv ℝ (fun t ↦ φ q.1 t) q.2)
      (sigmaPack x₀, t₀))
    (hφ_left : ∀ z ∈ {z | ∀ i, sigmaUnpack z i ∈ Ω i},
      ContinuousWithinAt (φ z) {t | ∀ i, t i ≤ t₀ i} t₀)
    (htouch : TouchesFirstTimeFromAbove {z | ∀ i, sigmaUnpack z i ∈ Ω i}
      {t | ∀ i, t i ∈ I i} (fun z t ↦ (∑ i, u i (sigmaUnpack z i) (t i)) - φ z t)
      ((∑ i, u i (x₀ i) (t₀ i)) - φ (sigmaPack x₀) t₀) (sigmaPack x₀) t₀)
    (hκ : 0 < κ) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (fderiv ℝ (fun t ↦ φ (sigmaPack x₀) t) t₀ (Pi.single i 1),
          sigmaUnpack (∇ (fun z ↦ φ z t₀) (sigmaPack x₀)) i, X i) ∈
        parabolicSubjet1Closure (Ω i) (I i) (u i) (x₀ i) (t₀ i)) ∧
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
          (TauCeti.hessianOperator (fun z ↦ φ z t₀) (sigmaPack x₀)) -
        κ • (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
          (TauCeti.hessianOperator (fun z ↦ φ z t₀) (sigmaPack x₀))) ^ 2) ≤
        Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤
        (κ⁻¹ + ‖(Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
          (TauCeti.hessianOperator (fun z ↦ φ z t₀) (sigmaPack x₀))‖) •
        (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ) := by
  have hZ_left : ∀ z ∈ {z | ∀ i, sigmaUnpack z i ∈ Ω i},
      ContinuousWithinAt (fun t ↦ (∑ i, u i (sigmaUnpack z i) (t i)) - φ z t)
        {t | ∀ i, t i ≤ t₀ i} t₀ := fun z hz ↦
    ContinuousWithinAt.sub
      (continuousWithinAt_finset_sum_aux fun i ↦
        ContinuousWithinAt.comp (hu_left i (sigmaUnpack z i) (hz i))
          (f := fun p : ι → ℝ ↦ p i) ((continuous_apply i).continuousWithinAt)
          (fun t ht ↦ ht i))
      (hφ_left z hz)
  have htouch' : TouchesFirstTimeFromAbove {z | ∀ i, sigmaUnpack z i ∈ Ω i}
      {t | ∀ i, t i ∈ I i} (fun z t ↦ (∑ i, u i (sigmaUnpack z i) (t i)) - φ z t)
      ((∑ i, u i (sigmaUnpack (sigmaPack x₀) i) (t₀ i)) - φ (sigmaPack x₀) t₀)
      (sigmaPack x₀) t₀ := by
    simpa only [sigmaUnpack_sigmaPack] using htouch
  refine parabolic_min_principle_of_contDiff hI hx₀ ht₀ hu hφ_x hφ_t hφ_t_cont ?_ hκ
  refine ⟨1, zero_lt_one, fun z hz t ht htle _ _ ↦ ?_⟩
  simpa only [sigmaUnpack_sigmaPack] using
    backward_ge_of_touchesFirstTimeFromAbove hI hI_nn ht₀ ht₀_gt htouch' hZ_left hz ht htle

/-- **Erratum sharpness counterexample**: there exists an upper semicontinuous function
`u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ` on `Set.univ × Icc 0 2` (failing left-continuity in time
at `t = 1`) such that `Z(x, t) = u x (t 0)` touches `0` from below for the first time at
`(0, fun _ ↦ 1)`, yet `(0, 0, X) ∉ parabolicSuperjet1Closure Set.univ (Ioc 0 2) u 0 1` for every
`X` and `Z` fails to attain a local maximum on the backward cone `t ≤ 1` at `(0, 1)`. -/
theorem exists_discontinuous_usc_counterexample_first_touching :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
      UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Icc (0 : ℝ) 2) ∧
      TouchesFirstTimeFromBelow (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        {t : Fin 1 → ℝ | t 0 ∈ Ioc (0 : ℝ) 2} (fun x t ↦ u x (t 0)) 0 0 (fun _ ↦ 1) ∧
      ¬ (∃ r > 0, ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ < r → u x 1 ≤ u 0 1) ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℝ,
        ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)), X) ∉
          parabolicSuperjet1Closure Set.univ (Ioc (0 : ℝ) 2) u 0 1 := by
  classical
  let u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦
    if t < 1 then -1 else ‖x‖
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro ⟨x, t⟩ _ c hc
    by_cases hlt : t < 1
    · have huc : -1 < c := by simpa [Function.uncurry, u, hlt] using hc
      have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 < 1} :=
        isOpen_lt continuous_snd continuous_const
      refine Filter.mem_of_superset (nhdsWithin_le_nhds (hopen.mem_nhds hlt)) fun q hq ↦ ?_
      have hql : q.2 < 1 := hq
      change u q.1 q.2 < c
      simp only [u, hql, ↓reduceIte]; exact huc
    · have huc : ‖x‖ < c := by simpa [Function.uncurry, u, hlt] using hc
      have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) × ℝ | ‖q.1‖ < c} :=
        isOpen_lt continuous_fst.norm continuous_const
      refine Filter.mem_of_superset (nhdsWithin_le_nhds (hopen.mem_nhds huc)) fun q hq ↦ ?_
      change u q.1 q.2 < c
      by_cases hqlt : q.2 < 1
      · simp only [u, hqlt, ↓reduceIte]; linarith [norm_nonneg x]
      · simp only [u, hqlt, ↓reduceIte]; exact hq
  · refine touchesFirstTimeFromBelow_iff.mpr ⟨by simp [u], fun x _ t ht hsum ↦ ?_⟩
    simp only [Fin.sum_univ_one, one_pow] at hsum
    have ht_pos : 0 < t 0 := ht.1
    have ht_lt : t 0 < 1 := by nlinarith
    simp [u, ht_lt]
  · rintro ⟨r, hr, hloc⟩
    set x : EuclideanSpace ℝ (Fin 2) := (r / 2) • EuclideanSpace.single 0 1
    have hx_norm : ‖x‖ = r / 2 := by
      simp [x, norm_smul, Real.norm_of_nonneg (half_pos hr).le]
    have h1 := hloc x (by rw [hx_norm]; exact half_lt_self hr)
    simp only [u, lt_irrefl, ↓reduceIte, hx_norm, norm_zero] at h1
    linarith
  · intro X hcl
    obtain ⟨_, xSeq, tSeq, aSeq, pSeq, XSeq, _, htI, htle, hjet, _, _, hu_lim, _, hp_lim,
      _⟩ := mem_parabolicSuperjet1Closure_iff.mp hcl
    have h_ev_gt : ∀ᶠ n in atTop, -(1 / 2 : ℝ) < u (xSeq n) (tSeq n) :=
      hu_lim.eventually (Ioi_mem_nhds (by simp [u]))
    have h_ev_p : ∀ᶠ n in atTop, ‖pSeq n‖ < (1 / 2 : ℝ) :=
      (hp_lim.norm).eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨N, hN_gt, hN_p⟩ := (h_ev_gt.and h_ev_p).exists
    have htN_eq : tSeq N = 1 := by
      refine le_antisymm (htle N) ?_
      by_contra hlt
      push Not at hlt
      have huN : u (xSeq N) (tSeq N) = -1 := by simp [u, hlt]
      linarith
    obtain ⟨_, h_est⟩ := mem_parabolicSuperjet1_iff.mp (hjet N)
    obtain ⟨δ, hδ, hle⟩ := h_est (1 / 4) (by norm_num)
    let w : EuclideanSpace ℝ (Fin 2) :=
      if xSeq N = 0 then EuclideanSpace.single 0 1 else (‖xSeq N‖⁻¹) • xSeq N
    have hw_norm : ‖w‖ = 1 := by
      by_cases hx : xSeq N = 0
      · simp [w, hx]
      · simp [w, hx, norm_smul]
    set C : ℝ := (1 / 2) * |w.ofLp ⬝ᵥ (XSeq N *ᵥ w.ofLp)| + 1 / 4
    have hC_pos : 0 < C := by positivity
    set r : ℝ := min (δ / 2) (1 / (4 * C))
    have hr_pos : 0 < r := lt_min (half_pos hδ) (by positivity)
    set y : EuclideanSpace ℝ (Fin 2) := xSeq N + r • w
    have hy_norm : ‖y‖ = ‖xSeq N‖ + r := by
      by_cases hx : xSeq N = 0
      · simp [y, w, hx, norm_smul, Real.norm_of_nonneg hr_pos.le]
      · have hy_eq : y = (1 + r * ‖xSeq N‖⁻¹) • xSeq N := by
          simp only [y, w, hx, ↓reduceIte, smul_smul, add_smul, one_smul]
        have hc_nn : 0 ≤ 1 + r * ‖xSeq N‖⁻¹ := by positivity
        rw [hy_eq, norm_smul, Real.norm_of_nonneg hc_nn, add_mul, one_mul, mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]
    have hy_diff : ‖y - xSeq N‖ = r := by
      rw [show y - xSeq N = r • w by simp [y], norm_smul, hw_norm, mul_one,
        Real.norm_of_nonneg hr_pos.le]
    have h1 := hle y trivial (tSeq N) (htI N) le_rfl
      (hy_diff.symm ▸ (min_le_left _ _).trans_lt (half_lt_self hδ))
      (by simpa only [sub_self] using hδ)
    have hquad_eq :
        (y - xSeq N).ofLp ⬝ᵥ (XSeq N *ᵥ (y - xSeq N).ofLp) =
        r ^ 2 * (w.ofLp ⬝ᵥ (XSeq N *ᵥ w.ofLp)) := by
      have hy_sub : (y - xSeq N).ofLp = r • w.ofLp := by simp [y]
      rw [hy_sub, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    have hu_y : u y (tSeq N) = ‖xSeq N‖ + r := by simp [u, htN_eq, hy_norm]
    have hu_x : u (xSeq N) (tSeq N) = ‖xSeq N‖ := by simp [u, htN_eq]
    have hinner : ⟪pSeq N, y - xSeq N⟫ ≤ r * (1 / 2) := by
      calc ⟪pSeq N, y - xSeq N⟫ ≤ ‖pSeq N‖ * ‖y - xSeq N‖ := real_inner_le_norm _ _
        _ = ‖pSeq N‖ * r := by rw [hy_diff]
        _ ≤ (1 / 2) * r := by nlinarith
        _ = r * (1 / 2) := by ring
    have hquad_le :
        (1 / 2 : ℝ) * (r ^ 2 * (w.ofLp ⬝ᵥ (XSeq N *ᵥ w.ofLp))) + (1 / 4) * (0 + r ^ 2) ≤
        r * (r * C) := by
      have habs := le_abs_self (w.ofLp ⬝ᵥ (XSeq N *ᵥ w.ofLp))
      dsimp only [C]
      nlinarith [sq_nonneg r]
    have hrC : r * C ≤ 1 / 4 := by
      have hr_le : r ≤ 1 / (4 * C) := min_le_right _ _
      calc r * C ≤ (1 / (4 * C)) * C := mul_le_mul_of_nonneg_right hr_le hC_pos.le
        _ = 1 / 4 := by field_simp
    rw [hu_y, hu_x, sub_self, mul_zero, add_zero, hquad_eq, hy_diff] at h1
    nlinarith

end FirstTouching

/-! ### Part 5: Nontrivial `Fin 2` Non-Vacuity Witness -/

section Witness

/-- Nontrivial non-vacuity witness for `parabolic_min_principle_two_var` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem parabolic_min_principle_two_var_witness :
    let u₁ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ t + ‖x‖ ^ 2
    let u₂ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun y s ↦ -s - ‖y‖ ^ 2
    let H : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := (2 : ℝ) • 1
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)), X) ∈
        parabolicSubjet1Closure Set.univ (Ioc 0 2) u₁ 0 1 ∧
      ((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)), Y) ∈
        parabolicSuperjet1Closure Set.univ (Ioc 0 2) u₂ 0 1 ∧
      H - (1 : ℝ) • (H ^ 2) ≤ Matrix.fromBlocks X 0 0 (-Y) ∧
      Matrix.fromBlocks X 0 0 (-Y) ≤
        ((1 : ℝ)⁻¹ + ‖H‖) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := by
  intro u₁ u₂ H
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ :=
    fun x y t s ↦ t + s + ‖x‖ ^ 2 + ‖y‖ ^ 2
  have hu₁ : LowerSemicontinuousOn (Function.uncurry u₁) (Set.univ ×ˢ Ioc (0 : ℝ) 2) := by
    have hc : Continuous (Function.uncurry u₁) := by
      change Continuous (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.2 + ‖q.1‖ ^ 2); fun_prop
    exact hc.lowerSemicontinuous.lowerSemicontinuousOn _
  have hu₂ : UpperSemicontinuousOn (Function.uncurry u₂) (Set.univ ×ˢ Ioc (0 : ℝ) 2) := by
    have hc : Continuous (Function.uncurry u₂) := by
      change Continuous (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ -q.2 - ‖q.1‖ ^ 2); fun_prop
    exact hc.upperSemicontinuous.upperSemicontinuousOn _
  have hmin : ∃ r > 0, ∀ x ∈ (Set.univ : Set _), ∀ y ∈ (Set.univ : Set _),
      ∀ t ∈ Ioc (0 : ℝ) 2, ∀ s ∈ Ioc (0 : ℝ) 2, t ≤ 1 → s ≤ 1 →
        ‖x - 0‖ ^ 2 + ‖y - 0‖ ^ 2 < r ^ 2 → (1 - t) + (1 - s) < r →
          u₁ 0 1 - u₂ 0 1 - φ 0 0 1 1 ≤ u₁ x t - u₂ y s - φ x y t s :=
    ⟨1, zero_lt_one, fun x _ y _ t _ s _ _ _ _ _ ↦ by simp only [u₁, u₂, φ]; linarith⟩
  have htaylor : ∀ ε > 0, ∃ δ > 0, ∀ x y t s, t ≤ 1 → s ≤ 1 →
      ‖x - 0‖ ^ 2 + ‖y - 0‖ ^ 2 < δ ^ 2 → (1 - t) + (1 - s) < δ →
        |φ x y t s - (φ 0 0 1 1 + (1 : ℝ) * (t - 1) + (1 : ℝ) * (s - 1) +
          ⟪(0 : EuclideanSpace ℝ (Fin 2)), x - 0⟫ + ⟪(0 : EuclideanSpace ℝ (Fin 2)), y - 0⟫ +
          (1 / 2 : ℝ) * (Sum.elim (x - 0).ofLp (y - 0).ofLp ⬝ᵥ
            (H *ᵥ Sum.elim (x - 0).ofLp (y - 0).ofLp)))| ≤
          ε * ((1 - t) + (1 - s) + ‖x - 0‖ ^ 2 + ‖y - 0‖ ^ 2) := fun ε hε ↦ by
    refine ⟨1, zero_lt_one, fun x y t s ht hs _ _ ↦ ?_⟩
    have hquad : Sum.elim (x - 0).ofLp (y - 0).ofLp ⬝ᵥ
        (H *ᵥ Sum.elim (x - 0).ofLp (y - 0).ofLp) = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      simp only [H, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_zero]
      congr 1
      have hx : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      have hy : y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hx hy ⊢
      linarith
    rw [hquad]
    simp only [φ, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, one_mul, inner_zero_left,
      sub_zero]
    rw [show t + s + ‖x‖ ^ 2 + ‖y‖ ^ 2 -
        (1 + 1 + (t - 1) + (s - 1) + (1 / 2 : ℝ) * (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2))) = 0 by ring,
      abs_zero]
    exact mul_nonneg hε.le (by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖])
  have : LocallyCompactSpace (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    isOpen_univ.locallyCompactSpace
  simpa using parabolic_min_principle_two_var (x₀ := 0) (y₀ := 0) (t₀ := 1) (s₀ := 1)
    (a_t := 1) (a_s := 1) (p_x := 0) (p_y := 0) (H := H) (κ := 1)
    trivial trivial ⟨zero_lt_one, by norm_num⟩ ⟨zero_lt_one, by norm_num⟩
    hu₁ hu₂ (Matrix.isSymm_one.smul (2 : ℝ)) hmin htaylor zero_lt_one

end Witness

end TauCeti.PDE
