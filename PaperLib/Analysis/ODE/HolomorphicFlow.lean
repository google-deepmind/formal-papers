module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.Analysis.ODE.HolomorphicCauchy
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Parametric Holomorphic and Real-Analytic ODE Flows

Joint holomorphic and real-analytic dependence on initial values for first-order scalar ordinary
differential equations:

1. **Parametric holomorphic ODE flow (`Complex.exists_analyticOnNhd_holomorphic_ode_flow`)**:
   given `f : ℂ × ℂ → ℂ` complex differentiable on an open set `U` containing `(z₀, w₀)`, we build
   the uniform-radius family of holomorphic solutions `w ↦ Φ(w, ·)` via
   `Complex.exists_uniform_radius_holomorphic_ode_sol`, prove Lipschitz and joint continuity in the
   initial value `w` by Grönwall's inequality along radial rays, identify the complex partial
   derivative `∂_w Φ(w, z)` with the solution of the linear variational ODE constructed via
   `Complex.exists_holomorphic_ode_sol_of_norm_le` and a second-order Taylor remainder Grönwall
   estimate, and deduce joint analyticity on a bidisc via Osgood's lemma
   (`ContinuousOn.analyticOnNhd_of_differentiableAt_update`).
2. **Parametric real-analytic ODE flow (`ODE.exists_analyticOnNhd_real_ode_flow`)**:
   complexifying a real-analytic right-hand side `f : ℝ × ℝ → ℝ` via
   `AnalyticAt.exists_complexification`, applying
   `Complex.exists_analyticOnNhd_holomorphic_ode_flow`, and certifying reality along the real axes
   by conjugation symmetry (`HasDerivAt.conj_conj` and `Complex.eqOn_holomorphic_ode_sol`) yields
   a jointly real-analytic local flow `ψ(h, x)` solving `ψ(h, x₀) = h` and
   `∂_x ψ(h, x) = f(x, ψ(h, x))`.
3. **Sharpness counterexample (`ODE.not_unique_real_ode_two_sqrt_abs`)**: Peano non-uniqueness
   for `y'(x) = 2 * √|y(x)|` showing that real-analyticity cannot be dropped.

## Main declarations

- `Complex.exists_analyticOnNhd_holomorphic_ode_flow`: joint holomorphic flow on a bidisc for a
  holomorphic ODE `w'(z) = f(z, w(z))`, `w(z₀) = w`.
- `ODE.exists_analyticOnNhd_real_ode_flow`: joint real-analytic flow on a product of intervals for
  a real-analytic ODE `y'(x) = f(x, y(x))`, `y(x₀) = h`.
- `ODE.not_unique_real_ode_two_sqrt_abs`: sharpness counterexample `y'(x) = 2 * √|y(x)|`,
  `y(0) = 0`, admitting both `0` and `x * |x|` as global solutions.

## References

* Paul Glendinning, S. John Hogan, Martin Homer, Mike R. Jeffrey, Robert Szalai, *Uncountably
  many cases of Filippov's sewed focus*, arXiv:2306.09743 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### 1. Parametric Holomorphic ODE Flows -/

section HolomorphicFlow

/-- Quadratic Taylor remainder bound on a convex compact subset of an open domain where `f` is `C²`.
-/
private lemma taylor_quad_rem_of_fderiv_bound {U K : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ} {M₂ : ℝ}
    (hU : IsOpen U) (hKU : K ⊆ U) (hKc : Convex ℝ K)
    (hf : DifferentiableOn ℂ f U) (hf_df : DifferentiableOn ℂ (fderiv ℂ f) U)
    (hM₂ : ∀ p ∈ K, ‖fderiv ℂ (fderiv ℂ f) p‖ ≤ M₂)
    {p v : ℂ × ℂ} (hp : p ∈ K) (hpv : p + v ∈ K) :
    ‖f (p + v) - f p - fderiv ℂ f p v‖ ≤ M₂ * ‖v‖ ^ 2 := by
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ p hp)
  have hseg : segment ℝ p (p + v) ⊆ K := hKc.segment_subset hp hpv
  have hbound : ∀ x ∈ segment ℝ p (p + v), ‖fderiv ℂ f x - fderiv ℂ f p‖ ≤ M₂ * ‖v‖ := by
    intro x hx
    have hxdiff : ‖fderiv ℂ f x - fderiv ℂ f p‖ ≤ M₂ * ‖x - p‖ :=
      hKc.norm_image_sub_le_of_norm_fderiv_le
        (fun q hq ↦ hf_df.differentiableAt (hU.mem_nhds (hKU hq))) hM₂ hp (hseg hx)
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    have hxsub : a • p + b • (p + v) - p = b • v := by
      rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, add_sub_cancel_left]
    have hb_le : b ≤ 1 := by linarith
    have hnorm : ‖b • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg v) hb_le
    refine hxdiff.trans ?_
    rw [hxsub]
    exact mul_le_mul_of_nonneg_left hnorm hM₂_nn
  have hmvt := (convex_segment p (p + v)).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx ↦ hf.differentiableAt (hU.mem_nhds (hKU (hseg hx)))) hbound
    (left_mem_segment ℝ p (p + v)) (right_mem_segment ℝ p (p + v))
  simpa only [add_sub_cancel_left, mul_assoc, sq] using hmvt

/-- Chain rule along a radial segment `t ↦ z₀ + t * (z - z₀)` for an ODE solution. -/
private lemma hasDerivAt_ray_ode {z₀ z : ℂ} {σ : ℝ} {f : ℂ × ℂ → ℂ} {w : ℂ → ℂ}
    (hz : z ∈ ball z₀ σ)
    (hw : ∀ ζ ∈ ball z₀ σ, HasDerivAt w (f (ζ, w ζ)) ζ) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ w (z₀ + (s : ℂ) * (z - z₀)))
        ((z - z₀) * f (z₀ + (t : ℂ) * (z - z₀), w (z₀ + (t : ℂ) * (z - z₀)))) t := by
  intro t ht
  have hz_norm : ‖z - z₀‖ < σ := by simpa [mem_ball, dist_eq_norm] using hz
  have hmem : z₀ + (t : ℂ) * (z - z₀) ∈ ball z₀ σ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg (z - z₀)]
  have hline : HasDerivAt (fun s : ℝ ↦ z₀ + (s : ℂ) * (z - z₀)) (z - z₀) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (z - z₀)).const_add z₀
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm (z - z₀)] using
    ((hw _ hmem).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline

/-- Grönwall Lipschitz dependence on the initial value `w` along radial rays. -/
private lemma ray_ode_lipschitz_in_param {K : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ} {z₀ w₀ : ℂ}
    {r_w σ L : ℝ}
    (hLip : ∀ p ∈ K, ∀ q ∈ K, ‖f q - f p‖ ≤ L * ‖q - p‖)
    {Φ : ℂ × ℂ → ℂ}
    (hΦ0 : ∀ w ∈ ball w₀ r_w, Φ (w, z₀) = w)
    (hΦK : ∀ w ∈ ball w₀ r_w, ∀ z ∈ ball z₀ σ, (z, Φ (w, z)) ∈ K)
    (hΦd : ∀ w ∈ ball w₀ r_w, ∀ z ∈ ball z₀ σ,
      HasDerivAt (fun ζ ↦ Φ (w, ζ)) (f (z, Φ (w, z))) z)
    {w₁ w₂ z : ℂ} (hw₁ : w₁ ∈ ball w₀ r_w) (hw₂ : w₂ ∈ ball w₀ r_w) (hz : z ∈ ball z₀ σ) :
    ‖Φ (w₁, z) - Φ (w₂, z)‖ ≤ ‖w₁ - w₂‖ * Real.exp (L * σ) := by
  let γ : ℝ → ℂ := fun t ↦ z₀ + (t : ℂ) * (z - z₀)
  let d : ℝ → ℂ := fun t ↦ Φ (w₁, γ t) - Φ (w₂, γ t)
  let d' : ℝ → ℂ := fun t ↦ (z - z₀) * (f (γ t, Φ (w₁, γ t)) - f (γ t, Φ (w₂, γ t)))
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball z₀ σ := fun t ht ↦ by
    have hz_norm : ‖z - z₀‖ < σ := by simpa [mem_ball, dist_eq_norm] using hz
    rw [mem_ball, dist_eq_norm]
    simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg (z - z₀)]
  have hd_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt d (d' t) t := fun t ht ↦ by
    convert (hasDerivAt_ray_ode hz (hΦd w₁ hw₁) t ht).fun_sub
      (hasDerivAt_ray_ode hz (hΦd w₂ hw₂) t ht) using 1
    dsimp only [d', γ]; ring
  have hz_le : ‖z - z₀‖ ≤ σ := (by simpa [mem_ball, dist_eq_norm] using hz : ‖z - z₀‖ < σ).le
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (δ := ‖w₁ - w₂‖) (K := L * σ) (ε := 0)
    (HasDerivAt.continuousOn fun t ht ↦ hd_deriv t ht)
    (fun t ht ↦ (hd_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (by simp [d, γ, hΦ0 w₁ hw₁, hΦ0 w₂ hw₂])
    (fun t ht ↦ by
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      have h1 := hΦK w₂ hw₂ (γ t) (hγ_mem t ht_icc)
      have h2 := hΦK w₁ hw₁ (γ t) (hγ_mem t ht_icc)
      have hlip_t := hLip _ h1 _ h2
      have hnorm_pair : ‖(γ t, Φ (w₁, γ t)) - (γ t, Φ (w₂, γ t))‖ = ‖d t‖ := by
        simp [Prod.norm_def, d]
      rw [hnorm_pair] at hlip_t
      have hmul : ‖d' t‖ ≤ σ * (L * ‖d t‖) := by
        simp only [d', norm_mul]
        exact mul_le_mul hz_le hlip_t (norm_nonneg _) (hz_le.trans' (norm_nonneg _))
      linarith)
    1 (right_mem_Icc.mpr zero_le_one)
  rw [sub_zero, gronwallBound_ε0, mul_one] at hgr
  simpa [d, γ] using hgr

/-- Joint continuity on a product of open balls from uniform Lipschitz continuity in the first
variable and continuity in the second variable. -/
private lemma continuousOn_prod_of_uniform_lipschitz {w₀ z₀ : ℂ} {r_w σ C : ℝ}
    {Φ : ℂ × ℂ → ℂ} (hC : 0 ≤ C)
    (hLip : ∀ w₁ ∈ ball w₀ r_w, ∀ w₂ ∈ ball w₀ r_w, ∀ z ∈ ball z₀ σ,
      ‖Φ (w₁, z) - Φ (w₂, z)‖ ≤ ‖w₁ - w₂‖ * C)
    (hcont_z : ∀ w ∈ ball w₀ r_w, ContinuousOn (fun z ↦ Φ (w, z)) (ball z₀ σ)) :
    ContinuousOn Φ (ball w₀ r_w ×ˢ ball z₀ σ) := by
  intro ⟨w, z⟩ ⟨hw, hz⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ_z, hδz_pos, hδz⟩ := Metric.continuousWithinAt_iff.mp (hcont_z w hw z hz) (ε / 2)
    (half_pos hε)
  refine ⟨min δ_z (ε / (2 * (C + 1))), lt_min hδz_pos (by positivity), fun ⟨w', z'⟩ hmem hdist ↦ ?_⟩
  have hw_dist : ‖w' - w‖ < ε / (2 * (C + 1)) :=
    (le_max_left _ _).trans_lt ((by simpa [dist_eq_norm, Prod.dist_eq] using hdist :
      max ‖w' - w‖ ‖z' - z‖ < min δ_z (ε / (2 * (C + 1)))).trans_le (min_le_right _ _))
  have hz_dist : dist z' z < δ_z :=
    (le_max_right _ _).trans_lt ((by simpa [Prod.dist_eq] using hdist :
      max (dist w' w) (dist z' z) < min δ_z (ε / (2 * (C + 1)))).trans_le (min_le_left _ _))
  have h1 : ‖Φ (w', z') - Φ (w, z')‖ < ε / 2 := by
    calc ‖Φ (w', z') - Φ (w, z')‖
        ≤ ‖w' - w‖ * C := hLip w' hmem.1 w hw z' hmem.2
      _ ≤ (ε / (2 * (C + 1))) * C := mul_le_mul_of_nonneg_right hw_dist.le hC
      _ < ε / 2 := by
          rw [show (ε / (2 * (C + 1))) * C = (ε / 2) * (C / (C + 1)) by
            field_simp [show C + 1 ≠ 0 by linarith]]
          exact mul_lt_of_lt_one_right (half_pos hε) ((div_lt_one (by linarith)).mpr (by linarith))
  have h2 : ‖Φ (w, z') - Φ (w, z)‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hδz hmem.2 hz_dist
  rw [dist_eq_norm, show Φ (w', z') - Φ (w, z) =
    (Φ (w', z') - Φ (w, z')) + (Φ (w, z') - Φ (w, z)) by abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Complex differentiability of `w ↦ Φ (w, z)` at `w' ∈ ball w₀ r_w`, with derivative given by
the variational ODE solution `u z` on `ball z₀ (cauchyLindelofRadius σ 2 (3 * L))`. -/
private lemma hasDerivAt_param_of_variational_ode {U K : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    {z₀ w₀ : ℂ} {r_w σ L M₂ : ℝ}
    (hU : IsOpen U) (hKU : K ⊆ U) (hKc : Convex ℝ K)
    (hf : DifferentiableOn ℂ f U) (hf_df : DifferentiableOn ℂ (fderiv ℂ f) U)
    (hL : 0 < L) (hM₂ : 0 ≤ M₂)
    (hbound_df : ∀ p ∈ K, ‖fderiv ℂ f p‖ ≤ L)
    (hbound_d2f : ∀ p ∈ K, ‖fderiv ℂ (fderiv ℂ f) p‖ ≤ M₂)
    (hσ : 0 < σ) {Φ : ℂ × ℂ → ℂ}
    (hΦ0 : ∀ w ∈ ball w₀ r_w, Φ (w, z₀) = w)
    (hΦK : ∀ w ∈ ball w₀ r_w, ∀ z ∈ ball z₀ σ, (z, Φ (w, z)) ∈ K)
    (hΦd : ∀ w ∈ ball w₀ r_w, ∀ z ∈ ball z₀ σ,
      HasDerivAt (fun ζ ↦ Φ (w, ζ)) (f (z, Φ (w, z))) z)
    (hLip_w : ∀ w₁ ∈ ball w₀ r_w, ∀ w₂ ∈ ball w₀ r_w, ∀ z ∈ ball z₀ σ,
      ‖Φ (w₁, z) - Φ (w₂, z)‖ ≤ ‖w₁ - w₂‖ * Real.exp (L * σ))
    {w' : ℂ} (hw' : w' ∈ ball w₀ r_w) :
    ∃ u : ℂ → ℂ, ∀ z ∈ ball z₀ (cauchyLindelofRadius σ 2 (3 * L)),
      HasDerivAt (fun w ↦ Φ (w, z)) (u z) w' := by
  let r_z : ℝ := cauchyLindelofRadius σ 2 (3 * L)
  have hr_z_lt : r_z < σ := cauchyLindelofRadius_lt hσ
  let e₂ : ℂ × ℂ := (0, 1)
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂, Prod.norm_def]
  let A : ℂ → ℂ := fun z ↦ fderiv ℂ f (z, Φ (w', z)) e₂
  have hA_bound : ∀ z ∈ ball z₀ σ, ‖A z‖ ≤ L := fun z hz ↦ by
    calc ‖A z‖
        ≤ ‖fderiv ℂ f (z, Φ (w', z))‖ * ‖e₂‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * 1 := by
          rw [he₂_norm]
          exact mul_le_mul_of_nonneg_right (hbound_df _ (hΦK w' hw' z hz)) zero_le_one
      _ = L := mul_one L
  have hA_diff : DifferentiableOn ℂ A (ball z₀ σ) := by
    have hΦ_diff : DifferentiableOn ℂ (fun ζ ↦ Φ (w', ζ)) (ball z₀ σ) :=
      fun ζ hζ ↦ (hΦd w' hw' ζ hζ).differentiableAt.differentiableWithinAt
    have hpair : DifferentiableOn ℂ (fun ζ ↦ (ζ, Φ (w', ζ))) (ball z₀ σ) :=
      differentiableOn_id.prodMk hΦ_diff
    have hdf_comp : DifferentiableOn ℂ (fun ζ ↦ fderiv ℂ f (ζ, Φ (w', ζ))) (ball z₀ σ) :=
      hf_df.comp hpair fun ζ hζ ↦ hKU (hΦK w' hw' ζ hζ)
    exact hdf_comp.clm_apply (differentiableOn_const e₂)
  have hvar_diff :
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ A p.1 * p.2) (ball z₀ σ ×ˢ ball (1 : ℂ) 2) :=
    (hA_diff.comp (differentiableOn_fst (s := ball z₀ σ ×ˢ ball (1 : ℂ) 2))
      (fun _ hp ↦ hp.1)).mul differentiableOn_snd
  have hvar_bound : ∀ p ∈ ball z₀ σ ×ˢ ball (1 : ℂ) 2, ‖A p.1 * p.2‖ ≤ 3 * L := fun ⟨z, v⟩ hp ↦ by
    have hv : ‖v‖ ≤ 3 := by
      have hv2 : ‖v - 1‖ < 2 := by simpa [mem_ball, dist_eq_norm] using hp.2
      calc ‖v‖ = ‖(v - 1) + 1‖ := by ring_nf
        _ ≤ ‖v - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 + 1 := by linarith [show ‖(1 : ℂ)‖ = 1 by simp]
        _ = 3 := by norm_num
    rw [norm_mul, mul_comm 3 L]
    exact mul_le_mul (hA_bound z hp.1) hv (norm_nonneg _) hL.le
  obtain ⟨u, hu0, _, _, hu_dr⟩ :=
    exists_holomorphic_ode_sol_of_norm_le hσ (by norm_num) (by positivity) hvar_diff hvar_bound
  refine ⟨u, fun z hz ↦ ?_⟩
  let δ : ℝ := r_w - dist w' w₀
  have hδ_pos : 0 < δ := sub_pos.mpr (mem_ball.mp hw')
  let C₂ : ℝ := σ * M₂ * (Real.exp (L * σ)) ^ 2 * Real.exp (σ * L)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hquad : ∀ h : ℂ, ‖h‖ < δ → ‖Φ (w' + h, z) - Φ (w', z) - h * u z‖ ≤ C₂ * ‖h‖ ^ 2 := by
    intro h hh
    have hw'h : w' + h ∈ ball w₀ r_w := by
      rw [mem_ball]
      calc dist (w' + h) w₀ ≤ dist (w' + h) w' + dist w' w₀ := dist_triangle _ _ _
        _ = ‖h‖ + dist w' w₀ := by simp [dist_eq_norm]
        _ < δ + dist w' w₀ := by linarith [hh]
        _ = r_w := by dsimp [δ]; ring
    let γ : ℝ → ℂ := fun t ↦ z₀ + (t : ℂ) * (z - z₀)
    have hγ_rz : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball z₀ r_z := fun t ht ↦ by
      have hz_norm : ‖z - z₀‖ < r_z := by simpa [mem_ball, dist_eq_norm] using hz
      rw [mem_ball, dist_eq_norm]
      simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg (z - z₀)]
    have hγ_σ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball z₀ σ :=
      fun t ht ↦ ball_subset_ball hr_z_lt.le (hγ_rz t ht)
    let Δ : ℝ → ℂ := fun t ↦ Φ (w' + h, γ t) - Φ (w', γ t) - h * u (γ t)
    let Δ' : ℝ → ℂ := fun t ↦
      (z - z₀) * (f (γ t, Φ (w' + h, γ t)) - f (γ t, Φ (w', γ t)) - h * (A (γ t) * u (γ t)))
    have hΔ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Δ (Δ' t) t := fun t ht ↦ by
      have hd1 := hasDerivAt_ray_ode (ball_subset_ball hr_z_lt.le hz) (hΦd (w' + h) hw'h) t ht
      have hd2 := hasDerivAt_ray_ode (ball_subset_ball hr_z_lt.le hz) (hΦd w' hw') t ht
      have hdu := (hasDerivAt_ray_ode (f := fun p : ℂ × ℂ ↦ A p.1 * p.2) hz
        (fun ζ hζ ↦ by simpa using hu_dr ζ hζ) t ht).const_mul h
      convert (hd1.fun_sub hd2).fun_sub hdu using 1
      dsimp only [Δ', γ]; ring
    have hz_le : ‖z - z₀‖ ≤ σ :=
      (by simpa [mem_ball, dist_eq_norm] using (ball_subset_ball hr_z_lt.le hz) : ‖z - z₀‖ < σ).le
    let ε_G : ℝ := σ * M₂ * (Real.exp (L * σ)) ^ 2 * ‖h‖ ^ 2
    have hΔ_bound : ∀ t ∈ Ico (0 : ℝ) 1, ‖Δ' t‖ ≤ (σ * L) * ‖Δ t‖ + ε_G := fun t ht ↦ by
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      let p : ℂ × ℂ := (γ t, Φ (w', γ t))
      let v : ℂ × ℂ := (0, Φ (w' + h, γ t) - Φ (w', γ t))
      have hp_K : p ∈ K := hΦK w' hw' (γ t) (hγ_σ t ht_icc)
      have hpv_K : p + v ∈ K := by
        simpa [p, v] using hΦK (w' + h) hw'h (γ t) (hγ_σ t ht_icc)
      have hv_norm : ‖v‖ ≤ ‖h‖ * Real.exp (L * σ) := by
        have hv_eq : ‖v‖ = ‖Φ (w' + h, γ t) - Φ (w', γ t)‖ := by simp [v, Prod.norm_def]
        rw [hv_eq]
        simpa only [add_sub_cancel_left] using hLip_w (w' + h) hw'h w' hw' (γ t) (hγ_σ t ht_icc)
      have htaylor : ‖f (p + v) - f p - fderiv ℂ f p v‖ ≤ M₂ * (‖h‖ * Real.exp (L * σ)) ^ 2 := by
        refine (taylor_quad_rem_of_fderiv_bound hU hKU hKc hf hf_df hbound_d2f hp_K hpv_K).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_norm 2) hM₂
      have hfderiv_v : fderiv ℂ f p v = (Φ (w' + h, γ t) - Φ (w', γ t)) * A (γ t) := by
        have hv_smul : v = (Φ (w' + h, γ t) - Φ (w', γ t)) • e₂ := by
          ext <;> simp [v, e₂]
        rw [hv_smul, map_smul, smul_eq_mul]
      have hdecomp : f (γ t, Φ (w' + h, γ t)) - f (γ t, Φ (w', γ t)) - h * (A (γ t) * u (γ t)) =
          (f (p + v) - f p - fderiv ℂ f p v) + A (γ t) * Δ t := by
        have hpv_eq : p + v = (γ t, Φ (w' + h, γ t)) := by ext <;> simp [p, v]
        rw [hpv_eq, hfderiv_v]
        dsimp only [p, Δ]
        ring
      have hinner : ‖f (γ t, Φ (w' + h, γ t)) - f (γ t, Φ (w', γ t)) - h * (A (γ t) * u (γ t))‖ ≤
          L * ‖Δ t‖ + M₂ * (Real.exp (L * σ)) ^ 2 * ‖h‖ ^ 2 := by
        rw [hdecomp]
        calc ‖(f (p + v) - f p - fderiv ℂ f p v) + A (γ t) * Δ t‖
            ≤ ‖f (p + v) - f p - fderiv ℂ f p v‖ + ‖A (γ t) * Δ t‖ := norm_add_le _ _
          _ ≤ M₂ * (‖h‖ * Real.exp (L * σ)) ^ 2 + L * ‖Δ t‖ := by
              refine add_le_add htaylor ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hA_bound (γ t) (hγ_σ t ht_icc)) (norm_nonneg _)
          _ = L * ‖Δ t‖ + M₂ * (Real.exp (L * σ)) ^ 2 * ‖h‖ ^ 2 := by ring
      rw [show Δ' t = (z - z₀) *
        (f (γ t, Φ (w' + h, γ t)) - f (γ t, Φ (w', γ t)) - h * (A (γ t) * u (γ t))) from rfl,
        norm_mul]
      calc ‖z - z₀‖ *
            ‖f (γ t, Φ (w' + h, γ t)) - f (γ t, Φ (w', γ t)) - h * (A (γ t) * u (γ t))‖
          ≤ σ * (L * ‖Δ t‖ + M₂ * (Real.exp (L * σ)) ^ 2 * ‖h‖ ^ 2) :=
            mul_le_mul hz_le hinner (norm_nonneg _) hσ.le
        _ = (σ * L) * ‖Δ t‖ + ε_G := by dsimp [ε_G]; ring
    have hΔ0 : ‖Δ 0‖ ≤ 0 := by simp [Δ, γ, hΦ0 (w' + h) hw'h, hΦ0 w' hw', hu0]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (HasDerivAt.continuousOn fun t ht ↦ hΔ_deriv t ht)
      (fun t ht ↦ (hΔ_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      hΔ0 hΔ_bound 1 (right_mem_Icc.mpr zero_le_one)
    rw [sub_zero] at hgr
    have hgr2 := hgr.trans (TauCeti.gronwallBound_zero_le_mul_exp (by positivity) (by positivity))
    have hgr3 : ‖Φ (w' + h, z) - Φ (w', z) - h * u z‖ ≤ ε_G * Real.exp (σ * L) := by
      simpa only [Δ, γ, Complex.ofReal_one, one_mul, mul_one, add_sub_cancel] using hgr2
    exact hgr3.trans_eq (by dsimp [C₂, ε_G]; ring)
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let η : ℝ := min δ (c / (C₂ + 1))
  have hη_pos : 0 < η := lt_min hδ_pos (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hη_pos] with h hh
  have hh_norm : ‖h‖ < η := by simpa [mem_ball] using hh
  have h1 := hquad h (hh_norm.trans_le (min_le_left _ _))
  have h2 : C₂ * ‖h‖ ≤ c := by
    calc C₂ * ‖h‖ ≤ C₂ * (c / (C₂ + 1)) :=
          mul_le_mul_of_nonneg_left (hh_norm.le.trans (min_le_right _ _)) hC₂_nn
      _ = c * (C₂ / (C₂ + 1)) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (show (0 : ℝ) < C₂ + 1 by positivity)).mpr (by linarith)) hc.le
      _ = c := mul_one c
  simpa only [smul_eq_mul, id_eq, Real.norm_eq_abs, abs_norm] using
    h1.trans (by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

/-- Osgood's lemma on an open product `s₁ ×ˢ s₂ ⊆ ℂ × ℂ`. -/
private lemma analyticOnNhd_prod_of_separate {Φ : ℂ × ℂ → ℂ} {s₁ s₂ : Set ℂ}
    (hs₁ : IsOpen s₁) (hs₂ : IsOpen s₂) (hcont : ContinuousOn Φ (s₁ ×ˢ s₂))
    (hd₁ : ∀ z ∈ s₂, ∀ w ∈ s₁, DifferentiableAt ℂ (fun ζ ↦ Φ (ζ, z)) w)
    (hd₂ : ∀ w ∈ s₁, ∀ z ∈ s₂, DifferentiableAt ℂ (fun ζ ↦ Φ (w, ζ)) z) :
    AnalyticOnNhd ℂ Φ (s₁ ×ˢ s₂) := by
  let e : (Fin 2 → ℂ) ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  let S : Set (Fin 2 → ℂ) := e ⁻¹' (s₁ ×ˢ s₂)
  have hS_open : IsOpen S := (hs₁.prod hs₂).preimage e.continuous
  have hΦe : AnalyticOnNhd ℂ (Φ ∘ e) S :=
    (hcont.comp e.continuous.continuousOn fun _ hy ↦ hy).analyticOnNhd_of_differentiableAt_update
      hS_open fun y hy i ↦ by
        fin_cases i
        · change DifferentiableAt ℂ (fun x ↦ (Φ ∘ e) (Function.update y 0 x)) (y 0)
          have hfn : (fun x ↦ (Φ ∘ e) (Function.update y 0 x)) = fun x ↦ Φ (x, y 1) :=
            funext fun x ↦ by simp [e]
          rw [hfn]
          exact hd₁ (y 1) hy.2 (y 0) hy.1
        · change DifferentiableAt ℂ (fun x ↦ (Φ ∘ e) (Function.update y 1 x)) (y 1)
          have hfn : (fun x ↦ (Φ ∘ e) (Function.update y 1 x)) = fun x ↦ Φ (y 0, x) :=
            funext fun x ↦ by simp [e]
          rw [hfn]
          exact hd₂ (y 0) hy.1 (y 1) hy.2
  intro p hp
  rw [show Φ = (Φ ∘ e) ∘ e.symm from funext fun _ ↦ by simp]
  exact (hΦe (e.symm p) (by simpa [S] using hp)).comp (e.symm.analyticAt p)

/-- **Parametric holomorphic ODE flow theorem.**
If `f : ℂ × ℂ → ℂ` is complex differentiable on an open set `U` containing `(z₀, w₀)`, then there
exist radii `r_w > 0`, `r_z > 0` and a jointly complex-analytic flow `Φ : ℂ × ℂ → ℂ` on
`Metric.ball w₀ r_w ×ˢ Metric.ball z₀ r_z` such that `Φ (w, z₀) = w` for all
`w ∈ Metric.ball w₀ r_w`, and for all `(w, z) ∈ Metric.ball w₀ r_w ×ˢ Metric.ball z₀ r_z`,
`(z, Φ (w, z)) ∈ U` and `HasDerivAt (fun ζ ↦ Φ (w, ζ)) (f (z, Φ (w, z))) z`. -/
theorem exists_analyticOnNhd_holomorphic_ode_flow {U : Set (ℂ × ℂ)} {z₀ w₀ : ℂ}
    {f : ℂ × ℂ → ℂ} (hU : IsOpen U) (hmem : (z₀, w₀) ∈ U) (hf : DifferentiableOn ℂ f U) :
    ∃ r_w > 0, ∃ r_z > 0, ∃ Φ : ℂ × ℂ → ℂ,
      AnalyticOnNhd ℂ Φ (Metric.ball w₀ r_w ×ˢ Metric.ball z₀ r_z) ∧
      (∀ w ∈ Metric.ball w₀ r_w, Φ (w, z₀) = w) ∧
      (∀ w ∈ Metric.ball w₀ r_w, ∀ z ∈ Metric.ball z₀ r_z,
        (z, Φ (w, z)) ∈ U ∧ HasDerivAt (fun ζ ↦ Φ (w, ζ)) (f (z, Φ (w, z))) z) := by
  classical
  obtain ⟨R, hR_pos, hR_sub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hmem)
  let K : Set (ℂ × ℂ) := closedBall z₀ R ×ˢ closedBall w₀ R
  have hKU : K ⊆ U := by simpa only [K, closedBall_prod_same] using hR_sub
  have hK_comp : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hK_conv : Convex ℝ K := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hf_c2 : ContDiffOn ℂ 2 f U := hf.contDiffOn_of_finiteDimensional hU
  have hf_c1 : ContDiffOn ℂ 1 (fderiv ℂ f) U := hf_c2.fderiv_of_isOpen hU (by norm_num)
  have hf_df_diff : DifferentiableOn ℂ (fderiv ℂ f) U := hf_c1.differentiableOn one_ne_zero
  obtain ⟨L₀, hL₀⟩ := hK_comp.exists_bound_of_continuousOn (hf_c1.continuousOn.mono hKU)
  obtain ⟨M₂₀, hM₂₀⟩ := hK_comp.exists_bound_of_continuousOn
    ((hf_c1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  let L : ℝ := max L₀ 1
  let M₂ : ℝ := max M₂₀ 0
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  have hbound_df : ∀ p ∈ K, ‖fderiv ℂ f p‖ ≤ L := fun p hp ↦ (hL₀ p hp).trans (le_max_left _ _)
  have hbound_d2f : ∀ p ∈ K, ‖fderiv ℂ (fderiv ℂ f) p‖ ≤ M₂ :=
    fun p hp ↦ (hM₂₀ p hp).trans (le_max_left _ _)
  have hLip_f : ∀ p ∈ K, ∀ q ∈ K, ‖f q - f p‖ ≤ L * ‖q - p‖ := fun p hp q hq ↦
    hK_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ hf.differentiableAt (hU.mem_nhds (hKU hx))) hbound_df hp hq
  have hball_K : ball z₀ R ×ˢ ball w₀ R ⊆ K :=
    Set.prod_mono ball_subset_closedBall ball_subset_closedBall
  obtain ⟨σ, hσ_pos, _, _, _, hunif⟩ :=
    exists_uniform_radius_holomorphic_ode_sol hR_pos hR_pos (hf.mono (hball_K.trans hKU))
  let r_w : ℝ := R / 4
  have hr_w_pos : 0 < r_w := by positivity
  have hsol_w : ∀ w ∈ ball w₀ r_w, ∃ Ω : ℂ → ℂ,
      Ω z₀ = w ∧ DifferentiableOn ℂ Ω (ball z₀ σ) ∧
      (∀ z ∈ ball z₀ σ, (z, Ω z) ∈ ball z₀ R ×ˢ ball w₀ R) ∧
      (∀ z ∈ ball z₀ σ, HasDerivAt Ω (f (z, Ω z)) z) := fun w hw ↦ by
    obtain ⟨Ω, h0, hd, _, hmem', hdr⟩ := hunif z₀ (mem_ball_self hr_w_pos) w hw
    exact ⟨Ω, h0, hd, hmem', hdr⟩
  choose Ω hΩ using hsol_w
  let Φ : ℂ × ℂ → ℂ := fun p ↦ if hw : p.1 ∈ ball w₀ r_w then Ω p.1 hw p.2 else p.1
  have hΦ0 : ∀ w ∈ ball w₀ r_w, Φ (w, z₀) = w := fun w hw ↦ by
    simp only [Φ, dite_eq_left hw]; exact (hΩ w hw).1
  have hΦ_ball : ∀ w ∈ ball w₀ r_w, ∀ z ∈ ball z₀ σ, (z, Φ (w, z)) ∈ ball z₀ R ×ˢ ball w₀ R :=
    fun w hw z hz ↦ by simp only [Φ, dite_eq_left hw]; exact (hΩ w hw).2.2.1 z hz
  have hΦK : ∀ w ∈ ball w₀ r_w, ∀ z ∈ ball z₀ σ, (z, Φ (w, z)) ∈ K :=
    fun w hw z hz ↦ hball_K (hΦ_ball w hw z hz)
  have hΦd : ∀ w ∈ ball w₀ r_w, ∀ z ∈ ball z₀ σ,
      HasDerivAt (fun ζ ↦ Φ (w, ζ)) (f (z, Φ (w, z))) z := fun w hw z hz ↦ by
    simpa only [Φ, dite_eq_left hw] using (hΩ w hw).2.2.2 z hz
  have hLip_w : ∀ w₁ ∈ ball w₀ r_w, ∀ w₂ ∈ ball w₀ r_w, ∀ z ∈ ball z₀ σ,
      ‖Φ (w₁, z) - Φ (w₂, z)‖ ≤ ‖w₁ - w₂‖ * Real.exp (L * σ) :=
    fun w₁ hw₁ w₂ hw₂ z hz ↦
      ray_ode_lipschitz_in_param hLip_f hΦ0 hΦK hΦd hw₁ hw₂ hz
  let r_z : ℝ := cauchyLindelofRadius σ 2 (3 * L)
  have hr_z_pos : 0 < r_z := cauchyLindelofRadius_pos hσ_pos (by norm_num) (by positivity)
  have hr_z_lt : r_z < σ := cauchyLindelofRadius_lt hσ_pos
  have hcont : ContinuousOn Φ (ball w₀ r_w ×ˢ ball z₀ r_z) :=
    (continuousOn_prod_of_uniform_lipschitz (Real.exp_pos _).le hLip_w fun w hw ↦ by
      have hdiff : DifferentiableOn ℂ (fun z ↦ Φ (w, z)) (ball z₀ σ) := by
        simpa only [Φ, dite_eq_left hw] using (hΩ w hw).2.1
      exact hdiff.continuousOn).mono (Set.prod_mono Subset.rfl (ball_subset_ball hr_z_lt.le))
  have hd_w : ∀ z ∈ ball z₀ r_z, ∀ w ∈ ball w₀ r_w, DifferentiableAt ℂ (fun ζ ↦ Φ (ζ, z)) w := by
    intro z hz w hw
    obtain ⟨u, hu⟩ := hasDerivAt_param_of_variational_ode hU hKU hK_conv hf hf_df_diff
      hL_pos hM₂_nn hbound_df hbound_d2f hσ_pos hΦ0 hΦK hΦd hLip_w hw
    exact (hu z hz).differentiableAt
  have hd_z : ∀ w ∈ ball w₀ r_w, ∀ z ∈ ball z₀ r_z, DifferentiableAt ℂ (fun ζ ↦ Φ (w, ζ)) z :=
    fun w hw z hz ↦ (hΦd w hw z (ball_subset_ball hr_z_lt.le hz)).differentiableAt
  exact ⟨r_w, hr_w_pos, r_z, hr_z_pos, Φ,
    analyticOnNhd_prod_of_separate isOpen_ball isOpen_ball hcont hd_w hd_z,
    hΦ0, fun w hw z hz ↦ ⟨hKU (hΦK w hw z (ball_subset_ball hr_z_lt.le hz)),
      hΦd w hw z (ball_subset_ball hr_z_lt.le hz)⟩⟩

end HolomorphicFlow

end Complex

namespace ODE

/-! ### 2. Parametric Real-Analytic ODE Flows -/

section RealAnalyticFlow

/-- **Parametric real-analytic ODE flow theorem.**
If `f : ℝ × ℝ → ℝ` is real-analytic at `(x₀, y₀)`, then there exist radii `r_h > 0`, `r_x > 0`
and a jointly real-analytic flow `ψ : ℝ × ℝ → ℝ` on `Metric.ball y₀ r_h ×ˢ Metric.ball x₀ r_x`
such that `ψ (h, x₀) = h` for all `h ∈ Metric.ball y₀ r_h`, and for all
`h ∈ Metric.ball y₀ r_h` and `x ∈ Metric.ball x₀ r_x`,
`HasDerivAt (fun t ↦ ψ (h, t)) (f (x, ψ (h, x))) x`. -/
theorem exists_analyticOnNhd_real_ode_flow {x₀ y₀ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : AnalyticAt ℝ f (x₀, y₀)) :
    ∃ r_h > 0, ∃ r_x > 0, ∃ ψ : ℝ × ℝ → ℝ,
      AnalyticOnNhd ℝ ψ (Metric.ball y₀ r_h ×ˢ Metric.ball x₀ r_x) ∧
      (∀ h ∈ Metric.ball y₀ r_h, ψ (h, x₀) = h) ∧
      (∀ h ∈ Metric.ball y₀ r_h, ∀ x ∈ Metric.ball x₀ r_x,
        HasDerivAt (fun t ↦ ψ (h, t)) (f (x, ψ (h, x))) x) := by
  let eℝ : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let eℂ : (Fin 2 → ℂ) ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  let a₀ : Fin 2 → ℝ := ![x₀, y₀]
  have hf_pi : AnalyticAt ℝ (f ∘ eℝ) a₀ :=
    hf.comp_of_eq (eℝ.analyticAt a₀) (by simp [eℝ, a₀])
  obtain ⟨r, hr_pos, F_pi, hF_pi_an, hF_pi_real, hF_pi_star⟩ := hf_pi.exists_complexification
  let F : ℂ × ℂ → ℂ := F_pi ∘ eℂ.symm
  let U : Set (ℂ × ℂ) := ball (x₀ : ℂ) r ×ˢ ball (y₀ : ℂ) r
  have hU_open : IsOpen U := isOpen_ball.prod isOpen_ball
  have hU_mem : ((x₀ : ℂ), (y₀ : ℂ)) ∈ U := ⟨mem_ball_self hr_pos, mem_ball_self hr_pos⟩
  have hF_an : AnalyticOnNhd ℂ F U := by
    intro p hp
    have he_mem : eℂ.symm p ∈ ball (fun i : Fin 2 ↦ (a₀ i : ℂ)) r := by
      rw [mem_ball, dist_pi_lt_iff hr_pos]
      intro i; fin_cases i
      · simpa [eℂ, a₀] using hp.1
      · simpa [eℂ, a₀] using hp.2
    exact (hF_pi_an _ he_mem).comp (eℂ.symm.analyticAt p)
  have hF_real : ∀ x ∈ ball x₀ r, ∀ y ∈ ball y₀ r, F ((x : ℂ), (y : ℂ)) = (f (x, y) : ℂ) := by
    intro x hx y hy
    have hmem : ![x, y] ∈ ball a₀ r := by
      rw [mem_ball, dist_pi_lt_iff hr_pos]
      intro i; fin_cases i <;> simpa [a₀]
    have hfun : eℂ.symm ((x : ℂ), (y : ℂ)) = fun i : Fin 2 ↦ ((![x, y] i : ℝ) : ℂ) := by
      ext i; fin_cases i <;> simp [eℂ]
    simp only [F, Function.comp_apply, hfun, hF_pi_real _ hmem, eℝ]
    simp
  have hF_star : ∀ p : ℂ × ℂ, F (star p) = star (F p) := fun p ↦ by
    have hsym : eℂ.symm (star p) = star (eℂ.symm p) := by
      ext i; fin_cases i <;> simp [eℂ]
    simp only [F, Function.comp_apply, hsym, hF_pi_star]
  obtain ⟨r_w, hr_w_pos, r_z, hr_z_pos, Φ, hΦ_an, hΦ0, hΦ_ode⟩ :=
    Complex.exists_analyticOnNhd_holomorphic_ode_flow hU_open hU_mem hF_an.differentiableOn
  have hΦ_real : ∀ h ∈ ball y₀ r_w, ∀ x ∈ ball x₀ r_z, (Φ ((h : ℂ), (x : ℂ))).im = 0 := by
    intro h hh x hx
    have hh_ℂ : (h : ℂ) ∈ ball (y₀ : ℂ) r_w := by
      simpa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hh
    have hx_ℂ : (x : ℂ) ∈ ball (x₀ : ℂ) r_z := by
      simpa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hx
    let V : Set ℂ := ball (x₀ : ℂ) r_z
    let w₁ : ℂ → ℂ := fun ζ ↦ Φ ((h : ℂ), ζ)
    let w₂ : ℂ → ℂ := fun ζ ↦ star (Φ ((h : ℂ), star ζ))
    have hw₁_an : AnalyticOnNhd ℂ w₁ V := fun ζ hζ ↦
      (hΦ_an ((h : ℂ), ζ) ⟨hh_ℂ, hζ⟩).comp (analyticAt_const.prod analyticAt_id)
    have hV_star : ∀ ζ ∈ V, star ζ ∈ V := fun ζ hζ ↦ by
      have hsub : star ζ - (x₀ : ℂ) = star (ζ - (x₀ : ℂ)) := by simp
      rw [mem_ball, dist_eq_norm, hsub, norm_star]
      simpa [V, mem_ball, dist_eq_norm] using hζ
    have hw₁_ode : ∀ ζ ∈ V, (ζ, w₁ ζ) ∈ U ∧ HasDerivAt w₁ (F (ζ, w₁ ζ)) ζ :=
      fun ζ hζ ↦ hΦ_ode (h : ℂ) hh_ℂ ζ hζ
    have hw₂_ode : ∀ ζ ∈ V, (ζ, w₂ ζ) ∈ U ∧ HasDerivAt w₂ (F (ζ, w₂ ζ)) ζ := fun ζ hζ ↦ by
      have h1 := hw₁_ode (star ζ) (hV_star ζ hζ)
      have hU_star : (ζ, w₂ ζ) ∈ U := by
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm,
            show ζ - (x₀ : ℂ) = star (star ζ - (x₀ : ℂ)) by simp, norm_star]
          simpa [mem_ball, dist_eq_norm] using h1.1.1
        · rw [mem_ball, dist_eq_norm,
            show w₂ ζ - (y₀ : ℂ) = star (w₁ (star ζ) - (y₀ : ℂ)) by simp [w₁, w₂], norm_star]
          simpa [mem_ball, dist_eq_norm] using h1.1.2
      have h2 : HasDerivAt w₂ (star (F (star ζ, w₁ (star ζ)))) ζ := by
        simpa only [w₂, Function.comp_def, Complex.star_def, starRingEnd_self_apply] using
          h1.2.conj_conj
      have h2' : HasDerivAt w₂ (F (ζ, w₂ ζ)) ζ := by
        rwa [← hF_star (star ζ, w₁ (star ζ)), Prod.star_def, star_star] at h2
      exact ⟨hU_star, h2'⟩
    have heq : EqOn w₁ w₂ V := Complex.eqOn_holomorphic_ode_sol hU_open hF_an.differentiableOn
      isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self hr_z_pos)
      hw₁_an.differentiableOn (fun ζ hζ ↦ (hw₂_ode ζ hζ).2.differentiableAt.differentiableWithinAt)
      hw₁_ode hw₂_ode (by simp [w₁, w₂, hΦ0 (h : ℂ) hh_ℂ])
    have hconj := heq hx_ℂ
    simp only [w₁, w₂, Complex.star_def, Complex.conj_ofReal] at hconj
    exact Complex.conj_eq_iff_im.mp hconj.symm
  let ψ : ℝ × ℝ → ℝ := fun p ↦ (Φ ((p.1 : ℂ), (p.2 : ℂ))).re
  let emb : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) := Complex.ofRealCLM.prodMap Complex.ofRealCLM
  have hψ_an : AnalyticOnNhd ℝ ψ (ball y₀ r_w ×ˢ ball x₀ r_z) := by
    intro ⟨h, x⟩ ⟨hh, hx⟩
    have hmem : emb (h, x) ∈ ball (y₀ : ℂ) r_w ×ˢ ball (x₀ : ℂ) r_z :=
      ⟨by simpa [emb, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hh,
       by simpa [emb, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hx⟩
    have hΦ_real_an : AnalyticAt ℝ Φ (emb (h, x)) := (hΦ_an _ hmem).restrictScalars
    exact Complex.reCLM.analyticAt _ |>.comp (hΦ_real_an.comp (emb.analyticAt (h, x)))
  refine ⟨r_w, hr_w_pos, r_z, hr_z_pos, ψ, hψ_an, fun h hh ↦ ?_, fun h hh x hx ↦ ?_⟩
  · have hh_ℂ : (h : ℂ) ∈ ball (y₀ : ℂ) r_w := by
      simpa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hh
    simp [ψ, hΦ0 (h : ℂ) hh_ℂ]
  · have hh_ℂ : (h : ℂ) ∈ ball (y₀ : ℂ) r_w := by
      simpa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hh
    have hx_ℂ : (x : ℂ) ∈ ball (x₀ : ℂ) r_z := by
      simpa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hx
    obtain ⟨hmem_U, hderiv_ℂ⟩ := hΦ_ode (h : ℂ) hh_ℂ (x : ℂ) hx_ℂ
    have him := hΦ_real h hh x hx
    have hΦ_eq : Φ ((h : ℂ), (x : ℂ)) = (ψ (h, x) : ℂ) := Complex.ext rfl (by simp [him])
    have hx_r : x ∈ ball x₀ r := by
      simpa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hmem_U.1
    have hψ_r : ψ (h, x) ∈ ball y₀ r := by
      have h2 : (ψ (h, x) : ℂ) ∈ ball (y₀ : ℂ) r := hΦ_eq ▸ hmem_U.2
      simpa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using h2
    have hF_eq : F ((x : ℂ), Φ ((h : ℂ), (x : ℂ))) = (f (x, ψ (h, x)) : ℂ) := by
      rw [hΦ_eq, hF_real x hx_r (ψ (h, x)) hψ_r]
    rw [hF_eq] at hderiv_ℂ
    have hd_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hderiv_ℂ.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt)
    simpa only [Function.comp_def, Complex.reCLM_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Complex.ofRealCLM_apply,
      Complex.ofReal_one, one_mul, Complex.ofReal_re] using hd_re

end RealAnalyticFlow

/-! ### 3. Sharpness Counterexample -/

section Sharpness

/-- Peano non-uniqueness counterexample showing that real-analyticity cannot be dropped: for the
continuous non-analytic right-hand side `f (x, y) = 2 * √|y|`, `f` is not real-analytic at
`(0, 0)`, and both `y₁(x) = 0` and `y₂(x) = x * |x|` solve `y'(x) = f (x, y(x))` everywhere on `ℝ`
with `y₁(0) = y₂(0) = 0`, yet `y₁ x ≠ y₂ x` for every `x ≠ 0`. -/
theorem not_unique_real_ode_two_sqrt_abs :
    let f : ℝ × ℝ → ℝ := fun p ↦ 2 * Real.sqrt |p.2|
    let y₁ : ℝ → ℝ := fun _ ↦ 0
    let y₂ : ℝ → ℝ := fun x ↦ x * |x|
    Continuous f ∧
    ¬ AnalyticAt ℝ f (0, 0) ∧
    y₁ 0 = 0 ∧ y₂ 0 = 0 ∧
    (∀ x : ℝ, HasDerivAt y₁ (f (x, y₁ x)) x) ∧
    (∀ x : ℝ, HasDerivAt y₂ (f (x, y₂ x)) x) ∧
    (∀ x ≠ 0, y₁ x ≠ y₂ x) := by
  intro f y₁ y₂
  refine ⟨by fun_prop, ?_, rfl, by simp [y₂],
    fun x ↦ by simpa [f, y₁] using hasDerivAt_const x (0 : ℝ), ?_, ?_⟩
  · intro hf_an
    have hg_diff : DifferentiableAt ℝ (fun y : ℝ ↦ f (0, y)) 0 :=
      (hf_an.differentiableAt).comp 0 (differentiableAt_const (0 : ℝ) |>.prodMk differentiableAt_id)
    have hg' : HasDerivAt (fun y : ℝ ↦ f (0, y)) (deriv (fun y : ℝ ↦ f (0, y)) 0) 0 :=
      hg_diff.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope_zero] at hg'
    have hcomp : Tendsto (fun t : ℝ ↦ ((t ^ 2)⁻¹ • (f (0, 0 + t ^ 2) - f (0, 0))))
        (𝓝[>] (0 : ℝ)) (𝓝 (deriv (fun y : ℝ ↦ f (0, y)) 0)) := by
      refine hg'.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_pow 2).tendsto' 0 0 (by norm_num) |>.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht ↦ ne_of_gt (sq_pos_of_pos ht)))
    have hval : ∀ t ∈ Ioi (0 : ℝ),
        ((t ^ 2)⁻¹ • (f (0, 0 + t ^ 2) - f (0, 0))) = 2 / t := fun t ht ↦ by
      simp only [f, zero_add, abs_zero, Real.sqrt_zero, mul_zero, sub_zero, smul_eq_mul,
        abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.le]
      field_simp [ht.ne']
    have htwo : Tendsto (fun t : ℝ ↦ 2 / t) (𝓝[>] (0 : ℝ))
        (𝓝 (deriv (fun y : ℝ ↦ f (0, y)) 0)) :=
      hcomp.congr' (eventually_nhdsWithin_of_forall hval)
    have htop : Tendsto (fun t : ℝ ↦ 2 / t) (𝓝[>] (0 : ℝ)) atTop :=
      Tendsto.const_mul_atTop zero_lt_two tendsto_inv_nhdsGT_zero
    exact not_tendsto_nhds_of_tendsto_atTop htop (deriv (fun y : ℝ ↦ f (0, y)) 0) htwo
  · intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hev : y₂ =ᶠ[𝓝 x] fun s ↦ -(s ^ 2) := by
        filter_upwards [Iio_mem_nhds hx] with s hs
        simp [y₂, abs_of_neg hs, sq]
      have hsq : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (f (x, y₂ x)) x := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-(2 * x)) x := by
          simpa using (hasDerivAt_pow 2 x).fun_neg
        have hf_eq : f (x, y₂ x) = -(2 * x) := by
          simp only [f, y₂]
          rw [show |(x * |x|)| = x ^ 2 by rw [abs_mul, abs_abs, ← sq, sq_abs],
            Real.sqrt_sq_eq_abs, abs_of_neg hx]
          ring
        rwa [hf_eq]
      exact hsq.congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have hf0 : f (0, y₂ 0) = 0 := by simp [f, y₂]
      rw [hf0]
      refine squeeze_zero_norm (a := fun s : ℝ ↦ |s|) (fun s ↦ ?_)
        ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans (by simp))
      simp only [y₂, abs_zero, mul_zero, sub_zero, zero_add, smul_eq_mul, norm_mul, norm_inv,
        Real.norm_eq_abs, abs_abs]
      by_cases hs : s = 0
      · simp [hs]
      · field_simp [hs]; rfl
    · have hev : y₂ =ᶠ[𝓝 x] fun s ↦ s ^ 2 := by
        filter_upwards [Ioi_mem_nhds hx] with s hs
        simp [y₂, abs_of_pos hs, sq]
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (f (x, y₂ x)) x := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        have hf_eq : f (x, y₂ x) = 2 * x := by
          simp only [f, y₂]
          rw [show |(x * |x|)| = x ^ 2 by rw [abs_mul, abs_abs, ← sq, sq_abs],
            Real.sqrt_sq hx.le]
        rwa [hf_eq]
      exact hsq.congr_of_eventuallyEq hev
  · intro x hx heq
    have hmul : x * |x| = 0 := heq.symm
    rcases mul_eq_zero.mp hmul with rfl | habs
    · exact hx rfl
    · exact hx (abs_eq_zero.mp habs)

end Sharpness

end ODE
