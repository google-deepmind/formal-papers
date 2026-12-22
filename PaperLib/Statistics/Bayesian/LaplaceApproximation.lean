module

public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.Scheffe

/-!
# Laplace Approximation for Gibbs Posteriors

Uniform almost-sure convergence under bounded gradients on bounded convex open sets, second-order
multivariate Taylor remainder bounds and Euclidean Hessian symmetry/positivity, and Miller's
asymptotic Laplace approximation for rescaled Gibbs posteriors under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.ae_uniform_tendsto_of_lipschitz_of_isOpen`
* `ProbabilityTheory.norm_sub_secondOrderTaylor_le`, `ProbabilityTheory.euclideanHessian`,
  `ProbabilityTheory.euclideanHessian_isSymm`,
  `ProbabilityTheory.euclideanHessian_posSemidef_of_isLocalMin`
* `ProbabilityTheory.rescaledGibbsDensity`,
  `ProbabilityTheory.map_rescaled_gibbsPosterior_eq_withDensity`,
  `ProbabilityTheory.integral_rescaledGibbsDensity_eq_one`
* `ProbabilityTheory.tendsto_gibbsPosterior_ball_eq_one`,
  `ProbabilityTheory.tendsto_integral_abs_rescaledGibbsDensity_sub_gaussian`,
  `ProbabilityTheory.tendsto_gibbsPosterior_and_rescaledDensity_of_contDiffOn`

## References

* Takuo Matsubara, Jeremias Knoblauch, François-Xavier Briol, Chris. J. Oates, *Generalised
  Bayesian Inference for Discrete Intractable Likelihood*, arXiv:2206.08420 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Uniform almost-sure convergence under bounded gradients -/

section UniformConvergence

/-- Pointwise almost-sure convergence on a bounded convex open set `U` in a finite-dimensional
real normed space upgrades to uniform almost-sure convergence on `U` whenever the derivatives are
almost surely eventually bounded on `U`. -/
theorem ae_uniform_tendsto_of_lipschitz_of_isOpen
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U)
    (hU_open : IsOpen U) {D_n : ℕ → Ω → E → ℝ} {D : E → ℝ}
    (h_pt : ∀ θ ∈ U, ∀ᵐ ω ∂P, Tendsto (fun n ↦ D_n n ω θ) atTop (𝓝 (D θ)))
    (h_diff : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, DifferentiableOn ℝ (D_n n ω) U)
    (h_lip : ∀ᵐ ω ∂P, ∃ N : ℕ, ∃ C : ℝ, ∀ n ≥ N, ∀ θ ∈ U,
      ‖fderiv ℝ (D_n n ω) θ‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ ∈ U, |D_n n ω θ - D θ| < ε := by
  by_cases hU_ne : U.Nonempty
  · let A (k : ℕ) : Set Ω := {ω | ∃ N, ∀ n ≥ N, ∀ θ ∈ U, ‖fderiv ℝ (D_n n ω) θ‖ ≤ (k : ℝ)}
    have h_cov : {ω | ∃ N : ℕ, ∃ C : ℝ, ∀ n ≥ N, ∀ θ ∈ U, ‖fderiv ℝ (D_n n ω) θ‖ ≤ C} ⊆
        ⋃ k, A k := fun ω ⟨N, C, hC⟩ ↦
      let ⟨k, hk⟩ := exists_nat_ge C; mem_iUnion.mpr ⟨k, N, fun n hn θ hθ ↦ (hC n hn θ hθ).trans hk⟩
    obtain ⟨M, hM_ne⟩ : ∃ M, P (A M) ≠ 0 := by
      by_contra h_all; push Not at h_all
      have h_le : P Set.univ ≤ P (⋃ k, A k) + P (⋃ k, A k)ᶜ :=
        (measure_mono (Set.union_compl_self _).symm.subset).trans (measure_union_le _ _)
      rw [measure_univ, measure_iUnion_null h_all,
        measure_mono_null (compl_subset_compl.mpr h_cov) (ae_iff.mp h_lip), add_zero] at h_le
      exact one_ne_zero (le_antisymm h_le zero_le_one)
    have hD_lip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, |D θ₁ - D θ₂| ≤ (M : ℝ) * ‖θ₁ - θ₂‖ :=
      fun θ₁ hθ₁ θ₂ hθ₂ ↦ by
        have h_ne : ∃ ω₀ ∈ A M, (∃ N, ∀ n ≥ N, DifferentiableOn ℝ (D_n n ω₀) U) ∧
            Tendsto (fun n ↦ D_n n ω₀ θ₁) atTop (𝓝 (D θ₁)) ∧
            Tendsto (fun n ↦ D_n n ω₀ θ₂) atTop (𝓝 (D θ₂)) := by
          by_contra h_none
          exact hM_ne (measure_mono_null (show A M ⊆ {ω | ¬ ((∃ N, ∀ n ≥ N,
            DifferentiableOn ℝ (D_n n ω) U) ∧ Tendsto (fun n ↦ D_n n ω θ₁) atTop (𝓝 (D θ₁)) ∧
              Tendsto (fun n ↦ D_n n ω θ₂) atTop (𝓝 (D θ₂)))} from
            fun ω hω h_all ↦ h_none ⟨ω, hω, h_all⟩)
            (ae_iff.mp (h_diff.and ((h_pt θ₁ hθ₁).and (h_pt θ₂ hθ₂)))))
        obtain ⟨ω₀, ⟨N₂, hN₂⟩, ⟨N₁, hN₁⟩, hlim₁, hlim₂⟩ := h_ne
        refine le_of_tendsto (hlim₁.sub hlim₂).abs ?_
        filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
        simpa only [Real.norm_eq_abs] using hU_conv.norm_image_sub_le_of_norm_fderiv_le
          (fun θ hθ ↦ (hN₁ n ((le_max_left _ _).trans hn)).differentiableAt (hU_open.mem_nhds hθ))
          (hN₂ n ((le_max_right _ _).trans hn)) hθ₂ hθ₁
    obtain ⟨S, hS_count, hSU, hS_dense⟩ := TopologicalSpace.exists_countable_dense_subset U
    have h_ae_S : ∀ᵐ ω ∂P, ∀ θ ∈ S, Tendsto (fun n ↦ D_n n ω θ) atTop (𝓝 (D θ)) :=
      (ae_ball_iff hS_count).mpr fun θ hθ ↦ h_pt θ (hSU hθ)
    filter_upwards [h_diff, h_lip, h_ae_S] with ω ⟨N₁, hN₁⟩ ⟨N₂, C, hN₂⟩ hω_S ε hε
    let L : ℝ := max (M : ℝ) (max C 1); let δ : ℝ := ε / (3 * L)
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨F, hFU, hF_fin, hF_cov⟩ := Metric.finite_approx_of_totallyBounded
      (hU_bdd.isCompact_closure.totallyBounded.subset subset_closure) (δ / 2) (by positivity)
    have hF_choice : ∀ y ∈ F, ∃ s ∈ S, dist y s < δ / 2 :=
      fun y hy ↦ Metric.mem_closure_iff.mp (hS_dense (hFU hy)) (δ / 2) (by positivity)
    classical
    let sMap (y : E) : E := if hy : y ∈ F then Classical.choose (hF_choice y hy) else y
    have hsMap : ∀ y ∈ F, sMap y ∈ S ∧ dist y (sMap y) < δ / 2 :=
      fun y hy ↦ by simpa [sMap, hy] using Classical.choose_spec (hF_choice y hy)
    have h_ev_F : ∀ᶠ n in atTop, ∀ y ∈ hF_fin.toFinset, |D_n n ω (sMap y) - D (sMap y)| < ε / 3 :=
      (Filter.eventually_all_finset hF_fin.toFinset).mpr fun y hy ↦
        (hω_S _ (hsMap y (hF_fin.mem_toFinset.mp hy)).1).eventually
          (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [eventually_ge_atTop (max N₁ N₂), h_ev_F] with n hn hF_n θ hθ
    obtain ⟨y, hyF, hy_ball⟩ := Set.mem_iUnion₂.mp (hF_cov hθ)
    let s : E := sMap y; have hs_U : s ∈ U := hSU (hsMap y hyF).1
    have hθs_dist : ‖θ - s‖ < δ := by
      rw [← dist_eq_norm]
      exact (dist_triangle θ y s).trans_lt <|
        (add_lt_add (Metric.mem_ball.mp hy_ball) (hsMap y hyF).2).trans_eq (add_halves δ)
    have h_lip_n : |D_n n ω θ - D_n n ω s| ≤ L * ‖θ - s‖ := by
      simpa only [Real.norm_eq_abs] using hU_conv.norm_image_sub_le_of_norm_fderiv_le
        (fun x hx ↦ (hN₁ n ((le_max_left _ _).trans hn)).differentiableAt (hU_open.mem_nhds hx))
        (fun x hx ↦ (hN₂ n ((le_max_right _ _).trans hn) x hx).trans
          ((le_max_left C 1).trans (le_max_right _ _))) hs_U hθ
    have h_lip_D : |D s - D θ| ≤ L * ‖θ - s‖ := by
      have h1 := hD_lip s hs_U θ hθ; rw [norm_sub_rev] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have h1 := abs_add_le (D_n n ω θ - D_n n ω s + (D_n n ω s - D s)) (D s - D θ)
    have h2 := abs_add_le (D_n n ω θ - D_n n ω s) (D_n n ω s - D s)
    have h3 := hF_n y (hF_fin.mem_toFinset.mpr hyF)
    have h4 : L * ‖θ - s‖ < ε / 3 :=
      (mul_lt_mul_of_pos_left hθs_dist hL_pos).trans_eq (by dsimp [δ]; field_simp [hL_pos.ne'])
    rw [show D_n n ω θ - D θ = (D_n n ω θ - D_n n ω s) + (D_n n ω s - D s) + (D s - D θ) by ring]
    linarith
  · exact Filter.Eventually.of_forall fun _ _ _ ↦
      Filter.Eventually.of_forall fun _ θ hθ ↦ absurd ⟨θ, hθ⟩ hU_ne

end UniformConvergence

/-! ### Second-order Taylor bound and Euclidean Hessian matrix -/

section SecondOrderTaylorAndHessian

private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ₀ v : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ θ₀ + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add θ₀

private lemma iteratedDeriv_comp_line_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {θ₀ v : E} {s₀ : Set ℝ} (hf_diff : ∀ t ∈ s₀, DifferentiableAt ℝ f (θ₀ + t • v)) :
    Set.EqOn (deriv (fun t ↦ f (θ₀ + t • v))) (fun t ↦ fderiv ℝ f (θ₀ + t • v) v) s₀ :=
  fun t ht ↦ ((hf_diff t ht).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line θ₀ v t)).deriv

private lemma iteratedDeriv_comp_line_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {θ₀ v : E} {s₀ : Set ℝ} (hs₀ : IsOpen s₀)
    (hf_diff : ∀ t ∈ s₀, DifferentiableAt ℝ f (θ₀ + t • v))
    (hf'_diff : ∀ t ∈ s₀, DifferentiableAt ℝ (fderiv ℝ f) (θ₀ + t • v)) :
    Set.EqOn (iteratedDeriv 2 (fun t ↦ f (θ₀ + t • v)))
      (fun t ↦ fderiv ℝ (fderiv ℝ f) (θ₀ + t • v) v v) s₀ := fun t ht ↦ by
  have h_eq := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨s₀, hs₀.mem_nhds ht, iteratedDeriv_comp_line_one hf_diff⟩
  have h_d2 : HasDerivAt (fun u ↦ fderiv ℝ f (θ₀ + u • v) v)
      (fderiv ℝ (fderiv ℝ f) (θ₀ + t • v) v v) t := by
    simpa [Function.comp_def] using (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp
      (θ₀ + t • v) (hf'_diff t ht).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_line θ₀ v t))
  rw [iteratedDeriv_succ, iteratedDeriv_one, h_eq.deriv_eq]; exact h_d2.deriv

private lemma iteratedDeriv_comp_line_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {θ₀ v : E} {s₀ : Set ℝ} (hs₀ : IsOpen s₀)
    (hf_diff : ∀ t ∈ s₀, DifferentiableAt ℝ f (θ₀ + t • v))
    (hf'_diff : ∀ t ∈ s₀, DifferentiableAt ℝ (fderiv ℝ f) (θ₀ + t • v))
    (hf''_diff : ∀ t ∈ s₀, DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) (θ₀ + t • v)) :
    Set.EqOn (iteratedDeriv 3 (fun t ↦ f (θ₀ + t • v)))
      (fun t ↦ iteratedFDeriv ℝ 3 f (θ₀ + t • v) ![v, v, v]) s₀ := fun t ht ↦ by
  have h_eq : iteratedDeriv 2 (fun u ↦ f (θ₀ + u • v)) =ᶠ[𝓝 t]
      fun u ↦ iteratedFDeriv ℝ 2 f (θ₀ + u • v) ![v, v] :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨s₀, hs₀.mem_nhds ht, fun u hu ↦ by
      dsimp only; rw [iteratedDeriv_comp_line_two hs₀ hf_diff hf'_diff hu,
        iteratedFDeriv_two_apply]; rfl⟩
  let ev2 : (E [×2]→L[ℝ] ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun T ↦ T ![v, v], map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (‖v‖ ^ 2) (fun T ↦ by simpa [Fin.prod_univ_two, sq, mul_comm] using T.le_opNorm ![v, v])
  have h_tail : (fderiv ℝ (iteratedFDeriv ℝ 2 f) (θ₀ + t • v) v) ![v, v] =
      iteratedFDeriv ℝ 3 f (θ₀ + t • v) ![v, v, v] := by rw [iteratedFDeriv_succ_apply_left]; rfl
  have h_d3 : HasDerivAt (fun u ↦ iteratedFDeriv ℝ 2 f (θ₀ + u • v) ![v, v])
      (iteratedFDeriv ℝ 3 f (θ₀ + t • v) ![v, v, v]) t := by
    simpa [ev2, Function.comp_def, h_tail] using (ev2.hasFDerivAt.comp (θ₀ + t • v)
      (hf''_diff t ht).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_line θ₀ v t)
  rw [iteratedDeriv_succ, h_eq.deriv_eq]; exact h_d3.deriv

/-- **Second-order Taylor remainder bound** on an open ball in a real normed space. -/
theorem norm_sub_secondOrderTaylor_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {θ₀ : E} {r M : ℝ} (hf : ContDiffOn ℝ 3 f (Metric.ball θ₀ r))
    (hM : ∀ y ∈ Metric.ball θ₀ r, ‖iteratedFDeriv ℝ 3 f y‖ ≤ M)
    {x : E} (hx : x ∈ Metric.ball θ₀ r) :
    |f x - f θ₀ - fderiv ℝ f θ₀ (x - θ₀) -
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f θ₀ ![x - θ₀, x - θ₀]| ≤
      (M / 6) * ‖x - θ₀‖ ^ 3 := by
  by_cases h_eq : x = θ₀
  · subst h_eq
    have hz : iteratedFDeriv ℝ 2 f x ![0, 0] = 0 :=
      (iteratedFDeriv ℝ 2 f x).map_coord_zero 0 (by simp)
    simp [hz]
  · let v : E := x - θ₀; let g : ℝ → E := fun t ↦ θ₀ + t • v; let φ : ℝ → ℝ := fun t ↦ f (g t)
    let s₀ : Set ℝ := g ⁻¹' Metric.ball θ₀ r
    have hs₀_open : IsOpen s₀ :=
      Metric.isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hφ_cd : ContDiffOn ℝ 3 φ s₀ :=
      hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
        (Set.mapsTo_preimage g _)
    have hIcc_sub : Set.uIcc (0 : ℝ) 1 ⊆ s₀ := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht; change dist (θ₀ + t • v) θ₀ < r
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt
        (by simpa [v, dist_eq_norm] using hx)
    obtain ⟨t', ht'_mem, ht'_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := φ)
      (x := (1 : ℝ)) (x₀ := (0 : ℝ)) (n := 2) zero_ne_one (hφ_cd.mono hIcc_sub)
    rw [Set.uIoo_of_lt zero_lt_one] at ht'_mem
    have ht'_s₀ : t' ∈ s₀ :=
      hIcc_sub (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Set.Ioo_subset_Icc_self ht'_mem)
    have hf_d : ∀ t ∈ s₀, DifferentiableAt ℝ f (g t) :=
      fun t ht ↦ (hf.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt (by norm_num)
    have hf'_d : ∀ t ∈ s₀, DifferentiableAt ℝ (fderiv ℝ f) (g t) := fun t ht ↦
      ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num)
    have hf''_d : ∀ t ∈ s₀, DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) (g t) := fun t ht ↦
      (hf.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt_iteratedFDeriv (by norm_num)
    have h0_s₀ : (0 : ℝ) ∈ s₀ := hIcc_sub Set.left_mem_uIcc
    have hu := uniqueDiffOn_uIcc (zero_ne_one : (0 : ℝ) ≠ 1)
    have hφ0 := hφ_cd.contDiffAt (hs₀_open.mem_nhds h0_s₀)
    have h_teval : taylorWithinEval φ 2 (Set.uIcc 0 1) 0 1 =
        f θ₀ + fderiv ℝ f θ₀ v + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f θ₀ ![v, v] := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        iteratedDerivWithin_zero,
        iteratedDerivWithin_eq_iteratedDeriv hu (hφ0.of_le (by norm_num)) Set.left_mem_uIcc,
        iteratedDerivWithin_eq_iteratedDeriv hu (hφ0.of_le (by norm_num)) Set.left_mem_uIcc,
        iteratedDeriv_one, iteratedDeriv_comp_line_one hf_d h0_s₀,
        iteratedDeriv_comp_line_two hs₀_open hf_d hf'_d h0_s₀, iteratedFDeriv_two_apply]
      norm_num [φ, g, Nat.factorial]
    have h_num : |iteratedFDeriv ℝ 3 f (g t') ![v, v, v]| ≤ M * ‖v‖ ^ 3 :=
      (by simpa [Real.norm_eq_abs, Fin.prod_univ_three, pow_three, mul_assoc] using
        (iteratedFDeriv ℝ 3 f (g t')).le_opNorm ![v, v, v] :
          |iteratedFDeriv ℝ 3 f (g t') ![v, v, v]| ≤ ‖iteratedFDeriv ℝ 3 f (g t')‖ * ‖v‖ ^ 3).trans
        (mul_le_mul_of_nonneg_right (hM (g t') ht'_s₀) (pow_nonneg (norm_nonneg v) 3))
    rw [show f x - f θ₀ - fderiv ℝ f θ₀ v - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f θ₀ ![v, v] =
        φ 1 - taylorWithinEval φ 2 (Set.uIcc 0 1) 0 1 by rw [h_teval]; simp [φ, g, v]; ring,
      ht'_eq, iteratedDeriv_comp_line_three hs₀_open hf_d hf'_d hf''_d ht'_s₀, sub_zero, one_pow,
      mul_one, show (Nat.factorial (2 + 1) : ℝ) = 6 by norm_num [Nat.factorial],
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 6)]
    linarith

section HessianMatrix

/-- The Euclidean Hessian matrix of `f : EuclideanSpace ℝ ι → ℝ` at `θ₀`. -/
noncomputable def euclideanHessian {ι : Type*} [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (θ₀ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ f) θ₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Unfolding equation for `ProbabilityTheory.euclideanHessian`. -/
theorem euclideanHessian_def {ι : Type*} [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (θ₀ : EuclideanSpace ℝ ι) :
    euclideanHessian f θ₀ = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ f) θ₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by rfl

/-- Pointwise entry evaluation of `ProbabilityTheory.euclideanHessian`. -/
@[simp, grind =]
theorem euclideanHessian_apply {ι : Type*} [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (θ₀ : EuclideanSpace ℝ ι) (i j : ι) :
    euclideanHessian f θ₀ i j =
      fderiv ℝ (fderiv ℝ f) θ₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by rfl

/-- Directional-derivative form of `ProbabilityTheory.euclideanHessian` at a point where
`fderiv ℝ f` is differentiable. -/
theorem euclideanHessian_apply_eq_fderiv_eval {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {θ₀ : EuclideanSpace ℝ ι}
    (hf' : DifferentiableAt ℝ (fderiv ℝ f) θ₀) (i j : ι) :
    euclideanHessian f θ₀ i j =
      fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single j 1)) θ₀
        (EuclideanSpace.single i 1) := by
  have : Fintype ι := Fintype.ofFinite ι
  have h1 := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1) :
    (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ).hasFDerivAt).comp θ₀ hf'.hasFDerivAt
  rw [euclideanHessian_apply,
    show (fun z ↦ fderiv ℝ f z (EuclideanSpace.single j 1)) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ fderiv ℝ f from rfl,
    h1.fderiv]; rfl

/-- Symmetry of `ProbabilityTheory.euclideanHessian` via Clairaut's theorem. -/
theorem euclideanHessian_isSymm {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {θ₀ : EuclideanSpace ℝ ι}
    (hf : ∀ᶠ y in 𝓝 θ₀, DifferentiableAt ℝ f y)
    (hf' : DifferentiableAt ℝ (fderiv ℝ f) θ₀) :
    (euclideanHessian f θ₀).IsSymm := by
  have : Fintype ι := Fintype.ofFinite ι
  ext i j; rw [Matrix.transpose_apply, euclideanHessian_apply, euclideanHessian_apply]
  exact second_derivative_symmetric_of_eventually_of_real
    (hf.mono fun _ hy ↦ hy.hasFDerivAt) hf'.hasFDerivAt
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

section HessianFintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma euclideanSpace_eq_sum_single (v : EuclideanSpace ℝ ι) :
    v = ∑ i : ι, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Finset.sum_apply, Pi.single_apply]

/-- Quadratic/bilinear form identification:
`⟪v, (euclideanHessian f θ₀).toEuclideanLin w⟫ = fderiv ℝ (fderiv ℝ f) θ₀ v w`. -/
theorem inner_euclideanHessian_toEuclideanLin (f : EuclideanSpace ℝ ι → ℝ)
    (θ₀ v w : EuclideanSpace ℝ ι) :
    ⟪v, (euclideanHessian f θ₀).toEuclideanLin w⟫ = fderiv ℝ (fderiv ℝ f) θ₀ v w := by
  have h_lhs : ⟪v, (euclideanHessian f θ₀).toEuclideanLin w⟫ =
      ∑ i : ι, ∑ j : ι, (v i * w j) * euclideanHessian f θ₀ i j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.ofLp_toLpLin, Matrix.mulVec, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h_rhs : fderiv ℝ (fderiv ℝ f) θ₀ v w =
      ∑ i : ι, ∑ j : ι, (v i * w j) * euclideanHessian f θ₀ i j := by
    conv_lhs => rw [euclideanSpace_eq_sum_single v, euclideanSpace_eq_sum_single w]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, euclideanHessian_apply]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h_lhs, h_rhs]

/-- Iterated second derivative identification:
`⟪v, (euclideanHessian f θ₀).toEuclideanLin w⟫ = iteratedFDeriv ℝ 2 f θ₀ ![v, w]`. -/
theorem inner_euclideanHessian_toEuclideanLin_eq_iteratedFDeriv (f : EuclideanSpace ℝ ι → ℝ)
    (θ₀ v w : EuclideanSpace ℝ ι) :
    ⟪v, (euclideanHessian f θ₀).toEuclideanLin w⟫ = iteratedFDeriv ℝ 2 f θ₀ ![v, w] := by
  rw [inner_euclideanHessian_toEuclideanLin, iteratedFDeriv_two_apply]; rfl

/-- Euclidean Hessian form of the second-order Taylor remainder bound on an open ball. -/
theorem norm_sub_secondOrderTaylor_euclideanHessian_le
    {f : EuclideanSpace ℝ ι → ℝ} {θ₀ : EuclideanSpace ℝ ι} {r M : ℝ}
    (hf : ContDiffOn ℝ 3 f (Metric.ball θ₀ r))
    (hM : ∀ y ∈ Metric.ball θ₀ r, ‖iteratedFDeriv ℝ 3 f y‖ ≤ M)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Metric.ball θ₀ r) :
    |f x - f θ₀ - fderiv ℝ f θ₀ (x - θ₀) -
        (1 / 2 : ℝ) * ⟪x - θ₀, (euclideanHessian f θ₀).toEuclideanLin (x - θ₀)⟫| ≤
      (M / 6) * ‖x - θ₀‖ ^ 3 := by
  rw [inner_euclideanHessian_toEuclideanLin_eq_iteratedFDeriv]
  exact norm_sub_secondOrderTaylor_le hf hM hx

/-- At a local minimizer `θ₀` of a $C^2$ function `f`, `euclideanHessian f θ₀` is positive
semidefinite. -/
theorem euclideanHessian_posSemidef_of_isLocalMin {f : EuclideanSpace ℝ ι → ℝ}
    {θ₀ : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f θ₀) (hmin : IsLocalMin f θ₀) :
    (euclideanHessian f θ₀).PosSemidef := by
  have hsymm : (euclideanHessian f θ₀).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; rw [Matrix.transpose_apply, euclideanHessian_apply, euclideanHessian_apply]
    exact hf.isSymmSndFDerivAt (by simp) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x ↦ ?_⟩
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x; let φ : ℝ → ℝ := fun t ↦ f (θ₀ + t • v)
  rw [show star x ⬝ᵥ (euclideanHessian f θ₀).mulVec x =
      ⟪v, (euclideanHessian f θ₀).toEuclideanLin v⟫ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [v, star_trivial, dotProduct_comm]]
  have hg_cont : Continuous (fun t : ℝ ↦ θ₀ + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0_eq : θ₀ + (0 : ℝ) • v = θ₀ := by simp
  have hφ_at : ContDiffAt ℝ 2 φ 0 :=
    (h0_eq ▸ hf).comp 0 (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  obtain ⟨U, hU_mem, hU_cd⟩ := hφ_at.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU_mem
  have h_littleO := taylor_isLittleO (convex_ball (0 : ℝ) r) (Metric.mem_ball_self hr_pos)
    (hU_cd.mono hrU)
  rw [Metric.isOpen_ball.nhdsWithin_eq (Metric.mem_ball_self hr_pos)] at h_littleO
  have hφ_d1 : deriv φ 0 = 0 := by
    have hd : HasDerivAt φ (fderiv ℝ f (θ₀ + (0 : ℝ) • v) v) 0 :=
      ((h0_eq ▸ hf).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_line θ₀ v 0)
    rw [hd.deriv, h0_eq, hmin.fderiv_eq_zero, zero_apply]
  have hφ_d2 : iteratedDeriv 2 φ 0 = ⟪v, (euclideanHessian f θ₀).toEuclideanLin v⟫ := by
    obtain ⟨V, hV_mem, hV_cd⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.mp hV_mem; have hρ_cd := hV_cd.mono hρV
    rw [iteratedDeriv_comp_line_two (Metric.isOpen_ball.preimage hg_cont)
      (fun t ht ↦ (hρ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt
        (by norm_num))
      (fun t ht ↦ ((hρ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num)) (by simp [hρ]),
      inner_euclideanHessian_toEuclideanLin]; simp
  have h_tf : ∀ t : ℝ, taylorWithinEval φ 2 (Metric.ball 0 r) 0 t =
      f θ₀ + (1 / 2 : ℝ) * ⟪v, (euclideanHessian f θ₀).toEuclideanLin v⟫ * t ^ 2 := fun t ↦ by
    have hu : UniqueDiffOn ℝ (Metric.ball (0 : ℝ) r) := Metric.isOpen_ball.uniqueDiffOn
    have hm : (0 : ℝ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr_pos
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      iteratedDerivWithin_zero,
      iteratedDerivWithin_eq_iteratedDeriv hu (hφ_at.of_le (by norm_num)) hm,
      iteratedDerivWithin_eq_iteratedDeriv hu (hφ_at.of_le (by norm_num)) hm,
      iteratedDeriv_one, hφ_d1, hφ_d2]; simp [φ, Nat.factorial]; ring
  have h_min_phi : ∀ᶠ t : ℝ in 𝓝 0, f θ₀ ≤ φ t :=
    (show Tendsto (fun t : ℝ ↦ θ₀ + t • v) (𝓝 0) (𝓝 θ₀) from
      by simpa using hg_cont.tendsto 0).eventually hmin
  by_contra! hQ_neg; let Q : ℝ := ⟪v, (euclideanHessian f θ₀).toEuclideanLin v⟫
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    (h_min_phi.and (h_littleO.bound (by linarith : 0 < -Q / 4)))
  let t : ℝ := δ / 2; have ht_pos : 0 < t := by positivity
  obtain ⟨ht_min, ht_err⟩ := hδ (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]; dsimp [t]; linarith)
  rw [h_tf t, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg t)] at ht_err
  have h_neg : φ t - f θ₀ ≤ (Q / 4) * t ^ 2 := by linarith [(abs_le.mp ht_err).2]
  have h_pos : 0 ≤ φ t - f θ₀ := sub_nonneg.mpr ht_min
  have h_t2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos; nlinarith

end HessianFintype

end HessianMatrix

end SecondOrderTaylorAndHessian

/-! ### Rescaled Gibbs densities -/

section RescaledGibbsDensity

variable {ι : Type*} [Fintype ι]

private lemma integrable_comp_add_inv_smul {f : EuclideanSpace ℝ ι → ℝ} (hf : Integrable f volume)
    (θ₀ : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) :
    Integrable (fun u ↦ f (θ₀ + s⁻¹ • u)) volume :=
  (hf.comp_add_left θ₀).comp_smul (inv_ne_zero hs.ne')

private lemma integral_comp_add_inv_smul (f : EuclideanSpace ℝ ι → ℝ) (θ₀ : EuclideanSpace ℝ ι)
    {s : ℝ} (hs : 0 < s) :
    ∫ u, f (θ₀ + s⁻¹ • u) ∂volume = s ^ Fintype.card ι * ∫ θ, f θ ∂volume := by
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x ↦ f (θ₀ + x)) s⁻¹
    (hR := inv_nonneg.mpr hs.le), integral_add_left_eq_self f θ₀, finrank_euclideanSpace,
    smul_eq_mul, inv_pow, inv_inv]

/-- The rescaled Gibbs posterior density under $\theta = \theta_0 + \mathrm{scale}^{-1} u$
relative to a prior density `π`. -/
noncomputable def rescaledGibbsDensity (ψ₀ : Measure (EuclideanSpace ℝ ι))
    (π Φ : EuclideanSpace ℝ ι → ℝ) (θ₀ : EuclideanSpace ℝ ι) (scale : ℝ)
    (u : EuclideanSpace ℝ ι) : ℝ :=
  scale ^ (-(Fintype.card ι : ℝ)) *
    gibbsDensity ψ₀ Φ (θ₀ + scale⁻¹ • u) * π (θ₀ + scale⁻¹ • u)

/-- Unfolding equation for `ProbabilityTheory.rescaledGibbsDensity`. -/
theorem rescaledGibbsDensity_def (ψ₀ : Measure (EuclideanSpace ℝ ι))
    (π Φ : EuclideanSpace ℝ ι → ℝ) (θ₀ : EuclideanSpace ℝ ι) (scale : ℝ) :
    rescaledGibbsDensity ψ₀ π Φ θ₀ scale = fun u ↦
      scale ^ (-(Fintype.card ι : ℝ)) *
        gibbsDensity ψ₀ Φ (θ₀ + scale⁻¹ • u) * π (θ₀ + scale⁻¹ • u) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.rescaledGibbsDensity`. -/
@[simp, grind =]
theorem rescaledGibbsDensity_apply (ψ₀ : Measure (EuclideanSpace ℝ ι))
    (π Φ : EuclideanSpace ℝ ι → ℝ) (θ₀ : EuclideanSpace ℝ ι) (scale : ℝ)
    (u : EuclideanSpace ℝ ι) :
    rescaledGibbsDensity ψ₀ π Φ θ₀ scale u =
      scale ^ (-(Fintype.card ι : ℝ)) *
        gibbsDensity ψ₀ Φ (θ₀ + scale⁻¹ • u) * π (θ₀ + scale⁻¹ • u) := by rfl

/-- Pointwise nonnegativity of `ProbabilityTheory.rescaledGibbsDensity`. -/
theorem rescaledGibbsDensity_nonneg (ψ₀ : Measure (EuclideanSpace ℝ ι))
    {π Φ : EuclideanSpace ℝ ι → ℝ} (hπ_nn : ∀ θ, 0 ≤ π θ) (θ₀ : EuclideanSpace ℝ ι)
    {scale : ℝ} (hscale : 0 ≤ scale) (u : EuclideanSpace ℝ ι) :
    0 ≤ rescaledGibbsDensity ψ₀ π Φ θ₀ scale u := by
  rw [rescaledGibbsDensity_apply, gibbsDensity_apply]
  have hZ_nn : 0 ≤ gibbsPartition ψ₀ Φ :=
    gibbsPartition_eq_integral ψ₀ Φ ▸ integral_nonneg fun _ ↦ (Real.exp_pos _).le
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hscale _)
    (mul_nonneg (inv_nonneg.mpr hZ_nn) (Real.exp_nonneg _))) (hπ_nn _)

private lemma gibbsPosterior_eq_volume_withDensity {π Φ : EuclideanSpace ℝ ι → ℝ}
    (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_meas : AEMeasurable π volume)
    (hL_int : Integrable (fun θ ↦ Real.exp (-Φ θ) * π θ) volume) :
    let ψ₀ := volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))
    gibbsPosterior ψ₀ Φ = volume.withDensity
      (fun θ ↦ ENNReal.ofReal (gibbsDensity ψ₀ Φ θ * π θ)) := by
  intro ψ₀
  have hπ_ae_nz : ∀ᵐ θ ∂ψ₀, π θ ≠ 0 := by
    let π' := hπ_meas.mk π; have hπ_eq : π =ᵐ[volume] π' := hπ_meas.ae_eq_mk
    have hm0 : MeasurableSet {θ | π' θ = 0} := hπ_meas.measurable_mk (measurableSet_singleton 0)
    have h_null : ψ₀ {θ | π' θ = 0} = 0 := by
      rw [withDensity_apply _ hm0, ← lintegral_indicator hm0]
      have h_eq : {θ | π' θ = 0}.indicator (fun θ ↦ ENNReal.ofReal (π θ)) =ᵐ[volume]
          fun _ ↦ (0 : ℝ≥0∞) := by
        filter_upwards [hπ_eq] with θ hθ
        by_cases h : θ ∈ {θ | π' θ = 0}
        · simp [h, hθ, Set.mem_ofPred_eq.mp h]
        · simp [Set.indicator_of_notMem h]
      rw [lintegral_congr_ae h_eq, lintegral_zero]
    have hπ'_nz : ∀ᵐ θ ∂ψ₀, π' θ ≠ 0 := ae_iff.mpr (by simpa only [not_not] using h_null)
    filter_upwards [hπ'_nz, (withDensity_absolutelyContinuous _ _).ae_eq hπ_eq] with θ h1 h2
    rwa [h2]
  have h_ac := withDensity_absolutelyContinuous volume (fun θ ↦ ENNReal.ofReal (π θ))
  have h_div : (fun θ ↦ Real.exp (-Φ θ)) =ᵐ[ψ₀] fun θ ↦ (Real.exp (-Φ θ) * π θ) / π θ :=
    hπ_ae_nz.mono fun θ hθ ↦ (mul_div_cancel_right₀ _ hθ).symm
  have h_gd_aem : AEMeasurable (fun θ ↦ ENNReal.ofReal (gibbsDensity ψ₀ Φ θ)) ψ₀ := by
    rw [show gibbsDensity ψ₀ Φ = fun θ ↦ (gibbsPartition ψ₀ Φ)⁻¹ * Real.exp (-Φ θ) from
      funext (gibbsDensity_apply ψ₀ Φ)]
    exact (((((hL_int.aestronglyMeasurable.aemeasurable.mono_ac h_ac).div
      (hπ_meas.mono_ac h_ac)).congr h_div.symm).const_mul _)).ennreal_ofReal
  ext s hs
  rw [gibbsPosterior_def, weightedGibbsPosterior_def, weightedGibbsDensity_def,
    show (fun θ ↦ ENNReal.ofReal ((weightedGibbsPartition ψ₀ (fun _ ↦ 1) Φ)⁻¹ *
      weightedGibbsLikelihood (fun _ ↦ 1) Φ θ)) = fun θ ↦ ENNReal.ofReal (gibbsDensity ψ₀ Φ θ)
      from funext fun θ ↦ by simp [gibbsDensity_apply, gibbsPartition_def],
    withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    ← lintegral_indicator hs,
    lintegral_withDensity_eq_lintegral_mul₀' hπ_meas.ennreal_ofReal (h_gd_aem.indicator hs)]
  refine lintegral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  by_cases hθ : θ ∈ s
  · simp only [Pi.mul_apply, Set.indicator_of_mem hθ]; rw [← ENNReal.ofReal_mul (hπ_nn θ), mul_comm]
  · simp [Set.indicator_of_notMem hθ]

private lemma gibbsPartition_eq_rpow_integral_rescaled {π Φ : EuclideanSpace ℝ ι → ℝ}
    (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_meas : AEMeasurable π volume) (θ₀ : EuclideanSpace ℝ ι)
    {r : ℝ} (hr : 0 < r) :
    let ψ₀ := volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))
    gibbsPartition ψ₀ Φ = r ^ (-(Fintype.card ι : ℝ)) *
      ∫ u, Real.exp (-Φ (θ₀ + r⁻¹ • u)) * π (θ₀ + r⁻¹ • u) ∂volume := by
  intro ψ₀
  rw [gibbsPartition_eq_integral, TauCeti.MeasureTheory.integral_withDensity_ofReal hπ_meas
    (ae_of_all _ hπ_nn)]
  simp_rw [smul_eq_mul, mul_comm (π _)]
  rw [integral_comp_add_inv_smul (fun θ ↦ Real.exp (-Φ θ) * π θ) θ₀ hr, ← mul_assoc,
    ← Real.rpow_natCast, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Pushing `gibbsPosterior (volume.withDensity (ENNReal.ofReal ∘ π)) Φ` forward by
`θ ↦ scale • (θ - θ₀)` (`scale > 0`) yields `volume.withDensity` with density
`rescaledGibbsDensity`. -/
theorem map_rescaled_gibbsPosterior_eq_withDensity
    {π Φ : EuclideanSpace ℝ ι → ℝ} (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_meas : AEMeasurable π volume)
    (θ₀ : EuclideanSpace ℝ ι) {scale : ℝ} (hscale : 0 < scale)
    (hL_int : Integrable (fun θ ↦ Real.exp (-Φ θ) * π θ) volume) :
    let ψ₀ := volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))
    (gibbsPosterior ψ₀ Φ).map (fun θ ↦ scale • (θ - θ₀)) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (rescaledGibbsDensity ψ₀ π Φ θ₀ scale u)) := by
  intro ψ₀; rw [gibbsPosterior_eq_volume_withDensity hπ_nn hπ_meas hL_int]
  let A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    { toLinearEquiv :=
        { toFun := (scale • ·), map_add' := smul_add scale, map_smul' := fun r x ↦ smul_comm _ _ x
          invFun := (scale⁻¹ • ·), left_inv := inv_smul_smul₀ hscale.ne'
          right_inv := smul_inv_smul₀ hscale.ne' }
      continuous_toFun := continuous_const_smul scale
      continuous_invFun := continuous_const_smul scale⁻¹ }
  rw [show (fun θ ↦ scale • (θ - θ₀)) = fun θ ↦ -(scale • θ₀) + A θ from
      funext fun θ ↦ by simp [A, sub_eq_neg_add],
    Measure.map_affine_withDensity volume A (-(scale • θ₀))]
  refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
  have hdet : LinearMap.det (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      scale ^ Fintype.card ι := by
    have hA : (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
        scale • (LinearMap.id : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) := by ext x; rfl
    rw [hA, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace]
  have h_jac : |(LinearMap.det (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))⁻¹| =
      scale ^ (-(Fintype.card ι : ℝ)) := by
    rw [hdet, abs_of_pos (inv_pos.mpr (pow_pos hscale _)), ← Real.rpow_natCast,
      ← Real.rpow_neg hscale.le]
  have h_arg : A.symm (u - -(scale • θ₀)) = θ₀ + scale⁻¹ • u := by
    change scale⁻¹ • (u - -(scale • θ₀)) = θ₀ + scale⁻¹ • u
    rw [sub_neg_eq_add, smul_add, inv_smul_smul₀ hscale.ne', add_comm]
  dsimp only
  rw [h_jac, h_arg, ← ENNReal.ofReal_mul (Real.rpow_nonneg hscale.le _),
    rescaledGibbsDensity_apply]; congr 1; ring

/-- Bochner integrability of `ProbabilityTheory.rescaledGibbsDensity` against `volume`. -/
theorem integrable_rescaledGibbsDensity
    {π Φ : EuclideanSpace ℝ ι → ℝ} (θ₀ : EuclideanSpace ℝ ι) {scale : ℝ} (hscale : 0 < scale)
    (hL_int : Integrable (fun θ ↦ Real.exp (-Φ θ) * π θ) volume) :
    let ψ₀ := volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))
    Integrable (rescaledGibbsDensity ψ₀ π Φ θ₀ scale) volume := by
  intro ψ₀
  rw [show rescaledGibbsDensity ψ₀ π Φ θ₀ scale = fun u ↦ scale ^ (-(Fintype.card ι : ℝ)) *
      (gibbsPartition ψ₀ Φ)⁻¹ * (Real.exp (-Φ (θ₀ + scale⁻¹ • u)) * π (θ₀ + scale⁻¹ • u)) from
    funext fun u ↦ by rw [rescaledGibbsDensity_apply, gibbsDensity_apply]; ring]
  exact (integrable_comp_add_inv_smul hL_int θ₀ hscale).const_mul _

/-- Total mass of `ProbabilityTheory.rescaledGibbsDensity` equals `1`. -/
theorem integral_rescaledGibbsDensity_eq_one
    {π Φ : EuclideanSpace ℝ ι → ℝ} (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_meas : AEMeasurable π volume)
    (θ₀ : EuclideanSpace ℝ ι) {scale : ℝ} (hscale : 0 < scale)
    (hZ : 0 < gibbsPartition (volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))) Φ)
    (hL_int : Integrable (fun θ ↦ Real.exp (-Φ θ) * π θ) volume) :
    let ψ₀ := volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))
    ∫ u, rescaledGibbsDensity ψ₀ π Φ θ₀ scale u ∂volume = 1 := by
  intro ψ₀
  have : NeZero ψ₀ := ⟨fun h0 ↦ by
    change 0 < gibbsPartition ψ₀ Φ at hZ
    rw [h0, gibbsPartition_eq_integral, integral_zero_measure] at hZ; exact lt_irrefl 0 hZ⟩
  have : IsProbabilityMeasure (gibbsPosterior ψ₀ Φ) := isProbabilityMeasure_gibbsPosterior <| by
    rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hπ_meas (ae_of_all _ hπ_nn)]
    simpa [smul_eq_mul, mul_comm] using hL_int
  have h_mr := TauCeti.MeasureTheory.measureReal_withDensity_ofReal
    (μ := (volume : Measure (EuclideanSpace ℝ ι))) (s := Set.univ)
    (ae_of_all _ fun u ↦ rescaledGibbsDensity_nonneg ψ₀ hπ_nn θ₀ hscale.le u)
    MeasurableSet.univ.nullMeasurableSet
    (integrable_rescaledGibbsDensity (Φ := Φ) θ₀ hscale hL_int).aemeasurable.restrict
  rw [Measure.restrict_univ] at h_mr
  rw [← h_mr, ← map_rescaled_gibbsPosterior_eq_withDensity hπ_nn hπ_meas θ₀ hscale hL_int,
    Measure.real_def, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    ← Measure.real_def, probReal_univ]

end RescaledGibbsDensity

/-! ### Miller's Laplace approximation theorem (concentration and $L^1$ asymptotic normality) -/

section LaplaceApproximation

section PrivateLaplaceHelpers

private noncomputable def unnormRescaled {ι : Type*} (π D : EuclideanSpace ℝ ι → ℝ)
    (θ₀ : EuclideanSpace ℝ ι) (n : ℕ) (u : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-(n : ℝ) * (D (θ₀ + (√(n : ℝ))⁻¹ • u) - D θ₀)) * π (θ₀ + (√(n : ℝ))⁻¹ • u)

private noncomputable def unnormGauss {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (H : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) : ℝ :=
  c * Real.exp (-⟪u, H.toEuclideanLin u⟫ / 2)

private lemma exists_pos_mul_norm_sq_le_inner {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    ∃ lam > 0, ∀ u : EuclideanSpace ℝ ι, lam * ‖u‖ ^ 2 ≤ ⟪u, H.toEuclideanLin u⟫ := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) H; let q : EuclideanSpace ℝ ι → ℝ := fun u ↦ ⟪u, L u⟫
  have hq_cont : Continuous q := continuous_id.inner L.lipschitzWith.continuous
  obtain ⟨u₀, hu₀_S, hu₀_min⟩ := (isCompact_sphere 0 1).exists_isMinOn
    ⟨EuclideanSpace.single (Classical.arbitrary ι) 1, by simp [PiLp.norm_single]⟩
    hq_cont.continuousOn
  have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
    have hnorm : ‖u₀‖ = 1 := by simpa using hu₀_S
    simp [WithLp.ofLp_injective _ h0] at hnorm
  refine ⟨q u₀, by simpa [q, L, Matrix.toEuclideanCLM_apply,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.mulVecLin_apply,
    star_trivial, dotProduct_comm] using hH.re_dotProduct_pos hu₀_ne, fun u ↦ ?_⟩
  simp only [← Matrix.toEuclideanCLM_apply]
  by_cases hu : u = 0
  · subst hu; simp [q, L]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have h1 : q u₀ ≤ q (‖u‖⁻¹ • u) := hu₀_min (show ‖u‖⁻¹ • u ∈
      Metric.sphere (0 : EuclideanSpace ℝ ι) 1 by simp [norm_smul, inv_mul_cancel₀ hu_pos.ne'])
    have h_le : q u₀ ≤ (‖u‖ ^ 2)⁻¹ * q u := by
      simpa only [q, map_smul, inner_smul_left, inner_smul_right, conj_trivial,
        show ‖u‖⁻¹ * (‖u‖⁻¹ * q u) = (‖u‖ ^ 2)⁻¹ * q u by field_simp [hu_pos.ne']] using h1
    exact (mul_le_mul_of_nonneg_right h_le (sq_nonneg _)).trans_eq
      (by dsimp only [q, L]; field_simp [pow_ne_zero 2 hu_pos.ne'])

private lemma integrable_exp_neg_mul_norm_sq {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : EuclideanSpace ℝ ι ↦ Real.exp (-a * ‖u‖ ^ 2)) volume := by
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)
  have h_ic : Integrable (fun x : EuclideanSpace ℝ ι ↦ c * Real.exp (-‖x‖ ^ 2 / 2)) volume :=
    TauCeti.MeasureTheory.integrable_of_eq_withDensity stdGaussian_eq_withDensity (by fun_prop)
      (ae_of_all _ fun _ ↦ by positivity)
  have h_ih : Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-‖x‖ ^ 2 / 2)) volume :=
    (h_ic.const_mul c⁻¹).congr
      (ae_of_all _ fun x ↦ by simp [inv_mul_cancel_left₀ (by positivity : c ≠ 0)])
  refine (h_ih.comp_smul (Real.sqrt_pos.mpr (by positivity) : 0 < √(2 * a)).ne').congr
    (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]; congr 1; ring

private lemma tendsto_sqrt_nat_pow_mul_exp_neg {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (√(n : ℝ)) ^ d * Real.exp (-(n : ℝ) * c)) atTop (𝓝 0) := by
  have h_norm : ∀ᶠ n : ℕ in atTop, 0 ≤ (√(n : ℝ)) ^ d * Real.exp (-(n : ℝ) * c) ∧
      (√(n : ℝ)) ^ d * Real.exp (-(n : ℝ) * c) ≤
        c ^ (-(d : ℝ)) * (((n : ℝ) * c) ^ d * Real.exp (-((n : ℝ) * c))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt_le : √(n : ℝ) ≤ (n : ℝ) := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    refine ⟨by positivity, (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le d) (Real.exp_nonneg _)).trans_eq ?_⟩
    rw [mul_pow, Real.rpow_neg hc.le, Real.rpow_natCast]; field_simp [pow_ne_zero d hc.ne']
  exact squeeze_zero' (h_norm.mono fun _ h ↦ h.1) (h_norm.mono fun _ h ↦ h.2) <| by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hc)).const_mul (c ^ (-(d : ℝ)))

private lemma aemeasurable_exp_neg_mul_of_restrict {ι : Type*} [Fintype ι]
    {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : MeasurableSet Θ)
    {π D : EuclideanSpace ℝ ι → ℝ} (hπ_supp : ∀ θ ∉ Θ, π θ = 0)
    (hπ_meas : AEStronglyMeasurable π volume)
    (hD_meas : AEStronglyMeasurable D (volume.restrict Θ)) (n : ℕ) (θ₀ : EuclideanSpace ℝ ι) :
    AEStronglyMeasurable (fun θ ↦ Real.exp (-(n : ℝ) * (D θ - D θ₀)) * π θ) volume := by
  have hc : AEStronglyMeasurable (fun _ : EuclideanSpace ℝ ι ↦ D θ₀) (volume.restrict Θ) :=
    aestronglyMeasurable_const
  rw [show (fun θ ↦ Real.exp (-(n : ℝ) * (D θ - D θ₀)) * π θ) =
      Θ.indicator (fun θ ↦ Real.exp (-(n : ℝ) * (D θ - D θ₀)) * π θ) from
    funext fun θ ↦ by by_cases hθ : θ ∈ Θ <;> simp [hθ, hπ_supp]]
  exact (aestronglyMeasurable_indicator_iff hΘ).mpr ((Real.continuous_exp.comp_aestronglyMeasurable
    ((hD_meas.sub hc).const_mul (-(n : ℝ)))).mul hπ_meas.restrict)

private lemma neZero_withDensity_of_continuousAt_pos {ι : Type*} [Fintype ι]
    {π : EuclideanSpace ℝ ι → ℝ} (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_int : Integrable π volume)
    {θStar : EuclideanSpace ℝ ι} (hπ_cont : ContinuousAt π θStar) (hπ_pos : 0 < π θStar) :
    NeZero (volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))) := ⟨fun h0 ↦ by
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.mem_nhds_iff.mp
    (hπ_cont.eventually (Ioi_mem_nhds (by linarith : π θStar / 2 < π θStar)))
  have h_v : 0 < volume.real (Metric.ball θStar ρ) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume θStar hρ).ne' measure_ball_lt_top.ne
  have h2 := setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
    hπ_int.integrableOn Metric.isOpen_ball.measurableSet fun θ hθ ↦ (hρ_ball hθ).le
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h2
  have h_nz := (lt_of_lt_of_le (by positivity) h2).trans_le
    (setIntegral_le_integral hπ_int (ae_of_all _ hπ_nn))
  have h_mr0 := TauCeti.MeasureTheory.measureReal_withDensity_ofReal
    (μ := (volume : Measure (EuclideanSpace ℝ ι))) (s := Set.univ)
    (ae_of_all _ hπ_nn) MeasurableSet.univ.nullMeasurableSet hπ_int.aemeasurable.restrict
  rw [Measure.restrict_univ, h0] at h_mr0
  simp only [Measure.real, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero] at h_mr0
  linarith⟩

private lemma eventual_coercive_and_op_bound_of_posDef {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {H_n : ℕ → Matrix ι ι ℝ} {HStar : Matrix ι ι ℝ}
    (h_H_lim : Tendsto H_n atTop (𝓝 HStar)) (h_H_posDef : HStar.PosDef) :
    ∃ lam > 0, (∀ᶠ n in atTop, ∀ u : EuclideanSpace ℝ ι,
        (lam / 2) * ‖u‖ ^ 2 ≤ ⟪u, (H_n n).toEuclideanLin u⟫) ∧
      (∀ᶠ n in atTop, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H_n n)‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) HStar‖ + 1) := by
  obtain ⟨lam, hlam_pos, hlam_le⟩ := exists_pos_mul_norm_sq_le_inner h_H_posDef
  let toCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ)
  have hH_clm : Tendsto (fun n ↦ toCLM (H_n n)) atTop (𝓝 (toCLM HStar)) :=
    Matrix.continuous_toEuclideanCLM.continuousAt.tendsto.comp h_H_lim
  have hH_op : Tendsto (fun n ↦ ‖toCLM (H_n n - HStar)‖) atTop (𝓝 0) :=
    by simpa [toCLM, map_sub] using (hH_clm.sub_const (toCLM HStar)).norm
  refine ⟨lam, hlam_pos, ?_, ?_⟩
  · filter_upwards [hH_op.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < lam / 2))]
      with n hn u
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hn
    have h_diff : |⟪u, (H_n n).toEuclideanLin u⟫ - ⟪u, HStar.toEuclideanLin u⟫| ≤
        (lam / 2) * ‖u‖ ^ 2 := by
      rw [show ⟪u, (H_n n).toEuclideanLin u⟫ - ⟪u, HStar.toEuclideanLin u⟫ =
          ⟪u, toCLM (H_n n - HStar) u⟫ by
        rw [← inner_sub_right, Matrix.toEuclideanCLM_apply, map_sub, LinearMap.sub_apply]]
      exact (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left
        ((toCLM (H_n n - HStar)).le_opNorm u) (norm_nonneg _)).trans <|
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
          (norm_nonneg _)).trans_eq (by ring)
    linarith [hlam_le u, (abs_le.mp h_diff).1]
  · filter_upwards [hH_clm.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
    have h1 := norm_add_le (toCLM HStar) (toCLM (H_n n) - toCLM HStar)
    rw [add_sub_cancel] at h1; rw [dist_eq_norm] at hn; linarith

private lemma integrable_exp_neg_mul_diff {ι : Type*} [Fintype ι]
    {π D : EuclideanSpace ℝ ι → ℝ} {n : ℕ} {θ₀ : EuclideanSpace ℝ ι}
    (h_int : Integrable (fun θ ↦ Real.exp (-(n : ℝ) * D θ) * π θ) volume) :
    Integrable (fun θ ↦ Real.exp (-(n : ℝ) * (D θ - D θ₀)) * π θ) volume := by
  rw [show (fun θ ↦ Real.exp (-(n : ℝ) * (D θ - D θ₀)) * π θ) = fun θ ↦ Real.exp ((n : ℝ) *
      D θ₀) * (Real.exp (-(n : ℝ) * D θ) * π θ) from funext fun θ ↦ by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]
  exact h_int.const_mul _

private lemma gibbsPosterior_sub_const_eq {ι : Type*} (ψ₀ : Measure (EuclideanSpace ℝ ι))
    (D : EuclideanSpace ℝ ι → ℝ) (θ₀ : EuclideanSpace ℝ ι) (c : ℝ) :
    gibbsPosterior ψ₀ (fun θ ↦ c * D θ) = gibbsPosterior ψ₀ (fun θ ↦ c * (D θ - D θ₀)) := by
  simp only [gibbsPosterior_def, show (fun θ ↦ c * (D θ - D θ₀)) = fun θ ↦ c * D θ + -(c * D θ₀)
    from funext fun θ ↦ by ring]
  exact (weightedGibbsPosterior_add_const ψ₀ (fun _ ↦ 1) (fun θ ↦ c * D θ) _).symm

private lemma gibbsDensity_sub_const_eq {ι : Type*} (ψ₀ : Measure (EuclideanSpace ℝ ι))
    (D : EuclideanSpace ℝ ι → ℝ) (θ₀ : EuclideanSpace ℝ ι) (c : ℝ) :
    gibbsDensity ψ₀ (fun θ ↦ c * D θ) = gibbsDensity ψ₀ (fun θ ↦ c * (D θ - D θ₀)) := by
  simp only [gibbsDensity_def, show (fun θ ↦ c * (D θ - D θ₀)) = fun θ ↦ c * D θ + -(c * D θ₀)
    from funext fun θ ↦ by ring]
  exact (weightedGibbsDensity_add_const ψ₀ (fun _ ↦ 1) (fun θ ↦ c * D θ) _).symm

private lemma gibbsPartition_shift_eq {ι : Type*} [Fintype ι]
    {π : EuclideanSpace ℝ ι → ℝ} (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_meas : AEMeasurable π volume)
    (D : EuclideanSpace ℝ ι → ℝ) (θ₀ : EuclideanSpace ℝ ι) {n : ℕ} (hn : 0 < √(n : ℝ)) :
    let ψ₀ := volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))
    gibbsPartition ψ₀ (fun θ ↦ (n : ℝ) * (D θ - D θ₀)) =
      (√(n : ℝ)) ^ (-(Fintype.card ι : ℝ)) * ∫ u, unnormRescaled π D θ₀ n u ∂volume := by
  intro ψ₀; rw [gibbsPartition_eq_rpow_integral_rescaled hπ_nn hπ_meas θ₀ hn]
  congr 1; exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [unnormRescaled, neg_mul])

private lemma integrable_exp_neg_mul_shifted {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : MeasurableSet Θ)
    {π : EuclideanSpace ℝ ι → ℝ} (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_supp : ∀ θ ∉ Θ, π θ = 0)
    (hπ_int : Integrable π volume) {D_n : ℕ → EuclideanSpace ℝ ι → ℝ}
    (hD_meas : ∀ n, AEStronglyMeasurable (D_n n) (volume.restrict Θ))
    {θ_n : ℕ → EuclideanSpace ℝ ι} {H_n : ℕ → Matrix ι ι ℝ} {HStar : Matrix ι ι ℝ}
    {r C : ℝ} (hr_pos : 0 < r) (hC_nn : 0 ≤ C)
    (h_tay : ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Metric.ball (θ_n n) r,
      |D_n n θ - D_n n (θ_n n) -
        (1 / 2 : ℝ) * ⟪θ - θ_n n, (H_n n).toEuclideanLin (θ - θ_n n)⟫| ≤ C * ‖θ - θ_n n‖ ^ 3)
    (hH_ev_op : ∀ᶠ n : ℕ in atTop, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H_n n)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) HStar‖ + 1)
    {c_r : ℝ} (h_sep_r : ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Θ, r ≤ ‖θ - θ_n n‖ →
      D_n n (θ_n n) + c_r ≤ D_n n θ) :
    ∀ᶠ n : ℕ in atTop, Integrable (fun θ ↦ Real.exp (-(n : ℝ) * D_n n θ) * π θ) volume := by
  filter_upwards [h_tay, hH_ev_op, h_sep_r] with n hn_tay hn_op hn_sep
  let M₀ : ℝ :=
    (1 / 2 : ℝ) * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) HStar‖ + 1) * r ^ 2 + C * r ^ 3 + |c_r|
  have h_int_shift : Integrable
      (fun θ ↦ Real.exp (-(n : ℝ) * (D_n n θ - D_n n (θ_n n))) * π θ) volume := by
    refine (hπ_int.const_mul (Real.exp ((n : ℝ) * M₀))).mono'
      (aemeasurable_exp_neg_mul_of_restrict hΘ hπ_supp hπ_int.aestronglyMeasurable
        (hD_meas n) n (θ_n n)) (ae_of_all _ fun θ ↦ ?_)
    by_cases hθ_Θ : θ ∈ Θ
    · have h_low : -M₀ ≤ D_n n θ - D_n n (θ_n n) := by
        by_cases h_ball : θ ∈ Metric.ball (θ_n n) r
        · have hnr : ‖θ - θ_n n‖ ≤ r := (Metric.mem_ball.mp h_ball).le
          have h_cs : |⟪θ - θ_n n, (H_n n).toEuclideanLin (θ - θ_n n)⟫| ≤
              (‖Matrix.toEuclideanCLM (𝕜 := ℝ) HStar‖ + 1) * r ^ 2 :=
            (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left
              ((Matrix.toEuclideanCLM (𝕜 := ℝ) (H_n n)).le_opNorm _) (norm_nonneg _)).trans <|
              (mul_le_mul hnr (mul_le_mul hn_op hnr (norm_nonneg _) (by positivity))
                (by positivity) hr_pos.le).trans_eq (by ring)
          have h_quad : |(1 / 2 : ℝ) * ⟪θ - θ_n n, (H_n n).toEuclideanLin (θ - θ_n n)⟫| ≤
              (1 / 2 : ℝ) * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) HStar‖ + 1) * r ^ 2 := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
            exact (mul_le_mul_of_nonneg_left h_cs (by positivity)).trans_eq (by ring)
          have h_cub := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnr 3) hC_nn
          have := abs_nonneg c_r; dsimp only [M₀]
          linarith [(abs_le.mp (hn_tay θ h_ball)).1, (abs_le.mp h_quad).1]
        · have h_out : r ≤ ‖θ - θ_n n‖ := by rwa [Metric.mem_ball, dist_eq_norm, not_lt] at h_ball
          have : 0 ≤ (1 / 2 : ℝ) * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) HStar‖ + 1) * r ^ 2 +
              C * r ^ 3 := by positivity
          have := neg_abs_le c_r; dsimp only [M₀]; linarith [hn_sep θ hθ_Θ h_out]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hπ_nn θ))]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr <|
        (mul_le_mul_of_nonpos_left h_low (neg_nonpos.mpr (Nat.cast_nonneg n))).trans_eq (by ring))
        (hπ_nn θ)
    · simp [hπ_supp θ hθ_Θ]
  rw [show (fun θ ↦ Real.exp (-(n : ℝ) * D_n n θ) * π θ) = fun θ ↦ Real.exp (-(n : ℝ) *
      D_n n (θ_n n)) * (Real.exp (-(n : ℝ) * (D_n n θ - D_n n (θ_n n))) * π θ) from funext
    fun θ ↦ by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]
  exact h_int_shift.const_mul _

private lemma gaussian_limit_density_ident {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π : EuclideanSpace ℝ ι → ℝ} {θStar : EuclideanSpace ℝ ι} (hπ_pos : 0 < π θStar)
    {HStar : Matrix ι ι ℝ} (h_H_posDef : HStar.PosDef) :
    Integrable (unnormGauss (π θStar) HStar) volume ∧
      0 < ∫ u, unnormGauss (π θStar) HStar u ∂volume ∧
      ∀ u, unnormGauss (π θStar) HStar u / (∫ v, unnormGauss (π θStar) HStar v ∂volume) =
        TauCeti.Probability.multivariateGaussianPDFReal 0 HStar⁻¹ u := by
  let pdf := TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι) HStar⁻¹
  have hH_inv := h_H_posDef.inv
  have h_g_int : Integrable pdf volume := by
    have hlaw := TauCeti.Probability.multivariateGaussian_eq_withDensity hH_inv 0
    rw [TauCeti.Probability.multivariateGaussianPDF_def] at hlaw
    exact TauCeti.MeasureTheory.integrable_of_eq_withDensity hlaw
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 HStar⁻¹).aemeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 HStar⁻¹))
  have h_g_one : ∫ u, pdf u ∂volume = 1 := by
    have hm := TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (μ := (volume : Measure (EuclideanSpace ℝ ι))) (s := Set.univ)
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 HStar⁻¹))
      MeasurableSet.univ.nullMeasurableSet h_g_int.aemeasurable.restrict
    rw [Measure.restrict_univ] at hm
    rw [← hm, (TauCeti.Probability.multivariateGaussianPDF_def 0 HStar⁻¹).symm,
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity hH_inv 0, probReal_univ]
  let K : ℝ := (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * HStar.det ^ (-(1 : ℝ) / 2)
  have hK_pos : 0 < K := by have := h_H_posDef.det_pos; positivity
  have h_g_eq : ∀ u, unnormGauss (π θStar) HStar u = (π θStar * K) * pdf u := fun u ↦ by
    rw [unnormGauss]; dsimp only [pdf]
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.inv_rpow h_H_posDef.det_pos.le,
      ← Real.rpow_neg h_H_posDef.det_pos.le,
      Matrix.nonsing_inv_nonsing_inv HStar h_H_posDef.det_pos.ne'.isUnit, sub_zero]
    have h_cancel : K * (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        HStar.det ^ (-(-(1 : ℝ) / 2)) = 1 := by
      dsimp [K]
      rw [show (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * HStar.det ^ (-(1 : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * HStar.det ^ (-(-(1 : ℝ) / 2)) =
          ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
            (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)) *
          (HStar.det ^ (-(1 : ℝ) / 2) * HStar.det ^ (-(-(1 : ℝ) / 2))) by ring,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi),
        ← Real.rpow_add h_H_posDef.det_pos,
        show (Fintype.card ι : ℝ) / 2 + -(Fintype.card ι : ℝ) / 2 = 0 by ring,
        show -(1 : ℝ) / 2 + -(-(1 : ℝ) / 2) = 0 by ring, Real.rpow_zero, Real.rpow_zero, mul_one]
    calc π θStar * Real.exp (-⟪u, HStar.toEuclideanLin u⟫ / 2)
        = π θStar * (K * (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
            HStar.det ^ (-(-(1 : ℝ) / 2))) * Real.exp (-⟪u, HStar.toEuclideanLin u⟫ / 2) := by
          rw [h_cancel, mul_one]
      _ = (π θStar * K) * ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
            HStar.det ^ (-(-(1 : ℝ) / 2)) * Real.exp (-⟪u, HStar.toEuclideanLin u⟫ / 2)) := by ring
  rw [show unnormGauss (π θStar) HStar = fun u ↦ (π θStar * K) * pdf u from funext h_g_eq]
  refine ⟨h_g_int.const_mul _, ?_, fun u ↦ ?_⟩ <;>
    simp [pdf, integral_const_mul, h_g_one, mul_pos hπ_pos hK_pos,
      mul_div_cancel_left₀ _ (mul_pos hπ_pos hK_pos).ne']

private lemma laplace_core_rescaled_limit
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : MeasurableSet Θ)
    {π : EuclideanSpace ℝ ι → ℝ} (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_supp : ∀ θ ∉ Θ, π θ = 0)
    (hπ_int : Integrable π volume) {θStar : EuclideanSpace ℝ ι}
    (hπ_cont : ContinuousAt π θStar) (hπ_pos : 0 < π θStar)
    {D_n : ℕ → EuclideanSpace ℝ ι → ℝ}
    (hD_meas : ∀ n, AEStronglyMeasurable (D_n n) (volume.restrict Θ))
    {θ_n : ℕ → EuclideanSpace ℝ ι} (h_θ : Tendsto θ_n atTop (𝓝 θStar))
    {H_n : ℕ → Matrix ι ι ℝ} {HStar : Matrix ι ι ℝ}
    (h_taylor : ∃ r > 0, ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Metric.ball (θ_n n) r,
      |D_n n θ - D_n n (θ_n n) -
        (1 / 2 : ℝ) * ⟪θ - θ_n n, (H_n n).toEuclideanLin (θ - θ_n n)⟫| ≤ C * ‖θ - θ_n n‖ ^ 3)
    (h_H_lim : Tendsto H_n atTop (𝓝 HStar)) (h_H_posDef : HStar.PosDef)
    (h_sep : ∀ δ > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Θ, δ ≤ ‖θ - θ_n n‖ →
      D_n n (θ_n n) + c ≤ D_n n θ) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun θ ↦ Real.exp (-(n : ℝ) * D_n n θ) * π θ) volume) ∧
    (∀ᶠ n : ℕ in atTop, Integrable (unnormRescaled π (D_n n) (θ_n n) n) volume) ∧
    (Integrable (unnormGauss (π θStar) HStar) volume) ∧
    Tendsto (fun n : ℕ ↦ ∫ u, unnormRescaled π (D_n n) (θ_n n) n u ∂volume) atTop
      (𝓝 (∫ u, unnormGauss (π θStar) HStar u ∂volume)) ∧
    Tendsto (fun n : ℕ ↦
      ∫ u, |unnormRescaled π (D_n n) (θ_n n) n u - unnormGauss (π θStar) HStar u| ∂volume)
      atTop (𝓝 0) := by
  obtain ⟨r, hr_pos, C, hC_nn, h_tay⟩ := h_taylor
  obtain ⟨lam, hlam_pos, hH_ev_coerc, hH_ev_op⟩ :=
    eventual_coercive_and_op_bound_of_posDef h_H_lim h_H_posDef
  obtain ⟨ρ, hρ_pos, hρ⟩ :=
    Metric.mem_nhds_iff.mp (hπ_cont.eventually (Metric.ball_mem_nhds (π θStar) zero_lt_one))
  let r₂ : ℝ := ρ / 2; let r₀ : ℝ := min (min r r₂) (lam / (8 * max C 1))
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hr_pos (by positivity)) (div_pos hlam_pos (by positivity))
  have hr₀_le_r : r₀ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hC_r₀ : C * r₀ ≤ lam / 8 := by
    have hm : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    exact (mul_le_mul (le_max_left C 1) (min_le_right _ _) hr₀_pos.le hm.le).trans_eq
      (by field_simp [hm.ne'])
  have hπ_r₂ : ∀ θ ∈ Metric.ball θStar (2 * r₂), π θ ≤ π θStar + 1 := fun θ hθ ↦ by
    have hb : |π θ - π θStar| < 1 := by
      simpa [Real.dist_eq] using hρ (Metric.mem_ball.mpr (by
        rw [Metric.mem_ball] at hθ; dsimp [r₂] at hθ; linarith))
    linarith [(abs_lt.mp hb).2]
  obtain ⟨c_sep, hc_sep_pos, h_sep_r₀⟩ := h_sep r₀ hr₀_pos
  obtain ⟨_, _, h_sep_r⟩ := h_sep r hr_pos
  have h_ev_θ := h_θ.eventually (Metric.ball_mem_nhds θStar hr₀_pos)
  have h_int_D := integrable_exp_neg_mul_shifted hΘ hπ_nn hπ_supp hπ_int hD_meas hr_pos hC_nn
    h_tay hH_ev_op h_sep_r
  let g : ℕ → EuclideanSpace ℝ ι → ℝ := fun n ↦ unnormRescaled π (D_n n) (θ_n n) n
  let gStar : EuclideanSpace ℝ ι → ℝ := unnormGauss (π θStar) HStar
  have h_int_gn : ∀ᶠ n : ℕ in atTop, Integrable (g n) volume := by
    filter_upwards [eventually_ge_atTop 1, h_int_D] with n _ hn_int
    exact integrable_comp_add_inv_smul (integrable_exp_neg_mul_diff hn_int) (θ_n n)
      (Real.sqrt_pos.mpr (by positivity))
  have hg_star_int := (gaussian_limit_density_ident hπ_pos h_H_posDef).1
  let S₁ : ℕ → Set (EuclideanSpace ℝ ι) := fun n ↦ {u | ‖u‖ < √(n : ℝ) * r₀}
  let g₁ : ℕ → EuclideanSpace ℝ ι → ℝ := fun n ↦ (S₁ n).indicator (g n)
  let g₂ : ℕ → EuclideanSpace ℝ ι → ℝ := fun n ↦ (S₁ n)ᶜ.indicator (g n)
  have hS₁_meas : ∀ n, MeasurableSet (S₁ n) :=
    fun _ ↦ measurableSet_lt measurable_norm measurable_const
  let env : EuclideanSpace ℝ ι → ℝ := fun u ↦ (π θStar + 1) * Real.exp (-(lam / 8) * ‖u‖ ^ 2)
  have h_g₁_dom : ∀ᶠ n : ℕ in atTop, ∀ u, ‖g₁ n u‖ ≤ env u := by
    filter_upwards [eventually_ge_atTop 1, h_tay, hH_ev_coerc, h_ev_θ]
      with n _ hn_tay hn_coerc hn_θ u
    have hn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    by_cases hu : u ∈ S₁ n
    · simp only [g₁, g, Set.indicator_of_mem hu, unnormRescaled,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hπ_nn _))]
      let θ : EuclideanSpace ℝ ι := θ_n n + (√(n : ℝ))⁻¹ • u
      have hθ_ball : ‖θ - θ_n n‖ < r₀ := by
        rw [show θ - θ_n n = (√(n : ℝ))⁻¹ • u from add_sub_cancel_left _ _, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        exact (inv_mul_lt_iff₀ hn_pos).mpr hu
      have hθ_2r₂ : θ ∈ Metric.ball θStar (2 * r₂) := Metric.mem_ball.mpr <|
        (dist_triangle θ (θ_n n) θStar).trans_lt <| (add_lt_add (by
          simpa [dist_eq_norm] using hθ_ball) hn_θ).trans_le (by
            have : r₀ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _); linarith)
      have h_cub : C * ‖θ - θ_n n‖ ^ 3 ≤ (lam / 8) * ‖θ - θ_n n‖ ^ 2 := by
        rw [show C * ‖θ - θ_n n‖ ^ 3 = (C * ‖θ - θ_n n‖) * ‖θ - θ_n n‖ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hθ_ball.le hC_nn).trans hC_r₀)
          (sq_nonneg _)
      have h_diff_low : (lam / 8) * ‖θ - θ_n n‖ ^ 2 ≤ D_n n θ - D_n n (θ_n n) := by
        have h_t := hn_tay θ (Metric.mem_ball.mpr (by
          rw [dist_eq_norm]; exact hθ_ball.trans_le hr₀_le_r))
        have h_c := hn_coerc (θ - θ_n n); linarith [(abs_le.mp h_t).1]
      have h_n_sq : (n : ℝ) * ‖θ - θ_n n‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [show θ - θ_n n = (√(n : ℝ))⁻¹ • u from add_sub_cancel_left _ _, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow, inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg n)]; field_simp [show (n : ℝ) ≠ 0 by positivity]
      have h_exp_le : Real.exp (-(n : ℝ) * (D_n n θ - D_n n (θ_n n))) ≤
          Real.exp (-(lam / 8) * ‖u‖ ^ 2) := Real.exp_le_exp.mpr <| by
        have h1 := mul_le_mul_of_nonneg_left h_diff_low (Nat.cast_nonneg n)
        rw [← mul_assoc, mul_comm (n : ℝ) (lam / 8), mul_assoc, h_n_sq] at h1; linarith
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul (hπ_r₂ θ hθ_2r₂) h_exp_le (Real.exp_nonneg _) (by positivity)
    · simp only [g₁, Set.indicator_of_notMem hu, norm_zero, env]; positivity
  have h_g₁_pt : ∀ u, Tendsto (fun n ↦ g₁ n u) atTop (𝓝 (gStar u)) := fun u ↦ by
    have h_sqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm
    have h_ev_mem : ∀ᶠ n : ℕ in atTop, u ∈ S₁ n :=
      (h_sqrt.atTop_mul_const hr₀_pos).eventually_gt_atTop ‖u‖
    have h_sqrt_inv := tendsto_inv_atTop_zero.comp h_sqrt
    have h_quad : Tendsto (fun n ↦ ⟪u, (H_n n).toEuclideanLin u⟫) atTop
        (𝓝 ⟪u, HStar.toEuclideanLin u⟫) := by
      have h1 := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) u).continuous.continuousAt
        |>.tendsto.comp (Matrix.continuous_toEuclideanCLM.continuousAt.tendsto.comp h_H_lim)
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
        Matrix.toEuclideanCLM_apply] using tendsto_const_nhds.inner h1
    have h_diff_tend : Tendsto (fun n : ℕ ↦
        (n : ℝ) * (D_n n (θ_n n + (√(n : ℝ))⁻¹ • u) - D_n n (θ_n n)) -
          (1 / 2 : ℝ) * ⟪u, (H_n n).toEuclideanLin u⟫) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using (h_sqrt_inv.const_mul C).mul_const (‖u‖ ^ 3))
      filter_upwards [eventually_ge_atTop 1, h_tay, h_ev_mem] with n _ hn_tay hu_S₁
      have hn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have h_t := hn_tay (θ_n n + (√(n : ℝ))⁻¹ • u) <| Metric.mem_ball.mpr <| by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        exact ((inv_mul_lt_iff₀ hn_pos).mpr hu_S₁).trans_le hr₀_le_r
      rw [add_sub_cancel_left] at h_t
      have h_n : (n : ℝ) * (√(n : ℝ))⁻¹ ^ 2 = 1 := by
        rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; exact mul_inv_cancel₀ (by positivity)
      have h_sq : (n : ℝ) * (√(n : ℝ))⁻¹ ^ 3 = (√(n : ℝ))⁻¹ := by
        rw [show (√(n : ℝ))⁻¹ ^ 3 = (√(n : ℝ))⁻¹ ^ 2 * (√(n : ℝ))⁻¹ by ring, ← mul_assoc, h_n,
          one_mul]
      have h_lin : (n : ℝ) * ((1 / 2 : ℝ) * ⟪(√(n : ℝ))⁻¹ • u,
          (H_n n).toEuclideanLin ((√(n : ℝ))⁻¹ • u)⟫) =
          (1 / 2 : ℝ) * ⟪u, (H_n n).toEuclideanLin u⟫ := by
        simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        rw [show (n : ℝ) * ((1 / 2 : ℝ) * ((√(n : ℝ))⁻¹ * ((√(n : ℝ))⁻¹ *
            ⟪u, (H_n n).toEuclideanLin u⟫))) = (1 / 2 : ℝ) *
            ((n : ℝ) * (√(n : ℝ))⁻¹ ^ 2) * ⟪u, (H_n n).toEuclideanLin u⟫ by ring, h_n, mul_one]
      have h_cub_eq : (n : ℝ) * (C * ‖(√(n : ℝ))⁻¹ • u‖ ^ 3) = C * (√(n : ℝ))⁻¹ * ‖u‖ ^ 3 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow,
          show (n : ℝ) * (C * ((√(n : ℝ))⁻¹ ^ 3 * ‖u‖ ^ 3)) =
            C * ((n : ℝ) * (√(n : ℝ))⁻¹ ^ 3) * ‖u‖ ^ 3 by ring, h_sq]
      rw [Real.norm_eq_abs, ← h_lin, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      exact (mul_le_mul_of_nonneg_left h_t (Nat.cast_nonneg n)).trans_eq h_cub_eq
    have h_tend_exp : Tendsto (fun n : ℕ ↦
        Real.exp (-(n : ℝ) * (D_n n (θ_n n + (√(n : ℝ))⁻¹ • u) - D_n n (θ_n n))))
        atTop (𝓝 (Real.exp (-⟪u, HStar.toEuclideanLin u⟫ / 2))) :=
      Real.continuous_exp.continuousAt.tendsto.comp <| by
        simpa [neg_mul, div_eq_inv_mul] using (h_diff_tend.add (h_quad.const_mul (1 / 2 : ℝ))).neg
    have h_gn_pt : Tendsto (fun n ↦ g n u) atTop (𝓝 (gStar u)) := by
      simpa [g, gStar, unnormRescaled, unnormGauss, mul_comm] using h_tend_exp.mul
        (hπ_cont.tendsto.comp (by simpa using h_θ.add (h_sqrt_inv.smul_const u)))
    exact h_gn_pt.congr' (h_ev_mem.mono fun n hn ↦ by simp [g₁, Set.indicator_of_mem hn])
  have hg₁_int : ∀ᶠ n : ℕ in atTop, Integrable (g₁ n) volume :=
    h_int_gn.mono fun n hn ↦ hn.indicator (hS₁_meas n)
  have hg₁_tend : Tendsto (fun n ↦ ∫ u, g₁ n u ∂volume) atTop (𝓝 (∫ u, gStar u ∂volume)) :=
    tendsto_integral_filter_of_dominated_convergence env
      (hg₁_int.mono fun n hn ↦ hn.aestronglyMeasurable) (h_g₁_dom.mono fun _ h ↦ ae_of_all _ h)
      ((integrable_exp_neg_mul_norm_sq (by positivity : 0 < lam / 8)).const_mul _)
      (ae_of_all _ h_g₁_pt)
  have h_g₁_scheffe : Tendsto (fun n ↦ ∫ u, |g₁ n u - gStar u| ∂volume) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hg₁_int
    exact (tendsto_add_atTop_iff_nat N).mp <| by
      simpa only [Real.norm_eq_abs] using
        MeasureTheory.tendsto_integral_norm_sub_of_tendsto_integral
          (fun m ↦ hN (m + N) (Nat.le_add_left N m)) hg_star_int (fun _ ↦ ae_of_all _ fun u ↦
            Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (hπ_nn _)) u)
          (ae_of_all _ fun u ↦ (h_g₁_pt u).comp (tendsto_add_atTop_nat N))
          (hg₁_tend.comp (tendsto_add_atTop_nat N))
  have h_g₂_tend : Tendsto (fun n ↦ ∫ u, g₂ n u ∂volume) atTop (𝓝 0) := by
    have h_ev : ∀ᶠ n : ℕ in atTop, 0 ≤ ∫ u, g₂ n u ∂volume ∧ ∫ u, g₂ n u ∂volume ≤
        ((√(n : ℝ)) ^ Fintype.card ι * Real.exp (-(n : ℝ) * c_sep)) * ∫ θ, π θ ∂volume := by
      filter_upwards [eventually_ge_atTop 1, h_int_gn, h_sep_r₀] with n _ hn_int hn_sep
      have hn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have h_g₂_le : ∀ u, g₂ n u ≤
          Real.exp (-(n : ℝ) * c_sep) * π (θ_n n + (√(n : ℝ))⁻¹ • u) := fun u ↦ by
        by_cases hu : u ∈ (S₁ n)ᶜ
        · simp only [g₂, g, Set.indicator_of_mem hu, unnormRescaled]
          by_cases hθ : θ_n n + (√(n : ℝ))⁻¹ • u ∈ Θ
          · have h_dist : r₀ ≤ ‖(θ_n n + (√(n : ℝ))⁻¹ • u) - θ_n n‖ := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
              exact (le_inv_mul_iff₀ hn_pos).mpr (not_lt.mp hu)
            have h_sep_u := hn_sep (θ_n n + (√(n : ℝ))⁻¹ • u) hθ h_dist
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg n))))
              (hπ_nn _)
          · simp [hπ_supp _ hθ]
        · simp only [g₂, Set.indicator_of_notMem hu]; exact mul_nonneg (Real.exp_nonneg _) (hπ_nn _)
      have h_mono := integral_mono (hn_int.indicator (hS₁_meas n).compl)
        ((integrable_comp_add_inv_smul hπ_int (θ_n n) hn_pos).const_mul _) h_g₂_le
      rw [integral_const_mul, integral_comp_add_inv_smul π (θ_n n) hn_pos] at h_mono
      exact ⟨integral_nonneg fun u ↦ Set.indicator_nonneg (fun _ _ ↦
        mul_nonneg (Real.exp_nonneg _) (hπ_nn _)) u, h_mono.trans_eq (by ring)⟩
    exact squeeze_zero' (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2) <| by
      simpa using (tendsto_sqrt_nat_pow_mul_exp_neg (d := Fintype.card ι) hc_sep_pos).mul_const _
  have h_split : ∀ᶠ n : ℕ in atTop, ∫ u, g n u ∂volume =
      ∫ u, g₁ n u ∂volume + ∫ u, g₂ n u ∂volume := by
    filter_upwards [hg₁_int, h_int_gn] with n hn₁ hn_tot
    rw [← integral_add hn₁ (hn_tot.indicator (hS₁_meas n).compl)]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by by_cases h : u ∈ S₁ n <;> simp [g₁, h])
  have h_gn_tend := Filter.Tendsto.congr' (h_split.mono fun _ h ↦ h.symm)
    (by simpa using hg₁_tend.add h_g₂_tend)
  have h_l1_tend : Tendsto (fun n ↦ ∫ u, |g n u - gStar u| ∂volume) atTop (𝓝 0) := by
    have h_ev : ∀ᶠ n : ℕ in atTop, 0 ≤ ∫ u, |g n u - gStar u| ∂volume ∧
        ∫ u, |g n u - gStar u| ∂volume ≤
          ∫ u, |g₁ n u - gStar u| ∂volume + ∫ u, g₂ n u ∂volume := by
      filter_upwards [hg₁_int, h_int_gn] with n hn₁ hn_tot
      have h_abs_int : Integrable (fun u ↦ |g₁ n u - gStar u|) volume := (hn₁.sub hg_star_int).abs
      have hn₂ : Integrable (g₂ n) volume := hn_tot.indicator (hS₁_meas n).compl
      refine ⟨integral_nonneg fun _ ↦ abs_nonneg _, ?_⟩
      rw [← integral_add h_abs_int hn₂]
      refine integral_mono (hn_tot.sub hg_star_int).abs (h_abs_int.add hn₂) fun u ↦ ?_
      have hg₂_nn : 0 ≤ g₂ n u :=
        Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (hπ_nn _)) u
      rw [show g n u - gStar u = (g₁ n u - gStar u) + g₂ n u by
        by_cases h : u ∈ S₁ n <;> [simp [g₁, g₂, h]; (simp [g₁, g₂, h]; ring)]]
      linarith [abs_add_le (g₁ n u - gStar u) (g₂ n u), abs_of_nonneg hg₂_nn]
    exact squeeze_zero' (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)
      (by simpa using h_g₁_scheffe.add h_g₂_tend)
  exact ⟨h_int_D, h_int_gn, hg_star_int, h_gn_tend, h_l1_tend⟩

end PrivateLaplaceHelpers

/-- **Miller's asymptotic Laplace approximation (posterior concentration)**: under a continuous
positive prior density `π` at `θStar`, quadratic local Taylor expansion around `θ_n → θStar` with
positive definite limit Hessian `HStar`, and uniform separation outside neighborhoods of `θ_n`,
the Gibbs posterior concentrates all mass on every ball `Metric.ball θStar ε` as `n → ∞`. -/
theorem tendsto_gibbsPosterior_ball_eq_one
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : MeasurableSet Θ)
    {π : EuclideanSpace ℝ ι → ℝ} (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_supp : ∀ θ ∉ Θ, π θ = 0)
    (hπ_int : Integrable π volume) {θStar : EuclideanSpace ℝ ι}
    (hπ_cont : ContinuousAt π θStar) (hπ_pos : 0 < π θStar)
    {D_n : ℕ → EuclideanSpace ℝ ι → ℝ}
    (hD_meas : ∀ n, AEStronglyMeasurable (D_n n) (volume.restrict Θ))
    {θ_n : ℕ → EuclideanSpace ℝ ι} (h_θ : Tendsto θ_n atTop (𝓝 θStar))
    {H_n : ℕ → Matrix ι ι ℝ} {HStar : Matrix ι ι ℝ}
    (h_taylor : ∃ r > 0, ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Metric.ball (θ_n n) r,
      |D_n n θ - D_n n (θ_n n) -
        (1 / 2 : ℝ) * ⟪θ - θ_n n, (H_n n).toEuclideanLin (θ - θ_n n)⟫| ≤ C * ‖θ - θ_n n‖ ^ 3)
    (h_H_lim : Tendsto H_n atTop (𝓝 HStar)) (h_H_posDef : HStar.PosDef)
    (h_sep : ∀ δ > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Θ, δ ≤ ‖θ - θ_n n‖ →
      D_n n (θ_n n) + c ≤ D_n n θ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (gibbsPosterior (volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ)))
      (fun θ ↦ (n : ℝ) * D_n n θ)).real (Metric.ball θStar ε)) atTop (𝓝 1) := by
  let ψ₀ := volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))
  let Φ : ℕ → EuclideanSpace ℝ ι → ℝ := fun n θ ↦ (n : ℝ) * D_n n θ
  let Φ₀ : ℕ → EuclideanSpace ℝ ι → ℝ := fun n θ ↦ (n : ℝ) * (D_n n θ - D_n n (θ_n n))
  obtain ⟨h_int_D, h_int_gn, _, h_gn_tend, _⟩ := laplace_core_rescaled_limit hΘ hπ_nn hπ_supp
    hπ_int hπ_cont hπ_pos hD_meas h_θ h_taylor h_H_lim h_H_posDef h_sep
  have hg_star_pos := (gaussian_limit_density_ident hπ_pos h_H_posDef).2.1
  obtain ⟨c_eps, hc_eps_pos, h_sep_eps⟩ := h_sep (ε / 2) (by positivity)
  have h_ev_θ := h_θ.eventually (Metric.ball_mem_nhds θStar (by positivity : 0 < ε / 2))
  have h_compl_tend : Tendsto (fun n : ℕ ↦
      (gibbsPosterior ψ₀ (Φ n)).real (Metric.ball θStar ε)ᶜ) atTop (𝓝 0) := by
    have h_ev : ∀ᶠ n : ℕ in atTop, 0 ≤ (gibbsPosterior ψ₀ (Φ n)).real (Metric.ball θStar ε)ᶜ ∧
        (gibbsPosterior ψ₀ (Φ n)).real (Metric.ball θStar ε)ᶜ ≤
          (∫ u, unnormRescaled π (D_n n) (θ_n n) n u ∂volume)⁻¹ *
            ((√(n : ℝ)) ^ Fintype.card ι * Real.exp (-(n : ℝ) * c_eps) * ∫ θ, π θ ∂volume) := by
      filter_upwards [eventually_ge_atTop 1, h_int_D, h_int_gn,
        h_gn_tend.eventually (Ioi_mem_nhds hg_star_pos), h_ev_θ, h_sep_eps]
        with n _ hn_int_D _ hn_gn_pos hn_θ hn_sep
      refine ⟨measureReal_nonneg, ?_⟩
      have hn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have h_shift_int := integrable_exp_neg_mul_diff (θ₀ := θ_n n) hn_int_D
      have h_Z_shift := gibbsPartition_shift_eq hπ_nn
        hπ_int.aestronglyMeasurable.aemeasurable (D_n n) (θ_n n) hn_pos
      have h_Z_pos : 0 < gibbsPartition ψ₀ (Φ₀ n) :=
        h_Z_shift ▸ mul_pos (Real.rpow_pos_of_pos hn_pos _) hn_gn_pos
      rw [show Φ n = fun θ ↦ (n : ℝ) * D_n n θ from rfl,
        gibbsPosterior_sub_const_eq ψ₀ (D_n n) (θ_n n) (n : ℝ),
        gibbsPosterior_eq_volume_withDensity hπ_nn hπ_int.aestronglyMeasurable.aemeasurable
          (by simpa [neg_mul] using h_shift_int)]
      have h_dens_int : Integrable (fun θ ↦ gibbsDensity ψ₀ (Φ₀ n) θ * π θ) volume := by
        simpa [Φ₀, gibbsDensity_apply, neg_mul, mul_assoc] using
          h_shift_int.const_mul (gibbsPartition ψ₀ (Φ₀ n))⁻¹
      rw [TauCeti.MeasureTheory.measureReal_withDensity_ofReal
        (μ := (volume : Measure (EuclideanSpace ℝ ι))) (s := (Metric.ball θStar ε)ᶜ)
        (ae_of_all _ fun θ ↦ by rw [gibbsDensity_apply]; exact mul_nonneg (mul_nonneg
          (inv_nonneg.mpr h_Z_pos.le) (Real.exp_nonneg _)) (hπ_nn θ))
        Metric.isOpen_ball.measurableSet.compl.nullMeasurableSet h_dens_int.aemeasurable.restrict]
      have h_set_le : ∫ θ in (Metric.ball θStar ε)ᶜ, gibbsDensity ψ₀ (Φ₀ n) θ * π θ ∂volume ≤
          ∫ θ, Real.exp (-(n : ℝ) * c_eps) * (gibbsPartition ψ₀ (Φ₀ n))⁻¹ * π θ ∂volume := by
        refine (setIntegral_mono_on h_dens_int.integrableOn ((hπ_int.const_mul _).integrableOn)
          Metric.isOpen_ball.measurableSet.compl fun θ hθ ↦ ?_).trans
          (setIntegral_le_integral (hπ_int.const_mul _) (ae_of_all _ fun θ ↦
            mul_nonneg (mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr h_Z_pos.le)) (hπ_nn θ)))
        rw [gibbsDensity_apply]
        by_cases hθ_Θ : θ ∈ Θ
        · have h_dist : ε / 2 ≤ ‖θ - θ_n n‖ := by
            rw [Set.mem_compl_iff, Metric.mem_ball, not_lt] at hθ
            have h1 := dist_triangle θ (θ_n n) θStar; have h2 := Metric.mem_ball.mp hn_θ
            rw [← dist_eq_norm]; linarith
          have h_sep_θ := hn_sep θ hθ_Θ h_dist
          have h_exp : Real.exp (-(Φ₀ n θ)) ≤ Real.exp (-(n : ℝ) * c_eps) :=
            Real.exp_le_exp.mpr <| by
              have := mul_le_mul_of_nonneg_left
                (show c_eps ≤ D_n n θ - D_n n (θ_n n) by linarith) (Nat.cast_nonneg n)
              dsimp only [Φ₀]; linarith
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h_exp (inv_nonneg.mpr h_Z_pos.le)) (hπ_nn θ)).trans_eq
            (by ring)
        · simp [hπ_supp θ hθ_Θ]
      rw [integral_const_mul, show Φ₀ n = fun θ ↦ (n : ℝ) * (D_n n θ - D_n n (θ_n n)) from rfl,
        h_Z_shift, mul_inv,
        show (√(n : ℝ) ^ (-(Fintype.card ι : ℝ)))⁻¹ = (√(n : ℝ)) ^ Fintype.card ι by
          rw [← Real.rpow_neg hn_pos.le, neg_neg, Real.rpow_natCast]] at h_set_le
      exact h_set_le.trans_eq (by ring)
    exact squeeze_zero' (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2) <| by
      simpa using (h_gn_tend.inv₀ hg_star_pos.ne').mul
        ((tendsto_sqrt_nat_pow_mul_exp_neg (d := Fintype.card ι) hc_eps_pos).mul_const _)
  have h_prob_ev : ∀ᶠ n : ℕ in atTop, (gibbsPosterior ψ₀ (Φ n)).real (Metric.ball θStar ε) =
      1 - (gibbsPosterior ψ₀ (Φ n)).real (Metric.ball θStar ε)ᶜ := by
    filter_upwards [h_int_D] with n hn_int_D
    have : NeZero ψ₀ := neZero_withDensity_of_continuousAt_pos hπ_nn hπ_int hπ_cont hπ_pos
    have : IsProbabilityMeasure (gibbsPosterior ψ₀ (Φ n)) :=
      isProbabilityMeasure_gibbsPosterior <| by
        rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
          hπ_int.aestronglyMeasurable.aemeasurable (ae_of_all _ hπ_nn)]
        simpa [Φ, smul_eq_mul, mul_comm] using hn_int_D
    rw [probReal_compl_eq_one_sub Metric.isOpen_ball.measurableSet, sub_sub_cancel]
  exact ((tendsto_const_nhds.sub h_compl_tend).congr'
    (h_prob_ev.mono fun _ h ↦ h.symm)).trans (by simp)

/-- **Miller's asymptotic Laplace approximation ($L^1$ asymptotic normality)**: under the same
hypotheses, the $\sqrt{n}$-rescaled Gibbs posterior density centered at $\theta_n$ converges in
$L^1(\mathrm{vol})$ to the nondegenerate multivariate Gaussian density $\mathcal{N}(0, H_*^{-1})$.
-/
theorem tendsto_integral_abs_rescaledGibbsDensity_sub_gaussian
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : MeasurableSet Θ)
    {π : EuclideanSpace ℝ ι → ℝ} (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_supp : ∀ θ ∉ Θ, π θ = 0)
    (hπ_int : Integrable π volume) {θStar : EuclideanSpace ℝ ι}
    (hπ_cont : ContinuousAt π θStar) (hπ_pos : 0 < π θStar)
    {D_n : ℕ → EuclideanSpace ℝ ι → ℝ}
    (hD_meas : ∀ n, AEStronglyMeasurable (D_n n) (volume.restrict Θ))
    {θ_n : ℕ → EuclideanSpace ℝ ι} (h_θ : Tendsto θ_n atTop (𝓝 θStar))
    {H_n : ℕ → Matrix ι ι ℝ} {HStar : Matrix ι ι ℝ}
    (h_taylor : ∃ r > 0, ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Metric.ball (θ_n n) r,
      |D_n n θ - D_n n (θ_n n) -
        (1 / 2 : ℝ) * ⟪θ - θ_n n, (H_n n).toEuclideanLin (θ - θ_n n)⟫| ≤ C * ‖θ - θ_n n‖ ^ 3)
    (h_H_lim : Tendsto H_n atTop (𝓝 HStar)) (h_H_posDef : HStar.PosDef)
    (h_sep : ∀ δ > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Θ, δ ≤ ‖θ - θ_n n‖ →
      D_n n (θ_n n) + c ≤ D_n n θ) :
    Tendsto (fun n : ℕ ↦ ∫ u : EuclideanSpace ℝ ι,
      |rescaledGibbsDensity (volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))) π
        (fun θ ↦ (n : ℝ) * D_n n θ) (θ_n n) (√(n : ℝ)) u -
        TauCeti.Probability.multivariateGaussianPDFReal 0 HStar⁻¹ u| ∂volume) atTop (𝓝 0) := by
  let ψ₀ := volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))
  let Φ : ℕ → EuclideanSpace ℝ ι → ℝ := fun n θ ↦ (n : ℝ) * D_n n θ
  let gStar := unnormGauss (π θStar) HStar
  let g : ℕ → EuclideanSpace ℝ ι → ℝ := fun n ↦ unnormRescaled π (D_n n) (θ_n n) n
  obtain ⟨h_int_D, h_int_gn, hg_star_int, h_gn_tend, h_l1_tend⟩ := laplace_core_rescaled_limit
    hΘ hπ_nn hπ_supp hπ_int hπ_cont hπ_pos hD_meas h_θ h_taylor h_H_lim h_H_posDef h_sep
  obtain ⟨_, hg_star_pos, hg_star_div⟩ := gaussian_limit_density_ident hπ_pos h_H_posDef
  have h_ev : ∀ᶠ n : ℕ in atTop,
      0 ≤ ∫ u, |rescaledGibbsDensity ψ₀ π (Φ n) (θ_n n) (√(n : ℝ)) u -
        TauCeti.Probability.multivariateGaussianPDFReal 0 HStar⁻¹ u| ∂volume ∧
      ∫ u, |rescaledGibbsDensity ψ₀ π (Φ n) (θ_n n) (√(n : ℝ)) u -
        TauCeti.Probability.multivariateGaussianPDFReal 0 HStar⁻¹ u| ∂volume ≤
        (∫ v, g n v ∂volume)⁻¹ * ∫ u, |g n u - gStar u| ∂volume +
          |(∫ v, g n v ∂volume)⁻¹ - (∫ v, gStar v ∂volume)⁻¹| * ∫ u, gStar u ∂volume := by
    filter_upwards [eventually_ge_atTop 1, h_int_D, h_int_gn,
      h_gn_tend.eventually (Ioi_mem_nhds hg_star_pos)] with n _ _ hn_int_gn hn_gn_pos
    have hn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    let C_n : ℝ := ∫ v, g n v ∂volume; let CStar : ℝ := ∫ v, gStar v ∂volume
    have h_res_eq : ∀ u, rescaledGibbsDensity ψ₀ π (Φ n) (θ_n n) (√(n : ℝ)) u =
        C_n⁻¹ * g n u := fun u ↦ by
      have h_Z := gibbsPartition_shift_eq hπ_nn
        hπ_int.aestronglyMeasurable.aemeasurable (D_n n) (θ_n n) hn_pos
      rw [rescaledGibbsDensity_apply, show Φ n = fun θ ↦ (n : ℝ) * D_n n θ from rfl,
        gibbsDensity_sub_const_eq ψ₀ (D_n n) (θ_n n) (n : ℝ), gibbsDensity_apply, h_Z, mul_inv]
      have h_s := mul_inv_cancel₀ (Real.rpow_pos_of_pos hn_pos (-(Fintype.card ι : ℝ))).ne'
      have h_g : Real.exp (-((n : ℝ) * (D_n n (θ_n n + (√(n : ℝ))⁻¹ • u) - D_n n (θ_n n)))) *
          π (θ_n n + (√(n : ℝ))⁻¹ • u) = g n u := by simp [g, unnormRescaled, neg_mul]
      calc √(n : ℝ) ^ (-(Fintype.card ι : ℝ)) *
            ((√(n : ℝ) ^ (-(Fintype.card ι : ℝ)))⁻¹ * C_n⁻¹ *
              Real.exp (-((n : ℝ) * (D_n n (θ_n n + (√(n : ℝ))⁻¹ • u) - D_n n (θ_n n))))) *
            π (θ_n n + (√(n : ℝ))⁻¹ • u)
          = (√(n : ℝ) ^ (-(Fintype.card ι : ℝ)) * (√(n : ℝ) ^ (-(Fintype.card ι : ℝ)))⁻¹) *
              (C_n⁻¹ * (Real.exp (-((n : ℝ) * (D_n n (θ_n n + (√(n : ℝ))⁻¹ • u) -
                D_n n (θ_n n)))) * π (θ_n n + (√(n : ℝ))⁻¹ • u))) := by ring
        _ = C_n⁻¹ * g n u := by rw [h_s, one_mul, h_g]
    have h_gs_eq : ∀ u, TauCeti.Probability.multivariateGaussianPDFReal 0 HStar⁻¹ u =
        CStar⁻¹ * gStar u := fun u ↦ by rw [← hg_star_div u, div_eq_inv_mul]
    simp_rw [h_res_eq, h_gs_eq]
    refine ⟨integral_nonneg fun _ ↦ abs_nonneg _, ?_⟩
    have h_abs_int : Integrable (fun u ↦ |g n u - gStar u|) volume :=
      (hn_int_gn.sub hg_star_int).abs
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (h_abs_int.const_mul _) (hg_star_int.const_mul _)]
    refine integral_mono ((hn_int_gn.const_mul _).sub (hg_star_int.const_mul _)).abs
      ((h_abs_int.const_mul _).add (hg_star_int.const_mul _)) fun u ↦ ?_
    rw [show C_n⁻¹ * g n u - CStar⁻¹ * gStar u =
      C_n⁻¹ * (g n u - gStar u) + (C_n⁻¹ - CStar⁻¹) * gStar u by ring]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hn_gn_pos),
      abs_of_nonneg (show 0 ≤ gStar u from mul_nonneg hπ_pos.le (Real.exp_nonneg _))]
  have h_inv := h_gn_tend.inv₀ hg_star_pos.ne'
  exact squeeze_zero' (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2) <| by
    simpa [gStar, g] using (h_inv.mul h_l1_tend).add
      (((h_inv.sub_const (∫ v, gStar v ∂volume)⁻¹).abs).mul_const (∫ u, gStar u ∂volume))

/-- **Smooth local-minimizer corollary to Miller's Laplace approximation**: if `D_n` is eventually
$C^3$ on an open neighborhood `U` of `θStar` with uniformly bounded third derivative on `U`,
`θ_n → θStar` are local minimizers of `D_n`, `euclideanHessian (D_n n) θStar → HStar` with
`IsUnit HStar.det`, and `D_n` satisfies the separation hypothesis on `Θ`, then both posterior
concentration around `θStar` and $L^1$ asymptotic normality to $\mathcal{N}(0, H_*^{-1})$ hold. -/
theorem tendsto_gibbsPosterior_and_rescaledDensity_of_contDiffOn
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Θ U : Set (EuclideanSpace ℝ ι)} (hΘ : MeasurableSet Θ) (hU_open : IsOpen U)
    {π : EuclideanSpace ℝ ι → ℝ} (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_supp : ∀ θ ∉ Θ, π θ = 0)
    (hπ_int : Integrable π volume) {θStar : EuclideanSpace ℝ ι} (hθ_star_U : θStar ∈ U)
    (hπ_cont : ContinuousAt π θStar) (hπ_pos : 0 < π θStar)
    {D_n : ℕ → EuclideanSpace ℝ ι → ℝ}
    (hD_meas : ∀ n, AEStronglyMeasurable (D_n n) (volume.restrict Θ))
    (hD_cd : ∀ᶠ n : ℕ in atTop, ContDiffOn ℝ 3 (D_n n) U)
    (hD_bound : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ U, ‖iteratedFDeriv ℝ 3 (D_n n) θ‖ ≤ M)
    {θ_n : ℕ → EuclideanSpace ℝ ι} (h_θ : Tendsto θ_n atTop (𝓝 θStar))
    (h_locMin : ∀ᶠ n : ℕ in atTop, IsLocalMin (D_n n) (θ_n n))
    {HStar : Matrix ι ι ℝ}
    (h_H_lim : Tendsto (fun n : ℕ ↦ euclideanHessian (D_n n) θStar) atTop (𝓝 HStar))
    (h_H_det : IsUnit HStar.det)
    (h_sep : ∀ δ > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Θ, δ ≤ ‖θ - θ_n n‖ →
      D_n n (θ_n n) + c ≤ D_n n θ) :
    (∀ ε > 0, Tendsto (fun n : ℕ ↦
      (gibbsPosterior (volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ)))
        (fun θ ↦ (n : ℝ) * D_n n θ)).real (Metric.ball θStar ε)) atTop (𝓝 1)) ∧
    Tendsto (fun n : ℕ ↦ ∫ u : EuclideanSpace ℝ ι,
      |rescaledGibbsDensity (volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))) π
        (fun θ ↦ (n : ℝ) * D_n n θ) (θ_n n) (√(n : ℝ)) u -
        TauCeti.Probability.multivariateGaussianPDFReal 0 HStar⁻¹ u| ∂volume) atTop (𝓝 0) := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open θStar hθ_star_U
  let r : ℝ := r₀ / 2; have hr_pos : 0 < r := by positivity
  obtain ⟨M, hM_bound⟩ := hD_bound
  have h_ev_θ := h_θ.eventually (Metric.ball_mem_nhds θStar hr_pos)
  have hr_ball : Metric.ball θStar r ⊆ U :=
    fun y hy ↦ hr₀_sub (Metric.ball_subset_ball (by dsimp [r]; linarith) hy)
  have h_ev_sub : ∀ᶠ n : ℕ in atTop, Metric.ball (θ_n n) r ⊆ U := by
    filter_upwards [h_ev_θ] with n hn θ hθ
    apply hr₀_sub; rw [Metric.mem_ball] at hθ ⊢
    exact (dist_triangle θ (θ_n n) θStar).trans_lt ((add_lt_add hθ hn).trans_eq (add_halves r₀))
  let H_n : ℕ → Matrix ι ι ℝ := fun n ↦ euclideanHessian (D_n n) (θ_n n)
  have h_taylor : ∃ r' > 0, ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Metric.ball (θ_n n) r',
      |D_n n θ - D_n n (θ_n n) -
        (1 / 2 : ℝ) * ⟪θ - θ_n n, (H_n n).toEuclideanLin (θ - θ_n n)⟫| ≤ C * ‖θ - θ_n n‖ ^ 3 := by
    refine ⟨r, hr_pos, max M 0 / 6, by positivity, ?_⟩
    filter_upwards [hD_cd, hM_bound, h_ev_sub, h_locMin] with n hn_cd hn_M hn_sub hn_min θ hθ
    simpa only [H_n, hn_min.fderiv_eq_zero, zero_apply, sub_zero] using
      norm_sub_secondOrderTaylor_euclideanHessian_le (hn_cd.mono hn_sub)
        (fun y hy ↦ (hn_M y (hn_sub hy)).trans (le_max_left M 0)) hθ
  have h_H_diff : Tendsto (fun n ↦ H_n n - euclideanHessian (D_n n) θStar) atTop (𝓝 0) := by
    have h_pi : Tendsto
        (fun n ↦ (fun i j ↦ H_n n i j - euclideanHessian (D_n n) θStar i j) : ℕ → ι → ι → ℝ)
        atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
      have h_entry : ∀ᶠ n : ℕ in atTop,
          |H_n n i j - euclideanHessian (D_n n) θStar i j| ≤ max M 0 * ‖θ_n n - θStar‖ := by
        filter_upwards [hD_cd, hM_bound, h_ev_θ] with n hn_cd hn_M hn_θ
        have h_lip2 := (convex_ball θStar r).norm_image_sub_le_of_norm_fderiv_le
          (f := iteratedFDeriv ℝ 2 (D_n n))
          (fun y hy ↦ (hn_cd.contDiffAt (hU_open.mem_nhds
            (hr_ball hy))).differentiableAt_iteratedFDeriv (by norm_num))
          (fun y hy ↦ by
            rw [norm_fderiv_iteratedFDeriv]; exact (hn_M y (hr_ball hy)).trans (le_max_left M 0))
          (Metric.mem_ball_self hr_pos) hn_θ
        let ei := EuclideanSpace.single i (1 : ℝ); let ej := EuclideanSpace.single j (1 : ℝ)
        rw [show H_n n i j - euclideanHessian (D_n n) θStar i j =
            (iteratedFDeriv ℝ 2 (D_n n) (θ_n n) - iteratedFDeriv ℝ 2 (D_n n) θStar) ![ei, ej] by
          simp [H_n, euclideanHessian_apply, iteratedFDeriv_two_apply, ei, ej]]
        have h_prod : ∏ k : Fin 2, ‖![ei, ej] k‖ = 1 := by
          simp [Fin.prod_univ_two, ei, ej, PiLp.norm_single]
        exact (by simpa [Real.norm_eq_abs, h_prod] using (iteratedFDeriv ℝ 2 (D_n n) (θ_n n) -
          iteratedFDeriv ℝ 2 (D_n n) θStar).le_opNorm ![ei, ej] :
            |(iteratedFDeriv ℝ 2 (D_n n) (θ_n n) - iteratedFDeriv ℝ 2 (D_n n) θStar) ![ei, ej]| ≤
              ‖iteratedFDeriv ℝ 2 (D_n n) (θ_n n) - iteratedFDeriv ℝ 2 (D_n n) θStar‖).trans
          h_lip2
      have h_abs := squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) h_entry (by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h_θ).const_mul (max M 0))
      simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using h_abs)
    exact h_pi
  have h_Hn_lim : Tendsto H_n atTop (𝓝 HStar) := by
    rw [show H_n = fun n ↦ (H_n n - euclideanHessian (D_n n) θStar) +
        euclideanHessian (D_n n) θStar from funext fun n ↦ by ext i j; simp]
    simpa using h_H_diff.add h_H_lim
  have h_Hn_psd : ∀ᶠ n : ℕ in atTop, (H_n n).PosSemidef := by
    filter_upwards [hD_cd, h_ev_θ, h_locMin] with n hn_cd hn_θ hn_min
    exact euclideanHessian_posSemidef_of_isLocalMin
      ((hn_cd.contDiffAt (hU_open.mem_nhds (hr_ball hn_θ))).of_le (by norm_num)) hn_min
  have h_H_posDef : HStar.PosDef := (Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isClosed_setOfPred_isHermitian.mem_of_tendsto h_Hn_lim (h_Hn_psd.mono fun _ h ↦ h.1),
      fun x ↦ ge_of_tendsto ((continuous_const.dotProduct
        (continuous_id.matrix_mulVec continuous_const)).continuousAt.tendsto.comp h_Hn_lim)
        (h_Hn_psd.mono fun _ hn ↦ hn.dotProduct_mulVec_nonneg x)⟩).posDef_iff_det_ne_zero.mpr
    h_H_det.ne_zero
  exact ⟨fun ε hε ↦ tendsto_gibbsPosterior_ball_eq_one hΘ hπ_nn hπ_supp hπ_int hπ_cont hπ_pos
      hD_meas h_θ h_taylor h_Hn_lim h_H_posDef h_sep hε,
    tendsto_integral_abs_rescaledGibbsDensity_sub_gaussian hΘ hπ_nn hπ_supp hπ_int hπ_cont hπ_pos
      hD_meas h_θ h_taylor h_Hn_lim h_H_posDef h_sep⟩

end LaplaceApproximation

end ProbabilityTheory
