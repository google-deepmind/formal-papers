module

public import PaperLib.Analysis.Semigroups.KatoHyperbolic.StepApprox

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strong Limit and Backward Differentiability of Kato Step Approximations

Uniform strong convergence of the uniform-mesh step evolution approximations `stepEvolution` to a
two-parameter bounded linear operator family `W(t, s)` on `evolutionSimplex T` under Kato stability
and strong `L¹`-Lipschitz generator variation, together with the evolution cocycle, growth bound,
joint strong continuity, backward Bochner integral identity, and backward differentiability on
`GraphSpace (A 0)`.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.LinearEvolution.stepEvolution_uniform_cauchy`: uniform Cauchy property of
  `stepEvolution hT.le S n t s x` on `evolutionSimplex T` for every `x : H`.
* `PaperLib.LinearEvolution.exists_strongLimit_stepEvolution`: existence of the uniform strong
  limit `W(t, s)` on `evolutionSimplex T` satisfying the diagonal identity, cocycle identity, Kato
  exponential growth bound, joint strong continuity, uniform strong convergence, backward integral
  identity, and backward differentiability on `GraphSpace (A 0)`.

## References

* Roberto de A. Capistrano-Filho, Boumediène Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo
  Muñoz, *On the boundary stabilization of the KdV-KdV system with time-dependent delay*,
  arXiv:2305.15532 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open TauCeti.Semigroups MeasureTheory Filter Set TopologicalSpace LinearEvolution
open scoped Topology

namespace PaperLib.LinearEvolution

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### 1. Uniform Norm Bound and Uniform Cauchy Property -/

omit [CompleteSpace H] in
private lemma norm_stepEvolution_le_uniform {T C m : ℝ} (hT : 0 ≤ T)
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hstable : IsKatoStableFamily T S C m) (n : ℕ) {t s : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖stepEvolution hT S n t s‖ ≤ C * Real.exp (|m| * T) := by
  have hC : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans hstable.1
  exact (norm_stepEvolution_le hT hstable n hs hst ht).trans <|
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
      (mul_le_mul_of_nonneg_right (le_abs_self m) (sub_nonneg.mpr hst)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg m))) hC

private lemma stepEvolution_uniform_cauchy_graph {T C m : ℝ} (hT : 0 < T)
    {A : ℝ → H →ₗ.[ℝ] H}
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hgen : ∀ t (ht : t ∈ Icc (0 : ℝ) T), (S t ht).generator = A t)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (hstable : IsKatoStableFamily T S C m)
    (hderiv : HasLipschitzGeneratorDeriv T A hA₀ hA hdom) (z : GraphSpace (A 0)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, ∀ t s : ℝ,
      0 ≤ s → s ≤ t → t ≤ T →
        ‖stepEvolution hT.le S k t s (graphInclL (A 0) z) -
          stepEvolution hT.le S n t s (graphInclL (A 0) z)‖ ≤ ε := by
  have hlam : m < m + 1 := lt_add_one m
  obtain ⟨K₀, K₁, L, hK₀, hK₁, hL, hbd₀, hbd₁, hLipΛ, _⟩ :=
    exists_graphResolventEquiv_bounds hT.le hgen hstable hderiv hlam
  have hC : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans hstable.1
  set D : ℝ := C * Real.exp (|m| * T) *
    (K₁ * K₀ * C * Real.exp (|m| * T) * Real.exp (C * L * K₁ * T)) * L * T ^ 2
  have hD_nn : 0 ≤ D := by positivity
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * D * ‖z‖ / ε)
  refine ⟨N, fun n hn k hk t s hs hst ht ↦ ?_⟩
  have hsub := norm_stepEvolution_sub_le hT hA₀ hA hgen hdom hstable hlam hK₀ hK₁ hL hbd₀ hbd₁
    hLipΛ n k hs hst ht z
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le hN1_pos (by exact_mod_cast Nat.add_le_add_right hk 1)
  have hn_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le hN1_pos (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hsum_le : 1 / ((k : ℝ) + 1) + 1 / ((n : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) := by
    have h2 : 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) := by ring
    linarith
  have hDz_le : 2 * D * ‖z‖ ≤ ε * ((N : ℝ) + 1) := by
    have h1 : 2 * D * ‖z‖ / ε < (N : ℝ) + 1 := hN.trans (lt_add_one (N : ℝ))
    have h2 := ((div_lt_iff₀ hε).mp h1).le
    linarith
  calc ‖stepEvolution hT.le S k t s (graphInclL (A 0) z) -
          stepEvolution hT.le S n t s (graphInclL (A 0) z)‖
      ≤ D * (1 / ((k : ℝ) + 1) + 1 / ((n : ℝ) + 1)) * ‖z‖ := hsub
    _ ≤ D * (2 / ((N : ℝ) + 1)) * ‖z‖ := by gcongr
    _ = 2 * D * ‖z‖ / ((N : ℝ) + 1) := by ring
    _ ≤ ε * ((N : ℝ) + 1) / ((N : ℝ) + 1) := div_le_div_of_nonneg_right hDz_le hN1_pos.le
    _ = ε := mul_div_cancel_right₀ ε hN1_pos.ne'

/-- The uniform-mesh step evolution operators `stepEvolution hT.le S n t s x` are uniformly
Cauchy on `evolutionSimplex T` for every `x : H`. -/
theorem stepEvolution_uniform_cauchy {T C m : ℝ} (hT : 0 < T)
    {A : ℝ → H →ₗ.[ℝ] H}
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hgen : ∀ t (ht : t ∈ Icc (0 : ℝ) T), (S t ht).generator = A t)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (hstable : IsKatoStableFamily T S C m)
    (hderiv : HasLipschitzGeneratorDeriv T A hA₀ hA hdom) (x : H) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, ∀ t s : ℝ,
      0 ≤ s → s ≤ t → t ≤ T →
        ‖stepEvolution hT.le S k t s x - stepEvolution hT.le S n t s x‖ ≤ ε := by
  have hdense : Dense ((A 0).domain : Set H) := by
    rw [← hgen 0 ⟨le_rfl, hT.le⟩, (S 0 ⟨le_rfl, hT.le⟩).generator_domain]
    exact (S 0 ⟨le_rfl, hT.le⟩).dense_domain
  set MW : ℝ := C * Real.exp (|m| * T)
  have hC_pos : 0 < C := (zero_lt_one : (0 : ℝ) < 1).trans_le hstable.1
  have hMW_pos : 0 < MW := mul_pos hC_pos (Real.exp_pos _)
  intro ε hε
  have hδ_pos : 0 < ε / (3 * MW) := by positivity
  obtain ⟨y, hy_ball, hy_dom⟩ := Metric.dense_iff.mp hdense x (ε / (3 * MW)) hδ_pos
  have hxy : ‖x - y‖ < ε / (3 * MW) := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.mem_ball.mp hy_ball
  let z : GraphSpace (A 0) := ⟨⟨y, hy_dom⟩⟩
  obtain ⟨N, hN⟩ := stepEvolution_uniform_cauchy_graph hT hA₀ hA hgen hdom hstable hderiv z
    (ε / 3) (by positivity)
  refine ⟨N, fun n hn k hk t s hs hst ht ↦ ?_⟩
  have hUk_bd : ‖stepEvolution hT.le S k t s‖ ≤ MW :=
    norm_stepEvolution_le_uniform hT.le hstable k hs hst ht
  have hUn_bd : ‖stepEvolution hT.le S n t s‖ ≤ MW :=
    norm_stepEvolution_le_uniform hT.le hstable n hs hst ht
  have h1 : ‖stepEvolution hT.le S k t s (x - y)‖ ≤ ε / 3 := by
    calc ‖stepEvolution hT.le S k t s (x - y)‖
        ≤ MW * ‖x - y‖ := ((stepEvolution hT.le S k t s).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hUk_bd (norm_nonneg _))
      _ ≤ MW * (ε / (3 * MW)) := mul_le_mul_of_nonneg_left hxy.le hMW_pos.le
      _ = ε / 3 := by field_simp [hMW_pos.ne']
  have h2 : ‖stepEvolution hT.le S k t s y - stepEvolution hT.le S n t s y‖ ≤ ε / 3 := by
    simpa only [graphInclL_apply, z] using hN n hn k hk t s hs hst ht
  have h3 : ‖stepEvolution hT.le S n t s (y - x)‖ ≤ ε / 3 := by
    have hyx : ‖y - x‖ < ε / (3 * MW) := by rwa [norm_sub_rev]
    calc ‖stepEvolution hT.le S n t s (y - x)‖
        ≤ MW * ‖y - x‖ := ((stepEvolution hT.le S n t s).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hUn_bd (norm_nonneg _))
      _ ≤ MW * (ε / (3 * MW)) := mul_le_mul_of_nonneg_left hyx.le hMW_pos.le
      _ = ε / 3 := by field_simp [hMW_pos.ne']
  have hsplit : stepEvolution hT.le S k t s x - stepEvolution hT.le S n t s x =
      stepEvolution hT.le S k t s (x - y) +
        (stepEvolution hT.le S k t s y - stepEvolution hT.le S n t s y) +
        stepEvolution hT.le S n t s (y - x) := by
    rw [map_sub, map_sub]; abel
  rw [hsplit]
  calc ‖stepEvolution hT.le S k t s (x - y) +
          (stepEvolution hT.le S k t s y - stepEvolution hT.le S n t s y) +
          stepEvolution hT.le S n t s (y - x)‖
      ≤ ‖stepEvolution hT.le S k t s (x - y) +
          (stepEvolution hT.le S k t s y - stepEvolution hT.le S n t s y)‖ +
        ‖stepEvolution hT.le S n t s (y - x)‖ := norm_add_le _ _
    _ ≤ (‖stepEvolution hT.le S k t s (x - y)‖ +
          ‖stepEvolution hT.le S k t s y - stepEvolution hT.le S n t s y‖) +
        ‖stepEvolution hT.le S n t s (y - x)‖ := add_le_add_left (norm_add_le _ _) _
    _ ≤ (ε / 3 + ε / 3) + ε / 3 := add_le_add (add_le_add h1 h2) h3
    _ = ε := by ring

/-! ### 2. Construction of the Limit Operator Family and Basic Properties -/

private lemma exists_strongLimit_ops {T C m : ℝ} (hT : 0 < T)
    {A : ℝ → H →ₗ.[ℝ] H}
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hgen : ∀ t (ht : t ∈ Icc (0 : ℝ) T), (S t ht).generator = A t)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (hstable : IsKatoStableFamily T S C m)
    (hderiv : HasLipschitzGeneratorDeriv T A hA₀ hA hdom) :
    ∃ W : ℝ → ℝ → (H →L[ℝ] H),
      (∀ t ∈ Icc (0 : ℝ) T, W t t = ContinuousLinearMap.id ℝ H) ∧
      (∀ t s r : ℝ, 0 ≤ r → r ≤ s → s ≤ t → t ≤ T → (W t s).comp (W s r) = W t r) ∧
      (∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ C * Real.exp (m * (t - s))) ∧
      (∀ x : H, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T)) ∧
      (∀ x : H, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t s : ℝ,
        0 ≤ s → s ≤ t → t ≤ T → ‖stepEvolution hT.le S n t s x - W t s x‖ ≤ ε) := by
  have hcauchy_unif := stepEvolution_uniform_cauchy hT hA₀ hA hgen hdom hstable hderiv
  have hC_nn : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans hstable.1
  have hex : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ x : H,
      ∃ w : H, Tendsto (fun n ↦ stepEvolution hT.le S n t s x) atTop (𝓝 w) := by
    intro t s hs hst ht x
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := hcauchy_unif x (ε / 2) (by positivity)
    refine ⟨N, fun k hk n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hN n hn k hk t s hs hst ht).trans_lt (by linarith)
  let limPt : ∀ (t s : ℝ), 0 ≤ s → s ≤ t → t ≤ T → H → H :=
    fun t s hs hst ht x ↦ (hex t s hs hst ht x).choose
  have hlim_tendsto : ∀ t s (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (x : H),
      Tendsto (fun n ↦ stepEvolution hT.le S n t s x) atTop (𝓝 (limPt t s hs hst ht x)) :=
    fun t s hs hst ht x ↦ (hex t s hs hst ht x).choose_spec
  let W : ℝ → ℝ → (H →L[ℝ] H) := fun t s ↦
    if h : 0 ≤ s ∧ s ≤ t ∧ t ≤ T then
      LinearMap.mkContinuous
        { toFun := limPt t s h.1 h.2.1 h.2.2
          map_add' := fun x y ↦ by
            have h1 := hlim_tendsto t s h.1 h.2.1 h.2.2 (x + y)
            have h2 := (hlim_tendsto t s h.1 h.2.1 h.2.2 x).add
              (hlim_tendsto t s h.1 h.2.1 h.2.2 y)
            simp_rw [map_add] at h1
            exact tendsto_nhds_unique h1 h2
          map_smul' := fun c x ↦ by
            have h1 := hlim_tendsto t s h.1 h.2.1 h.2.2 (c • x)
            have h2 := (hlim_tendsto t s h.1 h.2.1 h.2.2 x).const_smul c
            simp_rw [map_smul] at h1
            exact tendsto_nhds_unique h1 h2 }
        (C * Real.exp (m * (t - s)))
        (fun x ↦ le_of_tendsto (hlim_tendsto t s h.1 h.2.1 h.2.2 x).norm <|
          Filter.Eventually.of_forall fun n ↦
            ((stepEvolution hT.le S n t s).le_opNorm x).trans <|
              mul_le_mul_of_nonneg_right (norm_stepEvolution_le hT.le hstable n h.1 h.2.1 h.2.2)
                (norm_nonneg x))
    else 0
  have hW_tendsto : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ x : H,
      Tendsto (fun n ↦ stepEvolution hT.le S n t s x) atTop (𝓝 (W t s x)) := by
    intro t s hs hst ht x
    have hmem : 0 ≤ s ∧ s ≤ t ∧ t ≤ T := ⟨hs, hst, ht⟩
    simpa only [W, dite_eq_left hmem, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk] using hlim_tendsto t s hs hst ht x
  have hW_diag : ∀ t ∈ Icc (0 : ℝ) T, W t t = ContinuousLinearMap.id ℝ H := by
    intro t ht
    ext x
    have h1 := hW_tendsto t t ht.1 le_rfl ht.2 x
    simp_rw [stepEvolution_self, ContinuousLinearMap.id_apply] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds).trans rfl
  have hW_cocycle : ∀ t s r : ℝ, 0 ≤ r → r ≤ s → s ≤ t → t ≤ T →
      (W t s).comp (W s r) = W t r := by
    intro t s r hr hrs hst ht
    ext x
    rw [ContinuousLinearMap.comp_apply]
    have h1 := hW_tendsto t r hr (hrs.trans hst) ht x
    have hsr_lim := hW_tendsto s r hr hrs (hst.trans ht) x
    have hts_lim := hW_tendsto t s (hr.trans hrs) hst ht (W s r x)
    have hcomp_lim : Tendsto (fun n ↦ stepEvolution hT.le S n t r x) atTop
        (𝓝 (W t s (W s r x))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      set MW : ℝ := C * Real.exp (|m| * T)
      have hsub_eq : ∀ n, stepEvolution hT.le S n t r x - W t s (W s r x) =
          stepEvolution hT.le S n t s (stepEvolution hT.le S n s r x - W s r x) +
            (stepEvolution hT.le S n t s (W s r x) - W t s (W s r x)) := fun n ↦ by
        rw [← stepEvolution_comp hT.le S n hrs hst, ContinuousLinearMap.comp_apply, map_sub]
        abel
      have hterm1 : Tendsto (fun n ↦ MW * ‖stepEvolution hT.le S n s r x - W s r x‖) atTop
          (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hsr_lim).const_mul MW
      have hterm2 : Tendsto (fun n ↦ ‖stepEvolution hT.le S n t s (W s r x) - W t s (W s r x)‖)
          atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hts_lim
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa only [add_zero] using hterm1.add hterm2)
      rw [hsub_eq n]
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      exact ((stepEvolution hT.le S n t s).le_opNorm _).trans <|
        mul_le_mul_of_nonneg_right
          (norm_stepEvolution_le_uniform hT.le hstable n (hr.trans hrs) hst ht) (norm_nonneg _)
    exact tendsto_nhds_unique hcomp_lim h1
  have hW_norm : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ C * Real.exp (m * (t - s)) := by
    intro t s hs hst ht
    have hmem : 0 ≤ s ∧ s ≤ t ∧ t ≤ T := ⟨hs, hst, ht⟩
    simp only [W, dite_eq_left hmem]
    exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hC_nn (Real.exp_nonneg _)) _
  have hW_unif : ∀ x : H, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t s : ℝ,
      0 ≤ s → s ≤ t → t ≤ T → ‖stepEvolution hT.le S n t s x - W t s x‖ ≤ ε := by
    intro x ε hε
    obtain ⟨N, hN⟩ := hcauchy_unif x ε hε
    refine ⟨N, fun n hn t s hs hst ht ↦ ?_⟩
    have hlim_sub : Tendsto (fun k ↦ ‖stepEvolution hT.le S n t s x -
        stepEvolution hT.le S k t s x‖) atTop
        (𝓝 ‖stepEvolution hT.le S n t s x - W t s x‖) :=
      ((tendsto_const_nhds.sub (hW_tendsto t s hs hst ht x)).norm)
    refine le_of_tendsto hlim_sub (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    rw [norm_sub_rev]
    exact hN n hn k hk t s hs hst ht
  have hW_cont : ∀ x : H, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T) := by
    intro x
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    obtain ⟨N, hN⟩ := hW_unif x (ε / 3) (by positivity)
    have hcontN := Metric.continuous_iff.mp (stepEvolution_continuous hT.le S N x) p (ε / 3)
      (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := hcontN
    refine ⟨δ, hδ_pos, fun q hq hqp ↦ ?_⟩
    have hqN : dist (W q.1 q.2 x) (stepEvolution hT.le S N q.1 q.2 x) ≤ ε / 3 := by
      rw [dist_comm, dist_eq_norm]
      exact hN N le_rfl q.1 q.2 hq.1 hq.2.1 hq.2.2
    have hNp : dist (stepEvolution hT.le S N p.1 p.2 x) (W p.1 p.2 x) ≤ ε / 3 := by
      rw [dist_eq_norm]
      exact hN N le_rfl p.1 p.2 hp.1 hp.2.1 hp.2.2
    have hmid : dist (stepEvolution hT.le S N q.1 q.2 x) (stepEvolution hT.le S N p.1 p.2 x) <
        ε / 3 := hδ q hqp
    calc dist (W q.1 q.2 x) (W p.1 p.2 x)
        ≤ dist (W q.1 q.2 x) (stepEvolution hT.le S N q.1 q.2 x) +
          dist (stepEvolution hT.le S N q.1 q.2 x) (W p.1 p.2 x) := dist_triangle _ _ _
      _ ≤ dist (W q.1 q.2 x) (stepEvolution hT.le S N q.1 q.2 x) +
          (dist (stepEvolution hT.le S N q.1 q.2 x) (stepEvolution hT.le S N p.1 p.2 x) +
            dist (stepEvolution hT.le S N p.1 p.2 x) (W p.1 p.2 x)) :=
          add_le_add_right (dist_triangle _ _ _) _
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  exact ⟨W, hW_diag, hW_cocycle, hW_norm, hW_cont, hW_unif⟩

/-! ### 3. Backward Integral Identity and Backward Differentiability -/

private lemma aestronglyMeasurable_stepIntegrand {T : ℝ} (hT : 0 < T)
    {A : ℝ → H →ₗ.[ℝ] H}
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (n : ℕ) (t : ℝ) (z : GraphSpace (A 0)) (s₁ s₂ : ℝ) :
    AEStronglyMeasurable
      (fun r ↦
        let htr := meshPt_mem_Icc hT.le n (j := cellIdx T n r)
          (Nat.le_succ_of_le (cellIdx_le T n r))
        stepEvolution hT.le S n t r (operatorOnGraphL hA₀ (hA _ htr) (hdom _ htr) z))
      (volume.restrict (Ioc s₁ s₂)) := by
  have hmeas_idx : Measurable (cellIdx T n) :=
    Monotone.measurable (fun _ _ h ↦ cellIdx_mono hT n h)
  have hsum_eq : (fun r ↦
        let htr := meshPt_mem_Icc hT.le n (j := cellIdx T n r)
          (Nat.le_succ_of_le (cellIdx_le T n r))
        stepEvolution hT.le S n t r (operatorOnGraphL hA₀ (hA _ htr) (hdom _ htr) z)) =
      fun r ↦ ∑ j ∈ Finset.range (n + 1),
        if hj : j ≤ n then
          let htj := meshPt_mem_Icc hT.le n (j := j) (Nat.le_succ_of_le hj)
          (cellIdx T n ⁻¹' {j}).indicator
            (fun u ↦ stepEvolution hT.le S n t u (operatorOnGraphL hA₀ (hA _ htj) (hdom _ htj) z))
            r
        else 0 := by
    funext r
    have hmem : cellIdx T n r ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (cellIdx_le T n r))
    rw [Finset.sum_eq_single_of_mem (cellIdx T n r) hmem]
    · simp only [cellIdx_le T n r, ↓reduceDIte, Set.indicator_of_mem, Set.mem_preimage,
        Set.mem_singleton_iff]
    · intro j _ hne
      by_cases hj : j ≤ n
      · simp only [hj, ↓reduceDIte]
        exact Set.indicator_of_notMem
          (fun h ↦ hne (Set.mem_singleton_iff.mp (Set.mem_preimage.mp h)).symm) _
      · simp only [hj, ↓reduceDIte]
  rw [hsum_eq]
  refine (Finset.stronglyMeasurable_fun_sum (Finset.range (n +
    1)) fun j _ ↦ ?_).aestronglyMeasurable
  by_cases hj : j ≤ n
  · simp only [hj, ↓reduceDIte]
    have hcont : Continuous (fun u ↦ stepEvolution hT.le S n t u
        (operatorOnGraphL hA₀ (hA _ (meshPt_mem_Icc hT.le n (Nat.le_succ_of_le hj)))
          (hdom _ (meshPt_mem_Icc hT.le n (Nat.le_succ_of_le hj))) z)) :=
      (stepEvolution_continuous hT.le S n _).comp (continuous_const.prodMk continuous_id)
    exact hcont.stronglyMeasurable.indicator (hmeas_idx (measurableSet_singleton j))
  · simp only [hj, ↓reduceDIte]
    exact stronglyMeasurable_const

private lemma strongLimit_backward_integral {T C m : ℝ} (hT : 0 < T)
    {A : ℝ → H →ₗ.[ℝ] H}
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hgen : ∀ t (ht : t ∈ Icc (0 : ℝ) T), (S t ht).generator = A t)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (hstable : IsKatoStableFamily T S C m)
    (hderiv : HasLipschitzGeneratorDeriv T A hA₀ hA hdom)
    {W : ℝ → ℝ → (H →L[ℝ] H)}
    (hW_unif : ∀ x : H, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t s : ℝ,
      0 ≤ s → s ≤ t → t ≤ T → ‖stepEvolution hT.le S n t s x - W t s x‖ ≤ ε)
    (z : GraphSpace (A 0)) (s₁ s₂ t : ℝ) (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (hs₂t : s₂ ≤ t) (ht : t ≤ T) :
    W t s₂ (graphInclL (A 0) z) - W t s₁ (graphInclL (A 0) z) =
      - ∫ r in Ioc s₁ s₂,
          if hr : r ∈ Icc (0 : ℝ) T then
            W t r (operatorOnGraphL hA₀ (hA r hr) (hdom r hr) z)
          else 0 := by
  have hW_pt : ∀ t' s' : ℝ, 0 ≤ s' → s' ≤ t' → t' ≤ T → ∀ x : H,
      Tendsto (fun n ↦ stepEvolution hT.le S n t' s' x) atTop (𝓝 (W t' s' x)) := by
    intro t' s' hs' hs't' ht' x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hW_unif x (ε / 2) (by positivity)
    exact ⟨N, fun n hn ↦ by
      rw [dist_eq_norm]
      exact (hN n hn t' s' hs' hs't' ht').trans_lt (by linarith)⟩
  obtain ⟨L, hL_nn, hLipA⟩ := hderiv.exists_opNorm_sub_le
  set MW : ℝ := C * Real.exp (|m| * T)
  have hC_nn : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans hstable.1
  have hMW_nn : 0 ≤ MW := mul_nonneg hC_nn (Real.exp_nonneg _)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  let F : ℕ → ℝ → H := fun n r ↦
    let htr := meshPt_mem_Icc hT.le n (j := cellIdx T n r) (Nat.le_succ_of_le (cellIdx_le T n r))
    stepEvolution hT.le S n t r (operatorOnGraphL hA₀ (hA _ htr) (hdom _ htr) z)
  let f : ℝ → H := fun r ↦
    if hr : r ∈ Icc (0 : ℝ) T then
      W t r (operatorOnGraphL hA₀ (hA r hr) (hdom r hr) z)
    else 0
  set M_bound : ℝ := MW * (‖operatorOnGraphL hA₀ (hA 0 h0) (hdom 0 h0) z‖ + L * T * ‖z‖)
  have hdom_int : Integrable (fun _ : ℝ ↦ M_bound) (volume.restrict (Ioc s₁ s₂)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hbound : ∀ n, ∀ᵐ r ∂(volume.restrict (Ioc s₁ s₂)), ‖F n r‖ ≤ M_bound := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 ≤ r := hs₁.trans hr.1.le
    have hrt : r ≤ t := hr.2.trans hs₂t
    have hUn : ‖stepEvolution hT.le S n t r‖ ≤ MW :=
      norm_stepEvolution_le_uniform hT.le hstable n hr0 hrt ht
    set τ := meshPt T n (cellIdx T n r)
    set hτ := meshPt_mem_Icc hT.le n (j := cellIdx T n r) (Nat.le_succ_of_le (cellIdx_le T n r))
    have hA_bd : ‖operatorOnGraphL hA₀ (hA τ hτ) (hdom τ hτ) z‖ ≤
        ‖operatorOnGraphL hA₀ (hA 0 h0) (hdom 0 h0) z‖ + L * T * ‖z‖ := by
      have htri := norm_le_norm_sub_add (operatorOnGraphL hA₀ (hA τ hτ) (hdom τ hτ) z)
        (operatorOnGraphL hA₀ (hA 0 h0) (hdom 0 h0) z)
      have hdiff : ‖operatorOnGraphL hA₀ (hA τ hτ) (hdom τ hτ) z -
            operatorOnGraphL hA₀ (hA 0 h0) (hdom 0 h0) z‖ ≤ L * T * ‖z‖ := by
        have hstep := (ContinuousLinearMap.le_opNorm
          (operatorOnGraphL hA₀ (hA τ hτ) (hdom τ hτ) -
            operatorOnGraphL hA₀ (hA 0 h0) (hdom 0 h0)) z).trans <|
          mul_le_mul_of_nonneg_right (hLipA 0 h0 τ hτ) (norm_nonneg z)
        rw [sub_zero, abs_of_nonneg hτ.1] at hstep
        exact hstep.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hτ.2 hL_nn) (norm_nonneg z))
      linarith
    exact ((stepEvolution hT.le S n t r).le_opNorm _).trans <|
      mul_le_mul hUn hA_bd (norm_nonneg _) hMW_nn
  have hlim_ae : ∀ᵐ r ∂(volume.restrict (Ioc s₁ s₂)),
      Tendsto (fun n ↦ F n r) atTop (𝓝 (f r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 ≤ r := hs₁.trans hr.1.le
    have hrt : r ≤ t := hr.2.trans hs₂t
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr0, hrt.trans ht⟩
    simp only [f, hrT, ↓reduceDIte]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpt := tendsto_iff_norm_sub_tendsto_zero.mp
      (hW_pt t r hr0 hrt ht (operatorOnGraphL hA₀ (hA r hrT) (hdom r hrT) z))
    have hmesh : Tendsto (fun n : ℕ ↦ MW * (L * (T / ((n : ℝ) + 1)) * ‖z‖)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)
      simpa only [mul_zero, zero_mul] using ((hdiv.const_mul L).mul_const ‖z‖).const_mul MW
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [add_zero] using hmesh.add hpt)
    set τ := meshPt T n (cellIdx T n r)
    set hτ := meshPt_mem_Icc hT.le n (j := cellIdx T n r) (Nat.le_succ_of_le (cellIdx_le T n r))
    have hsplit : F n r - W t r (operatorOnGraphL hA₀ (hA r hrT) (hdom r hrT) z) =
        stepEvolution hT.le S n t r
          (operatorOnGraphL hA₀ (hA τ hτ) (hdom τ hτ) z -
            operatorOnGraphL hA₀ (hA r hrT) (hdom r hrT) z) +
          (stepEvolution hT.le S n t r (operatorOnGraphL hA₀ (hA r hrT) (hdom r hrT) z) -
            W t r (operatorOnGraphL hA₀ (hA r hrT) (hdom r hrT) z)) := by
      simp only [F, map_sub]; abel
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    have hUn : ‖stepEvolution hT.le S n t r‖ ≤ MW :=
      norm_stepEvolution_le_uniform hT.le hstable n hr0 hrt ht
    have hAdiff : ‖operatorOnGraphL hA₀ (hA τ hτ) (hdom τ hτ) z -
          operatorOnGraphL hA₀ (hA r hrT) (hdom r hrT) z‖ ≤
        L * (T / ((n : ℝ) + 1)) * ‖z‖ := by
      have hstep := (ContinuousLinearMap.le_opNorm
        (operatorOnGraphL hA₀ (hA τ hτ) (hdom τ hτ) -
          operatorOnGraphL hA₀ (hA r hrT) (hdom r hrT)) z).trans <|
        mul_le_mul_of_nonneg_right (hLipA r hrT τ hτ) (norm_nonneg z)
      have hdist : |τ - r| ≤ T / ((n : ℝ) + 1) := by
        rw [abs_sub_comm]; exact abs_sub_meshPt_cellIdx_le hT n hrT
      exact hstep.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdist hL_nn) (norm_nonneg z))
    exact ((stepEvolution hT.le S n t r).le_opNorm _).trans <|
      mul_le_mul hUn hAdiff (norm_nonneg _) hMW_nn
  have hint_lim : Tendsto (fun n ↦ - ∫ r in Ioc s₁ s₂, F n r) atTop
      (𝓝 (- ∫ r in Ioc s₁ s₂, f r)) :=
    (tendsto_integral_of_dominated_convergence (fun _ ↦ M_bound)
      (fun n ↦ aestronglyMeasurable_stepIntegrand hT hA₀ hA hdom n t z s₁ s₂)
      hdom_int hbound hlim_ae).neg
  have hlhs_lim : Tendsto (fun n ↦ stepEvolution hT.le S n t s₂ (graphInclL (A 0) z) -
        stepEvolution hT.le S n t s₁ (graphInclL (A 0) z)) atTop
      (𝓝 (W t s₂ (graphInclL (A 0) z) - W t s₁ (graphInclL (A 0) z))) :=
    (hW_pt t s₂ (hs₁.trans hs₁₂) hs₂t ht (graphInclL (A 0) z)).sub
      (hW_pt t s₁ hs₁ (hs₁₂.trans hs₂t) ht (graphInclL (A 0) z))
  have heq_n : (fun n ↦ stepEvolution hT.le S n t s₂ (graphInclL (A 0) z) -
        stepEvolution hT.le S n t s₁ (graphInclL (A 0) z)) =
      fun n ↦ - ∫ r in Ioc s₁ s₂, F n r :=
    funext fun n ↦ stepEvolution_backward_integral hT hA₀ hA hgen hdom n hs₁ hs₁₂ hs₂t ht z
  rw [heq_n] at hlhs_lim
  exact tendsto_nhds_unique hlhs_lim hint_lim

private lemma strongLimit_hasDerivWithinAt_backward {T C m : ℝ}
    {A : ℝ → H →ₗ.[ℝ] H}
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (hC : 0 ≤ C)
    (hderiv : HasLipschitzGeneratorDeriv T A hA₀ hA hdom)
    {W : ℝ → ℝ → (H →L[ℝ] H)}
    (hW_norm : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ C * Real.exp (m * (t - s)))
    (hW_cont : ∀ x : H, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T))
    (hW_int : ∀ (z : GraphSpace (A 0)) (s₁ s₂ t : ℝ),
      0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t → t ≤ T →
        W t s₂ (graphInclL (A 0) z) - W t s₁ (graphInclL (A 0) z) =
          - ∫ r in Ioc s₁ s₂,
              if hr : r ∈ Icc (0 : ℝ) T then
                W t r (operatorOnGraphL hA₀ (hA r hr) (hdom r hr) z)
              else 0)
    (z : GraphSpace (A 0)) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
    HasDerivWithinAt (fun r ↦ W t r (graphInclL (A 0) z))
      (-(W t s (operatorOnGraphL hA₀ (hA s ⟨hs.1, hs.2.trans htT⟩)
        (hdom s ⟨hs.1, hs.2.trans htT⟩) z))) (Icc (0 : ℝ) t) s := by
  obtain ⟨L, hL_nn, hLipA⟩ := hderiv.exists_opNorm_sub_le
  set MW : ℝ := C * Real.exp (|m| * T)
  have hMW_nn : 0 ≤ MW := mul_nonneg hC (Real.exp_nonneg _)
  let gExt : ℝ → H := fun r ↦
    let p := Set.projIcc (0 : ℝ) t ht0 r
    W t p.val (operatorOnGraphL hA₀ (hA p.val ⟨p.property.1, p.property.2.trans htT⟩)
      (hdom p.val ⟨p.property.1, p.property.2.trans htT⟩) z)
  have hgExt_cont : Continuous gExt := by
    rw [continuous_iff_continuousAt]
    intro r₀
    set p₀ := Set.projIcc (0 : ℝ) t ht0 r₀
    set hp₀T : p₀.val ∈ Icc (0 : ℝ) T := ⟨p₀.property.1, p₀.property.2.trans htT⟩
    set v₀ : H := operatorOnGraphL hA₀ (hA p₀.val hp₀T) (hdom p₀.val hp₀T) z
    have hproj_cont : Continuous (fun r ↦ (Set.projIcc (0 : ℝ) t ht0 r : ℝ)) :=
      continuous_subtypeVal.comp continuous_projIcc
    have hW_v0 : Continuous (fun r ↦ W t (Set.projIcc (0 : ℝ) t ht0 r : ℝ) v₀) :=
      (hW_cont v₀).comp_continuous (continuous_const.prodMk hproj_cont) fun r ↦
        let p := Set.projIcc (0 : ℝ) t ht0 r
        ⟨p.property.1, p.property.2, htT⟩
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hterm1 : Tendsto
        (fun r ↦ MW * (L * |(Set.projIcc (0 : ℝ) t ht0 r : ℝ) - p₀.val| * ‖z‖))
        (𝓝 r₀) (𝓝 0) := by
      have habs : Tendsto (fun r ↦ |(Set.projIcc (0 : ℝ) t ht0 r : ℝ) - p₀.val|) (𝓝 r₀) (𝓝 0) := by
        simpa only [p₀, sub_self, abs_zero] using
          (((hproj_cont.continuousAt (x := r₀)).tendsto.sub_const p₀.val).abs)
      simpa only [mul_zero, zero_mul] using ((habs.const_mul L).mul_const ‖z‖).const_mul MW
    have hterm2 : Tendsto (fun r ↦ ‖W t (Set.projIcc (0 : ℝ) t ht0 r : ℝ) v₀ - W t p₀.val v₀‖)
        (𝓝 r₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hW_v0.continuousAt.tendsto
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (by simpa only [add_zero] using hterm1.add hterm2)
    set p := Set.projIcc (0 : ℝ) t ht0 r
    set hpT : p.val ∈ Icc (0 : ℝ) T := ⟨p.property.1, p.property.2.trans htT⟩
    have hsplit : gExt r - gExt r₀ =
        W t p.val (operatorOnGraphL hA₀ (hA p.val hpT) (hdom p.val hpT) z - v₀) +
          (W t p.val v₀ - W t p₀.val v₀) := by
      simp only [gExt, p, p₀, v₀, map_sub]; abel
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    have hWbd : ‖W t p.val‖ ≤ MW :=
      (hW_norm t p.val p.property.1 p.property.2 htT).trans <|
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
          (mul_le_mul_of_nonneg_right (le_abs_self m) (sub_nonneg.mpr p.property.2)).trans
            (mul_le_mul_of_nonneg_left (by linarith [p.property.1]) (abs_nonneg m))) hC
    have hAdiff : ‖operatorOnGraphL hA₀ (hA p.val hpT) (hdom p.val hpT) z - v₀‖ ≤
        L * |p.val - p₀.val| * ‖z‖ :=
      (ContinuousLinearMap.le_opNorm
        (operatorOnGraphL hA₀ (hA p.val hpT) (hdom p.val hpT) -
          operatorOnGraphL hA₀ (hA p₀.val hp₀T) (hdom p₀.val hp₀T)) z).trans <|
        mul_le_mul_of_nonneg_right (hLipA p₀.val hp₀T p.val hpT) (norm_nonneg z)
    exact ((W t p.val).le_opNorm _).trans (mul_le_mul hWbd hAdiff (norm_nonneg _) hMW_nn)
  have hprim : HasDerivAt (fun r ↦ W t 0 (graphInclL (A 0) z) - ∫ u in (0 : ℝ)..r, gExt u)
      (-gExt s) s :=
    ((hasDerivAt_const s (W t 0 (graphInclL (A 0) z))).sub
      (intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 s)
        (hgExt_cont.stronglyMeasurableAtFilter volume (𝓝 s))
        hgExt_cont.continuousAt)).congr_deriv (zero_sub _)
  have hgExt_s : gExt s =
      W t s (operatorOnGraphL hA₀ (hA s ⟨hs.1, hs.2.trans htT⟩)
        (hdom s ⟨hs.1, hs.2.trans htT⟩) z) := by
    simp only [gExt, Set.projIcc_of_mem ht0 hs]
  rw [hgExt_s] at hprim
  have heq_Icc : EqOn (fun r ↦ W t r (graphInclL (A 0) z))
      (fun r ↦ W t 0 (graphInclL (A 0) z) - ∫ u in (0 : ℝ)..r, gExt u) (Icc (0 : ℝ) t) := by
    intro r hr
    have hint := hW_int z 0 r t le_rfl hr.1 hr.2 htT
    have hrew : (∫ u in (0 : ℝ)..r, gExt u) =
        ∫ u in Ioc (0 : ℝ) r,
          if hu : u ∈ Icc (0 : ℝ) T then
            W t u (operatorOnGraphL hA₀ (hA u hu) (hdom u hu) z)
          else 0 := by
      rw [intervalIntegral.integral_of_le hr.1]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hu_t : u ∈ Icc (0 : ℝ) t := ⟨hu.1.le, hu.2.trans hr.2⟩
      have hu_T : u ∈ Icc (0 : ℝ) T := ⟨hu_t.1, hu_t.2.trans htT⟩
      simp only [gExt, Set.projIcc_of_mem ht0 hu_t, hu_T, ↓reduceDIte]
    dsimp only
    rw [hrew]
    exact (sub_eq_iff_eq_add.mp hint).trans (neg_add_eq_sub _ _)
  exact hprim.hasDerivWithinAt.congr heq_Icc (heq_Icc hs)

/-! ### 4. Main Strong-Limit Existence Theorem -/

/-- Existence of the uniform strong limit `W(t, s)` of the uniform-mesh step evolution
approximations `stepEvolution hT.le S n t s` on `evolutionSimplex T`, satisfying the diagonal and
cocycle identities, Kato exponential growth bound, joint strong continuity, uniform strong
convergence, backward Bochner integral identity, and backward differentiability on
`GraphSpace (A 0)`. -/
theorem exists_strongLimit_stepEvolution {T C m : ℝ} (hT : 0 < T)
    {A : ℝ → H →ₗ.[ℝ] H}
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hgen : ∀ t (ht : t ∈ Icc (0 : ℝ) T), (S t ht).generator = A t)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (hstable : IsKatoStableFamily T S C m)
    (hderiv : HasLipschitzGeneratorDeriv T A hA₀ hA hdom) :
    ∃ W : ℝ → ℝ → (H →L[ℝ] H),
      (∀ t ∈ Icc (0 : ℝ) T, W t t = ContinuousLinearMap.id ℝ H) ∧
      (∀ t s r : ℝ, 0 ≤ r → r ≤ s → s ≤ t → t ≤ T → (W t s).comp (W s r) = W t r) ∧
      (∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ C * Real.exp (m * (t - s))) ∧
      (∀ x : H, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T)) ∧
      (∀ x : H, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t s : ℝ,
        0 ≤ s → s ≤ t → t ≤ T → ‖stepEvolution hT.le S n t s x - W t s x‖ ≤ ε) ∧
      (∀ (z : GraphSpace (A 0)) (s₁ s₂ t : ℝ), 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t → t ≤ T →
        W t s₂ (graphInclL (A 0) z) - W t s₁ (graphInclL (A 0) z) =
          - ∫ r in Ioc s₁ s₂,
              if hr : r ∈ Icc (0 : ℝ) T then
                W t r (operatorOnGraphL hA₀ (hA r hr) (hdom r hr) z)
              else 0) ∧
      (∀ (z : GraphSpace (A 0)) (t : ℝ), 0 ≤ t → ∀ (htT : t ≤ T),
        ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t),
          HasDerivWithinAt (fun r ↦ W t r (graphInclL (A 0) z))
            (-(W t s (operatorOnGraphL hA₀ (hA s ⟨hs.1, hs.2.trans htT⟩)
              (hdom s ⟨hs.1, hs.2.trans htT⟩) z))) (Icc (0 : ℝ) t) s) := by
  obtain ⟨W, hdiag, hcocycle, hnorm, hcont, hunif⟩ :=
    exists_strongLimit_ops hT hA₀ hA hgen hdom hstable hderiv
  have hC_nn : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans hstable.1
  have hint := fun z s₁ s₂ t hs₁ hs₁₂ hs₂t ht ↦
    strongLimit_backward_integral hT hA₀ hA hgen hdom hstable hderiv hunif z s₁ s₂ t
      hs₁ hs₁₂ hs₂t ht
  have hback := fun z t ht0 htT s hs ↦
    strongLimit_hasDerivWithinAt_backward hA₀ hA hdom hC_nn hderiv hnorm hcont hint z t ht0 htT s hs
  exact ⟨W, hdiag, hcocycle, hnorm, hcont, hunif, hint, hback⟩

end PaperLib.LinearEvolution
