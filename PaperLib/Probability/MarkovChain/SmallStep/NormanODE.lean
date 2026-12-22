module

public import PaperLib.Probability.MarkovChain.SmallStep.Defs
public import PaperLib.Probability.MarkovChain.SmallStep.Flow
public import PaperLib.Probability.MarkovChain.SmallStep.NormanVariance
public import PaperLib.Probability.MarkovChain.SmallStep.UniformReachability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Norman's ODE Approximation Theorem

This module proves Norman's (1972, Theorem 8.1.1) mean-ODE tracking, positive invariance,
convergence in probability, and local covariance approximation theorems in a separable real
Hilbert space $E$, building on `PaperLib.Probability.MarkovChain.SmallStep.NormanVariance`:

1. **Mean-ODE approximation and invariance** (`ProbabilityTheory.norman_mean_ode_approx`,
   `ProbabilityTheory.normanFlow_mem_of_norman`): adding `(a.1)` and `(b.3)`, the expected state
   $\mu_n(x)$ tracks $\varphi(n\theta, x)$ within $C\theta$ uniformly over $n\theta \le T$, and
   $I$ is positively invariant under $\varphi(t, \cdot)$ for all $t \ge 0$.
2. **Convergence in probability and covariance approximation**
   (`ProbabilityTheory.norman_approx_inProb`, `ProbabilityTheory.norman_cov_approx`): uniform
   convergence in probability of $X_n$ to $\varphi(T, x)$ as $\theta \to 0$ and $n\theta \to T$,
   and uniform local approximation of `smallStepCov` by the limiting covariance field $s$.

## Main declarations

* `ProbabilityTheory.norman_mean_ode_approx`: $O(\theta)$ deterministic mean-ODE tracking bound.
* `ProbabilityTheory.normanFlow_mem_of_norman`: positive invariance of $I$ under Norman's
  hypotheses.
* `ProbabilityTheory.norman_approx_inProb`: uniform convergence in probability to `normanFlow`.
* `ProbabilityTheory.norman_cov_approx`: uniform local approximation of `smallStepCov` by $s$.

## References

* Johann Bauer, Sheldon West, Eduardo Alonso, Mark Broom, *Mutation-Bias Learning in Games*,
  arXiv:2405.18190 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace ProbabilityTheory

section NormanHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem taylor_remainder_le_of_lipschitzOnWith {I : Set E} (hI_conv : Convex ℝ I)
    {w : E → E} {w' : E → E →L[ℝ] E} (hb1 : ∀ x ∈ I, HasFDerivWithinAt w (w' x) I x)
    {L : ℝ≥0} (hb3 : LipschitzOnWith L w' I) {x y : E} (hx : x ∈ I) (hy : y ∈ I) :
    ‖w y - w x - w' x (y - x)‖ ≤ (L : ℝ) * ‖y - x‖ ^ 2 := by
  have hseg : segment ℝ x y ⊆ I := hI_conv.segment_subset hx hy
  have hder : ∀ z ∈ segment ℝ x y, HasFDerivWithinAt w (w' z) (segment ℝ x y) z :=
    fun z hz ↦ (hb1 z (hseg hz)).mono hseg
  have hbound : ∀ z ∈ segment ℝ x y, ‖w' z - w' x‖ ≤ (L : ℝ) * ‖y - x‖ := by
    intro z hz
    have h1 : ‖w' z - w' x‖ ≤ (L : ℝ) * ‖z - x‖ := by
      simpa [dist_eq_norm] using hb3.dist_le_mul z (hseg hz) x hx
    have h2 : ‖z - x‖ ≤ ‖y - x‖ := norm_sub_le_of_mem_segment hz
    exact h1.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)
  have hmvt := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le' hder hbound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa [sq, mul_assoc] using hmvt

omit [CompleteSpace E] in
private theorem norm_w_le_of_norman {J : Set ℝ} (_hJ_sub : J ⊆ Set.Ioi 0)
    (hJ_ne : (𝓝[J] (0 : ℝ)).NeBot) {I : Set E} {I_θ : ℝ → Set E}
    (hIθ_sub : ∀ θ ∈ J, I_θ θ ⊆ I) (hIθ_ne : ∀ θ ∈ J, (I_θ θ).Nonempty)
    {κ : ℝ → Kernel E E} [∀ θ, IsMarkovKernel (κ θ)] {w : E → E} {B : ℝ≥0}
    (hw_lip : LipschitzOnWith B w I)
    (ha1 : ∀ x ∈ I, Tendsto (fun θ ↦ Metric.infDist x (I_θ θ)) (𝓝[J] (0 : ℝ)) (𝓝 0))
    {K_w θ_w : ℝ} (hKw : 0 ≤ K_w) (hθw : 0 < θ_w)
    (ha2 : ∀ θ ∈ J, θ < θ_w → ∀ x ∈ I_θ θ, ‖smallStepDrift (κ θ) θ x - w x‖ ≤ K_w * θ)
    {R θ_c : ℝ} (hθc : 0 < θ_c)
    (hc : ∀ θ ∈ J, θ < θ_c → ∀ x ∈ I_θ θ,
      Integrable (fun y ↦ ‖smallStepIncrement θ x y‖ ^ 3) (κ θ x) ∧
        smallStepThirdMoment (κ θ) θ x ≤ R)
    (y : E) (hy : y ∈ I) :
    ‖w y‖ ≤ R ^ (1 / 3 : ℝ) := by
  have : (𝓝[J] (0 : ℝ)).NeBot := hJ_ne
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := min (min θ_w θ_c) (ε / (3 * ((B : ℝ) + K_w + 1)))
  have hδ : 0 < δ := lt_min (lt_min hθw hθc) (div_pos hε (by positivity))
  have hev1 : ∀ᶠ θ in 𝓝[J] (0 : ℝ), θ < δ := nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  have hev2 : ∀ᶠ θ in 𝓝[J] (0 : ℝ), Metric.infDist y (I_θ θ) < ε / (3 * ((B : ℝ) + 1)) :=
    (ha1 y hy).eventually (Iio_mem_nhds (div_pos hε (by positivity)))
  have hev3 : ∀ᶠ θ in 𝓝[J] (0 : ℝ), θ ∈ J := eventually_mem_nhdsWithin
  obtain ⟨θ, hθ_lt, hdist_lt, hθJ⟩ := (hev1.and (hev2.and hev3)).exists
  have hθw_lt : θ < θ_w := hθ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hθc_lt : θ < θ_c := hθ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hθ_eps : θ < ε / (3 * ((B : ℝ) + K_w + 1)) := hθ_lt.trans_le (min_le_right _ _)
  obtain ⟨x, hx⟩ := (Metric.infDist_lt_iff (hIθ_ne θ hθJ)).1 hdist_lt
  rcases hc θ hθJ hθc_lt x hx.1 with ⟨h3, hR⟩
  have hw_x_theta : ‖smallStepDrift (κ θ) θ x‖ ≤ R ^ (1 / 3 : ℝ) :=
    norm_smallStepDrift_le h3 hR
  have hdrift : ‖smallStepDrift (κ θ) θ x - w x‖ ≤ K_w * θ := ha2 θ hθJ hθw_lt x hx.1
  have hlip_xy : ‖w y - w x‖ ≤ (B : ℝ) * dist y x := by
    simpa [dist_eq_norm] using hw_lip.dist_le_mul y hy x (hIθ_sub θ hθJ hx.1)
  have hB_term : (B : ℝ) * dist y x ≤ ε / 3 := by
    have hpos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
    calc
      (B : ℝ) * dist y x ≤ (B : ℝ) * (ε / (3 * ((B : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hx.2.le B.coe_nonneg
      _ = (ε / 3) * ((B : ℝ) / ((B : ℝ) + 1)) := by field_simp [hpos.ne']
      _ ≤ (ε / 3) * 1 := by
          gcongr
          rw [div_le_one hpos]
          linarith
      _ = ε / 3 := mul_one _
  have hK_term : K_w * θ ≤ ε / 3 := by
    have hpos : (0 : ℝ) < (B : ℝ) + K_w + 1 := by positivity
    calc
      K_w * θ ≤ K_w * (ε / (3 * ((B : ℝ) + K_w + 1))) :=
          mul_le_mul_of_nonneg_left hθ_eps.le hKw
      _ = (ε / 3) * (K_w / ((B : ℝ) + K_w + 1)) := by field_simp [hpos.ne']
      _ ≤ (ε / 3) * 1 := by
          gcongr
          rw [div_le_one hpos]
          linarith [B.coe_nonneg]
      _ = ε / 3 := mul_one _
  calc
    ‖w y‖ = ‖(w y - w x) + (w x - smallStepDrift (κ θ) θ x) + smallStepDrift (κ θ) θ x‖ := by
        congr 1
        abel
    _ ≤ ‖w y - w x‖ + ‖w x - smallStepDrift (κ θ) θ x‖ + ‖smallStepDrift (κ θ) θ x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (B : ℝ) * dist y x + K_w * θ + R ^ (1 / 3 : ℝ) := by
        gcongr
        simpa [norm_sub_rev] using hdrift
    _ ≤ ε / 3 + ε / 3 + R ^ (1 / 3 : ℝ) := by linarith
    _ ≤ R ^ (1 / 3 : ℝ) + ε := by linarith

end NormanHelpers

section NormanMain

private theorem le_exp_of_recurrence {a : ℕ → ℝ} {α β : ℝ} (ha0 : 0 ≤ a 0)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hrec : ∀ k, a (k + 1) ≤ (1 + α) * a k + β) (n : ℕ) :
    a n ≤ (a 0 + (n : ℝ) * β) * Real.exp ((n : ℝ) * α) := by
  have h := discrete_gronwall (u := a) (c := fun _ ↦ α) (b := fun _ ↦ β) (n₀ := 0)
    ha0 (fun k _ ↦ hrec k) (fun _ _ ↦ hα) (fun _ _ ↦ hβ) (Nat.zero_le n)
  simpa [Finset.sum_const, nsmul_eq_mul] using h

/-- **Norman's Mean-ODE Approximation**: under conditions `(a.1)`–`(a.2)`, `(b.1)`–`(b.3)`, and
`(c)`, the expected state $\mu_n(x)$ tracks the projected flow $\varphi(n\theta, x)$ within
$C\theta$ uniformly in $x \in I_\theta$ and $n\theta \le T$. -/
theorem norman_mean_ode_approx
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (J : Set ℝ) (hJ_sub : J ⊆ Set.Ioi 0) (hJ_ne : (𝓝[J] (0 : ℝ)).NeBot)
    (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I) (hI_conv : Convex ℝ I)
    (I_θ : ℝ → Set E) (hIθ_sub : ∀ θ ∈ J, I_θ θ ⊆ I)
    (hIθ_ne : ∀ θ ∈ J, (I_θ θ).Nonempty)
    (hIθ_meas : ∀ θ ∈ J, MeasurableSet (I_θ θ))
    (κ : ℝ → Kernel E E) [∀ θ, IsMarkovKernel (κ θ)]
    (hκ_supp : ∀ θ ∈ J, ∀ x ∈ I_θ θ, ∀ᵐ y ∂(κ θ x), y ∈ I_θ θ)
    (w : E → E) (w' : E → E →L[ℝ] E)
    (ha1 : ∀ x ∈ I, Tendsto (fun θ ↦ Metric.infDist x (I_θ θ)) (𝓝[J] (0 : ℝ)) (𝓝 0))
    (ha2 : ∃ K_w ≥ 0, ∃ θ_w > 0, ∀ θ ∈ J, θ < θ_w → ∀ x ∈ I_θ θ,
      ‖smallStepDrift (κ θ) θ x - w x‖ ≤ K_w * θ)
    (hb1 : ∀ x ∈ I, HasFDerivWithinAt w (w' x) I x)
    (hb2 : ∃ B : ℝ≥0, ∀ x ∈ I, ‖w' x‖₊ ≤ B)
    (hb3 : ∃ L : ℝ≥0, LipschitzOnWith L w' I)
    (hc : ∃ R : ℝ, ∃ θ_c > 0, ∀ θ ∈ J, θ < θ_c → ∀ x ∈ I_θ θ,
      Integrable (fun y ↦ ‖smallStepIncrement θ x y‖ ^ 3) (κ θ x) ∧
        smallStepThirdMoment (κ θ) θ x ≤ R)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∃ θ₀ > 0, ∀ θ ∈ J, θ < θ₀ → ∀ x ∈ I_θ θ, ∀ n : ℕ, (n : ℝ) * θ ≤ T →
      ‖smallStepMean (κ θ) n x -
          normanFlow I hI_ne hI_closed hI_conv w
            ⟨hb2.choose, hI_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hb1 hb2.choose_spec⟩
            ((n : ℝ) * θ) x‖ ≤ C * θ := by
  have hb2_orig := hb2
  obtain ⟨K_w, hKw, θ_w, hθw, ha2'⟩ := ha2
  obtain ⟨B, hb2'⟩ := hb2
  obtain ⟨L, hb3'⟩ := hb3
  obtain ⟨R, θ_c, hθc, hc'⟩ := hc
  have hw_lip : LipschitzOnWith B w I :=
    hI_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hb1 hb2'
  let hw_ex : ∃ B₀ : ℝ≥0, LipschitzOnWith B₀ w I := ⟨B, hw_lip⟩
  have hw_bdd : ∀ y ∈ I, ‖w y‖ ≤ R ^ (1 / 3 : ℝ) :=
    norm_w_le_of_norman hJ_sub hJ_ne hIθ_sub hIθ_ne hw_lip ha1 hKw hθw ha2' hθc hc'
  obtain ⟨C_A, hCA, θ_A, hθA, hvar⟩ := norman_variance_bound J hJ_sub I hI_closed hI_conv
    I_θ hIθ_sub hIθ_meas κ hκ_supp w w' ⟨K_w, hKw, θ_w, hθw, ha2'⟩ hb1 ⟨B, hb2'⟩
    ⟨R, θ_c, hθc, hc'⟩ T hT
  let M_w : ℝ := max (R ^ (1 / 3 : ℝ)) 0
  have hMw : 0 ≤ M_w := le_max_right _ _
  let C₁ : ℝ := (L : ℝ) * C_A + K_w + (B : ℝ) * M_w
  let C_B : ℝ := T * C₁ * Real.exp (T * (B : ℝ))
  have hC₁ : 0 ≤ C₁ := by positivity
  have hCB : 0 ≤ C_B := by positivity
  let θ₀ : ℝ := min θ_A (min θ_w θ_c)
  refine ⟨C_B, hCB, θ₀, lt_min hθA (lt_min hθw hθc), ?_⟩
  intro θ hθJ hθ_lt x hx n hnT
  have hθ_pos : 0 < θ := hJ_sub hθJ
  have hθA_lt : θ < θ_A := hθ_lt.trans_le (min_le_left _ _)
  have hθw_lt : θ < θ_w := hθ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hθc_lt : θ < θ_c := hθ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac x) (κ θ)
  let φ : ℝ → E := fun t ↦ normanFlow I hI_ne hI_closed hI_conv w hw_ex t x
  let e : ℕ → ℝ :=
    fun k ↦ if (k : ℝ) * θ ≤ T then ‖smallStepMean (κ θ) k x - φ ((k : ℝ) * θ)‖ else 0
  have he_rec : ∀ k : ℕ, e (k + 1) ≤ (1 + (B : ℝ) * θ) * e k + C₁ * θ ^ 2 := by
    intro k
    by_cases hk1 : ((k + 1 : ℕ) : ℝ) * θ ≤ T
    · have hk : (k : ℝ) * θ ≤ T := by
        have hk_le : (k : ℝ) * θ ≤ ((k + 1 : ℕ) : ℝ) * θ := by
          gcongr
          exact_mod_cast Nat.le_succ k
        exact hk_le.trans hk1
      simp only [e, hk1, hk, ↓reduceIte]
      have : IsMarkovKernel (κ θ ^ k) := isMarkovKernel_pow (κ θ) k
      rcases hvar θ hθJ hθA_lt x hx k hk with ⟨h1_k, _, hm_k_mem, hvar_k⟩
      rcases hvar θ hθJ hθA_lt x hx (k + 1) hk1 with ⟨h1_succ, _, _, _⟩
      let m_k := smallStepMean (κ θ) k x
      let m_succ := smallStepMean (κ θ) (k + 1) x
      let y_k := φ ((k : ℝ) * θ)
      let y_succ := φ (((k + 1 : ℕ) : ℝ) * θ)
      let ν_k := ((κ θ) ^ k) x
      have hae_S : ∀ᵐ u ∂ν_k, u ∈ I_θ θ :=
        (markovChain_ae_mem_of_pres (κ θ) (hIθ_meas θ hθJ) (hκ_supp θ hθJ) hx).1 k
      have hmap_k : P.map (fun ω ↦ ω k) = ν_k := by
        rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
      have hm_k_ν : m_k = ∫ u, u ∂ν_k := by
        change smallStepMean (κ θ) k x = ∫ u, u ∂ν_k
        have hm_eq : ∫ u, id u ∂(P.map (fun ω : ℕ → E ↦ ω k)) = ∫ ω, ω k ∂P :=
          integral_map (measurable_pi_apply k).aemeasurable continuous_id.aestronglyMeasurable
        rw [smallStepMean_def, ← hmap_k]
        exact hm_eq.symm
      have h1_ν : Integrable (fun u : E ↦ u) ν_k := by
        have h1_map : Integrable (id : E → E) (P.map (fun ω : ℕ → E ↦ ω k)) :=
          (integrable_map_measure continuous_id.aestronglyMeasurable
            (measurable_pi_apply k).aemeasurable).2 h1_k
        rwa [← hmap_k]
      let f_vk : E → ℝ := fun u ↦ ‖u - m_k‖ ^ 2
      have hf_vk_cont : Continuous f_vk := by
        dsimp [f_vk]
        fun_prop
      have hvar_ν : ∫ u, f_vk u ∂ν_k = smallStepVar (κ θ) k x := by
        have hv_eq : ∫ u, f_vk u ∂(P.map (fun ω : ℕ → E ↦ ω k)) = ∫ ω, f_vk (ω k) ∂P :=
          integral_map (measurable_pi_apply k).aemeasurable hf_vk_cont.aestronglyMeasurable
        rw [smallStepVar_def, ← hmap_k]
        simpa [f_vk, m_k] using hv_eq
      have hvar_int_ν : Integrable f_vk ν_k := by
        have hv_map : Integrable f_vk (P.map (fun ω : ℕ → E ↦ ω k)) :=
          (integrable_map_measure hf_vk_cont.aestronglyMeasurable
            (measurable_pi_apply k).aemeasurable).2 (hvar θ hθJ hθA_lt x hx k hk).2.1
        rwa [← hmap_k]
      have hpair_law : P.map (fun ω ↦ (ω k, ω (k + 1))) = ν_k ⊗ₘ κ θ := by
        rw [TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.markovChainLaw_map_eval,
          Measure.dirac_bind (Kernel.measurable _)]
      have hpair_meas : Measurable fun ω : ℕ → E ↦ (ω k, ω (k + 1)) :=
        (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
      have hdiff_P : Integrable (fun ω ↦ ω (k + 1) - ω k) P := h1_succ.sub h1_k
      have hdiff_cont : Continuous fun p : E × E ↦ p.2 - p.1 := by fun_prop
      have hdiff_int : Integrable (fun p : E × E ↦ p.2 - p.1) (ν_k ⊗ₘ κ θ) := by
        rw [← hpair_law]
        exact (integrable_map_measure hdiff_cont.stronglyMeasurable.aestronglyMeasurable
          hpair_meas.aemeasurable).2 hdiff_P
      have hm_diff_eq : m_succ - m_k = θ • ∫ u, smallStepDrift (κ θ) θ u ∂ν_k := by
        calc
          m_succ - m_k = ∫ ω, (ω (k + 1) - ω k) ∂P := by
              change smallStepMean (κ θ) (k + 1) x - smallStepMean (κ θ) k x = _
              rw [smallStepMean_def, smallStepMean_def, ← integral_sub h1_succ h1_k]
          _ = ∫ p : E × E, (p.2 - p.1) ∂(P.map (fun ω ↦ (ω k, ω (k + 1)))) := by
              rw [integral_map hpair_meas.aemeasurable
                hdiff_cont.stronglyMeasurable.aestronglyMeasurable]
          _ = ∫ p : E × E, (p.2 - p.1) ∂(ν_k ⊗ₘ κ θ) := by rw [hpair_law]
          _ = ∫ u, ∫ y, (y - u) ∂(κ θ u) ∂ν_k := Measure.integral_compProd hdiff_int
          _ = ∫ u, θ • smallStepDrift (κ θ) θ u ∂ν_k := by
              refine integral_congr_ae ?_
              filter_upwards [hae_S] with u _
              rw [smallStepDrift_def, ← integral_smul]
              refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
              exact (smul_smallStepIncrement hθ_pos.ne' u y).symm
          _ = θ • ∫ u, smallStepDrift (κ θ) θ u ∂ν_k := integral_smul θ _
      have h_drift_int : Integrable (fun u ↦ smallStepDrift (κ θ) θ u) ν_k := by
        have hcomp : Integrable (fun u ↦ ∫ y, (y - u) ∂(κ θ u)) ν_k := hdiff_int.integral_compProd
        have hsm : Integrable (fun u ↦ θ⁻¹ • ∫ y, (y - u) ∂(κ θ u)) ν_k := hcomp.smul θ⁻¹
        refine hsm.congr ?_
        filter_upwards [hae_S] with u _
        rw [smallStepDrift_def, ← integral_smul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp
        rw [smallStepIncrement_apply]
      have h_wu_int : Integrable w ν_k := by
        have hsub : Integrable (fun u ↦ u - m_k) ν_k := h1_ν.sub (integrable_const m_k)
        have hmeas_w : AEStronglyMeasurable w ν_k := by
          have hcont_proj :
              Continuous (w ∘ GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv) :=
            (lipschitzWith_comp_hilbertProjection I hI_ne hI_closed hI_conv hw_lip).continuous
          refine hcont_proj.aestronglyMeasurable.congr ?_
          filter_upwards [hae_S] with u hu
          simp [GameTheory.hilbertProjection_eq_self hI_ne hI_closed.isComplete hI_conv
            (hIθ_sub θ hθJ hu)]
        refine ((hsub.norm.const_mul (B : ℝ)).add (integrable_const ‖w m_k‖)).mono' hmeas_w ?_
        filter_upwards [hae_S] with u hu
        simp only [Pi.add_apply]
        have htri : ‖w u‖ ≤ ‖w u - w m_k‖ + ‖w m_k‖ := by
          calc
            ‖w u‖ = ‖(w u - w m_k) + w m_k‖ := by abel_nf
            _ ≤ ‖w u - w m_k‖ + ‖w m_k‖ := norm_add_le _ _
        have hlip_um : ‖w u - w m_k‖ ≤ (B : ℝ) * ‖u - m_k‖ := by
          simpa [dist_eq_norm] using hw_lip.dist_le_mul u (hIθ_sub θ hθJ hu) m_k hm_k_mem
        linarith
      have h_lin_int : Integrable (fun u ↦ w' m_k (u - m_k)) ν_k :=
        (w' m_k).integrable_comp (h1_ν.sub (integrable_const m_k))
      have h_lin_zero : ∫ u, w' m_k (u - m_k) ∂ν_k = 0 := by
        have h0 : ∫ u, (u - m_k) ∂ν_k = 0 := by
          rw [integral_sub h1_ν (integrable_const m_k), integral_const, ← hm_k_ν]
          simp [measureReal_def]
        have hsub_id : Integrable (fun u : E ↦ u - m_k) ν_k := h1_ν.sub (integrable_const m_k)
        have hcomm : ∫ u, w' m_k (u - m_k) ∂ν_k = (w' m_k) (∫ u, u - m_k ∂ν_k) :=
          (w' m_k).integral_comp_comm hsub_id
        rw [hcomm, h0, map_zero]
      have hm_taylor : ‖m_succ - (m_k + θ • w m_k)‖ ≤ ((L : ℝ) * C_A + K_w) * θ ^ 2 := by
        have hm_eq : m_succ - (m_k + θ • w m_k) =
            θ • ∫ u, ((w u - w m_k - w' m_k (u - m_k)) +
              (smallStepDrift (κ θ) θ u - w u)) ∂ν_k := by
          have hint_wm : ∫ _ : E, w m_k ∂ν_k = w m_k := by simp [measureReal_def]
          have hsub_wu : Integrable (fun u ↦ w u - w m_k) ν_k :=
            h_wu_int.sub (integrable_const (w m_k))
          have hsub_int : Integrable (fun u ↦ w u - w m_k - w' m_k (u - m_k)) ν_k :=
            hsub_wu.sub h_lin_int
          have hdrift_sub_int : Integrable (fun u ↦ smallStepDrift (κ θ) θ u - w u) ν_k :=
            h_drift_int.sub h_wu_int
          rw [integral_add hsub_int hdrift_sub_int, integral_sub hsub_wu h_lin_int,
            h_lin_zero, sub_zero, integral_sub h_wu_int (integrable_const _), hint_wm,
            integral_sub h_drift_int h_wu_int,
            show m_succ - (m_k + θ • w m_k) = (m_succ - m_k) - θ • w m_k by abel, hm_diff_eq,
            ← smul_sub]
          congr 1
          abel
        rw [hm_eq, norm_smul, Real.norm_of_nonneg hθ_pos.le]
        have h_ae_bound : ∀ᵐ u ∂ν_k,
            ‖(w u - w m_k - w' m_k (u - m_k)) + (smallStepDrift (κ θ) θ u - w u)‖ ≤
              (L : ℝ) * f_vk u + K_w * θ := by
          filter_upwards [hae_S] with u hu
          have htay := taylor_remainder_le_of_lipschitzOnWith hI_conv hb1 hb3'
            hm_k_mem (hIθ_sub θ hθJ hu)
          have hdw := ha2' θ hθJ hθw_lt u hu
          exact (norm_add_le _ _).trans (add_le_add htay hdw)
        have h_int_bound : ‖∫ u, ((w u - w m_k - w' m_k (u - m_k)) +
            (smallStepDrift (κ θ) θ u - w u)) ∂ν_k‖ ≤
            ∫ u, ((L : ℝ) * f_vk u + K_w * θ) ∂ν_k := by
          have hsub_int : Integrable (fun u ↦ (w u - w m_k - w' m_k (u - m_k)) +
              (smallStepDrift (κ θ) θ u - w u)) ν_k :=
            ((h_wu_int.sub (integrable_const _)).sub h_lin_int).add (h_drift_int.sub h_wu_int)
          refine (norm_integral_le_integral_norm _).trans ?_
          exact integral_mono_ae hsub_int.norm
            ((hvar_int_ν.const_mul (L : ℝ)).add (integrable_const _)) h_ae_bound
        rw [integral_add (hvar_int_ν.const_mul (L : ℝ)) (integrable_const _), integral_const_mul,
          integral_const, hvar_ν] at h_int_bound
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h_int_bound
        have h_final : (L : ℝ) * smallStepVar (κ θ) k x + K_w * θ ≤ ((L : ℝ) * C_A + K_w) * θ := by
          have h1 : (L : ℝ) * smallStepVar (κ θ) k x ≤ (L : ℝ) * (C_A * θ) :=
            mul_le_mul_of_nonneg_left hvar_k L.coe_nonneg
          linarith
        calc
          θ * ‖∫ u, ((w u - w m_k - w' m_k (u - m_k)) +
              (smallStepDrift (κ θ) θ u - w u)) ∂ν_k‖
              ≤ θ * (((L : ℝ) * C_A + K_w) * θ) :=
                mul_le_mul_of_nonneg_left (h_int_bound.trans h_final) hθ_pos.le
          _ = ((L : ℝ) * C_A + K_w) * θ ^ 2 := by ring
      let projI : E → E := GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv
      have hy_taylor : ‖y_succ - (y_k + θ • w (projI y_k))‖ ≤ (B : ℝ) * M_w * θ ^ 2 := by
        let t_k : ℝ := (k : ℝ) * θ
        let t_succ : ℝ := ((k + 1 : ℕ) : ℝ) * θ
        have ht_diff : t_succ - t_k = θ := by
          dsimp [t_k, t_succ]
          push_cast
          ring
        let v₀ := w (projI y_k)
        have hint_sub : y_succ - y_k = ∫ τ in t_k..t_succ, w (projI (φ τ)) :=
          normanFlow_sub_eq_integral I hI_ne hI_closed hI_conv w hw_ex x t_k t_succ
        have hcont_vf : Continuous fun τ ↦ w (projI (φ τ)) :=
          (lipschitzWith_comp_hilbertProjection I hI_ne hI_closed hI_conv hw_lip).continuous.comp
            (continuous_normanFlow_apply I hI_ne hI_closed hI_conv w hw_ex x)
        have hvf_bound : ∀ τ : ℝ, ‖w (projI (φ τ))‖ ≤ M_w :=
          fun τ ↦ (hw_bdd _
            (GameTheory.hilbertProjection_mem I hI_ne hI_closed.isComplete hI_conv (φ τ))).trans
            (le_max_left _ _)
        have hφ_lip : ∀ τ ∈ uIoc t_k t_succ, ‖φ τ - y_k‖ ≤ M_w * θ := by
          intro τ hτ
          have hτ' : τ ∈ Icc t_k t_succ := by
            have := uIoc_subset_uIcc hτ
            rwa [uIcc_of_le (by linarith)] at this
          rw [show y_k = φ t_k from rfl,
            normanFlow_sub_eq_integral I hI_ne hI_closed hI_conv w hw_ex x t_k τ]
          have h1 : ‖∫ s in t_k..τ, w (projI (φ s))‖ ≤ M_w * |τ - t_k| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ hvf_bound s
          have hlen : |τ - t_k| ≤ θ := by
            rw [abs_of_nonneg (sub_nonneg.2 hτ'.1)]
            linarith [hτ'.2]
          exact h1.trans (mul_le_mul_of_nonneg_left hlen hMw)
        have hvf_diff : ∀ τ ∈ uIoc t_k t_succ, ‖w (projI (φ τ)) - v₀‖ ≤ (B : ℝ) * M_w * θ := by
          intro τ hτ
          have h1 : ‖w (projI (φ τ)) - v₀‖ ≤ (B : ℝ) * ‖φ τ - y_k‖ := by
            simpa [dist_eq_norm] using
              (lipschitzWith_comp_hilbertProjection I hI_ne hI_closed hI_conv hw_lip).dist_le_mul
                (φ τ) y_k
          exact h1.trans (by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hφ_lip τ hτ) B.coe_nonneg)
        have h_eq : y_succ - (y_k + θ • v₀) = ∫ τ in t_k..t_succ, (w (projI (φ τ)) - v₀) := by
          have hconst : θ • v₀ = ∫ _ in t_k..t_succ, v₀ := by
            simp [intervalIntegral.integral_const, ht_diff]
          rw [show y_succ - (y_k + θ • v₀) = (y_succ - y_k) - θ • v₀ by abel, hint_sub, hconst,
            ← intervalIntegral.integral_sub (hcont_vf.intervalIntegrable _ _)
              intervalIntegrable_const]
        rw [h_eq]
        have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const hvf_diff
        rw [ht_diff, abs_of_pos hθ_pos] at hbnd
        exact hbnd.trans_eq (by ring)
      have hw_diff : ‖w m_k - w (projI y_k)‖ ≤ (B : ℝ) * ‖m_k - y_k‖ := by
        have hm_proj : m_k = projI m_k :=
          (GameTheory.hilbertProjection_eq_self hI_ne hI_closed.isComplete hI_conv hm_k_mem).symm
        calc
          ‖w m_k - w (projI y_k)‖ = ‖w (projI m_k) - w (projI y_k)‖ := by rw [← hm_proj]
          _ ≤ (B : ℝ) * ‖m_k - y_k‖ := by
              simpa [dist_eq_norm] using
                (lipschitzWith_comp_hilbertProjection I hI_ne hI_closed hI_conv hw_lip).dist_le_mul
                  m_k y_k
      have hsplit : m_succ - y_succ =
          (m_k - y_k) + θ • (w m_k - w (projI y_k)) + (m_succ - (m_k + θ • w m_k)) -
            (y_succ - (y_k + θ • w (projI y_k))) := by
        simp only [smul_sub]
        abel
      rw [hsplit]
      have hnorm1 : ‖(m_k - y_k) + θ • (w m_k - w (projI y_k))‖ ≤
          (1 + (B : ℝ) * θ) * ‖m_k - y_k‖ := by
        calc
          ‖(m_k - y_k) + θ • (w m_k - w (projI y_k))‖
              ≤ ‖m_k - y_k‖ + ‖θ • (w m_k - w (projI y_k))‖ := norm_add_le _ _
          _ = ‖m_k - y_k‖ + θ * ‖w m_k - w (projI y_k)‖ := by
                rw [norm_smul, Real.norm_of_nonneg hθ_pos.le]
          _ ≤ ‖m_k - y_k‖ + θ * ((B : ℝ) * ‖m_k - y_k‖) := by gcongr
          _ = (1 + (B : ℝ) * θ) * ‖m_k - y_k‖ := by ring
      calc
        ‖m_k - y_k + θ • (w m_k - w (projI y_k)) + (m_succ - (m_k + θ • w m_k)) -
            (y_succ - (y_k + θ • w (projI y_k)))‖
            ≤ ‖m_k - y_k + θ • (w m_k - w (projI y_k)) + (m_succ - (m_k + θ • w m_k))‖ +
                ‖y_succ - (y_k + θ • w (projI y_k))‖ := norm_sub_le _ _
        _ ≤ ‖m_k - y_k + θ • (w m_k - w (projI y_k))‖ + ‖m_succ - (m_k + θ • w m_k)‖ +
              ‖y_succ - (y_k + θ • w (projI y_k))‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (1 + (B : ℝ) * θ) * ‖m_k - y_k‖ + ((L : ℝ) * C_A + K_w) * θ ^ 2 +
              (B : ℝ) * M_w * θ ^ 2 := add_le_add (add_le_add hnorm1 hm_taylor) hy_taylor
        _ = (1 + (B : ℝ) * θ) * ‖m_k - y_k‖ + C₁ * θ ^ 2 := by dsimp [C₁]; ring
    · simp only [e, hk1, ↓reduceIte]
      have h0 : 0 ≤ (1 + (B : ℝ) * θ) * e k := by
        refine mul_nonneg (by positivity) ?_
        dsimp [e]
        split_ifs <;> simp [norm_nonneg]
      linarith [mul_nonneg hC₁ (sq_nonneg θ)]
  have he0 : e 0 = 0 := by simp [e, hT, φ]
  have hgron := le_exp_of_recurrence (a := e) (by simp [he0]) (mul_nonneg B.coe_nonneg hθ_pos.le)
    (mul_nonneg hC₁ (sq_nonneg θ)) he_rec n
  rw [he0, zero_add] at hgron
  have he_n : e n = ‖smallStepMean (κ θ) n x - φ ((n : ℝ) * θ)‖ := by
    simp only [e, ite_eq_left_iff, not_le]
    intro hbad
    exact absurd hnT (not_le_of_gt hbad)
  rw [← he_n]
  have hexp : Real.exp ((n : ℝ) * ((B : ℝ) * θ)) ≤ Real.exp (T * (B : ℝ)) := by
    rw [Real.exp_le_exp]
    have heq : (n : ℝ) * ((B : ℝ) * θ) = ((n : ℝ) * θ) * (B : ℝ) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hnT B.coe_nonneg
  calc
    e n ≤ ((n : ℝ) * (C₁ * θ ^ 2)) * Real.exp ((n : ℝ) * ((B : ℝ) * θ)) := hgron
    _ ≤ ((n : ℝ) * (C₁ * θ ^ 2)) * Real.exp (T * (B : ℝ)) := by gcongr
    _ = (((n : ℝ) * θ) * C₁ * Real.exp (T * (B : ℝ))) * θ := by ring
    _ ≤ (T * C₁ * Real.exp (T * (B : ℝ))) * θ := by gcongr
    _ = C_B * θ := rfl

/-- Positive invariance of $I$ under `normanFlow` under Norman's hypotheses, obtained by passing
to the limit from `smallStepMean` along `norman_mean_ode_approx`. -/
theorem normanFlow_mem_of_norman
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (J : Set ℝ) (hJ_sub : J ⊆ Set.Ioi 0) (hJ_ne : (𝓝[J] (0 : ℝ)).NeBot)
    (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I) (hI_conv : Convex ℝ I)
    (I_θ : ℝ → Set E) (hIθ_sub : ∀ θ ∈ J, I_θ θ ⊆ I)
    (hIθ_ne : ∀ θ ∈ J, (I_θ θ).Nonempty)
    (hIθ_meas : ∀ θ ∈ J, MeasurableSet (I_θ θ))
    (κ : ℝ → Kernel E E) [∀ θ, IsMarkovKernel (κ θ)]
    (hκ_supp : ∀ θ ∈ J, ∀ x ∈ I_θ θ, ∀ᵐ y ∂(κ θ x), y ∈ I_θ θ)
    (w : E → E) (w' : E → E →L[ℝ] E)
    (ha1 : ∀ x ∈ I, Tendsto (fun θ ↦ Metric.infDist x (I_θ θ)) (𝓝[J] (0 : ℝ)) (𝓝 0))
    (ha2 : ∃ K_w ≥ 0, ∃ θ_w > 0, ∀ θ ∈ J, θ < θ_w → ∀ x ∈ I_θ θ,
      ‖smallStepDrift (κ θ) θ x - w x‖ ≤ K_w * θ)
    (hb1 : ∀ x ∈ I, HasFDerivWithinAt w (w' x) I x)
    (hb2 : ∃ B : ℝ≥0, ∀ x ∈ I, ‖w' x‖₊ ≤ B)
    (hb3 : ∃ L : ℝ≥0, LipschitzOnWith L w' I)
    (hc : ∃ R : ℝ, ∃ θ_c > 0, ∀ θ ∈ J, θ < θ_c → ∀ x ∈ I_θ θ,
      Integrable (fun y ↦ ‖smallStepIncrement θ x y‖ ^ 3) (κ θ x) ∧
        smallStepThirdMoment (κ θ) θ x ≤ R)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ I) :
    normanFlow I hI_ne hI_closed hI_conv w
      ⟨hb2.choose, hI_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hb1 hb2.choose_spec⟩
      t x ∈ I := by
  have : (𝓝[J] (0 : ℝ)).NeBot := hJ_ne
  have hB_lip : LipschitzOnWith hb2.choose w I :=
    hI_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hb1 hb2.choose_spec
  let hw_ex : ∃ B₀ : ℝ≥0, LipschitzOnWith B₀ w I := ⟨hb2.choose, hB_lip⟩
  let φ : ℝ → E → E := normanFlow I hI_ne hI_closed hI_conv w hw_ex
  obtain ⟨K_w, hKw, θ_w, hθw, ha2'⟩ := ha2
  obtain ⟨R, θ_c, hθc, hc'⟩ := hc
  have hw_bdd : ∀ y ∈ I, ‖w y‖ ≤ R ^ (1 / 3 : ℝ) :=
    norm_w_le_of_norman hJ_sub hJ_ne hIθ_sub hIθ_ne hB_lip ha1 hKw hθw ha2' hθc hc'
  obtain ⟨C_A, _, θ_A, hθA, hvar⟩ := norman_variance_bound J hJ_sub I hI_closed hI_conv
    I_θ hIθ_sub hIθ_meas κ hκ_supp w w' ⟨K_w, hKw, θ_w, hθw, ha2'⟩ hb1 hb2
    ⟨R, θ_c, hθc, hc'⟩ (t + 1) (by linarith)
  obtain ⟨C_B, hCB, θ_B, hθB, hmean⟩ := norman_mean_ode_approx J hJ_sub hJ_ne I hI_ne hI_closed
    hI_conv I_θ hIθ_sub hIθ_ne hIθ_meas κ hκ_supp w w' ha1 ⟨K_w, hKw, θ_w, hθw, ha2'⟩
    hb1 hb2 hb3 ⟨R, θ_c, hθc, hc'⟩ (t + 1) (by linarith)
  have h_inf_zero : Metric.infDist (φ t x) I ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let M_w : ℝ := max (R ^ (1 / 3 : ℝ)) 0
    have hMw : 0 ≤ M_w := le_max_right _ _
    let expB : ℝ := Real.exp ((hb2.choose : ℝ) * |t|)
    let δ : ℝ := min 1 (min θ_A (min θ_B (ε / (3 * (C_B + M_w + 1)))))
    have hδ : 0 < δ := lt_min zero_lt_one (lt_min hθA (lt_min hθB (div_pos hε (by positivity))))
    have hev1 : ∀ᶠ θ in 𝓝[J] (0 : ℝ), θ < δ := nhdsWithin_le_nhds (Iio_mem_nhds hδ)
    have hev2 : ∀ᶠ θ in 𝓝[J] (0 : ℝ), Metric.infDist x (I_θ θ) < ε / (3 * (expB + 1)) :=
      (ha1 x hx).eventually (Iio_mem_nhds (div_pos hε (by positivity)))
    have hev3 : ∀ᶠ θ in 𝓝[J] (0 : ℝ), θ ∈ J := eventually_mem_nhdsWithin
    obtain ⟨θ, hθ_lt, hdist_lt, hθJ⟩ := (hev1.and (hev2.and hev3)).exists
    have hθ_pos : 0 < θ := hJ_sub hθJ
    have hθA_lt : θ < θ_A := hθ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hθB_lt : θ < θ_B :=
      hθ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hθ_eps : θ < ε / (3 * (C_B + M_w + 1)) :=
      hθ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨x_θ, hx_θ⟩ := (Metric.infDist_lt_iff (hIθ_ne θ hθJ)).1 hdist_lt
    let n : ℕ := Nat.floor (t / θ)
    have hn_le : (n : ℝ) * θ ≤ t := by
      have h1 : (n : ℝ) ≤ t / θ := Nat.floor_le (div_nonneg ht hθ_pos.le)
      exact (mul_le_mul_of_nonneg_right h1 hθ_pos.le).trans_eq (div_mul_cancel₀ t hθ_pos.ne')
    have ht_lt : t < ((n : ℝ) + 1) * θ := by
      have h1 : t / θ < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / θ)
      exact (div_mul_cancel₀ t hθ_pos.ne').symm.trans_lt (mul_lt_mul_of_pos_right h1 hθ_pos)
    have hn_T : (n : ℝ) * θ ≤ t + 1 := by linarith
    have hm_mem : smallStepMean (κ θ) n x_θ ∈ I :=
      (hvar θ hθJ hθA_lt x_θ hx_θ.1 n hn_T).2.2.1
    have h1 : ‖smallStepMean (κ θ) n x_θ - φ ((n : ℝ) * θ) x_θ‖ ≤ C_B * θ :=
      hmean θ hθJ hθB_lt x_θ hx_θ.1 n hn_T
    have h2 : ‖φ ((n : ℝ) * θ) x_θ - φ t x_θ‖ ≤ M_w * θ := by
      rw [show φ ((n : ℝ) * θ) x_θ - φ t x_θ = -(φ t x_θ - φ ((n : ℝ) * θ) x_θ) by abel,
        norm_neg, normanFlow_sub_eq_integral]
      have hb : ‖∫ τ in ((n : ℝ) * θ)..t, w (GameTheory.hilbertProjection I hI_ne
            hI_closed.isComplete hI_conv (φ τ x_θ))‖ ≤ M_w * |t - (n : ℝ) * θ| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦
          (hw_bdd _
            (GameTheory.hilbertProjection_mem I hI_ne hI_closed.isComplete hI_conv _)).trans
            (le_max_left _ _)
      have hlen : |t - (n : ℝ) * θ| ≤ θ := by
        rw [abs_of_nonneg (sub_nonneg.2 hn_le)]
        linarith
      exact hb.trans (mul_le_mul_of_nonneg_left hlen hMw)
    have h3 : ‖φ t x_θ - φ t x‖ ≤ expB * dist x_θ x := by
      have hlip := lipschitzWith_normanFlow I hI_ne hI_closed hI_conv w hB_lip t
      have hcongr : φ t = normanFlow I hI_ne hI_closed hI_conv w ⟨hb2.choose, hB_lip⟩ t := rfl
      rw [hcongr]
      simpa [expB, Real.coe_toNNReal _ (Real.exp_pos _).le, dist_eq_norm] using
        hlip.dist_le_mul x_θ x
    have hdist_x : dist x_θ x < ε / (3 * (expB + 1)) := by
      rw [dist_comm]
      exact hx_θ.2
    have h3_bound : expB * dist x_θ x ≤ ε / 3 := by
      have hpos : (0 : ℝ) < expB + 1 := by positivity
      calc
        expB * dist x_θ x ≤ expB * (ε / (3 * (expB + 1))) :=
            mul_le_mul_of_nonneg_left hdist_x.le (Real.exp_pos _).le
        _ = (ε / 3) * (expB / (expB + 1)) := by field_simp [hpos.ne']
        _ ≤ (ε / 3) * 1 := by
            gcongr
            rw [div_le_one hpos]
            linarith
        _ = ε / 3 := mul_one _
    have hCB_bound : C_B * θ ≤ ε / 3 := by
      have hpos : (0 : ℝ) < C_B + M_w + 1 := by positivity
      calc
        C_B * θ ≤ C_B * (ε / (3 * (C_B + M_w + 1))) := mul_le_mul_of_nonneg_left hθ_eps.le hCB
        _ = (ε / 3) * (C_B / (C_B + M_w + 1)) := by field_simp [hpos.ne']
        _ ≤ (ε / 3) * 1 := by
            gcongr
            rw [div_le_one hpos]
            linarith
        _ = ε / 3 := mul_one _
    have hMw_bound : M_w * θ ≤ ε / 3 := by
      have hpos : (0 : ℝ) < C_B + M_w + 1 := by positivity
      calc
        M_w * θ ≤ M_w * (ε / (3 * (C_B + M_w + 1))) := mul_le_mul_of_nonneg_left hθ_eps.le hMw
        _ = (ε / 3) * (M_w / (C_B + M_w + 1)) := by field_simp [hpos.ne']
        _ ≤ (ε / 3) * 1 := by
            gcongr
            rw [div_le_one hpos]
            linarith
        _ = ε / 3 := mul_one _
    calc
      Metric.infDist (φ t x) I ≤ dist (φ t x) (smallStepMean (κ θ) n x_θ) :=
          Metric.infDist_le_dist_of_mem hm_mem
      _ = ‖smallStepMean (κ θ) n x_θ - φ t x‖ := by rw [dist_comm, dist_eq_norm]
      _ ≤ ‖smallStepMean (κ θ) n x_θ - φ ((n : ℝ) * θ) x_θ‖ +
            ‖φ ((n : ℝ) * θ) x_θ - φ t x_θ‖ + ‖φ t x_θ - φ t x‖ := by
          let u₁ := smallStepMean (κ θ) n x_θ - φ ((n : ℝ) * θ) x_θ
          let u₂ := φ ((n : ℝ) * θ) x_θ - φ t x_θ
          let u₃ := φ t x_θ - φ t x
          have heq : smallStepMean (κ θ) n x_θ - φ t x = (u₁ + u₂) + u₃ := by
            dsimp [u₁, u₂, u₃]
            abel
          rw [heq]
          exact (norm_add_le (u₁ + u₂) u₃).trans (add_le_add (norm_add_le u₁ u₂) le_rfl)
      _ ≤ C_B * θ + M_w * θ + expB * dist x_θ x := add_le_add (add_le_add h1 h2) h3
      _ ≤ ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  exact (hI_closed.mem_iff_infDist_zero hI_ne).2 (le_antisymm h_inf_zero Metric.infDist_nonneg)

/-- **Uniform Convergence in Probability to the Projected Flow**: as $\theta \to 0$ in $J$ and
$n\theta \to T$, the Markov chain state $X_n$ converges in probability to $\varphi(T, x)$
uniformly in $x \in I_\theta$. -/
theorem norman_approx_inProb
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (J : Set ℝ) (hJ_sub : J ⊆ Set.Ioi 0) (hJ_ne : (𝓝[J] (0 : ℝ)).NeBot)
    (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I) (hI_conv : Convex ℝ I)
    (I_θ : ℝ → Set E) (hIθ_sub : ∀ θ ∈ J, I_θ θ ⊆ I)
    (hIθ_ne : ∀ θ ∈ J, (I_θ θ).Nonempty)
    (hIθ_meas : ∀ θ ∈ J, MeasurableSet (I_θ θ))
    (κ : ℝ → Kernel E E) [∀ θ, IsMarkovKernel (κ θ)]
    (hκ_supp : ∀ θ ∈ J, ∀ x ∈ I_θ θ, ∀ᵐ y ∂(κ θ x), y ∈ I_θ θ)
    (w : E → E) (w' : E → E →L[ℝ] E)
    (ha1 : ∀ x ∈ I, Tendsto (fun θ ↦ Metric.infDist x (I_θ θ)) (𝓝[J] (0 : ℝ)) (𝓝 0))
    (ha2 : ∃ K_w ≥ 0, ∃ θ_w > 0, ∀ θ ∈ J, θ < θ_w → ∀ x ∈ I_θ θ,
      ‖smallStepDrift (κ θ) θ x - w x‖ ≤ K_w * θ)
    (hb1 : ∀ x ∈ I, HasFDerivWithinAt w (w' x) I x)
    (hb2 : ∃ B : ℝ≥0, ∀ x ∈ I, ‖w' x‖₊ ≤ B)
    (hb3 : ∃ L : ℝ≥0, LipschitzOnWith L w' I)
    (hc : ∃ R : ℝ, ∃ θ_c > 0, ∀ θ ∈ J, θ < θ_c → ∀ x ∈ I_θ θ,
      Integrable (fun y ↦ ‖smallStepIncrement θ x y‖ ^ 3) (κ θ x) ∧
        smallStepThirdMoment (κ θ) θ x ≤ R)
    (T : ℝ) (hT : 0 ≤ T) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ θ₀ > 0, ∃ δ > 0, ∀ θ ∈ J, θ < θ₀ → ∀ n : ℕ, |(n : ℝ) * θ - T| < δ → ∀ x ∈ I_θ θ,
      TauCeti.Probability.markovChainLaw (Measure.dirac x) (κ θ)
        {ω | ε < ‖ω n -
          normanFlow I hI_ne hI_closed hI_conv w
            ⟨hb2.choose, hI_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hb1 hb2.choose_spec⟩
            T x‖} ≤ ENNReal.ofReal η := by
  have hB_lip : LipschitzOnWith hb2.choose w I :=
    hI_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hb1 hb2.choose_spec
  let hw_ex : ∃ B₀ : ℝ≥0, LipschitzOnWith B₀ w I := ⟨hb2.choose, hB_lip⟩
  obtain ⟨K_w, hKw, θ_w, hθw, ha2'⟩ := ha2
  obtain ⟨R, θ_c, hθc, hc'⟩ := hc
  have hw_bdd : ∀ y ∈ I, ‖w y‖ ≤ R ^ (1 / 3 : ℝ) :=
    norm_w_le_of_norman hJ_sub hJ_ne hIθ_sub hIθ_ne hB_lip ha1 hKw hθw ha2' hθc hc'
  obtain ⟨C_A, _, θ_A, hθA, hvar⟩ := norman_variance_bound J hJ_sub I hI_closed hI_conv
    I_θ hIθ_sub hIθ_meas κ hκ_supp w w' ⟨K_w, hKw, θ_w, hθw, ha2'⟩ hb1 hb2
    ⟨R, θ_c, hθc, hc'⟩ (T + 1) (by linarith)
  obtain ⟨C_B, hCB, θ_B, hθB, hmean⟩ := norman_mean_ode_approx J hJ_sub hJ_ne I hI_ne hI_closed
    hI_conv I_θ hIθ_sub hIθ_ne hIθ_meas κ hκ_supp w w' ha1 ⟨K_w, hKw, θ_w, hθw, ha2'⟩
    hb1 hb2 hb3 ⟨R, θ_c, hθc, hc'⟩ (T + 1) (by linarith)
  let M_w : ℝ := max (R ^ (1 / 3 : ℝ)) 0
  have hMw : 0 ≤ M_w := le_max_right _ _
  let θ₀ : ℝ := min θ_A (min θ_B (min (ε / (3 * (C_B + 1)))
    (η * (ε / 3) ^ 2 / (C_A + 1))))
  let δ : ℝ := min 1 (ε / (3 * (M_w + 1)))
  have hθ₀ : 0 < θ₀ :=
    lt_min hθA (lt_min hθB (lt_min (div_pos hε (by positivity))
      (div_pos (by positivity) (by positivity))))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨θ₀, hθ₀, δ, hδ, ?_⟩
  intro θ hθJ hθ_lt n hnδ x hx
  have hθ_pos : 0 < θ := hJ_sub hθJ
  have hθA_lt : θ < θ_A := hθ_lt.trans_le (min_le_left _ _)
  have hθB_lt : θ < θ_B := hθ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hθ_CB : θ < ε / (3 * (C_B + 1)) :=
    hθ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hθ_eta : θ < η * (ε / 3) ^ 2 / (C_A + 1) :=
    hθ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hn_T : (n : ℝ) * θ ≤ T + 1 := by
    have h1 := hnδ.trans_le (min_le_left _ _)
    linarith [abs_lt.1 h1]
  have hδ_Mw : |(n : ℝ) * θ - T| < ε / (3 * (M_w + 1)) :=
    hnδ.trans_le (min_le_right _ _)
  rcases hvar θ hθJ hθA_lt x hx n hn_T with ⟨_, hvar_int, _, hvar_le⟩
  have hmean_lt : ‖smallStepMean (κ θ) n x -
      normanFlow I hI_ne hI_closed hI_conv w hw_ex ((n : ℝ) * θ) x‖ < ε / 3 := by
    have hpos : (0 : ℝ) < C_B + 1 := by positivity
    calc
      ‖smallStepMean (κ θ) n x -
          normanFlow I hI_ne hI_closed hI_conv w hw_ex ((n : ℝ) * θ) x‖
          ≤ C_B * θ := hmean θ hθJ hθB_lt x hx n hn_T
      _ ≤ C_B * (ε / (3 * (C_B + 1))) := mul_le_mul_of_nonneg_left hθ_CB.le hCB
      _ < (C_B + 1) * (ε / (3 * (C_B + 1))) :=
          mul_lt_mul_of_pos_right (lt_add_one C_B) (div_pos hε (by positivity))
      _ = ε / 3 := by field_simp [hpos.ne']
  have hflow_lt : ‖normanFlow I hI_ne hI_closed hI_conv w hw_ex ((n : ℝ) * θ) x -
      normanFlow I hI_ne hI_closed hI_conv w hw_ex T x‖ < ε / 3 := by
    have hsub : normanFlow I hI_ne hI_closed hI_conv w hw_ex ((n : ℝ) * θ) x -
        normanFlow I hI_ne hI_closed hI_conv w hw_ex T x =
        ∫ τ in T..((n : ℝ) * θ), w (GameTheory.hilbertProjection I hI_ne hI_closed.isComplete
          hI_conv (normanFlow I hI_ne hI_closed hI_conv w hw_ex τ x)) :=
      normanFlow_sub_eq_integral I hI_ne hI_closed hI_conv w hw_ex x T ((n : ℝ) * θ)
    have hbd : ‖∫ τ in T..((n : ℝ) * θ), w (GameTheory.hilbertProjection I hI_ne
          hI_closed.isComplete hI_conv
          (normanFlow I hI_ne hI_closed hI_conv w hw_ex τ x))‖ ≤
        M_w * |(n : ℝ) * θ - T| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦
        (hw_bdd _
          (GameTheory.hilbertProjection_mem I hI_ne hI_closed.isComplete hI_conv _)).trans
          (le_max_left _ _)
    rw [← hsub] at hbd
    have hpos : (0 : ℝ) < M_w + 1 := by positivity
    calc
      ‖normanFlow I hI_ne hI_closed hI_conv w hw_ex ((n : ℝ) * θ) x -
          normanFlow I hI_ne hI_closed hI_conv w hw_ex T x‖ ≤ M_w * |(n : ℝ) * θ - T| := hbd
      _ ≤ (M_w + 1) * |(n : ℝ) * θ - T| := by
          gcongr
          linarith
      _ < (M_w + 1) * (ε / (3 * (M_w + 1))) := mul_lt_mul_of_pos_left hδ_Mw hpos
      _ = ε / 3 := by field_simp [hpos.ne']
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac x) (κ θ)
  have hsub_event : {ω : ℕ → E | ε < ‖ω n - normanFlow I hI_ne hI_closed hI_conv w hw_ex T x‖} ⊆
      {ω : ℕ → E | (ε / 3) ^ 2 ≤ ‖ω n - smallStepMean (κ θ) n x‖ ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have htri : ‖ω n - normanFlow I hI_ne hI_closed hI_conv w hw_ex T x‖ ≤
        ‖ω n - smallStepMean (κ θ) n x‖ +
        ‖smallStepMean (κ θ) n x -
          normanFlow I hI_ne hI_closed hI_conv w hw_ex ((n : ℝ) * θ) x‖ +
        ‖normanFlow I hI_ne hI_closed hI_conv w hw_ex ((n : ℝ) * θ) x -
          normanFlow I hI_ne hI_closed hI_conv w hw_ex T x‖ := by
      let u₁ := ω n - smallStepMean (κ θ) n x
      let u₂ := smallStepMean (κ θ) n x -
        normanFlow I hI_ne hI_closed hI_conv w hw_ex ((n : ℝ) * θ) x
      let u₃ := normanFlow I hI_ne hI_closed hI_conv w hw_ex ((n : ℝ) * θ) x -
        normanFlow I hI_ne hI_closed hI_conv w hw_ex T x
      have heq : ω n - normanFlow I hI_ne hI_closed hI_conv w hw_ex T x = (u₁ + u₂) + u₃ := by
        dsimp [u₁, u₂, u₃]
        abel
      rw [heq]
      exact (norm_add_le (u₁ + u₂) u₃).trans (add_le_add_left (norm_add_le u₁ u₂) ‖u₃‖)
    have hge : ε / 3 ≤ ‖ω n - smallStepMean (κ θ) n x‖ := by linarith
    exact pow_le_pow_left₀ (by positivity) hge 2
  have hmarkov : ENNReal.ofReal ((ε / 3) ^ 2) *
      P {ω | (ε / 3) ^ 2 ≤ ‖ω n - smallStepMean (κ θ) n x‖ ^ 2} ≤
      ∫⁻ ω, ENNReal.ofReal (‖ω n - smallStepMean (κ θ) n x‖ ^ 2) ∂P := by
    have hmeas : AEMeasurable
        (fun ω : ℕ → E ↦ ENNReal.ofReal (‖ω n - smallStepMean (κ θ) n x‖ ^ 2)) P :=
      (by fun_prop : Measurable fun ω : ℕ → E ↦
        ENNReal.ofReal (‖ω n - smallStepMean (κ θ) n x‖ ^ 2)).aemeasurable
    have heq_set : {ω : ℕ → E | (ε / 3) ^ 2 ≤ ‖ω n - smallStepMean (κ θ) n x‖ ^ 2} =
        {ω : ℕ → E | ENNReal.ofReal ((ε / 3) ^ 2) ≤
          ENNReal.ofReal (‖ω n - smallStepMean (κ θ) n x‖ ^ 2)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
    rw [heq_set]
    exact mul_meas_ge_le_lintegral₀ hmeas _
  have hlint : ∫⁻ ω, ENNReal.ofReal (‖ω n - smallStepMean (κ θ) n x‖ ^ 2) ∂P =
      ENNReal.ofReal (smallStepVar (κ θ) n x) := by
    rw [smallStepVar_def]
    exact (ofReal_integral_eq_lintegral_ofReal hvar_int (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  rw [hlint] at hmarkov
  have hpos_eps : (0 : ℝ≥0∞) < ENNReal.ofReal ((ε / 3) ^ 2) :=
    ENNReal.ofReal_pos.2 (sq_pos_of_pos (by positivity))
  have hdiv : P {ω | (ε / 3) ^ 2 ≤ ‖ω n - smallStepMean (κ θ) n x‖ ^ 2} ≤
      ENNReal.ofReal (smallStepVar (κ θ) n x) / ENNReal.ofReal ((ε / 3) ^ 2) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpos_eps.ne') (Or.inl ENNReal.ofReal_ne_top)]
    simpa [mul_comm] using hmarkov
  have hdiv2 : ENNReal.ofReal (smallStepVar (κ θ) n x) / ENNReal.ofReal ((ε / 3) ^ 2) ≤
      ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (sq_pos_of_pos (by positivity))]
    calc
      smallStepVar (κ θ) n x ≤ C_A * θ := hvar_le
      _ ≤ (C_A + 1) * θ := by gcongr; linarith
      _ ≤ (C_A + 1) * (η * (ε / 3) ^ 2 / (C_A + 1)) :=
          mul_le_mul_of_nonneg_left hθ_eta.le (by positivity)
      _ = η * (ε / 3) ^ 2 := by
          have hpos : (0 : ℝ) < C_A + 1 := by positivity
          field_simp [hpos.ne']
  exact (measure_mono hsub_event).trans (hdiv.trans hdiv2)

/-- Uniform local approximation of the small-step covariance operator `smallStepCov` by a
Lipschitz limit covariance operator field $s$ on $I$ under `(a.3)` and `(b.4)`. -/
theorem norman_cov_approx
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (J : Set ℝ) (I : Set E) (I_θ : ℝ → Set E) (hIθ_sub : ∀ θ ∈ J, I_θ θ ⊆ I)
    (κ : ℝ → Kernel E E) (s : E → E →L[ℝ] E)
    (ha3 : ∀ ε > 0, ∃ θ₀ > 0, ∀ θ ∈ J, θ < θ₀ → ∀ x ∈ I_θ θ,
      ‖smallStepCov (κ θ) θ x - s x‖ ≤ ε)
    {L_s : ℝ≥0} (hb4 : LipschitzOnWith L_s s I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ θ₀ > 0, ∀ θ ∈ J, θ < θ₀ → ∀ x ∈ I_θ θ, ∀ y ∈ I,
      ‖smallStepCov (κ θ) θ x - s y‖ ≤ ε + (L_s : ℝ) * ‖x - y‖ := by
  obtain ⟨θ₀, hθ₀, hcov⟩ := ha3 ε hε
  refine ⟨θ₀, hθ₀, fun θ hθJ hθ_lt x hx y hy ↦ ?_⟩
  have h1 : ‖smallStepCov (κ θ) θ x - s x‖ ≤ ε := hcov θ hθJ hθ_lt x hx
  have h2 : ‖s x - s y‖ ≤ (L_s : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hb4.dist_le_mul x (hIθ_sub θ hθJ hx) y hy
  have htri : ‖smallStepCov (κ θ) θ x - s y‖ ≤
      ‖smallStepCov (κ θ) θ x - s x‖ + ‖s x - s y‖ := by
    have heq : smallStepCov (κ θ) θ x - s y =
        (smallStepCov (κ θ) θ x - s x) + (s x - s y) := by abel
    rw [heq]
    exact norm_add_le _ _
  linarith

end NormanMain

end ProbabilityTheory
