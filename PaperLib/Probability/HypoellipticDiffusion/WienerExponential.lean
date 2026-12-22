module

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.BrownianMotion.GridExponential.Basic
import TauCeti.Probability.BrownianMotion.GridExponential.Congruence
import TauCeti.Probability.BrownianMotion.GridExponential.Girsanov
import TauCeti.Probability.BrownianMotion.GridExponential.Limit
import TauCeti.Probability.BrownianMotion.GridExponential.Process
import TauCeti.Probability.BrownianMotion.GridExponential.Stability
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Distributions.Gaussian.Conditional.Exponential
import TauCeti.Probability.Process.TimeIntegral

/-!
# Multi-Brownian Exponential Supermartingale, Bernstein, and Fourth-Moment Bounds

This module proves the exponential supermartingale inequality, fixed-time and interval Bernstein
tail inequalities, and fourth-moment increment bounds for uniformly bounded multi-Brownian Itô
integrals on `MultiWienerSpace κ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Section 3: Multi-Brownian Exponential Supermartingale, Bernstein, and 4th-Moment Bounds -/

section ExponentialAndMoments

variable {κ : Type*} [Fintype κ]

/-- Multi-Brownian grid exponential density on a monotone grid `τ` with heights `θ`. -/
private def multiGridExp (τ : ℕ → ℝ≥0) (θ : κ → ℕ → MultiWienerSpace κ → ℝ)
    (n : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
  Real.exp (∑ j ∈ Finset.range n, ∑ k : κ,
    (θ k j ω * (multiWienerCoord k (τ (j + 1)) ω - multiWienerCoord k (τ j) ω) -
      θ k j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j) / 2))

/-- Single-step integration of `multiGridExp` over a finite subset `S ⊆ κ` of coordinates. -/
private lemma integral_multiGridExp_step {τ : ℕ → ℝ≥0} (hτ : Monotone τ)
    {θ : κ → ℕ → MultiWienerSpace κ → ℝ} (n : ℕ)
    (hθ : ∀ k j, Measurable[multiWienerFiltration κ (τ j)] (θ k j))
    {X : MultiWienerSpace κ → ℝ} (hXm : Measurable[multiWienerFiltration κ (τ n)] X)
    (hXi : Integrable X (multiWienerMeasure κ)) (S : Finset κ) :
    let E (S' : Finset κ) (ω : MultiWienerSpace κ) : ℝ :=
      X ω * Real.exp (∑ k ∈ S',
        (θ k n ω * (multiWienerCoord k (τ (n + 1)) ω - multiWienerCoord k (τ n) ω) -
          θ k n ω ^ 2 * ((τ (n + 1) : ℝ) - τ n) / 2))
    Integrable (E S) (multiWienerMeasure κ) ∧
      ∫ ω, E S ω ∂(multiWienerMeasure κ) = ∫ ω, X ω ∂(multiWienerMeasure κ) := by
  classical
  let d : ℝ := (τ (n + 1) : ℝ) - τ n
  induction S using Finset.induction with
  | empty =>
    refine ⟨by simpa using hXi, by simp⟩
  | @insert k S hk ih =>
    dsimp only at ih ⊢
    let mS : MeasurableSpace (MultiWienerSpace κ) :=
      multiWienerFiltration κ (τ n) ⊔
        ⨆ j ∈ S, MeasurableSpace.comap
          (multiWienerCoord j (τ (n + 1)) - multiWienerCoord j (τ n)) inferInstance
    have hmS_le : mS ≤ MeasurableSpace.pi := sup_le ((multiWienerFiltration κ).le _) <|
      iSup₂_le fun j _ ↦ by
        have h1 : Measurable[MeasurableSpace.pi] (multiWienerCoord j (τ (n + 1))) :=
          (adapted_multiWienerCoord j (τ (n + 1))).mono ((multiWienerFiltration κ).le _) le_rfl
        have h0 : Measurable[MeasurableSpace.pi] (multiWienerCoord j (τ n)) :=
          (adapted_multiWienerCoord j (τ n)).mono ((multiWienerFiltration κ).le _) le_rfl
        exact (h1.sub h0).comap_le
    let X₀ (ω : MultiWienerSpace κ) : ℝ :=
      X ω * Real.exp (∑ j ∈ S,
        (θ j n ω * (multiWienerCoord j (τ (n + 1)) ω - multiWienerCoord j (τ n) ω) -
          θ j n ω ^ 2 * d / 2))
    have hX₀_m : Measurable[mS] X₀ := by
      refine (hXm.mono le_sup_left le_rfl).mul (Measurable.exp ?_)
      refine Finset.measurable_sum S fun j hj ↦ ?_
      have hθj : Measurable[mS] (θ j n) := (hθ j n).mono le_sup_left le_rfl
      have hΔj : Measurable[mS]
          (fun ω ↦ multiWienerCoord j (τ (n + 1)) ω - multiWienerCoord j (τ n) ω) :=
        (comap_measurable _).mono
          (le_sup_of_le_right (le_iSup₂ (f := fun j (_ : j ∈ S) ↦
            MeasurableSpace.comap
              (multiWienerCoord j (τ (n + 1)) - multiWienerCoord j (τ n)) inferInstance) j hj))
          le_rfl
      exact (hθj.mul hΔj).sub (((hθj.pow_const 2).mul_const d).div_const 2)
    have hθk_m : Measurable[mS] (θ k n) := (hθ k n).mono le_sup_left le_rfl
    have hΔk_m : Measurable[MeasurableSpace.pi]
        (fun ω : MultiWienerSpace κ ↦
          multiWienerCoord k (τ (n + 1)) ω - multiWienerCoord k (τ n) ω) := by
      have h1 : Measurable[MeasurableSpace.pi] (multiWienerCoord k (τ (n + 1))) :=
        (adapted_multiWienerCoord k (τ (n + 1))).mono ((multiWienerFiltration κ).le _) le_rfl
      have h0 : Measurable[MeasurableSpace.pi] (multiWienerCoord k (τ n)) :=
        (adapted_multiWienerCoord k (τ n)).mono ((multiWienerFiltration κ).le _) le_rfl
      exact h1.sub h0
    have hind := indep_comap_sub_multiWienerCoord_sup (hτ (Nat.le_succ n)) hk
    have hlaw := hasLaw_sub_multiWienerCoord k (hτ (Nat.le_succ n))
    have heq : (fun ω ↦ X₀ ω * Real.exp
        (θ k n ω * (multiWienerCoord k (τ (n + 1)) ω - multiWienerCoord k (τ n) ω) -
          (0 * θ k n ω + ((τ (n + 1) - τ n : ℝ≥0) : ℝ) * θ k n ω ^ 2 / 2))) =
        fun ω ↦ X ω * Real.exp (∑ j ∈ insert k S,
          (θ j n ω * (multiWienerCoord j (τ (n + 1)) ω - multiWienerCoord j (τ n) ω) -
            θ j n ω ^ 2 * d / 2)) := by
      ext ω; dsimp only [X₀]
      rw [Finset.sum_insert hk, mul_assoc, ← Real.exp_add, NNReal.coe_sub (hτ (Nat.le_succ n))]
      dsimp only [d]
      congr 2; ring
    have hint_new : Integrable (fun ω ↦ X ω * Real.exp (∑ j ∈ insert k S,
        (θ j n ω * (multiWienerCoord j (τ (n + 1)) ω - multiWienerCoord j (τ n) ω) -
          θ j n ω ^ 2 * d / 2))) (multiWienerMeasure κ) := by
      rw [← heq]
      exact integrable_mul_exp_sub_of_indep_gaussian hmS_le hX₀_m hθk_m hΔk_m hind hlaw ih.1
    have hce_eq : (multiWienerMeasure κ)[fun ω ↦ X ω * Real.exp (∑ j ∈ insert k S,
        (θ j n ω * (multiWienerCoord j (τ (n + 1)) ω - multiWienerCoord j (τ n) ω) -
          θ j n ω ^ 2 * d / 2)) | mS] =ᵐ[multiWienerMeasure κ] X₀ := by
      rw [← heq]
      exact condExp_mul_exp_sub_of_indep_gaussian hmS_le hX₀_m hθk_m hΔk_m hind hlaw ih.1
    refine ⟨hint_new, ?_⟩
    calc ∫ ω, X ω * Real.exp (∑ j ∈ insert k S,
            (θ j n ω * (multiWienerCoord j (τ (n + 1)) ω - multiWienerCoord j (τ n) ω) -
              θ j n ω ^ 2 * d / 2)) ∂(multiWienerMeasure κ)
        = ∫ ω, (multiWienerMeasure κ)[fun ω' ↦ X ω' * Real.exp (∑ j ∈ insert k S,
            (θ j n ω' * (multiWienerCoord j (τ (n + 1)) ω' - multiWienerCoord j (τ n) ω') -
              θ j n ω' ^ 2 * d / 2)) | mS] ω ∂(multiWienerMeasure κ) :=
          (integral_condExp hmS_le).symm
      _ = ∫ ω, X₀ ω ∂(multiWienerMeasure κ) := integral_congr_ae hce_eq
      _ = ∫ ω, X ω ∂(multiWienerMeasure κ) := ih.2

/-- Every multi-Brownian grid exponential with left-measurable heights has integral `1`. -/
private lemma integral_multiGridExp_eq_one {τ : ℕ → ℝ≥0} (hτ : Monotone τ)
    {θ : κ → ℕ → MultiWienerSpace κ → ℝ}
    (hθ : ∀ k j, Measurable[multiWienerFiltration κ (τ j)] (θ k j)) (n : ℕ) :
    Integrable (multiGridExp τ θ n) (multiWienerMeasure κ) ∧
      ∫ ω, multiGridExp τ θ n ω ∂(multiWienerMeasure κ) = 1 := by
  classical
  have hmeas (m : ℕ) : Measurable[multiWienerFiltration κ (τ m)] (multiGridExp τ θ m) := by
    refine Measurable.exp
      (Finset.measurable_sum _ fun j hj ↦ Finset.measurable_sum _ fun k _ ↦ ?_)
    have hjlt : j < m := Finset.mem_range.mp hj
    have hjm : j + 1 ≤ m := hjlt
    have hjle : j ≤ m := hjlt.le
    have hθj := (hθ k j).mono ((multiWienerFiltration κ).mono (hτ hjle)) le_rfl
    have h₁ : Measurable[multiWienerFiltration κ (τ m)] (multiWienerCoord k (τ (j + 1))) :=
      (adapted_multiWienerCoord k (τ (j + 1))).mono
        ((multiWienerFiltration κ).mono (hτ hjm)) le_rfl
    have h₀ : Measurable[multiWienerFiltration κ (τ m)] (multiWienerCoord k (τ j)) :=
      (adapted_multiWienerCoord k (τ j)).mono
        ((multiWienerFiltration κ).mono (hτ hjle)) le_rfl
    exact (hθj.mul (h₁.sub h₀)).sub (((hθj.pow_const 2).mul_const _).div_const 2)
  induction n with
  | zero =>
    have h1 : multiGridExp τ θ 0 = fun _ ↦ 1 := by ext ω; simp [multiGridExp]
    rw [h1]
    exact ⟨integrable_const 1, by simp⟩
  | succ m ih =>
    have hstep := integral_multiGridExp_step hτ m hθ (hmeas m) ih.1 Finset.univ
    dsimp only at hstep
    have heq : (fun ω ↦ multiGridExp τ θ m ω * Real.exp (∑ k : κ,
        (θ k m ω * (multiWienerCoord k (τ (m + 1)) ω - multiWienerCoord k (τ m) ω) -
          θ k m ω ^ 2 * ((τ (m + 1) : ℝ) - τ m) / 2))) = multiGridExp τ θ (m + 1) := by
      ext ω; simp only [multiGridExp, Finset.sum_range_succ, Real.exp_add]
    rw [heq] at hstep
    exact ⟨hstep.1, hstep.2.trans ih.2⟩

/-- **Multi-Brownian exponential supermartingale bound.** For any uniformly bounded strongly
predictable integrands `H` and any `θ : ℝ`, `t : ℝ≥0`,
$\mathbb{E}[\exp(\theta M_t - \frac{\theta^2}{2} \langle M \rangle_t)] \le 1$. -/
theorem integral_exp_multiItoIntegral_le_one (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hpred : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k))
    (hbdd : ∀ k u ω, |H k u ω| ≤ K) (θ : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ Real.exp (θ * multiItoIntegral H t ω -
        θ ^ 2 / 2 * multiQuadVar H t ω)) (multiWienerMeasure κ) ∧
      ∫ ω, Real.exp (θ * multiItoIntegral H t ω -
        θ ^ 2 / 2 * multiQuadVar H t ω) ∂(multiWienerMeasure κ) ≤ 1 := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous (fun u ↦ multiWienerCoord k u ω) :=
    Filter.Eventually.of_forall (continuous_multiWienerCoord k)
  have hbi (k : κ) : BrownianIntegrable ℱ P (H k) :=
    brownianIntegrable_of_bound (P := P) (hpred k) (hbdd k)
  obtain ⟨N, ρ, b, hρ_mono, hρ0, hρt, hb_meas, hb_bdd, herr⟩ :=
    exists_commonGrid_simpleHolding_bound H hK hpred hbdd t
  let G (m : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    ∑ k : κ, simpleGains (ρ m) (N m) (b m k) (multiWienerCoord k) t ω
  let Q (m : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    ∑ k : κ, ∫ u in Set.Ioc 0 t, (simpleHolding (ρ m) (N m) (b m k) u ω) ^ 2 ∂nnvolume
  have hG_lp (k : κ) : Tendsto (fun m ↦ eLpNorm
      (simpleGains (ρ m) (N m) (b m k) (multiWienerCoord k) t -
        (hW k).itoIntegral (H k) t) 2 P) atTop (𝓝 0) :=
    ((hW k).isBrownianItoIntegral_itoIntegral (hc k) (hbi k)).tendsto_simpleGains t N ρ
      (fun m ↦ b m k) (fun m ↦ (hρ_mono m).monotoneOn _) (fun m j hj ↦ hb_meas m k j hj)
      (fun m j hj ↦ MemLp.of_bound ((hb_meas m k j hj).mono (ℱ.le _)).aestronglyMeasurable K
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact hb_bdd m k j ω hj)) (herr k)
  have hG_tendsto_L1 :
      Tendsto (fun m ↦ ∫ ω, |G m ω - multiItoIntegral H t ω| ∂P) atTop (𝓝 0) := by
    have hterm (k : κ) : Tendsto (fun m ↦ ∫ ω, |simpleGains (ρ m) (N m) (b m k)
        (multiWienerCoord k) t ω - (hW k).itoIntegral (H k) t ω| ∂P) atTop (𝓝 0) := by
      have h1 (m : ℕ) : ∫ ω, |simpleGains (ρ m) (N m) (b m k) (multiWienerCoord k) t ω -
          (hW k).itoIntegral (H k) t ω| ∂P ≤
          (eLpNorm (simpleGains (ρ m) (N m) (b m k) (multiWienerCoord k) t -
            (hW k).itoIntegral (H k) t) 2 P).toReal := by
        have hle12 := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) one_le_two
          (μ := P) (f := simpleGains (ρ m) (N m) (b m k) (multiWienerCoord k) t -
            (hW k).itoIntegral (H k) t)
        have hfin : eLpNorm (simpleGains (ρ m) (N m) (b m k) (multiWienerCoord k) t -
            (hW k).itoIntegral (H k) t) 2 P ≠ ⊤ :=
          ((hW k).memLp_simpleGains ((hρ_mono m).monotoneOn _) (hb_meas m k)
            (fun j hj ↦ MemLp.of_bound ((hb_meas m k j hj).mono (ℱ.le _)).aestronglyMeasurable K
              (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb_bdd m k j ω hj)) t
            |>.sub ((hW k).memLp_itoIntegral (hc k) (hbi k) t)).eLpNorm_ne_top
        have heq1 : ∫ ω, |simpleGains (ρ m) (N m) (b m k) (multiWienerCoord k) t ω -
            (hW k).itoIntegral (H k) t ω| ∂P =
            (eLpNorm (simpleGains (ρ m) (N m) (b m k) (multiWienerCoord k) t -
              (hW k).itoIntegral (H k) t) 1 P).toReal := by
          have hsm := (((hW k).memLp_simpleGains ((hρ_mono m).monotoneOn _) (hb_meas m k)
            (fun j hj ↦ MemLp.of_bound ((hb_meas m k j hj).mono (ℱ.le _)).aestronglyMeasurable K
              (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb_bdd m k j ω hj)) t
            |>.sub ((hW k).memLp_itoIntegral (hc k) (hbi k) t)).aestronglyMeasurable)
          rw [eLpNorm_one_eq_lintegral_eNorm hsm, ← integral_norm_eq_lintegral_eNorm hsm]
          simp only [Pi.sub_apply, Real.norm_eq_abs]
          rfl
        rw [heq1]
        exact ENNReal.toReal_mono hfin (by simpa using hle12)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by
          simpa only [Function.comp_def, ENNReal.toReal_zero] using
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hG_lp k))
        (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ fun k _ ↦ hterm k)
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun m ↦ ?_
    have hint_k (k : κ) : Integrable (fun ω ↦ |simpleGains (ρ m) (N m) (b m k)
        (multiWienerCoord k) t ω - (hW k).itoIntegral (H k) t ω|) P :=
      (((hW k).memLp_simpleGains ((hρ_mono m).monotoneOn _) (hb_meas m k)
        (fun j hj ↦ MemLp.of_bound ((hb_meas m k j hj).mono (ℱ.le _)).aestronglyMeasurable K
          (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb_bdd m k j ω hj)) t
        |>.sub ((hW k).memLp_itoIntegral (hc k) (hbi k) t)).integrable one_le_two).norm
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    refine integral_mono ?_ (integrable_finsetSum Finset.univ fun k _ ↦ hint_k k) fun ω ↦ ?_
    · exact (integrable_finsetSum Finset.univ fun k _ ↦ hint_k k).mono'
        ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
          ((hW k).memLp_simpleGains ((hρ_mono m).monotoneOn _) (hb_meas m k)
            (fun j hj ↦ MemLp.of_bound ((hb_meas m k j hj).mono (ℱ.le _)).aestronglyMeasurable K
              (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb_bdd m k j ω hj))
              t).aestronglyMeasurable.sub
            ((hW k).memLp_itoIntegral (hc k) (hbi k) t).aestronglyMeasurable).norm.congr
          (.of_forall fun ω ↦ by
            simp only [Pi.sub_apply, G, multiItoIntegral_apply, ← Finset.sum_sub_distrib,
              Real.norm_eq_abs]))
        (.of_forall fun ω ↦ by
          simp only [Real.norm_eq_abs, abs_abs, G, multiItoIntegral_apply,
            ← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _)
    · simp only [G, multiItoIntegral_apply, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
  have hsh_bdd (m : ℕ) (k : κ) (u : ℝ≥0) (ω : MultiWienerSpace κ) :
      |simpleHolding (ρ m) (N m) (b m k) u ω| ≤ K := by
    by_cases hex : ∃ j < N m, u ∈ Set.Ioc (ρ m j) (ρ m (j + 1))
    · obtain ⟨j, hj, hmem⟩ := hex
      rw [simpleHolding_of_mem_Ioc ((hρ_mono m).monotoneOn _) hj hmem]
      exact hb_bdd m k j ω hj
    · push Not at hex
      have : simpleHolding (ρ m) (N m) (b m k) u ω = 0 := by
        simp only [simpleHolding_def]
        exact Finset.sum_eq_zero fun j hj ↦
          Set.indicator_of_notMem (hex j (Finset.mem_range.mp hj)) _
      rw [this, abs_zero]; exact hK
  have hQ_tendsto_L1 :
      Tendsto (fun m ↦ ∫ ω, |Q m ω - multiQuadVar H t ω| ∂P) atTop (𝓝 0) := by
    have hterm (k : κ) : Tendsto (fun m ↦ ∫ ω,
        |(∫ u in Set.Ioc 0 t, (simpleHolding (ρ m) (N m) (b m k) u ω) ^ 2 ∂nnvolume) -
          itoQuadVar (H k) t ω| ∂P) atTop (𝓝 0) := by
      have hbd (m : ℕ) : ∫ ω,
          |(∫ u in Set.Ioc 0 t, (simpleHolding (ρ m) (N m) (b m k) u ω) ^ 2 ∂nnvolume) -
            itoQuadVar (H k) t ω| ∂P ≤
          2 * K * ((t : ℝ) ^ (1 / 2 : ℝ)) *
            (eLpNorm (fun p ↦ simpleHolding (ρ m) (N m) (b m k) p.1 p.2 - H k p.1 p.2) 2
              ((timeMeasure t).prod P)).toReal := by
        let f := fun p : ℝ≥0 × MultiWienerSpace κ ↦
          (simpleHolding (ρ m) (N m) (b m k) p.1 p.2) ^ 2 - (H k p.1 p.2) ^ 2
        have hdiff_lp : MemLp (fun p : ℝ≥0 × MultiWienerSpace κ ↦
            simpleHolding (ρ m) (N m) (b m k) p.1 p.2 - H k p.1 p.2) 2 ((timeMeasure t).prod P) :=
          (brownianIntegrable_of_bound (P := P) (isStronglyPredictable_simpleHolding (hb_meas m k))
            (hsh_bdd m k) |>.memLp_timeMeasure t).sub ((hbi k).memLp_timeMeasure t)
        have hsh_int : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
            (simpleHolding (ρ m) (N m) (b m k) p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
          (brownianIntegrable_of_bound (P := P) (isStronglyPredictable_simpleHolding (hb_meas m k))
            (hsh_bdd m k) |>.memLp_timeMeasure t).integrable_sq
        have hH_int : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦ (H k p.1 p.2) ^ 2)
            ((timeMeasure t).prod P) := ((hbi k).memLp_timeMeasure t).integrable_sq
        have hf_int : Integrable f ((timeMeasure t).prod P) := hsh_int.sub hH_int
        have hstep1 : ∫ ω, |(∫ u in Set.Ioc 0 t,
            (simpleHolding (ρ m) (N m) (b m k) u ω) ^ 2 ∂nnvolume) -
              itoQuadVar (H k) t ω| ∂P ≤
            ∫ ω, (∫ u in Set.Ioc 0 t, |f (u, ω)| ∂nnvolume) ∂P := by
          refine integral_mono_ae ?_ ?_ ?_
          · exact (hsh_int.integral_prod_right.sub hH_int.integral_prod_right).norm.congr
              (.of_forall fun ω ↦ by
                simp only [Pi.sub_apply, Real.norm_eq_abs, itoQuadVar_apply, timeMeasure_def,
                  ← nnvolume_def])
          · simpa only [Real.norm_eq_abs, timeMeasure_def, ← nnvolume_def] using
              hf_int.norm.integral_prod_right
          · filter_upwards [hsh_int.prod_left_ae, hH_int.prod_left_ae] with ω h1 h2
            simp only [itoQuadVar_apply, timeMeasure_def, ← nnvolume_def] at h1 h2 ⊢
            rw [← integral_sub h1 h2]
            exact abs_integral_le_integral_abs
        have hstep2 : ∫ ω, (∫ u in Set.Ioc 0 t, |f (u, ω)| ∂nnvolume) ∂P =
            ∫ p, |f p| ∂((timeMeasure t).prod P) := by
          simpa only [timeMeasure_def, ← nnvolume_def] using
            (integral_prod_symm (fun p ↦ |f p|) hf_int.norm).symm
        have hstep3 : ∫ p, |f p| ∂((timeMeasure t).prod P) ≤
            2 * K * ∫ p, |simpleHolding (ρ m) (N m) (b m k) p.1 p.2 - H k p.1 p.2|
              ∂((timeMeasure t).prod P) := by
          rw [← integral_const_mul]
          refine integral_mono hf_int.norm ((hdiff_lp.integrable one_le_two).norm.const_mul _)
            fun p ↦ ?_
          have hfac : f p = (simpleHolding (ρ m) (N m) (b m k) p.1 p.2 + H k p.1 p.2) *
              (simpleHolding (ρ m) (N m) (b m k) p.1 p.2 - H k p.1 p.2) := by
            dsimp only [f]; ring
          rw [hfac, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc |simpleHolding (ρ m) (N m) (b m k) p.1 p.2 + H k p.1 p.2|
              ≤ |simpleHolding (ρ m) (N m) (b m k) p.1 p.2| + |H k p.1 p.2| := abs_add_le _ _
            _ ≤ K + K := add_le_add (hsh_bdd m k p.1 p.2) (hbdd k p.1 p.2)
            _ = 2 * K := by ring
        have hstep4 : ∫ p, |simpleHolding (ρ m) (N m) (b m k) p.1 p.2 - H k p.1 p.2|
            ∂((timeMeasure t).prod P) ≤
            ((t : ℝ) ^ (1 / 2 : ℝ)) *
              (eLpNorm (fun p ↦ simpleHolding (ρ m) (N m) (b m k) p.1 p.2 - H k p.1 p.2) 2
                ((timeMeasure t).prod P)).toReal := by
          have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
            (μ := (timeMeasure t).prod P)
            (f := fun p ↦ simpleHolding (ρ m) (N m) (b m k) p.1 p.2 - H k p.1 p.2)
            hdiff_lp.aestronglyMeasurable
          have hμ_univ : ((timeMeasure t).prod P) Set.univ = (t : ℝ≥0∞) := by
            rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one]
          have h1eq : ∫ p, |simpleHolding (ρ m) (N m) (b m k) p.1 p.2 - H k p.1 p.2|
              ∂((timeMeasure t).prod P) =
              (eLpNorm (fun p ↦ simpleHolding (ρ m) (N m) (b m k) p.1 p.2 - H k p.1 p.2) 1
                ((timeMeasure t).prod P)).toReal := by
            rw [eLpNorm_one_eq_lintegral_eNorm hdiff_lp.aestronglyMeasurable,
              ← integral_norm_eq_lintegral_eNorm hdiff_lp.aestronglyMeasurable]
            simp only [Real.norm_eq_abs]
          rw [h1eq]
          rw [hμ_univ] at hle
          have hexp :
              (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by
            norm_num
          rw [hexp] at hle
          have hfin : eLpNorm (fun p ↦ simpleHolding (ρ m) (N m) (b m k) p.1 p.2 - H k p.1 p.2) 2
              ((timeMeasure t).prod P) * (t : ℝ≥0∞) ^ (1 / 2 : ℝ) ≠ ⊤ :=
            ENNReal.mul_ne_top hdiff_lp.eLpNorm_ne_top
              (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
          have htr := ENNReal.toReal_mono hfin hle
          rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, mul_comm] at htr
          exact htr
        calc _ ≤ 2 * K * (((t : ℝ) ^ (1 / 2 : ℝ)) *
                (eLpNorm (fun p ↦ simpleHolding (ρ m) (N m) (b m k) p.1 p.2 - H k p.1 p.2) 2
                  ((timeMeasure t).prod P)).toReal) :=
              (hstep1.trans (hstep2 ▸ hstep3)).trans
                (mul_le_mul_of_nonneg_left hstep4 (by positivity))
          _ = _ := by ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using
          ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
            (herr k)).const_mul (2 * K * ((t : ℝ) ^ (1 / 2 : ℝ))))
        (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ fun k _ ↦ hterm k)
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun m ↦ ?_
    have hint_k (k : κ) : Integrable (fun ω ↦
        |(∫ u in Set.Ioc 0 t, (simpleHolding (ρ m) (N m) (b m k) u ω) ^ 2 ∂nnvolume) -
          itoQuadVar (H k) t ω|) P := by
      have hsh_int :=
        (brownianIntegrable_of_bound (P := P) (isStronglyPredictable_simpleHolding (hb_meas m k))
          (hsh_bdd m k) |>.memLp_timeMeasure t).integrable_sq.integral_prod_right
      have hH_int := ((hbi k).memLp_timeMeasure t).integrable_sq.integral_prod_right
      exact (hsh_int.sub hH_int).norm.congr (.of_forall fun ω ↦ by
        simp only [Pi.sub_apply, Function.uncurry_apply_pair, Real.norm_eq_abs, itoQuadVar_apply,
          timeMeasure_def, ← nnvolume_def])
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    refine integral_mono ?_ (integrable_finsetSum Finset.univ fun k _ ↦ hint_k k) fun ω ↦ ?_
    · refine (integrable_finsetSum Finset.univ fun k _ ↦ hint_k k).mono' ?_
        (.of_forall fun ω ↦ by
        simp only [Real.norm_eq_abs, abs_abs, Q, multiQuadVar_apply, ← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _)
      have hQ_m : AEStronglyMeasurable (Q m) P :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ by
          have hsh_m := (brownianIntegrable_of_bound (P := P)
            (isStronglyPredictable_simpleHolding (hb_meas m k))
            (hsh_bdd m k) |>.memLp_timeMeasure t).integrable_sq.integral_prod_right
          simpa only [Function.uncurry_apply_pair, timeMeasure_def, ← nnvolume_def] using
            hsh_m.aestronglyMeasurable
      have hmQ_m : AEStronglyMeasurable (multiQuadVar H t) P :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
          (((isStronglyPredictable_itoQuadVar (hpred k)).stronglyAdapted t).mono
            (ℱ.le t)).aestronglyMeasurable
      exact (hQ_m.sub hmQ_m).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)
    · simp only [Q, multiQuadVar_apply, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
  have hG_diff_int (m : ℕ) : Integrable (fun ω ↦ |G m ω - multiItoIntegral H t ω|) P :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      (((hW k).memLp_simpleGains ((hρ_mono m).monotoneOn _) (hb_meas m k)
        (fun j hj ↦ MemLp.of_bound ((hb_meas m k j hj).mono (ℱ.le _)).aestronglyMeasurable K
          (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb_bdd m k j ω hj)) t
        |>.sub ((hW k).memLp_itoIntegral (hc k) (hbi k) t)).integrable one_le_two).norm).mono'
      ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        ((hW k).memLp_simpleGains ((hρ_mono m).monotoneOn _) (hb_meas m k)
          (fun j hj ↦ MemLp.of_bound ((hb_meas m k j hj).mono (ℱ.le _)).aestronglyMeasurable K
            (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb_bdd m k j ω hj))
            t).aestronglyMeasurable.sub
          ((hW k).memLp_itoIntegral (hc k) (hbi k) t).aestronglyMeasurable).norm.congr
        (.of_forall fun ω ↦ by
          simp only [Pi.sub_apply, G, multiItoIntegral_apply, ← Finset.sum_sub_distrib,
            Real.norm_eq_abs]))
      (.of_forall fun ω ↦ by
        simp only [Real.norm_eq_abs, abs_abs, G, multiItoIntegral_apply, ← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _)
  have hQ_diff_int (m : ℕ) : Integrable (fun ω ↦ |Q m ω - multiQuadVar H t ω|) P :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      ((brownianIntegrable_of_bound (P := P) (isStronglyPredictable_simpleHolding (hb_meas m k))
          (hsh_bdd m k) |>.memLp_timeMeasure t).integrable_sq.integral_prod_right.sub
        ((hbi k).memLp_timeMeasure t).integrable_sq.integral_prod_right)).norm.congr
      (.of_forall fun ω ↦ by
        simp only [Pi.sub_apply, Function.uncurry_apply_pair, Real.norm_eq_abs, Q,
          multiQuadVar_apply, itoQuadVar_apply, timeMeasure_def, ← nnvolume_def,
          ← Finset.sum_sub_distrib])
  have hsum_L1 : Tendsto (fun m ↦ ∫ ω,
      |G m ω - multiItoIntegral H t ω| + |Q m ω - multiQuadVar H t ω| ∂P) atTop (𝓝 0) := by
    have hadd := hG_tendsto_L1.add hQ_tendsto_L1
    rw [add_zero] at hadd
    refine hadd.congr fun m ↦ (integral_add (hG_diff_int m) (hQ_diff_int m)).symm
  have htend_meas : TendstoInMeasure P
      (fun m ω ↦ |G m ω - multiItoIntegral H t ω| + |Q m ω - multiQuadVar H t ω|)
      atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    have hconv : ∀ m, eLpNorm
        ((fun ω ↦ |G m ω - multiItoIntegral H t ω| + |Q m ω - multiQuadVar H t ω|) - 0) 1 P =
        ENNReal.ofReal
          (∫ ω, |G m ω - multiItoIntegral H t ω| + |Q m ω - multiQuadVar H t ω| ∂P) :=
      fun m ↦ by
        have hint : Integrable (fun ω ↦ |G m ω - multiItoIntegral H t ω| +
            |Q m ω - multiQuadVar H t ω|) P := (hG_diff_int m).add (hQ_diff_int m)
        rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
        have hnn : ∀ ω,
            0 ≤ |G m ω - multiItoIntegral H t ω| + |Q m ω - multiQuadVar H t ω| :=
          fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
        rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)]
        refine lintegral_congr fun ω ↦ ?_
        rw [Real.eNorm_eq_ofReal (hnn ω)]
    simp_rw [hconv]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum_L1
  obtain ⟨φ, -, hφ_ae⟩ := htend_meas.exists_seq_tendsto_ae
  let E (m : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    Real.exp (θ * G m ω - θ ^ 2 / 2 * Q m ω)
  have hE_eq_grid (m : ℕ) : E m =
      multiGridExp (ρ m) (fun k j ω ↦ if j < N m then θ * b m k j ω else 0) (N m) := by
    ext ω
    dsimp only [E, multiGridExp]
    congr 1
    have hG_eq : θ * G m ω = ∑ j ∈ Finset.range (N m), ∑ k : κ,
        (if j < N m then θ * b m k j ω else 0) *
          (multiWienerCoord k (ρ m (j + 1)) ω - multiWienerCoord k (ρ m j) ω) := by
      simp only [G, simpleGains_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hj' := Finset.mem_range.mp hj
      have h1 : ρ m j ≤ t := hρt m ▸ hρ_mono m hj'.le
      have h2 : ρ m (j + 1) ≤ t := hρt m ▸ hρ_mono m (Nat.succ_le_of_lt hj')
      simp only [hj', ↓reduceIte, min_eq_left h1, min_eq_left h2]; ring
    have hQ_eq : θ ^ 2 / 2 * Q m ω = ∑ j ∈ Finset.range (N m), ∑ k : κ,
        (if j < N m then θ * b m k j ω else 0) ^ 2 * ((ρ m (j + 1) : ℝ) - ρ m j) / 2 := by
      have hQ_k (k : κ) : ∫ u in Set.Ioc 0 t,
          (simpleHolding (ρ m) (N m) (b m k) u ω) ^ 2 ∂nnvolume =
          ∑ j ∈ Finset.range (N m), (b m k j ω) ^ 2 * ((ρ m (j + 1) : ℝ) - ρ m j) := by
        have hpt (u : ℝ≥0) : (simpleHolding (ρ m) (N m) (b m k) u ω) ^ 2 =
            ∑ j ∈ Finset.range (N m),
              (Set.Ioc (ρ m j) (ρ m (j + 1))).indicator (fun _ ↦ (b m k j ω) ^ 2) u := by
          by_cases hex : ∃ j < N m, u ∈ Set.Ioc (ρ m j) (ρ m (j + 1))
          · obtain ⟨j, hj, hmem⟩ := hex
            rw [simpleHolding_of_mem_Ioc ((hρ_mono m).monotoneOn _) hj hmem]
            symm
            rw [Finset.sum_eq_single j]
            · simp [hmem]
            · intro i hi hij
              have hi' := Finset.mem_range.mp hi
              refine Set.indicator_of_notMem (fun hmemi ↦ ?_) _
              rcases lt_or_gt_of_ne hij with hlt | hgt
              · exact hmem.1.not_ge (hmemi.2.trans (hρ_mono m (Nat.succ_le_of_lt hlt)))
              · exact hmemi.1.not_ge (hmem.2.trans (hρ_mono m (Nat.succ_le_of_lt hgt)))
            · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
          · push Not at hex
            have h1 : simpleHolding (ρ m) (N m) (b m k) u ω = 0 := by
              simp only [simpleHolding_def]
              exact Finset.sum_eq_zero fun j hj ↦
                Set.indicator_of_notMem (hex j (Finset.mem_range.mp hj)) _
            rw [h1, zero_pow two_ne_zero]
            symm
            exact Finset.sum_eq_zero fun j hj ↦
              Set.indicator_of_notMem (hex j (Finset.mem_range.mp hj)) _
        simp_rw [hpt]
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' := Finset.mem_range.mp hj
          have hsub : Set.Ioc (ρ m j) (ρ m (j + 1)) ⊆ Set.Ioc 0 t :=
            Set.Ioc_subset_Ioc (hρ0 m ▸ hρ_mono m (Nat.zero_le j))
              (hρt m ▸ hρ_mono m (Nat.succ_le_of_lt hj'))
          rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
            setIntegral_const, smul_eq_mul, mul_comm]
          congr 1
          rw [Measure.real, nnvolume_Ioc, ENNReal.coe_toReal,
            NNReal.coe_sub (hρ_mono m (Nat.le_succ j))]
        · intro j _
          exact (integrableOn_const (hs := by simp [nnvolume_Ioc])).indicator measurableSet_Ioc
      simp only [Q, hQ_k, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hj' := Finset.mem_range.mp hj
      simp only [hj', ↓reduceIte]; ring
    rw [hG_eq, hQ_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_sub_distrib]
  have hE_int (m : ℕ) : Integrable (E m) P ∧ ∫ ω, E m ω ∂P = 1 := by
    rw [hE_eq_grid m]
    exact integral_multiGridExp_eq_one (hρ_mono m)
      (fun k j ↦ by
        by_cases hj : j < N m
        · simp only [hj, ↓reduceIte]; exact (hb_meas m k j hj).measurable.const_mul θ
        · simp only [hj, ↓reduceIte]; exact measurable_const)
      (N m)
  let F (ω : MultiWienerSpace κ) : ℝ :=
    Real.exp (θ * multiItoIntegral H t ω - θ ^ 2 / 2 * multiQuadVar H t ω)
  have hF_meas : AEStronglyMeasurable F P := by
    have hM : AEStronglyMeasurable (multiItoIntegral H t) P :=
      Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        ((hW k).memLp_itoIntegral (hc k) (hbi k) t).aestronglyMeasurable
    have hQ : AEStronglyMeasurable (multiQuadVar H t) P :=
      Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        (((isStronglyPredictable_itoQuadVar (hpred k)).stronglyAdapted t).mono
          (ℱ.le t)).aestronglyMeasurable
    exact Real.continuous_exp.comp_aestronglyMeasurable ((hM.const_mul θ).sub (hQ.const_mul _))
  have hE_tendsto : ∀ᵐ ω ∂P, Tendsto (fun m ↦ ENNReal.ofReal (E (φ m) ω)) atTop
      (𝓝 (ENNReal.ofReal (F ω))) := by
    filter_upwards [hφ_ae] with ω hω
    have hGω : Tendsto (fun m ↦ G (φ m) ω) atTop (𝓝 (multiItoIntegral H t ω)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω
        (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [Real.norm_eq_abs]; exact le_add_of_nonneg_right (abs_nonneg _)
    have hQω : Tendsto (fun m ↦ Q (φ m) ω) atTop (𝓝 (multiQuadVar H t ω)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω
        (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [Real.norm_eq_abs]; exact le_add_of_nonneg_left (abs_nonneg _)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp
        ((hGω.const_mul θ).sub (hQω.const_mul (θ ^ 2 / 2))))
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (F ω) ∂P ≤ 1 := by
    have hliminf : (fun ω ↦ ENNReal.ofReal (F ω)) =ᵐ[P]
        fun ω ↦ Filter.liminf (fun m ↦ ENNReal.ofReal (E (φ m) ω)) atTop :=
      hE_tendsto.mono fun ω hω ↦ hω.liminf_eq.symm
    rw [lintegral_congr_ae hliminf]
    refine (lintegral_liminf_le' fun m ↦
      ((hE_int (φ m)).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal)).trans ?_
    have hconst (m : ℕ) : ∫⁻ ω, ENNReal.ofReal (E (φ m) ω) ∂P = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hE_int (φ m)).1
        (.of_forall fun _ ↦ (Real.exp_pos _).le), (hE_int (φ m)).2, ENNReal.ofReal_one]
    simp_rw [hconst, Filter.liminf_const]
    exact le_rfl
  have hF_int : Integrable F P :=
    ⟨hF_meas, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).mpr
      (hlint_le.trans_lt ENNReal.one_lt_top)⟩
  refine ⟨hF_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
    ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact hlint_le

/-- **Fixed-time Bernstein tail inequality** for bounded multi-Brownian Itô integrals:
$P(|M_t| \ge \lambda \text{ and } \langle M \rangle_t \le R) \le 2 \exp(-\lambda^2 / (2R))$. -/
theorem measure_abs_multiItoIntegral_ge_le (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hpred : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k))
    (hbdd : ∀ k u ω, |H k u ω| ≤ K) (t : ℝ≥0) {lam R : ℝ}
    (hlam : 0 < lam) (hR : 0 < R) :
    multiWienerMeasure κ {ω | lam ≤ |multiItoIntegral H t ω| ∧ multiQuadVar H t ω ≤ R} ≤
      ENNReal.ofReal (2 * Real.exp (-(lam ^ 2 / (2 * R)))) := by
  let P := multiWienerMeasure κ
  have hside (s : ℝ) (hs : |s| = 1) :
      P {ω | lam ≤ s * multiItoIntegral H t ω ∧ multiQuadVar H t ω ≤ R} ≤
        ENNReal.ofReal (Real.exp (-(lam ^ 2 / (2 * R)))) := by
    let θ : ℝ := s * (lam / R)
    have hθ_sq : θ ^ 2 = (lam / R) ^ 2 := by
      dsimp only [θ]; rw [mul_pow, ← sq_abs s, hs, one_pow, one_mul]
    obtain ⟨hint, hle1⟩ := integral_exp_multiItoIntegral_le_one H hK hpred hbdd θ t
    have hsub : {ω | lam ≤ s * multiItoIntegral H t ω ∧ multiQuadVar H t ω ≤ R} ⊆
        {ω | ENNReal.ofReal (Real.exp (lam ^ 2 / (2 * R))) ≤
          ENNReal.ofReal (Real.exp (θ * multiItoIntegral H t ω -
            θ ^ 2 / 2 * multiQuadVar H t ω))} := fun ω ⟨h1, h2⟩ ↦ by
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have h1' : lam ^ 2 / R ≤ θ * multiItoIntegral H t ω := by
        have := mul_le_mul_of_nonneg_left h1 (div_nonneg hlam.le hR.le)
        calc lam ^ 2 / R = (lam / R) * lam := by ring
          _ ≤ (lam / R) * (s * multiItoIntegral H t ω) := this
          _ = θ * multiItoIntegral H t ω := by dsimp only [θ]; ring
      have h2' : θ ^ 2 / 2 * multiQuadVar H t ω ≤ lam ^ 2 / (2 * R) := by
        rw [hθ_sq]
        have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (lam / R) ^ 2 / 2)
        calc (lam / R) ^ 2 / 2 * multiQuadVar H t ω ≤ (lam / R) ^ 2 / 2 * R := this
          _ = lam ^ 2 / (2 * R) := by field_simp
      have hhalf : lam ^ 2 / R - lam ^ 2 / (2 * R) = lam ^ 2 / (2 * R) := by ring
      linarith
    have hmarkov := mul_meas_ge_le_lintegral₀
      (hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (ENNReal.ofReal (Real.exp (lam ^ 2 / (2 * R))))
    have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * multiItoIntegral H t ω -
        θ ^ 2 / 2 * multiQuadVar H t ω)) ∂P ≤ 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact (ENNReal.ofReal_le_ofReal hle1).trans_eq ENNReal.ofReal_one
    have hmul : ENNReal.ofReal (Real.exp (lam ^ 2 / (2 * R))) *
        P {ω | lam ≤ s * multiItoIntegral H t ω ∧ multiQuadVar H t ω ≤ R} ≤ 1 :=
      (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hlint)
    have hpos : ENNReal.ofReal (Real.exp (lam ^ 2 / (2 * R))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hne_top : ENNReal.ofReal (Real.exp (lam ^ 2 / (2 * R))) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc P {ω | lam ≤ s * multiItoIntegral H t ω ∧ multiQuadVar H t ω ≤ R}
        ≤ (ENNReal.ofReal (Real.exp (lam ^ 2 / (2 * R))))⁻¹ := by
          rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact hmul
      _ = ENNReal.ofReal (Real.exp (-(lam ^ 2 / (2 * R)))) := by
          rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg]
  have hunion : {ω | lam ≤ |multiItoIntegral H t ω| ∧ multiQuadVar H t ω ≤ R} ⊆
      {ω | lam ≤ (1 : ℝ) * multiItoIntegral H t ω ∧ multiQuadVar H t ω ≤ R} ∪
      {ω | lam ≤ (-1 : ℝ) * multiItoIntegral H t ω ∧ multiQuadVar H t ω ≤ R} := by
    intro ω ⟨h1, h2⟩
    rcases le_abs.mp h1 with hpos | hneg
    · exact Or.inl ⟨by simpa using hpos, h2⟩
    · exact Or.inr ⟨by simpa using hneg, h2⟩
  calc P {ω | lam ≤ |multiItoIntegral H t ω| ∧ multiQuadVar H t ω ≤ R}
      ≤ P {ω | lam ≤ (1 : ℝ) * multiItoIntegral H t ω ∧ multiQuadVar H t ω ≤ R} +
        P {ω | lam ≤ (-1 : ℝ) * multiItoIntegral H t ω ∧ multiQuadVar H t ω ≤ R} :=
        (measure_mono hunion).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-(lam ^ 2 / (2 * R)))) +
        ENNReal.ofReal (Real.exp (-(lam ^ 2 / (2 * R)))) :=
        add_le_add (hside 1 (by simp)) (hside (-1) (by simp))
    _ = ENNReal.ofReal (2 * Real.exp (-(lam ^ 2 / (2 * R)))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul]

/-- Truncating an integrand `H` to `(a, b]` shifts the multi-Brownian Itô integral to the
increment `M_b - M_a`. -/
lemma multiItoIntegral_indicator_Ioc_ae_eq (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    (hbi : ∀ k, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {a b : ℝ≥0} (hab : a ≤ b) :
    multiItoIntegral (fun k u ω ↦ if a < u ∧ u ≤ b then H k u ω else 0) b =ᵐ[
        multiWienerMeasure κ]
      fun ω ↦ multiItoIntegral H b ω - multiItoIntegral H a ω := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous (fun u ↦ multiWienerCoord k u ω) :=
    Filter.Eventually.of_forall (continuous_multiWienerCoord k)
  have hcoord (k : κ) : (hW k).itoIntegral
      (fun u ω ↦ if a < u ∧ u ≤ b then H k u ω else 0) b =ᵐ[P]
      fun ω ↦ (hW k).itoIntegral (H k) b ω - (hW k).itoIntegral (H k) a ω := by
    have heq : (fun u ω ↦ if a < u ∧ u ≤ b then H k u ω else 0) =
        (fun u ω ↦ if u ≤ b then H k u ω else 0) -
        (fun u ω ↦ if u ≤ a then H k u ω else 0) := by
      ext u ω; simp only [Pi.sub_apply]
      by_cases hub : u ≤ b <;> by_cases hua : u ≤ a
      · have : ¬ a < u := not_lt.mpr hua; simp [hub, hua, this]
      · have : a < u := lt_of_not_ge hua; simp [hub, hua, this]
      · exact absurd (hua.trans hab) hub
      · simp [hub, hua]
    rw [heq]
    have hsub := ((hW k).itoIntegral_sub_indist (hc k) ((hbi k).ite_le_const b)
      ((hbi k).ite_le_const a)).ae_eq_eval b
    have hstopb := ((hW k).itoIntegral_indicator_Iic_indist (hc k) (hbi k) b).ae_eq_eval b
    have hstopa := ((hW k).itoIntegral_indicator_Iic_indist (hc k) (hbi k) a).ae_eq_eval b
    filter_upwards [hsub, hstopb, hstopa] with ω h1 h2 h3
    simp only [Pi.sub_apply, min_self, min_eq_right hab] at h1 h2 h3
    rw [h1, h2, h3]
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  simp only [multiItoIntegral_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ hω k

/-- **Interval Bernstein tail inequality** for bounded multi-Brownian Itô integral increments on
`[a, b]`. -/
theorem measure_abs_multiItoIntegral_sub_ge_le (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hpred : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k))
    (hbdd : ∀ k u ω, |H k u ω| ≤ K) {a b : ℝ≥0} (hab : a ≤ b)
    {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R) :
    multiWienerMeasure κ {ω | lam ≤ |multiItoIntegral H b ω - multiItoIntegral H a ω| ∧
        multiQuadVar H b ω - multiQuadVar H a ω ≤ R} ≤
      ENNReal.ofReal (2 * Real.exp (-(lam ^ 2 / (2 * R)))) := by
  let P := multiWienerMeasure κ
  let H' (k : κ) (u : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    if a < u ∧ u ≤ b then H k u ω else 0
  have hbi (k : κ) := brownianIntegrable_of_bound (P := P) (hpred k) (hbdd k)
  have hpred' (k : κ) : IsStronglyPredictable (multiWienerFiltration κ) (H' k) := by
    have heq : H' k = (fun u ω ↦ if u ≤ b then H k u ω else 0) -
        (fun u ω ↦ if u ≤ a then H k u ω else 0) := by
      ext u ω; simp only [H', Pi.sub_apply]
      by_cases hub : u ≤ b <;> by_cases hua : u ≤ a
      · simp [hub, hua, not_lt.mpr hua]
      · simp [hub, hua, lt_of_not_ge hua]
      · exact absurd (hua.trans hab) hub
      · simp [hub, hua]
    rw [heq]
    exact ((hbi k).ite_le_const b).isStronglyPredictable.sub
      ((hbi k).ite_le_const a).isStronglyPredictable
  have hbdd' (k : κ) (u : ℝ≥0) (ω : MultiWienerSpace κ) : |H' k u ω| ≤ K := by
    dsimp only [H']; split_ifs
    · exact hbdd k u ω
    · rw [abs_zero]; exact hK
  have haeM := multiItoIntegral_indicator_Ioc_ae_eq H hbi hab
  have hQ_eq (ω : MultiWienerSpace κ) :
      multiQuadVar H' b ω = multiQuadVar H b ω - multiQuadVar H a ω := by
    simp only [multiQuadVar_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hhi (t : ℝ≥0) : IntegrableOn (fun u ↦ (H k u ω) ^ 2) (Set.Ioc 0 t) nnvolume := by
      have hm : Measurable (fun u ↦ H k u ω) :=
        ((hpred k).mono (multiWienerFiltration κ).predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)
      exact IntegrableOn.of_bound (by simp [nnvolume_Ioc]) (hm.pow_const 2).aestronglyMeasurable
        (K ^ 2) (.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_sq]; exact sq_le_sq.mpr ((hbdd k u ω).trans (le_abs_self K)))
    have hsplit : itoQuadVar (H k) b ω - itoQuadVar (H k) a ω =
        ∫ u in Set.Ioc a b, (H k u ω) ^ 2 ∂nnvolume := by
      simp only [itoQuadVar_apply]
      rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le hab,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
          measurableSet_Ioc (hhi a) ((hhi b).mono_set (Set.Ioc_subset_Ioc_left zero_le)),
        add_sub_cancel_left]
    rw [hsplit, itoQuadVar_apply, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext u
    by_cases h1 : u ∈ Set.Ioc 0 b <;> by_cases h2 : u ∈ Set.Ioc a b
    · simp [H', h1, h2, h2.1, h2.2]
    · simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, H']
      have hnot : ¬ (a < u ∧ u ≤ b) := fun h ↦ h2 h
      simp [hnot]
    · exact absurd ⟨zero_le.trans_lt h2.1, h2.2⟩ h1
    · simp [h1, h2]
  have hmeas_eq : P {ω | lam ≤ |multiItoIntegral H b ω - multiItoIntegral H a ω| ∧
      multiQuadVar H b ω - multiQuadVar H a ω ≤ R} =
      P {ω | lam ≤ |multiItoIntegral H' b ω| ∧ multiQuadVar H' b ω ≤ R} := by
    refine measure_congr ?_
    filter_upwards [haeM] with ω hω
    simp only [hQ_eq ω,
      show multiItoIntegral H' b ω = multiItoIntegral H b ω - multiItoIntegral H a ω from hω]
  rw [hmeas_eq]
  exact measure_abs_multiItoIntegral_ge_le H' hK hpred' hbdd' b hlam hR

/-- Elementary inequality $x^4 \le 24 (e^x + e^{-x})$ for all $x \in \mathbb{R}$. -/
private lemma pow_four_le_exp_add_exp_neg (x : ℝ) :
    x ^ 4 ≤ 24 * (Real.exp x + Real.exp (-x)) := by
  have hnonneg (y : ℝ) (hy : 0 ≤ y) : y ^ 4 ≤ 24 * Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg hy 5
    have hterm : y ^ 4 / (4 : ℕ).factorial ≤
        ∑ i ∈ Finset.range 5, y ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ y ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (by decide : 4 ∈ Finset.range 5)
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac] at hterm
    linarith [hterm.trans hsum]
  rcases le_total 0 x with hx | hx
  · linarith [hnonneg x hx, Real.exp_pos (-x)]
  · have h := hnonneg (-x) (neg_nonneg.mpr hx)
    rw [show (-x) ^ 4 = x ^ 4 by ring] at h
    linarith [Real.exp_pos x]

/-- **Fourth-moment increment bound** for bounded multi-Brownian Itô integrals:
$\mathbb{E}[(M_b - M_a)^4] \le 80 (|\kappa| K^2 (b - a))^2$. -/
theorem integral_pow_four_multiItoIntegral_sub_le
    (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hpred : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k))
    (hbdd : ∀ k u ω, |H k u ω| ≤ K) {a b : ℝ≥0} (hab : a ≤ b) :
    Integrable (fun ω ↦ (multiItoIntegral H b ω - multiItoIntegral H a ω) ^ 4)
        (multiWienerMeasure κ) ∧
      ∫ ω, (multiItoIntegral H b ω - multiItoIntegral H a ω) ^ 4 ∂(multiWienerMeasure κ) ≤
        80 * ((Fintype.card κ : ℝ) * K ^ 2 * ((b : ℝ) - a)) ^ 2 := by
  let P := multiWienerMeasure κ
  let H' (k : κ) (u : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    if a < u ∧ u ≤ b then H k u ω else 0
  have hbi (k : κ) := brownianIntegrable_of_bound (P := P) (hpred k) (hbdd k)
  have hpred' (k : κ) : IsStronglyPredictable (multiWienerFiltration κ) (H' k) := by
    have heq : H' k = (fun u ω ↦ if u ≤ b then H k u ω else 0) -
        (fun u ω ↦ if u ≤ a then H k u ω else 0) := by
      ext u ω; simp only [H', Pi.sub_apply]
      by_cases hub : u ≤ b <;> by_cases hua : u ≤ a
      · simp [hub, hua, not_lt.mpr hua]
      · simp [hub, hua, lt_of_not_ge hua]
      · exact absurd (hua.trans hab) hub
      · simp [hub, hua]
    rw [heq]
    exact ((hbi k).ite_le_const b).isStronglyPredictable.sub
      ((hbi k).ite_le_const a).isStronglyPredictable
  have hbdd' (k : κ) (u : ℝ≥0) (ω : MultiWienerSpace κ) : |H' k u ω| ≤ K := by
    dsimp only [H']; split_ifs
    · exact hbdd k u ω
    · rw [abs_zero]; exact hK
  have haeM := multiItoIntegral_indicator_Ioc_ae_eq H hbi hab
  let R : ℝ := (Fintype.card κ : ℝ) * K ^ 2 * ((b : ℝ) - a)
  have hR_nn : 0 ≤ R := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))
  have hQ_le (ω : MultiWienerSpace κ) : multiQuadVar H' b ω ≤ R := by
    simp only [multiQuadVar_apply, itoQuadVar_apply]
    have hterm (k : κ) : ∫ u in Set.Ioc 0 b, (H' k u ω) ^ 2 ∂nnvolume ≤
        K ^ 2 * ((b : ℝ) - a) := by
      have hpt (u : ℝ≥0) : (H' k u ω) ^ 2 ≤
          (Set.Ioc a b).indicator (fun _ ↦ K ^ 2) u := by
        dsimp only [H']
        by_cases hu : u ∈ Set.Ioc a b
        · simp only [hu.1, hu.2, and_self, ↓reduceIte, Set.indicator_of_mem hu]
          exact sq_le_sq.mpr ((hbdd k u ω).trans (le_abs_self K))
        · have hnot : ¬ (a < u ∧ u ≤ b) := fun h ↦ hu h
          simp only [hnot, ↓reduceIte, zero_pow two_ne_zero, Set.indicator_of_notMem hu, le_rfl]
      have hm : Measurable (fun u ↦ H' k u ω) :=
        ((hpred' k).mono (multiWienerFiltration κ).predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)
      have hint1 : IntegrableOn (fun u ↦ (H' k u ω) ^ 2) (Set.Ioc 0 b) nnvolume :=
        IntegrableOn.of_bound (by simp [nnvolume_Ioc]) (hm.pow_const 2).aestronglyMeasurable
          (K ^ 2) (.of_forall fun u ↦ by
            rw [Real.norm_eq_abs, abs_sq]
            exact sq_le_sq.mpr ((hbdd' k u ω).trans (le_abs_self K)))
      have hint2 : IntegrableOn (fun u ↦ (Set.Ioc a b).indicator (fun _ ↦ K ^ 2) u)
          (Set.Ioc 0 b) nnvolume :=
        (integrableOn_const (hs := by simp [nnvolume_Ioc])).indicator measurableSet_Ioc
      refine (setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun u _ ↦ hpt u).trans ?_
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left zero_le), setIntegral_const, smul_eq_mul,
        mul_comm, Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hab]
    calc ∑ k : κ, ∫ u in Set.Ioc 0 b, (H' k u ω) ^ 2 ∂nnvolume
        ≤ ∑ _k : κ, (K ^ 2 * ((b : ℝ) - a)) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = R := by simp [R, mul_assoc]
  have hM_meas : AEStronglyMeasurable (multiItoIntegral H' b) P :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      ((isFilteredPreBrownianReal_multiWienerCoord k).memLp_itoIntegral
        (.of_forall (continuous_multiWienerCoord k))
        (brownianIntegrable_of_bound (P := P) (hpred' k) (hbdd' k)) b).aestronglyMeasurable
  by_cases hR0 : R = 0
  · have hM0 : multiItoIntegral H' b =ᵐ[P] 0 := by
      have hcoord0 (k : κ) : (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
          (H' k) b =ᵐ[P] 0 := by
        have hsq := (isFilteredPreBrownianReal_multiWienerCoord k).integral_sq_itoIntegral
          (.of_forall (continuous_multiWienerCoord k))
          (brownianIntegrable_of_bound (P := P) (hpred' k) (hbdd' k)) b
        have hQ0 : ∫ p, (H' k p.1 p.2) ^ 2 ∂((timeMeasure b).prod P) = 0 := by
          have hint : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦ (H' k p.1 p.2) ^ 2)
              ((timeMeasure b).prod P) :=
            ((brownianIntegrable_of_bound (P := P) (hpred' k)
              (hbdd' k)).memLp_timeMeasure b).integrable_sq
          rw [integral_prod_symm _ hint]
          have hle0 : ∫ ω, (∫ u, (H' k u ω) ^ 2 ∂timeMeasure b) ∂P ≤ 0 := by
            have hle_R (ω : MultiWienerSpace κ) :
                ∫ u, (H' k u ω) ^ 2 ∂timeMeasure b ≤ R := by
              calc ∫ u, (H' k u ω) ^ 2 ∂timeMeasure b
                  = itoQuadVar (H' k) b ω := by
                    simp [itoQuadVar_apply, timeMeasure_def, ← nnvolume_def]
                _ ≤ multiQuadVar H' b ω := by
                    rw [multiQuadVar_apply]
                    exact Finset.single_le_sum
                      (f := fun j ↦ itoQuadVar (H' j) b ω)
                      (fun j _ ↦ by
                        rw [itoQuadVar_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _)
                      (Finset.mem_univ k)
                _ ≤ R := hQ_le ω
            calc ∫ ω, (∫ u, (H' k u ω) ^ 2 ∂timeMeasure b) ∂P
                ≤ ∫ _ω, R ∂P :=
                  integral_mono hint.integral_prod_right (integrable_const R) hle_R
              _ = 0 := by simp [hR0]
          exact le_antisymm hle0 (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        rw [hQ0] at hsq
        have hnn := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
          ((isFilteredPreBrownianReal_multiWienerCoord k).memLp_itoIntegral
            (.of_forall (continuous_multiWienerCoord k))
            (brownianIntegrable_of_bound (P := P) (hpred' k) (hbdd' k)) b).integrable_sq).mp hsq
        filter_upwards [hnn] with ω hω; exact sq_eq_zero_iff.mp hω
      filter_upwards [ae_all_iff.mpr hcoord0] with ω hω
      simp [multiItoIntegral_apply, hω]
    have hzero :
        (fun ω ↦ (multiItoIntegral H b ω - multiItoIntegral H a ω) ^ 4) =ᵐ[P] 0 := by
      filter_upwards [haeM, hM0] with ω h1 h2
      have : multiItoIntegral H b ω - multiItoIntegral H a ω = 0 := h1.symm.trans h2
      simp [this]
    refine ⟨(integrable_zero _ _ _).congr hzero.symm, ?_⟩
    rw [integral_congr_ae hzero]
    have hR0' : (Fintype.card κ : ℝ) * K ^ 2 * ((b : ℝ) - a) = 0 := hR0
    rw [hR0']; simp
  · have hR_pos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
    let θ : ℝ := (Real.sqrt R)⁻¹
    have hθ_sq : θ ^ 2 = R⁻¹ := by
      dsimp only [θ]; rw [inv_pow, Real.sq_sqrt hR_nn]
    obtain ⟨hint_pos, hle_pos⟩ := integral_exp_multiItoIntegral_le_one H' hK hpred' hbdd' θ b
    obtain ⟨hint_neg, hle_neg⟩ :=
      integral_exp_multiItoIntegral_le_one H' hK hpred' hbdd' (-θ) b
    have hdom_int : Integrable (fun ω ↦ 24 * R ^ 2 * Real.exp (1 / 2) *
        (Real.exp (θ * multiItoIntegral H' b ω - θ ^ 2 / 2 * multiQuadVar H' b ω) +
         Real.exp ((-θ) * multiItoIntegral H' b ω - (-θ) ^ 2 / 2 * multiQuadVar H' b ω))) P :=
      (hint_pos.add hint_neg).const_mul _
    have hpt_le (ω : MultiWienerSpace κ) :
        (multiItoIntegral H' b ω) ^ 4 ≤ 24 * R ^ 2 * Real.exp (1 / 2) *
          (Real.exp (θ * multiItoIntegral H' b ω - θ ^ 2 / 2 * multiQuadVar H' b ω) +
           Real.exp ((-θ) * multiItoIntegral H' b ω - (-θ) ^ 2 / 2 * multiQuadVar H' b ω)) := by
      have h1 := pow_four_le_exp_add_exp_neg (θ * multiItoIntegral H' b ω)
      have hθ4 : R ^ 2 * (θ * multiItoIntegral H' b ω) ^ 4 = (multiItoIntegral H' b ω) ^ 4 := by
        calc R ^ 2 * (θ * multiItoIntegral H' b ω) ^ 4
            = (R * θ ^ 2) ^ 2 * (multiItoIntegral H' b ω) ^ 4 := by ring
          _ = (multiItoIntegral H' b ω) ^ 4 := by rw [hθ_sq, mul_inv_cancel₀ hR0]; ring
      have h2 : θ ^ 2 / 2 * multiQuadVar H' b ω ≤ 1 / 2 := by
        rw [hθ_sq]
        calc R⁻¹ / 2 * multiQuadVar H' b ω ≤ R⁻¹ / 2 * R :=
              mul_le_mul_of_nonneg_left (hQ_le ω) (by positivity)
          _ = 1 / 2 := by field_simp
      have hexp1 : Real.exp (θ * multiItoIntegral H' b ω) ≤ Real.exp (1 / 2) *
          Real.exp (θ * multiItoIntegral H' b ω - θ ^ 2 / 2 * multiQuadVar H' b ω) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hexp2 : Real.exp (-(θ * multiItoIntegral H' b ω)) ≤ Real.exp (1 / 2) *
          Real.exp ((-θ) * multiItoIntegral H' b ω - (-θ) ^ 2 / 2 * multiQuadVar H' b ω) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by
          rw [neg_sq, neg_mul]; linarith)
      calc (multiItoIntegral H' b ω) ^ 4
          = R ^ 2 * (θ * multiItoIntegral H' b ω) ^ 4 := hθ4.symm
        _ ≤ R ^ 2 * (24 * (Real.exp (θ * multiItoIntegral H' b ω) +
            Real.exp (-(θ * multiItoIntegral H' b ω)))) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
        _ ≤ R ^ 2 * (24 * (Real.exp (1 / 2) *
            Real.exp (θ * multiItoIntegral H' b ω - θ ^ 2 / 2 * multiQuadVar H' b ω) +
            Real.exp (1 / 2) *
            Real.exp ((-θ) * multiItoIntegral H' b ω - (-θ) ^ 2 / 2 * multiQuadVar H' b ω))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add hexp1 hexp2) (by norm_num)) (sq_nonneg R)
        _ = _ := by ring
    have hint_M' : Integrable (fun ω ↦ (multiItoIntegral H' b ω) ^ 4) P :=
      hdom_int.mono' (hM_meas.pow 4) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt_le ω)
    have hbound_M' : ∫ ω, (multiItoIntegral H' b ω) ^ 4 ∂P ≤ 80 * R ^ 2 := by
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 5 / 3 := by
        have hbd := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero] at hbd
        norm_num [Nat.factorial] at hbd
        linarith [(abs_le.mp hbd).2]
      calc ∫ ω, (multiItoIntegral H' b ω) ^ 4 ∂P
          ≤ ∫ ω, 24 * R ^ 2 * Real.exp (1 / 2) *
              (Real.exp (θ * multiItoIntegral H' b ω - θ ^ 2 / 2 * multiQuadVar H' b ω) +
               Real.exp ((-θ) * multiItoIntegral H' b ω -
                 (-θ) ^ 2 / 2 * multiQuadVar H' b ω)) ∂P :=
            integral_mono hint_M' hdom_int hpt_le
        _ = 24 * R ^ 2 * Real.exp (1 / 2) *
              ((∫ ω, Real.exp (θ * multiItoIntegral H' b ω -
                  θ ^ 2 / 2 * multiQuadVar H' b ω) ∂P) +
               (∫ ω, Real.exp ((-θ) * multiItoIntegral H' b ω -
                  (-θ) ^ 2 / 2 * multiQuadVar H' b ω) ∂P)) := by
            rw [integral_const_mul, integral_add hint_pos hint_neg]
        _ ≤ 24 * R ^ 2 * Real.exp (1 / 2) * (1 + 1) :=
            mul_le_mul_of_nonneg_left (add_le_add hle_pos hle_neg) (by positivity)
        _ = 48 * Real.exp (1 / 2) * R ^ 2 := by ring
        _ ≤ 48 * (5 / 3 : ℝ) * R ^ 2 := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_half (by norm_num)) (sq_nonneg R)
        _ = 80 * R ^ 2 := by ring
    refine ⟨hint_M'.congr (haeM.mono fun _ h ↦ congrArg (· ^ 4) h), ?_⟩
    rw [integral_congr_ae (haeM.mono fun _ h ↦ (congrArg (· ^ 4) h).symm)]
    exact hbound_M'

end ExponentialAndMoments

end ProbabilityTheory
