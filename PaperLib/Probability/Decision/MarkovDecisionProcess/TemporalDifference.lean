module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.MarkovKernelIteration
public import PaperLib.Probability.Decision.MarkovDecisionProcess.TemporalDifferenceIterates

import PaperLib.Probability.Decision.MarkovDecisionProcess.LaggedTemporalDifference
import PaperLib.Probability.StochasticApproximation.HarmonicStepEnvelope

/-!
# Asynchronous Tabular Temporal-Difference Learning with State Aggregation

This module establishes the finite-time high-probability $\ell_\infty$ sample-complexity bound
`ProbabilityTheory.tabular_td_error_bound` for asynchronous aggregated tabular TD(0) stochastic
approximation along a discrete-time finite-state Markov trajectory $Z : \mathbb{N} \to \Omega \to
X$, building on `MarkovKernelIteration`, `TemporalDifferenceIterates`,
`LaggedTemporalDifference`, and `HarmonicStepEnvelope`.

## Main declarations

* `ProbabilityTheory.tabular_td_error_bound`: under $k_0$-step geometric exploration across
  aggregated fibers $\phi^{-1}(\{y\})$ and polynomial step sizes $\eta_k = h / (k + k_1)$, the
  TD(0) iterates concentrate around any bounded aggregated target $\widehat{Q} : Y \to \mathbb{R}$
  within oscillation $\varepsilon_{\mathrm{osc}}$ of the Bellman fixed point $Q^\star$ at rate
  $O((T + k_1)^{-1/2}) + O((T + k_1)^{-1}) + \frac{1 + \gamma}{1 - \sqrt{\gamma}}\,
  \varepsilon_{\mathrm{osc}}$ with probability at least $1 - \delta$.
* `ProbabilityTheory.exists_nontrivial_tabular_td_witness`: non-degenerate two-state Markov-chain
  witness on `Fin 2` jointly inhabiting all hypotheses of `tabular_td_error_bound`.

## References

* Donghao Ying, Yunkai Zhang, Yuhao Ding, Alec Koppel, Javad Lavaei, *Scalable Primal-Dual
  Actor-Critic Method for Safe Multi-Agent RL with General Utilities*, arXiv:2305.17568 (2023)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma mul_div_sub_one_le_sqrt {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ha2 : 2 ≤ a)
    (ha_γ : 1 / (1 - Real.sqrt γ) ≤ a) :
    γ * (a / (a - 1)) ≤ Real.sqrt γ := by
  by_cases hγz : γ = 0
  · simp [hγz]
  · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγz)
    have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
    have hsγ1 : Real.sqrt γ < 1 := by rw [Real.sqrt_lt' zero_lt_one]; simpa using hγ1
    have h1s : 0 < 1 - Real.sqrt γ := sub_pos.mpr hsγ1
    have ha1 : 0 < a - 1 := by linarith
    have hmul : 1 ≤ a * (1 - Real.sqrt γ) := (div_le_iff₀ h1s).mp ha_γ
    have h_as : a * Real.sqrt γ ≤ a - 1 := by linarith
    rw [← mul_div_assoc, div_le_iff₀ ha1]
    calc
      γ * a = (Real.sqrt γ * Real.sqrt γ) * a := by rw [Real.mul_self_sqrt hγ0]
      _ = Real.sqrt γ * (a * Real.sqrt γ) := by ring
      _ ≤ Real.sqrt γ * (a - 1) := mul_le_mul_of_nonneg_left h_as hsγ.le

private lemma td_lag_increment_le {X Y : Type*} [DecidableEq Y] (φ : X → Y) (r : X → ℝ)
    {γ M_r h k₁ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hMr0 : 0 ≤ M_r) (hr : ∀ x, |r x| ≤ M_r)
    (hh0 : 0 < h) (k₀ : ℕ) (hk1_pos : 0 < k₁) (hk1_k0 : (k₀ : ℝ) ≤ k₁) (z : ℕ → X)
      (t : ℕ) (htk : k₀ ≤ t) (y' : Y)
      (hη_bounds : ∀ k : ℕ, 0 ≤ h / ((k : ℝ) + k₁) ∧ h / ((k : ℝ) + k₁) ≤ 1) :
      |tdIterates φ r γ (fun k ↦ h / ((k : ℝ) + k₁)) 0 z t y' -
        tdIterates φ r γ (fun k ↦ h / ((k : ℝ) + k₁)) 0 z (t - k₀) y'| ≤
        (4 * M_r / (1 - γ) + 2 * M_r) * h * k₀ / ((t : ℝ) + k₁) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hQ0 : ∀ y : Y, |(0 : Y → ℝ) y| ≤ M_r / (1 - γ) := fun _ ↦ by
    simp [div_nonneg hMr0 h1γ.le]
  have htel : tdIterates φ r γ (fun k ↦ h / ((k : ℝ) + k₁)) 0 z t y' -
      tdIterates φ r γ (fun k ↦ h / ((k : ℝ) + k₁)) 0 z (t - k₀) y' =
      ∑ u ∈ Finset.Ico (t - k₀) t,
        (tdIterates φ r γ (fun k ↦ h / ((k : ℝ) + k₁)) 0 z (u + 1) y' -
          tdIterates φ r γ (fun k ↦ h / ((k : ℝ) + k₁)) 0 z u y') :=
    (Finset.sum_Ico_sub
      (fun u ↦ tdIterates φ r γ (fun k ↦ h / ((k : ℝ) + k₁)) 0 z u y') (Nat.sub_le t k₀)).symm
  rw [htel]
  have ht_pos : 0 < (t : ℝ) + k₁ := by linarith [Nat.cast_nonneg (α := ℝ) t]
  calc
    |∑ u ∈ Finset.Ico (t - k₀) t,
        (tdIterates φ r γ (fun k ↦ h / ((k : ℝ) + k₁)) 0 z (u + 1) y' -
          tdIterates φ r γ (fun k ↦ h / ((k : ℝ) + k₁)) 0 z u y')| ≤
        ∑ u ∈ Finset.Ico (t - k₀) t,
          (4 * M_r / (1 - γ) + 2 * M_r) * h / ((t : ℝ) + k₁) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu ↦ ?_)
      have hu_lo : t - k₀ ≤ u := (Finset.mem_Ico.mp hu).1
      have hinc := abs_tdIterates_succ_sub_le (φ := φ) hγ0 hγ1 hMr0 hr hQ0 hη_bounds z u y'
      have hu_den_ge : ((t : ℝ) + k₁) / 2 ≤ (u : ℝ) + k₁ := by
        have hcast : (t : ℝ) - k₀ ≤ (u : ℝ) := by
          have : ((t - k₀ : ℕ) : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr hu_lo
          rwa [Nat.cast_sub htk] at this
        linarith
      have hη_le : h / ((u : ℝ) + k₁) ≤ 2 * h / ((t : ℝ) + k₁) :=
        (div_le_div_of_nonneg_left hh0.le (by positivity) hu_den_ge).trans_eq
          (by field_simp [ht_pos.ne'])
      calc
        |tdIterates φ r γ (fun k ↦ h / ((k : ℝ) + k₁)) 0 z (u + 1) y' -
            tdIterates φ r γ (fun k ↦ h / ((k : ℝ) + k₁)) 0 z u y'| ≤
            (2 * h / ((t : ℝ) + k₁)) * (2 * M_r / (1 - γ)) :=
          hinc.trans (mul_le_mul_of_nonneg_right hη_le
            (div_nonneg (mul_nonneg (by norm_num) hMr0) h1γ.le))
        _ = (4 * M_r / (1 - γ)) * h / ((t : ℝ) + k₁) := by ring
        _ ≤ (4 * M_r / (1 - γ) + 2 * M_r) * h / ((t : ℝ) + k₁) := by
          gcongr; linarith
    _ = (4 * M_r / (1 - γ) + 2 * M_r) * h * k₀ / ((t : ℝ) + k₁) := by
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [Nat.sub_sub_self htk]; ring

private def tdPrefixIdx (k₀ k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k₀ + 1)).biUnion fun r₀ ↦
    (Finset.Icc 1 ((k - r₀) / (k₀ + 1))).image fun N ↦ (r₀, N)

private def tdAllIdx (Y : Type*) [Fintype Y] (k₀ T : ℕ) : Finset (Y × ℕ × (ℕ × ℕ)) :=
  Finset.univ ×ˢ ((Finset.Ico (k₀ + 1) (T + 1)).biUnion fun k ↦
    (tdPrefixIdx k₀ k).image fun p ↦ (k, p))

private def tdBadEvent {Ω X Y : Type*} [Fintype X] [DecidableEq Y] (K : X → PMF X) (φ : X → Y)
    (r : X → ℝ) (γ : ℝ) (Z : ℕ → Ω → X) (k₀ : ℕ) (a k₁ h εBar L : ℝ) :
    (Y × ℕ × (ℕ × ℕ)) → Set Ω := fun ⟨y, k, r₀, N⟩ ↦
  let tSeq : ℕ → ℕ := fun j ↦ j * (k₀ + 1) + k₀ + r₀
  let dSeq : ℕ → Ω → ℝ := fun j ω ↦
    harmonicStepProd a k₁ (tSeq j + 1) k * (h / ((tSeq j : ℝ) + k₁)) *
      tdLagResidual K φ r γ (fun n ↦ h / ((n : ℝ) + k₁)) Z k₀ (tSeq j) y ω
  let bSeq : ℕ → ℝ := fun j ↦
    harmonicStepProd a k₁ (tSeq j + 1) k * (h / ((tSeq j : ℝ) + k₁)) * εBar
  let V : ℝ := ∑ j ∈ Finset.range N, bSeq j ^ 2
  {ω | Real.sqrt (2 * V * L) < |∑ j ∈ Finset.range N, dSeq j ω|}

private lemma td_bad_union_bound {Ω X Y : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X}
    (K : X → PMF X) (hZ : ∀ k, Measurable[ℱ k] (Z k))
    (hMarkov : ∀ (k : ℕ) (f : X → ℝ),
      P[fun ω ↦ f (Z (k + 1) ω) | ℱ k] =ᵐ[P]
        fun ω ↦ ∑ x' : X, (K (Z k ω) x').toReal * f x')
    (φ : X → Y) (r : X → ℝ) {γ M_r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hMr0 : 0 ≤ M_r)
    (hr : ∀ x, |r x| ≤ M_r) {k₀ T : ℕ} (hk₀ : 0 < k₀) (hT : 1 ≤ T)
    {a k₁ h δ : ℝ} (ha2 : 2 ≤ a) (hk1_4a : 4 * a ≤ k₁) (hh0 : 0 < h)
    (hη : ∀ k : ℕ, 0 ≤ h / ((k : ℝ) + k₁) ∧ h / ((k : ℝ) + k₁) ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hεBar_pos : 0 < 4 * M_r / (1 - γ) + 2 * M_r) :
    let εBar := 4 * M_r / (1 - γ) + 2 * M_r
    let L := Real.log (2 * k₀ * (T : ℝ) ^ 2 / δ) + Real.log (Fintype.card Y)
    let Bad := ⋃ idx ∈ tdAllIdx Y k₀ T, tdBadEvent K φ r γ Z k₀ a k₁ h εBar L idx
    MeasurableSet Bad ∧ P.real Bad ≤ δ := by
  intro εBar L Bad
  have harg1_gt : 1 < 2 * (k₀ : ℝ) * (T : ℝ) ^ 2 / δ := by
    rw [one_lt_div hδ0]
    have hk0_1 : (1 : ℝ) ≤ k₀ := Nat.one_le_cast.mpr hk₀
    have hT_1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
    have hT_sq : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hL_pos : 0 < L := add_pos_of_pos_of_nonneg (Real.log_pos harg1_gt)
    (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
  have hexp_neg_L : Real.exp (-L) = δ / (2 * k₀ * (T : ℝ) ^ 2 * Fintype.card Y) := by
    have harg1_pos : 0 < 2 * (k₀ : ℝ) * (T : ℝ) ^ 2 / δ := zero_lt_one.trans harg1_gt
    have hcard_pos : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    dsimp only [L]
    rw [← Real.log_mul harg1_pos.ne' hcard_pos.ne', Real.exp_neg,
      Real.exp_log (mul_pos harg1_pos hcard_pos)]
    field_simp [hδ0.ne', hcard_pos.ne']
  have hbad_props : ∀ idx ∈ tdAllIdx Y k₀ T,
      MeasurableSet (tdBadEvent K φ r γ Z k₀ a k₁ h εBar L idx) ∧
        P.real (tdBadEvent K φ r γ Z k₀ a k₁ h εBar L idx) ≤ 2 * Real.exp (-L) := by
    rintro ⟨y, k, r₀, N⟩ hidx
    rw [tdAllIdx, Finset.mem_product] at hidx
    rcases Finset.mem_biUnion.mp hidx.2 with ⟨k', _, hk_img⟩
    rcases Finset.mem_image.mp hk_img with ⟨p', hp', hkp_eq⟩
    injection hkp_eq with hk_eq hp_eq
    subst hk_eq; subst hp_eq
    rcases Finset.mem_biUnion.mp hp' with ⟨r', _, hr_img⟩
    rcases Finset.mem_image.mp hr_img with ⟨N', hN', hrN_eq⟩
    injection hrN_eq with hr_eq hN_eq
    subst hr_eq; subst hN_eq
    have hN1 : 1 ≤ N' := (Finset.mem_Icc.mp hN').1
    exact thinned_harmonicStepProd_martingale_tail_bound ha2 hk1_4a hh0 hεBar_pos hL_pos hN1
      (fun t ↦ stronglyMeasurable_tdLagResidual hZ K φ r γ _ k₀ t y)
      (fun t ω ↦ (abs_tdLagResidual_le K φ r _ hγ0 hγ1 hMr0 hr hη k₀ t y ω).trans
        (by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hMr0]))
      (fun t ht ↦ condExp_tdLagResidual_eq_zero K hZ hMarkov φ r hγ0 hγ1 hMr0 hr hη ht y)
  have hcard_Pk : ∀ k ∈ Finset.Ico (k₀ + 1) (T + 1), (tdPrefixIdx k₀ k).card ≤ T := fun k hk ↦ by
    have hk_mem := Finset.mem_Ico.mp hk
    have hle1 : (tdPrefixIdx k₀ k).card ≤ ∑ r₀ ∈ Finset.range (k₀ + 1), ((k - r₀) / (k₀ + 1)) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r₀ _ ↦
        Finset.card_image_le.trans (by simp))
    have hpart := sum_Ico_eq_sum_residue_classes (fun _ ↦ (1 : ℝ)) (by omega : k₀ ≤ k)
    simp only [Finset.sum_const, Nat.card_Ico, Finset.card_range, nsmul_eq_mul, mul_one] at hpart
    have hsum_eq : ∑ r₀ ∈ Finset.range (k₀ + 1), ((k - r₀) / (k₀ + 1)) = k - k₀ := by
      exact_mod_cast hpart.symm
    omega
  have hcard_Sall : (tdAllIdx Y k₀ T).card ≤ T ^ 2 * Fintype.card Y := by
    rw [tdAllIdx, Finset.card_product, Finset.card_univ, mul_comm]
    refine Nat.mul_le_mul_right _ ?_
    have hbi : ((Finset.Ico (k₀ + 1) (T + 1)).biUnion fun k ↦
        (tdPrefixIdx k₀ k).image fun p ↦ (k, p)).card ≤
        ∑ k ∈ Finset.Ico (k₀ + 1) (T + 1), T :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k hk ↦
        Finset.card_image_le.trans (hcard_Pk k hk))
    refine hbi.trans ?_
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    calc
      (T + 1 - (k₀ + 1)) * T ≤ T * T := Nat.mul_le_mul_right T (by omega)
      _ = T ^ 2 := (sq T).symm
  refine ⟨(tdAllIdx Y k₀ T).measurableSet_biUnion fun idx hidx ↦ (hbad_props idx hidx).1, ?_⟩
  calc
    P.real Bad ≤ ∑ idx ∈ tdAllIdx Y k₀ T,
        P.real (tdBadEvent K φ r γ Z k₀ a k₁ h εBar L idx) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _idx ∈ tdAllIdx Y k₀ T, 2 * Real.exp (-L) :=
      Finset.sum_le_sum fun idx hidx ↦ (hbad_props idx hidx).2
    _ = ((tdAllIdx Y k₀ T).card : ℝ) * (2 * Real.exp (-L)) := by simp
    _ ≤ ((T ^ 2 * Fintype.card Y : ℕ) : ℝ) *
        (2 * (δ / (2 * k₀ * (T : ℝ) ^ 2 * Fintype.card Y))) := by
      rw [hexp_neg_L]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_Sall) (by positivity)
    _ = δ / k₀ := by
      push_cast
      have hk0_ne : (k₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₀.ne'
      have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hY_ne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      field_simp [hk0_ne, hT_ne, hY_ne]
    _ ≤ δ := div_le_self hδ0.le (Nat.one_le_cast.mpr hk₀)

private lemma td_martingale_sum_le {Ω X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (K : X → PMF X) (φ : X → Y) (r : X → ℝ) (γ : ℝ) (Z : ℕ → Ω → X) {k₀ T k : ℕ}
    (hk₀ : 0 < k₀) (hk_gt : k₀ < k) (hkT : k ≤ T) {σ h k₁ εBar L C : ℝ}
    (hγ1 : γ < 1) (hσ0 : 0 < σ) (hh0 : 0 < h)
    (hL_pos : 0 < L) (hC_nonneg : 0 ≤ C) (ha2 : 2 ≤ σ * h) (hk1_4a : 4 * (σ * h) ≤ k₁)
    (hexp : ∀ x₀ y, σ ≤ fiberHitProb K φ k₀ x₀ y)
    (hη : ∀ t : ℕ, 0 ≤ h / ((t : ℝ) + k₁) ∧ h / ((t : ℝ) + k₁) ≤ 1)
    (hC_eq : C = 6 * εBar / (1 - Real.sqrt γ) * Real.sqrt (h * k₀ / σ * L))
    (y : Y) {ω : Ω}
    (hω_good : ω ∉ ⋃ idx ∈ tdAllIdx Y k₀ T, tdBadEvent K φ r γ Z k₀ (σ * h) k₁ h εBar L idx) :
    let η : ℕ → ℝ := fun t ↦ h / ((t : ℝ) + k₁)
    let pb : ℕ → ℝ := fun τ ↦ fiberHitProb K φ k₀ (Z (τ - k₀) ω) y
    let barPi : ℕ → ℝ := fun t ↦ ∏ τ ∈ Finset.Ico t k, (1 - η τ * pb τ)
    |∑ t ∈ Finset.Ico k₀ k,
        barPi (t + 1) * η t * tdLagResidual K φ r γ η Z k₀ t y ω| ≤
      (1 - Real.sqrt γ) * C / Real.sqrt ((k : ℝ) + k₁) := by
  intro η pb barPi
  let a : ℝ := σ * h
  have hk_le : k₀ ≤ k := hk_gt.le
  have hk1_pos : 0 < k₁ := by linarith
  have hk_pos : 0 < (k : ℝ) + k₁ := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsγ1 : Real.sqrt γ < 1 := by rw [Real.sqrt_lt' zero_lt_one]; simpa using hγ1
  have h1sγ : 0 < 1 - Real.sqrt γ := sub_pos.mpr hsγ1
  have hfac_bounds : ∀ τ, 0 ≤ 1 - η τ * pb τ ∧ 1 - η τ * pb τ ≤ 1 - σ * η τ := fun τ ↦ by
    have hpb_hi : pb τ ≤ 1 := fiberHitProb_le_one K φ k₀ (Z (τ - k₀) ω) y
    have hpb_lo : σ ≤ pb τ := hexp (Z (τ - k₀) ω) y
    obtain ⟨hη0, hη1⟩ := hη τ
    exact ⟨by linarith [mul_le_mul hη1 hpb_hi (hσ0.le.trans hpb_lo) zero_le_one],
      by linarith [mul_le_mul_of_nonneg_left hpb_lo hη0]⟩
  have hbar_nonneg : ∀ t, 0 ≤ barPi t := fun t ↦ Finset.prod_nonneg fun τ _ ↦ (hfac_bounds τ).1
  have hbar_le_tilde : ∀ t, barPi t ≤ harmonicStepProd a k₁ t k := fun t ↦ by
    rw [harmonicStepProd_def]
    refine Finset.prod_le_prod₀ (fun τ _ ↦ (hfac_bounds τ).1) fun τ _ ↦ ?_
    have h1 := (hfac_bounds τ).2
    have h2 : σ * η τ = a / ((τ : ℝ) + k₁) := by dsimp [a, η]; ring
    linarith
  let w : ℕ → ℝ := fun t ↦ barPi (t + 1) / harmonicStepProd a k₁ (t + 1) k
  let d : ℕ → ℝ := fun t ↦
    harmonicStepProd a k₁ (t + 1) k * η t * tdLagResidual K φ r γ η Z k₀ t y ω
  have hwd_eq : (∑ t ∈ Finset.Ico k₀ k,
      barPi (t + 1) * η t * tdLagResidual K φ r γ η Z k₀ t y ω) =
      ∑ t ∈ Finset.Ico k₀ k, w t * d t :=
    Finset.sum_congr rfl fun t _ ↦ by
      have htp_ne := (harmonicStepProd_pos ha2 hk1_4a (t + 1) k).ne'
      dsimp [w, d, a]; field_simp [htp_ne]
  rw [hwd_eq]
  have hw0 : ∀ t ∈ Finset.Ico k₀ k, 0 ≤ w t := fun t _ ↦
    div_nonneg (hbar_nonneg (t + 1)) (harmonicStepProd_pos ha2 hk1_4a (t + 1) k).le
  have hw1 : ∀ t ∈ Finset.Ico k₀ k, w t ≤ 1 := fun t _ ↦
    (div_le_one (harmonicStepProd_pos ha2 hk1_4a (t + 1) k)).mpr (hbar_le_tilde (t + 1))
  have hw_mono : ∀ t, k₀ ≤ t → t + 1 < k → w t ≤ w (t + 1) := fun t _ htk1 ↦ by
    have hbot_b : barPi (t + 1) = (1 - η (t + 1) * pb (t + 1)) * barPi (t + 2) := by
      dsimp [barPi]
      rw [← Finset.insert_Ico_add_one_left_eq_Ico htk1, Finset.prod_insert (by simp),
        show t + 1 + 1 = t + 2 by omega]
    have hbot_t := harmonicStepProd_succ_bot a k₁ htk1
    have hden_pos : 0 < 1 - a / (((t + 1 : ℕ) : ℝ) + k₁) := by
      have hlt : a / (((t + 1 : ℕ) : ℝ) + k₁) < 1 :=
        (div_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) (t + 1)])).mpr
          (by linarith [Nat.cast_nonneg (α := ℝ) (t + 1)])
      linarith
    have hq_le : (1 - η (t + 1) * pb (t + 1)) /
        (1 - a / (((t + 1 : ℕ) : ℝ) + k₁)) ≤ 1 := by
      rw [div_le_one hden_pos]
      have h1 := (hfac_bounds (t + 1)).2
      have h2 : σ * η (t + 1) = a / (((t + 1 : ℕ) : ℝ) + k₁) := by dsimp [a, η]; ring
      linarith
    have hprod_ne : harmonicStepProd a k₁ (t + 2) k ≠ 0 := by
      dsimp [a]; exact (harmonicStepProd_pos ha2 hk1_4a (t + 2) k).ne'
    have hw_fac : w t = ((1 - η (t + 1) * pb (t + 1)) /
        (1 - a / (((t + 1 : ℕ) : ℝ) + k₁))) * w (t + 1) := by
      dsimp [w]
      rw [hbot_b, hbot_t, show t + 1 + 1 = t + 2 by omega]
      field_simp [hden_pos.ne', hprod_ne]
    rw [hw_fac]
    exact mul_le_of_le_one_left
      (div_nonneg (hbar_nonneg (t + 2)) (harmonicStepProd_pos ha2 hk1_4a (t + 2) k).le) hq_le
  let Mbound : ℝ := ((1 - Real.sqrt γ) / 2) * C / Real.sqrt ((k : ℝ) + k₁)
  have hM0 : 0 ≤ Mbound :=
    div_nonneg (mul_nonneg (div_nonneg h1sγ.le (by norm_num)) hC_nonneg) (Real.sqrt_nonneg _)
  have hprefix : ∀ s ∈ Finset.Icc k₀ k, |∑ t ∈ Finset.Ico k₀ s, d t| ≤ Mbound := fun s hs ↦ by
    have hs_mem := Finset.mem_Icc.mp hs
    rw [sum_Ico_eq_sum_residue_classes d hs_mem.1]
    let bSq : ℕ → ℝ := fun t ↦ (harmonicStepProd a k₁ (t + 1) k * η t * εBar) ^ 2
    let Vr : ℕ → ℝ := fun r₀ ↦
      ∑ j ∈ Finset.range ((s - r₀) / (k₀ + 1)), bSq (j * (k₀ + 1) + k₀ + r₀)
    have hr_bound : ∀ r₀ ∈ Finset.range (k₀ + 1),
        |∑ j ∈ Finset.range ((s - r₀) / (k₀ + 1)),
          d (j * (k₀ + 1) + k₀ + r₀)| ≤ Real.sqrt (2 * Vr r₀ * L) := fun r₀ hr₀ ↦ by
      set N : ℕ := (s - r₀) / (k₀ + 1)
      rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
      · simp [hN0, Real.sqrt_nonneg]
      · have hk_in : k ∈ Finset.Ico (k₀ + 1) (T + 1) :=
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hN_le := Nat.div_le_div_right (c := k₀ + 1) (Nat.sub_le_sub_right hs_mem.2 r₀)
        have hrN_in : (r₀, N) ∈ tdPrefixIdx k₀ k := Finset.mem_biUnion.mpr
          ⟨r₀, hr₀, Finset.mem_image.mpr ⟨N, Finset.mem_Icc.mpr ⟨hN_pos, hN_le⟩, rfl⟩⟩
        have hidx_in : (y, k, (r₀, N)) ∈ tdAllIdx Y k₀ T := Finset.mem_product.mpr
          ⟨Finset.mem_univ y, Finset.mem_biUnion.mpr
            ⟨k, hk_in, Finset.mem_image.mpr ⟨(r₀, N), hrN_in, rfl⟩⟩⟩
        exact not_lt.mp fun hb ↦ hω_good (Set.mem_biUnion hidx_in hb)
    have hsum_vr : ∑ r₀ ∈ Finset.range (k₀ + 1), Vr r₀ ≤
        2 * εBar ^ 2 * h / (σ * ((k : ℝ) + k₁)) := by
      have hpart_b := (sum_Ico_eq_sum_residue_classes bSq hs_mem.1).symm
      have hsub_s : ∑ t ∈ Finset.Ico k₀ s, bSq t ≤ ∑ t ∈ Finset.Ico k₀ k, bSq t :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right hs_mem.2) fun t _ _ ↦ sq_nonneg _
      have hle_tp : ∑ t ∈ Finset.Ico k₀ k, bSq t ≤
          (εBar ^ 2 * h ^ 2) * ∑ t ∈ Finset.Ico k₀ k,
            harmonicStepProd a k₁ (t + 1) k / ((t : ℝ) + k₁) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have htp0 := (harmonicStepProd_pos ha2 hk1_4a (t + 1) k).le
        have htp1 := harmonicStepProd_le_one ha2 hk1_4a (t + 1) k
        have htp_sq : harmonicStepProd a k₁ (t + 1) k ^ 2 ≤ harmonicStepProd a k₁ (t + 1) k := by
          nlinarith
        dsimp [bSq, η]
        have ht_pos : 0 < (t : ℝ) + k₁ := by linarith [Nat.cast_nonneg (α := ℝ) t]
        calc
          (harmonicStepProd a k₁ (t + 1) k * (h / ((t : ℝ) + k₁)) * εBar) ^ 2 =
              (εBar ^ 2 * h ^ 2) *
                (harmonicStepProd a k₁ (t + 1) k ^ 2 / ((t : ℝ) + k₁) ^ 2) := by
            field_simp [ht_pos.ne']
          _ ≤ (εBar ^ 2 * h ^ 2) *
                (harmonicStepProd a k₁ (t + 1) k / ((t : ℝ) + k₁) ^ 2) := by gcongr
      calc
        ∑ r₀ ∈ Finset.range (k₀ + 1), Vr r₀ = ∑ t ∈ Finset.Ico k₀ s, bSq t := hpart_b
        _ ≤ (εBar ^ 2 * h ^ 2) * (2 / (a * ((k : ℝ) + k₁))) :=
          (hsub_s.trans hle_tp).trans
            (mul_le_mul_of_nonneg_left (sum_harmonicStepProd_div_sq_le ha2 hk1_4a hk_le)
              (by positivity))
        _ = 2 * εBar ^ 2 * h / (σ * ((k : ℝ) + k₁)) := by
          dsimp [a]; field_simp [hσ0.ne', hh0.ne', hk_pos.ne']
    have hcs_sq : (∑ r₀ ∈ Finset.range (k₀ + 1), Real.sqrt (2 * Vr r₀ * L)) ^ 2 ≤
        Mbound ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k₀ + 1))
        (fun _ ↦ (1 : ℝ)) (fun r₀ ↦ Real.sqrt (2 * Vr r₀ * L))
      simp only [one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hcs
      have hvr_nn : ∀ r₀, 0 ≤ Vr r₀ := fun r₀ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsq_r : ∑ r₀ ∈ Finset.range (k₀ + 1), Real.sqrt (2 * Vr r₀ * L) ^ 2 =
          (2 * L) * ∑ r₀ ∈ Finset.range (k₀ + 1), Vr r₀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
        rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (hvr_nn r₀)) hL_pos.le)]; ring
      rw [hsq_r] at hcs
      have hk0_le_2 : ((k₀ + 1 : ℕ) : ℝ) ≤ 2 * (k₀ : ℝ) := by
        have : (1 : ℝ) ≤ k₀ := Nat.one_le_cast.mpr hk₀; push_cast; linarith
      have hM_sq : Mbound ^ 2 = 9 * εBar ^ 2 * (h * k₀ / σ * L) / ((k : ℝ) + k₁) := by
        dsimp [Mbound]; rw [hC_eq]
        have hcancel : (1 - Real.sqrt γ) / 2 *
            (6 * εBar / (1 - Real.sqrt γ) * Real.sqrt (h * k₀ / σ * L)) =
            3 * εBar * Real.sqrt (h * k₀ / σ * L) := by
          field_simp [h1sγ.ne']; ring
        rw [hcancel, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt hk_pos.le]
        ring
      rw [hM_sq]
      have h2L0 : 0 ≤ 2 * L := mul_nonneg (by norm_num) hL_pos.le
      calc
        (∑ r₀ ∈ Finset.range (k₀ + 1), Real.sqrt (2 * Vr r₀ * L)) ^ 2 ≤
            ((k₀ + 1 : ℕ) : ℝ) *
              ((2 * L) * (2 * εBar ^ 2 * h / (σ * ((k : ℝ) + k₁)))) :=
          hcs.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_vr h2L0) (Nat.cast_nonneg (k₀ + 1)))
        _ ≤ (2 * (k₀ : ℝ)) * ((2 * L) * (2 * εBar ^ 2 * h / (σ * ((k : ℝ) + k₁)))) :=
          mul_le_mul_of_nonneg_right hk0_le_2 (by positivity)
        _ = 8 * εBar ^ 2 * (h * k₀ / σ * L) / ((k : ℝ) + k₁) := by
          field_simp [hσ0.ne', hk_pos.ne']; ring
        _ ≤ 9 * εBar ^ 2 * (h * k₀ / σ * L) / ((k : ℝ) + k₁) := by gcongr; norm_num
    have hcs_le : ∑ r₀ ∈ Finset.range (k₀ + 1), Real.sqrt (2 * Vr r₀ * L) ≤ Mbound := by
      nlinarith [Finset.sum_nonneg fun r₀ (_ : r₀ ∈ Finset.range (k₀ + 1)) ↦
        Real.sqrt_nonneg (2 * Vr r₀ * L)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hr_bound).trans hcs_le)
  exact (abs_sum_mul_le_two_mul_of_mono hk_le hM0 hw0 hw1 hw_mono hprefix).trans_eq
    (by dsimp [Mbound]; ring)

private lemma td_drift_sum_le {Ω X Y : Type*} [Fintype X] [DecidableEq Y]
    (K : X → PMF X) (φ : X → Y) (r : X → ℝ) (Z : ℕ → Ω → X) {Qstar : X → ℝ} {Qhat : Y → ℝ}
    {γ σ h k₁ εBar ε_osc C C' : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hσ0 : 0 < σ) (hh0 : 0 < h)
    (hε_osc0 : 0 ≤ ε_osc) (hεBar_nonneg : 0 ≤ εBar) (hC_nonneg : 0 ≤ C)
    (hC'_nonneg : 0 ≤ C')
    {k₀ : ℕ} (ha2 : 2 ≤ σ * h) (ha_γ : 1 / (1 - Real.sqrt γ) ≤ σ * h) (hk1_4a : 4 * (σ * h) ≤ k₁)
    (hC'_ge : 16 * εBar * h * k₀ / σ ≤ (1 - Real.sqrt γ) / 2 * C')
    (hQstar : ∀ x, Qstar x = r x + γ * ∑ x', (K x x').toReal * Qstar x')
    (hosc : ∀ x, |Qhat (φ x) - Qstar x| ≤ ε_osc)
    (hexp : ∀ x₀ y, σ ≤ fiberHitProb K φ k₀ x₀ y)
    (hη : ∀ t : ℕ, 0 ≤ h / ((t : ℝ) + k₁) ∧ h / ((t : ℝ) + k₁) ≤ 1)
    {k : ℕ} (hk_le : k₀ ≤ k) (y : Y) (ω : Ω)
    (hih : ∀ t < k, ∀ y' : Y,
      |tdIterates φ r γ (fun n ↦ h / ((n : ℝ) + k₁)) 0 (fun n ↦ Z n ω) t y' - Qhat y'| ≤
        C / Real.sqrt ((t : ℝ) + k₁) + C' / ((t : ℝ) + k₁) +
          (1 + γ) / (1 - Real.sqrt γ) * ε_osc)
    (hlag : ∀ t, k₀ ≤ t → ∀ y' : Y,
      |tdIterates φ r γ (fun n ↦ h / ((n : ℝ) + k₁)) 0 (fun n ↦ Z n ω) t y' -
        tdIterates φ r γ (fun n ↦ h / ((n : ℝ) + k₁)) 0 (fun n ↦ Z n ω) (t - k₀) y'| ≤
        εBar * h * k₀ / ((t : ℝ) + k₁)) :
    let η : ℕ → ℝ := fun t ↦ h / ((t : ℝ) + k₁)
    let eIt : ℕ → Y → ℝ := fun n y' ↦
      tdIterates φ r γ η 0 (fun m ↦ Z m ω) n y' - Qhat y'
    let pb : ℕ → ℝ := fun τ ↦ fiberHitProb K φ k₀ (Z (τ - k₀) ω) y
    let barPi : ℕ → ℝ := fun t ↦ ∏ τ ∈ Finset.Ico t k, (1 - η τ * pb τ)
    let uIt : ℕ → ℝ := fun t ↦
      (eIt (t + 1) y - (1 - η t * pb t) * eIt t y) - η t * tdLagResidual K φ r γ η Z k₀ t y ω
    |∑ t ∈ Finset.Ico k₀ k, barPi (t + 1) * uIt t| ≤
      Real.sqrt γ * C / Real.sqrt ((k : ℝ) + k₁) +
        (((1 - Real.sqrt γ) / 2 + Real.sqrt γ) * C') / ((k : ℝ) + k₁) +
        (1 + γ) / (1 - Real.sqrt γ) * ε_osc := by
  intro η eIt pb barPi uIt
  let a : ℝ := σ * h
  have hk1_pos : 0 < k₁ := by linarith
  have hk_pos : 0 < (k : ℝ) + k₁ := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsγ1 : Real.sqrt γ < 1 := by rw [Real.sqrt_lt' zero_lt_one]; simpa using hγ1
  have h1sγ : 0 < 1 - Real.sqrt γ := sub_pos.mpr hsγ1
  let B : ℕ → ℝ := fun t ↦
    C / Real.sqrt ((t : ℝ) + k₁) + C' / ((t : ℝ) + k₁) + (1 + γ) / (1 - Real.sqrt γ) * ε_osc
  have hB_nonneg : ∀ t, 0 ≤ B t := fun t ↦ by
    have ht_pos : 0 < (t : ℝ) + k₁ := by linarith [Nat.cast_nonneg (α := ℝ) t]
    exact add_nonneg (add_nonneg (div_nonneg hC_nonneg (Real.sqrt_nonneg _))
      (div_nonneg hC'_nonneg ht_pos.le)) (mul_nonneg (div_nonneg (by linarith) h1sγ.le) hε_osc0)
  have hB_dec : ∀ t, B (t + 1) ≤ B t := fun t ↦ by
    dsimp [B]
    have ht_pos : 0 < (t : ℝ) + k₁ := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have hle_cast : (t : ℝ) + k₁ ≤ ((t + 1 : ℕ) : ℝ) + k₁ := by push_cast; linarith
    gcongr
  have hfac_bounds : ∀ τ, 0 ≤ 1 - η τ * pb τ ∧ 1 - η τ * pb τ ≤ 1 - σ * η τ := fun τ ↦ by
    have hpb_hi : pb τ ≤ 1 := fiberHitProb_le_one K φ k₀ (Z (τ - k₀) ω) y
    have hpb_lo : σ ≤ pb τ := hexp (Z (τ - k₀) ω) y
    obtain ⟨hη0, hη1⟩ := hη τ
    exact ⟨by linarith [mul_le_mul hη1 hpb_hi (hσ0.le.trans hpb_lo) zero_le_one],
      by linarith [mul_le_mul_of_nonneg_left hpb_lo hη0]⟩
  have hbar_nonneg : ∀ t, 0 ≤ barPi t := fun t ↦ Finset.prod_nonneg fun τ _ ↦ (hfac_bounds τ).1
  have hbar_le_tilde : ∀ t, barPi t ≤ harmonicStepProd a k₁ t k := fun t ↦ by
    rw [harmonicStepProd_def]
    refine Finset.prod_le_prod₀ (fun τ _ ↦ (hfac_bounds τ).1) fun τ _ ↦ ?_
    have h1 := (hfac_bounds τ).2
    have h2 : σ * η τ = a / ((τ : ℝ) + k₁) := by dsimp [a, η]; ring
    linarith
  have hbar_diff : ∀ t ∈ Finset.Ico k₀ k,
      barPi (t + 1) * η t * pb t = barPi (t + 1) - barPi t := fun t ht ↦ by
    have hbot : barPi t = (1 - η t * pb t) * barPi (t + 1) := by
      dsimp [barPi]
      rw [← Finset.insert_Ico_add_one_left_eq_Ico (Finset.mem_Ico.mp ht).2,
        Finset.prod_insert (by simp)]
    rw [hbot]; ring
  have hu_step : ∀ t ∈ Finset.Ico k₀ k,
      |barPi (t + 1) * uIt t| ≤
        γ * ((barPi (t + 1) - barPi t) * B t) +
          (1 + γ) * ε_osc * (barPi (t + 1) - barPi t) +
          harmonicStepProd a k₁ (t + 1) k *
            (4 * εBar * h ^ 2 * k₀ / ((t : ℝ) + k₁) ^ 2) := fun t ht ↦ by
    have htm := Finset.mem_Ico.mp ht
    have hu_le := tdLag_drift_bound K φ r η Z hγ0 hγ1 hε_osc0 hQstar hosc k₀ t
      (hη t).1 y ω (hB_nonneg t) (by positivity)
      (hih t htm.2) (fun y' ↦ hlag t htm.1 y')
    rw [abs_mul, abs_of_nonneg (hbar_nonneg (t + 1))]
    have hmul_le := mul_le_mul_of_nonneg_left hu_le (hbar_nonneg (t + 1))
    have hdiff_eq := hbar_diff t ht
    have hlag_num : barPi (t + 1) *
        (4 * η t * (εBar * h * k₀ / ((t : ℝ) + k₁))) ≤
        harmonicStepProd a k₁ (t + 1) k *
          (4 * εBar * h ^ 2 * k₀ / ((t : ℝ) + k₁) ^ 2) := by
      have ht_pos : 0 < (t : ℝ) + k₁ := by linarith [Nat.cast_nonneg (α := ℝ) t]
      have hrew : 4 * η t * (εBar * h * k₀ / ((t : ℝ) + k₁)) =
          4 * εBar * h ^ 2 * k₀ / ((t : ℝ) + k₁) ^ 2 := by
        dsimp [η]; field_simp [ht_pos.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (hbar_le_tilde (t + 1)) (by positivity)
    calc
      barPi (t + 1) * |uIt t| ≤
          barPi (t + 1) * (η t * pb t * (γ * B t + (1 + γ) * ε_osc) +
            4 * η t * (εBar * h * k₀ / ((t : ℝ) + k₁))) := hmul_le
      _ = (barPi (t + 1) * η t * pb t) * (γ * B t + (1 + γ) * ε_osc) +
            barPi (t + 1) * (4 * η t * (εBar * h * k₀ / ((t : ℝ) + k₁))) := by ring
      _ ≤ γ * ((barPi (t + 1) - barPi t) * B t) +
            (1 + γ) * ε_osc * (barPi (t + 1) - barPi t) +
            harmonicStepProd a k₁ (t + 1) k *
              (4 * εBar * h ^ 2 * k₀ / ((t : ℝ) + k₁) ^ 2) := by
        rw [hdiff_eq]; linarith
  have hsum_u := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hu_step)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_u
  have hbar_top : barPi k = harmonicStepProd a k₁ k k := by simp [barPi, harmonicStepProd_self]
  have habel_B := sum_diff_mul_le_of_noninc hk_le (hbar_nonneg k₀) (hB_nonneg k₀)
    (fun t _ ↦ hbar_le_tilde t) hbar_top (fun t _ ↦ hB_dec t)
  have hB_expand : harmonicStepProd a k₁ k₀ k * B k₀ +
      ∑ t ∈ Finset.Ico k₀ k,
        (harmonicStepProd a k₁ (t + 1) k - harmonicStepProd a k₁ t k) * B t ≤
      C * ((a / (a - 1)) / Real.sqrt ((k : ℝ) + k₁)) +
        C' * ((a / (a - 1)) / ((k : ℝ) + k₁)) +
        (1 + γ) / (1 - Real.sqrt γ) * ε_osc := by
    have htel_const : harmonicStepProd a k₁ k₀ k +
        ∑ t ∈ Finset.Ico k₀ k,
          (harmonicStepProd a k₁ (t + 1) k - harmonicStepProd a k₁ t k) = 1 := by
      rw [Finset.sum_Ico_sub (fun t ↦ harmonicStepProd a k₁ t k) hk_le, harmonicStepProd_self]
      ring
    have hid_B : harmonicStepProd a k₁ k₀ k * B k₀ +
        ∑ t ∈ Finset.Ico k₀ k,
          (harmonicStepProd a k₁ (t + 1) k - harmonicStepProd a k₁ t k) * B t =
        C * (harmonicStepProd a k₁ k₀ k / Real.sqrt ((k₀ : ℝ) + k₁) +
          ∑ t ∈ Finset.Ico k₀ k,
            (harmonicStepProd a k₁ (t + 1) k - harmonicStepProd a k₁ t k) /
              Real.sqrt ((t : ℝ) + k₁)) +
        C' * (harmonicStepProd a k₁ k₀ k / ((k₀ : ℝ) + k₁) +
          ∑ t ∈ Finset.Ico k₀ k,
            (harmonicStepProd a k₁ (t + 1) k - harmonicStepProd a k₁ t k) / ((t : ℝ) + k₁)) +
        ((1 + γ) / (1 - Real.sqrt γ) * ε_osc) *
          (harmonicStepProd a k₁ k₀ k + ∑ t ∈ Finset.Ico k₀ k,
            (harmonicStepProd a k₁ (t + 1) k - harmonicStepProd a k₁ t k)) := by
      dsimp [B]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have h1 : ∑ x ∈ Finset.Ico k₀ k,
          (harmonicStepProd a k₁ (x + 1) k - harmonicStepProd a k₁ x k) *
            (C / Real.sqrt ((x : ℝ) + k₁)) =
          ∑ x ∈ Finset.Ico k₀ k, C *
            ((harmonicStepProd a k₁ (x + 1) k - harmonicStepProd a k₁ x k) /
              Real.sqrt ((x : ℝ) + k₁)) := Finset.sum_congr rfl fun x _ ↦ by ring
      have h2 : ∑ x ∈ Finset.Ico k₀ k,
          (harmonicStepProd a k₁ (x + 1) k - harmonicStepProd a k₁ x k) * (C' / ((x : ℝ) + k₁)) =
          ∑ x ∈ Finset.Ico k₀ k, C' *
            ((harmonicStepProd a k₁ (x + 1) k - harmonicStepProd a k₁ x k) /
              ((x : ℝ) + k₁)) :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      have h3 : ∑ x ∈ Finset.Ico k₀ k,
          (harmonicStepProd a k₁ (x + 1) k - harmonicStepProd a k₁ x k) *
            ((1 + γ) / (1 - Real.sqrt γ) * ε_osc) =
          ∑ x ∈ Finset.Ico k₀ k, ((1 + γ) / (1 - Real.sqrt γ) * ε_osc) *
            (harmonicStepProd a k₁ (x + 1) k - harmonicStepProd a k₁ x k) :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      rw [h1, h2, h3]; ring
    rw [hid_B, htel_const, mul_one]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (sum_harmonicStepProd_diff_div_sqrt_le ha2 hk1_4a hk_le)
        hC_nonneg)
      (mul_le_mul_of_nonneg_left (sum_harmonicStepProd_diff_div_le ha2 hk1_4a hk_le) hC'_nonneg))
      le_rfl
  have hγ_rat := mul_div_sub_one_le_sqrt hγ0 hγ1 ha2 ha_γ
  have hγ_le_sqrt : γ ≤ Real.sqrt γ :=
    (Real.mul_self_sqrt hγ0).symm.trans_le
      ((mul_le_mul_of_nonneg_left hsγ1.le (Real.sqrt_nonneg γ)).trans_eq (mul_one _))
  have hosc_tel : ∑ t ∈ Finset.Ico k₀ k, (barPi (t + 1) - barPi t) ≤ 1 := by
    rw [Finset.sum_Ico_sub barPi hk_le]
    have hk_one : barPi k = 1 := by simp [barPi]
    linarith [hbar_nonneg k₀]
  have hlag_sum : ∑ t ∈ Finset.Ico k₀ k,
      harmonicStepProd a k₁ (t + 1) k * (4 * εBar * h ^ 2 * k₀ / ((t : ℝ) + k₁) ^ 2) ≤
      ((1 - Real.sqrt γ) / 2) * C' / ((k : ℝ) + k₁) := by
    have hrew_lag : (∑ t ∈ Finset.Ico k₀ k,
        harmonicStepProd a k₁ (t + 1) k * (4 * εBar * h ^ 2 * k₀ / ((t : ℝ) + k₁) ^ 2)) =
        (4 * εBar * h ^ 2 * k₀) * ∑ t ∈ Finset.Ico k₀ k,
          harmonicStepProd a k₁ (t + 1) k / ((t : ℝ) + k₁) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hrew_lag]
    have h8 : (4 * εBar * h ^ 2 * k₀) * (2 / (a * ((k : ℝ) + k₁))) =
        (8 * εBar * h * k₀ / σ) / ((k : ℝ) + k₁) := by
      dsimp [a]; field_simp [hσ0.ne', hh0.ne', hk_pos.ne']; ring
    have h8_le : 8 * εBar * h * k₀ / σ ≤ (1 - Real.sqrt γ) / 2 * C' :=
      (by gcongr; norm_num : 8 * εBar * h * k₀ / σ ≤ 16 * εBar * h * k₀ / σ).trans hC'_ge
    exact (mul_le_mul_of_nonneg_left (sum_harmonicStepProd_div_sq_le ha2 hk1_4a hk_le)
      (by positivity)).trans (h8.le.trans (div_le_div_of_nonneg_right h8_le hk_pos.le))
  have hcomb_B : γ * (∑ t ∈ Finset.Ico k₀ k, (barPi (t + 1) - barPi t) * B t) +
      (1 + γ) * ε_osc * (∑ t ∈ Finset.Ico k₀ k, (barPi (t + 1) - barPi t)) ≤
      Real.sqrt γ * C / Real.sqrt ((k : ℝ) + k₁) +
        Real.sqrt γ * C' / ((k : ℝ) + k₁) + (1 + γ) / (1 - Real.sqrt γ) * ε_osc := by
    have h1 := mul_le_mul_of_nonneg_left (habel_B.trans hB_expand) hγ0
    have h2 : γ * (C * ((a / (a - 1)) / Real.sqrt ((k : ℝ) + k₁))) ≤
        Real.sqrt γ * C / Real.sqrt ((k : ℝ) + k₁) := by
      calc
        γ * (C * ((a / (a - 1)) / Real.sqrt ((k : ℝ) + k₁))) =
            (γ * (a / (a - 1))) * (C / Real.sqrt ((k : ℝ) + k₁)) := by ring
        _ ≤ Real.sqrt γ * (C / Real.sqrt ((k : ℝ) + k₁)) :=
          mul_le_mul_of_nonneg_right hγ_rat (div_nonneg hC_nonneg (Real.sqrt_nonneg _))
        _ = Real.sqrt γ * C / Real.sqrt ((k : ℝ) + k₁) := by ring
    have h3 : γ * (C' * ((a / (a - 1)) / ((k : ℝ) + k₁))) ≤
        Real.sqrt γ * C' / ((k : ℝ) + k₁) := by
      calc
        γ * (C' * ((a / (a - 1)) / ((k : ℝ) + k₁))) =
            (γ * (a / (a - 1))) * (C' / ((k : ℝ) + k₁)) := by ring
        _ ≤ Real.sqrt γ * (C' / ((k : ℝ) + k₁)) :=
          mul_le_mul_of_nonneg_right hγ_rat (div_nonneg hC'_nonneg hk_pos.le)
        _ = Real.sqrt γ * C' / ((k : ℝ) + k₁) := by ring
    have h4 : γ * ((1 + γ) / (1 - Real.sqrt γ) * ε_osc) +
        (1 + γ) * ε_osc * (∑ t ∈ Finset.Ico k₀ k, (barPi (t + 1) - barPi t)) ≤
        (1 + γ) / (1 - Real.sqrt γ) * ε_osc := by
      have hosc_nn : 0 ≤ (1 + γ) * ε_osc := by positivity
      have hle_one : (1 + γ) * ε_osc *
          (∑ t ∈ Finset.Ico k₀ k, (barPi (t + 1) - barPi t)) ≤ (1 + γ) * ε_osc :=
        (mul_le_mul_of_nonneg_left hosc_tel hosc_nn).trans_eq (mul_one _)
      have hsqrt_id : Real.sqrt γ * ((1 + γ) / (1 - Real.sqrt γ) * ε_osc) +
          (1 + γ) * ε_osc = (1 + γ) / (1 - Real.sqrt γ) * ε_osc := by
        field_simp [h1sγ.ne']; ring
      have hγ_mul : γ * ((1 + γ) / (1 - Real.sqrt γ) * ε_osc) ≤
          Real.sqrt γ * ((1 + γ) / (1 - Real.sqrt γ) * ε_osc) :=
        mul_le_mul_of_nonneg_right hγ_le_sqrt
          (mul_nonneg (div_nonneg (by linarith) h1sγ.le) hε_osc0)
      linarith
    linarith
  exact (hsum_u.trans (add_le_add hcomb_B hlag_sum)).trans_eq (by ring)

/-- **Finite-time high-probability sample complexity of aggregated asynchronous tabular TD(0)**:
under $k_0$-step geometric exploration across fibers of $\phi : X \to Y$ and polynomial step-sizes
$\eta_k = h / (k + k_1)$, the TD(0) trajectory iterates concentrate uniformly around any bounded
aggregated target $\widehat{Q} : Y \to \mathbb{R}$ within oscillation $\varepsilon_{\mathrm{osc}}$
of the exact Bellman fixed point $Q^\star : X \to \mathbb{R}$ with probability at least
$1 - \delta$. -/
theorem tabular_td_error_bound {Ω X Y : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X} (K : X → PMF X)
    (hZ : ∀ k, Measurable[ℱ k] (Z k))
    (hMarkov : ∀ (k : ℕ) (f : X → ℝ),
      P[fun ω ↦ f (Z (k + 1) ω) | ℱ k] =ᵐ[P]
        fun ω ↦ ∑ x' : X, (K (Z k ω) x').toReal * f x')
    (φ : X → Y) (r : X → ℝ) {γ M_r : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hMr0 : 0 ≤ M_r) (hr : ∀ x, |r x| ≤ M_r)
    {Qstar : X → ℝ}
    (hQstar : ∀ x, Qstar x = r x + γ * ∑ x', (K x x').toReal * Qstar x')
    {Qhat : Y → ℝ} (hQhat : ∀ y, |Qhat y| ≤ M_r / (1 - γ))
    {ε_osc : ℝ} (hε_osc0 : 0 ≤ ε_osc) (hosc : ∀ x, |Qhat (φ x) - Qstar x| ≤ ε_osc)
    {k₀ : ℕ} {σ : ℝ} (hk₀ : 0 < k₀) (hσ0 : 0 < σ)
    (hexp : ∀ (x₀ : X) (y : Y),
      σ ≤ ∑ x' : X, if φ x' = y then (markovPow K k₀ x₀ x').toReal else 0)
    {h k₁ : ℝ} (hh : 1 / σ * max 2 (1 / (1 - Real.sqrt γ)) ≤ h)
    (hk₁ : max (max (2 * h) (4 * σ * h)) (k₀ : ℝ) ≤ k₁)
    {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let εBar : ℝ := 4 * M_r / (1 - γ) + 2 * M_r
    let C : ℝ := 6 * εBar / (1 - Real.sqrt γ) *
      Real.sqrt (h * k₀ / σ *
        (Real.log (2 * k₀ * (T : ℝ) ^ 2 / δ) + Real.log (Fintype.card Y)))
    let C' : ℝ := 2 / (1 - Real.sqrt γ) *
      max (16 * εBar * h * k₀ / σ) (2 * M_r / (1 - γ) * (k₀ + k₁))
    1 - δ ≤ P.real {ω | ∀ y : Y,
      |tdIterates φ r γ (fun k ↦ h / ((k : ℝ) + k₁)) 0 (fun n ↦ Z n ω) T y - Qhat y| ≤
        C / Real.sqrt ((T : ℝ) + k₁) + C' / ((T : ℝ) + k₁) +
          (1 + γ) / (1 - Real.sqrt γ) * ε_osc} := by
  intro εBar C C'
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hsγ1 : Real.sqrt γ < 1 := by rw [Real.sqrt_lt' zero_lt_one]; simpa using hγ1
  have h1sγ : 0 < 1 - Real.sqrt γ := sub_pos.mpr hsγ1
  let η : ℕ → ℝ := fun k ↦ h / ((k : ℝ) + k₁)
  set a : ℝ := σ * h
  have ha_max : max 2 (1 / (1 - Real.sqrt γ)) ≤ a := by
    have hmul := mul_le_mul_of_nonneg_left hh hσ0.le
    rwa [← mul_assoc, mul_one_div_cancel hσ0.ne', one_mul] at hmul
  have ha2 : 2 ≤ a := (le_max_left _ _).trans ha_max
  have ha_γ : 1 / (1 - Real.sqrt γ) ≤ a := (le_max_right _ _).trans ha_max
  have hh0 : 0 < h := (mul_pos_iff_of_pos_left hσ0).mp (by positivity)
  have hk1_2h : 2 * h ≤ k₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hk₁
  have hk1_4a : 4 * a ≤ k₁ := by
    have h4 : 4 * σ * h ≤ k₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans hk₁
    dsimp [a]; linarith
  have hk1_k0 : (k₀ : ℝ) ≤ k₁ := (le_max_right _ _).trans hk₁
  have hk1_pos : 0 < k₁ := by linarith
  have hη_bounds : ∀ k, 0 ≤ η k ∧ η k ≤ 1 := fun k ↦ by
    have hden : 0 < (k : ℝ) + k₁ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨div_nonneg hh0.le hden.le,
      (div_le_one hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hQ0_bdd : ∀ y : Y, |(0 : Y → ℝ) y| ≤ M_r / (1 - γ) := fun _ ↦ by
    simp [div_nonneg hMr0 h1γ.le]
  by_cases hMr_zero : M_r = 0
  · have hεBar0 : εBar = 0 := by simp [εBar, hMr_zero]
    have hC0 : C = 0 := by simp [C, hεBar0]
    have hC'0 : C' = 0 := by simp [C', hεBar0, hMr_zero]
    have huniv : {ω | ∀ y : Y, |tdIterates φ r γ η 0 (fun n ↦ Z n ω) T y - Qhat y| ≤
        C / Real.sqrt ((T : ℝ) + k₁) + C' / ((T : ℝ) + k₁) +
          (1 + γ) / (1 - Real.sqrt γ) * ε_osc} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro y
      have hQt0 : |tdIterates φ r γ η 0 (fun n ↦ Z n ω) T y| ≤ 0 := by
        simpa [hMr_zero] using abs_tdIterates_le hγ0 hγ1 hMr0 hr hQ0_bdd hη_bounds _ T y
      have hQh0 : |Qhat y| ≤ 0 := by simpa [hMr_zero] using hQhat y
      have hdiff0 : |tdIterates φ r γ η 0 (fun n ↦ Z n ω) T y - Qhat y| ≤ 0 :=
        (abs_sub _ _).trans (by linarith)
      rw [hC0, hC'0, zero_div, zero_div, zero_add, zero_add]
      exact hdiff0.trans (mul_nonneg (div_nonneg (by linarith) h1sγ.le) hε_osc0)
    rw [huniv, probReal_univ]; linarith
  · have hMr_pos : 0 < M_r := lt_of_le_of_ne hMr0 (Ne.symm hMr_zero)
    have hεBar_pos : 0 < εBar := by dsimp [εBar]; positivity
    set L : ℝ := Real.log (2 * k₀ * (T : ℝ) ^ 2 / δ) + Real.log (Fintype.card Y)
    have harg1_gt : 1 < 2 * (k₀ : ℝ) * (T : ℝ) ^ 2 / δ := by
      rw [one_lt_div hδ0]
      have hk0_1 : (1 : ℝ) ≤ k₀ := Nat.one_le_cast.mpr hk₀
      have hT_1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
      have hT_sq : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hL_pos : 0 < L := add_pos_of_pos_of_nonneg (Real.log_pos harg1_gt)
      (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
    have hC_nonneg : 0 ≤ C :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hεBar_pos.le) h1sγ.le) (Real.sqrt_nonneg _)
    have hC'_nonneg : 0 ≤ C' :=
      mul_nonneg (div_nonneg (by norm_num) h1sγ.le)
        ((by positivity : (0 : ℝ) ≤ 16 * εBar * h * k₀ / σ).trans (le_max_left _ _))
    let B : ℕ → ℝ := fun k ↦ C / Real.sqrt ((k : ℝ) + k₁) + C' / ((k : ℝ) + k₁) +
      (1 + γ) / (1 - Real.sqrt γ) * ε_osc
    let Bad : Set Ω := ⋃ idx ∈ tdAllIdx Y k₀ T, tdBadEvent K φ r γ Z k₀ a k₁ h εBar L idx
    obtain ⟨hBad_meas, hBad_prob⟩ := td_bad_union_bound K hZ hMarkov φ r hγ0 hγ1 hMr0 hr hk₀
      hT ha2 hk1_4a hh0 hη_bounds hδ0 hδ1 hεBar_pos
    have hgood_subset : Badᶜ ⊆ {ω | ∀ y : Y,
        |tdIterates φ r γ η 0 (fun n ↦ Z n ω) T y - Qhat y| ≤ B T} := by
      intro ω hω_good
      suffices h_all : ∀ k ≤ T, ∀ y : Y,
          |tdIterates φ r γ η 0 (fun n ↦ Z n ω) k y - Qhat y| ≤ B k from h_all T le_rfl
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hkT y
        by_cases hkk0 : k ≤ k₀
        · have hQt_bdd := abs_tdIterates_le (φ := φ) hγ0 hγ1 hMr0 hr hQ0_bdd hη_bounds
            (fun n ↦ Z n ω) k y
          have hk_pos : 0 < (k : ℝ) + k₁ := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hk_le : (k : ℝ) + k₁ ≤ (k₀ : ℝ) + k₁ := by gcongr
          have h2_ge : 1 ≤ 2 / (1 - Real.sqrt γ) :=
            (one_le_div h1sγ).mpr (by linarith [Real.sqrt_nonneg γ])
          have hC'_ge : 2 * M_r / (1 - γ) * ((k₀ : ℝ) + k₁) ≤ C' := by
            have h1 : 2 * M_r / (1 - γ) * ((k₀ : ℝ) + k₁) ≤
                max (16 * εBar * h * k₀ / σ) (2 * M_r / (1 - γ) * ((k₀ : ℝ) + k₁)) :=
              le_max_right _ _
            exact h1.trans (le_mul_of_one_le_left (by positivity) h2_ge)
          calc
            |tdIterates φ r γ η 0 (fun n ↦ Z n ω) k y - Qhat y| ≤ 2 * M_r / (1 - γ) :=
              (abs_sub _ _).trans ((add_le_add hQt_bdd (hQhat y)).trans_eq (by ring))
            _ ≤ (2 * M_r / (1 - γ) * ((k₀ : ℝ) + k₁)) / ((k : ℝ) + k₁) := by
              rw [le_div_iff₀ hk_pos]
              exact mul_le_mul_of_nonneg_left hk_le (div_nonneg (by positivity) h1γ.le)
            _ ≤ C' / ((k : ℝ) + k₁) := div_le_div_of_nonneg_right hC'_ge hk_pos.le
            _ ≤ B k := by
              dsimp [B]
              have h1 : 0 ≤ C / Real.sqrt ((k : ℝ) + k₁) :=
                div_nonneg hC_nonneg (Real.sqrt_nonneg _)
              have h2 : 0 ≤ (1 + γ) / (1 - Real.sqrt γ) * ε_osc :=
                mul_nonneg (div_nonneg (by linarith) h1sγ.le) hε_osc0
              linarith
        · have hk_gt : k₀ < k := Nat.lt_of_not_ge hkk0
          have hk_le : k₀ ≤ k := hk_gt.le
          let eIt : ℕ → Y → ℝ := fun n y' ↦
            tdIterates φ r γ η 0 (fun m ↦ Z m ω) n y' - Qhat y'
          let pb : ℕ → ℝ := fun τ ↦ fiberHitProb K φ k₀ (Z (τ - k₀) ω) y
          let barPi : ℕ → ℝ := fun t ↦ ∏ τ ∈ Finset.Ico t k, (1 - η τ * pb τ)
          let uIt : ℕ → ℝ := fun t ↦
            (eIt (t + 1) y - (1 - η t * pb t) * eIt t y) -
              η t * tdLagResidual K φ r γ η Z k₀ t y ω
          have hrec : ∀ t ∈ Finset.Ico k₀ k,
              eIt (t + 1) y = (1 - η t * pb t) * eIt t y +
                (η t * tdLagResidual K φ r γ η Z k₀ t y ω + uIt t) :=
            fun t _ ↦ by dsimp [uIt]; ring
          have hunroll := unroll_linear_rec (x := fun t ↦ eIt t y) hk_le hrec
          change eIt k y = barPi k₀ * eIt k₀ y +
            ∑ t ∈ Finset.Ico k₀ k, barPi (t + 1) *
              (η t * tdLagResidual K φ r γ η Z k₀ t y ω + uIt t) at hunroll
          have hsplit_sum : (∑ t ∈ Finset.Ico k₀ k, barPi (t + 1) *
              (η t * tdLagResidual K φ r γ η Z k₀ t y ω + uIt t)) =
              (∑ t ∈ Finset.Ico k₀ k, barPi (t + 1) * η t *
                tdLagResidual K φ r γ η Z k₀ t y ω) +
                ∑ t ∈ Finset.Ico k₀ k, barPi (t + 1) * uIt t := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun t _ ↦ by ring
          rw [hsplit_sum] at hunroll
          have hbar_nonneg : ∀ t, 0 ≤ barPi t := fun t ↦ Finset.prod_nonneg fun τ _ ↦ by
            have hpb_hi : pb τ ≤ 1 := fiberHitProb_le_one K φ k₀ (Z (τ - k₀) ω) y
            obtain ⟨hη0, hη1⟩ := hη_bounds τ
            linarith [mul_le_mul hη1 hpb_hi (fiberHitProb_nonneg K φ k₀ _ y) zero_le_one]
          have hbar_le_tilde : barPi k₀ ≤ harmonicStepProd a k₁ k₀ k := by
            rw [harmonicStepProd_def]
            refine Finset.prod_le_prod₀ (fun τ _ ↦ ?_) fun τ _ ↦ ?_
            · have hpb_hi : pb τ ≤ 1 := fiberHitProb_le_one K φ k₀ (Z (τ - k₀) ω) y
              obtain ⟨hη0, hη1⟩ := hη_bounds τ
              linarith [mul_le_mul hη1 hpb_hi (fiberHitProb_nonneg K φ k₀ _ y) zero_le_one]
            · have hpb_lo : σ ≤ pb τ := by
                simpa only [pb, fiberHitProb_def] using hexp (Z (τ - k₀) ω) y
              have h1 := mul_le_mul_of_nonneg_left hpb_lo (hη_bounds τ).1
              have h2 : σ * η τ = a / ((τ : ℝ) + k₁) := by dsimp [a, η]; ring
              linarith
          have hk_pos : 0 < (k : ℝ) + k₁ := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hek0_bdd : |eIt k₀ y| ≤ 2 * M_r / (1 - γ) :=
            (abs_sub _ _).trans ((add_le_add (abs_tdIterates_le (φ := φ) hγ0 hγ1 hMr0 hr
              hQ0_bdd hη_bounds (fun n ↦ Z n ω) k₀ y) (hQhat y)).trans_eq (by ring))
          have hcancel : (1 - Real.sqrt γ) / 2 * (2 / (1 - Real.sqrt γ)) = 1 := by
            field_simp [h1sγ.ne']
          have hinit_term : |barPi k₀ * eIt k₀ y| ≤
              ((1 - Real.sqrt γ) / 2) * C' / ((k : ℝ) + k₁) := by
            rw [abs_mul, abs_of_nonneg (hbar_nonneg k₀)]
            have hpi_rat := hbar_le_tilde.trans (harmonicStepProd_le_ratio ha2 hk1_4a hk_le)
            have hprod_le : barPi k₀ * |eIt k₀ y| ≤
                (2 * M_r / (1 - γ) * ((k₀ : ℝ) + k₁)) / ((k : ℝ) + k₁) :=
              (mul_le_mul hpi_rat hek0_bdd (abs_nonneg _) (by positivity)).trans_eq (by ring)
            refine hprod_le.trans (div_le_div_of_nonneg_right ?_ hk_pos.le)
            exact (le_max_right _ _).trans_eq
              (by dsimp [C']; rw [← mul_assoc, hcancel, one_mul])
          have hexp' : ∀ x₀ y', σ ≤ fiberHitProb K φ k₀ x₀ y' := fun x₀ y' ↦ by
            simpa only [fiberHitProb_def] using hexp x₀ y'
          have hmart_term := td_martingale_sum_le K φ r γ Z hk₀ hk_gt hkT hγ1 hσ0 hh0
            hL_pos hC_nonneg ha2 hk1_4a hexp' hη_bounds rfl y hω_good
          have hC'_16 : 16 * εBar * h * k₀ / σ ≤ (1 - Real.sqrt γ) / 2 * C' :=
            (le_max_left _ _).trans_eq (by dsimp [C']; rw [← mul_assoc, hcancel, one_mul])
          have hdrift_term := td_drift_sum_le K φ r Z hγ0 hγ1 hσ0 hh0 hε_osc0 hεBar_pos.le
            hC_nonneg hC'_nonneg ha2 ha_γ hk1_4a hC'_16 hQstar hosc hexp' hη_bounds hk_le y ω
            (fun t ht y' ↦ ih t ht (ht.le.trans hkT) y')
            (fun t htk y' ↦ td_lag_increment_le φ r hγ0 hγ1 hMr0 hr hh0 k₀ hk1_pos hk1_k0
              (fun n ↦ Z n ω) t htk y' hη_bounds)
          change |eIt k y| ≤ B k
          rw [hunroll]
          calc
            |barPi k₀ * eIt k₀ y +
                ((∑ t ∈ Finset.Ico k₀ k,
                    barPi (t + 1) * η t * tdLagResidual K φ r γ η Z k₀ t y ω) +
                  ∑ t ∈ Finset.Ico k₀ k, barPi (t + 1) * uIt t)| ≤
                |barPi k₀ * eIt k₀ y| +
                  (|∑ t ∈ Finset.Ico k₀ k,
                      barPi (t + 1) * η t * tdLagResidual K φ r γ η Z k₀ t y ω| +
                    |∑ t ∈ Finset.Ico k₀ k, barPi (t + 1) * uIt t|) :=
              (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
            _ ≤ ((1 - Real.sqrt γ) / 2) * C' / ((k : ℝ) + k₁) +
                  ((1 - Real.sqrt γ) * C / Real.sqrt ((k : ℝ) + k₁) +
                    (Real.sqrt γ * C / Real.sqrt ((k : ℝ) + k₁) +
                      (((1 - Real.sqrt γ) / 2 + Real.sqrt γ) * C') / ((k : ℝ) + k₁) +
                      (1 + γ) / (1 - Real.sqrt γ) * ε_osc)) :=
              add_le_add hinit_term (add_le_add hmart_term hdrift_term)
            _ = B k := by dsimp [B]; ring
    calc
      1 - δ ≤ 1 - P.real Bad := by linarith
      _ = P.real Badᶜ := (probReal_compl_eq_one_sub hBad_meas).symm
      _ ≤ P.real {ω | ∀ y : Y, |tdIterates φ r γ η 0 (fun n ↦ Z n ω) T y - Qhat y| ≤ B T} :=
        measureReal_mono hgood_subset

/-- Non-degenerate two-state Markov-chain witness on `Fin 2`: a state-dependent transition kernel
`K 0 ≠ K 1` with antisymmetric rewards jointly satisfies all hypotheses of
`ProbabilityTheory.tabular_td_error_bound` and achieves high-probability concentration around the
exact Bellman fixed point `Qstar`. -/
theorem exists_nontrivial_tabular_td_witness :
    ∃ (K : Fin 2 → PMF (Fin 2)) (r Qstar : Fin 2 → ℝ),
      K 0 ≠ K 1 ∧ r 0 ≠ r 1 ∧
      (∀ x, Qstar x = r x + (1 / 4) * ∑ x', (K x x').toReal * Qstar x') ∧
      (∀ x₀ y : Fin 2, (1 / 4 : ℝ) ≤
        ∑ x' : Fin 2, if x' = y then (markovPow K 1 x₀ x').toReal else 0) ∧
      (1 / 2 : ℝ) ≤ (TauCeti.Probability.markovChainLaw
        (Measure.dirac (0 : Fin 2)) (Kernel.ofPMF K)).real
        {ω : ℕ → Fin 2 | ∀ y : Fin 2,
          |tdIterates id r (1 / 4) (fun k ↦ (8 : ℝ) / ((k : ℝ) + 16)) 0 (fun n ↦ ω n) 1 y -
            Qstar y| ≤
            (6 * (4 * (1 : ℝ) / (1 - 1 / 4) + 2 * 1) / (1 - Real.sqrt (1 / 4)) *
              Real.sqrt ((8 : ℝ) * (1 : ℕ) / (1 / 4) *
                (Real.log (2 * (1 : ℕ) * ((1 : ℕ) : ℝ) ^ 2 / (1 / 2)) +
                  Real.log (Fintype.card (Fin 2))))) / Real.sqrt (((1 : ℕ) : ℝ) + 16) +
            (2 / (1 - Real.sqrt (1 / 4)) *
              max (16 * (4 * (1 : ℝ) / (1 - 1 / 4) + 2 * 1) * 8 * (1 : ℕ) / (1 / 4))
                (2 * 1 / (1 - 1 / 4) * ((1 : ℕ) + 16))) / (((1 : ℕ) : ℝ) + 16)} := by
  let K : Fin 2 → PMF (Fin 2) := fun x ↦
    PMF.ofFintype (fun x' ↦ ENNReal.ofReal (if x' = x then (3 / 4 : ℝ) else 1 / 4)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x' _ ↦ by split_ifs <;> norm_num]
      rw [Fin.sum_univ_two]
      fin_cases x <;> norm_num)
  have hK_real : ∀ x x' : Fin 2, (K x x').toReal = if x' = x then 3 / 4 else 1 / 4 := fun x x' ↦ by
    change (PMF.ofFintype (fun x'' ↦ ENNReal.ofReal (if x'' = x then (3 / 4 : ℝ) else 1 / 4)) _
      x').toReal = _
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  let r : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 else -1
  let Qstar : Fin 2 → ℝ := fun x ↦ if x = 0 then 8 / 7 else -8 / 7
  have hK_ne : K 0 ≠ K 1 := by
    intro hEq
    have h00 := congr_arg (fun p : PMF (Fin 2) ↦ (p 0).toReal) hEq
    simp only [hK_real] at h00
    norm_num at h00
  have hbell : ∀ x : Fin 2, Qstar x = r x + (1 / 4) * ∑ x', (K x x').toReal * Qstar x' := by
    intro x
    rw [Fin.sum_univ_two, hK_real, hK_real]
    fin_cases x <;> norm_num [r, Qstar]
  have hexp : ∀ x₀ y : Fin 2, (1 / 4 : ℝ) ≤
      ∑ x' : Fin 2, if id x' = y then (markovPow K 1 x₀ x').toReal else 0 := by
    intro x₀ y
    rw [Fin.sum_univ_two]
    simp only [id_eq, toReal_markovPow_succ, markovPow_zero, PMF.pure_apply, Fin.sum_univ_two,
      hK_real]
    fin_cases x₀ <;> fin_cases y <;> norm_num
  have hsqrt : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbound := tabular_td_error_bound
    (P := TauCeti.Probability.markovChainLaw (Measure.dirac (0 : Fin 2)) (Kernel.ofPMF K))
    (ℱ := Filtration.piLE) (Z := fun n ω ↦ ω n) K
    (fun k ↦ Filtration.adapted_piLE (X := fun _ : ℕ ↦ Fin 2) k)
    (condExp_eval_succ_markovChainLaw_ofPMF (Measure.dirac (0 : Fin 2)) K)
    id r (γ := 1 / 4) (M_r := 1) (by norm_num) (by norm_num) zero_le_one
    (fun x ↦ by fin_cases x <;> norm_num [r]) hbell
    (Qhat := Qstar) (fun y ↦ by fin_cases y <;> norm_num [Qstar])
    (ε_osc := 0) le_rfl (fun x ↦ by simp)
    (k₀ := 1) (σ := 1 / 4) Nat.one_pos (by norm_num) hexp
    (h := 8) (k₁ := 16) (by rw [hsqrt]; norm_num) (by norm_num)
    (T := 1) le_rfl (δ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨K, r, Qstar, hK_ne, by norm_num [r], hbell, ?_, ?_⟩
  · simpa only [id_eq] using hexp
  · simpa only [mul_zero, add_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hbound

end ProbabilityTheory

end
end
