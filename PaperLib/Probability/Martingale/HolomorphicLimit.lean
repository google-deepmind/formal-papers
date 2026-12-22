module

public import PaperLib.Probability.Martingale.HolomorphicGrowth

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Probability.BorelCantelli

/-!
# Locally Uniform Holomorphic Martingale Convergence ($\alpha \le 0$)

This module establishes Part (ii) of the Biggins–Sénizergues theorem for complex-valued
martingales holomorphic on an open planar domain $\mathcal{O} \subseteq \mathbb{C}$, building
on the dyadic closed-disk oscillation calculus in
`PaperLib.Probability.Martingale.HolomorphicGrowth`:

1. **Locally uniform holomorphic limit convergence ($\alpha \le 0$)**: constructs a measurable,
   integrable random holomorphic limit $M_\infty : \Omega \times \mathcal{O} \to \mathbb{C}$ to
   which $(M_n)_{n \ge n_0}$ converges locally uniformly almost surely (via a countable cover of
   $\mathcal{O}$ and Weierstrass's theorem) and in $L^1(\mathbb{P})$ (via Fatou's lemma along
   dyadic powers), with quantitative polynomial convergence rate $O(n^{\alpha(z) - \varepsilon})$
   almost surely and in $L^1(\mathbb{P})$ on every compact subset $K \subseteq \mathcal{O}$.
2. **Unit-start and global dyadic variants**: specializes to $n_0 = 1$ and extends the
   quantitative $L^1(\mathbb{P})$ rate down to all $n \ge n_0$ when the dyadic $L^q$ bound holds
   for all $n \ge n_0$.

## Main declarations

* `ProbabilityTheory.exists_holomorphic_martingale_limit_of_nonpos`: Biggins–Sénizergues
  locally uniform holomorphic limit convergence ($\alpha \le 0$) with quantitative almost-sure
  and tail $L^1(\mathbb{P})$ convergence rates.
* `ProbabilityTheory.exists_holomorphic_martingale_limit_of_nonpos_one`: specialization to
  $n_0 = 1$.
* `ProbabilityTheory.exists_holomorphic_martingale_limit_of_nonpos_of_dyadic_ge`: uniform
  $L^1(\mathbb{P})$ polynomial convergence rate across all $n \ge n_0$ when the dyadic $L^q$
  hypothesis holds for all $n \ge n_0$.

## References

* Emmanuel Kammerer, *Depth profile of depth-weighted trees with bounded weights*,
  arXiv:2607.05366 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Locally uniform holomorphic limit when $\alpha \le 0$ -/

section HolomorphicLimit

/-- Biggins–Sénizergues holomorphic martingale convergence theorem (Part (ii), $\alpha \le 0$):
constructs a measurable, integrable random holomorphic limit
$M_\infty : \Omega \times \mathcal{O} \to \mathbb{C}$ to which $(M_n)_{n \ge n_0}$ converges
locally uniformly almost surely and in $L^1(\mathbb{P})$, with quantitative polynomial rate
$O(n^{\alpha(z) - \varepsilon})$ almost surely (for all $n \ge n_0$) and in $L^1(\mathbb{P})$
(for all sufficiently large $n \ge N$) on every compact subset $K \subseteq \mathcal{O}$. -/
theorem exists_holomorphic_martingale_limit_of_nonpos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {𝒪 : Set ℂ}
    {M : ℕ → Ω → ℂ → ℂ} {n₀ : ℕ} {q : ℝ} {α δ : ℂ → ℝ} (hn₀ : 1 ≤ n₀) (h𝒪 : IsOpen 𝒪)
    (hHol : ∀ n ≥ n₀, ∀ ω, DifferentiableOn ℂ (M n ω) 𝒪)
    (hMeas : ∀ z ∈ 𝒪, ∀ n ≥ n₀, StronglyMeasurable[𝒢 n] (fun ω ↦ M n ω z))
    (hLp : ∀ z ∈ 𝒪, ∀ n ≥ n₀, MemLp (fun ω ↦ M n ω z) (ENNReal.ofReal q) P)
    (hMart : ∀ z ∈ 𝒪, ∀ n ≥ n₀, P[fun ω ↦ M (n + 1) ω z | 𝒢 n] =ᵐ[P] fun ω ↦ M n ω z)
    (hq : 1 < q) (hα : ContinuousOn α 𝒪) (hδ : ContinuousOn δ 𝒪) (hδ_pos : ∀ z ∈ 𝒪, 0 < δ z)
    (hDyadic : ∀ K ⊆ 𝒪, IsCompact K → ∃ C ≥ 0, ∃ N ≥ n₀, ∀ n ≥ N, ∀ z ∈ K,
      ∫ ω, ‖M (2 * n) ω z - M n ω z‖ ^ q ∂P ≤ C * (n : ℝ) ^ (α z * q - δ z))
    (hα_nonpos : ∀ z ∈ 𝒪, α z ≤ 0) :
    ∃ M_inf : Ω → ℂ → ℂ,
      (∀ ω, DifferentiableOn ℂ (M_inf ω) 𝒪) ∧
      (∀ z ∈ 𝒪, Measurable (fun ω ↦ M_inf ω z) ∧ Integrable (fun ω ↦ M_inf ω z) P) ∧
      (∀ᵐ ω ∂P, ∀ K ⊆ 𝒪, IsCompact K →
        TendstoUniformlyOn (fun n z ↦ M n ω z) (M_inf ω) atTop K) ∧
      (∀ K ⊆ 𝒪, IsCompact K →
        TendstoUniformlyOn (fun n z ↦ ∫ ω, ‖M n ω z - M_inf ω z‖ ∂P) 0 atTop K ∧
        ∃ ε > 0,
          (∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
            (n : ℝ) ^ (ε - α z) * ‖M n ω z - M_inf ω z‖ ≤ C) ∧
          (∃ C ≥ 0, ∃ N ≥ n₀, ∀ n ≥ N, ∀ z ∈ K,
            (n : ℝ) ^ (ε - α z) * (∫ ω, ‖M n ω z - M_inf ω z‖ ∂P) ≤ C)) := by
  classical
  choose r α₀ ε₀ C₂ k₀ h_ctrl using fun x : 𝒪 ↦
    exists_dyadicDiskOsc_local_control h𝒪 hHol hMeas hLp hMart hq hα hδ hδ_pos hDyadic x.property
  have hα₀_np : ∀ x : 𝒪, α₀ x ≤ 0 := fun x ↦ by
    obtain ⟨hr_x, hsub2_x, ⟨z_min, hz_min, h_eq⟩, _⟩ := h_ctrl x
    rw [← h_eq]
    exact hα_nonpos z_min (hsub2_x (Metric.closedBall_subset_closedBall (by linarith) hz_min))
  have hcover_𝒪 : (⋃ x : 𝒪, Metric.ball x.val (r x)) = 𝒪 :=
    Subset.antisymm (iUnion_subset fun x ↦ by
      obtain ⟨hr_x, hsub2_x, _⟩ := h_ctrl x
      exact Metric.ball_subset_closedBall.trans
        ((Metric.closedBall_subset_closedBall (by linarith)).trans hsub2_x))
      fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (h_ctrl ⟨z, hz⟩).1⟩
  obtain ⟨T, hT_count, hT_union⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : 𝒪 ↦ Metric.ball x.val (r x)) (fun _ ↦ Metric.isOpen_ball)
  rw [hcover_𝒪] at hT_union
  let Ω₀ : Set Ω := ⋂ x ∈ T, ⋃ k₁ : ℕ, ⋂ (k : ℕ) (_ : max k₁ (k₀ x) ≤ k),
    {ω : Ω | dyadicDiskOsc M x.val (r x) k ω ≤ ((2 ^ k : ℕ) : ℝ) ^ (α₀ x - ε₀ x)}
  have hΩ₀_meas : MeasurableSet Ω₀ :=
    MeasurableSet.biInter hT_count fun x _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun hk ↦
        measurableSet_le ((h_ctrl x).2.2.2.2.2.2.2.1 k ((le_max_right _ _).trans hk))
          measurable_const
  have hΩ₀_ae : ∀ᵐ ω ∂P, ω ∈ Ω₀ := by
    have h_all : ∀ᵐ ω ∂P, ∀ x ∈ T, ∃ k₁ : ℕ, ∀ k ≥ max k₁ (k₀ x),
        dyadicDiskOsc M x.val (r x) k ω ≤ ((2 ^ k : ℕ) : ℝ) ^ (α₀ x - ε₀ x) := by
      rw [eventually_countable_ball hT_count]; intro x _
      filter_upwards [(h_ctrl x).2.2.2.2.2.2.2.2.2.2] with ω ⟨k₁, _, hk₁⟩
      exact ⟨k₁, fun k hk ↦ hk₁ k ((le_max_left _ _).trans hk)⟩
    filter_upwards [h_all] with ω hω
    simpa only [Ω₀, mem_iInter, mem_iUnion, Set.mem_ofPred_eq] using hω
  let M_inf : Ω → ℂ → ℂ := fun ω z ↦ if ω ∈ Ω₀ then limUnder atTop (fun n ↦ M n ω z) else 0
  have h_unif_disk : ∀ (x : 𝒪) {ω : Ω} {k₁ : ℕ}, k₀ x ≤ k₁ →
      (∀ k ≥ k₁, dyadicDiskOsc M x.val (r x) k ω ≤ ((2 ^ k : ℕ) : ℝ) ^ (α₀ x - ε₀ x)) →
      TendstoUniformlyOn (fun n z ↦ M n ω z) (fun z ↦ limUnder atTop (fun n ↦ M n ω z))
        atTop (Metric.closedBall x.val (r x)) ∧
      ∀ n ≥ 2 ^ k₁, ∀ z ∈ Metric.closedBall x.val (r x),
        ‖M n ω z - limUnder atTop (fun m ↦ M m ω z)‖ ≤
          (2 * (2 : ℝ) ^ (ε₀ x - α₀ x) / (1 - (2 : ℝ) ^ (α₀ x - ε₀ x))) *
            (n : ℝ) ^ (α₀ x - ε₀ x) := by
    intro x ω k₁ hk₁_k₀ hk₁
    obtain ⟨hr_x, hsub2_x, _, _, hε₀_x, hk₀_n₀_x, _⟩ := h_ctrl x
    set ρ : ℝ := (2 : ℝ) ^ (α₀ x - ε₀ x)
    have h_exp_neg : α₀ x - ε₀ x < 0 := by linarith [hα₀_np x]
    have hρ0 : 0 < ρ := Real.rpow_pos_of_pos two_pos _
    have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two h_exp_neg
    have hterm_ρ : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) ^ (α₀ x - ε₀ x) = ρ ^ k := fun k ↦ by
      rw [Nat.cast_pow, Nat.cast_two, ← Real.rpow_natCast 2 k, ← Real.rpow_mul zero_le_two,
        mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    set D : Set ℂ := Metric.closedBall x.val (r x)
    have hD_sub : D ⊆ 𝒪 := (Metric.closedBall_subset_closedBall (by linarith)).trans hsub2_x
    have h2k₁_n₀ : n₀ ≤ 2 ^ k₁ := hk₀_n₀_x.trans (Nat.pow_le_pow_right (by norm_num) hk₁_k₀)
    have h_dist_2K : ∀ {K m : ℕ}, k₁ ≤ K → 2 ^ K ≤ m → ∀ z ∈ D,
        ‖M m ω z - M (2 ^ K) ω z‖ ≤ ρ ^ K / (1 - ρ) := fun {K m} hKk₁ h2Km z hz ↦ by
      have hm_pos : 1 ≤ m :=
        hn₀.trans (h2k₁_n₀.trans ((Nat.pow_le_pow_right (by norm_num) hKk₁).trans h2Km))
      have htel := telescope_dyadic_le h2Km hm_pos
        (fun j hj ↦ ((hHol j (h2k₁_n₀.trans ((Nat.pow_le_pow_right (by norm_num) hKk₁).trans
          hj)) ω).continuousOn).mono hD_sub) hz
      obtain ⟨hs_ρ, htsum_ρ⟩ := dyadic_tail_tsum_eq hρ0.le hρ1 K
      calc ‖M m ω z - M (2 ^ K) ω z‖
          ≤ ∑ k ∈ Finset.Icc K (Nat.log 2 m), ρ ^ k :=
            htel.trans (Finset.sum_le_sum fun k hk ↦ by
              rw [← hterm_ρ]; exact hk₁ k (hKk₁.trans (Finset.mem_Icc.mp hk).1))
        _ = ∑ j ∈ Finset.range (Nat.log 2 m + 1 - K), ρ ^ (K + j) := by
            have hKL : K ≤ Nat.log 2 m := (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr h2Km
            rw [show Finset.Icc K (Nat.log 2 m) =
                Finset.Ico (0 + K) ((Nat.log 2 m + 1 - K) + K) by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
              ← Finset.sum_Ico_add' (fun k ↦ ρ ^ k) 0 (Nat.log 2 m + 1 - K) K,
              Nat.Ico_zero_eq_range]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]
        _ ≤ ∑' j : ℕ, ρ ^ (K + j) := hs_ρ.sum_le_tsum _ fun _ _ ↦ by positivity
        _ = ρ ^ K / (1 - ρ) := htsum_ρ
    have h_ucauchy : UniformCauchySeqOn (fun n z ↦ M n ω z) atTop D := by
      rw [Metric.uniformCauchySeqOn_iff]; intro ε' hε'
      have h_tend : Tendsto (fun K : ℕ ↦ 2 * (ρ ^ K / (1 - ρ))) atTop (𝓝 0) := by
        simpa using
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).div_const (1 - ρ)).const_mul 2
      obtain ⟨K_ε, hK_ε⟩ := Metric.tendsto_atTop.mp h_tend ε' hε'
      set K_m := max K_ε k₁
      refine ⟨2 ^ K_m, fun m₁ hm₁ m₂ hm₂ z hz ↦ ?_⟩
      have h1 := h_dist_2K (le_max_right _ _) hm₁ z hz
      have h2 := h_dist_2K (le_max_right _ _) hm₂ z hz
      have hlt := hK_ε K_m (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      rw [dist_eq_norm]
      have htri : ‖M m₁ ω z - M m₂ ω z‖ ≤
          ‖M m₁ ω z - M (2 ^ K_m) ω z‖ + ‖M m₂ ω z - M (2 ^ K_m) ω z‖ := by
        simpa [sub_sub_sub_cancel_right] using
          norm_sub_le (M m₁ ω z - M (2 ^ K_m) ω z) (M m₂ ω z - M (2 ^ K_m) ω z)
      linarith
    have h_tend_pt : ∀ z ∈ D, Tendsto (fun n ↦ M n ω z) atTop
        (𝓝 (limUnder atTop (fun n ↦ M n ω z))) := fun z hz ↦ by
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (h_ucauchy.cauchySeq hz)
      rwa [hL.limUnder_eq]
    refine ⟨h_ucauchy.tendstoUniformlyOn_of_tendsto h_tend_pt, fun n hn z hz ↦ ?_⟩
    have hn_pos : 1 ≤ n := hn₀.trans (h2k₁_n₀.trans hn)
    set K_n := Nat.log 2 n
    have hKn_k₁ : k₁ ≤ K_n := (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr hn
    have h2Kn_le : 2 ^ K_n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 ^ (K_n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    have h_step_n : ‖M n ω z - M (2 ^ K_n) ω z‖ ≤ ρ ^ K_n :=
      (norm_sub_le_dyadicDiskOsc
        (fun l hl ↦ ((hHol l (h2k₁_n₀.trans ((Nat.pow_le_pow_right (by norm_num) hKn_k₁).trans
          (Finset.mem_Icc.mp hl).1)) ω).continuousOn).mono hD_sub) hz
        (Finset.mem_Icc.mpr ⟨h2Kn_le, hn_lt.le⟩)).trans ((hk₁ K_n hKn_k₁).trans_eq (hterm_ρ K_n))
    have h1_sub : 0 < 1 - ρ := sub_pos.mpr hρ1
    have h_lim_le : ‖M n ω z - limUnder atTop (fun m ↦ M m ω z)‖ ≤ 2 * ρ ^ K_n / (1 - ρ) :=
      le_of_tendsto ((continuous_const.sub continuous_id).norm.tendsto _ |>.comp (h_tend_pt z hz))
        (eventually_atTop.mpr ⟨2 ^ K_n, fun m hm ↦ by
          change ‖M n ω z - M m ω z‖ ≤ 2 * ρ ^ K_n / (1 - ρ)
          have htri : ‖M n ω z - M m ω z‖ ≤
              ‖M n ω z - M (2 ^ K_n) ω z‖ + ‖M m ω z - M (2 ^ K_n) ω z‖ := by
            simpa [sub_sub_sub_cancel_right] using
              norm_sub_le (M n ω z - M (2 ^ K_n) ω z) (M m ω z - M (2 ^ K_n) ω z)
          have h_m := h_dist_2K hKn_k₁ hm z hz
          have hle_div : ρ ^ K_n ≤ ρ ^ K_n / (1 - ρ) :=
            le_div_self (by positivity) h1_sub (by linarith)
          have hadd_eq : ρ ^ K_n / (1 - ρ) + ρ ^ K_n / (1 - ρ) = 2 * ρ ^ K_n / (1 - ρ) := by ring
          linarith⟩)
    have hρKn_le : ρ ^ K_n ≤
        (2 : ℝ) ^ (ε₀ x - α₀ x) * (n : ℝ) ^ (α₀ x - ε₀ x) := by
      have hrpow_ge : ((2 ^ (K_n + 1) : ℕ) : ℝ) ^ (α₀ x - ε₀ x) ≤
          (n : ℝ) ^ (α₀ x - ε₀ x) := by
        rw [show α₀ x - ε₀ x = -(ε₀ x - α₀ x) by ring,
          Real.rpow_neg (by positivity), Real.rpow_neg (Nat.cast_nonneg n)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn_lt.le) (by linarith))
      rw [hterm_ρ (K_n + 1), pow_succ'] at hrpow_ge
      have hρ_inv : (2 : ℝ) ^ (ε₀ x - α₀ x) * ρ = 1 := by
        dsimp [ρ]; rw [← Real.rpow_add two_pos,
          show ε₀ x - α₀ x + (α₀ x - ε₀ x) = 0 by ring, Real.rpow_zero]
      have hmul := mul_le_mul_of_nonneg_left hrpow_ge
        (Real.rpow_nonneg zero_le_two (ε₀ x - α₀ x))
      rwa [← mul_assoc, hρ_inv, one_mul] at hmul
    refine h_lim_le.trans ?_
    calc 2 * ρ ^ K_n / (1 - ρ)
        ≤ 2 * ((2 : ℝ) ^ (ε₀ x - α₀ x) * (n : ℝ) ^ (α₀ x - ε₀ x)) / (1 - ρ) := by gcongr
      _ = (2 * (2 : ℝ) ^ (ε₀ x - α₀ x) / (1 - ρ)) * (n : ℝ) ^ (α₀ x - ε₀ x) := by ring
  have h_unif_Ω₀ : ∀ ω ∈ Ω₀, ∀ K ⊆ 𝒪, IsCompact K →
      TendstoUniformlyOn (fun n z ↦ M n ω z) (M_inf ω) atTop K := by
    intro ω hω K hK_sub hK
    rw [show M_inf ω = fun z ↦ limUnder atTop (fun n ↦ M n ω z) by ext z; simp [M_inf, hω]]
    obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun x : T ↦ Metric.ball x.val.val (r x.val))
      (fun _ ↦ Metric.isOpen_ball) fun z hz ↦ by
        have hz' := hK_sub hz; rw [← hT_union] at hz'
        rcases mem_iUnion₂.mp hz' with ⟨x, hxT, hzx⟩; exact mem_iUnion.mpr ⟨⟨x, hxT⟩, hzx⟩
    have h_bi : TendstoUniformlyOn (fun n z ↦ M n ω z)
        (fun z ↦ limUnder atTop (fun n ↦ M n ω z)) atTop
        (⋃ x ∈ F, Metric.ball x.val.val (r x.val)) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε' hε'
      have h_each : ∀ x ∈ F, ∀ᶠ n in atTop, ∀ z ∈ Metric.ball x.val.val (r x.val),
          dist (limUnder atTop (fun m ↦ M m ω z)) (M n ω z) < ε' := fun x _ ↦ by
        have hωx : ∃ k₁ : ℕ, ∀ k ≥ max k₁ (k₀ x.val), dyadicDiskOsc M x.val.val (r x.val) k ω ≤
            ((2 ^ k : ℕ) : ℝ) ^ (α₀ x.val - ε₀ x.val) := by
          simp only [Ω₀, mem_iInter, mem_iUnion, Set.mem_ofPred_eq] at hω
          exact hω x.val x.property
        obtain ⟨k₁, hk₁⟩ := hωx
        exact Metric.tendstoUniformlyOn_iff.mp (((h_unif_disk x.val (le_max_right k₁ (k₀ x.val))
          hk₁).1).mono Metric.ball_subset_closedBall) ε' hε'
      filter_upwards [(Filter.eventually_all_finset F).mpr h_each] with n hn z hz
      rcases mem_iUnion₂.mp hz with ⟨x, hxF, hzx⟩; exact hn x hxF z hzx
    exact h_bi.mono hF_cov
  have hHol_inf : ∀ ω, DifferentiableOn ℂ (M_inf ω) 𝒪 := fun ω ↦ by
    by_cases hω : ω ∈ Ω₀
    · exact ((tendstoLocallyUniformlyOn_iff_forall_isCompact h𝒪).mpr
        (h_unif_Ω₀ ω hω)).differentiableOn
        (eventually_atTop.mpr ⟨n₀, fun n hn ↦ hHol n hn ω⟩) h𝒪
    · rw [show M_inf ω = 0 by ext z; simp [M_inf, hω]]; exact differentiableOn_const 0
  have hMeas_inf : ∀ z ∈ 𝒪, Measurable (fun ω ↦ M_inf ω z) := fun z hz ↦ by
    refine measurable_of_tendsto_metrizable
      (f := fun k ω ↦ Ω₀.indicator (fun ω' ↦ M (k + n₀) ω' z) ω)
      (fun k ↦ ((hMeas z hz (k + n₀) (by omega)).mono (𝒢.le _)).measurable.indicator hΩ₀_meas)
      (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ Ω₀
    · simp only [hω, indicator_of_mem]
      exact ((h_unif_Ω₀ ω hω {z} (singleton_subset_iff.mpr hz)
        isCompact_singleton).tendsto_at (mem_singleton z)).comp (tendsto_add_atTop_nat n₀)
    · simp [M_inf, hω]
  have h_fatou_disk : ∀ (x : 𝒪) {n : ℕ}, 2 ^ k₀ x ≤ n → ∀ z ∈ Metric.closedBall x.val (r x),
      Integrable (fun ω ↦ M n ω z - M_inf ω z) P ∧
      ∫ ω, ‖M n ω z - M_inf ω z‖ ∂P ≤
        (2 * C₂ x * (2 : ℝ) ^ (2 * ε₀ x - α₀ x) /
          (1 - (2 : ℝ) ^ (α₀ x - 2 * ε₀ x))) * (n : ℝ) ^ (α₀ x - 2 * ε₀ x) := by
    intro x n hn z hz
    obtain ⟨hr_x, hsub2_x, _, _, hε₀_x, hk₀_n₀_x, hC₂_x, _, hInt_x, hL1_x, _⟩ := h_ctrl x
    set D : Set ℂ := Metric.closedBall x.val (r x)
    have hD_sub : D ⊆ 𝒪 := (Metric.closedBall_subset_closedBall (by linarith)).trans hsub2_x
    have hn_n₀ : n₀ ≤ n := hk₀_n₀_x.trans hn; have hn_pos : 1 ≤ n := hn₀.trans hn_n₀
    set K_n := Nat.log 2 n
    have hKn_k₀ : k₀ x ≤ K_n := (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr hn
    have h2Kn_le : 2 ^ K_n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 ^ (K_n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    set ρ₂ : ℝ := (2 : ℝ) ^ (α₀ x - 2 * ε₀ x)
    have hexp₂_neg : α₀ x - 2 * ε₀ x < 0 := by linarith [hα₀_np x]
    have hρ₂_0 : 0 < ρ₂ := Real.rpow_pos_of_pos two_pos _
    have hρ₂_1 : ρ₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hexp₂_neg
    have hterm_ρ₂ : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) ^ (α₀ x - 2 * ε₀ x) = ρ₂ ^ k := fun k ↦ by
      rw [Nat.cast_pow, Nat.cast_two, ← Real.rpow_natCast 2 k, ← Real.rpow_mul zero_le_two,
        mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    obtain ⟨hs_ρ₂, htsum_ρ₂⟩ := dyadic_tail_tsum_eq hρ₂_0.le hρ₂_1 K_n
    let gJ : ℕ → Ω → ℝ≥0∞ := fun J ω ↦ ENNReal.ofReal ‖M n ω z - M (2 ^ (K_n + J + 1)) ω z‖
    have hgJ_meas : ∀ J, AEMeasurable (gJ J) P := fun J ↦ ENNReal.measurable_ofReal.comp
      ((((hMeas z (hD_sub hz) n hn_n₀).mono (𝒢.le _)).sub ((hMeas z (hD_sub hz)
        (2 ^ (K_n + J + 1)) (hk₀_n₀_x.trans
          (Nat.pow_le_pow_right (by norm_num) (hKn_k₀.trans (by omega))))).mono
        (𝒢.le _))).norm.measurable) |>.aemeasurable
    have hgJ_lint_le : ∀ J : ℕ, (∫⁻ ω, gJ J ω ∂P) ≤
        ENNReal.ofReal (2 * C₂ x * (ρ₂ ^ K_n / (1 - ρ₂))) := fun J ↦ by
      have hpt_J : ∀ ω, ‖M n ω z - M (2 ^ (K_n + J + 1)) ω z‖ ≤
          dyadicDiskOsc M x.val (r x) K_n ω +
            ∑ j ∈ Finset.range (J + 1), dyadicDiskOsc M x.val (r x) (K_n + j) ω := fun ω ↦ by
        have h1 : ‖M n ω z - M (2 ^ K_n) ω z‖ ≤ dyadicDiskOsc M x.val (r x) K_n ω :=
          norm_sub_le_dyadicDiskOsc (fun l hl ↦ ((hHol l (hk₀_n₀_x.trans
            ((Nat.pow_le_pow_right (by norm_num) hKn_k₀).trans (Finset.mem_Icc.mp hl).1))
            ω).continuousOn).mono hD_sub) hz (Finset.mem_Icc.mpr ⟨h2Kn_le, hn_lt.le⟩)
        have h2 : ‖M (2 ^ (K_n + J + 1)) ω z - M (2 ^ K_n) ω z‖ ≤
            ∑ j ∈ Finset.range (J + 1), dyadicDiskOsc M x.val (r x) (K_n + j) ω := by
          have hchain : ∀ L : ℕ, ‖M (2 ^ (K_n + L)) ω z - M (2 ^ K_n) ω z‖ ≤
              ∑ j ∈ Finset.range L, dyadicDiskOsc M x.val (r x) (K_n + j) ω := by
            intro L; induction L with
            | zero => simp
            | succ l ih =>
              rw [Finset.sum_range_succ]
              have hstep : ‖M (2 ^ (K_n + (l + 1))) ω z - M (2 ^ (K_n + l)) ω z‖ ≤
                  dyadicDiskOsc M x.val (r x) (K_n + l) ω :=
                norm_sub_le_dyadicDiskOsc (fun m hm ↦ ((hHol m (hk₀_n₀_x.trans
                  ((Nat.pow_le_pow_right (by norm_num) (hKn_k₀.trans (by omega))).trans
                  (Finset.mem_Icc.mp hm).1)) ω).continuousOn).mono hD_sub) hz
                  (Finset.mem_Icc.mpr ⟨Nat.pow_le_pow_right (by norm_num) (by omega), le_rfl⟩)
              have htri_l : ‖M (2 ^ (K_n + (l + 1))) ω z - M (2 ^ K_n) ω z‖ ≤
                  ‖M (2 ^ (K_n + l)) ω z - M (2 ^ K_n) ω z‖ +
                    ‖M (2 ^ (K_n + (l + 1))) ω z - M (2 ^ (K_n + l)) ω z‖ := by
                simpa [sub_add_sub_cancel'] using
                  norm_add_le (M (2 ^ (K_n + l)) ω z - M (2 ^ K_n) ω z)
                    (M (2 ^ (K_n + (l + 1))) ω z - M (2 ^ (K_n + l)) ω z)
              exact htri_l.trans (add_le_add ih hstep)
          simpa only [Nat.add_assoc] using hchain (J + 1)
        have htri : ‖M n ω z - M (2 ^ (K_n + J + 1)) ω z‖ ≤
            ‖M n ω z - M (2 ^ K_n) ω z‖ + ‖M (2 ^ (K_n + J + 1)) ω z - M (2 ^ K_n) ω z‖ := by
          simpa [sub_sub_sub_cancel_right] using
            norm_sub_le (M n ω z - M (2 ^ K_n) ω z) (M (2 ^ (K_n + J + 1)) ω z - M (2 ^ K_n) ω z)
        exact htri.trans (add_le_add h1 h2)
      have hint_rhs : Integrable (fun ω ↦ dyadicDiskOsc M x.val (r x) K_n ω +
          ∑ j ∈ Finset.range (J + 1), dyadicDiskOsc M x.val (r x) (K_n + j) ω) P :=
        (hInt_x K_n hKn_k₀).add
          (integrable_finsetSum _ fun j _ ↦ hInt_x (K_n + j) (by omega))
      calc (∫⁻ ω, gJ J ω ∂P)
          ≤ ∫⁻ ω, ENNReal.ofReal (dyadicDiskOsc M x.val (r x) K_n ω +
              ∑ j ∈ Finset.range (J + 1), dyadicDiskOsc M x.val (r x) (K_n + j) ω) ∂P :=
            lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hpt_J ω)
        _ = ENNReal.ofReal (∫ ω, (dyadicDiskOsc M x.val (r x) K_n ω +
              ∑ j ∈ Finset.range (J + 1), dyadicDiskOsc M x.val (r x) (K_n + j) ω) ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal hint_rhs (Eventually.of_forall fun _ ↦
              add_nonneg (dyadicDiskOsc_nonneg _ _ _ _ _)
                (Finset.sum_nonneg fun _ _ ↦ dyadicDiskOsc_nonneg _ _ _ _ _))).symm
        _ ≤ ENNReal.ofReal (2 * C₂ x * (ρ₂ ^ K_n / (1 - ρ₂))) := by
            apply ENNReal.ofReal_le_ofReal
            rw [integral_add (hInt_x K_n hKn_k₀)
              (integrable_finsetSum _ fun j _ ↦ hInt_x (K_n + j) (by omega)),
              integral_finsetSum _ fun j _ ↦ hInt_x (K_n + j) (by omega)]
            have h1_sub : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂_1
            have h1_le := ((hL1_x K_n hKn_k₀).trans_eq (by rw [hterm_ρ₂])).trans
              (mul_le_mul_of_nonneg_left (le_div_self (by positivity) h1_sub (by linarith))
                hC₂_x.le)
            have h2_le : ∑ j ∈ Finset.range (J + 1),
                ∫ ω, dyadicDiskOsc M x.val (r x) (K_n + j) ω ∂P ≤
                C₂ x * (ρ₂ ^ K_n / (1 - ρ₂)) := by
              calc ∑ j ∈ Finset.range (J + 1), ∫ ω, dyadicDiskOsc M x.val (r x) (K_n + j) ω ∂P
                  ≤ C₂ x * ∑ j ∈ Finset.range (J + 1), ρ₂ ^ (K_n + j) := by
                    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦
                      (hL1_x (K_n + j) (by omega)).trans_eq (by rw [hterm_ρ₂])
                _ ≤ C₂ x * ∑' j : ℕ, ρ₂ ^ (K_n + j) := mul_le_mul_of_nonneg_left
                    (hs_ρ₂.sum_le_tsum _ fun _ _ ↦ by positivity) hC₂_x.le
                _ = C₂ x * (ρ₂ ^ K_n / (1 - ρ₂)) := by rw [htsum_ρ₂]
            linarith
    have hae_lim :
        ∀ᵐ ω ∂P, ENNReal.ofReal ‖M n ω z - M_inf ω z‖ ≤ liminf (fun J ↦ gJ J ω) atTop := by
      filter_upwards [hΩ₀_ae] with ω hω
      have ht_sub : Tendsto (fun J : ℕ ↦ 2 ^ (K_n + J + 1)) atTop atTop :=
        tendsto_atTop_mono (fun J ↦ (Nat.lt_two_pow_self (n := K_n + J + 1)).le)
          (tendsto_atTop_mono (fun J ↦ by omega : ∀ J, J ≤ K_n + J + 1) tendsto_id)
      have ht_gJ : Tendsto (fun J ↦ gJ J ω) atTop (𝓝 (ENNReal.ofReal ‖M n ω z - M_inf ω z‖)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (((continuous_const.sub continuous_id).norm.tendsto _).comp
            (((h_unif_Ω₀ ω hω {z} (singleton_subset_iff.mpr (hD_sub hz))
              isCompact_singleton).tendsto_at (mem_singleton z)).comp ht_sub))
      rw [ht_gJ.liminf_eq]
    have hfatou : (∫⁻ ω, ENNReal.ofReal ‖M n ω z - M_inf ω z‖ ∂P) ≤
        ENNReal.ofReal (2 * C₂ x * (ρ₂ ^ K_n / (1 - ρ₂))) :=
      (lintegral_mono_ae hae_lim).trans ((lintegral_liminf_le' hgJ_meas).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall hgJ_lint_le)))
    have hint_diff : Integrable (fun ω ↦ M n ω z - M_inf ω z) P := by
      refine ⟨((((hMeas z (hD_sub hz) n hn_n₀).mono (𝒢.le n)).measurable).sub
        (hMeas_inf z (hD_sub hz))).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm,
        lintegral_congr fun ω ↦ (ofReal_norm (x := M n ω z - M_inf ω z)).symm]
      exact hfatou.trans_lt ENNReal.ofReal_lt_top
    have hρ₂Kn_le : ρ₂ ^ K_n ≤
        (2 : ℝ) ^ (2 * ε₀ x - α₀ x) * (n : ℝ) ^ (α₀ x - 2 * ε₀ x) := by
      have hrpow_ge : ((2 ^ (K_n + 1) : ℕ) : ℝ) ^ (α₀ x - 2 * ε₀ x) ≤
          (n : ℝ) ^ (α₀ x - 2 * ε₀ x) := by
        rw [show α₀ x - 2 * ε₀ x = -(2 * ε₀ x - α₀ x) by ring,
          Real.rpow_neg (by positivity), Real.rpow_neg (Nat.cast_nonneg n)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn_lt.le) (by linarith))
      rw [hterm_ρ₂ (K_n + 1), pow_succ'] at hrpow_ge
      have hρ_inv : (2 : ℝ) ^ (2 * ε₀ x - α₀ x) * ρ₂ = 1 := by
        dsimp [ρ₂]; rw [← Real.rpow_add two_pos,
          show 2 * ε₀ x - α₀ x + (α₀ x - 2 * ε₀ x) = 0 by ring, Real.rpow_zero]
      have hmul := mul_le_mul_of_nonneg_left hrpow_ge
        (Real.rpow_nonneg zero_le_two (2 * ε₀ x - α₀ x))
      rwa [← mul_assoc, hρ_inv, one_mul] at hmul
    rw [← ofReal_integral_eq_lintegral_ofReal hint_diff.norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)] at hfatou
    have h1_sub : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂_1
    have hfatou_nn : 0 ≤ 2 * C₂ x * (ρ₂ ^ K_n / (1 - ρ₂)) := mul_nonneg
      (mul_nonneg zero_le_two hC₂_x.le) (div_nonneg (pow_nonneg hρ₂_0.le _) h1_sub.le)
    refine ⟨hint_diff, ((ENNReal.ofReal_le_ofReal_iff hfatou_nn).mp hfatou).trans ?_⟩
    calc 2 * C₂ x * (ρ₂ ^ K_n / (1 - ρ₂))
        ≤ 2 * C₂ x * (((2 : ℝ) ^ (2 * ε₀ x - α₀ x) *
            (n : ℝ) ^ (α₀ x - 2 * ε₀ x)) / (1 - ρ₂)) := by
          gcongr
      _ = (2 * C₂ x * (2 : ℝ) ^ (2 * ε₀ x - α₀ x) / (1 - ρ₂)) *
            (n : ℝ) ^ (α₀ x - 2 * ε₀ x) := by ring
  have hInt_inf : ∀ z ∈ 𝒪, Integrable (fun ω ↦ M_inf ω z) P := fun z hz ↦ by
    let x : 𝒪 := ⟨z, hz⟩
    obtain ⟨hr_x, _, _, _, _, hk₀_n₀_x, _⟩ := h_ctrl x
    obtain ⟨hint_diff, -⟩ := h_fatou_disk x le_rfl z (Metric.mem_closedBall_self hr_x.le)
    rw [show (fun ω ↦ M_inf ω z) = fun ω ↦ M (2 ^ k₀ x) ω z -
        (M (2 ^ k₀ x) ω z - M_inf ω z) by ext ω; ring]
    exact ((hLp z hz _ hk₀_n₀_x).integrable (by rw [ENNReal.one_le_ofReal]; exact hq.le)).sub
      hint_diff
  refine ⟨M_inf, hHol_inf, fun z hz ↦ ⟨hMeas_inf z hz, hInt_inf z hz⟩,
    hΩ₀_ae.mono h_unif_Ω₀, fun K hK_sub hK ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨by simp [TendstoUniformlyOn], 1, one_pos,
      Eventually.of_forall fun _ ↦ ⟨0, le_rfl, by simp⟩, 0, le_rfl, n₀, le_rfl, by simp⟩
  let xo : K → 𝒪 := fun x ↦ ⟨x.val, hK_sub x.property⟩
  obtain ⟨F, hF_cover⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.val (r (xo x)))
    (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (h_ctrl (xo ⟨z, hz⟩)).1⟩)
  have hF_ne : F.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rcases hK_ne with ⟨z, hz⟩; simpa [h] using hF_cover hz
  set ε : ℝ := F.inf' hF_ne fun x ↦ ε₀ (xo x)
  have hε_pos : 0 < ε :=
    (Finset.lt_inf'_iff _).mpr fun x _ ↦ (h_ctrl (xo x)).2.2.2.2.1
  set K₀ := F.sup' hF_ne fun x ↦ k₀ (xo x); set N : ℕ := 2 ^ K₀
  have hN_ge : n₀ ≤ N := by
    obtain ⟨x₀, hx₀⟩ := hF_ne
    exact (h_ctrl (xo x₀)).2.2.2.2.2.1.trans (Nat.pow_le_pow_right (by norm_num)
      (Finset.le_sup' (fun x ↦ k₀ (xo x)) hx₀))
  let C_dL1 : K → ℝ := fun x ↦
    2 * C₂ (xo x) * (2 : ℝ) ^ (2 * ε₀ (xo x) - α₀ (xo x)) /
      (1 - (2 : ℝ) ^ (α₀ (xo x) - 2 * ε₀ (xo x)))
  have hCdL1_nn : ∀ x : K, 0 ≤ C_dL1 x := fun x ↦ by
    obtain ⟨_, _, _, _, hε₀_x, _, hC₂_x, _⟩ := h_ctrl (xo x)
    dsimp [C_dL1]
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hC₂_x.le) (by positivity))
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
        (by linarith [hα₀_np (xo x)]))).le
  set C_L1 : ℝ := ∑ x ∈ F, C_dL1 x
  have hC_L1_nn : 0 ≤ C_L1 := Finset.sum_nonneg fun x _ ↦ hCdL1_nn x
  have h_L1_rate : ∀ n ≥ N, ∀ z ∈ K,
      (n : ℝ) ^ (ε - α z) * (∫ ω, ‖M n ω z - M_inf ω z‖ ∂P) ≤ C_L1 ∧
      ∫ ω, ‖M n ω z - M_inf ω z‖ ∂P ≤ C_L1 * (n : ℝ) ^ (-ε) := fun n hn z hz ↦ by
    obtain ⟨x, hxF, hzx⟩ := mem_iUnion₂.mp (hF_cover hz)
    obtain ⟨_, _, _, hα₀_le_x, hε₀_x, _⟩ := h_ctrl (xo x)
    have hn_dx : 2 ^ k₀ (xo x) ≤ n := (Nat.pow_le_pow_right (by norm_num)
      (Finset.le_sup' (fun y ↦ k₀ (xo y)) hxF)).trans hn
    obtain ⟨-, hle_f⟩ := h_fatou_disk (xo x) hn_dx z (Metric.ball_subset_closedBall hzx)
    have hC_le : C_dL1 x ≤ C_L1 := Finset.single_le_sum (fun y _ ↦ hCdL1_nn y) hxF
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hn₀.trans (hN_ge.trans hn))
    have hε_le : ε ≤ ε₀ (xo x) := Finset.inf'_le _ hxF
    have hα_ge : α₀ (xo x) ≤ α z := hα₀_le_x z (Metric.ball_subset_closedBall hzx)
    have h_prod1 : (n : ℝ) ^ (ε - α z) * (n : ℝ) ^ (α₀ (xo x) - 2 * ε₀ (xo x)) ≤ 1 := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    refine ⟨?_, ?_⟩
    · calc (n : ℝ) ^ (ε - α z) * (∫ ω, ‖M n ω z - M_inf ω z‖ ∂P)
          ≤ (n : ℝ) ^ (ε - α z) * (C_dL1 x * (n : ℝ) ^ (α₀ (xo x) - 2 * ε₀ (xo x))) :=
            mul_le_mul_of_nonneg_left hle_f (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ = C_dL1 x * ((n : ℝ) ^ (ε - α z) * (n : ℝ) ^ (α₀ (xo x) - 2 * ε₀ (xo x))) := by ring
        _ ≤ C_dL1 x := mul_le_of_le_one_right (hCdL1_nn x) h_prod1
        _ ≤ C_L1 := hC_le
    · exact hle_f.trans (mul_le_mul hC_le (Real.rpow_le_rpow_of_exponent_le hn1
        (by linarith [hα₀_np (xo x)])) (Real.rpow_nonneg (Nat.cast_nonneg n) _) hC_L1_nn)
  have h_L1_unif : TendstoUniformlyOn (fun n z ↦ ∫ ω, ‖M n ω z - M_inf ω z‖ ∂P) 0 atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    have ht0 : Tendsto (fun n : ℕ ↦ C_L1 * (n : ℝ) ^ (-ε)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hε_pos).comp tendsto_natCast_atTop_atTop).const_mul C_L1
    filter_upwards [eventually_ge_atTop N,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp ht0 η hη)] with n hn hlt z hz
    rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (integral_nonneg fun ω ↦ norm_nonneg (M n ω z - M_inf ω z))]
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hC_L1_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _))] at hlt
    exact (h_L1_rate n hn z hz).2.trans_lt hlt
  have h_ae_K : ∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
      (n : ℝ) ^ (ε - α z) * ‖M n ω z - M_inf ω z‖ ≤ C := by
    filter_upwards [hΩ₀_ae, (Filter.eventually_all_finset F).mpr fun x _ ↦
      (h_ctrl (xo x)).2.2.2.2.2.2.2.2.2.2] with ω hω₀ hωF
    have hMinf_eq : ∀ z, M_inf ω z = limUnder atTop (fun m ↦ M m ω z) := fun z ↦ by
      simp [M_inf, hω₀]
    choose k₁_x hk₁_ge hk₁_osc using fun x : F ↦ hωF x.val x.property
    set K₁ := F.attach.sup' (Finset.attach_nonempty_iff.mpr hF_ne) k₁_x; set N₁ : ℕ := 2 ^ K₁
    have h_bdd_m : ∀ m ≥ n₀, ∃ B ≥ 0, ∀ z ∈ K,
        (m : ℝ) ^ (ε - α z) * ‖M m ω z - M_inf ω z‖ ≤ B := fun m hm ↦ by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (hn₀.trans hm)
      obtain ⟨_, _, hmax⟩ := hK.exists_isMaxOn hK_ne
        (((continuousOn_const.rpow (continuousOn_const.sub (hα.mono hK_sub))
          fun _ _ ↦ Or.inl hm_pos.ne')).mul
          (((hHol m hm ω).continuousOn.sub (hHol_inf ω).continuousOn).mono hK_sub).norm)
      exact ⟨_, mul_nonneg (by positivity) (norm_nonneg _), fun z hz ↦ hmax hz⟩
    choose B_m hBm_nn hBm_le using fun m : Finset.Ico n₀ N₁ ↦
      h_bdd_m m.val (Finset.mem_Ico.mp m.property).1
    let C_ae : F → ℝ := fun x ↦
      2 * (2 : ℝ) ^ (ε₀ (xo x.val) - α₀ (xo x.val)) /
        (1 - (2 : ℝ) ^ (α₀ (xo x.val) - ε₀ (xo x.val)))
    have hC_ae_nn : ∀ x : F, 0 ≤ C_ae x := fun x ↦ by
      have hε₀_x := (h_ctrl (xo x.val)).2.2.2.2.1
      exact div_nonneg (by positivity) (sub_pos.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hα₀_np (xo x.val)]))).le
    refine ⟨(∑ x : F, C_ae x) + ∑ m : Finset.Ico n₀ N₁, B_m m,
      add_nonneg (Finset.sum_nonneg fun x _ ↦ hC_ae_nn x) (Finset.sum_nonneg fun m _ ↦ hBm_nn m),
      fun n hn z hz ↦ ?_⟩
    rcases lt_or_ge n N₁ with hn_lt | hn_ge
    · let nm : Finset.Ico n₀ N₁ := ⟨n, Finset.mem_Ico.mpr ⟨hn, hn_lt⟩⟩
      have h1 := hBm_le nm z hz
      have h2 := Finset.single_le_sum (fun m _ ↦ hBm_nn m) (Finset.mem_univ nm)
      have h3 : 0 ≤ ∑ x : F, C_ae x := Finset.sum_nonneg fun x _ ↦ hC_ae_nn x
      linarith
    · obtain ⟨x, hxF, hzx⟩ := mem_iUnion₂.mp (hF_cover hz)
      let xf : F := ⟨x, hxF⟩
      obtain ⟨_, _, _, hα₀_le_x, _⟩ := h_ctrl (xo x)
      have hn_kx : 2 ^ k₁_x xf ≤ n := (Nat.pow_le_pow_right (by norm_num)
        (Finset.le_sup' k₁_x (Finset.mem_attach F xf))).trans hn_ge
      have htail := (h_unif_disk (xo x) (hk₁_ge xf) (hk₁_osc xf)).2 n hn_kx z
        (Metric.ball_subset_closedBall hzx)
      rw [← hMinf_eq z] at htail
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hn₀.trans hn)
      have hε_le : ε ≤ ε₀ (xo x) := Finset.inf'_le _ hxF
      have hα_ge : α₀ (xo x) ≤ α z := hα₀_le_x z (Metric.ball_subset_closedBall hzx)
      have h_prod1 : (n : ℝ) ^ (ε - α z) * (n : ℝ) ^ (α₀ (xo x) - ε₀ (xo x)) ≤ 1 := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
        exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      have hle_xf : (n : ℝ) ^ (ε - α z) * ‖M n ω z - M_inf ω z‖ ≤ C_ae xf := by
        calc (n : ℝ) ^ (ε - α z) * ‖M n ω z - M_inf ω z‖
            ≤ (n : ℝ) ^ (ε - α z) * (C_ae xf * (n : ℝ) ^ (α₀ (xo x) - ε₀ (xo x))) :=
              mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          _ = C_ae xf * ((n : ℝ) ^ (ε - α z) * (n : ℝ) ^ (α₀ (xo x) - ε₀ (xo x))) := by ring
          _ ≤ C_ae xf := mul_le_of_le_one_right (hC_ae_nn xf) h_prod1
      have hle_s := Finset.single_le_sum (fun y _ ↦ hC_ae_nn y) (Finset.mem_univ xf)
      have hnn2 : 0 ≤ ∑ m : Finset.Ico n₀ N₁, B_m m := Finset.sum_nonneg fun m _ ↦ hBm_nn m
      linarith
  exact ⟨h_L1_unif, ε, hε_pos, h_ae_K, C_L1, hC_L1_nn, N, hN_ge,
    fun n hn z hz ↦ (h_L1_rate n hn z hz).1⟩

/-- Specialization of `ProbabilityTheory.exists_holomorphic_martingale_limit_of_nonpos` to
`n₀ = 1`. -/
theorem exists_holomorphic_martingale_limit_of_nonpos_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {𝒪 : Set ℂ}
    {M : ℕ → Ω → ℂ → ℂ} {q : ℝ} {α δ : ℂ → ℝ} (h𝒪 : IsOpen 𝒪)
    (hHol : ∀ n ≥ 1, ∀ ω, DifferentiableOn ℂ (M n ω) 𝒪)
    (hMeas : ∀ z ∈ 𝒪, ∀ n ≥ 1, StronglyMeasurable[𝒢 n] (fun ω ↦ M n ω z))
    (hLp : ∀ z ∈ 𝒪, ∀ n ≥ 1, MemLp (fun ω ↦ M n ω z) (ENNReal.ofReal q) P)
    (hMart : ∀ z ∈ 𝒪, ∀ n ≥ 1, P[fun ω ↦ M (n + 1) ω z | 𝒢 n] =ᵐ[P] fun ω ↦ M n ω z)
    (hq : 1 < q) (hα : ContinuousOn α 𝒪) (hδ : ContinuousOn δ 𝒪) (hδ_pos : ∀ z ∈ 𝒪, 0 < δ z)
    (hDyadic : ∀ K ⊆ 𝒪, IsCompact K → ∃ C ≥ 0, ∃ N ≥ 1, ∀ n ≥ N, ∀ z ∈ K,
      ∫ ω, ‖M (2 * n) ω z - M n ω z‖ ^ q ∂P ≤ C * (n : ℝ) ^ (α z * q - δ z))
    (hα_nonpos : ∀ z ∈ 𝒪, α z ≤ 0) :
    ∃ M_inf : Ω → ℂ → ℂ,
      (∀ ω, DifferentiableOn ℂ (M_inf ω) 𝒪) ∧
      (∀ z ∈ 𝒪, Measurable (fun ω ↦ M_inf ω z) ∧ Integrable (fun ω ↦ M_inf ω z) P) ∧
      (∀ᵐ ω ∂P, ∀ K ⊆ 𝒪, IsCompact K →
        TendstoUniformlyOn (fun n z ↦ M n ω z) (M_inf ω) atTop K) ∧
      (∀ K ⊆ 𝒪, IsCompact K →
        TendstoUniformlyOn (fun n z ↦ ∫ ω, ‖M n ω z - M_inf ω z‖ ∂P) 0 atTop K ∧
        ∃ ε > 0,
          (∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ n → ∀ z ∈ K,
            (n : ℝ) ^ (ε - α z) * ‖M n ω z - M_inf ω z‖ ≤ C) ∧
          (∃ C ≥ 0, ∃ N ≥ 1, ∀ n : ℕ, N ≤ n → ∀ z ∈ K,
            (n : ℝ) ^ (ε - α z) * (∫ ω, ‖M n ω z - M_inf ω z‖ ∂P) ≤ C)) :=
  exists_holomorphic_martingale_limit_of_nonpos le_rfl h𝒪 hHol hMeas hLp hMart hq hα hδ hδ_pos
    hDyadic hα_nonpos

/-- Biggins–Sénizergues holomorphic martingale convergence theorem (Part (ii), $\alpha \le 0$)
when the dyadic $L^q$ bound holds for all $n \ge n_0$, yielding the uniform $L^1(\mathbb{P})$
polynomial rate across every $n \ge n_0$. -/
theorem exists_holomorphic_martingale_limit_of_nonpos_of_dyadic_ge {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ}
    {𝒪 : Set ℂ} {M : ℕ → Ω → ℂ → ℂ} {n₀ : ℕ} {q : ℝ} {α δ : ℂ → ℝ} (hn₀ : 1 ≤ n₀)
    (h𝒪 : IsOpen 𝒪) (hHol : ∀ n ≥ n₀, ∀ ω, DifferentiableOn ℂ (M n ω) 𝒪)
    (hMeas : ∀ z ∈ 𝒪, ∀ n ≥ n₀, StronglyMeasurable[𝒢 n] (fun ω ↦ M n ω z))
    (hLp : ∀ z ∈ 𝒪, ∀ n ≥ n₀, MemLp (fun ω ↦ M n ω z) (ENNReal.ofReal q) P)
    (hMart : ∀ z ∈ 𝒪, ∀ n ≥ n₀, P[fun ω ↦ M (n + 1) ω z | 𝒢 n] =ᵐ[P] fun ω ↦ M n ω z)
    (hq : 1 < q) (hα : ContinuousOn α 𝒪) (hδ : ContinuousOn δ 𝒪) (hδ_pos : ∀ z ∈ 𝒪, 0 < δ z)
    (hDyadic : ∀ K ⊆ 𝒪, IsCompact K → ∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
      ∫ ω, ‖M (2 * n) ω z - M n ω z‖ ^ q ∂P ≤ C * (n : ℝ) ^ (α z * q - δ z))
    (hα_nonpos : ∀ z ∈ 𝒪, α z ≤ 0) :
    ∃ M_inf : Ω → ℂ → ℂ,
      (∀ ω, DifferentiableOn ℂ (M_inf ω) 𝒪) ∧
      (∀ z ∈ 𝒪, Measurable (fun ω ↦ M_inf ω z) ∧ Integrable (fun ω ↦ M_inf ω z) P) ∧
      (∀ᵐ ω ∂P, ∀ K ⊆ 𝒪, IsCompact K →
        TendstoUniformlyOn (fun n z ↦ M n ω z) (M_inf ω) atTop K) ∧
      (∀ K ⊆ 𝒪, IsCompact K →
        TendstoUniformlyOn (fun n z ↦ ∫ ω, ‖M n ω z - M_inf ω z‖ ∂P) 0 atTop K ∧
        ∃ ε > 0,
          (∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
            (n : ℝ) ^ (ε - α z) * ‖M n ω z - M_inf ω z‖ ≤ C) ∧
          (∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
            (n : ℝ) ^ (ε - α z) * (∫ ω, ‖M n ω z - M_inf ω z‖ ∂P) ≤ C)) := by
  have hInit := l1_bdd_of_dyadic_ge hn₀ hMeas hLp hMart hq hα hδ hDyadic
  obtain ⟨M_inf, hHol_inf, hMI_inf, hae_unif, hK_prop⟩ :=
    exists_holomorphic_martingale_limit_of_nonpos hn₀ h𝒪 hHol hMeas hLp hMart hq hα hδ hδ_pos
      (fun L hL_sub hL ↦ by obtain ⟨C, hC, h⟩ := hDyadic L hL_sub hL; exact ⟨C, hC, n₀, le_rfl, h⟩)
      hα_nonpos
  refine ⟨M_inf, hHol_inf, hMI_inf, hae_unif, fun K hK_sub hK ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨by simp [TendstoUniformlyOn], 1, one_pos,
      Eventually.of_forall fun _ ↦ ⟨0, le_rfl, by simp⟩, 0, le_rfl, by simp⟩
  obtain ⟨hL1_unif, ε, hε_pos, hae_rate, C_tail, hC_tail_nn, N, hN_ge, htail⟩ := hK_prop K hK_sub hK
  obtain ⟨B_N, hBN_nn, hBN⟩ := hInit K hK_sub hK N hN_ge
  obtain ⟨z_max, _, hα_max⟩ := hK.exists_isMaxOn hK_ne (hα.mono hK_sub)
  obtain ⟨z_min, _, hα_min⟩ := hK.exists_isMinOn hK_ne (hα.mono hK_sub)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (hn₀.trans hN_ge)
  set fac_N : ℝ := (N : ℝ) ^ (ε - α z_min)
  set B_inf : ℝ := B_N + C_tail * (N : ℝ) ^ (α z_max - ε)
  have hB_inf_nn : 0 ≤ B_inf := add_nonneg hBN_nn (mul_nonneg hC_tail_nn (by positivity))
  refine ⟨hL1_unif, ε, hε_pos, hae_rate, C_tail + fac_N * (B_N + B_inf),
    add_nonneg hC_tail_nn (mul_nonneg (by positivity) (add_nonneg hBN_nn hB_inf_nn)),
    fun n hn z hz ↦ ?_⟩
  rcases lt_or_ge n N with hn_lt | hn_ge
  · have h_N_inf : ∫ ω, ‖M N ω z - M_inf ω z‖ ∂P ≤ C_tail * (N : ℝ) ^ (α z_max - ε) := by
      have hmul := mul_le_mul_of_nonneg_left (htail N le_rfl z hz)
        (Real.rpow_nonneg hN_pos.le (α z - ε))
      rw [← mul_assoc, ← Real.rpow_add hN_pos, show α z - ε + (ε - α z) = 0 by ring,
        Real.rpow_zero, one_mul, mul_comm] at hmul
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (hn₀.trans hN_ge)
      have hle_max : α z ≤ α z_max := hα_max hz
      exact hmul.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) hC_tail_nn)
    have h_n_n0 : ∫ ω, ‖M n ω z - M n₀ ω z‖ ∂P ≤ B_N :=
      (integral_martingale_sub_mono (M := fun k ω ↦ M k ω z) hn hn_lt.le (hMeas z (hK_sub hz))
        (fun k hk ↦ (hLp z (hK_sub hz) k hk).integrable
          (by rw [ENNReal.one_le_ofReal]; exact hq.le))
        (hMart z (hK_sub hz))).trans (hBN z hz)
    have hint_1 : Integrable (fun ω ↦ ‖M n ω z - M n₀ ω z‖) P :=
      (((hLp z (hK_sub hz) n hn).sub (hLp z (hK_sub hz) n₀ le_rfl)).integrable
        (by rw [ENNReal.one_le_ofReal]; exact hq.le)).norm
    have hint_2 : Integrable (fun ω ↦ ‖M N ω z - M n₀ ω z‖) P :=
      (((hLp z (hK_sub hz) N hN_ge).sub (hLp z (hK_sub hz) n₀ le_rfl)).integrable
        (by rw [ENNReal.one_le_ofReal]; exact hq.le)).norm
    have hint_3 : Integrable (fun ω ↦ ‖M N ω z - M_inf ω z‖) P :=
      (((hLp z (hK_sub hz) N hN_ge).integrable
        (by rw [ENNReal.one_le_ofReal]; exact hq.le)).sub (hMI_inf z (hK_sub hz)).2).norm
    have hint_lhs : Integrable (fun ω ↦ ‖M n ω z - M_inf ω z‖) P :=
      (((hLp z (hK_sub hz) n hn).integrable
        (by rw [ENNReal.one_le_ofReal]; exact hq.le)).sub (hMI_inf z (hK_sub hz)).2).norm
    have htri := (integral_mono hint_lhs ((hint_1.add hint_2).add hint_3) fun ω ↦ by
      have h1 := norm_add_le (M n ω z - M N ω z) (M N ω z - M_inf ω z)
      rw [sub_add_sub_cancel] at h1
      have h2 := norm_sub_le (M n ω z - M n₀ ω z) (M N ω z - M n₀ ω z)
      rw [sub_sub_sub_cancel_right] at h2
      simp only [Pi.add_apply]; linarith).trans_eq
      ((integral_add (hint_1.add hint_2) hint_3).trans
        (congrArg (· + _) (integral_add hint_1 hint_2)))
    have h_sum_le : ∫ ω, ‖M n ω z - M_inf ω z‖ ∂P ≤ B_N + B_inf := by
      dsimp [B_inf]; linarith [hBN z hz]
    have hle_min : α z_min ≤ α z := hα_min hz
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (hn₀.trans hN_ge)
    have hrpow_le : (n : ℝ) ^ (ε - α z) ≤ fac_N :=
      (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn_lt.le)
        (by linarith [hα_nonpos z (hK_sub hz)])).trans
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have hprod := mul_le_mul hrpow_le h_sum_le
      (integral_nonneg fun ω ↦ norm_nonneg (M n ω z - M_inf ω z)) (by positivity)
    linarith
  · exact (htail n hn_ge z hz).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg hBN_nn hB_inf_nn)))

end HolomorphicLimit

end ProbabilityTheory
