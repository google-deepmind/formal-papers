module

public import PaperLib.Probability.Martingale.HilbertLp
public import PaperLib.Probability.Martingale.CauchyDoob

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.BorelCantelli

/-!
# Dyadic Oscillation Control and Polynomial Growth for Holomorphic Martingales

This module develops the dyadic closed-disk oscillation calculus for holomorphic martingales on
an open planar domain $\mathcal{O} \subseteq \mathbb{C}$ and establishes Part (i) of the
Biggins–Sénizergues theorem (locally uniform polynomial growth when $\alpha > 0$) under standard
Lean axioms:

1. **Dyadic closed-disk oscillation API**: defines `ProbabilityTheory.dyadicDiskOsc` on
   $[2^k, 2^{k+1}] \times \overline{B}(z_0, r)$, establishes nonnegativity, pointwise increment
   dominance, dyadic telescoping, geometric tail summability, and—via the concentric-disk
   Cauchy–Doob inequality in `PaperLib.Probability.Martingale.CauchyDoob`, Jensen's
   inequality, and Borel–Cantelli—local $L^1(\mathbb{P})$ and almost-sure Borel–Cantelli
   oscillation control around every $z_0 \in \mathcal{O}$.
2. **Global $L^1(\mathbb{P})$ martingale monotonicity and dyadic boundedness**: establishes
   monotonicity of $n \mapsto \mathbb{E}[\|M_n - M_{n_0}\|]$ and uniform compact $L^1$ bounds
   from global dyadic $L^q$ increment assumptions.
3. **Biggins–Sénizergues polynomial growth ($\alpha > 0$)**: proves that for every compact
   $K \subseteq \mathcal{O}$ there exists $\varepsilon > 0$ such that
   $n^{\varepsilon - \alpha(z)} \|M_n(z) - M_{n_0}(z)\|$ is uniformly bounded almost surely and
   in $L^1(\mathbb{P})$.

## Main declarations

* `ProbabilityTheory.dyadicDiskOsc`, `ProbabilityTheory.dyadicDiskOsc_def`,
  `ProbabilityTheory.dyadicDiskOsc_nonneg`, `ProbabilityTheory.norm_sub_le_dyadicDiskOsc`,
  `ProbabilityTheory.telescope_dyadic_le`, `ProbabilityTheory.dyadic_tail_tsum_eq`: dyadic
  closed-disk oscillation and telescoping calculus.
* `ProbabilityTheory.exists_dyadicDiskOsc_local_control`: local radius, exponent, $L^1$, and
  almost-sure Borel–Cantelli dyadic oscillation control around any $z_0 \in \mathcal{O}$.
* `ProbabilityTheory.integral_martingale_sub_mono`, `ProbabilityTheory.l1_bdd_of_dyadic_ge`:
  $L^1(\mathbb{P})$ monotonicity and uniform compact bounds from global dyadic $L^q$ control.
* `ProbabilityTheory.holomorphic_martingale_growth_of_pos`,
  `ProbabilityTheory.holomorphic_martingale_growth_of_pos_one`,
  `ProbabilityTheory.holomorphic_martingale_growth_of_pos_of_dyadic_ge`: Biggins–Sénizergues
  locally uniform polynomial growth ($\alpha > 0$) theorems.

## References

* Emmanuel Kammerer, *Depth profile of depth-weighted trees with bounded weights*,
  arXiv:2607.05366 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Dyadic disk oscillation and Borel–Cantelli control -/

section DyadicOscillation

/-- Dyadic maximal oscillation of a complex-valued process `M` on the closed disk
$\overline{B}(z_0, r)$ over the dyadic block $[2^k, 2^{k+1}]$:
$\sup_{z \in \overline{B}(z_0, r)} \max_{2^k \le m \le 2^{k+1}}
\|M_m(\omega, z) - M_{2^k}(\omega, z)\|$. -/
def dyadicDiskOsc {Ω : Type*} (M : ℕ → Ω → ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  sSup ((fun z ↦ (Finset.Icc (2 ^ k) (2 ^ (k + 1))).sup'
    (Finset.nonempty_Icc.mpr (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))
    (fun m ↦ ‖M m ω z - M (2 ^ k) ω z‖)) '' Metric.closedBall z₀ r)

/-- Definitional characterization of `ProbabilityTheory.dyadicDiskOsc`. -/
theorem dyadicDiskOsc_def {Ω : Type*} (M : ℕ → Ω → ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (k : ℕ)
    (ω : Ω) :
    dyadicDiskOsc M z₀ r k ω =
      sSup ((fun z ↦ (Finset.Icc (2 ^ k) (2 ^ (k + 1))).sup'
        (Finset.nonempty_Icc.mpr (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))
        (fun m ↦ ‖M m ω z - M (2 ^ k) ω z‖)) '' Metric.closedBall z₀ r) :=
  (rfl)

/-- Nonnegativity of `ProbabilityTheory.dyadicDiskOsc`. -/
theorem dyadicDiskOsc_nonneg {Ω : Type*} (M : ℕ → Ω → ℂ → ℂ) (z₀ : ℂ) (r : ℝ)
    (k : ℕ) (ω : Ω) : 0 ≤ dyadicDiskOsc M z₀ r k ω := by
  rw [dyadicDiskOsc_def]
  exact Real.sSup_nonneg fun y hy ↦ by
    rcases hy with ⟨z, _, rfl⟩
    exact (norm_nonneg _).trans (Finset.le_sup' (f := fun m ↦ ‖M m ω z - M (2 ^ k) ω z‖)
      (Finset.mem_Icc.mpr ⟨le_rfl, Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)⟩))

/-- Pointwise increment bound on $\overline{B}(z_0, r)$ over $[2^k, 2^{k+1}]$ in terms of
`ProbabilityTheory.dyadicDiskOsc`. -/
theorem norm_sub_le_dyadicDiskOsc {Ω : Type*} {M : ℕ → Ω → ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    {k m : ℕ} {ω : Ω} {z : ℂ}
    (h_cont : ∀ j ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1)),
      ContinuousOn (M j ω) (Metric.closedBall z₀ r))
    (hz : z ∈ Metric.closedBall z₀ r) (hm : m ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1))) :
    ‖M m ω z - M (2 ^ k) ω z‖ ≤ dyadicDiskOsc M z₀ r k ω := by
  rw [dyadicDiskOsc_def]
  have hne : (Finset.Icc (2 ^ k) (2 ^ (k + 1))).Nonempty :=
    Finset.nonempty_Icc.mpr (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
  have h2k : 2 ^ k ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1)) :=
    Finset.mem_Icc.mpr ⟨le_rfl, Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)⟩
  have hcont_sup : ContinuousOn (fun w ↦ (Finset.Icc (2 ^ k) (2 ^ (k + 1))).sup' hne
      (fun j ↦ ‖M j ω w - M (2 ^ k) ω w‖)) (Metric.closedBall z₀ r) := by
    rw [show (fun w ↦ (Finset.Icc (2 ^ k) (2 ^ (k + 1))).sup' hne fun j ↦
        ‖M j ω w - M (2 ^ k) ω w‖) = (Finset.Icc (2 ^ k) (2 ^ (k + 1))).sup' hne
        (fun j w ↦ ‖M j ω w - M (2 ^ k) ω w‖) by
      ext w; exact (Finset.sup'_apply hne (fun j w' ↦ ‖M j ω w' - M (2 ^ k) ω w'‖) w).symm]
    exact Finset.sup'_induction _ _
      (p := fun h : ℂ → ℝ ↦ ContinuousOn h (Metric.closedBall z₀ r))
      (fun _ hf₁ _ hf₂ ↦ hf₁.sup hf₂) fun j hj ↦ ((h_cont j hj).sub (h_cont _ h2k)).norm
  exact (Finset.le_sup' (f := fun j ↦ ‖M j ω z - M (2 ^ k) ω z‖) hm).trans
    (le_csSup (((isCompact_closedBall z₀ r).image_of_continuousOn hcont_sup).bddAbove)
      (mem_image_of_mem _ hz))

private lemma finset_Ico_succ_right (a b : ℕ) : Finset.Ico a (b + 1) = Finset.Icc a b := by
  ext x; simp

/-- Dyadic telescoping inequality bounding $\|M_n(\omega, z) - M_{2^{k_0}}(\omega, z)\|$ for
$n \ge 2^{k_0}$ by the sum of `ProbabilityTheory.dyadicDiskOsc` over
$k \in [k_0, \lfloor \log_2 n \rfloor]$. -/
theorem telescope_dyadic_le {Ω : Type*} {M : ℕ → Ω → ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    {k₀ n : ℕ} {ω : Ω} {z : ℂ} (hk₀n : 2 ^ k₀ ≤ n) (hn_pos : 1 ≤ n)
    (h_cont : ∀ j ≥ 2 ^ k₀, ContinuousOn (M j ω) (Metric.closedBall z₀ r))
    (hz : z ∈ Metric.closedBall z₀ r) :
    ‖M n ω z - M (2 ^ k₀) ω z‖ ≤
      ∑ k ∈ Finset.Icc k₀ (Nat.log 2 n), dyadicDiskOsc M z₀ r k ω := by
  set K := Nat.log 2 n
  have h2K_le : 2 ^ K ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hk₀K : k₀ ≤ K := (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr hk₀n
  have hchain : ∀ j, k₀ ≤ j →
      ‖M (2 ^ j) ω z - M (2 ^ k₀) ω z‖ ≤ ∑ k ∈ Finset.Ico k₀ j, dyadicDiskOsc M z₀ r k ω := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm]
      have hstep : ‖M (2 ^ (m + 1)) ω z - M (2 ^ m) ω z‖ ≤ dyadicDiskOsc M z₀ r m ω :=
        norm_sub_le_dyadicDiskOsc
          (fun l hl ↦ h_cont l ((Nat.pow_le_pow_right (by norm_num) hm).trans
            (Finset.mem_Icc.mp hl).1)) hz
          (Finset.mem_Icc.mpr ⟨Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m), le_rfl⟩)
      have htri_m : ‖M (2 ^ (m + 1)) ω z - M (2 ^ k₀) ω z‖ ≤
          ‖M (2 ^ m) ω z - M (2 ^ k₀) ω z‖ + ‖M (2 ^ (m + 1)) ω z - M (2 ^ m) ω z‖ := by
        simpa [sub_add_sub_cancel'] using
          norm_add_le (M (2 ^ m) ω z - M (2 ^ k₀) ω z) (M (2 ^ (m + 1)) ω z - M (2 ^ m) ω z)
      exact htri_m.trans (add_le_add ih hstep)
  have hlast : ‖M n ω z - M (2 ^ K) ω z‖ ≤ dyadicDiskOsc M z₀ r K ω :=
    norm_sub_le_dyadicDiskOsc (fun l hl ↦ h_cont l ((Nat.pow_le_pow_right (by norm_num) hk₀K).trans
      (Finset.mem_Icc.mp hl).1)) hz (Finset.mem_Icc.mpr ⟨h2K_le, hn_lt.le⟩)
  have htri : ‖M n ω z - M (2 ^ k₀) ω z‖ ≤
      ‖M n ω z - M (2 ^ K) ω z‖ + ‖M (2 ^ K) ω z - M (2 ^ k₀) ω z‖ := by
    simpa [sub_add_sub_cancel] using
      norm_add_le (M n ω z - M (2 ^ K) ω z) (M (2 ^ K) ω z - M (2 ^ k₀) ω z)
  have hsum : dyadicDiskOsc M z₀ r K ω + ∑ k ∈ Finset.Ico k₀ K, dyadicDiskOsc M z₀ r k ω =
      ∑ k ∈ Finset.Icc k₀ K, dyadicDiskOsc M z₀ r k ω := by
    rw [add_comm, ← Finset.sum_Ico_succ_top hk₀K, finset_Ico_succ_right]
  exact htri.trans ((add_le_add hlast (hchain K hk₀K)).trans_eq hsum)

/-- Geometric tail summability and exact value
$\sum_{j=0}^\infty \rho^{K + j} = \rho^K / (1 - \rho)$ for $0 \le \rho < 1$. -/
theorem dyadic_tail_tsum_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K : ℕ) :
    Summable (fun j : ℕ ↦ ρ ^ (K + j)) ∧ (∑' j : ℕ, ρ ^ (K + j)) = ρ ^ K / (1 - ρ) := by
  have hs : Summable (fun j : ℕ ↦ ρ ^ j) := summable_geometric_of_lt_one hρ0 hρ1
  rw [show (fun j : ℕ ↦ ρ ^ (K + j)) = fun j : ℕ ↦ ρ ^ K * ρ ^ j by ext j; exact pow_add ρ K j]
  exact ⟨hs.mul_left _, by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]⟩

/-- Local dyadic-oscillation disk control for a holomorphic martingale: around every point
$z_0 \in \mathcal{O}$ there exist a radius $r > 0$ with $\overline{B}(z_0, 2 r) \subseteq
\mathcal{O}$, $\alpha_0 = \min_{\overline{B}(z_0, r)} \alpha$, $\varepsilon_0 > 0$, $C_2 > 0$,
and $k_0 \in \mathbb{N}$ with $n_0 \le 2^{k_0}$ such that the dyadic disk oscillations satisfy
measurability, $L^1(\mathbb{P})$ decay at rate $O((2^k)^{\alpha_0 - 2 \varepsilon_0})$, and
almost-sure Borel–Cantelli decay at rate $(2^k)^{\alpha_0 - \varepsilon_0}$. -/
theorem exists_dyadicDiskOsc_local_control {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {𝒪 : Set ℂ}
    {M : ℕ → Ω → ℂ → ℂ} {n₀ : ℕ} {q : ℝ} {α δ : ℂ → ℝ} (h𝒪 : IsOpen 𝒪)
    (hHol : ∀ n ≥ n₀, ∀ ω, DifferentiableOn ℂ (M n ω) 𝒪)
    (hMeas : ∀ z ∈ 𝒪, ∀ n ≥ n₀, StronglyMeasurable[𝒢 n] (fun ω ↦ M n ω z))
    (hLp : ∀ z ∈ 𝒪, ∀ n ≥ n₀, MemLp (fun ω ↦ M n ω z) (ENNReal.ofReal q) P)
    (hMart : ∀ z ∈ 𝒪, ∀ n ≥ n₀, P[fun ω ↦ M (n + 1) ω z | 𝒢 n] =ᵐ[P] fun ω ↦ M n ω z)
    (hq : 1 < q) (hα : ContinuousOn α 𝒪) (hδ : ContinuousOn δ 𝒪) (hδ_pos : ∀ z ∈ 𝒪, 0 < δ z)
    (hDyadic : ∀ K ⊆ 𝒪, IsCompact K → ∃ C ≥ 0, ∃ N ≥ n₀, ∀ n ≥ N, ∀ z ∈ K,
      ∫ ω, ‖M (2 * n) ω z - M n ω z‖ ^ q ∂P ≤ C * (n : ℝ) ^ (α z * q - δ z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ 𝒪) :
    ∃ (r α₀ ε₀ C₂ : ℝ) (k₀ : ℕ),
      0 < r ∧ Metric.closedBall z₀ (2 * r) ⊆ 𝒪 ∧
      (∃ z_min ∈ Metric.closedBall z₀ r, α z_min = α₀) ∧
      (∀ z ∈ Metric.closedBall z₀ r, α₀ ≤ α z) ∧
      0 < ε₀ ∧ n₀ ≤ 2 ^ k₀ ∧ 0 < C₂ ∧
      (∀ k ≥ k₀, Measurable (dyadicDiskOsc M z₀ r k)) ∧
      (∀ k ≥ k₀, Integrable (dyadicDiskOsc M z₀ r k) P) ∧
      (∀ k ≥ k₀,
        ∫ ω, dyadicDiskOsc M z₀ r k ω ∂P ≤ C₂ * ((2 ^ k : ℕ) : ℝ) ^ (α₀ - 2 * ε₀)) ∧
      (∀ᵐ ω ∂P, ∃ k₁ ≥ k₀, ∀ k ≥ k₁,
        dyadicDiskOsc M z₀ r k ω ≤ ((2 ^ k : ℕ) : ℝ) ^ (α₀ - ε₀)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨R₁, hR₁, hB₁⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h𝒪.mem_nhds hz₀)
  obtain ⟨w_min, hw_min_mem, hw_min⟩ := (isCompact_closedBall z₀ R₁).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hR₁.le) (hδ.mono hB₁)
  set δ₀ : ℝ := δ w_min; have hδ₀_pos : 0 < δ₀ := hδ_pos w_min (hB₁ hw_min_mem)
  obtain ⟨R₂, hR₂, hR₂_osc⟩ := Metric.continuousAt_iff.mp
    ((hα z₀ hz₀).continuousAt (h𝒪.mem_nhds hz₀)) (δ₀ / (4 * q)) (by positivity)
  set r : ℝ := min R₁ R₂ / 4; have hr : 0 < r := by positivity
  have h2r_R₁ : 2 * r ≤ R₁ := by dsimp [r]; linarith [min_le_left R₁ R₂]
  have h2r_lt_R₂ : 2 * r < R₂ := by dsimp [r]; linarith [min_le_right R₁ R₂]
  have hsub2 : Metric.closedBall z₀ (2 * r) ⊆ 𝒪 :=
    (Metric.closedBall_subset_closedBall h2r_R₁).trans hB₁
  have hsub1 : Metric.closedBall z₀ r ⊆ Metric.closedBall z₀ (2 * r) :=
    Metric.closedBall_subset_closedBall (by linarith)
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := (isCompact_closedBall z₀ r).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hr.le) (hα.mono (hsub1.trans hsub2))
  set α₀ : ℝ := α z_min
  have h_exp_le : ∀ w ∈ Metric.closedBall z₀ (2 * r), α w * q - δ w ≤ α₀ * q - δ₀ / 2 := by
    intro w hw
    have hδ_le : δ₀ ≤ δ w := hw_min (Metric.closedBall_subset_closedBall h2r_R₁ hw)
    have h1 := hR₂_osc ((Metric.mem_closedBall.mp hw).trans_lt h2r_lt_R₂)
    have h2 := hR₂_osc ((Metric.mem_closedBall.mp (hsub1 hz_min_mem)).trans_lt h2r_lt_R₂)
    rw [Real.dist_eq] at h1 h2
    have hα_diff : α w ≤ α₀ + δ₀ / (2 * q) := by
      have hdiv : δ₀ / (4 * q) + δ₀ / (4 * q) = δ₀ / (2 * q) := by field_simp [hq0.ne']; ring
      dsimp [α₀]; linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]
    have hmul := mul_le_mul_of_nonneg_right hα_diff hq0.le
    rw [add_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hq0.ne'] at hmul; linarith
  obtain ⟨C_K, hC_K_nn, N_K, hN_K, hDy_B⟩ := hDyadic (Metric.closedBall z₀ (2 * r)) hsub2
    (isCompact_closedBall z₀ (2 * r))
  set k₀ : ℕ := Nat.log 2 N_K + 1
  have hk₀_N : N_K ≤ 2 ^ k₀ := (Nat.lt_pow_succ_log_self one_lt_two N_K).le
  have hk₀_n₀ : n₀ ≤ 2 ^ k₀ := hN_K.trans hk₀_N
  set ε₀ : ℝ := δ₀ / (4 * q); have hε₀ : 0 < ε₀ := by positivity
  set C₁ : ℝ := (2 * (q / (q - 1))) ^ q * C_K
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (Real.rpow_nonneg (by positivity) q) hC_K_nn
  set C₂ : ℝ := (C₁ + 1) ^ (1 / q); have hC₂_pos : 0 < C₂ := Real.rpow_pos_of_pos (by linarith) _
  have hMeas_osc : ∀ k ≥ k₀, Measurable (dyadicDiskOsc M z₀ r k) := fun k hk ↦ by
    change Measurable (fun ω ↦ dyadicDiskOsc M z₀ r k ω)
    simp_rw [dyadicDiskOsc_def]
    exact measurable_sup_closedBall_max_sub hr (hsub1.trans hsub2)
      (hk₀_n₀.trans (Nat.pow_le_pow_right (by norm_num) hk))
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)) hHol hMeas
  have hLq_osc : ∀ k ≥ k₀, Integrable (fun ω ↦ dyadicDiskOsc M z₀ r k ω ^ q) P ∧
      ∫ ω, dyadicDiskOsc M z₀ r k ω ^ q ∂P ≤ C₁ * ((2 ^ k : ℕ) : ℝ) ^ (α₀ * q - δ₀ / 2) :=
    fun k hk ↦ by
      have h2k_N : N_K ≤ 2 ^ k := hk₀_N.trans (Nat.pow_le_pow_right (by norm_num) hk)
      have h2k_n₀ : n₀ ≤ 2 ^ k := hN_K.trans h2k_N
      have hle_2k1 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
      have hcm_eq : ∀ θ : ℝ, circleMap z₀ (2 * r) θ =
          z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ) := fun θ ↦ by simp [circleMap, mul_comm]
      have hcm_mem : ∀ θ : ℝ, z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ) ∈
          Metric.closedBall z₀ (2 * r) := fun θ ↦ by
        rw [← hcm_eq θ, Metric.mem_closedBall, dist_eq_norm, circleMap_sub_center,
          norm_circleMap_zero, abs_of_pos (mul_pos two_pos hr)]
      have hprof_bdd : ∀ θ : ℝ,
          ∫ ω, ‖M (2 ^ (k + 1)) ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) -
            M (2 ^ k) ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ q ∂P ≤
            C_K * ((2 ^ k : ℕ) : ℝ) ^ (α₀ * q - δ₀ / 2) := fun θ ↦ by
        have h1 : ∫ ω, ‖M (2 ^ (k + 1)) ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) -
            M (2 ^ k) ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ q ∂P ≤
            C_K * ((2 ^ k : ℕ) : ℝ) ^ (α (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) * q -
              δ (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ))) := by
          rw [show 2 ^ (k + 1) = 2 * 2 ^ k by ring]; exact hDy_B (2 ^ k) h2k_N _ (hcm_mem θ)
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast Nat.one_le_two_pow) (h_exp_le _ (hcm_mem θ))) hC_K_nn)
      have hInt_prof : IntervalIntegrable (fun θ : ℝ ↦
          ∫ ω, ‖M (2 ^ (k + 1)) ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) -
            M (2 ^ k) ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ q ∂P)
          volume 0 (2 * Real.pi) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
        let F : ℝ → Ω → ℝ := fun θ ω ↦
          ‖M (2 ^ (k + 1)) ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) -
            M (2 ^ k) ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ q
        have hF_joint : Measurable (Function.uncurry F) :=
          measurable_uncurry_of_continuous_of_measurable (fun ω ↦ by
            have hc : Continuous
                (fun θ : ℝ ↦ z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) := by
              simpa only [← hcm_eq] using continuous_circleMap z₀ (2 * r)
            exact (continuous_norm.comp
              ((((hHol (2 ^ (k + 1)) (h2k_n₀.trans hle_2k1) ω).continuousOn).sub
                ((hHol (2 ^ k) h2k_n₀ ω).continuousOn)).comp_continuous hc
                fun θ ↦ hsub2 (hcm_mem θ))).rpow_const fun _ ↦ Or.inr hq0.le) fun θ ↦
            ((((hMeas _ (hsub2 (hcm_mem θ)) (2 ^ (k + 1)) (h2k_n₀.trans hle_2k1)).mono
              (𝒢.le _)).sub ((hMeas _ (hsub2 (hcm_mem θ)) (2 ^ k) h2k_n₀).mono
              (𝒢.le _))).norm.measurable).pow_const q
        have hvol_ne : volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) ≠ ∞ := by
          rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_ne_top
        refine Integrable.mono' (integrableOn_const
          (C := C_K * ((2 ^ k : ℕ) : ℝ) ^ (α₀ * q - δ₀ / 2)) hvol_ne)
          (hF_joint.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
          (Eventually.of_forall fun θ ↦ by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
            exact hprof_bdd θ)
      have hint := integrable_sup_closedBall_max_sub_rpow hr hsub2 hq hHol hMeas hLp hMart
        h2k_n₀ hle_2k1 hInt_prof
      have hcd := integral_sup_closedBall_max_sub_rpow_le hr hsub2 hq hHol hMeas hLp hMart
        h2k_n₀ hle_2k1 hInt_prof
      have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (∫ ω, ‖M (2 ^ (k + 1)) ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) -
            M (2 ^ k) ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ q ∂P) ≤
          2 * Real.pi * (C_K * ((2 ^ k : ℕ) : ℝ) ^ (α₀ * q - δ₀ / 2)) := by
        simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
          intervalIntegral.integral_mono_on Real.two_pi_pos.le hInt_prof intervalIntegrable_const
            fun θ _ ↦ hprof_bdd θ
      simp_rw [dyadicDiskOsc_def]
      refine ⟨hint, hcd.trans ?_⟩
      calc (2 * (q / (q - 1))) ^ q * ((2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ω,
              ‖M (2 ^ (k + 1)) ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ)) -
                M (2 ^ k) ω (z₀ + (2 * r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ q ∂P)
          ≤ (2 * (q / (q - 1))) ^ q * ((2 * Real.pi)⁻¹ *
              (2 * Real.pi * (C_K * ((2 ^ k : ℕ) : ℝ) ^ (α₀ * q - δ₀ / 2)))) := by gcongr
        _ = C₁ * ((2 ^ k : ℕ) : ℝ) ^ (α₀ * q - δ₀ / 2) := by
            dsimp [C₁]; field_simp [Real.two_pi_pos.ne']
  have hInt_L1 : ∀ k ≥ k₀, Integrable (dyadicDiskOsc M z₀ r k) P ∧
      ∫ ω, dyadicDiskOsc M z₀ r k ω ∂P ≤ C₂ * ((2 ^ k : ℕ) : ℝ) ^ (α₀ - 2 * ε₀) := fun k hk ↦ by
    obtain ⟨hint_q, hle_q⟩ := hLq_osc k hk
    have hnn := dyadicDiskOsc_nonneg M z₀ r k
    have hlp_osc : MemLp (dyadicDiskOsc M z₀ r k) (ENNReal.ofReal q) P := by
      rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hq0),
        eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hq0).ne'
          ENNReal.ofReal_ne_top (hMeas_osc k hk).aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
      have hfin := hint_q.2; rw [hasFiniteIntegral_iff_eNorm] at hfin
      refine hfin.trans_eq' (lintegral_congr fun ω ↦ ?_)
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (hnn ω) q),
        ← ENNReal.ofReal_rpow_of_nonneg (hnn ω) hq0.le, ← Real.eNorm_of_nonneg (hnn ω)]
    have hint_1 := hlp_osc.integrable (by rw [ENNReal.one_le_ofReal]; exact hq.le)
    have hjensen := (convexOn_rpow hq.le).map_average_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le) isClosed_Ici
      (Eventually.of_forall fun ω ↦ mem_Ici.mpr (hnn ω)) hint_1 hint_q
    simp only [average_eq, probReal_univ, inv_one, one_smul] at hjensen
    have hpos_pow : 0 < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hbd_q : (∫ ω, dyadicDiskOsc M z₀ r k ω ∂P) ^ q ≤
        (C₁ + 1) * ((2 ^ k : ℕ) : ℝ) ^ (α₀ * q - δ₀ / 2) :=
      hjensen.trans (hle_q.trans (mul_le_mul_of_nonneg_right (by linarith : C₁ ≤ C₁ + 1)
        (by positivity)))
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg hnn) q) hbd_q
      (by positivity : 0 ≤ 1 / q)
    rw [← Real.rpow_mul (integral_nonneg hnn), mul_one_div_cancel hq0.ne', Real.rpow_one,
      Real.mul_rpow (by linarith : 0 ≤ C₁ + 1) (by positivity), ← Real.rpow_mul hpos_pow.le,
      show (α₀ * q - δ₀ / 2) * (1 / q) = α₀ - 2 * ε₀ by
        dsimp [ε₀]; field_simp [hq0.ne']; ring]
      at hrpow
    exact ⟨hint_1, hrpow⟩
  have hBC : ∀ᵐ ω ∂P, ∃ k₁ ≥ k₀, ∀ k ≥ k₁,
      dyadicDiskOsc M z₀ r k ω ≤ ((2 ^ k : ℕ) : ℝ) ^ (α₀ - ε₀) := by
    let E : ℕ → Set Ω := fun k ↦
      if k ≥ k₀ then {ω | ((2 ^ k : ℕ) : ℝ) ^ (α₀ - ε₀) < dyadicDiskOsc M z₀ r k ω} else ∅
    have hE_le : ∀ k : ℕ, P (E k) ≤ ENNReal.ofReal (C₂ * ((2 : ℝ) ^ (-ε₀)) ^ k) := fun k ↦ by
      dsimp [E]; split_ifs with hk
      · obtain ⟨hint_1, hle_1⟩ := hInt_L1 k hk
        set a : ℝ := ((2 ^ k : ℕ) : ℝ) ^ (α₀ - ε₀)
        have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
        have hsub_ge : {ω | a < dyadicDiskOsc M z₀ r k ω} ⊆
            {ω | ENNReal.ofReal a ≤ ENNReal.ofReal (dyadicDiskOsc M z₀ r k ω)} :=
          fun _ hω ↦ ENNReal.ofReal_le_ofReal (le_of_lt hω)
        have hmarkov : ENNReal.ofReal a * P {ω | a < dyadicDiskOsc M z₀ r k ω} ≤
            ENNReal.ofReal (C₂ * ((2 ^ k : ℕ) : ℝ) ^ (α₀ - 2 * ε₀)) :=
          (mul_le_mul_right (measure_mono hsub_ge) _ |>.trans (mul_meas_ge_le_lintegral₀
              (ENNReal.measurable_ofReal.comp (hMeas_osc k hk)).aemeasurable (ENNReal.ofReal a)))
            |>.trans ((ofReal_integral_eq_lintegral_ofReal hint_1
              (Eventually.of_forall (dyadicDiskOsc_nonneg M z₀ r k))).symm ▸
                ENNReal.ofReal_le_ofReal hle_1)
        have hprod_eq : C₂ * ((2 ^ k : ℕ) : ℝ) ^ (α₀ - 2 * ε₀) =
            a * (C₂ * ((2 : ℝ) ^ (-ε₀)) ^ k) := by
          have h2k_eq : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) := by simp
          dsimp [a]; rw [h2k_eq, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-ε₀)) k, ← Real.rpow_mul zero_le_two]
          calc C₂ * (2 : ℝ) ^ ((k : ℝ) * (α₀ - 2 * ε₀))
              = C₂ * (2 : ℝ) ^ ((k : ℝ) * (α₀ - ε₀) + -ε₀ * (k : ℝ)) := by congr 2; ring
            _ = (2 : ℝ) ^ ((k : ℝ) * (α₀ - ε₀)) * (C₂ * (2 : ℝ) ^ (-ε₀ * (k : ℝ))) := by
                rw [Real.rpow_add two_pos]; ring
        rw [hprod_eq, ENNReal.ofReal_mul ha_pos.le] at hmarkov
        exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ha_pos).ne'
          ENNReal.ofReal_ne_top).mp hmarkov
      · simp
    have hsum_real : Summable (fun k : ℕ ↦ C₂ * ((2 : ℝ) ^ (-ε₀)) ^ k) :=
      (summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hε₀))).mul_left C₂
    have htsum_lt : (∑' k : ℕ, P (E k)) ≠ ∞ :=
      ((tsum_le_tsum hE_le).trans_lt hsum_real.tsum_ofReal_lt_top).ne
    filter_upwards [ae_eventually_notMem htsum_lt] with ω hω
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp hω
    refine ⟨max k₁ k₀, le_max_right _ _, fun k hk ↦ ?_⟩
    have hnot := hk₁ k ((le_max_left _ _).trans hk)
    have hk_k₀ : k₀ ≤ k := (le_max_right _ _).trans hk
    simpa only [E, hk_k₀, ↓reduceIte, Set.mem_ofPred_eq, not_lt] using hnot
  exact ⟨r, α₀, ε₀, C₂, k₀, hr, hsub2, ⟨z_min, hz_min_mem, rfl⟩, fun z hz ↦ hz_min hz,
    hε₀, hk₀_n₀, hC₂_pos, hMeas_osc, fun k hk ↦ (hInt_L1 k hk).1,
    fun k hk ↦ (hInt_L1 k hk).2, hBC⟩

private lemma geom_sum_Icc_rpow_le {k₀ K : ℕ} {β : ℝ} (hβ : 0 < β) :
    ∑ k ∈ Finset.Icc k₀ K, ((2 ^ k : ℕ) : ℝ) ^ β ≤
      ((2 : ℝ) ^ β / ((2 : ℝ) ^ β - 1)) * ((2 ^ K : ℕ) : ℝ) ^ β := by
  set ρ : ℝ := (2 : ℝ) ^ β; have hρ1 : 1 < ρ := Real.one_lt_rpow one_lt_two hβ
  have hterm : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) ^ β = ρ ^ k := fun k ↦ by
    rw [Nat.cast_pow, Nat.cast_two, ← Real.rpow_natCast 2 k, ← Real.rpow_mul zero_le_two,
      mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
  simp_rw [hterm]
  calc ∑ k ∈ Finset.Icc k₀ K, ρ ^ k
      ≤ ∑ k ∈ Finset.range (K + 1), ρ ^ k := Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
          fun _ _ _ ↦ by positivity
    _ = (ρ ^ (K + 1) - 1) / (ρ - 1) := geom_sum_eq hρ1.ne' (K + 1)
    _ ≤ (ρ * ρ ^ K) / (ρ - 1) := by
        rw [pow_succ']; exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hρ1).le
    _ = (ρ / (ρ - 1)) * ρ ^ K := by ring

/-- Monotonicity of $n \mapsto \mathbb{E}[\|M_n - M_{n_0}\|]$ for a discrete-time complex
martingale $(M_k)_{k \ge n_0}$. -/
theorem integral_martingale_sub_mono {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {M : ℕ → Ω → ℂ}
    {n₀ n m : ℕ} (hn₀ : n₀ ≤ n) (hnm : n ≤ m)
    (hMeas : ∀ k ≥ n₀, StronglyMeasurable[𝒢 k] (M k))
    (hInt : ∀ k ≥ n₀, Integrable (M k) P)
    (hMart : ∀ k ≥ n₀, P[M (k + 1) | 𝒢 k] =ᵐ[P] M k) :
    ∫ ω, ‖M n ω - M n₀ ω‖ ∂P ≤ ∫ ω, ‖M m ω - M n₀ ω‖ ∂P := by
  have hce : P[fun ω ↦ M m ω - M n₀ ω | 𝒢 n] =ᵐ[P] fun ω ↦ M n ω - M n₀ ω := by
    induction m, hnm using Nat.le_induction with
    | base =>
      exact (condExp_of_stronglyMeasurable (𝒢.le n)
        ((hMeas n hn₀).sub ((hMeas n₀ le_rfl).mono (𝒢.mono hn₀)))
        ((hInt n hn₀).sub (hInt n₀ le_rfl))).eventuallyEq
    | succ k hnk ih =>
      have hk0 : n₀ ≤ k := hn₀.trans hnk
      have h1 : P[fun ω ↦ M (k + 1) ω - M n₀ ω | 𝒢 k] =ᵐ[P] fun ω ↦ M k ω - M n₀ ω := by
        filter_upwards [condExp_sub (hInt (k + 1) (by omega)) (hInt n₀ le_rfl) (𝒢 k),
          hMart k hk0, (condExp_of_stronglyMeasurable (𝒢.le k) ((hMeas n₀ le_rfl).mono
            (𝒢.mono hk0)) (hInt n₀ le_rfl)).eventuallyEq] with ω hs hm hn0
        change P[M (k + 1) - M n₀ | 𝒢 k] ω = M k ω - M n₀ ω
        rw [hs, Pi.sub_apply, hm, hn0]
      exact ((𝒢.condExp_condExp (μ := P) (fun ω ↦ M (k + 1) ω - M n₀ ω) hnk).symm).trans
        ((condExp_congr_ae h1).trans ih)
  have hjensen : (fun ω ↦ ‖M n ω - M n₀ ω‖) ≤ᵐ[P] P[fun ω ↦ ‖M m ω - M n₀ ω‖ | 𝒢 n] := by
    filter_upwards [hce.symm, norm_condExp_le (μ := P) (m := 𝒢 n) (fun ω ↦ M m ω - M n₀ ω)]
      with ω heq hle
    simpa [heq] using hle
  exact (integral_mono_ae ((hInt n hn₀).sub (hInt n₀ le_rfl)).norm integrable_condExp
    hjensen).trans_eq (integral_condExp (𝒢.le n))

/-- Uniform compact $L^1(\mathbb{P})$ bound on $\mathbb{E}[\|M_n(z) - M_{n_0}(z)\|]$ from a
global dyadic $L^q$ increment bound holding for all $n \ge n_0$. -/
theorem l1_bdd_of_dyadic_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {𝒪 : Set ℂ}
    {M : ℕ → Ω → ℂ → ℂ} {n₀ : ℕ} {q : ℝ} {α δ : ℂ → ℝ} (hn₀ : 1 ≤ n₀)
    (hMeas : ∀ z ∈ 𝒪, ∀ n ≥ n₀, StronglyMeasurable[𝒢 n] (fun ω ↦ M n ω z))
    (hLp : ∀ z ∈ 𝒪, ∀ n ≥ n₀, MemLp (fun ω ↦ M n ω z) (ENNReal.ofReal q) P)
    (hMart : ∀ z ∈ 𝒪, ∀ n ≥ n₀, P[fun ω ↦ M (n + 1) ω z | 𝒢 n] =ᵐ[P] fun ω ↦ M n ω z)
    (hq : 1 < q) (hα : ContinuousOn α 𝒪) (hδ : ContinuousOn δ 𝒪)
    (hDyadic : ∀ K ⊆ 𝒪, IsCompact K → ∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
      ∫ ω, ‖M (2 * n) ω z - M n ω z‖ ^ q ∂P ≤ C * (n : ℝ) ^ (α z * q - δ z)) :
    ∀ K ⊆ 𝒪, IsCompact K → ∀ n ≥ n₀, ∃ B ≥ 0, ∀ z ∈ K,
      ∫ ω, ‖M n ω z - M n₀ ω z‖ ∂P ≤ B := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  intro K hK_sub hK n hn
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨C, _, hDy⟩ := hDyadic K hK_sub hK
  set J : ℕ := Nat.log 2 n + 1
  have hn_le : n ≤ n₀ * 2 ^ J :=
    (Nat.lt_pow_succ_log_self one_lt_two n).le.trans (Nat.le_mul_of_pos_left _ hn₀)
  have hstep_bdd : ∀ j : ℕ, ∃ B_j ≥ 0, ∀ z ∈ K,
      ∫ ω, ‖M (n₀ * 2 ^ (j + 1)) ω z - M (n₀ * 2 ^ j) ω z‖ ∂P ≤ B_j := fun j ↦ by
    set m : ℕ := n₀ * 2 ^ j
    have hm_ge : n₀ ≤ m := Nat.le_mul_of_pos_right n₀ (by positivity)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (hn₀.trans hm_ge)
    obtain ⟨z_max, _, hmax⟩ := hK.exists_isMaxOn hK_ne
      (continuousOn_const.mul (continuousOn_const.rpow
        (((hα.mono hK_sub).mul continuousOn_const).sub (hδ.mono hK_sub))
        fun _ _ ↦ Or.inl hm_pos.ne') :
        ContinuousOn (fun z ↦ (C + 1) * (m : ℝ) ^ (α z * q - δ z)) K)
    set B_q : ℝ := (C + 1) * (m : ℝ) ^ (α z_max * q - δ z_max)
    refine ⟨B_q ^ (1 / q), Real.rpow_nonneg (by positivity) _, fun z hz ↦ ?_⟩
    rw [show n₀ * 2 ^ (j + 1) = 2 * m by dsimp [m]; ring]
    have hlp_d := (hLp z (hK_sub hz) (2 * m) (by omega)).sub (hLp z (hK_sub hz) m hm_ge)
    have hint_1 := (hlp_d.integrable (by rw [ENNReal.one_le_ofReal]; exact hq.le)).norm
    have hint_q : Integrable (fun ω ↦ ‖M (2 * m) ω z - M m ω z‖ ^ q) P := by
      refine ⟨(hlp_d.aestronglyMeasurable.norm.aemeasurable.pow_const q).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top hlp_d.aestronglyMeasurable).mp hlp_d.eLpNorm_lt_top
      rw [ENNReal.toReal_ofReal hq0.le] at hlt
      refine hlt.trans_eq' (lintegral_congr fun ω ↦ ?_)
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm]; rfl
    have hjensen := (convexOn_rpow hq.le).map_average_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le) isClosed_Ici
      (Eventually.of_forall fun _ ↦ mem_Ici.mpr (norm_nonneg _)) hint_1 hint_q
    simp only [average_eq, probReal_univ, inv_one, one_smul] at hjensen
    have hle_Bq : (∫ ω, ‖M (2 * m) ω z - M m ω z‖ ∂P) ^ q ≤ B_q :=
      hjensen.trans ((hDy m hm_ge z hz).trans
        ((mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hm_pos.le _)).trans (hmax hz)))
    have hrpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) q) hle_Bq
      (by positivity : 0 ≤ 1 / q)
    rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ norm_nonneg _), mul_one_div_cancel hq0.ne',
      Real.rpow_one] at hrpow
  choose B_j hBj_nn hBj using hstep_bdd
  refine ⟨∑ j ∈ Finset.range J, B_j j, Finset.sum_nonneg fun j _ ↦ hBj_nn j, fun z hz ↦ ?_⟩
  refine (integral_martingale_sub_mono (M := fun k ω ↦ M k ω z) hn hn_le (hMeas z (hK_sub hz))
    (fun k hk ↦ (hLp z (hK_sub hz) k hk).integrable (by rw [ENNReal.one_le_ofReal]; exact hq.le))
    (hMart z (hK_sub hz))).trans ?_
  have htel : ∀ L : ℕ, ∫ ω, ‖M (n₀ * 2 ^ L) ω z - M n₀ ω z‖ ∂P ≤ ∑ j ∈ Finset.range L, B_j j := by
    intro L; induction L with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ]
      have ha : Integrable (fun ω ↦ ‖M (n₀ * 2 ^ l) ω z - M n₀ ω z‖) P :=
        (((hLp z (hK_sub hz) (n₀ * 2 ^ l) (Nat.le_mul_of_pos_right n₀ (by positivity))).sub
          (hLp z (hK_sub hz) n₀ le_rfl)).integrable
          (by rw [ENNReal.one_le_ofReal]; exact hq.le)).norm
      have hb : Integrable (fun ω ↦ ‖M (n₀ * 2 ^ (l + 1)) ω z - M (n₀ * 2 ^ l) ω z‖) P :=
        (((hLp z (hK_sub hz) (n₀ * 2 ^ (l + 1)) (Nat.le_mul_of_pos_right n₀ (by positivity))).sub
          (hLp z (hK_sub hz) (n₀ * 2 ^ l)
            (Nat.le_mul_of_pos_right n₀ (by positivity)))).integrable
          (by rw [ENNReal.one_le_ofReal]; exact hq.le)).norm
      have hc : Integrable (fun ω ↦ ‖M (n₀ * 2 ^ (l + 1)) ω z - M n₀ ω z‖) P :=
        (((hLp z (hK_sub hz) (n₀ * 2 ^ (l + 1)) (Nat.le_mul_of_pos_right n₀ (by positivity))).sub
          (hLp z (hK_sub hz) n₀ le_rfl)).integrable
          (by rw [ENNReal.one_le_ofReal]; exact hq.le)).norm
      have htri := (integral_mono hc (ha.add hb) fun ω ↦ by
        simpa [Pi.add_apply, sub_add_sub_cancel'] using
          norm_add_le (M (n₀ * 2 ^ l) ω z - M n₀ ω z)
            (M (n₀ * 2 ^ (l + 1)) ω z - M (n₀ * 2 ^ l) ω z)).trans_eq (integral_add ha hb)
      exact htri.trans (add_le_add ih (hBj l z hz))
  exact htel J

end DyadicOscillation

/-! ### 2. Part (i): polynomial growth when $\alpha > 0$ -/

section PolynomialGrowth

/-- Biggins–Sénizergues polynomial growth theorem (Part (i), $\alpha > 0$) for holomorphic
martingales $(M_n)_{n \ge n_0}$: for every compact $K \subseteq \mathcal{O}$ there exists
$\varepsilon > 0$ such that $n^{\varepsilon - \alpha(z)} \|M_n(z) - M_{n_0}(z)\|$ is uniformly
bounded in $n \ge n_0$ and $z \in K$ almost surely, and the corresponding $L^1(\mathbb{P})$
expectations satisfy the same uniform polynomial bound for all sufficiently large $n \ge N$. -/
theorem holomorphic_martingale_growth_of_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {𝒪 : Set ℂ}
    {M : ℕ → Ω → ℂ → ℂ} {n₀ : ℕ} {q : ℝ} {α δ : ℂ → ℝ} (hn₀ : 1 ≤ n₀) (h𝒪 : IsOpen 𝒪)
    (hHol : ∀ n ≥ n₀, ∀ ω, DifferentiableOn ℂ (M n ω) 𝒪)
    (hMeas : ∀ z ∈ 𝒪, ∀ n ≥ n₀, StronglyMeasurable[𝒢 n] (fun ω ↦ M n ω z))
    (hLp : ∀ z ∈ 𝒪, ∀ n ≥ n₀, MemLp (fun ω ↦ M n ω z) (ENNReal.ofReal q) P)
    (hMart : ∀ z ∈ 𝒪, ∀ n ≥ n₀, P[fun ω ↦ M (n + 1) ω z | 𝒢 n] =ᵐ[P] fun ω ↦ M n ω z)
    (hq : 1 < q) (hα : ContinuousOn α 𝒪) (hδ : ContinuousOn δ 𝒪)
    (hδ_pos : ∀ z ∈ 𝒪, 0 < δ z)
    (hDyadic : ∀ K ⊆ 𝒪, IsCompact K → ∃ C ≥ 0, ∃ N ≥ n₀, ∀ n ≥ N, ∀ z ∈ K,
      ∫ ω, ‖M (2 * n) ω z - M n ω z‖ ^ q ∂P ≤ C * (n : ℝ) ^ (α z * q - δ z))
    (hα_pos : ∀ z ∈ 𝒪, 0 < α z) {K : Set ℂ} (hK_sub : K ⊆ 𝒪) (hK : IsCompact K) :
    ∃ ε > 0,
      (∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
        (n : ℝ) ^ (ε - α z) * ‖M n ω z - M n₀ ω z‖ ≤ C) ∧
      (∃ N ≥ n₀, ∃ C ≥ 0, ∀ n ≥ N, ∀ z ∈ K,
        (n : ℝ) ^ (ε - α z) * (∫ ω, ‖M n ω z - M N ω z‖ ∂P) ≤ C) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, one_pos, Eventually.of_forall fun _ ↦ ⟨0, le_rfl, by simp⟩,
      n₀, le_rfl, 0, le_rfl, by simp⟩
  choose r α₀ ε₀ C₂ k₀ h_ctrl using fun x : K ↦
    exists_dyadicDiskOsc_local_control h𝒪 hHol hMeas hLp hMart hq hα hδ hδ_pos hDyadic
      (hK_sub x.property)
  obtain ⟨F, hF_cover⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.val (r x))
    (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (h_ctrl ⟨z, hz⟩).1⟩)
  have hF_ne : F.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rcases hK_ne with ⟨z, hz⟩; simpa [h] using hF_cover hz
  have hα₀_pos : ∀ x : K, 0 < α₀ x := fun x ↦ by
    obtain ⟨hr_x, hsub2_x, ⟨z_min, hz_min, h_eq⟩, _⟩ := h_ctrl x
    rw [← h_eq]
    exact hα_pos z_min (hsub2_x (Metric.closedBall_subset_closedBall (by linarith) hz_min))
  let ε_disk : K → ℝ := fun x ↦ min (ε₀ x / 2) (α₀ x / 2)
  set ε : ℝ := F.inf' hF_ne ε_disk
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff _).mpr fun x _ ↦
    lt_min (half_pos (h_ctrl x).2.2.2.2.1) (half_pos (hα₀_pos x))
  have h_ae_disk : ∀ x ∈ F, ∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ Metric.closedBall x.val (r x),
      (n : ℝ) ^ (ε - α z) * ‖M n ω z - M n₀ ω z‖ ≤ C := fun x hxF ↦ by
    obtain ⟨hr_x, hsub2_x, _, hα₀_le_x, hε₀_x, hk₀_n₀_x, _, _, _, _, hBC_x⟩ := h_ctrl x
    filter_upwards [hBC_x] with ω ⟨k₁, hk₁_k₀, hk₁⟩
    have hε_le : ε ≤ ε_disk x := Finset.inf'_le ε_disk hxF
    set β : ℝ := α₀ x - ε
    have hβ_pos : 0 < β := by
      dsimp [β, ε_disk] at *; linarith [min_le_right (ε₀ x / 2) (α₀ x / 2)]
    have hexp_le : α₀ x - ε₀ x ≤ β := by
      dsimp [β, ε_disk] at *; linarith [min_le_left (ε₀ x / 2) (α₀ x / 2)]
    set D : Set ℂ := Metric.closedBall x.val (r x)
    have hD_sub : D ⊆ 𝒪 := (Metric.closedBall_subset_closedBall (by linarith)).trans hsub2_x
    have h_bdd_m : ∀ m ≥ n₀, ∃ B ≥ 0, ∀ z ∈ D, (m : ℝ) ^ (ε - α z) * ‖M m ω z - M n₀ ω z‖ ≤ B :=
      fun m hm ↦ by
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (hn₀.trans hm)
        obtain ⟨_, _, hmax⟩ := (isCompact_closedBall x.val (r x)).exists_isMaxOn
          (Metric.nonempty_closedBall.mpr hr_x.le)
          (((continuousOn_const.rpow (continuousOn_const.sub (hα.mono hD_sub))
            fun _ _ ↦ Or.inl hm_pos.ne')).mul
            (((hHol m hm ω).continuousOn.sub (hHol n₀ le_rfl ω).continuousOn).mono hD_sub).norm)
        exact ⟨_, mul_nonneg (by positivity) (norm_nonneg _), fun z hz ↦ hmax hz⟩
    choose B_m hBm_nn hBm_le using fun m : Finset.Ico n₀ (2 ^ k₁) ↦
      h_bdd_m m.val (Finset.mem_Ico.mp m.property).1
    have h2k₁_n₀ : n₀ ≤ 2 ^ k₁ := hk₀_n₀_x.trans (Nat.pow_le_pow_right (by norm_num) hk₁_k₀)
    obtain ⟨z_off, _, hoff⟩ := (isCompact_closedBall x.val (r x)).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr hr_x.le)
      (((hHol (2 ^ k₁) h2k₁_n₀ ω).continuousOn.sub (hHol n₀ le_rfl ω).continuousOn).mono
        hD_sub).norm
    set B_off : ℝ := ‖M (2 ^ k₁) ω z_off - M n₀ ω z_off‖
    set G_β : ℝ := (2 : ℝ) ^ β / ((2 : ℝ) ^ β - 1)
    have hG_nn : 0 ≤ G_β := div_nonneg (by positivity)
      (sub_pos.mpr (Real.one_lt_rpow one_lt_two hβ_pos)).le
    refine ⟨B_off + G_β + ∑ m : Finset.Ico n₀ (2 ^ k₁), B_m m,
      add_nonneg (add_nonneg (norm_nonneg _) hG_nn) (Finset.sum_nonneg fun m _ ↦ hBm_nn m),
      fun n hn z hz ↦ ?_⟩
    rcases lt_or_ge n (2 ^ k₁) with hn_lt | hn_ge
    · let nm : Finset.Ico n₀ (2 ^ k₁) := ⟨n, Finset.mem_Ico.mpr ⟨hn, hn_lt⟩⟩
      have h1 := hBm_le nm z hz
      have h2 := Finset.single_le_sum (fun m _ ↦ hBm_nn m) (Finset.mem_univ nm)
      have h3 : 0 ≤ B_off := norm_nonneg _
      linarith
    · have hn_pos : 1 ≤ n := hn₀.trans hn; have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
      have htel := telescope_dyadic_le hn_ge hn_pos
        (fun j hj ↦ ((hHol j (h2k₁_n₀.trans hj) ω).continuousOn).mono hD_sub) hz
      have hsum_osc : ∑ k ∈ Finset.Icc k₁ (Nat.log 2 n), dyadicDiskOsc M x.val (r x) k ω ≤
          G_β * (n : ℝ) ^ β := by
        calc ∑ k ∈ Finset.Icc k₁ (Nat.log 2 n), dyadicDiskOsc M x.val (r x) k ω
            ≤ ∑ k ∈ Finset.Icc k₁ (Nat.log 2 n), ((2 ^ k : ℕ) : ℝ) ^ (α₀ x - ε₀ x) :=
              Finset.sum_le_sum fun k hk ↦ hk₁ k (Finset.mem_Icc.mp hk).1
          _ ≤ ∑ k ∈ Finset.Icc k₁ (Nat.log 2 n), ((2 ^ k : ℕ) : ℝ) ^ β :=
              Finset.sum_le_sum fun _ _ ↦ Real.rpow_le_rpow_of_exponent_le
                (by exact_mod_cast Nat.one_le_two_pow) hexp_le
          _ ≤ G_β * ((2 ^ Nat.log 2 n : ℕ) : ℝ) ^ β := geom_sum_Icc_rpow_le hβ_pos
          _ ≤ G_β * (n : ℝ) ^ β := by
              gcongr; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have htri : ‖M n ω z - M n₀ ω z‖ ≤ B_off + G_β * (n : ℝ) ^ β := by
        have h1 : ‖M n ω z - M n₀ ω z‖ ≤
            ‖M (2 ^ k₁) ω z - M n₀ ω z‖ + ‖M n ω z - M (2 ^ k₁) ω z‖ := by
          simpa [sub_add_sub_cancel'] using
            norm_add_le (M (2 ^ k₁) ω z - M n₀ ω z) (M n ω z - M (2 ^ k₁) ω z)
        exact h1.trans (add_le_add (hoff hz) (htel.trans hsum_osc))
      have hα_ge : α₀ x ≤ α z := hα₀_le_x z hz
      have hfac1 : (n : ℝ) ^ (ε - α z) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn1 (by dsimp [β] at hβ_pos; linarith)
      have hfac2 : (n : ℝ) ^ (ε - α z) * (n : ℝ) ^ β ≤ 1 := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
        exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by dsimp [β]; linarith)
      have hprod := mul_le_mul_of_nonneg_left htri
        (Real.rpow_nonneg (Nat.cast_nonneg n) (ε - α z))
      rw [mul_add, ← mul_assoc, mul_comm ((n : ℝ) ^ (ε - α z)) G_β, mul_assoc] at hprod
      have hc1 := mul_le_of_le_one_left (norm_nonneg (M (2 ^ k₁) ω z_off - M n₀ ω z_off)) hfac1
      have hc2 := mul_le_of_le_one_right hG_nn hfac2
      have hsnn : 0 ≤ ∑ m : Finset.Ico n₀ (2 ^ k₁), B_m m :=
        Finset.sum_nonneg fun m _ ↦ hBm_nn m
      linarith
  have h_ae_K : ∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
      (n : ℝ) ^ (ε - α z) * ‖M n ω z - M n₀ ω z‖ ≤ C := by
    filter_upwards [(Filter.eventually_all_finset F).mpr h_ae_disk] with ω hω
    choose C_x hCx_nn hCx using fun x : F ↦ hω x.val x.property
    refine ⟨∑ x : F, C_x x, Finset.sum_nonneg fun x _ ↦ hCx_nn x, fun n hn z hz ↦ ?_⟩
    obtain ⟨x, hxF, hzx⟩ := mem_iUnion₂.mp (hF_cover hz)
    let xf : F := ⟨x, hxF⟩
    exact (hCx xf n hn z (Metric.ball_subset_closedBall hzx)).trans
      (Finset.single_le_sum (fun y _ ↦ hCx_nn y) (Finset.mem_univ xf))
  set K₀ := F.sup' hF_ne k₀; set N : ℕ := 2 ^ K₀
  have hN_ge : n₀ ≤ N := by
    obtain ⟨x₀, hx₀⟩ := hF_ne
    exact (h_ctrl x₀).2.2.2.2.2.1.trans
      (Nat.pow_le_pow_right (by norm_num) (Finset.le_sup' k₀ hx₀))
  have h_L1_disk : ∀ x : F, ∃ C ≥ 0, ∀ n ≥ N, ∀ z ∈ Metric.closedBall x.val.val (r x.val),
      (n : ℝ) ^ (ε - α z) * (∫ ω, ‖M n ω z - M N ω z‖ ∂P) ≤ C := fun x ↦ by
    obtain ⟨hr_x, hsub2_x, _, hα₀_le_x, hε₀_x, _, hC₂_x, _, hInt_x, hL1_x, _⟩ := h_ctrl x.val
    have hε_le : ε ≤ ε_disk x.val := Finset.inf'_le ε_disk x.property
    set β : ℝ := α₀ x.val - ε
    have hβ_pos : 0 < β := by
      dsimp [β, ε_disk] at *; linarith [min_le_right (ε₀ x.val / 2) (α₀ x.val / 2)]
    have hexp_le : α₀ x.val - 2 * ε₀ x.val ≤ β := by
      dsimp [β, ε_disk] at *; linarith [min_le_left (ε₀ x.val / 2) (α₀ x.val / 2)]
    set G_β : ℝ := (2 : ℝ) ^ β / ((2 : ℝ) ^ β - 1)
    have hG_nn : 0 ≤ G_β := div_nonneg (by positivity)
      (sub_pos.mpr (Real.one_lt_rpow one_lt_two hβ_pos)).le
    refine ⟨C₂ x.val * G_β, mul_nonneg hC₂_x.le hG_nn, fun n hn z hz ↦ ?_⟩
    have hn_pos : 1 ≤ n := hn₀.trans (hN_ge.trans hn)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
    have hk₀_K₀ : k₀ x.val ≤ K₀ := Finset.le_sup' k₀ x.property
    have hD_sub : Metric.closedBall x.val.val (r x.val) ⊆ 𝒪 :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hsub2_x
    have hint_le : ∫ ω, ‖M n ω z - M N ω z‖ ∂P ≤ (C₂ x.val * G_β) * (n : ℝ) ^ β := by
      have hmono := integral_mono
        ((((hLp z (hD_sub hz) n (hN_ge.trans hn)).sub (hLp z (hD_sub hz) N hN_ge)).integrable
          (by rw [ENNReal.one_le_ofReal]; exact hq.le)).norm)
        (integrable_finsetSum _ fun k hk ↦
          hInt_x k (hk₀_K₀.trans (Finset.mem_Icc.mp hk).1))
        fun ω ↦ telescope_dyadic_le hn hn_pos
          (fun j hj ↦ ((hHol j (hN_ge.trans hj) ω).continuousOn).mono hD_sub) hz
      rw [integral_finsetSum _ fun k hk ↦
        hInt_x k (hk₀_K₀.trans (Finset.mem_Icc.mp hk).1)] at hmono
      refine hmono.trans ?_
      calc ∑ k ∈ Finset.Icc K₀ (Nat.log 2 n), ∫ ω, dyadicDiskOsc M x.val.val (r x.val) k ω ∂P
          ≤ ∑ k ∈ Finset.Icc K₀ (Nat.log 2 n),
              C₂ x.val * ((2 ^ k : ℕ) : ℝ) ^ (α₀ x.val - 2 * ε₀ x.val) :=
            Finset.sum_le_sum fun k hk ↦ hL1_x k (hk₀_K₀.trans (Finset.mem_Icc.mp hk).1)
        _ ≤ ∑ k ∈ Finset.Icc K₀ (Nat.log 2 n), C₂ x.val * ((2 ^ k : ℕ) : ℝ) ^ β :=
            Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_two_pow) hexp_le)
              hC₂_x.le
        _ = C₂ x.val * ∑ k ∈ Finset.Icc K₀ (Nat.log 2 n), ((2 ^ k : ℕ) : ℝ) ^ β :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C₂ x.val * (G_β * ((2 ^ Nat.log 2 n : ℕ) : ℝ) ^ β) :=
            mul_le_mul_of_nonneg_left (geom_sum_Icc_rpow_le hβ_pos) hC₂_x.le
        _ ≤ (C₂ x.val * G_β) * (n : ℝ) ^ β := by
            rw [mul_assoc]; gcongr
            exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hα_ge : α₀ x.val ≤ α z := hα₀_le_x z hz
    have hfac2 : (n : ℝ) ^ (ε - α z) * (n : ℝ) ^ β ≤ 1 := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by dsimp [β]; linarith)
    calc (n : ℝ) ^ (ε - α z) * (∫ ω, ‖M n ω z - M N ω z‖ ∂P)
        ≤ (n : ℝ) ^ (ε - α z) * ((C₂ x.val * G_β) * (n : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = (C₂ x.val * G_β) * ((n : ℝ) ^ (ε - α z) * (n : ℝ) ^ β) := by ring
      _ ≤ C₂ x.val * G_β := mul_le_of_le_one_right (mul_nonneg hC₂_x.le hG_nn) hfac2
  choose C_L hCL_nn hCL using h_L1_disk
  refine ⟨ε, hε_pos, h_ae_K, N, hN_ge, ∑ x : F, C_L x, Finset.sum_nonneg fun x _ ↦ hCL_nn x,
    fun n hn z hz ↦ ?_⟩
  obtain ⟨x, hxF, hzx⟩ := mem_iUnion₂.mp (hF_cover hz)
  let xf : F := ⟨x, hxF⟩
  exact (hCL xf n hn z (Metric.ball_subset_closedBall hzx)).trans
    (Finset.single_le_sum (fun y _ ↦ hCL_nn y) (Finset.mem_univ xf))

/-- Specialization of `ProbabilityTheory.holomorphic_martingale_growth_of_pos` to `n₀ = 1`. -/
theorem holomorphic_martingale_growth_of_pos_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {𝒪 : Set ℂ}
    {M : ℕ → Ω → ℂ → ℂ} {q : ℝ} {α δ : ℂ → ℝ} (h𝒪 : IsOpen 𝒪)
    (hHol : ∀ n ≥ 1, ∀ ω, DifferentiableOn ℂ (M n ω) 𝒪)
    (hMeas : ∀ z ∈ 𝒪, ∀ n ≥ 1, StronglyMeasurable[𝒢 n] (fun ω ↦ M n ω z))
    (hLp : ∀ z ∈ 𝒪, ∀ n ≥ 1, MemLp (fun ω ↦ M n ω z) (ENNReal.ofReal q) P)
    (hMart : ∀ z ∈ 𝒪, ∀ n ≥ 1, P[fun ω ↦ M (n + 1) ω z | 𝒢 n] =ᵐ[P] fun ω ↦ M n ω z)
    (hq : 1 < q) (hα : ContinuousOn α 𝒪) (hδ : ContinuousOn δ 𝒪)
    (hδ_pos : ∀ z ∈ 𝒪, 0 < δ z)
    (hDyadic : ∀ K ⊆ 𝒪, IsCompact K → ∃ C ≥ 0, ∃ N ≥ 1, ∀ n ≥ N, ∀ z ∈ K,
      ∫ ω, ‖M (2 * n) ω z - M n ω z‖ ^ q ∂P ≤ C * (n : ℝ) ^ (α z * q - δ z))
    (hα_pos : ∀ z ∈ 𝒪, 0 < α z) {K : Set ℂ} (hK_sub : K ⊆ 𝒪) (hK : IsCompact K) :
    ∃ ε > 0,
      (∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ n → ∀ z ∈ K,
        (n : ℝ) ^ (ε - α z) * ‖M n ω z - M 1 ω z‖ ≤ C) ∧
      (∃ N ≥ 1, ∃ C ≥ 0, ∀ n : ℕ, N ≤ n → ∀ z ∈ K,
        (n : ℝ) ^ (ε - α z) * (∫ ω, ‖M n ω z - M N ω z‖ ∂P) ≤ C) :=
  holomorphic_martingale_growth_of_pos le_rfl h𝒪 hHol hMeas hLp hMart hq hα hδ hδ_pos
    hDyadic hα_pos hK_sub hK

/-- Biggins–Sénizergues polynomial growth theorem (Part (i), $\alpha > 0$) when the dyadic $L^q$
increment bound holds for all $n \ge n_0$, yielding both the almost-sure and $L^1(\mathbb{P})$
bounds uniformly across all $n \ge n_0$ relative to $M_{n_0}$. -/
theorem holomorphic_martingale_growth_of_pos_of_dyadic_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {𝒪 : Set ℂ}
    {M : ℕ → Ω → ℂ → ℂ} {n₀ : ℕ} {q : ℝ} {α δ : ℂ → ℝ} (hn₀ : 1 ≤ n₀) (h𝒪 : IsOpen 𝒪)
    (hHol : ∀ n ≥ n₀, ∀ ω, DifferentiableOn ℂ (M n ω) 𝒪)
    (hMeas : ∀ z ∈ 𝒪, ∀ n ≥ n₀, StronglyMeasurable[𝒢 n] (fun ω ↦ M n ω z))
    (hLp : ∀ z ∈ 𝒪, ∀ n ≥ n₀, MemLp (fun ω ↦ M n ω z) (ENNReal.ofReal q) P)
    (hMart : ∀ z ∈ 𝒪, ∀ n ≥ n₀, P[fun ω ↦ M (n + 1) ω z | 𝒢 n] =ᵐ[P] fun ω ↦ M n ω z)
    (hq : 1 < q) (hα : ContinuousOn α 𝒪) (hδ : ContinuousOn δ 𝒪)
    (hδ_pos : ∀ z ∈ 𝒪, 0 < δ z)
    (hDyadic : ∀ K ⊆ 𝒪, IsCompact K → ∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
      ∫ ω, ‖M (2 * n) ω z - M n ω z‖ ^ q ∂P ≤ C * (n : ℝ) ^ (α z * q - δ z))
    (hα_pos : ∀ z ∈ 𝒪, 0 < α z) {K : Set ℂ} (hK_sub : K ⊆ 𝒪) (hK : IsCompact K) :
    ∃ ε > 0,
      (∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
        (n : ℝ) ^ (ε - α z) * ‖M n ω z - M n₀ ω z‖ ≤ C) ∧
      (∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
        (n : ℝ) ^ (ε - α z) * (∫ ω, ‖M n ω z - M n₀ ω z‖ ∂P) ≤ C) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, one_pos, Eventually.of_forall fun _ ↦ ⟨0, le_rfl, by simp⟩, 0, le_rfl, by simp⟩
  obtain ⟨ε₁, hε₁, hae, N, hN_ge, C_tail, hC_tail_nn, htail⟩ :=
    holomorphic_martingale_growth_of_pos hn₀ h𝒪 hHol hMeas hLp hMart hq hα hδ hδ_pos
      (fun L hL_sub hL ↦ by obtain ⟨C, hC, h⟩ := hDyadic L hL_sub hL; exact ⟨C, hC, n₀, le_rfl, h⟩)
      hα_pos hK_sub hK
  obtain ⟨z_min, hz_min, hmin⟩ := hK.exists_isMinOn hK_ne (hα.mono hK_sub)
  set ε : ℝ := min ε₁ (α z_min / 2)
  have hε_pos : 0 < ε := lt_min hε₁ (half_pos (hα_pos z_min (hK_sub hz_min)))
  have hε_le : ε ≤ ε₁ := min_le_left _ _
  obtain ⟨B_N, hBN_nn, hBN⟩ :=
    l1_bdd_of_dyadic_ge hn₀ hMeas hLp hMart hq hα hδ hDyadic K hK_sub hK N hN_ge
  refine ⟨ε, hε_pos, hae.mono fun ω ⟨C, hC_nn, hC⟩ ↦ ⟨C, hC_nn, fun n hn z hz ↦ ?_⟩,
    C_tail + B_N, add_nonneg hC_tail_nn hBN_nn, fun n hn z hz ↦ ?_⟩
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hn₀.trans hn)
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (norm_nonneg _)).trans (hC n hn z hz)
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hn₀.trans hn)
    have hα_z : α z_min ≤ α z := hmin hz
    have hε_hi : ε ≤ α z_min / 2 := min_le_right _ _
    have hrpow_le1 : (n : ℝ) ^ (ε - α z) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [hα_pos z_min (hK_sub hz_min)])
    rcases lt_or_ge n N with hn_lt | hn_ge
    · have hmono := integral_martingale_sub_mono (M := fun k ω ↦ M k ω z) hn hn_lt.le
        (hMeas z (hK_sub hz)) (fun k hk ↦ (hLp z (hK_sub hz) k hk).integrable
          (by rw [ENNReal.one_le_ofReal]; exact hq.le)) (hMart z (hK_sub hz))
      have h1 := mul_le_of_le_one_left
        (integral_nonneg (μ := P) fun ω ↦ norm_nonneg (M n ω z - M n₀ ω z)) hrpow_le1
      linarith [hmono.trans (hBN z hz)]
    · have ha : Integrable (fun ω ↦ ‖M n ω z - M N ω z‖) P :=
        (((hLp z (hK_sub hz) n (hN_ge.trans hn_ge)).sub (hLp z (hK_sub hz) N hN_ge)).integrable
          (by rw [ENNReal.one_le_ofReal]; exact hq.le)).norm
      have hb : Integrable (fun ω ↦ ‖M N ω z - M n₀ ω z‖) P :=
        (((hLp z (hK_sub hz) N hN_ge).sub (hLp z (hK_sub hz) n₀ le_rfl)).integrable
          (by rw [ENNReal.one_le_ofReal]; exact hq.le)).norm
      have hc : Integrable (fun ω ↦ ‖M n ω z - M n₀ ω z‖) P :=
        (((hLp z (hK_sub hz) n hn).sub (hLp z (hK_sub hz) n₀ le_rfl)).integrable
          (by rw [ENNReal.one_le_ofReal]; exact hq.le)).norm
      have htri := (integral_mono hc (ha.add hb) fun ω ↦ by
        simpa [Pi.add_apply, sub_add_sub_cancel] using
          norm_add_le (M n ω z - M N ω z) (M N ω z - M n₀ ω z)).trans_eq (integral_add ha hb)
      have hmul := mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (Nat.cast_nonneg n) (ε - α z))
      rw [mul_add] at hmul
      have ht1 := (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : ε - α z ≤ ε₁ - α z))
        (integral_nonneg (μ := P) fun ω ↦ norm_nonneg (M n ω z - M N ω z))).trans
        (htail n hn_ge z hz)
      have ht2 := (mul_le_of_le_one_left
        (integral_nonneg (μ := P) fun ω ↦ norm_nonneg (M N ω z - M n₀ ω z)) hrpow_le1).trans
        (hBN z hz)
      linarith

end PolynomialGrowth

end ProbabilityTheory
