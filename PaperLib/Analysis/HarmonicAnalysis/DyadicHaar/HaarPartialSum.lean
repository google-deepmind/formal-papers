module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.FractionalIntegral

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Uniform Bounds on Haar Fractional Integrals and 1D Haar Partial Sum Approximation

Develops sharp uniform supremum bounds on Riemann–Liouville fractional integrals
$I_{0^+}^\nu h_{j+1, p}$ of one-dimensional dyadic Haar wavelets for $0 < \nu \le 1$ and
$1 < \nu \le 2$ (including positivity for $\nu > 1$ and the refined right-tail bound), together
with 1D Haar partial sums `PaperLib.MeasureTheory.haarPartialSum1D`, their dyadic-average
representation, quantitative $C^1$/Lipschitz coefficient decay $O(2^{-(j+1)})$, uniform
$O(2^{-h})$ approximation, and term-by-term fractional-integral convergence for continuous
functions on $[0, 1]$.

## Main declarations

* `PaperLib.MeasureTheory.abs_riemannLiouvilleIntegral_haar1D_succ_le_of_le_one`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegral_haar1D_succ_nonneg`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegral_haar1D_succ_le_of_ge_right`,
  `PaperLib.MeasureTheory.abs_riemannLiouvilleIntegral_haar1D_succ_le`: sharp uniform supremum
  bounds on $I_{0^+}^\nu h_{j+1, p}$ for $0 < \nu \le 1$ and $1 < \nu \le 2$.
* `PaperLib.MeasureTheory.haarPartialSum1D`, `PaperLib.MeasureTheory.haarPartialSum1D_def`,
  `PaperLib.MeasureTheory.haarCoeff1D_succ_eq_sub_integral`,
  `PaperLib.MeasureTheory.haarPartialSum1D_eq_dyadicAvg`,
  `PaperLib.MeasureTheory.abs_haarCoeff1D_succ_le_of_deriv_le`,
  `PaperLib.MeasureTheory.abs_haarCoeff1D_succ_le_inv_two_pow`,
  `PaperLib.MeasureTheory.abs_sub_haarPartialSum1D_le_of_deriv_le`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegral_haarPartialSum1D`,
  `PaperLib.MeasureTheory.tendsto_riemannLiouvilleIntegral_haarPartialSum1D`: 1D Haar partial sums
  as dyadic averages, $C^1$ coefficient decay, $O(2^{-h})$ approximation, and fractional-integral
  convergence.

## References

* Narendra Kumar, Lok Nath Kannaujiya, Amit K. Verma, *Uniform Haar Wavelet Solutions for
  Fractional Regular $\beta$-Singular BVPs Modeling Human Head Heat Conduction under Febrifuge
  Effects*, arXiv:2408.10212 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Sharp Uniform Supremum Bounds on $I_{0^+}^\nu h_{j+1, p}$ -/

private lemma dyadicStep_eq (j : ℕ) : (2 : ℝ) ^ (-((j : ℤ) + 1)) = 1 / (2 : ℝ) ^ (j + 1) := by
  rw [show -((j : ℤ) + 1) = -((j + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, one_div]

private lemma rpow_add_le_add_rpow_of_le_one {γ x y : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : (x + y) ^ γ ≤ x ^ γ + y ^ γ := by
  have hunit : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → z ≤ z ^ γ := fun z hz0 hz1 ↦ by
    rcases eq_or_lt_of_le hz0 with rfl | hzp
    · rw [Real.zero_rpow hγ0.ne']
    · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hzp hz1 hγ1
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · simp [show x = 0 by linarith, show y = 0 by linarith, Real.zero_rpow hγ0.ne']
  · have h1 := hunit (x / (x + y)) (div_nonneg hx hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le)
    have h2 := hunit (y / (x + y)) (div_nonneg hy hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le)
    have hsum : (1 : ℝ) ≤ (x / (x + y)) ^ γ + (y / (x + y)) ^ γ := by
      have : x / (x + y) + y / (x + y) = 1 := by field_simp [hpos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hpos.le γ)
    rwa [one_mul, add_mul, Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos γ).ne',
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos γ).ne'] at hmul

private lemma rpow_midpoint_ge_of_le_one {γ u δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hδ : 0 ≤ δ) (hδu : δ ≤ u) : (u + δ) ^ γ + (u - δ) ^ γ ≤ 2 * u ^ γ := by
  have hc := (Real.concaveOn_rpow hγ0 hγ1).2 (mem_Ici.mpr (by linarith : 0 ≤ u + δ))
    (mem_Ici.mpr (by linarith : 0 ≤ u - δ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (1 / 2 : ℝ) * (u + δ) + (1 / 2 : ℝ) * (u - δ) = u by ring] at hc; linarith

private lemma rpow_midpoint_le_of_one_le {α a b : ℝ} (hα : 1 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a + b) / 2) ^ α ≤ (a ^ α + b ^ α) / 2 := by
  have hc := (convexOn_rpow hα).2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring] at hc; linarith

/-- Sharp uniform supremum bound for $0 < \gamma \le 1$:
$|I_{0^+}^\gamma h_{j + 1, p}(t)| \le \frac{1}{\Gamma(\gamma + 1)} (2^{-(j + 1)})^\gamma$. -/
theorem abs_riemannLiouvilleIntegral_haar1D_succ_le_of_le_one {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (j p : ℕ) (t : ℝ) :
    |riemannLiouvilleIntegral γ 0 (haar1D (j + 1) p) t| ≤
      (1 / Real.Gamma (γ + 1)) * (1 / (2 : ℝ) ^ (j + 1)) ^ γ := by
  set δ : ℝ := (2 : ℝ) ^ (-((j : ℤ) + 1)); have hδ : 0 < δ := zpow_pos two_pos _
  set u₁ : ℝ := (2 * (p : ℝ)) * δ; set u₂ : ℝ := (2 * (p : ℝ) + 1) * δ
  set u₃ : ℝ := (2 * (p : ℝ) + 2) * δ
  have hG : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [← dyadicStep_eq j, one_div_mul_eq_div]
  by_cases h1 : t ≤ u₁
  · rw [riemannLiouvilleIntegral_haar1D_succ_of_le_left hγ0 j p h1, abs_zero]; positivity
  · push Not at h1; by_cases h2 : t ≤ u₂
    · rw [riemannLiouvilleIntegral_haar1D_succ_of_mem_left hγ0 j p h1.le h2,
        abs_div, abs_of_pos hG, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      gcongr; dsimp only [u₁, u₂] at h2 ⊢; linarith
    · push Not at h2; set u : ℝ := t - u₂
      have hu0 : 0 ≤ u := by dsimp only [u]; linarith
      have htu1 : t - u₁ = δ + u := by dsimp only [u, u₁, u₂]; ring
      by_cases h3 : t ≤ u₃
      · rw [riemannLiouvilleIntegral_haar1D_succ_of_mem_right hγ0 j p h2.le h3,
          abs_div, abs_of_pos hG]; gcongr; rw [htu1, abs_le]
        have huδ : u ≤ δ := by dsimp only [u, u₂, u₃] at h3 ⊢; linarith
        have hsub := rpow_add_le_add_rpow_of_le_one hγ0 hγ1 hδ.le hu0
        have hmono1 : δ ^ γ ≤ (δ + u) ^ γ := Real.rpow_le_rpow hδ.le (by linarith) hγ0.le
        have hmono2 : u ^ γ ≤ δ ^ γ := Real.rpow_le_rpow hu0 huδ hγ0.le
        exact ⟨by linarith, by linarith [Real.rpow_nonneg hu0 γ]⟩
      · push Not at h3
        rw [riemannLiouvilleIntegral_haar1D_succ_of_ge_right hγ0 j p h3.le, abs_div, abs_of_pos hG]
        gcongr
        have hδu : δ ≤ u := by dsimp only [u, u₂, u₃] at h3 ⊢; linarith
        rw [show t - u₁ = u + δ by linarith, show t - u₃ = u - δ by dsimp only [u, u₂, u₃]; ring,
          abs_le]
        have hmid := rpow_midpoint_ge_of_le_one hγ0.le hγ1 hδ.le hδu
        have hsub : u ^ γ ≤ (u - δ) ^ γ + δ ^ γ := by
          simpa [sub_add_cancel] using
            rpow_add_le_add_rpow_of_le_one hγ0 hγ1 (show 0 ≤ u - δ by linarith) hδ.le
        have hmono : u ^ γ ≤ (u + δ) ^ γ := Real.rpow_le_rpow (by linarith) (by linarith) hγ0.le
        exact ⟨by linarith, by linarith [Real.rpow_nonneg hδ.le γ]⟩

/-- For $\alpha > 1$, $I_{0^+}^\alpha h_{j+1, p}(t) \ge 0$ for every $t \in \mathbb{R}$. -/
theorem riemannLiouvilleIntegral_haar1D_succ_nonneg {α : ℝ}
    (hα1 : 1 < α) (j p : ℕ) (t : ℝ) :
    0 ≤ riemannLiouvilleIntegral α 0 (haar1D (j + 1) p) t := by
  have hα0 : 0 < α := by linarith
  set δ : ℝ := (2 : ℝ) ^ (-((j : ℤ) + 1)); have hδ : 0 < δ := zpow_pos two_pos _
  set u₁ : ℝ := (2 * (p : ℝ)) * δ; set u₂ : ℝ := (2 * (p : ℝ) + 1) * δ
  set u₃ : ℝ := (2 * (p : ℝ) + 2) * δ
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  by_cases h1 : t ≤ u₁
  · rw [riemannLiouvilleIntegral_haar1D_succ_of_le_left hα0 j p h1]
  · push Not at h1; by_cases h2 : t ≤ u₂
    · rw [riemannLiouvilleIntegral_haar1D_succ_of_mem_left hα0 j p h1.le h2]
      exact div_nonneg (Real.rpow_nonneg (by linarith) _) hG.le
    · push Not at h2; set u : ℝ := t - u₂
      have hu0 : 0 ≤ u := by dsimp only [u]; linarith
      by_cases h3 : t ≤ u₃
      · rw [riemannLiouvilleIntegral_haar1D_succ_of_mem_right hα0 j p h2.le h3]
        refine div_nonneg ?_ hG.le
        have huδ : u ≤ δ := by dsimp only [u, u₂, u₃] at h3 ⊢; linarith
        rw [show t - u₁ = δ + u by dsimp only [u, u₁, u₂]; ring, sub_nonneg]
        have h2α : (2 : ℝ) ≤ (2 : ℝ) ^ α := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1.le
        calc 2 * u ^ α ≤ (2 : ℝ) ^ α * u ^ α := mul_le_mul_of_nonneg_right h2α (by positivity)
          _ = (2 * u) ^ α := (Real.mul_rpow zero_le_two hu0).symm
          _ ≤ (δ + u) ^ α := Real.rpow_le_rpow (by linarith) (by linarith) hα0.le
      · push Not at h3
        rw [riemannLiouvilleIntegral_haar1D_succ_of_ge_right hα0 j p h3.le]
        refine div_nonneg ?_ hG.le
        have hδu : δ ≤ u := by dsimp only [u, u₂, u₃] at h3 ⊢; linarith
        rw [show t - u₁ = u + δ by dsimp only [u, u₁, u₂]; ring,
          show t - u₃ = u - δ by dsimp only [u, u₂, u₃]; ring]
        have hmid := rpow_midpoint_le_of_one_le hα1.le (by linarith : 0 ≤ u + δ)
          (by linarith : 0 ≤ u - δ)
        rw [show (u + δ + (u - δ)) / 2 = u by ring] at hmid; linarith

private lemma rpow_second_diff_le_of_one_lt_le_two {α δ u : ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hδ : 0 < δ) (hδu : δ ≤ u) :
    (u + δ) ^ α - 2 * u ^ α + (u - δ) ^ α ≤ (2 ^ α - 2) * δ ^ α := by
  have hα0 : 0 < α := by linarith
  let q : ℝ → ℝ := fun x ↦ (x + δ) ^ α - 2 * x ^ α + (x - δ) ^ α
  have hq_cont : ContinuousOn q (Ici δ) :=
    ((((continuous_id.add continuous_const).rpow_const fun _ ↦ Or.inr hα0.le).sub
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le))).add
      ((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hα0.le)).continuousOn
  have hq_deriv : ∀ x ∈ Ioi δ,
      HasDerivAt q (α * ((x + δ) ^ (α - 1) - 2 * x ^ (α - 1) + (x - δ) ^ (α - 1))) x := by
    intro x hx; have hx_gt : δ < x := mem_Ioi.mp hx
    exact (((((hasDerivAt_id' x).add_const δ).rpow_const (p := α) (Or.inl (by linarith))).sub
      (((hasDerivAt_id' x).rpow_const (p := α) (Or.inl (by linarith))).const_mul 2)).add
      (((hasDerivAt_id' x).sub_const δ).rpow_const (p := α) (Or.inl (by linarith)))).congr_deriv
        (by ring)
  have hq_anti : AntitoneOn q (Ici δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici δ) hq_cont ?_ ?_
    · rw [interior_Ici]; exact fun x hx ↦ (hq_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro x hx; rw [(hq_deriv x hx).deriv]
      have hmid := rpow_midpoint_ge_of_le_one (show (0 : ℝ) ≤ α - 1 by linarith) (by linarith)
        hδ.le (mem_Ioi.mp hx).le
      exact mul_nonpos_of_nonneg_of_nonpos hα0.le (by linarith)
  have hle : q u ≤ q δ := hq_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hδu) hδu
  have hqδ : q δ = (2 ^ α - 2) * δ ^ α := by
    dsimp only [q]; rw [sub_self, Real.zero_rpow hα0.ne', add_zero, show δ + δ = 2 * δ by ring,
      Real.mul_rpow zero_le_two hδ.le]; ring
  exact hqδ ▸ hle

/-- Sharp right-tail bound for $1 < \alpha \le 2$: for $t \ge u_3 = (2p + 2) 2^{-(j + 1)}$,
$I_{0^+}^\alpha h_{j+1, p}(t) \le \frac{2^\alpha - 2}{\Gamma(\alpha + 1)} (2^{-(j + 1)})^\alpha$. -/
theorem riemannLiouvilleIntegral_haar1D_succ_le_of_ge_right {α : ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (j p : ℕ) {t : ℝ}
    (ht₃ : (2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1)) ≤ t) :
    riemannLiouvilleIntegral α 0 (haar1D (j + 1) p) t ≤
      ((2 ^ α - 2) / Real.Gamma (α + 1)) * (1 / (2 : ℝ) ^ (j + 1)) ^ α := by
  have hδ : (0 : ℝ) < (2 : ℝ) ^ (-((j : ℤ) + 1)) := zpow_pos two_pos _
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [riemannLiouvilleIntegral_haar1D_succ_of_ge_right (by linarith) j p ht₃, ← dyadicStep_eq j,
    div_mul_eq_mul_div]; gcongr
  set u : ℝ := t - (2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))
  rw [show t - (2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1)) = u + (2 : ℝ) ^ (-((j : ℤ) + 1)) by
      dsimp only [u]; ring,
    show t - (2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1)) = u - (2 : ℝ) ^ (-((j : ℤ) + 1)) by
      dsimp only [u]; ring]
  exact rpow_second_diff_le_of_one_lt_le_two hα1 hα2 hδ (by dsimp only [u]; linarith)

/-- Sharp uniform supremum bound for $1 < \alpha \le 2$:
$|I_{0^+}^\alpha h_{j + 1, p}(t)| \le \frac{2}{\Gamma(\alpha + 1)} (2^{-(j + 1)})^\alpha$. -/
theorem abs_riemannLiouvilleIntegral_haar1D_succ_le {α : ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (j p : ℕ) (t : ℝ) :
    |riemannLiouvilleIntegral α 0 (haar1D (j + 1) p) t| ≤
      (2 / Real.Gamma (α + 1)) * (1 / (2 : ℝ) ^ (j + 1)) ^ α := by
  rw [abs_of_nonneg (riemannLiouvilleIntegral_haar1D_succ_nonneg hα1 j p t)]
  have hα0 : 0 < α := by linarith
  have h2α : (2 : ℝ) ^ α ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα2).trans_eq (by norm_num)
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  set δ : ℝ := (2 : ℝ) ^ (-((j : ℤ) + 1)); have hδ : 0 < δ := zpow_pos two_pos _
  set u₁ : ℝ := (2 * (p : ℝ)) * δ; set u₂ : ℝ := (2 * (p : ℝ) + 1) * δ
  set u₃ : ℝ := (2 * (p : ℝ) + 2) * δ
  by_cases h1 : t ≤ u₁
  · rw [riemannLiouvilleIntegral_haar1D_succ_of_le_left hα0 j p h1]; positivity
  · push Not at h1; by_cases h2 : t ≤ u₂
    · rw [riemannLiouvilleIntegral_haar1D_succ_of_mem_left hα0 j p h1.le h2, ← dyadicStep_eq j,
        div_mul_eq_mul_div]; gcongr
      have hle : (t - u₁) ^ α ≤ δ ^ α :=
        Real.rpow_le_rpow (by linarith) (by dsimp only [u₁, u₂] at h2 ⊢; linarith) hα0.le
      linarith [Real.rpow_nonneg hδ.le α]
    · push Not at h2; by_cases h3 : t ≤ u₃
      · rw [riemannLiouvilleIntegral_haar1D_succ_of_mem_right hα0 j p h2.le h3, ← dyadicStep_eq j,
          div_mul_eq_mul_div]; gcongr
        set u : ℝ := t - u₂; have hu0 : 0 ≤ u := by dsimp only [u]; linarith
        rw [show t - u₁ = δ + u by dsimp only [u, u₁, u₂]; ring]
        have hmid := rpow_midpoint_le_of_one_le hα1.le hδ.le hu0
        have hpow : (δ + u) ^ α ≤ 2 * (δ ^ α + u ^ α) := by
          calc (δ + u) ^ α = (2 * ((δ + u) / 2)) ^ α := by ring_nf
            _ = (2 : ℝ) ^ α * ((δ + u) / 2) ^ α := Real.mul_rpow zero_le_two (by linarith)
            _ ≤ 4 * ((δ ^ α + u ^ α) / 2) :=
                mul_le_mul h2α hmid (Real.rpow_nonneg (by linarith) _) (by norm_num)
            _ = 2 * (δ ^ α + u ^ α) := by ring
        linarith
      · push Not at h3
        refine (riemannLiouvilleIntegral_haar1D_succ_le_of_ge_right hα1 hα2 j p h3.le).trans ?_
        gcongr; linarith

/-! ### 2. 1D Haar Partial Sums, Coefficient Decay, and Uniform Convergence -/

/-- The 1D Haar partial sum of `g` up to order `h`:
$S_h g(x) = \sum_{(s, p) \in \mathcal{H}_0^h} \mathrm{haarCoeff1D}(g, s, p) \, h_{s, p}(x)$. -/
noncomputable def haarPartialSum1D (g : ℝ → ℝ) (h : ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ haar1DFinset h, haarCoeff1D g q.1 q.2 * haar1D q.1 q.2 x

/-- Definitional unfolding of `PaperLib.MeasureTheory.haarPartialSum1D`. -/
theorem haarPartialSum1D_def (g : ℝ → ℝ) (h : ℕ) (x : ℝ) :
    haarPartialSum1D g h x =
      ∑ q ∈ haar1DFinset h, haarCoeff1D g q.1 q.2 * haar1D q.1 q.2 x := by
  rw [haarPartialSum1D]

private lemma dyadicInterval1DEven_subset_Ico {j k : ℕ} (hk : k < 2 ^ j) :
    dyadicInterval1DEven (j : ℤ) (k : ℤ) ⊆ Ico (0 : ℝ) 1 := by
  rw [dyadicInterval1DEven_def]
  exact_mod_cast dyadicInterval1D_subset_Ico (ℓ := j + 1) (a := 2 * (k : ℤ)) (by positivity)
    (by exact_mod_cast (show 2 * k < 2 ^ (j + 1) by rw [pow_succ']; omega))

private lemma dyadicInterval1DOdd_subset_Ico {j k : ℕ} (hk : k < 2 ^ j) :
    dyadicInterval1DOdd (j : ℤ) (k : ℤ) ⊆ Ico (0 : ℝ) 1 := by
  rw [dyadicInterval1DOdd_def]
  exact_mod_cast dyadicInterval1D_subset_Ico (ℓ := j + 1) (a := 2 * (k : ℤ) + 1) (by positivity)
    (by exact_mod_cast (show 2 * k + 1 < 2 ^ (j + 1) by rw [pow_succ']; omega))

/-- Exact half-interval integral difference formula for a non-constant 1D Haar coefficient. -/
theorem haarCoeff1D_succ_eq_sub_integral {g : ℝ → ℝ} (hg : IntegrableOn g (Ico (0 : ℝ) 1))
    {j k : ℕ} (hk : k < 2 ^ j) :
    haarCoeff1D g (j + 1) k =
      (2 : ℝ) ^ j * ((∫ t in dyadicInterval1DEven (j : ℤ) (k : ℤ), g t) -
        ∫ t in dyadicInterval1DOdd (j : ℤ) (k : ℤ), g t) := by
  have hk' : k < haarPosBound (j + 1) := by simpa [haarPosBound_succ] using hk
  have hnorm : haarNormSq1D (j + 1) k = ((2 : ℝ) ^ j)⁻¹ := by
    rw [haarNormSq1D_def, haarInner1D_def, setIntegral_Ico_haar1D_mul_haar1D_self hk']
    simp [zpow_neg, zpow_natCast]
  have hmul : ∀ t, g t * haar1D (j + 1) k t =
      (dyadicInterval1D ((j : ℤ) + 1) (2 * (k : ℤ))).indicator g t -
        (dyadicInterval1D ((j : ℤ) + 1) (2 * (k : ℤ) + 1)).indicator g t := fun t ↦ by
    rw [haar1D_succ, mul_sub]; congr 1
    · by_cases ht : t ∈ dyadicInterval1D ((j : ℤ) + 1) (2 * (k : ℤ)) <;> simp [ht]
    · by_cases ht : t ∈ dyadicInterval1D ((j : ℤ) + 1) (2 * (k : ℤ) + 1) <;> simp [ht]
  rw [haarCoeff1D_def, hnorm, div_inv_eq_mul, mul_comm, haarInner1D_def,
    dyadicInterval1DEven_def, dyadicInterval1DOdd_def]
  simp_rw [hmul]
  rw [integral_sub (hg.indicator (measurableSet_dyadicInterval1D _ _))
      (hg.indicator (measurableSet_dyadicInterval1D _ _)),
    setIntegral_indicator (measurableSet_dyadicInterval1D _ _),
    setIntegral_indicator (measurableSet_dyadicInterval1D _ _),
    ← dyadicInterval1DEven_def, ← dyadicInterval1DOdd_def,
    inter_eq_right.mpr (dyadicInterval1DEven_subset_Ico hk),
    inter_eq_right.mpr (dyadicInterval1DOdd_subset_Ico hk),
    dyadicInterval1DEven_def, dyadicInterval1DOdd_def]

/-- Dyadic-average identity: for `g` integrable on $[0, 1)$, $m < 2^h$, and $x \in I_{h, m}$,
`haarPartialSum1D g h x = 2 ^ h * ∫ t in I_{h, m}, g t`. -/
theorem haarPartialSum1D_eq_dyadicAvg {g : ℝ → ℝ} (hg : IntegrableOn g (Ico (0 : ℝ) 1))
    (h m : ℕ) (hm : m < 2 ^ h) {x : ℝ} (hx : x ∈ dyadicInterval1D (h : ℤ) (m : ℤ)) :
    haarPartialSum1D g h x = (2 : ℝ) ^ h * ∫ t in dyadicInterval1D (h : ℤ) (m : ℤ), g t := by
  induction h generalizing m with
  | zero =>
    obtain rfl : m = 0 := by simpa using hm
    have hfin : haar1DFinset 0 = {(0, 0)} := by
      ext ⟨s, p⟩; simp only [mem_haar1DFinset_iff, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨hs, hp⟩ ↦ by
        obtain rfl : s = 0 := Nat.le_zero.mp hs
        rw [haarPosBound_zero] at hp; exact ⟨rfl, by omega⟩,
        fun ⟨h1, h2⟩ ↦ by subst h1 h2; simp [haarPosBound_zero]⟩
    have hI0 : dyadicInterval1D ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) = Ico (0 : ℝ) 1 := by
      ext y; simp [mem_dyadicInterval1D]
    have hnorm : haarNormSq1D 0 0 = 1 := by
      rw [haarNormSq1D_def, haarInner1D_def,
        setIntegral_Ico_haar1D_mul_haar1D_self (by simp [haarPosBound_zero])]; simp
    have hinner : haarInner1D g 0 0 = ∫ t in Ico (0 : ℝ) 1, g t := by
      rw [haarInner1D_def]
      exact setIntegral_congr_fun measurableSet_Ico fun t ht ↦ by simp [haar1D_zero, ht]
    rw [haarPartialSum1D_def, hfin, Finset.sum_singleton, haarCoeff1D_def, hnorm, div_one,
      hinner, hI0]; rw [hI0] at hx; simp [haar1D_zero, hx]
  | succ k ih =>
    let q : ℕ := m / 2; have hq : q < 2 ^ k := by rw [pow_succ'] at hm; omega
    have hxq : x ∈ dyadicInterval1D (k : ℤ) (q : ℤ) := by
      rw [dyadicInterval1D_eq_even_union_odd]
      rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
      · have hEq : (m : ℤ) = 2 * (q : ℤ) := by exact_mod_cast (by omega : m = 2 * q)
        exact Or.inl (by rw [dyadicInterval1DEven_def, ← hEq]; simpa using hx)
      · have hEq : (m : ℤ) = 2 * (q : ℤ) + 1 := by exact_mod_cast (by omega : m = 2 * q + 1)
        exact Or.inr (by rw [dyadicInterval1DOdd_def, ← hEq]; simpa using hx)
    let emb : ℕ ↪ ℕ × ℕ := ⟨fun p ↦ (k + 1, p), fun _ _ hEq ↦ by cases hEq; rfl⟩
    have hsplit : haar1DFinset (k + 1) = haar1DFinset k ∪ (Finset.range (2 ^ k)).map emb := by
      ext ⟨s, p⟩
      simp only [Finset.mem_union, mem_haar1DFinset_iff, Finset.mem_map, Finset.mem_range, emb]
      refine ⟨fun ⟨hs, hp⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases Nat.eq_or_lt_of_le hs with rfl | hlt
        · rw [haarPosBound_succ] at hp; exact Or.inr ⟨p, hp, rfl⟩
        · exact Or.inl ⟨Nat.lt_succ_iff.mp hlt, hp⟩
      · rcases h with ⟨hs, hp⟩ | ⟨p', hp', hEq⟩
        · exact ⟨Nat.le_succ_of_le hs, hp⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨le_rfl, by simpa [haarPosBound_succ] using hp'⟩
    have hdisj : Disjoint (haar1DFinset k) ((Finset.range (2 ^ k)).map emb) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      rw [mem_haar1DFinset_iff] at hr1; rw [Finset.mem_map] at hr2
      rcases hr2 with ⟨p, _, rfl⟩; have h1 := hr1.1; change k + 1 ≤ k at h1; omega
    have hshell : ∑ r ∈ (Finset.range (2 ^ k)).map emb, haarCoeff1D g r.1 r.2 * haar1D r.1 r.2 x =
        haarCoeff1D g (k + 1) q * haar1D (k + 1) q x := by
      rw [Finset.sum_map, Finset.sum_eq_single q]
      · rfl
      · intro p _ hne; change haarCoeff1D g (k + 1) p * haar1D (k + 1) p x = 0
        rw [haar1D_succ_eq_zero_of_notMem (Set.disjoint_left.mp
          (disjoint_dyadicInterval1D_of_ne (show (q : ℤ) ≠ (p : ℤ) by exact_mod_cast hne.symm))
          hxq), mul_zero]
      · exact fun hnot ↦ (hnot (Finset.mem_range.mpr hq)).elim
    have hpar_int : ∫ t in dyadicInterval1D (k : ℤ) (q : ℤ), g t =
        (∫ t in dyadicInterval1DEven (k : ℤ) (q : ℤ), g t) +
          ∫ t in dyadicInterval1DOdd (k : ℤ) (q : ℤ), g t := by
      rw [dyadicInterval1D_eq_even_union_odd,
        setIntegral_union (disjoint_dyadicInterval1DEven_odd _ _)
          (by rw [dyadicInterval1DOdd_def]; exact measurableSet_dyadicInterval1D _ _)
          (hg.mono_set (dyadicInterval1DEven_subset_Ico hq))
          (hg.mono_set (dyadicInterval1DOdd_subset_Ico hq))]
    rw [haarPartialSum1D_def, hsplit, Finset.sum_union hdisj, ← haarPartialSum1D_def,
      ih q hq hxq, hshell, hpar_int, haarCoeff1D_succ_eq_sub_integral hg hq]
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
    · have hEq : (m : ℤ) = 2 * (q : ℤ) := by exact_mod_cast (by omega : m = 2 * q)
      have he : x ∈ dyadicInterval1DEven (k : ℤ) (q : ℤ) := by
        rw [dyadicInterval1DEven_def, ← hEq]; simpa using hx
      have ho := Set.disjoint_left.mp (disjoint_dyadicInterval1DEven_odd _ _) he
      rw [show haar1D (k + 1) q x = 1 by
        rw [haar1D_succ, ← dyadicInterval1DEven_def, ← dyadicInterval1DOdd_def,
          indicator_of_mem he, indicator_of_notMem ho, Pi.one_apply, sub_zero],
        Nat.cast_add, Nat.cast_one, hEq, ← dyadicInterval1DEven_def, pow_succ]; ring
    · have hEq : (m : ℤ) = 2 * (q : ℤ) + 1 := by exact_mod_cast (by omega : m = 2 * q + 1)
      have ho : x ∈ dyadicInterval1DOdd (k : ℤ) (q : ℤ) := by
        rw [dyadicInterval1DOdd_def, ← hEq]; simpa using hx
      have he := Set.disjoint_right.mp (disjoint_dyadicInterval1DEven_odd _ _) ho
      rw [show haar1D (k + 1) q x = -1 by
        rw [haar1D_succ, ← dyadicInterval1DEven_def, ← dyadicInterval1DOdd_def,
          indicator_of_notMem he, indicator_of_mem ho, Pi.one_apply, zero_sub],
        Nat.cast_add, Nat.cast_one, hEq, ← dyadicInterval1DOdd_def, pow_succ]; ring

private lemma abs_sub_le_of_deriv_le {g : ℝ → ℝ} {ε : ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1)) (hg_diff : DifferentiableOn ℝ g (Ioo 0 1))
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, |deriv g x| ≤ ε)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |g b - g a| ≤ ε * |b - a| := by
  have hle_case : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
      |g v - g u| ≤ ε * (v - u) := by
    intro u v hu hv huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hlt
        (hg_cont.mono (Icc_subset_Icc hu.1 hv.2)) (hg_diff.mono (Ioo_subset_Ioo hu.1 hv.2))
      have hpos : 0 < v - u := sub_pos.mpr hlt
      rw [show g v - g u = deriv g c * (v - u) by rw [hslope, div_mul_cancel₀ _ hpos.ne'],
        abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right
        (hderiv c ⟨hu.1.trans_lt hc.1, hc.2.trans_le hv.2⟩) hpos.le
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]; exact hle_case ha hb hab
  · rw [abs_sub_comm (g b), abs_sub_comm b, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle_case hb ha hba

/-- Quantitative 1D Haar coefficient decay for functions with bounded derivative on $(0, 1)$:
$|\mathrm{haarCoeff1D}(g, j + 1, k)| \le \frac{\varepsilon}{2 \cdot 2^{j + 1}}$. -/
theorem abs_haarCoeff1D_succ_le_of_deriv_le {g : ℝ → ℝ} {ε : ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1)) (hg_diff : DifferentiableOn ℝ g (Ioo 0 1))
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, |deriv g x| ≤ ε)
    {j k : ℕ} (hk : k < 2 ^ j) :
    |haarCoeff1D g (j + 1) k| ≤ ε / (2 * (2 : ℝ) ^ (j + 1)) := by
  rw [haarCoeff1D_succ_eq_sub_integral (hg_cont.integrableOn_Icc.mono_set Ico_subset_Icc_self) hk]
  set δ : ℝ := (2 : ℝ) ^ (-((j : ℤ) + 1)); have hδ : 0 < δ := zpow_pos two_pos _
  set u₁ : ℝ := (2 * (k : ℝ)) * δ; set u₂ : ℝ := (2 * (k : ℝ) + 1) * δ
  set u₃ : ℝ := (2 * (k : ℝ) + 2) * δ
  have hE : dyadicInterval1DEven (j : ℤ) (k : ℤ) = Ico u₁ u₂ := by
    rw [dyadicInterval1DEven_def, dyadicInterval1D_def]; push_cast; rfl
  have hO : dyadicInterval1DOdd (j : ℤ) (k : ℤ) = Ico u₂ u₃ := by
    rw [dyadicInterval1DOdd_def, dyadicInterval1D_def]; push_cast; congr 1; ring
  have hsubE : Ico u₁ u₂ ⊆ Icc (0 : ℝ) 1 :=
    (hE ▸ dyadicInterval1DEven_subset_Ico hk).trans Ico_subset_Icc_self
  have hsubO : Ico u₂ u₃ ⊆ Icc (0 : ℝ) 1 :=
    (hO ▸ dyadicInterval1DOdd_subset_Ico hk).trans Ico_subset_Icc_self
  have hshift : ∫ t in Ico u₂ u₃, g t = ∫ t in Ico u₁ u₂, g (t + δ) := by
    rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by dsimp only [u₂, u₃]; nlinarith : u₂ ≤ u₃),
      ← intervalIntegral.integral_of_le (by dsimp only [u₁, u₂]; nlinarith : u₁ ≤ u₂),
      intervalIntegral.integral_comp_add_right g δ]
    congr 1 <;> dsimp only [u₁, u₂, u₃] <;> ring
  have hint1 : IntegrableOn g (Ico u₁ u₂) := hg_cont.integrableOn_Icc.mono_set hsubE
  have hint2 : IntegrableOn (fun t ↦ g (t + δ)) (Ico u₁ u₂) := by
    have hcont : ContinuousOn (fun t ↦ g (t + δ)) (Icc u₁ u₂) := by
      refine hg_cont.comp (continuousOn_id.add continuousOn_const) fun t ht ↦ ?_
      have h1 : 0 ≤ u₁ := mul_nonneg (by positivity) hδ.le
      have h2 : u₃ ≤ 1 := by
        have hk1 : (2 * (k : ℝ) + 2) ≤ (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast (show 2 * k + 2 ≤ 2 ^ (j + 1) by rw [pow_succ']; omega)
        calc u₃ = (2 * (k : ℝ) + 2) * (1 / (2 : ℝ) ^ (j + 1)) := by rw [← dyadicStep_eq j]
          _ ≤ (2 : ℝ) ^ (j + 1) * (1 / (2 : ℝ) ^ (j + 1)) := by gcongr
          _ = 1 := mul_one_div_cancel (by positivity)
      exact ⟨by linarith [ht.1], by dsimp only [u₂, u₃] at ht h2 ⊢; linarith [ht.2]⟩
    exact hcont.integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [hE, hO, hshift, ← integral_sub hint1 hint2, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)]
  have hbound : |∫ t in Ico u₁ u₂, (g t - g (t + δ))| ≤ δ * (ε * δ) := by
    calc |∫ t in Ico u₁ u₂, (g t - g (t + δ))|
        ≤ ∫ t in Ico u₁ u₂, |g t - g (t + δ)| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ico u₁ u₂, (ε * δ) :=
          setIntegral_mono_on (hint1.sub hint2).abs
            (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ico fun t ht ↦ by
              have ht2 : t + δ ∈ Icc (0 : ℝ) 1 := hsubO
                ⟨by dsimp only [u₁, u₂] at ht ⊢; linarith [ht.1],
                  by dsimp only [u₂, u₃] at ht ⊢; linarith [ht.2]⟩
              simpa [abs_sub_comm, add_sub_cancel_left, abs_of_pos hδ] using
                abs_sub_le_of_deriv_le hg_cont hg_diff hderiv (hsubE ht) ht2
      _ = δ * (ε * δ) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico,
            show u₂ - u₁ = δ by dsimp only [u₁, u₂]; ring, ENNReal.toReal_ofReal hδ.le]
  calc (2 : ℝ) ^ j * |∫ t in Ico u₁ u₂, (g t - g (t + δ))|
      ≤ (2 : ℝ) ^ j * (δ * (ε * δ)) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ε / (2 * (2 : ℝ) ^ (j + 1)) := by
        dsimp only [δ]; rw [dyadicStep_eq j, pow_succ]
        field_simp [(by positivity : (2 : ℝ) ^ j ≠ 0)]

/-- Corollary: $|\mathrm{haarCoeff1D}(g, j + 1, k)| \le \varepsilon \cdot 2^{-(j + 1)}$. -/
theorem abs_haarCoeff1D_succ_le_inv_two_pow {g : ℝ → ℝ} {ε : ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1)) (hg_diff : DifferentiableOn ℝ g (Ioo 0 1))
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, |deriv g x| ≤ ε)
    {j k : ℕ} (hk : k < 2 ^ j) :
    |haarCoeff1D g (j + 1) k| ≤ ε * (1 / (2 : ℝ) ^ (j + 1)) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hderiv (1 / 2) (by norm_num))
  refine (abs_haarCoeff1D_succ_le_of_deriv_le hg_cont hg_diff hderiv hk).trans ?_
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  nlinarith

private lemma exists_dyadicInterval1D_mem {h : ℕ} {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ m : ℕ, m < 2 ^ h ∧ x ∈ dyadicInterval1D (h : ℤ) (m : ℤ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
  have hprod : 0 ≤ x * (2 : ℝ) ^ h := mul_nonneg hx.1 h2pos.le
  refine ⟨⌊x * (2 : ℝ) ^ h⌋₊,
    by rw [Nat.floor_lt hprod]; simpa using mul_lt_mul_of_pos_right hx.2 h2pos, ?_⟩
  rw [mem_dyadicInterval1D, zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_iff₀ h2pos, lt_div_iff₀ h2pos]
  exact ⟨Nat.floor_le hprod, Nat.lt_floor_add_one _⟩

private lemma abs_sub_haarPartialSum1D_le_of_osc {g : ℝ → ℝ} {η : ℝ}
    (hg : IntegrableOn g (Ico (0 : ℝ) 1)) (h : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hosc : ∀ m : ℕ, m < 2 ^ h → x ∈ dyadicInterval1D (h : ℤ) (m : ℤ) →
      ∀ t ∈ dyadicInterval1D (h : ℤ) (m : ℤ), |g x - g t| ≤ η) :
    |g x - haarPartialSum1D g h x| ≤ η := by
  obtain ⟨m, hm, hxm⟩ := exists_dyadicInterval1D_mem (h := h) hx
  let I : Set ℝ := dyadicInterval1D (h : ℤ) (m : ℤ)
  have hvol : volume.real I = ((2 : ℝ) ^ h)⁻¹ := by
    rw [volume_real_dyadicInterval1D, zpow_neg, zpow_natCast]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
  have hgx : g x = (2 : ℝ) ^ h * ∫ _ in I, g x := by
    rw [setIntegral_const, smul_eq_mul, hvol, ← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul]
  have hint_c : IntegrableOn (fun _ : ℝ ↦ g x) I :=
    integrableOn_const (by rw [volume_dyadicInterval1D]; exact ENNReal.ofReal_ne_top)
  have hint_g : IntegrableOn g I :=
    hg.mono_set (dyadicInterval1D_subset_Ico (Int.natCast_nonneg m) (by exact_mod_cast hm))
  rw [haarPartialSum1D_eq_dyadicAvg hg h m hm hxm, hgx, ← mul_sub,
    ← integral_sub hint_c hint_g, abs_mul, abs_of_pos h2pos]
  calc (2 : ℝ) ^ h * |∫ t in I, (g x - g t)|
      ≤ (2 : ℝ) ^ h * ∫ t in I, |g x - g t| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs h2pos.le
    _ ≤ (2 : ℝ) ^ h * ∫ _ in I, η := mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (hint_c.sub hint_g).abs
          (integrableOn_const (by rw [volume_dyadicInterval1D]; exact ENNReal.ofReal_ne_top))
          (measurableSet_dyadicInterval1D _ _) (hosc m hm hxm)) h2pos.le
    _ = η := by
        rw [setIntegral_const, smul_eq_mul, hvol, ← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul]

/-- Uniform $O(2^{-h})$ approximation of a function with bounded derivative on $(0, 1)$ by
`haarPartialSum1D g h` on $[0, 1)$. -/
theorem abs_sub_haarPartialSum1D_le_of_deriv_le {g : ℝ → ℝ} {ε : ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1)) (hg_diff : DifferentiableOn ℝ g (Ioo 0 1))
    (hε : 0 ≤ ε) (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, |deriv g x| ≤ ε)
    (h : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    |g x - haarPartialSum1D g h x| ≤ ε / (2 : ℝ) ^ h := by
  refine abs_sub_haarPartialSum1D_le_of_osc
    (hg_cont.integrableOn_Icc.mono_set Ico_subset_Icc_self) h hx fun m hm hxm t htm ↦ ?_
  have hsub : dyadicInterval1D (h : ℤ) (m : ℤ) ⊆ Icc (0 : ℝ) 1 :=
    (dyadicInterval1D_subset_Ico (Int.natCast_nonneg m) (by exact_mod_cast hm)).trans
      Ico_subset_Icc_self
  have hdist : |x - t| ≤ 1 / (2 : ℝ) ^ h := by
    rw [mem_dyadicInterval1D] at hxm htm
    rw [show (2 : ℝ) ^ (-(h : ℤ)) = 1 / (2 : ℝ) ^ h by rw [zpow_neg, zpow_natCast, one_div]]
      at hxm htm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc |g x - g t| ≤ ε * |x - t| :=
        abs_sub_le_of_deriv_le hg_cont hg_diff hderiv (hsub htm) (hsub hxm)
    _ ≤ ε * (1 / (2 : ℝ) ^ h) := mul_le_mul_of_nonneg_left hdist hε
    _ = ε / (2 : ℝ) ^ h := by rw [mul_one_div]

private lemma riemannLiouvilleIntegral_and_integrable_haarPartialSum1D {ν : ℝ} (hν : 0 < ν)
    (g : ℝ → ℝ) (h : ℕ) (x : ℝ) :
    riemannLiouvilleIntegral ν 0 (haarPartialSum1D g h) x =
        (∑ q ∈ haar1DFinset h,
          haarCoeff1D g q.1 q.2 * riemannLiouvilleIntegral ν 0 (haar1D q.1 q.2) x) ∧
      RiemannLiouvilleIntegrable ν 0 (haarPartialSum1D g h) x := by
  classical
  have hsum : ∀ s : Finset (ℕ × ℕ),
      riemannLiouvilleIntegral ν 0
          (fun t ↦ ∑ q ∈ s, haarCoeff1D g q.1 q.2 * haar1D q.1 q.2 t) x =
        (∑ q ∈ s, haarCoeff1D g q.1 q.2 * riemannLiouvilleIntegral ν 0 (haar1D q.1 q.2) x) ∧
      RiemannLiouvilleIntegrable ν 0
          (fun t ↦ ∑ q ∈ s, haarCoeff1D g q.1 q.2 * haar1D q.1 q.2 t) x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨riemannLiouvilleIntegral_zero ν 0 x, riemannLiouvilleIntegrable_zero ν 0 x⟩
    | @insert a s ha ih =>
      have hfn : (fun t ↦ ∑ q ∈ insert a s, haarCoeff1D g q.1 q.2 * haar1D q.1 q.2 t) =
          (haarCoeff1D g a.1 a.2 • haar1D a.1 a.2) +
            (fun t ↦ ∑ q ∈ s, haarCoeff1D g q.1 q.2 * haar1D q.1 q.2 t) :=
        funext fun t ↦ by rw [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ha_int := (riemannLiouvilleIntegrable_haar1D hν a.1 a.2 x).smul (haarCoeff1D g a.1 a.2)
      rw [hfn, Finset.sum_insert ha]
      exact ⟨by rw [riemannLiouvilleIntegral_add ha_int ih.2,
        riemannLiouvilleIntegral_const_smul, smul_eq_mul, ih.1], ha_int.add ih.2⟩
  exact hsum (haar1DFinset h)

/-- Linearity of the Riemann–Liouville fractional integral on 1D Haar partial sums. -/
theorem riemannLiouvilleIntegral_haarPartialSum1D {ν : ℝ} (hν : 0 < ν) (g : ℝ → ℝ)
    (h : ℕ) (x : ℝ) :
    riemannLiouvilleIntegral ν 0 (haarPartialSum1D g h) x =
      ∑ q ∈ haar1DFinset h,
        haarCoeff1D g q.1 q.2 * riemannLiouvilleIntegral ν 0 (haar1D q.1 q.2) x :=
  (riemannLiouvilleIntegral_and_integrable_haarPartialSum1D hν g h x).1

/-- Term-by-term convergence of Riemann–Liouville fractional integrals of 1D Haar partial sums for
every function continuous on $[0, 1]$ and every $x \in [0, 1]$. -/
theorem tendsto_riemannLiouvilleIntegral_haarPartialSum1D {ν : ℝ} (hν : 0 < ν) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto
      (fun h ↦ ∑ q ∈ haar1DFinset h,
        haarCoeff1D g q.1 q.2 * riemannLiouvilleIntegral ν 0 (haar1D q.1 q.2) x)
      atTop (𝓝 (riemannLiouvilleIntegral ν 0 g x)) := by
  have hg_int : IntegrableOn g (Ico (0 : ℝ) 1) := hg.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have huc := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hg)
  have hG : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε * Real.Gamma (ν + 1) / 2
  obtain ⟨δ, hδ, hδ_uc⟩ := huc η (by positivity)
  obtain ⟨H, hH⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))) δ hδ
  refine ⟨H, fun h hh ↦ ?_⟩
  have h2lt : 1 / (2 : ℝ) ^ h < δ := by
    have h' := hH h hh
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), one_div_pow] at h'
  have hbound : ∀ t ∈ Ioo (0 : ℝ) x, ‖(haarPartialSum1D g h - g) t‖ ≤ η := fun t ht ↦ by
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
    refine abs_sub_haarPartialSum1D_le_of_osc hg_int h ⟨ht.1.le, ht.2.trans_le hx.2⟩
      fun m hm htm s hsm ↦ ?_
    have hsub : dyadicInterval1D (h : ℤ) (m : ℤ) ⊆ Icc (0 : ℝ) 1 :=
      (dyadicInterval1D_subset_Ico (Int.natCast_nonneg m) (by exact_mod_cast hm)).trans
        Ico_subset_Icc_self
    have hdist : dist t s < δ := by
      rw [mem_dyadicInterval1D] at htm hsm
      rw [show (2 : ℝ) ^ (-(h : ℤ)) = 1 / (2 : ℝ) ^ h by rw [zpow_neg, zpow_natCast, one_div]]
        at htm hsm
      exact (Real.dist_eq t s ▸ abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt h2lt
    exact (hδ_uc t (hsub htm) s (hsub hsm) hdist).le
  have hint_g := ContinuousOn.riemannLiouvilleIntegrable hν (hg.mono (Icc_subset_Icc_right hx.2))
  have hint_S := (riemannLiouvilleIntegral_and_integrable_haarPartialSum1D hν g h x).2
  rw [← riemannLiouvilleIntegral_haarPartialSum1D hν g h x, Real.dist_eq,
    ← riemannLiouvilleIntegral_sub hint_S hint_g, ← Real.norm_eq_abs]
  have hrl := norm_riemannLiouvilleIntegral_le hν hx.1 hbound; rw [sub_zero] at hrl
  have hxν : x ^ ν ≤ 1 := (Real.rpow_le_rpow hx.1 hx.2 hν.le).trans_eq (Real.one_rpow ν)
  calc ‖riemannLiouvilleIntegral ν 0 (haarPartialSum1D g h - g) x‖
      ≤ η * x ^ ν / Real.Gamma (ν + 1) := hrl
    _ ≤ η * 1 / Real.Gamma (ν + 1) := by gcongr
    _ = ε / 2 := by dsimp only [η]; field_simp [hG.ne']
    _ < ε := half_lt_self hε

end PaperLib.MeasureTheory
