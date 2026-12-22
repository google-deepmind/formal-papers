module

public import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.Defs
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Integral Hankel Positivity Characterizations of Exponential Convexity

This module proves that a complex- or real-valued function continuous on $(0, \infty)$ is
exponentially convex on $(0, \infty)$ if and only if its Hankel kernel $(t, s) \mapsto f(t + s)$
defines a Hermitian positive semidefinite sesquilinear integral form against all continuous
compactly supported functions (or smooth test functions in $\mathcal{D}((0, \infty), \mathbb{C})$)
supported in $(0, \infty)$.

## Main declarations

- `tendsto_midpoint_riemann_sum_double_integral`: uniform two-dimensional midpoint Riemann-sum
  approximation on $[a, b] \times [a, b]$.
- `IsExponentiallyConvexOnIoi.integral_hankel_im_eq_zero`,
  `IsExponentiallyConvexOnIoi.integral_hankel_re_nonneg`,
  `isExponentiallyConvexOnIoi_of_testFunction_hankel`: forward and reverse directions between
  discrete exponential convexity and integral Hankel positivity.
- `isExponentiallyConvexOnIoi_iff_integral_hankel`,
  `isExponentiallyConvexOnIoi_iff_testFunction_hankel`,
  `tfae_isExponentiallyConvexOnIoi_hankel`,
  `isRealExponentiallyConvexOnIoi_iff_integral_hankel_nonneg`: full integral Hankel positivity
  characterizations for continuous complex- and real-valued functions on $(0, \infty)$.
-/

public section

section IntegralHankelPositivity

open Set Complex Filter MeasureTheory
open scoped Distributions ContDiff

/-- Parametric continuity of an interval integral $\int_{c_1}^{c_2} \Phi(t, s)\,ds$ on $[a_1, a_2]$
when $(t, s) \mapsto \Phi(t, s)$ is continuous on $[a_1, a_2] \times [c_1, c_2]$ with
$c_1 \le c_2$. -/
theorem continuousOn_intervalIntegral_of_continuousOn_prod {Φ : ℝ → ℝ → ℂ} {a₁ a₂ c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂)
    (hΦ : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Icc a₁ a₂ ×ˢ Icc c₁ c₂)) :
    ContinuousOn (fun t ↦ ∫ s in c₁..c₂, Φ t s) (Icc a₁ a₂) := by
  have huc : UniformContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Icc a₁ a₂ ×ˢ Icc c₁ c₂) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hΦ
  have hslice : ∀ t ∈ Icc a₁ a₂, ContinuousOn (fun s ↦ Φ t s) (Icc c₁ c₂) := fun t ht ↦
    hΦ.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨ht, hs⟩
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  rcases eq_or_lt_of_le hc with rfl | hlt
  · refine ⟨1, zero_lt_one, fun t _ _ ↦ ?_⟩
    simpa using hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (c₂ - c₁)))
    (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    ((hslice t ht).intervalIntegrable_of_Icc hc)
    ((hslice t₀ ht₀).intervalIntegrable_of_Icc hc)]
  have hle : ‖∫ s in c₁..c₂, (Φ t s - Φ t₀ s)‖ ≤ (ε / (2 * (c₂ - c₁))) * |c₂ - c₁| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs' : s ∈ Icc c₁ c₂ := Ioc_subset_Icc_self (by rwa [uIoc_of_le hc] at hs)
    have hd : dist (t, s) (t₀, s) < δ := by simpa [Prod.dist_eq] using hdist
    rw [← dist_eq_norm]
    exact (hδ (t, s) ⟨ht, hs'⟩ (t₀, s) ⟨ht₀, hs'⟩ hd).le
  rw [abs_of_pos (sub_pos.mpr hlt)] at hle
  have hcalc : (ε / (2 * (c₂ - c₁))) * (c₂ - c₁) = ε / 2 := by
    field_simp [(sub_pos.mpr hlt).ne']
  linarith

/-- Two-dimensional uniform midpoint Riemann sum of
$\Phi : \mathbb{R} \to \mathbb{R} \to \mathbb{C}$ on $[a, b] \times [a, b]$ with $M \times M$
grid cells of side length $h = (b - a) / M$. -/
@[expose]
noncomputable def midpointRiemannSum2D (Φ : ℝ → ℝ → ℂ) (a b : ℝ) (M : ℕ) : ℂ :=
  ∑ j : Fin M, ∑ k : Fin M,
    ((((b - a) / (M : ℝ) : ℝ) : ℂ) ^ 2) *
      Φ (a + ((j : ℝ) + 1 / 2) * ((b - a) / (M : ℝ)))
        (a + ((k : ℝ) + 1 / 2) * ((b - a) / (M : ℝ)))

/-- Definitional unfolding of `midpointRiemannSum2D`. -/
theorem midpointRiemannSum2D_apply (Φ : ℝ → ℝ → ℂ) (a b : ℝ) (M : ℕ) :
    midpointRiemannSum2D Φ a b M =
      ∑ j : Fin M, ∑ k : Fin M,
        ((((b - a) / (M : ℝ) : ℝ) : ℂ) ^ 2) *
          Φ (a + ((j : ℝ) + 1 / 2) * ((b - a) / (M : ℝ)))
            (a + ((k : ℝ) + 1 / 2) * ((b - a) / (M : ℝ))) :=
  rfl

/-- Unfolding lemma for `midpointRiemannSum2D`. -/
lemma midpointRiemannSum2D_def (Φ : ℝ → ℝ → ℂ) (a b : ℝ) (M : ℕ) :
    midpointRiemannSum2D Φ a b M =
      ∑ j : Fin M, ∑ k : Fin M,
        ((((b - a) / (M : ℝ) : ℝ) : ℂ) ^ 2) *
          Φ (a + ((j : ℝ) + 1 / 2) * ((b - a) / (M : ℝ)))
            (a + ((k : ℝ) + 1 / 2) * ((b - a) / (M : ℝ))) :=
  rfl

/-- Quantitative two-dimensional midpoint Riemann-sum error bound on $[a, b] \times [a, b]$:
if $a < b$, $M \ge 1$, $h = (b - a)/M$, and $\|\Phi(p) - \Phi(q)\| \le \eta$ whenever
$p, q \in [a, b]^2$ satisfy $\max(|p_1 - q_1|, |p_2 - q_2|) \le h / 2$, then
`midpointRiemannSum2D` differs from $\int_a^b \int_a^b \Phi(t, s)\,ds\,dt$ by at most
$(b - a)^2 \eta$. -/
theorem norm_midpoint_grid_double_integral_sub_le {Φ : ℝ → ℝ → ℂ} {a b η : ℝ} (hlt : a < b)
    (hΦ : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Icc a b ×ˢ Icc a b))
    {M : ℕ} (hM : 0 < M)
    (hosc : ∀ p ∈ Icc a b ×ˢ Icc a b, ∀ q ∈ Icc a b ×ˢ Icc a b,
      dist p q ≤ ((b - a) / (M : ℝ)) / 2 → ‖Φ p.1 p.2 - Φ q.1 q.2‖ ≤ η) :
    ‖midpointRiemannSum2D Φ a b M - ∫ t in a..b, ∫ s in a..b, Φ t s‖ ≤ (b - a) ^ 2 * η := by
  rw [midpointRiemannSum2D_apply]
  let h : ℝ := (b - a) / (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) hM_pos
  have hcont_slice : ∀ t ∈ Icc a b, ContinuousOn (fun s ↦ Φ t s) (Icc a b) := fun t ht ↦
    hΦ.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨ht, hs⟩
  have hcont_outer : ContinuousOn (fun t ↦ ∫ s in a..b, Φ t s) (Icc a b) :=
    continuousOn_intervalIntegral_of_continuousOn_prod hlt.le hΦ
  let x : ℕ → ℝ := fun m ↦ a + (m : ℝ) * h
  let mid : ℕ → ℝ := fun m ↦ a + ((m : ℝ) + 1 / 2) * h
  have hx0 : x 0 = a := by simp [x]
  have hxM : x M = b := by dsimp [x, h]; rw [mul_div_cancel₀ _ hM_pos.ne', add_sub_cancel]
  have hx_le : ∀ m, x m ≤ x (m + 1) := fun m ↦ by dsimp [x]; push_cast; linarith
  have hlen : ∀ m, x (m + 1) - x m = h := fun m ↦ by dsimp [x]; push_cast; ring
  have hx_mem : ∀ m ≤ M, x m ∈ Icc a b := fun m hm ↦ by
    have hmul : (m : ℝ) * h ≤ b - a := by
      dsimp [h]; rw [← mul_div_assoc, div_le_iff₀ hM_pos]
      nlinarith [show (m : ℝ) ≤ M from Nat.cast_le.mpr hm]
    exact ⟨by dsimp [x]; nlinarith [Nat.cast_nonneg (α := ℝ) m], by dsimp [x]; linarith⟩
  have hsub_Icc : ∀ m < M, Icc (x m) (x (m + 1)) ⊆ Icc a b := fun m hm z hz ↦
    ⟨(hx_mem m hm.le).1.trans hz.1, hz.2.trans (hx_mem (m + 1) hm).2⟩
  have hcell_mid : ∀ m < M, mid m ∈ Icc a b ∧
      ∀ z ∈ Icc (x m) (x (m + 1)), |mid m - z| ≤ h / 2 := by
    intro m hm
    have hm1 : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hm
    have hmul : ((m : ℝ) + 1 / 2) * h ≤ b - a := by
      dsimp [h]; rw [← mul_div_assoc, div_le_iff₀ hM_pos]; nlinarith
    have h0 : 0 ≤ ((m : ℝ) + 1 / 2) * h := mul_nonneg (by positivity) hh_pos.le
    refine ⟨⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩, fun z ⟨hz1, hz2⟩ ↦ ?_⟩
    dsimp [x, mid] at hz1 hz2 ⊢
    push_cast at hz2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcont_cell : ∀ k < M, ContinuousOn (fun t ↦ ∫ s in x k..x (k + 1), Φ t s) (Icc a b) :=
    fun k hk ↦ continuousOn_intervalIntegral_of_continuousOn_prod (hx_le k)
      (hΦ.mono (prod_mono Subset.rfl (hsub_Icc k hk)))
  have hsplit_outer : (∫ t in a..b, ∫ s in a..b, Φ t s) =
      ∑ j ∈ Finset.range M, ∫ t in x j..x (j + 1), ∫ s in a..b, Φ t s := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t ↦ ∫ s in a..b, Φ t s) (a := x) (n := M) (μ := volume) fun j hj ↦
        (hcont_outer.mono
          (by rw [uIcc_of_le (hx_le j)]; exact hsub_Icc j hj)).intervalIntegrable (μ := volume)
    rwa [hx0, hxM, eq_comm] at hsum
  have hsplit_inner : ∀ t ∈ Icc a b, (∫ s in a..b, Φ t s) =
      ∑ k ∈ Finset.range M, ∫ s in x k..x (k + 1), Φ t s := fun t ht ↦ by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun s ↦ Φ t s) (a := x) (n := M) (μ := volume) fun k hk ↦
        ((hcont_slice t ht).mono
          (by rw [uIcc_of_le (hx_le k)]; exact hsub_Icc k hk)).intervalIntegrable (μ := volume)
    rwa [hx0, hxM, eq_comm] at hsum
  have hsum_eq : (∑ j : Fin M, ∑ k : Fin M, ((h : ℂ) ^ 2) * Φ (mid j) (mid k)) =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
        ∫ t in x j..x (j + 1), ∫ s in x k..x (k + 1), Φ (mid j) (mid k) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ k : Fin M, ((h : ℂ) ^ 2) * Φ (mid j) (mid k)) M]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((h : ℂ) ^ 2) * Φ (mid j) (mid k)) M]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [intervalIntegral.integral_const, hlen, sq, mul_assoc, real_smul]
  dsimp only [h, mid] at hsum_eq
  rw [hsum_eq, hsplit_outer, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range M,
      ‖(∑ k ∈ Finset.range M, ∫ t in x j..x (j + 1), ∫ s in x k..x (k + 1), Φ (mid j) (mid k)) -
        ∫ t in x j..x (j + 1), ∫ s in a..b, Φ t s‖ ≤ (M : ℝ) * (h ^ 2 * η) := by
    intro j hj
    have hj_lt : j < M := Finset.mem_range.mp hj
    have hint_eq : (∫ t in x j..x (j + 1), ∫ s in a..b, Φ t s) =
        ∑ k ∈ Finset.range M, ∫ t in x j..x (j + 1), ∫ s in x k..x (k + 1), Φ t s := by
      have hcongr : EqOn (fun t ↦ ∫ s in a..b, Φ t s)
          (fun t ↦ ∑ k ∈ Finset.range M, ∫ s in x k..x (k + 1), Φ t s)
          (uIcc (x j) (x (j + 1))) := by
        rw [uIcc_of_le (hx_le j)]
        exact fun t ht ↦ hsplit_inner t (hsub_Icc j hj_lt ht)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum]
      exact fun k hk ↦ ((hcont_cell k (Finset.mem_range.mp hk)).mono
        (by rw [uIcc_of_le (hx_le j)]; exact hsub_Icc j hj_lt)).intervalIntegrable (μ := volume)
    rw [hint_eq, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ h ^ 2 * η) fun k hk ↦ ?_).trans (by simp [nsmul_eq_mul]))
    have hk_lt : k < M := Finset.mem_range.mp hk
    rw [← intervalIntegral.integral_sub intervalIntegrable_const
      (((hcont_cell k hk_lt).mono
        (by rw [uIcc_of_le (hx_le j)]; exact hsub_Icc j hj_lt)).intervalIntegrable (μ := volume))]
    have houter_bnd : ‖∫ t in x j..x (j + 1),
        ((∫ s in x k..x (k + 1), Φ (mid j) (mid k)) - ∫ s in x k..x (k + 1), Φ t s)‖ ≤
        (h * η) * |x (j + 1) - x j| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      have ht_Icc : t ∈ Icc (x j) (x (j + 1)) :=
        Ioc_subset_Icc_self (by rwa [uIoc_of_le (hx_le j)] at ht)
      have ht_ab : t ∈ Icc a b := hsub_Icc j hj_lt ht_Icc
      rw [← intervalIntegral.integral_sub intervalIntegrable_const
        (((hcont_slice t ht_ab).mono
          (by rw [uIcc_of_le (hx_le k)]; exact hsub_Icc k hk_lt)).intervalIntegrable (μ := volume))]
      have hinner_bnd : ‖∫ s in x k..x (k + 1), (Φ (mid j) (mid k) - Φ t s)‖ ≤
          η * |x (k + 1) - x k| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        have hs_Icc : s ∈ Icc (x k) (x (k + 1)) :=
          Ioc_subset_Icc_self (by rwa [uIoc_of_le (hx_le k)] at hs)
        have hd : dist (mid j, mid k) (t, s) ≤ h / 2 := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_le ((hcell_mid j hj_lt).2 t ht_Icc) ((hcell_mid k hk_lt).2 s hs_Icc)
        exact hosc (mid j, mid k) ⟨(hcell_mid j hj_lt).1, (hcell_mid k hk_lt).1⟩
          (t, s) ⟨ht_ab, hsub_Icc k hk_lt hs_Icc⟩ hd
      rwa [hlen k, abs_of_pos hh_pos, mul_comm] at hinner_bnd
    rw [hlen j, abs_of_pos hh_pos] at houter_bnd
    linarith [show (h * η) * h = h ^ 2 * η by ring]
  have hsum_le : ‖∑ j ∈ Finset.range M,
      ((∑ k ∈ Finset.range M, ∫ t in x j..x (j + 1), ∫ s in x k..x (k + 1), Φ (mid j) (mid k)) -
        ∫ t in x j..x (j + 1), ∫ s in a..b, Φ t s)‖ ≤ (M : ℝ) * ((M : ℝ) * (h ^ 2 * η)) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (by simp [nsmul_eq_mul]))
  have hsimp : (M : ℝ) * ((M : ℝ) * (h ^ 2 * η)) = (b - a) ^ 2 * η := by
    dsimp [h]
    rw [div_pow, ← mul_assoc, mul_comm (M : ℝ), mul_assoc]
    have hM2 : ((M : ℝ) * (M : ℝ)) * ((b - a) ^ 2 / (M : ℝ) ^ 2) = (b - a) ^ 2 := by
      rw [← sq, mul_div_cancel₀ _ (pow_ne_zero 2 hM_pos.ne')]
    rw [← mul_assoc ((M : ℝ)), ← mul_assoc ((M : ℝ) * (M : ℝ)), hM2]
  rwa [hsimp] at hsum_le

/-- Uniform two-dimensional midpoint Riemann-sum convergence on $[a, b] \times [a, b]$: for any
continuous $\Phi : \mathbb{R} \to \mathbb{R} \to \mathbb{C}$ on $[a, b] \times [a, b]$ with
$a \le b$, `midpointRiemannSum2D` at $(\Phi, a, b, N + 1)$ converges to
$\int_a^b \int_a^b \Phi(t, s)\, ds\, dt$ as $N \to \infty$. -/
theorem tendsto_midpoint_riemann_sum_double_integral {Φ : ℝ → ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hΦ : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Icc a b ×ˢ Icc a b)) :
    Tendsto (fun N : ℕ ↦ midpointRiemannSum2D Φ a b (N + 1))
      atTop (nhds (∫ t in a..b, ∫ s in a..b, Φ t s)) := by
  have huc : UniformContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Icc a b ×ˢ Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hΦ
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine Eventually.of_forall fun N ↦ ?_
    simpa [midpointRiemannSum2D_apply, sub_self] using hε
  have harea_pos : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlt)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (b - a) ^ 2))
    (div_pos hε (mul_pos zero_lt_two harea_pos))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rw [dist_eq_norm]
  have hM_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hh_lt_δ : (b - a) / ((N + 1 : ℕ) : ℝ) < δ := by
    rw [div_lt_iff₀ hM_pos]
    have hlt1 : b - a < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN₀
    have hle1 : (N₀ : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_of_le hN)
    nlinarith
  have hh_pos : 0 < (b - a) / ((N + 1 : ℕ) : ℝ) := div_pos (sub_pos.mpr hlt) hM_pos
  have hbnd := norm_midpoint_grid_double_integral_sub_le hlt hΦ (Nat.succ_pos N)
    (η := ε / (2 * (b - a) ^ 2)) fun p hp q hq hd ↦ by
      rw [← dist_eq_norm]
      exact (hδ p hp q hq (hd.trans_lt (by linarith))).le
  have hprod : (b - a) ^ 2 * (ε / (2 * (b - a) ^ 2)) = ε / 2 := by
    rw [← mul_div_assoc, div_eq_iff (mul_ne_zero two_ne_zero harea_pos.ne')]
    ring
  linarith

/-- Unshifted two-dimensional midpoint Riemann-sum convergence: for any continuous
$\Phi : \mathbb{R} \to \mathbb{R} \to \mathbb{C}$ on $[a, b] \times [a, b]$ with $a \le b$,
`midpointRiemannSum2D` at $(\Phi, a, b, m)$ converges to $\int_a^b \int_a^b \Phi(t, s)\,ds\,dt$
as $m \to \infty$. -/
theorem tendsto_midpointRiemannSum2D {Φ : ℝ → ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hΦ : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Icc a b ×ˢ Icc a b)) :
    Tendsto (midpointRiemannSum2D Φ a b) atTop (nhds (∫ t in a..b, ∫ s in a..b, Φ t s)) :=
  (tendsto_add_atTop_iff_nat 1).mp (tendsto_midpoint_riemann_sum_double_integral hab hΦ)

/-- Reduction of a double integral over $(0, \infty) \times (0, \infty)$ to $[a, b] \times [a, b]$
when $0 < a \le b$ and $\Phi(t, s) = 0$ whenever $t \notin [a, b]$ or $s \notin [a, b]$. -/
theorem setIntegral_Ioi_double_eq_intervalIntegral {Φ : ℝ → ℝ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hΦ_out : ∀ t s, t ∉ Icc a b ∨ s ∉ Icc a b → Φ t s = 0) :
    (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), Φ t s) =
      ∫ t in a..b, ∫ s in a..b, Φ t s := by
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun s hs ↦ ha.trans_le hs.1
  have hinner_eq : ∀ t : ℝ, (∫ s in Ioi (0 : ℝ), Φ t s) = ∫ s in a..b, Φ t s := by
    intro t
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    calc (∫ s in Ioi (0 : ℝ), Φ t s)
      _ = ∫ s, Φ t s := setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
        hΦ_out t s (Or.inr fun hm ↦ hs (hsub hm))
      _ = ∫ s in Icc a b, Φ t s := (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
        hΦ_out t s (Or.inr hs)).symm
  simp_rw [hinner_eq]
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have houter_zero : ∀ t ∉ Icc a b, (∫ s in a..b, Φ t s) = 0 := fun t ht ↦ by
    have hzero : (fun s ↦ Φ t s) = 0 := funext fun s ↦ hΦ_out t s (Or.inl ht)
    simp [hzero]
  calc (∫ t in Ioi (0 : ℝ), ∫ s in a..b, Φ t s)
    _ = ∫ t, ∫ s in a..b, Φ t s :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
        houter_zero t fun hm ↦ ht (hsub hm)
    _ = ∫ t in Icc a b, ∫ s in a..b, Φ t s :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero houter_zero).symm

/-- Approximation of the double Hankel integral $\int_{(0, \infty)} \int_{(0, \infty)}
f(t + s) u(t) \overline{u(s)}\,ds\,dt$ by discrete Hermitian Hankel sums at positive nodes for any
continuous $f$ on $(0, \infty)$ and continuous compactly supported $u$ on $(0, \infty)$. -/
theorem exists_tendsto_hankel_sum_double_integral {f : ℝ → ℂ}
    (hcont : ContinuousOn f (Ioi (0 : ℝ)))
    {u : ℝ → ℂ} (hu_cont : Continuous u) (hu_supp : HasCompactSupport u)
    (hu_pos : tsupport u ⊆ Ioi (0 : ℝ)) :
    ∃ (M : ℕ → ℕ) (pts : ∀ n, Fin (M n) → ℝ) (vec : ∀ n, Fin (M n) → ℂ),
      (∀ n j, 0 < pts n j) ∧
        Tendsto (fun n ↦ ∑ j, ∑ k, f (pts n j + pts n k) * vec n j * star (vec n k))
          atTop (nhds (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s))) := by
  by_cases hempty : tsupport u = ∅
  · have hu0 : u = 0 := funext fun x ↦ image_eq_zero_of_notMem_tsupport (by simp [hempty])
    refine ⟨fun _ ↦ 0, fun _ ↦ Fin.elim0, fun _ ↦ Fin.elim0, fun _ j ↦ Fin.elim0 j, ?_⟩
    simp [hu0]
  obtain ⟨x₀, hx₀⟩ := Set.ne_empty_iff_nonempty.mp hempty
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := hu_supp.isCompact.exists_isLeast ⟨x₀, hx₀⟩
  obtain ⟨b₀, hb₀_mem, hb₀_max⟩ := hu_supp.isCompact.exists_isGreatest ⟨x₀, hx₀⟩
  have ha₀_pos : 0 < a₀ := hu_pos ha₀_mem
  have ha₀_le_b₀ : a₀ ≤ b₀ := ha₀_min hb₀_mem
  let a : ℝ := a₀
  let b : ℝ := b₀ + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hu_out : ∀ x ∉ Icc a b, u x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦
      hx ⟨ha₀_min hmem, (hb₀_max hmem).trans (by dsimp [b]; linarith)⟩
  let Φ : ℝ → ℝ → ℂ := fun t s ↦ f (t + s) * u t * star (u s)
  have hΦ_out : ∀ t s, t ∉ Icc a b ∨ s ∉ Icc a b → Φ t s = 0 := by
    rintro t s (ht | hs) <;> simp [Φ, hu_out _ ‹_›]
  have hΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Icc a b ×ˢ Icc a b) := by
    have hf_add : ContinuousOn (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) (Icc a b ×ˢ Icc a b) :=
      hcont.comp (continuous_fst.add continuous_snd).continuousOn fun p hp ↦
        add_pos (ha₀_pos.trans_le hp.1.1) (ha₀_pos.trans_le hp.2.1)
    exact (hf_add.mul (hu_cont.comp continuous_fst).continuousOn).mul
      (continuous_star.comp (hu_cont.comp continuous_snd)).continuousOn
  rw [setIntegral_Ioi_double_eq_intervalIntegral ha₀_pos hab hΦ_out]
  let hstep : ℕ → ℝ := fun n ↦ (b - a) / ((n + 1 : ℕ) : ℝ)
  let pts : ∀ n, Fin (n + 1) → ℝ := fun n j ↦ a + ((j : ℝ) + 1 / 2) * hstep n
  let vec : ∀ n, Fin (n + 1) → ℂ := fun n j ↦ (hstep n : ℂ) * u (pts n j)
  refine ⟨fun n ↦ n + 1, pts, vec, fun n j ↦ ?_, ?_⟩
  · have hh_nn : 0 ≤ hstep n := div_nonneg (sub_nonneg.mpr hab) (by positivity)
    exact add_pos_of_pos_of_nonneg ha₀_pos (by positivity)
  · refine (tendsto_midpoint_riemann_sum_double_integral hab hΦ_cont).congr fun n ↦ ?_
    rw [midpointRiemannSum2D_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [hstep, pts, Φ, vec]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring

/-- Vanishing imaginary part of the double Hankel integral
$\int_{(0, \infty)} \int_{(0, \infty)} f(t + s) u(t) \overline{u(s)}\,ds\,dt$ for $f$ continuous
and exponentially convex on $(0, \infty)$ and $u$ continuous with compact support in
$(0, \infty)$. -/
theorem IsExponentiallyConvexOnIoi.integral_hankel_im_eq_zero {f : ℝ → ℂ}
    (hcont : ContinuousOn f (Ioi (0 : ℝ))) (hf : IsExponentiallyConvexOnIoi f)
    {u : ℝ → ℂ} (hu_cont : Continuous u) (hu_supp : HasCompactSupport u)
    (hu_pos : tsupport u ⊆ Ioi (0 : ℝ)) :
    (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s)).im = 0 := by
  obtain ⟨M, pts, vec, hpts, htend⟩ :=
    exists_tendsto_hankel_sum_double_integral hcont hu_cont hu_supp hu_pos
  exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp htend)
    (tendsto_const_nhds.congr fun n ↦ ((hf (M n) (pts n) (hpts n) (vec n)).1).symm)

/-- Nonnegative real part of the double Hankel integral
$\int_{(0, \infty)} \int_{(0, \infty)} f(t + s) u(t) \overline{u(s)}\,ds\,dt$ for $f$ continuous
and exponentially convex on $(0, \infty)$ and $u$ continuous with compact support in
$(0, \infty)$. -/
theorem IsExponentiallyConvexOnIoi.integral_hankel_re_nonneg {f : ℝ → ℂ}
    (hcont : ContinuousOn f (Ioi (0 : ℝ))) (hf : IsExponentiallyConvexOnIoi f)
    {u : ℝ → ℂ} (hu_cont : Continuous u) (hu_supp : HasCompactSupport u)
    (hu_pos : tsupport u ⊆ Ioi (0 : ℝ)) :
    0 ≤ (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s)).re := by
  obtain ⟨M, pts, vec, hpts, htend⟩ :=
    exists_tendsto_hankel_sum_double_integral hcont hu_cont hu_supp hu_pos
  exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp htend)
    (Eventually.of_forall fun n ↦ (hf (M n) (pts n) (hpts n) (vec n)).2)

/-- Affine change of variables for a shifted rescaled profile: for any
$G : \mathbb{R} \to \mathbb{C}$, $\psi : \mathbb{R} \to \mathbb{R}$, $t_0 \in \mathbb{R}$, and
$\varepsilon > 0$,
$\int_{\mathbb{R}} G(x) \, \varepsilon^{-1}\psi((x - t_0)/\varepsilon)\, dx =
\int_{\mathbb{R}} G(t_0 + \varepsilon u) \psi(u)\, du$. -/
theorem integral_mul_rescaled_shift_eq (G : ℝ → ℂ) (ψ : ℝ → ℝ) (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ x : ℝ, G x * ((ε⁻¹ * ψ ((x - t₀) / ε) : ℝ) : ℂ)) =
      ∫ u : ℝ, G (t₀ + ε * u) * (ψ u : ℂ) := by
  have hrew : (fun x : ℝ ↦ G x * ((ε⁻¹ * ψ ((x - t₀) / ε) : ℝ) : ℂ)) =
      fun x : ℝ ↦ ε⁻¹ • (G x * (ψ ((x - t₀) / ε) : ℂ)) := by
    ext x
    simp [Complex.real_smul]
    ring
  rw [hrew, integral_smul]
  have h1 : (∫ x : ℝ, G x * (ψ ((x - t₀) / ε) : ℂ)) =
      ∫ y : ℝ, G (t₀ + y) * (ψ (y / ε) : ℂ) := by
    rw [← integral_add_right_eq_self (fun y : ℝ ↦ G (t₀ + y) * (ψ (y / ε) : ℂ)) (-t₀)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hxt : t₀ + (x + -t₀) = x := by ring
    have hxd : (x + -t₀) / ε = (x - t₀) / ε := by ring
    rw [hxt, hxd]
  rw [h1]
  have h2 := Measure.integral_comp_div (fun u : ℝ ↦ G (t₀ + ε * u) * (ψ u : ℂ)) ε
  simp only [abs_of_pos hε] at h2
  have hrw2 : (fun y : ℝ ↦ G (t₀ + ε * (y / ε)) * (ψ (y / ε) : ℂ)) =
      fun y : ℝ ↦ G (t₀ + y) * (ψ (y / ε) : ℂ) := by
    ext y
    rw [mul_div_cancel₀ _ hε.ne']
  rw [hrw2] at h2
  rw [h2, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]

/-- Joint continuity on $\mathbb{R} \times \mathbb{R}$ of a cutoff product kernel
$(x, y) \mapsto F(x, y) \varphi_1(x) \varphi_2(y)$ when $F$ is continuous on
$(a_1, a_2) \times (b_1, b_2)$ and $\mathrm{tsupport}\,\varphi_1 \subseteq [A_1, A_2] \subset
(a_1, a_2)$, $\mathrm{tsupport}\,\varphi_2 \subseteq [B_1, B_2] \subset (b_1, b_2)$. -/
theorem continuous_cutoff_kernel_uncurry {F : ℝ → ℝ → ℂ} {φ₁ φ₂ : ℝ → ℝ}
    {a₁ a₂ b₁ b₂ A₁ A₂ B₁ B₂ : ℝ}
    (ha1 : a₁ < A₁) (ha2 : A₂ < a₂) (hb1 : b₁ < B₁) (hb2 : B₂ < b₂)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂))
    (hφ₁_cont : Continuous φ₁) (hφ₁_supp : tsupport φ₁ ⊆ Icc A₁ A₂)
    (hφ₂_cont : Continuous φ₂) (hφ₂_supp : tsupport φ₂ ⊆ Icc B₁ B₂) :
    Continuous fun p : ℝ × ℝ ↦ F p.1 p.2 * (φ₁ p.1 : ℂ) * (φ₂ p.2 : ℂ) := by
  let K : ℝ × ℝ → ℂ := fun p ↦ F p.1 p.2 * (φ₁ p.1 : ℂ) * (φ₂ p.2 : ℂ)
  have htsupp : tsupport K ⊆ Icc A₁ A₂ ×ˢ Icc B₁ B₂ := by
    refine closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc)
    intro p hp
    have hp1 : φ₁ p.1 ≠ 0 := fun h0 ↦ hp (by simp [K, h0])
    have hp2 : φ₂ p.2 ≠ 0 := fun h0 ↦ hp (by simp [K, h0])
    exact ⟨hφ₁_supp (subset_tsupport _ hp1), hφ₂_supp (subset_tsupport _ hp2)⟩
  refine ContinuousOn.continuous_of_tsupport_subset (s := Ioo a₁ a₂ ×ˢ Ioo b₁ b₂) ?_
    (isOpen_Ioo.prod isOpen_Ioo) (htsupp.trans fun p hp ↦
      ⟨⟨ha1.trans_le hp.1.1, hp.1.2.trans_lt ha2⟩,
        ⟨hb1.trans_le hp.2.1, hp.2.2.trans_lt hb2⟩⟩)
  exact (hF.mul (Complex.continuous_ofReal.comp (hφ₁_cont.comp continuous_fst)).continuousOn).mul
    (Complex.continuous_ofReal.comp (hφ₂_cont.comp continuous_snd)).continuousOn

/-- Slice integrability in the second variable of a cutoff product kernel
$(x, y) \mapsto F(x, y) \varphi_1(x) \varphi_2(y)$. -/
theorem integrable_cutoff_kernel_snd {F : ℝ → ℝ → ℂ} {φ₁ φ₂ : ℝ → ℝ}
    {a₁ a₂ b₁ b₂ A₁ A₂ B₁ B₂ : ℝ}
    (ha1 : a₁ < A₁) (ha2 : A₂ < a₂) (hb1 : b₁ < B₁) (hb2 : B₂ < b₂)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂))
    (hφ₁_cont : Continuous φ₁) (hφ₁_supp : tsupport φ₁ ⊆ Icc A₁ A₂)
    (hφ₂_cont : Continuous φ₂) (hφ₂_supp : tsupport φ₂ ⊆ Icc B₁ B₂) (x : ℝ) :
    Integrable (fun y : ℝ ↦ F x y * (φ₁ x : ℂ) * (φ₂ y : ℂ)) volume := by
  have hK := continuous_cutoff_kernel_uncurry ha1 ha2 hb1 hb2 hF hφ₁_cont hφ₁_supp
    hφ₂_cont hφ₂_supp
  refine (hK.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := B₁) (b := B₂)) ?_
  intro y hy
  have hy2 : φ₂ y ≠ 0 := fun h0 ↦ hy (by simp [h0])
  exact hφ₂_supp (subset_tsupport _ hy2)

/-- Outer integrability of $x \mapsto \int_{\mathbb{R}} F(x, y) \varphi_1(x) \varphi_2(y)\,dy$ for
a cutoff product kernel. -/
theorem integrable_integral_cutoff_kernel_fst {F : ℝ → ℝ → ℂ} {φ₁ φ₂ : ℝ → ℝ}
    {a₁ a₂ b₁ b₂ A₁ A₂ B₁ B₂ : ℝ}
    (ha1 : a₁ < A₁) (ha2 : A₂ < a₂) (hb1 : b₁ < B₁) (hb2 : B₂ < b₂)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂))
    (hφ₁_cont : Continuous φ₁) (hφ₁_supp : tsupport φ₁ ⊆ Icc A₁ A₂)
    (hφ₂_cont : Continuous φ₂) (hφ₂_supp : tsupport φ₂ ⊆ Icc B₁ B₂) :
    Integrable (fun x : ℝ ↦ ∫ y : ℝ, F x y * (φ₁ x : ℂ) * (φ₂ y : ℂ)) volume := by
  let K : ℝ → ℝ → ℂ := fun x y ↦ F x y * (φ₁ x : ℂ) * (φ₂ y : ℂ)
  have hK : Continuous fun p : ℝ × ℝ ↦ K p.1 p.2 :=
    continuous_cutoff_kernel_uncurry ha1 ha2 hb1 hb2 hF hφ₁_cont hφ₁_supp hφ₂_cont hφ₂_supp
  let L : ℝ := min B₁ B₂ - 1
  let U : ℝ := max B₁ B₂ + 1
  have hB' : L ≤ U := by dsimp [L, U]; linarith [min_le_left B₁ B₂, le_max_left B₁ B₂]
  have heq_int : (fun x : ℝ ↦ ∫ y : ℝ, K x y) = fun x : ℝ ↦ ∫ y in L..U, K x y := by
    ext x
    rw [intervalIntegral.integral_of_le hB',
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_]
    have hy0 : φ₂ y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy
      ⟨by dsimp [L]; linarith [(hφ₂_supp hm).1, min_le_left B₁ B₂],
        by dsimp [U]; linarith [(hφ₂_supp hm).2, le_max_right B₁ B₂]⟩
    simp [K, hy0]
  rw [heq_int]
  have hcont_x : Continuous fun x : ℝ ↦ ∫ y in L..U, K x y := by
    rw [continuous_iff_continuousAt]
    intro x₀
    exact (continuousOn_intervalIntegral_of_continuousOn_prod hB'
      hK.continuousOn).continuousAt (Icc_mem_nhds (a := x₀ - 1) (b := x₀ + 1)
        (by linarith) (by linarith))
  refine hcont_x.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := A₁) (b := A₂)) ?_
  intro x hx
  have hx1 : φ₁ x ≠ 0 := fun h0 ↦ hx (by simp [K, h0])
  exact hφ₁_supp (subset_tsupport _ hx1)

/-- Two-variable approximate-identity limit at $s_0 > 0$: for $f : \mathbb{R} \to \mathbb{C}$
continuous on $(0, \infty)$ and a continuous nonnegative unit-mass bump $\psi : \mathbb{R} \to
\mathbb{R}$ supported in $[-1, 1]$,
$\int_{\mathbb{R}} \int_{\mathbb{R}} f(s_0 + \varepsilon(u + v)) \psi(u) \psi(v)\, dv\, du \to
f(s_0)$ as $\varepsilon \to 0^+$. -/
theorem tendsto_double_integral_rescaled_bump {f : ℝ → ℂ} (hcont : ContinuousOn f (Ioi (0 : ℝ)))
    {s₀ : ℝ} (hs₀ : 0 < s₀) {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_nonneg : ∀ u, 0 ≤ ψ u) (hψ_int : ∫ u : ℝ, ψ u = 1)
    (hψ_supp : tsupport ψ ⊆ Icc (-1) 1) :
    Tendsto (fun ε : ℝ ↦
      ∫ u : ℝ, ∫ v : ℝ, f (s₀ + ε * (u + v)) * (ψ u : ℂ) * (ψ v : ℂ))
      (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds (f s₀)) := by
  have hψ_comp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport _).trans hψ_supp)
  have hψ_integrable : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport hψ_comp
  have hψ_cint : (∫ u : ℝ, (ψ u : ℂ)) = 1 := by
    have hc : (∫ u : ℝ, (ψ u : ℂ)) = ((∫ u : ℝ, ψ u : ℝ) : ℂ) := by norm_cast
    rw [hc, hψ_int, Complex.ofReal_one]
  have hψ_zero : ∀ u, 1 < |u| → ψ u = 0 := fun u hu ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have h1 := abs_le.mpr (hψ_supp hm)
      linarith
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hcont s₀ hs₀ (η / 2) (half_pos hη)
  let ε₀ : ℝ := min (s₀ / 4) (δ / 3)
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_lt ↦ ?_⟩
  have hε_pos' : 0 < ε := hε_pos
  have hε_lt' : ε < ε₀ := by simpa [Real.dist_eq, abs_of_pos hε_pos'] using hε_lt
  have hε_s₀ : ε < s₀ / 4 := hε_lt'.trans_le (min_le_left _ _)
  have hε_δ : ε < δ / 3 := hε_lt'.trans_le (min_le_right _ _)
  have hconst_int : (∫ u : ℝ, ∫ v : ℝ, f s₀ * (ψ u : ℂ) * (ψ v : ℂ)) = f s₀ := by
    have hv : ∀ u : ℝ, (∫ v : ℝ, f s₀ * (ψ u : ℂ) * (ψ v : ℂ)) = f s₀ * (ψ u : ℂ) := by
      intro u
      rw [integral_const_mul, hψ_cint, mul_one]
    simp_rw [hv, integral_const_mul, hψ_cint, mul_one]
  rw [dist_eq_norm, ← hconst_int]
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f (s₀ + ε * (p.1 + p.2)))
      (Ioo (-3 / 2 : ℝ) (3 / 2) ×ˢ Ioo (-3 / 2 : ℝ) (3 / 2)) := by
    refine hcont.comp (continuous_const.add
      (continuous_const.mul (continuous_fst.add continuous_snd))).continuousOn fun p hp ↦ ?_
    rw [mem_Ioi]
    nlinarith [hp.1.1, hp.2.1]
  have hG_int : ∀ u : ℝ,
      Integrable (fun v : ℝ ↦ f (s₀ + ε * (u + v)) * (ψ u : ℂ) * (ψ v : ℂ)) volume :=
    integrable_cutoff_kernel_snd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hF_cont hψ_cont hψ_supp hψ_cont hψ_supp
  have hH_int : Integrable
      (fun u : ℝ ↦ ∫ v : ℝ, f (s₀ + ε * (u + v)) * (ψ u : ℂ) * (ψ v : ℂ)) volume :=
    integrable_integral_cutoff_kernel_fst (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hF_cont hψ_cont hψ_supp hψ_cont hψ_supp
  have hC_int : ∀ u : ℝ, Integrable (fun v : ℝ ↦ f s₀ * (ψ u : ℂ) * (ψ v : ℂ)) volume :=
    integrable_cutoff_kernel_snd (F := fun _ _ ↦ f s₀) (a₁ := -2) (a₂ := 2) (b₁ := -2) (b₂ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      continuousOn_const hψ_cont hψ_supp hψ_cont hψ_supp
  have hC_outer : Integrable (fun u : ℝ ↦ ∫ v : ℝ, f s₀ * (ψ u : ℂ) * (ψ v : ℂ)) volume :=
    integrable_integral_cutoff_kernel_fst (F := fun _ _ ↦ f s₀) (a₁ := -2) (a₂ := 2)
      (b₁ := -2) (b₂ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      continuousOn_const hψ_cont hψ_supp hψ_cont hψ_supp
  rw [← integral_sub hH_int hC_outer]
  have houter_le : ‖∫ u : ℝ, ((∫ v : ℝ, f (s₀ + ε * (u + v)) * (ψ u : ℂ) * (ψ v : ℂ)) -
      ∫ v : ℝ, f s₀ * (ψ u : ℂ) * (ψ v : ℂ))‖ ≤ ∫ u : ℝ, (η / 2) * ψ u := by
    refine norm_integral_le_of_norm_le (hψ_integrable.const_mul _) (ae_of_all _ fun u ↦ ?_)
    rw [← integral_sub (hG_int u) (hC_int u)]
    by_cases hu : 1 < |u|
    · simp [hψ_zero u hu]
    · push Not at hu
      have hinner_le : ‖∫ v : ℝ, (f (s₀ + ε * (u + v)) * (ψ u : ℂ) * (ψ v : ℂ) -
          f s₀ * (ψ u : ℂ) * (ψ v : ℂ))‖ ≤ ∫ v : ℝ, ((η / 2) * ψ u) * ψ v := by
        refine norm_integral_le_of_norm_le (hψ_integrable.const_mul _) (ae_of_all _ fun v ↦ ?_)
        by_cases hv : 1 < |v|
        · simp [hψ_zero v hv]
        · push Not at hv
          rw [show f (s₀ + ε * (u + v)) * (ψ u : ℂ) * (ψ v : ℂ) -
              f s₀ * (ψ u : ℂ) * (ψ v : ℂ) =
              (f (s₀ + ε * (u + v)) - f s₀) * (ψ u : ℂ) * (ψ v : ℂ) by ring,
            norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (hψ_nonneg u), Real.norm_of_nonneg (hψ_nonneg v)]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hψ_nonneg u))
            (hψ_nonneg v)
          have hmem_pos : s₀ + ε * (u + v) ∈ Ioi (0 : ℝ) := by
            rw [mem_Ioi]
            nlinarith [(abs_le.mp hu).1, (abs_le.mp hv).1]
          have hdist : dist (s₀ + ε * (u + v)) s₀ < δ := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hε_pos']
            have huv : |u + v| ≤ 2 := (abs_add_le u v).trans (by linarith)
            nlinarith
          rw [← dist_eq_norm]
          exact (hδ _ hmem_pos hdist).le
      rwa [integral_const_mul, hψ_int, mul_one] at hinner_le
  rw [integral_const_mul, hψ_int, mul_one] at houter_le
  linarith

/-- Expansion of the double Hankel integral of a linear combination of rescaled shifted smooth
bumps $u_\varepsilon(x) = \sum_{j = 1}^N c_j\,\varepsilon^{-1}\psi((x - t_j)/\varepsilon)$ on
$(0, \infty) \times (0, \infty)$ when $0 < \varepsilon < \frac{1}{2}\min_j t_j$. -/
theorem integral_hankel_linear_comb_rescaled_bump {f : ℝ → ℂ}
    (hcont : ContinuousOn f (Ioi (0 : ℝ)))
    {N : ℕ} (t : Fin N → ℝ) (c : Fin N → ℂ)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : tsupport ψ ⊆ Icc (-1) 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ∀ j, 2 * ε < t j) :
    ∃ u : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ),
      (∀ x, u x = ∑ j : Fin N, c j * ((ε⁻¹ * ψ ((x - t j) / ε) : ℝ) : ℂ)) ∧
        (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), f (x + y) * u x * star (u y)) =
          ∑ j : Fin N, ∑ k : Fin N, c j * star (c k) *
            ∫ p : ℝ, ∫ q : ℝ, f (t j + t k + ε * (p + q)) * (ψ p : ℂ) * (ψ q : ℂ) := by
  let ρ : Fin N → ℝ → ℝ := fun j x ↦ ε⁻¹ * ψ ((x - t j) / ε)
  have hρ_cont : ∀ j, Continuous (ρ j) := fun j ↦
    continuous_const.mul (hψ_cd.continuous.comp ((continuous_id.sub continuous_const).div_const ε))
  have hρ_supp : ∀ j, tsupport (ρ j) ⊆ Icc (t j - ε) (t j + ε) := by
    intro j
    refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
    have hψ_ne : ψ ((x - t j) / ε) ≠ 0 := fun h0 ↦ hx (by simp [ρ, h0])
    have habs : |x - t j| ≤ ε := by
      have h1 : |(x - t j) / ε| ≤ 1 := abs_le.mpr (hψ_supp (subset_tsupport _ hψ_ne))
      rwa [abs_div, abs_of_pos hε_pos, div_le_iff₀ hε_pos, one_mul] at h1
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  let u_fun : ℝ → ℂ := fun x ↦ ∑ j : Fin N, c j * (ρ j x : ℂ)
  have hu_cd : ContDiff ℝ ∞ u_fun :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (hψ_cd.comp ((contDiff_id.sub contDiff_const).div_const ε))))
  have hu_tsupp : tsupport u_fun ⊆ ⋃ j : Fin N, Icc (t j - ε) (t j + ε) := by
    refine closure_minimal (fun x hx ↦ ?_) (isCompact_iUnion fun _ ↦ isCompact_Icc).isClosed
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hρ_ne : ρ j x ≠ 0 := fun h0 ↦ hj (by simp [h0])
    exact mem_iUnion.mpr ⟨j, hρ_supp j (subset_tsupport _ hρ_ne)⟩
  have hu_comp : HasCompactSupport u_fun :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion fun _ ↦ isCompact_Icc)
      ((subset_tsupport _).trans hu_tsupp)
  have hu_Ioi : tsupport u_fun ⊆ Ioi (0 : ℝ) := fun x hx ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hu_tsupp hx)
    rw [mem_Ioi]
    linarith [hj.1, hε_lt j]
  let u_test : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ) := ⟨u_fun, hu_cd, hu_comp, hu_Ioi⟩
  refine ⟨u_test, fun _ ↦ rfl, ?_⟩
  have hzero_nonpos : ∀ x ∉ Ioi (0 : ℝ), u_fun x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hu_Ioi hmem)
  have hF_add : ∀ j k : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ f (p.1 + p.2))
        (Ioo 0 (t j + 2 * ε) ×ˢ Ioo 0 (t k + 2 * ε)) := fun j k ↦
    hcont.comp (continuous_fst.add continuous_snd).continuousOn fun p hp ↦ add_pos hp.1.1 hp.2.1
  have hjk_snd : ∀ j k : Fin N, ∀ x : ℝ,
      Integrable (fun y : ℝ ↦ f (x + y) * (ρ j x : ℂ) * (ρ k y : ℂ)) volume := fun j k ↦
    integrable_cutoff_kernel_snd (by linarith [hε_lt j]) (by linarith)
      (by linarith [hε_lt k]) (by linarith) (hF_add j k)
      (hρ_cont j) (hρ_supp j) (hρ_cont k) (hρ_supp k)
  have hjk_fst : ∀ j k : Fin N,
      Integrable (fun x : ℝ ↦ ∫ y : ℝ, f (x + y) * (ρ j x : ℂ) * (ρ k y : ℂ)) volume :=
    fun j k ↦ integrable_integral_cutoff_kernel_fst
      (by linarith [hε_lt j]) (by linarith) (by linarith [hε_lt k]) (by linarith)
      (hF_add j k) (hρ_cont j) (hρ_supp j) (hρ_cont k) (hρ_supp k)
  have hinner_whole : ∀ x : ℝ,
      (∫ y in Ioi (0 : ℝ), f (x + y) * u_fun x * star (u_fun y)) =
        ∫ y : ℝ, f (x + y) * u_fun x * star (u_fun y) := fun x ↦
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [hzero_nonpos y hy]
  have hcoe : (u_test : ℝ → ℂ) = u_fun := rfl
  simp_rw [hcoe, hinner_whole]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hzero_nonpos x hx]]
  have hinner_sum : ∀ x : ℝ,
      (∫ y : ℝ, f (x + y) * u_fun x * star (u_fun y)) =
        ∑ j : Fin N, ∑ k : Fin N, c j * star (c k) *
          ∫ y : ℝ, f (x + y) * (ρ j x : ℂ) * (ρ k y : ℂ) := by
    intro x
    have hexp : (fun y : ℝ ↦ f (x + y) * u_fun x * star (u_fun y)) =
        fun y : ℝ ↦ ∑ j : Fin N, ∑ k : Fin N, c j * star (c k) *
          (f (x + y) * (ρ j x : ℂ) * (ρ k y : ℂ)) := by
      ext y
      simp only [u_fun, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp, integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ (hjk_snd j k x).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ (hjk_snd j k x).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  simp_rw [hinner_sum]
  rw [integral_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ (hjk_fst j k).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (hjk_fst j k).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  have hstep1 : ∀ x : ℝ, (∫ y : ℝ, f (x + y) * (ρ j x : ℂ) * (ρ k y : ℂ)) =
      (∫ q : ℝ, f (x + (t k + ε * q)) * (ψ q : ℂ)) * (ρ j x : ℂ) := by
    intro x
    have hmul : (fun y : ℝ ↦ f (x + y) * (ρ j x : ℂ) * (ρ k y : ℂ)) =
        fun y : ℝ ↦ ((ρ j x : ℂ) * f (x + y)) * (ρ k y : ℂ) := by ext y; ring
    rw [hmul, integral_mul_rescaled_shift_eq (fun y ↦ (ρ j x : ℂ) * f (x + y)) ψ (t k) hε_pos]
    simp_rw [mul_assoc, integral_const_mul]
    ring
  simp_rw [hstep1]
  rw [integral_mul_rescaled_shift_eq
    (fun x ↦ ∫ q : ℝ, f (x + (t k + ε * q)) * (ψ q : ℂ)) ψ (t j) hε_pos]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only
  have harg : t j + ε * p + (t k + ε * q) = t j + t k + ε * (p + q) := by ring
  rw [harg]
  ring

private lemma exists_testFunction_hankel_tendsto {f : ℝ → ℂ}
    (hcont : ContinuousOn f (Ioi (0 : ℝ))) {N : ℕ} (t : Fin N → ℝ) (ht : ∀ j, 0 < t j)
    (c : Fin N → ℂ) :
    ∃ u : ℕ → 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ),
      ((∀ j, (c j).im = 0) → ∀ n x, (u n x).im = 0) ∧
      Tendsto (fun n : ℕ ↦
          ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), f (x + y) * u n x * star (u n y))
        atTop
        (nhds (∑ j : Fin N, ∑ k : Fin N, f (t j + t k) * c j * star (c k))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · refine ⟨fun _ ↦ 0, fun _ _ _ ↦ by simp, ?_⟩
    simp
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
  let t_min : ℝ := Finset.univ.inf' Finset.univ_nonempty t
  have ht_min_pos : 0 < t_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ ht j
  have ht_min_le : ∀ j, t_min ≤ t j := fun j ↦ Finset.inf'_le t (Finset.mem_univ j)
  let b₀ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ψ : ℝ → ℝ := b₀.normed volume
  have hψ_cd : ContDiff ℝ ∞ ψ := b₀.contDiff_normed
  have hψ_supp : tsupport ψ ⊆ Icc (-1) 1 := by
    rw [b₀.tsupport_normed_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
    exact abs_le.mp hx
  let ε : ℕ → ℝ := fun n ↦ (t_min / 4) / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ div_pos (by positivity) (by positivity)
  have hε_lt : ∀ n j, 2 * ε n < t j := fun n j ↦ by
    have hle : ε n ≤ t_min / 4 :=
      div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [ht_min_le j]
  have hε_tend : Tendsto ε atTop (nhdsWithin 0 (Ioi (0 : ℝ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hε_pos⟩
    have h0 : Tendsto (fun n : ℕ ↦ (t_min / 4) * (1 / ((n : ℝ) + 1))) atTop
        (nhds ((t_min / 4) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mul_zero] at h0
    exact h0.congr fun n ↦ by dsimp [ε]; ring
  choose u hu_app hu_int using fun n ↦
    integral_hankel_linear_comb_rescaled_bump hcont t c hψ_cd hψ_supp (hε_pos n) (hε_lt n)
  refine ⟨u, fun hc_im n x ↦ ?_, ?_⟩
  · rw [hu_app n x, Complex.im_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hc_im j]
  · have hsum_tendsto : Tendsto (fun δ : ℝ ↦
        ∑ j : Fin N, ∑ k : Fin N, c j * star (c k) *
          ∫ p : ℝ, ∫ q : ℝ, f (t j + t k + δ * (p + q)) * (ψ p : ℂ) * (ψ q : ℂ))
        (nhdsWithin 0 (Ioi (0 : ℝ)))
        (nhds (∑ j : Fin N, ∑ k : Fin N, f (t j + t k) * c j * star (c k))) := by
      have hrw : (∑ j : Fin N, ∑ k : Fin N, f (t j + t k) * c j * star (c k)) =
          ∑ j : Fin N, ∑ k : Fin N, c j * star (c k) * f (t j + t k) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrw]
      exact tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun k _ ↦
        (tendsto_double_integral_rescaled_bump hcont (add_pos (ht j) (ht k))
          hψ_cd.continuous b₀.nonneg_normed b₀.integral_normed hψ_supp).const_mul _
    exact (hsum_tendsto.comp hε_tend).congr fun n ↦ (hu_int n).symm

/-- Reverse Hankel integral positivity from smooth compactly supported test functions on
$(0, \infty)$: if $f : \mathbb{R} \to \mathbb{C}$ is continuous on $(0, \infty)$ and
$\int_{(0, \infty)} \int_{(0, \infty)} f(t + s) u(t) \overline{u(s)}\, ds\, dt$ is real and
nonnegative for every smooth test function $u \in \mathcal{D}((0, \infty), \mathbb{C})$, then $f$
satisfies `IsExponentiallyConvexOnIoi`. -/
theorem isExponentiallyConvexOnIoi_of_testFunction_hankel {f : ℝ → ℂ}
    (hcont : ContinuousOn f (Ioi (0 : ℝ)))
    (hhankel : ∀ u : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ),
      (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s)).im = 0 ∧
        0 ≤ (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s)).re) :
    IsExponentiallyConvexOnIoi f := by
  intro N t ht c
  obtain ⟨u, -, htend⟩ := exists_testFunction_hankel_tendsto hcont t ht c
  exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp htend)
    (tendsto_const_nhds.congr fun n ↦ ((hhankel (u n)).1).symm),
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp htend)
      (Eventually.of_forall fun n ↦ (hhankel (u n)).2)⟩

/-- Equivalence, for $f : \mathbb{R} \to \mathbb{C}$ continuous on $(0, \infty)$, between discrete
exponential convexity (`IsExponentiallyConvexOnIoi`) and Hermitian integral Hankel positivity
against all continuous compactly supported functions on $(0, \infty)$. -/
theorem isExponentiallyConvexOnIoi_iff_integral_hankel {f : ℝ → ℂ}
    (hcont : ContinuousOn f (Ioi (0 : ℝ))) :
    IsExponentiallyConvexOnIoi f ↔
      ∀ u : ℝ → ℂ, Continuous u → HasCompactSupport u → tsupport u ⊆ Ioi (0 : ℝ) →
        (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s)).im = 0 ∧
          0 ≤ (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s)).re :=
  ⟨fun hf _ hu_cont hu_supp hu_pos ↦
    ⟨hf.integral_hankel_im_eq_zero hcont hu_cont hu_supp hu_pos,
      hf.integral_hankel_re_nonneg hcont hu_cont hu_supp hu_pos⟩,
    fun hhankel ↦ isExponentiallyConvexOnIoi_of_testFunction_hankel hcont fun u ↦
      hhankel u u.continuous u.hasCompactSupport u.tsupport_subset⟩

/-- Equivalence, for $f : \mathbb{R} \to \mathbb{C}$ continuous on $(0, \infty)$, between discrete
exponential convexity (`IsExponentiallyConvexOnIoi`) and Hermitian integral Hankel positivity
against smooth compactly supported test functions $u \in \mathcal{D}((0, \infty), \mathbb{C})$. -/
theorem isExponentiallyConvexOnIoi_iff_testFunction_hankel {f : ℝ → ℂ}
    (hcont : ContinuousOn f (Ioi (0 : ℝ))) :
    IsExponentiallyConvexOnIoi f ↔
      ∀ u : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ),
        (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s)).im = 0 ∧
          0 ≤ (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s)).re :=
  ⟨fun hf u ↦
    ⟨hf.integral_hankel_im_eq_zero hcont u.continuous u.hasCompactSupport u.tsupport_subset,
      hf.integral_hankel_re_nonneg hcont u.continuous u.hasCompactSupport u.tsupport_subset⟩,
    isExponentiallyConvexOnIoi_of_testFunction_hankel hcont⟩

/-- Three-way characterization of exponentially convex functions on $(0, \infty)$: for any
$f : \mathbb{R} \to \mathbb{C}$ continuous on $(0, \infty)$, discrete exponential convexity
(`IsExponentiallyConvexOnIoi`), Hermitian Hankel integral positivity against continuous compactly
supported functions on $(0, \infty)$, and Hermitian Hankel integral positivity against smooth test
functions in $\mathcal{D}((0, \infty), \mathbb{C})$ are equivalent. -/
theorem tfae_isExponentiallyConvexOnIoi_hankel {f : ℝ → ℂ}
    (hcont : ContinuousOn f (Ioi (0 : ℝ))) :
    [IsExponentiallyConvexOnIoi f,
      ∀ u : ℝ → ℂ, Continuous u → HasCompactSupport u → tsupport u ⊆ Ioi (0 : ℝ) →
        (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s)).im = 0 ∧
          0 ≤ (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s)).re,
      ∀ u : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ),
        (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s)).im = 0 ∧
          0 ≤ (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s)).re].TFAE := by
  tfae_have 1 ↔ 2 := isExponentiallyConvexOnIoi_iff_integral_hankel hcont
  tfae_have 1 ↔ 3 := isExponentiallyConvexOnIoi_iff_testFunction_hankel hcont
  tfae_finish

/-- Equivalence, for a real-valued continuous function $g : \mathbb{R} \to \mathbb{R}$ on
$(0, \infty)$, between `IsRealExponentiallyConvexOnIoi` and real Hankel integral positivity
$0 \le \int_{(0, \infty)} \int_{(0, \infty)} g(t + s)\, u(t)\, u(s)\, ds\, dt$ for all continuous
compactly supported real-valued functions $u : \mathbb{R} \to \mathbb{R}$ supported in
$(0, \infty)$. -/
theorem isRealExponentiallyConvexOnIoi_iff_integral_hankel_nonneg {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Ioi (0 : ℝ))) :
    IsRealExponentiallyConvexOnIoi g ↔
      ∀ u : ℝ → ℝ, Continuous u → HasCompactSupport u → tsupport u ⊆ Ioi (0 : ℝ) →
        0 ≤ ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), g (t + s) * u t * u s := by
  have hcont_c : ContinuousOn (fun t ↦ (g t : ℂ)) (Ioi (0 : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn hcont
  have hcast_int : ∀ u : ℝ → ℝ,
      (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        (g (t + s) : ℂ) * (u t : ℂ) * star (u s : ℂ)) =
      ((∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), g (t + s) * u t * u s : ℝ) : ℂ) := by
    intro u
    have hinner : ∀ t : ℝ,
        (∫ s in Ioi (0 : ℝ), (g (t + s) : ℂ) * (u t : ℂ) * star (u s : ℂ)) =
          ((∫ s in Ioi (0 : ℝ), g (t + s) * u t * u s : ℝ) : ℂ) := by
      intro t
      have hrw : (fun s : ℝ ↦ (g (t + s) : ℂ) * (u t : ℂ) * star (u s : ℂ)) =
          fun s : ℝ ↦ ((g (t + s) * u t * u s : ℝ) : ℂ) := by
        ext s
        simp
      rw [hrw, integral_complex_ofReal]
    simp_rw [hinner, integral_complex_ofReal]
  refine ⟨fun hg u hu_cont hu_supp hu_pos ↦ ?_, fun hhankel N t ht c ↦ ?_⟩
  · have hu_c_cont : Continuous (fun x ↦ (u x : ℂ)) := Complex.continuous_ofReal.comp hu_cont
    have hu_c_supp : HasCompactSupport (fun x ↦ (u x : ℂ)) :=
      hu_supp.comp_left Complex.ofReal_zero
    have hu_c_pos : tsupport (fun x ↦ (u x : ℂ)) ⊆ Ioi (0 : ℝ) :=
      (tsupport_comp_subset Complex.ofReal_zero u).trans hu_pos
    have hre := hg.isExponentiallyConvexOnIoi_ofReal.integral_hankel_re_nonneg hcont_c
      hu_c_cont hu_c_supp hu_c_pos
    rwa [hcast_int u, Complex.ofReal_re] at hre
  · obtain ⟨u, hu_im, htend⟩ :=
      exists_testFunction_hankel_tendsto hcont_c t ht (fun j ↦ (c j : ℂ))
    have hre_nonneg : ∀ n, 0 ≤
        (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
          (g (x + y) : ℂ) * u n x * star (u n y)).re := by
      intro n
      let u_real : ℝ → ℝ := fun x ↦ (u n x).re
      have hu_eq : ∀ x, u n x = (u_real x : ℂ) := fun x ↦ by
        apply Complex.ext
        · rfl
        · simpa using hu_im (fun _ ↦ Complex.ofReal_im _) n x
      simp_rw [hu_eq, hcast_int u_real, Complex.ofReal_re]
      have hur_cont : Continuous u_real := Complex.continuous_re.comp (u n).continuous
      have hur_supp : HasCompactSupport u_real :=
        (u n).hasCompactSupport.comp_left Complex.reCLM.map_zero
      have hur_pos : tsupport u_real ⊆ Ioi (0 : ℝ) :=
        (tsupport_comp_subset Complex.reCLM.map_zero (u n)).trans (u n).tsupport_subset
      exact hhankel u_real hur_cont hur_supp hur_pos
    have hlim := ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp htend)
      (Eventually.of_forall hre_nonneg)
    have hlim_eq : (∑ j : Fin N, ∑ k : Fin N,
        (g (t j + t k) : ℂ) * (c j : ℂ) * star (c k : ℂ)).re =
        ∑ j : Fin N, ∑ k : Fin N, g (t j + t k) * c j * c k := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    rwa [hlim_eq] at hlim

end IntegralHankelPositivity
