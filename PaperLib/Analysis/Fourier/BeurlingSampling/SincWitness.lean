module

public import PaperLib.Analysis.Fourier.BeurlingSampling.LowerDensity
public import PaperLib.Analysis.Fourier.BeurlingSampling.PaleyWienerLp
public import PaperLib.Analysis.Fourier.BeurlingSampling.SubnyquistWindow
public import PaperLib.Analysis.Fourier.BeurlingSampling.ZeroReplacement

/-!
# Localized Sinc-Product Witnesses for Beurling Sampling Necessity

This module constructs the explicit band-limited witnesses in $\mathrm{PW}_B^1$ required for the
necessity direction of Beurling's sampling theorem: whenever $X \subseteq \mathbb{R}$ is uniformly
discrete and satisfies $D^-(X) < 2B$ ($B > 0$), for every $K > 0$ there exists
$f \in \mathrm{PW}_B^1$ whose entire representative satisfies
$$|f(t_0)| > K \sup_{x \in X} |f(x)|.$$

Using `Real.exists_subnyquist_window` at reduced bandwidth
$B_{\mathrm{sub}} := B - \eta_{\mathrm{gap}}$ to locate a sub-Nyquist interval $[-3L, 3L]$ with left
and right half-interval density control, we replace the zeros of $\mathrm{sinc}(2\pi B_{s_0} z)$
($B_{s_0} \in (B_{\mathrm{sub}} + \eta_{\mathrm{gap}}/4, B_{\mathrm{sub}} + \eta_{\mathrm{gap}}/2)$)
by all points of $X \cap [-3L, 3L]$ via `Real.exists_isPaleyWienerLp_replace_zero`, and damp the
tails $|x| > 3L$ by high-order $\mathrm{sinc}$ products.

## Main declarations

* `Real.exists_pw_witness_of_lowerUniformDensity_lt_two_mul`: localized $\mathrm{sinc}$-product
  witness refuting `IsPaleyWienerSamplingSet B X` whenever $D^-(X) < 2B$.

## References

* Matthias Wellershoff, *Injectivity of sampled Gabor phase retrieval in spaces with general
  integrability conditions*, arXiv:2112.10136 (2021) (source licensed under CC BY 4.0).
-/

open MeasureTheory Complex Real Set Filter Topology Metric
open scoped ENNReal FourierTransform SchwartzMap

public section
noncomputable section

namespace Real

/-! ### Localized Sinc-Product Witness for `lowerUniformDensity X < 2 * B` -/

section WitnessConstruction

private lemma exists_pw_sinc_pow {δ : ℝ} (hδ : 0 < δ) :
    ∀ m : ℕ, 1 ≤ m → ∃ g : TemperedDistribution ℝ ℂ,
      IsPaleyWienerLp ((m : ℝ) * (δ / 2)) 1 g ∧
      ∀ x : ℝ, paleyWienerRep ((m : ℝ) * (δ / 2)) 1 g (x : ℂ) =
        ((Real.sinc (Real.pi * δ * x) ^ m : ℝ) : ℂ) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨s, hs, hs_real, _⟩ := exists_isPaleyWienerLp_sinc_shift hδ 0
    refine ⟨s, by simpa using hs, fun x ↦ ?_⟩
    simpa [sub_zero] using hs_real x
  | succ k hk ih =>
    obtain ⟨gk, hgk, hgk_real⟩ := ih
    obtain ⟨s, hs, hs_real, _⟩ := exists_isPaleyWienerLp_sinc_shift hδ 0
    have hbw : ((k + 1 : ℕ) : ℝ) * (δ / 2) = (k : ℝ) * (δ / 2) + δ / 2 := by push_cast; ring
    obtain ⟨g', hg', hg'_eq⟩ := exists_isPaleyWienerLp_mul
      (by positivity : (0 : ℝ) ≤ (k : ℝ) * (δ / 2)) (by positivity : (0 : ℝ) ≤ δ / 2) hgk hs
    rw [← hbw] at hg' hg'_eq
    refine ⟨g', hg', fun x ↦ ?_⟩
    rw [hg'_eq (x : ℂ), hgk_real x, hs_real x, sub_zero, pow_succ]
    push_cast; rfl

private lemma abs_sinc_le_of_pos {u : ℝ} (hu : 0 < u) :
    |Real.sinc u| ≤ min 1 (u⁻¹) := by
  refine le_min (Real.abs_sinc_le_one u) ?_
  rw [Real.sinc_of_ne_zero hu.ne', abs_div, abs_of_pos hu, ← one_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one u) hu.le

private lemma exists_witness_parameters {B η_gap δ K : ℝ} (hB : 0 < B) (hη_gap : 0 < η_gap)
    (hδ : 0 < δ) (hK : 0 < K) :
    ∃ (η B₀ C_rat C_rem ε_len ε₀ δ_frac C_add L_min : ℝ),
      0 < η ∧ η = B / 16 ∧ 0 < B₀ ∧ B₀ = B - η ∧
      1 < C_rat ∧ C_rat = 9 / (B₀ * δ) + 1 ∧
      1 < C_rem ∧ C_rem = (2 / (B₀ * δ) + 1) * (14 / Real.pi) + 2 ∧
      0 < ε_len ∧ ε_len ≤ 1 / 100 ∧
      ε_len ≤ min η η_gap / (2000 * (B + η_gap) + 10 * B * Real.log (C_rem + 2) + 10) ∧
      ε_len ^ 2 * B + (ε_len * B) / 2 + η / 2 ≤ η ∧
      0 < ε₀ ∧ ε₀ = (ε_len ^ 2 * B) / 32 ∧
      0 < δ_frac ∧ δ_frac ≤ 1 / 4 ∧ δ_frac ≤ 1 / 14 ∧
      δ_frac ≤ min η η_gap / (100 * B * Real.log (6 * C_rat ^ 2 + 2) + 10) ∧
      0 < C_add ∧ C_add = (2 * B + 2 * ε₀) * (2 * δ / 3) + 4 ∧
      0 < L_min ∧
      max 2 (max (δ + 2) (2 / B₀ + 10)) ≤ L_min ∧
      15 / B₀ + 10 ≤ L_min ∧
      max (C_add / (ε_len ^ 2 * B * δ_frac) + 10)
        (max (48 / (ε_len * B) + 10) (100 / η_gap + 10)) ≤ L_min ∧
      (10 * ((C_add + 9) * Real.log (C_rem + 2) +
        2 * (C_add + 9) * Real.log (6 * C_rat ^ 2 + 2) +
        Real.log (2 * K + 2) + 20) / min η η_gap + 10) ≤ L_min := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let η : ℝ := B / 16
  have hη : 0 < η := by positivity
  let η_min : ℝ := min η η_gap
  have hη_min : 0 < η_min := lt_min hη hη_gap
  let B₀ : ℝ := B - η
  have hB₀ : 0 < B₀ := by dsimp only [B₀, η]; linarith
  let C_rat : ℝ := 9 / (B₀ * δ) + 1
  have hC_rat_gt1 : 1 < C_rat := by
    dsimp only [C_rat]; linarith [div_pos (by norm_num : (0 : ℝ) < 9) (mul_pos hB₀ hδ)]
  let C_rem : ℝ := (2 / (B₀ * δ) + 1) * (14 / Real.pi) + 2
  have hC_rem_gt1 : 1 < C_rem := by
    dsimp only [C_rem]; linarith [show 0 < (2 / (B₀ * δ) + 1) * (14 / Real.pi) by positivity]
  let ε_len : ℝ := min (1 / 100) (η_min / (2000 * (B + η_gap) + 10 * B * Real.log (C_rem + 2) + 10))
  have hε_len_pos : 0 < ε_len := by
    have : 0 < Real.log (C_rem + 2) := Real.log_pos (by linarith); positivity
  have hε_len_le1 : ε_len ≤ 1 / 100 := min_le_left _ _
  have hε_len_le2 : ε_len ≤ η_min / (2000 * (B + η_gap) + 10 * B * Real.log (C_rem + 2) + 10) :=
    min_le_right _ _
  have hη_sum_le : ε_len ^ 2 * B + (ε_len * B) / 2 + η / 2 ≤ η := by
    have hsq : ε_len ^ 2 ≤ ε_len := by nlinarith [hε_len_pos, hε_len_le1]
    have h1 : ε_len * B ≤ η / 200 := by
      have h2 := (le_div_iff₀ (by
        have : 0 < Real.log (C_rem + 2) := Real.log_pos (by linarith); positivity)).mp hε_len_le2
      have : 0 < Real.log (C_rem + 2) := Real.log_pos (by linarith)
      have hη_le : η_min ≤ η := min_le_left _ _
      nlinarith [hε_len_pos, hB, hη_gap]
    nlinarith [hB]
  let ε₀ : ℝ := (ε_len ^ 2 * B) / 32
  have hε₀ : 0 < ε₀ := by positivity
  let δ_frac : ℝ := min (1 / 14) (η_min / (100 * B * Real.log (6 * C_rat ^ 2 + 2) + 10))
  have hδ_frac_pos : 0 < δ_frac := by
    have : 0 < Real.log (6 * C_rat ^ 2 + 2) := Real.log_pos (by nlinarith); positivity
  have hδ_frac_le14 : δ_frac ≤ 1 / 14 := min_le_left _ _
  have hδ_frac_le : δ_frac ≤ 1 / 4 := hδ_frac_le14.trans (by norm_num)
  have hδ_frac_le2 : δ_frac ≤ η_min / (100 * B * Real.log (6 * C_rat ^ 2 + 2) + 10) :=
    min_le_right _ _
  let C_add : ℝ := (2 * B + 2 * ε₀) * (2 * δ / 3) + 4
  have hC_add_pos : 0 < C_add := by dsimp only [C_add]; positivity
  let L_min : ℝ := max (max 2 (max (δ + 2) (15 / B₀ + 10)))
    (max (max (C_add / (ε_len ^ 2 * B * δ_frac) + 10)
          (max (48 / (ε_len * B) + 10) (100 / η_gap + 10)))
      (10 * ((C_add + 9) * Real.log (C_rem + 2) +
        2 * (C_add + 9) * Real.log (6 * C_rat ^ 2 + 2) +
        Real.log (2 * K + 2) + 20) / η_min + 10))
  have hL_min_pos : 0 < L_min := by
    have : 0 < Real.log (C_rem + 2) := Real.log_pos (by linarith)
    have : 0 < Real.log (6 * C_rat ^ 2 + 2) := Real.log_pos (by nlinarith)
    have : 0 < Real.log (2 * K + 2) := Real.log_pos (by linarith); positivity
  have h15_le : 15 / B₀ + 10 ≤ L_min :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have h2_le : max 2 (max (δ + 2) (2 / B₀ + 10)) ≤ L_min := by
    refine max_le ((le_max_left _ _).trans (le_max_left _ _)) (max_le
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) ?_)
    exact (by gcongr; norm_num : 2 / B₀ + 10 ≤ 15 / B₀ + 10).trans h15_le
  exact ⟨η, B₀, C_rat, C_rem, ε_len, ε₀, δ_frac, C_add, L_min,
    hη, rfl, hB₀, rfl, hC_rat_gt1, rfl, hC_rem_gt1, rfl,
    hε_len_pos, hε_len_le1, hε_len_le2, hη_sum_le,
    hε₀, rfl, hδ_frac_pos, hδ_frac_le, hδ_frac_le14, hδ_frac_le2,
    hC_add_pos, rfl, hL_min_pos,
    h2_le, h15_le, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

private lemma same_sign_zero_step_bound
    {B B_s0 δ η η_gap B₀ C_rat ε_len ε₀ δ_frac C_add L_min L : ℝ} {K_init : ℕ}
    (hB : 0 < B) (hB_le_Bs0 : B ≤ B_s0) (hδ_pos : 0 < δ)
    (hη : 0 < η) (_hη_eq : η = B / 16) (_hη_gap_pos : 0 < η_gap)
    (hB₀ : 0 < B₀) (hB₀_eq : B₀ = B - η)
    (hC_rat_gt1 : 1 < C_rat) (hC_rat_eq : C_rat = 9 / (B₀ * δ) + 1)
    (hε_len_pos : 0 < ε_len) (hε_len_le1 : ε_len ≤ 1 / 100)
    (hε₀ : 0 < ε₀) (hε₀_eq : ε₀ = ε_len ^ 2 * B / 32)
    (hδ_frac_pos : 0 < δ_frac) (hδ_frac_le14 : δ_frac ≤ 1 / 14)
    (hL_min_15 : 15 / B₀ + 10 ≤ L_min)
    (hL_min_bd2 :
      max (C_add / (ε_len ^ 2 * B * δ_frac) + 10)
        (max (48 / (ε_len * B) + 10) (100 / η_gap + 10)) ≤ L_min)
    (hL_ge : L_min / 3 ≤ L) (hL_pos : 0 < L)
    (hK_init_def : K_init = Nat.ceil ((2 * B + 2 * ε₀) * (2 * δ_frac * (3 * L)) + C_add + 2) + 2)
    (hK_init_le : (K_init : ℝ) ≤ 14 * B * δ_frac * L + C_add + 6)
    {s xk : ℝ} (hs : s = 1 ∨ s = -1) {k : ℕ}
    (hxk_away : δ / 6 ≤ |xk|) (hsign : 0 < s * xk) (hxk_le : |xk| ≤ 3 * L)
    (hxk_sep : ((k / 3 : ℕ) : ℝ) * δ ≤ |xk|)
    (hxk_bal : K_init ≤ k → ((k + 1 : ℕ) : ℝ) ≤ (2 * B + 4 * ε₀) * |xk| + C_add)
    (hrz_bound : ((k + 1 : ℕ) : ℝ) / (2 * B_s0) ≤ (3 - ε_len) * L) :
    (if k < K_init then C_rat⁻¹ else (1 + 4 * ε_len ^ 2)⁻¹) ≤
      |xk| / (((k + 1 : ℕ) : ℝ) / (2 * B_s0)) ∧
    ∀ x : ℝ, 3 * L < |x| →
      |(1 - x / xk) / (1 - x / (s * (((k + 1 : ℕ) : ℝ) / (2 * B_s0))))| ≤
        if k < K_init then 6 * C_rat else 1 + 50 * ε_len := by
  have hB_s0_pos : 0 < B_s0 := lt_of_lt_of_le hB hB_le_Bs0
  let r_z : ℝ := ((k + 1 : ℕ) : ℝ) / (2 * B_s0)
  let zk : ℝ := s * r_z
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hr_z_pos : 0 < r_z := div_pos (by exact_mod_cast Nat.succ_pos k) (by positivity)
  have hzk_abs : |zk| = r_z := by
    dsimp only [zk]; rw [abs_mul, hs_abs, one_mul, abs_of_pos hr_z_pos]
  have hxk_abs : |xk| = s * xk := by
    rcases hs with rfl | rfl
    · simp only [one_mul] at hsign ⊢; exact abs_of_pos hsign
    · rw [abs_of_neg (by linarith only [hsign])]; ring
  have hxk_ne : xk ≠ 0 := fun h ↦ by rw [h, mul_zero] at hsign; exact lt_irrefl 0 hsign
  have hzk_ne : zk ≠ 0 := fun h ↦ by rw [h, abs_zero] at hzk_abs; linarith only [hr_z_pos, hzk_abs]
  have hzk_le : r_z ≤ (3 - ε_len) * L := hrz_bound
  have hrew : ∀ x : ℝ, 3 * L < |x| →
      |(1 - x / xk) / (1 - x / zk)| = (r_z / |xk|) * (|x - xk| / |x - zk|) := fun x hx ↦ by
    have hxz : x - zk ≠ 0 := fun h ↦ by
      have hxzk : x = zk := sub_eq_zero.mp h; rw [hxzk, hzk_abs] at hx
      nlinarith only [hx, hzk_le, hε_len_pos, hL_pos]
    have hzx : -x + zk ≠ 0 := fun h ↦ hxz (by linarith only [h])
    have hzx2 : zk - x ≠ 0 := fun h ↦ hxz (by linarith only [h])
    have h1 : (1 - x / xk) / (1 - x / zk) = (zk / xk) * ((x - xk) / (x - zk)) := by
      field_simp [hxk_ne, hzk_ne, hxz, hzx, hzx2]; ring
    rw [h1, abs_mul, abs_div, abs_div, hzk_abs]
  split_ifs with hk_small
  · have hratio1 : r_z / |xk| ≤ C_rat := by
      rw [div_le_iff₀ (abs_pos.mpr hxk_ne)]
      have hB_half : B₀ ≤ B_s0 := by rw [hB₀_eq]; linarith only [hη, hB_le_Bs0]
      rcases lt_or_ge k 3 with hk3 | hk3
      · have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hk3
        have hzk_le3 : r_z ≤ 3 / (2 * B_s0) := div_le_div_of_nonneg_right hk1_le (by positivity)
        have h1 : 3 / (2 * B_s0) ≤ C_rat * (δ / 6) := by
          have hstep1 : 3 / (2 * B_s0) ≤ 3 / (2 * B₀) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hB_half])
          have hstep2 : 3 / (2 * B₀) = (9 / (B₀ * δ)) * (δ / 6) := by
            field_simp [hB₀.ne', hδ_pos.ne']; ring
          have hstep3 : (9 / (B₀ * δ)) * (δ / 6) ≤ (9 / (B₀ * δ) + 1) * (δ / 6) := by
            nlinarith only [hδ_pos]
          rw [hC_rat_eq]; linarith only [hstep1, hstep2, hstep3]
        nlinarith only [hzk_le3, h1, hxk_away, hC_rat_gt1]
      · have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 6 * ((k / 3 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k + 1 ≤ 6 * (k / 3))
        have hzk_le_k : r_z ≤ 3 * ((k / 3 : ℕ) : ℝ) / B_s0 := by
          calc r_z ≤ (6 * ((k / 3 : ℕ) : ℝ)) / (2 * B_s0) :=
                div_le_div_of_nonneg_right hk1_le (by positivity)
            _ = 3 * ((k / 3 : ℕ) : ℝ) / B_s0 := by ring
        have h1 : 3 * ((k / 3 : ℕ) : ℝ) / B_s0 ≤ C_rat * (((k / 3 : ℕ) : ℝ) * δ) := by
          have hk3_nn : (0 : ℝ) ≤ ((k / 3 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hstep1 : 3 * ((k / 3 : ℕ) : ℝ) / B_s0 ≤ 3 * ((k / 3 : ℕ) : ℝ) / B₀ :=
            div_le_div_of_nonneg_left (by positivity) hB₀ (by linarith only [hB_half])
          have hstep2 : 3 * ((k / 3 : ℕ) : ℝ) / B₀ =
              (3 / (B₀ * δ)) * (((k / 3 : ℕ) : ℝ) * δ) := by
            field_simp [hB₀.ne', hδ_pos.ne']
          have hstep3 : (3 / (B₀ * δ)) * (((k / 3 : ℕ) : ℝ) * δ) ≤
              (9 / (B₀ * δ) + 1) * (((k / 3 : ℕ) : ℝ) * δ) := by
            have hpos_bd : 0 < 1 / (B₀ * δ) := div_pos zero_lt_one (mul_pos hB₀ hδ_pos)
            have h39 : 3 / (B₀ * δ) ≤ 9 / (B₀ * δ) + 1 := by
              linarith only [hpos_bd,
                show 3 / (B₀ * δ) = 3 * (1 / (B₀ * δ)) by ring,
                show 9 / (B₀ * δ) = 9 * (1 / (B₀ * δ)) by ring]
            exact mul_le_mul_of_nonneg_right h39 (mul_nonneg hk3_nn hδ_pos.le)
          rw [hC_rat_eq]; linarith only [hstep1, hstep2, hstep3]
        nlinarith only [hzk_le_k, h1, hxk_sep, hC_rat_gt1]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have hinv := inv_anti₀ (div_pos hr_z_pos (abs_pos.mpr hxk_ne)) hratio1; rwa [inv_div] at hinv
    · rw [hrew x hx]
      have hratio2 : |x - xk| / |x - zk| ≤ 6 := by
        have hnum : |x - xk| ≤ 2 * |x| := by
          calc |x - xk| ≤ |x| + |xk| := abs_sub x xk
            _ ≤ 2 * |x| := by linarith only [hxk_le, hx]
        have hden : |x| / 3 ≤ |x - zk| := by
          have htri : |x| ≤ |x - zk| + |zk| := by
            calc |x| = |(x - zk) + zk| := by ring_nf
              _ ≤ |x - zk| + |zk| := abs_add_le _ _
          rw [hzk_abs] at htri
          have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (K_init : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hk_small
          have hB₀_le_B : B₀ ≤ B := by rw [hB₀_eq]; linarith only [hη]
          have h15_le : 15 ≤ L_min * B₀ := (div_le_iff₀ hB₀).mp (by linarith only [hL_min_15])
          have h9_le : 9 ≤ 2 * B * L := by
            have hL3 : L_min ≤ 3 * L := by linarith only [hL_ge]
            nlinarith only [h15_le, hB₀_le_B, hL3, hB₀, hL_pos]
          have hC_le : C_add ≤ B * L := by
            have h1 : C_add / (ε_len ^ 2 * B * δ_frac) + 10 ≤ L_min :=
              (le_max_left _ _).trans hL_min_bd2
            have hden_pos : 0 < ε_len ^ 2 * B * δ_frac :=
              mul_pos (mul_pos (pow_pos hε_len_pos 2) hB) hδ_frac_pos
            have h2 : C_add ≤ L_min * (ε_len ^ 2 * B * δ_frac) :=
              (div_le_iff₀ hden_pos).mp (by linarith only [h1])
            have hsq : ε_len ^ 2 ≤ 1 := by nlinarith only [hε_len_pos, hε_len_le1]
            have hL3 : L_min ≤ 3 * L := by linarith only [hL_ge]
            have hprod : ε_len ^ 2 * B * δ_frac ≤ B * (1 / 14) := by
              calc ε_len ^ 2 * B * δ_frac ≤ 1 * B * (1 / 14) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hsq hB.le) hδ_frac_le14
                      hδ_frac_pos.le (mul_nonneg zero_le_one hB.le)
                _ = B * (1 / 14) := by ring
            calc C_add ≤ L_min * (ε_len ^ 2 * B * δ_frac) := h2
              _ ≤ (3 * L) * (B * (1 / 14)) := mul_le_mul hL3 hprod hden_pos.le (by positivity)
              _ ≤ B * L := by nlinarith only [hB, hL_pos]
          have hK_le_4BL : (K_init : ℝ) ≤ 4 * B_s0 * L := by
            have h1 : 14 * B * δ_frac * L ≤ B * L := by
              calc 14 * B * δ_frac * L = (14 * δ_frac) * (B * L) := by ring
                _ ≤ 1 * (B * L) :=
                    mul_le_mul_of_nonneg_right (by linarith only [hδ_frac_le14]) (by positivity)
                _ = B * L := one_mul _
            have h2 : (K_init : ℝ) ≤ 4 * B * L := by linarith only [hK_init_le, h1, hC_le, h9_le]
            nlinarith only [h2, hB_le_Bs0, hL_pos]
          have hr_lt : r_z ≤ 2 * L := by
            dsimp only [r_z]; rw [div_le_iff₀ (by positivity)]; linarith only [hk1_le, hK_le_4BL]
          linarith only [htri, hx, hr_lt]
        have hx_pos : 0 < |x| / 3 := div_pos (by linarith only [hx, hL_pos]) (by norm_num)
        rw [div_le_iff₀ (lt_of_lt_of_le hx_pos hden)]; linarith only [hnum, hden]
      calc (r_z / |xk|) * (|x - xk| / |x - zk|) ≤ C_rat * 6 :=
            mul_le_mul hratio1 hratio2 (by positivity) (by positivity)
        _ = 6 * C_rat := by ring
  · push Not at hk_small
    have hk1_le_xk := hxk_bal hk_small
    have hxk_ge_frac : δ_frac * (3 * L) ≤ |xk| := by
      have hK_le : ((2 * B + 2 * ε₀) * (2 * δ_frac * (3 * L)) + C_add + 2) ≤ ((k + 1 : ℕ) : ℝ) := by
        have h1 : (K_init : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_small
        rw [hK_init_def] at h1; push_cast at h1 ⊢
        linarith only [h1, Nat.le_ceil ((2 * B + 2 * ε₀) * (2 * δ_frac * (3 * L)) + C_add + 2)]
      by_contra hlt; push Not at hlt
      have hprod_lt : (2 * B + 4 * ε₀) * |xk| < (2 * B + 2 * ε₀) * (2 * δ_frac * (3 * L)) := by
        nlinarith only [hlt, hB, hε₀, hδ_frac_pos, hL_pos, abs_nonneg xk]
      linarith only [hK_le, hk1_le_xk, hprod_lt]
    have hC_add_le : C_add ≤ ε_len ^ 2 * B * |xk| := by
      have h1 : C_add / (ε_len ^ 2 * B * δ_frac) + 10 ≤ L_min := (le_max_left _ _).trans hL_min_bd2
      have hden_pos : 0 < ε_len ^ 2 * B * δ_frac :=
        mul_pos (mul_pos (pow_pos hε_len_pos 2) hB) hδ_frac_pos
      have h2 : C_add ≤ L_min * (ε_len ^ 2 * B * δ_frac) :=
        (div_le_iff₀ hden_pos).mp (by linarith only [h1])
      rw [mul_comm] at h2
      have h3 : L_min ≤ 3 * L := by linarith only [hL_ge]
      have h4 : (ε_len ^ 2 * B * δ_frac) * (3 * L) ≤ ε_len ^ 2 * B * |xk| := by
        calc (ε_len ^ 2 * B * δ_frac) * (3 * L) = (ε_len ^ 2 * B) * (δ_frac * (3 * L)) := by ring
          _ ≤ (ε_len ^ 2 * B) * |xk| := mul_le_mul_of_nonneg_left hxk_ge_frac (by positivity)
      nlinarith only [h2, h3, h4, hden_pos]
    have hrz_le_xk : r_z ≤ (1 + 4 * ε_len ^ 2) * |xk| := by
      rw [hε₀_eq] at hk1_le_xk
      have hxk_pos : 0 < |xk| := abs_pos.mpr hxk_ne
      have hnum : ((k + 1 : ℕ) : ℝ) ≤ (2 * B) * (1 + 4 * ε_len ^ 2) * |xk| := by
        have h1 : (2 * B + 4 * (ε_len ^ 2 * B / 32)) * |xk| + C_add ≤
            (2 * B + 4 * (ε_len ^ 2 * B / 32)) * |xk| + ε_len ^ 2 * B * |xk| := by
          linarith only [hC_add_le]
        have hid : (2 * B) * (1 + 4 * ε_len ^ 2) * |xk| -
            ((2 * B + 4 * (ε_len ^ 2 * B / 32)) * |xk| + ε_len ^ 2 * B * |xk|) =
            (55 / 8) * (ε_len ^ 2 * B * |xk|) := by ring
        have hpos : 0 ≤ (55 / 8) * (ε_len ^ 2 * B * |xk|) := by positivity
        linarith only [hk1_le_xk, h1, hid, hpos]
      have hB_le : 2 * B ≤ 2 * B_s0 := by nlinarith only [hB_le_Bs0]
      calc r_z = ((k + 1 : ℕ) : ℝ) / (2 * B_s0) := rfl
        _ ≤ ((k + 1 : ℕ) : ℝ) / (2 * B) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hB_le
        _ ≤ ((2 * B) * (1 + 4 * ε_len ^ 2) * |xk|) / (2 * B) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (1 + 4 * ε_len ^ 2) * |xk| := by field_simp [hB.ne']
    have hratio1 : r_z / |xk| ≤ 1 + 4 * ε_len ^ 2 :=
      (div_le_iff₀ (abs_pos.mpr hxk_ne)).mpr hrz_le_xk
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have hpos1 : 0 < r_z / |xk| := div_pos hr_z_pos (abs_pos.mpr hxk_ne)
      have hinv := inv_anti₀ hpos1 hratio1
      rwa [inv_div] at hinv
    · rw [hrew x hx]
      have hdiff : xk - zk = s * (|xk| - r_z) := by
        dsimp only [zk]; rw [hxk_abs]; linear_combination -xk * hs_sq
      rcases le_total r_z |xk| with hle | hlt
      · have hle1 : (r_z / |xk|) * (|x - xk| / |x - zk|) ≤ 1 := by
          have hxk_pos_abs : 0 < |xk| := abs_pos.mpr hxk_ne
          have hr1 : r_z / |xk| ≤ 1 := (div_le_one hxk_pos_abs).mpr hle
          have hr_lt : r_z < 3 * L := by nlinarith only [hzk_le, hε_len_pos, hL_pos]
          rcases hs with rfl | rfl
          · dsimp only [zk]; simp only [one_mul]
            have hxk_pos : 0 < xk := by linarith only [hsign]
            have hxk_abs1 : |xk| = xk := abs_of_pos hxk_pos
            rcases le_total 0 x with hx_nn | hx_neg
            · rw [abs_of_nonneg hx_nn] at hx
              have hden_pos : 0 < x - r_z := by linarith only [hx, hr_lt]
              have hnum_nn : 0 ≤ x - xk := by linarith only [hx, hxk_le, hxk_abs1]
              rw [abs_of_pos (by linarith only [hx, hxk_le, hxk_abs1] : 0 < x - xk),
                abs_of_pos hden_pos]
              have hr2 : (x - xk) / (x - r_z) ≤ 1 :=
                (div_le_one hden_pos).mpr (by linarith only [hle, hxk_abs1])
              exact (mul_le_mul hr1 hr2 (div_nonneg hnum_nn hden_pos.le) zero_le_one).trans
                (by norm_num)
            · rw [abs_of_nonpos hx_neg] at hx
              have hden_pos : 0 < -(x - r_z) := by linarith only [hx, hr_z_pos, hL_pos]
              rw [abs_of_neg (by linarith only [hx, hxk_pos, hL_pos] : x - xk < 0),
                abs_of_neg (by linarith only [hx, hr_z_pos, hL_pos] : x - r_z < 0)]
              rw [div_mul_div_comm, div_le_one (mul_pos hxk_pos_abs hden_pos), hxk_abs1]
              have hle_xk : r_z ≤ xk := hxk_abs1 ▸ hle
              have hnx : 0 ≤ -x := by linarith only [hx_neg]
              have hlin : r_z * (-x + xk) ≤ xk * (-x + r_z) := by nlinarith only [hle_xk, hnx]
              linarith only [hlin]
          · dsimp only [zk]; simp only [neg_one_mul]
            have hxk_neg : xk < 0 := by linarith only [hsign]
            have hxk_eq : xk = -|xk| := by linarith only [abs_of_neg hxk_neg]
            rcases le_total 0 x with hx_nn | hx_neg
            · rw [abs_of_nonneg hx_nn] at hx
              have hden_pos : 0 < x - -r_z := by linarith only [hx, hr_z_pos, hL_pos]
              rw [abs_of_pos (by linarith only [hx, hxk_neg, hL_pos] : 0 < x - xk),
                abs_of_pos hden_pos]
              rw [div_mul_div_comm, div_le_one (mul_pos hxk_pos_abs hden_pos), hxk_eq,
                abs_neg, abs_abs]
              have hlin : r_z * (x + |xk|) ≤ |xk| * (x + r_z) := by nlinarith only [hle, hx_nn]
              linarith only [hlin]
            · rw [abs_of_nonpos hx_neg] at hx
              have hden_pos : 0 < -(x - -r_z) := by linarith only [hx, hr_lt]
              have hnum_nn : 0 ≤ -(x - xk) := by linarith only [hx, hxk_le, hxk_eq]
              rw [abs_of_neg (by linarith only [hx, hxk_le, hxk_eq] : x - xk < 0),
                abs_of_neg (by linarith only [hx, hr_lt] : x - -r_z < 0)]
              have hr2 : -(x - xk) / -(x - -r_z) ≤ 1 :=
                (div_le_one hden_pos).mpr (by linarith only [hle, hxk_eq])
              exact (mul_le_mul hr1 hr2 (div_nonneg hnum_nn hden_pos.le) zero_le_one).trans
                (by norm_num)
        calc (r_z / |xk|) * (|x - xk| / |x - zk|) ≤ 1 := hle1
          _ ≤ 1 + 50 * ε_len := by linarith only [hε_len_pos]
      · have hratio2 : |x - xk| / |x - zk| ≤ 1 + 36 * ε_len := by
          have hdiff_abs : |xk - zk| ≤ 12 * ε_len ^ 2 * L := by
            rw [hdiff, abs_mul, hs_abs, one_mul, abs_of_nonpos (by linarith only [hlt])]
            nlinarith only [hrz_le_xk, hxk_le, hε_len_pos]
          have hden_ge : ε_len * L ≤ |x - zk| := by
            have htri : |x| ≤ |x - zk| + |zk| := by
              calc |x| = |(x - zk) + zk| := by ring_nf
                _ ≤ |x - zk| + |zk| := abs_add_le _ _
            rw [hzk_abs] at htri; linarith only [htri, hx, hzk_le]
          have htri_num : |x - xk| ≤ |x - zk| + |xk - zk| := by
            calc |x - xk| = |(x - zk) + (zk - xk)| := by ring_nf
              _ ≤ |x - zk| + |zk - xk| := abs_add_le _ _
              _ = |x - zk| + |xk - zk| := by rw [abs_sub_comm zk xk]
          have hden_pos : 0 < |x - zk| := lt_of_lt_of_le (by positivity) hden_ge
          rw [div_le_iff₀ hden_pos]
          have hmul_le : |xk - zk| ≤ 36 * ε_len * |x - zk| := by
            calc |xk - zk| ≤ 12 * ε_len ^ 2 * L := hdiff_abs
              _ ≤ 36 * ε_len * (ε_len * L) := by nlinarith only [hε_len_pos, hL_pos]
              _ ≤ 36 * ε_len * |x - zk| := mul_le_mul_of_nonneg_left hden_ge (by positivity)
          linarith only [htri_num, hmul_le]
        have hprod : (1 + 4 * ε_len ^ 2) * (1 + 36 * ε_len) ≤ 1 + 50 * ε_len := by
          have hsq : ε_len ^ 2 ≤ ε_len / 100 := by nlinarith only [hε_len_pos, hε_len_le1]
          have hcu : ε_len ^ 3 ≤ ε_len / 100 := by nlinarith only [hε_len_pos, hε_len_le1, hsq]
          nlinarith only [hε_len_pos, hε_len_le1, hsq, hcu]
        calc (r_z / |xk|) * (|x - xk| / |x - zk|)
            ≤ (1 + 4 * ε_len ^ 2) * (1 + 36 * ε_len) :=
              mul_le_mul hratio1 hratio2 (by positivity) (by positivity)
          _ ≤ 1 + 50 * ε_len := hprod

private lemma prefix_count_le_of_sorted_pos {X' : Set ℝ} {δ : ℝ}
    (hX'_ud : Metric.IsUniformlyDiscreteWith δ X')
    {xs : List ℝ} (hsorted : xs.Pairwise (fun a b ↦ |a| ≤ |b|)) (hnodup : xs.Nodup)
    (hmem : ∀ u ∈ xs, u ∈ X' ∧ 0 < u) {k : ℕ} (hk : k < xs.length) :
    ((k + 1 : ℕ) : ℝ) ≤ ((X' ∩ Ioc 0 (xs[k]'hk)).ncard : ℝ) := by
  classical
  let pref : Finset ℝ := (Finset.range (k + 1)).image fun j ↦
    if hj : j < xs.length then xs[j]'hj else 0
  have hsub : (pref : Set ℝ) ⊆ X' ∩ Ioc 0 (xs[k]'hk) := by
    intro y hy; obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    have hj_lt : j < xs.length := Nat.lt_of_le_of_lt hj_le hk
    rw [dite_eq_left hj_lt]
    have hm := hmem (xs[j]'hj_lt) (List.getElem_mem hj_lt)
    have hle : xs[j]'hj_lt ≤ xs[k]'hk := by
      rcases eq_or_lt_of_le hj_le with rfl | hlt_jk
      · exact le_rfl
      · have := hsorted.rel_get_of_lt (a := ⟨j, hj_lt⟩) (b := ⟨k, hk⟩) hlt_jk
        simp only [List.get_eq_getElem] at this
        rwa [abs_of_pos hm.2, abs_of_pos (hmem _ (List.getElem_mem hk)).2] at this
    exact ⟨hm.1, hm.2, hle⟩
  have hcard : pref.card = k + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ heq
    have hj₁_lt : j₁ < xs.length :=
      Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)) hk
    have hj₂_lt : j₂ < xs.length :=
      Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)) hk
    dsimp only at heq
    rw [dite_eq_left hj₁_lt, dite_eq_left hj₂_lt] at heq
    exact (List.Nodup.getElem_inj_iff hnodup).mp heq
  have := Set.ncard_le_ncard hsub
    ((hX'_ud.finite_inter_Icc 0 (xs[k]'hk)).subset fun y ⟨hyX, hy1, hy2⟩ ↦ ⟨hyX, hy1.le, hy2⟩)
  rw [Set.ncard_coe_finset, hcard] at this
  exact_mod_cast this

private lemma prefix_count_le_of_sorted_neg {X' : Set ℝ} {δ : ℝ}
    (hX'_ud : Metric.IsUniformlyDiscreteWith δ X')
    {xs : List ℝ} (hsorted : xs.Pairwise (fun a b ↦ |a| ≤ |b|)) (hnodup : xs.Nodup)
    (hmem : ∀ u ∈ xs, u ∈ X' ∧ u < 0) {k : ℕ} (hk : k < xs.length) :
    ((k + 1 : ℕ) : ℝ) ≤ ((X' ∩ Ico (-|xs[k]'hk|) 0).ncard : ℝ) := by
  classical
  let pref : Finset ℝ := (Finset.range (k + 1)).image fun j ↦
    if hj : j < xs.length then xs[j]'hj else 0
  have hsub : (pref : Set ℝ) ⊆ X' ∩ Ico (-|xs[k]'hk|) 0 := by
    intro y hy; obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    have hj_lt : j < xs.length := Nat.lt_of_le_of_lt hj_le hk
    rw [dite_eq_left hj_lt]
    have hm := hmem (xs[j]'hj_lt) (List.getElem_mem hj_lt)
    have hle : |xs[j]'hj_lt| ≤ |xs[k]'hk| := by
      rcases eq_or_lt_of_le hj_le with rfl | hlt_jk
      · exact le_rfl
      · have := hsorted.rel_get_of_lt (a := ⟨j, hj_lt⟩) (b := ⟨k, hk⟩) hlt_jk
        simpa only [List.get_eq_getElem] using this
    exact ⟨hm.1, by linarith only [(abs_le.mp hle).1], hm.2⟩
  have hcard : pref.card = k + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ heq
    have hj₁_lt : j₁ < xs.length :=
      Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)) hk
    have hj₂_lt : j₂ < xs.length :=
      Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)) hk
    dsimp only at heq
    rw [dite_eq_left hj₁_lt, dite_eq_left hj₂_lt] at heq
    exact (List.Nodup.getElem_inj_iff hnodup).mp heq
  have := Set.ncard_le_ncard hsub
    ((hX'_ud.finite_inter_Icc (-|xs[k]'hk|) 0).subset fun y ⟨hyX, hy1, hy2⟩ ↦ ⟨hyX, hy1, hy2.le⟩)
  rw [Set.ncard_coe_finset, hcard] at this
  exact_mod_cast this

/-- Inductive zero-replacement step: replaces `min xs_pos.length M₀` positive zeros and
`min xs_neg.length M₀` negative zeros of `s₀` with `xs_pos` and `xs_neg`, tracking the outer
growth product `∏ w_step`. -/
private lemma exists_paired_zero_witness
    {B B_s0 δ η η_gap B₀ C_rat ε_len ε₀ δ_frac C_add L_min L : ℝ}
    (hB : 0 < B) (hB_le_Bs0 : B ≤ B_s0) (hδ_pos : 0 < δ)
    (hη : 0 < η) (hη_eq : η = B / 16) (hη_gap_pos : 0 < η_gap)
    (hB₀ : 0 < B₀) (hB₀_eq : B₀ = B - η)
    (hC_rat_gt1 : 1 < C_rat) (hC_rat_eq : C_rat = 9 / (B₀ * δ) + 1)
    (hε_len_pos : 0 < ε_len) (hε_len_le1 : ε_len ≤ 1 / 100)
    (hε₀ : 0 < ε₀) (hε₀_eq : ε₀ = ε_len ^ 2 * B / 32)
    (hδ_frac_pos : 0 < δ_frac) (hδ_frac_le : δ_frac ≤ 1 / 4) (hδ_frac_le14 : δ_frac ≤ 1 / 14)
    (hC_add_pos : 0 < C_add) (hL_min_15 : 15 / B₀ + 10 ≤ L_min)
    (hL_min_bd2 :
      max (C_add / (ε_len ^ 2 * B * δ_frac) + 10)
        (max (48 / (ε_len * B) + 10) (100 / η_gap + 10)) ≤ L_min)
    (hL_ge : L_min / 3 ≤ L) (hL_pos : 0 < L)
    {X' : Set ℝ} (hX'_ud : Metric.IsUniformlyDiscreteWith δ X')
    (hX'_away : ∀ x ∈ X', δ / 6 ≤ |x|)
    (hX'_pos : ∀ y ∈ Icc (δ_frac * (3 * L)) (3 * L),
      ((X' ∩ Ioc 0 y).ncard : ℝ) ≤ (2 * B + 4 * ε₀) * y + C_add)
    (hX'_neg : ∀ y ∈ Icc (δ_frac * (3 * L)) (3 * L),
      ((X' ∩ Ico (-y) 0).ncard : ℝ) ≤ (2 * B + 4 * ε₀) * y + C_add)
    {xs_pos xs_neg : List ℝ}
    (hpos_sorted : xs_pos.Pairwise (fun a b ↦ |a| ≤ |b|))
    (hneg_sorted : xs_neg.Pairwise (fun a b ↦ |a| ≤ |b|))
    (hpos_nodup : xs_pos.Nodup) (hneg_nodup : xs_neg.Nodup)
    (hpos_mem : ∀ u ∈ xs_pos, u ∈ X' ∧ 0 < u ∧ u ≤ 3 * L)
    (hneg_mem : ∀ u ∈ xs_neg, u ∈ X' ∧ u < 0 ∧ -3 * L ≤ u)
    (hpos_sep : ∀ (i : ℕ) (hi : i < xs_pos.length), ((i / 3 : ℕ) : ℝ) * δ ≤ xs_pos[i]'hi)
    (hneg_sep : ∀ (i : ℕ) (hi : i < xs_neg.length), ((i / 3 : ℕ) : ℝ) * δ ≤ |xs_neg[i]'hi|)
    {s₀ : TemperedDistribution ℝ ℂ}
    (hs₀ : IsPaleyWienerLp B_s0 1 s₀)
    (hs₀_real : ∀ x : ℝ, paleyWienerRep B_s0 1 s₀ (x : ℂ) =
      ((Real.sinc (Real.pi * (2 * B_s0) * (x - 0)) : ℝ) : ℂ))
    {M₀ : ℕ} (hM0_eq : M₀ = Nat.floor (2 * (3 - ε_len) * B_s0 * L))
    (hpos_ne_z : ∀ u ∈ xs_pos, ∀ (k : ℕ), k < M₀ → u ≠ ((k + 1 : ℕ) : ℝ) / (2 * B_s0))
    (hneg_ne_z : ∀ u ∈ xs_neg, ∀ (k : ℕ), k < M₀ → u ≠ -(((k + 1 : ℕ) : ℝ) / (2 * B_s0))) :
    let M_pos : ℕ := min xs_pos.length M₀
    let M_neg : ℕ := min xs_neg.length M₀
    let K_init : ℕ := Nat.ceil ((2 * B + 2 * ε₀) * (2 * δ_frac * (3 * L)) + C_add + 2) + 2
    let w_step : ℕ → ℝ := fun k ↦ if k < K_init then 6 * C_rat else 1 + 50 * ε_len
    ∃ g_pair : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B_s0 1 g_pair ∧
      (K_init : ℝ) ≤ 14 * B * δ_frac * L + C_add + 6 ∧
      (∀ i : ℕ, (hi : i < M_pos) →
        paleyWienerRep B_s0 1 g_pair
          (xs_pos[i]'(Nat.lt_of_lt_of_le hi (min_le_left _ _)) : ℂ) = 0) ∧
      (∀ i : ℕ, (hi : i < M_neg) →
        paleyWienerRep B_s0 1 g_pair
          (xs_neg[i]'(Nat.lt_of_lt_of_le hi (min_le_left _ _)) : ℂ) = 0) ∧
      0 < ‖paleyWienerRep B_s0 1 g_pair 0‖ ∧
      ∀ x : ℝ, 3 * L < |x| →
        ‖paleyWienerRep B_s0 1 g_pair (x : ℂ)‖ ≤
          ((∏ k ∈ Finset.range M_pos, w_step k) * (∏ k ∈ Finset.range M_neg, w_step k)) *
            ‖paleyWienerRep B_s0 1 g_pair 0‖ := by
  intro M_pos M_neg K_init w_step
  have hB_s0_pos : 0 < B_s0 := lt_of_lt_of_le hB hB_le_Bs0
  have h3e_nn : 0 ≤ 2 * (3 - ε_len) * B_s0 * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hε_len_le1]))
      hB_s0_pos.le) hL_pos.le
  let zs_pos : List ℝ := (List.range M₀).map fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) / (2 * B_s0)
  let zs_neg : List ℝ := (List.range M₀).map fun j : ℕ ↦ -(((j + 1 : ℕ) : ℝ) / (2 * B_s0))
  let zs : List ℝ := zs_pos ++ zs_neg
  have hzs_pos_len : zs_pos.length = M₀ := by simp [zs_pos]
  have hzs_neg_len : zs_neg.length = M₀ := by simp [zs_neg]
  have hzs_prop :
      ∀ z ∈ zs, z ≠ 0 ∧ |z| ≤ (3 - ε_len) * L ∧ paleyWienerRep B_s0 1 s₀ (z : ℂ) = 0 := by
    have hz_r : ∀ j : ℕ, j < M₀ →
        let r : ℝ := ((j + 1 : ℕ) : ℝ) / (2 * B_s0)
        0 < r ∧ r ≤ (3 - ε_len) * L ∧ Real.sinc (Real.pi * (2 * B_s0) * r) = 0 := by
      intro j hj
      have hjM : ((j + 1 : ℕ) : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      have hM_le : (M₀ : ℝ) ≤ 2 * (3 - ε_len) * B_s0 * L := hM0_eq ▸ Nat.floor_le h3e_nn
      have hr_pos : 0 < ((j + 1 : ℕ) : ℝ) / (2 * B_s0) :=
        div_pos (by exact_mod_cast Nat.succ_pos j) (by positivity)
      refine ⟨hr_pos, ?_, ?_⟩
      · rw [div_le_iff₀ (by positivity)]
        nlinarith only [hjM, hM_le, hB_s0_pos, hε_len_le1, hL_pos]
      · have harg : Real.pi * (2 * B_s0) * (((j + 1 : ℕ) : ℝ) / (2 * B_s0)) =
            ((j + 1 : ℕ) : ℝ) * Real.pi := by field_simp [hB_s0_pos.ne']
        rw [harg, Real.sinc_of_ne_zero
          (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero j) Real.pi_ne_zero),
          Real.sin_nat_mul_pi, zero_div]
    intro z hz
    rcases List.mem_append.mp hz with hz1 | hz2
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz1
      obtain ⟨hr_pos, hr_le, hsinc0⟩ := hz_r j (List.mem_range.mp hj)
      refine ⟨hr_pos.ne', by rwa [abs_of_pos hr_pos], ?_⟩
      rw [hs₀_real, sub_zero, hsinc0, Complex.ofReal_zero]
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz2
      obtain ⟨hr_pos, hr_le, hsinc0⟩ := hz_r j (List.mem_range.mp hj)
      refine ⟨neg_ne_zero.mpr hr_pos.ne', by rwa [abs_neg, abs_of_pos hr_pos], ?_⟩
      rw [hs₀_real, sub_zero, mul_neg, Real.sinc_neg, hsinc0, Complex.ofReal_zero]
  have hK_init_le : (K_init : ℝ) ≤ 14 * B * δ_frac * L + C_add + 6 := by
    have hceil_nn : 0 ≤ (2 * B + 2 * ε₀) * (2 * δ_frac * (3 * L)) + C_add + 2 := by
      have hpos1 : 0 ≤ (2 * B + 2 * ε₀) * (2 * δ_frac * (3 * L)) := by positivity
      linarith only [hC_add_pos, hpos1]
    have hceil : (Nat.ceil ((2 * B + 2 * ε₀) * (2 * δ_frac * (3 * L)) + C_add + 2) : ℝ) ≤
        (2 * B + 2 * ε₀) * (2 * δ_frac * (3 * L)) + C_add + 2 + 1 :=
      (Nat.ceil_lt_add_one hceil_nn).le
    have h2e : 2 * B + 2 * ε₀ ≤ (7 / 3) * B := by
      rw [hε₀_eq]
      have hsq : ε_len ^ 2 ≤ 1 := by nlinarith only [hε_len_pos, hε_len_le1]
      nlinarith only [hsq, hB]
    have hprod_le : (2 * B + 2 * ε₀) * (2 * δ_frac * (3 * L)) ≤ 14 * B * δ_frac * L := by
      calc (2 * B + 2 * ε₀) * (2 * δ_frac * (3 * L))
          ≤ ((7 / 3) * B) * (2 * δ_frac * (3 * L)) := mul_le_mul_of_nonneg_right h2e (by positivity)
        _ = 14 * B * δ_frac * L := by ring
    dsimp only [K_init]; push_cast; linarith only [hceil, hprod_le]
  have hw_step_pos : ∀ k, 0 < w_step k := fun k ↦ by
    dsimp only [w_step]; split_ifs <;> positivity
  have h_same_sign_step : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      ∀ (xk : ℝ) (k : ℕ), k < M₀ → xk ∈ X' → 0 < s * xk → |xk| ≤ 3 * L →
        ((k / 3 : ℕ) : ℝ) * δ ≤ |xk| →
        (K_init ≤ k → ((k + 1 : ℕ) : ℝ) ≤ (2 * B + 4 * ε₀) * |xk| + C_add) →
        ∀ x : ℝ, 3 * L < |x| →
          |(1 - x / xk) / (1 - x / (s * (((k + 1 : ℕ) : ℝ) / (2 * B_s0))))| ≤ w_step k := by
    intro s hs xk k hk_M hxk_X' hsign hxk_le hxk_sep hxk_bal
    have hrz_le : ((k + 1 : ℕ) : ℝ) / (2 * B_s0) ≤ (3 - ε_len) * L := by
      have hjM : ((k + 1 : ℕ) : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_M
      have hM_le : (M₀ : ℝ) ≤ 2 * (3 - ε_len) * B_s0 * L := hM0_eq ▸ Nat.floor_le h3e_nn
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hjM, hM_le, hB_s0_pos, hε_len_le1, hL_pos]
    exact (same_sign_zero_step_bound hB hB_le_Bs0 hδ_pos hη hη_eq
      hη_gap_pos hB₀ hB₀_eq hC_rat_gt1 hC_rat_eq hε_len_pos hε_len_le1 hε₀ hε₀_eq hδ_frac_pos
      hδ_frac_le14 hL_min_15 hL_min_bd2 hL_ge hL_pos rfl hK_init_le hs (hX'_away xk hxk_X')
      hsign hxk_le hxk_sep hxk_bal hrz_le).2
  have hzs_pos_get : ∀ (k : ℕ) (hk : k < M₀),
      zs_pos[k]'(by simpa [hzs_pos_len] using hk) = ((k + 1 : ℕ) : ℝ) / (2 * B_s0) := by
    intro k hk; simp [zs_pos]
  have hzs_neg_get : ∀ (k : ℕ) (hk : k < M₀),
      zs_neg[k]'(by simpa [hzs_neg_len] using hk) = -(((k + 1 : ℕ) : ℝ) / (2 * B_s0)) := by
    intro k hk; simp [zs_neg]
  have hK_step : ∀ {k : ℕ}, K_init ≤ k →
      (2 * B + 4 * ε₀) * (δ_frac * (3 * L)) + C_add + 2 ≤ (k : ℝ) := by
    intro k hk_ge
    have h1 : (K_init : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge
    dsimp only [K_init] at h1; push_cast at h1
    have hceil := Nat.le_ceil ((2 * B + 2 * ε₀) * (2 * δ_frac * (3 * L)) + C_add + 2)
    have hmul_eq : (2 * B + 2 * ε₀) * (2 * δ_frac * (3 * L)) =
        (4 * B + 4 * ε₀) * (δ_frac * (3 * L)) := by ring
    have hdL : 0 < δ_frac * (3 * L) := by positivity
    have hle : (2 * B + 4 * ε₀) * (δ_frac * (3 * L)) ≤
        (2 * B + 2 * ε₀) * (2 * δ_frac * (3 * L)) := by rw [hmul_eq]; nlinarith only [hB, hdL]
    linarith only [h1, hceil, hle]
  have hpair_pos : ∀ j : ℕ, ∀ (hj_le : j ≤ M_pos),
      ∃ g : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B_s0 1 g ∧
        (∀ i : ℕ, (hi : i < j) →
          paleyWienerRep B_s0 1 g
            (xs_pos[i]'(Nat.lt_of_lt_of_le hi (hj_le.trans (min_le_left _ _))) : ℂ) = 0) ∧
        (∀ i : ℕ, j ≤ i → (hi : i < M₀) →
          paleyWienerRep B_s0 1 g (zs_pos[i]'(by simpa [hzs_pos_len] using hi) : ℂ) = 0) ∧
        (∀ i : ℕ, (hi : i < M₀) →
          paleyWienerRep B_s0 1 g (zs_neg[i]'(by simpa [hzs_neg_len] using hi) : ℂ) = 0) ∧
        0 < ‖paleyWienerRep B_s0 1 g 0‖ ∧
        ∀ x : ℝ, 3 * L < |x| →
          ‖paleyWienerRep B_s0 1 g (x : ℂ)‖ ≤
            (∏ k ∈ Finset.range j, w_step k) * ‖paleyWienerRep B_s0 1 g 0‖ := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨s₀, hs₀, fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
        fun i _ hi ↦ (hzs_prop _ (List.mem_append.mpr (Or.inl (List.getElem_mem _)))).2.2,
        fun i hi ↦ (hzs_prop _ (List.mem_append.mpr (Or.inr (List.getElem_mem _)))).2.2,
        ?_, fun x _ ↦ ?_⟩
      · simp only [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hs₀_real, sub_zero, mul_zero,
          Real.sinc_zero, Complex.ofReal_one, norm_one, zero_lt_one]
      · simp only [Finset.range_zero, Finset.prod_empty, one_mul,
          show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hs₀_real, sub_zero, mul_zero,
          Real.sinc_zero, Complex.ofReal_one, norm_one, Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_sinc_le_one _
    | succ k ih =>
      have hk_le : k ≤ M_pos := Nat.le_of_succ_le hj
      obtain ⟨gk, hgk, hgk_xs, hgk_zp, hgk_zn, hgk_0, hgk_tail⟩ := ih hk_le
      have hk_xs_lt : k < xs_pos.length :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hj.trans (min_le_left _ _))
      have hk_M_lt : k < M₀ := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hj.trans (min_le_right _ _))
      obtain ⟨xk, hxk_def⟩ : ∃ v, v = xs_pos[k]'hk_xs_lt := ⟨_, rfl⟩
      obtain ⟨zk, hzk_def⟩ : ∃ v, v = zs_pos[k]'(by simpa [hzs_pos_len] using hk_M_lt) := ⟨_, rfl⟩
      have hzk_eq : zk = ((k + 1 : ℕ) : ℝ) / (2 * B_s0) := hzk_def.trans (hzs_pos_get k hk_M_lt)
      have hzk_prop := hzs_prop zk (List.mem_append.mpr (Or.inl (hzk_def ▸ List.getElem_mem _)))
      have hxk_m := hpos_mem xk (hxk_def ▸ List.getElem_mem hk_xs_lt)
      have hstep_fn := h_same_sign_step 1 (Or.inl rfl) xk k hk_M_lt hxk_m.1
        (by simpa using hxk_m.2.1) (by rw [abs_of_pos hxk_m.2.1]; exact hxk_m.2.2)
        (by rw [abs_of_pos hxk_m.2.1, hxk_def]; exact hpos_sep k hk_xs_lt)
        (fun hk_ge ↦ by
          rw [abs_of_pos hxk_m.2.1]
          have hnc : ((k + 1 : ℕ) : ℝ) ≤ ((X' ∩ Ioc 0 xk).ncard : ℝ) := by
            rw [hxk_def]
            exact prefix_count_le_of_sorted_pos hX'_ud hpos_sorted hpos_nodup
              (fun u hu ↦ ⟨(hpos_mem u hu).1, (hpos_mem u hu).2.1⟩) hk_xs_lt
          have hxk_ge_frac : δ_frac * (3 * L) ≤ xk := by
            by_contra hlt; push Not at hlt
            have hsub2 : X' ∩ Ioc 0 xk ⊆ X' ∩ Ioc 0 (δ_frac * (3 * L)) :=
              fun y ⟨hyX, h1, h2⟩ ↦ ⟨hyX, h1, by linarith only [h2, hlt]⟩
            have hnc2 : ((k + 1 : ℕ) : ℝ) ≤
                ((X' ∩ Ioc 0 (δ_frac * (3 * L))).ncard : ℝ) :=
              hnc.trans (Nat.cast_le.mpr (Set.ncard_le_ncard hsub2
                ((hX'_ud.finite_inter_Icc 0 (δ_frac * (3 * L))).subset
                  (fun y ⟨hyX, hy1, hy2⟩ ↦ ⟨hyX, hy1.le, hy2⟩))))
            have hbal2 :=
              hX'_pos (δ_frac * (3 * L)) ⟨le_rfl, by nlinarith only [hδ_frac_le, hL_pos]⟩
            have hK_le := hK_step hk_ge
            push_cast at hnc2; linarith only [hnc2, hbal2, hK_le]
          exact le_trans hnc (hX'_pos xk ⟨hxk_ge_frac, hxk_m.2.2⟩))
      obtain ⟨gk', hgk', hgk'_ne, hgk'_0, hgk'_xk⟩ :=
        exists_isPaleyWienerLp_replace_zero hB_s0_pos hgk zk xk (hzk_def ▸ hgk_zp k le_rfl hk_M_lt)
      refine ⟨gk', hgk', fun i hi ↦ ?_, fun i hki hi ↦ ?_, fun i hi ↦ ?_, ?_, fun x hx ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · have hne_c :
              (xs_pos[i]'(Nat.lt_of_lt_of_le hlt (hk_le.trans (min_le_left _ _))) : ℂ) ≠ (zk : ℂ) :=
            fun heq ↦ hpos_ne_z _ (List.getElem_mem _) k hk_M_lt
              ((Complex.ofReal_injective heq).trans hzk_eq)
          rw [hgk'_ne _ hne_c, hgk_xs i hlt, mul_zero]
        · simpa [hxk_def] using hgk'_xk
      · have hne_idx : i ≠ k := by omega
        have hne_val : zs_pos[i]'(by simpa [hzs_pos_len] using hi) ≠ zk := by
          rw [hzs_pos_get i hi, hzk_eq]; intro h1
          have h2 : ((i + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
            mul_right_cancel₀ (inv_ne_zero (by positivity : 2 * B_s0 ≠ 0)) h1
          exact hne_idx (by have := Nat.cast_injective h2; omega)
        have hne_c : (zs_pos[i]'(by simpa [hzs_pos_len] using hi) : ℂ) ≠ (zk : ℂ) :=
          fun h ↦ hne_val (Complex.ofReal_injective h)
        rw [hgk'_ne _ hne_c, hgk_zp i (Nat.le_of_succ_le hki) hi, mul_zero]
      · have hne_val : zs_neg[i]'(by simpa [hzs_neg_len] using hi) ≠ zk := by
          rw [hzs_neg_get i hi, hzk_eq]
          have hp1 : 0 < ((k + 1 : ℕ) : ℝ) / (2 * B_s0) := by positivity
          have hn1 : -(((i + 1 : ℕ) : ℝ) / (2 * B_s0)) < 0 := neg_lt_zero.mpr (by positivity)
          linarith only [hp1, hn1]
        have hne_c : (zs_neg[i]'(by simpa [hzs_neg_len] using hi) : ℂ) ≠ (zk : ℂ) :=
          fun h ↦ hne_val (Complex.ofReal_injective h)
        rw [hgk'_ne _ hne_c, hgk_zn i hi, mul_zero]
      · rw [hgk'_0 hzk_prop.1, norm_mul]
        exact mul_pos (by simp [hxk_m.2.1.ne', hzk_prop.1]) hgk_0
      · have hx_ne_zk : (x : ℂ) ≠ (zk : ℂ) := fun heq ↦ by
          have hxr : x = zk := Complex.ofReal_injective heq
          have h2 : |x| ≤ 3 * L := hxr ▸ hzk_prop.2.1.trans (by nlinarith only [hε_len_pos, hL_pos])
          linarith only [hx, h2]
        have h_alg : ((x : ℂ) - (xk : ℂ)) / ((x : ℂ) - (zk : ℂ)) =
            ((xk / zk : ℝ) : ℂ) * (((1 - x / xk) / (1 - x / zk) : ℝ) : ℂ) := by
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr hxk_m.2.1.ne',
            Complex.ofReal_ne_zero.mpr hzk_prop.1, sub_ne_zero.mpr hx_ne_zk]
          ring
        have hstep := hstep_fn x hx
        rw [one_mul, ← hzk_eq] at hstep
        have hstep_c : ‖(((1 - x / xk) / (1 - x / zk) : ℝ) : ℂ)‖ ≤ w_step k := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact hstep
        rw [hgk'_ne _ hx_ne_zk, h_alg, hgk'_0 hzk_prop.1, norm_mul, norm_mul, norm_mul,
          Finset.prod_range_succ]
        calc (‖((xk / zk : ℝ) : ℂ)‖ * ‖(((1 - x / xk) / (1 - x / zk) : ℝ) : ℂ)‖) *
              ‖paleyWienerRep B_s0 1 gk (x : ℂ)‖
            ≤ (‖((xk / zk : ℝ) : ℂ)‖ * w_step k) *
                ((∏ i ∈ Finset.range k, w_step i) * ‖paleyWienerRep B_s0 1 gk 0‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hstep_c (norm_nonneg _))
                (hgk_tail x hx) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hw_step_pos k).le)
          _ = ((∏ i ∈ Finset.range k, w_step i) * w_step k) *
                (‖((xk / zk : ℝ) : ℂ)‖ * ‖paleyWienerRep B_s0 1 gk 0‖) := by ring
  obtain ⟨g_pos, hg_pos, hg_pos_xs, _, hg_pos_zn, hg_pos_0, hg_pos_tail⟩ := hpair_pos M_pos le_rfl
  have hpair_neg : ∀ j : ℕ, ∀ (hj_le : j ≤ M_neg),
      ∃ g : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B_s0 1 g ∧
        (∀ i : ℕ, (hi : i < M_pos) →
          paleyWienerRep B_s0 1 g (xs_pos[i]'(Nat.lt_of_lt_of_le hi (min_le_left _ _)) : ℂ) = 0) ∧
        (∀ i : ℕ, (hi : i < j) →
          paleyWienerRep B_s0 1 g
            (xs_neg[i]'(Nat.lt_of_lt_of_le hi (hj_le.trans (min_le_left _ _))) : ℂ) = 0) ∧
        (∀ i : ℕ, j ≤ i → (hi : i < M₀) →
          paleyWienerRep B_s0 1 g (zs_neg[i]'(by simpa [hzs_neg_len] using hi) : ℂ) = 0) ∧
        0 < ‖paleyWienerRep B_s0 1 g 0‖ ∧
        ∀ x : ℝ, 3 * L < |x| →
          ‖paleyWienerRep B_s0 1 g (x : ℂ)‖ ≤
            ((∏ k ∈ Finset.range M_pos, w_step k) * (∏ k ∈ Finset.range j, w_step k)) *
              ‖paleyWienerRep B_s0 1 g 0‖ := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨g_pos, hg_pos, hg_pos_xs, fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
        fun i _ hi ↦ hg_pos_zn i hi, hg_pos_0,
        fun x hx ↦ by simpa [mul_one] using hg_pos_tail x hx⟩
    | succ k ih =>
      have hk_le : k ≤ M_neg := Nat.le_of_succ_le hj
      obtain ⟨gk, hgk, hgk_xp, hgk_xn, hgk_zn, hgk_0, hgk_tail⟩ := ih hk_le
      have hk_xs_lt : k < xs_neg.length :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hj.trans (min_le_left _ _))
      have hk_M_lt : k < M₀ := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hj.trans (min_le_right _ _))
      obtain ⟨xk, hxk_def⟩ : ∃ v, v = xs_neg[k]'hk_xs_lt := ⟨_, rfl⟩
      obtain ⟨zk, hzk_def⟩ : ∃ v, v = zs_neg[k]'(by simpa [hzs_neg_len] using hk_M_lt) := ⟨_, rfl⟩
      have hzk_eq : zk = -(((k + 1 : ℕ) : ℝ) / (2 * B_s0)) := hzk_def.trans (hzs_neg_get k hk_M_lt)
      have hzk_prop := hzs_prop zk (List.mem_append.mpr (Or.inr (hzk_def ▸ List.getElem_mem _)))
      have hxk_m := hneg_mem xk (hxk_def ▸ List.getElem_mem hk_xs_lt)
      have hstep_fn := h_same_sign_step (-1) (Or.inr rfl) xk k hk_M_lt hxk_m.1
        (by linarith [hxk_m.2.1]) (by rw [abs_of_neg hxk_m.2.1]; linarith [hxk_m.2.2])
        (hxk_def ▸ hneg_sep k hk_xs_lt)
        (fun hk_ge ↦ by
          have hnc : ((k + 1 : ℕ) : ℝ) ≤ ((X' ∩ Ico (-|xk|) 0).ncard : ℝ) := by
            rw [hxk_def]
            exact prefix_count_le_of_sorted_neg hX'_ud hneg_sorted hneg_nodup
              (fun u hu ↦ ⟨(hneg_mem u hu).1, (hneg_mem u hu).2.1⟩) hk_xs_lt
          have hxk_ge_frac : δ_frac * (3 * L) ≤ |xk| := by
            by_contra hlt; push Not at hlt
            have hsub2 : X' ∩ Ico (-|xk|) 0 ⊆ X' ∩ Ico (-(δ_frac * (3 * L))) 0 :=
              fun y ⟨hyX, h1, h2⟩ ↦ ⟨hyX, by linarith only [h1, hlt], h2⟩
            have hnc2 : ((k + 1 : ℕ) : ℝ) ≤
                ((X' ∩ Ico (-(δ_frac * (3 * L))) 0).ncard : ℝ) :=
              hnc.trans (Nat.cast_le.mpr (Set.ncard_le_ncard hsub2
                ((hX'_ud.finite_inter_Icc (-(δ_frac * (3 * L))) 0).subset
                  fun y ⟨hyX, hy1, hy2⟩ ↦ ⟨hyX, hy1, hy2.le⟩)))
            have hbal2 :=
              hX'_neg (δ_frac * (3 * L)) ⟨le_rfl, by nlinarith only [hδ_frac_le, hL_pos]⟩
            have hK_le := hK_step hk_ge
            push_cast at hnc2; linarith only [hnc2, hbal2, hK_le]
          exact hnc.trans
            (hX'_neg |xk| ⟨hxk_ge_frac, by rw [abs_of_neg hxk_m.2.1]; linarith [hxk_m.2.2]⟩))
      obtain ⟨gk', hgk', hgk'_ne, hgk'_0, hgk'_xk⟩ :=
        exists_isPaleyWienerLp_replace_zero hB_s0_pos hgk zk xk (hzk_def ▸ hgk_zn k le_rfl hk_M_lt)
      refine ⟨gk', hgk', fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hki hi ↦ ?_, ?_, fun x hx ↦ ?_⟩
      · have hne_c : (xs_pos[i]'(Nat.lt_of_lt_of_le hi (min_le_left _ _)) : ℂ) ≠ (zk : ℂ) := by
          have hp := (hpos_mem _ (List.getElem_mem
            (Nat.lt_of_lt_of_le hi (min_le_left _ _)))).2.1
          have hn : zk < 0 := by rw [hzk_eq]; exact neg_lt_zero.mpr (by positivity)
          exact fun h ↦ by have h' := Complex.ofReal_injective h; linarith only [hp, hn, h']
        rw [hgk'_ne _ hne_c, hgk_xp i hi, mul_zero]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · have hne_c :
              (xs_neg[i]'(Nat.lt_of_lt_of_le hlt (hk_le.trans (min_le_left _ _))) : ℂ) ≠ (zk : ℂ) :=
            fun heq ↦ hneg_ne_z _ (List.getElem_mem _) k hk_M_lt
              ((Complex.ofReal_injective heq).trans hzk_eq)
          rw [hgk'_ne _ hne_c, hgk_xn i hlt, mul_zero]
        · simpa [hxk_def] using hgk'_xk
      · have hne_idx : i ≠ k := by omega
        have hne_val : zs_neg[i]'(by simpa [hzs_neg_len] using hi) ≠ zk := by
          rw [hzs_neg_get i hi, hzk_eq]; intro h1
          have h2 : ((i + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
            mul_right_cancel₀ (inv_ne_zero (by positivity : 2 * B_s0 ≠ 0)) (neg_inj.mp h1)
          exact hne_idx (by have := Nat.cast_injective h2; omega)
        have hne_c : (zs_neg[i]'(by simpa [hzs_neg_len] using hi) : ℂ) ≠ (zk : ℂ) :=
          fun h ↦ hne_val (Complex.ofReal_injective h)
        rw [hgk'_ne _ hne_c, hgk_zn i (Nat.le_of_succ_le hki) hi, mul_zero]
      · rw [hgk'_0 hzk_prop.1, norm_mul]
        exact mul_pos (by simp [hxk_m.2.1.ne, hzk_prop.1]) hgk_0
      · have hx_ne_zk : (x : ℂ) ≠ (zk : ℂ) := fun heq ↦ by
          have hxr : x = zk := Complex.ofReal_injective heq
          have h2 : |x| ≤ 3 * L := hxr ▸ hzk_prop.2.1.trans (by nlinarith only [hε_len_pos, hL_pos])
          linarith only [hx, h2]
        have h_alg : ((x : ℂ) - (xk : ℂ)) / ((x : ℂ) - (zk : ℂ)) =
            ((xk / zk : ℝ) : ℂ) * (((1 - x / xk) / (1 - x / zk) : ℝ) : ℂ) := by
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr hxk_m.2.1.ne,
            Complex.ofReal_ne_zero.mpr hzk_prop.1, sub_ne_zero.mpr hx_ne_zk]
          ring
        have hstep := hstep_fn x hx
        rw [neg_one_mul, ← hzk_eq] at hstep
        have hstep_c : ‖(((1 - x / xk) / (1 - x / zk) : ℝ) : ℂ)‖ ≤ w_step k := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact hstep
        rw [hgk'_ne _ hx_ne_zk, h_alg, hgk'_0 hzk_prop.1, norm_mul, norm_mul, norm_mul,
          Finset.prod_range_succ]
        calc (‖((xk / zk : ℝ) : ℂ)‖ * ‖(((1 - x / xk) / (1 - x / zk) : ℝ) : ℂ)‖) *
              ‖paleyWienerRep B_s0 1 gk (x : ℂ)‖
            ≤ (‖((xk / zk : ℝ) : ℂ)‖ * w_step k) *
                (((∏ i ∈ Finset.range M_pos, w_step i) * (∏ i ∈ Finset.range k, w_step i)) *
                  ‖paleyWienerRep B_s0 1 gk 0‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hstep_c (norm_nonneg _))
                (hgk_tail x hx) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hw_step_pos k).le)
          _ = ((∏ i ∈ Finset.range M_pos, w_step i) *
                ((∏ i ∈ Finset.range k, w_step i) * w_step k)) *
                (‖((xk / zk : ℝ) : ℂ)‖ * ‖paleyWienerRep B_s0 1 gk 0‖) := by ring
  obtain ⟨g_pair, hg_pair, h1, h2, _, h3, h4⟩ := hpair_neg M_neg le_rfl
  exact ⟨g_pair, hg_pair, hK_init_le, h1, h2, h3, h4⟩

private lemma exists_pw_witness_damped_tail {B_in η_gap B η_min ε_len C_rat C_rem ε₀ δ_frac C_add
    L_min c' L δ B_s0 : ℝ} {X X' : Set ℝ} {xs_pos xs_neg : List ℝ}
    {M₀ K_init : ℕ} {K : ℝ} {g_pair : TemperedDistribution ℝ ℂ}
    (hη_gap_pos : 0 < η_gap) (hB : 0 < B) (hB_eq : B = B_in - η_gap)
    (hη_min_pos : 0 < η_min) (hη_min_le_gap : η_min ≤ η_gap)
    (hC_rat_gt1 : 1 < C_rat) (hC_rem_gt1 : 1 < C_rem)
    (hε_len_pos : 0 < ε_len) (hε_len_le1 : ε_len ≤ 1 / 100)
    (hε_len_le2 : ε_len ≤ η_min / (2000 * (B + η_gap) + 10 * B * Real.log (C_rem + 2) + 10))
    (hε₀_eq : ε₀ = ε_len ^ 2 * B / 32)
    (hδ_frac_pos : 0 < δ_frac)
    (hδ_frac_le2 : δ_frac ≤ η_min / (100 * B * Real.log (6 * C_rat ^ 2 + 2) + 10))
    (hC_add_pos : 0 < C_add)
    (hC_add_eq : C_add = (2 * B + 2 * ε₀) * (2 * δ / 3) + 4)
    (hL_min_bd1 : max 2 (max (δ + 2) (2 / (B - B / 16) + 10)) ≤ L_min)
    (hL_min_bd2 :
      max (C_add / (ε_len ^ 2 * B * δ_frac) + 10)
        (max (48 / (ε_len * B) + 10) (100 / η_gap + 10)) ≤ L_min)
    (hL_min_bd3 : 10 * ((C_add + 9) * Real.log (C_rem + 2) +
      2 * (C_add + 9) * Real.log (6 * C_rat ^ 2 + 2) + Real.log (2 * K + 2) + 20) / η_min + 10 ≤
      L_min)
    (hL_ge : L_min / 3 ≤ L) (hL_pos : 0 < L)
    (hδ_pos : 0 < δ) (hK : 0 < K)
    (hX' : X' = (fun u : ℝ ↦ u - c') '' X)
    (hX'_away : ∀ u ∈ X', δ / 6 ≤ |u|)
    (hmem_xs_pos : ∀ x ∈ X', 0 < x → x ≤ 3 * L → x ∈ xs_pos)
    (hmem_xs_neg : ∀ x ∈ X', x < 0 → -3 * L ≤ x → x ∈ xs_neg)
    (hlen_sum : ((xs_pos.length + xs_neg.length : ℕ) : ℝ) ≤ (2 * B + 2 * ε₀) * (6 * L) + C_add)
    (hpos_len_le : (xs_pos.length : ℝ) ≤ (2 * B + 2 * ε₀) * (3 * L) + 3)
    (hneg_len_le : (xs_neg.length : ℝ) ≤ (2 * B + 2 * ε₀) * (3 * L) + 3)
    (hB_s0_lo : B + η_gap / 4 < B_s0) (hB_s0_hi : B_s0 < B + η_gap / 2)
    (hB_s0_pos : 0 < B_s0)
    (hM0_def : M₀ = Nat.floor (2 * (3 - ε_len) * B_s0 * L))
    (hK_init_le : (K_init : ℝ) ≤ 14 * B * δ_frac * L + C_add + 6)
    (hg_pair : IsPaleyWienerLp B_s0 1 g_pair)
    (hg_pair_xp : ∀ k : ℕ, (hk : k < min xs_pos.length M₀) →
      paleyWienerRep B_s0 1 g_pair (xs_pos[k]'(lt_of_lt_of_le hk (min_le_left _ _)) : ℂ) = 0)
    (hg_pair_xn : ∀ k : ℕ, (hk : k < min xs_neg.length M₀) →
      paleyWienerRep B_s0 1 g_pair (xs_neg[k]'(lt_of_lt_of_le hk (min_le_left _ _)) : ℂ) = 0)
    (hg_pair_0 : 0 < ‖paleyWienerRep B_s0 1 g_pair 0‖)
    (hg_pair_tail : ∀ x : ℝ, 3 * L < |x| →
      ‖paleyWienerRep B_s0 1 g_pair (x : ℂ)‖ ≤
        (∏ k ∈ Finset.range (min xs_pos.length M₀),
          if k < K_init then 6 * C_rat else 1 + 50 * ε_len) *
        (∏ k ∈ Finset.range (min xs_neg.length M₀),
          if k < K_init then 6 * C_rat else 1 + 50 * ε_len) *
        ‖paleyWienerRep B_s0 1 g_pair 0‖) :
    ∃ f : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B_in 1 f ∧
      ∃ t₀ : ℝ, K * sSup ((fun x : ℝ ↦ ‖paleyWienerRep B_in 1 f (x : ℂ)‖) '' X) <
        ‖paleyWienerRep B_in 1 f (t₀ : ℂ)‖ := by
  classical
  obtain ⟨M_pos, hM_pos⟩ : ∃ n, n = min xs_pos.length M₀ := ⟨_, rfl⟩
  obtain ⟨M_neg, hM_neg⟩ : ∃ n, n = min xs_neg.length M₀ := ⟨_, rfl⟩
  obtain ⟨w_step, hw_step⟩ : ∃ w : ℕ → ℝ,
      w = fun k ↦ if k < K_init then 6 * C_rat else 1 + 50 * ε_len := ⟨_, rfl⟩
  have hw_step_pos : ∀ k, 0 < w_step k := fun k ↦ by
    rw [hw_step]; dsimp only; split_ifs <;> positivity
  have h100_3L : 100 ≤ 3 * η_gap * L := by
    have hL_bd : 100 / η_gap + 10 ≤ L_min :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hL_min_bd2)
    have h1 : 100 ≤ L_min * η_gap := (div_le_iff₀ hη_gap_pos).mp (by linarith only [hL_bd])
    have h2 : L_min ≤ 3 * L := by linarith only [hL_ge]
    nlinarith only [h1, h2, hη_gap_pos]
  have hε_gap_mul : ε_len * (B + η_gap) ≤ η_gap / 2000 := by
    have hlog_rem_pos : 0 < Real.log (C_rem + 2) := Real.log_pos (by linarith only [hC_rem_gt1])
    have h10B : 0 < 10 * B * Real.log (C_rem + 2) :=
      mul_pos (mul_pos (by linarith only) hB) hlog_rem_pos
    have hden_pos : 0 < 2000 * (B + η_gap) + 10 * B * Real.log (C_rem + 2) + 10 := by
      linarith only [hB, hη_gap_pos, h10B]
    have h1 : ε_len * (2000 * (B + η_gap) + 10 * B * Real.log (C_rem + 2) + 10) ≤ η_min :=
      (le_div_iff₀ hden_pos).mp hε_len_le2
    have h2 : 2000 * (ε_len * (B + η_gap)) ≤
        ε_len * (2000 * (B + η_gap) + 10 * B * Real.log (C_rem + 2) + 10) := by
      have hpos_rem : 0 ≤ 10 * B * Real.log (C_rem + 2) + 10 := by linarith only [h10B]
      calc 2000 * (ε_len * (B + η_gap))
          = ε_len * (2000 * (B + η_gap)) := by ring
        _ ≤ ε_len * (2000 * (B + η_gap) + (10 * B * Real.log (C_rem + 2) + 10)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hpos_rem]) hε_len_pos.le
        _ = ε_len * (2000 * (B + η_gap) + 10 * B * Real.log (C_rem + 2) + 10) := by ring
    linarith only [h1, h2, hη_min_le_gap]
  have hM0_ge_bound : (2 * B + 2 * ε₀) * (3 * L) + 3 ≤ (M₀ : ℝ) := by
    have hfl : 2 * (3 - ε_len) * B_s0 * L - 1 ≤ (M₀ : ℝ) := by
      have h1 := (Nat.lt_floor_add_one (2 * (3 - ε_len) * B_s0 * L)).le
      rw [← hM0_def] at h1; linarith only [h1]
    have hM0_gt : 2 * (3 - ε_len) * (B + η_gap / 4) * L - 1 ≤ (M₀ : ℝ) := by
      have hsub_pos : 0 < 2 * (3 - ε_len) * L :=
        mul_pos (mul_pos (by linarith only) (by linarith only [hε_len_le1])) hL_pos
      have hmul_lo : 2 * (3 - ε_len) * (B + η_gap / 4) * L ≤ 2 * (3 - ε_len) * B_s0 * L := by
        nlinarith only [hsub_pos, hB_s0_lo]
      linarith only [hfl, hmul_lo]
    have hε₀_le : ε₀ ≤ η_gap / 32 := by
      rw [hε₀_eq]
      have hsq : ε_len ^ 2 ≤ ε_len := by nlinarith only [hε_len_pos, hε_len_le1]
      have hB_le : B ≤ B + η_gap := by linarith only [hη_gap_pos]
      have h1 : ε_len ^ 2 * B ≤ ε_len * (B + η_gap) := by
        nlinarith only [hsq, hB_le, hB, hε_len_pos, pow_nonneg hε_len_pos.le 2]
      have h2 : ε_len * (B + η_gap) ≤ η_gap := by linarith only [hε_gap_mul, hη_gap_pos]
      linarith only [h1, h2]
    have hBs0_le : B + η_gap / 4 ≤ B + η_gap := by linarith only [hη_gap_pos]
    have hε_Bs0 : ε_len * (B + η_gap / 4) ≤ η_gap / 2000 := by
      nlinarith only [hε_gap_mul, hBs0_le, hε_len_pos]
    ring_nf at hM0_gt
    nlinarith only [hM0_gt, hε₀_le, hε_Bs0, h100_3L, hη_gap_pos, hB, hL_pos]
  have hpos_le_M0 : xs_pos.length ≤ M₀ := by exact_mod_cast hpos_len_le.trans hM0_ge_bound
  have hneg_le_M0 : xs_neg.length ≤ M₀ := by exact_mod_cast hneg_len_le.trans hM0_ge_bound
  have hg_pair_xp' : ∀ i : ℕ, (hi : i < xs_pos.length) →
      paleyWienerRep B_s0 1 g_pair (xs_pos[i]'hi : ℂ) = 0 :=
    fun i hi ↦ hg_pair_xp i (lt_of_lt_of_le hi (le_min le_rfl hpos_le_M0))
  have hg_pair_xn' : ∀ i : ℕ, (hi : i < xs_neg.length) →
      paleyWienerRep B_s0 1 g_pair (xs_neg[i]'hi : ℂ) = 0 :=
    fun i hi ↦ hg_pair_xn i (lt_of_lt_of_le hi (le_min le_rfl hneg_le_M0))
  obtain ⟨δ_damp, hδ_damp⟩ : ∃ d, d = 1 / (3 * L) := ⟨_, rfl⟩
  have hδ_damp_pos : 0 < δ_damp := by
    rw [hδ_damp]; exact div_pos zero_lt_one (mul_pos (by linarith only) hL_pos)
  obtain ⟨m_damp, hm_damp_def⟩ : ∃ n, n = Nat.floor (3 * (η_gap / 2) * L) := ⟨_, rfl⟩
  have hm_damp_ge1 : 1 ≤ m_damp := by
    rw [hm_damp_def]; apply Nat.le_floor; linarith only [h100_3L]
  obtain ⟨g_sinc, hg_sinc, hg_sinc_real⟩ := exists_pw_sinc_pow hδ_damp_pos m_damp hm_damp_ge1
  obtain ⟨B_tot, hB_tot⟩ : ∃ b, b = B_s0 + (m_damp : ℝ) * (δ_damp / 2) := ⟨_, rfl⟩
  have hB_tot_le : B_tot ≤ B_in := by
    have hm_le : (m_damp : ℝ) * (δ_damp / 2) ≤ η_gap / 4 := by
      have hfl : (m_damp : ℝ) ≤ 3 * (η_gap / 2) * L :=
        hm_damp_def ▸ Nat.floor_le
          (mul_nonneg (mul_nonneg (by linarith only) (half_pos hη_gap_pos).le) hL_pos.le)
      calc (m_damp : ℝ) * (δ_damp / 2) ≤ (3 * (η_gap / 2) * L) * (δ_damp / 2) :=
            mul_le_mul_of_nonneg_right hfl (half_pos hδ_damp_pos).le
        _ = η_gap / 4 := by rw [hδ_damp]; field_simp [hL_pos.ne']; norm_num
    rw [hB_tot]; linarith only [hB_s0_hi, hη_gap_pos, hm_le, hB_eq]
  obtain ⟨g_damp, hg_damp, hg_damp_mul⟩ := exists_isPaleyWienerLp_mul
    hB_s0_pos.le (mul_nonneg (Nat.cast_nonneg _) (half_pos hδ_damp_pos).le) hg_pair hg_sinc
  rw [← hB_tot] at hg_damp hg_damp_mul
  obtain ⟨f_tot_0, hf_tot_0, hf_tot_tr⟩ := exists_isPaleyWienerLp_translate le_rfl hg_damp (-c')
  have hf_tot : IsPaleyWienerLp B_in 1 f_tot_0 := hf_tot_0.mono hB_tot_le
  have hrep_eq : ∀ z : ℂ, paleyWienerRep B_in 1 f_tot_0 z = paleyWienerRep B_tot 1 f_tot_0 z := by
    intro z
    obtain ⟨F, hFp, hFsupp, hFf⟩ := hf_tot_0
    rw [paleyWienerRep_eq_integral le_rfl hFp
          (hFsupp.mono fun _ hξ hlt ↦ hξ (lt_of_le_of_lt hB_tot_le hlt)) hFf z,
      paleyWienerRep_eq_integral le_rfl hFp hFsupp hFf z,
      ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (hFsupp.mono fun ξ hξ ↦ ?_)
    by_cases hm : ξ ∈ Icc (-B_tot) B_tot
    · rw [Set.indicator_of_mem hm,
        Set.indicator_of_mem (Icc_subset_Icc (by linarith only [hB_tot_le]) hB_tot_le hm)]
    · rw [Set.indicator_of_notMem hm]
      have hgt : B_tot < |ξ| := by
        rw [mem_Icc, ← abs_le] at hm; exact lt_of_not_ge hm
      simp [hξ hgt]
  refine ⟨f_tot_0, hf_tot, c', ?_⟩
  have h0_eq : paleyWienerRep B_in 1 f_tot_0 (c' : ℂ) = paleyWienerRep B_s0 1 g_pair 0 := by
    rw [hrep_eq (c' : ℂ), hf_tot_tr (c' : ℂ), ← Complex.ofReal_add,
      add_neg_cancel, Complex.ofReal_zero, hg_damp_mul,
      show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hg_sinc_real 0]
    simp
  obtain ⟨P_step, hP_step⟩ : ∃ p,
      p = (∏ k ∈ Finset.range M_pos, w_step k) * (∏ k ∈ Finset.range M_neg, w_step k) := ⟨_, rfl⟩
  have hP_step_pos : 0 < P_step := by
    rw [hP_step]
    exact mul_pos (Finset.prod_pos fun k _ ↦ hw_step_pos k)
      (Finset.prod_pos fun k _ ↦ hw_step_pos k)
  have hc'_pos : 0 < ‖paleyWienerRep B_in 1 f_tot_0 (c' : ℂ)‖ := by rw [h0_eq]; exact hg_pair_0
  have hg_pair_tail' : ∀ x : ℝ, 3 * L < |x| →
      ‖paleyWienerRep B_s0 1 g_pair (x : ℂ)‖ ≤ P_step * ‖paleyWienerRep B_s0 1 g_pair 0‖ :=
    fun x hx ↦ by
      rw [hP_step, hM_pos, hM_neg, hw_step]; exact hg_pair_tail x hx
  have hP_step_le : P_step * Real.exp (-(3 * (η_gap / 2) * L - 1)) ≤ (2 * K + 2)⁻¹ := by
    have hprod_bound : ∀ M : ℕ, ∏ k ∈ Finset.range M, w_step k ≤
        Real.exp ((K_init : ℝ) * Real.log (6 * C_rat ^ 2 + 2) + 60 * ε_len * (M : ℝ)) := by
      have hterm : ∀ k : ℕ, w_step k ≤
          Real.exp (if k < K_init then Real.log (6 * C_rat ^ 2 + 2) else 60 * ε_len) := by
        intro k; rw [hw_step]; dsimp only; split_ifs with hk
        · have h6c_pos : 0 < 6 * C_rat ^ 2 + 2 := by nlinarith only [hC_rat_gt1]
          rw [Real.exp_log h6c_pos]; nlinarith only [hC_rat_gt1]
        · calc 1 + 50 * ε_len ≤ 1 + 60 * ε_len := by linarith only [hε_len_pos]
            _ ≤ Real.exp (60 * ε_len) := by linarith only [Real.add_one_le_exp (60 * ε_len)]
      have hprod_exp : ∀ M : ℕ, ∏ k ∈ Finset.range M, w_step k ≤
          Real.exp (∑ k ∈ Finset.range M,
            if k < K_init then Real.log (6 * C_rat ^ 2 + 2) else 60 * ε_len) := by
        intro M; induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
          exact mul_le_mul ih (hterm m) (hw_step_pos m).le (Real.exp_nonneg _)
      intro M
      refine (hprod_exp M).trans (Real.exp_le_exp.mpr ?_)
      have hsum_split : (∑ k ∈ Finset.range M,
          if k < K_init then Real.log (6 * C_rat ^ 2 + 2) else 60 * ε_len) =
          (((Finset.range M).filter (· < K_init)).card : ℝ) * Real.log (6 * C_rat ^ 2 + 2) +
          (((Finset.range M).filter (fun k ↦ ¬ k < K_init)).card : ℝ) * (60 * ε_len) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      rw [hsum_split]
      have hsub_f : (Finset.range M).filter (· < K_init) ⊆ Finset.range K_init :=
        fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      have hc1 : (((Finset.range M).filter (· < K_init)).card : ℝ) ≤ (K_init : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_f).trans (Finset.card_range K_init).le
      have hc2 : (((Finset.range M).filter (fun k ↦ ¬ k < K_init)).card : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (Finset.card_filter_le (Finset.range M) (fun k ↦ ¬ k < K_init)).trans
          (Finset.card_range M).le
      have hlog_pos : 0 < Real.log (6 * C_rat ^ 2 + 2) :=
        Real.log_pos (by nlinarith only [hC_rat_gt1])
      nlinarith only [hc1, hc2, hlog_pos, hε_len_pos]
    have hexp_lt :
        2 * ((K_init : ℝ) * Real.log (6 * C_rat ^ 2 + 2)) +
        60 * ε_len * ((M_pos : ℝ) + (M_neg : ℝ)) - (3 * (η_gap / 2) * L - 1) <
        -Real.log (2 * K + 2) := by
      have hlog_rat : 0 < Real.log (6 * C_rat ^ 2 + 2) :=
        Real.log_pos (by nlinarith only [hC_rat_gt1])
      have hlog_rem : 0 < Real.log (C_rem + 2) := Real.log_pos (by linarith only [hC_rem_gt1])
      have hK_part : 2 * (14 * B * δ_frac * L) * Real.log (6 * C_rat ^ 2 + 2) ≤
          (3 / 10) * (η_gap * L) := by
        have hden_rat_pos : 0 < 100 * B * Real.log (6 * C_rat ^ 2 + 2) + 10 := by
          have h100B : 0 < 100 * B * Real.log (6 * C_rat ^ 2 + 2) :=
            mul_pos (mul_pos (by linarith only) hB) hlog_rat
          linarith only [h100B]
        have h1 : δ_frac * (100 * B * Real.log (6 * C_rat ^ 2 + 2) + 10) ≤ η_min :=
          (le_div_iff₀ hden_rat_pos).mp hδ_frac_le2
        have h2 : 100 * (δ_frac * B * Real.log (6 * C_rat ^ 2 + 2)) ≤ η_gap := by
          nlinarith only [h1, hδ_frac_pos, hη_min_le_gap]
        calc 2 * (14 * B * δ_frac * L) * Real.log (6 * C_rat ^ 2 + 2)
            = 28 * (δ_frac * B * Real.log (6 * C_rat ^ 2 + 2)) * L := by ring
          _ ≤ 28 * (η_gap / 100) * L := by nlinarith only [h2, hL_pos]
          _ ≤ (3 / 10) * (η_gap * L) := by nlinarith only [hη_gap_pos, hL_pos]
      have hM_sum : (M_pos : ℝ) + (M_neg : ℝ) ≤ 14 * B * L + C_add := by
        have hMp_le : (M_pos : ℝ) ≤ (xs_pos.length : ℝ) := by
          rw [hM_pos]; exact Nat.cast_le.mpr (min_le_left _ _)
        have hMn_le : (M_neg : ℝ) ≤ (xs_neg.length : ℝ) := by
          rw [hM_neg]; exact Nat.cast_le.mpr (min_le_left _ _)
        have hlen_c :
            (xs_pos.length : ℝ) + (xs_neg.length : ℝ) ≤ (2 * B + 2 * ε₀) * (6 * L) + C_add := by
          exact_mod_cast hlen_sum
        rw [hε₀_eq] at hlen_c
        have hsq : ε_len ^ 2 ≤ 1 := by nlinarith only [hε_len_pos, hε_len_le1]
        have h1 : (2 * B + 2 * (ε_len ^ 2 * B / 32)) * (6 * L) ≤ 14 * B * L := by
          calc (2 * B + 2 * (ε_len ^ 2 * B / 32)) * (6 * L)
              ≤ ((7 / 3) * B) * (6 * L) :=
                mul_le_mul_of_nonneg_right (by nlinarith only [hsq, hB]) (by positivity)
            _ = 14 * B * L := by ring
        linarith only [hMp_le, hMn_le, hlen_c, h1]
      have hε_part : 60 * ε_len * ((M_pos : ℝ) + (M_neg : ℝ)) ≤ (7 / 10) * (η_gap * L) + 3 := by
        have hεB : ε_len * B ≤ η_gap / 2000 := by
          have hB_le : B ≤ B + η_gap := by linarith only [hη_gap_pos]
          nlinarith only [hε_gap_mul, hB_le, hε_len_pos]
        have hδ_le : δ ≤ 3 * L := by
          have h1 : δ + 2 ≤ L_min := (le_max_left _ _).trans ((le_max_right _ _).trans hL_min_bd1)
          have h2 : L_min ≤ 3 * L := by linarith only [hL_ge]
          linarith only [h1, h2]
        have hC_3L : C_add ≤ 3 * B * (3 * L) + 4 := by
          rw [hC_add_eq, hε₀_eq]
          have hsq : ε_len ^ 2 ≤ 1 := by nlinarith only [hε_len_pos, hε_len_le1]
          have hBδ : (2 * B + 2 * (ε_len ^ 2 * B / 32)) * (2 * δ / 3) ≤ 3 * B * (3 * L) := by
            have h1 : 2 * B + 2 * (ε_len ^ 2 * B / 32) ≤ 3 * B := by nlinarith only [hsq, hB]
            have h2 : 2 * δ / 3 ≤ 3 * L := by linarith only [hδ_pos, hδ_le]
            nlinarith only [h1, h2, hB, hδ_pos]
          linarith only [hBδ]
        have hsum_23 : (M_pos : ℝ) + (M_neg : ℝ) ≤ 23 * B * L + 4 := by
          linarith only [hM_sum, hC_3L]
        have h1 : 60 * ε_len * ((M_pos : ℝ) + (M_neg : ℝ)) ≤ 60 * ε_len * (23 * B * L + 4) :=
          mul_le_mul_of_nonneg_left hsum_23 (mul_nonneg (by linarith only) hε_len_pos.le)
        have h2 : 1380 * (ε_len * B) * L ≤ 1380 * (η_gap / 2000) * L := by
          nlinarith only [hεB, hL_pos]
        have h3 : 1380 * (η_gap / 2000) * L ≤ (7 / 10) * (η_gap * L) := by
          nlinarith only [hη_gap_pos, hL_pos]
        have h4 : 240 * ε_len ≤ 3 := by linarith only [hε_len_le1]
        linarith only [h1, h2, h3, h4]
      have htail_mul : 10 * ((C_add + 9) * Real.log (C_rem + 2) +
          2 * (C_add + 9) * Real.log (6 * C_rat ^ 2 + 2) +
          Real.log (2 * K + 2) + 20) ≤ L_min * η_min :=
        (div_le_iff₀ hη_min_pos).mp (by linarith only [hL_min_bd3])
      have hL3 : L_min ≤ 3 * L := by linarith only [hL_ge]
      have hL_prod : L_min * η_min ≤ 3 * (η_gap * L) := by
        nlinarith only [hL3, hη_min_pos, hη_min_le_gap, hL_pos]
      have htail_3L : (C_add + 9) * Real.log (C_rem + 2) +
          2 * (C_add + 9) * Real.log (6 * C_rat ^ 2 + 2) +
          Real.log (2 * K + 2) + 20 ≤ (3 / 10) * (η_gap * L) := by
        linarith only [htail_mul, hL_prod]
      have hK_init_9 : (K_init : ℝ) ≤ 14 * B * δ_frac * L + C_add + 9 := by
        linarith only [hK_init_le]
      have hK_mul' := mul_le_mul_of_nonneg_right hK_init_9 hlog_rat.le
      have hK_mul : 2 * ((K_init : ℝ) * Real.log (6 * C_rat ^ 2 + 2)) ≤
          2 * (14 * B * δ_frac * L) * Real.log (6 * C_rat ^ 2 + 2) +
          2 * (C_add + 9) * Real.log (6 * C_rat ^ 2 + 2) := by
        linarith only [hK_mul']
      have hrem_nn : 0 ≤ (C_add + 9) * Real.log (C_rem + 2) :=
        mul_nonneg (by linarith only [hC_add_pos]) hlog_rem.le
      have hhalf : 3 * (η_gap / 2) * L = (3 / 2) * (η_gap * L) := by ring
      have h100' : 100 ≤ 3 * (η_gap * L) := by linarith only [h100_3L]
      rw [hhalf]; linarith only [hK_mul, hK_part, hε_part, htail_3L, hrem_nn, h100']
    rw [hP_step]
    calc ((∏ k ∈ Finset.range M_pos, w_step k) * (∏ k ∈ Finset.range M_neg, w_step k)) *
          Real.exp (-(3 * (η_gap / 2) * L - 1))
        ≤ (Real.exp ((K_init : ℝ) * Real.log (6 * C_rat ^ 2 + 2) + 60 * ε_len * (M_pos : ℝ)) *
            Real.exp ((K_init : ℝ) * Real.log (6 * C_rat ^ 2 + 2) + 60 * ε_len * (M_neg : ℝ))) *
          Real.exp (-(3 * (η_gap / 2) * L - 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hprod_bound M_pos) (hprod_bound M_neg)
              (Finset.prod_nonneg fun k _ ↦ (hw_step_pos k).le) (Real.exp_nonneg _))
            (Real.exp_nonneg _)
      _ = Real.exp (2 * ((K_init : ℝ) * Real.log (6 * C_rat ^ 2 + 2)) +
            60 * ε_len * ((M_pos : ℝ) + (M_neg : ℝ)) - (3 * (η_gap / 2) * L - 1)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-Real.log (2 * K + 2)) := Real.exp_le_exp.mpr hexp_lt.le
      _ = (2 * K + 2)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by linarith only [hK])]
  have hu_bound : ∀ u ∈ X, ‖paleyWienerRep B_in 1 f_tot_0 (u : ℂ)‖ ≤
      (2 * K + 2)⁻¹ * ‖paleyWienerRep B_in 1 f_tot_0 (c' : ℂ)‖ := by
    intro u huX
    obtain ⟨x, hx_eq⟩ : ∃ y, y = u - c' := ⟨_, rfl⟩
    have hx_X' : x ∈ X' := by rw [hx_eq, hX']; exact ⟨u, huX, rfl⟩
    have hx_rep : paleyWienerRep B_in 1 f_tot_0 (u : ℂ) =
        paleyWienerRep B_s0 1 g_pair (x : ℂ) *
          ((Real.sinc (Real.pi * δ_damp * x) ^ m_damp : ℝ) : ℂ) := by
      rw [hrep_eq (u : ℂ), hf_tot_tr (u : ℂ), ← Complex.ofReal_add,
        ← sub_eq_add_neg, ← hx_eq, hg_damp_mul, hg_sinc_real x]
    by_cases hx_in : |x| ≤ 3 * L
    · have hx_bounds := abs_le.mp hx_in
      have hx_ne0 : x ≠ 0 := fun h ↦ by
        have := hX'_away x hx_X'; rw [h, abs_zero] at this; linarith only [this, hδ_pos]
      have hg_pair_zero : paleyWienerRep B_s0 1 g_pair (x : ℂ) = 0 := by
        rcases lt_or_gt_of_ne hx_ne0 with hx_neg | hx_pos
        · obtain ⟨i, hi_len, hx_i⟩ := List.mem_iff_getElem.mp
            (hmem_xs_neg x hx_X' hx_neg (by linarith only [hx_bounds.1]))
          rw [← hx_i]; exact hg_pair_xn' i hi_len
        · obtain ⟨i, hi_len, hx_i⟩ := List.mem_iff_getElem.mp
            (hmem_xs_pos x hx_X' hx_pos hx_bounds.2)
          rw [← hx_i]; exact hg_pair_xp' i hi_len
      rw [hx_rep, hg_pair_zero, zero_mul, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr (by linarith only [hK])) hc'_pos.le
    · push Not at hx_in
      have hsinc_le_exp : |Real.sinc (Real.pi * δ_damp * x)| ≤ Real.exp (-1) := by
        have habs_eq :
            |Real.sinc (Real.pi * δ_damp * x)| = |Real.sinc (Real.pi * δ_damp * |x|)| := by
          rcases le_total 0 x with hx_nn | hx_neg
          · rw [abs_of_nonneg hx_nn]
          · rw [abs_of_nonpos hx_neg, mul_neg, Real.sinc_neg]
        have hu_gt_pi : Real.pi < Real.pi * δ_damp * |x| := by
          have h1 : 1 < δ_damp * |x| := by
            rw [hδ_damp, one_div_mul_eq_div, one_lt_div (mul_pos (by linarith only) hL_pos)]
            exact hx_in
          nlinarith only [Real.pi_pos, h1]
        have h13_le_exp : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
          have h16 := Real.add_one_le_exp (-(1 / 6 : ℝ)); norm_num at h16
          calc (1 / 3 : ℝ) ≤ (5 / 6 : ℝ) ^ 6 := by norm_num
            _ ≤ (Real.exp (-(1 / 6 : ℝ))) ^ 6 := pow_le_pow_left₀ (by norm_num) h16 6
            _ = Real.exp (-1) := by rw [← exp_natCast_mul]; congr 1; norm_num
        have h3_le_pi : (3 : ℝ) ≤ Real.pi := by
          have hs := Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi / 6)
          rw [Real.sin_pi_div_six] at hs; linarith only [hs]
        calc |Real.sinc (Real.pi * δ_damp * x)|
              = |Real.sinc (Real.pi * δ_damp * |x|)| := habs_eq
          _ ≤ (Real.pi * δ_damp * |x|)⁻¹ :=
              (abs_sinc_le_of_pos (lt_trans Real.pi_pos hu_gt_pi)).trans (min_le_right _ _)
          _ ≤ Real.pi⁻¹ := by
              rw [← one_div, ← one_div]; exact one_div_le_one_div_of_le Real.pi_pos hu_gt_pi.le
          _ ≤ 1 / 3 := by
              rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) h3_le_pi
          _ ≤ Real.exp (-1) := h13_le_exp
      have hsinc_exp : |Real.sinc (Real.pi * δ_damp * x)| ^ m_damp ≤
          Real.exp (-(3 * (η_gap / 2) * L - 1)) := by
        have hfl_raw := hm_damp_def ▸ (Nat.lt_floor_add_one (3 * (η_gap / 2) * L)).le
        have hfl : 3 * (η_gap / 2) * L - 1 ≤ (m_damp : ℝ) := by linarith only [hfl_raw]
        calc |Real.sinc (Real.pi * δ_damp * x)| ^ m_damp
            ≤ (Real.exp (-1)) ^ m_damp := pow_le_pow_left₀ (abs_nonneg _) hsinc_le_exp m_damp
          _ = Real.exp (-(m_damp : ℝ)) := by rw [← exp_natCast_mul]; ring_nf
          _ ≤ Real.exp (-(3 * (η_gap / 2) * L - 1)) := Real.exp_le_exp.mpr (by linarith only [hfl])
      calc ‖paleyWienerRep B_in 1 f_tot_0 (u : ℂ)‖
          = ‖paleyWienerRep B_s0 1 g_pair (x : ℂ)‖ *
              |Real.sinc (Real.pi * δ_damp * x)| ^ m_damp := by
            rw [hx_rep, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
        _ ≤ (P_step * ‖paleyWienerRep B_s0 1 g_pair 0‖) * Real.exp (-(3 * (η_gap / 2) * L - 1)) :=
            mul_le_mul (hg_pair_tail' x hx_in) hsinc_exp
              (pow_nonneg (abs_nonneg _) _) (mul_nonneg hP_step_pos.le hg_pair_0.le)
        _ = (P_step * Real.exp (-(3 * (η_gap / 2) * L - 1))) *
              ‖paleyWienerRep B_in 1 f_tot_0 (c' : ℂ)‖ := by rw [h0_eq]; ring
        _ ≤ (2 * K + 2)⁻¹ * ‖paleyWienerRep B_in 1 f_tot_0 (c' : ℂ)‖ :=
            mul_le_mul_of_nonneg_right hP_step_le hc'_pos.le
  have hsSup_le : sSup ((fun u : ℝ ↦ ‖paleyWienerRep B_in 1 f_tot_0 (u : ℂ)‖) '' X) ≤
      (2 * K + 2)⁻¹ * ‖paleyWienerRep B_in 1 f_tot_0 (c' : ℂ)‖ := by
    rcases X.eq_empty_or_nonempty with rfl | hXne
    · simp only [Set.image_empty, Real.sSup_empty]
      exact mul_nonneg (inv_nonneg.mpr (by linarith only [hK])) hc'_pos.le
    · exact csSup_le (hXne.image _) (by rintro _ ⟨u, huX, rfl⟩; exact hu_bound u huX)
  calc K * sSup ((fun u : ℝ ↦ ‖paleyWienerRep B_in 1 f_tot_0 (u : ℂ)‖) '' X)
      ≤ K * ((2 * K + 2)⁻¹ * ‖paleyWienerRep B_in 1 f_tot_0 (c' : ℂ)‖) :=
        mul_le_mul_of_nonneg_left hsSup_le hK.le
    _ < 1 * ‖paleyWienerRep B_in 1 f_tot_0 (c' : ℂ)‖ := by
        rw [← mul_assoc]; refine mul_lt_mul_of_pos_right ?_ hc'_pos
        rw [mul_inv_lt_iff₀ (by linarith only [hK])]; linarith only [hK]
    _ = ‖paleyWienerRep B_in 1 f_tot_0 (c' : ℂ)‖ := one_mul _

/-- **Explicit localized sinc-product witness**: if `X ⊆ ℝ` is uniformly discrete, `0 < B_in`, and
`lowerUniformDensity X < 2 * B_in`, then for every `K > 0` there exist `f ∈ PW_{B_in}^1` and
`t₀ : ℝ` violating the sampling bound with constant `K`. -/
theorem exists_pw_witness_of_lowerUniformDensity_lt_two_mul {B_in : ℝ} (hB_in : 0 < B_in)
    {X : Set ℝ} (hX : Metric.IsUniformlyDiscrete X) (hD_in : lowerUniformDensity X < 2 * B_in)
    {K : ℝ} (hK : 0 < K) : ∃ f : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B_in 1 f ∧
      ∃ t₀ : ℝ, K * sSup ((fun x : ℝ ↦ ‖paleyWienerRep B_in 1 f (x : ℂ)‖) '' X) <
        ‖paleyWienerRep B_in 1 f (t₀ : ℂ)‖ := by
  classical
  obtain ⟨δ, hδ⟩ := hX
  obtain ⟨η_gap, hη_gap⟩ :
      ∃ g, g = min (B_in / 4) ((2 * B_in - lowerUniformDensity X) / 4) := ⟨_, rfl⟩
  have hη_gap_pos : 0 < η_gap := by
    have : 0 < 2 * B_in - lowerUniformDensity X := sub_pos.mpr hD_in; rw [hη_gap]; positivity
  obtain ⟨B, hB_eq⟩ : ∃ b, b = B_in - η_gap := ⟨_, rfl⟩
  have hB : 0 < B := by
    have h1 : η_gap ≤ B_in / 4 := hη_gap ▸ min_le_left _ _; rw [hB_eq]; linarith only [hB_in, h1]
  have hD : lowerUniformDensity X ≤ 2 * B := by
    have h2 : η_gap ≤ (2 * B_in - lowerUniformDensity X) / 4 := hη_gap ▸ min_le_right _ _
    rw [hB_eq]; linarith only [hD_in, h2]
  obtain ⟨η, B₀, C_rat, C_rem, ε_len, ε₀, δ_frac, C_add, L_min,
    hη, hη_eq, hB₀, hB₀_eq, hC_rat_gt1, hC_rat_eq, hC_rem_gt1, hC_rem_eq,
    hε_len_pos, hε_len_le1, hε_len_le2, _, hε₀, hε₀_eq, hδ_frac_pos, hδ_frac_le, hδ_frac_le14,
    hδ_frac_le2, hC_add_pos, hC_add_eq, hL_min_pos, hL_min_bd1, hL_min_15, hL_min_bd2,
    hL_min_bd3⟩ := exists_witness_parameters hB hη_gap_pos hδ.1 hK
  obtain ⟨η_min, hη_min⟩ : ∃ m, m = min η η_gap := ⟨_, rfl⟩
  have hη_min_pos : 0 < η_min := hη_min ▸ lt_min hη hη_gap_pos
  have hη_min_le_gap : η_min ≤ η_gap := hη_min ▸ min_le_right _ _
  obtain ⟨c', L, hL_ge, hX'_away, hX'_bal_raw, hpos_cap, hneg_cap, hX'_pos_raw, hX'_neg_raw⟩ :=
    exists_subnyquist_window hB hε₀ hδ_frac_pos hδ_frac_le hL_min_pos hδ hD
  have hL_pos : 0 < L := by
    have : 0 < L_min / 3 := div_pos hL_min_pos (by norm_num); linarith only [this, hL_ge]
  obtain ⟨X', hX'⟩ : ∃ s, s = (fun u : ℝ ↦ u - c') '' X := ⟨_, rfl⟩
  have hX'_ud : Metric.IsUniformlyDiscreteWith δ X' := ⟨hδ.1, by
    rw [hX']; rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    have huv : u ≠ v := fun h ↦ hne (congrArg (fun w ↦ w - c') h)
    simpa [Real.dist_eq, sub_sub_sub_cancel_right] using hδ.2 hu hv huv⟩
  have hX'_bal : ∀ y ∈ Icc (δ_frac * (3 * L)) (3 * L),
      ((X' ∩ Icc (-y) y).ncard : ℝ) ≤ (2 * B + 2 * ε₀) * (2 * y) + C_add := by
    rw [hC_add_eq, hX']; exact hX'_bal_raw
  have hX'_pos : ∀ y ∈ Icc (δ_frac * (3 * L)) (3 * L),
      ((X' ∩ Ioc 0 y).ncard : ℝ) ≤ (2 * B + 4 * ε₀) * y + C_add := by
    rw [hC_add_eq, hX']; exact hX'_pos_raw
  have hX'_neg : ∀ y ∈ Icc (δ_frac * (3 * L)) (3 * L),
      ((X' ∩ Ico (-y) 0).ncard : ℝ) ≤ (2 * B + 4 * ε₀) * y + C_add := by
    rw [hC_add_eq, hX']; exact hX'_neg_raw
  have hX'_away' : ∀ u ∈ X', δ / 6 ≤ |u| := by rw [hX']; exact hX'_away
  obtain ⟨Sfin, hSfin_def⟩ :
      ∃ s, s = (hX'_ud.finite_inter_Icc (-3 * L) (3 * L)).toFinset := ⟨_, rfl⟩
  obtain ⟨Spos, hSpos_def⟩ : ∃ s, s = Sfin.filter (fun u ↦ 0 < u) := ⟨_, rfl⟩
  obtain ⟨Sneg, hSneg_def⟩ : ∃ s, s = Sfin.filter (fun u ↦ u < 0) := ⟨_, rfl⟩
  have hSfin_split : Sfin.card = Spos.card + Sneg.card := by
    have hdisj : Disjoint Spos Sneg := by
      rw [hSpos_def, hSneg_def]
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_gt h1 h2
    have hunion : Spos ∪ Sneg = Sfin := by
      ext u; simp only [hSpos_def, hSneg_def, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hu ↦ ?_⟩
      have huX : u ∈ X' := ((hX'_ud.finite_inter_Icc _ _).mem_toFinset.mp (hSfin_def ▸ hu)).1
      have hne0 : u ≠ 0 := fun h ↦ by
        have := hX'_away' u huX; rw [h, abs_zero] at this; linarith [hδ.1]
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · exact Or.inr ⟨hu, hneg⟩
      · exact Or.inl ⟨hu, hpos⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  obtain ⟨xs_pos, hxs_pos_def⟩ : ∃ l, l = Spos.toList.mergeSort (fun a b ↦ |a| ≤ |b|) := ⟨_, rfl⟩
  obtain ⟨xs_neg, hxs_neg_def⟩ : ∃ l, l = Sneg.toList.mergeSort (fun a b ↦ |a| ≤ |b|) := ⟨_, rfl⟩
  have hpos_perm : xs_pos.Perm Spos.toList := hxs_pos_def ▸ List.mergeSort_perm _ _
  have hneg_perm : xs_neg.Perm Sneg.toList := hxs_neg_def ▸ List.mergeSort_perm _ _
  have hpos_sorted : xs_pos.Pairwise (fun a b ↦ |a| ≤ |b|) :=
    hxs_pos_def ▸ List.pairwise_mergeSort' (fun a b ↦ |a| ≤ |b|) Spos.toList
  have hneg_sorted : xs_neg.Pairwise (fun a b ↦ |a| ≤ |b|) :=
    hxs_neg_def ▸ List.pairwise_mergeSort' (fun a b ↦ |a| ≤ |b|) Sneg.toList
  have hpos_nodup : xs_pos.Nodup := hpos_perm.nodup_iff.mpr (Finset.nodup_toList Spos)
  have hneg_nodup : xs_neg.Nodup := hneg_perm.nodup_iff.mpr (Finset.nodup_toList Sneg)
  have hpos_mem : ∀ u ∈ xs_pos, u ∈ X' ∧ 0 < u ∧ u ≤ 3 * L := fun u hu ↦ by
    have h1 := Finset.mem_filter.mp (hSpos_def ▸ Finset.mem_toList.mp (hpos_perm.mem_iff.mp hu))
    have h2 := (hX'_ud.finite_inter_Icc _ _).mem_toFinset.mp (hSfin_def ▸ h1.1)
    exact ⟨h2.1, h1.2, h2.2.2⟩
  have hneg_mem : ∀ u ∈ xs_neg, u ∈ X' ∧ u < 0 ∧ -3 * L ≤ u := fun u hu ↦ by
    have h1 := Finset.mem_filter.mp (hSneg_def ▸ Finset.mem_toList.mp (hneg_perm.mem_iff.mp hu))
    have h2 := (hX'_ud.finite_inter_Icc _ _).mem_toFinset.mp (hSfin_def ▸ h1.1)
    exact ⟨h2.1, h1.2, h2.2.1⟩
  have hmem_xs_pos : ∀ x ∈ X', 0 < x → x ≤ 3 * L → x ∈ xs_pos := fun x hxX hx0 hxhi ↦ by
    rw [hpos_perm.mem_iff, Finset.mem_toList, hSpos_def, Finset.mem_filter, hSfin_def,
      (hX'_ud.finite_inter_Icc (-3 * L) (3 * L)).mem_toFinset]
    exact ⟨⟨hxX, by linarith only [hx0, hL_pos], hxhi⟩, hx0⟩
  have hmem_xs_neg : ∀ x ∈ X', x < 0 → -3 * L ≤ x → x ∈ xs_neg := fun x hxX hx0 hxlo ↦ by
    rw [hneg_perm.mem_iff, Finset.mem_toList, hSneg_def, Finset.mem_filter, hSfin_def,
      (hX'_ud.finite_inter_Icc (-3 * L) (3 * L)).mem_toFinset]
    exact ⟨⟨hxX, hxlo, by linarith only [hx0, hL_pos]⟩, hx0⟩
  have hlen_sum :
      ((xs_pos.length + xs_neg.length : ℕ) : ℝ) ≤ (2 * B + 2 * ε₀) * (6 * L) + C_add := by
    have h1 : xs_pos.length + xs_neg.length = (X' ∩ Icc (-3 * L) (3 * L)).ncard := by
      rw [hpos_perm.length_eq, hneg_perm.length_eq, Finset.length_toList, Finset.length_toList,
        ← hSfin_split, hSfin_def,
        Set.ncard_eq_toFinset_card (X' ∩ Icc (-3 * L) (3 * L)) (hX'_ud.finite_inter_Icc _ _)]
    rw [h1, show (-3 : ℝ) * L = -(3 * L) by ring]
    have h23 : (2 * B + 2 * ε₀) * (2 * (3 * L)) + C_add =
        (2 * B + 2 * ε₀) * (6 * L) + C_add := by ring
    exact h23 ▸ hX'_bal (3 * L) ⟨by nlinarith [hδ_frac_le, hL_pos], le_rfl⟩
  have hpos_len_le : (xs_pos.length : ℝ) ≤ (2 * B + 2 * ε₀) * (3 * L) + 3 := by
    have h1 : xs_pos.length = (X' ∩ Ioc 0 (3 * L)).ncard := by
      have heq : (Spos : Set ℝ) = X' ∩ Ioc 0 (3 * L) := by
        ext u; simp only [hSpos_def, hSfin_def, Finset.coe_filter, mem_ofPred_eq,
          (hX'_ud.finite_inter_Icc (-3 * L) (3 * L)).mem_toFinset, mem_inter_iff, mem_Icc, mem_Ioc]
        exact ⟨fun ⟨⟨huX, _, hhi⟩, hpos⟩ ↦ ⟨huX, hpos, hhi⟩,
          fun ⟨huX, hpos, hhi⟩ ↦ ⟨⟨huX, by linarith, hhi⟩, hpos⟩⟩
      rw [hpos_perm.length_eq, Finset.length_toList, ← Set.ncard_coe_finset, heq]
    rw [h1, hX']; exact hpos_cap
  have hneg_len_le : (xs_neg.length : ℝ) ≤ (2 * B + 2 * ε₀) * (3 * L) + 3 := by
    have h1 : xs_neg.length = (X' ∩ Ico (-3 * L) 0).ncard := by
      have heq : (Sneg : Set ℝ) = X' ∩ Ico (-3 * L) 0 := by
        ext u; simp only [hSneg_def, hSfin_def, Finset.coe_filter, mem_ofPred_eq,
          (hX'_ud.finite_inter_Icc (-3 * L) (3 * L)).mem_toFinset, mem_inter_iff, mem_Icc, mem_Ico]
        exact ⟨fun ⟨⟨huX, hlo, _⟩, hneg⟩ ↦ ⟨huX, hlo, hneg⟩,
          fun ⟨huX, hlo, hneg⟩ ↦ ⟨⟨huX, hlo, by linarith⟩, hneg⟩⟩
      rw [hneg_perm.length_eq, Finset.length_toList, ← Set.ncard_coe_finset, heq]
    rw [h1, hX']; exact hneg_cap
  have hxs_sep : ∀ {xs : List ℝ}, xs.Pairwise (fun a b ↦ |a| ≤ |b|) → xs.Nodup →
      (∀ u ∈ xs, u ∈ X') → ∀ (i : ℕ) (hi : i < xs.length),
      ((i / 3 : ℕ) : ℝ) * δ ≤ |xs[i]'hi| := by
    intro xs hsorted hnodup hmem i hi
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · by_contra hlt; push Not at hlt
      obtain ⟨u, hu_eq⟩ : ∃ v, v = ((i / 3 : ℕ) : ℝ) * δ := ⟨_, rfl⟩
      have hu_nn : 0 ≤ u := hu_eq ▸ mul_nonneg (Nat.cast_nonneg _) hδ.1.le
      let pref : Finset ℝ := (Finset.range (i + 1)).image fun j ↦
        if hj : j < xs.length then xs[j]'hj else 0
      have hsub : (pref : Set ℝ) ⊆ X' ∩ Icc (-u) u := by
        intro y hy; obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
        have hj_lt : j < xs.length := Nat.lt_of_le_of_lt hj_le hi
        rw [dite_eq_left hj_lt]
        have hle : |xs[j]'hj_lt| ≤ |xs[i]'hi| := by
          rcases eq_or_lt_of_le hj_le with rfl | hlt_ji
          · exact le_rfl
          · simpa only [List.get_eq_getElem] using
              hsorted.rel_get_of_lt (a := ⟨j, hj_lt⟩) (b := ⟨i, hi⟩) hlt_ji
        exact ⟨hmem _ (List.getElem_mem hj_lt), abs_le.mp (hle.trans (hu_eq ▸ hlt.le))⟩
      have hcard : pref.card = i + 1 := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro j₁ hj₁ j₂ hj₂ heq
        have hj₁_lt : j₁ < xs.length :=
          Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)) hi
        have hj₂_lt : j₂ < xs.length :=
          Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)) hi
        dsimp only at heq; rw [dite_eq_left hj₁_lt, dite_eq_left hj₂_lt] at heq
        exact (List.Nodup.getElem_inj_iff hnodup).mp heq
      have hmul :=
        hX'_ud.finset_card_mul_le_of_subset_Icc (by linarith only [hu_nn] : -u ≤ u) pref hsub
      rw [hcard, hu_eq] at hmul
      have hcast_i : 3 * ((i / 3 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.mul_div_le i 3
      have hmul_cast : 3 * ((i / 3 : ℕ) : ℝ) * δ ≤ (i : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hcast_i hδ.1.le
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi0
      have hiδ : 0 < (i : ℝ) * δ := mul_pos (by linarith only [hi1]) hδ.1
      push_cast at hmul; ring_nf at hmul; linarith only [hmul_cast, hmul, hiδ]
  have hpos_sep : ∀ (i : ℕ) (hi : i < xs_pos.length), ((i / 3 : ℕ) : ℝ) * δ ≤ xs_pos[i]'hi :=
    fun i hi ↦ (abs_of_pos (hpos_mem _ (List.getElem_mem hi)).2.1) ▸
      hxs_sep hpos_sorted hpos_nodup (fun u hu ↦ (hpos_mem u hu).1) i hi
  have hneg_sep : ∀ (i : ℕ) (hi : i < xs_neg.length), ((i / 3 : ℕ) : ℝ) * δ ≤ |xs_neg[i]'hi| :=
    hxs_sep hneg_sorted hneg_nodup (fun u hu ↦ (hneg_mem u hu).1)
  obtain ⟨M_bound, hM_bound⟩ : ∃ n, n = Nat.ceil (2 * 3 * (B + η_gap) * L) + 2 := ⟨_, rfl⟩
  obtain ⟨S_bad, hS_bad⟩ : ∃ s : Finset ℝ,
      s = ((Spos ∪ Sneg) ×ˢ Finset.range M_bound).image
        fun p ↦ ((p.2 + 1 : ℕ) : ℝ) / (2 * |p.1|) := ⟨_, rfl⟩
  obtain ⟨B_s0, hB_s0_mem, hB_s0_not_bad⟩ :=
    (Set.Ioo_infinite
      (by linarith only [hη_gap_pos] : B + η_gap / 4 < B + η_gap / 2)).exists_notMem_finset S_bad
  have hB_s0_lo : B + η_gap / 4 < B_s0 := hB_s0_mem.1
  have hB_s0_hi : B_s0 < B + η_gap / 2 := hB_s0_mem.2
  have hB_s0_pos : 0 < B_s0 := by linarith only [hB, hη_gap_pos, hB_s0_lo]
  obtain ⟨s₀, hs₀, hs₀_real, _⟩ :=
    exists_isPaleyWienerLp_sinc_shift (by positivity : 0 < 2 * B_s0) 0
  rw [show (2 * B_s0) / 2 = B_s0 by ring] at hs₀ hs₀_real
  have h3e_nn : 0 ≤ 2 * (3 - ε_len) * B_s0 * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hε_len_le1]))
      hB_s0_pos.le) hL_pos.le
  obtain ⟨M₀, hM0_def⟩ : ∃ n, n = Nat.floor (2 * (3 - ε_len) * B_s0 * L) := ⟨_, rfl⟩
  have hM0_lt_M_bound : M₀ < M_bound := by
    have h1 : (M₀ : ℝ) ≤ 2 * (3 - ε_len) * B_s0 * L := hM0_def ▸ Nat.floor_le h3e_nn
    have h2 : 2 * (3 - ε_len) * B_s0 * L ≤ 2 * 3 * (B + η_gap) * L := by
      have ha : 3 - ε_len ≤ 3 := by linarith only [hε_len_pos]
      have hb : B_s0 ≤ B + η_gap := by linarith only [hB_s0_hi, hη_gap_pos]
      have hab : (3 - ε_len) * B_s0 ≤ 3 * (B + η_gap) := mul_le_mul ha hb hB_s0_pos.le (by norm_num)
      nlinarith only [hab, hB_s0_pos, hL_pos]
    have h3 : 2 * 3 * (B + η_gap) * L ≤ (Nat.ceil (2 * 3 * (B + η_gap) * L) : ℝ) := Nat.le_ceil _
    have hcast : (M₀ : ℝ) < (M_bound : ℝ) := by rw [hM_bound]; push_cast; linarith only [h1, h2, h3]
    exact Nat.cast_lt.mp hcast
  have hxs_ne_z : ∀ u ∈ Spos ∪ Sneg, ∀ (k : ℕ), k < M₀ →
      |u| ≠ ((k + 1 : ℕ) : ℝ) / (2 * B_s0) := by
    intro u huS k hk heq
    have hk_mem : k ∈ Finset.range M_bound := Finset.mem_range.mpr (lt_trans hk hM0_lt_M_bound)
    have hBs0_eq : ((k + 1 : ℕ) : ℝ) / (2 * |u|) = B_s0 := by
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      rw [heq]; field_simp [hB_s0_pos.ne', hk1_ne]
    exact hB_s0_not_bad
      (hS_bad ▸ Finset.mem_image.mpr ⟨(u, k), Finset.mem_product.mpr ⟨huS, hk_mem⟩, hBs0_eq⟩)
  have hpos_ne_z : ∀ u ∈ xs_pos, ∀ (k : ℕ), k < M₀ →
      u ≠ ((k + 1 : ℕ) : ℝ) / (2 * B_s0) := fun u hu k hk heq ↦
    hxs_ne_z u (Finset.mem_union_left _ (Finset.mem_toList.mp (hpos_perm.mem_iff.mp hu))) k hk
      ((abs_of_pos (hpos_mem u hu).2.1).trans heq)
  have hneg_ne_z : ∀ u ∈ xs_neg, ∀ (k : ℕ), k < M₀ →
      u ≠ -(((k + 1 : ℕ) : ℝ) / (2 * B_s0)) := fun u hu k hk heq ↦
    hxs_ne_z u (Finset.mem_union_right _ (Finset.mem_toList.mp (hneg_perm.mem_iff.mp hu))) k hk
      (by rw [abs_of_neg (hneg_mem u hu).2.1]; linarith only [heq])
  obtain ⟨K_init, hK_init_def⟩ :
      ∃ n, n = Nat.ceil ((2 * B + 2 * ε₀) * (2 * δ_frac * (3 * L)) + C_add + 2) + 2 := ⟨_, rfl⟩
  obtain ⟨g_pair, hg_pair, hK_init_le, hg_pair_xp, hg_pair_xn, hg_pair_0, hg_pair_tail⟩ :=
    exists_paired_zero_witness hB (by linarith only [hη_gap_pos, hB_s0_lo]) hδ.1 hη hη_eq
      hη_gap_pos hB₀ hB₀_eq hC_rat_gt1 hC_rat_eq hε_len_pos hε_len_le1 hε₀ hε₀_eq hδ_frac_pos
      hδ_frac_le hδ_frac_le14 hC_add_pos hL_min_15 hL_min_bd2 hL_ge hL_pos hX'_ud hX'_away'
      hX'_pos hX'_neg hpos_sorted hneg_sorted hpos_nodup hneg_nodup hpos_mem hneg_mem hpos_sep
      hneg_sep hs₀ hs₀_real hM0_def hpos_ne_z hneg_ne_z
  rw [← hK_init_def] at hK_init_le hg_pair_tail
  exact exists_pw_witness_damped_tail hη_gap_pos hB hB_eq hη_min_pos hη_min_le_gap hC_rat_gt1
    hC_rem_gt1 hε_len_pos hε_len_le1 (hη_min ▸ hε_len_le2) hε₀_eq hδ_frac_pos
    (hη_min ▸ hδ_frac_le2) hC_add_pos hC_add_eq (by rw [← hη_eq, ← hB₀_eq]; exact hL_min_bd1)
    hL_min_bd2 (hη_min ▸ hL_min_bd3) hL_ge hL_pos hδ.1 hK hX' hX'_away' hmem_xs_pos hmem_xs_neg
    hlen_sum hpos_len_le hneg_len_le hB_s0_lo hB_s0_hi hB_s0_pos hM0_def hK_init_le hg_pair
    hg_pair_xp hg_pair_xn hg_pair_0 hg_pair_tail
end WitnessConstruction
end Real
