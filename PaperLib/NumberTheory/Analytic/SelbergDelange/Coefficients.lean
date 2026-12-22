module

public import PaperLib.NumberTheory.Analytic.SelbergDelange.ZetaPower
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Selberg–Delange Region, Property P, and Asymptotic Coefficients

This module defines the logarithmic zero-free region `selbergDelangeRegion`, the analytic
property `HasPropertyP`, the holomorphic factors `selbergDelangeHolFactor` and
`selbergDelangeCesaroHolFactor` at `s = 1`, and the resulting Taylor and reciprocal-Gamma
coefficients `selbergDelangeKappa`, `selbergDelangeMu`, `selbergDelangeCesaroKappa`, and
`selbergDelangeCesaroMu`, together with uniform Cauchy estimates and complex Taylor remainder
bounds on a closed disk centered at `s = 1` (Tenenbaum, *Introduction to Analytic and
Probabilistic Number Theory*, GSM 163, Ch. II.5, Theorem 5.2).

## Main declarations

- `AnalyticNumberTheory.selbergDelangeRegion`: logarithmic region
  `1 - c₀ / (1 + max 0 (Real.log |s.im|)) ≤ s.re`.
- `AnalyticNumberTheory.HasPropertyP`: analytic continuation, vertical growth bound, and
  factorization `L(a, s) = ζ(s) ^ w * G(s)` on `1 < s.re`.
- `AnalyticNumberTheory.selbergDelangeHolFactor`, `selbergDelangeCesaroHolFactor`,
  `selbergDelangeKappa`, `selbergDelangeMu`, `selbergDelangeCesaroKappa`,
  `selbergDelangeCesaroMu`: holomorphic factors at `s = 1` and asymptotic coefficients.
- `AnalyticNumberTheory.exists_selbergDelangeHolFactor_closedBall_bound`: uniform disk
  differentiability and norm bound for both holomorphic factors.
- `AnalyticNumberTheory.norm_selbergDelangeCesaroHolFactor_sub_taylor_le`: complex Taylor
  remainder bound for `selbergDelangeCesaroHolFactor` on the half-radius disk.
- `AnalyticNumberTheory.exists_norm_selbergDelangeKappa_le`,
  `AnalyticNumberTheory.exists_norm_selbergDelangeCesaroKappa_le`,
  `AnalyticNumberTheory.exists_norm_selbergDelangeMu_le`,
  `AnalyticNumberTheory.exists_norm_selbergDelangeCesaroMu_le`: uniform coefficient bounds
  for `‖w‖ ≤ 1`.

## References

* Nicolas Robles, *Heath-Brown identities for fractional powers of $ζ$*, arXiv:2608.07198 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace AnalyticNumberTheory

open Complex Metric Set

/-! ### Part 1: Selberg–Delange Region and Property P -/

/-- The logarithmic Selberg–Delange zero-free region
`{s : ℂ | 1 - c₀ / (1 + max 0 (Real.log |s.im|)) ≤ s.re}`. -/
def selbergDelangeRegion (c₀ : ℝ) : Set ℂ :=
  {s : ℂ | 1 - c₀ / (1 + max 0 (Real.log |s.im|)) ≤ s.re}

/-- Definitional expansion of `selbergDelangeRegion`. -/
theorem selbergDelangeRegion_def (c₀ : ℝ) :
    selbergDelangeRegion c₀ =
      {s : ℂ | 1 - c₀ / (1 + max 0 (Real.log |s.im|)) ≤ s.re} := by rfl

/-- Membership characterization for `selbergDelangeRegion`. -/
@[simp]
theorem mem_selbergDelangeRegion {c₀ : ℝ} {s : ℂ} :
    s ∈ selbergDelangeRegion c₀ ↔ 1 - c₀ / (1 + max 0 (Real.log |s.im|)) ≤ s.re := by rfl

/-- Every point with `1 ≤ s.re` belongs to `selbergDelangeRegion c₀` when `0 ≤ c₀`. -/
theorem mem_selbergDelangeRegion_of_one_le_re {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {s : ℂ} (hs : 1 ≤ s.re) :
    s ∈ selbergDelangeRegion c₀ := by
  rw [mem_selbergDelangeRegion]
  have hden : 0 < 1 + max 0 (Real.log |s.im|) := by linarith [le_max_left 0 (Real.log |s.im|)]
  linarith [div_nonneg hc₀ hden.le]

/-- Any closed disk centered at `1` of radius `r ≤ min c₀ 1` lies inside `selbergDelangeRegion c₀`.
-/
theorem closedBall_subset_selbergDelangeRegion {c₀ r : ℝ} (hr : r ≤ min c₀ 1) :
    Metric.closedBall (1 : ℂ) r ⊆ selbergDelangeRegion c₀ := fun s hs ↦ by
  rw [Metric.mem_closedBall, dist_eq_norm] at hs
  rw [mem_selbergDelangeRegion]
  have h1 := abs_le.mp ((Complex.abs_re_le_norm (s - 1)).trans hs)
  have h2 := (Complex.abs_im_le_norm (s - 1)).trans hs
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h1 h2
  have him : |s.im| ≤ 1 := h2.trans (hr.trans (min_le_right _ _))
  have hlog : Real.log |s.im| ≤ 0 := by
    rcases eq_or_lt_of_le (abs_nonneg s.im) with h0 | hpos
    · rw [← h0, Real.log_zero]
    · exact Real.log_nonpos hpos.le him
  rw [max_eq_left hlog, add_zero, div_one]
  linarith [hr.trans (min_le_left _ _)]

/-- Analytic Selberg–Delange property `P(w; c₀, δ, M)`: the Dirichlet series `L(a, s)` factors on
`1 < s.re` as `zetaPow w s * G s`, where `G` is holomorphic on `selbergDelangeRegion c₀` and
satisfies `‖G s‖ ≤ M * (1 + |s.im|) ^ (1 - δ)`. -/
structure HasPropertyP (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (c₀ δ M : ℝ) : Prop where
  /-- The region width constant `c₀` is strictly positive. -/
  hc₀ : 0 < c₀
  /-- The vertical growth saving exponent `δ` is strictly positive. -/
  hδ₀ : 0 < δ
  /-- The vertical growth saving exponent `δ` is at most `1`. -/
  hδ₁ : δ ≤ 1
  /-- The amplitude bound `M` is nonnegative. -/
  hM : 0 ≤ M
  /-- `G` is complex differentiable throughout `selbergDelangeRegion c₀`. -/
  hdiff : DifferentiableOn ℂ G (selbergDelangeRegion c₀)
  /-- Vertical polynomial growth bound `‖G s‖ ≤ M * (1 + |s.im|) ^ (1 - δ)`. -/
  hbound : ∀ s ∈ selbergDelangeRegion c₀, ‖G s‖ ≤ M * (1 + |s.im|) ^ (1 - δ)
  /-- Factorization `LSeries a s = zetaPow w s * G s` on the half-plane `1 < s.re`. -/
  hmul : ∀ s : ℂ, 1 < s.re → LSeries a s = zetaPow w s * G s

/-! ### Part 2: Holomorphic Factors and Asymptotic Coefficients -/

/-- The holomorphic Selberg–Delange factor `G(s) * ((s - 1) * ζ(s)) ^ w / s` near `s = 1`. -/
noncomputable def selbergDelangeHolFactor (G : ℂ → ℂ) (w s : ℂ) : ℂ :=
  G s * zetaOnePow w s / s

/-- Definitional expansion of `selbergDelangeHolFactor`. -/
theorem selbergDelangeHolFactor_def (G : ℂ → ℂ) (w s : ℂ) :
    selbergDelangeHolFactor G w s = G s * zetaOnePow w s / s := by rfl

/-- The Cesàro-1 holomorphic factor `G(s) * ((s - 1) * ζ(s)) ^ w / (s * (s + 1))` near `s = 1`. -/
noncomputable def selbergDelangeCesaroHolFactor (G : ℂ → ℂ) (w s : ℂ) : ℂ :=
  G s * zetaOnePow w s / (s * (s + 1))

/-- Definitional expansion of `selbergDelangeCesaroHolFactor`. -/
theorem selbergDelangeCesaroHolFactor_def (G : ℂ → ℂ) (w s : ℂ) :
    selbergDelangeCesaroHolFactor G w s = G s * zetaOnePow w s / (s * (s + 1)) := by rfl

/-- The `j`-th Taylor coefficient at `s = 1` of `selbergDelangeHolFactor G w`. -/
noncomputable def selbergDelangeKappa (G : ℂ → ℂ) (w : ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j (selbergDelangeHolFactor G w) 1 / (j.factorial : ℂ)

/-- Definitional expansion of `selbergDelangeKappa`. -/
theorem selbergDelangeKappa_def (G : ℂ → ℂ) (w : ℂ) (j : ℕ) :
    selbergDelangeKappa G w j =
      iteratedDeriv j (selbergDelangeHolFactor G w) 1 / (j.factorial : ℂ) := by rfl

/-- The `j`-th Selberg–Delange asymptotic coefficient `κ_j / Γ(w - j)`. -/
noncomputable def selbergDelangeMu (G : ℂ → ℂ) (w : ℂ) (j : ℕ) : ℂ :=
  selbergDelangeKappa G w j / Complex.Gamma (w - (j : ℂ))

/-- Definitional expansion of `selbergDelangeMu`. -/
theorem selbergDelangeMu_def (G : ℂ → ℂ) (w : ℂ) (j : ℕ) :
    selbergDelangeMu G w j = selbergDelangeKappa G w j / Complex.Gamma (w - (j : ℂ)) := by rfl

/-- The `j`-th Taylor coefficient at `s = 1` of `selbergDelangeCesaroHolFactor G w`. -/
noncomputable def selbergDelangeCesaroKappa (G : ℂ → ℂ) (w : ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j (selbergDelangeCesaroHolFactor G w) 1 / (j.factorial : ℂ)

/-- Definitional expansion of `selbergDelangeCesaroKappa`. -/
theorem selbergDelangeCesaroKappa_def (G : ℂ → ℂ) (w : ℂ) (j : ℕ) :
    selbergDelangeCesaroKappa G w j =
      iteratedDeriv j (selbergDelangeCesaroHolFactor G w) 1 / (j.factorial : ℂ) := by rfl

/-- The `j`-th Cesàro-1 Selberg–Delange asymptotic coefficient `κ^I_j / Γ(w - j)`. -/
noncomputable def selbergDelangeCesaroMu (G : ℂ → ℂ) (w : ℂ) (j : ℕ) : ℂ :=
  selbergDelangeCesaroKappa G w j / Complex.Gamma (w - (j : ℂ))

/-- Definitional expansion of `selbergDelangeCesaroMu`. -/
theorem selbergDelangeCesaroMu_def (G : ℂ → ℂ) (w : ℂ) (j : ℕ) :
    selbergDelangeCesaroMu G w j =
      selbergDelangeCesaroKappa G w j / Complex.Gamma (w - (j : ℂ)) := by rfl

/-- The leading Taylor coefficient `κ_0` equals `G 1`. -/
@[simp]
theorem selbergDelangeKappa_zero (G : ℂ → ℂ) (w : ℂ) : selbergDelangeKappa G w 0 = G 1 := by
  simp [selbergDelangeKappa_def, selbergDelangeHolFactor_def]

/-- The leading Selberg–Delange coefficient `μ_0` equals `G 1 / Γ(w)`. -/
@[simp]
theorem selbergDelangeMu_zero (G : ℂ → ℂ) (w : ℂ) :
    selbergDelangeMu G w 0 = G 1 / Complex.Gamma w := by
  simp [selbergDelangeMu_def]

/-- The leading Cesàro-1 Taylor coefficient `κ^I_0` equals `G 1 / 2`. -/
@[simp]
theorem selbergDelangeCesaroKappa_zero (G : ℂ → ℂ) (w : ℂ) :
    selbergDelangeCesaroKappa G w 0 = G 1 / 2 := by
  simp only [selbergDelangeCesaroKappa_def, iteratedDeriv_zero, selbergDelangeCesaroHolFactor_def,
    zetaOnePow_one, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  norm_num

/-- The leading Cesàro-1 coefficient `μ^I_0` equals `G 1 / (2 * Γ(w))`. -/
theorem selbergDelangeCesaroMu_zero (G : ℂ → ℂ) (w : ℂ) :
    selbergDelangeCesaroMu G w 0 = G 1 / (2 * Complex.Gamma w) := by
  simp only [selbergDelangeCesaroMu_def, selbergDelangeCesaroKappa_zero, Nat.cast_zero, sub_zero,
    div_div]

/-! ### Part 3: Cauchy Coefficient Estimates and Complex Taylor Remainder -/

private lemma norm_iteratedDeriv_div_factorial_le {f : ℂ → ℂ} {c : ℂ} {R B : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R))
    (hB : ∀ z ∈ Metric.closedBall c R, ‖f z‖ ≤ B) (n : ℕ) :
    ‖iteratedDeriv n f c / (n.factorial : ℂ)‖ ≤ B / R ^ n := by
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    (hf.mono Metric.closure_ball_subset_closedBall).diffContOnCl
    fun z hz ↦ hB z (Metric.sphere_subset_closedBall hz)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
  exact h1.trans_eq (by ring)

private lemma norm_sub_taylorSum_le {f : ℂ → ℂ} {c : ℂ} {R B : ℝ} (hR : 0 < R) (hB0 : 0 ≤ B)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R))
    (hB : ∀ z ∈ Metric.closedBall c R, ‖f z‖ ≤ B) (K : ℕ) {z : ℂ}
    (hz : z ∈ Metric.closedBall c (R / 2)) :
    ‖f z - ∑ k ∈ Finset.range K, (iteratedDeriv k f c / (k.factorial : ℂ)) * (z - c) ^ k‖ ≤
      (2 * B / R ^ K) * ‖z - c‖ ^ K := by
  have hz_norm : ‖z - c‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  let g : ℕ → ℂ := fun n ↦ (iteratedDeriv n f c / (n.factorial : ℂ)) * (z - c) ^ n
  have hsum : HasSum g (f z) :=
    (Complex.hasSum_taylorSeries_on_ball (hf.mono Metric.ball_subset_closedBall)
      (by rw [Metric.mem_ball, dist_eq_norm]; linarith)).congr_fun fun n ↦ by
        simp only [g, smul_eq_mul, div_eq_mul_inv]; ring
  have htail := (hasSum_nat_add_iff' K).mpr hsum
  have hgeom := (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left
    ((B / R ^ K) * ‖z - c‖ ^ K)
  have hterm : ∀ n : ℕ, ‖g (n + K)‖ ≤ ((B / R ^ K) * ‖z - c‖ ^ K) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    have hcoeff := norm_iteratedDeriv_div_factorial_le hR hf hB (n + K)
    have hdiv : ‖z - c‖ / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
    calc ‖g (n + K)‖ = ‖iteratedDeriv (n + K) f c / ((n + K).factorial : ℂ)‖ * ‖z - c‖ ^ (n + K) :=
          by simp [g]
      _ ≤ (B / R ^ (n + K)) * ‖z - c‖ ^ (n + K) := by gcongr
      _ = ((B / R ^ K) * ‖z - c‖ ^ K) * (‖z - c‖ / R) ^ n := by
          rw [pow_add, pow_add, div_pow]; field_simp [hR.ne']
      _ ≤ ((B / R ^ K) * ‖z - c‖ ^ K) * (1 / 2 : ℝ) ^ n := by gcongr
  rw [← htail.tsum_eq]
  exact (tsum_of_norm_bounded hgeom hterm).trans_eq (by norm_num; ring)

/-- Uniform disk differentiability and norm bound for both `selbergDelangeHolFactor` and
`selbergDelangeCesaroHolFactor` around `s = 1` under `HasPropertyP` with `‖w‖ ≤ 1`. -/
theorem exists_selbergDelangeHolFactor_closedBall_bound {c₀ δ : ℝ} (hc₀ : 0 < c₀) (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) :
    ∃ r₁ B₁ : ℝ, 0 < r₁ ∧ r₁ ≤ min c₀ (1 / 2) ∧ 0 < B₁ ∧
      (Metric.closedBall (1 : ℂ) r₁ ⊆ zetaZeroFreeDomain zetaZeroFreeConst) ∧
      ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M : ℝ), ‖w‖ ≤ 1 → HasPropertyP a G w c₀ δ M →
        DifferentiableOn ℂ (selbergDelangeHolFactor G w) (Metric.closedBall (1 : ℂ) r₁) ∧
        DifferentiableOn ℂ (selbergDelangeCesaroHolFactor G w) (Metric.closedBall (1 : ℂ) r₁) ∧
        (∀ s ∈ Metric.closedBall (1 : ℂ) r₁, ‖selbergDelangeHolFactor G w s‖ ≤ B₁ * M) ∧
        (∀ s ∈ Metric.closedBall (1 : ℂ) r₁, ‖selbergDelangeCesaroHolFactor G w s‖ ≤ B₁ * M) := by
  obtain ⟨r₀, M₀, hr₀_pos, _, hM₀_pos, hr₀_sub, hM₀_bd⟩ := exists_norm_zetaOnePow_le_on_closedBall
  let r₁ : ℝ := min r₀ (min c₀ (1 / 2))
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (lt_min hc₀ (by norm_num))
  have hr₁_le_r₀ : r₁ ≤ r₀ := min_le_left _ _
  have hr₁_le_half : r₁ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub_zf : Metric.closedBall (1 : ℂ) r₁ ⊆ zetaZeroFreeDomain zetaZeroFreeConst :=
    (Metric.closedBall_subset_closedBall hr₁_le_r₀).trans hr₀_sub
  have hsub_reg : Metric.closedBall (1 : ℂ) r₁ ⊆ selbergDelangeRegion c₀ :=
    closedBall_subset_selbergDelangeRegion
      (le_min ((min_le_right _ _).trans (min_le_left _ _)) (by linarith))
  refine ⟨r₁, 4 * M₀, hr₁_pos, min_le_right _ _, by positivity, hsub_zf, fun a G w M hw hP ↦ ?_⟩
  have hM : 0 ≤ M := hP.hM
  have hs_re : ∀ s ∈ Metric.closedBall (1 : ℂ) r₁, (1 / 2 : ℝ) ≤ s.re ∧ |s.im| ≤ 1 := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    have h1 := abs_le.mp ((Complex.abs_re_le_norm (s - 1)).trans hs)
    have h2 := (Complex.abs_im_le_norm (s - 1)).trans hs
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hne0 : ∀ s ∈ Metric.closedBall (1 : ℂ) r₁, s ≠ 0 ∧ s + 1 ≠ 0 := fun s hs ↦
    ⟨fun h ↦ by have := (hs_re s hs).1; simp [h] at this; linarith,
     fun h ↦ by have := congrArg Complex.re h; simp at this; linarith [(hs_re s hs).1]⟩
  have hG_bd : ∀ s ∈ Metric.closedBall (1 : ℂ) r₁, ‖G s‖ ≤ 2 * M := fun s hs ↦ by
    have hpow : (1 + |s.im|) ^ (1 - δ) ≤ 2 :=
      (Real.rpow_le_rpow (by positivity) (by linarith [(hs_re s hs).2]) (by linarith)).trans <|
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
    exact (hP.hbound s (hsub_reg hs)).trans (by nlinarith)
  have hGZ : DifferentiableOn ℂ (fun s ↦ G s * zetaOnePow w s) (Metric.closedBall (1 : ℂ) r₁) :=
    (hP.hdiff.mono hsub_reg).mul ((analyticOnNhd_zetaOnePow w).differentiableOn.mono hsub_zf)
  refine ⟨hGZ.div differentiableOn_id fun s hs ↦ (hne0 s hs).1,
    hGZ.div (differentiableOn_id.mul (differentiableOn_id.add (differentiableOn_const 1)))
      fun s hs ↦ mul_ne_zero (hne0 s hs).1 (hne0 s hs).2, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hns : (1 / 2 : ℝ) ≤ ‖s‖ := (hs_re s hs).1.trans (Complex.re_le_norm s)
    have hZ := hM₀_bd w hw s (Metric.closedBall_subset_closedBall hr₁_le_r₀ hs)
    rw [selbergDelangeHolFactor_def, norm_div, norm_mul]
    exact (div_le_div₀ (by positivity) (mul_le_mul (hG_bd s hs) hZ (norm_nonneg _) (by positivity))
      (by norm_num) hns).trans_eq (by ring)
  · have hns : (1 / 2 : ℝ) ≤ ‖s‖ := (hs_re s hs).1.trans (Complex.re_le_norm s)
    have hns1 : (1 : ℝ) ≤ ‖s + 1‖ :=
      (show (1 : ℝ) ≤ (s + 1).re by simp; linarith [(hs_re s hs).1]).trans (Complex.re_le_norm _)
    have hZ := hM₀_bd w hw s (Metric.closedBall_subset_closedBall hr₁_le_r₀ hs)
    rw [selbergDelangeCesaroHolFactor_def, norm_div, norm_mul, norm_mul]
    exact (div_le_div₀ (by positivity) (mul_le_mul (hG_bd s hs) hZ (norm_nonneg _) (by positivity))
      (by norm_num) (mul_le_mul hns hns1 zero_le_one (norm_nonneg _))).trans_eq (by ring)

/-- Cauchy bound on `selbergDelangeCesaroKappa G w k` from a closed-disk bound on
`selbergDelangeCesaroHolFactor G w`. -/
theorem norm_selbergDelangeCesaroKappa_le_of_closedBall {G : ℂ → ℂ} {w : ℂ} {r₁ B : ℝ}
    (hr₁ : 0 < r₁)
    (hdiff : DifferentiableOn ℂ (selbergDelangeCesaroHolFactor G w) (Metric.closedBall (1 : ℂ) r₁))
    (hbd : ∀ s ∈ Metric.closedBall (1 : ℂ) r₁, ‖selbergDelangeCesaroHolFactor G w s‖ ≤ B)
    (k : ℕ) :
    ‖selbergDelangeCesaroKappa G w k‖ ≤ B / r₁ ^ k := by
  rw [selbergDelangeCesaroKappa_def]
  exact norm_iteratedDeriv_div_factorial_le hr₁ hdiff hbd k

/-- Complex Taylor remainder bound for `selbergDelangeCesaroHolFactor G w` on the half-radius disk
`closedBall 1 (r₁ / 2)`. -/
theorem norm_selbergDelangeCesaroHolFactor_sub_taylor_le {G : ℂ → ℂ} {w : ℂ} {r₁ B : ℝ}
    (hr₁ : 0 < r₁) (hB : 0 ≤ B)
    (hdiff : DifferentiableOn ℂ (selbergDelangeCesaroHolFactor G w) (Metric.closedBall (1 : ℂ) r₁))
    (hbd : ∀ s ∈ Metric.closedBall (1 : ℂ) r₁, ‖selbergDelangeCesaroHolFactor G w s‖ ≤ B)
    (K : ℕ) {s : ℂ} (hs : s ∈ Metric.closedBall (1 : ℂ) (r₁ / 2)) :
    ‖selbergDelangeCesaroHolFactor G w s -
        ∑ k ∈ Finset.range K, selbergDelangeCesaroKappa G w k * (s - 1) ^ k‖ ≤
      (2 * B / r₁ ^ K) * ‖s - 1‖ ^ K := by
  simpa only [selbergDelangeCesaroKappa_def] using norm_sub_taylorSum_le hr₁ hB hdiff hbd K hs

/-- Uniform Cauchy bound on `selbergDelangeKappa G w j` for `‖w‖ ≤ 1` under `HasPropertyP`. -/
theorem exists_norm_selbergDelangeKappa_le {c₀ δ : ℝ} (hc₀ : 0 < c₀) (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M : ℝ),
      ‖w‖ ≤ 1 → HasPropertyP a G w c₀ δ M → ‖selbergDelangeKappa G w j‖ ≤ C * M := by
  obtain ⟨r₁, B₁, hr₁, _, hB₁, _, hhol⟩ :=
    exists_selbergDelangeHolFactor_closedBall_bound hc₀ hδ₀ hδ₁
  refine ⟨B₁ / r₁ ^ j, by positivity, fun a G w M hw hP ↦ ?_⟩
  obtain ⟨hd, _, hbd, _⟩ := hhol a G w M hw hP
  rw [selbergDelangeKappa_def]
  exact (norm_iteratedDeriv_div_factorial_le hr₁ hd hbd j).trans_eq (by ring)

/-- Uniform Cauchy bound on `selbergDelangeCesaroKappa G w j` for `‖w‖ ≤ 1` under `HasPropertyP`.
-/
theorem exists_norm_selbergDelangeCesaroKappa_le {c₀ δ : ℝ} (hc₀ : 0 < c₀) (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M : ℝ),
      ‖w‖ ≤ 1 → HasPropertyP a G w c₀ δ M → ‖selbergDelangeCesaroKappa G w j‖ ≤ C * M := by
  obtain ⟨r₁, B₁, hr₁, _, hB₁, _, hhol⟩ :=
    exists_selbergDelangeHolFactor_closedBall_bound hc₀ hδ₀ hδ₁
  refine ⟨B₁ / r₁ ^ j, by positivity, fun a G w M hw hP ↦ ?_⟩
  obtain ⟨_, hd, _, hbd⟩ := hhol a G w M hw hP
  exact (norm_selbergDelangeCesaroKappa_le_of_closedBall hr₁ hd hbd j).trans_eq (by ring)

private lemma exists_norm_inv_Gamma_sub_le (j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → ‖(Complex.Gamma (w - (j : ℂ)))⁻¹‖ ≤ B := by
  have hcont : Continuous fun w : ℂ ↦ (Complex.Gamma (w - (j : ℂ)))⁻¹ :=
    Complex.differentiable_one_div_Gamma.continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont.continuousOn
  exact ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun w hw ↦
    (hB w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)).trans (le_max_left _ _)⟩

/-- Uniform bound on `selbergDelangeMu G w j` for `‖w‖ ≤ 1` under `HasPropertyP`. -/
theorem exists_norm_selbergDelangeMu_le {c₀ δ : ℝ} (hc₀ : 0 < c₀) (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M : ℝ),
      ‖w‖ ≤ 1 → HasPropertyP a G w c₀ δ M → ‖selbergDelangeMu G w j‖ ≤ C * M := by
  obtain ⟨C₁, hC₁, hκ⟩ := exists_norm_selbergDelangeKappa_le hc₀ hδ₀ hδ₁ j
  obtain ⟨B, hB, hΓ⟩ := exists_norm_inv_Gamma_sub_le j
  refine ⟨C₁ * B, by positivity, fun a G w M hw hP ↦ ?_⟩
  have hM := hP.hM
  rw [selbergDelangeMu_def, div_eq_mul_inv, norm_mul]
  exact (mul_le_mul (hκ a G w M hw hP) (hΓ w hw) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Uniform bound on `selbergDelangeCesaroMu G w j` for `‖w‖ ≤ 1` under `HasPropertyP`. -/
theorem exists_norm_selbergDelangeCesaroMu_le {c₀ δ : ℝ} (hc₀ : 0 < c₀) (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M : ℝ),
      ‖w‖ ≤ 1 → HasPropertyP a G w c₀ δ M → ‖selbergDelangeCesaroMu G w j‖ ≤ C * M := by
  obtain ⟨C₁, hC₁, hκ⟩ := exists_norm_selbergDelangeCesaroKappa_le hc₀ hδ₀ hδ₁ j
  obtain ⟨B, hB, hΓ⟩ := exists_norm_inv_Gamma_sub_le j
  refine ⟨C₁ * B, by positivity, fun a G w M hw hP ↦ ?_⟩
  have hM := hP.hM
  rw [selbergDelangeCesaroMu_def, div_eq_mul_inv, norm_mul]
  exact (mul_le_mul (hκ a G w M hw hP) (hΓ w hw) (norm_nonneg _) (by positivity)).trans_eq (by ring)

end AnalyticNumberTheory

end
