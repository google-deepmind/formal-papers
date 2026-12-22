module

public import PaperLib.NumericalAnalysis.Approximation.PadeCotangent.MittagLeffler
public import PaperLib.NumericalAnalysis.Approximation.PadeCotangent.Poles

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.Polynomial

/-!
# Asymptotic Pole Convergence and Rational Limits for Cotangent Padé Approximants

This module establishes the asymptotic convergence of the ordered cotangent Padé poles
$\widetilde{B}_i(N)$ (`Polynomial.padeCotPoleNat`) to the exact Mittag-Leffler poles
$((i + 1)\pi)^2$, together with locally uniform, compact, and pointwise convergence of the
Lambert–Padé rational approximants $P_m(w) / Q_m(w)$, $P_{2N}(w) / Q_{2N}(w)$, and
$z^2 Q_m(z^2) / P_m(z^2)$ across trigonometric, zero, and hyperbolic regimes.

## Main declarations

* `Polynomial.tendsto_padeCotPoleNat`, `Polynomial.tendsto_sqrt_padeCotPoleNat`:
  asymptotic convergence $\widetilde{B}_i(N) \to ((i + 1)\pi)^2$ and
  $\sqrt{\widetilde{B}_i(N)} \to (i + 1)\pi$ as $N \to \infty$ for every fixed index $i \in
  \mathbb{N}$.
* `Polynomial.evenCos`, `Polynomial.evenCos_zero`, `Polynomial.evenCos_sq`,
  `Polynomial.evenCos_neg_sq`, `Polynomial.continuous_evenCos`, `Polynomial.evenSinc_neg_sq`,
  `Polynomial.tendstoUniformlyOn_padeCotNum_div`:
  the entire even cosine series $C_{\mathrm{even}}(w) = \sum_{k=0}^\infty (-1)^k w^k / (2k)!$, its
  trigonometric and hyperbolic evaluations, and locally uniform convergence of
  $P_m(w) / (2m + 1)!! \to C_{\mathrm{even}}(w)$ on $[-R, R]$.
* `Polynomial.tendstoUniformlyOn_padeCot_div_of_isCompact`,
  `Polynomial.tendstoUniformlyOn_padeCotNum_div_padeCotDen`,
  `Polynomial.tendsto_padeCotNum_div_padeCotDen`, `Polynomial.tendsto_padeCot_eval_sq_mulCot`,
  `Polynomial.tendsto_padeCot_eval_neg_sq_mulCoth`,
  `Polynomial.tendsto_padeCot_all_eval_sq_mulCot`, `Polynomial.tendsto_padeTan_eval_sq_mul_tan`:
  uniform convergence on pole-free compact subsets of $\mathbb{R}$ and pointwise convergence to
  $\psi_{\cot}(z)$, $\psi_{\coth}(y)$, and $z \tan z$.

## References

* Nicolas Marsic, Christophe Geuzaine, Herbert De Gersem, *Transmission operators for the
  non-overlapping Schwarz method for solving Helmholtz problems in rectangular cavities*,
  arXiv:2205.06518 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Nat Polynomial Topology

namespace Polynomial

/-! ### 1. Asymptotic convergence of Padé poles to Mittag-Leffler poles -/

private lemma evenSinc_pos_on_Ico_first :
    ∀ w ∈ Set.Ico (0 : ℝ) (Real.pi ^ 2), 0 < evenSinc w := by
  rintro w ⟨hw0, hw_lt⟩
  rw [evenSinc_eq_sinc_sqrt hw0]
  refine Real.sinc_pos ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg w)]
  have hpi2 : Real.sqrt (Real.pi ^ 2) = Real.pi := Real.sqrt_sq Real.pi_pos.le
  rw [← hpi2]
  exact Real.sqrt_lt_sqrt hw0 hw_lt

private lemma evenSinc_sign_on_Ioo (k : ℕ) {w : ℝ}
    (hlo : ((k : ℝ) * Real.pi) ^ 2 < w) (hhi : w < (((k + 1 : ℕ) : ℝ) * Real.pi) ^ 2) :
    0 < (-1 : ℝ) ^ k * evenSinc w := by
  have hw0 : 0 < w := (sq_nonneg _).trans_lt hlo
  rw [evenSinc_eq_sinc_sqrt hw0.le]
  have hsqrt_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw0
  rw [Real.sinc_of_ne_zero hsqrt_pos.ne']
  have hlo_s : (k : ℝ) * Real.pi < Real.sqrt w := by
    calc (k : ℝ) * Real.pi = Real.sqrt (((k : ℝ) * Real.pi) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt w := Real.sqrt_lt_sqrt (by positivity) hlo
  have hhi_s : Real.sqrt w < ((k + 1 : ℕ) : ℝ) * Real.pi := by
    calc Real.sqrt w < Real.sqrt ((((k + 1 : ℕ) : ℝ) * Real.pi) ^ 2) :=
          Real.sqrt_lt_sqrt hw0.le hhi
      _ = ((k + 1 : ℕ) : ℝ) * Real.pi := Real.sqrt_sq (by positivity)
  have hsin_sign : 0 < (-1 : ℝ) ^ k * Real.sin (Real.sqrt w) := by
    have hshift : Real.sqrt w - (k : ℝ) * Real.pi ∈ Set.Ioo 0 Real.pi := by
      constructor
      · linarith
      · push_cast at hhi_s; linarith
    have hsin_pos : 0 < Real.sin (Real.sqrt w - (k : ℝ) * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi hshift.1 hshift.2
    have hsin_eq : Real.sin (Real.sqrt w - (k : ℝ) * Real.pi) =
        (-1 : ℝ) ^ k * Real.sin (Real.sqrt w) := by
      have h1 := Real.sin_sub (Real.sqrt w) ((k : ℝ) * Real.pi)
      rw [Real.sin_nat_mul_pi, Real.cos_nat_mul_pi] at h1
      linarith
    linarith
  rw [mul_div_assoc']
  exact div_pos hsin_sign hsqrt_pos

private lemma evenSinc_eq_zero_nonneg_iff {w : ℝ} (hw : 0 ≤ w) :
    evenSinc w = 0 ↔ ∃ k : ℕ, w = ((k + 1 : ℝ) * Real.pi) ^ 2 := by
  rw [evenSinc_eq_sinc_sqrt hw]
  constructor
  · intro hs
    rcases eq_or_ne (Real.sqrt w) 0 with h0 | hne
    · rw [h0, Real.sinc_zero] at hs; norm_num at hs
    · rw [Real.sinc_of_ne_zero hne, div_eq_zero_iff] at hs
      have hsin : Real.sin (Real.sqrt w) = 0 := hs.resolve_right hne
      obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.mp hsin
      have hz_pos : 0 < z := by
        have hsqrt_pos : 0 < Real.sqrt w := lt_of_le_of_ne (Real.sqrt_nonneg w) hne.symm
        by_contra! hz_le
        have hcast : (z : ℝ) ≤ 0 := by exact_mod_cast hz_le
        have hnonpos : (z : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcast Real.pi_pos.le
        linarith
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = (k + 1 : ℤ) := ⟨(z - 1).toNat, by omega⟩
      refine ⟨k, ?_⟩
      have hsq := congrArg (· ^ 2) hz
      rw [Real.sq_sqrt hw] at hsq
      push_cast at hsq
      exact hsq.symm
  · rintro ⟨k, rfl⟩
    rw [← evenSinc_eq_sinc_sqrt hw]
    exact evenSinc_mul_pi_sq k

private lemma continuous_evenSincDeriv : Continuous evenSincDeriv := by
  refine continuous_iff_continuousAt.mpr fun w ↦ ?_
  let R : ℝ := |w| + 1
  have hsub : Set.Ioo (-R) R ⊆ Set.Icc (-R) R := Set.Ioo_subset_Icc_self
  have hmem : Set.Ioo (-R) R ∈ 𝓝 w :=
    isOpen_Ioo.mem_nhds ⟨by linarith [neg_abs_le w], by linarith [le_abs_self w]⟩
  have hcont : ContinuousOn evenSincDeriv (Set.Ioo (-R) R) :=
    ((tendstoUniformlyOn_derivative_padeCotDen_div R).mono hsub).continuousOn
      (Frequently.of_forall fun m ↦
        ((padeCotDen m).derivative.continuous.div_const _).continuousOn)
  exact hcont.continuousAt hmem

private lemma pi_sq_gap_step (k : ℕ) :
    3 * Real.pi ^ 2 ≤ ((k : ℝ) + 2) ^ 2 * Real.pi ^ 2 - ((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by
  have hpi : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

private lemma exists_eval_eq_zero_Ioo {P : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hprod : P.eval a * P.eval b < 0) :
    ∃ r ∈ Set.Ioo a b, P.eval r = 0 := by
  have hcont : ContinuousOn (fun w ↦ P.eval w) (Set.Icc a b) := P.continuousOn
  rcases lt_trichotomy (P.eval a) 0 with ha | ha | ha
  · exact intermediate_value_Ioo hab.le hcont ⟨ha, by nlinarith⟩
  · simp [ha] at hprod
  · exact intermediate_value_Ioo' hab.le hcont ⟨by nlinarith, ha⟩

private lemma evenSinc_sign_at_shifted_poles (k : ℕ) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le_pi : δ ≤ Real.pi ^ 2 / 3) :
    0 < (-1 : ℝ) ^ k * evenSinc (((k + 1 : ℝ) * Real.pi) ^ 2 - δ) ∧
      0 < (-1 : ℝ) ^ (k + 1) * evenSinc (((k + 1 : ℝ) * Real.pi) ^ 2 + δ) := by
  have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, one_mul]
      exact evenSinc_pos_on_Ico_first _ ⟨by linarith, by linarith⟩
    · refine evenSinc_sign_on_Ioo k ?_ ?_
      · have hstep := pi_sq_gap_step (k - 1)
        have hsub1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub hkpos]; ring
        have hsub2 : ((k - 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 1 := by rw [Nat.cast_sub hkpos]; ring
        rw [hsub1, hsub2] at hstep
        have h1 : ((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 = ((k + 1 : ℝ) * Real.pi) ^ 2 := by ring
        have h2 : (k : ℝ) ^ 2 * Real.pi ^ 2 = ((k : ℝ) * Real.pi) ^ 2 := by ring
        linarith
      · have hwk_eq : (((k + 1 : ℕ) : ℝ) * Real.pi) ^ 2 = ((k + 1 : ℝ) * Real.pi) ^ 2 := by
          push_cast; rfl
        linarith
  · refine evenSinc_sign_on_Ioo (k + 1) ?_ ?_
    · push_cast; linarith
    · have hstep := pi_sq_gap_step k
      have hw_next : (((k + 1 + 1 : ℕ) : ℝ) * Real.pi) ^ 2 = ((k : ℝ) + 2) ^ 2 * Real.pi ^ 2 := by
        push_cast; ring
      have hw_curr : ((k + 1 : ℝ) * Real.pi) ^ 2 = ((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by ring
      linarith

private lemma exists_unique_root_padeCotDen_in_Ioo {N : ℕ} {w₀ δ m0 m1 : ℝ} (k : ℕ)
    (hw₀ : w₀ = ((k + 1 : ℝ) * Real.pi) ^ 2)
    (hδ_pos : 0 < δ) (hδ_le_pi : δ ≤ Real.pi ^ 2 / 3)
    (hmin_lo : m0 ≤ |evenSinc (w₀ - δ)|) (hmin_hi : m0 ≤ |evenSinc (w₀ + δ)|)
    (hval_lo : |evenSinc (w₀ - δ) - (padeCotDen (2 * N)).eval (w₀ - δ) /
        ((2 * (2 * N) + 1)‼ : ℝ)| < m0 / 2)
    (hval_hi : |evenSinc (w₀ + δ) - (padeCotDen (2 * N)).eval (w₀ + δ) /
        ((2 * (2 * N) + 1)‼ : ℝ)| < m0 / 2)
    (hder_lb : ∀ c ∈ Set.Icc (w₀ - δ) (w₀ + δ), m1 ≤ |evenSincDeriv c|)
    (hder_approx : ∀ c ∈ Set.Icc (w₀ - δ) (w₀ + δ),
      |evenSincDeriv c - (padeCotDen (2 * N)).derivative.eval c /
        ((2 * (2 * N) + 1)‼ : ℝ)| < m1 / 2) :
    ∃ x ∈ Set.Ioo (w₀ - δ) (w₀ + δ), (padeCotDen (2 * N)).eval x = 0 ∧
      ∀ y ∈ Set.Ioo (w₀ - δ) (w₀ + δ), (padeCotDen (2 * N)).eval y = 0 → y = x := by
  let fN : ℝ → ℝ := fun x ↦ (padeCotDen (2 * N)).eval x / ((2 * (2 * N) + 1)‼ : ℝ)
  let fN' : ℝ → ℝ := fun x ↦ (padeCotDen (2 * N)).derivative.eval x / ((2 * (2 * N) + 1)‼ : ℝ)
  obtain ⟨hs_lo, hs_hi⟩ := evenSinc_sign_at_shifted_poles k hδ_pos hδ_le_pi
  rw [← hw₀] at hs_lo hs_hi
  have hf_lo : 0 < (-1 : ℝ) ^ k * fN (w₀ - δ) := by
    have habs : (-1 : ℝ) ^ k * evenSinc (w₀ - δ) = |evenSinc (w₀ - δ)| := by
      rw [← abs_of_pos hs_lo, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hdiff :
        |(-1 : ℝ) ^ k * evenSinc (w₀ - δ) - (-1 : ℝ) ^ k * fN (w₀ - δ)| < m0 / 2 := by
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hval_lo
    linarith [(abs_lt.mp hdiff).2]
  have hf_hi : 0 < (-1 : ℝ) ^ (k + 1) * fN (w₀ + δ) := by
    have habs : (-1 : ℝ) ^ (k + 1) * evenSinc (w₀ + δ) = |evenSinc (w₀ + δ)| := by
      rw [← abs_of_pos hs_hi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hdiff : |(-1 : ℝ) ^ (k + 1) * evenSinc (w₀ + δ) -
        (-1 : ℝ) ^ (k + 1) * fN (w₀ + δ)| < m0 / 2 := by
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hval_hi
    linarith [(abs_lt.mp hdiff).2]
  have hprod_neg : fN (w₀ - δ) * fN (w₀ + δ) < 0 := by
    have hpow : ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1)) = -1 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hm := mul_pos hf_lo hf_hi
    nlinarith [hpow]
  have hpoly_neg : (padeCotDen (2 * N)).eval (w₀ - δ) *
      (padeCotDen (2 * N)).eval (w₀ + δ) < 0 := by
    dsimp [fN] at hprod_neg
    rw [div_mul_div_comm] at hprod_neg
    by_contra! hnonneg
    have hden_sq : 0 ≤ (((2 * (2 * N) + 1)‼ : ℝ) * ((2 * (2 * N) + 1)‼ : ℝ)) := by positivity
    exact not_le_of_gt hprod_neg (div_nonneg hnonneg hden_sq)
  obtain ⟨r, hr_mem, hr_ev⟩ := exists_eval_eq_zero_Ioo (by linarith : w₀ - δ < w₀ + δ) hpoly_neg
  refine ⟨r, hr_mem, hr_ev, fun y hy_mem hy_ev ↦ ?_⟩
  by_contra! hne
  have hderiv_contra : ∀ {a b : ℝ}, a < b → a ∈ Set.Ioo (w₀ - δ) (w₀ + δ) →
      b ∈ Set.Ioo (w₀ - δ) (w₀ + δ) →
      (padeCotDen (2 * N)).eval a = 0 → (padeCotDen (2 * N)).eval b = 0 → False := by
    intro a b hab ha_mem hb_mem ha_ev hb_ev
    obtain ⟨c, hc_mem, hc_der⟩ := exists_hasDerivAt_eq_zero hab (padeCotDen (2 * N)).continuousOn
      (ha_ev.trans hb_ev.symm) fun t _ ↦ (padeCotDen (2 * N)).hasDerivAt t
    have hc_J : c ∈ Set.Icc (w₀ - δ) (w₀ + δ) :=
      ⟨ha_mem.1.le.trans hc_mem.1.le, hc_mem.2.le.trans hb_mem.2.le⟩
    have hder_c : |evenSincDeriv c - fN' c| < m1 / 2 := hder_approx c hc_J
    have hfc0 : fN' c = 0 := by simp [fN', hc_der]
    rw [hfc0, sub_zero] at hder_c
    linarith [hder_lb c hc_J, abs_nonneg (evenSincDeriv c)]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hderiv_contra hlt hy_mem hr_mem hy_ev hr_ev
  · exact hderiv_contra hgt hr_mem hy_mem hr_ev hy_ev

/-- **Asymptotic convergence of the Padé poles** to the Mittag-Leffler poles: for every fixed
index `i : ℕ`, `padeCotPoleNat N i → ((i + 1) * π) ^ 2` as `N → ∞`. -/
theorem tendsto_padeCotPoleNat (i : ℕ) :
    Tendsto (fun N : ℕ ↦ padeCotPoleNat N i) atTop (𝓝 (((i + 1 : ℝ) * Real.pi) ^ 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let w : ℕ → ℝ := fun k ↦ ((k + 1 : ℝ) * Real.pi) ^ 2
  have hw_gap : ∀ k, 3 * Real.pi ^ 2 ≤ w (k + 1) - w k := fun k ↦ by
    have h := pi_sq_gap_step k
    have hl : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    have heq : w (k + 1) - w k =
        ((k : ℝ) + 2) ^ 2 * Real.pi ^ 2 - ((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by
      dsimp [w]; rw [hl]; ring
    linarith [heq]
  have hw_mono : ∀ {a b : ℕ}, a ≤ b → w a ≤ w b := fun {a b} hab ↦ by
    dsimp [w]
    have hc : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
    have hpi := Real.pi_pos
    exact sq_le_sq' (by nlinarith) (mul_le_mul_of_nonneg_right (by linarith) hpi.le)
  have hw_sep : ∀ {a b : ℕ}, a < b → w a + 3 * Real.pi ^ 2 ≤ w b := fun {a b} hab ↦
    le_trans (by linarith [hw_gap a]) (hw_mono (Nat.succ_le_of_lt hab))
  have hderiv_ne : ∀ k : ℕ, evenSincDeriv (w k) ≠ 0 := evenSincDeriv_mul_pi_sq_ne_zero
  have hball : ∀ k ≤ i, ∃ δk > 0,
      ∀ x ∈ Set.Icc (w k - δk) (w k + δk), |evenSincDeriv (w k)| / 2 ≤ |evenSincDeriv x| := by
    intro k _
    have hnhds : ∀ᶠ x in 𝓝 (w k), |evenSincDeriv (w k)| / 2 ≤ |evenSincDeriv x| :=
      continuous_evenSincDeriv.continuousAt.abs.eventually
        (Ici_mem_nhds (half_lt_self (abs_pos.mpr (hderiv_ne k))))
    obtain ⟨δk, hδk_pos, hδk_mem⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨δk / 2, half_pos hδk_pos, fun x hx ↦ hδk_mem ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  choose δk hδk_pos hδk_bound using hball
  let δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin (i + 1) ↦ δk k.val (Nat.le_of_lt_succ k.isLt))
  have hδ_min_pos : 0 < δ_min :=
    (Finset.lt_inf'_iff _).mpr fun k _ ↦ hδk_pos k.val (Nat.le_of_lt_succ k.isLt)
  let δ : ℝ := min (ε / 2) (min (Real.pi ^ 2 / 3) δ_min)
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hε) (lt_min (div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)) hδ_min_pos)
  have hδ_le_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_le_pi : δ ≤ Real.pi ^ 2 / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_k : ∀ k : Fin (i + 1), δ ≤ δk k.val (Nat.le_of_lt_succ k.isLt) := fun k ↦
    (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k)))
  let R : ℝ := w i + δ
  let K : Set ℝ := Set.Icc 0 R
  let J : Fin (i + 1) → Set ℝ := fun k ↦ Set.Icc (w k.val - δ) (w k.val + δ)
  let K_out : Set ℝ := K \ ⋃ k : Fin (i + 1), Set.Ioo (w k.val - δ) (w k.val + δ)
  have hpi_le_w : ∀ k : ℕ, Real.pi ^ 2 ≤ w k := fun k ↦ by simpa [w] using hw_mono (Nat.zero_le k)
  have hJ_sub : ∀ k : Fin (i + 1), J k ⊆ K := fun k x hx ↦ by
    have hk_le : w k.val ≤ w i := hw_mono (Nat.le_of_lt_succ k.isLt)
    have hlo : 0 < w k.val - δ := by linarith [hpi_le_w k.val, sq_pos_of_pos Real.pi_pos]
    exact ⟨hlo.le.trans hx.1, hx.2.trans (by linarith)⟩
  have hK_out_ne : K_out.Nonempty := ⟨0, ⟨le_rfl, by positivity⟩, by
    simp only [Set.mem_iUnion, Set.mem_Ioo, not_exists, not_and]
    intro k hk_lo; linarith [hpi_le_w k.val, sq_pos_of_pos Real.pi_pos]⟩
  have h_evenSinc_ne_out : ∀ x ∈ K_out, evenSinc x ≠ 0 := by
    rintro x ⟨⟨hx0, hxR⟩, hx_not⟩ hzero
    obtain ⟨k, hk⟩ := (evenSinc_eq_zero_nonneg_iff hx0).mp hzero
    have hwk : w k = x := hk.symm
    have hk_le : k ≤ i := by
      by_contra! hgt; linarith [hw_sep hgt]
    exact hx_not (Set.mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, by linarith, by linarith⟩)
  obtain ⟨x0_min, hx0_mem, hx0_isMin⟩ :=
    (isCompact_Icc.diff (isOpen_iUnion fun _ ↦ isOpen_Ioo)).exists_isMinOn hK_out_ne
      continuous_evenSinc.abs.continuousOn
  let m0 : ℝ := |evenSinc x0_min|
  have hm0_pos : 0 < m0 := abs_pos.mpr (h_evenSinc_ne_out x0_min hx0_mem)
  let m1 : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin (i + 1) ↦ |evenSincDeriv (w k.val)| / 2)
  have hm1_pos : 0 < m1 :=
    (Finset.lt_inf'_iff _).mpr fun k _ ↦ half_pos (abs_pos.mpr (hderiv_ne k.val))
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp <|
    ((Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_padeCotDen_div R)) (m0 / 2)
      (half_pos hm0_pos)).and
    ((Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_derivative_padeCotDen_div R)) (m1 / 2)
      (half_pos hm1_pos))
  refine ⟨max (i + 1) M0, fun N hN ↦ ?_⟩
  have hN_ge_i : i + 1 ≤ N := (le_max_left _ _).trans hN
  obtain ⟨hval_N, hder_N⟩ := hM0 (2 * N) (((le_max_right _ _).trans hN).trans (by omega))
  have hK_sub : K ⊆ Set.Icc (-R) R := fun x hx ↦ ⟨by linarith [hx.1, hx.2], hx.2⟩
  have hno_root_out : ∀ x ∈ K_out, (padeCotDen (2 * N)).eval x ≠ 0 := fun x hx hev ↦ by
    have hbd := hval_N x (hK_sub hx.1)
    have hm0_le : m0 ≤ |evenSinc x| := hx0_isMin hx
    rw [Real.dist_eq, hev, zero_div, sub_zero] at hbd
    linarith [abs_nonneg (evenSinc x)]
  have h_endpoints_out :
      ∀ k : Fin (i + 1), w k.val - δ ∈ K_out ∧ w k.val + δ ∈ K_out := fun k ↦ by
    refine ⟨⟨hJ_sub k ⟨le_rfl, by linarith⟩, ?_⟩, ⟨hJ_sub k ⟨by linarith, le_rfl⟩, ?_⟩⟩
    all_goals
      simp only [Set.mem_iUnion, Set.mem_Ioo, not_exists, not_and]
      intro j hj_lo hj_hi
      rcases lt_trichotomy j.val k.val with hjk | hjk | hjk
      · linarith [hw_sep hjk]
      · rw [hjk] at hj_lo hj_hi; linarith
      · linarith [hw_sep hjk]
  have h_unique_in_J : ∀ k : Fin (i + 1),
      ∃ x ∈ Set.Ioo (w k.val - δ) (w k.val + δ), (padeCotDen (2 * N)).eval x = 0 ∧
        ∀ y ∈ Set.Ioo (w k.val - δ) (w k.val + δ),
          (padeCotDen (2 * N)).eval y = 0 → y = x := fun k ↦
    exists_unique_root_padeCotDen_in_Ioo k.val rfl hδ_pos hδ_le_pi
      (hx0_isMin (h_endpoints_out k).1) (hx0_isMin (h_endpoints_out k).2)
      (by simpa [Real.dist_eq] using hval_N _ (hK_sub (hJ_sub k ⟨le_rfl, by linarith⟩)))
      (by simpa [Real.dist_eq] using hval_N _ (hK_sub (hJ_sub k ⟨by linarith, le_rfl⟩)))
      (fun c hc ↦ (Finset.inf'_le _ (Finset.mem_univ k)).trans
        (hδk_bound k.val (Nat.le_of_lt_succ k.isLt) c
          ⟨by linarith [hc.1, hδ_le_k k], by linarith [hc.2, hδ_le_k k]⟩))
      (fun c hc ↦ by simpa [Real.dist_eq] using hder_N c (hK_sub (hJ_sub k hc)))
  choose rk hrk_mem hrk_ev hrk_uniq using h_unique_in_J
  have hrk_mono : StrictMono rk := fun a b hab ↦ by
    linarith [hw_sep hab, (hrk_mem a).2, (hrk_mem b).1]
  have hall_in_K_mem : ∀ j : Fin N, padeCotPole N j ∈ K →
      ∃ k : Fin (i + 1), padeCotPole N j = rk k := fun j hjK ↦ by
    have hj_in_union :
        padeCotPole N j ∈ ⋃ k : Fin (i + 1), Set.Ioo (w k.val - δ) (w k.val + δ) := by
      by_contra hnot
      exact hno_root_out (padeCotPole N j) ⟨hjK, hnot⟩ (eval_padeCotPole N j)
    obtain ⟨k, hk_mem⟩ := Set.mem_iUnion.mp hj_in_union
    exact ⟨k, hrk_uniq k (padeCotPole N j) hk_mem (eval_padeCotPole N j)⟩
  have hmatch : ∀ k : ℕ, (hk : k < i + 1) →
      padeCotPole N ⟨k, Nat.lt_of_lt_of_le hk hN_ge_i⟩ = rk ⟨k, hk⟩ := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hk_mem_K : rk ⟨k, hk⟩ ∈ K :=
        hJ_sub ⟨k, hk⟩ ⟨(hrk_mem ⟨k, hk⟩).1.le, (hrk_mem ⟨k, hk⟩).2.le⟩
      obtain ⟨j, hj_eq⟩ := (eval_padeCotDen_two_mul_eq_zero_iff N (rk ⟨k, hk⟩)).mp (hrk_ev ⟨k, hk⟩)
      have hj_le_k : j.val ≤ k := by
        by_contra! hk_lt_j
        have hlt_rk : padeCotPole N ⟨k, Nat.lt_of_lt_of_le hk hN_ge_i⟩ < rk ⟨k, hk⟩ := by
          rw [hj_eq]; exact strictMono_padeCotPole N (Fin.lt_def.mpr hk_lt_j)
        obtain ⟨k', hk'_eq⟩ := hall_in_K_mem ⟨k, Nat.lt_of_lt_of_le hk hN_ge_i⟩
          ⟨(padeCotPole_pos N _).le, hlt_rk.le.trans hk_mem_K.2⟩
        have hk'_lt : k'.val < k := by
          by_contra! hle
          exact not_lt_of_ge (hrk_mono.monotone (Fin.le_def.mpr hle)) (hk'_eq ▸ hlt_rk)
        have hinj : (⟨k'.val, Nat.lt_of_lt_of_le (Nat.lt_trans hk'_lt hk) hN_ge_i⟩ : Fin N) =
            ⟨k, Nat.lt_of_lt_of_le hk hN_ge_i⟩ :=
          (strictMono_padeCotPole N).injective
            ((ih k'.val hk'_lt (Nat.lt_trans hk'_lt hk)).trans hk'_eq.symm)
        have hval := congrArg Fin.val hinj; dsimp at hval; omega
      have hk_le_j : k ≤ j.val := by
        by_contra! hj_lt_k
        have hj_match := ih j.val hj_lt_k (Nat.lt_trans hj_lt_k hk)
        have hinj : (⟨j.val, Nat.lt_trans hj_lt_k hk⟩ : Fin (i + 1)) = ⟨k, hk⟩ :=
          hrk_mono.injective (by rw [← hj_match, ← hj_eq])
        have hval := congrArg Fin.val hinj; dsimp at hval; omega
      have hjk : j = ⟨k, Nat.lt_of_lt_of_le hk hN_ge_i⟩ := Fin.ext (le_antisymm hj_le_k hk_le_j)
      rw [← hjk, hj_eq]
  rw [Real.dist_eq, padeCotPoleNat_of_lt (by omega), hmatch i (Nat.lt_succ_self i)]
  have hmem_i := hrk_mem ⟨i, Nat.lt_succ_self i⟩
  exact (abs_lt.mpr ⟨by linarith [hmem_i.1], by linarith [hmem_i.2]⟩).trans hδ_le_ε

/-- **Asymptotic convergence of the square roots of the Padé poles**:
`Real.sqrt (padeCotPoleNat N i) → (i + 1) * π` as `N → ∞`. -/
theorem tendsto_sqrt_padeCotPoleNat (i : ℕ) :
    Tendsto (fun N : ℕ ↦ Real.sqrt (padeCotPoleNat N i)) atTop (𝓝 ((i + 1 : ℝ) * Real.pi)) := by
  have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_padeCotPoleNat i)
  rwa [Real.sqrt_sq (by positivity)] at hcomp

/-! ### 2. Locally uniform, compact, and pointwise Padé rational convergence -/

/-- Entire even cosine series
$C_{\mathrm{even}}(w) = \sum_{k=0}^\infty \frac{(-1)^k w^k}{(2k)!}$. -/
noncomputable def evenCos (w : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * w ^ k / ((2 * k).factorial : ℝ)

/-- Definitional unfolding of `Polynomial.evenCos`. -/
theorem evenCos_def (w : ℝ) :
    evenCos w = ∑' k : ℕ, (-1 : ℝ) ^ k * w ^ k / ((2 * k).factorial : ℝ) := by rfl

/-- Evaluation `evenCos 0 = 1`. -/
@[simp, grind =]
theorem evenCos_zero : evenCos 0 = 1 := by
  rw [evenCos_def, tsum_eq_single 0]; · simp
  intro k hk; simp [zero_pow hk]

/-- Trigonometric identification `evenCos (z ^ 2) = Real.cos z`. -/
@[simp, grind =]
theorem evenCos_sq (z : ℝ) : evenCos (z ^ 2) = Real.cos z := by
  rw [evenCos_def, Real.cos_eq_tsum]
  exact tsum_congr fun k ↦ by rw [← pow_mul]

/-- Hyperbolic identification `evenCos (-(y ^ 2)) = Real.cosh y`. -/
@[simp, grind =]
theorem evenCos_neg_sq (y : ℝ) : evenCos (-(y ^ 2)) = Real.cosh y := by
  rw [evenCos_def, Real.cosh_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [neg_pow (y ^ 2), ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, ← pow_mul]

/-- Value of `Polynomial.evenSinc` on nonpositive arguments `-(y ^ 2)`:
`evenSinc (-(y ^ 2)) = if y = 0 then 1 else Real.sinh y / y`. -/
theorem evenSinc_neg_sq (y : ℝ) :
    evenSinc (-(y ^ 2)) = if y = 0 then 1 else Real.sinh y / y := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [ite_eq_right hy, evenSinc_def, Real.sinh_eq_tsum, ← tsum_div_const]
    refine tsum_congr fun k ↦ ?_
    rw [neg_pow (y ^ 2), ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
      ← pow_mul, pow_succ]
    field_simp [hy]

private lemma choose_two_pow_factorial_eq_prod_conv {r k : ℕ} (hkr : k ≤ r) :
    (r.choose k : ℝ) * 2 ^ k * (k.factorial : ℝ) =
      ∏ i ∈ Finset.range k, (2 * (r : ℝ) - 2 * (i : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hch : (r.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        (r.choose k : ℝ) * ((r : ℝ) - (k : ℝ)) := by
      have hcast : ((r.choose (k + 1) * (k + 1) : ℕ) : ℝ) =
          ((r.choose k * (r - k) : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq r k
      simpa [Nat.cast_sub (by omega : k ≤ r)] using hcast
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [Finset.prod_range_succ, ← ih (by omega), hfac, pow_succ]
    linear_combination 2 * 2 ^ k * (k.factorial : ℝ) * hch

private lemma doubleFactorial_eq_mul_prod_conv {m k : ℕ} (hkm : 2 * k ≤ 2 * m + 1) :
    ((2 * m + 1)‼ : ℝ) =
      ((2 * m + 1 - 2 * k)‼ : ℝ) * ∏ i ∈ Finset.range k, (2 * (m : ℝ) + 1 - 2 * (i : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (by omega), Finset.prod_range_succ]
    have hstep : 2 * m + 1 - 2 * k = (2 * m + 1 - 2 * (k + 1)) + 2 := by omega
    have hdf : ((2 * m + 1 - 2 * k)‼ : ℝ) =
        (2 * (m : ℝ) + 1 - 2 * (k : ℝ)) * ((2 * m + 1 - 2 * (k + 1))‼ : ℝ) := by
      rw [hstep, Nat.doubleFactorial_add_two, Nat.cast_mul, ← hstep,
        Nat.cast_sub (by omega : 2 * k ≤ 2 * m + 1)]
      push_cast; ring
    rw [hdf]; ring

private lemma factorial_two_mul_eq_conv (k : ℕ) :
    ((2 * k).factorial : ℝ) = 2 ^ k * (k.factorial : ℝ) * ((2 * k - 1)‼ : ℝ) := by
  rcases k with _ | k; · simp
  have h := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul] at h
  have hcast : ((2 * (k + 1)).factorial : ℝ) =
      (((2 ^ (k + 1) * (k + 1).factorial * (2 * k + 1)‼ : ℕ)) : ℝ) := by exact_mod_cast h
  simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using hcast

private lemma padeCotNum_coeff_div_eq_conv (m k : ℕ) :
    (padeCotNum m).coeff k / ((2 * m + 1)‼ : ℝ) =
      if 2 * k ≤ m + 1 then
        ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) *
          ∏ i ∈ Finset.range k,
            (2 * ((m + 1 - k : ℕ) : ℝ) - 2 * (i : ℝ)) / (2 * (m : ℝ) + 1 - 2 * (i : ℝ))
      else 0 := by
  rw [coeff_padeCotNum]; split_ifs with hkm
  · have hprod_num := choose_two_pow_factorial_eq_prod_conv (by omega : k ≤ m + 1 - k)
    have hprod_den := doubleFactorial_eq_mul_prod_conv (by omega : 2 * k ≤ 2 * m + 1)
    have hfac := factorial_two_mul_eq_conv k
    have hdf_m : ((2 * m + 1 - 2 * k)‼ : ℝ) ≠ 0 := by positivity
    have hdf_k : ((2 * k - 1)‼ : ℝ) ≠ 0 := by positivity
    have h2pow : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hprod_ne : (∏ i ∈ Finset.range k, (2 * (m : ℝ) + 1 - 2 * (i : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
        have : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
        have : 2 * (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hkm
        linarith
    rw [Finset.prod_div_distrib, ← hprod_num, hprod_den, hfac]
    field_simp [hdf_m, hdf_k, h2pow, hkf, hprod_ne]
  · simp

private lemma abs_padeCotNum_coeff_div_le_conv (m k : ℕ) :
    |(padeCotNum m).coeff k / ((2 * m + 1)‼ : ℝ)| ≤ 1 / ((2 * k).factorial : ℝ) := by
  rw [padeCotNum_coeff_div_eq_conv]; split_ifs with hkm
  · have hnonneg : ∀ i ∈ Finset.range k,
        0 ≤ (2 * ((m + 1 - k : ℕ) : ℝ) - 2 * (i : ℝ)) / (2 * (m : ℝ) + 1 - 2 * (i : ℝ)) := by
      intro i hi
      have h1 : (i : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ) :=
        by exact_mod_cast (Finset.mem_range.mp hi).le.trans (by omega)
      have hi' : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
      have hm' : 2 * (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hkm
      exact div_nonneg (by linarith) (by linarith)
    have hle1 : ∀ i ∈ Finset.range k,
        (2 * ((m + 1 - k : ℕ) : ℝ) - 2 * (i : ℝ)) / (2 * (m : ℝ) + 1 - 2 * (i : ℝ)) ≤ 1 := by
      intro i hi
      have hi' : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
      have hm' : 2 * (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hkm
      have hle : ((m + 1 - k : ℕ) : ℝ) ≤ (m : ℝ) := by
        by_cases hk0 : k = 0
        · subst hk0; exact absurd (Finset.mem_range.mp hi) (by omega)
        · exact Nat.cast_le.mpr (by omega)
      rw [div_le_one (by linarith)]; linarith
    have hp0 := Finset.prod_nonneg hnonneg
    have hp1 := Finset.prod_le_one₀ hnonneg hle1
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * k).factorial : ℝ)),
      abs_of_nonneg hp0]
    exact mul_le_of_le_one_right (by positivity) hp1
  · rw [abs_zero]; positivity

private lemma tendsto_range_prod_one_conv {K : ℕ} {f : ℕ → ℕ → ℝ}
    (hf : ∀ i, Tendsto (fun m ↦ f i m) atTop (𝓝 1)) :
    Tendsto (fun m ↦ ∏ i ∈ Finset.range K, f i m) atTop (𝓝 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    simp_rw [Finset.prod_range_succ]
    simpa using ih.mul (hf K)

private lemma tendsto_padeCotNum_coeff_div_conv (k : ℕ) :
    Tendsto (fun m : ℕ ↦ (padeCotNum m).coeff k / ((2 * m + 1)‼ : ℝ))
      atTop (𝓝 ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ))) := by
  have hfactor : ∀ i : ℕ, Tendsto (fun m : ℕ ↦
      (2 * ((m + 1 - k : ℕ) : ℝ) - 2 * (i : ℝ)) / (2 * (m : ℝ) + 1 - 2 * (i : ℝ)))
      atTop (𝓝 1) := fun i ↦ by
    have hinv : Tendsto (fun m : ℕ ↦ (2 * (m : ℝ) + 1 - 2 * (i : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_atTop_add_const_right atTop (1 - 2 * (i : ℝ))
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos)).congr fun _ ↦ by ring)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul (2 * (k : ℝ) - 1))
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (max (k + i) (2 * i + 1))] with m hm
    have hkm : k ≤ m + 1 := by omega
    have hden : 2 * (m : ℝ) + 1 - 2 * (i : ℝ) ≠ 0 := by
      have : (i : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    rw [Nat.cast_sub hkm, Nat.cast_add, Nat.cast_one]
    field_simp [hden]; ring
  have hres := (tendsto_range_prod_one_conv (K := k) hfactor).const_mul
    ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ))
  rw [mul_one] at hres
  refine hres.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * k)] with m hm
  rw [padeCotNum_coeff_div_eq_conv, ite_eq_left (by omega)]

/-- Locally uniform convergence of `P_m(w) / (2m + 1)‼` to `evenCos w` on `[-R, R]`. -/
theorem tendstoUniformlyOn_padeCotNum_div (R : ℝ) :
    TendstoUniformlyOn
      (fun m : ℕ ↦ fun w : ℝ ↦ (padeCotNum m).eval w / ((2 * m + 1)‼ : ℝ))
      evenCos atTop (Set.Icc (-R) R) := by
  let B : ℝ := |R|
  let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)
  let c : ℕ → ℕ → ℝ := fun m k ↦ (padeCotNum m).coeff k / ((2 * m + 1)‼ : ℝ)
  have hB_sum : Summable (fun k : ℕ ↦ (1 / ((2 * k).factorial : ℝ)) * B ^ k) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (Real.summable_pow_div_factorial B)
    rw [one_div, mul_comm _ (B ^ k), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg R) k) (by positivity)
      (Nat.cast_le.mpr (Nat.factorial_le (by omega : k ≤ 2 * k)))
  have ha_abs : ∀ k : ℕ, |a k| = 1 / ((2 * k).factorial : ℝ) := fun k ↦ by
    dsimp [a]
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * k).factorial : ℝ))]
  have hdiff_lim : Tendsto (fun m : ℕ ↦ ∑' k : ℕ, |a k - c m k| * B ^ k) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑' _ : ℕ, (0 : ℝ) := tsum_zero.symm
    rw [h0]
    refine tendsto_tsum_of_dominated_convergence (hB_sum.mul_left 2) (fun k ↦ ?_)
      (Eventually.of_forall fun m k ↦ ?_)
    · dsimp [a, c]
      simpa using (((tendsto_const_nhds (x := (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ))).sub
        (tendsto_padeCotNum_coeff_div_conv k)).abs).mul_const (B ^ k)
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : |a k - c m k| ≤ 2 * (1 / ((2 * k).factorial : ℝ)) := by
        linarith [abs_sub (a k) (c m k), ha_abs k, abs_padeCotNum_coeff_div_le_conv m k]
      nlinarith [pow_nonneg (abs_nonneg R) k]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hdiff_lim ε hε] with m hm w hw
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (tsum_nonneg fun k ↦ by positivity)] at hm
  have hwB : |w| ≤ B := abs_le.mpr
    ⟨(neg_le_neg (le_abs_self R)).trans hw.1, hw.2.trans (le_abs_self R)⟩
  have heval_tsum : (padeCotNum m).eval w / ((2 * m + 1)‼ : ℝ) = ∑' k : ℕ, c m k * w ^ k := by
    rw [eval_eq_sum_range, Finset.sum_div,
      tsum_eq_sum (s := Finset.range ((padeCotNum m).natDegree + 1))]
    · exact Finset.sum_congr rfl fun k _ ↦ by dsimp [c]; ring
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      dsimp [c]
      rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_div, zero_mul]
  have heven_tsum : evenCos w = ∑' k : ℕ, a k * w ^ k := by
    rw [evenCos_def]; exact tsum_congr fun k ↦ by dsimp [a]; ring
  have hsum_a : Summable (fun k : ℕ ↦ a k * w ^ k) :=
    Summable.of_norm_bounded hB_sum fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, ha_abs k, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg w) hwB k) (by positivity)
  have hsum_c : Summable (fun k : ℕ ↦ c m k * w ^ k) :=
    Summable.of_norm_bounded hB_sum fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul (abs_padeCotNum_coeff_div_le_conv m k)
        (pow_le_pow_left₀ (abs_nonneg w) hwB k) (pow_nonneg (abs_nonneg w) k) (by positivity)
  have hsum_diff : Summable (fun k : ℕ ↦ |a k - c m k| * B ^ k) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
      have h1 : |a k - c m k| ≤ 2 * (1 / ((2 * k).factorial : ℝ)) := by
        linarith [abs_sub (a k) (c m k), ha_abs k, abs_padeCotNum_coeff_div_le_conv m k]
      nlinarith [pow_nonneg (abs_nonneg R) k]) (hB_sum.mul_left 2)
  have hsub_sum := hsum_a.sub hsum_c
  rw [Real.dist_eq, heven_tsum, heval_tsum, ← hsum_a.tsum_sub hsum_c, ← Real.norm_eq_abs]
  refine ((norm_tsum_le_tsum_norm hsub_sum.norm).trans
    (Summable.tsum_le_tsum (fun k ↦ ?_) hsub_sum.norm hsum_diff)).trans_lt hm
  rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg w) hwB k) (abs_nonneg _)

/-- Continuity of `Polynomial.evenCos` on `ℝ`. -/
@[fun_prop]
theorem continuous_evenCos : Continuous evenCos := by
  refine continuous_iff_continuousAt.mpr fun w ↦ ?_
  let R : ℝ := |w| + 1
  have hsub : Set.Ioo (-R) R ⊆ Set.Icc (-R) R := Set.Ioo_subset_Icc_self
  have hmem : Set.Ioo (-R) R ∈ 𝓝 w :=
    isOpen_Ioo.mem_nhds ⟨by linarith [neg_abs_le w], by linarith [le_abs_self w]⟩
  exact (((tendstoUniformlyOn_padeCotNum_div R).mono hsub).continuousOn
    (Frequently.of_forall fun m ↦
      ((padeCotNum m).continuous.div_const _).continuousOn)).continuousAt hmem

/-- **Uniform convergence of `P_m(w) / Q_m(w)` on pole-free compact sets**: for every compact set
`K ⊆ ℝ` with `∀ w ∈ K, evenSinc w ≠ 0`, eventually `(padeCotDen m).eval w ≠ 0` for all `w ∈ K`,
and `(padeCotNum m).eval w / (padeCotDen m).eval w → evenCos w / evenSinc w` uniformly on `K`. -/
theorem tendstoUniformlyOn_padeCot_div_of_isCompact {K : Set ℝ} (hK : IsCompact K)
    (hw : ∀ w ∈ K, evenSinc w ≠ 0) :
    (∀ᶠ m : ℕ in atTop, ∀ w ∈ K, (padeCotDen m).eval w ≠ 0) ∧
      TendstoUniformlyOn (fun m : ℕ ↦ fun w : ℝ ↦ (padeCotNum m).eval w / (padeCotDen m).eval w)
        (fun w : ℝ ↦ evenCos w / evenSinc w) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨Eventually.of_forall (by simp), tendstoUniformlyOn_empty⟩
  · obtain ⟨R, hR_ball⟩ := hK.isBounded.subset_closedBall 0
    have hK_sub : K ⊆ Set.Icc (-R) R := fun w hwK ↦ by
      have hwB := hR_ball hwK
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hwB
      exact abs_le.mp hwB
    obtain ⟨w_min, hw_min_K, hw_isMin⟩ :=
      hK.exists_isMinOn hKne continuous_evenSinc.abs.continuousOn
    let m0 : ℝ := |evenSinc w_min|
    have hm0_pos : 0 < m0 := abs_pos.mpr (hw w_min hw_min_K)
    obtain ⟨w_max, -, hw_isMax⟩ :=
      hK.exists_isMaxOn hKne continuous_evenCos.abs.continuousOn
    let M_num : ℝ := |evenCos w_max| + 1
    have hM_num_pos : 0 < M_num := by dsimp [M_num]; positivity
    have hg := (tendstoUniformlyOn_padeCotNum_div R).mono hK_sub
    have hf := (tendstoUniformlyOn_padeCotDen_div R).mono hK_sub
    have hne : ∀ᶠ m : ℕ in atTop, ∀ w ∈ K, (padeCotDen m).eval w ≠ 0 := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf (m0 / 2) (half_pos hm0_pos)]
        with m hm w hwK hev
      have hbd := hm w hwK
      have hm0_le : m0 ≤ |evenSinc w| := hw_isMin hwK
      rw [Real.dist_eq, hev, zero_div, sub_zero] at hbd
      linarith [abs_nonneg (evenSinc w)]
    refine ⟨hne, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    let δ_num : ℝ := ε * (m0 / 4)
    let δ_den : ℝ := min (m0 / 2) (ε * m0 ^ 2 / (4 * M_num))
    have hδ_num_pos : 0 < δ_num := by dsimp [δ_num]; positivity
    have hδ_den_pos : 0 < δ_den :=
      lt_min (half_pos hm0_pos) (div_pos (by positivity) (by positivity))
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg δ_num hδ_num_pos,
      Metric.tendstoUniformlyOn_iff.mp hf δ_den hδ_den_pos] with m hgm hfm w hwK
    let gm : ℝ := (padeCotNum m).eval w / ((2 * m + 1)‼ : ℝ)
    let fm : ℝ := (padeCotDen m).eval w / ((2 * m + 1)‼ : ℝ)
    have hgm_bd : |evenCos w - gm| < δ_num := by simpa [Real.dist_eq, gm] using hgm w hwK
    have hfm_bd : |evenSinc w - fm| < δ_den := by simpa [Real.dist_eq, fm] using hfm w hwK
    have hfm_half : |evenSinc w - fm| < m0 / 2 := hfm_bd.trans_le (min_le_left _ _)
    have hm0_le : m0 ≤ |evenSinc w| := hw_isMin hwK
    have hfm_lb : m0 / 2 < |fm| := by linarith [abs_sub_abs_le_abs_sub (evenSinc w) fm]
    have hfm_ne : fm ≠ 0 := abs_pos.mp ((half_pos hm0_pos).trans hfm_lb)
    have hsinc_ne : evenSinc w ≠ 0 := hw w hwK
    have hdf_ne : ((2 * m + 1)‼ : ℝ) ≠ 0 := by positivity
    have hratio : (padeCotNum m).eval w / (padeCotDen m).eval w = gm / fm := by
      dsimp [gm, fm]; field_simp [hdf_ne]
    have hsplit : evenCos w / evenSinc w - gm / fm =
        (evenCos w - gm) / fm + evenCos w * (fm - evenSinc w) / (evenSinc w * fm) := by
      field_simp [hsinc_ne, hfm_ne]; ring
    have ht1 : |(evenCos w - gm) / fm| < ε / 2 := by
      rw [abs_div]
      calc |evenCos w - gm| / |fm|
          < δ_num / (m0 / 2) := by
            rw [div_lt_div_iff₀ (abs_pos.mpr hfm_ne) (half_pos hm0_pos)]
            nlinarith [abs_nonneg (evenCos w - gm)]
        _ = ε / 2 := by dsimp [δ_num]; field_simp [hm0_pos.ne']; ring
    have ht2 : |evenCos w * (fm - evenSinc w) / (evenSinc w * fm)| ≤ ε / 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_sub_comm]
      have hM_le : |evenCos w| ≤ M_num := by
        have hmx : |evenCos w| ≤ |evenCos w_max| := hw_isMax hwK
        dsimp [M_num]; linarith
      have hnum_le : |evenCos w| * |evenSinc w - fm| ≤ M_num * (ε * m0 ^ 2 / (4 * M_num)) :=
        mul_le_mul hM_le (hfm_bd.le.trans (min_le_right _ _)) (abs_nonneg _) hM_num_pos.le
      have hden_ge : m0 * (m0 / 2) ≤ |evenSinc w| * |fm| :=
        mul_le_mul hm0_le hfm_lb.le (half_pos hm0_pos).le (hm0_pos.le.trans hm0_le)
      calc |evenCos w| * |evenSinc w - fm| / (|evenSinc w| * |fm|)
          ≤ (M_num * (ε * m0 ^ 2 / (4 * M_num))) / (m0 * (m0 / 2)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = ε / 2 := by field_simp [hm0_pos.ne', hM_num_pos.ne']; ring
    rw [Real.dist_eq, hratio, hsplit]
    linarith [abs_add_le ((evenCos w - gm) / fm)
      (evenCos w * (fm - evenSinc w) / (evenSinc w * fm))]

/-- **Uniform convergence of the diagonal Padé approximant `P_{2N}(w) / Q_{2N}(w)` on compact
sets**: for every compact set `K ⊆ ℝ` with `∀ w ∈ K, evenSinc w ≠ 0`, eventually
`(padeCotDen (2 * N)).eval w ≠ 0` for all `w ∈ K`, and
`(padeCotNum (2 * N)).eval w / (padeCotDen (2 * N)).eval w → evenCos w / evenSinc w` uniformly
on `K`. -/
theorem tendstoUniformlyOn_padeCotNum_div_padeCotDen {K : Set ℝ} (hK : IsCompact K)
    (hw : ∀ w ∈ K, evenSinc w ≠ 0) :
    (∀ᶠ N : ℕ in atTop, ∀ w ∈ K, (padeCotDen (2 * N)).eval w ≠ 0) ∧
      TendstoUniformlyOn
        (fun N : ℕ ↦ fun w : ℝ ↦ (padeCotNum (2 * N)).eval w / (padeCotDen (2 * N)).eval w)
        (fun w : ℝ ↦ evenCos w / evenSinc w) atTop K := by
  have htwo : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  obtain ⟨hne, hunif⟩ := tendstoUniformlyOn_padeCot_div_of_isCompact hK hw
  exact ⟨htwo.eventually hne, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
    htwo.eventually (Metric.tendstoUniformlyOn_iff.mp hunif ε hε)⟩

/-- **Pointwise convergence of the diagonal cotangent Padé approximant** for every `w : ℝ` with
`evenSinc w ≠ 0` (covering both trigonometric `w = z ^ 2` and hyperbolic `w = -(y ^ 2)`
regimes): for sufficiently large `N`, `(padeCotDen (2 * N)).eval w ≠ 0`, and
`(padeCotNum (2 * N)).eval w / (padeCotDen (2 * N)).eval w → evenCos w / evenSinc w`. -/
theorem tendsto_padeCotNum_div_padeCotDen {w : ℝ} (hw : evenSinc w ≠ 0) :
    (∀ᶠ N : ℕ in atTop, (padeCotDen (2 * N)).eval w ≠ 0) ∧
      Tendsto (fun N : ℕ ↦ (padeCotNum (2 * N)).eval w / (padeCotDen (2 * N)).eval w)
        atTop (𝓝 (evenCos w / evenSinc w)) := by
  obtain ⟨hne, hunif⟩ := tendstoUniformlyOn_padeCotNum_div_padeCotDen isCompact_singleton
    (fun x hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hw)
  exact ⟨hne.mono fun _ hN ↦ hN w rfl, hunif.tendsto_at rfl⟩

/-- **Trigonometric regime** ($w = z^2$): for every `z : ℝ` with `∀ k : ℤ, k ≠ 0 → z ≠ k * π`,
eventually `(padeCotDen (2 * N)).eval (z ^ 2) ≠ 0`, and
`(padeCotNum (2 * N)).eval (z ^ 2) / (padeCotDen (2 * N)).eval (z ^ 2) → Real.mulCot z`. -/
theorem tendsto_padeCot_eval_sq_mulCot {z : ℝ} (hz : ∀ k : ℤ, k ≠ 0 → z ≠ k * Real.pi) :
    (∀ᶠ N : ℕ in atTop, (padeCotDen (2 * N)).eval (z ^ 2) ≠ 0) ∧
      Tendsto (fun N : ℕ ↦
          (padeCotNum (2 * N)).eval (z ^ 2) / (padeCotDen (2 * N)).eval (z ^ 2))
        atTop (𝓝 (Real.mulCot z)) := by
  have hsinc_ne : evenSinc (z ^ 2) ≠ 0 := by
    rw [evenSinc_sq]
    by_cases hz0 : z = 0
    · simp [hz0]
    · rw [Real.sinc_of_ne_zero hz0]
      refine div_ne_zero (fun hsin ↦ ?_) hz0
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hz0 (by simpa using hk.symm)
      · exact hz k hk0 hk.symm
  have h := tendsto_padeCotNum_div_padeCotDen hsinc_ne
  rwa [evenCos_sq, evenSinc_sq, ← Real.mulCot_eq_cos_div_sinc] at h

/-- **Hyperbolic and zero regimes** ($w = -y^2$): for every `y : ℝ`,
`(padeCotDen (2 * N)).eval (-(y ^ 2)) ≠ 0` for all `N : ℕ`, and
`(padeCotNum (2 * N)).eval (-(y ^ 2)) / (padeCotDen (2 * N)).eval (-(y ^ 2)) → Real.mulCoth y`. -/
theorem tendsto_padeCot_eval_neg_sq_mulCoth (y : ℝ) :
    (∀ N : ℕ, (padeCotDen (2 * N)).eval (-(y ^ 2)) ≠ 0) ∧
      Tendsto (fun N : ℕ ↦
          (padeCotNum (2 * N)).eval (-(y ^ 2)) / (padeCotDen (2 * N)).eval (-(y ^ 2)))
        atTop (𝓝 (Real.mulCoth y)) := by
  have hne : ∀ N : ℕ, (padeCotDen (2 * N)).eval (-(y ^ 2)) ≠ 0 := by
    intro N hev
    rw [eval_padeCotDen_two_mul_eq_zero_iff] at hev
    obtain ⟨i, hi⟩ := hev
    nlinarith [padeCotPole_pos N i, sq_nonneg y]
  have hsinc_ne : evenSinc (-(y ^ 2)) ≠ 0 := by
    rw [evenSinc_neg_sq]
    split_ifs with hy
    · exact one_ne_zero
    · exact div_ne_zero (Real.sinh_ne_zero.mpr hy) hy
  have h := (tendsto_padeCotNum_div_padeCotDen hsinc_ne).2
  have hlim : evenCos (-(y ^ 2)) / evenSinc (-(y ^ 2)) = Real.mulCoth y := by
    rw [evenCos_neg_sq, evenSinc_neg_sq]
    by_cases hy : y = 0
    · simp [hy]
    · rw [ite_eq_right hy, Real.mulCoth_of_ne_zero hy, Real.coth_eq_cosh_div_sinh]
      field_simp [hy, Real.sinh_ne_zero.mpr hy]
  exact ⟨hne, hlim ▸ h⟩

/-- **Full-sequence Lambert cotangent convergent limit**: for every `z : ℝ` with
`∀ k : ℤ, k ≠ 0 → z ≠ k * π`, eventually `(padeCotDen m).eval (z ^ 2) ≠ 0`, and
`(padeCotNum m).eval (z ^ 2) / (padeCotDen m).eval (z ^ 2) → Real.mulCot z` as `m → ∞`. -/
theorem tendsto_padeCot_all_eval_sq_mulCot {z : ℝ} (hz : ∀ k : ℤ, k ≠ 0 → z ≠ k * Real.pi) :
    (∀ᶠ m : ℕ in atTop, (padeCotDen m).eval (z ^ 2) ≠ 0) ∧
      Tendsto (fun m : ℕ ↦ (padeCotNum m).eval (z ^ 2) / (padeCotDen m).eval (z ^ 2))
        atTop (𝓝 (Real.mulCot z)) := by
  have hsinc_ne : evenSinc (z ^ 2) ≠ 0 := by
    rw [evenSinc_sq]
    by_cases hz0 : z = 0
    · simp [hz0]
    · rw [Real.sinc_of_ne_zero hz0]
      refine div_ne_zero (fun hsin ↦ ?_) hz0
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hz0 (by simpa using hk.symm)
      · exact hz k hk0 hk.symm
  obtain ⟨hne, hunif⟩ := tendstoUniformlyOn_padeCot_div_of_isCompact isCompact_singleton
    (fun x hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hsinc_ne)
  have hlim : evenCos (z ^ 2) / evenSinc (z ^ 2) = Real.mulCot z := by
    rw [evenCos_sq, evenSinc_sq, ← Real.mulCot_eq_cos_div_sinc]
  exact ⟨hne.mono fun _ hm ↦ hm (z ^ 2) rfl, hlim ▸ hunif.tendsto_at rfl⟩

/-- **Full-sequence Lambert tangent convergent limit**: for every `z : ℝ` with
`∀ k : ℤ, z ≠ (k + 1 / 2) * π`, eventually `(padeCotNum m).eval (z ^ 2) ≠ 0`, and
`z ^ 2 * (padeCotDen m).eval (z ^ 2) / (padeCotNum m).eval (z ^ 2) → z * Real.tan z` as
`m → ∞`. -/
theorem tendsto_padeTan_eval_sq_mul_tan {z : ℝ}
    (hz : ∀ k : ℤ, z ≠ ((k : ℝ) + 1 / 2) * Real.pi) :
    (∀ᶠ m : ℕ in atTop, (padeCotNum m).eval (z ^ 2) ≠ 0) ∧
      Tendsto (fun m : ℕ ↦ z ^ 2 * (padeCotDen m).eval (z ^ 2) / (padeCotNum m).eval (z ^ 2))
        atTop (𝓝 (z * Real.tan z)) := by
  have hcos_ne : Real.cos z ≠ 0 := fun hcos ↦ by
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
    refine hz k ?_
    calc z = (2 * (k : ℝ) + 1) * Real.pi / 2 := hk
      _ = ((k : ℝ) + 1 / 2) * Real.pi := by ring
  have hmem : z ^ 2 ∈ Set.Icc (-(z ^ 2)) (z ^ 2) := ⟨by nlinarith [sq_nonneg z], le_rfl⟩
  have hnum : Tendsto (fun m : ℕ ↦ (padeCotNum m).eval (z ^ 2) / ((2 * m + 1)‼ : ℝ))
      atTop (𝓝 (Real.cos z)) := by
    simpa [evenCos_sq] using (tendstoUniformlyOn_padeCotNum_div (z ^ 2)).tendsto_at hmem
  have hden : Tendsto (fun m : ℕ ↦ (padeCotDen m).eval (z ^ 2) / ((2 * m + 1)‼ : ℝ))
      atTop (𝓝 (Real.sinc z)) := by
    simpa [evenSinc_sq] using (tendstoUniformlyOn_padeCotDen_div (z ^ 2)).tendsto_at hmem
  have hne : ∀ᶠ m : ℕ in atTop, (padeCotNum m).eval (z ^ 2) ≠ 0 :=
    (hnum.eventually_ne hcos_ne).mono fun m hm hev ↦ hm (by simp [hev])
  refine ⟨hne, ?_⟩
  have hdiv := (hden.const_mul (z ^ 2)).div hnum hcos_ne
  have htarget : z ^ 2 * Real.sinc z / Real.cos z = z * Real.tan z := by
    by_cases hz0 : z = 0
    · simp [hz0]
    · rw [Real.sinc_of_ne_zero hz0, Real.tan_eq_sin_div_cos]
      field_simp [hz0, hcos_ne]
  rw [htarget] at hdiv
  refine hdiv.congr' ?_
  filter_upwards with m
  have hdf : ((2 * m + 1)‼ : ℝ) ≠ 0 := by positivity
  dsimp only [Pi.div_apply]
  field_simp [hdf]

end Polynomial
