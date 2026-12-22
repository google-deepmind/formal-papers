module

public import PaperLib.Analysis.QDifference.PureSlopeBorel

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sectorial Analytic Continuation and $q$-Exponential Growth for Pure-Slope Operators

Sectorial analytic continuation and $q$-exponential growth bounds for solutions of pure-slope
$q$-Borel functional equations ($q > 1$), covering both the same-slope ($k = \ell$) and
higher-slope ($k < \ell$) regimes.

All results are proved under standard Lean axioms.

## Main declarations

* `QDifference.exists_continuation_sameSlope`: same-slope ($k = \ell$) sectorial analytic
  continuation and $q$-exponential growth of order $k^{-1}$ along any non-singular direction.
* `QDifference.exists_continuation_higherSlope`: higher-slope ($k < \ell$) pushdown analytic
  continuation and $q$-exponential growth of order $\delta \in (0, k^{-1} - \ell^{-1}]$ on the
  entire sector without angle shrinking.
-/

public section

open Complex Finset PowerSeries Set
open scoped LaurentSeries PowerSeries Real NNReal ENNReal

namespace QDifference

/-! ### Sectorial analytic continuation and $q$-exponential growth -/

section SectorialContinuation

private lemma natCast_mul_pred (s : ℕ) :
    ((s * (s - 1) : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
  cases s with | zero => simp | succ t => simp [Nat.cast_add]

private lemma exists_uniform_coeff_bound {q : ℝ} (hq : 1 < q)
    (L : ConvergentOp ℂ (realUnit hq)) :
    ∃ C A : ℝ, 1 ≤ C ∧ 1 ≤ A ∧
      ∀ j ≤ L.natDegree, ∀ s : ℕ, ‖PowerSeries.coeff s (L.coeff j : ℂ⟦X⟧)‖ ≤ C * A ^ s := by
  have hex : ∀ j ∈ Finset.range (L.natDegree + 1),
      ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 < p.2 ∧
        ∀ s : ℕ, ‖PowerSeries.coeff s (L.coeff j : ℂ⟦X⟧)‖ ≤ p.1 * p.2 ^ s := fun j _ ↦ by
    obtain ⟨C, A, hC, hA, hbd⟩ := (L.coeff j).property.exists_bound; exact ⟨⟨C, A⟩, hC, hA, hbd⟩
  choose f hf using hex
  have hne : (Finset.range (L.natDegree + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let g1 : ℕ → ℝ := fun j ↦ if hj : j ∈ Finset.range (L.natDegree + 1) then (f j hj).1 else 0
  let g2 : ℕ → ℝ := fun j ↦ if hj : j ∈ Finset.range (L.natDegree + 1) then (f j hj).2 else 0
  refine ⟨max 1 ((Finset.range (L.natDegree + 1)).sup' hne g1),
    max 1 ((Finset.range (L.natDegree + 1)).sup' hne g2), le_max_left _ _, le_max_left _ _,
    fun j hj s ↦ ?_⟩
  have hj' : j ∈ Finset.range (L.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact ((hf j hj').2.2 s).trans (mul_le_mul
    (le_trans (by simpa only [g1, hj', ↓reduceDIte] using Finset.le_sup' g1 hj') (le_max_right _ _))
    (pow_le_pow_left₀ (hf j hj').2.1.le (le_trans
      (by simpa only [g2, hj', ↓reduceDIte] using Finset.le_sup' g2 hj') (le_max_right _ _)) s)
    (pow_nonneg (hf j hj').2.1.le s) (zero_le_one.trans (le_max_left _ _)))

private noncomputable def qShift (q : ℝ) (k ℓ : ℕ+) (j m : ℕ) : ℝ :=
  q ^ (-(((j * ((ℓ : ℕ) - (k : ℕ)) + m : ℕ) : ℝ) / (k : ℝ)))

private noncomputable def qQuad (q : ℝ) (k : ℕ+) (s : ℕ) : ℝ :=
  q ^ (-(((s * (s - 1) : ℕ) : ℝ) / (2 * (k : ℝ))))

private lemma qShift_pos {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) (j m : ℕ) : 0 < qShift q k ℓ j m :=
  Real.rpow_pos_of_pos (zero_lt_one.trans hq) _

private lemma qShift_le_one {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) (j m : ℕ) : qShift q k ℓ j m ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hq.le (neg_nonpos.mpr (by positivity))

private lemma qShift_le_step {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) {j m : ℕ}
    (hpos : 1 ≤ j * ((ℓ : ℕ) - (k : ℕ)) + m) : qShift q k ℓ j m ≤ q ^ (-(1 : ℝ) / (k : ℝ)) := by
  refine Real.rpow_le_rpow_of_exponent_le hq.le ?_; rw [neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_right (by exact_mod_cast hpos) (by positivity))

private lemma qQuad_pos {q : ℝ} (hq : 1 < q) (k : ℕ+) (s : ℕ) : 0 < qQuad q k s :=
  Real.rpow_pos_of_pos (zero_lt_one.trans hq) _

private lemma pureSlopeBorelTerm_eq {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) (hkl : k ≤ ℓ)
    (L : ConvergentOp ℂ (realUnit hq)) (G : ℂ → ℂ) (j m : ℕ) (ξ : ℂ) :
    pureSlopeBorelTerm hq k ℓ L G j m ξ =
      PowerSeries.coeff (j * (ℓ : ℕ) + m) (L.coeff j : ℂ⟦X⟧) *
        (qQuad q k (j * (ℓ : ℕ) + m) : ℂ) * ξ ^ (j * (ℓ : ℕ) + m) *
        G ((qShift q k ℓ j m : ℂ) * ξ) := by
  rw [pureSlopeBorelTerm_def, qQuad, qShift, neg_div]
  have hcast : ((j * ((ℓ : ℕ) - (k : ℕ)) + m : ℕ) : ℝ) =
      (j : ℝ) * ((ℓ : ℝ) - (k : ℝ)) + (m : ℝ) := by
    push_cast
    rw [Nat.cast_sub (show (k : ℕ) ≤ (ℓ : ℕ) from hkl)]
  rw [hcast]

private noncomputable def stepRadius (q : ℝ) (k : ℕ+) (r₀ : ℝ) (N : ℕ) : ℝ :=
  q ^ ((N : ℝ) / (k : ℝ)) * r₀

private noncomputable def stepSet (q : ℝ) (k : ℕ+) (θ ε r₀ : ℝ) (N : ℕ) : Set ℂ :=
  dirOpenSector θ ε ∩ Metric.ball 0 (stepRadius q k r₀ N)

private noncomputable def qExpWeight (q δ A r : ℝ) : ℝ :=
  (max (Real.log r) 0) ^ 2 / (2 * δ * Real.log q) + A * max (Real.log r) 0

private lemma stepRadius_zero (q : ℝ) (k : ℕ+) (r₀ : ℝ) : stepRadius q k r₀ 0 = r₀ := by
  simp [stepRadius]

private lemma stepRadius_pos {q : ℝ} (hq : 1 < q) (k : ℕ+) {r₀ : ℝ} (hr₀ : 0 < r₀) (N : ℕ) :
    0 < stepRadius q k r₀ N := mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hq) _) hr₀

private lemma stepSet_mono {q : ℝ} (hq : 1 < q) (k : ℕ+) {θ ε r₀ : ℝ} (hr₀ : 0 < r₀)
    {M N : ℕ} (hMN : M ≤ N) : stepSet q k θ ε r₀ M ⊆ stepSet q k θ ε r₀ N :=
  fun _ hξ ↦ ⟨hξ.1, Metric.ball_subset_ball (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hq.le
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hMN) (by positivity))) hr₀.le) hξ.2⟩

private lemma exists_lt_stepRadius {q : ℝ} (hq : 1 < q) (k : ℕ+) {r₀ : ℝ} (hr₀ : 0 < r₀) (x : ℝ) :
    ∃ N : ℕ, x < stepRadius q k r₀ N := by
  have htend := tendsto_pow_atTop_atTop_of_one_lt
    (Real.one_lt_rpow hq (by positivity : (0 : ℝ) < (1 : ℝ) / (k : ℝ)))
  obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop (x / r₀)).exists
  refine ⟨N, ?_⟩; rw [div_lt_iff₀ hr₀] at hN; rw [stepRadius]
  have hpow : (q ^ ((1 : ℝ) / (k : ℝ))) ^ N = q ^ ((N : ℝ) / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_lt_one.trans hq).le]; congr 1; ring
  rwa [← hpow]

private lemma mul_mem_dirOpenSector {c : ℝ} (hc : 0 < c) {θ ε : ℝ} {ξ : ℂ}
    (hξ : ξ ∈ dirOpenSector θ ε) : (c : ℂ) * ξ ∈ dirOpenSector θ ε := by
  rw [mem_dirOpenSector_iff] at hξ ⊢
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hξ.1, ?_⟩
  rw [show Complex.exp (-(θ : ℂ) * Complex.I) * ((c : ℂ) * ξ) =
      (c : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * ξ) by ring, Complex.arg_ofReal_mul hc]
  exact hξ.2

private lemma qShift_mul_mem_stepSet {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) {θ ε r₀ : ℝ} (hr₀ : 0 < r₀)
    {j m N : ℕ} (hpos : 1 ≤ j * ((ℓ : ℕ) - (k : ℕ)) + m) {ξ : ℂ}
    (hξ : ξ ∈ stepSet q k θ ε r₀ (N + 1)) :
    (qShift q k ℓ j m : ℂ) * ξ ∈ stepSet q k θ ε r₀ N := by
  refine ⟨mul_mem_dirOpenSector (qShift_pos hq k ℓ j m) hξ.1, ?_⟩
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (qShift_pos hq k ℓ j m).le]
  have hξ_lt : ‖ξ‖ < stepRadius q k r₀ (N + 1) := by
    simpa [Metric.mem_ball, dist_zero_right] using hξ.2
  have hstep : q ^ (-(1 : ℝ) / (k : ℝ)) * stepRadius q k r₀ (N + 1) = stepRadius q k r₀ N := by
    rw [stepRadius, stepRadius, ← mul_assoc, ← Real.rpow_add (zero_lt_one.trans hq)]
    congr 2; push_cast; ring
  exact (mul_lt_mul_of_pos_left hξ_lt (qShift_pos hq k ℓ j m)).trans_le
    ((mul_le_mul_of_nonneg_right (qShift_le_step hq k ℓ hpos)
      (stepRadius_pos hq k hr₀ (N + 1)).le).trans_eq hstep)

private lemma norm_qShift_mul {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) (j m : ℕ) {ξ : ℂ}
    (hξ : 0 < ‖ξ‖) :
    ‖(qShift q k ℓ j m : ℂ) * ξ‖ =
      Real.exp (Real.log ‖ξ‖ -
        ((j * ((ℓ : ℕ) - (k : ℕ)) + m : ℕ) : ℝ) * Real.log q / (k : ℝ)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (qShift_pos hq k ℓ j m).le, qShift,
    Real.rpow_def_of_pos (zero_lt_one.trans hq)]
  conv_lhs => rw [← Real.exp_log hξ]
  rw [← Real.exp_add]; congr 1; ring

private lemma summable_pow_mul_qQuad {q : ℝ} (hq : 1 < q) (k : ℕ+) {B : ℝ} (hB : 0 ≤ B) :
    Summable fun s : ℕ ↦ B ^ s * qQuad q k s := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have htend := tendsto_pow_atTop_atTop_of_one_lt
    (Real.one_lt_rpow hq (by positivity : (0 : ℝ) < (1 : ℝ) / (2 * (k : ℝ))))
  obtain ⟨S₀, hS₀⟩ := (htend.eventually_ge_atTop (2 * B)).exists
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) ?_
  filter_upwards [Filter.eventually_ge_atTop (S₀ + 1)] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hB s) (qQuad_pos hq k s).le)]
  have hrew : qQuad q k s = (q ^ (-(((s - 1 : ℕ) : ℝ) / (2 * (k : ℝ))))) ^ s := by
    rw [qQuad, ← Real.rpow_mul_natCast hq_pos.le]; congr 1; push_cast; ring
  rw [hrew, ← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ s
  have hpow_ge : 2 * B ≤ q ^ (((s - 1 : ℕ) : ℝ) / (2 * (k : ℝ))) := by
    have h1 : (q ^ ((1 : ℝ) / (2 * (k : ℝ)))) ^ S₀ = q ^ ((S₀ : ℝ) / (2 * (k : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; ring
    have h2 : q ^ ((S₀ : ℝ) / (2 * (k : ℝ))) ≤ q ^ (((s - 1 : ℕ) : ℝ) / (2 * (k : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hq.le
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity))
    linarith
  have hpos_q : 0 < q ^ (((s - 1 : ℕ) : ℝ) / (2 * (k : ℝ))) := Real.rpow_pos_of_pos hq_pos _
  rw [Real.rpow_neg hq_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ hpos_q zero_lt_two]; linarith

private lemma hasQExpGrowthOn_bddOn_stepSet {q δ θ ε r₀ : ℝ} (hq : 1 < q) (hδ : 0 < δ)
    (k : ℕ+) {H : ℂ → ℂ} (hH : HasQExpGrowthOn q δ θ ε H) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ ∈ stepSet q k θ ε r₀ N, ‖H ξ‖ ≤ B := by
  obtain ⟨_, C, hC, A, hA, hbd⟩ := hH; have hlq : 0 < Real.log q := Real.log_pos hq
  refine ⟨C * Real.exp (qExpWeight q δ A (stepRadius q k r₀ N)), by positivity, fun ξ hξ ↦ ?_⟩
  have hξ_lt : ‖ξ‖ < stepRadius q k r₀ N := by simpa [Metric.mem_ball, dist_zero_right] using hξ.2
  have hlog := max_le_max_right 0 (Real.log_le_log (norm_pos_iff.mpr hξ.1.1) hξ_lt.le)
  refine (hbd ξ hξ.1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  dsimp only [qExpWeight]
  linarith [div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) hlog 2)
    (by positivity : (0 : ℝ) ≤ 2 * δ * Real.log q), mul_le_mul_of_nonneg_left hlog hA]

private lemma exp_neg_sub_mul_log_two (K₀ : ℝ) (n : ℕ) :
    Real.exp (-K₀ - (n : ℝ) * Real.log 2) = Real.exp (-K₀) * (1 / 2 : ℝ) ^ n := by
  rw [sub_eq_add_neg, Real.exp_add, ← Real.log_pow]; congr 1
  rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n), one_div, inv_pow]

private lemma core_exp_rewrite {q δ A AL : ℝ} (hq : 1 < q) (k : ℕ+) (hAL1 : 1 ≤ AL)
    {r τ : ℝ} (hr : 0 < r) (s : ℕ) :
    AL ^ s * qQuad q k s * r ^ s * Real.exp (qExpWeight q δ A (Real.exp (Real.log r - τ))) =
      Real.exp (qExpWeight q δ A r) *
        Real.exp ((Real.log AL + Real.log q / (2 * (k : ℝ))) * (s : ℝ) -
          (s : ℝ) ^ 2 * Real.log q / (2 * (k : ℝ)) + (s : ℝ) * Real.log r +
          qExpWeight q δ A (Real.exp (Real.log r - τ)) -
          qExpWeight q δ A (Real.exp (Real.log r))) := by
  rw [← Real.exp_add, Real.exp_log hr, qQuad, Real.rpow_def_of_pos (zero_lt_one.trans hq),
    ← Real.exp_log (pow_pos (zero_lt_one.trans_le hAL1) s), Real.log_pow,
    ← Real.exp_log (pow_pos hr s), Real.log_pow, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; rw [natCast_mul_pred s]; ring

private lemma norm_tsum_le_two_mul_of_geom_half {f : ℕ → ℂ} {B : ℝ}
    (h : ∀ m : ℕ, ‖f m‖ ≤ B * (1 / 2 : ℝ) ^ m) : ‖∑' m : ℕ, f m‖ ≤ 2 * B := by
  have hhalf : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 := by
    have h1 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rwa [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h1
  have hdom := hhalf.summable.mul_left B
  have hsumm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h hdom
  exact (norm_tsum_le_tsum_norm hsumm).trans <|
    (hsumm.tsum_le_tsum h hdom).trans_eq (by rw [tsum_mul_left, hhalf.tsum_eq]; ring)

private lemma norm_tsum_le_of_geom_half_succ {f : ℕ → ℂ} {B : ℝ}
    (h : ∀ m : ℕ, ‖f m‖ ≤ B * (1 / 2 : ℝ) ^ (m + 1)) : ‖∑' m : ℕ, f m‖ ≤ B := by
  have h' : ∀ m : ℕ, ‖f m‖ ≤ (B / 2) * (1 / 2 : ℝ) ^ m := fun m ↦ by
    have := h m
    rw [pow_succ'] at this
    linarith
  linarith [norm_tsum_le_two_mul_of_geom_half h']

private lemma exists_step_continuation {q : ℝ} (hq : 1 < q) (k : ℕ+) {θ ε r₀ M₀ c₀ : ℝ}
    (hr₀ : 0 < r₀) (hM₀ : 0 ≤ M₀) (hc₀ : 0 < c₀)
    {P H G₀ : ℂ → ℂ} {T : (ℂ → ℂ) → ℂ → ℂ}
    (hP_diff : DifferentiableOn ℂ P (dirOpenSector θ ε))
    (hP_lb : ∀ ξ ∈ dirOpenSector θ ε, c₀ ≤ ‖P ξ‖)
    (hH_diff : DifferentiableOn ℂ H (dirOpenSector θ ε))
    (hH_bd : ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ ∈ stepSet q k θ ε r₀ N, ‖H ξ‖ ≤ B)
    (hG₀_diff : DifferentiableOn ℂ G₀ (stepSet q k θ ε r₀ 0))
    (hG₀_bd : ∀ ξ ∈ stepSet q k θ ε r₀ 0, ‖G₀ ξ‖ ≤ M₀)
    (hG₀_eq : ∀ ξ ∈ stepSet q k θ ε r₀ 0, P ξ * G₀ ξ + T G₀ ξ = H ξ)
    (hT_congr : ∀ N (F₁ F₂ : ℂ → ℂ), Set.EqOn F₁ F₂ (stepSet q k θ ε r₀ N) →
      Set.EqOn (T F₁) (T F₂) (stepSet q k θ ε r₀ (N + 1)))
    (hT_step : ∀ N (F : ℂ → ℂ) (M : ℝ), 0 ≤ M →
      DifferentiableOn ℂ F (stepSet q k θ ε r₀ N) →
      (∀ ξ ∈ stepSet q k θ ε r₀ N, ‖F ξ‖ ≤ M) →
      DifferentiableOn ℂ (T F) (stepSet q k θ ε r₀ (N + 1)) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ ∈ stepSet q k θ ε r₀ (N + 1), ‖T F ξ‖ ≤ B) :
    ∃ G : ℂ → ℂ, (∀ ξ : ℂ, ‖ξ‖ < r₀ → G ξ = G₀ ξ) ∧
      DifferentiableOn ℂ G (dirOpenSector θ ε) ∧
      (∀ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ ∈ stepSet q k θ ε r₀ N, ‖G ξ‖ ≤ M) ∧
      (∀ ξ ∈ dirOpenSector θ ε, P ξ * G ξ + T G ξ = H ξ) := by
  let G_step : ℕ → ℂ → ℂ := Nat.rec G₀ fun _ F ξ ↦ (P ξ)⁻¹ * (H ξ - T F ξ)
  have hP_ne : ∀ ξ ∈ dirOpenSector θ ε, P ξ ≠ 0 :=
    fun ξ hξ ↦ norm_pos_iff.mp (lt_of_lt_of_le hc₀ (hP_lb ξ hξ))
  have hinv_le : ∀ ξ ∈ dirOpenSector θ ε, ‖(P ξ)⁻¹‖ ≤ c₀⁻¹ := fun ξ hξ ↦ by
    rw [norm_inv]; exact inv_anti₀ hc₀ (hP_lb ξ hξ)
  have hind : ∀ N : ℕ, DifferentiableOn ℂ (G_step N) (stepSet q k θ ε r₀ N) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ ξ ∈ stepSet q k θ ε r₀ N, ‖G_step N ξ‖ ≤ M) ∧
      Set.EqOn (G_step (N + 1)) (G_step N) (stepSet q k θ ε r₀ N) := by
    intro N; induction N with
    | zero =>
      refine ⟨hG₀_diff, ⟨M₀, hM₀, hG₀_bd⟩, fun ξ hξ ↦ ?_⟩
      change (P ξ)⁻¹ * (H ξ - T G₀ ξ) = G₀ ξ
      rw [show H ξ - T G₀ ξ = P ξ * G₀ ξ by rw [← hG₀_eq ξ hξ]; ring,
        inv_mul_cancel_left₀ (hP_ne ξ hξ.1)]
    | succ N ih =>
      obtain ⟨hdiffN, ⟨MN, hMN0, hbdN⟩, hagrN⟩ := ih
      obtain ⟨hTdiff, ⟨BT, hBT0, hTbd⟩⟩ := hT_step N (G_step N) MN hMN0 hdiffN hbdN
      obtain ⟨BH, hBH0, hHbd⟩ := hH_bd (N + 1)
      have hsub : stepSet q k θ ε r₀ (N + 1) ⊆ dirOpenSector θ ε := Set.inter_subset_left
      refine ⟨((hP_diff.mono hsub).inv fun ξ hξ ↦ hP_ne ξ hξ.1).mul
          ((hH_diff.mono hsub).sub hTdiff),
        ⟨c₀⁻¹ * (BH + BT), by positivity, fun ξ hξ ↦ ?_⟩, fun ξ hξ ↦ ?_⟩
      · change ‖(P ξ)⁻¹ * (H ξ - T (G_step N) ξ)‖ ≤ c₀⁻¹ * (BH + BT); rw [norm_mul]
        exact mul_le_mul (hinv_le ξ hξ.1)
          ((norm_sub_le _ _).trans (add_le_add (hHbd ξ hξ) (hTbd ξ hξ)))
          (norm_nonneg _) (by positivity)
      · change (P ξ)⁻¹ * (H ξ - T (G_step (N + 1)) ξ) = (P ξ)⁻¹ * (H ξ - T (G_step N) ξ)
        rw [hT_congr N (G_step (N + 1)) (G_step N) hagrN hξ]
  have hcompat : ∀ M N : ℕ, M ≤ N → Set.EqOn (G_step M) (G_step N) (stepSet q k θ ε r₀ M) := by
    intro M N hMN; induction hMN with
    | refl => exact Set.eqOn_refl _ _
    | @step N' hle ih => intro ξ hξ; rw [ih hξ, (hind N').2.2 (stepSet_mono hq k hr₀ hle hξ)]
  classical
  let level : ℂ → ℕ := fun ξ ↦ Nat.find (exists_lt_stepRadius hq k hr₀ ‖ξ‖)
  let G : ℂ → ℂ := fun ξ ↦ G_step (level ξ) ξ
  have hG_eq_step : ∀ N : ℕ, Set.EqOn G (G_step N) (stepSet q k θ ε r₀ N) := fun N ξ hξ ↦ by
    dsimp only [G]
    have hξL : ξ ∈ stepSet q k θ ε r₀ (level ξ) :=
      ⟨hξ.1, by simpa [Metric.mem_ball, dist_zero_right] using
        Nat.find_spec (exists_lt_stepRadius hq k hr₀ ‖ξ‖)⟩
    rcases le_total (level ξ) N with hle | hle
    · exact hcompat (level ξ) N hle hξL
    · exact (hcompat N (level ξ) hle hξ).symm
  refine ⟨G, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, fun N ↦ ?_, fun ξ hξ ↦ ?_⟩
  · have h0 : level ξ = 0 := Nat.le_zero.mp (Nat.find_min'
      (exists_lt_stepRadius hq k hr₀ ‖ξ‖) (by simpa [stepRadius_zero] using hξ))
    simp [G, h0, G_step]
  · have hmem : ξ ∈ stepSet q k θ ε r₀ (level ξ) :=
      ⟨hξ, by simpa [Metric.mem_ball, dist_zero_right] using
        Nat.find_spec (exists_lt_stepRadius hq k hr₀ ‖ξ‖)⟩
    have hopen : IsOpen (stepSet q k θ ε r₀ (level ξ)) :=
      (isOpen_dirOpenSector θ ε).inter Metric.isOpen_ball
    exact (((hind (level ξ)).1 ξ hmem).differentiableAt (hopen.mem_nhds hmem)
      |>.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun _ hw ↦
        hG_eq_step (level ξ) hw)).differentiableWithinAt
  · obtain ⟨M, hM0, hbd⟩ := (hind N).2.1
    exact ⟨M, hM0, fun ξ hξ ↦ by rw [hG_eq_step N hξ]; exact hbd ξ hξ⟩
  · set N : ℕ := level ξ
    have hmem : ξ ∈ stepSet q k θ ε r₀ (N + 1) := stepSet_mono hq k hr₀ (Nat.le_succ N)
      ⟨hξ, by simpa [Metric.mem_ball, dist_zero_right] using
        Nat.find_spec (exists_lt_stepRadius hq k hr₀ ‖ξ‖)⟩
    have hG_val : G ξ = (P ξ)⁻¹ * (H ξ - T (G_step N) ξ) := hG_eq_step (N + 1) hmem
    rw [hG_val, hT_congr N G (G_step N) (hG_eq_step N) hmem, mul_inv_cancel_left₀ (hP_ne ξ hξ)]
    ring

private lemma hasQExpGrowthOn_of_step_contraction {q : ℝ} (hq : 1 < q) (k : ℕ+)
    {δ θ ε r₀ c₀ C A CH AH : ℝ} (hδ0 : 0 < δ) (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hA : 0 ≤ A) (hCH : 0 < CH) (hAH_le : AH ≤ A) (hCH_le : c₀⁻¹ * CH ≤ (1 / 2) * C)
    {P G H : ℂ → ℂ} {T : (ℂ → ℂ) → ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G (dirOpenSector θ ε))
    (hP_lb : ∀ ξ ∈ dirOpenSector θ ε, c₀ ≤ ‖P ξ‖)
    (hG_eq : ∀ ξ ∈ dirOpenSector θ ε, P ξ * G ξ + T G ξ = H ξ)
    (hHbd : ∀ ξ ∈ dirOpenSector θ ε, ‖H ξ‖ ≤ CH * Real.exp (qExpWeight q δ AH ‖ξ‖))
    {N₀ : ℕ} (hN₀ : Real.exp 1 < stepRadius q k r₀ N₀)
    (hBase : ∀ ξ ∈ stepSet q k θ ε r₀ N₀, ‖G ξ‖ ≤ C)
    (hContract : ∀ N : ℕ, ∀ ξ ∈ stepSet q k θ ε r₀ (N + 1), Real.exp 1 ≤ ‖ξ‖ →
      (∀ w ∈ stepSet q k θ ε r₀ N, ‖G w‖ ≤ C * Real.exp (qExpWeight q δ A ‖w‖)) →
      ‖(P ξ)⁻¹‖ * ‖T G ξ‖ ≤ (1 / 2) * C * Real.exp (qExpWeight q δ A ‖ξ‖)) :
    HasQExpGrowthOn q δ θ ε G := by
  have hlq : 0 < Real.log q := Real.log_pos hq
  have hw0 : ∀ r : ℝ, 0 ≤ qExpWeight q δ A r := fun _ ↦ by dsimp only [qExpWeight]; positivity
  have hH_le : ∀ ξ ∈ dirOpenSector θ ε,
      ‖(P ξ)⁻¹‖ * ‖H ξ‖ ≤ (1 / 2) * C * Real.exp (qExpWeight q δ A ‖ξ‖) := fun ξ hξ ↦ by
    have hinv : ‖(P ξ)⁻¹‖ ≤ c₀⁻¹ := by rw [norm_inv]; exact inv_anti₀ hc₀ (hP_lb ξ hξ)
    have hH1 : ‖H ξ‖ ≤ CH * Real.exp (qExpWeight q δ A ‖ξ‖) :=
      (hHbd ξ hξ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        dsimp only [qExpWeight]
        linarith [mul_le_mul_of_nonneg_right hAH_le (le_max_right (Real.log ‖ξ‖) 0)])) hCH.le)
    calc ‖(P ξ)⁻¹‖ * ‖H ξ‖ ≤ c₀⁻¹ * (CH * Real.exp (qExpWeight q δ A ‖ξ‖)) :=
          mul_le_mul hinv hH1 (norm_nonneg _) (by positivity)
      _ = (c₀⁻¹ * CH) * Real.exp (qExpWeight q δ A ‖ξ‖) := by ring
      _ ≤ (1 / 2) * C * Real.exp (qExpWeight q δ A ‖ξ‖) := by gcongr
  have hstep : ∀ N : ℕ, ∀ ξ ∈ stepSet q k θ ε r₀ N,
      ‖G ξ‖ ≤ C * Real.exp (qExpWeight q δ A ‖ξ‖) := by
    intro N; induction N with
    | zero =>
      exact fun ξ hξ ↦ (hBase ξ (stepSet_mono hq k hr₀ (Nat.zero_le N₀) hξ)).trans
        (le_mul_of_one_le_right hC.le (Real.one_le_exp (hw0 ‖ξ‖)))
    | succ N ih =>
      intro ξ hξ; by_cases hlt : ‖ξ‖ < stepRadius q k r₀ N₀
      · exact (hBase ξ ⟨hξ.1, by simpa [Metric.mem_ball, dist_zero_right] using hlt⟩).trans
          (le_mul_of_one_le_right hC.le (Real.one_le_exp (hw0 ‖ξ‖)))
      · push Not at hlt
        have hP_ne : P ξ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc₀ (hP_lb ξ hξ.1))
        have hG_rew : G ξ = (P ξ)⁻¹ * (H ξ - T G ξ) := by
          rw [show H ξ - T G ξ = P ξ * G ξ by rw [← hG_eq ξ hξ.1]; ring,
            inv_mul_cancel_left₀ hP_ne]
        calc ‖G ξ‖ = ‖(P ξ)⁻¹‖ * ‖H ξ - T G ξ‖ := by rw [hG_rew, norm_mul]
          _ ≤ ‖(P ξ)⁻¹‖ * (‖H ξ‖ + ‖T G ξ‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
          _ = ‖(P ξ)⁻¹‖ * ‖H ξ‖ + ‖(P ξ)⁻¹‖ * ‖T G ξ‖ := mul_add _ _ _
          _ ≤ (1 / 2) * C * Real.exp (qExpWeight q δ A ‖ξ‖) +
                (1 / 2) * C * Real.exp (qExpWeight q δ A ‖ξ‖) :=
              add_le_add (hH_le ξ hξ.1) (hContract N ξ hξ (hN₀.le.trans hlt) ih)
          _ = C * Real.exp (qExpWeight q δ A ‖ξ‖) := by ring
  refine ⟨hG_diff, C, hC, A, hA, fun ξ hξ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_lt_stepRadius hq k hr₀ ‖ξ‖
  exact hstep N ξ ⟨hξ, by simpa [Metric.mem_ball, dist_zero_right] using hN⟩

private lemma pureSlopeRem_step {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) (hkl : k ≤ ℓ)
    (L : ConvergentOp ℂ (realUnit hq)) {θ ε r₀ : ℝ} (hr₀ : 0 < r₀)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, j ≤ L.natDegree) (shift : ℕ)
    (hpos : ∀ j ∈ J, ∀ m : ℕ, 1 ≤ j * ((ℓ : ℕ) - (k : ℕ)) + (m + shift))
    (N : ℕ) (F : ℂ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hF_diff : DifferentiableOn ℂ F (stepSet q k θ ε r₀ N))
    (hF_bd : ∀ ξ ∈ stepSet q k θ ε r₀ N, ‖F ξ‖ ≤ M) :
    DifferentiableOn ℂ
      (fun ξ ↦ ∑ j ∈ J, ∑' m : ℕ, pureSlopeBorelTerm hq k ℓ L F j (m + shift) ξ)
      (stepSet q k θ ε r₀ (N + 1)) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ ∈ stepSet q k θ ε r₀ (N + 1),
      ‖∑ j ∈ J, ∑' m : ℕ, pureSlopeBorelTerm hq k ℓ L F j (m + shift) ξ‖ ≤ B := by
  obtain ⟨CL, AL, hCL1, hAL1, hLbd⟩ := exists_uniform_coeff_bound hq L
  let RN : ℝ := stepRadius q k r₀ (N + 1)
  have hRN_pos : 0 < RN := stepRadius_pos hq k hr₀ (N + 1)
  let u : ℕ → ℕ → ℝ := fun j m ↦
    CL * M * (AL * RN) ^ (j * (ℓ : ℕ) + (m + shift)) * qQuad q k (j * (ℓ : ℕ) + (m + shift))
  have hu_summ : ∀ j ∈ J, Summable (u j) := fun j _ ↦ by
    have hbase := (summable_pow_mul_qQuad hq k (B := AL * RN) (by positivity)).mul_left (CL * M)
    simpa only [Function.comp_def, u, mul_assoc] using hbase.comp_injective
      (fun m₁ m₂ (h : j * (ℓ : ℕ) + (m₁ + shift) = j * (ℓ : ℕ) + (m₂ + shift)) ↦ by omega)
  have hterm_bd : ∀ j ∈ J, ∀ (m : ℕ) (ξ : ℂ), ξ ∈ stepSet q k θ ε r₀ (N + 1) →
      ‖pureSlopeBorelTerm hq k ℓ L F j (m + shift) ξ‖ ≤ u j m := fun j hj m ξ hξ ↦ by
    rw [pureSlopeBorelTerm_eq hq k ℓ hkl, norm_mul, norm_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (qQuad_pos hq k _).le]
    have hξ_lt : ‖ξ‖ < RN := by simpa [Metric.mem_ball, dist_zero_right] using hξ.2
    have h1 := hLbd j (hJ j hj) (j * (ℓ : ℕ) + (m + shift))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hξ_lt.le (j * (ℓ : ℕ) + (m + shift))
    have h3 := hF_bd _ (qShift_mul_mem_stepSet hq k ℓ hr₀ (hpos j hj m) hξ)
    have hq_nn := (qQuad_pos hq k (j * (ℓ : ℕ) + (m + shift))).le
    calc ‖PowerSeries.coeff (j * (ℓ : ℕ) + (m + shift)) (L.coeff j : ℂ⟦X⟧)‖ *
          qQuad q k (j * (ℓ : ℕ) + (m + shift)) * ‖ξ‖ ^ (j * (ℓ : ℕ) + (m + shift)) *
          ‖F ((qShift q k ℓ j (m + shift) : ℂ) * ξ)‖
        ≤ (CL * AL ^ (j * (ℓ : ℕ) + (m + shift))) * qQuad q k (j * (ℓ : ℕ) + (m + shift)) *
            RN ^ (j * (ℓ : ℕ) + (m + shift)) * M := by gcongr
      _ = u j m := by dsimp only [u]; rw [mul_pow]; ring
  refine ⟨DifferentiableOn.fun_sum fun j hj ↦
      Complex.differentiableOn_tsum_of_summable_norm (hu_summ j hj) (fun m ↦ ?_)
        ((isOpen_dirOpenSector θ ε).inter Metric.isOpen_ball) (hterm_bd j hj),
    ⟨∑ j ∈ J, ∑' m : ℕ, u j m, Finset.sum_nonneg fun j _ ↦ tsum_nonneg fun m ↦
      mul_nonneg (by positivity) (qQuad_pos hq k _).le, fun ξ hξ ↦ ?_⟩⟩
  · change DifferentiableOn ℂ (fun ξ ↦ pureSlopeBorelTerm hq k ℓ L F j (m + shift) ξ) _
    rw [show (fun ξ ↦ pureSlopeBorelTerm hq k ℓ L F j (m + shift) ξ) =
        fun ξ ↦ PowerSeries.coeff (j * (ℓ : ℕ) + (m + shift)) (L.coeff j : ℂ⟦X⟧) *
          (qQuad q k (j * (ℓ : ℕ) + (m + shift)) : ℂ) * ξ ^ (j * (ℓ : ℕ) + (m + shift)) *
          F ((qShift q k ℓ j (m + shift) : ℂ) * ξ) from
      funext fun ξ ↦ pureSlopeBorelTerm_eq hq k ℓ hkl L F j (m + shift) ξ]
    exact (((differentiableOn_const _).mul (differentiableOn_const _)).mul
      (differentiableOn_id.pow _)).mul (hF_diff.comp ((differentiableOn_const _).mul
        differentiableOn_id) fun ξ hξ ↦ qShift_mul_mem_stepSet hq k ℓ hr₀ (hpos j hj m) hξ)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hsumm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ hterm_bd j hj m ξ hξ) (hu_summ j hj)
    exact (norm_tsum_le_tsum_norm hsumm).trans
      (hsumm.tsum_le_tsum (fun m ↦ hterm_bd j hj m ξ hξ) (hu_summ j hj))

private lemma sameSlope_quad_exp_le {q : ℝ} (hq : 1 < q) (k : ℕ+) {B₀ K₀ A L : ℝ}
    (hB₀ : 0 < B₀) (hK₀ : 0 < K₀) (hL : 1 ≤ L) {m : ℕ} (hm : 1 ≤ m)
    (hA1 : (2 * (k : ℝ) / Real.log q) * (B₀ + Real.log 2 + K₀) ≤ A)
    (hA2 : 2 * (k : ℝ) * (B₀ + Real.log 2) ^ 2 / Real.log q + K₀ ≤ A) :
    B₀ * (m : ℝ) - (m : ℝ) ^ 2 * Real.log q / (2 * (k : ℝ)) + (m : ℝ) * L +
      qExpWeight q (k : ℝ)⁻¹ A (Real.exp (L - (m : ℝ) * Real.log q / (k : ℝ))) -
      qExpWeight q (k : ℝ)⁻¹ A (Real.exp L) ≤ -K₀ - (m : ℝ) * Real.log 2 := by
  set lam : ℝ := Real.log q; have hlam : 0 < lam := Real.log_pos hq
  have hk : (0 : ℝ) < (k : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hA0 : 0 ≤ A := le_trans (by positivity) hA2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set τ : ℝ := (m : ℝ) * lam / (k : ℝ); have hτ_pos : 0 < τ := by positivity
  have hcoef : (2 * (k : ℝ)⁻¹ * lam)⁻¹ = (k : ℝ) / (2 * lam) := by field_simp [hk.ne', hlam.ne']
  have hΦL : qExpWeight q (k : ℝ)⁻¹ A (Real.exp L) = (k : ℝ) / (2 * lam) * L ^ 2 + A * L := by
    rw [qExpWeight, Real.log_exp, max_eq_left (by linarith : (0 : ℝ) ≤ L), div_eq_mul_inv,
      hcoef, mul_comm (L ^ 2)]
  have hΦLτ : qExpWeight q (k : ℝ)⁻¹ A (Real.exp (L - τ)) =
      (k : ℝ) / (2 * lam) * (max (L - τ) 0) ^ 2 + A * max (L - τ) 0 := by
    rw [qExpWeight, Real.log_exp, div_eq_mul_inv, hcoef, mul_comm ((max (L - τ) 0) ^ 2)]
  rw [hΦL, hΦLτ]
  rcases le_or_gt τ L with hge | hlt
  · rw [max_eq_left (sub_nonneg.mpr hge)]
    rw [show B₀ * (m : ℝ) - (m : ℝ) ^ 2 * lam / (2 * (k : ℝ)) + (m : ℝ) * L +
        ((k : ℝ) / (2 * lam) * (L - τ) ^ 2 + A * (L - τ)) -
        ((k : ℝ) / (2 * lam) * L ^ 2 + A * L) = (B₀ - A * lam / (k : ℝ)) * (m : ℝ) by
      dsimp only [τ]; field_simp [hk.ne', hlam.ne']; ring]
    have hA_mul : 2 * (B₀ + Real.log 2 + K₀) ≤ A * lam / (k : ℝ) := by
      rw [le_div_iff₀ hk, ← div_le_iff₀ hlam]
      linarith [show 2 * (B₀ + Real.log 2 + K₀) * (k : ℝ) / lam =
        (2 * (k : ℝ) / lam) * (B₀ + Real.log 2 + K₀) by ring]
    nlinarith
  · rw [max_eq_right (sub_nonpos.mpr hlt.le), zero_pow two_ne_zero, mul_zero, mul_zero, add_zero]
    rw [show B₀ * (m : ℝ) - (m : ℝ) ^ 2 * lam / (2 * (k : ℝ)) + (m : ℝ) * L + 0 -
        ((k : ℝ) / (2 * lam) * L ^ 2 + A * L) =
        B₀ * (m : ℝ) - (k : ℝ) / (2 * lam) * (L - τ) ^ 2 - A * L by
      dsimp only [τ]; field_simp [hk.ne', hlam.ne']; ring]
    rcases le_or_gt (τ / 2) L with hhalf | hsmall
    · have hsq_nn : 0 ≤ (k : ℝ) / (2 * lam) * (L - τ) ^ 2 := by positivity
      have hAL := mul_le_mul_of_nonneg_left hhalf hA0
      have hA_mul : B₀ + Real.log 2 + K₀ ≤ (A / 2) * lam / (k : ℝ) := by
        have h2 : 2 * (k : ℝ) * (B₀ + Real.log 2 + K₀) ≤ A * lam := by
          have := mul_le_mul_of_nonneg_right hA1 hlam.le
          rwa [show (2 * (k : ℝ) / lam) * (B₀ + Real.log 2 + K₀) * lam =
            2 * (k : ℝ) * (B₀ + Real.log 2 + K₀) by field_simp [hlam.ne']] at this
        rw [le_div_iff₀ hk]; linarith
      have hAτ : (B₀ + Real.log 2 + K₀) * (m : ℝ) ≤ A * (τ / 2) := by
        rw [show A * (τ / 2) = ((A / 2) * lam / (k : ℝ)) * (m : ℝ) by dsimp only [τ]; ring]
        exact mul_le_mul_of_nonneg_right hA_mul (by positivity)
      nlinarith
    · have hsq : (τ / 2) ^ 2 ≤ (L - τ) ^ 2 := by
        rw [show (L - τ) ^ 2 = (τ - L) ^ 2 by ring]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hquad : (m : ℝ) ^ 2 * lam / (8 * (k : ℝ)) ≤ (k : ℝ) / (2 * lam) * (L - τ) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (k : ℝ) / (2 * lam))
        have h2 : (k : ℝ) / (2 * lam) * (τ / 2) ^ 2 = (m : ℝ) ^ 2 * lam / (8 * (k : ℝ)) := by
          dsimp only [τ]; field_simp [hk.ne', hlam.ne']; ring
        linarith
      have hcomp : (B₀ + Real.log 2) * (m : ℝ) - (m : ℝ) ^ 2 * lam / (8 * (k : ℝ)) ≤
          2 * (k : ℝ) * (B₀ + Real.log 2) ^ 2 / lam := by
        have hsq_c : 0 ≤ ((m : ℝ) * lam / (4 * (k : ℝ)) - (B₀ + Real.log 2)) ^ 2 *
            (2 * (k : ℝ) / lam) := by positivity
        have hexp : ((m : ℝ) * lam / (4 * (k : ℝ)) - (B₀ + Real.log 2)) ^ 2 *
            (2 * (k : ℝ) / lam) = 2 * (k : ℝ) * (B₀ + Real.log 2) ^ 2 / lam -
              ((B₀ + Real.log 2) * (m : ℝ) - (m : ℝ) ^ 2 * lam / (8 * (k : ℝ))) := by
          field_simp [hk.ne', hlam.ne']; ring
        linarith
      linarith [le_mul_of_one_le_right hA0 hL]

/-- Same-slope ($k = \ell$) sectorial analytic continuation and $q$-exponential growth of order
$k^{-1}$ along any non-singular direction $\theta$. -/
theorem exists_continuation_sameSlope
    {q : ℝ} (hq : 1 < q) (k : ℕ+)
    (L : ConvergentOp ℂ (realUnit hq))
    (hd : 1 ≤ L.natDegree) (h0 : L.coeff 0 = 1)
    (htop : PowerSeries.coeff (L.natDegree * (k : ℕ)) (L.coeff L.natDegree : ℂ⟦X⟧) ≠ 0)
    {θ ε r₀ M₀ : ℝ} (hε0 : 0 < ε)
    (hr₀ : 0 < r₀) (hM₀ : 0 ≤ M₀)
    (hθ : ∀ θ₀ ∈ pureSlopeSingularDirs hq k L, ¬ ∃ m : ℤ, θ = θ₀ + m * (2 * Real.pi))
    {G₀ H : ℂ → ℂ}
    (hG₀_diff : DifferentiableOn ℂ G₀ (dirOpenSector θ ε ∩ Metric.ball 0 r₀))
    (hG₀_bd : ∀ ξ ∈ dirOpenSector θ ε ∩ Metric.ball 0 r₀, ‖G₀ ξ‖ ≤ M₀)
    (hH : HasQExpGrowthOn q (k : ℝ)⁻¹ θ ε H)
    (heq : SatisfiesPureSlopeBorelEq hq k k L G₀ H (dirOpenSector θ ε ∩ Metric.ball 0 r₀)) :
    ∃ (ε' : ℝ) (G : ℂ → ℂ), 0 < ε' ∧ ε' ≤ ε ∧
      (∀ ξ : ℂ, ‖ξ‖ < r₀ → G ξ = G₀ ξ) ∧
      SatisfiesPureSlopeBorelEq hq k k L G H (dirOpenSector θ ε') ∧
      HasQExpGrowthOn q (k : ℝ)⁻¹ θ ε' G := by
  obtain ⟨ε₁, c₀, hε₁0, _, hc₀, hQlb⟩ :=
    exists_sector_lowerBound_pureSlopeCharPoly hq k L hd h0 htop hθ
  let ε' : ℝ := min ε ε₁; have hε'0 : 0 < ε' := lt_min hε0 hε₁0
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hH' : HasQExpGrowthOn q (k : ℝ)⁻¹ θ ε' H := hH.mono_angle hε'_le
  let P : ℂ → ℂ := fun ξ ↦ (pureSlopeCharPoly hq k L).eval ξ
  let J : Finset ℕ := Finset.range (L.natDegree + 1)
  let T : (ℂ → ℂ) → ℂ → ℂ :=
    fun F ξ ↦ ∑ j ∈ J, ∑' m : ℕ, pureSlopeBorelTerm hq k k L F j (m + 1) ξ
  have hJ_le : ∀ j ∈ J, j ≤ L.natDegree := fun j hj ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpos_shift : ∀ j ∈ J, ∀ m : ℕ, 1 ≤ j * ((k : ℕ) - (k : ℕ)) + (m + 1) :=
    fun _ _ _ ↦ by omega
  have hP_lb_full : ∀ ξ ∈ dirOpenSector θ ε', c₀ * (1 + ‖ξ‖ ^ (L.natDegree * (k : ℕ))) ≤ ‖P ξ‖ :=
    fun ξ hξ ↦ hQlb ξ (dirOpenSector_mono (min_le_right _ _) hξ)
  have hP_lb : ∀ ξ ∈ dirOpenSector θ ε', c₀ ≤ ‖P ξ‖ := fun ξ hξ ↦
    (le_mul_of_one_le_right hc₀.le (le_add_of_nonneg_right (by positivity))).trans (hP_lb_full ξ hξ)
  have hsum0 : ∀ (F : ℂ → ℂ) (ξ : ℂ),
      ∑ j ∈ J, pureSlopeBorelTerm hq k k L F j 0 ξ = P ξ * F ξ := fun F ξ ↦ by
    dsimp only [P, J]
    rw [pureSlopeCharPoly_def, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [pureSlopeBorelTerm_def, Polynomial.coe_evalRingHom, Polynomial.eval_monomial]; simp
  have hG₀_sub : stepSet q k θ ε' r₀ 0 ⊆ dirOpenSector θ ε ∩ Metric.ball 0 r₀ := fun ξ hξ ↦ by
    rw [stepSet, stepRadius_zero] at hξ; exact ⟨dirOpenSector_mono hε'_le hξ.1, hξ.2⟩
  obtain ⟨CL, AL, hCL1, hAL1, hLbd⟩ := exists_uniform_coeff_bound hq L
  have hsumm_of_bd : ∀ (εl : ℝ) (F : ℂ → ℂ) (R M : ℝ) (ξ : ℂ), 0 < R → 0 ≤ M → ‖ξ‖ < R →
      (∀ w ∈ dirOpenSector θ εl ∩ Metric.ball 0 R, ‖F w‖ ≤ M) → ξ ∈ dirOpenSector θ εl →
      ∀ j ∈ J, Summable fun m : ℕ ↦ pureSlopeBorelTerm hq k k L F j m ξ :=
    fun εl F R M ξ hR hM hξR hFbd hξs j hj ↦ by
    have hdom : Summable fun m : ℕ ↦
        CL * M * (AL * R) ^ (j * (k : ℕ) + m) * qQuad q k (j * (k : ℕ) + m) := by
      have hbase := (summable_pow_mul_qQuad hq k (B := AL * R) (by positivity)).mul_left (CL * M)
      simpa only [Function.comp_def, mul_assoc] using
        hbase.comp_injective (fun m₁ m₂ (h : j * (k : ℕ) + m₁ = j * (k : ℕ) + m₂) ↦ by omega)
    refine Summable.of_norm_bounded hdom fun m ↦ ?_
    rw [pureSlopeBorelTerm_eq hq k k le_rfl, norm_mul, norm_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (qQuad_pos hq k _).le]
    have h1 := hLbd j (hJ_le j hj) (j * (k : ℕ) + m)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hξR.le (j * (k : ℕ) + m)
    have h3 : ‖F ((qShift q k k j m : ℂ) * ξ)‖ ≤ M := hFbd _
      ⟨mul_mem_dirOpenSector (qShift_pos hq k k j m) hξs, by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (qShift_pos hq k k j m).le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (qShift_le_one hq k k j m)).trans_lt hξR⟩
    have hq_nn := (qQuad_pos hq k (j * (k : ℕ) + m)).le
    exact (by gcongr : ‖PowerSeries.coeff (j * (k : ℕ) + m) (L.coeff j : ℂ⟦X⟧)‖ *
      qQuad q k (j * (k : ℕ) + m) * ‖ξ‖ ^ (j * (k : ℕ) + m) *
      ‖F ((qShift q k k j m : ℂ) * ξ)‖ ≤ (CL * AL ^ (j * (k : ℕ) + m)) *
        qQuad q k (j * (k : ℕ) + m) * R ^ (j * (k : ℕ) + m) * M).trans_eq (by rw [mul_pow]; ring)
  have hG₀_eq : ∀ ξ ∈ stepSet q k θ ε' r₀ 0, P ξ * G₀ ξ + T G₀ ξ = H ξ := fun ξ hξ ↦ by
    have hξ0 := hG₀_sub hξ
    have hξ_lt : ‖ξ‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hξ0.2
    rw [← (satisfiesPureSlopeBorelEq_def hq k k L G₀ H _).mp heq ξ hξ0, ← hsum0 G₀ ξ]
    dsimp only [T]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦
      (hsumm_of_bd ε G₀ r₀ M₀ ξ hr₀ hM₀ hξ_lt hG₀_bd hξ0.1 j hj).tsum_eq_zero_add.symm
  obtain ⟨G, hG_local, hG_diff, hG_bdd, hG_eq⟩ := exists_step_continuation hq k hr₀ hM₀ hc₀
    (P := P) (H := H) (G₀ := G₀) (T := T) (Polynomial.differentiable _).differentiableOn hP_lb
    hH'.1 (fun N ↦ hasQExpGrowthOn_bddOn_stepSet hq (by positivity) k hH' N)
    (hG₀_diff.mono hG₀_sub) (fun ξ hξ ↦ hG₀_bd ξ (hG₀_sub hξ)) hG₀_eq
    (fun N F₁ F₂ hF ξ hξ ↦ Finset.sum_congr rfl fun j hj ↦ tsum_congr fun m ↦ by
      rw [pureSlopeBorelTerm_eq hq k k le_rfl, pureSlopeBorelTerm_eq hq k k le_rfl,
        hF (qShift_mul_mem_stepSet hq k k hr₀ (hpos_shift j hj m) hξ)])
    (fun N F M hM hFd hFb ↦
      pureSlopeRem_step hq k k le_rfl L hr₀ J hJ_le 1 hpos_shift N F M hM hFd hFb)
  have hG_borel : SatisfiesPureSlopeBorelEq hq k k L G H (dirOpenSector θ ε') := by
    rw [satisfiesPureSlopeBorelEq_def]; intro ξ hξ
    obtain ⟨N, hN⟩ := exists_lt_stepRadius hq k hr₀ ‖ξ‖; obtain ⟨MN, hMN0, hMNbd⟩ := hG_bdd N
    rw [← hG_eq ξ hξ, ← hsum0 G ξ]; dsimp only [T]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦
      (hsumm_of_bd ε' G (stepRadius q k r₀ N) MN ξ (stepRadius_pos hq k hr₀ N) hMN0 hN
        hMNbd hξ j hj).tsum_eq_zero_add
  obtain ⟨_, CH, hCH, AH, hAH, hHbd⟩ := hH'
  obtain ⟨N₀, hN₀⟩ := exists_lt_stepRadius hq k hr₀ (Real.exp 1)
  obtain ⟨Mbase, _, hMbase⟩ := hG_bdd N₀
  set lam : ℝ := Real.log q; have hlam : 0 < lam := Real.log_pos hq
  let d : ℕ := L.natDegree
  let Ccoeff : ℝ := c₀⁻¹ * ((d + 1 : ℕ) : ℝ) * CL * AL ^ (d * (k : ℕ))
  let B₀ : ℝ := Real.log AL + lam / (2 * (k : ℝ)); let K₀ : ℝ := Real.log (2 * Ccoeff + 1)
  have hCcoeff_pos : 0 < Ccoeff := by positivity
  have hB₀_pos : 0 < B₀ := add_pos_of_nonneg_of_pos (Real.log_nonneg hAL1) (by positivity)
  have hK₀_pos : 0 < K₀ := Real.log_pos (by linarith)
  let A : ℝ := max AH (max ((2 * (k : ℝ) / lam) * (B₀ + Real.log 2 + K₀))
    (2 * (k : ℝ) * (B₀ + Real.log 2) ^ 2 / lam + K₀))
  let C : ℝ := max (max Mbase 1) (2 * c₀⁻¹ * CH)
  have hA1 : (2 * (k : ℝ) / lam) * (B₀ + Real.log 2 + K₀) ≤ A :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hA2 : 2 * (k : ℝ) * (B₀ + Real.log 2) ^ 2 / lam + K₀ ≤ A :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨ε', G, hε'0, hε'_le, hG_local, hG_borel,
    hasQExpGrowthOn_of_step_contraction (A := A) hq k (by positivity) hr₀ hc₀ hC_pos
      (hAH.trans (le_max_left _ _)) hCH (le_max_left _ _)
      (by linarith [le_max_right (max Mbase 1) (2 * c₀⁻¹ * CH)]) hG_diff hP_lb hG_eq hHbd hN₀
      (fun ξ hξ ↦ (hMbase ξ hξ).trans ((le_max_left _ _).trans (le_max_left _ _))) ?_⟩
  intro N ξ hξ hξ_ge_e ih
  have hξ_pos : 0 < ‖ξ‖ := (Real.exp_pos 1).trans_le hξ_ge_e
  have hLr1 : 1 ≤ Real.log ‖ξ‖ := by
    have := Real.log_le_log (Real.exp_pos 1) hξ_ge_e; rwa [Real.log_exp] at this
  have hinv_pow : ‖(P ξ)⁻¹‖ ≤ c₀⁻¹ * (‖ξ‖ ^ (d * (k : ℕ)))⁻¹ := by
    rw [norm_inv, ← mul_inv]
    exact inv_anti₀ (by positivity)
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc₀.le).trans
        (hP_lb_full ξ hξ.1))
  have hper_j : ∀ j ∈ J,
      ‖(P ξ)⁻¹‖ * ‖∑' m : ℕ, pureSlopeBorelTerm hq k k L G j (m + 1) ξ‖ ≤
        c₀⁻¹ * CL * AL ^ (d * (k : ℕ)) * C * Real.exp (qExpWeight q (k : ℝ)⁻¹ A ‖ξ‖) *
          Real.exp (-K₀) := fun j hj ↦ by
    have hjd : j ≤ d := hJ_le j hj; rw [← norm_mul, ← tsum_mul_left]
    refine norm_tsum_le_of_geom_half_succ fun m ↦ ?_
    set s : ℕ := j * (k : ℕ) + (m + 1)
    have hGm := ih _ (qShift_mul_mem_stepSet hq k k hr₀ (hpos_shift j hj m) hξ)
    rw [norm_qShift_mul hq k k j (m + 1) hξ_pos] at hGm
    simp only [Nat.sub_self, mul_zero, zero_add] at hGm
    have hξ_pow : (‖ξ‖ ^ (d * (k : ℕ)))⁻¹ * ‖ξ‖ ^ s ≤ ‖ξ‖ ^ (m + 1) := by
      have h1 : ‖ξ‖ ^ s ≤ ‖ξ‖ ^ (d * (k : ℕ)) * ‖ξ‖ ^ (m + 1) := by
        rw [← pow_add]; exact pow_le_pow_right₀ ((Real.one_le_exp zero_le_one).trans hξ_ge_e)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ hjd) _)
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hξ_pos _).ne', one_mul])
    have hq_le : qQuad q k s ≤ qQuad q k (m + 1) :=
      Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mul_le_mul (Nat.le_add_left _ _)
          (Nat.sub_le_sub_right (Nat.le_add_left _ _) 1))) (by positivity)))
    have hAL_le : AL ^ s ≤ AL ^ (d * (k : ℕ)) * AL ^ (m + 1) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hAL1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hjd) _)
    have hexp_le := sameSlope_quad_exp_le hq k hB₀_pos hK₀_pos hLr1 (Nat.succ_pos m) hA1 hA2
    have hcore := core_exp_rewrite (δ := (k : ℝ)⁻¹) (A := A) hq k hAL1 hξ_pos (m + 1)
      (τ := ((m + 1 : ℕ) : ℝ) * lam / (k : ℝ))
    have h1 := hLbd j hjd s
    have hqs_nn := (qQuad_pos hq k s).le; have hqm_nn := (qQuad_pos hq k (m + 1)).le
    rw [norm_mul, pureSlopeBorelTerm_eq hq k k le_rfl, norm_mul, norm_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hqs_nn]
    calc ‖(P ξ)⁻¹‖ * (‖PowerSeries.coeff s (L.coeff j : ℂ⟦X⟧)‖ * qQuad q k s *
          ‖ξ‖ ^ s * ‖G ((qShift q k k j (m + 1) : ℂ) * ξ)‖)
        ≤ (c₀⁻¹ * (‖ξ‖ ^ (d * (k : ℕ)))⁻¹) * ((CL * AL ^ s) * qQuad q k (m + 1) * ‖ξ‖ ^ s *
            (C * Real.exp (qExpWeight q (k : ℝ)⁻¹ A
              (Real.exp (Real.log ‖ξ‖ - ((m + 1 : ℕ) : ℝ) * lam / (k : ℝ)))))) := by gcongr
      _ = c₀⁻¹ * CL * C * (AL ^ s * qQuad q k (m + 1) * ((‖ξ‖ ^ (d * (k : ℕ)))⁻¹ * ‖ξ‖ ^ s) *
            Real.exp (qExpWeight q (k : ℝ)⁻¹ A
              (Real.exp (Real.log ‖ξ‖ - ((m + 1 : ℕ) : ℝ) * lam / (k : ℝ))))) := by ring
      _ ≤ c₀⁻¹ * CL * C * ((AL ^ (d * (k : ℕ)) * AL ^ (m + 1)) * qQuad q k (m + 1) *
            ‖ξ‖ ^ (m + 1) * Real.exp (qExpWeight q (k : ℝ)⁻¹ A
              (Real.exp (Real.log ‖ξ‖ - ((m + 1 : ℕ) : ℝ) * lam / (k : ℝ))))) := by gcongr
      _ = c₀⁻¹ * CL * AL ^ (d * (k : ℕ)) * C *
            (AL ^ (m + 1) * qQuad q k (m + 1) * ‖ξ‖ ^ (m + 1) *
              Real.exp (qExpWeight q (k : ℝ)⁻¹ A
                (Real.exp (Real.log ‖ξ‖ - ((m + 1 : ℕ) : ℝ) * lam / (k : ℝ))))) := by ring
      _ ≤ c₀⁻¹ * CL * AL ^ (d * (k : ℕ)) * C *
            (Real.exp (qExpWeight q (k : ℝ)⁻¹ A ‖ξ‖) *
              (Real.exp (-K₀) * (1 / 2 : ℝ) ^ (m + 1))) := by
          rw [hcore, ← exp_neg_sub_mul_log_two K₀ (m + 1)]; gcongr
      _ = (c₀⁻¹ * CL * AL ^ (d * (k : ℕ)) * C * Real.exp (qExpWeight q (k : ℝ)⁻¹ A ‖ξ‖) *
            Real.exp (-K₀)) * (1 / 2 : ℝ) ^ (m + 1) := by ring
  have hCexp : Ccoeff * Real.exp (-K₀) ≤ 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by linarith : (0 : ℝ) < 2 * Ccoeff + 1),
      ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
  calc ‖(P ξ)⁻¹‖ * ‖T G ξ‖
      ≤ ∑ j ∈ J, ‖(P ξ)⁻¹‖ * ‖∑' m : ℕ, pureSlopeBorelTerm hq k k L G j (m + 1) ξ‖ :=
        (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans_eq
          (Finset.mul_sum _ _ _)
    _ ≤ ∑ _j ∈ J, (c₀⁻¹ * CL * AL ^ (d * (k : ℕ)) * C *
          Real.exp (qExpWeight q (k : ℝ)⁻¹ A ‖ξ‖) * Real.exp (-K₀)) := Finset.sum_le_sum hper_j
    _ = (Ccoeff * Real.exp (-K₀)) * (C * Real.exp (qExpWeight q (k : ℝ)⁻¹ A ‖ξ‖)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [Ccoeff]; ring
    _ ≤ (1 / 2) * C * Real.exp (qExpWeight q (k : ℝ)⁻¹ A ‖ξ‖) :=
        (mul_le_mul_of_nonneg_right hCexp (by positivity)).trans_eq (by ring)

private lemma higherSlope_quad_exp_le_of_ge {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) (hkl : k < ℓ)
    {δ B₀ K₀ A L : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ (k : ℝ)⁻¹ - (ℓ : ℝ)⁻¹)
    (hB₀ : 0 < B₀) (hK₀ : 0 < K₀) (hL : 1 ≤ L) {j m : ℕ} (hj : 1 ≤ j)
    (hA1 : ((k : ℝ) / Real.log q) * ((ℓ : ℝ) * B₀ + Real.log 2 + K₀) ≤ A)
    (hge : ((j * ((ℓ : ℕ) - (k : ℕ)) + m : ℕ) : ℝ) * Real.log q / (k : ℝ) ≤ L) :
    let s : ℝ := ((j * (ℓ : ℕ) + m : ℕ) : ℝ)
    let u : ℝ := ((j * ((ℓ : ℕ) - (k : ℕ)) + m : ℕ) : ℝ)
    B₀ * s - s ^ 2 * Real.log q / (2 * (k : ℝ)) + s * L +
      qExpWeight q δ A (Real.exp (L - u * Real.log q / (k : ℝ))) -
      qExpWeight q δ A (Real.exp L) ≤ -K₀ - (m : ℝ) * Real.log 2 := by
  intro s u; set lam : ℝ := Real.log q; have hlam : 0 < lam := Real.log_pos hq
  have hk : (0 : ℝ) < (k : ℝ) := by positivity
  have hℓ : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; set τ : ℝ := u * lam / (k : ℝ)
  have hu_ge : (m : ℝ) + 1 ≤ u := by
    have h1 := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hj) (Nat.sub_pos_of_lt hkl)
    have h2 : m + 1 ≤ j * ((ℓ : ℕ) - (k : ℕ)) + m := by
      rw [Nat.add_comm]; exact Nat.add_le_add_right (Nat.succ_le_of_lt h1) m
    dsimp only [u]; exact_mod_cast h2
  have hs_le_ℓu : s ≤ (ℓ : ℝ) * u := by
    have h3 : j * (ℓ : ℕ) + m ≤ (ℓ : ℕ) * (j * ((ℓ : ℕ) - (k : ℕ)) + m) := by
      rw [mul_add, show (ℓ : ℕ) * (j * ((ℓ : ℕ) - (k : ℕ))) =
        j * (ℓ : ℕ) * ((ℓ : ℕ) - (k : ℕ)) by ring]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hkl))
        (Nat.le_mul_of_pos_left m ℓ.pos)
    dsimp only [s, u]; exact_mod_cast h3
  have hkδ_le1 : (k : ℝ) * δ ≤ 1 := by
    have h1 : δ ≤ (k : ℝ)⁻¹ := le_trans hδle (by linarith [inv_pos.mpr hℓ])
    have := mul_le_mul_of_nonneg_left h1 hk.le; rwa [mul_inv_cancel₀ hk.ne'] at this
  have hkℓδ : (k : ℝ) * (ℓ : ℝ) * δ ≤ (ℓ : ℝ) - (k : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hδle (by positivity : (0 : ℝ) ≤ (k : ℝ) * (ℓ : ℝ))
    have h2 : (k : ℝ) * (ℓ : ℝ) * ((k : ℝ)⁻¹ - (ℓ : ℝ)⁻¹) = (ℓ : ℝ) - (k : ℝ) := by
      field_simp [hk.ne', hℓ.ne']
    linarith
  have hs_le_u : s ≤ u / ((k : ℝ) * δ) := by
    rw [le_div_iff₀ (by positivity)]
    have hs_eq : s = (j : ℝ) * (ℓ : ℝ) + (m : ℝ) := by dsimp only [s]; push_cast; rfl
    have hsub_nat : (((ℓ : ℕ) - (k : ℕ) : ℕ) : ℝ) = (ℓ : ℝ) - (k : ℝ) := Nat.cast_sub hkl.le
    have hu_eq : u = (j : ℝ) * ((ℓ : ℝ) - (k : ℝ)) + (m : ℝ) := by
      dsimp only [u]; push_cast; rw [hsub_nat]
    rw [hs_eq, hu_eq]
    linarith [mul_le_mul_of_nonneg_left hkℓδ (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_left hkδ_le1 (Nat.cast_nonneg (α := ℝ) m)]
  have hL_term : s * L + ((L - τ) ^ 2 - L ^ 2) / (2 * δ * lam) ≤ s * τ - τ ^ 2 / (2 * δ * lam) := by
    have h1 : s * L + ((L - τ) ^ 2 - L ^ 2) / (2 * δ * lam) =
        (s - u / ((k : ℝ) * δ)) * L + τ ^ 2 / (2 * δ * lam) := by
      dsimp only [τ]; field_simp [hk.ne', hδ0.ne', hlam.ne']; ring
    have h2 : (s - u / ((k : ℝ) * δ)) * τ + τ ^ 2 / (2 * δ * lam) =
        s * τ - τ ^ 2 / (2 * δ * lam) := by
      dsimp only [τ]; field_simp [hk.ne', hδ0.ne', hlam.ne']; ring
    rw [h1, ← h2]; linarith [mul_le_mul_of_nonpos_left hge (sub_nonpos.mpr hs_le_u)]
  have hquad_np : -(s ^ 2 * lam / (2 * (k : ℝ))) + (s * τ - τ ^ 2 / (2 * δ * lam)) ≤ 0 := by
    have hu2 : u ^ 2 ≤ u ^ 2 / ((k : ℝ) * δ) := by
      rw [le_div_iff₀ (by positivity)]; exact mul_le_of_le_one_right (sq_nonneg u) hkδ_le1
    rw [show -(s ^ 2 * lam / (2 * (k : ℝ))) + (s * τ - τ ^ 2 / (2 * δ * lam)) =
        lam / (2 * (k : ℝ)) * (-(s - u) ^ 2 - (u ^ 2 / ((k : ℝ) * δ) - u ^ 2)) by
      dsimp only [τ]; field_simp [hk.ne', hδ0.ne', hlam.ne']; ring]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [sq_nonneg (s - u)])
  have hA_mul : (ℓ : ℝ) * B₀ + Real.log 2 + K₀ ≤ A * lam / (k : ℝ) := by
    rw [le_div_iff₀ hk, ← div_le_iff₀ hlam]
    linarith [show ((ℓ : ℝ) * B₀ + Real.log 2 + K₀) * (k : ℝ) / lam =
      ((k : ℝ) / lam) * ((ℓ : ℝ) * B₀ + Real.log 2 + K₀) by ring]
  have hlin_bound : B₀ * s - A * τ ≤ -K₀ - (m : ℝ) * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_left hs_le_ℓu hB₀.le
    have h2 : A * τ = (A * lam / (k : ℝ)) * u := by dsimp only [τ]; ring
    have hu0 : 0 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h3 := mul_le_mul_of_nonneg_right (show (ℓ : ℝ) * B₀ - A * lam / (k : ℝ) ≤
      -(Real.log 2 + K₀) by linarith) hu0
    have h4 := mul_le_mul_of_nonneg_left hu_ge (by positivity : 0 ≤ Real.log 2 + K₀)
    have h5 : 0 ≤ K₀ * (m : ℝ) := mul_nonneg hK₀.le (Nat.cast_nonneg m)
    rw [h2]; linarith
  rw [qExpWeight, qExpWeight, Real.log_exp, Real.log_exp,
    max_eq_left (by linarith : (0 : ℝ) ≤ L), max_eq_left (sub_nonneg.mpr hge)]
  have hsplit : B₀ * s - s ^ 2 * lam / (2 * (k : ℝ)) + s * L +
      ((L - τ) ^ 2 / (2 * δ * lam) + A * (L - τ)) - (L ^ 2 / (2 * δ * lam) + A * L) =
      (B₀ * s - A * τ) + (-(s ^ 2 * lam / (2 * (k : ℝ))) +
        (s * L + ((L - τ) ^ 2 - L ^ 2) / (2 * δ * lam))) := by ring
  linarith

private lemma higherSlope_quad_exp_le_of_lt {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+)
    {δ B₀ K₀ A L : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ (k : ℝ)⁻¹ - (ℓ : ℝ)⁻¹) (hL : 1 ≤ L) (j m : ℕ)
    (hA2 : (ℓ : ℝ) * (B₀ + Real.log 2) ^ 2 / (2 * Real.log q) + K₀ ≤ A) (hK₀ : 0 < K₀)
    (hlt : L < ((j * ((ℓ : ℕ) - (k : ℕ)) + m : ℕ) : ℝ) * Real.log q / (k : ℝ)) :
    let s : ℝ := ((j * (ℓ : ℕ) + m : ℕ) : ℝ)
    let u : ℝ := ((j * ((ℓ : ℕ) - (k : ℕ)) + m : ℕ) : ℝ)
    B₀ * s - s ^ 2 * Real.log q / (2 * (k : ℝ)) + s * L +
      qExpWeight q δ A (Real.exp (L - u * Real.log q / (k : ℝ))) -
      qExpWeight q δ A (Real.exp L) ≤ -K₀ - (m : ℝ) * Real.log 2 := by
  intro s u; have hlam : 0 < Real.log q := Real.log_pos hq
  have hk : (0 : ℝ) < (k : ℝ) := by positivity
  have hℓ : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hA0 : 0 ≤ A := le_trans (by positivity) hA2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm_le_s : (m : ℝ) ≤ s := by
    dsimp only [s]; exact_mod_cast (Nat.le_add_left m (j * (ℓ : ℕ)))
  rw [qExpWeight, qExpWeight, Real.log_exp, Real.log_exp,
    max_eq_left (by linarith : (0 : ℝ) ≤ L), max_eq_right (sub_nonpos.mpr hlt.le),
    zero_pow two_ne_zero, zero_div, mul_zero, add_zero]
  have hcs_L : s * L - L ^ 2 / (2 * δ * Real.log q) ≤ δ * Real.log q / 2 * s ^ 2 := by
    have hsq : 0 ≤ (L - δ * Real.log q * s) ^ 2 / (2 * δ * Real.log q) := by positivity
    have hexp : (L - δ * Real.log q * s) ^ 2 / (2 * δ * Real.log q) =
        δ * Real.log q / 2 * s ^ 2 - (s * L - L ^ 2 / (2 * δ * Real.log q)) := by
      field_simp [hδ0.ne', hlam.ne']; ring
    linarith
  have hquad_s : -(s ^ 2 * Real.log q / (2 * (k : ℝ))) + δ * Real.log q / 2 * s ^ 2 ≤
      -(s ^ 2 * Real.log q / (2 * (ℓ : ℝ))) := by
    have h1 : -(s ^ 2 * Real.log q / (2 * (k : ℝ))) + δ * Real.log q / 2 * s ^ 2 =
        -(s ^ 2 * Real.log q / 2) * ((k : ℝ)⁻¹ - δ) := by field_simp [hk.ne']; ring
    have h2 : -(s ^ 2 * Real.log q / (2 * (ℓ : ℝ))) = -(s ^ 2 * Real.log q / 2) * (ℓ : ℝ)⁻¹ := by
      field_simp [hℓ.ne']
    rw [h1, h2]
    linarith [mul_le_mul_of_nonneg_left (show (ℓ : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ - δ by linarith)
      (by positivity : (0 : ℝ) ≤ s ^ 2 * Real.log q / 2)]
  have hcs_s : B₀ * s + s * Real.log 2 - s ^ 2 * Real.log q / (2 * (ℓ : ℝ)) ≤
      (ℓ : ℝ) * (B₀ + Real.log 2) ^ 2 / (2 * Real.log q) := by
    have hsq : 0 ≤ (s * Real.log q / (ℓ : ℝ) - (B₀ + Real.log 2)) ^ 2 *
        ((ℓ : ℝ) / (2 * Real.log q)) := by positivity
    have hexp : (s * Real.log q / (ℓ : ℝ) - (B₀ + Real.log 2)) ^ 2 *
        ((ℓ : ℝ) / (2 * Real.log q)) = (ℓ : ℝ) * (B₀ + Real.log 2) ^ 2 / (2 * Real.log q) -
          (B₀ * s + s * Real.log 2 - s ^ 2 * Real.log q / (2 * (ℓ : ℝ))) := by
      field_simp [hℓ.ne', hlam.ne']; ring
    linarith
  linarith [le_mul_of_one_le_right hA0 hL, mul_le_mul_of_nonneg_right hm_le_s hlog2.le]

/-- Higher-slope ($k < \ell$) pushdown analytic continuation and $q$-exponential growth of order
$\delta \in (0, k^{-1} - \ell^{-1}]$ on the entire sector $S(\theta, \varepsilon)$ without angle
shrinking. -/
theorem exists_continuation_higherSlope
    {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) (hkl : k < ℓ)
    (L : ConvergentOp ℂ (realUnit hq))
    (h0 : L.coeff 0 = 1)
    {δ θ ε r₀ M₀ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ (k : ℝ)⁻¹ - (ℓ : ℝ)⁻¹)
    (hr₀ : 0 < r₀) (hM₀ : 0 ≤ M₀)
    {G₀ H : ℂ → ℂ}
    (hG₀_diff : DifferentiableOn ℂ G₀ (dirOpenSector θ ε ∩ Metric.ball 0 r₀))
    (hG₀_bd : ∀ ξ ∈ dirOpenSector θ ε ∩ Metric.ball 0 r₀, ‖G₀ ξ‖ ≤ M₀)
    (hH : HasQExpGrowthOn q δ θ ε H)
    (heq : SatisfiesPureSlopeBorelEq hq k ℓ L G₀ H (dirOpenSector θ ε ∩ Metric.ball 0 r₀)) :
    ∃ G : ℂ → ℂ,
      (∀ ξ : ℂ, ‖ξ‖ < r₀ → G ξ = G₀ ξ) ∧
      SatisfiesPureSlopeBorelEq hq k ℓ L G H (dirOpenSector θ ε) ∧
      HasQExpGrowthOn q δ θ ε G := by
  let P : ℂ → ℂ := fun _ ↦ 1; let J : Finset ℕ := Finset.Ico 1 (L.natDegree + 1)
  let T : (ℂ → ℂ) → ℂ → ℂ := fun F ξ ↦ ∑ j ∈ J, ∑' m : ℕ, pureSlopeBorelTerm hq k ℓ L F j m ξ
  have hJ_le : ∀ j ∈ J, j ≤ L.natDegree := fun j hj ↦ Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
  have hpos_m : ∀ j ∈ J, ∀ m : ℕ, 1 ≤ j * ((ℓ : ℕ) - (k : ℕ)) + m := fun j hj _ ↦
    le_trans (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Ico.mp hj).1)
      (Nat.sub_pos_of_lt hkl)) (Nat.le_add_right _ _)
  have hj0_tsum : ∀ (F : ℂ → ℂ) (ξ : ℂ),
      (∑' m : ℕ, pureSlopeBorelTerm hq k ℓ L F 0 m ξ) = F ξ := fun F ξ ↦ by
    rw [tsum_eq_single 0]
    · rw [pureSlopeBorelTerm_def]; simp [h0]
    · intro m hm; rw [pureSlopeBorelTerm_def]; simp [h0, PowerSeries.coeff_one, hm]
  have hsplit_eq : ∀ (F : ℂ → ℂ) (ξ : ℂ),
      (∑ j ∈ Finset.range (L.natDegree + 1), ∑' m : ℕ, pureSlopeBorelTerm hq k ℓ L F j m ξ) =
        P ξ * F ξ + T F ξ := fun F ξ ↦ by
    have hrange : Finset.range (L.natDegree + 1) = insert 0 J := by
      ext x; simp only [J, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp [J]), hj0_tsum]; simp [P, T]
  have hstep0 : stepSet q k θ ε r₀ 0 = dirOpenSector θ ε ∩ Metric.ball 0 r₀ := by
    simp [stepSet, stepRadius_zero]
  obtain ⟨G, hG_local, hG_diff, hG_bdd, hG_eq⟩ := exists_step_continuation hq k hr₀ hM₀ zero_lt_one
    (P := P) (H := H) (G₀ := G₀) (T := T) (differentiableOn_const 1) (fun _ _ ↦ by simp [P])
    hH.1 (fun N ↦ hasQExpGrowthOn_bddOn_stepSet hq hδ0 k hH N)
    (hstep0 ▸ hG₀_diff) (fun ξ hξ ↦ hG₀_bd ξ (hstep0 ▸ hξ))
    (fun ξ hξ ↦ by
      rw [← hsplit_eq G₀ ξ]
      exact (satisfiesPureSlopeBorelEq_def hq k ℓ L G₀ H _).mp heq ξ (hstep0 ▸ hξ))
    (fun N F₁ F₂ hF ξ hξ ↦ Finset.sum_congr rfl fun j hj ↦ tsum_congr fun m ↦ by
      rw [pureSlopeBorelTerm_eq hq k ℓ hkl.le, pureSlopeBorelTerm_eq hq k ℓ hkl.le,
        hF (qShift_mul_mem_stepSet hq k ℓ hr₀ (hpos_m j hj m) hξ)])
    (fun N F M hM hFd hFb ↦ by
      simpa only [add_zero] using pureSlopeRem_step hq k ℓ hkl.le L hr₀ J hJ_le 0
        (fun j hj m ↦ hpos_m j hj (m + 0)) N F M hM hFd hFb)
  have hG_borel : SatisfiesPureSlopeBorelEq hq k ℓ L G H (dirOpenSector θ ε) := by
    rw [satisfiesPureSlopeBorelEq_def]; intro ξ hξ; rw [hsplit_eq G ξ]; exact hG_eq ξ hξ
  obtain ⟨CL, AL, hCL1, hAL1, hLbd⟩ := exists_uniform_coeff_bound hq L
  obtain ⟨_, CH, hCH, AH, hAH, hHbd⟩ := hH
  obtain ⟨N₀, hN₀⟩ := exists_lt_stepRadius hq k hr₀ (Real.exp 1)
  obtain ⟨Mbase, _, hMbase⟩ := hG_bdd N₀
  set lam : ℝ := Real.log q; have hlam : 0 < lam := Real.log_pos hq
  let d : ℕ := L.natDegree; let B₀ : ℝ := Real.log AL + lam / (2 * (k : ℝ))
  let K₀ : ℝ := Real.log (4 * ((d + 1 : ℕ) : ℝ) * CL + 1)
  have hB₀_pos : 0 < B₀ := add_pos_of_nonneg_of_pos (Real.log_nonneg hAL1) (by positivity)
  have hK₀_pos : 0 < K₀ :=
    Real.log_pos (by linarith [show (0 : ℝ) < 4 * ((d + 1 : ℕ) : ℝ) * CL by positivity])
  let A : ℝ := max AH (max (((k : ℝ) / lam) * ((ℓ : ℝ) * B₀ + Real.log 2 + K₀))
    ((ℓ : ℝ) * (B₀ + Real.log 2) ^ 2 / (2 * lam) + K₀))
  let C : ℝ := max (max Mbase 1) (2 * CH)
  have hA1 : ((k : ℝ) / lam) * ((ℓ : ℝ) * B₀ + Real.log 2 + K₀) ≤ A :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hA2 : (ℓ : ℝ) * (B₀ + Real.log 2) ^ 2 / (2 * lam) + K₀ ≤ A :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨G, hG_local, hG_borel,
    hasQExpGrowthOn_of_step_contraction (A := A) hq k hδ0 hr₀ zero_lt_one hC_pos
      (hAH.trans (le_max_left _ _)) hCH (le_max_left _ _)
      (by rw [inv_one, one_mul]; linarith [le_max_right (max Mbase 1) (2 * CH)])
      hG_diff (fun _ _ ↦ by simp [P]) hG_eq hHbd hN₀
      (fun ξ hξ ↦ (hMbase ξ hξ).trans ((le_max_left _ _).trans (le_max_left _ _))) ?_⟩
  intro N ξ hξ hξ_ge_e ih; simp only [P, inv_one, norm_one, one_mul]
  have hξ_pos : 0 < ‖ξ‖ := (Real.exp_pos 1).trans_le hξ_ge_e
  have hLr1 : 1 ≤ Real.log ‖ξ‖ := by
    have := Real.log_le_log (Real.exp_pos 1) hξ_ge_e; rwa [Real.log_exp] at this
  have hper_j : ∀ j ∈ J,
      ‖∑' m : ℕ, pureSlopeBorelTerm hq k ℓ L G j m ξ‖ ≤
        2 * CL * C * Real.exp (qExpWeight q δ A ‖ξ‖) * Real.exp (-K₀) := fun j hj ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1; have hjd : j ≤ d := hJ_le j hj
    rw [show 2 * CL * C * Real.exp (qExpWeight q δ A ‖ξ‖) * Real.exp (-K₀) =
      2 * (CL * C * Real.exp (qExpWeight q δ A ‖ξ‖) * Real.exp (-K₀)) by ring]
    refine norm_tsum_le_two_mul_of_geom_half fun m ↦ ?_
    set s : ℕ := j * (ℓ : ℕ) + m; set u : ℕ := j * ((ℓ : ℕ) - (k : ℕ)) + m
    have hGm := ih _ (qShift_mul_mem_stepSet hq k ℓ hr₀ (hpos_m j hj m) hξ)
    rw [norm_qShift_mul hq k ℓ j m hξ_pos] at hGm
    have hexp_le : B₀ * (s : ℝ) - (s : ℝ) ^ 2 * lam / (2 * (k : ℝ)) + (s : ℝ) * Real.log ‖ξ‖ +
        qExpWeight q δ A (Real.exp (Real.log ‖ξ‖ - (u : ℝ) * lam / (k : ℝ))) -
        qExpWeight q δ A (Real.exp (Real.log ‖ξ‖)) ≤ -K₀ - (m : ℝ) * Real.log 2 := by
      rcases le_or_gt ((u : ℝ) * lam / (k : ℝ)) (Real.log ‖ξ‖) with hge | hlt
      · exact higherSlope_quad_exp_le_of_ge hq k ℓ hkl hδ0 hδle hB₀_pos hK₀_pos hLr1 hj1 hA1 hge
      · exact higherSlope_quad_exp_le_of_lt hq k ℓ hδ0 hδle hLr1 j m hA2 hK₀_pos hlt
    have hcore := core_exp_rewrite (δ := δ) (A := A) hq k hAL1 hξ_pos s
      (τ := (u : ℝ) * lam / (k : ℝ))
    have h1 := hLbd j hjd s; have hqs_nn := (qQuad_pos hq k s).le
    rw [pureSlopeBorelTerm_eq hq k ℓ hkl.le, norm_mul, norm_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hqs_nn]
    calc ‖PowerSeries.coeff s (L.coeff j : ℂ⟦X⟧)‖ * qQuad q k s * ‖ξ‖ ^ s *
          ‖G ((qShift q k ℓ j m : ℂ) * ξ)‖
        ≤ (CL * AL ^ s) * qQuad q k s * ‖ξ‖ ^ s *
            (C * Real.exp (qExpWeight q δ A
              (Real.exp (Real.log ‖ξ‖ - (u : ℝ) * lam / (k : ℝ))))) := by gcongr
      _ = CL * C * (AL ^ s * qQuad q k s * ‖ξ‖ ^ s *
            Real.exp (qExpWeight q δ A
              (Real.exp (Real.log ‖ξ‖ - (u : ℝ) * lam / (k : ℝ))))) := by ring
      _ ≤ CL * C * (Real.exp (qExpWeight q δ A ‖ξ‖) * (Real.exp (-K₀) * (1 / 2 : ℝ) ^ m)) := by
          rw [hcore, ← exp_neg_sub_mul_log_two K₀ m]; gcongr
      _ = (CL * C * Real.exp (qExpWeight q δ A ‖ξ‖) * Real.exp (-K₀)) * (1 / 2 : ℝ) ^ m := by ring
  have hCexp : (2 * (d : ℝ) * CL) * Real.exp (-K₀) ≤ 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 4 * ((d + 1 : ℕ) : ℝ) * CL + 1),
      ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [show (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ d]
  calc ‖T G ξ‖ ≤ ∑ j ∈ J, ‖∑' m : ℕ, pureSlopeBorelTerm hq k ℓ L G j m ξ‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ J, (2 * CL * C * Real.exp (qExpWeight q δ A ‖ξ‖) * Real.exp (-K₀)) :=
        Finset.sum_le_sum hper_j
    _ = (2 * (d : ℝ) * CL * Real.exp (-K₀)) * (C * Real.exp (qExpWeight q δ A ‖ξ‖)) := by
        rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    _ ≤ (1 / 2) * C * Real.exp (qExpWeight q δ A ‖ξ‖) :=
        (mul_le_mul_of_nonneg_right hCexp (by positivity)).trans_eq (by ring)

end SectorialContinuation

end QDifference
