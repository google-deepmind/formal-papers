module

public import PaperLib.Analysis.Convex.Uniform.BallConvexity
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Schu's Lemma and Uniformly Convex Sequence Criteria

This module establishes **Schu's lemma** (1991) for sequences in an arbitrary uniformly convex
real seminormed space via the Boț–Zălinescu closed-ball quadratic convexity proof, together with
its guarded real-`limsup`, Banach-space, and strict-interval specializations, **Dotson's lemma**
(1970), **Zeidler's constant-weight criterion** (Problem 10.1(c)), and the **Takele–Krishna Reddy
symmetric-weight criterion**.

Using the extended-real upper limit `Filter.limsup (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (a : EReal)`
as the primary hypothesis eliminates the boundedness junk-value convention of real-valued `limsup`.
A guarded real-valued variant `UniformConvexSpace.tendsto_norm_sub_zero_of_limsup_le_real` with
explicit `Filter.IsBoundedUnder (· ≤ ·) atTop` hypotheses is also provided.

## Main declarations

- `UniformConvexSpace.tendsto_norm_sub_zero_of_limsup_le`,
  `UniformConvexSpace.tendsto_sub_zero_of_limsup_le`: Schu's lemma (primary `EReal` `limsup` form
  and vector-difference form).
- `UniformConvexSpace.tendsto_norm_sub_zero_of_limsup_le_real`: guarded real `limsup` variant of
  Schu's lemma with explicit `Filter.IsBoundedUnder (· ≤ ·) atTop` bounds.
- `UniformConvexSpace.tendsto_norm_sub_zero_of_limsup_le_of_lt`: strict-interval
  `0 < b < c < 1` specialization of Schu's lemma.
- `UniformConvexSpace.tendsto_norm_sub_zero_of_ball`: Dotson's lemma for sequences inside
  `closedBall (0 : E) a`.
- `UniformConvexSpace.tendsto_norm_sub_zero_of_const_weight_of_limsup_le`,
  `UniformConvexSpace.tendsto_norm_sub_zero_of_const_weight`: Zeidler Problem 10.1(c) for constant
  weights `t ∈ Ioo (0 : ℝ) 1`.
- `UniformConvexSpace.tendsto_norm_sub_zero_of_symmetric_weight`: Takele–Krishna Reddy
  symmetric-weight criterion for `t n ∈ Icc ε (1 - ε)`.
- `UniformConvexSpace.schuLemma_real_witness`, `MeasureTheory.Lp.schuLemma_lpTwo_witness`:
  positive non-convergent oscillating witnesses on `ℝ` and `Lp ℝ 2 (volume.restrict (Icc 0 1))`.
- `NormedSpace.not_tendsto_norm_sub_zero_of_weight_tendsto_zero`,
  `NormedSpace.not_tendsto_norm_sub_zero_of_limsup_norm_combo`,
  `NormedSpace.not_tendsto_norm_sub_zero_piFinTwo`: sharpness counterexamples showing that
  uniform separation of weights from `0` and `1`, full convergence of the convex-combination norm
  (not merely `limsup`), and uniform convexity of the ambient norm are each indispensable.

## References

* R. I. Bot, C. Zalinescu, *On a variant of Schu's lemma*, arXiv:2406.16378 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace UniformConvexSpace

private lemma ereal_limsup_norm_le_of_tendsto {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {a : ℝ} (hx : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 a)) :
    Filter.limsup (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (a : EReal) := by
  rw [limsup_le_iff]
  intro y hy
  induction y with
  | bot => exact absurd hy not_lt_bot
  | top => exact Eventually.of_forall fun n ↦ EReal.coe_lt_top (‖x n‖)
  | coe r =>
    have har : a < r := EReal.coe_lt_coe_iff.1 hy
    exact (hx.eventually (Iio_mem_nhds har)).mono fun n hn ↦ EReal.coe_lt_coe_iff.2 hn

/-- **Schu's Lemma (1991)** via Boț–Zălinescu's closed-ball quadratic uniform convexity argument.
If `E` is a uniformly convex real seminormed space, `0 < b ≤ c < 1`, `0 ≤ a`, `t n ∈ [b, c]` for
all `n`, `limsup (‖x n‖ : EReal) ≤ a`, `limsup (‖y n‖ : EReal) ≤ a`, and
`‖t n • x n + (1 - t n) • y n‖ → a`, then `‖x n - y n‖ → 0`. -/
theorem tendsto_norm_sub_zero_of_limsup_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {b c a : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c < 1)
    (ha : 0 ≤ a) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {x y : ℕ → E}
    (hx : Filter.limsup (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (a : EReal))
    (hy : Filter.limsup (fun n ↦ (‖y n‖ : EReal)) atTop ≤ (a : EReal))
    (hlim : Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  obtain ⟨ρ, hmono, hρ0, hineq⟩ := exists_strictMono_norm_sq_le_closedBall E (R := a + 1)
    (by linarith)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hbc_pos : 0 < b * (1 - c) := mul_pos hb (sub_pos.2 hc)
  have hρε_pos : 0 < ρ ε := by
    rw [← hρ0]
    exact hmono (by simp : (0 : ℝ) ∈ Ici 0) (by simp [hε.le] : ε ∈ Ici 0) hε
  set κ := b * (1 - c) * ρ ε
  have hκ : 0 < κ := mul_pos hbc_pos hρε_pos
  have hden : 0 < 4 * (2 * a + 1) := by linarith
  set η := min 1 (κ / (4 * (2 * a + 1)))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hκ hden)
  have hη_le_one : η ≤ 1 := min_le_left 1 _
  have hη_bound : η ≤ κ / (4 * (2 * a + 1)) := min_le_right 1 _
  have hsq_upper : (a + η) ^ 2 ≤ a ^ 2 + κ / 4 := by
    have hη_sq : η ^ 2 ≤ η := by nlinarith
    have hmul : (2 * a + 1) * η ≤ κ / 4 := by
      calc
        (2 * a + 1) * η ≤ (2 * a + 1) * (κ / (4 * (2 * a + 1))) := by gcongr
        _ = κ / 4 := by field_simp [(by linarith : 2 * a + 1 ≠ 0)]
    nlinarith
  have hx_lt : ∀ᶠ n in atTop, (‖x n‖ : EReal) < ((a + η : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt (hx.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith)))
  have hy_lt : ∀ᶠ n in atTop, (‖y n‖ : EReal) < ((a + η : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt (hy.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith)))
  have hlim_sq : Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖ ^ 2) atTop (𝓝 (a ^ 2)) :=
    (continuous_pow 2).continuousAt.tendsto.comp hlim
  have hlow : ∀ᶠ n in atTop, a ^ 2 - κ / 2 < ‖t n • x n + (1 - t n) • y n‖ ^ 2 :=
    hlim_sq.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_lt.and (hy_lt.and hlow))
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hxn, hyn, hcn⟩
  have hxn' : ‖x n‖ < a + η := EReal.coe_lt_coe_iff.1 hxn
  have hyn' : ‖y n‖ < a + η := EReal.coe_lt_coe_iff.1 hyn
  have hxR : ‖x n‖ ≤ a + 1 := by linarith
  have hyR : ‖y n‖ ≤ a + 1 := by linarith
  have hx_sq : ‖x n‖ ^ 2 ≤ a ^ 2 + κ / 4 := by
    have : ‖x n‖ ^ 2 ≤ (a + η) ^ 2 := by nlinarith [norm_nonneg (x n)]
    linarith
  have hy_sq : ‖y n‖ ^ 2 ≤ a ^ 2 + κ / 4 := by
    have : ‖y n‖ ^ 2 ≤ (a + η) ^ 2 := by nlinarith [norm_nonneg (y n)]
    linarith
  have htn : t n ∈ Icc (0 : ℝ) 1 := ⟨hb.le.trans (ht n).1, (ht n).2.trans hc.le⟩
  have huc := hineq (x n) (y n) hxR hyR (t n) htn
  have hcomb_sq : t n * ‖x n‖ ^ 2 + (1 - t n) * ‖y n‖ ^ 2 ≤ a ^ 2 + κ / 4 := by
    have h1 : t n * ‖x n‖ ^ 2 ≤ t n * (a ^ 2 + κ / 4) :=
      mul_le_mul_of_nonneg_left hx_sq htn.1
    have h2 : (1 - t n) * ‖y n‖ ^ 2 ≤ (1 - t n) * (a ^ 2 + κ / 4) :=
      mul_le_mul_of_nonneg_left hy_sq (sub_nonneg.2 htn.2)
    linarith
  have hpen_lt : t n * (1 - t n) * ρ ‖x n - y n‖ < κ := by linarith
  have hdist_lt : ‖x n - y n‖ < ε := by
    by_contra! hge
    have hρ_le : ρ ε ≤ ρ ‖x n - y n‖ :=
      hmono.monotoneOn (by simp [hε.le] : ε ∈ Ici 0)
        (by simp [norm_nonneg] : ‖x n - y n‖ ∈ Ici 0) hge
    have hwt : b * (1 - c) ≤ t n * (1 - t n) :=
      mul_le_mul (ht n).1 (sub_le_sub_left (ht n).2 1) (sub_pos.2 hc).le
        (hb.le.trans (ht n).1)
    have hκ_le : κ ≤ t n * (1 - t n) * ρ ‖x n - y n‖ :=
      mul_le_mul hwt hρ_le hρε_pos.le (mul_nonneg htn.1 (sub_nonneg.2 htn.2))
    linarith
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg (x n - y n))] using hdist_lt

/-- Vector-difference convergence form of Schu's lemma: under the hypotheses of
`tendsto_norm_sub_zero_of_limsup_le`, `x n - y n → 0` in `E`. -/
theorem tendsto_sub_zero_of_limsup_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {b c a : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c < 1) (ha : 0 ≤ a)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {x y : ℕ → E}
    (hx : Filter.limsup (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (a : EReal))
    (hy : Filter.limsup (fun n ↦ (‖y n‖ : EReal)) atTop ≤ (a : EReal))
    (hlim : Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖) atTop (𝓝 a)) :
    Tendsto (fun n ↦ x n - y n) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2
    (tendsto_norm_sub_zero_of_limsup_le hb hbc hc ha ht hx hy hlim)

/-- Guarded real-valued `limsup` variant of Schu's lemma with explicit `IsBoundedUnder (· ≤ ·)`
bounds ruling out Mathlib's unbounded `limsup` default. -/
theorem tendsto_norm_sub_zero_of_limsup_le_real {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {b c a : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c < 1)
    (ha : 0 ≤ a) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {x y : ℕ → E}
    (hx_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖x n‖))
    (hy_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖y n‖))
    (hx : Filter.limsup (fun n ↦ ‖x n‖) atTop ≤ a)
    (hy : Filter.limsup (fun n ↦ ‖y n‖) atTop ≤ a)
    (hlim : Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  have to_ereal {u : ℕ → ℝ} (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop u)
      (hlim_u : Filter.limsup u atTop ≤ a) :
      Filter.limsup (fun n ↦ (u n : EReal)) atTop ≤ (a : EReal) := by
    rw [limsup_le_iff]
    intro z hz
    induction z with
    | bot => exact absurd hz not_lt_bot
    | top => exact Eventually.of_forall fun n ↦ EReal.coe_lt_top (u n)
    | coe r =>
      have har : a < r := EReal.coe_lt_coe_iff.1 hz
      exact (eventually_lt_of_limsup_lt (hlim_u.trans_lt har) hbdd).mono
        fun n hn ↦ EReal.coe_lt_coe_iff.2 hn
  exact tendsto_norm_sub_zero_of_limsup_le hb hbc hc ha ht
    (to_ereal hx_bdd hx) (to_ereal hy_bdd hy) hlim

/-- Strict-interval `0 < b < c < 1` specialization of Schu's lemma. -/
theorem tendsto_norm_sub_zero_of_limsup_le_of_lt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {b c a : ℝ} (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (ha : 0 ≤ a) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {x y : ℕ → E}
    (hx : Filter.limsup (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (a : EReal))
    (hy : Filter.limsup (fun n ↦ (‖y n‖ : EReal)) atTop ≤ (a : EReal))
    (hlim : Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) :=
  tendsto_norm_sub_zero_of_limsup_le hb hbc.le hc ha ht hx hy hlim

/-- **Dotson's Lemma (1970).** If `‖x n‖ ≤ a` and `‖y n‖ ≤ a` for all `n`, `t n ∈ [b, c]` with
`0 < b ≤ c < 1`, and `‖t n • x n + (1 - t n) • y n‖ → a` in a uniformly convex real seminormed
space, then `‖x n - y n‖ → 0`. -/
theorem tendsto_norm_sub_zero_of_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {b c a : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c < 1) {t : ℕ → ℝ}
    (ht : ∀ n, t n ∈ Icc b c) {x y : ℕ → E} (hx : ∀ n, ‖x n‖ ≤ a) (hy : ∀ n, ‖y n‖ ≤ a)
    (hlim : Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  have ha : 0 ≤ a := (norm_nonneg (x 0)).trans (hx 0)
  have hx' : Filter.limsup (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (a : EReal) :=
    limsup_le_of_le (h := Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.2 (hx n))
  have hy' : Filter.limsup (fun n ↦ (‖y n‖ : EReal)) atTop ≤ (a : EReal) :=
    limsup_le_of_le (h := Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.2 (hy n))
  exact tendsto_norm_sub_zero_of_limsup_le hb hbc hc ha ht hx' hy' hlim

/-- **Zeidler's Problem 10.1(c) (limsup form).** Constant-weight specialization of Schu's lemma for
`t ∈ Ioo (0 : ℝ) 1`. -/
theorem tendsto_norm_sub_zero_of_const_weight_of_limsup_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {t a : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a)
    {x y : ℕ → E}
    (hx : Filter.limsup (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (a : EReal))
    (hy : Filter.limsup (fun n ↦ (‖y n‖ : EReal)) atTop ≤ (a : EReal))
    (hlim : Tendsto (fun n ↦ ‖t • x n + (1 - t) • y n‖) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) :=
  tendsto_norm_sub_zero_of_limsup_le ht.1 le_rfl ht.2 ha (fun _ ↦ ⟨le_rfl, le_rfl⟩) hx hy hlim

/-- **Zeidler's Problem 10.1(c) (convergent-norm form).** For constant `t ∈ (0, 1)` in a uniformly
convex real seminormed space, if `‖x n‖ → a`, `‖y n‖ → a`, and `‖t • x n + (1 - t) • y n‖ → a`,
then `‖x n - y n‖ → 0`. -/
theorem tendsto_norm_sub_zero_of_const_weight {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {t a : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {x y : ℕ → E}
    (hx : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 a))
    (hy : Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 a))
    (hlim : Tendsto (fun n ↦ ‖t • x n + (1 - t) • y n‖) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  have ha : 0 ≤ a := ge_of_tendsto hx (Eventually.of_forall fun n ↦ norm_nonneg (x n))
  exact tendsto_norm_sub_zero_of_const_weight_of_limsup_le ht ha
    (ereal_limsup_norm_le_of_tendsto hx) (ereal_limsup_norm_le_of_tendsto hy) hlim

/-- **Takele–Krishna Reddy symmetric-weight criterion.** If `ε ∈ Ioo (0 : ℝ) 1`, `0 ≤ a`,
`t n ∈ [ε, 1 - ε]` for all `n`, `limsup (‖x n‖ : EReal) ≤ a`, `limsup (‖y n‖ : EReal) ≤ a`, and
`‖t n • x n + (1 - t n) • y n‖ → a`, then `‖x n - y n‖ → 0`. -/
theorem tendsto_norm_sub_zero_of_symmetric_weight {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {ε a : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc ε (1 - ε)) {x y : ℕ → E}
    (hx : Filter.limsup (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (a : EReal))
    (hy : Filter.limsup (fun n ↦ (‖y n‖ : EReal)) atTop ≤ (a : EReal))
    (hlim : Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  rcases le_or_gt ε (1 - ε) with hle | hgt
  · exact tendsto_norm_sub_zero_of_limsup_le hε.1 hle (sub_lt_self 1 hε.1) ha ht hx hy hlim
  · exact absurd ((ht 0).1.trans (ht 0).2) hgt.not_ge

end UniformConvexSpace

/-! ### Positive Witnesses and Sharpness Counterexamples -/

private lemma tendsto_inv_add_two_real :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have heq : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) =
      (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) := by
    ext n
    push_cast
    ring
  rw [heq]
  exact h1.comp (tendsto_add_atTop_nat 1)

private lemma osc_weight_mem_Icc (n : ℕ) :
    (1 / 2 : ℝ) + (-1 : ℝ) ^ n / 6 ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
  rcases neg_one_pow_eq_or ℝ n with h | h <;> constructor <;> linarith

private lemma ereal_limsup_one_add_inv_add_two :
    Filter.limsup (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 2) : ℝ) : EReal)) atTop ≤ (1 : EReal) := by
  rw [limsup_le_iff]
  intro z hz
  induction z with
  | bot => exact absurd hz not_lt_bot
  | top => exact Eventually.of_forall fun n ↦ EReal.coe_lt_top _
  | coe r =>
    have h1r : 1 < r := EReal.coe_lt_coe_iff.1 hz
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add tendsto_inv_add_two_real
    exact (hlim.eventually (Iio_mem_nhds h1r)).mono fun n hn ↦ EReal.coe_lt_coe_iff.2 hn

namespace UniformConvexSpace

/-- Positive non-convergent witness for Schu's lemma on `ℝ`: with oscillating weights
`t n = 1 / 2 + (-1) ^ n / 6 ∈ [1 / 3, 2 / 3]` and non-convergent sequences
`x n = (-1) ^ n * (1 + 1 / (n + 2))` (strictly outside `closedBall 0 1`) and `y n = (-1) ^ n`,
Schu's lemma yields `‖x n - y n‖ → 0`. -/
theorem schuLemma_real_witness :
    let t : ℕ → ℝ := fun n ↦ 1 / 2 + (-1 : ℝ) ^ n / 6
    let x : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * (1 + 1 / ((n : ℝ) + 2))
    let y : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n
    (∀ n, t n ∈ Icc (1 / 3 : ℝ) (2 / 3)) ∧
      (∀ n, 1 < ‖x n‖) ∧
      Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  intro t x y
  have ht : ∀ n, t n ∈ Icc (1 / 3 : ℝ) (2 / 3) := osc_weight_mem_Icc
  have hx_norm (n : ℕ) : ‖x n‖ = 1 + 1 / ((n : ℝ) + 2) := by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity)]
  have hy_norm (n : ℕ) : ‖y n‖ = 1 := by
    simp [y]
  have hcomb_tendsto : Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖) atTop (𝓝 1) := by
    have hcomb_norm (n : ℕ) :
        ‖t n • x n + (1 - t n) • y n‖ = 1 + t n / ((n : ℝ) + 2) := by
      have hpos : 0 < 1 + t n / ((n : ℝ) + 2) := by
        have ht0 : 0 < t n := lt_of_lt_of_le (by norm_num) (ht n).1
        positivity
      have hfact : t n • x n + (1 - t n) • y n =
          (-1 : ℝ) ^ n * (1 + t n / ((n : ℝ) + 2)) := by
        simp only [smul_eq_mul, x, y]
        ring
      rw [hfact, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hpos]
    simp_rw [hcomb_norm]
    have h0 : Tendsto (fun n : ℕ ↦ t n / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) tendsto_inv_add_two_real
      · exact div_nonneg (lt_of_lt_of_le (by norm_num) (ht n).1).le (by positivity)
      · exact div_le_div_of_nonneg_right ((ht n).2.trans (by norm_num)) (by positivity)
    simpa using tendsto_const_nhds.add h0
  refine ⟨ht, fun n ↦ ?_, hcomb_tendsto, ?_⟩
  · rw [hx_norm n]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  · refine tendsto_norm_sub_zero_of_limsup_le (b := 1 / 3) (c := 2 / 3) (a := 1)
      (by norm_num) (by norm_num) (by norm_num) zero_le_one ht ?_ ?_ hcomb_tendsto
    · simpa [hx_norm] using ereal_limsup_one_add_inv_add_two
    · simp [hy_norm]

end UniformConvexSpace

namespace MeasureTheory

/-- Positive non-convergent witness for Schu's lemma in the uniformly convex Banach space
`MeasureTheory.Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))`: using the unit constant function
`u = Lp.const 2 (volume.restrict (Icc 0 1)) 1`, oscillating sequences
`x n = ((-1) ^ n * (1 + 1 / (n + 2))) • u` (strictly outside `closedBall 0 1`) and
`y n = (-1) ^ n • u` with weights `t n = 1 / 2 + (-1) ^ n / 6 ∈ [1 / 3, 2 / 3]` satisfy
`‖x n - y n‖ → 0`. -/
theorem Lp.schuLemma_lpTwo_witness :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by simp [Real.volume_Icc])
    let u : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
    let t : ℕ → ℝ := fun n ↦ 1 / 2 + (-1 : ℝ) ^ n / 6
    let x : ℕ → Lp ℝ 2 μ := fun n ↦ ((-1 : ℝ) ^ n * (1 + 1 / ((n : ℝ) + 2))) • u
    let y : ℕ → Lp ℝ 2 μ := fun n ↦ (-1 : ℝ) ^ n • u
    (∀ n, t n ∈ Icc (1 / 3 : ℝ) (2 / 3)) ∧
      ‖u‖ = 1 ∧ (∀ n, 1 < ‖x n‖) ∧
      Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  intro μ hfin u t x y
  have ht : ∀ n, t n ∈ Icc (1 / 3 : ℝ) (2 / 3) := osc_weight_mem_Icc
  have huc : UniformConvexSpace (Lp ℝ 2 μ) :=
    Lp.uniformConvexSpace (E := ℝ) (μ := μ) (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num)
  have hu_norm : ‖u‖ = 1 := by
    have : IsFiniteMeasure μ := hfin
    dsimp only [u]
    rw [Lp.norm_const' (p := 2) (μ := μ) (c := (1 : ℝ)) (by norm_num) (by norm_num)]
    have hμ_real : μ.real univ = 1 := by
      simp [μ, Measure.real, Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]
    simp [hμ_real]
  have hx_norm (n : ℕ) : ‖x n‖ = 1 + 1 / ((n : ℝ) + 2) := by
    rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_pos (by positivity)]
  have hy_norm (n : ℕ) : ‖y n‖ = 1 := by
    rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow]
  have hcomb_tendsto : Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖) atTop (𝓝 1) := by
    have hcomb_norm (n : ℕ) :
        ‖t n • x n + (1 - t n) • y n‖ = 1 + t n / ((n : ℝ) + 2) := by
      have hpos : 0 < 1 + t n / ((n : ℝ) + 2) := by
        have ht0 : 0 < t n := lt_of_lt_of_le (by norm_num) (ht n).1
        positivity
      have hfact : t n • x n + (1 - t n) • y n =
          ((-1 : ℝ) ^ n * (1 + t n / ((n : ℝ) + 2))) • u := by
        simp only [x, y, smul_smul, ← add_smul]
        congr 1
        ring
      rw [hfact, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, abs_of_pos hpos]
    simp_rw [hcomb_norm]
    have h0 : Tendsto (fun n : ℕ ↦ t n / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) tendsto_inv_add_two_real
      · exact div_nonneg (lt_of_lt_of_le (by norm_num) (ht n).1).le (by positivity)
      · exact div_le_div_of_nonneg_right ((ht n).2.trans (by norm_num)) (by positivity)
    simpa using tendsto_const_nhds.add h0
  refine ⟨ht, hu_norm, fun n ↦ ?_, hcomb_tendsto, ?_⟩
  · rw [hx_norm n]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  · refine UniformConvexSpace.tendsto_norm_sub_zero_of_limsup_le (b := 1 / 3) (c := 2 / 3)
      (a := 1) (by norm_num) (by norm_num) (by norm_num) zero_le_one ht ?_ ?_ hcomb_tendsto
    · simpa [hx_norm] using ereal_limsup_one_add_inv_add_two
    · simp [hy_norm]

end MeasureTheory

namespace NormedSpace

/-- Sharpness counterexample 1: if the weights `t n = 1 / (n + 2)` lie in `(0, 1)` but are not
bounded away from `0`, then `‖t n • x n + (1 - t n) • y n‖ → 1` with `‖x n‖ = ‖y n‖ = 1` does
not imply `‖x n - y n‖ → 0` (even in `ℝ`). -/
theorem not_tendsto_norm_sub_zero_of_weight_tendsto_zero :
    let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let x : ℕ → ℝ := fun _ ↦ -1
    let y : ℕ → ℝ := fun _ ↦ 1
    (∀ n, t n ∈ Ioo (0 : ℝ) 1) ∧
      Filter.limsup (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (1 : EReal) ∧
      Filter.limsup (fun n ↦ (‖y n‖ : EReal)) atTop ≤ (1 : EReal) ∧
      Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖) atTop (𝓝 1) ∧
      ¬ Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  intro t x y
  refine ⟨fun n ↦ ⟨by positivity, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]
    linarith
  · simp [x]
  · simp [y]
  · have hcomb (n : ℕ) :
        ‖t n • x n + (1 - t n) • y n‖ = 1 - 2 * (1 / ((n : ℝ) + 2)) := by
      have heq : t n • x n + (1 - t n) • y n = 1 - 2 * (1 / ((n : ℝ) + 2)) := by
        simp only [smul_eq_mul, t, x, y]
        ring
      have hnonneg : 0 ≤ 1 - 2 * (1 / ((n : ℝ) + 2)) := by
        have hle : (2 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        linarith [show (2 : ℝ) * (1 / ((n : ℝ) + 2)) = 2 / ((n : ℝ) + 2) by ring]
      rw [heq, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    simp_rw [hcomb]
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_add_two_real)
  · intro h0
    have hconst : (fun n : ℕ ↦ ‖x n - y n‖) = fun _ ↦ (2 : ℝ) := by
      ext n
      norm_num [x, y]
    rw [hconst] at h0
    have h20 : (2 : ℝ) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 2)) h0
    norm_num at h20

/-- Sharpness counterexample 2: replacing full convergence `Tendsto (‖t n • x n + (1 - t n) • y n‖)
atTop (𝓝 a)` by `Filter.limsup ... = a` fails, even with constant weight `t n = 1 / 2` and
unit-sphere sequences in `ℝ`. -/
theorem not_tendsto_norm_sub_zero_of_limsup_norm_combo :
    let t : ℕ → ℝ := fun _ ↦ 1 / 2
    let x : ℕ → ℝ := fun _ ↦ 1
    let y : ℕ → ℝ := fun n ↦ if Even n then 1 else -1
    (∀ n, t n ∈ Icc (1 / 2 : ℝ) (1 / 2)) ∧
      Filter.limsup (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (1 : EReal) ∧
      Filter.limsup (fun n ↦ (‖y n‖ : EReal)) atTop ≤ (1 : EReal) ∧
      Filter.limsup (fun n ↦ (‖t n • x n + (1 - t n) • y n‖ : EReal)) atTop = (1 : EReal) ∧
      ¬ Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  intro t x y
  have hy_norm (n : ℕ) : ‖y n‖ = 1 := by
    by_cases hn : Even n <;> simp [y, hn]
  refine ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, ?_, ?_, ?_, ?_⟩
  · simp [x]
  · simp [hy_norm]
  · refine le_antisymm ?_ ?_
    · refine limsup_le_of_le (h := Eventually.of_forall fun n ↦ ?_)
      rw [← EReal.coe_one, EReal.coe_le_coe_iff]
      by_cases hn : Even n <;> norm_num [t, x, y, hn]
    · refine le_limsup_of_frequently_le (frequently_atTop.2 fun N ↦ ⟨2 * N, by omega, ?_⟩)
      have heven : Even (2 * N) := even_two_mul N
      norm_num [t, x, y, heven]
  · intro h0
    have hlt := (Metric.tendsto_atTop.1 h0) 1 zero_lt_one
    obtain ⟨N, hN⟩ := hlt
    have hodd : ¬ Even (2 * N + 1) := by simp
    have hval := hN (2 * N + 1) (by omega)
    simp only [Real.dist_eq, sub_zero, abs_norm] at hval
    have hdiff : ‖x (2 * N + 1) - y (2 * N + 1)‖ = 2 := by
      simp [x, y, hodd]
      norm_num
    linarith

/-- Sharpness counterexample 3: Schu's lemma fails in `Fin 2 → ℝ` ($\ell^\infty_2$) when
`UniformConvexSpace` is dropped. -/
theorem not_tendsto_norm_sub_zero_piFinTwo :
    let t : ℕ → ℝ := fun _ ↦ 1 / 2
    let x : ℕ → Fin 2 → ℝ := fun _ ↦ ![1, 1]
    let y : ℕ → Fin 2 → ℝ := fun _ ↦ ![1, -1]
    (∀ n, t n ∈ Icc (1 / 2 : ℝ) (1 / 2)) ∧
      Filter.limsup (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (1 : EReal) ∧
      Filter.limsup (fun n ↦ (‖y n‖ : EReal)) atTop ≤ (1 : EReal) ∧
      Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖) atTop (𝓝 1) ∧
      ¬ Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  intro t x y
  have hx_norm (n : ℕ) : ‖x n‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i <;> simp [x]
  have hy_norm (n : ℕ) : ‖y n‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i <;> simp [y]
  have hmid : (1 / 2 : ℝ) • (![1, 1] : Fin 2 → ℝ) + (1 - 1 / 2 : ℝ) • ![1, -1] = ![1, 0] := by
    ext i
    fin_cases i <;> norm_num
  have hmid_norm : ‖(![1, 0] : Fin 2 → ℝ)‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0
  have hsub_eq : (![1, 1] : Fin 2 → ℝ) - ![1, -1] = ![0, 2] := by
    ext i
    fin_cases i <;> norm_num
  have hsub_norm : ‖(![0, 2] : Fin 2 → ℝ)‖ = 2 := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_two]
      intro i
      fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![0, 2] : Fin 2 → ℝ) 1
  refine ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact limsup_le_of_le (h := Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.2 (hx_norm n))
  · exact limsup_le_of_le (h := Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.2 (hy_norm n))
  · simp only [t, x, y, hmid, hmid_norm]
    exact tendsto_const_nhds
  · intro h0
    simp only [x, y, hsub_eq, hsub_norm] at h0
    have h20 : (2 : ℝ) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 2)) h0
    norm_num at h20

end NormedSpace
