module

public import PaperLib.Probability.Martingale.Transform.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Probability.Martingale.Concentration
import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Martingale.WithDensity

/-!
# Freedman's Converse Martingale Lower-Tail Inequality

This module establishes Freedman's (1975) converse lower-tail inequality for discrete-time
real-valued martingales with almost-surely bounded increments:

1. **Finite-horizon converse Freedman inequality**
   (`MeasureTheory.Martingale.measureReal_converseFreedman_finite`,
   `MeasureTheory.Martingale.measureReal_converseFreedman_finite_sub`): for any martingale `M` on a
   probability space `(Ω, m0, μ)` with `|M (k + 1) - M k| ≤ R` almost surely for all `k < m`,
   thresholds `α, β > 0`, and `0 < δ ≤ 1` satisfying `9 * R / δ ^ 2 ≤ β / α` and
   `16 / δ ^ 2 * Real.log (64 / δ ^ 2) ≤ α ^ 2 / β`,
   `(1 / 2) * Real.exp (-α ^ 2 * (1 + 4 * δ) / (2 * β))` lower-bounds
   `μ.real {ω | (∃ j ≤ m, α < M j ω - M 0 ω ∧ ⟨M⟩_j ω ≤ β) ∨ ⟨M⟩_m ω ≤ β}`.
2. **Infinite-horizon converse Freedman inequality**
   (`MeasureTheory.Martingale.measureReal_converseFreedman`): passing `m → ∞` under
   `∀ᵐ ω ∂μ, ∃ n, β < predictableQuadVariation M ℱ μ n ω` eliminates the uncrossed term.
3. **Non-vacuity and sharpness witnesses**
   (`MeasureTheory.exists_nontrivial_martingale_converseFreedman`,
   `MeasureTheory.exists_converseFreedman_counterexample_delta_gt_one`,
   `MeasureTheory.exists_converseFreedman_counterexample_quadVar_le`).

## Main declarations

* `MeasureTheory.Martingale.measureReal_converseFreedman_finite`,
  `MeasureTheory.Martingale.measureReal_converseFreedman_finite_sub`,
  `MeasureTheory.Martingale.measureReal_converseFreedman`.
* `MeasureTheory.exists_nontrivial_martingale_converseFreedman`,
  `MeasureTheory.exists_converseFreedman_counterexample_delta_gt_one`,
  `MeasureTheory.exists_converseFreedman_counterexample_quadVar_le`.

## References

* Simon Griffiths, Christoph Koch, Matheus Secco, *Deviation probabilities for arithmetic
  progressions and irregular discrete structures*, arXiv:2012.09280 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

/-! ### Elementary exponential, logarithmic, and measure-theoretic helpers -/

section ElementaryBounds

private lemma one_add_add_sq_add_cube_le_exp_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  let g : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
  have hg : ∀ t : ℝ, HasDerivAt g (Real.exp t - (1 + t + t ^ 2 / 2)) t := fun t ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ 1 + u + u ^ 2 / 2 + u ^ 3 / 6)
        (0 + 1 + 2 * t ^ 1 / 2 + 3 * t ^ 2 / 6) t :=
      (((hasDerivAt_const t 1).add (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 3 t).div_const 6)
    convert (Real.hasDerivAt_exp t).sub hp using 1; ring
  have hant : AntitoneOn g (Set.Iic 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2))
      (convex_Iic 0) (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg t).hasDerivWithinAt) fun t ht ↦ by
        linarith [Real.exp_le_one_add_add_sq_div_two_of_nonpos (interior_subset ht : t ≤ 0)]
  have hle := hant hx (Set.mem_Iic.mpr le_rfl) hx; dsimp only [g] at hle; norm_num at hle; linarith

private lemma exp_ge_quadratic_lower_of_abs_le {x a : ℝ} (ha : 0 ≤ a) (hxa : -a ≤ x) :
    1 + x + (1 - a / 3) * (x ^ 2 / 2) ≤ Real.exp x := by
  rcases le_total x 0 with hx | hx
  · linarith [one_add_add_sq_add_cube_le_exp_of_nonpos hx,
      show -(a * x ^ 2 / 6) ≤ x ^ 3 / 6 by nlinarith [sq_nonneg x]]
  · linarith [Real.quadratic_le_exp_of_nonneg hx, mul_nonneg ha (by positivity : 0 ≤ x ^ 2 / 2)]

private lemma abs_exp_sub_one_sub_le_of_abs_le {x a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 6)
    (hxa : |x| ≤ a) :
    0 ≤ Real.exp x - 1 - x ∧ Real.exp x - 1 - x ≤ (9 / 17 : ℝ) * x ^ 2 := by
  have hexp := Real.exp_le_one_add_add_sq_div_of_le ((le_abs_self x).trans hxa) ha0 (by linarith)
  have hinv : x ^ 2 / (2 * (1 - a / 3)) ≤ x ^ 2 / (17 / 9) :=
    div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by linarith)
  exact ⟨by linarith [Real.add_one_le_exp x], by linarith⟩

private lemma log_one_add_ge_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u * (1 - u) ≤ Real.log (1 + u) := by
  have hpos : 0 < 1 + u := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos); rw [Real.log_inv] at hinv
  have hfrac : u / (1 + u) ≤ Real.log (1 + u) := by
    have : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
    linarith
  exact (le_div_iff₀ hpos |>.mpr (by nlinarith [sq_nonneg u])).trans hfrac

private lemma three_lt_log_sixtyfour : (3 : ℝ) < Real.log 64 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr <| by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact (pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)

private lemma log_sixtyfour_lt_five : Real.log 64 < 5 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.quadratic_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]
  exact (by norm_num : (64 : ℝ) < (5 / 2) ^ 5).trans_le
    ((pow_le_pow_left₀ (by norm_num) he1 5).trans_eq (by rw [← Real.exp_natCast_mul]; norm_num))

private lemma exp_le_six_fifths {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 6) : Real.exp a ≤ 6 / 5 := by
  have h := (abs_exp_sub_one_sub_le_of_abs_le ha0 ha (by rw [abs_of_nonneg ha0])).2
  nlinarith [show a ^ 2 ≤ 1 / 36 by nlinarith]

private lemma arith_coeff_lower {δ rβ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hrβ : rβ ≤ δ / 3888) :
    1 < (1 - δ / 9) * (1 + δ / 2) * (1 - rβ) - δ / 4 := by
  have h1 : 1 + δ / 3 ≤ (1 - δ / 9) * (1 + δ / 2) := by nlinarith [show δ ^ 2 ≤ δ by nlinarith]
  have := mul_le_mul h1 (by linarith : 1 - δ / 3888 ≤ 1 - rβ) (by linarith) (by nlinarith)
  nlinarith [show (0 : ℝ) < δ * (1 / 3 - 1 / 3888 - 1 / 11664 - 1 / 4) by positivity]

private lemma arith_coeff_upper {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (1 + δ / 3) * (1 + δ / 2) ^ 2 + (δ / 2) * (1 + δ / 2) ≤ 1 + 4 * δ := by
  have : δ ^ 2 ≤ δ := by nlinarith
  nlinarith [show δ ^ 3 ≤ δ by nlinarith [sq_nonneg δ]]

private lemma integrable_of_ae_abs_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : StronglyMeasurable f) (C : ℝ)
    (hC : ∀ᵐ ω ∂μ, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (hC.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)

private lemma integrable_sq_of_ae_abs_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : StronglyMeasurable f) (C : ℝ)
    (hC : ∀ᵐ ω ∂μ, |f ω| ≤ C) : Integrable (fun ω ↦ f ω ^ 2) μ :=
  integrable_of_ae_abs_le (hf.pow 2) (C ^ 2) (hC.mono fun _ h ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2)

private lemma integrable_mul_of_ae_abs_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (Cf Cg : ℝ) (hCf : 0 ≤ Cf) (h1 : ∀ᵐ ω ∂μ, |f ω| ≤ Cf) (h2 : ∀ᵐ ω ∂μ, |g ω| ≤ Cg) :
    Integrable (f * g) μ := integrable_of_ae_abs_le (hf.mul hg) (Cf * Cg) (by
  filter_upwards [h1, h2] with ω ha hb
  simp only [Pi.mul_apply, abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hCf)

private lemma condExp_const_add_mul {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {m1 : MeasurableSpace Ω} (hm : m1 ≤ m0) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (c0 c1 c2 : ℝ) :
    μ[(fun ω ↦ c0 + c1 * f ω + c2 * g ω) | m1] =ᵐ[μ]
      fun ω ↦ c0 + c1 * μ[f | m1] ω + c2 * μ[g | m1] ω := by
  rw [show (fun ω ↦ c0 + c1 * f ω + c2 * g ω) = ((fun _ ↦ c0) + c1 • f) + c2 • g from
    by ext ω; simp [smul_eq_mul]]
  filter_upwards [condExp_add ((integrable_const c0).add (hf.smul c1)) (hg.smul c2) m1,
    condExp_add (integrable_const c0) (hf.smul c1) m1, condExp_smul c1 f m1,
    condExp_smul c2 g m1] with ω h1 h2 hs1 hs2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 hs1 hs2
  rw [h1, h2, condExp_const (μ := μ) hm c0, hs1, hs2]

private lemma condExp_affine_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {m1 : MeasurableSpace Ω} (hm : m1 ≤ m0) {f g h : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (c0 c1 c2 : ℝ)
    (hle : (fun ω ↦ c0 + c1 * f ω + c2 * g ω) ≤ᵐ[μ] h) :
    (fun ω ↦ c0 + c1 * μ[f | m1] ω + c2 * μ[g | m1] ω) ≤ᵐ[μ] μ[h | m1] := by
  have hint : Integrable (fun ω ↦ c0 + c1 * f ω + c2 * g ω) μ :=
    (((integrable_const c0).add (hf.const_mul c1)).add (hg.const_mul c2)).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply])
  filter_upwards [condExp_const_add_mul hm hf hg c0 c1 c2,
    condExp_mono (m := m1) hint hh hle] with ω h1 h2; linarith

private lemma condExp_le_affine {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {m1 : MeasurableSpace Ω} (hm : m1 ≤ m0) {f g h : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (c0 c1 c2 : ℝ)
    (hle : h ≤ᵐ[μ] fun ω ↦ c0 + c1 * f ω + c2 * g ω) :
    μ[h | m1] ≤ᵐ[μ] fun ω ↦ c0 + c1 * μ[f | m1] ω + c2 * μ[g | m1] ω := by
  have hint : Integrable (fun ω ↦ c0 + c1 * f ω + c2 * g ω) μ :=
    (((integrable_const c0).add (hf.const_mul c1)).add (hg.const_mul c2)).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply])
  filter_upwards [condExp_const_add_mul hm hf hg c0 c1 c2,
    condExp_mono (m := m1) hh hint hle] with ω h1 h2; linarith

end ElementaryBounds

/-! ### Variance-capping stopping time and stopped sums -/

section VarianceCap

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private def varianceCapTime (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (m : ℕ) (β : ℝ) (ω : Ω) : ℕ := by
  classical exact
    if h : ∃ j < m, β < predictableQuadVariation M ℱ μ (j + 1) ω then Nat.find h else m

private lemma varianceCapTime_le (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (m : ℕ) (β : ℝ) (ω : Ω) : varianceCapTime M ℱ μ m β ω ≤ m := by
  classical dsimp only [varianceCapTime]
  split_ifs with h <;> [exact (Nat.find_spec h).1.le; exact le_rfl]

private lemma measurableSet_lt_varianceCapTime (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (m : ℕ) (β : ℝ) (k : ℕ) :
    MeasurableSet[ℱ k] {ω | k < varianceCapTime M ℱ μ m β ω} := by
  classical let : MeasurableSpace Ω := ℱ k
  by_cases hkm : k < m
  · have heq : {ω | k < varianceCapTime M ℱ μ m β ω} =
        ⋂ j ∈ Finset.range (k + 1), {ω | predictableQuadVariation M ℱ μ (j + 1) ω ≤ β} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, varianceCapTime]
      split_ifs with h
      · refine ⟨fun hk j hj ↦ not_lt.mp fun hlt ↦
          Nat.find_min h (by omega : j < Nat.find h) ⟨by omega, hlt⟩, fun hle ↦ ?_⟩
        by_contra hk; push Not at hk
        exact not_lt_of_ge (hle (Nat.find h) (by omega)) (Nat.find_spec h).2
      · simp only [hkm, true_iff]; exact fun j hj ↦ not_lt.mp fun hlt ↦ h ⟨j, by omega, hlt⟩
    rw [heq]
    exact Finset.measurableSet_biInter (Finset.range (k + 1)) fun j hj ↦ ℱ.mono
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) _
      ((stronglyAdapted_predictableQuadVariation_add_one M ℱ μ j).measurable measurableSet_Iic)
  · rw [show {ω | k < varianceCapTime M ℱ μ m β ω} = ∅ from by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (varianceCapTime_le M ℱ μ m β ω).trans (not_lt.mp hkm)]
    exact MeasurableSet.empty

private lemma predictableQuadVariation_le_of_le_varianceCapTime (M : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (m : ℕ) {β : ℝ} (hβ : 0 < β) (ω : Ω)
    {r : ℕ} (hr : r ≤ varianceCapTime M ℱ μ m β ω) :
    predictableQuadVariation M ℱ μ r ω ≤ β := by
  classical rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp [predictableQuadVariation_zero, hβ.le]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
    have hjm : j < m := lt_of_lt_of_le (Nat.lt_of_succ_le hr) (varianceCapTime_le M ℱ μ m β ω)
    dsimp only [varianceCapTime] at hr; split_ifs at hr with h
    · exact not_lt.mp fun hlt ↦ Nat.find_min h (Nat.lt_of_succ_le hr) ⟨hjm, hlt⟩
    · exact not_lt.mp fun hlt ↦ h ⟨j, hjm, hlt⟩

private lemma beta_sub_sq_lt_predictableQuadVariation_varianceCapTime (M : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (m : ℕ) {β R : ℝ} (ω : Ω)
    (hω : varianceCapTime M ℱ μ m β ω < m)
    (hv : μ[fun ω' ↦ ‖M (varianceCapTime M ℱ μ m β ω + 1) ω' -
      M (varianceCapTime M ℱ μ m β ω) ω'‖ ^ 2 | ℱ (varianceCapTime M ℱ μ m β ω)] ω ≤ R ^ 2) :
    β - R ^ 2 < predictableQuadVariation M ℱ μ (varianceCapTime M ℱ μ m β ω) ω := by
  classical
  have hlt : β < predictableQuadVariation M ℱ μ (varianceCapTime M ℱ μ m β ω + 1) ω := by
    dsimp only [varianceCapTime] at hω ⊢
    split_ifs at hω ⊢ with h <;> [exact (Nat.find_spec h).2; exact absurd hω (lt_irrefl m)]
  rw [predictableQuadVariation_succ] at hlt; linarith

private lemma sum_indicator_lt_eq_sum_range (σ : Ω → ℕ) (m : ℕ) (hσ : ∀ ω, σ ω ≤ m)
    (f : ℕ → Ω → ℝ) (ω : Ω) :
    (∑ k ∈ Finset.range m, {ω' | k < σ ω'}.indicator (fun ω' ↦ f k ω') ω) =
      ∑ k ∈ Finset.range (σ ω), f k ω := by
  rw [Finset.sum_congr rfl fun k _ ↦ show {ω' | k < σ ω'}.indicator (fun ω' ↦ f k ω') ω =
      if k < σ ω then f k ω else 0 from by by_cases hk : k < σ ω <;> simp [Set.indicator, hk],
    ← Finset.sum_filter, show (Finset.range m).filter (· < σ ω) = Finset.range (σ ω) from by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      exact fun h ↦ lt_of_lt_of_le h (hσ ω)]

private lemma sum_indicator_quadVar_eq (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (σ : Ω → ℕ) (m : ℕ) (hσ : ∀ ω, σ ω ≤ m) (ω : Ω) :
    (∑ k ∈ Finset.range m, {ω' | k < σ ω'}.indicator
        (fun ω' ↦ μ[fun ω'' ↦ ‖M (k + 1) ω'' - M k ω''‖ ^ 2 | ℱ k] ω') ω) =
      predictableQuadVariation M ℱ μ (σ ω) ω := by
  rw [sum_indicator_lt_eq_sum_range σ m hσ, predictableQuadVariation_def]

end VarianceCap

/-! ### Modular Esscher change-of-measure setup for converse Freedman -/

section EsscherSetup

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private def capInc (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (m : ℕ) (β : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  if k < m then {ω' | k < varianceCapTime M ℱ μ m β ω'}.indicator
    (fun ω' ↦ M (k + 1) ω' - M k ω') ω else 0

private def capProc (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (m : ℕ) (β : ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range n, capInc M ℱ μ m β k ω

private def esscherFactor (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (m : ℕ) (β θ : ℝ) (k : ℕ) (ω : Ω) : ℝ := Real.exp (θ * capInc M ℱ μ m β k ω)

private def esscherTilt (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (m : ℕ) (β θ a : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  min (max (μ[esscherFactor M ℱ μ m β θ k | ℱ k] ω) (Real.exp (-a))) (Real.exp a)

private def esscherMart (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (m : ℕ) (β θ a : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ k ∈ Finset.range n, esscherFactor M ℱ μ m β θ k ω / esscherTilt M ℱ μ m β θ a k ω

private def tiltedDrift (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (m : ℕ) (β θ a : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  μ[fun ω' ↦ capInc M ℱ μ m β k ω' * esscherFactor M ℱ μ m β θ k ω' | ℱ k] ω /
    esscherTilt M ℱ μ m β θ a k ω

private def tiltedProc (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (m : ℕ) (β θ a : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  capProc M ℱ μ m β n ω - ∑ k ∈ Finset.range n, tiltedDrift M ℱ μ m β θ a k ω

private lemma capProc_eq_stopped (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (m : ℕ) (β : ℝ) (ω : Ω) :
    capProc M ℱ μ m β m ω = M (varianceCapTime M ℱ μ m β ω) ω - M 0 ω := by
  rw [capProc, Finset.sum_congr rfl fun k hk ↦ show capInc M ℱ μ m β k ω =
      {ω' | k < varianceCapTime M ℱ μ m β ω'}.indicator (fun ω' ↦ M (k + 1) ω' - M k ω') ω from
    by dsimp only [capInc]; exact ite_eq_left (Finset.mem_range.mp hk),
    sum_indicator_lt_eq_sum_range _ m (varianceCapTime_le M ℱ μ m β),
    Finset.sum_range_sub (fun k ↦ M k ω)]

private lemma integrable_sq_martingale_diff [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (m : ℕ) {R : ℝ}
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) {k : ℕ} (hk : k < m) :
    Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) μ := by
  have hm : StronglyMeasurable (fun ω ↦ M (k + 1) ω - M k ω) :=
    ((hM.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
      ((hM.stronglyMeasurable k).mono (ℱ.le k))
  simpa only [Real.norm_eq_abs, sq_abs] using integrable_sq_of_ae_abs_le hm R (hstep k hk)

private lemma capInc_stronglyMeasurable {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (m : ℕ) (β : ℝ) (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (capInc M ℱ μ m β k) := by
  let : MeasurableSpace Ω := ℱ (k + 1)
  by_cases hkm : k < m
  · rw [show capInc M ℱ μ m β k = {ω' | k < varianceCapTime M ℱ μ m β ω'}.indicator
        (fun ω' ↦ M (k + 1) ω' - M k ω') from by ext ω; simp [capInc, hkm]]
    exact ((hM.stronglyMeasurable (k + 1)).sub
      ((hM.stronglyMeasurable k).mono (ℱ.mono (Nat.le_succ k)))).indicator
      (ℱ.mono (Nat.le_succ k) _ (measurableSet_lt_varianceCapTime M ℱ μ m β k))
  · rw [show capInc M ℱ μ m β k = 0 from by ext ω; simp [capInc, hkm]]
    exact stronglyMeasurable_const

private lemma capProc_stronglyAdapted {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (m : ℕ) (β : ℝ) : StronglyAdapted ℱ (capProc M ℱ μ m β) := fun n ↦ by
  induction n with
  | zero =>
    let : MeasurableSpace Ω := ℱ 0
    rw [show capProc M ℱ μ m β 0 = 0 from by ext ω; simp [capProc]]; exact stronglyMeasurable_const
  | succ n ih =>
    rw [show capProc M ℱ μ m β (n + 1) = capProc M ℱ μ m β n + capInc M ℱ μ m β n from by
      ext ω; simp [capProc, Finset.sum_range_succ]]
    exact (ih.mono (ℱ.mono (Nat.le_succ n))).add (capInc_stronglyMeasurable hM m β n)

private lemma capInc_abs_le {M : ℕ → Ω → ℝ}
    (m : ℕ) (β : ℝ) {R : ℝ} (hR : 0 ≤ R) (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R)
    (k : ℕ) : ∀ᵐ ω ∂μ, |capInc M ℱ μ m β k ω| ≤ R := by
  by_cases hkm : k < m
  · filter_upwards [hstep k hkm] with ω hω
    dsimp only [capInc]; rw [ite_eq_left hkm]
    by_cases hkσ : k < varianceCapTime M ℱ μ m β ω <;> simp [Set.indicator, hkσ, hω, hR]
  · exact ae_of_all _ fun ω ↦ by simp [capInc, hkm, hR]

private lemma capInc_integrable [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (m : ℕ) (β : ℝ) {R : ℝ} (hR : 0 ≤ R) (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R)
    (k : ℕ) : Integrable (capInc M ℱ μ m β k) μ :=
  integrable_of_ae_abs_le ((capInc_stronglyMeasurable hM m β k).mono (ℱ.le (k + 1))) R
    (capInc_abs_le m β hR hstep k)

private lemma capInc_condExp_zero [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (m : ℕ) (β : ℝ) (k : ℕ) : μ[capInc M ℱ μ m β k | ℱ k] =ᵐ[μ] 0 := by
  by_cases hkm : k < m
  · have hcond_diff : μ[M (k + 1) - M k | ℱ k] =ᵐ[μ] 0 := by
      have hMk := condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k) (hM.integrable k)
      filter_upwards [condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k),
        hM.condExp_ae_eq (Nat.le_succ k)] with ω h1 h2
      change μ[M (k + 1) - M k | ℱ k] ω = (0 : ℝ); rw [h1, Pi.sub_apply, h2, hMk, sub_self]
    rw [show capInc M ℱ μ m β k = {ω | k < varianceCapTime M ℱ μ m β ω}.indicator
        (M (k + 1) - M k) from by ext ω; simp [capInc, hkm]; rfl]
    filter_upwards [condExp_indicator (μ := μ) ((hM.integrable (k + 1)).sub (hM.integrable k))
      (measurableSet_lt_varianceCapTime M ℱ μ m β k), hcond_diff] with ω hi h0
    have hi' : μ[{ω | k < varianceCapTime M ℱ μ m β ω}.indicator (M (k + 1) - M k) | ℱ k] ω =
        {ω' | k < varianceCapTime M ℱ μ m β ω'}.indicator (μ[M (k + 1) - M k | ℱ k]) ω := hi
    change _ = (0 : ℝ); rw [hi', Set.indicator_apply]; split_ifs <;> [exact h0; rfl]
  · rw [show capInc M ℱ μ m β k = 0 from by ext ω; simp [capInc, hkm], condExp_zero]

private lemma capProc_pqv_le [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (m : ℕ) {R β : ℝ} (hβ : 0 < β) (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) :
    ∀ᵐ ω ∂μ, predictableQuadVariation (capProc M ℱ μ m β) ℱ μ m ω ≤ β := by
  have hstep_v : ∀ k : Fin m,
      μ[fun ω' ↦ ‖capProc M ℱ μ m β (k.val +
          1) ω' - capProc M ℱ μ m β k.val ω'‖ ^ 2 | ℱ k.val] =ᵐ[μ]
        {ω' | k.val < varianceCapTime M ℱ μ m β ω'}.indicator
          (fun ω' ↦ μ[fun ω'' ↦ ‖M (k.val + 1) ω'' - M k.val ω''‖ ^ 2 | ℱ k.val] ω') := fun k ↦ by
    rw [show (fun ω' ↦ ‖capProc M ℱ μ m β (k.val + 1) ω' - capProc M ℱ μ m β k.val ω'‖ ^ 2) =
        {ω' | k.val < varianceCapTime M ℱ μ m β ω'}.indicator
          (fun ω' ↦ ‖M (k.val + 1) ω' - M k.val ω'‖ ^ 2) from by
      ext ω'; rw [show capProc M ℱ μ m β (k.val + 1) ω' - capProc M ℱ μ m β k.val ω' =
        capInc M ℱ μ m β k.val ω' from by simp [capProc, Finset.sum_range_succ]]
      dsimp only [capInc]; rw [ite_eq_left k.isLt]
      by_cases hk : k.val < varianceCapTime M ℱ μ m β ω' <;> simp [Set.indicator, hk]]
    exact condExp_indicator (integrable_sq_martingale_diff hM m hstep k.isLt)
      (measurableSet_lt_varianceCapTime M ℱ μ m β k.val)
  filter_upwards [eventually_all.mpr hstep_v] with ω hω
  have hω' : ∀ k ∈ Finset.range m, μ[fun ω' ↦ ‖capProc M ℱ μ m β (k + 1) ω' -
      capProc M ℱ μ m β k ω'‖ ^ 2 | ℱ k] ω = {ω' | k < varianceCapTime M ℱ μ m β ω'}.indicator
      (fun ω' ↦ μ[fun ω'' ↦ ‖M (k + 1) ω'' - M k ω''‖ ^ 2 | ℱ k] ω') ω := fun k hk ↦
    hω ⟨k, Finset.mem_range.mp hk⟩
  rw [predictableQuadVariation_def, Finset.sum_congr rfl hω',
    sum_indicator_quadVar_eq M ℱ μ (varianceCapTime M ℱ μ m β) m (varianceCapTime_le M ℱ μ m β) ω]
  exact predictableQuadVariation_le_of_le_varianceCapTime M ℱ μ m hβ ω le_rfl

private lemma esscherFactor_stronglyMeasurable {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (m : ℕ) (β θ : ℝ) (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (esscherFactor M ℱ μ m β θ k) :=
  Real.continuous_exp.comp_stronglyMeasurable ((capInc_stronglyMeasurable hM m β k).const_mul θ)

private lemma esscherFactor_bdd {M : ℕ → Ω → ℝ}
    (m : ℕ) (β θ : ℝ) {R : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) (k : ℕ) :
    ∀ᵐ ω ∂μ, Real.exp (-(θ * R)) ≤ esscherFactor M ℱ μ m β θ k ω ∧
      esscherFactor M ℱ μ m β θ k ω ≤ Real.exp (θ * R) :=
  (capInc_abs_le (ℱ := ℱ) m β hR hstep k).mono fun _ hω ↦
    ⟨Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hω).1]),
     Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hω).2])⟩

private lemma esscherFactor_abs_le {M : ℕ → Ω → ℝ}
    (m : ℕ) (β θ : ℝ) {R : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) (k : ℕ) :
    ∀ᵐ ω ∂μ, |esscherFactor M ℱ μ m β θ k ω| ≤ Real.exp (θ * R) :=
  (esscherFactor_bdd (ℱ := ℱ) m β θ hR hθ hstep k).mono fun _ ⟨_, hE⟩ ↦ by
    dsimp only [esscherFactor] at hE ⊢; rwa [abs_of_pos (Real.exp_pos _)]

private lemma esscherFactor_integrable [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (m : ℕ) (β θ : ℝ) {R : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) (k : ℕ) :
    Integrable (esscherFactor M ℱ μ m β θ k) μ :=
  integrable_of_ae_abs_le ((esscherFactor_stronglyMeasurable hM m β θ k).mono (ℱ.le (k + 1)))
    (Real.exp (θ * R)) (esscherFactor_abs_le m β θ hR hθ hstep k)

private lemma capInc_mul_esscherFactor_integrable [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (m : ℕ) (β θ : ℝ) {R : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) (k : ℕ) :
    Integrable (capInc M ℱ μ m β k * esscherFactor M ℱ μ m β θ k) μ :=
  integrable_mul_of_ae_abs_le ((capInc_stronglyMeasurable hM m β k).mono (ℱ.le (k + 1)))
    ((esscherFactor_stronglyMeasurable hM m β θ k).mono (ℱ.le (k + 1))) R (Real.exp (θ * R)) hR
    (capInc_abs_le m β hR hstep k) (esscherFactor_abs_le m β θ hR hθ hstep k)

private lemma esscherTilt_stronglyMeasurable (M : ℕ → Ω → ℝ) (μ : Measure Ω)
    (m : ℕ) (β θ a : ℝ) (k : ℕ) : StronglyMeasurable[ℱ k] (esscherTilt M ℱ μ m β θ a k) := by
  let : MeasurableSpace Ω := ℱ k
  exact ((stronglyMeasurable_condExp (m := ℱ k)).sup stronglyMeasurable_const).inf
    stronglyMeasurable_const

private lemma esscherTilt_bounds (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (m : ℕ) (β θ a : ℝ) (ha : 0 ≤ a) (k : ℕ) (ω : Ω) :
    0 < esscherTilt M ℱ μ m β θ a k ω ∧ Real.exp (-a) ≤ esscherTilt M ℱ μ m β θ a k ω ∧
      esscherTilt M ℱ μ m β θ a k ω ≤ Real.exp a :=
  have h1 : Real.exp (-a) ≤ esscherTilt M ℱ μ m β θ a k ω :=
    le_min (le_max_right _ _) (Real.exp_le_exp.mpr (by linarith))
  ⟨lt_of_lt_of_le (Real.exp_pos (-a)) h1, h1, min_le_right _ _⟩

private lemma esscherTilt_ae_eq [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (m : ℕ) (β θ : ℝ) {R : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) (k : ℕ) :
    esscherTilt M ℱ μ m β θ (θ * R) k =ᵐ[μ] μ[esscherFactor M ℱ μ m β θ k | ℱ k] := by
  have hEk := esscherFactor_integrable hM m β θ hR hθ hstep k
  have hbdd := esscherFactor_bdd (ℱ := ℱ) m β θ hR hθ hstep k
  filter_upwards [condExp_mono (integrable_const _) hEk (hbdd.mono fun _ h ↦ h.1),
    condExp_mono hEk (integrable_const _) (hbdd.mono fun _ h ↦ h.2)] with ω hl hu
  rw [condExp_const (μ := μ) (ℱ.le k)] at hl hu
  simp only [esscherTilt, max_eq_left hl, min_eq_left hu]

private lemma esscherTilt_ge_one_ae [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (m : ℕ) (β θ : ℝ) {R : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) (k : ℕ) :
    ∀ᵐ ω ∂μ, 1 ≤ esscherTilt M ℱ μ m β θ (θ * R) k ω := by
  have hΔ := capInc_integrable hM m β hR hstep k
  have hle := condExp_affine_le (ℱ.le k) hΔ hΔ (esscherFactor_integrable hM m β θ hR hθ hstep k)
    1 θ 0 (ae_of_all _ fun ω ↦ by
      simp only [zero_mul, add_zero]; dsimp only [esscherFactor]
      linarith [Real.add_one_le_exp (θ * capInc M ℱ μ m β k ω)])
  filter_upwards [esscherTilt_ae_eq hM m β θ hR hθ hstep k, hle,
    capInc_condExp_zero hM m β k] with ω hψ h1 h0
  rw [h0, Pi.zero_apply, mul_zero, zero_mul, add_zero, add_zero, ← hψ] at h1; exact h1

private lemma esscherMart_stronglyAdapted {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (m : ℕ) (β θ a : ℝ) : StronglyAdapted ℱ (esscherMart M ℱ μ m β θ a) := fun n ↦ by
  induction n with
  | zero =>
    let : MeasurableSpace Ω := ℱ 0
    rw [show esscherMart M ℱ μ m β θ a 0 = 1 from by ext ω; simp [esscherMart]]
    exact stronglyMeasurable_const
  | succ n ih =>
    rw [show esscherMart M ℱ μ m β θ a (n + 1) = fun ω ↦ esscherMart M ℱ μ m β θ a n ω *
        (esscherFactor M ℱ μ m β θ n ω / esscherTilt M ℱ μ m β θ a n ω) from by
      ext ω; simp only [esscherMart, Finset.prod_range_succ]]
    exact (ih.mono (ℱ.mono (Nat.le_succ n))).mul ((esscherFactor_stronglyMeasurable hM m β θ n).div
      ((esscherTilt_stronglyMeasurable M μ m β θ a n).mono (ℱ.mono (Nat.le_succ n))))

private lemma esscherMart_pos (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (m : ℕ) (β θ a : ℝ) (ha : 0 ≤ a) (n : ℕ) (ω : Ω) : 0 < esscherMart M ℱ μ m β θ a n ω :=
  Finset.prod_pos fun k _ ↦ div_pos (Real.exp_pos _) (esscherTilt_bounds M ℱ μ m β θ a ha k ω).1

private lemma esscherMart_abs_le {M : ℕ → Ω → ℝ}
    (m : ℕ) (β θ : ℝ) {R : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) (n : ℕ) :
    ∀ᵐ ω ∂μ, |esscherMart M ℱ μ m β θ (θ * R) n ω| ≤ Real.exp (n * (2 * (θ * R))) := by
  have ha0 : 0 ≤ θ * R := mul_nonneg hθ hR
  induction n with
  | zero => exact ae_of_all _ fun ω ↦ by simp [esscherMart]
  | succ n ih =>
    filter_upwards [ih, esscherFactor_bdd (ℱ := ℱ) m β θ hR hθ hstep n] with ω hZn ⟨_, hE⟩
    have hfac : esscherFactor M ℱ μ m β θ n ω / esscherTilt M ℱ μ m β θ (θ * R) n ω ≤
        Real.exp (2 * (θ * R)) := (div_le_div₀ (Real.exp_pos _).le hE (Real.exp_pos _)
      (esscherTilt_bounds M ℱ μ m β θ (θ * R) ha0 n ω).2.1).trans_eq
      (by rw [← Real.exp_sub, sub_neg_eq_add, two_mul])
    rw [abs_of_pos (esscherMart_pos M ℱ μ m β θ (θ * R) ha0 (n + 1) ω),
      show esscherMart M ℱ μ m β θ (θ * R) (n + 1) ω = esscherMart M ℱ μ m β θ (θ * R) n ω *
        (esscherFactor M ℱ μ m β θ n ω / esscherTilt M ℱ μ m β θ (θ * R) n ω) from by
          simp only [esscherMart, Finset.prod_range_succ],
      show ((n + 1 : ℕ) : ℝ) * (2 * (θ * R)) = n * (2 * (θ * R)) + 2 * (θ * R) by push_cast; ring,
      Real.exp_add]
    exact mul_le_mul ((abs_of_pos (esscherMart_pos M ℱ μ m β θ (θ * R) ha0 n ω)) ▸ hZn) hfac
      (div_nonneg (Real.exp_pos _).le (esscherTilt_bounds M ℱ μ m β θ (θ * R) ha0 n ω).1.le)
      (Real.exp_pos _).le

private lemma esscherMart_integrable [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (m : ℕ) (β θ : ℝ) {R : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) (n : ℕ) :
    Integrable (esscherMart M ℱ μ m β θ (θ * R) n) μ :=
  integrable_of_ae_abs_le ((esscherMart_stronglyAdapted hM m β θ (θ * R) n).mono (ℱ.le n))
    (Real.exp (n * (2 * (θ * R)))) (esscherMart_abs_le m β θ hR hθ hstep n)

private lemma esscherMart_martingale [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (m : ℕ) (β θ : ℝ) {R : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) :
    Martingale (esscherMart M ℱ μ m β θ (θ * R)) ℱ μ := by
  have ha0 : 0 ≤ θ * R := mul_nonneg hθ hR
  refine martingale_nat (esscherMart_stronglyAdapted hM m β θ (θ * R))
    (esscherMart_integrable hM m β θ hR hθ hstep) fun k ↦ ?_
  have hsplit : esscherMart M ℱ μ m β θ (θ * R) (k + 1) = (esscherMart M ℱ μ m β θ (θ * R) k /
      esscherTilt M ℱ μ m β θ (θ * R) k) * esscherFactor M ℱ μ m β θ k := by
    ext ω; simp [esscherMart, Finset.prod_range_succ]; ring
  rw [hsplit]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left
      ((esscherMart_stronglyAdapted hM m β θ (θ * R) k).div
        (esscherTilt_stronglyMeasurable M μ m β θ (θ * R) k))
      (hsplit ▸ esscherMart_integrable hM m β θ hR hθ hstep (k + 1))
      (esscherFactor_integrable hM m β θ hR hθ hstep k),
    esscherTilt_ae_eq hM m β θ hR hθ hstep k] with ω hp hψ
  rw [hp, Pi.mul_apply, Pi.div_apply, ← hψ]
  exact (div_mul_cancel₀ _ (esscherTilt_bounds M ℱ μ m β θ (θ * R) ha0 k ω).1.ne').symm

private lemma esscherMart_eq_exp (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (m : ℕ) (β θ a : ℝ) (ha : 0 ≤ a) (n : ℕ) (ω : Ω) :
    esscherMart M ℱ μ m β θ a n ω = Real.exp (θ * capProc M ℱ μ m β n ω -
      ∑ k ∈ Finset.range n, Real.log (esscherTilt M ℱ μ m β θ a k ω)) := by
  induction n with
  | zero => simp [esscherMart, capProc]
  | succ n ih =>
    rw [show esscherMart M ℱ μ m β θ a (n + 1) ω = esscherMart M ℱ μ m β θ a n ω *
        (esscherFactor M ℱ μ m β θ n ω / esscherTilt M ℱ μ m β θ a n ω) from by
      simp only [esscherMart, Finset.prod_range_succ], ih,
      show esscherFactor M ℱ μ m β θ n ω / esscherTilt M ℱ μ m β θ a n ω = Real.exp
          (θ * capInc M ℱ μ m β n ω - Real.log (esscherTilt M ℱ μ m β θ a n ω)) from by
        dsimp only [esscherFactor]
        rw [Real.exp_sub, Real.exp_log (esscherTilt_bounds M ℱ μ m β θ a ha n ω).1], ← Real.exp_add]
    congr 1; simp [capProc, Finset.sum_range_succ]; ring

private lemma esscherMeasure_prob_and_condExp [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (m : ℕ) (β θ : ℝ) {R : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) :
    let w : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (esscherMart M ℱ μ m β θ (θ * R) m ω)
    Measurable w ∧ IsProbabilityMeasure (μ.withDensity w) ∧
      ∀ k, esscherMart M ℱ μ m β θ (θ * R) k =ᵐ[μ] μ[fun ω ↦ (w ω).toReal | ℱ k] := by
  have ha0 : 0 ≤ θ * R := mul_nonneg hθ hR; let Z := esscherMart M ℱ μ m β θ (θ * R)
  let w : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Z m ω)
  have hZ_mg := esscherMart_martingale hM m β θ hR hθ hstep
  have hZm_int1 : ∫ ω, Z m ω ∂μ = 1 := by
    have h := hZ_mg.setIntegral_eq (Nat.zero_le m) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h
    change ∫ ω, Z 0 ω ∂μ = ∫ ω, Z m ω ∂μ at h
    rw [show Z 0 = fun _ ↦ (1 : ℝ) from by ext ω; simp [Z, esscherMart],
      integral_const, probReal_univ, smul_eq_mul, mul_one] at h; exact h.symm
  refine ⟨ENNReal.continuous_ofReal.measurable.comp
      ((hZ_mg.stronglyMeasurable m).mono (ℱ.le m)).measurable, ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hZ_mg.integrable m)
        (ae_of_all _ fun ω ↦ (esscherMart_pos M ℱ μ m β θ (θ * R) ha0 m ω).le),
      hZm_int1, ENNReal.ofReal_one]⟩, fun k ↦ ?_⟩
  change Z k =ᵐ[μ] μ[fun ω ↦ (w ω).toReal | ℱ k]
  rw [show (fun ω ↦ (w ω).toReal) = Z m from by
    ext ω; exact ENNReal.toReal_ofReal (esscherMart_pos M ℱ μ m β θ (θ * R) ha0 m ω).le]
  by_cases hkm : k ≤ m
  · exact (hZ_mg.condExp_ae_eq hkm).symm
  · have hmk : m ≤ k := le_of_not_ge hkm
    have hZk_eq : Z k = Z m := by
      ext ω; refine (Finset.prod_subset (Finset.range_mono hmk) fun j _ hjm ↦ ?_).symm
      have hΔ0 : capInc M ℱ μ m β j = 0 := by
        ext ω'; simp [capInc, show ¬ j < m by simpa [Finset.mem_range] using hjm]
      have hE1 : esscherFactor M ℱ μ m β θ j = fun _ ↦ (1 : ℝ) := by
        ext ω'; simp [esscherFactor, hΔ0]
      have hce1 : μ[esscherFactor M ℱ μ m β θ j | ℱ j] ω = 1 := by
        rw [hE1, condExp_const (μ := μ) (ℱ.le j)]
      rw [show esscherTilt M ℱ μ m β θ (θ * R) j ω = 1 from by
        rw [esscherTilt, hce1, max_eq_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha0)),
          min_eq_left (Real.one_le_exp ha0)]]; simp [hE1]
    rw [hZk_eq]; exact (condExp_of_stronglyMeasurable (ℱ.le k)
      ((hZ_mg.stronglyMeasurable m).mono (ℱ.mono hmk)) (hZ_mg.integrable m)).eventuallyEq.symm

private lemma tiltedDrift_stronglyMeasurable (M : ℕ → Ω → ℝ) (μ : Measure Ω)
    (m : ℕ) (β θ a : ℝ) (k : ℕ) : StronglyMeasurable[ℱ k] (tiltedDrift M ℱ μ m β θ a k) :=
  stronglyMeasurable_condExp.div (esscherTilt_stronglyMeasurable M μ m β θ a k)

private lemma tiltedDrift_abs_le [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (m : ℕ) (β θ : ℝ) {R : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) (k : ℕ) :
    ∀ᵐ ω ∂μ, |tiltedDrift M ℱ μ m β θ (θ * R) k ω| ≤ R := by
  have ha0 : 0 ≤ θ * R := mul_nonneg hθ hR
  have hEk := esscherFactor_integrable hM m β θ hR hθ hstep k
  have hΔE_int := capInc_mul_esscherFactor_integrable hM m β θ hR hθ hstep k
  have hΔ_bdd := capInc_abs_le (ℱ := ℱ) m β hR hstep k
  filter_upwards [condExp_mono (m := ℱ k) (hEk.smul (-R)) hΔE_int
      (hΔ_bdd.mono fun _ h ↦ mul_le_mul_of_nonneg_right (abs_le.mp h).1 (Real.exp_pos _).le),
    condExp_mono (m := ℱ k) hΔE_int (hEk.smul R)
      (hΔ_bdd.mono fun _ h ↦ mul_le_mul_of_nonneg_right (abs_le.mp h).2 (Real.exp_pos _).le),
    condExp_smul (-R) (esscherFactor M ℱ μ m β θ k) (ℱ k),
    condExp_smul R (esscherFactor M ℱ μ m β θ k) (ℱ k),
    esscherTilt_ae_eq hM m β θ hR hθ hstep k] with ω h1 h2 hs1 hs2 hψ
  rw [hs1, Pi.smul_apply, smul_eq_mul, ← hψ] at h1
  rw [hs2, Pi.smul_apply, smul_eq_mul, ← hψ] at h2
  exact abs_le.mpr ⟨(le_div_iff₀ (esscherTilt_bounds M ℱ μ m β θ (θ * R) ha0 k ω).1).mpr h1,
    (div_le_iff₀ (esscherTilt_bounds M ℱ μ m β θ (θ * R) ha0 k ω).1).mpr h2⟩

private lemma tiltedProc_stronglyAdapted {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (m : ℕ) (β θ a : ℝ) : StronglyAdapted ℱ (tiltedProc M ℱ μ m β θ a) := fun n ↦ by
  have hsum : StronglyMeasurable[ℱ n]
      (fun ω ↦ ∑ k ∈ Finset.range n, tiltedDrift M ℱ μ m β θ a k ω) := by
    induction n with
    | zero => let : MeasurableSpace Ω := ℱ 0; simpa using stronglyMeasurable_const
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact (ih.mono (ℱ.mono (Nat.le_succ n))).add
        ((tiltedDrift_stronglyMeasurable M μ m β θ a n).mono (ℱ.mono (Nat.le_succ n)))
  exact (capProc_stronglyAdapted hM m β n).sub hsum

private lemma tiltedProc_step_abs_le [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (m : ℕ) (β θ : ℝ) {R : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) (k : ℕ) :
    ∀ᵐ ω ∂μ, |tiltedProc M ℱ μ m β θ (θ * R) (k + 1) ω -
      tiltedProc M ℱ μ m β θ (θ * R) k ω| ≤ 2 * R := by
  filter_upwards [capInc_abs_le (ℱ := ℱ) m β hR hstep k,
    tiltedDrift_abs_le hM m β θ hR hθ hstep k] with ω h1 h2
  rw [show tiltedProc M ℱ μ m β θ (θ * R) (k + 1) ω - tiltedProc M ℱ μ m β θ (θ * R) k ω =
      capInc M ℱ μ m β k ω - tiltedDrift M ℱ μ m β θ (θ * R) k ω from by
    simp [tiltedProc, capProc, Finset.sum_range_succ]; ring]
  exact (abs_sub _ _).trans (by linarith)

private lemma tiltedProc_abs_le [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (m : ℕ) (β θ : ℝ) {R : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) (n : ℕ) :
    ∀ᵐ ω ∂μ, |tiltedProc M ℱ μ m β θ (θ * R) n ω| ≤ n * (2 * R) := by
  induction n with
  | zero => exact ae_of_all _ fun ω ↦ by simp [tiltedProc, capProc]
  | succ k ih =>
    filter_upwards [ih, tiltedProc_step_abs_le hM m β θ hR hθ hstep k] with ω h1 h2
    have had := abs_add_le (tiltedProc M ℱ μ m β θ (θ * R) k ω)
      (tiltedProc M ℱ μ m β θ (θ * R) (k + 1) ω - tiltedProc M ℱ μ m β θ (θ * R) k ω)
    rw [add_sub_cancel] at had; push_cast; linarith

private lemma tiltedProc_martingale [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (m : ℕ) (β θ : ℝ) {R : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) :
    let w : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (esscherMart M ℱ μ m β θ (θ * R) m ω)
    Martingale (tiltedProc M ℱ μ m β θ (θ * R)) ℱ (μ.withDensity w) := by
  let a := θ * R; have ha0 : 0 ≤ a := mul_nonneg hθ hR
  let Z := esscherMart M ℱ μ m β θ a; let Y := tiltedProc M ℱ μ m β θ a
  let w : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Z m ω); let Q := μ.withDensity w
  obtain ⟨hw_meas, _, hZm_cond⟩ := esscherMeasure_prob_and_condExp hM m β θ hR hθ hstep
  have hQ_ac : Q ≪ μ := withDensity_absolutelyContinuous μ w
  have hY_sm := tiltedProc_stronglyAdapted hM m β θ a
  have hY_int_Q : ∀ n, Integrable (Y n) Q := fun n ↦
    integrable_of_ae_abs_le ((hY_sm n).mono (ℱ.le n)) (n * (2 * R))
      (hQ_ac.ae_le (tiltedProc_abs_le hM m β θ hR hθ hstep n))
  rw [hY_sm.martingale_withDensity_iff_of_ae_eq_condExp hw_meas.aemeasurable hY_int_Q
    (esscherMart_stronglyAdapted hM m β θ a) hZm_cond]
  have hZ_mg := esscherMart_martingale hM m β θ hR hθ hstep
  have hZY_int : ∀ n, Integrable (fun ω ↦ Z n ω * Y n ω) μ := fun n ↦
    integrable_mul_of_ae_abs_le ((hZ_mg.stronglyMeasurable n).mono (ℱ.le n))
      ((hY_sm n).mono (ℱ.le n)) (Real.exp (n * (2 * a))) (n * (2 * R)) (Real.exp_pos _).le
      (esscherMart_abs_le m β θ hR hθ hstep n) (tiltedProc_abs_le hM m β θ hR hθ hstep n)
  refine martingale_nat (fun n ↦ (hZ_mg.stronglyMeasurable n).mul (hY_sm n))
    (by simpa only [smul_eq_mul] using hZY_int) fun k ↦ ?_
  simp only [smul_eq_mul]
  let E_k := esscherFactor M ℱ μ m β θ k; let ψ := esscherTilt M ℱ μ m β θ a k
  let c_k : Ω → ℝ := fun ω ↦ Z k ω / ψ ω; let μ_k := tiltedDrift M ℱ μ m β θ a k
  let t2g : Ω → ℝ := capInc M ℱ μ m β k * E_k
  have hc_sm : StronglyMeasurable[ℱ k] c_k :=
    (hZ_mg.stronglyMeasurable k).div (esscherTilt_stronglyMeasurable M μ m β θ a k)
  have hc_bdd : ∀ᵐ ω ∂μ, |c_k ω| ≤ Real.exp (k * (2 * a) + a) := by
    filter_upwards [esscherMart_abs_le (ℱ := ℱ) m β θ hR hθ hstep k] with ω hZω
    rw [abs_of_pos (esscherMart_pos M ℱ μ m β θ a ha0 k ω)] at hZω
    rw [abs_of_pos (div_pos (esscherMart_pos M ℱ μ m β θ a ha0 k ω)
      (esscherTilt_bounds M ℱ μ m β θ a ha0 k ω).1)]
    exact ((div_le_div₀ (Real.exp_pos _).le hZω (Real.exp_pos _)
      (esscherTilt_bounds M ℱ μ m β θ a ha0 k ω).2.1)).trans_eq
      (by rw [← Real.exp_sub, sub_neg_eq_add])
  have hEk_bdd := esscherFactor_abs_le (ℱ := ℱ) m β θ hR hθ hstep k
  have hEk_sm := (esscherFactor_stronglyMeasurable hM m β θ k).mono (ℱ.le (k + 1))
  have hμ_sm := tiltedDrift_stronglyMeasurable (ℱ := ℱ) M μ m β θ a k
  have h1_int : Integrable (Y k * Z (k + 1)) μ := integrable_mul_of_ae_abs_le
    ((hY_sm k).mono (ℱ.le k)) ((hZ_mg.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1)))
    (k * (2 * R)) (Real.exp (((k + 1 : ℕ) : ℝ) * (2 * a))) (by positivity)
    (tiltedProc_abs_le hM m β θ hR hθ hstep k) (esscherMart_abs_le m β θ hR hθ hstep (k + 1))
  have h2_int : Integrable (c_k * t2g) μ := integrable_mul_of_ae_abs_le (hc_sm.mono (ℱ.le k))
    (((capInc_stronglyMeasurable hM m β k).mono (ℱ.le (k + 1))).mul hEk_sm)
    (Real.exp (k * (2 * a) + a)) (R * Real.exp a) (Real.exp_pos _).le hc_bdd
    (by filter_upwards [capInc_abs_le (ℱ := ℱ) m β hR hstep k, hEk_bdd] with ω h1 h2
        simpa [t2g, abs_mul] using mul_le_mul h1 h2 (abs_nonneg _) hR)
  have h3_int : Integrable ((c_k * μ_k) * E_k) μ := integrable_mul_of_ae_abs_le
    ((hc_sm.mul hμ_sm).mono (ℱ.le k)) hEk_sm (Real.exp (k * (2 * a) + a) * R) (Real.exp a)
    (by positivity) (by
      filter_upwards [hc_bdd, tiltedDrift_abs_le hM m β θ hR hθ hstep k] with ω h1 h2
      simpa [abs_mul] using mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le) hEk_bdd
  have hsplit : (fun ω ↦ Z (k + 1) ω * Y (k + 1) ω) =
      (Y k * Z (k + 1) + c_k * t2g) - (c_k * μ_k) * E_k := by
    ext ω; have hZs : Z (k + 1) ω = c_k ω * E_k ω := by
      simp [Z, c_k, E_k, ψ, esscherMart, Finset.prod_range_succ]; ring
    have hYs : Y (k + 1) ω = Y k ω + (capInc M ℱ μ m β k ω - μ_k ω) := by
      simp [Y, μ_k, tiltedProc, capProc, Finset.sum_range_succ]; ring
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, t2g, hZs, hYs]; ring
  rw [hsplit]
  filter_upwards [condExp_sub (h1_int.add h2_int) h3_int (ℱ k), condExp_add h1_int h2_int (ℱ k),
    condExp_mul_of_stronglyMeasurable_left (hY_sm k) h1_int (hZ_mg.integrable (k + 1)),
    condExp_mul_of_stronglyMeasurable_left hc_sm h2_int
      (capInc_mul_esscherFactor_integrable hM m β θ hR hθ hstep k),
    condExp_mul_of_stronglyMeasurable_left (hc_sm.mul hμ_sm) h3_int
      (esscherFactor_integrable hM m β θ hR hθ hstep k),
    hZ_mg.condExp_ae_eq (Nat.le_succ k), esscherTilt_ae_eq hM m β θ hR hθ hstep k] with
      ω hcs hca h1 h2 h3 hZk hψω
  have hd : μ[t2g | ℱ k] ω = μ_k ω * ψ ω :=
    (div_mul_cancel₀ _ (esscherTilt_bounds M ℱ μ m β θ a ha0 k ω).1.ne').symm
  rw [hcs, Pi.sub_apply, hca, Pi.add_apply, h1, h2, h3, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
    show μ[Z (k + 1) | ℱ k] ω = Z k ω from hZk,
    show μ[E_k | ℱ k] ω = ψ ω from (hψω : ψ ω = μ[E_k | ℱ k] ω).symm, hd]
  change Z k ω * Y k ω = Y k ω * Z k ω + c_k ω * (μ_k ω * ψ ω) - c_k ω * μ_k ω * ψ ω; ring

private lemma tiltedProc_pqv_step_le [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (m : ℕ) (β θ : ℝ) {R : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) {k : ℕ} (hkm : k < m) :
    let a := θ * R
    let Q := μ.withDensity (fun ω ↦ ENNReal.ofReal (esscherMart M ℱ μ m β θ a m ω))
    Q[fun ω' ↦ ‖tiltedProc M ℱ μ m β θ a (k + 1) ω' - tiltedProc M ℱ μ m β θ a k ω'‖ ^ 2 |
        ℱ k] ≤ᵐ[Q]
      fun ω ↦ Real.exp a * μ[fun ω' ↦ ‖capInc M ℱ μ m β k ω'‖ ^ 2 | ℱ k] ω := by
  dsimp only; let a := θ * R; have ha0 : 0 ≤ a := mul_nonneg hθ hR
  let Z := esscherMart M ℱ μ m β θ a; let w : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Z m ω)
  let Q := μ.withDensity w; let E_k := esscherFactor M ℱ μ m β θ k
  let ψ := esscherTilt M ℱ μ m β θ a k; let μ_k := tiltedDrift M ℱ μ m β θ a k
  let f : Ω → ℝ := fun ω ↦ (capInc M ℱ μ m β k ω - μ_k ω) ^ 2
  obtain ⟨hw_meas, _, hZm_cond⟩ := esscherMeasure_prob_and_condExp hM m β θ hR hθ hstep
  have hQ_ac : Q ≪ μ := withDensity_absolutelyContinuous μ w
  have hZ_mg := esscherMart_martingale hM m β θ hR hθ hstep
  rw [show (fun ω ↦ ‖tiltedProc M ℱ μ m β θ a (k + 1) ω -
      tiltedProc M ℱ μ m β θ a k ω‖ ^ 2) = f from by
    ext ω; rw [show tiltedProc M ℱ μ m β θ a (k + 1) ω - tiltedProc M ℱ μ m β θ a k ω =
      capInc M ℱ μ m β k ω - μ_k ω from by
        simp [tiltedProc, capProc, μ_k, Finset.sum_range_succ]; ring]
    simp [f, Real.norm_eq_abs, sq_abs]]
  have hf_sm : StronglyMeasurable[ℱ (k + 1)] f := ((capInc_stronglyMeasurable hM m β k).sub
    ((tiltedDrift_stronglyMeasurable M μ m β θ a k).mono (ℱ.mono (Nat.le_succ k)))).pow 2
  have hΔ_bdd := capInc_abs_le (ℱ := ℱ) m β hR hstep k
  have hμ_bdd := tiltedDrift_abs_le hM m β θ hR hθ hstep k
  have hsq_le : ∀ {x C : ℝ}, |x| ≤ C → |x ^ 2| ≤ C ^ 2 := fun h ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]; simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hf_bdd_mu : ∀ᵐ ω ∂μ, |f ω| ≤ (2 * R) ^ 2 := by
    filter_upwards [hΔ_bdd, hμ_bdd] with ω h1 h2
    exact hsq_le ((abs_sub _ _).trans (by linarith))
  have hBayes := condExp_withDensity_eq_div (μ := μ) (w := w) (ℱ.le k) hw_meas.aemeasurable
    (integrable_of_ae_abs_le (hf_sm.mono (ℱ.le (k + 1))) ((2 * R) ^ 2) (hQ_ac.ae_le hf_bdd_mu))
  have hEk_bdd := esscherFactor_abs_le (ℱ := ℱ) m β θ hR hθ hstep k
  have hEk_sm := (esscherFactor_stronglyMeasurable hM m β θ k).mono (ℱ.le (k + 1))
  have hΔ_sm := (capInc_stronglyMeasurable hM m β k).mono (ℱ.le (k + 1))
  have htower : μ[fun ω ↦ (w ω).toReal * f ω | ℱ k] =ᵐ[μ]
      (fun ω ↦ (Z k ω / ψ ω) * μ[fun ω' ↦ E_k ω' * f ω' | ℱ k] ω) := by
    rw [show (fun ω ↦ (w ω).toReal * f ω) = fun ω ↦ Z m ω * f ω from by
      ext ω; exact congrArg (· * f ω)
        (ENNReal.toReal_ofReal (esscherMart_pos M ℱ μ m β θ a ha0 m ω).le)]
    have hZm_f_int : Integrable (f * Z m) μ := integrable_mul_of_ae_abs_le
      (hf_sm.mono (ℱ.le (k + 1))) ((hZ_mg.stronglyMeasurable m).mono (ℱ.le m)) ((2 * R) ^ 2)
      (Real.exp (m * (2 * a))) (sq_nonneg _) hf_bdd_mu (esscherMart_abs_le m β θ hR hθ hstep m)
    have hcond1 : μ[fun ω ↦ Z m ω * f ω | ℱ (k + 1)] =ᵐ[μ]
        fun ω ↦ (Z k ω / ψ ω) * (E_k ω * f ω) := by
      rw [show (fun ω ↦ Z m ω * f ω) = f * Z m from by ext ω; simp only [Pi.mul_apply]; ring]
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hf_sm hZm_f_int (hZ_mg.integrable m),
        hZ_mg.condExp_ae_eq (Nat.succ_le_of_lt hkm)] with ω h1 h2
      change μ[Z m | ℱ (k + 1)] ω = Z (k + 1) ω at h2
      rw [h1, Pi.mul_apply, h2, show Z (k + 1) ω = (Z k ω / ψ ω) * E_k ω from by
        simp [Z, ψ, E_k, esscherMart, Finset.prod_range_succ]; ring]; ring
    have hprod_int : Integrable (fun ω ↦ (Z k ω / ψ ω) * (E_k ω * f ω)) μ := by
      rw [show (fun ω ↦ (Z k ω / ψ ω) * (E_k ω * f ω)) = fun ω ↦ Z (k + 1) ω * f ω from by
        ext ω; simp [Z, ψ, E_k, esscherMart, Finset.prod_range_succ]; ring]
      exact integrable_mul_of_ae_abs_le ((hZ_mg.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1)))
        (hf_sm.mono (ℱ.le (k + 1))) (Real.exp (((k + 1 : ℕ) : ℝ) * (2 * a))) ((2 * R) ^ 2)
        (Real.exp_pos _).le (esscherMart_abs_le m β θ hR hθ hstep (k + 1)) hf_bdd_mu
    exact (condExp_condExp_of_le (ℱ.mono (Nat.le_succ k)) (ℱ.le (k + 1))).symm.trans
      ((condExp_congr_ae hcond1).trans (condExp_mul_of_stronglyMeasurable_left
        ((hZ_mg.stronglyMeasurable k).div (esscherTilt_stronglyMeasurable M μ m β θ a k)) hprod_int
        (integrable_mul_of_ae_abs_le hEk_sm (hf_sm.mono (ℱ.le (k + 1))) (Real.exp a)
          ((2 * R) ^ 2) (Real.exp_pos _).le hEk_bdd hf_bdd_mu)))
  let t1 : Ω → ℝ := E_k * fun ω ↦ capInc M ℱ μ m β k ω ^ 2
  have hEΔ2_int : Integrable t1 μ := integrable_mul_of_ae_abs_le hEk_sm (hΔ_sm.pow 2)
    (Real.exp a) (R ^ 2) (Real.exp_pos _).le hEk_bdd (hΔ_bdd.mono fun _ ↦ hsq_le)
  have hEkf_le : μ[fun ω ↦ E_k ω * f ω | ℱ k] ≤ᵐ[μ] μ[t1 | ℱ k] := by
    let t2f : Ω → ℝ := fun ω ↦ -2 * μ_k ω; let t2g : Ω → ℝ := capInc M ℱ μ m β k * E_k
    let t3f : Ω → ℝ := μ_k ^ 2
    have hμ_sm := tiltedDrift_stronglyMeasurable (ℱ := ℱ) M μ m β θ a k
    have ht2_int : Integrable (t2f * t2g) μ := integrable_mul_of_ae_abs_le
      ((hμ_sm.const_mul (-2)).mono (ℱ.le k)) (hΔ_sm.mul hEk_sm) (2 * R) (R * Real.exp a)
      (by positivity)
      (hμ_bdd.mono fun _ h ↦ by simp only [t2f, abs_mul, abs_neg]; norm_num; linarith)
      (by filter_upwards [hΔ_bdd, hEk_bdd] with ω h1 h2
          simpa [t2g, abs_mul] using mul_le_mul h1 h2 (abs_nonneg _) hR)
    have ht3_int : Integrable (t3f * E_k) μ := integrable_mul_of_ae_abs_le
      ((hμ_sm.pow 2).mono (ℱ.le k)) hEk_sm (R ^ 2) (Real.exp a) (sq_nonneg _)
      (hμ_bdd.mono fun _ ↦ hsq_le) hEk_bdd
    rw [show (fun ω ↦ E_k ω * f ω) = (t1 + t2f * t2g) + t3f * E_k from by
      ext ω; simp [f, t1, t2f, t2g, t3f]; ring]
    filter_upwards [condExp_add (hEΔ2_int.add ht2_int) ht3_int (ℱ k),
      condExp_add hEΔ2_int ht2_int (ℱ k), condExp_mul_of_stronglyMeasurable_left
        (hμ_sm.const_mul (-2)) ht2_int (capInc_mul_esscherFactor_integrable hM m β θ hR hθ hstep k),
      condExp_mul_of_stronglyMeasurable_left (hμ_sm.pow 2) ht3_int
        (esscherFactor_integrable hM m β θ hR hθ hstep k),
      esscherTilt_ae_eq hM m β θ hR hθ hstep k] with ω h1 h2 hs2 hs3 hψ
    rw [h1, Pi.add_apply, h2, Pi.add_apply, hs2, hs3, Pi.mul_apply, Pi.mul_apply, ← hψ,
      show μ[t2g | ℱ k] ω = μ_k ω * ψ ω from
        (div_mul_cancel₀ _ (esscherTilt_bounds M ℱ μ m β θ a ha0 k ω).1.ne').symm]
    change μ[t1 | ℱ k] ω + (-2 * μ_k ω) * (μ_k ω * ψ ω) + μ_k ω ^ 2 * ψ ω ≤ μ[t1 | ℱ k] ω
    linarith [mul_nonneg (sq_nonneg (μ_k ω)) (esscherTilt_bounds M ℱ μ m β θ a ha0 k ω).1.le]
  have hEΔ2_le : μ[t1 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ Real.exp a * μ[fun ω' ↦ ‖capInc M ℱ μ m β k ω'‖ ^ 2 | ℱ k] ω := by
    have hΔ2_int : Integrable (fun ω ↦ ‖capInc M ℱ μ m β k ω‖ ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using integrable_sq_of_ae_abs_le hΔ_sm R hΔ_bdd
    filter_upwards [condExp_mono (m := ℱ k) hEΔ2_int (hΔ2_int.smul (Real.exp a))
        (hEk_bdd.mono fun ω hE ↦ by
          dsimp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, t1, E_k, a] at hE ⊢
          rw [Real.norm_eq_abs, sq_abs]
          exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hE) (sq_nonneg _)),
      condExp_smul (Real.exp a) (fun ω ↦ ‖capInc M ℱ μ m β k ω‖ ^ 2) (ℱ k)] with ω h1 h2
    rwa [h2, Pi.smul_apply, smul_eq_mul] at h1
  filter_upwards [hBayes, hQ_ac.ae_le htower, hQ_ac.ae_le (hZm_cond k), hQ_ac.ae_le hEkf_le,
    hQ_ac.ae_le hEΔ2_le, hQ_ac.ae_le (esscherTilt_ge_one_ae hM m β θ hR hθ hstep k),
    hQ_ac.ae_le (condExp_nonneg (μ := μ) (m := ℱ k)
      (ae_of_all _ fun ω' ↦ sq_nonneg ‖capInc M ℱ μ m β k ω'‖))]
    with ω hb ht hz hf1 hf2 hψ1 hvn
  change 0 ≤ μ[fun ω' ↦ ‖capInc M ℱ μ m β k ω'‖ ^ 2 | ℱ k] ω at hvn
  dsimp only [Z, ψ, a] at hb ht ⊢; rw [hb, ht, ← hz, show
    (esscherMart M ℱ μ m β θ (θ * R) k ω / esscherTilt M ℱ μ m β θ (θ * R) k ω *
      μ[fun ω' ↦ E_k ω' * f ω' | ℱ k] ω) / esscherMart M ℱ μ m β θ (θ * R) k ω =
    μ[fun ω' ↦ E_k ω' * f ω' | ℱ k] ω / esscherTilt M ℱ μ m β θ (θ * R) k ω from by
      have hne := (esscherMart_pos M ℱ μ m β θ (θ * R) ha0 k ω).ne'; field_simp [hne]]
  exact (div_le_div_of_nonneg_right (hf1.trans hf2)
    (esscherTilt_bounds M ℱ μ m β θ a ha0 k ω).1.le).trans
    (div_le_self (mul_nonneg (Real.exp_pos _).le hvn) hψ1)

private lemma tiltedProc_pqv_le [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (m : ℕ) (β θ : ℝ) {R : ℝ} (hR : 0 ≤ R) (hβ : 0 < β) (hθ : 0 ≤ θ)
    (ha_le : θ * R ≤ 1 / 6) (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) (n : ℕ) :
    let a := θ * R
    let Q := μ.withDensity (fun ω ↦ ENNReal.ofReal (esscherMart M ℱ μ m β θ a m ω))
    ∀ᵐ ω ∂Q, predictableQuadVariation (tiltedProc M ℱ μ m β θ a) ℱ Q n ω ≤ (6 / 5 : ℝ) * β := by
  let a := θ * R; let w : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (esscherMart M ℱ μ m β θ a m ω)
  let Q := μ.withDensity w; have hQ_ac : Q ≪ μ := withDensity_absolutelyContinuous μ w
  have hsplit_le : ∀ k : ℕ, Q[fun ω' ↦ ‖tiltedProc M ℱ μ m β θ a (k + 1) ω' -
      tiltedProc M ℱ μ m β θ a k ω'‖ ^ 2 | ℱ k] ≤ᵐ[Q]
      fun ω ↦ Real.exp a * μ[fun ω' ↦ ‖capInc M ℱ μ m β k ω'‖ ^ 2 | ℱ k] ω := fun k ↦ by
    by_cases hkm : k < m
    · exact tiltedProc_pqv_step_le hM m β θ hR hθ hstep hkm
    · have hΔ0 : capInc M ℱ μ m β k = 0 := by ext ω'; simp [capInc, hkm]
      rw [show (fun ω' ↦ ‖tiltedProc M ℱ μ m β θ a (k + 1) ω' -
          tiltedProc M ℱ μ m β θ a k ω'‖ ^ 2) = 0 from by
        ext ω'; simp [tiltedProc, capProc, tiltedDrift, Finset.sum_range_succ, hΔ0],
        show (fun ω' ↦ ‖capInc M ℱ μ m β k ω'‖ ^ 2) = 0 from by ext ω'; simp [hΔ0],
        condExp_zero, condExp_zero]
      exact ae_of_all _ fun _ ↦ by simp
  have hΔN_eq : ∀ k : ℕ, (fun ω' ↦ ‖capProc M ℱ μ m β (k + 1) ω' -
      capProc M ℱ μ m β k ω'‖ ^ 2) = fun ω' ↦ ‖capInc M ℱ μ m β k ω'‖ ^ 2 := fun k ↦ by
    ext ω'; simp [capProc, Finset.sum_range_succ]
  filter_upwards [eventually_all.mpr (fun k : Fin (max n m) ↦ hsplit_le k.val),
    hQ_ac.ae_le (capProc_pqv_le hM m hβ hstep),
    hQ_ac.ae_le (ae_monotone_predictableQuadVariation (capProc M ℱ μ m β) ℱ μ)] with ω hω hNm hmono
  rw [predictableQuadVariation_def]
  calc ∑ k ∈ Finset.range n, Q[fun ω' ↦ ‖tiltedProc M ℱ μ m β θ a (k + 1) ω' -
          tiltedProc M ℱ μ m β θ a k ω'‖ ^ 2 | ℱ k] ω
      ≤ ∑ k ∈ Finset.range n, Real.exp a * μ[fun ω' ↦ ‖capInc M ℱ μ m β k ω'‖ ^ 2 | ℱ k] ω :=
        Finset.sum_le_sum fun k hk ↦
          hω ⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) (le_max_left _ _)⟩
    _ = Real.exp a * predictableQuadVariation (capProc M ℱ μ m β) ℱ μ n ω := by
        rw [← Finset.mul_sum, predictableQuadVariation_def]
        exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [hΔN_eq k])
    _ ≤ Real.exp a * predictableQuadVariation (capProc M ℱ μ m β) ℱ μ m ω := by
        gcongr; refine (hmono (le_max_left n m)).trans_eq ?_
        dsimp only; rw [predictableQuadVariation_def, predictableQuadVariation_def]
        refine (Finset.sum_subset (Finset.range_mono (le_max_right n m)) fun k _ hk ↦ ?_).symm
        have hkm : m ≤ k := by simpa [Finset.mem_range] using hk
        rw [show (fun ω' ↦ ‖capProc M ℱ μ m β (k + 1) ω' - capProc M ℱ μ m β k ω'‖ ^ 2) = 0 from by
          rw [hΔN_eq]; ext ω'; simp [capInc, show ¬ k < m by omega], condExp_zero]; rfl
    _ ≤ (6 / 5 : ℝ) * β := mul_le_mul (exp_le_six_fifths (mul_nonneg hθ hR) ha_le) hNm (by
        rw [← predictableQuadVariation_zero (capProc M ℱ μ m β) ℱ μ ω]; exact hmono (Nat.zero_le m))
        (by norm_num)

private lemma esscher_step_bounds [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (m : ℕ) (β θ : ℝ) {R δ : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ha_δ : θ * R ≤ δ / 6)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) {k : ℕ} (hkm : k < m) :
    let v : Ω → ℝ := fun ω ↦ μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω
    let v₀ : Ω → ℝ := {ω' | k < varianceCapTime M ℱ μ m β ω'}.indicator v
    ∀ᵐ ω ∂μ, v ω ≤ R ^ 2 ∧ 0 ≤ v₀ ω ∧
      (1 - δ / 9) * θ * v₀ ω ≤ tiltedDrift M ℱ μ m β θ (θ * R) k ω ∧
      tiltedDrift M ℱ μ m β θ (θ * R) k ω ≤ (1 + δ / 11) * θ * v₀ ω ∧
      (1 - δ / 14) * (θ ^ 2 / 2) * v₀ ω ≤ Real.log (esscherTilt M ℱ μ m β θ (θ * R) k ω) := by
  let a := θ * R; have ha0 : 0 ≤ a := mul_nonneg hθ hR; have ha_le : a ≤ 1 / 6 := by linarith
  let E_k := esscherFactor M ℱ μ m β θ k; let ψ := esscherTilt M ℱ μ m β θ a k
  let d_k : Ω → ℝ := fun ω ↦ μ[fun ω' ↦ capInc M ℱ μ m β k ω' * E_k ω' | ℱ k] ω
  let v : Ω → ℝ := fun ω ↦ μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω
  let v₀ : Ω → ℝ := {ω' | k < varianceCapTime M ℱ μ m β ω'}.indicator v
  have hΔ_bdd := capInc_abs_le (ℱ := ℱ) m β hR hstep k
  have hΔ_int := capInc_integrable hM m β hR hstep k
  have hΔ2_int : Integrable (fun ω ↦ capInc M ℱ μ m β k ω ^ 2) μ := integrable_sq_of_ae_abs_le
    ((capInc_stronglyMeasurable hM m β k).mono (ℱ.le (k + 1))) R hΔ_bdd
  have hΔE_int := capInc_mul_esscherFactor_integrable hM m β θ hR hθ hstep k
  have hEk_int := esscherFactor_integrable hM m β θ hR hθ hstep k
  have hv₀_ae : v₀ =ᵐ[μ] μ[fun ω' ↦ capInc M ℱ μ m β k ω' ^ 2 | ℱ k] := by
    rw [show (fun ω' ↦ capInc M ℱ μ m β k ω' ^ 2) =
        {ω' | k < varianceCapTime M ℱ μ m β ω'}.indicator
          (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) from by
      ext ω'; dsimp only [capInc]; rw [ite_eq_left hkm]
      by_cases hk : k < varianceCapTime M ℱ μ m β ω' <;> simp [Set.indicator, hk, sq_abs]]
    exact (condExp_indicator (integrable_sq_martingale_diff hM m hstep hkm)
      (measurableSet_lt_varianceCapTime M ℱ μ m β k)).symm
  have hv₀_nn : ∀ᵐ ω ∂μ, 0 ≤ v₀ ω := by
    filter_upwards [hv₀_ae, condExp_nonneg (μ := μ) (m := ℱ k)
      (ae_of_all _ fun ω' ↦ sq_nonneg (capInc M ℱ μ m β k ω'))] with ω h1 h2
    change 0 ≤ μ[fun ω' ↦ capInc M ℱ μ m β k ω' ^ 2 | ℱ k] ω at h2; linarith
  have hv₀_R2 : ∀ᵐ ω ∂μ, v₀ ω ≤ R ^ 2 := by
    filter_upwards [hv₀_ae, condExp_mono (m := ℱ k) hΔ2_int (integrable_const (R ^ 2))
      (hΔ_bdd.mono fun _ h ↦ by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2)]
      with ω h1 h2; rw [condExp_const (μ := μ) (ℱ.le k)] at h2; linarith
  have hv_R2 : ∀ᵐ ω ∂μ, v ω ≤ R ^ 2 := by
    filter_upwards [condExp_mono (m := ℱ k) (integrable_sq_martingale_diff hM m hstep hkm)
      (integrable_const (R ^ 2)) ((hstep k hkm).mono fun _ h ↦ by
        simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2)]
      with ω h; rwa [condExp_const (μ := μ) (ℱ.le k)] at h
  have hpt_d : (fun ω' ↦ 0 + 1 * capInc M ℱ μ m β k ω' +
      ((1 - (9 / 17 : ℝ) * a) * θ) * capInc M ℱ μ m β k ω' ^ 2) ≤ᵐ[μ]
      (fun ω' ↦ capInc M ℱ μ m β k ω' * E_k ω') ∧ (fun ω' ↦ capInc M ℱ μ m β k ω' * E_k ω') ≤ᵐ[μ]
      (fun ω' ↦ 0 + 1 * capInc M ℱ μ m β k ω' +
        ((1 + (9 / 17 : ℝ) * a) * θ) * capInc M ℱ μ m β k ω' ^ 2) := by
    refine ⟨?_, ?_⟩ <;> filter_upwards [hΔ_bdd] with ω' hω'
    all_goals
      obtain ⟨hlo, hhi⟩ := abs_exp_sub_one_sub_le_of_abs_le (x := θ * capInc M ℱ μ m β k ω') ha0
        ha_le (by rw [abs_mul, abs_of_nonneg hθ]; exact mul_le_mul_of_nonneg_left hω' hθ)
      dsimp only [E_k, esscherFactor] at hlo hhi ⊢
      have hb : |capInc M ℱ μ m β k ω' * (Real.exp (θ * capInc M ℱ μ m β k ω') - 1 -
          θ * capInc M ℱ μ m β k ω')| ≤ (9 / 17 : ℝ) * θ * capInc M ℱ μ m β k ω' ^ 2 * a := by
        rw [abs_mul, abs_of_nonneg hlo]
        exact (mul_le_mul hω' hhi hlo hR).trans_eq (by simp only [a]; ring)
      obtain ⟨_, _⟩ := abs_le.mp hb; linarith
  have hpt_E_hi : E_k ≤ᵐ[μ] fun ω' ↦ 1 + θ * capInc M ℱ μ m β k ω' +
      ((9 / 17 : ℝ) * θ ^ 2) * capInc M ℱ μ m β k ω' ^ 2 := hΔ_bdd.mono fun ω' hω' ↦ by
    have hhi := (abs_exp_sub_one_sub_le_of_abs_le (x := θ * capInc M ℱ μ m β k ω') ha0 ha_le
      (by rw [abs_mul, abs_of_nonneg hθ]; exact mul_le_mul_of_nonneg_left hω' hθ)).2
    dsimp only [E_k, esscherFactor] at hhi ⊢
    nlinarith [show (θ * capInc M ℱ μ m β k ω') ^ 2 = θ ^ 2 * capInc M ℱ μ m β k ω' ^ 2 by ring]
  have hpt_E_lo : (fun ω' ↦ 1 + θ * capInc M ℱ μ m β k ω' +
      ((1 - a / 3) * (θ ^ 2 / 2)) * capInc M ℱ μ m β k ω' ^ 2) ≤ᵐ[μ] E_k :=
    hΔ_bdd.mono fun ω' hω' ↦ by
      have hge := exp_ge_quadratic_lower_of_abs_le ha0
        (by nlinarith [(abs_le.mp hω').1] : -a ≤ θ * capInc M ℱ μ m β k ω')
      dsimp only [E_k, esscherFactor] at hge ⊢
      linarith [show (θ * capInc M ℱ μ m β k ω') ^ 2 / 2 =
        (θ ^ 2 / 2) * capInc M ℱ μ m β k ω' ^ 2 by ring]
  filter_upwards [hv_R2, hv₀_ae, hv₀_nn, hv₀_R2,
    condExp_affine_le (ℱ.le k) hΔ_int hΔ2_int hΔE_int 0 1 ((1 - (9 / 17 : ℝ) * a) * θ) hpt_d.1,
    condExp_le_affine (ℱ.le k) hΔ_int hΔ2_int hΔE_int 0 1 ((1 + (9 / 17 : ℝ) * a) * θ) hpt_d.2,
    condExp_affine_le (ℱ.le k) hΔ_int hΔ2_int hEk_int 1 θ ((1 - a / 3) * (θ ^ 2 / 2)) hpt_E_lo,
    condExp_le_affine (ℱ.le k) hΔ_int hΔ2_int hEk_int 1 θ ((9 / 17 : ℝ) * θ ^ 2) hpt_E_hi,
    capInc_condExp_zero hM m β k, esscherTilt_ae_eq hM m β θ hR hθ hstep k,
    esscherTilt_ge_one_ae hM m β θ hR hθ hstep k] with
    ω hvR hv0 hvnn hv0R hd1 hd2 hE1 hE2 hΔ0 hψω hψ1
  rw [hΔ0, Pi.zero_apply, ← hv0] at hd1 hd2 hE1 hE2; rw [zero_add, mul_zero, zero_add] at hd1 hd2
  have ha2 : θ ^ 2 * v₀ ω ≤ a ^ 2 :=
    (mul_le_mul_of_nonneg_left hv0R (sq_nonneg _)).trans_eq (by simp only [a]; ring)
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have ha2_le : a ^ 2 ≤ (δ / 6) ^ 2 := pow_le_pow_left₀ ha0 ha_δ 2
  have hψ_hi : ψ ω ≤ 1 + δ / 68 := by rw [← hψω] at hE2; nlinarith
  have hψ_lo : 1 + (1 - a / 3) * (θ ^ 2 / 2) * v₀ ω ≤ ψ ω := by rw [← hψω] at hE1; linarith
  refine ⟨hvR, hvnn, ?_, ?_, ?_⟩
  · change (1 - δ / 9) * θ * v₀ ω ≤ d_k ω / ψ ω
    rw [le_div_iff₀ (esscherTilt_bounds M ℱ μ m β θ a ha0 k ω).1]
    have := mul_le_mul_of_nonneg_right (by nlinarith :
      (1 - δ / 9) * (1 + δ / 68) ≤ 1 - (9 / 17 : ℝ) * a) (mul_nonneg hθ hvnn)
    have := mul_le_mul_of_nonneg_left hψ_hi
      (mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - δ / 9) hθ) hvnn)
    change (1 - 9 / 17 * a) * θ * v₀ ω ≤ d_k ω at hd1; nlinarith
  · change d_k ω / ψ ω ≤ (1 + δ / 11) * θ * v₀ ω
    rw [div_le_iff₀ (esscherTilt_bounds M ℱ μ m β θ a ha0 k ω).1]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : 1 + (9 / 17 : ℝ) * a ≤ 1 + δ / 11) hθ) hvnn
    change d_k ω ≤ (1 + 9 / 17 * a) * θ * v₀ ω at hd2
    exact hd2.trans (h1.trans (le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 + δ / 11) hθ) hvnn) hψ1))
  · let u : ℝ := (1 - a / 3) * (θ ^ 2 / 2) * v₀ ω
    have hθ2_nn : 0 ≤ (θ ^ 2 / 2) * v₀ ω := by positivity
    have hu0 : 0 ≤ u := mul_nonneg (mul_nonneg (by linarith) (by positivity)) hvnn
    have hu_le : u ≤ δ / 72 := by
      have : u ≤ θ ^ 2 * v₀ ω / 2 :=
        ((mul_le_mul_of_nonneg_right (by linarith : 1 - a / 3 ≤ 1) hθ2_nn).trans_eq'
          (by simp only [u, mul_assoc])).trans_eq (by ring)
      nlinarith
    have hlog := (log_one_add_ge_of_nonneg hu0).trans (Real.log_le_log (by linarith) hψ_lo)
    rw [mul_assoc]; exact ((mul_le_mul_of_nonneg_right (by nlinarith :
      1 - δ / 14 ≤ (1 - a / 3) * (1 - u)) hθ2_nn).trans_eq (by simp only [u]; ring)).trans hlog

end EsscherSetup

/-! ### Finite-horizon and infinite-horizon converse Freedman inequalities -/

section ConverseFreedman

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- **Freedman's converse lower-tail inequality (finite horizon)**: on a probability space
`(Ω, m0, μ)`, let `M : ℕ → Ω → ℝ` be a martingale with increments `|M (k + 1) - M k| ≤ R` almost
surely for all `k < m`, let `α, β > 0`, and let `0 < δ ≤ 1` satisfy `9 * R / δ ^ 2 ≤ β / α` and
`16 / δ ^ 2 * Real.log (64 / δ ^ 2) ≤ α ^ 2 / β`. Then
```
(1 / 2) * Real.exp (-α ^ 2 * (1 + 4 * δ) / (2 * β)) ≤
  μ.real {ω | (∃ j ≤ m, α < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ β) ∨
    predictableQuadVariation M ℱ μ m ω ≤ β}.
``` -/
theorem Martingale.measureReal_converseFreedman_finite
    [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (m : ℕ) {R α β δ : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R)
    (hRδ : 9 * R / δ ^ 2 ≤ β / α) (hlogδ : 16 / δ ^ 2 * Real.log (64 / δ ^ 2) ≤ α ^ 2 / β) :
    (1 / 2 : ℝ) * Real.exp (-α ^ 2 * (1 + 4 * δ) / (2 * β)) ≤
      μ.real {ω | (∃ j ≤ m, α < M j ω - M 0 ω ∧
        predictableQuadVariation M ℱ μ j ω ≤ β) ∨ predictableQuadVariation M ℱ μ m ω ≤ β} := by
  let E_m : Set Ω := {ω | (∃ j ≤ m, α < M j ω - M 0 ω ∧
    predictableQuadVariation M ℱ μ j ω ≤ β) ∨ predictableQuadVariation M ℱ μ m ω ≤ β}
  let σ : Ω → ℕ := varianceCapTime M ℱ μ m β
  have hσ_le : ∀ ω, σ ω ≤ m := varianceCapTime_le M ℱ μ m β
  let θ : ℝ := (1 + δ / 2) * (α / β); have hθ : 0 < θ := by positivity
  have hRαβ : α * R ≤ δ ^ 2 * β / 9 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hδ0) hα] at hRδ; linarith
  let a : ℝ := θ * R; have ha0 : 0 ≤ a := mul_nonneg hθ.le hR
  have ha_sq : a ≤ δ ^ 2 / 6 := by
    have h1 : α * R / β ≤ δ ^ 2 / 9 := by rw [div_le_div_iff₀ hβ (by norm_num)]; linarith
    have hm := mul_le_mul (by linarith : 1 + δ / 2 ≤ 3 / 2) h1 (by positivity) (by norm_num)
    rw [show (1 + δ / 2) * (α * R / β) = a from by simp only [a, θ]; ring] at hm; linarith
  have ha_δ : a ≤ δ / 6 := ha_sq.trans (by nlinarith)
  have ha_le : a ≤ 1 / 6 := ha_δ.trans (by linarith)
  have hlog64_le : Real.log 64 ≤ Real.log (64 / δ ^ 2) := Real.log_le_log (by norm_num)
    ((le_div_iff₀ (sq_pos_of_pos hδ0)).mpr (by nlinarith [show δ ^ 2 ≤ 1 by nlinarith]))
  have hR2β : R ^ 2 / β ≤ δ / 3888 := by
    have hα2β : 48 / δ ^ 2 < α ^ 2 / β :=
      ((show 48 / δ ^ 2 = 16 / δ ^ 2 * 3 by ring) ▸ mul_lt_mul_of_pos_left
        three_lt_log_sixtyfour (by positivity : 0 < 16 / δ ^ 2)).trans_le
        ((mul_le_mul_of_nonneg_left hlog64_le (by positivity)).trans hlogδ)
    have hβ_α2 : β / α ^ 2 < δ ^ 2 / 48 := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hα) (by norm_num : (0 : ℝ) < 48),
        div_lt_iff₀ (sq_pos_of_pos hδ0)] at *
      have h48 := mul_lt_mul_of_pos_right hα2β hβ
      rw [mul_right_comm, div_mul_cancel₀ _ hβ.ne'] at h48; linarith
    have hR_le : R ≤ δ ^ 2 * β / (9 * α) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hR2 : R ^ 2 / β ≤ δ ^ 4 / 81 * (β / α ^ 2) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hR hR_le 2) hβ.le).trans_eq
        (by field_simp [hα.ne', hβ.ne']; ring)
    have := mul_le_mul_of_nonneg_left hβ_α2.le (by positivity : 0 ≤ δ ^ 4 / 81)
    have := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 5) hδ0.le hδ1) hδ0.le; nlinarith
  let Z := esscherMart M ℱ μ m β θ a; let w : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Z m ω)
  let Q : Measure Ω := μ.withDensity w; let Y := tiltedProc M ℱ μ m β θ a
  let μ_step := tiltedDrift M ℱ μ m β θ a; let ψ := esscherTilt M ℱ μ m β θ a
  let N := capProc M ℱ μ m β
  obtain ⟨hw_meas, hQ_prob, _⟩ := esscherMeasure_prob_and_condExp hM m β θ hR hθ.le hstep
  have : IsProbabilityMeasure Q := hQ_prob
  have hQ_ac : Q ≪ μ := withDensity_absolutelyContinuous μ w
  have hY_mg_Q : Martingale Y ℱ Q := tiltedProc_martingale hM m β θ hR hθ.le hstep
  let ε : ℝ := δ * α / 4; have hε : 0 < ε := by positivity
  have hFreed := hY_mg_Q.measureReal_exists_abs_ge_and_predictableQuadVariation_le
    (EventuallyEq.of_eq (by ext ω; simp [Y, tiltedProc, capProc])) (by positivity : 0 ≤ 2 * R)
    (fun k ↦ hQ_ac.ae_le (tiltedProc_step_abs_le hM m β θ hR hθ.le hstep k))
    hε.le (by positivity : (0 : ℝ) < (6 / 5 : ℝ) * β)
  have hFreed_le : 2 * Real.exp (-ε ^ 2 / (2 * ((6 / 5 : ℝ) * β + 2 * R * ε / 3))) ≤ 1 / 2 := by
    have h2Rε : 2 * R * ε / 3 ≤ β / 54 := by
      have : 2 * R * ε / 3 = δ * (α * R) / 6 := by simp only [ε]; ring
      nlinarith [mul_le_mul_of_nonneg_left hRαβ hδ0.le, pow_le_one₀ (n := 3) hδ0.le hδ1]
    have h64 : Real.log 64 = 3 * Real.log 4 :=
      (congrArg Real.log (by norm_num : (64 : ℝ) = 4 ^ 3)).trans (by rw [Real.log_pow]; norm_num)
    have hnum_ge : Real.log 4 ≤ ε ^ 2 / (2 * ((6 / 5 : ℝ) * β + 2 * R * ε / 3)) := calc
      Real.log 4 = (δ ^ 2 / 48) * ((16 / δ ^ 2) * Real.log 64) := by
        rw [h64]; field_simp [hδ0.ne']; ring
      _ ≤ (δ ^ 2 / 48) * (α ^ 2 / β) := by
        gcongr; exact (mul_le_mul_of_nonneg_left hlog64_le (by positivity)).trans hlogδ
      _ = ε ^ 2 / (3 * β) := by simp only [ε]; ring
      _ ≤ ε ^ 2 / (2 * ((6 / 5 : ℝ) * β + 2 * R * ε / 3)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have := (Real.exp_le_exp.mpr (neg_le_neg hnum_ge)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num : Real.exp (-Real.log 4) = 1 / 4)
    rw [neg_div]; linarith
  let B : Set Ω := {ω | |Y m ω| < ε}
  have hB_meas : MeasurableSet B := continuous_abs.measurable.comp
    ((hY_mg_Q.stronglyMeasurable m).mono (ℱ.le m)).measurable measurableSet_Iio
  have hQ_B : 1 / 2 ≤ Q.real B := by
    have hnull : Q.real {ω | ¬ predictableQuadVariation Y ℱ Q m ω ≤ (6 / 5 : ℝ) * β} = 0 := by
      rw [measureReal_def, measure_mono_null (fun _ h ↦ h)
        (ae_iff.mp (tiltedProc_pqv_le hM m β θ hR hβ hθ.le ha_le hstep m)), ENNReal.toReal_zero]
    have hsub : Bᶜ ⊆
        {ω | ∃ n, ε ≤ |Y n ω| ∧ predictableQuadVariation Y ℱ Q n ω ≤ (6 / 5 : ℝ) * β} ∪
          {ω | ¬ predictableQuadVariation Y ℱ Q m ω ≤ (6 / 5 : ℝ) * β} := fun ω hω ↦ by
      by_cases hV : predictableQuadVariation Y ℱ Q m ω ≤ (6 / 5 : ℝ) * β <;>
        [exact Or.inl ⟨m, by simpa [B, not_lt] using hω, hV⟩; exact Or.inr hV]
    have hcompl := probReal_compl_eq_one_sub (μ := Q) hB_meas
    linarith [measureReal_mono (μ := Q) hsub |>.trans (measureReal_union_le _ _),
      hFreed.trans hFreed_le]
  let v : ℕ → Ω → ℝ := fun k ω ↦ μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω
  let v₀ : ℕ → Ω → ℝ := fun k ω ↦ {ω' | k < σ ω'}.indicator (v k) ω
  let G : Set Ω := {ω | ∀ k : Fin m, v k.val ω ≤ R ^ 2 ∧ 0 ≤ v₀ k.val ω ∧
    (1 - δ / 9) * θ * v₀ k.val ω ≤ μ_step k.val ω ∧ μ_step k.val ω ≤ (1 + δ / 11) * θ * v₀ k.val ω ∧
    (1 - δ / 14) * (θ ^ 2 / 2) * v₀ k.val ω ≤ Real.log (ψ k.val ω)}
  have hG_meas : MeasurableSet G := by
    have hm_v : ∀ k, Measurable (v k) := fun k ↦
      ((stronglyMeasurable_condExp (m := ℱ k)).mono (ℱ.le k)).measurable
    have hm_v0 : ∀ k, Measurable (v₀ k) := fun k ↦ (((stronglyMeasurable_condExp
      (m := ℱ k)).indicator (measurableSet_lt_varianceCapTime M ℱ μ m β k)).mono
        (ℱ.le k)).measurable
    have hm_μ : ∀ k, Measurable (μ_step k) := fun k ↦
      ((tiltedDrift_stronglyMeasurable M μ m β θ a k).mono (ℱ.le k)).measurable
    have hEq : G = ⋂ k : Fin m, ({ω | v k.val ω ≤ R ^ 2} ∩ {ω | 0 ≤ v₀ k.val ω} ∩
        {ω | (1 - δ / 9) * θ * v₀ k.val ω ≤ μ_step k.val ω} ∩
        {ω | μ_step k.val ω ≤ (1 + δ / 11) * θ * v₀ k.val ω} ∩
        {ω | (1 - δ / 14) * (θ ^ 2 / 2) * v₀ k.val ω ≤ Real.log (ψ k.val ω)}) := by
      ext ω; simp [G, and_assoc]
    exact hEq ▸ MeasurableSet.iInter fun k ↦ ((((hm_v k.val measurableSet_Iic).inter
      (hm_v0 k.val measurableSet_Ici)).inter (measurableSet_le ((hm_v0 k.val).const_mul _)
      (hm_μ k.val))).inter (measurableSet_le (hm_μ k.val) ((hm_v0 k.val).const_mul _))).inter
      (measurableSet_le ((hm_v0 k.val).const_mul _) (Real.measurable_log.comp
        ((esscherTilt_stronglyMeasurable M μ m β θ a k.val).mono (ℱ.le k.val)).measurable))
  have hQ_BG : 1 / 2 ≤ Q.real (B ∩ G) := by
    have hnull : Q (B ∩ Gᶜ) = 0 := measure_mono_null Set.inter_subset_right <| ae_iff.mp <|
      hQ_ac.ae_le <| eventually_all.mpr fun k : Fin m ↦
        esscher_step_bounds hM m β θ hR hθ.le hδ0 hδ1 ha_δ hstep k.isLt
    have hle := measureReal_mono (μ := Q) (fun ω hω ↦ by
      by_cases hg : ω ∈ G <;> [exact Or.inl ⟨hω, hg⟩; exact Or.inr ⟨hω, hg⟩] :
      B ⊆ (B ∩ G) ∪ (B ∩ Gᶜ))
    linarith [hle.trans (measureReal_union_le _ _),
      show Q.real (B ∩ Gᶜ) = 0 by simp [measureReal_def, hnull]]
  have hBG_sub : B ∩ G ⊆ E_m := fun ω ⟨hωB, hωG⟩ ↦ by
    by_cases hσm : σ ω = m
    · exact Or.inr <| hσm ▸ predictableQuadVariation_le_of_le_varianceCapTime M ℱ μ m hβ ω le_rfl
    · refine Or.inl ⟨σ ω, hσ_le ω, ?_,
        predictableQuadVariation_le_of_le_varianceCapTime M ℱ μ m hβ ω le_rfl⟩
      have hσlt : σ ω < m := lt_of_le_of_ne (hσ_le ω) hσm
      have hv_lt := beta_sub_sq_lt_predictableQuadVariation_varianceCapTime M ℱ μ m ω hσlt
        (hωG ⟨σ ω, hσlt⟩).1
      have hV_sum : ∑ k ∈ Finset.range m, v₀ k ω = predictableQuadVariation M ℱ μ (σ ω) ω :=
        sum_indicator_quadVar_eq M ℱ μ σ m hσ_le ω
      have hN_eq : N m ω = M (σ ω) ω - M 0 ω := capProc_eq_stopped M ℱ μ m β ω
      have hY_lo : ∑ k ∈ Finset.range m, μ_step k ω - ε ≤ N m ω := by
        have habs := (abs_lt.mp (show |Y m ω| < ε from hωB)).1
        dsimp only [Y, tiltedProc] at habs; linarith
      have hμ_sum : (1 - δ / 9) * θ * (∑ k ∈ Finset.range m, v₀ k ω) ≤
          ∑ k ∈ Finset.range m, μ_step k ω := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦
          (hωG ⟨k, Finset.mem_range.mp hk⟩).2.2.1
      have hV' := (mul_le_mul_of_nonneg_left hv_lt.le
        (mul_nonneg (by linarith : 0 ≤ 1 - δ / 9) hθ.le)).trans (hV_sum ▸ hμ_sum)
      have hlast : α < (1 - δ / 9) * θ * (β - R ^ 2) - ε :=
        (lt_mul_of_one_lt_right hα (arith_coeff_lower hδ0 hδ1 hR2β)).trans_eq
          (by simp only [θ, ε]; field_simp [hβ.ne'])
      linarith
  let C_exp : ℝ := Real.exp (α ^ 2 * (1 + 4 * δ) / (2 * β))
  have hC_pos : 0 < C_exp := Real.exp_pos _
  have hBG_Zm : ∀ ω ∈ B ∩ G, Z m ω ≤ C_exp := fun ω ⟨hωB, hωG⟩ ↦ by
    rw [show Z m ω = esscherMart M ℱ μ m β θ a m ω from rfl,
      esscherMart_eq_exp M ℱ μ m β θ a ha0 m ω]
    refine Real.exp_le_exp.mpr ?_
    have hY_hi : N m ω ≤ ∑ k ∈ Finset.range m, μ_step k ω + ε := by
      have habs := (abs_lt.mp (show |Y m ω| < ε from hωB)).2
      dsimp only [Y, tiltedProc] at habs; linarith
    have hterm_le : ∑ k ∈ Finset.range m, (θ * μ_step k ω - Real.log (ψ k ω)) ≤
        (1 / 2) * (1 + δ / 3) * θ ^ 2 * ∑ k ∈ Finset.range m, v₀ k ω := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨_, hv0_nn, _, hμ_hi, hlog_lo⟩ := hωG ⟨k, Finset.mem_range.mp hk⟩
      have := mul_le_mul_of_nonneg_left hμ_hi hθ.le
      have := mul_le_mul_of_nonneg_right (by linarith : (1 + δ / 11) - (1 - δ / 14) / 2 ≤
        (1 / 2) * (1 + δ / 3)) (mul_nonneg (sq_nonneg θ) hv0_nn); linarith
    have hV_le : ∑ k ∈ Finset.range m, v₀ k ω ≤ β :=
      (sum_indicator_quadVar_eq M ℱ μ σ m hσ_le ω) ▸
        predictableQuadVariation_le_of_le_varianceCapTime M ℱ μ m hβ ω le_rfl
    calc θ * N m ω - ∑ k ∈ Finset.range m, Real.log (ψ k ω)
        ≤ ∑ k ∈ Finset.range m, (θ * μ_step k ω - Real.log (ψ k ω)) + θ * ε := by
          have : θ * (∑ k ∈ Finset.range m, μ_step k ω + ε) - ∑ k ∈ Finset.range m,
              Real.log (ψ k ω) = ∑ k ∈ Finset.range m, (θ * μ_step k ω - Real.log (ψ k ω)) +
              θ * ε := by rw [mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring
          linarith [mul_le_mul_of_nonneg_left hY_hi hθ.le]
      _ ≤ (1 / 2) * (1 + δ / 3) * θ ^ 2 * β + θ * ε := by
          linarith [mul_le_mul_of_nonneg_left hV_le
            (by positivity : 0 ≤ (1 / 2) * (1 + δ / 3) * θ ^ 2)]
      _ = α ^ 2 * ((1 + δ / 3) * (1 + δ / 2) ^ 2 + (δ / 2) * (1 + δ / 2)) / (2 * β) := by
          simp only [θ, ε]; field_simp [hβ.ne']; ring
      _ ≤ α ^ 2 * (1 + 4 * δ) / (2 * β) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (arith_coeff_upper hδ0 hδ1) (sq_nonneg _)) (by positivity)
  have hQ_BG_le : Q.real (B ∩ G) ≤ C_exp * μ.real E_m := by
    have hlint : Q (B ∩ G) ≤ ENNReal.ofReal C_exp * μ E_m := by
      rw [withDensity_apply w (hB_meas.inter hG_meas)]
      exact (setLIntegral_mono_ae' (hB_meas.inter hG_meas) (ae_of_all _ fun ω hω ↦
        ENNReal.ofReal_le_ofReal (hBG_Zm ω hω))).trans <|
        (setLIntegral_const _ _).trans_le (mul_le_mul_of_nonneg_left (measure_mono hBG_sub) bot_le)
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ E_m)) hlint
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le, ← measureReal_def,
      ← measureReal_def] at hto
  calc (1 / 2 : ℝ) * Real.exp (-α ^ 2 * (1 + 4 * δ) / (2 * β))
      = (1 / 2 : ℝ) / C_exp := by simp only [C_exp, div_eq_mul_inv, ← Real.exp_neg]; ring_nf
    _ ≤ Q.real (B ∩ G) / C_exp := by gcongr
    _ ≤ μ.real E_m := (div_le_iff₀ hC_pos).mpr (by linarith)

/-- **Subtracted finite-horizon converse Freedman bound**: isolating the strict crossing event
`∃ j ≤ m, α < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ β` by subtracting the
uncrossed residual probability `μ.real {ω | predictableQuadVariation M ℱ μ m ω ≤ β}`. -/
theorem Martingale.measureReal_converseFreedman_finite_sub
    [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (m : ℕ) {R α β δ : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ k < m, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) (hRδ : 9 * R / δ ^ 2 ≤ β / α)
    (hlogδ : 16 / δ ^ 2 * Real.log (64 / δ ^ 2) ≤ α ^ 2 / β) :
    (1 / 2 : ℝ) * Real.exp (-α ^ 2 * (1 + 4 * δ) / (2 * β)) -
        μ.real {ω | predictableQuadVariation M ℱ μ m ω ≤ β} ≤
      μ.real {ω | ∃ j ≤ m, α < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ β} := by
  have hfin := hM.measureReal_converseFreedman_finite m hR hα hβ hδ0 hδ1 hstep hRδ hlogδ
  change _ ≤ μ.real ({ω | ∃ j ≤ m, α < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ β} ∪
    {ω | predictableQuadVariation M ℱ μ m ω ≤ β}) at hfin
  linarith [measureReal_union_le (μ := μ)
    {ω | ∃ j ≤ m, α < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ β}
    {ω | predictableQuadVariation M ℱ μ m ω ≤ β}]

/-- **Freedman's converse lower-tail inequality (infinite horizon)**: under bounded increments
`∀ k, |M (k + 1) - M k| ≤ R` almost surely and crossing quadratic variation
`∀ᵐ ω ∂μ, ∃ n, β < predictableQuadVariation M ℱ μ n ω`, passing `m → ∞` in
`measureReal_converseFreedman_finite_sub` yields
```
(1 / 2) * Real.exp (-α ^ 2 * (1 + 4 * δ) / (2 * β)) ≤
  μ.real {ω | ∃ j : ℕ, α < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ β}.
``` -/
theorem Martingale.measureReal_converseFreedman
    [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {R α β δ : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R)
    (hquad : ∀ᵐ ω ∂μ, ∃ n : ℕ, β < predictableQuadVariation M ℱ μ n ω)
    (hRδ : 9 * R / δ ^ 2 ≤ β / α) (hlogδ : 16 / δ ^ 2 * Real.log (64 / δ ^ 2) ≤ α ^ 2 / β) :
    (1 / 2 : ℝ) * Real.exp (-α ^ 2 * (1 + 4 * δ) / (2 * β)) ≤
      μ.real {ω | ∃ j : ℕ, α < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ β} := by
  let A : ℕ → Set Ω := fun m ↦ {ω | ∀ k ≤ m, predictableQuadVariation M ℱ μ k ω ≤ β}
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦
    (show A m = ⋂ k ∈ Finset.range (m + 1), {ω | predictableQuadVariation M ℱ μ k ω ≤ β} by
      ext ω; simp [A]) ▸ Finset.measurableSet_biInter (Finset.range (m + 1)) fun k _ ↦
      ((stronglyAdapted_predictableQuadVariation M ℱ μ k).mono (ℱ.le k)).measurable
        measurableSet_Iic
  have hInter_zero : μ (⋂ m : ℕ, A m) = 0 := measure_mono_null (fun ω hω ↦ by
    simp only [Set.mem_iInter, A, Set.mem_ofPred_eq] at hω; push Not
    exact fun n ↦ hω n n le_rfl) (ae_iff.mp hquad)
  have hAtend : Tendsto (fun m ↦ μ.real (A m)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (μ := μ) (fun m ↦ (hA_meas m).nullMeasurableSet)
      (fun _ _ hm ω hω k hk ↦ hω k (hk.trans hm)) ⟨0, measure_ne_top μ (A 0)⟩
    rw [hInter_zero] at ht
    simpa only [Function.comp_def, ENNReal.toReal_zero, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hAm_eq : ∀ m, μ.real {ω | predictableQuadVariation M ℱ μ m ω ≤ β} = μ.real (A m) := fun m ↦
    measureReal_congr ((ae_monotone_predictableQuadVariation M ℱ μ).mono fun ω hmono ↦
      ⟨fun hm k hk ↦ (hmono hk).trans hm, fun h ↦ h m le_rfl⟩)
  refine le_of_tendsto (by simpa only [sub_zero] using tendsto_const_nhds.sub hAtend)
    (Eventually.of_forall fun m ↦ ?_)
  linarith [hM.measureReal_converseFreedman_finite_sub m hR hα hβ hδ0 hδ1
      (fun k _ ↦ hstep k) hRδ hlogδ,
    measureReal_mono (μ := μ) (fun _ ⟨j, _, h⟩ ↦ ⟨j, h⟩ :
      {ω | ∃ j ≤ m, α < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ β} ⊆
        {ω | ∃ j : ℕ, α < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ β}), hAm_eq m]

end ConverseFreedman

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active `[Nontrivial]` non-vacuity witness on `(ℕ → ℝ)` equipped with the infinite-product
Rademacher probability measure: all hypotheses of both `measureReal_converseFreedman_finite` and
`measureReal_converseFreedman` hold simultaneously with `R = 1, α = 900, β = 8100, δ = 1, m = 8200`,
the variance `predictableQuadVariation M ℱ P 8200 = 8200 > 8100` almost surely, and the strict
crossing probability before `β = 8100` is strictly positive. -/
theorem exists_nontrivial_martingale_converseFreedman :
    Nontrivial (ℕ → ℝ) ∧
      ∃ (P : Measure (ℕ → ℝ)) (ℱ : Filtration ℕ inferInstance) (M : ℕ → (ℕ → ℝ) → ℝ),
        IsProbabilityMeasure P ∧ Martingale M ℱ P ∧ M 0 = 0 ∧
        (∀ k, ∀ᵐ ω ∂P, |M (k + 1) ω - M k ω| ≤ (1 : ℝ)) ∧
        (∀ᵐ ω ∂P, (8100 : ℝ) < predictableQuadVariation M ℱ P 8200 ω) ∧
        (∀ᵐ ω ∂P, ∃ n : ℕ, (8100 : ℝ) < predictableQuadVariation M ℱ P n ω) ∧
        (9 : ℝ) * 1 / (1 : ℝ) ^ 2 ≤ 8100 / 900 ∧
        16 / (1 : ℝ) ^ 2 * Real.log (64 / (1 : ℝ) ^ 2) ≤ (900 : ℝ) ^ 2 / 8100 ∧
        (1 / 2 : ℝ) * Real.exp (-(900 : ℝ) ^ 2 * (1 + 4 * 1) / (2 * 8100)) ≤
          P.real {ω | ∃ j ≤ 8200, 900 < M j ω - M 0 ω ∧
            predictableQuadVariation M ℱ P j ω ≤ 8100} ∧
        0 < P.real {ω | ∃ j ≤ 8200, 900 < M j ω - M 0 ω ∧
          predictableQuadVariation M ℱ P j ω ≤ 8100} := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hX_sm : ∀ j, StronglyMeasurable (X j) := fun j ↦ (measurable_pi_apply j).stronglyMeasurable
  have hind : ProbabilityTheory.iIndepFun X P := ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hmp : ∀ j, MeasurePreserving (X j) P ρ := _root_.measurePreserving_eval_infinitePi _
  let ℱnat := Filtration.natural X hX_sm
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun j ↦ match j with | 0 => ⊥ | j + 1 => ℱnat j
      mono' := fun i j hij ↦ match i, j with
        | 0, _ => bot_le | _ + 1, 0 => absurd hij (by omega)
        | _ + 1, _ + 1 => ℱnat.mono (by omega)
      le' := fun j ↦ match j with | 0 => bot_le | _ + 1 => ℱnat.le _ }
  let M : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, X j ω
  have hX_ae : ∀ j, ∀ᵐ ω ∂P, X j ω = 1 ∨ X j ω = -1 := fun j ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmp j).map_eq
  have hX_int : ∀ j, Integrable (X j) P := fun j ↦ (integrable_map_measure
    measurable_id.aestronglyMeasurable (measurable_pi_apply j).aemeasurable).mp
    ((hmp j).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure _)
  have hX_mean : ∀ j, ∫ ω, X j ω ∂P = 0 := fun j ↦ by
    have hm := integral_map (μ := P) (φ := X j) (measurable_pi_apply j).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp j).map_eq] at hm; exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hM_sm : StronglyAdapted ℱ M := fun n ↦ by
    induction n with
    | zero => simp only [M, Finset.range_zero, Finset.sum_empty]; exact stronglyMeasurable_const
    | succ n ih =>
      have hXn : StronglyMeasurable[ℱ (n + 1)] (X n) := ((comap_measurable (X n)).mono
        (le_iSup₂ (f := fun i (_ : i ≤ n) ↦ MeasurableSpace.comap (X i) inferInstance)
          n le_rfl) le_rfl).stronglyMeasurable
      simp only [M, Finset.sum_range_succ]; exact (ih.mono (ℱ.mono (Nat.le_succ n))).add hXn
  have hM_int : ∀ n, Integrable (M n) P := fun n ↦
    (show M n = ∑ j ∈ Finset.range n, X j by ext ω; simp [M]) ▸
      integrable_finsetSum' (Finset.range n) fun j _ ↦ hX_int j
  have hM_mg : Martingale M ℱ P := martingale_nat hM_sm hM_int fun k ↦ by
    have hcondX : P[X k | ℱ k] =ᵐ[P] 0 := match k with
      | 0 => by change P[X 0 | ⊥] =ᵐ[P] 0; rw [condExp_bot, hX_mean 0]; rfl
      | k + 1 => (hind.condExp_natural_ae_eq_of_lt hX_sm (Nat.lt_succ_self k)).trans
        (by simp only [hX_mean (k + 1)]; rfl)
    rw [show M (k + 1) = M k + X k from by ext ω; simp [M, Finset.sum_range_succ]]
    filter_upwards [condExp_add (hM_int k) (hX_int k) (ℱ k), hcondX] with ω ha hce
    rw [ha, Pi.add_apply, condExp_of_stronglyMeasurable (ℱ.le k) (hM_sm k) (hM_int k), hce]
    simp
  have hstep : ∀ k, ∀ᵐ ω ∂P, |M (k + 1) ω - M k ω| ≤ (1 : ℝ) := fun k ↦
    (hX_ae k).mono fun ω hω ↦ by
      rw [show M (k + 1) ω - M k ω = X k ω from by simp [M, Finset.sum_range_succ]]
      rcases hω with h | h <;> simp [h]
  have hquad8200 : ∀ᵐ ω ∂P, (8100 : ℝ) < predictableQuadVariation M ℱ P 8200 ω := by
    have hall : ∀ j : Fin 8200, ∀ᵐ ω ∂P,
        (P[fun ω' ↦ ‖M (j.val + 1) ω' - M j.val ω'‖ ^ 2 | ℱ j.val]) ω = 1 := fun j ↦ by
      have hsq : (fun ω' ↦ ‖M (j.val + 1) ω' - M j.val ω'‖ ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
        (hX_ae j.val).mono fun ω' hω' ↦ by
          dsimp only; rw [show M (j.val + 1) ω' - M j.val ω' = X j.val ω' from by
            simp [M, Finset.sum_range_succ], Real.norm_eq_abs, sq_abs]
          rcases hω' with h | h <;> simp [h]
      filter_upwards [condExp_congr_ae (m := ℱ j.val) hsq] with ω hω
      rwa [condExp_const (μ := P) (ℱ.le j.val)] at hω
    filter_upwards [eventually_all.mpr hall] with ω hω
    rw [predictableQuadVariation_def,
      Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩]; simp; norm_num
  have hlogδ : 16 / (1 : ℝ) ^ 2 * Real.log (64 / (1 : ℝ) ^ 2) ≤ (900 : ℝ) ^ 2 / 8100 := by
    have h64 := log_sixtyfour_lt_five; rw [show (64 / (1 : ℝ) ^ 2 : ℝ) = 64 by norm_num]; linarith
  have hlow : (1 / 2 : ℝ) * Real.exp (-(900 : ℝ) ^ 2 * (1 + 4 * 1) / (2 * 8100)) ≤
      P.real {ω | ∃ j ≤ 8200, 900 < M j ω - M 0 ω ∧
        predictableQuadVariation M ℱ P j ω ≤ 8100} := by
    linarith [hM_mg.measureReal_converseFreedman_finite_sub 8200 (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num) (by norm_num) (by norm_num) le_rfl (fun k _ ↦ hstep k) (by norm_num) hlogδ,
      show P.real {ω | predictableQuadVariation M ℱ P 8200 ω ≤ 8100} = 0 by
        rw [measureReal_def, measure_mono_null (fun _ h ↦ not_lt.mpr h) (ae_iff.mp hquad8200),
          ENNReal.toReal_zero]]
  exact ⟨inferInstance, P, ℱ, M, inferInstance, hM_mg, by ext ω; simp [M], hstep, hquad8200,
    hquad8200.mono fun _ h ↦ ⟨8200, h⟩, by norm_num, hlogδ, hlow,
    lt_of_lt_of_le (by positivity) hlow⟩

/-- **Sharpness counterexample (necessity of `δ ≤ 1`)**: on the nontrivial fair-coin space
`Bool` with `R = 16, α = 20, β = 180, δ = 4 > 1, m = 1`, `M = (16 : ℝ) • fairCoinWalk`
satisfies all remaining hypotheses of `measureReal_converseFreedman_finite`, yet the finite-horizon
event is empty (`0 < (1 / 2) * Real.exp (-20 ^ 2 * (1 + 4 * 4) / (2 * 180))`). -/
theorem exists_converseFreedman_counterexample_delta_gt_one :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧ M 1 true ≠ M 1 false ∧
      (∀ k < 1, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ (16 : ℝ)) ∧
      (9 : ℝ) * 16 / (4 : ℝ) ^ 2 ≤ 180 / 20 ∧
      16 / (4 : ℝ) ^ 2 * Real.log (64 / (4 : ℝ) ^ 2) ≤ (20 : ℝ) ^ 2 / 180 ∧
      μ.real {ω | (∃ j ≤ 1, 20 < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ 180) ∨
        predictableQuadVariation M ℱ μ 1 ω ≤ 180} = 0 ∧
      μ.real {ω | (∃ j ≤ 1, 20 < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ 180) ∨
        predictableQuadVariation M ℱ μ 1 ω ≤ 180} <
        (1 / 2 : ℝ) * Real.exp (-(20 : ℝ) ^ 2 * (1 + 4 * 4) / (2 * 180)) := by
  let μ := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  let M : ℕ → Bool → ℝ := (16 : ℝ) • fairCoinWalk
  have hlogδ : 16 / (4 : ℝ) ^ 2 * Real.log (64 / (4 : ℝ) ^ 2) ≤ (20 : ℝ) ^ 2 / 180 := by
    have h64 := log_sixtyfour_lt_five
    rw [show (64 : ℝ) = 4 ^ 3 by norm_num, Real.log_pow] at h64; push_cast at h64
    rw [show (64 / (4 : ℝ) ^ 2 : ℝ) = 4 by norm_num]; linarith
  have hempty : {ω | (∃ j ≤ 1, 20 < M j ω - M 0 ω ∧
      predictableQuadVariation M fairCoinFiltration μ j ω ≤ 180) ∨
      predictableQuadVariation M fairCoinFiltration μ 1 ω ≤ 180} = ∅ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_or, not_exists,
      not_and, not_le]
    refine ⟨fun j hj hlt ↦ ?_, by
      rw [predictableQuadVariation_succ, predictableQuadVariation_zero, zero_add,
        show (fun ω' : Bool ↦ ‖M 1 ω' - M 0 ω'‖ ^ 2) = fun _ ↦ (256 : ℝ) from by
          ext ω'; cases ω' <;> (simp [M, Pi.smul_apply, smul_eq_mul]; norm_num),
        condExp_const (μ := μ) (fairCoinFiltration.le 0)]; norm_num⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;>
      [norm_num at hlt; cases b <;> (simp [M, Pi.smul_apply, smul_eq_mul] at hlt; linarith)]
  have hstep : ∀ k < 1, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ (16 : ℝ) := fun k hk ↦ by
    obtain rfl : k = 0 := by omega
    exact ae_of_all _ fun b ↦ by cases b <;> simp [M, Pi.smul_apply, smul_eq_mul]
  refine ⟨μ, fairCoinFiltration, M, inferInstance, martingale_fairCoinWalk.smul 16,
    by simp [M, Pi.smul_apply, smul_eq_mul]; norm_num, hstep, by norm_num, hlogδ,
    hempty ▸ measureReal_empty, by rw [hempty, measureReal_empty]; positivity⟩

/-- **Sharpness counterexample (necessity of crossing/divergent quadratic variation)**: on `Bool`,
`fairCoinWalk` satisfies `|M (k + 1) - M k| ≤ 1` everywhere with `R = 1, α = 900, β = 8100, δ = 1`,
yet `predictableQuadVariation M ℱ μ n ≤ 1 ≤ 8100`, so the strict crossing event is empty. -/
theorem exists_converseFreedman_counterexample_quadVar_le :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧ M 1 true ≠ M 1 false ∧
      (∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ (1 : ℝ)) ∧
      (9 : ℝ) * 1 / (1 : ℝ) ^ 2 ≤ 8100 / 900 ∧
      16 / (1 : ℝ) ^ 2 * Real.log (64 / (1 : ℝ) ^ 2) ≤ (900 : ℝ) ^ 2 / 8100 ∧
      μ.real {ω | ∃ j : ℕ, 900 < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ 8100} = 0 ∧
      μ.real {ω | ∃ j : ℕ, 900 < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ 8100} <
        (1 / 2 : ℝ) * Real.exp (-(900 : ℝ) ^ 2 * (1 + 4 * 1) / (2 * 8100)) := by
  let μ := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hlogδ : 16 / (1 : ℝ) ^ 2 * Real.log (64 / (1 : ℝ) ^ 2) ≤ (900 : ℝ) ^ 2 / 8100 := by
    have h64 := log_sixtyfour_lt_five; rw [show (64 / (1 : ℝ) ^ 2 : ℝ) = 64 by norm_num]; linarith
  have hempty : {ω | ∃ j : ℕ, 900 < fairCoinWalk j ω - fairCoinWalk 0 ω ∧
      predictableQuadVariation fairCoinWalk fairCoinFiltration μ j ω ≤ 8100} = ∅ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro (_ | j) hlt _
    · simp [fairCoinWalk_zero] at hlt; norm_num at hlt
    · cases b
      · simp [fairCoinWalk_zero, fairCoinWalk_succ] at hlt; norm_num at hlt
      · simp [fairCoinWalk_zero, fairCoinWalk_succ] at hlt
  refine ⟨μ, fairCoinFiltration, fairCoinWalk, inferInstance, martingale_fairCoinWalk,
    by simp [fairCoinWalk_succ]; norm_num,
    fun k ↦ ae_of_all _ fun b ↦
      by cases k <;> cases b <;> simp [fairCoinWalk_zero, fairCoinWalk_succ],
    by norm_num, hlogδ, hempty ▸ measureReal_empty, by rw [hempty, measureReal_empty]; positivity⟩

end Witnesses

end MeasureTheory

end
