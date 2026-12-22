module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Laplace.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Yurinsky's Bernstein Concentration Inequality in Separable Real Hilbert Spaces

Yurinsky's Bernstein concentration inequality for sums and empirical averages of independent
zero-mean random vectors in a separable real Hilbert space under factorial moment growth:

1. **Yurinsky moment condition (`HasYurinskyMoments`)**: factorial moment predicate, stability,
   scaling, bounded-vector and exponential-tail product bridges, and single-summand MGF remainder
   bound `∫ (exp (t * ‖X‖) - t * ‖X‖) ≤ 1 + σ ^ 2 * t ^ 2 / (2 * (1 - t * L))`.
2. **Smooth regularized hyperbolic cosine inequality (`cosh_sqrt_norm_add_sq_le`)**: second-order
   Taylor integral bound for `s ↦ cosh (t * √(‖x + s • y‖ ^ 2 + ε ^ 2))`.
3. **Inductive MGF bounds for independent Hilbert sums**: Fubini induction on `ε > 0` and
   `ε → 0⁺` for `cosh (t * ‖∑ X_i‖)` and `exp (t * ‖∑ X_i‖)`.
4. **Yurinsky's Bernstein tail and quantile inequalities**: sum tail,
   `2 L log (2/δ) + √(2 V log (2/δ))` quantile and `1 - δ` bounds, and empirical average forms.
5. **Non-vacuity and sharpness witnesses**: unbounded Laplace-scaled orthonormal vectors on
   `EuclideanSpace ℝ (Fin 2)` and a nonzero-mean sharpness counterexample.

## Main declarations

- `ProbabilityTheory.HasYurinskyMoments`, `ProbabilityTheory.hasYurinskyMoments_def`,
  `ProbabilityTheory.hasYurinskyMoments_iff`,
  `ProbabilityTheory.HasYurinskyMoments.integral_exp_sub_one_sub_le`,
  `ProbabilityTheory.HasYurinskyMoments.integral_exp_sub_le_exp`,
  `ProbabilityTheory.hasYurinskyMoments_of_ae_norm_le`,
  `ProbabilityTheory.hasYurinskyMoments_of_exp_bound`.
- `ProbabilityTheory.cosh_sqrt_norm_add_sq_le`.
- `ProbabilityTheory.iIndepFun.integral_cosh_mul_norm_sum_le_yurinsky`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_norm_sum_le_yurinsky`.
- `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_yurinsky`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_quantile_le_yurinsky`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sum_gt_quantile_le_yurinsky`,
  `ProbabilityTheory.iIndepFun.one_sub_le_measureReal_norm_sum_lt_quantile_yurinsky`,
  `ProbabilityTheory.iIndepFun.one_sub_le_measureReal_norm_sum_le_quantile_yurinsky`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_finset_average_ge_le_yurinsky`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_average_ge_le_yurinsky`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_average_ge_quantile_le_yurinsky`,
  `ProbabilityTheory.iIndepFun.one_sub_le_measureReal_norm_average_lt_quantile_yurinsky`.
- `ProbabilityTheory.exists_nontrivial_yurinskyBernstein_witness`,
  `ProbabilityTheory.exists_nontrivial_yurinskyBernstein_nonzero_mean_witness`.

## References

* Ling Peng, Xiaohui Liu, Heng Lian, *Functional Adaptive Huber Linear Regression*,
  arXiv:2409.11053 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal Nat RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Yurinsky factorial moment condition and MGF remainder bound -/

section YurinskyMoments

/-- Yurinsky factorial moment condition: `0 ≤ σ`, `0 < L`, and for every `p ≥ 2`,
`‖X‖ ^ p ∈ L¹(μ)` with `∫ ω, ‖X ω‖ ^ p ∂μ ≤ (p ! / 2) * σ ^ 2 * L ^ (p - 2)`. -/
def HasYurinskyMoments {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (X : Ω → E) (μ : Measure Ω) (σ L : ℝ) : Prop :=
  0 ≤ σ ∧ 0 < L ∧ ∀ p : ℕ, 2 ≤ p →
    Integrable (fun ω ↦ ‖X ω‖ ^ p) μ ∧
      ∫ ω, ‖X ω‖ ^ p ∂μ ≤ ((Nat.factorial p : ℝ) / 2) * σ ^ 2 * L ^ (p - 2)

/-- Definitional unfolding of `HasYurinskyMoments`. -/
theorem hasYurinskyMoments_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (X : Ω → E) (μ : Measure Ω) (σ L : ℝ) :
    HasYurinskyMoments X μ σ L ↔
      0 ≤ σ ∧ 0 < L ∧ ∀ p : ℕ, 2 ≤ p →
        Integrable (fun ω ↦ ‖X ω‖ ^ p) μ ∧
          ∫ ω, ‖X ω‖ ^ p ∂μ ≤ ((Nat.factorial p : ℝ) / 2) * σ ^ 2 * L ^ (p - 2) :=
  Iff.rfl

/-- Characterization of `HasYurinskyMoments`. -/
@[simp, grind =]
theorem hasYurinskyMoments_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (X : Ω → E) (μ : Measure Ω) (σ L : ℝ) :
    HasYurinskyMoments X μ σ L ↔
      0 ≤ σ ∧ 0 < L ∧ ∀ p : ℕ, 2 ≤ p →
        Integrable (fun ω ↦ ‖X ω‖ ^ p) μ ∧
          ∫ ω, ‖X ω‖ ^ p ∂μ ≤ ((Nat.factorial p : ℝ) / 2) * σ ^ 2 * L ^ (p - 2) :=
  Iff.rfl

section BasicAPI

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
  {X Y : Ω → E} {σ σ' L L' : ℝ}

/-- Nonnegativity of `σ` in `HasYurinskyMoments`. -/
lemma HasYurinskyMoments.nonneg_sigma (h : HasYurinskyMoments X μ σ L) : 0 ≤ σ := h.1

/-- Strict positivity of `L` in `HasYurinskyMoments`. -/
lemma HasYurinskyMoments.pos_L (h : HasYurinskyMoments X μ σ L) : 0 < L := h.2.1

/-- Integrability of `‖X‖ ^ p` (`p ≥ 2`) under `HasYurinskyMoments`. -/
lemma HasYurinskyMoments.integrable_norm_pow (h : HasYurinskyMoments X μ σ L)
    {p : ℕ} (hp : 2 ≤ p) : Integrable (fun ω ↦ ‖X ω‖ ^ p) μ :=
  (h.2.2 p hp).1

/-- Factorial moment bound for `∫ ‖X‖ ^ p` (`p ≥ 2`) under `HasYurinskyMoments`. -/
lemma HasYurinskyMoments.integral_norm_pow_le (h : HasYurinskyMoments X μ σ L)
    {p : ℕ} (hp : 2 ≤ p) :
    ∫ ω, ‖X ω‖ ^ p ∂μ ≤ ((Nat.factorial p : ℝ) / 2) * σ ^ 2 * L ^ (p - 2) :=
  (h.2.2 p hp).2

/-- `‖X‖` is a.e. strongly measurable under `HasYurinskyMoments`. -/
lemma HasYurinskyMoments.aestronglyMeasurable_norm (h : HasYurinskyMoments X μ σ L) :
    AEStronglyMeasurable (fun ω ↦ ‖X ω‖) μ :=
  (Real.continuous_sqrt.comp_aestronglyMeasurable
    (h.integrable_norm_pow le_rfl).aestronglyMeasurable).congr
    (Eventually.of_forall fun ω ↦ Real.sqrt_sq (norm_nonneg (X ω)))

/-- `‖X‖` is integrable on a finite measure space under `HasYurinskyMoments`. -/
lemma HasYurinskyMoments.integrable_norm [IsFiniteMeasure μ] (h : HasYurinskyMoments X μ σ L) :
    Integrable (fun ω ↦ ‖X ω‖) μ :=
  ((integrable_const (1 : ℝ)).add (h.integrable_norm_pow le_rfl)).mono'
    h.aestronglyMeasurable_norm (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
      nlinarith [sq_nonneg (‖X ω‖ - 1)])

/-- Almost-everywhere congruence for `HasYurinskyMoments`. -/
theorem HasYurinskyMoments.congr (h : HasYurinskyMoments X μ σ L) (hXY : X =ᵐ[μ] Y) :
    HasYurinskyMoments Y μ σ L := by
  refine ⟨h.1, h.2.1, fun p hp ↦ ?_⟩
  have hpow : (fun ω ↦ ‖X ω‖ ^ p) =ᵐ[μ] fun ω ↦ ‖Y ω‖ ^ p :=
    hXY.mono fun ω hω ↦ by dsimp only; rw [hω]
  exact ⟨(h.integrable_norm_pow hp).congr hpow,
    (integral_congr_ae hpow).symm.trans_le (h.integral_norm_pow_le hp)⟩

/-- Almost-everywhere equivalence of `HasYurinskyMoments`. -/
lemma hasYurinskyMoments_congr (hXY : X =ᵐ[μ] Y) :
    HasYurinskyMoments X μ σ L ↔ HasYurinskyMoments Y μ σ L :=
  ⟨fun h ↦ h.congr hXY, fun h ↦ h.congr hXY.symm⟩

/-- Monotonicity of `HasYurinskyMoments` in `σ` and `L`. -/
theorem HasYurinskyMoments.mono (h : HasYurinskyMoments X μ σ L)
    (hσ : σ ≤ σ') (hL : L ≤ L') : HasYurinskyMoments X μ σ' L' := by
  refine ⟨h.1.trans hσ, h.2.1.trans_le hL, fun p hp ↦ ⟨h.integrable_norm_pow hp, ?_⟩⟩
  have hσ0 := h.nonneg_sigma
  have hL0 := h.pos_L.le
  exact (h.integral_norm_pow_le hp).trans (by gcongr)

/-- The zero vector satisfies `HasYurinskyMoments` for every `σ ≥ 0` and `L > 0`. -/
theorem HasYurinskyMoments.fun_zero (hσ : 0 ≤ σ) (hL : 0 < L) :
    HasYurinskyMoments (fun _ : Ω ↦ (0 : E)) μ σ L := by
  refine ⟨hσ, hL, fun p hp ↦ ?_⟩
  simp only [norm_zero, zero_pow (by omega : p ≠ 0)]
  exact ⟨integrable_zero _ _ _, by simp only [integral_zero]; positivity⟩

/-- Negating a random vector preserves `HasYurinskyMoments`. -/
theorem HasYurinskyMoments.neg (h : HasYurinskyMoments X μ σ L) :
    HasYurinskyMoments (-X) μ σ L :=
  ⟨h.1, h.2.1, fun p hp ↦ by simpa only [Pi.neg_apply, norm_neg] using h.2.2 p hp⟩

/-- Scalar multiplication scales `HasYurinskyMoments` to `(|c| * σ, L')` for `|c| * L ≤ L'`. -/
theorem HasYurinskyMoments.smul_of_le [NormedSpace ℝ E] (h : HasYurinskyMoments X μ σ L) (c : ℝ)
    (hL' : 0 < L') (hcL : |c| * L ≤ L') :
    HasYurinskyMoments (fun ω ↦ c • X ω) μ (|c| * σ) L' := by
  refine ⟨mul_nonneg (abs_nonneg c) h.1, hL', fun p hp ↦ ?_⟩
  have hpow : (fun ω ↦ ‖c • X ω‖ ^ p) = fun ω ↦ |c| ^ p * ‖X ω‖ ^ p := by
    ext ω; simp [norm_smul, mul_pow]
  rw [hpow, integral_const_mul]
  refine ⟨(h.integrable_norm_pow hp).const_mul _, ?_⟩
  have hcp : |c| ^ p = |c| ^ 2 * |c| ^ (p - 2) := by rw [← pow_add, Nat.add_sub_cancel' hp]
  have hmul : |c| ^ (p - 2) * L ^ (p - 2) ≤ L' ^ (p - 2) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg c) h.2.1.le) hcL (p - 2)
  calc |c| ^ p * ∫ ω, ‖X ω‖ ^ p ∂μ
      ≤ |c| ^ p * (((Nat.factorial p : ℝ) / 2) * σ ^ 2 * L ^ (p - 2)) :=
        mul_le_mul_of_nonneg_left (h.integral_norm_pow_le hp) (pow_nonneg (abs_nonneg c) p)
    _ = ((Nat.factorial p : ℝ) / 2) * (|c| * σ) ^ 2 * (|c| ^ (p - 2) * L ^ (p - 2)) := by
        rw [hcp, mul_pow]; ring
    _ ≤ ((Nat.factorial p : ℝ) / 2) * (|c| * σ) ^ 2 * L' ^ (p - 2) := by gcongr

/-- Scalar multiplication by `c ≠ 0` scales `HasYurinskyMoments` to `(|c| * σ, |c| * L)`. -/
theorem HasYurinskyMoments.smul [NormedSpace ℝ E] (h : HasYurinskyMoments X μ σ L) {c : ℝ}
    (hc : c ≠ 0) :
    HasYurinskyMoments (fun ω ↦ c • X ω) μ (|c| * σ) (|c| * L) :=
  h.smul_of_le c (mul_pos (abs_pos.mpr hc) h.2.1) le_rfl

/-- Bounded-norm vectors (`‖X‖ ≤ L` a.e. and `∫ ‖X‖ ^ 2 ∂μ ≤ σ ^ 2`) satisfy
`HasYurinskyMoments X μ σ L`. -/
theorem hasYurinskyMoments_of_ae_norm_le [IsFiniteMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hσ : 0 ≤ σ) (hL : 0 < L)
    (h_bound : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ L) (h_sq : ∫ ω, ‖X ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    HasYurinskyMoments X μ σ L := by
  refine ⟨hσ, hL, fun p hp ↦ ?_⟩
  have hint : Integrable (fun ω ↦ ‖X ω‖ ^ p) μ :=
    (integrable_const (L ^ p)).mono' (hX.norm.pow p) (h_bound.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]
      exact pow_le_pow_left₀ (norm_nonneg _) hω p)
  have hint2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ :=
    (integrable_const (L ^ 2)).mono' (hX.norm.pow 2) (h_bound.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have hpt : ∀ᵐ ω ∂μ, ‖X ω‖ ^ p ≤ L ^ (p - 2) * ‖X ω‖ ^ 2 := by
    filter_upwards [h_bound] with ω hω
    calc ‖X ω‖ ^ p = ‖X ω‖ ^ (p - 2) * ‖X ω‖ ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hp]
      _ ≤ L ^ (p - 2) * ‖X ω‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hω _) (sq_nonneg _)
  have hfac : (1 : ℝ) ≤ (Nat.factorial p : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (Nat.factorial p : ℝ) := by exact_mod_cast (by simpa using Nat.factorial_le hp)
    linarith
  refine ⟨hint, ?_⟩
  calc ∫ ω, ‖X ω‖ ^ p ∂μ
      ≤ ∫ ω, L ^ (p - 2) * ‖X ω‖ ^ 2 ∂μ := integral_mono_ae hint (hint2.const_mul _) hpt
    _ = L ^ (p - 2) * ∫ ω, ‖X ω‖ ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ L ^ (p - 2) * σ ^ 2 := mul_le_mul_of_nonneg_left h_sq (pow_nonneg hL.le _)
    _ ≤ ((Nat.factorial p : ℝ) / 2) * (L ^ (p - 2) * σ ^ 2) :=
        le_mul_of_one_le_left (mul_nonneg (pow_nonneg hL.le _) (sq_nonneg _)) hfac
    _ = ((Nat.factorial p : ℝ) / 2) * σ ^ 2 * L ^ (p - 2) := by ring

end BasicAPI

section MGFRemainder

private lemma hasSum_real_exp_div (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ m / (m ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

private lemma exp_sub_one_sub_eq_tsum_tail (x : ℝ) :
    Real.exp x - 1 - x = ∑' k : ℕ, x ^ (k + 2) / ((k + 2)! : ℝ) := by
  have hs := hasSum_real_exp_div x
  have hsplit := hs.summable.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, hs.tsum_eq] at hsplit
  norm_num at hsplit; linarith

private lemma integral_exp_sub_one_sub_norm_aux {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → E} {σ L t : ℝ}
    (h : HasYurinskyMoments X μ σ L) (ht₀ : 0 ≤ t) (htL : t * L < 1) :
    Integrable (fun ω ↦ Real.exp (t * ‖X ω‖)) μ ∧
      ∫ ω, (Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖) ∂μ ≤
        σ ^ 2 * t ^ 2 / (2 * (1 - t * L)) := by
  have hnorm_meas : AEMeasurable (fun ω ↦ ‖X ω‖) μ := h.aestronglyMeasurable_norm.aemeasurable
  let g : ℕ → Ω → ℝ := fun k ω ↦ (t * ‖X ω‖) ^ (k + 2) / ((k + 2)! : ℝ)
  have hg_nonneg (k : ℕ) (ω : Ω) : 0 ≤ g k ω := by dsimp only [g]; positivity
  have hg_int (k : ℕ) : Integrable (g k) μ := by
    rw [show g k = fun ω ↦ (t ^ (k + 2) / ((k + 2)! : ℝ)) * ‖X ω‖ ^ (k + 2) by
      ext ω; dsimp only [g]; rw [mul_pow]; ring]
    exact (h.integrable_norm_pow (by omega)).const_mul _
  have hg_bound (k : ℕ) : ∫ ω, g k ω ∂μ ≤ (σ ^ 2 * t ^ 2 / 2) * (t * L) ^ k := by
    rw [show g k = fun ω ↦ (t ^ (k + 2) / ((k + 2)! : ℝ)) * ‖X ω‖ ^ (k + 2) by
      ext ω; dsimp only [g]; rw [mul_pow]; ring, integral_const_mul]
    have hmom := h.integral_norm_pow_le (p := k + 2) (by omega)
    rw [Nat.add_sub_cancel] at hmom
    have hfac : (0 : ℝ) < ((k + 2)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    refine (mul_le_mul_of_nonneg_left hmom (by positivity)).trans_eq ?_
    rw [pow_add, mul_pow]; field_simp [hfac.ne']
  have htsum_bound : Summable (fun k : ℕ ↦ (σ ^ 2 * t ^ 2 / 2) * (t * L) ^ k) :=
    (summable_geometric_of_lt_one (mul_nonneg ht₀ h.pos_L.le) htL).mul_left _
  have hg_sum : Summable (fun k : ℕ ↦ ∫ ω, g k ω ∂μ) :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg (hg_nonneg k)) hg_bound htsum_bound
  have hrem_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖) μ :=
    (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).comp_aemeasurable
      hnorm_meas).sub aemeasurable_const |>.sub
      (hnorm_meas.const_mul t)).aestronglyMeasurable
  have h_lint_le :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖) ∂μ ≤
        ENNReal.ofReal (σ ^ 2 * t ^ 2 / (2 * (1 - t * L))) := by
    have hpt (ω : Ω) : ENNReal.ofReal (Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖) =
        ∑' k : ℕ, ENNReal.ofReal (g k ω) := by
      rw [exp_sub_one_sub_eq_tsum_tail]
      exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nonneg k ω)
        ((hasSum_real_exp_div (t * ‖X ω‖)).summable.comp_injective (add_left_injective 2))
    simp_rw [hpt]
    rw [lintegral_tsum fun k ↦ (hg_int k).aemeasurable.ennreal_ofReal]
    have h_eq (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (g k ω) ∂μ = ENNReal.ofReal (∫ ω, g k ω ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hg_int k)
        (Eventually.of_forall (hg_nonneg k))).symm
    simp_rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg (hg_nonneg k)) hg_sum]
    refine ENNReal.ofReal_le_ofReal ((hg_sum.tsum_le_tsum hg_bound htsum_bound).trans_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg ht₀ h.pos_L.le) htL]
    field_simp [(sub_pos.mpr htL).ne']
  have h_rem_int : Integrable (fun ω ↦ Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖) μ := by
    refine ⟨hrem_meas, ?_⟩
    change (∫⁻ ω, ‖Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖‖ₑ ∂μ) < ⊤
    simp_rw [fun ω ↦ Real.eNorm_eq_ofReal (by
      linarith [Real.add_one_le_exp (t * ‖X ω‖)] : 0 ≤ Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖)]
    exact h_lint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · rw [show (fun ω ↦ Real.exp (t * ‖X ω‖)) =
        fun ω ↦ (Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖) + (1 + t * ‖X ω‖) by ext ω; ring]
    exact h_rem_int.add ((integrable_const (1 : ℝ)).add (h.integrable_norm.const_mul t))
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ by
        change 0 ≤ Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖
        linarith [Real.add_one_le_exp (t * ‖X ω‖)]) hrem_meas]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (by positivity) (by linarith)) h_lint_le

/-- Under `HasYurinskyMoments X μ σ L` on a finite measure space, `exp (t * ‖X‖)` is integrable
for every `0 ≤ t` with `t * L < 1`. -/
theorem HasYurinskyMoments.integrable_exp_mul_norm {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → E} {σ L t : ℝ}
    (h : HasYurinskyMoments X μ σ L) (ht₀ : 0 ≤ t) (htL : t * L < 1) :
    Integrable (fun ω ↦ Real.exp (t * ‖X ω‖)) μ :=
  (integral_exp_sub_one_sub_norm_aux h ht₀ htL).1

/-- **Single-summand Yurinsky MGF remainder bound**: under `HasYurinskyMoments X μ σ L` on a
probability space, for `0 ≤ t` with `t * L < 1`, `exp (t * ‖X‖)` is integrable and
`∫ ω, (exp (t * ‖X ω‖) - t * ‖X ω‖) ∂μ ≤ 1 + σ ^ 2 * t ^ 2 / (2 * (1 - t * L))`. -/
theorem HasYurinskyMoments.integral_exp_sub_one_sub_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} {σ L t : ℝ}
    (h : HasYurinskyMoments X μ σ L) (ht₀ : 0 ≤ t) (htL : t * L < 1) :
    Integrable (fun ω ↦ Real.exp (t * ‖X ω‖)) μ ∧
      ∫ ω, (Real.exp (t * ‖X ω‖) - t * ‖X ω‖) ∂μ ≤
        1 + σ ^ 2 * t ^ 2 / (2 * (1 - t * L)) := by
  obtain ⟨hexp_int, hrem_le⟩ := integral_exp_sub_one_sub_norm_aux h ht₀ htL
  refine ⟨hexp_int, ?_⟩
  have hrem_int : Integrable (fun ω ↦ Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖) μ :=
    (hexp_int.sub (integrable_const 1)).sub (h.integrable_norm.const_mul t)
  rw [show (fun ω ↦ Real.exp (t * ‖X ω‖) - t * ‖X ω‖) =
      fun ω ↦ (Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖) + 1 by ext ω; ring,
    integral_add hrem_int (integrable_const 1), integral_const, smul_eq_mul, probReal_univ, mul_one]
  linarith

/-- Exponential form of `HasYurinskyMoments.integral_exp_sub_one_sub_le`:
`∫ ω, (exp (t * ‖X ω‖) - t * ‖X ω‖) ∂μ ≤ exp (σ ^ 2 * t ^ 2 / (2 * (1 - t * L)))`. -/
theorem HasYurinskyMoments.integral_exp_sub_le_exp {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} {σ L t : ℝ}
    (h : HasYurinskyMoments X μ σ L) (ht₀ : 0 ≤ t) (htL : t * L < 1) :
    ∫ ω, (Real.exp (t * ‖X ω‖) - t * ‖X ω‖) ∂μ ≤
      Real.exp (σ ^ 2 * t ^ 2 / (2 * (1 - t * L))) :=
  (h.integral_exp_sub_one_sub_le ht₀ htL).2.trans
    (by linarith [Real.add_one_le_exp (σ ^ 2 * t ^ 2 / (2 * (1 - t * L)))])

end MGFRemainder

section ProductBridge

private lemma factorial_le_factorial_two_mul {m : ℕ} (hm : 1 ≤ m) :
    Nat.factorial m ≤ Nat.factorial (2 * m) / 2 := by
  have h2m : 2 * m = (2 * m - 1) + 1 := by omega
  have hmul : 2 * Nat.factorial m ≤ 2 * m * Nat.factorial (2 * m - 1) :=
    Nat.mul_le_mul (by omega) (Nat.factorial_le (by omega))
  have hfac : Nat.factorial (2 * m) = 2 * m * Nat.factorial (2 * m - 1) := by
    conv_lhs => rw [h2m, Nat.factorial_succ]; rw [← h2m]
  omega

private lemma factorial_mul_add_two_le_factorial_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) :
    Nat.factorial m * (m + 2) ≤ Nat.factorial (2 * m + 1) / 2 := by
  have hstep : 2 * (Nat.factorial m * (m + 2)) ≤
      (2 * m + 1) * (2 * m * Nat.factorial (2 * m - 1)) := by
    calc 2 * (Nat.factorial m * (m + 2))
        = (m + 2) * (2 * Nat.factorial m) := by ring
      _ ≤ (2 * m + 1) * (2 * m * Nat.factorial (2 * m - 1)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.factorial_le (by omega)))
  have hfac : Nat.factorial (2 * m + 1) =
      (2 * m + 1) * (2 * m * Nat.factorial (2 * m - 1)) := by
    rw [Nat.factorial_succ]
    have h2m : 2 * m = (2 * m - 1) + 1 := by omega
    conv_lhs => rhs; rw [h2m, Nat.factorial_succ, ← h2m]
  omega

private lemma pow_div_factorial_le_exp_of_nonneg {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    u ^ m ≤ (Nat.factorial m : ℝ) * Real.exp u :=
  ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
    (Real.pow_div_factorial_le_exp u hu m)).trans_eq (mul_comm _ _)

private lemma sqrt_rpow_le_factorial_mul_exp {p : ℕ} (hp : 3 ≤ p) {c₁ K₀ z : ℝ}
    (hc₁ : 0 < c₁) (hKz : K₀ < z) (hz0 : 0 ≤ z) :
    (Real.sqrt z) ^ p ≤
      ((Nat.factorial p : ℝ) / 2) * (2 / c₁) * (Real.sqrt (2 / c₁)) ^ (p - 2) *
        (Real.exp (c₁ * z) * Real.exp (-(c₁ * K₀ / 2))) := by
  set u : ℝ := (c₁ / 2) * z
  set R : ℝ := Real.sqrt (2 / c₁)
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) hz0
  have hR_sq : R ^ 2 = 2 / c₁ := Real.sq_sqrt (by positivity)
  have hsqrt_eq : Real.sqrt z = R * Real.sqrt u := by
    rw [show z = (2 / c₁) * u by dsimp only [u]; field_simp [hc₁.ne'],
      Real.sqrt_mul (by positivity)]
  have hexp_u : Real.exp u ≤ Real.exp (c₁ * z) * Real.exp (-(c₁ * K₀ / 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp]; dsimp only [u]; nlinarith
  rcases Nat.even_or_odd' p with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have h_u_pow : (Real.sqrt z) ^ (2 * m) = (2 / c₁) * R ^ (2 * m - 2) * u ^ m := by
      set k : ℕ := 2 * m - 2
      have hk : 2 * m = 2 + k := by omega
      have hR_pow : R ^ (2 * m) = (2 / c₁) * R ^ k := by rw [hk, pow_add, hR_sq]
      have hu_pow : Real.sqrt u ^ (2 * m) = u ^ m := by rw [pow_mul, Real.sq_sqrt hu0]
      rw [hsqrt_eq, mul_pow, hR_pow, hu_pow]
    have h_fac : (Nat.factorial m : ℝ) ≤ (Nat.factorial (2 * m) : ℝ) / 2 := by
      have : (2 : ℝ) * (Nat.factorial m : ℝ) ≤ (Nat.factorial (2 * m) : ℝ) := by
        exact_mod_cast (by have := factorial_le_factorial_two_mul hm; omega :
          2 * Nat.factorial m ≤ Nat.factorial (2 * m))
      linarith
    have hum := (pow_div_factorial_le_exp_of_nonneg hu0 m).trans
      (mul_le_mul_of_nonneg_left hexp_u (Nat.cast_nonneg _))
    rw [h_u_pow]
    calc (2 / c₁) * R ^ (2 * m - 2) * u ^ m
        ≤ (2 / c₁) * R ^ (2 * m - 2) *
            ((Nat.factorial m : ℝ) * (Real.exp (c₁ * z) * Real.exp (-(c₁ * K₀ / 2)))) := by gcongr
      _ ≤ ((Nat.factorial (2 * m) : ℝ) / 2) * (2 / c₁) * R ^ (2 * m - 2) *
            (Real.exp (c₁ * z) * Real.exp (-(c₁ * K₀ / 2))) := by
          have := mul_le_mul_of_nonneg_left h_fac (by positivity :
            0 ≤ (2 / c₁) * R ^ (2 * m - 2) * (Real.exp (c₁ * z) * Real.exp (-(c₁ * K₀ / 2))))
          linarith
  · have hm : 1 ≤ m := by omega
    have h_u_pow : (Real.sqrt z) ^ (2 * m + 1) =
        (2 / c₁) * R ^ (2 * m + 1 - 2) * (u ^ m * Real.sqrt u) := by
      set k : ℕ := 2 * m - 1
      have hk : 2 * m + 1 = 2 + k := by omega
      have hR_pow : R ^ (2 * m + 1) = (2 / c₁) * R ^ k := by rw [hk, pow_add, hR_sq]
      have hu_pow : Real.sqrt u ^ (2 * m + 1) = u ^ m * Real.sqrt u := by
        rw [pow_succ, pow_mul, Real.sq_sqrt hu0, mul_comm]
      rw [hsqrt_eq, mul_pow, hR_pow, hu_pow, show 2 * m + 1 - 2 = k by omega]
    have hsqrt_le : Real.sqrt u ≤ 1 + u := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hpow_sum : u ^ m * Real.sqrt u ≤ u ^ m + u ^ (m + 1) := by
      simpa [mul_add, pow_succ] using mul_le_mul_of_nonneg_left hsqrt_le (pow_nonneg hu0 m)
    have hsum_exp : u ^ m + u ^ (m + 1) ≤
        ((Nat.factorial m : ℝ) * ((m : ℝ) + 2)) *
          (Real.exp (c₁ * z) * Real.exp (-(c₁ * K₀ / 2))) := by
      have hm0 := pow_div_factorial_le_exp_of_nonneg hu0 m
      have hm1 := pow_div_factorial_le_exp_of_nonneg hu0 (m + 1)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at hm1
      have h_le_e : u ^ m + u ^ (m + 1) ≤ ((Nat.factorial m : ℝ) * ((m : ℝ) + 2)) * Real.exp u := by
        linarith [show (Nat.factorial m : ℝ) + ((m : ℝ) + 1) * (Nat.factorial m : ℝ) =
          (Nat.factorial m : ℝ) * ((m : ℝ) + 2) by ring]
      exact h_le_e.trans (mul_le_mul_of_nonneg_left hexp_u (by positivity))
    have h_fac : (Nat.factorial m : ℝ) * ((m : ℝ) + 2) ≤ (Nat.factorial (2 * m + 1) : ℝ) / 2 := by
      have : (2 : ℝ) * ((Nat.factorial m : ℝ) * ((m : ℝ) + 2)) ≤
          (Nat.factorial (2 * m + 1) : ℝ) := by
        exact_mod_cast (by have := factorial_mul_add_two_le_factorial_two_mul_add_one hm; omega :
          2 * (Nat.factorial m * (m + 2)) ≤ Nat.factorial (2 * m + 1))
      linarith
    rw [h_u_pow]
    calc (2 / c₁) * R ^ (2 * m + 1 - 2) * (u ^ m * Real.sqrt u)
        ≤ (2 / c₁) * R ^ (2 * m + 1 - 2) *
            (((Nat.factorial m : ℝ) * ((m : ℝ) + 2)) *
              (Real.exp (c₁ * z) * Real.exp (-(c₁ * K₀ / 2)))) :=
          mul_le_mul_of_nonneg_left (hpow_sum.trans hsum_exp) (by positivity)
      _ ≤ ((Nat.factorial (2 * m + 1) : ℝ) / 2) * (2 / c₁) * R ^ (2 * m + 1 - 2) *
            (Real.exp (c₁ * z) * Real.exp (-(c₁ * K₀ / 2))) := by
          have := mul_le_mul_of_nonneg_left h_fac (by positivity :
            0 ≤ (2 / c₁) * R ^ (2 * m + 1 - 2) *
              (Real.exp (c₁ * z) * Real.exp (-(c₁ * K₀ / 2))))
          linarith

/-- **Exponential-tail product bridge to `HasYurinskyMoments`**: if `‖X ω‖ ≤ |η ω| * √(Z ω)` a.e.
with `0 ≤ Z` a.e., `|η| ≤ M` a.e., `∫ η ^ 2 * Z ∂μ ≤ v` (`0 < v`), and
`∫ exp (c₁ * Z) ∂μ ≤ exp (C₁ * N)` (`0 < c₁`), then `HasYurinskyMoments X μ (√(2 * v)) L` for any
`L ≥ M * √((2 / c₁) * (1 + max 0 (C₁ * N) + log (1 + 2 * M ^ 2 / (c₁ * v))))` (`0 < L`). -/
theorem hasYurinskyMoments_of_exp_bound {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {X : Ω → E} {η Z : Ω → ℝ}
    {M v c₁ C₁ N L : ℝ}
    (hX : AEStronglyMeasurable X μ)
    (hZ : ∀ᵐ ω ∂μ, 0 ≤ Z ω)
    (hX_le : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ |η ω| * Real.sqrt (Z ω))
    (hM : 0 ≤ M)
    (hη_le : ∀ᵐ ω ∂μ, |η ω| ≤ M)
    (hηZ_int : Integrable (fun ω ↦ η ω ^ 2 * Z ω) μ)
    (hv_pos : 0 < v)
    (hv_le : ∫ ω, η ω ^ 2 * Z ω ∂μ ≤ v)
    (hc₁ : 0 < c₁)
    (hZ_exp_int : Integrable (fun ω ↦ Real.exp (c₁ * Z ω)) μ)
    (hZ_exp_le : ∫ ω, Real.exp (c₁ * Z ω) ∂μ ≤ Real.exp (C₁ * N))
    (hL_pos : 0 < L)
    (hL_ge : M * Real.sqrt ((2 / c₁) *
      (1 + max 0 (C₁ * N) + Real.log (1 + 2 * M ^ 2 / (c₁ * v)))) ≤ L) :
    HasYurinskyMoments X μ (Real.sqrt (2 * v)) L := by
  refine ⟨Real.sqrt_nonneg _, hL_pos, fun p hp ↦ ?_⟩
  rcases eq_or_lt_of_le hp with rfl | hp3
  · have hpt : ∀ᵐ ω ∂μ, ‖X ω‖ ^ 2 ≤ η ω ^ 2 * Z ω := by
      filter_upwards [hZ, hX_le] with ω hZω hXω
      calc ‖X ω‖ ^ 2 ≤ (|η ω| * Real.sqrt (Z ω)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hXω 2
        _ = η ω ^ 2 * Z ω := by rw [mul_pow, sq_abs, Real.sq_sqrt hZω]
    have hint2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ := hηZ_int.mono' (hX.norm.pow 2)
      (hpt.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
    refine ⟨hint2, ?_⟩
    have hle := (integral_mono_ae hint2 hηZ_int hpt).trans hv_le
    have hfac2 : ((Nat.factorial 2 : ℝ) / 2) = 1 := by norm_num
    rw [hfac2, Nat.sub_self, pow_zero, one_mul, mul_one, Real.sq_sqrt (by positivity)]; linarith
  · set A : ℝ := Real.log (1 + 2 * M ^ 2 / (c₁ * v))
    have hA_nonneg : 0 ≤ A := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    set B0 : ℝ := max 0 (C₁ * N)
    set K₀ : ℝ := (2 / c₁) * (B0 + A)
    set R : ℝ := Real.sqrt (2 / c₁)
    have hMK_le : M * Real.sqrt K₀ ≤ L := le_trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) hM) hL_ge
    have hMR_le : M * R ≤ L := by
      refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hM) hL_ge
      calc 2 / c₁ = (2 / c₁) * 1 := by ring
        _ ≤ (2 / c₁) * (1 + B0 + A) := mul_le_mul_of_nonneg_left
            (by linarith [le_max_left (0 : ℝ) (C₁ * N), hA_nonneg]) (by positivity)
    set C_tail : ℝ := ((Nat.factorial p : ℝ) / 2) * (2 * M ^ 2 / c₁) * L ^ (p - 2) *
      Real.exp (-(c₁ * K₀ / 2))
    have hpt : ∀ᵐ ω ∂μ, ‖X ω‖ ^ p ≤
        L ^ (p - 2) * (η ω ^ 2 * Z ω) + C_tail * Real.exp (c₁ * Z ω) := by
      filter_upwards [hZ, hX_le, hη_le] with ω hZω hXω hηω
      have h_nn1 : 0 ≤ L ^ (p - 2) * (η ω ^ 2 * Z ω) :=
        mul_nonneg (pow_nonneg hL_pos.le _) (mul_nonneg (sq_nonneg _) hZω)
      have h_nn2 : 0 ≤ C_tail * Real.exp (c₁ * Z ω) := by dsimp only [C_tail]; positivity
      rcases le_or_gt (Z ω) K₀ with hle | hgt
      · have h_base : |η ω| * Real.sqrt (Z ω) ≤ L :=
          (mul_le_mul hηω (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _) hM).trans hMK_le
        have h_small : ‖X ω‖ ^ p ≤ L ^ (p - 2) * (η ω ^ 2 * Z ω) := by
          calc ‖X ω‖ ^ p ≤ (|η ω| * Real.sqrt (Z ω)) ^ p := pow_le_pow_left₀ (norm_nonneg _) hXω p
            _ = (|η ω| * Real.sqrt (Z ω)) ^ 2 * (|η ω| * Real.sqrt (Z ω)) ^ (p - 2) := by
                conv_lhs => rw [show p = 2 + (p - 2) by omega, pow_add]
            _ ≤ (η ω ^ 2 * Z ω) * L ^ (p - 2) := by
                rw [mul_pow, sq_abs, Real.sq_sqrt hZω]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) h_base _) (by positivity)
            _ = L ^ (p - 2) * (η ω ^ 2 * Z ω) := by ring
        linarith
      · have hM_pow : M ^ p * R ^ (p - 2) ≤ M ^ 2 * L ^ (p - 2) := by
          rw [show M ^ p = M ^ 2 * M ^ (p - 2) by
            rw [← pow_add, Nat.add_sub_cancel' (by omega : 2 ≤ p)], mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMR_le _) (sq_nonneg _)
        have h_large : ‖X ω‖ ^ p ≤ C_tail * Real.exp (c₁ * Z ω) := by
          calc ‖X ω‖ ^ p ≤ (|η ω| * Real.sqrt (Z ω)) ^ p := pow_le_pow_left₀ (norm_nonneg _) hXω p
            _ = |η ω| ^ p * (Real.sqrt (Z ω)) ^ p := mul_pow _ _ _
            _ ≤ M ^ p * (Real.sqrt (Z ω)) ^ p :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hηω p)
                  (pow_nonneg (Real.sqrt_nonneg _) p)
            _ ≤ M ^ p * (((Nat.factorial p : ℝ) / 2) * (2 / c₁) * R ^ (p - 2) *
                  (Real.exp (c₁ * Z ω) * Real.exp (-(c₁ * K₀ / 2)))) :=
                mul_le_mul_of_nonneg_left
                  (sqrt_rpow_le_factorial_mul_exp hp3 hc₁ hgt hZω) (pow_nonneg hM p)
            _ = ((Nat.factorial p : ℝ) / 2) * (2 / c₁) * (M ^ p * R ^ (p - 2)) *
                  Real.exp (-(c₁ * K₀ / 2)) * Real.exp (c₁ * Z ω) := by ring
            _ ≤ ((Nat.factorial p : ℝ) / 2) * (2 / c₁) * (M ^ 2 * L ^ (p - 2)) *
                  Real.exp (-(c₁ * K₀ / 2)) * Real.exp (c₁ * Z ω) := by gcongr
            _ = C_tail * Real.exp (c₁ * Z ω) := by dsimp only [C_tail]; ring
        linarith
    have hint_dom : Integrable (fun ω ↦ L ^ (p - 2) * (η ω ^ 2 * Z ω) +
        C_tail * Real.exp (c₁ * Z ω)) μ := (hηZ_int.const_mul _).add (hZ_exp_int.const_mul _)
    have hint_p : Integrable (fun ω ↦ ‖X ω‖ ^ p) μ := hint_dom.mono' (hX.norm.pow p)
      (hpt.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]; exact hω)
    refine ⟨hint_p, ?_⟩
    have h_exp_tail_const :
        (2 * M ^ 2 / c₁) * Real.exp (C₁ * N) * Real.exp (-(c₁ * K₀ / 2)) ≤ v := by
      have hcK : c₁ * K₀ / 2 = B0 + A := by dsimp only [K₀]; field_simp [hc₁.ne']
      have hB_le : Real.exp (C₁ * N) * Real.exp (-B0) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]; linarith [le_max_right (0 : ℝ) (C₁ * N)]
      have hA_le : (2 * M ^ 2 / c₁) * Real.exp (-A) ≤ v := by
        have h1pos : 0 < 1 + 2 * M ^ 2 / (c₁ * v) := by
          linarith [show (0 : ℝ) ≤ 2 * M ^ 2 / (c₁ * v) by positivity]
        rw [Real.exp_neg, Real.exp_log h1pos, mul_inv_le_iff₀ h1pos,
          show v * (1 + 2 * M ^ 2 / (c₁ * v)) = v + 2 * M ^ 2 / c₁ by
            field_simp [hv_pos.ne', hc₁.ne']]; linarith
      calc (2 * M ^ 2 / c₁) * Real.exp (C₁ * N) * Real.exp (-(c₁ * K₀ / 2))
          = (2 * M ^ 2 / c₁) * (Real.exp (C₁ * N) * Real.exp (-B0)) * Real.exp (-A) := by
            rw [hcK, neg_add, Real.exp_add]; ring
        _ ≤ (2 * M ^ 2 / c₁) * 1 * Real.exp (-A) := by gcongr
        _ ≤ v := by simpa using hA_le
    have h_fac_ge : (1 : ℝ) ≤ (Nat.factorial p : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (Nat.factorial p : ℝ) := by
        exact_mod_cast (by simpa using Nat.factorial_le (by omega : 2 ≤ p))
      linarith
    have hL_le_fac : L ^ (p - 2) ≤ ((Nat.factorial p : ℝ) / 2) * L ^ (p - 2) :=
      le_mul_of_one_le_left (by positivity) h_fac_ge
    calc ∫ ω, ‖X ω‖ ^ p ∂μ
        ≤ ∫ ω, (L ^ (p - 2) * (η ω ^ 2 * Z ω) + C_tail * Real.exp (c₁ * Z ω)) ∂μ :=
          integral_mono_ae hint_p hint_dom hpt
      _ = L ^ (p - 2) * ∫ ω, η ω ^ 2 * Z ω ∂μ + C_tail * ∫ ω, Real.exp (c₁ * Z ω) ∂μ := by
          rw [integral_add (hηZ_int.const_mul _) (hZ_exp_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ L ^ (p - 2) * v + C_tail * Real.exp (C₁ * N) := by
          have hCnn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
          gcongr
      _ = L ^ (p - 2) * v + ((Nat.factorial p : ℝ) / 2) * L ^ (p - 2) *
            ((2 * M ^ 2 / c₁) * Real.exp (C₁ * N) * Real.exp (-(c₁ * K₀ / 2))) := by
          dsimp only [C_tail]; ring
      _ ≤ L ^ (p - 2) * v + ((Nat.factorial p : ℝ) / 2) * L ^ (p - 2) * v := by gcongr
      _ ≤ ((Nat.factorial p : ℝ) / 2) * L ^ (p - 2) * v +
            ((Nat.factorial p : ℝ) / 2) * L ^ (p - 2) * v := by gcongr
      _ = ((Nat.factorial p : ℝ) / 2) * (Real.sqrt (2 * v)) ^ 2 * L ^ (p - 2) := by
          rw [Real.sq_sqrt (by positivity)]; ring

end ProductBridge

end YurinskyMoments

/-! ### 2. Smooth regularized hyperbolic cosine inequality -/

section SmoothCoshInequality

private lemma sinh_le_mul_cosh {r : ℝ} (hr : 0 ≤ r) : Real.sinh r ≤ r * Real.cosh r := by
  let f : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
  have hderiv (x : ℝ) : HasDerivAt f (x * Real.sinh x) x :=
    (((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub
      (Real.hasDerivAt_sinh x)).congr_deriv (by simp only [id_eq]; ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop : Continuous f).continuousOn
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]; intro x (hx : 0 < x); rw [(hderiv x).deriv]
    exact mul_nonneg hx.le (Real.sinh_nonneg_iff.mpr hx.le)
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hr hr
  dsimp only [f] at hle; rw [Real.sinh_zero, zero_mul, sub_zero] at hle; linarith

private lemma cosh_add_le_cosh_mul_exp (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Real.cosh (a + b) ≤ Real.cosh a * Real.exp b := by
  rw [Real.cosh_eq, Real.cosh_eq, show -(a + b) = -a + -b by ring, Real.exp_add, Real.exp_add]
  nlinarith [Real.exp_le_exp.mpr (by linarith : -b ≤ b), Real.exp_pos (-a)]

private lemma cosh_le_cosh_of_nonneg_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b :=
  Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]; exact hab)

private lemma exp_sub_one_sub_eq_sq_mul_intervalIntegral (r : ℝ) :
    Real.exp r - 1 - r = r ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * r) := by
  let F : ℝ → ℝ := fun s ↦ ((1 - s) * r + 1) * Real.exp (s * r)
  let f' : ℝ → ℝ := fun s ↦ r ^ 2 * ((1 - s) * Real.exp (s * r))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f' s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * r + 1) (-r) s := by
      simpa using (((hasDerivAt_id s).const_sub 1).mul_const r).add_const 1
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * r)) (r * Real.exp (s * r)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).mul_const r).exp
    convert h1.mul h2 using 1; dsimp only [f']; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by dsimp only [f']; fun_prop) 0 1)
  dsimp only [f', F] at hftc
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc]; simp only [sub_self, zero_mul, zero_add, Real.exp_zero, mul_one, sub_zero, one_mul]
  ring

/-- **Smooth regularized hyperbolic cosine inequality** in a real inner product space:
for all `x y : H`, `t ≥ 0`, and `ε > 0`,
`cosh (t * √(‖x + y‖ ^ 2 + ε ^ 2)) ≤ cosh (t * √(‖x‖ ^ 2 + ε ^ 2)) * (exp (t * ‖y‖) - t * ‖y‖)`
`+ (t * sinh (t * √(‖x‖ ^ 2 + ε ^ 2)) / √(‖x‖ ^ 2 + ε ^ 2)) * ⟪x, y⟫`. -/
theorem cosh_sqrt_norm_add_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    Real.cosh (t * Real.sqrt (‖x + y‖ ^ 2 + ε ^ 2)) ≤
      Real.cosh (t * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) * (Real.exp (t * ‖y‖) - t * ‖y‖) +
        (t * Real.sinh (t * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) / Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) *
          ⟪x, y⟫ := by
  let a : ℝ := ‖x‖ ^ 2 + ε ^ 2
  let b : ℝ := ⟪x, y⟫
  let c : ℝ := ‖y‖ ^ 2
  let q : ℝ → ℝ := fun s ↦ a + 2 * b * s + c * s ^ 2
  have hq_eq (s : ℝ) : q s = ‖x + s • y‖ ^ 2 + ε ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [q, a, b, c]; ring
  have hq_pos (s : ℝ) : 0 < q s := by rw [hq_eq]; positivity
  let u : ℝ → ℝ := fun s ↦ Real.sqrt (q s)
  have hu_pos (s : ℝ) : 0 < u s := Real.sqrt_pos.mpr (hq_pos s)
  have hu_sq (s : ℝ) : u s ^ 2 = q s := Real.sq_sqrt (hq_pos s).le
  let u₁ : ℝ → ℝ := fun s ↦ (b + c * s) / u s
  let u₂ : ℝ → ℝ := fun s ↦ (c * q s - (b + c * s) ^ 2) / (u s) ^ 3
  have hq_deriv (s : ℝ) : HasDerivAt q (2 * (b + c * s)) s :=
    ((((hasDerivAt_id s).const_mul (2 * b)).const_add a).fun_add
      (((hasDerivAt_id s).fun_pow 2).const_mul c)).congr_deriv (by simp only [id_eq]; ring)
  have hu_deriv (s : ℝ) : HasDerivAt u (u₁ s) s :=
    ((Real.hasDerivAt_sqrt (hq_pos s).ne').comp s (hq_deriv s)).congr_deriv
      (by dsimp only [u₁, u]; field_simp [(hu_pos s).ne'])
  have hu₁_deriv (s : ℝ) : HasDerivAt u₁ (u₂ s) s := by
    refine ((((hasDerivAt_id s).const_mul c).const_add b).fun_div (hu_deriv s)
      (hu_pos s).ne').congr_deriv ?_
    dsimp only [u₂, u₁]; simp only [id_eq]; rw [← hu_sq s]; field_simp [(hu_pos s).ne']
  let h : ℝ → ℝ := fun s ↦ Real.cosh (t * u s)
  let h₁ : ℝ → ℝ := fun s ↦ t * Real.sinh (t * u s) * u₁ s
  let h₂ : ℝ → ℝ := fun s ↦
    t ^ 2 * Real.cosh (t * u s) * (u₁ s) ^ 2 + t * Real.sinh (t * u s) * u₂ s
  have hh_deriv (s : ℝ) : HasDerivAt h (h₁ s) s :=
    ((hu_deriv s).const_mul t).cosh.congr_deriv (by dsimp only [h₁]; ring)
  have hh₁_deriv (s : ℝ) : HasDerivAt h₁ (h₂ s) s := by
    have hsinh : HasDerivAt (fun r : ℝ ↦ t * Real.sinh (t * u r))
        (t ^ 2 * Real.cosh (t * u s) * u₁ s) s :=
      (((hu_deriv s).const_mul t).sinh.const_mul t).congr_deriv (by ring)
    exact (hsinh.fun_mul (hu₁_deriv s)).congr_deriv (by dsimp only [h₂]; ring)
  have hh₂_cont : Continuous h₂ := by
    have hu_cont : Continuous u := (by dsimp only [q]; fun_prop : Continuous q).sqrt
    have hu₁_cont : Continuous u₁ :=
      (by fun_prop : Continuous fun s ↦ b + c * s).div hu_cont fun s ↦ (hu_pos s).ne'
    have hu₂_cont : Continuous u₂ :=
      ((by fun_prop : Continuous q).const_mul c |>.sub
        ((by fun_prop : Continuous fun s ↦ b + c * s).pow 2)).div
        (hu_cont.pow 3) fun s ↦ pow_ne_zero 3 (hu_pos s).ne'
    exact ((continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul hu_cont))).mul
      (hu₁_cont.pow 2)).add
      ((continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul hu_cont))).mul
        hu₂_cont)
  have h_taylor : h 1 - h 0 - h₁ 0 = ∫ s in (0 : ℝ)..1, (1 - s) * h₂ s := by
    have hG (s : ℝ) : HasDerivAt (fun r ↦ h r + (1 - r) * h₁ r) ((1 - s) * h₂ s) s :=
      ((hh_deriv s).fun_add
        (((hasDerivAt_id s).const_sub 1).fun_mul (hh₁_deriv s))).congr_deriv
        (by simp only [id_eq]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG s)
      (((continuous_const (y := (1 : ℝ)).sub continuous_id).mul hh₂_cont).intervalIntegrable 0 1)
    linarith [hftc]
  have h_second_bound (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      h₂ s ≤ t ^ 2 * ‖y‖ ^ 2 * Real.cosh (t * u 0) * Real.exp (s * (t * ‖y‖)) := by
    have hu₁_sq_le : (u₁ s) ^ 2 ≤ c := by
      have h_inner_eq : b + c * s = ⟪x + s • y, y⟫ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        dsimp only [b, c]; ring
      have h_cs : (b + c * s) ^ 2 ≤ ‖x + s • y‖ ^ 2 * ‖y‖ ^ 2 := by
        rw [h_inner_eq, ← sq_abs ⟪x + s • y, y⟫, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (x + s • y) y) 2
      have h_num : (b + c * s) ^ 2 ≤ c * q s := by
        rw [hq_eq s]; dsimp only [c]; nlinarith [sq_nonneg ‖y‖, sq_nonneg ε]
      dsimp only [u₁]; rw [div_pow, hu_sq s, div_le_iff₀ (hq_pos s)]
      exact h_num
    have hh₂_le_cosh : h₂ s ≤ t ^ 2 * c * Real.cosh (t * u s) := by
      have hu₂_eq : u₂ s = (c - (u₁ s) ^ 2) / u s := by
        dsimp only [u₂, u₁]; rw [← hu_sq s]; field_simp [(hu_pos s).ne']
      rw [show h₂ s = t ^ 2 * Real.cosh (t * u s) * (u₁ s) ^ 2 +
          (t * Real.sinh (t * u s) / u s) * (c - (u₁ s) ^ 2) by dsimp only [h₂]; rw [hu₂_eq]; ring]
      rcases ht.eq_or_lt with rfl | ht_pos
      · simp
      · have h_sinh_le : t * Real.sinh (t * u s) / u s ≤ t ^ 2 * Real.cosh (t * u s) := by
          rw [div_le_iff₀ (hu_pos s)]
          nlinarith [mul_le_mul_of_nonneg_left
            (sinh_le_mul_cosh (mul_nonneg ht_pos.le (hu_pos s).le)) ht_pos.le]
        have h_diff_nn : 0 ≤ c - (u₁ s) ^ 2 := sub_nonneg.mpr hu₁_sq_le
        calc t ^ 2 * Real.cosh (t * u s) * (u₁ s) ^ 2 +
              (t * Real.sinh (t * u s) / u s) * (c - (u₁ s) ^ 2)
            ≤ t ^ 2 * Real.cosh (t * u s) * (u₁ s) ^ 2 +
              (t ^ 2 * Real.cosh (t * u s)) * (c - (u₁ s) ^ 2) := by gcongr
          _ = t ^ 2 * c * Real.cosh (t * u s) := by ring
    have hu_le : u s ≤ u 0 + s * ‖y‖ := by
      have h_tri : ‖x + s • y‖ ≤ ‖x‖ + s * ‖y‖ :=
        (norm_add_le x (s • y)).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hs.1])
      have h_x_le : ‖x‖ ≤ u 0 :=
        Real.le_sqrt_of_sq_le (by dsimp only [q, a]; linarith [sq_nonneg ε])
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg (hu_pos 0).le (mul_nonneg hs.1 (norm_nonneg y)), ?_⟩
      rw [hq_eq s]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h_tri 2,
        show u 0 ^ 2 = ‖x‖ ^ 2 + ε ^ 2 by simpa [u, hq_eq 0] using hu_sq 0,
        mul_nonneg hs.1 (norm_nonneg y)]
    have h_cosh_le : Real.cosh (t * u s) ≤ Real.cosh (t * u 0) * Real.exp (s * (t * ‖y‖)) :=
      (cosh_le_cosh_of_nonneg_of_le (mul_nonneg ht (hu_pos s).le)
        (by nlinarith [mul_le_mul_of_nonneg_left hu_le ht])).trans
        (cosh_add_le_cosh_mul_exp (t * u 0) (mul_nonneg hs.1 (mul_nonneg ht (norm_nonneg y))))
    dsimp only [c] at hh₂_le_cosh
    exact hh₂_le_cosh.trans ((mul_le_mul_of_nonneg_left h_cosh_le
      (mul_nonneg (sq_nonneg t) (sq_nonneg ‖y‖))).trans_eq (by ring))
  have h_int_le : ∫ s in (0 : ℝ)..1, (1 - s) * h₂ s ≤
      Real.cosh (t * u 0) * (Real.exp (t * ‖y‖) - 1 - t * ‖y‖) := by
    refine (intervalIntegral.integral_mono_on zero_le_one
      (((continuous_const (y := (1 : ℝ)).sub continuous_id).mul hh₂_cont).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * (t ^ 2 * ‖y‖ ^ 2 * Real.cosh (t * u 0) *
        Real.exp (s * (t * ‖y‖)))).intervalIntegrable 0 1)
      fun s hs ↦ mul_le_mul_of_nonneg_left (h_second_bound s hs) (sub_nonneg.mpr hs.2)).trans_eq ?_
    rw [show (fun s : ℝ ↦ (1 - s) * (t ^ 2 * ‖y‖ ^ 2 * Real.cosh (t * u 0) *
        Real.exp (s * (t * ‖y‖)))) = fun s : ℝ ↦ Real.cosh (t * u 0) * ((t * ‖y‖) ^ 2 *
          ((1 - s) * Real.exp (s * (t * ‖y‖)))) by ext s; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← exp_sub_one_sub_eq_sq_mul_intervalIntegral (t * ‖y‖)]
  have h1_eq : h 1 = Real.cosh (t * Real.sqrt (‖x + y‖ ^ 2 + ε ^ 2)) := by
    simp only [h, u]; rw [hq_eq 1, one_smul]
  have h0_eq : h 0 = Real.cosh (t * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) := by
    simp only [h, u]; rw [hq_eq 0, zero_smul, add_zero]
  have hu0_eq : u 0 = Real.sqrt (‖x‖ ^ 2 + ε ^ 2) := by
    simp only [u]; rw [hq_eq 0, zero_smul, add_zero]
  have hh₁0_eq : h₁ 0 =
      (t * Real.sinh (t * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) / Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) *
        ⟪x, y⟫ := by simp only [h₁, u₁, hu0_eq]; dsimp only [b]; ring
  rw [← h1_eq, ← h0_eq, ← hh₁0_eq]; linarith [h_taylor, h_int_le, hu0_eq]

end SmoothCoshInequality

/-! ### 3. Inductive MGF bounds for independent Hilbert sums -/

section InductiveMGF

variable {Ω ι H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
private lemma integrable_cosh_of_integrable_exp {S : Ω → H} {t : ℝ}
    (hS : AEStronglyMeasurable S P) (hS_exp : Integrable (fun ω ↦ Real.exp (t * ‖S ω‖)) P)
    (ht₀ : 0 ≤ t) :
    Integrable (fun ω ↦ Real.cosh (t * ‖S ω‖)) P :=
  hS_exp.mono'
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
      hS) (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr
      (by linarith [mul_nonneg ht₀ (norm_nonneg (S ω))] : -(t * ‖S ω‖) ≤ t * ‖S ω‖)])

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
private lemma integrable_cosh_sqrt_norm_add_sq_of_exp_norm {U : Ω → H} {t ε : ℝ}
    (hU : AEMeasurable U P) (hU_exp : Integrable (fun ω ↦ Real.exp (t * ‖U ω‖)) P)
    (ht₀ : 0 ≤ t) (hε : 0 < ε) :
    Integrable (fun ω ↦ Real.cosh (t * Real.sqrt (‖U ω‖ ^ 2 + ε ^ 2))) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.cosh (t * Real.sqrt (‖U ω‖ ^ 2 + ε ^ 2))) P :=
    ((by fun_prop : Continuous fun x : H ↦ Real.cosh (t * Real.sqrt (‖x‖ ^ 2 + ε ^ 2))
      ).measurable.comp_aemeasurable hU).aestronglyMeasurable
  refine (hU_exp.const_mul (Real.exp (t * ε))).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
  have hsqrt_le : Real.sqrt (‖U ω‖ ^ 2 + ε ^ 2) ≤ ‖U ω‖ + ε :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg (U ω), hε]⟩
  calc Real.cosh (t * Real.sqrt (‖U ω‖ ^ 2 + ε ^ 2))
      ≤ Real.exp (t * Real.sqrt (‖U ω‖ ^ 2 + ε ^ 2)) := by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_exp.mpr (by
          linarith [mul_nonneg ht₀ (Real.sqrt_nonneg (‖U ω‖ ^ 2 + ε ^ 2))] :
            -(t * Real.sqrt (‖U ω‖ ^ 2 + ε ^ 2)) ≤ t * Real.sqrt (‖U ω‖ ^ 2 + ε ^ 2))]
    _ ≤ Real.exp (t * (‖U ω‖ + ε)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsqrt_le ht₀)
    _ = Real.exp (t * ε) * Real.exp (t * ‖U ω‖) := by rw [mul_add, Real.exp_add, mul_comm]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma integral_add_eq_double_integral_and_integrable [IsFiniteMeasure P]
    {U Y : Ω → H} (hUY : IndepFun U Y P) (hU : AEMeasurable U P) (hY : AEMeasurable Y P)
    {Φ : H → ℝ} (hΦ : Continuous Φ) (h_int : Integrable (fun ω ↦ Φ (U ω + Y ω)) P) :
    (∫ ω, Φ (U ω + Y ω) ∂P = ∫ ω₁, (∫ ω₂, Φ (U ω₁ + Y ω₂) ∂P) ∂P) ∧
      Integrable (fun ω₁ ↦ ∫ ω₂, Φ (U ω₁ + Y ω₂) ∂P) P := by
  let g : H × H → ℝ := fun p ↦ Φ (p.1 + p.2)
  have hg_cont : Continuous g := hΦ.comp continuous_add
  have h_prod_int : Integrable g ((P.map U).prod (P.map Y)) := by
    rwa [← hUY.map_prod_eq_prod_map_map hU hY,
      integrable_map_measure hg_cont.aestronglyMeasurable (hU.prodMk hY)]
  have h_inner_eq (x : H) : ∫ y, Φ (x + y) ∂(P.map Y) = ∫ ω₂, Φ (x + Y ω₂) ∂P :=
    integral_map hY (hΦ.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have h_left := h_prod_int.integral_prod_left
  refine ⟨?_, ((integrable_map_measure h_left.aestronglyMeasurable hU).mp h_left).congr
    (Eventually.of_forall fun ω₁ ↦ h_inner_eq (U ω₁))⟩
  calc ∫ ω, Φ (U ω + Y ω) ∂P
      = ∫ p, g p ∂(P.map (fun ω ↦ (U ω, Y ω))) :=
        (integral_map (hU.prodMk hY) hg_cont.aestronglyMeasurable).symm
    _ = ∫ p, g p ∂((P.map U).prod (P.map Y)) := by rw [hUY.map_prod_eq_prod_map_map hU hY]
    _ = ∫ x, (∫ y, Φ (x + y) ∂(P.map Y)) ∂(P.map U) := integral_prod g h_prod_int
    _ = ∫ ω₁, (∫ y, Φ (U ω₁ + y) ∂(P.map Y)) ∂P := integral_map hU h_left.aestronglyMeasurable
    _ = ∫ ω₁, (∫ ω₂, Φ (U ω₁ + Y ω₂) ∂P) ∂P := by simp_rw [h_inner_eq]

private lemma indepFun_integral_cosh_sqrt_norm_add_sq_le [IsProbabilityMeasure P]
    {σ L t ε : ℝ} {U Y : Ω → H} (hUY : IndepFun U Y P) (hU : AEMeasurable U P)
    (hU_exp : Integrable (fun ω ↦ Real.exp (t * ‖U ω‖)) P)
    (hY_int : Integrable Y P) (hY_mean : ∫ ω, Y ω ∂P = 0)
    (hY_mom : HasYurinskyMoments Y P σ L)
    (ht₀ : 0 ≤ t) (htL : t * L < 1) (hε : 0 < ε) :
    Integrable (fun ω ↦ Real.exp (t * ‖U ω + Y ω‖)) P ∧
      ∫ ω, Real.cosh (t * Real.sqrt (‖U ω + Y ω‖ ^ 2 + ε ^ 2)) ∂P ≤
        (∫ ω, Real.cosh (t * Real.sqrt (‖U ω‖ ^ 2 + ε ^ 2)) ∂P) *
          Real.exp (σ ^ 2 * t ^ 2 / (2 * (1 - t * L))) := by
  have hY_meas : AEMeasurable Y P := hY_int.aestronglyMeasurable.aemeasurable
  have hY_exp_int := hY_mom.integrable_exp_mul_norm ht₀ htL
  have h_cont_exp : Continuous (fun x : H ↦ Real.exp (t * ‖x‖)) := by fun_prop
  have h_indep_exp := hUY.comp h_cont_exp.measurable h_cont_exp.measurable
  have h_sum_exp_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (t * ‖U ω + Y ω‖)) P :=
    (h_cont_exp.measurable.comp_aemeasurable (hU.add hY_meas)).aestronglyMeasurable
  have h_sum_exp_int : Integrable (fun ω ↦ Real.exp (t * ‖U ω + Y ω‖)) P := by
    refine (h_indep_exp.integrable_mul hU_exp hY_exp_int).mono' h_sum_exp_meas
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_def, Pi.mul_apply]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, ← mul_add, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) ht₀
  refine ⟨h_sum_exp_int, ?_⟩
  let Φ : H → ℝ := fun x ↦ Real.cosh (t * Real.sqrt (‖x‖ ^ 2 + ε ^ 2))
  have hΦ_cont : Continuous Φ := by dsimp only [Φ]; fun_prop
  have hΦ_sum_int :=
    integrable_cosh_sqrt_norm_add_sq_of_exp_norm (hU.add hY_meas) h_sum_exp_int ht₀ hε
  have hΦ_U_int := integrable_cosh_sqrt_norm_add_sq_of_exp_norm hU hU_exp ht₀ hε
  obtain ⟨h_fub_eq, h_fub_int⟩ :=
    integral_add_eq_double_integral_and_integrable hUY hU hY_meas hΦ_cont hΦ_sum_int
  have h_inner_bound (x : H) :
      ∫ ω₂, Φ (x + Y ω₂) ∂P ≤ Φ x * Real.exp (σ ^ 2 * t ^ 2 / (2 * (1 - t * L))) := by
    let k₂ : ℝ := t * Real.sinh (t * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) / Real.sqrt (‖x‖ ^ 2 + ε ^ 2)
    have h_xY_meas : AEStronglyMeasurable (fun ω₂ ↦ Real.exp (t * ‖x + Y ω₂‖)) P :=
      (h_cont_exp.measurable.comp_aemeasurable
        (aemeasurable_const.add hY_meas)).aestronglyMeasurable
    have h_xY_exp : Integrable (fun ω₂ ↦ Real.exp (t * ‖x + Y ω₂‖)) P :=
      (hY_exp_int.const_mul (Real.exp (t * ‖x‖))).mono' h_xY_meas
        (Eventually.of_forall fun ω₂ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, ← mul_add, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) ht₀)
    have h_xY_int :=
      integrable_cosh_sqrt_norm_add_sq_of_exp_norm (aemeasurable_const.add hY_meas) h_xY_exp ht₀ hε
    have h_rem_int : Integrable (fun ω₂ ↦ Real.exp (t * ‖Y ω₂‖) - t * ‖Y ω₂‖) P :=
      hY_exp_int.sub (hY_mom.integrable_norm.const_mul t)
    have h_ip_int : Integrable (fun ω₂ ↦ ⟪x, Y ω₂⟫) P := (innerSL ℝ x).integrable_comp hY_int
    have h_ip_zero : ∫ ω₂, ⟪x, Y ω₂⟫ ∂P = 0 := by
      have hc := (innerSL ℝ x).integral_comp_comm hY_int; rwa [hY_mean, map_zero] at hc
    calc ∫ ω₂, Φ (x + Y ω₂) ∂P
        ≤ ∫ ω₂, (Φ x * (Real.exp (t * ‖Y ω₂‖) - t * ‖Y ω₂‖) + k₂ * ⟪x, Y ω₂⟫) ∂P :=
          integral_mono h_xY_int ((h_rem_int.const_mul (Φ x)).add (h_ip_int.const_mul k₂))
            fun ω₂ ↦ cosh_sqrt_norm_add_sq_le x (Y ω₂) ht₀ hε
      _ = Φ x * ∫ ω₂, (Real.exp (t * ‖Y ω₂‖) - t * ‖Y ω₂‖) ∂P := by
          rw [integral_add (h_rem_int.const_mul (Φ x)) (h_ip_int.const_mul k₂),
            integral_const_mul, integral_const_mul, h_ip_zero, mul_zero, add_zero]
      _ ≤ Φ x * Real.exp (σ ^ 2 * t ^ 2 / (2 * (1 - t * L))) :=
          mul_le_mul_of_nonneg_left (hY_mom.integral_exp_sub_le_exp ht₀ htL) (Real.cosh_pos _).le
  rw [h_fub_eq]
  calc ∫ ω₁, (∫ ω₂, Φ (U ω₁ + Y ω₂) ∂P) ∂P
      ≤ ∫ ω₁, Φ (U ω₁) * Real.exp (σ ^ 2 * t ^ 2 / (2 * (1 - t * L))) ∂P :=
        integral_mono h_fub_int (hΦ_U_int.mul_const _) fun ω₁ ↦ h_inner_bound (U ω₁)
    _ = (∫ ω, Φ (U ω) ∂P) * Real.exp (σ ^ 2 * t ^ 2 / (2 * (1 - t * L))) := integral_mul_const _ _

private lemma integral_cosh_sqrt_norm_sum_sq_le_aux [IsProbabilityMeasure P]
    {J : Type*} {Y : J → Ω → H} (h_indep : iIndepFun Y P)
    (h_int : ∀ j, Integrable (Y j) P) (h_mean : ∀ j, ∫ ω, Y j ω ∂P = 0)
    {τ : J → ℝ} {L t ε : ℝ} (h_mom : ∀ j, HasYurinskyMoments (Y j) P (τ j) L)
    (ht₀ : 0 ≤ t) (htL : t * L < 1) (hε : 0 < ε) (u : Finset J) :
    Integrable (fun ω ↦ Real.exp (t * ‖∑ j ∈ u, Y j ω‖)) P ∧
      ∫ ω, Real.cosh (t * Real.sqrt (‖∑ j ∈ u, Y j ω‖ ^ 2 + ε ^ 2)) ∂P ≤
        Real.cosh (t * ε) * Real.exp ((∑ j ∈ u, τ j ^ 2) * t ^ 2 / (2 * (1 - t * L))) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp [Real.sqrt_sq hε.le]
  | insert a u' ha ih =>
    have hU_eq (ω : Ω) : (∑ j ∈ u', Y j) ω = ∑ j ∈ u', Y j ω := Finset.sum_apply ω u' Y
    have hU_meas := u'.aemeasurable_sum fun j _ ↦ (h_int j).aestronglyMeasurable.aemeasurable
    have hUY := h_indep.indepFun_finsetSum_of_notMem₀
      (fun j ↦ (h_int j).aestronglyMeasurable.aemeasurable) ha
    obtain ⟨hU_exp, hU_cosh⟩ := ih
    obtain ⟨h_sum_exp, h_step⟩ := indepFun_integral_cosh_sqrt_norm_add_sq_le hUY hU_meas
      (by simpa only [hU_eq] using hU_exp) (h_int a) (h_mean a) (h_mom a) ht₀ htL hε
    simp_rw [show ∀ ω, ∑ j ∈ insert a u', Y j ω = (∑ j ∈ u', Y j) ω + Y a ω from
      fun ω ↦ by rw [Finset.sum_insert ha, ← hU_eq ω, add_comm]]
    refine ⟨h_sum_exp, h_step.trans ?_⟩
    calc (∫ ω, Real.cosh (t * Real.sqrt (‖(∑ j ∈ u', Y j) ω‖ ^ 2 + ε ^ 2)) ∂P) *
            Real.exp (τ a ^ 2 * t ^ 2 / (2 * (1 - t * L)))
        ≤ (Real.cosh (t * ε) * Real.exp ((∑ j ∈ u', τ j ^ 2) * t ^ 2 / (2 * (1 - t * L)))) *
            Real.exp (τ a ^ 2 * t ^ 2 / (2 * (1 - t * L))) := by
          gcongr; simpa only [hU_eq] using hU_cosh
      _ = Real.cosh (t * ε) *
            Real.exp ((∑ j ∈ insert a u', τ j ^ 2) * t ^ 2 / (2 * (1 - t * L))) := by
          rw [mul_assoc, ← Real.exp_add, Finset.sum_insert ha]; congr 2; ring

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma aesm_finsetSum {X : ι → Ω → H} {s : Finset ι}
    (h_int : ∀ i ∈ s, Integrable (X i) P) :
    AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
  (Finset.aemeasurable_sum s fun i hi ↦
    (h_int i hi).aestronglyMeasurable.aemeasurable).aestronglyMeasurable.congr
    (Eventually.of_forall fun ω ↦ Finset.sum_apply ω s X)

/-- **Inductive `cosh` MGF bound for independent Hilbert sums**: for `0 ≤ t` with `t * L < 1`,
`exp (t * ‖∑ i ∈ s, X i‖)` is integrable and
`∫ ω, cosh (t * ‖∑ i ∈ s, X i ω‖) ∂P ≤ exp ((∑ i ∈ s, σ i ^ 2) * t ^ 2 / (2 * (1 - t * L)))`. -/
theorem iIndepFun.integral_cosh_mul_norm_sum_le_yurinsky {X : ι → Ω → H}
    (h_indep : iIndepFun X P) {s : Finset ι} {σ : ι → ℝ} {L t : ℝ}
    (h_int : ∀ i ∈ s, Integrable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_mom : ∀ i ∈ s, HasYurinskyMoments (X i) P (σ i) L)
    (ht₀ : 0 ≤ t) (htL : t * L < 1) :
    Integrable (fun ω ↦ Real.exp (t * ‖∑ i ∈ s, X i ω‖)) P ∧
      ∫ ω, Real.cosh (t * ‖∑ i ∈ s, X i ω‖) ∂P ≤
        Real.exp ((∑ i ∈ s, σ i ^ 2) * t ^ 2 / (2 * (1 - t * L))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let Y : s → Ω → H := fun j ω ↦ X j.val ω
  have h_indep' : iIndepFun Y P := h_indep.precomp Subtype.val_injective
  have hsum_X (ω : Ω) : (∑ j : s, Y j ω) = ∑ i ∈ s, X i ω :=
    Finset.sum_coe_sort s (fun i ↦ X i ω)
  have hsum_σ : (∑ j : s, σ j.val ^ 2) = ∑ i ∈ s, σ i ^ 2 := Finset.sum_coe_sort s (fun i ↦ σ i ^ 2)
  have h_aux (ε : ℝ) (hε : 0 < ε) :
      Integrable (fun ω ↦ Real.exp (t * ‖∑ i ∈ s, X i ω‖)) P ∧
        ∫ ω, Real.cosh (t * Real.sqrt (‖∑ i ∈ s, X i ω‖ ^ 2 + ε ^ 2)) ∂P ≤
          Real.cosh (t * ε) *
            Real.exp ((∑ i ∈ s, σ i ^ 2) * t ^ 2 / (2 * (1 - t * L))) := by
    simpa only [hsum_X, hsum_σ] using
      integral_cosh_sqrt_norm_sum_sq_le_aux h_indep' (fun j ↦ h_int j.val j.property)
        (fun j ↦ h_mean j.val j.property) (fun j ↦ h_mom j.val j.property) ht₀ htL hε Finset.univ
  have h_exp_int := (h_aux 1 one_pos).1
  refine ⟨h_exp_int, ?_⟩
  have hS_meas := aesm_finsetSum h_int
  have h_cosh_int := integrable_cosh_of_integrable_exp hS_meas h_exp_int ht₀
  have h_seq_le (n : ℕ) :
      ∫ ω, Real.cosh (t * ‖∑ i ∈ s, X i ω‖) ∂P ≤
        Real.cosh (t * ((n : ℝ) + 1)⁻¹) *
          Real.exp ((∑ i ∈ s, σ i ^ 2) * t ^ 2 / (2 * (1 - t * L))) := by
    have hε : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have h_int_eps := integrable_cosh_sqrt_norm_add_sq_of_exp_norm hS_meas.aemeasurable
      h_exp_int ht₀ hε
    have h_mono : ∫ ω, Real.cosh (t * ‖∑ i ∈ s, X i ω‖) ∂P ≤
        ∫ ω, Real.cosh (t * Real.sqrt (‖∑ i ∈ s, X i ω‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2)) ∂P :=
      integral_mono h_cosh_int h_int_eps fun ω ↦ cosh_le_cosh_of_nonneg_of_le
        (mul_nonneg ht₀ (norm_nonneg _)) (mul_le_mul_of_nonneg_left
          (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (((n : ℝ) + 1)⁻¹)])) ht₀)
    exact h_mono.trans (h_aux ((n : ℝ) + 1)⁻¹ hε).2
  have h_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have h_tend :
      Tendsto (fun n : ℕ ↦ Real.cosh (t * ((n : ℝ) + 1)⁻¹) *
          Real.exp ((∑ i ∈ s, σ i ^ 2) * t ^ 2 / (2 * (1 - t * L)))) atTop
        (𝓝 (Real.exp ((∑ i ∈ s, σ i ^ 2) * t ^ 2 / (2 * (1 - t * L))))) := by
    simpa only [Function.comp_def, mul_zero, Real.cosh_zero, one_mul] using
      ((by fun_prop : Continuous fun z : ℝ ↦ Real.cosh (t * z) *
        Real.exp ((∑ i ∈ s, σ i ^ 2) * t ^ 2 / (2 * (1 - t * L)))).tendsto 0).comp h_inv
  exact ge_of_tendsto h_tend (Eventually.of_forall h_seq_le)

/-- **Inductive exponential MGF bound for independent Hilbert sums** under Yurinsky moments:
`∫ ω, exp (t * ‖∑ i ∈ s, X i ω‖) ∂P ≤ 2 * exp ((∑ i ∈ s, σ i ^ 2) * t ^ 2 / (2 * (1 - t * L)))`.
-/
theorem iIndepFun.integral_exp_mul_norm_sum_le_yurinsky {X : ι → Ω → H}
    (h_indep : iIndepFun X P) {s : Finset ι} {σ : ι → ℝ} {L t : ℝ}
    (h_int : ∀ i ∈ s, Integrable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_mom : ∀ i ∈ s, HasYurinskyMoments (X i) P (σ i) L)
    (ht₀ : 0 ≤ t) (htL : t * L < 1) :
    ∫ ω, Real.exp (t * ‖∑ i ∈ s, X i ω‖) ∂P ≤
      2 * Real.exp ((∑ i ∈ s, σ i ^ 2) * t ^ 2 / (2 * (1 - t * L))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨h_exp_int, h_cosh_le⟩ :=
    h_indep.integral_cosh_mul_norm_sum_le_yurinsky h_int h_mean h_mom ht₀ htL
  have h_cosh_int := integrable_cosh_of_integrable_exp (aesm_finsetSum h_int) h_exp_int ht₀
  calc ∫ ω, Real.exp (t * ‖∑ i ∈ s, X i ω‖) ∂P
      ≤ ∫ ω, 2 * Real.cosh (t * ‖∑ i ∈ s, X i ω‖) ∂P :=
        integral_mono h_exp_int (h_cosh_int.const_mul 2) fun ω ↦ by
          rw [Real.cosh_eq]; linarith [Real.exp_pos (-(t * ‖∑ i ∈ s, X i ω‖))]
    _ = 2 * ∫ ω, Real.cosh (t * ‖∑ i ∈ s, X i ω‖) ∂P := integral_const_mul _ _
    _ ≤ 2 * Real.exp ((∑ i ∈ s, σ i ^ 2) * t ^ 2 / (2 * (1 - t * L))) :=
        mul_le_mul_of_nonneg_left h_cosh_le zero_le_two

end InductiveMGF

/-! ### 4. Yurinsky's Bernstein tail, quantile, and empirical average inequalities -/

section TailAndQuantile

variable {Ω ι H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- **Yurinsky's Bernstein inequality for independent Hilbert-space sums**: for `u ≥ 0`,
`P.real {ω | u ≤ ‖∑ i ∈ s, X i ω‖} ≤ 2 * exp (-u ^ 2 / (2 * ((∑ i ∈ s, σ i ^ 2) + L * u)))`. -/
theorem iIndepFun.measureReal_norm_sum_ge_le_yurinsky {X : ι → Ω → H}
    (h_indep : iIndepFun X P) {s : Finset ι} {σ : ι → ℝ} {L u : ℝ}
    (h_int : ∀ i ∈ s, Integrable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_mom : ∀ i ∈ s, HasYurinskyMoments (X i) P (σ i) L)
    (hu : 0 ≤ u) :
    P.real {ω | u ≤ ‖∑ i ∈ s, X i ω‖} ≤
      2 * Real.exp (-u ^ 2 / (2 * ((∑ i ∈ s, σ i ^ 2) + L * u))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, mul_zero,
      add_zero, zero_div, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · have h_empty : {ω : Ω | u ≤ ‖∑ i ∈ (∅ : Finset ι), X i ω‖} = ∅ := by
      ext ω; simp [hu_pos.not_ge]
    rw [h_empty, measureReal_empty]; positivity
  have hL_pos : 0 < L := (h_mom i₀ hi₀).pos_L
  set V : ℝ := ∑ i ∈ s, σ i ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ sq_nonneg (σ i)
  rcases hV_nn.eq_or_lt with hV_zero | hV_pos
  · have h_zero_ae : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω = 0 := fun i hi ↦ by
      have hσ_zero : σ i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (σ j)).mp hV_zero.symm i hi
      have hle := (h_mom i hi).integral_norm_pow_le le_rfl
      rw [hσ_zero] at hle; norm_num at hle
      have hi_sq := le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun ω ↦ sq_nonneg ‖X i ω‖)
        ((h_mom i hi).integrable_norm_pow le_rfl)).mp hi_sq] with ω hω
      simpa using hω
    have hsum_ae : ∀ᵐ ω ∂P, ∑ i ∈ s, X i ω = 0 := by
      filter_upwards [(Filter.eventually_all_finset s).mpr h_zero_ae] with ω hω
      exact Finset.sum_eq_zero hω
    have hnull : P.real {ω | u ≤ ‖∑ i ∈ s, X i ω‖} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hsum_ae)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro h0; rw [h0, norm_zero] at hω; linarith
    rw [hnull]; positivity
  · have hD_pos : 0 < V + L * u := by positivity
    set t : ℝ := u / (V + L * u)
    have ht₀ : 0 ≤ t := by positivity
    have htL : t * L < 1 := by rw [div_mul_eq_mul_div, div_lt_one hD_pos]; linarith
    have h_exp_int := (h_indep.integral_cosh_mul_norm_sum_le_yurinsky h_int h_mean h_mom ht₀ htL).1
    have h_exp_le := h_indep.integral_exp_mul_norm_sum_le_yurinsky h_int h_mean h_mom ht₀ htL
    calc P.real {ω | u ≤ ‖∑ i ∈ s, X i ω‖}
        ≤ Real.exp (-t * u) * mgf (fun ω ↦ ‖∑ i ∈ s, X i ω‖) P t :=
          measure_ge_le_exp_mul_mgf u ht₀ h_exp_int
      _ ≤ Real.exp (-t * u) * (2 * Real.exp (V * t ^ 2 / (2 * (1 - t * L)))) :=
          mul_le_mul_of_nonneg_left h_exp_le (Real.exp_pos _).le
      _ = 2 * Real.exp (-u ^ 2 / (2 * (V + L * u))) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2
          rw [show 1 - t * L = V / (V + L * u) by dsimp only [t]; field_simp; ring]
          dsimp only [t]; field_simp; ring

/-- **Quantile form of Yurinsky's Bernstein inequality**: for `0 < L`, `0 < δ`, and `δ ≤ 1`,
`P.real {ω | 2 * L * log (2 / δ) + √(2 * (∑ i ∈ s, σ i ^ 2) * log (2 / δ)) ≤ ‖∑ i ∈ s, X i ω‖} ≤ δ`.
-/
theorem iIndepFun.measureReal_norm_sum_ge_quantile_le_yurinsky {X : ι → Ω → H}
    (h_indep : iIndepFun X P) {s : Finset ι} {σ : ι → ℝ} {L δ : ℝ}
    (h_int : ∀ i ∈ s, Integrable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_mom : ∀ i ∈ s, HasYurinskyMoments (X i) P (σ i) L)
    (hL : 0 < L) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    P.real {ω | 2 * L * Real.log (2 / δ) +
        Real.sqrt (2 * (∑ i ∈ s, σ i ^ 2) * Real.log (2 / δ)) ≤ ‖∑ i ∈ s, X i ω‖} ≤ δ := by
  set V : ℝ := ∑ i ∈ s, σ i ^ 2
  set r : ℝ := Real.log (2 / δ)
  have hr : 0 < r := Real.log_pos ((one_lt_div hδ₀).mpr (by linarith))
  set w : ℝ := Real.sqrt (2 * V * r)
  set u : ℝ := 2 * L * r + w
  have hu : 0 ≤ u := by dsimp only [u, w]; positivity
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ sq_nonneg (σ i)
  have hw_sq : w ^ 2 = 2 * V * r := Real.sq_sqrt (by positivity)
  have hD_pos : 0 < 2 * (V + L * u) := by dsimp only [u]; positivity
  have h_exp_le : -u ^ 2 / (2 * (V + L * u)) ≤ -r := by
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hD_pos]
    have hdiff : u ^ 2 - r * (2 * (V + L * u)) = 2 * L * r * w := by
      dsimp only [u]; nlinarith [hw_sq]
    nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * L) hr.le)
      (Real.sqrt_nonneg (2 * V * r))]
  calc P.real {ω | u ≤ ‖∑ i ∈ s, X i ω‖}
      ≤ 2 * Real.exp (-u ^ 2 / (2 * (V + L * u))) :=
        h_indep.measureReal_norm_sum_ge_le_yurinsky h_int h_mean h_mom hu
    _ ≤ 2 * Real.exp (-r) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp_le) zero_le_two
    _ = δ := by
        rw [Real.exp_neg, show Real.exp r = 2 / δ from Real.exp_log (div_pos zero_lt_two hδ₀)]
        field_simp

/-- Strict-threshold quantile form of Yurinsky's Bernstein inequality. -/
theorem iIndepFun.measureReal_norm_sum_gt_quantile_le_yurinsky {X : ι → Ω → H}
    (h_indep : iIndepFun X P) {s : Finset ι} {σ : ι → ℝ} {L δ : ℝ}
    (h_int : ∀ i ∈ s, Integrable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_mom : ∀ i ∈ s, HasYurinskyMoments (X i) P (σ i) L)
    (hL : 0 < L) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    P.real {ω | 2 * L * Real.log (2 / δ) +
        Real.sqrt (2 * (∑ i ∈ s, σ i ^ 2) * Real.log (2 / δ)) < ‖∑ i ∈ s, X i ω‖} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  refine (measureReal_mono ?_).trans
    (h_indep.measureReal_norm_sum_ge_quantile_le_yurinsky h_int h_mean h_mom hL hδ₀ hδ₁)
  intro _ (hω : _ < _)
  exact hω.le

/-- High-probability (`1 - δ`) strict-bound form of Yurinsky's Bernstein inequality. -/
theorem iIndepFun.one_sub_le_measureReal_norm_sum_lt_quantile_yurinsky {X : ι → Ω → H}
    (h_indep : iIndepFun X P) {s : Finset ι} {σ : ι → ℝ} {L δ : ℝ}
    (h_int : ∀ i ∈ s, Integrable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_mom : ∀ i ∈ s, HasYurinskyMoments (X i) P (σ i) L)
    (hL : 0 < L) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ P.real {ω | ‖∑ i ∈ s, X i ω‖ <
      2 * L * Real.log (2 / δ) + Real.sqrt (2 * (∑ i ∈ s, σ i ^ 2) * Real.log (2 / δ))} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let q : ℝ := 2 * L * Real.log (2 / δ) + Real.sqrt (2 * (∑ i ∈ s, σ i ^ 2) * Real.log (2 / δ))
  have hnull : NullMeasurableSet {ω | ‖∑ i ∈ s, X i ω‖ < q} P :=
    (aesm_finsetSum h_int).norm.aemeasurable.nullMeasurable measurableSet_Iio
  have hcompl : ({ω | ‖∑ i ∈ s, X i ω‖ < q})ᶜ = {ω | q ≤ ‖∑ i ∈ s, X i ω‖} := by
    ext ω; simp [not_lt]
  have hq := h_indep.measureReal_norm_sum_ge_quantile_le_yurinsky h_int h_mean h_mom hL hδ₀ hδ₁
  rw [← hcompl, measureReal_compl₀ hnull, probReal_univ] at hq; linarith

/-- High-probability (`1 - δ`) weak-bound form of Yurinsky's Bernstein inequality. -/
theorem iIndepFun.one_sub_le_measureReal_norm_sum_le_quantile_yurinsky {X : ι → Ω → H}
    (h_indep : iIndepFun X P) {s : Finset ι} {σ : ι → ℝ} {L δ : ℝ}
    (h_int : ∀ i ∈ s, Integrable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_mom : ∀ i ∈ s, HasYurinskyMoments (X i) P (σ i) L)
    (hL : 0 < L) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ P.real {ω | ‖∑ i ∈ s, X i ω‖ ≤
      2 * L * Real.log (2 / δ) + Real.sqrt (2 * (∑ i ∈ s, σ i ^ 2) * Real.log (2 / δ))} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  refine (h_indep.one_sub_le_measureReal_norm_sum_lt_quantile_yurinsky
    h_int h_mean h_mom hL hδ₀ hδ₁).trans (measureReal_mono ?_)
  intro _ (hω : _ < _)
  exact hω.le

/-- **Yurinsky's Bernstein inequality for finite-set empirical averages** (`s.Nonempty`,
`u ≥ 0`). -/
theorem iIndepFun.measureReal_norm_finset_average_ge_le_yurinsky {X : ι → Ω → H}
    (h_indep : iIndepFun X P) {s : Finset ι} (hs : s.Nonempty) {σ : ι → ℝ} {L u : ℝ}
    (h_int : ∀ i ∈ s, Integrable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_mom : ∀ i ∈ s, HasYurinskyMoments (X i) P (σ i) L)
    (hu : 0 ≤ u) :
    P.real {ω | u ≤ ‖(#s : ℝ)⁻¹ • ∑ i ∈ s, X i ω‖} ≤
      2 * Real.exp (-((#s : ℝ) * u) ^ 2 / (2 * ((∑ i ∈ s, σ i ^ 2) + L * ((#s : ℝ) * u)))) := by
  have hb_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [show {ω | u ≤ ‖(#s : ℝ)⁻¹ • ∑ i ∈ s, X i ω‖} =
      {ω | (#s : ℝ) * u ≤ ‖∑ i ∈ s, X i ω‖} by
    ext ω; simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le),
      le_inv_mul_iff₀ hb_pos, mul_comm]]
  exact h_indep.measureReal_norm_sum_ge_le_yurinsky h_int h_mean h_mom (mul_nonneg hb_pos.le hu)

/-- **Yurinsky's Bernstein inequality for `Fin n` empirical averages** (`0 < n`, `u ≥ 0`). -/
theorem iIndepFun.measureReal_norm_average_ge_le_yurinsky {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → H} (h_indep : iIndepFun X P) {σ : Fin n → ℝ} {L u : ℝ}
    (h_int : ∀ i, Integrable (X i) P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (h_mom : ∀ i, HasYurinskyMoments (X i) P (σ i) L)
    (hu : 0 ≤ u) :
    P.real {ω | u ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} ≤
      2 * Real.exp (-((n : ℝ) * u) ^ 2 / (2 * ((∑ i : Fin n, σ i ^ 2) + L * ((n : ℝ) * u)))) := by
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simpa using h_indep.measureReal_norm_finset_average_ge_le_yurinsky hs
    (fun i _ ↦ h_int i) (fun i _ ↦ h_mean i) (fun i _ ↦ h_mom i) hu

/-- **Quantile form of Yurinsky's Bernstein inequality for `Fin n` empirical averages** (`0 < n`,
`0 < δ ≤ 1`). -/
theorem iIndepFun.measureReal_norm_average_ge_quantile_le_yurinsky {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → H} (h_indep : iIndepFun X P) {σ : Fin n → ℝ} {L δ : ℝ}
    (h_int : ∀ i, Integrable (X i) P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (h_mom : ∀ i, HasYurinskyMoments (X i) P (σ i) L)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    P.real {ω | (2 * L * Real.log (2 / δ) +
        Real.sqrt (2 * (∑ i : Fin n, σ i ^ 2) * Real.log (2 / δ))) / (n : ℝ) ≤
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} ≤ δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL : 0 < L := (h_mom ⟨0, hn⟩).pos_L
  rw [show {ω | (2 * L * Real.log (2 / δ) +
      Real.sqrt (2 * (∑ i : Fin n, σ i ^ 2) * Real.log (2 / δ))) / (n : ℝ) ≤
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} =
      {ω | 2 * L * Real.log (2 / δ) +
        Real.sqrt (2 * (∑ i : Fin n, σ i ^ 2) * Real.log (2 / δ)) ≤
        ‖∑ i : Fin n, X i ω‖} by
    ext ω; simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
      div_le_iff₀ hn_pos, inv_mul_eq_div, div_mul_cancel₀ _ hn_pos.ne']]
  exact h_indep.measureReal_norm_sum_ge_quantile_le_yurinsky
    (fun i _ ↦ h_int i) (fun i _ ↦ h_mean i) (fun i _ ↦ h_mom i) hL hδ₀ hδ₁

/-- High-probability (`1 - δ`) strict-bound form for `Fin n` empirical averages (`0 < n`,
`0 < δ ≤ 1`). -/
theorem iIndepFun.one_sub_le_measureReal_norm_average_lt_quantile_yurinsky {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → H} (h_indep : iIndepFun X P) {σ : Fin n → ℝ} {L δ : ℝ}
    (h_int : ∀ i, Integrable (X i) P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (h_mom : ∀ i, HasYurinskyMoments (X i) P (σ i) L)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖ <
      (2 * L * Real.log (2 / δ) +
        Real.sqrt (2 * (∑ i : Fin n, σ i ^ 2) * Real.log (2 / δ))) / (n : ℝ)} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL : 0 < L := (h_mom ⟨0, hn⟩).pos_L
  rw [show {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖ <
      (2 * L * Real.log (2 / δ) +
        Real.sqrt (2 * (∑ i : Fin n, σ i ^ 2) * Real.log (2 / δ))) / (n : ℝ)} =
      {ω | ‖∑ i : Fin n, X i ω‖ <
        2 * L * Real.log (2 / δ) +
        Real.sqrt (2 * (∑ i : Fin n, σ i ^ 2) * Real.log (2 / δ))} by
    ext ω; simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
      lt_div_iff₀ hn_pos, inv_mul_eq_div, div_mul_cancel₀ _ hn_pos.ne']]
  exact h_indep.one_sub_le_measureReal_norm_sum_lt_quantile_yurinsky
    (fun i _ ↦ h_int i) (fun i _ ↦ h_mean i) (fun i _ ↦ h_mom i) hL hδ₀ hδ₁

end TailAndQuantile

/-! ### 5. Non-vacuity and centering sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness on an unbounded Laplace-scaled Hilbert family**: on
`EuclideanSpace ℝ (Fin 2)` under `Measure.pi (fun _ ↦ laplaceMeasure 0 1)`, `X i ω = ω i • eᵢ`
are independent, integrable, zero-mean, satisfy `HasYurinskyMoments (X i) P (√2) 1`, fail every
almost-sure norm bound, and obey `0 < P.real {ω | 4 ≤ ‖∑ i, X i ω‖} ≤ 2 * exp (-1) < 1`. -/
theorem exists_nontrivial_yurinskyBernstein_witness :
    ∃ (P : Measure (Fin 2 → ℝ))
      (X : Fin 2 → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsProbabilityMeasure P ∧
        iIndepFun X P ∧ (∀ i, Integrable (X i) P) ∧
        (∀ i, ∫ ω, X i ω ∂P = 0) ∧
        (∀ i, HasYurinskyMoments (X i) P (Real.sqrt 2) 1) ∧
        (∀ i, ¬ ∃ M : ℝ, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ M) ∧
        0 < P.real {ω | (4 : ℝ) ≤ ‖∑ i : Fin 2, X i ω‖} ∧
        P.real {ω | (4 : ℝ) ≤ ‖∑ i : Fin 2, X i ω‖} ≤ 2 * Real.exp (-1) ∧
        2 * Real.exp (-1 : ℝ) < 1 := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  let P : Measure (Fin 2 → ℝ) :=
    Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.laplaceMeasure 0 1)
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let X : Fin 2 → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i • e i
  have hcoord_cont (i : Fin 2) : Continuous (fun r : ℝ ↦ r • e i) :=
    continuous_id.smul continuous_const
  have h_indep : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ TauCeti.Probability.laplaceMeasure 0 1)
      (X := fun i r ↦ r • e i) (fun i ↦ (hcoord_cont i).measurable.aemeasurable)
  have h_eval (i : Fin 2) :
      MeasurePreserving (fun ω : Fin 2 → ℝ ↦ ω i) P (TauCeti.Probability.laplaceMeasure 0 1) :=
    measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.laplaceMeasure 0 1) i
  have h_int (i : Fin 2) : Integrable (X i) P :=
    (h_eval i).integrable_comp_of_integrable
      ((TauCeti.Probability.integrable_id_laplaceMeasure 0).smul_const (e i))
  have h_mean (i : Fin 2) : ∫ ω, X i ω ∂P = 0 := by
    have h_eq : ∫ ω, ω i • e i ∂P =
        ∫ r : ℝ, r • e i ∂(TauCeti.Probability.laplaceMeasure 0 1) := by
      rw [← (h_eval i).map_eq,
        integral_map (h_eval i).measurable.aemeasurable (hcoord_cont i).aestronglyMeasurable]
    rw [show ∫ ω, X i ω ∂P = ∫ ω, ω i • e i ∂P from rfl, h_eq, integral_smul_const,
      TauCeti.Probability.integral_id_laplaceMeasure one_pos 0, zero_smul]
  have h_norm (i : Fin 2) (ω : Fin 2 → ℝ) : ‖X i ω‖ = |ω i| := by
    simp [X, e, norm_smul, PiLp.norm_single]
  have h_mom (i : Fin 2) : HasYurinskyMoments (X i) P (Real.sqrt 2) 1 := by
    refine ⟨Real.sqrt_nonneg 2, zero_lt_one, fun p _ ↦ ?_⟩
    simp_rw [h_norm i]
    have hp_int : Integrable (fun ω ↦ |ω i| ^ p) P := by
      simpa only [Function.comp_def, sub_zero] using (h_eval i).integrable_comp_of_integrable
        (TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1) 0 p)
    have hp_val : ∫ ω, |ω i| ^ p ∂P = (Nat.factorial p : ℝ) := by
      have hint_lap := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure (b := 1) one_pos 0 p
      rw [← (h_eval i).map_eq, integral_map (h_eval i).measurable.aemeasurable
        (by fun_prop : Continuous fun r : ℝ ↦ |r - 0| ^ p).aestronglyMeasurable] at hint_lap
      simpa only [sub_zero, one_pow, mul_one] using hint_lap
    refine ⟨hp_int, ?_⟩
    rw [hp_val, Real.sq_sqrt zero_le_two, one_pow, mul_one, div_mul_cancel₀ _ two_ne_zero]
  have h_unbounded (i : Fin 2) : ¬ ∃ M : ℝ, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ M := by
    rintro ⟨M, hM⟩
    let M₀ : ℝ := max M 0
    have h_null : P.real {ω | M₀ < ω i} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hM)
      simp only [Set.mem_ofPred_eq, not_le, h_norm i] at hω ⊢
      exact (lt_of_le_of_lt (le_max_left M 0) hω).trans_le (le_abs_self _)
    have h_eval_pos : 0 < (TauCeti.Probability.laplaceMeasure 0 1).real (Ioi M₀) := by
      rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure one_pos (le_max_right M 0)]; positivity
    have h_eq := (h_eval i).measureReal_preimage (s := Ioi M₀)
      measurableSet_Ioi.nullMeasurableSet
    change P.real {ω | M₀ < ω i} = (TauCeti.Probability.laplaceMeasure 0 1).real (Ioi M₀) at h_eq
    linarith
  have h_pos_tail : 0 < P.real {ω | (4 : ℝ) ≤ ‖∑ i : Fin 2, X i ω‖} := by
    have hsub : {ω : Fin 2 → ℝ | 4 < ω 0} ⊆ {ω | (4 : ℝ) ≤ ‖∑ i : Fin 2, X i ω‖} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hcoord : |ω 0| ≤ ‖∑ i : Fin 2, X i ω‖ := by
        simpa [X, e, Fin.sum_univ_two] using PiLp.norm_apply_le (∑ i : Fin 2, X i ω) 0
      linarith [le_abs_self (ω 0)]
    have h_eq := (h_eval 0).measureReal_preimage (s := Ioi 4) measurableSet_Ioi.nullMeasurableSet
    change P.real {ω : Fin 2 → ℝ | 4 < ω 0} =
      (TauCeti.Probability.laplaceMeasure 0 1).real (Ioi 4) at h_eq
    have h_gt : 0 < P.real {ω : Fin 2 → ℝ | 4 < ω 0} := by
      rw [h_eq, TauCeti.Probability.measureReal_Ioi_laplaceMeasure one_pos (by norm_num)]
      positivity
    exact h_gt.trans_le (measureReal_mono hsub)
  have h_tail : P.real {ω | (4 : ℝ) ≤ ‖∑ i : Fin 2, X i ω‖} ≤ 2 * Real.exp (-1) := by
    have h := h_indep.measureReal_norm_sum_ge_le_yurinsky (s := Finset.univ)
      (σ := fun _ ↦ Real.sqrt 2) (L := 1) (u := 4)
      (fun i _ ↦ h_int i) (fun i _ ↦ h_mean i) (fun i _ ↦ h_mom i) (by norm_num)
    have hsum : (∑ _i : Fin 2, Real.sqrt 2 ^ 2) = 4 := by
      rw [Fin.sum_univ_two, Real.sq_sqrt zero_le_two]; norm_num
    rw [hsum, show -(4 : ℝ) ^ 2 / (2 * (4 + 1 * 4)) = -1 by norm_num] at h
    exact h
  have h_lt_one : 2 * Real.exp (-1 : ℝ) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
    linarith [Real.add_one_lt_exp (one_ne_zero)]
  exact ⟨P, X, inferInstance, inferInstance, h_indep, h_int, h_mean, h_mom, h_unbounded,
    h_pos_tail, h_tail, h_lt_one⟩

/-- **Centering sharpness witness**: removing `∫ X i = 0` breaks Yurinsky's Bernstein bound. -/
theorem exists_nontrivial_yurinskyBernstein_nonzero_mean_witness :
    ∃ (P : Measure (Fin 16 → ℝ))
      (X : Fin 16 → (Fin 16 → ℝ) → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsProbabilityMeasure P ∧
        iIndepFun X P ∧ (∀ i, Integrable (X i) P) ∧
        (∀ i, ∫ ω, X i ω ∂P ≠ 0) ∧
        (∀ i, HasYurinskyMoments (X i) P 1 1) ∧
        2 * Real.exp (-(16 : ℝ) ^ 2 / (2 * ((∑ _i : Fin 16, (1 : ℝ) ^ 2) + 1 * 16))) <
          P.real {ω | (16 : ℝ) ≤ ‖∑ i : Fin 16, X i ω‖} := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  let P : Measure (Fin 16 → ℝ) :=
    Measure.pi (fun _ : Fin 16 ↦ TauCeti.Probability.laplaceMeasure 0 1)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let X : Fin 16 → (Fin 16 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have h_indep : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : Fin 16 ↦ TauCeti.Probability.laplaceMeasure 0 1)
      (X := fun _ _ ↦ e₀) (fun _ ↦ aemeasurable_const)
  have h_int (i : Fin 16) : Integrable (X i) P := integrable_const e₀
  have h_mean (i : Fin 16) : ∫ ω, X i ω ∂P ≠ 0 := by
    rw [integral_const, probReal_univ, one_smul]
    intro h0
    have h0' : e₀ = 0 := h0
    exact one_ne_zero (he₀_norm.symm.trans (by rw [h0', norm_zero]))
  have h_mom (i : Fin 16) : HasYurinskyMoments (X i) P 1 1 :=
    hasYurinskyMoments_of_ae_norm_le aestronglyMeasurable_const zero_le_one zero_lt_one
      (Eventually.of_forall fun _ ↦ he₀_norm.le) (by
        simp only [X, he₀_norm, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one,
          le_refl])
  have h_tail : P.real {ω | (16 : ℝ) ≤ ‖∑ i : Fin 16, X i ω‖} = 1 := by
    have h_univ : {ω : Fin 16 → ℝ | (16 : ℝ) ≤ ‖∑ i : Fin 16, X i ω‖} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, X, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
        Real.norm_of_nonneg (Nat.cast_nonneg _), he₀_norm, mul_one]
      norm_num
    rw [h_univ, probReal_univ]
  have h_bound_lt :
      2 * Real.exp (-(16 : ℝ) ^ 2 / (2 * ((∑ _i : Fin 16, (1 : ℝ) ^ 2) + 1 * 16))) < 1 := by
    rw [show -(16 : ℝ) ^ 2 / (2 * ((∑ _i : Fin 16, (1 : ℝ) ^ 2) + 1 * 16)) = -((4 : ℕ) : ℝ) by
        norm_num,
      Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _),
      show ((4 : ℕ) : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, exp_natCast_mul]
    have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have h4 : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
    linarith [h4]
  exact ⟨P, X, inferInstance, inferInstance, h_indep, h_int, h_mean, h_mom, h_tail ▸ h_bound_lt⟩

end Witnesses

end ProbabilityTheory
