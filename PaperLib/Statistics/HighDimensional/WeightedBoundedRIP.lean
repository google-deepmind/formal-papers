module

public import PaperLib.Statistics.HighDimensional.BoundedRieszRIP
public import PaperLib.Statistics.HighDimensional.WeightedSparsity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Real

/-!
# Weighted Restricted Isometry for Bounded Orthonormal Systems

This module derives the high-probability weighted Restricted Isometry Property (wRIP) for random
Monte Carlo sampling from bounded orthonormal systems from the continuous bounded Riesz system
theorem `ProbabilityTheory.bounded_riesz_system_rip`
(`PaperLib.Statistics.HighDimensional.BoundedRieszRIP`), together with fixed-floor reduced-log
corollaries, joint heavy-column concentration bounds, and unconditional base-case / sharpness
theorems under standard Lean axioms:

1. **Weighted RIP sampling theorems**:
   `ProbabilityTheory.bounded_orthonormal_weighted_rip`, giving product probability at least
   $1 - \varepsilon$ that the normalized Monte Carlo sampling matrix satisfies the weighted
   Restricted Isometry Property of budget $k \ge 1$ and distortion $\delta \in (0, 1)$ whenever
   $C \delta^{-2} k (\log(e |J|) \log^2(e k / \delta) \log^2(e / \delta) + \log(2 / \varepsilon))
   \le m$.
2. **Fixed-floor reduced-logarithm and joint heavy-column corollaries**:
   `ProbabilityTheory.bounded_orthonormal_weighted_rip_of_floor` (absorbing $\log^2(e / \delta_0)$
   and reducing $\log^2(e k / \delta)$ to $\log^2(k / \delta)$ when $\delta_0 \le \delta < 1$ and
   $2 \le k / \delta$),
   `ProbabilityTheory.bounded_orthonormal_wrip_and_heavy_col` (simultaneously guaranteeing weighted
   RIP at budget $74 k$ and empirical column bounds on heavy coordinates $w_j^2 > 36 k$),
   and `ProbabilityTheory.bounded_orthonormal_wrip_and_heavy_col_of_floor`.
3. **Unmarked base case and sample-complexity sharpness under standard Lean axioms**:
   `ProbabilityTheory.prob_wrip_const_one_unique_eq_one` (exact probability $1$ on a singleton
   unit dictionary for every $m \ge 1$) and
   `ProbabilityTheory.prob_wrip_twoPoint_walsh_one_sample_eq_zero` (exact probability
   $0 < 1 - \varepsilon$ for the two-point Walsh dictionary at $m = 1$ when the sample-complexity
   bound is omitted).

## Main declarations

- `ProbabilityTheory.bounded_orthonormal_weighted_rip`.
- `ProbabilityTheory.bounded_orthonormal_weighted_rip_of_floor`.
- `ProbabilityTheory.bounded_orthonormal_wrip_and_heavy_col`.
- `ProbabilityTheory.bounded_orthonormal_wrip_and_heavy_col_of_floor`.
- `ProbabilityTheory.prob_wrip_const_one_unique_eq_one`.
- `ProbabilityTheory.prob_wrip_twoPoint_walsh_one_sample_eq_zero`.

## References

* Ben Adcock, Simone Brugiapaglia, Nick Dexter, Sebastian Moraga, *Learning smooth functions in
  high dimensions: from sparse polynomials to deep neural networks*, arXiv:2404.03761 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory Matrix
open scoped Matrix

/-! ### 1. Weighted Restricted Isometry for Bounded Orthonormal Systems -/

private lemma one_le_log_exp_one_mul_card {J : Type*} [Fintype J] [Nonempty J] :
    1 ≤ Real.log (Real.exp 1 * (Fintype.card J : ℝ)) := by
  have hcard : (1 : ℝ) ≤ (Fintype.card J : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  linarith [Real.log_nonneg hcard]

private lemma one_le_log_exp_one_mul_div {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ Real.log (Real.exp 1 * x) := by
  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  linarith [Real.log_nonneg hx]

private lemma log_exp_one_mul_div_sq_le {k δ : ℝ} (hdiv : 2 ≤ k / δ) :
    Real.log (Real.exp 1 * k / δ) ^ 2 ≤ 9 * Real.log (k / δ) ^ 2 := by
  have hkδ_pos : 0 < k / δ := lt_of_lt_of_le (by norm_num) hdiv
  have hlog2 : Real.log 2 ≤ Real.log (k / δ) := Real.log_le_log (by norm_num) hdiv
  have h1 : 1 ≤ 2 * Real.log (k / δ) := by linarith [Real.log_two_gt_d9]
  have hlog_eq : Real.log (Real.exp 1 * k / δ) = 1 + Real.log (k / δ) := by
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' hkδ_pos.ne', Real.log_exp]
  rw [hlog_eq]
  nlinarith

private lemma prob_inter_ge_of_prob_ge {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {E₁ E₂ : Set α} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    {ε : ℝ} (h₁ : 1 - ε / 2 ≤ ν.real E₁) (h₂ : 1 - ε / 2 ≤ ν.real E₂) :
    1 - ε ≤ ν.real (E₁ ∩ E₂) := by
  have hc1 : ν.real E₁ᶜ ≤ ε / 2 := by
    have h := measureReal_compl hE₁ (μ := ν); rw [probReal_univ] at h; linarith
  have hc2 : ν.real E₂ᶜ ≤ ε / 2 := by
    have h := measureReal_compl hE₂ (μ := ν); rw [probReal_univ] at h; linarith
  have hcompl_inter : ν.real (E₁ ∩ E₂)ᶜ ≤ ε := by
    rw [Set.compl_inter]
    exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (by linarith)
  have h := measureReal_compl (hE₁.inter hE₂) (μ := ν)
  rw [probReal_univ] at h
  linarith

private lemma log_scale_inv_mul_sq_le {α x : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2)
    (hx : 1 ≤ x) :
    Real.log (x / α) ^ 2 ≤ (Real.log (1 / α) + 1) ^ 2 * Real.log (Real.exp 1 * x) ^ 2 := by
  have hinv : 2 ≤ 1 / α := by rw [le_div_iff₀ hα_pos]; linarith
  have hlogα : 0 ≤ Real.log (1 / α) := Real.log_nonneg (by linarith)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog_ex : Real.log (Real.exp 1 * x) = 1 + Real.log x := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hx_pos.ne', Real.log_exp]
  have hlog_eq : Real.log (x / α) = Real.log (1 / α) + Real.log x := by
    rw [show x / α = (1 / α) * x by ring, Real.log_mul (by positivity) hx_pos.ne']
  have h1 : 1 ≤ Real.log (Real.exp 1 * x) := one_le_log_exp_one_mul_div hx
  have hle : Real.log (x / α) ≤ (Real.log (1 / α) + 1) * Real.log (Real.exp 1 * x) := by
    rw [hlog_eq, hlog_ex]
    nlinarith
  have hnn : 0 ≤ Real.log (x / α) := by rw [hlog_eq]; positivity
  rw [← mul_pow]
  exact pow_le_pow_left₀ hnn hle 2

private lemma bounded_orthonormal_wrip_of_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {J : Type*} [Fintype J] {ψ : J → Ω → ℝ} {w : J → ℝ}
    (hbos : MeasureTheory.IsBoundedOrthonormalSystem μ ψ w) {m : ℕ} (hm : 1 ≤ m) {k δ δ' c₁ : ℝ}
    (hδ0 : 0 < δ) (hδ'_pos : 0 < δ') (hc₁ : 0 < c₁) (h2c : 2 * c₁ * δ' ≤ δ)
    {y : Fin m → Ω}
    (hy : y ∈ boundedRieszRIPEvent μ (fun ω j ↦ ψ j ω) (weightedL1Ball w k) m δ' c₁) :
    (Matrix.normalizedSamplingMatrix m ψ y).IsWeightedRestrictedIsometry w k δ := by
  classical
  let X : Ω → J → ℝ := fun ω j ↦ ψ j ω
  let T : Set (J → ℝ) := weightedL1Ball w k
  have hT_ne : T.Nonempty := weightedL1Ball_nonempty w k
  have _ : Nonempty T := hT_ne.to_subtype
  have hsup_le : rieszSupSecondMoment μ X T ≤ 1 := by
    refine ciSup_le fun z ↦ ?_
    change rieszLinearSecondMoment μ X z.val ≤ 1
    have hiso : rieszLinearSecondMoment μ X z.val = PaperLib.Matrix.vecL2NormSq z.val :=
      hbos.integral_sq_linear_comb z.val
    rw [hiso, PaperLib.Matrix.vecL2NormSq_def]
    exact z.property.1
  have hsup_nn : 0 ≤ rieszSupSecondMoment μ X T :=
    Real.iSup_nonneg fun z ↦ rieszLinearSecondMoment_nonneg μ X z.val
  have hbd_scale : c₁ * δ' * (1 + rieszSupSecondMoment μ X T) ≤ δ := calc
    c₁ * δ' * (1 + rieszSupSecondMoment μ X T) ≤ c₁ * δ' * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc₁.le hδ'_pos.le)
    _ = 2 * c₁ * δ' := by ring
    _ ≤ δ := h2c
  rw [Matrix.isWeightedRestrictedIsometry_iff]
  refine ⟨hδ0.le, fun S hS v hv ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hnv_pos : 0 < PaperLib.Matrix.vecL2NormSq v := by
      have hne : ∃ j₀ : J, v j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hv0 (funext hall)
      obtain ⟨j₀, hj₀⟩ := hne
      rw [PaperLib.Matrix.vecL2NormSq_def]
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
        (Finset.single_le_sum (f := fun j ↦ v j ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ j₀))
    let r : ℝ := Real.sqrt (PaperLib.Matrix.vecL2NormSq v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hnv_pos
    have hr_sq : r ^ 2 = PaperLib.Matrix.vecL2NormSq v := Real.sq_sqrt hnv_pos.le
    let z : J → ℝ := fun j ↦ v j / r
    have hz_norm : (∑ j : J, z j ^ 2) = 1 := by
      simp only [z, div_pow]
      rw [← Finset.sum_div, ← PaperLib.Matrix.vecL2NormSq_def, hr_sq, div_self hnv_pos.ne']
    have hz_supp_card :
        (∑ j ∈ Finset.univ.filter (fun j : J ↦ z j ≠ 0), w j ^ 2) ≤ k := by
      have hsub : Finset.univ.filter (fun j : J ↦ z j ≠ 0) ⊆ S := fun j hj ↦ by
        have hzj : z j ≠ 0 := (Finset.mem_filter.mp hj).2
        by_contra hjS
        exact hzj (by simp [z, hv j hjS])
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans
        (Matrix.weightedSupportCard_def w S ▸ hS)
    have hk_nn : 0 ≤ k := by
      have h0 := weightedSupportCard_nonneg w S
      exact h0.trans hS
    have hzT : z ∈ T :=
      sparseSupport_subset_weightedL1Ball w k hk_nn ⟨hz_norm.le, hz_supp_card⟩
    have hdev := (abs_le.mp ((hy z hzT).trans hbd_scale))
    have hpop : rieszLinearSecondMoment μ X z = 1 :=
      (hbos.integral_sq_linear_comb z).trans (by rw [PaperLib.Matrix.vecL2NormSq_def, hz_norm])
    have hemp : rieszEmpiricalSecondMoment X y z =
        PaperLib.Matrix.vecL2NormSq (Matrix.normalizedSamplingMatrix m ψ y *ᵥ z) := by
      rw [Matrix.vecL2NormSq_normalizedSamplingMatrix_mulVec hm]
      rfl
    have hz_bounds : 1 - δ ≤
      PaperLib.Matrix.vecL2NormSq (Matrix.normalizedSamplingMatrix m ψ y *ᵥ z) ∧
        PaperLib.Matrix.vecL2NormSq (Matrix.normalizedSamplingMatrix m ψ y *ᵥ z) ≤ 1 + δ := by
      rw [hpop, hemp] at hdev
      exact ⟨by linarith [hdev.1], by linarith [hdev.2]⟩
    have hv_smul : v = r • z := funext fun j ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, z]
      field_simp [hr_pos.ne']
    have hAv_sq : PaperLib.Matrix.vecL2NormSq (Matrix.normalizedSamplingMatrix m ψ y *ᵥ v) =
        PaperLib.Matrix.vecL2NormSq v *
          PaperLib.Matrix.vecL2NormSq (Matrix.normalizedSamplingMatrix m ψ y *ᵥ z) := by
      conv_lhs => rw [hv_smul, Matrix.mulVec_smul, PaperLib.Matrix.vecL2NormSq_def]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← Finset.mul_sum, hr_sq, ← PaperLib.Matrix.vecL2NormSq_def]
    rw [hAv_sq]
    exact ⟨by nlinarith, by nlinarith⟩

/-- High-probability weighted Restricted Isometry theorem for independent Monte Carlo sampling
from a finite bounded orthonormal system, derived from `ProbabilityTheory.bounded_riesz_system_rip`
(Brugiapaglia, Dirksen, Jung, and Rauhut, *Appl. Comput. Harmon. Anal.* 53:231–269, 2021,
Theorem 2.13; see also Rauhut and Ward, *Appl. Comput. Harmon. Anal.* 40(2):321–351, 2016,
Theorem 2.11, and Adcock, Brugiapaglia, and Webster, *Sparse Polynomial Approximation of
High-Dimensional Functions*, SIAM, 2022, Theorem 6.19): there exists a universal constant
$C \ge 1$ such that whenever $1 \le m$, $1 \le k$, $0 < \delta < 1$, $0 < \varepsilon < 1$, and
$C \delta^{-2} k (\log(e |J|) \log^2(e k / \delta) \log^2(e / \delta) + \log(2 / \varepsilon))
\le m$,
the normalized sampling matrix satisfies `Matrix.IsWeightedRestrictedIsometry w k δ` with product
probability at least $1 - \varepsilon$. -/
theorem bounded_orthonormal_weighted_rip.{u, v} :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {J : Type v} [Fintype J] [Nonempty J] {ψ : J → Ω → ℝ} {w : J → ℝ},
        MeasureTheory.IsBoundedOrthonormalSystem μ ψ w →
        ∀ {m : ℕ} {k δ ε : ℝ},
          1 ≤ m → 1 ≤ k → 0 < δ → δ < 1 → 0 < ε → ε < 1 →
          C * δ⁻¹ ^ 2 * k *
            (Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
              Real.log (Real.exp 1 * k / δ) ^ 2 * Real.log (Real.exp 1 / δ) ^ 2 +
              Real.log (2 / ε)) ≤ (m : ℝ) →
          1 - ε ≤ (Measure.pi fun _ : Fin m ↦ μ).real
            {y : Fin m → Ω |
              (Matrix.normalizedSamplingMatrix m ψ y).IsWeightedRestrictedIsometry w k δ} := by
  obtain ⟨κ, c₀, c₁, c₂, hκ, hc₀, hc₁, hc₂, hrip⟩ := bounded_riesz_system_rip.{u, v}
  let α : ℝ := min (1 / (2 * c₁)) (min (κ / 2) (1 / 2))
  have hα_pos : 0 < α := lt_min (by positivity) (lt_min (half_pos hκ) (by norm_num))
  have hα_c1 : α ≤ 1 / (2 * c₁) := min_le_left _ _
  have hα_κ : α ≤ κ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hα_half : α ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let Lα : ℝ := Real.log (1 / α) + 1
  have hinvα : 2 ≤ 1 / α := by rw [le_div_iff₀ hα_pos]; linarith
  have hLα_pos : 0 < Lα := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 / α)
    dsimp only [Lα]; linarith
  let C₁ : ℝ := c₀ * α⁻¹ ^ 2 * Lα ^ 4
  let C₂ : ℝ := (c₂ * α ^ 2)⁻¹
  let C : ℝ := max 1 (max C₁ C₂)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro Ω _ μ _ J _ _ ψ w hbos m k δ ε hm hk hδ0 hδ1 hε0 hε1 hm_bound
  let X : Ω → J → ℝ := fun ω j ↦ ψ j ω
  have hw1 : ∀ j : J, 1 ≤ w j := hbos.one_le_weight
  have hX_meas : Measurable X := measurable_pi_iff.mpr hbos.measurable
  have hX_bdd : ∀ j : J, ∀ᵐ ω ∂μ, |X ω j| ≤ w j := fun j ↦ ae_of_all μ (hbos.abs_le j)
  let δ' : ℝ := α * δ
  have hδ'_pos : 0 < δ' := mul_pos hα_pos hδ0
  have hδ'_half : δ' ≤ 1 / 2 :=
    (mul_le_mul hα_half hδ1.le hδ0.le (by norm_num)).trans (by norm_num)
  have hδ'_lt : δ' < κ := by
    have h1 : α * δ < α * 1 := mul_lt_mul_of_pos_left hδ1 hα_pos
    linarith
  have h2c : 2 * c₁ * δ' ≤ δ := by
    have h1 : 2 * c₁ * α ≤ 1 := by
      calc 2 * c₁ * α ≤ 2 * c₁ * (1 / (2 * c₁)) :=
            mul_le_mul_of_nonneg_left hα_c1 (by positivity)
        _ = 1 := by field_simp [hc₁.ne']
    calc 2 * c₁ * δ' = (2 * c₁ * α) * δ := by dsimp [δ']; ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right h1 hδ0.le
      _ = δ := one_mul δ
  have hlogN_nn : 0 ≤ Real.log (Real.exp 1 * (Fintype.card J : ℝ)) :=
    zero_le_one.trans one_le_log_exp_one_mul_card
  have hlogk_nn : 0 ≤ Real.log (Real.exp 1 * k / δ) ^ 2 := sq_nonneg _
  have hlogd_nn : 0 ≤ Real.log (Real.exp 1 / δ) ^ 2 := sq_nonneg _
  have hlogε_nn : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hC₁_le : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_right 1 _)
  have hC₂_le : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_right 1 _)
  have hm_rip : c₀ * δ'⁻¹ ^ 2 * k * Real.log (Real.exp 1 * Fintype.card J) *
      (Real.log (k / δ')) ^ 2 * (Real.log (1 / δ')) ^ 2 ≤ (m : ℝ) := by
    have hkδ1 : 1 ≤ k / δ := (one_le_div hδ0).mpr (by linarith)
    have h1δ1 : 1 ≤ 1 / δ := (one_le_div hδ0).mpr hδ1.le
    have hlog1 := log_scale_inv_mul_sq_le hα_pos hα_half hkδ1
    have hlog2 := log_scale_inv_mul_sq_le hα_pos hα_half h1δ1
    have heq1 : (k / δ) / α = k / δ' := by dsimp [δ']; ring
    have heq2 : (1 / δ) / α = 1 / δ' := by dsimp [δ']; ring
    have heq3 : Real.exp 1 * (k / δ) = Real.exp 1 * k / δ := by ring
    have heq4 : Real.exp 1 * (1 / δ) = Real.exp 1 / δ := by ring
    rw [heq1, heq3] at hlog1
    rw [heq2, heq4] at hlog2
    have hprod_logs : Real.log (k / δ') ^ 2 * Real.log (1 / δ') ^ 2 ≤
        Lα ^ 4 * (Real.log (Real.exp 1 * k / δ) ^ 2 * Real.log (Real.exp 1 / δ) ^ 2) := by
      have hmul := mul_le_mul hlog1 hlog2 (sq_nonneg _) (by positivity)
      exact hmul.trans_eq (by ring)
    have hδ'inv : δ'⁻¹ ^ 2 = α⁻¹ ^ 2 * δ⁻¹ ^ 2 := by dsimp [δ']; rw [mul_inv, mul_pow]
    calc c₀ * δ'⁻¹ ^ 2 * k * Real.log (Real.exp 1 * Fintype.card J) *
          (Real.log (k / δ')) ^ 2 * (Real.log (1 / δ')) ^ 2
      _ = (c₀ * α⁻¹ ^ 2) * δ⁻¹ ^ 2 * k * Real.log (Real.exp 1 * Fintype.card J) *
            (Real.log (k / δ') ^ 2 * Real.log (1 / δ') ^ 2) := by rw [hδ'inv]; ring
      _ ≤ (c₀ * α⁻¹ ^ 2) * δ⁻¹ ^ 2 * k * Real.log (Real.exp 1 * Fintype.card J) *
            (Lα ^ 4 * (Real.log (Real.exp 1 * k / δ) ^ 2 * Real.log (Real.exp 1 / δ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod_logs (by positivity)
      _ = C₁ * δ⁻¹ ^ 2 * k *
            (Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
              Real.log (Real.exp 1 * k / δ) ^ 2 * Real.log (Real.exp 1 / δ) ^ 2) := by
          dsimp [C₁]; ring
      _ ≤ C * δ⁻¹ ^ 2 * k *
            (Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
              Real.log (Real.exp 1 * k / δ) ^ 2 * Real.log (Real.exp 1 / δ) ^ 2 +
              Real.log (2 / ε)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC₁_le (sq_nonneg _)) (by linarith)) ?_
            (by positivity) (by positivity)
          linarith
      _ ≤ (m : ℝ) := hm_bound
  have hm_tail : 2 * Real.exp (-c₂ * δ' ^ 2 * (m : ℝ) / k) ≤ ε := by
    have hlog_le : Real.log (2 / ε) ≤ c₂ * δ' ^ 2 * (m : ℝ) / k := by
      have hC2m : C₂ * δ⁻¹ ^ 2 * k * Real.log (2 / ε) ≤ (m : ℝ) := by
        calc C₂ * δ⁻¹ ^ 2 * k * Real.log (2 / ε)
          _ ≤ C * δ⁻¹ ^ 2 * k *
                (Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
                  Real.log (Real.exp 1 * k / δ) ^ 2 * Real.log (Real.exp 1 / δ) ^ 2 +
                  Real.log (2 / ε)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC₂_le (sq_nonneg _)) (by linarith)) ?_
                hlogε_nn (by positivity)
              nlinarith [mul_nonneg (mul_nonneg hlogN_nn hlogk_nn) hlogd_nn]
          _ ≤ (m : ℝ) := hm_bound
      have hden_pos : 0 < c₂ * α ^ 2 := mul_pos hc₂ (sq_pos_of_pos hα_pos)
      have hmul := mul_le_mul_of_nonneg_left hC2m hden_pos.le
      have hlhs_eq : (c₂ * α ^ 2) * (C₂ * δ⁻¹ ^ 2 * k * Real.log (2 / ε)) =
          δ⁻¹ ^ 2 * k * Real.log (2 / ε) := by
        dsimp [C₂]; field_simp [hden_pos.ne']
      have hmul_pos : 0 < δ ^ 2 / k := div_pos (sq_pos_of_pos hδ0) (by linarith)
      have hmul2 := mul_le_mul_of_nonneg_right hmul hmul_pos.le
      rw [hlhs_eq] at hmul2
      have hsimp1 : δ⁻¹ ^ 2 * k * Real.log (2 / ε) * (δ ^ 2 / k) = Real.log (2 / ε) := by
        field_simp [hδ0.ne', (by linarith : k ≠ 0)]
      have hsimp2 : (c₂ * α ^ 2) * (m : ℝ) * (δ ^ 2 / k) = c₂ * δ' ^ 2 * (m : ℝ) / k := by
        dsimp [δ']; ring
      rwa [hsimp1, hsimp2] at hmul2
    have hexp_le : Real.exp (-c₂ * δ' ^ 2 * (m : ℝ) / k) ≤ ε / 2 := by
      have hneg : -c₂ * δ' ^ 2 * (m : ℝ) / k ≤ -Real.log (2 / ε) := calc
        -c₂ * δ' ^ 2 * (m : ℝ) / k = -(c₂ * δ' ^ 2 * (m : ℝ) / k) := by ring
        _ ≤ -Real.log (2 / ε) := neg_le_neg hlog_le
      calc Real.exp (-c₂ * δ' ^ 2 * (m : ℝ) / k)
        _ ≤ Real.exp (-Real.log (2 / ε)) := Real.exp_le_exp.mpr hneg
        _ = ε / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    linarith
  have hprob_rip := hrip hw1 hX_meas hX_bdd hk (weightedL1Ball_nonempty w k) Set.Subset.rfl
    hδ'_pos hδ'_half hδ'_lt hm_rip
  have hsub : boundedRieszRIPEvent μ X (weightedL1Ball w k) m δ' c₁ ⊆
      {y : Fin m → Ω |
        (Matrix.normalizedSamplingMatrix m ψ y).IsWeightedRestrictedIsometry w k δ} :=
    fun y hy ↦ bounded_orthonormal_wrip_of_event μ hbos hm hδ0 hδ'_pos hc₁ h2c hy
  have hmono : (Measure.pi fun _ : Fin m ↦ μ).real
        (boundedRieszRIPEvent μ X (weightedL1Ball w k) m δ' c₁) ≤
      (Measure.pi fun _ : Fin m ↦ μ).real
        {y : Fin m → Ω |
          (Matrix.normalizedSamplingMatrix m ψ y).IsWeightedRestrictedIsometry w k δ} :=
    measureReal_mono hsub (measure_ne_top _ _)
  linarith

/-! ### 2. Fixed-floor reduced-logarithm and joint heavy-column corollaries -/

/-- Fixed-floor reduced-logarithm form of `bounded_orthonormal_weighted_rip`: for any positive
distortion floor $\delta_0 > 0$, there exists $C \ge 1$ (depending only on $\delta_0$) such that
under $\delta_0 \le \delta < 1$ and $2 \le k / \delta$, the $\log^2(e / \delta)$ factor is
absorbed into $C$ and $\log^2(e k / \delta)$ reduces to $\log^2(k / \delta)$. -/
theorem bounded_orthonormal_weighted_rip_of_floor.{u, v} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {J : Type v} [Fintype J] [Nonempty J] {ψ : J → Ω → ℝ} {w : J → ℝ},
        MeasureTheory.IsBoundedOrthonormalSystem μ ψ w →
        ∀ {m : ℕ} {k δ ε : ℝ},
          1 ≤ m → 1 ≤ k → δ₀ ≤ δ → δ < 1 → 2 ≤ k / δ → 0 < ε → ε < 1 →
          C * δ⁻¹ ^ 2 * k *
            (Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
              Real.log (k / δ) ^ 2 + Real.log (2 / ε)) ≤ (m : ℝ) →
          1 - ε ≤ (Measure.pi fun _ : Fin m ↦ μ).real
            {y : Fin m → Ω |
              (Matrix.normalizedSamplingMatrix m ψ y).IsWeightedRestrictedIsometry w k δ} := by
  obtain ⟨C₀, hC₀, hBOS⟩ := bounded_orthonormal_weighted_rip.{u, v}
  let M : ℝ := max 1 (Real.log (Real.exp 1 / δ₀))
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨9 * M ^ 2 * C₀, by nlinarith [one_le_pow₀ hM1 (n := 2)], ?_⟩
  intro Ω _ μ _ J _ _ ψ w hbos m k δ ε hm hk hδ_lo hδ1 hdiv hε0 hε1 hm_bound
  have hδ0 : 0 < δ := lt_of_lt_of_le hδ₀ hδ_lo
  refine hBOS μ hbos hm hk hδ0 hδ1 hε0 hε1 (le_trans ?_ hm_bound)
  have hN : 0 ≤ Real.log (Real.exp 1 * (Fintype.card J : ℝ)) :=
    zero_le_one.trans one_le_log_exp_one_mul_card
  have hsq_k := log_exp_one_mul_div_sq_le hdiv
  have hlog_d_le : Real.log (Real.exp 1 / δ) ≤ M :=
    (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (Real.exp_pos 1).le hδ₀ hδ_lo)).trans (le_max_right _ _)
  have hlog_d_nn : 0 ≤ Real.log (Real.exp 1 / δ) := by
    rw [← mul_one_div (Real.exp 1) δ]
    exact zero_le_one.trans (one_le_log_exp_one_mul_div ((one_le_div hδ0).mpr hδ1.le))
  have hsq_d : Real.log (Real.exp 1 / δ) ^ 2 ≤ M ^ 2 := by
    nlinarith
  have hlogε : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hinner : Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
        Real.log (Real.exp 1 * k / δ) ^ 2 * Real.log (Real.exp 1 / δ) ^ 2 + Real.log (2 / ε) ≤
      (9 * M ^ 2) * (Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
        Real.log (k / δ) ^ 2 + Real.log (2 / ε)) := by
    have h9M : 1 ≤ 9 * M ^ 2 := by nlinarith [one_le_pow₀ hM1 (n := 2)]
    have hprod_le : Real.log (Real.exp 1 * k / δ) ^ 2 * Real.log (Real.exp 1 / δ) ^ 2 ≤
        (9 * M ^ 2) * Real.log (k / δ) ^ 2 := by
      have h1 := mul_le_mul hsq_k hsq_d (sq_nonneg _) (by positivity)
      exact h1.trans_eq (by ring)
    have hmul := mul_le_mul_of_nonneg_left hprod_le hN
    nlinarith
  have hpref : 0 ≤ C₀ * δ⁻¹ ^ 2 * k := by positivity
  calc C₀ * δ⁻¹ ^ 2 * k * (Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
          Real.log (Real.exp 1 * k / δ) ^ 2 * Real.log (Real.exp 1 / δ) ^ 2 + Real.log (2 / ε))
    _ ≤ C₀ * δ⁻¹ ^ 2 * k * ((9 * M ^ 2) * (Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
          Real.log (k / δ) ^ 2 + Real.log (2 / ε))) := mul_le_mul_of_nonneg_left hinner hpref
    _ = 9 * M ^ 2 * C₀ * δ⁻¹ ^ 2 * k * (Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
          Real.log (k / δ) ^ 2 + Real.log (2 / ε)) := by ring

/-- Joint weighted Restricted Isometry and heavy-column concentration theorem for bounded
orthonormal systems: there exists a universal constant $C \ge 1$ such that under
$C \delta^{-2} k (\log(e |J|) \log^2(e k / \delta) \log^2(e / \delta) + \log(2 / \varepsilon))
\le m$,
with product probability at least $1 - \varepsilon$ the normalized sampling matrix simultaneously
satisfies `Matrix.IsWeightedRestrictedIsometry w (74 * k) δ` and bounds every heavy column
($w_j^2 > 36 k$) by $\frac{1}{4} w_j / \sqrt{k}$. -/
theorem bounded_orthonormal_wrip_and_heavy_col.{u, v} :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {J : Type v} [Fintype J] [Nonempty J] {ψ : J → Ω → ℝ} {w : J → ℝ},
        MeasureTheory.IsBoundedOrthonormalSystem μ ψ w →
        ∀ {m : ℕ} {k δ ε : ℝ},
          1 ≤ m → 1 ≤ k → 0 < δ → δ < 1 → 0 < ε → ε < 1 →
          C * δ⁻¹ ^ 2 * k *
            (Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
              Real.log (Real.exp 1 * k / δ) ^ 2 * Real.log (Real.exp 1 / δ) ^ 2 +
              Real.log (2 / ε)) ≤ (m : ℝ) →
          1 - ε ≤ (Measure.pi fun _ : Fin m ↦ μ).real
            {y : Fin m → Ω |
              (Matrix.normalizedSamplingMatrix m ψ y).IsWeightedRestrictedIsometry
                w (74 * k) δ ∧
              ∀ j : J, 36 * k < (w j) ^ 2 →
                Real.sqrt (∑ i : Fin m, (Matrix.normalizedSamplingMatrix m ψ y i j) ^ 2) ≤
                  (1 / 4) * (w j / Real.sqrt k)} := by
  obtain ⟨C₀, hC₀, hRW⟩ := bounded_orthonormal_weighted_rip.{u, v}
  refine ⟨max (4736 * C₀) 130, by linarith [le_max_right (4736 * C₀) 130], ?_⟩
  intro Ω _ μ _ J _ _ ψ w hbos m k δ ε hm hk hδ0 hδ1 hε0 hε1 hm_bound
  set N : ℝ := (Fintype.card J : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hlogN1 : 1 ≤ Real.log (Real.exp 1 * N) := one_le_log_exp_one_mul_card
  have hkδ1 : 1 ≤ k / δ := by rw [one_le_div hδ0]; linarith
  have hlog_ekδ : 1 ≤ Real.log (Real.exp 1 * k / δ) := by
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    linarith [Real.log_nonneg hkδ1]
  have hlog_ed : 1 ≤ Real.log (Real.exp 1 / δ) := by
    rw [← mul_one_div (Real.exp 1) δ]
    exact one_le_log_exp_one_mul_div ((one_le_div hδ0).mpr hδ1.le)
  have hlog74 : Real.log 74 ≤ 7 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h74 : (74 : ℝ) ≤ Real.exp 7 := calc
      (74 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 7
      _ = Real.exp 7 := by rw [← Real.exp_natCast_mul]; norm_num
    exact (Real.log_le_log (by norm_num) h74).trans_eq (Real.log_exp 7)
  have hlog_74k : Real.log (Real.exp 1 * (74 * k) / δ) ^ 2 ≤
      64 * Real.log (Real.exp 1 * k / δ) ^ 2 := by
    have heq : Real.log (Real.exp 1 * (74 * k) / δ) =
        Real.log 74 + Real.log (Real.exp 1 * k / δ) := by
      have hrewrite : Real.exp 1 * (74 * k) / δ = 74 * (Real.exp 1 * k / δ) := by ring
      rw [hrewrite, Real.log_mul (by norm_num) (by positivity)]
    rw [heq]
    have hle8 : Real.log 74 + Real.log (Real.exp 1 * k / δ) ≤
        8 * Real.log (Real.exp 1 * k / δ) := by linarith
    have hnn : 0 ≤ Real.log 74 + Real.log (Real.exp 1 * k / δ) :=
      add_nonneg (Real.log_nonneg (by norm_num)) (zero_le_one.trans hlog_ekδ)
    nlinarith
  have h2ε : 2 ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hlog_ε2 : Real.log (2 / (ε / 2)) ≤ 2 * Real.log (2 / ε) := by
    have heq : 2 / (ε / 2) = 2 * (2 / ε) := by ring
    rw [heq, Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num) h2ε]
  have hlog_ε_nn : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by linarith)
  set L : ℝ := Real.log (Real.exp 1 * N) * Real.log (Real.exp 1 * k / δ) ^ 2 *
    Real.log (Real.exp 1 / δ) ^ 2 + Real.log (2 / ε)
  have hL_nn : 0 ≤ L := by positivity
  have hm_wrip : C₀ * δ⁻¹ ^ 2 * (74 * k) *
      (Real.log (Real.exp 1 * N) * Real.log (Real.exp 1 * (74 * k) / δ) ^ 2 *
        Real.log (Real.exp 1 / δ) ^ 2 + Real.log (2 / (ε / 2))) ≤ (m : ℝ) := by
    have hinner : Real.log (Real.exp 1 * N) * Real.log (Real.exp 1 * (74 * k) / δ) ^ 2 *
        Real.log (Real.exp 1 / δ) ^ 2 + Real.log (2 / (ε / 2)) ≤ 64 * L := by
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hlog_74k (sq_nonneg (Real.log (Real.exp 1 / δ))))
        (zero_le_one.trans hlogN1)
      dsimp only [L]; linarith
    have hpref : 0 ≤ C₀ * δ⁻¹ ^ 2 * (74 * k) := by positivity
    have hCmax : 4736 * C₀ ≤ max (4736 * C₀) 130 := le_max_left _ _
    calc C₀ * δ⁻¹ ^ 2 * (74 * k) *
          (Real.log (Real.exp 1 * N) * Real.log (Real.exp 1 * (74 * k) / δ) ^ 2 *
            Real.log (Real.exp 1 / δ) ^ 2 + Real.log (2 / (ε / 2)))
      _ ≤ C₀ * δ⁻¹ ^ 2 * (74 * k) * (64 * L) := mul_le_mul_of_nonneg_left hinner hpref
      _ = (4736 * C₀) * (δ⁻¹ ^ 2 * k * L) := by ring
      _ ≤ max (4736 * C₀) 130 * (δ⁻¹ ^ 2 * k * L) :=
          mul_le_mul_of_nonneg_right hCmax (by positivity)
      _ = max (4736 * C₀) 130 * δ⁻¹ ^ 2 * k * L := by ring
      _ ≤ (m : ℝ) := hm_bound
  have hm_heavy : 65 * k * Real.log (2 * N / (ε / 2)) ≤ (m : ℝ) := by
    have hlog_4N : Real.log (2 * N / (ε / 2)) ≤ 2 * L := by
      have heq : 2 * N / (ε / 2) = N * (2 / (ε / 2)) := by ring
      rw [heq, Real.log_mul hN_pos.ne' (by positivity)]
      have hN_le : Real.log N ≤
          Real.log (Real.exp 1 * N) * Real.log (Real.exp 1 * k / δ) ^ 2 *
            Real.log (Real.exp 1 / δ) ^ 2 := by
        have h1 : Real.log N ≤ Real.log (Real.exp 1 * N) := by
          rw [Real.log_mul (Real.exp_pos 1).ne' hN_pos.ne', Real.log_exp]; linarith
        have h0 : 0 ≤ Real.log (Real.exp 1 * N) := zero_le_one.trans hlogN1
        have hsq1 : 1 ≤ Real.log (Real.exp 1 * k / δ) ^ 2 := by nlinarith
        have hsq2 : 1 ≤ Real.log (Real.exp 1 / δ) ^ 2 := by nlinarith
        have hmul1 :
            Real.log N ≤ Real.log (Real.exp 1 * N) * Real.log (Real.exp 1 * k / δ) ^ 2 :=
          h1.trans (le_mul_of_one_le_right h0 hsq1)
        exact hmul1.trans (le_mul_of_one_le_right (mul_nonneg h0 (sq_nonneg _)) hsq2)
      have hterm_nn : 0 ≤ Real.log (Real.exp 1 * N) * Real.log (Real.exp 1 * k / δ) ^ 2 *
          Real.log (Real.exp 1 / δ) ^ 2 := by positivity
      dsimp only [L]; linarith
    have hδ_inv : 1 ≤ δ⁻¹ ^ 2 := by
      have h1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1.le
      nlinarith
    have hCmax : (130 : ℝ) ≤ max (4736 * C₀) 130 := le_max_right _ _
    calc 65 * k * Real.log (2 * N / (ε / 2))
      _ ≤ 65 * k * (2 * L) := mul_le_mul_of_nonneg_left hlog_4N (by positivity)
      _ = 130 * (1 * (k * L)) := by ring
      _ ≤ max (4736 * C₀) 130 * (δ⁻¹ ^ 2 * (k * L)) :=
          mul_le_mul hCmax (mul_le_mul_of_nonneg_right hδ_inv (by positivity))
            (by positivity) (by positivity)
      _ = max (4736 * C₀) 130 * δ⁻¹ ^ 2 * k * L := by ring
      _ ≤ (m : ℝ) := hm_bound
  have hprob1 := hRW μ hbos hm (by linarith) hδ0 hδ1 (by linarith) (by linarith) hm_wrip
  have hprob2 := hbos.prob_heavy_col_norm_le hm (by linarith) (ε := ε / 2) (by linarith) hm_heavy
  exact prob_inter_ge_of_prob_ge (Measure.pi fun _ : Fin m ↦ μ)
    (hbos.measurableSet_isWeightedRestrictedIsometry m (74 * k) δ)
    (hbos.measurableSet_heavy_col_norm_le m k) hprob1 hprob2

/-- Fixed-floor reduced-logarithm form of `bounded_orthonormal_wrip_and_heavy_col` under
$\delta_0 \le \delta < 1$ and $2 \le k / \delta$. -/
theorem bounded_orthonormal_wrip_and_heavy_col_of_floor.{u, v} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {J : Type v} [Fintype J] [Nonempty J] {ψ : J → Ω → ℝ} {w : J → ℝ},
        MeasureTheory.IsBoundedOrthonormalSystem μ ψ w →
        ∀ {m : ℕ} {k δ ε : ℝ},
          1 ≤ m → 1 ≤ k → δ₀ ≤ δ → δ < 1 → 2 ≤ k / δ → 0 < ε → ε < 1 →
          C * δ⁻¹ ^ 2 * k *
            (Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
              Real.log (k / δ) ^ 2 + Real.log (2 / ε)) ≤ (m : ℝ) →
          1 - ε ≤ (Measure.pi fun _ : Fin m ↦ μ).real
            {y : Fin m → Ω |
              (Matrix.normalizedSamplingMatrix m ψ y).IsWeightedRestrictedIsometry
                w (74 * k) δ ∧
              ∀ j : J, 36 * k < (w j) ^ 2 →
                Real.sqrt (∑ i : Fin m, (Matrix.normalizedSamplingMatrix m ψ y i j) ^ 2) ≤
                  (1 / 4) * (w j / Real.sqrt k)} := by
  obtain ⟨C₀, hC₀, hJoint⟩ := bounded_orthonormal_wrip_and_heavy_col.{u, v}
  let M : ℝ := max 1 (Real.log (Real.exp 1 / δ₀))
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨9 * M ^ 2 * C₀, by nlinarith [one_le_pow₀ hM1 (n := 2)], ?_⟩
  intro Ω _ μ _ J _ _ ψ w hbos m k δ ε hm hk hδ_lo hδ1 hdiv hε0 hε1 hm_bound
  have hδ0 : 0 < δ := lt_of_lt_of_le hδ₀ hδ_lo
  refine hJoint μ hbos hm hk hδ0 hδ1 hε0 hε1 (le_trans ?_ hm_bound)
  have hN : 0 ≤ Real.log (Real.exp 1 * (Fintype.card J : ℝ)) :=
    zero_le_one.trans one_le_log_exp_one_mul_card
  have hsq_k := log_exp_one_mul_div_sq_le hdiv
  have hlog_d_le : Real.log (Real.exp 1 / δ) ≤ M :=
    (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (Real.exp_pos 1).le hδ₀ hδ_lo)).trans (le_max_right _ _)
  have hlog_d_nn : 0 ≤ Real.log (Real.exp 1 / δ) := by
    rw [← mul_one_div (Real.exp 1) δ]
    exact zero_le_one.trans (one_le_log_exp_one_mul_div ((one_le_div hδ0).mpr hδ1.le))
  have hsq_d : Real.log (Real.exp 1 / δ) ^ 2 ≤ M ^ 2 := by nlinarith
  have hlogε : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hinner : Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
        Real.log (Real.exp 1 * k / δ) ^ 2 * Real.log (Real.exp 1 / δ) ^ 2 + Real.log (2 / ε) ≤
      (9 * M ^ 2) * (Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
        Real.log (k / δ) ^ 2 + Real.log (2 / ε)) := by
    have h9M : 1 ≤ 9 * M ^ 2 := by nlinarith [one_le_pow₀ hM1 (n := 2)]
    have hprod_le : Real.log (Real.exp 1 * k / δ) ^ 2 * Real.log (Real.exp 1 / δ) ^ 2 ≤
        (9 * M ^ 2) * Real.log (k / δ) ^ 2 := by
      have h1 := mul_le_mul hsq_k hsq_d (sq_nonneg _) (by positivity)
      exact h1.trans_eq (by ring)
    have hmul := mul_le_mul_of_nonneg_left hprod_le hN
    nlinarith
  calc C₀ * δ⁻¹ ^ 2 * k * (Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
          Real.log (Real.exp 1 * k / δ) ^ 2 * Real.log (Real.exp 1 / δ) ^ 2 + Real.log (2 / ε))
    _ ≤ C₀ * δ⁻¹ ^ 2 * k * ((9 * M ^ 2) * (Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
          Real.log (k / δ) ^ 2 + Real.log (2 / ε))) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 9 * M ^ 2 * C₀ * δ⁻¹ ^ 2 * k * (Real.log (Real.exp 1 * (Fintype.card J : ℝ)) *
          Real.log (k / δ) ^ 2 + Real.log (2 / ε)) := by ring

/-! ### 3. Unmarked base case and sample-complexity sharpness under standard Lean axioms -/

/-- Unconditional singleton-dictionary base case under standard Lean axioms: for any probability
space $(\Omega, \mu)$ and singleton index type $J$, the constant unit dictionary $\psi \equiv 1$
with unit weight $w \equiv 1$ forms a bounded orthonormal system and satisfies the weighted
Restricted Isometry Property with product probability $1$ for every $m \ge 1$, $k \in \mathbb{R}$,
and $\delta \ge 0$. -/
theorem prob_wrip_const_one_unique_eq_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {J : Type*} [Unique J] {m : ℕ} (hm : 1 ≤ m) (k : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    MeasureTheory.IsBoundedOrthonormalSystem μ (fun (_ : J) (_ : Ω) ↦ (1 : ℝ)) (fun _ ↦ 1) ∧
      (Measure.pi fun _ : Fin m ↦ μ).real
        {y : Fin m → Ω |
          (Matrix.normalizedSamplingMatrix m (fun (_ : J) (_ : Ω) ↦ (1 : ℝ))
            y).IsWeightedRestrictedIsometry (fun _ ↦ 1) k δ} = 1 := by
  refine ⟨MeasureTheory.isBoundedOrthonormalSystem_iff.mpr ⟨fun _ ↦ measurable_const,
    fun _ ↦ zero_lt_one, fun _ _ ↦ by simp, fun _ ↦ by simp [probReal_univ],
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩, ?_⟩
  have huniv : {y : Fin m → Ω |
      (Matrix.normalizedSamplingMatrix m (fun (_ : J) (_ : Ω) ↦ (1 : ℝ))
        y).IsWeightedRestrictedIsometry (fun _ ↦ 1) k δ} = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    rw [Set.mem_ofPred_eq, Matrix.isWeightedRestrictedIsometry_iff]
    refine ⟨hδ, fun _ _ v _ ↦ ?_⟩
    have hnorm : PaperLib.Matrix.vecL2NormSq
        (Matrix.normalizedSamplingMatrix m (fun (_ : J) (_ : Ω) ↦ (1 : ℝ)) y *ᵥ v) =
        PaperLib.Matrix.vecL2NormSq v := by
      rw [Matrix.vecL2NormSq_normalizedSamplingMatrix_mulVec hm,
        PaperLib.Matrix.vecL2NormSq_def]
      simp only [Fintype.univ_ofSubsingleton, Finset.sum_singleton, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      field_simp [hm_pos.ne']
    rw [hnorm]
    have hv0 := PaperLib.Matrix.vecL2NormSq_nonneg v
    exact ⟨by nlinarith, by nlinarith⟩
  rw [huniv, probReal_univ]

/-- Sample-complexity sharpness under standard Lean axioms: on the two-point uniform Walsh
probability space $(\mathrm{Fin}\, 2, \mu)$ with $|J| = 2$ and budget $k = 2$, if the
sample-complexity lower bound is omitted by taking $m = 1$, then for every distortion $\delta < 1$
the product probability of the weighted Restricted Isometry event is $0$ (hence strictly less than
$1 - \varepsilon$ for every $\varepsilon < 1$). -/
theorem prob_wrip_twoPoint_walsh_one_sample_eq_zero {δ : ℝ} (hδ : δ < 1) :
    let μ : Measure (Fin 2) := (2⁻¹ : ENNReal) • (Measure.dirac 0 + Measure.dirac 1)
    let ψ : Fin 2 → Fin 2 → ℝ := fun j x ↦ if j = 0 then 1 else if x = 0 then 1 else -1
    IsProbabilityMeasure μ ∧
      MeasureTheory.IsBoundedOrthonormalSystem μ ψ (fun _ ↦ 1) ∧
      (Measure.pi fun _ : Fin 1 ↦ μ).real
        {y : Fin 1 → Fin 2 |
          (Matrix.normalizedSamplingMatrix 1 ψ y).IsWeightedRestrictedIsometry
            (fun _ ↦ 1) 2 δ} = 0 := by
  intro μ ψ
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, smul_eq_mul]
    norm_num [ENNReal.inv_mul_cancel]⟩
  obtain ⟨hbos, _, hno⟩ := MeasureTheory.isBoundedOrthonormalSystem_twoPoint_walsh
  refine ⟨hprob, hbos, ?_⟩
  have hempty : {y : Fin 1 → Fin 2 |
      (Matrix.normalizedSamplingMatrix 1 ψ y).IsWeightedRestrictedIsometry
        (fun _ ↦ 1) 2 δ} = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy ↦ hno y δ hδ hy
  rw [hempty, measureReal_empty]

end ProbabilityTheory
