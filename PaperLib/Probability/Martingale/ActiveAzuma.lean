module

public import PaperLib.Probability.Martingale.MaximalAzuma

import PaperLib.Probability.Martingale.Transform.Isometry

/-!
# Active-Indicator Azuma–Hoeffding Inequalities

This module develops Azuma–Hoeffding concentration inequalities for adapted real-valued
martingale-difference sequences `(D k)` controlled by predictable `[0, 1]`-valued active-indicator
weights `(Z k)` with respect to an interleaved filtration pair `(ℱ, 𝒢)` satisfying
`ℱ k ≤ 𝒢 k ≤ ℱ (k + 1)`:

1. **Active-indicator exponential moment bound**
   (`MeasureTheory.integral_exp_mul_sub_activeSum_le`): if each `D k` is `ℱ (k + 1)`-measurable,
   centered given `𝒢 k`, and a.s. supported in a `𝒢 k`-measurable interval `[a k, b k]` of width
   at most `Z k ∈ [0, 1]`, then `∫ ω, Real.exp (lam * ∑ k < n, D k ω - (lam ^ 2 / 8) *
   ∑ k < n, Z k ω) ∂P ≤ 1` for every `lam : ℝ`.
2. **Active-sum concentration tail bounds**
   (`MeasureTheory.measureReal_activeSum_eq_and_le_neg_le_exp`,
   `MeasureTheory.measureReal_activeSum_eq_and_ge_le_exp`): Chernoff bounds on the joint event
   `{ω | ∑ k < n, Z k ω = s ∧ ∑ k < n, D k ω ≤ -ε}` (and its upper-tail counterpart) of the exact
   form `Real.exp (-2 * ε ^ 2 / s)` for `0 < s` and `0 ≤ ε`.
3. **UCB-style active-sum union bounds**
   (`MeasureTheory.measureReal_exists_activeSum_ucb_lower_le`,
   `MeasureTheory.measureReal_exists_activeSum_ucb_upper_le`, together with `{0, 1}`-indicator
   sum forms `MeasureTheory.measureReal_activeSum_pos_ucb_lower_le` and
   `MeasureTheory.measureReal_activeSum_pos_ucb_upper_le`): polynomial `n / u ^ 4` and `t / n ^ 4`
   confidence-bound exceedance probabilities summed over active count strata `s ∈ Finset.Icc 1 t`.
4. **Non-vacuity and sharpness witnesses on `Bool`**
   (`MeasureTheory.exists_nontrivial_activeAzuma_witness`,
   `MeasureTheory.exists_uncentered_violating_activeAzuma`): a positive witness with non-constant
   `{0, 1}` active weights and strictly positive tail mass, and a counterexample showing failure
   when conditional centering `P[D k | 𝒢 k] =ᵐ[P] 0` is omitted.

## Main declarations

* `MeasureTheory.integral_exp_mul_sub_activeSum_le`
* `MeasureTheory.measureReal_activeSum_eq_and_le_neg_le_exp`,
  `MeasureTheory.measureReal_activeSum_eq_and_ge_le_exp`
* `MeasureTheory.measureReal_exists_activeSum_ucb_lower_le`,
  `MeasureTheory.measureReal_exists_activeSum_ucb_upper_le`,
  `MeasureTheory.measureReal_activeSum_pos_ucb_lower_le`,
  `MeasureTheory.measureReal_activeSum_pos_ucb_upper_le`
* `MeasureTheory.exists_nontrivial_activeAzuma_witness`,
  `MeasureTheory.exists_uncentered_violating_activeAzuma`

## References

* Ricardo Quinteiro, Francisco S. Melo, Pedro A. Santos, *Limited depth bandit-based strategy
  for Monte Carlo planning in continuous action spaces*, arXiv:2106.15594 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MeasureTheory

section ActiveAzuma

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private def activeExp (Z D : ℕ → Ω → ℝ) (lam : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  Real.exp (lam * (∑ k ∈ Finset.range m, D k ω) -
    (lam ^ 2 / 8) * (∑ k ∈ Finset.range m, Z k ω))

section Helpers

variable [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
  (hFG : ∀ k, ℱ k ≤ 𝒢 k) (hGF : ∀ k, 𝒢 k ≤ ℱ (k + 1)) {n : ℕ} {Z a b D : ℕ → Ω → ℝ}
  (hZ_meas : ∀ k < n, StronglyMeasurable[𝒢 k] (Z k))
  (hZ_Icc : ∀ k < n, ∀ᵐ ω ∂P, Z k ω ∈ Set.Icc 0 1)
  (ha : ∀ k < n, StronglyMeasurable[𝒢 k] (a k)) (hb : ∀ k < n, StronglyMeasurable[𝒢 k] (b k))
  (hD_meas : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (D k))
  (hD_int : ∀ k < n, Integrable (D k) P) (hD_mean : ∀ k < n, P[D k | 𝒢 k] =ᵐ[P] 0)
  (hD_Icc : ∀ k < n, ∀ᵐ ω ∂P, D k ω ∈ Set.Icc (a k ω) (b k ω))
  (hwidth : ∀ k < n, ∀ᵐ ω ∂P, b k ω - a k ω ≤ Z k ω)

include hFG hGF hZ_meas hD_meas in
private lemma activeExp_sm (lam : ℝ) {m : ℕ} (hm : m ≤ n) :
    StronglyMeasurable[𝒢 m] (activeExp Z D lam m) := by
  have hmD : StronglyMeasurable[𝒢 m] (fun ω ↦ ∑ k ∈ Finset.range m, D k ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
      (hD_meas k ((Finset.mem_range.mp hk).trans_le hm)).mono
        ((ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans (hFG m))
  have hmZ : StronglyMeasurable[𝒢 m] (fun ω ↦ ∑ k ∈ Finset.range m, Z k ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
      (hZ_meas k ((Finset.mem_range.mp hk).trans_le hm)).mono
        (((hGF k).trans (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))).trans (hFG m))
  exact Real.continuous_exp.comp_stronglyMeasurable
    ((hmD.const_mul lam).sub (hmZ.const_mul (lam ^ 2 / 8)))

include hGF hZ_Icc ha hb hD_int hD_mean hD_Icc hwidth in
private lemma ae_abs_le_one_and_nonneg {k : ℕ} (hk : k < n) :
    ∀ᵐ ω ∂P, |D k ω| ≤ 1 ∧ 0 ≤ Z k ω := by
  have habs := (ProbabilityTheory.ae_abs_le_of_mem_Icc_condExp_eq_zero
    ((hGF k).trans (ℱ.le (k + 1))) (ha k hk) (hb k hk) (hD_int k hk) (hD_Icc k hk)
    (hwidth k hk) (hD_mean k hk)).2.2
  filter_upwards [habs, hZ_Icc k hk] with ω hDω hZω
  exact ⟨hDω.trans hZω.2, hZω.1⟩

include hFG hGF hZ_meas hZ_Icc ha hb hD_meas hD_int hD_mean hD_Icc hwidth in
private lemma integrable_activeExp (lam : ℝ) {m : ℕ} (hm : m ≤ n) :
    Integrable (activeExp Z D lam m) P := by
  have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range m, |D k ω| ≤ 1 ∧ 0 ≤ Z k ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ ae_abs_le_one_and_nonneg
      hGF hZ_Icc ha hb hD_int hD_mean hD_Icc hwidth ((Finset.mem_range.mp hk).trans_le hm)
  refine Integrable.of_bound ((activeExp_sm hFG hGF hZ_meas hD_meas lam hm).mono
    ((hGF m).trans (ℱ.le (m + 1)))).aestronglyMeasurable (Real.exp (m * |lam|)) ?_
  filter_upwards [hall] with ω hω
  rw [activeExp, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hsumD : lam * (∑ k ∈ Finset.range m, D k ω) ≤ m * |lam| := calc
    lam * (∑ k ∈ Finset.range m, D k ω)
        ≤ |lam| * |∑ k ∈ Finset.range m, D k ω| := (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ |lam| * ∑ k ∈ Finset.range m, |D k ω| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg lam)
    _ ≤ |lam| * ∑ _ ∈ Finset.range m, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ (hω k hk).1) (abs_nonneg lam)
    _ = m * |lam| := by simp [mul_comm]
  have hsumZ : 0 ≤ (lam ^ 2 / 8) * (∑ k ∈ Finset.range m, Z k ω) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ (hω k hk).2)
  linarith

include hFG hGF hZ_meas hZ_Icc ha hb hD_meas hD_int hD_mean hD_Icc hwidth in
private lemma integral_activeExp_le_one (lam : ℝ) :
    ∀ m ≤ n, ∫ ω, activeExp Z D lam m ω ∂P ≤ 1 := by
  intro m hm
  induction m with
  | zero =>
    have h0 : activeExp Z D lam 0 = fun _ ↦ (1 : ℝ) := by ext ω; simp [activeExp]
    rw [h0, integral_const, probReal_univ, smul_eq_mul, mul_one]
  | succ k ih =>
    have hk : k < n := hm
    have hGm : 𝒢 k ≤ mΩ := (hGF k).trans (ℱ.le (k + 1))
    let W : Ω → ℝ := fun ω ↦ activeExp Z D lam k ω * Real.exp (-(lam ^ 2 / 8) * Z k ω)
    let G : Ω → ℝ := fun ω ↦ Real.exp (lam * D k ω)
    have hfact : activeExp Z D lam (k + 1) = W * G := by
      ext ω; simp only [activeExp, W, G, Pi.mul_apply, Finset.sum_range_succ]
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hW_sm : StronglyMeasurable[𝒢 k] W :=
      (activeExp_sm hFG hGF hZ_meas hD_meas lam hk.le).mul
        (Real.continuous_exp.comp_stronglyMeasurable ((hZ_meas k hk).const_mul _))
    have hG_int : Integrable G P := by
      refine Integrable.of_bound (Real.continuous_exp.comp_stronglyMeasurable
        (((hD_meas k hk).mono (ℱ.le (k + 1))).const_mul lam)).aestronglyMeasurable
        (Real.exp |lam|) ?_
      filter_upwards [ae_abs_le_one_and_nonneg hGF hZ_Icc ha hb hD_int hD_mean hD_Icc hwidth hk]
        with ω ⟨hD1, _⟩
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact (le_abs_self _).trans_eq (abs_mul _ _) |>.trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hD1 (abs_nonneg lam))
    have hpull : P[activeExp Z D lam (k + 1) | 𝒢 k] =ᵐ[P] W * P[G | 𝒢 k] :=
      hfact ▸ condExp_mul_of_stronglyMeasurable_left hW_sm (hfact ▸ integrable_activeExp hFG hGF
        hZ_meas hZ_Icc ha hb hD_meas hD_int hD_mean hD_Icc hwidth lam hm) hG_int
    have hce := ProbabilityTheory.condExp_exp_mul_le_of_mem_Icc_measurable hGm
      (ha k hk) (hb k hk) (hD_int k hk) (hD_Icc k hk) (hwidth k hk) (hD_mean k hk) lam hG_int
    have hstep_ae : P[activeExp Z D lam (k + 1) | 𝒢 k] ≤ᵐ[P] activeExp Z D lam k := by
      filter_upwards [hpull, hce, hZ_Icc k hk] with ω hp hce_ω hZω
      rw [hp, Pi.mul_apply]
      have hW_nn : 0 ≤ W ω := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hsq_le : Z k ω ^ 2 * lam ^ 2 / 8 ≤ Z k ω * lam ^ 2 / 8 := by
        have hz2 : Z k ω ^ 2 ≤ Z k ω := by nlinarith [hZω.1, hZω.2]
        have hlam2 : 0 ≤ lam ^ 2 / 8 := by positivity
        nlinarith
      calc W ω * P[G | 𝒢 k] ω
          ≤ W ω * Real.exp (Z k ω ^ 2 * lam ^ 2 / 8) := mul_le_mul_of_nonneg_left hce_ω hW_nn
        _ ≤ W ω * Real.exp (Z k ω * lam ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq_le) hW_nn
        _ = activeExp Z D lam k ω := by
            simp only [W, mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
    have hint_mono := integral_mono_ae integrable_condExp (integrable_activeExp hFG hGF hZ_meas
      hZ_Icc ha hb hD_meas hD_int hD_mean hD_Icc hwidth lam hk.le) hstep_ae
    rw [integral_condExp hGm] at hint_mono
    exact hint_mono.trans (ih hk.le)

include hFG hGF hZ_meas hZ_Icc ha hb hD_meas hD_int hD_mean hD_Icc hwidth in
private lemma measureReal_le_exp_neg_of_active (lam t : ℝ) {A : Set Ω}
    (hA : ∀ ω ∈ A, t ≤ lam * (∑ k ∈ Finset.range n, D k ω) -
      (lam ^ 2 / 8) * (∑ k ∈ Finset.range n, Z k ω)) : P.real A ≤ Real.exp (-t) := by
  let E : Ω → ℝ := activeExp Z D lam n
  let B : Set Ω := {ω | Real.exp t ≤ E ω}
  have hE_int := integrable_activeExp hFG hGF hZ_meas hZ_Icc ha hb hD_meas hD_int hD_mean
    hD_Icc hwidth lam le_rfl
  have hE_sm : StronglyMeasurable E :=
    (activeExp_sm hFG hGF hZ_meas hD_meas lam le_rfl).mono ((hGF n).trans (ℱ.le (n + 1)))
  have hmarkov : Real.exp t * P.real B ≤ ∫ ω, E ω ∂P := calc
    Real.exp t * P.real B = ∫ _ in B, Real.exp t ∂P := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in B, E ω ∂P := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P B))
        hE_int.integrableOn (measurableSet_le measurable_const hE_sm.measurable) fun _ hω ↦ hω
    _ ≤ ∫ ω, E ω ∂P := setIntegral_le_integral hE_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hB_le : P.real B ≤ Real.exp (-t) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos t), mul_comm]
    exact hmarkov.trans (integral_activeExp_le_one hFG hGF hZ_meas hZ_Icc ha hb hD_meas hD_int
      hD_mean hD_Icc hwidth lam n le_rfl)
  exact (measureReal_mono fun ω hω ↦ Real.exp_le_exp.mpr (hA ω hω)).trans hB_le

end Helpers

/-- **Active-indicator exponential moment bound**: for an interleaved filtration pair
`ℱ k ≤ 𝒢 k ≤ ℱ (k + 1)` on a probability space, if each `ℱ (k + 1)`-measurable increment `D k`
is integrable with `P[D k | 𝒢 k] =ᵐ[P] 0` and lies a.s. in a `𝒢 k`-measurable interval
`[a k, b k]` of width `b k - a k ≤ Z k` where `Z k` is `𝒢 k`-measurable and `[0, 1]`-valued a.s.,
then `∫ ω, Real.exp (lam * ∑ k < n, D k ω - (lam ^ 2 / 8) * ∑ k < n, Z k ω) ∂P ≤ 1`
for every `lam : ℝ`. -/
theorem integral_exp_mul_sub_activeSum_le [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {𝒢 : ℕ → MeasurableSpace Ω} (hFG : ∀ k, ℱ k ≤ 𝒢 k) (hGF : ∀ k, 𝒢 k ≤ ℱ (k + 1))
    {n : ℕ} {Z a b D : ℕ → Ω → ℝ} (hZ_meas : ∀ k < n, StronglyMeasurable[𝒢 k] (Z k))
    (hZ_Icc : ∀ k < n, ∀ᵐ ω ∂P, Z k ω ∈ Set.Icc 0 1)
    (ha : ∀ k < n, StronglyMeasurable[𝒢 k] (a k)) (hb : ∀ k < n, StronglyMeasurable[𝒢 k] (b k))
    (hD_meas : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k < n, Integrable (D k) P) (hD_mean : ∀ k < n, P[D k | 𝒢 k] =ᵐ[P] 0)
    (hD_Icc : ∀ k < n, ∀ᵐ ω ∂P, D k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < n, ∀ᵐ ω ∂P, b k ω - a k ω ≤ Z k ω) (lam : ℝ) :
    ∫ ω, Real.exp (lam * (∑ k ∈ Finset.range n, D k ω) -
      (lam ^ 2 / 8) * (∑ k ∈ Finset.range n, Z k ω)) ∂P ≤ 1 :=
  integral_activeExp_le_one hFG hGF hZ_meas hZ_Icc ha hb hD_meas hD_int hD_mean hD_Icc hwidth lam n
    le_rfl

/-- **Active-sum Azuma–Hoeffding lower-tail inequality**: under the hypotheses of
`MeasureTheory.integral_exp_mul_sub_activeSum_le`, for every `0 < s` and `0 ≤ ε`,
`P.real {ω | ∑ k ∈ Finset.range n, Z k ω = s ∧ ∑ k ∈ Finset.range n, D k ω ≤ -ε} ≤
Real.exp (-2 * ε ^ 2 / s)`. -/
theorem measureReal_activeSum_eq_and_le_neg_le_exp [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {𝒢 : ℕ → MeasurableSpace Ω} (hFG : ∀ k, ℱ k ≤ 𝒢 k) (hGF : ∀ k, 𝒢 k ≤ ℱ (k + 1))
    {n : ℕ} {Z a b D : ℕ → Ω → ℝ} (hZ_meas : ∀ k < n, StronglyMeasurable[𝒢 k] (Z k))
    (hZ_Icc : ∀ k < n, ∀ᵐ ω ∂P, Z k ω ∈ Set.Icc 0 1)
    (ha : ∀ k < n, StronglyMeasurable[𝒢 k] (a k)) (hb : ∀ k < n, StronglyMeasurable[𝒢 k] (b k))
    (hD_meas : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k < n, Integrable (D k) P) (hD_mean : ∀ k < n, P[D k | 𝒢 k] =ᵐ[P] 0)
    (hD_Icc : ∀ k < n, ∀ᵐ ω ∂P, D k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < n, ∀ᵐ ω ∂P, b k ω - a k ω ≤ Z k ω) {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) :
    P.real {ω | ∑ k ∈ Finset.range n, Z k ω = s ∧
      ∑ k ∈ Finset.range n, D k ω ≤ -ε} ≤ Real.exp (-2 * ε ^ 2 / s) := by
  have hle := measureReal_le_exp_neg_of_active hFG hGF hZ_meas hZ_Icc ha hb hD_meas hD_int hD_mean
    hD_Icc hwidth (-(4 * ε / s)) (2 * ε ^ 2 / s)
    (A := {ω | ∑ k ∈ Finset.range n, Z k ω = s ∧ ∑ k ∈ Finset.range n, D k ω ≤ -ε}) ?_
  · simpa only [neg_div, neg_mul] using hle
  · rintro ω ⟨hZs, hDle⟩
    rw [hZs]
    have h1 : (4 * ε / s) * ε ≤ -(4 * ε / s) * ∑ k ∈ Finset.range n, D k ω := by
      have hle' := mul_le_mul_of_nonneg_left (show ε ≤ -∑ k ∈ Finset.range n, D k ω by linarith)
        (show 0 ≤ 4 * ε / s by positivity)
      linarith
    have h2 : 2 * ε ^ 2 / s = (4 * ε / s) * ε - ((-(4 * ε / s)) ^ 2 / 8) * s := by
      field_simp [hs.ne']; ring
    linarith

/-- **Active-sum Azuma–Hoeffding upper-tail inequality**: under the hypotheses of
`MeasureTheory.integral_exp_mul_sub_activeSum_le`, for every `0 < s` and `0 ≤ ε`,
`P.real {ω | ∑ k ∈ Finset.range n, Z k ω = s ∧ ε ≤ ∑ k ∈ Finset.range n, D k ω} ≤
Real.exp (-2 * ε ^ 2 / s)`. -/
theorem measureReal_activeSum_eq_and_ge_le_exp [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {𝒢 : ℕ → MeasurableSpace Ω} (hFG : ∀ k, ℱ k ≤ 𝒢 k) (hGF : ∀ k, 𝒢 k ≤ ℱ (k + 1))
    {n : ℕ} {Z a b D : ℕ → Ω → ℝ} (hZ_meas : ∀ k < n, StronglyMeasurable[𝒢 k] (Z k))
    (hZ_Icc : ∀ k < n, ∀ᵐ ω ∂P, Z k ω ∈ Set.Icc 0 1)
    (ha : ∀ k < n, StronglyMeasurable[𝒢 k] (a k)) (hb : ∀ k < n, StronglyMeasurable[𝒢 k] (b k))
    (hD_meas : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k < n, Integrable (D k) P) (hD_mean : ∀ k < n, P[D k | 𝒢 k] =ᵐ[P] 0)
    (hD_Icc : ∀ k < n, ∀ᵐ ω ∂P, D k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < n, ∀ᵐ ω ∂P, b k ω - a k ω ≤ Z k ω) {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) :
    P.real {ω | ∑ k ∈ Finset.range n, Z k ω = s ∧
      ε ≤ ∑ k ∈ Finset.range n, D k ω} ≤ Real.exp (-2 * ε ^ 2 / s) := by
  have hle := measureReal_le_exp_neg_of_active hFG hGF hZ_meas hZ_Icc ha hb hD_meas hD_int hD_mean
    hD_Icc hwidth (4 * ε / s) (2 * ε ^ 2 / s)
    (A := {ω | ∑ k ∈ Finset.range n, Z k ω = s ∧ ε ≤ ∑ k ∈ Finset.range n, D k ω}) ?_
  · simpa only [neg_div, neg_mul] using hle
  · rintro ω ⟨hZs, hDge⟩
    rw [hZs]
    have h1 : (4 * ε / s) * ε ≤ (4 * ε / s) * ∑ k ∈ Finset.range n, D k ω :=
      mul_le_mul_of_nonneg_left hDge (div_nonneg (by positivity) hs.le)
    have h2 : 2 * ε ^ 2 / s = (4 * ε / s) * ε - ((4 * ε / s) ^ 2 / 8) * s := by
      field_simp [hs.ne']; ring
    linarith

private lemma measureReal_exists_mem_finset_le_sum {α : Type*} (S : Finset α)
    (A : α → Ω → Prop) : P.real {ω | ∃ s ∈ S, A s ω} ≤ ∑ s ∈ S, P.real {ω | A s ω} := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have heq : {ω | ∃ x ∈ insert a s, A x ω} = {ω | A a ω} ∪ {ω | ∃ x ∈ s, A x ω} := by
      ext ω; simp [Finset.mem_insert, or_and_right, exists_or]
    rw [heq, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private lemma exp_neg_four_mul_log {x : ℝ} (hx : 0 < x) :
    Real.exp (-(4 * Real.log x)) = 1 / x ^ 4 := by
  rw [Real.exp_neg, ← one_div, show (4 : ℝ) * Real.log x = ((4 : ℕ) : ℝ) * Real.log x by norm_num,
    Real.exp_natCast_mul, Real.exp_log hx]

/-- **UCB lower-confidence active-sum union bound**: under the hypotheses of
`MeasureTheory.integral_exp_mul_sub_activeSum_le`, for every `u : ℝ` with `1 ≤ u`,
`P.real {ω | ∃ s ∈ Finset.Icc 1 n, (∑ k ∈ Finset.range n, Z k ω = (s : ℝ)) ∧
∑ k ∈ Finset.range n, D k ω ≤ -Real.sqrt (2 * (s : ℝ) * Real.log u)} ≤ (n : ℝ) / u ^ 4`. -/
theorem measureReal_exists_activeSum_ucb_lower_le [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {𝒢 : ℕ → MeasurableSpace Ω} (hFG : ∀ k, ℱ k ≤ 𝒢 k) (hGF : ∀ k, 𝒢 k ≤ ℱ (k + 1))
    {n : ℕ} {Z a b D : ℕ → Ω → ℝ} (hZ_meas : ∀ k < n, StronglyMeasurable[𝒢 k] (Z k))
    (hZ_Icc : ∀ k < n, ∀ᵐ ω ∂P, Z k ω ∈ Set.Icc 0 1)
    (ha : ∀ k < n, StronglyMeasurable[𝒢 k] (a k)) (hb : ∀ k < n, StronglyMeasurable[𝒢 k] (b k))
    (hD_meas : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k < n, Integrable (D k) P) (hD_mean : ∀ k < n, P[D k | 𝒢 k] =ᵐ[P] 0)
    (hD_Icc : ∀ k < n, ∀ᵐ ω ∂P, D k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < n, ∀ᵐ ω ∂P, b k ω - a k ω ≤ Z k ω) {u : ℝ} (hu : 1 ≤ u) :
    P.real {ω | ∃ s ∈ Finset.Icc 1 n, (∑ k ∈ Finset.range n, Z k ω = (s : ℝ)) ∧
      ∑ k ∈ Finset.range n, D k ω ≤ -Real.sqrt (2 * (s : ℝ) * Real.log u)} ≤
      (n : ℝ) / u ^ 4 := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu
  have hsum := measureReal_exists_mem_finset_le_sum (P := P) (Finset.Icc 1 n) fun s ω ↦
    (∑ k ∈ Finset.range n, Z k ω = (s : ℝ)) ∧
      ∑ k ∈ Finset.range n, D k ω ≤ -Real.sqrt (2 * (s : ℝ) * Real.log u)
  refine hsum.trans ((Finset.sum_le_sum (g := fun _ ↦ 1 / u ^ 4) fun s hs ↦ ?_).trans_eq
    (by simp [div_eq_mul_inv]))
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have htail := measureReal_activeSum_eq_and_le_neg_le_exp hFG hGF hZ_meas hZ_Icc ha hb
    hD_meas hD_int hD_mean hD_Icc hwidth hs_pos (Real.sqrt_nonneg (2 * (s : ℝ) * Real.log u))
  refine htail.trans_eq ?_
  rw [Real.sq_sqrt (by positivity),
    show -2 * (2 * (s : ℝ) * Real.log u) / (s : ℝ) = -(4 * Real.log u) by
      field_simp [hs_pos.ne']; ring, exp_neg_four_mul_log hu_pos]

/-- **UCB upper-confidence active-sum union bound**: under the hypotheses of
`MeasureTheory.integral_exp_mul_sub_activeSum_le` on horizon `1 ≤ t ≤ n`, for every `0 < Δ` and
`z : ℝ` with `8 * Real.log (n : ℝ) / Δ ^ 2 ≤ z`,
`P.real {ω | ∃ s ∈ Finset.Icc 1 t, z ≤ (s : ℝ) ∧ (∑ k ∈ Finset.range t, Z k ω = (s : ℝ)) ∧
(s : ℝ) * Δ - Real.sqrt (2 * (s : ℝ) * Real.log (t : ℝ)) < ∑ k ∈ Finset.range t, D k ω} ≤
(t : ℝ) / (n : ℝ) ^ 4`. -/
theorem measureReal_exists_activeSum_ucb_upper_le [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {𝒢 : ℕ → MeasurableSpace Ω} (hFG : ∀ k, ℱ k ≤ 𝒢 k) (hGF : ∀ k, 𝒢 k ≤ ℱ (k + 1))
    {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) {Z a b D : ℕ → Ω → ℝ}
    (hZ_meas : ∀ k < t, StronglyMeasurable[𝒢 k] (Z k))
    (hZ_Icc : ∀ k < t, ∀ᵐ ω ∂P, Z k ω ∈ Set.Icc 0 1)
    (ha : ∀ k < t, StronglyMeasurable[𝒢 k] (a k)) (hb : ∀ k < t, StronglyMeasurable[𝒢 k] (b k))
    (hD_meas : ∀ k < t, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k < t, Integrable (D k) P) (hD_mean : ∀ k < t, P[D k | 𝒢 k] =ᵐ[P] 0)
    (hD_Icc : ∀ k < t, ∀ᵐ ω ∂P, D k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < t, ∀ᵐ ω ∂P, b k ω - a k ω ≤ Z k ω)
    {Δ z : ℝ} (hΔ : 0 < Δ) (hz : 8 * Real.log (n : ℝ) / Δ ^ 2 ≤ z) :
    P.real {ω | ∃ s ∈ Finset.Icc 1 t, z ≤ (s : ℝ) ∧ (∑ k ∈ Finset.range t, Z k ω = (s : ℝ)) ∧
      (s : ℝ) * Δ - Real.sqrt (2 * (s : ℝ) * Real.log (t : ℝ)) <
        ∑ k ∈ Finset.range t, D k ω} ≤ (t : ℝ) / (n : ℝ) ^ 4 := by
  rcases le_or_gt n 1 with hn1 | hn2
  · have ht1 : t = 1 := by omega
    have hn1' : n = 1 := by omega
    rw [ht1, hn1']; exact (measureReal_le_one).trans_eq (by norm_num)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hsum := measureReal_exists_mem_finset_le_sum (P := P) (Finset.Icc 1 t) fun s ω ↦
      z ≤ (s : ℝ) ∧ (∑ k ∈ Finset.range t, Z k ω = (s : ℝ)) ∧
        (s : ℝ) * Δ - Real.sqrt (2 * (s : ℝ) * Real.log (t : ℝ)) < ∑ k ∈ Finset.range t, D k ω
    refine hsum.trans ((Finset.sum_le_sum (g := fun _ ↦ 1 / (n : ℝ) ^ 4) fun s hs ↦ ?_).trans_eq
      (by simp [div_eq_mul_inv]))
    by_cases hzs : z ≤ (s : ℝ)
    · have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      have hlog_tn := Real.log_le_log ht_pos (Nat.cast_le.mpr htn)
      have h8log : 8 * Real.log (n : ℝ) ≤ (s : ℝ) * Δ ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hΔ)).mp (hz.trans hzs)
      have hsqrt_le : Real.sqrt (2 * (s : ℝ) * Real.log (t : ℝ)) ≤ (s : ℝ) * Δ / 2 :=
        (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hlog_tn (by positivity)).trans
          (by nlinarith))).trans_eq (Real.sqrt_sq (by positivity))
      have hsub : {ω | z ≤ (s : ℝ) ∧ (∑ k ∈ Finset.range t, Z k ω = (s : ℝ)) ∧
          (s : ℝ) * Δ - Real.sqrt (2 * (s : ℝ) * Real.log (t : ℝ)) <
            ∑ k ∈ Finset.range t, D k ω} ⊆
          {ω | ∑ k ∈ Finset.range t, Z k ω = (s : ℝ) ∧
            (s : ℝ) * Δ / 2 ≤ ∑ k ∈ Finset.range t, D k ω} :=
        fun _ ⟨_, hZs, hgt⟩ ↦ ⟨hZs, by linarith⟩
      have htail := (measureReal_mono hsub).trans (measureReal_activeSum_eq_and_ge_le_exp hFG
        hGF hZ_meas hZ_Icc ha hb hD_meas hD_int hD_mean hD_Icc hwidth hs_pos
        (by positivity : 0 ≤ (s : ℝ) * Δ / 2))
      have heq : -2 * ((s : ℝ) * Δ / 2) ^ 2 / (s : ℝ) = -((s : ℝ) * Δ ^ 2 / 2) := by
        field_simp [hs_pos.ne']
      exact htail.trans ((Real.exp_le_exp.mpr (by rw [heq]; linarith)).trans_eq
        (exp_neg_four_mul_log hn_pos))
    · rw [show {ω | z ≤ (s : ℝ) ∧ (∑ k ∈ Finset.range t, Z k ω = (s : ℝ)) ∧
          (s : ℝ) * Δ - Real.sqrt (2 * (s : ℝ) * Real.log (t : ℝ)) <
            ∑ k ∈ Finset.range t, D k ω} = ∅ by ext ω; simp [hzs], measureReal_empty]
      positivity

private lemma sum_range_mem_Icc_of_zero_or_one {n : ℕ} {Z : ℕ → Ω → ℝ}
    (hZ_bool : ∀ k < n, ∀ ω, Z k ω = 0 ∨ Z k ω = 1) {ω : Ω}
    (hpos : 0 < ∑ k ∈ Finset.range n, Z k ω) :
    ∃ s ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range n, Z k ω = (s : ℝ) := by
  have hnat : ∀ m ≤ n, ∃ s ≤ m, ∑ k ∈ Finset.range m, Z k ω = (s : ℝ) := by
    intro m hm
    induction m with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨s, hsk, hs_eq⟩ := ih (Nat.le_of_succ_le hm)
      rw [Finset.sum_range_succ, hs_eq]
      rcases hZ_bool k hm ω with h0 | h1
      · exact ⟨s, Nat.le_succ_of_le hsk, by simp [h0]⟩
      · exact ⟨s + 1, Nat.succ_le_succ hsk, by push_cast; simp [h1]⟩
  obtain ⟨s, hsn, hs_eq⟩ := hnat n le_rfl
  have hs_pos : 1 ≤ s := by
    by_contra hs0; have hs0' : s = 0 := by omega
    rw [hs_eq, hs0', Nat.cast_zero] at hpos; exact lt_irrefl 0 hpos
  exact ⟨s, Finset.mem_Icc.mpr ⟨hs_pos, hsn⟩, hs_eq⟩

private lemma ae_mem_Icc_of_zero_or_one {n : ℕ} {Z : ℕ → Ω → ℝ}
    (hZ_bool : ∀ k < n, ∀ ω, Z k ω = 0 ∨ Z k ω = 1) :
    ∀ k < n, ∀ᵐ ω ∂P, Z k ω ∈ Set.Icc 0 1 := fun k hk ↦
  ae_of_all _ fun ω ↦ by rcases hZ_bool k hk ω with h | h <;> simp [h]

/-- **UCB lower-confidence active-sum bound for `{0, 1}`-valued indicators**: under the hypotheses
of `MeasureTheory.integral_exp_mul_sub_activeSum_le` with `Z k ω ∈ {0, 1}`, for every `1 ≤ u`,
`P.real {ω | 0 < ∑ k ∈ Finset.range n, Z k ω ∧ ∑ k ∈ Finset.range n, D k ω ≤
-Real.sqrt (2 * (∑ k ∈ Finset.range n, Z k ω) * Real.log u)} ≤ (n : ℝ) / u ^ 4`. -/
theorem measureReal_activeSum_pos_ucb_lower_le [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {𝒢 : ℕ → MeasurableSpace Ω} (hFG : ∀ k, ℱ k ≤ 𝒢 k) (hGF : ∀ k, 𝒢 k ≤ ℱ (k + 1))
    {n : ℕ} {Z a b D : ℕ → Ω → ℝ} (hZ_meas : ∀ k < n, StronglyMeasurable[𝒢 k] (Z k))
    (hZ_bool : ∀ k < n, ∀ ω, Z k ω = 0 ∨ Z k ω = 1)
    (ha : ∀ k < n, StronglyMeasurable[𝒢 k] (a k)) (hb : ∀ k < n, StronglyMeasurable[𝒢 k] (b k))
    (hD_meas : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k < n, Integrable (D k) P) (hD_mean : ∀ k < n, P[D k | 𝒢 k] =ᵐ[P] 0)
    (hD_Icc : ∀ k < n, ∀ᵐ ω ∂P, D k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < n, ∀ᵐ ω ∂P, b k ω - a k ω ≤ Z k ω) {u : ℝ} (hu : 1 ≤ u) :
    P.real {ω | 0 < ∑ k ∈ Finset.range n, Z k ω ∧
      ∑ k ∈ Finset.range n, D k ω ≤
        -Real.sqrt (2 * (∑ k ∈ Finset.range n, Z k ω) * Real.log u)} ≤ (n : ℝ) / u ^ 4 := by
  refine (measureReal_mono ?_).trans (measureReal_exists_activeSum_ucb_lower_le hFG hGF hZ_meas
    (ae_mem_Icc_of_zero_or_one hZ_bool) ha hb hD_meas hD_int hD_mean hD_Icc hwidth hu)
  rintro ω ⟨hpos, hle⟩
  obtain ⟨s, hs, hs_eq⟩ := sum_range_mem_Icc_of_zero_or_one hZ_bool hpos
  exact ⟨s, hs, hs_eq, hs_eq ▸ hle⟩

/-- **UCB upper-confidence active-sum bound for `{0, 1}`-valued indicators**: under the hypotheses
of `MeasureTheory.integral_exp_mul_sub_activeSum_le` on horizon `1 ≤ t ≤ n` with `Z k ω ∈ {0, 1}`,
for every `0 < Δ` and `8 * Real.log (n : ℝ) / Δ ^ 2 ≤ z`,
`P.real {ω | z ≤ ∑ k ∈ Finset.range t, Z k ω ∧ 0 < ∑ k ∈ Finset.range t, Z k ω ∧
(∑ k ∈ Finset.range t, Z k ω) * Δ - Real.sqrt (2 * (∑ k ∈ Finset.range t, Z k ω) *
Real.log (t : ℝ)) < ∑ k ∈ Finset.range t, D k ω} ≤ (t : ℝ) / (n : ℝ) ^ 4`. -/
theorem measureReal_activeSum_pos_ucb_upper_le [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {𝒢 : ℕ → MeasurableSpace Ω} (hFG : ∀ k, ℱ k ≤ 𝒢 k) (hGF : ∀ k, 𝒢 k ≤ ℱ (k + 1))
    {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) {Z a b D : ℕ → Ω → ℝ}
    (hZ_meas : ∀ k < t, StronglyMeasurable[𝒢 k] (Z k))
    (hZ_bool : ∀ k < t, ∀ ω, Z k ω = 0 ∨ Z k ω = 1)
    (ha : ∀ k < t, StronglyMeasurable[𝒢 k] (a k)) (hb : ∀ k < t, StronglyMeasurable[𝒢 k] (b k))
    (hD_meas : ∀ k < t, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k < t, Integrable (D k) P) (hD_mean : ∀ k < t, P[D k | 𝒢 k] =ᵐ[P] 0)
    (hD_Icc : ∀ k < t, ∀ᵐ ω ∂P, D k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < t, ∀ᵐ ω ∂P, b k ω - a k ω ≤ Z k ω)
    {Δ z : ℝ} (hΔ : 0 < Δ) (hz : 8 * Real.log (n : ℝ) / Δ ^ 2 ≤ z) :
    P.real {ω | z ≤ ∑ k ∈ Finset.range t, Z k ω ∧ 0 < ∑ k ∈ Finset.range t, Z k ω ∧
      (∑ k ∈ Finset.range t, Z k ω) * Δ -
        Real.sqrt (2 * (∑ k ∈ Finset.range t, Z k ω) * Real.log (t : ℝ)) <
          ∑ k ∈ Finset.range t, D k ω} ≤ (t : ℝ) / (n : ℝ) ^ 4 := by
  refine (measureReal_mono ?_).trans (measureReal_exists_activeSum_ucb_upper_le hFG hGF ht htn
    hZ_meas (ae_mem_Icc_of_zero_or_one hZ_bool) ha hb hD_meas hD_int hD_mean hD_Icc hwidth hΔ hz)
  rintro ω ⟨hzZ, hpos, hgt⟩
  obtain ⟨s, hs, hs_eq⟩ := sum_range_mem_Icc_of_zero_or_one hZ_bool hpos
  exact ⟨s, hs, hs_eq ▸ hzZ, hs_eq, hs_eq ▸ hgt⟩

end ActiveAzuma

section Witnesses

private def activeCoinMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance : IsProbabilityMeasure activeCoinMeasure := by
  dsimp only [activeCoinMeasure]; infer_instance

private lemma sm_fairCoinFiltration_succ (f : ℕ → Bool → ℝ) (k : ℕ) :
    StronglyMeasurable[fairCoinFiltration (k + 1)] (f k) := by
  rw [fairCoinFiltration_succ]; let : MeasurableSpace Bool := ⊤
  exact Measurable.stronglyMeasurable fun _ _ ↦ trivial

private lemma sm_fairCoinFiltration_bool (f : ℕ → Bool → ℝ) (h0 : f 0 = fun _ ↦ 1) :
    ∀ k < 2, StronglyMeasurable[fairCoinFiltration k] (f k) := fun k hk ↦ by
  interval_cases k
  · rw [fairCoinFiltration_zero, h0]; exact stronglyMeasurable_const
  · exact sm_fairCoinFiltration_succ (fun _ ↦ f 1) 0

/-- **Positive `[Nontrivial]` witness on `Bool`**: there exist a probability measure,
interleaved filtrations `ℱ k ≤ 𝒢 k ≤ ℱ (k + 1)`, non-constant `{0, 1}`-valued active indicators
`Z` (`Z 1 true ≠ Z 1 false`), and centered martingale-difference increments `D` realizing
strictly positive tail probability `P.real {ω | ∑ Z = 1 ∧ ∑ D ≤ -1/2} = 1/2 ≤ exp(-1/2)`. -/
theorem exists_nontrivial_activeAzuma_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (𝒢 : ℕ → MeasurableSpace Bool) (Z a b D : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧ (∀ k, ℱ k ≤ 𝒢 k) ∧ (∀ k, 𝒢 k ≤ ℱ (k + 1)) ∧
      (∀ k < 2, StronglyMeasurable[𝒢 k] (Z k)) ∧
      (∀ k < 2, ∀ ω, Z k ω = 0 ∨ Z k ω = 1) ∧ Z 1 true ≠ Z 1 false ∧
      (∀ k < 2, StronglyMeasurable[𝒢 k] (a k)) ∧ (∀ k < 2, StronglyMeasurable[𝒢 k] (b k)) ∧
      (∀ k < 2, StronglyMeasurable[ℱ (k + 1)] (D k)) ∧ (∀ k < 2, Integrable (D k) P) ∧
      (∀ k < 2, P[D k | 𝒢 k] =ᵐ[P] 0) ∧
      (∀ k < 2, ∀ᵐ ω ∂P, D k ω ∈ Set.Icc (a k ω) (b k ω)) ∧
      (∀ k < 2, ∀ᵐ ω ∂P, b k ω - a k ω ≤ Z k ω) ∧
      0 < P.real {ω | ∑ k ∈ Finset.range 2, Z k ω = 1 ∧
        ∑ k ∈ Finset.range 2, D k ω ≤ -(1 / 2 : ℝ)} ∧
      P.real {ω | ∑ k ∈ Finset.range 2, Z k ω = 1 ∧
        ∑ k ∈ Finset.range 2, D k ω ≤ -(1 / 2 : ℝ)} ≤
        Real.exp (-2 * (1 / 2 : ℝ) ^ 2 / 1) := by
  let Z : ℕ → Bool → ℝ := fun k ω ↦ if k = 0 then 1 else if ω then 1 else 0
  let a : ℕ → Bool → ℝ := fun k _ ↦ if k = 0 then -(1 / 2) else 0
  let b : ℕ → Bool → ℝ := fun k _ ↦ if k = 0 then 1 / 2 else 0
  let D : ℕ → Bool → ℝ := fun k ω ↦ if k = 0 then (if ω then 1 / 2 else -(1 / 2)) else 0
  have hZ_sm := sm_fairCoinFiltration_bool Z rfl
  have hZ_bool : ∀ k < 2, ∀ ω, Z k ω = 0 ∨ Z k ω = 1 :=
    fun k hk ω ↦ by interval_cases k <;> cases ω <;> simp [Z]
  have hD_int : ∀ k < 2, Integrable (D k) activeCoinMeasure :=
    fun k _ ↦ ProbabilityTheory.integrable_bernoulliMeasure _ _ _ (D k)
  have hD_mean : ∀ k < 2, activeCoinMeasure[D k | fairCoinFiltration k] =ᵐ[activeCoinMeasure] 0 :=
    fun k hk ↦ by
      interval_cases k
      · rw [fairCoinFiltration_zero, condExp_bot (μ := activeCoinMeasure) (D 0)]
        refine ae_of_all _ fun _ ↦ ?_
        rw [activeCoinMeasure, ProbabilityTheory.integral_bernoulliMeasure]; simp [D]; norm_num
      · rw [show D 1 = 0 by ext ω; simp [D], condExp_zero]
  have hD_Icc : ∀ k < 2, ∀ᵐ ω ∂activeCoinMeasure, D k ω ∈ Set.Icc (a k ω) (b k ω) :=
    fun k hk ↦ ae_of_all _ fun ω ↦ by interval_cases k <;> cases ω <;> norm_num [D, a, b]
  have hwidth : ∀ k < 2, ∀ᵐ ω ∂activeCoinMeasure, b k ω - a k ω ≤ Z k ω :=
    fun k hk ↦ ae_of_all _ fun ω ↦ by interval_cases k <;> cases ω <;> norm_num [Z, a, b]
  refine ⟨activeCoinMeasure, fairCoinFiltration, fairCoinFiltration, Z, a, b, D, inferInstance,
    fun _ ↦ le_rfl, fun k ↦ fairCoinFiltration.mono (Nat.le_succ k), hZ_sm, hZ_bool,
    by simp [Z], fun _ _ ↦ stronglyMeasurable_const, fun _ _ ↦ stronglyMeasurable_const,
    fun k _ ↦ sm_fairCoinFiltration_succ D k, hD_int, hD_mean, hD_Icc, hwidth, ?_, ?_⟩
  · rw [show {ω : Bool | ∑ k ∈ Finset.range 2, Z k ω = 1 ∧
        ∑ k ∈ Finset.range 2, D k ω ≤ -(1 / 2 : ℝ)} = {false} by
      ext ω; cases ω <;> simp [Finset.sum_range_succ, Z, D], activeCoinMeasure,
      ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem _
        (measurableSet_singleton false) (by simp) (by simp)]
    norm_num
  · exact measureReal_activeSum_eq_and_le_neg_le_exp (fun _ ↦ le_rfl)
      (fun k ↦ fairCoinFiltration.mono (Nat.le_succ k)) hZ_sm (ae_mem_Icc_of_zero_or_one hZ_bool)
      (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
      (fun k _ ↦ sm_fairCoinFiltration_succ D k) hD_int hD_mean hD_Icc hwidth one_pos (by norm_num)

/-- **Sharpness witness on `Bool` (conditional centering required)**: dropping
`P[D k | 𝒢 k] =ᵐ[P] 0` allows a `{0, 1}`-active process with `D k ∈ [a k, b k]` and
`b k - a k ≤ Z k` to strictly exceed the active-sum Azuma–Hoeffding tail bound `exp(-2 ε^2 / s)`. -/
theorem exists_uncentered_violating_activeAzuma :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (𝒢 : ℕ → MeasurableSpace Bool) (Z a b D : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧ (∀ k, ℱ k ≤ 𝒢 k) ∧ (∀ k, 𝒢 k ≤ ℱ (k + 1)) ∧
      (∀ k < 2, StronglyMeasurable[𝒢 k] (Z k)) ∧
      (∀ k < 2, ∀ ω, Z k ω = 0 ∨ Z k ω = 1) ∧ Z 1 true ≠ Z 1 false ∧
      (∀ k < 2, StronglyMeasurable[𝒢 k] (a k)) ∧ (∀ k < 2, StronglyMeasurable[𝒢 k] (b k)) ∧
      (∀ k < 2, StronglyMeasurable[ℱ (k + 1)] (D k)) ∧ (∀ k < 2, Integrable (D k) P) ∧
      ¬ (∀ k < 2, P[D k | 𝒢 k] =ᵐ[P] 0) ∧
      (∀ k < 2, ∀ᵐ ω ∂P, D k ω ∈ Set.Icc (a k ω) (b k ω)) ∧
      (∀ k < 2, ∀ᵐ ω ∂P, b k ω - a k ω ≤ Z k ω) ∧
      Real.exp (-2 * (1 : ℝ) ^ 2 / 1) <
        P.real {ω | ∑ k ∈ Finset.range 2, Z k ω = 1 ∧ ∑ k ∈ Finset.range 2, D k ω ≤ -1} := by
  let Z : ℕ → Bool → ℝ := fun k ω ↦ if k = 0 then 1 else if ω then 0 else 1
  let a : ℕ → Bool → ℝ := fun k _ ↦ if k = 0 then -1 else 0
  let b : ℕ → Bool → ℝ := fun _ _ ↦ 0
  let D : ℕ → Bool → ℝ := fun k ω ↦ if k = 0 then (if ω then -1 else -(3 / 4)) else 0
  have hnot_mean :
      ¬ (∀ k < 2, activeCoinMeasure[D k | fairCoinFiltration k] =ᵐ[activeCoinMeasure] 0) :=
    fun h ↦ by
      have hint0 : ∫ ω, D 0 ω ∂activeCoinMeasure = 0 := by
        rw [← integral_condExp (fairCoinFiltration.le 0)]
        exact integral_eq_zero_of_ae (h 0 (by omega))
      have hint_val : ∫ ω, D 0 ω ∂activeCoinMeasure = -(7 / 8 : ℝ) := by
        dsimp only [activeCoinMeasure]
        rw [ProbabilityTheory.integral_bernoulliMeasure]; simp [D]; norm_num
      linarith
  refine ⟨activeCoinMeasure, fairCoinFiltration, fairCoinFiltration, Z, a, b, D, inferInstance,
    fun _ ↦ le_rfl, fun k ↦ fairCoinFiltration.mono (Nat.le_succ k),
    sm_fairCoinFiltration_bool Z rfl, fun k hk ω ↦ by interval_cases k <;> cases ω <;> simp [Z],
    by simp [Z], fun _ _ ↦ stronglyMeasurable_const, fun _ _ ↦ stronglyMeasurable_const,
    fun k _ ↦ sm_fairCoinFiltration_succ D k,
    fun k _ ↦ ProbabilityTheory.integrable_bernoulliMeasure _ _ _ (D k), hnot_mean,
    fun k hk ↦ ae_of_all _ fun ω ↦ by interval_cases k <;> cases ω <;> norm_num [D, a, b],
    fun k hk ↦ ae_of_all _ fun ω ↦ by interval_cases k <;> cases ω <;> norm_num [Z, a, b], ?_⟩
  rw [show {ω : Bool | ∑ k ∈ Finset.range 2, Z k ω = 1 ∧
      ∑ k ∈ Finset.range 2, D k ω ≤ -1} = {true} by
    ext ω; cases ω <;> simp [Finset.sum_range_succ, Z, D], activeCoinMeasure,
    ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton true) (by simp) (by simp)]
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hlt : Real.exp (-2) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]; linarith
  simpa [neg_div] using hlt

end Witnesses

end MeasureTheory

end
