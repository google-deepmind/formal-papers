module

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Binomial.Complement
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Tusnády's Binomial–Normal Quantile Coupling and Hellinger-Scale MGF Bound

This module establishes the two one-dimensional binomial–normal estimates needed for the dyadic
Komlós–Major–Tusnády (KMT) empirical-bridge coupling:

1. **Deterministic binomial–normal quantile map (`ProbabilityTheory.dyadicSplit`)**: maps a
   standard normal `z` to the exact `Bin(m, 1/2)` quantile of `Φ(z)` by counting strictly smaller
   binomial cumulative probabilities, with exact law `Bin(m, 1/2)` under `gaussianReal 0 1` and
   complement symmetry `m - dyadicSplit m z ~ Bin(m, 1/2)`.
2. **Tusnády's quadratic quantile inequality (`ProbabilityTheory.tusnady_binomial_normal_bound`)**:
   proves via Robbins' sharp Stirling bounds, an elementary fourth-order binary-entropy comparison,
   and Riemann–integral matching against the standard Gaussian density that
   `|dyadicSplit m z - (m / 2 + √m / 2 * z)| ≤ 301 + 36 * z ^ 2` for every `m : ℕ` and `z : ℝ`.
3. **Uniform exponential moment of `(√X - √(m / 2)) ^ 2`**
   (`ProbabilityTheory.lintegral_exp_sqrt_binomial_sub_le`): combines the exact Hellinger–Bennett
   comparison `(√(1 + u) - 1) ^ 2 ≤ bennettRate u` with multiplicative Chernoff bounds and
   layer-cake integration to establish
   `∫⁻ k, ofReal (exp ((√k - √(m / 2)) ^ 2 / 4)) ∂Bin(m, 1/2) ≤ ofReal (exp 1)` uniformly in `m`.

## Main declarations

* `ProbabilityTheory.halfUnit`, `ProbabilityTheory.dyadicSplit`,
  `ProbabilityTheory.dyadicSplit_zero`, `ProbabilityTheory.dyadicSplit_le`,
  `ProbabilityTheory.measurable_dyadicSplit`
* `ProbabilityTheory.hasLaw_dyadicSplit`, `ProbabilityTheory.hasLaw_sub_dyadicSplit`
* `ProbabilityTheory.tusnady_binomial_normal_bound`
* `ProbabilityTheory.lintegral_exp_sqrt_binomial_sub_le`
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace ProbabilityTheory

/-! ### Fair-coin unit-interval parameter and deterministic binomial quantile map -/

section DyadicSplitAPI

/-- The fair-coin probability parameter `1 / 2` in `unitInterval`. -/
noncomputable def halfUnit : unitInterval := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩

@[simp]
lemma coe_halfUnit : (halfUnit : ℝ) = 1 / 2 := by rfl

@[simp]
lemma symm_halfUnit : unitInterval.symm halfUnit = halfUnit := by
  ext; simp [unitInterval.coe_symm_eq]; norm_num

/-- Cumulative probability `Bin(m, 1/2).real (Iic j)` of the fair binomial law. -/
noncomputable def fairBinomCdf (m j : ℕ) : ℝ := Bin(m, halfUnit).real (Iic j)

lemma fairBinomCdf_def (m j : ℕ) : fairBinomCdf m j = Bin(m, halfUnit).real (Iic j) := by rfl

lemma fairBinomCdf_eq_sum (m j : ℕ) :
    fairBinomCdf m j = ∑ k ∈ Finset.range (j + 1), (m.choose k : ℝ) * (1 / 2 : ℝ) ^ m := by
  rw [fairBinomCdf_def, binomial_real_Iic_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkm : k ≤ m
  · simp only [coe_halfUnit, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hkm]
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hkm)]; simp

lemma fairBinomCdf_mono (m : ℕ) : Monotone (fairBinomCdf m) := fun _ _ h ↦
  measureReal_mono (Iic_subset_Iic.mpr h)

lemma fairBinomCdf_of_ge {m j : ℕ} (h : m ≤ j) : fairBinomCdf m j = 1 := by
  have hfull : Iic j =ᵐ[Bin(m, halfUnit)] (univ : Set ℕ) := by
    filter_upwards [ae_le_of_hasLaw_binomial (P := Bin(m, halfUnit)) HasLaw.id] with k hk
    exact ⟨fun _ ↦ trivial, fun _ ↦ hk.trans h⟩
  rw [fairBinomCdf_def, measureReal_congr hfull, probReal_univ]

lemma fairBinomCdf_succ_sub (m j : ℕ) :
    fairBinomCdf m (j + 1) - fairBinomCdf m j = Bin(m, halfUnit).real {j + 1} := by
  have hdisj : Disjoint (Iic j) ({j + 1} : Set ℕ) := by
    simp [Set.disjoint_singleton_right]
  have hunion : Iic (j + 1) = Iic j ∪ ({j + 1} : Set ℕ) := by
    ext k; simp only [mem_Iic, mem_union, mem_singleton_iff]; omega
  rw [fairBinomCdf_def, fairBinomCdf_def, hunion,
    measureReal_union hdisj .of_discrete, add_sub_cancel_left]

lemma binomial_half_real_singleton (m k : ℕ) :
    Bin(m, halfUnit).real {k} = (m.choose k : ℝ) * (1 / 2 : ℝ) ^ m := by
  rw [binomial_real_singleton]
  by_cases hkm : k ≤ m
  · simp only [coe_halfUnit, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hkm]
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hkm)]; simp

lemma fairBinomCdf_strictMonoOn (m : ℕ) : StrictMonoOn (fairBinomCdf m) (Iic m) := by
  intro a ha b hb hab
  have hstep : ∀ k < m, fairBinomCdf m k < fairBinomCdf m (k + 1) := fun k hk ↦ by
    have hdiff := fairBinomCdf_succ_sub m k
    have hpos : 0 < Bin(m, halfUnit).real {k + 1} := by
      rw [binomial_half_real_singleton]
      exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
    linarith
  have hrec : ∀ d k : ℕ, k + d ≤ m → 0 < d → fairBinomCdf m k < fairBinomCdf m (k + d) := by
    intro d
    induction d with
    | zero => intro _ _ hd; omega
    | succ d ih =>
      intro k hk _
      rcases eq_or_ne d 0 with rfl | hd0
      · simpa using hstep k (by omega)
      · exact (ih k (by omega) (Nat.pos_of_ne_zero hd0)).trans
          (by simpa [Nat.add_assoc] using hstep (k + d) (by omega))
  simpa [Nat.add_sub_of_le hab.le] using
    hrec (b - a) a (by simp only [mem_Iic] at hb; omega) (by omega)

/-- Deterministic binomial quantile coupling map `z ↦ #{j < m | F_m(j) < Φ(z)}`. -/
noncomputable def dyadicSplit (m : ℕ) (z : ℝ) : ℕ :=
  ((Finset.range m).filter (fun j ↦ fairBinomCdf m j < cdf (gaussianReal 0 1) z)).card

lemma dyadicSplit_def (m : ℕ) (z : ℝ) :
    dyadicSplit m z =
      ((Finset.range m).filter
        (fun j ↦ fairBinomCdf m j < cdf (gaussianReal 0 1) z)).card := by rfl

@[simp]
lemma dyadicSplit_zero (z : ℝ) : dyadicSplit 0 z = 0 := by simp [dyadicSplit_def]

lemma dyadicSplit_le (m : ℕ) (z : ℝ) : dyadicSplit m z ≤ m :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range m)

private lemma filter_fairBinomCdf_eq_range (m : ℕ) (z : ℝ) :
    (Finset.range m).filter (fun j ↦ fairBinomCdf m j < cdf (gaussianReal 0 1) z) =
      Finset.range (dyadicSplit m z) := by
  let S := (Finset.range m).filter (fun j ↦ fairBinomCdf m j < cdf (gaussianReal 0 1) z)
  have hdown : ∀ a b, a < b → b ∈ S → a ∈ S := fun a b hab hb ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨hab.trans hb.1, (fairBinomCdf_mono m hab.le).trans_lt hb.2⟩
  ext k
  simp only [Finset.mem_range, dyadicSplit_def]
  constructor
  · intro hk
    have hsub : Finset.range (k + 1) ⊆ S := fun j hj ↦ by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) with hlt | rfl
      · exact hdown j k hlt hk
      · exact hk
    have hle := Finset.card_le_card hsub; rw [Finset.card_range] at hle
    exact Nat.lt_of_succ_le hle
  · intro hlt; change k < S.card at hlt; by_contra hk
    have hsub : S ⊆ Finset.range k := fun j hj ↦ by
      rw [Finset.mem_range]; by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · exact hk hj
      · exact hk (hdown k j hgt hj)
    have hle := Finset.card_le_card hsub; rw [Finset.card_range] at hle; omega

lemma dyadicSplit_le_iff {m r : ℕ} (hr : r ≤ m) (z : ℝ) :
    dyadicSplit m z ≤ r ↔ cdf (gaussianReal 0 1) z ≤ fairBinomCdf m r := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp [dyadicSplit_le, fairBinomCdf_of_ge le_rfl, cdf_le_one]
  · have hmem : r ∈ Finset.range (dyadicSplit m z) ↔
        r ∈ (Finset.range m).filter (fun j ↦ fairBinomCdf m j < cdf (gaussianReal 0 1) z) := by
      rw [filter_fairBinomCdf_eq_range]
    simp only [Finset.mem_range, Finset.mem_filter, hlt, true_and] at hmem
    rw [← not_lt, hmem, not_lt]

lemma lt_dyadicSplit_iff {m r : ℕ} (hr : r < m) (z : ℝ) :
    r < dyadicSplit m z ↔ fairBinomCdf m r < cdf (gaussianReal 0 1) z := by
  rw [← not_le, dyadicSplit_le_iff hr.le, not_le]

lemma measurable_dyadicSplit (m : ℕ) : Measurable (dyadicSplit m) := by
  have hcdf_meas : Measurable (cdf (gaussianReal 0 1)) :=
    (monotone_cdf (gaussianReal 0 1)).measurable
  have hsum : dyadicSplit m = fun z ↦ ∑ j ∈ Finset.range m,
      ({z' : ℝ | fairBinomCdf m j < cdf (gaussianReal 0 1) z'}).indicator (fun _ ↦ (1 : ℕ)) z := by
    ext z; rw [dyadicSplit_def, Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Set.indicator]
  rw [hsum]
  exact Finset.measurable_sum (Finset.range m) fun j _ ↦
    measurable_const.indicator (measurableSet_lt measurable_const hcdf_meas)

private lemma gaussianReal_cdf_le_eq {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).real {z : ℝ | cdf (gaussianReal 0 1) z ≤ u} = u := by
  let q := (gaussianReal 0 1).quantile u
  have hq_cdf : cdf (gaussianReal 0 1) q = u := by
    have hcont : Continuous (cdf (gaussianReal 0 1)) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
    have h1 : u ≤ cdf (gaussianReal 0 1) q :=
      (Measure.quantile_le_iff _ hu.1 hu.2).mp le_rfl
    have h2 : cdf (gaussianReal 0 1) q ≤ u := by
      by_contra hlt
      push Not at hlt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
        (cdf (gaussianReal 0 1) q - u) (sub_pos.mpr hlt)
      have hq' : u ≤ cdf (gaussianReal 0 1) (q - δ / 2) := by
        have hd := hball (show dist (q - δ / 2) q < δ by
          rw [Real.dist_eq, show q - δ / 2 - q = -(δ / 2) by ring, abs_neg,
            abs_of_pos (half_pos hδ)]; linarith)
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).1]
      have hle : q ≤ q - δ / 2 := (Measure.quantile_le_iff _ hu.1 hu.2).mpr hq'
      linarith
    exact le_antisymm h2 h1
  have hset : {z : ℝ | cdf (gaussianReal 0 1) z ≤ u} = Iic q := by
    ext z
    simp only [mem_ofPred_eq, mem_Iic]
    rw [← hq_cdf]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le
  rw [hset, ← cdf_eq_real, hq_cdf]

/-- Under `gaussianReal 0 1`, `dyadicSplit m` has the exact fair binomial law `Bin(m, 1/2)`. -/
theorem hasLaw_dyadicSplit (m : ℕ) :
    HasLaw (dyadicSplit m) Bin(m, halfUnit) (gaussianReal 0 1) := by
  refine ⟨(measurable_dyadicSplit m).aemeasurable, ?_⟩
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rw [map_measureReal_apply (measurable_dyadicSplit m) (measurableSet_singleton k)]
  by_cases hkm : k ≤ m
  · rcases eq_or_ne k 0 with rfl | hk0
    · have hpre : dyadicSplit m ⁻¹' {0} =
          {z : ℝ | cdf (gaussianReal 0 1) z ≤ fairBinomCdf m 0} := by
        ext z
        simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, ← Nat.le_zero,
          dyadicSplit_le_iff (Nat.zero_le m)]
      rw [hpre]
      rcases eq_or_ne m 0 with rfl | hm0
      · have huniv : {z : ℝ | cdf (gaussianReal 0 1) z ≤ fairBinomCdf 0 0} = univ :=
          eq_univ_of_forall fun z ↦ by rw [fairBinomCdf_of_ge le_rfl]; exact cdf_le_one _ _
        rw [huniv, probReal_univ, binomial_real_zero, pow_zero]
      · have hpos : 0 < fairBinomCdf m 0 := by rw [fairBinomCdf_eq_sum]; simp
        have hlt1 : fairBinomCdf m 0 < 1 := by
          rw [← fairBinomCdf_of_ge (m := m) le_rfl]
          exact fairBinomCdf_strictMonoOn m (mem_Iic.mpr (Nat.zero_le m)) (mem_Iic.mpr le_rfl)
            (Nat.pos_of_ne_zero hm0)
        rw [gaussianReal_cdf_le_eq ⟨hpos, hlt1⟩, fairBinomCdf_def,
          show Iic (0 : ℕ) = {0} by ext j; simp]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hpre : dyadicSplit m ⁻¹' {j + 1} =
          {z : ℝ | cdf (gaussianReal 0 1) z ≤ fairBinomCdf m (j + 1)} \
            {z : ℝ | cdf (gaussianReal 0 1) z ≤ fairBinomCdf m j} := by
        ext z
        simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq,
          ← dyadicSplit_le_iff hkm, ← dyadicSplit_le_iff (by omega : j ≤ m)]
        omega
      have hsub : {z : ℝ | cdf (gaussianReal 0 1) z ≤ fairBinomCdf m j} ⊆
          {z : ℝ | cdf (gaussianReal 0 1) z ≤ fairBinomCdf m (j + 1)} :=
        fun z hz ↦ hz.trans (fairBinomCdf_mono m (Nat.le_succ j))
      have hmeas_j : MeasurableSet {z : ℝ | cdf (gaussianReal 0 1) z ≤ fairBinomCdf m j} :=
        measurableSet_le (monotone_cdf (gaussianReal 0 1)).measurable measurable_const
      have hpos_j : 0 < fairBinomCdf m j :=
        (by rw [fairBinomCdf_eq_sum]; simp : 0 < fairBinomCdf m 0).trans_le
          (fairBinomCdf_mono m (Nat.zero_le j))
      have hlt_j : fairBinomCdf m j < 1 := by
        rw [← fairBinomCdf_of_ge (m := m) le_rfl]
        exact fairBinomCdf_strictMonoOn m (mem_Iic.mpr (by omega)) (mem_Iic.mpr le_rfl) (by omega)
      rw [hpre, measureReal_sdiff hsub hmeas_j, gaussianReal_cdf_le_eq ⟨hpos_j, hlt_j⟩,
        ← fairBinomCdf_succ_sub m j]
      rcases eq_or_lt_of_le hkm with heq | hlt
      · have huniv : {z : ℝ | cdf (gaussianReal 0 1) z ≤ fairBinomCdf m (j + 1)} = univ :=
          eq_univ_of_forall fun z ↦ by
            rw [fairBinomCdf_of_ge heq.ge]; exact cdf_le_one _ _
        rw [huniv, probReal_univ, fairBinomCdf_of_ge heq.ge]
      · have hlt1 : fairBinomCdf m (j + 1) < 1 := by
          rw [← fairBinomCdf_of_ge (m := m) le_rfl]
          exact fairBinomCdf_strictMonoOn m (mem_Iic.mpr hkm) (mem_Iic.mpr le_rfl) hlt
        rw [gaussianReal_cdf_le_eq
          ⟨hpos_j.trans_le (fairBinomCdf_mono m (Nat.le_succ j)), hlt1⟩]
  · have hempty : dyadicSplit m ⁻¹' {k} = ∅ := by
      ext z; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro heq; exact hkm (heq ▸ dyadicSplit_le m z)
    rw [hempty, measureReal_empty, binomial_half_real_singleton,
      Nat.choose_eq_zero_of_lt (not_le.mp hkm)]; simp

/-- The complementary split `z ↦ m - dyadicSplit m z` also has law `Bin(m, 1/2)`. -/
theorem hasLaw_sub_dyadicSplit (m : ℕ) :
    HasLaw (fun z ↦ m - dyadicSplit m z) Bin(m, halfUnit) (gaussianReal 0 1) := by
  simpa only [symm_halfUnit] using (hasLaw_dyadicSplit m).sub_binomial

/-- Symmetry relation between `dyadicSplit m (-z)` and `m - dyadicSplit m z`. -/
lemma fairBinomCdf_symm {m j : ℕ} (hj : j < m) :
    fairBinomCdf m j + fairBinomCdf m (m - 1 - j) = 1 := by
  have hlaw : HasLaw (fun k : ℕ ↦ m - k) Bin(m, halfUnit) Bin(m, halfUnit) := by
    simpa only [symm_halfUnit, id_eq] using (HasLaw.id (μ := Bin(m, halfUnit))).sub_binomial
  have h1 : Bin(m, halfUnit).real (Iic (m - 1 - j)) = Bin(m, halfUnit).real {k : ℕ | j < k} := by
    have hpre : Bin(m, halfUnit).real {k : ℕ | m - k ≤ m - 1 - j} =
        Bin(m, halfUnit).real (Iic (m - 1 - j)) :=
      hlaw.measureReal_eq (p := fun r : ℕ ↦ r ≤ m - 1 - j) .of_discrete
    rw [← hpre]
    refine measureReal_congr ?_
    filter_upwards [ae_le_of_hasLaw_binomial (P := Bin(m, halfUnit)) HasLaw.id] with k hk
    dsimp only [id_eq] at hk; omega
  have hcompl : Bin(m, halfUnit).real {k : ℕ | j < k} =
      1 - Bin(m, halfUnit).real (Iic j) := by
    rw [show {k : ℕ | j < k} = (Iic j)ᶜ by ext k; simp,
      probReal_compl_eq_one_sub .of_discrete]
  rw [fairBinomCdf_def, fairBinomCdf_def, h1, hcompl]; ring

lemma dyadicSplit_neg_bounds (m : ℕ) (z : ℝ) :
    (m : ℝ) - (dyadicSplit m z : ℝ) - 1 ≤ (dyadicSplit m (-z) : ℝ) ∧
      (dyadicSplit m (-z) : ℝ) ≤ (m : ℝ) - (dyadicSplit m z : ℝ) := by
  have hle : dyadicSplit m (-z) ≤ m - dyadicSplit m z := by
    rw [dyadicSplit_le_iff (Nat.sub_le m _), TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    rcases eq_or_ne (dyadicSplit m z) 0 with h0 | hpos
    · rw [h0, Nat.sub_zero, fairBinomCdf_of_ge le_rfl]
      linarith [cdf_nonneg (gaussianReal 0 1) z]
    · have hlt : dyadicSplit m z - 1 < m := by
        have := dyadicSplit_le m z; omega
      have hstrict : fairBinomCdf m (dyadicSplit m z - 1) < cdf (gaussianReal 0 1) z :=
        (lt_dyadicSplit_iff hlt z).mp (by omega)
      have hsym := fairBinomCdf_symm hlt
      have heq : m - 1 - (dyadicSplit m z - 1) = m - dyadicSplit m z := by
        have := dyadicSplit_le m z; omega
      rw [heq] at hsym
      linarith
  have hge : m - dyadicSplit m z - 1 ≤ dyadicSplit m (-z) := by
    by_contra hlt_neg
    push Not at hlt_neg
    have hlt_m : dyadicSplit m (-z) < m := by omega
    have h1 : cdf (gaussianReal 0 1) (-z) ≤ fairBinomCdf m (dyadicSplit m (-z)) :=
      (dyadicSplit_le_iff hlt_m.le (-z)).mp le_rfl
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at h1
    have hsym := fairBinomCdf_symm hlt_m
    have h2 : fairBinomCdf m (m - 1 - dyadicSplit m (-z)) ≤ cdf (gaussianReal 0 1) z := by
      linarith
    have hidx : dyadicSplit m z < m - 1 - dyadicSplit m (-z) := by
      have := dyadicSplit_le m z; omega
    have hle_z : cdf (gaussianReal 0 1) z ≤ fairBinomCdf m (dyadicSplit m z) :=
      (dyadicSplit_le_iff (dyadicSplit_le m z) z).mp le_rfl
    have hstrict := fairBinomCdf_strictMonoOn m (mem_Iic.mpr (dyadicSplit_le m z))
      (mem_Iic.mpr (by omega)) hidx
    linarith
  have hle_m := dyadicSplit_le m z
  constructor
  · have hcast : ((m - dyadicSplit m z - 1 : ℕ) : ℝ) ≤ (dyadicSplit m (-z) : ℝ) := by
      exact_mod_cast hge
    by_cases h1 : 1 ≤ m - dyadicSplit m z
    · rw [Nat.cast_sub h1, Nat.cast_sub hle_m, Nat.cast_one] at hcast; exact hcast
    · have : m - dyadicSplit m z = 0 := by omega
      have h0 : (dyadicSplit m z : ℝ) = (m : ℝ) := by
        exact_mod_cast (show dyadicSplit m z = m by omega)
      linarith [Nat.cast_nonneg (α := ℝ) (dyadicSplit m (-z))]
  · have hcast : (dyadicSplit m (-z) : ℝ) ≤ ((m - dyadicSplit m z : ℕ) : ℝ) := by
      exact_mod_cast hle
    rwa [Nat.cast_sub hle_m] at hcast

lemma div_two_le_dyadicSplit_of_nonneg (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    m / 2 ≤ dyadicSplit m z := by
  rcases eq_or_lt_of_le (Nat.zero_le (m / 2)) with h0 | hpos
  · omega
  · have hlt : m / 2 - 1 < m := by omega
    rw [show m / 2 ≤ dyadicSplit m z ↔ m / 2 - 1 < dyadicSplit m z by omega,
      lt_dyadicSplit_iff hlt z]
    have hcdf_half : (1 / 2 : ℝ) ≤ cdf (gaussianReal 0 1) z := by
      rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      exact monotone_cdf _ hz
    have hsym := fairBinomCdf_symm hlt
    have hlt_idx : m / 2 - 1 < m - 1 - (m / 2 - 1) := by omega
    have hstrict := fairBinomCdf_strictMonoOn m (mem_Iic.mpr (by omega))
      (mem_Iic.mpr (by omega)) hlt_idx
    linarith

end DyadicSplitAPI

/-! ### Stirling factorial upper bound, binary entropy comparison, and binomial PMF bounds -/

section StirlingAndEntropy

private lemma log_stirlingSeq_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Stirling.stirlingSeq n) ≤ Real.log (Real.sqrt π) + 1 / (12 * (n : ℝ)) := by
  have hstep : ∀ K : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + K)) ≤
        1 / (12 * (n : ℝ)) := fun K ↦ by
    have hsum : ∑ j ∈ Finset.range K,
        (Real.log (Stirling.stirlingSeq (n + j)) - Real.log (Stirling.stirlingSeq (n + j + 1))) ≤
        ∑ j ∈ Finset.range K,
          (1 / (12 * ((n + j : ℕ) : ℝ)) - 1 / (12 * ((n + j + 1 : ℕ) : ℝ))) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 := Stirling.log_stirlingSeq_sdiff_le (n + j)
      have hpos1 : (0 : ℝ) < ((n + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpos2 : (0 : ℝ) < ((n + j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have heq : 1 / (12 * ((n + j : ℕ) : ℝ) * (((n + j : ℕ) : ℝ) + 1)) =
          1 / (12 * ((n + j : ℕ) : ℝ)) - 1 / (12 * ((n + j + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    have htel1 : ∑ j ∈ Finset.range K,
        (Real.log (Stirling.stirlingSeq (n + j)) - Real.log (Stirling.stirlingSeq (n + j + 1))) =
        Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + K)) := by
      simpa only [add_zero, Nat.add_assoc] using
        Finset.sum_range_sub' (fun j ↦ Real.log (Stirling.stirlingSeq (n + j))) K
    have htel2 : ∑ j ∈ Finset.range K,
        (1 / (12 * ((n + j : ℕ) : ℝ)) - 1 / (12 * ((n + j + 1 : ℕ) : ℝ))) =
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + K : ℕ) : ℝ)) := by
      simpa only [add_zero, Nat.add_assoc] using
        Finset.sum_range_sub' (fun j ↦ 1 / (12 * ((n + j : ℕ) : ℝ))) K
    rw [htel1, htel2] at hsum
    have hnn : (0 : ℝ) ≤ 1 / (12 * ((n + K : ℕ) : ℝ)) := by positivity
    linarith
  have hlim : Tendsto (fun K : ℕ ↦
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + K)))
      atTop (𝓝 (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt π))) := by
    have ht := (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n))
    simpa only [Function.comp_def, add_comm] using tendsto_const_nhds.sub ht
  linarith [le_of_tendsto hlim (Eventually.of_forall hstep)]

private lemma factorial_le_stirling_exp {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤
      Real.sqrt (2 * π * n) * (n / Real.exp 1) ^ n * Real.exp (1 / (12 * (n : ℝ))) := by
  have hpos_st : 0 < Stirling.stirlingSeq n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact Stirling.stirlingSeq'_pos k
  have hst_le : Stirling.stirlingSeq n ≤ Real.sqrt π * Real.exp (1 / (12 * (n : ℝ))) := by
    have h1 := Real.exp_le_exp.mpr (log_stirlingSeq_le hn)
    rwa [Real.exp_log hpos_st, Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos)] at h1
  have hdenom_pos : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hfac : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀ _ hdenom_pos.ne']
  rw [hfac]
  calc Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n)
      ≤ (Real.sqrt π * Real.exp (1 / (12 * (n : ℝ)))) *
          (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) :=
        mul_le_mul_of_nonneg_right hst_le hdenom_pos.le
    _ = Real.sqrt (2 * π * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
          Real.exp (1 / (12 * (n : ℝ))) := by
        rw [show Real.sqrt (2 * π * (n : ℝ)) = Real.sqrt π * Real.sqrt (2 * (n : ℝ)) by
          rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring]
        ring

private lemma binary_entropy_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    u ^ 2 ≤ (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) ∧
      (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) ≤ u ^ 2 + u ^ 4 / 4 := by
  let H : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)
  let H' : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t)
  have hH_deriv : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt H (H' t) t := fun t ht ↦ by
    have hp : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have hm : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x))
        (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t := by
      have ha : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) + x) 1 t := (hasDerivAt_id t).const_add 1
      have hl : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa [one_div] using ha.log hp
      exact ha.mul hl
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
        ((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t))) t := by
      have ha : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-1) t := (hasDerivAt_id t).const_sub 1
      exact ha.mul (ha.log hm)
    convert hd1.add hd2 using 1
    dsimp only [H']; field_simp [hp, hm]; ring
  have hH'_deriv : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt H' (2 / (1 - t ^ 2)) t := fun t ht ↦ by
    have hp : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have hm : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have h1m : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log hp
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - t)) t :=
      ((hasDerivAt_id t).const_sub 1).log hm
    convert hd1.sub hd2 using 1
    field_simp [hp, hm, h1m]; ring
  have hmem : u ∈ Icc (0 : ℝ) (1 / 2) := ⟨hu0, hu1⟩
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have h2x : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hx2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := fun t ↦ by
    simpa using hasDerivAt_pow 2 t
  constructor
  · let g : ℝ → ℝ := fun t ↦ H t - t ^ 2
    let g' : ℝ → ℝ := fun t ↦ H' t - 2 * t
    have hg'_d : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt g' (2 / (1 - t ^ 2) - 2) t := fun t ht ↦
      (hH'_deriv t ht).sub (h2x t)
    have hg_d : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t := fun t ht ↦
      (hH_deriv t ht).sub (hx2 t)
    have hg'_mono : MonotoneOn g' (Icc (0 : ℝ) (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht ↦ (hg'_d t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg'_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have hti : t ∈ Icc (0 : ℝ) (1 / 2) := interior_subset ht
          rw [(hg'_d t hti).deriv]
          have hden : 0 < 1 - t ^ 2 := by nlinarith [hti.1, hti.2]
          rw [sub_nonneg, le_div_iff₀ hden]; nlinarith [hti.1, hti.2]
    have hg_mono : MonotoneOn g (Icc (0 : ℝ) (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have hti : t ∈ Icc (0 : ℝ) (1 / 2) := interior_subset ht
          rw [(hg_d t hti).deriv]
          simpa [g', H'] using hg'_mono h0mem hti hti.1
    simpa [g, H, sub_nonneg] using hg_mono h0mem hmem hu0
  · let g : ℝ → ℝ := fun t ↦ t ^ 2 + t ^ 4 / 4 - H t
    let g' : ℝ → ℝ := fun t ↦ 2 * t + t ^ 3 - H' t
    have hpoly_d : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2 + x ^ 4 / 4) (2 * t + t ^ 3) t :=
      fun t ↦ by convert (hx2 t).add ((hasDerivAt_pow 4 t).div_const 4) using 1; ring
    have hpoly_d2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ 2 * x + x ^ 3) (2 + 3 * t ^ 2) t :=
      fun t ↦ by convert (h2x t).add (hasDerivAt_pow 3 t) using 1
    have hg'_d : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt g' (2 + 3 * t ^ 2 - 2 / (1 - t ^ 2)) t :=
      fun t ht ↦ (hpoly_d2 t).sub (hH'_deriv t ht)
    have hg_d : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t := fun t ht ↦
      (hpoly_d t).sub (hH_deriv t ht)
    have hg'_mono : MonotoneOn g' (Icc (0 : ℝ) (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht ↦ (hg'_d t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg'_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have hti : t ∈ Icc (0 : ℝ) (1 / 2) := interior_subset ht
          rw [(hg'_d t hti).deriv]
          have hden : 0 < 1 - t ^ 2 := by nlinarith [hti.1, hti.2]
          rw [sub_nonneg, div_le_iff₀ hden]
          nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 3 * t ^ 2 by nlinarith [hti.1, hti.2])]
    have hg_mono : MonotoneOn g (Icc (0 : ℝ) (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have hti : t ∈ Icc (0 : ℝ) (1 / 2) := interior_subset ht
          rw [(hg_d t hti).deriv]
          simpa [g', H'] using hg'_mono h0mem hti hti.1
    simpa [g, H, sub_nonneg] using hg_mono h0mem hmem hu0

private lemma binomial_half_stirling_eq {m j : ℕ} (hm : 4 ≤ m)
    (hj_lo : (m : ℝ) / 2 ≤ (j : ℝ)) (hj_hi : (j : ℝ) ≤ (3 / 4 : ℝ) * (m : ℝ)) :
    let r : ℕ := m - j
    let u : ℝ := (2 * (j : ℝ) - (m : ℝ)) / (m : ℝ)
    (Real.sqrt (2 * π * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) /
      ((Real.sqrt (2 * π * (j : ℝ)) * ((j : ℝ) / Real.exp 1) ^ j) *
        (Real.sqrt (2 * π * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r)) * (1 / 2 : ℝ) ^ m =
    (2 / Real.sqrt (m : ℝ)) * (Real.sqrt (2 * π))⁻¹ * (Real.sqrt (1 - u ^ 2))⁻¹ *
      Real.exp (-((m : ℝ) / 2) *
        ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u))) := by
  intro r u
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_le_m : j ≤ m := by exact_mod_cast (show (j : ℝ) ≤ (m : ℝ) by linarith)
  have hr_cast : (r : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hj_le_m
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have h1pu : 1 + u = 2 * (j : ℝ) / (m : ℝ) := by dsimp only [u]; field_simp [hm_pos.ne']; ring
  have h1mu : 1 - u = 2 * (r : ℝ) / (m : ℝ) := by
    dsimp only [u]; rw [hr_cast]; field_simp [hm_pos.ne']; ring
  have h1mu2_pos : 0 < 1 - u ^ 2 := by
    have : 0 ≤ u := div_nonneg (by linarith) hm_pos.le
    have : u ≤ 1 / 2 := (div_le_iff₀ hm_pos).mpr (by linarith)
    nlinarith
  have hpow_part :
      (((m : ℝ) / Real.exp 1) ^ m /
        (((j : ℝ) / Real.exp 1) ^ j * ((r : ℝ) / Real.exp 1) ^ r)) * (1 / 2 : ℝ) ^ m =
      Real.exp (-((m : ℝ) / 2) *
        ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u))) := by
    rw [← Real.exp_log (by positivity : 0 < (((m : ℝ) / Real.exp 1) ^ m /
      (((j : ℝ) / Real.exp 1) ^ j * ((r : ℝ) / Real.exp 1) ^ r)) * (1 / 2 : ℝ) ^ m)]
    congr 1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_div hm_pos.ne' (Real.exp_pos 1).ne',
      Real.log_div hj_pos.ne' (Real.exp_pos 1).ne', Real.log_div hr_pos.ne' (Real.exp_pos 1).ne',
      Real.log_exp, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
    rw [show (1 + u) * Real.log (1 + u) =
        (2 * (j : ℝ) / (m : ℝ)) * (Real.log 2 + Real.log (j : ℝ) - Real.log (m : ℝ)) by
      rw [h1pu, Real.log_div (by positivity) hm_pos.ne', Real.log_mul two_ne_zero hj_pos.ne'],
      show (1 - u) * Real.log (1 - u) =
        (2 * (r : ℝ) / (m : ℝ)) * (Real.log 2 + Real.log (r : ℝ) - Real.log (m : ℝ)) by
      rw [h1mu, Real.log_div (by positivity) hm_pos.ne', Real.log_mul two_ne_zero hr_pos.ne']]
    have hjm : (j : ℝ) + (r : ℝ) = (m : ℝ) := by linarith
    field_simp [hm_pos.ne']; rw [← hjm]; ring
  have hsqrt_part :
      Real.sqrt (2 * π * (m : ℝ)) /
        (Real.sqrt (2 * π * (j : ℝ)) * Real.sqrt (2 * π * (r : ℝ))) =
      (2 / Real.sqrt (m : ℝ)) * (Real.sqrt (2 * π))⁻¹ * (Real.sqrt (1 - u ^ 2))⁻¹ := by
    have hjr : (j : ℝ) * (r : ℝ) = (m : ℝ) ^ 2 / 4 * (1 - u ^ 2) := by
      have h1 : (1 + u) * (1 - u) = 1 - u ^ 2 := by ring
      rw [h1pu, h1mu] at h1; field_simp [hm_pos.ne'] at h1 ⊢; linarith
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity),
      show 2 * π * (m : ℝ) / (2 * π * (j : ℝ) * (2 * π * (r : ℝ))) =
        (2 / Real.sqrt (m : ℝ)) ^ 2 * ((2 * π)⁻¹ * (1 - u ^ 2)⁻¹) by
          rw [div_pow, Real.sq_sqrt hm_pos.le,
            show 2 * π * (j : ℝ) * (2 * π * (r : ℝ)) = 4 * π ^ 2 * ((j : ℝ) * (r : ℝ)) by ring,
            hjr]
          field_simp [hm_pos.ne', Real.pi_pos.ne', h1mu2_pos.ne'],
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_inv, mul_assoc]
  calc (Real.sqrt (2 * π * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) /
        ((Real.sqrt (2 * π * (j : ℝ)) * ((j : ℝ) / Real.exp 1) ^ j) *
          (Real.sqrt (2 * π * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r)) * (1 / 2 : ℝ) ^ m
      = (Real.sqrt (2 * π * (m : ℝ)) /
          (Real.sqrt (2 * π * (j : ℝ)) * Real.sqrt (2 * π * (r : ℝ)))) *
        ((((m : ℝ) / Real.exp 1) ^ m /
          (((j : ℝ) / Real.exp 1) ^ j * ((r : ℝ) / Real.exp 1) ^ r)) * (1 / 2 : ℝ) ^ m) := by ring
    _ = _ := by rw [hsqrt_part, hpow_part]

private lemma binomial_half_pmf_bounds {m j : ℕ} (hm : 4 ≤ m)
    (hj_lo : (m : ℝ) / 2 ≤ (j : ℝ)) (hj_hi : (j : ℝ) ≤ (3 / 4 : ℝ) * (m : ℝ)) :
    let x : ℝ := (2 * (j : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ)
    (2 / Real.sqrt (m : ℝ)) * gaussianPDFReal 0 1 x *
        Real.exp (-(1 / (m : ℝ)) - x ^ 4 / (8 * (m : ℝ))) ≤
      Bin(m, halfUnit).real {j} ∧
    Bin(m, halfUnit).real {j} ≤
      (2 / Real.sqrt (m : ℝ)) * gaussianPDFReal 0 1 x *
        Real.exp ((1 + x ^ 2) / (m : ℝ)) := by
  intro x
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hj_le_m : j ≤ m := by exact_mod_cast (show (j : ℝ) ≤ (m : ℝ) by linarith)
  let r : ℕ := m - j
  have hr_cast : (r : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hj_le_m
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hj1 : 1 ≤ j := by exact_mod_cast (show (1 : ℝ) ≤ (j : ℝ) by linarith)
  have hr1 : 1 ≤ r := by exact_mod_cast (show (1 : ℝ) ≤ (r : ℝ) by linarith)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let u : ℝ := (2 * (j : ℝ) - (m : ℝ)) / (m : ℝ)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hm_pos.le
  have hu1 : u ≤ 1 / 2 := by rw [div_le_iff₀ hm_pos]; linarith
  have hx_sq : x ^ 2 = (m : ℝ) * u ^ 2 := by
    have hx_eq : x = u * Real.sqrt (m : ℝ) := by
      dsimp only [x, u]; field_simp [hm_pos.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hm_pos.le]; ring
    rw [hx_eq, mul_pow, Real.sq_sqrt hm_pos.le]; ring
  have h1mu2_pos : 0 < 1 - u ^ 2 := by nlinarith
  have hmain_eq := binomial_half_stirling_eq hm hj_lo hj_hi
  have hchoose : Bin(m, halfUnit).real {j} =
      ((m.factorial : ℝ) / ((j.factorial : ℝ) * (r.factorial : ℝ))) * (1 / 2 : ℝ) ^ m := by
    rw [binomial_half_real_singleton]
    have hcr : (m.choose j : ℝ) * (j.factorial : ℝ) * (r.factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj_le_m
    congr 1; rw [eq_div_iff (by positivity)]; linarith
  have hpdf : gaussianPDFReal 0 1 x = (Real.sqrt (2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    simp [gaussianPDFReal]
  have hent := binary_entropy_bounds hu0 hu1
  have hst_m_lo := Stirling.le_factorial_stirling m
  have hst_j_lo := Stirling.le_factorial_stirling j
  have hst_r_lo := Stirling.le_factorial_stirling r
  have hst_m_hi := factorial_le_stirling_exp (by omega : 1 ≤ m)
  have hst_j_hi := factorial_le_stirling_exp hj1
  have hst_r_hi := factorial_le_stirling_exp hr1
  constructor
  · have hratio_lo :
        (Real.sqrt (2 * π * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) /
          ((Real.sqrt (2 * π * (j : ℝ)) * ((j : ℝ) / Real.exp 1) ^ j) *
            (Real.sqrt (2 * π * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r)) * (1 / 2 : ℝ) ^ m *
          Real.exp (-(1 / (12 * (j : ℝ)) + 1 / (12 * (r : ℝ)))) ≤
        Bin(m, halfUnit).real {j} := by
      rw [hchoose]
      have hden_hi : (j.factorial : ℝ) * (r.factorial : ℝ) ≤
          (Real.sqrt (2 * π * (j : ℝ)) * ((j : ℝ) / Real.exp 1) ^ j) *
            (Real.sqrt (2 * π * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r) *
            Real.exp (1 / (12 * (j : ℝ)) + 1 / (12 * (r : ℝ))) := by
        rw [Real.exp_add]
        exact (mul_le_mul hst_j_hi hst_r_hi (by positivity) (by positivity)).trans_eq (by ring)
      have h1 := div_le_div₀ (by positivity) hst_m_lo (by positivity) hden_hi
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m))
      rw [Real.exp_neg]; simp only [div_eq_mul_inv, mul_inv]; ring
    refine le_trans ?_ hratio_lo
    rw [hmain_eq, hpdf]
    have hsqrt_ge1 : 1 ≤ (Real.sqrt (1 - u ^ 2))⁻¹ :=
      (one_le_inv₀ (Real.sqrt_pos.mpr h1mu2_pos)).mpr (Real.sqrt_le_one.mpr (by nlinarith))
    have herr_le : 1 / (12 * (j : ℝ)) + 1 / (12 * (r : ℝ)) ≤ 1 / (m : ℝ) := by
      have h1 : 1 / (12 * (j : ℝ)) ≤ 1 / (3 * (m : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : 1 / (12 * (r : ℝ)) ≤ 1 / (3 * (m : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h3 : 2 / (3 * (m : ℝ)) ≤ 1 / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith
      linarith [show 1 / (3 * (m : ℝ)) + 1 / (3 * (m : ℝ)) = 2 / (3 * (m : ℝ)) by ring]
    have hexp_le : Real.exp (-x ^ 2 / 2) * Real.exp (-(1 / (m : ℝ)) - x ^ 4 / (8 * (m : ℝ))) ≤
        Real.exp (-((m : ℝ) / 2) * ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u))) *
          Real.exp (-(1 / (12 * (j : ℝ)) + 1 / (12 * (r : ℝ)))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hu4 : (m : ℝ) / 2 * (u ^ 2 + u ^ 4 / 4) = x ^ 2 / 2 + x ^ 4 / (8 * (m : ℝ)) := by
        have hx4 : x ^ 4 = (m : ℝ) ^ 2 * u ^ 4 := by
          rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx_sq]; ring
        rw [hx_sq, hx4]; field_simp [hm_pos.ne']; ring
      have hmul : (m : ℝ) / 2 * ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) ≤
          x ^ 2 / 2 + x ^ 4 / (8 * (m : ℝ)) := by
        rw [← hu4]; exact mul_le_mul_of_nonneg_left hent.2 (by positivity)
      linarith
    calc (2 / Real.sqrt (m : ℝ)) * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)) *
            Real.exp (-(1 / (m : ℝ)) - x ^ 4 / (8 * (m : ℝ)))
        = (2 / Real.sqrt (m : ℝ)) * (Real.sqrt (2 * π))⁻¹ * 1 *
            (Real.exp (-x ^ 2 / 2) * Real.exp (-(1 / (m : ℝ)) - x ^ 4 / (8 * (m : ℝ)))) := by ring
      _ ≤ (2 / Real.sqrt (m : ℝ)) * (Real.sqrt (2 * π))⁻¹ * (Real.sqrt (1 - u ^ 2))⁻¹ *
            (Real.exp (-((m : ℝ) / 2) *
                ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u))) *
              Real.exp (-(1 / (12 * (j : ℝ)) + 1 / (12 * (r : ℝ))))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_ge1 (by positivity)) hexp_le
            (by positivity) (by positivity)
      _ = _ := by ring
  · have hratio_hi : Bin(m, halfUnit).real {j} ≤
        (Real.sqrt (2 * π * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) /
          ((Real.sqrt (2 * π * (j : ℝ)) * ((j : ℝ) / Real.exp 1) ^ j) *
            (Real.sqrt (2 * π * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r)) * (1 / 2 : ℝ) ^ m *
          Real.exp (1 / (12 * (m : ℝ))) := by
      rw [hchoose]
      have hden_lo := mul_le_mul hst_j_lo hst_r_lo (by positivity) (by positivity)
      have h1 := div_le_div₀ (by positivity) hst_m_hi (by positivity) hden_lo
      exact (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m)).trans_eq
        (by ring)
    refine hratio_hi.trans ?_
    rw [hmain_eq, hpdf]
    have hsqrt_le : (Real.sqrt (1 - u ^ 2))⁻¹ ≤ Real.exp (u ^ 2) := by
      rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr h1mu2_pos)]
      have hsq : 1 ≤ (1 - u ^ 2) * Real.exp (2 * u ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * u ^ 2)) h1mu2_pos.le
        have h12u : 0 ≤ u ^ 2 * (1 - 2 * u ^ 2) :=
          mul_nonneg (sq_nonneg u) (by nlinarith [hu0, hu1])
        linarith [show (1 - u ^ 2) * (2 * u ^ 2 + 1) = 1 + u ^ 2 * (1 - 2 * u ^ 2) by ring]
      have := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_one, Real.sqrt_mul h1mu2_pos.le,
        show Real.sqrt (Real.exp (2 * u ^ 2)) = Real.exp (u ^ 2) by
          rw [show 2 * u ^ 2 = u ^ 2 + u ^ 2 by ring, Real.exp_add, ← sq,
            Real.sqrt_sq (Real.exp_pos _).le]] at this
      linarith
    have h12 : 1 / (12 * (m : ℝ)) ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le hm_pos (by linarith)
    have hexp_hi :
        (Real.sqrt (1 - u ^ 2))⁻¹ *
          Real.exp (-((m : ℝ) / 2) * ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u))) *
          Real.exp (1 / (12 * (m : ℝ))) ≤
        Real.exp (-x ^ 2 / 2) * Real.exp ((1 + x ^ 2) / (m : ℝ)) := by
      calc (Real.sqrt (1 - u ^ 2))⁻¹ *
              Real.exp (-((m : ℝ) / 2) *
                ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u))) *
              Real.exp (1 / (12 * (m : ℝ)))
          ≤ Real.exp (u ^ 2) * Real.exp (-x ^ 2 / 2) * Real.exp (1 / (m : ℝ)) := by
            refine mul_le_mul (mul_le_mul hsqrt_le (Real.exp_le_exp.mpr ?_) (by positivity)
              (by positivity)) (Real.exp_le_exp.mpr h12) (by positivity) (by positivity)
            have := mul_le_mul_of_nonneg_left hent.1 (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)
            rw [hx_sq]; linarith
        _ = Real.exp (-x ^ 2 / 2) * Real.exp ((1 + x ^ 2) / (m : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
            rw [hx_sq]; field_simp [hm_pos.ne']; ring
    calc (2 / Real.sqrt (m : ℝ)) * (Real.sqrt (2 * π))⁻¹ * (Real.sqrt (1 - u ^ 2))⁻¹ *
            Real.exp (-((m : ℝ) / 2) * ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u))) *
            Real.exp (1 / (12 * (m : ℝ)))
        = (2 / Real.sqrt (m : ℝ)) * (Real.sqrt (2 * π))⁻¹ *
            ((Real.sqrt (1 - u ^ 2))⁻¹ *
              Real.exp (-((m : ℝ) / 2) *
                ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u))) *
              Real.exp (1 / (12 * (m : ℝ)))) := by ring
      _ ≤ (2 / Real.sqrt (m : ℝ)) * (Real.sqrt (2 * π))⁻¹ *
            (Real.exp (-x ^ 2 / 2) * Real.exp ((1 + x ^ 2) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_hi (by positivity)
      _ = _ := by ring

end StirlingAndEntropy

/-! ### Tusnády's quadratic quantile coupling bound -/

section TusnadyBound

private lemma measureReal_coe_finset {μ : Measure ℕ} [IsFiniteMeasure μ] (s : Finset ℕ) :
    μ.real (s : Set ℕ) = ∑ j ∈ s, μ.real {j} := by
  have hunion : (s : Set ℕ) = ⋃ j ∈ s, ({j} : Set ℕ) := by ext k; simp
  rw [hunion, measureReal_def, measure_biUnion_finset
    (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij) (fun _ _ ↦ .of_discrete),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rfl

private lemma sqrt_two_pi_mul_lt_exp_div {m : ℕ} (hm : 512 ≤ m) :
    Real.sqrt (2 * π * (m : ℝ)) < Real.exp ((m : ℝ) / 32) := by
  have hm_r : (512 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi : π < 4 := Real.pi_lt_four
  have hsqrt : Real.sqrt (2 * π * (m : ℝ)) < (m : ℝ) / 8 := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  have hexp : (m : ℝ) / 8 ≤ Real.exp ((m : ℝ) / 32) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / 32) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum; nlinarith
  exact hsqrt.trans_le hexp

private lemma gaussian_tail_le_exp {t : ℝ} (ht : 0 ≤ t) :
    1 - cdf (gaussianReal 0 1) t ≤ Real.exp (-t ^ 2 / 2) := by
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
  have h := measure_ge_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 1) t ht
    (integrable_exp_mul_gaussianReal t)
  have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul] at hm
  rw [hm, ← Real.exp_add] at h
  have hle : (gaussianReal 0 1).real (Ioi t) ≤ (gaussianReal 0 1).real {x : ℝ | t ≤ x} :=
    measureReal_mono fun _ hx ↦ le_of_lt hx
  refine hle.trans (h.trans_eq ?_); congr 1; ring

private lemma cdf_sub_cdf_ge_mul_pdf {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * gaussianPDFReal 0 1 b ≤ cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a := by
  have hdiff : cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a =
      ∫ t in a..b, gaussianPDFReal 0 1 t := by
    rw [TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 a b,
      TauCeti.Probability.cdf_gaussianReal_zero_one,
      TauCeti.Probability.cdf_gaussianReal_zero_one]
    simp only [sub_zero, NNReal.coe_one, mul_one]; ring
  rw [hdiff]
  have hmono : ∀ t ∈ Icc a b, gaussianPDFReal 0 1 b ≤ gaussianPDFReal 0 1 t := fun t ht ↦ by
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [ha, ht.1, ht.2]
  have hcont : Continuous (gaussianPDFReal 0 1) := by simp only [gaussianPDFReal_def]; fun_prop
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := volume))
      (hcont.intervalIntegrable a b) hmono

private lemma integral_gaussianPDFReal_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a ≤ (b - a) * gaussianPDFReal 0 1 a := by
  have hdiff : cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a =
      ∫ t in a..b, gaussianPDFReal 0 1 t := by
    rw [TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 a b,
      TauCeti.Probability.cdf_gaussianReal_zero_one,
      TauCeti.Probability.cdf_gaussianReal_zero_one]
    simp only [sub_zero, NNReal.coe_one, mul_one]; ring
  rw [hdiff]
  have hmono : ∀ t ∈ Icc a b, gaussianPDFReal 0 1 t ≤ gaussianPDFReal 0 1 a := fun t ht ↦ by
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [ha, ht.1, ht.2]
  have hcont : Continuous (gaussianPDFReal 0 1) := by simp only [gaussianPDFReal_def]; fun_prop
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable a b)
      (intervalIntegrable_const (μ := volume)) hmono

private lemma dyadicSplit_le_central {m : ℕ} (hm : 512 ≤ m) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ Real.sqrt (m : ℝ) / 8) :
    (dyadicSplit m z : ℝ) ≤ (m : ℝ) / 2 + Real.sqrt (m : ℝ) / 2 * z + 6 := by
  have hm_r : (512 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  let k_hi : ℕ := ⌊(m : ℝ) / 2 + Real.sqrt (m : ℝ) / 2 * z + 6⌋₊
  have hk_hi_le : (k_hi : ℝ) ≤ (m : ℝ) / 2 + Real.sqrt (m : ℝ) / 2 * z + 6 :=
    Nat.floor_le (by positivity)
  have hk_hi_gt : (m : ℝ) / 2 + Real.sqrt (m : ℝ) / 2 * z + 5 < (k_hi : ℝ) := by
    have := Nat.lt_floor_add_one ((m : ℝ) / 2 + Real.sqrt (m : ℝ) / 2 * z + 6); linarith
  let j_max : ℕ := ⌊(3 / 4 : ℝ) * (m : ℝ)⌋₊
  have hj_max_le : (j_max : ℝ) ≤ (3 / 4 : ℝ) * (m : ℝ) := Nat.floor_le (by positivity)
  have hj_max_gt : (3 / 4 : ℝ) * (m : ℝ) - 1 < (j_max : ℝ) := by
    have := Nat.lt_floor_add_one ((3 / 4 : ℝ) * (m : ℝ)); linarith
  have hk_lt_jmax : k_hi < j_max := by
    have hsq : Real.sqrt (m : ℝ) * z ≤ (m : ℝ) / 8 :=
      (mul_le_mul_of_nonneg_left hz1 hsqrt_pos.le).trans_eq
        (by rw [mul_div_assoc', Real.mul_self_sqrt hm_pos.le])
    exact_mod_cast (show (k_hi : ℝ) < (j_max : ℝ) by linarith)
  have hk_le_m : k_hi ≤ m := by
    have hkj : (k_hi : ℝ) < (j_max : ℝ) := Nat.cast_lt.mpr hk_lt_jmax
    exact_mod_cast (show (k_hi : ℝ) ≤ (m : ℝ) by linarith)
  suffices hsplit : dyadicSplit m z ≤ k_hi by exact (Nat.cast_le.mpr hsplit).trans hk_hi_le
  rw [dyadicSplit_le_iff hk_le_m]
  have hcompl : 1 - fairBinomCdf m k_hi = Bin(m, halfUnit).real {j : ℕ | k_hi < j} := by
    rw [fairBinomCdf_def, ← probReal_compl_eq_one_sub .of_discrete]
    congr 1; ext j; simp
  suffices htail : Bin(m, halfUnit).real {j : ℕ | k_hi < j} ≤ 1 - cdf (gaussianReal 0 1) z by
    linarith
  have hsub_union : {j : ℕ | k_hi < j} ⊆
      ((Finset.Ioc k_hi j_max : Finset ℕ) : Set ℕ) ∪
        {j : ℕ | (3 / 4 : ℝ) * (m : ℝ) ≤ (j : ℝ)} := by
    intro j hj
    simp only [mem_ofPred_eq, mem_union, Finset.mem_coe, Finset.mem_Ioc] at hj ⊢
    by_cases hjm : j ≤ j_max
    · exact Or.inl ⟨hj, hjm⟩
    · right
      have h1 : (j_max : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (not_le.mp hjm)
      linarith
  have hmeas_mid : Bin(m, halfUnit).real ((Finset.Ioc k_hi j_max : Finset ℕ) : Set ℕ) ≤
      1 - cdf (gaussianReal 0 1) (z + 1 / Real.sqrt (m : ℝ)) := by
    rw [measureReal_coe_finset]
    let x : ℕ → ℝ := fun j ↦ (2 * (j : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ)
    let s : ℕ → ℝ := fun j ↦ x j - 6 / Real.sqrt (m : ℝ)
    have hstep : ∀ j ∈ Finset.Ioc k_hi j_max,
        Bin(m, halfUnit).real {j} ≤
          cdf (gaussianReal 0 1) (s j) -
            cdf (gaussianReal 0 1) (s j - 2 / Real.sqrt (m : ℝ)) := by
      intro j hj
      have hj_lo_n : k_hi < j := (Finset.mem_Ioc.mp hj).1
      have hj_hi_n : j ≤ j_max := (Finset.mem_Ioc.mp hj).2
      have hj_lo : (m : ℝ) / 2 ≤ (j : ℝ) := by
        have : (k_hi : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hj_lo_n
        linarith [mul_nonneg hsqrt_pos.le hz0]
      have hj_hi : (j : ℝ) ≤ (3 / 4 : ℝ) * (m : ℝ) :=
        (Nat.cast_le.mpr hj_hi_n).trans hj_max_le
      have hpmf := (binomial_half_pmf_bounds (by omega : 4 ≤ m) hj_lo hj_hi).2
      have hxj_gt : z + 10 / Real.sqrt (m : ℝ) < x j := by
        have h1 : (m : ℝ) / 2 + Real.sqrt (m : ℝ) / 2 * z + 5 < (j : ℝ) :=
          hk_hi_gt.trans (Nat.cast_lt.mpr hj_lo_n)
        dsimp only [x]; rw [lt_div_iff₀ hsqrt_pos]
        field_simp [hsqrt_pos.ne'] at h1 ⊢
        nlinarith [Real.sq_sqrt hm_pos.le]
      have hxj_le : x j ≤ Real.sqrt (m : ℝ) / 2 := by
        dsimp only [x]
        rw [div_le_iff₀ hsqrt_pos, div_mul_eq_mul_div, Real.mul_self_sqrt hm_pos.le]
        linarith
      have hexp_cmp : gaussianPDFReal 0 1 (x j) * Real.exp ((1 + x j ^ 2) / (m : ℝ)) ≤
          gaussianPDFReal 0 1 (s j) := by
        simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h19 : 19 + x j ^ 2 ≤ 6 * x j * Real.sqrt (m : ℝ) := by
          have hmul10 : 10 ≤ x j * Real.sqrt (m : ℝ) :=
            (div_le_iff₀ hsqrt_pos).mp (by linarith : 10 / Real.sqrt (m : ℝ) ≤ x j)
          nlinarith
        dsimp only [s]
        have hdiff : -(x j) ^ 2 / 2 + (1 + x j ^ 2) / (m : ℝ) -
            (-(x j - 6 / Real.sqrt (m : ℝ)) ^ 2 / 2) =
            (19 + x j ^ 2 - 6 * x j * Real.sqrt (m : ℝ)) / (m : ℝ) := by
          have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
          have hcube : Real.sqrt (m : ℝ) ^ 3 = (m : ℝ) * Real.sqrt (m : ℝ) := by rw [pow_succ, hsq]
          field_simp [hm_pos.ne', hsqrt_pos.ne']; ring_nf; simp only [hsq, hcube]; ring
        have hle0 : (19 + x j ^ 2 - 6 * x j * Real.sqrt (m : ℝ)) / (m : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hm_pos.le
        linarith
      have hriem : (2 / Real.sqrt (m : ℝ)) * gaussianPDFReal 0 1 (s j) ≤
          cdf (gaussianReal 0 1) (s j) -
            cdf (gaussianReal 0 1) (s j - 2 / Real.sqrt (m : ℝ)) := by
        have ha : 0 ≤ s j - 2 / Real.sqrt (m : ℝ) := by
          dsimp only [s]
          have h2 : (0 : ℝ) < 2 / Real.sqrt (m : ℝ) := by positivity
          have h10 : 6 / Real.sqrt (m : ℝ) + 2 / Real.sqrt (m : ℝ) + 2 / Real.sqrt (m : ℝ) =
              10 / Real.sqrt (m : ℝ) := by ring
          linarith
        simpa only [sub_sub_cancel] using
          cdf_sub_cdf_ge_mul_pdf ha (sub_le_self (s j) (by positivity))
      exact hpmf.trans (by
        rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hexp_cmp (by positivity)).trans hriem)
    have htel : ∑ j ∈ Finset.Ioc k_hi j_max,
        (cdf (gaussianReal 0 1) (s j) -
          cdf (gaussianReal 0 1) (s j - 2 / Real.sqrt (m : ℝ))) =
        cdf (gaussianReal 0 1) (s j_max) - cdf (gaussianReal 0 1) (s k_hi) := by
      have hs_step : ∀ j : ℕ, s (j + 1) - 2 / Real.sqrt (m : ℝ) = s j := fun j ↦ by
        dsimp only [s, x]; push_cast; field_simp [hsqrt_pos.ne']; ring
      have hreidx : ∑ j ∈ Finset.Ioc k_hi j_max,
          (cdf (gaussianReal 0 1) (s j) -
            cdf (gaussianReal 0 1) (s j - 2 / Real.sqrt (m : ℝ))) =
          ∑ i ∈ Finset.range (j_max - k_hi),
            (cdf (gaussianReal 0 1) (s (k_hi + (i + 1))) -
              cdf (gaussianReal 0 1) (s (k_hi + i))) := by
        refine Finset.sum_bij (fun j _ ↦ j - (k_hi + 1)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ioc] at hj; simp only [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ioc] at hj₁ hj₂; omega
        · intro i hi; simp only [Finset.mem_range] at hi
          exact ⟨k_hi + (i + 1), Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Ioc] at hj
          have hjk : k_hi + (j - (k_hi + 1) + 1) = j := by omega
          rw [hjk, ← hs_step (k_hi + (j - (k_hi + 1))), Nat.add_assoc, hjk]
      rw [hreidx, Finset.sum_range_sub (fun i ↦ cdf (gaussianReal 0 1) (s (k_hi + i)))]
      simp only [add_zero, Nat.add_sub_of_le hk_lt_jmax.le]
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [htel]
    have hsk_ge : z + 1 / Real.sqrt (m : ℝ) ≤ s k_hi := by
      dsimp only [s, x]
      have h1 : z * Real.sqrt (m : ℝ) + 10 < 2 * (k_hi : ℝ) - (m : ℝ) := by linarith
      have : z + 7 / Real.sqrt (m : ℝ) ≤ (2 * (k_hi : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ) := by
        rw [le_div_iff₀ hsqrt_pos]
        have : (z + 7 / Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) = z * Real.sqrt (m : ℝ) + 7 := by
          field_simp [hsqrt_pos.ne']
        linarith
      linarith [show 7 / Real.sqrt (m : ℝ) - 6 / Real.sqrt (m : ℝ) = 1 / Real.sqrt (m : ℝ) by ring]
    linarith [cdf_le_one (gaussianReal 0 1) (s j_max), monotone_cdf (gaussianReal 0 1) hsk_ge]
  have hmeas_far : Bin(m, halfUnit).real {j : ℕ | (3 / 4 : ℝ) * (m : ℝ) ≤ (j : ℝ)} ≤
      Real.exp (-(m : ℝ) / 24) := by
    have hch := binomial_real_ge_one_add_mul_le_exp_div_three m halfUnit
      (δ := 1 / 2) (by norm_num) (by norm_num)
    simp only [coe_halfUnit] at hch
    have hset : {j : ℕ | (3 / 4 : ℝ) * (m : ℝ) ≤ (j : ℝ)} =
        {j : ℕ | (1 + 1 / 2) * (1 / 2 * (m : ℝ)) ≤ (j : ℝ)} := by
      ext j; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
    have hexp : -(1 / 2 * (m : ℝ)) * (1 / 2 : ℝ) ^ 2 / 3 = -(m : ℝ) / 24 := by ring
    rwa [← hset, hexp] at hch
  have hgap : Real.exp (-(m : ℝ) / 24) ≤
      cdf (gaussianReal 0 1) (z + 1 / Real.sqrt (m : ℝ)) - cdf (gaussianReal 0 1) z := by
    have h1 := cdf_sub_cdf_ge_mul_pdf hz0
      (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (m : ℝ)))
    rw [add_sub_cancel_left] at h1
    refine le_trans ?_ h1
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    have hz_add : z + 1 / Real.sqrt (m : ℝ) ≤ Real.sqrt (m : ℝ) / 7 := by
      have hinv : 1 / Real.sqrt (m : ℝ) ≤ Real.sqrt (m : ℝ) / 256 := by
        rw [div_le_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 256), Real.mul_self_sqrt hm_pos.le]
        linarith
      linarith
    have hsq_le : (z + 1 / Real.sqrt (m : ℝ)) ^ 2 / 2 ≤ (m : ℝ) / 98 := by
      have h2 := pow_le_pow_left₀ (by positivity) hz_add 2
      rw [div_pow, Real.sq_sqrt hm_pos.le] at h2; linarith
    have hprod : Real.sqrt (2 * π * (m : ℝ)) = Real.sqrt (m : ℝ) * Real.sqrt (2 * π) := by
      rw [← Real.sqrt_mul hm_pos.le]; congr 1; ring
    rw [show 1 / Real.sqrt (m : ℝ) *
          ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(z + 1 / Real.sqrt (m : ℝ)) ^ 2 / 2)) =
        Real.exp (-(z + 1 / Real.sqrt (m : ℝ)) ^ 2 / 2) / Real.sqrt (2 * π * (m : ℝ)) by
      rw [hprod]; ring, le_div_iff₀ (by positivity)]
    calc Real.exp (-(m : ℝ) / 24) * Real.sqrt (2 * π * (m : ℝ))
        ≤ Real.exp (-(m : ℝ) / 24) * Real.exp ((m : ℝ) / 32) :=
          mul_le_mul_of_nonneg_left (sqrt_two_pi_mul_lt_exp_div hm).le (Real.exp_pos _).le
      _ = Real.exp (-(m : ℝ) / 96) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(m : ℝ) / 98) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (-(z + 1 / Real.sqrt (m : ℝ)) ^ 2 / 2) := Real.exp_le_exp.mpr (by linarith)
  calc Bin(m, halfUnit).real {j : ℕ | k_hi < j}
      ≤ Bin(m, halfUnit).real ((Finset.Ioc k_hi j_max : Finset ℕ) : Set ℕ) +
          Bin(m, halfUnit).real {j : ℕ | (3 / 4 : ℝ) * (m : ℝ) ≤ (j : ℝ)} :=
        (measureReal_mono hsub_union).trans (measureReal_union_le _ _)
    _ ≤ (1 - cdf (gaussianReal 0 1) (z + 1 / Real.sqrt (m : ℝ))) + Real.exp (-(m : ℝ) / 24) :=
        add_le_add hmeas_mid hmeas_far
    _ ≤ 1 - cdf (gaussianReal 0 1) z := by linarith

private lemma le_dyadicSplit_central_step {m j : ℕ} (hm : 512 ≤ m)
    (hj_lo : (m : ℝ) / 2 ≤ (j : ℝ)) (hj_hi : (j : ℝ) ≤ (3 / 4 : ℝ) * (m : ℝ)) :
    let x : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ)
    let s : ℝ → ℝ := fun t ↦ t + 6 / Real.sqrt (m : ℝ) + t ^ 3 / (m : ℝ)
    cdf (gaussianReal 0 1) (s (x (j + 1))) - cdf (gaussianReal 0 1) (s (x j)) ≤
      Bin(m, halfUnit).real {j} := by
  intro x s
  have hm_r : (512 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsq_m : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hpmf := (binomial_half_pmf_bounds (by omega : 4 ≤ m) hj_lo hj_hi).1
  have hxj0 : 0 ≤ x j := div_nonneg (by linarith) hsqrt_pos.le
  have hh_eq : x (j + 1) = x j + 2 / Real.sqrt (m : ℝ) := by
    dsimp only [x]; push_cast; field_simp [hsqrt_pos.ne']; ring
  have hs_inc : s (x (j + 1)) - s (x j) ≤
      (2 / Real.sqrt (m : ℝ)) * Real.exp ((5 * x j ^ 2 + 3) / (m : ℝ)) := by
    let h : ℝ := 2 / Real.sqrt (m : ℝ)
    have hh_sq_le : h ^ 2 ≤ 1 := by
      rw [show h ^ 2 = 4 / (m : ℝ) by dsimp only [h]; rw [div_pow, hsq_m]; norm_num,
        div_le_one hm_pos]; linarith
    have hdiff : s (x (j + 1)) - s (x j) =
        h * (1 + (3 * x j ^ 2 + 3 * x j * h + h ^ 2) / (m : ℝ)) := by
      rw [hh_eq]; dsimp only [s, h]; ring
    rw [hdiff]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hlin : (3 * x j ^ 2 + 3 * x j * h + h ^ 2) / (m : ℝ) ≤
        (5 * x j ^ 2 + 3) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (x j - h)]) hm_pos.le
    linarith [Real.add_one_le_exp ((5 * x j ^ 2 + 3) / (m : ℝ))]
  have hs_mono : s (x j) ≤ s (x (j + 1)) := by
    rw [hh_eq]; dsimp only [s]
    have h2 : x j ^ 3 / (m : ℝ) ≤ (x j + 2 / Real.sqrt (m : ℝ)) ^ 3 / (m : ℝ) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hxj0 (le_add_of_nonneg_right (by positivity)) 3) hm_pos.le
    linarith [show (0 : ℝ) < 2 / Real.sqrt (m : ℝ) by positivity]
  have hint_le := integral_gaussianPDFReal_le_of_nonneg
    (by dsimp only [s]; positivity : 0 ≤ s (x j)) hs_mono
  refine (hint_le.trans (mul_le_mul_of_nonneg_right hs_inc
    (gaussianPDFReal_nonneg 0 1 _))).trans (le_trans ?_ hpmf)
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  have hrearr :
      (2 / Real.sqrt (m : ℝ)) * Real.exp ((5 * x j ^ 2 + 3) / (m : ℝ)) *
        ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(s (x j)) ^ 2 / 2)) =
      (2 / Real.sqrt (m : ℝ)) * (Real.sqrt (2 * π))⁻¹ *
        Real.exp ((5 * x j ^ 2 + 3) / (m : ℝ) - (s (x j)) ^ 2 / 2) := by
    rw [show -(s (x j)) ^ 2 / 2 = -((s (x j)) ^ 2 / 2) by ring, Real.exp_neg, Real.exp_sub]; ring
  have hrearr2 :
      (2 / Real.sqrt (m : ℝ)) * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(x j) ^ 2 / 2)) *
        Real.exp (-(1 / (m : ℝ)) - x j ^ 4 / (8 * (m : ℝ))) =
      (2 / Real.sqrt (m : ℝ)) * (Real.sqrt (2 * π))⁻¹ *
        Real.exp (-(x j) ^ 2 / 2 - 1 / (m : ℝ) - x j ^ 4 / (8 * (m : ℝ))) := by
    rw [show (2 / Real.sqrt (m : ℝ)) * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(x j) ^ 2 / 2)) *
          Real.exp (-(1 / (m : ℝ)) - x j ^ 4 / (8 * (m : ℝ))) =
        (2 / Real.sqrt (m : ℝ)) * (Real.sqrt (2 * π))⁻¹ *
          (Real.exp (-(x j) ^ 2 / 2) * Real.exp (-(1 / (m : ℝ)) - x j ^ 4 / (8 * (m : ℝ)))) by
      ring, ← Real.exp_add]
    congr 2; ring
  rw [hrearr, hrearr2]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  dsimp only [s]
  generalize x j = u at hxj0 ⊢
  let δ : ℝ := 6 / Real.sqrt (m : ℝ) + u ^ 3 / (m : ℝ)
  have hsq_exp : -(u + 6 / Real.sqrt (m : ℝ) + u ^ 3 / (m : ℝ)) ^ 2 / 2 =
      -(u ^ 2 / 2) - u * δ - δ ^ 2 / 2 := by dsimp only [δ]; ring
  have hδ_lb : 18 / (m : ℝ) + u ^ 4 / (m : ℝ) ≤ u * δ + δ ^ 2 / 2 := by
    have h1 : (6 / Real.sqrt (m : ℝ)) ^ 2 / 2 = 18 / (m : ℝ) := by rw [div_pow, hsq_m]; ring
    have hexp : u * δ + δ ^ 2 / 2 =
        u * (6 / Real.sqrt (m : ℝ)) + u ^ 4 / (m : ℝ) + (6 / Real.sqrt (m : ℝ)) ^ 2 / 2 +
          (6 / Real.sqrt (m : ℝ)) * (u ^ 3 / (m : ℝ)) + (u ^ 3 / (m : ℝ)) ^ 2 / 2 := by
      dsimp only [δ]; ring
    have h3 : 0 ≤ u * (6 / Real.sqrt (m : ℝ)) := by positivity
    have h4 : 0 ≤ (6 / Real.sqrt (m : ℝ)) * (u ^ 3 / (m : ℝ)) := by positivity
    have h5 : 0 ≤ (u ^ 3 / (m : ℝ)) ^ 2 / 2 := by positivity
    linarith
  have hquad : (4 + 5 * u ^ 2 + u ^ 4 / 8) / (m : ℝ) ≤ (18 + u ^ 4) / (m : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    have hsq4 : 0 ≤ (u ^ 2 - 4) ^ 2 := sq_nonneg _
    linarith [show 18 + u ^ 4 - (4 + 5 * u ^ 2 + u ^ 4 / 8) =
      (7 / 8 : ℝ) * (u ^ 2 - 4) ^ 2 + 2 * u ^ 2 by ring, sq_nonneg u]
  have hsplit1 : (5 * u ^ 2 + 3) / (m : ℝ) + 1 / (m : ℝ) + u ^ 4 / (8 * (m : ℝ)) =
      (4 + 5 * u ^ 2 + u ^ 4 / 8) / (m : ℝ) := by field_simp [hm_pos.ne']; ring
  have hsplit2 : 18 / (m : ℝ) + u ^ 4 / (m : ℝ) = (18 + u ^ 4) / (m : ℝ) := by ring
  linarith

private lemma le_dyadicSplit_central {m : ℕ} (hm : 512 ≤ m) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ Real.sqrt (m : ℝ) / 8) :
    (m : ℝ) / 2 + Real.sqrt (m : ℝ) / 2 * z - 6 - z ^ 2 ≤ (dyadicSplit m z : ℝ) := by
  have hm_r : (512 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsq_m : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  let x_lo : ℝ := z - 7 / Real.sqrt (m : ℝ) - z ^ 3 / (m : ℝ)
  have hxlo_eq : Real.sqrt (m : ℝ) / 2 * x_lo =
      Real.sqrt (m : ℝ) / 2 * z - 7 / 2 - z ^ 3 / (2 * Real.sqrt (m : ℝ)) := by
    dsimp only [x_lo]; field_simp [hm_pos.ne', hsqrt_pos.ne']; ring_nf; simp only [hsq_m]; ring
  have hz3_le : z ^ 3 / (2 * Real.sqrt (m : ℝ)) ≤ z ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [show z ^ 3 = z ^ 2 * z by ring]; nlinarith [sq_nonneg z]
  by_cases hxlo_small : x_lo < 2 / Real.sqrt (m : ℝ)
  · have hhalf := div_two_le_dyadicSplit_of_nonneg m hz0
    have hhalf_r : (m : ℝ) / 2 - 1 ≤ ((m / 2 : ℕ) : ℝ) := by
      have hcast : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : m ≤ 2 * (m / 2) + 1)
      linarith
    have hmul : Real.sqrt (m : ℝ) / 2 * x_lo < 1 := by
      have := mul_lt_mul_of_pos_left hxlo_small (half_pos hsqrt_pos)
      rwa [show Real.sqrt (m : ℝ) / 2 * (2 / Real.sqrt (m : ℝ)) = 1 by
        field_simp [hsqrt_pos.ne']] at this
    have hcast : ((m / 2 : ℕ) : ℝ) ≤ (dyadicSplit m z : ℝ) := Nat.cast_le.mpr hhalf
    linarith
  · push Not at hxlo_small
    have hxlo_pos : 0 < x_lo := lt_of_lt_of_le (by positivity) hxlo_small
    let k_lo : ℕ := ⌊(m : ℝ) / 2 + Real.sqrt (m : ℝ) / 2 * x_lo⌋₊
    have hk_lo_le : (k_lo : ℝ) ≤ (m : ℝ) / 2 + Real.sqrt (m : ℝ) / 2 * x_lo :=
      Nat.floor_le (by positivity)
    have hk_lo_gt : (m : ℝ) / 2 + Real.sqrt (m : ℝ) / 2 * x_lo - 1 < (k_lo : ℝ) := by
      have := Nat.lt_floor_add_one ((m : ℝ) / 2 + Real.sqrt (m : ℝ) / 2 * x_lo); linarith
    have hk_ge_half : (m : ℝ) / 2 ≤ (k_lo : ℝ) := by
      have : 1 ≤ Real.sqrt (m : ℝ) / 2 * x_lo := by
        have := mul_le_mul_of_nonneg_left hxlo_small
          (by positivity : (0 : ℝ) ≤ Real.sqrt (m : ℝ) / 2)
        rwa [show Real.sqrt (m : ℝ) / 2 * (2 / Real.sqrt (m : ℝ)) = 1 by
          field_simp [hsqrt_pos.ne']] at this
      linarith
    have hk_pos : 1 ≤ k_lo := by
      have : (1 : ℝ) ≤ (k_lo : ℝ) := by linarith
      exact_mod_cast this
    let j_max : ℕ := ⌊(3 / 4 : ℝ) * (m : ℝ)⌋₊
    have hj_max_le : (j_max : ℝ) ≤ (3 / 4 : ℝ) * (m : ℝ) := Nat.floor_le (by positivity)
    have hj_max_gt : (3 / 4 : ℝ) * (m : ℝ) - 1 < (j_max : ℝ) := by
      have := Nat.lt_floor_add_one ((3 / 4 : ℝ) * (m : ℝ)); linarith
    have hxlo_le_z : x_lo ≤ z := by
      have h1 : 0 ≤ 7 / Real.sqrt (m : ℝ) := by positivity
      have h2 : 0 ≤ z ^ 3 / (m : ℝ) := by positivity
      dsimp only [x_lo]; linarith
    have hk_lt_jmax : k_lo < j_max := by
      have hsq : Real.sqrt (m : ℝ) * x_lo ≤ (m : ℝ) / 8 :=
        (mul_le_mul_of_nonneg_left (hxlo_le_z.trans hz1) hsqrt_pos.le).trans_eq
          (by rw [mul_div_assoc', Real.mul_self_sqrt hm_pos.le])
      exact_mod_cast (show (k_lo : ℝ) < (j_max : ℝ) by linarith)
    suffices hsplit : k_lo ≤ dyadicSplit m z by
      have hcast : (k_lo : ℝ) ≤ (dyadicSplit m z : ℝ) := Nat.cast_le.mpr hsplit
      linarith
    have hk_lt_m : k_lo - 1 < m := by
      have hkj : (k_lo : ℝ) < (j_max : ℝ) := Nat.cast_lt.mpr hk_lt_jmax
      have hkm : k_lo ≤ m := by exact_mod_cast (show (k_lo : ℝ) ≤ (m : ℝ) by linarith)
      omega
    rw [show k_lo ≤ dyadicSplit m z ↔ k_lo - 1 < dyadicSplit m z by omega,
      lt_dyadicSplit_iff hk_lt_m z]
    have hcompl : 1 - fairBinomCdf m (k_lo - 1) = Bin(m, halfUnit).real {j : ℕ | k_lo ≤ j} := by
      rw [fairBinomCdf_def, ← probReal_compl_eq_one_sub .of_discrete]
      congr 1; ext j; simp only [mem_compl_iff, mem_Iic, mem_ofPred_eq]; omega
    suffices htail : 1 - cdf (gaussianReal 0 1) z < Bin(m, halfUnit).real {j : ℕ | k_lo ≤ j} by
      linarith
    have hsub : ((Finset.Ico k_lo j_max : Finset ℕ) : Set ℕ) ⊆ {j : ℕ | k_lo ≤ j} := fun _ hj ↦
      (Finset.mem_Ico.mp (Finset.mem_coe.mp hj)).1
    let x : ℕ → ℝ := fun j ↦ (2 * (j : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ)
    let s : ℝ → ℝ := fun t ↦ t + 6 / Real.sqrt (m : ℝ) + t ^ 3 / (m : ℝ)
    have hstep : ∀ j ∈ Finset.Ico k_lo j_max,
        cdf (gaussianReal 0 1) (s (x (j + 1))) - cdf (gaussianReal 0 1) (s (x j)) ≤
          Bin(m, halfUnit).real {j} := fun j hj ↦
      le_dyadicSplit_central_step hm
        (hk_ge_half.trans (Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1))
        ((Nat.cast_le.mpr (Finset.mem_Ico.mp hj).2.le).trans hj_max_le)
    have htel : ∑ j ∈ Finset.Ico k_lo j_max,
        (cdf (gaussianReal 0 1) (s (x (j + 1))) - cdf (gaussianReal 0 1) (s (x j))) =
        cdf (gaussianReal 0 1) (s (x j_max)) - cdf (gaussianReal 0 1) (s (x k_lo)) := by
      have hreidx : ∑ j ∈ Finset.Ico k_lo j_max,
          (cdf (gaussianReal 0 1) (s (x (j + 1))) - cdf (gaussianReal 0 1) (s (x j))) =
          ∑ i ∈ Finset.range (j_max - k_lo),
            (cdf (gaussianReal 0 1) (s (x (k_lo + (i + 1)))) -
              cdf (gaussianReal 0 1) (s (x (k_lo + i)))) := by
        refine Finset.sum_bij (fun j _ ↦ j - k_lo) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro i hi; simp only [Finset.mem_range] at hi
          exact ⟨k_lo + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj
          rw [show k_lo + (j - k_lo) = j by omega, show k_lo + (j - k_lo + 1) = j + 1 by omega]
      rw [hreidx, Finset.sum_range_sub (fun i ↦ cdf (gaussianReal 0 1) (s (x (k_lo + i))))]
      simp only [add_zero, Nat.add_sub_of_le hk_lt_jmax.le]
    have hsum_ge : cdf (gaussianReal 0 1) (s (x j_max)) - cdf (gaussianReal 0 1) (s (x k_lo)) ≤
        Bin(m, halfUnit).real {j : ℕ | k_lo ≤ j} := by
      refine (htel.symm.le.trans (Finset.sum_le_sum hstep)).trans ?_
      rw [← measureReal_coe_finset]; exact measureReal_mono hsub
    have hxk_le : x k_lo ≤ x_lo := by dsimp only [x]; rw [div_le_iff₀ hsqrt_pos]; linarith
    have hxk_nonneg : 0 ≤ x k_lo := div_nonneg (by linarith) hsqrt_pos.le
    have hsk_le : s (x k_lo) ≤ z - 1 / Real.sqrt (m : ℝ) := by
      dsimp only [s]
      have hdiv : x k_lo ^ 3 / (m : ℝ) ≤ z ^ 3 / (m : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hxk_nonneg (hxk_le.trans hxlo_le_z) 3)
          hm_pos.le
      dsimp only [x_lo] at hxk_le
      linarith [show 6 / Real.sqrt (m : ℝ) - 7 / Real.sqrt (m : ℝ) = -(1 / Real.sqrt (m : ℝ)) by
        ring]
    have hxjmax_ge : (3 / 8 : ℝ) * Real.sqrt (m : ℝ) ≤ s (x j_max) := by
      have h1 : (3 / 8 : ℝ) * Real.sqrt (m : ℝ) ≤ x j_max := by
        dsimp only [x]; rw [le_div_iff₀ hsqrt_pos, mul_assoc, Real.mul_self_sqrt hm_pos.le]
        linarith
      dsimp only [s]
      have hnn : 0 ≤ x j_max := le_trans (by positivity) h1
      linarith [show 0 ≤ x j_max ^ 3 / (m : ℝ) by positivity,
        show (0 : ℝ) < 6 / Real.sqrt (m : ℝ) by positivity]
    have htail_jmax : 1 - cdf (gaussianReal 0 1) (s (x j_max)) ≤ Real.exp (-(m : ℝ) / 15) := by
      refine (gaussian_tail_le_exp (le_trans (by positivity) hxjmax_ge)).trans
        (Real.exp_le_exp.mpr ?_)
      have hsq : ((3 / 8 : ℝ) * Real.sqrt (m : ℝ)) ^ 2 ≤ s (x j_max) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hxjmax_ge 2
      rw [mul_pow, hsq_m] at hsq; linarith
    have hgap_lt : Real.exp (-(m : ℝ) / 15) <
        cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (z - 1 / Real.sqrt (m : ℝ)) := by
      have hz_sub_nn : 0 ≤ z - 1 / Real.sqrt (m : ℝ) := by
        dsimp only [x_lo] at hxlo_pos
        linarith [show 0 ≤ z ^ 3 / (m : ℝ) by positivity,
          show 1 / Real.sqrt (m : ℝ) ≤ 7 / Real.sqrt (m : ℝ) by
            exact div_le_div_of_nonneg_right (by norm_num) hsqrt_pos.le]
      have h1 := cdf_sub_cdf_ge_mul_pdf hz_sub_nn (sub_le_self z (by positivity))
      rw [sub_sub_cancel] at h1
      refine lt_of_lt_of_le ?_ h1
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      have hsq_le : z ^ 2 / 2 ≤ (m : ℝ) / 128 := by
        have h2 := pow_le_pow_left₀ hz0 hz1 2; rw [div_pow, hsq_m] at h2; linarith
      have hprod : Real.sqrt (2 * π * (m : ℝ)) = Real.sqrt (m : ℝ) * Real.sqrt (2 * π) := by
        rw [← Real.sqrt_mul hm_pos.le]; congr 1; ring
      rw [show 1 / Real.sqrt (m : ℝ) * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-z ^ 2 / 2)) =
          Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * π * (m : ℝ)) by rw [hprod]; ring,
        lt_div_iff₀ (by positivity)]
      calc Real.exp (-(m : ℝ) / 15) * Real.sqrt (2 * π * (m : ℝ))
          < Real.exp (-(m : ℝ) / 15) * Real.exp ((m : ℝ) / 32) :=
            mul_lt_mul_of_pos_left (sqrt_two_pi_mul_lt_exp_div hm) (Real.exp_pos _)
        _ = Real.exp (-(17 : ℝ) / 480 * (m : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(m : ℝ) / 128) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ Real.exp (-z ^ 2 / 2) := Real.exp_le_exp.mpr (by linarith)
    linarith [monotone_cdf (gaussianReal 0 1) hsk_le]

private lemma tusnady_nonneg (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    |(dyadicSplit m z : ℝ) - ((m : ℝ) / 2 + Real.sqrt (m : ℝ) / 2 * z)| ≤ 300 + 36 * z ^ 2 := by
  have hle_m : (dyadicSplit m z : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (dyadicSplit_le m z)
  have hnn : (0 : ℝ) ≤ (dyadicSplit m z : ℝ) := Nat.cast_nonneg _
  by_cases hz_big : Real.sqrt (m : ℝ) / 8 ≤ z
  · have hm_le : (m : ℝ) ≤ 64 * z ^ 2 := by
      have hle : Real.sqrt (m : ℝ) ≤ 8 * z := by linarith
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (m : ℝ)) hle 2
      rw [Real.sq_sqrt (Nat.cast_nonneg m)] at hsq; linarith
    have habs1 : |(dyadicSplit m z : ℝ) - (m : ℝ) / 2| ≤ (m : ℝ) / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have htri : |(dyadicSplit m z : ℝ) - ((m : ℝ) / 2 + Real.sqrt (m : ℝ) / 2 * z)| ≤
        (m : ℝ) / 2 + Real.sqrt (m : ℝ) / 2 * z := by
      rw [show (dyadicSplit m z : ℝ) - ((m : ℝ) / 2 + Real.sqrt (m : ℝ) / 2 * z) =
          ((dyadicSplit m z : ℝ) - (m : ℝ) / 2) - Real.sqrt (m : ℝ) / 2 * z by ring]
      refine (abs_sub _ _).trans (add_le_add habs1 (by rw [abs_of_nonneg (by positivity)]))
    nlinarith
  · push Not at hz_big
    by_cases hm512 : 512 ≤ m
    · rw [abs_le]
      have h1 := dyadicSplit_le_central hm512 hz hz_big.le
      have h2 := le_dyadicSplit_central hm512 hz hz_big.le
      constructor <;> nlinarith [sq_nonneg z]
    · have hm_lt : (m : ℝ) < 512 := by exact_mod_cast (not_le.mp hm512)
      have hsqrt_le : Real.sqrt (m : ℝ) ≤ 24 := by
        rw [show (24 : ℝ) = Real.sqrt (24 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg z, Real.sqrt_nonneg (m : ℝ)]

/-- **Tusnády's Binomial–Normal Quantile Coupling Inequality**: for every sample size `m : ℕ`
and every `z : ℝ`, `|dyadicSplit m z - (m / 2 + √m / 2 * z)| ≤ 301 + 36 * z ^ 2`. -/
theorem tusnady_binomial_normal_bound (m : ℕ) (z : ℝ) :
    |(dyadicSplit m z : ℝ) - ((m : ℝ) / 2 + Real.sqrt (m : ℝ) / 2 * z)| ≤ 301 + 36 * z ^ 2 := by
  rcases le_total 0 z with hz | hz
  · exact (tusnady_nonneg m hz).trans (by linarith)
  · have hpos := tusnady_nonneg m (neg_nonneg.mpr hz)
    have hsym := dyadicSplit_neg_bounds m (-z); rw [neg_neg] at hsym
    rw [abs_le] at hpos ⊢; constructor <;> linarith [show (-z) ^ 2 = z ^ 2 by ring]

end TusnadyBound

/-! ### Uniform Hellinger-scale exponential moment for `Bin(m, 1/2)` -/

section BinomialSqrtMGF

private lemma sqrt_one_add_sub_one_sq_le_bennettRate {u : ℝ} (hu : -1 < u) :
    (Real.sqrt (1 + u) - 1) ^ 2 ≤ bennettRate u := by
  let s : ℝ := Real.sqrt (1 + u)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hu_eq : u = s ^ 2 - 1 := by linarith
  have hlog_inv : Real.log s⁻¹ ≤ s⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs_pos)
  rw [Real.log_inv] at hlog_inv
  have hmul : s * (-Real.log s) ≤ s * (s⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog_inv hs_pos.le
  rw [mul_sub, mul_inv_cancel₀ hs_pos.ne', mul_one] at hmul
  have hben : bennettRate u = 2 * s ^ 2 * Real.log s - (s ^ 2 - 1) := by
    rw [bennettRate_def, ← hs_sq, Real.log_pow, hu_eq]; push_cast; ring
  rw [hben]
  nlinarith

private lemma binomial_half_real_sqrt_sub_sq_ge_le {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    Bin(m, halfUnit).real {k : ℕ | t ≤ (Real.sqrt (k : ℝ) - Real.sqrt ((m : ℝ) / 2)) ^ 2} ≤
      2 * Real.exp (-t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [neg_zero, Real.exp_zero, mul_one]
    exact ((measureReal_mono (subset_univ _)).trans_eq probReal_univ).trans (by norm_num)
  let μ : ℝ := (m : ℝ) / 2
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hsqrt_μ_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ_pos
  have hsq_μ : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ_pos.le
  have hsq_t : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  have hsub : {k : ℕ | t ≤ (Real.sqrt (k : ℝ) - Real.sqrt μ) ^ 2} ⊆
      {k : ℕ | Real.sqrt μ + Real.sqrt t ≤ Real.sqrt (k : ℝ)} ∪
      {k : ℕ | Real.sqrt (k : ℝ) ≤ Real.sqrt μ - Real.sqrt t} := by
    intro k hk
    simp only [mem_ofPred_eq, mem_union] at hk ⊢
    have hsq : Real.sqrt t ^ 2 ≤ (Real.sqrt (k : ℝ) - Real.sqrt μ) ^ 2 := by rwa [hsq_t]
    have habs : Real.sqrt t ≤ |Real.sqrt (k : ℝ) - Real.sqrt μ| := by
      nlinarith [abs_nonneg (Real.sqrt (k : ℝ) - Real.sqrt μ), Real.sqrt_nonneg t,
        sq_abs (Real.sqrt (k : ℝ) - Real.sqrt μ)]
    rcases le_abs.mp habs with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hupper : Bin(m, halfUnit).real {k : ℕ | Real.sqrt μ + Real.sqrt t ≤ Real.sqrt (k : ℝ)} ≤
      Real.exp (-t) := by
    let δ : ℝ := 2 * Real.sqrt (t / μ) + t / μ
    have hδ0 : 0 ≤ δ := by positivity
    have h1pδ : 1 + δ = (1 + Real.sqrt (t / μ)) ^ 2 := by
      dsimp only [δ]; rw [add_sq, Real.sq_sqrt (by positivity)]; ring
    have hset : {k : ℕ | Real.sqrt μ + Real.sqrt t ≤ Real.sqrt (k : ℝ)} ⊆
        {k : ℕ | (1 + δ) * ((halfUnit : ℝ) * (m : ℝ)) ≤ (k : ℝ)} := by
      intro k hk
      simp only [mem_ofPred_eq, coe_halfUnit] at hk ⊢
      have hsq := pow_le_pow_left₀ (by positivity) hk 2
      rw [Real.sq_sqrt (Nat.cast_nonneg k)] at hsq
      have heq : (Real.sqrt μ + Real.sqrt t) ^ 2 = (1 + δ) * ((1 / 2 : ℝ) * (m : ℝ)) := by
        have hcube_μ : Real.sqrt μ ^ 3 = μ * Real.sqrt μ := by rw [pow_succ, hsq_μ]
        rw [h1pδ, show (1 / 2 : ℝ) * (m : ℝ) = μ by dsimp only [μ]; ring,
          Real.sqrt_div ht, add_sq, add_sq, hsq_μ, hsq_t]
        field_simp [hsqrt_μ_pos.ne']; ring_nf; simp only [hsq_μ, hsq_t, hcube_μ]; ring
      linarith
    refine (measureReal_mono hset).trans
      ((binomial_real_ge_one_add_mul_le_exp_bennettRate m halfUnit hδ0).trans ?_)
    refine Real.exp_le_exp.mpr ?_
    have hrate := sqrt_one_add_sub_one_sq_le_bennettRate (by linarith : -1 < δ)
    rw [h1pδ, Real.sqrt_sq (by positivity), add_sub_cancel_left,
      Real.sq_sqrt (by positivity)] at hrate
    rw [show (halfUnit : ℝ) * (m : ℝ) = μ by simp [μ]; ring]
    have hmul := mul_le_mul_of_nonneg_left hrate hμ_pos.le
    rw [mul_div_cancel₀ _ hμ_pos.ne'] at hmul; linarith
  have hlower : Bin(m, halfUnit).real {k : ℕ | Real.sqrt (k : ℝ) ≤ Real.sqrt μ - Real.sqrt t} ≤
      Real.exp (-t) := by
    rcases lt_trichotomy t μ with hlt | heq | hgt
    · let δ : ℝ := 2 * Real.sqrt (t / μ) - t / μ
      have hrt_lt : Real.sqrt (t / μ) < 1 := by
        rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hμ_pos]; exact hlt
      have hrt_pos : 0 < Real.sqrt (t / μ) := Real.sqrt_pos.mpr (div_pos ht_pos hμ_pos)
      have h1mδ : 1 - δ = (1 - Real.sqrt (t / μ)) ^ 2 := by
        dsimp only [δ]; rw [sub_sq, Real.sq_sqrt (by positivity)]; ring
      have hδ0 : 0 ≤ δ := by
        dsimp only [δ]; nlinarith [Real.sq_sqrt (div_nonneg ht hμ_pos.le)]
      have hδ1 : δ < 1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hrt_lt)]
      have hset : {k : ℕ | Real.sqrt (k : ℝ) ≤ Real.sqrt μ - Real.sqrt t} ⊆
          {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((halfUnit : ℝ) * (m : ℝ))} := by
        intro k hk
        simp only [mem_ofPred_eq, coe_halfUnit] at hk ⊢
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (k : ℝ)) hk 2
        rw [Real.sq_sqrt (Nat.cast_nonneg k)] at hsq
        have heq : (Real.sqrt μ - Real.sqrt t) ^ 2 = (1 - δ) * ((1 / 2 : ℝ) * (m : ℝ)) := by
          have hcube_μ : Real.sqrt μ ^ 3 = μ * Real.sqrt μ := by rw [pow_succ, hsq_μ]
          rw [h1mδ, show (1 / 2 : ℝ) * (m : ℝ) = μ by dsimp only [μ]; ring,
            Real.sqrt_div ht, sub_sq, sub_sq, hsq_μ, hsq_t]
          field_simp [hsqrt_μ_pos.ne']; ring_nf; simp only [hsq_μ, hsq_t, hcube_μ]; ring
        linarith
      refine (measureReal_mono hset).trans
        ((binomial_real_le_one_sub_mul_le_exp_bennettRate m halfUnit hδ0 hδ1).trans ?_)
      refine Real.exp_le_exp.mpr ?_
      have hrate := sqrt_one_add_sub_one_sq_le_bennettRate (u := -δ) (by linarith)
      rw [show 1 + (-δ) = (1 - Real.sqrt (t / μ)) ^ 2 by linarith [h1mδ],
        Real.sqrt_sq (sub_nonneg.mpr hrt_lt.le),
        show 1 - Real.sqrt (t / μ) - 1 = -Real.sqrt (t / μ) by ring, neg_sq,
        Real.sq_sqrt (by positivity)] at hrate
      rw [show (halfUnit : ℝ) * (m : ℝ) = μ by simp [μ]; ring]
      have hmul := mul_le_mul_of_nonneg_left hrate hμ_pos.le
      rw [mul_div_cancel₀ _ hμ_pos.ne'] at hmul; linarith
    · subst heq
      have hset : {k : ℕ | Real.sqrt (k : ℝ) ≤ Real.sqrt μ - Real.sqrt μ} ⊆ {0} := by
        intro k hk
        simp only [mem_ofPred_eq, sub_self, mem_singleton_iff] at hk ⊢
        have h0 : Real.sqrt (k : ℝ) = 0 := le_antisymm hk (Real.sqrt_nonneg _)
        rwa [Real.sqrt_eq_zero (Nat.cast_nonneg k), Nat.cast_eq_zero] at h0
      refine (measureReal_mono hset).trans ?_
      rw [binomial_real_zero, coe_halfUnit, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        show (1 / 2 : ℝ) ^ m = Real.exp (-(m : ℝ) * Real.log 2) by
          rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
            rw [Real.exp_neg, Real.exp_log two_pos, one_div], ← exp_natCast_mul]; congr 1; ring]
      refine Real.exp_le_exp.mpr ?_
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      dsimp only [μ]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    · have hempty : {k : ℕ | Real.sqrt (k : ℝ) ≤ Real.sqrt μ - Real.sqrt t} = ∅ := by
        ext k; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        linarith [Real.sqrt_lt_sqrt hμ_pos.le hgt, Real.sqrt_nonneg (k : ℝ)]
      rw [hempty, measureReal_empty]; positivity
  calc Bin(m, halfUnit).real {k : ℕ | t ≤ (Real.sqrt (k : ℝ) - Real.sqrt μ) ^ 2}
      ≤ Bin(m, halfUnit).real {k : ℕ | Real.sqrt μ + Real.sqrt t ≤ Real.sqrt (k : ℝ)} +
          Bin(m, halfUnit).real {k : ℕ | Real.sqrt (k : ℝ) ≤ Real.sqrt μ - Real.sqrt t} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-t) + Real.exp (-t) := add_le_add hupper hlower
    _ = 2 * Real.exp (-t) := by ring

/-- **Uniform Hellinger-scale exponential moment for `Bin(m, 1/2)`**: for every `m : ℕ`,
`∫⁻ k, ofReal (exp ((√k - √(m / 2)) ^ 2 / 4)) ∂Bin(m, 1/2) ≤ ofReal (exp 1)`. -/
theorem lintegral_exp_sqrt_binomial_sub_le (m : ℕ) :
    ∫⁻ k : ℕ, ENNReal.ofReal
        (Real.exp ((1 / 4 : ℝ) * (Real.sqrt (k : ℝ) - Real.sqrt ((m : ℝ) / 2)) ^ 2))
        ∂Bin(m, halfUnit) ≤
      ENNReal.ofReal (Real.exp 1) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [binomial_zero, lintegral_dirac, Nat.cast_zero, zero_div, Real.sqrt_zero, sub_self,
      sq, mul_zero, Real.exp_zero]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp zero_le_one)
  have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
  let f : ℕ → ℝ := fun k ↦
    Real.exp ((1 / 4 : ℝ) * (Real.sqrt (k : ℝ) - Real.sqrt ((m : ℝ) / 2)) ^ 2) - 1
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hsplit : (fun k : ℕ ↦ ENNReal.ofReal
      (Real.exp ((1 / 4 : ℝ) * (Real.sqrt (k : ℝ) - Real.sqrt ((m : ℝ) / 2)) ^ 2))) =
      fun k ↦ 1 + ENNReal.ofReal (f k) := by
    ext k
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (hf_nn k)]
    congr 1; dsimp only [f]; ring
  rw [hsplit, lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
    lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hf_nn)
      Measurable.of_discrete.aemeasurable]
  have hdom : ∫⁻ y in Ioi (0 : ℝ), Bin(m, halfUnit) {k : ℕ | y < f k} ≤
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (2 * (1 + y) ^ (-4 : ℝ)) := by
    refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
    have h1y : 0 < 1 + y := by linarith [show (0 : ℝ) < y from hy]
    have hsub : {k : ℕ | y < f k} ⊆
        {k : ℕ | 4 * Real.log (1 + y) ≤ (Real.sqrt (k : ℝ) - Real.sqrt ((m : ℝ) / 2)) ^ 2} := by
      intro k hk
      simp only [mem_ofPred_eq, f] at hk ⊢
      have hlog := Real.log_lt_log h1y (by linarith :
        1 + y < Real.exp ((1 / 4 : ℝ) * (Real.sqrt (k : ℝ) - Real.sqrt ((m : ℝ) / 2)) ^ 2))
      rw [Real.log_exp] at hlog; linarith
    have htail := binomial_half_real_sqrt_sub_sq_ge_le hm (t := 4 * Real.log (1 + y))
      (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [show (0 : ℝ) < y from hy])))
    rw [show Real.exp (-(4 * Real.log (1 + y))) = (1 + y) ^ (-4 : ℝ) by
      rw [Real.rpow_def_of_pos h1y]; congr 1; ring] at htail
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub).trans htail)
  have hint_g : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (2 * (1 + y) ^ (-4 : ℝ)) =
      ENNReal.ofReal (2 / 3) := by
    have hmap : Measure.map (fun x : ℝ ↦ x - 1) (volume.restrict (Ioi (1 : ℝ))) =
        volume.restrict (Ioi (0 : ℝ)) := by
      ext s hs
      rw [Measure.restrict_apply hs, Measure.map_apply (measurable_sub_const (1 : ℝ)) hs,
        Measure.restrict_apply ((measurable_sub_const (1 : ℝ)) hs),
        show (fun x : ℝ ↦ x - 1) ⁻¹' s ∩ Ioi (1 : ℝ) = (fun x : ℝ ↦ x - 1) ⁻¹' (s ∩ Ioi 0) by
          ext x; simp,
        (measurePreserving_sub_right volume (1 : ℝ)).measure_preimage
          (hs.inter measurableSet_Ioi).nullMeasurableSet]
    have hmeas_g : Measurable (fun y : ℝ ↦ ENNReal.ofReal (2 * (1 + y) ^ (-4 : ℝ))) := by fun_prop
    rw [← hmap, lintegral_map hmeas_g (measurable_sub_const (1 : ℝ))]
    simp only [add_sub_cancel]
    have hint_r : IntegrableOn (fun x : ℝ ↦ 2 * x ^ (-4 : ℝ)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) zero_lt_one).const_mul 2
    rw [← ofReal_integral_eq_lintegral_ofReal hint_r
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
        have : (0 : ℝ) < x := lt_trans zero_lt_one hx; positivity),
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) zero_lt_one]
    congr 1; norm_num
  have h53 : (1 : ℝ≥0∞) + ENNReal.ofReal (2 / 3) ≤ ENNReal.ofReal (Real.exp 1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (1 : ℝ)])
  exact (add_le_add le_rfl (hdom.trans_eq hint_g)).trans h53

end BinomialSqrtMGF

end ProbabilityTheory
