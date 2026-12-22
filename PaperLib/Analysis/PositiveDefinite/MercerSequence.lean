module

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Analysis.PSeries

/-!
# Mercer Eigenvalue Ellipsoids, Popoviciu Oscillation Decoupling, and Additive Representer Theory

This module develops reusable analytic infrastructure on top of `RKHS` (`Aronszajn`) and
Popoviciu's variance bound (`BoundedDifferences`):

1. **Mercer eigenvalue sequences and guarded Hilbert ellipsoids** (`RKHS.IsMercerEigenvalueSeq`,
   `RKHS.InMercerEllipsoid`): explicitly guarding both `x / 0 = 0` (`∀ k, μ k = 0 → θ k = 0`) and
   non-summable `tsum = 0` (`Summable`), algebraic/convex closure, `ℓ²`/`ℓ¹` embeddings, and tail
   bounds (`RKHS.mercer_tail_l2_le`).
2. **Coordinate-oscillation and Popoviciu `L²` decoupling**: range boundedness, `L²` integrability,
   oscillation decoupling `∑ j ∈ S, (sSup (Set.range (f j)) - sInf (Set.range (f j))) ≤ 2 * B`,
   and Popoviciu `L²`-decoupling `∑ j ∈ S, Real.sqrt (∫ x, (f j x) ^ 2 ∂(Q j)) ≤ B`.
3. **Additive RKHS representer theorem and exact Gram/SOCP reduction**: directly on canonical
   `RKHS ℝ (H j) X ℝ` and `RKHS.sampleProj`, establishing additive representer theorems, finite
   scalar Gram matrices `RKHS.sampleGramMatrix`, kernel linear combinations `RKHS.kernelLinComb`,
   exact norm formulas, and minimizer equivalence with `RKHS.additiveGramObjective`.
4. **Nontrivial positive, negative, and sharpness witnesses**: geometric Mercer decay `(1 / 2) ^ k`,
   harmonic divergence `1 / (k + 1)`, unbounded constant-one sequence, zero-eigenvalue guard, and
   asymmetric zero-mean `Fin 3 → ℝ` functions proving sharpness of oscillation decoupling and
   refuting naive sup-norm decoupling (`3 < 2 + 2`).

## Main declarations

* `RKHS.IsMercerEigenvalueSeq`, `RKHS.isMercerEigenvalueSeq_def`, `RKHS.InMercerEllipsoid`,
  `RKHS.inMercerEllipsoid_def`, `RKHS.InMercerEllipsoid.zero`, `RKHS.InMercerEllipsoid.neg`,
  `RKHS.InMercerEllipsoid.smul`, `RKHS.InMercerEllipsoid.mono_radius`,
  `RKHS.InMercerEllipsoid.convex`, `RKHS.convex_inMercerEllipsoid`,
  `RKHS.InMercerEllipsoid.of_support_lt`, `RKHS.l2NormSqSeq`, `RKHS.mercerNormSqSeq`,
  `RKHS.summable_sq_of_inMercerEllipsoid`, `RKHS.l2NormSqSeq_le_mul_mercerNormSqSeq`,
  `RKHS.l2NormSqSeq_le_of_inMercerEllipsoid`, `RKHS.summable_abs_of_inMercerEllipsoid`,
  `RKHS.tsum_abs_sq_le_mul_mercerNormSqSeq`, `RKHS.tsum_abs_sq_le_of_inMercerEllipsoid`,
  `RKHS.mercer_tail_l2_le`.
* `RKHS.bddAbove_range_of_abs_sum_le`, `RKHS.bddBelow_range_of_abs_sum_le`,
  `RKHS.integrable_sq_of_abs_sum_le`, `RKHS.sum_oscillation_le_two_mul_of_abs_sum_le`,
  `RKHS.sum_sqrt_integral_sq_le_of_abs_sum_le`.
* `RKHS.additiveSampleProj`, `RKHS.additiveRegObjective`, `RKHS.additiveRegObjective_sampleProj_le`,
  `RKHS.additiveRegObjective_sampleProj_lt_of_notMem`,
  `RKHS.mem_sampleSubspace_of_isMinOn_additiveRegObjective`, `RKHS.sampleGramMatrix`,
  `RKHS.sampleGramMatrix_isSymm`, `RKHS.sampleGramMatrix_posSemidef`, `RKHS.kernelLinComb`,
  `RKHS.mem_sampleSubspace_iff_exists_kernelLinComb`, `RKHS.kernelLinComb_apply_sample`,
  `RKHS.norm_sq_kernelLinComb`, `RKHS.norm_kernelLinComb`, `RKHS.additiveGramObjective`,
  `RKHS.additiveRegObjective_kernelLinComb_eq`, `RKHS.exists_kernelLinComb_le_additiveRegObjective`,
  `RKHS.isMinOn_additiveRegObjective_of_isMinOn_gram`,
  `RKHS.exists_isMinOn_gram_of_isMinOn_additiveRegObjective`.
* `RKHS.isMercerEigenvalueSeq_half_pow`, `RKHS.inMercerEllipsoid_half_pow_single_zero`,
  `RKHS.not_isMercerEigenvalueSeq_harmonic`, `RKHS.not_inMercerEllipsoid_const_one`,
  `RKHS.not_inMercerEllipsoid_zero_eigenvalue`, `RKHS.asymZeroMeanWitnessOne`,
  `RKHS.asymZeroMeanWitnessTwo`, `RKHS.asymZeroMeanWitness_mean_zero`,
  `RKHS.asymZeroMeanWitness_abs_sum_le`, `RKHS.asymZeroMeanWitness_oscillation_sum`,
  `RKHS.asymZeroMeanWitness_sup_norm_sum_gt`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix

namespace RKHS

/-! ### 1. Mercer Eigenvalue Sequences and Guarded Hilbert Ellipsoids -/

section MercerEllipsoid

/-- A sequence `μ : ℕ → ℝ` is a Mercer eigenvalue sequence if it is nonnegative, antitone, and
summable. -/
def IsMercerEigenvalueSeq (μ : ℕ → ℝ) : Prop := (∀ k, 0 ≤ μ k) ∧ Antitone μ ∧ Summable μ

/-- Unfolding equivalence for `RKHS.IsMercerEigenvalueSeq`. -/
theorem isMercerEigenvalueSeq_def (μ : ℕ → ℝ) :
    IsMercerEigenvalueSeq μ ↔ (∀ k, 0 ≤ μ k) ∧ Antitone μ ∧ Summable μ := Iff.rfl

/-- Membership of `θ : ℕ → ℝ` in the Mercer Hilbert ellipsoid of radius `R` for weights `μ`.
Explicitly guards both `x / 0 = 0` (`∀ k, μ k = 0 → θ k = 0`) and non-summable `tsum = 0`
(`Summable (fun k ↦ θ k ^ 2 / μ k)`). -/
def InMercerEllipsoid (μ : ℕ → ℝ) (R : ℝ) (θ : ℕ → ℝ) : Prop :=
  0 ≤ R ∧ (∀ k, μ k = 0 → θ k = 0) ∧ Summable (fun k ↦ θ k ^ 2 / μ k) ∧
    (∑' k, θ k ^ 2 / μ k) ≤ R ^ 2

/-- Unfolding equivalence for `RKHS.InMercerEllipsoid`. -/
theorem inMercerEllipsoid_def (μ : ℕ → ℝ) (R : ℝ) (θ : ℕ → ℝ) :
    InMercerEllipsoid μ R θ ↔ 0 ≤ R ∧ (∀ k, μ k = 0 → θ k = 0) ∧
      Summable (fun k ↦ θ k ^ 2 / μ k) ∧ (∑' k, θ k ^ 2 / μ k) ≤ R ^ 2 := Iff.rfl

/-- Squared `ℓ²` sequence norm `∑' k, θ k ^ 2`. -/
noncomputable def l2NormSqSeq (θ : ℕ → ℝ) : ℝ := ∑' k, θ k ^ 2

/-- Unfolding equation for `RKHS.l2NormSqSeq`. -/
theorem l2NormSqSeq_def (θ : ℕ → ℝ) : l2NormSqSeq θ = ∑' k, θ k ^ 2 := by rfl

/-- Nonnegativity of `l2NormSqSeq`. -/
theorem l2NormSqSeq_nonneg (θ : ℕ → ℝ) : 0 ≤ l2NormSqSeq θ := _root_.tsum_nonneg fun _ ↦ sq_nonneg _

/-- Squared Mercer-weighted sequence norm `∑' k, θ k ^ 2 / μ k`. -/
noncomputable def mercerNormSqSeq (μ θ : ℕ → ℝ) : ℝ := ∑' k, θ k ^ 2 / μ k

/-- Unfolding equation for `RKHS.mercerNormSqSeq`. -/
theorem mercerNormSqSeq_def (μ θ : ℕ → ℝ) : mercerNormSqSeq μ θ = ∑' k, θ k ^ 2 / μ k := by rfl

/-- Nonnegativity of `mercerNormSqSeq` when `∀ k, 0 ≤ μ k`. -/
theorem mercerNormSqSeq_nonneg {μ : ℕ → ℝ} (hμ : ∀ k, 0 ≤ μ k) (θ : ℕ → ℝ) :
    0 ≤ mercerNormSqSeq μ θ := _root_.tsum_nonneg fun k ↦ div_nonneg (sq_nonneg _) (hμ k)

variable {μ : ℕ → ℝ}

/-- Every term of a Mercer eigenvalue sequence is nonnegative. -/
theorem IsMercerEigenvalueSeq.nonneg (hμ : IsMercerEigenvalueSeq μ) (k : ℕ) : 0 ≤ μ k := hμ.1 k

/-- A Mercer eigenvalue sequence is antitone. -/
theorem IsMercerEigenvalueSeq.antitone (hμ : IsMercerEigenvalueSeq μ) : Antitone μ := hμ.2.1

/-- A Mercer eigenvalue sequence is summable. -/
theorem IsMercerEigenvalueSeq.summable (hμ : IsMercerEigenvalueSeq μ) : Summable μ := hμ.2.2

/-- Every term `μ k` satisfies `μ k ≤ μ 0`. -/
theorem IsMercerEigenvalueSeq.le_zero (hμ : IsMercerEigenvalueSeq μ) (k : ℕ) : μ k ≤ μ 0 :=
  hμ.antitone (Nat.zero_le k)

/-- The trace `∑' k, μ k` of a Mercer eigenvalue sequence is nonnegative. -/
theorem IsMercerEigenvalueSeq.tsum_nonneg (hμ : IsMercerEigenvalueSeq μ) : 0 ≤ ∑' k, μ k :=
  _root_.tsum_nonneg hμ.nonneg

variable {R : ℝ} {θ : ℕ → ℝ}

/-- Radius nonnegativity for `InMercerEllipsoid`. -/
theorem InMercerEllipsoid.radius_nonneg (hθ : InMercerEllipsoid μ R θ) : 0 ≤ R := hθ.1

/-- Support guard: `θ k = 0` whenever `μ k = 0`. -/
theorem InMercerEllipsoid.eq_zero_of_eigenvalue_eq_zero (hθ : InMercerEllipsoid μ R θ)
    {k : ℕ} (hk : μ k = 0) : θ k = 0 := hθ.2.1 k hk

/-- Summability of `fun k ↦ θ k ^ 2 / μ k` for `θ ∈ InMercerEllipsoid μ R`. -/
theorem InMercerEllipsoid.summable_div (hθ : InMercerEllipsoid μ R θ) :
    Summable (fun k ↦ θ k ^ 2 / μ k) := hθ.2.2.1

/-- Weighted squared series bound `∑' k, θ k ^ 2 / μ k ≤ R ^ 2`. -/
theorem InMercerEllipsoid.tsum_div_le (hθ : InMercerEllipsoid μ R θ) :
    (∑' k, θ k ^ 2 / μ k) ≤ R ^ 2 := hθ.2.2.2

/-- The zero sequence belongs to `InMercerEllipsoid μ R` for every `0 ≤ R`. -/
theorem InMercerEllipsoid.zero (hR : 0 ≤ R) : InMercerEllipsoid μ R 0 :=
  ⟨hR, fun _ _ ↦ rfl, by simp, by simp [sq_nonneg R]⟩

/-- Mercer ellipsoids are symmetric under negation. -/
theorem InMercerEllipsoid.neg (hθ : InMercerEllipsoid μ R θ) : InMercerEllipsoid μ R (-θ) :=
  ⟨hθ.1, fun k hk ↦ by simp [hθ.2.1 k hk], by simpa using hθ.2.2.1, by simpa using hθ.2.2.2⟩

/-- Scaling `θ` by `c : ℝ` scales the Mercer ellipsoid radius by `|c|`. -/
theorem InMercerEllipsoid.smul (hθ : InMercerEllipsoid μ R θ) (c : ℝ) :
    InMercerEllipsoid μ (|c| * R) (c • θ) := by
  have hterm : (fun k ↦ (c • θ) k ^ 2 / μ k) = fun k ↦ c ^ 2 * (θ k ^ 2 / μ k) := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨mul_nonneg (abs_nonneg c) hθ.1, fun k hk ↦ by simp [hθ.2.1 k hk],
    hterm ▸ hθ.2.2.1.mul_left (c ^ 2), ?_⟩
  rw [hterm, tsum_mul_left]
  calc c ^ 2 * (∑' k, θ k ^ 2 / μ k) ≤ c ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_left hθ.2.2.2 (sq_nonneg c)
    _ = (|c| * R) ^ 2 := by rw [mul_pow, sq_abs]

/-- Monotonicity of `InMercerEllipsoid` in the radius. -/
theorem InMercerEllipsoid.mono_radius {R₁ R₂ : ℝ} (hθ : InMercerEllipsoid μ R₁ θ)
    (hR : R₁ ≤ R₂) : InMercerEllipsoid μ R₂ θ :=
  ⟨hθ.1.trans hR, hθ.2.1, hθ.2.2.1, hθ.2.2.2.trans (pow_le_pow_left₀ hθ.1 hR 2)⟩

/-- Convex combinations preserve `InMercerEllipsoid` whenever `∀ k, 0 ≤ μ k`. -/
theorem InMercerEllipsoid.convex (hμ : ∀ k, 0 ≤ μ k) {θ₁ θ₂ : ℕ → ℝ}
    (h₁ : InMercerEllipsoid μ R θ₁) (h₂ : InMercerEllipsoid μ R θ₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    InMercerEllipsoid μ R (a • θ₁ + b • θ₂) := by
  have hpw : ∀ k, (a • θ₁ + b • θ₂) k ^ 2 / μ k ≤
      a * (θ₁ k ^ 2 / μ k) + b * (θ₂ k ^ 2 / μ k) := fun k ↦ by
    have hsq : (a * θ₁ k + b * θ₂ k) ^ 2 ≤ a * θ₁ k ^ 2 + b * θ₂ k ^ 2 := by
      have hid : (a + b) * (a * θ₁ k ^ 2 + b * θ₂ k ^ 2) - (a * θ₁ k + b * θ₂ k) ^ 2 =
          a * b * (θ₁ k - θ₂ k) ^ 2 := by ring
      rw [hab, one_mul] at hid
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (θ₁ k - θ₂ k))]
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc] using
      div_le_div_of_nonneg_right hsq (hμ k)
  have hrhs := (h₁.2.2.1.mul_left a).add (h₂.2.2.1.mul_left b)
  have hsum := Summable.of_nonneg_of_le (fun k ↦ div_nonneg (sq_nonneg _) (hμ k)) hpw hrhs
  refine ⟨h₁.1, fun k hk ↦ by simp [h₁.2.1 k hk, h₂.2.1 k hk], hsum, ?_⟩
  calc ∑' k, (a • θ₁ + b • θ₂) k ^ 2 / μ k
      ≤ ∑' k, (a * (θ₁ k ^ 2 / μ k) + b * (θ₂ k ^ 2 / μ k)) := hsum.tsum_le_tsum hpw hrhs
    _ = a * (∑' k, θ₁ k ^ 2 / μ k) + b * (∑' k, θ₂ k ^ 2 / μ k) := by
        rw [(h₁.2.2.1.mul_left a).tsum_add (h₂.2.2.1.mul_left b), tsum_mul_left, tsum_mul_left]
    _ ≤ a * R ^ 2 + b * R ^ 2 := add_le_add (mul_le_mul_of_nonneg_left h₁.2.2.2 ha)
          (mul_le_mul_of_nonneg_left h₂.2.2.2 hb)
    _ = R ^ 2 := by rw [← add_mul, hab, one_mul]

/-- The Mercer ellipsoid `{θ | InMercerEllipsoid μ R θ}` is convex in `ℕ → ℝ` when `0 ≤ μ`. -/
theorem convex_inMercerEllipsoid (hμ : ∀ k, 0 ≤ μ k) (R : ℝ) :
    Convex ℝ {θ : ℕ → ℝ | InMercerEllipsoid μ R θ} :=
  fun _ h₁ _ h₂ _ _ ha hb hab ↦ h₁.convex hμ h₂ ha hb hab

/-- Finite-support membership criterion for `InMercerEllipsoid` on `{k | k < K}`. -/
theorem InMercerEllipsoid.of_support_lt (K : ℕ) (hR : 0 ≤ R) (hsupp : ∀ k, K ≤ k → θ k = 0)
    (hzero : ∀ k < K, μ k = 0 → θ k = 0)
    (hsum : ∑ k ∈ Finset.range K, θ k ^ 2 / μ k ≤ R ^ 2) :
    InMercerEllipsoid μ R θ := by
  have hvan : ∀ k ∉ Finset.range K, θ k ^ 2 / μ k = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk; simp [hsupp k hk]
  exact ⟨hR, fun k hk ↦ if hlt : k < K then hzero k hlt hk else hsupp k (not_lt.mp hlt),
    summable_of_ne_finset_zero hvan, by rwa [tsum_eq_sum hvan]⟩

private lemma sq_le_mul_div_of_inMercerEllipsoid (hμ : IsMercerEigenvalueSeq μ)
    (hθ : InMercerEllipsoid μ R θ) {K k : ℕ} (hk : K ≤ k) :
    θ k ^ 2 ≤ μ K * (θ k ^ 2 / μ k) := by
  by_cases h0 : μ k = 0
  · simp [hθ.2.1 k h0]
  · calc θ k ^ 2 = μ k * (θ k ^ 2 / μ k) := (mul_div_cancel₀ _ h0).symm
      _ ≤ μ K * (θ k ^ 2 / μ k) :=
        mul_le_mul_of_nonneg_right (hμ.antitone hk) (div_nonneg (sq_nonneg _) (hμ.nonneg k))

/-- Every sequence in a Mercer ellipsoid with Mercer eigenvalue sequence `μ` is square-summable. -/
theorem summable_sq_of_inMercerEllipsoid (hμ : IsMercerEigenvalueSeq μ)
    (hθ : InMercerEllipsoid μ R θ) : Summable (fun k ↦ θ k ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ sq_le_mul_div_of_inMercerEllipsoid hμ hθ (Nat.zero_le k))
    (hθ.summable_div.mul_left (μ 0))

/-- Continuous embedding into `ℓ²`: `l2NormSqSeq θ ≤ μ 0 * mercerNormSqSeq μ θ`. -/
theorem l2NormSqSeq_le_mul_mercerNormSqSeq (hμ : IsMercerEigenvalueSeq μ)
    (hθ : InMercerEllipsoid μ R θ) : l2NormSqSeq θ ≤ μ 0 * mercerNormSqSeq μ θ := by
  rw [l2NormSqSeq_def, mercerNormSqSeq_def, ← tsum_mul_left]
  exact (summable_sq_of_inMercerEllipsoid hμ hθ).tsum_le_tsum
    (fun k ↦ sq_le_mul_div_of_inMercerEllipsoid hμ hθ (Nat.zero_le k))
    (hθ.summable_div.mul_left (μ 0))

/-- Continuous embedding of a Mercer ellipsoid into `ℓ²`: `l2NormSqSeq θ ≤ μ 0 * R ^ 2`. -/
theorem l2NormSqSeq_le_of_inMercerEllipsoid (hμ : IsMercerEigenvalueSeq μ)
    (hθ : InMercerEllipsoid μ R θ) : l2NormSqSeq θ ≤ μ 0 * R ^ 2 :=
  (l2NormSqSeq_le_mul_mercerNormSqSeq hμ hθ).trans
    (mul_le_mul_of_nonneg_left hθ.tsum_div_le (hμ.nonneg 0))

private lemma abs_eq_sqrt_mul_sqrt_div (hμ : IsMercerEigenvalueSeq μ)
    (hθ : InMercerEllipsoid μ R θ) (k : ℕ) :
    |θ k| = Real.sqrt (μ k) * Real.sqrt (θ k ^ 2 / μ k) := by
  by_cases h0 : μ k = 0
  · simp [h0, hθ.2.1 k h0]
  · rw [← Real.sqrt_mul (hμ.nonneg k), mul_div_cancel₀ _ h0, Real.sqrt_sq_eq_abs]

/-- Every sequence in a Mercer ellipsoid with Mercer eigenvalues `μ` is absolutely summable. -/
theorem summable_abs_of_inMercerEllipsoid (hμ : IsMercerEigenvalueSeq μ)
    (hθ : InMercerEllipsoid μ R θ) : Summable (fun k ↦ |θ k|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    ((hμ.summable.add hθ.summable_div).div_const 2)
  rw [abs_eq_sqrt_mul_sqrt_div hμ hθ k]
  nlinarith [sq_nonneg (Real.sqrt (μ k) - Real.sqrt (θ k ^ 2 / μ k)),
    Real.sq_sqrt (hμ.nonneg k), Real.sq_sqrt (div_nonneg (sq_nonneg (θ k)) (hμ.nonneg k))]

/-- Cauchy–Schwarz `ℓ¹` trace bound: `(∑' k, |θ k|) ^ 2 ≤ (∑' k, μ k) * mercerNormSqSeq μ θ`. -/
theorem tsum_abs_sq_le_mul_mercerNormSqSeq (hμ : IsMercerEigenvalueSeq μ)
    (hθ : InMercerEllipsoid μ R θ) :
    (∑' k, |θ k|) ^ 2 ≤ (∑' k, μ k) * mercerNormSqSeq μ θ := by
  refine le_of_tendsto (((summable_abs_of_inMercerEllipsoid hμ hθ).hasSum.tendsto_sum_nat).pow 2)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun k ↦ Real.sqrt (μ k)) (fun k ↦ Real.sqrt (θ k ^ 2 / μ k))
  rw [Finset.sum_congr rfl fun k _ ↦ (abs_eq_sqrt_mul_sqrt_div hμ hθ k).symm] at hcs
  have hr1 : ∑ k ∈ Finset.range n, Real.sqrt (μ k) ^ 2 ≤ ∑' k, μ k := by
    rw [Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hμ.nonneg k)]
    exact hμ.summable.sum_le_tsum _ fun k _ ↦ hμ.nonneg k
  have hr2 : ∑ k ∈ Finset.range n, Real.sqrt (θ k ^ 2 / μ k) ^ 2 ≤ mercerNormSqSeq μ θ := by
    rw [mercerNormSqSeq_def,
      Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (div_nonneg (sq_nonneg _) (hμ.nonneg k))]
    exact hθ.summable_div.sum_le_tsum _ fun k _ ↦ div_nonneg (sq_nonneg _) (hμ.nonneg k)
  exact hcs.trans (mul_le_mul hr1 hr2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hμ.tsum_nonneg)

/-- Cauchy–Schwarz `ℓ¹` trace bound: `(∑' k, |θ k|) ^ 2 ≤ (∑' k, μ k) * R ^ 2`. -/
theorem tsum_abs_sq_le_of_inMercerEllipsoid (hμ : IsMercerEigenvalueSeq μ)
    (hθ : InMercerEllipsoid μ R θ) : (∑' k, |θ k|) ^ 2 ≤ (∑' k, μ k) * R ^ 2 :=
  (tsum_abs_sq_le_mul_mercerNormSqSeq hμ hθ).trans
    (mul_le_mul_of_nonneg_left hθ.tsum_div_le hμ.tsum_nonneg)

/-- Spectral truncation tail bound: `∑' k, (if K ≤ k then θ k ^ 2 else 0) ≤ μ K * R ^ 2`. -/
theorem mercer_tail_l2_le (hμ : IsMercerEigenvalueSeq μ) (hθ : InMercerEllipsoid μ R θ) (K : ℕ) :
    ∑' k, (if K ≤ k then θ k ^ 2 else 0) ≤ μ K * R ^ 2 := by
  have hpw : ∀ k, (if K ≤ k then θ k ^ 2 else 0) ≤ μ K * (θ k ^ 2 / μ k) := fun k ↦ by
    split_ifs with hk
    · exact sq_le_mul_div_of_inMercerEllipsoid hμ hθ hk
    · exact mul_nonneg (hμ.nonneg K) (div_nonneg (sq_nonneg _) (hμ.nonneg k))
  have hsum := Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) hpw
    (hθ.summable_div.mul_left (μ K))
  calc ∑' k, (if K ≤ k then θ k ^ 2 else 0)
      ≤ ∑' k, μ K * (θ k ^ 2 / μ k) := hsum.tsum_le_tsum hpw (hθ.summable_div.mul_left (μ K))
    _ = μ K * ∑' k, θ k ^ 2 / μ k := tsum_mul_left
    _ ≤ μ K * R ^ 2 := mul_le_mul_of_nonneg_left hθ.tsum_div_le (hμ.nonneg K)

end MercerEllipsoid

/-! ### 2. Popoviciu Coordinate-Oscillation Decoupling for Bounded Additive Functions -/

section Decoupling

variable {ι : Type*} {X : ι → Type*}

private lemma abs_add_erase_le [DecidableEq ι] (S : Finset ι) (f : ∀ j : ι, X j → ℝ) (B : ℝ)
    (hB : ∀ x : ∀ j, X j, |∑ j ∈ S, f j (x j)| ≤ B) {j : ι} (hj : j ∈ S)
    (x₀ : ∀ i, X i) (y : X j) : |f j y + ∑ i ∈ S.erase j, f i (x₀ i)| ≤ B := by
  have hbd := hB (Function.update x₀ j y)
  rw [← Finset.add_sum_erase S (fun i ↦ f i (Function.update x₀ j y i)) hj,
    Function.update_self] at hbd
  rwa [Finset.sum_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]] at hbd

/-- Each active summand `f j` (`j ∈ S`) of a uniformly bounded additive function is bounded
above on `X j` when every coordinate domain `X i` is nonempty. -/
theorem bddAbove_range_of_abs_sum_le [∀ j, Nonempty (X j)] (S : Finset ι)
    (f : ∀ j : ι, X j → ℝ) (B : ℝ) (hB : ∀ x : ∀ j, X j, |∑ j ∈ S, f j (x j)| ≤ B)
    {j : ι} (hj : j ∈ S) : BddAbove (Set.range (f j)) := by
  classical
  let x₀ : ∀ i, X i := fun i ↦ Classical.arbitrary (X i)
  refine ⟨B - ∑ i ∈ S.erase j, f i (x₀ i), ?_⟩
  rintro _ ⟨y, rfl⟩
  linarith [(abs_le.mp (abs_add_erase_le S f B hB hj x₀ y)).2]

/-- Each active summand `f j` (`j ∈ S`) of a uniformly bounded additive function is bounded
below on `X j` when every coordinate domain `X i` is nonempty. -/
theorem bddBelow_range_of_abs_sum_le [∀ j, Nonempty (X j)] (S : Finset ι)
    (f : ∀ j : ι, X j → ℝ) (B : ℝ) (hB : ∀ x : ∀ j, X j, |∑ j ∈ S, f j (x j)| ≤ B)
    {j : ι} (hj : j ∈ S) : BddBelow (Set.range (f j)) := by
  classical
  let x₀ : ∀ i, X i := fun i ↦ Classical.arbitrary (X i)
  refine ⟨-B - ∑ i ∈ S.erase j, f i (x₀ i), ?_⟩
  rintro _ ⟨y, rfl⟩
  linarith [(abs_le.mp (abs_add_erase_le S f B hB hj x₀ y)).1]

/-- Each active a.e.-measurable summand `f j` (`j ∈ S`) of a uniformly bounded additive function
has integrable square under any finite marginal measure `Q j` (ensuring `∫ (f j)^2` does not
degenerate via Bochner's default value). -/
theorem integrable_sq_of_abs_sum_le [∀ j, MeasurableSpace (X j)] (Q : ∀ j, Measure (X j))
    [∀ j, IsProbabilityMeasure (Q j)] (S : Finset ι) (f : ∀ j : ι, X j → ℝ) (B : ℝ)
    (hB : ∀ x : ∀ j, X j, |∑ j ∈ S, f j (x j)| ≤ B) {j : ι} (hj : j ∈ S)
    (hmeas : AEMeasurable (f j) (Q j)) : Integrable (fun x ↦ (f j x) ^ 2) (Q j) := by
  have : ∀ i, Nonempty (X i) := fun i ↦ nonempty_of_isProbabilityMeasure (Q i)
  obtain ⟨u, hu⟩ := bddAbove_range_of_abs_sum_le S f B hB hj
  obtain ⟨l, hl⟩ := bddBelow_range_of_abs_sum_le S f B hB hj
  refine (integrable_const ((max |u| |l|) ^ 2)).mono' (hmeas.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  have habs : |f j y| ≤ max |u| |l| := abs_le.mpr
    ⟨by linarith [hl ⟨y, rfl⟩, le_abs_self (-l), abs_neg l, le_max_right |u| |l|],
      by linarith [hu ⟨y, rfl⟩, le_abs_self u, le_max_left |u| |l|]⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- **Oscillation decoupling for bounded additive functions**: if `|∑ j ∈ S, f j (x j)| ≤ B` for
every `x : ∀ j, X j` (with each `X j` nonempty), then
`∑ j ∈ S, (sSup (Set.range (f j)) - sInf (Set.range (f j))) ≤ 2 * B`. -/
theorem sum_oscillation_le_two_mul_of_abs_sum_le [∀ j, Nonempty (X j)] (S : Finset ι)
    (f : ∀ j : ι, X j → ℝ) (B : ℝ) (hB : ∀ x : ∀ j, X j, |∑ j ∈ S, f j (x j)| ≤ B) :
    ∑ j ∈ S, (sSup (Set.range (f j)) - sInf (Set.range (f j))) ≤ 2 * B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε / (2 * ((S.card : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hhi : ∀ j ∈ S, ∃ a : X j, sSup (Set.range (f j)) - δ < f j a := fun j _ ↦
    let ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_lt_csSup (Set.range_nonempty (f j)) (by linarith)
    ⟨a, ha⟩
  have hlo : ∀ j ∈ S, ∃ b : X j, f j b < sInf (Set.range (f j)) + δ := fun j _ ↦
    let ⟨_, ⟨b, rfl⟩, hb⟩ := exists_lt_of_csInf_lt (Set.range_nonempty (f j)) (by linarith)
    ⟨b, hb⟩
  classical
  let x : ∀ j, X j := fun j ↦ if hj : j ∈ S then (hhi j hj).choose else Classical.arbitrary (X j)
  let y : ∀ j, X j := fun j ↦ if hj : j ∈ S then (hlo j hj).choose else Classical.arbitrary (X j)
  have hdiff : ∑ j ∈ S, (f j (x j) - f j (y j)) ≤ 2 * B := by
    rw [Finset.sum_sub_distrib]; linarith [(abs_le.mp (hB x)).2, (abs_le.mp (hB y)).1]
  have hstep : ∀ j ∈ S, sSup (Set.range (f j)) - sInf (Set.range (f j)) ≤
      (f j (x j) - f j (y j)) + 2 * δ := fun j hj ↦ by
    have hxj : sSup (Set.range (f j)) - δ < f j (x j) := by
      simpa only [x, dite_eq_left, hj] using (hhi j hj).choose_spec
    have hyj : f j (y j) < sInf (Set.range (f j)) + δ := by
      simpa only [y, dite_eq_left, hj] using (hlo j hj).choose_spec
    linarith
  have hcard : (S.card : ℝ) * (2 * δ) ≤ ε := by
    have hpos : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
    calc (S.card : ℝ) * (2 * δ) = ε * ((S.card : ℝ) / ((S.card : ℝ) + 1)) := by
          simp only [δ]; field_simp
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith)) hε.le
      _ = ε := mul_one ε
  calc ∑ j ∈ S, (sSup (Set.range (f j)) - sInf (Set.range (f j)))
      ≤ ∑ j ∈ S, ((f j (x j) - f j (y j)) + 2 * δ) := Finset.sum_le_sum hstep
    _ = (∑ j ∈ S, (f j (x j) - f j (y j))) + S.card * (2 * δ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * B + ε := by linarith

/-- **Popoviciu `L²`-decoupling for centered bounded additive functions**: if
`|∑ j ∈ S, f j (x j)| ≤ B` on `∀ j, X j` and each active summand `f j` (`j ∈ S`) is `Q j`-a.e.
measurable with mean zero under probability measure `Q j` (hence square-integrable by
`integrable_sq_of_abs_sum_le`), then `∑ j ∈ S, Real.sqrt (∫ x, (f j x) ^ 2 ∂(Q j)) ≤ B`. -/
theorem sum_sqrt_integral_sq_le_of_abs_sum_le [∀ j, MeasurableSpace (X j)]
    (Q : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (Q j)]
    (S : Finset ι) (f : ∀ j : ι, X j → ℝ) (B : ℝ)
    (hmeas : ∀ j ∈ S, AEMeasurable (f j) (Q j))
    (hmean : ∀ j ∈ S, ∫ x, f j x ∂(Q j) = 0)
    (hB : ∀ x : ∀ j, X j, |∑ j ∈ S, f j (x j)| ≤ B) :
    ∑ j ∈ S, Real.sqrt (∫ x, (f j x) ^ 2 ∂(Q j)) ≤ B := by
  have : ∀ j, Nonempty (X j) := fun j ↦ nonempty_of_isProbabilityMeasure (Q j)
  have hcomp : ∀ j ∈ S, Real.sqrt (∫ x, (f j x) ^ 2 ∂(Q j)) ≤
      (sSup (Set.range (f j)) - sInf (Set.range (f j))) / 2 := fun j hj ↦ by
    have hba := bddAbove_range_of_abs_sum_le S f B hB hj
    have hbb := bddBelow_range_of_abs_sum_le S f B hB hj
    set hi := sSup (Set.range (f j)); set lo := sInf (Set.range (f j))
    have hosc : ∀ y y' : X j, |f j y - f j y'| ≤ hi - lo := fun y y' ↦
      abs_sub_le_iff.mpr ⟨by linarith [le_csSup hba ⟨y, rfl⟩, csInf_le hbb ⟨y', rfl⟩],
        by linarith [le_csSup hba ⟨y', rfl⟩, csInf_le hbb ⟨y, rfl⟩]⟩
    have hvar := ProbabilityTheory.variance_le_sq_of_abs_sub_le (Q j) (hmeas j hj) hosc
    rw [ProbabilityTheory.variance_eq_integral (hmeas j hj)] at hvar
    simp only [hmean j hj, sub_zero] at hvar
    have hosc_nn : 0 ≤ (hi - lo) / 2 := by
      have h0 := hosc (Classical.arbitrary (X j)) (Classical.arbitrary (X j))
      rw [sub_self, abs_zero] at h0; linarith
    exact (Real.sqrt_le_sqrt hvar).trans_eq (Real.sqrt_sq hosc_nn)
  calc ∑ j ∈ S, Real.sqrt (∫ x, (f j x) ^ 2 ∂(Q j))
      ≤ ∑ j ∈ S, (sSup (Set.range (f j)) - sInf (Set.range (f j))) / 2 := Finset.sum_le_sum hcomp
    _ = (∑ j ∈ S, (sSup (Set.range (f j)) - sInf (Set.range (f j)))) / 2 :=
        (Finset.sum_div _ _ _).symm
    _ ≤ (2 * B) / 2 :=
        div_le_div_of_nonneg_right (sum_oscillation_le_two_mul_of_abs_sum_le S f B hB) (by norm_num)
    _ = B := by ring

end Decoupling

/-! ### 3. Additive RKHS Representer Theorem and Exact Gram/SOCP Reduction -/

section AdditiveSampleProj

variable {J I X : Type*} [Finite I]
variable {H : J → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, CompleteSpace (H j)] [∀ j, RKHS ℝ (H j) X ℝ]

/-- Coordinatewise orthogonal projection onto each component's finite-sample kernel span. -/
noncomputable def additiveSampleProj (x : I → J → X) (f : ∀ j, H j) : ∀ j, H j :=
  fun j ↦ sampleProj (H j) (fun i ↦ x i j) (f j)

/-- Unfolding equation for `RKHS.additiveSampleProj`. -/
theorem additiveSampleProj_def (x : I → J → X) (f : ∀ j, H j) :
    additiveSampleProj x f = fun j ↦ sampleProj (H j) (fun i ↦ x i j) (f j) := by rfl

/-- Component evaluation of `RKHS.additiveSampleProj`. -/
@[simp, grind =]
theorem additiveSampleProj_apply (x : I → J → X) (f : ∀ j, H j) (j : J) :
    additiveSampleProj x f j = sampleProj (H j) (fun i ↦ x i j) (f j) := by rfl

/-- Each projected component lies in `sampleSubspace (H j) (fun i ↦ x i j)`. -/
theorem additiveSampleProj_mem (x : I → J → X) (f : ∀ j, H j) (j : J) :
    additiveSampleProj x f j ∈ sampleSubspace (H j) (fun i ↦ x i j) :=
  sampleProj_mem (fun i ↦ x i j) (f j)

/-- Coordinatewise sample projection preserves evaluations at every sample point `x i j`. -/
theorem additiveSampleProj_apply_sample (x : I → J → X) (f : ∀ j, H j) (i : I) (j : J) :
    additiveSampleProj x f j (x i j) = f j (x i j) := by simp

/-- Coordinatewise sample projection does not increase any component RKHS norm. -/
theorem norm_additiveSampleProj_le (x : I → J → X) (f : ∀ j, H j) (j : J) :
    ‖additiveSampleProj x f j‖ ≤ ‖f j‖ := norm_sampleProj_le (fun i ↦ x i j) (f j)

/-- Coordinatewise sample projection strictly decreases `‖f j‖` when `f j ∉ sampleSubspace`. -/
theorem norm_additiveSampleProj_lt_of_notMem {x : I → J → X} {f : ∀ j, H j} {j : J}
    (hf : f j ∉ sampleSubspace (H j) (fun i ↦ x i j)) :
    ‖additiveSampleProj x f j‖ < ‖f j‖ := norm_sampleProj_lt_of_notMem hf

end AdditiveSampleProj

section AdditiveRegObjective

variable {J I X : Type*} [Fintype J]
variable {H : J → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, RKHS ℝ (H j) X ℝ]

/-- Regularized additive empirical objective `L (fun i j ↦ f j (x i j)) + ∑ j, Ω j ‖f j‖`. -/
def additiveRegObjective (L : (I → J → ℝ) → ℝ) (Ω : J → ℝ → ℝ) (x : I → J → X)
    (f : ∀ j, H j) : ℝ :=
  L (fun i j ↦ (f j) (x i j)) + ∑ j, Ω j ‖f j‖

/-- Unfolding equation for `RKHS.additiveRegObjective`. -/
theorem additiveRegObjective_def (L : (I → J → ℝ) → ℝ) (Ω : J → ℝ → ℝ) (x : I → J → X) :
    additiveRegObjective (H := H) L Ω x = fun f ↦ L (fun i j ↦ (f j) (x i j)) + ∑ j, Ω j ‖f j‖ := by
  rfl

/-- Evaluation formula for `RKHS.additiveRegObjective`. -/
@[simp, grind =]
theorem additiveRegObjective_apply (L : (I → J → ℝ) → ℝ) (Ω : J → ℝ → ℝ) (x : I → J → X)
    (f : ∀ j, H j) :
    additiveRegObjective L Ω x f = L (fun i j ↦ (f j) (x i j)) + ∑ j, Ω j ‖f j‖ := by rfl

end AdditiveRegObjective

section AdditiveRepresenter

variable {J I X : Type*} [Fintype J] [Finite I]
variable {H : J → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, CompleteSpace (H j)] [∀ j, RKHS ℝ (H j) X ℝ]

/-- **Additive representer theorem (monotonicity)**: under nondecreasing penalties `Ω j` on
`[0, ∞)`, `additiveSampleProj x f` never increases `additiveRegObjective`. -/
theorem additiveRegObjective_sampleProj_le {L : (I → J → ℝ) → ℝ} {Ω : J → ℝ → ℝ}
    (hΩ : ∀ j, MonotoneOn (Ω j) (Set.Ici 0)) (x : I → J → X) (f : ∀ j, H j) :
    additiveRegObjective L Ω x (additiveSampleProj x f) ≤ additiveRegObjective L Ω x f := by
  simp only [additiveRegObjective_apply, additiveSampleProj_apply_sample, add_le_add_iff_left]
  exact Finset.sum_le_sum fun j _ ↦
    hΩ j (norm_nonneg _) (norm_nonneg _) (norm_additiveSampleProj_le x f j)

/-- **Additive representer theorem (strict descent)**: under strictly increasing `Ω j` on `[0, ∞)`,
projecting strictly decreases `additiveRegObjective` if some component lies outside its span. -/
theorem additiveRegObjective_sampleProj_lt_of_notMem {L : (I → J → ℝ) → ℝ} {Ω : J → ℝ → ℝ}
    (hΩ : ∀ j, StrictMonoOn (Ω j) (Set.Ici 0)) {x : I → J → X} {f : ∀ j, H j}
    (hf : ∃ j, f j ∉ sampleSubspace (H j) (fun i ↦ x i j)) :
    additiveRegObjective L Ω x (additiveSampleProj x f) < additiveRegObjective L Ω x f := by
  obtain ⟨j₀, hj₀⟩ := hf
  simp only [additiveRegObjective_apply, additiveSampleProj_apply_sample, add_lt_add_iff_left]
  exact Finset.sum_lt_sum
    (fun j _ ↦ (hΩ j).monotoneOn (norm_nonneg _) (norm_nonneg _) (norm_additiveSampleProj_le x f j))
    ⟨j₀, Finset.mem_univ j₀,
      hΩ j₀ (norm_nonneg _) (norm_nonneg _) (norm_additiveSampleProj_lt_of_notMem hj₀)⟩

/-- **Additive representer theorem (minimizers)**: under strictly increasing `Ω j` on `[0, ∞)`,
every global minimizer `f` satisfies `f j ∈ sampleSubspace (H j) (fun i ↦ x i j)` for all `j`. -/
theorem mem_sampleSubspace_of_isMinOn_additiveRegObjective {L : (I → J → ℝ) → ℝ}
    {Ω : J → ℝ → ℝ} (hΩ : ∀ j, StrictMonoOn (Ω j) (Set.Ici 0)) {x : I → J → X} {f : ∀ j, H j}
    (hmin : IsMinOn (additiveRegObjective L Ω x) Set.univ f) (j : J) :
    f j ∈ sampleSubspace (H j) (fun i ↦ x i j) := by
  by_contra hj
  exact (additiveRegObjective_sampleProj_lt_of_notMem hΩ ⟨j, hj⟩).not_ge (hmin (Set.mem_univ _))

end AdditiveRepresenter

section GramMatrix

variable {I X : Type*}
variable (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [RKHS ℝ K X ℝ]

/-- Finite-sample scalar Gram matrix `G_{i, i'} = RKHS.kernel K (pts i) (pts i') 1`. -/
noncomputable def sampleGramMatrix (pts : I → X) : Matrix I I ℝ :=
  Matrix.of fun i i' ↦ kernel K (pts i) (pts i') 1

/-- Unfolding equation for `RKHS.sampleGramMatrix`. -/
theorem sampleGramMatrix_def (pts : I → X) :
    sampleGramMatrix K pts = Matrix.of fun i i' ↦ kernel K (pts i) (pts i') 1 := by rfl

/-- Entry evaluation of `RKHS.sampleGramMatrix`. -/
@[simp, grind =]
theorem sampleGramMatrix_apply (pts : I → X) (i i' : I) :
    sampleGramMatrix K pts i i' = kernel K (pts i) (pts i') 1 := by rfl

private lemma inner_kerFun_one_eq_sampleGramMatrix (pts : I → X) (i i' : I) :
    ⟪kerFun K (pts i) 1, kerFun K (pts i') 1⟫_ℝ = sampleGramMatrix K pts i i' := by
  rw [kerFun_inner, kerFun_apply, real_inner_comm]; simp [sampleGramMatrix_apply]

/-- The finite-sample scalar Gram matrix is positive semidefinite. -/
theorem sampleGramMatrix_posSemidef (pts : I → X) : (sampleGramMatrix K pts).PosSemidef :=
  TauCeti.posSemidef_of_inner_eq (inner_kerFun_one_eq_sampleGramMatrix K pts)

/-- The finite-sample scalar Gram matrix is symmetric. -/
theorem sampleGramMatrix_isSymm (pts : I → X) : (sampleGramMatrix K pts).IsSymm :=
  (sampleGramMatrix_posSemidef K pts).isHermitian

/-- Finite linear combination `∑ i : I, α i • kerFun K (pts i) 1` of sample kernel vectors. -/
noncomputable def kernelLinComb [Fintype I] (pts : I → X) (α : I → ℝ) : K :=
  ∑ i : I, α i • kerFun K (pts i) 1

/-- Unfolding equation for `RKHS.kernelLinComb`. -/
theorem kernelLinComb_def [Fintype I] (pts : I → X) (α : I → ℝ) :
    kernelLinComb K pts α = ∑ i : I, α i • kerFun K (pts i) 1 := by rfl

/-- Zero coefficients yield the zero function. -/
@[simp]
theorem kernelLinComb_zero [Fintype I] (pts : I → X) : kernelLinComb K pts 0 = 0 := by
  simp [kernelLinComb_def]

/-- Additivity of `kernelLinComb` in the coefficient vector. -/
@[simp]
theorem kernelLinComb_add [Fintype I] (pts : I → X) (α β : I → ℝ) :
    kernelLinComb K pts (α + β) = kernelLinComb K pts α + kernelLinComb K pts β := by
  simp [kernelLinComb_def, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `kernelLinComb` in the coefficient vector. -/
@[simp]
theorem kernelLinComb_smul [Fintype I] (pts : I → X) (c : ℝ) (α : I → ℝ) :
    kernelLinComb K pts (c • α) = c • kernelLinComb K pts α := by
  simp [kernelLinComb_def, Finset.smul_sum, smul_smul]

/-- Every `kernelLinComb K pts α` belongs to `sampleSubspace K pts`. -/
theorem kernelLinComb_mem_sampleSubspace [Fintype I] (pts : I → X) (α : I → ℝ) :
    kernelLinComb K pts α ∈ sampleSubspace K pts :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (kerFun_one_mem_sampleSubspace pts i)

variable {K} in
/-- Characterization of `sampleSubspace K pts` via `kernelLinComb`. -/
theorem mem_sampleSubspace_iff_exists_kernelLinComb [Fintype I] {pts : I → X} {f : K} :
    f ∈ sampleSubspace K pts ↔ ∃ α : I → ℝ, kernelLinComb K pts α = f := by
  rw [sampleSubspace_def, Submodule.mem_span_range_iff_exists_fun]; rfl

/-- Pointwise evaluation of `kernelLinComb K pts α` at `z : X`. -/
theorem kernelLinComb_apply [Fintype I] (pts : I → X) (α : I → ℝ) (z : X) :
    kernelLinComb K pts α z = ∑ i : I, α i * kernel K z (pts i) 1 := by
  rw [← eval_apply z (kernelLinComb K pts α), kernelLinComb_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, eval_apply, kerFun_apply, smul_eq_mul]

/-- Evaluation at sample points matches the Gram product `(sampleGramMatrix K pts *ᵥ α) i`. -/
theorem kernelLinComb_apply_sample [Fintype I] (pts : I → X) (α : I → ℝ) (i : I) :
    kernelLinComb K pts α (pts i) = (sampleGramMatrix K pts *ᵥ α) i := by
  rw [kernelLinComb_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i' _ ↦ by rw [sampleGramMatrix_apply, mul_comm]

/-- Squared RKHS norm equals the Gram quadratic form `α ⬝ᵥ (sampleGramMatrix K pts *ᵥ α)`. -/
theorem norm_sq_kernelLinComb [Fintype I] (pts : I → X) (α : I → ℝ) :
    ‖kernelLinComb K pts α‖ ^ 2 = α ⬝ᵥ (sampleGramMatrix K pts *ᵥ α) := by
  rw [← real_inner_self_eq_norm_sq, kernelLinComb_def, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    inner_kerFun_one_eq_sampleGramMatrix]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i' _ ↦ by ring

/-- Exact RKHS norm formula: `‖kernelLinComb K pts α‖ = √(α ⬝ᵥ (sampleGramMatrix K pts *ᵥ α))`. -/
theorem norm_kernelLinComb [Fintype I] (pts : I → X) (α : I → ℝ) :
    ‖kernelLinComb K pts α‖ = Real.sqrt (α ⬝ᵥ (sampleGramMatrix K pts *ᵥ α)) := by
  rw [← norm_sq_kernelLinComb, Real.sqrt_sq (norm_nonneg _)]

end GramMatrix

section AdditiveGramReduction

variable {J I X : Type*} [Fintype J] [Fintype I]
variable (H : J → Type*) [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, CompleteSpace (H j)] [∀ j, RKHS ℝ (H j) X ℝ]

/-- Finite-dimensional Gram/SOCP objective corresponding to `additiveRegObjective`. -/
noncomputable def additiveGramObjective (L : (I → J → ℝ) → ℝ) (Ω : J → ℝ → ℝ)
    (x : I → J → X) (α : J → I → ℝ) : ℝ :=
  L (fun i j ↦ (sampleGramMatrix (H j) (fun i' ↦ x i' j) *ᵥ α j) i) +
    ∑ j, Ω j (Real.sqrt (α j ⬝ᵥ (sampleGramMatrix (H j) (fun i' ↦ x i' j) *ᵥ α j)))

/-- Unfolding equation for `RKHS.additiveGramObjective`. -/
theorem additiveGramObjective_def (L : (I → J → ℝ) → ℝ) (Ω : J → ℝ → ℝ)
    (x : I → J → X) (α : J → I → ℝ) :
    additiveGramObjective H L Ω x α =
      L (fun i j ↦ (sampleGramMatrix (H j) (fun i' ↦ x i' j) *ᵥ α j) i) +
        ∑ j, Ω j (Real.sqrt (α j ⬝ᵥ (sampleGramMatrix (H j) (fun i' ↦ x i' j) *ᵥ α j))) := by rfl

/-- Evaluating `additiveRegObjective` on `kernelLinComb` equals `additiveGramObjective`. -/
theorem additiveRegObjective_kernelLinComb_eq (L : (I → J → ℝ) → ℝ) (Ω : J → ℝ → ℝ)
    (x : I → J → X) (α : J → I → ℝ) :
    additiveRegObjective L Ω x (fun j ↦ kernelLinComb (H j) (fun i' ↦ x i' j) (α j)) =
      additiveGramObjective H L Ω x α := by
  rw [additiveRegObjective_apply, additiveGramObjective_def]
  congr 1
  · congr 1; ext i j; exact kernelLinComb_apply_sample (H j) (fun i' ↦ x i' j) (α j) i
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_kernelLinComb (H j) (fun i' ↦ x i' j) (α j)]

variable {H}

/-- Under monotone `Ω j` on `[0, ∞)`, every `f` admits Gram weights `α` representing
`additiveSampleProj x f` with `additiveGramObjective H L Ω x α ≤ additiveRegObjective L Ω x f`. -/
theorem exists_kernelLinComb_le_additiveRegObjective {L : (I → J → ℝ) → ℝ} {Ω : J → ℝ → ℝ}
    (hΩ : ∀ j, MonotoneOn (Ω j) (Set.Ici 0)) (x : I → J → X) (f : ∀ j, H j) :
    ∃ α : J → I → ℝ,
      (∀ j, kernelLinComb (H j) (fun i' ↦ x i' j) (α j) = additiveSampleProj x f j) ∧
        additiveGramObjective H L Ω x α ≤ additiveRegObjective L Ω x f := by
  choose α hα using fun j ↦ mem_sampleSubspace_iff_exists_kernelLinComb.mp
    (additiveSampleProj_mem x f j)
  refine ⟨α, hα, ?_⟩
  rw [← additiveRegObjective_kernelLinComb_eq H L Ω x α,
    show (fun j ↦ kernelLinComb (H j) (fun i' ↦ x i' j) (α j)) = additiveSampleProj x f from
      funext hα]
  exact additiveRegObjective_sampleProj_le hΩ x f

/-- Every global minimizer `α` of `additiveGramObjective` lifts to a global minimizer of
`additiveRegObjective` under nondecreasing penalties `Ω j` on `[0, ∞)`. -/
theorem isMinOn_additiveRegObjective_of_isMinOn_gram {L : (I → J → ℝ) → ℝ} {Ω : J → ℝ → ℝ}
    (hΩ : ∀ j, MonotoneOn (Ω j) (Set.Ici 0)) {x : I → J → X} {α : J → I → ℝ}
    (hmin : IsMinOn (additiveGramObjective H L Ω x) Set.univ α) :
    IsMinOn (additiveRegObjective L Ω x) Set.univ
      (fun j ↦ kernelLinComb (H j) (fun i' ↦ x i' j) (α j)) := by
  intro f _
  obtain ⟨β, _, hβ⟩ := exists_kernelLinComb_le_additiveRegObjective (H := H) hΩ x f
  calc additiveRegObjective L Ω x (fun j ↦ kernelLinComb (H j) (fun i' ↦ x i' j) (α j))
      = additiveGramObjective H L Ω x α := additiveRegObjective_kernelLinComb_eq H L Ω x α
    _ ≤ additiveGramObjective H L Ω x β := hmin (Set.mem_univ β)
    _ ≤ additiveRegObjective L Ω x f := hβ

/-- Under strictly increasing `Ω j` on `[0, ∞)`, every global minimizer `f` of
`additiveRegObjective` is represented identically by a global minimizer `α` of
`additiveGramObjective`. -/
theorem exists_isMinOn_gram_of_isMinOn_additiveRegObjective {L : (I → J → ℝ) → ℝ}
    {Ω : J → ℝ → ℝ} (hΩ : ∀ j, StrictMonoOn (Ω j) (Set.Ici 0)) {x : I → J → X} {f : ∀ j, H j}
    (hmin : IsMinOn (additiveRegObjective L Ω x) Set.univ f) :
    ∃ α : J → I → ℝ,
      (∀ j, kernelLinComb (H j) (fun i' ↦ x i' j) (α j) = f j) ∧
        IsMinOn (additiveGramObjective H L Ω x) Set.univ α := by
  have hmem := mem_sampleSubspace_of_isMinOn_additiveRegObjective hΩ hmin
  choose α hα using fun j ↦ mem_sampleSubspace_iff_exists_kernelLinComb.mp (hmem j)
  refine ⟨α, hα, fun β _ ↦ ?_⟩
  change additiveGramObjective H L Ω x α ≤ additiveGramObjective H L Ω x β
  rw [← additiveRegObjective_kernelLinComb_eq H L Ω x α,
    ← additiveRegObjective_kernelLinComb_eq H L Ω x β,
    show (fun j ↦ kernelLinComb (H j) (fun i' ↦ x i' j) (α j)) = f from funext hα]
  exact hmin (Set.mem_univ _)

/-- Under nondecreasing `Ω j` on `[0, ∞)`, a global minimizer `f` of `additiveRegObjective` yields
a global minimizer `α` of `additiveGramObjective` with equal optimal value. -/
theorem exists_isMinOn_gram_of_isMinOn_additiveRegObjective_of_monotone {L : (I → J → ℝ) → ℝ}
    {Ω : J → ℝ → ℝ} (hΩ : ∀ j, MonotoneOn (Ω j) (Set.Ici 0)) {x : I → J → X} {f : ∀ j, H j}
    (hmin : IsMinOn (additiveRegObjective L Ω x) Set.univ f) :
    ∃ α : J → I → ℝ,
      additiveGramObjective H L Ω x α = additiveRegObjective L Ω x f ∧
        IsMinOn (additiveGramObjective H L Ω x) Set.univ α := by
  obtain ⟨α, _, hα⟩ := exists_kernelLinComb_le_additiveRegObjective (H := H) hΩ x f
  have hge : additiveRegObjective L Ω x f ≤ additiveGramObjective H L Ω x α := by
    rw [← additiveRegObjective_kernelLinComb_eq H L Ω x α]; exact hmin (Set.mem_univ _)
  have heq : additiveGramObjective H L Ω x α = additiveRegObjective L Ω x f := le_antisymm hα hge
  refine ⟨α, heq, fun β _ ↦ ?_⟩
  change additiveGramObjective H L Ω x α ≤ additiveGramObjective H L Ω x β
  rw [heq, ← additiveRegObjective_kernelLinComb_eq H L Ω x β]; exact hmin (Set.mem_univ _)

end AdditiveGramReduction

/-! ### 4. Nontrivial Positive, Negative, and Sharpness Witnesses -/

section Witnesses

/-- Positive Mercer witness: `k ↦ (1 / 2 : ℝ) ^ k` is a Mercer eigenvalue sequence. -/
theorem isMercerEigenvalueSeq_half_pow : IsMercerEigenvalueSeq (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
  ⟨fun _ ↦ by positivity,
    antitone_nat_of_succ_le fun n ↦ by
      rw [pow_succ]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity],
    summable_geometric_of_lt_one (by norm_num) (by norm_num)⟩

/-- Positive Mercer ellipsoid witness: `Pi.single 0 (1 : ℝ)` lies in the unit ellipsoid for
`μ k = (1 / 2 : ℝ) ^ k`. -/
theorem inMercerEllipsoid_half_pow_single_zero :
    InMercerEllipsoid (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 1 (Pi.single 0 (1 : ℝ)) := by
  refine InMercerEllipsoid.of_support_lt 1 zero_le_one
    (fun k hk ↦ Pi.single_eq_of_ne (by omega) _) (fun k _ hk ↦ absurd hk (by positivity)) ?_
  simp

/-- Negative Mercer witness: the harmonic sequence `k ↦ 1 / (k + 1 : ℝ)` is not summable. -/
theorem not_isMercerEigenvalueSeq_harmonic :
    ¬ IsMercerEigenvalueSeq (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) := fun h ↦
  Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun k : ℕ ↦ 1 / (k : ℝ)) 1).mp
      (by simpa [Nat.cast_add] using h.summable))

/-- Negative ellipsoid witness: for `μ k = (1 / 2 : ℝ) ^ k`, `fun _ ↦ 1` fails
`InMercerEllipsoid μ R` for every `R : ℝ`. -/
theorem not_inMercerEllipsoid_const_one (R : ℝ) :
    ¬ InMercerEllipsoid (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) R (fun _ ↦ 1) := by
  intro h
  have htend := h.summable_div.tendsto_atTop_zero
  have hterm : (fun k : ℕ ↦ (1 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ k) = fun k : ℕ ↦ (2 : ℝ) ^ k := by
    ext k; rw [one_pow, one_div, one_div, inv_pow, inv_inv]
  rw [hterm] at htend
  linarith [ge_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ one_le_pow₀ (by norm_num))]

/-- Negative zero-eigenvalue guard witness: `Pi.single 0 (1 : ℝ)` fails `InMercerEllipsoid 0 R`
for every `R : ℝ` despite Mathlib's `1 / 0 = 0` default. -/
theorem not_inMercerEllipsoid_zero_eigenvalue (R : ℝ) :
    ¬ InMercerEllipsoid (0 : ℕ → ℝ) R (Pi.single 0 (1 : ℝ)) := fun h ↦ by
  have h0 := h.eq_zero_of_eigenvalue_eq_zero (k := 0) rfl
  simp at h0

/-- First concrete asymmetric zero-mean witness `![-1, -1, 2]` on `Fin 3`. -/
def asymZeroMeanWitnessOne : Fin 3 → ℝ := ![-1, -1, 2]

/-- Unfolding equation for `RKHS.asymZeroMeanWitnessOne`. -/
theorem asymZeroMeanWitnessOne_def : asymZeroMeanWitnessOne = ![-1, -1, 2] := by rfl

/-- Second concrete asymmetric zero-mean witness `![1, 1, -2]` on `Fin 3`. -/
def asymZeroMeanWitnessTwo : Fin 3 → ℝ := ![1, 1, -2]

/-- Unfolding equation for `RKHS.asymZeroMeanWitnessTwo`. -/
theorem asymZeroMeanWitnessTwo_def : asymZeroMeanWitnessTwo = ![1, 1, -2] := by rfl

/-- Both asymmetric witnesses have sum (hence uniform mean) equal to zero on `Fin 3`. -/
theorem asymZeroMeanWitness_mean_zero :
    (∑ i : Fin 3, asymZeroMeanWitnessOne i) = 0 ∧ (∑ i : Fin 3, asymZeroMeanWitnessTwo i) = 0 := by
  simp [asymZeroMeanWitnessOne_def, asymZeroMeanWitnessTwo_def, Fin.sum_univ_three]; norm_num

/-- Every pairwise sum `asymZeroMeanWitnessOne x₁ + asymZeroMeanWitnessTwo x₂` has `|·| ≤ 3`. -/
theorem asymZeroMeanWitness_abs_sum_le (x₁ x₂ : Fin 3) :
    |asymZeroMeanWitnessOne x₁ + asymZeroMeanWitnessTwo x₂| ≤ 3 := by
  rw [asymZeroMeanWitnessOne_def, asymZeroMeanWitnessTwo_def]
  fin_cases x₁ <;> fin_cases x₂ <;> norm_num

private lemma range_fin3_pair (g : Fin 3 → ℝ) (a b : ℝ) (h0 : g 0 = a) (h1 : g 1 = a)
    (h2 : g 2 = b) : Set.range g = ({a, b} : Set ℝ) := by
  ext y; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨0, h0⟩
  · exact ⟨2, h2⟩

/-- Oscillation sharpness: both witnesses have oscillation `3`, so their sum equals `6 = 2 * 3`. -/
theorem asymZeroMeanWitness_oscillation_sum :
    (sSup (Set.range asymZeroMeanWitnessOne) - sInf (Set.range asymZeroMeanWitnessOne)) +
      (sSup (Set.range asymZeroMeanWitnessTwo) - sInf (Set.range asymZeroMeanWitnessTwo)) = 6 := by
  have hr₁ := range_fin3_pair asymZeroMeanWitnessOne (-1) 2 (by rfl) (by rfl) (by rfl)
  have hr₂ := range_fin3_pair asymZeroMeanWitnessTwo 1 (-2) (by rfl) (by rfl) (by rfl)
  rw [hr₁, hr₂, sSup_pair, sInf_pair, sSup_pair, sInf_pair]; norm_num

/-- Sup-norm decoupling fails for centered functions: `2 + 2 = 4 > 3`. -/
theorem asymZeroMeanWitness_sup_norm_sum_gt :
    (3 : ℝ) <
      sSup (Set.range (fun i : Fin 3 ↦ |asymZeroMeanWitnessOne i|)) +
        sSup (Set.range (fun i : Fin 3 ↦ |asymZeroMeanWitnessTwo i|)) := by
  have ha₁ := range_fin3_pair (fun i ↦ |asymZeroMeanWitnessOne i|) 1 2
    (by simp [asymZeroMeanWitnessOne_def]) (by simp [asymZeroMeanWitnessOne_def])
    (by simp [asymZeroMeanWitnessOne_def])
  have ha₂ := range_fin3_pair (fun i ↦ |asymZeroMeanWitnessTwo i|) 1 2
    (by simp [asymZeroMeanWitnessTwo_def]) (by simp [asymZeroMeanWitnessTwo_def])
    (by simp [asymZeroMeanWitnessTwo_def])
  rw [ha₁, ha₂, sSup_pair]; norm_num

end Witnesses

end RKHS
