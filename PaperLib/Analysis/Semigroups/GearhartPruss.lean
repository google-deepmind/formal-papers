module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Semigroups.Spectral
public import TauCeti.Analysis.Semigroups.Resolvent.Complex

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries

/-!
# Gearhart–Prüss–Huang and Uniform Family Exponential Stability Theorems

This module develops the Hilbert-space Gearhart–Prüss–Huang spectral characterization of uniform
exponential stability for uniformly bounded complex-linear `C₀`-semigroups, together with its
quantitative and uniform-family extensions for arbitrary indexed families of `C₀`-semigroups.

Given a complex-linear `C₀`-semigroup `S` on a complex Hilbert space `H` with uniform growth bound
`S.HasGrowthBound 0 M` and an imaginary-axis resolvent bound `‖R(iω, A)‖ ≤ K` (`ω ∈ ℝ`), a Neumann
series expansion near the imaginary axis combined with the Hille–Yosida bound extends the estimate
to the open right half-plane `‖R(σ + iω, A)‖ ≤ 2 M (K + 1)` (`σ > 0`). Applying the
Hilbert-space Bochner–Plancherel theorem
(`MeasureTheory.Integrable.integral_norm_sq_bochnerFourier_eq`) and the resolvent identity between
`σ + iω` and `(σ + 1) + iω` yields an explicit `L²`-orbit bound independent of `σ > 0`, which via
the Datko–Pazy estimate produces an explicit negative growth exponent `-ω₁ < 0` and prefactor
`2 M` depending solely on `(M, K)`. Because the constants depend only on `(M, K)`, the theorem
immediately characterizes uniform exponential stability for arbitrary indexed families of
`C₀`-semigroups.

## Main declarations

* `IsUniformlyFamilyExponentiallyStable` — uniform exponential stability for an indexed family of
  `C₀`-semigroups, with `isUniformlyFamilyExponentiallyStable_def`,
  `isUniformlyFamilyExponentiallyStable_iff`, `isUniformlyFamilyExponentiallyStable_unique_iff`,
  and `IsUniformlyFamilyExponentiallyStable.isUniformlyExponentiallyStable`.
* `StronglyContinuousSemigroup.norm_resolvent_complexGenerator_le_of_imag` — right-half-plane
  resolvent extension `‖R(z, A)‖ ≤ 2 M (K + 1)` (`0 < z.re`) on any complex Banach space.
* `StronglyContinuousSemigroup.hasGrowthBound_of_resolvent_bounded_rightHalfPlane` and
  `StronglyContinuousSemigroup.hasGrowthBound_of_resolvent_bounded_imag` — quantitative
  Gearhart–Prüss–Huang stability with explicit constants depending only on `(M, K)`.
* `StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag`,
  `StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_resolvent_bddAbove_imag`,
  `StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_resolvent_limsup_imag`,
  `StronglyContinuousSemigroup.isUniformlyExponentiallyStable_resolvent_tfae`, and
  `ContractionSemigroup.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag` —
  Gearhart–Prüss–Huang characterizations on complex Hilbert spaces.
* `isUniformlyFamilyExponentiallyStable_iff_resolvent_bounded_imag` and
  `ContractionSemigroup.isUniformlyFamilyExponentiallyStable_iff_resolvent_bounded_imag` —
  uniform Gearhart–Prüss characterizations for arbitrary indexed families of uniformly bounded or
  contraction semigroups on complex Hilbert spaces.
* Concrete nontrivial witnesses on `ℂ`:
  `ofBounded_neg_one_id_complex_isUniformlyExponentiallyStable`,
  `not_id_complex_isUniformlyExponentiallyStable`, and
  `exists_and_exists_not_isUniformlyFamilyExponentiallyStable`.

## References

* Fathi Hassine, Nadia Souayeh, *Stability for coupled waves with locally disturbed Kelvin-Voigt
  damping*, arXiv:1909.09838 (2019) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal Topology InnerProductSpace

namespace TauCeti.Semigroups

/-! ### Section 1: Uniform exponential stability for indexed families -/

section FamilyStability

/-- Uniform exponential stability of an indexed family `S` of `C₀`-semigroups: there exist
constants `M ≥ 1` and `ω₀ > 0` independent of the index `i` such that every `S i` obeys the
exponential decay bound `HasGrowthBound (-ω₀) M`. -/
def IsUniformlyFamilyExponentiallyStable {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    (S : ∀ i, StronglyContinuousSemigroup (H i)) : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ i, (S i).HasGrowthBound (-ω₀) M

/-- Definitional unfolding of `IsUniformlyFamilyExponentiallyStable`. -/
theorem isUniformlyFamilyExponentiallyStable_def {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    (S : ∀ i, StronglyContinuousSemigroup (H i)) :
    IsUniformlyFamilyExponentiallyStable S =
      (∃ M : ℝ, 1 ≤ M ∧ ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ i, (S i).HasGrowthBound (-ω₀) M) :=
  (rfl)

/-- Logical unfolding of `IsUniformlyFamilyExponentiallyStable`. -/
@[simp, grind =]
theorem isUniformlyFamilyExponentiallyStable_iff {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    (S : ∀ i, StronglyContinuousSemigroup (H i)) :
    IsUniformlyFamilyExponentiallyStable S ↔
      ∃ M : ℝ, 1 ≤ M ∧ ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ i, (S i).HasGrowthBound (-ω₀) M :=
  (Iff.rfl)

/-- Every member of a uniformly exponentially stable family is uniformly exponentially stable. -/
theorem IsUniformlyFamilyExponentiallyStable.isUniformlyExponentiallyStable
    {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    {S : ∀ i, StronglyContinuousSemigroup (H i)}
    (h : IsUniformlyFamilyExponentiallyStable S) (i : ι) :
    (S i).IsUniformlyExponentiallyStable := by
  obtain ⟨M, -, ω₀, hω₀, hb⟩ := h
  exact (S i).isUniformlyExponentiallyStable_iff.mpr ⟨ω₀, hω₀, M, hb i⟩

/-- For a singleton index type `[Unique ι]`, family uniform exponential stability reduces to
uniform exponential stability of `S default`. -/
theorem isUniformlyFamilyExponentiallyStable_unique_iff {ι : Type*} [Unique ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    (S : ∀ i, StronglyContinuousSemigroup (H i)) :
    IsUniformlyFamilyExponentiallyStable S ↔ (S default).IsUniformlyExponentiallyStable := by
  refine ⟨fun h ↦ h.isUniformlyExponentiallyStable default, fun h ↦ ?_⟩
  obtain ⟨ω₀, hω₀, M, hb⟩ := (S default).isUniformlyExponentiallyStable_iff.mp h
  refine ⟨M, hb.one_le, ω₀, hω₀, fun i ↦ ?_⟩
  cases Unique.eq_default i
  exact hb

end FamilyStability

/-! ### Section 2: Right-half-plane resolvent extension -/

namespace StronglyContinuousSemigroup

section RightHalfPlaneExtension

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Right-half-plane resolvent extension**: if a complex-linear `C₀`-semigroup `S` on a complex
Banach space satisfies `S.HasGrowthBound 0 M` and its complex generator has resolvent uniformly
bounded by `K ≥ 0` on the imaginary axis `i ℝ`, then `‖R(z, A)‖ ≤ 2 M (K + 1)` throughout the
open right half-plane `{z : ℂ | 0 < z.re}`. -/
theorem norm_resolvent_complexGenerator_le_of_imag
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {M K : ℝ}
    (hb : S.HasGrowthBound 0 M) (hK : 0 ≤ K)
    (hmem : ∀ ω : ℝ,
      ((ω : ℂ) * Complex.I) ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS))
    (hbound : ∀ ω : ℝ,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K)
    {z : ℂ} (hz : 0 < z.re) :
    ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ 2 * M * (K + 1) := by
  have hM : 1 ≤ M := hb.one_le
  have hK1 : 0 < K + 1 := by linarith
  by_cases hsmall : z.re < 1 / (2 * (K + 1))
  · set lam : ℂ := (z.im : ℂ) * Complex.I
    have hsub : z - lam = (z.re : ℂ) := by
      apply Complex.ext <;> simp [lam]
    have hnorm_sub : ‖z - lam‖ = z.re := by
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg hz.le]
    have hRlam : ‖LinearPMap.resolvent (S.complexGenerator hS) lam‖ ≤ K := hbound z.im
    have hq_le : ‖z - lam‖ * ‖LinearPMap.resolvent (S.complexGenerator hS) lam‖ ≤ 1 / 2 := by
      rw [hnorm_sub]
      calc z.re * ‖LinearPMap.resolvent (S.complexGenerator hS) lam‖
          ≤ z.re * (K + 1) :=
            mul_le_mul_of_nonneg_left (hRlam.trans (by linarith)) hz.le
        _ ≤ (1 / (2 * (K + 1))) * (K + 1) :=
            mul_le_mul_of_nonneg_right hsmall.le hK1.le
        _ = 1 / 2 := by field_simp [hK1.ne']
    have hq_lt : ‖z - lam‖ * ‖LinearPMap.resolvent (S.complexGenerator hS) lam‖ < 1 :=
      hq_le.trans_lt (by norm_num)
    have hneu := LinearPMap.norm_resolvent_sub_sum_le (A := S.complexGenerator hS)
      (hmem z.im) hq_lt 0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at hneu
    have hden : (1 : ℝ) / 2 ≤
        1 - ‖z - lam‖ * ‖LinearPMap.resolvent (S.complexGenerator hS) lam‖ := by linarith
    have hle2K : ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ 2 * K := by
      calc ‖LinearPMap.resolvent (S.complexGenerator hS) z‖
          ≤ ‖LinearPMap.resolvent (S.complexGenerator hS) lam‖ /
              (1 - ‖z - lam‖ * ‖LinearPMap.resolvent (S.complexGenerator hS) lam‖) := hneu
        _ ≤ K / (1 / 2) := div_le_div₀ hK hRlam (by norm_num) hden
        _ = 2 * K := by ring
    nlinarith
  · push Not at hsmall
    have hhy := S.norm_resolvent_complexGenerator_le hS hb hz
    rw [sub_zero] at hhy
    calc ‖LinearPMap.resolvent (S.complexGenerator hS) z‖
        ≤ M / z.re := hhy
      _ ≤ M / (1 / (2 * (K + 1))) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hsmall
      _ = 2 * M * (K + 1) := by field_simp [hK1.ne']

end RightHalfPlaneExtension

/-! ### Section 3: Bochner–Plancherel `L²` orbit bound and Datko–Pazy quantitative stability -/

section QuantitativeGearhartPruss

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_realOperator_apply_le_of_hasGrowthBound_zero
    {S : StronglyContinuousSemigroup H} {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {t : ℝ} (ht : 0 ≤ t) (x : H) :
    ‖S.realOperator t x‖ ≤ M * ‖x‖ := by
  have h1 := hb.bound t ht
  rw [zero_mul, Real.exp_zero, mul_one] at h1
  exact ((S.realOperator t).le_opNorm x).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg x))

private lemma dampedOrbit_integrable
    {S : StronglyContinuousSemigroup H} {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {σ : ℝ} (hσ : 0 < σ) (x : H) :
    Integrable (fun t : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
      (fun s ↦ Real.exp (-(σ * s)) • S.realOperator s x) t) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
      (fun s ↦ Real.exp (-(σ * s)) • S.realOperator s x) t) volume := by
    refine Continuous.aestronglyMeasurable ?_ |>.indicator measurableSet_Ioi
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul
      (S.continuous_realOperator_apply x)
  have hdom_int : Integrable (fun t : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
      (fun s ↦ (M * ‖x‖) * Real.exp ((-σ) * s)) t) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_mul_Ioi (a := -σ) (neg_lt_zero.mpr hσ) 0).const_mul (M * ‖x‖)
  refine hdom_int.mono' hmeas (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem ht, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      neg_mul]
    calc Real.exp (-(σ * t)) * ‖S.realOperator t x‖
        ≤ Real.exp (-(σ * t)) * (M * ‖x‖) :=
          mul_le_mul_of_nonneg_left
            (norm_realOperator_apply_le_of_hasGrowthBound_zero hb ht.le x) (Real.exp_nonneg _)
      _ = M * ‖x‖ * Real.exp (-(σ * t)) := by ring
  · simp [Set.indicator_of_notMem ht]

private lemma dampedOrbit_memLp_two
    {S : StronglyContinuousSemigroup H} {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {σ : ℝ} (hσ : 0 < σ) (x : H) :
    MemLp (fun t : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
      (fun s ↦ Real.exp (-(σ * s)) • S.realOperator s x) t) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
      (fun s ↦ Real.exp (-(σ * s)) • S.realOperator s x) t) volume := by
    refine Continuous.aestronglyMeasurable ?_ |>.indicator measurableSet_Ioi
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul
      (S.continuous_realOperator_apply x)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hdom_int : Integrable (fun t : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
      (fun s ↦ (M * ‖x‖) ^ 2 * Real.exp ((-2 * σ) * s)) t) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_mul_Ioi (a := -2 * σ) (by linarith) 0).const_mul ((M * ‖x‖) ^ 2)
  refine hdom_int.mono' (hmeas.norm.pow 2) (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem ht, Real.norm_of_nonneg (sq_nonneg _), norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hnorm : ‖S.realOperator t x‖ ≤ M * ‖x‖ :=
      norm_realOperator_apply_le_of_hasGrowthBound_zero hb ht.le x
    have hexp : Real.exp (-(σ * t)) ^ 2 = Real.exp ((-2 * σ) * t) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    calc (Real.exp (-(σ * t)) * ‖S.realOperator t x‖) ^ 2
        = Real.exp (-(σ * t)) ^ 2 * ‖S.realOperator t x‖ ^ 2 := mul_pow _ _ 2
      _ ≤ Real.exp ((-2 * σ) * t) * (M * ‖x‖) ^ 2 := by
          rw [hexp]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (Real.exp_nonneg _)
      _ = (M * ‖x‖) ^ 2 * Real.exp ((-2 * σ) * t) := mul_comm _ _
  · simp [Set.indicator_of_notMem ht]

private lemma bochnerFourier_dampedOrbit_eq
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M) {σ : ℝ} (hσ : 0 < σ) (x : H) (ω : ℝ) :
    bochnerFourier (fun t : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
        (fun s ↦ Real.exp (-(σ * s)) • S.realOperator s x) t) ω =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        LinearPMap.resolvent (S.complexGenerator hS) ((σ : ℂ) + (ω : ℂ) * Complex.I) x := by
  rw [bochnerFourier_def, Module.finrank_self, Nat.cast_one]
  congr 1
  have hz_re : (0 : ℝ) < ((σ : ℂ) + (ω : ℂ) * Complex.I).re := by simp [hσ]
  rw [S.resolvent_complexGenerator_apply hS hb hz_re x, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem ht]
    rw [show (Real.exp (-(σ * t)) • S.realOperator t x : H) =
        (Complex.ofReal (Real.exp (-(σ * t)))) • S.realOperator t x from
          (Complex.coe_smul _ _).symm,
      smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    rw [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  · simp [Set.indicator_of_notMem ht]

private lemma setIntegral_exp_norm_sq_le
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {M K₁ : ℝ}
    (hb : S.HasGrowthBound 0 M)
    (hres : ∀ z : ℂ, 0 < z.re → ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K₁)
    {σ : ℝ} (hσ : 0 < σ) (x : H) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-2 * σ) * t) * ‖S.realOperator t x‖ ^ 2 ≤
      (1 + K₁) ^ 2 * (M ^ 2 / 2) * ‖x‖ ^ 2 := by
  let f : ℝ → H := fun t ↦
    Set.indicator (Set.Ioi (0 : ℝ)) (fun s ↦ Real.exp (-(σ * s)) • S.realOperator s x) t
  let g : ℝ → H := fun t ↦
    Set.indicator (Set.Ioi (0 : ℝ)) (fun s ↦ Real.exp (-((σ + 1) * s)) • S.realOperator s x) t
  have hf_int : Integrable f := dampedOrbit_integrable hb hσ x
  have hf₂ : MemLp f 2 volume := dampedOrbit_memLp_two hb hσ x
  have hg_int : Integrable g := dampedOrbit_integrable hb (by linarith) x
  have hg₂ : MemLp g 2 volume := dampedOrbit_memLp_two hb (by linarith) x
  have hpoint : ∀ ω : ℝ, ‖bochnerFourier f ω‖ ^ 2 ≤ (1 + K₁) ^ 2 * ‖bochnerFourier g ω‖ ^ 2 := by
    intro ω
    rw [bochnerFourier_dampedOrbit_eq S hS hb hσ x ω,
      bochnerFourier_dampedOrbit_eq S hS hb (by linarith) x ω]
    set lam : ℂ := (σ : ℂ) + (ω : ℂ) * Complex.I
    set mu : ℂ := ((σ + 1 : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    have hlam_mem : lam ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS) :=
      S.mem_continuousResolventSet_complexGenerator hS hb (by simp [lam, hσ])
    have hmu_mem : mu ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS) :=
      S.mem_continuousResolventSet_complexGenerator hS hb (by simp [mu]; linarith)
    have hsub : mu - lam = 1 := by
      dsimp only [lam, mu]
      push_cast
      ring
    have hrid := LinearPMap.resolvent_sub_resolvent_apply hlam_mem hmu_mem x
    rw [hsub, one_smul] at hrid
    have hRlam_eq : LinearPMap.resolvent (S.complexGenerator hS) lam x =
        LinearPMap.resolvent (S.complexGenerator hS) mu x +
          LinearPMap.resolvent (S.complexGenerator hS) lam
            (LinearPMap.resolvent (S.complexGenerator hS) mu x) := by
      exact eq_add_of_sub_eq' hrid
    have hnorm_R : ‖LinearPMap.resolvent (S.complexGenerator hS) lam x‖ ≤
        (1 + K₁) * ‖LinearPMap.resolvent (S.complexGenerator hS) mu x‖ := by
      calc ‖LinearPMap.resolvent (S.complexGenerator hS) lam x‖
          ≤ ‖LinearPMap.resolvent (S.complexGenerator hS) mu x‖ +
              ‖LinearPMap.resolvent (S.complexGenerator hS) lam
                (LinearPMap.resolvent (S.complexGenerator hS) mu x)‖ := by
            rw [hRlam_eq]; exact norm_add_le _ _
        _ ≤ ‖LinearPMap.resolvent (S.complexGenerator hS) mu x‖ +
              ‖LinearPMap.resolvent (S.complexGenerator hS) lam‖ *
                ‖LinearPMap.resolvent (S.complexGenerator hS) mu x‖ := by
            gcongr; exact (LinearPMap.resolvent (S.complexGenerator hS) lam).le_opNorm _
        _ ≤ ‖LinearPMap.resolvent (S.complexGenerator hS) mu x‖ +
              K₁ * ‖LinearPMap.resolvent (S.complexGenerator hS) mu x‖ := by
            gcongr; exact hres lam (by simp [lam, hσ])
        _ = (1 + K₁) * ‖LinearPMap.resolvent (S.complexGenerator hS) mu x‖ := by ring
    set c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow, mul_pow]
    calc c ^ 2 * ‖LinearPMap.resolvent (S.complexGenerator hS) lam x‖ ^ 2
        ≤ c ^ 2 * ((1 + K₁) * ‖LinearPMap.resolvent (S.complexGenerator hS) mu x‖) ^ 2 := by
          gcongr
      _ = (1 + K₁) ^ 2 * (c ^ 2 * ‖LinearPMap.resolvent (S.complexGenerator hS) mu x‖ ^ 2) := by
          ring
  have hFf_int : Integrable (fun ω : ℝ ↦ ‖bochnerFourier f ω‖ ^ 2) :=
    (hf_int.memLp_bochnerFourier_two hf₂).norm.integrable_sq
  have hFg_int : Integrable (fun ω : ℝ ↦ ‖bochnerFourier g ω‖ ^ 2) :=
    (hg_int.memLp_bochnerFourier_two hg₂).norm.integrable_sq
  have hint_le : ∫ t : ℝ, ‖f t‖ ^ 2 ≤ (1 + K₁) ^ 2 * ∫ t : ℝ, ‖g t‖ ^ 2 := by
    rw [← hf_int.integral_norm_sq_bochnerFourier_eq hf₂,
      ← hg_int.integral_norm_sq_bochnerFourier_eq hg₂, ← integral_const_mul]
    exact integral_mono hFf_int (hFg_int.const_mul _) hpoint
  have hLHS : ∫ t : ℝ, ‖f t‖ ^ 2 =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-2 * σ) * t) * ‖S.realOperator t x‖ ^ 2 := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simp only [f, Set.indicator_of_mem ht, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
        mul_pow]
      congr 1
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    · simp [f, Set.indicator_of_notMem ht]
  have hRHS : ∫ t : ℝ, ‖g t‖ ^ 2 ≤ (M ^ 2 / 2) * ‖x‖ ^ 2 := by
    have hg_eq : ∫ t : ℝ, ‖g t‖ ^ 2 =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-2 * (σ + 1)) * t) * ‖S.realOperator t x‖ ^ 2 := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Set.Ioi (0 : ℝ)
      · simp only [g, Set.indicator_of_mem ht, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
          mul_pow]
        congr 1
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
      · simp [g, Set.indicator_of_notMem ht]
    rw [hg_eq]
    have hg_sq_int : IntegrableOn
        (fun t : ℝ ↦ Real.exp ((-2 * (σ + 1)) * t) * ‖S.realOperator t x‖ ^ 2)
        (Set.Ioi (0 : ℝ)) := by
      have h1 := hg₂.norm.integrable_sq
      rw [show (fun t : ℝ ↦ ‖g t‖ ^ 2) = Set.indicator (Set.Ioi (0 : ℝ))
          (fun t ↦ Real.exp ((-2 * (σ + 1)) * t) * ‖S.realOperator t x‖ ^ 2) from by
        ext t
        by_cases ht : t ∈ Set.Ioi (0 : ℝ)
        · simp only [g, Set.indicator_of_mem ht, norm_smul,
            Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow]
          congr 1
          rw [← Real.exp_natCast_mul]
          congr 1
          ring
        · simp [g, Set.indicator_of_notMem ht]] at h1
      rwa [integrable_indicator_iff measurableSet_Ioi] at h1
    have hdom : IntegrableOn (fun t : ℝ ↦ Real.exp ((-2 : ℝ) * t) * (M * ‖x‖) ^ 2)
        (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).mul_const _
    have hle_dom : ∫ t in Set.Ioi (0 : ℝ),
          Real.exp ((-2 * (σ + 1)) * t) * ‖S.realOperator t x‖ ^ 2 ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-2 : ℝ) * t) * (M * ‖x‖) ^ 2 := by
      refine setIntegral_mono_on hg_sq_int hdom measurableSet_Ioi fun t ht ↦ ?_
      have hexp_le : Real.exp ((-2 * (σ + 1)) * t) ≤ Real.exp ((-2 : ℝ) * t) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.out])
      have hnorm_le : ‖S.realOperator t x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_realOperator_apply_le_of_hasGrowthBound_zero hb ht.out.le x) 2
      exact mul_le_mul hexp_le hnorm_le (sq_nonneg _) (Real.exp_nonneg _)
    calc ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-2 * (σ + 1)) * t) * ‖S.realOperator t x‖ ^ 2
        ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-2 : ℝ) * t) * (M * ‖x‖) ^ 2 := hle_dom
      _ = (∫ t in Set.Ioi (0 : ℝ), Real.exp ((-2 : ℝ) * t)) * (M * ‖x‖) ^ 2 :=
          integral_mul_const _ _
      _ = (-Real.exp ((-2 : ℝ) * 0) / (-2 : ℝ)) * (M * ‖x‖) ^ 2 := by
          rw [integral_exp_mul_Ioi (a := -2) (by norm_num) 0]
      _ = (M ^ 2 / 2) * ‖x‖ ^ 2 := by
          rw [mul_zero, Real.exp_zero]
          ring
  rw [← hLHS]
  calc ∫ t : ℝ, ‖f t‖ ^ 2
      ≤ (1 + K₁) ^ 2 * ∫ t : ℝ, ‖g t‖ ^ 2 := hint_le
    _ ≤ (1 + K₁) ^ 2 * ((M ^ 2 / 2) * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hRHS (sq_nonneg _)
    _ = (1 + K₁) ^ 2 * (M ^ 2 / 2) * ‖x‖ ^ 2 := by ring

private lemma setIntegral_Ioc_norm_sq_le
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {M K₁ : ℝ}
    (hb : S.HasGrowthBound 0 M)
    (hres : ∀ z : ℂ, 0 < z.re → ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K₁)
    (T : ℝ) (x : H) :
    ∫ t in Set.Ioc (0 : ℝ) T, ‖S.realOperator t x‖ ^ 2 ≤
      (1 + K₁) ^ 2 * (M ^ 2 / 2) * ‖x‖ ^ 2 := by
  set I : ℝ := ∫ t in Set.Ioc (0 : ℝ) T, ‖S.realOperator t x‖ ^ 2
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2) (Set.Icc 0 T) :=
    ((S.continuous_realOperator_apply x).norm.pow 2).continuousOn
  have hIoc_int : IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2) (Set.Ioc 0 T) :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hbound_σ : ∀ σ : ℝ, 0 < σ →
      Real.exp ((-2 * σ) * T) * I ≤ (1 + K₁) ^ 2 * (M ^ 2 / 2) * ‖x‖ ^ 2 := by
    intro σ hσ
    have hIoi_int : IntegrableOn
        (fun t : ℝ ↦ Real.exp ((-2 * σ) * t) * ‖S.realOperator t x‖ ^ 2)
        (Set.Ioi (0 : ℝ)) := by
      have h2 := (dampedOrbit_memLp_two hb hσ x).norm.integrable_sq
      rw [show (fun t : ℝ ↦ ‖Set.indicator (Set.Ioi (0 : ℝ))
          (fun s ↦ Real.exp (-(σ * s)) • S.realOperator s x) t‖ ^ 2) =
          Set.indicator (Set.Ioi (0 : ℝ))
            (fun t ↦ Real.exp ((-2 * σ) * t) * ‖S.realOperator t x‖ ^ 2) from by
        ext t
        by_cases ht : t ∈ Set.Ioi (0 : ℝ)
        · simp only [Set.indicator_of_mem ht, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
            mul_pow]
          congr 1
          rw [← Real.exp_natCast_mul]
          congr 1
          ring
        · simp [Set.indicator_of_notMem ht]] at h2
      rwa [integrable_indicator_iff measurableSet_Ioi] at h2
    have h1 : Real.exp ((-2 * σ) * T) * I =
        ∫ t in Set.Ioc (0 : ℝ) T, Real.exp ((-2 * σ) * T) * ‖S.realOperator t x‖ ^ 2 := by
      rw [integral_const_mul]
    have h2 : ∫ t in Set.Ioc (0 : ℝ) T, Real.exp ((-2 * σ) * T) * ‖S.realOperator t x‖ ^ 2 ≤
        ∫ t in Set.Ioc (0 : ℝ) T, Real.exp ((-2 * σ) * t) * ‖S.realOperator t x‖ ^ 2 := by
      refine setIntegral_mono_on (hIoc_int.const_mul _)
        (hIoi_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [ht.2])) (sq_nonneg _)
    have h3 : ∫ t in Set.Ioc (0 : ℝ) T, Real.exp ((-2 * σ) * t) * ‖S.realOperator t x‖ ^ 2 ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-2 * σ) * t) * ‖S.realOperator t x‖ ^ 2 := by
      refine setIntegral_mono_set hIoi_int (.of_forall fun t ↦ by positivity)
        Set.Ioc_subset_Ioi_self.eventuallySubset
    exact (h1.trans_le (h2.trans h3)).trans
      (setIntegral_exp_norm_sq_le S hS hb hres hσ x)
  have htend : Tendsto (fun σ : ℝ ↦ Real.exp ((-2 * σ) * T) * I) (𝓝[>] (0 : ℝ)) (𝓝 I) := by
    have h0 : Continuous fun σ : ℝ ↦ Real.exp ((-2 * σ) * T) * I :=
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
        continuous_const
    have hval : Real.exp ((-2 * (0 : ℝ)) * T) * I = I := by simp
    simpa only [hval] using (h0.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact hbound_σ σ hσ

private lemma norm_realOperator_le_half_of_resolvent_bounded
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {M K₁ : ℝ}
    (hb : S.HasGrowthBound 0 M)
    (hres : ∀ z : ℂ, 0 < z.re → ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K₁) :
    ‖S.realOperator (2 * M ^ 4 * (1 + K₁) ^ 2 + 1)‖ ≤ 1 / 2 := by
  set T₀ : ℝ := 2 * M ^ 4 * (1 + K₁) ^ 2 + 1
  have hM : 1 ≤ M := hb.one_le
  have hT₀ : 0 < T₀ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have hIoc_int : IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2) (Set.Ioc 0 T₀) :=
    (((S.continuous_realOperator_apply x).norm.pow 2).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hpoint : ∀ t ∈ Set.Ioc (0 : ℝ) T₀,
      ‖S.realOperator T₀ x‖ ^ 2 ≤ M ^ 2 * ‖S.realOperator t x‖ ^ 2 := by
    intro t ht
    have hcomp : S.realOperator T₀ x = S.realOperator (T₀ - t) (S.realOperator t x) := by
      rw [← S.realOperator_add_apply (T₀ - t) t (sub_nonneg.mpr ht.2) ht.1.le, sub_add_cancel]
    have hle : ‖S.realOperator T₀ x‖ ≤ M * ‖S.realOperator t x‖ := by
      rw [hcomp]
      exact norm_realOperator_apply_le_of_hasGrowthBound_zero hb (sub_nonneg.mpr ht.2) _
    calc ‖S.realOperator T₀ x‖ ^ 2
        ≤ (M * ‖S.realOperator t x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = M ^ 2 * ‖S.realOperator t x‖ ^ 2 := mul_pow _ _ 2
  have hint_const : ∫ _t in Set.Ioc (0 : ℝ) T₀, ‖S.realOperator T₀ x‖ ^ 2 =
      T₀ * ‖S.realOperator T₀ x‖ ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT₀.le, sub_zero]
  have hcoeff : M ^ 4 * (1 + K₁) ^ 2 / 2 ≤ T₀ / 4 := by
    dsimp only [T₀]
    linarith
  have hsq : T₀ * ‖S.realOperator T₀ x‖ ^ 2 ≤ (T₀ / 4) * ‖x‖ ^ 2 := by
    calc T₀ * ‖S.realOperator T₀ x‖ ^ 2
        = ∫ _t in Set.Ioc (0 : ℝ) T₀, ‖S.realOperator T₀ x‖ ^ 2 := hint_const.symm
      _ ≤ ∫ t in Set.Ioc (0 : ℝ) T₀, M ^ 2 * ‖S.realOperator t x‖ ^ 2 :=
          setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            (hIoc_int.const_mul _) measurableSet_Ioc hpoint
      _ = M ^ 2 * ∫ t in Set.Ioc (0 : ℝ) T₀, ‖S.realOperator t x‖ ^ 2 := integral_const_mul _ _
      _ ≤ M ^ 2 * ((1 + K₁) ^ 2 * (M ^ 2 / 2) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_Ioc_norm_sq_le S hS hb hres T₀ x) (sq_nonneg _)
      _ = (M ^ 4 * (1 + K₁) ^ 2 / 2) * ‖x‖ ^ 2 := by ring
      _ ≤ (T₀ / 4) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hnorm_sq : ‖S.realOperator T₀ x‖ ^ 2 ≤ (1 / 2 * ‖x‖) ^ 2 := by
    have hdiv : ‖S.realOperator T₀ x‖ ^ 2 ≤ (1 / 4) * ‖x‖ ^ 2 := by nlinarith
    linarith [show (1 / 2 * ‖x‖) ^ 2 = (1 / 4) * ‖x‖ ^ 2 by ring]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hnorm_sq

omit [CompleteSpace H] in
private lemma hasGrowthBound_of_norm_realOperator_le_half
    {S : StronglyContinuousSemigroup H} {M T₀ : ℝ}
    (hb : S.HasGrowthBound 0 M) (hT₀ : 0 < T₀) (hhalf : ‖S.realOperator T₀‖ ≤ 1 / 2) :
    S.HasGrowthBound (-(Real.log 2 / T₀)) (2 * M) := by
  have hM : 1 ≤ M := hb.one_le
  refine hasGrowthBound_of_bound (by linarith) fun t ht ↦ ?_
  set n : ℕ := ⌊t / T₀⌋₊
  set r : ℝ := t - (n : ℝ) * T₀
  have hr_nn : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ hT₀).mp (Nat.floor_le (div_nonneg ht hT₀.le)))
  have hr_lt : r < T₀ := by
    have hmul : t < ((n : ℝ) + 1) * T₀ := (div_lt_iff₀ hT₀).mp (Nat.lt_floor_add_one (t / T₀))
    dsimp only [r]; linarith
  have ht_eq : t = r + (n : ℝ) * T₀ := by dsimp only [r]; ring
  have hr_bound : ‖S.realOperator r‖ ≤ M := by
    simpa [zero_mul] using hb.bound r hr_nn
  have hT₀_nn : ‖S T₀.toNNReal‖ ≤ 1 / 2 := by rwa [← S.realOperator_def]
  have hn_bound : ‖S.realOperator ((n : ℝ) * T₀)‖ ≤ (1 / 2 : ℝ) ^ n := by
    have hnsmul := S.norm_map_nsmul_le_pow T₀.toNNReal hT₀_nn n
    have hcoe : ((n • T₀.toNNReal : ℝ≥0) : ℝ) = (n : ℝ) * T₀ := by
      rw [NNReal.coe_nsmul, Real.coe_toNNReal T₀ hT₀.le, nsmul_eq_mul]
    rwa [← hcoe, S.realOperator_coe]
  have hpow_le : (1 / 2 : ℝ) ^ n ≤ 2 * Real.exp (-(Real.log 2 / T₀) * t) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : (1 / 2 : ℝ) ^ n = Real.exp (-((n : ℝ) * Real.log 2)) := by
      rw [one_div, inv_pow, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    have h2 : 2 * Real.exp (-(Real.log 2 / T₀) * t) =
        Real.exp (Real.log 2 - (Real.log 2 / T₀) * t) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num), neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    rw [h1, h2]
    refine Real.exp_le_exp.mpr ?_
    have hdiv : t / T₀ - 1 < (n : ℝ) := by
      have hlt : t / T₀ < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / T₀)
      linarith
    have hmul : (t / T₀ - 1) * Real.log 2 ≤ (n : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hdiv.le hlog2.le
    have hrew : (t / T₀ - 1) * Real.log 2 = (Real.log 2 / T₀) * t - Real.log 2 := by ring
    linarith
  calc ‖S.realOperator t‖
      = ‖S.realOperator (r + (n : ℝ) * T₀)‖ := by rw [← ht_eq]
    _ ≤ ‖S.realOperator r‖ * ‖S.realOperator ((n : ℝ) * T₀)‖ :=
        S.norm_realOperator_add_le r ((n : ℝ) * T₀) hr_nn (by positivity)
    _ ≤ M * (1 / 2 : ℝ) ^ n := mul_le_mul hr_bound hn_bound (norm_nonneg _) (by linarith)
    _ ≤ M * (2 * Real.exp (-(Real.log 2 / T₀) * t)) :=
        mul_le_mul_of_nonneg_left hpow_le (by linarith)
    _ = 2 * M * Real.exp (-(Real.log 2 / T₀) * t) := by ring

/-- **Quantitative Gearhart–Prüss–Huang stability (right-half-plane form)**: if a complex-linear
`C₀`-semigroup `S` on a complex Hilbert space obeys `S.HasGrowthBound 0 M` and its complex
resolvent is uniformly bounded by `K₁` on the open right half-plane `{z : ℂ | 0 < z.re}`,
then `S` obeys an explicit negative growth bound whose decay rate and prefactor depend solely on
`(M, K₁)`. -/
theorem hasGrowthBound_of_resolvent_bounded_rightHalfPlane
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {M K₁ : ℝ}
    (hb : S.HasGrowthBound 0 M)
    (hres : ∀ z : ℂ, 0 < z.re → ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K₁) :
    S.HasGrowthBound
      (-(Real.log 2 / (2 * M ^ 4 * (1 + K₁) ^ 2 + 1))) (2 * M) :=
  hasGrowthBound_of_norm_realOperator_le_half hb
    (by have := hb.one_le; positivity)
    (norm_realOperator_le_half_of_resolvent_bounded S hS hb hres)

/-- **Quantitative Gearhart–Prüss–Huang stability (imaginary-axis form)**: if a complex-linear
`C₀`-semigroup `S` on a complex Hilbert space obeys `S.HasGrowthBound 0 M` and its complex
resolvent exists on `i ℝ` with uniform bound `‖R(iω, A)‖ ≤ K` (`0 ≤ K`), then `S` satisfies an
explicit exponential decay bound with constants depending solely on `(M, K)`. -/
theorem hasGrowthBound_of_resolvent_bounded_imag
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {M K : ℝ}
    (hb : S.HasGrowthBound 0 M) (hK : 0 ≤ K)
    (hmem : ∀ ω : ℝ,
      ((ω : ℂ) * Complex.I) ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS))
    (hbound : ∀ ω : ℝ,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K) :
    S.HasGrowthBound
      (-(Real.log 2 / (2 * M ^ 4 * (1 + 2 * M * (K + 1)) ^ 2 + 1))) (2 * M) :=
  hasGrowthBound_of_resolvent_bounded_rightHalfPlane S hS hb
    (fun _ hz ↦ norm_resolvent_complexGenerator_le_of_imag S hS hb hK hmem hbound hz)

end QuantitativeGearhartPruss

/-! ### Section 4: Gearhart–Prüss–Huang characterizations on a complex Hilbert space -/

section GearhartPrussSingle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Gearhart–Prüss–Huang Theorem**: a uniformly bounded complex-linear `C₀`-semigroup `S` on a
complex Hilbert space is uniformly exponentially stable if and only if the imaginary axis lies in
the resolvent set of its complex generator and `‖R(iω, A)‖` is uniformly bounded on `ℝ`. -/
theorem isUniformlyExponentiallyStable_iff_resolvent_bounded_imag
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M) :
    S.IsUniformlyExponentiallyStable ↔
      (∀ ω : ℝ,
        ((ω : ℂ) * Complex.I) ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) ∧
        ∃ K : ℝ, ∀ ω : ℝ,
          ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K := by
  constructor
  · intro hstab
    obtain ⟨ε, hε, M₀, hb₀⟩ := S.isUniformlyExponentiallyStable_iff.mp hstab
    refine ⟨fun ω ↦ S.mem_continuousResolventSet_complexGenerator hS hb₀ (by simp [hε]),
      M₀ / ε, fun ω ↦ ?_⟩
    simpa [sub_neg_eq_add] using S.norm_resolvent_complexGenerator_le hS hb₀
      (lambda := (ω : ℂ) * Complex.I) (by simp [hε])
  · rintro ⟨hmem, K, hbound⟩
    set K' : ℝ := max K 0
    have hK' : 0 ≤ K' := le_max_right K 0
    have hbound' : ∀ ω : ℝ,
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K' :=
      fun ω ↦ (hbound ω).trans (le_max_left K 0)
    have hgb := S.hasGrowthBound_of_resolvent_bounded_imag hS hb hK' hmem hbound'
    have hM : 1 ≤ M := hb.one_le
    exact S.isUniformlyExponentiallyStable_iff.mpr
      ⟨Real.log 2 / (2 * M ^ 4 * (1 + 2 * M * (K' + 1)) ^ 2 + 1),
        div_pos (Real.log_pos (by norm_num)) (by positivity), 2 * M, hgb⟩

/-- **Gearhart–Prüss–Huang (`BddAbove` form)**: a uniformly bounded complex-linear `C₀`-semigroup
on a complex Hilbert space is uniformly exponentially stable if and only if `i ℝ ⊆ ρ(A)` and the
range of `ω ↦ ‖R(iω, A)‖` is bounded above. -/
theorem isUniformlyExponentiallyStable_iff_resolvent_bddAbove_imag
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M) :
    S.IsUniformlyExponentiallyStable ↔
      (∀ ω : ℝ,
        ((ω : ℂ) * Complex.I) ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) ∧
        BddAbove (Set.range fun ω : ℝ ↦
          ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖) := by
  rw [S.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag hS hb]
  refine and_congr_right fun _ ↦ ?_
  simp only [BddAbove, upperBounds, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    Set.Nonempty, Set.mem_ofPred_eq]

private lemma bddAbove_resolvent_imag_of_limsup_lt_top
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    (hmem : ∀ ω : ℝ,
      ((ω : ℂ) * Complex.I) ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS))
    (hlim : Filter.limsup (fun ω : ℝ ↦
      (‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ : EReal))
      (Filter.cocompact ℝ) < ⊤) :
    ∃ K : ℝ, ∀ ω : ℝ,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K := by
  set f : ℝ → ℝ := fun ω ↦ ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖
  have hlt_top : ∃ a : ℝ,
      Filter.limsup (fun ω : ℝ ↦ (f ω : EReal)) (Filter.cocompact ℝ) < (a : EReal) := by
    rcases eq_or_ne (Filter.limsup (fun ω : ℝ ↦ (f ω : EReal)) (Filter.cocompact ℝ)) ⊥ with
      hbot | hne_bot
    · exact ⟨0, by rw [hbot]; exact EReal.bot_lt_coe 0⟩
    · have hne_top : Filter.limsup (fun ω : ℝ ↦ (f ω : EReal)) (Filter.cocompact ℝ) ≠ ⊤ :=
        hlim.ne
      set r : ℝ := (Filter.limsup (fun ω : ℝ ↦ (f ω : EReal)) (Filter.cocompact ℝ)).toReal
      refine ⟨r + 1, ?_⟩
      rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_lt_coe_iff]
      linarith
  obtain ⟨a, ha⟩ := hlt_top
  have hev : ∀ᶠ ω in Filter.cocompact ℝ, (f ω : EReal) < (a : EReal) :=
    Filter.eventually_lt_of_limsup_lt ha
  rw [Filter.hasBasis_cocompact.eventually_iff] at hev
  obtain ⟨s, hs_comp, hs_out⟩ := hev
  obtain ⟨R, hR⟩ := hs_comp.isBounded.subset_closedBall (0 : ℝ)
  have hcont_res : Continuous (fun ω : ℝ ↦
      LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)) := by
    have hcontOn : ContinuousOn (LinearPMap.resolvent (S.complexGenerator hS))
        (LinearPMap.continuousResolventSet (S.complexGenerator hS)) :=
      (LinearPMap.analyticOnNhd_resolvent (S.complexGenerator hS)).continuousOn
    exact hcontOn.comp_continuous (Complex.continuous_ofReal.mul continuous_const) hmem
  have hcont_f : Continuous f := hcont_res.norm
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -max R 0) (b := max R 0)).exists_bound_of_continuousOn
    hcont_f.continuousOn
  refine ⟨max C a, fun ω ↦ ?_⟩
  by_cases hω : ω ∈ Set.Icc (-max R 0) (max R 0)
  · have hle : f ω ≤ C := by
      have h1 := hC ω hω
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact hle.trans (le_max_left C a)
  · have hnot_mem : ω ∉ s := by
      intro hmem_s
      have hball : ω ∈ Metric.closedBall (0 : ℝ) R := hR hmem_s
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hball
      exact hω ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
    have hlt : f ω < a := EReal.coe_lt_coe_iff.mp (hs_out hnot_mem)
    exact hlt.le.trans (le_max_right C a)

/-- **Gearhart–Prüss–Huang (`limsup` form)**: a uniformly bounded complex-linear `C₀`-semigroup on
a complex Hilbert space is uniformly exponentially stable if and only if `i ℝ ⊆ ρ(A)` and
`limsup_{|ω| → ∞} ‖R(iω, A)‖ < ∞`. -/
theorem isUniformlyExponentiallyStable_iff_resolvent_limsup_imag
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M) :
    S.IsUniformlyExponentiallyStable ↔
      (∀ ω : ℝ,
        ((ω : ℂ) * Complex.I) ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) ∧
        Filter.limsup (fun ω : ℝ ↦
          (‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ : EReal))
          (Filter.cocompact ℝ) < ⊤ := by
  rw [S.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag hS hb]
  refine and_congr_right fun hmem ↦ ⟨?_, bddAbove_resolvent_imag_of_limsup_lt_top S hS hmem⟩
  rintro ⟨K, hK⟩
  have hle : Filter.limsup (fun ω : ℝ ↦
      (‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ : EReal))
      (Filter.cocompact ℝ) ≤ (K : EReal) :=
    Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩
      (.of_forall fun ω ↦ EReal.coe_le_coe_iff.mpr (hK ω))
  exact hle.trans_lt (EReal.coe_lt_top K)

/-- Four-way Gearhart–Prüss–Huang equivalence for a uniformly bounded complex-linear `C₀`-semigroup
on a complex Hilbert space. -/
theorem isUniformlyExponentiallyStable_resolvent_tfae
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M) :
    List.TFAE
      [ S.IsUniformlyExponentiallyStable,
        (∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈
            LinearPMap.continuousResolventSet (S.complexGenerator hS)) ∧
          ∃ K : ℝ, ∀ ω : ℝ,
            ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K,
        (∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈
            LinearPMap.continuousResolventSet (S.complexGenerator hS)) ∧
          BddAbove (Set.range fun ω : ℝ ↦
            ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖),
        (∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈
            LinearPMap.continuousResolventSet (S.complexGenerator hS)) ∧
          Filter.limsup (fun ω : ℝ ↦
            (‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ : EReal))
            (Filter.cocompact ℝ) < ⊤ ] := by
  tfae_have 1 ↔ 2 := S.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag hS hb
  tfae_have 1 ↔ 3 := S.isUniformlyExponentiallyStable_iff_resolvent_bddAbove_imag hS hb
  tfae_have 1 ↔ 4 := S.isUniformlyExponentiallyStable_iff_resolvent_limsup_imag hS hb
  tfae_finish

end GearhartPrussSingle

end StronglyContinuousSemigroup

/-- **Gearhart–Prüss–Huang for a contraction semigroup**: a complex-linear contraction semigroup on
a complex Hilbert space is uniformly exponentially stable if and only if `i ℝ ⊆ ρ(A)` and
`‖R(iω, A)‖` is uniformly bounded on `ℝ`. -/
theorem ContractionSemigroup.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      (∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈
          LinearPMap.continuousResolventSet
            (S.toStronglyContinuousSemigroup.complexGenerator hS)) ∧
        ∃ K : ℝ, ∀ ω : ℝ,
          ‖LinearPMap.resolvent (S.toStronglyContinuousSemigroup.complexGenerator hS)
            ((ω : ℂ) * Complex.I)‖ ≤ K :=
  S.toStronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag hS
    S.hasGrowthBound

/-! ### Section 5: Uniform Gearhart–Prüss for arbitrary indexed families -/

section UniformGearhartPruss

/-- **Uniform Gearhart–Prüss Theorem**: an indexed family `S` of uniformly bounded complex-linear
`C₀`-semigroups on complex Hilbert spaces is uniformly exponentially stable (with index-independent
constants) if and only if `i ℝ ⊆ ρ(Aᵢ)` for every `i` and `‖R(iω, Aᵢ)‖` is bounded uniformly in
both `i` and `ω ∈ ℝ`. -/
theorem isUniformlyFamilyExponentiallyStable_iff_resolvent_bounded_imag
    {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (S : ∀ i, StronglyContinuousSemigroup (H i))
    (hS : ∀ i, (S i).IsComplexLinear)
    {M : ℝ} (hb : ∀ i, (S i).HasGrowthBound 0 M) :
    IsUniformlyFamilyExponentiallyStable S ↔
      (∀ (i : ι) (ω : ℝ),
        ((ω : ℂ) * Complex.I) ∈
          LinearPMap.continuousResolventSet ((S i).complexGenerator (hS i))) ∧
        ∃ K : ℝ, ∀ (i : ι) (ω : ℝ),
          ‖LinearPMap.resolvent ((S i).complexGenerator (hS i)) ((ω : ℂ) * Complex.I)‖ ≤ K := by
  constructor
  · rintro ⟨M₀, -, ω₀, hω₀, hb₀⟩
    refine ⟨fun i ω ↦ (S i).mem_continuousResolventSet_complexGenerator (hS i) (hb₀ i)
      (by simp [hω₀]), M₀ / ω₀, fun i ω ↦ ?_⟩
    simpa [sub_neg_eq_add] using (S i).norm_resolvent_complexGenerator_le (hS i) (hb₀ i)
      (lambda := (ω : ℂ) * Complex.I) (by simp [hω₀])
  · rintro ⟨hmem, K, hbound⟩
    set K' : ℝ := max K 0
    have hK' : 0 ≤ K' := le_max_right K 0
    set M' : ℝ := max M 1
    have hM' : 1 ≤ M' := le_max_right M 1
    refine ⟨2 * M', by linarith, Real.log 2 / (2 * M' ^ 4 * (1 + 2 * M' * (K' + 1)) ^ 2 + 1),
      div_pos (Real.log_pos (by norm_num)) (by positivity), fun i ↦ ?_⟩
    exact (S i).hasGrowthBound_of_resolvent_bounded_imag (hS i)
      ((hb i).mono_const (le_max_left M 1)) hK' (hmem i)
      (fun ω ↦ (hbound i ω).trans (le_max_left K 0))

/-- **Uniform Gearhart–Prüss for contraction semigroups**: an indexed family of complex-linear
contraction semigroups on complex Hilbert spaces is uniformly exponentially stable if and only if
`i ℝ ⊆ ρ(Aᵢ)` for every `i` and `‖R(iω, Aᵢ)‖` is bounded uniformly in `(i, ω)`. -/
theorem ContractionSemigroup.isUniformlyFamilyExponentiallyStable_iff_resolvent_bounded_imag
    {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (S : ∀ i, ContractionSemigroup (H i))
    (hS : ∀ i, (S i).toStronglyContinuousSemigroup.IsComplexLinear) :
    IsUniformlyFamilyExponentiallyStable (fun i ↦ (S i).toStronglyContinuousSemigroup) ↔
      (∀ (i : ι) (ω : ℝ),
        ((ω : ℂ) * Complex.I) ∈
          LinearPMap.continuousResolventSet
            ((S i).toStronglyContinuousSemigroup.complexGenerator (hS i))) ∧
        ∃ K : ℝ, ∀ (i : ι) (ω : ℝ),
          ‖LinearPMap.resolvent ((S i).toStronglyContinuousSemigroup.complexGenerator (hS i))
            ((ω : ℂ) * Complex.I)‖ ≤ K :=
  TauCeti.Semigroups.isUniformlyFamilyExponentiallyStable_iff_resolvent_bounded_imag
    (fun i ↦ (S i).toStronglyContinuousSemigroup) hS (fun i ↦ (S i).hasGrowthBound)

end UniformGearhartPruss

/-! ### Section 6: Nontrivial witnesses on `ℂ` -/

section Witnesses

/-- The damped complex scalar semigroup `t ↦ exp (-t) • id` on `ℂ` is complex linear. -/
theorem ofBounded_neg_one_id_complex_isComplexLinear :
    (StronglyContinuousSemigroup.ofBounded
      (((-1 : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)).IsComplexLinear := by
  refine StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars _
    (A := (((-1 : ℂ) • ContinuousLinearMap.id ℂ ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤) ?_
  rw [StronglyContinuousSemigroup.ofBounded_generator]
  exact LinearPMap.ext (by ext x; simp) (fun x _ _ ↦ by simp)

/-- Positive nontrivial witness on `ℂ`: the damped semigroup `t ↦ exp (-t) • id` is uniformly
exponentially stable. -/
theorem ofBounded_neg_one_id_complex_isUniformlyExponentiallyStable :
    (StronglyContinuousSemigroup.ofBounded
      (((-1 : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars
        ℝ)).IsUniformlyExponentiallyStable := by
  have heq : StronglyContinuousSemigroup.ofBounded
        (((-1 : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) =
      (StronglyContinuousSemigroup.id ℂ).expShift 1 := by
    refine StronglyContinuousSemigroup.ext fun t ↦ ContinuousLinearMap.ext fun z ↦ ?_
    rw [StronglyContinuousSemigroup.ofBounded_apply_apply,
      StronglyContinuousSemigroup.expShift_apply_apply,
      StronglyContinuousSemigroup.id_apply_apply]
    have h1 : (t : ℝ) • (((-1 : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) =
        (-(1 * (t : ℝ))) • (1 : ℂ →L[ℝ] ℂ) := by
      ext w
      simp [ContinuousLinearMap.one_def, Complex.real_smul]
    rw [h1, NormedSpace.exp_real_smul_one, ContinuousLinearMap.one_def]
    rfl
  rw [heq, StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_growthBound_lt_zero,
    StronglyContinuousSemigroup.growthBound_expShift, StronglyContinuousSemigroup.growthBound_id]
  simp

/-- Negative nontrivial witness on `ℂ`: the identity semigroup on `ℂ` is not uniformly
exponentially stable. -/
theorem not_id_complex_isUniformlyExponentiallyStable :
    ¬ (StronglyContinuousSemigroup.id ℂ).IsUniformlyExponentiallyStable :=
  not_id_isUniformlyExponentiallyStable

/-- Non-vacuity and non-tautology pair for `IsUniformlyFamilyExponentiallyStable` on `ℂ`. -/
theorem exists_and_exists_not_isUniformlyFamilyExponentiallyStable :
    (∃ S : Unit → StronglyContinuousSemigroup ℂ, IsUniformlyFamilyExponentiallyStable S) ∧
      (∃ S : Unit → StronglyContinuousSemigroup ℂ, ¬ IsUniformlyFamilyExponentiallyStable S) := by
  refine ⟨⟨fun _ ↦ StronglyContinuousSemigroup.ofBounded
      (((-1 : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ), ?_⟩,
    ⟨fun _ ↦ StronglyContinuousSemigroup.id ℂ, ?_⟩⟩
  · exact (isUniformlyFamilyExponentiallyStable_unique_iff _).mpr
      ofBounded_neg_one_id_complex_isUniformlyExponentiallyStable
  · rw [isUniformlyFamilyExponentiallyStable_unique_iff]
    exact not_id_complex_isUniformlyExponentiallyStable

end Witnesses

end TauCeti.Semigroups

end
