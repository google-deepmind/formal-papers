module

public import PaperLib.Statistics.Estimation.HudsonIdentity.Basic
public import PaperLib.Statistics.Estimation.HudsonIdentity.GammaLogMoments

import PaperLib.InformationTheory.Entropy.Gamma
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Inverse Canonical-Norm Integrability and Bounds for Hudson Families

This module establishes integrability and two-sided bounds for $\mathbb{E}[\|b(X)\|^{-1}]$ in
dimension $d \ge 2$ for product measures of Hudson exponential families (including Gaussian,
unit-rate Gamma, and exponential specializations).

## Main declarations

- **Inverse canonical-norm integrability & bounds (`PaperLib.ProbabilityTheory`)**: `canonNormSq`,
  `canonNormSq_def`, `canonNormSq_apply`, `canonNormSq_nonneg`, `ae_canonNormSq_pos_pi`,
  `integrable_rpow_neg_half_canonNormSq_pi`, `integral_rpow_neg_half_canonNormSq_pi_le`,
  `le_integral_rpow_neg_half_canonNormSq_pi`,
  `HudsonExponentialFamily.integrable_rpow_neg_half_canonNormSq_pi`,
  `integrable_abs_log_rpow_neg_half_gammaMeasure`, and Gaussian, Gamma, and
  exponential specializations (`*_gaussianReal*`, `*_gammaMeasure_one*`, `*_expMeasure*`,
  `*_log_expMeasure*`).

## References

* S. B. Kologrivova, E. A. Pchelintsev, *Improved parameter estimation for a family of
  exponential distributions*, arXiv:2308.02641 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Inverse Canonical-Norm Integrability and Specializations -/

section InverseCanonNorm

/-- Canonical squared Euclidean norm `S(x) = ∑ i, b(x i) ^ 2` on `ι → ℝ`. -/
@[expose] def canonNormSq {ι : Type*} [Fintype ι] (b : ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, b (x i) ^ 2

/-- Unfolding formula for `canonNormSq`. -/
theorem canonNormSq_def {ι : Type*} [Fintype ι] (b : ℝ → ℝ) (x : ι → ℝ) :
    canonNormSq b x = ∑ i : ι, b (x i) ^ 2 := rfl

/-- Evaluation formula for `canonNormSq`. -/
@[simp, grind =] theorem canonNormSq_apply {ι : Type*} [Fintype ι] (b : ℝ → ℝ) (x : ι → ℝ) :
    canonNormSq b x = ∑ i : ι, b (x i) ^ 2 := rfl

/-- Nonnegativity of `canonNormSq b x`. -/
theorem canonNormSq_nonneg {ι : Type*} [Fintype ι] (b : ℝ → ℝ) (x : ι → ℝ) :
    0 ≤ canonNormSq b x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma exists_two_ne_indices {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) :
    ∃ i₀ i₁ : ι, i₀ ≠ i₁ :=
  let e := (Fintype.equivFin ι).symm
  ⟨e ⟨0, by omega⟩, e ⟨1, by omega⟩, fun h ↦ by have := e.injective h; simp [Fin.ext_iff] at this⟩

private lemma rpow_neg_half_canonNormSq_le_two_coord {ι : Type*} [Fintype ι]
    (b : ℝ → ℝ) {i₀ i₁ : ι} (hne : i₀ ≠ i₁) (x : ι → ℝ)
    (hb0 : b (x i₀) ≠ 0) (hb1 : b (x i₁) ≠ 0) :
    0 < canonNormSq b x ∧ (canonNormSq b x) ^ (-(1 / 2 : ℝ)) ≤
        (1 / √2) * |b (x i₀)| ^ (-(1 / 2 : ℝ)) * |b (x i₁)| ^ (-(1 / 2 : ℝ)) := by
  classical
  let u₀ := |b (x i₀)|; let u₁ := |b (x i₁)|
  have hu₀ : 0 < u₀ := abs_pos.mpr hb0; have hu₁ : 0 < u₁ := abs_pos.mpr hb1
  have hsum2 : u₀ ^ 2 + u₁ ^ 2 ≤ canonNormSq b x := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i₀, i₁} : Finset ι)) (fun i _ _ ↦ sq_nonneg (b (x i)))
    rw [Finset.sum_pair hne] at hle; simpa [u₀, u₁, sq_abs] using hle
  have hpos : 0 < 2 * u₀ * u₁ := by positivity
  have hle_S : 2 * u₀ * u₁ ≤ canonNormSq b x :=
    (by nlinarith [sq_nonneg (u₀ - u₁)] : 2 * u₀ * u₁ ≤ u₀ ^ 2 + u₁ ^ 2).trans hsum2
  refine ⟨lt_of_lt_of_le hpos hle_S,
    (Real.rpow_le_rpow_of_nonpos hpos hle_S (by norm_num : -(1 / 2 : ℝ) ≤ 0)).trans_eq ?_⟩
  rw [Real.mul_rpow (by positivity) hu₁.le, Real.mul_rpow (by norm_num) hu₀.le,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow]; simp only [one_div, u₀, u₁]

private lemma ae_all_ne_zero_pi {ι : Type*} [Fintype ι]
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] (b : ℝ → ℝ)
    (hb_ae : ∀ i, ∀ᵐ u ∂(P i), b u ≠ 0) : ∀ᵐ x ∂(Measure.pi P), ∀ i : ι, b (x i) ≠ 0 :=
  Filter.eventually_all.mpr fun i ↦ (Measure.tendsto_eval_ae_ae (μ := P)).eventually (hb_ae i)

private def twoCoordDom {ι : Type*} (b : ℝ → ℝ) (i₀ i₁ : ι) (i : ι) (u : ℝ) : ℝ :=
  by classical exact (if i = i₀ ∨ i = i₁ then |b u| ^ (-(1 / 2 : ℝ)) else 1)

private lemma integrable_twoCoordDom {ι : Type*} (P : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (b : ℝ → ℝ) {i₀ i₁ : ι}
    (hi₀ : Integrable (fun u : ℝ ↦ |b u| ^ (-(1 / 2 : ℝ))) (P i₀))
    (hi₁ : Integrable (fun u : ℝ ↦ |b u| ^ (-(1 / 2 : ℝ))) (P i₁)) (i : ι) :
    Integrable (twoCoordDom b i₀ i₁ i) (P i) := by
  classical unfold twoCoordDom; split_ifs with h
  · rcases h with rfl | rfl <;> assumption
  · exact integrable_const 1

private lemma prod_twoCoordDom {ι : Type*} [Fintype ι] (b : ℝ → ℝ) {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (x : ι → ℝ) : ∏ i : ι, twoCoordDom b i₀ i₁ i (x i) =
      |b (x i₀)| ^ (-(1 / 2 : ℝ)) * |b (x i₁)| ^ (-(1 / 2 : ℝ)) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
    Finset.prod_eq_one fun j hj ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj; simp [twoCoordDom, hj.1, hj.2]]
  simp [twoCoordDom]

private lemma ae_rpow_neg_half_canonNormSq_le_dom {ι : Type*} [Fintype ι]
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] (b : ℝ → ℝ)
    (hb_ae : ∀ i, ∀ᵐ u ∂(P i), b u ≠ 0) {i₀ i₁ : ι} (hne : i₀ ≠ i₁) :
    ∀ᵐ x ∂(Measure.pi P), (canonNormSq b x) ^ (-(1 / 2 : ℝ)) ≤
      (1 / √2) * ∏ i : ι, twoCoordDom b i₀ i₁ i (x i) := by
  filter_upwards [ae_all_ne_zero_pi P b hb_ae] with x hx
  rw [prod_twoCoordDom b hne x, ← mul_assoc]
  exact (rpow_neg_half_canonNormSq_le_two_coord b hne x (hx i₀) (hx i₁)).2

/-- Almost sure positivity of `canonNormSq b x` under a product probability measure whenever `b`
is a.s. nonzero on at least two distinct coordinates. -/
theorem ae_canonNormSq_pos_pi {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] (b : ℝ → ℝ)
    (hb_ae : ∀ i, ∀ᵐ u ∂(P i), b u ≠ 0) : ∀ᵐ x ∂(Measure.pi P), 0 < canonNormSq b x := by
  obtain ⟨i₀, i₁, hne⟩ := exists_two_ne_indices hcard
  filter_upwards [ae_all_ne_zero_pi P b hb_ae] with x hx
  exact (rpow_neg_half_canonNormSq_le_two_coord b hne x (hx i₀) (hx i₁)).1

/-- **Inverse canonical-norm integrability (two-coordinate AM–GM domination)** in dimension
`2 ≤ Fintype.card ι`. -/
theorem integrable_rpow_neg_half_canonNormSq_pi {ι : Type*} [Fintype ι]
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] (b : ℝ → ℝ)
    (hb_ae : ∀ i, ∀ᵐ u ∂(P i), b u ≠ 0) {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (hi₀ : Integrable (fun u : ℝ ↦ |b u| ^ (-(1 / 2 : ℝ))) (P i₀))
    (hi₁ : Integrable (fun u : ℝ ↦ |b u| ^ (-(1 / 2 : ℝ))) (P i₁))
    (hmeas_S : AEStronglyMeasurable (fun x : ι → ℝ ↦ (canonNormSq b x) ^ (-(1 / 2 : ℝ)))
      (Measure.pi P)) :
    Integrable (fun x : ι → ℝ ↦ (canonNormSq b x) ^ (-(1 / 2 : ℝ))) (Measure.pi P) := by
  refine ((Integrable.fintype_prod (integrable_twoCoordDom P b hi₀ hi₁)).const_mul
    (1 / √2)).mono' hmeas_S ?_
  filter_upwards [ae_rpow_neg_half_canonNormSq_le_dom P b hb_ae hne] with x hx
  rwa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (canonNormSq_nonneg b x) _)]

/-- **Two-coordinate AM–GM upper bound** on
`∫ x, (canonNormSq b x) ^ (-(1 / 2 : ℝ)) ∂Measure.pi P`. -/
theorem integral_rpow_neg_half_canonNormSq_pi_le {ι : Type*} [Fintype ι]
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] (b : ℝ → ℝ)
    (hb_ae : ∀ i, ∀ᵐ u ∂(P i), b u ≠ 0) {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (hi₀ : Integrable (fun u : ℝ ↦ |b u| ^ (-(1 / 2 : ℝ))) (P i₀))
    (hi₁ : Integrable (fun u : ℝ ↦ |b u| ^ (-(1 / 2 : ℝ))) (P i₁))
    (hmeas_S : AEStronglyMeasurable (fun x : ι → ℝ ↦ (canonNormSq b x) ^ (-(1 / 2 : ℝ)))
      (Measure.pi P)) :
    ∫ x : ι → ℝ, (canonNormSq b x) ^ (-(1 / 2 : ℝ)) ∂(Measure.pi P) ≤
      (1 / √2) * (∫ u : ℝ, |b u| ^ (-(1 / 2 : ℝ)) ∂(P i₀)) *
        (∫ u : ℝ, |b u| ^ (-(1 / 2 : ℝ)) ∂(P i₁)) := by
  classical
  refine (integral_mono_ae (integrable_rpow_neg_half_canonNormSq_pi P b hb_ae hne hi₀ hi₁ hmeas_S)
    ((Integrable.fintype_prod (integrable_twoCoordDom P b hi₀ hi₁)).const_mul (1 / √2))
    (ae_rpow_neg_half_canonNormSq_le_dom P b hb_ae hne)).trans_eq ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod (μ := P) (f := twoCoordDom b i₀ i₁),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
    Finset.prod_eq_one fun j hj ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
      simp [twoCoordDom, hj.1, hj.2, integral_const, probReal_univ]]
  simp [twoCoordDom]; ring

private lemma tangent_rpow_neg_half {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    m ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * m ^ (-(3 / 2 : ℝ)) * (t - m) ≤ t ^ (-(1 / 2 : ℝ)) := by
  let s := Real.sqrt (t / m); have hs : 0 < s := Real.sqrt_pos.mpr (div_pos ht hm)
  have ht_eq : t = m * s ^ 2 := by rw [Real.sq_sqrt (div_nonneg ht.le hm.le)]; field_simp [hm.ne']
  have hm_half : m ^ (-(1 / 2 : ℝ)) = (Real.sqrt m)⁻¹ := by
    rw [Real.rpow_neg hm.le, Real.sqrt_eq_rpow, one_div]
  have hm3 : m ^ (-(3 / 2 : ℝ)) = (Real.sqrt m)⁻¹ * m⁻¹ := by
    rw [show -(3 / 2 : ℝ) = -(1 / 2 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add hm,
      Real.rpow_neg_one, hm_half]
  have ht_half : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt m)⁻¹ * s⁻¹ := by
    rw [ht_eq, Real.mul_rpow hm.le (sq_nonneg s), hm_half, ← Real.rpow_natCast s 2,
      ← Real.rpow_mul hs.le]; norm_num [Real.rpow_neg_one]
  rw [hm_half, hm3, ht_half, ht_eq]
  have hineq : 1 - (1 / 2 : ℝ) * (s ^ 2 - 1) ≤ s⁻¹ := by
    rw [← one_div, le_div_iff₀ hs]
    nlinarith [sq_nonneg (s - 1), show (0 : ℝ) ≤ (1 / 2 : ℝ) * (s - 1) ^ 2 * (s + 2) by positivity]
  have h1 : m⁻¹ * (m * s ^ 2 - m) = s ^ 2 - 1 := by field_simp [hm.ne']
  calc (Real.sqrt m)⁻¹ - (1 / 2 : ℝ) * ((Real.sqrt m)⁻¹ * m⁻¹) * (m * s ^ 2 - m)
      = (Real.sqrt m)⁻¹ * (1 - (1 / 2 : ℝ) * (s ^ 2 - 1)) := by
          rw [mul_assoc, mul_assoc _ m⁻¹, h1]; ring
    _ ≤ (Real.sqrt m)⁻¹ * s⁻¹ :=
        mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr (Real.sqrt_nonneg m))

/-- **Jensen lower bound** on `∫ x, (canonNormSq b x) ^ (-(1 / 2 : ℝ)) ∂Measure.pi P`. -/
theorem le_integral_rpow_neg_half_canonNormSq_pi {ι : Type*} [Fintype ι]
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] (b : ℝ → ℝ)
    (hS_pos : ∀ᵐ x ∂(Measure.pi P), 0 < canonNormSq b x)
    (hS_int : Integrable (fun x : ι → ℝ ↦ (canonNormSq b x) ^ (-(1 / 2 : ℝ))) (Measure.pi P))
    (hb2_int : ∀ i, Integrable (fun u : ℝ ↦ b u ^ 2) (P i))
    (hm_pos : 0 < ∑ i : ι, ∫ u : ℝ, b u ^ 2 ∂(P i)) :
    (∑ i : ι, ∫ u : ℝ, b u ^ 2 ∂(P i)) ^ (-(1 / 2 : ℝ)) ≤
      ∫ x : ι → ℝ, (canonNormSq b x) ^ (-(1 / 2 : ℝ)) ∂(Measure.pi P) := by
  let m : ℝ := ∑ i : ι, ∫ u : ℝ, b u ^ 2 ∂(P i)
  have hcoord (i : ι) : Integrable (fun x : ι → ℝ ↦ b (x i) ^ 2) (Measure.pi P) :=
    (measurePreserving_eval P i).integrable_comp_of_integrable (hb2_int i)
  have hS_sq_int : Integrable (canonNormSq b) (Measure.pi P) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hcoord i
  have hS_sq_exp : ∫ x : ι → ℝ, canonNormSq b x ∂(Measure.pi P) = m := by
    rw [show canonNormSq b = fun x ↦ ∑ i : ι, b (x i) ^ 2 from rfl,
      integral_finsetSum Finset.univ fun i _ ↦ hcoord i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (measurePreserving_eval P i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval P i).map_eq ▸ (hb2_int i).aestronglyMeasurable)]
  have hL_int : Integrable (fun x : ι → ℝ ↦
      m ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * m ^ (-(3 / 2 : ℝ)) * (canonNormSq b x - m))
      (Measure.pi P) :=
    (integrable_const _).sub ((hS_sq_int.sub (integrable_const m)).const_mul _)
  have hL_exp : ∫ x : ι → ℝ,
      (m ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * m ^ (-(3 / 2 : ℝ)) * (canonNormSq b x - m))
      ∂(Measure.pi P) = m ^ (-(1 / 2 : ℝ)) := by
    rw [integral_sub (f := fun _ : ι → ℝ ↦ m ^ (-(1 / 2 : ℝ)))
        (g := fun x : ι → ℝ ↦ (1 / 2 : ℝ) * m ^ (-(3 / 2 : ℝ)) * (canonNormSq b x - m))
        (integrable_const _) ((hS_sq_int.sub (integrable_const m)).const_mul _),
      integral_const_mul, integral_sub hS_sq_int (integrable_const m), hS_sq_exp]; simp
  refine hL_exp.symm.trans_le (integral_mono_ae hL_int hS_int ?_)
  filter_upwards [hS_pos] with x hx; exact tangent_rpow_neg_half hm_pos hx

/-- Specialization of inverse canonical-norm integrability to any `HudsonExponentialFamily`. -/
theorem HudsonExponentialFamily.integrable_rpow_neg_half_canonNormSq_pi
    (E : HudsonExponentialFamily) {ι : Type*} [Fintype ι] (θ : ι → ℝ) (hθ : ∀ i, θ i ∈ E.paramSet)
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (hi₀ : Integrable (fun u : ℝ ↦ |E.canonStat u| ^ (-(1 / 2 : ℝ))) (E.measure (θ i₀)))
    (hi₁ : Integrable (fun u : ℝ ↦ |E.canonStat u| ^ (-(1 / 2 : ℝ))) (E.measure (θ i₁))) :
    Integrable (fun x : ι → ℝ ↦ (canonNormSq E.canonStat x) ^ (-(1 / 2 : ℝ)))
      (Measure.pi fun i ↦ E.measure (θ i)) := by
  have : ∀ i, IsProbabilityMeasure (E.measure (θ i)) := fun i ↦ E.isProbabilityMeasure (hθ i)
  have hb₀ := E.measurable_indicator_canonStat
  exact PaperLib.ProbabilityTheory.integrable_rpow_neg_half_canonNormSq_pi
    (fun i ↦ E.measure (θ i)) E.canonStat (fun i ↦ E.ae_canonStat_ne_zero (θ i)) hne hi₀ hi₁
    (E.aestronglyMeasurable_of_eqOn_support_pi θ hθ
      (by unfold canonNormSq; fun_prop : Measurable fun x : ι → ℝ ↦
        (canonNormSq (E.support.indicator E.canonStat) x) ^ (-(1 / 2 : ℝ)))
      fun x hx ↦ by congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [hx i])

private lemma sum_pos_of_card_ge_two {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {f : ι → ℝ} (hf : ∀ i, 0 < f i) : 0 < ∑ i : ι, f i :=
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  Finset.sum_pos (fun i _ ↦ hf i) Finset.univ_nonempty

private lemma integrable_rpow_neg_half_canonNormSq_pi_of_meas {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_ae : ∀ i, ∀ᵐ u ∂(P i), b u ≠ 0)
    (hint : ∀ i, Integrable (fun u : ℝ ↦ |b u| ^ (-(1 / 2 : ℝ))) (P i)) :
    Integrable (fun x : ι → ℝ ↦ (canonNormSq b x) ^ (-(1 / 2 : ℝ))) (Measure.pi P) := by
  obtain ⟨i₀, i₁, hne⟩ := exists_two_ne_indices hcard
  have hmeas_S : Measurable (fun x : ι → ℝ ↦ (canonNormSq b x) ^ (-(1 / 2 : ℝ))) := by
    unfold canonNormSq; fun_prop
  exact integrable_rpow_neg_half_canonNormSq_pi P b hb_ae hne (hint i₀) (hint i₁)
    hmeas_S.aestronglyMeasurable

private lemma canonNormSq_bounds_of_sum_sq_eq {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] {b : ℝ → ℝ} (hb_meas : Measurable b)
    (hb_ae : ∀ i, ∀ᵐ u ∂(P i), b u ≠ 0) {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (hi₀ : Integrable (fun u : ℝ ↦ |b u| ^ (-(1 / 2 : ℝ))) (P i₀))
    (hi₁ : Integrable (fun u : ℝ ↦ |b u| ^ (-(1 / 2 : ℝ))) (P i₁))
    (hb2_int : ∀ i, Integrable (fun u : ℝ ↦ b u ^ 2) (P i))
    {M : ℝ} (hM_pos : 0 < M) (hsum_sq : ∑ i : ι, ∫ u : ℝ, b u ^ 2 ∂(P i) = M) :
    M ^ (-(1 / 2 : ℝ)) ≤ ∫ x : ι → ℝ, (canonNormSq b x) ^ (-(1 / 2 : ℝ)) ∂(Measure.pi P) ∧
    ∫ x : ι → ℝ, (canonNormSq b x) ^ (-(1 / 2 : ℝ)) ∂(Measure.pi P) ≤
      (1 / √2) * (∫ u : ℝ, |b u| ^ (-(1 / 2 : ℝ)) ∂(P i₀)) *
        (∫ u : ℝ, |b u| ^ (-(1 / 2 : ℝ)) ∂(P i₁)) := by
  have hmeas_S : Measurable (fun x : ι → ℝ ↦ (canonNormSq b x) ^ (-(1 / 2 : ℝ))) := by
    unfold canonNormSq; fun_prop
  refine ⟨?_, integral_rpow_neg_half_canonNormSq_pi_le P b hb_ae hne hi₀ hi₁
    hmeas_S.aestronglyMeasurable⟩
  rw [← hsum_sq]
  exact le_integral_rpow_neg_half_canonNormSq_pi P b (ae_canonNormSq_pos_pi hcard P b hb_ae)
    (integrable_rpow_neg_half_canonNormSq_pi P b hb_ae hne hi₀ hi₁ hmeas_S.aestronglyMeasurable)
    hb2_int (hsum_sq.symm ▸ hM_pos)

private lemma integrable_abs_rpow_neg_half_gaussianReal (m : ℝ) :
    Integrable (fun x : ℝ ↦ |x| ^ (-(1 / 2 : ℝ))) (gaussianReal m 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ gaussianPDFReal m 1 x * |x| ^ (-(1 / 2 : ℝ)))
      volume := ((measurable_gaussianPDFReal m 1).mul (by fun_prop)).aestronglyMeasurable
  have hball : IntegrableOn (fun x : ℝ ↦ gaussianPDFReal m 1 x * |x| ^ (-(1 / 2 : ℝ)))
      (Metric.ball 0 1) volume := by
    refine ((TauCeti.integrableOn_norm_rpow_ball (s := -(1 / 2 : ℝ)) (E := ℝ) (mu := volume)
      (by norm_num) (R := 1)).const_mul (√(2 * π))⁻¹).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x _
    have hpdf : gaussianPDFReal m 1 x ≤ (√(2 * π))⁻¹ := by
      rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (x - m)]))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg m 1 x),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hpdf (Real.rpow_nonneg (abs_nonneg x) _)
  have hcompl : IntegrableOn (fun x : ℝ ↦ gaussianPDFReal m 1 x * |x| ^ (-(1 / 2 : ℝ)))
      (Metric.ball 0 1)ᶜ volume := by
    have hpdf_int : Integrable (gaussianPDFReal m 1) volume := by
      simpa using (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero).mp (integrable_const (1 : ℝ) : Integrable (fun _ ↦ (1 : ℝ)) (gaussianReal m 1))
    refine hpdf_int.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hx1 : 1 ≤ |x| := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt] using hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg m 1 x),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg m 1 x)
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num))
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : ℝ) 1), integrableOn_union]
  exact ⟨hball, hcompl⟩

/-- **Isotropic Gaussian specialization**: in dimension `2 ≤ Fintype.card ι`,
`x ↦ (∑ i, x i ^ 2) ^ (-(1 / 2 : ℝ))` is integrable under
`Measure.pi fun i ↦ gaussianReal (θ i) 1`. -/
theorem integrable_rpow_neg_half_canonNormSq_pi_gaussianReal {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (θ : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ (canonNormSq id x) ^ (-(1 / 2 : ℝ)))
      (Measure.pi fun i ↦ gaussianReal (θ i) 1) :=
  integrable_rpow_neg_half_canonNormSq_pi_of_meas hcard _ measurable_id
    (fun i ↦ by rw [← gaussianHudsonFamily_measure (θ i)]
                simpa using gaussianHudsonFamily.ae_canonStat_ne_zero (θ i))
    (fun i ↦ integrable_abs_rpow_neg_half_gaussianReal (θ i))

/-- **Two-sided bounds for isotropic Gaussian inverse Euclidean norm** in dimension
`2 ≤ Fintype.card ι`. -/
theorem integral_rpow_neg_half_canonNormSq_pi_gaussianReal_bounds {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (θ : ι → ℝ) {i₀ i₁ : ι} (hne : i₀ ≠ i₁) :
    ((Fintype.card ι : ℝ) + ∑ i : ι, θ i ^ 2) ^ (-(1 / 2 : ℝ)) ≤
      ∫ x : ι → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ))
        ∂(Measure.pi fun i ↦ gaussianReal (θ i) 1) ∧
    ∫ x : ι → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂(Measure.pi fun i ↦ gaussianReal (θ i) 1) ≤
      (1 / √2) * (∫ u : ℝ, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal (θ i₀) 1)) *
        (∫ u : ℝ, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal (θ i₁) 1)) := by
  let P : ι → Measure ℝ := fun i ↦ gaussianReal (θ i) 1
  have hsum_sq : ∑ i : ι, ∫ u : ℝ, id u ^ 2 ∂(P i) = (Fintype.card ι : ℝ) + ∑ i : ι, θ i ^ 2 := by
    simp_rw [show ∀ i, ∫ u : ℝ, id u ^ 2 ∂(P i) = 1 + θ i ^ 2 from fun i ↦ by
      simpa [P] using TauCeti.Probability.integral_sq_gaussianReal (θ i) 1,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hm_pos : 0 < (Fintype.card ι : ℝ) + ∑ i : ι, θ i ^ 2 := by
    have : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hcard
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (θ i)]
  have hb2 (i : ι) : Integrable (fun u : ℝ ↦ id u ^ 2) (P i) := by
    by_contra hnot; have h0 := TauCeti.Probability.integral_sq_gaussianReal (θ i) 1
    dsimp [P] at hnot; rw [integral_undef hnot] at h0; norm_num at h0; linarith [sq_nonneg (θ i)]
  exact canonNormSq_bounds_of_sum_sq_eq hcard P measurable_id
    (fun i ↦ by dsimp [P]; rw [← gaussianHudsonFamily_measure (θ i)]
                simpa using gaussianHudsonFamily.ae_canonStat_ne_zero (θ i))
    hne (integrable_abs_rpow_neg_half_gaussianReal (θ i₀))
    (integrable_abs_rpow_neg_half_gaussianReal (θ i₁)) hb2 hm_pos hsum_sq

/-- Under `gammaMeasure a r` (`a > 0`, `r > 0`), `u ↦ |log u| ^ (-(1 / 2))` is integrable. -/
theorem integrable_abs_log_rpow_neg_half_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun u : ℝ ↦ |Real.log u| ^ (-(1 / 2 : ℝ))) (gammaMeasure a r) := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha hr]
  let p := fun u ↦ r ^ a / Real.Gamma a * u ^ (a - 1) * Real.exp (-(r * u))
  let g := fun u ↦ p u * |Real.log u| ^ (-(1 / 2 : ℝ)); change IntegrableOn g (Set.Ioi 0)
  have h_base : IntegrableOn p (Set.Ioi 0) := by
    simpa [p] using (TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha hr
      (f := fun _ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
  have hmeas : AEStronglyMeasurable g volume :=
    ((by dsimp [p]; fun_prop : Measurable p).mul (by fun_prop)).aestronglyMeasurable
  have h_out : IntegrableOn g (Set.Ioi 0 \ Set.Ioc (1 / 2) 2) := by
    refine ((h_base.mono_set Set.sdiff_subset).const_mul ((Real.log 2) ^ (-(1 / 2 : ℝ)))).mono'
      hmeas.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.diff measurableSet_Ioc)] with u hu
    have hu0 : 0 < u := hu.1
    have hp_nn : 0 ≤ p u := by dsimp [p]; positivity [Real.Gamma_pos_of_pos ha]
    have hlog2 : Real.log 2 ≤ |Real.log u| := by
      simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and_or, not_le, not_lt] at hu
      rcases hu.2 with h1 | h2
      · rw [abs_of_nonpos (Real.log_nonpos hu0.le (by linarith)), ← Real.log_inv]
        have hu_inv : (2 : ℝ) ≤ u⁻¹ := by rw [le_inv_comm₀ (by norm_num) hu0]; linarith
        linarith [Real.log_le_log (by norm_num) hu_inv]
      · rw [abs_of_pos (Real.log_pos (by linarith))]; exact Real.log_le_log (by norm_num) h2.le
    dsimp [g]; rw [abs_mul, abs_of_nonneg hp_nn,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_comm (Real.log 2 ^ _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hlog2 (by norm_num)) hp_nn
  have h_mid : IntegrableOn g (Set.Ioc (1 / 2) 2) := by
    have hcont : ContinuousOn p (Set.Icc (1 / 2) 2) := by
      dsimp [p]; exact (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun u hu ↦ Or.inl (by dsimp; linarith [hu.1]))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine (((TauCeti.integrableOn_norm_sub_rpow_ball (s := -(1 / 2 : ℝ)) (E := ℝ) (mu := volume)
        (by norm_num) (x := 1) (R := 2)).mono_set fun u hu ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]).const_mul
        (max M 0 * √2)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hlog_ge : (1 / 2 : ℝ) * |u - 1| ≤ |Real.log u| := by
      rcases le_total u 1 with hu1 | hu1
      · rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1), abs_of_nonpos (by linarith)]
        linarith [Real.log_le_sub_one_of_pos hu0]
      · rw [abs_of_nonneg (Real.log_nonneg hu1), abs_of_nonneg (by linarith)]
        have hu_inv : (1 / 2 : ℝ) * (u - 1) ≤ 1 - u⁻¹ := by
          rw [le_sub_iff_add_le, ← mul_le_mul_iff_of_pos_right hu0, add_mul,
            inv_mul_cancel₀ hu0.ne', one_mul]; nlinarith [hu1, hu.2]
        linarith [Real.one_sub_inv_le_log_of_pos hu0]
    by_cases hu1 : u = 1
    · subst hu1; simp [g]
    · have hpow_le : |Real.log u| ^ (-(1 / 2 : ℝ)) ≤ √2 * |u - 1| ^ (-(1 / 2 : ℝ)) :=
        (Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hu1)))
          hlog_ge (by norm_num : -(1 / 2 : ℝ) ≤ 0)).trans_eq (by
          rw [Real.mul_rpow (by norm_num) (abs_nonneg _), one_div,
            Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num),
            inv_inv, Real.sqrt_eq_rpow]; norm_num)
      dsimp [g]; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_sub_comm, mul_assoc]
      exact mul_le_mul ((hM u ⟨hu.1.le, hu.2⟩).trans (le_max_left _ _)) hpow_le
        (Real.rpow_nonneg (abs_nonneg _) _) (le_max_right _ _)
  rw [← Set.sdiff_union_of_subset
    ((Set.Ioc_subset_Ioc_left (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans Set.Ioc_subset_Ioi_self),
    integrableOn_union]
  exact ⟨h_out, h_mid⟩

private lemma ae_log_ne_zero_gammaMeasure_one {a : ℝ} (ha : 0 < a) :
    ∀ᵐ u ∂(gammaMeasure a 1), Real.log u ≠ 0 := by
  rw [← unitGammaHudsonFamily_measure ha]
  filter_upwards [unitGammaHudsonFamily.ae_canonStat_ne_zero a] with u hu
  simpa using hu

/-- **Unit-rate Gamma specialization**: in dimension `2 ≤ Fintype.card ι`, for `∀ i, 0 < θ i`,
`x ↦ (∑ i, (Real.log (x i)) ^ 2) ^ (-(1 / 2 : ℝ))` is integrable under
`Measure.pi fun i ↦ gammaMeasure (θ i) 1`. -/
theorem integrable_rpow_neg_half_canonNormSq_pi_gammaMeasure_one {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) :
    Integrable (fun x : ι → ℝ ↦ (canonNormSq Real.log x) ^ (-(1 / 2 : ℝ)))
      (Measure.pi fun i ↦ gammaMeasure (θ i) 1) := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (θ i) 1) :=
    fun i ↦ isProbabilityMeasure_gammaMeasure (hθ i) zero_lt_one
  exact integrable_rpow_neg_half_canonNormSq_pi_of_meas hcard _ Real.measurable_log
    (fun i ↦ ae_log_ne_zero_gammaMeasure_one (hθ i))
    (fun i ↦ integrable_abs_log_rpow_neg_half_gammaMeasure (hθ i) zero_lt_one)

/-- **Two-sided bounds for unit-rate Gamma inverse logarithmic norm** in dimension
`2 ≤ Fintype.card ι`. -/
theorem integral_rpow_neg_half_canonNormSq_pi_gammaMeasure_one_bounds {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {i₀ i₁ : ι} (hne : i₀ ≠ i₁) :
    (∑ i : ι, (Real.polygamma 1 (θ i) + Real.digamma (θ i) ^ 2)) ^ (-(1 / 2 : ℝ)) ≤
      ∫ x : ι → ℝ, (canonNormSq Real.log x) ^ (-(1 / 2 : ℝ))
        ∂(Measure.pi fun i ↦ gammaMeasure (θ i) 1) ∧
    ∫ x : ι → ℝ, (canonNormSq Real.log x) ^ (-(1 / 2 : ℝ))
        ∂(Measure.pi fun i ↦ gammaMeasure (θ i) 1) ≤
      (1 / √2) * (∫ u : ℝ, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(gammaMeasure (θ i₀) 1)) *
        (∫ u : ℝ, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(gammaMeasure (θ i₁) 1)) := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (θ i) 1) :=
    fun i ↦ isProbabilityMeasure_gammaMeasure (hθ i) zero_lt_one
  refine canonNormSq_bounds_of_sum_sq_eq hcard (fun i ↦ gammaMeasure (θ i) 1) Real.measurable_log
    (fun i ↦ ae_log_ne_zero_gammaMeasure_one (hθ i)) hne
    (integrable_abs_log_rpow_neg_half_gammaMeasure (hθ i₀) zero_lt_one)
    (integrable_abs_log_rpow_neg_half_gammaMeasure (hθ i₁) zero_lt_one)
    (fun i ↦ ProbabilityTheory.integrable_sq_log_gammaMeasure (hθ i) zero_lt_one)
    (sum_pos_of_card_ge_two hcard fun i ↦ by
      have := Real.inv_add_inv_two_mul_sq_lt_polygamma_one (hθ i); have := hθ i
      have : (0 : ℝ) < 1 / θ i + 1 / (2 * θ i ^ 2) := by positivity
      nlinarith [sq_nonneg (Real.digamma (θ i))])
    (Finset.sum_congr rfl fun i _ ↦ ProbabilityTheory.integral_sq_log_gammaMeasure_one (hθ i))

private lemma expMeasure_eq_gammaMeasure_one {r : ℝ} (hr : 0 < r) :
    expMeasure r = gammaMeasure 1 r := by
  rw [← gammaHudsonFamily_measure_inv hr, gammaHudsonFamily_measure hr (inv_pos.mpr hr),
    mul_inv_cancel₀ hr.ne']

private lemma ae_id_ne_zero_expMeasure (r : ℝ) : ∀ᵐ u ∂(expMeasure r), id u ≠ 0 :=
  (TauCeti.Probability.ae_pos_expMeasure r).mono fun _ hu ↦ hu.ne'

private lemma integrable_abs_rpow_neg_half_expMeasure {r : ℝ} (hr : 0 < r) :
    Integrable (fun u : ℝ ↦ |id u| ^ (-(1 / 2 : ℝ))) (expMeasure r) := by
  refine ((TauCeti.Probability.integrable_rpow_expMeasure_iff hr (-(1 / 2 : ℝ))).mpr
    (by norm_num)).congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with u hu; simp [abs_of_pos hu]

/-- **Exponential specialization (Euclidean norm `b = id`)** in dimension `2 ≤ Fintype.card ι`. -/
theorem integrable_rpow_neg_half_canonNormSq_pi_expMeasure {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    Integrable (fun x : ι → ℝ ↦ (canonNormSq id x) ^ (-(1 / 2 : ℝ)))
      (Measure.pi fun i ↦ expMeasure (r i)) := by
  have : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (hr i)
  exact integrable_rpow_neg_half_canonNormSq_pi_of_meas hcard _ measurable_id
    (fun i ↦ ae_id_ne_zero_expMeasure (r i))
    (fun i ↦ integrable_abs_rpow_neg_half_expMeasure (hr i))

/-- **Two-sided bounds for exponential inverse Euclidean norm (`b = id`)** in dimension
`2 ≤ Fintype.card ι`. -/
theorem integral_rpow_neg_half_canonNormSq_pi_expMeasure_bounds {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {r : ι → ℝ} (hr : ∀ i, 0 < r i) {i₀ i₁ : ι} (hne : i₀ ≠ i₁) :
    (∑ i : ι, 2 / r i ^ 2) ^ (-(1 / 2 : ℝ)) ≤ ∫ x : ι → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ))
        ∂(Measure.pi fun i ↦ expMeasure (r i)) ∧
    ∫ x : ι → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂(Measure.pi fun i ↦ expMeasure (r i)) ≤
      (1 / √2) * (∫ u : ℝ, |u| ^ (-(1 / 2 : ℝ)) ∂(expMeasure (r i₀))) *
        (∫ u : ℝ, |u| ^ (-(1 / 2 : ℝ)) ∂(expMeasure (r i₁))) := by
  have : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (hr i)
  exact canonNormSq_bounds_of_sum_sq_eq hcard (fun i ↦ expMeasure (r i)) measurable_id
    (fun i ↦ ae_id_ne_zero_expMeasure (r i)) hne
    (integrable_abs_rpow_neg_half_expMeasure (hr i₀))
    (integrable_abs_rpow_neg_half_expMeasure (hr i₁))
    (fun i ↦ TauCeti.Probability.integrable_pow_expMeasure (hr i) 2)
    (sum_pos_of_card_ge_two hcard fun i ↦ by have := hr i; positivity)
    (Finset.sum_congr rfl fun i _ ↦ TauCeti.Probability.integral_sq_expMeasure (hr i))

private lemma ae_log_ne_zero_expMeasure {r : ℝ} (hr : 0 < r) :
    ∀ᵐ u ∂(expMeasure r), Real.log u ≠ 0 := by
  rw [← gammaHudsonFamily_measure_inv hr]
  filter_upwards [(gammaHudsonFamily hr).ae_canonStat_ne_zero r⁻¹] with u hu hlog
  apply hu; simp [hlog]

private lemma integrable_abs_log_rpow_neg_half_expMeasure {r : ℝ} (hr : 0 < r) :
    Integrable (fun u : ℝ ↦ |Real.log u| ^ (-(1 / 2 : ℝ))) (expMeasure r) :=
  expMeasure_eq_gammaMeasure_one hr ▸ integrable_abs_log_rpow_neg_half_gammaMeasure zero_lt_one hr

/-- **Exponential specialization (logarithmic norm `b = Real.log`)** in dimension
`2 ≤ Fintype.card ι`. -/
theorem integrable_rpow_neg_half_canonNormSq_pi_log_expMeasure {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    Integrable (fun x : ι → ℝ ↦ (canonNormSq Real.log x) ^ (-(1 / 2 : ℝ)))
      (Measure.pi fun i ↦ expMeasure (r i)) := by
  have : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (hr i)
  exact integrable_rpow_neg_half_canonNormSq_pi_of_meas hcard _ Real.measurable_log
    (fun i ↦ ae_log_ne_zero_expMeasure (hr i))
    (fun i ↦ integrable_abs_log_rpow_neg_half_expMeasure (hr i))

/-- **Two-sided bounds for exponential inverse logarithmic norm (`b = Real.log`)** in dimension
`2 ≤ Fintype.card ι`. -/
theorem integral_rpow_neg_half_canonNormSq_pi_log_expMeasure_bounds {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {r : ι → ℝ} (hr : ∀ i, 0 < r i) {i₀ i₁ : ι} (hne : i₀ ≠ i₁) :
    (∑ i : ι, (Real.polygamma 1 1 + (Real.digamma 1 - Real.log (r i)) ^ 2)) ^ (-(1 / 2 : ℝ)) ≤
      ∫ x : ι → ℝ, (canonNormSq Real.log x) ^ (-(1 / 2 : ℝ))
        ∂(Measure.pi fun i ↦ expMeasure (r i)) ∧
    ∫ x : ι → ℝ, (canonNormSq Real.log x) ^ (-(1 / 2 : ℝ))
        ∂(Measure.pi fun i ↦ expMeasure (r i)) ≤
      (1 / √2) * (∫ u : ℝ, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(expMeasure (r i₀))) *
        (∫ u : ℝ, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(expMeasure (r i₁))) := by
  have : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (hr i)
  refine canonNormSq_bounds_of_sum_sq_eq hcard (fun i ↦ expMeasure (r i)) Real.measurable_log
    (fun i ↦ ae_log_ne_zero_expMeasure (hr i)) hne
    (integrable_abs_log_rpow_neg_half_expMeasure (hr i₀))
    (integrable_abs_log_rpow_neg_half_expMeasure (hr i₁))
    (fun i ↦ expMeasure_eq_gammaMeasure_one (hr i) ▸
      ProbabilityTheory.integrable_sq_log_gammaMeasure zero_lt_one (hr i))
    (sum_pos_of_card_ge_two hcard fun i ↦ by
      have := Real.inv_add_inv_two_mul_sq_lt_polygamma_one zero_lt_one
      nlinarith [sq_nonneg (Real.digamma 1 - Real.log (r i))])
    (Finset.sum_congr rfl fun i _ ↦ expMeasure_eq_gammaMeasure_one (hr i) ▸
      ProbabilityTheory.integral_sq_log_gammaMeasure zero_lt_one (hr i))

end InverseCanonNorm

end PaperLib.ProbabilityTheory
