module

public import PaperLib.Analysis.HarmonicAnalysis.FourierLocalization

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Flat Decoupling, Bounded-Overlap Plancherel, and Exponent Reduction

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), Riesz–Thorin interpolation
and bounded-overlap orthogonality for Schwartz frequency localization on `EuclideanSpace ℝ (Fin n)`:

* **Bounded-overlap Plancherel $L^2$ orthogonality** (`eLpNorm_sum_two_le_of_bounded_overlap`): if
  at every frequency at most `B` pieces `𝓕 (f i)` are nonzero, then
  `‖∑ f_i‖_2 ≤ √B (∑ ‖f_i‖_2^2)^{1/2}`.
* **Flat $\ell^p(L^p)$ decoupling** (`flat_lp_decoupling_mult`, `flat_lp_decoupling`): via
  Riesz–Thorin interpolation between $p = 2$ and $p = \infty$ for convolution-sum multiplier
  operators on `Fin N × ℝⁿ`.
* **Exponent reduction via Riesz–Thorin** (`decoupling_interp_from_endpoint`): interpolating an
  endpoint $\ell^{p_1}(L^{p_1})$ decoupling bound (`2 < p₁`) with bounded-overlap $L^2$
  orthogonality down to any `2 ≤ p ≤ p₁`.

## Main results

* `PaperLib.MeasureTheory.eLpNorm_sum_two_le_of_bounded_overlap`
* `PaperLib.MeasureTheory.flat_lp_decoupling_mult`
* `PaperLib.MeasureTheory.flat_lp_decoupling`
* `PaperLib.MeasureTheory.decoupling_interp_from_endpoint`

## References

* J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Annals of
  Mathematics **182** (2015), 351–389, `DOI:10.4007/annals.2015.182.1.9`.
* J. Bourgain and C. Demeter, *A study guide for the $l^2$ decoupling theorem*, Chinese Annals
  of Mathematics, Series B **38** (2017), 173–200, `DOI:10.1007/s11401-016-1066-1`.
* C. Demeter, *Fourier Restriction, Decoupling, and Applications*, Cambridge University Press,
  2019, `DOI:10.1017/9781108584401`.
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory
open Complex Real FourierTransform
open scoped ENNReal NNReal ContDiff SchwartzMap RealInnerProductSpace

section FlatDecouplingAndInterpolation

/-- Bounded-overlap Plancherel $L^2$ orthogonality: if at every frequency `ξ`, at most `B` pieces
`𝓕 (f i)` are nonzero, then `‖∑ f_i‖_2 ≤ √B (∑ ‖f_i‖_2^2)^{1/2}`. -/
theorem eLpNorm_sum_two_le_of_bounded_overlap {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {B : ℕ}
    (hov : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (s.filter fun i ↦ (𝓕 (f i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ ≠ 0).card ≤ B) :
    HypersurfaceDecouplingBound s f 2 2 (Real.sqrt B) := by
  rw [hypersurfaceDecouplingBound_iff]
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  rw [h2]
  have hnorm_sq : ∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) 2 volume ^ (2 : ℝ) =
        ENNReal.ofReal (∫ ξ, ‖(𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖ ^ 2) := fun g ↦ by
    have hg_fin : eLpNorm (g : _ → ℂ) 2 volume ≠ ⊤ := (g.eLpNorm_lt_top 2 volume).ne
    rw [← ENNReal.ofReal_toReal hg_fin,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
    congr 1
    rw [← SchwartzMap.norm_toLp,
      SchwartzMap.norm_toLp' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp),
      show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      inv_mul_cancel₀ two_ne_zero, Real.rpow_one]
    simp_rw [Real.rpow_two]
    exact (SchwartzMap.integral_norm_sq_fourier g).symm
  let F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := ∑ i ∈ s, f i
  have hF_coe : (∑ i ∈ s, (f i : EuclideanSpace ℝ (Fin n) → ℂ)) = (F : _ → ℂ) := by
    ext x; simp [F]
  rw [hF_coe]
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖(𝓕 F : 𝓢(_, ℂ)) ξ‖ ^ 2 ≤ (B : ℝ) * ∑ i ∈ s, ‖(𝓕 (f i) : 𝓢(_, ℂ)) ξ‖ ^ 2 := fun ξ ↦ by
    let act := s.filter fun i ↦ (𝓕 (f i) : 𝓢(_, ℂ)) ξ ≠ 0
    have hsum_eq : (𝓕 F : 𝓢(_, ℂ)) ξ = ∑ i ∈ act, (𝓕 (f i) : 𝓢(_, ℂ)) ξ := by
      have h1 : (𝓕 F : 𝓢(_, ℂ)) ξ = ∑ i ∈ s, (𝓕 (f i) : 𝓢(_, ℂ)) ξ := by
        simp [F, FourierTransform.fourier_sum]
      rw [h1, ← Finset.sum_filter_add_sum_filter_not s
        (fun i ↦ (𝓕 (f i) : 𝓢(_, ℂ)) ξ ≠ 0)]
      have h0 : ∑ i ∈ s.filter (fun i ↦ ¬ (𝓕 (f i) : 𝓢(_, ℂ)) ξ ≠ 0),
          (𝓕 (f i) : 𝓢(_, ℂ)) ξ = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have := (Finset.mem_filter.mp hi).2; push Not at this; exact this
      rw [h0, add_zero]
    rw [hsum_eq]
    calc ‖∑ i ∈ act, (𝓕 (f i) : 𝓢(_, ℂ)) ξ‖ ^ 2
        ≤ (∑ i ∈ act, ‖(𝓕 (f i) : 𝓢(_, ℂ)) ξ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (act.card : ℝ) * ∑ i ∈ act, ‖(𝓕 (f i) : 𝓢(_, ℂ)) ξ‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (B : ℝ) * ∑ i ∈ s, ‖(𝓕 (f i) : 𝓢(_, ℂ)) ξ‖ ^ 2 := by
          refine mul_le_mul (Nat.cast_le.mpr (hov ξ))
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ sq_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg B)
  have hint_sq : ∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      Integrable (fun ξ ↦ ‖(𝓕 g : 𝓢(_, ℂ)) ξ‖ ^ 2) volume := fun g ↦ by
    have h := ((𝓕 g).memLp 2 two_ne_zero volume).integrable_norm_rpow two_ne_zero (by simp)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hint_F : Integrable (fun ξ ↦ ‖(𝓕 F : 𝓢(_, ℂ)) ξ‖ ^ 2) volume := hint_sq F
  have hint_sum : Integrable (fun ξ ↦ ∑ i ∈ s, ‖(𝓕 (f i) : 𝓢(_, ℂ)) ξ‖ ^ 2) volume :=
    integrable_finsetSum s fun i _ ↦ hint_sq (f i)
  have hint_le : ∫ ξ, ‖(𝓕 F : 𝓢(_, ℂ)) ξ‖ ^ 2 ≤
      (B : ℝ) * ∑ i ∈ s, ∫ ξ, ‖(𝓕 (f i) : 𝓢(_, ℂ)) ξ‖ ^ 2 := by
    calc ∫ ξ, ‖(𝓕 F : 𝓢(_, ℂ)) ξ‖ ^ 2
        ≤ ∫ ξ, (B : ℝ) * ∑ i ∈ s, ‖(𝓕 (f i) : 𝓢(_, ℂ)) ξ‖ ^ 2 :=
          integral_mono hint_F (hint_sum.const_mul _) hpt
      _ = (B : ℝ) * ∑ i ∈ s, ∫ ξ, ‖(𝓕 (f i) : 𝓢(_, ℂ)) ξ‖ ^ 2 := by
          rw [integral_const_mul, integral_finsetSum s fun i _ ↦ hint_sq (f i)]
  have hsq : eLpNorm (F : _ → ℂ) 2 volume ^ (2 : ℝ) ≤
      ENNReal.ofReal (B : ℝ) * ∑ i ∈ s, eLpNorm (f i : _ → ℂ) 2 volume ^ (2 : ℝ) := by
    rw [hnorm_sq F]
    simp_rw [hnorm_sq]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg B)]
    exact ENNReal.ofReal_le_ofReal hint_le
  have hpow := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg B) (by positivity),
    ← Real.sqrt_eq_rpow] at hpow
  exact hpow

/-- Product measure `Measure.count.prod volume` on `Fin N × ℝⁿ`. -/
private noncomputable abbrev prodCountVol (N n : ℕ) :
    Measure (Fin N × EuclideanSpace ℝ (Fin n)) :=
  (Measure.count : Measure (Fin N)).prod volume

private lemma aestronglyMeasurable_slice {N n : ℕ}
    {G : Fin N × EuclideanSpace ℝ (Fin n) → ℂ} (hG : AEStronglyMeasurable G (prodCountVol N n))
    (i : Fin N) : AEStronglyMeasurable (fun x ↦ G (i, x)) volume := by
  have hae := Measure.ae_ae_of_ae_prod hG.ae_eq_mk
  rw [Measure.ae_count_iff] at hae
  exact ⟨fun x ↦ hG.mk G (i, x), hG.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left,
    hae i⟩

private lemma eLpNorm_prodCountVol_eq_sum {N n : ℕ}
    {G : Fin N × EuclideanSpace ℝ (Fin n) → ℂ} (hG : AEStronglyMeasurable G (prodCountVol N n))
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) :
    eLpNorm G p (prodCountVol N n) =
      (∑ i : Fin N, eLpNorm (fun x ↦ G (i, x)) p volume ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hG]
  congr 1
  rw [lintegral_prod _ (hG.eNorm.pow_const p.toReal), lintegral_count, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (aestronglyMeasurable_slice hG i),
    ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]

private lemma eLpNorm_slice_le_prodCountVol_top {N n : ℕ}
    {G : Fin N × EuclideanSpace ℝ (Fin n) → ℂ} (hG : AEStronglyMeasurable G (prodCountVol N n))
    (i : Fin N) :
    eLpNorm (fun x ↦ G (i, x)) ⊤ volume ≤ eLpNorm G ⊤ (prodCountVol N n) := by
  rw [eLpNorm_exponent_top (aestronglyMeasurable_slice hG i), eLpNorm_exponent_top hG]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  have hae := Measure.ae_ae_of_ae_prod (ae_le_eLpNormEssSup (f := G) (μ := prodCountVol N n))
  rw [Measure.ae_count_iff] at hae
  exact hae i

private lemma eLpNorm_slice_le_prodCountVol {N n : ℕ}
    {G : Fin N × EuclideanSpace ℝ (Fin n) → ℂ} (hG : AEStronglyMeasurable G (prodCountVol N n))
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) (i : Fin N) :
    eLpNorm (fun x ↦ G (i, x)) p volume ≤ eLpNorm G p (prodCountVol N n) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [eLpNorm_prodCountVol_eq_sum hG hp0 hp_top]
  calc eLpNorm (fun x ↦ G (i, x)) p volume
      = (eLpNorm (fun x ↦ G (i, x)) p volume ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    _ ≤ (∑ j : Fin N, eLpNorm (fun x ↦ G (j, x)) p volume ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow
          (Finset.single_le_sum
            (f := fun j : Fin N ↦ eLpNorm (fun x ↦ G (j, x)) p volume ^ p.toReal)
            (fun _ _ ↦ zero_le) (Finset.mem_univ i))
          (by positivity)

/-- Pointwise raw convolution-sum operator `G ↦ ∑ i, (𝓕⁻ (m i)) ⋆ G(i, ·)`. -/
private noncomputable def convSumRaw {N n : ℕ}
    (m : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (G : Fin N × EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ i : Fin N, ∫ y, (𝓕⁻ (m i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x - y) * G (i, y)

private lemma convSumRaw_integrable_slice {N n : ℕ}
    (m : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (G : SimpleFunc (Fin N × EuclideanSpace ℝ (Fin n)) ℂ)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ (𝓕⁻ (m i) : 𝓢(_, ℂ)) (x - y) * G (i, y)) volume := by
  have hne : G.range.Nonempty := ⟨G (i, 0), G.mem_range_self (i, 0)⟩
  have hbdd : ∃ C : ℝ, ∀ y, ‖G (i, y)‖ ≤ C :=
    ⟨G.range.sup' hne (fun z ↦ ‖z‖), fun y ↦ Finset.le_sup' (fun z ↦ ‖z‖) (G.mem_range_self (i, y))⟩
  obtain ⟨C, hC⟩ := hbdd
  have hK : Integrable (fun y ↦ (𝓕⁻ (m i) : 𝓢(_, ℂ)) (x - y)) volume :=
    (𝓕⁻ (m i)).integrable.comp_sub_left x
  refine (hK.norm.mul_const C).mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
  · exact ((𝓕⁻ (m i)).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (G.measurable.comp measurable_prodMk_left).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)

private lemma convSumRaw_stronglyMeasurable {N n : ℕ}
    (m : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (G : Fin N × EuclideanSpace ℝ (Fin n) → ℂ) (hG : Measurable G) :
    StronglyMeasurable (convSumRaw m G) := by
  refine Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin N))
    (f := fun i x ↦ ∫ y, (𝓕⁻ (m i) : 𝓢(_, ℂ)) (x - y) * G (i, y)) fun i _ ↦ ?_
  have hsub : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      p.1 - p.2) := continuous_fst.sub continuous_snd
  have hjoint : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (𝓕⁻ (m i) : 𝓢(_, ℂ)) (p.1 - p.2) * G (i, p.2)) :=
    ((𝓕⁻ (m i)).continuous.comp hsub).stronglyMeasurable.mul
      (hG.comp (measurable_const.prodMk measurable_snd)).stronglyMeasurable
  exact hjoint.integral_prod_right'

/-- Convolution-sum operator as a `ℂ`-linear map `SimpleFunc (Fin N × ℝⁿ) ℂ →ₗ[ℂ] (ℝⁿ →ₘ ℂ)`. -/
private noncomputable def convSumOp {N n : ℕ}
    (m : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    SimpleFunc (Fin N × EuclideanSpace ℝ (Fin n)) ℂ →ₗ[ℂ]
      (EuclideanSpace ℝ (Fin n) →ₘ[volume] ℂ) where
  toFun G := AEEqFun.mk (convSumRaw m G)
    (convSumRaw_stronglyMeasurable m G G.measurable).aestronglyMeasurable
  map_add' G₁ G₂ := by
    refine AEEqFun.ext ?_
    filter_upwards [AEEqFun.coeFn_mk (convSumRaw m ⇑(G₁ + G₂)) _,
      AEEqFun.coeFn_add (AEEqFun.mk (convSumRaw m G₁) _) (AEEqFun.mk (convSumRaw m G₂) _),
      AEEqFun.coeFn_mk (convSumRaw m G₁) _,
      AEEqFun.coeFn_mk (convSumRaw m G₂) _] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, Pi.add_apply, hx3, hx4]
    simp only [convSumRaw, FunLike.coe_add, Pi.add_apply, mul_add]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      integral_add (convSumRaw_integrable_slice m G₁ i x) (convSumRaw_integrable_slice m G₂ i x)
  map_smul' c G := by
    rw [RingHom.id_apply]
    refine AEEqFun.ext ?_
    filter_upwards [AEEqFun.coeFn_mk (convSumRaw m ⇑(c • G)) _,
      AEEqFun.coeFn_smul c (AEEqFun.mk (convSumRaw m G) _),
      AEEqFun.coeFn_mk (convSumRaw m G) _] with x hx1 hx2 hx3
    rw [hx1, hx2, Pi.smul_apply, hx3]
    simp only [convSumRaw, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)

private lemma eLpNorm_convSumRaw_le_sum_young {N n : ℕ}
    (m : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {G : Fin N × EuclideanSpace ℝ (Fin n) → ℂ} (hG : AEStronglyMeasurable G (prodCountVol N n))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (convSumRaw m G) p volume ≤
      ∑ i : Fin N,
        ENNReal.ofReal (∫ z, ‖(𝓕⁻ (m i) : 𝓢(_, ℂ)) z‖) *
          eLpNorm (fun x ↦ G (i, x)) p volume := by
  have hsum_eq : convSumRaw m G =
      ∑ i : Fin N, fun x ↦ ∫ y, (𝓕⁻ (m i) : 𝓢(_, ℂ)) (x - y) * G (i, y) := by
    ext x; simp [convSumRaw]
  rw [hsum_eq]
  refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact eLpNorm_conv_le_of_integrable (𝓕⁻ (m i)).integrable (aestronglyMeasurable_slice hG i) hp

private lemma convSumOp_bound_top {N n : ℕ}
    (m : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (G : SimpleFunc (Fin N × EuclideanSpace ℝ (Fin n)) ℂ) :
    eLpNorm (convSumOp m G) ⊤ volume ≤
      ENNReal.ofReal (∑ i : Fin N, ∫ z, ‖(𝓕⁻ (m i) : 𝓢(_, ℂ)) z‖) *
        eLpNorm G ⊤ (prodCountVol N n) := by
  dsimp only [convSumOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)]
  refine (eLpNorm_convSumRaw_le_sum_young m G.aestronglyMeasurable le_top).trans ?_
  calc ∑ i : Fin N,
          ENNReal.ofReal (∫ z, ‖(𝓕⁻ (m i) : 𝓢(_, ℂ)) z‖) *
            eLpNorm (fun x ↦ G (i, x)) ⊤ volume
      ≤ ∑ i : Fin N,
          ENNReal.ofReal (∫ z, ‖(𝓕⁻ (m i) : 𝓢(_, ℂ)) z‖) *
            eLpNorm G ⊤ (prodCountVol N n) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_right (eLpNorm_slice_le_prodCountVol_top G.aestronglyMeasurable i) _
    _ = (∑ i : Fin N, ENNReal.ofReal (∫ z, ‖(𝓕⁻ (m i) : 𝓢(_, ℂ)) z‖)) *
          eLpNorm G ⊤ (prodCountVol N n) := (Finset.sum_mul _ _ _).symm
    _ = ENNReal.ofReal (∑ i : Fin N, ∫ z, ‖(𝓕⁻ (m i) : 𝓢(_, ℂ)) z‖) *
          eLpNorm G ⊤ (prodCountVol N n) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _]

private lemma integrable_fourierInv_mul_schwartz {n : ℕ}
    (m f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ (𝓕⁻ m : 𝓢(_, ℂ)) (x - y) * f y) volume :=
  (((𝓕⁻ m).integrable.comp_sub_left x).norm.mul_const (SchwartzMap.seminorm ℝ 0 0 f)).mono'
    (((𝓕⁻ m).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      f.continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ f y) (norm_nonneg _))

private lemma convSumOp_bound_of_schwartz {N n : ℕ}
    (m : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) {M : ℝ} (hM : 0 < M)
    (hS : ∀ f : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eLpNorm (∑ i : Fin N, (schwartzFreqMult (m i) (f i) : _ → ℂ)) q volume ≤
        ENNReal.ofReal M *
          (∑ i : Fin N, eLpNorm (f i : _ → ℂ) q volume ^ q.toReal) ^ (1 / q.toReal))
    (G : SimpleFunc (Fin N × EuclideanSpace ℝ (Fin n)) ℂ) :
    eLpNorm (convSumOp m G) q volume ≤ ENNReal.ofReal M * eLpNorm G q (prodCountVol N n) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  dsimp only [convSumOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)]
  rcases eq_or_ne (eLpNorm G q (prodCountVol N n)) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hM).ne']; exact le_top
  let Ksum : ℝ := ∑ i : Fin N, ∫ z, ‖(𝓕⁻ (m i) : 𝓢(_, ℂ)) z‖
  have hKsum_nn : 0 ≤ Ksum :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  suffices hε : ∀ ε : ℝ, 0 < ε →
      eLpNorm (convSumRaw m G) q volume ≤
        ENNReal.ofReal M * eLpNorm G q (prodCountVol N n) +
          ENNReal.ofReal ((Ksum + M * (N : ℝ) ^ (1 / q.toReal)) * ε) by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    let L : ℝ := Ksum + M * (N : ℝ) ^ (1 / q.toReal) + 1
    have hL_pos : 0 < L := by positivity
    have hε0 : 0 < (δ : ℝ) / L := div_pos (NNReal.coe_pos.mpr hδ) hL_pos
    refine (hε ((δ : ℝ) / L) hε0).trans (add_le_add_right ?_ _)
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (Ksum + M * (N : ℝ) ^ (1 / q.toReal)) * ((δ : ℝ) / L)
        ≤ L * ((δ : ℝ) / L) :=
          mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hε0.le
      _ = (δ : ℝ) := mul_div_cancel₀ _ hL_pos.ne'
  intro ε hε
  have hslice_memLp : ∀ i : Fin N, MemLp (fun x ↦ G (i, x)) q volume := fun i ↦
    (memLp_iff_eLpNorm_of_ne_zero hq0).2 <|
      (eLpNorm_slice_le_prodCountVol G.aestronglyMeasurable hq0 hq_top i).trans_lt hfin.lt_top
  have hex : ∀ i : Fin N, ∃ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eLpNorm ((fun x ↦ G (i, x)) - (g : _ → ℂ)) q volume ≤ ENNReal.ofReal ε := fun i ↦ by
    obtain ⟨g0, hg_cs, hg_sm, hg_le⟩ :=
      MemLp.exist_eLpNorm_sub_le hq_top hq1 (hslice_memLp i) hε
    exact ⟨hg_cs.toSchwartzMap hg_sm, hg_le⟩
  choose g hg using hex
  let gFun : Fin N × EuclideanSpace ℝ (Fin n) → ℂ := fun p ↦ g p.1 p.2
  have hgFun_meas : AEStronglyMeasurable gFun (prodCountVol N n) :=
    (continuous_prod_of_discrete_left.mpr fun i ↦ (g i).continuous).measurable.aestronglyMeasurable
  have hsplit : convSumRaw m G =
      convSumRaw m (fun p ↦ G p - gFun p) +
        ∑ i : Fin N, (schwartzFreqMult (m i) (g i) : _ → ℂ) := by
    ext x
    simp only [Pi.add_apply, Finset.sum_apply, convSumRaw, gFun, schwartzFreqMult_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint2 := integrable_fourierInv_mul_schwartz (m i) (g i) x
    have hint1 : Integrable
        (fun y ↦ (𝓕⁻ (m i) : 𝓢(_, ℂ)) (x - y) * (G (i, y) - g i y)) volume :=
      ((convSumRaw_integrable_slice m G i x).sub hint2).congr
        (Filter.Eventually.of_forall fun y ↦ (mul_sub _ _ _).symm)
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  have hdiff_le : eLpNorm (convSumRaw m (fun p ↦ G p - gFun p)) q volume ≤
      ENNReal.ofReal (Ksum * ε) := by
    refine (eLpNorm_convSumRaw_le_sum_young m (G.aestronglyMeasurable.sub hgFun_meas) hq1).trans ?_
    calc ∑ i : Fin N, ENNReal.ofReal (∫ z, ‖(𝓕⁻ (m i) : 𝓢(_, ℂ)) z‖) *
            eLpNorm (fun x ↦ G (i, x) - g i x) q volume
        ≤ ∑ i : Fin N, ENNReal.ofReal (∫ z, ‖(𝓕⁻ (m i) : 𝓢(_, ℂ)) z‖) * ENNReal.ofReal ε :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_right (hg i) _
      _ = ENNReal.ofReal (Ksum * ε) := by
          rw [← Finset.sum_mul, ENNReal.ofReal_mul hKsum_nn,
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _]
  have hg_norm_le : eLpNorm gFun q (prodCountVol N n) ≤
      eLpNorm G q (prodCountVol N n) + ENNReal.ofReal ((N : ℝ) ^ (1 / q.toReal) * ε) := by
    have htri : eLpNorm gFun q (prodCountVol N n) ≤
        eLpNorm G q (prodCountVol N n) + eLpNorm (⇑G - gFun) q (prodCountVol N n) := by
      have : gFun = ⇑G - (⇑G - gFun) := by ext p; simp
      conv_lhs => rw [this]
      exact eLpNorm_sub_le hq1
    refine htri.trans (add_le_add_right ?_ _)
    rw [eLpNorm_prodCountVol_eq_sum (G.aestronglyMeasurable.sub hgFun_meas) hq0 hq_top]
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    calc (∑ i : Fin N, eLpNorm (fun x ↦ G (i, x) - g i x) q volume ^ q.toReal) ^ (1 / q.toReal)
        ≤ (∑ _ : Fin N, ENNReal.ofReal ε ^ q.toReal) ^ (1 / q.toReal) :=
          ENNReal.rpow_le_rpow
            (Finset.sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow (hg i) hq_pos.le) (by positivity)
      _ = ENNReal.ofReal ((N : ℝ) ^ (1 / q.toReal) * ε) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one, ← ENNReal.ofReal_natCast,
            ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg N) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  have hS_le : eLpNorm (∑ i : Fin N, (schwartzFreqMult (m i) (g i) : _ → ℂ)) q volume ≤
      ENNReal.ofReal M * eLpNorm gFun q (prodCountVol N n) := by
    rw [eLpNorm_prodCountVol_eq_sum hgFun_meas hq0 hq_top]
    exact hS g
  calc eLpNorm (convSumRaw m G) q volume
      ≤ eLpNorm (convSumRaw m (fun p ↦ G p - gFun p)) q volume +
          eLpNorm (∑ i : Fin N, (schwartzFreqMult (m i) (g i) : _ → ℂ)) q volume := by
        rw [hsplit]; exact eLpNorm_add_le hq1
    _ ≤ ENNReal.ofReal (Ksum * ε) +
          ENNReal.ofReal M *
            (eLpNorm G q (prodCountVol N n) + ENNReal.ofReal ((N : ℝ) ^ (1 / q.toReal) * ε)) :=
        add_le_add hdiff_le (hS_le.trans (mul_le_mul_right hg_norm_le _))
    _ = ENNReal.ofReal M * eLpNorm G q (prodCountVol N n) +
          ENNReal.ofReal ((Ksum + M * (N : ℝ) ^ (1 / q.toReal)) * ε) := by
        rw [mul_add, ← ENNReal.ofReal_mul hM.le, add_left_comm,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring

private lemma schwartz_bound_of_convSumOp {N n : ℕ}
    (m : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) {M : ℝ} (hM : 0 ≤ M)
    (hOp : ∀ G : SimpleFunc (Fin N × EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (convSumOp m G) q volume ≤ ENNReal.ofReal M * eLpNorm G q (prodCountVol N n))
    (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    eLpNorm (∑ i : Fin N, (schwartzFreqMult (m i) (f i) : _ → ℂ)) q volume ≤
      ENNReal.ofReal M *
        (∑ i : Fin N, eLpNorm (f i : _ → ℂ) q volume ^ q.toReal) ^ (1 / q.toReal) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  let F : Fin N × EuclideanSpace ℝ (Fin n) → ℂ := fun p ↦ f p.1 p.2
  have hF_cont : Continuous F :=
    continuous_prod_of_discrete_left.mpr fun i ↦ (f i).continuous
  have hF_meas : Measurable F := hF_cont.measurable
  have hF_norm : eLpNorm F q (prodCountVol N n) =
      (∑ i : Fin N, eLpNorm (f i : _ → ℂ) q volume ^ q.toReal) ^ (1 / q.toReal) :=
    eLpNorm_prodCountVol_eq_sum hF_meas.aestronglyMeasurable hq0 hq_top
  have hF_lt_top : eLpNorm F q (prodCountVol N n) < ⊤ := by
    rw [hF_norm]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.sum_lt_top.mpr fun i _ ↦
        ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
          ((f i).eLpNorm_lt_top q volume).ne).ne
  rw [← hF_norm]
  let Ksum : ℝ := ∑ i : Fin N, ∫ z, ‖(𝓕⁻ (m i) : 𝓢(_, ℂ)) z‖
  have hKsum_nn : 0 ≤ Ksum :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have htend := SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm (μ := prodCountVol N n) hq_top hF_meas
    hF_lt_top
  let Gn : ℕ → SimpleFunc (Fin N × EuclideanSpace ℝ (Fin n)) ℂ :=
    SimpleFunc.approxOn F hF_meas (Set.range F ∪ {0}) 0 (by simp)
  have hstep : ∀ k : ℕ,
      eLpNorm (∑ i : Fin N, (schwartzFreqMult (m i) (f i) : _ → ℂ)) q volume ≤
        ENNReal.ofReal M * eLpNorm F q (prodCountVol N n) +
          ENNReal.ofReal (Ksum + M) * eLpNorm (⇑(Gn k) - F) q (prodCountVol N n) := fun k ↦ by
    have hsplit : (∑ i : Fin N, (schwartzFreqMult (m i) (f i) : _ → ℂ)) =
        convSumRaw m (fun p ↦ F p - Gn k p) + convSumRaw m (Gn k) := by
      ext x
      simp only [Pi.add_apply, Finset.sum_apply, convSumRaw, F, schwartzFreqMult_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hintF := integrable_fourierInv_mul_schwartz (m i) (f i) x
      have hintG := convSumRaw_integrable_slice m (Gn k) i x
      have hintSub : Integrable
          (fun y ↦ (𝓕⁻ (m i) : 𝓢(_, ℂ)) (x - y) * (f i y - Gn k (i, y))) volume :=
        (hintF.sub hintG).congr (Filter.Eventually.of_forall fun y ↦ (mul_sub _ _ _).symm)
      rw [← integral_add hintSub hintG]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
    have h1 : eLpNorm (convSumRaw m (fun p ↦ F p - Gn k p)) q volume ≤
        ENNReal.ofReal Ksum * eLpNorm (⇑(Gn k) - F) q (prodCountVol N n) := by
      refine (eLpNorm_convSumRaw_le_sum_young m
        (hF_meas.aestronglyMeasurable.sub (Gn k).aestronglyMeasurable) hq1).trans ?_
      calc ∑ i : Fin N, ENNReal.ofReal (∫ z, ‖(𝓕⁻ (m i) : 𝓢(_, ℂ)) z‖) *
              eLpNorm (fun x ↦ F (i, x) - Gn k (i, x)) q volume
          ≤ ∑ i : Fin N, ENNReal.ofReal (∫ z, ‖(𝓕⁻ (m i) : 𝓢(_, ℂ)) z‖) *
              eLpNorm (F - ⇑(Gn k)) q (prodCountVol N n) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_right
              (eLpNorm_slice_le_prodCountVol
                (hF_meas.aestronglyMeasurable.sub (Gn k).aestronglyMeasurable) hq0 hq_top i) _
        _ = ENNReal.ofReal Ksum * eLpNorm (⇑(Gn k) - F) q (prodCountVol N n) := by
            rw [← Finset.sum_mul, eLpNorm_sub_comm,
              ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _]
    have h2 : eLpNorm (convSumRaw m (Gn k)) q volume ≤
        ENNReal.ofReal M * eLpNorm F q (prodCountVol N n) +
          ENNReal.ofReal M * eLpNorm (⇑(Gn k) - F) q (prodCountVol N n) := by
      have hG_le : eLpNorm (Gn k) q (prodCountVol N n) ≤
          eLpNorm F q (prodCountVol N n) + eLpNorm (⇑(Gn k) - F) q (prodCountVol N n) := by
        have : (Gn k : _ → ℂ) = F + (⇑(Gn k) - F) := by ext p; simp
        conv_lhs => rw [this]
        exact eLpNorm_add_le hq1
      have hmk : eLpNorm (convSumRaw m (Gn k)) q volume =
          eLpNorm (convSumOp m (Gn k)) q volume := by
        dsimp only [convSumOp, LinearMap.coe_mk, AddHom.coe_mk]
        exact (eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)).symm
      calc eLpNorm (convSumRaw m (Gn k)) q volume
          = eLpNorm (convSumOp m (Gn k)) q volume := hmk
        _ ≤ ENNReal.ofReal M * eLpNorm (Gn k) q (prodCountVol N n) := hOp (Gn k)
        _ ≤ ENNReal.ofReal M *
              (eLpNorm F q (prodCountVol N n) + eLpNorm (⇑(Gn k) - F) q (prodCountVol N n)) :=
            mul_le_mul_right hG_le _
        _ = _ := mul_add _ _ _
    calc eLpNorm (∑ i : Fin N, (schwartzFreqMult (m i) (f i) : _ → ℂ)) q volume
        ≤ eLpNorm (convSumRaw m (fun p ↦ F p - Gn k p)) q volume +
            eLpNorm (convSumRaw m (Gn k)) q volume := by
          rw [hsplit]; exact eLpNorm_add_le hq1
      _ ≤ ENNReal.ofReal Ksum * eLpNorm (⇑(Gn k) - F) q (prodCountVol N n) +
            (ENNReal.ofReal M * eLpNorm F q (prodCountVol N n) +
              ENNReal.ofReal M * eLpNorm (⇑(Gn k) - F) q (prodCountVol N n)) := add_le_add h1 h2
      _ = ENNReal.ofReal M * eLpNorm F q (prodCountVol N n) +
            ENNReal.ofReal (Ksum + M) * eLpNorm (⇑(Gn k) - F) q (prodCountVol N n) := by
          rw [ENNReal.ofReal_add hKsum_nn hM, add_mul]; ac_rfl
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hC_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Ksum + M + 1) := ENNReal.ofReal_pos.mpr (by linarith)
  have hC_top : ENNReal.ofReal (Ksum + M + 1) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hε_pos : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) / ENNReal.ofReal (Ksum + M + 1) :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hδ).ne' hC_top
  obtain ⟨k, hk⟩ := (htend.eventually (Iio_mem_nhds hε_pos)).exists
  refine (hstep k).trans (add_le_add_right ?_ _)
  calc ENNReal.ofReal (Ksum + M) * eLpNorm (⇑(Gn k) - F) q (prodCountVol N n)
      ≤ ENNReal.ofReal (Ksum + M + 1) * ((δ : ℝ≥0∞) / ENNReal.ofReal (Ksum + M + 1)) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) hk.le
    _ = (δ : ℝ≥0∞) := ENNReal.mul_div_cancel hC_pos.ne' hC_top

/-- Bounded-overlap $L^2$ estimate for the convolution-sum multiplier operator: if `m` has overlap
at most `B` and uniform kernel $L^1$ norm at most `A`, then
`‖∑ P_{m_i} f_i‖_2 ≤ (√B * A) (∑ ‖f_i‖_2^2)^{1/2}`. -/
private lemma convSum_l2_bound {N n : ℕ} (m : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {B : ℕ} {A : ℝ}
    (hov : ∀ ξ : EuclideanSpace ℝ (Fin n), (Finset.univ.filter fun i ↦ m i ξ ≠ 0).card ≤ B)
    (hker : ∀ i : Fin N, ∫ z, ‖(𝓕⁻ (m i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) z‖ ≤ A)
    (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    eLpNorm (∑ i : Fin N, (schwartzFreqMult (m i) (f i) : _ → ℂ)) 2 volume ≤
      ENNReal.ofReal (Real.sqrt B * A) *
        (∑ i : Fin N, eLpNorm (f i : _ → ℂ) 2 volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have hl2 := eLpNorm_sum_two_le_of_bounded_overlap Finset.univ
    (fun i ↦ schwartzFreqMult (m i) (f i)) (B := B) fun ξ ↦ by
      refine (Finset.card_le_card fun i hi ↦ ?_).trans (hov ξ)
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, fun h0 ↦ hi.2 ?_⟩
      rw [fourier_schwartzFreqMult_apply, h0, zero_mul]
  rw [hypersurfaceDecouplingBound_iff, show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] at hl2
  refine hl2.trans ?_
  have hpiece : ∀ i : Fin N,
      eLpNorm (schwartzFreqMult (m i) (f i) : _ → ℂ) 2 volume ^ (2 : ℝ) ≤
        ENNReal.ofReal A ^ (2 : ℝ) * eLpNorm (f i : _ → ℂ) 2 volume ^ (2 : ℝ) := fun i ↦ by
    have h1 := (eLpNorm_schwartzFreqMult_le (m i) (f i) (p := 2) (by norm_num)).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hker i)) _)
    exact (ENNReal.rpow_le_rpow h1 zero_le_two).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ zero_le_two)
  calc ENNReal.ofReal (Real.sqrt B) *
        (∑ i : Fin N, eLpNorm (schwartzFreqMult (m i) (f i) : _ → ℂ) 2 volume ^ (2 : ℝ)) ^
          ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal (Real.sqrt B) *
          (∑ i : Fin N, ENNReal.ofReal A ^ (2 : ℝ) *
            eLpNorm (f i : _ → ℂ) 2 volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ hpiece i)
          (by positivity)) _
    _ = ENNReal.ofReal (Real.sqrt B * A) *
          (∑ i : Fin N, eLpNorm (f i : _ → ℂ) 2 volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel two_ne_zero, ENNReal.rpow_one, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.sqrt_nonneg B)]

/-- **Flat $\ell^p(L^p)$ decoupling (multiplier form)** via Riesz–Thorin interpolation between
bounded-overlap Plancherel ($p = 2$) and triangle-plus-Young ($p = \infty$): if
`m : Fin N → 𝓢(ℝⁿ, ℂ)` have overlap at most `B ≥ 1` and uniform kernel $L^1$ norm at most `A > 0`,
then for all $2 \le p < \infty$,
$$\Bigl\lVert \sum_i P_{m_i} f_i \Bigr\rVert_{L^p} \le
  A (\sqrt{B})^{2 / p} N^{1 - 2 / p} \Bigl(\sum_i \lVert f_i \rVert_{L^p}^p\Bigr)^{1 / p}.$$ -/
theorem flat_lp_decoupling_mult {N n : ℕ} (m : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {B : ℕ} (hB : 1 ≤ B) {A : ℝ} (hA : 0 < A)
    (hov : ∀ ξ : EuclideanSpace ℝ (Fin n), (Finset.univ.filter fun i ↦ m i ξ ≠ 0).card ≤ B)
    (hker : ∀ i : Fin N, ∫ z, ‖(𝓕⁻ (m i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) z‖ ≤ A)
    {p : ℝ} (hp2 : 2 ≤ p) (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    eLpNorm (∑ i : Fin N, (schwartzFreqMult (m i) (f i) : _ → ℂ)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (A * Real.sqrt B ^ (2 / p) * (N : ℝ) ^ (1 - 2 / p)) *
        (∑ i : Fin N, eLpNorm (f i : _ → ℂ) (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [eLpNorm_zero]
  have hB_pos : (0 : ℝ) < Real.sqrt B := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hp_pos : 0 < p := by linarith
  rcases eq_or_lt_of_le hp2 with rfl | hp_gt
  · have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    rw [h2, div_self two_ne_zero, sub_self, Real.rpow_one, Real.rpow_zero, mul_one, mul_comm A]
    exact convSum_l2_bound m hov hker f
  let M₀ : ℝ≥0 := ⟨Real.sqrt B * A, by positivity⟩
  let M₁ : ℝ≥0 := ⟨A * (N : ℝ), by positivity⟩
  have hM₀_pos : 0 < (M₀ : ℝ) := mul_pos hB_pos hA
  have h0 : ∀ G : SimpleFunc (Fin N × EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (convSumOp m G) 2 volume ≤ (M₀ : ℝ≥0∞) * eLpNorm G 2 (prodCountVol N n) := by
    intro G
    rw [← ENNReal.ofReal_coe_nnreal]
    exact convSumOp_bound_of_schwartz m (q := 2) (by norm_num) (by simp) hM₀_pos
      (fun g ↦ by
        rw [show (M₀ : ℝ) = Real.sqrt B * A from rfl, show (2 : ℝ≥0∞).toReal = 2 by norm_num]
        exact convSum_l2_bound m hov hker g) G
  have h1 : ∀ G : SimpleFunc (Fin N × EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (convSumOp m G) ⊤ volume ≤ (M₁ : ℝ≥0∞) * eLpNorm G ⊤ (prodCountVol N n) := by
    intro G
    refine (convSumOp_bound_top m G).trans (mul_le_mul_left ?_ _)
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ i : Fin N, ∫ z, ‖(𝓕⁻ (m i) : 𝓢(_, ℂ)) z‖
        ≤ ∑ _ : Fin N, A := Finset.sum_le_sum fun i _ ↦ hker i
      _ = A * (N : ℝ) := by simp [mul_comm]
  let θ : ℝ := 1 - 2 / p
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨sub_pos.mpr ((div_lt_one hp_pos).mpr hp_gt), ?_⟩
    dsimp [θ]; linarith [div_pos zero_lt_two hp_pos]
  have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one,
      show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, one_div]
  have hp_inv : (ENNReal.ofReal p)⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (⊤ : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, show 1 - θ = 2 / p by dsimp [θ]; ring,
      h2inv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos hp_pos]
    congr 1; field_simp [hp_pos.ne']
  have hRT : ∀ G : SimpleFunc (Fin N × EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (convSumOp m G) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (A * Real.sqrt B ^ (2 / p) * (N : ℝ) ^ (1 - 2 / p)) *
          eLpNorm G (ENNReal.ofReal p) (prodCountVol N n) := fun G ↦ by
    have h := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := convSumOp m)
      (p₀ := 2) (p₁ := ⊤) (p := ENNReal.ofReal p) (q₀ := 2) (q₁ := ⊤) (q := ENNReal.ofReal p)
      (by norm_num) le_top hθ hp_inv hp_inv ENNReal.ofReal_ne_top h0 h1 G
    refine h.trans_eq ?_
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow,
      show (M₀ : ℝ) = Real.sqrt B * A from rfl, show (M₁ : ℝ) = A * (N : ℝ) from rfl]
    have h1θ : 1 - θ = 2 / p := by dsimp [θ]; ring
    rw [h1θ, Real.mul_rpow (Real.sqrt_nonneg B) hA.le, Real.mul_rpow hA.le (Nat.cast_nonneg N)]
    have hA_comb : A ^ (2 / p) * A ^ (1 - 2 / p) = A := by
      rw [← Real.rpow_add hA, add_sub_cancel, Real.rpow_one]
    calc Real.sqrt B ^ (2 / p) * A ^ (2 / p) * (A ^ (1 - 2 / p) * (N : ℝ) ^ (1 - 2 / p))
        = (A ^ (2 / p) * A ^ (1 - 2 / p)) * Real.sqrt B ^ (2 / p) * (N : ℝ) ^ (1 - 2 / p) := by
          ring
      _ = A * Real.sqrt B ^ (2 / p) * (N : ℝ) ^ (1 - 2 / p) := by rw [hA_comb]
  have hfin := schwartz_bound_of_convSumOp m (q := ENNReal.ofReal p)
    (ENNReal.one_le_ofReal.mpr (by linarith)) ENNReal.ofReal_ne_top (by positivity) hRT f
  simpa only [ENNReal.toReal_ofReal hp_pos.le] using hfin

/-- **Flat $\ell^p(L^p)$ decoupling**: if `f : Fin N → 𝓢(ℝⁿ, ℂ)` has each `𝓕 (f i)` supported
inside `{m i = 1}` where `m : Fin N → 𝓢(ℝⁿ, ℂ)` have overlap at most `B ≥ 1` and uniform kernel
$L^1$ norm at most `A > 0`, then for all $2 \le p$,
$$\Bigl\lVert \sum_i f_i \Bigr\rVert_{L^p} \le
  A (\sqrt{B})^{2 / p} N^{1 - 2 / p} \Bigl(\sum_i \lVert f_i \rVert_{L^p}^p\Bigr)^{1 / p}.$$ -/
theorem flat_lp_decoupling {N n : ℕ} (m : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {B : ℕ} (hB : 1 ≤ B) {A : ℝ} (hA : 0 < A)
    (hov : ∀ ξ : EuclideanSpace ℝ (Fin n), (Finset.univ.filter fun i ↦ m i ξ ≠ 0).card ≤ B)
    (hker : ∀ i : Fin N, ∫ z, ‖(𝓕⁻ (m i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) z‖ ≤ A)
    {p : ℝ} (hp2 : 2 ≤ p) (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hsupp : ∀ i : Fin N, ∀ ξ ∈ tsupport (𝓕 (f i : EuclideanSpace ℝ (Fin n) → ℂ)), m i ξ = 1) :
    HypersurfaceDecouplingBound Finset.univ f p p
      (A * Real.sqrt B ^ (2 / p) * (N : ℝ) ^ (1 - 2 / p)) := by
  rw [hypersurfaceDecouplingBound_iff]
  have hrep : ∀ i : Fin N, schwartzFreqMult (m i) (f i) = f i := fun i ↦
    schwartzFreqMult_eq_self_of_eq_one_on_tsupport (hsupp i)
  simpa only [hrep] using flat_lp_decoupling_mult m hB hA hov hker hp2 f

/-- **Exponent reduction via Riesz–Thorin**: given an $\ell^{p_1}(L^{p_1})$ decoupling bound with
constant `M₁ > 0` for all Schwartz families supported in `tsupport (m i)` (`2 < p₁`), bounded
overlap `B ≥ 1`, and uniform kernel $L^1$ norm `≤ A`, any intermediate exponent `2 ≤ p ≤ p₁`
satisfies $\ell^p(L^p)$ decoupling with constant `A * (√B)^(1 - θ) * M₁^θ`, where
`θ = (1 / 2 - 1 / p) / (1 / 2 - 1 / p₁)`. -/
theorem decoupling_interp_from_endpoint {N n : ℕ} (m : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {B : ℕ} (hB : 1 ≤ B) {A p₁ M₁ : ℝ} (hA : 0 < A) (hp₁ : 2 < p₁) (hM₁ : 0 < M₁)
    (hov : ∀ ξ : EuclideanSpace ℝ (Fin n), (Finset.univ.filter fun i ↦ m i ξ ≠ 0).card ≤ B)
    (hker : ∀ i : Fin N, ∫ z, ‖(𝓕⁻ (m i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) z‖ ≤ A)
    (hend : ∀ g : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      (∀ i, tsupport (𝓕 (g i : EuclideanSpace ℝ (Fin n) → ℂ)) ⊆
        tsupport (m i : EuclideanSpace ℝ (Fin n) → ℂ)) →
      HypersurfaceDecouplingBound Finset.univ g p₁ p₁ M₁)
    {p : ℝ} (hp2 : 2 ≤ p) (hpp₁ : p ≤ p₁)
    (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hsupp : ∀ i : Fin N, ∀ ξ ∈ tsupport (𝓕 (f i : EuclideanSpace ℝ (Fin n) → ℂ)), m i ξ = 1) :
    let θ : ℝ := ((1 : ℝ) / 2 - 1 / p) / ((1 : ℝ) / 2 - 1 / p₁)
    HypersurfaceDecouplingBound Finset.univ f p p (A * Real.sqrt B ^ (1 - θ) * M₁ ^ θ) := by
  intro θ
  have hB_pos : (0 : ℝ) < Real.sqrt B := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hp_pos : 0 < p := by linarith
  have hp₁_pos : 0 < p₁ := by linarith
  have hden_pos : 0 < (1 : ℝ) / 2 - 1 / p₁ := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt zero_lt_two hp₁
  have hrep : ∀ i : Fin N, schwartzFreqMult (m i) (f i) = f i := fun i ↦
    schwartzFreqMult_eq_self_of_eq_one_on_tsupport (hsupp i)
  have hend_mult : ∀ g : Fin N → 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eLpNorm (∑ i : Fin N, (schwartzFreqMult (m i) (g i) : _ → ℂ)) (ENNReal.ofReal p₁) volume ≤
        ENNReal.ofReal (M₁ * A) *
          (∑ i : Fin N, eLpNorm (g i : _ → ℂ) (ENNReal.ofReal p₁) volume ^ p₁) ^ (1 / p₁) := by
    intro g
    have hb := hend (fun i ↦ schwartzFreqMult (m i) (g i)) fun i ↦
      (tsupport_fourier_schwartzFreqMult_subset (m i) (g i)).trans Set.inter_subset_left
    rw [hypersurfaceDecouplingBound_iff] at hb
    refine hb.trans ?_
    have hpiece : ∀ i : Fin N,
        eLpNorm (schwartzFreqMult (m i) (g i) : _ → ℂ) (ENNReal.ofReal p₁) volume ^ p₁ ≤
          ENNReal.ofReal A ^ p₁ * eLpNorm (g i : _ → ℂ) (ENNReal.ofReal p₁) volume ^ p₁ := by
      intro i
      have h1 := (eLpNorm_schwartzFreqMult_le (m i) (g i) (p := ENNReal.ofReal p₁)
        (ENNReal.one_le_ofReal.mpr (by linarith))).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hker i)) _)
      exact (ENNReal.rpow_le_rpow h1 hp₁_pos.le).trans_eq
        (ENNReal.mul_rpow_of_nonneg _ _ hp₁_pos.le)
    calc ENNReal.ofReal M₁ *
          (∑ i : Fin N, eLpNorm (schwartzFreqMult (m i) (g i) : _ → ℂ)
            (ENNReal.ofReal p₁) volume ^ p₁) ^ (1 / p₁)
        ≤ ENNReal.ofReal M₁ *
            (∑ i : Fin N, ENNReal.ofReal A ^ p₁ *
              eLpNorm (g i : _ → ℂ) (ENNReal.ofReal p₁) volume ^ p₁) ^ (1 / p₁) :=
          mul_le_mul_right (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ hpiece i)
            (by positivity)) _
      _ = ENNReal.ofReal (M₁ * A) *
            (∑ i : Fin N, eLpNorm (g i : _ → ℂ) (ENNReal.ofReal p₁) volume ^ p₁) ^ (1 / p₁) := by
          rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp₁_pos.ne', ENNReal.rpow_one, ← mul_assoc,
            ← ENNReal.ofReal_mul hM₁.le]
  rcases eq_or_lt_of_le hp2 with rfl | hp_gt
  · have hθ0 : θ = 0 := by dsimp [θ]; simp
    rw [hθ0, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one, hypersurfaceDecouplingBound_iff,
      show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num, mul_comm A]
    simpa only [hrep] using convSum_l2_bound m hov hker f
  rcases eq_or_lt_of_le hpp₁ with rfl | hp_lt
  · have hθ1 : θ = 1 := div_self hden_pos.ne'
    rw [hθ1, sub_self, Real.rpow_zero, mul_one, Real.rpow_one, hypersurfaceDecouplingBound_iff,
      mul_comm A]
    simpa only [hrep] using hend_mult f
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by rw [sub_pos]; exact one_div_lt_one_div_of_lt zero_lt_two hp_gt) hden_pos,
      (div_lt_one hden_pos).mpr ?_⟩
    linarith [one_div_lt_one_div_of_lt hp_pos hp_lt]
  let M₀_nn : ℝ≥0 := ⟨Real.sqrt B * A, by positivity⟩
  let M₁_nn : ℝ≥0 := ⟨M₁ * A, by positivity⟩
  have h0 : ∀ G : SimpleFunc (Fin N × EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (convSumOp m G) 2 volume ≤ (M₀_nn : ℝ≥0∞) * eLpNorm G 2 (prodCountVol N n) := by
    intro G
    rw [← ENNReal.ofReal_coe_nnreal]
    exact convSumOp_bound_of_schwartz m (q := 2) (by norm_num) (by simp) (mul_pos hB_pos hA)
      (fun g ↦ by
        rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
        exact convSum_l2_bound m hov hker g) G
  have h1 : ∀ G : SimpleFunc (Fin N × EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (convSumOp m G) (ENNReal.ofReal p₁) volume ≤
        (M₁_nn : ℝ≥0∞) * eLpNorm G (ENNReal.ofReal p₁) (prodCountVol N n) := fun G ↦ by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact convSumOp_bound_of_schwartz m (q := ENNReal.ofReal p₁)
      (ENNReal.one_le_ofReal.mpr (by linarith)) ENNReal.ofReal_ne_top (mul_pos hM₁ hA)
      (fun g ↦ by simpa only [ENNReal.toReal_ofReal hp₁_pos.le] using hend_mult g) G
  have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one,
      show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, one_div]
  have hp_inv : (ENNReal.ofReal p)⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (ENNReal.ofReal p₁)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hp₁_pos, h2inv,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ.2.le),
      ← ENNReal.ofReal_mul hθ.1.le,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ.2.le) (by norm_num))
        (mul_nonneg hθ.1.le (inv_nonneg.mpr hp₁_pos.le))]
    congr 1
    have hmul : θ * ((1 : ℝ) / 2 - 1 / p₁) = (1 : ℝ) / 2 - 1 / p :=
      div_mul_cancel₀ _ hden_pos.ne'
    have h1p : p⁻¹ = 1 / p := (one_div p).symm
    have h1p₁ : p₁⁻¹ = 1 / p₁ := (one_div p₁).symm
    rw [h1p, h1p₁]; linarith
  have hRT : ∀ G : SimpleFunc (Fin N × EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (convSumOp m G) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (A * Real.sqrt B ^ (1 - θ) * M₁ ^ θ) *
          eLpNorm G (ENNReal.ofReal p) (prodCountVol N n) := fun G ↦ by
    have h := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := convSumOp m)
      (p₀ := 2) (p₁ := ENNReal.ofReal p₁) (p := ENNReal.ofReal p)
      (q₀ := 2) (q₁ := ENNReal.ofReal p₁) (q := ENNReal.ofReal p)
      (by norm_num) (ENNReal.one_le_ofReal.mpr (by linarith)) hθ hp_inv hp_inv
      ENNReal.ofReal_ne_top h0 h1 G
    refine h.trans_eq ?_
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow,
      show (M₀_nn : ℝ) = Real.sqrt B * A from rfl, show (M₁_nn : ℝ) = M₁ * A from rfl]
    rw [Real.mul_rpow (Real.sqrt_nonneg B) hA.le, Real.mul_rpow hM₁.le hA.le]
    have hA_comb : A ^ (1 - θ) * A ^ θ = A := by
      rw [← Real.rpow_add hA, sub_add_cancel, Real.rpow_one]
    calc Real.sqrt B ^ (1 - θ) * A ^ (1 - θ) * (M₁ ^ θ * A ^ θ)
        = (A ^ (1 - θ) * A ^ θ) * Real.sqrt B ^ (1 - θ) * M₁ ^ θ := by ring
      _ = A * Real.sqrt B ^ (1 - θ) * M₁ ^ θ := by rw [hA_comb]
  have hfin := schwartz_bound_of_convSumOp m (q := ENNReal.ofReal p)
    (ENNReal.one_le_ofReal.mpr (by linarith)) ENNReal.ofReal_ne_top (by positivity) hRT f
  rw [hypersurfaceDecouplingBound_iff]
  simpa only [ENNReal.toReal_ofReal hp_pos.le, hrep] using hfin

end FlatDecouplingAndInterpolation

end PaperLib.MeasureTheory
