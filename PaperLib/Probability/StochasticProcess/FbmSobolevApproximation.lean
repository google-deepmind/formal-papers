module

public import PaperLib.Probability.StochasticProcess.FbmSobolevSpace

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Fractional Brownian Sobolev Space: Hölder Embedding and Dyadic Approximation Rate

This module establishes the continuous embedding of Hölder functions and explicit geometric dyadic
step-function approximation rate for the fractional Brownian fractional Sobolev Hilbert space
`FbmSobolevSpace H hH0 hH1` (`0 < H < 1 / 2`) constructed in
`PaperLib.Probability.StochasticProcess.FbmSobolevSpace` (following Bardina–Jolis 2015 and
Nualart 2006):

1. **Continuous embedding of `γ`-Hölder functions (`γ > 1 / 2 - H`)**: any measurable function
   `g : ℝ → ℝ` bounded on `[0, 1]` and `γ`-Hölder continuous on `[0, 1]` with `1 / 2 - H < γ`
   has finite Gagliardo double integral and defines `ofHolder` in `FbmSobolevSpace H hH0 hH1` with
   explicit norm bounds `norm_sq_ofHolder_le` and `norm_sq_ofHolder_le_of_zero`.
2. **Dyadic step-function approximation with explicit geometric rate**: defines dyadic step
   functions `dyadicStep` in the indicator span and proves the explicit geometric error bound
   `norm_sq_dyadicStep_sub_ofHolder_le` of order `2 ^ (-m * (2 * γ + 2 * H - 1))`, together with
   convergence of dyadic cell averages (`tendsto_dyadicCellAvg`).

## Main declarations

* `ProbabilityTheory.FbmSobolevSpace.lintegral_gagliardo_indicator_le_of_holder`,
  `ProbabilityTheory.FbmSobolevSpace.lintegral_gagliardo_indicator_lt_top_of_holder`,
  `ProbabilityTheory.FbmSobolevSpace.ofHolder`,
  `ProbabilityTheory.FbmSobolevSpace.ofHolder_toLp_ae`,
  `ProbabilityTheory.FbmSobolevSpace.norm_sq_ofHolder_le`,
  `ProbabilityTheory.FbmSobolevSpace.norm_sq_ofHolder_le_of_zero`.
* `ProbabilityTheory.FbmSobolevSpace.dyadicStep`,
  `ProbabilityTheory.FbmSobolevSpace.dyadicStep_def`,
  `ProbabilityTheory.FbmSobolevSpace.dyadicStep_zero`,
  `ProbabilityTheory.FbmSobolevSpace.dyadicStep_mem_indicatorSpan`,
  `ProbabilityTheory.FbmSobolevSpace.dyadicStep_toLp_ae`,
  `ProbabilityTheory.FbmSobolevSpace.dyadicApproxConst`,
  `ProbabilityTheory.FbmSobolevSpace.dyadicApproxConst_def`,
  `ProbabilityTheory.FbmSobolevSpace.dyadicApproxConst_pos`,
  `ProbabilityTheory.FbmSobolevSpace.norm_sq_dyadicStep_sub_ofHolder_le`,
  `ProbabilityTheory.FbmSobolevSpace.dyadicCellAvg`,
  `ProbabilityTheory.FbmSobolevSpace.dyadicCellAvg_def`,
  `ProbabilityTheory.FbmSobolevSpace.dyadicCellAvg_zero`,
  `ProbabilityTheory.FbmSobolevSpace.norm_sq_dyadicCellAvg_sub_ofHolder_le`,
  `ProbabilityTheory.FbmSobolevSpace.tendsto_dyadicCellAvg`.

## References

* Horatio Boedihardjo, Xi Geng, *On the lack of Gaussian tail for rough line integrals along
  fractional Brownian paths*, arXiv:2206.12161 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace ProbabilityTheory

namespace FbmSobolevSpace

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

/-! ### Private measure-theoretic and integral helpers -/

section PrivateHelpers

private def extSet : Set ℝ := Iio (0 : ℝ) ∪ Ioi (1 : ℝ)

private def extProd : Set (ℝ × ℝ) := (Ioo (0 : ℝ) 1 ×ˢ extSet) ∪ (extSet ×ˢ Ioo (0 : ℝ) 1)

private lemma measurableSet_extSet : MeasurableSet extSet :=
  measurableSet_Iio.union measurableSet_Ioi

private lemma measurableSet_extProd : MeasurableSet extProd :=
  (measurableSet_Ioo.prod measurableSet_extSet).union (measurableSet_extSet.prod measurableSet_Ioo)

private lemma notMem_Icc_of_extSet {x : ℝ} (hx : x ∈ extSet) : x ∉ Set.Icc (0 : ℝ) 1 :=
  fun h ↦ hx.elim (fun h0 ↦ by linarith [h.1, mem_Iio.mp h0])
    (fun h1 ↦ by linarith [h.2, mem_Ioi.mp h1])

private lemma notMem_Ioc_of_extSet {x : ℝ} (hx : x ∈ extSet) : x ∉ Set.Ioc (0 : ℝ) 1 :=
  fun h ↦ notMem_Icc_of_extSet hx (Ioc_subset_Icc_self h)

private lemma mem_Ioo_or_extSet {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    x ∈ Ioo (0 : ℝ) 1 ∨ x ∈ extSet :=
  (lt_or_gt_of_ne hx0).elim (fun h ↦ Or.inr (Or.inl h)) fun hgt ↦
    (lt_or_gt_of_ne hx1).elim (fun hlt ↦ Or.inl ⟨hgt, hlt⟩) (fun h ↦ Or.inr (Or.inr h))

private lemma preimage_sub_left_Ioo (c a b : ℝ) :
    (fun y : ℝ ↦ c - y) ⁻¹' Ioo a b = Ioo (c - b) (c - a) :=
  Set.ext fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma preimage_sub_left_Icc (c a b : ℝ) :
    (fun y : ℝ ↦ c - y) ⁻¹' Icc a b = Icc (c - b) (c - a) :=
  Set.ext fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma ae_ne_real (a : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ a := by rw [ae_iff]; simp

private theorem ae_prod_fst {p : ℝ → Prop} (hp : ∀ᵐ x : ℝ ∂volume, p x) :
    ∀ᵐ q : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), p q.1 := by
  rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae hp

private theorem ae_prod_snd {p : ℝ → Prop} (hp : ∀ᵐ y : ℝ ∂volume, p y) :
    ∀ᵐ q : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), p q.2 := by
  rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae hp

private theorem measurePreserving_sub_left_real (x : ℝ) :
    MeasurePreserving (fun y : ℝ ↦ x - y) (volume : Measure ℝ) volume := by
  simpa [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left (volume : Measure ℝ) x).comp (Measure.measurePreserving_neg volume)

private lemma sq_le_sq_of_abs_le {x y : ℝ} (hy : 0 ≤ y) (h : |x| ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [← sq_abs x, sq, sq]; exact mul_le_mul h h (abs_nonneg x) hy

private lemma rpow_sq_mul_two {a γ : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    (c * a ^ γ) ^ 2 = c ^ 2 * a ^ (2 * γ) := by
  rw [mul_pow, ← Real.rpow_natCast (a ^ γ), ← Real.rpow_mul ha, Nat.cast_ofNat, mul_comm γ 2]

private lemma ofReal_const_div {c t : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (c / t) = ENNReal.ofReal c * ENNReal.ofReal (1 / t) := by
  rw [← ENNReal.ofReal_mul hc, mul_one_div]

private lemma rpow_sub_one_mul {a H : ℝ} (ha : 0 < a) : a ^ (H - 1) * a = a ^ H := by
  conv_lhs => rhs; rw [← Real.rpow_one a]
  rw [← Real.rpow_add ha, sub_add_cancel]

private lemma div_rpow_one_sub_sq {a d H : ℝ} (hd : 0 ≤ d) :
    (a / d ^ (1 - H)) ^ 2 = a ^ 2 / d ^ (2 - 2 * H) := by
  rw [div_pow, ← Real.rpow_natCast (d ^ (1 - H)), ← Real.rpow_mul hd, Nat.cast_ofNat,
    show (1 - H) * 2 = 2 - 2 * H by ring]

private def gagliardoDiffQuot {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}
    (u : FbmSobolevSpace H hH0 hH1) (p : ℝ × ℝ) : ℝ :=
  (u.toLp p.1 - u.toLp p.2) / |p.1 - p.2| ^ (1 - H)

private lemma measurable_gagliardoDiffQuot {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}
    (u : FbmSobolevSpace H hH0 hH1) : Measurable (gagliardoDiffQuot u) :=
  (((Lp.stronglyMeasurable u.toLp).measurable.comp measurable_fst).sub
    ((Lp.stronglyMeasurable u.toLp).measurable.comp measurable_snd)).div (by fun_prop)

private theorem lintegral_gagliardo_congr_ae {H : ℝ} {f₁ f₂ : ℝ → ℝ} (h : f₁ =ᵐ[volume] f₂) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((f₁ p.1 - f₁ p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((f₂ p.1 - f₂ p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) :=
  lintegral_congr_ae <| by filter_upwards [ae_prod_fst h, ae_prod_snd h] with p h1 h2; rw [h1, h2]

private theorem ofReal_norm_sq_eq {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}
    (u : FbmSobolevSpace H hH0 hH1) {f : ℝ → ℝ} (hf : (u.toLp : ℝ → ℝ) =ᵐ[volume] f) :
    ENNReal.ofReal (‖u‖ ^ 2) = ENNReal.ofReal (H * (1 - 2 * H) / 2) *
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((f p.1 - f p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) := by
  rw [norm_sq_eq_double_integral, ENNReal.ofReal_mul (by nlinarith),
    ofReal_integral_eq_lintegral_ofReal (integrable_gagliardo_kernel u)
      (.of_forall fun _ ↦ by positivity), lintegral_gagliardo_congr_ae hf]

private theorem gagliardoKernel_memLp {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}
    (u : FbmSobolevSpace H hH0 hH1) :
    MemLp (gagliardoDiffQuot u) 2 (volume : Measure (ℝ × ℝ)) := by
  rw [memLp_two_iff_integrable_sq (measurable_gagliardoDiffQuot u).aestronglyMeasurable]
  simpa only [gagliardoDiffQuot, div_rpow_one_sub_sq (abs_nonneg _)] using
    integrable_gagliardo_kernel u

private theorem lintegral_ofReal_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast ((∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹), ← ENNReal.rpow_mul,
    Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
  exact lintegral_congr fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem setLIntegral_Ioo_sub_left_rpow {α c : ℝ} (hα : -1 < α) (hc : 0 ≤ c) :
    ∫⁻ y in Ioo (0 : ℝ) c, ENNReal.ofReal ((c - y) ^ α) =
      ENNReal.ofReal (c ^ (α + 1) / (α + 1)) := by
  have hchg := (measurePreserving_sub_left_real c).setLIntegral_comp_preimage_emb
    (Homeomorph.subLeft c).measurableEmbedding (fun t : ℝ ↦ ENNReal.ofReal (t ^ α)) (Ioo 0 c)
  rw [preimage_sub_left_Ioo, sub_self, sub_zero] at hchg
  rw [hchg, TauCeti.lintegral_ofReal_rpow_Ioo hα hc]

private theorem setLIntegral_Ioi_rpow_neg {H c : ℝ} (hH1 : H < 1 / 2) (hc : 0 < c) :
    ∫⁻ t in Ioi c, ENNReal.ofReal (t ^ (-(2 - 2 * H))) =
      ENNReal.ofReal (c ^ (2 * H - 1) / (1 - 2 * H)) := by
  have hlt : -(2 - 2 * H) < -1 := by linarith
  have hnn : ∀ᵐ t ∂(volume.restrict (Ioi c)), 0 ≤ t ^ (-(2 - 2 * H)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ Real.rpow_nonneg (hc.trans ht).le _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hlt hc) hnn,
    integral_Ioi_rpow_of_lt hlt hc]
  congr 1; rw [show -(2 - 2 * H) + 1 = 2 * H - 1 by ring, neg_div, ← div_neg, neg_sub]

private theorem setLIntegral_Ioo_symm_abs_rpow {H γ : ℝ} (hγ : 1 / 2 - H < γ) :
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ENNReal.ofReal (|p.1 - p.2| ^ (2 * γ + 2 * H - 2)) =
      ENNReal.ofReal (2 / ((2 * γ + 2 * H - 1) * (2 * γ + 2 * H))) := by
  set α : ℝ := 2 * γ + 2 * H - 2
  have hα : -1 < α := by dsimp [α]; linarith
  have hα1 : 0 < α + 1 := by linarith
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable]
  have hinner : ∀ x ∈ Ioo (0 : ℝ) 1,
      ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (|x - y| ^ α) = ENNReal.ofReal (α + 1)⁻¹ *
        (ENNReal.ofReal (x ^ (α + 1)) + ENNReal.ofReal ((1 - x) ^ (α + 1))) := fun x hx ↦ by
    have hsplit : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] (Ioo (0 : ℝ) x ∪ Ioo x 1 : Set ℝ) := by
      filter_upwards [ae_ne_real x] with y hy; simp only [mem_Ioo, mem_union]
      exact ⟨fun ⟨h0, h1⟩ ↦ (lt_or_gt_of_ne hy).imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, h1⟩),
        fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.trans hx.2⟩) (fun h ↦ ⟨hx.1.trans h.1, h.2⟩)⟩
    have hl : ∫⁻ y in Ioo (0 : ℝ) x, ENNReal.ofReal (|x - y| ^ α) =
        ENNReal.ofReal (x ^ (α + 1) / (α + 1)) := by
      rw [← setLIntegral_Ioo_sub_left_rpow hα hx.1.le]
      exact setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
        rw [abs_of_pos (sub_pos.mpr hy.2)]
    have hr : ∫⁻ y in Ioo x (1 : ℝ), ENNReal.ofReal (|x - y| ^ α) =
        ENNReal.ofReal ((1 - x) ^ (α + 1) / (α + 1)) := by
      have hchg := (measurePreserving_sub_right volume x).setLIntegral_comp_preimage_emb
        (Homeomorph.subRight x).measurableEmbedding (fun t : ℝ ↦ ENNReal.ofReal (t ^ α))
        (Ioo (0 : ℝ) (1 - x))
      rw [show (fun y : ℝ ↦ y - x) ⁻¹' Ioo (0 : ℝ) (1 - x) = Ioo x (1 : ℝ) from
        Set.ext fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩] at hchg
      rw [← TauCeti.lintegral_ofReal_rpow_Ioo hα (sub_nonneg.mpr hx.2.le), ← hchg]
      exact setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy.1)]
    have hdisj : Disjoint (Ioo (0 : ℝ) x) (Ioo x 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2.le h2.1
    rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo hdisj, hl, hr]
    simp_rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hα1.le), mul_add]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (Measurable.ennreal_ofReal (by fun_prop)),
    TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) zero_le_one,
    setLIntegral_Ioo_sub_left_rpow (by linarith) zero_le_one, Real.one_rpow,
    ← ENNReal.ofReal_add (div_nonneg zero_le_one (by linarith))
      (div_nonneg zero_le_one (by linarith)), ← ENNReal.ofReal_mul (inv_nonneg.mpr hα1.le)]
  congr 1; rw [show α + 1 = 2 * γ + 2 * H - 1 by dsimp [α]; ring,
    show 2 * γ + 2 * H - 1 + 1 = 2 * γ + 2 * H by ring]
  field_simp (disch := linarith); ring

private theorem setLIntegral_ext_const_mul {H c : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hc : 0 ≤ c) :
    ∫⁻ p in extProd, ENNReal.ofReal (c / |p.1 - p.2| ^ (2 - 2 * H)) ≤
      ENNReal.ofReal (2 * c / (H * (1 - 2 * H))) := by
  let ind : ℝ → ℝ := Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ 1)
  have hof := ofReal_norm_sq_eq (indicatorIoc hH0 hH1 (a := 0) (b := 1) le_rfl zero_le_one le_rfl)
    (f := ind) (by rw [indicatorIoc_toLp]; exact indicatorConstLp_coeFn)
  rw [norm_sq_indicatorIoc, sub_zero, Real.one_rpow, ENNReal.ofReal_one] at hof
  have hc_pos : 0 < H * (1 - 2 * H) / 2 := by nlinarith
  have htot : ∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal ((ind p.1 - ind p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) =
      ENNReal.ofReal (2 / (H * (1 - 2 * H))) := by
    rw [← ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top,
      ← hof, ← ENNReal.ofReal_mul hc_pos.le,
      show H * (1 - 2 * H) / 2 * (2 / (H * (1 - 2 * H))) = 1 from by
        field_simp (disch := linarith), ENNReal.ofReal_one]
  have hE_eq : ∫⁻ p in extProd, ENNReal.ofReal (1 / |p.1 - p.2| ^ (2 - 2 * H)) =
      ∫⁻ p in extProd, ENNReal.ofReal ((ind p.1 - ind p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) :=
    setLIntegral_congr_fun measurableSet_extProd fun p hpE ↦ by
      dsimp only [ind]
      rcases hpE with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Set.indicator_of_mem (Ioo_subset_Ioc_self h1),
          Set.indicator_of_notMem (notMem_Ioc_of_extSet h2)]; norm_num
      · rw [Set.indicator_of_notMem (notMem_Ioc_of_extSet h1),
          Set.indicator_of_mem (Ioo_subset_Ioc_self h2)]; norm_num
  simp_rw [ofReal_const_div hc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left (hE_eq.trans_le (htot ▸ setLIntegral_le_lintegral _ _))
    zero_le).trans ?_
  rw [← ENNReal.ofReal_mul hc]; exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private theorem setLIntegral_Ioo_prod_abs_sub_le {S : Set ℝ} (hS : MeasurableSet S)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ p in {p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | |p.1 - p.2| ∈ S}, φ |p.1 - p.2| ≤
      2 * ∫⁻ u in Ioi (0 : ℝ), S.indicator φ u := by
  let Q : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ |p.1 - p.2| ∈ S}
  have hQm : MeasurableSet Q :=
    (measurableSet_Ioo.preimage measurable_fst).inter (hS.preimage (by fun_prop))
  have hmQ : Measurable (Q.indicator fun p : ℝ × ℝ ↦ φ |p.1 - p.2|) :=
    (hφ.comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦ |p.1 - p.2|)).indicator hQm
  have hQ_eq : ∫⁻ p in Q, φ |p.1 - p.2| = ∫⁻ u : ℝ, S.indicator φ |u| := by
    rw [← lintegral_indicator hQm, Measure.volume_eq_prod, lintegral_prod _ hmQ.aemeasurable]
    have hx : ∀ x : ℝ, ∫⁻ y : ℝ, Q.indicator (fun p ↦ φ |p.1 - p.2|) (x, y) =
        (Ioo (0 : ℝ) 1).indicator (fun _ ↦ ∫⁻ u : ℝ, S.indicator φ |u|) x := fun x ↦ by
      by_cases hxI : x ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hxI, ← (measurePreserving_sub_left_real x).lintegral_comp_emb
          (Homeomorph.subLeft x).measurableEmbedding (fun u ↦ S.indicator φ |u|)]
        exact lintegral_congr fun y ↦ by
          by_cases hyS : |x - y| ∈ S
          · rw [Set.indicator_of_mem (⟨hxI, hyS⟩ : (x, y) ∈ Q), Set.indicator_of_mem hyS]
          · rw [Set.indicator_of_notMem (fun (h : (x, y) ∈ Q) ↦ hyS h.2),
              Set.indicator_of_notMem hyS]
      · rw [Set.indicator_of_notMem hxI]
        exact (lintegral_congr fun y ↦
          Set.indicator_of_notMem (fun (h : (x, y) ∈ Q) ↦ hxI h.1) _).trans lintegral_zero
    simp_rw [hx, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_one, mul_one]
  have hsymm : ∫⁻ u : ℝ, S.indicator φ |u| = 2 * ∫⁻ u in Ioi (0 : ℝ), S.indicator φ u := by
    have huniv : (univ : Set ℝ) =ᵐ[volume] (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) := by
      filter_upwards [ae_ne_real 0] with u hu
      exact ⟨fun _ ↦ lt_or_gt_of_ne hu, fun _ ↦ mem_univ u⟩
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (mem_Iio.mp h1).le (mem_Ioi.mp h2)
    have hneg : ∫⁻ u in Iio (0 : ℝ), S.indicator φ |u| = ∫⁻ u in Ioi (0 : ℝ), S.indicator φ u := by
      have hm := (Measure.measurePreserving_neg
        (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (S.indicator φ) (Ioi 0)
      rw [show Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) by ext u; simp] at hm
      rw [← hm]; exact setLIntegral_congr_fun measurableSet_Iio fun u hu ↦ by
        rw [abs_of_neg (mem_Iio.mp hu)]
    have hpos : ∫⁻ u in Ioi (0 : ℝ), S.indicator φ |u| = ∫⁻ u in Ioi (0 : ℝ), S.indicator φ u :=
      setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [abs_of_pos (mem_Ioi.mp hu)]
    rw [← setLIntegral_univ, setLIntegral_congr huniv, lintegral_union measurableSet_Ioi hdisj,
      hneg, hpos, ← two_mul]
  have hsub : {p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | |p.1 - p.2| ∈ S} ⊆ Q :=
    fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  exact (lintegral_mono_set hsub).trans_eq (hQ_eq.trans hsymm)

private theorem setLIntegral_Ioo_sq_add_rpow_le {H h : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hh : 0 < h) :
    ∫⁻ p in Ioo (0 : ℝ) h ×ˢ Ioo (0 : ℝ) h, ENNReal.ofReal (1 / (p.1 + p.2) ^ (2 - 2 * H)) ≤
      ENNReal.ofReal (h ^ (2 * H) / (2 * H * (1 - 2 * H))) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable]
  have hinner : ∀ u ∈ Ioo (0 : ℝ) h,
      ∫⁻ v in Ioo (0 : ℝ) h, ENNReal.ofReal (1 / (u + v) ^ (2 - 2 * H)) ≤
        ENNReal.ofReal (1 - 2 * H)⁻¹ * ENNReal.ofReal (u ^ (2 * H - 1)) := fun u hu ↦ by
    have hchg := (measurePreserving_add_left (volume : Measure ℝ) u).setLIntegral_comp_preimage_emb
      (Homeomorph.addLeft u).measurableEmbedding
      (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(2 - 2 * H)))) (Ioi u)
    rw [show (fun v : ℝ ↦ u + v) ⁻¹' Ioi u = Ioi (0 : ℝ) by ext v; simp] at hchg
    refine (lintegral_mono_set Ioo_subset_Ioi_self).trans ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)),
      show (1 - 2 * H)⁻¹ * u ^ (2 * H - 1) = u ^ (2 * H - 1) / (1 - 2 * H) by ring,
      ← setLIntegral_Ioi_rpow_neg hH1 hu.1, ← hchg]
    exact (setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
      rw [one_div, Real.rpow_neg (by linarith [hu.1, mem_Ioi.mp hv])]).le
  refine (setLIntegral_mono_ae' measurableSet_Ioo (.of_forall hinner)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : -1 < 2 * H - 1) hh.le,
    show (2 * H - 1) + 1 = 2 * H by ring, ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith))]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp (disch := linarith)))

end PrivateHelpers

/-! ### Continuous embedding of `γ`-Hölder functions (`γ > 1 / 2 - H`) -/

section HolderEmbedding

private theorem holder_sq_div_rpow_le {H γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) {x y a b : ℝ}
    (hhol : |a - b| ≤ L * |x - y| ^ γ) :
    (a - b) ^ 2 / |x - y| ^ (2 - 2 * H) ≤ L ^ 2 * |x - y| ^ (2 * γ + 2 * H - 2) := by
  rcases eq_or_ne x y with rfl | hne
  · rw [sub_self, abs_zero, Real.zero_rpow hγ.ne', mul_zero] at hhol
    simpa [abs_nonpos_iff.mp hhol] using
      mul_nonneg (sq_nonneg L) (Real.rpow_nonneg (abs_nonneg (0 : ℝ)) _)
  · have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
    refine (div_le_div_of_nonneg_right (sq_le_sq_of_abs_le
      (mul_nonneg hL (Real.rpow_nonneg hd.le _)) hhol) (Real.rpow_nonneg hd.le _)).trans_eq ?_
    rw [rpow_sq_mul_two hd.le, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hd.le, ← Real.rpow_add hd]
    congr 2; ring

/-- Explicit Gagliardo double-integral upper bound for `Set.indicator (Set.Icc 0 1) g` of a
bounded `γ`-Hölder function `g : ℝ → ℝ` with `γ > 1 / 2 - H`. -/
theorem lintegral_gagliardo_indicator_le_of_holder {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {γ M₀ L : ℝ} (hγ : 1 / 2 - H < γ) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ M₀)
    (hg_hol : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t - g s| ≤ L * |t - s| ^ γ) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal
      ((Set.indicator (Set.Icc (0 : ℝ) 1) g p.1 -
        Set.indicator (Set.Icc (0 : ℝ) 1) g p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))) ≤
      ENNReal.ofReal
        (2 * M₀ ^ 2 / (H * (1 - 2 * H)) +
          L ^ 2 * 2 / ((2 * γ + 2 * H - 1) * (2 * γ + 2 * H))) := by
  let f : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) g
  let I : Set ℝ := Ioo (0 : ℝ) 1
  let U₁ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (M₀ ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))
  let U₂ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (L ^ 2 * |p.1 - p.2| ^ (2 * γ + 2 * H - 2))
  have hx_ae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 ∧ x ≠ 1 := (ae_ne_real 0).and (ae_ne_real 1)
  have hpt_ae : ∀ᵐ p : ℝ × ℝ ∂volume,
      ENNReal.ofReal ((f p.1 - f p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) ≤
        extProd.indicator U₁ p + (I ×ˢ I).indicator U₂ p := by
    filter_upwards [ae_prod_fst hx_ae, ae_prod_snd hx_ae] with p ⟨hp1_0, hp1_1⟩ ⟨hp2_0, hp2_1⟩
    have hbd_sq : ∀ x ∈ I, (g x) ^ 2 ≤ M₀ ^ 2 :=
      fun x hx ↦ sq_le_sq_of_abs_le hM₀ (hg_bdd x (Ioo_subset_Icc_self hx))
    rcases mem_Ioo_or_extSet hp1_0 hp1_1 with h1I | h1S <;>
        rcases mem_Ioo_or_extSet hp2_0 hp2_1 with h2I | h2S
    · refine le_add_self.trans' ?_; rw [Set.indicator_of_mem (mk_mem_prod h1I h2I)]
      simp only [f, Set.indicator_of_mem (Ioo_subset_Icc_self h1I),
        Set.indicator_of_mem (Ioo_subset_Icc_self h2I)]
      exact ENNReal.ofReal_le_ofReal (holder_sq_div_rpow_le (by linarith) hL
        (hg_hol p.2 (Ioo_subset_Icc_self h2I) p.1 (Ioo_subset_Icc_self h1I)))
    · refine le_self_add.trans' ?_; rw [Set.indicator_of_mem (Or.inl (mk_mem_prod h1I h2S))]
      simp only [f, Set.indicator_of_mem (Ioo_subset_Icc_self h1I),
        Set.indicator_of_notMem (notMem_Icc_of_extSet h2S), sub_zero]
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (hbd_sq p.1 h1I) (Real.rpow_nonneg (abs_nonneg _) _))
    · refine le_self_add.trans' ?_; rw [Set.indicator_of_mem (Or.inr (mk_mem_prod h1S h2I))]
      simp only [f, Set.indicator_of_notMem (notMem_Icc_of_extSet h1S),
        Set.indicator_of_mem (Ioo_subset_Icc_self h2I), zero_sub, neg_sq]
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (hbd_sq p.2 h2I) (Real.rpow_nonneg (abs_nonneg _) _))
    · simp [f, Set.indicator_of_notMem (notMem_Icc_of_extSet h1S),
        Set.indicator_of_notMem (notMem_Icc_of_extSet h2S)]
  have hU₂_val : ∫⁻ p in I ×ˢ I, U₂ p =
      ENNReal.ofReal (L ^ 2 * 2 / ((2 * γ + 2 * H - 1) * (2 * γ + 2 * H))) := by
    simp_rw [U₂, ENNReal.ofReal_mul (sq_nonneg L), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [setLIntegral_Ioo_symm_abs_rpow hγ, ← ENNReal.ofReal_mul (sq_nonneg L), mul_div_assoc']
  refine (lintegral_mono_ae hpt_ae).trans ?_
  have hU₁m : Measurable U₁ := by dsimp [U₁]; fun_prop
  rw [lintegral_add_left (hU₁m.indicator measurableSet_extProd),
    lintegral_indicator measurableSet_extProd,
    lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), hU₂_val]
  refine (add_le_add (setLIntegral_ext_const_mul hH0 hH1 (sq_nonneg M₀)) le_rfl).trans_eq ?_
  have hd1 : 0 < H * (1 - 2 * H) := mul_pos hH0 (by linarith)
  have hd2 : 0 < (2 * γ + 2 * H - 1) * (2 * γ + 2 * H) := mul_pos (by linarith) (by linarith)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Finiteness of the Gagliardo double `lintegral` of `Set.indicator (Set.Icc 0 1) g` for any
bounded `γ`-Hölder function `g : ℝ → ℝ` with `γ > 1 / 2 - H`. -/
theorem lintegral_gagliardo_indicator_lt_top_of_holder {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {γ M₀ L : ℝ} (hγ : 1 / 2 - H < γ) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ M₀)
    (hg_hol : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t - g s| ≤ L * |t - s| ^ γ) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal
      ((Set.indicator (Set.Icc (0 : ℝ) 1) g p.1 -
        Set.indicator (Set.Icc (0 : ℝ) 1) g p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))) < ⊤ :=
  (lintegral_gagliardo_indicator_le_of_holder hH0 hH1 hγ hM₀ hL hg_bdd hg_hol).trans_lt
    ENNReal.ofReal_lt_top

private theorem memLp_indicator_Icc_of_bdd {M₀ : ℝ} {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ M₀) :
    MemLp (Set.indicator (Set.Icc (0 : ℝ) 1) g) 2 (volume : Measure ℝ) :=
  (memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet M₀
    (Or.inr (measure_Icc_lt_top (μ := (volume : Measure ℝ)) (a := 0) (b := 1)).ne)).mono
    ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr hg_meas) (.of_forall fun t ↦ by
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · simp [Set.indicator_of_mem ht, Real.norm_eq_abs, (hg_bdd t ht).trans (le_abs_self M₀)]
      · simp [Set.indicator_of_notMem ht])

/-- Embed a bounded `γ`-Hölder function `g : ℝ → ℝ` (`γ > 1 / 2 - H`) on `[0, 1]` as an element
of `FbmSobolevSpace H hH0 hH1`. -/
def ofHolder {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) {γ M₀ L : ℝ} (hγ : 1 / 2 - H < γ)
    (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ M₀)
    (hg_hol : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t - g s| ≤ L * |t - s| ^ γ) :
    FbmSobolevSpace H hH0 hH1 :=
  ofFunction hH0 hH1 (memLp_indicator_Icc_of_bdd hg_meas hg_bdd)
    (lintegral_gagliardo_indicator_lt_top_of_holder hH0 hH1 hγ hM₀ hL hg_bdd hg_hol).ne

/-- The `L²` representative of `ofHolder` agrees almost everywhere with
`Set.indicator (Set.Icc 0 1) g`. -/
theorem ofHolder_toLp_ae {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) {γ M₀ L : ℝ}
    (hγ : 1 / 2 - H < γ) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ M₀)
    (hg_hol : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t - g s| ≤ L * |t - s| ^ γ) :
    (ofHolder hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol).toLp =ᵐ[volume]
      Set.indicator (Set.Icc (0 : ℝ) 1) g :=
  ofFunction_toLp_ae hH0 hH1 (memLp_indicator_Icc_of_bdd hg_meas hg_bdd)
    (lintegral_gagliardo_indicator_lt_top_of_holder hH0 hH1 hγ hM₀ hL hg_bdd hg_hol).ne

/-- Explicit squared-norm bound in `FbmSobolevSpace H hH0 hH1` for `ofHolder`:
`‖ofHolder ...‖² ≤ M₀² + (H (1 - 2H) / ((2γ + 2H - 1)(2γ + 2H))) L²`. -/
theorem norm_sq_ofHolder_le {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) {γ M₀ L : ℝ}
    (hγ : 1 / 2 - H < γ) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ M₀)
    (hg_hol : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t - g s| ≤ L * |t - s| ^ γ) :
    ‖ofHolder hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol‖ ^ 2 ≤
      M₀ ^ 2 + (H * (1 - 2 * H) / ((2 * γ + 2 * H - 1) * (2 * γ + 2 * H))) * L ^ 2 := by
  have hle := (ofReal_norm_sq_eq (ofHolder hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol)
    (ofHolder_toLp_ae hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol)).le.trans
    (mul_le_mul_of_nonneg_left
      (lintegral_gagliardo_indicator_le_of_holder hH0 hH1 hγ hM₀ hL hg_bdd hg_hol) zero_le)
  have hd1 : 0 < 2 * γ + 2 * H - 1 := by linarith
  have hd2 : 0 < 2 * γ + 2 * H := by linarith
  have hfac : 0 < H * (1 - 2 * H) / 2 := by nlinarith
  have h12 : 0 < H * (1 - 2 * H) := by nlinarith
  rw [← ENNReal.ofReal_mul hfac.le] at hle
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle).trans_eq ?_
  field_simp (disch := linarith)

/-- Explicit squared-norm bound for `ofHolder` when `g 0 = 0`, removing the `M₀` dependence:
`‖ofHolder ...‖² ≤ (1 + H (1 - 2H) / ((2γ + 2H - 1)(2γ + 2H))) L²`. -/
theorem norm_sq_ofHolder_le_of_zero {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) {γ M₀ L : ℝ}
    (hγ : 1 / 2 - H < γ) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ M₀)
    (hg_hol : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t - g s| ≤ L * |t - s| ^ γ)
    (hg0 : g 0 = 0) :
    ‖ofHolder hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol‖ ^ 2 ≤
      (1 + H * (1 - 2 * H) / ((2 * γ + 2 * H - 1) * (2 * γ + 2 * H))) * L ^ 2 := by
  have hg_bdd' : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ L := fun t ht ↦ by
    have h := hg_hol 0 ⟨le_rfl, zero_le_one⟩ t ht
    rw [hg0, sub_zero, sub_zero, abs_of_nonneg ht.1] at h
    exact h.trans (mul_le_of_le_one_right hL (Real.rpow_le_one ht.1 ht.2 (by linarith)))
  have heq : ofHolder hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol =
      ofHolder hH0 hH1 hγ hL hL hg_meas hg_bdd' hg_hol :=
    ext_toLp (Lp.ext ((ofHolder_toLp_ae hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol).trans
      (ofHolder_toLp_ae hH0 hH1 hγ hL hL hg_meas hg_bdd' hg_hol).symm))
  rw [heq]; exact (norm_sq_ofHolder_le hH0 hH1 hγ hL hL hg_meas hg_bdd' hg_hol).trans_eq (by ring)

end HolderEmbedding

/-! ### Dyadic step-function approximation with explicit geometric rate -/

section DyadicApproximation

private def dyadicCellIoo (m k : ℕ) : Set ℝ :=
  Ioo ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)

private def dyadicCellIoc (m k : ℕ) : Set ℝ :=
  Set.Ioc ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)

private def adjUnion (m k : ℕ) : Set (ℝ × ℝ) :=
  (dyadicCellIoo m k ×ˢ dyadicCellIoo m (k + 1)) ∪
    (dyadicCellIoo m (k + 1) ×ˢ dyadicCellIoo m k)

private lemma measurableSet_adjUnion (m k : ℕ) : MeasurableSet (adjUnion m k) :=
  (measurableSet_Ioo.prod measurableSet_Ioo).union (measurableSet_Ioo.prod measurableSet_Ioo)

private lemma dyadic_lo_le_hi (m : ℕ) (k : Fin (2 ^ m)) :
    (k : ℝ) / (2 : ℝ) ^ m ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
  gcongr; exact_mod_cast Nat.le_succ k

private lemma dyadic_hi_le_one (m : ℕ) (k : Fin (2 ^ m)) :
    ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ 1 := by
  rw [div_le_one (by positivity)]; exact_mod_cast k.isLt

private theorem coeFn_finset_sum_lp {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℝ 2 (volume : Measure ℝ)) :
    (⇑(∑ i ∈ s, f i) : ℝ → ℝ) =ᵐ[volume] fun t ↦ ∑ i ∈ s, (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 volume] with t _; simp
  | @insert i s hi ih =>
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with t hadd hsum
    simp only [Finset.sum_insert hi, Pi.add_apply, hadd, hsum]

/-- Dyadic step function in `FbmSobolevSpace H hH0 hH1` at resolution `2 ^ (-m)` with
coefficients `c : Fin (2 ^ m) → ℝ` on the half-open intervals `(k / 2 ^ m, (k + 1) / 2 ^ m]`. -/
def dyadicStep {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (m : ℕ) (c : Fin (2 ^ m) → ℝ) :
    FbmSobolevSpace H hH0 hH1 :=
  ∑ k : Fin (2 ^ m), c k • indicatorIoc hH0 hH1 (a := (k : ℝ) / (2 : ℝ) ^ m)
    (b := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) (by positivity)
    (dyadic_lo_le_hi m k) (dyadic_hi_le_one m k)

/-- Definitional formula for `dyadicStep`. -/
theorem dyadicStep_def {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (m : ℕ)
    (c : Fin (2 ^ m) → ℝ) :
    dyadicStep hH0 hH1 m c =
      ∑ k : Fin (2 ^ m), c k • indicatorIoc hH0 hH1 (a := (k : ℝ) / (2 : ℝ) ^ m)
        (b := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) (by positivity)
        (by gcongr; exact_mod_cast Nat.le_succ k)
        (by rw [div_le_one (by positivity)]; exact_mod_cast k.isLt) := by rfl

/-- `dyadicStep` vanishes on zero coefficients. -/
@[simp]
theorem dyadicStep_zero {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (m : ℕ) :
    dyadicStep hH0 hH1 m 0 = 0 := by simp [dyadicStep_def]

/-- Every `dyadicStep` belongs to the real linear span of
`{indicator hH0 hH1 t ht | t ∈ [0, 1]}`. -/
theorem dyadicStep_mem_indicatorSpan {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (m : ℕ)
    (c : Fin (2 ^ m) → ℝ) :
    dyadicStep hH0 hH1 m c ∈
      Submodule.span ℝ (Set.range fun t : Set.Icc
          (0 : ℝ≥0) 1 ↦ indicator hH0 hH1 t.val t.property.2) := by
  rw [dyadicStep_def]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  let s : ℝ≥0 := ⟨(k : ℝ) / (2 : ℝ) ^ m, by positivity⟩
  let t : ℝ≥0 := ⟨((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m, by positivity⟩
  have hs : s ≤ 1 := by
    change (k : ℝ) / (2 : ℝ) ^ m ≤ 1; rw [div_le_one (by positivity)]; exact_mod_cast k.isLt.le
  have ht : t ≤ 1 := dyadic_hi_le_one m k
  have ht_mem : indicator hH0 hH1 t ht ∈
      Submodule.span ℝ (Set.range fun x : Set.Icc
          (0 : ℝ≥0) 1 ↦ indicator hH0 hH1 x.val x.property.2) :=
    Submodule.subset_span ⟨⟨t, ⟨zero_le, ht⟩⟩, rfl⟩
  have hs_mem : indicator hH0 hH1 s hs ∈
      Submodule.span ℝ (Set.range fun x : Set.Icc
          (0 : ℝ≥0) 1 ↦ indicator hH0 hH1 x.val x.property.2) :=
    Submodule.subset_span ⟨⟨s, ⟨zero_le, hs⟩⟩, rfl⟩
  have hsub := Submodule.sub_mem _ ht_mem hs_mem
  rwa [indicator_sub_eq_indicatorIoc hH0 hH1 hs ht (dyadic_lo_le_hi m k)] at hsub

/-- Almost-everywhere evaluation of `(dyadicStep hH0 hH1 m c).toLp`. -/
theorem dyadicStep_toLp_ae {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (m : ℕ)
    (c : Fin (2 ^ m) → ℝ) :
    (dyadicStep hH0 hH1 m c).toLp =ᵐ[volume]
      fun t : ℝ ↦ ∑ k : Fin (2 ^ m),
        Set.indicator (Set.Ioc ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m))
          (fun _ ↦ c k) t := by
  let cell : Fin (2 ^ m) → Lp ℝ 2 volume := fun k ↦
    c k • (indicatorIoc hH0 hH1 (a := (k : ℝ) / (2 : ℝ) ^ m)
      (b := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) (by positivity)
      (dyadic_lo_le_hi m k) (dyadic_hi_le_one m k)).toLp
  have hsum : (dyadicStep hH0 hH1 m c).toLp = ∑ k : Fin (2 ^ m), cell k := by
    rw [dyadicStep_def, ← toLpCLM_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, toLpCLM_apply]
  have hterm : ∀ k : Fin (2 ^ m), ((cell k : Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume]
      Set.indicator (dyadicCellIoc m k) (fun _ ↦ c k) := fun k ↦ by
    filter_upwards [Lp.coeFn_smul (c k) (indicatorIoc hH0 hH1 (a := (k : ℝ) / (2 : ℝ) ^ m)
        (b := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) (by positivity)
        (dyadic_lo_le_hi m k) (dyadic_hi_le_one m k)).toLp,
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc)
        (hμs := measure_Ioc_lt_top.ne) (c := (1 : ℝ))] with t hsmul hind
    rw [hsmul, Pi.smul_apply, indicatorIoc_toLp, hind, smul_eq_mul]
    by_cases ht : t ∈ dyadicCellIoc m k
    · rw [Set.indicator_of_mem ht]
      dsimp only [dyadicCellIoc] at ht
      rw [Set.indicator_of_mem ht, mul_one]
    · rw [Set.indicator_of_notMem ht]
      dsimp only [dyadicCellIoc] at ht
      rw [Set.indicator_of_notMem ht, mul_zero]
  rw [hsum]
  filter_upwards [coeFn_finset_sum_lp Finset.univ cell, ae_all_iff.mpr hterm] with t hfin ht
  rw [hfin]; exact Finset.sum_congr rfl fun k _ ↦ ht k

/-- Explicit constant in the dyadic step-function approximation rate in `FbmSobolevSpace H hH0 hH1`
for `γ`-Hölder functions (`γ > 1 / 2 - H`): `2 + 4H + 2H(1 - 2H) / (2γ + 2H - 1)`. -/
def dyadicApproxConst (H γ : ℝ) : ℝ :=
  2 + 4 * H + 2 * H * (1 - 2 * H) / (2 * γ + 2 * H - 1)

/-- Definitional formula for `dyadicApproxConst`. -/
theorem dyadicApproxConst_def (H γ : ℝ) :
    dyadicApproxConst H γ = 2 + 4 * H + 2 * H * (1 - 2 * H) / (2 * γ + 2 * H - 1) := by rfl

/-- Positivity of `dyadicApproxConst H γ` for `0 < H < 1 / 2` and `1 / 2 - H < γ`. -/
theorem dyadicApproxConst_pos {H γ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (hγ : 1 / 2 - H < γ) :
    0 < dyadicApproxConst H γ := by
  rw [dyadicApproxConst_def]
  have : 0 < 2 * H * (1 - 2 * H) := by nlinarith
  have : 0 < 2 * γ + 2 * H - 1 := by linarith
  positivity

private theorem dyadic_sum_indicator_eq {m : ℕ} (c : Fin (2 ^ m) → ℝ) {k : Fin (2 ^ m)} {t : ℝ}
    (ht : t ∈ dyadicCellIoo m k) :
    (∑ j : Fin (2 ^ m), Set.indicator (dyadicCellIoc m j) (fun _ ↦ c j) t) = c k := by
  dsimp only [dyadicCellIoc, dyadicCellIoo] at ht ⊢
  rw [Finset.sum_eq_single k (fun j _ hj ↦ Set.indicator_of_notMem (fun hm ↦ ?_) _)
    (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  · exact Set.indicator_of_mem (Ioo_subset_Ioc_self ht) _
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hjk | hkj
    · have : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ (k : ℝ) / (2 : ℝ) ^ m := by
        gcongr; exact_mod_cast Nat.succ_le_of_lt hjk
      linarith [hm.2, ht.1]
    · have : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ (j : ℝ) / (2 : ℝ) ^ m := by
        gcongr; exact_mod_cast Nat.succ_le_of_lt hkj
      linarith [hm.1, ht.2]

private theorem dyadic_cell_of_mem_Ioo {m : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (ht_not : ∀ j : Fin (2 ^ m), t ≠ (j : ℝ) / (2 : ℝ) ^ m) :
    ∃ k : Fin (2 ^ m), t ∈ dyadicCellIoo m k := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let k : ℕ := Nat.floor ((2 : ℝ) ^ m * t)
  have hk_lt : k < 2 ^ m :=
    (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast (mul_lt_iff_lt_one_right hpow).mpr ht1)
  refine ⟨⟨k, hk_lt⟩, lt_of_le_of_ne ?_ (ht_not ⟨k, hk_lt⟩).symm, ?_⟩
  · rw [div_le_iff₀ hpow, mul_comm]; exact Nat.floor_le (by positivity)
  · rw [lt_div_iff₀ hpow, mul_comm]
    have hlt : (2 : ℝ) ^ m * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    simpa [Nat.cast_add] using hlt

private lemma dyadic_not_far_of_near {m : ℕ} (a b : Fin (2 ^ m)) {x y : ℝ}
    (hx : x ∈ dyadicCellIoo m a) (hy : y ∈ dyadicCellIoo m b)
    (hxy : |x - y| < (2 : ℝ) ^ (-(m : ℝ))) : ¬(a.val + 2 ≤ b.val) := fun h2le ↦ by
  have hh : (2 : ℝ) ^ (-(m : ℝ)) = 1 / (2 : ℝ) ^ m := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
  have h3 : ((a.val + 1 : ℕ) : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast h2le
  have : (1 : ℝ) / (2 : ℝ) ^ m ≤ ((b.val : ℝ) - ((a.val + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ m := by
    gcongr; linarith
  have hdiff : (2 : ℝ) ^ (-(m : ℝ)) ≤ y - x := by
    rw [hh]; linarith [hx.2, hy.1, div_sub_div_same (b.val : ℝ) ((a.val + 1 : ℕ) : ℝ) ((2 : ℝ) ^ m)]
  linarith [le_abs_self (y - x), abs_sub_comm x y]

private theorem dyadic_adj_sq_div_le {H γ L B h : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hh : 0 ≤ h) {x y c₁ c₂ gx gy : ℝ} (hhol : |gx - gy| ≤ L * |x - y| ^ γ)
    (hjmp : |c₁ - c₂| ≤ B * h ^ γ) :
    ENNReal.ofReal (((c₁ - gx) - (c₂ - gy)) ^ 2 / |x - y| ^ (2 - 2 * H)) ≤
      ENNReal.ofReal (2 * L ^ 2 * |x - y| ^ (2 * γ + 2 * H - 2)) +
        ENNReal.ofReal ((2 * B ^ 2 * h ^ (2 * γ)) / |x - y| ^ (2 - 2 * H)) := by
  have hjmp_sq : (c₁ - c₂) ^ 2 ≤ B ^ 2 * h ^ (2 * γ) :=
    (sq_le_sq_of_abs_le (mul_nonneg hB (Real.rpow_nonneg hh _)) hjmp).trans_eq
      (rpow_sq_mul_two hh B)
  have h2sq : ((c₁ - gx) - (c₂ - gy)) ^ 2 ≤ 2 * ((gx - gy) ^ 2 + (c₁ - c₂) ^ 2) := by
    rw [show (c₁ - gx) - (c₂ - gy) = (c₁ - c₂) - (gx - gy) by ring]
    nlinarith [sq_nonneg ((c₁ - c₂) + (gx - gy))]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ((c₁ - gx) - (c₂ - gy)) ^ 2 / |x - y| ^ (2 - 2 * H)
      ≤ 2 * ((gx - gy) ^ 2 / |x - y| ^ (2 - 2 * H)) +
          2 * ((c₁ - c₂) ^ 2 / |x - y| ^ (2 - 2 * H)) := by
        rw [mul_div_assoc', mul_div_assoc', ← add_div, ← mul_add]
        exact div_le_div_of_nonneg_right h2sq (Real.rpow_nonneg (abs_nonneg _) _)
    _ ≤ 2 * (L ^ 2 * |x - y| ^ (2 * γ + 2 * H - 2)) +
          2 * (B ^ 2 * h ^ (2 * γ) / |x - y| ^ (2 - 2 * H)) := by
        gcongr; exact holder_sq_div_rpow_le hγ hL hhol
    _ = _ := by ring

private theorem dyadic_adj_sum_lintegral_le {H γ B : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (m : ℕ) :
    let h : ℝ := (2 : ℝ) ^ (-(m : ℝ))
    ∑ k : Fin (2 ^ m - 1), ∫⁻ p in adjUnion m k.val,
        ENNReal.ofReal ((2 * B ^ 2 * h ^ (2 * γ)) / |p.1 - p.2| ^ (2 - 2 * H)) ≤
      ENNReal.ofReal (2 * B ^ 2 * h ^ (2 * γ + 2 * H - 1) / (H * (1 - 2 * H))) := by
  intro h
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_eq : h = ((2 : ℝ) ^ m)⁻¹ := by
    dsimp [h]; rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
  let Ujmp : ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal ((2 * B ^ 2 * h ^ (2 * γ)) / |p.1 - p.2| ^ (2 - 2 * H))
  have hpair : ∀ k : ℕ, ∫⁻ p in dyadicCellIoo m k ×ˢ dyadicCellIoo m (k + 1), Ujmp p ≤
      ENNReal.ofReal (B ^ 2 * h ^ (2 * γ + 2 * H) / (H * (1 - 2 * H))) := fun k ↦ by
    let b : ℝ := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m
    have hJ1 : dyadicCellIoo m k = Ioo (b - h) b := by
      dsimp [dyadicCellIoo, b]; rw [hh_eq]; congr 1; push_cast; ring
    have hJ2 : dyadicCellIoo m (k + 1) = Ioo b (b + h) := by
      dsimp [dyadicCellIoo, b]; rw [hh_eq]; congr 1; push_cast; ring
    simp_rw [show ∀ p : ℝ × ℝ, Ujmp p = ENNReal.ofReal (2 * B ^ 2 * h ^ (2 * γ)) *
        ENNReal.ofReal (1 / |p.1 - p.2| ^ (2 - 2 * H)) from
      fun p ↦ ofReal_const_div (by positivity), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hker : ∫⁻ p in dyadicCellIoo m k ×ˢ dyadicCellIoo m (k + 1),
        ENNReal.ofReal (1 / |p.1 - p.2| ^ (2 - 2 * H)) ≤
        ENNReal.ofReal (h ^ (2 * H) / (2 * H * (1 - 2 * H))) := by
      rw [hJ1, hJ2, Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod _ (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable]
      have hinner : ∀ x ∈ Ioo (b - h) b,
          ∫⁻ y in Ioo b (b + h), ENNReal.ofReal (1 / |x - y| ^ (2 - 2 * H)) =
            ∫⁻ v in Ioo 0 h, ENNReal.ofReal (1 / ((b - x) + v) ^ (2 - 2 * H)) := fun x hx ↦ by
        have hchg := (measurePreserving_add_left (volume : Measure ℝ)
          b).setLIntegral_comp_preimage_emb (Homeomorph.addLeft b).measurableEmbedding
          (fun y : ℝ ↦ ENNReal.ofReal (1 / |x - y| ^ (2 - 2 * H))) (Ioo b (b + h))
        rw [show (fun v : ℝ ↦ b + v) ⁻¹' Ioo b (b + h) = Ioo 0 h by
          ext v; simp [add_comm]] at hchg
        rw [← hchg]; exact setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ by
          rw [abs_sub_comm, abs_of_pos (by linarith [hx.2, hv.1]),
            show b + v - x = (b - x) + v by ring]
      rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
      have hchg_u := (measurePreserving_sub_left_real b).setLIntegral_comp_preimage_emb
        (Homeomorph.subLeft b).measurableEmbedding
        (fun u : ℝ ↦ ∫⁻ v in Ioo 0 h, ENNReal.ofReal (1 / (u + v) ^ (2 - 2 * H))) (Ioo 0 h)
      rw [preimage_sub_left_Ioo, sub_zero] at hchg_u
      rw [hchg_u, ← lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (1 / (p.1 + p.2) ^ (2 - 2 * H)))
          (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact setLIntegral_Ioo_sq_add_rpow_le hH0 hH1 hh_pos
    refine (mul_le_mul_of_nonneg_left hker zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show h ^ (2 * γ + 2 * H) = h ^ (2 * γ) * h ^ (2 * H) by rw [← Real.rpow_add hh_pos]]
    field_simp (disch := linarith)
  have hUjmp_m : Measurable Ujmp := by dsimp [Ujmp]; fun_prop
  have hsymm : ∀ k : ℕ, ∫⁻ p in dyadicCellIoo m (k + 1) ×ˢ dyadicCellIoo m k, Ujmp p =
      ∫⁻ p in dyadicCellIoo m k ×ˢ dyadicCellIoo m (k + 1), Ujmp p := fun k ↦ by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      lintegral_prod _ hUjmp_m.aemeasurable, lintegral_prod_symm _ hUjmp_m.aemeasurable]
    exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by dsimp only [Ujmp]; rw [abs_sub_comm]
  have hsum : ∑ k : Fin (2 ^ m - 1), ∫⁻ p in adjUnion m k.val, Ujmp p ≤
      ((2 ^ m - 1 : ℕ) : ℝ≥0∞) *
        (2 * ENNReal.ofReal (B ^ 2 * h ^ (2 * γ + 2 * H) / (H * (1 - 2 * H)))) := by
    calc ∑ k : Fin (2 ^ m - 1), ∫⁻ p in adjUnion m k.val, Ujmp p
        = ∑ k : Fin (2 ^ m - 1),
            2 * ∫⁻ p in dyadicCellIoo m k.val ×ˢ dyadicCellIoo m (k.val + 1), Ujmp p :=
          Finset.sum_congr rfl fun k _ ↦ by
            have hdisj : Disjoint (dyadicCellIoo m k.val ×ˢ dyadicCellIoo m (k.val + 1))
                (dyadicCellIoo m (k.val + 1) ×ˢ dyadicCellIoo m k.val) :=
              Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.1.2.le h2.1.1
            have hm2 : MeasurableSet (dyadicCellIoo m (k.val + 1) ×ˢ dyadicCellIoo m k.val) :=
              measurableSet_Ioo.prod measurableSet_Ioo
            rw [adjUnion, lintegral_union hm2 hdisj, hsymm k.val, ← two_mul]
      _ ≤ ∑ _k : Fin (2 ^ m - 1), _ :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hpair k.val) zero_le
      _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  refine hsum.trans ?_
  rw [← ENNReal.ofReal_natCast (2 ^ m - 1), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : ((2 ^ m - 1 : ℕ) : ℝ) ≤ h⁻¹ := by
    rw [hh_eq, inv_inv]; exact_mod_cast Nat.sub_le (2 ^ m) 1
  have : 0 < H * (1 - 2 * H) := mul_pos hH0 (by linarith)
  calc _ ≤ h⁻¹ * (2 * (B ^ 2 * h ^ (2 * γ + 2 * H) / (H * (1 - 2 * H)))) := by gcongr
    _ = 2 * B ^ 2 * (h ^ (2 * γ + 2 * H) * h ^ (-1 : ℝ)) / (H * (1 - 2 * H)) := by
        rw [Real.rpow_neg_one]; ring
    _ = 2 * B ^ 2 * h ^ (2 * γ + 2 * H - 1) / (H * (1 - 2 * H)) := by
        rw [← Real.rpow_add hh_pos, show 2 * γ + 2 * H + -1 = 2 * γ + 2 * H - 1 by ring]

private theorem dyadic_pt_near_le {H γ L B : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    {g : ℝ → ℝ} (m : ℕ) (c : Fin (2 ^ m) → ℝ) (hc_jump : ∀ k : ℕ, (hk : k + 1 < 2 ^ m) →
      |c ⟨k + 1, hk⟩ - c ⟨k, Nat.lt_of_succ_lt hk⟩| ≤ B * ((2 : ℝ) ^ (-(m : ℝ))) ^ γ)
    {e : ℝ → ℝ} {p : ℝ × ℝ} (h1I : p.1 ∈ Ioo (0 : ℝ) 1) (h2I : p.2 ∈ Ioo (0 : ℝ) 1)
    (hnear : |p.1 - p.2| < (2 : ℝ) ^ (-(m : ℝ)))
    {j k : Fin (2 ^ m)} (hjJ : p.1 ∈ dyadicCellIoo m j) (hkJ : p.2 ∈ dyadicCellIoo m k)
    (hj_eq : e p.1 = c j - g p.1) (hk_eq : e p.2 = c k - g p.2)
    (hhol : |g p.1 - g p.2| ≤ L * |p.1 - p.2| ^ γ) :
    let h : ℝ := (2 : ℝ) ^ (-(m : ℝ))
    let Fnear : Set (ℝ × ℝ) := {p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | |p.1 - p.2| < h}
    let Uhol : ℝ × ℝ → ℝ≥0∞ :=
      fun q ↦ ENNReal.ofReal (2 * L ^ 2 * |q.1 - q.2| ^ (2 * γ + 2 * H - 2))
    let Ujmp : ℝ × ℝ → ℝ≥0∞ :=
      fun q ↦ ENNReal.ofReal ((2 * B ^ 2 * h ^ (2 * γ)) / |q.1 - q.2| ^ (2 - 2 * H))
    ENNReal.ofReal ((e p.1 - e p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) ≤
      Fnear.indicator Uhol p + ∑ k' : Fin (2 ^ m - 1), (adjUnion m k'.val).indicator Ujmp p := by
  intro h Fnear Uhol Ujmp
  have hh_nn : 0 ≤ h := by dsimp [h]; positivity
  have hpN : p ∈ Fnear := ⟨mk_mem_prod h1I h2I, hnear⟩
  have hadj : ∀ (a : ℕ) (ha : a + 1 < 2 ^ m), p ∈ adjUnion m a → |c j - c k| ≤ B * h ^ γ →
      _ := fun a ha hpA hjmp ↦ by
    have hbd := dyadic_adj_sq_div_le (H := H) hγ hL hB hh_nn hhol hjmp
    rw [← hj_eq, ← hk_eq] at hbd
    exact hbd.trans (add_le_add (Set.indicator_of_mem hpN Uhol).symm.le
      ((Set.indicator_of_mem hpA Ujmp).symm.trans_le <| Finset.single_le_sum
        (a := (⟨a, Nat.lt_sub_of_add_lt ha⟩ : Fin (2 ^ m - 1)))
        (f := fun k' : Fin (2 ^ m - 1) ↦ (adjUnion m k'.val).indicator Ujmp p)
        (fun _ _ ↦ zero_le) (Finset.mem_univ _)))
  rcases lt_trichotomy j.val k.val with hjk | heq | hkj
  · have hj1 : j.val + 1 = k.val := by have := dyadic_not_far_of_near j k hjJ hkJ hnear; omega
    have hj_adj : j.val + 1 < 2 ^ m := hj1 ▸ k.isLt
    have hjmp := hc_jump j.val hj_adj
    rw [show c ⟨j.val + 1, hj_adj⟩ = c k from congrArg c (Fin.ext hj1), abs_sub_comm] at hjmp
    exact hadj j.val hj_adj (Or.inl (mk_mem_prod hjJ (hj1 ▸ hkJ))) hjmp
  · refine le_self_add.trans' ?_; rw [Set.indicator_of_mem hpN]; refine ENNReal.ofReal_le_ofReal ?_
    rw [show (e p.1 - e p.2) ^ 2 = (g p.1 - g p.2) ^ 2 by rw [hj_eq, hk_eq, Fin.ext heq]; ring]
    exact (holder_sq_div_rpow_le hγ hL hhol).trans ((le_mul_of_one_le_left
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)) one_le_two).trans_eq
        (mul_assoc _ _ _).symm)
  · have hk1 : k.val + 1 = j.val := by
      have := dyadic_not_far_of_near k j hkJ hjJ (by simpa only [abs_sub_comm] using hnear); omega
    have hk_adj : k.val + 1 < 2 ^ m := hk1 ▸ j.isLt
    have hjmp := hc_jump k.val hk_adj
    rw [show c ⟨k.val + 1, hk_adj⟩ = c j from congrArg c (Fin.ext hk1)] at hjmp
    exact hadj k.val hk_adj (Or.inr (mk_mem_prod (hk1 ▸ hjJ) hkJ)) hjmp

private theorem dyadic_pt_ae_bound {H γ L A B : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hB : 0 ≤ B) {g : ℝ → ℝ}
    (hg_hol : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t - g s| ≤ L * |t - s| ^ γ)
    (m : ℕ) (c : Fin (2 ^ m) → ℝ)
    (hc_cell : ∀ k : Fin (2 ^ m), ∀ t ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ m)
      (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m), |c k - g t| ≤ A * ((2 : ℝ) ^ (-(m : ℝ))) ^ γ)
    (hc_jump : ∀ k : ℕ, (hk : k + 1 < 2 ^ m) →
      |c ⟨k + 1, hk⟩ - c ⟨k, Nat.lt_of_succ_lt hk⟩| ≤ B * ((2 : ℝ) ^ (-(m : ℝ))) ^ γ) :
    let h : ℝ := (2 : ℝ) ^ (-(m : ℝ))
    let e : ℝ → ℝ := fun t ↦
      (∑ k : Fin (2 ^ m), Set.indicator (dyadicCellIoc m k) (fun _ ↦ c k) t) -
        Set.indicator (Set.Icc (0 : ℝ) 1) g t
    ∀ᵐ p : ℝ × ℝ ∂volume,
      ENNReal.ofReal ((e p.1 - e p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) ≤
        extProd.indicator (fun q ↦
            ENNReal.ofReal ((A ^ 2 * h ^ (2 * γ)) / |q.1 - q.2| ^ (2 - 2 * H))) p +
          {p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | h ≤ |p.1 - p.2|}.indicator (fun q ↦
            ENNReal.ofReal ((4 * A ^ 2 * h ^ (2 * γ)) / |q.1 - q.2| ^ (2 - 2 * H))) p +
          {p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | |p.1 - p.2| < h}.indicator (fun q ↦
            ENNReal.ofReal (2 * L ^ 2 * |q.1 - q.2| ^ (2 * γ + 2 * H - 2))) p +
          ∑ k : Fin (2 ^ m - 1), (adjUnion m k.val).indicator
            (fun q ↦ ENNReal.ofReal ((2 * B ^ 2 * h ^ (2 * γ)) / |q.1 - q.2| ^ (2 - 2 * H))) p := by
  intro h e
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hgood_ae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 ∧ t ≠ 1 ∧ ∀ j : Fin (2 ^ m), t ≠ (j : ℝ) / (2 : ℝ) ^ m :=
    (ae_ne_real 0).and ((ae_ne_real 1).and (ae_all_iff.mpr fun j ↦ ae_ne_real _))
  filter_upwards [ae_prod_fst hgood_ae, ae_prod_snd hgood_ae]
    with p ⟨h1_0, h1_1, h1_not⟩ ⟨h2_0, h2_1, h2_not⟩
  have he_S : ∀ t ∈ extSet, e t = 0 := fun t htS ↦ by
    have hnot := notMem_Icc_of_extSet htS
    have hsum0 : (∑ k : Fin (2 ^ m), Set.indicator (dyadicCellIoc m k) (fun _ ↦ c k) t) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (fun (hm : t ∈ dyadicCellIoc m k) ↦
        hnot ⟨le_trans (by positivity) hm.1.le, le_trans hm.2 (dyadic_hi_le_one m k)⟩) _
    dsimp [e]; rw [hsum0, Set.indicator_of_notMem hnot, sub_zero]
  have he_I : ∀ t ∈ Ioo (0 : ℝ) 1, (∀ j : Fin (2 ^ m), t ≠ (j : ℝ) / (2 : ℝ) ^ m) →
      ∃ k : Fin (2 ^ m), t ∈ dyadicCellIoo m k ∧ e t = c k - g t ∧ |e t| ≤ A * h ^ γ :=
    fun t ht ht_not ↦ by
      obtain ⟨k, hk⟩ := dyadic_cell_of_mem_Ioo ht.1 ht.2 ht_not
      have hsm : e t = c k - g t := by
        dsimp [e]; rw [dyadic_sum_indicator_eq c hk, Set.indicator_of_mem (Ioo_subset_Icc_self ht)]
      exact ⟨k, hk, hsm, hsm ▸ hc_cell k t (Ioo_subset_Icc_self hk)⟩
  let Ffar : Set (ℝ × ℝ) := {p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | h ≤ |p.1 - p.2|}
  let Uext : ℝ × ℝ → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal ((A ^ 2 * h ^ (2 * γ)) / |q.1 - q.2| ^ (2 - 2 * H))
  let Ufar : ℝ × ℝ → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal ((4 * A ^ 2 * h ^ (2 * γ)) / |q.1 - q.2| ^ (2 - 2 * H))
  have hext : ∀ {t : ℝ}, |e t| ≤ A * h ^ γ → p ∈ extProd →
      ENNReal.ofReal ((e t) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) ≤ extProd.indicator Uext p :=
    fun {t} hbd hpE ↦ by
      have hsq := (sq_le_sq_of_abs_le (mul_nonneg hA (Real.rpow_nonneg hh_pos.le _)) hbd).trans_eq
        (rpow_sq_mul_two hh_pos.le A)
      rw [Set.indicator_of_mem hpE]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hsq
        (Real.rpow_nonneg (abs_nonneg _) _))
  rcases mem_Ioo_or_extSet h1_0 h1_1 with h1I | h1S <;>
      rcases mem_Ioo_or_extSet h2_0 h2_1 with h2I | h2S
  · obtain ⟨j, hjJ, hj_eq, hj_bd⟩ := he_I p.1 h1I h1_not
    obtain ⟨k, hkJ, hk_eq, hk_bd⟩ := he_I p.2 h2I h2_not
    rcases le_or_gt h |p.1 - p.2| with hfar | hnear
    · have hle : (e p.1 - e p.2) ^ 2 ≤ 4 * A ^ 2 * h ^ (2 * γ) := by
        have habs : |e p.1 - e p.2| ≤ 2 * (A * h ^ γ) :=
          (abs_sub _ _).trans (by linarith [hj_bd, hk_bd])
        exact (sq_le_sq_of_abs_le (by positivity) habs).trans_eq
          (by rw [mul_pow, rpow_sq_mul_two hh_pos.le A]; ring)
      have hU : ENNReal.ofReal ((e p.1 - e p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) ≤
          Ffar.indicator Ufar p := by
        rw [Set.indicator_of_mem (⟨mk_mem_prod h1I h2I, hfar⟩ : p ∈ Ffar)]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hle
          (Real.rpow_nonneg (abs_nonneg _) _))
      exact hU.trans ((le_add_self.trans le_self_add).trans le_self_add)
    · have hnr := dyadic_pt_near_le (H := H) hγ hL hB m c hc_jump h1I h2I hnear hjJ hkJ hj_eq
        hk_eq (hg_hol p.2 (Ioo_subset_Icc_self h2I) p.1 (Ioo_subset_Icc_self h1I))
      dsimp only [h]; exact hnr.trans (by rw [add_assoc]; exact le_add_self)
  · obtain ⟨_, _, _, hj_bd⟩ := he_I p.1 h1I h1_not; rw [he_S p.2 h2S, sub_zero]
    exact (hext hj_bd (Or.inl (mk_mem_prod h1I h2S))).trans
      ((le_self_add.trans le_self_add).trans le_self_add)
  · obtain ⟨_, _, _, hk_bd⟩ := he_I p.2 h2I h2_not; rw [he_S p.1 h1S, zero_sub, neg_sq]
    exact (hext hk_bd (Or.inr (mk_mem_prod h1S h2I))).trans
      ((le_self_add.trans le_self_add).trans le_self_add)
  · rw [he_S p.1 h1S, he_S p.2 h2S, sub_zero, zero_pow two_ne_zero, zero_div, ENNReal.ofReal_zero]
    exact zero_le

private theorem dyadic_far_lintegral_le {H γ A : ℝ} (hH1 : H < 1 / 2) {h : ℝ} (hh_pos : 0 < h) :
    ∫⁻ p in {p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | h ≤ |p.1 - p.2|},
        ENNReal.ofReal ((4 * A ^ 2 * h ^ (2 * γ)) / |p.1 - p.2| ^ (2 - 2 * H)) ≤
      ENNReal.ofReal (8 * A ^ 2 * h ^ (2 * γ + 2 * H - 1) / (1 - 2 * H)) := by
  have hmφ : Measurable
      (fun t : ℝ ↦ ENNReal.ofReal ((4 * A ^ 2 * h ^ (2 * γ)) / t ^ (2 - 2 * H))) :=
    (measurable_const.div (measurable_id.pow_const _)).ennreal_ofReal
  refine (setLIntegral_Ioo_prod_abs_sub_le measurableSet_Ici hmφ).trans ?_
  have hs : ∫⁻ u in Ioi (0 : ℝ), (Ici h).indicator
      (fun t ↦ ENNReal.ofReal (4 * A ^ 2 * h ^ (2 * γ) / t ^ (2 - 2 * H))) u =
      ∫⁻ u in Ici h, ENNReal.ofReal (4 * A ^ 2 * h ^ (2 * γ) / u ^ (2 - 2 * H)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ici]
    exact lintegral_congr fun u ↦ by by_cases hu : h ≤ u <;> simp [hu, hh_pos.trans_le]
  have hpos : ∫⁻ u in Ioi (0 : ℝ), (Ici h).indicator
      (fun t ↦ ENNReal.ofReal (4 * A ^ 2 * h ^ (2 * γ) / t ^ (2 - 2 * H))) u =
      ENNReal.ofReal (4 * A ^ 2 * h ^ (2 * γ)) *
        ENNReal.ofReal (h ^ (2 * H - 1) / (1 - 2 * H)) := by
    rw [hs, setLIntegral_congr Ioi_ae_eq_Ici.symm, ← setLIntegral_Ioi_rpow_neg hH1 hh_pos,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg (hh_pos.trans hu).le, div_eq_mul_inv]
  rw [hpos, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [show h ^ (2 * γ + 2 * H - 1) = h ^ (2 * γ) * h ^ (2 * H - 1) by
    rw [← Real.rpow_add hh_pos]; congr 1; ring]; ring

private theorem dyadic_near_lintegral_le {H γ L : ℝ} (hγ : 1 / 2 - H < γ) {h : ℝ}
    (hh_pos : 0 < h) :
    ∫⁻ p in {p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | |p.1 - p.2| < h},
        ENNReal.ofReal (2 * L ^ 2 * |p.1 - p.2| ^ (2 * γ + 2 * H - 2)) ≤
      ENNReal.ofReal (4 * L ^ 2 * h ^ (2 * γ + 2 * H - 1) / (2 * γ + 2 * H - 1)) := by
  have hmφ : Measurable
      (fun t : ℝ ↦ ENNReal.ofReal (2 * L ^ 2 * t ^ (2 * γ + 2 * H - 2))) :=
    (measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal
  refine (setLIntegral_Ioo_prod_abs_sub_le measurableSet_Iio hmφ).trans ?_
  have hs : ∫⁻ u in Ioi (0 : ℝ), (Iio h).indicator
      (fun t ↦ ENNReal.ofReal (2 * L ^ 2 * t ^ (2 * γ + 2 * H - 2))) u =
      ∫⁻ u in Ioo (0 : ℝ) h, ENNReal.ofReal (2 * L ^ 2 * u ^ (2 * γ + 2 * H - 2)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    exact lintegral_congr fun u ↦ by
      by_cases hu0 : 0 < u <;> by_cases huh : u < h <;> simp [hu0, huh]
  rw [hs]
  simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * L ^ 2),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hh_pos.le,
    show 2 * γ + 2 * H - 2 + 1 = 2 * γ + 2 * H - 1 by ring,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private theorem dyadic_norm_algebra {H γ A B L h : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hγ : 1 / 2 - H < γ) (hh_pos : 0 < h) (hh_le : h ≤ 1) :
    H * (1 - 2 * H) / 2 *
      (2 * (A ^ 2 * h ^ (2 * γ)) / (H * (1 - 2 * H)) +
        8 * A ^ 2 * h ^ (2 * γ + 2 * H - 1) / (1 - 2 * H) +
        4 * L ^ 2 * h ^ (2 * γ + 2 * H - 1) / (2 * γ + 2 * H - 1) +
        2 * B ^ 2 * h ^ (2 * γ + 2 * H - 1) / (H * (1 - 2 * H))) ≤
      dyadicApproxConst H γ * (A ^ 2 + B ^ 2 + L ^ 2) * h ^ (2 * γ + 2 * H - 1) := by
  have hrpow_le : h ^ (2 * γ) ≤ h ^ (2 * γ + 2 * H - 1) := by
    rw [show h ^ (2 * γ) = h ^ (2 * γ + 2 * H - 1) * h ^ (1 - 2 * H) from by
      rw [← Real.rpow_add hh_pos]; congr 1; ring]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hh_pos.le _)
      (Real.rpow_le_one hh_pos.le hh_le (by linarith))
  rw [show H * (1 - 2 * H) / 2 *
      (2 * (A ^ 2 * h ^ (2 * γ)) / (H * (1 - 2 * H)) +
        8 * A ^ 2 * h ^ (2 * γ + 2 * H - 1) / (1 - 2 * H) +
        4 * L ^ 2 * h ^ (2 * γ + 2 * H - 1) / (2 * γ + 2 * H - 1) +
        2 * B ^ 2 * h ^ (2 * γ + 2 * H - 1) / (H * (1 - 2 * H))) =
      A ^ 2 * h ^ (2 * γ) + (4 * H * A ^ 2 + B ^ 2 +
        (2 * H * (1 - 2 * H) / (2 * γ + 2 * H - 1)) * L ^ 2) * h ^ (2 * γ + 2 * H - 1) from by
      field_simp (disch := linarith); ring, dyadicApproxConst_def]
  have h12 : 0 < 2 * H * (1 - 2 * H) := by nlinarith
  have hd : 0 < 2 * γ + 2 * H - 1 := by linarith
  have : 0 ≤ 2 * H * (1 - 2 * H) / (2 * γ + 2 * H - 1) := by positivity
  calc _ ≤ ((1 + 4 * H) * A ^ 2 + B ^ 2 +
          (2 * H * (1 - 2 * H) / (2 * γ + 2 * H - 1)) * L ^ 2) * h ^ (2 * γ + 2 * H - 1) := by
        nlinarith [hrpow_le, sq_nonneg A]
    _ ≤ (2 + 4 * H + 2 * H * (1 - 2 * H) / (2 * γ + 2 * H - 1)) *
          (A ^ 2 + B ^ 2 + L ^ 2) * h ^ (2 * γ + 2 * H - 1) :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg L])
          (Real.rpow_nonneg hh_pos.le _)

/-- **Dyadic step-function approximation rate in `FbmSobolevSpace H hH0 hH1`**: for `0 < H < 1/2`,
`1/2 - H < γ`, a `γ`-Hölder function `g` on `[0, 1]`, and step coefficients `c : Fin (2 ^ m) → ℝ`
with cell error `≤ A * 2 ^ (-m γ)` and adjacent jump `≤ B * 2 ^ (-m γ)`,
`‖dyadicStep hH0 hH1 m c - ofHolder ...‖² ≤`
`dyadicApproxConst H γ * (A² + B² + L²) * 2^(-m(2γ + 2H - 1))`. -/
theorem norm_sq_dyadicStep_sub_ofHolder_le {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {γ M₀ L A B : ℝ} (hγ : 1 / 2 - H < γ) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hB : 0 ≤ B) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ M₀)
    (hg_hol : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t - g s| ≤ L * |t - s| ^ γ)
    (m : ℕ) (c : Fin (2 ^ m) → ℝ)
    (hc_cell : ∀ k : Fin (2 ^ m), ∀ t ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ m)
      (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m), |c k - g t| ≤ A * ((2 : ℝ) ^ (-(m : ℝ))) ^ γ)
    (hc_jump : ∀ k : ℕ, (hk : k + 1 < 2 ^ m) →
      |c ⟨k + 1, hk⟩ - c ⟨k, Nat.lt_of_succ_lt hk⟩| ≤ B * ((2 : ℝ) ^ (-(m : ℝ))) ^ γ) :
    ‖dyadicStep hH0 hH1 m c - ofHolder hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol‖ ^ 2 ≤
      dyadicApproxConst H γ * (A ^ 2 + B ^ 2 + L ^ 2) *
        (2 : ℝ) ^ (-(m : ℝ) * (2 * γ + 2 * H - 1)) := by
  let u := dyadicStep hH0 hH1 m c - ofHolder hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol
  let h : ℝ := (2 : ℝ) ^ (-(m : ℝ))
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le_one : h ≤ 1 := by
    dsimp [h]; rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    exact inv_le_one_of_one_le₀ (by norm_cast; exact Nat.one_le_two_pow)
  let Ffar : Set (ℝ × ℝ) := {p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | h ≤ |p.1 - p.2|}
  let Fnear : Set (ℝ × ℝ) := {p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | |p.1 - p.2| < h}
  have hm_abs : Measurable fun p : ℝ × ℝ ↦ |p.1 - p.2| :=
    continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)
  have hFfar_m : MeasurableSet Ffar :=
    (measurableSet_Ioo.prod measurableSet_Ioo).inter (measurableSet_le measurable_const hm_abs)
  have hFnear_m : MeasurableSet Fnear :=
    (measurableSet_Ioo.prod measurableSet_Ioo).inter (measurableSet_lt hm_abs measurable_const)
  have hu_ae : u.toLp =ᵐ[volume] fun t ↦
      (∑ k : Fin (2 ^ m), Set.indicator (dyadicCellIoc m k) (fun _ ↦ c k) t) -
        Set.indicator (Set.Icc (0 : ℝ) 1) g t := by
    filter_upwards [Lp.coeFn_sub (dyadicStep hH0 hH1 m c).toLp
        (ofHolder hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol).toLp,
      dyadicStep_toLp_ae hH0 hH1 m c,
      ofHolder_toLp_ae hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol] with t hsub hstep hhol
    rw [toLp_sub, hsub, Pi.sub_apply, hstep, hhol]; rfl
  have htotal_lint :
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((u.toLp p.1 - u.toLp p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) ≤
        ENNReal.ofReal (2 * (A ^ 2 * h ^ (2 * γ)) / (H * (1 - 2 * H))) +
          ENNReal.ofReal (8 * A ^ 2 * h ^ (2 * γ + 2 * H - 1) / (1 - 2 * H)) +
          ENNReal.ofReal (4 * L ^ 2 * h ^ (2 * γ + 2 * H - 1) / (2 * γ + 2 * H - 1)) +
          ENNReal.ofReal (2 * B ^ 2 * h ^ (2 * γ + 2 * H - 1) / (H * (1 - 2 * H))) := by
    rw [lintegral_gagliardo_congr_ae hu_ae]
    refine (lintegral_mono_ae (dyadic_pt_ae_bound (by linarith) hL hA hB hg_hol m c hc_cell
      hc_jump)).trans ?_
    have hm12 : Measurable fun p ↦ extProd.indicator (fun q ↦
          ENNReal.ofReal ((A ^ 2 * h ^ (2 * γ)) / |q.1 - q.2| ^ (2 - 2 * H))) p +
        Ffar.indicator (fun q ↦
          ENNReal.ofReal ((4 * A ^ 2 * h ^ (2 * γ)) / |q.1 - q.2| ^ (2 - 2 * H))) p :=
      (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_extProd |>.add
        ((Measurable.ennreal_ofReal (by fun_prop)).indicator hFfar_m)
    have hmn : Measurable fun p : ℝ × ℝ ↦ Fnear.indicator
        (fun q ↦ ENNReal.ofReal (2 * L ^ 2 * |q.1 - q.2| ^ (2 * γ + 2 * H - 2))) p :=
      (Measurable.ennreal_ofReal (by fun_prop)).indicator hFnear_m
    have hme : Measurable fun p : ℝ × ℝ ↦ extProd.indicator
        (fun q ↦ ENNReal.ofReal ((A ^ 2 * h ^ (2 * γ)) / |q.1 - q.2| ^ (2 - 2 * H))) p :=
      (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_extProd
    change ∫⁻ p : ℝ × ℝ,
        ((extProd.indicator (fun q ↦
            ENNReal.ofReal ((A ^ 2 * h ^ (2 * γ)) / |q.1 - q.2| ^ (2 - 2 * H))) p +
          Ffar.indicator (fun q ↦
            ENNReal.ofReal ((4 * A ^ 2 * h ^ (2 * γ)) / |q.1 - q.2| ^ (2 - 2 * H))) p) +
          Fnear.indicator (fun q ↦
            ENNReal.ofReal (2 * L ^ 2 * |q.1 - q.2| ^ (2 * γ + 2 * H - 2))) p) +
          ∑ k : Fin (2 ^ m - 1), (adjUnion m k.val).indicator
            (fun q ↦ ENNReal.ofReal ((2 * B ^ 2 * h ^ (2 * γ)) / |q.1 - q.2| ^ (2 - 2 * H))) p ≤ _
    have hm123 : Measurable fun p : ℝ × ℝ ↦ (extProd.indicator (fun q ↦
          ENNReal.ofReal ((A ^ 2 * h ^ (2 * γ)) / |q.1 - q.2| ^ (2 - 2 * H))) p +
        Ffar.indicator (fun q ↦
          ENNReal.ofReal ((4 * A ^ 2 * h ^ (2 * γ)) / |q.1 - q.2| ^ (2 - 2 * H))) p) +
        Fnear.indicator
          (fun q ↦ ENNReal.ofReal (2 * L ^ 2 * |q.1 - q.2| ^ (2 * γ + 2 * H - 2))) p :=
      hm12.add hmn
    rw [lintegral_add_left hm123, lintegral_add_left hm12, lintegral_add_left hme,
      lintegral_indicator measurableSet_extProd, lintegral_indicator hFfar_m,
      lintegral_indicator hFnear_m, lintegral_finsetSum _ fun k _ ↦
        (Measurable.ennreal_ofReal (by fun_prop)).indicator (measurableSet_adjUnion m k.val)]
    simp only [lintegral_indicator (measurableSet_adjUnion m _)]
    have h1 := setLIntegral_ext_const_mul hH0 hH1 (by positivity : 0 ≤ A ^ 2 * h ^ (2 * γ))
    have h2 := dyadic_far_lintegral_le (A := A) (γ := γ) hH1 hh_pos
    have h3 := dyadic_near_lintegral_le (L := L) hγ hh_pos
    have h4 := dyadic_adj_sum_lintegral_le (γ := γ) (B := B) hH0 hH1 m
    gcongr
  have hbound := (ofReal_norm_sq_eq u EventuallyEq.rfl).le.trans
    (mul_le_mul_of_nonneg_left htotal_lint zero_le)
  have hd1 : 0 < H * (1 - 2 * H) := mul_pos hH0 (by linarith)
  have hd2 : 0 < 1 - 2 * H := by linarith
  have hd3 : 0 < 2 * γ + 2 * H - 1 := by linarith
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by nlinarith)] at hbound
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound).trans ?_
  rw [show (2 : ℝ) ^ (-(m : ℝ) * (2 * γ + 2 * H - 1)) = h ^ (2 * γ + 2 * H - 1) from by
    dsimp [h]; rw [← Real.rpow_mul zero_le_two]]
  exact dyadic_norm_algebra hH0 hH1 hγ hh_pos hh_le_one

/-- Dyadic cell averages `(2 ^ m) * ∫_{k / 2^m}^{(k + 1) / 2^m} g(t) dt` of `g : ℝ → ℝ`. -/
def dyadicCellAvg (g : ℝ → ℝ) (m : ℕ) (k : Fin (2 ^ m)) : ℝ :=
  (2 : ℝ) ^ m *
    ∫ t in Set.Ioc ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m), g t

/-- Definitional formula for `dyadicCellAvg`. -/
theorem dyadicCellAvg_def (g : ℝ → ℝ) (m : ℕ) (k : Fin (2 ^ m)) :
    dyadicCellAvg g m k =
      (2 : ℝ) ^ m *
        ∫ t in Set.Ioc ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m), g t := by rfl

/-- `dyadicCellAvg` vanishes on the zero function. -/
@[simp]
theorem dyadicCellAvg_zero (m : ℕ) (k : Fin (2 ^ m)) : dyadicCellAvg 0 m k = 0 := by
  simp [dyadicCellAvg_def]

/-- Explicit geometric squared-norm error bound for dyadic cell averages of a `γ`-Hölder function
with `γ > 1 / 2 - H`. -/
theorem norm_sq_dyadicCellAvg_sub_ofHolder_le {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {γ M₀ L : ℝ} (hγ : 1 / 2 - H < γ) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ M₀)
    (hg_hol : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t - g s| ≤ L * |t - s| ^ γ)
    (m : ℕ) :
    ‖dyadicStep hH0 hH1 m (dyadicCellAvg g m) -
        ofHolder hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol‖ ^ 2 ≤
      3 * dyadicApproxConst H γ * L ^ 2 * (2 : ℝ) ^ (-(m : ℝ) * (2 * γ + 2 * H - 1)) := by
  let h : ℝ := (2 : ℝ) ^ (-(m : ℝ))
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_eq : h = ((2 : ℝ) ^ m)⁻¹ := by
    dsimp [h]; rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcell_sub : ∀ k : Fin (2 ^ m), dyadicCellIoc m k ⊆ Set.Icc (0 : ℝ) 1 :=
    fun k _ ht ↦ ⟨le_trans (by positivity) ht.1.le, ht.2.trans (dyadic_hi_le_one m k)⟩
  have hcell_int : ∀ k : Fin (2 ^ m), IntegrableOn g (dyadicCellIoc m k) volume := fun k ↦
    (integrableOn_const (C := M₀) measure_Ioc_lt_top.ne).mono'
      (hg_meas.mono_measure (Measure.restrict_mono (hcell_sub k) le_rfl))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        simpa [Real.norm_eq_abs] using hg_bdd t (hcell_sub k ht))
  have hcell_vol : ∀ k : Fin (2 ^ m), volume.real (dyadicCellIoc m k) = h := fun k ↦ by
    rw [dyadicCellIoc, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (dyadic_lo_le_hi m k)), hh_eq]
    push_cast; ring
  have havg_bound : ∀ {k : Fin (2 ^ m)} {φ : ℝ → ℝ},
      (∀ s ∈ dyadicCellIoc m k, |φ s| ≤ L * h ^ γ) →
      |(2 : ℝ) ^ m * ∫ s in dyadicCellIoc m k, φ s| ≤ L * h ^ γ := fun {k φ} hbd ↦ by
    rw [abs_mul, abs_of_pos hpow]
    calc (2 : ℝ) ^ m * |∫ s in dyadicCellIoc m k, φ s|
        ≤ (2 : ℝ) ^ m * ((L * h ^ γ) * volume.real (dyadicCellIoc m k)) := by
          gcongr; rw [← Real.norm_eq_abs]
          exact norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ))
            measure_Ioc_lt_top fun s hs ↦ by rw [Real.norm_eq_abs]; exact hbd s hs
      _ = L * h ^ γ := by
          rw [hcell_vol k, hh_eq, mul_comm (L * (((2 : ℝ) ^ m)⁻¹) ^ γ), ← mul_assoc,
            mul_inv_cancel₀ hpow.ne', one_mul]
  have hcell : ∀ k : Fin (2 ^ m), ∀ t ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ m)
      (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m), |dyadicCellAvg g m k - g t| ≤ L * h ^ γ :=
    fun k t ht ↦ by
      have hconst : (2 : ℝ) ^ m * ∫ _ in dyadicCellIoc m k, g t = g t := by
        rw [setIntegral_const, smul_eq_mul, hcell_vol k, hh_eq, ← mul_assoc,
          mul_inv_cancel₀ hpow.ne', one_mul]
      have hsub : dyadicCellAvg g m k - g t =
          (2 : ℝ) ^ m * ∫ s in dyadicCellIoc m k, (g s - g t) := by
        change (2 : ℝ) ^ m * (∫ s in dyadicCellIoc m k, g s) - g t = _
        conv_lhs => rhs; rw [← hconst]
        rw [← mul_sub, integral_sub (hcell_int k) (integrableOn_const (measure_Ioc_lt_top.ne))]
      rw [hsub]; refine havg_bound fun s hs ↦ (hg_hol t
        ⟨le_trans (by positivity) ht.1, ht.2.trans (dyadic_hi_le_one m k)⟩
        s (hcell_sub k hs)).trans ?_
      have hdist : |s - t| ≤ h := by
        rw [hh_eq, abs_sub_le_iff]
        have hlen : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m - (k : ℝ) / (2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ := by
          push_cast; ring
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist (by linarith)) hL
  have hjump : ∀ k : ℕ, (hk : k + 1 < 2 ^ m) →
      |dyadicCellAvg g m ⟨k + 1, hk⟩ - dyadicCellAvg g m ⟨k, Nat.lt_of_succ_lt hk⟩| ≤ L * h ^ γ :=
    fun k hk ↦ by
      let k₀ : Fin (2 ^ m) := ⟨k, Nat.lt_of_succ_lt hk⟩; let k₁ : Fin (2 ^ m) := ⟨k + 1, hk⟩
      have hpre : (fun s : ℝ ↦ s + h) ⁻¹' dyadicCellIoc m k₁ = dyadicCellIoc m k₀ := by
        ext s; dsimp [dyadicCellIoc, k₀, k₁]
        rw [hh_eq]; simp only [mem_preimage, mem_Ioc]; push_cast; simp only [add_div, one_div]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have hshift : ∫ s in dyadicCellIoc m k₁, g s = ∫ s in dyadicCellIoc m k₀, g (s + h) := by
        have hchg := (measurePreserving_add_right (volume : Measure ℝ) h).setIntegral_preimage_emb
          (measurableEmbedding_addRight h) g (dyadicCellIoc m k₁)
        rw [hpre] at hchg; exact hchg.symm
      have hint_shift : IntegrableOn (fun s ↦ g (s + h)) (dyadicCellIoc m k₀) volume := by
        rw [← hpre]
        exact ((measurePreserving_add_right (volume : Measure ℝ) h).integrableOn_comp_preimage
          (measurableEmbedding_addRight h)).mpr (hcell_int k₁)
      have hsub : dyadicCellAvg g m k₁ - dyadicCellAvg g m k₀ =
          (2 : ℝ) ^ m * ∫ s in dyadicCellIoc m k₀, (g (s + h) - g s) := by
        change (2 : ℝ) ^ m * (∫ s in dyadicCellIoc m k₁, g s) -
          (2 : ℝ) ^ m * (∫ s in dyadicCellIoc m k₀, g s) = _
        rw [hshift, ← mul_sub, integral_sub hint_shift (hcell_int k₀)]
      rw [hsub]; refine havg_bound fun s hs ↦ ?_
      have hs1 : s + h ∈ dyadicCellIoc m k₁ := by
        change s ∈ (fun s ↦ s + h) ⁻¹' dyadicCellIoc m k₁; rwa [hpre]
      refine (hg_hol s (hcell_sub k₀ hs) (s + h) (hcell_sub k₁ hs1)).trans_eq ?_
      rw [add_sub_cancel_left, abs_of_pos hh_pos]
  refine (norm_sq_dyadicStep_sub_ofHolder_le hH0 hH1 hγ hM₀ hL hL hL hg_meas hg_bdd hg_hol m
    (dyadicCellAvg g m) hcell hjump).trans_eq (by ring)

/-- Convergence of dyadic cell averages `dyadicStep hH0 hH1 m (dyadicCellAvg g m)` to
`ofHolder g` in `FbmSobolevSpace H hH0 hH1` for every `γ`-Hölder function (`γ > 1 / 2 - H`). -/
theorem tendsto_dyadicCellAvg {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) {γ M₀ L : ℝ}
    (hγ : 1 / 2 - H < γ) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ M₀)
    (hg_hol : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t - g s| ≤ L * |t - s| ^ γ) :
    Tendsto (fun m : ℕ ↦ dyadicStep hH0 hH1 m (dyadicCellAvg g m)) atTop
      (𝓝 (ofHolder hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun m : ℕ ↦
      ‖dyadicStep hH0 hH1 m (dyadicCellAvg g m) -
        ofHolder hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _)
      (norm_sq_dyadicCellAvg_sub_ofHolder_le hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol) ?_
    have hgeom : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ (-(2 * γ + 2 * H - 1))) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
    simp_rw [show ∀ m : ℕ, (2 : ℝ) ^ (-(m : ℝ) * (2 * γ + 2 * H - 1)) =
        ((2 : ℝ) ^ (-(2 * γ + 2 * H - 1))) ^ m from fun m ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring]
    simpa only [mul_zero] using hgeom.const_mul (3 * dyadicApproxConst H γ * L ^ 2)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

end DyadicApproximation

end FbmSobolevSpace

end ProbabilityTheory
