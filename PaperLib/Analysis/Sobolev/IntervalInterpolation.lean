module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Dual
public import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
public import TauCeti.Analysis.Normed.Lp.PiLp.ModuleTopology
public import TauCeti.Analysis.Normed.Lp.PiLp.Sign
public import TauCeti.Analysis.Normed.Lp.PiLp.Submodule
public import TauCeti.Analysis.Normed.Lp.PiLp.Topology
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# One-Dimensional Sobolev Interval Interpolation Inequalities

Gagliardo--Nirenberg norm-interpolation inequalities on `(a, b) ⊂ ℝ` (`a < b`) for scalar and
coupled functions `g : ℝ → ι → ℝ` (`[Fintype ι]`), following Giovanni Leoni, *A First Course in
Sobolev Spaces*, 2nd ed., GSM vol. 181, AMS, Theorem 7.34 and Corollary 7.36.

## Main declarations
* `MeasureTheory.vecFiberNorm`, `MeasureTheory.vecLpNorm`, `MeasureTheory.IsIntervalACOn`.
* `MeasureTheory.leoni_interval_interp_infty`, `MeasureTheory.leoni_interval_interp`,
  `MeasureTheory.leoni_scalar_interval_interp`, `MeasureTheory.leoni_interval_interp_infty_l2`,
  `MeasureTheory.leoni_scalar_interp_infty_l2`, `MeasureTheory.leoni_scalar_sq_le_avg_add_two_sqrt`.
* `MeasureTheory.leoniAlpha`, `MeasureTheory.leoni_interval_interp_sub_min`,
  `MeasureTheory.leoni_scalar_interp_sub_min`, `MeasureTheory.leoni_scalar_interp_unit_id`,
  `MeasureTheory.not_leoni_scalar_interp_without_deriv`,
  `MeasureTheory.not_leoni_scalar_interp_of_gt_length`.

## References

* Parsa Moradi, Behrooz Tahmasebi, Mohammad Ali Maddah-Ali, *Coded Computing for Resilient
  Distributed Computing: A Learning-Theoretic Framework*, arXiv:2406.00300 (2026) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section
namespace MeasureTheory
open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

private abbrev ioo (a b : ℝ) : Measure ℝ := volume.restrict (Ioo a b)

private lemma toReal_eLpNorm_zero_exp {μ : Measure ℝ} (f : ℝ → ℝ) : (eLpNorm f 0 μ).toReal = 0 := by
  by_cases hf : AEStronglyMeasurable f μ <;>
    [simp [eLpNorm_exponent_zero hf]; simp [eLpNorm_of_not_aestronglyMeasurable hf]]

/-! ### 1. Coordinate-Coupled Fiber and Interval `L^p` Norms -/
section VecLpNorm
variable {ι : Type*} [Fintype ι]

/-- Coordinate `ℓ^p` fiber norm on `ι → ℝ`: `0` at `p = 0`, and `‖WithLp.toLp p v‖` for `p ≠ 0`. -/
def vecFiberNorm (p : ℝ≥0∞) (v : ι → ℝ) : ℝ := if p = 0 then 0 else ‖WithLp.toLp p v‖

theorem vecFiberNorm_def (p : ℝ≥0∞) (v : ι → ℝ) :
    vecFiberNorm p v = if p = 0 then 0 else ‖WithLp.toLp p v‖ := by rfl

theorem vecFiberNorm_nonneg (p : ℝ≥0∞) (v : ι → ℝ) : 0 ≤ vecFiberNorm p v := by
  rw [vecFiberNorm_def]; split_ifs <;> [exact le_rfl; exact PiLp.norm_nonneg' _]

private lemma vecFiberNorm_mono (p : ℝ≥0∞) {u v : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (huv : ∀ i, u i ≤ v i) : vecFiberNorm p u ≤ vecFiberNorm p v := by
  rw [vecFiberNorm_def, vecFiberNorm_def]; split_ifs; · exact le_rfl
  exact PiLp.norm_mono fun i ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hu i), abs_of_nonneg ((hu i).trans (huv i))] using huv i

private lemma vecFiberNorm_rpow_eq_sum {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hpₜ : p ≠ ⊤) (v : ι → ℝ) :
    vecFiberNorm p v ^ p.toReal = ∑ i : ι, |v i| ^ p.toReal := by
  have hp := ENNReal.toReal_pos hp₀ hpₜ
  rw [vecFiberNorm_def, ite_eq_right hp₀, PiLp.norm_eq_sum hp,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hp.ne', Real.rpow_one]; simp_rw [Real.norm_eq_abs]

@[simp] theorem vecFiberNorm_const_smul (p : ℝ≥0∞) (c : ℝ) (v : ι → ℝ) :
    vecFiberNorm p (c • v) = |c| * vecFiberNorm p v := by
  rw [vecFiberNorm_def, vecFiberNorm_def]; split_ifs with hp₀; · simp
  rcases eq_or_ne p ⊤ with rfl | hpₜ
  · simpa [Real.norm_eq_abs] using norm_smul c (WithLp.toLp (⊤ : ℝ≥0∞) v)
  have hpos := ENNReal.toReal_pos hp₀ hpₜ; rw [PiLp.norm_eq_sum hpos, PiLp.norm_eq_sum hpos]
  simp_rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    Real.mul_rpow (abs_nonneg c) (abs_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _) (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg c),
    mul_one_div_cancel hpos.ne', Real.rpow_one]

/-- Coordinate-coupled vector `L^p((a, b); ℝ^ι)` norm on the open interval `(a, b)`. -/
def vecLpNorm (p : ℝ≥0∞) (a b : ℝ) (g : ℝ → ι → ℝ) : ℝ :=
  vecFiberNorm p fun i ↦ (eLpNorm (fun t ↦ g t i) p (volume.restrict (Ioo a b))).toReal

theorem vecLpNorm_def (p : ℝ≥0∞) (a b : ℝ) (g : ℝ → ι → ℝ) : vecLpNorm p a b g =
    vecFiberNorm p fun i ↦ (eLpNorm (fun t ↦ g t i) p (volume.restrict (Ioo a b))).toReal := by rfl

theorem vecLpNorm_nonneg (p : ℝ≥0∞) (a b : ℝ) (g : ℝ → ι → ℝ) : 0 ≤ vecLpNorm p a b g :=
  vecFiberNorm_nonneg p _

private lemma vecLpNorm_eq_sum {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hpₜ : p ≠ ⊤) (a b : ℝ) (g : ℝ → ι → ℝ) :
    vecLpNorm p a b g = (∑ i : ι, (eLpNorm (g · i) p (ioo a b)).toReal ^ p.toReal) ^
      (1 / p.toReal) := by
  rw [vecLpNorm_def, vecFiberNorm_def, ite_eq_right hp₀,
    PiLp.norm_eq_sum (ENNReal.toReal_pos hp₀ hpₜ)]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]

@[simp] theorem vecLpNorm_const_smul (p : ℝ≥0∞) (a b : ℝ) (c : ℝ) (g : ℝ → ι → ℝ) :
    vecLpNorm p a b (c • g) = |c| * vecLpNorm p a b g := by
  rw [vecLpNorm_def, vecLpNorm_def, ← abs_abs c, ← vecFiberNorm_const_smul p |c|]; congr 1; ext i
  change _ = |c| * _; rw [show (fun t ↦ (c • g) t i) = c • fun t ↦ g t i from rfl,
    eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg c)]

@[simp] theorem vecLpNorm_neg (p : ℝ≥0∞) (a b : ℝ) (g : ℝ → ι → ℝ) :
    vecLpNorm p a b (-g) = vecLpNorm p a b g := by simpa using vecLpNorm_const_smul p a b (-1) g

theorem toReal_eLpNorm_le_vecLpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) (a b : ℝ) (g : ℝ → ι → ℝ) (i : ι) :
    (eLpNorm (fun t ↦ g t i) p (volume.restrict (Ioo a b))).toReal ≤ vecLpNorm p a b g := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  rw [vecLpNorm_def, vecFiberNorm_def, ite_eq_right (zero_lt_one.trans_le hp).ne']
  simpa [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using
    PiLp.norm_apply_le (WithLp.toLp p fun j ↦ (eLpNorm (fun t ↦ g t j) p _).toReal) i

private lemma lintegral_enorm_rpow_eq {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hpₜ : p ≠ ⊤) {μ : Measure ℝ}
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ t, ‖f t‖ₑ ^ p.toReal ∂μ = eLpNorm f p μ ^ p.toReal := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hpₜ hf, ← ENNReal.rpow_mul,
    one_div_mul_cancel (ENNReal.toReal_pos hp₀ hpₜ).ne', ENNReal.rpow_one]

/-- For `0 < p < ⊤`, `(vecLpNorm p a b g) ^ p.toReal = ∑ i, ∫ t in Ioo a b, |g t i| ^ p.toReal`. -/
theorem vecLpNorm_rpow_eq_sum_integral {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hpₜ : p ≠ ⊤) {a b : ℝ}
    {g : ℝ → ι → ℝ} (hmeas : ∀ i, AEStronglyMeasurable (g · i) (volume.restrict (Ioo a b))) :
    vecLpNorm p a b g ^ p.toReal = ∑ i : ι, ∫ t in Ioo a b, |g t i| ^ p.toReal := by
  have hpos := ENNReal.toReal_pos hp₀ hpₜ; rw [vecLpNorm_eq_sum hp₀ hpₜ,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _),
    one_div_mul_cancel hpos.ne', Real.rpow_one]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_rpow, ← lintegral_enorm_rpow_eq hp₀ hpₜ (hmeas i),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) ((Real.continuous_rpow_const
      hpos.le).comp_aestronglyMeasurable (hmeas i).norm)]
  exact congrArg ENNReal.toReal <| lintegral_congr fun _ ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpos.le, Real.eNorm_eq_ofReal_abs]

theorem vecLpNorm_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) {a b : ℝ} {g₁ g₂ : ℝ → ι → ℝ}
    (hf₁ : ∀ i, eLpNorm (g₁ · i) p (volume.restrict (Ioo a b)) ≠ ⊤)
    (hf₂ : ∀ i, eLpNorm (g₂ · i) p (volume.restrict (Ioo a b)) ≠ ⊤) :
    vecLpNorm p a b (g₁ - g₂) ≤ vecLpNorm p a b g₁ + vecLpNorm p a b g₂ := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩; let v₁ : ι → ℝ := fun i ↦ (eLpNorm (g₁ · i) p (ioo a b)).toReal
  let v₂ : ι → ℝ := fun i ↦ (eLpNorm (g₂ · i) p (ioo a b)).toReal
  refine (vecFiberNorm_mono p (fun _ ↦ ENNReal.toReal_nonneg) (v := v₁ + v₂) fun i ↦ ?_).trans ?_
  · have hle := eLpNorm_add_le (f := fun t ↦ g₁ t i) (g := -fun t ↦ g₂ t i) (μ := ioo a b) hp
    rw [show ((fun t ↦ g₁ t i) + -fun t ↦ g₂ t i) = fun t ↦ g₁ t i - g₂ t i by
      ext; simp [sub_eq_add_neg], eLpNorm_neg] at hle
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf₁ i, hf₂ i⟩) hle).trans_eq
      (ENNReal.toReal_add (hf₁ i) (hf₂ i))
  · simp only [vecLpNorm_def, vecFiberNorm_def, (zero_lt_one.trans_le hp).ne', ↓reduceIte]
    exact norm_add_le (WithLp.toLp p v₁) (WithLp.toLp p v₂)

/-- Hölder log-convexity of `MeasureTheory.vecLpNorm` between `q` and `⊤` for `1 ≤ q ≤ r < ⊤`. -/
theorem vecLpNorm_le_rpow_mul_rpow_top {q r : ℝ≥0∞} (hq : 1 ≤ q) (hqr : q ≤ r) (hrₜ : r ≠ ⊤)
    {a b : ℝ} {g : ℝ → ι → ℝ} (hq_fin : ∀ i, eLpNorm (g · i) q (volume.restrict (Ioo a b)) ≠ ⊤)
    (htop_fin : ∀ i, eLpNorm (g · i) ⊤ (volume.restrict (Ioo a b)) ≠ ⊤) :
    vecLpNorm r a b g ≤ vecLpNorm q a b g ^ (q.toReal / r.toReal) *
      vecLpNorm ⊤ a b g ^ (1 - q.toReal / r.toReal) := by
  rcases eq_or_lt_of_le hqr with rfl | hqr_lt
  · simp [(ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hrₜ).ne']
  have hqₜ := (hqr_lt.trans_le le_top).ne; have hq₀ := (zero_lt_one.trans_le hq).ne'
  have hr₀ := (zero_lt_one.trans_le (hq.trans hqr)).ne'; have hq_pos := ENNReal.toReal_pos hq₀ hqₜ
  have hr_pos := ENNReal.toReal_pos hr₀ hrₜ
  have hmeas := fun i ↦ aestronglyMeasurable_of_eLpNorm_ne_top (hq_fin i)
  have hsub : 0 < r.toReal - q.toReal := sub_pos.mpr ((ENNReal.toReal_lt_toReal hqₜ hrₜ).mpr hqr_lt)
  have hcomp : ∀ i, (eLpNorm (g · i) r (ioo a b)).toReal ^ r.toReal ≤ (eLpNorm (g · i) q
      (ioo a b)).toReal ^ q.toReal * vecLpNorm ⊤ a b g ^ (r.toReal - q.toReal) := fun i ↦ by
    set c := eLpNorm (fun t ↦ g t i) ⊤ (ioo a b) ^ (r.toReal - q.toReal)
    have hc_ne : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hsub.le (htop_fin i)
    have hae : ∀ᵐ t ∂ioo a b, ‖g t i‖ₑ ^ r.toReal ≤ ‖g t i‖ₑ ^ q.toReal * c := by
      filter_upwards [eNorm_ae_le_eLpNormEssSup (fun t ↦ g t i) (ioo a b)] with t ht
      rw [← eLpNorm_exponent_top (hmeas i)] at ht; rw [show r.toReal = q.toReal +
        (r.toReal - q.toReal) by ring, ENNReal.rpow_add_of_nonneg _ _ hq_pos.le hsub.le]
      dsimp [c]; gcongr
    have hlint := (lintegral_mono_ae hae).trans_eq (lintegral_mul_const' _ _ hc_ne)
    rw [lintegral_enorm_rpow_eq hr₀ hrₜ (hmeas i), lintegral_enorm_rpow_eq hq₀ hqₜ (hmeas i)]
      at hlint; have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hq_pos.le (hq_fin i)) hc_ne) hlint
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
      at hr; exact hr.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg
      (toReal_eLpNorm_le_vecLpNorm le_top a b g i) hsub.le) (by positivity))
  have hsum : ∑ i : ι, (eLpNorm (g · i) r (ioo a b)).toReal ^ r.toReal ≤
      vecLpNorm q a b g ^ q.toReal * vecLpNorm ⊤ a b g ^ (r.toReal - q.toReal) :=
    (Finset.sum_le_sum fun i _ ↦ hcomp i).trans_eq <| by
      rw [← Finset.sum_mul, vecLpNorm_eq_sum hq₀ hqₜ, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg ENNReal.toReal_nonneg _), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  rw [vecLpNorm_eq_sum hr₀ hrₜ]; refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg ENNReal.toReal_nonneg _) hsum (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (vecLpNorm_nonneg _ _ _ _) _)
    (Real.rpow_nonneg (vecLpNorm_nonneg _ _ _ _) _), ← Real.rpow_mul (vecLpNorm_nonneg _ _ _ _),
    ← Real.rpow_mul (vecLpNorm_nonneg _ _ _ _), mul_one_div,
    show (r.toReal - q.toReal) * (1 / r.toReal) = 1 - q.toReal / r.toReal by
      field_simp [hr_pos.ne']]

/-- Coordinate-coupled `L¹ ≤ √(|ι| (b - a)) L²` bound on `(a, b)` for `a ≤ b`. -/
theorem vecLpNorm_one_le_sqrt_mul_two {a b : ℝ} (hab : a ≤ b) {g : ℝ → ι → ℝ}
    (hg : ∀ i, eLpNorm (g · i) 2 (volume.restrict (Ioo a b)) ≠ ⊤) :
    vecLpNorm 1 a b g ≤ Real.sqrt ((Fintype.card ι : ℝ) * (b - a)) * vecLpNorm 2 a b g := by
  let x : ι → ℝ := fun i ↦ (eLpNorm (fun t ↦ g t i) 2 (ioo a b)).toReal
  have h1 : ∀ i, (eLpNorm (g · i) 1 (ioo a b)).toReal ≤ Real.sqrt (b - a) * x i := fun i ↦ by
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := fun t ↦ g t i) (μ := ioo a b)
      (p := 1) (q := 2) one_le_two zero_lt_one
    simp only [ioo, Measure.restrict_apply_univ, Real.volume_Ioo] at hle
    rw [show (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num] at hle
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (hg i)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)) hle
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      ← Real.sqrt_eq_rpow, mul_comm] at hr
  have hcs : ∑ i : ι, x i ≤ Real.sqrt (Fintype.card ι) * vecLpNorm 2 a b g := by
    simpa [x, vecLpNorm_def, vecFiberNorm_def, Real.norm_eq_abs, abs_of_nonneg
      ENNReal.toReal_nonneg] using PiLp.sum_norm_le_sqrt_card_mul_norm (WithLp.toLp 2 x)
  rw [vecLpNorm_eq_sum one_ne_zero ENNReal.one_ne_top]; simp only [ENNReal.toReal_one, div_one,
    Real.rpow_one]; refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_; rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring)
end VecLpNorm

@[simp] theorem vecFiberNorm_unique {ι : Type*} [Unique ι] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (v : ι → ℝ) :
    vecFiberNorm p v = |v default| := by
  rw [vecFiberNorm_def, ite_eq_right hp₀]; rcases eq_or_ne p ⊤ with rfl | hpₜ
  · rw [PiLp.norm_eq_ciSup]; simp [Unique.eq_default, Real.norm_eq_abs]
  have hpos := ENNReal.toReal_pos hp₀ hpₜ; rw [PiLp.norm_eq_sum hpos, Finset.univ_unique,
    Finset.sum_singleton]; dsimp; rw [← Real.rpow_mul (abs_nonneg _),
    mul_one_div_cancel hpos.ne', Real.rpow_one]

@[simp] theorem vecLpNorm_unique {ι : Type*} [Unique ι] (p : ℝ≥0∞) (a b : ℝ) (f : ℝ → ℝ) :
    vecLpNorm p a b (fun t (_ : ι) ↦ f t) = (eLpNorm f p (volume.restrict (Ioo a b))).toReal := by
  rcases eq_or_ne p 0 with rfl | hp₀ <;> [simp [vecLpNorm, vecFiberNorm, toReal_eLpNorm_zero_exp];
    rw [vecLpNorm_def, vecFiberNorm_unique hp₀, abs_of_nonneg ENNReal.toReal_nonneg]]

/-! ### 2. Fundamental Theorem of Calculus Hypothesis on `[a, b]` -/

/-- Coordinatewise FTC relation on `[a, b]` for `g` and `g'`. -/
def IsIntervalACOn {ι : Type*} (a b : ℝ) (g g' : ℝ → ι → ℝ) : Prop :=
  ∀ i : ι, ContinuousOn (fun t ↦ g t i) (Icc a b) ∧ IntegrableOn (fun t ↦ g' t i) (Ioo a b) volume ∧
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, g y i - g x i = ∫ t in x..y, g' t i

@[simp, grind =] theorem isIntervalACOn_iff {ι : Type*} {a b : ℝ} {g g' : ℝ → ι → ℝ} :
    IsIntervalACOn a b g g' ↔ ∀ i : ι, ContinuousOn (fun t ↦ g t i) (Icc a b) ∧
      IntegrableOn (fun t ↦ g' t i) (Ioo a b) volume ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, g y i - g x i = ∫ t in x..y, g' t i := by rfl

theorem IsIntervalACOn.memLp {ι : Type*} {a b : ℝ} {g g' : ℝ → ι → ℝ} (h : IsIntervalACOn a b g g')
    (q : ℝ≥0∞) (i : ι) : MemLp (fun t ↦ g t i) q (volume.restrict (Ioo a b)) :=
  (h i).1.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self q

theorem IsIntervalACOn.eLpNorm_ne_top {ι : Type*} {a b : ℝ} {g g' : ℝ → ι → ℝ}
    (h : IsIntervalACOn a b g g') (q : ℝ≥0∞) (i : ι) :
    eLpNorm (fun t ↦ g t i) q (volume.restrict (Ioo a b)) ≠ ⊤ := (h.memLp q i).eLpNorm_ne_top

theorem IsIntervalACOn.sub_const {ι : Type*} {a b : ℝ} {g g' : ℝ → ι → ℝ}
    (h : IsIntervalACOn a b g g') (c : ι → ℝ) : IsIntervalACOn a b (fun t i ↦ g t i - c i) g' :=
  fun i ↦ ⟨(h i).1.sub continuousOn_const, (h i).2.1, fun x hx y hy ↦ by
    simpa [sub_sub_sub_cancel_right] using (h i).2.2 x hx y hy⟩

/-- Constructor for `IsIntervalACOn` from continuity on `[a, b]` and `HasDerivAt` on `(a, b)`. -/
theorem isIntervalACOn_of_hasDerivAt {ι : Type*} {a b : ℝ} {g g' : ℝ → ι → ℝ}
    (hcont : ∀ i, ContinuousOn (g · i) (Icc a b))
    (hint : ∀ i, IntegrableOn (g' · i) (Ioo a b) volume)
    (hderiv : ∀ i, ∀ x ∈ Ioo a b, HasDerivAt (g · i) (g' x i) x) : IsIntervalACOn a b g g' := by
  refine fun i ↦ ⟨hcont i, hint i, fun x hx y hy ↦ ?_⟩
  have hsub : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      g v i - g u i = ∫ t in u..v, g' t i := fun {u v} hu hv huv ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      ((hcont i).mono (Icc_subset_Icc hu.1 hv.2)) (fun t ht ↦ hderiv i t
        (Ioo_subset_Ioo hu.1 hv.2 ht)) ((intervalIntegrable_iff_integrableOn_Ioo_of_le huv).mpr
        ((hint i).mono_set (Ioo_subset_Ioo hu.1 hv.2)))).symm
  rcases le_total x y with hxy | hyx <;>
    [exact hsub hx hy hxy; rw [intervalIntegral.integral_symm, ← hsub hy hx hyx, neg_sub]]

/-- Second-order `L²` constructor for `IsIntervalACOn` on `(g, g')` and `(g', g'')`. -/
theorem isIntervalACOn_of_twice {ι : Type*} {a b : ℝ} {g g' g'' : ℝ → ι → ℝ}
    (hg_cont : ∀ i, ContinuousOn (g · i) (Icc a b))
    (hg'_cont : ∀ i, ContinuousOn (g' · i) (Icc a b))
    (hg_deriv : ∀ i, ∀ x ∈ Ioo a b, HasDerivAt (g · i) (g' x i) x)
    (hg'_deriv : ∀ i, ∀ x ∈ Ioo a b, HasDerivAt (g' · i) (g'' x i) x)
    (hg''_l2 : ∀ i, MemLp (g'' · i) 2 (volume.restrict (Ioo a b))) :
    IsIntervalACOn a b g g' ∧ IsIntervalACOn a b g' g'' := by
  have _ : IsFiniteMeasure (ioo a b) := ⟨by simp [ioo, Real.volume_Ioo]⟩
  have hac' := isIntervalACOn_of_hasDerivAt hg'_cont (fun i ↦ (hg''_l2 i).integrable one_le_two)
    hg'_deriv
  exact ⟨isIntervalACOn_of_hasDerivAt hg_cont (fun i ↦ (hac'.memLp 1 i).integrable le_rfl) hg_deriv,
    hac'⟩

/-- Bridge from `TauCeti.W1p` continuous representative and weak gradient to `IsIntervalACOn`. -/
theorem isIntervalACOn_intervalRepresentativeL {ι : Type*} {a b : ℝ} (hab : a < b) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : ι → TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    IsIntervalACOn a b
      (fun t i ↦ TauCeti.W1p.intervalRepresentativeL hab (u i) (projIcc a b hab.le t))
      (fun t i ↦ TauCeti.W1p.gradient (u i) t) := by
  have _ : IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    ⟨by simp⟩
  refine fun i ↦ ⟨((TauCeti.W1p.intervalRepresentativeL hab (u i)).continuous.comp
    continuous_projIcc).continuousOn,
    (Lp.memLp (TauCeti.W1p.gradient (u i))).integrable Fact.out, fun x hx y hy ↦ ?_⟩
  simpa only [projIcc_of_mem hab.le hx, projIcc_of_mem hab.le hy] using
    (TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab (u i) ⟨x, hx⟩ ⟨y, hy⟩).symm

/-! ### 3. Leoni's Additive Interval Interpolation Inequality (Theorem 7.34) -/

private lemma abs_intervalIntegral_le_setIntegral_Ioo {c d x y : ℝ} (hx : x ∈ Icc c d)
    (hy : y ∈ Icc c d) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo c d) volume) :
    |∫ t in y..x, f t| ≤ ∫ t in Ioo c d, |f t| := by
  have hu : uIoc y x ⊆ Ioc c d := fun _ ht ↦
    ⟨lt_of_le_of_lt (le_min hy.1 hx.1) ht.1, le_trans ht.2 (max_le hy.2 hx.2)⟩
  refine (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm_uIoc).trans <|
    (setIntegral_mono_set ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hf.norm)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ht ↦ hu ht)).trans_eq
      (by rw [integral_Ioc_eq_integral_Ioo]; simp_rw [Real.norm_eq_abs])

private lemma one_sub_one_div_toReal_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) : 0 ≤ 1 - 1 / p.toReal := by
  rcases eq_or_ne p ⊤ with rfl | hpₜ; · simp
  linarith [one_div_le_one_div_of_le zero_lt_one (by simpa using ENNReal.toReal_mono hpₜ hp)]

private lemma setIntegral_abs_le_rpow_mul_toReal_eLpNorm {a b c d : ℝ} (hc : a ≤ c) (hd : d ≤ b)
    (hcd : c < d) {q : ℝ≥0∞} (hq : 1 ≤ q) {f : ℝ → ℝ} (hf_int : IntegrableOn f (Ioo a b) volume)
    (hf_fin : eLpNorm f q (ioo a b) ≠ ⊤) :
    ∫ t in Ioo c d, |f t| ≤ (d - c) ^ (1 - 1 / q.toReal) * (eLpNorm f q (ioo a b)).toReal := by
  have hsub := Ioo_subset_Ioo hc hd; have hf_sub := (hf_int.mono_set hsub).aestronglyMeasurable
  have h1 : eLpNorm f 1 (ioo c d) ≤
      eLpNorm f q (ioo a b) * ENNReal.ofReal (d - c) ^ (1 - 1 / q.toReal) :=
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hq zero_lt_one).trans <| by
      simp only [ioo, Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_one, div_one]
      exact mul_le_mul_of_nonneg_right
        (eLpNorm_mono_measure f (Measure.restrict_mono hsub le_rfl)) bot_le
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hf_fin
    (ENNReal.rpow_ne_top_of_nonneg (one_sub_one_div_toReal_nonneg hq) ENNReal.ofReal_ne_top)) h1
  have hint_eq : ∫ t in Ioo c d, |f t| = (eLpNorm f 1 (ioo c d)).toReal := by
    simpa only [Real.norm_eq_abs, ← eLpNorm_one_eq_lintegral_eNorm hf_sub] using
      integral_norm_eq_lintegral_eNorm hf_sub
  rwa [← hint_eq, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (sub_pos.mpr hcd).le, mul_comm] at hr

private lemma le_inv_mul_setIntegral_add {c d : ℝ} (K C : ℝ) (hcd : c < d) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo c d) volume) (hpt : ∀ y ∈ Ioo c d, K ≤ f y + C) :
    K ≤ (d - c)⁻¹ * (∫ y in Ioo c d, f y) + C := by
  have hfin : volume (Ioo c d) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hc : IntegrableOn (fun _ : ℝ ↦ C) (Ioo c d) volume := integrableOn_const hfin
  have havg : ∫ _ in Ioo c d, K ≤ ∫ y in Ioo c d, (f y + C) :=
    setIntegral_mono_on (integrableOn_const hfin) (hf.add hc) measurableSet_Ioo hpt
  have hpos : 0 < d - c := sub_pos.mpr hcd; rw [setIntegral_const, smul_eq_mul, integral_add hf hc,
    setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal hpos.le] at havg
  exact (by field_simp [hpos.ne'] : K = (d - c)⁻¹ * ((d - c) * K)).trans_le <|
    (mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr hpos.le)).trans_eq (by field_simp [hpos.ne'])

private lemma abs_le_toReal_eLpNorm_top_of_continuousOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    |f x| ≤ (eLpNorm f ⊤ (ioo a b)).toReal := by
  set M := (eLpNorm f ⊤ (ioo a b)).toReal; have hmem : MemLp f ⊤ (ioo a b) :=
    hf.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self ⊤
  have hae : (fun t ↦ min |f t| M) =ᵐ[volume.restrict (Icc a b)] fun t ↦ |f t| := by
    rw [← restrict_Ioo_eq_restrict_Icc]; have hsup := eNorm_ae_le_eLpNormEssSup f (ioo a b)
    rw [← eLpNorm_exponent_top hmem.aestronglyMeasurable] at hsup
    filter_upwards [hsup] with t ht using min_eq_left
      (by simpa [M, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
        ENNReal.toReal_mono hmem.eLpNorm_ne_top ht)
  exact min_eq_left_iff.mp
    (Measure.eqOn_Icc_of_ae_eq volume hab.ne hae (hf.abs.inf continuousOn_const) hf.abs hx)

private lemma vecLpNorm_top_le_of_forall_Icc {ι : Type*} [Fintype ι] {a b M : ℝ} (hM : 0 ≤ M)
    {g : ℝ → ι → ℝ} (hm : ∀ i, AEStronglyMeasurable (fun t ↦ g t i) (ioo a b))
    (hpt : ∀ i, ∀ x ∈ Icc a b, |g x i| ≤ M) : vecLpNorm ⊤ a b g ≤ M := by
  rw [vecLpNorm_def, vecFiberNorm_def, ite_eq_right ENNReal.top_ne_zero, PiLp.norm_eq_ciSup]
  refine Real.iSup_le (fun i ↦ ?_) hM; dsimp; rw [abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal hM)
  rw [eLpNorm_exponent_top (hm i)]; refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa [Real.norm_eq_abs] using hpt i x (Ioo_subset_Icc_self hx)

/-- Leoni's additive interval interpolation inequality at `r = ⊤` (Leoni, Theorem 7.34). -/
theorem leoni_interval_interp_infty {ι : Type*} [Fintype ι] {a b ℓ : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ b - a) {g g' : ℝ → ι → ℝ}
    (hac : IsIntervalACOn a b g g')
    (hp_fin : ∀ i, eLpNorm (g' · i) p (volume.restrict (Ioo a b)) ≠ ⊤) :
    vecLpNorm ⊤ a b g ≤
      ℓ ^ (-(1 / q.toReal)) * vecLpNorm q a b g + ℓ ^ (1 - 1 / p.toReal) * vecLpNorm p a b g' := by
  refine vecLpNorm_top_le_of_forall_Icc (add_nonneg (mul_nonneg (Real.rpow_nonneg hℓ_pos.le _)
    (vecLpNorm_nonneg _ _ _ _)) (mul_nonneg (Real.rpow_nonneg hℓ_pos.le _)
    (vecLpNorm_nonneg _ _ _ _))) (fun i ↦ (hac.memLp ⊤ i).aestronglyMeasurable) fun i x hx ↦ ?_
  set c := min x (b - ℓ); set d := c + ℓ; have hc_ge : a ≤ c := le_min hx.1 (by linarith)
  have hd_le : d ≤ b := by dsimp [d, c]; linarith [min_le_right x (b - ℓ)]
  have hcd : c < d := by dsimp [d]; linarith
  have hx_cd : x ∈ Icc c d := ⟨min_le_left _ _, by rcases le_total x (b - ℓ) with h | h <;>
    dsimp [d, c] <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> linarith [hx.2]⟩
  have hg_int : IntegrableOn (fun t ↦ g t i) (Ioo a b) volume := (hac.memLp 1 i).integrable le_rfl
  have havg : |g x i| ≤ ℓ⁻¹ * (∫ y in Ioo c d, |g y i|) + ∫ t in Ioo c d, |g' t i| := by
    simpa [show d - c = ℓ by dsimp [d]; ring] using le_inv_mul_setIntegral_add |g x i|
      (∫ t in Ioo c d, |g' t i|) hcd ((hg_int.mono_set (Ioo_subset_Ioo hc_ge hd_le)).abs) fun y hy ↦
        by
          have hftc := (hac i).2.2 y (Icc_subset_Icc hc_ge hd_le (Ioo_subset_Icc_self hy)) x hx
          have hi := abs_intervalIntegral_le_setIntegral_Ioo hx_cd (Ioo_subset_Icc_self hy)
            (((hac i).2.1).mono_set (Ioo_subset_Ioo hc_ge hd_le))
          rw [← hftc] at hi; linarith [abs_sub_abs_le_abs_sub (g x i) (g y i)]
  have hI1 := setIntegral_abs_le_rpow_mul_toReal_eLpNorm hc_ge hd_le hcd hq hg_int
    (hac.eLpNorm_ne_top q i)
  have hI2 := setIntegral_abs_le_rpow_mul_toReal_eLpNorm hc_ge hd_le hcd hp (hac i).2.1 (hp_fin i)
  rw [show d - c = ℓ by dsimp [d]; ring] at hI1 hI2
  have hexp_q : ℓ⁻¹ * ℓ ^ (1 - 1 / q.toReal) = ℓ ^ (-(1 / q.toReal)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hℓ_pos]; congr 1; ring
  have := toReal_eLpNorm_le_vecLpNorm hq a b g i; have := toReal_eLpNorm_le_vecLpNorm hp a b g' i
  exact havg.trans <| (add_le_add (mul_le_mul_of_nonneg_left hI1 (inv_nonneg.mpr hℓ_pos.le))
    hI2).trans <| by rw [← mul_assoc, hexp_q]; gcongr

/-- Leoni's additive interval interpolation inequality (Leoni, Theorem 7.34). -/
theorem leoni_interval_interp {ι : Type*} [Fintype ι] {a b ℓ : ℝ} {p q r : ℝ≥0∞} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hqr : q ≤ r) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ b - a) {g g' : ℝ → ι → ℝ}
    (hac : IsIntervalACOn a b g g')
    (hp_fin : ∀ i, eLpNorm (g' · i) p (volume.restrict (Ioo a b)) ≠ ⊤) :
    vecLpNorm r a b g ≤ ℓ ^ (1 / r.toReal - 1 / q.toReal) * vecLpNorm q a b g +
      ℓ ^ (1 - 1 / p.toReal + 1 / r.toReal) * vecLpNorm p a b g' := by
  rcases eq_or_ne r ⊤ with rfl | hrₜ
  · simpa using leoni_interval_interp_infty hp hq hℓ_pos hℓ_le hac hp_fin
  rcases eq_or_lt_of_le hqr with rfl | hqr_lt
  · simp only [sub_self, Real.rpow_zero, one_mul, le_add_iff_nonneg_right]
    exact mul_nonneg (Real.rpow_nonneg hℓ_pos.le _) (vecLpNorm_nonneg _ _ _ _)
  have hqₜ := (hqr_lt.trans_le le_top).ne; have hq_pos := ENNReal.toReal_pos
    (zero_lt_one.trans_le hq).ne' hqₜ
  have hr_pos := ENNReal.toReal_pos (zero_lt_one.trans_le (hq.trans hqr)).ne' hrₜ
  set θ := q.toReal / r.toReal; have hθ₀ : 0 ≤ θ := by positivity
  have hθ₁ : 0 ≤ 1 - θ :=
    sub_nonneg.mpr ((div_le_one hr_pos).mpr ((ENNReal.toReal_lt_toReal hqₜ hrₜ).mpr hqr_lt).le)
  set A := vecLpNorm q a b g; set D := vecLpNorm p a b g'
  set B := ℓ ^ (-(1 / q.toReal)) * A + ℓ ^ (1 - 1 / p.toReal) * D
  have hA_nn : 0 ≤ A := vecLpNorm_nonneg _ _ _ _; have hD_nn : 0 ≤ D := vecLpNorm_nonneg _ _ _ _
  have hB_nn : 0 ≤ B := add_nonneg (mul_nonneg (Real.rpow_nonneg hℓ_pos.le _) hA_nn)
    (mul_nonneg (Real.rpow_nonneg hℓ_pos.le _) hD_nn)
  set P₁ := ℓ ^ (1 / r.toReal - 1 / q.toReal) * A; set P₂ := ℓ ^ (1 / r.toReal) * B
  have hzero : (1 / r.toReal - 1 / q.toReal) * θ + 1 / r.toReal * (1 - θ) = 0 := by
    change (1 / r.toReal - 1 / q.toReal) * (q.toReal / r.toReal) +
      1 / r.toReal * (1 - q.toReal / r.toReal) = 0; field_simp [hq_pos.ne', hr_pos.ne']; ring
  have hexp : A ^ θ * B ^ (1 - θ) = P₁ ^ θ * P₂ ^ (1 - θ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hℓ_pos.le _) hA_nn, Real.mul_rpow
      (Real.rpow_nonneg hℓ_pos.le _) hB_nn, ← Real.rpow_mul hℓ_pos.le, ← Real.rpow_mul hℓ_pos.le,
      mul_mul_mul_comm, ← Real.rpow_add hℓ_pos, hzero, Real.rpow_zero, one_mul]
  have hP₂ : P₂ = P₁ + ℓ ^ (1 - 1 / p.toReal + 1 / r.toReal) * D := by
    dsimp [P₂, B, P₁]; rw [mul_add, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hℓ_pos,
      ← Real.rpow_add hℓ_pos]; ring_nf
  refine (vecLpNorm_le_rpow_mul_rpow_top hq hqr hrₜ (hac.eLpNorm_ne_top q)
    (hac.eLpNorm_ne_top ⊤)).trans <| (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (vecLpNorm_nonneg _ _ _ _) (leoni_interval_interp_infty hp hq hℓ_pos hℓ_le hac hp_fin) hθ₁)
    (by positivity)).trans <| (hexp.trans_le <| Real.geom_mean_le_arith_mean2_weighted hθ₀ hθ₁
    (by positivity) (by positivity) (by ring)).trans ?_
  have hterm_nn : 0 ≤ ℓ ^ (1 - 1 / p.toReal + 1 / r.toReal) * D := by positivity
  rw [hP₂]; linarith [mul_le_of_le_one_left hterm_nn (by linarith : 1 - θ ≤ 1)]

/-- Scalar specialization of Leoni's additive interval interpolation inequality (Theorem 7.34). -/
theorem leoni_scalar_interval_interp {a b ℓ : ℝ} {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hqr : q ≤ r) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ b - a) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf'_int : IntegrableOn f' (Ioo a b) volume)
    (hftc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f y - f x = ∫ t in x..y, f' t)
    (hp_fin : eLpNorm f' p (volume.restrict (Ioo a b)) ≠ ⊤) :
    (eLpNorm f r (volume.restrict (Ioo a b))).toReal ≤
      ℓ ^ (1 / r.toReal - 1 / q.toReal) * (eLpNorm f q (volume.restrict (Ioo a b))).toReal +
        ℓ ^ (1 - 1 / p.toReal + 1 / r.toReal) *
          (eLpNorm f' p (volume.restrict (Ioo a b))).toReal := by
  simpa only [vecLpNorm_unique] using leoni_interval_interp hp hq hqr hℓ_pos hℓ_le (ι := Unit)
    (fun _ ↦ ⟨hf_cont, hf'_int, hftc⟩) fun _ ↦ hp_fin

/-! ### 4. Multiplicative `L²`--`L^∞` Bounds and Unconditional `H¹ → L^∞` Estimate -/

private lemma vecLpNorm_eq_zero_of_vecLpNorm_eq_zero {ι : Type*} [Fintype ι] {a b : ℝ} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (r : ℝ≥0∞) {g g' : ℝ → ι → ℝ} (hac : IsIntervalACOn a b g g')
    (hzero : vecLpNorm q a b g = 0) : vecLpNorm r a b g = 0 := by
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hc : ∀ i, (eLpNorm (fun t ↦ g t i) r (ioo a b)).toReal = 0 := fun i ↦ by
    rcases eq_or_ne r 0 with rfl | _; · exact toReal_eLpNorm_zero_exp _
    have hqz := ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm
      ((toReal_eLpNorm_le_vecLpNorm hq a b g i).trans_eq hzero)
      ENNReal.toReal_nonneg)).resolve_right (hac.eLpNorm_ne_top q i)
    rw [(eLpNorm_congr_ae ((eLpNorm_eq_zero_iff hq₀).mp hqz)).trans eLpNorm_zero,
      ENNReal.toReal_zero]
  rw [vecLpNorm_def, show (fun i ↦ (eLpNorm (fun t ↦ g t i) r _).toReal) = (0 : ℝ) • 0 by
    ext i; simp [hc i], vecFiberNorm_const_smul, abs_zero, zero_mul]

/-- Optimal-`ℓ` multiplicative `L^∞` bound at `p = q = 2` under `‖g‖_{L²} ≤ (b - a) ‖g'‖_{L²}`. -/
theorem leoni_interval_interp_infty_l2 {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a < b)
    {g g' : ℝ → ι → ℝ} (hac : IsIntervalACOn a b g g')
    (hp_fin : ∀ i, eLpNorm (g' · i) 2 (volume.restrict (Ioo a b)) ≠ ⊤)
    (hsmall : vecLpNorm 2 a b g ≤ (b - a) * vecLpNorm 2 a b g') :
    vecLpNorm ⊤ a b g ≤ 2 * Real.sqrt (vecLpNorm 2 a b g * vecLpNorm 2 a b g') := by
  set A := vecLpNorm 2 a b g; set D := vecLpNorm 2 a b g'
  rcases eq_or_lt_of_le (vecLpNorm_nonneg 2 a b g) with hA₀ | hA_pos
  · rw [vecLpNorm_eq_zero_of_vecLpNorm_eq_zero one_le_two ⊤ hac hA₀.symm]; positivity
  have hD_pos : 0 < D := by
    by_contra h; push Not at h; linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hab).le h]
  have hℓ_pos : 0 < A / D := div_pos hA_pos hD_pos
  refine (leoni_interval_interp_infty one_le_two one_le_two hℓ_pos
    ((div_le_iff₀ hD_pos).mpr (by linarith)) hac hp_fin).trans_eq ?_
  rw [show -(1 / (2 : ℝ≥0∞).toReal) = -(1 / 2 : ℝ) by norm_num, show 1 - 1 / (2 : ℝ≥0∞).toReal =
    (1 / 2 : ℝ) by norm_num, Real.rpow_neg hℓ_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_div hA_pos.le,
    Real.sqrt_mul hA_pos.le]
  have hsA := Real.sqrt_pos.mpr hA_pos; have hsD := Real.sqrt_pos.mpr hD_pos
  field_simp [hsA.ne', hsD.ne']; nlinarith [Real.mul_self_sqrt hA_pos.le,
    Real.mul_self_sqrt hD_pos.le]

/-- Scalar specialization of `MeasureTheory.leoni_interval_interp_infty_l2`. -/
theorem leoni_scalar_interp_infty_l2 {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf'_int : IntegrableOn f' (Ioo a b) volume)
    (hftc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f y - f x = ∫ t in x..y, f' t)
    (hp_fin : eLpNorm f' 2 (volume.restrict (Ioo a b)) ≠ ⊤)
    (hsmall : (eLpNorm f 2 (volume.restrict (Ioo a b))).toReal ≤
      (b - a) * (eLpNorm f' 2 (volume.restrict (Ioo a b))).toReal) :
    (eLpNorm f ⊤ (volume.restrict (Ioo a b))).toReal ≤ 2 * Real.sqrt
      ((eLpNorm f 2 (volume.restrict (Ioo a b))).toReal *
        (eLpNorm f' 2 (volume.restrict (Ioo a b))).toReal) := by
  simpa only [vecLpNorm_unique] using leoni_interval_interp_infty_l2 hab (ι := Unit)
    (fun _ ↦ ⟨hf_cont, hf'_int, hftc⟩) (fun _ ↦ hp_fin) (by simpa [vecLpNorm_unique] using hsmall)

/-- Unconditional pointwise `H¹(a, b) → L^∞(a, b)` squared bound on `[a, b]`. -/
theorem leoni_scalar_sq_le_avg_add_two_sqrt {a b : ℝ} (hab : a < b) {h h' : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Icc a b)) (hh'_l2 : MemLp h' 2 (volume.restrict (Ioo a b)))
    (hftc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, h y - h x = ∫ t in x..y, h' t) {x : ℝ}
    (hx : x ∈ Icc a b) : (h x) ^ 2 ≤ (b - a)⁻¹ * (∫ t in Ioo a b, (h t) ^ 2) +
      2 * Real.sqrt (∫ t in Ioo a b, (h t) ^ 2) * Real.sqrt (∫ t in Ioo a b, (h' t) ^ 2) := by
  have _ : IsFiniteMeasure (ioo a b) := ⟨by simp [ioo, Real.volume_Ioo]⟩
  have hh_l2 : MemLp h 2 (ioo a b) := hh_cont.memLp_restrict_of_subset_isCompact isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self 2
  have hint_ii := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
    (hh'_l2.integrable one_le_two)
  have hac_ab : AbsolutelyContinuousOnInterval h a b :=
    (((LipschitzWith.const (h a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hint_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr fun t ht ↦ by
        simp only [Pi.add_apply]; rw [← hftc a (left_mem_Icc.mpr hab.le) t
          (uIcc_of_le hab.le ▸ ht), add_sub_cancel]
  have hae_deriv : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt h (h' t) t := by
    filter_upwards [hint_ii.ae_hasDerivAt_integral, volume.ae_ne b] with t ht htb hmem
    have htIoc : t ∈ Ioc a b := uIoc_of_le hab.le ▸ hmem
    refine ((ht (uIoc_subset_uIcc hmem) a left_mem_uIcc).const_add (h a)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds htIoc.1 (lt_of_le_of_ne htIoc.2 htb)] with s hs
    rw [← hftc a (left_mem_Icc.mpr hab.le) s (Ioo_subset_Icc_self hs), add_sub_cancel]
  set Ih := ∫ t in Ioo a b, (h t) ^ 2; set Ih' := ∫ t in Ioo a b, (h' t) ^ 2
  have hcs : ∫ t in Ioo a b, |h t * h' t| ≤ Real.sqrt Ih * Real.sqrt Ih' := by
    have hle := integral_mul_norm_le_Lp_mul_Lq (μ := ioo a b) Real.HolderConjugate.two_two
      (by simpa using hh_l2) (by simpa using hh'_l2)
    simpa [ioo, Ih, Ih', Real.norm_eq_abs, abs_mul, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using
      hle
  refine le_inv_mul_setIntegral_add ((h x) ^ 2) (2 * Real.sqrt Ih * Real.sqrt Ih') hab
    ((hh_cont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self) fun y hy ↦ ?_
  have hsub := uIcc_subset_uIcc (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hy)
    (uIcc_of_le hab.le ▸ hx)
  have hsub' := uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub
  have hae_yx : ∀ᵐ t, t ∈ uIoc y x → HasDerivAt h (h' t) t := by
    filter_upwards [hae_deriv] with t ht m using ht (hsub' m)
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (hac_ab.mono hsub) (hac_ab.mono hsub) hae_yx hae_yx
  have hcomm : ∫ t in y..x, h' t * h t = ∫ t in y..x, h t * h' t :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hdiff : (h x) ^ 2 - (h y) ^ 2 = 2 * ∫ t in y..x, h t * h' t := by
    rw [hcomm] at hibp; ring_nf at hibp ⊢; linarith
  have hprod_int : IntegrableOn (fun t ↦ h t * h' t) (Ioo a b) volume :=
    memLp_one_iff_integrable.mp (hh_l2.mul hh'_l2)
  linarith [le_abs_self (∫ t in y..x, h t * h' t),
    (abs_intervalIntegral_le_setIntegral_Ioo hx (Ioo_subset_Icc_self hy) hprod_int).trans hcs]

/-! ### 5. Leoni's Multiplicative Inequality Subtracting a Fiber-Norm Minimizer (Corollary 7.36) -/

/-- Interpolation exponent `α(p, q, r)` in Leoni's Corollary 7.36, `0` at `p = 1, q = r = ⊤`. -/
def leoniAlpha (p q r : ℝ≥0∞) : ℝ := if r = q ∧ 1 - 1 / p.toReal + 1 / r.toReal = 0 then 0
  else (1 - 1 / p.toReal + 1 / r.toReal) / (1 - 1 / p.toReal + 1 / q.toReal)

theorem leoniAlpha_def (p q r : ℝ≥0∞) : leoniAlpha p q r =
    if r = q ∧ 1 - 1 / p.toReal + 1 / r.toReal = 0 then 0
    else (1 - 1 / p.toReal + 1 / r.toReal) / (1 - 1 / p.toReal + 1 / q.toReal) := by rfl

theorem leoniAlpha_nonneg {p q r : ℝ≥0∞} (hp : 1 ≤ p) : 0 ≤ leoniAlpha p q r := by
  rw [leoniAlpha_def]; split_ifs; · exact le_rfl
  have := one_sub_one_div_toReal_nonneg hp; exact div_nonneg (by positivity) (by positivity)

theorem leoniAlpha_le_one {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hqr : q ≤ r) :
    leoniAlpha p q r ≤ 1 := by
  rw [leoniAlpha_def]; split_ifs; · exact zero_le_one
  have := one_sub_one_div_toReal_nonneg hp
  have hrq : 1 / r.toReal ≤ 1 / q.toReal := by
    rcases eq_or_ne r ⊤ with rfl | hrₜ; · simp
    exact one_div_le_one_div_of_le (ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne'
      (hqr.trans_lt (lt_top_iff_ne_top.mpr hrₜ)).ne) (ENNReal.toReal_mono hrₜ hqr)
  rcases eq_or_lt_of_le (by positivity : 0 ≤ 1 - 1 / p.toReal + 1 / q.toReal) with h₀ | hd
  · rw [← h₀, div_zero]; exact zero_le_one
  · exact (div_le_one hd).mpr (by linarith)

private lemma leoniAlpha_eq_div {p q r : ℝ≥0∞} (hden : 1 - 1 / p.toReal + 1 / q.toReal ≠ 0) :
    leoniAlpha p q r = (1 - 1 / p.toReal + 1 / r.toReal) / (1 - 1 / p.toReal + 1 / q.toReal) := by
  rw [leoniAlpha_def]; split_ifs with hc <;> [exact absurd (hc.1 ▸ hc.2) hden; rfl]

private lemma vecLpNorm_const_le_of_forall_Icc {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a < b)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {g g' : ℝ → ι → ℝ} (hac : IsIntervalACOn a b g g') {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc a b) (hmin : ∀ x ∈ Icc a b, vecFiberNorm q (g x₀) ≤ vecFiberNorm q (g x)) :
    vecLpNorm q a b (fun _ ↦ g x₀) ≤ vecLpNorm q a b g := by
  rcases eq_or_ne q ⊤ with rfl | hqₜ
  · refine vecLpNorm_top_le_of_forall_Icc (vecLpNorm_nonneg _ _ _ _)
      (fun _ ↦ aestronglyMeasurable_const) fun i _ _ ↦
        (abs_le_toReal_eLpNorm_top_of_continuousOn hab (hac i).1 hx₀).trans
          (toReal_eLpNorm_le_vecLpNorm le_top a b g i)
  have _ : IsFiniteMeasure (ioo a b) := ⟨by simp [ioo, Real.volume_Ioo]⟩
  have hq₀ := (zero_lt_one.trans_le hq).ne'; have hq_pos := ENNReal.toReal_pos hq₀ hqₜ
  have hint : ∀ i ∈ Finset.univ, Integrable (fun t ↦ |g t i| ^ q.toReal) (ioo a b) := fun i _ ↦ by
    simpa [Real.norm_eq_abs] using (hac.memLp q i).integrable_norm_rpow hq₀ hqₜ
  have hpow : vecLpNorm q a b (fun _ ↦ g x₀) ^ q.toReal ≤ vecLpNorm q a b g ^ q.toReal := by
    rw [vecLpNorm_rpow_eq_sum_integral (g := fun _ ↦ g x₀) hq₀ hqₜ
      (fun _ ↦ aestronglyMeasurable_const), vecLpNorm_rpow_eq_sum_integral hq₀ hqₜ
      (fun i ↦ (hac.memLp q i).aestronglyMeasurable), ← integral_finsetSum _ fun _ _ ↦
        (memLp_const _).integrable le_rfl, ← integral_finsetSum _ hint]
    exact setIntegral_mono_on (integrable_finsetSum _ fun _ _ ↦ (memLp_const _).integrable le_rfl)
      (integrable_finsetSum _ hint) measurableSet_Ioo fun x hx ↦ by
        rw [← vecFiberNorm_rpow_eq_sum hq₀ hqₜ, ← vecFiberNorm_rpow_eq_sum hq₀ hqₜ]
        exact Real.rpow_le_rpow (vecFiberNorm_nonneg q (g x₀)) (hmin x (Ioo_subset_Icc_self hx))
          hq_pos.le
  simpa only [← Real.rpow_mul (vecLpNorm_nonneg _ _ _ _), mul_one_div_cancel hq_pos.ne',
    Real.rpow_one] using Real.rpow_le_rpow (Real.rpow_nonneg (vecLpNorm_nonneg _ _ _ _) _) hpow
      (by positivity : 0 ≤ 1 / q.toReal)

private lemma leoni_sub_min_poincare {ι : Type*} [Fintype ι] {a b x₀ : ℝ} (hab : a < b)
    (hx₀ : x₀ ∈ Icc a b) {p : ℝ≥0∞} (hp : 1 ≤ p) {g g' : ℝ → ι → ℝ} (hac : IsIntervalACOn a b g g')
    (hp_fin : ∀ i, eLpNorm (fun t ↦ g' t i) p (ioo a b) ≠ ⊤) : vecLpNorm ⊤ a b
      (fun t i ↦ g t i - g x₀ i) ≤ (b - a) ^ (1 - 1 / p.toReal) * vecLpNorm p a b g' := by
  have hac_h := hac.sub_const (g x₀)
  refine vecLpNorm_top_le_of_forall_Icc (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hab).le _)
    (vecLpNorm_nonneg _ _ _ _)) (fun i ↦ (hac_h.memLp ⊤ i).aestronglyMeasurable) fun i x hx ↦ ?_
  have hftc := (hac_h i).2.2 x₀ hx₀ x hx; dsimp only at hftc; rw [sub_self, sub_zero] at hftc
  exact (hftc ▸ abs_intervalIntegral_le_setIntegral_Ioo hx hx₀ (hac_h i).2.1).trans <|
    (setIntegral_abs_le_rpow_mul_toReal_eLpNorm le_rfl le_rfl hab hp (hac_h i).2.1 (hp_fin i)).trans
      (mul_le_mul_of_nonneg_left (toReal_eLpNorm_le_vecLpNorm hp a b g' i) (by positivity))

private lemma leoni_sub_min_top {ι : Type*} [Fintype ι] {a b x₀ : ℝ} (hab : a < b) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hqₜ : q ≠ ⊤) {g g' : ℝ → ι → ℝ} (hac : IsIntervalACOn a b g g')
    (hp_fin : ∀ i, eLpNorm (g' · i) p (ioo a b) ≠ ⊤) (hx₀ : x₀ ∈ Icc a b)
    (hhq : vecLpNorm q a b (fun t i ↦ g t i - g x₀ i) ≤ 2 * vecLpNorm q a b g)
    (hA_pos : 0 < vecLpNorm q a b g) (hD_pos : 0 < vecLpNorm p a b g') :
    vecLpNorm ⊤ a b (fun t i ↦ g t i - g x₀ i) ≤
      4 * vecLpNorm q a b g ^ leoniAlpha p q ⊤ * vecLpNorm p a b g' ^ (1 - leoniAlpha p q ⊤) := by
  set h : ℝ → ι → ℝ := fun t i ↦ g t i - g x₀ i; set A := vecLpNorm q a b g
  set D := vecLpNorm p a b g'; set β := 1 - 1 / p.toReal; set γ := 1 / q.toReal
  have hβ_nn : 0 ≤ β := one_sub_one_div_toReal_nonneg hp
  have hbg_pos : 0 < β + γ := add_pos_of_nonneg_of_pos hβ_nn
    (one_div_pos.mpr (ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqₜ))
  have hαt : leoniAlpha p q ⊤ = β / (β + γ) := by
    simpa [β, γ] using leoniAlpha_eq_div (r := ⊤) hbg_pos.ne'
  have hpoinc : vecLpNorm ⊤ a b h ≤ (b - a) ^ β * D := leoni_sub_min_poincare hab hx₀ hp hac hp_fin
  rcases eq_or_lt_of_le hβ_nn with hβ₀ | hβ_pos
  · rw [hαt, ← hβ₀, zero_div, Real.rpow_zero, mul_one, sub_zero, Real.rpow_one]
    rw [← hβ₀, Real.rpow_zero, one_mul] at hpoinc; linarith
  set ℓ₀ := (A / D) ^ (1 / (β + γ)); have hℓ₀_pos : 0 < ℓ₀ :=
    Real.rpow_pos_of_pos (div_pos hA_pos hD_pos) _
  have hrpow_id : ∀ s : ℝ, ℓ₀ ^ s = A ^ (s / (β + γ)) * D ^ (-(s / (β + γ))) := fun s ↦ by
    dsimp [ℓ₀]; rw [← Real.rpow_mul (div_pos hA_pos hD_pos).le, one_div_mul_eq_div, div_eq_mul_inv,
      Real.mul_rpow hA_pos.le (inv_pos.mpr hD_pos).le, Real.inv_rpow hD_pos.le,
      ← Real.rpow_neg hD_pos.le]
  have ht1 : ℓ₀ ^ (-γ) * A = A ^ leoniAlpha p q ⊤ * D ^ (1 - leoniAlpha p q ⊤) := by
    rw [hrpow_id (-γ), mul_right_comm, ← Real.rpow_add_one hA_pos.ne', hαt]
    congr 2 <;> (field_simp [hbg_pos.ne']; ring)
  have ht2 : ℓ₀ ^ β * D = A ^ leoniAlpha p q ⊤ * D ^ (1 - leoniAlpha p q ⊤) := by
    rw [hrpow_id β, mul_assoc, ← Real.rpow_add_one hD_pos.ne', hαt]
    congr 2; field_simp [hbg_pos.ne']; ring
  have : 0 ≤ A ^ leoniAlpha p q ⊤ * D ^ (1 - leoniAlpha p q ⊤) := by positivity
  rcases le_or_gt ℓ₀ (b - a) with hℓ₀_le | hℓ₀_gt
  · linarith [leoni_interval_interp_infty hp hq hℓ₀_pos hℓ₀_le (hac.sub_const (g x₀)) hp_fin, ht1,
      ht2, show ℓ₀ ^ (-γ) * vecLpNorm q a b h ≤ 2 * (ℓ₀ ^ (-γ) * A) by
        nlinarith [Real.rpow_pos_of_pos hℓ₀_pos (-γ)]]
  · linarith [hpoinc, ht2, mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (sub_pos.mpr hab).le hℓ₀_gt.le hβ_pos.le) hD_pos.le]

/-- Leoni's multiplicative Gagliardo--Nirenberg inequality subtracting a minimizer `g x₀`. -/
theorem leoni_interval_interp_sub_min {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a < b)
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hqr : q ≤ r) {g g' : ℝ → ι → ℝ}
    (hac : IsIntervalACOn a b g g')
    (hp_fin : ∀ i, eLpNorm (g' · i) p (volume.restrict (Ioo a b)) ≠ ⊤) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b)
    (hmin : ∀ x ∈ Icc a b, vecFiberNorm q (g x₀) ≤ vecFiberNorm q (g x)) :
    vecLpNorm r a b (fun t i ↦ g t i - g x₀ i) ≤
      8 * vecLpNorm q a b g ^ leoniAlpha p q r * vecLpNorm p a b g' ^ (1 - leoniAlpha p q r) := by
  have _ : IsFiniteMeasure (ioo a b) := ⟨by simp [ioo, Real.volume_Ioo]⟩
  set h : ℝ → ι → ℝ := fun t i ↦ g t i - g x₀ i; have hac_h := hac.sub_const (g x₀)
  set A := vecLpNorm q a b g; set D := vecLpNorm p a b g'; set β := 1 - 1 / p.toReal
  have hA_nn : 0 ≤ A := vecLpNorm_nonneg _ _ _ _; have hD_nn : 0 ≤ D := vecLpNorm_nonneg _ _ _ _
  have hβ_nn : 0 ≤ β := one_sub_one_div_toReal_nonneg hp
  have hRHS_nn : 0 ≤ 8 * A ^ leoniAlpha p q r * D ^ (1 - leoniAlpha p q r) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hA_nn _)) (Real.rpow_nonneg hD_nn _)
  have hhq : vecLpNorm q a b h ≤ 2 * A := by
    have hs := vecLpNorm_sub_le hq (hac.eLpNorm_ne_top q) (g₂ := fun _ ↦ g x₀)
      (fun i ↦ (memLp_const (g x₀ i)).eLpNorm_ne_top)
    change vecLpNorm q a b h ≤ _ at hs
    linarith [vecLpNorm_const_le_of_forall_Icc hab hq hac hx₀ hmin]
  have hpoinc : vecLpNorm ⊤ a b h ≤ (b - a) ^ β * D := leoni_sub_min_poincare hab hx₀ hp hac hp_fin
  rcases eq_or_lt_of_le hA_nn with hA₀ | hA_pos
  · rw [vecLpNorm_eq_zero_of_vecLpNorm_eq_zero hq r hac_h
      (le_antisymm (by linarith) (vecLpNorm_nonneg q a b h))]; exact hRHS_nn
  rcases eq_or_lt_of_le hD_nn with hD₀ | hD_pos
  · rw [← hD₀, mul_zero] at hpoinc; rw [vecLpNorm_eq_zero_of_vecLpNorm_eq_zero le_top r hac_h
      (le_antisymm hpoinc (vecLpNorm_nonneg ⊤ a b h))]; exact hRHS_nn
  rcases eq_or_ne q ⊤ with rfl | hqₜ
  · obtain rfl : r = ⊤ := top_le_iff.mp hqr
    rcases eq_or_lt_of_le hβ_nn with hβ₀ | hβ_pos
    · have hα₀ : leoniAlpha p ⊤ ⊤ = 0 := by
        rw [leoniAlpha_def]; split_ifs with hc <;>
          [rfl; exact absurd ⟨rfl, by simpa [β] using hβ₀.symm⟩ hc]
      rw [hα₀, Real.rpow_zero, mul_one, sub_zero, Real.rpow_one]
      rw [← hβ₀, Real.rpow_zero, one_mul] at hpoinc; linarith
    · rw [leoniAlpha_eq_div (by simpa [β] using hβ_pos.ne'),
        div_self (by simpa [β] using hβ_pos.ne'), Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
      linarith
  have htop_bound := leoni_sub_min_top hab hp hq hqₜ hac hp_fin hx₀ hhq hA_pos hD_pos
  rcases eq_or_ne r ⊤ with rfl | hrₜ
  · linarith [show 0 ≤ A ^ leoniAlpha p q ⊤ * D ^ (1 - leoniAlpha p q ⊤) by positivity]
  have hq_pos := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqₜ; set γ := 1 / q.toReal
  have hγ_pos : 0 < γ := one_div_pos.mpr hq_pos; have hbg_pos : 0 < β + γ :=
    add_pos_of_nonneg_of_pos hβ_nn hγ_pos
  rcases eq_or_lt_of_le hqr with rfl | hqr_lt
  · rw [leoniAlpha_eq_div hbg_pos.ne', div_self hbg_pos.ne', Real.rpow_one, sub_self,
      Real.rpow_zero, mul_one]; linarith
  have hr_pos := ENNReal.toReal_pos (zero_lt_one.trans_le (hq.trans hqr)).ne' hrₜ
  set θ := q.toReal / r.toReal; have hθ_pos : 0 < θ := div_pos hq_pos hr_pos
  have h1θ_pos : 0 < 1 - θ :=
    sub_pos.mpr ((div_lt_one hr_pos).mpr ((ENNReal.toReal_lt_toReal hqₜ hrₜ).mpr hqr_lt))
  have hα_rel : θ + leoniAlpha p q ⊤ * (1 - θ) = leoniAlpha p q r := by
    set δ := 1 / r.toReal; have hθ_eq : θ = δ / γ := by
      dsimp [θ, γ, δ]; field_simp [hq_pos.ne', hr_pos.ne']
    have hαt : leoniAlpha p q ⊤ = β / (β + γ) := by
      simpa [β, γ] using leoniAlpha_eq_div (r := ⊤) hbg_pos.ne'
    have hαr : leoniAlpha p q r = (β + δ) / (β + γ) := leoniAlpha_eq_div hbg_pos.ne'
    rw [hθ_eq, hαt, hαr]; field_simp [hγ_pos.ne', hbg_pos.ne']; ring
  have hconst_le : (2 : ℝ) ^ θ * (4 : ℝ) ^ (1 - θ) ≤ 8 :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) (by norm_num) hθ_pos.le)
      (by positivity)).trans <| (Real.rpow_add (by norm_num) θ (1 - θ)).symm.trans_le (by norm_num)
  refine (vecLpNorm_le_rpow_mul_rpow_top hq hqr hrₜ (hac_h.eLpNorm_ne_top q)
    (hac_h.eLpNorm_ne_top ⊤)).trans <| (mul_le_mul (Real.rpow_le_rpow (vecLpNorm_nonneg _ _ _ _)
      hhq hθ_pos.le) (Real.rpow_le_rpow (vecLpNorm_nonneg _ _ _ _) htop_bound h1θ_pos.le)
      (Real.rpow_nonneg (vecLpNorm_nonneg _ _ _ _) _) (by positivity)).trans ?_
  rw [Real.mul_rpow zero_le_two hA_pos.le, Real.mul_rpow (by positivity) (Real.rpow_nonneg
    hD_pos.le _), Real.mul_rpow (by norm_num) (Real.rpow_nonneg hA_pos.le _),
    ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hD_pos.le,
    show (1 - leoniAlpha p q ⊤) * (1 - θ) = 1 - leoniAlpha p q r by rw [← hα_rel]; ring,
    show (2 : ℝ) ^ θ * A ^ θ * ((4 : ℝ) ^ (1 - θ) * A ^ (leoniAlpha p q ⊤ * (1 - θ)) *
        D ^ (1 - leoniAlpha p q r)) = ((2 : ℝ) ^ θ * (4 : ℝ) ^ (1 - θ)) *
        ((A ^ θ * A ^ (leoniAlpha p q ⊤ * (1 - θ))) * D ^ (1 - leoniAlpha p q r)) by ring,
    ← Real.rpow_add hA_pos, hα_rel]
  linarith [mul_le_mul_of_nonneg_right hconst_le
    (by positivity : 0 ≤ A ^ leoniAlpha p q r * D ^ (1 - leoniAlpha p q r))]

/-- Scalar specialization of Leoni's Corollary 7.36 subtracting `f x₀` at a minimizer of `|f|`. -/
theorem leoni_scalar_interp_sub_min {a b : ℝ} (hab : a < b) {p q r : ℝ≥0∞} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hqr : q ≤ r) {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc a b))
    (hf'_int : IntegrableOn f' (Ioo a b) volume)
    (hftc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f y - f x = ∫ t in x..y, f' t)
    (hp_fin : eLpNorm f' p (volume.restrict (Ioo a b)) ≠ ⊤) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b)
    (hmin : ∀ x ∈ Icc a b, |f x₀| ≤ |f x|) :
    (eLpNorm (fun t ↦ f t - f x₀) r (volume.restrict (Ioo a b))).toReal ≤
      8 * (eLpNorm f q (volume.restrict (Ioo a b))).toReal ^ leoniAlpha p q r *
        (eLpNorm f' p (volume.restrict (Ioo a b))).toReal ^ (1 - leoniAlpha p q r) := by
  simpa only [vecLpNorm_unique] using leoni_interval_interp_sub_min hab hp hq hqr (ι := Unit)
    (fun _ ↦ ⟨hf_cont, hf'_int, hftc⟩) (fun _ ↦ hp_fin) hx₀ fun x hx ↦ by
      simpa [vecFiberNorm_unique (zero_lt_one.trans_le hq).ne'] using hmin x hx

/-! ### 6. Intended-Domain Evaluation and Sharpness Witnesses on `(0, 1)` -/

private lemma toReal_eLpNorm_id_one_Ioo : (eLpNorm (fun t : ℝ ↦ t) 1 (ioo 0 1)).toReal = 1 / 2 := by
  have h := vecLpNorm_rpow_eq_sum_integral (ι := Unit) (p := 1) one_ne_zero ENNReal.one_ne_top
    (a := 0) (b := 1) (g := fun t _ ↦ t) (fun _ ↦ measurable_id.aestronglyMeasurable)
  simp only [vecLpNorm_unique, ENNReal.toReal_one, Real.rpow_one, Finset.univ_unique,
    Finset.sum_singleton] at h
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t * t / 2) x x := fun x _ ↦ by
    simpa [show (1 * x + x * 1) / 2 = x by ring] using
      ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2
  rw [ioo, h, show ∫ t in Ioo (0 : ℝ) 1, |t| = ∫ t in (0 : ℝ)..1, t by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ abs_of_pos ht.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
  norm_num

private lemma toReal_eLpNorm_id_top_Ioo : (eLpNorm (fun t : ℝ ↦ t) ⊤ (ioo 0 1)).toReal = 1 :=
  le_antisymm (by
    simpa only [ioo, vecLpNorm_unique] using vecLpNorm_top_le_of_forall_Icc (ι := Unit) zero_le_one
      (g := fun t _ ↦ t) (fun _ ↦ measurable_id.aestronglyMeasurable)
      fun _ _ hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2) <|
    (by norm_num : (1 : ℝ) ≤ |(1 : ℝ)|).trans <|
      abs_le_toReal_eLpNorm_top_of_continuousOn zero_lt_one continuousOn_id
        (right_mem_Icc.mpr zero_le_one)

/-- Intended-domain witness on `(0, 1)`: `f(t) = t` instantiates `leoni_scalar_interval_interp`. -/
theorem leoni_scalar_interp_unit_id :
    IsIntervalACOn 0 1 (fun t (_ : Unit) ↦ t) (fun _ _ ↦ 1) ∧
      (eLpNorm (fun t : ℝ ↦ t) 1 (volume.restrict (Ioo 0 1))).toReal = 1 / 2 ∧
      (eLpNorm (fun t : ℝ ↦ t) ⊤ (volume.restrict (Ioo 0 1))).toReal = 1 ∧
      (eLpNorm (fun t : ℝ ↦ t) ⊤ (volume.restrict (Ioo 0 1))).toReal ≤
        (1 : ℝ) ^ (-(1 : ℝ)) * (eLpNorm (fun t : ℝ ↦ t) 1 (volume.restrict (Ioo 0 1))).toReal +
          (1 : ℝ) ^ (0 : ℝ) *
            (eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) 1 (volume.restrict (Ioo 0 1))).toReal := by
  have _ : IsFiniteMeasure (ioo 0 1) := ⟨by simp [ioo, Real.volume_Ioo]⟩
  have hac : IsIntervalACOn 0 1 (fun t (_ : Unit) ↦ t) (fun _ _ ↦ 1) :=
    isIntervalACOn_of_hasDerivAt (fun _ ↦ continuousOn_id)
      (fun _ ↦ (memLp_const (1 : ℝ)).integrable le_rfl) (fun _ x _ ↦ hasDerivAt_id x)
  refine ⟨hac, toReal_eLpNorm_id_one_Ioo, toReal_eLpNorm_id_top_Ioo, ?_⟩
  simpa using leoni_scalar_interval_interp le_rfl le_rfl le_top zero_lt_one (by norm_num)
    (f := fun t ↦ t) (f' := fun _ ↦ 1) continuousOn_id (hac ()).2.1 (hac ()).2.2
    (memLp_const (1 : ℝ)).eLpNorm_ne_top

/-- Sharpness of the derivative term on `(0, 1)` at scale `ℓ = 1` via `f(t) = t`. -/
theorem not_leoni_scalar_interp_without_deriv :
    ¬ ((eLpNorm (fun t : ℝ ↦ t) ⊤ (volume.restrict (Ioo 0 1))).toReal ≤
      (1 : ℝ) ^ (-(1 : ℝ)) * (eLpNorm (fun t : ℝ ↦ t) 1 (volume.restrict (Ioo 0 1))).toReal) := by
  change ¬ ((eLpNorm (fun t : ℝ ↦ t) ⊤ (ioo 0 1)).toReal ≤
    (1 : ℝ) ^ (-(1 : ℝ)) * (eLpNorm (fun t : ℝ ↦ t) 1 (ioo 0 1)).toReal)
  rw [toReal_eLpNorm_id_top_Ioo, toReal_eLpNorm_id_one_Ioo]; norm_num

/-- Sharpness of `ℓ ≤ b - a`: for `ℓ > 1`, `f ≡ 1` on `(0, 1)` violates Leoni's bound. -/
theorem not_leoni_scalar_interp_of_gt_length {ℓ : ℝ} (hℓ : 1 < ℓ) :
    ¬ ((eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) ⊤ (volume.restrict (Ioo 0 1))).toReal ≤
      ℓ ^ (-(1 : ℝ)) * (eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) 1 (volume.restrict (Ioo 0 1))).toReal +
        ℓ ^ (0 : ℝ) * (eLpNorm (fun _ : ℝ ↦ (0 : ℝ)) 1 (volume.restrict (Ioo 0 1))).toReal) := by
  have hμ : volume.restrict (Ioo (0 : ℝ) 1) ≠ 0 := fun h₀ ↦ by
    have := congrArg (· univ) h₀; simp [Real.volume_Ioo] at this
  rw [eLpNorm_const (1 : ℝ) ENNReal.top_ne_zero hμ, eLpNorm_const (1 : ℝ) one_ne_zero hμ,
    show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, eLpNorm_zero, Measure.restrict_apply_univ,
    Real.volume_Ioo]
  simp only [eNorm_one, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_top, div_zero,
    ENNReal.rpow_zero, ENNReal.toReal_one, div_one, ENNReal.one_rpow, ENNReal.toReal_zero,
    mul_zero, add_zero, mul_one, Real.rpow_neg_one, not_le]; exact inv_lt_one_of_one_lt₀ hℓ

end MeasureTheory
