module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.HarmonicScaling
public import PaperLib.Analysis.UpperHalfSpaceCarleson.PoissonSemigroup

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# `Q_β` Spaces: Basic Properties and Poisson-Kernel Exterior Estimates

This module establishes the elementary structural properties of the `Q_β` spaces
( (ii)–(iii)) together with reusable Poisson-kernel tail and
annular estimates used for the Gagliardo–Poisson Carleson equivalence in `QSpaceUpper` and
`QSpaceCarleson`:

1. **Scale invariance of `Q_β`** (`qSpaceSeminorm_comp_smul`): `‖f(c ·)‖_{Q_β} = ‖f‖_{Q_β}` for
   every `c > 0` and every `β: ℝ`.
2. **Continuous embedding `Q_β ⊆ BMO` (`ℒ_{2, n}`)**
   (`squareCampanatoSeminorm_zero_le_qSpaceSeminorm`, `MemQSpace.memSquareCampanato_zero`): for
   `β ≥ 0`, `‖f‖_{ℒ_{2, n}} ≤ C(E, β) ‖f‖_{Q_β}`.
3. **Monotonicity `Q_{β₂} ⊆ Q_{β₁}`** (`qSpaceSeminorm_le_of_le`, `MemQSpace.anti`): for
   `β₁ ≤ β₂`, `‖f‖_{Q_{β₁}} ≤ 2^{β₂ - β₁} ‖f‖_{Q_{β₂}}`.
4. **Poisson-kernel differentiation and tail estimates**:
   `fderiv_poissonExtension_eq_integral_sub`, `lintegral_time_kernel_split`,
   `setIntegral_exterior_bmo_tail`, and `setIntegral_exterior_rpow_neg`.

## Main declarations

* `MeasureTheory.qSpaceSeminorm_comp_smul`.
* `MeasureTheory.squareCampanatoSeminorm_zero_le_qSpaceSeminorm`,
  `MeasureTheory.MemQSpace.memSquareCampanato_zero`.
* `MeasureTheory.qSpaceSeminorm_le_of_le`, `MeasureTheory.MemQSpace.anti`.
* `MeasureTheory.fderiv_poissonExtension_eq_integral_sub`,
  `MeasureTheory.lintegral_time_kernel_split`,
  `MeasureTheory.setIntegral_exterior_bmo_tail`,
  `MeasureTheory.setIntegral_exterior_rpow_neg`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma ennrpow_sq_half_qk (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma ofReal_rpow_half_eq_sqrt_qk {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt a) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by positivity), ← Real.sqrt_eq_rpow]

private lemma withLp_ext_qk {E : Type*} {z w : WithLp 2 (E × ℝ)}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext h1 h2)

/-! ### 1. Scale invariance, `Q_β ⊆ BMO`, and monotonicity of `Q_β` -/

section QSpaceBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Scale invariance of `Q_β`**: for every `β : ℝ`, `c > 0`, and `f : E → ℝ`,
`qSpaceSeminorm β (fun x ↦ f (c • x)) = qSpaceSeminorm β f`. -/
theorem qSpaceSeminorm_comp_smul (β : ℝ) {c : ℝ} (hc : 0 < c) (f : E → ℝ) :
    qSpaceSeminorm β (fun x ↦ f (c • x)) = qSpaceSeminorm β f := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hinner (x₀ : E) {r : ℝ} (hr : 0 < r) :
      ENNReal.ofReal (r ^ (2 * β - n)) *
        ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
          ENNReal.ofReal (|f (c • x) - f (c • y)| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β))) =
      ENNReal.ofReal ((c * r) ^ (2 * β - n)) *
        ∫⁻ u in ball (c • x₀) (c * r), ∫⁻ v in ball (c • x₀) (c * r),
          ENNReal.ofReal (|f u - f v| ^ 2 * ‖u - v‖ ^ (-(n + 2 * β))) := by
    have himg : (c • ·) '' ball x₀ r = ball (c • x₀) (c * r) := by
      ext u; constructor
      · rintro ⟨x, hx, rfl⟩
        rw [mem_ball, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
        exact mul_lt_mul_of_pos_left (mem_ball_iff_norm.mp hx) hc
      · intro hu
        refine ⟨c⁻¹ • u, ?_, smul_inv_smul₀ hc.ne' u⟩
        rw [mem_ball, dist_eq_norm] at hu ⊢
        have : c⁻¹ • u - x₀ = c⁻¹ • (u - c • x₀) := by rw [smul_sub, inv_smul_smul₀ hc.ne']
        rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
          inv_mul_lt_iff₀ hc]; exact hu
    have hsmul_int (g : E → ℝ≥0∞) :
        ∫⁻ x in ball x₀ r, g (c • x) =
          ENNReal.ofReal (c ^ (-n)) * ∫⁻ u in ball (c • x₀) (c * r), g u := by
      let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 c hc.ne')).toMeasurableEquiv
      have hmap : Measure.map (fun x : E ↦ c • x) (volume : Measure E) =
          ENNReal.ofReal |(c ^ finrank ℝ E)⁻¹| • (volume : Measure E) :=
        Measure.map_addHaar_smul (volume : Measure E) hc.ne'
      have h1 : ∫⁻ x : E, (ball (c • x₀) (c * r)).indicator g (c • x) =
          ∫⁻ u : E, (ball (c • x₀) (c * r)).indicator g u ∂Measure.map (fun x : E ↦ c • x) volume :=
        (lintegral_map_equiv ((ball (c • x₀) (c * r)).indicator g) e).symm
      rw [hmap, lintegral_smul_measure] at h1
      have hpre : (fun x : E ↦ (ball (c • x₀) (c * r)).indicator g (c • x)) =
          (ball x₀ r).indicator (fun x ↦ g (c • x)) := by
        ext x; by_cases hx : x ∈ ball x₀ r
        · have hx' : c • x ∈ ball (c • x₀) (c * r) := himg ▸ mem_image_of_mem _ hx
          simp [hx, hx']
        · have hx' : c • x ∉ ball (c • x₀) (c * r) := by
            rw [← himg]; rintro ⟨y, hy, hyx⟩
            exact hx ((smul_right_injective E hc.ne' hyx) ▸ hy)
          simp [hx, hx']
      rw [hpre, lintegral_indicator measurableSet_ball,
        lintegral_indicator measurableSet_ball] at h1
      rw [h1, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le _)), smul_eq_mul,
        Real.rpow_neg hc.le, Real.rpow_natCast]
    have hinner_x (x : E) :
        ∫⁻ y in ball x₀ r,
          ENNReal.ofReal (|f (c • x) - f (c • y)| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β))) =
        ENNReal.ofReal (c ^ (2 * β)) *
          ∫⁻ v in ball (c • x₀) (c * r),
            ENNReal.ofReal (|f (c • x) - f v| ^ 2 * ‖c • x - v‖ ^ (-(n + 2 * β))) := by
      have hrew : (fun y : E ↦ ENNReal.ofReal (|f (c • x) - f (c • y)| ^ 2 *
            ‖x - y‖ ^ (-(n + 2 * β)))) =
          fun y ↦ ENNReal.ofReal (c ^ (n + 2 * β)) *
            ENNReal.ofReal (|f (c • x) - f (c • y)| ^ 2 *
              ‖c • x - c • y‖ ^ (-(n + 2 * β))) := by
        ext y
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), ← smul_sub, norm_smul,
          Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg _)]
        congr 1
        have hcancel : c ^ (n + 2 * β) * c ^ (-(n + 2 * β)) = 1 := by
          rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
        calc |f (c • x) - f (c • y)| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β))
          _ = (c ^ (n + 2 * β) * c ^ (-(n + 2 * β))) *
                (|f (c • x) - f (c • y)| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β))) := by
              rw [hcancel, one_mul]
          _ = c ^ (n + 2 * β) * (|f (c • x) - f (c • y)| ^ 2 *
                (c ^ (-(n + 2 * β)) * ‖x - y‖ ^ (-(n + 2 * β)))) := by ring
      rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        hsmul_int (fun v ↦ ENNReal.ofReal (|f (c • x) - f v| ^ 2 *
          ‖c • x - v‖ ^ (-(n + 2 * β)))),
        ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), ← Real.rpow_add hc,
        show n + 2 * β + -n = 2 * β by ring]
    simp_rw [hinner_x]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      hsmul_int (fun u ↦ ∫⁻ v in ball (c • x₀) (c * r),
        ENNReal.ofReal (|f u - f v| ^ 2 * ‖u - v‖ ^ (-(n + 2 * β)))),
      ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hc.le hr.le]
    congr 2
    have hcexp : c ^ (2 * β) * c ^ (-n) = c ^ (2 * β - n) := by
      rw [← Real.rpow_add hc, sub_eq_add_neg]
    calc r ^ (2 * β - n) * c ^ (2 * β) * c ^ (-n)
      _ = (c ^ (2 * β) * c ^ (-n)) * r ^ (2 * β - n) := by ring
      _ = c ^ (2 * β - n) * r ^ (2 * β - n) := by rw [hcexp]
  rw [qSpaceSeminorm_def, qSpaceSeminorm_def]; congr 1
  refine le_antisymm (iSup₂_le fun x₀ r ↦ iSup_le fun hr ↦ ?_)
    (iSup₂_le fun x₀ r ↦ iSup_le fun hr ↦ ?_)
  · rw [hinner x₀ hr]
    exact le_iSup₂_of_le (c • x₀) (c * r) (le_iSup_of_le (mul_pos hc hr) le_rfl)
  · have h := hinner (c⁻¹ • x₀) (mul_pos (inv_pos.mpr hc) hr)
    rw [smul_inv_smul₀ hc.ne', mul_inv_cancel_left₀ hc.ne'] at h
    rw [← h]
    exact le_iSup₂_of_le (c⁻¹ • x₀) (c⁻¹ * r) (le_iSup_of_le (mul_pos (inv_pos.mpr hc) hr) le_rfl)

private lemma measureReal_ball_pos_qk (x : E) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball x r) :=
  ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

/-- **Continuous embedding `Q_β ⊆ BMO` (`ℒ_{2, n}`)**: for `[Nontrivial E]`, `0 ≤ β`, and
`f ∈ L¹_loc(E)`,
`squareCampanatoSeminorm 0 f ≤ ENNReal.ofReal (√(2^{n + 2β} / (2 ω_n))) * qSpaceSeminorm β f`. -/
theorem squareCampanatoSeminorm_zero_le_qSpaceSeminorm [Nontrivial E] {β : ℝ} (hβ : 0 ≤ β)
    {f : E → ℝ} (hf : LocallyIntegrable f volume) :
    squareCampanatoSeminorm 0 f ≤
      ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ ((finrank ℝ E : ℝ) + 2 * β) /
        (2 * volume.real (ball (0 : E) 1)))) * qSpaceSeminorm β f := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set om : ℝ := volume.real (ball (0 : E) 1)
  have hom : 0 < om := measureReal_ball_pos_qk (0 : E) one_pos
  set C_sq : ℝ := (2 : ℝ) ^ (n + 2 * β) / (2 * om)
  have hC_sq : 0 ≤ C_sq := by positivity
  suffices hsq : squareCampanatoSeminorm 0 f ^ 2 ≤
      ENNReal.ofReal C_sq * qSpaceSeminorm β f ^ 2 by
    have h := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [ennrpow_sq_half_qk, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennrpow_sq_half_qk,
      ofReal_rpow_half_eq_sqrt_qk hC_sq] at h
  have h2om : ENNReal.ofReal (2 * om) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h2om_top : ENNReal.ofReal (2 * om) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul_eq : ENNReal.ofReal (2 * om) * (ENNReal.ofReal C_sq * qSpaceSeminorm β f ^ 2) =
      ENNReal.ofReal ((2 : ℝ) ^ (n + 2 * β)) * qSpaceSeminorm β f ^ 2 := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; dsimp [C_sq]; field_simp
  refine (ENNReal.mul_le_mul_iff_right h2om h2om_top).mp ?_
  rw [hmul_eq, show ENNReal.ofReal (2 * om) = 2 * volume (ball (0 : E) 1) by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      dsimp only [om]; rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne],
    two_mul_measure_ball_mul_squareCampanatoSeminorm_sq_eq_doubleIntegral 0 hf]
  refine iSup₂_le fun x₀ r ↦ iSup_le fun hr ↦ ?_
  have hpt (x y : E) (hx : x ∈ ball x₀ r) (hy : y ∈ ball x₀ r) :
      ‖f x - f y‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((2 * r) ^ (n + 2 * β)) *
          ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β))) := by
    rw [show ‖f x - f y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((f x - f y) ^ 2) by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hxy : x = y
    · simp [hxy]
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hle : ‖x - y‖ ≤ 2 * r := by
        have h1 : ‖x - x₀‖ < r := mem_ball_iff_norm.mp hx
        have h2 : ‖y - x₀‖ < r := mem_ball_iff_norm.mp hy
        have htri : ‖x - y‖ ≤ ‖x - x₀‖ + ‖y - x₀‖ := by
          have : x - y = (x - x₀) - (y - x₀) := by abel
          rw [this]; exact norm_sub_le _ _
        linarith
      have hge1 : 1 ≤ (2 * r) ^ (n + 2 * β) * ‖x - y‖ ^ (-(n + 2 * β)) := by
        rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hpos _)]
        exact Real.rpow_le_rpow hpos.le hle (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
      rw [sq_abs]
      calc (f x - f y) ^ 2 = 1 * (f x - f y) ^ 2 := (one_mul _).symm
        _ ≤ ((2 * r) ^ (n + 2 * β) * ‖x - y‖ ^ (-(n + 2 * β))) * (f x - f y) ^ 2 :=
            mul_le_mul_of_nonneg_right hge1 (sq_nonneg _)
        _ = (2 * r) ^ (n + 2 * β) * ((f x - f y) ^ 2 * ‖x - y‖ ^ (-(n + 2 * β))) := by ring
  have hdbl : ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r, ‖f x - f y‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 * r) ^ (n + 2 * β)) *
        ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
          ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β))) := by
    calc ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r, ‖f x - f y‖ₑ ^ (2 : ℝ)
      _ ≤ ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
            ENNReal.ofReal ((2 * r) ^ (n + 2 * β)) *
              ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β))) :=
          setLIntegral_mono' measurableSet_ball fun x hx ↦
            setLIntegral_mono' measurableSet_ball fun y hy ↦ hpt x y hx hy
      _ = _ := by simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (r ^ (-2 * (n + (0 : ℝ)))) *
        ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r, ‖f x - f y‖ₑ ^ (2 : ℝ)
    _ ≤ ENNReal.ofReal (r ^ (-2 * (n + (0 : ℝ)))) *
          (ENNReal.ofReal ((2 * r) ^ (n + 2 * β)) *
            ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
              ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β)))) :=
        mul_le_mul_right hdbl _
    _ = ENNReal.ofReal ((2 : ℝ) ^ (n + 2 * β)) *
          (ENNReal.ofReal (r ^ (2 * β - n)) *
            ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
              ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β)))) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), Real.mul_rpow zero_le_two hr.le]
        congr 2
        have hrp : r ^ (-2 * (n + (0 : ℝ))) * r ^ (n + 2 * β) = r ^ (2 * β - n) := by
          rw [← Real.rpow_add hr]; congr 1; ring
        calc r ^ (-2 * (n + (0 : ℝ))) * (2 ^ (n + 2 * β) * r ^ (n + 2 * β))
          _ = 2 ^ (n + 2 * β) * (r ^ (-2 * (n + (0 : ℝ))) * r ^ (n + 2 * β)) := by ring
          _ = _ := by rw [hrp]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (n + 2 * β)) * qSpaceSeminorm β f ^ 2 :=
        mul_le_mul_right (le_qSpaceSeminorm_sq x₀ hr) _

/-- `Q_β(E) ⊆ ℒ_{2, n}(E) = BMO(E)` for every `β ≥ 0`. -/
theorem MemQSpace.memSquareCampanato_zero [Nontrivial E] {β : ℝ} (hβ : 0 ≤ β) {f : E → ℝ}
    (hf : MemQSpace β f) : MemSquareCampanato 0 f :=
  ⟨hf.1, lt_of_le_of_lt (squareCampanatoSeminorm_zero_le_qSpaceSeminorm hβ hf.1)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

/-- **Monotonicity of `Q_β` seminorms**: if `β₁ ≤ β₂`, then
`qSpaceSeminorm β₁ f ≤ ENNReal.ofReal (2 ^ (β₂ - β₁)) * qSpaceSeminorm β₂ f`
(equivalently, `Q_{β₂}(E) ⊆ Q_{β₁}(E)`). -/
theorem qSpaceSeminorm_le_of_le {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (f : E → ℝ) :
    qSpaceSeminorm β₁ f ≤ ENNReal.ofReal ((2 : ℝ) ^ (β₂ - β₁)) * qSpaceSeminorm β₂ f := by
  set n : ℝ := (finrank ℝ E : ℝ)
  suffices hsq : qSpaceSeminorm β₁ f ^ 2 ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * (β₂ - β₁))) * qSpaceSeminorm β₂ f ^ 2 by
    have h := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [ennrpow_sq_half_qk, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennrpow_sq_half_qk,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul zero_le_two, show 2 * (β₂ - β₁) * (1 / 2 : ℝ) = β₂ - β₁ by ring] at h
    exact h
  rw [qSpaceSeminorm_sq_le_iff]
  intro x₀ r hr
  have hpt (x y : E) (hx : x ∈ ball x₀ r) (hy : y ∈ ball x₀ r) :
      ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β₁))) ≤
        ENNReal.ofReal ((2 * r) ^ (2 * (β₂ - β₁))) *
          ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β₂))) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hxy : x = y
    · simp [hxy]
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hle : ‖x - y‖ ≤ 2 * r := by
        have h1 : ‖x - x₀‖ < r := mem_ball_iff_norm.mp hx
        have h2 : ‖y - x₀‖ < r := mem_ball_iff_norm.mp hy
        have htri : ‖x - y‖ ≤ ‖x - x₀‖ + ‖y - x₀‖ := by
          have : x - y = (x - x₀) - (y - x₀) := by abel
          rw [this]; exact norm_sub_le _ _
        linarith
      have hrp : ‖x - y‖ ^ (-(n + 2 * β₁)) ≤
          (2 * r) ^ (2 * (β₂ - β₁)) * ‖x - y‖ ^ (-(n + 2 * β₂)) := by
        have h1 : ‖x - y‖ ^ (2 * (β₂ - β₁)) ≤ (2 * r) ^ (2 * (β₂ - β₁)) :=
          Real.rpow_le_rpow hpos.le hle (by linarith)
        have h2 : ‖x - y‖ ^ (-(n + 2 * β₁)) =
            ‖x - y‖ ^ (2 * (β₂ - β₁)) * ‖x - y‖ ^ (-(n + 2 * β₂)) := by
          rw [← Real.rpow_add hpos]; congr 1; ring
        rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le _)
      calc |f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β₁))
        _ ≤ |f x - f y| ^ 2 * ((2 * r) ^ (2 * (β₂ - β₁)) * ‖x - y‖ ^ (-(n + 2 * β₂))) :=
            mul_le_mul_of_nonneg_left hrp (sq_nonneg _)
        _ = (2 * r) ^ (2 * (β₂ - β₁)) * (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β₂))) := by ring
  calc ENNReal.ofReal (r ^ (2 * β₁ - n)) *
        ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
          ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β₁)))
    _ ≤ ENNReal.ofReal (r ^ (2 * β₁ - n)) *
          (ENNReal.ofReal ((2 * r) ^ (2 * (β₂ - β₁))) *
            ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
              ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β₂)))) := by
        refine mul_le_mul_right ?_ _
        calc _ ≤ ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
                  ENNReal.ofReal ((2 * r) ^ (2 * (β₂ - β₁))) *
                    ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β₂))) :=
                setLIntegral_mono' measurableSet_ball fun x hx ↦
                  setLIntegral_mono' measurableSet_ball fun y hy ↦ hpt x y hx hy
          _ = _ := by simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * (β₂ - β₁))) *
          (ENNReal.ofReal (r ^ (2 * β₂ - n)) *
            ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
              ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β₂)))) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), Real.mul_rpow zero_le_two hr.le]
        congr 2
        have hrp : r ^ (2 * β₁ - n) * r ^ (2 * (β₂ - β₁)) = r ^ (2 * β₂ - n) := by
          rw [← Real.rpow_add hr]; congr 1; ring
        calc r ^ (2 * β₁ - n) * (2 ^ (2 * (β₂ - β₁)) * r ^ (2 * (β₂ - β₁)))
          _ = 2 ^ (2 * (β₂ - β₁)) * (r ^ (2 * β₁ - n) * r ^ (2 * (β₂ - β₁))) := by ring
          _ = 2 ^ (2 * (β₂ - β₁)) * r ^ (2 * β₂ - n) := by rw [hrp]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * (β₂ - β₁))) * qSpaceSeminorm β₂ f ^ 2 :=
        mul_le_mul_right (le_qSpaceSeminorm_sq x₀ hr) _

/-- Monotonicity of `Q_β` spaces: `β₁ ≤ β₂` implies `Q_{β₂}(E) ⊆ Q_{β₁}(E)`. -/
theorem MemQSpace.anti {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {f : E → ℝ} (hf : MemQSpace β₂ f) :
    MemQSpace β₁ f :=
  ⟨hf.1, lt_of_le_of_lt (qSpaceSeminorm_le_of_le hβ f)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

end QSpaceBasic

/-! ### 2. Poisson-kernel domination, differentiation, and exterior tail estimates -/

section PoissonKernelTails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise domination of the Poisson kernel by `C_1 * t * (‖w‖ + t)^{-(n + 1)}`. -/
theorem poissonKernel_le_add_rpow {t : ℝ} (ht : 0 < t) (w : E) :
    poissonKernel t w ≤
      ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) *
        (2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2) * t *
        (‖w‖ + t) ^ (-((finrank ℝ E : ℝ) + 1)) := by
  rw [poissonKernel_eq_cauchyPoissonHeatKernel ht,
    ProbabilityTheory.cauchyPoissonHeatKernel_of_pos ht, div_eq_mul_inv,
    ← Real.rpow_neg (by positivity)]
  have hsq : (‖w‖ + t) ^ 2 / 2 ≤ t ^ 2 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - t)]
  have hrp : (t ^ 2 + ‖w‖ ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) ≤
      (2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2) * (‖w‖ + t) ^ (-((finrank ℝ E : ℝ) + 1)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hsq
      (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg,
      ← Real.rpow_natCast (‖w‖ + t) 2, ← Real.rpow_mul (by positivity), mul_comm]
    congr 2; push_cast; ring
  have h1 := mul_le_mul_of_nonneg_left hrp
    (mul_nonneg (ProbabilityTheory.cauchyPoissonConst_nonneg (finrank ℝ E)) ht.le)
  calc ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) *
        (t * (t ^ 2 + ‖w‖ ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2)))
    _ = ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) * t *
          (t ^ 2 + ‖w‖ ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) := by ring
    _ ≤ ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) * t *
          ((2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2) *
            (‖w‖ + t) ^ (-((finrank ℝ E : ℝ) + 1))) := h1
    _ = ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) *
          (2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2) * t *
          (‖w‖ + t) ^ (-((finrank ℝ E : ℝ) + 1)) := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Local domination of `(‖z.fst - y‖ + z.snd)^{-(n + 1)}` by `K(x₀, t₀) * (1 + ‖y‖)^{-(n + 1)}`
for `z ∈ ball (x₀, t₀) (t₀ / 2)`. -/
theorem local_tail_dom (x₀ : E) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {z : WithLp 2 (E × ℝ)} (hz : z ∈ ball (WithLp.toLp 2 (x₀, t₀)) (t₀ / 2)) (y : E) :
    t₀ / 2 < z.snd ∧
      (‖z.fst - y‖ + z.snd) ^ (-((finrank ℝ E : ℝ) + 1)) ≤
        (1 + (1 + ‖x₀‖ + t₀ / 2) / (t₀ / 2)) ^ ((finrank ℝ E : ℝ) + 1) *
          (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) := by
  rw [mem_ball, dist_eq_norm] at hz
  have hfst : ‖z.fst - x₀‖ < t₀ / 2 :=
    (WithLp.norm_fst_le (p := 2) (x := z - WithLp.toLp 2 (x₀, t₀))).trans_lt hz
  have hsnd : |z.snd - t₀| < t₀ / 2 := by
    simpa [Real.norm_eq_abs] using
      (WithLp.norm_snd_le (p := 2) (x := z - WithLp.toLp 2 (x₀, t₀))).trans_lt hz
  have ht1 : t₀ / 2 < z.snd := by linarith [(abs_lt.mp hsnd).1]
  refine ⟨ht1, ?_⟩
  set K : ℝ := 1 + (1 + ‖x₀‖ + t₀ / 2) / (t₀ / 2)
  have hK : 0 < K := by dsimp [K]; positivity
  have h1y : 1 + ‖y‖ ≤ K * (‖z.fst - y‖ + z.snd) := by
    have htri : ‖y‖ ≤ ‖z.fst - y‖ + ‖z.fst - x₀‖ + ‖x₀‖ := by
      have : y = -(z.fst - y) + (z.fst - x₀) + x₀ := by abel
      calc ‖y‖ = ‖-(z.fst - y) + (z.fst - x₀) + x₀‖ := by rw [← this]
        _ ≤ ‖-(z.fst - y) + (z.fst - x₀)‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ‖-(z.fst - y)‖ + ‖z.fst - x₀‖ + ‖x₀‖ := by
            linarith [norm_add_le (-(z.fst - y)) (z.fst - x₀)]
        _ = ‖z.fst - y‖ + ‖z.fst - x₀‖ + ‖x₀‖ := by rw [norm_neg]
    have hfrac : 1 + ‖x₀‖ + t₀ / 2 ≤ (1 + ‖x₀‖ + t₀ / 2) / (t₀ / 2) * z.snd := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos ht₀)]
      exact mul_le_mul_of_nonneg_left ht1.le (by positivity)
    have hK1 : 1 ≤ K := by
      dsimp [K]; linarith [show 0 ≤ (1 + ‖x₀‖ + t₀ / 2) / (t₀ / 2) by positivity]
    have hK2 : (1 + ‖x₀‖ + t₀ / 2) / (t₀ / 2) ≤ K := by dsimp [K]; linarith
    have hz0 : 0 ≤ z.snd := by linarith
    nlinarith [norm_nonneg (z.fst - y)]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) ((inv_mul_le_iff₀ hK).mpr h1y)
    (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hK.le,
    ← Real.rpow_neg hK.le, neg_neg]

/-- Differentiation under the integral sign for `poissonExtension f` under the Poisson tail
condition, subtracting an arbitrary constant `c`. -/
theorem fderiv_poissonExtension_eq_integral_sub {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (c : ℝ) (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (x, t)) =
      ∫ y : E, (f y - c) • fderiv ℝ
        (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
        (WithLp.toLp 2 (x - y, t)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_fderiv_poissonKernel_le (E := E)
  set z₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, t)
  set K : ℝ := (1 + (1 + ‖x‖ + t / 2) / (t / 2)) ^ ((finrank ℝ E : ℝ) + 1)
  have hcont_d : Continuous fun y : E ↦
      fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
        (WithLp.toLp 2 (x - y, t)) :=
    (contDiffOn_poissonKernel.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
      (by simp)).comp_continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        ((continuous_const.sub continuous_id).prodMk continuous_const)) fun _ ↦ ht
  have hint_P : Integrable (fun y : E ↦ poissonKernel t (x - y) * f y) volume := by
    refine (hf_tail.const_mul (ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) *
        (2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2) * t * K)).mono'
      (((continuous_poissonKernel ht).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf_meas)
      (.of_forall fun y ↦ ?_)
    have hloc := local_tail_dom x ht (mem_ball_self (half_pos ht)) y
    have hP := (poissonKernel_le_add_rpow ht (x - y)).trans
      (mul_le_mul_of_nonneg_left hloc.2
        (mul_nonneg (mul_nonneg (ProbabilityTheory.cauchyPoissonConst_nonneg _) (by positivity))
          ht.le))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos ht _)]
    exact (mul_le_mul_of_nonneg_right hP (abs_nonneg _)).trans_eq (by ring)
  have hfd : HasFDerivAt (toUpperHalfSpace (poissonExtension f))
      (∫ y : E, f y • fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
        (WithLp.toLp 2 (x - y, t))) z₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun (z : WithLp 2 (E × ℝ)) (y : E) ↦ poissonKernel z.snd (z.fst - y) * f y)
      (F' := fun (z : WithLp 2 (E × ℝ)) (y : E) ↦ f y • fderiv ℝ
        (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
        (WithLp.toLp 2 (z.fst - y, z.snd)))
      (bound := fun y ↦ (C * K) * ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|))
      (Metric.ball_mem_nhds z₀ (half_pos ht)) ?_ hint_P
      (hf_meas.smul hcont_d.aestronglyMeasurable) ?_ (hf_tail.const_mul (C * K)) ?_
    · refine eventually_of_mem (Metric.ball_mem_nhds z₀ (half_pos ht)) fun z hz ↦ ?_
      have hloc := local_tail_dom x ht hz 0
      exact ((continuous_poissonKernel ((half_pos ht).trans hloc.1)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf_meas
    · refine .of_forall fun y z hz ↦ ?_
      have hloc := local_tail_dom x ht hz y
      rw [norm_smul, Real.norm_eq_abs]
      calc |f y| * ‖fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
              (WithLp.toLp 2 (z.fst - y, z.snd))‖
        _ ≤ |f y| * (C * (K * (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left ((hbd (z.fst - y) ((half_pos ht).trans hloc.1)).trans
              (mul_le_mul_of_nonneg_left hloc.2 hC.le)) (abs_nonneg _)
        _ = C * K * ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) := by ring
    · refine .of_forall fun y z hz ↦ ?_
      have htz := (half_pos ht).trans (local_tail_dom x ht hz 0).1
      have htr : HasFDerivAt (fun w : WithLp 2 (E × ℝ) ↦ w + WithLp.toLp 2 (-y, (0 : ℝ)))
          (ContinuousLinearMap.id ℝ (WithLp 2 (E × ℝ))) z :=
        (hasFDerivAt_id z).add_const (WithLp.toLp 2 (-y, (0 : ℝ)))
      have hdiff := (contDiffOn_poissonKernel.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
        (show z + WithLp.toLp 2 (-y, (0 : ℝ)) ∈ upperHalfSpaceSet E by simpa using htz)))
        |>.differentiableAt (by simp)
      have hpt : (fun w : WithLp 2 (E × ℝ) ↦ poissonKernel w.snd (w.fst - y) * f y) =
          fun w ↦ toUpperHalfSpace (fun (u : E) (s : ℝ) ↦ poissonKernel s u)
            (w + WithLp.toLp 2 (-y, (0 : ℝ))) * f y := by ext w; simp [sub_eq_add_neg]
      rw [hpt]
      have heq : z + WithLp.toLp 2 (-y, (0 : ℝ)) = WithLp.toLp 2 (z.fst - y, z.snd) :=
        withLp_ext_qk (by simp [sub_eq_add_neg]) (by simp)
      simpa [heq, ContinuousLinearMap.comp_id, mul_comm] using
        (hdiff.hasFDerivAt.comp z htr).mul_const (f y)
  have h1 : Integrable (fun y : E ↦ f y • fderiv ℝ
      (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)) (WithLp.toLp 2 (x - y, t)))
      (volume : Measure E) := by
    refine Integrable.mono' (hf_tail.const_mul (C * K))
      (hf_meas.smul hcont_d.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
    have hloc := local_tail_dom x ht (mem_ball_self (half_pos ht)) y
    rw [norm_smul, Real.norm_eq_abs]
    calc |f y| * ‖fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
            (WithLp.toLp 2 (x - y, t))‖
      _ ≤ |f y| * (C * (K * (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left ((hbd (x - y) ht).trans
            (mul_le_mul_of_nonneg_left hloc.2 hC.le)) (abs_nonneg _)
      _ = C * K * ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) := by ring
  have h2 : Integrable (fun y : E ↦ c • fderiv ℝ
      (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)) (WithLp.toLp 2 (x - y, t)))
      (volume : Measure E) := by
    have hker : Integrable (fun y : E ↦ fderiv ℝ
        (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)) (WithLp.toLp 2 (x - y, t)))
        (volume : Measure E) :=
      (integrable_fderiv_poissonKernel (E := E) ht).comp_sub_left x
    exact hker.smul c
  rw [hfd.fderiv]
  simp_rw [sub_smul]
  rw [integral_sub h1 h2, integral_smul, integral_sub_left_eq_self (fun w ↦ fderiv ℝ
      (toUpperHalfSpace (fun (u : E) (s : ℝ) ↦ poissonKernel s u)) (WithLp.toLp 2 (w, t))) volume x,
    integral_fderiv_poissonKernel ht, smul_zero, sub_zero]

/-- Elementary integral `∫_{Ioi 0} t^{-β} * (d + t)^{-(n + 1 + β)} dt ≤ K * d^{-(n + 2β)}` for
`β ∈ (0, 1)`, `n ≥ 0`, and `d > 0`. -/
theorem lintegral_time_kernel_split {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℝ} (hn : 0 ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ {d : ℝ}, 0 < d →
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-β) * (d + t) ^ (-(n + 1 + β))) ≤
        ENNReal.ofReal (K * d ^ (-(n + 2 * β))) := by
  set K : ℝ := 1 / (1 - β) + 1 / (n + 2 * β)
  have hK : 0 < K := by
    have h1 : 0 < 1 - β := by linarith
    have h2 : 0 < n + 2 * β := by linarith
    positivity
  refine ⟨K, hK, fun {d} hd ↦ ?_⟩
  have hsplit : Ioi (0 : ℝ) = Ioo 0 d ∪ Ici d := (Ioo_union_Ici_eq_Ioi hd).symm
  have h1 : ∫⁻ t in Ioo (0 : ℝ) d, ENNReal.ofReal (t ^ (-β) * (d + t) ^ (-(n + 1 + β))) ≤
      ENNReal.ofReal ((1 / (1 - β)) * d ^ (-(n + 2 * β))) := by
    have hmono : ∫⁻ t in Ioo (0 : ℝ) d, ENNReal.ofReal (t ^ (-β) * (d + t) ^ (-(n + 1 + β))) ≤
        ENNReal.ofReal (d ^ (-(n + 1 + β))) *
          ∫⁻ t in Ioo (0 : ℝ) d, ENNReal.ofReal (t ^ (-β)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm (d ^ _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd (by linarith [ht.1])
        (by linarith)) (Real.rpow_nonneg ht.1.le _)
    have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (-β)) (Ioo 0 d) volume := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hval1 : ∫⁻ t in Ioo (0 : ℝ) d, ENNReal.ofReal (t ^ (-β)) =
        ENNReal.ofReal (d ^ (1 - β) / (1 - β)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint1
          (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le _),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le,
        integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith : -β + 1 ≠ 0), sub_zero]
      congr 1; ring_nf
    refine hmono.trans_eq ?_
    rw [hval1, ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
    congr 1
    rw [div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add hd]
    have : -(n + 1 + β) + (1 - β) = -(n + 2 * β) := by ring
    rw [this]; ring
  have h2 : ∫⁻ t in Ici d, ENNReal.ofReal (t ^ (-β) * (d + t) ^ (-(n + 1 + β))) ≤
      ENNReal.ofReal ((1 / (n + 2 * β)) * d ^ (-(n + 2 * β))) := by
    have hmono : ∫⁻ t in Ici d, ENNReal.ofReal (t ^ (-β) * (d + t) ^ (-(n + 1 + β))) ≤
        ∫⁻ t in Ioi d, ENNReal.ofReal (t ^ (-(n + 2 * β + 1))) := by
      rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
      refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
      have ht0 : 0 < t := lt_trans hd ht
      have hdt : (d + t) ^ (-(n + 1 + β)) ≤ t ^ (-(n + 1 + β)) :=
        Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
      refine (mul_le_mul_of_nonneg_left hdt (Real.rpow_nonneg ht0.le _)).trans_eq ?_
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ (-(n + 2 * β + 1))) (Ioi d) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hd
    have hval2 : ∫⁻ t in Ioi d, ENNReal.ofReal (t ^ (-(n + 2 * β + 1))) =
        ENNReal.ofReal ((1 / (n + 2 * β)) * d ^ (-(n + 2 * β))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint2
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
            Real.rpow_nonneg (lt_trans hd ht).le _),
        integral_Ioi_rpow_of_lt (by linarith) hd]
      congr 1
      have : -(n + 2 * β + 1) + 1 = -(n + 2 * β) := by ring
      rw [this]; field_simp
    exact hmono.trans_eq hval2
  calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-β) * (d + t) ^ (-(n + 1 + β)))
    _ ≤ (∫⁻ t in Ioo (0 : ℝ) d, ENNReal.ofReal (t ^ (-β) * (d + t) ^ (-(n + 1 + β)))) +
          ∫⁻ t in Ici d, ENNReal.ofReal (t ^ (-β) * (d + t) ^ (-(n + 1 + β))) := by
        rw [hsplit]; exact lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal ((1 / (1 - β)) * d ^ (-(n + 2 * β))) +
          ENNReal.ofReal ((1 / (n + 2 * β)) * d ^ (-(n + 2 * β))) := add_le_add h1 h2
    _ = ENNReal.ofReal (K * d ^ (-(n + 2 * β))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp [K]; ring

/-- Exterior annular integral bound for `BMO` functions (`α = 0`):
`∫_{y ∉ ball x₀ (2r)} ‖y - x₀‖^{-(n + 1)} |f y - f_{2B}| dy ≤ C * r⁻¹ * ‖f‖_{ℒ_{2, n}}`. -/
theorem setIntegral_exterior_bmo_tail [Nontrivial E] :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E → ℝ}, MemSquareCampanato 0 f → ∀ (x₀ : E) {r : ℝ}, 0 < r →
      ∫ y in (ball x₀ (2 * r))ᶜ,
          ‖y - x₀‖ ^ (-((finrank ℝ E : ℝ) + 1)) * |f y - ⨍ z in ball x₀ (2 * r), f z| ≤
        C * r⁻¹ * (squareCampanatoSeminorm 0 f).toReal := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set om : ℝ := volume.real (ball (0 : E) 1)
  have hom : 0 < om := measureReal_ball_pos_qk (0 : E) one_pos
  set C₀ : ℝ := Real.sqrt om * 2 ^ (n + 1) * (2 + 8 * 2 ^ (finrank ℝ E))
  refine ⟨C₀, by positivity, fun {f} hf x₀ {r} hr ↦ ?_⟩
  set c2B : ℝ := ⨍ z in ball x₀ (2 * r), f z
  set S : ℝ := (squareCampanatoSeminorm 0 f).toReal
  set Cf : ℝ := S / Real.sqrt om
  have hCf : 0 ≤ Cf := by positivity
  set A : ℕ → Set E := fun j ↦ ball x₀ ((2 : ℝ) ^ (j + 2) * r) \ ball x₀ ((2 : ℝ) ^ (j + 1) * r)
  have hcover : (ball x₀ (2 * r))ᶜ ⊆ ⋃ j : ℕ, A j := fun y hy ↦ by
    have hge : 2 * r ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy
    obtain ⟨m, hm⟩ := exists_nat_gt (‖y - x₀‖ / (2 * r))
    have hex : ∃ j : ℕ, ‖y - x₀‖ < (2 : ℝ) ^ (j + 2) * r := by
      refine ⟨m, ?_⟩
      have h1 : ‖y - x₀‖ < (m : ℝ) * (2 * r) := (div_lt_iff₀ (by positivity)).mp hm
      have h2 : (m : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        exact_mod_cast le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right two_pos
          (Nat.le_succ m))
      have h3 : (m : ℝ) * (2 * r) ≤ (2 : ℝ) ^ (m + 2) * r := by
        rw [show (2 : ℝ) ^ (m + 2) * r = (2 : ℝ) ^ (m + 1) * (2 * r) by ring]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith
    let j := Nat.find hex
    have hj : ‖y - x₀‖ < (2 : ℝ) ^ (j + 2) * r := Nat.find_spec hex
    have hj_low : (2 : ℝ) ^ (j + 1) * r ≤ ‖y - x₀‖ := by
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · simpa [hj0] using hge
      · have hmin : ¬ ‖y - x₀‖ < (2 : ℝ) ^ (j - 1 + 2) * r :=
          Nat.find_min hex (Nat.sub_lt hjpos one_pos)
        have hsub : j - 1 + 2 = j + 1 := by omega
        rw [hsub] at hmin; exact le_of_not_gt hmin
    exact mem_iUnion.mpr ⟨j, by simpa [A, mem_ball, dist_eq_norm] using ⟨hj, hj_low⟩⟩
  have hann (j : ℕ) :
      ∫⁻ y in A j, ENNReal.ofReal (‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|) ≤
        ENNReal.ofReal (Real.sqrt om * 2 ^ (n + 1) * r⁻¹ * S *
          ((1 / 2 : ℝ) ^ j + 2 ^ (finrank ℝ E) * ((j + 1 : ℝ) * (1 / 2 : ℝ) ^ j))) := by
    set Rj : ℝ := (2 : ℝ) ^ (j + 2) * r
    have hRj : 0 < Rj := by positivity
    have hfi : IntegrableOn f (ball x₀ Rj) volume :=
      (hf.1.integrableOn_isCompact (isCompact_closedBall x₀ Rj)).mono_set ball_subset_closedBall
    have hfc : IntegrableOn (fun y ↦ |f y - c2B|) (ball x₀ Rj) volume :=
      (hfi.sub (integrableOn_const measure_ball_lt_top.ne)).norm
    have hlow : ∀ y ∈ A j, ‖y - x₀‖ ^ (-(n + 1)) ≤ ((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1)) :=
      fun y hy ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
        (by simpa [A, mem_ball, dist_eq_norm] using hy.2)
        (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
    have hstep1 : ∫⁻ y in A j, ENNReal.ofReal (‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1))) *
          ∫⁻ y in ball x₀ Rj, ENNReal.ofReal |f y - c2B| := by
      calc ∫⁻ y in A j, ENNReal.ofReal (‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|)
        _ ≤ ∫⁻ y in A j, ENNReal.ofReal (((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1)) * |f y - c2B|) :=
            setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hlow y hy) (abs_nonneg _))
        _ = ENNReal.ofReal (((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1))) *
              ∫⁻ y in A j, ENNReal.ofReal |f y - c2B| := by
            have hmul : ∀ y : E,
                ENNReal.ofReal (((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1)) * |f y - c2B|) =
                ENNReal.ofReal (((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1))) *
                  ENNReal.ofReal |f y - c2B| :=
              fun _ ↦ ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)
            simp_rw [hmul]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := mul_le_mul_right (lintegral_mono_set sdiff_subset) _
    have hball_le : ∫ y in ball x₀ Rj, |f y - c2B| ≤
        om * Rj ^ n * (Cf + 2 ^ (finrank ℝ E) * Cf * (j + 1 : ℝ)) := by
      set cRj : ℝ := ⨍ z in ball x₀ Rj, f z
      have hvolRj : volume.real (ball x₀ Rj) = om * Rj ^ n := by
        rw [measureReal_def, Measure.addHaar_ball_of_pos volume x₀ hRj, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), ← measureReal_def, mul_comm, Real.rpow_natCast]
      have hvol_pos : 0 < volume.real (ball x₀ Rj) := measureReal_ball_pos_qk x₀ hRj
      have hfcR : IntegrableOn (fun y ↦ |f y - cRj|) (ball x₀ Rj) volume :=
        (hfi.sub (integrableOn_const measure_ball_lt_top.ne)).norm
      have hint_le : ∫ y in ball x₀ Rj, |f y - c2B| ≤
          (∫ y in ball x₀ Rj, |f y - cRj|) + volume.real (ball x₀ Rj) * |cRj - c2B| :=
        (integral_mono hfc (hfcR.add (integrableOn_const measure_ball_lt_top.ne))
          (fun _ ↦ abs_sub_le _ _ _)).trans_eq <| by
          change (∫ y in ball x₀ Rj, |f y - cRj| + |cRj - c2B|) = _
          rw [integral_add hfcR (integrableOn_const measure_ball_lt_top.ne),
            setIntegral_const, smul_eq_mul]
      have hosc : ∫ y in ball x₀ Rj, |f y - cRj| ≤ volume.real (ball x₀ Rj) * Cf := by
        have h := setAverage_abs_sub_ball_le_of_memSquareCampanato hf x₀ hRj
        rw [Real.rpow_zero, mul_one, setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol_pos] at h
        exact h
      have htele : |cRj - c2B| ≤ 2 ^ (finrank ℝ E) * Cf * (j + 1 : ℝ) := by
        have h := abs_setAverage_ball_sub_setAverage_ball_two_pow_le hf x₀ (r := 2 * r)
          (by positivity) (j + 1)
        simp only [Real.rpow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          Nat.cast_add, Nat.cast_one] at h
        simpa [Rj, cRj, c2B,
          show (2 : ℝ) ^ (j + 1) * (2 * r) = (2 : ℝ) ^ (j + 2) * r by ring] using h
      have hmul := mul_le_mul_of_nonneg_left htele hvol_pos.le
      rw [hvolRj] at hosc hmul hint_le; linarith
    refine hstep1.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hfc (.of_forall fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have homCf : om * Cf = Real.sqrt om * S := by
      dsimp only [Cf]
      have hpos : Real.sqrt om ≠ 0 := (Real.sqrt_pos.mpr hom).ne'
      field_simp; rw [Real.sq_sqrt hom.le]; ring
    have hpref : ((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1)) * (om * Rj ^ n) ≤
        om * 2 ^ (n + 1) * r⁻¹ * (1 / 2 : ℝ) ^ j := by
      have hRj_eq : Rj = 2 * ((2 : ℝ) ^ (j + 1) * r) := by dsimp [Rj]; ring
      rw [hRj_eq, Real.mul_rpow zero_le_two (by positivity), Real.mul_rpow (by positivity) hr.le,
        Real.mul_rpow (by positivity) hr.le]
      have h2pow : ((2 : ℝ) ^ (j + 1)) ^ (-(n + 1)) * ((2 : ℝ) ^ (j + 1)) ^ n =
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
        rw [← Real.rpow_add (by positivity), show -(n + 1) + n = -1 by ring,
          Real.rpow_neg_one, pow_succ', mul_inv, ← inv_pow, one_div]
      have hrpow : r ^ (-(n + 1)) * r ^ n = r⁻¹ := by
        rw [← Real.rpow_add hr, show -(n + 1) + n = -1 by ring, Real.rpow_neg_one]
      have h2n : (2 : ℝ) ^ n * (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        have h1 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        linarith [Real.rpow_nonneg zero_le_two n]
      calc ((2 : ℝ) ^ (j + 1)) ^ (-(n + 1)) * r ^ (-(n + 1)) *
            (om * (2 ^ n * (((2 : ℝ) ^ (j + 1)) ^ n * r ^ n)))
        _ = om * (2 ^ n * (((2 : ℝ) ^ (j + 1)) ^ (-(n + 1)) * ((2 : ℝ) ^ (j + 1)) ^ n)) *
              (r ^ (-(n + 1)) * r ^ n) := by ring
        _ = om * (2 ^ n * (1 / 2 : ℝ)) * r⁻¹ * (1 / 2 : ℝ) ^ j := by rw [h2pow, hrpow]; ring
        _ ≤ om * 2 ^ (n + 1) * r⁻¹ * (1 / 2 : ℝ) ^ j := by gcongr
    calc ((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1)) * ∫ y in ball x₀ Rj, |f y - c2B|
      _ ≤ ((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1)) *
            (om * Rj ^ n * (Cf + 2 ^ (finrank ℝ E) * Cf * (j + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hball_le (Real.rpow_nonneg (by positivity) _)
      _ = (((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1)) * (om * Rj ^ n)) *
            (Cf * (1 + 2 ^ (finrank ℝ E) * (j + 1 : ℝ))) := by ring
      _ ≤ (om * 2 ^ (n + 1) * r⁻¹ * (1 / 2 : ℝ) ^ j) *
            (Cf * (1 + 2 ^ (finrank ℝ E) * (j + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_right hpref (by positivity)
      _ = (om * Cf) * 2 ^ (n + 1) * r⁻¹ *
            ((1 / 2 : ℝ) ^ j + 2 ^ (finrank ℝ E) * ((j + 1 : ℝ) * (1 / 2 : ℝ) ^ j)) := by ring
      _ = _ := by rw [homCf]; ring
  have htsum_geom : ∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) = 2 := by
    simp_rw [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / 2), ENNReal.tsum_geometric]
    rw [show (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2 : ℝ) by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]; norm_num,
      ← ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_num
  have htsum_lin : ∑' j : ℕ, ENNReal.ofReal ((j + 1 : ℝ) * (1 / 2 : ℝ) ^ j) ≤ 8 := by
    have hpt (j : ℕ) : (j + 1 : ℝ) * (1 / 2 : ℝ) ^ j ≤ 2 * (3 / 4 : ℝ) ^ j := by
      have h1 : (j + 1 : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ j := by
        induction j with
        | zero => norm_num
        | succ k ih =>
          push_cast at ih ⊢
          have hk : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          rw [pow_succ]; linarith
      calc (j + 1 : ℝ) * (1 / 2 : ℝ) ^ j ≤ (2 * (3 / 2 : ℝ) ^ j) * (1 / 2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ j := by rw [mul_pow]; ring
        _ = 2 * (3 / 4 : ℝ) ^ j := by norm_num
    have hsum_34 : ∑' j : ℕ, ENNReal.ofReal ((3 / 4 : ℝ) ^ j) = 4 := by
      simp_rw [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 3 / 4), ENNReal.tsum_geometric]
      rw [show (1 : ℝ≥0∞) - ENNReal.ofReal (3 / 4 : ℝ) = ENNReal.ofReal (1 / 4 : ℝ) by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]; norm_num,
        ← ENNReal.ofReal_inv_of_pos (by positivity)]
      norm_num
    calc ∑' j : ℕ, ENNReal.ofReal ((j + 1 : ℝ) * (1 / 2 : ℝ) ^ j)
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (2 * (3 / 4 : ℝ) ^ j) :=
          tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal (hpt j)
      _ = 2 * ∑' j : ℕ, ENNReal.ofReal ((3 / 4 : ℝ) ^ j) := by
          simp_rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
          exact ENNReal.tsum_mul_left
      _ = 8 := by rw [hsum_34]; norm_num
  set K : ℝ := Real.sqrt om * 2 ^ (n + 1) * r⁻¹ * S
  have hK : 0 ≤ K := by positivity
  have hlint : ∫⁻ y in (ball x₀ (2 * r))ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|) ≤
      ENNReal.ofReal (C₀ * r⁻¹ * S) := by
    calc ∫⁻ y in (ball x₀ (2 * r))ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|)
      _ ≤ ∑' j : ℕ, ∫⁻ y in A j, ENNReal.ofReal (‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|) :=
          (lintegral_mono_set hcover).trans (lintegral_iUnion_le _ _)
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (K * ((1 / 2 : ℝ) ^ j +
            2 ^ (finrank ℝ E) * ((j + 1 : ℝ) * (1 / 2 : ℝ) ^ j))) :=
          tsum_le_tsum hann
      _ = ENNReal.ofReal K * (∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) +
            ENNReal.ofReal (2 ^ (finrank ℝ E)) *
              ∑' j : ℕ, ENNReal.ofReal ((j + 1 : ℝ) * (1 / 2 : ℝ) ^ j)) := by
          have h1 (j : ℕ) : ENNReal.ofReal (K * ((1 / 2 : ℝ) ^ j +
                2 ^ (finrank ℝ E) * ((j + 1 : ℝ) * (1 / 2 : ℝ) ^ j))) =
              ENNReal.ofReal K * (ENNReal.ofReal ((1 / 2 : ℝ) ^ j) +
                ENNReal.ofReal (2 ^ (finrank ℝ E)) *
                  ENNReal.ofReal ((j + 1 : ℝ) * (1 / 2 : ℝ) ^ j)) := by
            rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ (finrank ℝ E))]
          simp_rw [h1]
          rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal K * (2 + ENNReal.ofReal (2 ^ (finrank ℝ E)) * 8) := by
          rw [htsum_geom]; gcongr
      _ = ENNReal.ofReal (C₀ * r⁻¹ * S) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hK]
          congr 1; dsimp [C₀, K]; ring
  have hint_tail : IntegrableOn (fun y : E ↦ ‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|)
      (ball x₀ (2 * r))ᶜ volume := by
    have hmeas : AEStronglyMeasurable (fun y : E ↦ ‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|)
        (volume.restrict (ball x₀ (2 * r))ᶜ) :=
      (((continuous_id.sub continuous_const).norm.measurable.pow_const
        (-(n + 1))).aestronglyMeasurable.restrict).mul
        ((hf.1.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).norm)
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint_tail (.of_forall fun _ ↦ by positivity)]
  exact hlint

/-- Exterior integral of `‖y - x₀‖^{-(n + 1)}` on `(ball x₀ (2r))ᶜ` is `O(r⁻¹)`. -/
theorem setIntegral_exterior_rpow_neg :
    ∃ K_ext : ℝ, 0 < K_ext ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r →
      ∫ y in (ball x₀ (2 * r))ᶜ, ‖y - x₀‖ ^ (-((finrank ℝ E : ℝ) + 1)) ≤ K_ext * r⁻¹ := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hint1 : IntegrableOn (fun w : E ↦ ‖w‖ ^ (-(n + 1))) (ball (0 : E) 2)ᶜ volume := by
    have hjp : Integrable (fun w : E ↦ (1 + ‖w‖ ^ 2) ^ (-(n + 1) / 2)) volume := by
      simpa only [one_pow] using TauCeti.integrable_rpow_neg_sq_add_norm_sq (volume : Measure E)
        one_ne_zero (lt_add_one n)
    refine (hjp.const_mul ((2 : ℝ) ^ ((n + 1) / 2))).integrableOn.mono'
      ((continuous_norm.measurable.pow_const (-(n + 1))).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_ball.compl fun w hw ↦ ?_)
    have hw2 : 2 ≤ ‖w‖ := by simpa [mem_ball, dist_eq_norm] using hw
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)]
    have h1 : 1 + ‖w‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 := by nlinarith
    have h2 : (2 * ‖w‖ ^ 2) ^ (-(n + 1) / 2) ≤ (1 + ‖w‖ ^ 2) ^ (-(n + 1) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1
        (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
    have hrew : ‖w‖ ^ (-(n + 1)) = (2 : ℝ) ^ ((n + 1) / 2) * (2 * ‖w‖ ^ 2) ^ (-(n + 1) / 2) := by
      rw [Real.mul_rpow zero_le_two (sq_nonneg _), ← mul_assoc, ← Real.rpow_add two_pos,
        show (n + 1) / 2 + -(n + 1) / 2 = 0 by ring, Real.rpow_zero, one_mul,
        ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w)]
      congr 1; push_cast; ring
    rw [hrew]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  set K₀ : ℝ := ∫ w in (ball (0 : E) 2)ᶜ, ‖w‖ ^ (-(n + 1))
  have hK₀ : 0 ≤ K₀ := setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨K₀ + 1, by positivity, fun x₀ {r} hr ↦ ?_⟩
  have htrans : ∫ y in (ball x₀ (2 * r))ᶜ, ‖y - x₀‖ ^ (-(n + 1)) =
      ∫ w in (ball (0 : E) (2 * r))ᶜ, ‖w‖ ^ (-(n + 1)) := by
    rw [← integral_indicator measurableSet_ball.compl,
      ← integral_indicator measurableSet_ball.compl,
      ← integral_add_right_eq_self (fun w : E ↦
        (ball x₀ (2 * r))ᶜ.indicator (fun y ↦ ‖y - x₀‖ ^ (-(n + 1))) w) x₀]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    have hmem : w + x₀ ∈ (ball x₀ (2 * r))ᶜ ↔ w ∈ (ball (0 : E) (2 * r))ᶜ := by
      simp [mem_ball, dist_eq_norm]
    by_cases hw : w ∈ (ball (0 : E) (2 * r))ᶜ
    · simp [hw, hmem.mpr hw]
    · simp [hw, mt hmem.mp hw]
  have hscale : ∫ w in (ball (0 : E) (2 * r))ᶜ, ‖w‖ ^ (-(n + 1)) = r⁻¹ * K₀ := by
    rw [← integral_indicator measurableSet_ball.compl]
    have hrew : (ball (0 : E) (2 * r))ᶜ.indicator (fun w : E ↦ ‖w‖ ^ (-(n + 1))) =
        fun w ↦ r ^ (-(n + 1)) * (ball (0 : E) 2)ᶜ.indicator (fun u : E ↦ ‖u‖ ^ (-(n + 1)))
          (r⁻¹ • w) := by
      ext w
      have hmem : r⁻¹ • w ∈ (ball (0 : E) 2)ᶜ ↔ w ∈ (ball (0 : E) (2 * r))ᶜ := by
        simp only [mem_compl_iff, mem_ball_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr.le), not_lt]
        rw [inv_mul_eq_div, le_div_iff₀' hr, mul_comm]
      by_cases hw : w ∈ (ball (0 : E) (2 * r))ᶜ
      · simp only [indicator_of_mem hw, indicator_of_mem (hmem.mpr hw), norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          Real.mul_rpow (inv_nonneg.mpr hr.le) (norm_nonneg w),
          Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg, ← mul_assoc,
          ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
      · simp [hw, mt hmem.mp hw]
    rw [hrew, integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E)
        ((ball (0 : E) 2)ᶜ.indicator (fun u : E ↦ ‖u‖ ^ (-(n + 1)))) hr.le,
      integral_indicator measurableSet_ball.compl]
    simp only [smul_eq_mul, ← Real.rpow_natCast r]
    rw [← mul_assoc, ← Real.rpow_add hr, show -(n + 1) + n = -1 by ring, Real.rpow_neg_one]
  rw [htrans, hscale]
  nlinarith [inv_pos.mpr hr]

end PoissonKernelTails

end MeasureTheory
