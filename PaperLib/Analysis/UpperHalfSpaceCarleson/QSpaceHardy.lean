module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.QSpaceUpper
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Boundary Convergence, 1D Hardy Inequality, and Polar Helper for `Q_β`

This module provides the boundary-trace and integral-inequality prerequisites for the converse
`ℋ^{-β, 2} → Q_β` Gagliardo bound in `QSpaceCarleson`:

1. **Lebesgue-point boundary convergence** (`ae_tendsto_poissonExtension_of_tail`): if
   `f ∈ L¹_loc(E)` satisfies the Poisson tail condition, then `poissonExtension f x t → f x` as
   `t → 0⁺` for Lebesgue-almost every `x : E`.
2. **One-dimensional vertical Hardy inequality** (`lintegral_hardy_Ioo`): for `β > 0`, `R : ℝ`,
   and nonnegative measurable `g` on `(0, R)`,
   `∫_0^R r^{-(1 + 2β)} (∫_0^r g(s) ds)² dr ≤ (1 / β)² ∫_0^R g(s)² s^{1 - 2β} ds`.
3. **Polar-coordinate radial identity on a ball** (`setLIntegral_ball_zero_radial`):
   `∫⁻ h in ball 0 R, F ‖h‖ = σ(S^{n-1}) * ∫⁻ r in Ioo 0 R, ofReal (r^(n-1)) * F r`.

## Main declarations

* `MeasureTheory.ae_tendsto_poissonExtension_of_tail`.
* `MeasureTheory.lintegral_hardy_Ioo`.
* `MeasureTheory.setLIntegral_ball_zero_radial`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section QSpaceHardy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ennrpow_half_sq_qh (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- **Lebesgue-point boundary convergence of `poissonExtension f`**: if `f ∈ L¹_loc(E)` satisfies
the Poisson tail condition, then for Lebesgue-almost every `x : E`,
`poissonExtension f x t → f x` as `t → 0⁺`. -/
theorem ae_tendsto_poissonExtension_of_tail {f : E → ℝ}
    (hf_loc : LocallyIntegrable f volume)
    (hf_tail :
      Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume) :
    ∀ᵐ x : E ∂volume,
      Tendsto (fun t : ℝ ↦ poissonExtension f x t) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set om : ℝ := volume.real (ball (0 : E) 1)
  have hom : 0 < om :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set C₁ : ℝ := ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) *
    (2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2)
  have hC₁ : 0 ≤ C₁ :=
    mul_nonneg (ProbabilityTheory.cauchyPoissonConst_nonneg _) (by positivity)
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := (volume : Measure E))
    hf_loc 1
  filter_upwards [hleb] with x hx
  have havg0 : Tendsto (fun ρ : ℝ ↦ ⨍ y in closedBall x ρ, |f y - f x|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := hx (fun _ : ℝ ↦ x) (fun ρ : ℝ ↦ ρ) (l := 𝓝[>] (0 : ℝ))
      tendsto_id (eventually_of_mem self_mem_nhdsWithin fun ρ hρ ↦ by
        simp [le_of_lt hρ])
    simpa [Real.norm_eq_abs] using h1
  rw [Metric.tendsto_nhds]; intro ε hε
  set η : ℝ := ε / (2 * (C₁ * om * (1 + 2 ^ (n + 2)) + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδ_avg⟩ := Metric.tendsto_nhdsWithin_nhds.mp havg0 η hη
  have hball_le (ρ : ℝ) (hρ0 : 0 < ρ) (hρδ : ρ < δ) :
      ∫ y in closedBall x ρ, |f y - f x| ≤ η * om * ρ ^ n := by
    have hlt := hδ_avg hρ0 (by simpa [Real.dist_eq, abs_of_pos hρ0] using hρδ)
    have havg_nn : 0 ≤ ⨍ y in closedBall x ρ, |f y - f x| := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (integral_nonneg fun _ ↦ abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg havg_nn, setAverage_eq, smul_eq_mul] at hlt
    have hvol : volume.real (closedBall x ρ) = om * ρ ^ n := by
      rw [measureReal_def, Measure.addHaar_closedBall volume x hρ0.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ← measureReal_def, mul_comm, Real.rpow_natCast]
    have hvol_pos : 0 < volume.real (closedBall x ρ) := by rw [hvol]; positivity
    have hle := (inv_mul_lt_iff₀ hvol_pos).mp hlt
    rw [hvol] at hle; linarith
  have hwt : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1))) volume := by
    simpa only [add_comm (‖_‖) 1] using integrable_norm_add_rpow_neg (E := E) one_pos
  have hdiff_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1)) * |f y - f x|) volume := by
    refine (hf_tail.add (hwt.const_mul |f x|)).mono'
      (((continuous_const.add continuous_norm).rpow_const fun y ↦
        Or.inl (show (0 : ℝ) < 1 + ‖y‖ by positivity).ne').aestronglyMeasurable.mul
        (hf_loc.aestronglyMeasurable.sub aestronglyMeasurable_const).norm) (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hw : 0 ≤ (1 + ‖y‖) ^ (-(n + 1)) := Real.rpow_nonneg (by positivity) _
    have htri : |f y - f x| ≤ |f y| + |f x| := abs_sub _ _
    dsimp only [Pi.add_apply]; nlinarith
  set K_out : ℝ := (1 + ‖x‖ + δ / 2) / (δ / 2)
  have hK_out : 0 < K_out := by positivity
  set I_out : ℝ := ∫ y : E, (1 + ‖y‖) ^ (-(n + 1)) * |f y - f x|
  have hI_out : 0 ≤ I_out := integral_nonneg fun _ ↦ by positivity
  set M_out : ℝ := C₁ * K_out ^ (n + 1) * I_out
  have hM_out : 0 ≤ M_out := by positivity
  set t₀ : ℝ := min (δ / 4) (ε / (2 * (M_out + 1)))
  have ht₀ : 0 < t₀ := lt_min (by positivity) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
  have ht_pos : 0 < t := ht.1
  have ht_lt_δ4 : t < δ / 4 := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht_lt_ε : t < ε / (2 * (M_out + 1)) := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hP_le (y : E) : poissonKernel t (x - y) ≤ C₁ * t * (‖x - y‖ + t) ^ (-(n + 1)) :=
    poissonKernel_le_add_rpow ht_pos (x - y)
  have hint_P : Integrable (fun y : E ↦ poissonKernel t (x - y) * |f y - f x|) volume := by
    set Kx : ℝ := (1 + (1 + ‖x‖ + t / 2) / (t / 2)) ^ (n + 1)
    refine (hdiff_tail.const_mul (C₁ * t * Kx)).mono'
      (((continuous_poissonKernel ht_pos).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        (hf_loc.aestronglyMeasurable.sub aestronglyMeasurable_const).norm) (.of_forall fun y ↦ ?_)
    have hloc := local_tail_dom x ht_pos (mem_ball_self (half_pos ht_pos)) y
    rw [Real.norm_of_nonneg (mul_nonneg (poissonKernel_pos ht_pos _).le (abs_nonneg _))]
    calc poissonKernel t (x - y) * |f y - f x|
      _ ≤ (C₁ * t * (‖x - y‖ + t) ^ (-(n + 1))) * |f y - f x| :=
          mul_le_mul_of_nonneg_right (hP_le y) (abs_nonneg _)
      _ ≤ (C₁ * t * (Kx * (1 + ‖y‖) ^ (-(n + 1)))) * |f y - f x| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hloc.2 (by positivity))
            (abs_nonneg _)
      _ = _ := by ring
  have hint_Pf : Integrable (fun y : E ↦ poissonKernel t (x - y) * f y) volume := by
    set Kx : ℝ := (1 + (1 + ‖x‖ + t / 2) / (t / 2)) ^ (n + 1)
    refine (hf_tail.const_mul (C₁ * t * Kx)).mono'
      (((continuous_poissonKernel ht_pos).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hf_loc.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
    have hloc := local_tail_dom x ht_pos (mem_ball_self (half_pos ht_pos)) y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos ht_pos _)]
    calc poissonKernel t (x - y) * |f y|
      _ ≤ (C₁ * t * (‖x - y‖ + t) ^ (-(n + 1))) * |f y| :=
          mul_le_mul_of_nonneg_right (hP_le y) (abs_nonneg _)
      _ ≤ (C₁ * t * (Kx * (1 + ‖y‖) ^ (-(n + 1)))) * |f y| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hloc.2 (by positivity))
            (abs_nonneg _)
      _ = _ := by ring
  have hsub_eq :
      poissonExtension f x t - f x = ∫ y : E, poissonKernel t (x - y) * (f y - f x) := by
    rw [poissonExtension_def]
    have h1 : ∫ y : E, poissonKernel t (x - y) * f x = f x := by
      rw [integral_mul_const, integral_sub_left_eq_self (poissonKernel t) volume x,
        integral_poissonKernel ht_pos, one_mul]
    calc (∫ y : E, poissonKernel t (x - y) * f y) - f x
      _ = (∫ y : E, poissonKernel t (x - y) * f y) -
            ∫ y : E, poissonKernel t (x - y) * f x := by
          rw [h1]
      _ = ∫ y : E, (poissonKernel t (x - y) * f y - poissonKernel t (x - y) * f x) :=
          (integral_sub hint_Pf
            (((integrable_poissonKernel ht_pos).comp_sub_left x).mul_const (f x))).symm
      _ = ∫ y : E, poissonKernel t (x - y) * (f y - f x) :=
          integral_congr_ae (.of_forall fun y ↦ by ring)
  rw [Real.dist_eq, hsub_eq]
  have habs_le : |∫ y : E, poissonKernel t (x - y) * (f y - f x)| ≤
      (∫ y in closedBall x (δ / 2), poissonKernel t (x - y) * |f y - f x|) +
      (∫ y in (closedBall x (δ / 2))ᶜ, poissonKernel t (x - y) * |f y - f x|) := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ y : E, poissonKernel t (x - y) * (f y - f x)‖
      _ ≤ ∫ y : E, ‖poissonKernel t (x - y) * (f y - f x)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ y : E, poissonKernel t (x - y) * |f y - f x| :=
          integral_congr_ae (.of_forall fun y ↦ by
            dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos ht_pos _)])
      _ = _ := (integral_add_compl measurableSet_closedBall hint_P).symm
  have hnear_le :
      ∫ y in closedBall x (δ / 2), poissonKernel t (x - y) * |f y - f x| ≤ ε / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((δ / 2) / t)
    have hcov : closedBall x (δ / 2) ⊆
        closedBall x t ∪ ⋃ k ∈ (Finset.range N).filter (fun k ↦ (2 : ℝ) ^ k * t < δ / 2),
          (closedBall x (min ((2 : ℝ) ^ (k + 1) * t) (δ / 2)) \
            closedBall x ((2 : ℝ) ^ k * t)) := by
      intro y hy
      by_cases hyt : ‖y - x‖ ≤ t
      · exact Or.inl (by simpa [mem_closedBall, dist_eq_norm] using hyt)
      · right
        have hy_gt : t < ‖y - x‖ := lt_of_not_ge hyt
        have hy_le : ‖y - x‖ ≤ δ / 2 := by simpa [mem_closedBall, dist_eq_norm] using hy
        have hex : ∃ k : ℕ, ‖y - x‖ ≤ (2 : ℝ) ^ (k + 1) * t := by
          refine ⟨N, ?_⟩
          have h1 : δ / 2 < (N : ℝ) * t := (div_lt_iff₀ ht_pos).mp hN
          have h2 : (N : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
            exact_mod_cast le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
              (Nat.pow_le_pow_right two_pos (Nat.le_succ N))
          nlinarith [mul_le_mul_of_nonneg_right h2 ht_pos.le]
        let k := Nat.find hex
        have hk_le : ‖y - x‖ ≤ (2 : ℝ) ^ (k + 1) * t := Nat.find_spec hex
        have hk_gt : (2 : ℝ) ^ k * t < ‖y - x‖ := by
          rcases Nat.eq_zero_or_pos k with hk0 | hkpos
          · simpa [hk0] using hy_gt
          · have hmin : ¬ ‖y - x‖ ≤ (2 : ℝ) ^ (k - 1 + 1) * t :=
              Nat.find_min hex (Nat.sub_lt hkpos one_pos)
            have hsub : k - 1 + 1 = k := by omega
            rw [hsub] at hmin; exact lt_of_not_ge hmin
        have hk_lt_δ : (2 : ℝ) ^ k * t < δ / 2 := lt_of_lt_of_le hk_gt hy_le
        have hk_lt_N : k < N := by
          by_contra hge; push Not at hge
          have h1 : δ / 2 < (N : ℝ) * t := (div_lt_iff₀ ht_pos).mp hN
          have h2 : (N : ℝ) ≤ (2 : ℝ) ^ k := by
            exact_mod_cast le_trans hge (Nat.le_of_lt Nat.lt_two_pow_self)
          nlinarith [mul_le_mul_of_nonneg_right h2 ht_pos.le]
        refine mem_iUnion₂.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt_N, hk_lt_δ⟩, ?_⟩
        simp only [Set.mem_sdiff, mem_closedBall, dist_eq_norm, not_le]
        exact ⟨le_min hk_le hy_le, hk_gt⟩
    have hball0 :
        ∫⁻ y in closedBall x t, ENNReal.ofReal (poissonKernel t (x - y) * |f y - f x|) ≤
          ENNReal.ofReal (C₁ * om * η) := by
      have hmono :
          ∫⁻ y in closedBall x t, ENNReal.ofReal (poissonKernel t (x - y) * |f y - f x|) ≤
            ENNReal.ofReal (C₁ * t ^ (-n)) *
              ∫⁻ y in closedBall x t, ENNReal.ofReal |f y - f x| := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_closedBall fun y _ ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        refine (hP_le y).trans ?_
        have h1 : (‖x - y‖ + t) ^ (-(n + 1)) ≤ t ^ (-(n + 1)) :=
          Real.rpow_le_rpow_of_nonpos ht_pos (by linarith [norm_nonneg (x - y)])
            (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
        have h2 : t * t ^ (-(n + 1)) = t ^ (-n) := by
          conv_lhs => lhs; rw [← Real.rpow_one t]
          rw [← Real.rpow_add ht_pos]; congr 1; ring
        calc C₁ * t * (‖x - y‖ + t) ^ (-(n + 1))
          _ ≤ C₁ * t * t ^ (-(n + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = C₁ * t ^ (-n) := by rw [mul_assoc, h2]
      have hfi : IntegrableOn (fun y : E ↦ |f y - f x|) (closedBall x t) volume :=
        ((hf_loc.integrableOn_isCompact (isCompact_closedBall x t)).sub
          (integrableOn_const measure_closedBall_lt_top.ne)).norm
      refine hmono.trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hfi (.of_forall fun _ ↦ abs_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle := hball_le t ht_pos (by linarith)
      have hcancel : t ^ (-n) * t ^ n = 1 := by
        rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
      calc C₁ * t ^ (-n) * ∫ y in closedBall x t, |f y - f x|
        _ ≤ C₁ * t ^ (-n) * (η * om * t ^ n) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = C₁ * om * η * (t ^ (-n) * t ^ n) := by ring
        _ = C₁ * om * η := by rw [hcancel, mul_one]
    have hann (k : ℕ) :
        ∫⁻ y in closedBall x (min ((2 : ℝ) ^ (k + 1) * t) (δ / 2)) \
            closedBall x ((2 : ℝ) ^ k * t),
          ENNReal.ofReal (poissonKernel t (x - y) * |f y - f x|) ≤
          ENNReal.ofReal (C₁ * om * η * 2 ^ (n + 1) * (1 / 2 : ℝ) ^ k) := by
      set ρk : ℝ := min ((2 : ℝ) ^ (k + 1) * t) (δ / 2)
      have hρk_pos : 0 < ρk := lt_min (by positivity) (half_pos hδ)
      have hρk_lt : ρk < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hρk_le : ρk ≤ (2 : ℝ) ^ (k + 1) * t := min_le_left _ _
      have hfi : IntegrableOn (fun y : E ↦ |f y - f x|) (closedBall x ρk) volume :=
        ((hf_loc.integrableOn_isCompact (isCompact_closedBall x ρk)).sub
          (integrableOn_const measure_closedBall_lt_top.ne)).norm
      have hmono : ∫⁻ y in closedBall x ρk \ closedBall x ((2 : ℝ) ^ k * t),
            ENNReal.ofReal (poissonKernel t (x - y) * |f y - f x|) ≤
          ENNReal.ofReal (C₁ * t * ((2 : ℝ) ^ k * t) ^ (-(n + 1))) *
            ∫⁻ y in closedBall x ρk, ENNReal.ofReal |f y - f x| := by
        calc ∫⁻ y in closedBall x ρk \ closedBall x ((2 : ℝ) ^ k * t),
              ENNReal.ofReal (poissonKernel t (x - y) * |f y - f x|)
          _ ≤ ∫⁻ y in closedBall x ρk \ closedBall x ((2 : ℝ) ^ k * t),
                ENNReal.ofReal (C₁ * t * ((2 : ℝ) ^ k * t) ^ (-(n + 1))) *
                  ENNReal.ofReal |f y - f x| := by
              refine setLIntegral_mono' (measurableSet_closedBall.diff measurableSet_closedBall)
                fun y hy ↦ ?_
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
              have hlow : (2 : ℝ) ^ k * t ≤ ‖x - y‖ := by
                rw [norm_sub_rev]
                exact le_of_lt (by simpa [mem_closedBall, dist_eq_norm] using hy.2)
              exact (hP_le y).trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
                  (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])) (by positivity))
          _ = ENNReal.ofReal (C₁ * t * ((2 : ℝ) ^ k * t) ^ (-(n + 1))) *
                ∫⁻ y in closedBall x ρk \ closedBall x ((2 : ℝ) ^ k * t),
                  ENNReal.ofReal |f y - f x| :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ _ := mul_le_mul_right (lintegral_mono_set sdiff_subset) _
      refine hmono.trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hfi (.of_forall fun _ ↦ abs_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle := (hball_le ρk hρk_pos hρk_lt).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hρk_pos.le hρk_le (Nat.cast_nonneg _)) (by positivity))
      have hrew : t * ((2 : ℝ) ^ k * t) ^ (-(n + 1)) * ((2 : ℝ) ^ (k + 1) * t) ^ n =
          2 ^ n * (1 / 2 : ℝ) ^ k := by
        rw [Real.mul_rpow (by positivity) ht_pos.le, Real.mul_rpow (by positivity) ht_pos.le,
          pow_succ, Real.mul_rpow (by positivity) zero_le_two]
        have ht_cancel : t * t ^ (-(n + 1)) * t ^ n = 1 := by
          conv_lhs => lhs; lhs; rw [← Real.rpow_one t]
          rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos,
            show 1 + -(n + 1) + n = 0 by ring, Real.rpow_zero]
        have h2_cancel :
            ((2 : ℝ) ^ k) ^ (-(n + 1)) * ((2 : ℝ) ^ k) ^ n = (1 / 2 : ℝ) ^ k := by
          rw [← Real.rpow_add (by positivity), show -(n + 1) + n = -1 by ring,
            Real.rpow_neg_one, ← inv_pow, one_div]
        calc t * (((2 : ℝ) ^ k) ^ (-(n + 1)) * t ^ (-(n + 1))) *
              (((2 : ℝ) ^ k) ^ n * 2 ^ n * t ^ n)
          _ = 2 ^ n * (((2 : ℝ) ^ k) ^ (-(n + 1)) * ((2 : ℝ) ^ k) ^ n) *
                (t * t ^ (-(n + 1)) * t ^ n) := by ring
          _ = 2 ^ n * (1 / 2 : ℝ) ^ k := by rw [ht_cancel, h2_cancel, mul_one]
      have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      calc C₁ * t * ((2 : ℝ) ^ k * t) ^ (-(n + 1)) * ∫ y in closedBall x ρk, |f y - f x|
        _ ≤ C₁ * t * ((2 : ℝ) ^ k * t) ^ (-(n + 1)) *
              (η * om * ((2 : ℝ) ^ (k + 1) * t) ^ n) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = C₁ * om * η *
              (t * ((2 : ℝ) ^ k * t) ^ (-(n + 1)) * ((2 : ℝ) ^ (k + 1) * t) ^ n) := by
            ring
        _ = C₁ * om * η * (2 ^ n * (1 / 2 : ℝ) ^ k) := by rw [hrew]
        _ ≤ C₁ * om * η * (2 ^ (n + 1) * (1 / 2 : ℝ) ^ k) := by gcongr
        _ = _ := by ring
    have hgeom_sum : ∑ k ∈ (Finset.range N).filter (fun k ↦ (2 : ℝ) ^ k * t < δ / 2),
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ≤ 2 := by
      calc ∑ k ∈ (Finset.range N).filter (fun k ↦ (2 : ℝ) ^ k * t < δ / 2),
              ENNReal.ofReal ((1 / 2 : ℝ) ^ k)
        _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := sum_le_tsum _
        _ = 2 := by
            simp_rw [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / 2),
              ENNReal.tsum_geometric]
            rw [show (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2 : ℝ) =
                ENNReal.ofReal (1 / 2 : ℝ) by
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]; norm_num,
              ← ENNReal.ofReal_inv_of_pos (by positivity)]
            norm_num
    have hbiUnion_le : ∀ (s : Finset ℕ) (A : ℕ → Set E) (F : E → ℝ≥0∞),
        ∫⁻ y in ⋃ k ∈ s, A k, F y ≤ ∑ k ∈ s, ∫⁻ y in A k, F y := fun s A F ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)
    have hlint_near : ∫⁻ y in closedBall x (δ / 2),
          ENNReal.ofReal (poissonKernel t (x - y) * |f y - f x|) ≤ ENNReal.ofReal (ε / 2) := by
      calc ∫⁻ y in closedBall x (δ / 2), ENNReal.ofReal (poissonKernel t (x - y) * |f y - f x|)
        _ ≤ (∫⁻ y in closedBall x t, ENNReal.ofReal (poissonKernel t (x - y) * |f y - f x|)) +
            ∑ k ∈ (Finset.range N).filter (fun k ↦ (2 : ℝ) ^ k * t < δ / 2),
              ∫⁻ y in closedBall x (min ((2 : ℝ) ^ (k + 1) * t) (δ / 2)) \
                  closedBall x ((2 : ℝ) ^ k * t),
                ENNReal.ofReal (poissonKernel t (x - y) * |f y - f x|) :=
            (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans
              (add_le_add_right (hbiUnion_le _ _ _) _))
        _ ≤ ENNReal.ofReal (C₁ * om * η) +
            ∑ k ∈ (Finset.range N).filter (fun k ↦ (2 : ℝ) ^ k * t < δ / 2),
              ENNReal.ofReal (C₁ * om * η * 2 ^ (n + 1) * (1 / 2 : ℝ) ^ k) :=
            add_le_add hball0 (Finset.sum_le_sum fun k _ ↦ hann k)
        _ = ENNReal.ofReal (C₁ * om * η) +
            ENNReal.ofReal (C₁ * om * η * 2 ^ (n + 1)) *
              ∑ k ∈ (Finset.range N).filter (fun k ↦ (2 : ℝ) ^ k * t < δ / 2),
                ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
            congr 1
            have hmul : ∀ k : ℕ,
                ENNReal.ofReal (C₁ * om * η * 2 ^ (n + 1) * (1 / 2 : ℝ) ^ k) =
                ENNReal.ofReal (C₁ * om * η * 2 ^ (n + 1)) *
                  ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
              fun _ ↦ ENNReal.ofReal_mul (by positivity)
            simp_rw [hmul, ← Finset.mul_sum]
        _ ≤ ENNReal.ofReal (C₁ * om * η) +
              ENNReal.ofReal (C₁ * om * η * 2 ^ (n + 1)) * 2 := by
            gcongr
        _ = ENNReal.ofReal (C₁ * om * (1 + 2 ^ (n + 2)) * η) := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            rw [show (2 : ℝ) ^ (n + 2) = 2 ^ (n + 1) * 2 by
              rw [show n + 2 = n + 1 + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]]
            ring
        _ ≤ ENNReal.ofReal (ε / 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp [η]
            have hden : 0 < 2 * (C₁ * om * (1 + 2 ^ (n + 2)) + 1) := by positivity
            rw [mul_div_assoc', div_le_div_iff₀ hden two_pos]; nlinarith
    rw [← ENNReal.ofReal_le_ofReal_iff (half_pos hε).le,
      ofReal_integral_eq_lintegral_ofReal hint_P.integrableOn
        (.of_forall fun _ ↦ mul_nonneg (poissonKernel_pos ht_pos _).le (abs_nonneg _))]
    exact hlint_near
  have hfar_lt :
      ∫ y in (closedBall x (δ / 2))ᶜ, poissonKernel t (x - y) * |f y - f x| < ε / 2 := by
    have hmono : ∫ y in (closedBall x (δ / 2))ᶜ, poissonKernel t (x - y) * |f y - f x| ≤
        t * M_out := by
      calc ∫ y in (closedBall x (δ / 2))ᶜ, poissonKernel t (x - y) * |f y - f x|
        _ ≤ ∫ y in (closedBall x (δ / 2))ᶜ,
              (t * C₁ * K_out ^ (n + 1)) * ((1 + ‖y‖) ^ (-(n + 1)) * |f y - f x|) := by
            refine setIntegral_mono_on hint_P.integrableOn
              (hdiff_tail.const_mul _).integrableOn measurableSet_closedBall.compl fun y hy ↦ ?_
            have hxy : δ / 2 < ‖x - y‖ := by
              rw [norm_sub_rev]; simpa [mem_closedBall, dist_eq_norm] using hy
            have h1y : 1 + ‖y‖ ≤ K_out * (‖x - y‖ + t) := by
              have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
                have : y = -(x - y) + x := by abel
                calc ‖y‖ = ‖-(x - y) + x‖ := by rw [← this]
                  _ ≤ ‖-(x - y)‖ + ‖x‖ := norm_add_le _ _
                  _ = ‖x - y‖ + ‖x‖ := by rw [norm_neg]
              have hK1 : 1 ≤ K_out :=
                (one_le_div (half_pos hδ)).mpr (by linarith [norm_nonneg x])
              have hKδ : 1 + ‖x‖ + δ / 2 = K_out * (δ / 2) :=
                (div_mul_cancel₀ _ (half_pos hδ).ne').symm
              nlinarith [norm_nonneg (x - y)]
            have hrp : (‖x - y‖ + t) ^ (-(n + 1)) ≤
                K_out ^ (n + 1) * (1 + ‖y‖) ^ (-(n + 1)) := by
              refine (Real.rpow_le_rpow_of_nonpos (by positivity)
                ((inv_mul_le_iff₀ hK_out).mpr h1y)
                (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
              rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hK_out.le,
                ← Real.rpow_neg hK_out.le, neg_neg]
            calc poissonKernel t (x - y) * |f y - f x|
              _ ≤ (C₁ * t * (‖x - y‖ + t) ^ (-(n + 1))) * |f y - f x| :=
                  mul_le_mul_of_nonneg_right (hP_le y) (abs_nonneg _)
              _ ≤ (C₁ * t * (K_out ^ (n + 1) * (1 + ‖y‖) ^ (-(n + 1)))) * |f y - f x| :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp (by positivity))
                    (abs_nonneg _)
              _ = _ := by ring
        _ = (t * C₁ * K_out ^ (n + 1)) * ∫ y in (closedBall x (δ / 2))ᶜ,
              (1 + ‖y‖) ^ (-(n + 1)) * |f y - f x| := integral_const_mul _ _
        _ ≤ (t * C₁ * K_out ^ (n + 1)) * I_out :=
            mul_le_mul_of_nonneg_left (setIntegral_le_integral hdiff_tail
              (.of_forall fun _ ↦ by positivity)) (by positivity)
        _ = t * M_out := by dsimp [M_out]; ring
    have hlt := (lt_div_iff₀ (show (0 : ℝ) < 2 * (M_out + 1) by positivity)).mp ht_lt_ε
    nlinarith
  linarith

/-- **One-dimensional vertical Hardy inequality** for `β > 0` on `(0, R)`:
`∫_{Ioo 0 R} r^{-(1 + 2β)} (∫_{Ioo 0 r} g(s) ds)² dr ≤`
`(1 / β)² ∫_{Ioo 0 R} g(s)² s^{1 - 2β} ds`. -/
theorem lintegral_hardy_Ioo {β : ℝ} (hβ0 : 0 < β) {R : ℝ}
    {g : ℝ → ℝ} (hg_nn : ∀ s, 0 ≤ g s)
    (hg_meas : AEMeasurable g (volume.restrict (Ioo 0 R))) :
    ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (-(1 + 2 * β))) *
        (∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (g s)) ^ 2 ≤
      ENNReal.ofReal ((1 / β) ^ 2) *
        ∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal (g s ^ 2 * s ^ (1 - 2 * β)) := by
  have hcs (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) R) :
      (∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (g s)) ^ 2 ≤
        ENNReal.ofReal (r ^ β / β) *
          ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (g s ^ 2 * s ^ (1 - β)) := by
    have hsub : Ioo (0 : ℝ) r ⊆ Ioo 0 R := Ioo_subset_Ioo_right hr.2.le
    set u : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ (-(1 - β) / 2))
    set v : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (g s * s ^ ((1 - β) / 2))
    have hu_m : AEMeasurable u (volume.restrict (Ioo (0 : ℝ) r)) :=
      (measurable_id.pow_const _).ennreal_ofReal.aemeasurable
    have hv_m : AEMeasurable v (volume.restrict (Ioo (0 : ℝ) r)) :=
      ((hg_meas.mono_measure (Measure.restrict_mono hsub le_rfl)).mul
        (measurable_id.pow_const _).aemeasurable).ennreal_ofReal
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0 : ℝ) r))
      Real.HolderConjugate.two_two hu_m hv_m
    have hsq := pow_le_pow_left hholder 2
    rw [mul_pow, ennrpow_half_sq_qh, ennrpow_half_sq_qh] at hsq
    have hprod : ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (g s) =
        ∫⁻ s in Ioo (0 : ℝ) r, u s * v s := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      dsimp only [u, v]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), mul_left_comm,
        ← Real.rpow_add hs.1, show -(1 - β) / 2 + (1 - β) / 2 = 0 by ring,
        Real.rpow_zero, mul_one]
    have hu_val : ∫⁻ s in Ioo (0 : ℝ) r, u s ^ 2 = ENNReal.ofReal (r ^ β / β) := by
      have hrew : ∫⁻ s in Ioo (0 : ℝ) r, u s ^ 2 =
          ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (β - 1)) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp only [u]
        rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hs.1.le _), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul hs.1.le]
        congr 2; push_cast; ring
      have hint : IntegrableOn (fun s : ℝ ↦ s ^ (β - 1)) (Ioo 0 r) volume := by
        rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
          ← intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le]
        exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [hrew, ← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ Real.rpow_nonneg hs.1.le _),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1.le,
        integral_rpow (Or.inl (by linarith)), show β - 1 + 1 = β by ring,
        Real.zero_rpow hβ0.ne', sub_zero]
    have hv_val : ∫⁻ s in Ioo (0 : ℝ) r, v s ^ 2 =
        ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (g s ^ 2 * s ^ (1 - β)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      dsimp only [v]
      rw [← ENNReal.ofReal_pow (mul_nonneg (hg_nn s) (Real.rpow_nonneg hs.1.le _)),
        mul_pow, ← Real.rpow_natCast (s ^ ((1 - β) / 2)) 2, ← Real.rpow_mul hs.1.le]
      congr 3; push_cast; ring
    simp_rw [Pi.mul_apply, ENNReal.rpow_two] at hsq
    rw [hprod]; rwa [hu_val, hv_val] at hsq
  have hmeas_rs : AEMeasurable (fun p : ℝ × ℝ ↦
      (Ioo (0 : ℝ) p.1).indicator (fun s ↦
        ENNReal.ofReal (p.1 ^ (-(1 + β)) * (g s ^ 2 * s ^ (1 - β)))) p.2)
      ((volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (0 : ℝ) R))) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    have hrew : (fun p : ℝ × ℝ ↦ (Ioo (0 : ℝ) p.1).indicator
          (fun s ↦ ENNReal.ofReal (p.1 ^ (-(1 + β)) * (g s ^ 2 * s ^ (1 - β)))) p.2) =
        {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) p.1}.indicator (fun p ↦
          ENNReal.ofReal (p.1 ^ (-(1 + β)) * (g p.2 ^ 2 * p.2 ^ (1 - β)))) := by
      ext p
      by_cases hp : p.2 ∈ Ioo (0 : ℝ) p.1
      · rw [indicator_of_mem hp,
          indicator_of_mem (show p ∈ {q : ℝ × ℝ | q.2 ∈ Ioo (0 : ℝ) q.1} from hp)]
      · rw [indicator_of_notMem hp,
          indicator_of_notMem (show p ∉ {q : ℝ × ℝ | q.2 ∈ Ioo (0 : ℝ) q.1} from hp)]
    rw [hrew]
    refine AEMeasurable.indicator ?_ hset
    have hm1 : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 ^ (-(1 + β)))
        ((volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (0 : ℝ) R))) :=
      (measurable_fst.pow_const _).aemeasurable
    have hm2 : AEMeasurable (fun p : ℝ × ℝ ↦ g p.2 ^ 2 * p.2 ^ (1 - β))
        ((volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (0 : ℝ) R))) :=
      ((hg_meas.pow_const 2).mul (measurable_id.pow_const _).aemeasurable).comp_snd
    exact (hm1.mul hm2).ennreal_ofReal
  calc ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (-(1 + 2 * β))) *
          (∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (g s)) ^ 2
    _ ≤ ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (-(1 + 2 * β))) *
          (ENNReal.ofReal (r ^ β / β) *
            ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (g s ^ 2 * s ^ (1 - β))) :=
        setLIntegral_mono' measurableSet_Ioo fun r hr ↦ mul_le_mul_right (hcs r hr) _
    _ = ENNReal.ofReal (1 / β) * ∫⁻ r in Ioo (0 : ℝ) R, ∫⁻ s in Ioo (0 : ℝ) R,
          (Ioo (0 : ℝ) r).indicator
            (fun s ↦ ENNReal.ofReal (r ^ (-(1 + β)) * (g s ^ 2 * s ^ (1 - β)))) s := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _),
          show r ^ (-(1 + 2 * β)) * (r ^ β / β) = (1 / β) * r ^ (-(1 + β)) by
            rw [div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add hr.1,
              show -(1 + 2 * β) + β = -(1 + β) by ring]; ring,
          ENNReal.ofReal_mul (by positivity), mul_assoc]
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs : s ∈ Ioo (0 : ℝ) r
        · have hsR : s ∈ Ioo (0 : ℝ) R := ⟨hs.1, lt_trans hs.2 hr.2⟩
          simp [hs, hsR, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _)]
        · by_cases hsR : s ∈ Ioo (0 : ℝ) R <;> simp [hs, hsR]
    _ = ENNReal.ofReal (1 / β) * ∫⁻ s in Ioo (0 : ℝ) R, ∫⁻ r in Ioo (0 : ℝ) R,
          (Ioo (0 : ℝ) r).indicator
            (fun s ↦ ENNReal.ofReal (r ^ (-(1 + β)) * (g s ^ 2 * s ^ (1 - β)))) s := by
        rw [lintegral_lintegral_swap hmeas_rs]
    _ ≤ ENNReal.ofReal ((1 / β) ^ 2) *
          ∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal (g s ^ 2 * s ^ (1 - 2 * β)) := by
        rw [sq, ENNReal.ofReal_mul (by positivity), mul_assoc]
        refine mul_le_mul_right ?_ _
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
        have hinner_s : ∫⁻ r in Ioo (0 : ℝ) R,
              (Ioo (0 : ℝ) r).indicator
                (fun s' ↦ ENNReal.ofReal (r ^ (-(1 + β)) * (g s' ^ 2 * s' ^ (1 - β)))) s ≤
            ENNReal.ofReal (g s ^ 2 * s ^ (1 - β)) *
              ∫⁻ r in Ioi s, ENNReal.ofReal (r ^ (-(1 + β))) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_mono fun r ↦ ?_
          by_cases hr : r ∈ Ioo (0 : ℝ) R
          · by_cases hsr : s < r
            · have hs_nn : 0 ≤ g s ^ 2 * s ^ (1 - β) :=
                mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hs.1.le _)
              simp only [indicator_of_mem hr,
                indicator_of_mem (show s ∈ Ioo (0 : ℝ) r from ⟨hs.1, hsr⟩),
                indicator_of_mem (show r ∈ Ioi s from hsr)]
              rw [mul_comm (r ^ (-(1 + β))), ENNReal.ofReal_mul hs_nn]
            · simp [hr, hsr]
          · simp [hr]
        have hint_r : IntegrableOn (fun r : ℝ ↦ r ^ (-(1 + β))) (Ioi s) volume :=
          integrableOn_Ioi_rpow_of_lt (by linarith) hs.1
        have hval_r : ∫⁻ r in Ioi s, ENNReal.ofReal (r ^ (-(1 + β))) =
            ENNReal.ofReal ((1 / β) * s ^ (-β)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_r
              (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
                Real.rpow_nonneg (lt_trans hs.1 hr).le _),
            integral_Ioi_rpow_of_lt (by linarith) hs.1]
          congr 1
          have : -(1 + β) + 1 = -β := by ring
          rw [this]; field_simp
        refine hinner_s.trans_eq ?_
        have hs_nn : 0 ≤ g s ^ 2 * s ^ (1 - β) :=
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hs.1.le _)
        rw [hval_r, ← ENNReal.ofReal_mul hs_nn, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hsp : s ^ (1 - β) * s ^ (-β) = s ^ (1 - 2 * β) := by
          rw [← Real.rpow_add hs.1]; congr 1; ring
        calc g s ^ 2 * s ^ (1 - β) * (1 / β * s ^ (-β))
          _ = 1 / β * (g s ^ 2 * (s ^ (1 - β) * s ^ (-β))) := by ring
          _ = _ := by rw [hsp]

/-- Polar-coordinate identity for radial functions on `ball 0 R`:
`∫⁻ h in ball 0 R, F ‖h‖ = σ(S^{n-1}) * ∫⁻ r in Ioo 0 R, ofReal (r^(n-1)) * F r`. -/
theorem setLIntegral_ball_zero_radial [Nontrivial E] {R : ℝ}
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h in ball (0 : E) R, F ‖h‖ =
      (volume : Measure E).toSphere Set.univ *
        ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * F r := by
  have hmeas_ind : Measurable ((ball (0 : E) R).indicator (fun h : E ↦ F ‖h‖)) :=
    (hF.comp continuous_norm.measurable).indicator measurableSet_ball
  rw [← lintegral_indicator measurableSet_ball,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := (volume : Measure E)) hmeas_ind]
  have hinner (u : Metric.sphere (0 : E) 1) :
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) *
          (ball (0 : E) R).indicator (fun h : E ↦ F ‖h‖) (r • u.val) =
        ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * F r := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r ↦ ?_
    have hu : ‖u.val‖ = 1 := by simp
    by_cases hr0 : 0 < r
    · have hnorm : ‖r • u.val‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]
      by_cases hrR : r < R
      · have hmem : r • u.val ∈ ball (0 : E) R := by simp [hnorm, hrR]
        simp [mem_Ioi.mpr hr0, mem_Ioo.mpr ⟨hr0, hrR⟩, hmem, hnorm]
      · have hmem : r • u.val ∉ ball (0 : E) R := by simp [hnorm, hrR]
        have hno : r ∉ Ioo (0 : ℝ) R := fun h ↦ hrR h.2
        simp [mem_Ioi.mpr hr0, hno, hmem]
    · have hno1 : r ∉ Ioi (0 : ℝ) := hr0
      have hno2 : r ∉ Ioo (0 : ℝ) R := fun h ↦ hr0 h.1
      simp [hno1, hno2]
  simp_rw [hinner]
  rw [lintegral_const, mul_comm]

end QSpaceHardy

end MeasureTheory
