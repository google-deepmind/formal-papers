module

public import PaperLib.Dynamics.IntervalMap.RuellePerronFrobenius
public import Mathlib.Dynamics.Ergodic.Ergodic

import PaperLib.Dynamics.IntervalMap.BetaPotential
import PaperLib.Dynamics.IntervalMap.CorrelationDecay
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Dynamics.Ergodic.Extreme

/-!
# Ergodicity, ACIP Uniqueness, and Rényi–Parry Measure Coincidence

Right-continuity, left limits, and interior jump formulas for Parry's invariant density, RPF-based
ergodicity and uniqueness of Parry's absolutely continuous invariant probability measure for
Rényi–Parry $\beta$-transformations ($\beta > 1$), and the Huang–Wang measure coincidence theorem
characterizing when two non-integer bases $\alpha, \beta > 1$ share the same Parry measure.

## Main declarations

- `Dynamics.parryNormConst_pos_of_one_lt`, `Dynamics.unnormParryDensity_zero_eq`,
  `Dynamics.parryDensity_zero_eq`, `Dynamics.tendsto_unnormParryDensity_nhdsGT`,
  `Dynamics.tendsto_parryDensity_nhdsGT`.
- `Dynamics.unnormParryLeftLim`, `Dynamics.parryLeftLim`,
  `Dynamics.tendsto_unnormParryDensity_nhdsLT`, `Dynamics.tendsto_parryDensity_nhdsLT`,
  `Dynamics.parryJump`, `Dynamics.parryJump_eq_tsum`, `Dynamics.parryJump_nonneg`,
  `Dynamics.parryJump_pos_iff`.
- `Dynamics.eqOn_Ico_of_withDensity_eq_of_tendsto_nhdsGT`,
  `Dynamics.parryMeasure_eq_iff_eqOn_parryDensity`.
- `Dynamics.IsPiecewiseMonotoneWith.ergodic_withDensity_of_eigenpair`,
  `Dynamics.ergodic_restrictIcoMap_betaMap`, `Dynamics.ergodic_betaMap_parryMeasure`,
  `Dynamics.eq_parryMeasure_of_measurePreserving_ac`,
  `Dynamics.measurePreserving_and_ac_iff_eq_parryMeasure`,
  `Dynamics.parryMeasure_eq_volume_restrict_iff`.
- `Dynamics.parryMeasure_eq_iff_of_lt`, `Dynamics.parryMeasure_eq_iff_of_ne`,
  `Dynamics.parryMeasure_eq_iff_of_not_nat`, `Dynamics.parryMeasure_ne_of_rat_of_ne`,
  `Dynamics.parryMeasure_goldenRatio_eq`.

## References

* Karma Dajani, Niels Langeveld, *Coincidence of invariant measure for the alternate base
  transformations*, arXiv:2603.12877 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open PaperLib.Dynamics PaperLib.Analysis.BoundedVariation

private abbrev Ico01 := Set.Ico (0 : ℝ) 1

private abbrev BV01 := BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ

/-! ### Section 1: Right-Continuity, Left Limits, and Jump API for Parry's Density -/

section ParryDensityJumps

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-- For $\beta > 1$, the Parry normalization constant `parryNormConst β` is strictly positive. -/
theorem parryNormConst_pos_of_one_lt {β : ℝ} (hβ : 1 < β) : 0 < parryNormConst β :=
  zero_lt_one.trans_le (one_le_parryNormConst hβ)

/-- At $x = 0$ ($\beta > 1$), `unnormParryDensity β 0 = β / (β - 1)`. -/
theorem unnormParryDensity_zero_eq {β : ℝ} (hβ : 1 < β) :
    unnormParryDensity β 0 = β / (β - 1) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [unnormParryDensity_def, show (fun n : ℕ ↦ (1 / β) ^ n *
      (if (0 : ℝ) < upperBetaOrbit β n then 1 else 0)) = fun n ↦ (1 / β) ^ n from
    funext fun n ↦ by simp [upperBetaOrbit_pos hβ0 n],
    tsum_geometric_of_lt_one (by positivity) ((div_lt_one hβ0).mpr hβ)]
  field_simp [hβ0.ne', (sub_pos.mpr hβ).ne']

/-- At $x = 0$ ($\beta > 1$), `parryDensity β 0 = β / ((β - 1) * parryNormConst β)`. -/
theorem parryDensity_zero_eq {β : ℝ} (hβ : 1 < β) :
    parryDensity β 0 = β / ((β - 1) * parryNormConst β) := by
  rw [parryDensity_def, unnormParryDensity_zero_eq hβ, div_div]

private lemma summable_inv_beta_pow {β : ℝ} (hβ : 1 < β) :
    Summable (fun n : ℕ ↦ (1 / β) ^ n) :=
  summable_geometric_of_lt_one (by positivity) ((div_lt_one (zero_lt_one.trans hβ)).mpr hβ)

/-- For $\beta > 1$, `unnormParryDensity β` is right-continuous at every $x \in \mathbb{R}$. -/
theorem tendsto_unnormParryDensity_nhdsGT {β : ℝ} (hβ : 1 < β) (x : ℝ) :
    Filter.Tendsto (unnormParryDensity β) (nhdsWithin x (Set.Ioi x))
      (nhds (unnormParryDensity β x)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [show unnormParryDensity β =
      fun y ↦ ∑' n : ℕ, (1 / β) ^ n * (if y < upperBetaOrbit β n then 1 else 0) from
    funext (unnormParryDensity_def β)]
  refine tendsto_tsum_of_dominated_convergence (summable_inv_beta_pow hβ) (fun n ↦ ?_)
    (Eventually.of_forall fun y n ↦ ?_)
  · by_cases hlt : x < upperBetaOrbit β n
    · refine tendsto_const_nhds.congr' (mem_of_superset (Ioo_mem_nhdsGT hlt) fun y hy ↦ ?_)
      simp [hlt, hy.2]
    · refine tendsto_const_nhds.congr' (mem_of_superset self_mem_nhdsWithin fun y hy ↦ ?_)
      simp [hlt, not_lt.mpr ((not_lt.mp hlt).trans hy.le)]
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (by split_ifs <;> norm_num))]
    exact mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num)

/-- For $\beta > 1$, `parryDensity β` is right-continuous at every $x \in \mathbb{R}$. -/
theorem tendsto_parryDensity_nhdsGT {β : ℝ} (hβ : 1 < β) (x : ℝ) :
    Filter.Tendsto (parryDensity β) (nhdsWithin x (Set.Ioi x)) (nhds (parryDensity β x)) := by
  rw [show parryDensity β = fun y ↦ unnormParryDensity β y / parryNormConst β from
    funext (parryDensity_def β)]
  exact (tendsto_unnormParryDensity_nhdsGT hβ x).div_const (parryNormConst β)

/-- Left limit $\sum_{n=0}^\infty \beta^{-n} \mathbf{1}_{x \le b_n(\beta)}$ of Parry's unnormalized
density. -/
noncomputable def unnormParryLeftLim (β x : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / β) ^ n * (if x ≤ upperBetaOrbit β n then 1 else 0)

lemma unnormParryLeftLim_def (β x : ℝ) :
    unnormParryLeftLim β x =
      ∑' n : ℕ, (1 / β) ^ n * (if x ≤ upperBetaOrbit β n then 1 else 0) := rfl

/-- Left limit `unnormParryLeftLim β x / parryNormConst β` of Parry's normalized density. -/
noncomputable def parryLeftLim (β x : ℝ) : ℝ :=
  unnormParryLeftLim β x / parryNormConst β

lemma parryLeftLim_def (β x : ℝ) :
    parryLeftLim β x = unnormParryLeftLim β x / parryNormConst β := rfl

private lemma summable_unnormParryLeftLim_term {β : ℝ} (hβ : 1 < β) (x : ℝ) :
    Summable (fun n : ℕ ↦ (1 / β) ^ n * (if x ≤ upperBetaOrbit β n then 1 else 0)) :=
  .of_nonneg_of_le
    (fun _ ↦ mul_nonneg (by positivity) (by split_ifs <;> norm_num))
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num))
    (summable_inv_beta_pow hβ)

/-- For $\beta > 1$ and $x > 0$, `unnormParryDensity β` has left limit `unnormParryLeftLim β x` at
$x$. -/
theorem tendsto_unnormParryDensity_nhdsLT {β : ℝ} (hβ : 1 < β) {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (unnormParryDensity β) (nhdsWithin x (Set.Iio x))
      (nhds (unnormParryLeftLim β x)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [show unnormParryDensity β =
      fun y ↦ ∑' n : ℕ, (1 / β) ^ n * (if y < upperBetaOrbit β n then 1 else 0) from
    funext (unnormParryDensity_def β), unnormParryLeftLim_def β x]
  refine tendsto_tsum_of_dominated_convergence (summable_inv_beta_pow hβ) (fun n ↦ ?_)
    (Eventually.of_forall fun y n ↦ ?_)
  · by_cases hle : x ≤ upperBetaOrbit β n
    · refine tendsto_const_nhds.congr' (mem_of_superset (Ioo_mem_nhdsLT hx) fun y hy ↦ ?_)
      simp [hle, hy.2.trans_le hle]
    · refine tendsto_const_nhds.congr'
        (mem_of_superset (Ioo_mem_nhdsLT (not_le.mp hle)) fun y hy ↦ ?_)
      simp [hle, not_lt.mpr hy.1.le]
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (by split_ifs <;> norm_num))]
    exact mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num)

/-- For $\beta > 1$ and $x > 0$, `parryDensity β` has left limit `parryLeftLim β x` at $x$. -/
theorem tendsto_parryDensity_nhdsLT {β : ℝ} (hβ : 1 < β) {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (parryDensity β) (nhdsWithin x (Set.Iio x)) (nhds (parryLeftLim β x)) := by
  rw [show parryDensity β = fun y ↦ unnormParryDensity β y / parryNormConst β from
    funext (parryDensity_def β), parryLeftLim_def β x]
  exact (tendsto_unnormParryDensity_nhdsLT hβ hx).div_const (parryNormConst β)

/-- Downward jump `parryLeftLim β x - parryDensity β x` of Parry's normalized density at $x$. -/
noncomputable def parryJump (β x : ℝ) : ℝ := parryLeftLim β x - parryDensity β x

lemma parryJump_def (β x : ℝ) : parryJump β x = parryLeftLim β x - parryDensity β x := rfl

private lemma summable_parryJump_term {β : ℝ} (hβ : 1 < β) (x : ℝ) :
    Summable (fun n : ℕ ↦ (1 / β) ^ n * (if upperBetaOrbit β n = x then 1 else 0)) :=
  .of_nonneg_of_le
    (fun _ ↦ mul_nonneg (by positivity) (by split_ifs <;> norm_num))
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num))
    (summable_inv_beta_pow hβ)

/-- Series representation of `parryJump β x` for $\beta > 1$. -/
theorem parryJump_eq_tsum {β : ℝ} (hβ : 1 < β) (x : ℝ) :
    parryJump β x =
      (parryNormConst β)⁻¹ * ∑' n : ℕ, (1 / β) ^ n * (if upperBetaOrbit β n = x then 1 else 0) := by
  rw [parryJump_def, parryLeftLim_def, parryDensity_def, ← sub_div, div_eq_inv_mul,
    unnormParryLeftLim_def, unnormParryDensity_def,
    ← (summable_unnormParryLeftLim_term hβ x).tsum_sub (summable_unnormParryDensity_term hβ x)]
  congr 1; refine tsum_congr fun n ↦ ?_; rw [← mul_sub]; congr 1
  rcases lt_trichotomy x (upperBetaOrbit β n) with hlt | rfl | hgt
  · simp [hlt, hlt.le, hlt.ne']
  · simp
  · simp [not_le.mpr hgt, not_lt.mpr hgt.le, hgt.ne]

/-- For $\beta > 1$, `parryJump β x` is nonnegative at every $x \in \mathbb{R}$. -/
theorem parryJump_nonneg {β : ℝ} (hβ : 1 < β) (x : ℝ) : 0 ≤ parryJump β x := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [parryJump_eq_tsum hβ x]
  exact mul_nonneg (inv_nonneg.mpr (parryNormConst_pos_of_one_lt hβ).le)
    (tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (by split_ifs <;> norm_num))

/-- At any interior point $x \in (0, 1)$ ($\beta > 1$), `parryJump β x > 0` if and only if $x$
lies in the upper orbit `upperBetaOrbit β`. -/
@[simp, grind =]
theorem parryJump_pos_iff {β : ℝ} (hβ : 1 < β) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    0 < parryJump β x ↔ ∃ n : ℕ, upperBetaOrbit β n = x := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hZ : 0 < (parryNormConst β)⁻¹ := inv_pos.mpr (parryNormConst_pos_of_one_lt hβ)
  have hsum := summable_parryJump_term hβ x
  have h0_ne : upperBetaOrbit β 0 ≠ x := by rw [upperBetaOrbit_zero]; exact hx.2.ne'
  rw [parryJump_eq_tsum hβ x, mul_pos_iff_of_pos_left hZ, hsum.tsum_eq_zero_add,
    ite_eq_right_iff.mpr (fun h ↦ (h0_ne h).elim), mul_zero, zero_add]
  have hsum1 : Summable (fun n : ℕ ↦
      (1 / β) ^ (n + 1) * (if upperBetaOrbit β (n + 1) = x then 1 else 0)) :=
    hsum.comp_injective (add_left_injective 1)
  refine ⟨fun hpos ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno
    have hzero : (∑' n : ℕ,
        (1 / β) ^ (n + 1) * (if upperBetaOrbit β (n + 1) = x then (1 : ℝ) else 0)) = 0 := by
      rw [show (fun n : ℕ ↦ (1 / β) ^ (n + 1) *
          (if upperBetaOrbit β (n + 1) = x then (1 : ℝ) else 0)) = fun _ ↦ 0 from
        funext fun n ↦ by simp only [hno (n + 1), ↓reduceIte, mul_zero], tsum_zero]
    linarith
  · rcases n with _ | m
    · exact absurd hn h0_ne
    · have hle := hsum1.le_tsum m (fun k _ ↦
        mul_nonneg (by positivity) (by split_ifs <;> norm_num))
      rw [show (1 / β) ^ (m + 1) * (if upperBetaOrbit β (m + 1) = x then (1 : ℝ) else 0) =
          (1 / β) ^ (m + 1) by simp only [hn, ↓reduceIte, mul_one]] at hle
      exact lt_of_lt_of_le (by positivity) hle

/-- Two nonnegative right-continuous Lebesgue-integrable densities on $[0, 1)$ defining the same
weighted measure on $[0, 1)$ coincide everywhere on $[0, 1)$. -/
theorem eqOn_Ico_of_withDensity_eq_of_tendsto_nhdsGT {f g : ℝ → ℝ}
    (hf_nn : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ f x)
    (hg_nn : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ g x)
    (hf_int : MeasureTheory.IntegrableOn f (Set.Ico 0 1) MeasureTheory.volume)
    (hg_int : MeasureTheory.IntegrableOn g (Set.Ico 0 1) MeasureTheory.volume)
    (hf_rc : ∀ x ∈ Set.Ico (0 : ℝ) 1, Filter.Tendsto f (nhdsWithin x (Set.Ioi x)) (nhds (f x)))
    (hg_rc : ∀ x ∈ Set.Ico (0 : ℝ) 1, Filter.Tendsto g (nhdsWithin x (Set.Ioi x)) (nhds (g x)))
    (heq : (MeasureTheory.volume.restrict (Set.Ico 0 1)).withDensity
        (fun x ↦ ENNReal.ofReal (f x)) =
      (MeasureTheory.volume.restrict (Set.Ico 0 1)).withDensity (fun x ↦ ENNReal.ofReal (g x))) :
    Set.EqOn f g (Set.Ico 0 1) := by
  intro x hx
  suffices habs : |f x - g x| ≤ 0 from sub_eq_zero.mp (abs_nonpos_iff.mp habs)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hrc : Tendsto (fun y ↦ (f y - g y) - (f x - g x)) (nhdsWithin x (Ioi x)) (nhds 0) := by
    simpa [sub_self] using ((hf_rc x hx).sub (hg_rc x hx)).sub_const (f x - g x)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hrc ε hε
  set δ : ℝ := min δ₁ (1 - x)
  have hδ : 0 < δ := lt_min hδ₁ (sub_pos.mpr hx.2)
  set J : Set ℝ := Ioo x (x + δ)
  have hJ_sub : J ⊆ Ico 0 1 := fun y hy ↦
    ⟨hx.1.trans hy.1.le, hy.2.trans_le (by linarith [min_le_right δ₁ (1 - x)])⟩
  have hfJ_int : IntegrableOn f J volume := hf_int.mono_set hJ_sub
  have hgJ_int : IntegrableOn g J volume := hg_int.mono_set hJ_sub
  have hm_eq := congr_arg (fun μ : Measure ℝ ↦ μ J) heq
  rw [withDensity_apply _ measurableSet_Ioo, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hJ_sub,
    ← ofReal_integral_eq_lintegral_ofReal hfJ_int
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ hf_nn y (hJ_sub hy)),
    ← ofReal_integral_eq_lintegral_ofReal hgJ_int
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ hg_nn y (hJ_sub hy))] at hm_eq
  have hint_eq : ∫ y in J, f y = ∫ y in J, g y := by
    have htr := congr_arg ENNReal.toReal hm_eq
    rwa [ENNReal.toReal_ofReal
        (setIntegral_nonneg measurableSet_Ioo fun y hy ↦ hf_nn y (hJ_sub hy)),
      ENNReal.toReal_ofReal
        (setIntegral_nonneg measurableSet_Ioo fun y hy ↦ hg_nn y (hJ_sub hy))] at htr
  have hvolJ : volume.real J = δ := by simp [J, Real.volume_real_Ioo, hδ.le]
  have hJ_fin : volume J < ∞ := by simp [J]
  have hconstJ : IntegrableOn (fun _ : ℝ ↦ f x - g x) J volume :=
    integrableOn_const (hs := hJ_fin.ne)
  have hfgJ : IntegrableOn (fun y ↦ f y - g y) J volume := hfJ_int.sub hgJ_int
  have hdiff_eq : δ * (f x - g x) = ∫ y in J, ((f x - g x) - (f y - g y)) := by
    rw [integral_sub hconstJ hfgJ, setIntegral_const, smul_eq_mul, hvolJ,
      integral_sub hfJ_int hgJ_int, hint_eq, sub_self, sub_zero]
  have hpt_le : ∀ y ∈ J, |(f x - g x) - (f y - g y)| ≤ ε := fun y hy ↦ by
    have hlt := hball hy.1 (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      exact (by linarith [hy.2] : y - x < δ).trans_le (min_le_left _ _))
    rw [Real.dist_eq, sub_zero, abs_sub_comm] at hlt; exact hlt.le
  have hmul_le : δ * |f x - g x| ≤ δ * ε := by
    calc δ * |f x - g x| = |δ * (f x - g x)| := by rw [abs_mul, abs_of_pos hδ]
      _ = |∫ y in J, ((f x - g x) - (f y - g y))| := by rw [hdiff_eq]
      _ ≤ ∫ y in J, |(f x - g x) - (f y - g y)| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in J, ε := setIntegral_mono_on (hconstJ.sub (hfJ_int.sub hgJ_int)).abs
            (integrableOn_const (hs := hJ_fin.ne)) measurableSet_Ioo hpt_le
      _ = δ * ε := by rw [setIntegral_const, smul_eq_mul, hvolJ]
  exact le_of_mul_le_mul_left hmul_le hδ

/-- For $\alpha, \beta > 1$, `parryMeasure α = parryMeasure β` if and only if `parryDensity α` and
`parryDensity β` agree everywhere on $[0, 1)$. -/
theorem parryMeasure_eq_iff_eqOn_parryDensity {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    parryMeasure α = parryMeasure β ↔ Set.EqOn (parryDensity α) (parryDensity β) (Set.Ico 0 1) := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [parryMeasure_def, parryMeasure_def] at heq
    exact eqOn_Ico_of_withDensity_eq_of_tendsto_nhdsGT
      (fun _ hx ↦ (parryDensity_pos_of_mem_Ico hα hx).le)
      (fun _ hx ↦ (parryDensity_pos_of_mem_Ico hβ hx).le)
      (integrableOn_parryDensity_Ico hα) (integrableOn_parryDensity_Ico hβ)
      (fun x _ ↦ tendsto_parryDensity_nhdsGT hα x)
      (fun x _ ↦ tendsto_parryDensity_nhdsGT hβ x) heq
  · rw [parryMeasure_def, parryMeasure_def]
    exact withDensity_congr_ae
      ((ae_restrict_mem measurableSet_Ico).mono fun x hx ↦ by dsimp only; rw [heq hx])

end ParryDensityJumps

/-! ### Section 2: Ergodicity and ACIP Uniqueness of Parry's Measure -/

section ParryErgodicityAndUniqueness

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

private lemma measure_eq_of_forall_bv_integral_eq {μ₁ μ₂ : Measure Ico01}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ f : BV01, ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂) : μ₁ = μ₂ := by
  have hlift : liftIcoMeasure μ₁ = liftIcoMeasure μ₂ := by
    have _ := isProbabilityMeasure_liftIcoMeasure_iff.mpr (inferInstance : IsProbabilityMeasure μ₁)
    have _ := isProbabilityMeasure_liftIcoMeasure_iff.mpr (inferInstance : IsProbabilityMeasure μ₂)
    refine Measure.ext_of_Iic _ _ fun t ↦ ?_
    let χ : Ico01 → ℝ := (Subtype.val ⁻¹' Iic t).indicator 1
    have hanti : Antitone χ := fun x y hxy ↦ by
      dsimp only [χ]; by_cases hy : y ∈ Subtype.val ⁻¹' Iic t
      · simp [hy, show x ∈ Subtype.val ⁻¹' Iic t from le_trans (Subtype.coe_le_coe.mpr hxy) hy]
      · rw [indicator_of_notMem hy]; by_cases hx : x ∈ Subtype.val ⁻¹' Iic t <;> simp [hx]
    have hχ_mem : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
      dsimp only [χ]; by_cases hx : x ∈ Subtype.val ⁻¹' Iic t <;> simp [hx]
    have hbv : BoundedVariationOn χ univ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_)
      have hstep : ∀ i ∈ Finset.range n,
          edist (χ (u (i + 1))) (χ (u i)) = ENNReal.ofReal (χ (u i) - χ (u (i + 1))) :=
        fun i _ ↦ by
          rw [edist_dist, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (hanti (hu (Nat.le_succ i))))]
      rw [Finset.sum_congr rfl hstep, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        sub_nonneg.mpr (hanti (hu (Nat.le_succ i))), Finset.sum_range_sub' (fun i ↦ χ (u i)),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [(hχ_mem (u 0)).2, (hχ_mem (u n)).1])
    have heq := h ⟨χ, hbv⟩
    change ∫ x, (Subtype.val ⁻¹' Iic t).indicator (1 : Ico01 → ℝ) x ∂μ₁ =
      ∫ x, (Subtype.val ⁻¹' Iic t).indicator (1 : Ico01 → ℝ) x ∂μ₂ at heq
    rw [integral_indicator_one (measurableSet_Iic.preimage measurable_subtypeVal),
      integral_indicator_one (measurableSet_Iic.preimage measurable_subtypeVal),
      Measure.real, Measure.real] at heq
    rw [liftIcoMeasure_apply _ measurableSet_Iic, liftIcoMeasure_apply _ measurableSet_Iic]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).mp heq
  rw [← restrictIcoMeasure_liftIcoMeasure μ₁, ← restrictIcoMeasure_liftIcoMeasure μ₂, hlift]

/-- **Ergodicity from an RPF eigenpair on $BV([0, 1))$**: under the exact hypotheses of
`IsPiecewiseMonotoneWith.bv_l1_correlation_decay_of_eigenpair`, the equilibrium probability measure
`ν.withDensity (fun x ↦ ENNReal.ofReal (h x))` is ergodic for `restrictIcoMap T`. -/
theorem IsPiecewiseMonotoneWith.ergodic_withDensity_of_eigenpair
    {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} (hd : IsPiecewiseMonotoneWith T b)
    {φ : ℝ → ℝ} (hφ_bv : BoundedVariationOn φ (Set.Ico (0 : ℝ) 1))
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure (Set.Ico (0 : ℝ) 1)} [IsProbabilityMeasure ν]
    (hν_conf : ∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Set.Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ w x.val ∂ν =
        lam * ∫ x : Set.Ico (0 : ℝ) 1, w x.val ∂ν)
    {h : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ} {a : ℝ} (ha : 0 < a) (ha_le : ∀ x, a ≤ h x)
    (hνh : ∫ x, h x ∂ν = 1)
    (hpt_h : ∀ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ (extendIco h) x.val = lam * h x)
    {C₀ ρ : ℝ} (hC₀ : 0 < C₀) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hgap : ∀ (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (n : ℕ),
      ‖((lam⁻¹ • intervalTransferCLM hd hφ_bv) ^ n) w - (∫ y, w y ∂ν) • h‖ ≤
        C₀ * ρ ^ n * ‖w‖) :
    Ergodic (restrictIcoMap T) (ν.withDensity fun x ↦ ENNReal.ofReal (h x)) := by
  set m := ν.withDensity fun x ↦ ENNReal.ofReal (h x)
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ (ha.trans_le (ha_le x)).le
  have hm_prob : IsProbabilityMeasure m := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_boundedVariationFun h)
        (Eventually.of_forall hh_nn),
      hνh, ENNReal.ofReal_one]⟩
  obtain ⟨_, hm_mp, hdec⟩ := hd.bv_l1_correlation_decay_of_eigenpair hφ_bv hlam hν_conf ha ha_le
    hνh hpt_h hC₀ hρ hgap
  refine Ergodic.of_preimage_eq hm_mp fun s hs hfs ↦ eventuallyEmptyOrUniv_iff'.mpr ?_
  by_cases hs0 : m s = 0
  · exact Or.inl (ae_eq_empty.mpr hs0)
  · refine Or.inr (ae_eq_univ.mpr ?_)
    have hit_pre : ∀ n : ℕ, (restrictIcoMap T)^[n] ⁻¹' s = s := fun n ↦
      Nat.recOn n rfl fun k ih ↦ by rw [Function.iterate_succ, Set.preimage_comp, ih, hfs]
    let g : Ico01 → ℝ := s.indicator 1
    have hg_int : Integrable g m := Integrable.of_bound
      (measurable_const.indicator hs).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by dsimp only [g]; by_cases hx : x ∈ s <;> simp [hx])
    have hg_comp : ∀ (n : ℕ) (x : Ico01), g ((restrictIcoMap T)^[n] x) = g x := fun n x ↦ by
      dsimp only [g]; by_cases hx : x ∈ s
      · simp [hx, show (restrictIcoMap T)^[n] x ∈ s by rwa [← mem_preimage, hit_pre n]]
      · simp [hx, show (restrictIcoMap T)^[n] x ∉ s by rwa [← mem_preimage, hit_pre n]]
    have hprod : ∀ u : BV01, ∫ x, u x * g x ∂m = (∫ x, u x ∂m) * m.real s := fun u ↦ by
      have hbd : ∀ n : ℕ, |∫ x, u x * g x ∂m - (∫ x, u x ∂m) * m.real s| ≤
          ((C₀ * ‖h‖ * a⁻¹) * ‖u‖ * ∫ x, |g x| ∂m) * ρ ^ n := fun n ↦ by
        have hn := hdec u g hg_int n
        change |∫ x, u x * g ((restrictIcoMap T)^[n] x) ∂m - (∫ x, u x ∂m) * (∫ x, g x ∂m)| ≤
          (C₀ * ‖h‖ * a⁻¹) * ρ ^ n * ‖u‖ * ∫ x, |g x| ∂m at hn
        simp_rw [hg_comp n] at hn; rw [integral_indicator_one hs] at hn; exact hn.trans_eq (by ring)
      have htend : Tendsto (fun n : ℕ ↦ ((C₀ * ‖h‖ * a⁻¹) * ‖u‖ * ∫ x, |g x| ∂m) * ρ ^ n)
          atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto htend (Eventually.of_forall hbd)))
    let μ₁ : Measure Ico01 := (m s)⁻¹ • m.restrict s
    have hms_top : m s ≠ ∞ := measure_ne_top m s
    have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨by
      change (m s)⁻¹ * (m.restrict s) univ = 1
      rw [Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hs0 hms_top]⟩
    have hp_pos : 0 < m.real s := ENNReal.toReal_pos hs0 hms_top
    have hμ₁_eq_m : μ₁ = m := measure_eq_of_forall_bv_integral_eq fun u ↦ by
      change ∫ x, u x ∂((m s)⁻¹ • m.restrict s) = ∫ x, u x ∂m
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← integral_indicator hs,
        show (fun x : Ico01 ↦ s.indicator u x) = fun x ↦ u x * g x from funext fun x ↦ by
          dsimp only [g]; by_cases hx : x ∈ s <;> simp [hx], hprod u, ← Measure.real_def]
      field_simp [hp_pos.ne']
    rw [← hμ₁_eq_m]; change (m s)⁻¹ * (m.restrict s) sᶜ = 0
    rw [Measure.restrict_apply hs.compl, compl_inter_self, measure_empty, mul_zero]

private lemma liftIcoMeasure_restrictIcoMeasure_volume' :
    liftIcoMeasure (restrictIcoMeasure (volume : Measure ℝ)) =
      (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1) := by
  ext A hA
  rw [liftIcoMeasure_apply _ hA, restrictIcoMeasure_apply _ (hA.preimage measurable_subtypeVal),
    Subtype.image_preimage_coe, Measure.restrict_apply hA, inter_comm]

private lemma restrictIcoMeasure_volume_beta_conformal {β : ℝ} (hβ : 0 < β) :
    ∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Ico01, intervalTransferOp (betaMap β) 0 w x.val
          ∂(restrictIcoMeasure (volume : Measure ℝ)) =
        β * ∫ x : Ico01, w x.val ∂(restrictIcoMeasure (volume : Measure ℝ)) := by
  rintro w hw ⟨C, hC⟩
  have hw_int : IntegrableOn w (Ico (0 : ℝ) 1) volume :=
    Integrable.of_bound hw.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Ico).mpr (Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hC x hx))
  have hL_meas : Measurable (intervalTransferOp (betaMap β) 0 w) :=
    (isPiecewiseMonotoneWith_betaMap hβ).measurable_intervalTransferOp measurable_const hw
  rw [← integral_liftIcoMeasure (hL_meas.indicator measurableSet_Ico),
    ← integral_liftIcoMeasure (hw.indicator measurableSet_Ico),
    liftIcoMeasure_restrictIcoMeasure_volume',
    setIntegral_congr_fun measurableSet_Ico (g := fun x ↦
      ∑ᶠ y ∈ {y ∈ Ico (0 : ℝ) 1 | betaMap β y = x}, w y) fun x _ ↦ by
      rw [intervalTransferOp_def]
      exact finsum_mem_congr rfl fun _ _ ↦ by change Real.exp 0 * w _ = w _; simp]
  exact setIntegral_betaTransferSum_one_weight hβ hw_int

private lemma potentialTopRate_lt_transferVolRate_betaMap_zero {β : ℝ} (hβ : 1 < β) :
    potentialTopRate (betaMap β) 0 < transferVolRate (betaMap β) 0 ∧
      transferVolRate (betaMap β) 0 = β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hd := isPiecewiseMonotoneWith_betaMap hβ0
  have hne : (Ico (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_lt_one⟩
  have htop : potentialTopRate (betaMap β) 0 = 1 := by
    simp [potentialTopRate_def, show ∀ n, potentialTopGrowth (betaMap β) 0 n = 1 from
      fun _ ↦ by simp [potentialTopGrowth_def, hne]]
  have hvol_n : ∀ n : ℕ, transferVolGrowth (betaMap β) 0 n = β ^ n := fun n ↦ by
    rw [transferVolGrowth_def, ← setIntegral_betaTransferSum_zero hβ0 n]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
    rw [hd.iterate_intervalTransferOp 0 1 n hx, betaTransferSum_def]
    exact finsum_mem_congr rfl fun _ _ ↦ by simp
  have hvol : transferVolRate (betaMap β) 0 = β := by
    rw [transferVolRate_def]
    exact (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [hvol_n n, ← Real.rpow_natCast, ← Real.rpow_mul hβ0.le,
        mul_inv_cancel₀ hn'.ne', Real.rpow_one]⟩)).limsup_eq
  exact ⟨by linarith, hvol⟩

private lemma intervalTransferOp_betaMap_parryDensity {β : ℝ} (hβ : 1 < β) (x : Ico01) :
    intervalTransferOp (betaMap β) 0 (fun y ↦ if y ∈ Ico (0 : ℝ) 1 then parryDensity β y else 0)
      x.val = β * parryDensity β x.val := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  let P : Fin (Nat.ceil β) → Set ℝ := fun k ↦ {y ∈ betaBranch β k.val | betaMap β y = x.val}
  have hunion : {y ∈ Ico (0 : ℝ) 1 | betaMap β y = x.val} = ⋃ k, P k := by
    ext y; simp only [P, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨hyI, hyx⟩ ↦ let ⟨k, hk⟩ := mem_iUnion.mp ((iUnion_fin_betaBranch hβ0) ▸ hyI)
        ⟨k, hk, hyx⟩, fun ⟨k, hk, hyx⟩ ↦ ⟨betaBranch_subset_Ico β k.val hk, hyx⟩⟩
  rw [intervalTransferOp_def, hunion,
    finsum_mem_iUnion (t := P)
      (fun _ _ hne ↦ (pairwise_disjoint_betaBranch β (Fin.val_ne_of_ne hne)).mono
        (fun _ h ↦ h.1) (fun _ h ↦ h.1))
      (fun k ↦ (finite_preimage_iterate_betaMap hβ0 1 x.val).subset
        fun _ hy ↦ ⟨betaBranch_subset_Ico β k.val hy.1, hy.2⟩),
    finsum_eq_sum_of_fintype, ← perronFrobenius_parryDensity hβ x.property, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hlt : (x.val + (k.val : ℝ)) / β < 1
  · have hyBr : (x.val + (k.val : ℝ)) / β ∈ betaBranch β k.val := by
      rw [betaBranch_of_pos hβ0]
      exact ⟨div_le_div_of_nonneg_right (by linarith [x.property.1]) hβ0.le,
        lt_min (div_lt_div_of_pos_right (by linarith [x.property.2]) hβ0) hlt⟩
    have hymap : betaMap β ((x.val + (k.val : ℝ)) / β) = x.val := by
      rw [betaMap_eq_on_betaBranch β k.val hyBr, mul_div_cancel₀ _ hβ0.ne']; ring
    have hPk : P k = {(x.val + (k.val : ℝ)) / β} := by
      ext y; simp only [P, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun hy ↦ (bijOn_betaMap_betaBranch hβ0 k.val).injOn hy.1 hyBr (hy.2.trans hymap.symm),
        fun hy ↦ hy ▸ ⟨hyBr, hymap⟩⟩
    have hyIco : (x.val + (k.val : ℝ)) / β ∈ Ico (0 : ℝ) 1 := betaBranch_subset_Ico β k.val hyBr
    rw [hPk, finsum_mem_singleton]; simp only [hyIco, hlt, ↓reduceIte]
    change Real.exp 0 * parryDensity β ((x.val + (k.val : ℝ)) / β) = _
    rw [Real.exp_zero, one_mul, ← mul_assoc, mul_one_div_cancel hβ0.ne', one_mul]
  · have hPk : P k = ∅ := by
      ext y; simp only [P, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hyBr hyx
      have hy_eq : (x.val + (k.val : ℝ)) / β = y := by
        rw [← hyx, betaMap_eq_on_betaBranch β k.val hyBr]; field_simp [hβ0.ne']; ring
      exact hlt (hy_eq.symm ▸ (betaBranch_subset_Ico β k.val hyBr).2)
    rw [hPk, finsum_mem_empty]; simp [hlt]

/-- For every $\beta > 1$, the subspace restriction `restrictIcoMeasure (parryMeasure β)` is
ergodic for `restrictIcoMap (betaMap β)` on `Set.Ico (0 : ℝ) 1`. -/
theorem ergodic_restrictIcoMap_betaMap {β : ℝ} (hβ : 1 < β) :
    Ergodic (restrictIcoMap (betaMap β)) (restrictIcoMeasure (parryMeasure β)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hd := isPiecewiseMonotoneWith_betaMap hβ0
  let leb := restrictIcoMeasure (volume : Measure ℝ)
  have _ : IsProbabilityMeasure leb := isProbabilityMeasure_restrictIcoMeasure_volume
  have hbv0 : BoundedVariationOn (0 : ℝ → ℝ) (Ico (0 : ℝ) 1) := by
    rw [BoundedVariationOn, eVariationOn.constant_on (subsingleton_of_forall_eq 0
      (by rintro _ ⟨_, _, rfl⟩; rfl))]
    exact ENNReal.zero_ne_top
  obtain ⟨hgap_rate, hvol_rate⟩ := potentialTopRate_lt_transferVolRate_betaMap_zero hβ
  let h_parry : BV01 := ⟨fun x : Ico01 ↦ parryDensity β x.val, by
    rw [BoundedVariationOn, eVariationOn_subtype_eq]
    exact boundedVariationOn_parryDensity_Ico hβ⟩
  have hpt_parry : ∀ x : Ico01,
      intervalTransferOp (betaMap β) 0 (extendIco h_parry) x.val = β * h_parry x := fun x ↦ by
    rw [intervalTransferOp_congr_Ico
      (w₂ := fun y ↦ if y ∈ Ico (0 : ℝ) 1 then parryDensity β y else 0)
      (fun _ _ ↦ rfl) (fun y hy ↦ by simp [h_parry, hy]) x.val]
    exact intervalTransferOp_betaMap_parryDensity hβ x
  have hCLM_parry : intervalTransferCLM hd hbv0 h_parry = β • h_parry := by
    ext x; rw [intervalTransferCLM_apply_eq_of_eqOn hd hbv0 h_parry (extendIco_coe h_parry) x,
      hpt_parry x, BoundedVariationFun.smul_apply, smul_eq_mul]
  have hleb_parry : ∫ x, h_parry x ∂leb = 1 := by
    change ∫ x : Ico01, parryDensity β x.val ∂leb = 1
    rw [← integral_liftIcoMeasure
        ((antitone_parryDensity hβ).measurable.indicator measurableSet_Ico),
      liftIcoMeasure_restrictIcoMeasure_volume', setIntegral_parryDensity_Ico hβ]
  have hleb_conf := restrictIcoMeasure_volume_beta_conformal hβ0
  have hleb_cons : ∀ (n : ℕ) (w : BV01),
      ∫ x, ((β⁻¹ • intervalTransferCLM hd hbv0) ^ n) w x ∂leb = ∫ x, w x ∂leb := by
    intro n w; induction n generalizing w with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']; set u : BV01 := ((β⁻¹ • intervalTransferCLM hd hbv0) ^ k) w
      have hconf := hleb_conf (extendIco u)
        (measurable_extendIco (measurable_boundedVariationFun u))
        ⟨u.supNorm, fun x hx ↦ by
          rw [extendIco_of_mem _ hx]
          simpa [Real.norm_eq_abs] using u.norm_apply_le_supNorm ⟨x, hx⟩⟩
      rw [integral_congr_ae (Eventually.of_forall fun x ↦ extendIco_coe (u : Ico01 → ℝ) x)] at hconf
      change ∫ x, ((β⁻¹ • intervalTransferCLM hd hbv0) u) x ∂leb = ∫ x, w x ∂leb
      have hstep : ∫ x, ((β⁻¹ • intervalTransferCLM hd hbv0) u) x ∂leb =
          β⁻¹ * ∫ x, intervalTransferOp (betaMap β) 0 (extendIco u) x.val ∂leb := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x ↦
          congr_arg (β⁻¹ * ·) (intervalTransferCLM_apply_eq_of_eqOn hd hbv0 u (extendIco_coe u) x))
      rw [hstep, hconf, inv_mul_cancel_left₀ hβ0.ne', ih w]
  obtain ⟨_, ν, h, hν_prob, _, _, _, hCLM_h, _, _, _, huniq, ⟨C₀, hC₀_pos, ρ, hρ_mem, hgap⟩, _⟩ :=
    hd.exists_ruellePerronFrobenius_bv (isTopologicallyExactOn_betaMap hβ)
      (φ := 0) continuousOn_const hbv0 hgap_rate
  rw [hvol_rate] at hCLM_h huniq hgap
  have hint_eq : ∀ w : BV01, ∫ x, w x ∂leb = (∫ y, w y ∂ν) * ∫ x, h x ∂leb := fun w ↦ by
    have hbound : ∀ n : ℕ, |∫ x, w x ∂leb - (∫ y, w y ∂ν) * ∫ x, h x ∂leb| ≤
        C₀ * ρ ^ n * ‖w‖ := fun n ↦ by
      set r_n : BV01 := ((β⁻¹ • intervalTransferCLM hd hbv0) ^ n) w - (∫ y, w y ∂ν) • h
      have hdiff : ∫ x, w x ∂leb - (∫ y, w y ∂ν) * ∫ x, h x ∂leb = ∫ x, r_n x ∂leb := by
        rw [← hleb_cons n w, ← integral_const_mul, ← integral_sub
          (integrable_boundedVariationFun (((β⁻¹ • intervalTransferCLM hd hbv0) ^ n) w))
          ((integrable_boundedVariationFun h).const_mul _)]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          simp only [r_n, BoundedVariationFun.sub_apply, BoundedVariationFun.smul_apply,
            smul_eq_mul])
      rw [hdiff]
      exact (abs_integral_le_integral_abs.trans ((integral_mono
        (integrable_boundedVariationFun r_n).abs (integrable_const _) fun x ↦ by
          simpa [Real.norm_eq_abs] using r_n.norm_apply_le_norm x
        ).trans_eq (by rw [integral_const, probReal_univ, one_smul]))).trans (hgap w n)
    have htend : Tendsto (fun n : ℕ ↦ C₀ * ρ ^ n * ‖w‖) atTop (nhds 0) := by
      simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds (x := C₀)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2)).mul_const ‖w‖
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto htend (Eventually.of_forall hbound)))
  have hleb_h : ∫ x, h x ∂leb = 1 := by
    have h1 := hint_eq (BoundedVariationFun.const 1)
    simp only [BoundedVariationFun.const_apply, integral_const, probReal_univ, smul_eq_mul,
      mul_one, one_mul] at h1
    exact h1.symm
  have hν_eq : ν = leb := measure_eq_of_forall_bv_integral_eq fun w ↦ by
    simpa [hleb_h] using (hint_eq w).symm
  have hh_eq : h = h_parry := (huniq h_parry hCLM_parry (hν_eq ▸ hleb_parry)).symm
  have herg := hd.ergodic_withDensity_of_eigenpair hbv0 hβ0 hleb_conf
    (ha := div_pos (sub_pos.mpr hβ) hβ0) (ha_le := fun x ↦ le_parryDensity_of_mem_Ico hβ x.property)
    hleb_parry hpt_parry hC₀_pos hρ_mem (fun w n ↦ by simpa only [hν_eq, hh_eq] using hgap w n)
  have hm_eq : leb.withDensity (fun x ↦ ENNReal.ofReal (h_parry x)) =
      restrictIcoMeasure (parryMeasure β) := by
    ext B hB
    have hB_img : MeasurableSet (Subtype.val '' B) :=
      (MeasurableEmbedding.subtypeVal measurableSet_Ico).measurableSet_image.mpr hB
    have hB_sub : Subtype.val '' B ⊆ Ico (0 : ℝ) 1 := by rintro _ ⟨x, _, rfl⟩; exact x.property
    rw [withDensity_apply _ hB, restrictIcoMeasure_apply _ hB, parryMeasure_def,
      withDensity_apply _ hB_img, Measure.restrict_restrict hB_img, inter_eq_left.mpr hB_sub,
      show ∫⁻ x in B, ENNReal.ofReal (h_parry x) ∂leb =
        ∫⁻ y in Subtype.val '' B, ENNReal.ofReal (parryDensity β y) ∂(liftIcoMeasure leb) by
        rw [liftIcoMeasure_def, Measure.restrict_map measurable_subtypeVal hB_img,
          preimage_image_eq B Subtype.val_injective,
          lintegral_map ((antitone_parryDensity hβ).measurable.ennreal_ofReal)
            measurable_subtypeVal]; rfl,
      liftIcoMeasure_restrictIcoMeasure_volume', Measure.restrict_restrict hB_img,
      inter_eq_left.mpr hB_sub]
  rwa [hm_eq] at herg

/-- For every $\beta > 1$, `parryMeasure β` is ergodic for `betaMap β` on $\mathbb{R}$. -/
theorem ergodic_betaMap_parryMeasure {β : ℝ} (hβ : 1 < β) :
    Ergodic (betaMap β) (parryMeasure β) := by
  have hsupp : parryMeasure β (Ico (0 : ℝ) 1)ᶜ = 0 :=
    compl_Ico_measure_eq_zero_of_measurePreserving (measurable_betaMap β) (betaMap_mem_Ico β)
      (measurePreserving_betaMap_parryMeasure hβ)
  have hg : MeasurePreserving (Subtype.val : Ico01 → ℝ)
      (restrictIcoMeasure (parryMeasure β)) (parryMeasure β) :=
    ⟨measurable_subtypeVal, by rw [← liftIcoMeasure_def, liftIcoMeasure_restrictIcoMeasure hsupp]⟩
  exact hg.ergodic_of_ergodic_semiconj (ergodic_restrictIcoMap_betaMap hβ)
    (measurable_betaMap β) (fun x ↦ coe_restrictIcoMap_of_mapsTo (mapsTo_betaMap_Ico β) x)

/-- Uniqueness of the absolutely continuous invariant probability measure (ACIP): for $\beta > 1$,
every `betaMap β`-invariant probability measure $\mu \ll \mathrm{volume}$ on $\mathbb{R}$ equals
`parryMeasure β`. -/
theorem eq_parryMeasure_of_measurePreserving_ac {β : ℝ} (hβ : 1 < β)
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    (hmp : MeasureTheory.MeasurePreserving (betaMap β) μ μ)
    (hac : μ ≪ MeasureTheory.volume) :
    μ = parryMeasure β := by
  have _ : IsProbabilityMeasure (parryMeasure β) := isProbabilityMeasure_parryMeasure hβ
  have hsupp : μ (Ico (0 : ℝ) 1)ᶜ = 0 :=
    compl_Ico_measure_eq_zero_of_measurePreserving (measurable_betaMap β) (betaMap_mem_Ico β) hmp
  have hac_parry : μ ≪ parryMeasure β := Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
    let A : Set ℝ := s ∩ Ico 0 1
    have hA_meas : MeasurableSet A := hs.inter measurableSet_Ico
    have hA_parry : parryMeasure β A = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono inter_subset_left).trans_eq hs0)
    rw [parryMeasure_def, withDensity_apply _ hA_meas, Measure.restrict_restrict hA_meas,
      show A ∩ Ico 0 1 = A from inter_eq_left.mpr inter_subset_right] at hA_parry
    set c : ℝ≥0∞ := ENNReal.ofReal ((β - 1) / β)
    have hc_pos : c ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr hβ) (zero_lt_one.trans hβ))).ne'
    have hc_vol : c * volume A ≤ 0 :=
      (setLIntegral_const A c).symm.trans_le ((setLIntegral_mono' hA_meas fun x hx ↦
        ENNReal.ofReal_le_ofReal (le_parryDensity_of_mem_Ico hβ hx.2)).trans_eq hA_parry)
    have hμA : μ A = 0 := hac ((mul_eq_zero.mp (nonpos_iff_eq_zero.mp hc_vol)).resolve_left hc_pos)
    have hμ_compl : μ (s \ Ico 0 1) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono (fun _ (hx : _ ∈ s \ Ico 0 1) ↦ hx.2)).trans_eq hsupp)
    have hcov : s ⊆ A ∪ (s \ Ico 0 1) := fun x hx ↦
      (em (x ∈ Ico 0 1)).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)
    exact nonpos_iff_eq_zero.mp (((measure_mono hcov).trans (measure_union_le _ _)).trans_eq
      (by rw [hμA, hμ_compl, add_zero]))
  exact (ergodic_betaMap_parryMeasure hβ).eq_of_absolutelyContinuous hmp hac_parry

/-- Characterization of `parryMeasure β` ($\beta > 1$) as the unique `betaMap β`-invariant
probability measure on $\mathbb{R}$ absolutely continuous with respect to Lebesgue measure. -/
theorem measurePreserving_and_ac_iff_eq_parryMeasure {β : ℝ} (hβ : 1 < β)
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.MeasurePreserving (betaMap β) μ μ ∧ μ ≪ MeasureTheory.volume ↔
      μ = parryMeasure β := by
  refine ⟨fun ⟨hmp, hac⟩ ↦ eq_parryMeasure_of_measurePreserving_ac hβ hmp hac, ?_⟩
  rintro rfl; refine ⟨measurePreserving_betaMap_parryMeasure hβ, ?_⟩; rw [parryMeasure_def]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- For $\beta > 1$, `parryMeasure β` coincides with Lebesgue measure restricted to $[0, 1)$ if
and only if $\beta$ is an integer $m \ge 2$. -/
theorem parryMeasure_eq_volume_restrict_iff {β : ℝ} (hβ : 1 < β) :
    parryMeasure β = MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1) ↔
      ∃ m : ℕ, 2 ≤ m ∧ β = (m : ℝ) := by
  refine ⟨fun heq ↦ ?_, fun ⟨m, hm, hβm⟩ ↦ hβm ▸ parryMeasure_natCast hm⟩
  have hwd : (volume.restrict (Ico (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (parryDensity β x)) =
      (volume.restrict (Ico (0 : ℝ) 1)).withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ)) := by
    rw [← parryMeasure_def, heq, ENNReal.ofReal_one]; exact withDensity_one.symm
  have hdens : EqOn (parryDensity β) (fun _ ↦ 1) (Ico 0 1) :=
    eqOn_Ico_of_withDensity_eq_of_tendsto_nhdsGT
      (fun _ hx ↦ (parryDensity_pos_of_mem_Ico hβ hx).le) (fun _ _ ↦ zero_le_one)
      (integrableOn_parryDensity_Ico hβ) (integrableOn_const (by simp))
      (fun x _ ↦ tendsto_parryDensity_nhdsGT hβ x) (fun _ _ ↦ tendsto_const_nhds) hwd
  by_contra hnot; push Not at hnot
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  let x₁ : ℝ := upperBetaOrbit β 1
  have hx₁_pos : 0 < x₁ := upperBetaOrbit_pos hβ0 1
  have hx₁_ne : x₁ ≠ 1 := fun h1 ↦ by
    dsimp only [x₁] at h1; rw [upperBetaOrbit_one] at h1
    have hsub : ((⌈β⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈β⌉₊ : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hβ0).ne')
    have hβ_eq : β = (⌈β⌉₊ : ℝ) := by linarith
    exact hnot ⌈β⌉₊ (by exact_mod_cast (hβ_eq ▸ hβ : (1 : ℝ) < ⌈β⌉₊)) hβ_eq
  have hx₁_mem : x₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨hx₁_pos, lt_of_le_of_ne (upperBetaOrbit_le_one hβ0 1) hx₁_ne⟩
  have hjump_pos : 0 < parryJump β x₁ := (parryJump_pos_iff hβ hx₁_mem).mpr ⟨1, rfl⟩
  have hleft_eq : parryLeftLim β x₁ = 1 :=
    tendsto_nhds_unique (tendsto_parryDensity_nhdsLT hβ hx₁_pos)
      (tendsto_const_nhds.congr' (mem_of_superset (Ioo_mem_nhdsLT hx₁_pos) fun y hy ↦
        (hdens ⟨hy.1.le, hy.2.trans hx₁_mem.2⟩).symm))
  rw [parryJump_def, hleft_eq, hdens ⟨hx₁_pos.le, hx₁_mem.2⟩, sub_self] at hjump_pos
  exact lt_irrefl 0 hjump_pos

end ParryErgodicityAndUniqueness

/-! ### Section 3: Huang–Wang (2025) Rényi–Parry Measure Coincidence Theorem -/

section HuangWangCoincidence

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

private lemma upperBetaOrbit_of_quadratic_step {α β : ℝ} (hα : 1 < α) (hβ_eq : β = α + 1)
    {p q : ℕ} (hq1 : 1 ≤ q) (hqp : q ≤ p) (hquad : α ^ 2 = (p : ℝ) * α + (q : ℝ)) :
    (∀ k : ℕ, upperBetaOrbit α (2 * k) = 1 ∧ upperBetaOrbit α (2 * k + 1) = α - (p : ℝ)) ∧
    (∀ n : ℕ, upperBetaOrbit β (n + 1) = α - (p : ℝ)) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqp_r : (q : ℝ) ≤ p := by exact_mod_cast hqp
  have hp_lt_α : (p : ℝ) < α := by by_contra hle; push Not at hle; nlinarith
  have hα_lt_p1 : α < (p : ℝ) + 1 := by by_contra hge; push Not at hge; nlinarith
  have hceil_α : ⌈α⌉₊ = p + 1 := le_antisymm (Nat.ceil_le.mpr (by push_cast; exact hα_lt_p1.le))
    (Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr hp_lt_α))
  have hceil_β : ⌈β⌉₊ = p + 2 := le_antisymm (Nat.ceil_le.mpr (by push_cast; linarith))
    (Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr (by push_cast; linarith)))
  have hα1 : upperBetaMap α 1 = α - (p : ℝ) := by
    rw [upperBetaMap_apply, mul_one, hceil_α, Nat.add_sub_cancel]
  have hα2 : upperBetaMap α (α - (p : ℝ)) = 1 := by
    rw [upperBetaMap_apply, show α * (α - (p : ℝ)) = (q : ℝ) by linarith,
      Nat.ceil_natCast, Nat.cast_sub hq1, Nat.cast_one, sub_sub_cancel]
  have hβ1 : upperBetaMap β 1 = α - (p : ℝ) := by
    rw [upperBetaMap_apply, mul_one, hceil_β, show p + 2 - 1 = p + 1 by omega, hβ_eq]
    push_cast; ring
  have hβ_fix : upperBetaMap β (α - (p : ℝ)) = α - (p : ℝ) := by
    have hmul : β * (α - (p : ℝ)) = (q : ℝ) + (α - (p : ℝ)) := by rw [hβ_eq]; linarith
    have hceil_prod : ⌈β * (α - (p : ℝ))⌉₊ = q + 1 := le_antisymm
      (Nat.ceil_le.mpr (by rw [hmul]; push_cast; linarith))
      (Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr (by rw [hmul]; linarith)))
    rw [upperBetaMap_apply, hceil_prod, Nat.add_sub_cancel, hmul]; ring
  refine ⟨fun k ↦ Nat.recOn k ⟨upperBetaOrbit_zero α, by simpa [upperBetaOrbit_succ] using hα1⟩
    fun j ih ↦ ⟨by rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, upperBetaOrbit_succ, ih.2, hα2],
      by rw [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega,
        upperBetaOrbit_succ, upperBetaOrbit_succ, ih.2, hα2, hα1]⟩,
    fun n ↦ Nat.recOn n (by simpa [upperBetaOrbit_succ] using hβ1) fun k ih ↦ by
      rw [upperBetaOrbit_succ, ih, hβ_fix]⟩

private lemma parryMeasure_eq_of_quadratic_step {α β : ℝ} (hα : 1 < α) (hβ_eq : β = α + 1)
    {p q : ℕ} (hq1 : 1 ≤ q) (hqp : q ≤ p) (hquad : α ^ 2 = (p : ℝ) * α + (q : ℝ)) :
    parryMeasure α = parryMeasure β := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ : 1 < β := by linarith
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  obtain ⟨horb_α, horb_β⟩ := upperBetaOrbit_of_quadratic_step hα hβ_eq hq1 hqp hquad
  have hr_nn : 0 ≤ (1 / α) ^ 2 := by positivity
  have hr_lt1 : (1 / α) ^ 2 < 1 :=
    pow_lt_one₀ (by positivity) ((div_lt_one hα0).mpr hα) two_ne_zero
  have hc_pos : 0 < (1 - (1 / α) ^ 2)⁻¹ := inv_pos.mpr (sub_pos.mpr hr_lt1)
  have hunnorm_eq : EqOn (unnormParryDensity α)
      (fun x ↦ (1 - (1 / α) ^ 2)⁻¹ * unnormParryDensity β x) (Ico 0 1) := fun x hx ↦ by
    dsimp only
    let fα : ℕ → ℝ := fun n ↦ (1 / α) ^ n * (if x < upperBetaOrbit α n then (1 : ℝ) else 0)
    have hsumα : Summable fα := summable_unnormParryDensity_term hα x
    have heven : Summable (fun k : ℕ ↦ fα (2 * k)) :=
      hsumα.comp_injective (i := fun k ↦ 2 * k)
        (fun a b hij ↦ by change 2 * a = 2 * b at hij; omega)
    have hodd : Summable (fun k : ℕ ↦ fα (2 * k + 1)) :=
      hsumα.comp_injective (i := fun k ↦ 2 * k + 1)
        (fun a b hij ↦ by change 2 * a + 1 = 2 * b + 1 at hij; omega)
    rw [unnormParryDensity_def α x, show (∑' n : ℕ, fα n) = _ from
      (tsum_even_add_odd (f := fα) heven hodd).symm]
    have heven_eq : (∑' k : ℕ, fα (2 * k)) = (1 - (1 / α) ^ 2)⁻¹ := by
      rw [show (fun k : ℕ ↦ fα (2 * k)) = fun k ↦ ((1 / α) ^ 2) ^ k from funext fun k ↦ by
        dsimp only [fα]; rw [(horb_α k).1]; simp only [hx.2, ↓reduceIte, mul_one, pow_mul],
        tsum_geometric_of_lt_one hr_nn hr_lt1]
    have hodd_eq : (∑' k : ℕ, fα (2 * k + 1)) =
        (1 - (1 / α) ^ 2)⁻¹ * ((1 / α) * (if x < α - (p : ℝ) then 1 else 0)) := by
      rw [show (fun k : ℕ ↦ fα (2 * k + 1)) =
          fun k ↦ ((1 / α) ^ 2) ^ k * ((1 / α) * (if x < α - (p : ℝ) then 1 else 0)) from
        funext fun k ↦ by dsimp only [fα]; rw [(horb_α k).2, pow_add, pow_one, pow_mul, mul_assoc],
        tsum_mul_right, tsum_geometric_of_lt_one hr_nn hr_lt1]
    have hβ_val : unnormParryDensity β x =
        1 + (1 / α) * (if x < α - (p : ℝ) then 1 else 0) := by
      rw [unnormParryDensity_def β x, (summable_unnormParryDensity_term hβ x).tsum_eq_zero_add,
        upperBetaOrbit_zero, ite_eq_left_iff.mpr (fun h ↦ (h hx.2).elim), pow_zero, one_mul]
      congr 1
      rw [show (fun n : ℕ ↦
          (1 / β) ^ (n + 1) * (if x < upperBetaOrbit β (n + 1) then (1 : ℝ) else 0)) =
          fun n ↦ (1 / β) ^ n * ((1 / β) * (if x < α - (p : ℝ) then 1 else 0)) from
        funext fun n ↦ by rw [horb_β n, pow_succ, mul_assoc],
        tsum_mul_right, tsum_geometric_of_lt_one (by positivity) ((div_lt_one hβ0).mpr hβ),
        ← mul_assoc, show (1 - 1 / β)⁻¹ * (1 / β) = 1 / α by
          rw [hβ_eq]; field_simp [hα0.ne', hβ0.ne', (by linarith : α + 1 ≠ 0)]; ring]
    rw [heven_eq, hodd_eq, hβ_val]; ring
  have hnorm_eq : parryNormConst α = (1 - (1 / α) ^ 2)⁻¹ * parryNormConst β := by
    rw [parryNormConst_def, parryNormConst_def,
      setIntegral_congr_fun measurableSet_Ico hunnorm_eq, integral_const_mul]
  refine (parryMeasure_eq_iff_eqOn_parryDensity hα hβ).mpr fun x hx ↦ ?_
  rw [parryDensity_def, parryDensity_def, hunnorm_eq hx, hnorm_eq,
    mul_div_mul_left _ _ hc_pos.ne']

private lemma one_le_unnormParryLeftLim_one {γ : ℝ} (hγ : 1 < γ) :
    1 ≤ unnormParryLeftLim γ 1 := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  rw [unnormParryLeftLim_def]
  simpa [upperBetaOrbit_zero] using (summable_unnormParryLeftLim_term hγ 1).le_tsum 0 fun k _ ↦
    mul_nonneg (by positivity) (by split_ifs <;> norm_num)

private lemma periodic_upperBetaOrbit_jump_profile {γ : ℝ} (hγ : 1 < γ)
    (hγ_not_nat : ∀ k : ℕ, γ ≠ (k : ℝ))
    (hex : ∃ n : ℕ, 1 ≤ n ∧ upperBetaOrbit γ n = 1) :
    ∃ m : ℕ, 2 ≤ m ∧ upperBetaOrbit γ m = 1 ∧
      (∀ j : ℕ, 1 ≤ j → j < m → upperBetaOrbit γ j ∈ Ioo (0 : ℝ) 1) ∧
      InjOn (fun j : Fin (m - 1) ↦ upperBetaOrbit γ (j.val + 1)) univ ∧
      {x ∈ Ioo (0 : ℝ) 1 | 0 < parryJump γ x} =
        (fun j : Fin (m - 1) ↦ upperBetaOrbit γ (j.val + 1)) '' univ ∧
      {x ∈ Ioo (0 : ℝ) 1 | 0 < parryJump γ x}.ncard = m - 1 ∧
      parryDensity γ 0 / parryLeftLim γ 1 = ∑ j ∈ Finset.range m, (1 / γ) ^ j ∧
      (∀ j : Fin (m - 1),
        parryJump γ (upperBetaOrbit γ (j.val + 1)) / parryLeftLim γ 1 = (1 / γ) ^ (j.val + 1)) := by
  classical
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  let m : ℕ := Nat.find hex
  obtain ⟨_, horb_m⟩ : 1 ≤ m ∧ upperBetaOrbit γ m = 1 := Nat.find_spec hex
  have hmin : ∀ j : ℕ, 1 ≤ j → j < m → upperBetaOrbit γ j ≠ 1 :=
    fun j hj1 hjm hj_eq ↦ Nat.find_min hex hjm ⟨hj1, hj_eq⟩
  have hm2 : 2 ≤ m := by
    by_contra hlt2; rw [show m = 1 by omega, upperBetaOrbit_one] at horb_m
    have hsub : ((⌈γ⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈γ⌉₊ : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hγ0).ne')
    exact hγ_not_nat ⌈γ⌉₊ (by linarith)
  have hm_pos : 0 < m := by omega
  have hmem_Ioo : ∀ j : ℕ, 1 ≤ j → j < m → upperBetaOrbit γ j ∈ Ioo (0 : ℝ) 1 := fun j hj1 hjm ↦
    ⟨upperBetaOrbit_pos hγ0 j, lt_of_le_of_ne (upperBetaOrbit_le_one hγ0 j) (hmin j hj1 hjm)⟩
  have hper_step : ∀ r : ℕ, upperBetaOrbit γ (m + r) = upperBetaOrbit γ r := fun r ↦
    Nat.recOn r (by simpa using horb_m) fun k ih ↦ by
      rw [show m + (k + 1) = (m + k) + 1 by omega, upperBetaOrbit_succ, ih, ← upperBetaOrbit_succ]
  have hper : ∀ q r : ℕ, upperBetaOrbit γ (q * m + r) = upperBetaOrbit γ r := fun q ↦
    Nat.recOn q (by simp) fun k ih r ↦ by
      rw [show (k + 1) * m + r = k * m + (m + r) by ring, ih (m + r), hper_step r]
  have horb_mod : ∀ n : ℕ, upperBetaOrbit γ n = upperBetaOrbit γ (n % m) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod' n m]
    exact hper (n / m) (n % m)
  have hinj_fin : InjOn (fun j : Fin (m - 1) ↦ upperBetaOrbit γ (j.val + 1)) univ := by
    intro i _ j _ hij; dsimp only at hij; by_contra hne
    have hshift : ∀ {a b : ℕ}, 1 ≤ a → a < b → b < m →
        upperBetaOrbit γ a = upperBetaOrbit γ b → False := fun {a b} ha hab hbm hab_eq ↦ by
      have hit : ∀ d : ℕ, upperBetaOrbit γ (a + d) = upperBetaOrbit γ (b + d) := fun d ↦
        Nat.recOn d hab_eq fun k ih ↦ by
          rw [show a + (k + 1) = (a + k) + 1 by omega, show b + (k + 1) = (b + k) + 1 by omega,
            upperBetaOrbit_succ, upperBetaOrbit_succ, ih]
      have hd := hit (m - b); rw [Nat.add_sub_of_le hbm.le, horb_m] at hd
      exact hmin (a + (m - b)) (by omega) (by omega) hd
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hshift (by omega) (by omega) (by omega) hij
    · exact hshift (by omega) (by omega) (by omega) hij.symm
  have hD_eq : {x ∈ Ioo (0 : ℝ) 1 | 0 < parryJump γ x} =
      (fun j : Fin (m - 1) ↦ upperBetaOrbit γ (j.val + 1)) '' univ := by
    ext x; simp only [mem_ofPred_eq, mem_image, mem_univ, true_and]
    refine ⟨fun ⟨hx, hpos⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · obtain ⟨n, rfl⟩ := (parryJump_pos_iff hγ hx).mp hpos; rw [horb_mod n] at hx ⊢
      have hmod_lt : n % m < m := Nat.mod_lt n hm_pos
      have hmod_pos : 1 ≤ n % m := by
        by_contra h0; rw [show n % m = 0 by omega, upperBetaOrbit_zero] at hx
        exact lt_irrefl 1 hx.2
      exact ⟨⟨n % m - 1, by omega⟩, by simp [Nat.sub_add_cancel hmod_pos]⟩
    · subst hj; have hj_mem := hmem_Ioo (j.val + 1) (by omega) (by omega)
      exact ⟨hj_mem, (parryJump_pos_iff hγ hj_mem).mpr ⟨j.val + 1, rfl⟩⟩
  have hD_ncard : {x ∈ Ioo (0 : ℝ) 1 | 0 < parryJump γ x}.ncard = m - 1 := by
    rw [hD_eq, ncard_image_of_injective univ fun i j h ↦ hinj_fin trivial trivial h,
      ncard_univ, Nat.card_fin]
  have hr_nn : 0 ≤ (1 / γ) ^ m := by positivity
  have hr_lt1 : (1 / γ) ^ m < 1 := pow_lt_one₀ (by positivity) ((div_lt_one hγ0).mpr hγ) hm_pos.ne'
  have hleft1 : unnormParryLeftLim γ 1 = (1 - (1 / γ) ^ m)⁻¹ := by
    rw [unnormParryLeftLim_def]
    have hg_inj : Injective (fun q : ℕ ↦ q * m) := mul_left_injective₀ hm_pos.ne'
    have hsupp : Function.support
        (fun n : ℕ ↦ (1 / γ) ^ n * (if 1 ≤ upperBetaOrbit γ n then (1 : ℝ) else 0)) ⊆
        Set.range (fun q : ℕ ↦ q * m) := fun n hn ↦ by
      rw [Function.mem_support] at hn
      have hle1 : 1 ≤ upperBetaOrbit γ n := by
        by_contra hnot; exact hn (by simp only [hnot, ↓reduceIte, mul_zero])
      have heq1 : upperBetaOrbit γ (n % m) = 1 :=
        horb_mod n ▸ le_antisymm (upperBetaOrbit_le_one hγ0 n) hle1
      have hmod0 : n % m = 0 := by
        by_contra hne0; exact hmin (n % m) (by omega) (Nat.mod_lt n hm_pos) heq1
      exact ⟨n / m, by dsimp; have := Nat.div_add_mod' n m; omega⟩
    rw [← hg_inj.tsum_eq hsupp, show (fun q : ℕ ↦ (1 / γ) ^ (q * m) *
        (if 1 ≤ upperBetaOrbit γ (q * m) then (1 : ℝ) else 0)) =
        fun q ↦ ((1 / γ) ^ m) ^ q from funext fun q ↦ by
          rw [show upperBetaOrbit γ (q * m) = 1 by simpa using hper q 0]
          simp only [le_rfl, ↓reduceIte, mul_one, mul_comm q m, pow_mul],
      tsum_geometric_of_lt_one hr_nn hr_lt1]
  have hZ_ne : parryNormConst γ ≠ 0 := (parryNormConst_pos_of_one_lt hγ).ne'
  have hratio0 : parryDensity γ 0 / parryLeftLim γ 1 = ∑ j ∈ Finset.range m, (1 / γ) ^ j := by
    rw [parryDensity_def, parryLeftLim_def, div_div_div_cancel_right₀ hZ_ne,
      unnormParryDensity_zero_eq hγ, hleft1, div_inv_eq_mul,
      geom_sum_eq ((div_lt_one hγ0).mpr hγ).ne]
    field_simp [hγ0.ne', (sub_pos.mpr hγ).ne', (sub_neg.mpr hγ).ne]; ring
  have hratio_j : ∀ j : Fin (m - 1),
      parryJump γ (upperBetaOrbit γ (j.val + 1)) / parryLeftLim γ 1 = (1 / γ) ^ (j.val + 1) :=
    fun j ↦ by
      let xj := upperBetaOrbit γ (j.val + 1)
      let g : ℕ → ℕ := fun q ↦ q * m + (j.val + 1)
      have hg_inj : Injective g := fun q₁ q₂ hq ↦ by dsimp only [g] at hq; nlinarith
      have hsupp : Function.support
          (fun n : ℕ ↦ (1 / γ) ^ n * (if upperBetaOrbit γ n = xj then (1 : ℝ) else 0)) ⊆
          Set.range g := fun n hn ↦ by
        rw [Function.mem_support] at hn
        have heq_xj : upperBetaOrbit γ n = xj := by
          by_contra hnot; exact hn (by simp only [hnot, ↓reduceIte, mul_zero])
        rw [horb_mod n] at heq_xj
        have hmod_lt : n % m < m := Nat.mod_lt n hm_pos
        have hmod_pos : 1 ≤ n % m := by
          by_contra h0; rw [show n % m = 0 by omega, upperBetaOrbit_zero] at heq_xj
          exact (hmem_Ioo (j.val + 1) (by omega) (by omega)).2.ne' heq_xj
        have hfin_eq : (⟨n % m - 1, by omega⟩ : Fin (m - 1)) = j :=
          hinj_fin trivial trivial (by
            dsimp only; rw [Nat.sub_add_cancel hmod_pos]; exact heq_xj)
        have hrem : n % m = j.val + 1 := by
          have := congr_arg Fin.val hfin_eq; dsimp only at this; omega
        exact ⟨n / m, by dsimp [g]; rw [← hrem, Nat.div_add_mod' n m]⟩
      have htsum_j : (∑' n : ℕ,
          (1 / γ) ^ n * (if upperBetaOrbit γ n = xj then (1 : ℝ) else 0)) =
          (1 / γ) ^ (j.val + 1) * (1 - (1 / γ) ^ m)⁻¹ := by
        rw [← hg_inj.tsum_eq hsupp, show (fun q : ℕ ↦ (1 / γ) ^ (g q) *
            (if upperBetaOrbit γ (g q) = xj then (1 : ℝ) else 0)) =
            fun q ↦ ((1 / γ) ^ m) ^ q * (1 / γ) ^ (j.val + 1) from funext fun q ↦ by
          dsimp only [g]
          rw [hper q (j.val + 1), show upperBetaOrbit γ (j.val + 1) = xj from rfl]
          simp only [↓reduceIte, mul_one, pow_add, mul_comm q m, pow_mul],
          tsum_mul_right, tsum_geometric_of_lt_one hr_nn hr_lt1, mul_comm]
      rw [parryJump_eq_tsum hγ xj, parryLeftLim_def, inv_mul_eq_div,
        div_div_div_cancel_right₀ hZ_ne, htsum_j, hleft1,
        mul_div_cancel_right₀ _ (inv_ne_zero (sub_pos.mpr hr_lt1).ne')]
  exact ⟨m, hm2, horb_m, hmem_Ioo, hinj_fin, hD_eq, hD_ncard, hratio0, hratio_j⟩

private lemma preperiodic_beta_jump_profile {β : ℝ} (hβ : 1 < β) {m : ℕ} (hm3 : 3 ≤ m)
    {D : Set ℝ} (hD_fin : D.Finite) (hD_ncard : D.ncard = m - 1)
    (hD_β : D = Set.range (fun k : ℕ ↦ upperBetaOrbit β (k + 1)))
    (hβ_lt1 : ∀ n : ℕ, 1 ≤ n → upperBetaOrbit β n ∈ Ioo (0 : ℝ) 1)
    (hleft_β1 : unnormParryLeftLim β 1 = 1) :
    InjOn (fun r : Fin (m - 1) ↦ upperBetaOrbit β (r.val + 1)) univ ∧
    ((fun r : Fin (m - 1) ↦ upperBetaOrbit β (r.val + 1)) '' univ = D) ∧
    ∃ s₀ : Fin (m - 1),
      upperBetaOrbit β m = upperBetaOrbit β (s₀.val + 1) ∧
      ∀ r : Fin (m - 1),
        parryJump β (upperBetaOrbit β (r.val + 1)) / parryLeftLim β 1 =
          if r.val + 1 < s₀.val + 1 then (1 / β) ^ (r.val + 1)
          else (1 / β) ^ (r.val + 1) / (1 - (1 / β) ^ (m - (s₀.val + 1))) := by
  classical
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hinj_β : InjOn (fun r : Fin (m - 1) ↦ upperBetaOrbit β (r.val + 1)) univ := by
    intro i _ j _ hij; dsimp only at hij; by_contra hne
    have hcoll : ∀ {a b : ℕ}, 1 ≤ a → a < b → b ≤ m - 1 →
        upperBetaOrbit β a = upperBetaOrbit β b → False := fun {a b} ha hab hbm hab_eq ↦ by
      have hit : ∀ d : ℕ, upperBetaOrbit β (a + d) = upperBetaOrbit β (b + d) := fun d ↦
        Nat.recOn d hab_eq fun k ih ↦ by
          rw [show a + (k + 1) = (a + k) + 1 by omega, show b + (k + 1) = (b + k) + 1 by omega,
            upperBetaOrbit_succ, upperBetaOrbit_succ, ih]
      have hcov : ∀ n : ℕ, 1 ≤ n → ∃ r : Fin (b - 1),
          upperBetaOrbit β n = upperBetaOrbit β (r.val + 1) := fun n ↦
        Nat.strong_induction_on n fun n ih hn1 ↦
          if hlt_b : n < b then ⟨⟨n - 1, by omega⟩, by simp [Nat.sub_add_cancel hn1]⟩
          else
            let ⟨r, hr⟩ := ih (n - (b - a)) (by omega) (by omega)
            ⟨r, by
              have hstep := hit (n - b)
              rw [show a + (n - b) = n - (b - a) by omega,
                show b + (n - b) = n by omega] at hstep
              exact hstep.symm.trans hr⟩
      have hsub : D ⊆ (fun r : Fin (b - 1) ↦ upperBetaOrbit β (r.val + 1)) '' univ := by
        rw [hD_β]; rintro _ ⟨k, rfl⟩
        obtain ⟨r, hr⟩ := hcov (k + 1) (by omega); exact ⟨r, trivial, hr.symm⟩
      have hcard_le : D.ncard ≤ b - 1 :=
        (ncard_le_ncard hsub (finite_univ.image _)).trans
          ((ncard_image_le finite_univ).trans_eq (by rw [ncard_univ, Nat.card_fin]))
      rw [hD_ncard] at hcard_le; omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hcoll (by omega) (by omega) (by omega) hij
    · exact hcoll (by omega) (by omega) (by omega) hij.symm
  let Sβ : Set ℝ := (fun r : Fin (m - 1) ↦ upperBetaOrbit β (r.val + 1)) '' univ
  have hSβ_sub : Sβ ⊆ D := by rw [hD_β]; rintro _ ⟨r, _, rfl⟩; exact ⟨r.val, rfl⟩
  have hSβ_ncard : Sβ.ncard = m - 1 := by
    rw [ncard_image_of_injective univ fun i j h ↦ hinj_β trivial trivial h,
      ncard_univ, Nat.card_fin]
  have hSβ_eq_D : Sβ = D :=
    Set.eq_of_subset_of_ncard_le hSβ_sub (by rw [hSβ_ncard, hD_ncard]) hD_fin
  have hbm_mem : upperBetaOrbit β m ∈ Sβ := by
    rw [hSβ_eq_D, hD_β]; exact ⟨m - 1, by simp [Nat.sub_add_cancel (by omega : 1 ≤ m)]⟩
  obtain ⟨s₀, _, hs₀⟩ := hbm_mem
  have hs0_lt : s₀.val < m - 1 := s₀.isLt
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ, s = s₀.val + 1 := ⟨s₀.val + 1, rfl⟩
  obtain ⟨L, hL_def⟩ : ∃ L : ℕ, L = m - s := ⟨m - s, rfl⟩
  have hL_pos : 0 < L := by omega
  have horb_βm : upperBetaOrbit β m = upperBetaOrbit β s := hs_def ▸ hs₀.symm
  have hper_β : ∀ q k : ℕ, upperBetaOrbit β (s + q * L + k) = upperBetaOrbit β (s + k) := by
    have hstep1 : ∀ k : ℕ, upperBetaOrbit β (s + L + k) = upperBetaOrbit β (s + k) := fun k ↦
      Nat.recOn k (by simpa [show s + L = m by omega] using horb_βm) fun d ih ↦ by
        rw [show s + L + (d + 1) = (s + L + d) + 1 by omega,
          show s + (d + 1) = (s + d) + 1 by omega,
          upperBetaOrbit_succ, upperBetaOrbit_succ, ih]
    exact fun q ↦ Nat.recOn q (by simp) fun q' ih k ↦ by
      rw [show s + (q' + 1) * L + k = s + q' * L + (L + k) by ring, ih (L + k),
        show s + (L + k) = s + L + k by omega, hstep1 k]
  refine ⟨hinj_β, hSβ_eq_D, s₀, hs_def ▸ horb_βm, fun r ↦ ?_⟩
  rw [← hs_def, ← hL_def]
  have hs_le : s ≤ m - 1 := by omega
  have hr_lt : r.val < m - 1 := r.isLt
  have hr_mem : upperBetaOrbit β (r.val + 1) ∈ Ioo (0 : ℝ) 1 := hβ_lt1 (r.val + 1) (by omega)
  have hZβ_ne : parryNormConst β ≠ 0 := (parryNormConst_pos_of_one_lt hβ).ne'
  rw [parryJump_eq_tsum hβ, parryLeftLim_def, hleft_β1, inv_mul_eq_div,
    div_div_div_cancel_right₀ hZβ_ne, div_one]
  have hchar : ∀ n : ℕ, upperBetaOrbit β n = upperBetaOrbit β (r.val + 1) ↔
      (if r.val + 1 < s then n = r.val + 1 else ∃ q : ℕ, n = q * L + (r.val + 1)) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [upperBetaOrbit_zero]; refine ⟨fun h1 ↦ (hr_mem.2.ne' h1).elim, fun h ↦ ?_⟩
      by_cases hrs : r.val + 1 < s
      · simp only [hrs, ↓reduceIte] at h; omega
      · simp only [hrs, ↓reduceIte] at h
        obtain ⟨q, hq⟩ := h
        exact ((Nat.add_pos_right (q * L) (Nat.succ_pos r.val)).ne hq).elim
    · by_cases hns : n < s
      · have hinj_eq : upperBetaOrbit β n = upperBetaOrbit β (r.val + 1) ↔ n = r.val + 1 :=
          ⟨fun heq ↦ by
            have hfeq := hinj_β (x₁ := ⟨n - 1, by omega⟩) trivial (x₂ := r) trivial
              (by simpa [Nat.sub_add_cancel hn_pos] using heq)
            have := congr_arg Fin.val hfeq; dsimp only at this; omega,
            fun heq ↦ heq ▸ rfl⟩
        rw [hinj_eq]; split_ifs with hrs; · exact Iff.rfl
        · exact ⟨fun _ ↦ by omega, fun ⟨_, _⟩ ↦ by omega⟩
      · push Not at hns
        obtain ⟨q, k, hk_lt, hn_eq⟩ : ∃ q k : ℕ, k < L ∧ n = s + q * L + k :=
          ⟨(n - s) / L, (n - s) % L, Nat.mod_lt (n - s) hL_pos, by
            have := Nat.div_add_mod' (n - s) L; omega⟩
        rw [hn_eq, hper_β q k]
        have hinj_eq : upperBetaOrbit β (s + k) = upperBetaOrbit β (r.val + 1) ↔
            s + k = r.val + 1 :=
          ⟨fun heq ↦ by
            have hfeq := hinj_β (x₁ := ⟨s + k - 1, by omega⟩) trivial (x₂ := r) trivial
              (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ s + k)] using heq)
            have := congr_arg Fin.val hfeq; dsimp only at this; omega,
            fun heq ↦ heq ▸ rfl⟩
        rw [hinj_eq]; split_ifs with hrs
        · exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
        · refine ⟨fun _ ↦ ⟨q, by omega⟩, fun ⟨q', hq'⟩ ↦ ?_⟩
          have hrem : (L * q + k) % L = (r.val + 1 - s) % L := by
            rw [show L * q + k = L * q' + (r.val + 1 - s) by
              rw [mul_comm L q, mul_comm L q']; omega, Nat.mul_add_mod]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt,
            Nat.mod_eq_of_lt (by omega : r.val + 1 - s < L)] at hrem
          omega
  split_ifs with hrs
  · rw [tsum_eq_single (r.val + 1) fun n hn ↦ by
      have hne : upperBetaOrbit β n ≠ upperBetaOrbit β (r.val + 1) := fun h ↦ by
        have hc := (hchar n).mp h; simp only [hrs, ↓reduceIte] at hc; exact hn hc
      simp only [hne, ↓reduceIte, mul_zero]]
    simp only [↓reduceIte, mul_one]
  · let g : ℕ → ℕ := fun q ↦ q * L + (r.val + 1)
    have hg_inj : Injective g := fun q₁ q₂ hq ↦ by dsimp only [g] at hq; nlinarith
    have hsupp : Function.support
        (fun n : ℕ ↦ (1 / β) ^ n *
          (if upperBetaOrbit β n = upperBetaOrbit β (r.val + 1) then (1 : ℝ) else 0)) ⊆
        Set.range g := fun n hn ↦ by
      rw [Function.mem_support] at hn
      have heq_r : upperBetaOrbit β n = upperBetaOrbit β (r.val + 1) := by
        by_contra hnot; exact hn (by simp only [hnot, ↓reduceIte, mul_zero])
      have hc := (hchar n).mp heq_r; simp only [hrs, ↓reduceIte] at hc
      obtain ⟨q, hq⟩ := hc; exact ⟨q, hq.symm⟩
    have hL_lt1 : (1 / β) ^ L < 1 :=
      pow_lt_one₀ (by positivity) ((div_lt_one hβ0).mpr hβ) hL_pos.ne'
    rw [← hg_inj.tsum_eq hsupp, show (fun q : ℕ ↦ (1 / β) ^ (g q) *
        (if upperBetaOrbit β (g q) = upperBetaOrbit β (r.val + 1) then (1 : ℝ) else 0)) =
        fun q ↦ ((1 / β) ^ L) ^ q * (1 / β) ^ (r.val + 1) from funext fun q ↦ by
      have heq_g : upperBetaOrbit β (g q) = upperBetaOrbit β (r.val + 1) :=
        (hchar (g q)).mpr (by simp only [hrs, ↓reduceIte]; exact ⟨q, rfl⟩)
      simp only [heq_g, ↓reduceIte, mul_one, g]; rw [pow_add, mul_comm q L, pow_mul],
      tsum_mul_right, tsum_geometric_of_lt_one (by positivity) hL_lt1,
      mul_comm, ← div_eq_mul_inv]

private lemma not_three_le_period_of_parryMeasure_eq {α β : ℝ} (hα : 1 < α) (hαβ : α < β)
    {m : ℕ} (hm3 : 3 ≤ m) (horb_αm : upperBetaOrbit α m = 1)
    (hinj_α : InjOn (fun j : Fin (m - 1) ↦ upperBetaOrbit α (j.val + 1)) univ)
    (hD_α : {x ∈ Ioo (0 : ℝ) 1 | 0 < parryJump α x} =
      (fun j : Fin (m - 1) ↦ upperBetaOrbit α (j.val + 1)) '' univ)
    (hD_ncard : {x ∈ Ioo (0 : ℝ) 1 | 0 < parryJump α x}.ncard = m - 1)
    (hratio_αj : ∀ j : Fin (m - 1),
      parryJump α (upperBetaOrbit α (j.val + 1)) / parryLeftLim α 1 = (1 / α) ^ (j.val + 1))
    (hβ_lt1 : ∀ n : ℕ, 1 ≤ n → upperBetaOrbit β n ∈ Ioo (0 : ℝ) 1)
    (hleft_β1 : unnormParryLeftLim β 1 = 1)
    (hsum_β : 1 / (β - 1) = ∑ j ∈ Finset.Ico 1 m, (1 / α) ^ j)
    (hjump_eq : ∀ x ∈ Ioo (0 : ℝ) 1, parryJump α x = parryJump β x)
    (hlim1_eq : parryLeftLim α 1 = parryLeftLim β 1) : False := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ : 1 < β := hα.trans hαβ
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  set D : Set ℝ := {x ∈ Ioo (0 : ℝ) 1 | 0 < parryJump α x}
  have hD_fin : D.Finite := by rw [hD_α]; exact finite_univ.image _
  have hD_β : D = Set.range (fun k : ℕ ↦ upperBetaOrbit β (k + 1)) := by
    ext x; simp only [D, mem_ofPred_eq, mem_range]
    refine ⟨fun ⟨hx, hpos⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · rw [hjump_eq x hx] at hpos
      obtain ⟨_ | k, rfl⟩ := (parryJump_pos_iff hβ hx).mp hpos
      · rw [upperBetaOrbit_zero] at hx; exact (lt_irrefl 1 hx.2).elim
      · exact ⟨k, rfl⟩
    · subst hk; have hmem := hβ_lt1 (k + 1) (by omega)
      exact ⟨hmem, (hjump_eq _ hmem).symm ▸ (parryJump_pos_iff hβ hmem).mpr ⟨k + 1, rfl⟩⟩
  obtain ⟨hinj_β, hSβ_eq_D, s₀, _, hJ_β_raw⟩ :=
    preperiodic_beta_jump_profile hβ hm3 hD_fin hD_ncard hD_β hβ_lt1 hleft_β1
  have hs0_lt : s₀.val < m - 1 := s₀.isLt
  let s : ℕ := s₀.val + 1
  let L : ℕ := m - s
  have hs_def : s = s₀.val + 1 := rfl
  have hL_def : L = m - s := rfl
  have hL_pos : 0 < L := by omega
  let J : ℝ → ℝ := fun x ↦ parryJump α x / parryLeftLim α 1
  have hJ_β : ∀ r : Fin (m - 1), J (upperBetaOrbit β (r.val + 1)) =
      if r.val + 1 < s then (1 / β) ^ (r.val + 1)
      else (1 / β) ^ (r.val + 1) / (1 - (1 / β) ^ L) := fun r ↦ by
    dsimp only [J]
    rw [hjump_eq _ (hβ_lt1 (r.val + 1) (by omega)), hlim1_eq, hJ_β_raw r]
  have hSβ_sub : (fun r : Fin (m - 1) ↦ upperBetaOrbit β (r.val + 1)) '' univ ⊆ D := hSβ_eq_D.subset
  let idx0 : Fin (m - 1) := ⟨0, by omega⟩
  let idx1 : Fin (m - 1) := ⟨1, by omega⟩
  have hidx0_val : idx0.val = 0 := rfl
  have hidx1_val : idx1.val = 1 := rfl
  have hidx_ne : idx1 ≠ idx0 := fun h ↦ by
    have := congr_arg Fin.val h; omega
  let xmax : ℝ := upperBetaOrbit α 1
  have hxmax_D : xmax ∈ D := by rw [hD_α]; exact ⟨idx0, trivial, rfl⟩
  have hJ_xmax : J xmax = 1 / α := by simpa [J, xmax, idx0] using hratio_αj idx0
  have hJ_le_max : ∀ x ∈ D, J x ≤ 1 / α ∧ (J x = 1 / α → x = xmax) := by
    rw [hD_α]; rintro _ ⟨j, _, rfl⟩; rw [show J _ = _ from hratio_αj j]
    rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
    · rw [show j = idx0 from Fin.ext hj0]; simp [xmax, idx0]
    · have hlt := pow_lt_pow_right_of_lt_one₀ (by positivity) ((div_lt_one hα0).mpr hα)
        (by omega : 1 < j.val + 1)
      rw [pow_one] at hlt; exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩
  let xsec : ℝ := upperBetaOrbit α 2
  have hxsec_D : xsec ∈ D := by rw [hD_α]; exact ⟨idx1, trivial, rfl⟩
  have hxsec_ne : xsec ≠ xmax := fun heq ↦ hidx_ne (hinj_α trivial trivial heq)
  have hJ_xsec : J xsec = (1 / α) ^ 2 := by simpa [J, xsec, idx1] using hratio_αj idx1
  have hJ_rem_le : ∀ x ∈ D, x ≠ xmax → J x ≤ (1 / α) ^ 2 := by
    rw [hD_α]; rintro _ ⟨j, _, rfl⟩ hne; rw [show J _ = _ from hratio_αj j]
    have hj_ge1 : 1 ≤ j.val := by
      by_contra h0; exact hne (congr_arg (fun k : Fin (m - 1) ↦ upperBetaOrbit α (k.val + 1))
        (Fin.ext (by omega) : j = idx0))
    exact pow_le_pow_of_le_one (by positivity) ((div_lt_one hα0).mpr hα).le (by omega)
  have hdenom_pos : 0 < 1 - (1 / β) ^ L :=
    sub_pos.mpr (pow_lt_one₀ (by positivity) ((div_lt_one hβ0).mpr hβ) hL_pos.ne')
  by_cases hs1 : s = 1
  · have hJ_β_s1 : ∀ r : Fin (m - 1),
        J (upperBetaOrbit β (r.val + 1)) = (1 / β) ^ (r.val + 1) / (1 - (1 / β) ^ L) := fun r ↦ by
      rw [hJ_β r]; simp only [show ¬ r.val + 1 < s by omega, ↓reduceIte]
    have hβ0_D : upperBetaOrbit β 1 ∈ D := hSβ_sub ⟨idx0, trivial, rfl⟩
    have hβ1_D : upperBetaOrbit β 2 ∈ D := hSβ_sub ⟨idx1, trivial, rfl⟩
    have hmax_β : ∀ x ∈ D, J x ≤ J (upperBetaOrbit β 1) := by
      rw [← hSβ_eq_D]; rintro _ ⟨r, _, rfl⟩
      rw [hJ_β_s1 r, show upperBetaOrbit β 1 =
          upperBetaOrbit β (idx0.val + 1) from rfl, hJ_β_s1 idx0]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one (by positivity) ((div_lt_one hβ0).mpr hβ).le (by omega))
        hdenom_pos.le
    have hw1_eq : J (upperBetaOrbit β 1) = 1 / α :=
      le_antisymm (hJ_le_max _ hβ0_D).1 (hJ_xmax ▸ hmax_β xmax hxmax_D)
    have hxmax_eq_β1 : upperBetaOrbit β 1 = xmax := (hJ_le_max _ hβ0_D).2 hw1_eq
    have hβ2_ne : upperBetaOrbit β 2 ≠ xmax := fun heq ↦
      hidx_ne (hinj_β trivial trivial (heq.trans hxmax_eq_β1.symm))
    have hrem_β : ∀ x ∈ D, x ≠ xmax → J x ≤ J (upperBetaOrbit β 2) := by
      rw [← hSβ_eq_D]; rintro _ ⟨r, _, rfl⟩ hne; dsimp only at hne ⊢
      have hr_ge1 : 1 ≤ r.val := by
        by_contra h0
        exact hne ((congr_arg (fun k : Fin (m - 1) ↦ upperBetaOrbit β (k.val + 1))
          (Fin.ext (by omega) : r = idx0)).trans hxmax_eq_β1)
      rw [hJ_β_s1 r, show upperBetaOrbit β 2 =
          upperBetaOrbit β (idx1.val + 1) from rfl, hJ_β_s1 idx1]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one (by positivity) ((div_lt_one hβ0).mpr hβ).le (by omega))
        hdenom_pos.le
    have hw2_eq : J (upperBetaOrbit β 2) = (1 / α) ^ 2 :=
      le_antisymm (hJ_rem_le _ hβ1_D hβ2_ne) (hJ_xsec ▸ hrem_β xsec hxsec_D hxsec_ne)
    rw [show upperBetaOrbit β 1 = upperBetaOrbit β (idx0.val + 1) from rfl, hJ_β_s1 idx0] at hw1_eq
    rw [show upperBetaOrbit β 2 = upperBetaOrbit β (idx1.val + 1) from rfl, hJ_β_s1 idx1] at hw2_eq
    rw [hidx0_val, zero_add, pow_one] at hw1_eq
    rw [hidx1_val] at hw2_eq
    have hdiv_eq : ((1 / β) / (1 - (1 / β) ^ L)) /
        ((1 / β) ^ 2 / (1 - (1 / β) ^ L)) = (1 / α) / (1 / α) ^ 2 := by rw [hw1_eq, hw2_eq]
    field_simp [hα0.ne', hβ0.ne', hdenom_pos.ne'] at hdiv_eq; linarith
  · have hs_ge2 : 2 ≤ s := by omega
    obtain ⟨rmax, _, hrmax⟩ : ∃ r : Fin (m - 1), r ∈ univ ∧
        upperBetaOrbit β (r.val + 1) = xmax := by rwa [← hSβ_eq_D] at hxmax_D
    have hJs_val : J (upperBetaOrbit β s) = (1 / β) ^ s / (1 - (1 / β) ^ L) := by
      simpa [s] using hJ_β s₀
    have hrmax_eq : rmax = s₀ := by
      by_contra hne
      have hval := hrmax ▸ hJ_xmax; rw [hJ_β rmax] at hval; split_ifs at hval with hrs
      · have hle : (1 / β) ^ (rmax.val + 1) ≤ 1 / β := by
          simpa using pow_le_pow_of_le_one (by positivity) ((div_lt_one hβ0).mpr hβ).le
            (by omega : 1 ≤ rmax.val + 1)
        linarith [one_div_lt_one_div_of_lt hα0 hαβ]
      · have hr_gt : s < rmax.val + 1 := by have := Fin.val_ne_of_ne hne; omega
        have hJs_le : J (upperBetaOrbit β s) ≤ 1 / α :=
          (hJ_le_max _ (hSβ_sub ⟨s₀, trivial, rfl⟩)).1
        linarith [div_lt_div_of_pos_right
          (pow_lt_pow_right_of_lt_one₀ (by positivity) ((div_lt_one hβ0).mpr hβ) hr_gt) hdenom_pos]
    have hxmax_eq_βs : upperBetaOrbit β s = xmax := by simpa [hrmax_eq, s] using hrmax
    have hw_s : (1 / β) ^ s / (1 - (1 / β) ^ L) = 1 / α := by
      rw [← hJs_val, hxmax_eq_βs, hJ_xmax]
    have hβ1_D : upperBetaOrbit β 1 ∈ D := hSβ_sub ⟨idx0, trivial, rfl⟩
    have hβ1_ne : upperBetaOrbit β 1 ≠ xmax := fun heq ↦ by
      have hfeq := hinj_β (x₁ := idx0) trivial (x₂ := s₀) trivial
        (by simpa [idx0, s] using heq.trans hxmax_eq_βs.symm)
      have := congr_arg Fin.val hfeq; omega
    have hw_1 : J (upperBetaOrbit β 1) = 1 / β := by
      have h := hJ_β idx0
      rw [hidx0_val, zero_add, ite_eq_left_iff.mpr (fun hn ↦ (hn (by omega)).elim), pow_one] at h
      exact h
    have hrem_le_β1 : ∀ x ∈ D, x ≠ xmax → J x ≤ 1 / β := by
      rw [← hSβ_eq_D]; rintro _ ⟨r, _, rfl⟩ hne; dsimp only at hne ⊢
      have hr_ne_s0 : r ≠ s₀ := fun heq ↦ by subst heq; exact hne hxmax_eq_βs
      rw [hJ_β r]; split_ifs with hrs
      · simpa using pow_le_pow_of_le_one (by positivity) ((div_lt_one hβ0).mpr hβ).le
          (by omega : 1 ≤ r.val + 1)
      · have hr_ge : s + 1 ≤ r.val + 1 := by have := Fin.val_ne_of_ne hr_ne_s0; omega
        calc (1 / β) ^ (r.val + 1) / (1 - (1 / β) ^ L)
            ≤ (1 / β) ^ (s + 1) / (1 - (1 / β) ^ L) := div_le_div_of_nonneg_right
                (pow_le_pow_of_le_one (by positivity) ((div_lt_one hβ0).mpr hβ).le hr_ge)
                hdenom_pos.le
          _ = (1 / β) * ((1 / β) ^ s / (1 - (1 / β) ^ L)) := by rw [pow_succ']; ring
          _ = (1 / β) * (1 / α) := by rw [hw_s]
          _ ≤ 1 / β := mul_le_of_le_one_right (by positivity) ((div_lt_one hα0).mpr hα).le
    have hβ_inv_eq : 1 / β = (1 / α) ^ 2 := by
      have h1 := hJ_rem_le _ hβ1_D hβ1_ne; rw [hw_1] at h1
      exact le_antisymm h1 (hJ_xsec ▸ hrem_le_β1 xsec hxsec_D hxsec_ne)
    have hβ_sq : β = α ^ 2 := by field_simp [hα0.ne', hβ0.ne'] at hβ_inv_eq; exact hβ_inv_eq.symm
    have hIco_sum : ∑ j ∈ Finset.Ico 1 m, (1 / α) ^ j = (1 - (1 / α) ^ (m - 1)) / (α - 1) := by
      rw [show ∑ j ∈ Finset.Ico 1 m, (1 / α) ^ j =
          (1 / α) * ∑ k ∈ Finset.range (m - 1), (1 / α) ^ k by
        rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k, pow_succ'],
        geom_sum_eq ((div_lt_one hα0).mpr hα).ne]
      field_simp [hα0.ne', (sub_pos.mpr hα).ne', (sub_neg.mpr hα).ne]; ring
    have hα_pow_eq : α ^ m = α + 1 := by
      have h1 := hsum_β; rw [hβ_sq, hIco_sum, one_div_pow] at h1
      have hα2_sub : α ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [(sub_pos.mpr hα).ne', hα2_sub, (pow_pos hα0 (m - 1)).ne'] at h1
      have hm_split : α ^ (m - 1) * α = α ^ m := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
      nlinarith
    have hα_lt2 : α < 2 := by
      by_contra hge2; push Not at hge2
      linarith [(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hge2 2) hα0.le).trans
        ((pow_succ α 2).symm ▸ pow_le_pow_right₀ hα.le hm3)]
    have horb_k : ∀ k : ℕ, 1 ≤ k → k ≤ m →
        upperBetaOrbit α k = α ^ (k - 1) * (α - 1) ∧ upperBetaOrbit α k < 1 := by
      intro k hk1 hkm; induction k with
      | zero => omega
      | succ d ih =>
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · have hc : ⌈α⌉₊ = 2 := le_antisymm (Nat.ceil_le.mpr (by norm_num; exact hα_lt2.le))
            (Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr (by simpa using hα)))
          rw [zero_add, upperBetaOrbit_one, hc]; norm_num; linarith
        · have hprod : α * upperBetaOrbit α d = α ^ d * (α - 1) := by
            rw [(ih hd_pos (by omega)).1, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd_pos]
          have hprod_lt1 : α ^ d * (α - 1) < 1 := by
            have h1 := mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hα.le (by omega : d ≤ m - 1)) (sub_pos.mpr hα).le
            have h2 : α ^ (m - 1) * (α - 1) = α ^ m - α ^ (m - 1) := by
              rw [mul_sub, mul_one, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
            linarith [show α < α ^ (m - 1) by
              simpa using pow_lt_pow_right₀ hα (by omega : 1 < m - 1)]
          have hceil1 : ⌈α * upperBetaOrbit α d⌉₊ = 1 := by
            rw [hprod]; exact le_antisymm (Nat.ceil_le.mpr (by simpa using hprod_lt1.le))
              (Nat.one_le_iff_ne_zero.mpr
                (Nat.ceil_pos.mpr (mul_pos (pow_pos hα0 d) (sub_pos.mpr hα))).ne')
          rw [upperBetaOrbit_succ, upperBetaMap_apply, hceil1, hprod]; simp [hprod_lt1]
    exact (horb_k m (by omega) le_rfl).2.ne horb_αm

/-- **Huang–Wang Rényi–Parry Measure Coincidence Theorem (ordered non-integer case)**:
for non-integer real numbers $1 < \alpha < \beta$, `parryMeasure α = parryMeasure β` if and only if
$\beta = \alpha + 1$ and $\alpha^2 = p\alpha + q$ for integers $1 \le q \le p$. -/
theorem parryMeasure_eq_iff_of_lt {α β : ℝ} (hα : 1 < α) (hαβ : α < β)
    (hα_not_nat : ∀ m : ℕ, α ≠ (m : ℝ)) (hβ_not_nat : ∀ m : ℕ, β ≠ (m : ℝ)) :
    parryMeasure α = parryMeasure β ↔
      β = α + 1 ∧ ∃ p q : ℕ, 1 ≤ q ∧ q ≤ p ∧ α ^ 2 = (p : ℝ) * α + (q : ℝ) := by
  refine ⟨fun heq ↦ ?_, fun ⟨hβ_eq, p, q, hq1, hqp, hquad⟩ ↦
    parryMeasure_eq_of_quadratic_step hα hβ_eq hq1 hqp hquad⟩
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ : 1 < β := hα.trans hαβ
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hdens : EqOn (parryDensity α) (parryDensity β) (Ico 0 1) :=
    (parryMeasure_eq_iff_eqOn_parryDensity hα hβ).mp heq
  have hlim1_eq : parryLeftLim α 1 = parryLeftLim β 1 :=
    tendsto_nhds_unique (tendsto_parryDensity_nhdsLT hα zero_lt_one)
      ((tendsto_parryDensity_nhdsLT hβ zero_lt_one).congr'
        (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun y hy ↦ (hdens ⟨hy.1.le, hy.2⟩).symm))
  have hjump_eq : ∀ x ∈ Ioo (0 : ℝ) 1, parryJump α x = parryJump β x := fun x hx ↦ by
    have hleft : parryLeftLim α x = parryLeftLim β x :=
      tendsto_nhds_unique (tendsto_parryDensity_nhdsLT hα hx.1)
        ((tendsto_parryDensity_nhdsLT hβ hx.1).congr'
          (mem_of_superset (Ioo_mem_nhdsLT hx.1) fun y hy ↦
            (hdens ⟨hy.1.le, hy.2.trans hx.2⟩).symm))
    rw [parryJump_def, parryJump_def, hleft, hdens ⟨hx.1.le, hx.2⟩]
  have hZα_ne : parryNormConst α ≠ 0 := (parryNormConst_pos_of_one_lt hα).ne'
  have hZβ_ne : parryNormConst β ≠ 0 := (parryNormConst_pos_of_one_lt hβ).ne'
  have hratio0_eq : parryDensity α 0 / parryLeftLim α 1 =
      parryDensity β 0 / parryLeftLim β 1 := by rw [hdens ⟨le_rfl, zero_lt_one⟩, hlim1_eq]
  have hex_α : ∃ n : ℕ, 1 ≤ n ∧ upperBetaOrbit α n = 1 := by
    by_contra hno; push Not at hno
    have hleft_α1 : unnormParryLeftLim α 1 = 1 := by
      rw [unnormParryLeftLim_def, (summable_unnormParryLeftLim_term hα 1).tsum_eq_zero_add,
        upperBetaOrbit_zero, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim), pow_zero, one_mul,
        show (∑' n : ℕ, (1 / α) ^ (n + 1) *
            (if 1 ≤ upperBetaOrbit α (n + 1) then (1 : ℝ) else 0)) = 0 by
          rw [show (fun n : ℕ ↦ (1 / α) ^ (n + 1) *
              (if 1 ≤ upperBetaOrbit α (n + 1) then (1 : ℝ) else 0)) = fun _ ↦ 0 from
            funext fun n ↦ by
              have hlt1 := lt_of_le_of_ne (upperBetaOrbit_le_one hα0 (n + 1))
                (hno (n + 1) (by omega))
              simp only [not_le.mpr hlt1, ↓reduceIte, mul_zero], tsum_zero], add_zero]
    have hα_side : parryDensity α 0 / parryLeftLim α 1 = α / (α - 1) := by
      rw [parryDensity_def, parryLeftLim_def, div_div_div_cancel_right₀ hZα_ne,
        unnormParryDensity_zero_eq hα, hleft_α1, div_one]
    have hβ_side : parryDensity β 0 / parryLeftLim β 1 ≤ β / (β - 1) := by
      rw [parryDensity_def, parryLeftLim_def, div_div_div_cancel_right₀ hZβ_ne,
        unnormParryDensity_zero_eq hβ]
      exact div_le_self (div_nonneg hβ0.le (sub_pos.mpr hβ).le) (one_le_unnormParryLeftLim_one hβ)
    have hlt_frac : β / (β - 1) < α / (α - 1) := by
      rw [show β / (β - 1) = 1 + 1 / (β - 1) by field_simp [(sub_pos.mpr hβ).ne']; ring,
        show α / (α - 1) = 1 + 1 / (α - 1) by field_simp [(sub_pos.mpr hα).ne']; ring]
      linarith [one_div_lt_one_div_of_lt (sub_pos.mpr hα) (by linarith : α - 1 < β - 1)]
    linarith
  obtain ⟨m, hm2, horb_αm, hmem_α, hinj_α, hD_α, hD_ncard, hratio_α0, hratio_αj⟩ :=
    periodic_upperBetaOrbit_jump_profile hα hα_not_nat hex_α
  have hβ_not_one : ∀ n : ℕ, 1 ≤ n → upperBetaOrbit β n ≠ 1 := by
    by_contra hex_β; push Not at hex_β
    obtain ⟨k, _, _, _, _, _, hD_ncard_β, hratio_β0, _⟩ :=
      periodic_upperBetaOrbit_jump_profile hβ hβ_not_nat hex_β
    have hD_sets_eq : {x ∈ Ioo (0 : ℝ) 1 | 0 < parryJump α x} =
        {x ∈ Ioo (0 : ℝ) 1 | 0 < parryJump β x} := by
      ext x; simp only [mem_ofPred_eq]
      exact ⟨fun ⟨hx, hp⟩ ↦ ⟨hx, hjump_eq x hx ▸ hp⟩,
        fun ⟨hx, hp⟩ ↦ ⟨hx, (hjump_eq x hx).symm ▸ hp⟩⟩
    have hkm : k = m := by
      have : m - 1 = k - 1 := by rw [← hD_ncard, hD_sets_eq, hD_ncard_β]
      omega
    rw [hkm] at hratio_β0
    have hsum_eq : ∑ j ∈ Finset.range m, (1 / α) ^ j = ∑ j ∈ Finset.range m, (1 / β) ^ j := by
      rw [← hratio_α0, hratio0_eq, hratio_β0]
    have hsum_gt : ∑ j ∈ Finset.range m, (1 / β) ^ j < ∑ j ∈ Finset.range m, (1 / α) ^ j :=
      Finset.sum_lt_sum
        (fun j _ ↦ pow_le_pow_left₀ (by positivity) (one_div_lt_one_div_of_lt hα0 hαβ).le j)
        ⟨1, Finset.mem_range.mpr hm2, by simpa using one_div_lt_one_div_of_lt hα0 hαβ⟩
    linarith
  have hβ_lt1 : ∀ n : ℕ, 1 ≤ n → upperBetaOrbit β n ∈ Ioo (0 : ℝ) 1 := fun n hn1 ↦
    ⟨upperBetaOrbit_pos hβ0 n, lt_of_le_of_ne (upperBetaOrbit_le_one hβ0 n) (hβ_not_one n hn1)⟩
  have hleft_β1 : unnormParryLeftLim β 1 = 1 := by
    rw [unnormParryLeftLim_def, (summable_unnormParryLeftLim_term hβ 1).tsum_eq_zero_add,
      upperBetaOrbit_zero, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim), pow_zero, one_mul,
      show (∑' n : ℕ, (1 / β) ^ (n + 1) *
          (if 1 ≤ upperBetaOrbit β (n + 1) then (1 : ℝ) else 0)) = 0 by
        rw [show (fun n : ℕ ↦ (1 / β) ^ (n + 1) *
            (if 1 ≤ upperBetaOrbit β (n + 1) then (1 : ℝ) else 0)) = fun _ ↦ 0 from
          funext fun n ↦ by
            simp only [not_le.mpr (hβ_lt1 (n + 1) (by omega)).2, ↓reduceIte, mul_zero],
          tsum_zero], add_zero]
  have hsum_β : 1 / (β - 1) = ∑ j ∈ Finset.Ico 1 m, (1 / α) ^ j := by
    have hβ_r0 : parryDensity β 0 / parryLeftLim β 1 = 1 + 1 / (β - 1) := by
      rw [parryDensity_def, parryLeftLim_def, div_div_div_cancel_right₀ hZβ_ne,
        unnormParryDensity_zero_eq hβ, hleft_β1, div_one]
      field_simp [(sub_pos.mpr hβ).ne']; ring
    have hα_split : ∑ j ∈ Finset.range m, (1 / α) ^ j =
        1 + ∑ j ∈ Finset.Ico 1 m, (1 / α) ^ j := by
      have h := Finset.sum_range_add_sum_Ico (fun j ↦ (1 / α) ^ j) (by omega : 1 ≤ m)
      rw [Finset.range_one, Finset.sum_singleton, pow_zero] at h; exact h.symm
    linarith [hratio0_eq, hratio_α0, hβ_r0, hα_split]
  have hm_eq2 : m = 2 := by
    by_contra hm_ne2
    exact not_three_le_period_of_parryMeasure_eq hα hαβ (by omega : 3 ≤ m) horb_αm hinj_α hD_α
      hD_ncard hratio_αj hβ_lt1 hleft_β1 hsum_β hjump_eq hlim1_eq
  subst hm_eq2
  rw [show Finset.Ico 1 2 = ({1} : Finset ℕ) from rfl, Finset.sum_singleton, pow_one] at hsum_β
  have hβ_eq : β = α + 1 := by field_simp [(sub_pos.mpr hβ).ne', hα0.ne'] at hsum_β; linarith
  let p : ℕ := ⌈α⌉₊ - 1
  have hb1_eq : upperBetaOrbit α 1 = α - (p : ℝ) := upperBetaOrbit_one α
  have hb1_Ioo : α - (p : ℝ) ∈ Ioo (0 : ℝ) 1 := hb1_eq ▸ hmem_α 1 le_rfl (by omega)
  let y : ℝ := α * (α - (p : ℝ))
  let q : ℕ := ⌈y⌉₊
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hα0 hb1_Ioo.1)).ne'
  have horb2 : upperBetaOrbit α 2 = 1 := horb_αm
  rw [show (2 : ℕ) = 1 + 1 from rfl, upperBetaOrbit_succ, hb1_eq, upperBetaMap_apply] at horb2
  change y - ((q - 1 : ℕ) : ℝ) = 1 at horb2
  have hy_eq_q : y = (q : ℝ) := by
    have hsub : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast Nat.sub_add_cancel hq1
    linarith
  have hquad : α ^ 2 = (p : ℝ) * α + (q : ℝ) := by
    have : α * (α - (p : ℝ)) = (q : ℝ) := hy_eq_q; linarith
  have hq_lt_p1 : (q : ℝ) < (p : ℝ) + 1 :=
    hy_eq_q.symm.trans_lt ((mul_lt_mul'' (by linarith [hb1_Ioo.2]) hb1_Ioo.2 hα0.le
      hb1_Ioo.1.le).trans_eq (mul_one _))
  have hlt_qp : q < p + 1 := by exact_mod_cast hq_lt_p1
  exact ⟨hβ_eq, p, q, hq1, by omega, hquad⟩

/-- **Huang–Wang Rényi–Parry Measure Coincidence Theorem (distinct non-integer bases)**:
for distinct non-integer real numbers $\alpha, \beta > 1$, `parryMeasure α = parryMeasure β` if and
only if either $\beta = \alpha + 1$ with $\alpha^2 = p\alpha + q$ ($1 \le q \le p$), or
$\alpha = \beta + 1$ with $\beta^2 = p\beta + q$ ($1 \le q \le p$). -/
theorem parryMeasure_eq_iff_of_ne {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) (hne : α ≠ β)
    (hα_not_nat : ∀ m : ℕ, α ≠ (m : ℝ)) (hβ_not_nat : ∀ m : ℕ, β ≠ (m : ℝ)) :
    parryMeasure α = parryMeasure β ↔
      (β = α + 1 ∧ ∃ p q : ℕ, 1 ≤ q ∧ q ≤ p ∧ α ^ 2 = (p : ℝ) * α + (q : ℝ)) ∨
      (α = β + 1 ∧ ∃ p q : ℕ, 1 ≤ q ∧ q ≤ p ∧ β ^ 2 = (p : ℝ) * β + (q : ℝ)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [parryMeasure_eq_iff_of_lt hα hlt hα_not_nat hβ_not_nat]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _⟩ ↦ by linarith⟩
  · rw [eq_comm, parryMeasure_eq_iff_of_lt hβ hgt hβ_not_nat hα_not_nat]
    exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨_, _⟩ ↦ by linarith) id⟩

/-- **Huang–Wang Rényi–Parry Measure Coincidence Theorem (general non-integer bases)**:
for non-integer real numbers $\alpha, \beta > 1$, `parryMeasure α = parryMeasure β` if and only if
$\alpha = \beta$, or $\beta = \alpha + 1$ with $\alpha^2 = p\alpha + q$ ($1 \le q \le p$), or
$\alpha = \beta + 1$ with $\beta^2 = p\beta + q$ ($1 \le q \le p$). -/
theorem parryMeasure_eq_iff_of_not_nat {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (hα_not_nat : ∀ m : ℕ, α ≠ (m : ℝ)) (hβ_not_nat : ∀ m : ℕ, β ≠ (m : ℝ)) :
    parryMeasure α = parryMeasure β ↔
      α = β ∨
      (β = α + 1 ∧ ∃ p q : ℕ, 1 ≤ q ∧ q ≤ p ∧ α ^ 2 = (p : ℝ) * α + (q : ℝ)) ∨
      (α = β + 1 ∧ ∃ p q : ℕ, 1 ≤ q ∧ q ≤ p ∧ β ^ 2 = (p : ℝ) * β + (q : ℝ)) := by
  by_cases hne : α = β
  · exact ⟨fun _ ↦ Or.inl hne, fun _ ↦ hne ▸ rfl⟩
  · rw [parryMeasure_eq_iff_of_ne hα hβ hne hα_not_nat hβ_not_nat]
    exact ⟨Or.inr, fun h ↦ h.elim (fun heq ↦ (hne heq).elim) id⟩

private lemma not_monic_quad_of_rat_not_nat {r : ℚ} (hr : 1 < (r : ℝ))
    (hr_not_nat : ∀ m : ℕ, (r : ℝ) ≠ (m : ℝ)) (p q : ℕ) :
    (r : ℝ) ^ 2 ≠ (p : ℝ) * (r : ℝ) + (q : ℝ) := fun hquad ↦ by
  have hq_rat : r ^ 2 = (p : ℚ) * r + (q : ℚ) := by exact_mod_cast hquad
  have hnum_eq : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
  have hint_q : ((r.num : ℚ)) ^ 2 =
      (r.den : ℚ) * ((p : ℚ) * (r.num : ℚ) + (q : ℚ) * (r.den : ℚ)) := by
    calc ((r.num : ℚ)) ^ 2 = (r * (r.den : ℚ)) ^ 2 := by rw [hnum_eq]
      _ = ((p : ℚ) * r + (q : ℚ)) * (r.den : ℚ) ^ 2 := by rw [← hq_rat]; ring
      _ = (r.den : ℚ) * ((p : ℚ) * (r * (r.den : ℚ)) + (q : ℚ) * (r.den : ℚ)) := by ring
      _ = (r.den : ℚ) * ((p : ℚ) * (r.num : ℚ) + (q : ℚ) * (r.den : ℚ)) := by rw [hnum_eq]
  have hint_z : r.num ^ 2 =
      (r.den : ℤ) * ((p : ℤ) * r.num + (q : ℤ) * (r.den : ℤ)) := by exact_mod_cast hint_q
  have hdvd_nat : r.den ∣ r.num.natAbs ^ 2 := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_pow, Int.natCast_natAbs, sq_abs]; exact ⟨_, hint_z⟩
  have hden1 : r.den = 1 := Nat.eq_one_of_dvd_coprimes (r.reduced.pow_left 2) hdvd_nat dvd_rfl
  have hr_int : r = (r.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den r, hden1, Nat.cast_one, div_one]
  have hr_pos : (1 : ℚ) < r := by exact_mod_cast hr
  have hlt_num : (1 : ℤ) < r.num := by exact_mod_cast (hr_int ▸ hr_pos : (1 : ℚ) < r.num)
  refine hr_not_nat r.num.toNat ?_
  rw [hr_int, Rat.cast_intCast]; exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm

/-- No non-integer rational base $\alpha > 1$ shares its Parry measure with any distinct base
$\beta > 1$. -/
theorem parryMeasure_ne_of_rat_of_ne {α : ℚ} {β : ℝ} (hα : 1 < (α : ℝ)) (hβ : 1 < β)
    (hα_not_nat : ∀ m : ℕ, (α : ℝ) ≠ (m : ℝ)) (hne : (α : ℝ) ≠ β) :
    parryMeasure (α : ℝ) ≠ parryMeasure β := fun heq ↦ by
  by_cases hβ_nat : ∃ m : ℕ, β = (m : ℝ)
  · obtain ⟨m, rfl⟩ := hβ_nat
    have hm_gt1 : 1 < m := by exact_mod_cast hβ
    rw [parryMeasure_natCast (by omega : 2 ≤ m), parryMeasure_eq_volume_restrict_iff hα] at heq
    obtain ⟨k, _, hk⟩ := heq; exact hα_not_nat k hk
  · push Not at hβ_nat
    rcases (parryMeasure_eq_iff_of_ne hα hβ hne hα_not_nat hβ_nat).mp heq with
      ⟨_, p, q, _, _, hquad⟩ | ⟨_, p, q, _, _, hquad⟩
    · exact not_monic_quad_of_rat_not_nat hα hα_not_nat p q hquad
    · let r : ℚ := α - 1
      have hr_val : (r : ℝ) = β := by dsimp only [r]; push_cast; linarith
      exact not_monic_quad_of_rat_not_nat (hr_val.symm ▸ hβ) (hr_val.symm ▸ hβ_nat) p q
        (hr_val.symm ▸ hquad)

/-- Concrete golden-ratio coincidence witness:
`parryMeasure ((1 + √5) / 2) = parryMeasure ((3 + √5) / 2)`. -/
theorem parryMeasure_goldenRatio_eq :
    parryMeasure ((1 + Real.sqrt 5) / 2) = parryMeasure ((3 + Real.sqrt 5) / 2) := by
  have hs5 : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 :=
    ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have hα_not_nat : ∀ m : ℕ, (1 + Real.sqrt 5) / 2 ≠ (m : ℝ) := fun m hm ↦ by
    rcases le_or_gt m 1 with hm1 | hm1
    · have : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
      linarith [hs5.1]
    · have : (2 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith [hs5.2]
  have hβ_not_nat : ∀ m : ℕ, (3 + Real.sqrt 5) / 2 ≠ (m : ℝ) := fun m hm ↦ hα_not_nat (m - 1) (by
    rcases m with _ | k
    · norm_num at hm; linarith [hs5.1]
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hm ⊢; linarith)
  refine (parryMeasure_eq_iff_of_lt (by linarith [hs5.1]) (by linarith) hα_not_nat hβ_not_nat).mpr
    ⟨by ring, 1, 1, le_rfl, le_rfl, by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]⟩

end HuangWangCoincidence

end Dynamics
