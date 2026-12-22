/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Radial $\widehat{\mathcal{D}}$-Doubling Measures and Moment-Doubling Equivalence

Develops the Peláez–Rättyä radial doubling class $\widehat{\mathcal{D}}$ for finite positive
Borel measures on `[0, 1)` (`Complex.IsDhatWeight`), establishes strict tail positivity on `(0, 1)`
for nonzero $\widehat{\mathcal{D}}$-weights, proves both directions of the Peláez–Rättyä–Wick
moment-doubling equivalence
`Complex.isDhatWeight_iff_exists_moment_le_mul_two` between $\widehat{\mathcal{D}}$ and
$\omega_n \le C \omega_{2n}$, and records canonical positive and negative witnesses (`volume`,
`Measure.dirac 0`, and `Measure.dirac (1 / 2)`).

## Main declarations

* `Complex.IsDhatWeight`, `Complex.isDhatWeight_def`, `Complex.isDhatWeight_iff`,
  `Complex.isDhatWeight_iff_measureReal`, `Complex.IsDhatWeight.measure_Ico_lt_top`: predicate
  characterizing finite radial $\widehat{\mathcal{D}}$ doubling measures on `[0, 1)`.
* `Complex.IsDhatWeight.pos_Ico_of_pos`: any $\widehat{\mathcal{D}}$-weight with positive mass on
  `[0, 1)` satisfies `0 < ω (Set.Ico r 1)` for all `r ∈ Set.Ioo 0 1`.
* `Complex.isDhatWeight_of_moment_le_mul_two`,
  `Complex.exists_moment_le_mul_two_of_isDhatWeight`,
  `Complex.isDhatWeight_iff_exists_moment_le_mul_two`: complete equivalence between the
  $\widehat{\mathcal{D}}$-doubling condition and moment doubling `ω_n ≤ C * ω_{2n}`.
* `Complex.isDhatWeight_volume`, `Complex.not_isDhatWeight_dirac_zero`,
  `Complex.not_isDhatWeight_dirac_half`, `Complex.not_isDhatWeight_top_smul_dirac_zero`,
  `Complex.not_isDhatWeight_top_smul_volume`: canonical Lebesgue, Dirac, and infinite-measure
  witnesses.

## References

* Yuerang Li, Zipeng Wang, *On the converse of the Shimorin--Peláez--Rättyä--Wick theorem*,
  arXiv:2604.10464 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### 1. The Peláez–Rättyä class `IsDhatWeight` -/

section DhatDef

/-- A Borel measure `ω` on `ℝ` belongs to the radial doubling class $\widehat{\mathcal{D}}$ on
`[0, 1)` if `ω (Ico 0 1) < ⊤` and there exists `C > 0` such that
`(ω.restrict (Ico 0 1)).real (Ico r 1) ≤ C * (ω.restrict (Ico 0 1)).real (Ico ((1 + r) / 2) 1)`
for every `r ∈ Set.Ico 0 1`. -/
def IsDhatWeight (ω : Measure ℝ) : Prop :=
  ω (Ico (0 : ℝ) 1) < ⊤ ∧
    ∃ C > (0 : ℝ), ∀ r ∈ Ico (0 : ℝ) 1,
      (ω.restrict (Ico (0 : ℝ) 1)).real (Ico r 1) ≤
        C * (ω.restrict (Ico (0 : ℝ) 1)).real (Ico ((1 + r) / 2) 1)

/-- Definitional unfolding of `Complex.IsDhatWeight`. -/
theorem isDhatWeight_def (ω : Measure ℝ) :
    IsDhatWeight ω =
      (ω (Ico (0 : ℝ) 1) < ⊤ ∧
        ∃ C > (0 : ℝ), ∀ r ∈ Ico (0 : ℝ) 1,
          (ω.restrict (Ico (0 : ℝ) 1)).real (Ico r 1) ≤
            C * (ω.restrict (Ico (0 : ℝ) 1)).real (Ico ((1 + r) / 2) 1)) :=
  rfl

/-- Characterization of `Complex.IsDhatWeight`. -/
@[simp, grind =]
theorem isDhatWeight_iff {ω : Measure ℝ} :
    IsDhatWeight ω ↔
      ω (Ico (0 : ℝ) 1) < ⊤ ∧
        ∃ C > (0 : ℝ), ∀ r ∈ Ico (0 : ℝ) 1,
          (ω.restrict (Ico (0 : ℝ) 1)).real (Ico r 1) ≤
            C * (ω.restrict (Ico (0 : ℝ) 1)).real (Ico ((1 + r) / 2) 1) :=
  Iff.rfl

/-- Every `IsDhatWeight` assigns finite mass to `[0, 1)`. -/
theorem IsDhatWeight.measure_Ico_lt_top {ω : Measure ℝ} (hω : IsDhatWeight ω) :
    ω (Ico (0 : ℝ) 1) < ⊤ :=
  hω.1

/-- For measures supported on `[0, 1)` (`ω (Ico 0 1)ᶜ = 0`), `IsDhatWeight ω` simplifies to
`ω (Ico 0 1) < ⊤` together with the unrestricted
`ω.real (Ico r 1) ≤ C * ω.real (Ico ((1 + r) / 2) 1)` inequality. -/
theorem isDhatWeight_iff_measureReal {ω : Measure ℝ} (hsupp : ω (Ico (0 : ℝ) 1)ᶜ = 0) :
    IsDhatWeight ω ↔
      ω (Ico (0 : ℝ) 1) < ⊤ ∧
        ∃ C > (0 : ℝ), ∀ r ∈ Ico (0 : ℝ) 1,
          ω.real (Ico r 1) ≤ C * ω.real (Ico ((1 + r) / 2) 1) := by
  have hres : ω.restrict (Ico (0 : ℝ) 1) = ω :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
  simp only [isDhatWeight_iff, hres]

/-- Any `IsDhatWeight` assigning positive mass to `[0, 1)` assigns strictly positive mass to
`Set.Ico r 1` for every `r ∈ Set.Ioo 0 1`. -/
theorem IsDhatWeight.pos_Ico_of_pos {ω : Measure ℝ}
    (hω : IsDhatWeight ω) (hpos0 : 0 < ω (Ico (0 : ℝ) 1)) :
    ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1) := by
  let ν := ω.restrict (Ico (0 : ℝ) 1)
  have _hν_fin : IsFiniteMeasure ν :=
    ⟨by simpa [ν, Measure.restrict_apply_univ] using hω.1⟩
  have hν_pos0 : 0 < ν.real (Ico (0 : ℝ) 1) := by
    have hlt : ν (Ico (0 : ℝ) 1) < ⊤ := measure_lt_top ν _
    have hne : ν (Ico (0 : ℝ) 1) ≠ 0 := by
      simpa [ν, Measure.restrict_apply measurableSet_Ico] using hpos0.ne'
    exact ENNReal.toReal_pos hne hlt.ne
  obtain ⟨_, C, hC0, hC⟩ := hω
  let a : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) ^ k
  have ha_mem : ∀ k : ℕ, a k ∈ Ico (0 : ℝ) 1 := fun k ↦ by
    refine ⟨sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num)), ?_⟩
    exact sub_lt_self 1 (pow_pos (by positivity) k)
  have ha_step : ∀ k : ℕ, (1 + a k) / 2 = a (k + 1) := fun k ↦ by
    dsimp only [a]; rw [pow_succ]; ring
  have hiter : ∀ k : ℕ, ν.real (Ico (0 : ℝ) 1) ≤ C ^ k * ν.real (Ico (a k) 1) := fun k ↦ by
    induction k with
    | zero => simp [a]
    | succ k ih =>
      have hk := hC (a k) (ha_mem k)
      rw [ha_step] at hk
      calc ν.real (Ico (0 : ℝ) 1)
          ≤ C ^ k * ν.real (Ico (a k) 1) := ih
        _ ≤ C ^ k * (C * ν.real (Ico (a (k + 1)) 1)) :=
            mul_le_mul_of_nonneg_left hk (pow_nonneg hC0.le k)
        _ = C ^ (k + 1) * ν.real (Ico (a (k + 1)) 1) := by rw [pow_succ]; ring
  intro r hr
  have hpow_lim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have ha_lim : Tendsto a atTop (𝓝 1) := by
    simpa [a] using tendsto_const_nhds.sub hpow_lim
  obtain ⟨k, hk⟩ := (ha_lim.eventually (Ici_mem_nhds hr.2)).exists
  have hsub : Ico (a k) 1 ⊆ Ico r 1 := Ico_subset_Ico_left hk
  have hν_ak_pos : 0 < ν.real (Ico (a k) 1) := by
    by_contra! hle
    have h0 : ν.real (Ico (a k) 1) = 0 := le_antisymm hle measureReal_nonneg
    have hbad := hiter k
    rw [h0, mul_zero] at hbad
    exact hν_pos0.not_ge hbad
  have hν_r_pos : 0 < ν.real (Ico r 1) := lt_of_lt_of_le hν_ak_pos (measureReal_mono hsub)
  have hν_ne : ν (Ico r 1) ≠ 0 := fun h0 ↦ by
    have : ν.real (Ico r 1) = 0 := by simp [measureReal_def, h0]
    exact hν_r_pos.ne' this
  have hinter : Ico r 1 ∩ Ico (0 : ℝ) 1 = Ico r 1 :=
    inter_eq_left.mpr (Ico_subset_Ico_left hr.1.le)
  have hω_ne : ω (Ico r 1) ≠ 0 := by
    simpa [ν, Measure.restrict_apply measurableSet_Ico, hinter] using hν_ne
  exact pos_iff_ne_zero.mpr hω_ne

end DhatDef

/-! ### 2. Peláez–Rättyä–Wick moment-doubling equivalence -/

section MomentEquivalence

private lemma one_sub_pow_ge_exp_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  have hdiff : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivWithinAt (fun s : ℝ ↦ Real.log (1 - s) + 2 * s)
        (-(1 - t)⁻¹ + 2) (Icc (0 : ℝ) (1 / 2)) t := fun t ht ↦ by
    have h1t : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-(1 - t)⁻¹) t := by
      have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      simpa [neg_div] using hd_sub.log h1t
    have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    convert (hd1.add hd2).hasDerivWithinAt using 2
  have hmono : MonotoneOn (fun t : ℝ ↦ Real.log (1 - t) + 2 * t) (Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t : ℝ ↦ -(1 - t)⁻¹ + 2)
      (convex_Icc (0 : ℝ) (1 / 2)) ?_ ?_ ?_
    · refine ContinuousOn.add (ContinuousOn.log (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ by linarith [ht.2]) (continuousOn_const.mul continuousOn_id)
    · exact fun t ht ↦ (hdiff t (interior_subset ht)).mono interior_subset
    · intro t ht
      rw [interior_Icc] at ht
      have h1t_pos : 0 < 1 - t := by linarith [ht.2]
      have h1t_ge : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
      have hinv : (1 - t)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ h1t_pos zero_lt_two]
        linarith
      linarith
  have h0_le := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0.le, hx1⟩ hx0.le
  simp only [sub_zero, Real.log_one, mul_zero, add_zero] at h0_le
  linarith

/-- **Moment doubling implies $\widehat{\mathcal{D}}$**: if `ω` is a finite Borel measure on
`[0, 1)` with `ω ([r, 1)) > 0` for all `r ∈ (0, 1)` and satisfies `ω_n ≤ C * ω_{2n}` for all
`n ≥ 1`, then `ω ∈ \widehat{\mathcal{D}}`. -/
theorem isDhatWeight_of_moment_le_mul_two {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1))
    {C : ℝ}
    (hmom : ∀ n : ℕ, 1 ≤ n →
      (∫ r in Ico (0 : ℝ) 1, r ^ n ∂ω) ≤ C * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n) ∂ω) :
    IsDhatWeight ω := by
  let ν := ω.restrict (Ico (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := inferInstance
  let C' : ℝ := max C 1
  have hC'1 : 1 ≤ C' := le_max_right C 1
  have hC'0 : 0 < C' := zero_lt_one.trans_le hC'1
  have hmom' : ∀ n : ℕ, 1 ≤ n →
      (∫ r, r ^ n ∂ν) ≤ C' * ∫ r, r ^ (2 * n) ∂ν := fun n hn ↦ by
    have hnn : 0 ≤ ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n) ∂ω :=
      setIntegral_nonneg measurableSet_Ico fun r hr ↦ pow_nonneg hr.1 (2 * n)
    exact (hmom n hn).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hnn)
  have h34_pos : 0 < ν.real (Ico (3 / 4 : ℝ) 1) := by
    have hne : ω (Ico (3 / 4 : ℝ) 1) ≠ 0 := (hpos (3 / 4) (by norm_num)).ne'
    have hinter : Ico (3 / 4 : ℝ) 1 ∩ Ico (0 : ℝ) 1 = Ico (3 / 4 : ℝ) 1 :=
      inter_eq_left.mpr (Ico_subset_Ico_left (by norm_num))
    have hν_ne : ν (Ico (3 / 4 : ℝ) 1) ≠ 0 := by
      simpa [ν, Measure.restrict_apply measurableSet_Ico, hinter] using hne
    exact ENNReal.toReal_pos hν_ne (measure_lt_top ν _).ne
  let D₁ : ℝ := ν.real (Ico (0 : ℝ) 1) / ν.real (Ico (3 / 4 : ℝ) 1)
  let D₂ : ℝ := 2 * C' * (2 * C') ^ 4 * Real.exp 2
  let D : ℝ := max (max D₁ D₂) 1
  have hD0 : 0 < D := zero_lt_one.trans_le (le_max_right _ 1)
  have hlt_top : ω (Ico (0 : ℝ) 1) < ⊤ := by
    simpa [ν, Measure.restrict_apply_univ] using measure_lt_top ν univ
  refine ⟨hlt_top, D, hD0, fun r hr ↦ ?_⟩
  rcases lt_or_ge r (1 / 2) with hr_lo | hr_hi
  · have hs_le : (1 + r) / 2 ≤ 3 / 4 := by linarith
    have hsub : Ico (3 / 4 : ℝ) 1 ⊆ Ico ((1 + r) / 2) 1 := Ico_subset_Ico_left hs_le
    calc ν.real (Ico r 1)
        ≤ ν.real (Ico (0 : ℝ) 1) := measureReal_mono (Ico_subset_Ico_left hr.1)
      _ = D₁ * ν.real (Ico (3 / 4 : ℝ) 1) := by
          dsimp only [D₁]; rw [div_mul_cancel₀ _ h34_pos.ne']
      _ ≤ D₁ * ν.real (Ico ((1 + r) / 2) 1) :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub)
            (div_nonneg measureReal_nonneg h34_pos.le)
      _ ≤ D * ν.real (Ico ((1 + r) / 2) 1) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
            measureReal_nonneg
  · let x : ℝ := 1 - r
    have hx0 : 0 < x := sub_pos.mpr hr.2
    have hx1 : x ≤ 1 / 2 := by dsimp [x]; linarith
    let s : ℝ := (1 + r) / 2
    have hs_eq : s = 1 - x / 2 := by dsimp [s, x]; ring
    have hs0 : 0 ≤ s := by dsimp [s]; linarith [hr.1]
    have hs1 : s < 1 := by dsimp [s]; linarith [hr.2]
    have hlog2C : 0 < Real.log (2 * C') := Real.log_pos (by linarith)
    let k : ℕ := Nat.ceil (2 * Real.log (2 * C') / x) + 1
    have hk1 : 1 ≤ k := Nat.le_add_left 1 _
    have hk_ge : 2 * Real.log (2 * C') / x ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hk_le : (k : ℝ) ≤ 2 * Real.log (2 * C') / x + 2 := by
      have hceil : (Nat.ceil (2 * Real.log (2 * C') / x) : ℝ) <
          2 * Real.log (2 * C') / x + 1 := Nat.ceil_lt_add_one (by positivity)
      dsimp only [k]; push_cast; linarith
    have hs_pow : s ^ k ≤ (2 * C')⁻¹ := by
      have h1 : s ≤ Real.exp (-x / 2) := by
        rw [hs_eq]
        linarith [Real.add_one_le_exp (-x / 2)]
      have hpow_le : s ^ k ≤ (Real.exp (-x / 2)) ^ k :=
        pow_le_pow_left₀ hs0 h1 k
      rw [← Real.exp_natCast_mul] at hpow_le
      have hexp_le : Real.exp ((k : ℝ) * (-x / 2)) ≤ (2 * C')⁻¹ := by
        rw [← Real.exp_log (by linarith : 0 < 2 * C'), ← Real.exp_neg, Real.exp_le_exp]
        have hkx : 2 * Real.log (2 * C') ≤ (k : ℝ) * x := (div_le_iff₀ hx0).mp hk_ge
        linarith
      exact hpow_le.trans hexp_le
    have hint_pow : ∀ m : ℕ, Integrable (fun t : ℝ ↦ t ^ m) ν := fun m ↦ by
      refine (integrable_const (1 : ℝ)).mono' (continuous_pow m).aestronglyMeasurable ?_
      refine (ae_restrict_mem measurableSet_Ico).mono fun t ht ↦ ?_
      rw [Real.norm_of_nonneg (pow_nonneg ht.1 _)]
      exact pow_le_one₀ ht.1 ht.2.le
    have hres_self : ν.restrict (Ico (0 : ℝ) 1) = ν := by
      dsimp only [ν]; rw [Measure.restrict_restrict measurableSet_Ico, inter_self]
    have hsplit : ∫ t, t ^ (2 * k) ∂ν ≤ s ^ k * ∫ t, t ^ k ∂ν + ν.real (Ico s 1) := by
      have hint2k : Integrable (fun t : ℝ ↦ t ^ (2 * k)) ν := hint_pow (2 * k)
      have hdisj : Disjoint (Ico (0 : ℝ) s) (Ico s 1) := by
        rw [Set.disjoint_left]; intro t ht1 ht2; linarith [ht1.2, ht2.1]
      have hunion : Ico (0 : ℝ) s ∪ Ico s 1 = Ico (0 : ℝ) 1 := Ico_union_Ico_eq_Ico hs0 hs1.le
      have hadd : ∫ t in Ico (0 : ℝ) 1, t ^ (2 * k) ∂ν =
          (∫ t in Ico (0 : ℝ) s, t ^ (2 * k) ∂ν) + ∫ t in Ico s 1, t ^ (2 * k) ∂ν := by
        rw [← hunion]
        exact setIntegral_union hdisj measurableSet_Ico hint2k.integrableOn hint2k.integrableOn
      have hlow : ∫ t in Ico (0 : ℝ) s, t ^ (2 * k) ∂ν ≤ s ^ k * ∫ t, t ^ k ∂ν := by
        have hintk : Integrable (fun t : ℝ ↦ s ^ k * t ^ k) ν := (hint_pow k).const_mul _
        have hmono_low : ∫ t in Ico (0 : ℝ) s, t ^ (2 * k) ∂ν ≤
            ∫ t in Ico (0 : ℝ) s, s ^ k * t ^ k ∂ν := by
          refine setIntegral_mono_on hint2k.integrableOn hintk.integrableOn measurableSet_Ico
            fun t ht ↦ ?_
          rw [two_mul, pow_add]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2.le k) (pow_nonneg ht.1 k)
        have hsub_low : ∫ t in Ico (0 : ℝ) s, s ^ k * t ^ k ∂ν ≤
            ∫ t in Ico (0 : ℝ) 1, s ^ k * t ^ k ∂ν :=
          setIntegral_mono_set hintk.integrableOn
            ((ae_restrict_mem measurableSet_Ico).mono fun t ht ↦
              mul_nonneg (pow_nonneg hs0 k) (pow_nonneg ht.1 k))
            (Eventually.of_forall (Ico_subset_Ico_right hs1.le))
        have hfull : ∫ t in Ico (0 : ℝ) 1, s ^ k * t ^ k ∂ν = s ^ k * ∫ t, t ^ k ∂ν := by
          rw [integral_const_mul, hres_self]
        exact hmono_low.trans (hsub_low.trans_eq hfull)
      have hhi : ∫ t in Ico s 1, t ^ (2 * k) ∂ν ≤ ν.real (Ico s 1) := by
        calc ∫ t in Ico s 1, t ^ (2 * k) ∂ν
            ≤ ∫ _t in Ico s 1, (1 : ℝ) ∂ν :=
              setIntegral_mono_on hint2k.integrableOn (integrable_const 1).integrableOn
                measurableSet_Ico fun t ht ↦ pow_le_one₀ (hs0.trans ht.1) ht.2.le
          _ = ν.real (Ico s 1) := by rw [setIntegral_const, smul_eq_mul, mul_one]
      have hres2k : ∫ t, t ^ (2 * k) ∂ν = ∫ t in Ico (0 : ℝ) 1, t ^ (2 * k) ∂ν :=
        congrArg (fun m ↦ ∫ t, t ^ (2 * k) ∂m) hres_self.symm
      rw [hres2k, hadd]
      exact add_le_add hlow hhi
    have hmom_k : ∫ t, t ^ k ∂ν ≤ C' * (s ^ k * ∫ t, t ^ k ∂ν + ν.real (Ico s 1)) :=
      (hmom' k hk1).trans (mul_le_mul_of_nonneg_left hsplit hC'0.le)
    have hnn_k : 0 ≤ ∫ t, t ^ k ∂ν := by
      refine integral_nonneg_of_ae ?_
      exact (ae_restrict_mem measurableSet_Ico).mono fun t ht ↦ pow_nonneg ht.1 k
    have hcs_le : C' * s ^ k * ∫ t, t ^ k ∂ν ≤ (1 / 2 : ℝ) * ∫ t, t ^ k ∂ν := by
      refine mul_le_mul_of_nonneg_right ?_ hnn_k
      calc C' * s ^ k ≤ C' * (2 * C')⁻¹ := mul_le_mul_of_nonneg_left hs_pow hC'0.le
        _ = 1 / 2 := by field_simp [hC'0.ne']
    have hk_bound : ∫ t, t ^ k ∂ν ≤ 2 * C' * ν.real (Ico s 1) := by linarith
    have hr_pos : 0 < r := by linarith
    have hlow_r : r ^ k * ν.real (Ico r 1) ≤ ∫ t, t ^ k ∂ν := by
      have h1 : r ^ k * ν.real (Ico r 1) = ∫ _t in Ico r 1, r ^ k ∂ν := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have h2 : ∫ _t in Ico r 1, r ^ k ∂ν ≤ ∫ t in Ico r 1, t ^ k ∂ν :=
        setIntegral_mono_on (integrable_const _).integrableOn (hint_pow k).integrableOn
          measurableSet_Ico fun t ht ↦ pow_le_pow_left₀ hr_pos.le ht.1 k
      have h3 : ∫ t in Ico r 1, t ^ k ∂ν ≤ ∫ t in Ico (0 : ℝ) 1, t ^ k ∂ν :=
        setIntegral_mono_set (hint_pow k).integrableOn
          ((ae_restrict_mem measurableSet_Ico).mono fun t ht ↦ pow_nonneg ht.1 k)
          (Eventually.of_forall (Ico_subset_Ico_left hr.1))
      exact h1.trans_le (h2.trans (h3.trans_eq (congrArg (fun m ↦ ∫ t, t ^ k ∂m) hres_self)))
    have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
    have hrk_lb : ((2 * C') ^ 4 * Real.exp 2)⁻¹ ≤ r ^ k := by
      have hlog_lb : -((4 : ℝ) * Real.log (2 * C') + 2) ≤ Real.log (r ^ k) := by
        have h1 : -2 * x ≤ Real.log r := by
          simpa [x, sub_sub_cancel] using one_sub_pow_ge_exp_bound hx0 hx1
        have hkx : (k : ℝ) * x ≤ 2 * Real.log (2 * C') + 1 := by
          have hmul := mul_le_mul_of_nonneg_right hk_le hx0.le
          have hdiv : (2 * Real.log (2 * C') / x + 2) * x = 2 * Real.log (2 * C') + 2 * x := by
            field_simp [hx0.ne']
          linarith
        rw [Real.log_pow]
        nlinarith
      have hexp_eq : ((2 * C') ^ 4 * Real.exp 2)⁻¹ =
          Real.exp (-((4 : ℝ) * Real.log (2 * C') + 2)) := by
        rw [mul_inv, ← Real.exp_neg (2 : ℝ), neg_add, Real.exp_add]
        congr 1
        rw [show -((4 : ℝ) * Real.log (2 * C')) = ((4 : ℕ) : ℝ) * (-Real.log (2 * C')) by
          push_cast; ring, Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by linarith), inv_pow]
      rw [hexp_eq, ← Real.exp_log hrk_pos, Real.exp_le_exp]
      exact hlog_lb
    have hD₂ : ν.real (Ico r 1) ≤ D₂ * ν.real (Ico s 1) := by
      have hprod : ((2 * C') ^ 4 * Real.exp 2)⁻¹ * ν.real (Ico r 1) ≤
          2 * C' * ν.real (Ico s 1) :=
        (mul_le_mul_of_nonneg_right hrk_lb measureReal_nonneg).trans (hlow_r.trans hk_bound)
      have hpos_fac : 0 < (2 * C') ^ 4 * Real.exp 2 := by positivity
      calc ν.real (Ico r 1)
          = ((2 * C') ^ 4 * Real.exp 2) *
              (((2 * C') ^ 4 * Real.exp 2)⁻¹ * ν.real (Ico r 1)) := by
            field_simp [hpos_fac.ne']
        _ ≤ ((2 * C') ^ 4 * Real.exp 2) * (2 * C' * ν.real (Ico s 1)) :=
            mul_le_mul_of_nonneg_left hprod hpos_fac.le
        _ = D₂ * ν.real (Ico s 1) := by dsimp only [D₂]; ring
    exact hD₂.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) measureReal_nonneg)

private lemma integral_pow_eq_integral_Ioo_tail {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ∀ᵐ r ∂ν, r ∈ Ico (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    ∫ r, r ^ n ∂ν = ∫ x in Ioo (0 : ℝ) 1, (n : ℝ) * x ^ (n - 1) * ν.real (Ico x 1) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    measurableSet_le measurable_fst measurable_snd
  have hmeas_ker : Measurable (Function.uncurry fun x r : ℝ ↦
      if x ≤ r then ENNReal.ofReal ((n : ℝ) * x ^ (n - 1)) else 0) :=
    Measurable.ite hmeas_set
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fst.pow_const (n - 1))))
      measurable_const
  have htonelli := lintegral_lintegral_swap (μ := μ) (ν := ν) hmeas_ker.aemeasurable
  have hlhs : ∫⁻ r, ∫⁻ x, (if x ≤ r then ENNReal.ofReal ((n : ℝ) * x ^ (n - 1)) else 0) ∂μ ∂ν =
      ∫⁻ r, ENNReal.ofReal (r ^ n) ∂ν := by
    refine lintegral_congr_ae (hsupp.mono fun r hr ↦ ?_)
    dsimp only [μ]
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · have h0 : ∀ x ∈ Ioo (0 : ℝ) 1,
          (if x ≤ 0 then ENNReal.ofReal ((n : ℝ) * x ^ (n - 1)) else 0) = 0 := fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (hx.1.trans_le h) (lt_irrefl 0)
      rw [setLIntegral_congr_fun measurableSet_Ioo h0, lintegral_zero, zero_pow (by omega),
        ENNReal.ofReal_zero]
    · have hsplit : (∫⁻ x in Ioo (0 : ℝ) 1,
          if x ≤ r then ENNReal.ofReal ((n : ℝ) * x ^ (n - 1)) else 0) =
          ∫⁻ x in Ioc (0 : ℝ) r, ENNReal.ofReal ((n : ℝ) * x ^ (n - 1)) := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx1 : x ∈ Ioo (0 : ℝ) 1
        · by_cases hxr : x ≤ r
          · rw [indicator_of_mem hx1, ite_eq_left_iff.mpr (fun h ↦ absurd hxr h),
              indicator_of_mem (⟨hx1.1, hxr⟩ : x ∈ Ioc 0 r)]
          · rw [indicator_of_mem hx1, ite_eq_right_iff.mpr (fun h ↦ absurd h hxr),
              indicator_of_notMem (fun (h : x ∈ Ioc 0 r) ↦ hxr h.2)]
        · rw [indicator_of_notMem hx1,
            indicator_of_notMem (fun (h : x ∈ Ioc 0 r) ↦ hx1 ⟨h.1, h.2.trans_lt hr.2⟩)]
      have hint_Ioc : IntervalIntegrable (fun x : ℝ ↦ (n : ℝ) * x ^ (n - 1)) volume 0 r :=
        (continuous_const.mul (continuous_pow (n - 1))).intervalIntegrable 0 r
      have hint_pos : IntegrableOn (fun x : ℝ ↦ (n : ℝ) * x ^ (n - 1)) (Ioc 0 r) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hr_pos.le).mp hint_Ioc
      have hpow_int : ∫ x in Ioc (0 : ℝ) r, (n : ℝ) * x ^ (n - 1) = r ^ n := by
        rw [← intervalIntegral.integral_of_le hr_pos.le, intervalIntegral.integral_const_mul,
          integral_pow, zero_pow (by omega), sub_zero]
        have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.sub_add_cancel hn, hn1]; field_simp [hn0]
      rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal hint_pos
        ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
          mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hx.1.le _)), hpow_int]
  have hrhs : ∫⁻ x, ∫⁻ r, (if x ≤ r then ENNReal.ofReal ((n : ℝ) * x ^ (n - 1)) else 0) ∂ν ∂μ =
      ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((n : ℝ) * x ^ (n - 1) * ν.real (Ico x 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hae : (fun r : ℝ ↦ if x ≤ r then ENNReal.ofReal ((n : ℝ) * x ^ (n - 1)) else 0) =ᵐ[ν]
        (Ico x 1).indicator (fun _ ↦ ENNReal.ofReal ((n : ℝ) * x ^ (n - 1))) := by
      filter_upwards [hsupp] with r hr
      by_cases hxr : x ≤ r
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxr h),
          indicator_of_mem (⟨hxr, hr.2⟩ : r ∈ Ico x 1)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxr),
          indicator_of_notMem (fun (h : r ∈ Ico x 1) ↦ hxr h.1)]
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ico, lintegral_const,
      Measure.restrict_apply_univ,
      ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hx.1.le (n - 1))),
      ← ENNReal.ofReal_toReal (measure_ne_top ν (Ico x 1)), ← measureReal_def]
  have hint_lhs : Integrable (fun r : ℝ ↦ r ^ n) ν :=
    (integrable_const (1 : ℝ)).mono' (continuous_pow n).aestronglyMeasurable
      (hsupp.mono fun r hr ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg hr.1 _)]; exact pow_le_one₀ hr.1 hr.2.le)
  have hmeas_rhs : AEStronglyMeasurable
      (fun x : ℝ ↦ (n : ℝ) * x ^ (n - 1) * ν.real (Ico x 1)) μ := by
    have hanti : Antitone fun x : ℝ ↦ ν.real (Ico x 1) := fun a b hab ↦
      measureReal_mono (Ico_subset_Ico_left hab)
    exact ((continuous_const.mul (continuous_pow (n - 1))).aestronglyMeasurable).mul
      hanti.measurable.aestronglyMeasurable
  have hlin_eq : ∫⁻ r, ENNReal.ofReal (r ^ n) ∂ν =
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal ((n : ℝ) * x ^ (n - 1) * ν.real (Ico x 1)) := by
    rw [← hlhs, ← htonelli, hrhs]
  rw [integral_eq_lintegral_of_nonneg_ae (hsupp.mono fun r hr ↦ pow_nonneg hr.1 n)
    hint_lhs.aestronglyMeasurable, hlin_eq,
    ← integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hx.1.le _)) measureReal_nonneg)
      hmeas_rhs]

/-- **$\widehat{\mathcal{D}}$ implies moment doubling**: every finite
$\widehat{\mathcal{D}}$-weight `ω` on `[0, 1)` satisfies `ω_n ≤ C * ω_{2n}` for some `C > 0` and
all `n : ℕ`. -/
theorem exists_moment_le_mul_two_of_isDhatWeight {ω : Measure ℝ} (hω : IsDhatWeight ω) :
    ∃ C > (0 : ℝ), ∀ n : ℕ,
      (∫ r in Ico (0 : ℝ) 1, r ^ n ∂ω) ≤ C * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n) ∂ω := by
  obtain ⟨hfin, D, _hD0, hD⟩ := hω
  let ν := ω.restrict (Ico (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by simpa [ν, Measure.restrict_apply_univ] using hfin⟩
  let C : ℝ := max (2 * D) 1
  have hC0 : 0 < C := zero_lt_one.trans_le (le_max_right _ 1)
  refine ⟨C, hC0, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [mul_zero, pow_zero]
    have hnn : 0 ≤ ∫ _r in Ico (0 : ℝ) 1, (1 : ℝ) ∂ω :=
      setIntegral_nonneg measurableSet_Ico fun _ _ ↦ zero_le_one
    exact le_mul_of_one_le_left hnn (le_max_right (2 * D) 1)
  · have hsupp : ∀ᵐ r ∂ν, r ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
    have hres_n : ∫ r in Ico (0 : ℝ) 1, r ^ n ∂ω =
        ∫ x in Ioo (0 : ℝ) 1, (n : ℝ) * x ^ (n - 1) * ν.real (Ico x 1) :=
      integral_pow_eq_integral_Ioo_tail hsupp hn
    have hres_2n : ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n) ∂ω =
        ∫ x in Ioo (0 : ℝ) 1, (2 * n : ℝ) * x ^ (2 * n - 1) * ν.real (Ico x 1) := by
      have h2n := integral_pow_eq_integral_Ioo_tail hsupp (by omega : 1 ≤ 2 * n)
      simpa [Nat.cast_mul, Nat.cast_ofNat] using h2n
    let f2n : ℝ → ℝ := fun x ↦ (2 * n : ℝ) * x ^ (2 * n - 1) * ν.real (Ico x 1)
    let fn : ℝ → ℝ := fun u ↦ (n : ℝ) * u ^ (n - 1) * ν.real (Ico u 1)
    have hanti : Antitone fun x : ℝ ↦ ν.real (Ico x 1) := fun a b hab ↦
      measureReal_mono (Ico_subset_Ico_left hab)
    have hint_f2n : IntegrableOn f2n (Ioo (0 : ℝ) 1) volume := by
      have hmeas : AEStronglyMeasurable f2n (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ((continuous_const.mul (continuous_pow (2 * n - 1))).aestronglyMeasurable).mul
          hanti.measurable.aestronglyMeasurable
      refine (integrable_const ((2 * n : ℝ) * ν.real univ)).mono' hmeas ?_
      refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
      have hnn : 0 ≤ f2n x :=
        mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hx.1.le _)) measureReal_nonneg
      rw [Real.norm_of_nonneg hnn]
      dsimp only [f2n]
      have h1 : x ^ (2 * n - 1) ≤ 1 := pow_le_one₀ hx.1.le hx.2.le
      have h2 : ν.real (Ico x 1) ≤ ν.real univ :=
        measureReal_mono (subset_univ _) (measure_ne_top ν univ)
      calc (2 * n : ℝ) * x ^ (2 * n - 1) * ν.real (Ico x 1)
          ≤ (2 * n : ℝ) * 1 * ν.real univ := by gcongr
        _ = (2 * n : ℝ) * ν.real univ := by rw [mul_one]
    have hint_fn : IntegrableOn fn (Ioo (0 : ℝ) 1) volume := by
      have hmeas : AEStronglyMeasurable fn (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ((continuous_const.mul (continuous_pow (n - 1))).aestronglyMeasurable).mul
          hanti.measurable.aestronglyMeasurable
      refine (integrable_const ((n : ℝ) * ν.real univ)).mono' hmeas ?_
      refine (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_
      have hnn : 0 ≤ fn u :=
        mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hu.1.le _)) measureReal_nonneg
      rw [Real.norm_of_nonneg hnn]
      dsimp only [fn]
      have h1 : u ^ (n - 1) ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
      have h2 : ν.real (Ico u 1) ≤ ν.real univ :=
        measureReal_mono (subset_univ _) (measure_ne_top ν univ)
      calc (n : ℝ) * u ^ (n - 1) * ν.real (Ico u 1)
          ≤ (n : ℝ) * 1 * ν.real univ := by gcongr
        _ = (n : ℝ) * ν.real univ := by rw [mul_one]
    have hmono_set : ∫ x in Ioo (1 / 2 : ℝ) 1, f2n x ≤ ∫ x in Ioo (0 : ℝ) 1, f2n x :=
      setIntegral_mono_set hint_f2n
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
          mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hx.1.le _)) measureReal_nonneg)
        (Eventually.of_forall (Ioo_subset_Ioo_left (by norm_num)))
    let φ : ℝ → ℝ := fun u ↦ (1 + u) / 2
    have himg : φ '' Ioo (0 : ℝ) 1 = Ioo (1 / 2 : ℝ) 1 := by
      ext x
      simp only [mem_image, mem_Ioo, φ]
      constructor
      · rintro ⟨u, hu, rfl⟩; constructor <;> linarith
      · rintro ⟨hx0, hx1⟩; refine ⟨2 * x - 1, ⟨by linarith, by linarith⟩, by ring⟩
    have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (1 / 2) (Ioo (0 : ℝ) 1) u := fun u _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ (1 + s) / 2) (1 / 2) u := by
        simpa using ((hasDerivAt_const u 1).add (hasDerivAt_id u)).div_const 2
      exact hd.hasDerivWithinAt
    have hinj : InjOn φ (Ioo (0 : ℝ) 1) := fun u₁ _ u₂ _ h ↦ by dsimp [φ] at h; linarith
    have hsub_eq : ∫ x in Ioo (1 / 2 : ℝ) 1, f2n x =
        ∫ u in Ioo (0 : ℝ) 1, (1 / 2 : ℝ) * f2n (φ u) := by
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj f2n]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      rw [smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hpt_le : ∀ u ∈ Ioo (0 : ℝ) 1, fn u ≤ (2 * D) * ((1 / 2 : ℝ) * f2n (φ u)) := fun u hu ↦ by
      have hu_ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hD_u := hD u hu_ico
      have hφ_pos : 0 < φ u := by dsimp [φ]; linarith [hu.1]
      have hhalf_le : 1 / 2 ≤ φ u := by dsimp [φ]; linarith [hu.1]
      have hamgm : u ≤ (φ u) ^ 2 := by
        dsimp [φ]
        nlinarith [sq_nonneg (1 - u)]
      have hpow_le : (1 / 2 : ℝ) * u ^ (n - 1) ≤ (φ u) ^ (2 * n - 1) := by
        have hexp : 2 * n - 1 = 1 + 2 * (n - 1) := by omega
        rw [hexp, pow_add, pow_one, pow_mul]
        exact mul_le_mul hhalf_le (pow_le_pow_left₀ hu.1.le hamgm (n - 1))
          (pow_nonneg hu.1.le (n - 1)) hφ_pos.le
      have hf2n_eq : (2 * D) * ((1 / 2 : ℝ) * f2n (φ u)) =
          (2 * D) * ((n : ℝ) * (φ u) ^ (2 * n - 1) * ν.real (Ico ((1 + u) / 2) 1)) := by
        dsimp only [f2n, φ]; ring
      rw [hf2n_eq]
      calc fn u = (n : ℝ) * u ^ (n - 1) * ν.real (Ico u 1) := rfl
        _ ≤ (n : ℝ) * u ^ (n - 1) * (D * ν.real (Ico ((1 + u) / 2) 1)) :=
            mul_le_mul_of_nonneg_left hD_u (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hu.1.le _))
        _ = (2 * D) * ((n : ℝ) * ((1 / 2 : ℝ) * u ^ (n - 1)) * ν.real (Ico ((1 + u) / 2) 1)) := by
            ring
        _ ≤ (2 * D) * ((n : ℝ) * (φ u) ^ (2 * n - 1) * ν.real (Ico ((1 + u) / 2) 1)) := by
            gcongr
    have hint_sub : IntegrableOn (fun u ↦ (2 * D) * ((1 / 2 : ℝ) * f2n (φ u)))
        (Ioo (0 : ℝ) 1) volume := by
      have hint_half : IntegrableOn (fun u ↦ (1 / 2 : ℝ) * f2n (φ u)) (Ioo (0 : ℝ) 1) volume := by
        have hm := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv
          hinj f2n).mp (himg ▸ hint_f2n.mono_set (Ioo_subset_Ioo_left (by norm_num)))
        refine hm.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
        dsimp only
        rw [smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact hint_half.const_mul (2 * D)
    have hmain : ∫ u in Ioo (0 : ℝ) 1, fn u ≤
        (2 * D) * ∫ u in Ioo (0 : ℝ) 1, (1 / 2 : ℝ) * f2n (φ u) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_fn hint_sub measurableSet_Ioo hpt_le
    rw [hres_n, hres_2n]
    calc ∫ u in Ioo (0 : ℝ) 1, fn u
        ≤ (2 * D) * ∫ u in Ioo (0 : ℝ) 1, (1 / 2 : ℝ) * f2n (φ u) := hmain
      _ = (2 * D) * ∫ x in Ioo (1 / 2 : ℝ) 1, f2n x := by rw [← hsub_eq]
      _ ≤ (2 * D) * ∫ x in Ioo (0 : ℝ) 1, f2n x :=
          mul_le_mul_of_nonneg_left hmono_set (by positivity)
      _ ≤ C * ∫ x in Ioo (0 : ℝ) 1, f2n x := by
          refine mul_le_mul_of_nonneg_right (le_max_left (2 * D) 1) ?_
          exact setIntegral_nonneg measurableSet_Ioo fun x hx ↦
            mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hx.1.le _)) measureReal_nonneg

/-- **Peláez–Rättyä–Wick moment-doubling equivalence**: for a finite Borel measure `ω` on `[0, 1)`
with `∀ r ∈ Ioo 0 1, 0 < ω (Ico r 1)`, `IsDhatWeight ω` holds iff
`∃ C > 0, ∀ n, ω_n ≤ C * ω_{2n}`. -/
theorem isDhatWeight_iff_exists_moment_le_mul_two {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1)) :
    IsDhatWeight ω ↔
      ∃ C > (0 : ℝ), ∀ n : ℕ,
        (∫ r in Ico (0 : ℝ) 1, r ^ n ∂ω) ≤ C * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n) ∂ω :=
  ⟨fun hω ↦ exists_moment_le_mul_two_of_isDhatWeight hω,
    fun ⟨_C, _hC, hmom⟩ ↦ isDhatWeight_of_moment_le_mul_two hpos fun n _ ↦ hmom n⟩

end MomentEquivalence

/-! ### 3. Positive and negative witnesses -/

section Witnesses

/-- Positive witness: Lebesgue measure `volume` on `[0, 1)` is a $\widehat{\mathcal{D}}$-weight
with doubling constant `C = 2`. -/
theorem isDhatWeight_volume : IsDhatWeight volume := by
  refine ⟨by simp [Real.volume_Ico], 2, zero_lt_two, fun r hr ↦ ?_⟩
  have hr_le : (1 + r) / 2 ≤ 1 := by linarith [hr.2]
  have h1 : (volume.restrict (Ico (0 : ℝ) 1)).real (Ico r 1) = 1 - r := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ico,
      Ico_inter_Ico, max_eq_left hr.1, min_eq_right le_rfl,
      ← measureReal_def, Real.volume_real_Ico_of_le hr.2.le]
  have h2 : (volume.restrict (Ico (0 : ℝ) 1)).real (Ico ((1 + r) / 2) 1) =
      1 - (1 + r) / 2 := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ico,
      Ico_inter_Ico, max_eq_left (by linarith [hr.1] : (0 : ℝ) ≤ (1 + r) / 2),
      min_eq_right le_rfl, ← measureReal_def, Real.volume_real_Ico_of_le hr_le]
  rw [h1, h2]
  linarith

/-- Negative witness: `Measure.dirac 0` is not a $\widehat{\mathcal{D}}$-weight (even though it
satisfies `ω_n ≤ 2 * ω_{2n}` for all `n`). -/
theorem not_isDhatWeight_dirac_zero : ¬ IsDhatWeight (Measure.dirac (0 : ℝ)) := by
  rintro ⟨_, _C, _, hC⟩
  have h0 := hC 0 ⟨le_rfl, zero_lt_one⟩
  simp only [measureReal_def, Measure.restrict_apply measurableSet_Ico] at h0
  have hleft : (Measure.dirac (0 : ℝ)) (Ico (0 : ℝ) 1 ∩ Ico (0 : ℝ) 1) = 1 := by
    rw [inter_self, Measure.dirac_apply' _ measurableSet_Ico,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 by norm_num), Pi.one_apply]
  have hright : (Measure.dirac (0 : ℝ)) (Ico ((1 + (0 : ℝ)) / 2) 1 ∩ Ico (0 : ℝ) 1) = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_Ico.inter measurableSet_Ico),
      Set.indicator_of_notMem (show ¬ ((0 : ℝ) ∈ Ico ((1 + (0 : ℝ)) / 2) 1 ∩ Ico (0 : ℝ) 1) by
        norm_num)]
  rw [hleft, hright, ENNReal.toReal_one, ENNReal.toReal_zero, mul_zero] at h0
  linarith

/-- Negative witness: `Measure.dirac (1 / 2)` is not a $\widehat{\mathcal{D}}$-weight. -/
theorem not_isDhatWeight_dirac_half : ¬ IsDhatWeight (Measure.dirac (1 / 2 : ℝ)) := by
  rintro ⟨_, _C, _, hC⟩
  have hhalf := hC (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [measureReal_def, Measure.restrict_apply measurableSet_Ico] at hhalf
  have hleft : (Measure.dirac (1 / 2 : ℝ)) (Ico (1 / 2 : ℝ) 1 ∩ Ico (0 : ℝ) 1) = 1 := by
    rw [Measure.dirac_apply' _ (measurableSet_Ico.inter measurableSet_Ico),
      Set.indicator_of_mem (show (1 / 2 : ℝ) ∈ Ico (1 / 2 : ℝ) 1 ∩ Ico (0 : ℝ) 1 by norm_num),
      Pi.one_apply]
  have hright : (Measure.dirac (1 / 2 : ℝ))
      (Ico ((1 + (1 / 2 : ℝ)) / 2) 1 ∩ Ico (0 : ℝ) 1) = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_Ico.inter measurableSet_Ico),
      Set.indicator_of_notMem
        (show ¬ ((1 / 2 : ℝ) ∈ Ico ((1 + (1 / 2 : ℝ)) / 2) 1 ∩ Ico (0 : ℝ) 1) by norm_num)]
  rw [hleft, hright, ENNReal.toReal_one, ENNReal.toReal_zero, mul_zero] at hhalf
  linarith

/-- Negative witness: the infinite point mass `(⊤ : ℝ≥0∞) • Measure.dirac 0` is not a
$\widehat{\mathcal{D}}$-weight. -/
theorem not_isDhatWeight_top_smul_dirac_zero :
    ¬ IsDhatWeight ((⊤ : ℝ≥0∞) • Measure.dirac (0 : ℝ)) := by
  rintro ⟨hfin, _⟩
  have hval : ((⊤ : ℝ≥0∞) • Measure.dirac (0 : ℝ)) (Ico (0 : ℝ) 1) = ⊤ := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ico,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 by norm_num), Pi.one_apply, mul_one]
  exact hfin.ne hval

/-- Negative witness: the infinite measure `(⊤ : ℝ≥0∞) • volume` is not a
$\widehat{\mathcal{D}}$-weight. -/
theorem not_isDhatWeight_top_smul_volume :
    ¬ IsDhatWeight ((⊤ : ℝ≥0∞) • (volume : Measure ℝ)) := by
  rintro ⟨hfin, _⟩
  have hval : ((⊤ : ℝ≥0∞) • (volume : Measure ℝ)) (Ico (0 : ℝ) 1) = ⊤ := by
    rw [smul_apply, smul_eq_mul, Real.volume_Ico]
    norm_num
  exact hfin.ne hval

end Witnesses

end Complex

end
