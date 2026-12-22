module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Density
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Generalized Ratio-of-Uniforms Method on Positive and Real Supports

Formalizes the generalized ratio-of-uniforms (RoU) representation on positive-support (`x > 0`)
and whole-line (`x ∈ ℝ`) kernels: RoU regions, coordinate ratio map, rectangle bounds, region
measures, Jacobian pushforward to the target density, `HasPDF`, and uniform rejection sampling.

## Main declarations

- Positive-support RoU: `ProbabilityTheory.rouRegion`, `ProbabilityTheory.rouRatio`,
  `ProbabilityTheory.rouBoundA`, `ProbabilityTheory.rouBoundBMinus`,
  `ProbabilityTheory.rouBoundBPlus`, `ProbabilityTheory.rouUniformMeasure`,
  `ProbabilityTheory.rouRegion_subset_Ioc_prod_Ioc`, `ProbabilityTheory.volume_rouRegion_eq`,
  `ProbabilityTheory.isProbabilityMeasure_rouUniformMeasure`,
  `ProbabilityTheory.map_rouRatio_rouUniformMeasure_eq`,
  `ProbabilityTheory.hasPDF_rouRatio_rouUniformMeasure`,
  `ProbabilityTheory.cond_uniformMeasure_prod_eq_rouUniformMeasure`,
  `ProbabilityTheory.uniformMeasure_prod_rouRegion_eq`.
- Whole-line RoU & witnesses: `ProbabilityTheory.rouRegionReal`,
  `ProbabilityTheory.rouBoundAReal`, `ProbabilityTheory.rouBoundBMinusReal`,
  `ProbabilityTheory.rouBoundBPlusReal`, `ProbabilityTheory.rouUniformMeasureReal`,
  `ProbabilityTheory.rouRegionReal_subset_Ioc_prod_Icc`,
  `ProbabilityTheory.volume_rouRegionReal_eq`,
  `ProbabilityTheory.map_rouRatio_rouUniformMeasureReal_eq`,
  `ProbabilityTheory.hasPDF_rouRatio_rouUniformMeasureReal`,
  `ProbabilityTheory.cond_uniformMeasure_prod_eq_rouUniformMeasureReal`, plus exponential,
  unit-interval, and symmetric `[-1, 1]` indicator witnesses.

## References

* Aojun Li, Keying Ye, Min Wang, *Objective Bayesian analysis for the generalized exponential
  distribution*, arXiv:2309.13432 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Positive-support generalized ratio-of-uniforms -/

section PositiveSupport

/-- Generalized RoU region for positive-support kernel `h : ℝ → ℝ` and exponent `r : ℝ`. -/
def rouRegion (h : ℝ → ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ (h (p.2 / p.1 ^ r)) ^ (1 / (r + 1))}

/-- Definitional unfolding of `ProbabilityTheory.rouRegion`. -/
theorem rouRegion_def (h : ℝ → ℝ) (r : ℝ) :
    rouRegion h r = {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ (h (p.2 / p.1 ^ r)) ^ (1 / (r + 1))} := by rfl

/-- Membership characterization for `ProbabilityTheory.rouRegion`. -/
@[simp, grind =]
theorem mem_rouRegion_iff (h : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) :
    p ∈ rouRegion h r ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ (h (p.2 / p.1 ^ r)) ^ (1 / (r + 1)) :=
  Iff.rfl

/-- Generalized ratio map `(u, v) ↦ v / u ^ r`. -/
def rouRatio (r : ℝ) (p : ℝ × ℝ) : ℝ := p.2 / p.1 ^ r

/-- Definitional unfolding of `ProbabilityTheory.rouRatio`. -/
theorem rouRatio_def (r : ℝ) : rouRatio r = fun p : ℝ × ℝ ↦ p.2 / p.1 ^ r := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.rouRatio`. -/
@[simp, grind =]
theorem rouRatio_apply (r : ℝ) (p : ℝ × ℝ) : rouRatio r p = p.2 / p.1 ^ r := by rfl

/-- Measurability of `ProbabilityTheory.rouRatio`. -/
@[fun_prop]
theorem measurable_rouRatio (r : ℝ) : Measurable (rouRatio r) :=
  measurable_snd.div (measurable_fst.pow_const r)

/-- Measurability of `ProbabilityTheory.rouRegion` when `h` is measurable. -/
theorem measurableSet_rouRegion {h : ℝ → ℝ} (hh : Measurable h) (r : ℝ) :
    MeasurableSet (rouRegion h r) :=
  (measurableSet_Ioi.preimage measurable_fst).inter
    ((measurableSet_Ioi.preimage measurable_snd).inter
      (measurableSet_le measurable_fst ((hh.comp (measurable_rouRatio r)).pow_const _)))

/-- Positivity of `rouRatio r p` when both coordinates of `p` are positive. -/
theorem rouRatio_pos {r : ℝ} {p : ℝ × ℝ} (hp1 : 0 < p.1) (hp2 : 0 < p.2) : 0 < rouRatio r p :=
  div_pos hp2 (Real.rpow_pos_of_pos hp1 r)

/-- Positivity of `rouRatio r p` for any `p ∈ rouRegion h r`. -/
theorem rouRatio_pos_of_mem_rouRegion {h : ℝ → ℝ} {r : ℝ} {p : ℝ × ℝ} (hp : p ∈ rouRegion h r) :
    0 < rouRatio r p :=
  rouRatio_pos (mem_rouRegion_iff h r p |>.mp hp).1 (mem_rouRegion_iff h r p |>.mp hp).2.1

/-- Recovery identity `v = rouRatio r (u, v) * u ^ r` when `0 < u`. -/
theorem snd_eq_rouRatio_mul_rpow {r : ℝ} {p : ℝ × ℝ} (hp1 : 0 < p.1) :
    p.2 = rouRatio r p * p.1 ^ r := by
  rw [rouRatio_apply, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp1 r).ne']

/-- Horizontal upper bound `a = sup_{x > 0} h(x) ^ (1 / (r + 1))`. -/
def rouBoundA (h : ℝ → ℝ) (r : ℝ) : ℝ := sSup ((fun x : ℝ ↦ (h x) ^ (1 / (r + 1))) '' Ioi 0)

/-- Definitional unfolding of `ProbabilityTheory.rouBoundA`. -/
theorem rouBoundA_def (h : ℝ → ℝ) (r : ℝ) :
    rouBoundA h r = sSup ((fun x : ℝ ↦ (h x) ^ (1 / (r + 1))) '' Ioi 0) := by rfl

/-- Vertical lower bound `b⁻ = inf_{x > 0} x * h(x) ^ (r / (r + 1))`. -/
def rouBoundBMinus (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  sInf ((fun x : ℝ ↦ x * (h x) ^ (r / (r + 1))) '' Ioi 0)

/-- Definitional unfolding of `ProbabilityTheory.rouBoundBMinus`. -/
theorem rouBoundBMinus_def (h : ℝ → ℝ) (r : ℝ) :
    rouBoundBMinus h r = sInf ((fun x : ℝ ↦ x * (h x) ^ (r / (r + 1))) '' Ioi 0) := by rfl

/-- Vertical upper bound `b⁺ = sup_{x > 0} x * h(x) ^ (r / (r + 1))` (for `r > 0`; at `r = 0`,
`0 ^ (0 : ℝ) = 1` makes the image unbounded on `(0, ∞)`). -/
def rouBoundBPlus (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ x * (h x) ^ (r / (r + 1))) '' Ioi 0)

/-- Definitional unfolding of `ProbabilityTheory.rouBoundBPlus`. -/
theorem rouBoundBPlus_def (h : ℝ → ℝ) (r : ℝ) :
    rouBoundBPlus h r = sSup ((fun x : ℝ ↦ x * (h x) ^ (r / (r + 1))) '' Ioi 0) := by rfl

/-- Every `p ∈ rouRegion h r` satisfies `p.1 ≤ rouBoundA h r` when bounded above. -/
theorem mem_rouRegion_le_rouBoundA {h : ℝ → ℝ} {r : ℝ} {p : ℝ × ℝ}
    (hA : BddAbove ((fun x : ℝ ↦ (h x) ^ (1 / (r + 1))) '' Ioi 0))
    (hp : p ∈ rouRegion h r) : p.1 ≤ rouBoundA h r := by
  have hm := (mem_rouRegion_iff h r p).mp hp
  exact hm.2.2.trans
    (rouBoundA_def h r ▸ le_csSup hA ⟨rouRatio r p, rouRatio_pos hm.1 hm.2.1, rfl⟩)

private lemma rpow_le_rpow_div {u y r : ℝ} (hu : 0 < u) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (hle : u ≤ y ^ (1 / (r + 1))) : u ^ r ≤ y ^ (r / (r + 1)) :=
  (Real.rpow_le_rpow hu.le hle hr).trans_eq (by rw [← Real.rpow_mul hy, one_div, inv_mul_eq_div])

/-- Every `p ∈ rouRegion h r` satisfies `p.2 ≤ rouBoundBPlus h r` when `0 ≤ r`, `h ≥ 0` on
`(0, ∞)`, and the vertical bound image is bounded above (nontrivial for `0 < r`, since the image
is unbounded at `r = 0`). -/
theorem mem_rouRegion_le_rouBoundBPlus {h : ℝ → ℝ} {r : ℝ} {p : ℝ × ℝ}
    (hr : 0 ≤ r) (hh : ∀ x > 0, 0 ≤ h x)
    (hB : BddAbove ((fun x : ℝ ↦ x * (h x) ^ (r / (r + 1))) '' Ioi 0))
    (hp : p ∈ rouRegion h r) : p.2 ≤ rouBoundBPlus h r := by
  have hm := (mem_rouRegion_iff h r p).mp hp
  have hx : 0 < rouRatio r p := rouRatio_pos hm.1 hm.2.1
  calc p.2 = rouRatio r p * p.1 ^ r := snd_eq_rouRatio_mul_rpow hm.1
    _ ≤ rouRatio r p * (h (rouRatio r p)) ^ (r / (r + 1)) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_div hm.1 (hh _ hx) hr hm.2.2) hx.le
    _ ≤ rouBoundBPlus h r := rouBoundBPlus_def h r ▸ le_csSup hB ⟨rouRatio r p, hx, rfl⟩

/-- Nonnegativity of `rouBoundBMinus h r` when `h ≥ 0` on `(0, ∞)`. -/
theorem rouBoundBMinus_nonneg {h : ℝ → ℝ} {r : ℝ} (hh : ∀ x > 0, 0 ≤ h x) :
    0 ≤ rouBoundBMinus h r :=
  rouBoundBMinus_def h r ▸ Real.sInf_nonneg
    fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ mul_nonneg hx.le (Real.rpow_nonneg (hh x hx) _)

private lemma rouBoundBMinus_bddBelow {h : ℝ → ℝ} {r : ℝ} (hh : ∀ x > 0, 0 ≤ h x) :
    BddBelow ((fun x : ℝ ↦ x * (h x) ^ (r / (r + 1))) '' Ioi 0) :=
  ⟨0, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ mul_nonneg hx.le (Real.rpow_nonneg (hh x hx) _)⟩

/-- `rouBoundBMinus h r = 0` whenever `x ↦ x * (h x) ^ (r / (r + 1))` tends to `0` along a
nontrivial filter supported on `(0, ∞)`. -/
theorem rouBoundBMinus_eq_zero_of_tendsto {h : ℝ → ℝ} {r : ℝ} {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓟 (Ioi 0)) (hh : ∀ x > 0, 0 ≤ h x)
    (ht : Tendsto (fun x : ℝ ↦ x * (h x) ^ (r / (r + 1))) l (𝓝 0)) :
    rouBoundBMinus h r = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (rouBoundBMinus_nonneg hh)
  rcases (Filter.Eventually.and (Filter.le_principal_iff.mp hl)
    (ht.eventually (gt_mem_nhds hε))).exists with ⟨x, hx, hlt⟩
  rw [zero_add, rouBoundBMinus_def]
  exact (csInf_le (rouBoundBMinus_bddBelow hh) ⟨x, hx, rfl⟩).trans hlt.le

/-- `rouBoundBMinus h r = 0` when `x * (h x) ^ (r / (r + 1)) → 0` as `x → 0⁺`. -/
theorem rouBoundBMinus_eq_zero_of_tendsto_zero {h : ℝ → ℝ} {r : ℝ} (hh : ∀ x > 0, 0 ≤ h x)
    (ht : Tendsto (fun x : ℝ ↦ x * (h x) ^ (r / (r + 1))) (𝓝[>] 0) (𝓝 0)) :
    rouBoundBMinus h r = 0 :=
  @rouBoundBMinus_eq_zero_of_tendsto h r (𝓝[>] 0) (nhdsWithin_Ioi_neBot le_rfl)
    inf_le_right hh ht

/-- `rouBoundBMinus h r = 0` when `0 ≤ r`, `h ≥ 0` on `(0, ∞)`, and `IntegrableOn h (Ioi 0)`. -/
theorem rouBoundBMinus_eq_zero_of_integrableOn {h : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hh : ∀ x > 0, 0 ≤ h x) (hint : IntegrableOn h (Ioi 0)) :
    rouBoundBMinus h r = 0 := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (rouBoundBMinus_nonneg hh)
    rw [zero_add, rouBoundBMinus_def]
    exact (csInf_le (rouBoundBMinus_bddBelow hh) ⟨ε, hε, rfl⟩).trans (by simp)
  · by_contra hne
    have hc : 0 < rouBoundBMinus h r := lt_of_le_of_ne (rouBoundBMinus_nonneg hh) (Ne.symm hne)
    set c := rouBoundBMinus h r; set δ := min (1 : ℝ) c
    have hδ : 0 < δ := lt_min zero_lt_one hc
    have hle : ∀ x ∈ Ioc 0 δ, c * x⁻¹ ≤ h x := fun x hx ↦ by
      have hdiv : c * x⁻¹ ≤ (h x) ^ (r / (r + 1)) := (div_le_iff₀' hx.1).mpr
        (rouBoundBMinus_def h r ▸ csInf_le (rouBoundBMinus_bddBelow hh) ⟨x, hx.1, rfl⟩)
        |>.trans_eq' (by rw [mul_comm, div_eq_inv_mul])
      have hone : 1 ≤ c * x⁻¹ := ((one_le_div hx.1).mpr
        (hx.2.trans (min_le_right 1 c))).trans_eq (by rw [mul_comm, div_eq_inv_mul])
      calc c * x⁻¹ = (c * x⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (c * x⁻¹) ^ ((r + 1) / r) :=
            Real.rpow_le_rpow_of_exponent_le hone ((one_le_div hrpos).mpr (by linarith))
        _ ≤ ((h x) ^ (r / (r + 1))) ^ ((r + 1) / r) :=
            Real.rpow_le_rpow (by positivity) hdiv (by positivity)
        _ = h x := by rw [← Real.rpow_mul (hh x hx.1), show r / (r + 1) * ((r + 1) / r) = 1 by
            field_simp [hrpos.ne', (by linarith : r + 1 ≠ 0)], Real.rpow_one]
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 δ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le]
      refine ((hint.mono_set Ioc_subset_Ioi_self).mono'
        (measurable_const.mul measurable_inv).aestronglyMeasurable ?_ |>.const_mul c⁻¹).congr
        (Filter.Eventually.of_forall fun x ↦ by dsimp; field_simp [hc.ne'])
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      change |c * x⁻¹| ≤ h x
      rw [abs_of_nonneg (mul_nonneg hc.le (inv_nonneg.mpr hx.1.le))]; exact hle x hx
    rw [intervalIntegrable_inv_iff] at hint1
    exact hint1.elim (fun h0 ↦ hδ.ne h0) (fun hmem ↦ hmem Set.left_mem_uIcc)

/-- Strict lower bound `rouBoundBMinus h r < p.2` for `p ∈ rouRegion h r` if
`rouBoundBMinus h r ≤ 0`. -/
theorem mem_rouRegion_rouBoundBMinus_lt {h : ℝ → ℝ} {r : ℝ} {p : ℝ × ℝ}
    (hb : rouBoundBMinus h r ≤ 0) (hp : p ∈ rouRegion h r) : rouBoundBMinus h r < p.2 :=
  hb.trans_lt (mem_rouRegion_iff h r p |>.mp hp).2.1

/-- Lower bound `rouBoundBMinus h r ≤ p.2` for `p ∈ rouRegion h r` if `rouBoundBMinus h r ≤ 0`. -/
theorem mem_rouRegion_rouBoundBMinus_le {h : ℝ → ℝ} {r : ℝ} {p : ℝ × ℝ}
    (hb : rouBoundBMinus h r ≤ 0) (hp : p ∈ rouRegion h r) : rouBoundBMinus h r ≤ p.2 :=
  (mem_rouRegion_rouBoundBMinus_lt hb hp).le

/-- Enclosing rectangle inclusion for the positive-support ratio-of-uniforms region (nontrivial
for `0 < r`, since the vertical upper bound image is unbounded at `r = 0`). -/
theorem rouRegion_subset_Ioc_prod_Ioc {h : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hh : ∀ x > 0, 0 ≤ h x)
    (hA : BddAbove ((fun x : ℝ ↦ (h x) ^ (1 / (r + 1))) '' Ioi 0))
    (hB : BddAbove ((fun x : ℝ ↦ x * (h x) ^ (r / (r + 1))) '' Ioi 0))
    (hb : rouBoundBMinus h r = 0) :
    rouRegion h r ⊆ Ioc 0 (rouBoundA h r) ×ˢ Ioc (rouBoundBMinus h r) (rouBoundBPlus h r) :=
  fun _ hp ↦ ⟨⟨(mem_rouRegion_iff h r _ |>.mp hp).1, mem_rouRegion_le_rouBoundA hA hp⟩,
    ⟨mem_rouRegion_rouBoundBMinus_lt hb.le hp, mem_rouRegion_le_rouBoundBPlus hr hh hB hp⟩⟩

/-- Uniform measure on the positive-support ratio-of-uniforms region `rouRegion h r`. -/
def rouUniformMeasure (h : ℝ → ℝ) (r : ℝ) : Measure (ℝ × ℝ) :=
  ProbabilityTheory.cond volume (rouRegion h r)

/-- Definitional unfolding of `ProbabilityTheory.rouUniformMeasure`. -/
theorem rouUniformMeasure_def (h : ℝ → ℝ) (r : ℝ) :
    rouUniformMeasure h r = ProbabilityTheory.cond volume (rouRegion h r) := by rfl

end PositiveSupport

/-! ### Whole-line generalized ratio-of-uniforms -/

section RealSupport

/-- Generalized RoU region for a whole-line kernel `h : ℝ → ℝ` and exponent `r : ℝ`. -/
def rouRegionReal (h : ℝ → ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 ≤ (h (p.2 / p.1 ^ r)) ^ (1 / (r + 1))}

/-- Definitional unfolding of `ProbabilityTheory.rouRegionReal`. -/
theorem rouRegionReal_def (h : ℝ → ℝ) (r : ℝ) :
    rouRegionReal h r = {p | 0 < p.1 ∧ p.1 ≤ (h (p.2 / p.1 ^ r)) ^ (1 / (r + 1))} := by rfl

/-- Membership characterization for `ProbabilityTheory.rouRegionReal`. -/
@[simp, grind =]
theorem mem_rouRegionReal_iff (h : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) :
    p ∈ rouRegionReal h r ↔ 0 < p.1 ∧ p.1 ≤ (h (p.2 / p.1 ^ r)) ^ (1 / (r + 1)) := Iff.rfl

/-- Measurability of `ProbabilityTheory.rouRegionReal` when `h` is measurable. -/
theorem measurableSet_rouRegionReal {h : ℝ → ℝ} (hh : Measurable h) (r : ℝ) :
    MeasurableSet (rouRegionReal h r) :=
  (measurableSet_Ioi.preimage measurable_fst).inter
    (measurableSet_le measurable_fst ((hh.comp (measurable_rouRatio r)).pow_const _))

/-- Horizontal upper bound `a = sup_{x ∈ ℝ} h(x) ^ (1 / (r + 1))`. -/
def rouBoundAReal (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  sSup (Set.range fun x : ℝ ↦ (h x) ^ (1 / (r + 1)))

/-- Definitional unfolding of `ProbabilityTheory.rouBoundAReal`. -/
theorem rouBoundAReal_def (h : ℝ → ℝ) (r : ℝ) :
    rouBoundAReal h r = sSup (Set.range fun x : ℝ ↦ (h x) ^ (1 / (r + 1))) := by rfl

/-- Vertical lower bound `b⁻ = inf_{x ∈ ℝ} x * h(x) ^ (r / (r + 1))` (for `r > 0`; at `r = 0`,
`0 ^ (0 : ℝ) = 1` makes the range unbounded below on `ℝ`). -/
def rouBoundBMinusReal (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  sInf (Set.range fun x : ℝ ↦ x * (h x) ^ (r / (r + 1)))

/-- Definitional unfolding of `ProbabilityTheory.rouBoundBMinusReal`. -/
theorem rouBoundBMinusReal_def (h : ℝ → ℝ) (r : ℝ) :
    rouBoundBMinusReal h r = sInf (Set.range fun x : ℝ ↦ x * (h x) ^ (r / (r + 1))) := by rfl

/-- Vertical upper bound `b⁺ = sup_{x ∈ ℝ} x * h(x) ^ (r / (r + 1))` (for `r > 0`; at `r = 0`,
`0 ^ (0 : ℝ) = 1` makes the range unbounded above on `ℝ`). -/
def rouBoundBPlusReal (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  sSup (Set.range fun x : ℝ ↦ x * (h x) ^ (r / (r + 1)))

/-- Definitional unfolding of `ProbabilityTheory.rouBoundBPlusReal`. -/
theorem rouBoundBPlusReal_def (h : ℝ → ℝ) (r : ℝ) :
    rouBoundBPlusReal h r = sSup (Set.range fun x : ℝ ↦ x * (h x) ^ (r / (r + 1))) := by rfl

/-- Nonpositivity of `rouBoundBMinusReal h r` whenever the range is bounded below. -/
theorem rouBoundBMinusReal_nonpos {h : ℝ → ℝ} {r : ℝ}
    (hB : BddBelow (Set.range fun x : ℝ ↦ x * (h x) ^ (r / (r + 1)))) :
    rouBoundBMinusReal h r ≤ 0 := rouBoundBMinusReal_def h r ▸ csInf_le hB ⟨0, by simp⟩

/-- Nonnegativity of `rouBoundBPlusReal h r` whenever the range is bounded above. -/
theorem rouBoundBPlusReal_nonneg {h : ℝ → ℝ} {r : ℝ}
    (hB : BddAbove (Set.range fun x : ℝ ↦ x * (h x) ^ (r / (r + 1)))) :
    0 ≤ rouBoundBPlusReal h r := rouBoundBPlusReal_def h r ▸ le_csSup hB ⟨0, by simp⟩

/-- Every `p ∈ rouRegionReal h r` satisfies `p.1 ≤ rouBoundAReal h r` when bounded above. -/
theorem mem_rouRegionReal_le_rouBoundAReal {h : ℝ → ℝ} {r : ℝ} {p : ℝ × ℝ}
    (hA : BddAbove (Set.range fun x : ℝ ↦ (h x) ^ (1 / (r + 1))))
    (hp : p ∈ rouRegionReal h r) : p.1 ≤ rouBoundAReal h r :=
  ((mem_rouRegionReal_iff h r p).mp hp).2.trans
    (rouBoundAReal_def h r ▸ le_csSup hA ⟨rouRatio r p, rfl⟩)

/-- Every `p ∈ rouRegionReal h r` satisfies `p.2 ≤ rouBoundBPlusReal h r` when `0 ≤ r`,
`h ≥ 0` on `ℝ`, and the range is bounded above (nontrivial for `0 < r`, since the range is
unbounded above at `r = 0`). -/
theorem mem_rouRegionReal_le_rouBoundBPlusReal {h : ℝ → ℝ} {r : ℝ} {p : ℝ × ℝ}
    (hr : 0 ≤ r) (hh : ∀ x, 0 ≤ h x)
    (hB : BddAbove (Set.range fun x : ℝ ↦ x * (h x) ^ (r / (r + 1))))
    (hp : p ∈ rouRegionReal h r) : p.2 ≤ rouBoundBPlusReal h r := by
  have hm := (mem_rouRegionReal_iff h r p).mp hp
  rcases le_or_gt 0 (rouRatio r p) with hx | hx
  · calc p.2 = rouRatio r p * p.1 ^ r := snd_eq_rouRatio_mul_rpow hm.1
      _ ≤ rouRatio r p * (h (rouRatio r p)) ^ (r / (r + 1)) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_div hm.1 (hh _) hr hm.2) hx
      _ ≤ rouBoundBPlusReal h r := rouBoundBPlusReal_def h r ▸ le_csSup hB ⟨_, rfl⟩
  · exact ((snd_eq_rouRatio_mul_rpow hm.1).symm ▸
      mul_nonpos_of_nonpos_of_nonneg hx.le (Real.rpow_nonneg hm.1.le r)).trans
      (rouBoundBPlusReal_nonneg hB)

/-- Every `p ∈ rouRegionReal h r` satisfies `rouBoundBMinusReal h r ≤ p.2` when `0 ≤ r`,
`h ≥ 0` on `ℝ`, and the range is bounded below (nontrivial for `0 < r`, since the range is
unbounded below at `r = 0`). -/
theorem mem_rouRegionReal_rouBoundBMinusReal_le {h : ℝ → ℝ} {r : ℝ} {p : ℝ × ℝ}
    (hr : 0 ≤ r) (hh : ∀ x, 0 ≤ h x)
    (hB : BddBelow (Set.range fun x : ℝ ↦ x * (h x) ^ (r / (r + 1))))
    (hp : p ∈ rouRegionReal h r) : rouBoundBMinusReal h r ≤ p.2 := by
  have hm := (mem_rouRegionReal_iff h r p).mp hp
  rcases le_or_gt (rouRatio r p) 0 with hx | hx
  · calc rouBoundBMinusReal h r ≤ rouRatio r p * (h (rouRatio r p)) ^ (r / (r + 1)) :=
          rouBoundBMinusReal_def h r ▸ csInf_le hB ⟨_, rfl⟩
      _ ≤ rouRatio r p * p.1 ^ r :=
          mul_le_mul_of_nonpos_left (rpow_le_rpow_div hm.1 (hh _) hr hm.2) hx
      _ = p.2 := (snd_eq_rouRatio_mul_rpow hm.1).symm
  · exact (rouBoundBMinusReal_nonpos hB).trans ((snd_eq_rouRatio_mul_rpow hm.1).symm ▸
      mul_nonneg hx.le (Real.rpow_nonneg hm.1.le r))

/-- Enclosing rectangle inclusion for `rouRegionReal h r` with closed vertical interval `Icc`
(nontrivial for `0 < r`, since the vertical bound ranges are unbounded at `r = 0`). -/
theorem rouRegionReal_subset_Ioc_prod_Icc {h : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hh : ∀ x, 0 ≤ h x)
    (hA : BddAbove (Set.range fun x : ℝ ↦ (h x) ^ (1 / (r + 1))))
    (hBmin : BddBelow (Set.range fun x : ℝ ↦ x * (h x) ^ (r / (r + 1))))
    (hBmax : BddAbove (Set.range fun x : ℝ ↦ x * (h x) ^ (r / (r + 1)))) :
    rouRegionReal h r ⊆
      Ioc 0 (rouBoundAReal h r) ×ˢ Icc (rouBoundBMinusReal h r) (rouBoundBPlusReal h r) :=
  fun _ hp ↦ ⟨⟨(mem_rouRegionReal_iff h r _ |>.mp hp).1,
      mem_rouRegionReal_le_rouBoundAReal hA hp⟩,
    ⟨mem_rouRegionReal_rouBoundBMinusReal_le hr hh hBmin hp,
      mem_rouRegionReal_le_rouBoundBPlusReal hr hh hBmax hp⟩⟩

/-- Strict enclosing half-open rectangle inclusion for `rouRegionReal h r` whenever `A` and `B₂`
dominate the RoU bounds and `B₁ < rouBoundBMinusReal h r` (nontrivial for `0 < r`, since the
vertical bound ranges are unbounded at `r = 0`). -/
theorem rouRegionReal_subset_Ioc_prod_Ioc {h : ℝ → ℝ} {r A B₁ B₂ : ℝ} (hr : 0 ≤ r)
    (hh : ∀ x, 0 ≤ h x)
    (hA : BddAbove (Set.range fun x : ℝ ↦ (h x) ^ (1 / (r + 1))))
    (hBmin : BddBelow (Set.range fun x : ℝ ↦ x * (h x) ^ (r / (r + 1))))
    (hBmax : BddAbove (Set.range fun x : ℝ ↦ x * (h x) ^ (r / (r + 1))))
    (hAle : rouBoundAReal h r ≤ A) (hB₁ : B₁ < rouBoundBMinusReal h r)
    (hB₂ : rouBoundBPlusReal h r ≤ B₂) :
    rouRegionReal h r ⊆ Ioc 0 A ×ˢ Ioc B₁ B₂ := fun _ hp ↦
  let hm := rouRegionReal_subset_Ioc_prod_Icc hr hh hA hBmin hBmax hp
  ⟨⟨hm.1.1, hm.1.2.trans hAle⟩, ⟨hB₁.trans_le hm.2.1, hm.2.2.trans hB₂⟩⟩

/-- Uniform measure on the whole-line ratio-of-uniforms region `rouRegionReal h r`. -/
def rouUniformMeasureReal (h : ℝ → ℝ) (r : ℝ) : Measure (ℝ × ℝ) :=
  ProbabilityTheory.cond volume (rouRegionReal h r)

/-- Definitional unfolding of `ProbabilityTheory.rouUniformMeasureReal`. -/
theorem rouUniformMeasureReal_def (h : ℝ → ℝ) (r : ℝ) :
    rouUniformMeasureReal h r = ProbabilityTheory.cond volume (rouRegionReal h r) := by rfl

end RealSupport

/-! ### Jacobian Change-of-Variables and Pushforward Theorems -/

section Pushforward

private lemma lintegral_Ioc_rpow_ofReal {r y : ℝ} (hr : -1 < r) (hy : 0 ≤ y) :
    ∫⁻ u in Ioc 0 (y ^ (1 / (r + 1))), ENNReal.ofReal (u ^ r) =
      ENNReal.ofReal (r + 1)⁻¹ * ENNReal.ofReal y := by
  set b := y ^ (1 / (r + 1)); have hb : 0 ≤ b := Real.rpow_nonneg hy _
  have hr1 : 0 < r + 1 := by linarith
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ r) (Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (intervalIntegral.intervalIntegrable_rpow' hr)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ Real.rpow_nonneg hu.1.le r),
    ← intervalIntegral.integral_of_le hb, integral_rpow (Or.inl hr), Real.zero_rpow hr1.ne',
    sub_zero, show b ^ (r + 1) = y by dsimp [b]; rw [one_div, Real.rpow_inv_rpow hy hr1.ne'],
    div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hr1.le)]

private lemma lintegral_rouSet_eq {h : ℝ → ℝ} {r : ℝ} {t : Set ℝ}
    (hr : -1 < r) (hh : Measurable h) (ht : MeasurableSet t) (hnn : ∀ x ∈ t, 0 ≤ h x) :
    ∫⁻ _ in {p : ℝ × ℝ | 0 < p.1 ∧ rouRatio r p ∈ t ∧
        p.1 ≤ (h (rouRatio r p)) ^ (1 / (r + 1))}, (1 : ℝ≥0∞) ∂volume =
      ENNReal.ofReal (r + 1)⁻¹ * ∫⁻ x in t, ENNReal.ofReal (h x) := by
  let A : Set (ℝ × ℝ) := (Prod.fst ⁻¹' Ioi 0) ∩ (rouRatio r ⁻¹' t) ∩
    {p : ℝ × ℝ | p.1 ≤ (h (rouRatio r p)) ^ (1 / (r + 1))}
  have hA : MeasurableSet A := ((measurableSet_Ioi.preimage measurable_fst).inter
    (ht.preimage (measurable_rouRatio r))).inter
    (measurableSet_le measurable_fst ((hh.comp (measurable_rouRatio r)).pow_const _))
  let S : Set (ℝ × ℝ) := (Prod.fst ⁻¹' Ioi 0) ∩ (Prod.snd ⁻¹' t) ∩
    {p : ℝ × ℝ | p.1 ≤ (h p.2) ^ (1 / (r + 1))}
  have hS : MeasurableSet S := ((measurableSet_Ioi.preimage measurable_fst).inter
    (ht.preimage measurable_snd)).inter
    (measurableSet_le measurable_fst ((hh.comp measurable_snd).pow_const _))
  let F : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p ↦ ENNReal.ofReal (p.1 ^ r)
  have hswap : ∀ u : ℝ,
      ∫⁻ v : ℝ, A.indicator (fun _ ↦ 1) (u, v) ∂volume = ∫⁻ x : ℝ, F (u, x) ∂volume := by
    intro u
    rcases le_or_gt u 0 with hu | hu
    · simp [indicator_of_notMem (fun (hmem : (u, _) ∈ A) ↦ not_lt_of_ge hu hmem.1.1),
        show ∀ x : ℝ, F (u, x) = 0 from
          fun x ↦ indicator_of_notMem (fun (hmem : (u, x) ∈ S) ↦ not_lt_of_ge hu hmem.1.1) _]
    · set c := u ^ r; have hc : 0 < c := Real.rpow_pos_of_pos hu r
      have hvol : ENNReal.ofReal c • Measure.map (c * ·) volume = volume := by
        rw [Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc), smul_smul,
          ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_smul]
      have hm : Measurable fun v : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, v) :=
        (measurable_const.indicator hA).comp (measurable_const.prodMk measurable_id)
      calc ∫⁻ v : ℝ, A.indicator (fun _ ↦ 1) (u, v) ∂volume
          = ∫⁻ x : ℝ, ENNReal.ofReal c * A.indicator (fun _ ↦ 1) (u, c * x) ∂volume := by
            conv_lhs => rw [← hvol]
            rw [lintegral_smul_measure, lintegral_map hm (measurable_const_mul c), smul_eq_mul]
            exact (lintegral_const_mul _ (hm.comp (measurable_const_mul c))).symm
        _ = ∫⁻ x : ℝ, F (u, x) ∂volume := lintegral_congr fun x ↦ by
            have hmem : (u, c * x) ∈ A ↔ (u, x) ∈ S := by
              simp [A, S, c, rouRatio_apply, mul_div_cancel_left₀ x hc.ne', hu]
            dsimp [F]; by_cases hx : (u, x) ∈ S <;> simp [hmem, hx, c]
  rw [show {p : ℝ × ℝ | 0 < p.1 ∧ rouRatio r p ∈ t ∧
      p.1 ≤ (h (rouRatio r p)) ^ (1 / (r + 1))} = A by ext p; simp [A, and_assoc]]
  calc ∫⁻ _ in A, (1 : ℝ≥0∞) ∂volume
      = ∫⁻ u : ℝ, ∫⁻ v : ℝ, A.indicator (fun _ ↦ 1) (u, v) ∂volume ∂volume := by
          rw [← lintegral_indicator hA, Measure.volume_eq_prod]
          exact lintegral_prod _ (measurable_const.indicator hA).aemeasurable
    _ = ∫⁻ x : ℝ, ∫⁻ u : ℝ, F (u, x) ∂volume ∂volume := by
          simp_rw [hswap]
          exact lintegral_lintegral_swap
            ((measurable_fst.pow_const r).ennreal_ofReal.indicator hS).aemeasurable
    _ = ∫⁻ x : ℝ, t.indicator (fun y ↦ ENNReal.ofReal (r + 1)⁻¹ * ENNReal.ofReal (h y)) x
          ∂volume := lintegral_congr fun x ↦ by
          by_cases hx : x ∈ t
          · rw [show (fun u : ℝ ↦ F (u, x)) = (Ioc 0 ((h x) ^ (1 / (r + 1)))).indicator
                  (fun u ↦ ENNReal.ofReal (u ^ r)) from funext fun u ↦ by
                classical
                dsimp [F]; rw [indicator_apply, indicator_apply]; simp [S, hx],
              lintegral_indicator measurableSet_Ioc, indicator_of_mem hx]
            exact lintegral_Ioc_rpow_ofReal hr (hnn x hx)
          · simp [F, S, hx]
    _ = ENNReal.ofReal (r + 1)⁻¹ * ∫⁻ x in t, ENNReal.ofReal (h x) := by
          rw [lintegral_indicator ht, lintegral_const_mul _ hh.ennreal_ofReal]

private lemma lintegral_rouRegion_inter_preimage {h : ℝ → ℝ} {r : ℝ} {s : Set ℝ}
    (hr : -1 < r) (hh : Measurable h) (hnn : ∀ x > 0, 0 ≤ h x) (hs : MeasurableSet s) :
    ∫⁻ _ in rouRegion h r ∩ rouRatio r ⁻¹' s, (1 : ℝ≥0∞) ∂volume =
      ENNReal.ofReal (r + 1)⁻¹ * ∫⁻ x in s ∩ Ioi 0, ENNReal.ofReal (h x) := by
  have hset : rouRegion h r ∩ rouRatio r ⁻¹' s = {p : ℝ × ℝ | 0 < p.1 ∧
      rouRatio r p ∈ s ∩ Ioi 0 ∧ p.1 ≤ (h (rouRatio r p)) ^ (1 / (r + 1))} := by
    ext p; simp only [mem_inter_iff, mem_rouRegion_iff, mem_preimage, rouRatio_apply, mem_Ioi]
    exact ⟨fun ⟨⟨a, b, c⟩, d⟩ ↦ ⟨a, ⟨d, div_pos b (Real.rpow_pos_of_pos a r)⟩, c⟩,
      fun ⟨a, ⟨d, e⟩, c⟩ ↦ ⟨⟨a, (div_mul_cancel₀ p.2 (Real.rpow_pos_of_pos a r).ne') ▸
        mul_pos e (Real.rpow_pos_of_pos a r), c⟩, d⟩⟩
  exact hset ▸ lintegral_rouSet_eq hr hh (hs.inter measurableSet_Ioi) fun x hx ↦ hnn x hx.2

private lemma lintegral_rouRegionReal_inter_preimage {h : ℝ → ℝ} {r : ℝ} {s : Set ℝ}
    (hr : -1 < r) (hh : Measurable h) (hnn : ∀ x, 0 ≤ h x) (hs : MeasurableSet s) :
    ∫⁻ _ in rouRegionReal h r ∩ rouRatio r ⁻¹' s, (1 : ℝ≥0∞) ∂volume =
      ENNReal.ofReal (r + 1)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (h x) := by
  rw [show rouRegionReal h r ∩ rouRatio r ⁻¹' s =
      {p : ℝ × ℝ | 0 < p.1 ∧ rouRatio r p ∈ s ∧ p.1 ≤ (h (rouRatio r p)) ^ (1 / (r + 1))} by
    ext p; exact ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨a, c, b⟩, fun ⟨a, b, c⟩ ↦ ⟨⟨a, c⟩, b⟩⟩]
  exact lintegral_rouSet_eq hr hh hs fun x _ ↦ hnn x

/-- Exact Lebesgue volume of `rouRegion h r`: `ENNReal.ofReal ((∫ x in Ioi 0, h x) / (r + 1))`. -/
theorem volume_rouRegion_eq {h : ℝ → ℝ} {r : ℝ} (hr : -1 < r) (hh : Measurable h)
    (hnn : ∀ x > 0, 0 ≤ h x) (hint : IntegrableOn h (Ioi 0)) :
    volume (rouRegion h r) = ENNReal.ofReal ((∫ x in Ioi 0, h x) / (r + 1)) := by
  have hr1 : 0 < r + 1 := by linarith
  have hlint := lintegral_rouRegion_inter_preimage (s := univ) hr hh hnn MeasurableSet.univ
  rw [preimage_univ, inter_univ, setLIntegral_one, univ_inter] at hlint
  rwa [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hr1.le), ← div_eq_inv_mul] at hlint

/-- Strict positivity of `volume (rouRegion h r)` when `0 < ∫ x in Ioi 0, h x`. -/
theorem volume_rouRegion_pos {h : ℝ → ℝ} {r : ℝ} (hr : -1 < r) (hh : Measurable h)
    (hnn : ∀ x > 0, 0 ≤ h x) (hint : IntegrableOn h (Ioi 0)) (hpos : 0 < ∫ x in Ioi 0, h x) :
    0 < volume (rouRegion h r) :=
  (volume_rouRegion_eq hr hh hnn hint).symm ▸ ENNReal.ofReal_pos.mpr (div_pos hpos (by linarith))

/-- `rouUniformMeasure h r` is a probability measure when `-1 < r`, `h ≥ 0` is measurable and
integrable on `(0, ∞)`, and `0 < ∫ x in Ioi 0, h x`. -/
theorem isProbabilityMeasure_rouUniformMeasure {h : ℝ → ℝ} {r : ℝ} (hr : -1 < r)
    (hh : Measurable h) (hnn : ∀ x > 0, 0 ≤ h x) (hint : IntegrableOn h (Ioi 0))
    (hpos : 0 < ∫ x in Ioi 0, h x) : IsProbabilityMeasure (rouUniformMeasure h r) :=
  cond_isProbabilityMeasure_of_finite (volume_rouRegion_pos hr hh hnn hint hpos).ne'
    ((volume_rouRegion_eq hr hh hnn hint).symm ▸ ENNReal.ofReal_ne_top)

private lemma ofReal_div_inv_mul_inv {Z r : ℝ} (hZ : 0 < Z) (hr1 : 0 < r + 1) :
    (ENNReal.ofReal (Z / (r + 1)))⁻¹ * ENNReal.ofReal (r + 1)⁻¹ = ENNReal.ofReal Z⁻¹ := by
  have h1 : ENNReal.ofReal (Z / (r + 1)) = ENNReal.ofReal Z * ENNReal.ofReal (r + 1)⁻¹ := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul hZ.le]
  rw [h1, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hZ).ne') (Or.inl ENNReal.ofReal_ne_top),
    mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr1)).ne'
      ENNReal.ofReal_ne_top, mul_one, ← ENNReal.ofReal_inv_of_pos hZ]

/-- Pushforward of `rouUniformMeasure h r` under `rouRatio r` has density
`h(x) / ∫ y in Ioi 0, h y` on `(0, ∞)` against Lebesgue measure. -/
theorem map_rouRatio_rouUniformMeasure_eq {h : ℝ → ℝ} {r : ℝ} (hr : -1 < r) (hh : Measurable h)
    (hnn : ∀ x > 0, 0 ≤ h x) (hint : IntegrableOn h (Ioi 0)) (hpos : 0 < ∫ x in Ioi 0, h x) :
    (rouUniformMeasure h r).map (rouRatio r) =
      (volume.restrict (Ioi 0)).withDensity
        fun x ↦ ENNReal.ofReal (h x / ∫ y in Ioi 0, h y) := by
  ext s hs
  rw [Measure.map_apply (measurable_rouRatio r) hs, rouUniformMeasure_def,
    cond_apply (measurableSet_rouRegion hh r), withDensity_apply _ hs,
    Measure.restrict_restrict hs]
  have hnum := (setLIntegral_one _).symm.trans (lintegral_rouRegion_inter_preimage hr hh hnn hs)
  rw [hnum, volume_rouRegion_eq hr hh hnn hint, ← mul_assoc,
    ofReal_div_inv_mul_inv hpos (by linarith), ← lintegral_const_mul _ hh.ennreal_ofReal]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun x _ ↦ ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_eq_div]

/-- Existence of a Lebesgue probability density (`HasPDF`) for `rouRatio r` under
`rouUniformMeasure h r`. -/
theorem hasPDF_rouRatio_rouUniformMeasure {h : ℝ → ℝ} {r : ℝ} (hr : -1 < r) (hh : Measurable h)
    (hnn : ∀ x > 0, 0 ≤ h x) (hint : IntegrableOn h (Ioi 0)) (hpos : 0 < ∫ x in Ioi 0, h x) :
    HasPDF (rouRatio r) (rouUniformMeasure h r) volume :=
  HasLaw.hasPDF
    ⟨(measurable_rouRatio r).aemeasurable, by
      rw [map_rouRatio_rouUniformMeasure_eq hr hh hnn hint hpos,
        withDensity_indicator measurableSet_Ioi]⟩
    (((hh.div_const _).ennreal_ofReal).indicator measurableSet_Ioi).aemeasurable

/-- Exact Lebesgue volume of `rouRegionReal h r`: `ENNReal.ofReal ((∫ x, h x) / (r + 1))`. -/
theorem volume_rouRegionReal_eq {h : ℝ → ℝ} {r : ℝ} (hr : -1 < r) (hh : Measurable h)
    (hnn : ∀ x, 0 ≤ h x) (hint : Integrable h volume) :
    volume (rouRegionReal h r) = ENNReal.ofReal ((∫ x, h x) / (r + 1)) := by
  have hr1 : 0 < r + 1 := by linarith
  have hlint := lintegral_rouRegionReal_inter_preimage (s := univ) hr hh hnn MeasurableSet.univ
  rw [preimage_univ, inter_univ, setLIntegral_one, Measure.restrict_univ] at hlint
  rwa [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hr1.le), ← div_eq_inv_mul] at hlint

/-- Strict positivity of `volume (rouRegionReal h r)` when `0 < ∫ x, h x`. -/
theorem volume_rouRegionReal_pos {h : ℝ → ℝ} {r : ℝ} (hr : -1 < r) (hh : Measurable h)
    (hnn : ∀ x, 0 ≤ h x) (hint : Integrable h volume) (hpos : 0 < ∫ x, h x) :
    0 < volume (rouRegionReal h r) :=
  (volume_rouRegionReal_eq hr hh hnn hint).symm ▸
    ENNReal.ofReal_pos.mpr (div_pos hpos (by linarith))

/-- `rouUniformMeasureReal h r` is a probability measure when `-1 < r`, `h ≥ 0` is measurable and
integrable on `ℝ`, and `0 < ∫ x, h x`. -/
theorem isProbabilityMeasure_rouUniformMeasureReal {h : ℝ → ℝ} {r : ℝ} (hr : -1 < r)
    (hh : Measurable h) (hnn : ∀ x, 0 ≤ h x) (hint : Integrable h volume) (hpos : 0 < ∫ x, h x) :
    IsProbabilityMeasure (rouUniformMeasureReal h r) :=
  cond_isProbabilityMeasure_of_finite (volume_rouRegionReal_pos hr hh hnn hint hpos).ne'
    ((volume_rouRegionReal_eq hr hh hnn hint).symm ▸ ENNReal.ofReal_ne_top)

/-- Pushforward of `rouUniformMeasureReal h r` under `rouRatio r` has density
`h(x) / ∫ y, h y` on `ℝ` against Lebesgue measure. -/
theorem map_rouRatio_rouUniformMeasureReal_eq {h : ℝ → ℝ} {r : ℝ} (hr : -1 < r)
    (hh : Measurable h) (hnn : ∀ x, 0 ≤ h x) (hint : Integrable h volume)
    (hpos : 0 < ∫ x, h x) :
    (rouUniformMeasureReal h r).map (rouRatio r) =
      volume.withDensity fun x ↦ ENNReal.ofReal (h x / ∫ y, h y) := by
  ext s hs
  rw [Measure.map_apply (measurable_rouRatio r) hs, rouUniformMeasureReal_def,
    cond_apply (measurableSet_rouRegionReal hh r), withDensity_apply _ hs]
  have hnum := (setLIntegral_one _).symm.trans
    (lintegral_rouRegionReal_inter_preimage hr hh hnn hs)
  rw [hnum, volume_rouRegionReal_eq hr hh hnn hint, ← mul_assoc,
    ofReal_div_inv_mul_inv hpos (by linarith), ← lintegral_const_mul _ hh.ennreal_ofReal]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_eq_div]

/-- Existence of a Lebesgue probability density (`HasPDF`) for `rouRatio r` under
`rouUniformMeasureReal h r`. -/
theorem hasPDF_rouRatio_rouUniformMeasureReal {h : ℝ → ℝ} {r : ℝ} (hr : -1 < r)
    (hh : Measurable h) (hnn : ∀ x, 0 ≤ h x) (hint : Integrable h volume)
    (hpos : 0 < ∫ x, h x) :
    HasPDF (rouRatio r) (rouUniformMeasureReal h r) volume :=
  HasLaw.hasPDF
    ⟨(measurable_rouRatio r).aemeasurable,
      map_rouRatio_rouUniformMeasureReal_eq hr hh hnn hint hpos⟩
    ((hh.div_const _).ennreal_ofReal).aemeasurable

end Pushforward

/-! ### Rejection Sampling from Uniform Enclosing Rectangles -/

section RejectionSampling

private lemma uniformMeasure_prod_eq_smul_Ioc_prod_Ioc {A B₁ B₂ : ℝ} (hA : 0 < A) :
    (TauCeti.Probability.uniformMeasure 0 A).prod (TauCeti.Probability.uniformMeasure B₁ B₂) =
      (ENNReal.ofReal (A * (B₂ - B₁)))⁻¹ • volume.restrict (Ioc 0 A ×ˢ Ioc B₁ B₂) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, TauCeti.Probability.uniformMeasure_eq_smul,
    sub_zero, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_restrict,
    ← Measure.volume_eq_prod, ← ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hA).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hA.le]

private lemma uniformMeasure_prod_eq_smul_Ioc_prod_Icc {A B₁ B₂ : ℝ} (hA : 0 < A) :
    (TauCeti.Probability.uniformMeasure 0 A).prod (TauCeti.Probability.uniformMeasure B₁ B₂) =
      (ENNReal.ofReal (A * (B₂ - B₁)))⁻¹ • volume.restrict (Ioc 0 A ×ˢ Icc B₁ B₂) := by
  rw [uniformMeasure_prod_eq_smul_Ioc_prod_Ioc hA, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  nth_rw 2 [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

private lemma uniformMeasure_prod_subset_eq {S : Set (ℝ × ℝ)} {A B₁ B₂ : ℝ} (hA : 0 < A)
    (hsub : S ⊆ Ioc 0 A ×ˢ Ioc B₁ B₂) :
    ((TauCeti.Probability.uniformMeasure 0 A).prod (TauCeti.Probability.uniformMeasure B₁ B₂)) S =
      volume S / ENNReal.ofReal (A * (B₂ - B₁)) := by
  rw [uniformMeasure_prod_eq_smul_Ioc_prod_Ioc hA, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_Ioc.prod measurableSet_Ioc),
    inter_eq_self_of_subset_left hsub, div_eq_mul_inv, mul_comm]

private lemma cond_uniformMeasure_prod_eq_cond_volume {S R : Set (ℝ × ℝ)} {A B₁ B₂ : ℝ}
    (hA : 0 < A) (hB : B₁ < B₂) (hsub : S ⊆ R) (hS : MeasurableSet S) (hR : MeasurableSet R)
    (hμ_eq : (TauCeti.Probability.uniformMeasure 0 A).prod
        (TauCeti.Probability.uniformMeasure B₁ B₂) =
      (ENNReal.ofReal (A * (B₂ - B₁)))⁻¹ • volume.restrict R) :
    ProbabilityTheory.cond ((TauCeti.Probability.uniformMeasure 0 A).prod
      (TauCeti.Probability.uniformMeasure B₁ B₂)) S = ProbabilityTheory.cond volume S := by
  have hc0 : (ENNReal.ofReal (A * (B₂ - B₁)))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hcTop : (ENNReal.ofReal (A * (B₂ - B₁)))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (mul_pos hA (sub_pos.mpr hB))).ne'
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, hμ_eq, smul_apply, smul_eq_mul,
    Measure.restrict_apply' hR, inter_eq_self_of_subset_left hsub, Measure.restrict_smul,
    Measure.restrict_restrict hS, inter_eq_self_of_subset_left hsub, smul_smul,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hcTop), mul_assoc, mul_left_comm _ (volume S)⁻¹,
    ENNReal.inv_mul_cancel hc0 hcTop, mul_one]

/-- Acceptance probability of positive-support RoU rejection sampling on `(0, A] × (B₁, B₂]`. -/
theorem uniformMeasure_prod_rouRegion_eq {h : ℝ → ℝ} {r A B₁ B₂ : ℝ} (hA : 0 < A)
    (hsub : rouRegion h r ⊆ Ioc 0 A ×ˢ Ioc B₁ B₂) :
    ((TauCeti.Probability.uniformMeasure 0 A).prod
        (TauCeti.Probability.uniformMeasure B₁ B₂)) (rouRegion h r) =
      volume (rouRegion h r) / ENNReal.ofReal (A * (B₂ - B₁)) :=
  uniformMeasure_prod_subset_eq hA hsub

/-- Positive-support RoU rejection sampling: conditioning the product uniform law on
`(0, A] × (B₁, B₂]` upon `rouRegion h r` yields `rouUniformMeasure h r`. -/
theorem cond_uniformMeasure_prod_eq_rouUniformMeasure {h : ℝ → ℝ} {r A B₁ B₂ : ℝ} (hA : 0 < A)
    (hB : B₁ < B₂) (hsub : rouRegion h r ⊆ Ioc 0 A ×ˢ Ioc B₁ B₂) (hh : Measurable h) :
    ProbabilityTheory.cond ((TauCeti.Probability.uniformMeasure 0 A).prod
      (TauCeti.Probability.uniformMeasure B₁ B₂)) (rouRegion h r) = rouUniformMeasure h r :=
  cond_uniformMeasure_prod_eq_cond_volume hA hB hsub (measurableSet_rouRegion hh r)
    (measurableSet_Ioc.prod measurableSet_Ioc) (uniformMeasure_prod_eq_smul_Ioc_prod_Ioc hA)

/-- Acceptance probability of whole-line RoU rejection sampling on `(0, A] × (B₁, B₂]`. -/
theorem uniformMeasure_prod_rouRegionReal_eq {h : ℝ → ℝ} {r A B₁ B₂ : ℝ} (hA : 0 < A)
    (hsub : rouRegionReal h r ⊆ Ioc 0 A ×ˢ Ioc B₁ B₂) :
    ((TauCeti.Probability.uniformMeasure 0 A).prod
        (TauCeti.Probability.uniformMeasure B₁ B₂)) (rouRegionReal h r) =
      volume (rouRegionReal h r) / ENNReal.ofReal (A * (B₂ - B₁)) :=
  uniformMeasure_prod_subset_eq hA hsub

/-- Whole-line RoU rejection sampling: conditioning the product uniform law on
`(0, A] × (B₁, B₂]` upon `rouRegionReal h r` yields `rouUniformMeasureReal h r`. -/
theorem cond_uniformMeasure_prod_eq_rouUniformMeasureReal {h : ℝ → ℝ} {r A B₁ B₂ : ℝ} (hA : 0 < A)
    (hB : B₁ < B₂) (hsub : rouRegionReal h r ⊆ Ioc 0 A ×ˢ Ioc B₁ B₂) (hh : Measurable h) :
    ProbabilityTheory.cond ((TauCeti.Probability.uniformMeasure 0 A).prod
      (TauCeti.Probability.uniformMeasure B₁ B₂)) (rouRegionReal h r) =
      rouUniformMeasureReal h r :=
  cond_uniformMeasure_prod_eq_cond_volume hA hB hsub (measurableSet_rouRegionReal hh r)
    (measurableSet_Ioc.prod measurableSet_Ioc) (uniformMeasure_prod_eq_smul_Ioc_prod_Ioc hA)

/-- Whole-line RoU rejection sampling on a closed vertical box `Ioc 0 A ×ˢ Icc B₁ B₂`. -/
theorem cond_uniformMeasure_prod_eq_rouUniformMeasureReal_of_subset_Icc {h : ℝ → ℝ}
    {r A B₁ B₂ : ℝ} (hA : 0 < A) (hB : B₁ < B₂) (hsub : rouRegionReal h r ⊆ Ioc 0 A ×ˢ Icc B₁ B₂)
    (hh : Measurable h) :
    ProbabilityTheory.cond ((TauCeti.Probability.uniformMeasure 0 A).prod
      (TauCeti.Probability.uniformMeasure B₁ B₂)) (rouRegionReal h r) =
      rouUniformMeasureReal h r :=
  cond_uniformMeasure_prod_eq_cond_volume hA hB hsub (measurableSet_rouRegionReal hh r)
    (measurableSet_Ioc.prod measurableSet_Icc) (uniformMeasure_prod_eq_smul_Ioc_prod_Icc hA)

end RejectionSampling

/-! ### Concrete Witnesses -/

section Witnesses

private lemma measurable_expKernel :
    Measurable fun x : ℝ ↦ if 0 < x then Real.exp (-x) else 0 :=
  Measurable.ite measurableSet_Ioi (Real.continuous_exp.comp continuous_neg).measurable
    measurable_const

private lemma integrableOn_expKernel_Ioi :
    IntegrableOn (fun x : ℝ ↦ if 0 < x then Real.exp (-x) else 0) (Ioi 0) :=
  (integrableOn_exp_neg_Ioi 0).congr_fun
    (fun _ hx ↦ (ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hx) h).symm) measurableSet_Ioi

private lemma setIntegral_expKernel_Ioi :
    (∫ x in Ioi 0, if 0 < x then Real.exp (-x) else 0) = 1 :=
  (setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hx) h).trans integral_exp_neg_Ioi_zero

private lemma expKernel_nonneg : ∀ x > 0, 0 ≤ if 0 < x then Real.exp (-x) else 0 := fun x hx ↦
  (ite_eq_left_iff.mpr fun h ↦ absurd hx h).symm ▸ (Real.exp_pos (-x)).le

/-- Exact Lebesgue volume `ENNReal.ofReal (1 / 2)` of the `r = 1` RoU region for the standard
exponential kernel `fun x ↦ if 0 < x then Real.exp (-x) else 0`. -/
theorem volume_rouRegion_expKernel_one :
    volume (rouRegion (fun x : ℝ ↦ if 0 < x then Real.exp (-x) else 0) 1) =
      ENNReal.ofReal (1 / 2) := by
  rw [volume_rouRegion_eq (by norm_num) measurable_expKernel expKernel_nonneg
    integrableOn_expKernel_Ioi, setIntegral_expKernel_Ioi]; norm_num

/-- Pushforward of `rouUniformMeasure` under `rouRatio 1` for the standard exponential kernel
equals `expMeasure 1`. -/
theorem map_rouRatio_rouUniformMeasure_expKernel_one :
    (rouUniformMeasure (fun x : ℝ ↦ if 0 < x then Real.exp (-x) else 0) 1).map (rouRatio 1) =
      expMeasure 1 := by
  rw [map_rouRatio_rouUniformMeasure_eq (by norm_num) measurable_expKernel expKernel_nonneg
    integrableOn_expKernel_Ioi (by rw [setIntegral_expKernel_Ioi]; exact zero_lt_one),
    setIntegral_expKernel_Ioi, TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi 1]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [mem_Ioi] at hx; simp [hx, hx.le, exponentialPDF_eq]

/-- Horizontal bound `rouBoundA = 1` for the standard exponential kernel at `r = 1`. -/
theorem rouBoundA_expKernel_one :
    rouBoundA (fun x : ℝ ↦ if 0 < x then Real.exp (-x) else 0) 1 = 1 := by
  have hle : ∀ y ∈ (fun x : ℝ ↦ (if 0 < x then Real.exp (-x) else 0) ^ (1 / ((1 : ℝ) + 1))) ''
      Ioi 0, y ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hx) h]
    exact Real.rpow_le_one (Real.exp_pos (-x)).le
      (Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hx])) (by norm_num)
  refine rouBoundA_def _ _ ▸ le_antisymm (csSup_le ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ hle)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hmem := le_csSup ⟨1, hle⟩ ⟨ε, hε, rfl⟩
  dsimp only at hmem
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hε h, ← Real.exp_mul,
    show -ε * (1 / ((1 : ℝ) + 1)) = -(ε / 2) by ring] at hmem
  linarith [hmem, Real.add_one_le_exp (-(ε / 2))]

/-- Vertical lower bound `rouBoundBMinus = 0` for the standard exponential kernel at `r = 1`. -/
theorem rouBoundBMinus_expKernel_one :
    rouBoundBMinus (fun x : ℝ ↦ if 0 < x then Real.exp (-x) else 0) 1 = 0 :=
  rouBoundBMinus_eq_zero_of_integrableOn zero_le_one expKernel_nonneg integrableOn_expKernel_Ioi

/-- Vertical upper bound `rouBoundBPlus = 2 * Real.exp (-1)` for the standard exponential kernel
at `r = 1`. -/
theorem rouBoundBPlus_expKernel_one :
    rouBoundBPlus (fun x : ℝ ↦ if 0 < x then Real.exp (-x) else 0) 1 = 2 * Real.exp (-1) := by
  have hle : ∀ y ∈ (fun x : ℝ ↦ x * (if 0 < x then Real.exp (-x) else 0) ^
      ((1 : ℝ) / (1 + 1))) '' Ioi 0, y ≤ 2 * Real.exp (-1) := by
    rintro _ ⟨x, hx, rfl⟩; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hx) h, ← Real.exp_mul,
      show -x * ((1 : ℝ) / (1 + 1)) = -(x / 2) by ring]
    have hadd := Real.add_one_le_exp (x / 2 - 1)
    calc x * Real.exp (-(x / 2)) = 2 * (x / 2) * Real.exp (-(x / 2)) := by ring
      _ ≤ 2 * Real.exp (x / 2 - 1) * Real.exp (-(x / 2)) := by gcongr; linarith
      _ = 2 * Real.exp (-1) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  refine rouBoundBPlus_def _ _ ▸ le_antisymm (csSup_le ⟨_, ⟨2, zero_lt_two, rfl⟩⟩ hle)
    (le_csSup ⟨2 * Real.exp (-1), hle⟩ ⟨2, zero_lt_two, ?_⟩)
  dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd zero_lt_two h, ← Real.exp_mul]; norm_num

private lemma integrableOn_indicator_Ioc_zero_one :
    IntegrableOn (Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) (Ioi 0) :=
  (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).integrable_indicator
    measurableSet_Ioc |>.integrableOn

private lemma setIntegral_indicator_Ioc_zero_one :
    (∫ x in Ioi 0, (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) = 1 := by
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]; simp

/-- Horizontal bound `rouBoundA = 1` for the unit-interval indicator kernel at `r = 1`. -/
theorem rouBoundA_indicator_Ioc_zero_one :
    rouBoundA (Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) 1 = 1 := by
  have hle : ∀ y ∈ (fun x : ℝ ↦ ((Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) ^
      (1 / ((1 : ℝ) + 1))) '' Ioi 0, y ≤ 1 := by
    rintro _ ⟨x, _, rfl⟩; by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [hx]
  exact rouBoundA_def _ _ ▸ le_antisymm (csSup_le ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ hle)
    (le_csSup ⟨1, hle⟩ ⟨1, zero_lt_one, by simp⟩)

/-- Vertical lower bound `rouBoundBMinus = 0` for the unit-interval indicator kernel at
`r = 1`. -/
theorem rouBoundBMinus_indicator_Ioc_zero_one :
    rouBoundBMinus (Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) 1 = 0 := by
  have hnn : ∀ x > 0, 0 ≤ (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x :=
    fun x _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  exact le_antisymm (rouBoundBMinus_def _ _ ▸
    csInf_le (rouBoundBMinus_bddBelow hnn) ⟨2, zero_lt_two, by simp⟩) (rouBoundBMinus_nonneg hnn)

/-- Vertical upper bound `rouBoundBPlus = 1` for the unit-interval indicator kernel at `r = 1`. -/
theorem rouBoundBPlus_indicator_Ioc_zero_one :
    rouBoundBPlus (Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) 1 = 1 := by
  have hle : ∀ y ∈ (fun x : ℝ ↦ x * ((Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) ^
      ((1 : ℝ) / (1 + 1))) '' Ioi 0, y ≤ 1 := by
    rintro _ ⟨x, _, rfl⟩; by_cases hx : x ∈ Ioc (0 : ℝ) 1
    exacts [by simp [hx, hx.2], by simp [hx]]
  exact rouBoundBPlus_def _ _ ▸ le_antisymm (csSup_le ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ hle)
    (le_csSup ⟨1, hle⟩ ⟨1, zero_lt_one, by simp⟩)

/-- Exact Lebesgue volume `ENNReal.ofReal (1 / 2)` of the `r = 1` RoU region for the unit-interval
indicator kernel `Set.indicator (Set.Ioc 0 1) 1`. -/
theorem volume_rouRegion_indicator_Ioc_zero_one :
    volume (rouRegion (Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) 1) =
      ENNReal.ofReal (1 / 2) := by
  rw [volume_rouRegion_eq (by norm_num) (measurable_const.indicator measurableSet_Ioc)
    (fun x _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x) integrableOn_indicator_Ioc_zero_one,
    setIntegral_indicator_Ioc_zero_one]; norm_num

/-- Pushforward of `rouUniformMeasure` under `rouRatio 1` for the unit-interval indicator kernel
equals `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem map_rouRatio_rouUniformMeasure_indicator_Ioc_zero_one :
    (rouUniformMeasure (Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) 1).map (rouRatio 1) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  rw [map_rouRatio_rouUniformMeasure_eq (by norm_num)
      (measurable_const.indicator measurableSet_Ioc)
      (fun x _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      integrableOn_indicator_Ioc_zero_one
      (by rw [setIntegral_indicator_Ioc_zero_one]; exact zero_lt_one),
    setIntegral_indicator_Ioc_zero_one, ← withDensity_indicator measurableSet_Ioi,
    TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    ← withDensity_indicator_one measurableSet_Ioc]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp [hx, hx.1]
  · simp [hx]

/-- Horizontal bound `rouBoundAReal = 1` for the symmetric indicator kernel on `[-1, 1]` at
`r = 1`. -/
theorem rouBoundAReal_indicator_Icc_neg_one_one :
    rouBoundAReal (Set.indicator (Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ))) 1 = 1 := by
  have hle : ∀ y ∈ Set.range (fun x : ℝ ↦ ((Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) ^
      (1 / ((1 : ℝ) + 1))), y ≤ 1 := by
    rintro _ ⟨x, rfl⟩; by_cases hx : x ∈ Icc (-1 : ℝ) 1 <;> simp [hx]
  exact rouBoundAReal_def _ _ ▸
    le_antisymm (csSup_le ⟨_, ⟨0, rfl⟩⟩ hle) (le_csSup ⟨1, hle⟩ ⟨0, by simp⟩)

/-- Vertical lower bound `rouBoundBMinusReal = -1` for the symmetric indicator kernel on
`[-1, 1]` at `r = 1`. -/
theorem rouBoundBMinusReal_indicator_Icc_neg_one_one :
    rouBoundBMinusReal (Set.indicator (Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ))) 1 = -1 := by
  have hle : ∀ y ∈ Set.range (fun x : ℝ ↦ x * ((Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) ^
      ((1 : ℝ) / (1 + 1))), -1 ≤ y := by
    rintro _ ⟨x, rfl⟩; by_cases hx : x ∈ Icc (-1 : ℝ) 1
    exacts [by simp [hx, hx.1], by simp [hx]]
  exact rouBoundBMinusReal_def _ _ ▸
    le_antisymm (csInf_le ⟨-1, hle⟩ ⟨-1, by norm_num⟩) (le_csInf ⟨_, ⟨0, rfl⟩⟩ hle)

/-- Vertical upper bound `rouBoundBPlusReal = 1` for the symmetric indicator kernel on `[-1, 1]`
at `r = 1`. -/
theorem rouBoundBPlusReal_indicator_Icc_neg_one_one :
    rouBoundBPlusReal (Set.indicator (Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ))) 1 = 1 := by
  have hle : ∀ y ∈ Set.range (fun x : ℝ ↦ x * ((Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) ^
      ((1 : ℝ) / (1 + 1))), y ≤ 1 := by
    rintro _ ⟨x, rfl⟩; by_cases hx : x ∈ Icc (-1 : ℝ) 1
    exacts [by simp [hx, hx.2], by simp [hx]]
  exact rouBoundBPlusReal_def _ _ ▸
    le_antisymm (csSup_le ⟨_, ⟨0, rfl⟩⟩ hle) (le_csSup ⟨1, hle⟩ ⟨1, by norm_num⟩)

/-- Exact Lebesgue volume of `rouRegionReal` for the symmetric indicator kernel on `[-1, 1]` at
`r = 1`, together with a boundary witness `(1, -1)` showing `Icc` is sharp in
`rouRegionReal_subset_Ioc_prod_Icc`. -/
theorem volume_rouRegionReal_indicator_Icc_neg_one_one :
    volume (rouRegionReal (Set.indicator (Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ))) 1) =
        ENNReal.ofReal 1 ∧
      (1, -1) ∈ rouRegionReal (Set.indicator (Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ))) 1 ∧
      (1, -1) ∉ Ioc (0 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1 := by
  have hint : Integrable (Set.indicator (Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).integrable_indicator
      measurableSet_Icc
  have hval : (∫ x : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) = 2 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc]; norm_num
  refine ⟨?_, by simp [mem_rouRegionReal_iff], by simp⟩
  rw [volume_rouRegionReal_eq (by norm_num) (measurable_const.indicator measurableSet_Icc)
    (fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x) hint, hval]; norm_num

end Witnesses

end ProbabilityTheory
