module

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Statistics.Dependence.Copula.Basic
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import PaperLib.Statistics.Dependence.Copula.SurvivalSklar
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Univariate and Bivariate Probability Distortion Functions and Survival Duality

This module develops univariate and bivariate probability distortion functions on `[0, 1]` and
`[0, 1]²`, bridged directly to `ProbabilityTheory.IsCdf` and `ProbabilityTheory.genInvCdf` from
`PaperLib.Probability.Cdf.Basic` and to `ProbabilityTheory.IsCopula` and
`ProbabilityTheory.Copula` from `PaperLib.Statistics.Dependence.Copula`:

1. **Univariate distortions, unit-interval quantiles, and dual survival distortions**:
   `IsDistortionFun`, `distortionQuantile`, `dualDistortion`, surjectivity onto `[0, 1]`, algebraic
   and lattice closure, `[0, 1]` order isomorphism `IsDistortionFun.orderIsoIcc`, and
   concavity–convexity survival duality.
2. **Distorted cumulative distribution functions and density chain rules**:
   `IsCdf.comp_isDistortionFun`, `IsDistortionFun.genInvCdf_comp`, survival duality, and univariate
   density derivative formulas.
3. **Bivariate distortions, copula characterization, and survival bivariate duality**:
   `bivariateRectVol`, `IsBivariateDistortion`, generalized Fréchet–Hoeffding bounds, marginal
   univariate distortions, exact bridges to `Copula.cdf` and `IsCopula`, `mulLogDistortion`,
   `survivalBivariateDistortion` bridged to `Copula.survival`, joint CDF–survival equivalence, and
   mixed-partial density chain rules.

## Main declarations

* `ProbabilityTheory.IsDistortionFun`, `ProbabilityTheory.distortionQuantile`,
  `ProbabilityTheory.dualDistortion`, `ProbabilityTheory.IsDistortionFun.orderIsoIcc`.
* `ProbabilityTheory.IsCdf.comp_isDistortionFun`,
  `ProbabilityTheory.IsDistortionFun.genInvCdf_comp`, `ProbabilityTheory.hasDerivAt_distorted_cdf`,
  `ProbabilityTheory.hasDerivAt_distorted_survival`.
* `ProbabilityTheory.bivariateRectVol`, `ProbabilityTheory.IsBivariateDistortion`,
  `ProbabilityTheory.Copula.isBivariateDistortion_cdf`,
  `ProbabilityTheory.isCopula_restrict_iff_isBivariateDistortion`,
  `ProbabilityTheory.mulLogDistortion`.
* `ProbabilityTheory.survivalBivariateDistortion`,
  `ProbabilityTheory.Copula.survivalBivariateDistortion_cdf`,
  `ProbabilityTheory.hasDerivAt_deriv_distorted_joint_survival`,
  `ProbabilityTheory.hasDerivAt_deriv_distorted_joint_cdf`.

## References

* Pierre Pinson, *Distributionally robust trading strategies for renewable energy producers*,
  arXiv:2209.08639 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Univariate distortion functions, unit-interval quantiles, and dual distortions -/

section UnivariateDistortion

/-- Mixin predicate asserting that `d : ℝ → ℝ` is a univariate probability distortion function on
`[0, 1]`: continuous and monotone nondecreasing on `Set.Icc 0 1` with `d 0 = 0` and `d 1 = 1`. -/
class IsDistortionFun (d : ℝ → ℝ) : Prop where
  /-- Continuity of `d` on `[0, 1]`. -/
  continuousOn : ContinuousOn d (Set.Icc 0 1)
  /-- Monotonicity of `d` on `[0, 1]`. -/
  monotoneOn : MonotoneOn d (Set.Icc 0 1)
  /-- Lower boundary normalization `d 0 = 0`. -/
  map_zero : d 0 = 0
  /-- Upper boundary normalization `d 1 = 1`. -/
  map_one : d 1 = 1

/-- Characterization of `ProbabilityTheory.IsDistortionFun` on `Set.Icc 0 1`. -/
@[simp, grind =] theorem isDistortionFun_iff {d : ℝ → ℝ} :
    IsDistortionFun d ↔
      ContinuousOn d (Set.Icc 0 1) ∧ MonotoneOn d (Set.Icc 0 1) ∧ d 0 = 0 ∧ d 1 = 1 :=
  ⟨fun h ↦ ⟨h.continuousOn, h.monotoneOn, h.map_zero, h.map_one⟩,
    fun ⟨hc, hm, h0, h1⟩ ↦ ⟨hc, hm, h0, h1⟩⟩

/-- Transfer of `ProbabilityTheory.IsDistortionFun` across functions agreeing on `Set.Icc 0 1`. -/
theorem IsDistortionFun.congr {d₁ d₂ : ℝ → ℝ} (hd : IsDistortionFun d₁)
    (h : Set.EqOn d₁ d₂ (Set.Icc 0 1)) : IsDistortionFun d₂ :=
  ⟨hd.continuousOn.congr h.symm, hd.monotoneOn.congr h,
    (h ⟨le_rfl, zero_le_one⟩).symm.trans hd.map_zero,
    (h ⟨zero_le_one, le_rfl⟩).symm.trans hd.map_one⟩

/-- Equivalence of `ProbabilityTheory.IsDistortionFun` under `Set.EqOn` on `Set.Icc 0 1`. -/
theorem isDistortionFun_congr {d₁ d₂ : ℝ → ℝ} (h : Set.EqOn d₁ d₂ (Set.Icc 0 1)) :
    IsDistortionFun d₁ ↔ IsDistortionFun d₂ :=
  ⟨fun hd ↦ hd.congr h, fun hd ↦ hd.congr h.symm⟩

/-- Dual survival distortion `u ↦ 1 - d (1 - u)` associated with `d : ℝ → ℝ`. -/
def dualDistortion (d : ℝ → ℝ) (u : ℝ) : ℝ := 1 - d (1 - u)

/-- Function-level unfolding of `ProbabilityTheory.dualDistortion`. -/
theorem dualDistortion_def (d : ℝ → ℝ) : dualDistortion d = fun u ↦ 1 - d (1 - u) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.dualDistortion`. -/
@[simp, grind =] theorem dualDistortion_apply (d : ℝ → ℝ) (u : ℝ) :
    dualDistortion d u = 1 - d (1 - u) := (rfl)

/-- Unit-interval generalized inverse `inf {x ∈ [0, 1] | t ≤ d x}` of `d : ℝ → ℝ` at level `t`. -/
noncomputable def distortionQuantile (d : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf {x : ℝ | x ∈ Set.Icc 0 1 ∧ t ≤ d x}

/-- Function-level unfolding of `ProbabilityTheory.distortionQuantile`. -/
theorem distortionQuantile_def (d : ℝ → ℝ) :
    distortionQuantile d = fun t ↦ sInf {x : ℝ | x ∈ Set.Icc 0 1 ∧ t ≤ d x} := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.distortionQuantile`. -/
theorem unitQuantile_apply (d : ℝ → ℝ) (t : ℝ) :
    distortionQuantile d t = sInf {x : ℝ | x ∈ Set.Icc 0 1 ∧ t ≤ d x} := (rfl)

/-- Every univariate distortion function is nonnegative on `Set.Icc 0 1`. -/
theorem IsDistortionFun.nonneg {d : ℝ → ℝ} (hd : IsDistortionFun d) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) : 0 ≤ d u :=
  hd.map_zero ▸ hd.monotoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1

/-- Every univariate distortion function is bounded above by `1` on `Set.Icc 0 1`. -/
theorem IsDistortionFun.le_one {d : ℝ → ℝ} (hd : IsDistortionFun d) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) : d u ≤ 1 :=
  hd.map_one ▸ hd.monotoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2

/-- Every univariate distortion function maps `Set.Icc 0 1` into `Set.Icc 0 1`. -/
theorem IsDistortionFun.mem_Icc {d : ℝ → ℝ} (hd : IsDistortionFun d) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) : d u ∈ Set.Icc 0 1 := ⟨hd.nonneg hu, hd.le_one hu⟩

/-- `Set.MapsTo` form of unit-interval invariance for `ProbabilityTheory.IsDistortionFun`. -/
theorem IsDistortionFun.mapsTo_Icc {d : ℝ → ℝ} (hd : IsDistortionFun d) :
    Set.MapsTo d (Set.Icc 0 1) (Set.Icc 0 1) := fun _ hu ↦ hd.mem_Icc hu

/-- Every univariate distortion function maps `Set.Icc 0 1` surjectively onto `Set.Icc 0 1`. -/
theorem IsDistortionFun.image_Icc {d : ℝ → ℝ} (hd : IsDistortionFun d) :
    d '' Set.Icc 0 1 = Set.Icc 0 1 := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr hd.mapsTo_Icc) ?_
  simpa only [hd.map_zero, hd.map_one] using intermediate_value_Icc (zero_le_one' ℝ) hd.continuousOn

/-- The identity map on `ℝ` is a univariate distortion function. -/
instance instIsDistortionFunId : IsDistortionFun id := ⟨continuousOn_id, monotoneOn_id, rfl, rfl⟩

/-- Explicit `ProbabilityTheory.IsDistortionFun` witness for `id`. -/
theorem isDistortionFun_id : IsDistortionFun id := inferInstance

/-- Every real power map `u ↦ u ^ α` (`0 < α`) is a univariate distortion function on `[0, 1]`. -/
theorem isDistortionFun_rpow {α : ℝ} (hα : 0 < α) : IsDistortionFun (fun u : ℝ ↦ u ^ α) :=
  ⟨(Real.continuous_rpow_const hα.le).continuousOn,
    fun _ hu _ _ huv ↦ Real.rpow_le_rpow hu.1 huv hα.le, Real.zero_rpow hα.ne', Real.one_rpow α⟩

/-- Every nonzero natural monomial `u ↦ u ^ n` (`n ≠ 0`) is a univariate distortion function. -/
theorem isDistortionFun_pow {n : ℕ} (hn : n ≠ 0) : IsDistortionFun (fun u : ℝ ↦ u ^ n) :=
  ⟨(continuous_pow n).continuousOn, fun _ hu _ _ huv ↦ pow_le_pow_left₀ hu.1 huv n,
    zero_pow hn, one_pow n⟩

/-- Positive non-vacuity witness for `IsDistortionFun`, realized by `u ↦ u ^ 2`. -/
theorem exists_isDistortionFun : ∃ d : ℝ → ℝ, IsDistortionFun d :=
  ⟨fun u : ℝ ↦ u ^ 2, isDistortionFun_pow two_ne_zero⟩

/-- The constant zero map is not a univariate distortion function on `[0, 1]`. -/
theorem not_isDistortionFun_zero : ¬ IsDistortionFun (fun _ : ℝ ↦ (0 : ℝ)) :=
  fun h ↦ zero_ne_one h.map_one

/-- The decreasing reflection `u ↦ 1 - u` is not a univariate distortion function on `[0, 1]`. -/
theorem not_isDistortionFun_one_sub : ¬ IsDistortionFun (fun u : ℝ ↦ 1 - u) := by
  intro h; have h0 := h.map_zero; norm_num at h0

/-- Negative non-tautology witness for `ProbabilityTheory.IsDistortionFun`. -/
theorem exists_not_isDistortionFun : ∃ d : ℝ → ℝ, ¬ IsDistortionFun d :=
  ⟨fun _ : ℝ ↦ 0, not_isDistortionFun_zero⟩

/-- Univariate distortion functions are closed under composition. -/
theorem IsDistortionFun.comp {d₁ d₂ : ℝ → ℝ} (hd₁ : IsDistortionFun d₁)
    (hd₂ : IsDistortionFun d₂) : IsDistortionFun (d₁ ∘ d₂) :=
  ⟨hd₁.continuousOn.comp hd₂.continuousOn hd₂.mapsTo_Icc,
    hd₁.monotoneOn.comp hd₂.monotoneOn hd₂.mapsTo_Icc,
    by simp [hd₂.map_zero, hd₁.map_zero], by simp [hd₂.map_one, hd₁.map_one]⟩

/-- Univariate distortion functions are closed under binary convex combinations. -/
theorem IsDistortionFun.convex_combo {d₁ d₂ : ℝ → ℝ} (hd₁ : IsDistortionFun d₁)
    (hd₂ : IsDistortionFun d₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsDistortionFun (fun u ↦ a * d₁ u + b * d₂ u) :=
  ⟨(continuousOn_const.mul hd₁.continuousOn).add (continuousOn_const.mul hd₂.continuousOn),
    fun _ hu _ hv huv ↦ add_le_add (mul_le_mul_of_nonneg_left (hd₁.monotoneOn hu hv huv) ha)
      (mul_le_mul_of_nonneg_left (hd₂.monotoneOn hu hv huv) hb),
    by simp [hd₁.map_zero, hd₂.map_zero], by simp [hd₁.map_one, hd₂.map_one, hab]⟩

/-- Univariate distortion functions are closed under finite convex combinations. -/
theorem IsDistortionFun.sum_smul {ι : Type*} (s : Finset ι) {w : ι → ℝ} {d : ι → ℝ → ℝ}
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hd : ∀ i ∈ s, IsDistortionFun (d i)) :
    IsDistortionFun (fun u ↦ ∑ i ∈ s, w i * d i u) :=
  ⟨continuousOn_finsetSum s fun i hi ↦ continuousOn_const.mul (hd i hi).continuousOn,
    fun _ hu _ hv huv ↦ Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left ((hd i hi).monotoneOn hu hv huv) (hw_nonneg i hi),
    by simp +contextual [fun i hi ↦ (hd i hi).map_zero],
    by
      have h1 : ∀ i ∈ s, w i * d i 1 = w i := fun i hi ↦ by rw [(hd i hi).map_one, mul_one]
      simpa only [Finset.sum_congr rfl h1] using hw_sum⟩

/-- Univariate distortion functions are closed under pointwise minimum. -/
theorem IsDistortionFun.min {d₁ d₂ : ℝ → ℝ} (hd₁ : IsDistortionFun d₁)
    (hd₂ : IsDistortionFun d₂) : IsDistortionFun (fun u ↦ min (d₁ u) (d₂ u)) :=
  ⟨hd₁.continuousOn.inf hd₂.continuousOn,
    fun _ hu _ hv huv ↦ min_le_min (hd₁.monotoneOn hu hv huv) (hd₂.monotoneOn hu hv huv),
    by simp [hd₁.map_zero, hd₂.map_zero], by simp [hd₁.map_one, hd₂.map_one]⟩

/-- Univariate distortion functions are closed under pointwise maximum. -/
theorem IsDistortionFun.max {d₁ d₂ : ℝ → ℝ} (hd₁ : IsDistortionFun d₁)
    (hd₂ : IsDistortionFun d₂) : IsDistortionFun (fun u ↦ max (d₁ u) (d₂ u)) :=
  ⟨hd₁.continuousOn.sup hd₂.continuousOn,
    fun _ hu _ hv huv ↦ max_le_max (hd₁.monotoneOn hu hv huv) (hd₂.monotoneOn hu hv huv),
    by simp [hd₁.map_zero, hd₂.map_zero], by simp [hd₁.map_one, hd₂.map_one]⟩

private lemma IsDistortionFun.mem_setOf_unitQuantile {d : ℝ → ℝ} (hd : IsDistortionFun d) {t : ℝ}
    (ht : t ≤ 1) : distortionQuantile d t ∈ {x : ℝ | x ∈ Set.Icc 0 1 ∧ t ≤ d x} := by
  rw [unitQuantile_apply]
  exact (hd.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
    ⟨1, ⟨zero_le_one, le_rfl⟩, ht.trans_eq hd.map_one.symm⟩ ⟨0, fun _ hx ↦ hx.1.1⟩

/-- For `IsDistortionFun d` and `t ≤ 1`, `distortionQuantile d t` belongs to `Set.Icc 0 1`. -/
theorem IsDistortionFun.unitQuantile_mem_Icc {d : ℝ → ℝ} (hd : IsDistortionFun d) {t : ℝ}
    (ht : t ≤ 1) : distortionQuantile d t ∈ Set.Icc 0 1 := (hd.mem_setOf_unitQuantile ht).1

/-- Superlevel attainment `t ≤ d (distortionQuantile d t)` for `IsDistortionFun d` and `t ≤ 1`. -/
theorem IsDistortionFun.le_apply_unitQuantile {d : ℝ → ℝ} (hd : IsDistortionFun d) {t : ℝ}
    (ht : t ≤ 1) : t ≤ d (distortionQuantile d t) := (hd.mem_setOf_unitQuantile ht).2

/-- Unit-interval Galois connection `distortionQuantile d t ≤ x ↔ t ≤ d x` for `t ≤ 1`,
`x ∈ [0, 1]`. -/
theorem IsDistortionFun.unitQuantile_le_iff {d : ℝ → ℝ} (hd : IsDistortionFun d) {t x : ℝ}
    (ht : t ≤ 1) (hx : x ∈ Set.Icc 0 1) : distortionQuantile d t ≤ x ↔ t ≤ d x :=
  ⟨fun h ↦ (hd.le_apply_unitQuantile ht).trans (hd.monotoneOn (hd.unitQuantile_mem_Icc ht) hx h),
    fun h ↦ unitQuantile_apply d t ▸ csInf_le ⟨0, fun _ hy ↦ hy.1.1⟩ ⟨hx, h⟩⟩

/-- Exact right-inverse identity `d (distortionQuantile d t) = t` for every `t ∈ Set.Icc 0 1`. -/
theorem IsDistortionFun.apply_unitQuantile {d : ℝ → ℝ} (hd : IsDistortionFun d) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) : d (distortionQuantile d t) = t := by
  refine le_antisymm ?_ (hd.le_apply_unitQuantile ht.2)
  rcases (hd.image_Icc.symm ▸ ht : t ∈ d '' Set.Icc 0 1) with ⟨x, hx, hdx⟩
  exact (hd.monotoneOn (hd.unitQuantile_mem_Icc ht.2) hx
    ((hd.unitQuantile_le_iff ht.2 hx).mpr hdx.symm.le)).trans_eq hdx

/-- Left-inverse identity `distortionQuantile d (d u) = u` on `[0, 1]` under strict monotonicity. -/
theorem IsDistortionFun.unitQuantile_apply_of_strictMonoOn {d : ℝ → ℝ} (hd : IsDistortionFun d)
    (hstrict : StrictMonoOn d (Set.Icc 0 1)) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    distortionQuantile d (d u) = u :=
  hstrict.injOn (hd.unitQuantile_mem_Icc (hd.le_one hu)) hu (hd.apply_unitQuantile (hd.mem_Icc hu))

/-- For every univariate distortion `d`, `distortionQuantile d` is strictly monotone on `[0, 1]`. -/
theorem IsDistortionFun.strictMonoOn_unitQuantile {d : ℝ → ℝ} (hd : IsDistortionFun d) :
    StrictMonoOn (distortionQuantile d) (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  by_contra! hge
  have hle := hd.monotoneOn (hd.unitQuantile_mem_Icc ht₂.2) (hd.unitQuantile_mem_Icc ht₁.2) hge
  rw [hd.apply_unitQuantile ht₂, hd.apply_unitQuantile ht₁] at hle
  exact hlt.not_ge hle

/-- Order isomorphism `Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1` induced by a strictly increasing
univariate distortion function `d`, with inverse `ProbabilityTheory.distortionQuantile d`. -/
noncomputable def IsDistortionFun.orderIsoIcc {d : ℝ → ℝ} (hd : IsDistortionFun d)
    (hstrict : StrictMonoOn d (Set.Icc 0 1)) : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1 where
  toFun u := ⟨d u, hd.mem_Icc u.property⟩
  invFun v := ⟨distortionQuantile d v, hd.unitQuantile_mem_Icc v.property.2⟩
  left_inv u := Subtype.ext (hd.unitQuantile_apply_of_strictMonoOn hstrict u.property)
  right_inv v := Subtype.ext (hd.apply_unitQuantile v.property)
  map_rel_iff' {u₁ u₂} := ⟨fun h ↦ (hstrict.le_iff_le u₁.property u₂.property).mp h,
    fun h ↦ hd.monotoneOn u₁.property u₂.property h⟩

/-- Coercion of the forward map of `IsDistortionFun.orderIsoIcc`. -/
@[simp, grind =] theorem IsDistortionFun.coe_orderIsoIcc_apply {d : ℝ → ℝ} (hd : IsDistortionFun d)
    (hstrict : StrictMonoOn d (Set.Icc 0 1)) (u : Set.Icc (0 : ℝ) 1) :
    ((hd.orderIsoIcc hstrict u : Set.Icc (0 : ℝ) 1) : ℝ) = d u := (rfl)

/-- Coercion of the inverse map of `IsDistortionFun.orderIsoIcc`. -/
@[simp, grind =] theorem IsDistortionFun.coe_orderIsoIcc_symm_apply {d : ℝ → ℝ}
    (hd : IsDistortionFun d)
    (hstrict : StrictMonoOn d (Set.Icc 0 1)) (v : Set.Icc (0 : ℝ) 1) :
    (((hd.orderIsoIcc hstrict).symm v : Set.Icc (0 : ℝ) 1) : ℝ) = distortionQuantile d v := (rfl)

/-- When `d` is strictly increasing on `[0, 1]`, `distortionQuantile d` is a distortion function. -/
theorem IsDistortionFun.isDistortionFun_unitQuantile {d : ℝ → ℝ} (hd : IsDistortionFun d)
    (hstrict : StrictMonoOn d (Set.Icc 0 1)) : IsDistortionFun (distortionQuantile d) :=
  ⟨continuousOn_iff_continuous_domRestrict.mpr
      (continuous_subtypeVal.comp (hd.orderIsoIcc hstrict).symm.continuous),
    hd.strictMonoOn_unitQuantile.monotoneOn,
    by simpa [hd.map_zero] using
        hd.unitQuantile_apply_of_strictMonoOn hstrict ⟨le_rfl, zero_le_one⟩,
    by simpa [hd.map_one] using
        hd.unitQuantile_apply_of_strictMonoOn hstrict ⟨zero_le_one, le_rfl⟩⟩

/-- Any left inverse `g` on `[0, 1]` of a strictly increasing univariate distortion `d` is itself a
univariate distortion function. -/
theorem IsDistortionFun.of_leftInvOn {d g : ℝ → ℝ} (hd : IsDistortionFun d)
    (hstrict : StrictMonoOn d (Set.Icc 0 1)) (hinv : Set.LeftInvOn g d (Set.Icc 0 1)) :
    IsDistortionFun g := by
  refine (isDistortionFun_congr fun v hv ↦ ?_).mp (hd.isDistortionFun_unitQuantile hstrict)
  rw [← hinv (hd.unitQuantile_mem_Icc hv.2), hd.apply_unitQuantile hv]

/-- Applying `ProbabilityTheory.dualDistortion` twice recovers the original function. -/
@[simp] theorem dualDistortion_dualDistortion (d : ℝ → ℝ) :
    dualDistortion (dualDistortion d) = d := by
  ext u; simp only [dualDistortion_apply, sub_sub_cancel]

/-- The dual survival distortion of a univariate distortion function is a distortion function. -/
theorem IsDistortionFun.dualDistortion {d : ℝ → ℝ} (hd : IsDistortionFun d) :
    IsDistortionFun (ProbabilityTheory.dualDistortion d) :=
  ⟨continuousOn_const.sub (hd.continuousOn.comp (continuousOn_const.sub continuousOn_id)
      fun _ ↦ Set.Icc.one_sub_mem),
    fun _ hu₁ _ hu₂ huv ↦ sub_le_sub_left
      (hd.monotoneOn (Set.Icc.one_sub_mem hu₂) (Set.Icc.one_sub_mem hu₁) (sub_le_sub_left huv 1)) 1,
    by simp [hd.map_one], by simp [hd.map_zero]⟩

/-- Invariance of `ProbabilityTheory.IsDistortionFun` under `ProbabilityTheory.dualDistortion`. -/
theorem isDistortionFun_dualDistortion {d : ℝ → ℝ} :
    IsDistortionFun (dualDistortion d) ↔ IsDistortionFun d :=
  ⟨fun h ↦ dualDistortion_dualDistortion d ▸ h.dualDistortion, fun h ↦ h.dualDistortion⟩

/-- Strict monotonicity on `[0, 1]` is preserved and reflected by `dualDistortion`. -/
theorem strictMonoOn_dualDistortion_iff {d : ℝ → ℝ} :
    StrictMonoOn (dualDistortion d) (Set.Icc 0 1) ↔ StrictMonoOn d (Set.Icc 0 1) := by
  have himp : ∀ f : ℝ → ℝ, StrictMonoOn f (Set.Icc 0 1) →
      StrictMonoOn (dualDistortion f) (Set.Icc 0 1) := fun _ hf _ hu₁ _ hu₂ huv ↦
    sub_lt_sub_left
      (hf (Set.Icc.one_sub_mem hu₂) (Set.Icc.one_sub_mem hu₁) (sub_lt_sub_left huv 1)) 1
  exact ⟨fun h ↦ dualDistortion_dualDistortion d ▸ himp (dualDistortion d) h, himp d⟩

/-- Concavity–convexity survival duality on `Set.Icc 0 1`. -/
theorem concaveOn_Icc_iff_convexOn_dualDistortion {d : ℝ → ℝ} :
    ConcaveOn ℝ (Set.Icc 0 1) d ↔ ConvexOn ℝ (Set.Icc 0 1) (dualDistortion d) := by
  refine ⟨fun hd ↦ ⟨convex_Icc 0 1, fun u hu v hv a b ha hb hab ↦ ?_⟩,
    fun hd ↦ ⟨convex_Icc 0 1, fun u hu v hv a b ha hb hab ↦ ?_⟩⟩
  · simp only [smul_eq_mul, dualDistortion_apply]
    have haff : 1 - (a * u + b * v) = a * (1 - u) + b * (1 - v) := by linear_combination -hab
    have hconc := hd.2 (Set.Icc.one_sub_mem hu) (Set.Icc.one_sub_mem hv) ha hb hab
    simp only [smul_eq_mul, ← haff] at hconc; linear_combination hconc - hab
  · have hconv := hd.2 (Set.Icc.one_sub_mem hu) (Set.Icc.one_sub_mem hv) ha hb hab
    simp only [smul_eq_mul, dualDistortion_apply, sub_sub_cancel] at hconv
    rw [show 1 - (a * (1 - u) + b * (1 - v)) = a * u + b * v by linear_combination -hab] at hconv
    simp only [smul_eq_mul]; linear_combination hconv + hab

/-- Convexity–concavity survival duality on `Set.Icc 0 1`. -/
theorem convexOn_Icc_iff_concaveOn_dualDistortion {d : ℝ → ℝ} :
    ConvexOn ℝ (Set.Icc 0 1) d ↔ ConcaveOn ℝ (Set.Icc 0 1) (dualDistortion d) := by
  rw [concaveOn_Icc_iff_convexOn_dualDistortion, dualDistortion_dualDistortion]

end UnivariateDistortion

/-! ### Distorted cumulative distribution functions and univariate density chain rules -/

section DistortedCdf

/-- Postcomposing `IsCdf F` with `IsDistortionFun d` preserves `ProbabilityTheory.IsCdf`. -/
theorem IsCdf.comp_isDistortionFun {F d : ℝ → ℝ} (hF : IsCdf F) (hd : IsDistortionFun d) :
    IsCdf (d ∘ F) := by
  refine isCdf_iff.mpr ⟨fun x y hxy ↦ hd.monotoneOn (hF.mem_Icc x) (hF.mem_Icc y) (hF.monotone hxy),
    fun x ↦ (hd.continuousOn (F x) (hF.mem_Icc x)).comp (hF.continuousWithinAt_Ici x)
      fun y _ ↦ hF.mem_Icc y, ?_, ?_⟩
  · simpa [hd.map_zero] using (hd.continuousOn 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within F hF.tendsto_atBot
        (Eventually.of_forall hF.mem_Icc))
  · simpa [hd.map_one] using (hd.continuousOn 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within F hF.tendsto_atTop
        (Eventually.of_forall hF.mem_Icc))

/-- Quantile equivariance `genInvCdf (d ∘ F) α = genInvCdf F (distortionQuantile d α)` for
`α ≤ 1`. -/
theorem IsDistortionFun.genInvCdf_comp {F d : ℝ → ℝ} (hd : IsDistortionFun d) (hF : IsCdf F)
    {α : ℝ} (hα : α ≤ 1) : genInvCdf (d ∘ F) α = genInvCdf F (distortionQuantile d α) := by
  rw [genInvCdf_apply, genInvCdf_apply]; congr 1; ext x
  simp only [Set.mem_ofPred_eq, Function.comp_apply, hd.unitQuantile_le_iff hα (hF.mem_Icc x)]

/-- Survival duality identity `1 - d (F x) = dualDistortion d (1 - F x)`. -/
theorem one_sub_comp_eq_dualDistortion (d F : ℝ → ℝ) (x : ℝ) :
    1 - d (F x) = dualDistortion d (1 - F x) := by simp only [dualDistortion_apply, sub_sub_cancel]

/-- Derivative of `dualDistortion d` at `u` from `HasDerivAt d d' (1 - u)`. -/
theorem hasDerivAt_dualDistortion {d : ℝ → ℝ} {d' u : ℝ} (hd : HasDerivAt d d' (1 - u)) :
    HasDerivAt (dualDistortion d) d' u := by
  rw [dualDistortion_def, show d' = -(d' * (-1)) by ring]
  exact (HasDerivAt.comp u hd ((hasDerivAt_id u).const_sub 1)).const_sub 1

/-- Within-`[0, 1]` derivative of `dualDistortion d` at `u` from that of `d` at `1 - u`. -/
theorem hasDerivWithinAt_dualDistortion {d : ℝ → ℝ} {d' u : ℝ}
    (hd : HasDerivWithinAt d d' (Set.Icc 0 1) (1 - u)) :
    HasDerivWithinAt (dualDistortion d) d' (Set.Icc 0 1) u := by
  rw [dualDistortion_def, show d' = -(d' * (-1)) by ring]
  exact (HasDerivWithinAt.comp u hd (((hasDerivAt_id u).const_sub 1).hasDerivWithinAt)
    fun _ ↦ Set.Icc.one_sub_mem).const_sub 1

/-- Chain-rule density formula for a distorted cumulative distribution function `t ↦ d (F t)`. -/
theorem hasDerivAt_distorted_cdf {F d : ℝ → ℝ} {f d' x : ℝ} (hF : HasDerivAt F f x)
    (hd : HasDerivAt d d' (F x)) : HasDerivAt (fun t ↦ d (F t)) (d' * f) x :=
  HasDerivAt.comp x hd hF

/-- Chain-rule density formula for `t ↦ d (F t)` when `IsCdf F` and `d` has derivative `d'` within
`Set.Icc 0 1` at `F x`. -/
theorem IsCdf.hasDerivAt_comp_of_hasDerivWithinAt {F d : ℝ → ℝ} (hF : IsCdf F) {f d' x : ℝ}
    (hF' : HasDerivAt F f x) (hd : HasDerivWithinAt d d' (Set.Icc 0 1) (F x)) :
    HasDerivAt (fun t ↦ d (F t)) (d' * f) x := by
  rw [← hasDerivWithinAt_univ] at hF' ⊢
  exact HasDerivWithinAt.comp x hd hF' fun t _ ↦ hF.mem_Icc t

/-- Chain-rule derivative `-(d' * h)` for `t ↦ d (S t)` when `S` has derivative `-h` at `x`. -/
theorem hasDerivAt_distorted_survival {S d : ℝ → ℝ} {h d' x : ℝ} (hS : HasDerivAt S (-h) x)
    (hd : HasDerivAt d d' (S x)) : HasDerivAt (fun t ↦ d (S t)) (-(d' * h)) x := by
  rw [show -(d' * h) = d' * (-h) by ring]; exact HasDerivAt.comp x hd hS

/-- Chain-rule density `d' * h` for `t ↦ 1 - d (S t)` when `S` has derivative `-h` at `x`. -/
theorem hasDerivAt_one_sub_distorted_survival {S d : ℝ → ℝ} {h d' x : ℝ}
    (hS : HasDerivAt S (-h) x) (hd : HasDerivAt d d' (S x)) :
    HasDerivAt (fun t ↦ 1 - d (S t)) (d' * h) x := by
  simpa using (hasDerivAt_distorted_survival hS hd).const_sub 1

end DistortedCdf

/-! ### Bivariate distortion functions, copula bridge, and multiplicative-log generators -/

section BivariateDistortion

/-- Planar rectangular 2-increment `D u₂ v₂ - D u₂ v₁ - D u₁ v₂ + D u₁ v₁` of `D : ℝ → ℝ → ℝ`. -/
def bivariateRectVol (D : ℝ → ℝ → ℝ) (u₁ u₂ v₁ v₂ : ℝ) : ℝ :=
  D u₂ v₂ - D u₂ v₁ - D u₁ v₂ + D u₁ v₁

/-- Function-level unfolding of `ProbabilityTheory.bivariateRectVol`. -/
theorem bivariateRectVol_def (D : ℝ → ℝ → ℝ) :
    bivariateRectVol D = fun u₁ u₂ v₁ v₂ ↦ D u₂ v₂ - D u₂ v₁ - D u₁ v₂ + D u₁ v₁ := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.bivariateRectVol`. -/
@[simp, grind =] theorem bivariateRectVol_apply (D : ℝ → ℝ → ℝ) (u₁ u₂ v₁ v₂ : ℝ) :
    bivariateRectVol D u₁ u₂ v₁ v₂ = D u₂ v₂ - D u₂ v₁ - D u₁ v₂ + D u₁ v₁ := (rfl)

/-- Mixin predicate asserting that `D : ℝ → ℝ → ℝ` is a bivariate probability distortion function on
`[0, 1]²`: jointly continuous, grounded on both lower axes, `D 1 1 = 1`, and 2-increasing. -/
class IsBivariateDistortion (D : ℝ → ℝ → ℝ) : Prop where
  /-- Joint continuity of `Function.uncurry D` on `Set.Icc 0 1 ×ˢ Set.Icc 0 1`. -/
  continuousOn_uncurry : ContinuousOn (Function.uncurry D) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  /-- Groundedness along `v = 0` for `u ∈ [0, 1]`. -/
  zero_right : ∀ u ∈ Set.Icc 0 1, D u 0 = 0
  /-- Groundedness along `u = 0` for `v ∈ [0, 1]`. -/
  zero_left : ∀ v ∈ Set.Icc 0 1, D 0 v = 0
  /-- Upper-corner normalization `D 1 1 = 1`. -/
  one_one : D 1 1 = 1
  /-- Nonnegativity of planar 2-increments on axis-aligned subrectangles of `[0, 1]²`. -/
  rectVol_nonneg : ∀ ⦃u₁ u₂ v₁ v₂⦄,
    u₁ ∈ Set.Icc 0 1 → u₂ ∈ Set.Icc 0 1 → v₁ ∈ Set.Icc 0 1 → v₂ ∈ Set.Icc 0 1 →
      u₁ ≤ u₂ → v₁ ≤ v₂ → 0 ≤ bivariateRectVol D u₁ u₂ v₁ v₂

/-- Characterization of `ProbabilityTheory.IsBivariateDistortion` on `[0, 1]²`. -/
@[simp, grind =] theorem isBivariateDistortion_iff {D : ℝ → ℝ → ℝ} :
    IsBivariateDistortion D ↔
      ContinuousOn (Function.uncurry D) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
        (∀ u ∈ Set.Icc 0 1, D u 0 = 0) ∧ (∀ v ∈ Set.Icc 0 1, D 0 v = 0) ∧ D 1 1 = 1 ∧
        ∀ ⦃u₁ u₂ v₁ v₂⦄, u₁ ∈ Set.Icc 0 1 → u₂ ∈ Set.Icc 0 1 →
          v₁ ∈ Set.Icc 0 1 → v₂ ∈ Set.Icc 0 1 → u₁ ≤ u₂ → v₁ ≤ v₂ →
          0 ≤ bivariateRectVol D u₁ u₂ v₁ v₂ :=
  ⟨fun h ↦ ⟨h.continuousOn_uncurry, h.zero_right, h.zero_left, h.one_one, h.rectVol_nonneg⟩,
    fun ⟨hc, h0r, h0l, h11, hr⟩ ↦ ⟨hc, h0r, h0l, h11, hr⟩⟩

/-- Transfer of `ProbabilityTheory.IsBivariateDistortion` across functions agreeing on `[0, 1]²`. -/
theorem IsBivariateDistortion.congr {D₁ D₂ : ℝ → ℝ → ℝ} (hD : IsBivariateDistortion D₁)
    (h : ∀ u ∈ Set.Icc 0 1, ∀ v ∈ Set.Icc 0 1, D₁ u v = D₂ u v) : IsBivariateDistortion D₂ := by
  refine ⟨hD.continuousOn_uncurry.congr fun p hp ↦ (h p.1 hp.1 p.2 hp.2).symm,
    fun u hu ↦ (h u hu 0 ⟨le_rfl, zero_le_one⟩).symm.trans (hD.zero_right u hu),
    fun v hv ↦ (h 0 ⟨le_rfl, zero_le_one⟩ v hv).symm.trans (hD.zero_left v hv),
    (h 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩).symm.trans hD.one_one,
    fun u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hu hv ↦ ?_⟩
  have hrect := hD.rectVol_nonneg hu₁ hu₂ hv₁ hv₂ hu hv
  rwa [bivariateRectVol_apply, h u₂ hu₂ v₂ hv₂, h u₂ hu₂ v₁ hv₁, h u₁ hu₁ v₂ hv₂,
    h u₁ hu₁ v₁ hv₁, ← bivariateRectVol_apply] at hrect

/-- Equivalence of `ProbabilityTheory.IsBivariateDistortion` for functions agreeing on `[0, 1]²`. -/
theorem isBivariateDistortion_congr {D₁ D₂ : ℝ → ℝ → ℝ}
    (h : ∀ u ∈ Set.Icc 0 1, ∀ v ∈ Set.Icc 0 1, D₁ u v = D₂ u v) :
    IsBivariateDistortion D₁ ↔ IsBivariateDistortion D₂ :=
  ⟨fun hD ↦ hD.congr h, fun hD ↦ hD.congr fun u hu v hv ↦ (h u hu v hv).symm⟩

/-- First-coordinate monotonicity of a bivariate distortion function on `[0, 1]²`. -/
theorem IsBivariateDistortion.mono_left {D : ℝ → ℝ → ℝ} (hD : IsBivariateDistortion D)
    {u₁ u₂ v : ℝ} (hu₁ : u₁ ∈ Set.Icc 0 1) (hu₂ : u₂ ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (hu : u₁ ≤ u₂) : D u₁ v ≤ D u₂ v := by
  have hrect := hD.rectVol_nonneg hu₁ hu₂ ⟨le_rfl, zero_le_one⟩ hv hu hv.1
  rw [bivariateRectVol_apply, hD.zero_right u₂ hu₂, hD.zero_right u₁ hu₁] at hrect; linarith

/-- Second-coordinate monotonicity of a bivariate distortion function on `[0, 1]²`. -/
theorem IsBivariateDistortion.mono_right {D : ℝ → ℝ → ℝ} (hD : IsBivariateDistortion D)
    {u v₁ v₂ : ℝ} (hu : u ∈ Set.Icc 0 1) (hv₁ : v₁ ∈ Set.Icc 0 1) (hv₂ : v₂ ∈ Set.Icc 0 1)
    (hv : v₁ ≤ v₂) : D u v₁ ≤ D u v₂ := by
  have hrect := hD.rectVol_nonneg ⟨le_rfl, zero_le_one⟩ hu hv₁ hv₂ hu.1 hv
  rw [bivariateRectVol_apply, hD.zero_left v₂ hv₂, hD.zero_left v₁ hv₁] at hrect; linarith

/-- Joint coordinatewise monotonicity of a bivariate distortion function on `[0, 1]²`. -/
theorem IsBivariateDistortion.mono {D : ℝ → ℝ → ℝ} (hD : IsBivariateDistortion D)
    {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc 0 1) (hu₂ : u₂ ∈ Set.Icc 0 1)
    (hv₁ : v₁ ∈ Set.Icc 0 1) (hv₂ : v₂ ∈ Set.Icc 0 1) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    D u₁ v₁ ≤ D u₂ v₂ :=
  (hD.mono_left hu₁ hu₂ hv₁ hu).trans (hD.mono_right hu₂ hv₁ hv₂ hv)

/-- Every bivariate distortion function is nonnegative on `[0, 1]²`. -/
theorem IsBivariateDistortion.nonneg {D : ℝ → ℝ → ℝ} (hD : IsBivariateDistortion D) {u v : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) : 0 ≤ D u v :=
  hD.zero_right u hu ▸ hD.mono_right hu ⟨le_rfl, zero_le_one⟩ hv hv.1

/-- Every bivariate distortion function is bounded above by `1` on `[0, 1]²`. -/
theorem IsBivariateDistortion.le_one {D : ℝ → ℝ → ℝ} (hD : IsBivariateDistortion D) {u v : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) : D u v ≤ 1 :=
  hD.one_one ▸ hD.mono hu ⟨zero_le_one, le_rfl⟩ hv ⟨zero_le_one, le_rfl⟩ hu.2 hv.2

/-- Every bivariate distortion function takes values in `Set.Icc 0 1` on `[0, 1]²`. -/
theorem IsBivariateDistortion.mem_Icc {D : ℝ → ℝ → ℝ} (hD : IsBivariateDistortion D) {u v : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) : D u v ∈ Set.Icc 0 1 :=
  ⟨hD.nonneg hu hv, hD.le_one hu hv⟩

/-- Generalized Fréchet–Hoeffding lower bound `max (D u 1 + D 1 v - 1) 0 ≤ D u v` on `[0, 1]²`. -/
theorem IsBivariateDistortion.max_add_sub_one_le {D : ℝ → ℝ → ℝ} (hD : IsBivariateDistortion D)
    {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    max (D u 1 + D 1 v - 1) 0 ≤ D u v := by
  refine max_le ?_ (hD.nonneg hu hv)
  have hrect := hD.rectVol_nonneg hu ⟨zero_le_one, le_rfl⟩ hv ⟨zero_le_one, le_rfl⟩ hu.2 hv.2
  rw [bivariateRectVol_apply, hD.one_one] at hrect; linarith

/-- Generalized Fréchet–Hoeffding upper bound `D u v ≤ min (D u 1) (D 1 v)` on `[0, 1]²`. -/
theorem IsBivariateDistortion.le_min_marginals {D : ℝ → ℝ → ℝ} (hD : IsBivariateDistortion D)
    {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    D u v ≤ min (D u 1) (D 1 v) :=
  le_min (hD.mono_right hu hv ⟨zero_le_one, le_rfl⟩ hv.2)
    (hD.mono_left hu ⟨zero_le_one, le_rfl⟩ hv hu.2)

/-- For any bivariate distortion `D`, `u ↦ D u 1` is a univariate distortion on `[0, 1]`. -/
theorem IsBivariateDistortion.marginal_left {D : ℝ → ℝ → ℝ} (hD : IsBivariateDistortion D) :
    IsDistortionFun (fun u ↦ D u 1) :=
  ⟨hD.continuousOn_uncurry.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hu ↦ ⟨hu, zero_le_one, le_rfl⟩,
    fun _ hu₁ _ hu₂ huv ↦ hD.mono_left hu₁ hu₂ ⟨zero_le_one, le_rfl⟩ huv,
    hD.zero_left 1 ⟨zero_le_one, le_rfl⟩, hD.one_one⟩

/-- For any bivariate distortion `D`, `v ↦ D 1 v` is a univariate distortion on `[0, 1]`. -/
theorem IsBivariateDistortion.marginal_right {D : ℝ → ℝ → ℝ} (hD : IsBivariateDistortion D) :
    IsDistortionFun (fun v ↦ D 1 v) :=
  ⟨hD.continuousOn_uncurry.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hv ↦ ⟨⟨zero_le_one, le_rfl⟩, hv⟩,
    fun _ hv₁ _ hv₂ hvv ↦ hD.mono_right ⟨zero_le_one, le_rfl⟩ hv₁ hv₂ hvv,
    hD.zero_right 1 ⟨zero_le_one, le_rfl⟩, hD.one_one⟩

/-- Every bundled bivariate copula `C : Copula` induces a bivariate distortion function `C.cdf`. -/
theorem Copula.isBivariateDistortion_cdf (C : Copula) : IsBivariateDistortion C.cdf := by
  refine ⟨C.continuous_uncurry_cdf.continuousOn, fun u _ ↦ C.cdf_of_nonpos_right u le_rfl,
    fun v _ ↦ C.cdf_of_nonpos_left le_rfl v, by simpa using C.cdf_coe 1 1,
    fun u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hu hv ↦ ?_⟩
  rw [bivariateRectVol_apply, C.cdf_of_mem_Icc hu₂ hv₂, C.cdf_of_mem_Icc hu₂ hv₁,
    C.cdf_of_mem_Icc hu₁ hv₂, C.cdf_of_mem_Icc hu₁ hv₁, ← C.rectVol_def]
  exact C.rectVol_nonneg (Subtype.mk_le_mk.mpr hu) (Subtype.mk_le_mk.mpr hv)

/-- Restricting `D : ℝ → ℝ → ℝ` to `unitInterval` satisfies `IsCopula` if and only if `D` is a
bivariate distortion function with uniform marginals `D u 1 = u` and `D 1 v = v` on `[0, 1]`. -/
theorem isCopula_restrict_iff_isBivariateDistortion {D : ℝ → ℝ → ℝ} :
    IsCopula (fun u v : unitInterval ↦ D u v) ↔
      IsBivariateDistortion D ∧
        (∀ u ∈ Set.Icc 0 1, D u 1 = u) ∧ (∀ v ∈ Set.Icc 0 1, D 1 v = v) := by
  constructor
  · intro hC
    let C : Copula := Copula.ofIsCopula (fun u v : unitInterval ↦ D u v) hC
    have hD : IsBivariateDistortion D := C.isBivariateDistortion_cdf.congr fun u hu v hv ↦
      (C.cdf_of_mem_Icc hu hv).trans (Copula.ofIsCopula_apply _ hC ⟨u, hu⟩ ⟨v, hv⟩)
    rw [isCopula_iff] at hC
    exact ⟨hD, fun u hu ↦ hC.2.2.1 ⟨u, hu⟩, fun v hv ↦ hC.2.2.2.1 ⟨v, hv⟩⟩
  · rintro ⟨hD, hu1, hv1⟩
    rw [isCopula_iff]
    refine ⟨fun u ↦ hD.zero_right u u.property, fun v ↦ hD.zero_left v v.property,
      fun u ↦ hu1 u u.property, fun v ↦ hv1 v v.property, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
    simpa only [bivariateRectVol_apply] using hD.rectVol_nonneg u₁.property u₂.property
        v₁.property v₂.property hu hv

/-- Precomposing coordinates of `IsBivariateDistortion D` with univariate distortions `d₁, d₂`
yields a bivariate distortion function `(u, v) ↦ D (d₁ u) (d₂ v)`. -/
theorem IsBivariateDistortion.comp {D : ℝ → ℝ → ℝ} (hD : IsBivariateDistortion D)
    {d₁ d₂ : ℝ → ℝ} (hd₁ : IsDistortionFun d₁) (hd₂ : IsDistortionFun d₂) :
    IsBivariateDistortion (fun u v ↦ D (d₁ u) (d₂ v)) := by
  let S : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have hc₁ : ContinuousOn (fun p : ℝ × ℝ ↦ d₁ p.1) S :=
    hd₁.continuousOn.comp continuousOn_fst fun _ hp ↦ hp.1
  have hc₂ : ContinuousOn (fun p : ℝ × ℝ ↦ d₂ p.2) S :=
    hd₂.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
  refine ⟨hD.continuousOn_uncurry.comp (hc₁.prodMk hc₂) fun p hp ↦ ⟨hd₁.mem_Icc hp.1,
      hd₂.mem_Icc hp.2⟩,
    fun u hu ↦ by simp [hd₂.map_zero, hD.zero_right (d₁ u) (hd₁.mem_Icc hu)],
    fun v hv ↦ by simp [hd₁.map_zero, hD.zero_left (d₂ v) (hd₂.mem_Icc hv)],
    by simp [hd₁.map_one, hd₂.map_one, hD.one_one],
    fun u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hu hv ↦
      hD.rectVol_nonneg (hd₁.mem_Icc hu₁) (hd₁.mem_Icc hu₂) (hd₂.mem_Icc hv₁) (hd₂.mem_Icc hv₂)
        (hd₁.monotoneOn hu₁ hu₂ hu) (hd₂.monotoneOn hv₁ hv₂ hv)⟩

/-- Asymmetric polynomial `(u, v) ↦ u ^ 2 * v` as a bivariate distortion on `[0, 1]²`. -/
theorem isBivariateDistortion_sq_mul : IsBivariateDistortion (fun u v : ℝ ↦ u ^ 2 * v) := by
  refine (Copula.indep.isBivariateDistortion_cdf.comp
    (isDistortionFun_pow two_ne_zero) isDistortionFun_id).congr fun u hu v hv ↦ ?_
  dsimp only [id]
  rw [Copula.cdf_of_mem_Icc _ ((isDistortionFun_pow two_ne_zero).mem_Icc hu) hv, Copula.indep_apply]

/-- The bivariate distortion `(u, v) ↦ u ^ 2 * v` is not a bivariate copula on `unitInterval`. -/
theorem not_isCopula_sq_mul : ¬ IsCopula (fun u v : unitInterval ↦ (u : ℝ) ^ 2 * v) := by
  rw [isCopula_restrict_iff_isBivariateDistortion (D := fun u v : ℝ ↦ u ^ 2 * v)]
  rintro ⟨_, hu1, _⟩; have hhalf := hu1 (1 / 2) ⟨by norm_num, by norm_num⟩; norm_num at hhalf

/-- Positive non-vacuity witness for `ProbabilityTheory.IsBivariateDistortion`. -/
theorem exists_isBivariateDistortion : ∃ D : ℝ → ℝ → ℝ, IsBivariateDistortion D :=
  ⟨fun u v ↦ u ^ 2 * v, isBivariateDistortion_sq_mul⟩

/-- Strict separation witness: a bivariate distortion function that is not a bivariate copula. -/
theorem exists_isBivariateDistortion_not_isCopula :
    ∃ D : ℝ → ℝ → ℝ, IsBivariateDistortion D ∧ ¬ IsCopula (fun u v : unitInterval ↦ D u v) :=
  ⟨fun u v ↦ u ^ 2 * v, isBivariateDistortion_sq_mul, not_isCopula_sq_mul⟩

/-- The identically zero bivariate function is not a bivariate distortion function on `[0, 1]²`. -/
theorem not_isBivariateDistortion_zero : ¬ IsBivariateDistortion (fun _ _ : ℝ ↦ (0 : ℝ)) :=
  fun h ↦ zero_ne_one h.one_one

/-- The function `(u, v) ↦ -(u * v)` fails 2-increasingness and is not a bivariate distortion. -/
theorem not_isBivariateDistortion_neg_mul : ¬ IsBivariateDistortion (fun u v : ℝ ↦ -(u * v)) := by
  intro h
  have hrect := h.rectVol_nonneg ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one zero_le_one
  rw [bivariateRectVol_apply] at hrect; norm_num at hrect

/-- Negative non-tautology witness for `ProbabilityTheory.IsBivariateDistortion`. -/
theorem exists_not_isBivariateDistortion : ∃ D : ℝ → ℝ → ℝ, ¬ IsBivariateDistortion D :=
  ⟨fun _ _ ↦ 0, not_isBivariateDistortion_zero⟩

/-- Multiplicative-logarithmic bivariate function `S (-log (u * v))` on `(0, ∞)²`, grounded to `0`
when `u ≤ 0` or `v ≤ 0`. -/
noncomputable def mulLogDistortion (S : ℝ → ℝ) (u v : ℝ) : ℝ :=
  if u ≤ 0 ∨ v ≤ 0 then 0 else S (-Real.log (u * v))

/-- Function-level unfolding of `ProbabilityTheory.mulLogDistortion`. -/
theorem mulLogDistortion_def (S : ℝ → ℝ) :
    mulLogDistortion S = fun u v ↦ if u ≤ 0 ∨ v ≤ 0 then 0 else S (-Real.log (u * v)) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.mulLogDistortion`. -/
@[simp, grind =] theorem mulLogDistortion_apply (S : ℝ → ℝ) (u v : ℝ) :
    mulLogDistortion S u v = if u ≤ 0 ∨ v ≤ 0 then 0 else S (-Real.log (u * v)) := (rfl)

private lemma mulLogDistortion_of_nonpos_left (S : ℝ → ℝ) {u : ℝ} (hu : u ≤ 0) (v : ℝ) :
    mulLogDistortion S u v = 0 := by simp [mulLogDistortion_apply, hu]

private lemma mulLogDistortion_of_nonpos_right (S : ℝ → ℝ) (u : ℝ) {v : ℝ} (hv : v ≤ 0) :
    mulLogDistortion S u v = 0 := by simp [mulLogDistortion_apply, hv]

private lemma mulLogDistortion_of_pos (S : ℝ → ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    mulLogDistortion S u v = S (-Real.log (u * v)) := by
  simp [mulLogDistortion_apply, hu.not_ge, hv.not_ge]

private lemma convexOn_Ici_add_sub_nonneg {S : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) S)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    0 ≤ S (a₁ + b₁) - S (a₁ + b₂) - S (a₂ + b₁) + S (a₂ + b₂) := by
  have hx : 0 ≤ a₁ + b₁ := add_nonneg ha₁ hb₁
  have hw : 0 ≤ a₂ + b₂ := add_nonneg (ha₁.trans ha) (hb₁.trans hb)
  rcases eq_or_lt_of_le (add_le_add ha hb) with hxw | hxw
  · rw [show a₁ + b₂ = a₁ + b₁ by linarith, show a₂ + b₁ = a₁ + b₁ by linarith, ← hxw]
    ring_nf; exact le_rfl
  · have hpos : 0 < a₂ + b₂ - (a₁ + b₁) := sub_pos.mpr hxw
    let t := (a₁ + b₂ - (a₁ + b₁)) / (a₂ + b₂ - (a₁ + b₁))
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith))
    have hy_eq : (1 - t) * (a₁ + b₁) + t * (a₂ + b₂) = a₁ + b₂ := by
      have hne := hpos.ne'; dsimp only [t]; field_simp; ring
    have hz_eq : t * (a₁ + b₁) + (1 - t) * (a₂ + b₂) = a₂ + b₁ := by linarith [hy_eq]
    have h1 := hconv.2 hx hw ht1 ht0 (sub_add_cancel 1 t)
    have h2 := hconv.2 hx hw ht0 ht1 (add_sub_cancel t 1)
    simp only [smul_eq_mul, hy_eq, hz_eq] at h1 h2; linarith

/-- Every continuous, antitone, convex survival generator `S` on `[0, ∞)` with `S 0 = 1` and
`lim_{t → +∞} S t = 0` induces a bivariate distortion function `mulLogDistortion S` on `[0, 1]²`. -/
theorem isBivariateDistortion_mulLogDistortion {S : ℝ → ℝ} (hcont : ContinuousOn S (Set.Ici 0))
    (hanti : AntitoneOn S (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) S) (hS0 : S 0 = 1)
    (htend : Tendsto S atTop (𝓝 0)) : IsBivariateDistortion (mulLogDistortion S) := by
  have hS_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ S r := fun r hr ↦
    le_of_tendsto htend (eventually_atTop.mpr ⟨r, fun s hrs ↦ hanti hr (hr.trans hrs) hrs⟩)
  have hlog_nonneg : ∀ {u v : ℝ}, 0 < u → u ≤ 1 → 0 < v → v ≤ 1 → 0 ≤ -Real.log (u * v) :=
    fun hu hu1 hv hv1 ↦ neg_nonneg.mpr (Real.log_nonpos (mul_pos hu hv).le (by nlinarith))
  refine ⟨?_, fun u _ ↦ mulLogDistortion_of_nonpos_right S u le_rfl,
    fun v _ ↦ mulLogDistortion_of_nonpos_left S le_rfl v,
    by rw [mulLogDistortion_of_pos S zero_lt_one zero_lt_one, mul_one, Real.log_one, neg_zero, hS0],
    ?_⟩
  · intro p hp
    by_cases hp_pos : 0 < p.1 ∧ 0 < p.2
    · have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} :=
        (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_const continuous_snd)
      have hlog_cont : ContinuousAt (fun q : ℝ × ℝ ↦ -Real.log (q.1 * q.2)) p :=
        ((continuous_fst.mul continuous_snd).continuousAt.log
          (mul_ne_zero hp_pos.1.ne' hp_pos.2.ne')).neg
      have hS_within : ContinuousWithinAt (S ∘ fun q : ℝ × ℝ ↦ -Real.log (q.1 * q.2))
          ((Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∩ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2}) p :=
        ContinuousWithinAt.comp
          (hcont (-Real.log (p.1 * p.2)) (hlog_nonneg hp_pos.1 hp.1.2 hp_pos.2 hp.2.2))
          hlog_cont.continuousWithinAt fun q hq ↦ hlog_nonneg hq.2.1 hq.1.1.2 hq.2.2 hq.1.2.2
      have heq : Function.uncurry (mulLogDistortion S) =ᶠ[𝓝[Set.Icc 0 1 ×ˢ Set.Icc 0 1] p]
          (S ∘ fun q : ℝ × ℝ ↦ -Real.log (q.1 * q.2)) := by
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hp_pos)] with q hq
        exact mulLogDistortion_of_pos S hq.1 hq.2
      exact ((continuousWithinAt_inter (hopen.mem_nhds hp_pos)).mp hS_within).congr_of_eventuallyEq
        heq (mulLogDistortion_of_pos S hp_pos.1 hp_pos.2)
    · have hp_le : p.1 ≤ 0 ∨ p.2 ≤ 0 := (le_or_gt p.1 0).imp_right fun h1 ↦
        le_of_not_gt fun h2 ↦ hp_pos ⟨h1, h2⟩
      have hp_mul : p.1 * p.2 = 0 := hp_le.elim
        (fun h1 ↦ by rw [le_antisymm h1 hp.1.1, zero_mul])
        (fun h2 ↦ by rw [le_antisymm h2 hp.2.1, mul_zero])
      rw [ContinuousWithinAt, show Function.uncurry (mulLogDistortion S) p = 0 by
        simp [Function.uncurry, mulLogDistortion_apply, hp_le], Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend ε hε
      let K := max M 0
      have hmul_cont :
          Tendsto (fun q : ℝ × ℝ ↦ q.1 * q.2) (𝓝[Set.Icc 0 1 ×ˢ Set.Icc 0 1] p) (𝓝 0) := by
        rw [← hp_mul]; exact (continuous_fst.mul continuous_snd).continuousAt.continuousWithinAt
      filter_upwards [hmul_cont.eventually (gt_mem_nhds (Real.exp_pos (-K)))] with q hq_mul
      rw [Real.dist_eq, sub_zero]
      by_cases hq_le : q.1 ≤ 0 ∨ q.2 ≤ 0
      · simp [Function.uncurry, mulLogDistortion_apply, hq_le, hε]
      · push Not at hq_le
        rw [show Function.uncurry (mulLogDistortion S) q = S (-Real.log (q.1 * q.2)) from
          mulLogDistortion_of_pos S hq_le.1 hq_le.2]
        have hlog_lt := (Real.log_lt_iff_lt_exp (mul_pos hq_le.1 hq_le.2)).mpr hq_mul
        simpa [Real.dist_eq] using hM (-Real.log (q.1 * q.2))
          ((le_max_left M 0).trans (by linarith))
  · intro u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hu hv
    rw [bivariateRectVol_apply]
    rcases eq_or_lt_of_le hu₂.1 with rfl | hu₂_pos
    · rw [le_antisymm hu hu₁.1]; simp [mulLogDistortion_apply]
    · rcases eq_or_lt_of_le hv₂.1 with rfl | hv₂_pos
      · rw [le_antisymm hv hv₁.1]; simp [mulLogDistortion_apply]
      · rcases eq_or_lt_of_le hu₁.1 with rfl | hu₁_pos
        · rw [mulLogDistortion_of_nonpos_left S le_rfl, mulLogDistortion_of_nonpos_left S le_rfl]
          rcases eq_or_lt_of_le hv₁.1 with rfl | hv₁_pos
          · rw [mulLogDistortion_of_nonpos_right S u₂ le_rfl,
              mulLogDistortion_of_pos S hu₂_pos hv₂_pos]
            linarith [hS_nonneg (-Real.log (u₂ * v₂)) (hlog_nonneg hu₂_pos hu₂.2 hv₂_pos hv₂.2)]
          · rw [mulLogDistortion_of_pos S hu₂_pos hv₂_pos,
              mulLogDistortion_of_pos S hu₂_pos hv₁_pos]
            linarith [hanti (hlog_nonneg hu₂_pos hu₂.2 hv₂_pos hv₂.2)
              (hlog_nonneg hu₂_pos hu₂.2 hv₁_pos hv₁.2) (neg_le_neg (Real.log_le_log
                (mul_pos hu₂_pos hv₁_pos) (mul_le_mul_of_nonneg_left hv hu₂_pos.le)))]
        · rcases eq_or_lt_of_le hv₁.1 with rfl | hv₁_pos
          · rw [mulLogDistortion_of_nonpos_right S u₂ le_rfl,
              mulLogDistortion_of_nonpos_right S u₁ le_rfl,
              mulLogDistortion_of_pos S hu₂_pos hv₂_pos, mulLogDistortion_of_pos S hu₁_pos hv₂_pos]
            linarith [hanti (hlog_nonneg hu₂_pos hu₂.2 hv₂_pos hv₂.2)
              (hlog_nonneg hu₁_pos hu₁.2 hv₂_pos hv₂.2) (neg_le_neg (Real.log_le_log
                (mul_pos hu₁_pos hv₂_pos) (mul_le_mul_of_nonneg_right hu hv₂_pos.le)))]
          · rw [mulLogDistortion_of_pos S hu₂_pos hv₂_pos,
              mulLogDistortion_of_pos S hu₂_pos hv₁_pos,
              mulLogDistortion_of_pos S hu₁_pos hv₂_pos,
              mulLogDistortion_of_pos S hu₁_pos hv₁_pos,
              Real.log_mul hu₂_pos.ne' hv₂_pos.ne', Real.log_mul hu₂_pos.ne' hv₁_pos.ne',
              Real.log_mul hu₁_pos.ne' hv₂_pos.ne', Real.log_mul hu₁_pos.ne' hv₁_pos.ne']
            simp only [neg_add_rev, add_comm (-Real.log v₂), add_comm (-Real.log v₁)]
            exact convexOn_Ici_add_sub_nonneg hconv
              (neg_nonneg.mpr (Real.log_nonpos hu₂_pos.le hu₂.2))
              (neg_le_neg (Real.log_le_log hu₁_pos hu))
              (neg_nonneg.mpr (Real.log_nonpos hv₂_pos.le hv₂.2))
              (neg_le_neg (Real.log_le_log hv₁_pos hv))

end BivariateDistortion

/-! ### Dual survival bivariate distortions, survival copula bridge, and mixed partials -/

section SurvivalBivariateDistortion

/-- Dual survival bivariate distortion `1 - D (1 - u) 1 - D 1 (1 - v) + D (1 - u) (1 - v)`. -/
def survivalBivariateDistortion (D : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  1 - D (1 - u) 1 - D 1 (1 - v) + D (1 - u) (1 - v)

/-- Function-level unfolding of `ProbabilityTheory.survivalBivariateDistortion`. -/
theorem survivalBivariateDistortion_def (D : ℝ → ℝ → ℝ) :
    survivalBivariateDistortion D = fun u v ↦ 1 - D (1 - u) 1 - D 1 (1 - v) + D (1 - u) (1 - v) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.survivalBivariateDistortion`. -/
@[simp, grind =] theorem survivalBivariateDistortion_apply (D : ℝ → ℝ → ℝ) (u v : ℝ) :
    survivalBivariateDistortion D u v = 1 - D (1 - u) 1 - D 1 (1 - v) + D (1 - u) (1 - v) := (rfl)

/-- Reflected planar 2-increment identity for `ProbabilityTheory.survivalBivariateDistortion`. -/
theorem bivariateRectVol_survivalBivariateDistortion (D : ℝ → ℝ → ℝ) (u₁ u₂ v₁ v₂ : ℝ) :
    bivariateRectVol (survivalBivariateDistortion D) u₁ u₂ v₁ v₂ =
      bivariateRectVol D (1 - u₂) (1 - u₁) (1 - v₂) (1 - v₁) := by
  simp only [bivariateRectVol_apply, survivalBivariateDistortion_apply]; ring

/-- For `IsBivariateDistortion D`, `survivalBivariateDistortion D u v` equals
`bivariateRectVol D (1 - u) 1 (1 - v) 1`. -/
theorem IsBivariateDistortion.bivariateRectVol_one_sub {D : ℝ → ℝ → ℝ}
    (hD : IsBivariateDistortion D) (u v : ℝ) :
    bivariateRectVol D (1 - u) 1 (1 - v) 1 = survivalBivariateDistortion D u v := by
  simp only [bivariateRectVol_apply, survivalBivariateDistortion_apply, hD.one_one]; ring

private lemma survivalBivariateDistortion_involutive_of_grounded {D : ℝ → ℝ → ℝ}
    (h0R : ∀ u ∈ Set.Icc 0 1, D u 0 = 0) (h0L : ∀ v ∈ Set.Icc 0 1, D 0 v = 0)
    {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    survivalBivariateDistortion (survivalBivariateDistortion D) u v = D u v := by
  simp only [survivalBivariateDistortion_apply, sub_sub_cancel, sub_self]
  rw [h0R 1 ⟨zero_le_one, le_rfl⟩, h0R u hu, h0L 1 ⟨zero_le_one, le_rfl⟩, h0L v hv]; ring

/-- Involution of `survivalBivariateDistortion` on `[0, 1]²` for any bivariate distortion `D`. -/
theorem IsBivariateDistortion.survivalBivariateDistortion_survivalBivariateDistortion
    {D : ℝ → ℝ → ℝ} (hD : IsBivariateDistortion D) {u v : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hv : v ∈ Set.Icc 0 1) :
    survivalBivariateDistortion (survivalBivariateDistortion D) u v = D u v :=
  survivalBivariateDistortion_involutive_of_grounded hD.zero_right hD.zero_left hu hv

/-- Dual survival bivariate distortions preserve `ProbabilityTheory.IsBivariateDistortion`. -/
theorem IsBivariateDistortion.survivalBivariateDistortion {D : ℝ → ℝ → ℝ}
    (hD : IsBivariateDistortion D) :
    IsBivariateDistortion (ProbabilityTheory.survivalBivariateDistortion D) := by
  let S : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have hc₁ : ContinuousOn (fun p : ℝ × ℝ ↦ D (1 - p.1) 1) S :=
    hD.continuousOn_uncurry.comp ((continuousOn_const.sub continuousOn_fst).prodMk
      continuousOn_const) fun p hp ↦ ⟨Set.Icc.one_sub_mem hp.1, zero_le_one, le_rfl⟩
  have hc₂ : ContinuousOn (fun p : ℝ × ℝ ↦ D 1 (1 - p.2)) S :=
    hD.continuousOn_uncurry.comp (continuousOn_const.prodMk
      (continuousOn_const.sub continuousOn_snd)) fun p hp ↦ ⟨⟨zero_le_one, le_rfl⟩,
        Set.Icc.one_sub_mem hp.2⟩
  have hc₃ : ContinuousOn (fun p : ℝ × ℝ ↦ D (1 - p.1) (1 - p.2)) S :=
    hD.continuousOn_uncurry.comp ((continuousOn_const.sub continuousOn_fst).prodMk
      (continuousOn_const.sub continuousOn_snd)) fun p hp ↦ ⟨Set.Icc.one_sub_mem hp.1,
        Set.Icc.one_sub_mem hp.2⟩
  refine ⟨((continuousOn_const.sub hc₁).sub hc₂).add hc₃,
    fun u _ ↦ by simp only [survivalBivariateDistortion_apply, sub_zero, hD.one_one]; ring,
    fun v _ ↦ by simp only [survivalBivariateDistortion_apply, sub_zero, hD.one_one]; ring,
    by simp only [survivalBivariateDistortion_apply, sub_self, hD.zero_left 1 ⟨zero_le_one, le_rfl⟩,
         hD.zero_right 1 ⟨zero_le_one, le_rfl⟩, hD.zero_right 0 ⟨le_rfl, zero_le_one⟩]; ring,
    fun u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hu hv ↦ ?_⟩
  rw [bivariateRectVol_survivalBivariateDistortion]
  exact hD.rectVol_nonneg (Set.Icc.one_sub_mem hu₂) (Set.Icc.one_sub_mem hu₁)
    (Set.Icc.one_sub_mem hv₂) (Set.Icc.one_sub_mem hv₁)
    (sub_le_sub_left hu 1) (sub_le_sub_left hv 1)

/-- For functions grounded on the lower axes of `[0, 1]²`, `survivalBivariateDistortion` preserves
and reflects `ProbabilityTheory.IsBivariateDistortion`. -/
theorem isBivariateDistortion_survivalBivariateDistortion_iff {D : ℝ → ℝ → ℝ}
    (h0R : ∀ u ∈ Set.Icc 0 1, D u 0 = 0) (h0L : ∀ v ∈ Set.Icc 0 1, D 0 v = 0) :
    IsBivariateDistortion (survivalBivariateDistortion D) ↔ IsBivariateDistortion D :=
  ⟨fun h ↦ (isBivariateDistortion_congr fun _ hu _ hv ↦
      survivalBivariateDistortion_involutive_of_grounded h0R h0L hu hv).mp
        h.survivalBivariateDistortion,
    fun h ↦ h.survivalBivariateDistortion⟩

/-- First marginal of `survivalBivariateDistortion D` on `[0, 1]` as `dualDistortion (D · 1)`. -/
theorem IsBivariateDistortion.survivalBivariateDistortion_apply_one_right {D : ℝ → ℝ → ℝ}
    (hD : IsBivariateDistortion D) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    ProbabilityTheory.survivalBivariateDistortion D u 1 = dualDistortion (fun t ↦ D t 1) u := by
  simp only [survivalBivariateDistortion_apply, dualDistortion_apply, sub_self,
    hD.zero_right 1 ⟨zero_le_one, le_rfl⟩, hD.zero_right (1 - u) (Set.Icc.one_sub_mem hu)]; ring

/-- Second marginal of `survivalBivariateDistortion D` on `[0, 1]` as `dualDistortion (D 1 ·)`. -/
theorem IsBivariateDistortion.survivalBivariateDistortion_apply_one_left {D : ℝ → ℝ → ℝ}
    (hD : IsBivariateDistortion D) {v : ℝ} (hv : v ∈ Set.Icc 0 1) :
    ProbabilityTheory.survivalBivariateDistortion D 1 v = dualDistortion (fun t ↦ D 1 t) v := by
  simp only [survivalBivariateDistortion_apply, dualDistortion_apply, sub_self,
    hD.zero_left 1 ⟨zero_le_one, le_rfl⟩, hD.zero_left (1 - v) (Set.Icc.one_sub_mem hv)]; ring

/-- Exact bridge between `survivalBivariateDistortion C.cdf` and `Copula.survival`. -/
theorem Copula.survivalBivariateDistortion_cdf (C : Copula) (u v : unitInterval) :
    survivalBivariateDistortion C.cdf u v = C.survival u v := by
  simp only [survivalBivariateDistortion_apply, Copula.survival_apply]
  rw [← unitInterval.coe_symm_eq u, ← unitInterval.coe_symm_eq v,
    show (1 : ℝ) = ((1 : unitInterval) : ℝ) from rfl,
    C.cdf_coe, C.cdf_coe, C.cdf_coe, C.one_right, C.one_left,
    unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, Icc.coe_one]; ring

/-- When `D` restricts to a bivariate copula, `survivalBivariateDistortion D` reduces on `[0, 1]²`
to `u + v - 1 + D (1 - u) (1 - v)`. -/
theorem survivalBivariateDistortion_of_isCopula {D : ℝ → ℝ → ℝ}
    (hC : IsCopula (fun u v : unitInterval ↦ D u v)) {u v : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hv : v ∈ Set.Icc 0 1) :
    survivalBivariateDistortion D u v = u + v - 1 + D (1 - u) (1 - v) := by
  rcases isCopula_restrict_iff_isBivariateDistortion.mp hC with ⟨_, hu1, hv1⟩
  simp only [survivalBivariateDistortion_apply, hu1 (1 - u) (Set.Icc.one_sub_mem hu),
    hv1 (1 - v) (Set.Icc.one_sub_mem hv)]; ring

/-- Dual survival distortion preserves `ProbabilityTheory.IsCopula` on `unitInterval`. -/
theorem IsCopula.survivalBivariateDistortion {D : ℝ → ℝ → ℝ}
    (hC : IsCopula (fun u v : unitInterval ↦ D u v)) :
    IsCopula (fun u v : unitInterval ↦ ProbabilityTheory.survivalBivariateDistortion D u v) := by
  rcases isCopula_restrict_iff_isBivariateDistortion.mp hC with ⟨hD, hu1, hv1⟩
  refine isCopula_restrict_iff_isBivariateDistortion.mpr
    ⟨hD.survivalBivariateDistortion, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · rw [hD.survivalBivariateDistortion_apply_one_right hu, dualDistortion_apply,
      hu1 (1 - u) (Set.Icc.one_sub_mem hu)]; ring
  · rw [hD.survivalBivariateDistortion_apply_one_left hv, dualDistortion_apply,
      hv1 (1 - v) (Set.Icc.one_sub_mem hv)]; ring

/-- Inclusion–exclusion identity linking distorted joint cumulative distribution values to
`survivalBivariateDistortion D (1 - H₁ x₁) (1 - H₂ x₂)`. -/
theorem one_sub_distorted_joint_cdf_eq_survivalBivariateDistortion (D : ℝ → ℝ → ℝ)
    (H₁ H₂ : ℝ → ℝ) (x₁ x₂ : ℝ) :
    1 - D (H₁ x₁) 1 - D 1 (H₂ x₂) + D (H₁ x₁) (H₂ x₂) =
      survivalBivariateDistortion D (1 - H₁ x₁) (1 - H₂ x₂) := by
  simp only [survivalBivariateDistortion_apply, sub_sub_cancel]

/-- Equivalence between distorted joint cumulative distribution and dual survival specifications. -/
theorem distorted_joint_cdf_eq_iff_joint_survival_eq {F D : ℝ → ℝ → ℝ}
    {F₁ F₂ H₁ H₂ : ℝ → ℝ} {x₁ x₂ : ℝ} (hF₁ : F₁ x₁ = D (H₁ x₁) 1) (hF₂ : F₂ x₂ = D 1 (H₂ x₂)) :
    F x₁ x₂ = D (H₁ x₁) (H₂ x₂) ↔
      1 - F₁ x₁ - F₂ x₂ + F x₁ x₂ = survivalBivariateDistortion D (1 - H₁ x₁) (1 - H₂ x₂) := by
  rw [hF₁, hF₂, ← one_sub_distorted_joint_cdf_eq_survivalBivariateDistortion]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by linarith⟩

/-- Reconstruction of `D (H₁ x₁) (H₂ x₂)` from dual survival marginals and joint survival when `D`
is grounded on the lower axes of `[0, 1]²`. -/
theorem distorted_joint_cdf_of_joint_survival {S D : ℝ → ℝ → ℝ} {S₁ S₂ H₁ H₂ : ℝ → ℝ}
    {x₁ x₂ : ℝ} (h0R : ∀ u ∈ Set.Icc 0 1, D u 0 = 0) (h0L : ∀ v ∈ Set.Icc 0 1, D 0 v = 0)
    (hH₁ : H₁ x₁ ∈ Set.Icc 0 1) (hH₂ : H₂ x₂ ∈ Set.Icc 0 1)
    (hS : S x₁ x₂ = survivalBivariateDistortion D (1 - H₁ x₁) (1 - H₂ x₂))
    (hS₁ : S₁ x₁ = survivalBivariateDistortion D (1 - H₁ x₁) 1)
    (hS₂ : S₂ x₂ = survivalBivariateDistortion D 1 (1 - H₂ x₂)) :
    1 - S₁ x₁ - S₂ x₂ + S x₁ x₂ = D (H₁ x₁) (H₂ x₂) := by
  rw [hS, hS₁, hS₂, one_sub_distorted_joint_cdf_eq_survivalBivariateDistortion, sub_sub_cancel,
    sub_sub_cancel, survivalBivariateDistortion_involutive_of_grounded h0R h0L hH₁ hH₂]

/-- Mixed-partial `HasDerivAt` invariance for `survivalBivariateDistortion`. -/
theorem hasDerivAt_deriv_survivalBivariateDistortion {D : ℝ → ℝ → ℝ} {D₂ : ℝ → ℝ}
    {c₁ d₁₂ u₀ v₀ : ℝ}
    (hD₂ : ∀ᶠ s in 𝓝 (1 - u₀), HasDerivAt (fun t ↦ D s t) (D₂ s) (1 - v₀))
    (hD₁_edge : HasDerivAt (fun t ↦ D 1 t) c₁ (1 - v₀))
    (hD₁₂ : HasDerivAt D₂ d₁₂ (1 - u₀)) :
    HasDerivAt (fun u ↦ deriv (fun v ↦ survivalBivariateDistortion D u v) v₀) d₁₂ u₀ := by
  have hsub_v : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) v₀ := (hasDerivAt_id v₀).const_sub 1
  have hsub_u : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) u₀ := (hasDerivAt_id u₀).const_sub 1
  have hev : (fun u ↦ deriv (fun v ↦ survivalBivariateDistortion D u v) v₀) =ᶠ[𝓝 u₀]
      fun u ↦ c₁ - D₂ (1 - u) := by
    filter_upwards [hsub_u.continuousAt.eventually hD₂] with u hu
    have hsum : HasDerivAt (fun v ↦ survivalBivariateDistortion D u v)
        ((0 - c₁ * (-1)) + D₂ (1 - u) * (-1)) v₀ :=
      ((hasDerivAt_const v₀ (1 - D (1 - u) 1)).sub (HasDerivAt.comp v₀ hD₁_edge hsub_v)).add
        (HasDerivAt.comp v₀ hu hsub_v)
    rw [hsum.deriv]; ring
  rw [show d₁₂ = -(d₁₂ * (-1)) by ring]
  exact ((HasDerivAt.comp u₀ hD₁₂ hsub_u).const_sub c₁).congr_of_eventuallyEq hev

/-- Mixed-partial `deriv` identity for `survivalBivariateDistortion`:
`∂₁ ∂₂ (survivalBivariateDistortion D) (u₀, v₀) = ∂₁ ∂₂ D (1 - u₀, 1 - v₀)`. -/
theorem deriv_deriv_survivalBivariateDistortion {D : ℝ → ℝ → ℝ} {D₂ : ℝ → ℝ}
    {c₁ d₁₂ u₀ v₀ : ℝ}
    (hD₂ : ∀ᶠ s in 𝓝 (1 - u₀), HasDerivAt (fun t ↦ D s t) (D₂ s) (1 - v₀))
    (hD₁_edge : HasDerivAt (fun t ↦ D 1 t) c₁ (1 - v₀))
    (hD₁₂ : HasDerivAt D₂ d₁₂ (1 - u₀)) :
    deriv (fun u ↦ deriv (fun v ↦ survivalBivariateDistortion D u v) v₀) u₀ =
      deriv (fun s ↦ deriv (fun t ↦ D s t) (1 - v₀)) (1 - u₀) := by
  rw [(hasDerivAt_deriv_survivalBivariateDistortion hD₂ hD₁_edge hD₁₂).deriv,
    (hD₁₂.congr_of_eventuallyEq (hD₂.mono fun _ hs ↦ hs.deriv)).deriv]

/-- Mixed-partial `HasDerivAt` chain rule `d₁₂ * h₁ * h₂` for `K (S₁ t₁) (S₂ t₂)` when `S₁, S₂`
have derivatives `-h₁, -h₂`. -/
theorem hasDerivAt_deriv_distorted_joint_survival {K : ℝ → ℝ → ℝ} {K₂ S₁ S₂ : ℝ → ℝ}
    {d₁₂ h₁ h₂ x₁ x₂ : ℝ}
    (hK₂ : ∀ᶠ u in 𝓝 (S₁ x₁), HasDerivAt (fun v ↦ K u v) (K₂ u) (S₂ x₂))
    (hK₁₂ : HasDerivAt K₂ d₁₂ (S₁ x₁))
    (hS₁ : HasDerivAt S₁ (-h₁) x₁) (hS₂ : HasDerivAt S₂ (-h₂) x₂) :
    HasDerivAt (fun t₁ ↦ deriv (fun t₂ ↦ K (S₁ t₁) (S₂ t₂)) x₂) (d₁₂ * h₁ * h₂) x₁ := by
  have hev : (fun t₁ ↦ deriv (fun t₂ ↦ K (S₁ t₁) (S₂ t₂)) x₂) =ᶠ[𝓝 x₁]
      fun t₁ ↦ K₂ (S₁ t₁) * (-h₂) := by
    filter_upwards [hS₁.continuousAt.eventually hK₂] with t₁ ht₁
    exact (HasDerivAt.comp x₂ ht₁ hS₂).deriv
  rw [show d₁₂ * h₁ * h₂ = (d₁₂ * (-h₁)) * (-h₂) by ring]
  exact ((HasDerivAt.comp x₁ hK₁₂ hS₁).mul_const (-h₂)).congr_of_eventuallyEq hev

/-- Mixed-partial `deriv` density formula for `K (S₁ x₁) (S₂ x₂)` when `S₁, S₂` have derivatives
`-h₁, -h₂`. -/
theorem deriv_deriv_distorted_joint_survival {K : ℝ → ℝ → ℝ} {K₂ S₁ S₂ : ℝ → ℝ}
    {d₁₂ h₁ h₂ x₁ x₂ : ℝ}
    (hK₂ : ∀ᶠ u in 𝓝 (S₁ x₁), HasDerivAt (fun v ↦ K u v) (K₂ u) (S₂ x₂))
    (hK₁₂ : HasDerivAt K₂ d₁₂ (S₁ x₁))
    (hS₁ : HasDerivAt S₁ (-h₁) x₁) (hS₂ : HasDerivAt S₂ (-h₂) x₂) :
    deriv (fun t₁ ↦ deriv (fun t₂ ↦ K (S₁ t₁) (S₂ t₂)) x₂) x₁ =
      deriv (fun u ↦ deriv (fun v ↦ K u v) (S₂ x₂)) (S₁ x₁) * h₁ * h₂ := by
  rw [(hasDerivAt_deriv_distorted_joint_survival hK₂ hK₁₂ hS₁ hS₂).deriv,
    (hK₁₂.congr_of_eventuallyEq (hK₂.mono fun _ hu ↦ hu.deriv)).deriv]

/-- Mixed-partial `HasDerivAt` chain rule `d₁₂ * f₁ * f₂` for `D (H₁ t₁) (H₂ t₂)` when `H₁, H₂`
have derivatives `f₁, f₂`. -/
theorem hasDerivAt_deriv_distorted_joint_cdf {D : ℝ → ℝ → ℝ} {D₂ H₁ H₂ : ℝ → ℝ}
    {d₁₂ f₁ f₂ x₁ x₂ : ℝ}
    (hD₂ : ∀ᶠ u in 𝓝 (H₁ x₁), HasDerivAt (fun v ↦ D u v) (D₂ u) (H₂ x₂))
    (hD₁₂ : HasDerivAt D₂ d₁₂ (H₁ x₁))
    (hH₁ : HasDerivAt H₁ f₁ x₁) (hH₂ : HasDerivAt H₂ f₂ x₂) :
    HasDerivAt (fun t₁ ↦ deriv (fun t₂ ↦ D (H₁ t₁) (H₂ t₂)) x₂) (d₁₂ * f₁ * f₂) x₁ := by
  have h := hasDerivAt_deriv_distorted_joint_survival hD₂ hD₁₂
    (by simpa only [neg_neg] using hH₁ : HasDerivAt H₁ (- -f₁) x₁)
    (by simpa only [neg_neg] using hH₂ : HasDerivAt H₂ (- -f₂) x₂)
  rwa [show d₁₂ * -f₁ * -f₂ = d₁₂ * f₁ * f₂ by ring] at h

/-- Mixed-partial `deriv` density formula for `D (H₁ x₁) (H₂ x₂)` when `H₁, H₂` have derivatives
`f₁, f₂`. -/
theorem deriv_deriv_distorted_joint_cdf {D : ℝ → ℝ → ℝ} {D₂ H₁ H₂ : ℝ → ℝ}
    {d₁₂ f₁ f₂ x₁ x₂ : ℝ}
    (hD₂ : ∀ᶠ u in 𝓝 (H₁ x₁), HasDerivAt (fun v ↦ D u v) (D₂ u) (H₂ x₂))
    (hD₁₂ : HasDerivAt D₂ d₁₂ (H₁ x₁))
    (hH₁ : HasDerivAt H₁ f₁ x₁) (hH₂ : HasDerivAt H₂ f₂ x₂) :
    deriv (fun t₁ ↦ deriv (fun t₂ ↦ D (H₁ t₁) (H₂ t₂)) x₂) x₁ =
      deriv (fun u ↦ deriv (fun v ↦ D u v) (H₂ x₂)) (H₁ x₁) * f₁ * f₂ := by
  rw [(hasDerivAt_deriv_distorted_joint_cdf hD₂ hD₁₂ hH₁ hH₂).deriv,
    (hD₁₂.congr_of_eventuallyEq (hD₂.mono fun _ hu ↦ hu.deriv)).deriv]

end SurvivalBivariateDistortion

end ProbabilityTheory
