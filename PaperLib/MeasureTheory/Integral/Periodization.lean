module

public import TauCeti.MeasureTheory.Measure.AddCircle

import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Periodization on the Additive Circle and Weil Unfolding

This module develops periodization (automorphization) of real-variable functions onto the
additive circle `AddCircle p = ℝ ⧸ AddSubgroup.zmultiples p` via `QuotientAddGroup.automorphize`,
establishing algebraic and translation rules, `ℝ≥0∞`-valued Tonelli unfolding, finite-measure-
support finiteness and automatic `AEStronglyMeasurable` descent, and Weil's $L^1$ Bochner
unfolding theorem.

## Main declarations

- Algebraic & translation calculus: `QuotientAddGroup.automorphize_zero`,
  `QuotientAddGroup.automorphize_indicator_preimage`,
  `QuotientAddGroup.automorphize_comp_add_right`, `QuotientAddGroup.automorphize_comp_sub_right`,
  `QuotientAddGroup.automorphize_comp_add_mem`, `QuotientAddGroup.automorphize_comp_sub_mem`,
  `QuotientAddGroup.automorphize_mul_comp_mk`, `QuotientAddGroup.automorphize_comp_mk_mul`,
  `QuotientAddGroup.automorphize_ennreal_mul_comp_mk`.
- Circle series, order & null-set bridge: `AddCircle.automorphize_comp_add_int_mul`,
  `AddCircle.automorphize_comp_sub_int_mul`, `AddCircle.periodic_tsum_add_mul`,
  `AddCircle.automorphize_coe_eq_tsum_add_mul`, `AddCircle.automorphize_coe_eq_tsum_sub_mul`,
  `AddCircle.automorphize_add_of_summable`, `AddCircle.automorphize_finset_sum_of_summable`,
  `AddCircle.automorphize_eq_of_support_subset_Ico`,
  `AddCircle.automorphize_eq_of_support_subset_Ioc`, `AddCircle.automorphize_nonneg`,
  `AddCircle.ae_all_int_add_mul`, `AddCircle.ae_coe_iff`,
  `AddCircle.nullMeasurableSet_preimage_coe`, `AddCircle.ae_all_fiber_add_mul`,
  `AddCircle.automorphize_ae_eq_of_ae_eq`, `AddCircle.ae_automorphize_nonneg`.
- Nonnegative Tonelli unfolding & quotient image measures:
  `AddCircle.measurable_automorphize_ennreal`, `AddCircle.aemeasurable_automorphize_ennreal`,
  `AddCircle.lintegral_automorphize_eq`, `AddCircle.lintegral_Ioc_tsum_add_mul`,
  `AddCircle.setLIntegral_automorphize_eq`, `AddCircle.lintegral_haarAddCircle_automorphize_eq`,
  `AddCircle.automorphize_indicator_one_coe_eq_encard`,
  `AddCircle.coe_image_eq_setOf_one_le_automorphize`, `AddCircle.measurableSet_coe_image`,
  `AddCircle.measure_coe_image_le`, `AddCircle.nullMeasurableSet_coe_image`,
  `AddCircle.measure_coe_image_eq_iff`.
- Finite-measure-support periodization & measurability:
  `AddCircle.ae_finite_mem_add_mul_of_measure_ne_top`,
  `AddCircle.ae_finite_mem_sub_mul_of_measure_ne_top`,
  `AddCircle.ae_real_finite_mem_add_mul_of_measure_ne_top`,
  `AddCircle.ae_real_finite_mem_sub_mul_of_measure_ne_top`,
  `AddCircle.ae_finite_support_add_mul_of_support_measure_ne_top`,
  `AddCircle.ae_finite_support_sub_mul_of_support_measure_ne_top`,
  `AddCircle.ae_real_finite_support_add_mul_of_support_measure_ne_top`,
  `AddCircle.ae_real_finite_support_sub_mul_of_support_measure_ne_top`,
  `AddCircle.ae_summable_add_mul_of_support_measure_ne_top`,
  `AddCircle.ae_summable_sub_mul_of_support_measure_ne_top`,
  `AddCircle.ae_real_summable_add_mul_of_support_measure_ne_top`,
  `AddCircle.ae_real_summable_sub_mul_of_support_measure_ne_top`,
  `AddCircle.ae_summable_norm_add_mul_of_support_measure_ne_top`,
  `AddCircle.ae_summable_norm_sub_mul_of_support_measure_ne_top`,
  `AddCircle.stronglyMeasurable_automorphize`, `AddCircle.aestronglyMeasurable_automorphize`,
  `AddCircle.aestronglyMeasurable_automorphize_of_support_measure_ne_top`,
  `AddCircle.ae_automorphize_add_of_support_measure_ne_top`,
  `AddCircle.ae_automorphize_finset_sum_of_support_measure_ne_top`,
  `AddCircle.ae_automorphize_mono_of_support_measure_ne_top`.
- Weil $L^1$ unfolding & unit-circle specialization: `AddCircle.ae_summable_norm_add_mul`,
  `AddCircle.ae_summable_norm_sub_mul`, `AddCircle.ae_real_summable_norm_add_mul`,
  `AddCircle.ae_real_summable_norm_sub_mul`, `AddCircle.ae_summable_add_mul`,
  `AddCircle.ae_summable_sub_mul`, `AddCircle.ae_real_summable_add_mul`,
  `AddCircle.ae_real_summable_sub_mul`, `AddCircle.enorm_lintegral_automorphize_le`,
  `AddCircle.integrable_automorphize`, `AddCircle.norm_automorphize_le`,
  `AddCircle.integral_norm_automorphize_eq_of_nonneg`, `AddCircle.integral_automorphize_eq`,
  `AddCircle.integral_haarAddCircle_automorphize_eq`, `AddCircle.setIntegral_automorphize_eq`,
  `AddCircle.integrableOn_Ioc_tsum_add_mul`, `AddCircle.intervalIntegrable_tsum_add_mul`,
  `AddCircle.integral_Ioc_tsum_add_mul`, `AddCircle.intervalIntegral_automorphize_eq`,
  `AddCircle.intervalIntegral_tsum_add_mul`, `AddCircle.integral_mul_automorphize_eq`,
  `AddCircle.ae_automorphize_add_of_integrable`,
  `AddCircle.ae_automorphize_finset_sum_of_integrable`,
  `AddCircle.ae_automorphize_mono_of_integrable`, `AddCircle.integral_automorphize_indicator_Ico`,
  `AddCircle.integral_automorphize_indicator_Ico_zero_one`,
  `UnitAddCircle.automorphize_coe_eq_tsum_add`, `UnitAddCircle.integral_automorphize_eq`,
  `UnitAddCircle.intervalIntegral_tsum_add`.
- Non-tautology & sharpness witnesses: `AddCircle.not_summable_add_mul_const_one`,
  `AddCircle.exists_integrable_strict_norm_automorphize_lt`,
  `AddCircle.exists_finite_support_not_integrable_automorphize`.

## References

* Mark Mordechai Etkind, Nir Lev, *Functions tiling simultaneously with two arithmetic
  progressions*, arXiv:2211.16058 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace QuotientAddGroup

section Algebra

variable {M : Type*} [TopologicalSpace M] [AddCommMonoid M]

/-- Automorphization of the zero function vanishes identically on `G ⧸ Γ`. -/
@[scoped simp]
theorem automorphize_zero {G : Type*} [AddGroup G] (Γ : AddSubgroup G) :
    (QuotientAddGroup.automorphize (Γ := Γ) (0 : G → M) : G ⧸ Γ → M) = 0 := by
  ext θ
  induction θ using QuotientAddGroup.induction_on with
  | H g => simp [QuotientAddGroup.automorphize_mk]

/-- Automorphizing a function precomposed with the pullback of an indicator on `G ⧸ Γ` equals
multiplying the automorphization by the indicator on `G ⧸ Γ`. -/
@[scoped simp]
theorem automorphize_indicator_preimage {G : Type*} [AddGroup G] {Γ : AddSubgroup G}
    (s : Set (G ⧸ Γ)) (f : G → M) (θ : G ⧸ Γ) :
    QuotientAddGroup.automorphize (Γ := Γ)
        ((((↑) : G → G ⧸ Γ) ⁻¹' s).indicator f) θ =
      s.indicator (QuotientAddGroup.automorphize (Γ := Γ) f) θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H g =>
    have hmem (γ : Γ.op) : ((γ +ᵥ g : G) : G ⧸ Γ) = (g : G ⧸ Γ) := by
      rw [AddSubgroup.vadd_def]
      exact QuotientAddGroup.mk_add_of_mem g γ.property
    by_cases hg : (g : G ⧸ Γ) ∈ s
    · rw [indicator_of_mem hg, QuotientAddGroup.automorphize_mk, QuotientAddGroup.automorphize_mk]
      refine tsum_congr fun γ ↦ ?_
      rw [indicator_of_mem]
      simpa [mem_preimage, hmem γ] using hg
    · rw [indicator_of_notMem hg, QuotientAddGroup.automorphize_mk]
      have h0 : ∀ γ : Γ.op, ((((↑) : G → G ⧸ Γ) ⁻¹' s).indicator f) (γ +ᵥ g) = 0 :=
        fun γ ↦ indicator_of_notMem (by simpa [mem_preimage, hmem γ] using hg) f
      simp_rw [h0, tsum_zero]

variable {G : Type*} [AddCommGroup G] {Γ : AddSubgroup G}

/-- Precomposing `f` with right translation by `a` shifts `QuotientAddGroup.automorphize f` by
the quotient class of `a` when `G` is commutative. -/
theorem automorphize_comp_add_right (f : G → M) (a : G) (θ : G ⧸ Γ) :
    QuotientAddGroup.automorphize (Γ := Γ) (fun x ↦ f (x + a)) θ =
      QuotientAddGroup.automorphize (Γ := Γ) f (θ + a) := by
  induction θ using QuotientAddGroup.induction_on with
  | H g =>
    have hmk : (g : G ⧸ Γ) + (a : G ⧸ Γ) = ((g + a : G) : G ⧸ Γ) := rfl
    rw [hmk, QuotientAddGroup.automorphize_mk, QuotientAddGroup.automorphize_mk]
    refine tsum_congr fun γ ↦ congrArg f ?_
    simp [AddSubgroup.vadd_def]
    abel

/-- Precomposing `f` with right subtraction by `a` shifts `QuotientAddGroup.automorphize f` by
`- (a : G ⧸ Γ)` when `G` is commutative. -/
theorem automorphize_comp_sub_right (f : G → M) (a : G) (θ : G ⧸ Γ) :
    QuotientAddGroup.automorphize (Γ := Γ) (fun x ↦ f (x - a)) θ =
      QuotientAddGroup.automorphize (Γ := Γ) f (θ - a) := by
  simpa [sub_eq_add_neg, QuotientAddGroup.mk_neg] using
    automorphize_comp_add_right (Γ := Γ) f (-a) θ

/-- Translating `f` by an element of `Γ` leaves `QuotientAddGroup.automorphize f` invariant. -/
theorem automorphize_comp_add_mem (f : G → M) {a : G} (ha : a ∈ Γ) (θ : G ⧸ Γ) :
    QuotientAddGroup.automorphize (Γ := Γ) (fun x ↦ f (x + a)) θ =
      QuotientAddGroup.automorphize (Γ := Γ) f θ := by
  rw [automorphize_comp_add_right, (QuotientAddGroup.eq_zero_iff a).mpr ha, add_zero]

/-- Subtracting an element of `Γ` inside `f` leaves `QuotientAddGroup.automorphize f`
invariant. -/
theorem automorphize_comp_sub_mem (f : G → M) {a : G} (ha : a ∈ Γ) (θ : G ⧸ Γ) :
    QuotientAddGroup.automorphize (Γ := Γ) (fun x ↦ f (x - a)) θ =
      QuotientAddGroup.automorphize (Γ := Γ) f θ := by
  rw [automorphize_comp_sub_right, (QuotientAddGroup.eq_zero_iff a).mpr ha, sub_zero]

end Algebra

section Multiplication

private lemma mk_vadd_eq {G : Type*} [AddGroup G] {Γ : AddSubgroup G} (g : G) (γ : Γ.op) :
    ((γ +ᵥ g : G) : G ⧸ Γ) = (g : G ⧸ Γ) := by
  rw [AddSubgroup.vadd_def]
  exact QuotientAddGroup.mk_add_of_mem g γ.property

/-- Factoring a quotient-valued function out on the left of `QuotientAddGroup.automorphize`
over a topological division semiring (such as `ℝ` or `ℂ`) without summability assumptions. -/
theorem automorphize_mul_comp_mk {G : Type*} [AddGroup G] {Γ : AddSubgroup G} {R : Type*}
    [DivisionSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R] [T2Space R]
    (φ : G ⧸ Γ → R) (f : G → R) (θ : G ⧸ Γ) :
    QuotientAddGroup.automorphize (Γ := Γ) (fun x ↦ φ (x : G ⧸ Γ) * f x) θ =
      φ θ * QuotientAddGroup.automorphize (Γ := Γ) f θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H g =>
    simp only [QuotientAddGroup.automorphize_mk, mk_vadd_eq]
    exact tsum_mul_left

/-- Factoring a quotient-valued function out on the right of `QuotientAddGroup.automorphize`
over a topological division semiring without summability assumptions. -/
theorem automorphize_comp_mk_mul {G : Type*} [AddGroup G] {Γ : AddSubgroup G} {R : Type*}
    [DivisionSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R] [T2Space R]
    (f : G → R) (φ : G ⧸ Γ → R) (θ : G ⧸ Γ) :
    QuotientAddGroup.automorphize (Γ := Γ) (fun x ↦ f x * φ (x : G ⧸ Γ)) θ =
      QuotientAddGroup.automorphize (Γ := Γ) f θ * φ θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H g =>
    simp only [QuotientAddGroup.automorphize_mk, mk_vadd_eq]
    exact tsum_mul_right

/-- Factoring an `ℝ≥0∞`-valued quotient function out of `QuotientAddGroup.automorphize`. -/
theorem automorphize_ennreal_mul_comp_mk {G : Type*} [AddGroup G] {Γ : AddSubgroup G}
    (φ : G ⧸ Γ → ℝ≥0∞) (f : G → ℝ≥0∞) (θ : G ⧸ Γ) :
    QuotientAddGroup.automorphize (Γ := Γ) (fun x ↦ φ (x : G ⧸ Γ) * f x) θ =
      φ θ * QuotientAddGroup.automorphize (Γ := Γ) f θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H g =>
    simp only [QuotientAddGroup.automorphize_mk, mk_vadd_eq]
    exact ENNReal.tsum_mul_left

end Multiplication

end QuotientAddGroup

namespace AddCircle

section Pointwise

variable {M : Type*} [TopologicalSpace M] [AddCommMonoid M]

/-- Translating `f` by an integer multiple `k * p` leaves its `AddCircle p`-periodization
unchanged. -/
theorem automorphize_comp_add_int_mul (p : ℝ) (f : ℝ → M) (k : ℤ) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) (fun x ↦ f (x + k * p)) =
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f := by
  ext θ
  exact QuotientAddGroup.automorphize_comp_add_mem f
    (by simp [← zsmul_eq_mul, AddSubgroup.zsmul_mem_zmultiples]) θ

/-- Subtracting an integer multiple `k * p` inside `f` leaves its `AddCircle p`-periodization
unchanged. -/
theorem automorphize_comp_sub_int_mul (p : ℝ) (f : ℝ → M) (k : ℤ) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) (fun x ↦ f (x - k * p)) =
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f := by
  ext θ
  exact QuotientAddGroup.automorphize_comp_sub_mem f
    (by simp [← zsmul_eq_mul, AddSubgroup.zsmul_mem_zmultiples]) θ

/-- The `ℤ`-indexed periodization series `x ↦ ∑' k : ℤ, f (x + k * p)` is `p`-periodic on `ℝ`. -/
theorem periodic_tsum_add_mul (p : ℝ) (f : ℝ → M) :
    Function.Periodic (fun x : ℝ ↦ ∑' k : ℤ, f (x + k * p)) p := by
  intro x
  dsimp only
  rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq]
  refine tsum_congr fun k ↦ congrArg f ?_
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_neg, Int.cast_one]
  ring

variable {p : ℝ} [hp : Fact (0 < p)]

/-- Evaluating `QuotientAddGroup.automorphize f` at `(x : AddCircle p)` as the `ℤ`-indexed sum
over integer-multiple forward translates `x + k * p`. -/
theorem automorphize_coe_eq_tsum_add_mul (f : ℝ → M) (x : ℝ) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f (x : AddCircle p) =
      ∑' k : ℤ, f (x + k * p) := by
  simpa [zsmul_eq_mul] using AddCircle.automorphize_coe f x

private lemma tsum_add_mul_eq_automorphize_comp (f : ℝ → M) :
    (fun x : ℝ ↦ ∑' k : ℤ, f (x + k * p)) =
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f ∘ ((↑) : ℝ → AddCircle p) :=
  funext fun x ↦ (automorphize_coe_eq_tsum_add_mul f x).symm

/-- Evaluating `QuotientAddGroup.automorphize f` at `(x : AddCircle p)` as the `ℤ`-indexed sum
over integer-multiple backward translates `x - k * p`. -/
theorem automorphize_coe_eq_tsum_sub_mul (f : ℝ → M) (x : ℝ) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f (x : AddCircle p) =
      ∑' k : ℤ, f (x - k * p) := by
  rw [automorphize_coe_eq_tsum_add_mul, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ congrArg f ?_
  simp [sub_eq_add_neg]

/-- Pointwise additivity of periodization at `(x : AddCircle p)` when both translate series are
summable. -/
theorem automorphize_add_of_summable [ContinuousAdd M] [T2Space M] {f g : ℝ → M} {x : ℝ}
    (hf : Summable fun k : ℤ ↦ f (x + k * p)) (hg : Summable fun k : ℤ ↦ g (x + k * p)) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) (f + g) (x : AddCircle p) =
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f (x : AddCircle p) +
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) g (x : AddCircle p) := by
  rw [automorphize_coe_eq_tsum_add_mul, automorphize_coe_eq_tsum_add_mul,
    automorphize_coe_eq_tsum_add_mul]
  exact hf.tsum_add hg

/-- Pointwise finite-sum linearity of periodization at `(x : AddCircle p)` under termwise
summability. -/
theorem automorphize_finset_sum_of_summable [ContinuousAdd M] [T2Space M] {ι : Type*}
    (s : Finset ι) {f : ι → ℝ → M} {x : ℝ}
    (hf : ∀ i ∈ s, Summable fun k : ℤ ↦ f i (x + k * p)) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) (∑ i ∈ s, f i)
        (x : AddCircle p) =
      ∑ i ∈ s, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) (f i)
        (x : AddCircle p) := by
  simp_rw [automorphize_coe_eq_tsum_add_mul, Finset.sum_apply]
  exact Summable.tsum_finsetSum hf

private lemma add_int_mul_notMem_Ico {a p x : ℝ} (hp : 0 < p)
    (hx : x ∈ Ico a (a + p)) {k : ℤ} (hk : k ≠ 0) : x + k * p ∉ Ico a (a + p) := by
  intro hmem
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    nlinarith [hx.2, hmem.1]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hpos
    nlinarith [hx.1, hmem.2]

private lemma add_int_mul_notMem_Ioc {a p x : ℝ} (hp : 0 < p)
    (hx : x ∈ Ioc a (a + p)) {k : ℤ} (hk : k ≠ 0) : x + k * p ∉ Ioc a (a + p) := by
  intro hmem
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    nlinarith [hx.2, hmem.1]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hpos
    nlinarith [hx.1, hmem.2]

/-- If `f` is supported in a half-open period interval `[a, a + p)`, then its periodization on
`[a, a + p)` agrees pointwise with `f`. -/
theorem automorphize_eq_of_support_subset_Ico {a : ℝ} {f : ℝ → M}
    (hsupp : Function.support f ⊆ Ico a (a + p)) {x : ℝ} (hx : x ∈ Ico a (a + p)) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f (x : AddCircle p) = f x := by
  rw [automorphize_coe_eq_tsum_add_mul]
  refine (tsum_eq_single (0 : ℤ) fun k hk ↦ ?_).trans (by simp)
  by_contra hne
  exact add_int_mul_notMem_Ico hp.out hx hk (hsupp hne)

/-- If `f` is supported in a half-open period interval `(a, a + p]`, then its periodization on
`(a, a + p]` agrees pointwise with `f`. -/
theorem automorphize_eq_of_support_subset_Ioc {a : ℝ} {f : ℝ → M}
    (hsupp : Function.support f ⊆ Ioc a (a + p)) {x : ℝ} (hx : x ∈ Ioc a (a + p)) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f (x : AddCircle p) = f x := by
  rw [automorphize_coe_eq_tsum_add_mul]
  refine (tsum_eq_single (0 : ℤ) fun k hk ↦ ?_).trans (by simp)
  by_contra hne
  exact add_int_mul_notMem_Ioc hp.out hx hk (hsupp hne)

end Pointwise

section RealOrder

variable {p : ℝ} [hp : Fact (0 < p)]

/-- Periodization of a pointwise nonnegative real function is nonnegative everywhere on
`AddCircle p`. -/
theorem automorphize_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (θ : AddCircle p) :
    0 ≤ QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    rw [automorphize_coe_eq_tsum_add_mul]
    exact tsum_nonneg fun k ↦ hf (x + k * p)

end RealOrder

section NullBridge

/-- An almost-everywhere property on `ℝ` holds simultaneously along all `p`-periodic translates
`x + k * p` for almost every `x : ℝ`. -/
theorem ae_all_int_add_mul (p : ℝ) {P : ℝ → Prop} (hP : ∀ᵐ x : ℝ, P x) :
    ∀ᵐ x : ℝ, ∀ k : ℤ, P (x + k * p) := by
  rw [ae_all_iff]
  intro k
  have hmp : MeasurePreserving (fun x : ℝ ↦ x + k * p) volume volume :=
    measurePreserving_add_right volume (k * p)
  exact hmp.quasiMeasurePreserving.ae hP

variable {p : ℝ} [hp : Fact (0 < p)]

/-- A predicate on `AddCircle p` holds almost everywhere with respect to circle volume if and only
if its pullback along `((↑) : ℝ → AddCircle p)` holds Lebesgue almost everywhere on `ℝ`. -/
theorem ae_coe_iff {P : AddCircle p → Prop} :
    (∀ᵐ x : ℝ, P (x : AddCircle p)) ↔ ∀ᵐ θ : AddCircle p, P θ := by
  simp only [ae_iff]
  exact AddCircle.volume_preimage_coe_eq_zero_iff (T := p) (s := {θ | ¬P θ})

/-- Pulling back a null-measurable subset of `AddCircle p` to `ℝ` yields a null-measurable
subset of `ℝ`. -/
theorem nullMeasurableSet_preimage_coe {s : Set (AddCircle p)} (hs : NullMeasurableSet s volume) :
    NullMeasurableSet (((↑) : ℝ → AddCircle p) ⁻¹' s) volume := by
  obtain ⟨t, ht_meas, hst⟩ := hs
  refine ⟨((↑) : ℝ → AddCircle p) ⁻¹' t, AddCircle.measurable_mk' ht_meas, ?_⟩
  rw [ae_eq_set]
  obtain ⟨hst1, hst2⟩ := ae_eq_set.mp hst
  rw [← preimage_sdiff, AddCircle.volume_preimage_coe_eq_zero_iff (T := p), hst1,
    ← preimage_sdiff, AddCircle.volume_preimage_coe_eq_zero_iff (T := p), hst2]
  exact ⟨rfl, rfl⟩

/-- An almost-everywhere property on `ℝ` holds simultaneously along every coset representative of
almost every point `θ : AddCircle p`. -/
theorem ae_all_fiber_add_mul {P : ℝ → Prop} (hP : ∀ᵐ x : ℝ, P x) :
    ∀ᵐ θ : AddCircle p, ∀ x : ℝ, (x : AddCircle p) = θ → ∀ k : ℤ, P (x + k * p) := by
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hP)
  let N : Set ℝ := ⋃ k : ℤ, (· + k * p) ⁻¹' N₀
  have hN_null : volume N = 0 :=
    measure_iUnion_null fun k ↦ by
      rw [(measurePreserving_add_right volume (k * p)).measure_preimage hN₀_meas.nullMeasurableSet,
        hN₀_null]
  let B : Set (AddCircle p) := ((↑) : ℝ → AddCircle p) '' N
  have hpreB : ((↑) : ℝ → AddCircle p) ⁻¹' B = N := by
    ext x
    simp only [B, mem_preimage, mem_image]
    refine ⟨fun ⟨y, hyN, hy_eq⟩ ↦ ?_, fun hxN ↦ ⟨x, hxN, rfl⟩⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hyN
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hy_eq)
    refine mem_iUnion.mpr ⟨k - m, ?_⟩
    have hyx : y + k * p = x + (k - m : ℤ) * p := by
      have hm' : (m : ℝ) * p = -y + x := by simpa [zsmul_eq_mul] using hm
      push_cast
      linarith
    simpa only [mem_preimage, hyx] using hk
  have hB_null : volume B = 0 := by
    rw [← AddCircle.volume_preimage_coe_eq_zero_iff (T := p), hpreB, hN_null]
  rw [ae_iff]
  refine measure_mono_null (fun θ hθ ↦ ?_) hB_null
  push Not at hθ
  rcases hθ with ⟨x, rfl, k, hx⟩
  exact ⟨x, mem_iUnion.mpr ⟨k, hN₀_sub hx⟩, rfl⟩

/-- Periodization preserves almost-everywhere equality on `ℝ`. -/
theorem automorphize_ae_eq_of_ae_eq {M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    {f g : ℝ → M} (hfg : f =ᵐ[volume] g) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f =ᵐ[volume]
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) g := by
  filter_upwards [ae_all_fiber_add_mul (p := p) hfg] with θ hθ
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [automorphize_coe_eq_tsum_add_mul, automorphize_coe_eq_tsum_add_mul]
  exact tsum_congr fun k ↦ hθ x rfl k

/-- Periodization preserves almost-everywhere nonnegativity for real-valued functions. -/
theorem ae_automorphize_nonneg {f : ℝ → ℝ} (hf : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f := by
  filter_upwards [ae_all_fiber_add_mul (p := p) hf] with θ hθ
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [Pi.zero_apply, automorphize_coe_eq_tsum_add_mul]
  exact tsum_nonneg fun k ↦ hθ x rfl k

end NullBridge

section NonnegativeUnfolding

variable {p : ℝ} [hp : Fact (0 < p)]

/-- Measurability of the `AddCircle p`-periodization of a measurable `ℝ≥0∞`-valued function. -/
theorem measurable_automorphize_ennreal {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f) :=
  QuotientAddGroup.measurable_from_quotient.mpr
    ((tsum_add_mul_eq_automorphize_comp (p := p) f).symm ▸
      Measurable.tsum fun k : ℤ ↦ hf.comp (measurable_add_const (k * p)))

/-- Almost-everywhere measurability of the `AddCircle p`-periodization of an a.e. measurable
`ℝ≥0∞`-valued function. -/
theorem aemeasurable_automorphize_ennreal {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    AEMeasurable (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f) volume :=
  ⟨QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) (hf.mk f),
    measurable_automorphize_ennreal hf.measurable_mk,
    automorphize_ae_eq_of_ae_eq hf.ae_eq_mk⟩

/-- **Tonelli unfolding identity** on `AddCircle p`: for any a.e. measurable `f : ℝ → ℝ≥0∞`,
the lower integral of `QuotientAddGroup.automorphize f` over `AddCircle p` equals `∫⁻ x, f x`. -/
theorem lintegral_automorphize_eq {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ θ : AddCircle p, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f θ =
      ∫⁻ x : ℝ, f x := by
  have hmk :
      ∫⁻ θ : AddCircle p,
          QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) (hf.mk f) θ =
        ∫⁻ x : ℝ, hf.mk f x := by
    have hmap := congrArg (fun μ : Measure (AddCircle p) ↦ μ Set.univ)
      (AddCircle.map_coe_withDensity (T := p) hf.measurable_mk)
    rw [Measure.map_apply AddCircle.measurable_mk' MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ, setLIntegral_univ] at hmap
    exact hmap.symm
  rw [lintegral_congr_ae (automorphize_ae_eq_of_ae_eq hf.ae_eq_mk), hmk,
    lintegral_congr_ae hf.ae_eq_mk.symm]

/-- **Interval Tonelli unfolding identity** on `Ioc a (a + p)`: for any a.e. measurable
`f : ℝ → ℝ≥0∞`, integrating `x ↦ ∑' k : ℤ, f (x + k * p)` over `Ioc a (a + p)` equals
`∫⁻ x : ℝ, f x`. -/
theorem lintegral_Ioc_tsum_add_mul {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) (a : ℝ) :
    (∫⁻ x in Ioc a (a + p), ∑' k : ℤ, f (x + k * p)) = ∫⁻ x : ℝ, f x := by
  rw [show (fun x : ℝ ↦ ∑' k : ℤ, f (x + k * p)) =
      fun x : ℝ ↦ QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f
        (x : AddCircle p) from tsum_add_mul_eq_automorphize_comp f,
    AddCircle.lintegral_preimage p a, lintegral_automorphize_eq hf]

/-- **Set Tonelli unfolding identity** on `AddCircle p` for any null-measurable subset
`s ⊆ AddCircle p`. -/
theorem setLIntegral_automorphize_eq {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume)
    {s : Set (AddCircle p)} (hs : NullMeasurableSet s volume) :
    ∫⁻ θ in s, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f θ =
      ∫⁻ x in ((↑) : ℝ → AddCircle p) ⁻¹' s, f x := by
  have hpre : NullMeasurableSet (((↑) : ℝ → AddCircle p) ⁻¹' s) volume :=
    nullMeasurableSet_preimage_coe hs
  rw [← lintegral_indicator₀ hs, ← lintegral_indicator₀ hpre]
  have hind :
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p)
          ((((↑) : ℝ → AddCircle p) ⁻¹' s).indicator f) =
        s.indicator (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f) := by
    ext θ
    exact QuotientAddGroup.automorphize_indicator_preimage s f θ
  rw [← hind]
  exact lintegral_automorphize_eq (p := p) (hf.indicator₀ hpre)

/-- **Normalized Tonelli unfolding identity** with respect to probability Haar measure
`AddCircle.haarAddCircle`. -/
theorem lintegral_haarAddCircle_automorphize_eq {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ θ : AddCircle p, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f θ
        ∂AddCircle.haarAddCircle =
      (ENNReal.ofReal p)⁻¹ * ∫⁻ x : ℝ, f x := by
  have hvol :
      (AddCircle.haarAddCircle : Measure (AddCircle p)) = (ENNReal.ofReal p)⁻¹ • volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := p), smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp.out).ne' ENNReal.ofReal_ne_top, one_smul]
  rw [hvol, lintegral_smul_measure, lintegral_automorphize_eq (p := p) hf, smul_eq_mul]

/-- The `ℝ≥0∞`-valued periodization of the indicator `1_Ω` at `(x : AddCircle p)` counts the
cardinal number of integer-multiple translates `x + k * p` lying in `Ω`. -/
theorem automorphize_indicator_one_coe_eq_encard (Ω : Set ℝ) (x : ℝ) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p)
        (Ω.indicator (fun _ ↦ (1 : ℝ≥0∞))) (x : AddCircle p) =
      {k : ℤ | x + k * p ∈ Ω}.encard := by
  rw [automorphize_coe_eq_tsum_add_mul]
  have htsum :
      (∑' k : ℤ, Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + k * p)) =
        ∑' _ : {k : ℤ | x + k * p ∈ Ω}, (1 : ℝ≥0∞) := by
    rw [tsum_subtype {k : ℤ | x + k * p ∈ Ω} (fun _ ↦ (1 : ℝ≥0∞))]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : x + k * p ∈ Ω <;> simp [hk]
  rw [htsum]
  exact ENNReal.tsum_set_one _

/-- The projected image `((↑) '' Ω : Set (AddCircle p))` consists precisely of points where the
periodized indicator `QuotientAddGroup.automorphize (1_Ω)` is at least `1`. -/
theorem coe_image_eq_setOf_one_le_automorphize (Ω : Set ℝ) :
    ((↑) : ℝ → AddCircle p) '' Ω =
      {θ : AddCircle p |
        1 ≤ QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p)
          (Ω.indicator (fun _ ↦ (1 : ℝ≥0∞))) θ} := by
  ext θ
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  simp only [mem_ofPred_eq, automorphize_indicator_one_coe_eq_encard]
  constructor
  · rintro ⟨y, hyΩ, hy_eq⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hy_eq)
    have hyx : y = x + (-k : ℤ) * p := by
      have hk' : (k : ℝ) * p = -y + x := by simpa [zsmul_eq_mul] using hk
      push_cast
      linarith
    have hne : {m : ℤ | x + m * p ∈ Ω}.Nonempty :=
      ⟨-k, by simpa only [mem_ofPred_eq, ← hyx] using hyΩ⟩
    have h1 : (1 : ℕ∞) ≤ {m : ℤ | x + m * p ∈ Ω}.encard :=
      Order.one_le_iff_ne_zero.mpr (Set.encard_ne_zero.mpr hne)
    exact (ENat.toENNReal_one ▸ ENat.toENNReal_mono h1)
  · intro h1
    have hne : {m : ℤ | x + m * p ∈ Ω}.Nonempty := by
      rw [← Set.encard_ne_zero]
      intro h0
      simp [h0] at h1
    rcases hne with ⟨k, hk⟩
    refine ⟨x + k * p, hk, ?_⟩
    rw [QuotientAddGroup.eq]
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩
    simp [zsmul_eq_mul]

/-- The quotient projection of any measurable set `Ω ⊆ ℝ` onto `AddCircle p` is measurable. -/
theorem measurableSet_coe_image {Ω : Set ℝ} (hΩ : MeasurableSet Ω) :
    MeasurableSet (((↑) : ℝ → AddCircle p) '' Ω) := by
  have hcover : (⋃ k : ℤ, Ω ∩ Ioc ((k : ℝ) * p) ((k : ℝ) * p + p)) = Ω := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨k, hx, -⟩
      exact hx
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp ((iUnion_Ioc_zsmul hp.out).symm ▸ mem_univ x)
      refine ⟨k, hx, ?_⟩
      simpa [zsmul_eq_mul, add_one_mul] using hk
  have himg :
      ((↑) : ℝ → AddCircle p) '' Ω =
        ⋃ k : ℤ, (fun θ : AddCircle p ↦ (AddCircle.equivIoc p ((k : ℝ) * p) θ).val) ⁻¹'
          (Ω ∩ Ioc ((k : ℝ) * p) ((k : ℝ) * p + p)) := by
    conv_lhs => rw [← hcover, image_iUnion]
    refine iUnion_congr fun k ↦ ?_
    ext θ
    simp only [mem_image, mem_preimage, mem_inter_iff]
    constructor
    · rintro ⟨x, ⟨hxΩ, hxI⟩, rfl⟩
      have heq : (AddCircle.equivIoc p ((k : ℝ) * p) (x : AddCircle p)).val = x :=
        AddCircle.equivIoc_coe_of_mem hxI
      exact ⟨by rwa [heq], by rwa [heq]⟩
    · rintro ⟨hΩe, hIe⟩
      refine ⟨(AddCircle.equivIoc p ((k : ℝ) * p) θ).val, ⟨hΩe, hIe⟩, ?_⟩
      exact AddCircle.coe_equivIoc (p := p) (a := (k : ℝ) * p)
  rw [himg]
  refine MeasurableSet.iUnion fun k ↦ (hΩ.inter measurableSet_Ioc).preimage ?_
  exact measurable_subtypeVal.comp (AddCircle.measurableEquivIoc p ((k : ℝ) * p)).measurable

/-- The circle volume of the projection `((↑) '' Ω : Set (AddCircle p))` never exceeds the
Lebesgue measure of `Ω`. -/
theorem measure_coe_image_le (Ω : Set ℝ) :
    volume (((↑) : ℝ → AddCircle p) '' Ω) ≤ volume Ω := by
  let Ω' := toMeasurable volume Ω
  have hsub : ((↑) : ℝ → AddCircle p) '' Ω ⊆ ((↑) : ℝ → AddCircle p) '' Ω' :=
    image_mono (subset_toMeasurable volume Ω)
  calc
    volume (((↑) : ℝ → AddCircle p) '' Ω)
      ≤ volume (((↑) : ℝ → AddCircle p) '' Ω') := measure_mono hsub
    _ ≤ ∫⁻ θ : AddCircle p,
          QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p)
            (Ω'.indicator (fun _ ↦ (1 : ℝ≥0∞))) θ := by
        have hm := measurable_automorphize_ennreal (p := p)
          ((measurable_const.indicator (measurableSet_toMeasurable volume Ω)) :
            Measurable (Ω'.indicator (fun _ ↦ (1 : ℝ≥0∞))))
        rw [coe_image_eq_setOf_one_le_automorphize Ω']
        simpa using mul_meas_ge_le_lintegral₀ hm.aemeasurable 1
    _ = ∫⁻ x : ℝ, Ω'.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
        lintegral_automorphize_eq
          (measurable_const.indicator (measurableSet_toMeasurable volume Ω)).aemeasurable
    _ = volume Ω' := by
        rw [lintegral_indicator (measurableSet_toMeasurable volume Ω), setLIntegral_one]
    _ = volume Ω := measure_toMeasurable Ω

/-- The quotient projection of any null-measurable set `Ω ⊆ ℝ` onto `AddCircle p` is
null-measurable. -/
theorem nullMeasurableSet_coe_image {Ω : Set ℝ} (hΩ : NullMeasurableSet Ω volume) :
    NullMeasurableSet (((↑) : ℝ → AddCircle p) '' Ω) volume := by
  obtain ⟨t, ht_meas, hΩt⟩ := hΩ
  obtain ⟨hΩt_null, htΩ_null⟩ := ae_eq_set.mp hΩt
  refine ⟨((↑) : ℝ → AddCircle p) '' t, measurableSet_coe_image ht_meas, ae_eq_set.mpr ⟨?_, ?_⟩⟩
  · refine measure_mono_null (fun θ hθ ↦ ?_)
      (le_antisymm ((measure_coe_image_le (Ω \ t)).trans hΩt_null.le) (zero_le (a := _)))
    rcases hθ with ⟨⟨x, hxΩ, rfl⟩, hxt⟩
    exact ⟨x, ⟨hxΩ, fun hxt' ↦ hxt ⟨x, hxt', rfl⟩⟩, rfl⟩
  · refine measure_mono_null (fun θ hθ ↦ ?_)
      (le_antisymm ((measure_coe_image_le (t \ Ω)).trans htΩ_null.le) (zero_le (a := _)))
    rcases hθ with ⟨⟨x, hxt, rfl⟩, hxΩ⟩
    exact ⟨x, ⟨hxt, fun hxΩ' ↦ hxΩ ⟨x, hxΩ', rfl⟩⟩, rfl⟩

/-- Equality characterization for `measure_coe_image_le`: for a null-measurable subset `Ω ⊆ ℝ`
of finite Lebesgue measure, `volume ((↑) '' Ω) = volume Ω` if and only if almost every point of
`(↑) '' Ω` has a single-element fiber in `Ω`. -/
theorem measure_coe_image_eq_iff {Ω : Set ℝ} (hΩ : NullMeasurableSet Ω volume)
    (hfin : volume Ω ≠ ⊤) :
    volume (((↑) : ℝ → AddCircle p) '' Ω) = volume Ω ↔
      ∀ᵐ θ ∂volume.restrict (((↑) : ℝ → AddCircle p) '' Ω),
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p)
          (Ω.indicator (fun _ ↦ (1 : ℝ≥0∞))) θ = 1 := by
  let s : Set (AddCircle p) := ((↑) : ℝ → AddCircle p) '' Ω
  let I : AddCircle p → ℝ≥0∞ :=
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p)
      (Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)))
  have hs_null : NullMeasurableSet s volume := nullMeasurableSet_coe_image hΩ
  have hI_ae : AEMeasurable I volume :=
    aemeasurable_automorphize_ennreal ((aemeasurable_const).indicator₀ hΩ)
  have hle : s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ≤ I := by
    intro θ
    by_cases hθ : θ ∈ s
    · rw [indicator_of_mem hθ]
      have hθ' := hθ
      rw [show s = ((↑) : ℝ → AddCircle p) '' Ω from rfl,
        coe_image_eq_setOf_one_le_automorphize (p := p) Ω] at hθ'
      exact hθ'
    · simp [hθ]
  have hzero_out : ∀ θ ∉ s, I θ = 0 := by
    intro θ hθ
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [show I (x : AddCircle p) = {k : ℤ | x + k * p ∈ Ω}.encard from
      automorphize_indicator_one_coe_eq_encard (p := p) Ω x]
    have hempty : {k : ℤ | x + k * p ∈ Ω} = ∅ := by
      ext k
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hk
      apply hθ
      refine ⟨x + k * p, hk, ?_⟩
      rw [QuotientAddGroup.eq]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, by simp⟩
    simp [hempty]
  have hint_s : ∫⁻ θ : AddCircle p, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) θ = volume s := by
    rw [lintegral_indicator₀ hs_null, setLIntegral_one]
  have hint_I : ∫⁻ θ : AddCircle p, I θ = volume Ω := by
    rw [lintegral_automorphize_eq ((aemeasurable_const).indicator₀ hΩ),
      lintegral_indicator₀ hΩ, setLIntegral_one]
  have hs_fin : volume s ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_coe_image_le Ω)
  have hae_iff :
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) =ᵐ[volume] I ↔
        ∀ᵐ θ ∂volume.restrict s, I θ = 1 := by
    rw [ae_restrict_iff'₀ hs_null]
    refine ⟨fun h ↦ h.mono fun θ hθ hθs ↦ ?_, fun h ↦ h.mono fun θ hθ ↦ ?_⟩
    · simpa [hθs] using hθ.symm
    · by_cases hθs : θ ∈ s
      · simp [hθs, hθ hθs]
      · simp [hθs, hzero_out θ hθs]
  rw [← hae_iff, ← hint_s, ← hint_I]
  exact ⟨fun heq ↦ ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall hle)
      (hint_s ▸ hs_fin) hI_ae heq.symm.le,
    fun heq ↦ lintegral_congr_ae heq⟩

end NonnegativeUnfolding

section FiniteSupport

variable {p : ℝ} [hp : Fact (0 < p)]

/-- If `Ω ⊆ ℝ` has finite Lebesgue measure, then for almost every `θ : AddCircle p` and every
representative `x` of `θ`, only finitely many forward translates `x + k * p` lie in `Ω`. -/
theorem ae_finite_mem_add_mul_of_measure_ne_top {Ω : Set ℝ} (hΩ : volume Ω ≠ ⊤) :
    ∀ᵐ θ : AddCircle p, ∀ x : ℝ, (x : AddCircle p) = θ → {k : ℤ | x + k * p ∈ Ω}.Finite := by
  let Ω' := toMeasurable volume Ω
  have hΩ'_meas : MeasurableSet Ω' := measurableSet_toMeasurable volume Ω
  let g : ℝ → ℝ≥0∞ := Ω'.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hg_meas : Measurable g := measurable_const.indicator hΩ'_meas
  have hlt : ∫⁻ θ : AddCircle p,
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) g θ < ⊤ := by
    rw [lintegral_automorphize_eq hg_meas.aemeasurable, lintegral_indicator hΩ'_meas,
      setLIntegral_one, measure_toMeasurable]
    exact lt_top_iff_ne_top.mpr hΩ
  filter_upwards [ae_lt_top (measurable_automorphize_ennreal hg_meas) hlt.ne] with θ hθ_lt x hx
  subst hx
  rw [automorphize_indicator_one_coe_eq_encard] at hθ_lt
  have hfin : {k : ℤ | x + k * p ∈ Ω'}.Finite := by
    by_contra hinf
    rw [Set.encard_eq_top (Set.not_finite.mp hinf), ENat.toENNReal_top] at hθ_lt
    exact lt_irrefl _ hθ_lt
  exact hfin.subset fun k hk ↦ subset_toMeasurable volume Ω hk

/-- If `Ω ⊆ ℝ` has finite Lebesgue measure, then for almost every `θ : AddCircle p` and every
representative `x` of `θ`, only finitely many backward translates `x - k * p` lie in `Ω`. -/
theorem ae_finite_mem_sub_mul_of_measure_ne_top {Ω : Set ℝ} (hΩ : volume Ω ≠ ⊤) :
    ∀ᵐ θ : AddCircle p, ∀ x : ℝ, (x : AddCircle p) = θ → {k : ℤ | x - k * p ∈ Ω}.Finite := by
  filter_upwards [ae_finite_mem_add_mul_of_measure_ne_top (p := p) hΩ] with θ hθ x hx
  have himg : {k : ℤ | x - k * p ∈ Ω} = Neg.neg ⁻¹' {k : ℤ | x + k * p ∈ Ω} := by
    ext k
    simp [sub_eq_add_neg]
  exact himg ▸ (hθ x hx).preimage neg_injective.injOn

/-- If `Ω ⊆ ℝ` has finite Lebesgue measure, then for almost every `x : ℝ`, only finitely many
forward translates `x + k * p` lie in `Ω`. -/
theorem ae_real_finite_mem_add_mul_of_measure_ne_top {Ω : Set ℝ} (hΩ : volume Ω ≠ ⊤) :
    ∀ᵐ x : ℝ, {k : ℤ | x + k * p ∈ Ω}.Finite := by
  filter_upwards [ae_coe_iff.mpr (ae_finite_mem_add_mul_of_measure_ne_top (p := p) hΩ)] with x hx
  exact hx x rfl

/-- If `Ω ⊆ ℝ` has finite Lebesgue measure, then for almost every `x : ℝ`, only finitely many
backward translates `x - k * p` lie in `Ω`. -/
theorem ae_real_finite_mem_sub_mul_of_measure_ne_top {Ω : Set ℝ} (hΩ : volume Ω ≠ ⊤) :
    ∀ᵐ x : ℝ, {k : ℤ | x - k * p ∈ Ω}.Finite := by
  filter_upwards [ae_coe_iff.mpr (ae_finite_mem_sub_mul_of_measure_ne_top (p := p) hΩ)] with x hx
  exact hx x rfl

/-- If `f : ℝ → M` is supported on a set of finite Lebesgue measure, then for almost every
`θ : AddCircle p` and every representative `x` of `θ`, only finitely many translates `f (x + k * p)`
are nonzero. -/
theorem ae_finite_support_add_mul_of_support_measure_ne_top {M : Type*} [Zero M] {f : ℝ → M}
    (hf : volume (Function.support f) ≠ ⊤) :
    ∀ᵐ θ : AddCircle p, ∀ x : ℝ, (x : AddCircle p) = θ → {k : ℤ | f (x + k * p) ≠ 0}.Finite :=
  (ae_finite_mem_add_mul_of_measure_ne_top (p := p) hf).mono fun _ hθ x hx ↦ by
    simpa only [Function.mem_support] using hθ x hx

/-- If `f : ℝ → M` is supported on a set of finite Lebesgue measure, then for almost every
`θ : AddCircle p` and every representative `x` of `θ`, only finitely many backward translates
`f (x - k * p)` are nonzero. -/
theorem ae_finite_support_sub_mul_of_support_measure_ne_top {M : Type*} [Zero M] {f : ℝ → M}
    (hf : volume (Function.support f) ≠ ⊤) :
    ∀ᵐ θ : AddCircle p, ∀ x : ℝ, (x : AddCircle p) = θ → {k : ℤ | f (x - k * p) ≠ 0}.Finite :=
  (ae_finite_mem_sub_mul_of_measure_ne_top (p := p) hf).mono fun _ hθ x hx ↦ by
    simpa only [Function.mem_support] using hθ x hx

/-- If `f : ℝ → M` is supported on a set of finite Lebesgue measure, then for almost every
`x : ℝ`, only finitely many forward translates `f (x + k * p)` are nonzero. -/
theorem ae_real_finite_support_add_mul_of_support_measure_ne_top {M : Type*} [Zero M] {f : ℝ → M}
    (hf : volume (Function.support f) ≠ ⊤) :
    ∀ᵐ x : ℝ, {k : ℤ | f (x + k * p) ≠ 0}.Finite :=
  (ae_real_finite_mem_add_mul_of_measure_ne_top (p := p) hf).mono fun _ h ↦ by
    simpa only [Function.mem_support] using h

/-- If `f : ℝ → M` is supported on a set of finite Lebesgue measure, then for almost every
`x : ℝ`, only finitely many backward translates `f (x - k * p)` are nonzero. -/
theorem ae_real_finite_support_sub_mul_of_support_measure_ne_top {M : Type*} [Zero M] {f : ℝ → M}
    (hf : volume (Function.support f) ≠ ⊤) :
    ∀ᵐ x : ℝ, {k : ℤ | f (x - k * p) ≠ 0}.Finite :=
  (ae_real_finite_mem_sub_mul_of_measure_ne_top (p := p) hf).mono fun _ h ↦ by
    simpa only [Function.mem_support] using h

/-- If `f : ℝ → M` is supported on a set of finite Lebesgue measure, then along almost every
`AddCircle p`-orbit, the forward translate series `k ↦ f (x + k * p)` is finitely supported and
hence unconditionally summable. -/
theorem ae_summable_add_mul_of_support_measure_ne_top {M : Type*} [TopologicalSpace M]
    [AddCommMonoid M] {f : ℝ → M} (hf : volume (Function.support f) ≠ ⊤) :
    ∀ᵐ θ : AddCircle p, ∀ x : ℝ, (x : AddCircle p) = θ → Summable fun k : ℤ ↦ f (x + k * p) := by
  filter_upwards [ae_finite_support_add_mul_of_support_measure_ne_top (p := p) hf] with θ hθ x hx
  exact summable_of_hasFiniteSupport (hθ x hx)

/-- If `f : ℝ → M` is supported on a set of finite Lebesgue measure, then along almost every
`AddCircle p`-orbit, the backward translate series `k ↦ f (x - k * p)` is summable. -/
theorem ae_summable_sub_mul_of_support_measure_ne_top {M : Type*} [TopologicalSpace M]
    [AddCommMonoid M] {f : ℝ → M} (hf : volume (Function.support f) ≠ ⊤) :
    ∀ᵐ θ : AddCircle p, ∀ x : ℝ, (x : AddCircle p) = θ → Summable fun k : ℤ ↦ f (x - k * p) := by
  filter_upwards [ae_finite_support_sub_mul_of_support_measure_ne_top (p := p) hf] with θ hθ x hx
  exact summable_of_hasFiniteSupport (hθ x hx)

/-- If `f : ℝ → M` is supported on a set of finite Lebesgue measure, then for almost every
`x : ℝ`, `k ↦ f (x + k * p)` is summable. -/
theorem ae_real_summable_add_mul_of_support_measure_ne_top {M : Type*} [TopologicalSpace M]
    [AddCommMonoid M] {f : ℝ → M} (hf : volume (Function.support f) ≠ ⊤) :
    ∀ᵐ x : ℝ, Summable fun k : ℤ ↦ f (x + k * p) := by
  filter_upwards [ae_coe_iff.mpr (ae_summable_add_mul_of_support_measure_ne_top (p := p) hf)]
    with x hx
  exact hx x rfl

/-- If `f : ℝ → M` is supported on a set of finite Lebesgue measure, then for almost every
`x : ℝ`, `k ↦ f (x - k * p)` is summable. -/
theorem ae_real_summable_sub_mul_of_support_measure_ne_top {M : Type*} [TopologicalSpace M]
    [AddCommMonoid M] {f : ℝ → M} (hf : volume (Function.support f) ≠ ⊤) :
    ∀ᵐ x : ℝ, Summable fun k : ℤ ↦ f (x - k * p) := by
  filter_upwards [ae_coe_iff.mpr (ae_summable_sub_mul_of_support_measure_ne_top (p := p) hf)]
    with x hx
  exact hx x rfl

/-- If `f : ℝ → E` is supported on a set of finite Lebesgue measure, then along almost every
`AddCircle p`-orbit, the norm series `k ↦ ‖f (x + k * p)‖` is finitely supported and hence
summable. -/
theorem ae_summable_norm_add_mul_of_support_measure_ne_top {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} (hf : volume (Function.support f) ≠ ⊤) :
    ∀ᵐ θ : AddCircle p, ∀ x : ℝ, (x : AddCircle p) = θ → Summable fun k : ℤ ↦ ‖f (x + k * p)‖ := by
  filter_upwards [ae_finite_support_add_mul_of_support_measure_ne_top (p := p) hf] with θ hθ x hx
  refine summable_of_hasFiniteSupport ((hθ x hx).subset fun k hk ↦ ?_)
  exact fun h0 ↦ (Function.mem_support.mp hk) (by simp [h0])

/-- If `f : ℝ → E` is supported on a set of finite Lebesgue measure, then along almost every
`AddCircle p`-orbit, the backward-translate norm series `k ↦ ‖f (x - k * p)‖` is finitely
supported and hence summable. -/
theorem ae_summable_norm_sub_mul_of_support_measure_ne_top {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} (hf : volume (Function.support f) ≠ ⊤) :
    ∀ᵐ θ : AddCircle p, ∀ x : ℝ, (x : AddCircle p) = θ → Summable fun k : ℤ ↦ ‖f (x - k * p)‖ := by
  filter_upwards [ae_finite_support_sub_mul_of_support_measure_ne_top (p := p) hf] with θ hθ x hx
  refine summable_of_hasFiniteSupport ((hθ x hx).subset fun k hk ↦ ?_)
  exact fun h0 ↦ (Function.mem_support.mp hk) (by simp [h0])

/-- Strong measurability of `QuotientAddGroup.automorphize f : AddCircle p → E` for any strongly
measurable function `f : ℝ → E` into a Banach space `E`. -/
theorem stronglyMeasurable_automorphize {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℝ → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f) := by
  borelize E
  rw [stronglyMeasurable_iff_measurable_separable]
  have hcomp := (tsum_add_mul_eq_automorphize_comp (p := p) f).symm
  have hsum : StronglyMeasurable fun x : ℝ ↦ ∑' k : ℤ, f (x + k * p) :=
    StronglyMeasurable.tsum fun k : ℤ ↦ hf.comp_measurable (measurable_add_const (k * p))
  rcases stronglyMeasurable_iff_measurable_separable.mp hsum with ⟨hmeas, hsep⟩
  refine ⟨QuotientAddGroup.measurable_from_quotient.mpr (hcomp ▸ hmeas), ?_⟩
  rwa [show range (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f) =
      range (fun x : ℝ ↦ ∑' k : ℤ, f (x + k * p)) by
    rw [← hcomp, range_comp, QuotientAddGroup.mk_surjective.range_eq, image_univ]]

/-- Automatic `AEStronglyMeasurable` descent of `QuotientAddGroup.automorphize f` onto
`AddCircle p` for any `AEStronglyMeasurable` function `f : ℝ → E` into a Banach space `E`. -/
theorem aestronglyMeasurable_automorphize {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℝ → E} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f)
      volume :=
  ⟨QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) (hf.mk f),
    stronglyMeasurable_automorphize hf.stronglyMeasurable_mk,
    automorphize_ae_eq_of_ae_eq hf.ae_eq_mk⟩

/-- Automatic `AEStronglyMeasurable` descent of `QuotientAddGroup.automorphize f` onto
`AddCircle p` for any `AEStronglyMeasurable` function `f : ℝ → E` supported on a set of finite
measure, without requiring completeness of `E`. -/
theorem aestronglyMeasurable_automorphize_of_support_measure_ne_top {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} (hf : AEStronglyMeasurable f volume)
    (hsupp : volume (Function.support f) ≠ ⊤) :
    AEStronglyMeasurable (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f)
      volume := by
  let f₀ : ℝ → E := (toMeasurable volume (Function.support f)).indicator (hf.mk f)
  have hf₀_meas : StronglyMeasurable f₀ :=
    hf.stronglyMeasurable_mk.indicator (measurableSet_toMeasurable volume (Function.support f))
  have hf_eq_f₀ : f =ᵐ[volume] f₀ := by
    filter_upwards [hf.ae_eq_mk] with x hx
    by_cases hxf : x ∈ Function.support f
    · exact hx.trans
        (indicator_of_mem (subset_toMeasurable volume (Function.support f) hxf) (hf.mk f)).symm
    · have h0 : f x = 0 := Function.notMem_support.mp hxf
      have hmk0 : hf.mk f x = 0 := hx.symm.trans h0
      simp only [f₀, Set.indicator, hmk0, ite_self, h0]
  let S : ℕ → AddCircle p → E := fun N θ ↦
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f₀ ((AddCircle.equivIoc p 0 θ : ℝ) + k * p)
  have hS_meas (N : ℕ) : StronglyMeasurable (S N) :=
    Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
      hf₀_meas.comp_measurable
        ((measurable_subtypeVal.comp (AddCircle.measurableEquivIoc p 0).measurable).add_const
          (k * p))
  have hfin_f₀ :
      ∀ᵐ θ : AddCircle p, ∀ x : ℝ, (x : AddCircle p) = θ → {k : ℤ | f₀ (x + k * p) ≠ 0}.Finite := by
    refine ae_finite_support_add_mul_of_support_measure_ne_top ?_
    refine ne_top_of_le_ne_top (by rwa [measure_toMeasurable]) (measure_mono fun x hx ↦ ?_)
    by_contra hx_not
    exact hx (indicator_of_notMem hx_not _)
  have hlim :
      ∀ᵐ θ : AddCircle p, Tendsto (fun N : ℕ ↦ S N θ) atTop
        (𝓝 (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f₀ θ)) := by
    filter_upwards [hfin_f₀] with θ hθ
    let x : ℝ := (AddCircle.equivIoc p 0 θ : ℝ)
    have hx_coe : (x : AddCircle p) = θ := AddCircle.coe_equivIoc
    have hfin := hθ x hx_coe
    obtain ⟨M, hM⟩ := hfin.bddAbove
    obtain ⟨m, hm⟩ := hfin.bddBelow
    let K : ℕ := max M.natAbs m.natAbs
    have hev : ∀ᶠ N : ℕ in atTop,
        S N θ = QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f₀ θ := by
      rw [eventually_atTop]
      refine ⟨K, fun N hN ↦ ?_⟩
      change ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f₀ (x + k * p) = _
      rw [← hx_coe, automorphize_coe_eq_tsum_add_mul]
      symm
      refine tsum_eq_sum fun k hk ↦ ?_
      by_contra hne
      have hk_mem : k ∈ {j : ℤ | f₀ (x + j * p) ≠ 0} := hne
      have h1 : k ≤ M := hM hk_mem
      have h2 : m ≤ k := hm hk_mem
      have hM_le : M ≤ (N : ℤ) := by
        have hM1 : M ≤ (M.natAbs : ℤ) := Int.le_natAbs
        omega
      have hm_ge : -(N : ℤ) ≤ m := by
        have hm1 : -(m.natAbs : ℤ) ≤ m := by omega
        omega
      exact hk (Finset.mem_Icc.mpr ⟨le_trans hm_ge h2, le_trans h1 hM_le⟩)
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact (aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ (hS_meas N).aestronglyMeasurable)
    hlim).congr (automorphize_ae_eq_of_ae_eq hf_eq_f₀.symm)

/-- Almost-everywhere additivity of periodization for two functions supported on sets of finite
measure. -/
theorem ae_automorphize_add_of_support_measure_ne_top {M : Type*} [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] [T2Space M] {f g : ℝ → M}
    (hf : volume (Function.support f) ≠ ⊤) (hg : volume (Function.support g) ≠ ⊤) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) (f + g) =ᵐ[volume]
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f +
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) g := by
  filter_upwards [ae_summable_add_mul_of_support_measure_ne_top (p := p) hf,
    ae_summable_add_mul_of_support_measure_ne_top (p := p) hg] with θ hθf hθg
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact automorphize_add_of_summable (hθf x rfl) (hθg x rfl)

/-- Almost-everywhere finite-sum linearity of periodization for functions supported on sets of
finite measure. -/
theorem ae_automorphize_finset_sum_of_support_measure_ne_top {M : Type*} [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] [T2Space M] {ι : Type*} (s : Finset ι) {f : ι → ℝ → M}
    (hf : ∀ i ∈ s, volume (Function.support (f i)) ≠ ⊤) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) (∑ i ∈ s, f i) =ᵐ[volume]
      ∑ i ∈ s, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) (f i) := by
  have hall :
      ∀ᵐ θ : AddCircle p, ∀ i ∈ s, ∀ x : ℝ, (x : AddCircle p) = θ →
        Summable fun k : ℤ ↦ f i (x + k * p) := by
    rw [eventually_all_finset]
    exact fun i hi ↦ ae_summable_add_mul_of_support_measure_ne_top (p := p) (hf i hi)
  filter_upwards [hall] with θ hθ
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [Finset.sum_apply]
  exact automorphize_finset_sum_of_summable s fun i hi ↦ hθ i hi x rfl

/-- Almost-everywhere monotonicity of real periodization for functions supported on sets of finite
measure. -/
theorem ae_automorphize_mono_of_support_measure_ne_top {f g : ℝ → ℝ}
    (hf : volume (Function.support f) ≠ ⊤) (hg : volume (Function.support g) ≠ ⊤)
    (hle : f ≤ᵐ[volume] g) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f ≤ᵐ[volume]
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) g := by
  filter_upwards [ae_all_fiber_add_mul (p := p) hle,
    ae_summable_add_mul_of_support_measure_ne_top (p := p) hf,
    ae_summable_add_mul_of_support_measure_ne_top (p := p) hg] with θ hθ hθf hθg
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [automorphize_coe_eq_tsum_add_mul, automorphize_coe_eq_tsum_add_mul]
  exact (hθf x rfl).tsum_le_tsum (fun k ↦ hθ x rfl k) (hθg x rfl)

end FiniteSupport

section WeilUnfolding

variable {p : ℝ} [hp : Fact (0 < p)]

/-- **Almost-everywhere absolute summability along cosets** on `AddCircle p`: for `f ∈ L¹(ℝ; E)`,
the norm series `∑_{k ∈ ℤ} ‖f (x + k * p)‖` converges for every representative `x` of almost
every point `θ : AddCircle p`. -/
theorem ae_summable_norm_add_mul {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Integrable f volume) :
    ∀ᵐ θ : AddCircle p, ∀ x : ℝ, (x : AddCircle p) = θ → Summable fun k : ℤ ↦ ‖f (x + k * p)‖ := by
  let f₀ : ℝ → E := hf.aestronglyMeasurable.mk f
  let fn : ℝ → ℝ≥0∞ := fun x ↦ ‖f₀ x‖ₑ
  have hfn_meas : Measurable fn := hf.aestronglyMeasurable.stronglyMeasurable_mk.eNorm
  have hae_mk : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hlt :
      ∫⁻ θ : AddCircle p,
          QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) fn θ < ⊤ := by
    rw [lintegral_automorphize_eq hfn_meas.aemeasurable,
      lintegral_congr_ae (hae_mk.symm.mono fun x hx ↦ congrArg (‖·‖ₑ) hx)]
    exact hf.hasFiniteIntegral
  filter_upwards [ae_lt_top (measurable_automorphize_ennreal hfn_meas) hlt.ne,
    ae_all_fiber_add_mul (p := p) hae_mk] with θ hθ_fin hθ_eq x rfl
  rw [automorphize_coe_eq_tsum_add_mul] at hθ_fin
  have hsum_nn : Summable fun k : ℤ ↦ ‖f₀ (x + k * p)‖₊ :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [fn, eNorm_eq_nnNorm] using hθ_fin.ne)
  exact (NNReal.summable_coe.mpr hsum_nn).congr fun k ↦ by
    change (‖f₀ (x + k * p)‖ : ℝ) = ‖f (x + k * p)‖
    rw [hθ_eq x rfl k]

/-- **Almost-everywhere backward-translate absolute summability** on `AddCircle p` for
`f ∈ L¹(ℝ; E)`. -/
theorem ae_summable_norm_sub_mul {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Integrable f volume) :
    ∀ᵐ θ : AddCircle p, ∀ x : ℝ, (x : AddCircle p) = θ → Summable fun k : ℤ ↦ ‖f (x - k * p)‖ := by
  filter_upwards [ae_summable_norm_add_mul (p := p) hf] with θ hθ x hx
  have hsum := (Equiv.neg ℤ).summable_iff.mpr (hθ x hx)
  refine hsum.congr fun k ↦ ?_
  simp [sub_eq_add_neg]

/-- **Almost-everywhere absolute summability on `ℝ`** for `f ∈ L¹(ℝ; E)` (forward translates). -/
theorem ae_real_summable_norm_add_mul {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Integrable f volume) :
    ∀ᵐ x : ℝ, Summable fun k : ℤ ↦ ‖f (x + k * p)‖ :=
  (ae_coe_iff.mpr (ae_summable_norm_add_mul (p := p) hf)).mono fun x hx ↦ hx x rfl

/-- **Almost-everywhere absolute summability on `ℝ`** for `f ∈ L¹(ℝ; E)` (backward translates). -/
theorem ae_real_summable_norm_sub_mul {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Integrable f volume) :
    ∀ᵐ x : ℝ, Summable fun k : ℤ ↦ ‖f (x - k * p)‖ :=
  (ae_coe_iff.mpr (ae_summable_norm_sub_mul (p := p) hf)).mono fun x hx ↦ hx x rfl

/-- **Almost-everywhere unconditional summability along cosets** on `AddCircle p` in a Banach
space `E` for `f ∈ L¹(ℝ; E)` (forward translates). -/
theorem ae_summable_add_mul {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℝ → E}
    (hf : Integrable f volume) :
    ∀ᵐ θ : AddCircle p, ∀ x : ℝ, (x : AddCircle p) = θ → Summable fun k : ℤ ↦ f (x + k * p) :=
  (ae_summable_norm_add_mul (p := p) hf).mono fun _ hθ x hx ↦ (hθ x hx).of_norm

/-- **Almost-everywhere unconditional summability along cosets** on `AddCircle p` in a Banach
space `E` for `f ∈ L¹(ℝ; E)` (backward translates). -/
theorem ae_summable_sub_mul {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℝ → E}
    (hf : Integrable f volume) :
    ∀ᵐ θ : AddCircle p, ∀ x : ℝ, (x : AddCircle p) = θ → Summable fun k : ℤ ↦ f (x - k * p) :=
  (ae_summable_norm_sub_mul (p := p) hf).mono fun _ hθ x hx ↦ (hθ x hx).of_norm

/-- **Almost-everywhere unconditional summability on `ℝ`** in a Banach space `E` for
`f ∈ L¹(ℝ; E)` (forward translates). -/
theorem ae_real_summable_add_mul {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℝ → E}
    (hf : Integrable f volume) :
    ∀ᵐ x : ℝ, Summable fun k : ℤ ↦ f (x + k * p) :=
  (ae_coe_iff.mpr (ae_summable_add_mul (p := p) hf)).mono fun x hx ↦ hx x rfl

/-- **Almost-everywhere unconditional summability on `ℝ`** in a Banach space `E` for
`f ∈ L¹(ℝ; E)` (backward translates). -/
theorem ae_real_summable_sub_mul {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℝ → E}
    (hf : Integrable f volume) :
    ∀ᵐ x : ℝ, Summable fun k : ℤ ↦ f (x - k * p) :=
  (ae_coe_iff.mpr (ae_summable_sub_mul (p := p) hf)).mono fun x hx ↦ hx x rfl

/-- Extended `L¹` norm contraction of `QuotientAddGroup.automorphize f` on `AddCircle p` for
`f ∈ L¹(ℝ; E)`. -/
theorem enorm_lintegral_automorphize_le {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Integrable f volume) :
    ∫⁻ θ : AddCircle p, ‖QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f θ‖ₑ ≤
      ∫⁻ x : ℝ, ‖f x‖ₑ := by
  let f₀ : ℝ → E := hf.aestronglyMeasurable.mk f
  let fn : ℝ → ℝ≥0∞ := fun x ↦ ‖f₀ x‖ₑ
  have hae_mk : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hle_ae :
      ∀ᵐ θ : AddCircle p,
        ‖QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f θ‖ₑ ≤
          QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) fn θ := by
    filter_upwards [ae_all_fiber_add_mul (p := p) hae_mk] with θ hθ
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [automorphize_coe_eq_tsum_add_mul, automorphize_coe_eq_tsum_add_mul]
    exact eNorm_tsum_le_tsum_eNorm.trans_eq
      (tsum_congr fun k ↦ congrArg (‖·‖ₑ) (hθ x rfl k))
  exact (lintegral_mono_ae hle_ae).trans_eq
    ((lintegral_automorphize_eq
        hf.aestronglyMeasurable.stronglyMeasurable_mk.eNorm.aemeasurable).trans
      (lintegral_congr_ae (hae_mk.symm.mono fun x hx ↦ congrArg (‖·‖ₑ) hx)))

/-- Integrability of `QuotientAddGroup.automorphize f` on `AddCircle p` for `f ∈ L¹(ℝ; E)`. -/
theorem integrable_automorphize {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℝ → E}
    (hf : Integrable f volume) :
    Integrable (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f) volume :=
  ⟨aestronglyMeasurable_automorphize hf.aestronglyMeasurable,
    (enorm_lintegral_automorphize_le hf).trans_lt hf.hasFiniteIntegral⟩

/-- Real-valued `L¹` norm contraction `∫ θ : AddCircle p, ‖automorphize f θ‖ ≤ ∫ x : ℝ, ‖f x‖`
for `f ∈ L¹(ℝ; E)`. -/
theorem norm_automorphize_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℝ → E}
    (hf : Integrable f volume) :
    ∫ θ : AddCircle p, ‖QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f θ‖ ≤
      ∫ x : ℝ, ‖f x‖ := by
  rw [integral_norm_eq_lintegral_eNorm (integrable_automorphize hf).aestronglyMeasurable,
    integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
  exact ENNReal.toReal_mono hf.hasFiniteIntegral.ne (enorm_lintegral_automorphize_le hf)

/-- **Weil $L^1$ unfolding identity** on `AddCircle p`: for any `f ∈ L¹(ℝ; E)`,
`∫ θ : AddCircle p, QuotientAddGroup.automorphize f θ = ∫ x : ℝ, f x`, without requiring an
external measurability hypothesis on `automorphize f`. -/
theorem integral_automorphize_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : Integrable f volume) :
    ∫ θ : AddCircle p, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f θ =
      ∫ x : ℝ, f x := by
  by_cases hE : CompleteSpace E
  · have hmap :
        Measure.map ((↑) : ℝ → AddCircle p) (volume.restrict (Ioc 0 (0 + p))) =
          (volume : Measure (AddCircle p)) :=
      (AddCircle.measurePreserving_mk p 0).map_eq
    have hfd : IsAddFundamentalDomain (AddSubgroup.op <| AddSubgroup.zmultiples p)
        (Ioc 0 (0 + p)) volume :=
      isAddFundamentalDomain_Ioc' hp.out 0
    have h := QuotientAddGroup.integral_eq_integral_automorphize hfd hf
      (hmap.symm ▸ aestronglyMeasurable_automorphize hf.aestronglyMeasurable)
    rw [hmap] at h
    exact h.symm
  · simp [integral_of_not_completeSpace hE]

/-- Equality holds in the `L¹` periodization norm contraction when `f : ℝ → ℝ` is almost
everywhere nonnegative. -/
theorem integral_norm_automorphize_eq_of_nonneg {f : ℝ → ℝ} (hf : Integrable f volume)
    (hnn : 0 ≤ᵐ[volume] f) :
    ∫ θ : AddCircle p, ‖QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f θ‖ =
      ∫ x : ℝ, ‖f x‖ := by
  have h1 : (fun θ : AddCircle p ↦
      ‖QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f θ‖) =ᵐ[volume]
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f :=
    (ae_automorphize_nonneg (p := p) hnn).mono fun _ hθ ↦ Real.norm_of_nonneg hθ
  have h2 : (fun x : ℝ ↦ ‖f x‖) =ᵐ[volume] f := hnn.mono fun _ hx ↦ Real.norm_of_nonneg hx
  rw [integral_congr_ae h1, integral_automorphize_eq hf, integral_congr_ae h2]

/-- **Normalized Weil unfolding identity** on `AddCircle p` with respect to
`AddCircle.haarAddCircle`. -/
theorem integral_haarAddCircle_automorphize_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Integrable f volume) :
    ∫ θ : AddCircle p, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f θ
        ∂AddCircle.haarAddCircle =
      p⁻¹ • ∫ x : ℝ, f x := by
  rw [AddCircle.integral_haarAddCircle, integral_automorphize_eq hf]

/-- **Set Bochner unfolding identity** on `AddCircle p` for any null-measurable subset
`s ⊆ AddCircle p` and `f ∈ L¹(ℝ; E)`. -/
theorem setIntegral_automorphize_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f volume) {s : Set (AddCircle p)}
    (hs : NullMeasurableSet s volume) :
    ∫ θ in s, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f θ =
      ∫ x in ((↑) : ℝ → AddCircle p) ⁻¹' s, f x := by
  have hpre : NullMeasurableSet (((↑) : ℝ → AddCircle p) ⁻¹' s) volume :=
    nullMeasurableSet_preimage_coe hs
  rw [← integral_indicator₀ hs, ← integral_indicator₀ hpre]
  have hind :
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p)
          ((((↑) : ℝ → AddCircle p) ⁻¹' s).indicator f) =
        s.indicator (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f) := by
    ext θ
    exact QuotientAddGroup.automorphize_indicator_preimage s f θ
  rw [← hind]
  exact integral_automorphize_eq (hf.indicator₀ hpre)

/-- For `f ∈ L¹(ℝ; E)` into a Banach space `E`, its `p`-periodization `x ↦ ∑' k : ℤ, f (x + k * p)`
is integrable on every period interval `Ioc a (a + p)`. -/
theorem integrableOn_Ioc_tsum_add_mul {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℝ → E} (hf : Integrable f volume) (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ ∑' k : ℤ, f (x + k * p)) (Ioc a (a + p)) volume := by
  rw [tsum_add_mul_eq_automorphize_comp f]
  exact (AddCircle.measurePreserving_mk p a).integrable_comp_of_integrable
    (integrable_automorphize (p := p) hf)

/-- For `f ∈ L¹(ℝ; E)` into a Banach space `E`, its `p`-periodization `x ↦ ∑' k : ℤ, f (x + k * p)`
is interval-integrable on every compact interval `[a, b]`. -/
theorem intervalIntegrable_tsum_add_mul {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℝ → E} (hf : Integrable f volume) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ ∑' k : ℤ, f (x + k * p)) volume a b := by
  have h0 : IntervalIntegrable (fun x : ℝ ↦ ∑' k : ℤ, f (x + k * p)) volume 0 (0 + p) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hp.out])).mpr
      (integrableOn_Ioc_tsum_add_mul hf 0)
  exact (periodic_tsum_add_mul p f).intervalIntegrable hp.out.ne' h0 a b

/-- **Set-interval Weil unfolding identity**: for `f ∈ L¹(ℝ; E)`, integrating the periodization
series `x ↦ ∑' k : ℤ, f (x + k * p)` over `Ioc a (a + p)` equals `∫ x : ℝ, f x`. -/
theorem integral_Ioc_tsum_add_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f volume) (a : ℝ) :
    (∫ x in Ioc a (a + p), ∑' k : ℤ, f (x + k * p)) = ∫ x : ℝ, f x := by
  rw [show (fun x : ℝ ↦ ∑' k : ℤ, f (x + k * p)) =
      fun x : ℝ ↦ QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f
        (x : AddCircle p) from tsum_add_mul_eq_automorphize_comp f,
    AddCircle.integral_preimage p a, integral_automorphize_eq hf]

/-- **Interval-integral Weil unfolding identity** for `QuotientAddGroup.automorphize f`: for any
`f ∈ L¹(ℝ; E)` and basepoint `a : ℝ`, `∫ x in a..a + p, automorphize f x = ∫ x : ℝ, f x`. -/
theorem intervalIntegral_automorphize_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f volume) (a : ℝ) :
    ∫ x in a..a + p,
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f (x : AddCircle p) =
      ∫ x : ℝ, f x := by
  rw [AddCircle.intervalIntegral_preimage p a, integral_automorphize_eq hf]

/-- **Interval-integral Weil unfolding identity** for the periodization series: for any
`f ∈ L¹(ℝ; E)` and basepoint `a : ℝ`, `∫ x in a..a + p, ∑' k : ℤ, f (x + k * p) = ∫ x : ℝ, f x`. -/
theorem intervalIntegral_tsum_add_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f volume) (a : ℝ) :
    ∫ x in a..a + p, ∑' k : ℤ, f (x + k * p) = ∫ x : ℝ, f x := by
  rw [intervalIntegral.integral_of_le (by linarith [hp.out]), integral_Ioc_tsum_add_mul hf a]

/-- **Weighted Weil unfolding identity** on `AddCircle p` pairing an `L¹(ℝ; K)` function with an
`L^∞(AddCircle p; K)` function, without an external measurability hypothesis on
`automorphize f`. -/
theorem integral_mul_automorphize_eq {K : Type*} [NormedField K] [NormedSpace ℝ K] [CompleteSpace K]
    {f : ℝ → K} (hf : Integrable f volume) {g : AddCircle p → K}
    (hg : AEStronglyMeasurable g volume) (hg_ess : essSup (‖g ·‖ₑ) volume ≠ ∞) :
    ∫ x : ℝ, g (x : AddCircle p) * f x =
      ∫ θ : AddCircle p,
        g θ * QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f θ := by
  have hmap :
      Measure.map ((↑) : ℝ → AddCircle p) (volume.restrict (Ioc 0 (0 + p))) =
        (volume : Measure (AddCircle p)) :=
    (AddCircle.measurePreserving_mk p 0).map_eq
  have hfd : IsAddFundamentalDomain (AddSubgroup.op <| AddSubgroup.zmultiples p)
      (Ioc 0 (0 + p)) volume :=
    isAddFundamentalDomain_Ioc' hp.out 0
  have h := QuotientAddGroup.integral_mul_eq_integral_automorphize_mul hfd hf
    (hmap.symm ▸ hg) (hmap.symm ▸ hg_ess)
    (hmap.symm ▸ aestronglyMeasurable_automorphize hf.aestronglyMeasurable)
  rw [hmap] at h
  exact h

/-- Almost-everywhere additivity of periodization on `AddCircle p` for `L¹` functions. -/
theorem ae_automorphize_add_of_integrable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f g : ℝ → E} (hf : Integrable f volume) (hg : Integrable g volume) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) (f + g) =ᵐ[volume]
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f +
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) g := by
  filter_upwards [ae_summable_add_mul (p := p) hf, ae_summable_add_mul (p := p) hg] with θ hθf hθg
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact automorphize_add_of_summable (hθf x rfl) (hθg x rfl)

/-- Almost-everywhere finite-sum linearity of periodization on `AddCircle p` for `L¹` functions. -/
theorem ae_automorphize_finset_sum_of_integrable {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {ι : Type*} (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) (∑ i ∈ s, f i) =ᵐ[volume]
      ∑ i ∈ s, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) (f i) := by
  have hall :
      ∀ᵐ θ : AddCircle p, ∀ i ∈ s, ∀ x : ℝ, (x : AddCircle p) = θ →
        Summable fun k : ℤ ↦ f i (x + k * p) := by
    rw [eventually_all_finset]
    exact fun i hi ↦ ae_summable_add_mul (p := p) (hf i hi)
  filter_upwards [hall] with θ hθ
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [Finset.sum_apply]
  exact automorphize_finset_sum_of_summable s fun i hi ↦ hθ i hi x rfl

/-- Almost-everywhere monotonicity of real periodization for `L¹` functions. -/
theorem ae_automorphize_mono_of_integrable {f g : ℝ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) (hle : f ≤ᵐ[volume] g) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f ≤ᵐ[volume]
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) g := by
  filter_upwards [ae_all_fiber_add_mul (p := p) hle,
    ae_summable_add_mul (p := p) hf, ae_summable_add_mul (p := p) hg] with θ hθ hθf hθg
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [automorphize_coe_eq_tsum_add_mul, automorphize_coe_eq_tsum_add_mul]
  exact (hθf x rfl).tsum_le_tsum (fun k ↦ hθ x rfl k) (hθg x rfl)

/-- Integral over `AddCircle p` of the periodized constant indicator on `[a, b)` for `a ≤ b`. -/
theorem integral_automorphize_indicator_Ico {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) (c : E) :
    ∫ θ : AddCircle p,
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p)
          ((Ico a b).indicator (fun _ ↦ c)) θ =
      (b - a) • c := by
  have hint : Integrable ((Ico a b).indicator (fun _ : ℝ ↦ c)) volume :=
    (integrableOn_const (by simp : volume (Ico a b) ≠ ∞)).integrable_indicator
      measurableSet_Ico
  rw [integral_automorphize_eq hint, integral_indicator measurableSet_Ico,
    setIntegral_const, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Integral over `AddCircle p` of the periodized indicator `1_{[0, β)}` equals `β` for `0 ≤ β`. -/
theorem integral_automorphize_indicator_Ico_zero_one {β : ℝ} (hβ : 0 ≤ β) :
    ∫ θ : AddCircle p,
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p)
          ((Ico 0 β).indicator (fun _ ↦ (1 : ℝ))) θ =
      β := by
  simpa using integral_automorphize_indicator_Ico (p := p) hβ (1 : ℝ)

end WeilUnfolding

section Witnesses

/-- Non-tautology witness showing that `Integrable` and finite-measure support hypotheses cannot
be omitted from almost-everywhere translate summability: the constant function `1` fails
summability at every point. -/
theorem not_summable_add_mul_const_one (p x : ℝ) :
    ¬ Summable (fun k : ℤ ↦ (fun _ : ℝ ↦ (1 : ℝ)) (x + k * p)) :=
  fun h ↦ zero_ne_one (tendsto_nhds_unique h.tendsto_cofinite_zero
    (tendsto_const_nhds : Tendsto (fun _ : ℤ ↦ (1 : ℝ)) cofinite (𝓝 1)))

variable {p : ℝ} [hp : Fact (0 < p)]

/-- Active `L¹` periodization witness on `AddCircle p`: a sign-changing integrable step function
whose periodization cancels identically, demonstrating strict `L¹` norm contraction
`∫ θ, ‖automorphize f θ‖ = 0 < 2 * p = ∫ x, ‖f x‖`. -/
theorem exists_integrable_strict_norm_automorphize_lt :
    ∃ f : ℝ → ℝ, Integrable f volume ∧
      ∫ θ : AddCircle p,
          ‖QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f θ‖ <
        ∫ x : ℝ, ‖f x‖ := by
  let f₁ : ℝ → ℝ := (Ico 0 p).indicator (fun _ ↦ 1)
  let f₂ : ℝ → ℝ := (Ico p (2 * p)).indicator (fun _ ↦ 1)
  let f : ℝ → ℝ := f₁ - f₂
  have hf₁ : Integrable f₁ volume :=
    (integrableOn_const (by simp : volume (Ico 0 p) ≠ ∞)).integrable_indicator measurableSet_Ico
  have hf₂ : Integrable f₂ volume :=
    (integrableOn_const (by simp : volume (Ico p (2 * p)) ≠ ∞)).integrable_indicator
      measurableSet_Ico
  have hf : Integrable f volume := hf₁.sub hf₂
  have hauto : QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f = 0 := by
    ext θ
    obtain ⟨x, hx, hcoe⟩ : ∃ x ∈ Ico 0 p, (x : AddCircle p) = θ := by
      refine ⟨(AddCircle.equivIco p 0 θ : ℝ), ?_, AddCircle.coe_equivIco⟩
      simpa using (AddCircle.equivIco p 0 θ).property
    rw [← hcoe, Pi.zero_apply]
    have h₁ :
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f₁ (x : AddCircle p) = 1 :=
      (automorphize_eq_of_support_subset_Ico (p := p) (a := 0)
        (fun _ hy ↦ by simpa [zero_add] using Set.support_indicator_subset hy)
        (by simpa [zero_add] using hx)).trans (indicator_of_mem hx _)
    have hxp : x + p ∈ Ico p (2 * p) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hcoe_eq : ((x + p : ℝ) : AddCircle p) = (x : AddCircle p) := by
      rw [QuotientAddGroup.eq]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-1, by simp⟩
    have h₂ :
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f₂ (x : AddCircle p) = 1 := by
      rw [← hcoe_eq]
      exact (automorphize_eq_of_support_subset_Ico (p := p) (a := p)
        (fun _ hy ↦ by simpa [two_mul] using Set.support_indicator_subset hy)
        (by simpa [two_mul] using hxp)).trans (indicator_of_mem hxp _)
    have hsum₁ : Summable fun k : ℤ ↦ f₁ (x + k * p) := by
      refine summable_of_hasFiniteSupport ((finite_singleton (0 : ℤ)).subset fun k hk ↦ ?_)
      by_contra hk0
      have hx' : x ∈ Ico 0 (0 + p) := by simpa [zero_add] using hx
      have hk' : x + k * p ∈ Ico 0 (0 + p) := by simpa [f₁, indicator_apply, zero_add] using hk
      exact add_int_mul_notMem_Ico hp.out hx' (mem_singleton_iff.not.mp hk0) hk'
    have hsum₂ : Summable fun k : ℤ ↦ f₂ (x + k * p) := by
      refine summable_of_hasFiniteSupport ((finite_singleton (1 : ℤ)).subset fun k hk ↦ ?_)
      by_contra hk1
      have hne : k - 1 ≠ 0 := sub_ne_zero.mpr (mem_singleton_iff.not.mp hk1)
      have hxp' : x + p ∈ Ico p (p + p) := by simpa [two_mul] using hxp
      have hk' : x + k * p ∈ Ico p (2 * p) := by simpa [f₂, indicator_apply] using hk
      have heq : (x + p) + (k - 1 : ℤ) * p = x + k * p := by push_cast; ring
      rw [← heq, two_mul] at hk'
      exact add_int_mul_notMem_Ico hp.out hxp' hne hk'
    rw [automorphize_coe_eq_tsum_add_mul]
    simp_rw [f, Pi.sub_apply]
    rw [hsum₁.tsum_sub hsum₂, ← automorphize_coe_eq_tsum_add_mul,
      ← automorphize_coe_eq_tsum_add_mul, h₁, h₂, sub_self]
  have hnorm_eq :
      (fun x : ℝ ↦ ‖f x‖) = (Ico 0 (2 * p)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    rcases lt_or_ge x 0 with hlt0 | hge0
    · simp [f, f₁, f₂, hlt0, hlt0.trans_le hp.out.le]
    · rcases lt_or_ge x p with hltp | hgep
      · have h12 : x ∈ Ico 0 (2 * p) := ⟨hge0, lt_trans hltp (by linarith [hp.out])⟩
        simp [f, f₁, f₂, hge0, hltp, hltp.not_ge, h12]
      · rcases lt_or_ge x (2 * p) with hlt2 | hge2
        · have h12 : x ∈ Ico 0 (2 * p) := ⟨hge0, hlt2⟩
          simp [f, f₁, f₂, hgep, hgep.not_gt, hlt2, h12]
        · have hnot2 : x ∉ Ico 0 p := fun h ↦ absurd h.2 (by linarith [hp.out])
          simp [f, f₁, f₂, hnot2, hge2.not_gt]
  refine ⟨f, hf, ?_⟩
  rw [hauto]
  simp only [Pi.zero_apply, norm_zero, integral_zero, hnorm_eq,
    integral_indicator measurableSet_Ico, setIntegral_const, Measure.real, Real.volume_Ico,
    smul_eq_mul, mul_one, sub_zero]
  rw [ENNReal.toReal_ofReal (by linarith [hp.out])]
  linarith [hp.out]

/-- Non-tautology witness showing that finite-measure support alone (which yields a.e. finite
translates and a.e. summability) does not imply `Integrable (QuotientAddGroup.automorphize f)`:
`(Ioc 0 p).indicator (·⁻¹)` has finite-measure support, yet both `f` and its periodization fail to
be Lebesgue integrable. -/
theorem exists_finite_support_not_integrable_automorphize :
    ∃ f : ℝ → ℝ,
      volume (Function.support f) ≠ ⊤ ∧
        (∀ᵐ x : ℝ, Summable fun k : ℤ ↦ f (x + k * p)) ∧
        ¬ Integrable f volume ∧
        ¬ Integrable (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f) volume := by
  let f : ℝ → ℝ := (Ioc 0 p).indicator fun x ↦ x⁻¹
  have hsupp_sub : Function.support f ⊆ Ioc 0 p := fun x hx ↦ by
    by_contra hx_not
    exact hx (indicator_of_notMem hx_not _)
  have hsupp_fin : volume (Function.support f) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono hsupp_sub)
  have hnot_Ioc : ¬ IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc 0 p) volume := by
    intro hIoc
    have hinterval : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 p :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.out.le).mpr hIoc
    rcases intervalIntegrable_inv_iff.mp hinterval with heq | hnot
    · exact hp.out.ne heq
    · exact hnot (by simp [hp.out.le])
  have hnot_int_f : ¬ Integrable f volume := fun hf ↦
    hnot_Ioc (hf.integrableOn.congr_fun (fun x hx ↦ indicator_of_mem hx _) measurableSet_Ioc)
  have hnot_int_auto :
      ¬ Integrable (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f) volume := by
    intro hauto
    have hpre : IntegrableOn (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples p) f ∘
        ((↑) : ℝ → AddCircle p)) (Ioc 0 (0 + p)) volume :=
      (AddCircle.measurePreserving_mk p 0).integrable_comp_of_integrable hauto
    refine hnot_Ioc ((by simpa using hpre : IntegrableOn _ (Ioc 0 p) volume).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioc)
    exact (automorphize_eq_of_support_subset_Ioc (p := p) (a := 0)
      (by simpa using hsupp_sub) (by simpa using hx)).trans (indicator_of_mem hx _)
  exact ⟨f, hsupp_fin, ae_real_summable_add_mul_of_support_measure_ne_top hsupp_fin,
    hnot_int_f, hnot_int_auto⟩

end Witnesses

end AddCircle

namespace UnitAddCircle

/-- Evaluating `QuotientAddGroup.automorphize f` at `(x : UnitAddCircle)` as
`∑' k : ℤ, f (x + k)`. -/
theorem automorphize_coe_eq_tsum_add {M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    (f : ℝ → M) (x : ℝ) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples (1 : ℝ)) f (x : UnitAddCircle) =
      ∑' k : ℤ, f (x + k) := by
  simpa [mul_one] using AddCircle.automorphize_coe_eq_tsum_add_mul (p := (1 : ℝ)) f x

/-- **Unit-circle Weil unfolding identity**: for `f ∈ L¹(ℝ; E)`, integrating its
`1`-periodization over `UnitAddCircle = ℝ ⧸ ℤ` equals `∫ x : ℝ, f x`. -/
theorem integral_automorphize_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f volume) :
    ∫ θ : UnitAddCircle,
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples (1 : ℝ)) f θ =
      ∫ x : ℝ, f x :=
  AddCircle.integral_automorphize_eq (p := (1 : ℝ)) hf

/-- **Unit-period interval-integral Weil unfolding identity**: for `f ∈ L¹(ℝ; E)` and any
basepoint `a : ℝ`, `∫ x in a..a + 1, ∑' k : ℤ, f (x + k) = ∫ x : ℝ, f x`. -/
theorem intervalIntegral_tsum_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f volume) (a : ℝ) :
    ∫ x in a..a + 1, ∑' k : ℤ, f (x + k) = ∫ x : ℝ, f x := by
  simpa [mul_one] using AddCircle.intervalIntegral_tsum_add_mul (p := (1 : ℝ)) hf a

end UnitAddCircle
