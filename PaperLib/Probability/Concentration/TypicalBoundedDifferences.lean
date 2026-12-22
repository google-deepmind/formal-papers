module

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.Probability.Independence.Basic

import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Azuma

/-!
# Typical Bounded Differences (Warnke's Inequality)

This module develops coordinatewise typical bounded differences relative to a typical event `Γ`
on finite dependent products `∀ i : ι, α i` and proves Warnke's typical bounded differences
inequality for heterogeneous product probability measures `Measure.pi μ` and mutually independent
random variables `iIndepFun W P`.

1. **Typical bounded-differences predicate (`ProbabilityTheory.HasTypicalBoundedDifferences`)**:
   definitional and `@[simp, grind =]` characterizations, single-coordinate `Function.update`
   equivalence, reindexing along `Equiv.piCongrLeft` and `MeasurableEquiv.piCongrLeft`, algebraic
   closure, monotonicity, and comparisons with `ProbabilityTheory.HasBoundedDifferences`.
2. **Functional defect-peeling and Warnke's inequality on `Measure.pi μ`**:
   by coordinatewise defect-peeling induction on `Fin n` (without filtrations or conditional
   expectation), any measurable observable satisfying typical bounded differences on a measurable
   event `Γ` satisfies one-sided and two-sided tail inequalities with parameters `γ i > 0`,
   including the edge case `Γ = ∅` without requiring `0 ≤ c i`.
3. **Independent random variables (`iIndepFun`) interface**:
   direct pushforward transfer along `ProbabilityTheory.iIndepFun.map_fun_eq_pi_map` giving
   one-sided and two-sided Warnke concentration inequalities for functions `f (fun i ↦ W i ω)`.
4. **Sharpness counterexamples**:
   explicit counterexamples on `Fin 1 → Bool` showing sharpness of `0 ≤ t` and `∀ i, c i ≤ d i`.

## Main declarations

* `ProbabilityTheory.HasTypicalBoundedDifferences`,
  `ProbabilityTheory.hasTypicalBoundedDifferences_def`,
  `ProbabilityTheory.hasTypicalBoundedDifferences_iff`,
  `ProbabilityTheory.hasTypicalBoundedDifferences_iff_update`
* `ProbabilityTheory.HasTypicalBoundedDifferences.comp_piCongrLeft`,
  `ProbabilityTheory.HasTypicalBoundedDifferences.comp_measurableEquiv_piCongrLeft`,
  `ProbabilityTheory.HasTypicalBoundedDifferences.mono`,
  `ProbabilityTheory.HasTypicalBoundedDifferences.add_const`,
  `ProbabilityTheory.HasTypicalBoundedDifferences.const_add`,
  `ProbabilityTheory.HasTypicalBoundedDifferences.sub_const`,
  `ProbabilityTheory.HasTypicalBoundedDifferences.neg`,
  `ProbabilityTheory.HasTypicalBoundedDifferences.const_mul`,
  `ProbabilityTheory.HasTypicalBoundedDifferences.of_hasBoundedDifferences`,
  `ProbabilityTheory.HasTypicalBoundedDifferences.hasBoundedDifferences_max`,
  `ProbabilityTheory.HasTypicalBoundedDifferences.hasBoundedDifferences_of_le`
* `ProbabilityTheory.HasTypicalBoundedDifferences.measureReal_sub_integral_ge_le`,
  `ProbabilityTheory.HasTypicalBoundedDifferences.measureReal_sub_integral_le_neg_le`,
  `ProbabilityTheory.HasTypicalBoundedDifferences.measureReal_abs_sub_integral_ge_le`
* `ProbabilityTheory.iIndepFun.measureReal_ge_add_le_of_typical_bounded_differences`,
  `ProbabilityTheory.iIndepFun.measureReal_abs_sub_integral_ge_le_of_typical_bounded_differences`
* `ProbabilityTheory.exists_counterexample_typical_bounded_differences_neg_shift`,
  `ProbabilityTheory.exists_counterexample_typical_bounded_differences_bad_lt_good`

## Source correspondence

* L. Warnke, *On the method of typical bounded differences*, Combinatorics, Probability and
  Computing 25 (2016), 269–299, Theorem 2.
* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics, London Math.
  Soc. Lecture Note Ser. 141, Cambridge Univ. Press (1989), 148–188.

## References

* Andrzej Dudek, Alan Frieze, Wesley Pegden, *Loose paths in random ordered hypergraphs*,
  arXiv:2504.12196 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Typical Bounded Differences Predicate and Algebraic Closure -/

section Defs

variable {ι : Type*} {α : ι → Type*}

/-- A real-valued function `f` on a dependent product `∀ i, α i` has **typical bounded
differences** relative to a set `Γ` with typical coordinate constants `c : ι → ℝ` and
worst-case coordinate constants `d : ι → ℝ` if varying only coordinate `i` from a configuration
`x` to `x'` changes `f` by at most `c i` when `x ∈ Γ` and by at most `d i` when `x ∉ Γ`. -/
def HasTypicalBoundedDifferences (f : (∀ i, α i) → ℝ) (Γ : Set (∀ i, α i))
    (c d : ι → ℝ) : Prop :=
  ∀ (i : ι) (x x' : ∀ j, α j), (∀ j, j ≠ i → x j = x' j) →
    |f x - f x'| ≤ @ite ℝ (x ∈ Γ) (Classical.propDecidable _) (c i) (d i)

/-- Definitional unfolding of `HasTypicalBoundedDifferences`. -/
theorem hasTypicalBoundedDifferences_def {f : (∀ i, α i) → ℝ} {Γ : Set (∀ i, α i)}
    {c d : ι → ℝ} :
    HasTypicalBoundedDifferences f Γ c d =
      ∀ (i : ι) (x x' : ∀ j, α j), (∀ j, j ≠ i → x j = x' j) →
        |f x - f x'| ≤ @ite ℝ (x ∈ Γ) (Classical.propDecidable _) (c i) (d i) := by
  rfl

/-- Unfolding characterization of `HasTypicalBoundedDifferences`. -/
@[simp, grind =]
theorem hasTypicalBoundedDifferences_iff {f : (∀ i, α i) → ℝ} {Γ : Set (∀ i, α i)}
    {c d : ι → ℝ} :
    HasTypicalBoundedDifferences f Γ c d ↔
      ∀ (i : ι) (x x' : ∀ j, α j), (∀ j, j ≠ i → x j = x' j) →
        |f x - f x'| ≤ @ite ℝ (x ∈ Γ) (Classical.propDecidable _) (c i) (d i) := by
  rfl

/-- Characterization of `HasTypicalBoundedDifferences` via single-coordinate updates
`Function.update`. -/
theorem hasTypicalBoundedDifferences_iff_update [DecidableEq ι]
    {f : (∀ i, α i) → ℝ} {Γ : Set (∀ i, α i)} {c d : ι → ℝ} :
    HasTypicalBoundedDifferences f Γ c d ↔
      ∀ (i : ι) (x : ∀ j, α j) (y : α i),
        |f (Function.update x i y) - f x| ≤
          @ite ℝ (x ∈ Γ) (Classical.propDecidable _) (c i) (d i) := by
  refine ⟨fun hf i x y ↦ ?_, fun h i x x' hxx' ↦ ?_⟩
  · rw [abs_sub_comm]
    exact hf i x (Function.update x i y) fun j hj ↦ (Function.update_of_ne hj y x).symm
  · have hx' : x' = Function.update x i (x' i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact (hxx' j hj).symm
    rw [hx', abs_sub_comm]
    exact h i x (x' i)

/-- Reindexing coordinates along a bijection `e : κ ≃ ι` via `Equiv.piCongrLeft` preserves
`HasTypicalBoundedDifferences` with preimage typical event `Equiv.piCongrLeft α e ⁻¹' Γ`. -/
theorem HasTypicalBoundedDifferences.comp_piCongrLeft {κ : Type*} (e : κ ≃ ι)
    {f : (∀ i, α i) → ℝ} {Γ : Set (∀ i, α i)} {c d : ι → ℝ}
    (hf : HasTypicalBoundedDifferences f Γ c d) :
    HasTypicalBoundedDifferences
      (fun y : ∀ k, α (e k) ↦ f (Equiv.piCongrLeft α e y))
      (Equiv.piCongrLeft α e ⁻¹' Γ)
      (fun k ↦ c (e k)) (fun k ↦ d (e k)) := by
  classical
  intro k y y' hyy'
  have hbound := hf (e k) (Equiv.piCongrLeft α e y) (Equiv.piCongrLeft α e y') fun j hj ↦ by
    obtain ⟨l, rfl⟩ := e.surjective j
    have hlk : l ≠ k := fun h ↦ hj (congrArg e h)
    simpa only [Equiv.piCongrLeft_apply_apply] using hyy' l hlk
  by_cases hy : Equiv.piCongrLeft α e y ∈ Γ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_preimage.mpr hy) h]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h] at hbound
    exact hbound
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (Set.mem_preimage.mp h) hy]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy] at hbound
    exact hbound

/-- Reindexing coordinates along `MeasurableEquiv.piCongrLeft` preserves
`HasTypicalBoundedDifferences`. -/
theorem HasTypicalBoundedDifferences.comp_measurableEquiv_piCongrLeft {κ : Type*}
    [∀ i, MeasurableSpace (α i)] (e : κ ≃ ι) {f : (∀ i, α i) → ℝ} {Γ : Set (∀ i, α i)}
    {c d : ι → ℝ} (hf : HasTypicalBoundedDifferences f Γ c d) :
    HasTypicalBoundedDifferences
      (fun y : ∀ k, α (e k) ↦ f (MeasurableEquiv.piCongrLeft α e y))
      (MeasurableEquiv.piCongrLeft α e ⁻¹' Γ)
      (fun k ↦ c (e k)) (fun k ↦ d (e k)) :=
  hf.comp_piCongrLeft e

/-- Monotonicity of `HasTypicalBoundedDifferences` in both coordinate bound tuples `c` and `d`. -/
theorem HasTypicalBoundedDifferences.mono {f : (∀ i, α i) → ℝ} {Γ : Set (∀ i, α i)}
    {c c' d d' : ι → ℝ} (hf : HasTypicalBoundedDifferences f Γ c d)
    (hc : ∀ i, c i ≤ c' i) (hd : ∀ i, d i ≤ d' i) :
    HasTypicalBoundedDifferences f Γ c' d' := by
  classical
  intro i x x' hxx'
  refine (hf i x x' hxx').trans ?_
  by_cases hx : x ∈ Γ
  · simp [hx, hc i]
  · simp [hx, hd i]

/-- Adding a constant on the right preserves `HasTypicalBoundedDifferences`. -/
theorem HasTypicalBoundedDifferences.add_const {f : (∀ i, α i) → ℝ} {Γ : Set (∀ i, α i)}
    {c d : ι → ℝ} (hf : HasTypicalBoundedDifferences f Γ c d) (a : ℝ) :
    HasTypicalBoundedDifferences (fun x ↦ f x + a) Γ c d := by
  intro i x x' hxx'
  simpa only [add_sub_add_right_eq_sub] using hf i x x' hxx'

/-- Adding a constant on the left preserves `HasTypicalBoundedDifferences`. -/
theorem HasTypicalBoundedDifferences.const_add {f : (∀ i, α i) → ℝ} {Γ : Set (∀ i, α i)}
    {c d : ι → ℝ} (hf : HasTypicalBoundedDifferences f Γ c d) (a : ℝ) :
    HasTypicalBoundedDifferences (fun x ↦ a + f x) Γ c d := by
  simpa only [add_comm a] using hf.add_const a

/-- Subtracting a constant preserves `HasTypicalBoundedDifferences`. -/
theorem HasTypicalBoundedDifferences.sub_const {f : (∀ i, α i) → ℝ} {Γ : Set (∀ i, α i)}
    {c d : ι → ℝ} (hf : HasTypicalBoundedDifferences f Γ c d) (a : ℝ) :
    HasTypicalBoundedDifferences (fun x ↦ f x - a) Γ c d := by
  simpa only [sub_eq_add_neg] using hf.add_const (-a)

/-- Negating an observable preserves `HasTypicalBoundedDifferences`. -/
theorem HasTypicalBoundedDifferences.neg {f : (∀ i, α i) → ℝ} {Γ : Set (∀ i, α i)}
    {c d : ι → ℝ} (hf : HasTypicalBoundedDifferences f Γ c d) :
    HasTypicalBoundedDifferences (fun x ↦ -f x) Γ c d := by
  intro i x x' hxx'
  rw [neg_sub_neg, abs_sub_comm]
  exact hf i x x' hxx'

/-- Scaling an observable by `a : ℝ` scales both typical and worst-case constants by `|a|`. -/
theorem HasTypicalBoundedDifferences.const_mul {f : (∀ i, α i) → ℝ} {Γ : Set (∀ i, α i)}
    {c d : ι → ℝ} (hf : HasTypicalBoundedDifferences f Γ c d) (a : ℝ) :
    HasTypicalBoundedDifferences (fun x ↦ a * f x) Γ (fun i ↦ |a| * c i)
      (fun i ↦ |a| * d i) := by
  classical
  intro i x x' hxx'
  rw [← mul_sub, abs_mul]
  have hle := mul_le_mul_of_nonneg_left (hf i x x' hxx') (abs_nonneg a)
  by_cases hx : x ∈ Γ <;> simpa [hx] using hle

/-- Global `HasBoundedDifferences` with constants `c` implies `HasTypicalBoundedDifferences` on
any event `Γ` with typical and worst-case constants both equal to `c`. -/
theorem HasTypicalBoundedDifferences.of_hasBoundedDifferences {f : (∀ i, α i) → ℝ} {c : ι → ℝ}
    (hf : HasBoundedDifferences f c) (Γ : Set (∀ i, α i)) :
    HasTypicalBoundedDifferences f Γ c c := by
  intro i x x' hxx'
  simpa only [ite_self] using hasBoundedDifferences_iff.mp hf i x x' hxx'

/-- Any function satisfying `HasTypicalBoundedDifferences f Γ c d` satisfies global
`HasBoundedDifferences` with coordinate constants `fun i ↦ max (c i) (d i)`. -/
theorem HasTypicalBoundedDifferences.hasBoundedDifferences_max {f : (∀ i, α i) → ℝ}
    {Γ : Set (∀ i, α i)} {c d : ι → ℝ} (hf : HasTypicalBoundedDifferences f Γ c d) :
    HasBoundedDifferences f (fun i ↦ max (c i) (d i)) := by
  classical
  rw [hasBoundedDifferences_iff]
  intro i x x' hxx'
  refine (hf i x x' hxx').trans ?_
  by_cases hx : x ∈ Γ
  · simp [hx]
  · simp [hx]

/-- If `c i ≤ d i` for every `i`, then `HasTypicalBoundedDifferences f Γ c d` implies global
`HasBoundedDifferences` with constants `d`. -/
theorem HasTypicalBoundedDifferences.hasBoundedDifferences_of_le {f : (∀ i, α i) → ℝ}
    {Γ : Set (∀ i, α i)} {c d : ι → ℝ} (hf : HasTypicalBoundedDifferences f Γ c d)
    (hcd : ∀ i, c i ≤ d i) :
    HasBoundedDifferences f d :=
  hf.hasBoundedDifferences_max.mono fun i ↦ max_le (hcd i) le_rfl

end Defs

/-! ### 2. Functional Defect-Peeling and Warnke's Inequality on `Measure.pi` -/

section ProductSpace

private lemma piFinSuccAbove_zero_symm_same {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (a : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) :
    (MeasurableEquiv.piFinSuccAbove α 0).symm (a, w) 0 = a := by
  change (Fin.insertNthEquiv α 0 (a, w)) 0 = a
  rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]

private lemma piFinSuccAbove_zero_symm_succAbove {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (a : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) (k : Fin n) :
    (MeasurableEquiv.piFinSuccAbove α 0).symm (a, w) (Fin.succAbove 0 k) = w k := by
  change (Fin.insertNthEquiv α 0 (a, w)) (Fin.succAbove 0 k) = w k
  rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]

private lemma abs_integral_sub_le_const_add_mul {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] {h₁ h₂ q₀ : β → ℝ}
    (hh₁ : Integrable h₁ ν) (hh₂ : Integrable h₂ ν) (hq₀ : Integrable q₀ ν)
    {C D : ℝ} (hpt : ∀ a, |h₁ a - h₂ a| ≤ C + D * q₀ a) :
    |(∫ a, h₁ a ∂ν) - (∫ a, h₂ a ∂ν)| ≤ C + D * ∫ a, q₀ a ∂ν := by
  have hrhs_int : Integrable (fun a ↦ C + D * q₀ a) ν := (integrable_const C).add (hq₀.const_mul D)
  have hrhs_eq : ∫ a, (C + D * q₀ a) ∂ν = C + D * ∫ a, q₀ a ∂ν := by
    rw [integral_add (integrable_const C) (hq₀.const_mul D), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul]
  calc
    |(∫ a, h₁ a ∂ν) - (∫ a, h₂ a ∂ν)| = ‖∫ a, (h₁ a - h₂ a) ∂ν‖ := by
      rw [Real.norm_eq_abs, integral_sub hh₁ hh₂]
    _ ≤ ∫ a, ‖h₁ a - h₂ a‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ a, (C + D * q₀ a) ∂ν := integral_mono (hh₁.sub hh₂).norm hrhs_int hpt
    _ = C + D * ∫ a, q₀ a ∂ν := hrhs_eq

private lemma hasSubgaussianMGF_peel_step {n : ℕ}
    {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {Y₀ : α 0 → (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ}
    {S' : (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ}
    (hY₀_meas : Measurable (fun p : α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j)) ↦ Y₀ p.1 p.2))
    (hS'_meas : Measurable S') {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (hY₀_bound : ∀ a w, |Y₀ a w| ≤ L₀)
    (hY₀_exp : ∀ t w, ∫ a, Real.exp (t * Y₀ a w) ∂μ 0 ≤ Real.exp (L₀ ^ 2 * t ^ 2 / 2))
    {v' : ℝ≥0} (hS'_sg : HasSubgaussianMGF S' v' (Measure.pi fun j ↦ μ (Fin.succAbove 0 j))) :
    HasSubgaussianMGF
      (fun x ↦ Y₀ (MeasurableEquiv.piFinSuccAbove α 0 x).1
        (MeasurableEquiv.piFinSuccAbove α 0 x).2 +
        S' (MeasurableEquiv.piFinSuccAbove α 0 x).2)
      (L₀.toNNReal ^ 2 + v') (Measure.pi μ) := by
  let e := MeasurableEquiv.piFinSuccAbove α 0
  let π := Measure.pi μ
  let π' := Measure.pi fun j ↦ μ (Fin.succAbove 0 j)
  let S : (∀ i, α i) → ℝ := fun x ↦ Y₀ (e x).1 (e x).2 + S' (e x).2
  have hS_meas : Measurable S :=
    (hY₀_meas.comp e.measurable).add (hS'_meas.comp (measurable_snd.comp e.measurable))
  have mp_snd : MeasurePreserving (fun x ↦ (e x).2) π π' :=
    (MeasureTheory.measurePreserving_snd (μ := μ 0) (ν := π')).comp
      (measurePreserving_piFinSuccAbove μ 0)
  have hexp_int : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * S x)) π := fun t ↦ by
    have hS'_pull : Integrable (fun x ↦ Real.exp (|t| * L₀) * Real.exp (t * S' (e x).2)) π :=
      (mp_snd.integrable_comp_of_integrable (hS'_sg.integrable_exp_mul t)).const_mul _
    refine hS'_pull.mono' ((Real.continuous_exp.measurable.comp
        (measurable_const.mul hS_meas)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    have hY_le : t * Y₀ (e x).1 (e x).2 ≤ |t| * L₀ := by
      calc
        t * Y₀ (e x).1 (e x).2 ≤ |t * Y₀ (e x).1 (e x).2| := le_abs_self _
        _ = |t| * |Y₀ (e x).1 (e x).2| := abs_mul t _
        _ ≤ |t| * L₀ := mul_le_mul_of_nonneg_left (hY₀_bound _ _) (abs_nonneg t)
    calc
      Real.exp (t * S x) = Real.exp (t * Y₀ (e x).1 (e x).2) * Real.exp (t * S' (e x).2) := by
        rw [← Real.exp_add]; congr 1; dsimp [S]; ring
      _ ≤ Real.exp (|t| * L₀) * Real.exp (t * S' (e x).2) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hY_le) (Real.exp_nonneg _)
  refine ⟨hexp_int, fun t ↦ ?_⟩
  rw [mgf]
  have hS_prod : (fun p : α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j)) ↦
      Real.exp (t * S (e.symm p))) = fun p ↦ Real.exp (t * (Y₀ p.1 p.2 + S' p.2)) := by
    ext p; simp only [S, e.apply_symm_apply]
  have hexp_prod_int : Integrable (fun p : α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j)) ↦
      Real.exp (t * (Y₀ p.1 p.2 + S' p.2))) ((μ 0).prod π') :=
    hS_prod ▸ TauCeti.integrable_pi_succ μ (hexp_int t)
  have hL_prod_meas : Measurable (fun p : α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j)) ↦
      Real.exp (t * (Y₀ p.1 p.2 + S' p.2))) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (hY₀_meas.add (hS'_meas.comp measurable_snd)))
  have hL_meas : Measurable (fun w ↦ ∫ a, Real.exp (t * (Y₀ a w + S' w)) ∂μ 0) :=
    hL_prod_meas.stronglyMeasurable.integral_prod_left.measurable
  have hR_int : Integrable (fun w ↦ Real.exp (L₀ ^ 2 * t ^ 2 / 2) * Real.exp (t * S' w)) π' :=
    (hS'_sg.integrable_exp_mul t).const_mul _
  have hpoint : ∀ w, ∫ a, Real.exp (t * (Y₀ a w + S' w)) ∂μ 0 ≤
      Real.exp (L₀ ^ 2 * t ^ 2 / 2) * Real.exp (t * S' w) := fun w ↦ by
    have hsplit : (fun a ↦ Real.exp (t * (Y₀ a w + S' w))) =
        fun a ↦ Real.exp (t * Y₀ a w) * Real.exp (t * S' w) := by
      funext a; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hY₀_exp t w) (Real.exp_nonneg _)
  have hL_int : Integrable (fun w ↦ ∫ a, Real.exp (t * (Y₀ a w + S' w)) ∂μ 0) π' :=
    hR_int.mono' hL_meas.aestronglyMeasurable (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
      exact hpoint w)
  have hS_int_eq : ∫ x, Real.exp (t * S x) ∂π =
      ∫ w, ∫ a, Real.exp (t * (Y₀ a w + S' w)) ∂μ 0 ∂π' := by
    rw [show π = Measure.pi μ from rfl, TauCeti.integral_pi_succ μ (fun x ↦ Real.exp (t * S x)),
      hS_prod, integral_prod_symm _ hexp_prod_int]
  calc
    ∫ x, Real.exp (t * S x) ∂π
      = ∫ w, ∫ a, Real.exp (t * (Y₀ a w + S' w)) ∂μ 0 ∂π' := hS_int_eq
    _ ≤ ∫ w, Real.exp (L₀ ^ 2 * t ^ 2 / 2) * Real.exp (t * S' w) ∂π' :=
      integral_mono hL_int hR_int hpoint
    _ = Real.exp (L₀ ^ 2 * t ^ 2 / 2) * ∫ w, Real.exp (t * S' w) ∂π' := integral_const_mul _ _
    _ ≤ Real.exp (L₀ ^ 2 * t ^ 2 / 2) * Real.exp ((v' : ℝ) * t ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (hS'_sg.mgf_le t) (Real.exp_nonneg _)
    _ = Real.exp (((L₀.toNNReal ^ 2 + v' : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; push_cast; rw [Real.coe_toNNReal L₀ hL₀]; ring

private lemma functional_defect_peeling_fin_succ {n : ℕ}
    {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f q : (∀ i, α i) → ℝ} (hf : Measurable f) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    {c d γ : Fin (n + 1) → ℝ} (hc : ∀ i, 0 ≤ c i) (hcd : ∀ i, c i ≤ d i) (hγ : ∀ i, 0 < γ i)
    (hfq : ∀ (i : Fin (n + 1)) (x x' : ∀ j, α j), (∀ j, j ≠ i → x j = x' j) →
      |f x - f x'| ≤ c i + (d i - c i) * q x)
    (ih : ∀ {g q' : (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ},
      Measurable g → Measurable q' → (∀ w, 0 ≤ q' w) → (∀ w, q' w ≤ 1) →
      (∀ (j : Fin n) (w w' : ∀ k, α (Fin.succAbove 0 k)), (∀ k, k ≠ j → w k = w' k) →
        |g w - g w'| ≤ c (Fin.succAbove 0 j) +
          (d (Fin.succAbove 0 j) - c (Fin.succAbove 0 j)) * q' w) →
      ∃ (S' : (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ)
        (B' : Set (∀ j : Fin n, α (Fin.succAbove 0 j))),
        Measurable S' ∧ MeasurableSet B' ∧
        (∀ w ∉ B', g w - ∫ y, g y ∂Measure.pi (fun j ↦ μ (Fin.succAbove 0 j)) = S' w) ∧
        (Measure.pi (fun j ↦ μ (Fin.succAbove 0 j))).real B' ≤
          (∫ w, q' w ∂Measure.pi (fun j ↦ μ (Fin.succAbove 0 j))) *
            ∑ j : Fin n, (γ (Fin.succAbove 0 j))⁻¹ ∧
        HasSubgaussianMGF S'
          (∑ j : Fin n, (c (Fin.succAbove 0 j) +
            γ (Fin.succAbove 0 j) * (d (Fin.succAbove 0 j) - c (Fin.succAbove 0 j))).toNNReal ^ 2)
          (Measure.pi (fun j ↦ μ (Fin.succAbove 0 j)))) :
    ∃ (S : (∀ i, α i) → ℝ) (B : Set (∀ i, α i)),
      Measurable S ∧ MeasurableSet B ∧
      (∀ x ∉ B, f x - ∫ y, f y ∂Measure.pi μ = S x) ∧
      (Measure.pi μ).real B ≤ (∫ x, q x ∂Measure.pi μ) * ∑ i : Fin (n + 1), (γ i)⁻¹ ∧
      HasSubgaussianMGF S (∑ i : Fin (n + 1), (c i + γ i * (d i - c i)).toNNReal ^ 2)
        (Measure.pi μ) := by
  classical
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  let x₀ : ∀ i, α i := fun i ↦ Classical.choice (hne i)
  let e := MeasurableEquiv.piFinSuccAbove α 0
  let π := Measure.pi μ
  let π' := Measure.pi fun j : Fin n ↦ μ (Fin.succAbove 0 j)
  have hbd_d : HasBoundedDifferences f d := by
    rw [hasBoundedDifferences_iff]
    intro i x x' hxx'
    refine (hfq i x x' hxx').trans ?_
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr (hcd i)) (hq1 x)]
  let M : ℝ := (∑ i, d i) + |f x₀|
  have hf_int : Integrable f π := hbd_d.integrable μ hf
  have hq_int : Integrable q π := (integrable_const (1 : ℝ)).mono' hq.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hq0 x)]; exact hq1 x)
  have hf_pm : Measurable (fun p : α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j)) ↦
      f (e.symm p)) := hf.comp e.symm.measurable
  have hq_pm : Measurable (fun p : α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j)) ↦
      q (e.symm p)) := hq.comp e.symm.measurable
  have hf_sec : ∀ w, Integrable (fun a : α 0 ↦ f (e.symm (a, w))) (μ 0) := fun w ↦
    (integrable_const M).mono'
      (hf_pm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun a ↦ by simpa only [Real.norm_eq_abs] using
        hbd_d.abs_le_sum_add_abs x₀ (e.symm (a, w)))
  have hq_sec : ∀ w, Integrable (fun a : α 0 ↦ q (e.symm (a, w))) (μ 0) := fun w ↦
    (integrable_const (1 : ℝ)).mono'
      (hq_pm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun a ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hq0 _)]; exact hq1 _)
  let g : (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ := fun w ↦ ∫ a, f (e.symm (a, w)) ∂μ 0
  let q' : (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ := fun w ↦ ∫ a, q (e.symm (a, w)) ∂μ 0
  have hg_meas : Measurable g := hf_pm.stronglyMeasurable.integral_prod_left.measurable
  have hq'_meas : Measurable q' := hq_pm.stronglyMeasurable.integral_prod_left.measurable
  have hq'0 : ∀ w, 0 ≤ q' w := fun w ↦ integral_nonneg fun a ↦ hq0 _
  have hq'1 : ∀ w, q' w ≤ 1 := fun w ↦ by
    simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one] using
      integral_mono (hq_sec w) (integrable_const (1 : ℝ)) fun a ↦ hq1 _
  have hq'_int : Integrable q' π' := (integrable_const (1 : ℝ)).mono' hq'_meas.aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hq'0 w)]; exact hq'1 w)
  have hIf : ∫ x, f x ∂π = ∫ w, g w ∂π' := by
    rw [show π = Measure.pi μ from rfl, TauCeti.integral_pi_succ μ f,
      integral_prod_symm _ (TauCeti.integrable_pi_succ μ hf_int)]
  have hIq : ∫ x, q x ∂π = ∫ w, q' w ∂π' := by
    rw [show π = Measure.pi μ from rfl, TauCeti.integral_pi_succ μ q,
      integral_prod_symm _ (TauCeti.integrable_pi_succ μ hq_int)]
  have hg_bd : ∀ (j : Fin n) (w w' : ∀ k, α (Fin.succAbove 0 k)),
      (∀ k, k ≠ j → w k = w' k) → |g w - g w'| ≤ c (Fin.succAbove 0 j) +
        (d (Fin.succAbove 0 j) - c (Fin.succAbove 0 j)) * q' w := fun j w w' hww' ↦ by
    refine abs_integral_sub_le_const_add_mul (μ 0) (hf_sec w) (hf_sec w') (hq_sec w) fun a ↦ ?_
    refine hfq (Fin.succAbove 0 j) (e.symm (a, w)) (e.symm (a, w')) fun l hl ↦ ?_
    rcases eq_or_ne l 0 with rfl | hl0
    · simp only [e, piFinSuccAbove_zero_symm_same]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl0
      simp only [e, piFinSuccAbove_zero_symm_succAbove]
      exact hww' k fun h ↦ hl (congrArg (Fin.succAbove 0) h)
  obtain ⟨S', B', hS'_meas, hB'_meas, hS'_eq, hB'_prob, hS'_sg⟩ :=
    ih hg_meas hq'_meas hq'0 hq'1 hg_bd
  let E₀ : Set (∀ j : Fin n, α (Fin.succAbove 0 j)) := {w | q' w ≤ γ 0}
  have hE₀_meas : MeasurableSet E₀ := measurableSet_le hq'_meas measurable_const
  let Y₀ : α 0 → (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ :=
    fun a w ↦ if w ∈ E₀ then f (e.symm (a, w)) - g w else 0
  have hY₀_meas : Measurable (fun p : α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j)) ↦
      Y₀ p.1 p.2) :=
    Measurable.ite (measurable_snd hE₀_meas) (hf_pm.sub (hg_meas.comp measurable_snd))
      measurable_const
  let L₀ : ℝ := c 0 + γ 0 * (d 0 - c 0)
  have hL₀ : 0 ≤ L₀ := add_nonneg (hc 0) (mul_nonneg (hγ 0).le (sub_nonneg.mpr (hcd 0)))
  have hΔ_bd : ∀ a w, |f (e.symm (a, w)) - g w| ≤ c 0 + (d 0 - c 0) * q' w := fun a w ↦ by
    have hconst := abs_integral_sub_le_const_add_mul (μ 0)
      (integrable_const (f (e.symm (a, w)))) (hf_sec w) (hq_sec w) fun a' ↦ by
        rw [abs_sub_comm]
        exact hfq 0 (e.symm (a', w)) (e.symm (a, w)) fun l hl ↦ by
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl
          simp only [e, piFinSuccAbove_zero_symm_succAbove]
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hconst
  have hY₀_bd : ∀ a w, |Y₀ a w| ≤ L₀ := fun a w ↦ by
    by_cases hw : w ∈ E₀
    · simp only [Y₀, hw, ↓reduceIte]
      have hmul : (d 0 - c 0) * q' w ≤ γ 0 * (d 0 - c 0) :=
        mul_comm (γ 0) _ ▸ mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr (hcd 0))
      exact (hΔ_bd a w).trans (by linarith)
    · have h0 : Y₀ a w = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hw
      rw [h0, abs_zero]
      exact hL₀
  have hY₀_mean : ∀ w, ∫ a, Y₀ a w ∂μ 0 = 0 := fun w ↦ by
    by_cases hw : w ∈ E₀
    · simp only [Y₀, hw, ↓reduceIte]
      rw [integral_sub (hf_sec w) (integrable_const _), integral_const, probReal_univ,
        smul_eq_mul, one_mul, sub_self]
    · have h0 : (fun a ↦ Y₀ a w) = fun _ ↦ 0 := funext fun a ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hw
      rw [h0, integral_zero]
  have hY₀_exp : ∀ t w, ∫ a, Real.exp (t * Y₀ a w) ∂μ 0 ≤ Real.exp (L₀ ^ 2 * t ^ 2 / 2) := by
    intro t w
    have hosc : ∀ a a', |Y₀ a w - Y₀ a' w| ≤ 2 * L₀ := fun a a' ↦
      (abs_sub _ _).trans (by linarith [hY₀_bd a w, hY₀_bd a' w])
    have h := (μ 0).integral_exp_mul_sub_integral_le_of_abs_sub_le
      (hY₀_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable hosc t
    dsimp only [Function.comp_apply, id_eq] at h
    rw [hY₀_mean w] at h
    simp only [sub_zero] at h
    rwa [show (2 * L₀ / 2) ^ 2 * t ^ 2 / 2 = L₀ ^ 2 * t ^ 2 / 2 by ring] at h
  let S : (∀ i, α i) → ℝ := fun x ↦ Y₀ (e x).1 (e x).2 + S' (e x).2
  let B : Set (∀ i, α i) := (fun x ↦ (e x).2) ⁻¹' (E₀ᶜ ∪ B')
  refine ⟨S, B,
    (hY₀_meas.comp e.measurable).add (hS'_meas.comp (measurable_snd.comp e.measurable)),
    (hE₀_meas.compl.union hB'_meas).preimage (measurable_snd.comp e.measurable), ?_, ?_, ?_⟩
  · intro x hxB
    have hnot : (e x).2 ∉ E₀ᶜ ∪ B' := hxB
    have hwE : (e x).2 ∈ E₀ := by by_contra hnc; exact hnot (Or.inl hnc)
    have hwB' : (e x).2 ∉ B' := fun h ↦ hnot (Or.inr h)
    have hfx : f (e.symm ((e x).1, (e x).2)) = f x := by
      change f (e.symm (e x)) = f x; rw [e.symm_apply_apply]
    simp only [S, Y₀, hwE, ↓reduceIte, hfx]
    linarith [hIf, hS'_eq (e x).2 hwB']
  · have mp_snd : MeasurePreserving (fun x ↦ (e x).2) π π' :=
      (MeasureTheory.measurePreserving_snd (μ := μ 0) (ν := π')).comp
        (measurePreserving_piFinSuccAbove μ 0)
    have hE₀_markov : (γ 0) * π'.real {w | γ 0 ≤ q' w} ≤ ∫ w, q' w ∂π' :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hq'0) hq'_int (γ 0)
    have hE₀c_le : π'.real E₀ᶜ ≤ (γ 0)⁻¹ * ∫ w, q' w ∂π' := by
      have hsub : E₀ᶜ ⊆ {w | γ 0 ≤ q' w} := fun w hw ↦ (lt_of_not_ge (show ¬ q' w ≤ γ 0 from hw)).le
      exact (measureReal_mono hsub).trans ((le_inv_mul_iff₀ (hγ 0)).mpr (by linarith))
    calc
      π.real B = π'.real (E₀ᶜ ∪ B') :=
        mp_snd.measureReal_preimage (hE₀_meas.compl.union hB'_meas).nullMeasurableSet
      _ ≤ π'.real E₀ᶜ + π'.real B' := measureReal_union_le _ _
      _ ≤ (γ 0)⁻¹ * ∫ w, q' w ∂π' + (∫ w, q' w ∂π') * ∑ j : Fin n, (γ (Fin.succAbove 0 j))⁻¹ :=
        add_le_add hE₀c_le hB'_prob
      _ = (∫ x, q x ∂π) * ∑ i : Fin (n + 1), (γ i)⁻¹ := by
        rw [Fin.sum_univ_succAbove (fun i ↦ (γ i)⁻¹) 0, hIq]; ring
  · rw [Fin.sum_univ_succAbove (fun i ↦ (c i + γ i * (d i - c i)).toNNReal ^ 2) 0]
    exact hasSubgaussianMGF_peel_step μ hY₀_meas hS'_meas hL₀ hY₀_bd hY₀_exp hS'_sg

private lemma functional_defect_peeling_fin :
    ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
      (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
      {f q : (∀ i, α i) → ℝ}, Measurable f → Measurable q →
      (∀ x, 0 ≤ q x) → (∀ x, q x ≤ 1) →
      ∀ {c d γ : Fin n → ℝ}, (∀ i, 0 ≤ c i) → (∀ i, c i ≤ d i) → (∀ i, 0 < γ i) →
      (∀ (i : Fin n) (x x' : ∀ j, α j), (∀ j, j ≠ i → x j = x' j) →
        |f x - f x'| ≤ c i + (d i - c i) * q x) →
      ∃ (S : (∀ i, α i) → ℝ) (B : Set (∀ i, α i)),
        Measurable S ∧ MeasurableSet B ∧
        (∀ x ∉ B, f x - ∫ y, f y ∂Measure.pi μ = S x) ∧
        (Measure.pi μ).real B ≤ (∫ x, q x ∂Measure.pi μ) * ∑ i : Fin n, (γ i)⁻¹ ∧
        HasSubgaussianMGF S (∑ i : Fin n, (c i + γ i * (d i - c i)).toNNReal ^ 2)
          (Measure.pi μ)
  | 0, α, _, μ, _, f, q, _, _, _, _, c, d, γ, _, _, _, _ => by
      refine ⟨fun _ ↦ 0, ∅, measurable_const, MeasurableSet.empty, ?_, ?_, ?_⟩
      · intro x _
        have hfun : f = fun _ ↦ f x := funext fun y ↦ by rw [Subsingleton.elim y x]
        rw [hfun]; simp
      · simp
      · simp [HasSubgaussianMGF.fun_zero]
  | n + 1, α, _, μ, _, f, q, hf, hq, hq0, hq1, c, d, γ, hc, hcd, hγ, hfq =>
      functional_defect_peeling_fin_succ μ hf hq hq0 hq1 hc hcd hγ hfq
        fun hg hq' hq'0 hq'1 hgq' ↦
          functional_defect_peeling_fin (fun j ↦ μ (Fin.succAbove 0 j)) hg hq' hq'0 hq'1
            (fun j ↦ hc _) (fun j ↦ hcd _) (fun j ↦ hγ _) hgq'

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

private lemma measureReal_sub_integral_ge_le_of_nonneg (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {Γ : Set (∀ i, α i)} (hΓ : MeasurableSet Γ) {c d : ι → ℝ}
    (hbd : HasTypicalBoundedDifferences f Γ c d) (hc : ∀ i, 0 ≤ c i) (hcd : ∀ i, c i ≤ d i)
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
      Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +
        (Measure.pi μ).real Γᶜ * ∑ i, (γ i)⁻¹ := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ := MeasurableEquiv.piCongrLeft α e
  let μ_fin : ∀ k : Fin (Fintype.card ι), Measure (α (e k)) := fun k ↦ μ (e k)
  let π := Measure.pi μ
  let π_fin := Measure.pi μ_fin
  have mp : MeasurePreserving φ π_fin π := measurePreserving_piCongrLeft μ e
  let f_fin := fun w ↦ f (φ w)
  let q_fin : (∀ k, α (e k)) → ℝ := (φ ⁻¹' Γ)ᶜ.indicator (fun _ ↦ 1)
  have hΓ_fin : MeasurableSet (φ ⁻¹' Γ) := hΓ.preimage φ.measurable
  have hq_fin : Measurable q_fin := measurable_const.indicator hΓ_fin.compl
  have hq0 : ∀ w, 0 ≤ q_fin w := fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w
  have hq1 : ∀ w, q_fin w ≤ 1 := fun w ↦ by
    rw [show q_fin w = (φ ⁻¹' Γ)ᶜ.indicator (fun _ ↦ 1) w from rfl, Set.indicator_apply]
    split_ifs <;> norm_num
  have hfq_fin : ∀ (k : Fin (Fintype.card ι)) (w w' : ∀ j, α (e j)),
      (∀ j, j ≠ k → w j = w' j) →
      |f_fin w - f_fin w'| ≤ c (e k) + (d (e k) - c (e k)) * q_fin w := fun k w w' hww' ↦ by
    have hbd_fin := (hbd.comp_measurableEquiv_piCongrLeft e) k w w' hww'
    by_cases hw : w ∈ φ ⁻¹' Γ
    · have hq0w : q_fin w = 0 := Set.indicator_of_notMem (by simpa using hw) _
      rw [hq0w, mul_zero, add_zero]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h] at hbd_fin
      exact hbd_fin
    · have hq1w : q_fin w = 1 := Set.indicator_of_mem (by simpa using hw) _
      rw [hq1w, mul_one, add_sub_cancel]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw] at hbd_fin
      exact hbd_fin
  obtain ⟨S, B, _, hB_meas, hS_eq, hB_prob, hS_sg⟩ :=
    functional_defect_peeling_fin μ_fin (hf.comp φ.measurable) hq_fin hq0 hq1
      (fun k ↦ hc _) (fun k ↦ hcd _) (fun k ↦ hγ _) hfq_fin
  have hI : ∫ y, f y ∂π = ∫ w, f_fin w ∂π_fin := (mp.integral_comp' f).symm
  have hq_int : ∫ w, q_fin w ∂π_fin = π.real Γᶜ := by
    rw [show q_fin = (φ ⁻¹' Γ)ᶜ.indicator (fun _ ↦ 1) from rfl,
      integral_indicator hΓ_fin.compl, setIntegral_const, smul_eq_mul, mul_one]
    exact mp.measureReal_preimage hΓ.compl.nullMeasurableSet
  let E : Set (∀ i, α i) := {x | t ≤ f x - ∫ y, f y ∂π}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const (hf.sub_const _)
  have hsub : φ ⁻¹' E ⊆ {w | t ≤ S w} ∪ B := fun w hw ↦ by
    by_cases hwB : w ∈ B
    · exact Or.inr hwB
    · refine Or.inl ?_
      change t ≤ S w
      rw [← hS_eq w hwB]
      change t ≤ f_fin w - ∫ y, f_fin y ∂π_fin
      rw [← hI]
      exact hw
  have hv_coe : ((∑ k, (c (e k) + γ (e k) * (d (e k) - c (e k))).toNNReal ^ 2 : ℝ≥0) : ℝ) =
      ∑ i, (c i + γ i * (d i - c i)) ^ 2 := by
    push_cast
    have hnn : ∀ k, 0 ≤ c (e k) + γ (e k) * (d (e k) - c (e k)) := fun k ↦
      add_nonneg (hc _) (mul_nonneg (hγ _).le (sub_nonneg.mpr (hcd _)))
    simp_rw [Real.coe_toNNReal _ (hnn _)]
    exact e.sum_comp (fun i ↦ (c i + γ i * (d i - c i)) ^ 2)
  have htail := hS_sg.measure_ge_le ht
  rw [hv_coe] at htail
  have hsum_inv : ∑ k, (γ (e k))⁻¹ = ∑ i, (γ i)⁻¹ := e.sum_comp (fun i ↦ (γ i)⁻¹)
  have hB_prob' : π_fin.real B ≤ π.real Γᶜ * ∑ i, (γ i)⁻¹ := by
    change (Measure.pi μ_fin).real B ≤ _
    rw [← hq_int, ← hsum_inv]
    exact hB_prob
  calc
    π.real E = π_fin.real (φ ⁻¹' E) := (mp.measureReal_preimage hE_meas.nullMeasurableSet).symm
    _ ≤ π_fin.real ({w | t ≤ S w} ∪ B) := measureReal_mono hsub
    _ ≤ π_fin.real {w | t ≤ S w} + π_fin.real B := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +
        π.real Γᶜ * ∑ i, (γ i)⁻¹ := add_le_add htail hB_prob'

/-- **Warnke's typical bounded differences inequality (upper tail) on heterogeneous products.**
Let `(α i, μ i)` be probability spaces indexed by a finite type `ι`, let `f : (∀ i, α i) → ℝ`
be measurable, and suppose `f` has typical bounded differences relative to a measurable event `Γ`
with typical constants `c` and worst-case constants `d` satisfying `c i ≤ d i`. Then for every
tuple of positive weights `γ i > 0` and every threshold `t ≥ 0`,
`(Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤`
`exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +`
`(Measure.pi μ).real Γᶜ * ∑ i, (γ i)⁻¹`. -/
theorem HasTypicalBoundedDifferences.measureReal_sub_integral_ge_le (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {Γ : Set (∀ i, α i)} (hΓ : MeasurableSet Γ) {c d : ι → ℝ}
    (hbd : HasTypicalBoundedDifferences f Γ c d) (hcd : ∀ i, c i ≤ d i)
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
      Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +
        (Measure.pi μ).real Γᶜ * ∑ i, (γ i)⁻¹ := by
  by_cases hne : Γ.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hc : ∀ i, 0 ≤ c i := fun i ↦ by simpa [hx₀] using hbd i x₀ x₀ fun _ _ ↦ rfl
    exact measureReal_sub_integral_ge_le_of_nonneg μ hf hΓ hbd hc hcd hγ ht
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hcomp : (Measure.pi μ).real (∅ : Set (∀ i, α i))ᶜ = 1 := by simp
    rw [hcomp, one_mul]
    by_cases hγ_le : ∃ i, γ i ≤ 1
    · obtain ⟨i, hi⟩ := hγ_le
      have hsum_ge : 1 ≤ ∑ j, (γ j)⁻¹ := ((one_le_inv₀ (hγ i)).mpr hi).trans
        (Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hγ j).le) (Finset.mem_univ i))
      exact (measureReal_le_one).trans (le_add_of_nonneg_of_le (Real.exp_nonneg _) hsum_ge)
    · push Not at hγ_le
      have hbd_d : HasBoundedDifferences f d := hbd.hasBoundedDifferences_of_le hcd
      have h_all : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
      have : Nonempty (∀ i, α i) := ⟨fun i ↦ Classical.choice (h_all i)⟩
      have hd_le_L : ∀ i, d i ≤ c i + γ i * (d i - c i) := fun i ↦ by
        have h1 : 0 ≤ (γ i - 1) * (d i - c i) :=
          mul_nonneg (sub_nonneg.mpr (hγ_le i).le) (sub_nonneg.mpr (hcd i))
        linarith
      have hsum_le : ∑ i, d i ^ 2 ≤ ∑ i, (c i + γ i * (d i - c i)) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hbd_d.nonneg i) (hd_le_L i) 2
      have htail := hbd_d.measureReal_sub_integral_ge_le μ hf ht
      have hpen_nonneg : 0 ≤ ∑ i, (γ i)⁻¹ := Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hγ i).le
      by_cases hsum0 : ∑ i, d i ^ 2 = 0
      · by_cases ht0 : t = 0
        · subst ht0; refine htail.trans ?_; simp [le_add_of_nonneg_right hpen_nonneg]
        · have hzero := hbd_d.measureReal_abs_sub_integral_ge_eq_zero μ hsum0
            (lt_of_le_of_ne ht (Ne.symm ht0))
          have hsub : {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} ⊆
              {x | t ≤ |f x - ∫ y, f y ∂Measure.pi μ|} := fun x hx ↦
            Set.mem_ofPred_eq.mpr ((Set.mem_ofPred_eq.mp hx).trans (le_abs_self _))
          rw [le_antisymm ((measureReal_mono hsub).trans_eq hzero) measureReal_nonneg]
          exact add_nonneg (Real.exp_nonneg _) hpen_nonneg
      · have hsum_pos : 0 < ∑ i, d i ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hsum0)
        have hexp_le : Real.exp (-2 * t ^ 2 / ∑ i, d i ^ 2) ≤
            Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) := by
          apply Real.exp_le_exp.mpr
          rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
          rw [show 2 * t ^ 2 / ∑ i, d i ^ 2 = t ^ 2 / ((∑ i, d i ^ 2) / 2) by ring]
          exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
        exact htail.trans (hexp_le.trans (le_add_of_nonneg_right hpen_nonneg))

/-- **Warnke's typical bounded differences inequality (lower tail) on heterogeneous products.** -/
theorem HasTypicalBoundedDifferences.measureReal_sub_integral_le_neg_le (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {Γ : Set (∀ i, α i)} (hΓ : MeasurableSet Γ) {c d : ι → ℝ}
    (hbd : HasTypicalBoundedDifferences f Γ c d) (hcd : ∀ i, c i ≤ d i)
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} ≤
      Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +
        (Measure.pi μ).real Γᶜ * ∑ i, (γ i)⁻¹ := by
  have hset : {x : ∀ i, α i | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} =
      {x : ∀ i, α i | t ≤ (-f x) - ∫ y, -f y ∂Measure.pi μ} := by
    ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, integral_neg]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset]
  exact hbd.neg.measureReal_sub_integral_ge_le μ hf.neg hΓ hcd hγ ht

/-- **Warnke's typical bounded differences inequality (two-sided tail) on heterogeneous
products.** -/
theorem HasTypicalBoundedDifferences.measureReal_abs_sub_integral_ge_le (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {Γ : Set (∀ i, α i)} (hΓ : MeasurableSet Γ) {c d : ι → ℝ}
    (hbd : HasTypicalBoundedDifferences f Γ c d) (hcd : ∀ i, c i ≤ d i)
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ |f x - ∫ y, f y ∂Measure.pi μ|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +
        2 * (Measure.pi μ).real Γᶜ * ∑ i, (γ i)⁻¹ := by
  have hupper := hbd.measureReal_sub_integral_ge_le μ hf hΓ hcd hγ ht
  have hlower := hbd.measureReal_sub_integral_le_neg_le μ hf hΓ hcd hγ ht
  have hset : {x : ∀ i, α i | t ≤ -(f x - ∫ y, f y ∂Measure.pi μ)} =
      {x : ∀ i, α i | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} := by
    ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  calc
    (Measure.pi μ).real {x | t ≤ |f x - ∫ y, f y ∂Measure.pi μ|}
      ≤ (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} +
          (Measure.pi μ).real {x | t ≤ -(f x - ∫ y, f y ∂Measure.pi μ)} :=
        TauCeti.measureReal_le_abs_le_add
    _ = (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} +
          (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} := by rw [hset]
    _ ≤ (Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +
          (Measure.pi μ).real Γᶜ * ∑ i, (γ i)⁻¹) +
        (Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +
          (Measure.pi μ).real Γᶜ * ∑ i, (γ i)⁻¹) := add_le_add hupper hlower
    _ = 2 * Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +
        2 * (Measure.pi μ).real Γᶜ * ∑ i, (γ i)⁻¹ := by ring

end ProductSpace

/-! ### 3. Independent Random Variables (`iIndepFun`) Interface -/

section IndepFun

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- **Warnke's typical bounded differences inequality (upper tail) for independent random
variables.** Let `W : ∀ i, Ω → α i` be mutually independent measurable random variables under `P`
and suppose `f : (∀ i, α i) → ℝ` is measurable with typical bounded differences on `Γ`. Then
for `γ i > 0` and `t ≥ 0`,
`P.real {ω | ∫ ω', f (fun i ↦ W i ω') ∂P + t ≤ f (fun i ↦ W i ω)} ≤`
`exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +`
`P.real {ω | (fun i ↦ W i ω) ∉ Γ} * ∑ i, (γ i)⁻¹`. -/
theorem iIndepFun.measureReal_ge_add_le_of_typical_bounded_differences
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ∀ i, Ω → α i} (hindep : iIndepFun W P) (hW_meas : ∀ i, Measurable (W i))
    {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {Γ : Set (∀ i, α i)} (hΓ : MeasurableSet Γ) {c d : ι → ℝ}
    (hbd : HasTypicalBoundedDifferences f Γ c d) (hcd : ∀ i, c i ≤ d i)
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∫ ω', f (fun i ↦ W i ω') ∂P + t ≤ f (fun i ↦ W i ω)} ≤
      Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +
        P.real {ω | (fun i ↦ W i ω) ∉ Γ} * ∑ i, (γ i)⁻¹ := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Φ : Ω → ∀ i, α i := fun ω i ↦ W i ω
  have hΦ_meas : Measurable Φ := Measurable.of_eval hW_meas
  let μ : ∀ i, Measure (α i) := fun i ↦ P.map (W i)
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hW_meas i).aemeasurable).mpr inferInstance
  have hmap : P.map Φ = Measure.pi μ :=
    hindep.map_fun_eq_pi_map fun i ↦ (hW_meas i).aemeasurable
  have hI : ∫ ω', f (Φ ω') ∂P = ∫ x, f x ∂Measure.pi μ := by
    rw [← hmap, integral_map hΦ_meas.aemeasurable hf.aestronglyMeasurable]
  let E : Set (∀ i, α i) := {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const (hf.sub_const _)
  have hpre_E : {ω | ∫ ω', f (Φ ω') ∂P + t ≤ f (Φ ω)} = Φ ⁻¹' E := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_ofPred_eq, hI]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmeas_E : P.real {ω | ∫ ω', f (Φ ω') ∂P + t ≤ f (Φ ω)} = (Measure.pi μ).real E := by
    rw [hpre_E, ← hmap, Measure.real_def, Measure.real_def, Measure.map_apply hΦ_meas hE_meas]
  have hmeas_Γ : P.real {ω | Φ ω ∉ Γ} = (Measure.pi μ).real Γᶜ := by
    change P.real (Φ ⁻¹' Γᶜ) = _
    rw [← hmap, Measure.real_def, Measure.real_def, Measure.map_apply hΦ_meas hΓ.compl]
  rw [hmeas_E, hmeas_Γ]
  exact hbd.measureReal_sub_integral_ge_le μ hf hΓ hcd hγ ht

/-- **Warnke's typical bounded differences inequality (two-sided tail) for independent random
variables.** -/
theorem iIndepFun.measureReal_abs_sub_integral_ge_le_of_typical_bounded_differences
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ∀ i, Ω → α i} (hindep : iIndepFun W P) (hW_meas : ∀ i, Measurable (W i))
    {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {Γ : Set (∀ i, α i)} (hΓ : MeasurableSet Γ) {c d : ι → ℝ}
    (hbd : HasTypicalBoundedDifferences f Γ c d) (hcd : ∀ i, c i ≤ d i)
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |f (fun i ↦ W i ω) - ∫ ω', f (fun i ↦ W i ω') ∂P|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +
        2 * P.real {ω | (fun i ↦ W i ω) ∉ Γ} * ∑ i, (γ i)⁻¹ := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Φ : Ω → ∀ i, α i := fun ω i ↦ W i ω
  have hΦ_meas : Measurable Φ := Measurable.of_eval hW_meas
  let μ : ∀ i, Measure (α i) := fun i ↦ P.map (W i)
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hW_meas i).aemeasurable).mpr inferInstance
  have hmap : P.map Φ = Measure.pi μ :=
    hindep.map_fun_eq_pi_map fun i ↦ (hW_meas i).aemeasurable
  have hI : ∫ ω', f (Φ ω') ∂P = ∫ x, f x ∂Measure.pi μ := by
    rw [← hmap, integral_map hΦ_meas.aemeasurable hf.aestronglyMeasurable]
  let E : Set (∀ i, α i) := {x | t ≤ |f x - ∫ y, f y ∂Measure.pi μ|}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hf.sub_const _))
  have hpre_E : {ω | t ≤ |f (Φ ω) - ∫ ω', f (Φ ω') ∂P|} = Φ ⁻¹' E := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_ofPred_eq, hI]
  have hmeas_E : P.real {ω | t ≤ |f (Φ ω) - ∫ ω', f (Φ ω') ∂P|} = (Measure.pi μ).real E := by
    rw [hpre_E, ← hmap, Measure.real_def, Measure.real_def, Measure.map_apply hΦ_meas hE_meas]
  have hmeas_Γ : P.real {ω | Φ ω ∉ Γ} = (Measure.pi μ).real Γᶜ := by
    change P.real (Φ ⁻¹' Γᶜ) = _
    rw [← hmap, Measure.real_def, Measure.real_def, Measure.map_apply hΦ_meas hΓ.compl]
  rw [hmeas_E, hmeas_Γ]
  exact hbd.measureReal_abs_sub_integral_ge_le μ hf hΓ hcd hγ ht

end IndepFun

/-! ### 4. Sharpness Counterexamples -/

section Sharpness

private lemma fairBernoulli_finOne_integral :
    ∫ y, (fun x : Fin 1 → Bool ↦ if x 0 then (1 : ℝ) else 0) y
      ∂Measure.pi (fun _ : Fin 1 ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) = 1 / 2 := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let ν : Measure Bool := bernoulliMeasure true false p
  let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
  have mp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Bool)
      (Measure.pi fun _ : Fin 1 ↦ ν) ν := measurePreserving_funUnique ν (Fin 1)
  have h_eq : (fun x : Fin 1 → Bool ↦ if x 0 then (1 : ℝ) else 0) =
      fun x ↦ φ (MeasurableEquiv.funUnique (Fin 1) Bool x) := rfl
  rw [h_eq, mp.integral_comp', integral_bernoulliMeasure]
  norm_num [φ, p]

/-- **Sharpness of `0 ≤ t` in Warnke's typical bounded differences inequality.** On `Fin 1 → Bool`
with fair Bernoulli measure `p = 1 / 2`, `Γ = Set.univ`, `c = d = fun _ ↦ 1`, `γ = fun _ ↦ 1`,
and `t = -2 < 0`, the tail event has probability `1`, strictly exceeding `exp (-2) + 0`. -/
theorem exists_counterexample_typical_bounded_differences_neg_shift :
    ∃ (μ : Fin 1 → Measure Bool) (f : (Fin 1 → Bool) → ℝ) (Γ : Set (Fin 1 → Bool))
      (c d γ : Fin 1 → ℝ) (t : ℝ),
      (∀ i, IsProbabilityMeasure (μ i)) ∧ Measurable f ∧ MeasurableSet Γ ∧
      HasTypicalBoundedDifferences f Γ c d ∧ (∀ i, c i ≤ d i) ∧ (∀ i, 0 < γ i) ∧ t < 0 ∧
      Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +
        (Measure.pi μ).real Γᶜ * ∑ i, (γ i)⁻¹ <
        (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let ν : Measure Bool := bernoulliMeasure true false p
  let μ : Fin 1 → Measure Bool := fun _ ↦ ν
  let f : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 then 1 else 0
  have hf_meas : Measurable f :=
    (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp (measurable_pi_apply 0)
  have hbd : HasTypicalBoundedDifferences f Set.univ (fun _ ↦ 1) (fun _ ↦ 1) := by
    intro i x x' _; simp only [Set.mem_univ, ↓reduceIte, f]
    cases (x 0) <;> cases (x' 0) <;> norm_num
  have hset : {x : Fin 1 → Bool | (-2 : ℝ) ≤ f x - ∫ y, f y ∂Measure.pi μ} = Set.univ := by
    ext x; rw [Set.mem_ofPred_eq, fairBernoulli_finOne_integral]
    simp only [Set.mem_univ, iff_true, f]; cases (x 0) <;> norm_num
  refine ⟨μ, f, Set.univ, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, -2,
    fun _ ↦ inferInstanceAs (IsProbabilityMeasure ν), hf_meas, MeasurableSet.univ,
    hbd, fun _ ↦ le_rfl, fun _ ↦ zero_lt_one, by norm_num, ?_⟩
  rw [hset]
  simp only [Set.compl_univ, measureReal_empty, zero_mul, add_zero, probReal_univ,
    Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, sub_self,
    mul_zero, one_pow, mul_one]
  norm_num

/-- **Sharpness of `∀ i, c i ≤ d i` in Warnke's typical bounded differences inequality.** On
`Fin 1 → Bool` with fair Bernoulli measure `p = 1 / 2`, `Γ = Set.univ`, `c = fun _ ↦ 1`,
`d = fun _ ↦ 0` (`0 ≤ d 0 < c 0`), `γ = fun _ ↦ 99 / 100 > 0`, and `t = 1 / 2 > 0`, the effective
denominator is `2 * (1 / 100) ^ 2 > 0` while the upper tail has probability
`1 / 2 > exp (-1250) + 0`. -/
theorem exists_counterexample_typical_bounded_differences_bad_lt_good :
    ∃ (μ : Fin 1 → Measure Bool) (f : (Fin 1 → Bool) → ℝ) (Γ : Set (Fin 1 → Bool))
      (c d γ : Fin 1 → ℝ) (t : ℝ),
      (∀ i, IsProbabilityMeasure (μ i)) ∧ Measurable f ∧ MeasurableSet Γ ∧
      HasTypicalBoundedDifferences f Γ c d ∧ (∀ i, 0 ≤ d i) ∧ (∃ i, d i < c i) ∧
      (∀ i, 0 < γ i) ∧ 0 < t ∧
      0 < 2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2 ∧
      Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +
        (Measure.pi μ).real Γᶜ * ∑ i, (γ i)⁻¹ <
        (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let ν : Measure Bool := bernoulliMeasure true false p
  let μ : Fin 1 → Measure Bool := fun _ ↦ ν
  let f : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 then 1 else 0
  have hf_meas : Measurable f :=
    (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp (measurable_pi_apply 0)
  have hbd : HasTypicalBoundedDifferences f Set.univ (fun _ ↦ 1) (fun _ ↦ 0) := by
    intro i x x' _; simp only [Set.mem_univ, ↓reduceIte, f]
    cases (x 0) <;> cases (x' 0) <;> norm_num
  have mp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Bool) (Measure.pi μ) ν :=
    measurePreserving_funUnique ν (Fin 1)
  have hset : {x : Fin 1 → Bool | (1 / 2 : ℝ) ≤ f x - ∫ y, f y ∂Measure.pi μ} =
      (MeasurableEquiv.funUnique (Fin 1) Bool) ⁻¹' {true} := by
    ext x; rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      fairBernoulli_finOne_integral]
    change (1 / 2 : ℝ) ≤ (if x 0 then 1 else 0) - 1 / 2 ↔ x 0 = true
    cases (x 0) <;> norm_num
  have hmeas : (Measure.pi μ).real {x | (1 / 2 : ℝ) ≤ f x - ∫ y, f y ∂Measure.pi μ} = 1 / 2 := by
    rw [hset, mp.measureReal_preimage (MeasurableSet.singleton true).nullMeasurableSet]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl
      Bool.false_ne_true
  refine ⟨μ, f, Set.univ, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 99 / 100, 1 / 2,
    fun _ ↦ inferInstanceAs (IsProbabilityMeasure ν), hf_meas, MeasurableSet.univ,
    hbd, fun _ ↦ le_rfl, ⟨0, by norm_num⟩, fun _ ↦ by norm_num, by norm_num, ?_, ?_⟩
  · simp; norm_num
  · rw [hmeas]
    simp only [Set.compl_univ, measureReal_empty, zero_mul, add_zero, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [show -((1 / 2 : ℝ) ^ 2) / (2 * (1 + 99 / 100 * (0 - 1)) ^ 2) = -1250 by norm_num,
      Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1250 : ℝ)]

end Sharpness

end ProbabilityTheory
