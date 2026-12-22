module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian

import TauCeti.Algebra.Order.BigOperators.BoundedDifferences
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Concentration.SubgaussianTail
import TauCeti.Probability.McDiarmid.Basic
import TauCeti.Probability.Moments.Azuma

/-!
# Bounded Differences and McDiarmid's Inequality on Heterogeneous Products

This module develops coordinatewise bounded-differences calculus, the heterogeneous
Efron–Stein–Popoviciu variance bound, and McDiarmid's exponential concentration inequality for
real-valued observables on finite dependent products `∀ i : ι, α i` equipped with heterogeneous
product probability measures `Measure.pi μ`.

Unlike homogeneous product formulations on `ι → β` with a single marginal measure `ν`, the
coordinates here take values in distinct measurable spaces `α i` with distinct independent laws
`μ i` (such as mixed discrete–continuous covariates or non-identically distributed coordinates),
and `[DecidableEq ι]` is omitted from `ProbabilityTheory.HasBoundedDifferences` and all main
variance and concentration theorems whose statements do not mention `Function.update`.

1. **Coordinatewise bounded-differences predicate (`ProbabilityTheory.HasBoundedDifferences`)**:
   definitional and `@[simp, grind =]` characterizations, single-coordinate `Function.update`
   equivalence, and equivalence transport along `Equiv.piCongrLeft` and
   `MeasurableEquiv.piCongrLeft`.
2. **Algebraic closure, global oscillation, and Popoviciu–Efron–Stein variance bound**:
   nonnegativity of coordinate constants on nonempty products, global oscillation bound
   `|f x - f x'| ≤ ∑ i, c i` (bridging to `TauCeti.abs_sub_le_of_bounded_differences`), closure
   under constants, shifts, negation, scalar multiplication, addition, subtraction, monotonicity,
   separable coordinate sums, pseudometric diameter criteria, coordinate marginalization, `Lᵖ`
   membership for all `p : ℝ≥0∞`, and the variance bound
   `Var[f; Measure.pi μ] ≤ (1 / 4) * ∑ i, c i ^ 2`.
3. **Heterogeneous McDiarmid sub-Gaussian MGF and tail bounds**:
   centered sub-Gaussian MGF bound with variance proxy `∑ i, (c i).toNNReal ^ 2 / 4` proved by
   coordinate peeling along `MeasurableEquiv.piFinSuccAbove` and `TauCeti.integral_pi_succ`,
   explicit MGF bound `exp ((t ^ 2 / 8) * ∑ i, c i ^ 2)`, one-sided and two-sided McDiarmid
   deviation tails, shifted-center concentration, and zero-oscillation degeneracy.
4. **Domain-authentic witnesses on `[Nontrivial]` carriers**:
   a genuine heterogeneous dependent product on `Fin 2` with `BoolRealCoord 0 = Bool` and
   `BoolRealCoord 1 = ℝ` carrying Bernoulli and Gaussian marginals, alongside an unbounded linear
   coordinate projection on `Fin 2 → ℝ` failing `HasBoundedDifferences` for every constant tuple.

## Main declarations

* `ProbabilityTheory.HasBoundedDifferences`,
  `ProbabilityTheory.hasBoundedDifferences_iff`,
  `ProbabilityTheory.hasBoundedDifferences_iff_update`,
  `ProbabilityTheory.hasBoundedDifferences_comp_piCongrLeft_iff`,
  `ProbabilityTheory.hasBoundedDifferences_comp_measurableEquiv_piCongrLeft_iff`
* `ProbabilityTheory.HasBoundedDifferences.nonneg`,
  `ProbabilityTheory.HasBoundedDifferences.abs_sub_le_sum`,
  `ProbabilityTheory.HasBoundedDifferences.abs_le_sum_add_abs`,
  `ProbabilityTheory.HasBoundedDifferences.of_dist_le`,
  `ProbabilityTheory.hasBoundedDifferences_sum_coord`,
  `ProbabilityTheory.HasBoundedDifferences.integral_update`,
  `ProbabilityTheory.HasBoundedDifferences.memLp`,
  `ProbabilityTheory.HasBoundedDifferences.integrable`
* `ProbabilityTheory.variance_le_sq_of_abs_sub_le`,
  `ProbabilityTheory.HasBoundedDifferences.variance_le`,
  `ProbabilityTheory.HasBoundedDifferences.variance_le_sum_div_four`
* `ProbabilityTheory.HasBoundedDifferences.hasSubgaussianMGF_sub_integral`,
  `ProbabilityTheory.HasBoundedDifferences.integral_exp_mul_sub_integral_le`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_sub_integral_ge_le`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_sub_integral_le_neg_le`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_abs_sub_integral_ge_le`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_abs_sub_ge_le_of_abs_integral_sub_le`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_abs_sub_integral_ge_eq_zero`
* `ProbabilityTheory.BoolRealCoord`,
  `ProbabilityTheory.boolRealMeasure`,
  `ProbabilityTheory.boolSinObservable`,
  `ProbabilityTheory.hasBoundedDifferences_boolSinObservable`,
  `ProbabilityTheory.measureReal_abs_boolSinObservable_sub_integral_ge_le`,
  `ProbabilityTheory.not_hasBoundedDifferences_eval_finTwo`,
  `ProbabilityTheory.exists_not_hasBoundedDifferences`

## References

* W. T. Gowers, O. Janzer, *Improved bounds for the Erdős-Rogers function*, arXiv:1804.11302
  (2020) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Coordinatewise Bounded Differences and Equivalence Transport -/

section Defs

variable {ι : Type*} {α : ι → Type*}

/-- A real-valued function `f` on a dependent product `∀ i, α i` has **bounded differences** with
coordinate constants `c : ι → ℝ` if varying the `i`-th coordinate while keeping all other
coordinates `j ≠ i` fixed changes `f` by at most `c i`. -/
def HasBoundedDifferences (f : (∀ i, α i) → ℝ) (c : ι → ℝ) : Prop :=
  ∀ (i : ι) (x x' : ∀ j, α j), (∀ j, j ≠ i → x j = x' j) → |f x - f x'| ≤ c i

/-- Unfolding characterization of `HasBoundedDifferences`. -/
@[simp, grind =]
theorem hasBoundedDifferences_iff {f : (∀ i, α i) → ℝ} {c : ι → ℝ} :
    HasBoundedDifferences f c ↔
      ∀ (i : ι) (x x' : ∀ j, α j), (∀ j, j ≠ i → x j = x' j) → |f x - f x'| ≤ c i :=
  Iff.rfl

/-- Characterization of `HasBoundedDifferences` via single-coordinate updates `Function.update`. -/
theorem hasBoundedDifferences_iff_update [DecidableEq ι] {f : (∀ i, α i) → ℝ} {c : ι → ℝ} :
    HasBoundedDifferences f c ↔
      ∀ (i : ι) (x : ∀ j, α j) (y : α i), |f (Function.update x i y) - f x| ≤ c i := by
  refine ⟨fun hf i x y ↦ hf i (Function.update x i y) x fun j hj ↦ Function.update_of_ne hj y x,
    fun h i x x' hxx' ↦ ?_⟩
  have hx' : x' = Function.update x i (x' i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · rw [Function.update_of_ne hj]
      exact (hxx' j hj).symm
  rw [hx', abs_sub_comm]
  exact h i x (x' i)

/-- If `f` has bounded differences with constants `c` and `e : κ ≃ ι` reindexes coordinates, then
`f ∘ Equiv.piCongrLeft α e` has bounded differences with constants `c ∘ e`. -/
theorem HasBoundedDifferences.comp_piCongrLeft {κ : Type*} (e : κ ≃ ι)
    {f : (∀ i, α i) → ℝ} {c : ι → ℝ} (hf : HasBoundedDifferences f c) :
    HasBoundedDifferences (fun y : ∀ k, α (e k) ↦ f (Equiv.piCongrLeft α e y))
      (fun k ↦ c (e k)) := by
  intro k y y' hyy'
  refine hf (e k) (Equiv.piCongrLeft α e y) (Equiv.piCongrLeft α e y') fun j hj ↦ ?_
  obtain ⟨l, rfl⟩ := e.surjective j
  have hlk : l ≠ k := fun h ↦ hj (congrArg e h)
  simpa only [Equiv.piCongrLeft_apply_apply] using hyy' l hlk

/-- Reindexing coordinates along a bijection `e : κ ≃ ι` via `Equiv.piCongrLeft` preserves
`HasBoundedDifferences` if and only if the original function satisfies it. -/
theorem hasBoundedDifferences_comp_piCongrLeft_iff {κ : Type*} (e : κ ≃ ι)
    {f : (∀ i, α i) → ℝ} {c : ι → ℝ} :
    HasBoundedDifferences (fun y : ∀ k, α (e k) ↦ f (Equiv.piCongrLeft α e y))
        (fun k ↦ c (e k)) ↔
      HasBoundedDifferences f c := by
  refine ⟨fun h i x x' hxx' ↦ ?_, fun h ↦ h.comp_piCongrLeft e⟩
  let φ := Equiv.piCongrLeft α e
  obtain ⟨k, rfl⟩ := e.surjective i
  have step := h k (φ.symm x) (φ.symm x') fun l hlk ↦ by
    simp only [φ, Equiv.piCongrLeft_symm_apply]
    exact hxx' (e l) fun heq ↦ hlk (e.injective heq)
  simpa only [φ, Equiv.apply_symm_apply] using step

/-- Reindexing coordinates along `MeasurableEquiv.piCongrLeft` preserves `HasBoundedDifferences`. -/
theorem HasBoundedDifferences.comp_measurableEquiv_piCongrLeft {κ : Type*}
    [∀ i, MeasurableSpace (α i)] (e : κ ≃ ι) {f : (∀ i, α i) → ℝ} {c : ι → ℝ}
    (hf : HasBoundedDifferences f c) :
    HasBoundedDifferences (fun y : ∀ k, α (e k) ↦ f (MeasurableEquiv.piCongrLeft α e y))
      (fun k ↦ c (e k)) :=
  hf.comp_piCongrLeft e

/-- Equivalence characterization of `HasBoundedDifferences` under `MeasurableEquiv.piCongrLeft`. -/
theorem hasBoundedDifferences_comp_measurableEquiv_piCongrLeft_iff {κ : Type*}
    [∀ i, MeasurableSpace (α i)] (e : κ ≃ ι) {f : (∀ i, α i) → ℝ} {c : ι → ℝ} :
    HasBoundedDifferences (fun y : ∀ k, α (e k) ↦ f (MeasurableEquiv.piCongrLeft α e y))
        (fun k ↦ c (e k)) ↔
      HasBoundedDifferences f c :=
  hasBoundedDifferences_comp_piCongrLeft_iff e

end Defs

/-! ### 2. Algebraic Closure, Global Oscillation, and Efron–Stein–Popoviciu Variance Bound -/

section Calculus

variable {ι : Type*} {α : ι → Type*}

/-- On a nonempty dependent product `∀ i, α i`, every bounded-difference constant `c i` is
nonnegative. -/
theorem HasBoundedDifferences.nonneg [Nonempty (∀ i, α i)] {f : (∀ i, α i) → ℝ} {c : ι → ℝ}
    (hf : HasBoundedDifferences f c) (i : ι) : 0 ≤ c i := by
  let x₀ : ∀ j, α j := Classical.arbitrary (∀ j, α j)
  simpa using hf i x₀ x₀ fun _ _ ↦ rfl

/-- Any constant function on `∀ i, α i` has bounded differences with zero constants. -/
theorem hasBoundedDifferences_const (a : ℝ) :
    HasBoundedDifferences (fun _ : ∀ i, α i ↦ a) 0 :=
  fun _ _ _ _ ↦ by simp

/-- Monotonicity of `HasBoundedDifferences` in the coordinate bounds: if `c i ≤ d i` for every `i`,
then bounded differences with constants `c` implies bounded differences with constants `d`. -/
theorem HasBoundedDifferences.mono {f : (∀ i, α i) → ℝ} {c d : ι → ℝ}
    (hf : HasBoundedDifferences f c) (hcd : ∀ i, c i ≤ d i) :
    HasBoundedDifferences f d :=
  fun i x x' hxx' ↦ (hf i x x' hxx').trans (hcd i)

/-- Adding a constant on the right preserves `HasBoundedDifferences` with the same constants. -/
theorem HasBoundedDifferences.add_const {f : (∀ i, α i) → ℝ} {c : ι → ℝ}
    (hf : HasBoundedDifferences f c) (a : ℝ) :
    HasBoundedDifferences (fun x ↦ f x + a) c := by
  intro i x x' hxx'
  simpa only [add_sub_add_right_eq_sub] using hf i x x' hxx'

/-- Adding a constant on the left preserves `HasBoundedDifferences` with the same constants. -/
theorem HasBoundedDifferences.const_add {f : (∀ i, α i) → ℝ} {c : ι → ℝ}
    (hf : HasBoundedDifferences f c) (a : ℝ) :
    HasBoundedDifferences (fun x ↦ a + f x) c := by
  simpa only [add_comm a] using hf.add_const a

/-- Subtracting a constant preserves `HasBoundedDifferences` with the same constants. -/
theorem HasBoundedDifferences.sub_const {f : (∀ i, α i) → ℝ} {c : ι → ℝ}
    (hf : HasBoundedDifferences f c) (a : ℝ) :
    HasBoundedDifferences (fun x ↦ f x - a) c := by
  simpa only [sub_eq_add_neg] using hf.add_const (-a)

/-- Negating an observable preserves `HasBoundedDifferences` with the same constants. -/
theorem HasBoundedDifferences.neg {f : (∀ i, α i) → ℝ} {c : ι → ℝ}
    (hf : HasBoundedDifferences f c) :
    HasBoundedDifferences (fun x ↦ -f x) c := by
  intro i x x' hxx'
  rw [neg_sub_neg, abs_sub_comm]
  exact hf i x x' hxx'

/-- Multiplying an observable by a real scalar `a` scales its bounded-difference constants by
`|a|`. -/
theorem HasBoundedDifferences.const_mul {f : (∀ i, α i) → ℝ} {c : ι → ℝ}
    (hf : HasBoundedDifferences f c) (a : ℝ) :
    HasBoundedDifferences (fun x ↦ a * f x) (fun i ↦ |a| * c i) := by
  intro i x x' hxx'
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hf i x x' hxx') (abs_nonneg a)

/-- Adding two bounded-differences functions adds their coordinate constants. -/
theorem HasBoundedDifferences.add {f g : (∀ i, α i) → ℝ} {c d : ι → ℝ}
    (hf : HasBoundedDifferences f c) (hg : HasBoundedDifferences g d) :
    HasBoundedDifferences (fun x ↦ f x + g x) (fun i ↦ c i + d i) := by
  intro i x x' hxx'
  have hsplit : f x + g x - (f x' + g x') = (f x - f x') + (g x - g x') := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add (hf i x x' hxx') (hg i x x' hxx'))

/-- Subtracting two bounded-differences functions adds their coordinate constants. -/
theorem HasBoundedDifferences.sub {f g : (∀ i, α i) → ℝ} {c d : ι → ℝ}
    (hf : HasBoundedDifferences f c) (hg : HasBoundedDifferences g d) :
    HasBoundedDifferences (fun x ↦ f x - g x) (fun i ↦ c i + d i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- **Global oscillation bound on finite products.** If `f` has bounded differences with constants
`c` on a finite index type `ι`, then `|f x - f x'| ≤ ∑ i, c i` for all configurations `x, x'`. -/
theorem HasBoundedDifferences.abs_sub_le_sum [Fintype ι] {f : (∀ i, α i) → ℝ} {c : ι → ℝ}
    (hf : HasBoundedDifferences f c) (x x' : ∀ i, α i) :
    |f x - f x'| ≤ ∑ i, c i :=
  TauCeti.abs_sub_le_of_bounded_differences c f hf x x'

/-- Global pointwise magnitude bound for a bounded-differences function relative to any base
configuration `x₀`: `|f x| ≤ (∑ i, c i) + |f x₀|`. -/
theorem HasBoundedDifferences.abs_le_sum_add_abs [Fintype ι] {f : (∀ i, α i) → ℝ} {c : ι → ℝ}
    (hf : HasBoundedDifferences f c) (x₀ x : ∀ i, α i) :
    |f x| ≤ (∑ i, c i) + |f x₀| := by
  have h1 := hf.abs_sub_le_sum x x₀
  calc
    |f x| = |(f x - f x₀) + f x₀| := by ring_nf
    _ ≤ |f x - f x₀| + |f x₀| := abs_add_le _ _
    _ ≤ (∑ i, c i) + |f x₀| := by linarith

/-- A separable coordinate sum `x ↦ ∑ i, g i (x i)` on a finite product has bounded differences
with constants `c` whenever each coordinate summand `g i` has oscillation at most `c i`. -/
theorem hasBoundedDifferences_sum_coord [Fintype ι] {g : ∀ i, α i → ℝ} {c : ι → ℝ}
    (hg : ∀ i (y y' : α i), |g i y - g i y'| ≤ c i) :
    HasBoundedDifferences (fun x : ∀ i, α i ↦ ∑ i, g i (x i)) c := by
  classical
  intro i x x' hxx'
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · exact hg i (x i) (x' i)
  · intro j _ hji
    rw [hxx' j hji, sub_self]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **Pseudometric diameter criterion for bounded differences.** If each coordinate space `α i`
is a pseudometric space of diameter at most `D i` and `f` is coordinatewise `L i`-Lipschitz in the
`ℓ¹`-sum sense `|f x - f x'| ≤ ∑ i, L i * dist (x i) (x' i)` with `0 ≤ L i`, then `f` has bounded
differences with constants `fun i ↦ L i * D i`. -/
theorem HasBoundedDifferences.of_dist_le [Fintype ι] [∀ i, PseudoMetricSpace (α i)]
    {f : (∀ i, α i) → ℝ} {L D : ι → ℝ} (hL : ∀ i, 0 ≤ L i)
    (hD : ∀ i (y y' : α i), dist y y' ≤ D i)
    (hlip : ∀ x x' : ∀ i, α i, |f x - f x'| ≤ ∑ i, L i * dist (x i) (x' i)) :
    HasBoundedDifferences f (fun i ↦ L i * D i) := by
  classical
  intro i x x' hxx'
  calc
    |f x - f x'| ≤ ∑ j, L j * dist (x j) (x' j) := hlip x x'
    _ = L i * dist (x i) (x' i) := by
        refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
        rw [hxx' j hji, dist_self, mul_zero]
    _ ≤ L i * D i := mul_le_mul_of_nonneg_left (hD i (x i) (x' i)) (hL i)

end Calculus

section VarianceBound

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- **Popoviciu's oscillation variance inequality.** Any almost everywhere measurable real random
variable `g` on a probability space `(β, ν)` whose global pairwise oscillation satisfies
`|g y - g y'| ≤ C` has variance at most `(C / 2) ^ 2`. -/
theorem variance_le_sq_of_abs_sub_le {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] {g : β → ℝ} (hg : AEMeasurable g ν) {C : ℝ}
    (hosc : ∀ y y', |g y - g y'| ≤ C) :
    Var[g; ν] ≤ (C / 2) ^ 2 := by
  have : Nonempty β := nonempty_of_isProbabilityMeasure ν
  set m : ℝ := sInf (Set.range g)
  have hbdd : BddBelow (Set.range g) := by
    refine ⟨g (Classical.arbitrary β) - C, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h0 := hosc (Classical.arbitrary β) y
    rw [abs_sub_le_iff] at h0
    linarith [h0.1]
  have hmem : ∀ y, g y ∈ Set.Icc m (m + C) := by
    intro y
    refine ⟨csInf_le hbdd ⟨y, rfl⟩, ?_⟩
    have hle : m ≥ g y - C := by
      apply le_csInf (Set.range_nonempty g)
      rintro _ ⟨y', rfl⟩
      have h0 := hosc y y'
      rw [abs_sub_le_iff] at h0
      linarith [h0.1]
    linarith
  simpa only [add_sub_cancel_left] using variance_le_sq_of_bounded (ae_of_all ν hmem) hg

/-- A measurable bounded-differences observable on a finite product of probability spaces belongs to
`Lᵖ(Measure.pi μ)` for every exponent `p : ℝ≥0∞` (including `p = ∞`). -/
theorem HasBoundedDifferences.memLp (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    (p : ℝ≥0∞) :
    MemLp f p (Measure.pi μ) := by
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  let x₀ : ∀ i, α i := fun i ↦ Classical.choice (hne i)
  refine MemLp.of_bound hf.aestronglyMeasurable ((∑ i, c i) + |f x₀|)
    (ae_of_all _ fun x ↦ ?_)
  simpa only [Real.norm_eq_abs] using hbd.abs_le_sum_add_abs x₀ x

/-- A measurable bounded-differences observable on a finite product of probability spaces is
integrable under `Measure.pi μ`. -/
theorem HasBoundedDifferences.integrable (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c) :
    Integrable f (Measure.pi μ) :=
  memLp_one_iff_integrable.mp (hbd.memLp μ hf 1)

omit [Fintype ι] in
/-- Averaging a measurable bounded-differences observable over one probability coordinate `k` via
`Function.update` preserves `HasBoundedDifferences` with the same coordinate constants. -/
theorem HasBoundedDifferences.integral_update [Finite ι] [DecidableEq ι] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ}
    (hbd : HasBoundedDifferences f c) (k : ι) :
    HasBoundedDifferences (fun x ↦ ∫ y, f (Function.update x k y) ∂μ k) c := by
  have : Fintype ι := Fintype.ofFinite ι
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  let x₀ : ∀ i, α i := fun i ↦ Classical.choice (hne i)
  have hslice_int (x : ∀ i, α i) : Integrable (fun y ↦ f (Function.update x k y)) (μ k) := by
    refine (integrable_const ((∑ i, c i) + |f x₀|)).mono'
      (hf.comp (measurable_update x)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    simpa only [Real.norm_eq_abs] using hbd.abs_le_sum_add_abs x₀ (Function.update x k y)
  intro i x x' hxx'
  by_cases hik : i = k
  · subst hik
    have heq : ∀ y : α i, Function.update x i y = Function.update x' i y := fun y ↦ by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Function.update_of_ne hj, hxx' j hj]
    simp_rw [heq, sub_self, abs_zero]
    have : Nonempty (∀ j, α j) := ⟨x₀⟩
    exact hbd.nonneg i
  · rw [← integral_sub (hslice_int x) (hslice_int x')]
    have hpt (y : α k) :
        |f (Function.update x k y) - f (Function.update x' k y)| ≤ c i := by
      refine hbd i _ _ fun j hj ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        simp
      · simp [Function.update_of_ne hjk, hxx' j hj]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const
        (ae_of_all (μ k) fun y ↦ (Real.norm_eq_abs _).trans_le (hpt y))

/-- **Heterogeneous Efron–Stein–Popoviciu variance bound.** For a measurable bounded-differences
observable `f` on a finite product of probability spaces `(α i, μ i)`,
`Var[f; Measure.pi μ] ≤ (1 / 4) * ∑ i, c i ^ 2`. -/
theorem HasBoundedDifferences.variance_le (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ}
    (hbd : HasBoundedDifferences f c) :
    Var[f; Measure.pi μ] ≤ (1 / 4 : ℝ) * ∑ i, c i ^ 2 := by
  classical
  have hslice_meas (i : ι) (x : ∀ j, α j) :
      Measurable (fun y : α i ↦ f (Function.update x i y)) :=
    hf.comp (measurable_update x)
  have hslice_osc (i : ι) (x : ∀ j, α j) (y y' : α i) :
      |f (Function.update x i y) - f (Function.update x i y')| ≤ c i :=
    hbd i _ _ fun j hj ↦ by simp [Function.update_of_ne hj]
  have hev : evariance f (Measure.pi μ) ≤ ENNReal.ofReal ((1 / 4 : ℝ) * ∑ i, c i ^ 2) := by
    calc
      evariance f (Measure.pi μ)
        ≤ ∑ i, ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ :=
          TauCeti.Probability.efronStein μ hf (hbd.memLp μ hf 2)
      _ ≤ ∑ i, ∫⁻ _ : ∀ j, α j, ENNReal.ofReal ((c i / 2) ^ 2) ∂Measure.pi μ := by
          refine Finset.sum_le_sum fun i _ ↦ lintegral_mono fun x ↦ ?_
          have hslice_lp : MemLp (fun y : α i ↦ f (Function.update x i y)) 2 (μ i) :=
            MemLp.of_bound (hslice_meas i x).aestronglyMeasurable ((∑ j, c j) + |f x|)
              (ae_of_all _ fun y ↦ by
                simpa only [Real.norm_eq_abs] using
                  hbd.abs_le_sum_add_abs x (Function.update x i y))
          rw [← ofReal_variance hslice_lp]
          exact ENNReal.ofReal_le_ofReal
            (variance_le_sq_of_abs_sub_le (μ i) (hslice_meas i x).aemeasurable (hslice_osc i x))
      _ = ∑ i, ENNReal.ofReal ((c i / 2) ^ 2) := by simp
      _ = ENNReal.ofReal (∑ i, (c i / 2) ^ 2) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _).symm
      _ = ENNReal.ofReal ((1 / 4 : ℝ) * ∑ i, c i ^ 2) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  rw [variance]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hev

/-- Equivalent `(c i / 2) ^ 2` summation form of the Efron–Stein–Popoviciu variance bound on a
finite heterogeneous product. -/
theorem HasBoundedDifferences.variance_le_sum_div_four (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ}
    (hbd : HasBoundedDifferences f c) :
    Var[f; Measure.pi μ] ≤ ∑ i, (c i / 2) ^ 2 := by
  refine (hbd.variance_le μ hf).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end VarianceBound

/-! ### 3. McDiarmid's Inequality on Heterogeneous Dependent Products -/

section McDiarmid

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

private lemma integrable_exp_mul_sub_of_hasBoundedDifferences {ι : Type*} [Finite ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [Nonempty (∀ i, α i)]
    {ν : Measure (∀ i, α i)} [IsFiniteMeasure ν] {f : (∀ i, α i) → ℝ} (hf : AEMeasurable f ν)
    {c : ι → ℝ} (hbd : HasBoundedDifferences f c) (I t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * (f x - I))) ν := by
  have : Fintype ι := Fintype.ofFinite ι
  let x₀ : ∀ i, α i := Classical.arbitrary (∀ i, α i)
  set K : ℝ := (∑ i, c i) + |f x₀| + |I|
  refine integrable_exp_mul_of_mem_Icc (a := -K) (b := K) (hf.sub_const I)
    (ae_of_all _ fun x ↦ abs_le.mp ((abs_sub (f x) I).trans ?_))
  linarith [hbd.abs_le_sum_add_abs x₀ x]

private lemma integral_exp_mul_centered_le_pi_fin_succ {n : ℕ}
    {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : Fin (n + 1) → ℝ}
    (hbd : HasBoundedDifferences f c) (t : ℝ)
    (ih : ∀ {g : (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ}, Measurable g →
      HasBoundedDifferences g (fun j ↦ c (Fin.succAbove 0 j)) →
      ∫ w, Real.exp (t * (g w - ∫ w', g w' ∂Measure.pi (fun j ↦ μ (Fin.succAbove 0 j))))
          ∂Measure.pi (fun j ↦ μ (Fin.succAbove 0 j))
        ≤ Real.exp ((∑ j : Fin n, (c (Fin.succAbove 0 j) / 2) ^ 2) * t ^ 2 / 2)) :
    ∫ x, Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi μ)) ∂Measure.pi μ
      ≤ Real.exp ((∑ i : Fin (n + 1), (c i / 2) ^ 2) * t ^ 2 / 2) := by
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  have : Nonempty (∀ i, α i) := ⟨fun i ↦ Classical.choice (hne i)⟩
  have : Nonempty (∀ j : Fin n, α (Fin.succAbove 0 j)) :=
    ⟨fun j ↦ Classical.choice (hne (Fin.succAbove 0 j))⟩
  set e := MeasurableEquiv.piFinSuccAbove α 0
  set μ' : ∀ j : Fin n, Measure (α (Fin.succAbove 0 j)) := fun j ↦ μ (Fin.succAbove 0 j)
  set π' := Measure.pi μ'
  set I : ℝ := ∫ x', f x' ∂Measure.pi μ with hI_def
  let x₀ : ∀ i, α i := Classical.arbitrary (∀ i, α i)
  set M : ℝ := (∑ i, c i) + |f x₀|
  have hMf : ∀ x, |f x| ≤ M := fun x ↦ hbd.abs_le_sum_add_abs x₀ x
  have hf_prod_meas : Measurable (fun p : α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j)) ↦
      f (e.symm p)) := hf.comp e.symm.measurable
  have hf_prod_int : Integrable (fun p ↦ f (e.symm p)) ((μ 0).prod π') :=
    TauCeti.integrable_pi_succ μ (hbd.integrable μ hf)
  have hsec_meas : ∀ w : ∀ j : Fin n, α (Fin.succAbove 0 j),
      Measurable (fun a : α 0 ↦ f (e.symm (a, w))) := fun w ↦
    hf_prod_meas.comp (measurable_id.prodMk measurable_const)
  have hsec_int : ∀ w : ∀ j : Fin n, α (Fin.succAbove 0 j),
      Integrable (fun a : α 0 ↦ f (e.symm (a, w))) (μ 0) := fun w ↦
    (integrable_const M).mono' (hsec_meas w).aestronglyMeasurable
      (ae_of_all _ fun a ↦ by simpa only [Real.norm_eq_abs] using hMf (e.symm (a, w)))
  set g : (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ :=
    fun w ↦ ∫ a, f (e.symm (a, w)) ∂μ 0 with hg_def
  have hg_meas : Measurable g :=
    hf_prod_meas.stronglyMeasurable.integral_prod_left.measurable
  have hgf : I = ∫ w, g w ∂π' := by
    rw [hI_def, TauCeti.integral_pi_succ μ f, integral_prod_symm _ hf_prod_int]
  have hg_bd : HasBoundedDifferences g (fun j ↦ c (Fin.succAbove 0 j)) := by
    intro j w w' hww'
    have hpt : ∀ a : α 0, |f (e.symm (a, w)) - f (e.symm (a, w'))| ≤ c (Fin.succAbove 0 j) := by
      intro a
      refine hbd (Fin.succAbove 0 j) (e.symm (a, w)) (e.symm (a, w')) fun l hl ↦ ?_
      rcases eq_or_ne l 0 with rfl | hl0
      · simp only [e, piFinSuccAbove_zero_symm_same]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl0
        have hkj : k ≠ j := fun h ↦ hl (congrArg (Fin.succAbove 0) h)
        simp only [e, piFinSuccAbove_zero_symm_succAbove]
        exact hww' k hkj
    rw [hg_def, ← integral_sub (hsec_int w) (hsec_int w')]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const
        (ae_of_all (μ 0) fun a ↦ (Real.norm_eq_abs _).trans_le (hpt a))
  have hHoeff : ∀ w, ∫ a, Real.exp (t * (f (e.symm (a, w)) - g w)) ∂μ 0
      ≤ Real.exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) := fun w ↦
    (μ 0).integral_exp_mul_sub_integral_le_of_abs_sub_le (hsec_meas w).aemeasurable
      (fun a a' ↦ hbd 0 (e.symm (a, w)) (e.symm (a', w)) fun l hl ↦ by
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl
        simp only [e, piFinSuccAbove_zero_symm_succAbove]) t
  have hpoint : ∀ w, ∫ a, Real.exp (t * (f (e.symm (a, w)) - I)) ∂μ 0
      ≤ Real.exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) * Real.exp (t * (g w - I)) := by
    intro w
    have hsplit : (fun a ↦ Real.exp (t * (f (e.symm (a, w)) - I))) =
        fun a ↦ Real.exp (t * (f (e.symm (a, w)) - g w)) * Real.exp (t * (g w - I)) := by
      funext a
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit, integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hHoeff w) (Real.exp_nonneg _)
  have hexp_prod_int : Integrable (fun p ↦ Real.exp (t * (f (e.symm p) - I))) ((μ 0).prod π') :=
    TauCeti.integrable_pi_succ μ
      (integrable_exp_mul_sub_of_hasBoundedDifferences hf.aemeasurable hbd I t)
  have hR_int : Integrable (fun w ↦ Real.exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) *
      Real.exp (t * (g w - I))) π' :=
    (integrable_exp_mul_sub_of_hasBoundedDifferences hg_meas.aemeasurable hg_bd I t).const_mul _
  have hL_meas : Measurable (fun w ↦ ∫ a, Real.exp (t * (f (e.symm (a, w)) - I)) ∂μ 0) :=
    (((hf_prod_meas.sub_const I).const_mul t).exp).stronglyMeasurable.integral_prod_left.measurable
  have hL_int : Integrable (fun w ↦ ∫ a, Real.exp (t * (f (e.symm (a, w)) - I)) ∂μ 0) π' := by
    refine hR_int.mono' hL_meas.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    exact hpoint w
  rw [TauCeti.integral_pi_succ μ (fun x ↦ Real.exp (t * (f x - I))),
    integral_prod_symm _ hexp_prod_int]
  calc
    ∫ w, ∫ a, Real.exp (t * (f (e.symm (a, w)) - I)) ∂μ 0 ∂π'
      ≤ ∫ w, Real.exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) * Real.exp (t * (g w - I)) ∂π' :=
        integral_mono hL_int hR_int hpoint
    _ = Real.exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) * ∫ w, Real.exp (t * (g w - I)) ∂π' :=
        integral_const_mul _ _
    _ ≤ Real.exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) *
          Real.exp ((∑ j : Fin n, (c (Fin.succAbove 0 j) / 2) ^ 2) * t ^ 2 / 2) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        rw [hgf]
        exact ih hg_meas hg_bd
    _ = Real.exp ((∑ i : Fin (n + 1), (c i / 2) ^ 2) * t ^ 2 / 2) := by
        rw [← Real.exp_add]
        congr 1
        rw [Fin.sum_univ_succAbove (fun i ↦ (c i / 2) ^ 2) 0]
        ring

private lemma integral_exp_mul_centered_le_pi_fin :
    ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
      (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
      {f : (∀ i, α i) → ℝ}, Measurable f → ∀ {c : Fin n → ℝ},
      HasBoundedDifferences f c → ∀ t : ℝ,
      ∫ x, Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi μ)) ∂Measure.pi μ
        ≤ Real.exp ((∑ i, (c i / 2) ^ 2) * t ^ 2 / 2)
  | 0, α, _, μ, _, f, _, _, _, t => by
      have hconst : ∀ x y : ∀ i : Fin 0, α i, f x = f y := fun x y ↦ by
        rw [Subsingleton.elim x y]
      have hInt : ∀ x : ∀ i : Fin 0, α i, (∫ x', f x' ∂Measure.pi μ) = f x := fun x ↦ by
        have hfun : (fun x' ↦ f x') = fun _ ↦ f x := funext fun y ↦ hconst y x
        rw [hfun]
        simp
      have hone : (fun x : ∀ i : Fin 0, α i ↦
          Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi μ))) = fun _ ↦ 1 := by
        funext x
        rw [hInt x]
        simp
      rw [hone]
      simp
  | n + 1, α, _, μ, _, f, hf, c, hbd, t =>
      integral_exp_mul_centered_le_pi_fin_succ μ hf hbd t fun hg hg_bd ↦
        integral_exp_mul_centered_le_pi_fin (fun j ↦ μ (Fin.succAbove 0 j)) hg hg_bd t

private lemma integral_exp_mul_centered_le_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    (t : ℝ) :
    ∫ x, Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi μ)) ∂Measure.pi μ
      ≤ Real.exp ((∑ i, (c i / 2) ^ 2) * t ^ 2 / 2) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ := MeasurableEquiv.piCongrLeft α e
  have mp : MeasurePreserving φ (Measure.pi fun k ↦ μ (e k)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  have hbd_fin : HasBoundedDifferences (fun w ↦ f (φ w)) (fun k ↦ c (e k)) :=
    hbd.comp_measurableEquiv_piCongrLeft e
  have key := integral_exp_mul_centered_le_pi_fin (fun k ↦ μ (e k))
    (hf.comp φ.measurable) hbd_fin t
  have hI : (∫ x', f x' ∂Measure.pi μ) = ∫ w', f (φ w') ∂Measure.pi (fun k ↦ μ (e k)) :=
    (mp.integral_comp' f).symm
  have hOuter :
      (∫ x, Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi μ)) ∂Measure.pi μ) =
        ∫ w, Real.exp (t * (f (φ w) - ∫ x', f x' ∂Measure.pi μ))
          ∂Measure.pi (fun k ↦ μ (e k)) :=
    (mp.integral_comp' (fun x ↦ Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi μ)))).symm
  rw [hOuter, hI]
  rw [e.sum_comp (fun i ↦ (c i / 2) ^ 2)] at key
  exact key

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- **McDiarmid's sub-Gaussian moment-generating function bound on heterogeneous products.**
Let `(α i, μ i)` be probability spaces indexed by a finite type `ι` and let
`f : (∀ i, α i) → ℝ` be measurable with bounded differences `c`. Then the centered observable
`x ↦ f x - ∫ y, f y ∂Measure.pi μ` has a sub-Gaussian MGF under `Measure.pi μ` with variance
proxy `∑ i, (c i).toNNReal ^ 2 / 4`. -/
theorem HasBoundedDifferences.hasSubgaussianMGF_sub_integral (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ}
    (hbd : HasBoundedDifferences f c) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi μ)
      (∑ i, (c i).toNNReal ^ 2 / 4) (Measure.pi μ) := by
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  have : Nonempty (∀ i, α i) := ⟨fun i ↦ Classical.choice (hne i)⟩
  have hc : ∀ i, 0 ≤ c i := hbd.nonneg
  refine ⟨fun t ↦ integrable_exp_mul_sub_of_hasBoundedDifferences hf.aemeasurable hbd
    (∫ y, f y ∂Measure.pi μ) t, fun t ↦ ?_⟩
  rw [mgf, TauCeti.Probability.coe_sum_toNNReal_sq_div_four hc]
  exact integral_exp_mul_centered_le_pi μ hf hbd t

/-- Explicit centered moment-generating function inequality for bounded-differences observables on
heterogeneous finite products:
`∫ x, exp (t * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ ≤ exp ((t ^ 2 / 8) * ∑ i, c i ^ 2)`. -/
theorem HasBoundedDifferences.integral_exp_mul_sub_integral_le (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ}
    (hbd : HasBoundedDifferences f c) (t : ℝ) :
    ∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ
      ≤ Real.exp ((t ^ 2 / 8) * ∑ i, c i ^ 2) := by
  refine (integral_exp_mul_centered_le_pi μ hf hbd t).trans_eq ?_
  congr 1
  calc
    (∑ i, (c i / 2) ^ 2) * t ^ 2 / 2 = ∑ i, (c i / 2) ^ 2 * (t ^ 2 / 2) := by
      rw [mul_div_assoc, Finset.sum_mul]
    _ = ∑ i, t ^ 2 / 8 * c i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by ring
    _ = t ^ 2 / 8 * ∑ i, c i ^ 2 := (Finset.mul_sum _ _ _).symm

private lemma coe_two_mul_variance_proxy_eq_sum_sq {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (2 * ((∑ i, (c i).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ)) = (1 / 2 : ℝ) * ∑ i, c i ^ 2 := by
  rw [TauCeti.Probability.coe_sum_toNNReal_sq_div_four hc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma neg_sq_div_variance_proxy_eq {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (ε : ℝ) :
    -ε ^ 2 / (2 * ((∑ i, (c i).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ)) =
      -2 * ε ^ 2 / ∑ i, c i ^ 2 := by
  rw [coe_two_mul_variance_proxy_eq_sum_sq hc]
  by_cases hsum : (∑ i, c i ^ 2) = 0
  · simp [hsum]
  · field_simp [hsum]

/-- **One-sided upper McDiarmid tail bound on heterogeneous products.** For `0 ≤ ε`,
`(Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤ exp (-2 * ε ^ 2 / ∑ i, c i ^ 2)`. -/
theorem HasBoundedDifferences.measureReal_sub_integral_ge_le (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ}
    (hbd : HasBoundedDifferences f c) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
      Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) := by
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  have : Nonempty (∀ i, α i) := ⟨fun i ↦ Classical.choice (hne i)⟩
  have htail := (hbd.hasSubgaussianMGF_sub_integral μ hf).measure_ge_le hε
  rwa [neg_sq_div_variance_proxy_eq hbd.nonneg ε] at htail

/-- **One-sided lower McDiarmid tail bound on heterogeneous products.** For `0 ≤ ε`,
`(Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -ε} ≤ exp (-2 * ε ^ 2 / ∑ i, c i ^ 2)`. -/
theorem HasBoundedDifferences.measureReal_sub_integral_le_neg_le (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ}
    (hbd : HasBoundedDifferences f c) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -ε} ≤
      Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) := by
  have hset : {x : ∀ i, α i | f x - ∫ y, f y ∂Measure.pi μ ≤ -ε} =
      {x : ∀ i, α i | ε ≤ (-f x) - ∫ y, -f y ∂Measure.pi μ} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, integral_neg]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact hbd.neg.measureReal_sub_integral_ge_le μ hf.neg hε

/-- **Two-sided McDiarmid concentration inequality on heterogeneous products.** For `0 ≤ ε`,
`(Measure.pi μ).real {x | ε ≤ |f x - ∫ y, f y ∂Measure.pi μ|} ≤
  2 * exp (-2 * ε ^ 2 / ∑ i, c i ^ 2)`. -/
theorem HasBoundedDifferences.measureReal_abs_sub_integral_ge_le (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ}
    (hbd : HasBoundedDifferences f c) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ).real {x | ε ≤ |f x - ∫ y, f y ∂Measure.pi μ|} ≤
      2 * Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) := by
  have hupper := hbd.measureReal_sub_integral_ge_le μ hf hε
  have hlower := hbd.measureReal_sub_integral_le_neg_le μ hf hε
  have hset : {x : ∀ i, α i | ε ≤ -(f x - ∫ y, f y ∂Measure.pi μ)} =
      {x : ∀ i, α i | f x - ∫ y, f y ∂Measure.pi μ ≤ -ε} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  calc
    (Measure.pi μ).real {x | ε ≤ |f x - ∫ y, f y ∂Measure.pi μ|}
      ≤ (Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} +
          (Measure.pi μ).real {x | ε ≤ -(f x - ∫ y, f y ∂Measure.pi μ)} :=
        TauCeti.measureReal_le_abs_le_add
    _ = (Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} +
          (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -ε} := by rw [hset]
    _ ≤ Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) + Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) :=
        add_le_add hupper hlower
    _ = 2 * Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) := by ring

/-- **Shifted-center McDiarmid tail bound.** If the expectation `∫ y, f y ∂Measure.pi μ` lies
within `ε / 2` of a target value `m`, then `|f x - m| ≥ ε` has probability at most
`2 * exp (-ε ^ 2 / (2 * ∑ i, c i ^ 2))`. -/
theorem HasBoundedDifferences.measureReal_abs_sub_ge_le_of_abs_integral_sub_le
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ}
    (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c) {m ε : ℝ}
    (hm : |(∫ y, f y ∂Measure.pi μ) - m| ≤ ε / 2) :
    (Measure.pi μ).real {x | ε ≤ |f x - m|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ∑ i, c i ^ 2)) := by
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  have : Nonempty (∀ i, α i) := ⟨fun i ↦ Classical.choice (hne i)⟩
  have htail := TauCeti.Probability.measureReal_abs_sub_ge_le_of_hasSubgaussianMGF
    (hbd.hasSubgaussianMGF_sub_integral μ hf) hm
  refine htail.trans_eq ?_
  congr 2
  rw [coe_two_mul_variance_proxy_eq_sum_sq hbd.nonneg]
  by_cases hsum : (∑ i, c i ^ 2) = 0
  · simp [hsum]
  · field_simp [hsum]

/-- **Zero-oscillation degenerate case of McDiarmid's inequality.** When `∑ i, c i ^ 2 = 0`, `f` is
constant across all product configurations, so for every strictly positive threshold `0 < ε`, the
deviation event `{x | ε ≤ |f x - ∫ y, f y ∂Measure.pi μ|}` has probability `0`. -/
theorem HasBoundedDifferences.measureReal_abs_sub_integral_ge_eq_zero (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} {c : ι → ℝ}
    (hbd : HasBoundedDifferences f c) (hsum : ∑ i, c i ^ 2 = 0) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi μ).real {x | ε ≤ |f x - ∫ y, f y ∂Measure.pi μ|} = 0 := by
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  let x₀ : ∀ i, α i := fun i ↦ Classical.choice (hne i)
  have : Nonempty (∀ i, α i) := ⟨x₀⟩
  have hc0 : ∀ i, c i = 0 := by
    have hsq0 : ∀ i ∈ (Finset.univ : Finset ι), c i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (c i)).mp hsum
    exact fun i ↦ sq_eq_zero_iff.mp (hsq0 i (Finset.mem_univ i))
  have hconst : ∀ x, f x = f x₀ := fun x ↦ by
    have hdiff := hbd.abs_sub_le_sum x x₀
    simp only [hc0, Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero] at hdiff
    exact hdiff
  have hf_eq : f = fun _ ↦ f x₀ := funext hconst
  have hempty : {x : ∀ i, α i | ε ≤ |f x - ∫ y, f y ∂Measure.pi μ|} = ∅ := by
    ext x
    rw [Set.mem_ofPred_eq, hf_eq]
    simp [not_le.mpr hε]
  simp [hempty]

end McDiarmid

/-! ### 4. Heterogeneous Dependent Product & Nontrivial Non-Vacuity Witnesses -/

section Witnesses

/-- Heterogeneous two-coordinate family on `Fin 2` sending coordinate `0` to the discrete Boolean
carrier `Bool` and coordinate `1` to the real line `ℝ`. -/
@[expose]
def BoolRealCoord : Fin 2 → Type
  | ⟨0, _⟩ => Bool
  | ⟨_ + 1, _⟩ => ℝ

/-- Coordinate `0` of `BoolRealCoord` is `Bool`. -/
@[simp, grind =]
theorem BoolRealCoord_zero : BoolRealCoord 0 = Bool := rfl

/-- Coordinate `1` of `BoolRealCoord` is `ℝ`. -/
@[simp, grind =]
theorem BoolRealCoord_one : BoolRealCoord 1 = ℝ := rfl

/-- Coordinatewise measurable space on `BoolRealCoord` (`Bool` at `0`, Borel `ℝ` at `1`). -/
instance instMeasurableSpaceBoolRealCoord : ∀ i, MeasurableSpace (BoolRealCoord i)
  | ⟨0, _⟩ => inferInstanceAs (MeasurableSpace Bool)
  | ⟨_ + 1, _⟩ => inferInstanceAs (MeasurableSpace ℝ)

/-- Heterogeneous coordinate probability laws on `BoolRealCoord`: `Ber(true, false, p)` on `Bool`
at coordinate `0` and `gaussianReal m v` on `ℝ` at coordinate `1`. -/
@[expose]
noncomputable def boolRealMeasure (p : unitInterval) (m : ℝ) (v : ℝ≥0) :
    ∀ i, Measure (BoolRealCoord i)
  | ⟨0, _⟩ => bernoulliMeasure true false p
  | ⟨_ + 1, _⟩ => gaussianReal m v

/-- Definitional unfolding of `boolRealMeasure`. -/
theorem boolRealMeasure_def (p : unitInterval) (m : ℝ) (v : ℝ≥0) :
    boolRealMeasure p m v = fun
      | ⟨0, _⟩ => bernoulliMeasure true false p
      | ⟨_ + 1, _⟩ => gaussianReal m v := rfl

/-- Coordinate `0` of `boolRealMeasure p m v` is `bernoulliMeasure true false p`. -/
@[simp, grind =]
theorem boolRealMeasure_zero (p : unitInterval) (m : ℝ) (v : ℝ≥0) :
    boolRealMeasure p m v 0 = bernoulliMeasure true false p := rfl

/-- Coordinate `1` of `boolRealMeasure p m v` is `gaussianReal m v`. -/
@[simp, grind =]
theorem boolRealMeasure_one (p : unitInterval) (m : ℝ) (v : ℝ≥0) :
    boolRealMeasure p m v 1 = gaussianReal m v := rfl

/-- Each marginal of `boolRealMeasure p m v` is a probability measure. -/
instance instIsProbabilityMeasureBoolRealMeasure (p : unitInterval) (m : ℝ) (v : ℝ≥0) :
    ∀ i, IsProbabilityMeasure (boolRealMeasure p m v i)
  | ⟨0, _⟩ => inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false p))
  | ⟨_ + 1, _⟩ => inferInstanceAs (IsProbabilityMeasure (gaussianReal m v))

/-- The heterogeneous dependent product `∀ i, BoolRealCoord i` is nontrivial. -/
instance instNontrivialBoolRealPi : Nontrivial (∀ i, BoolRealCoord i) := by
  refine ⟨fun | ⟨0, _⟩ => false | ⟨_ + 1, _⟩ => (0 : ℝ),
    fun | ⟨0, _⟩ => true | ⟨_ + 1, _⟩ => (0 : ℝ), fun h ↦ ?_⟩
  have h0 : (false : Bool) = true := congrFun h 0
  exact Bool.false_ne_true h0

/-- Mixed discrete–continuous observable `f(b, r) = 1_{b = true} + sin(r)` on the heterogeneous
dependent product `∀ i, BoolRealCoord i`. -/
noncomputable def boolSinObservable (x : ∀ i, BoolRealCoord i) : ℝ :=
  Bool.rec 0 1 (x 0) + Real.sin (x 1)

/-- Pointwise evaluation of `boolSinObservable`. -/
@[simp, grind =]
theorem boolSinObservable_apply (x : ∀ i, BoolRealCoord i) :
    boolSinObservable x = Bool.rec 0 1 (x 0) + Real.sin (x 1) := by
  rfl

/-- `boolSinObservable` is measurable on `∀ i, BoolRealCoord i`. -/
theorem measurable_boolSinObservable : Measurable boolSinObservable := by
  have h0 : Measurable (fun x : ∀ i, BoolRealCoord i ↦ (x 0 : Bool)) := measurable_pi_apply 0
  have h1 : Measurable (fun x : ∀ i, BoolRealCoord i ↦ (x 1 : ℝ)) := measurable_pi_apply 1
  have hb : Measurable (Bool.rec (0 : ℝ) 1 : Bool → ℝ) := measurable_of_finite _
  exact (hb.comp h0).add (Real.continuous_sin.measurable.comp h1)

/-- On the heterogeneous product `∀ i, BoolRealCoord i`, `boolSinObservable` has bounded differences
with coordinate constants `![1, 2]` (`1` on the Boolean coordinate and `2` on the real sine
coordinate). -/
theorem hasBoundedDifferences_boolSinObservable :
    HasBoundedDifferences boolSinObservable ![1, 2] := by
  intro i x x' hxx'
  fin_cases i
  · have h1 : (x 1 : ℝ) = (x' 1 : ℝ) := hxx' 1 (by decide)
    simp only [Fin.zero_eta, boolSinObservable_apply, h1, add_sub_add_right_eq_sub,
      Matrix.cons_val_zero]
    cases (x 0 : Bool) <;> cases (x' 0 : Bool) <;> norm_num
  · have h0 : (x 0 : Bool) = (x' 0 : Bool) := hxx' 0 (by decide)
    simp only [Fin.mk_one, boolSinObservable_apply, h0, add_sub_add_left_eq_sub,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    calc
      |Real.sin (x 1) - Real.sin (x' 1)| ≤ |Real.sin (x 1)| + |Real.sin (x' 1)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num

/-- Variance bound for `boolSinObservable` under any Bernoulli–Gaussian product law
`Measure.pi (boolRealMeasure p m v)`: `Var ≤ 5 / 4` since `(1 ^ 2 + 2 ^ 2) / 4 = 5 / 4`. -/
theorem variance_boolSinObservable_le (p : unitInterval) (m : ℝ) (v : ℝ≥0) :
    Var[boolSinObservable; Measure.pi (boolRealMeasure p m v)] ≤ 5 / 4 := by
  refine (hasBoundedDifferences_boolSinObservable.variance_le (boolRealMeasure p m v)
    measurable_boolSinObservable).trans_eq ?_
  rw [Fin.sum_univ_two]
  norm_num

/-- McDiarmid sub-Gaussian tail concentration for `boolSinObservable` on the heterogeneous
Bernoulli–Gaussian product space `∀ i, BoolRealCoord i`: deviations of size `ε ≥ 0` have
probability at most `2 * exp (-2 * ε ^ 2 / 5)`. -/
theorem measureReal_abs_boolSinObservable_sub_integral_ge_le (p : unitInterval) (m : ℝ) (v : ℝ≥0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (boolRealMeasure p m v)).real
        {x | ε ≤ |boolSinObservable x -
          ∫ y, boolSinObservable y ∂Measure.pi (boolRealMeasure p m v)|} ≤
      2 * Real.exp (-2 * ε ^ 2 / 5) := by
  refine (hasBoundedDifferences_boolSinObservable.measureReal_abs_sub_integral_ge_le
    (boolRealMeasure p m v) measurable_boolSinObservable hε).trans_eq ?_
  rw [Fin.sum_univ_two]
  norm_num

/-- Non-vacuity witness for `HasBoundedDifferences` on the nontrivial heterogeneous dependent
product `∀ i, BoolRealCoord i` with strictly positive oscillation. -/
theorem exists_nontrivial_hasBoundedDifferences :
    ∃ (f : (∀ i, BoolRealCoord i) → ℝ) (c : Fin 2 → ℝ),
      (∃ x x', f x ≠ f x') ∧ HasBoundedDifferences f c := by
  refine ⟨boolSinObservable, ![1, 2], ?_, hasBoundedDifferences_boolSinObservable⟩
  refine ⟨fun | ⟨0, _⟩ => false | ⟨_ + 1, _⟩ => (0 : ℝ),
    fun | ⟨0, _⟩ => true | ⟨_ + 1, _⟩ => (0 : ℝ), ?_⟩
  simp [boolSinObservable_apply]

/-- Unbounded linear coordinate evaluation `x ↦ x 0` on `Fin 2 → ℝ` fails `HasBoundedDifferences`
for every tuple of constants `c : Fin 2 → ℝ`. -/
theorem not_hasBoundedDifferences_eval_finTwo (c : Fin 2 → ℝ) :
    ¬ HasBoundedDifferences (fun x : Fin 2 → ℝ ↦ x 0) c := by
  intro hbd
  let x : Fin 2 → ℝ := ![|c 0| + 1, 0]
  let x' : Fin 2 → ℝ := ![0, 0]
  have h0 := hbd 0 x x' fun j hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · rfl
  have hx : |x 0 - x' 0| = |c 0| + 1 := by
    simp only [x, x', Matrix.cons_val_zero, sub_zero]
    exact abs_of_pos (by positivity)
  rw [hx] at h0
  linarith [le_abs_self (c 0)]

/-- Non-tautology witness on the nontrivial product `Fin 2 → ℝ`: there exists a measurable
observable that fails `HasBoundedDifferences` for every constant vector `c`. -/
theorem exists_not_hasBoundedDifferences :
    ∃ f : (Fin 2 → ℝ) → ℝ, Measurable f ∧ ∀ c : Fin 2 → ℝ, ¬ HasBoundedDifferences f c :=
  ⟨fun x ↦ x 0, measurable_pi_apply 0, not_hasBoundedDifferences_eval_finTwo⟩

end Witnesses

end ProbabilityTheory
