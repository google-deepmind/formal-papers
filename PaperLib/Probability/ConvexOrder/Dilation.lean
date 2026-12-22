module

public import PaperLib.Probability.ConvexOrder.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Markov Dilation Kernels, Multi-Step Transitions, and Semi-Discrete Density Couplings

This module develops Markov dilation kernels, multi-step transitions, additive increment kernels,
martingale transition families, and semi-discrete martingale density couplings on real normed and
Banach spaces, establishing kernel Jensen inequalities, Strassen–Jensen pushforward dominance,
Chapman–Kolmogorov composition closure, and positive-weight conditional/joint density bijections.

## Main declarations

* `ProbabilityTheory.multiStepTransitionKernel`, `ProbabilityTheory.multiStepTransitionKernel_comp`:
  multi-step transition kernels on `ℕ` and their Chapman–Kolmogorov composition law.
* `ProbabilityTheory.incrementKernel`, `ProbabilityTheory.comp_incrementKernel_eq`,
  `ProbabilityTheory.hasFiniteFirstMoment_comp_incrementKernel`: additive increment kernels and
  convolution pushforwards.
* `ProbabilityTheory.IsDilationKernel`, `ProbabilityTheory.IsDilationKernel.convexOrder_comp`,
  `ProbabilityTheory.IsDilationKernel.apply_le_integral_convexOn`: dilation kernels, kernel Jensen
  inequality, and Strassen–Jensen dominance.
* `ProbabilityTheory.IsMartingaleTransitionFamily`: two-parameter martingale transition families.
* `ProbabilityTheory.finiteAtomicMeasure`, `ProbabilityTheory.IsMartingaleCondDensity`,
  `ProbabilityTheory.IsMartingaleJointDensity`, `ProbabilityTheory.martingaleCondDensityEquivJoint`,
  `ProbabilityTheory.convexOrder_finiteAtomicMeasure_of_isMartingaleCondDensity`: finite atomic
  measures and semi-discrete martingale density couplings.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Multi-step transition kernels -/

section MultiStepTransitionKernel

variable {E : Type*} [MeasurableSpace E]

/-- Multi-step transition kernel `P m n = κ (n - 1) ∘ₖ ⋯ ∘ₖ κ m` constructed recursively from
one-step kernels `κ : ℕ → Kernel E E`, equal to `Kernel.id` whenever `n ≤ m`. -/
noncomputable def multiStepTransitionKernel (κ : ℕ → Kernel E E) (m : ℕ) : ℕ → Kernel E E
  | 0 => Kernel.id
  | n + 1 => if n < m then Kernel.id else κ n ∘ₖ multiStepTransitionKernel κ m n

/-- Zero-step transition kernel `multiStepTransitionKernel κ m 0` is the identity kernel. -/
@[simp, grind =] lemma multiStepTransitionKernel_zero (κ : ℕ → Kernel E E) (m : ℕ) :
    multiStepTransitionKernel κ m 0 = Kernel.id := by rfl

/-- When `n ≤ m`, `multiStepTransitionKernel κ m n` reduces to the identity kernel. -/
lemma multiStepTransitionKernel_of_le (κ : ℕ → Kernel E E) {m n : ℕ} (h : n ≤ m) :
    multiStepTransitionKernel κ m n = Kernel.id := by
  cases n with
  | zero => rfl
  | succ k => exact ite_eq_left_iff.mpr fun hlt ↦ absurd (Nat.lt_of_succ_le h) hlt

/-- Diagonal transition kernel `multiStepTransitionKernel κ m m` equals `Kernel.id`. -/
@[simp, grind =] lemma multiStepTransitionKernel_self (κ : ℕ → Kernel E E) (m : ℕ) :
    multiStepTransitionKernel κ m m = Kernel.id :=
  multiStepTransitionKernel_of_le κ le_rfl

/-- One-step recursion for `multiStepTransitionKernel κ m (n + 1)` when `m ≤ n`. -/
@[simp, grind =]
lemma multiStepTransitionKernel_succ_of_le (κ : ℕ → Kernel E E) {m n : ℕ} (h : m ≤ n) :
    multiStepTransitionKernel κ m (n + 1) = κ n ∘ₖ multiStepTransitionKernel κ m n :=
  ite_eq_right_iff.mpr fun hlt ↦ absurd h (not_le.mpr hlt)

/-- Chapman–Kolmogorov composition law for `ProbabilityTheory.multiStepTransitionKernel` across
`s ≤ t ≤ u`. -/
theorem multiStepTransitionKernel_comp (κ : ℕ → Kernel E E) {s t u : ℕ}
    (hst : s ≤ t) (htu : t ≤ u) :
    multiStepTransitionKernel κ t u ∘ₖ multiStepTransitionKernel κ s t =
      multiStepTransitionKernel κ s u := by
  induction u, htu using Nat.le_induction with
  | base => simp
  | succ k htk ih =>
    rw [multiStepTransitionKernel_succ_of_le κ htk,
      multiStepTransitionKernel_succ_of_le κ (hst.trans htk), Kernel.comp_assoc, ih]

/-- Multi-step composition of Markov kernels is a Markov kernel. -/
instance isMarkovKernel_multiStepTransitionKernel (κ : ℕ → Kernel E E)
    [∀ k, IsMarkovKernel (κ k)] (m n : ℕ) :
    IsMarkovKernel (multiStepTransitionKernel κ m n) := by
  rcases le_total n m with hnm | hmn
  · rw [multiStepTransitionKernel_of_le κ hnm]; infer_instance
  · induction n, hmn using Nat.le_induction with
    | base => rw [multiStepTransitionKernel_self]; infer_instance
    | succ k hmk _ => rw [multiStepTransitionKernel_succ_of_le κ hmk]; infer_instance

end MultiStepTransitionKernel

/-! ### Additive increment kernels -/

section IncrementKernel

/-- Additive increment kernel assigning to each starting state `x : E` the translated pushforward
measure `(z ↦ x + z)_* η` of an increment measure `η` on a measurable additive type `E`. -/
noncomputable def incrementKernel {E : Type*} [MeasurableSpace E] [Add E] (η : Measure E) :
    Kernel E E :=
  (Kernel.id ×ₖ Kernel.const E η).map (fun p : E × E ↦ p.1 + p.2)

/-- Definitional unfolding of `ProbabilityTheory.incrementKernel`. -/
lemma incrementKernel_def {E : Type*} [MeasurableSpace E] [Add E] (η : Measure E) :
    incrementKernel η = (Kernel.id ×ₖ Kernel.const E η).map (fun p : E × E ↦ p.1 + p.2) := by rfl

/-- Evaluation formula for `ProbabilityTheory.incrementKernel` as a translated pushforward of `η`.
-/
@[simp, grind =]
lemma incrementKernel_apply {E : Type*} [MeasurableSpace E] [Add E] [MeasurableAdd₂ E]
    (η : Measure E) [SFinite η] (x : E) : incrementKernel η x = η.map (fun z ↦ x + z) := by
  rw [incrementKernel_def, Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map measurable_add measurable_prodMk_left]
  rfl

/-- For any probability measure `η` on a measurable additive type, `incrementKernel η` is Markov. -/
instance isMarkovKernel_incrementKernel {E : Type*} [MeasurableSpace E] [Add E] [MeasurableAdd₂ E]
    (η : Measure E) [IsProbabilityMeasure η] : IsMarkovKernel (incrementKernel η) :=
  Kernel.IsMarkovKernel.map _ measurable_add

/-- Composing a measure `μ` with `incrementKernel η` produces the convolution pushforward
`((x, z) ↦ x + z)_* (μ.prod η)`. -/
theorem comp_incrementKernel_eq {E : Type*} [MeasurableSpace E] [Add E] [MeasurableAdd₂ E]
    (μ η : Measure E) [SFinite μ] [SFinite η] :
    incrementKernel η ∘ₘ μ = (μ.prod η).map (fun p : E × E ↦ p.1 + p.2) := by
  rw [incrementKernel_def, ← Kernel.deterministic_comp_eq_map measurable_add, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map, ← Measure.compProd_eq_comp_prod, Measure.compProd_const]

/-- Composing `μ` with `incrementKernel η` preserves integrability of `id` for finite measures on a
second-countable Borel normed group. -/
theorem integrable_id_comp_incrementKernel {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ η : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hμ : Integrable (id : E → E) μ) (hη : Integrable (id : E → E) η) :
    Integrable (id : E → E) (incrementKernel η ∘ₘ μ) := by
  rw [comp_incrementKernel_eq,
    integrable_map_measure aestronglyMeasurable_id measurable_add.aemeasurable]
  exact (hμ.comp_fst η).add (hη.comp_snd μ)

/-- Composing `μ` with `incrementKernel η` preserves `ProbabilityTheory.HasFiniteFirstMoment` on a
second-countable Borel normed group. -/
theorem hasFiniteFirstMoment_comp_incrementKernel {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ η : Measure E} (hμ : HasFiniteFirstMoment μ) (hη : HasFiniteFirstMoment η) :
    HasFiniteFirstMoment (incrementKernel η ∘ₘ μ) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure η := hη.isProbabilityMeasure
  exact hasFiniteFirstMoment_iff.mpr
    ⟨inferInstance, integrable_id_comp_incrementKernel hμ.integrable_id hη.integrable_id⟩

/-- Iterating `incrementKernel (η k)` via `multiStepTransitionKernel` preserves integrability of
the identity map at every starting point `x : E`. -/
theorem integrable_id_multiStepTransitionKernel_incrementKernel {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {η : ℕ → Measure E} [∀ k, IsProbabilityMeasure (η k)]
    (hη : ∀ k, Integrable (id : E → E) (η k)) (m n : ℕ) (x : E) :
    Integrable (id : E → E) (multiStepTransitionKernel (fun k ↦ incrementKernel (η k)) m n x) := by
  rcases le_total n m with hnm | hmn
  · rw [multiStepTransitionKernel_of_le _ hnm, Kernel.id_apply]; exact integrable_dirac (by simp)
  · induction n, hmn using Nat.le_induction generalizing x with
    | base => rw [multiStepTransitionKernel_self, Kernel.id_apply]; exact integrable_dirac (by simp)
    | succ k hmk ih =>
      rw [multiStepTransitionKernel_succ_of_le _ hmk, Kernel.comp_apply]
      exact integrable_id_comp_incrementKernel (ih x) (hη k)

end IncrementKernel

/-! ### Markov dilation kernels and kernel Jensen inequalities -/

section IsDilationKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- A kernel `κ : Kernel E E` on a real normed space `E` is a **dilation kernel** if `κ` is Markov
and every `κ x` integrates `id` with Bochner barycenter `∫ y, y ∂(κ x) = x`. -/
def IsDilationKernel (κ : Kernel E E) : Prop :=
  IsMarkovKernel κ ∧ ∀ x : E, Integrable (id : E → E) (κ x) ∧ ∫ y, y ∂(κ x) = x

/-- Definitional unfolding of `ProbabilityTheory.IsDilationKernel`. -/
lemma isDilationKernel_def (κ : Kernel E E) :
    IsDilationKernel κ =
      (IsMarkovKernel κ ∧ ∀ x : E, Integrable (id : E → E) (κ x) ∧ ∫ y, y ∂(κ x) = x) := by rfl

/-- Characterization of `ProbabilityTheory.IsDilationKernel` as a Markov kernel whose transition
measures integrate `id` with barycenter equal to the starting point. -/
@[simp, grind =] lemma isDilationKernel_iff {κ : Kernel E E} :
    IsDilationKernel κ ↔
      IsMarkovKernel κ ∧ ∀ x : E, Integrable (id : E → E) (κ x) ∧ ∫ y, y ∂(κ x) = x := by rfl

/-- A dilation kernel is a Markov kernel. -/
lemma IsDilationKernel.isMarkovKernel {κ : Kernel E E} (hκ : IsDilationKernel κ) :
    IsMarkovKernel κ := hκ.1

/-- Every transition measure `κ x` of a dilation kernel `κ` integrates the identity map. -/
lemma IsDilationKernel.integrable_id {κ : Kernel E E} (hκ : IsDilationKernel κ) (x : E) :
    Integrable (id : E → E) (κ x) := (hκ.2 x).1

/-- Every transition measure `κ x` of a dilation kernel `κ` has Bochner barycenter `x`. -/
lemma IsDilationKernel.integral_id_eq {κ : Kernel E E} (hκ : IsDilationKernel κ) (x : E) :
    ∫ y, y ∂(κ x) = x := (hκ.2 x).2

/-- Every transition measure `κ x` of a dilation kernel `κ` has a finite first moment. -/
lemma IsDilationKernel.hasFiniteFirstMoment {κ : Kernel E E} (hκ : IsDilationKernel κ) (x : E) :
    HasFiniteFirstMoment (κ x) := by
  have : IsMarkovKernel κ := hκ.isMarkovKernel
  exact hasFiniteFirstMoment_iff.mpr ⟨IsMarkovKernel.isProbabilityMeasure x, hκ.integrable_id x⟩

/-- **Banach-space kernel Jensen inequality**: if `κ` is a dilation kernel on a complete real normed
space `E` and `f : E → ℝ` is continuous, convex on `Set.univ`, and `κ x`-integrable at `x : E`,
then `f x ≤ ∫ y, f y ∂(κ x)`. -/
theorem IsDilationKernel.apply_le_integral_convexOn [CompleteSpace E]
    {κ : Kernel E E} (hκ : IsDilationKernel κ) {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hfc : Continuous f) (x : E) (hf_int : Integrable f (κ x)) :
    f x ≤ ∫ y, f y ∂(κ x) := by
  have : IsMarkovKernel κ := hκ.isMarkovKernel
  have : IsProbabilityMeasure (κ x) := IsMarkovKernel.isProbabilityMeasure x
  have hj := hf.map_integral_le hfc.continuousOn isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _)
    (hκ.integrable_id x) hf_int
  simpa [hκ.integral_id_eq x] using hj

/-- **Strassen–Jensen pushforward dominance**: if `μ` has a finite first moment on a complete real
normed space `E`, `κ` is a dilation kernel on `E`, and `κ ∘ₘ μ` has an integrable identity, then
`ConvexOrder μ (κ ∘ₘ μ)`. -/
theorem IsDilationKernel.convexOrder_comp [CompleteSpace E]
    {μ : Measure E} {κ : Kernel E E} (hμ : HasFiniteFirstMoment μ) (hκ : IsDilationKernel κ)
    (h_int : Integrable (id : E → E) (κ ∘ₘ μ)) :
    ConvexOrder μ (κ ∘ₘ μ) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsMarkovKernel κ := hκ.isMarkovKernel
  rw [convexOrder_iff]
  refine ⟨hμ, hasFiniteFirstMoment_iff.mpr ⟨inferInstance, h_int⟩, fun f hf hfc hfμ hfκμ ↦ ?_⟩
  have hf_comp : Integrable f ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply]
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hf_comp, Kernel.const_apply]
  have hae : ∀ᵐ x ∂μ, Integrable f (κ x) := Measure.ae_integrable_of_integrable_comp hfκμ
  have h_outer : Integrable (fun x ↦ ∫ y, f y ∂(κ x)) μ := by
    simpa [Kernel.const_apply] using hf_comp.integral_comp
  refine integral_mono_ae hfμ h_outer ?_
  filter_upwards [hae] with x hfx
  exact hκ.apply_le_integral_convexOn hf hfc x hfx

/-- The identity kernel `Kernel.id` on a complete normed space is a dilation kernel. -/
theorem isDilationKernel_id [CompleteSpace E] [OpensMeasurableSpace E] :
    IsDilationKernel (Kernel.id : Kernel E E) := by
  refine ⟨inferInstance, fun x ↦ ?_⟩
  rw [Kernel.id_apply]
  exact ⟨integrable_dirac (by simp), integral_dirac id x⟩

/-- Composition of two dilation kernels is a dilation kernel whenever every composed transition
measure `(η ∘ₖ κ) x` has an integrable identity. -/
theorem IsDilationKernel.comp {κ η : Kernel E E}
    (hκ : IsDilationKernel κ) (hη : IsDilationKernel η)
    (h_int : ∀ x, Integrable (id : E → E) ((η ∘ₖ κ) x)) :
    IsDilationKernel (η ∘ₖ κ) := by
  have : IsMarkovKernel κ := hκ.isMarkovKernel
  have : IsMarkovKernel η := hη.isMarkovKernel
  refine ⟨inferInstance, fun x ↦ ⟨h_int x, ?_⟩⟩
  have hcomp := Kernel.integral_comp (h_int x)
  simp only [id_eq] at hcomp
  rw [hcomp]
  simp_rw [hη.integral_id_eq]
  exact hκ.integral_id_eq x

/-- For any centered probability measure `η` (`∫ z, z ∂η = 0`) with integrable identity on a
second-countable Borel Banach space `E`, `incrementKernel η` is a dilation kernel. -/
theorem isDilationKernel_incrementKernel [CompleteSpace E] [SecondCountableTopology E]
    [BorelSpace E] {η : Measure E} [IsProbabilityMeasure η]
    (hint : Integrable (id : E → E) η) (hmean : ∫ z, z ∂η = 0) :
    IsDilationKernel (incrementKernel η) := by
  refine ⟨inferInstance, fun x ↦ ?_⟩
  have hm : Measurable (fun z : E ↦ x + z) := measurable_const_add x
  have hη' : Integrable (fun z : E ↦ z) η := hint
  rw [incrementKernel_apply]
  refine ⟨(integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mpr
    ((integrable_const x).add hη'), ?_⟩
  rw [integral_map (f := fun y : E ↦ y) hm.aemeasurable aestronglyMeasurable_id,
    integral_add (integrable_const x) hη', integral_const, probReal_univ, one_smul,
    hmean, add_zero]

/-- If every `κ k` is a dilation kernel and all multi-step transitions integrate `id`, then
`multiStepTransitionKernel κ m n` is a dilation kernel for all `m n : ℕ`. -/
theorem isDilationKernel_multiStepTransitionKernel [CompleteSpace E] [OpensMeasurableSpace E]
    {κ : ℕ → Kernel E E} (hκ : ∀ k, IsDilationKernel (κ k))
    (h_int : ∀ m n x, Integrable (id : E → E) (multiStepTransitionKernel κ m n x)) (m n : ℕ) :
    IsDilationKernel (multiStepTransitionKernel κ m n) := by
  rcases le_total n m with hnm | hmn
  · rw [multiStepTransitionKernel_of_le κ hnm]; exact isDilationKernel_id
  · induction n, hmn using Nat.le_induction with
    | base => rw [multiStepTransitionKernel_self]; exact isDilationKernel_id
    | succ k hmk ih =>
      rw [multiStepTransitionKernel_succ_of_le κ hmk]
      exact ih.comp (hκ k) fun x ↦ by
        rw [← multiStepTransitionKernel_succ_of_le κ hmk]; exact h_int m (k + 1) x

end IsDilationKernel

section IsDilationKernelReal

/-- **One-dimensional kernel Jensen inequality**: for any dilation kernel `κ : Kernel ℝ ℝ`, `x : ℝ`,
and `κ x`-integrable convex `f : ℝ → ℝ` on `Set.univ`, `f x ≤ ∫ y, f y ∂(κ x)`. -/
theorem IsDilationKernel.apply_le_integral_convexOn_real {κ : Kernel ℝ ℝ}
    (hκ : IsDilationKernel κ) {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : ℝ)
    (hf_int : Integrable f (κ x)) : f x ≤ ∫ y, f y ∂(κ x) :=
  hκ.apply_le_integral_convexOn hf (continuousOn_univ.mp (hf.continuousOn isOpen_univ)) x hf_int

/-- For any dilation kernel `κ : Kernel ℝ ℝ`, starting state `x : ℝ`, and strike `K : ℝ`, the
stop-loss call payoff satisfies `max (x - K) 0 ≤ ∫ y, max (y - K) 0 ∂(κ x)`. -/
theorem IsDilationKernel.callPayoff_le {κ : Kernel ℝ ℝ} (hκ : IsDilationKernel κ) (x K : ℝ) :
    max (x - K) 0 ≤ ∫ y, max (y - K) 0 ∂(κ x) := by
  have : IsMarkovKernel κ := hκ.isMarkovKernel
  have hconv : ConvexOn ℝ Set.univ (fun y : ℝ ↦ max (y - K) 0) :=
    ((convexOn_id convex_univ).sub (concaveOn_const K convex_univ)).sup
      (convexOn_const 0 convex_univ)
  have hlip : LipschitzWith 1 (fun y : ℝ ↦ max (y - K) 0) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y₁ y₂
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    calc |max (y₁ - K) 0 - max (y₂ - K) 0|
        ≤ |(y₁ - K) - (y₂ - K)| := abs_max_sub_max_le_abs (y₁ - K) (y₂ - K) 0
      _ = |y₁ - y₂| := by ring_nf
  exact hκ.apply_le_integral_convexOn_real hconv x
    (integrable_of_lipschitzWith_of_integrable_id (hκ.integrable_id x) hlip)

/-- For any dilation kernel `κ : Kernel ℝ ℝ` and `x z : ℝ`, the potential integrand satisfies
`|x - z| ≤ ∫ y, |y - z| ∂(κ x)`. -/
theorem IsDilationKernel.abs_sub_le {κ : Kernel ℝ ℝ} (hκ : IsDilationKernel κ) (x z : ℝ) :
    |x - z| ≤ ∫ y, |y - z| ∂(κ x) := by
  have : IsMarkovKernel κ := hκ.isMarkovKernel
  have hconv : ConvexOn ℝ Set.univ (fun y : ℝ ↦ |y - z|) := by
    have heq : (fun y : ℝ ↦ |y - z|) = fun y ↦ max (y - z) (z - y) := by
      ext y; rw [abs_eq_max_neg, neg_sub]
    rw [heq]
    exact ((convexOn_id convex_univ).sub (concaveOn_const z convex_univ)).sup
      ((convexOn_const z convex_univ).sub (concaveOn_id convex_univ))
  have hint : Integrable (fun y : ℝ ↦ |y - z|) (κ x) := by
    have hsub : Integrable (fun y : ℝ ↦ y - z) (κ x) :=
      (show Integrable (fun y : ℝ ↦ y) (κ x) from hκ.integrable_id x).sub (integrable_const z)
    simpa only [Real.norm_eq_abs] using hsub.norm
  exact hκ.apply_le_integral_convexOn_real hconv x hint

end IsDilationKernelReal

/-! ### Two-parameter martingale transition families -/

section IsMartingaleTransitionFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- A kernel family `P : T → T → Kernel E E` on a preorder `T` is a **martingale transition family**
if `P t t = Kernel.id`, `P t u ∘ₖ P s t = P s u` for `s ≤ t ≤ u`, and `P s t` is a dilation kernel
for `s ≤ t`. -/
def IsMartingaleTransitionFamily {T : Type*} [Preorder T] (P : T → T → Kernel E E) : Prop :=
  (∀ t, P t t = Kernel.id) ∧
    (∀ ⦃s t u : T⦄, s ≤ t → t ≤ u → P t u ∘ₖ P s t = P s u) ∧
    (∀ ⦃s t : T⦄, s ≤ t → IsDilationKernel (P s t))

/-- Definitional unfolding of `ProbabilityTheory.IsMartingaleTransitionFamily`. -/
lemma isMartingaleTransitionFamily_def {T : Type*} [Preorder T] (P : T → T → Kernel E E) :
    IsMartingaleTransitionFamily P =
      ((∀ t, P t t = Kernel.id) ∧ (∀ ⦃s t u : T⦄, s ≤ t → t ≤ u → P t u ∘ₖ P s t = P s u) ∧
        (∀ ⦃s t : T⦄, s ≤ t → IsDilationKernel (P s t))) := by rfl

/-- Characterization of `ProbabilityTheory.IsMartingaleTransitionFamily` via diagonal identity,
Chapman–Kolmogorov composition, and the dilation-kernel property. -/
@[simp, grind =]
lemma isMartingaleTransitionFamily_iff {T : Type*} [Preorder T] {P : T → T → Kernel E E} :
    IsMartingaleTransitionFamily P ↔
      (∀ t, P t t = Kernel.id) ∧ (∀ ⦃s t u : T⦄, s ≤ t → t ≤ u → P t u ∘ₖ P s t = P s u) ∧
        (∀ ⦃s t : T⦄, s ≤ t → IsDilationKernel (P s t)) := by rfl

/-- Diagonal identity `P t t = Kernel.id` for a martingale transition family. -/
lemma IsMartingaleTransitionFamily.self {T : Type*} [Preorder T] {P : T → T → Kernel E E}
    (hP : IsMartingaleTransitionFamily P) (t : T) : P t t = Kernel.id := hP.1 t

/-- Chapman–Kolmogorov semigroup identity `P t u ∘ₖ P s t = P s u` for `s ≤ t ≤ u`. -/
lemma IsMartingaleTransitionFamily.comp {T : Type*} [Preorder T] {P : T → T → Kernel E E}
    (hP : IsMartingaleTransitionFamily P) {s t u : T} (hst : s ≤ t) (htu : t ≤ u) :
    P t u ∘ₖ P s t = P s u := hP.2.1 hst htu

/-- Every forward transition `P s t` (`s ≤ t`) of a martingale transition family is a dilation
kernel. -/
lemma IsMartingaleTransitionFamily.isDilationKernel {T : Type*} [Preorder T]
    {P : T → T → Kernel E E} (hP : IsMartingaleTransitionFamily P) {s t : T} (hst : s ≤ t) :
    IsDilationKernel (P s t) := hP.2.2 hst

/-- For one-step dilation kernels `κ` whose multi-step transitions integrate `id`,
`multiStepTransitionKernel κ` is a martingale transition family on `ℕ`. -/
theorem isMartingaleTransitionFamily_multiStepTransitionKernel [CompleteSpace E]
    [OpensMeasurableSpace E] {κ : ℕ → Kernel E E} (hκ : ∀ k, IsDilationKernel (κ k))
    (h_int : ∀ m n x, Integrable (id : E → E) (multiStepTransitionKernel κ m n x)) :
    IsMartingaleTransitionFamily (multiStepTransitionKernel κ) :=
  ⟨multiStepTransitionKernel_self κ, fun _ _ _ hst htu ↦ multiStepTransitionKernel_comp κ hst htu,
    fun s t _ ↦ isDilationKernel_multiStepTransitionKernel hκ h_int s t⟩

/-- Iterating centered additive increment kernels `incrementKernel (η k)` on a second-countable
Borel Banach space `E` produces a martingale transition family on `ℕ`. -/
theorem isMartingaleTransitionFamily_incrementKernel [CompleteSpace E] [SecondCountableTopology E]
    [BorelSpace E] {η : ℕ → Measure E} [∀ k, IsProbabilityMeasure (η k)]
    (hint : ∀ k, Integrable (id : E → E) (η k)) (hmean : ∀ k, ∫ z, z ∂(η k) = 0) :
    IsMartingaleTransitionFamily (multiStepTransitionKernel (fun k ↦ incrementKernel (η k))) :=
  isMartingaleTransitionFamily_multiStepTransitionKernel
    (fun k ↦ isDilationKernel_incrementKernel (hint k) (hmean k))
    (integrable_id_multiStepTransitionKernel_incrementKernel hint)

/-- The constant identity kernel family `(s, t) ↦ Kernel.id` indexed by a preorder `T` is a
martingale transition family. -/
theorem isMartingaleTransitionFamily_const_id (T : Type*) [Preorder T] [CompleteSpace E]
    [OpensMeasurableSpace E] :
    IsMartingaleTransitionFamily (fun _ _ ↦ Kernel.id : T → T → Kernel E E) :=
  ⟨fun _ ↦ rfl, fun _ _ _ _ _ ↦ Kernel.id_comp _, fun _ _ _ ↦ isDilationKernel_id⟩

end IsMartingaleTransitionFamily

/-! ### Finite atomic measures and semi-discrete martingale density couplings -/

section FiniteAtomicMeasure

variable {ι E : Type*} [Fintype ι] [MeasurableSpace E]

/-- The finitely supported atomic measure `∑ i, ENNReal.ofReal (p i) • Measure.dirac (x i)` on `E`
with weights `p : ι → ℝ` and support points `x : ι → E` indexed by a finite type `ι`. -/
noncomputable def finiteAtomicMeasure (p : ι → ℝ) (x : ι → E) : Measure E :=
  ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac (x i)

/-- Definitional unfolding of `ProbabilityTheory.finiteAtomicMeasure`. -/
lemma finiteAtomicMeasure_def (p : ι → ℝ) (x : ι → E) :
    finiteAtomicMeasure p x = ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac (x i) := by rfl

/-- Measure of a measurable set `s` under `ProbabilityTheory.finiteAtomicMeasure`. -/
@[simp, grind =]
lemma finiteAtomicMeasure_apply (p : ι → ℝ) (x : ι → E) {s : Set E} (hs : MeasurableSet s) :
    finiteAtomicMeasure p x s = ∑ i : ι, ENNReal.ofReal (p i) * s.indicator 1 (x i) := by
  simp [finiteAtomicMeasure_def, Measure.dirac_apply' _ hs]

/-- Every function `f : E → F` into a normed additive group is integrable under
`finiteAtomicMeasure p x` when singletons in `E` are measurable. -/
lemma integrable_finiteAtomicMeasure [MeasurableSingletonClass E]
    {F : Type*} [NormedAddCommGroup F] (p : ι → ℝ) (x : ι → E) (f : E → F) :
    Integrable f (finiteAtomicMeasure p x) := by
  rw [finiteAtomicMeasure_def, integrable_finsetSum_measure]
  exact fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- For nonnegative weights `p : ι → ℝ`, the Bochner integral of `f : E → F` into a real Banach
space against `finiteAtomicMeasure p x` equals `∑ i, p i • f (x i)`. -/
theorem integral_finiteAtomicMeasure [MeasurableSingletonClass E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (x : ι → E) (f : E → F) :
    ∫ z, f z ∂(finiteAtomicMeasure p x) = ∑ i : ι, p i • f (x i) := by
  rw [finiteAtomicMeasure_def, integral_finsetSum_measure
    (fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp i)]

/-- Whenever `0 ≤ p i` for all `i : ι` and `∑ i, p i = 1`, `finiteAtomicMeasure p x` has a finite
first moment on any normed additive group `E` with open-set measurability. -/
theorem hasFiniteFirstMoment_finiteAtomicMeasure [NormedAddCommGroup E] [OpensMeasurableSpace E]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i = 1) (x : ι → E) :
    HasFiniteFirstMoment (finiteAtomicMeasure p x) := by
  rw [hasFiniteFirstMoment_iff]
  refine ⟨⟨?_⟩, integrable_finiteAtomicMeasure p x id⟩
  rw [finiteAtomicMeasure_apply p x MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp i), hsum, ENNReal.ofReal_one]

end FiniteAtomicMeasure

section SemiDiscreteMartingaleDensity

variable {ι E : Type*} [Fintype ι] [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family `f : ι → E → ℝ` is a **conditional martingale density family** for `(p, x, ν)` if each
`f i ≥ 0` integrates to `1` under `ν`, `y ↦ f i y • y` integrates to `x i`, and
`∑ i, p i * f i y = 1` for all `y`. -/
def IsMartingaleCondDensity (p : ι → ℝ) (x : ι → E) (ν : Measure E) (f : ι → E → ℝ) : Prop :=
  (∀ i y, 0 ≤ f i y) ∧ (∀ i, Integrable (f i) ν) ∧ (∀ i, ∫ y, f i y ∂ν = 1) ∧
    (∀ i, Integrable (fun y ↦ f i y • y) ν) ∧ (∀ i, ∫ y, f i y • y ∂ν = x i) ∧
    (∀ y, ∑ i : ι, p i * f i y = 1)

/-- Definitional unfolding of `ProbabilityTheory.IsMartingaleCondDensity`. -/
lemma isMartingaleCondDensity_def (p : ι → ℝ) (x : ι → E) (ν : Measure E) (f : ι → E → ℝ) :
    IsMartingaleCondDensity p x ν f =
      ((∀ i y, 0 ≤ f i y) ∧ (∀ i, Integrable (f i) ν) ∧ (∀ i, ∫ y, f i y ∂ν = 1) ∧
        (∀ i, Integrable (fun y ↦ f i y • y) ν) ∧ (∀ i, ∫ y, f i y • y ∂ν = x i) ∧
        (∀ y, ∑ i : ι, p i * f i y = 1)) := by rfl

/-- Characterization of `ProbabilityTheory.IsMartingaleCondDensity` in terms of nonnegativity,
normalization, barycenter preservation, and marginal compatibility. -/
@[simp, grind =]
lemma isMartingaleCondDensity_iff {p : ι → ℝ} {x : ι → E} {ν : Measure E} {f : ι → E → ℝ} :
    IsMartingaleCondDensity p x ν f ↔
      (∀ i y, 0 ≤ f i y) ∧ (∀ i, Integrable (f i) ν) ∧ (∀ i, ∫ y, f i y ∂ν = 1) ∧
        (∀ i, Integrable (fun y ↦ f i y • y) ν) ∧ (∀ i, ∫ y, f i y • y ∂ν = x i) ∧
        (∀ y, ∑ i : ι, p i * f i y = 1) := by rfl

/-- Each conditional martingale density `f i` is pointwise nonnegative. -/
lemma IsMartingaleCondDensity.nonneg {p : ι → ℝ} {x : ι → E} {ν : Measure E} {f : ι → E → ℝ}
    (hf : IsMartingaleCondDensity p x ν f) (i : ι) (y : E) : 0 ≤ f i y := hf.1 i y

/-- Each conditional martingale density `f i` is `ν`-integrable. -/
lemma IsMartingaleCondDensity.integrable {p : ι → ℝ} {x : ι → E} {ν : Measure E} {f : ι → E → ℝ}
    (hf : IsMartingaleCondDensity p x ν f) (i : ι) : Integrable (f i) ν := hf.2.1 i

/-- Each conditional martingale density `f i` integrates to `1` under `ν`. -/
lemma IsMartingaleCondDensity.integral_eq_one {p : ι → ℝ} {x : ι → E} {ν : Measure E}
    {f : ι → E → ℝ} (hf : IsMartingaleCondDensity p x ν f) (i : ι) : ∫ y, f i y ∂ν = 1 := hf.2.2.1 i

/-- For each `i`, the weighted identity `y ↦ f i y • y` is `ν`-integrable. -/
lemma IsMartingaleCondDensity.integrable_smul_id {p : ι → ℝ} {x : ι → E} {ν : Measure E}
    {f : ι → E → ℝ} (hf : IsMartingaleCondDensity p x ν f) (i : ι) :
    Integrable (fun y ↦ f i y • y) ν := hf.2.2.2.1 i

/-- For each `i`, the weighted barycenter `∫ y, f i y • y ∂ν` equals `x i`. -/
lemma IsMartingaleCondDensity.integral_smul_id_eq {p : ι → ℝ} {x : ι → E} {ν : Measure E}
    {f : ι → E → ℝ} (hf : IsMartingaleCondDensity p x ν f) (i : ι) : ∫ y, f i y • y ∂ν = x i :=
  hf.2.2.2.2.1 i

/-- Marginal compatibility identity `∑ i, p i * f i y = 1` at every `y : E`. -/
lemma IsMartingaleCondDensity.sum_mul_eq_one {p : ι → ℝ} {x : ι → E} {ν : Measure E}
    {f : ι → E → ℝ} (hf : IsMartingaleCondDensity p x ν f) (y : E) : ∑ i : ι, p i * f i y = 1 :=
  hf.2.2.2.2.2 y

/-- A family `h : ι → E → ℝ` is a **joint martingale density family** for `(p, x, ν)` if each
`h i ≥ 0` integrates to `p i` under `ν`, `y ↦ h i y • y` integrates to `p i • x i`, and
`∑ i, h i y = 1` for all `y`. -/
def IsMartingaleJointDensity (p : ι → ℝ) (x : ι → E) (ν : Measure E) (h : ι → E → ℝ) : Prop :=
  (∀ i y, 0 ≤ h i y) ∧ (∀ i, Integrable (h i) ν) ∧ (∀ i, ∫ y, h i y ∂ν = p i) ∧
    (∀ i, Integrable (fun y ↦ h i y • y) ν) ∧ (∀ i, ∫ y, h i y • y ∂ν = p i • x i) ∧
    (∀ y, ∑ i : ι, h i y = 1)

/-- Definitional unfolding of `ProbabilityTheory.IsMartingaleJointDensity`. -/
lemma isMartingaleJointDensity_def (p : ι → ℝ) (x : ι → E) (ν : Measure E) (h : ι → E → ℝ) :
    IsMartingaleJointDensity p x ν h =
      ((∀ i y, 0 ≤ h i y) ∧ (∀ i, Integrable (h i) ν) ∧ (∀ i, ∫ y, h i y ∂ν = p i) ∧
        (∀ i, Integrable (fun y ↦ h i y • y) ν) ∧ (∀ i, ∫ y, h i y • y ∂ν = p i • x i) ∧
        (∀ y, ∑ i : ι, h i y = 1)) := by rfl

/-- Characterization of `ProbabilityTheory.IsMartingaleJointDensity` in terms of nonnegativity,
weight normalization, scaled barycenters, and partition of unity. -/
@[simp, grind =]
lemma isMartingaleJointDensity_iff {p : ι → ℝ} {x : ι → E} {ν : Measure E} {h : ι → E → ℝ} :
    IsMartingaleJointDensity p x ν h ↔
      (∀ i y, 0 ≤ h i y) ∧ (∀ i, Integrable (h i) ν) ∧ (∀ i, ∫ y, h i y ∂ν = p i) ∧
        (∀ i, Integrable (fun y ↦ h i y • y) ν) ∧ (∀ i, ∫ y, h i y • y ∂ν = p i • x i) ∧
        (∀ y, ∑ i : ι, h i y = 1) := by rfl

/-- Each joint martingale density `h i` is pointwise nonnegative. -/
lemma IsMartingaleJointDensity.nonneg {p : ι → ℝ} {x : ι → E} {ν : Measure E} {h : ι → E → ℝ}
    (hh : IsMartingaleJointDensity p x ν h) (i : ι) (y : E) : 0 ≤ h i y := hh.1 i y

/-- Each joint martingale density `h i` is `ν`-integrable. -/
lemma IsMartingaleJointDensity.integrable {p : ι → ℝ} {x : ι → E} {ν : Measure E} {h : ι → E → ℝ}
    (hh : IsMartingaleJointDensity p x ν h) (i : ι) : Integrable (h i) ν := hh.2.1 i

/-- Each joint martingale density `h i` integrates to `p i` under `ν`. -/
lemma IsMartingaleJointDensity.integral_eq {p : ι → ℝ} {x : ι → E} {ν : Measure E} {h : ι → E → ℝ}
    (hh : IsMartingaleJointDensity p x ν h) (i : ι) : ∫ y, h i y ∂ν = p i := hh.2.2.1 i

/-- For each `i`, the weighted identity `y ↦ h i y • y` is `ν`-integrable. -/
lemma IsMartingaleJointDensity.integrable_smul_id {p : ι → ℝ} {x : ι → E} {ν : Measure E}
    {h : ι → E → ℝ} (hh : IsMartingaleJointDensity p x ν h) (i : ι) :
    Integrable (fun y ↦ h i y • y) ν := hh.2.2.2.1 i

/-- For each `i`, the weighted barycenter `∫ y, h i y • y ∂ν` equals `p i • x i`. -/
lemma IsMartingaleJointDensity.integral_smul_id_eq {p : ι → ℝ} {x : ι → E} {ν : Measure E}
    {h : ι → E → ℝ} (hh : IsMartingaleJointDensity p x ν h) (i : ι) :
    ∫ y, h i y • y ∂ν = p i • x i := hh.2.2.2.2.1 i

/-- Partition-of-unity identity `∑ i, h i y = 1` at every `y : E`. -/
lemma IsMartingaleJointDensity.sum_eq_one {p : ι → ℝ} {x : ι → E} {ν : Measure E} {h : ι → E → ℝ}
    (hh : IsMartingaleJointDensity p x ν h) (y : E) : ∑ i : ι, h i y = 1 := hh.2.2.2.2.2 y

end SemiDiscreteMartingaleDensity

section MartingaleDensityRescaling

/-- Forward rescaling sending a conditional density family `f` to `h i y = p i * f i y`. -/
def martingaleCondToJoint {ι E : Type*} (p : ι → ℝ) (f : ι → E → ℝ) (i : ι) (y : E) : ℝ :=
  p i * f i y

/-- Definitional unfolding of `ProbabilityTheory.martingaleCondToJoint`. -/
lemma martingaleCondToJoint_def {ι E : Type*} (p : ι → ℝ) (f : ι → E → ℝ) :
    martingaleCondToJoint p f = fun i y ↦ p i * f i y := by rfl

/-- Evaluation formula for `ProbabilityTheory.martingaleCondToJoint`. -/
@[simp, grind =]
lemma martingaleCondToJoint_apply {ι E : Type*} (p : ι → ℝ) (f : ι → E → ℝ) (i : ι) (y : E) :
    martingaleCondToJoint p f i y = p i * f i y := by rfl

/-- Inverse rescaling sending a joint density family `h` to `f i y = (p i)⁻¹ * h i y`. -/
noncomputable def martingaleJointToCond {ι E : Type*} (p : ι → ℝ) (h : ι → E → ℝ) (i : ι)
    (y : E) : ℝ := (p i)⁻¹ * h i y

/-- Definitional unfolding of `ProbabilityTheory.martingaleJointToCond`. -/
lemma martingaleJointToCond_def {ι E : Type*} (p : ι → ℝ) (h : ι → E → ℝ) :
    martingaleJointToCond p h = fun i y ↦ (p i)⁻¹ * h i y := by rfl

/-- Evaluation formula for `ProbabilityTheory.martingaleJointToCond`. -/
@[simp, grind =]
lemma martingaleJointToCond_apply {ι E : Type*} (p : ι → ℝ) (h : ι → E → ℝ) (i : ι) (y : E) :
    martingaleJointToCond p h i y = (p i)⁻¹ * h i y := by rfl

end MartingaleDensityRescaling

section SemiDiscreteMartingaleDominance

variable {ι E : Type*} [Fintype ι] [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiplying a conditional martingale density family `f` by nonnegative weights `p` yields a
joint martingale density family. -/
lemma IsMartingaleCondDensity.toJoint {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {x : ι → E} {ν : Measure E} {f : ι → E → ℝ} (hf : IsMartingaleCondDensity p x ν f) :
    IsMartingaleJointDensity p x ν (martingaleCondToJoint p f) := by
  have heq : ∀ i, (fun y ↦ martingaleCondToJoint p f i y • y) = fun y ↦ p i • (f i y • y) :=
    fun _ ↦ funext fun _ ↦ by simp [martingaleCondToJoint_apply, mul_smul]
  refine ⟨fun i y ↦ mul_nonneg (hp i) (hf.nonneg i y), fun i ↦ (hf.integrable i).const_mul (p i),
    fun i ↦ by simp [martingaleCondToJoint_apply, integral_const_mul, hf.integral_eq_one i],
    fun i ↦ (heq i).symm ▸ (hf.integrable_smul_id i).smul (p i),
    fun i ↦ by rw [heq i, integral_smul, hf.integral_smul_id_eq i], hf.sum_mul_eq_one⟩

/-- Dividing a joint martingale density family `h` by strictly positive weights `p` yields a
conditional martingale density family. -/
lemma IsMartingaleJointDensity.toCond {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    {x : ι → E} {ν : Measure E} {h : ι → E → ℝ} (hh : IsMartingaleJointDensity p x ν h) :
    IsMartingaleCondDensity p x ν (martingaleJointToCond p h) := by
  have heq : ∀ i, (fun y ↦ martingaleJointToCond p h i y • y) = fun y ↦ (p i)⁻¹ • (h i y • y) :=
    fun _ ↦ funext fun _ ↦ by simp [martingaleJointToCond_apply, mul_smul]
  refine ⟨fun i y ↦ mul_nonneg (inv_nonneg.2 (hp i).le) (hh.nonneg i y),
    fun i ↦ (hh.integrable i).const_mul (p i)⁻¹,
    fun i ↦ by simp [martingaleJointToCond_apply, integral_const_mul, hh.integral_eq i,
      inv_mul_cancel₀ (hp i).ne'],
    fun i ↦ (heq i).symm ▸ (hh.integrable_smul_id i).smul (p i)⁻¹,
    fun i ↦ by rw [heq i, integral_smul, hh.integral_smul_id_eq i, inv_smul_smul₀ (hp i).ne'],
    fun y ↦ ?_⟩
  simp only [martingaleJointToCond_apply, ← mul_assoc, mul_inv_cancel₀ (hp _).ne', one_mul]
  exact hh.sum_eq_one y

/-- Canonical rescaling equivalence between conditional and joint martingale density families when
all weights `p i > 0` are strictly positive. -/
noncomputable def martingaleCondDensityEquivJoint {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (x : ι → E) (ν : Measure E) :
    {f // IsMartingaleCondDensity p x ν f} ≃ {h // IsMartingaleJointDensity p x ν h} where
  toFun f := ⟨martingaleCondToJoint p f.val, f.property.toJoint (fun i ↦ (hp i).le)⟩
  invFun h := ⟨martingaleJointToCond p h.val, h.property.toCond hp⟩
  left_inv f := Subtype.ext <| funext₂ fun i _ ↦ by
    simp [martingaleJointToCond_apply, martingaleCondToJoint_apply, inv_mul_cancel_left₀ (hp i).ne']
  right_inv h := Subtype.ext <| funext₂ fun i _ ↦ by
    simp [martingaleCondToJoint_apply, martingaleJointToCond_apply, mul_inv_cancel_left₀ (hp i).ne']

/-- Definitional unfolding of the underlying density family under
`ProbabilityTheory.martingaleCondDensityEquivJoint`. -/
lemma martingaleCondDensityEquivJoint_def {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (x : ι → E) (ν : Measure E) (f : {f // IsMartingaleCondDensity p x ν f}) :
    (martingaleCondDensityEquivJoint hp x ν f).val = martingaleCondToJoint p f.val := by rfl

/-- Evaluation formula for the forward map of
`ProbabilityTheory.martingaleCondDensityEquivJoint`. -/
@[simp, grind =] lemma martingaleCondDensityEquivJoint_apply {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (x : ι → E) (ν : Measure E) (f : {f // IsMartingaleCondDensity p x ν f}) (i : ι) (y : E) :
    (martingaleCondDensityEquivJoint hp x ν f).val i y = p i * f.val i y := by rfl

/-- Evaluation formula for the inverse map of
`ProbabilityTheory.martingaleCondDensityEquivJoint`. -/
@[simp, grind =] lemma martingaleCondDensityEquivJoint_symm_apply {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (x : ι → E) (ν : Measure E) (h : {h // IsMartingaleJointDensity p x ν h}) (i : ι) (y : E) :
    ((martingaleCondDensityEquivJoint hp x ν).symm h).val i y = (p i)⁻¹ * h.val i y := by rfl

/-- Componentwise Jensen inequality for a conditional martingale density family: for each index
`i : ι` and every continuous convex function `g : E → ℝ` on a complete space `E` with
`y ↦ f i y * g y` integrable under `ν`, `g (x i) ≤ ∫ y, f i y * g y ∂ν`. -/
theorem IsMartingaleCondDensity.apply_le_integral_mul [CompleteSpace E]
    {p : ι → ℝ} {x : ι → E} {ν : Measure E} {f : ι → E → ℝ}
    (hf : IsMartingaleCondDensity p x ν f) (i : ι) {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hgc : Continuous g)
    (hfg : Integrable (fun y ↦ f i y * g y) ν) :
    g (x i) ≤ ∫ y, f i y * g y ∂ν := by
  let νi : Measure E := ν.withDensity (fun y ↦ ENNReal.ofReal (f i y))
  have h_ae : AEMeasurable (fun y ↦ ENNReal.ofReal (f i y)) ν :=
    (hf.integrable i).aemeasurable.ennreal_ofReal
  have h_lt : ∀ᵐ y ∂ν, ENNReal.ofReal (f i y) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have : IsProbabilityMeasure νi := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf.integrable i) (ae_of_all _ (hf.nonneg i)),
      hf.integral_eq_one i, ENNReal.ofReal_one]⟩
  have hνi_id : Integrable (id : E → E) νi := by
    rw [integrable_withDensity_iff_integrable_smul₀' h_ae h_lt]
    convert hf.integrable_smul_id i using 1; ext y; simp [ENNReal.toReal_ofReal (hf.nonneg i y)]
  have hνi_g : Integrable g νi := by
    rw [integrable_withDensity_iff_integrable_smul₀' h_ae h_lt]
    convert hfg with y; rw [ENNReal.toReal_ofReal (hf.nonneg i y), smul_eq_mul]
  have hνi_mean : ∫ y, y ∂νi = x i := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ h_ae h_lt]
    convert hf.integral_smul_id_eq i with y; rw [ENNReal.toReal_ofReal (hf.nonneg i y)]
  have hj := hg.map_integral_le hgc.continuousOn isClosed_univ
    (ae_of_all νi fun _ ↦ mem_univ _) hνi_id hνi_g
  simp only [id_eq] at hj
  rw [hνi_mean, integral_withDensity_eq_integral_toReal_smul₀ h_ae h_lt] at hj
  exact hj.trans_eq (integral_congr_ae (ae_of_all _ fun y ↦ by
    simp [ENNReal.toReal_ofReal (hf.nonneg i y)]))

/-- Every conditional martingale density family with `0 < p i` and `∑ i, p i = 1` certifies
`ConvexOrder (finiteAtomicMeasure p x) ν`. -/
theorem convexOrder_finiteAtomicMeasure_of_isMartingaleCondDensity [CompleteSpace E]
    [OpensMeasurableSpace E] {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hsum : ∑ i : ι, p i = 1)
    {x : ι → E} {ν : Measure E} (hν : HasFiniteFirstMoment ν)
    {f : ι → E → ℝ} (hf : IsMartingaleCondDensity p x ν f) :
    ConvexOrder (finiteAtomicMeasure p x) ν := by
  rw [convexOrder_iff]
  refine ⟨hasFiniteFirstMoment_finiteAtomicMeasure (fun i ↦ (hp i).le) hsum x, hν,
    fun g hg hgc _ hgν ↦ ?_⟩
  rw [integral_finiteAtomicMeasure (fun i ↦ (hp i).le) x g]
  simp only [smul_eq_mul]
  have hf_le : ∀ i y, f i y ≤ (p i)⁻¹ := fun i y ↦ by
    have hle : p i * f i y ≤ ∑ j : ι, p j * f j y :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hp j).le (hf.nonneg j y)) (Finset.mem_univ i)
    rw [hf.sum_mul_eq_one y] at hle
    calc f i y = (p i)⁻¹ * (p i * f i y) := (inv_mul_cancel_left₀ (hp i).ne' (f i y)).symm
      _ ≤ (p i)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (hp i).le)
      _ = (p i)⁻¹ := mul_one _
  have hfg_int : ∀ i, Integrable (fun y ↦ f i y * g y) ν := fun i ↦ by
    refine (hgν.norm.const_mul (p i)⁻¹).mono' ((hf.integrable i).aestronglyMeasurable.mul
      hgν.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg i y), ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hf_le i y) (norm_nonneg (g y))
  calc ∑ i : ι, p i * g (x i)
      ≤ ∑ i : ι, p i * ∫ y, f i y * g y ∂ν := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hf.apply_le_integral_mul i hg hgc (hfg_int i)) (hp i).le
    _ = ∑ i : ι, ∫ y, p i * (f i y * g y) ∂ν :=
        Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
    _ = ∫ y, (∑ i : ι, p i * (f i y * g y)) ∂ν :=
        (integral_finsetSum _ fun i _ ↦ (hfg_int i).const_mul (p i)).symm
    _ = ∫ y, g y ∂ν := integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only
        have h1 : ∑ i : ι, p i * (f i y * g y) = (∑ i : ι, p i * f i y) * g y := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1, hf.sum_mul_eq_one y, one_mul])

end SemiDiscreteMartingaleDominance

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- At starting state `0`, the Rademacher increment kernel
`incrementKernel (barycentricBalayageMeasure (-1) 0 1)` assigns mass `0` to `{0}`. -/
lemma incrementKernel_barycentricBalayageMeasure_zero_singleton :
    incrementKernel (barycentricBalayageMeasure (-1) 0 1) 0 {(0 : ℝ)} = 0 := by
  have : IsProbabilityMeasure (barycentricBalayageMeasure (-1) 0 1) :=
    isProbabilityMeasure_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)
  rw [incrementKernel_apply,
    Measure.map_apply (measurable_const_add 0) (measurableSet_singleton 0)]
  have hpre : (fun z : ℝ ↦ 0 + z) ⁻¹' {(0 : ℝ)} = {(0 : ℝ)} := by ext z; simp
  rw [hpre]
  exact barycentricBalayageMeasure_zero_singleton

/-- Non-identity positive witness for `ProbabilityTheory.IsDilationKernel` via the symmetric
Rademacher increment `barycentricBalayageMeasure (-1) 0 1` on `ℝ`. -/
theorem exists_ne_id_isDilationKernel :
    ∃ κ : Kernel ℝ ℝ, κ ≠ Kernel.id ∧ IsDilationKernel κ := by
  let η : Measure ℝ := barycentricBalayageMeasure (-1) 0 1
  have : IsProbabilityMeasure η :=
    isProbabilityMeasure_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)
  refine ⟨incrementKernel η, fun heq ↦ ?_, isDilationKernel_incrementKernel
    (integrable_barycentricBalayageMeasure (-1) 0 1 id)
    (integral_id_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num))⟩
  have h0 := congrArg (fun k : Kernel ℝ ℝ ↦ k 0 {(0 : ℝ)}) heq
  rw [incrementKernel_barycentricBalayageMeasure_zero_singleton, Kernel.id_apply] at h0; simp at h0

/-- Non-tautology witness for `ProbabilityTheory.IsDilationKernel`: the constant kernel sending
every state to `Measure.dirac 1` on `ℝ` is not a dilation kernel. -/
theorem not_isDilationKernel_const_dirac_one :
    ¬ IsDilationKernel (Kernel.const ℝ (Measure.dirac (1 : ℝ))) := fun h ↦ by
  have h0 := h.integral_id_eq 0
  simp only [Kernel.const_apply, integral_dirac] at h0; exact one_ne_zero h0

/-- Iterating `incrementKernel (barycentricBalayageMeasure (-1) 0 1)` produces a martingale
transition family on `ℕ`. -/
theorem isMartingaleTransitionFamily_incrementKernel_barycentricBalayageMeasure :
    IsMartingaleTransitionFamily
      (multiStepTransitionKernel
        (fun _ ↦ incrementKernel (barycentricBalayageMeasure (-1) 0 1))) := by
  have : IsProbabilityMeasure (barycentricBalayageMeasure (-1) 0 1) :=
    isProbabilityMeasure_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)
  exact isMartingaleTransitionFamily_incrementKernel
    (fun _ ↦ integrable_barycentricBalayageMeasure (-1) 0 1 id)
    (fun _ ↦ integral_id_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num))

/-- Non-identity positive witness for `ProbabilityTheory.IsMartingaleTransitionFamily`: the
symmetric random-walk transition family on `ℝ` satisfies `P 0 1 ≠ Kernel.id`. -/
theorem exists_nontrivial_isMartingaleTransitionFamily :
    ∃ P : ℕ → ℕ → Kernel ℝ ℝ, P 0 1 ≠ Kernel.id ∧ IsMartingaleTransitionFamily P := by
  refine ⟨multiStepTransitionKernel
      (fun _ ↦ incrementKernel (barycentricBalayageMeasure (-1) 0 1)),
    ?_, isMartingaleTransitionFamily_incrementKernel_barycentricBalayageMeasure⟩
  rw [multiStepTransitionKernel_succ_of_le _ le_rfl, multiStepTransitionKernel_self, Kernel.comp_id]
  intro heq; have h0 := congrArg (fun k : Kernel ℝ ℝ ↦ k 0 {(0 : ℝ)}) heq
  rw [incrementKernel_barycentricBalayageMeasure_zero_singleton, Kernel.id_apply] at h0; simp at h0

/-- Non-tautology witness for `ProbabilityTheory.IsMartingaleTransitionFamily`: the constant family
`Kernel.const ℝ (Measure.dirac 1)` is not a martingale transition family. -/
theorem not_isMartingaleTransitionFamily_const_dirac_one :
    ¬ IsMartingaleTransitionFamily
      (fun _ _ ↦ Kernel.const ℝ (Measure.dirac 1) : ℝ → ℝ → Kernel ℝ ℝ) :=
  fun h ↦ not_isDilationKernel_const_dirac_one (h.isDilationKernel (le_rfl : (0 : ℝ) ≤ 0))

/-- Non-degenerate positive witness for `ProbabilityTheory.IsMartingaleCondDensity` on `Fin 2` over
the atomless uniform law on `Set.Ioc (-1) 1` with distinct barycenters `-1/2 ≠ 1/2`. -/
theorem exists_nontrivial_isMartingaleCondDensity :
    ∃ (p : Fin 2 → ℝ) (x : Fin 2 → ℝ) (ν : Measure ℝ) (f : Fin 2 → ℝ → ℝ),
      (∀ i, 0 < p i) ∧ ∑ i : Fin 2, p i = 1 ∧ x 0 ≠ x 1 ∧
      IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧
      IsMartingaleCondDensity p x ν f := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 / 2 else 1 / 2
  let ν : Measure ℝ := ENNReal.ofReal (1 / 2) • volume.restrict (Ioc (-1 : ℝ) 1)
  let s : Fin 2 → Set ℝ := fun i ↦ if i = 0 then Iic 0 else Ioi 0
  let f : Fin 2 → ℝ → ℝ := fun i ↦ (s i).indicator (fun _ ↦ 2)
  have hs : ∀ i, MeasurableSet (s i) := fun i ↦ by
    by_cases hi : i = 0 <;> simp only [s, hi, ↓reduceIte]
    exacts [measurableSet_Iic, measurableSet_Ioi]
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by positivity)]; norm_num⟩
  have hν_ne : NullSingletonClass ν := ⟨fun z ↦ by simp [ν]⟩
  have hI0 : Iic (0 : ℝ) ∩ Ioc (-1 : ℝ) 1 = Ioc (-1 : ℝ) 0 := by
    rw [inter_comm, Ioc_inter_Iic]; norm_num
  have hI1 : Ioi (0 : ℝ) ∩ Ioc (-1 : ℝ) 1 = Ioc (0 : ℝ) 1 := by
    ext y; exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
  have hf_id : ∀ i, (fun y : ℝ ↦ f i y • y) = (s i).indicator (fun y ↦ 2 * y) := fun i ↦ by
    ext y; by_cases hy : y ∈ s i <;> simp [f, hy]
  refine ⟨p, x, ν, f, fun _ ↦ by norm_num [p], by simp [p], by norm_num [x], hν_prob, hν_ne,
    fun i y ↦ indicator_nonneg (fun _ _ ↦ by norm_num) y,
    fun i ↦ (integrable_const (2 : ℝ)).indicator (hs i), fun i ↦ ?_,
    fun i ↦ by
      rw [hf_id i]
      exact (((continuous_id.const_mul (2 : ℝ)).integrableOn_Ioc).smul_measure
        ENNReal.ofReal_ne_top).indicator (hs i),
    fun i ↦ ?_, fun y ↦ ?_⟩
  · rw [integral_indicator (hs i), integral_const, Measure.restrict_smul]
    by_cases hi : i = 0 <;> simp only [s, hi, ↓reduceIte]
    · rw [Measure.restrict_restrict measurableSet_Iic, hI0]; simp
    · rw [Measure.restrict_restrict measurableSet_Ioi, hI1]; simp
  · rw [hf_id i, integral_indicator (hs i), Measure.restrict_smul, integral_smul_measure]
    by_cases hi : i = 0 <;> simp only [s, x, hi, ↓reduceIte]
    · rw [Measure.restrict_restrict measurableSet_Iic, hI0,
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2), integral_const_mul,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0), integral_id]; norm_num
    · rw [Measure.restrict_restrict measurableSet_Ioi, hI1,
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2), integral_const_mul,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_id]; norm_num
  · by_cases hy : y ≤ 0 <;> simp [Fin.sum_univ_two, p, f, s, hy, not_lt.mpr, not_le.mp]

/-- Non-degenerate positive witness for `ProbabilityTheory.IsMartingaleJointDensity` on `Fin 2`
with distinct support points `x 0 ≠ x 1` and an atomless reference measure `ν` on `ℝ`. -/
theorem exists_nontrivial_isMartingaleJointDensity :
    ∃ (p : Fin 2 → ℝ) (x : Fin 2 → ℝ) (ν : Measure ℝ) (h : Fin 2 → ℝ → ℝ),
      (∀ i, 0 < p i) ∧ ∑ i : Fin 2, p i = 1 ∧ x 0 ≠ x 1 ∧
      IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧
      IsMartingaleJointDensity p x ν h := by
  obtain ⟨p, x, ν, f, hp, hsum, hx, hν_prob, hν_ne, hf⟩ :=
    exists_nontrivial_isMartingaleCondDensity
  exact ⟨p, x, ν, martingaleCondToJoint p f, hp, hsum, hx, hν_prob, hν_ne,
    hf.toJoint (fun i ↦ (hp i).le)⟩

/-- Non-tautology witness for `ProbabilityTheory.IsMartingaleCondDensity` on `Fin 2`: for any
support points `x : Fin 2 → E` and reference measure `ν`, the constant family `2` with weights
`(1/2, 1/2)` violates `∑ i, p i * f i y = 1`. -/
theorem not_isMartingaleCondDensity_const_two {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Fin 2 → E) (ν : Measure E) :
    ¬ IsMartingaleCondDensity (fun _ ↦ 1 / 2 : Fin 2 → ℝ) x
      ν (fun _ _ ↦ 2) := fun h ↦ by
  have hsum := h.sum_mul_eq_one (x 0); norm_num [Fin.sum_univ_two] at hsum

/-- Non-tautology witness for `ProbabilityTheory.IsMartingaleJointDensity` on `Fin 2`: for any
weights `p`, support points `x : Fin 2 → E`, and reference measure `ν`, the constant family `2`
violates `∑ i, h i y = 1`. -/
theorem not_isMartingaleJointDensity_const_two {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Fin 2 → ℝ) (x : Fin 2 → E) (ν : Measure E) :
    ¬ IsMartingaleJointDensity p x ν (fun _ _ ↦ 2) := fun h ↦ by
  have hsum := h.sum_eq_one (x 0); norm_num [Fin.sum_univ_two] at hsum

end Witnesses

end ProbabilityTheory

end

