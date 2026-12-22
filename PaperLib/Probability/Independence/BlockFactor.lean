module

public import PaperLib.Probability.Independence.DependencyGraph
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integer Coordinate Shifts, Stationary Laws, and $m$-Block Factors on $\mathbb{Z}$

This module develops translation-invariant probability laws and finite-range $m$-block factor laws
on integer-indexed configuration spaces $\mathbb{Z} \to \alpha$, connecting uniform $[0, 1]$
product bases and homogeneous Bernoulli product measures with $k$-independence on the integer line
graph `SimpleGraph.intLineGraph`.

## Main declarations

- `ProbabilityTheory.intCoordShift`, `ProbabilityTheory.intShiftMeasurableEquiv`: integer coordinate
  shift $\omega \mapsto (n \mapsto \omega(n + k))$ and its measurable automorphism on
  $\mathbb{Z} \to \alpha$.
- `ProbabilityTheory.IsStationaryIntLaw`, `ProbabilityTheory.isStationaryIntLaw_infinitePi`,
  `ProbabilityTheory.isStationaryIntLaw_bernoulliHomMeasure`: shift-invariant probability laws on
  $\mathbb{Z} \to \alpha$, coordinatewise and shift-equivariant pushforward closure, and i.i.d.
  product realizations.
- `ProbabilityTheory.uniformIccZeroOne`, `ProbabilityTheory.uniformUnitMeasure_Iic`,
  `ProbabilityTheory.map_decide_le_uniformUnitMeasure`, `ProbabilityTheory.uniformIntMeasure`,
  `ProbabilityTheory.iIndepFun_eval_uniformIntMeasure`: uniform $[0, 1]$ base probability measure,
  threshold pushforward to `bernoulliMeasure`, and i.i.d. $\mathbb{Z}$-indexed uniform product law.
- `ProbabilityTheory.blockFactorMap`, `ProbabilityTheory.backwardBlockFactorMap`: forward and
  backward sliding-window maps on $\mathbb{Z} \to \beta$, measurability, and shift equivariance.
- `ProbabilityTheory.IsIntBlockFactorLaw`,
  `ProbabilityTheory.IsIntBlockFactorLaw.isStationaryIntLaw`,
  `ProbabilityTheory.IsIntBlockFactorLaw.isKIndependent`,
  `ProbabilityTheory.IsIntBlockFactorLaw.isKIndependent_succ`,
  `ProbabilityTheory.isIntBlockFactorLaw_of_bernoulliHomMeasure`,
  `ProbabilityTheory.isIntBlockFactorLaw_of_backwardBlockFactorMap_bernoulliHomMeasure`,
  `ProbabilityTheory.isIntBlockFactorLaw_bernoulliHomMeasure`: $m$-block factor laws on
  $\mathbb{Z} \to \alpha$, monotonicity, coordinatewise pushforward closure, $(m - 1)$-independence
  on `SimpleGraph.intLineGraph`, and Bernoulli product representations.
- `ProbabilityTheory.intMovingConjLaw`,
  `ProbabilityTheory.exists_nontrivial_isStationaryIntLaw`,
  `ProbabilityTheory.exists_nontrivial_not_isStationaryIntLaw`,
  `ProbabilityTheory.exists_nontrivial_isIntBlockFactorLaw`,
  `ProbabilityTheory.exists_nontrivial_not_isIntBlockFactorLaw`: nontrivial positive, negative, and
  $2$-block vs $1$-block separation witnesses on `ℤ → Bool`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal

/-! ### Integer coordinate shifts and stationary probability laws -/

section ShiftAndStationarity

/-- Integer coordinate shift $\theta_k(\omega)(n) = \omega(n + k)$ on $\mathbb{Z} \to \alpha$. -/
def intCoordShift {α : Type*} (k : ℤ) (ω : ℤ → α) : ℤ → α :=
  fun n ↦ ω (n + k)

/-- Definitional expansion of `ProbabilityTheory.intCoordShift`. -/
theorem intCoordShift_def {α : Type*} (k : ℤ) (ω : ℤ → α) :
    intCoordShift k ω = fun n ↦ ω (n + k) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.intCoordShift`. -/
@[simp, grind =]
theorem intCoordShift_apply {α : Type*} (k : ℤ) (ω : ℤ → α) (n : ℤ) :
    intCoordShift k ω n = ω (n + k) := rfl

/-- Shifting by $0$ acts as the identity on $\mathbb{Z} \to \alpha$. -/
@[simp, grind =]
theorem intShift_zero {α : Type*} (ω : ℤ → α) : intCoordShift 0 ω = ω := by
  ext n; simp

/-- Additive shift law $\theta_{k + l}(\omega) = \theta_k(\theta_l(\omega))$. -/
theorem intShift_add {α : Type*} (k l : ℤ) (ω : ℤ → α) :
    intCoordShift (k + l) ω = intCoordShift k (intCoordShift l ω) := by
  ext n; simp [add_assoc]

/-- Composing two integer shifts adds their offsets. -/
@[simp, grind =]
theorem intShift_intShift {α : Type*} (k l : ℤ) (ω : ℤ → α) :
    intCoordShift k (intCoordShift l ω) = intCoordShift (k + l) ω :=
  (intShift_add k l ω).symm

/-- Integer coordinate shift is measurable with respect to the product $\sigma$-algebra. -/
theorem measurable_intCoordShift {α : Type*} [MeasurableSpace α] (k : ℤ) :
    Measurable (intCoordShift (α := α) k) :=
  Measurable.of_eval fun n ↦ measurable_pi_apply (n + k)

/-- Measurable automorphism of $\mathbb{Z} \to \alpha$ given by integer coordinate shift by $k$. -/
def intShiftMeasurableEquiv (α : Type*) [MeasurableSpace α] (k : ℤ) :
    (ℤ → α) ≃ᵐ (ℤ → α) where
  toFun := intCoordShift k
  invFun := intCoordShift (-k)
  left_inv ω := by simp
  right_inv ω := by simp
  measurable_toFun := measurable_intCoordShift k
  measurable_invFun := measurable_intCoordShift (-k)

/-- Forward evaluation of `ProbabilityTheory.intShiftMeasurableEquiv`. -/
@[simp, grind =]
theorem intShiftMeasurableEquiv_apply (α : Type*) [MeasurableSpace α] (k : ℤ) (ω : ℤ → α) :
    intShiftMeasurableEquiv α k ω = intCoordShift k ω := rfl

/-- Inverse evaluation of `ProbabilityTheory.intShiftMeasurableEquiv`. -/
@[simp, grind =]
theorem intShiftMeasurableEquiv_symm_apply (α : Type*) [MeasurableSpace α] (k : ℤ) (ω : ℤ → α) :
    (intShiftMeasurableEquiv α k).symm ω = intCoordShift (-k) ω := rfl

/-- A measure $\mu$ on $\mathbb{Z} \to \alpha$ is a *stationary integer law* if it is a
probability measure invariant under every integer coordinate shift `intCoordShift k`. -/
def IsStationaryIntLaw {α : Type*} [MeasurableSpace α] (μ : Measure (ℤ → α)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ k : ℤ, μ.map (intCoordShift k) = μ

/-- Definitional unfolding of `ProbabilityTheory.IsStationaryIntLaw`. -/
theorem isStationaryIntLaw_def {α : Type*} [MeasurableSpace α] (μ : Measure (ℤ → α)) :
    IsStationaryIntLaw μ = (IsProbabilityMeasure μ ∧ ∀ k : ℤ, μ.map (intCoordShift k) = μ) := rfl

/-- Logical characterization of `ProbabilityTheory.IsStationaryIntLaw`. -/
@[simp, grind =]
theorem isStationaryIntLaw_iff {α : Type*} [MeasurableSpace α] {μ : Measure (ℤ → α)} :
    IsStationaryIntLaw μ ↔ IsProbabilityMeasure μ ∧ ∀ k : ℤ, μ.map (intCoordShift k) = μ := Iff.rfl

/-- Every stationary integer law is a probability measure. -/
theorem IsStationaryIntLaw.isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℤ → α)} (h : IsStationaryIntLaw μ) : IsProbabilityMeasure μ :=
  h.1

/-- Pushforward invariance of a stationary integer law under `intCoordShift k`. -/
theorem IsStationaryIntLaw.map_intShift {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℤ → α)} (h : IsStationaryIntLaw μ) (k : ℤ) :
    μ.map (intCoordShift k) = μ :=
  h.2 k

/-- All single-coordinate marginals of a stationary integer law coincide. -/
theorem IsStationaryIntLaw.map_eval_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℤ → α)} (h : IsStationaryIntLaw μ) (m n : ℤ) :
    μ.map (fun ω ↦ ω m) = μ.map (fun ω ↦ ω n) := by
  have hcomp : (fun ω : ℤ → α ↦ ω m) = (fun ω ↦ ω n) ∘ intCoordShift (m - n) := by
    ext ω; simp [add_sub_cancel]
  rw [hcomp, ← Measure.map_map (measurable_pi_apply n) (measurable_intCoordShift (m - n)),
    h.map_intShift (m - n)]

/-- Pushing a stationary integer law forward along a measurable shift-equivariant map yields a
stationary integer law. -/
theorem IsStationaryIntLaw.map_of_comm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure (ℤ → α)} (h : IsStationaryIntLaw μ) {Φ : (ℤ → α) → (ℤ → β)}
    (hΦ : Measurable Φ) (hcomm : ∀ k ω, intCoordShift k (Φ ω) = Φ (intCoordShift k ω)) :
    IsStationaryIntLaw (μ.map Φ) := by
  have _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  refine ⟨⟨by rw [Measure.map_apply hΦ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    fun k ↦ ?_⟩
  rw [Measure.map_map (measurable_intCoordShift k) hΦ,
    show intCoordShift k ∘ Φ = Φ ∘ intCoordShift k from funext (hcomm k),
    ← Measure.map_map hΦ (measurable_intCoordShift k), h.map_intShift k]

/-- Coordinatewise measurable postcomposition preserves `ProbabilityTheory.IsStationaryIntLaw`. -/
theorem IsStationaryIntLaw.comp_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure (ℤ → α)} (h : IsStationaryIntLaw μ) {g : α → β} (hg : Measurable g) :
    IsStationaryIntLaw (μ.map fun ω n ↦ g (ω n)) :=
  h.map_of_comm (Measurable.of_eval fun n ↦ hg.comp (measurable_pi_apply n)) fun _ _ ↦ rfl

/-- Any homogeneous infinite product of a probability measure on $\mathbb{Z}$ is stationary. -/
theorem isStationaryIntLaw_infinitePi {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] :
    IsStationaryIntLaw (Measure.infinitePi fun _ : ℤ ↦ ν) :=
  ⟨inferInstance, fun k ↦ Measure.map_infinitePi_infinitePi_of_inj (add_left_injective k)⟩

/-- Every homogeneous Bernoulli product measure on $\mathbb{Z} \to \mathrm{Bool}$ is stationary. -/
theorem isStationaryIntLaw_bernoulliHomMeasure (p : unitInterval) :
    IsStationaryIntLaw (bernoulliHomMeasure ℤ p) := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def]
  exact isStationaryIntLaw_infinitePi _

end ShiftAndStationarity

/-! ### Uniform $[0, 1]$ product base and $m$-block factor laws -/

section UniformBaseAndBlockFactors

/-- The uniform probability measure on $[0, 1] \subseteq \mathbb{R}$, defined as Lebesgue measure
restricted to `Set.Icc (0 : ℝ) 1`. -/
noncomputable def uniformIccZeroOne : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `ProbabilityTheory.uniformIccZeroOne`. -/
theorem uniformIccZeroOne_def :
    uniformIccZeroOne = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

/-- `ProbabilityTheory.uniformIccZeroOne` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureUniformUnitMeasure : IsProbabilityMeasure uniformIccZeroOne :=
  ⟨by rw [uniformIccZeroOne_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- Cumulative distribution value of `uniformIccZeroOne` on $(-\infty, u]$ for $u \le 1$ (in
particular for all $u \in [0, 1]$). -/
theorem uniformUnitMeasure_Iic {u : ℝ} (hu : u ≤ 1) :
    uniformIccZeroOne (Set.Iic u) = ENNReal.ofReal u := by
  rw [uniformIccZeroOne_def, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic u ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 u := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨hxu, hx0, _⟩ ↦ ⟨hx0, hxu⟩, fun ⟨hx0, hxu⟩ ↦ ⟨hxu, hx0, hxu.trans hu⟩⟩
  rw [hinter, Real.volume_Icc, sub_zero]

/-- Upper tail mass of `uniformIccZeroOne` on $(u, \infty)$ for $0 \le u$ (in particular for all
$u \in [0, 1]$). -/
theorem uniformUnitMeasure_Ioi {u : ℝ} (hu : 0 ≤ u) :
    uniformIccZeroOne (Set.Ioi u) = ENNReal.ofReal (1 - u) := by
  rw [uniformIccZeroOne_def, Measure.restrict_apply measurableSet_Ioi]
  have hinter : Set.Ioi u ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc u 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun ⟨hux, _, hx1⟩ ↦ ⟨hux, hx1⟩, fun ⟨hux, hx1⟩ ↦ ⟨hux, hu.trans hux.le, hx1⟩⟩
  rw [hinter, Real.volume_Ioc]

private lemma measurable_decide_le (c : ℝ) : Measurable (fun u : ℝ ↦ decide (u ≤ c)) := by
  classical
  intro s _
  have hpre : (fun u : ℝ ↦ decide (u ≤ c)) ⁻¹' s =
      (if true ∈ s then Set.Iic c else ∅) ∪ (if false ∈ s then Set.Ioi c else ∅) := by
    ext u
    by_cases huc : u ≤ c
    · simp [huc]
    · simp [huc, lt_of_not_ge huc]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact measurableSet_Iic
    · exact MeasurableSet.empty
  · split_ifs
    · exact measurableSet_Ioi
    · exact MeasurableSet.empty

/-- Thresholding a uniform $[0, 1]$ variable at $p \in [0, 1]$ yields `bernoulliMeasure true false
p`. -/
theorem map_decide_le_uniformUnitMeasure (p : unitInterval) :
    uniformIccZeroOne.map (fun u : ℝ ↦ decide (u ≤ (p : ℝ))) =
      bernoulliMeasure true false p := by
  have hmeas : Measurable (fun u : ℝ ↦ decide (u ≤ (p : ℝ))) := measurable_decide_le (p : ℝ)
  refine eq_bernoulliMeasure (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_)
    (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_)
  · have huniv : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
    rw [huniv, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · have hsing : s = {true} := by ext b; cases b <;> simp [ht, hf]
    have hpre : (fun u : ℝ ↦ decide (u ≤ (p : ℝ))) ⁻¹' {true} = Set.Iic (p : ℝ) := by
      ext u; simp
    rw [hsing, Measure.map_apply hmeas (measurableSet_singleton true), hpre,
      uniformUnitMeasure_Iic p.property.2, ENNReal.ofReal_eq_coe_nnreal p.property.1]; rfl
  · have hsing : s = {false} := by ext b; cases b <;> simp [ht, hf]
    have hpre : (fun u : ℝ ↦ decide (u ≤ (p : ℝ))) ⁻¹' {false} = Set.Ioi (p : ℝ) := by
      ext u; simp [not_le]
    rw [hsing, Measure.map_apply hmeas (measurableSet_singleton false), hpre,
      uniformUnitMeasure_Ioi p.property.1, ENNReal.ofReal_eq_coe_nnreal
          (sub_nonneg.mpr p.property.2)]; rfl
  · have hemp : s = ∅ := by ext b; cases b <;> simp [ht, hf]
    rw [hemp, Measure.map_apply hmeas MeasurableSet.empty, Set.preimage_empty, measure_empty]

/-- The i.i.d. uniform $[0, 1]$ product probability measure on $\mathbb{Z} \to \mathbb{R}$. -/
noncomputable def uniformIntMeasure : Measure (ℤ → ℝ) :=
  Measure.infinitePi fun _ : ℤ ↦ uniformIccZeroOne

/-- Definitional expansion of `ProbabilityTheory.uniformIntMeasure`. -/
theorem uniformIntMeasure_def :
    uniformIntMeasure = Measure.infinitePi fun _ : ℤ ↦ uniformIccZeroOne := rfl

/-- `ProbabilityTheory.uniformIntMeasure` is a probability measure on
$\mathbb{Z} \to \mathbb{R}$. -/
instance instIsProbabilityMeasureUniformIntMeasure : IsProbabilityMeasure uniformIntMeasure := by
  rw [uniformIntMeasure_def]; infer_instance

/-- The i.i.d. uniform $[0, 1]$ product law on $\mathbb{Z} \to \mathbb{R}$ is stationary. -/
theorem isStationaryIntLaw_uniformIntMeasure : IsStationaryIntLaw uniformIntMeasure := by
  rw [uniformIntMeasure_def]; exact isStationaryIntLaw_infinitePi _

/-- Every coordinate projection under `uniformIntMeasure` has law `uniformIccZeroOne`. -/
@[simp]
theorem map_eval_uniformIntMeasure (n : ℤ) :
    uniformIntMeasure.map (fun ω ↦ ω n) = uniformIccZeroOne := by
  rw [uniformIntMeasure_def]; exact Measure.infinitePi_map_eval _ n

/-- All coordinate evaluations on $\mathbb{Z} \to \mathbb{R}$ are mutually independent under
`ProbabilityTheory.uniformIntMeasure`. -/
theorem iIndepFun_eval_uniformIntMeasure :
    iIndepFun (fun (n : ℤ) (ω : ℤ → ℝ) ↦ ω n) uniformIntMeasure := by
  rw [uniformIntMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id

/-- Coordinatewise thresholding of `uniformIntMeasure` at $p \in [0, 1]$ produces
`bernoulliHomMeasure ℤ p`. -/
theorem map_decide_le_uniformIntMeasure (p : unitInterval) :
    uniformIntMeasure.map (fun (ω : ℤ → ℝ) (n : ℤ) ↦ decide (ω n ≤ (p : ℝ))) =
      bernoulliHomMeasure ℤ p := by
  rw [uniformIntMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
    Measure.infinitePi_map_pi _ fun _ : ℤ ↦ measurable_decide_le (p : ℝ)]
  congr 1
  funext _
  exact map_decide_le_uniformUnitMeasure p

/-- Forward $m$-block factor map sending $\omega : \mathbb{Z} \to \beta$ to
$n \mapsto f(\omega(n), \dots, \omega(n + m - 1))$. -/
def blockFactorMap {α β : Type*} (m : ℕ) (f : (Fin m → β) → α) (ω : ℤ → β) (n : ℤ) : α :=
  f (fun i ↦ ω (n + i.val))

/-- Definitional expansion of `ProbabilityTheory.blockFactorMap`. -/
theorem blockFactorMap_def {α β : Type*} (m : ℕ) (f : (Fin m → β) → α) (ω : ℤ → β) :
    blockFactorMap m f ω = fun n ↦ f (fun i ↦ ω (n + i.val)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.blockFactorMap`. -/
@[simp, grind =]
theorem blockFactorMap_apply {α β : Type*} (m : ℕ) (f : (Fin m → β) → α) (ω : ℤ → β) (n : ℤ) :
    blockFactorMap m f ω n = f (fun i ↦ ω (n + i.val)) := rfl

/-- Measurability of `ProbabilityTheory.blockFactorMap` for measurable window function $f$. -/
theorem measurable_blockFactorMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : ℕ}
    {f : (Fin m → β) → α} (hf : Measurable f) :
    Measurable (blockFactorMap m f) :=
  Measurable.of_eval fun n ↦ hf.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (n + i.val))

/-- Pointwise shift equivariance of `ProbabilityTheory.blockFactorMap`. -/
@[simp, grind =]
theorem intShift_blockFactorMap {α β : Type*} (m : ℕ) (f : (Fin m → β) → α) (k : ℤ)
    (ω : ℤ → β) :
    intCoordShift k (blockFactorMap m f ω) = blockFactorMap m f (intCoordShift k ω) := by
  ext n; simp only [intCoordShift_apply, blockFactorMap_apply]
  congr 1 with i
  rw [add_right_comm]

/-- Function-level shift equivariance of `ProbabilityTheory.blockFactorMap`. -/
theorem intShift_comp_blockFactorMap {α β : Type*} (m : ℕ) (f : (Fin m → β) → α) (k : ℤ) :
    intCoordShift k ∘ blockFactorMap m f = blockFactorMap m f ∘ intCoordShift k :=
  funext (intShift_blockFactorMap m f k)

/-- Backward $(k + 1)$-block factor map sending $\omega : \mathbb{Z} \to \beta$ to
$n \mapsto f(\omega(n), \omega(n - 1), \dots, \omega(n - k))$. -/
def backwardBlockFactorMap {α β : Type*} (k : ℕ) (f : (Fin (k + 1) → β) → α) (ω : ℤ → β)
    (n : ℤ) : α :=
  f (fun i ↦ ω (n - i.val))

/-- Definitional expansion of `ProbabilityTheory.backwardBlockFactorMap`. -/
theorem backwardBlockFactorMap_def {α β : Type*} (k : ℕ) (f : (Fin (k + 1) → β) → α)
    (ω : ℤ → β) :
    backwardBlockFactorMap k f ω = fun n ↦ f (fun i ↦ ω (n - i.val)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.backwardBlockFactorMap`. -/
@[simp, grind =]
theorem backwardBlockFactorMap_apply {α β : Type*} (k : ℕ) (f : (Fin (k + 1) → β) → α)
    (ω : ℤ → β) (n : ℤ) :
    backwardBlockFactorMap k f ω n = f (fun i ↦ ω (n - i.val)) := rfl

/-- Measurability of `ProbabilityTheory.backwardBlockFactorMap` for measurable $f$. -/
theorem measurable_backwardBlockFactorMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {k : ℕ} {f : (Fin (k + 1) → β) → α} (hf : Measurable f) :
    Measurable (backwardBlockFactorMap k f) :=
  Measurable.of_eval fun n ↦ hf.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (n - i.val))

/-- A measure $\mu$ on $\mathbb{Z} \to \alpha$ is an *$m$-block factor law* if it is the pushforward
of `uniformIntMeasure` along `blockFactorMap m f` for some measurable
$f : (\mathrm{Fin}\;m \to \mathbb{R}) \to \alpha$. -/
def IsIntBlockFactorLaw {α : Type*} [MeasurableSpace α] (m : ℕ) (μ : Measure (ℤ → α)) : Prop :=
  ∃ (f : (Fin m → ℝ) → α), Measurable f ∧ μ = uniformIntMeasure.map (blockFactorMap m f)

/-- Definitional unfolding of `ProbabilityTheory.IsIntBlockFactorLaw`. -/
theorem isIntBlockFactorLaw_def {α : Type*} [MeasurableSpace α] (m : ℕ) (μ : Measure (ℤ → α)) :
    IsIntBlockFactorLaw m μ =
      (∃ (f : (Fin m → ℝ) → α), Measurable f ∧ μ = uniformIntMeasure.map (blockFactorMap m f)) :=
  rfl

/-- Logical characterization of `ProbabilityTheory.IsIntBlockFactorLaw`. -/
@[simp, grind =]
theorem isIntBlockFactorLaw_iff {α : Type*} [MeasurableSpace α] {m : ℕ} {μ : Measure (ℤ → α)} :
    IsIntBlockFactorLaw m μ ↔
      ∃ (f : (Fin m → ℝ) → α), Measurable f ∧ μ = uniformIntMeasure.map (blockFactorMap m f) :=
  Iff.rfl

/-- Every $m$-block factor law on $\mathbb{Z} \to \alpha$ is a probability measure. -/
theorem IsIntBlockFactorLaw.isProbabilityMeasure {α : Type*} [MeasurableSpace α] {m : ℕ}
    {μ : Measure (ℤ → α)} (h : IsIntBlockFactorLaw m μ) : IsProbabilityMeasure μ := by
  rcases h with ⟨f, hf, rfl⟩
  exact ⟨by
    rw [Measure.map_apply (measurable_blockFactorMap hf) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩

/-- Every $m$-block factor law on $\mathbb{Z} \to \alpha$ is stationary under integer shifts. -/
theorem IsIntBlockFactorLaw.isStationaryIntLaw {α : Type*} [MeasurableSpace α] {m : ℕ}
    {μ : Measure (ℤ → α)} (h : IsIntBlockFactorLaw m μ) : IsStationaryIntLaw μ := by
  rcases h with ⟨f, hf, rfl⟩
  exact isStationaryIntLaw_uniformIntMeasure.map_of_comm (measurable_blockFactorMap hf)
    (intShift_blockFactorMap m f)

/-- Upward monotonicity in block length: every $m_1$-block factor law is an $m_2$-block factor law
whenever $m_1 \le m_2$. -/
theorem IsIntBlockFactorLaw.mono {α : Type*} [MeasurableSpace α] {m₁ m₂ : ℕ}
    {μ : Measure (ℤ → α)} (hm : m₁ ≤ m₂) (h : IsIntBlockFactorLaw m₁ μ) :
    IsIntBlockFactorLaw m₂ μ := by
  rcases h with ⟨f, hf, rfl⟩
  refine ⟨fun x ↦ f (fun i ↦ x (Fin.castLE hm i)),
    hf.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE hm i)), ?_⟩
  rfl

/-- Coordinatewise measurable postcomposition preserves `ProbabilityTheory.IsIntBlockFactorLaw`. -/
theorem IsIntBlockFactorLaw.comp_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : ℕ} {μ : Measure (ℤ → α)} (h : IsIntBlockFactorLaw m μ) {g : α → β}
    (hg : Measurable g) :
    IsIntBlockFactorLaw m (μ.map fun ω n ↦ g (ω n)) := by
  rcases h with ⟨f, hf, rfl⟩
  have hG : Measurable (fun (ω : ℤ → α) (n : ℤ) ↦ g (ω n)) :=
    Measurable.of_eval fun n ↦ hg.comp (measurable_pi_apply n)
  refine ⟨g ∘ f, hg.comp hf, ?_⟩
  rw [Measure.map_map hG (measurable_blockFactorMap hf)]
  rfl

private lemma isStrongDependencyGraph_map_eval {V Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {G : SimpleGraph V} {μ : Measure Ω} {Φ : Ω → V → α} (hΦ : Measurable Φ)
    (h : IsStrongDependencyGraph G (fun v ω ↦ Φ ω v) μ) :
    IsStrongDependencyGraph G (fun v ω ↦ ω v) (μ.map Φ) := by
  rw [isStrongDependencyGraph_iff]
  refine ⟨measurable_pi_apply, fun A B hAB hadj ↦ ?_⟩
  have hind := h.indepFun_finset hAB hadj
  have hgA : Measurable (fun (y : V → α) (a : A) ↦ y a.val) :=
    Measurable.of_eval fun a ↦ measurable_pi_apply a.val
  have hgB : Measurable (fun (y : V → α) (b : B) ↦ y b.val) :=
    Measurable.of_eval fun b ↦ measurable_pi_apply b.val
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [Measure.map_apply hΦ ((hgA hs).inter (hgB ht)), Measure.map_apply hΦ (hgA hs),
    Measure.map_apply hΦ (hgB ht)]
  exact hind.measure_inter_preimage_eq_mul s t hs ht

/-- Every $(k + 1)$-block factor law on $\mathbb{Z} \to \alpha$ is $k$-independent with respect to
`SimpleGraph.intLineGraph`. -/
theorem IsIntBlockFactorLaw.isKIndependent_succ {α : Type*} [MeasurableSpace α] {k : ℕ}
    {μ : Measure (ℤ → α)} (h : IsIntBlockFactorLaw (k + 1) μ) :
    IsKIndependent SimpleGraph.intLineGraph k (fun n ω ↦ ω n) μ := by
  rcases h with ⟨f, hf, rfl⟩
  rw [isKIndependent_iff_isStrongDependencyGraph]
  refine isStrongDependencyGraph_map_eval (measurable_blockFactorMap hf) ?_
  let S : ℤ → Finset ℤ := fun n ↦ Finset.univ.image fun i : Fin (k + 1) ↦ n + (i.val : ℤ)
  let φ : ∀ n : ℤ, (S n → ℝ) → α := fun n g ↦
    f fun i : Fin (k + 1) ↦ g ⟨n + (i.val : ℤ), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hφ : ∀ n : ℤ, Measurable (φ n) := fun n ↦
    hf.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)
  refine isStrongDependencyGraph_blockFactor measurable_pi_apply iIndepFun_eval_uniformIntMeasure
    S φ hφ (fun _ _ ↦ rfl) (SimpleGraph.intLineGraph.graphPower k) fun u v huv hov ↦ ?_
  rcases Finset.not_disjoint_iff.mp hov with ⟨z, hzu, hzv⟩
  rcases Finset.mem_image.mp hzu with ⟨i, _, hi⟩
  rcases Finset.mem_image.mp hzv with ⟨j, _, hj⟩
  rw [SimpleGraph.graphPower_adj, SimpleGraph.edist_intLineGraph]
  exact ⟨huv, Nat.cast_le.mpr (by omega)⟩

/-- For $1 \le m$, every $m$-block factor law on $\mathbb{Z} \to \alpha$ is $(m - 1)$-independent
with respect to `SimpleGraph.intLineGraph`. -/
theorem IsIntBlockFactorLaw.isKIndependent {α : Type*} [MeasurableSpace α] {m : ℕ}
    {μ : Measure (ℤ → α)} (hm : 1 ≤ m) (h : IsIntBlockFactorLaw m μ) :
    IsKIndependent SimpleGraph.intLineGraph (m - 1) (fun n ω ↦ ω n) μ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact h.isKIndependent_succ

/-- Any forward $m$-block factor of a homogeneous Bernoulli product measure on $\mathbb{Z}$ is an
$m$-block factor law. -/
theorem isIntBlockFactorLaw_of_bernoulliHomMeasure {α : Type*} [MeasurableSpace α]
    (p : unitInterval) {m : ℕ} {f : (Fin m → Bool) → α} (hf : Measurable f) :
    IsIntBlockFactorLaw m ((bernoulliHomMeasure ℤ p).map (blockFactorMap m f)) := by
  have hτ : Measurable (fun u : ℝ ↦ decide (u ≤ (p : ℝ))) := measurable_decide_le (p : ℝ)
  have hT : Measurable (fun (ω : ℤ → ℝ) (n : ℤ) ↦ decide (ω n ≤ (p : ℝ))) :=
    Measurable.of_eval fun n ↦ hτ.comp (measurable_pi_apply n)
  refine ⟨fun x ↦ f (fun i ↦ decide (x i ≤ (p : ℝ))),
    hf.comp (Measurable.of_eval fun i ↦ hτ.comp (measurable_pi_apply i)), ?_⟩
  rw [← map_decide_le_uniformIntMeasure p, Measure.map_map (measurable_blockFactorMap hf) hT]
  rfl

/-- Any backward $(k + 1)$-block factor of a homogeneous Bernoulli product measure on $\mathbb{Z}$
is a $(k + 1)$-block factor law. -/
theorem isIntBlockFactorLaw_of_backwardBlockFactorMap_bernoulliHomMeasure {α : Type*}
    [MeasurableSpace α] (p : unitInterval) {k : ℕ} {f : (Fin (k + 1) → Bool) → α}
    (hf : Measurable f) :
    IsIntBlockFactorLaw (k + 1)
      ((bernoulliHomMeasure ℤ p).map (backwardBlockFactorMap k f)) := by
  let f' : (Fin (k + 1) → Bool) → α := fun x ↦ f (fun i ↦ x i.rev)
  have hf' : Measurable f' := hf.comp (Measurable.of_eval fun i ↦ measurable_pi_apply i.rev)
  have hcomp :
      backwardBlockFactorMap k f = blockFactorMap (k + 1) f' ∘ intCoordShift (-(k : ℤ)) := by
    ext ω n
    simp only [Function.comp_apply, backwardBlockFactorMap_apply, blockFactorMap_apply,
      intCoordShift_apply, f']
    congr 1 with i
    congr 1
    have hrev : (i.rev : ℕ) = k - i.val := by simp [Fin.val_rev]
    have hi : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
    omega
  rw [hcomp,
    ← Measure.map_map (measurable_blockFactorMap hf') (measurable_intCoordShift (-(k : ℤ))),
    (isStationaryIntLaw_bernoulliHomMeasure p).map_intShift (-(k : ℤ))]
  exact isIntBlockFactorLaw_of_bernoulliHomMeasure p hf'

/-- Every homogeneous Bernoulli product measure on $\mathbb{Z} \to \mathrm{Bool}$ is a $1$-block
factor law. -/
theorem isIntBlockFactorLaw_bernoulliHomMeasure (p : unitInterval) :
    IsIntBlockFactorLaw 1 (bernoulliHomMeasure ℤ p) := by
  have hid : blockFactorMap 1 (fun x : Fin 1 → Bool ↦ x 0) = id := by
    ext ω n; simp
  have h := isIntBlockFactorLaw_of_bernoulliHomMeasure p
    (f := fun x : Fin 1 → Bool ↦ x 0) (measurable_pi_apply 0)
  simpa only [hid, Measure.map_id] using h

end UniformBaseAndBlockFactors

/-! ### Nontrivial witnesses and $2$-block vs $1$-block separation -/

section Witnesses

/-- Stationary two-block moving conjunction law on $\mathbb{Z} \to \mathrm{Bool}$, obtained as
the pushforward of `bernoulliHomMeasure ℤ p` under $\omega \mapsto (n \mapsto \omega_n \wedge
\omega_{n + 1})$. -/
noncomputable def intMovingConjLaw (p : unitInterval) : Measure (ℤ → Bool) :=
  (bernoulliHomMeasure ℤ p).map (blockFactorMap 2 fun x : Fin 2 → Bool ↦ x 0 && x 1)

/-- Definitional expansion of `ProbabilityTheory.intMovingConjLaw`. -/
theorem intMovingConjLaw_def (p : unitInterval) :
    intMovingConjLaw p =
      (bernoulliHomMeasure ℤ p).map (blockFactorMap 2 fun x : Fin 2 → Bool ↦ x 0 && x 1) := rfl

/-- For every $p \in [0, 1]$, `ProbabilityTheory.intMovingConjLaw p` is a $2$-block factor law. -/
theorem isIntBlockFactorLaw_two_intMovingConjLaw (p : unitInterval) :
    IsIntBlockFactorLaw 2 (intMovingConjLaw p) := by
  rw [intMovingConjLaw_def]
  exact isIntBlockFactorLaw_of_bernoulliHomMeasure p (measurable_of_countable _)

private lemma bernoulliHomMeasure_int_pi_true (p : unitInterval) (S : Finset ℤ) :
    bernoulliHomMeasure ℤ p ((S : Set ℤ).pi fun _ ↦ ({true} : Set Bool)) =
      (toNNReal p : ℝ≥0∞) ^ S.card := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def,
    Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton true]
  have hsing : bernoulliMeasure true false p ({true} : Set Bool) = (toNNReal p : ℝ≥0∞) :=
    bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by decide)
  simp

/-- For $0 < p < 1$, `ProbabilityTheory.intMovingConjLaw p` is not a $1$-block factor law (its
adjacent coordinates $0$ and $1$ are dependent, with joint `true` mass $p^3 \ne p^4$). -/
theorem not_isIntBlockFactorLaw_one_intMovingConjLaw {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    ¬ IsIntBlockFactorLaw 1 (intMovingConjLaw p) := by
  intro h1
  have _ : IsProbabilityMeasure (intMovingConjLaw p) := h1.isProbabilityMeasure
  have hindep : iIndepFun (fun (n : ℤ) (ω : ℤ → Bool) ↦ ω n) (intMovingConjLaw p) :=
    (isKIndependent_zero_iff.mp h1.isKIndependent_succ).2
  have h01 : IndepFun (fun ω : ℤ → Bool ↦ ω 0) (fun ω : ℤ → Bool ↦ ω 1) (intMovingConjLaw p) :=
    hindep.indepFun (by decide : (0 : ℤ) ≠ 1)
  have hmul := h01.measure_inter_preimage_eq_mul {true} {true}
    (measurableSet_singleton true) (measurableSet_singleton true)
  let Φ : (ℤ → Bool) → (ℤ → Bool) := blockFactorMap 2 fun x : Fin 2 → Bool ↦ x 0 && x 1
  have hΦ : Measurable Φ := measurable_blockFactorMap (measurable_of_countable _)
  have hm0 : MeasurableSet ((fun ω : ℤ → Bool ↦ ω 0) ⁻¹' ({true} : Set Bool)) :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  have hm1 : MeasurableSet ((fun ω : ℤ → Bool ↦ ω 1) ⁻¹' ({true} : Set Bool)) :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 1)
  have hpre0 : Φ ⁻¹' ((fun ω : ℤ → Bool ↦ ω 0) ⁻¹' ({true} : Set Bool)) =
      (({0, 1} : Finset ℤ) : Set ℤ).pi fun _ ↦ ({true} : Set Bool) := by
    ext ω; simp [Φ]
  have hpre1 : Φ ⁻¹' ((fun ω : ℤ → Bool ↦ ω 1) ⁻¹' ({true} : Set Bool)) =
      (({1, 2} : Finset ℤ) : Set ℤ).pi fun _ ↦ ({true} : Set Bool) := by
    ext ω; simp [Φ]
  have hpre01 : Φ ⁻¹' ((fun ω : ℤ → Bool ↦ ω 0) ⁻¹' ({true} : Set Bool) ∩
        (fun ω : ℤ → Bool ↦ ω 1) ⁻¹' ({true} : Set Bool)) =
      (({0, 1, 2} : Finset ℤ) : Set ℤ).pi fun _ ↦ ({true} : Set Bool) := by
    ext ω; simp [Φ, and_assoc]
  rw [intMovingConjLaw_def] at hmul
  rw [Measure.map_apply hΦ (hm0.inter hm1), Measure.map_apply hΦ hm0, Measure.map_apply hΦ hm1,
    hpre01, hpre0, hpre1, bernoulliHomMeasure_int_pi_true, bernoulliHomMeasure_int_pi_true,
    bernoulliHomMeasure_int_pi_true] at hmul
  have hc0 : ({0, 1} : Finset ℤ).card = 2 := by decide
  have hc1 : ({1, 2} : Finset ℤ).card = 2 := by decide
  have hc01 : ({0, 1, 2} : Finset ℤ).card = 3 := by decide
  rw [hc0, hc1, hc01] at hmul
  have hreal := congrArg ENNReal.toReal hmul
  have hcoe : ((toNNReal p : NNReal) : ℝ) = (p : ℝ) := rfl
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, hcoe] at hreal
  have hlt : (p : ℝ) ^ 2 * (p : ℝ) ^ 2 < (p : ℝ) ^ 3 := by
    calc (p : ℝ) ^ 2 * (p : ℝ) ^ 2 = (p : ℝ) ^ 3 * (p : ℝ) := by ring
      _ < (p : ℝ) ^ 3 * 1 := mul_lt_mul_of_pos_left hp1 (pow_pos hp0 3)
      _ = (p : ℝ) ^ 3 := mul_one _
  linarith

/-- Nontrivial positive witness for `ProbabilityTheory.IsStationaryIntLaw` on `ℤ → Bool`. -/
theorem exists_nontrivial_isStationaryIntLaw :
    ∃ (α : Type) (_ : Nontrivial α) (_ : MeasurableSpace α) (μ : Measure (ℤ → α)),
      IsStationaryIntLaw μ := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  exact ⟨Bool, inferInstance, inferInstance, bernoulliHomMeasure ℤ half,
    isStationaryIntLaw_bernoulliHomMeasure half⟩

/-- Nontrivial negative witness for `ProbabilityTheory.IsStationaryIntLaw`: a Dirac probability
measure on `ℤ → Bool` concentrated on a non-constant sequence fails shift invariance. -/
theorem exists_nontrivial_not_isStationaryIntLaw :
    ∃ (α : Type) (_ : Nontrivial α) (_ : MeasurableSpace α) (μ : Measure (ℤ → α)),
      IsProbabilityMeasure μ ∧ ¬ IsStationaryIntLaw μ := by
  let ω₀ : ℤ → Bool := fun n ↦ decide (n = 0)
  refine ⟨Bool, inferInstance, inferInstance, Measure.dirac ω₀, inferInstance, fun h ↦ ?_⟩
  have heq := h.map_eval_eq 0 1
  rw [Measure.map_dirac' (measurable_pi_apply 0), Measure.map_dirac' (measurable_pi_apply 1)] at heq
  have hval := congrArg (fun ν : Measure Bool ↦ ν {true}) heq
  simp [ω₀] at hval

/-- Nontrivial positive and separation witness for `ProbabilityTheory.IsIntBlockFactorLaw`: the
stationary moving conjunction law on `ℤ → Bool` at $p = 1 / 2$ is a $2$-block factor law but not a
$1$-block factor law. -/
theorem exists_nontrivial_isIntBlockFactorLaw :
    ∃ (α : Type) (_ : Nontrivial α) (_ : MeasurableSpace α) (μ : Measure (ℤ → α)),
      IsStationaryIntLaw μ ∧ IsIntBlockFactorLaw 2 μ ∧ ¬ IsIntBlockFactorLaw 1 μ := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h2 : IsIntBlockFactorLaw 2 (intMovingConjLaw half) :=
    isIntBlockFactorLaw_two_intMovingConjLaw half
  exact ⟨Bool, inferInstance, inferInstance, intMovingConjLaw half, h2.isStationaryIntLaw, h2,
    not_isIntBlockFactorLaw_one_intMovingConjLaw (by norm_num [half]) (by norm_num [half])⟩

/-- Nontrivial negative witness for `ProbabilityTheory.IsIntBlockFactorLaw`: the stationary
all-equal Bernoulli($1 / 2$) mixture on `ℤ → Bool` fails `IsIntBlockFactorLaw m` for every
$m \in \mathbb{N}$. -/
theorem exists_nontrivial_not_isIntBlockFactorLaw :
    ∃ (α : Type) (_ : Nontrivial α) (_ : MeasurableSpace α) (μ : Measure (ℤ → α)),
      IsStationaryIntLaw μ ∧ ∀ m : ℕ, ¬ IsIntBlockFactorLaw m μ := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure (ℤ → Bool) := bernoulliMeasure (fun _ : ℤ ↦ true) (fun _ : ℤ ↦ false) half
  have hstat : IsStationaryIntLaw μ := by
    refine ⟨inferInstance, fun k ↦ ?_⟩
    rw [map_bernoulliMeasure' _ _ (measurable_intCoordShift k)]
    rfl
  refine ⟨Bool, inferInstance, inferInstance, μ, hstat, fun m hm ↦ ?_⟩
  have hkind : IsKIndependent SimpleGraph.intLineGraph m (fun n ω ↦ ω n) μ :=
    (hm.mono (Nat.le_succ m)).isKIndependent_succ
  have hdep := isKIndependent_iff_isStrongDependencyGraph.mp hkind
  have hnotadj : ¬ (SimpleGraph.intLineGraph.graphPower m).Adj 0 ((m + 1 : ℕ) : ℤ) := by
    rw [SimpleGraph.graphPower_adj, SimpleGraph.edist_intLineGraph]
    push Not
    intro _
    exact_mod_cast (by omega : m < (0 - ((m + 1 : ℕ) : ℤ)).natAbs)
  have hind : IndepFun (fun ω : ℤ → Bool ↦ ω 0) (fun ω : ℤ → Bool ↦ ω ((m + 1 : ℕ) : ℤ)) μ :=
    hdep.indepFun hnotadj (by omega)
  have hmul := hind.measure_inter_preimage_eq_mul {true} {true}
    (measurableSet_singleton true) (measurableSet_singleton true)
  have hm0 : MeasurableSet ((fun ω : ℤ → Bool ↦ ω 0) ⁻¹' ({true} : Set Bool)) :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  have hm1 : MeasurableSet ((fun ω : ℤ → Bool ↦ ω ((m + 1 : ℕ) : ℤ)) ⁻¹' ({true} : Set Bool)) :=
    (measurableSet_singleton true).preimage (measurable_pi_apply ((m + 1 : ℕ) : ℤ))
  have hA : μ ((fun ω : ℤ → Bool ↦ ω 0) ⁻¹' ({true} : Set Bool)) = (toNNReal half : ℝ≥0∞) :=
    bernoulliMeasure_apply_of_mem_of_notMem half hm0 rfl (by simp)
  have hB : μ ((fun ω : ℤ → Bool ↦ ω ((m + 1 : ℕ) : ℤ)) ⁻¹' ({true} : Set Bool)) =
      (toNNReal half : ℝ≥0∞) :=
    bernoulliMeasure_apply_of_mem_of_notMem half hm1 rfl (by simp)
  have hAB : μ ((fun ω : ℤ → Bool ↦ ω 0) ⁻¹' ({true} : Set Bool) ∩
      (fun ω : ℤ → Bool ↦ ω ((m + 1 : ℕ) : ℤ)) ⁻¹' ({true} : Set Bool)) =
      (toNNReal half : ℝ≥0∞) :=
    bernoulliMeasure_apply_of_mem_of_notMem half (hm0.inter hm1) ⟨rfl, rfl⟩ (by simp)
  rw [hAB, hA, hB] at hmul
  have hreal := congrArg ENNReal.toReal hmul
  simp [half] at hreal

end Witnesses

end ProbabilityTheory
