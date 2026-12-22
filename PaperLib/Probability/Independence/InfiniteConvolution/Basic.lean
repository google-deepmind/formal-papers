module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Probability.Coupling.MaximalCoupling
import PaperLib.Probability.Independence.KolmogorovMaximal.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Sequential Convolutions, Infinite Convolutions, and Lévy's Equivalence Theorem

Foundational theory of finite uniform discrete measures (`ProbabilityTheory.uniformOn`), sequential
convolutions `MeasureTheory.seqConv`, infinite convolutions (`MeasureTheory.HasInfiniteConv`,
`MeasureTheory.InfiniteConvExists`, `MeasureTheory.infiniteConv`), Lévy's equivalence theorem for
independent random vectors on finite-dimensional real inner product spaces, and total variation
coupling bounds for infinite convolutions.

## Main declarations

* `uniformOn_finset_eq_finset_sum_dirac`, `memLp_uniformOn_finset`, `charFun_uniformOn_finset`,
  `uniformOn_finset_conv_eq_map_prod`, `uniformOn_finset_conv_of_injOn_add`: finite uniform bridges.
* `seqConv`, `HasInfiniteConv`, `InfiniteConvExists`, `infiniteConv`, `charFun_seqConv`,
  `seqConv_eq_map_sum_range`, `HasInfiniteConv.unique`, `HasInfiniteConv.map_continuousLinearMap`.
* `hasInfiniteConv_of_ae_exists_tendsto`, `ae_exists_tendsto_of_hasInfiniteConv`,
  `infiniteConvExists_iff_ae_exists_tendsto`, `HasInfiniteConv.exists_tail`: Lévy's equivalence
  theorem and tail factorization.
* `tvDist_le_two_mul_tsum_measureReal_ne_of_hasInfiniteConv`,
  `tvDist_tail_le_two_mul_tsum_measureReal_ne`: total variation coupling bounds.
* `hasInfiniteConv_dirac_geometric`, `not_infiniteConvExists_dirac_const`: nontrivial witnesses.
-/

public section
noncomputable section

open ProbabilityTheory Filter Set BoundedContinuousFunction
open scoped Topology ENNReal NNReal RealInnerProductSpace Finset

namespace MeasureTheory

/-! ### Uniform Discrete Measures on Finite Sets -/

section UniformOnFinset
variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- On any finite set `A`, `uniformOn A` equals the normalized sum of Dirac measures. -/
theorem uniformOn_finset_eq_finset_sum_dirac (A : Finset α) :
    uniformOn (A : Set α) = (#A : ℝ≥0∞)⁻¹ • ∑ a ∈ A, Measure.dirac a := by
  rw [Finset.uniformOn_coe_finset_eq_uniformOfFinset, Measure.uniformOfFinset, Finset.smul_sum]

/-- The uniform measure on a nonempty finite set is a probability measure. -/
theorem isProbabilityMeasure_uniformOn_finset {A : Finset α} (hA : A.Nonempty) :
    IsProbabilityMeasure (uniformOn (A : Set α)) :=
  isProbabilityMeasure_uniformOn A.finite_toSet hA.to_set

/-- Every function into a normed additive commutative group lies in `ℒ^p` against `uniformOn A`. -/
theorem memLp_uniformOn_finset {F : Type*} [NormedAddCommGroup F] (A : Finset α) (f : α → F)
    (p : ℝ≥0∞) : MemLp f p (uniformOn (A : Set α)) := by
  rcases A.eq_empty_or_nonempty with rfl | hA; · simp
  have := isProbabilityMeasure_uniformOn_finset hA
  have hmeas : AEStronglyMeasurable f (uniformOn (A : Set α)) := by
    rw [Finset.uniformOn_coe_finset_eq_uniformOfFinset, Measure.uniformOfFinset,
      ← Measure.sum_coe_finset]
    exact aestronglyMeasurable_sum_measure_iff.mpr fun _ ↦
      aestronglyMeasurable_dirac.smul_measure _
  refine MemLp.of_bound hmeas (A.sup' hA fun a ↦ ‖f a‖) ?_
  rw [Finset.uniformOn_coe_finset_eq_uniformOfFinset, Measure.uniformOfFinset,
    ae_finsetSum_measure_iff]
  intro a ha; refine Measure.ae_smul_measure ?_ _
  rw [ae_dirac_eq]; exact Finset.le_sup' (fun b ↦ ‖f b‖) ha

/-- Pushforward of `uniformOn A` along a map injective on `A` equals `uniformOn (f '' A)`. -/
theorem map_uniformOn_finset_of_injOn [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : α → β} {A : Finset α} (hf : Set.InjOn f (A : Set α)) :
    (uniformOn (A : Set α)).map f = uniformOn (f '' (A : Set α)) := hf.bijOn_image.map_uniformOn

/-- Characteristic function of `uniformOn A` in a real inner product space (also `A = ∅`). -/
theorem charFun_uniformOn_finset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (A : Finset E) (t : E) :
    charFun (uniformOn (A : Set E)) t =
      (#A : ℂ)⁻¹ * ∑ a ∈ A, Complex.exp (⟪a, t⟫ * Complex.I) := by
  rw [charFun_apply, Finset.integral_uniformOn_finset]; simp [Complex.real_smul]

/-- The product of `uniformOn A` and `uniformOn B` equals `uniformOn` on `A ×ˢ B`. -/
theorem uniformOn_finset_prod [MeasurableSpace β] [MeasurableSingletonClass β]
    (A : Finset α) (B : Finset β) :
    (uniformOn (A : Set α)).prod (uniformOn (B : Set β)) =
      uniformOn ((A ×ˢ B : Finset (α × β)) : Set (α × β)) := by
  rcases A.eq_empty_or_nonempty with rfl | hA; · simp
  rcases B.eq_empty_or_nonempty with rfl | hB; · simp
  have := isProbabilityMeasure_uniformOn_finset hA
  have := isProbabilityMeasure_uniformOn_finset hB
  refine Measure.prod_eq fun s t hs ht ↦ ?_; classical
  simp only [uniformOn_finset_eq_finset_sum_dirac, _root_.smul_apply, smul_eq_mul,
    _root_.sum_apply, Measure.dirac_apply' _ (hs.prod ht), Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ ht]
  have hcard : (#(A ×ˢ B) : ℝ≥0∞)⁻¹ = (#A : ℝ≥0∞)⁻¹ * (#B : ℝ≥0∞)⁻¹ := by
    rw [Finset.card_product, Nat.cast_mul, ENNReal.mul_inv
      (Or.inl (Nat.cast_ne_zero.mpr hA.card_pos.ne')) (Or.inl (by finiteness))]
  have hind (a : α) (b : β) : (s ×ˢ t).indicator (1 : α × β → ℝ≥0∞) (a, b) =
      s.indicator (1 : α → ℝ≥0∞) a * t.indicator (1 : β → ℝ≥0∞) b := by
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;> simp [ha, hb]
  rw [hcard, Finset.sum_product]; simp_rw [hind, ← Finset.mul_sum, ← Finset.sum_mul]; ring

/-- Additive convolution of two finite uniform measures as pushforward of `uniformOn (A ×ˢ B)`. -/
theorem uniformOn_finset_conv_eq_map_prod {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (A B : Finset E) :
    (uniformOn (A : Set E)) ∗ (uniformOn (B : Set E)) =
      (uniformOn ((A ×ˢ B : Finset (E × E)) : Set (E × E))).map (fun p : E × E ↦ p.1 + p.2) := by
  rw [Measure.conv, uniformOn_finset_prod]

/-- Explicit Dirac-sum formula for the additive convolution of two finite uniform measures. -/
theorem uniformOn_finset_conv_eq_sum_dirac {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [MeasurableAdd₂ E] (A B : Finset E) :
    (uniformOn (A : Set E)) ∗ (uniformOn (B : Set E)) =
      ((#A * #B : ℕ) : ℝ≥0∞)⁻¹ • ∑ p ∈ A ×ˢ B, Measure.dirac (p.1 + p.2) := by
  rw [uniformOn_finset_conv_eq_map_prod, uniformOn_finset_eq_finset_sum_dirac,
    Finset.card_product, Measure.map_smul _ measurable_add.aemeasurable]
  congr 1; rw [← Measure.sum_coe_finset, Measure.map_sum measurable_add.aemeasurable,
    ← Measure.sum_coe_finset]
  congr 1; funext p; exact Measure.map_dirac' measurable_add p.val

/-- When addition is injective on `A ×ˢ B`, `(uniformOn A) ∗ (uniformOn B)` is `uniformOn` of
the pairwise-sum image set. -/
theorem uniformOn_finset_conv_of_injOn_add {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {A B : Finset E}
    (hinj : ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    (uniformOn (A : Set E)) ∗ (uniformOn (B : Set E)) =
      uniformOn ((fun p : E × E ↦ p.1 + p.2) '' ((A ×ˢ B : Finset (E × E)) : Set (E × E))) := by
  rw [uniformOn_finset_conv_eq_map_prod]
  refine map_uniformOn_finset_of_injOn fun p hp q hq hpq ↦ ?_
  rw [Finset.mem_coe, Finset.mem_product] at hp hq
  exact Prod.ext_iff.mpr (hinj p.1 hp.1 p.2 hp.2 q.1 hq.1 q.2 hq.2 hpq)

/-- Finset-image specialization of `uniformOn_finset_conv_of_injOn_add`. -/
theorem uniformOn_finset_conv_eq_uniformOn_image_add {E : Type*} [AddCommMonoid E]
    [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] {A B : Finset E}
    (hinj : ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    (uniformOn (A : Set E)) ∗ (uniformOn (B : Set E)) =
      uniformOn (((A ×ˢ B).image fun p ↦ p.1 + p.2 : Finset E) : Set E) := by
  simpa only [Finset.coe_image] using uniformOn_finset_conv_of_injOn_add hinj
end UniformOnFinset

/-! ### Sequential Convolutions -/

section SeqConv
variable {E : Type*} [AddCommMonoid E] [MeasurableSpace E]

/-- The `n`-th sequential additive convolution `η 0 ∗ ⋯ ∗ η (n - 1)`, with `seqConv η 0 = dirac 0`.
-/
def seqConv (η : ℕ → Measure E) : ℕ → Measure E
  | 0 => Measure.dirac 0
  | k + 1 => seqConv η k ∗ η k

@[simp, grind =] theorem seqConv_zero (η : ℕ → Measure E) : seqConv η 0 = Measure.dirac 0 := by rfl

@[simp, grind =] theorem seqConv_succ (η : ℕ → Measure E) (k : ℕ) :
    seqConv η (k + 1) = seqConv η k ∗ η k := by rfl

/-- One-step sequential convolution `seqConv η 1 = η 0`. -/
theorem seqConv_one [MeasurableAdd₂ E] (η : ℕ → Measure E) [SFinite (η 0)] :
    seqConv η 1 = η 0 := by simp [seqConv_succ, seqConv_zero]

/-- Sequential convolution of s-finite measures is s-finite. -/
instance instSFiniteSeqConv (η : ℕ → Measure E) [∀ k, SFinite (η k)] :
    ∀ n, SFinite (seqConv η n)
  | 0 => by rw [seqConv_zero]; infer_instance
  | k + 1 => by have := instSFiniteSeqConv η k; rw [seqConv_succ]; infer_instance

/-- Sequential convolution of finite measures is finite. -/
instance instIsFiniteMeasureSeqConv (η : ℕ → Measure E) [∀ k, IsFiniteMeasure (η k)] :
    ∀ n, IsFiniteMeasure (seqConv η n)
  | 0 => by rw [seqConv_zero]; infer_instance
  | k + 1 => by have := instIsFiniteMeasureSeqConv η k; rw [seqConv_succ]; infer_instance

/-- Sequential convolution of probability measures is a probability measure. -/
theorem isProbabilityMeasure_seqConv {η : ℕ → Measure E}
    (hη : ∀ k, IsProbabilityMeasure (η k)) : ∀ n, IsProbabilityMeasure (seqConv η n)
  | 0 => by rw [seqConv_zero]; infer_instance
  | k + 1 => by
      have := isProbabilityMeasure_seqConv hη k; have := hη k; rw [seqConv_succ]; infer_instance

/-- Typeclass instance for `isProbabilityMeasure_seqConv`. -/
instance instIsProbabilityMeasureSeqConv (η : ℕ → Measure E) [∀ k, IsProbabilityMeasure (η k)]
    (n : ℕ) : IsProbabilityMeasure (seqConv η n) := isProbabilityMeasure_seqConv inferInstance n

/-- Sequential convolution of Dirac measures equals the Dirac measure at the partial sum. -/
@[simp] theorem seqConv_dirac [MeasurableAdd₂ E] (x : ℕ → E) :
    ∀ n, seqConv (fun k ↦ Measure.dirac (x k)) n = Measure.dirac (∑ k ∈ Finset.range n, x k)
  | 0 => by simp
  | k + 1 => by
      rw [seqConv_succ, seqConv_dirac x k, Finset.sum_range_succ, Measure.dirac_conv_dirac]

/-- Additivity of sequential convolutions: `seqConv η (m + n)` factors at index `m`. -/
theorem seqConv_add [MeasurableAdd₂ E] (η : ℕ → Measure E) [∀ k, SFinite (η k)] (m : ℕ) :
    ∀ n, seqConv η (m + n) = seqConv η m ∗ seqConv (fun j ↦ η (m + j)) n
  | 0 => by simp
  | k + 1 => by
      rw [← Nat.add_assoc, seqConv_succ, seqConv_add η m k, seqConv_succ, Measure.conv_assoc]

/-- For mutually independent `AEMeasurable` random elements `X k` with laws `η k`, the law of the
`n`-th partial sum equals `seqConv η n`. -/
theorem seqConv_eq_map_sum_range [MeasurableAdd₂ E] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → E} {η : ℕ → Measure E}
    (hX : ∀ k, AEMeasurable (X k) P) (hind : iIndepFun X P) (hη : ∀ k, P.map (X k) = η k) :
    ∀ n, seqConv η n = P.map (fun ω ↦ ∑ k ∈ Finset.range n, X k ω)
  | 0 => by have := hind.isProbabilityMeasure; simp [Measure.map_const]
  | k + 1 => by
      have := hind.isProbabilityMeasure
      rw [seqConv_succ, seqConv_eq_map_sum_range hX hind hη k, ← hη k]
      have hsum_meas : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range k, X i ω) P :=
        Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i
      have hind_pair : IndepFun (fun ω ↦ ∑ i ∈ Finset.range k, X i ω) (X k) P := by
        let X' : ℕ → Ω → E := fun i ↦ (hX i).mk (X i)
        have hf := (hind.congr fun i ↦ (hX i).ae_eq_mk).indepFun_finset (Finset.range k) {k}
          (by simp) fun i ↦ (hX i).measurable_mk
        have hcomp : IndepFun (fun ω ↦ ∑ i ∈ Finset.range k, X' i ω) (X' k) P :=
          (hf.comp (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
            (measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset ℕ)))).congr
            (EventuallyEq.of_eq (funext fun ω ↦ Finset.sum_coe_sort _ (fun i ↦ X' i ω))) .rfl
        refine hcomp.congr ?_ (hX k).ae_eq_mk.symm
        filter_upwards [ae_all_iff.mpr fun i ↦ (hX i).ae_eq_mk.symm] with ω hω
        exact Finset.sum_congr rfl fun i _ ↦ hω i
      rw [← hind_pair.map_add_eq_map_conv_map₀ hsum_meas (hX k)]
      congr 1 with ω; exact (Finset.sum_range_succ (fun i ↦ X i ω) k).symm

/-- Pushing `seqConv η n` forward along a measurable additive monoid homomorphism distributes. -/
theorem seqConv_map_addMonoidHom {F : Type*} [AddCommMonoid F] [MeasurableSpace F]
    [MeasurableAdd₂ E] [MeasurableAdd₂ F] {η : ℕ → Measure E} [∀ k, SFinite (η k)]
    (L : E →+ F) (hL : Measurable L) :
    ∀ n, (seqConv η n).map L = seqConv (fun k ↦ (η k).map L) n
  | 0 => by rw [seqConv_zero, seqConv_zero, Measure.map_dirac' hL, map_zero]
  | k + 1 => by
      rw [seqConv_succ, seqConv_succ, Measure.map_conv_addMonoidHom L hL,
        seqConv_map_addMonoidHom L hL k]

/-- Pushing `seqConv η n` forward along a continuous linear map distributes over the factors. -/
theorem seqConv_map_continuousLinearMap {F : Type*} [AddCommMonoid F]
    [Module ℝ E] [Module ℝ F] [TopologicalSpace E] [TopologicalSpace F]
    [MeasurableAdd₂ E] [MeasurableSpace F] [MeasurableAdd₂ F]
    [OpensMeasurableSpace E] [BorelSpace F]
    {η : ℕ → Measure E} [∀ k, SFinite (η k)] (T : E →L[ℝ] F) (n : ℕ) :
    (seqConv η n).map T = seqConv (fun k ↦ (η k).map T) n :=
  seqConv_map_addMonoidHom (T : E →+ F) T.continuous.measurable n

end SeqConv

section CharFunSeqConv
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The characteristic function of `seqConv η n` is `∏ k ∈ Finset.range n, charFun (η k) t`. -/
@[simp] theorem charFun_seqConv (η : ℕ → Measure E) [∀ k, IsFiniteMeasure (η k)] (t : E) :
    ∀ n, charFun (seqConv η n) t = ∏ k ∈ Finset.range n, charFun (η k) t
  | 0 => by simp
  | k + 1 => by rw [seqConv_succ, charFun_conv, charFun_seqConv η t k, Finset.prod_range_succ]
end CharFunSeqConv

/-! ### Infinite Convolutions: Predicate, Choice Function, and Uniqueness -/

section InfiniteConvDefs
variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- `HasInfiniteConv η μ` asserts that each `η k` and `μ` are probability measures and
`seqConv η n` converges weakly to `μ`. -/
def HasInfiniteConv (η : ℕ → Measure E) (μ : Measure E) : Prop :=
  ∃ (hη : ∀ k, IsProbabilityMeasure (η k)) (hμ : IsProbabilityMeasure μ),
    Tendsto (fun n ↦ @Measure.toProbabilityMeasure E _ (seqConv η n)
      (isProbabilityMeasure_seqConv hη n)) atTop (𝓝 (@Measure.toProbabilityMeasure E _ μ hμ))

theorem hasInfiniteConv_def (η : ℕ → Measure E) (μ : Measure E) :
    HasInfiniteConv η μ =
      ∃ (hη : ∀ k, IsProbabilityMeasure (η k)) (hμ : IsProbabilityMeasure μ),
        Tendsto (fun n ↦ @Measure.toProbabilityMeasure E _ (seqConv η n)
          (isProbabilityMeasure_seqConv hη n))
          atTop (𝓝 (@Measure.toProbabilityMeasure E _ μ hμ)) := by rfl

@[grind =] theorem hasInfiniteConv_iff {η : ℕ → Measure E} {μ : Measure E} :
    HasInfiniteConv η μ ↔
      ∃ (hη : ∀ k, IsProbabilityMeasure (η k)) (hμ : IsProbabilityMeasure μ),
        Tendsto (fun n ↦ @Measure.toProbabilityMeasure E _ (seqConv η n)
          (isProbabilityMeasure_seqConv hη n))
          atTop (𝓝 (@Measure.toProbabilityMeasure E _ μ hμ)) := by rfl

/-- Every factor measure of a convergent infinite convolution is a probability measure. -/
theorem HasInfiniteConv.isProbabilityMeasure_factor {η : ℕ → Measure E} {μ : Measure E}
    (h : HasInfiniteConv η μ) (k : ℕ) : IsProbabilityMeasure (η k) :=
  let ⟨hη, _, _⟩ := hasInfiniteConv_iff.mp h; hη k

/-- The limit measure of a convergent infinite convolution is a probability measure. -/
theorem HasInfiniteConv.isProbabilityMeasure_limit {η : ℕ → Measure E} {μ : Measure E}
    (h : HasInfiniteConv η μ) : IsProbabilityMeasure μ :=
  let ⟨_, hμ, _⟩ := hasInfiniteConv_iff.mp h; hμ

/-- Weak-convergence characterization of `HasInfiniteConv η μ` given probability instances. -/
theorem hasInfiniteConv_iff_tendsto {η : ℕ → Measure E} {μ : Measure E}
    [∀ k, IsProbabilityMeasure (η k)] [IsProbabilityMeasure μ] :
    HasInfiniteConv η μ ↔
      Tendsto (fun n ↦ (seqConv η n).toProbabilityMeasure) atTop (𝓝 μ.toProbabilityMeasure) := by
  rw [hasInfiniteConv_iff]; exact ⟨fun ⟨_, _, ht⟩ ↦ ht, fun ht ↦ ⟨inferInstance, inferInstance, ht⟩⟩

/-- Bounded-continuous integral characterization of `HasInfiniteConv`. -/
theorem hasInfiniteConv_iff_tendsto_integral {η : ℕ → Measure E} {μ : Measure E} :
    HasInfiniteConv η μ ↔
      (∀ k, IsProbabilityMeasure (η k)) ∧ IsProbabilityMeasure μ ∧
        ∀ f : E →ᵇ ℝ, Tendsto (fun n ↦ ∫ x, f x ∂seqConv η n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  rw [hasInfiniteConv_iff]
  exact ⟨fun ⟨hη, hμ, ht⟩ ↦ ⟨hη, hμ, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht⟩,
    fun ⟨hη, hμ, hint⟩ ↦ ⟨hη, hμ, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hint⟩⟩

/-- `InfiniteConvExists η` asserts that `seqConv η n` admits a weak limit `μ`. -/
def InfiniteConvExists (η : ℕ → Measure E) : Prop := ∃ μ, HasInfiniteConv η μ

theorem infiniteConvExists_def (η : ℕ → Measure E) :
    InfiniteConvExists η = ∃ μ, HasInfiniteConv η μ := by rfl

@[simp, grind =] theorem infiniteConvExists_iff {η : ℕ → Measure E} :
    InfiniteConvExists η ↔ ∃ μ, HasInfiniteConv η μ := by rfl

/-- Canonical infinite convolution measure, defaulting to `0` when `InfiniteConvExists η` fails. -/
def infiniteConv (η : ℕ → Measure E) : Measure E :=
  @dite _ (InfiniteConvExists η) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (infiniteConvExists_iff.mp h)) (fun _ ↦ 0)

theorem infiniteConv_def (η : ℕ → Measure E) :
    infiniteConv η =
      @dite _ (InfiniteConvExists η) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (infiniteConvExists_iff.mp h)) (fun _ ↦ 0) := by rfl

/-- When `InfiniteConvExists η` holds, `infiniteConv η` satisfies `HasInfiniteConv η`. -/
theorem hasInfiniteConv_infiniteConv {η : ℕ → Measure E} (h : InfiniteConvExists η) :
    HasInfiniteConv η (infiniteConv η) := by
  rw [infiniteConv_def]; split_ifs; exact Classical.choose_spec (infiniteConvExists_iff.mp h)

/-- When `InfiniteConvExists η` fails, `infiniteConv η` defaults to `0`. -/
theorem infiniteConv_of_not_exists {η : ℕ → Measure E} (h : ¬ InfiniteConvExists η) :
    infiniteConv η = 0 := by rw [infiniteConv_def]; split_ifs; rfl

/-- When `InfiniteConvExists η` holds, `infiniteConv η` is a probability measure. -/
theorem isProbabilityMeasure_infiniteConv {η : ℕ → Measure E} (h : InfiniteConvExists η) :
    IsProbabilityMeasure (infiniteConv η) :=
  (hasInfiniteConv_infiniteConv h).isProbabilityMeasure_limit

/-- Uniqueness of the infinite convolution when the weak topology is Hausdorff. -/
theorem HasInfiniteConv.unique [HasOuterApproxClosed E] [BorelSpace E]
    {η : ℕ → Measure E} {μ₁ μ₂ : Measure E}
    (h₁ : HasInfiniteConv η μ₁) (h₂ : HasInfiniteConv η μ₂) : μ₁ = μ₂ := by
  rcases hasInfiniteConv_iff.mp h₁ with ⟨_, _, ht₁⟩
  rcases hasInfiniteConv_iff.mp h₂ with ⟨_, _, ht₂⟩
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique ht₁ ht₂)

/-- Any limit of an infinite convolution equals `infiniteConv η`. -/
theorem HasInfiniteConv.eq_infiniteConv [HasOuterApproxClosed E] [BorelSpace E]
    {η : ℕ → Measure E} {μ : Measure E} (h : HasInfiniteConv η μ) : μ = infiniteConv η :=
  h.unique (hasInfiniteConv_infiniteConv (infiniteConvExists_iff.mpr ⟨μ, h⟩))

/-- Pushing an infinite convolution forward along a continuous linear map preserves convergence. -/
theorem HasInfiniteConv.map_continuousLinearMap {F : Type*} [AddCommMonoid F]
    [Module ℝ E] [Module ℝ F] [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    [MeasurableAdd₂ E] [MeasurableAdd₂ F]
    {η : ℕ → Measure E} {μ : Measure E} (h : HasInfiniteConv η μ) (T : E →L[ℝ] F) :
    HasInfiniteConv (fun k ↦ (η k).map T) (μ.map T) := by
  have := h.isProbabilityMeasure_factor; have := h.isProbabilityMeasure_limit
  rw [hasInfiniteConv_iff_tendsto_integral] at h ⊢
  refine ⟨fun _ ↦ inferInstance, inferInstance, fun g ↦ ?_⟩
  simp_rw [show ∀ n, ∫ y, g y ∂seqConv (fun k ↦ (η k).map T) n =
      ∫ x, g.compContinuous ⟨T, T.continuous⟩ x ∂seqConv η n from fun n ↦ by
    rw [← seqConv_map_continuousLinearMap T n,
      integral_map T.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]; rfl]
  rw [integral_map T.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  exact h.2.2 (g.compContinuous ⟨T, T.continuous⟩)

/-- Existence of an infinite convolution is invariant under continuous linear equivalences. -/
theorem infiniteConvExists_map_continuousLinearEquiv_iff {F : Type*} [AddCommMonoid F]
    [Module ℝ E] [Module ℝ F] [TopologicalSpace F] [MeasurableSpace F]
    [BorelSpace E] [BorelSpace F] [MeasurableAdd₂ E] [MeasurableAdd₂ F]
    (η : ℕ → Measure E) (e : E ≃L[ℝ] F) :
    InfiniteConvExists (fun k ↦ (η k).map e) ↔ InfiniteConvExists η := by
  refine ⟨fun ⟨ν, hν⟩ ↦ ⟨ν.map (e.symm : F →L[ℝ] E), ?_⟩,
    fun ⟨μ, hμ⟩ ↦ ⟨μ.map (e : E →L[ℝ] F), hμ.map_continuousLinearMap (e : E →L[ℝ] F)⟩⟩
  have hfun : (fun k ↦ ((η k).map e).map (e.symm : F →L[ℝ] E)) = η := funext fun k ↦ by
    rw [Measure.map_map (e.symm : F →L[ℝ] E).continuous.measurable e.continuous.measurable,
      show (⇑(e.symm : F →L[ℝ] E) ∘ ⇑e) = id from funext e.symm_apply_apply, Measure.map_id]
  exact hfun ▸ hν.map_continuousLinearMap (e.symm : F →L[ℝ] E)
end InfiniteConvDefs

section InfiniteConvCharFun
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a convergent infinite convolution on a second-countable inner product space, partial
products of characteristic functions converge pointwise to `charFun μ`. -/
theorem HasInfiniteConv.tendsto_prod_charFun [SecondCountableTopology E]
    {η : ℕ → Measure E} {μ : Measure E} (h : HasInfiniteConv η μ) (t : E) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range n, charFun (η k) t) atTop (𝓝 (charFun μ t)) := by
  rcases hasInfiniteConv_iff.mp h with ⟨hη, _, ht⟩
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht
    (innerProbChar t)
  simp only [← charFun_eq_integral_innerProbChar, Measure.coe_toProbabilityMeasure] at h1
  simpa only [charFun_seqConv η t] using h1

/-- On a finite-dimensional real inner product space, `HasInfiniteConv η μ` is equivalent to
pointwise convergence of partial products of characteristic functions to `charFun μ`. -/
theorem hasInfiniteConv_iff_tendsto_prod_charFun [FiniteDimensional ℝ E]
    {η : ℕ → Measure E} {μ : Measure E} :
    HasInfiniteConv η μ ↔
      (∀ k, IsProbabilityMeasure (η k)) ∧ IsProbabilityMeasure μ ∧
        ∀ t : E, Tendsto (fun n ↦ ∏ k ∈ Finset.range n, charFun (η k) t) atTop
          (𝓝 (charFun μ t)) := by
  refine ⟨fun h ↦ ⟨h.isProbabilityMeasure_factor, h.isProbabilityMeasure_limit,
    fun t ↦ h.tendsto_prod_charFun t⟩, fun ⟨hη, hμ, ht⟩ ↦ hasInfiniteConv_iff.mpr ⟨hη, hμ, ?_⟩⟩
  exact ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ by
    simpa only [Measure.coe_toProbabilityMeasure, charFun_seqConv η t] using ht t

/-- By Lévy's continuity theorem (`TauCeti.exists_probabilityMeasure_of_tendsto_charFun`),
pointwise convergence of `∏ k < n, charFun (η k) t` to a function `f` continuous at `0` implies
`HasInfiniteConv η μ` with `charFun μ = f`. -/
theorem infiniteConvExists_of_tendsto_prod_charFun [FiniteDimensional ℝ E]
    {η : ℕ → Measure E} (hη : ∀ k, IsProbabilityMeasure (η k)) {f : E → ℂ} (hf : ContinuousAt f 0)
    (ht : ∀ t : E, Tendsto (fun n ↦ ∏ k ∈ Finset.range n, charFun (η k) t) atTop (𝓝 (f t))) :
    ∃ μ, HasInfiniteConv η μ ∧ charFun μ = f := by
  obtain ⟨μ₀, ⟨hchar, htend⟩, _⟩ := TauCeti.exists_probabilityMeasure_of_tendsto_charFun hf
    (μ := fun n ↦ @Measure.toProbabilityMeasure E _ (seqConv η n)
      (isProbabilityMeasure_seqConv hη n)) fun t ↦ by
      simpa only [Measure.coe_toProbabilityMeasure, charFun_seqConv η t] using ht t
  exact ⟨μ₀, hasInfiniteConv_iff.mpr ⟨hη, μ₀.prop, htend⟩, hchar⟩

end InfiniteConvCharFun

/-! ### Lévy's Equivalence Theorem and Tail Factorization -/

section LevyForward
variable {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Forward direction of Lévy's equivalence theorem**: if independent random vectors `X k` with
laws `η k` have almost surely convergent partial sums, then `seqConv η n` converges weakly to the
law of the limit `limUnder atTop (fun n ↦ ∑ k ∈ Finset.range n, X k ω)`. -/
theorem hasInfiniteConv_of_ae_exists_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → E} {η : ℕ → Measure E}
    (hX : ∀ k, AEMeasurable (X k) P) (hind : iIndepFun X P) (hη : ∀ k, P.map (X k) = η k)
    (hae : ∀ᵐ ω ∂P, ∃ s : E, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 s)) :
    HasInfiniteConv η (P.map (fun ω ↦ limUnder atTop (fun n ↦ ∑ k ∈ Finset.range n, X k ω))) := by
  have := hind.isProbabilityMeasure
  let S : ℕ → Ω → E := fun n ω ↦ ∑ k ∈ Finset.range n, X k ω
  let L : Ω → E := fun ω ↦ limUnder atTop (fun n ↦ S n ω)
  have hS_meas : ∀ n, AEMeasurable (S n) P := fun n ↦
    Finset.aemeasurable_fun_sum _ fun k _ ↦ hX k
  have hS_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ S n ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hae] with ω ⟨s, hs⟩; simpa only [L, S, hs.limUnder_eq] using hs
  have hL_meas := aemeasurable_of_tendsto_metrizable_ae atTop hS_meas hS_tendsto
  rw [hasInfiniteConv_iff_tendsto_integral]
  refine ⟨fun k ↦ by rw [← hη k]; infer_instance, inferInstance, fun f ↦ ?_⟩
  simp_rw [show ∀ n, ∫ x, f x ∂seqConv η n = ∫ ω, f (S n ω) ∂P from fun n ↦ by
    rw [seqConv_eq_map_sum_range hX hind hη n,
      integral_map (hS_meas n) f.continuous.aestronglyMeasurable]]
  rw [integral_map hL_meas f.continuous.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.measurable.comp_aemeasurable (hS_meas n)).aestronglyMeasurable)
    (integrable_const _) (fun _ ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _) ?_
  filter_upwards [hS_tendsto] with ω hω; exact (f.continuous.tendsto (L ω)).comp hω
end LevyForward

section LevyEquivalence

private lemma one_sub_sinc_pos_bound {a : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∀ x : ℝ, a ≤ |x| → c ≤ 1 - Real.sinc x := by
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_Icc (a := a) (b := max a 2)).exists_isMinOn
    ⟨a, le_rfl, le_max_left a 2⟩ (continuous_const.sub Real.continuous_sinc).continuousOn
  have hx₀_pos : 0 < x₀ := ha.trans_le hx₀.1
  have hmin_pos : 0 < 1 - Real.sinc x₀ := by
    rw [sub_pos, Real.sinc_of_ne_zero hx₀_pos.ne', div_lt_one hx₀_pos]; exact Real.sin_lt hx₀_pos
  refine ⟨min (1 / 2) (1 - Real.sinc x₀), lt_min (by norm_num) hmin_pos, fun x hx ↦ ?_⟩
  rw [show Real.sinc x = Real.sinc |x| by
    rcases le_total 0 x with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h, Real.sinc_neg]]
  by_cases hle : |x| ≤ max a 2
  · exact (min_le_right _ _).trans (hmin ⟨hx, hle⟩)
  · push Not at hle; have h2 : (2 : ℝ) < |x| := (le_max_right a 2).trans_lt hle
    have hsinc : Real.sinc |x| ≤ 1 / 2 := (Real.sinc_le_inv_abs (by linarith)).trans <| by
      rw [abs_abs, one_div]; exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr h2.le
    exact (min_le_left _ _).trans (by linarith)

private lemma measureReal_abs_ge_le_integral_charFun_of_pos {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ c > 0, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      c * ν.real {x | ε ≤ |x|} ≤ (2 * δ)⁻¹ * ‖∫ t in -δ..δ, 1 - charFun ν t‖ := by
  obtain ⟨c, hc_pos, hc⟩ := one_sub_sinc_pos_bound (mul_pos hδ hε)
  refine ⟨c, hc_pos, fun ν _ ↦ ?_⟩
  have hint_sinc : Integrable (fun x : ℝ ↦ Real.sinc (δ * x)) ν :=
    (integrable_map_measure Real.stronglyMeasurable_sinc.aestronglyMeasurable
      (by fun_prop)).mp Real.integrable_sinc
  have h1 : c * ν.real {x | ε ≤ |x|} ≤ ∫ x, (1 - Real.sinc (δ * x)) ∂ν := by
    calc c * ν.real {x | ε ≤ |x|}
        = ∫ _ in {x | ε ≤ |x|}, c ∂ν := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in {x | ε ≤ |x|}, (1 - Real.sinc (δ * x)) ∂ν := by
          refine setIntegral_mono_on (integrable_const c).integrableOn
            ((integrable_const 1).sub hint_sinc).integrableOn
            (measurableSet_Ici.preimage continuous_abs.measurable) fun x hx ↦ hc _ ?_
          rw [abs_mul, abs_of_pos hδ]; exact mul_le_mul_of_nonneg_left hx hδ.le
      _ ≤ ∫ x, (1 - Real.sinc (δ * x)) ∂ν :=
          setIntegral_le_integral ((integrable_const 1).sub hint_sinc)
            (ae_of_all _ fun _ ↦ sub_nonneg.mpr (Real.sinc_le_one _))
  have h3 : (2 * δ : ℂ) * ↑(∫ x, (1 - Real.sinc (δ * x)) ∂ν) =
      ∫ t in -δ..δ, (1 - charFun ν t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_charFun,
      intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul, mul_one,
      integral_charFun_Icc hδ, integral_sub (integrable_const 1) hint_sinc]
    simp [mul_sub]
  have h4 := congrArg (fun z : ℂ ↦ ‖z‖) h3
  simp only [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg hδ.le] at h4
  refine h1.trans ((Real.le_norm_self _).trans_eq ?_)
  rw [← h4, ← mul_assoc, inv_mul_cancel₀ (show (2 * δ : ℝ) ≠ 0 by positivity), one_mul]

private lemma cauchy_in_prob_of_hasInfiniteConv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {η : ℕ → Measure E} {μ : Measure E}
    (h : HasInfiniteConv η μ) {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m,
      (seqConv (fun j ↦ η (m + j)) (n - m)).real {x : E | ε ≤ ‖x‖} ≤ γ := by
  have hη := h.isProbabilityMeasure_factor; have := h.isProbabilityMeasure_limit
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hd0 | hd_pos
  · refine ⟨0, fun _ _ _ _ ↦ ?_⟩
    have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hempty : {x : E | ε ≤ ‖x‖} = ∅ := by ext x; simp [Subsingleton.elim x 0, not_le.mpr hε]
    simp [hempty, hγ.le]
  by_contra hnot; push Not at hnot; choose m hm n hmn hbad using hnot
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (continuous_charFun (μ := μ)).continuousAt (1 / 2) (by norm_num)
  have hδ2_pos : 0 < δ / 2 := half_pos hδ_pos
  have hne : ∀ t : E, ‖t‖ ≤ δ / 2 → charFun μ t ≠ 0 := fun t ht h0 ↦ by
    have hd := hδ (by rw [dist_zero_right]; linarith)
    rw [h0, charFun_zero, probReal_univ] at hd; norm_num [dist_eq_norm] at hd
  let b := stdOrthonormalBasis ℝ E; let d := Module.finrank ℝ E
  have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  let ε' : ℝ := ε / Real.sqrt d
  obtain ⟨c, hc_pos, hc⟩ := measureReal_abs_ge_le_integral_charFun_of_pos hδ2_pos
    (div_pos hε (Real.sqrt_pos.mpr hd_posR))
  let τ : ℕ → Measure E := fun k ↦ seqConv (fun j ↦ η (m k + j)) (n k - m k)
  have hτ_prob : ∀ k, IsProbabilityMeasure (τ k) := fun k ↦
    isProbabilityMeasure_seqConv (fun j ↦ hη (m k + j)) (n k - m k)
  have htail_cf : ∀ t : E, ‖t‖ ≤ δ / 2 → Tendsto (fun k ↦ charFun (τ k) t) atTop (𝓝 1) := by
    intro t ht
    have hcf : Tendsto (fun k ↦ charFun (seqConv η k) t) atTop (𝓝 (charFun μ t)) := by
      simpa only [charFun_seqConv η t] using h.tendsto_prod_charFun t
    have htm := hcf.comp (tendsto_atTop_mono hm tendsto_id)
    have htn := hcf.comp (tendsto_atTop_mono (fun k ↦ (hm k).trans (hmn k)) tendsto_id)
    have hdiv := htn.div htm (hne t ht); rw [div_self (hne t ht)] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [htm.eventually_ne (hne t ht)] with k hk
    dsimp only [Function.comp_apply, Pi.div_apply] at hk ⊢
    rw [show seqConv η (n k) = seqConv η (m k) ∗ τ k by
      rw [← seqConv_add η (m k) (n k - m k), Nat.add_sub_cancel' (hmn k)],
      charFun_conv, mul_div_cancel_left₀ _ hk]
  have hcoord : ∀ i : Fin d,
      Tendsto (fun k ↦ (τ k).real {x : E | ε' ≤ |⟪b i, x⟫|}) atTop (𝓝 0) := fun i ↦ by
    have hint : Tendsto (fun k ↦ ∫ t in -(δ / 2)..(δ / 2), (1 - charFun (τ k) (t • b i)))
        atTop (𝓝 0) := by
      simp_rw [intervalIntegral.integral_of_le (show -(δ / 2) ≤ δ / 2 by linarith)]
      rw [show (0 : ℂ) = ∫ _ in Set.Ioc (-(δ / 2)) (δ / 2), (0 : ℂ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
        (fun _ ↦ (Measurable.aestronglyMeasurable <| by fun_prop)) (by fun_prop)
        (fun _ ↦ ae_of_all _ fun _ ↦ norm_one_sub_charFun_le_two) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
      have htb : ‖t • b i‖ ≤ δ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one, abs_le]; exact ⟨ht.1.le, ht.2⟩
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℂ))).sub (htail_cf (t • b i) htb)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
      (by simpa using (hint.norm.const_mul δ⁻¹).const_mul c⁻¹)
    let νk : Measure ℝ := (τ k).map (fun x : E ↦ ⟪b i, x⟫)
    have hbound := hc νk
    have hset : νk.real {y : ℝ | ε' ≤ |y|} = (τ k).real {x : E | ε' ≤ |⟪b i, x⟫|} :=
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.preimage continuous_abs.measurable)
    have hcf_eq : ∀ t : ℝ, charFun νk t = charFun (τ k) (t • b i) := fun t ↦ by
      simp only [νk, charFun_apply, inner_smul_right, RCLike.inner_apply, conj_trivial]
      rw [integral_map (by fun_prop) (by fun_prop)]; simp_rw [real_inner_comm (b i)]
    simp_rw [hcf_eq] at hbound; rw [hset, show (2 * (δ / 2))⁻¹ = δ⁻¹ by ring] at hbound
    calc (τ k).real {x : E | ε' ≤ |⟪b i, x⟫|}
        = c⁻¹ * (c * (τ k).real {x : E | ε' ≤ |⟪b i, x⟫|}) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hc_pos.le)
  have hle_sum : ∀ k, (τ k).real {x : E | ε ≤ ‖x‖} ≤
      ∑ i : Fin d, (τ k).real {x : E | ε' ≤ |⟪b i, x⟫|} := fun k ↦ by
    refine (measureReal_mono fun x hx ↦ ?_).trans (measureReal_iUnion_fintype_le _)
    change ε ≤ ‖x‖ at hx; by_contra hnotx
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnotx
    have hsq : ‖x‖ ^ 2 < ε ^ 2 := by
      calc ‖x‖ ^ 2 = ∑ i : Fin d, ‖⟪b i, x⟫‖ ^ 2 := (b.sum_sq_norm_inner_right x).symm
        _ < ∑ _i : Fin d, ε' ^ 2 := Finset.sum_lt_sum_of_nonempty
              ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ fun i _ ↦ by
            rw [Real.norm_eq_abs]; exact pow_lt_pow_left₀ (hnotx i) (abs_nonneg _) (by norm_num)
        _ = (d : ℝ) * (ε / Real.sqrt d) ^ 2 := by simp [ε']
        _ = ε ^ 2 := by rw [div_pow, Real.sq_sqrt hd_posR.le, mul_div_cancel₀ _ hd_posR.ne']
    exact not_lt_of_ge hx (by nlinarith [norm_nonneg x, hε])
  have h0 := squeeze_zero (fun _ ↦ measureReal_nonneg) hle_sum
    (by simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hcoord i)
  exact not_lt_of_ge (ge_of_tendsto h0 (.of_forall fun k ↦ (hbad k).le)) hγ

private lemma sum_Ico_shift {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N k M : ℕ) :
    ∑ j ∈ Finset.Ico k M, f (N + j) = ∑ i ∈ Finset.Ico (N + k) (N + M), f i := by
  simpa only [add_comm _ N] using Finset.sum_Ico_add f k M N

private lemma sum_range_shift {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N k : ℕ) :
    ∑ j ∈ Finset.range k, f (N + j) = ∑ i ∈ Finset.Ico N (N + k), f i := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

private lemma ae_cauchySeq_of_cauchy_in_prob
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ℕ → Ω → E} (hX : ∀ k, AEMeasurable (X k) P) (hind : iIndepFun X P)
    (hcauchy : ∀ ε > 0, ∀ γ > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m,
      P.real {ω | ε ≤ ‖∑ i ∈ Finset.Ico m n, X i ω‖} ≤ γ) :
    ∀ᵐ ω ∂P, CauchySeq (fun n ↦ ∑ i ∈ Finset.range n, X i ω) := by
  have := hind.isProbabilityMeasure
  let B : ℝ → ℕ → Set Ω := fun ε m ↦ {ω | ∃ k : ℕ, ε ≤ ‖∑ i ∈ Finset.Ico m (m + k), X i ω‖}
  have hnull : ∀ ε > 0, P (⋂ m : ℕ, B ε m) = 0 := fun ε hε ↦ by
    have hreal : P.real (⋂ m : ℕ, B ε m) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) measureReal_nonneg
      rw [zero_add]
      obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε) (min (1 / 2) (δ / 2))
        (lt_min (by norm_num) (half_pos hδ))
      refine (measureReal_mono (iInter_subset (B ε) N)).trans ?_
      let A : ℕ → Set Ω := fun M ↦ {ω | ∃ k ≤ M, ε ≤ ‖∑ i ∈ Finset.Ico N (N + k), X i ω‖}
      have hunion : (⋃ M : ℕ, A M) = B ε N := by
        ext ω; simp only [mem_iUnion, mem_ofPred_eq, A, B]
        exact ⟨fun ⟨_, k, _, hge⟩ ↦ ⟨k, hge⟩, fun ⟨k, hge⟩ ↦ ⟨k, k, le_rfl, hge⟩⟩
      have hAM : ∀ M : ℕ, P.real (A M) ≤ δ := fun M ↦ by
        have htail : ∀ k ≤ M,
            P.real {ω | ε / 2 ≤ ‖∑ j ∈ Finset.Ico k M, X (N + j) ω‖} ≤ 1 / 2 := fun k hk ↦ by
          simp_rw [show ∀ ω, ∑ j ∈ Finset.Ico k M, X (N + j) ω =
            ∑ i ∈ Finset.Ico (N + k) (N + M), X i ω from fun ω ↦ sum_Ico_shift (X · ω) N k M]
          exact (hN (N + k) (Nat.le_add_right N k) (N + M) (Nat.add_le_add_left hk N)).trans
            (min_le_left _ _)
        have hott := measureReal_exists_le_norm_sum_range_le_of_tail_le
          (X := fun j ω ↦ X (N + j) ω) (fun j ↦ hX (N + j))
          (hind.precomp (add_right_injective N)) M htail
        have hA_eq : A M =
            {ω | ∃ k ≤ M, 2 * (ε / 2) ≤ ‖∑ j ∈ Finset.range k, X (N + j) ω‖} := by
          ext ω; simp only [A, mem_ofPred_eq]
          exact exists_congr fun k ↦ and_congr_right fun _ ↦ by
            rw [sum_range_shift (X · ω) N k, show 2 * (ε / 2) = ε by ring]
        have hM_eq : {ω | ε / 2 ≤ ‖∑ j ∈ Finset.range M, X (N + j) ω‖} =
            {ω | ε / 2 ≤ ‖∑ i ∈ Finset.Ico N (N + M), X i ω‖} := by
          ext ω; simp only [mem_ofPred_eq, sum_range_shift (X · ω) N M]
        rw [← hA_eq, hM_eq] at hott
        have := (hN N le_rfl (N + M) (Nat.le_add_right N M)).trans (min_le_right _ _); linarith
      rw [← hunion]
      exact le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top P _)).comp
        (tendsto_measure_iUnion_atTop fun _ _ hM _ ⟨k, hk, hge⟩ ↦ ⟨k, hk.trans hM, hge⟩))
        (.of_forall hAM)
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top P _)
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_)
    (measure_iUnion_null fun r : ℕ ↦ hnull ((r + 1 : ℝ)⁻¹) (by positivity))
  by_contra hnot; apply hω
  simp only [mem_iUnion, mem_iInter, not_exists, not_forall, B, mem_ofPred_eq] at hnot
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt (half_pos hε); obtain ⟨m, hm⟩ := hnot r
  refine ⟨m, fun p hp q hq ↦ ?_⟩
  have hpm : ‖∑ i ∈ Finset.Ico m p, X i ω‖ < (r + 1 : ℝ)⁻¹ :=
    lt_of_not_ge (by simpa only [Nat.add_sub_cancel' hp] using hm (p - m))
  have hqm : ‖∑ i ∈ Finset.Ico m q, X i ω‖ < (r + 1 : ℝ)⁻¹ :=
    lt_of_not_ge (by simpa only [Nat.add_sub_cancel' hq] using hm (q - m))
  have hdiff : (∑ i ∈ Finset.range p, X i ω) - (∑ i ∈ Finset.range q, X i ω) =
      (∑ i ∈ Finset.Ico m p, X i ω) - (∑ i ∈ Finset.Ico m q, X i ω) := by
    rw [← Finset.sum_range_add_sum_Ico (X · ω) hp, ← Finset.sum_range_add_sum_Ico (X · ω) hq]; abel
  rw [dist_eq_norm, hdiff]
  have : (r + 1 : ℝ)⁻¹ < ε / 2 := by simpa only [one_div] using hr
  exact (norm_sub_le _ _).trans_lt ((add_lt_add hpm hqm).trans (by linarith))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Converse direction of Lévy's equivalence theorem**: if `HasInfiniteConv η μ` holds on a
finite-dimensional real inner product space `E`, then the partial sums `∑ k < n, X k` of any
independent sequence with laws `η k` converge almost surely. -/
theorem ae_exists_tendsto_of_hasInfiniteConv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → E} {η : ℕ → Measure E}
    {μ : Measure E} (hX : ∀ k, AEMeasurable (X k) P) (hind : iIndepFun X P)
    (hη : ∀ k, P.map (X k) = η k) (hconv : HasInfiniteConv η μ) :
    ∀ᵐ ω ∂P, ∃ s : E, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 s) := by
  have hcauchy_prob : ∀ ε > 0, ∀ γ > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m,
      P.real {ω | ε ≤ ‖∑ i ∈ Finset.Ico m n, X i ω‖} ≤ γ := fun ε hε γ hγ ↦ by
    obtain ⟨N, hN⟩ := cauchy_in_prob_of_hasInfiniteConv hconv hε hγ
    refine ⟨N, fun m hm n hmn ↦ ?_⟩
    have hmap : seqConv (fun j ↦ η (m + j)) (n - m) =
        P.map (fun ω ↦ ∑ i ∈ Finset.Ico m n, X i ω) := by
      rw [seqConv_eq_map_sum_range (fun j ↦ hX (m + j)) (hind.precomp (add_right_injective m))
        (fun j ↦ hη (m + j)) (n - m)]
      congr 1 with ω; rw [sum_range_shift (X · ω) m (n - m), Nat.add_sub_cancel' hmn]
    have hms : MeasurableSet {x : E | ε ≤ ‖x‖} :=
      measurableSet_Ici.preimage continuous_norm.measurable
    have hreal : (seqConv (fun j ↦ η (m + j)) (n - m)).real {x : E | ε ≤ ‖x‖} =
        P.real {ω | ε ≤ ‖∑ i ∈ Finset.Ico m n, X i ω‖} := by
      rw [hmap, map_measureReal_apply_of_aemeasurable
        (Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i) hms]; rfl
    exact hreal ▸ hN m hm n hmn
  filter_upwards [ae_cauchySeq_of_cauchy_in_prob hX hind hcauchy_prob] with ω hω
  exact cauchySeq_tendsto_of_complete hω

/-- Law identification: if `HasInfiniteConv η μ`, then `limUnder atTop (∑ k < n, X k)` has law `μ`.
-/
theorem hasLaw_limUnder_of_hasInfiniteConv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → E} {η : ℕ → Measure E}
    {μ : Measure E} (hX : ∀ k, AEMeasurable (X k) P) (hind : iIndepFun X P)
    (hη : ∀ k, P.map (X k) = η k) (hconv : HasInfiniteConv η μ) :
    HasLaw (fun ω ↦ limUnder atTop (fun n ↦ ∑ k ∈ Finset.range n, X k ω)) μ P := by
  have hae := ae_exists_tendsto_of_hasInfiniteConv hX hind hη hconv
  have hS_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, X k ω) atTop
      (𝓝 (limUnder atTop (fun n ↦ ∑ k ∈ Finset.range n, X k ω))) := by
    filter_upwards [hae] with ω ⟨s, hs⟩; simpa only [hs.limUnder_eq] using hs
  exact ⟨aemeasurable_of_tendsto_metrizable_ae atTop
    (fun _ ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ hX k) hS_tendsto,
    (hasInfiniteConv_of_ae_exists_tendsto hX hind hη hae).unique hconv⟩

/-- **Lévy's Equivalence Theorem**: on a finite-dimensional real inner product space `E`, weak
convergence of `seqConv η n` is equivalent to almost sure convergence of `∑ k < n, X k`. -/
theorem infiniteConvExists_iff_ae_exists_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → E} {η : ℕ → Measure E}
    (hX : ∀ k, AEMeasurable (X k) P) (hind : iIndepFun X P) (hη : ∀ k, P.map (X k) = η k) :
    InfiniteConvExists η ↔
      ∀ᵐ ω ∂P, ∃ s : E, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 s) :=
  ⟨fun ⟨_, hμ⟩ ↦ ae_exists_tendsto_of_hasInfiniteConv hX hind hη hμ,
    fun hae ↦ ⟨_, hasInfiniteConv_of_ae_exists_tendsto hX hind hη hae⟩⟩

/-- **Lévy's Equivalence Theorem** specialized to `Measure.infinitePi η`. -/
theorem infiniteConvExists_iff_ae_exists_tendsto_infinitePi
    (η : ℕ → Measure E) [∀ k, IsProbabilityMeasure (η k)] :
    InfiniteConvExists η ↔
      ∀ᵐ ω ∂(Measure.infinitePi η),
        ∃ s : E, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ω k) atTop (𝓝 s) :=
  infiniteConvExists_iff_ae_exists_tendsto (X := fun k (ω : ℕ → E) ↦ ω k)
    (fun k ↦ (measurable_pi_apply k).aemeasurable)
    (iIndepFun_infinitePi (X := fun _ (x : E) ↦ x) (fun _ ↦ measurable_id))
    (fun k ↦ Measure.infinitePi_map_eval η k)

/-- Tail factorization: if `HasInfiniteConv η μ`, then for every `k : ℕ` the shifted sequence
`fun j ↦ η (k + j)` has an infinite convolution `μ_tail` satisfying `μ = seqConv η k ∗ μ_tail`. -/
theorem HasInfiniteConv.exists_tail {η : ℕ → Measure E} {μ : Measure E}
    (h : HasInfiniteConv η μ) (k : ℕ) :
    ∃ μ_tail : Measure E,
      HasInfiniteConv (fun j ↦ η (k + j)) μ_tail ∧ μ = seqConv η k ∗ μ_tail := by
  have := h.isProbabilityMeasure_factor; have := h.isProbabilityMeasure_limit
  have ht_shift : Tendsto (fun n ↦ k + n) atTop atTop :=
    (tendsto_add_atTop_nat k).congr fun n ↦ add_comm n k
  have hae_shift : ∀ᵐ ω ∂(Measure.infinitePi η),
      ∃ s : E, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ω (k + j)) atTop (𝓝 s) := by
    filter_upwards [(infiniteConvExists_iff_ae_exists_tendsto_infinitePi η).mp ⟨μ, h⟩]
      with ω ⟨s, hs⟩
    refine ⟨s - ∑ i ∈ Finset.range k, ω i, ((hs.comp ht_shift).sub_const _).congr fun n ↦ ?_⟩
    change (∑ i ∈ Finset.range (k + n), ω i) - ∑ i ∈ Finset.range k, ω i = _
    rw [← Finset.sum_range_add_sum_Ico ω (Nat.le_add_right k n), add_sub_cancel_left,
      sum_range_shift ω k n]
  have htail := hasInfiniteConv_of_ae_exists_tendsto (X := fun j (ω : ℕ → E) ↦ ω (k + j))
    (fun j ↦ (measurable_pi_apply (k + j)).aemeasurable)
    ((iIndepFun_infinitePi (X := fun _ (x : E) ↦ x) (fun _ ↦ measurable_id)).precomp
      (add_right_injective k)) (fun j ↦ Measure.infinitePi_map_eval η (k + j)) hae_shift
  set μ_tail := (Measure.infinitePi η).map
    (fun ω ↦ limUnder atTop (fun n ↦ ∑ j ∈ Finset.range n, ω (k + j)))
  have := htail.isProbabilityMeasure_limit
  refine ⟨μ_tail, htail, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  have hlhs : Tendsto (fun n ↦ charFun (seqConv η (k + n)) t) atTop (𝓝 (charFun μ t)) := by
    simpa only [Function.comp_def, charFun_seqConv] using (h.tendsto_prod_charFun t).comp ht_shift
  have hrhs : Tendsto (fun n ↦ charFun (seqConv η (k + n)) t) atTop
      (𝓝 (charFun (seqConv η k ∗ μ_tail) t)) := by
    simp_rw [seqConv_add η k, charFun_conv, charFun_seqConv]
    exact (htail.tendsto_prod_charFun t).const_mul _
  exact tendsto_nhds_unique hlhs hrhs

/-- Every shifted tail sequence of a convergent infinite convolution also converges. -/
theorem InfiniteConvExists.tail {η : ℕ → Measure E} (h : InfiniteConvExists η) (k : ℕ) :
    InfiniteConvExists (fun j ↦ η (k + j)) := by
  obtain ⟨_, hμ⟩ := h; obtain ⟨μ_tail, htail, _⟩ := hμ.exists_tail k; exact ⟨μ_tail, htail⟩

end LevyEquivalence

/-! ### Total Variation Coupling Bounds for Infinite Convolutions -/

section TVCouplingBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X Y : ℕ → Ω → E} {η ζ : ℕ → Measure E}

/-- **Coupling bound in extended total variation (`ℝ≥0∞`)**: for coupled independent sequences
`X, Y` with laws `η, ζ` and infinite convolutions `μ, ν`,
`etvDist μ ν ≤ 2 * ∑' k, P {ω | X k ω ≠ Y k ω}`. -/
theorem etvDist_le_two_mul_tsum_measure_ne_of_hasInfiniteConv {μ ν : Measure E}
    (hX_ind : iIndepFun X P) (hY_ind : iIndepFun Y P)
    (hX_law : ∀ k, HasLaw (X k) (η k) P) (hY_law : ∀ k, HasLaw (Y k) (ζ k) P)
    (hμ : HasInfiniteConv η μ) (hν : HasInfiniteConv ζ ν) :
    etvDist μ ν ≤ 2 * ∑' k, P {ω | X k ω ≠ Y k ω} := by
  have := hX_ind.isProbabilityMeasure
  let SX : Ω → E := fun ω ↦ limUnder atTop (fun n ↦ ∑ k ∈ Finset.range n, X k ω)
  let SY : Ω → E := fun ω ↦ limUnder atTop (fun n ↦ ∑ k ∈ Finset.range n, Y k ω)
  have hSX := hasLaw_limUnder_of_hasInfiniteConv (fun k ↦ (hX_law k).aemeasurable) hX_ind
    (fun k ↦ (hX_law k).map_eq) hμ
  have hSY := hasLaw_limUnder_of_hasInfiniteConv (fun k ↦ (hY_law k).aemeasurable) hY_ind
    (fun k ↦ (hY_law k).map_eq) hν
  have hsub : {ω | SX ω ≠ SY ω} ⊆ ⋃ k : ℕ, {ω | X k ω ≠ Y k ω} := fun ω hω ↦ by
    by_contra hnot; simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hnot
    exact hω (by simp only [SX, SY, hnot])
  calc etvDist μ ν
      ≤ 2 * P {ω | SX ω ≠ SY ω} := etvDist_le_two_mul_measure_ne_of_hasLaw hSX hSY
    _ ≤ 2 * P (⋃ k : ℕ, {ω | X k ω ≠ Y k ω}) := mul_le_mul_right (measure_mono hsub) 2
    _ ≤ 2 * ∑' k, P {ω | X k ω ≠ Y k ω} := mul_le_mul_right (measure_iUnion_le _) 2

/-- **Coupling bound in real total variation (`ℝ`)**: when disagreement probabilities are summable,
`tvDist μ ν ≤ 2 * ∑' k, P.real {ω | X k ω ≠ Y k ω}`. -/
theorem tvDist_le_two_mul_tsum_measureReal_ne_of_hasInfiniteConv {μ ν : Measure E}
    (hX_ind : iIndepFun X P) (hY_ind : iIndepFun Y P)
    (hX_law : ∀ k, HasLaw (X k) (η k) P) (hY_law : ∀ k, HasLaw (Y k) (ζ k) P)
    (hμ : HasInfiniteConv η μ) (hν : HasInfiniteConv ζ ν)
    (hsummable : Summable (fun k ↦ P.real {ω | X k ω ≠ Y k ω})) :
    tvDist μ ν ≤ 2 * ∑' k, P.real {ω | X k ω ≠ Y k ω} := by
  have := hX_ind.isProbabilityMeasure
  have heq : (∑' k, P {ω | X k ω ≠ Y k ω}) =
      ENNReal.ofReal (∑' k, P.real {ω | X k ω ≠ Y k ω}) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsummable]
    exact tsum_congr fun _ ↦ (ofReal_measureReal (μ := P)).symm
  have hfin : 2 * (∑' k, P {ω | X k ω ≠ Y k ω}) ≠ ⊤ := by
    rw [heq]; exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hle := ENNReal.toReal_mono hfin
    (etvDist_le_two_mul_tsum_measure_ne_of_hasInfiniteConv hX_ind hY_ind hX_law hY_law hμ hν)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← tvDist, heq,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)] at hle

/-- Shifted-tail total variation coupling bound for given tail infinite convolutions. -/
theorem tvDist_tail_le_two_mul_tsum_measureReal_ne {μ_tail ν_tail : Measure E} (m : ℕ)
    (hX_ind : iIndepFun X P) (hY_ind : iIndepFun Y P)
    (hX_law : ∀ k, HasLaw (X k) (η k) P) (hY_law : ∀ k, HasLaw (Y k) (ζ k) P)
    (hμ : HasInfiniteConv (fun j ↦ η (m + j)) μ_tail)
    (hν : HasInfiniteConv (fun j ↦ ζ (m + j)) ν_tail)
    (hsummable : Summable (fun j ↦ P.real {ω | X (m + j) ω ≠ Y (m + j) ω})) :
    tvDist μ_tail ν_tail ≤ 2 * ∑' j, P.real {ω | X (m + j) ω ≠ Y (m + j) ω} :=
  tvDist_le_two_mul_tsum_measureReal_ne_of_hasInfiniteConv
    (hX_ind.precomp (add_right_injective m)) (hY_ind.precomp (add_right_injective m))
    (fun j ↦ hX_law (m + j)) (fun j ↦ hY_law (m + j)) hμ hν hsummable

/-- Shifted-tail total variation coupling bound directly for `infiniteConv (fun j ↦ η (m + j))`
and `infiniteConv (fun j ↦ ζ (m + j))`. -/
theorem tvDist_infiniteConv_tail_le_two_mul_tsum_measureReal_ne (m : ℕ)
    (hX_ind : iIndepFun X P) (hY_ind : iIndepFun Y P)
    (hX_law : ∀ k, HasLaw (X k) (η k) P) (hY_law : ∀ k, HasLaw (Y k) (ζ k) P)
    (hη : InfiniteConvExists η) (hζ : InfiniteConvExists ζ)
    (hsummable : Summable (fun k ↦ P.real {ω | X k ω ≠ Y k ω})) :
    tvDist (infiniteConv (fun j ↦ η (m + j))) (infiniteConv (fun j ↦ ζ (m + j))) ≤
      2 * ∑' j, P.real {ω | X (m + j) ω ≠ Y (m + j) ω} :=
  tvDist_tail_le_two_mul_tsum_measureReal_ne m hX_ind hY_ind hX_law hY_law
    (hasInfiniteConv_infiniteConv (hη.tail m)) (hasInfiniteConv_infiniteConv (hζ.tail m))
    (hsummable.comp_injective (add_right_injective m))
end TVCouplingBounds

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableAdd₂ E]

/-- **Positive witness**: geometric point masses `Measure.dirac ((2⁻¹) ^ k • v)` have infinite
convolution `Measure.dirac ((2 : ℝ) • v)`. -/
theorem hasInfiniteConv_dirac_geometric (v : E) :
    HasInfiniteConv (fun k : ℕ ↦ Measure.dirac ((2⁻¹ : ℝ) ^ k • v))
      (Measure.dirac ((2 : ℝ) • v)) := by
  rw [hasInfiniteConv_iff_tendsto_integral]
  refine ⟨fun _ ↦ inferInstance, inferInstance, fun f ↦ ?_⟩
  have hgeom : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (2⁻¹ : ℝ) ^ k) atTop (𝓝 (2 : ℝ)) := by
    simpa only [one_div] using hasSum_geometric_two.tendsto_sum_nat
  have hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (2⁻¹ : ℝ) ^ k • v)
      atTop (𝓝 ((2 : ℝ) • v)) := by simpa only [← Finset.sum_smul] using hgeom.smul_const v
  simp_rw [seqConv_dirac, integral_dirac]
  exact (f.continuous.tendsto ((2 : ℝ) • v)).comp hsum

/-- Explicit evaluation of `infiniteConv` on geometric point masses. -/
theorem infiniteConv_dirac_geometric [BorelSpace E] (v : E) :
    infiniteConv (fun k : ℕ ↦ Measure.dirac ((2⁻¹ : ℝ) ^ k • v)) = Measure.dirac ((2 : ℝ) • v) :=
  (hasInfiniteConv_dirac_geometric v).eq_infiniteConv.symm

/-- **Negative witness**: constant point masses `Measure.dirac v` at any `v ≠ 0` have no infinite
convolution. -/
theorem not_infiniteConvExists_dirac_const {v : E} (hv : v ≠ 0) :
    ¬ InfiniteConvExists (fun _ : ℕ ↦ Measure.dirac v) := by
  rintro ⟨μ, hμ⟩; have := hμ.isProbabilityMeasure_limit
  rw [hasInfiniteConv_iff_tendsto_integral] at hμ
  have hbnd : ∀ x : E, 0 < (1 + ‖x‖)⁻¹ ∧ (1 + ‖x‖)⁻¹ ≤ 1 := fun x ↦
    ⟨inv_pos.mpr (by linarith [norm_nonneg x]), inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])⟩
  let g : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ (1 + ‖x‖)⁻¹, (continuous_const.add continuous_norm).inv₀ fun x ↦ by
      change 1 + ‖x‖ ≠ 0; linarith [norm_nonneg x]⟩ 1 fun x y ↦ by
      change |(1 + ‖x‖)⁻¹ - (1 + ‖y‖)⁻¹| ≤ 1
      exact abs_le.mpr ⟨by linarith [(hbnd x).1, (hbnd y).2], by linarith [(hbnd x).2, (hbnd y).1]⟩
  have hlim : Tendsto (fun n ↦ ∫ x, g x ∂seqConv (fun _ : ℕ ↦ Measure.dirac v) n) atTop (𝓝 0) := by
    simp_rw [show ∀ n, ∫ x, g x ∂seqConv (fun _ : ℕ ↦ Measure.dirac v) n =
      (1 + (n : ℝ) * ‖v‖)⁻¹ from fun n ↦ by
      rw [seqConv_dirac, integral_dirac]; simp [g, ← Nat.cast_smul_eq_nsmul ℝ n v, norm_smul]]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
      (Tendsto.atTop_mul_const (norm_pos_iff.mpr hv) tendsto_natCast_atTop_atTop))
  have hae : (fun x ↦ g x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ (hbnd x).1.le) (g.integrable μ)).mp
      (tendsto_nhds_unique (hμ.2.2 g) hlim)
  have : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨x, hx⟩ := hae.exists; exact (hbnd x).1.ne' hx

/-- Non-degenerate positive witness on any nontrivial normed space (`η k ≠ Measure.dirac 0`). -/
theorem exists_hasInfiniteConv_nontrivial [Nontrivial E] [MeasurableSingletonClass E] :
    ∃ (η : ℕ → Measure E) (μ : Measure E),
      (∀ k, η k ≠ Measure.dirac 0) ∧ HasInfiniteConv η μ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun k ↦ Measure.dirac ((2⁻¹ : ℝ) ^ k • v), Measure.dirac ((2 : ℝ) • v), fun k h ↦ ?_,
    hasInfiniteConv_dirac_geometric v⟩
  have h0 : Measure.dirac ((2⁻¹ : ℝ) ^ k • v) {0} = Measure.dirac (0 : E) {0} :=
    congrArg (· {0}) h
  rw [Measure.dirac_apply' _ (measurableSet_singleton 0),
    Measure.dirac_apply' _ (measurableSet_singleton 0),
    Set.indicator_of_mem (mem_singleton 0), Pi.one_apply] at h0
  have heq : (2⁻¹ : ℝ) ^ k • v = 0 := by_contra fun hne ↦ by
    rw [Set.indicator_of_notMem (show (2⁻¹ : ℝ) ^ k • v ∉ ({0} : Set E) from hne)] at h0
    exact zero_ne_one h0
  exact hv ((smul_eq_zero.mp heq).resolve_left (by positivity))

/-- Non-degenerate negative witness on any nontrivial normed space. -/
theorem exists_not_infiniteConvExists_nontrivial [Nontrivial E] :
    ∃ η : ℕ → Measure E, (∀ k, IsProbabilityMeasure (η k)) ∧ ¬ InfiniteConvExists η := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun _ ↦ Measure.dirac v, fun _ ↦ inferInstance, not_infiniteConvExists_dirac_const hv⟩
end Witnesses
end MeasureTheory
