module

public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.EmpiricalProcess.Shattering

import Mathlib.Probability.BorelCantelli

/-!
# Heterogeneous Independent Empirical Processes and Non-Identically Distributed VC Bounds

Empirical process concentration, Gini–Vapnik–Chervonenkis symmetrization, distribution-free VC
expectation, Gaussian tail, and prefix window-maximal laws of large numbers, and exact rational
reduction for uncountable planar open diagonal half-planes under independent non-identically
distributed coordinate laws `P : κ → Measure α`.

## Main declarations

- `ProbabilityTheory.marginalMeanExpectation`, `ProbabilityTheory.nonIIDSupExcess`,
  `ProbabilityTheory.nonIIDSupDiscrepancy`: average marginal expectation and heterogeneous
  one- and two-sided uniform empirical discrepancies.
- `ProbabilityTheory.hasBoundedDifferences_nonIIDSupDiscrepancy_of_osc`,
  `ProbabilityTheory.hasSubgaussianMGF_nonIIDSupDiscrepancy_of_osc`,
  `ProbabilityTheory.measureReal_nonIIDSupDiscrepancy_sub_ge_le_of_osc`,
  `ProbabilityTheory.measureReal_abs_nonIIDSupDiscrepancy_sub_ge_le_of_osc`,
  `ProbabilityTheory.integral_nonIIDSupExcess_le_two_mul_of_bdd`,
  `ProbabilityTheory.integral_nonIIDSupDiscrepancy_le_two_mul_of_bdd`:
  heterogeneous McDiarmid sub-Gaussian concentration and Gini–VC symmetrization.
- `ProbabilityTheory.HasVCDimLe.integral_nonIIDSupDiscrepancy_indicatorClass_le`,
  `ProbabilityTheory.HasVCDimLe.measureReal_nonIIDSupDiscrepancy_indicatorClass_ge_le`,
  `ProbabilityTheory.HasVCDimLe.measureReal_exists_prefix_sum_indicator_ge_le`,
  `ProbabilityTheory.HasVCDimLe.ae_tendsto_inv_add_one_mul_biSup_prefix_sum_indicator`,
  `ProbabilityTheory.HasVCDimLe.ae_tendsto_inv_mul_biSup_prefix_sum_indicator`:
  distribution-free VC expectation, Gaussian tail, prefix window-maximal tail, and triangular-array
  almost-sure window-maximal laws of large numbers.
- `ProbabilityTheory.openDiagHalfPlane`, `ProbabilityTheory.openDiagHalfPlanes`,
  `ProbabilityTheory.ratOpenDiagHalfPlanes`, `ProbabilityTheory.hasVCDimLe_openDiagHalfPlane_one`,
  `ProbabilityTheory.nonIIDSupDiscrepancy_openDiagHalfPlanes_eq_rat`,
  `ProbabilityTheory.sSup_sum_openDiagHalfPlane_eq_ratOpenDiagHalfPlanes`,
  `ProbabilityTheory.ae_tendsto_inv_mul_biSup_prefix_sum_openDiagHalfPlane`:
  open planar upper-diagonal half-planes, unconditional rational supremum identity without atomless
  assumptions, uncountable triangular-array window-maximal LLN, and `[Nontrivial]` witnesses.

## References

* Mingrui Wang, Prakash Chakraborty, *Volterra-Skorokhod Reflection and Fluid Limits of Loss
  Queues*, arXiv:2610.22607 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Marginal Mean Expectation and Heterogeneous Uniform Discrepancies -/

section MarginalMeanAndDiscrepancy
variable {α κ κ' : Type*} [MeasurableSpace α] [Fintype κ] [Fintype κ']

/-- Average marginal expectation $|\kappa|^{-1} \sum_{i \in \kappa} \int f\,\mathrm{d}P_i$. -/
def marginalMeanExpectation (P : κ → Measure α) (f : α → ℝ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ∫ a, f a ∂(P i)

lemma marginalMeanExpectation_def (P : κ → Measure α) (f : α → ℝ) :
    marginalMeanExpectation P f = (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ∫ a, f a ∂(P i) := rfl

@[simp, grind =] theorem marginalMeanExpectation_zero (P : κ → Measure α) :
    marginalMeanExpectation P (0 : α → ℝ) = 0 := by simp [marginalMeanExpectation_def]

@[simp] theorem marginalMeanExpectation_const [Nonempty κ] (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] (c : ℝ) : marginalMeanExpectation P (fun _ ↦ c) = c := by
  rw [marginalMeanExpectation_def]
  simp only [integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) c

@[simp, grind =] theorem marginalMeanExpectation_of_isEmpty [IsEmpty κ] (P : κ → Measure α)
    (f : α → ℝ) : marginalMeanExpectation P f = 0 := by simp [marginalMeanExpectation_def]

@[simp, grind =] theorem marginalMeanExpectation_comp_equiv (e : κ' ≃ κ) (P : κ → Measure α)
    (f : α → ℝ) : marginalMeanExpectation (P ∘ e) f = marginalMeanExpectation P f := by
  rw [marginalMeanExpectation_def, marginalMeanExpectation_def, Fintype.card_congr e]
  exact congrArg _ (e.sum_comp fun i ↦ ∫ a, f a ∂(P i))

@[simp] theorem marginalMeanExpectation_add {P : κ → Measure α} {f g : α → ℝ}
    (hf : ∀ i, Integrable f (P i)) (hg : ∀ i, Integrable g (P i)) :
    marginalMeanExpectation P (fun a ↦ f a + g a) =
      marginalMeanExpectation P f + marginalMeanExpectation P g := by
  rw [marginalMeanExpectation_def, marginalMeanExpectation_def, marginalMeanExpectation_def,
    ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ integral_add (hf i) (hg i))

@[simp] theorem marginalMeanExpectation_neg (P : κ → Measure α) (f : α → ℝ) :
    marginalMeanExpectation P (fun a ↦ -f a) = -marginalMeanExpectation P f := by
  simp_rw [marginalMeanExpectation_def, integral_neg, Finset.sum_neg_distrib, mul_neg]

@[simp] theorem marginalMeanExpectation_sub {P : κ → Measure α} {f g : α → ℝ}
    (hf : ∀ i, Integrable f (P i)) (hg : ∀ i, Integrable g (P i)) :
    marginalMeanExpectation P (fun a ↦ f a - g a) =
      marginalMeanExpectation P f - marginalMeanExpectation P g := by
  rw [marginalMeanExpectation_def, marginalMeanExpectation_def, marginalMeanExpectation_def,
    ← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ integral_sub (hf i) (hg i))

@[simp] theorem marginalMeanExpectation_const_mul (P : κ → Measure α) (c : ℝ) (f : α → ℝ) :
    marginalMeanExpectation P (fun a ↦ c * f a) = c * marginalMeanExpectation P f := by
  simp_rw [marginalMeanExpectation_def, integral_const_mul, ← Finset.mul_sum, mul_left_comm]

theorem marginalMeanExpectation_const_measure [Nonempty κ] {P : κ → Measure α} {μ : Measure α}
    (hP : ∀ i, P i = μ) (f : α → ℝ) : marginalMeanExpectation P f = ∫ a, f a ∂μ := by
  rw [marginalMeanExpectation_def]; simp_rw [hP, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _

@[simp] theorem marginalMeanExpectation_const_fun [Nonempty κ] (μ : Measure α) (f : α → ℝ) :
    marginalMeanExpectation (fun _ : κ ↦ μ) f = ∫ a, f a ∂μ :=
  marginalMeanExpectation_const_measure (fun _ ↦ rfl) f

theorem marginalMeanExpectation_dirac {x : κ → α} {f : α → ℝ} (hf : StronglyMeasurable f) :
    marginalMeanExpectation (fun i ↦ Measure.dirac (x i)) f = empiricalExpectation x f := by
  rw [marginalMeanExpectation_def, empiricalExpectation_def]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ integral_dirac' f (x i) hf)

@[simp] theorem marginalMeanExpectation_dirac_of_measurableSingleton [MeasurableSingletonClass α]
    (x : κ → α) (f : α → ℝ) :
    marginalMeanExpectation (fun i ↦ Measure.dirac (x i)) f = empiricalExpectation x f := by
  rw [marginalMeanExpectation_def, empiricalExpectation_def]; simp [integral_dirac]

/-- Unbiasedness of `empiricalExpectation` on `Measure.pi P`. -/
theorem integral_empiricalExpectation_pi_hetero (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {f : α → ℝ} (hf : ∀ i, Integrable f (P i)) :
    ∫ x : κ → α, empiricalExpectation x f ∂Measure.pi P = marginalMeanExpectation P f := by
  simp_rw [empiricalExpectation_def, marginalMeanExpectation_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_comp_eval (μ := P) (hf i)]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hmap := (measurePreserving_eval P i).map_eq
  rw [← integral_map (measurable_pi_apply i).aemeasurable
    (hmap.symm ▸ (hf i).aestronglyMeasurable), hmap]

/-- One-sided heterogeneous empirical supremum excess over $\mathcal{F}$. -/
def nonIIDSupExcess (ℱ : Set (α → ℝ)) (P : κ → Measure α) (x : κ → α) : ℝ :=
  sSup ((fun f ↦ empiricalExpectation x f - marginalMeanExpectation P f) '' ℱ)

lemma nonIIDSupExcess_def (ℱ : Set (α → ℝ)) (P : κ → Measure α) (x : κ → α) :
    nonIIDSupExcess ℱ P x =
      sSup ((fun f ↦ empiricalExpectation x f - marginalMeanExpectation P f) '' ℱ) := rfl

/-- Two-sided heterogeneous empirical supremum discrepancy over $\mathcal{F}$. -/
def nonIIDSupDiscrepancy (ℱ : Set (α → ℝ)) (P : κ → Measure α) (x : κ → α) : ℝ :=
  sSup ((fun f ↦ |empiricalExpectation x f - marginalMeanExpectation P f|) '' ℱ)

lemma nonIIDSupDiscrepancy_def (ℱ : Set (α → ℝ)) (P : κ → Measure α) (x : κ → α) :
    nonIIDSupDiscrepancy ℱ P x =
      sSup ((fun f ↦ |empiricalExpectation x f - marginalMeanExpectation P f|) '' ℱ) := rfl

@[simp, grind =] theorem nonIIDSupExcess_empty (P : κ → Measure α) (x : κ → α) :
    nonIIDSupExcess ∅ P x = 0 := by simp [nonIIDSupExcess_def]

@[simp, grind =] theorem nonIIDSupExcess_singleton (f : α → ℝ) (P : κ → Measure α) (x : κ → α) :
    nonIIDSupExcess {f} P x = empiricalExpectation x f - marginalMeanExpectation P f := by
  simp [nonIIDSupExcess_def]

@[simp, grind =] theorem nonIIDSupDiscrepancy_empty (P : κ → Measure α) (x : κ → α) :
    nonIIDSupDiscrepancy ∅ P x = 0 := by simp [nonIIDSupDiscrepancy_def]

@[simp, grind =] theorem nonIIDSupDiscrepancy_singleton (f : α → ℝ) (P : κ → Measure α)
    (x : κ → α) :
    nonIIDSupDiscrepancy {f} P x = |empiricalExpectation x f - marginalMeanExpectation P f| := by
  simp [nonIIDSupDiscrepancy_def]

@[simp, grind =] theorem nonIIDSupExcess_of_isEmpty [IsEmpty κ] (ℱ : Set (α → ℝ))
    (P : κ → Measure α) (x : κ → α) : nonIIDSupExcess ℱ P x = 0 := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne <;> simp [nonIIDSupExcess_def, *]

@[simp, grind =] theorem nonIIDSupDiscrepancy_of_isEmpty [IsEmpty κ] (ℱ : Set (α → ℝ))
    (P : κ → Measure α) (x : κ → α) : nonIIDSupDiscrepancy ℱ P x = 0 := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne <;> simp [nonIIDSupDiscrepancy_def, *]

theorem nonIIDSupDiscrepancy_nonneg (ℱ : Set (α → ℝ)) (P : κ → Measure α) (x : κ → α) :
    0 ≤ nonIIDSupDiscrepancy ℱ P x := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

theorem le_nonIIDSupExcess {ℱ : Set (α → ℝ)} {P : κ → Measure α} {x : κ → α}
    (hbdd : BddAbove ((fun f ↦ empiricalExpectation x f - marginalMeanExpectation P f) '' ℱ))
    {f : α → ℝ} (hf : f ∈ ℱ) :
    empiricalExpectation x f - marginalMeanExpectation P f ≤ nonIIDSupExcess ℱ P x :=
  le_csSup hbdd ⟨f, hf, rfl⟩

theorem abs_sub_le_nonIIDSupDiscrepancy {ℱ : Set (α → ℝ)} {P : κ → Measure α} {x : κ → α}
    (hbdd : BddAbove ((fun f ↦ |empiricalExpectation x f - marginalMeanExpectation P f|) '' ℱ))
    {f : α → ℝ} (hf : f ∈ ℱ) :
    |empiricalExpectation x f - marginalMeanExpectation P f| ≤ nonIIDSupDiscrepancy ℱ P x :=
  le_csSup hbdd ⟨f, hf, rfl⟩

theorem nonIIDSupDiscrepancy_le_iff {ℱ : Set (α → ℝ)} {P : κ → Measure α} {x : κ → α} {B : ℝ}
    (hB : 0 ≤ B)
    (hbdd : BddAbove ((fun f ↦ |empiricalExpectation x f - marginalMeanExpectation P f|) '' ℱ)) :
    nonIIDSupDiscrepancy ℱ P x ≤ B ↔
      ∀ f ∈ ℱ, |empiricalExpectation x f - marginalMeanExpectation P f| ≤ B :=
  ⟨fun h _ hg ↦ (abs_sub_le_nonIIDSupDiscrepancy hbdd hg).trans h, fun h ↦ by
    rcases ℱ.eq_empty_or_nonempty with rfl | hne; · simpa using hB
    exact csSup_le (hne.image _) fun _ ⟨g, hg, hEq⟩ ↦ hEq ▸ h g hg⟩

theorem nonIIDSupExcess_le_iff {ℱ : Set (α → ℝ)} {P : κ → Measure α} {x : κ → α} {B : ℝ}
    (hne : ℱ.Nonempty)
    (hbdd : BddAbove ((fun f ↦ empiricalExpectation x f - marginalMeanExpectation P f) '' ℱ)) :
    nonIIDSupExcess ℱ P x ≤ B ↔
      ∀ f ∈ ℱ, empiricalExpectation x f - marginalMeanExpectation P f ≤ B :=
  ⟨fun h _ hg ↦ (le_nonIIDSupExcess hbdd hg).trans h,
   fun h ↦ csSup_le (hne.image _) fun _ ⟨g, hg, hEq⟩ ↦ hEq ▸ h g hg⟩

theorem nonIIDSupDiscrepancy_mono {ℱ 𝒢 : Set (α → ℝ)} {P : κ → Measure α} {x : κ → α}
    (hsub : ℱ ⊆ 𝒢)
    (hbdd : BddAbove ((fun f ↦ |empiricalExpectation x f - marginalMeanExpectation P f|) '' 𝒢)) :
    nonIIDSupDiscrepancy ℱ P x ≤ nonIIDSupDiscrepancy 𝒢 P x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne; · simp [nonIIDSupDiscrepancy_nonneg]
  exact csSup_le_csSup hbdd (hne.image _) (Set.image_mono hsub)

theorem nonIIDSupExcess_mono {ℱ 𝒢 : Set (α → ℝ)} {P : κ → Measure α} {x : κ → α}
    (hne : ℱ.Nonempty) (hsub : ℱ ⊆ 𝒢)
    (hbdd : BddAbove ((fun f ↦ empiricalExpectation x f - marginalMeanExpectation P f) '' 𝒢)) :
    nonIIDSupExcess ℱ P x ≤ nonIIDSupExcess 𝒢 P x :=
  csSup_le_csSup hbdd (hne.image _) (Set.image_mono hsub)

theorem nonIIDSupExcess_le_nonIIDSupDiscrepancy {ℱ : Set (α → ℝ)} {P : κ → Measure α} {x : κ → α}
    (hne : ℱ.Nonempty)
    (hbdd : BddAbove ((fun f ↦ |empiricalExpectation x f - marginalMeanExpectation P f|) '' ℱ)) :
    nonIIDSupExcess ℱ P x ≤ nonIIDSupDiscrepancy ℱ P x :=
  csSup_le (hne.image _) fun _ ⟨_, hf, hEq⟩ ↦
    hEq ▸ (le_abs_self _).trans (abs_sub_le_nonIIDSupDiscrepancy hbdd hf)

@[simp, grind =] theorem nonIIDSupDiscrepancy_comp_equiv (ℱ : Set (α → ℝ)) (e : κ' ≃ κ)
    (P : κ → Measure α) (x : κ → α) :
    nonIIDSupDiscrepancy ℱ (P ∘ e) (x ∘ e) = nonIIDSupDiscrepancy ℱ P x := by
  simp_rw [nonIIDSupDiscrepancy_def, empiricalExpectation_comp_equiv,
    marginalMeanExpectation_comp_equiv]

@[simp, grind =] theorem nonIIDSupExcess_comp_equiv (ℱ : Set (α → ℝ)) (e : κ' ≃ κ)
    (P : κ → Measure α) (x : κ → α) :
    nonIIDSupExcess ℱ (P ∘ e) (x ∘ e) = nonIIDSupExcess ℱ P x := by
  simp_rw [nonIIDSupExcess_def, empiricalExpectation_comp_equiv, marginalMeanExpectation_comp_equiv]

theorem nonIIDSupDiscrepancy_const_measure [Nonempty κ] (ℱ : Set (α → ℝ)) {P : κ → Measure α}
    {μ : Measure α} (hP : ∀ i, P i = μ) (x : κ → α) :
    nonIIDSupDiscrepancy ℱ P x = empiricalSupDiscrepancy μ ℱ x := by
  simp_rw [nonIIDSupDiscrepancy_def, empiricalSupDiscrepancy_def,
    marginalMeanExpectation_const_measure hP]

@[simp] theorem nonIIDSupDiscrepancy_const_fun [Nonempty κ] (ℱ : Set (α → ℝ)) (μ : Measure α)
    (x : κ → α) : nonIIDSupDiscrepancy ℱ (fun _ : κ ↦ μ) x = empiricalSupDiscrepancy μ ℱ x :=
  nonIIDSupDiscrepancy_const_measure ℱ (fun _ ↦ rfl) x

theorem nonIIDSupExcess_const_measure [Nonempty κ] (ℱ : Set (α → ℝ)) {P : κ → Measure α}
    {μ : Measure α} (hP : ∀ i, P i = μ) (x : κ → α) :
    nonIIDSupExcess ℱ P x = empiricalSupExcess μ ℱ x := by
  simp_rw [nonIIDSupExcess_def, empiricalSupExcess_def, marginalMeanExpectation_const_measure hP]

@[simp] theorem nonIIDSupExcess_const_fun [Nonempty κ] (ℱ : Set (α → ℝ)) (μ : Measure α)
    (x : κ → α) : nonIIDSupExcess ℱ (fun _ : κ ↦ μ) x = empiricalSupExcess μ ℱ x :=
  nonIIDSupExcess_const_measure ℱ (fun _ ↦ rfl) x

private lemma smul_image_eq {ι : Type*} (c : ℝ) (φ : ι → ℝ) (S : Set ι) :
    c • (φ '' S) = (fun i ↦ c * φ i) '' S := by
  ext y; simp only [Set.mem_smul_set, Set.mem_image, smul_eq_mul]
  exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hy⟩ ↦ ⟨f, hf, hy⟩, fun ⟨f, hf, hy⟩ ↦ ⟨_, ⟨f, hf, rfl⟩, hy⟩⟩

/-- Exact conversion between `nonIIDSupDiscrepancy` and unnormalized centered sum supremum. -/
theorem card_mul_nonIIDSupDiscrepancy (ℱ : Set (α → ℝ)) (P : κ → Measure α) (x : κ → α) :
    (Fintype.card κ : ℝ) * nonIIDSupDiscrepancy ℱ P x =
      sSup ((fun f ↦ |∑ i : κ, f (x i) - ∑ i : κ, ∫ a, f a ∂(P i)|) '' ℱ) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rcases ℱ.eq_empty_or_nonempty with rfl | hne <;> simp [Fintype.card_eq_zero, *]
  · have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    rw [nonIIDSupDiscrepancy_def, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hpos.le, smul_image_eq]
    refine congrArg sSup (image_congr fun f _ ↦ ?_)
    rw [← abs_of_pos hpos, ← abs_mul, empiricalExpectation_def, marginalMeanExpectation_def,
      mul_sub, mul_inv_cancel_left₀ hpos.ne', mul_inv_cancel_left₀ hpos.ne']

/-- Exact conversion between `nonIIDSupExcess` and unnormalized centered sum excess. -/
theorem card_mul_nonIIDSupExcess (ℱ : Set (α → ℝ)) (P : κ → Measure α) (x : κ → α) :
    (Fintype.card κ : ℝ) * nonIIDSupExcess ℱ P x =
      sSup ((fun f ↦ ∑ i : κ, f (x i) - ∑ i : κ, ∫ a, f a ∂(P i)) '' ℱ) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rcases ℱ.eq_empty_or_nonempty with rfl | hne <;> simp [Fintype.card_eq_zero, *]
  · have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    rw [nonIIDSupExcess_def, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hpos.le, smul_image_eq]
    refine congrArg sSup (image_congr fun f _ ↦ ?_)
    rw [empiricalExpectation_def, marginalMeanExpectation_def, mul_sub,
      mul_inv_cancel_left₀ hpos.ne', mul_inv_cancel_left₀ hpos.ne']

/-- Unnormalized sum conversion specialized to `indicatorClass 𝒞` for measurable sets. -/
theorem card_mul_nonIIDSupDiscrepancy_indicatorClass {𝒞 : Set (Set α)}
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) (P : κ → Measure α) (x : κ → α) :
    (Fintype.card κ : ℝ) * nonIIDSupDiscrepancy (indicatorClass 𝒞) P x =
      sSup ((fun C : Set α ↦
        |∑ i : κ, (C.indicator (1 : α → ℝ) (x i) - (P i).real C)|) '' 𝒞) := by
  rw [card_mul_nonIIDSupDiscrepancy, indicatorClass_def, ← image_comp]
  refine congrArg sSup (image_congr fun C hC ↦ ?_)
  simp only [Function.comp_apply, Finset.sum_sub_distrib]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by
    simpa [smul_eq_mul] using integral_indicator_one (hmeas C hC)

theorem nonIIDSupDiscrepancy_coe_finset_eq_sup' {s : Finset (α → ℝ)} (hs : s.Nonempty)
    (P : κ → Measure α) (x : κ → α) :
    nonIIDSupDiscrepancy (s : Set (α → ℝ)) P x =
      s.sup' hs (fun f ↦ |empiricalExpectation x f - marginalMeanExpectation P f|) :=
  (Finset.sup'_eq_csSup_image s hs _).symm

theorem nonIIDSupExcess_coe_finset_eq_sup' {s : Finset (α → ℝ)} (hs : s.Nonempty)
    (P : κ → Measure α) (x : κ → α) :
    nonIIDSupExcess (s : Set (α → ℝ)) P x =
      s.sup' hs (fun f ↦ empiricalExpectation x f - marginalMeanExpectation P f) :=
  (Finset.sup'_eq_csSup_image s hs _).symm

end MarginalMeanAndDiscrepancy

/-! ### 2. Heterogeneous McDiarmid Concentration and Gini–VC Symmetrization -/

section HeterogeneousMcDiarmidAndSymmetrization

private lemma abs_csSup_image_sub_le {ι : Type*} {S : Set ι} {u v : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu : BddAbove (u '' S)) (hv : BddAbove (v '' S)) (hdiff : ∀ f ∈ S, |u f - v f| ≤ c) :
    |sSup (u '' S) - sSup (v '' S)| ≤ c := by
  rcases S.eq_empty_or_nonempty with rfl | hne; · simpa using hc
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (csSup_le (hne.image u) ?_),
    sub_le_iff_le_add.mpr (csSup_le (hne.image v) ?_)⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (by linarith [(abs_sub_le_iff.mp (hdiff f hf)).1] : u f ≤ c + v f).trans
      (add_le_add_right (le_csSup hv ⟨f, hf, rfl⟩) c)
  · rintro _ ⟨f, hf, rfl⟩
    exact (by linarith [(abs_sub_le_iff.mp (hdiff f hf)).2] : v f ≤ c + u f).trans
      (add_le_add_right (le_csSup hu ⟨f, hf, rfl⟩) c)

private lemma abs_empExp_sub_coord {α κ : Type*} [Fintype κ] {x x' : κ → α} {i : κ}
    (hxx' : ∀ l, l ≠ i → x l = x' l) {f : α → ℝ} {B : ℝ} (hosc : ∀ a b : α, |f a - f b| ≤ B) :
    |empiricalExpectation x f - empiricalExpectation x' f| ≤ B / (Fintype.card κ : ℝ) := by
  classical
  rw [empiricalExpectation_def, empiricalExpectation_def, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i (fun l _ hli ↦ by rw [hxx' l hli, sub_self]) (by simp), abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hosc (x i) (x' i)) (inv_nonneg.mpr (Nat.cast_nonneg _))

variable {α κ : Type*} [MeasurableSpace α] [Fintype κ]

/-- Countable-class Borel measurability of `nonIIDSupDiscrepancy` on $\alpha^\kappa$. -/
theorem measurable_nonIIDSupDiscrepancy (P : κ → Measure α) {ℱ : Set (α → ℝ)}
    (hcount : ℱ.Countable) (hmeas : ∀ f ∈ ℱ, Measurable f) :
    Measurable (nonIIDSupDiscrepancy ℱ P : (κ → α) → ℝ) :=
  Measurable.sSup hcount fun f hf ↦ continuous_abs.measurable.comp
    ((measurable_empiricalExpectation (hmeas f hf)).sub measurable_const)

/-- Countable-class Borel measurability of `nonIIDSupExcess` on $\alpha^\kappa$. -/
theorem measurable_nonIIDSupExcess (P : κ → Measure α) {ℱ : Set (α → ℝ)}
    (hcount : ℱ.Countable) (hmeas : ∀ f ∈ ℱ, Measurable f) :
    Measurable (nonIIDSupExcess ℱ P : (κ → α) → ℝ) :=
  Measurable.sSup hcount fun f hf ↦
    (measurable_empiricalExpectation (hmeas f hf)).sub measurable_const

private lemma abs_emp_sub_mean_le_of_osc (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {f : α → ℝ} (hf : ∀ i, Integrable f (P i)) {B : ℝ} (hB : 0 ≤ B)
    (hosc : ∀ a b : α, |f a - f b| ≤ B) (x : κ → α) :
    |empiricalExpectation x f - marginalMeanExpectation P f| ≤ B := by
  rcases isEmpty_or_nonempty κ with hκ | hκ; · simpa using hB
  have hpt (i : κ) : |f (x i) - ∫ a, f a ∂(P i)| ≤ B := by
    rw [show f (x i) - ∫ a, f a ∂(P i) = ∫ a, (f (x i) - f a) ∂(P i) by
      rw [integral_sub (integrable_const _) (hf i), integral_const, probReal_univ, one_smul]]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (ae_of_all (P i) fun a ↦ (Real.norm_eq_abs _).trans_le (hosc (x i) a))
  rw [empiricalExpectation_def, marginalMeanExpectation_def, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact ((mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ hpt i)) (inv_nonneg.mpr (Nat.cast_nonneg _)))).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)])

private lemma bddAbove_disc_of_osc (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {ℱ : Set (α → ℝ)} (hint : ∀ f ∈ ℱ, ∀ i, Integrable f (P i)) {B : ℝ} (hB : 0 ≤ B)
    (hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ B) (x : κ → α) :
    BddAbove ((fun f ↦ |empiricalExpectation x f - marginalMeanExpectation P f|) '' ℱ) :=
  ⟨B, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ abs_emp_sub_mean_le_of_osc P (hint f hf) hB (hosc f hf) x⟩

private lemma bddAbove_exc_of_osc (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {ℱ : Set (α → ℝ)} (hint : ∀ f ∈ ℱ, ∀ i, Integrable f (P i)) {B : ℝ} (hB : 0 ≤ B)
    (hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ B) (x : κ → α) :
    BddAbove ((fun f ↦ empiricalExpectation x f - marginalMeanExpectation P f) '' ℱ) :=
  ⟨B, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans
    (abs_emp_sub_mean_le_of_osc P (hint f hf) hB (hosc f hf) x)⟩

private lemma abs_exc_le_of_osc (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {ℱ : Set (α → ℝ)} (hint : ∀ f ∈ ℱ, ∀ i, Integrable f (P i)) {B : ℝ} (hB : 0 ≤ B)
    (hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ B) (x : κ → α) : |nonIIDSupExcess ℱ P x| ≤ B := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩; · simpa using hB
  exact abs_le.mpr
    ⟨(abs_le.mp (abs_emp_sub_mean_le_of_osc P (hint f₀ hf₀) hB (hosc f₀ hf₀) x)).1.trans
        (le_nonIIDSupExcess (bddAbove_exc_of_osc P hint hB hosc x) hf₀),
     (nonIIDSupExcess_le_nonIIDSupDiscrepancy ⟨f₀, hf₀⟩
        (bddAbove_disc_of_osc P hint hB hosc x)).trans
        ((nonIIDSupDiscrepancy_le_iff hB (bddAbove_disc_of_osc P hint hB hosc x)).mpr
          fun f hf ↦ abs_emp_sub_mean_le_of_osc P (hint f hf) hB (hosc f hf) x)⟩

/-- Coordinatewise bounded differences `B / |\kappa|` for `nonIIDSupDiscrepancy ℱ P`. -/
theorem hasBoundedDifferences_nonIIDSupDiscrepancy_of_osc (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {ℱ : Set (α → ℝ)}
    (hint : ∀ f ∈ ℱ, ∀ i, Integrable f (P i)) {B : ℝ} (hB : 0 ≤ B)
    (hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ B) :
    HasBoundedDifferences (nonIIDSupDiscrepancy ℱ P) (fun _ : κ ↦ B / (Fintype.card κ : ℝ)) := by
  rw [hasBoundedDifferences_iff]; intro i x x' hxx'
  exact abs_csSup_image_sub_le (div_nonneg hB (Nat.cast_nonneg _))
    (bddAbove_disc_of_osc P hint hB hosc x) (bddAbove_disc_of_osc P hint hB hosc x') fun f hf ↦
      ((abs_abs_sub_abs_le _ _).trans_eq (by ring_nf)).trans (abs_empExp_sub_coord hxx' (hosc f hf))

/-- Coordinatewise bounded differences `B / |\kappa|` for `nonIIDSupExcess ℱ P`. -/
theorem hasBoundedDifferences_nonIIDSupExcess_of_osc (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {ℱ : Set (α → ℝ)}
    (hint : ∀ f ∈ ℱ, ∀ i, Integrable f (P i)) {B : ℝ} (hB : 0 ≤ B)
    (hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ B) :
    HasBoundedDifferences (nonIIDSupExcess ℱ P) (fun _ : κ ↦ B / (Fintype.card κ : ℝ)) := by
  rw [hasBoundedDifferences_iff]; intro i x x' hxx'
  refine abs_csSup_image_sub_le (div_nonneg hB (Nat.cast_nonneg _))
    (bddAbove_exc_of_osc P hint hB hosc x) (bddAbove_exc_of_osc P hint hB hosc x') fun f hf ↦ ?_
  rw [show (empiricalExpectation x f - marginalMeanExpectation P f) -
      (empiricalExpectation x' f - marginalMeanExpectation P f) =
      empiricalExpectation x f - empiricalExpectation x' f by ring]
  exact abs_empExp_sub_coord hxx' (hosc f hf)

/-- Integrability of `nonIIDSupDiscrepancy ℱ P` under any finite measure on $\alpha^\kappa$. -/
theorem integrable_nonIIDSupDiscrepancy_of_osc (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {ν : Measure (κ → α)} [IsFiniteMeasure ν]
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hint : ∀ f ∈ ℱ, ∀ i, Integrable f (P i)) {B : ℝ} (hB : 0 ≤ B)
    (hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ B) : Integrable (nonIIDSupDiscrepancy ℱ P) ν :=
  (integrable_const B).mono' (measurable_nonIIDSupDiscrepancy P hcount hmeas).aestronglyMeasurable
    (ae_of_all ν fun x ↦ (Real.norm_of_nonneg (nonIIDSupDiscrepancy_nonneg ℱ P x)).trans_le
      ((nonIIDSupDiscrepancy_le_iff hB (bddAbove_disc_of_osc P hint hB hosc x)).mpr
        fun f hf ↦ abs_emp_sub_mean_le_of_osc P (hint f hf) hB (hosc f hf) x))

/-- Integrability of `nonIIDSupExcess ℱ P` under any finite measure on $\alpha^\kappa$. -/
theorem integrable_nonIIDSupExcess_of_osc (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {ν : Measure (κ → α)} [IsFiniteMeasure ν]
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hint : ∀ f ∈ ℱ, ∀ i, Integrable f (P i)) {B : ℝ} (hB : 0 ≤ B)
    (hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ B) : Integrable (nonIIDSupExcess ℱ P) ν :=
  (integrable_const B).mono' (measurable_nonIIDSupExcess P hcount hmeas).aestronglyMeasurable
    (ae_of_all ν fun x ↦ (Real.norm_eq_abs _).trans_le (abs_exc_le_of_osc P hint hB hosc x))

section NonemptyConcentration
variable [Nonempty κ]

private lemma sum_var_proxy_eq {B : ℝ} (hB : 0 ≤ B) :
    (∑ _ : κ, (B / (Fintype.card κ : ℝ)).toNNReal ^ 2 / 4) =
      B.toNNReal ^ 2 / (4 * (Fintype.card κ : ℝ≥0)) := by
  have hne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ext; push_cast
  rw [Real.coe_toNNReal _ (div_nonneg hB (Nat.cast_nonneg _)), Real.coe_toNNReal _ hB]; field_simp

private lemma sum_sq_div_card_eq {B t : ℝ} (hB : 0 < B) :
    -2 * t ^ 2 / ∑ _ : κ, (B / (Fintype.card κ : ℝ)) ^ 2 =
      -2 * (Fintype.card κ : ℝ) * t ^ 2 / B ^ 2 := by
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hBne : B ≠ 0 := hB.ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

/-- **Heterogeneous McDiarmid Sub-Gaussian MGF of `nonIIDSupDiscrepancy`** on `Measure.pi P`. -/
theorem hasSubgaussianMGF_nonIIDSupDiscrepancy_of_osc (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hint : ∀ f ∈ ℱ, ∀ i, Integrable f (P i))
    {B : ℝ} (hB : 0 ≤ B) (hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ B) :
    HasSubgaussianMGF (fun x : κ → α ↦ nonIIDSupDiscrepancy ℱ P x -
      ∫ y, nonIIDSupDiscrepancy ℱ P y ∂Measure.pi P)
      (B.toNNReal ^ 2 / (4 * (Fintype.card κ : ℝ≥0))) (Measure.pi P) :=
  sum_var_proxy_eq (κ := κ) hB ▸ (hasBoundedDifferences_nonIIDSupDiscrepancy_of_osc P hint hB
    hosc).hasSubgaussianMGF_sub_integral P (measurable_nonIIDSupDiscrepancy P hcount hmeas)

/-- **Heterogeneous McDiarmid Sub-Gaussian MGF of `nonIIDSupExcess`** on `Measure.pi P`. -/
theorem hasSubgaussianMGF_nonIIDSupExcess_of_osc (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hint : ∀ f ∈ ℱ, ∀ i, Integrable f (P i))
    {B : ℝ} (hB : 0 ≤ B) (hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ B) :
    HasSubgaussianMGF (fun x : κ → α ↦ nonIIDSupExcess ℱ P x -
      ∫ y, nonIIDSupExcess ℱ P y ∂Measure.pi P)
      (B.toNNReal ^ 2 / (4 * (Fintype.card κ : ℝ≥0))) (Measure.pi P) :=
  sum_var_proxy_eq (κ := κ) hB ▸ (hasBoundedDifferences_nonIIDSupExcess_of_osc P hint hB
    hosc).hasSubgaussianMGF_sub_integral P (measurable_nonIIDSupExcess P hcount hmeas)

/-- **One-sided upper McDiarmid tail bound for `nonIIDSupDiscrepancy`** on `Measure.pi P`. -/
theorem measureReal_nonIIDSupDiscrepancy_sub_ge_le_of_osc (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hint : ∀ f ∈ ℱ, ∀ i, Integrable f (P i))
    {B : ℝ} (hB : 0 < B) (hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x : κ → α |
      t ≤ nonIIDSupDiscrepancy ℱ P x - ∫ y, nonIIDSupDiscrepancy ℱ P y ∂Measure.pi P} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2 / B ^ 2) :=
  sum_sq_div_card_eq (κ := κ) hB ▸ (hasBoundedDifferences_nonIIDSupDiscrepancy_of_osc P hint hB.le
    hosc).measureReal_sub_integral_ge_le P (measurable_nonIIDSupDiscrepancy P hcount hmeas) ht

/-- **One-sided lower McDiarmid tail bound for `nonIIDSupDiscrepancy`** on `Measure.pi P`. -/
theorem measureReal_nonIIDSupDiscrepancy_sub_le_neg_le_of_osc (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hint : ∀ f ∈ ℱ, ∀ i, Integrable f (P i))
    {B : ℝ} (hB : 0 < B) (hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x : κ → α |
      nonIIDSupDiscrepancy ℱ P x - ∫ y, nonIIDSupDiscrepancy ℱ P y ∂Measure.pi P ≤ -t} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2 / B ^ 2) :=
  sum_sq_div_card_eq (κ := κ) hB ▸ (hasBoundedDifferences_nonIIDSupDiscrepancy_of_osc P hint hB.le
    hosc).measureReal_sub_integral_le_neg_le P (measurable_nonIIDSupDiscrepancy P hcount hmeas) ht

/-- **Two-sided McDiarmid tail bound for `nonIIDSupDiscrepancy`** on `Measure.pi P`. -/
theorem measureReal_abs_nonIIDSupDiscrepancy_sub_ge_le_of_osc (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hint : ∀ f ∈ ℱ, ∀ i, Integrable f (P i))
    {B : ℝ} (hB : 0 < B) (hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x : κ → α |
      t ≤ |nonIIDSupDiscrepancy ℱ P x - ∫ y, nonIIDSupDiscrepancy ℱ P y ∂Measure.pi P|} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2 / B ^ 2) :=
  sum_sq_div_card_eq (κ := κ) hB ▸ (hasBoundedDifferences_nonIIDSupDiscrepancy_of_osc P hint hB.le
    hosc).measureReal_abs_sub_integral_ge_le P (measurable_nonIIDSupDiscrepancy P hcount hmeas) ht

/-- **One-sided upper McDiarmid tail bound for `nonIIDSupExcess`** on `Measure.pi P`. -/
theorem measureReal_nonIIDSupExcess_sub_ge_le_of_osc (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hint : ∀ f ∈ ℱ, ∀ i, Integrable f (P i))
    {B : ℝ} (hB : 0 < B) (hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x : κ → α |
      t ≤ nonIIDSupExcess ℱ P x - ∫ y, nonIIDSupExcess ℱ P y ∂Measure.pi P} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2 / B ^ 2) :=
  sum_sq_div_card_eq (κ := κ) hB ▸ (hasBoundedDifferences_nonIIDSupExcess_of_osc P hint hB.le
    hosc).measureReal_sub_integral_ge_le P (measurable_nonIIDSupExcess P hcount hmeas) ht

end NonemptyConcentration

private def heteroCoordSwap {β ι : Type*} (ε : ι → ℤˣ) (p : (ι → β) × (ι → β)) :
    (ι → β) × (ι → β) :=
  (fun i ↦ if ε i = 1 then p.1 i else p.2 i, fun i ↦ if ε i = 1 then p.2 i else p.1 i)

private lemma heteroSwap_mp (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)] (ε : κ → ℤˣ) :
    MeasurePreserving (heteroCoordSwap (β := α) ε)
      ((Measure.pi P).prod (Measure.pi P)) ((Measure.pi P).prod (Measure.pi P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α κ
  let f (i : κ) : α × α → α × α := if ε i = 1 then id else Prod.swap
  have mp_f (i : κ) : MeasurePreserving (f i) ((P i).prod (P i)) ((P i).prod (P i)) := by
    by_cases h : ε i = 1 <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow α α κ P P
  rw [← show (e1 ∘ (fun (z : κ → α × α) i ↦ f i (z i)) ∘ e1.symm) = heteroCoordSwap ε by
    ext p i <;> by_cases h : ε i = 1 <;> simp [e1, f, heteroCoordSwap, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private lemma meas_sup' {β ι : Type*} [MeasurableSpace β] (S : Finset ι) (hS : S.Nonempty)
    (g : ι → β → ℝ) (hg : ∀ j ∈ S, Measurable (g j)) :
    Measurable (fun x ↦ S.sup' hS fun j ↦ g j x) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a s _ hs ih =>
    simp_rw [Finset.sup'_cons hs]
    exact (hg a (Finset.mem_cons_self a s)).max (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

private lemma int_sup' {β ι : Type*} [MeasurableSpace β] {ν : Measure β} (S : Finset ι)
    (hS : S.Nonempty) (g : ι → β → ℝ) (hm : ∀ j ∈ S, Measurable (g j))
    (hi : ∀ j ∈ S, Integrable (g j) ν) : Integrable (fun x ↦ S.sup' hS fun j ↦ g j x) ν := by
  refine Integrable.mono' (integrable_finsetSum S fun j hj ↦ (hi j hj).norm)
    (meas_sup' S hS g hm).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  obtain ⟨j₀, hj₀, hsup⟩ := S.exists_mem_eq_sup' hS fun j ↦ g j x
  rw [hsup]; exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (g j x)) hj₀

private lemma sSup_abs_image (A : Set ℝ) : sSup (abs '' A) = sSup (A ∪ (-·) '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | hA; · simp
  have hiff (C : ℝ) : C ∈ upperBounds (abs '' A) ↔ C ∈ upperBounds (A ∪ (-·) '' A) :=
    ⟨by rintro hC x (h | ⟨u, h, rfl⟩); exacts [(le_abs_self x).trans (hC ⟨x, h, rfl⟩),
      (neg_le_abs u).trans (hC ⟨u, h, rfl⟩)],
     by rintro hC _ ⟨u, hu, rfl⟩; exact abs_le.mpr ⟨neg_le.mp (hC (Or.inr ⟨u, hu, rfl⟩)),
       hC (Or.inl hu)⟩⟩
  by_cases hb : BddAbove (abs '' A)
  · obtain ⟨C, hC⟩ := hb; have hbu : BddAbove (A ∪ (-·) '' A) := ⟨C, (hiff C).mp hC⟩
    exact le_antisymm (csSup_le (hA.image _) ((hiff _).mpr fun _ hx ↦ le_csSup hbu hx))
      (csSup_le (hA.mono subset_union_left) ((hiff _).mp fun _ hx ↦ le_csSup ⟨C, hC⟩ hx))
  · exact (Real.sSup_of_not_bddAbove hb).trans
      (Real.sSup_of_not_bddAbove fun ⟨C, hC⟩ ↦ hb ⟨C, (hiff C).mpr hC⟩).symm

private lemma nonIIDSupDisc_eq_pm (ℱ : Set (α → ℝ)) (P : κ → Measure α) (x : κ → α) :
    nonIIDSupDiscrepancy ℱ P x = nonIIDSupExcess (ℱ ∪ (-·) '' ℱ) P x := by
  let dev (f : α → ℝ) : ℝ := empiricalExpectation x f - marginalMeanExpectation P f
  have hneg (f : α → ℝ) : dev (-f) = -dev f := by
    dsimp only [dev]; rw [Pi.neg_def, empiricalExpectation_neg, marginalMeanExpectation_neg]; ring
  rw [nonIIDSupDiscrepancy_def, nonIIDSupExcess_def,
    show (fun f ↦ |empiricalExpectation x f - marginalMeanExpectation P f|) '' ℱ =
      abs '' (dev '' ℱ) by rw [← image_comp]; rfl, sSup_abs_image, image_union,
    show (-·) '' (dev '' ℱ) = dev '' ((-·) '' ℱ) by
      rw [← image_comp, ← image_comp]; ext; simp [hneg]]

private lemma tendsto_sup'_range {ι : Type*} (u : ℕ → ι) (φ : ι → ℝ)
    (hbdd : BddAbove (range fun k ↦ φ (u k))) :
    Tendsto (fun n : ℕ ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k ↦ φ (u k)) atTop (𝓝 (sSup (range fun k ↦ φ (u k)))) :=
  tendsto_atTop_isLUB (fun _ _ hmn ↦ Finset.sup'_mono (fun k ↦ φ (u k))
    (Finset.range_mono (Nat.add_le_add_right hmn 1)) Finset.nonempty_range_add_one)
    ⟨by rintro _ ⟨n, rfl⟩; exact (Finset.sup'_le_iff _ _).mpr fun k _ ↦ le_csSup hbdd ⟨k, rfl⟩,
     fun _ hb ↦ csSup_le (range_nonempty _) fun _ ⟨k, h⟩ ↦ h ▸ (Finset.le_sup' (fun m ↦ φ (u m))
       (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hb ⟨k, rfl⟩)⟩

private abbrev heteroRadPair (ε : κ → ℤˣ) (v : κ → ℝ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i

private lemma meas_heteroRadPair (ε : κ → ℤˣ) {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun x : κ → α ↦ heteroRadPair ε fun i ↦ f (x i)) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (hf.comp (measurable_pi_apply i)))

private lemma int_heteroRadPair (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    (ε : κ → ℤˣ) {f : α → ℝ} (hf : ∀ i, Integrable f (P i)) :
    Integrable (fun x : κ → α ↦ heteroRadPair ε fun i ↦ f (x i)) (Measure.pi P) :=
  (integrable_finsetSum _ fun i _ ↦ (integrable_comp_eval (μ := P) (hf i)).const_mul _).const_mul _

private lemma int_empExp_pi_hetero (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {f : α → ℝ} (hf : ∀ i, Integrable f (P i)) :
    Integrable (fun x : κ → α ↦ empiricalExpectation x f) (Measure.pi P) := by
  simp_rw [empiricalExpectation_def]
  exact (integrable_finsetSum _ fun i _ ↦ integrable_comp_eval (μ := P) (hf i)).const_mul _

private lemma int_empRad_finset_hetero (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {ℱ : Finset (α → ℝ)} (hm : ∀ f ∈ ℱ, Measurable f) (hi : ∀ f ∈ ℱ, ∀ i, Integrable f (P i)) :
    Integrable (empiricalRademacherComplexity (ℱ : Set (α → ℝ))) (Measure.pi P) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp [show (empiricalRademacherComplexity ∅ : (κ → α) → ℝ) = 0 from
      funext empiricalRademacherComplexity_empty]
  let _ := Classical.decEq κ
  refine ((integrable_finsetSum Finset.univ fun ε _ ↦ int_sup' ℱ hℱ
    (fun f x ↦ heteroRadPair ε (f ∘ x)) (fun f hf ↦ meas_heteroRadPair ε (hm f hf))
    (fun f hf ↦ int_heteroRadPair P ε (hi f hf))).div_const
      (Fintype.card (κ → ℤˣ) : ℝ)).congr (ae_of_all _ fun x ↦ ?_)
  rw [empiricalRademacherComplexity_def, Fintype.expect_eq_sum_div_card]
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ Finset.sup'_eq_csSup_image _ _ _)

private lemma int_absEmpRad_pi_of_bdd (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) (hm : ∀ f ∈ ℱ, Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ M) :
    Integrable (absEmpiricalRademacherComplexity ℱ) (Measure.pi P) :=
  (integrable_const M).mono'
    (measurable_absEmpiricalRademacherComplexity hcount hm).aestronglyMeasurable
    (ae_of_all _ fun x ↦
      (Real.norm_of_nonneg (absEmpiricalRademacherComplexity_nonneg ℱ x)).trans_le
        (absEmpiricalRademacherComplexity_le_of_bdd hM fun f hf i ↦ hbdd f hf (x i)))

private lemma int_empRad_pi_of_bdd (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) (hm : ∀ f ∈ ℱ, Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ M) :
    Integrable (empiricalRademacherComplexity ℱ) (Measure.pi P) :=
  (int_absEmpRad_pi_of_bdd P hcount hm hM hbdd).mono'
    (measurable_empiricalRademacherComplexity hcount hm).aestronglyMeasurable
    (ae_of_all _ fun x ↦
      have hb_x : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C := ⟨M, fun f hf i ↦ hbdd f hf (x i)⟩
      (Real.norm_of_nonneg (empiricalRademacherComplexity_nonneg hb_x)).trans_le
        (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity hb_x))

/-- **Heterogeneous Gini–VC one-sided symmetrization** for nonempty finite classes on
`Measure.pi P`. -/
theorem integral_nonIIDSupExcess_finset_le (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {ℱ : Finset (α → ℝ)} (hℱ : ℱ.Nonempty) (hm : ∀ f ∈ ℱ, Measurable f)
    (hi : ∀ f ∈ ℱ, ∀ i, Integrable f (P i)) :
    ∫ x : κ → α, nonIIDSupExcess (ℱ : Set (α → ℝ)) P x ∂Measure.pi P ≤
      2 * ∫ x : κ → α, empiricalRademacherComplexity (ℱ : Set (α → ℝ)) x ∂Measure.pi P := by
  let _ := Classical.decEq κ; let μ : Measure (κ → α) := Measure.pi P
  let diffSup (p : (κ → α) × (κ → α)) : ℝ :=
    ℱ.sup' hℱ fun f ↦ empiricalExpectation p.1 f - empiricalExpectation p.2 f
  have hm_d : ∀ f ∈ ℱ, Measurable fun p : (κ → α) × (κ → α) ↦
      empiricalExpectation p.1 f - empiricalExpectation p.2 f := fun f hf ↦
    ((measurable_empiricalExpectation (hm f hf)).comp measurable_fst).sub
      ((measurable_empiricalExpectation (hm f hf)).comp measurable_snd)
  have hdiff_meas : Measurable diffSup := meas_sup' ℱ hℱ _ hm_d
  have hdiff_int : Integrable diffSup (μ.prod μ) := int_sup' ℱ hℱ _ hm_d fun f hf ↦
    ((int_empExp_pi_hetero P (hi f hf)).comp_fst _).sub
      ((int_empExp_pi_hetero P (hi f hf)).comp_snd _)
  have hint_sup : Integrable (nonIIDSupExcess (ℱ : Set (α → ℝ)) P) μ :=
    (int_sup' ℱ hℱ (fun f x ↦ empiricalExpectation x f - marginalMeanExpectation P f)
      (fun f hf ↦ (measurable_empiricalExpectation (hm f hf)).sub measurable_const)
      (fun f hf ↦ (int_empExp_pi_hetero P (hi f hf)).sub (integrable_const _))).congr
      (ae_of_all _ fun x ↦ (nonIIDSupExcess_coe_finset_eq_sup' hℱ P x).symm)
  have hdesym : ∫ x, nonIIDSupExcess (ℱ : Set (α → ℝ)) P x ∂μ ≤ ∫ p, diffSup p ∂(μ.prod μ) := by
    refine (integral_mono_ae hint_sup hdiff_int.integral_prod_left ?_).trans_eq
      (integral_prod diffSup hdiff_int).symm
    filter_upwards [hdiff_int.prod_right_ae] with x hx_int
    rw [nonIIDSupExcess_coe_finset_eq_sup' hℱ P x]
    refine (Finset.sup'_le_iff hℱ _).mpr fun f hf ↦ ?_
    have hemp_f := int_empExp_pi_hetero P (hi f hf)
    rw [← integral_empiricalExpectation_pi_hetero P (hi f hf),
      ← one_smul ℝ (empiricalExpectation x f), ← probReal_univ (μ := μ), ← integral_const,
      ← integral_sub (integrable_const _) hemp_f]
    exact integral_mono ((integrable_const _).sub hemp_f) hx_int fun x' ↦
      Finset.le_sup' (fun g ↦ empiricalExpectation x g - empiricalExpectation x' g) hf
  let radTerm (ε : κ → ℤˣ) (x : κ → α) : ℝ := ℱ.sup' hℱ fun f ↦ heteroRadPair ε (f ∘ x)
  have hrad_int (ε) : Integrable (radTerm ε) μ := int_sup' ℱ hℱ _
    (fun f hf ↦ meas_heteroRadPair ε (hm f hf)) (fun f hf ↦ int_heteroRadPair P ε (hi f hf))
  have hswap_le (ε) : ∫ p, diffSup p ∂(μ.prod μ) ≤
      ∫ x, radTerm ε x ∂μ + ∫ x', radTerm (-ε) x' ∂μ := by
    have hmp := heteroSwap_mp P ε
    have hi1 := (hrad_int ε).comp_fst μ; have hi2 := (hrad_int (-ε)).comp_snd μ
    rw [show ∫ p, diffSup p ∂(μ.prod μ) = ∫ p, diffSup (heteroCoordSwap ε p) ∂(μ.prod μ) by
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable hdiff_meas.aestronglyMeasurable]
    refine (integral_mono ((integrable_map_measure hdiff_meas.aestronglyMeasurable
      hmp.measurable.aemeasurable).mp (by rwa [hmp.map_eq])) (hi1.add hi2) fun p ↦
        (Finset.sup'_le_iff hℱ _).mpr fun f hf ↦ ?_).trans_eq
          (by rw [integral_add' hi1 hi2, integral_prod _ hi1, integral_prod_symm _ hi2]; simp)
    rw [show empiricalExpectation (heteroCoordSwap ε p).1 f -
        empiricalExpectation (heteroCoordSwap ε p).2 f =
        heteroRadPair ε (f ∘ p.1) + heteroRadPair (-ε) (f ∘ p.2) by
      rw [empiricalExpectation_def, empiricalExpectation_def]
      simp only [heteroRadPair, Function.comp_apply, Pi.neg_apply, Units.val_neg, Int.cast_neg,
        ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [heteroCoordSwap, h] <;> ring]
    exact add_le_add (Finset.le_sup' (fun g ↦ heteroRadPair ε (g ∘ p.1)) hf)
      (Finset.le_sup' (fun g ↦ heteroRadPair (-ε) (g ∘ p.2)) hf)
  have havg := Finset.le_expect Finset.univ_nonempty fun ε (_ : ε ∈ Finset.univ) ↦ hswap_le ε
  have hneg : (𝔼 ε : κ → ℤˣ, ∫ x', radTerm (-ε) x' ∂μ) = 𝔼 ε : κ → ℤˣ, ∫ x, radTerm ε x ∂μ :=
    Fintype.expect_equiv (Equiv.neg (κ → ℤˣ)) _ _ fun _ ↦ rfl
  have hexp_int : (𝔼 ε, ∫ x, radTerm ε x ∂μ) =
      ∫ x, empiricalRademacherComplexity (ℱ : Set (α → ℝ)) x ∂μ := by
    rw [Fintype.expect_eq_sum_div_card, ← integral_finsetSum _ fun ε _ ↦ hrad_int ε, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [empiricalRademacherComplexity_def, Fintype.expect_eq_sum_div_card]
    exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ Finset.sup'_eq_csSup_image _ _ _)
  rw [Finset.expect_add_distrib, hneg, hexp_int] at havg; linarith

/-- **Heterogeneous Gini–VC two-sided symmetrization** for nonempty finite classes on
`Measure.pi P`. -/
theorem integral_nonIIDSupDiscrepancy_finset_le (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {ℱ : Finset (α → ℝ)} (hℱ : ℱ.Nonempty)
    (hm : ∀ f ∈ ℱ, Measurable f) (hi : ∀ f ∈ ℱ, ∀ i, Integrable f (P i)) :
    ∫ x : κ → α, nonIIDSupDiscrepancy (ℱ : Set (α → ℝ)) P x ∂Measure.pi P ≤
      2 * ∫ x : κ → α, absEmpiricalRademacherComplexity (ℱ : Set (α → ℝ)) x ∂Measure.pi P := by
  classical
  let ℱpm : Finset (α → ℝ) := ℱ ∪ ℱ.image (-·)
  have hcoe : (ℱpm : Set (α → ℝ)) = (ℱ : Set (α → ℝ)) ∪ (-·) '' (ℱ : Set (α → ℝ)) := by
    simp [ℱpm, Finset.coe_union, Finset.coe_image]
  simp_rw [nonIIDSupDisc_eq_pm, absEmpiricalRademacherComplexity_eq_union_neg, ← hcoe]
  exact integral_nonIIDSupExcess_finset_le P (hℱ.mono Finset.subset_union_left)
    (fun h hh ↦ by
      rcases Finset.mem_union.mp hh with hf | hn; · exact hm h hf
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hn; exact (hm f hf).neg)
    (fun h hh i ↦ by
      rcases Finset.mem_union.mp hh with hf | hn; · exact hi h hf i
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hn; exact (hi f hf i).neg)

/-- **Heterogeneous Gini–VC one-sided symmetrization** for countable uniformly bounded classes on
`Measure.pi P`. -/
theorem integral_nonIIDSupExcess_le_two_mul_of_bdd (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hm : ∀ f ∈ ℱ, Measurable f) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ M) :
    ∫ x : κ → α, nonIIDSupExcess ℱ P x ∂Measure.pi P ≤
      2 * ∫ x : κ → α, empiricalRademacherComplexity ℱ x ∂Measure.pi P := by
  have hint_rad := int_empRad_pi_of_bdd P hcount hm hM hbdd
  rcases ℱ.eq_empty_or_nonempty with rfl | hne; · simp
  classical
  obtain ⟨g, rfl⟩ := hcount.exists_eq_range hne
  have hint_f : ∀ f ∈ range g, ∀ i, Integrable f (P i) := fun f hf i ↦
    Integrable.of_bound (hm f hf).aestronglyMeasurable M
      (ae_of_all (P i) fun a ↦ (Real.norm_eq_abs _).trans_le (hbdd f hf a))
  have hosc : ∀ f ∈ range g, ∀ a b : α, |f a - f b| ≤ 2 * M :=
    fun f hf a b ↦ by linarith [abs_sub (f a) (f b), hbdd f hf a, hbdd f hf b]
  let S (n : ℕ) : Finset (α → ℝ) := (Finset.range (n + 1)).image g
  have hS_ne (n) : (S n).Nonempty := Finset.Nonempty.image Finset.nonempty_range_add_one g
  have hS_sub (n) : (S n : Set (α → ℝ)) ⊆ range g := fun _ hf ↦
    let ⟨k, _, hk⟩ := Finset.mem_image.mp hf; hk ▸ mem_range_self k
  have hmS (n) : ∀ f ∈ S n, Measurable f := fun f hf ↦ hm f (hS_sub n hf)
  have hiS (n) : ∀ f ∈ S n, ∀ i, Integrable f (P i) := fun f hf ↦ hint_f f (hS_sub n hf)
  have hstep (n : ℕ) : ∫ x : κ → α, nonIIDSupExcess (S n) P x ∂Measure.pi P ≤
      2 * ∫ x : κ → α, empiricalRademacherComplexity (range g) x ∂Measure.pi P := by
    have h2 := integral_mono (int_empRad_finset_hetero P (hmS n) (hiS n)) hint_rad fun x ↦
      empiricalRademacherComplexity_mono (hS_sub n) ⟨M, fun f hf i ↦ hbdd f hf (x i)⟩
    linarith [integral_nonIIDSupExcess_finset_le P (hS_ne n) (hmS n) (hiS n)]
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M)
    (fun n ↦ (measurable_nonIIDSupExcess P (S n).finite_toSet.countable
      (hmS n)).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le
      (abs_exc_le_of_osc P (hiS n) (mul_nonneg zero_le_two hM)
        (fun f hf ↦ hosc f (hS_sub n hf)) x)) (ae_of_all _ fun x ↦ ?_))
    (Eventually.of_forall hstep)
  rw [show (fun n : ℕ ↦ nonIIDSupExcess (S n) P x) = fun n ↦
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ empiricalExpectation x (g k) - marginalMeanExpectation P (g k) from
      funext fun n ↦ by rw [nonIIDSupExcess_coe_finset_eq_sup' (hS_ne n) P, Finset.sup'_image]; rfl,
    nonIIDSupExcess_def, ← range_comp]
  exact tendsto_sup'_range g (fun f ↦ empiricalExpectation x f - marginalMeanExpectation P f)
    ⟨2 * M, fun _ ⟨k, hk⟩ ↦ hk ▸ (le_abs_self _).trans
      (abs_emp_sub_mean_le_of_osc P (hint_f (g k) (mem_range_self k))
        (mul_nonneg zero_le_two hM) (hosc (g k) (mem_range_self k)) x)⟩

/-- **Heterogeneous Gini–VC two-sided symmetrization** for countable uniformly bounded classes on
`Measure.pi P`. -/
theorem integral_nonIIDSupDiscrepancy_le_two_mul_of_bdd (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hm : ∀ f ∈ ℱ, Measurable f) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ M) :
    ∫ x : κ → α, nonIIDSupDiscrepancy ℱ P x ∂Measure.pi P ≤
      2 * ∫ x : κ → α, absEmpiricalRademacherComplexity ℱ x ∂Measure.pi P := by
  simp_rw [nonIIDSupDisc_eq_pm, absEmpiricalRademacherComplexity_eq_union_neg]
  exact integral_nonIIDSupExcess_le_two_mul_of_bdd P (hcount.union (hcount.image _))
    (by rintro h (hf | ⟨f, hf, rfl⟩); exacts [hm h hf, (hm f hf).neg]) hM
    (by rintro h (hf | ⟨f, hf, rfl⟩) a; exacts [hbdd h hf a, (abs_neg _).trans_le (hbdd f hf a)])

end HeterogeneousMcDiarmidAndSymmetrization

/-! ### 3. Non-i.i.d. Vapnik–Chervonenkis Expectation, Tail, and Window-Maximal Bounds -/

section NonIIDVCBounds

section ProductSpace
variable {α κ : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ]

/-- **Heterogeneous Vapnik–Chervonenkis expected uniform discrepancy bound**:
$\mathbb{E}_{\bigotimes_i P_i}\|\hat{P}_X - \bar{P}\|_{\mathcal{I}_{\mathcal{C}}} \le
2 \sqrt{2 (d \log(|\kappa| + 1) + \log 2) / |\kappa|}$. -/
theorem HasVCDimLe.integral_nonIIDSupDiscrepancy_indicatorClass_le (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d)
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    ∫ x : κ → α, nonIIDSupDiscrepancy (indicatorClass 𝒞) P x ∂Measure.pi P ≤
      2 * √(2 * ((d : ℝ) * Real.log ((Fintype.card κ : ℝ) + 1) + Real.log 2) /
        Fintype.card κ) := by
  refine (integral_nonIIDSupDiscrepancy_le_two_mul_of_bdd P hcount.indicatorClass
    (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
    (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a)).trans
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rcases 𝒞.eq_empty_or_nonempty with rfl | h𝒞
  · simp only [indicatorClass_empty, absEmpiricalRademacherComplexity_empty, integral_zero]
    exact Real.sqrt_nonneg _
  · refine (integral_mono (int_absEmpRad_pi_of_bdd P hcount.indicatorClass
        (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
        (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a))
      (integrable_const _) fun x ↦
        hvc.absEmpiricalRademacherComplexity_indicatorClass_le h𝒞 x).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]

/-- **Heterogeneous Vapnik–Chervonenkis non-asymptotic Gaussian tail bound**. -/
theorem HasVCDimLe.measureReal_nonIIDSupDiscrepancy_indicatorClass_ge_le (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d)
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x : κ → α |
      2 * √(2 * ((d : ℝ) * Real.log ((Fintype.card κ : ℝ) + 1) + Real.log 2) /
        Fintype.card κ) + t ≤ nonIIDSupDiscrepancy (indicatorClass 𝒞) P x} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2) := by
  have hmean := hvc.integral_nonIIDSupDiscrepancy_indicatorClass_le P hcount hmeas
  have hint : ∀ f ∈ indicatorClass 𝒞, ∀ i, Integrable f (P i) := fun f hf i ↦
    (integrable_const (1 : ℝ)).mono'
      (measurable_of_mem_indicatorClass hmeas hf).aestronglyMeasurable
      (ae_of_all (P i) fun a ↦
        (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf a))
  have hsub : {x : κ → α | 2 * √(2 * ((d : ℝ) * Real.log ((Fintype.card κ : ℝ) + 1) +
      Real.log 2) / Fintype.card κ) + t ≤ nonIIDSupDiscrepancy (indicatorClass 𝒞) P x} ⊆
      {x : κ → α | t ≤ nonIIDSupDiscrepancy (indicatorClass 𝒞) P x -
        ∫ y, nonIIDSupDiscrepancy (indicatorClass 𝒞) P y ∂Measure.pi P} :=
    fun _ hx ↦ by dsimp at hx ⊢; linarith
  refine (measureReal_mono hsub).trans ?_
  simpa using measureReal_nonIIDSupDiscrepancy_sub_ge_le_of_osc P hcount.indicatorClass
    (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) hint zero_lt_one
    (fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b) ht

/-- Total-deviation heterogeneous VC Gaussian tail bound above the VC expectation threshold. -/
theorem HasVCDimLe.measureReal_nonIIDSupDiscrepancy_indicatorClass_ge_of_gt_le
    (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)] {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {u : ℝ}
    (hu : 2 * √(2 * ((d : ℝ) * Real.log ((Fintype.card κ : ℝ) + 1) + Real.log 2) /
      Fintype.card κ) ≤ u) :
    (Measure.pi P).real {x : κ → α | u ≤ nonIIDSupDiscrepancy (indicatorClass 𝒞) P x} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) *
        (u - 2 * √(2 * ((d : ℝ) * Real.log ((Fintype.card κ : ℝ) + 1) + Real.log 2) /
          Fintype.card κ)) ^ 2) := by
  simpa only [add_sub_cancel] using hvc.measureReal_nonIIDSupDiscrepancy_indicatorClass_ge_le P
    hcount hmeas (sub_nonneg.mpr hu)

end ProductSpace

section ProcessAndWindowMaximal
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

private lemma sqrt_vc_mono (d : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    √(2 * ((d : ℝ) * Real.log (a + 1) + Real.log 2) * a) ≤
      √(2 * ((d : ℝ) * Real.log (b + 1) + Real.log 2) * b) := by
  have hlog : 0 ≤ Real.log (b + 1) := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact Real.sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (Nat.cast_nonneg d)) _)
    zero_le_two) hab ha (by positivity))

/-- Unnormalized prefix-sum VC tail bound for an independent sequence at prefix length $m \ge 1$. -/
theorem HasVCDimLe.measureReal_sum_indicator_ge_le_of_iIndepFun {Pmeas : Measure Ω}
    [IsProbabilityMeasure Pmeas] {X : ℕ → Ω → α} (hindep : iIndepFun X Pmeas)
    (hX : ∀ k, Measurable (X k)) {𝒞 : Set (Set α)} {d m : ℕ} (hm : 1 ≤ m)
    (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {u : ℝ}
    (hu : 2 * √(2 * ((d : ℝ) * Real.log ((m : ℝ) + 1) + Real.log 2) * m) ≤ u) :
    Pmeas.real {ω | u ≤ sSup ((fun C ↦ |∑ i ∈ Finset.range m,
      (C.indicator (1 : α → ℝ) (X i ω) - (Pmeas.map (X i)).real C)|) '' 𝒞)} ≤
      Real.exp (-2 * (u - 2 * √(2 * ((d : ℝ) * Real.log ((m : ℝ) + 1) + Real.log 2) * m)) ^ 2 /
        m) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  let P : Fin m → Measure α := fun i ↦ Pmeas.map (X i)
  have hP_prob (i) : IsProbabilityMeasure (P i) :=
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  let proj : Ω → (Fin m → α) := fun ω i ↦ X i ω
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun i ↦ hX i
  have hmap_eq : Pmeas.map proj = Measure.pi P :=
    (hindep.precomp Fin.val_injective).map_fun_eq_pi_map fun i ↦ (hX i).aemeasurable
  let E_m : ℝ := 2 * √(2 * ((d : ℝ) * Real.log ((m : ℝ) + 1) + Real.log 2) / m)
  have hmE : (m : ℝ) * E_m = 2 * √(2 * ((d : ℝ) * Real.log ((m : ℝ) + 1) + Real.log 2) * m) := by
    dsimp [E_m]; rw [mul_left_comm]; congr 1
    conv_lhs => arg 1; rw [← Real.sqrt_sq hm_pos.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp [hm_pos.ne']
  have hu_div : E_m ≤ u / m := by rw [le_div_iff₀' hm_pos, hmE]; exact hu
  let Ev : Set (Fin m → α) := {x | u / m ≤ nonIIDSupDiscrepancy (indicatorClass 𝒞) P x}
  have hEv_meas : MeasurableSet Ev := measurableSet_le measurable_const
    (measurable_nonIIDSupDiscrepancy P hcount.indicatorClass
      fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf)
  have hpre : {ω | u ≤ sSup ((fun C ↦ |∑ i ∈ Finset.range m,
      (C.indicator (1 : α → ℝ) (X i ω) - (Pmeas.map (X i)).real C)|) '' 𝒞)} = proj ⁻¹' Ev := by
    ext ω; simp only [mem_ofPred_eq, preimage_ofPred_eq, Ev]; rw [div_le_iff₀' hm_pos]
    have hcard := card_mul_nonIIDSupDiscrepancy_indicatorClass hmeas P (proj ω)
    simp only [Fintype.card_fin] at hcard; rw [hcard]
    refine iff_of_eq (congrArg (u ≤ ·) (congrArg sSup (image_congr fun C _ ↦ congrArg abs ?_)))
    exact (Fin.sum_univ_eq_sum_range (fun i ↦ C.indicator (1 : α → ℝ) (X i ω) -
      (Pmeas.map (X i)).real C) m).symm
  rw [hpre, measureReal_def, ← Measure.map_apply hproj_meas hEv_meas, hmap_eq, ← measureReal_def]
  refine (hvc.measureReal_nonIIDSupDiscrepancy_indicatorClass_ge_of_gt_le P hcount hmeas
    (by simpa [E_m] using hu_div)).trans_eq ?_
  simp only [Fintype.card_fin]
  have hsub : u / (m : ℝ) - E_m = (u - (m : ℝ) * E_m) / m := by field_simp [hm_pos.ne']
  rw [show 2 * √(2 * ((d : ℝ) * Real.log ((m : ℝ) + 1) + Real.log 2) / m) = E_m from rfl,
    hsub, ← hmE]
  congr 1; field_simp [hm_pos.ne']

/-- **Prefix window-maximal VC tail bound** for independent non-i.i.d. sequences. -/
theorem HasVCDimLe.measureReal_exists_prefix_sum_indicator_ge_le {Pmeas : Measure Ω}
    [IsProbabilityMeasure Pmeas] {X : ℕ → Ω → α} (hindep : iIndepFun X Pmeas)
    (hX : ∀ k, Measurable (X k)) {𝒞 : Set (Set α)} {d N : ℕ} (hvc : HasVCDimLe 𝒞 d)
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {u : ℝ} (hu_pos : 0 < u)
    (hu : 4 * √(2 * ((d : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) * N) ≤ u) :
    Pmeas.real {ω | ∃ m ≤ N, u ≤ sSup ((fun C ↦ |∑ i ∈ Finset.range m,
      (C.indicator (1 : α → ℝ) (X i ω) - (Pmeas.map (X i)).real C)|) '' 𝒞)} ≤
      (N : ℝ) * Real.exp (-u ^ 2 / (2 * N)) := by
  let S (m : ℕ) (ω : Ω) : ℝ := sSup ((fun C ↦ |∑ i ∈ Finset.range m,
    (C.indicator (1 : α → ℝ) (X i ω) - (Pmeas.map (X i)).real C)|) '' 𝒞)
  have hS0 (ω) : S 0 ω = 0 := by
    dsimp [S]; rcases 𝒞.eq_empty_or_nonempty with rfl | hne <;> simp [*]
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hemp : {ω | ∃ m ≤ 0, u ≤ S m ω} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, Nat.le_zero, exists_eq_left, hS0, mem_empty_iff_false,
        iff_false, not_le]; exact hu_pos
    change Pmeas.real {ω | ∃ m ≤ 0, u ≤ S m ω} ≤ (0 : ℕ) * Real.exp (-u ^ 2 / (2 * (0 : ℕ)))
    rw [hemp]; simp
  · have hcover : {ω | ∃ m ≤ N, u ≤ S m ω} ⊆ ⋃ m ∈ Finset.Icc 1 N, {ω | u ≤ S m ω} := by
      rintro ω ⟨m, hmN, hω⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · linarith [hS0 ω]
      · exact mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hmN⟩, hω⟩
    refine ((measureReal_mono hcover (measure_ne_top Pmeas _)).trans
      (measureReal_biUnion_finset_le (μ := Pmeas) (Finset.Icc 1 N) fun m ↦ {ω | u ≤ S m ω})).trans
      ((Finset.sum_le_sum fun m hm_mem ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]))
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm_mem
    have hm_real : (0 : ℝ) < m := by exact_mod_cast hm1
    have hrad_le : 2 * √(2 * ((d : ℝ) * Real.log ((m : ℝ) + 1) + Real.log 2) * m) ≤ u / 2 := by
      linarith [sqrt_vc_mono d (Nat.cast_nonneg m) (Nat.cast_le.mpr hmN)]
    refine (hvc.measureReal_sum_indicator_ge_le_of_iIndepFun hindep hX hm1 hcount hmeas
      (by linarith)).trans (Real.exp_le_exp.mpr ?_)
    have hsq_ge : (u / 2) ^ 2 ≤
        (u - 2 * √(2 * ((d : ℝ) * Real.log ((m : ℝ) + 1) + Real.log 2) * m)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hdiv1 : -2 * (u - 2 * √(2 * ((d : ℝ) * Real.log ((m : ℝ) + 1) + Real.log 2) * m)) ^ 2 /
        (m : ℝ) ≤ -(u ^ 2) / (2 * (m : ℝ)) := by
      rw [div_le_div_iff₀ hm_real (by positivity)]; nlinarith [hm_real]
    have hdiv3 : -(u ^ 2) / (2 * (m : ℝ)) ≤ -(u ^ 2) / (2 * (N : ℝ)) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
        (by linarith [Nat.cast_le (α := ℝ).mpr hmN])
    linarith [show -(u ^ 2) / (2 * (N : ℝ)) = -u ^ 2 / (2 * (N : ℝ)) by ring]

private lemma tendsto_vc_window_bound (d : ℕ) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ 4 * √(2 * ((d : ℝ) * Real.log (C * ((n : ℝ) + 1) + 1) + Real.log 2) *
      (C * ((n : ℝ) + 1))) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have harg : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) + 1) + 1) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hC).atTop_add
      tendsto_const_nhds
  have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (C * ((n : ℝ) + 1) + 1) / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ div_nonneg (Real.log_nonneg (by
      nlinarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)) (fun n ↦ ?_)
      (by simpa using (h1.comp harg).const_mul (C + 1))
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden : 0 < C * ((n : ℝ) + 1) + 1 := by positivity
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_right_comm]
    refine (show Real.log (C * ((n : ℝ) + 1) + 1) = (C * ((n : ℝ) + 1) + 1) *
        (Real.log (C * ((n : ℝ) + 1) + 1) / (C * ((n : ℝ) + 1) + 1)) by
      field_simp [hden.ne']).trans_le (mul_le_mul_of_nonneg_right (by linarith)
        (div_nonneg (Real.log_nonneg (by nlinarith)) hden.le))
  have hinside : Tendsto (fun n : ℕ ↦
      (2 * C * d) * (Real.log (C * ((n : ℝ) + 1) + 1) / ((n : ℝ) + 1)) +
        (2 * C * Real.log 2) * ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (hlog_n.const_mul (2 * C * d)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * C * Real.log 2))
  have hroot := (continuous_sqrt.continuousAt.tendsto.comp hinside).const_mul 4
  rw [Real.sqrt_zero, mul_zero] at hroot
  refine hroot.congr fun n ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogC : 0 ≤ Real.log (C * ((n : ℝ) + 1) + 1) :=
    Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  rw [mul_div_assoc]; congr 1; dsimp only [Function.comp_apply]
  calc √(2 * C * d * (Real.log (C * ((n : ℝ) + 1) + 1) / ((n : ℝ) + 1)) +
        2 * C * Real.log 2 * (1 / ((n : ℝ) + 1)))
      = √((2 * ((d : ℝ) * Real.log (C * ((n : ℝ) + 1) + 1) + Real.log 2) *
          (C * ((n : ℝ) + 1))) / ((n : ℝ) + 1) ^ 2) := by congr 1; field_simp [hn_pos.ne']
    _ = √(2 * ((d : ℝ) * Real.log (C * ((n : ℝ) + 1) + 1) + Real.log 2) *
          (C * ((n : ℝ) + 1))) / ((n : ℝ) + 1) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]

private lemma summable_linear_mul_exp_neg {C c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ C * ((n : ℝ) + 1) * Real.exp (-c * ((n : ℝ) + 1))) := by
  let r : ℝ := Real.exp (-c); have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact Real.exp_lt_one_iff.mpr (by linarith)
  refine (((by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr1 :
      Summable fun n : ℕ ↦ (n : ℝ) * r ^ n).add
    (summable_geometric_of_lt_one hr0 (by simpa [Real.norm_of_nonneg hr0] using hr1))).mul_left
      (C * r)).congr fun n ↦ ?_
  have hexp : r * r ^ n = Real.exp (-c * ((n : ℝ) + 1)) := by
    dsimp [r]; rw [← exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  rw [← hexp]; ring

/-- **Triangular-Array Almost-Sure Window-Maximal VC Law of Large Numbers** (`((n : ℝ) + 1)⁻¹`
normalization). -/
theorem HasVCDimLe.ae_tendsto_inv_add_one_mul_biSup_prefix_sum_indicator {Pmeas : Measure Ω}
    [IsProbabilityMeasure Pmeas] {X : ℕ → ℕ → Ω → α} (hindep : ∀ n, iIndepFun (X n) Pmeas)
    (hX : ∀ n i, Measurable (X n i)) {M : ℕ → ℕ}
    (hM : ∃ C > (0 : ℝ), ∀ n : ℕ, (M n : ℝ) ≤ C * ((n : ℝ) + 1))
    {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable)
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    ∀ᵐ ω ∂Pmeas, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ *
      ⨆ m ∈ Finset.range (M n + 1), sSup ((fun C ↦ |∑ i ∈ Finset.range m,
        (C.indicator (1 : α → ℝ) (X n i ω) - (Pmeas.map (X n i)).real C)|) '' 𝒞)) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hM_le⟩ := hM
  let S (n m : ℕ) (ω : Ω) : ℝ := sSup ((fun C₀ ↦ |∑ i ∈ Finset.range m,
    (C₀.indicator (1 : α → ℝ) (X n i ω) - (Pmeas.map (X n i)).real C₀)|) '' 𝒞)
  let W (n : ℕ) (ω : Ω) : ℝ := ((n : ℝ) + 1)⁻¹ * ⨆ m ∈ Finset.range (M n + 1), S n m ω
  have hW_nn (n ω) : 0 ≤ W n ω := mul_nonneg (by positivity)
    (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
      Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _)
  have hbc (k : ℕ) : ∀ᵐ ω ∂Pmeas, ∀ᶠ n : ℕ in atTop, W n ω < (((k : ℝ) + 1))⁻¹ := by
    let ε : ℝ := (((k : ℝ) + 1))⁻¹; have hε : 0 < ε := by positivity
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_vc_window_bound d hC_pos) (ε / 2)
      (half_pos hε)
    let c : ℝ := ε ^ 2 / (8 * C); have hc_pos : 0 < c := by positivity
    have htail_row (n : ℕ) (hn : N₀ ≤ n) : Pmeas {ω | ε ≤ W n ω} ≤
        ENNReal.ofReal (C * ((n : ℝ) + 1) * Real.exp (-c * ((n : ℝ) + 1))) := by
      let u : ℝ := ((n : ℝ) + 1) * (ε / 2); have hu_pos : 0 < u := by positivity
      have hbd_n := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) (by positivity)),
        div_lt_iff₀ (by positivity)] at hbd_n
      have hu_ge : 4 * √(2 * ((d : ℝ) * Real.log ((M n : ℝ) + 1) + Real.log 2) * M n) ≤ u := by
        dsimp [u]; linarith [sqrt_vc_mono d (Nat.cast_nonneg (M n)) (hM_le n)]
      have hset : {ω | ε ≤ W n ω} ⊆ {ω | ∃ m ≤ M n, u ≤ S n m ω} := by
        intro ω hω
        have hle : ((n : ℝ) + 1) * ε ≤ ⨆ m ∈ Finset.range (M n + 1), S n m ω :=
          (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hω
        obtain ⟨m, hm⟩ := exists_lt_of_lt_ciSup
          (by linarith [show 2 * u = ((n : ℝ) + 1) * ε by dsimp [u]; ring] :
            u < ⨆ m ∈ Finset.range (M n + 1), S n m ω)
        have hm_r : m ∈ Finset.range (M n + 1) := by
          by_contra hm_not
          have h0 : (⨆ _ : m ∈ Finset.range (M n + 1), S n m ω) = 0 := by simp [hm_not]
          linarith
        refine ⟨m, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_r), ?_⟩
        simp only [hm_r, ciSup_unique] at hm; exact hm.le
      have hprob := (measureReal_mono hset).trans
        (hvc.measureReal_exists_prefix_sum_indicator_ge_le (hindep n) (hX n) hcount hmeas
          hu_pos hu_ge)
      have hrhs_le : (M n : ℝ) * Real.exp (-u ^ 2 / (2 * (M n : ℝ))) ≤
          C * ((n : ℝ) + 1) * Real.exp (-c * ((n : ℝ) + 1)) := by
        rcases Nat.eq_zero_or_pos (M n) with hMn0 | hMn_pos
        · simp only [hMn0, CharP.cast_eq_zero, zero_mul]; positivity
        · have hMn_real : (0 : ℝ) < M n := by exact_mod_cast hMn_pos
          refine mul_le_mul (hM_le n) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
          have hdiv := div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
            (show 2 * (M n : ℝ) ≤ 2 * (C * ((n : ℝ) + 1)) by linarith [hM_le n])
          have heq : u ^ 2 / (2 * (C * ((n : ℝ) + 1))) = c * ((n : ℝ) + 1) := by
            dsimp [u, c]; field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0), hC_pos.ne']; ring
          rw [neg_div, show -c * ((n : ℝ) + 1) = -(c * ((n : ℝ) + 1)) by ring, neg_le_neg_iff]
          exact heq ▸ hdiv
      rw [← ENNReal.ofReal_toReal (measure_ne_top Pmeas _)]
      exact ENNReal.ofReal_le_ofReal (hprob.trans hrhs_le)
    have hsum_ne_top : (∑' j : ℕ, Pmeas {ω | ε ≤ W (j + N₀) ω}) ≠ ⊤ := by
      have hsh : Summable (fun j : ℕ ↦
          C * (((j + N₀ : ℕ) : ℝ) + 1) * Real.exp (-c * (((j + N₀ : ℕ) : ℝ) + 1))) :=
        (summable_linear_mul_exp_neg (C := C) hc_pos).comp_injective
          fun _ _ h ↦ Nat.add_right_cancel h
      refine ne_top_of_le_ne_top ?_
        (tsum_le_tsum fun j ↦ htail_row (j + N₀) (Nat.le_add_left N₀ j))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (by positivity) (Real.exp_nonneg _))
        hsh]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hω
    exact Filter.eventually_atTop.mpr ⟨K + N₀, fun n hn ↦ not_le.mp
      ((Nat.sub_add_cancel (by omega : N₀ ≤ n)) ▸ hK (n - N₀) (by omega))⟩
  filter_upwards [ae_all_iff.mpr hbc] with ω hω
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (hW_nn n ω), fun η hη ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt η⁻¹
  filter_upwards [hω k] with _ hn using
    hn.trans ((inv_lt_comm₀ hη (by positivity)).mp (by linarith))

/-- **Triangular-Array Almost-Sure Window-Maximal VC Law of Large Numbers** (`(n : ℝ)⁻¹`
normalization). -/
theorem HasVCDimLe.ae_tendsto_inv_mul_biSup_prefix_sum_indicator {Pmeas : Measure Ω}
    [IsProbabilityMeasure Pmeas] {X : ℕ → ℕ → Ω → α} (hindep : ∀ n, iIndepFun (X n) Pmeas)
    (hX : ∀ n i, Measurable (X n i)) {M : ℕ → ℕ}
    (hM : ∃ C > (0 : ℝ), ∀ n : ℕ, (M n : ℝ) ≤ C * (n : ℝ))
    {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable)
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    ∀ᵐ ω ∂Pmeas, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ⨆ m ∈ Finset.range (M n + 1), sSup ((fun C ↦ |∑ i ∈ Finset.range m,
        (C.indicator (1 : α → ℝ) (X n i ω) - (Pmeas.map (X n i)).real C)|) '' 𝒞)) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hM_le⟩ := hM
  have hM' : ∃ C' > (0 : ℝ), ∀ n : ℕ, (M n : ℝ) ≤ C' * ((n : ℝ) + 1) :=
    ⟨C, hC_pos, fun n ↦ (hM_le n).trans (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le)⟩
  filter_upwards [hvc.ae_tendsto_inv_add_one_mul_biSup_prefix_sum_indicator hindep hX hM' hcount
    hmeas] with ω hω
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    refine h0.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp only; field_simp [hnpos.ne']
  have hprod := hratio.mul hω; rw [one_mul] at hprod
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only; rw [← mul_assoc]; congr 1
  field_simp [hn_pos.ne', (by positivity : ((n : ℝ) + 1) ≠ 0)]

end ProcessAndWindowMaximal
end NonIIDVCBounds

/-! ### 4. Planar Open Diagonal Half-Planes and Unconditional Rational Reduction -/

section OpenDiagHalfPlanes

/-- Open planar upper-diagonal half-plane $H_t := \{(a, s) \in \mathbb{R}^2 : t < a + s\}$. -/
def openDiagHalfPlane (t : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | t < p.1 + p.2}

lemma openDiagHalfPlane_def (t : ℝ) : openDiagHalfPlane t = {p : ℝ × ℝ | t < p.1 + p.2} := rfl

@[simp, grind =] theorem mem_openDiagHalfPlane_iff {t : ℝ} {p : ℝ × ℝ} :
    p ∈ openDiagHalfPlane t ↔ t < p.1 + p.2 := Iff.rfl

theorem isOpen_openDiagHalfPlane (t : ℝ) : IsOpen (openDiagHalfPlane t) :=
  isOpen_lt continuous_const (continuous_fst.add continuous_snd)

theorem measurableSet_openDiagHalfPlane (t : ℝ) : MeasurableSet (openDiagHalfPlane t) :=
  (isOpen_openDiagHalfPlane t).measurableSet

/-- Uncountable family $\mathcal{H}_{\mathrm{diag}}(T) := \{H_t : 0 \le t \le T\}$. -/
def openDiagHalfPlanes (T : ℝ) : Set (Set (ℝ × ℝ)) := openDiagHalfPlane '' Icc 0 T

lemma openDiagHalfPlanes_def (T : ℝ) : openDiagHalfPlanes T = openDiagHalfPlane '' Icc 0 T := rfl

@[simp, grind =] theorem mem_openDiagHalfPlanes_iff {T : ℝ} {C : Set (ℝ × ℝ)} :
    C ∈ openDiagHalfPlanes T ↔ ∃ t ∈ Icc (0 : ℝ) T, openDiagHalfPlane t = C := Iff.rfl

theorem measurableSet_of_mem_openDiagHalfPlanes {T : ℝ} {C : Set (ℝ × ℝ)}
    (hC : C ∈ openDiagHalfPlanes T) : MeasurableSet C := by
  obtain ⟨t, _, rfl⟩ := mem_openDiagHalfPlanes_iff.mp hC; exact measurableSet_openDiagHalfPlane t

/-- Countable rational-dense subclass of `openDiagHalfPlanes T`. -/
def ratOpenDiagHalfPlanes (T : ℝ) : Set (Set (ℝ × ℝ)) :=
  openDiagHalfPlane '' (Icc 0 T ∩ (Set.range (Rat.cast : ℚ → ℝ) ∪ {0, T}))

lemma ratOpenDiagHalfPlanes_def (T : ℝ) :
    ratOpenDiagHalfPlanes T =
      openDiagHalfPlane '' (Icc 0 T ∩ (Set.range (Rat.cast : ℚ → ℝ) ∪ {0, T})) := rfl

@[simp, grind =] theorem mem_ratOpenDiagHalfPlanes_iff {T : ℝ} {C : Set (ℝ × ℝ)} :
    C ∈ ratOpenDiagHalfPlanes T ↔
      ∃ t ∈ Icc (0 : ℝ) T ∩ (Set.range (Rat.cast : ℚ → ℝ) ∪ {0, T}),
        openDiagHalfPlane t = C := Iff.rfl

theorem ratOpenDiagHalfPlanes_subset_openDiagHalfPlanes (T : ℝ) :
    ratOpenDiagHalfPlanes T ⊆ openDiagHalfPlanes T := image_mono inter_subset_left

theorem countable_ratOpenDiagHalfPlanes (T : ℝ) : (ratOpenDiagHalfPlanes T).Countable :=
  (((countable_range _).union (Set.toFinite ({0, T} : Set ℝ)).countable).mono
    inter_subset_right).image _

theorem measurableSet_of_mem_ratOpenDiagHalfPlanes {T : ℝ} {C : Set (ℝ × ℝ)}
    (hC : C ∈ ratOpenDiagHalfPlanes T) : MeasurableSet C :=
  measurableSet_of_mem_openDiagHalfPlanes (ratOpenDiagHalfPlanes_subset_openDiagHalfPlanes T hC)

/-- **VC dimension at most $1$ for all open planar diagonal half-planes**. -/
theorem hasVCDimLe_openDiagHalfPlane_one : HasVCDimLe (Set.range openDiagHalfPlane) 1 := by
  intro S hS hshat
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hS
  have hpair : ShattersSet (Set.range openDiagHalfPlane) ({p, q} : Set (ℝ × ℝ)) := by
    simpa using hshat
  have hnot (a b : ℝ × ℝ) (hab : a ≠ b) (hle : a.1 + a.2 ≤ b.1 + b.2)
      (hsh : ShattersSet (Set.range openDiagHalfPlane) ({a, b} : Set (ℝ × ℝ))) : False := by
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hsh (show ({a} : Set (ℝ × ℝ)) ⊆ {a, b} by simp)
    have ha_in : a ∈ ({a, b} : Set (ℝ × ℝ)) ∩ openDiagHalfPlane t := ht.symm ▸ mem_singleton a
    have hb_in : b ∈ ({a, b} : Set (ℝ × ℝ)) ∩ openDiagHalfPlane t :=
      ⟨by simp, lt_of_lt_of_le (mem_openDiagHalfPlane_iff.mp ha_in.2) hle⟩
    rw [ht, mem_singleton_iff] at hb_in; exact hab hb_in.symm
  rcases le_total (p.1 + p.2) (q.1 + q.2) with hle | hle
  · exact hnot p q hpq hle hpair
  · rw [pair_comm] at hpair; exact hnot q p hpq.symm hle hpair

theorem hasVCDimLe_openDiagHalfPlanes_one (T : ℝ) : HasVCDimLe (openDiagHalfPlanes T) 1 :=
  hasVCDimLe_openDiagHalfPlane_one.mono_left (image_subset_range _ _)

theorem hasVCDimLe_ratOpenDiagHalfPlanes_one (T : ℝ) : HasVCDimLe (ratOpenDiagHalfPlanes T) 1 :=
  hasVCDimLe_openDiagHalfPlane_one.mono_left (image_subset_range _ _)

/-- Sharpness: `Set.range openDiagHalfPlane` shatters `{(0, 0)}` and fails `HasVCDimLe _ 0`. -/
theorem not_hasVCDimLe_range_openDiagHalfPlane_zero :
    ¬ HasVCDimLe (Set.range openDiagHalfPlane) 0 := fun h ↦
  h {(0, 0)} (Finset.card_singleton _) fun U hU ↦ by
    rw [Finset.coe_singleton] at hU ⊢
    rcases subset_singleton_iff_eq.mp hU with rfl | rfl
    · refine ⟨openDiagHalfPlane 1, ⟨1, rfl⟩, eq_empty_iff_forall_notMem.mpr fun p ⟨hp1, hp2⟩ ↦ ?_⟩
      rw [mem_singleton_iff.mp hp1] at hp2; simp only [mem_openDiagHalfPlane_iff, add_zero] at hp2
      linarith
    · exact ⟨openDiagHalfPlane (-1), ⟨-1, rfl⟩,
        inter_eq_self_of_subset_left (singleton_subset_iff.mpr (by simp))⟩

/-- Sharpness: for any $T > 0$, `openDiagHalfPlanes T` shatters `{(T / 2, 0)}`. -/
theorem not_hasVCDimLe_openDiagHalfPlanes_zero {T : ℝ} (hT : 0 < T) :
    ¬ HasVCDimLe (openDiagHalfPlanes T) 0 := fun h ↦
  h {(T / 2, 0)} (Finset.card_singleton _) fun U hU ↦ by
    rw [Finset.coe_singleton] at hU ⊢
    rcases subset_singleton_iff_eq.mp hU with rfl | rfl
    · refine ⟨openDiagHalfPlane T, ⟨T, ⟨hT.le, le_rfl⟩, rfl⟩,
        eq_empty_iff_forall_notMem.mpr fun p ⟨hp1, hp2⟩ ↦ ?_⟩
      rw [mem_singleton_iff.mp hp1] at hp2; simp only [mem_openDiagHalfPlane_iff, add_zero] at hp2
      linarith
    · exact ⟨openDiagHalfPlane 0, ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩, inter_eq_self_of_subset_left
        (singleton_subset_iff.mpr (by rw [mem_openDiagHalfPlane_iff, add_zero]; exact half_pos hT))⟩

private lemma bddAbove_sum_openDiag {ι : Type*} (s : Finset ι) (P : ι → Measure (ℝ × ℝ))
    [∀ i, IsFiniteMeasure (P i)] (x : ι → ℝ × ℝ) (S : Set ℝ) :
    BddAbove ((fun t : ℝ ↦ |∑ i ∈ s, ((openDiagHalfPlane t).indicator (1 : (ℝ × ℝ) → ℝ) (x i) -
      (P i).real (openDiagHalfPlane t))|) '' S) :=
  ⟨∑ i ∈ s, (1 + (P i).real univ), fun _ ⟨t, _, h⟩ ↦ h ▸
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans
      (add_le_add (by by_cases hi : x i ∈ openDiagHalfPlane t <;> simp [hi])
        (by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (subset_univ _))))⟩

private lemma tendsto_openDiag_sum_right {ι : Type*} (s : Finset ι) (P : ι → Measure (ℝ × ℝ))
    [∀ i, IsFiniteMeasure (P i)] (x : ι → ℝ × ℝ) {t : ℝ} {q : ℕ → ℚ} (hq_anti : StrictAnti q)
    (hq_gt : ∀ k, t < (q k : ℝ)) (hq_tend : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun k ↦ |∑ i ∈ s, ((openDiagHalfPlane (q k : ℝ)).indicator (1 : (ℝ × ℝ) → ℝ) (x i) -
      (P i).real (openDiagHalfPlane (q k : ℝ)))|) atTop
      (𝓝 |∑ i ∈ s, ((openDiagHalfPlane t).indicator (1 : (ℝ × ℝ) → ℝ) (x i) -
        (P i).real (openDiagHalfPlane t))|) := by
  have hunion : (⋃ k : ℕ, openDiagHalfPlane (q k : ℝ)) = openDiagHalfPlane t := by
    ext p; simp only [mem_iUnion, mem_openDiagHalfPlane_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ (hq_gt k).trans hk, fun hp ↦ (hq_tend.eventually (gt_mem_nhds hp)).exists⟩
  have hmono : Monotone fun k ↦ openDiagHalfPlane (q k : ℝ) := fun a b hab p hp ↦
    (Rat.cast_strictMono.monotone (hq_anti.antitone hab)).trans_lt (mem_openDiagHalfPlane_iff.mp hp)
  have hp_tend (i) : Tendsto (fun k ↦ (P i).real (openDiagHalfPlane (q k : ℝ))) atTop
      (𝓝 ((P i).real (openDiagHalfPlane t))) := by
    have h0 := tendsto_measure_iUnion_atTop (μ := P i) hmono; rw [hunion] at h0
    exact (ENNReal.tendsto_toReal (measure_ne_top (P i) _)).comp h0
  have hind_tend (i) : Tendsto (fun k ↦
      (openDiagHalfPlane (q k : ℝ)).indicator (1 : (ℝ × ℝ) → ℝ) (x i)) atTop
      (𝓝 ((openDiagHalfPlane t).indicator (1 : (ℝ × ℝ) → ℝ) (x i))) := by
    by_cases hp : x i ∈ openDiagHalfPlane t
    · obtain ⟨N, hN⟩ := eventually_atTop.mp (hq_tend.eventually (gt_mem_nhds hp))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      have hk_mem : x i ∈ openDiagHalfPlane (q k : ℝ) := hN k hk; simp [hp, hk_mem]
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
      have hk_not : x i ∉ openDiagHalfPlane (q k : ℝ) := fun hmem ↦ hp ((hq_gt k).trans hmem)
      simp [hp, hk_not]
  exact continuous_abs.continuousAt.tendsto.comp
    (tendsto_finsetSum s fun i _ ↦ (hind_tend i).sub (hp_tend i))

/-- **Exact unconditional uncountable-to-countable supremum identity** on planar open diagonal
half-planes for any finite measures $P_i$ on $\mathbb{R}^2$ without atomlessness. -/
theorem sSup_sum_openDiagHalfPlane_eq_ratOpenDiagHalfPlanes {ι : Type*} (s : Finset ι)
    {T : ℝ} (hT : 0 ≤ T) (P : ι → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (P i)]
    (x : ι → ℝ × ℝ) :
    sSup ((fun t : ℝ ↦ |∑ i ∈ s, ((openDiagHalfPlane t).indicator (1 : (ℝ × ℝ) → ℝ) (x i) -
      (P i).real (openDiagHalfPlane t))|) '' Icc 0 T) =
      sSup ((fun C : Set (ℝ × ℝ) ↦ |∑ i ∈ s, (C.indicator (1 : (ℝ × ℝ) → ℝ) (x i) -
        (P i).real C)|) '' ratOpenDiagHalfPlanes T) := by
  let g (C : Set (ℝ × ℝ)) : ℝ := |∑ i ∈ s, (C.indicator (1 : (ℝ × ℝ) → ℝ) (x i) - (P i).real C)|
  have hrat_eq : g '' ratOpenDiagHalfPlanes T =
      (fun t ↦ g (openDiagHalfPlane t)) '' (Icc 0 T ∩ (Set.range (Rat.cast : ℚ → ℝ) ∪ {0, T})) :=
    by rw [ratOpenDiagHalfPlanes_def, ← image_comp]; rfl
  have hbdd_rat : BddAbove (g '' ratOpenDiagHalfPlanes T) :=
    hrat_eq ▸ bddAbove_sum_openDiag s P x _
  have hbdd_all : BddAbove ((fun t ↦ g (openDiagHalfPlane t)) '' Icc 0 T) :=
    bddAbove_sum_openDiag s P x _
  refine le_antisymm (csSup_le (Nonempty.image _ ⟨0, left_mem_Icc.mpr hT⟩) ?_)
    (csSup_le (Nonempty.image _ ⟨openDiagHalfPlane 0,
      ⟨0, ⟨left_mem_Icc.mpr hT, Or.inr (Or.inl rfl)⟩, rfl⟩⟩) ?_)
  · rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.2 with rfl | htT
    · exact le_csSup hbdd_rat ⟨openDiagHalfPlane t, ⟨t, ⟨ht, Or.inr (Or.inr rfl)⟩, rfl⟩, rfl⟩
    · obtain ⟨q, hq_anti, hq_ioo, hq_tend⟩ :=
        Rat.denseRange_cast.exists_seq_strictAnti_tendsto_of_lt Rat.cast_strictMono.monotone htT
      exact le_of_tendsto (tendsto_openDiag_sum_right s P x hq_anti (fun k ↦ (hq_ioo k).1)
        hq_tend) (Eventually.of_forall fun k ↦ le_csSup hbdd_rat ⟨openDiagHalfPlane (q k : ℝ),
          ⟨q k, ⟨⟨ht.1.trans (hq_ioo k).1.le, (hq_ioo k).2.le⟩,
            Or.inl (mem_range_self (q k))⟩, rfl⟩, rfl⟩)
  · rintro _ ⟨C, hC, rfl⟩
    obtain ⟨t, ht, rfl⟩ := mem_ratOpenDiagHalfPlanes_iff.mp hC
    exact le_csSup hbdd_all ⟨t, ht.1, rfl⟩

/-- **Exact unconditional rational reduction for `nonIIDSupDiscrepancy`** without atomlessness. -/
theorem nonIIDSupDiscrepancy_openDiagHalfPlanes_eq_rat {κ : Type*} [Fintype κ] {T : ℝ}
    (hT : 0 ≤ T) (P : κ → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (P i)] (x : κ → ℝ × ℝ) :
    nonIIDSupDiscrepancy (indicatorClass (openDiagHalfPlanes T)) P x =
      nonIIDSupDiscrepancy (indicatorClass (ratOpenDiagHalfPlanes T)) P x := by
  rcases isEmpty_or_nonempty κ with hκ | hκ; · simp
  refine mul_left_cancel₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := κ))).ne' ?_
  rw [card_mul_nonIIDSupDiscrepancy_indicatorClass
      (fun _ hC ↦ measurableSet_of_mem_openDiagHalfPlanes hC) P x,
    card_mul_nonIIDSupDiscrepancy_indicatorClass
      (fun _ hC ↦ measurableSet_of_mem_ratOpenDiagHalfPlanes hC) P x,
    openDiagHalfPlanes_def, ← image_comp]
  exact sSup_sum_openDiagHalfPlane_eq_ratOpenDiagHalfPlanes Finset.univ hT P x

/-- **Uncountable Triangular-Array Almost-Sure Window-Maximal LLN on Open Diagonal Half-Planes**
(`((n : ℝ) + 1)⁻¹` normalization). -/
theorem ae_tendsto_inv_add_one_mul_biSup_prefix_sum_openDiagHalfPlane {Ω : Type*}
    [MeasurableSpace Ω] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {X : ℕ → ℕ → Ω → ℝ × ℝ} (hindep : ∀ n, iIndepFun (X n) Pmeas)
    (hX : ∀ n i, Measurable (X n i)) {M : ℕ → ℕ}
    (hM : ∃ C > (0 : ℝ), ∀ n : ℕ, (M n : ℝ) ≤ C * ((n : ℝ) + 1)) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂Pmeas, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ *
      ⨆ m ∈ Finset.range (M n + 1), sSup ((fun t : ℝ ↦ |∑ i ∈ Finset.range m,
        ((openDiagHalfPlane t).indicator (1 : (ℝ × ℝ) → ℝ) (X n i ω) -
          (Pmeas.map (X n i)).real (openDiagHalfPlane t))|) '' Icc 0 T)) atTop (𝓝 0) :=
  ((hasVCDimLe_ratOpenDiagHalfPlanes_one T).ae_tendsto_inv_add_one_mul_biSup_prefix_sum_indicator
    hindep hX hM (countable_ratOpenDiagHalfPlanes T)
    fun _ hC ↦ measurableSet_of_mem_ratOpenDiagHalfPlanes hC).mono fun ω hω ↦
    hω.congr fun n ↦ congrArg _ (iSup_congr fun m ↦ iSup_congr fun _ ↦
      (sSup_sum_openDiagHalfPlane_eq_ratOpenDiagHalfPlanes (Finset.range m) hT
        (fun i ↦ Pmeas.map (X n i)) (fun i ↦ X n i ω)).symm)

/-- **Uncountable Triangular-Array Almost-Sure Window-Maximal LLN on Open Diagonal Half-Planes**
(`(n : ℝ)⁻¹` normalization). -/
theorem ae_tendsto_inv_mul_biSup_prefix_sum_openDiagHalfPlane {Ω : Type*} [MeasurableSpace Ω]
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas] {X : ℕ → ℕ → Ω → ℝ × ℝ}
    (hindep : ∀ n, iIndepFun (X n) Pmeas) (hX : ∀ n i, Measurable (X n i)) {M : ℕ → ℕ}
    (hM : ∃ C > (0 : ℝ), ∀ n : ℕ, (M n : ℝ) ≤ C * (n : ℝ)) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂Pmeas, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ⨆ m ∈ Finset.range (M n + 1), sSup ((fun t : ℝ ↦ |∑ i ∈ Finset.range m,
        ((openDiagHalfPlane t).indicator (1 : (ℝ × ℝ) → ℝ) (X n i ω) -
          (Pmeas.map (X n i)).real (openDiagHalfPlane t))|) '' Icc 0 T)) atTop (𝓝 0) :=
  ((hasVCDimLe_ratOpenDiagHalfPlanes_one T).ae_tendsto_inv_mul_biSup_prefix_sum_indicator
    hindep hX hM (countable_ratOpenDiagHalfPlanes T)
    fun _ hC ↦ measurableSet_of_mem_ratOpenDiagHalfPlanes hC).mono fun ω hω ↦
    hω.congr fun n ↦ congrArg _ (iSup_congr fun m ↦ iSup_congr fun _ ↦
      (sSup_sum_openDiagHalfPlane_eq_ratOpenDiagHalfPlanes (Finset.range m) hT
        (fun i ↦ Pmeas.map (X n i)) (fun i ↦ X n i ω)).symm)

/-- **Nontrivial positive witness**: genuinely non-i.i.d. coordinate probability measures
`P : Fin 2 → Measure (ℝ × ℝ)` (`P 0 ≠ P 1`) satisfying the non-i.i.d. VC expectation bound on
`openDiagHalfPlanes 1`. -/
theorem exists_nontrivial_nonIID_openDiagHalfPlanes_vc_witness :
    ∃ P : Fin 2 → Measure (ℝ × ℝ), (∀ i, IsProbabilityMeasure (P i)) ∧ P 0 ≠ P 1 ∧
      ∫ x : Fin 2 → ℝ × ℝ,
        nonIIDSupDiscrepancy (indicatorClass (openDiagHalfPlanes 1)) P x ∂Measure.pi P ≤
        2 * √(2 * (Real.log 3 + Real.log 2) / 2) := by
  let P : Fin 2 → Measure (ℝ × ℝ) := fun i ↦ Measure.dirac ((i : ℝ), 0)
  refine ⟨P, fun _ ↦ inferInstance,
    fun h ↦ by simpa [P] using congrArg (· ({(0, 0)} : Set (ℝ × ℝ))) h, ?_⟩
  have hvc :=
    (hasVCDimLe_ratOpenDiagHalfPlanes_one 1).integral_nonIIDSupDiscrepancy_indicatorClass_le
      P (countable_ratOpenDiagHalfPlanes 1)
      (fun _ hC ↦ measurableSet_of_mem_ratOpenDiagHalfPlanes hC)
  rw [show (fun x : Fin 2 → ℝ × ℝ ↦
      nonIIDSupDiscrepancy (indicatorClass (openDiagHalfPlanes 1)) P x) =
      fun x ↦ nonIIDSupDiscrepancy (indicatorClass (ratOpenDiagHalfPlanes 1)) P x from
    funext fun x ↦ nonIIDSupDiscrepancy_openDiagHalfPlanes_eq_rat zero_le_one P x]
  simpa [Fintype.card_fin, show (2 : ℝ) + 1 = 3 by norm_num] using hvc

/-- **Sharpness / negative witness**: `{C : Set ℝ | C.Finite}` has infinite VC dimension, and
under genuinely non-i.i.d. atomless Gaussian laws `P i = gaussianReal (i : ℝ) 1` (`P 0 ≠ P 1`),
its uniform empirical discrepancy equals `1` identically at every sample size `n + 1`. -/
theorem exists_nontrivial_nonVC_finiteIndicatorClass_sharpness :
    ∃ 𝒞 : Set (Set ℝ), (∀ d : ℕ, ¬ HasVCDimLe 𝒞 d) ∧
      ∃ P : ℕ → Measure ℝ, (∀ i, IsProbabilityMeasure (P i)) ∧ P 0 ≠ P 1 ∧
        ∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
          nonIIDSupDiscrepancy (indicatorClass 𝒞) (fun i : Fin (n + 1) ↦ P i.val) x = 1 := by
  let 𝒞 : Set (Set ℝ) := {C : Set ℝ | C.Finite}
  let P : ℕ → Measure ℝ := fun i ↦ gaussianReal (i : ℝ) 1
  have hP01 : P 0 ≠ P 1 := fun h ↦ by
    have hmean := congrArg (fun μ : Measure ℝ ↦ ∫ y, y ∂μ) h
    simp only [P, integral_id_gaussianReal, Nat.cast_zero, Nat.cast_one] at hmean; norm_num at hmean
  refine ⟨𝒞, fun d hvc ↦ ?_, P, fun _ ↦ inferInstance, hP01, fun n x ↦ ?_⟩
  · exact hvc ((Finset.range (d + 1)).image (Nat.cast : ℕ → ℝ))
      (by rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range])
      fun U hU ↦ ⟨U, (Finset.finite_toSet _).subset hU, inter_eq_self_of_subset_right hU⟩
  · have hprob : ∀ i : Fin (n + 1), IsProbabilityMeasure (P i.val) := fun _ ↦ inferInstance
    have hnoatoms : ∀ i : Fin (n + 1), NullSingletonClass (P i.val) :=
      fun _ ↦ nullSingletonClass_gaussianReal one_ne_zero
    let Q : Fin (n + 1) → Measure ℝ := fun i ↦ P i.val
    let F : Set ℝ := (Finset.univ.image x : Set ℝ)
    have hF : F ∈ 𝒞 := Finset.finite_toSet _
    have hEmp : empiricalExpectation x (F.indicator (1 : ℝ → ℝ)) = 1 := by
      rw [empiricalExpectation_def]
      simp_rw [fun i ↦ show F.indicator (1 : ℝ → ℝ) (x i) = 1 from by
        rw [indicator_of_mem (Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ i)))]
        rfl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) 1
    have hMean : marginalMeanExpectation Q (F.indicator (1 : ℝ → ℝ)) = 0 := by
      have h0 (i : Fin (n + 1)) : ∫ a, F.indicator (1 : ℝ → ℝ) a ∂(Q i) = 0 := by
        rw [integral_indicator_one hF.measurableSet, measureReal_def,
          (Finset.finite_toSet _).measure_zero (Q i)]; simp
      simp_rw [marginalMeanExpectation_def, h0]; simp
    have hin : (1 : ℝ) ∈ (fun f ↦ |empiricalExpectation x f - marginalMeanExpectation Q f|) ''
        indicatorClass 𝒞 := ⟨F.indicator (1 : ℝ → ℝ), indicator_mem_indicatorClass hF, by
      dsimp only; rw [hEmp, hMean, sub_zero, abs_one]⟩
    have hpt (f) (hf : f ∈ indicatorClass 𝒞) :
        |empiricalExpectation x f - marginalMeanExpectation Q f| ≤ 1 :=
      abs_emp_sub_mean_le_of_osc Q (fun i ↦ (integrable_const (1 : ℝ)).mono'
        (measurable_of_mem_indicatorClass (fun C (hC : Set.Finite C) ↦ hC.measurableSet)
          hf).aestronglyMeasurable
        (ae_of_all _ fun a ↦ (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf a)))
        zero_le_one (fun a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b) x
    exact le_antisymm (csSup_le ⟨1, hin⟩ (by rintro _ ⟨f, hf, rfl⟩; exact hpt f hf))
      (le_csSup ⟨1, by rintro _ ⟨f, hf, rfl⟩; exact hpt f hf⟩ hin)

end OpenDiagHalfPlanes

end ProbabilityTheory
