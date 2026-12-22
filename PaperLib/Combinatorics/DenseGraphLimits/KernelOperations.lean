module

public import PaperLib.Combinatorics.DenseGraphLimits.KernelDensity
public import PaperLib.Combinatorics.DenseGraphLimits.Operations
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.MeasureTheory.Constructions.UnitInterval

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Symmetric-Kernel Operations: Constants, Dilation, Regularity, and Tensor Products

This module develops reusable operations and structural homomorphism-density formulas for bounded
symmetric kernels `SymmKernel Ω μ` on probability spaces `(Ω, μ)`:

1. **Constant kernels, support restriction, and affine expansion**:
   `SymmKernel.const`, uniform homomorphism-density bounds `abs_kernelHomDensity_le`, invariance
   under deleting isolated vertices (`kernelHomDensity_induce_support` and
   `kernelHomDensity_induce_compl_singleton`), and the subgraph expansion of
   `kernelHomDensity F (SymmKernel.const μ c + U)` over edge subsets of `F`.
2. **Pullback, matrix kernels, and tensor products**:
   measure-preserving pullback invariance `kernelHomDensity_comap`, finite symmetric-matrix kernels
   `SymmKernel.ofMatrix`, binary tensor products `SymmKernel.tensor` and finite-indexed tensor
   products `SymmKernel.piTensor`, with multiplicativity `kernelHomDensity_tensor` and
   `kernelHomDensity_piTensor`.
3. **Unit-interval kernel dilation**:
   scaling a kernel `K : SymmKernel I volume` onto `[0, δ]^2` (`SymmKernel.scaleDown`), yielding
   `kernelHomDensity F (K.scaleDown δ) = (δ : ℝ) ^ Fintype.card F.support * kernelHomDensity F K`.
4. **Regular kernels and degree-one vertex reduction**:
   `SymmKernel.IsRegularOf K d` (`∀ᵐ x ∂μ, K.degree x = d`), preservation under pullback and
   `0`-regular dilation, degree-one vertex elimination `kernelHomDensity_eq_mul_of_degree_eq_one`,
   and vanishing of `kernelHomDensity F K` for every nonempty acyclic graph `F` in a `0`-regular
   kernel.

## Main declarations

- `TauCeti.DenseGraphLimits.SymmKernel.const`, `TauCeti.DenseGraphLimits.SymmKernel.ofMatrix`,
  `TauCeti.DenseGraphLimits.SymmKernel.tensor`, `TauCeti.DenseGraphLimits.SymmKernel.piTensor`,
  `TauCeti.DenseGraphLimits.SymmKernel.scaleDown`, `TauCeti.DenseGraphLimits.SymmKernel.IsRegularOf`
- `DenseGraphLimits.abs_kernelHomDensity_le`, `DenseGraphLimits.abs_kernelHomDensity_le_one`,
  `DenseGraphLimits.kernelHomDensity_induce_support`,
  `DenseGraphLimits.kernelHomDensity_induce_compl_singleton`,
  `DenseGraphLimits.homDensity_induce_support`,
  `DenseGraphLimits.kernelHomDensity_const_add`,
  `DenseGraphLimits.kernelHomDensity_fromEdgeSet_singleton`,
  `DenseGraphLimits.kernelHomDensity_comap`, `DenseGraphLimits.kernelHomDensity_tensor`,
  `DenseGraphLimits.kernelHomDensity_piTensor`, `DenseGraphLimits.kernelHomDensity_scaleDown`,
  `DenseGraphLimits.kernelHomDensity_eq_mul_of_degree_eq_one`,
  `DenseGraphLimits.kernelHomDensity_eq_zero_of_isRegularOf_zero_of_isAcyclic`

## References

* Natalie Behague, Natasha Morrison, Jonathan A. Noel, *Common pairs of graphs*,
  arXiv:2208.02045 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped unitInterval

/-! ### 1. Constant, finite-matrix, tensor, and dilated symmetric kernels -/

namespace TauCeti.DenseGraphLimits.SymmKernel

section ConstAndMatrix

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The constant symmetric kernel taking value `c : ℝ` everywhere on `Ω × Ω`. -/
def const (μ : Measure Ω) (c : ℝ) : SymmKernel Ω μ where
  toFun _ _ := c
  symm' _ _ := rfl
  meas' := measurable_const
  bdd' := ⟨|c|, fun _ _ ↦ le_rfl⟩

/-- Definitional characterization of `SymmKernel.const`. -/
theorem const_def (μ : Measure Ω) (c : ℝ) : ⇑(const μ c) = fun _ _ ↦ c := by rfl

@[simp, grind =]
theorem const_apply (μ : Measure Ω) (c : ℝ) (x y : Ω) : const μ c x y = c := by rfl

@[simp]
theorem const_zero (μ : Measure Ω) : const μ 0 = 0 := by
  ext x y; rfl

@[simp]
theorem const_add (μ : Measure Ω) (a b : ℝ) : const μ (a + b) = const μ a + const μ b := by
  ext x y; rfl

@[simp]
theorem const_neg (μ : Measure Ω) (c : ℝ) : const μ (-c) = -const μ c := by
  ext x y; rfl

@[simp]
theorem const_sub (μ : Measure Ω) (a b : ℝ) : const μ (a - b) = const μ a - const μ b := by
  ext x y; rfl

@[simp]
theorem const_smul (μ : Measure Ω) (a b : ℝ) : a • const μ b = const μ (a * b) := by
  ext x y; rfl

@[simp]
theorem const_comap {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω) (ν : Measure Ω')
    (c : ℝ) {f : Ω' → Ω} (hf : Measurable f) :
    (const μ c).comap f hf ν = const ν c := by
  ext x y; simp

@[simp]
theorem toSymmKernel_const (μ : Measure Ω) [IsProbabilityMeasure μ] (p : I) :
    (Graphon.const μ p).toSymmKernel = const μ (p : ℝ) := by
  apply DFunLike.coe_injective
  ext x y
  simp [Graphon.coe_toSymmKernel, Graphon.const_apply]

/-- The symmetric kernel associated to a real symmetric matrix `M` on a finite discrete
measurable space `κ`. -/
def ofMatrix {κ : Type*} [MeasurableSpace κ] [Finite κ] [MeasurableSingletonClass κ]
    (ν : Measure κ) (M : κ → κ → ℝ) (hM : ∀ i j, M i j = M j i) : SymmKernel κ ν where
  toFun := M
  symm' := hM
  meas' := measurable_of_countable _
  bdd' := by
    have := Fintype.ofFinite κ
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · exact ⟨0, fun i ↦ isEmptyElim i⟩
    · let s : Finset ℝ := Finset.univ.image fun p : κ × κ ↦ |M p.1 p.2|
      have hs : s.Nonempty := Finset.image_nonempty.2 Finset.univ_nonempty
      refine ⟨s.max' hs, fun i j ↦
        Finset.le_max' s _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))⟩

/-- Definitional evaluation of `SymmKernel.ofMatrix`. -/
@[simp, grind =]
theorem ofMatrix_apply {κ : Type*} [MeasurableSpace κ] [Finite κ] [MeasurableSingletonClass κ]
    (ν : Measure κ) (M : κ → κ → ℝ) (hM : ∀ i j, M i j = M j i) (i j : κ) :
    ofMatrix ν M hM i j = M i j := by rfl

end ConstAndMatrix

section DegreeAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

@[simp]
theorem degree_const (c : ℝ) (x : Ω) : (const μ c).degree x = c := by
  simp [degree_def]

omit [IsProbabilityMeasure μ] in
@[simp]
theorem degree_neg (K : SymmKernel Ω μ) (x : Ω) : (-K).degree x = -K.degree x := by
  simp [degree_def, integral_neg]

omit [IsProbabilityMeasure μ] in
@[simp]
theorem degree_smul (c : ℝ) (K : SymmKernel Ω μ) (x : Ω) : (c • K).degree x = c * K.degree x := by
  simp [degree_def, integral_const_mul]

@[simp]
theorem degree_add (K L : SymmKernel Ω μ) (x : Ω) :
    (K + L).degree x = K.degree x + L.degree x := by
  simp [degree_def, integral_add (K.integrable_slice x) (L.integrable_slice x)]

@[simp]
theorem degree_sub (K L : SymmKernel Ω μ) (x : Ω) :
    (K - L).degree x = K.degree x - L.degree x := by
  simp [degree_def, integral_sub (K.integrable_slice x) (L.integrable_slice x)]

omit [IsProbabilityMeasure μ] in
@[simp]
theorem degree_comap {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    (K : SymmKernel Ω μ) {f : Ω' → Ω} (hf : MeasurePreserving f ν μ) (x : Ω') :
    (K.comap f hf.measurable ν).degree x = K.degree (f x) := by
  rw [degree_def, degree_def]
  simp_rw [comap_apply]
  symm
  rw [← integral_map hf.measurable.aemeasurable
    (by rw [hf.map_eq]; exact (K.measurable.comp measurable_prodMk_left).aestronglyMeasurable),
    hf.map_eq]

@[simp]
theorem meanDegree_const (c : ℝ) : (const μ c).meanDegree = c := by
  simp [meanDegree_def]

omit [IsProbabilityMeasure μ] in
@[simp]
theorem meanDegree_neg (K : SymmKernel Ω μ) : (-K).meanDegree = -K.meanDegree := by
  simp [meanDegree_def, integral_neg]

omit [IsProbabilityMeasure μ] in
@[simp]
theorem meanDegree_smul (c : ℝ) (K : SymmKernel Ω μ) : (c • K).meanDegree = c * K.meanDegree := by
  simp [meanDegree_def, integral_const_mul]

@[simp]
theorem meanDegree_add (K L : SymmKernel Ω μ) :
    (K + L).meanDegree = K.meanDegree + L.meanDegree := by
  simp [meanDegree_def, integral_add K.integrable_degree L.integrable_degree]

@[simp]
theorem meanDegree_sub (K L : SymmKernel Ω μ) :
    (K - L).meanDegree = K.meanDegree - L.meanDegree := by
  simp [meanDegree_def, integral_sub K.integrable_degree L.integrable_degree]

end DegreeAlgebra

section TensorProducts

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}

/-- The binary **tensor product** of symmetric kernels `K` on `(Ω₁, μ₁)` and `L` on `(Ω₂, μ₂)`. -/
def tensor (K : SymmKernel Ω₁ μ₁) (L : SymmKernel Ω₂ μ₂) :
    SymmKernel (Ω₁ × Ω₂) (μ₁.prod μ₂) where
  toFun p q := K p.1 q.1 * L p.2 q.2
  symm' p q := by rw [K.symm, L.symm]
  meas' := (K.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).mul
    (L.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)))
  bdd' := by
    obtain ⟨CK, hCK⟩ := K.exists_bound
    obtain ⟨CL, hCL⟩ := L.exists_bound
    refine ⟨max CK 0 * max CL 0, fun p q ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul ((hCK p.1 q.1).trans (le_max_left _ _))
      ((hCL p.2 q.2).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)

/-- Definitional formula for `SymmKernel.tensor`. -/
theorem tensor_def (K : SymmKernel Ω₁ μ₁) (L : SymmKernel Ω₂ μ₂) :
    ⇑(K.tensor L) = fun p q ↦ K p.1 q.1 * L p.2 q.2 := by rfl

@[simp, grind =]
theorem tensor_apply (K : SymmKernel Ω₁ μ₁) (L : SymmKernel Ω₂ μ₂) (p q : Ω₁ × Ω₂) :
    K.tensor L p q = K p.1 q.1 * L p.2 q.2 := by rfl

theorem abs_tensor_le {K : SymmKernel Ω₁ μ₁} {L : SymmKernel Ω₂ μ₂} {CK CL : ℝ}
    (hCK : 0 ≤ CK) (hK : ∀ x y, |K x y| ≤ CK) (hL : ∀ x y, |L x y| ≤ CL) (p q : Ω₁ × Ω₂) :
    |K.tensor L p q| ≤ CK * CL := by
  rw [tensor_apply, abs_mul]
  exact mul_le_mul (hK p.1 q.1) (hL p.2 q.2) (abs_nonneg _) hCK

@[simp]
theorem toSymmKernel_tensor [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    (U.tensor W).toSymmKernel = U.toSymmKernel.tensor W.toSymmKernel := by
  apply DFunLike.coe_injective
  ext p q
  simp [Graphon.coe_toSymmKernel, Graphon.tensor_apply]

/-- The finite **indexed tensor product** of symmetric kernels `K : ι → SymmKernel Ω μ` on
`(ι → Ω, Measure.pi fun _ ↦ μ)`. -/
def piTensor {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (K : ι → SymmKernel Ω μ) : SymmKernel (ι → Ω) (Measure.pi fun _ : ι ↦ μ) where
  toFun x y := ∏ i, K i (x i) (y i)
  symm' x y := Finset.prod_congr rfl fun i _ ↦ (K i).symm (x i) (y i)
  meas' := Finset.measurable_prod _ fun i _ ↦ by
    change Measurable (Function.uncurry ⇑(K i) ∘ fun p : (ι → Ω) × (ι → Ω) ↦ (p.1 i, p.2 i))
    exact (K i).measurable.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  bdd' := by
    choose C hC using fun i ↦ (K i).exists_bound
    refine ⟨∏ i, max (C i) 0, fun x y ↦ ?_⟩
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
      (hC i (x i) (y i)).trans (le_max_left _ _)

/-- Definitional formula for `SymmKernel.piTensor`. -/
theorem piTensor_def {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (K : ι → SymmKernel Ω μ) :
    ⇑(piTensor K) = fun x y ↦ ∏ i, K i (x i) (y i) := by rfl

@[simp, grind =]
theorem piTensor_apply {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (K : ι → SymmKernel Ω μ) (x y : ι → Ω) :
    piTensor K x y = ∏ i, K i (x i) (y i) := by rfl

theorem abs_piTensor_le {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : ι → SymmKernel Ω μ} {C : ℝ} (hK : ∀ i x y, |K i x y| ≤ C) (x y : ι → Ω) :
    |piTensor K x y| ≤ C ^ Fintype.card ι := by
  rw [piTensor_apply, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hK i (x i) (y i)).trans_eq ?_
  simp

end TensorProducts

section ScaleDownAndRegularity

private def scaleProj (δ : ℝ) (x : I) : I :=
  Set.projIcc 0 1 zero_le_one ((x : ℝ) / δ)

private lemma measurable_scaleProj (δ : ℝ) : Measurable (scaleProj δ) :=
  continuous_projIcc.measurable.comp (continuous_subtypeVal.measurable.div_const δ)

private lemma coe_scaleProj_of_le {δ : ℝ} (hδ : 0 < δ) {x : I} (hx : (x : ℝ) ≤ δ) :
    (scaleProj δ x : ℝ) = (x : ℝ) / δ := by
  change (Set.projIcc 0 1 zero_le_one ((x : ℝ) / δ) : ℝ) = (x : ℝ) / δ
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
    ⟨div_nonneg x.property.1 hδ.le, (div_le_one hδ).mpr hx⟩)

/-- Scaling a symmetric kernel `K` on `([0, 1], volume)` down onto `[0, δ]^2`:
`(K.scaleDown δ) x y = K (x / δ) (y / δ)` for `0 < δ` and `x, y ≤ δ`, and `0` otherwise. -/
def scaleDown (K : SymmKernel I (volume : Measure I)) (δ : I) :
    SymmKernel I (volume : Measure I) where
  toFun x y :=
    if h : 0 < (δ : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) ∧ (y : ℝ) ≤ (δ : ℝ) then
      K ⟨(x : ℝ) / δ, div_nonneg x.property.1 h.1.le, (div_le_one h.1).mpr h.2.1⟩
        ⟨(y : ℝ) / δ, div_nonneg y.property.1 h.1.le, (div_le_one h.1).mpr h.2.2⟩
    else 0
  symm' x y := by
    by_cases h : 0 < (δ : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) ∧ (y : ℝ) ≤ (δ : ℝ)
    · have h' : 0 < (δ : ℝ) ∧ (y : ℝ) ≤ (δ : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) := ⟨h.1, h.2.2, h.2.1⟩
      rw [dite_eq_left h, dite_eq_left h', K.symm]
    · have h' : ¬ (0 < (δ : ℝ) ∧ (y : ℝ) ≤ (δ : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ)) :=
        fun ⟨a, b, c⟩ ↦ h ⟨a, c, b⟩
      rw [dite_eq_right h, dite_eq_right h']
  meas' := by
    by_cases hδ : 0 < (δ : ℝ)
    · let S : Set (I × I) := {p : I × I | (p.1 : ℝ) ≤ (δ : ℝ) ∧ (p.2 : ℝ) ≤ (δ : ℝ)}
      have hS : MeasurableSet S :=
        show MeasurableSet ({p : I × I | (p.1 : ℝ) ≤ (δ : ℝ)} ∩
            {p : I × I | (p.2 : ℝ) ≤ (δ : ℝ)}) from
          (measurableSet_le (continuous_subtypeVal.measurable.comp measurable_fst)
            measurable_const).inter
            (measurableSet_le (continuous_subtypeVal.measurable.comp measurable_snd)
              measurable_const)
      have heq : Function.uncurry
          (fun x y : I ↦
            if h : 0 < (δ : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) ∧ (y : ℝ) ≤ (δ : ℝ) then
              K ⟨(x : ℝ) / δ, div_nonneg x.property.1 h.1.le, (div_le_one h.1).mpr h.2.1⟩
                ⟨(y : ℝ) / δ, div_nonneg y.property.1 h.1.le, (div_le_one h.1).mpr h.2.2⟩
            else 0) =
          S.indicator (fun p : I × I ↦ K (scaleProj δ p.1) (scaleProj δ p.2)) := by
        ext ⟨x, y⟩
        by_cases hx : (x : ℝ) ≤ (δ : ℝ) ∧ (y : ℝ) ≤ (δ : ℝ)
        · have hmem : (x, y) ∈ S := hx
          rw [Function.uncurry_apply_pair, dite_eq_left ⟨hδ, hx⟩, Set.indicator_of_mem hmem]
          have hx1 : (⟨(x : ℝ) / δ, div_nonneg x.property.1 hδ.le, (div_le_one hδ).mpr hx.1⟩ : I) =
              scaleProj δ x :=
            Subtype.ext (coe_scaleProj_of_le hδ hx.1).symm
          have hy1 : (⟨(y : ℝ) / δ, div_nonneg y.property.1 hδ.le, (div_le_one hδ).mpr hx.2⟩ : I) =
              scaleProj δ y :=
            Subtype.ext (coe_scaleProj_of_le hδ hx.2).symm
          rw [hx1, hy1]
        · have hmem : (x, y) ∉ S := hx
          rw [Function.uncurry_apply_pair, dite_eq_right (fun h ↦ hx h.2),
            Set.indicator_of_notMem hmem]
      rw [heq]
      exact (K.measurable.comp ((measurable_scaleProj δ |>.comp measurable_fst).prodMk
        (measurable_scaleProj δ |>.comp measurable_snd))).indicator hS
    · have heq : Function.uncurry
          (fun x y : I ↦
            if h : 0 < (δ : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) ∧ (y : ℝ) ≤ (δ : ℝ) then
              K ⟨(x : ℝ) / δ, div_nonneg x.property.1 h.1.le, (div_le_one h.1).mpr h.2.1⟩
                ⟨(y : ℝ) / δ, div_nonneg y.property.1 h.1.le, (div_le_one h.1).mpr h.2.2⟩
            else 0) = fun _ ↦ (0 : ℝ) := by
        ext ⟨x, y⟩
        rw [Function.uncurry_apply_pair, dite_eq_right (fun h ↦ hδ h.1)]
      rw [heq]
      exact measurable_const
  bdd' := by
    obtain ⟨C, hC⟩ := K.exists_bound
    refine ⟨max C 0, fun x y ↦ ?_⟩
    split_ifs
    · exact (hC _ _).trans (le_max_left _ _)
    · rw [abs_zero]
      exact le_max_right C 0

/-- Definitional formula for `SymmKernel.scaleDown`. -/
theorem scaleDown_def (K : SymmKernel I (volume : Measure I)) (δ : I) :
    ⇑(K.scaleDown δ) = fun x y : I ↦
      if h : 0 < (δ : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) ∧ (y : ℝ) ≤ (δ : ℝ) then
        K ⟨(x : ℝ) / δ, div_nonneg x.property.1 h.1.le, (div_le_one h.1).mpr h.2.1⟩
          ⟨(y : ℝ) / δ, div_nonneg y.property.1 h.1.le, (div_le_one h.1).mpr h.2.2⟩
      else 0 := by rfl

@[simp, grind =]
theorem scaleDown_apply (K : SymmKernel I (volume : Measure I)) (δ x y : I) :
    K.scaleDown δ x y =
      if h : 0 < (δ : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) ∧ (y : ℝ) ≤ (δ : ℝ) then
        K ⟨(x : ℝ) / δ, div_nonneg x.property.1 h.1.le, (div_le_one h.1).mpr h.2.1⟩
          ⟨(y : ℝ) / δ, div_nonneg y.property.1 h.1.le, (div_le_one h.1).mpr h.2.2⟩
      else 0 := by rfl

theorem abs_scaleDown_le {K : SymmKernel I (volume : Measure I)} {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ x y, |K x y| ≤ C) (δ x y : I) : |K.scaleDown δ x y| ≤ C := by
  rw [scaleDown_apply]
  split_ifs
  · exact hK _ _
  · simpa using hC

@[simp]
theorem scaleDown_zero (K : SymmKernel I (volume : Measure I)) : K.scaleDown 0 = 0 := by
  ext x y
  simp [scaleDown_apply]

@[simp]
theorem scaleDown_one (K : SymmKernel I (volume : Measure I)) : K.scaleDown 1 = K := by
  ext x y
  have h1 : 0 < ((1 : I) : ℝ) ∧ (x : ℝ) ≤ ((1 : I) : ℝ) ∧ (y : ℝ) ≤ ((1 : I) : ℝ) :=
    ⟨by norm_num, x.property.2, y.property.2⟩
  have hx : (⟨(x : ℝ) / ((1 : I) : ℝ), div_nonneg x.property.1 h1.1.le,
      (div_le_one h1.1).mpr h1.2.1⟩ : I) = x :=
    Subtype.ext (by change (x : ℝ) / (1 : ℝ) = x; exact div_one _)
  have hy : (⟨(y : ℝ) / ((1 : I) : ℝ), div_nonneg y.property.1 h1.1.le,
      (div_le_one h1.1).mpr h1.2.2⟩ : I) = y :=
    Subtype.ext (by change (y : ℝ) / (1 : ℝ) = y; exact div_one _)
  rw [scaleDown_apply, dite_eq_left h1, hx, hy]

@[simp]
theorem scaleDown_neg (K : SymmKernel I (volume : Measure I)) (δ : I) :
    (-K).scaleDown δ = -(K.scaleDown δ) := by
  ext x y
  simp only [scaleDown_apply, SymmKernel.coe_neg, Pi.neg_apply]
  split_ifs <;> simp

@[simp]
theorem scaleDown_smul (c : ℝ) (K : SymmKernel I (volume : Measure I)) (δ : I) :
    (c • K).scaleDown δ = c • K.scaleDown δ := by
  ext x y
  simp only [scaleDown_apply, SymmKernel.coe_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma integral_unitInterval_scaled (f : I → ℝ) (hf_meas : Measurable f)
    (hf_bdd : ∃ C, ∀ y, |f y| ≤ C) {δ : I} (hδ : 0 < (δ : ℝ)) :
    (∫ x : I, (if hx : (x : ℝ) ≤ (δ : ℝ) then
      f ⟨(x : ℝ) / δ, div_nonneg x.property.1 hδ.le, (div_le_one hδ).mpr hx⟩ else 0) ∂volume) =
      (δ : ℝ) * ∫ y : I, f y ∂volume := by
  obtain ⟨C, hC⟩ := hf_bdd
  let C' : ℝ := max C 0
  have hC' : ∀ y, |f y| ≤ C' := fun y ↦ (hC y).trans (le_max_left _ _)
  let g : ℝ → ℝ :=
    (Set.Icc (0 : ℝ) 1).indicator fun t ↦ f (Set.projIcc 0 1 zero_le_one t)
  have hg_meas : Measurable g :=
    (hf_meas.comp continuous_projIcc.measurable).indicator measurableSet_Icc
  have hg_bdd : ∀ t, |g t| ≤ C' := fun t ↦ by
    dsimp only [g]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      exact hC' _
    · rw [Set.indicator_of_notMem ht, abs_zero]
      exact le_max_right C 0
  have hcoe : (fun x : I ↦ if hx : (x : ℝ) ≤ (δ : ℝ) then
      f ⟨(x : ℝ) / δ, div_nonneg x.property.1 hδ.le, (div_le_one hδ).mpr hx⟩ else 0) =
      fun x : I ↦ if (x : ℝ) ≤ (δ : ℝ) then g ((x : ℝ) / δ) else 0 := by
    ext x
    by_cases hx : (x : ℝ) ≤ (δ : ℝ)
    · have hmem : (x : ℝ) / δ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg x.property.1 hδ.le, (div_le_one hδ).mpr hx⟩
      rw [dite_eq_left hx, ite_eq_left hx]
      dsimp only [g]
      rw [Set.indicator_of_mem hmem]
      congr 1
      exact Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)).symm
    · rw [dite_eq_right hx, ite_eq_right hx]
  have h1 : (∫ x : I, (if hx : (x : ℝ) ≤ (δ : ℝ) then
      f ⟨(x : ℝ) / δ, div_nonneg x.property.1 hδ.le, (div_le_one hδ).mpr hx⟩ else 0) ∂volume) =
      ∫ t in (0 : ℝ)..1, if t ≤ (δ : ℝ) then g (t / δ) else 0 := by
    rw [hcoe, ← TauCeti.intervalIntegral_eq_integral_unitInterval
      (fun t : ℝ ↦ if t ≤ (δ : ℝ) then g (t / δ) else 0)]
  have hint : ∀ (a b : ℝ),
      IntervalIntegrable (fun t : ℝ ↦ if t ≤ (δ : ℝ) then g (t / δ) else 0) volume a b := by
    intro a b
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := C'))
      (((hg_meas.comp (measurable_id.div_const _)).ite
        (measurableSet_le measurable_id measurable_const) measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs]
    split_ifs
    · exact hg_bdd _
    · rw [abs_zero]
      exact le_max_right C 0
  have h2 : (∫ t in (0 : ℝ)..δ, if t ≤ (δ : ℝ) then g (t / δ) else 0) =
      ∫ t in (0 : ℝ)..δ, g (t / δ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t htmem ↦ ?_)
    rw [Set.uIoc_of_le δ.property.1] at htmem
    simp [htmem.2]
  have h3 : (∫ t in (δ : ℝ)..1, if t ≤ (δ : ℝ) then g (t / δ) else 0) = 0 := by
    have hz : ∫ t in (δ : ℝ)..1, (0 : ℝ) = 0 := intervalIntegral.integral_zero
    rw [← hz]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t htmem ↦ ?_)
    rw [Set.uIoc_of_le δ.property.2] at htmem
    simp [htmem.1.not_ge]
  have h4 : (∫ t in (0 : ℝ)..δ, g (t / δ)) = (δ : ℝ) * ∫ y : I, f y ∂volume := by
    have hcomp := intervalIntegral.integral_comp_div g (a := (0 : ℝ)) (b := (δ : ℝ)) hδ.ne'
    simp only [zero_div, div_self hδ.ne', smul_eq_mul] at hcomp
    rw [hcomp, TauCeti.intervalIntegral_eq_integral_unitInterval]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [g]
    rw [Set.indicator_of_mem y.property]
    congr 1
    exact Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one y.property))
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 δ) (hint δ 1),
    h2, h3, add_zero, h4]

private lemma degree_scaleDown_eq (K : SymmKernel I (volume : Measure I)) (δ x : I) :
    (K.scaleDown δ).degree x =
      if h : 0 < (δ : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) then
        (δ : ℝ) * K.degree ⟨(x : ℝ) / δ, div_nonneg x.property.1 h.1.le, (div_le_one h.1).mpr h.2⟩
      else 0 := by
  by_cases h : 0 < (δ : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ)
  · rw [dite_eq_left h, degree_def, degree_def]
    let x' : I := ⟨(x : ℝ) / δ, div_nonneg x.property.1 h.1.le, (div_le_one h.1).mpr h.2⟩
    have hcongr : ∀ y : I, K.scaleDown δ x y =
        if hy : (y : ℝ) ≤ (δ : ℝ) then
          K x' ⟨(y : ℝ) / δ, div_nonneg y.property.1 h.1.le, (div_le_one h.1).mpr hy⟩
        else 0 := fun y ↦ by
      by_cases hy : (y : ℝ) ≤ (δ : ℝ)
      · rw [scaleDown_apply, dite_eq_left ⟨h.1, h.2, hy⟩, dite_eq_left hy]
      · rw [scaleDown_apply, dite_eq_right (fun h' ↦ hy h'.2.2), dite_eq_right hy]
    simp_rw [hcongr]
    obtain ⟨C, hC⟩ := K.exists_bound
    exact integral_unitInterval_scaled (fun y ↦ K x' y)
      (K.measurable.comp measurable_prodMk_left) ⟨C, fun y ↦ hC x' y⟩ h.1
  · rw [dite_eq_right h, degree_def]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    change K.scaleDown δ x y = 0
    rw [scaleDown_apply, dite_eq_right (fun h' ↦ h ⟨h'.1, h'.2.1⟩)]

/-- A symmetric kernel `K` on `(Ω, μ)` is **`d`-regular** if `K.degree x = d` for `μ`-almost every
`x : Ω`. -/
def IsRegularOf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (K : SymmKernel Ω μ) (d : ℝ) :
    Prop :=
  ∀ᵐ x ∂μ, K.degree x = d

/-- Definitional unfolding of `SymmKernel.IsRegularOf`. -/
theorem isRegularOf_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (K : SymmKernel Ω μ)
    (d : ℝ) : K.IsRegularOf d = ∀ᵐ x ∂μ, K.degree x = d := by rfl

@[simp, grind =]
theorem isRegularOf_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (K : SymmKernel Ω μ)
    (d : ℝ) : K.IsRegularOf d ↔ ∀ᵐ x ∂μ, K.degree x = d := Iff.rfl

theorem isRegularOf_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : ℝ) : (const μ c).IsRegularOf c :=
  ae_of_all _ fun x ↦ degree_const c x

theorem isRegularOf_toSymmKernel_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Graphon Ω μ) (d : ℝ) :
    W.toSymmKernel.IsRegularOf d ↔ W.IsRegularOf d := by
  simp [isRegularOf_iff, Graphon.isRegularOf_iff]

theorem IsRegularOf.meanDegree_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : SymmKernel Ω μ} {d : ℝ} (h : K.IsRegularOf d) :
    K.meanDegree = d := by
  rw [meanDegree_def, integral_congr_ae h]
  simp

theorem IsRegularOf.smul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : SymmKernel Ω μ} {d : ℝ} (c : ℝ) (h : K.IsRegularOf d) :
    (c • K).IsRegularOf (c * d) := by
  rw [isRegularOf_iff] at h ⊢
  filter_upwards [h] with x hx
  rw [degree_smul, hx]

theorem IsRegularOf.neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : SymmKernel Ω μ} {d : ℝ} (h : K.IsRegularOf d) :
    (-K).IsRegularOf (-d) := by
  rw [isRegularOf_iff] at h ⊢
  filter_upwards [h] with x hx
  rw [degree_neg, hx]

theorem IsRegularOf.add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K L : SymmKernel Ω μ} {d e : ℝ}
    (hK : K.IsRegularOf d) (hL : L.IsRegularOf e) :
    (K + L).IsRegularOf (d + e) := by
  rw [isRegularOf_iff] at hK hL ⊢
  filter_upwards [hK, hL] with x hx hy
  rw [degree_add, hx, hy]

theorem IsRegularOf.sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K L : SymmKernel Ω μ} {d e : ℝ}
    (hK : K.IsRegularOf d) (hL : L.IsRegularOf e) :
    (K - L).IsRegularOf (d - e) := by
  rw [isRegularOf_iff] at hK hL ⊢
  filter_upwards [hK, hL] with x hx hy
  rw [degree_sub, hx, hy]

theorem IsRegularOf.comap {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'}
    {K : SymmKernel Ω μ} {d : ℝ} (h : K.IsRegularOf d) {f : Ω' → Ω}
    (hf : MeasurePreserving f ν μ) :
    (K.comap f hf.measurable ν).IsRegularOf d := by
  rw [isRegularOf_iff] at h ⊢
  filter_upwards [hf.quasiMeasurePreserving.ae h] with x hx
  rw [degree_comap K hf x, hx]

/-- Scaling down a `0`-regular kernel preserves `0`-regularity. -/
theorem IsRegularOf.scaleDown {K : SymmKernel I (volume : Measure I)}
    (h : K.IsRegularOf 0) (δ : I) : (K.scaleDown δ).IsRegularOf 0 := by
  rw [isRegularOf_iff]
  by_cases hδ : 0 < (δ : ℝ)
  · obtain ⟨C, hC⟩ := K.exists_bound
    have hdeg_bdd : ∀ y : I, |(δ : ℝ) * (|K.degree y|)| ≤ max C 0 := fun y ↦ by
      rw [abs_of_nonneg (mul_nonneg hδ.le (abs_nonneg _))]
      have hd1 : |K.degree y| ≤ max C 0 :=
        K.abs_degree_le (fun u v ↦ (hC u v).trans (le_max_left C 0)) y
      exact (mul_le_of_le_one_left (abs_nonneg _) δ.property.2).trans hd1
    have hint : (∫ x : I, |(K.scaleDown δ).degree x| ∂volume) =
        (δ : ℝ) * ∫ y : I, (δ : ℝ) * |K.degree y| ∂volume := by
      have hcongr : ∀ x : I, |(K.scaleDown δ).degree x| =
          if hx : (x : ℝ) ≤ (δ : ℝ) then
            (δ : ℝ) * |K.degree ⟨(x : ℝ) / δ, div_nonneg x.property.1 hδ.le,
              (div_le_one hδ).mpr hx⟩|
          else 0 := fun x ↦ by
        rw [degree_scaleDown_eq]
        by_cases hx : (x : ℝ) ≤ (δ : ℝ)
        · rw [dite_eq_left ⟨hδ, hx⟩, dite_eq_left hx, abs_mul, abs_of_nonneg hδ.le]
        · rw [dite_eq_right (fun h' ↦ hx h'.2), dite_eq_right hx, abs_zero]
      simp_rw [hcongr]
      exact integral_unitInterval_scaled (fun y ↦ (δ : ℝ) * |K.degree y|)
        (measurable_const.mul (continuous_abs.measurable.comp K.measurable_degree))
        ⟨max C 0, hdeg_bdd⟩ hδ
    have hz : (∫ x : I, |(K.scaleDown δ).degree x| ∂volume) = 0 := by
      rw [hint, integral_const_mul]
      have hzero : (fun y : I ↦ |K.degree y|) =ᵐ[volume] 0 := by
        filter_upwards [h] with y hy
        simp [hy]
      rw [integral_congr_ae hzero]
      simp
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ abs_nonneg _)
      (K.scaleDown δ).integrable_degree.abs).mp hz
    filter_upwards [hae] with x hx
    exact abs_eq_zero.mp hx
  · filter_upwards with x
    have hzero : δ = 0 := Subtype.ext (le_antisymm (not_lt.mp hδ) δ.property.1)
    subst hzero
    rw [scaleDown_zero]
    exact degree_const 0 x

end ScaleDownAndRegularity

end TauCeti.DenseGraphLimits.SymmKernel

/-! ### 2. Structural homomorphism-density identities for symmetric kernels -/

namespace DenseGraphLimits

open TauCeti.DenseGraphLimits
open TauCeti.DenseGraphLimits.SymmKernel

section BasicBounds

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : Type*} [Fintype V]

/-- If `|K x y| ≤ C` everywhere, then `|kernelHomDensity F K| ≤ C ^ e(F)`. -/
theorem abs_kernelHomDensity_le (F : SimpleGraph V) [DecidableRel F.Adj] {K : SymmKernel Ω μ}
    {C : ℝ} (hK : ∀ x y, |K x y| ≤ C) :
    |kernelHomDensity F K| ≤ C ^ F.edgeFinset.card := by
  rw [kernelHomDensity_def]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono
    (SymmKernel.integrable_prod_edgeFactor F.edgeFinset fun _ ↦ K).abs
    (integrable_const (C ^ F.edgeFinset.card)) fun x ↦ ?_).trans_eq (by simp)
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    (fun e _ ↦ SymmKernel.abs_edgeFactor_le hK x e)).trans_eq ?_
  simp

/-- If `|K x y| ≤ 1` everywhere, then `|kernelHomDensity F K| ≤ 1`. -/
theorem abs_kernelHomDensity_le_one (F : SimpleGraph V) {K : SymmKernel Ω μ}
    (hK : ∀ x y, |K x y| ≤ 1) :
    |kernelHomDensity F K| ≤ 1 := by
  classical
  simpa using abs_kernelHomDensity_le F hK

end BasicBounds

section PullbackAndTensor

variable {Ω Ω' Ω₁ Ω₂ : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ : Measure Ω} {ν : Measure Ω'} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
  [IsProbabilityMeasure μ]
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
  {V : Type*} [Fintype V]

/-- Measure-preserving pullback invariance of `kernelHomDensity`. -/
@[simp]
theorem kernelHomDensity_comap (F : SimpleGraph V) (K : SymmKernel Ω μ) {f : Ω' → Ω}
    (hf : MeasurePreserving f ν μ) :
    kernelHomDensity F (K.comap f hf.measurable ν) = kernelHomDensity F K := by
  classical
  have hpi : MeasurePreserving (fun (x : V → Ω') (i : V) ↦ f (x i))
      (Measure.pi fun _ : V ↦ ν) (Measure.pi fun _ : V ↦ μ) :=
    measurePreserving_pi _ _ fun _ ↦ hf
  rw [kernelHomDensity_def, kernelHomDensity_def, ← hpi.map_eq,
    integral_map hpi.measurable.aemeasurable
      (SymmKernel.measurable_prod_edgeFactor F.edgeFinset fun _ ↦ K).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x ↦ Finset.prod_congr rfl fun e _ ↦ ?_)
  induction e using Sym2.ind with | _ a b => simp

/-- **Multiplicativity of kernel homomorphism densities under binary tensor products.** -/
@[simp]
theorem kernelHomDensity_tensor (F : SimpleGraph V) (K : SymmKernel Ω₁ μ₁)
    (L : SymmKernel Ω₂ μ₂) :
    kernelHomDensity F (K.tensor L) = kernelHomDensity F K * kernelHomDensity F L := by
  classical
  let e := MeasurableEquiv.arrowProdEquivProdArrow Ω₁ Ω₂ V
  have hmp : MeasurePreserving e.symm
      ((Measure.pi fun _ : V ↦ μ₁).prod (Measure.pi fun _ : V ↦ μ₂))
      (Measure.pi fun _ : V ↦ μ₁.prod μ₂) :=
    (measurePreserving_arrowProdEquivProdArrow Ω₁ Ω₂ V (fun _ ↦ μ₁) (fun _ ↦ μ₂)).symm
  rw [kernelHomDensity_def, ← hmp.integral_comp e.symm.measurableEmbedding]
  have hsplit : ∀ p : (V → Ω₁) × (V → Ω₂),
      (∏ c ∈ F.edgeFinset, (K.tensor L).edgeFactor (e.symm p) c) =
        (∏ c ∈ F.edgeFinset, K.edgeFactor p.1 c) *
          ∏ c ∈ F.edgeFinset, L.edgeFactor p.2 c := by
    intro p
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    induction c using Sym2.ind with
    | _ a b =>
      simp [SymmKernel.edgeFactor_mk, SymmKernel.tensor_apply]
      rfl
  have hcongr : (∫ p : (V → Ω₁) × (V → Ω₂),
        (fun x ↦ ∏ c ∈ F.edgeFinset, (K.tensor L).edgeFactor x c) (e.symm p)
          ∂(Measure.pi fun _ : V ↦ μ₁).prod (Measure.pi fun _ : V ↦ μ₂)) =
      ∫ p : (V → Ω₁) × (V → Ω₂),
        (∏ c ∈ F.edgeFinset, K.edgeFactor p.1 c) *
          ∏ c ∈ F.edgeFinset, L.edgeFactor p.2 c
          ∂(Measure.pi fun _ : V ↦ μ₁).prod (Measure.pi fun _ : V ↦ μ₂) :=
    integral_congr_ae (ae_of_all _ hsplit)
  rw [hcongr,
    integral_prod_mul (fun y : V → Ω₁ ↦ ∏ c ∈ F.edgeFinset, K.edgeFactor y c)
      (fun y : V → Ω₂ ↦ ∏ c ∈ F.edgeFinset, L.edgeFactor y c),
    kernelHomDensity_def, kernelHomDensity_def]

private lemma kernelHomDensity_const_one (F : SimpleGraph V) :
    kernelHomDensity F (SymmKernel.const μ 1) = 1 := by
  classical
  rw [kernelHomDensity_def]
  have h1 : ∀ x : V → Ω, ∏ e ∈ F.edgeFinset, (SymmKernel.const μ 1).edgeFactor x e = 1 :=
    fun x ↦ Finset.prod_eq_one fun e _ ↦ by
      induction e using Sym2.ind with | _ a b => simp
  simp [h1]

private lemma kernelHomDensity_piTensor_fin (F : SimpleGraph V) :
    ∀ {n : ℕ} (K : Fin n → SymmKernel Ω μ),
      kernelHomDensity F (SymmKernel.piTensor K) = ∏ i, kernelHomDensity F (K i)
  | 0, K => by
    have hconst : SymmKernel.piTensor K =
        SymmKernel.const (Measure.pi fun _ : Fin 0 ↦ μ) 1 := by
      ext x y
      simp
    rw [hconst, kernelHomDensity_const_one, Finset.univ_eq_empty, Finset.prod_empty]
  | n + 1, K => by
    let φ : (Fin (n + 1) → Ω) ≃ᵐ Ω × (Fin n → Ω) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) 0
    have hmp : MeasurePreserving φ (Measure.pi fun _ : Fin (n + 1) ↦ μ)
        (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
    have hcomap : SymmKernel.piTensor K =
        ((K 0).tensor (SymmKernel.piTensor fun i : Fin n ↦ K i.succ)).comap
          φ φ.measurable (Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
      ext x y
      rw [SymmKernel.comap_apply, SymmKernel.tensor_apply, SymmKernel.piTensor_apply,
        SymmKernel.piTensor_apply, Fin.prod_univ_succ]
      rfl
    rw [hcomap, kernelHomDensity_comap F _ hmp, kernelHomDensity_tensor,
      kernelHomDensity_piTensor_fin F (fun i : Fin n ↦ K i.succ), Fin.prod_univ_succ]

/-- **Multiplicativity of kernel homomorphism densities under finite-indexed tensor products.** -/
@[simp]
theorem kernelHomDensity_piTensor {ι : Type*} [Fintype ι] (F : SimpleGraph V)
    (K : ι → SymmKernel Ω μ) :
    kernelHomDensity F (SymmKernel.piTensor K) = ∏ i, kernelHomDensity F (K i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ : (Fin (Fintype.card ι) → Ω) ≃ᵐ (ι → Ω) := MeasurableEquiv.piCongrLeft (fun _ ↦ Ω) e
  have hmp : MeasurePreserving φ (Measure.pi fun _ : Fin (Fintype.card ι) ↦ μ)
      (Measure.pi fun _ : ι ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ ↦ μ) e
  have hcomap : (SymmKernel.piTensor K).comap φ φ.measurable
      (Measure.pi fun _ : Fin (Fintype.card ι) ↦ μ) =
      SymmKernel.piTensor (fun j : Fin (Fintype.card ι) ↦ K (e j)) := by
    ext x y
    rw [SymmKernel.comap_apply, SymmKernel.piTensor_apply, SymmKernel.piTensor_apply]
    refine (Fintype.prod_equiv e (fun j ↦ K (e j) (x j) (y j))
      (fun i ↦ K i (φ x i) (φ y i)) fun j ↦ ?_).symm
    change K (e j) (x j) (y j) = K (e j) (φ x (e j)) (φ y (e j))
    dsimp only [φ]
    rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rw [← kernelHomDensity_comap F (SymmKernel.piTensor K) hmp, hcomap, kernelHomDensity_piTensor_fin]
  exact Fintype.prod_equiv e (fun j ↦ kernelHomDensity F (K (e j)))
    (fun i ↦ kernelHomDensity F (K i)) fun _ ↦ rfl

end PullbackAndTensor

section SupportAndExpansion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : Type*} [Fintype V]

/-- Deleting an isolated vertex leaves `kernelHomDensity` unchanged. -/
theorem kernelHomDensity_induce_compl_singleton (F : SimpleGraph V) (K : SymmKernel Ω μ)
    {w : V} [Fintype ({w}ᶜ : Set V)] (hw : ∀ u, ¬ F.Adj w u) :
    kernelHomDensity (F.induce ({w}ᶜ : Set V)) K = kernelHomDensity F K := by
  let f : ({w}ᶜ : Set V) ↪ V := Function.Embedding.subtype _
  have hmap : (F.induce ({w}ᶜ : Set V)).map f = F := by
    ext a b
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a', b', hab, rfl, rfl⟩
      exact hab
    · intro hab
      have haw : a ≠ w := fun h ↦ hw b (h ▸ hab)
      have hbw : b ≠ w := fun h ↦ hw a (h ▸ hab.symm)
      exact ⟨⟨a, haw⟩, ⟨b, hbw⟩, hab, rfl, rfl⟩
  calc kernelHomDensity (F.induce ({w}ᶜ : Set V)) K
      = kernelHomDensity ((F.induce ({w}ᶜ : Set V)).map f) K :=
        (kernelHomDensity_map_embedding K (F.induce ({w}ᶜ : Set V)) f).symm
    _ = kernelHomDensity F K := by rw [hmap]

/-- Restricting a finite simple graph to its non-isolated support preserves `kernelHomDensity`. -/
theorem kernelHomDensity_induce_support (F : SimpleGraph V) [Fintype F.support]
    (K : SymmKernel Ω μ) :
    kernelHomDensity (F.induce F.support) K = kernelHomDensity F K := by
  let f : F.support ↪ V := Function.Embedding.subtype _
  have hmap : (F.induce F.support).map f = F := by
    ext a b
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a', b', hab, rfl, rfl⟩
      exact hab
    · intro hab
      exact ⟨⟨a, b, hab⟩, ⟨b, a, hab.symm⟩, hab, rfl, rfl⟩
  calc kernelHomDensity (F.induce F.support) K
      = kernelHomDensity ((F.induce F.support).map f) K :=
        (kernelHomDensity_map_embedding K (F.induce F.support) f).symm
    _ = kernelHomDensity F K := by rw [hmap]

/-- Restricting a finite simple graph to its non-isolated support preserves `homDensity`. -/
theorem homDensity_induce_support (F : SimpleGraph V) [DecidableRel F.Adj] [Fintype F.support]
    (W : Graphon Ω μ) :
    homDensity (F.induce F.support) W = homDensity F W := by
  rw [← kernelHomDensity_toSymmKernel, ← kernelHomDensity_toSymmKernel,
    kernelHomDensity_induce_support]

/-- If `E ⊆ H.edgeFinset`, the edge finset of `SimpleGraph.fromEdgeSet (E : Set (Sym2 V))`
equals `E`. -/
theorem edgeFinset_fromEdgeSet_of_subset {H : SimpleGraph V} [DecidableRel H.Adj]
    {E : Finset (Sym2 V)} (hE : E ⊆ H.edgeFinset)
    [DecidableRel (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Adj] :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeFinset = E := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
  exact ⟨fun h ↦ h.1, fun he ↦
    ⟨he, SimpleGraph.not_isDiag_of_mem_edgeSet H (SimpleGraph.mem_edgeFinset.mp (hE he))⟩⟩

/-- **Algebraic subgraph expansion of a constant-shifted kernel:**
`t(H, const μ p + U) = ∑ E ∈ H.edgeFinset.powerset, p ^ (e(H) - |E|) * t(H[E], U)`. -/
theorem kernelHomDensity_const_add (H : SimpleGraph V) [DecidableRel H.Adj]
    (p : ℝ) (U : SymmKernel Ω μ) :
    kernelHomDensity H (SymmKernel.const μ p + U) =
      ∑ E ∈ H.edgeFinset.powerset,
        p ^ (H.edgeFinset.card - E.card) *
          kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) U := by
  classical
  have hpoint : ∀ x : V → Ω,
      (∏ e ∈ H.edgeFinset, (SymmKernel.const μ p + U).edgeFactor x e) =
        ∑ E ∈ H.edgeFinset.powerset,
          p ^ (H.edgeFinset.card - E.card) * ∏ e ∈ E, U.edgeFactor x e := by
    intro x
    have hprod :
        (∏ e ∈ H.edgeFinset, (SymmKernel.const μ p + U).edgeFactor x e) =
          ∏ e ∈ H.edgeFinset, (U.edgeFactor x e + p) :=
      Finset.prod_congr rfl fun e _ ↦ by
        induction e using Sym2.ind with
        | _ a b => simp [add_comm]
    rw [hprod, Finset.prod_add]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    have hsub : E ⊆ H.edgeFinset := Finset.mem_powerset.mp hE
    rw [Finset.prod_const, Finset.card_sdiff_of_subset hsub, mul_comm]
  rw [kernelHomDensity_def]
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun E _ ↦
    (SymmKernel.integrable_prod_edgeFactor E fun _ ↦ U).const_mul _]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [integral_const_mul, kernelHomDensity_def,
    edgeFinset_fromEdgeSet_of_subset (Finset.mem_powerset.mp hE)]

/-- On a single non-diagonal edge `{e}`, `kernelHomDensity (fromEdgeSet {e}) U = U.meanDegree`. -/
theorem kernelHomDensity_fromEdgeSet_singleton {e : Sym2 V} (he : ¬ e.IsDiag)
    (U : SymmKernel Ω μ) :
    kernelHomDensity (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 V))) U = U.meanDegree := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.IsDiag] using he
    let g : Fin 2 → V := fun i ↦ if i = 0 then a else b
    let f : Fin 2 ↪ V := ⟨g, fun i j h ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd h (by simp [g, hab])
      · exact absurd h (by simp [g, hab.symm])
      · rfl⟩
    have hmap : (⊤ : SimpleGraph (Fin 2)).map f =
        SimpleGraph.fromEdgeSet ({s(a, b)} : Set (Sym2 V)) := by
      ext u v
      rw [SimpleGraph.map_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, j, hij, rfl, rfl⟩
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact ⟨rfl, hab⟩
        · exact ⟨Sym2.eq_swap, hab.symm⟩
        · exact absurd rfl hij
      · rintro ⟨heq, -⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, 1, by decide, rfl, rfl⟩
        · exact ⟨1, 0, by decide, rfl, rfl⟩
    rw [← hmap, kernelHomDensity_map_embedding,
      ← U.meanDegree_eq_kernelHomDensity_top_fin_two]

end SupportAndExpansion

section ScaleDownHomDensity

private lemma integral_pi_unitInterval_scaled {n : ℕ} (g : (Fin n → I) → ℝ)
    (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ y, |g y| ≤ C) {δ : I} (hδ : 0 < (δ : ℝ)) :
    (∫ x : Fin n → I, (if hx : ∀ i, (x i : ℝ) ≤ (δ : ℝ) then
      g fun i ↦ ⟨(x i : ℝ) / δ, div_nonneg (x i).property.1 hδ.le, (div_le_one hδ).mpr (hx i)⟩
      else 0) ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure I))) =
      (δ : ℝ) ^ n * ∫ y : Fin n → I, g y ∂(Measure.pi fun _ : Fin n ↦ volume) := by
  induction n with
  | zero =>
    have hconst1 : (fun x : Fin 0 → I ↦
        if hx : ∀ i, (x i : ℝ) ≤ (δ : ℝ) then
          g fun i ↦ ⟨(x i : ℝ) / δ, div_nonneg (x i).property.1 hδ.le, (div_le_one hδ).mpr (hx i)⟩
        else 0) = fun _ ↦ g (fun i ↦ Fin.elim0 i) := by
      ext x
      have hx : ∀ i : Fin 0, (x i : ℝ) ≤ (δ : ℝ) := fun i ↦ Fin.elim0 i
      rw [dite_eq_left hx]
      exact congrArg g (funext fun i ↦ Fin.elim0 i)
    have hconst2 : g = fun _ ↦ g (fun i ↦ Fin.elim0 i) :=
      funext fun y ↦ congrArg g (funext fun i ↦ Fin.elim0 i)
    rw [hconst1, integral_const, pow_zero, one_mul]
    nth_rw 2 [hconst2]
    rw [integral_const]
  | succ n ih =>
    let π : Measure (Fin (n + 1) → I) := Measure.pi fun _ : Fin (n + 1) ↦ volume
    let π' : Measure (Fin n → I) := Measure.pi fun _ : Fin n ↦ volume
    let φ : (Fin (n + 1) → I) ≃ᵐ I × (Fin n → I) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ I) 0
    have hmp : MeasurePreserving φ.symm ((volume : Measure I).prod π') π :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure I)) 0).symm
    let scaleI : I → I := fun a ↦ Set.projIcc 0 1 zero_le_one ((a : ℝ) / δ)
    have hscaleI : Measurable scaleI :=
      continuous_projIcc.measurable.comp (continuous_subtypeVal.measurable.div_const _)
    have hscaleI_eq : ∀ {a : I} (ha : (a : ℝ) ≤ (δ : ℝ)),
        scaleI a = ⟨(a : ℝ) / δ, div_nonneg a.property.1 hδ.le, (div_le_one hδ).mpr ha⟩ := by
      intro a ha
      ext
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
        ⟨div_nonneg a.property.1 hδ.le, (div_le_one hδ).mpr ha⟩)
    obtain ⟨C, hC⟩ := hg_bdd
    have hint_fubini : Integrable (fun p : I × (Fin n → I) ↦
        if hp : (p.1 : ℝ) ≤ (δ : ℝ) ∧ ∀ i, (p.2 i : ℝ) ≤ (δ : ℝ) then
          g (Fin.cons
            ⟨(p.1 : ℝ) / δ, div_nonneg p.1.property.1 hδ.le, (div_le_one hδ).mpr hp.1⟩
            fun i ↦ ⟨(p.2 i : ℝ) / δ, div_nonneg (p.2 i).property.1 hδ.le,
              (div_le_one hδ).mpr (hp.2 i)⟩)
        else 0) ((volume : Measure I).prod π') := by
      let S : Set (I × (Fin n → I)) :=
        {p : I × (Fin n → I) | (p.1 : ℝ) ≤ (δ : ℝ)} ∩
          {p : I × (Fin n → I) | ∀ i, (p.2 i : ℝ) ≤ (δ : ℝ)}
      have hS : MeasurableSet S := by
        have hS1 : MeasurableSet {p : I × (Fin n → I) | (p.1 : ℝ) ≤ (δ : ℝ)} :=
          measurableSet_le (continuous_subtypeVal.measurable.comp measurable_fst) measurable_const
        have hS2 : MeasurableSet {p : I × (Fin n → I) | ∀ i, (p.2 i : ℝ) ≤ (δ : ℝ)} := by
          rw [show {p : I × (Fin n → I) | ∀ i, (p.2 i : ℝ) ≤ (δ : ℝ)} =
              ⋂ i : Fin n, {p : I × (Fin n → I) | (p.2 i : ℝ) ≤ (δ : ℝ)} by ext p; simp]
          exact MeasurableSet.iInter fun i ↦
            measurableSet_le (continuous_subtypeVal.measurable.comp
              ((measurable_pi_apply i).comp measurable_snd)) measurable_const
        exact hS1.inter hS2
      have hfin_meas : Measurable (fun p : I × (Fin n → I) ↦
          g (Fin.cons (scaleI p.1) (fun i ↦ scaleI (p.2 i)))) := by
        have harg : Measurable (fun p : I × (Fin n → I) ↦
            (Fin.cons (scaleI p.1) (fun i ↦ scaleI (p.2 i)) : Fin (n + 1) → I)) := by
          rw [measurable_pi_iff]
          intro i
          refine Fin.cases ?_ ?_ i
          · exact hscaleI.comp measurable_fst
          · intro j
            exact hscaleI.comp ((measurable_pi_apply j).comp measurable_snd)
        exact hg_meas.comp harg
      have hind : (fun p : I × (Fin n → I) ↦
          if hp : (p.1 : ℝ) ≤ (δ : ℝ) ∧ ∀ i, (p.2 i : ℝ) ≤ (δ : ℝ) then
            g (Fin.cons
              ⟨(p.1 : ℝ) / δ, div_nonneg p.1.property.1 hδ.le, (div_le_one hδ).mpr hp.1⟩
              fun i ↦ ⟨(p.2 i : ℝ) / δ, div_nonneg (p.2 i).property.1 hδ.le,
                (div_le_one hδ).mpr (hp.2 i)⟩)
          else 0) =
          S.indicator (fun p : I × (Fin n → I) ↦
            g (Fin.cons (scaleI p.1) (fun i ↦ scaleI (p.2 i)))) := by
        ext ⟨a, w⟩
        by_cases hp : (a : ℝ) ≤ (δ : ℝ) ∧ ∀ i, (w i : ℝ) ≤ (δ : ℝ)
        · have hmem : (a, w) ∈ S := hp
          rw [dite_eq_left hp, Set.indicator_of_mem hmem]
          have hcons1 :
              (⟨(a : ℝ) / δ, div_nonneg a.property.1 hδ.le, (div_le_one hδ).mpr hp.1⟩ : I) =
              scaleI a := (hscaleI_eq hp.1).symm
          have hcons2 : (fun i : Fin n ↦
              (⟨(w i : ℝ) / δ, div_nonneg (w i).property.1 hδ.le,
                (div_le_one hδ).mpr (hp.2 i)⟩ : I)) =
              fun i ↦ scaleI (w i) := funext fun i ↦ (hscaleI_eq (hp.2 i)).symm
          rw [hcons1, hcons2]
        · have hmem : (a, w) ∉ S := hp
          rw [dite_eq_right hp, Set.indicator_of_notMem hmem]
      rw [hind]
      refine (integrable_const (max C 0)).mono' (hfin_meas.indicator hS).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
        exact (hC _).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hp, abs_zero]
        exact le_max_right _ _
    have hprod_rhs : Integrable (fun p : I × (Fin n → I) ↦ g (Fin.cons p.1 p.2))
        ((volume : Measure I).prod π') :=
      (integrable_const (max C 0)).mono'
        (hg_meas.comp_finCons.aestronglyMeasurable)
        (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le ((hC _).trans (le_max_left _ _)))
    have hL : (∫ x : Fin (n + 1) → I, (if hx : ∀ i, (x i : ℝ) ≤ (δ : ℝ) then
        g fun i ↦ ⟨(x i : ℝ) / δ, div_nonneg (x i).property.1 hδ.le, (div_le_one hδ).mpr (hx i)⟩
        else 0) ∂π) =
        ∫ a : I, (if ha : (a : ℝ) ≤ (δ : ℝ) then
          (δ : ℝ) ^ n * ∫ w : Fin n → I, g (Fin.cons
            ⟨(a : ℝ) / δ, div_nonneg a.property.1 hδ.le, (div_le_one hδ).mpr ha⟩ w) ∂π'
          else 0) ∂volume := by
      rw [← hmp.integral_comp']
      have hcongr : (fun p : I × (Fin n → I) ↦
          if hx : ∀ i, ((φ.symm p i : I) : ℝ) ≤ (δ : ℝ) then
            g fun i ↦ ⟨((φ.symm p i : I) : ℝ) / δ, div_nonneg (φ.symm p i).property.1 hδ.le,
              (div_le_one hδ).mpr (hx i)⟩
          else 0) =
          fun p : I × (Fin n → I) ↦
            if hp : (p.1 : ℝ) ≤ (δ : ℝ) ∧ ∀ i, (p.2 i : ℝ) ≤ (δ : ℝ) then
              g (Fin.cons
                ⟨(p.1 : ℝ) / δ, div_nonneg p.1.property.1 hδ.le, (div_le_one hδ).mpr hp.1⟩
                fun i ↦ ⟨(p.2 i : ℝ) / δ, div_nonneg (p.2 i).property.1 hδ.le,
                  (div_le_one hδ).mpr (hp.2 i)⟩)
            else 0 := by
        ext ⟨a, w⟩
        have hcons : φ.symm (a, w) = Fin.cons a w :=
          MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons
            (α := fun _ : Fin (n + 1) ↦ I) a w
        rw [hcons]
        have hiff : (∀ i : Fin (n + 1), ((Fin.cons a w : Fin (n + 1) → I) i : ℝ) ≤ (δ : ℝ)) ↔
            (a : ℝ) ≤ (δ : ℝ) ∧ ∀ i : Fin n, (w i : ℝ) ≤ (δ : ℝ) := by
          refine ⟨fun h ↦ ⟨by simpa using h 0, fun i ↦ by simpa using h i.succ⟩,
            fun h i ↦ Fin.cases (by simpa using h.1) (fun j ↦ by simpa using h.2 j) i⟩
        by_cases hp : (a : ℝ) ≤ (δ : ℝ) ∧ ∀ i, (w i : ℝ) ≤ (δ : ℝ)
        · rw [dite_eq_left (hiff.mpr hp), dite_eq_left hp]
          congr 1
          ext i
          refine Fin.cases rfl (fun j ↦ rfl) i
        · rw [dite_eq_right (fun h ↦ hp (hiff.mp h)), dite_eq_right hp]
      rw [integral_congr_ae (ae_of_all _ fun p ↦ congrFun hcongr p),
        integral_prod _ hint_fubini]
      refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
      dsimp only
      by_cases ha : (a : ℝ) ≤ (δ : ℝ)
      · rw [dite_eq_left ha]
        let a' : I := ⟨(a : ℝ) / δ, div_nonneg a.property.1 hδ.le, (div_le_one hδ).mpr ha⟩
        have hcons_meas : Measurable (fun w : Fin n → I ↦ g (Fin.cons a' w)) := by
          refine hg_meas.comp ?_
          rw [measurable_pi_iff]
          exact Fin.cases measurable_const fun j ↦ measurable_pi_apply j
        have hcongr_w : (fun w : Fin n → I ↦
            if hp : (a : ℝ) ≤ (δ : ℝ) ∧ ∀ i, (w i : ℝ) ≤ (δ : ℝ) then
              g (Fin.cons a' fun i ↦ ⟨(w i : ℝ) / δ, div_nonneg (w i).property.1 hδ.le,
                (div_le_one hδ).mpr (hp.2 i)⟩)
            else 0) =
            fun w : Fin n → I ↦
              if hw : ∀ i, (w i : ℝ) ≤ (δ : ℝ) then
                g (Fin.cons a' fun i ↦ ⟨(w i : ℝ) / δ, div_nonneg (w i).property.1 hδ.le,
                  (div_le_one hδ).mpr (hw i)⟩)
              else 0 := by
          ext w
          by_cases hw : ∀ i, (w i : ℝ) ≤ (δ : ℝ)
          · rw [dite_eq_left ⟨ha, hw⟩, dite_eq_left hw]
          · rw [dite_eq_right (fun h ↦ hw h.2), dite_eq_right hw]
        rw [integral_congr_ae (ae_of_all _ fun w ↦ congrFun hcongr_w w)]
        exact ih (fun w ↦ g (Fin.cons a' w)) hcons_meas ⟨C, fun w ↦ hC _⟩
      · rw [dite_eq_right ha]
        refine integral_eq_zero_of_ae (ae_of_all _ fun w ↦ ?_)
        exact dite_eq_right (fun hp ↦ ha hp.1)
    have houter_meas : Measurable (fun a' : I ↦ (δ : ℝ) ^ n * ∫ w : Fin n → I,
        g (Fin.cons a' w) ∂π') :=
      measurable_const.mul
        (hg_meas.comp_finCons.stronglyMeasurable.integral_prod_right'.measurable)
    have houter_bdd : ∀ a' : I, |(δ : ℝ) ^ n * ∫ w : Fin n → I, g (Fin.cons a' w) ∂π'| ≤
        max C 0 := fun a' ↦ by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hδ.le n)]
      have hdn : (δ : ℝ) ^ n ≤ 1 := pow_le_one₀ hδ.le δ.property.2
      have hint_b : |∫ w : Fin n → I, g (Fin.cons a' w) ∂π'| ≤ max C 0 :=
        abs_integral_le_integral_abs.trans
          ((integral_mono
            (Integrable.of_bound
              ((hg_meas.comp (by
                rw [measurable_pi_iff]
                exact Fin.cases measurable_const fun j ↦
                  measurable_pi_apply j)).aestronglyMeasurable)
              (max C 0) (ae_of_all _ fun w ↦ (Real.norm_eq_abs _).trans_le
                ((hC _).trans (le_max_left _ _)))).abs
            (integrable_const (max C 0)) fun w ↦ (hC _).trans (le_max_left _ _)).trans_eq
            (by simp))
      exact (mul_le_mul hdn hint_b (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h1d := SymmKernel.integral_unitInterval_scaled
      (fun a' : I ↦ (δ : ℝ) ^ n * ∫ w : Fin n → I, g (Fin.cons a' w) ∂π')
      houter_meas ⟨max C 0, houter_bdd⟩ hδ
    have hL' : (∫ a : I, (if ha : (a : ℝ) ≤ (δ : ℝ) then
        (δ : ℝ) ^ n * ∫ w : Fin n → I, g (Fin.cons
          ⟨(a : ℝ) / δ, div_nonneg a.property.1 hδ.le, (div_le_one hδ).mpr ha⟩ w) ∂π'
        else 0) ∂volume) =
        (δ : ℝ) * ∫ a' : I, (δ : ℝ) ^ n * ∫ w : Fin n → I, g (Fin.cons a' w) ∂π' ∂volume :=
      h1d
    rw [hL, hL', integral_const_mul]
    have hR : ∫ y : Fin (n + 1) → I, g y ∂π =
        ∫ a' : I, ∫ w : Fin n → I, g (Fin.cons a' w) ∂π' ∂volume := by
      rw [← hmp.integral_comp']
      have hcongr_r : (fun p : I × (Fin n → I) ↦ g (φ.symm p)) =
          fun p : I × (Fin n → I) ↦ g (Fin.cons p.1 p.2) := by
        ext ⟨a', w⟩
        rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      rw [integral_congr_ae (ae_of_all _ fun p ↦ congrFun hcongr_r p),
        integral_prod _ hprod_rhs]
    rw [hR, pow_succ']
    ring

/-- **Dilation scaling law for homomorphism densities:**
`kernelHomDensity F (K.scaleDown δ) = (δ : ℝ) ^ Fintype.card F.support * kernelHomDensity F K`. -/
theorem kernelHomDensity_scaleDown {V : Type*} [Fintype V] (F : SimpleGraph V)
    [Fintype F.support] (K : SymmKernel I (volume : Measure I)) (δ : I) :
    kernelHomDensity F (K.scaleDown δ) =
      (δ : ℝ) ^ Fintype.card F.support * kernelHomDensity F K := by
  classical
  by_cases hδ : 0 < (δ : ℝ)
  · let F' := F.induce F.support
    let e : F.support ≃ Fin (Fintype.card F.support) := Fintype.equivFin F.support
    let F'' := F'.map e.toEmbedding
    have hno_iso : ∀ i : Fin (Fintype.card F.support), ∃ j, F''.Adj i j := by
      intro i
      obtain ⟨w, hw⟩ := (F.mem_support).mp (e.symm i).property
      have hws : w ∈ F.support := ⟨(e.symm i).val, hw.symm⟩
      refine ⟨e ⟨w, hws⟩, ?_⟩
      rw [← e.apply_symm_apply i]
      exact SimpleGraph.map_adj_apply.mpr hw
    have heq_dens : ∀ L : SymmKernel I (volume : Measure I),
        kernelHomDensity F L = kernelHomDensity F'' L := fun L ↦ by
      rw [← kernelHomDensity_induce_support F L,
        ← kernelHomDensity_map_embedding L F' e.toEmbedding]
    rw [heq_dens (K.scaleDown δ), heq_dens K]
    have hprod_eq : ∀ x : Fin (Fintype.card F.support) → I,
        (∏ c ∈ F''.edgeFinset, (K.scaleDown δ).edgeFactor x c) =
          if hx : ∀ i, (x i : ℝ) ≤ (δ : ℝ) then
            ∏ c ∈ F''.edgeFinset, K.edgeFactor
              (fun i ↦ ⟨(x i : ℝ) / δ, div_nonneg (x i).property.1 hδ.le,
                (div_le_one hδ).mpr (hx i)⟩) c
          else 0 := by
      intro x
      by_cases hx : ∀ i, (x i : ℝ) ≤ (δ : ℝ)
      · rw [dite_eq_left hx]
        refine Finset.prod_congr rfl fun c _ ↦ ?_
        induction c using Sym2.ind with
        | _ a b =>
          simp only [SymmKernel.edgeFactor_mk, SymmKernel.scaleDown_apply]
          rw [dite_eq_left ⟨hδ, hx a, hx b⟩]
      · rw [dite_eq_right hx]
        push Not at hx
        obtain ⟨i, hi⟩ := hx
        obtain ⟨j, hij⟩ := hno_iso i
        have hmem : s(i, j) ∈ F''.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hij
        refine Finset.prod_eq_zero hmem ?_
        simp only [SymmKernel.edgeFactor_mk, SymmKernel.scaleDown_apply]
        rw [dite_eq_right (fun h ↦ hi.not_ge h.2.1)]
    rw [kernelHomDensity_def, kernelHomDensity_def]
    simp_rw [hprod_eq]
    obtain ⟨C, hC⟩ := K.exists_bound
    have hg_meas : Measurable (fun y : Fin (Fintype.card F.support) → I ↦
        ∏ c ∈ F''.edgeFinset, K.edgeFactor y c) :=
      SymmKernel.measurable_prod_edgeFactor F''.edgeFinset fun _ ↦ K
    have hg_bdd : ∃ B, ∀ y : Fin (Fintype.card F.support) → I,
        |∏ c ∈ F''.edgeFinset, K.edgeFactor y c| ≤ B := by
      refine ⟨max C 0 ^ F''.edgeFinset.card, fun y ↦ ?_⟩
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        (fun c _ ↦ SymmKernel.abs_edgeFactor_le (fun u v ↦ (hC u v).trans (le_max_left _ _))
          y c)).trans_eq (Finset.prod_const (max C 0))
    exact integral_pi_unitInterval_scaled _ hg_meas hg_bdd hδ
  · have hzero : δ = 0 := Subtype.ext (le_antisymm (not_lt.mp hδ) δ.property.1)
    subst hzero
    rw [SymmKernel.scaleDown_zero]
    by_cases hbot : F.edgeFinset = ∅
    · have hFbot : F = ⊥ := SimpleGraph.edgeFinset_eq_empty.mp hbot
      subst hFbot
      have hcard : Fintype.card (⊥ : SimpleGraph V).support = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun x ↦ by
          obtain ⟨w, hw⟩ := ((⊥ : SimpleGraph V).mem_support).mp x.property; exact hw⟩
      rw [kernelHomDensity_bot, kernelHomDensity_bot, hcard, pow_zero, one_mul]
    · obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hbot
      have hne : F.support.Nonempty := by
        induction e using Sym2.ind with
        | _ a b => exact ⟨a, b, SimpleGraph.mem_edgeFinset.mp he⟩
      have hcard_pos : 0 < Fintype.card F.support := by
        rw [Fintype.card_pos_iff]
        exact ⟨⟨hne.some, hne.some_mem⟩⟩
      have h0L : kernelHomDensity F (0 : SymmKernel I (volume : Measure I)) = 0 := by
        rw [kernelHomDensity_def]
        have hprod0 : ∀ x : V → I,
            ∏ c ∈ F.edgeFinset, (0 : SymmKernel I (volume : Measure I)).edgeFactor x c = 0 :=
          fun x ↦ Finset.prod_eq_zero he (by
            induction e using Sym2.ind with | _ a b => simp)
        simp [hprod0]
      rw [h0L, Icc.coe_zero, zero_pow hcard_pos.ne', zero_mul]

end ScaleDownHomDensity

section RegularDegreeOne

/-- **Degree-one vertex elimination in a `d`-regular symmetric kernel:** if `K` is `d`-regular and
`w` has degree `1` in `F`, then `t(F, K) = d * t(F - w, K)`. -/
theorem kernelHomDensity_eq_mul_of_degree_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {K : SymmKernel Ω μ} {d : ℝ}
    (hK : K.IsRegularOf d) {w : V} (hw : F.degree w = 1) :
    kernelHomDensity F K = d * kernelHomDensity (F.induce ({w}ᶜ : Set V)) K := by
  classical
  rw [← F.card_neighborFinset_eq_degree, Finset.card_eq_one] at hw
  obtain ⟨z, hz⟩ := hw
  have hadj_iff : ∀ u, F.Adj w u ↔ u = z := fun u ↦ by
    rw [← SimpleGraph.mem_neighborFinset, hz, Finset.mem_singleton]
  have hwz : F.Adj w z := (hadj_iff z).mpr rfl
  have hzw : z ≠ w := hwz.ne.symm
  let z' : ({w}ᶜ : Set V) := ⟨z, hzw⟩
  let incl : ({w}ᶜ : Set V) ↪ V := Function.Embedding.subtype _
  let eSub : {i : V // i ≠ w} ≃ ({w}ᶜ : Set V) := Equiv.subtypeEquivRight (by simp)
  let ψ : ({i : V // i ≠ w} → Ω) ≃ᵐ (({w}ᶜ : Set V) → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Ω) eSub
  let π : Measure (V → Ω) := Measure.pi fun _ : V ↦ μ
  let π' : Measure ({i : V // i ≠ w} → Ω) := Measure.pi fun _ : {i : V // i ≠ w} ↦ μ
  let π_compl : Measure (({w}ᶜ : Set V) → Ω) := Measure.pi fun _ : ({w}ᶜ : Set V) ↦ μ
  have hmp1 : MeasurePreserving (MeasurableEquiv.piSplitAt w fun _ : V ↦ Ω) π (μ.prod π') :=
    TauCeti.measurePreserving_piSplitAt (fun _ : V ↦ μ) w
  have hmp2 : MeasurePreserving ψ π' π_compl := measurePreserving_piCongrLeft (fun _ ↦ μ) eSub
  let splitFn : (V → Ω) → Ω × (({w}ᶜ : Set V) → Ω) :=
    Prod.map id ψ ∘ MeasurableEquiv.piSplitAt w fun _ : V ↦ Ω
  have hmp : MeasurePreserving splitFn π (μ.prod π_compl) :=
    ((MeasurePreserving.id μ).prod hmp2).comp hmp1
  have hsplitFn_fst : ∀ x : V → Ω, (splitFn x).1 = x w := fun x ↦ by
    simp [splitFn, MeasurableEquiv.piSplitAt_apply]
  have hsplitFn_snd : ∀ (x : V → Ω) (v : ({w}ᶜ : Set V)), (splitFn x).2 v = x v.val := by
    intro x v
    simp only [splitFn, Function.comp_apply, MeasurableEquiv.piSplitAt_apply, Prod.map_apply]
    rw [← eSub.apply_symm_apply v, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have hint_prod : Integrable (fun p : Ω × (({w}ᶜ : Set V) → Ω) ↦
      K p.1 (p.2 z') *
        ∏ e ∈ (F.induce ({w}ᶜ : Set V)).edgeFinset, K.edgeFactor p.2 e) (μ.prod π_compl) := by
    have hmeas : Measurable (fun p : Ω × (({w}ᶜ : Set V) → Ω) ↦
        K p.1 (p.2 z') *
          ∏ e ∈ (F.induce ({w}ᶜ : Set V)).edgeFinset, K.edgeFactor p.2 e) :=
      (K.measurable.comp (measurable_fst.prodMk ((measurable_pi_apply z').comp measurable_snd))).mul
        ((SymmKernel.measurable_prod_edgeFactor (F.induce ({w}ᶜ : Set V)).edgeFinset
          fun _ ↦ K).comp measurable_snd)
    obtain ⟨C, hC⟩ := K.exists_bound
    let M : ℝ := max C 0
    have hM : 0 ≤ M := le_max_right _ _
    refine (integrable_const (M * M ^ (F.induce ({w}ᶜ : Set V)).edgeFinset.card)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    have h1 : |K p.1 (p.2 z')| ≤ M := (hC _ _).trans (le_max_left _ _)
    have h2 : (∏ e ∈ (F.induce ({w}ᶜ : Set V)).edgeFinset, |K.edgeFactor p.2 e|) ≤
        M ^ (F.induce ({w}ᶜ : Set V)).edgeFinset.card :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        (fun e _ ↦ SymmKernel.abs_edgeFactor_le (fun u v ↦ (hC u v).trans (le_max_left _ _))
          p.2 e)).trans_eq (Finset.prod_const M)
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hM
  have hsplit : ∀ x : V → Ω,
      (∏ e ∈ F.edgeFinset, K.edgeFactor x e) =
        K (splitFn x).1 ((splitFn x).2 z') *
          ∏ e ∈ (F.induce ({w}ᶜ : Set V)).edgeFinset, K.edgeFactor (splitFn x).2 e := by
    intro x
    let fMap : Sym2 ({w}ᶜ : Set V) ↪ Sym2 V := ⟨Sym2.map incl, Sym2.map.injective incl.injective⟩
    have hedge_eq : F.edgeFinset =
        insert s(w, z) ((F.induce ({w}ᶜ : Set V)).edgeFinset.map fMap) := by
      ext e
      rw [Finset.mem_insert, Finset.mem_map, SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ a b =>
        constructor
        · intro hab
          by_cases haw : a = w
          · subst haw
            left
            simp [(hadj_iff b).mp hab]
          · by_cases hbw : b = w
            · subst hbw
              left
              simp [Sym2.eq_swap, (hadj_iff a).mp hab.symm]
            · right
              refine ⟨s(⟨a, haw⟩, ⟨b, hbw⟩), ?_, rfl⟩
              rw [SimpleGraph.mem_edgeFinset]
              exact hab
        · rintro (heq | ⟨e', he', heq'⟩)
          · rw [heq]; exact hwz
          · rw [SimpleGraph.mem_edgeFinset] at he'
            induction e' using Sym2.ind with
            | _ a' b' =>
              change s(a'.val, b'.val) = s(a, b) at heq'
              rw [← heq', SimpleGraph.mem_edgeSet]
              rw [SimpleGraph.mem_edgeSet] at he'
              exact he'
    have hnotmem : s(w, z) ∉ (F.induce ({w}ᶜ : Set V)).edgeFinset.map fMap := by
      rw [Finset.mem_map]
      rintro ⟨e', -, heq⟩
      have hwmem : w ∈ s(w, z) := by simp
      rw [← heq] at hwmem
      obtain ⟨v', -, hv'⟩ := Sym2.mem_map.mp hwmem
      exact v'.property hv'
    rw [hedge_eq, Finset.prod_insert hnotmem, Finset.prod_map, SymmKernel.edgeFactor_mk,
      hsplitFn_fst, hsplitFn_snd]
    congr 1
    refine Finset.prod_congr rfl fun e' _ ↦ ?_
    induction e' using Sym2.ind with
    | _ a' b' => simp [fMap, incl, hsplitFn_snd]
  have h1 : kernelHomDensity F K =
      ∫ p : Ω × (({w}ᶜ : Set V) → Ω),
        K p.1 (p.2 z') *
          ∏ e ∈ (F.induce ({w}ᶜ : Set V)).edgeFinset, K.edgeFactor p.2 e ∂(μ.prod π_compl) := by
    rw [kernelHomDensity_def, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact hint_prod.aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    exact hsplit x
  have h2 : (∫ p : Ω × (({w}ᶜ : Set V) → Ω),
      K p.1 (p.2 z') *
        ∏ e ∈ (F.induce ({w}ᶜ : Set V)).edgeFinset, K.edgeFactor p.2 e ∂(μ.prod π_compl)) =
      ∫ y : ({w}ᶜ : Set V) → Ω,
        K.degree (y z') *
          ∏ e ∈ (F.induce ({w}ᶜ : Set V)).edgeFinset, K.edgeFactor y e ∂π_compl := by
    rw [integral_prod_symm _ hint_prod]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [integral_mul_const]
    congr 1
    rw [SymmKernel.degree_def]
    exact integral_congr_ae (ae_of_all _ fun x_w ↦ K.symm x_w (y z'))
  have heval : MeasurePreserving (fun y : ({w}ᶜ : Set V) → Ω ↦ y z') π_compl μ :=
    measurePreserving_eval (fun _ : ({w}ᶜ : Set V) ↦ μ) z'
  have hae_deg : ∀ᵐ y : ({w}ᶜ : Set V) → Ω ∂π_compl, K.degree (y z') = d :=
    heval.quasiMeasurePreserving.ae (SymmKernel.isRegularOf_iff K d |>.mp hK)
  have h3 : (∫ y : ({w}ᶜ : Set V) → Ω,
      K.degree (y z') *
        ∏ e ∈ (F.induce ({w}ᶜ : Set V)).edgeFinset, K.edgeFactor y e ∂π_compl) =
      d * kernelHomDensity (F.induce ({w}ᶜ : Set V)) K := by
    have hcongr : (fun y : ({w}ᶜ : Set V) → Ω ↦
        K.degree (y z') *
          ∏ e ∈ (F.induce ({w}ᶜ : Set V)).edgeFinset, K.edgeFactor y e) =ᵐ[π_compl]
        fun y ↦ d * ∏ e ∈ (F.induce ({w}ᶜ : Set V)).edgeFinset, K.edgeFactor y e := by
      filter_upwards [hae_deg] with y hy
      rw [hy]
    rw [integral_congr_ae hcongr, integral_const_mul, kernelHomDensity_def]
  exact h1.trans (h2.trans h3)

/-- If `K` is `0`-regular and `F` has a vertex of degree `1`, then `kernelHomDensity F K = 0`. -/
theorem kernelHomDensity_eq_zero_of_isRegularOf_zero_of_degree_eq_one {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {K : SymmKernel Ω μ}
    (hK : K.IsRegularOf 0) {w : V} (hw : F.degree w = 1) :
    kernelHomDensity F K = 0 := by
  classical
  rw [kernelHomDensity_eq_mul_of_degree_eq_one F hK hw, zero_mul]

/-- If `K` is `0`-regular and `F ≠ ⊥` is acyclic, then `kernelHomDensity F K = 0`. -/
theorem kernelHomDensity_eq_zero_of_isRegularOf_zero_of_isAcyclic {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*} [Fintype V]
    {F : SimpleGraph V} {K : SymmKernel Ω μ} (hK : K.IsRegularOf 0)
    (hF : F.IsAcyclic) (hne : F ≠ ⊥) :
    kernelHomDensity F K = 0 := by
  classical
  have hne' : ∃ a b : V, F.Adj a b := by
    by_contra! h
    apply hne
    ext a b
    simp [h a b]
  obtain ⟨a, b, hab⟩ := hne'
  have : Nonempty F.support := ⟨⟨a, b, hab⟩⟩
  let Fs : SimpleGraph F.support := F.induce F.support
  have hFs_acyc : Fs.IsAcyclic :=
    hF.comap (SimpleGraph.Embedding.induce F.support).toHom Subtype.coe_injective
  obtain ⟨w, hw⟩ := hFs_acyc.exists_degree_le_one
  have hpos : 1 ≤ Fs.degree w := by
    obtain ⟨u, hu⟩ := (F.mem_support).mp w.property
    have hus : u ∈ F.support := ⟨w.val, hu.symm⟩
    have hadj : Fs.Adj w ⟨u, hus⟩ := hu
    have hmem : (⟨u, hus⟩ : F.support) ∈ Fs.neighborFinset w :=
      (SimpleGraph.mem_neighborFinset Fs w ⟨u, hus⟩).mpr hadj
    exact Fs.card_neighborFinset_eq_degree w ▸ Finset.card_pos.mpr ⟨_, hmem⟩
  have hw1 : Fs.degree w = 1 := le_antisymm hw hpos
  rw [← kernelHomDensity_induce_support F K]
  exact kernelHomDensity_eq_zero_of_isRegularOf_zero_of_degree_eq_one Fs hK hw1

end RegularDegreeOne

end DenseGraphLimits
