/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Polymatroid
public import TauCeti.Order.Lattice.Submodular

/-!
# Conditional Entropic Polymatroids and Subset Mutual Information

This module extends Fujishige's entropic polymatroid theorem to conditional Shannon entropy
`InformationTheory.subsetCondEntropyRVReal U C P S`
($H_{P,\mathbb{R}}((U_i)_{i \in S} \mid C)$) and develops the polymatroidal and
difference-of-submodular (DS) structure of subset mutual information
`InformationTheory.subsetMutualInfoRVReal U C P S`
($I_{P,\mathbb{R}}((U_i)_{i \in S}; C)$), all proved under standard Lean axioms.

## Main definitions

- `InformationTheory.condAugSpace`, `InformationTheory.condAugRV`: `Option I` augmentation
  embedding the conditioning variable `C` at `none` and `U i` at `some i`.
- `InformationTheory.subsetCondEntropyRVReal`: real-valued conditional subset Shannon entropy
  of `(U_i)_{i \in S}` given `C` under `P`.
- `InformationTheory.subsetMutualInfoRVReal`: real-valued subset mutual information
  `H((U_i)_{i \in S}) - H((U_i)_{i \in S} \mid C)`.

## Main results

- `InformationTheory.subsetCondEntropyRVReal_nonneg`,
  `InformationTheory.subsetCondEntropyRVReal_le_subsetEntropyRVReal`: nonnegativity under arbitrary
  finite measures and conditioning upper bound under probability measures.
- `InformationTheory.subsetCondEntropyRVReal_eq_sub_shannon`: shifted-polymatroid identity via
  `condAugRV`.
- `InformationTheory.subsetCondEntropyRVReal_mono`,
  `InformationTheory.subsetCondEntropyRVReal_submodular`,
  `InformationTheory.isPolymatroidRank_subsetCondEntropyRVReal`: monotonicity, strong
  subadditivity, and the conditional entropic polymatroid theorem, plus `Monotone` and
  `TauCeti.IsSubmodular` wrappers.
- `InformationTheory.subsetMutualInfoRVReal_eq_toReal_mutualInfoRV`,
  `InformationTheory.subsetMutualInfoRVReal_mono`,
  `InformationTheory.subsetMutualInfoRVReal_sub_eq_condMutualInfoRVReal`,
  `InformationTheory.subsetMutualInfoRVReal_ds_decomposition`: mutual-information bridge,
  information-gain identity, monotonicity, and exact difference-of-polymatroids decomposition.
- `InformationTheory.exists_fin_two_bool_xor_condPolymatroid_not_submodular`,
  `InformationTheory.exists_fin_two_bool_dup_not_supermodular`: concrete `Bool` / `Fin 2` witnesses
  showing subset mutual information is neither submodular nor supermodular in general.

## References

- S. Fujishige, *Polymatroidal dependence structure of a set of random variables*, Information and
  Control **39** (1978), 55–72, `doi:10.1016/s0019-9958(78)91063-x`.
- S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Elsevier, 2005,
  `doi:10.1016/s0167-5060(05)x8001-3`.
* Marwa El Halabi, George Orfanides, Tim Hoheisel, *Difference of Submodular Minimization via DC
  Programming*, arXiv:2305.11046 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace InformationTheory

section ConditionalHelpers

private lemma condEntropyReal_fintype_congr {X Y : Type*} (inst₁ inst₂ : Fintype X) [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure (X × Y)) :
    @condEntropyReal X Y inst₁ _ _ _ ρ = @condEntropyReal X Y inst₂ _ _ _ ρ := by
  rw [@condEntropyReal_def X Y inst₁ _ _ _, @condEntropyReal_def X Y inst₂ _ _ _]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp [@Finset.mem_univ X inst₁, @Finset.mem_univ X inst₂]

private lemma condEntropyRVReal_fintype_congr {Ω X Y : Type*} [MeasurableSpace Ω]
    (inst₁ inst₂ : Fintype X) [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    @condEntropyRVReal Ω X Y _ inst₁ _ _ _ U V P =
      @condEntropyRVReal Ω X Y _ inst₂ _ _ _ U V P := by
  rw [@condEntropyRVReal_def Ω X Y _ inst₁ _ _ _, @condEntropyRVReal_def Ω X Y _ inst₂ _ _ _]
  exact condEntropyReal_fintype_congr inst₁ inst₂ _

private lemma condEntropyReal_nonneg_of_isFiniteMeasure {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] :
    0 ≤ condEntropyReal ρ := by
  rw [condEntropyReal_def]
  refine Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun x _ ↦ ?_
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := ρ) (s := {(x, y)})) with h0 | hpos
  · simp [← h0]
  · have hle : ρ.real {(x, y)} ≤ ρ.snd.real {y} := by
      have hsnd : ρ.snd {y} = ∑ x' : X, ρ {(x', y)} := by
        rw [Measure.snd_apply (measurableSet_singleton y),
          show Prod.snd ⁻¹' ({y} : Set Y) =
            ((Finset.univ ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
            ext ⟨x', y'⟩; simp [eq_comm],
          ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton]
      change (ρ {(x, y)}).toReal ≤ (ρ.snd {y}).toReal
      rw [hsnd, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
      exact Finset.single_le_sum (f := fun x' ↦ ρ.real {(x', y)})
        (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ x)
    have hlog : 0 ≤ Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) :=
      Real.log_nonneg ((one_le_div hpos).mpr hle)
    exact mul_nonneg hpos.le hlog

private lemma condEntropyReal_of_unique_left {X Y : Type*} [Unique X] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure (X × Y)) :
    condEntropyReal ρ = 0 := by
  let x₀ : X := default
  let e : Y ≃ᵐ X × Y :=
    { toFun := fun y ↦ (x₀, y)
      invFun := Prod.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Prod.ext (Subsingleton.elim x₀ z.1) rfl
      measurable_toFun := measurable_const.prodMk measurable_id
      measurable_invFun := measurable_snd }
  have hsnd : ∀ y : Y, ρ.snd.real {y} = ρ.real {(x₀, y)} := fun y ↦ by
    have hpre : e.symm ⁻¹' ({y} : Set Y) = {(x₀, y)} := by
      ext z; simp [e, Subsingleton.elim z.1 x₀, Prod.ext_iff]
    change (ρ.map e.symm).real {y} = ρ.real {(x₀, y)}
    rw [Measure.real, Measure.real, MeasurableEquiv.map_apply, hpre]
  rw [condEntropyReal_def]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  have huniv : (Finset.univ : Finset X) = {x₀} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x x₀
  rw [huniv, Finset.sum_singleton, hsnd y]
  by_cases h0 : ρ.real {(x₀, y)} = 0
  · simp [h0]
  · simp [div_self h0]

private lemma measurable_finset_restrict₂' {I : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] {S T : Finset I} (hST : S ⊆ T) :
    Measurable (Finset.restrict₂ (π := X) hST) :=
  measurable_pi_iff.mpr fun (i : ↥S) ↦ measurable_pi_apply (⟨i.val, hST i.property⟩ : ↥T)

private def singletonPiEquiv {I : Type*} {X : I → Type*} [∀ i, MeasurableSpace (X i)] (i : I) :
    (∀ j : ↥({i} : Finset I), X j.val) ≃ᵐ X i where
  toFun f := f ⟨i, Finset.mem_singleton_self i⟩
  invFun x j := cast (congrArg X (Finset.mem_singleton.mp j.property).symm) x
  left_inv f := by
    ext ⟨j, hj⟩
    obtain rfl := Finset.mem_singleton.mp hj
    rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ↥({i} : Finset I))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun ⟨j, hj⟩ ↦ ?_
    obtain rfl := Finset.mem_singleton.mp hj
    exact measurable_id

private lemma subsetEntropyRVReal_singleton_priv {Ω I : Type*} [MeasurableSpace Ω] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    {U : ∀ i : I, Ω → X i} {P : Measure Ω} (i : I) (hU : AEMeasurable (U i) P) :
    subsetEntropyRVReal U P {i} = shannonEntropyRVReal (U i) P := by
  classical
  rw [subsetEntropyRVReal_eq_shannonEntropyRVReal]
  have hUi : ∀ j : ↥({i} : Finset I), AEMeasurable (U j.val) P := fun j ↦ by
    rw [Finset.mem_singleton.mp j.property]
    exact hU
  have hcomp : ((singletonPiEquiv (X := X) i) ∘ fun ω (j : ↥({i} : Finset I)) ↦ U j.val ω) = U i :=
    rfl
  have heq := shannonEntropyRVReal_comp_equiv (singletonPiEquiv (X := X) i)
    (AEMeasurable.of_eval hUi)
  rw [hcomp] at heq
  exact heq.symm

end ConditionalHelpers

section OptionAugmentation

universe u₁ u₂

/-- Augmented target type family over `Option I`: `none` carries `ULift Y` and `some i` carries
`ULift (X i)`, embedding `Y` and every fiber `X i` into a common universe. -/
@[expose] def condAugSpace {I : Type*} (X : I → Type u₁) (Y : Type u₂) : Option I → Type (max u₁ u₂)
  | none => ULift.{u₁, u₂} Y
  | some i => ULift.{u₂, u₁} (X i)

/-- Definitional unfolding of `condAugSpace` at `none`. -/
@[simp, grind =] lemma condAugSpace_none {I : Type*} (X : I → Type u₁) (Y : Type u₂) :
    condAugSpace X Y none = ULift.{u₁, u₂} Y := rfl

/-- Definitional unfolding of `condAugSpace` at `some i`. -/
@[simp, grind =] lemma condAugSpace_some {I : Type*} (X : I → Type u₁) (Y : Type u₂) (i : I) :
    condAugSpace X Y (some i) = ULift.{u₂, u₁} (X i) := rfl

instance instFintypeCondAugSpace {I : Type*} {X : I → Type u₁} {Y : Type u₂}
    [∀ i, Fintype (X i)] [Fintype Y] (j : Option I) : Fintype (condAugSpace X Y j) :=
  match j with
  | none => inferInstanceAs (Fintype (ULift Y))
  | some i => inferInstanceAs (Fintype (ULift (X i)))

instance instMeasurableSpaceCondAugSpace {I : Type*} {X : I → Type u₁} {Y : Type u₂}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y] (j : Option I) :
    MeasurableSpace (condAugSpace X Y j) :=
  match j with
  | none => inferInstanceAs (MeasurableSpace (ULift Y))
  | some i => inferInstanceAs (MeasurableSpace (ULift (X i)))

instance instMeasurableSingletonClassCondAugSpace {I : Type*} {X : I → Type u₁} {Y : Type u₂}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (j : Option I) :
    MeasurableSingletonClass (condAugSpace X Y j) :=
  match j with
  | none => ⟨fun ⟨y⟩ ↦ by
      change MeasurableSet (ULift.up ⁻¹' ({ULift.up y} : Set (ULift Y)))
      rw [show ULift.up ⁻¹' ({ULift.up y} : Set (ULift Y)) = {y} by ext; simp]
      exact measurableSet_singleton y⟩
  | some i => ⟨fun ⟨x⟩ ↦ by
      change MeasurableSet (ULift.up ⁻¹' ({ULift.up x} : Set (ULift (X i))))
      rw [show ULift.up ⁻¹' ({ULift.up x} : Set (ULift (X i))) = {x} by ext; simp]
      exact measurableSet_singleton x⟩

/-- Augmented random-variable family on `Option I` placing `C` at `none` and `U i` at `some i`. -/
@[expose] def condAugRV {Ω I : Type*} {Y : Type u₂} {X : I → Type u₁} (U : ∀ i : I, Ω → X i)
    (C : Ω → Y) : ∀ j : Option I, Ω → condAugSpace X Y j
  | none, ω => ULift.up (C ω)
  | some i, ω => ULift.up (U i ω)

/-- Definitional evaluation of `condAugRV` at `none`. -/
@[simp, grind =] lemma condAugRV_none {Ω I : Type*} {Y : Type u₂} {X : I → Type u₁}
    (U : ∀ i : I, Ω → X i) (C : Ω → Y) (ω : Ω) :
    condAugRV U C none ω = ULift.up (C ω) := rfl

/-- Definitional evaluation of `condAugRV` at `some i`. -/
@[simp, grind =] lemma condAugRV_some {Ω I : Type*} {Y : Type u₂} {X : I → Type u₁}
    (U : ∀ i : I, Ω → X i) (C : Ω → Y) (i : I) (ω : Ω) :
    condAugRV U C (some i) ω = ULift.up (U i ω) := rfl

/-- Coordinatewise a.e.-measurability of `condAugRV` from a.e.-measurability of `U` and `C`. -/
lemma aemeasurable_condAugRV {Ω I : Type*} [MeasurableSpace Ω] {Y : Type u₂} {X : I → Type u₁}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y] {U : ∀ i : I, Ω → X i} {C : Ω → Y}
    {P : Measure Ω} (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P) :
    ∀ j : Option I, AEMeasurable (condAugRV U C j) P
  | none => measurable_up.comp_aemeasurable hC
  | some i => measurable_up.comp_aemeasurable (hU i)

private def condAugEquiv {I : Type*} [DecidableEq I] (X : I → Type u₁) (Y : Type u₂)
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y] (S : Finset I) :
    (∀ j : ↥(insert (none : Option I) (S.image some)), condAugSpace X Y j.val) ≃ᵐ
      (∀ i : ↥S, X i.val) × Y where
  toFun f :=
    (fun i ↦ (f ⟨some i.val, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.property)⟩).down,
     (f ⟨none, Finset.mem_insert_self _ _⟩).down)
  invFun p j :=
    match j with
    | ⟨none, _⟩ => ULift.up p.2
    | ⟨some i, hj⟩ =>
      ULift.up (p.1 ⟨i, by
        rcases Finset.mem_insert.mp hj with hnone | himg
        · cases hnone
        · obtain ⟨i', hi', hEq⟩ := Finset.mem_image.mp himg
          exact Option.some.inj hEq ▸ hi'⟩)
  left_inv f := by
    ext ⟨j, hj⟩
    cases j with
    | none => rfl
    | some i => rfl
  right_inv p := by
    ext1
    · ext ⟨i, hi⟩; rfl
    · rfl
  measurable_toFun := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ ?_) ?_
    · exact measurable_down.comp (measurable_pi_apply
        (⟨some i.val, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.property)⟩ :
          ↥(insert (none : Option I) (S.image some))))
    · exact measurable_down.comp (measurable_pi_apply
        (⟨none, Finset.mem_insert_self _ _⟩ : ↥(insert (none : Option I) (S.image some))))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun ⟨j, hj⟩ ↦ ?_
    cases j with
    | none => exact measurable_up.comp measurable_snd
    | some i =>
      exact measurable_up.comp ((measurable_pi_apply _).comp measurable_fst)

end OptionAugmentation

section SubsetCondEntropy

variable {Ω I Y : Type*} [MeasurableSpace Ω] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [Fintype Y] [MeasurableSpace Y]

/-- Real-valued conditional Shannon entropy $H_{P,\mathbb{R}}((U_i)_{i \in S} \mid C)$ of the
coordinate tuple `(fun ω (i : S) ↦ U i.1 ω)` given `C` under `P`. -/
@[expose] def subsetCondEntropyRVReal (U : ∀ i : I, Ω → X i) (C : Ω → Y) (P : Measure Ω)
    (S : Finset I) : ℝ := by
  classical exact condEntropyRVReal (fun ω (i : S) ↦ U i.val ω) C P

/-- Definitional unfolding of `subsetCondEntropyRVReal`. -/
lemma subsetCondEntropyRVReal_def (U : ∀ i : I, Ω → X i) (C : Ω → Y) (P : Measure Ω)
    (S : Finset I) :
    subsetCondEntropyRVReal U C P S =
      by classical exact condEntropyRVReal (fun ω (i : S) ↦ U i.val ω) C P := rfl

/-- When `[DecidableEq I]` is in scope, `subsetCondEntropyRVReal U C P S` equals
`condEntropyRVReal (fun ω (i : S) ↦ U i.1 ω) C P`. -/
theorem subsetCondEntropyRVReal_eq_condEntropyRVReal [DecidableEq I] (U : ∀ i : I, Ω → X i)
    (C : Ω → Y) (P : Measure Ω) (S : Finset I) :
    subsetCondEntropyRVReal U C P S = condEntropyRVReal (fun ω (i : S) ↦ U i.val ω) C P := by
  rw [subsetCondEntropyRVReal_def]
  exact condEntropyRVReal_fintype_congr _ _ (fun ω (i : S) ↦ U i.val ω) C P

/-- Conditional subset Shannon entropy under the zero measure vanishes. -/
@[simp, grind =] theorem subsetCondEntropyRVReal_zero (U : ∀ i : I, Ω → X i) (C : Ω → Y)
    (S : Finset I) :
    subsetCondEntropyRVReal U C (0 : Measure Ω) S = 0 := by
  classical
  rw [subsetCondEntropyRVReal_eq_condEntropyRVReal, condEntropyRVReal_def, Measure.map_zero,
    condEntropyReal_zero]

/-- Conditional subset Shannon entropy of the empty coordinate subset vanishes. -/
@[simp, grind =] theorem subsetCondEntropyRVReal_empty (U : ∀ i : I, Ω → X i) (C : Ω → Y)
    (P : Measure Ω) :
    subsetCondEntropyRVReal U C P ∅ = 0 := by
  classical
  rw [subsetCondEntropyRVReal_eq_condEntropyRVReal, condEntropyRVReal_def]
  exact condEntropyReal_of_unique_left _

/-- Conditional subset Shannon entropy is nonnegative for any finite measure `P`. -/
theorem subsetCondEntropyRVReal_nonneg [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSingletonClass Y] (U : ∀ i : I, Ω → X i) (C : Ω → Y) (P : Measure Ω)
    [IsFiniteMeasure P] (S : Finset I) :
    0 ≤ subsetCondEntropyRVReal U C P S := by
  classical
  rw [subsetCondEntropyRVReal_eq_condEntropyRVReal, condEntropyRVReal_def]
  exact condEntropyReal_nonneg_of_isFiniteMeasure _

/-- On a singleton subset `{i}`, `subsetCondEntropyRVReal U C P {i}` equals
`condEntropyRVReal (U i) C P`. -/
@[simp, grind =] theorem subsetCondEntropyRVReal_singleton
    [∀ i, MeasurableSingletonClass (X i)] [MeasurableSingletonClass Y]
    {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω} (i : I)
    (hU : AEMeasurable (U i) P) (hC : AEMeasurable C P) :
    subsetCondEntropyRVReal U C P {i} = condEntropyRVReal (U i) C P := by
  classical
  rw [subsetCondEntropyRVReal_eq_condEntropyRVReal]
  have hUi : ∀ j : ↥({i} : Finset I), AEMeasurable (U j.val) P := fun j ↦ by
    rw [Finset.mem_singleton.mp j.property]
    exact hU
  have hcomp : ((singletonPiEquiv (X := X) i) ∘ fun ω (j : ↥({i} : Finset I)) ↦ U j.val ω) =
      U i := rfl
  have heq := condEntropyRVReal_comp_equiv_left (singletonPiEquiv (X := X) i)
    (AEMeasurable.of_eval hUi) hC
  rw [hcomp] at heq
  exact heq.symm

/-- On a finite index type `I`, `subsetCondEntropyRVReal U C P Finset.univ` equals
`condEntropyRVReal (fun ω i ↦ U i ω) C P`. -/
@[simp, grind =] theorem subsetCondEntropyRVReal_univ [DecidableEq I] [Fintype I]
    [∀ i, MeasurableSingletonClass (X i)] [MeasurableSingletonClass Y]
    {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω}
    (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P) :
    subsetCondEntropyRVReal U C P Finset.univ = condEntropyRVReal (fun ω i ↦ U i ω) C P := by
  rw [subsetCondEntropyRVReal_eq_condEntropyRVReal]
  let e : (∀ i : ↥(Finset.univ : Finset I), X i.val) ≃ᵐ (∀ i : I, X i) :=
    { toFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
      invFun := (Finset.univ : Finset I).restrict
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.mpr fun i ↦
        measurable_pi_apply (⟨i, Finset.mem_univ i⟩ : ↥(Finset.univ : Finset I))
      measurable_invFun := measurable_pi_iff.mpr fun (i : ↥(Finset.univ : Finset I)) ↦
        measurable_pi_apply i.val }
  have hcomp : (fun ω ↦ e (fun i : ↥(Finset.univ : Finset I) ↦ U i.val ω)) =
      fun ω i ↦ U i ω := rfl
  rw [← hcomp]
  exact (condEntropyRVReal_comp_equiv_left e
    (AEMeasurable.of_eval fun i : ↥(Finset.univ : Finset I) ↦ hU i.val) hC).symm

/-- Conditioning on `C` does not increase subset joint entropy:
`H((U_i)_{i \in S} \mid C) \le H((U_i)_{i \in S})`. -/
theorem subsetCondEntropyRVReal_le_subsetEntropyRVReal [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSingletonClass Y] {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P)
    (S : Finset I) :
    subsetCondEntropyRVReal U C P S ≤ subsetEntropyRVReal U P S := by
  classical
  rw [subsetCondEntropyRVReal_eq_condEntropyRVReal, subsetEntropyRVReal_eq_shannonEntropyRVReal]
  exact condEntropyRVReal_le_shannonEntropyRVReal
    (AEMeasurable.of_eval fun i : ↥S ↦ hU i.val) hC

/-- Chain-rule formula expressing conditional subset entropy as joint entropy minus conditioning
entropy: `H((U_i)_{i \in S} \mid C) = H((U_i)_{i \in S}, C) - H(C)`. -/
theorem subsetCondEntropyRVReal_eq_shannonEntropyRVReal_prod_sub [DecidableEq I]
    [∀ i, MeasurableSingletonClass (X i)] [MeasurableSingletonClass Y]
    {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P) (S : Finset I) :
    subsetCondEntropyRVReal U C P S =
      shannonEntropyRVReal (fun ω ↦ ((fun i : ↥S ↦ U i.val ω), C ω)) P -
        shannonEntropyRVReal C P := by
  rw [subsetCondEntropyRVReal_eq_condEntropyRVReal]
  have hchain := shannonEntropyRVReal_prod_eq_right
    (AEMeasurable.of_eval fun i : ↥S ↦ hU i.val) hC
  linarith

/-- **Shifted-polymatroid identity**: via the `Option I` augmentation `condAugRV U C`,
`H((U_i)_{i \in S} \mid C) = H((condAugRV U C)_{j \in \{none\} \cup some(S)}) - H(C)`. -/
theorem subsetCondEntropyRVReal_eq_sub_shannon [DecidableEq I]
    [∀ i, MeasurableSingletonClass (X i)] [MeasurableSingletonClass Y]
    {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P) (S : Finset I) :
    subsetCondEntropyRVReal U C P S =
      subsetEntropyRVReal (condAugRV U C) P (insert none (S.image some)) -
        shannonEntropyRVReal C P := by
  rw [subsetCondEntropyRVReal_eq_shannonEntropyRVReal_prod_sub hU hC S,
    subsetEntropyRVReal_eq_shannonEntropyRVReal]
  let e := condAugEquiv X Y S
  have hcomp : (fun ω ↦ e (fun j ↦ condAugRV U C j.val ω)) =
      fun ω ↦ ((fun i : ↥S ↦ U i.val ω), C ω) := by
    funext ω; ext1 <;> rfl
  rw [← hcomp]
  change shannonEntropyRVReal (e ∘ fun ω j ↦ condAugRV U C j.val ω) P - shannonEntropyRVReal C P = _
  rw [shannonEntropyRVReal_comp_equiv e
    (AEMeasurable.of_eval fun j ↦ aemeasurable_condAugRV hU hC j.val)]

/-- Monotonicity of conditional subset Shannon entropy under subset inclusion:
`S ⊆ T → H((U_i)_{i \in S} \mid C) ≤ H((U_i)_{i \in T} \mid C)`. -/
@[gcongr] theorem subsetCondEntropyRVReal_mono [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSingletonClass Y] {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P)
    {S T : Finset I} (hST : S ⊆ T) :
    subsetCondEntropyRVReal U C P S ≤ subsetCondEntropyRVReal U C P T := by
  classical
  rw [subsetCondEntropyRVReal_eq_sub_shannon hU hC S,
    subsetCondEntropyRVReal_eq_sub_shannon hU hC T]
  have hinc : insert (none : Option I) (S.image some) ⊆ insert none (T.image some) :=
    Finset.insert_subset_insert none (Finset.image_subset_image hST)
  have hmono := (isPolymatroidRank_subsetEntropyRVReal (aemeasurable_condAugRV hU hC)).mono hinc
  linarith

/-- **Submodularity of conditional subset Shannon entropy**:
`H(U_{S ∪ T} \mid C) + H(U_{S ∩ T} \mid C) ≤ H(U_S \mid C) + H(U_T \mid C)`. -/
theorem subsetCondEntropyRVReal_submodular [DecidableEq I]
    [∀ i, MeasurableSingletonClass (X i)] [MeasurableSingletonClass Y]
    {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P) (S T : Finset I) :
    subsetCondEntropyRVReal U C P (S ∪ T) + subsetCondEntropyRVReal U C P (S ∩ T) ≤
      subsetCondEntropyRVReal U C P S + subsetCondEntropyRVReal U C P T := by
  rw [subsetCondEntropyRVReal_eq_sub_shannon hU hC (S ∪ T),
    subsetCondEntropyRVReal_eq_sub_shannon hU hC (S ∩ T),
    subsetCondEntropyRVReal_eq_sub_shannon hU hC S,
    subsetCondEntropyRVReal_eq_sub_shannon hU hC T]
  have hunion : insert (none : Option I) ((S ∪ T).image some) =
      insert none (S.image some) ∪ insert none (T.image some) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_union]
    constructor
    · rintro (rfl | ⟨i, hiS | hiT, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨i, hiS, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, hiT, rfl⟩)
    · rintro ((rfl | ⟨i, hiS, rfl⟩) | (rfl | ⟨i, hiT, rfl⟩))
      · exact Or.inl rfl
      · exact Or.inr ⟨i, Or.inl hiS, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, Or.inr hiT, rfl⟩
  have hinter : insert (none : Option I) ((S ∩ T).image some) =
      insert none (S.image some) ∩ insert none (T.image some) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro (rfl | ⟨i, ⟨hiS, hiT⟩, rfl⟩)
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr ⟨i, hiS, rfl⟩, Or.inr ⟨i, hiT, rfl⟩⟩
    · rintro ⟨rfl | ⟨i, hiS, hxi⟩, hT⟩
      · exact Or.inl rfl
      · rcases hT with hnone | ⟨j, hiT, hxj⟩
        · cases hxi.trans hnone
        · obtain rfl := Option.some.inj (hxi.trans hxj.symm)
          exact Or.inr ⟨i, ⟨hiS, hiT⟩, hxi⟩
  have hsub := (isPolymatroidRank_subsetEntropyRVReal (aemeasurable_condAugRV hU hC)).submodular
    (insert none (S.image some)) (insert none (T.image some))
  rw [← hunion, ← hinter] at hsub
  linarith

/-- **Conditional Entropic Polymatroid Theorem**: for any family of a.e.-measurable discrete
random variables `U : ∀ i : I, Ω → X i` and any conditioning variable `C : Ω → Y` on a probability
space `(Ω, P)`, `subsetCondEntropyRVReal U C P` is a polymatroid rank function on `I`. -/
theorem isPolymatroidRank_subsetCondEntropyRVReal [DecidableEq I]
    [∀ i, MeasurableSingletonClass (X i)] [MeasurableSingletonClass Y]
    {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P) :
    IsPolymatroidRank (subsetCondEntropyRVReal U C P) :=
  ⟨subsetCondEntropyRVReal_empty U C P,
   fun _ _ hST ↦ subsetCondEntropyRVReal_mono hU hC hST,
   subsetCondEntropyRVReal_submodular hU hC⟩

/-- Every real polymatroid rank function on `Finset I` is submodular in the lattice sense
`TauCeti.IsSubmodular`. -/
theorem IsPolymatroidRank.isSubmodular [DecidableEq I] {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) : TauCeti.IsSubmodular f :=
  (TauCeti.isSubmodular_def f).mpr hf.submodular

/-- `subsetEntropyRVReal U P` is monotone on `Finset I`. -/
theorem monotone_subsetEntropyRVReal [∀ i, MeasurableSingletonClass (X i)]
    {U : ∀ i : I, Ω → X i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) :
    Monotone (subsetEntropyRVReal U P) := by
  classical
  exact (isPolymatroidRank_subsetEntropyRVReal hU).mono

/-- `subsetEntropyRVReal U P` satisfies `TauCeti.IsSubmodular` on `Finset I`. -/
theorem isSubmodular_subsetEntropyRVReal [DecidableEq I] [∀ i, MeasurableSingletonClass (X i)]
    {U : ∀ i : I, Ω → X i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) :
    TauCeti.IsSubmodular (subsetEntropyRVReal U P) :=
  IsPolymatroidRank.isSubmodular (isPolymatroidRank_subsetEntropyRVReal hU)

/-- `subsetCondEntropyRVReal U C P` is monotone on `Finset I`. -/
theorem monotone_subsetCondEntropyRVReal [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSingletonClass Y] {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P) :
    Monotone (subsetCondEntropyRVReal U C P) :=
  fun _ _ hST ↦ subsetCondEntropyRVReal_mono hU hC hST

/-- `subsetCondEntropyRVReal U C P` satisfies `TauCeti.IsSubmodular` on `Finset I`. -/
theorem isSubmodular_subsetCondEntropyRVReal [DecidableEq I]
    [∀ i, MeasurableSingletonClass (X i)] [MeasurableSingletonClass Y]
    {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P) :
    TauCeti.IsSubmodular (subsetCondEntropyRVReal U C P) :=
  IsPolymatroidRank.isSubmodular (isPolymatroidRank_subsetCondEntropyRVReal hU hC)

end SubsetCondEntropy

section SubsetMutualInfo

variable {Ω I Y : Type*} [MeasurableSpace Ω] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [Fintype Y] [MeasurableSpace Y]

/-- Subset mutual information $I_{P,\mathbb{R}}((U_i)_{i \in S}; C) =
H_{P,\mathbb{R}}((U_i)_{i \in S}) - H_{P,\mathbb{R}}((U_i)_{i \in S} \mid C)$. -/
@[expose] def subsetMutualInfoRVReal (U : ∀ i : I, Ω → X i) (C : Ω → Y) (P : Measure Ω)
    (S : Finset I) : ℝ :=
  subsetEntropyRVReal U P S - subsetCondEntropyRVReal U C P S

/-- Definitional unfolding of `subsetMutualInfoRVReal`. -/
lemma subsetMutualInfoRVReal_def (U : ∀ i : I, Ω → X i) (C : Ω → Y) (P : Measure Ω)
    (S : Finset I) :
    subsetMutualInfoRVReal U C P S =
      subsetEntropyRVReal U P S - subsetCondEntropyRVReal U C P S := rfl

/-- Subset mutual information under the zero measure vanishes. -/
@[simp, grind =] theorem subsetMutualInfoRVReal_zero (U : ∀ i : I, Ω → X i) (C : Ω → Y)
    (S : Finset I) :
    subsetMutualInfoRVReal U C (0 : Measure Ω) S = 0 := by
  classical
  rw [subsetMutualInfoRVReal_def, subsetEntropyRVReal_eq_shannonEntropyRVReal,
    shannonEntropyRVReal_def, Measure.map_zero, shannonEntropyReal_zero,
    subsetCondEntropyRVReal_zero, sub_self]

/-- Subset mutual information of the empty coordinate subset vanishes. -/
@[simp, grind =] theorem subsetMutualInfoRVReal_empty (U : ∀ i : I, Ω → X i) (C : Ω → Y)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    subsetMutualInfoRVReal U C P ∅ = 0 := by
  rw [subsetMutualInfoRVReal_def, subsetEntropyRVReal_empty, subsetCondEntropyRVReal_empty,
    sub_zero]

/-- **Mutual-information bridge**: `subsetMutualInfoRVReal U C P S` equals
`(mutualInfoRV (fun ω (i : S) ↦ U i.1 ω) C P).toReal`. -/
theorem subsetMutualInfoRVReal_eq_toReal_mutualInfoRV
    [∀ i, MeasurableSingletonClass (X i)] [MeasurableSingletonClass Y]
    {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P) (S : Finset I) :
    subsetMutualInfoRVReal U C P S =
      (mutualInfoRV (fun ω (i : S) ↦ U i.val ω) C P).toReal := by
  classical
  rw [subsetMutualInfoRVReal_def, subsetEntropyRVReal_eq_shannonEntropyRVReal,
    subsetCondEntropyRVReal_eq_condEntropyRVReal,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (AEMeasurable.of_eval fun i : ↥S ↦ hU i.val) hC]

/-- On a singleton subset `{i}`, `subsetMutualInfoRVReal U C P {i}` equals
`(mutualInfoRV (U i) C P).toReal`. -/
@[simp, grind =] theorem subsetMutualInfoRVReal_singleton
    [∀ i, MeasurableSingletonClass (X i)] [MeasurableSingletonClass Y]
    {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P] (i : I)
    (hU : AEMeasurable (U i) P) (hC : AEMeasurable C P) :
    subsetMutualInfoRVReal U C P {i} = (mutualInfoRV (U i) C P).toReal := by
  classical
  rw [subsetMutualInfoRVReal_def, subsetEntropyRVReal_singleton_priv i hU,
    subsetCondEntropyRVReal_singleton i hU hC,
    ← toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hC]

/-- On a finite index type `I`, `subsetMutualInfoRVReal U C P Finset.univ` equals
`(mutualInfoRV (fun ω i ↦ U i ω) C P).toReal`. -/
@[simp, grind =] theorem subsetMutualInfoRVReal_univ [Fintype I]
    [∀ i, MeasurableSingletonClass (X i)] [MeasurableSingletonClass Y]
    {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P) :
    subsetMutualInfoRVReal U C P Finset.univ = (mutualInfoRV (fun ω i ↦ U i ω) C P).toReal := by
  classical
  rw [subsetMutualInfoRVReal_def, subsetEntropyRVReal_univ hU,
    subsetCondEntropyRVReal_univ hU hC,
    ← toReal_mutualInfoRV_eq_sub_condEntropyRVReal (AEMeasurable.of_eval hU) hC]

/-- Symmetric entropy-reduction formula for subset mutual information:
`I((U_i)_{i \in S}; C) = H(C) - H(C \mid (U_i)_{i \in S})`. -/
theorem subsetMutualInfoRVReal_eq_shannon_sub_cond [DecidableEq I]
    [∀ i, MeasurableSingletonClass (X i)] [MeasurableSingletonClass Y]
    {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P) (S : Finset I) :
    subsetMutualInfoRVReal U C P S =
      shannonEntropyRVReal C P - condEntropyRVReal C (fun ω (i : S) ↦ U i.val ω) P := by
  have hUS : AEMeasurable (fun ω (i : S) ↦ U i.val ω) P :=
    AEMeasurable.of_eval fun i : ↥S ↦ hU i.val
  rw [subsetMutualInfoRVReal_eq_toReal_mutualInfoRV hU hC S, mutualInfoRV_comm hUS hC,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hC hUS]

/-- Subset mutual information is nonnegative. -/
theorem subsetMutualInfoRVReal_nonneg [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSingletonClass Y] {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P)
    (S : Finset I) :
    0 ≤ subsetMutualInfoRVReal U C P S := by
  classical
  rw [subsetMutualInfoRVReal_eq_toReal_mutualInfoRV hU hC S]
  exact ENNReal.toReal_nonneg

/-- Subset mutual information never exceeds the subset joint entropy `H((U_i)_{i \in S})`. -/
theorem subsetMutualInfoRVReal_le_subsetEntropyRVReal [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSingletonClass Y] {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (S : Finset I) :
    subsetMutualInfoRVReal U C P S ≤ subsetEntropyRVReal U P S := by
  rw [subsetMutualInfoRVReal_def]
  exact sub_le_self _ (subsetCondEntropyRVReal_nonneg U C P S)

/-- Subset mutual information never exceeds the target entropy `H(C)`. -/
theorem subsetMutualInfoRVReal_le_shannonEntropyRVReal [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSingletonClass Y] {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P)
    (S : Finset I) :
    subsetMutualInfoRVReal U C P S ≤ shannonEntropyRVReal C P := by
  classical
  rw [subsetMutualInfoRVReal_eq_shannon_sub_cond hU hC S]
  exact sub_le_self _ (condEntropyRVReal_nonneg _ _ _)

/-- **Information-gain identity**: for `S ⊆ T`, the marginal mutual-information gain
`I(U_T; C) - I(U_S; C)` equals the conditional mutual information `I(C; U_T \mid U_S)`. -/
theorem subsetMutualInfoRVReal_sub_eq_condMutualInfoRVReal [DecidableEq I]
    [∀ i, MeasurableSingletonClass (X i)] [MeasurableSingletonClass Y]
    {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P) {S T : Finset I} (hST : S ⊆ T) :
    subsetMutualInfoRVReal U C P T - subsetMutualInfoRVReal U C P S =
      condMutualInfoRVReal C (fun ω (i : T) ↦ U i.val ω) (fun ω (i : S) ↦ U i.val ω) P := by
  let US : Ω → (∀ i : ↥S, X i.val) := fun ω i ↦ U i.val ω
  let UT : Ω → (∀ i : ↥T, X i.val) := fun ω i ↦ U i.val ω
  have hUS : AEMeasurable US P := AEMeasurable.of_eval fun i : ↥S ↦ hU i.val
  have hUT : AEMeasurable UT P := AEMeasurable.of_eval fun i : ↥T ↦ hU i.val
  have hdrop : condEntropyRVReal C (fun ω ↦ (UT ω, US ω)) P = condEntropyRVReal C UT P := by
    refine le_antisymm ?_ ?_
    · have hfst : UT = Prod.fst ∘ fun ω ↦ (UT ω, US ω) := rfl
      calc condEntropyRVReal C (fun ω ↦ (UT ω, US ω)) P
          ≤ condEntropyRVReal C (Prod.fst ∘ fun ω ↦ (UT ω, US ω)) P :=
            condEntropyRVReal_le_comp_right hC (hUT.prodMk hUS) measurable_fst
        _ = condEntropyRVReal C UT P := by rw [← hfst]
    · let g : (∀ i : ↥T, X i.val) → (∀ i : ↥T, X i.val) × (∀ i : ↥S, X i.val) :=
        fun f ↦ (f, Finset.restrict₂ (π := X) hST f)
      have hg : Measurable g := measurable_id.prodMk (measurable_finset_restrict₂' hST)
      have hcomp : g ∘ UT = fun ω ↦ (UT ω, US ω) := rfl
      calc condEntropyRVReal C UT P
          ≤ condEntropyRVReal C (g ∘ UT) P := condEntropyRVReal_le_comp_right hC hUT hg
        _ = condEntropyRVReal C (fun ω ↦ (UT ω, US ω)) P := by rw [hcomp]
  rw [subsetMutualInfoRVReal_eq_shannon_sub_cond hU hC T,
    subsetMutualInfoRVReal_eq_shannon_sub_cond hU hC S,
    condMutualInfoRVReal_eq_cond_sub hC hUT hUS, hdrop]
  ring

/-- **Monotonicity of subset mutual information**: adding covariates cannot decrease mutual
information with `C`, i.e. `S ⊆ T → I((U_i)_{i \in S}; C) ≤ I((U_i)_{i \in T}; C)`. -/
@[gcongr] theorem subsetMutualInfoRVReal_mono [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSingletonClass Y] {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P)
    {S T : Finset I} (hST : S ⊆ T) :
    subsetMutualInfoRVReal U C P S ≤ subsetMutualInfoRVReal U C P T := by
  classical
  have hUS : AEMeasurable (fun ω (i : S) ↦ U i.val ω) P :=
    AEMeasurable.of_eval fun i : ↥S ↦ hU i.val
  have hUT : AEMeasurable (fun ω (i : T) ↦ U i.val ω) P :=
    AEMeasurable.of_eval fun i : ↥T ↦ hU i.val
  rw [subsetMutualInfoRVReal_eq_toReal_mutualInfoRV hU hC S,
    subsetMutualInfoRVReal_eq_toReal_mutualInfoRV hU hC T]
  have hcomp : (Finset.restrict₂ (π := X) hST ∘ fun ω (i : T) ↦ U i.val ω) =
      fun ω (i : S) ↦ U i.val ω := rfl
  have hdpi := mutualInfoRV_comp_le hUT hC (measurable_finset_restrict₂' hST) measurable_id
  rw [hcomp, Function.id_comp] at hdpi
  exact ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype _ _ _) hdpi

/-- `subsetMutualInfoRVReal U C P` is monotone on `Finset I`. -/
theorem monotone_subsetMutualInfoRVReal [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSingletonClass Y] {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P) :
    Monotone (subsetMutualInfoRVReal U C P) :=
  fun _ _ hST ↦ subsetMutualInfoRVReal_mono hU hC hST

/-- **Difference-of-submodular (DS) algebraic identity** for mutual-information feature
selection: `-I((U_i)_{i \in S}; C) = H((U_i)_{i \in S} \mid C) - H((U_i)_{i \in S})`. -/
theorem subsetMutualInfoRVReal_sub_eq_ds (U : ∀ i : I, Ω → X i) (C : Ω → Y) (P : Measure Ω)
    (S : Finset I) :
    -subsetMutualInfoRVReal U C P S =
      subsetCondEntropyRVReal U C P S - subsetEntropyRVReal U P S := by
  rw [subsetMutualInfoRVReal_def, neg_sub]

/-- **Difference-of-polymatroids decomposition** for mutual-information feature selection:
maximizing `subsetMutualInfoRVReal U C P S` is equivalent to minimizing the difference of two
polymatroid rank functions `subsetCondEntropyRVReal U C P S - subsetEntropyRVReal U P S`. -/
theorem subsetMutualInfoRVReal_ds_decomposition [DecidableEq I]
    [∀ i, MeasurableSingletonClass (X i)] [MeasurableSingletonClass Y]
    {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P) :
    IsPolymatroidRank (subsetCondEntropyRVReal U C P) ∧
      IsPolymatroidRank (subsetEntropyRVReal U P) ∧
      (∀ S : Finset I, -subsetMutualInfoRVReal U C P S =
        subsetCondEntropyRVReal U C P S - subsetEntropyRVReal U P S) :=
  ⟨isPolymatroidRank_subsetCondEntropyRVReal hU hC,
   isPolymatroidRank_subsetEntropyRVReal hU,
   subsetMutualInfoRVReal_sub_eq_ds U C P⟩

end SubsetMutualInfo

section Witnesses

private lemma uniformBoolProd_map_uniform {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    (e : Bool × Bool ≃ α) :
    ((PMF.uniformFintype (Bool × Bool)).toMeasure).map e = (PMF.uniformFintype α).toMeasure := by
  have he : Measurable (e : Bool × Bool → α) := Measurable.of_discrete
  rw [PMF.toMeasure_map _ _ he]
  congr 1
  ext a
  rw [PMF.map_apply, tsum_eq_single (e.symm a)]
  · simp [PMF.uniformFintype_apply, Fintype.card_congr e]
  · intro z hz
    have hne : a ≠ e z := fun h ↦ hz (by simp [h])
    simp [hne]

private lemma two_mul_inv_four_ennreal : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
  rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
    show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) from rfl,
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul]
  congr 1; norm_num

private lemma uniformBoolProd_map_fst :
    ((PMF.uniformFintype (Bool × Bool)).toMeasure).map Prod.fst =
      (PMF.uniformFintype Bool).toMeasure := by
  rw [PMF.toMeasure_map _ _ measurable_fst]
  congr 1
  ext b
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  cases b <;> simp [PMF.uniformFintype_apply, two_mul_inv_four_ennreal]

private lemma uniformBoolProd_map_snd :
    ((PMF.uniformFintype (Bool × Bool)).toMeasure).map Prod.snd =
      (PMF.uniformFintype Bool).toMeasure := by
  have hcomp : (Prod.snd : Bool × Bool → Bool) = Prod.fst ∘ (Equiv.prodComm Bool Bool) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst Measurable.of_discrete,
    uniformBoolProd_map_uniform (Equiv.prodComm Bool Bool), uniformBoolProd_map_fst]

private lemma shannonEntropyReal_uniformBool :
    shannonEntropyReal (PMF.uniformFintype Bool).toMeasure = Real.log 2 := by
  rw [shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
    Fintype.card_bool]
  norm_num

private lemma shannonEntropyReal_uniformBoolProd :
    shannonEntropyReal (PMF.uniformFintype (Bool × Bool)).toMeasure = 2 * Real.log 2 := by
  rw [shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl]
  simp [Fintype.card_prod, Fintype.card_bool, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]

private lemma shannonEntropyRVReal_uniformBool_of_map {α : Type*} [MeasurableSpace α]
    {P : Measure α} {X : α → Bool} (hmap : P.map X = (PMF.uniformFintype Bool).toMeasure) :
    shannonEntropyRVReal X P = Real.log 2 := by
  rw [shannonEntropyRVReal_def, hmap, shannonEntropyReal_uniformBool]

/-- **XOR parity witness**: for two independent fair `Bool` bits `(U₀, U₁)` and `C = xor U₀ U₁`,
`subsetCondEntropyRVReal U C P` and `subsetEntropyRVReal U P` are genuine polymatroid rank
functions with `H(U_S \mid C) = log 2` on `{0}`, `{1}`, and `{0, 1}`, whereas
`subsetMutualInfoRVReal U C P` satisfies `I({0}; C) = 0`, `I({1}; C) = 0`, and
`I({0, 1}; C) = log 2 > 0`, failing submodularity (`¬ TauCeti.IsSubmodular`). Thus mutual
information feature selection is genuinely a difference of polymatroid rank functions rather than
a submodular objective. -/
theorem exists_fin_two_bool_xor_condPolymatroid_not_submodular :
    ∃ (P : Measure (Bool × Bool)) (U : Fin 2 → (Bool × Bool) → Bool) (C : (Bool × Bool) → Bool),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (U i)) ∧ Measurable C ∧
        U 0 ⟂ᵢ[P] U 1 ∧
        P.map (U 0) = (PMF.uniformFintype Bool).toMeasure ∧
        P.map (U 1) = (PMF.uniformFintype Bool).toMeasure ∧
        IsPolymatroidRank (subsetCondEntropyRVReal U C P) ∧
        IsPolymatroidRank (subsetEntropyRVReal U P) ∧
        subsetCondEntropyRVReal U C P {0} = Real.log 2 ∧
        subsetCondEntropyRVReal U C P {1} = Real.log 2 ∧
        subsetCondEntropyRVReal U C P ({0, 1} : Finset (Fin 2)) = Real.log 2 ∧
        subsetMutualInfoRVReal U C P {0} = 0 ∧
        subsetMutualInfoRVReal U C P {1} = 0 ∧
        subsetMutualInfoRVReal U C P ({0, 1} : Finset (Fin 2)) = Real.log 2 ∧
        0 < Real.log 2 ∧
        ¬ TauCeti.IsSubmodular (subsetMutualInfoRVReal U C P) := by
  -- Step 1: Set up uniform `(U₀, U₁)` on `Bool × Bool` with parity `C = xor U₀ U₁`.
  let P : Measure (Bool × Bool) := (PMF.uniformFintype (Bool × Bool)).toMeasure
  let U : Fin 2 → (Bool × Bool) → Bool := fun i z ↦ if i = 0 then z.1 else z.2
  let C : (Bool × Bool) → Bool := fun z ↦ xor z.1 z.2
  have hU : ∀ i, Measurable (U i) := fun _ ↦ Measurable.of_discrete
  have hC : Measurable C := Measurable.of_discrete
  have hU_ae : ∀ i, AEMeasurable (U i) P := fun i ↦ (hU i).aemeasurable
  have hC_ae : AEMeasurable C P := hC.aemeasurable
  let e₀ : Bool × Bool ≃ Bool × Bool :=
    { toFun := fun z ↦ (z.1, xor z.1 z.2)
      invFun := fun z ↦ (z.1, xor z.1 z.2)
      left_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl }
  let e₁ : Bool × Bool ≃ Bool × Bool :=
    { toFun := fun z ↦ (z.2, xor z.1 z.2)
      invFun := fun z ↦ (xor z.1 z.2, z.1)
      left_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl }
  let ePi : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun z i ↦ U i z
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  -- Step 2: Compute marginal entropies and verify independence `U 0 ⟂ᵢ[P] U 1`.
  have hHP : shannonEntropyReal P = 2 * Real.log 2 := shannonEntropyReal_uniformBoolProd
  have hC_map : P.map C = (PMF.uniformFintype Bool).toMeasure := by
    rw [show C = Prod.snd ∘ e₀ from rfl, ← Measure.map_map measurable_snd Measurable.of_discrete,
      uniformBoolProd_map_uniform e₀, uniformBoolProd_map_snd]
  have hHC : shannonEntropyRVReal C P = Real.log 2 := shannonEntropyRVReal_uniformBool_of_map hC_map
  have hmap0 : P.map (U 0) = (PMF.uniformFintype Bool).toMeasure := by
    rw [show U 0 = Prod.fst from funext fun _ ↦ rfl]; exact uniformBoolProd_map_fst
  have hmap1 : P.map (U 1) = (PMF.uniformFintype Bool).toMeasure := by
    rw [show U 1 = Prod.snd from funext fun _ ↦ rfl]; exact uniformBoolProd_map_snd
  have hHU₀ : shannonEntropyRVReal (U 0) P = Real.log 2 :=
    shannonEntropyRVReal_uniformBool_of_map hmap0
  have hHU₁ : shannonEntropyRVReal (U 1) P = Real.log 2 :=
    shannonEntropyRVReal_uniformBool_of_map hmap1
  have hindep : U 0 ⟂ᵢ[P] U 1 := by
    refine (shannonEntropyRVReal_prod_eq_add_iff (hU_ae 0) (hU_ae 1)).1 ?_
    have hpair : (fun z ↦ (U 0 z, U 1 z)) = id := funext fun ⟨_, _⟩ ↦ rfl
    rw [shannonEntropyRVReal_def, hpair, Measure.map_id, hHP, hHU₀, hHU₁]; ring
  -- Step 3: Evaluate pairwise and joint conditional entropies and subset mutual information.
  have hH0C : shannonEntropyRVReal (fun z ↦ (U 0 z, C z)) P = 2 * Real.log 2 := by
    have hmap : P.map (fun z ↦ (U 0 z, C z)) = P := uniformBoolProd_map_uniform e₀
    rw [shannonEntropyRVReal_def, hmap, hHP]
  have hH1C : shannonEntropyRVReal (fun z ↦ (U 1 z, C z)) P = 2 * Real.log 2 := by
    have hmap : P.map (fun z ↦ (U 1 z, C z)) = P := uniformBoolProd_map_uniform e₁
    rw [shannonEntropyRVReal_def, hmap, hHP]
  have hHcond0 : subsetCondEntropyRVReal U C P {0} = Real.log 2 := by
    rw [subsetCondEntropyRVReal_singleton 0 (hU_ae 0) hC_ae]
    linarith [shannonEntropyRVReal_prod_eq_right (hU_ae 0) hC_ae, hH0C, hHC]
  have hHcond1 : subsetCondEntropyRVReal U C P {1} = Real.log 2 := by
    rw [subsetCondEntropyRVReal_singleton 1 (hU_ae 1) hC_ae]
    linarith [shannonEntropyRVReal_prod_eq_right (hU_ae 1) hC_ae, hH1C, hHC]
  have hMI0 : subsetMutualInfoRVReal U C P {0} = 0 := by
    rw [subsetMutualInfoRVReal_def, subsetEntropyRVReal_singleton_priv (U := U) (P := P) 0
      (hU_ae 0), hHU₀, hHcond0, sub_self]
  have hMI1 : subsetMutualInfoRVReal U C P {1} = 0 := by
    rw [subsetMutualInfoRVReal_def, subsetEntropyRVReal_singleton_priv (U := U) (P := P) 1
      (hU_ae 1), hHU₁, hHcond1, sub_self]
  have huniv_eq : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  have hH_univ : subsetEntropyRVReal U P Finset.univ = 2 * Real.log 2 := by
    rw [subsetEntropyRVReal_univ hU_ae, shannonEntropyRVReal_def]
    change shannonEntropyReal (P.map ePi) = 2 * Real.log 2
    rw [uniformBoolProd_map_uniform ePi, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl]
    simp [Fintype.card_pi, Fintype.card_bool, Fintype.card_fin,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  have hdetC : condEntropyRVReal C (fun z i ↦ U i z) P = 0 := by
    have hcomp : C = (fun f : Fin 2 → Bool ↦ xor (f 0) (f 1)) ∘ (fun z i ↦ U i z) := rfl
    rw [hcomp]
    exact condEntropyRVReal_comp_self Measurable.of_discrete (AEMeasurable.of_eval hU_ae)
  have hMI_univ : subsetMutualInfoRVReal U C P ({0, 1} : Finset (Fin 2)) = Real.log 2 := by
    rw [huniv_eq, subsetMutualInfoRVReal_univ hU_ae hC_ae,
      mutualInfoRV_comm (AEMeasurable.of_eval hU_ae) hC_ae,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hC_ae (AEMeasurable.of_eval hU_ae),
      hHC, hdetC, sub_zero]
  have hHcond_univ : subsetCondEntropyRVReal U C P ({0, 1} : Finset (Fin 2)) = Real.log 2 := by
    have hdef := subsetMutualInfoRVReal_def U C P ({0, 1} : Finset (Fin 2))
    rw [huniv_eq] at hdef hMI_univ ⊢
    linarith
  -- Step 4: Disprove submodularity of `subsetMutualInfoRVReal U C P` on `{0}` and `{1}`.
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨P, U, C, inferInstance, hU, hC, hindep, hmap0, hmap1,
    isPolymatroidRank_subsetCondEntropyRVReal hU_ae hC_ae,
    isPolymatroidRank_subsetEntropyRVReal hU_ae,
    hHcond0, hHcond1, hHcond_univ, hMI0, hMI1, hMI_univ, hlog2, ?_⟩
  intro hsub
  have hpair := hsub.apply ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
  have hu : ({0} : Finset (Fin 2)) ⊔ {1} = ({0, 1} : Finset (Fin 2)) := by decide
  have hi : ({0} : Finset (Fin 2)) ⊓ {1} = ∅ := by decide
  rw [hu, hi, hMI_univ, subsetMutualInfoRVReal_empty, hMI0, hMI1] at hpair
  linarith

/-- **Duplicated-feature witness**: for `U₀ = U₁ = C` on a fair `Bool`, `subsetMutualInfoRVReal`
satisfies `I(∅; C) = 0` and `I({0}; C) = I({1}; C) = I({0, 1}; C) = log 2`, violating
supermodularity as well. Combined with `exists_fin_two_bool_xor_condPolymatroid_not_submodular`,
subset mutual information is neither submodular nor supermodular in general. -/
theorem exists_fin_two_bool_dup_not_supermodular :
    ∃ (P : Measure Bool) (U : Fin 2 → Bool → Bool) (C : Bool → Bool),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (U i)) ∧ Measurable C ∧
        subsetMutualInfoRVReal U C P ∅ = 0 ∧
        subsetMutualInfoRVReal U C P {0} = Real.log 2 ∧
        subsetMutualInfoRVReal U C P {1} = Real.log 2 ∧
        subsetMutualInfoRVReal U C P ({0, 1} : Finset (Fin 2)) = Real.log 2 ∧
        subsetMutualInfoRVReal U C P ({0} ∪ {1} : Finset (Fin 2)) +
          subsetMutualInfoRVReal U C P ({0} ∩ {1} : Finset (Fin 2)) <
          subsetMutualInfoRVReal U C P {0} + subsetMutualInfoRVReal U C P {1} := by
  let P : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let U : Fin 2 → Bool → Bool := fun _ b ↦ b
  let C : Bool → Bool := id
  have hU : ∀ i, Measurable (U i) := fun _ ↦ measurable_id
  have hC : Measurable C := measurable_id
  have hU_ae : ∀ i, AEMeasurable (U i) P := fun i ↦ (hU i).aemeasurable
  have hC_ae : AEMeasurable C P := hC.aemeasurable
  have hHC : shannonEntropyRVReal C P = Real.log 2 := by
    rw [shannonEntropyRVReal_def, show C = id from rfl, Measure.map_id,
      shannonEntropyReal_uniformBool]
  have hMI_sing : ∀ i : Fin 2, subsetMutualInfoRVReal U C P {i} = Real.log 2 := fun i ↦ by
    rw [subsetMutualInfoRVReal_singleton i (hU_ae i) hC_ae,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hU_ae i) hC_ae]
    have hdet : condEntropyRVReal (U i) C P = 0 := by
      change condEntropyRVReal (id ∘ C) C P = 0
      exact condEntropyRVReal_comp_self measurable_id hC_ae
    rw [hdet, sub_zero, show U i = C from rfl, hHC]
  have huniv_eq : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  have hMI_univ : subsetMutualInfoRVReal U C P ({0, 1} : Finset (Fin 2)) = Real.log 2 := by
    rw [huniv_eq, subsetMutualInfoRVReal_univ hU_ae hC_ae,
      mutualInfoRV_comm (AEMeasurable.of_eval hU_ae) hC_ae,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hC_ae (AEMeasurable.of_eval hU_ae)]
    have hdet : condEntropyRVReal C (fun b i ↦ U i b) P = 0 := by
      change condEntropyRVReal ((fun f : Fin 2 → Bool ↦ f 0) ∘ fun b i ↦ U i b)
        (fun b i ↦ U i b) P = 0
      exact condEntropyRVReal_comp_self (measurable_pi_apply 0) (AEMeasurable.of_eval hU_ae)
    rw [hdet, sub_zero, hHC]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : ({0} : Finset (Fin 2)) ∪ {1} = ({0, 1} : Finset (Fin 2)) := by decide
  have hi : ({0} : Finset (Fin 2)) ∩ {1} = ∅ := by decide
  refine ⟨P, U, C, inferInstance, hU, hC, subsetMutualInfoRVReal_empty U C P,
    hMI_sing 0, hMI_sing 1, hMI_univ, ?_⟩
  rw [hu, hi, hMI_univ, subsetMutualInfoRVReal_empty, hMI_sing 0, hMI_sing 1]
  linarith

end Witnesses

end InformationTheory

end
