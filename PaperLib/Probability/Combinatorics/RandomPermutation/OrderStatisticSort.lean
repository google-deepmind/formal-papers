module

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Product Uniform Measure, Coordinate Splitting, and Order-Statistic Permutations

Measure-theoretic and combinatorial infrastructure for i.i.d. continuous uniform random vectors on
finite types and their induced order-statistic permutations under standard Lean axioms:

1. **Product uniform measure and Fubini coordinate splitting**: `ProbabilityTheory.uniformPiMeasure`
   on `A → ℝ`, single-coordinate splitting `ProbabilityTheory.splitCoordEquiv` and
   `ProbabilityTheory.mergeCoord`, measure preservation, and
   `ProbabilityTheory.integral_uniformPi_split`.
2. **Almost-everywhere distinctness and exponential integrals**: `(0, 1]` coordinate concentration,
   truncated exponential integrals on `[0, 1]`, and almost-sure injectivity of `w : A → ℝ`.
3. **Order-statistic random permutations**: `Equiv.Perm.orderSortPerm` on any finite type `S` via
   `Fintype.equivFin S` and `Tuple.sort` (without `[LinearOrder S]`), order preservation on
   injective vectors, measurability, and pushforward equivalence to `Equiv.Perm.uniformMeasure S`.

## References

* Vijay V. Vazirani, *Towards a Practical, Budget-Oblivious Algorithm for the Adwords Problem
  under Small Bids*, arXiv:2107.10777 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal

namespace ProbabilityTheory

section UniformPiAndSplit

variable {A : Type*}

/-- Product of `TauCeti.Probability.uniformMeasure 0 1` across `A`. -/
def uniformPiMeasure (A : Type*) [Fintype A] : Measure (A → ℝ) :=
  Measure.pi fun _ : A ↦ TauCeti.Probability.uniformMeasure 0 1

/-- Definitional unfolding of `ProbabilityTheory.uniformPiMeasure`. -/
theorem uniformPiMeasure_def (A : Type*) [Fintype A] :
    uniformPiMeasure A = Measure.pi fun _ : A ↦ TauCeti.Probability.uniformMeasure 0 1 := by
  rfl

/-- Product uniform measure on a finite type `A` is a probability measure. -/
instance instIsProbabilityMeasureUniformPiMeasure (A : Type*) [Fintype A] :
    IsProbabilityMeasure (uniformPiMeasure A) := by
  rw [uniformPiMeasure_def]
  infer_instance

/-- Combines `x : ℝ` at index `j : A` with `wRest` on `{k : A // k ≠ j}` into `A → ℝ`. -/
def mergeCoord [DecidableEq A] (j : A) (x : ℝ) (wRest : {k : A // k ≠ j} → ℝ) : A → ℝ :=
  fun k ↦ if h : k = j then x else wRest ⟨k, h⟩

/-- Definitional unfolding of `ProbabilityTheory.mergeCoord`. -/
theorem mergeCoord_def [DecidableEq A] (j : A) (x : ℝ) (wRest : {k : A // k ≠ j} → ℝ) :
    mergeCoord j x wRest = fun k ↦ if h : k = j then x else wRest ⟨k, h⟩ := by
  rfl

/-- Evaluating `mergeCoord j x wRest` at `j` yields `x`. -/
@[simp, grind =]
theorem mergeCoord_self [DecidableEq A] (j : A) (x : ℝ) (wRest : {k : A // k ≠ j} → ℝ) :
    mergeCoord j x wRest j = x := by
  simp [mergeCoord_def]

/-- Evaluating `mergeCoord j x wRest` at `k ≠ j` yields `wRest ⟨k, h⟩`. -/
@[simp, grind =]
theorem mergeCoord_of_ne [DecidableEq A] {j k : A} (h : k ≠ j) (x : ℝ)
    (wRest : {m : A // m ≠ j} → ℝ) :
    mergeCoord j x wRest k = wRest ⟨k, h⟩ := by
  simp [mergeCoord_def, h]

/-- Evaluating `mergeCoord j x wRest` at `k : {m : A // m ≠ j}` recovers `wRest k`. -/
@[simp]
theorem mergeCoord_subtype [DecidableEq A] (j : A) (x : ℝ) (wRest : {m : A // m ≠ j} → ℝ)
    (k : {m : A // m ≠ j}) :
    mergeCoord j x wRest k.val = wRest k := by
  simp [mergeCoord_of_ne k.property]

/-- Measurability of `mergeCoord j` on `ℝ × ({k : A // k ≠ j} → ℝ)`. -/
@[fun_prop]
theorem measurable_mergeCoord [DecidableEq A] (j : A) :
    Measurable (fun p : ℝ × ({k : A // k ≠ j} → ℝ) ↦ mergeCoord j p.1 p.2) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases h : k = j
  · subst h; simpa [mergeCoord_self] using measurable_fst
  · have hEq : (fun p : ℝ × ({m : A // m ≠ j} → ℝ) ↦ mergeCoord j p.1 p.2 k) =
        (fun f : {m : A // m ≠ j} → ℝ ↦ f ⟨k, h⟩) ∘ Prod.snd := by
      funext p; simp [mergeCoord_of_ne h]
    rw [hEq]
    exact (measurable_pi_apply (⟨k, h⟩ : {m : A // m ≠ j})).comp measurable_snd

/-- Measurable equivalence splitting `A → ℝ` at `j : A`. -/
def splitCoordEquiv [DecidableEq A] (j : A) :
    (A → ℝ) ≃ᵐ ℝ × ({k : A // k ≠ j} → ℝ) where
  toFun w := (w j, fun k ↦ w k.val)
  invFun p := mergeCoord j p.1 p.2
  left_inv w := by
    funext k
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  right_inv p := Prod.ext (by simp) (funext fun k ↦ by simp)
  measurable_toFun :=
    (measurable_pi_apply j).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val)
  measurable_invFun := measurable_mergeCoord j

/-- Evaluation of `ProbabilityTheory.splitCoordEquiv`. -/
@[simp]
theorem splitCoordEquiv_apply [DecidableEq A] (j : A) (w : A → ℝ) :
    splitCoordEquiv j w = (w j, fun k : {k : A // k ≠ j} ↦ w k.val) := by
  rfl

/-- Inverse evaluation of `ProbabilityTheory.splitCoordEquiv`. -/
@[simp]
theorem splitCoordEquiv_symm_apply [DecidableEq A] (j : A) (x : ℝ)
    (wRest : {k : A // k ≠ j} → ℝ) :
    (splitCoordEquiv j).symm (x, wRest) = mergeCoord j x wRest := by
  rfl

section FintypeSplit

variable [Fintype A]

/-- Splitting `uniformPiMeasure A` at `j : A` preserves measure into the product. -/
theorem measurePreserving_splitCoord [DecidableEq A] (j : A) :
    MeasurePreserving (splitCoordEquiv j) (uniformPiMeasure A)
      ((TauCeti.Probability.uniformMeasure 0 1).prod (uniformPiMeasure {k : A // k ≠ j})) := by
  let huniq : Unique {k : A // k = j} := ⟨⟨⟨j, rfl⟩⟩, fun ⟨_, hk⟩ ↦ Subtype.ext hk⟩
  have h1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : A ↦ ℝ) (fun k ↦ k = j))
      (uniformPiMeasure A)
      ((@Measure.pi {k : A // k = j} (fun _ ↦ ℝ) (Subtype.fintype fun k ↦ k = j)
          (fun _ ↦ inferInstance) fun _ ↦ TauCeti.Probability.uniformMeasure 0 1).prod
        (uniformPiMeasure {k : A // k ≠ j})) := by
    rw [uniformPiMeasure_def, uniformPiMeasure_def]
    convert measurePreserving_piEquivPiSubtypeProd
      (fun _ : A ↦ TauCeti.Probability.uniformMeasure 0 1) (fun k ↦ k = j)
  have hpi : @MeasurePreserving ({k : A // k = j} → ℝ) ℝ _ _
      (@MeasurableEquiv.funUnique {k : A // k = j} ℝ huniq _)
      (@Measure.pi {k : A // k = j} (fun _ ↦ ℝ) (Subtype.fintype fun k ↦ k = j)
        (fun _ ↦ inferInstance) fun _ ↦ TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure 0 1) := by
    convert @measurePreserving_funUnique ℝ _
      (TauCeti.Probability.uniformMeasure 0 1) {k : A // k = j} huniq
  have heq : (splitCoordEquiv j : (A → ℝ) → ℝ × ({k : A // k ≠ j} → ℝ)) =
      ⇑(MeasurableEquiv.prodCongr (@MeasurableEquiv.funUnique {k : A // k = j} ℝ huniq _)
          (MeasurableEquiv.refl ({k : A // k ≠ j} → ℝ))) ∘
        ⇑(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : A ↦ ℝ) (fun k ↦ k = j)) := by
    funext w; exact Prod.ext rfl rfl
  rw [heq]; exact (hpi.prod (MeasurePreserving.id _)).comp h1

/-- Merging coordinate `j` with `wRest` is measure-preserving into `uniformPiMeasure A`. -/
theorem measurePreserving_mergeCoord [DecidableEq A] (j : A) :
    MeasurePreserving (fun p : ℝ × ({k : A // k ≠ j} → ℝ) ↦ mergeCoord j p.1 p.2)
      ((TauCeti.Probability.uniformMeasure 0 1).prod (uniformPiMeasure {k : A // k ≠ j}))
      (uniformPiMeasure A) := by
  have h := (measurePreserving_splitCoord j).symm
  rw [show ⇑(splitCoordEquiv j).symm =
      fun p : ℝ × ({k : A // k ≠ j} → ℝ) ↦ mergeCoord j p.1 p.2 from
    funext fun p ↦ splitCoordEquiv_symm_apply j p.1 p.2] at h
  exact h

/-- Every coordinate of `uniformPiMeasure A` lies in `(0, 1]` almost surely. -/
theorem ae_uniformPi_mem_Ioc :
    ∀ᵐ w ∂uniformPiMeasure A, ∀ j : A, w j ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [ae_all_iff]; intro j; rw [uniformPiMeasure_def]
  exact (measurePreserving_eval (fun _ : A ↦ TauCeti.Probability.uniformMeasure 0 1)
    j).quasiMeasurePreserving.ae TauCeti.Probability.ae_mem_Ioc_uniformMeasure

/-- A bounded measurable real function on `uniformPiMeasure A` is integrable. -/
theorem integrable_uniformPi_of_bound {f : (A → ℝ) → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ w, ‖f w‖ ≤ C) :
    Integrable f (uniformPiMeasure A) :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- A measurable real function bounded almost surely on `uniformPiMeasure A` is integrable. -/
theorem integrable_uniformPi_of_ae_bound {f : (A → ℝ) → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ᵐ w ∂uniformPiMeasure A, ‖f w‖ ≤ C) :
    Integrable f (uniformPiMeasure A) :=
  Integrable.of_bound hf.aestronglyMeasurable C hC

/-- Single-coordinate Fubini formula for expectations over `uniformPiMeasure A`. -/
theorem integral_uniformPi_split [DecidableEq A] (j : A) {f : (A → ℝ) → ℝ}
    (hf : Integrable f (uniformPiMeasure A)) :
    ∫ w, f w ∂uniformPiMeasure A =
      ∫ wRest, (∫ x in (0 : ℝ)..1, f (mergeCoord j x wRest))
        ∂uniformPiMeasure {k : A // k ≠ j} := by
  have hsym := measurePreserving_mergeCoord j
  have hcomp : Integrable (fun p : ℝ × ({k : A // k ≠ j} → ℝ) ↦ f (mergeCoord j p.1 p.2))
      ((TauCeti.Probability.uniformMeasure 0 1).prod (uniformPiMeasure {k : A // k ≠ j})) :=
    ((measurePreserving_splitCoord j).symm.integrable_comp_emb
      (splitCoordEquiv j).symm.measurableEmbedding).mpr hf
  calc
    ∫ w, f w ∂uniformPiMeasure A
        = ∫ p, f (mergeCoord j p.1 p.2)
            ∂((TauCeti.Probability.uniformMeasure 0 1).prod
              (uniformPiMeasure {k : A // k ≠ j})) := by
          rw [← hsym.map_eq, integral_map hsym.measurable.aemeasurable
            (hsym.map_eq ▸ hf.aestronglyMeasurable)]
    _ = ∫ wRest, (∫ x, f (mergeCoord j x wRest)
            ∂TauCeti.Probability.uniformMeasure 0 1) ∂uniformPiMeasure {k : A // k ≠ j} :=
          integral_prod_symm _ hcomp
    _ = ∫ wRest, (∫ x in (0 : ℝ)..1, f (mergeCoord j x wRest))
            ∂uniformPiMeasure {k : A // k ≠ j} := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun wRest ↦ ?_)
          dsimp only
          rw [TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul]

end FintypeSplit

end UniformPiAndSplit

section AlmostEverywhereDistinct

variable {A : Type*}

/-- Evaluates `∫ x in 0..1, if x < t then Real.exp (x - 1) else 0` for `t ∈ [0, 1]`. -/
theorem integral_exp_sub_one_indicator_Iio {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, (if x < t then Real.exp (x - 1) else 0) =
      Real.exp (t - 1) - (Real.exp 1)⁻¹ := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (x - 1)) :=
    Real.continuous_exp.comp (continuous_id.sub continuous_const)
  have hae : ∀ᵐ x ∂volume, x ≠ t := by rw [ae_iff]; simp
  have hIoc1 : IntervalIntegrable (fun x : ℝ ↦ if x < t then Real.exp (x - 1) else 0)
      volume 0 t := by
    refine (hcont.intervalIntegrable 0 t).congr_ae ?_
    rw [Set.uIoc_of_le ht.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae] with x hx hne
    simp [lt_of_le_of_ne hx.2 hne]
  have hIoc2 : IntervalIntegrable (fun x : ℝ ↦ if x < t then Real.exp (x - 1) else 0)
      volume t 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2]
    exact (integrableOn_zero (μ := volume) (s := Set.Ioc t 1)).congr_fun
      (fun x hx ↦ by simp [not_lt_of_gt hx.1]) measurableSet_Ioc
  have hleft : ∫ x in (0 : ℝ)..t, (if x < t then Real.exp (x - 1) else 0) =
      ∫ x in (0 : ℝ)..t, Real.exp (x - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with x hne hx
    rw [Set.uIoc_of_le ht.1] at hx; simp [lt_of_le_of_ne hx.2 hne]
  have hright : ∫ x in t..1, (if x < t then Real.exp (x - 1) else 0) = 0 := by
    rw [intervalIntegral.integral_of_le ht.2,
      setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ))
        fun x hx ↦ by simp [not_lt_of_gt hx.1]]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals hIoc1 hIoc2, hleft, hright, add_zero,
    intervalIntegral.integral_comp_sub_right Real.exp 1, integral_exp]
  norm_num [Real.exp_neg]

private lemma uniformMeasure_setOf_mul_one_sub_exp_eq_zero {a : ℝ} (ha : 0 < a) (c : ℝ) :
    TauCeti.Probability.uniformMeasure 0 1 {x : ℝ | a * (1 - Real.exp (x - 1)) = c} = 0 := by
  have hsub : {x : ℝ | a * (1 - Real.exp (x - 1)) = c}.Subsingleton := fun x hx y hy ↦ by
    have hxy : a * (1 - Real.exp (x - 1)) = a * (1 - Real.exp (y - 1)) := hx.trans hy.symm
    have he : Real.exp (x - 1) = Real.exp (y - 1) := by nlinarith
    linarith [Real.exp_injective he]
  rcases hsub.eq_empty_or_singleton with hempty | ⟨x₀, hsingle⟩
  · rw [hempty, measure_empty]
  · rw [hsingle, TauCeti.Probability.uniformMeasure_apply]
    simp [measure_mono_null Set.inter_subset_left (measure_singleton x₀)]

/-- Almost-sure single-coordinate distinctness of `c i j * (1 - Real.exp (x - 1))`. -/
theorem ae_uniformMeasure_mul_one_sub_exp_ne {Q : Type*} [Finite Q] [Finite A]
    (j : A) (c : Q → A → ℝ) (hc : ∀ i k, 0 < c i k) (wRest : {k : A // k ≠ j} → ℝ) :
    ∀ᵐ x ∂TauCeti.Probability.uniformMeasure 0 1,
      ∀ i : Q, ∀ k : {k : A // k ≠ j},
        c i j * (1 - Real.exp (x - 1)) ≠ c i k.val * (1 - Real.exp (wRest k - 1)) := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
  change TauCeti.Probability.uniformMeasure 0 1
    {x : ℝ | ¬ c i j * (1 - Real.exp (x - 1)) ≠ c i k.val * (1 - Real.exp (wRest k - 1))} = 0
  simp_rw [not_ne_iff]; exact uniformMeasure_setOf_mul_one_sub_exp_eq_zero (hc i j) _

/-- Under `uniformPiMeasure A`, `c i j * (1 - Real.exp (w j - 1))` are a.s. pairwise distinct. -/
theorem ae_uniformPi_pairwise_pos_mul_one_sub_exp_ne {Q : Type*} [Finite Q] [Fintype A]
    (c : Q → A → ℝ) (hc : ∀ i j, 0 < c i j) :
    ∀ᵐ w ∂uniformPiMeasure A,
      ∀ i : Q, Pairwise fun j k : A ↦
        c i j * (1 - Real.exp (w j - 1)) ≠ c i k * (1 - Real.exp (w k - 1)) := by
  classical
  rw [ae_all_iff]; intro i; rw [ae_iff]
  have hp : {w : A → ℝ | ¬ Pairwise fun j k : A ↦
      c i j * (1 - Real.exp (w j - 1)) ≠ c i k * (1 - Real.exp (w k - 1))} =
      ⋃ (j : A) (k : {k : A // k ≠ j}),
        {w : A → ℝ | c i j * (1 - Real.exp (w j - 1)) =
          c i k.val * (1 - Real.exp (w k.val - 1))} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, Pairwise, ne_eq, not_forall,
      not_not]
    exact ⟨fun ⟨j, k, hne, heq⟩ ↦ ⟨j, k, Ne.symm hne, heq⟩,
      fun ⟨j, k, hne, heq⟩ ↦ ⟨j, k, Ne.symm hne, heq⟩⟩
  rw [hp]
  refine measure_iUnion_null fun j ↦ measure_iUnion_null fun k ↦ ?_
  have hmp := measurePreserving_mergeCoord j
  have hmeas_eq : MeasurableSet
      {w : A → ℝ | c i j * (1 - Real.exp (w j - 1)) =
        c i k.val * (1 - Real.exp (w k.val - 1))} :=
    measurableSet_eq_fun
      (measurable_const.mul
        (measurable_const.sub ((measurable_pi_apply j).sub measurable_const).exp))
      (measurable_const.mul
        (measurable_const.sub ((measurable_pi_apply k.val).sub measurable_const).exp))
  rw [← hmp.map_eq, Measure.map_apply hmp.measurable hmeas_eq,
    Measure.prod_apply_symm (hmeas_eq.preimage hmp.measurable)]
  refine (lintegral_eq_zero_iff'
    (measurable_measure_prodMk_right (hmeas_eq.preimage hmp.measurable)).aemeasurable).mpr
    (Filter.Eventually.of_forall fun wRest ↦ ?_)
  dsimp only
  have hpre : (fun x : ℝ ↦ (x, wRest)) ⁻¹'
      ((fun p : ℝ × ({m : A // m ≠ j} → ℝ) ↦ mergeCoord j p.1 p.2) ⁻¹'
        {w : A → ℝ | c i j * (1 - Real.exp (w j - 1)) =
          c i k.val * (1 - Real.exp (w k.val - 1))}) =
      {x : ℝ | c i j * (1 - Real.exp (x - 1)) = c i k.val * (1 - Real.exp (wRest k - 1))} := by
    ext x; simp [mergeCoord_self, mergeCoord_of_ne k.property]
  rw [hpre]; exact uniformMeasure_setOf_mul_one_sub_exp_eq_zero (hc i j) _

/-- Almost everywhere under `uniformPiMeasure A`, all coordinates `w j` are pairwise distinct. -/
theorem ae_uniformPi_pairwise_ne [Fintype A] :
    ∀ᵐ w ∂uniformPiMeasure A, Pairwise fun j k : A ↦ w j ≠ w k := by
  filter_upwards [ae_uniformPi_pairwise_pos_mul_one_sub_exp_ne
    (Q := Unit) (A := A) (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one)] with w hw j k hne heq
  exact hw () hne (by simp [heq])

/-- Almost everywhere under `uniformPiMeasure A`, `w : A → ℝ` is injective. -/
theorem ae_uniformPi_injective [Fintype A] :
    ∀ᵐ w ∂uniformPiMeasure A, Function.Injective w := by
  filter_upwards [ae_uniformPi_pairwise_ne] with w hw
  exact Function.injective_iff_pairwise_ne.mpr hw

end AlmostEverywhereDistinct

end ProbabilityTheory

namespace Equiv.Perm

section OrderSortPerm

variable {S : Type*} [Fintype S]

/-- Canonical sorting permutation of `S` associated with a real vector `w : S → ℝ`. -/
def orderSortPerm (w : S → ℝ) : Equiv.Perm S :=
  let e := (Fintype.equivFin S).symm
  (e.symm.trans (Tuple.sort fun i ↦ w (e i)).symm).trans e

/-- Definitional unfolding of `Equiv.Perm.orderSortPerm`. -/
theorem orderSortPerm_def (w : S → ℝ) :
    orderSortPerm w =
      let e := (Fintype.equivFin S).symm
      (e.symm.trans (Tuple.sort fun i ↦ w (e i)).symm).trans e := by
  rfl

/-- `orderSortPerm w` preserves strict order along `Fintype.equivFin S` for injective `w`. -/
theorem orderSortPerm_lt_iff_of_injective {w : S → ℝ} (hw : Function.Injective w) (j k : S) :
    ((Fintype.equivFin S) (orderSortPerm w j)).val <
        ((Fintype.equivFin S) (orderSortPerm w k)).val ↔
      w j < w k := by
  let e := (Fintype.equivFin S).symm
  let σ := Tuple.sort (fun i ↦ w (e i))
  let x := σ.symm (Fintype.equivFin S j)
  let y := σ.symm (Fintype.equivFin S k)
  have hj : j = e (σ x) := by simp [x, e]
  have hk : k = e (σ y) := by simp [y, e]
  have hsort := (Tuple.eq_sort_iff (f := fun i ↦ w (e i)) (σ := σ)).mp rfl
  have hxval : (Fintype.equivFin S) (orderSortPerm w j) = x := by
    rw [orderSortPerm_def]; simp [e, σ, x]
  have hyval : (Fintype.equivFin S) (orderSortPerm w k) = y := by
    rw [orderSortPerm_def]; simp [e, σ, y]
  rw [hxval, hyval]
  constructor
  · intro hxy
    have hle : w j ≤ w k := by rw [hj, hk]; exact hsort.1 (Fin.le_of_lt (Fin.mk_lt_mk.mpr hxy))
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hjk : j = k := hw heq
    subst hjk; exact Nat.lt_irrefl _ hxy
  · intro hlt
    by_contra hnot
    have hle : w k ≤ w j := by
      rw [hj, hk]; exact hsort.1 (Fin.not_lt.mp (Fin.mk_lt_mk.not.mpr hnot))
    exact not_lt_of_ge hle hlt

private lemma orderSortPerm_comp_perm_of_injective {w : S → ℝ} (hw : Function.Injective w)
    (σ : Equiv.Perm S) :
    orderSortPerm (w ∘ σ) = orderSortPerm w * σ := by
  let eFin := Fintype.equivFin S
  let α := orderSortPerm (w ∘ σ)
  let β := orderSortPerm w * σ
  let ψ : Equiv.Perm (Fin (Fintype.card S)) := (eFin.symm.trans α.symm).trans (β.trans eFin)
  have hmono : StrictMono ψ := fun i k hik ↦ by
    let a := α.symm (eFin.symm i)
    let b := α.symm (eFin.symm k)
    have ha : eFin (α a) = i := by simp [a]
    have hb : eFin (α b) = k := by simp [b]
    change (eFin (orderSortPerm w (σ a))).val < (eFin (orderSortPerm w (σ b))).val
    rw [orderSortPerm_lt_iff_of_injective hw]
    change (w ∘ σ) a < (w ∘ σ) b
    rw [← orderSortPerm_lt_iff_of_injective (hw.comp σ.injective), ha, hb]
    exact hik
  have hsum : ∑ i : Fin (Fintype.card S), i.val = ∑ i : Fin (Fintype.card S), (ψ i).val :=
    (Equiv.sum_comp ψ (fun i : Fin (Fintype.card S) ↦ i.val)).symm
  have hfix : ∀ i : Fin (Fintype.card S), i.val = (ψ i).val := fun i ↦
    (Finset.sum_eq_sum_iff_of_le (f := fun k : Fin (Fintype.card S) ↦ k.val)
      (g := fun k : Fin (Fintype.card S) ↦ (ψ k).val)
      (fun k _ ↦ hmono.id_le k)).mp hsum i (Finset.mem_univ i)
  ext s
  have hs := hfix (eFin (α s))
  have hψs : ψ (eFin (α s)) = eFin (β s) := by simp [ψ]
  rw [hψs] at hs; exact eFin.injective (Fin.ext hs)

/-- `orderSortPerm` is measurable as a function from `S → ℝ` to `Equiv.Perm S` when `Equiv.Perm S`
carries any measurable space. -/
theorem measurable_orderSortPerm (mPerm : MeasurableSpace (Equiv.Perm S)) :
    @Measurable (S → ℝ) (Equiv.Perm S) _ mPerm (orderSortPerm : (S → ℝ) → Equiv.Perm S) := by
  let _ := mPerm
  refine measurable_to_countable' fun σ ↦ ?_
  let e := (Fintype.equivFin S).symm
  let τ : Equiv.Perm (Fin (Fintype.card S)) := (e.trans σ.symm).trans e.symm
  have hpre : orderSortPerm ⁻¹' {σ} = {w : S → ℝ | Tuple.sort (fun i ↦ w (e i)) = τ} := by
    ext w
    simp only [_root_.Set.mem_preimage, _root_.Set.mem_singleton_iff, _root_.Set.mem_ofPred_eq,
      orderSortPerm_def]
    constructor <;> intro h
    · refine Equiv.ext fun i ↦ e.injective ?_
      have hsym : e ((Tuple.sort fun k ↦ w (e k)) i) = σ.symm (e i) := by
        simpa [e] using congrArg (fun g : Equiv.Perm S ↦ g.symm (e i)) h
      simpa [e, τ] using hsym
    · rw [congrArg Equiv.symm h]; ext s; simp [e, τ]
  rw [hpre]
  have hchar : {w : S → ℝ | Tuple.sort (fun i ↦ w (e i)) = τ} =
      (⋂ i : Fin (Fintype.card S), ⋂ j : Fin (Fintype.card S),
        if i ≤ j then {w : S → ℝ | w (e (τ i)) ≤ w (e (τ j))} else _root_.Set.univ) ∩
      (⋂ i : Fin (Fintype.card S), ⋂ j : Fin (Fintype.card S),
        if i ≤ j ∧ ¬ τ i ≤ τ j then {w : S → ℝ | w (e (τ i)) ≠ w (e (τ j))}
        else _root_.Set.univ) := by
    ext w
    simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_inter_iff, _root_.Set.mem_iInter]
    rw [eq_comm, Tuple.eq_sort_iff (f := fun i ↦ w (e i)) (σ := τ)]
    refine and_congr ?_ ?_
    · refine ⟨fun h i j ↦ ?_, fun h i j hij ↦ by simpa [hij] using h i j⟩
      split_ifs with hij <;> [exact h hij; exact _root_.Set.mem_univ _]
    · refine ⟨fun h i j ↦ ?_, fun h i j hij heq ↦ ?_⟩
      · split_ifs with hij <;> [exact fun heq ↦ hij.2 (h hij.1 heq); exact _root_.Set.mem_univ _]
      · by_contra hnot
        exact (by simpa [hij, hnot] using h i j : w (e (τ i)) ≠ w (e (τ j))) heq
  rw [hchar]
  refine MeasurableSet.inter ?_ ?_ <;>
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_ <;>
    split_ifs
  · exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  · exact MeasurableSet.univ
  · exact (measurableSet_eq_fun (measurable_pi_apply (e (τ i)))
      (measurable_pi_apply (e (τ j)))).compl
  · exact MeasurableSet.univ

/-- Pushing `ProbabilityTheory.uniformPiMeasure S` forward along `orderSortPerm` yields
`ProbabilityTheory.uniformOn Set.univ`. -/
theorem map_orderSortPerm_uniformPiMeasure_eq_uniformOn
    (mPerm : MeasurableSpace (Equiv.Perm S))
    [hm : @MeasurableSingletonClass (Equiv.Perm S) mPerm] :
    @Measure.map (S → ℝ) (Equiv.Perm S) _ mPerm orderSortPerm
        (ProbabilityTheory.uniformPiMeasure S) =
      @ProbabilityTheory.uniformOn (Equiv.Perm S) mPerm _root_.Set.univ := by
  classical
  let _ := mPerm
  let ν : Measure (Equiv.Perm S) := (ProbabilityTheory.uniformPiMeasure S).map orderSortPerm
  have hperm_meas : Measurable (orderSortPerm : (S → ℝ) → Equiv.Perm S) :=
    measurable_orderSortPerm mPerm
  have hinv_right : ∀ σ : Equiv.Perm S, ν.map (· * σ) = ν := by
    intro σ
    have hmp : MeasurePreserving (fun w : S → ℝ ↦ w ∘ σ)
        (ProbabilityTheory.uniformPiMeasure S) (ProbabilityTheory.uniformPiMeasure S) := by
      rw [ProbabilityTheory.uniformPiMeasure_def]
      convert measurePreserving_piCongrLeft
        (fun _ : S ↦ TauCeti.Probability.uniformMeasure 0 1) σ.symm using 1
      ext w s; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hmap_comp : ν.map (· * σ) =
        (ProbabilityTheory.uniformPiMeasure S).map (fun w ↦ orderSortPerm w * σ) := by
      rw [Measure.map_map (measurable_of_countable _) hperm_meas]; rfl
    have hmap_pull : ν =
        (ProbabilityTheory.uniformPiMeasure S).map (fun w ↦ orderSortPerm (w ∘ σ)) := by
      dsimp [ν]; conv_lhs => rw [← hmp.map_eq, Measure.map_map hperm_meas hmp.measurable]
      rfl
    rw [hmap_comp, hmap_pull]
    refine Measure.map_congr ?_
    filter_upwards [ProbabilityTheory.ae_uniformPi_injective] with w hw
    exact (orderSortPerm_comp_perm_of_injective hw σ).symm
  have hconst : ∀ σ : Equiv.Perm S, ν {σ} = ν {1} := by
    intro σ
    have h1 := congrArg (fun μ : Measure (Equiv.Perm S) ↦ μ {σ}) (hinv_right σ)
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton σ)] at h1
    have hpre : (· * σ) ⁻¹' ({σ} : _root_.Set (Equiv.Perm S)) = {1} := by ext τ; simp
    rw [hpre] at h1; exact h1.symm
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hperm_meas MeasurableSet.univ, _root_.Set.preimage_univ,
      measure_univ]⟩
  have hsum : ∑ σ : Equiv.Perm S, ν {σ} = 1 := by
    rw [MeasureTheory.sum_measure_singleton (μ := ν) (s := Finset.univ), Finset.coe_univ]
    exact measure_univ
  have hval : ν {1} = ((Fintype.card S).factorial : ℝ≥0∞)⁻¹ := by
    have hcard : ν {1} * (Fintype.card (Equiv.Perm S) : ℝ≥0∞) = 1 := by
      calc ν {1} * (Fintype.card (Equiv.Perm S) : ℝ≥0∞)
          = ∑ _σ : Equiv.Perm S, ν {1} := by simp [mul_comm]
        _ = ∑ σ : Equiv.Perm S, ν {σ} := Finset.sum_congr rfl fun σ _ ↦ (hconst σ).symm
        _ = 1 := hsum
    rw [Fintype.card_perm] at hcard; exact ENNReal.eq_inv_of_mul_eq_one_left hcard
  ext s _
  let fs : Finset (Equiv.Perm S) := Finset.univ.filter fun σ ↦ σ ∈ s
  have hfs : (fs : _root_.Set (Equiv.Perm S)) = s := by ext σ; simp [fs]
  have hfin : ∑ σ ∈ fs, ν {σ} =
      ∑ σ ∈ fs,
        ProbabilityTheory.uniformOn (_root_.Set.univ : _root_.Set (Equiv.Perm S)) {σ} :=
    Finset.sum_congr rfl fun σ _ ↦ by
      rw [hconst σ, hval, ← Finset.coe_univ (α := Equiv.Perm S),
        Finset.uniformOn_coe_finset_apply_singleton]
      simp [Fintype.card_perm]
  rw [← hfs, ← MeasureTheory.sum_measure_singleton, hfin, MeasureTheory.sum_measure_singleton]

/-- Pushing `ProbabilityTheory.uniformPiMeasure S` forward along `orderSortPerm` yields
`Equiv.Perm.uniformMeasure S`. -/
theorem map_orderSortPerm_uniformPiMeasure
    (mPerm : MeasurableSpace (Equiv.Perm S))
    [hm : @MeasurableSingletonClass (Equiv.Perm S) mPerm] :
    @Measure.map (S → ℝ) (Equiv.Perm S) _ mPerm orderSortPerm
        (ProbabilityTheory.uniformPiMeasure S) =
      @Equiv.Perm.uniformMeasure S mPerm := by
  rw [map_orderSortPerm_uniformPiMeasure_eq_uniformOn mPerm, Equiv.Perm.uniformMeasure_def]

/-- Expectation of any observable of `orderSortPerm w` under `ProbabilityTheory.uniformPiMeasure S`
equals its expectation under `Equiv.Perm.uniformMeasure S`. -/
theorem integral_orderSortPerm_uniformPiMeasure {E : Type*}
    (mPerm : MeasurableSpace (Equiv.Perm S))
    [hm : @MeasurableSingletonClass (Equiv.Perm S) mPerm]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Equiv.Perm S → E) :
    ∫ w, f (orderSortPerm w) ∂ProbabilityTheory.uniformPiMeasure S =
      @MeasureTheory.integral (Equiv.Perm S) E _ _ _
        (@Equiv.Perm.uniformMeasure S mPerm) f := by
  let _ := mPerm
  have hmap : (ProbabilityTheory.uniformPiMeasure S).map orderSortPerm =
      Equiv.Perm.uniformMeasure S := map_orderSortPerm_uniformPiMeasure mPerm
  have hint : Integrable f ((ProbabilityTheory.uniformPiMeasure S).map orderSortPerm) := by
    rw [hmap]; exact Equiv.Perm.integrable_uniformMeasure f
  rw [← hmap,
    integral_map (measurable_orderSortPerm mPerm).aemeasurable hint.aestronglyMeasurable]

end OrderSortPerm

end Equiv.Perm
