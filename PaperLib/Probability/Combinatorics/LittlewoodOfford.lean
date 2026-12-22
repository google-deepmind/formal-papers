module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Data.Nat.Choose.Central
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Uniform Boolean Cube Measure and the Littlewood–Offord Lemma

This module constructs the uniform probability measure `ProbabilityTheory.uniformBoolCubeMeasure`
on the discrete Boolean hypercube $\iota \to \mathrm{Bool}$ for any finite index type $\iota$,
and proves the classical Littlewood–Offord anti-concentration inequality via Sperner's theorem.

## Main declarations

- `ProbabilityTheory.uniformBoolCubeMeasure`,
  `ProbabilityTheory.uniformBoolCubeMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureUniformBoolCubeMeasure`,
  `ProbabilityTheory.uniformBoolCubeMeasure_singleton`,
  `ProbabilityTheory.uniformBoolCubeMeasure_real_singleton`,
  `ProbabilityTheory.uniformBoolCubeMeasure_finset`,
  `ProbabilityTheory.uniformBoolCubeMeasure_real_finset`,
  `ProbabilityTheory.uniformBoolCubeMeasure_apply`,
  `ProbabilityTheory.uniformBoolCubeMeasure_real_apply`,
  `ProbabilityTheory.iIndepFun_eval_uniformBoolCubeMeasure`,
  `ProbabilityTheory.measurePreserving_eval_uniformBoolCubeMeasure`,
  `ProbabilityTheory.uniformBoolCubeMeasure_eval_singleton`,
  `ProbabilityTheory.uniformBoolCubeMeasure_real_eval_singleton`,
  `ProbabilityTheory.integrable_uniformBoolCubeMeasure`,
  `ProbabilityTheory.integral_uniformBoolCubeMeasure`,
  `ProbabilityTheory.integral_ite_eval_uniformBoolCubeMeasure`: uniform product measure on
  $\iota \to \mathrm{Bool}$ with exact counting formulas, coordinate independence, and Bochner
  averages.
- `ProbabilityTheory.ncard_boolCube_sum_eq_le_choose`: Sperner counting bound on the number of
  vertices $x \in \mathrm{Bool}^\iota$ solving $\sum_j x_j v_j = a$ over any linearly ordered
  additive commutative group.
- `ProbabilityTheory.sqrt_support_add_one_mul_ncard_boolCube_sum_eq_le`,
  `ProbabilityTheory.sqrt_support_mul_ncard_boolCube_sum_eq_le`,
  `ProbabilityTheory.littlewood_offord_real_le_inv_sqrt_add_one`,
  `ProbabilityTheory.littlewood_offord_real_le`: Littlewood–Offord anti-concentration bounds for
  real linear forms on the Boolean hypercube.
- `ProbabilityTheory.littlewood_offord_fin2_witness`,
  `ProbabilityTheory.littlewood_offord_zero_sharpness_witness`: concrete `[Nontrivial]` positive
  and hypothesis-sharpness witnesses on `Fin 2`.

## References

* I. A. Alexeev, A. A. Khartov, *Spectral representations of characteristic functions of
  discrete probability laws*, arXiv:2101.06038 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal Finset

section UniformBoolCube

/-- The uniform probability measure on the Boolean hypercube $\iota \to \mathrm{Bool}$ for a
finite index type $\iota$, defined as the finite product of uniform measures on $\mathrm{Bool}$. -/
noncomputable def uniformBoolCubeMeasure (ι : Type*) [Fintype ι] : Measure (ι → Bool) :=
  Measure.pi fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)

/-- Definitional unfolding of `ProbabilityTheory.uniformBoolCubeMeasure`. -/
theorem uniformBoolCubeMeasure_def (ι : Type*) [Fintype ι] :
    uniformBoolCubeMeasure ι =
      Measure.pi fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool) :=
  rfl

/-- `ProbabilityTheory.uniformBoolCubeMeasure ι` is a probability measure on `ι → Bool`. -/
instance instIsProbabilityMeasureUniformBoolCubeMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (uniformBoolCubeMeasure ι) := by
  rw [uniformBoolCubeMeasure_def]
  infer_instance

/-- Every vertex of the Boolean hypercube `ι → Bool` has mass `(2 ^ Fintype.card ι)⁻¹`. -/
@[simp, grind =]
theorem uniformBoolCubeMeasure_singleton {ι : Type*} [Fintype ι] (x : ι → Bool) :
    uniformBoolCubeMeasure ι {x} = (2 ^ Fintype.card ι : ℝ≥0∞)⁻¹ := by
  rw [uniformBoolCubeMeasure_def, Measure.pi_singleton]
  simp [Finset.card_univ, ENNReal.inv_pow]

/-- Every vertex of `ι → Bool` has real probability `(2 ^ Fintype.card ι : ℝ)⁻¹`. -/
@[simp, grind =]
theorem uniformBoolCubeMeasure_real_singleton {ι : Type*} [Fintype ι] (x : ι → Bool) :
    (uniformBoolCubeMeasure ι).real {x} = (2 ^ Fintype.card ι : ℝ)⁻¹ := by
  simp [measureReal_def, ENNReal.toReal_inv]

/-- The `ℝ≥0∞`-mass of a finite set `S : Finset (ι → Bool)` under `uniformBoolCubeMeasure ι` is
`#S / 2 ^ Fintype.card ι`. -/
theorem uniformBoolCubeMeasure_finset {ι : Type*} [Fintype ι] (S : Finset (ι → Bool)) :
    uniformBoolCubeMeasure ι (S : Set (ι → Bool)) = (S.card : ℝ≥0∞) / 2 ^ Fintype.card ι := by
  have hsum : (S : Set (ι → Bool)) = ⋃ x ∈ S, ({x} : Set (ι → Bool)) := by
    ext x; simp
  rw [hsum, measure_biUnion_finset (fun x _ y _ hxy ↦ by simp [hxy]) (fun _ _ ↦ .of_discrete)]
  simp [div_eq_mul_inv]

/-- The real probability of `S : Finset (ι → Bool)` under `uniformBoolCubeMeasure ι` is
`#S / 2 ^ Fintype.card ι`. -/
theorem uniformBoolCubeMeasure_real_finset {ι : Type*} [Fintype ι] (S : Finset (ι → Bool)) :
    (uniformBoolCubeMeasure ι).real (S : Set (ι → Bool)) = (S.card : ℝ) / 2 ^ Fintype.card ι := by
  rw [measureReal_def, uniformBoolCubeMeasure_finset, ENNReal.toReal_div]
  simp

/-- The `ℝ≥0∞`-mass of any subset `S : Set (ι → Bool)` under `uniformBoolCubeMeasure ι` is
`S.ncard / 2 ^ Fintype.card ι`. -/
theorem uniformBoolCubeMeasure_apply {ι : Type*} [Fintype ι] (S : Set (ι → Bool)) :
    uniformBoolCubeMeasure ι S = (S.ncard : ℝ≥0∞) / 2 ^ Fintype.card ι := by
  have hfin : S.Finite := Set.toFinite S
  rw [← hfin.coe_toFinset, uniformBoolCubeMeasure_finset, Set.ncard_coe_finset]

/-- The real probability of any subset `S : Set (ι → Bool)` under `uniformBoolCubeMeasure ι` is
`S.ncard / 2 ^ Fintype.card ι`. -/
theorem uniformBoolCubeMeasure_real_apply {ι : Type*} [Fintype ι] (S : Set (ι → Bool)) :
    (uniformBoolCubeMeasure ι).real S = (S.ncard : ℝ) / 2 ^ Fintype.card ι := by
  rw [measureReal_def, uniformBoolCubeMeasure_apply, ENNReal.toReal_div]
  simp

/-- The coordinate projections `x ↦ x i` on `ι → Bool` are mutually independent under
`uniformBoolCubeMeasure ι`. -/
theorem iIndepFun_eval_uniformBoolCubeMeasure (ι : Type*) [Fintype ι] :
    iIndepFun (fun (i : ι) (x : ι → Bool) ↦ x i) (uniformBoolCubeMeasure ι) := by
  rw [uniformBoolCubeMeasure_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Each coordinate evaluation `x ↦ x i` is measure-preserving from `uniformBoolCubeMeasure ι`
to `Measure.uniformOfFinset Finset.univ`. -/
theorem measurePreserving_eval_uniformBoolCubeMeasure {ι : Type*} [Fintype ι] (i : ι) :
    MeasurePreserving (fun x : ι → Bool ↦ x i) (uniformBoolCubeMeasure ι)
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
  measurePreserving_eval _ i

/-- Each single-coordinate event `{x | x i = b}` has probability `2⁻¹` under
`uniformBoolCubeMeasure ι`. -/
@[simp]
theorem uniformBoolCubeMeasure_eval_singleton {ι : Type*} [Fintype ι] (i : ι) (b : Bool) :
    uniformBoolCubeMeasure ι {x | x i = b} = 2⁻¹ := by
  have heq : {x : ι → Bool | x i = b} = (fun x : ι → Bool ↦ x i) ⁻¹' {b} := rfl
  rw [heq, (measurePreserving_eval_uniformBoolCubeMeasure i).measure_preimage
    (MeasurableSet.singleton b).nullMeasurableSet]
  simp

/-- Each single-coordinate event `{x | x i = b}` has real probability `2⁻¹` under
`uniformBoolCubeMeasure ι`. -/
@[simp]
theorem uniformBoolCubeMeasure_real_eval_singleton {ι : Type*} [Fintype ι] (i : ι) (b : Bool) :
    (uniformBoolCubeMeasure ι).real {x | x i = b} = 2⁻¹ := by
  simp [measureReal_def]

/-- Every function on `ι → Bool` is integrable with respect to `uniformBoolCubeMeasure ι`. -/
theorem integrable_uniformBoolCubeMeasure {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (f : (ι → Bool) → E) : Integrable f (uniformBoolCubeMeasure ι) :=
  Integrable.of_finite

/-- Integration against `uniformBoolCubeMeasure ι` is the uniform average over `ι → Bool`. -/
theorem integral_uniformBoolCubeMeasure {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : (ι → Bool) → E) :
    ∫ x, f x ∂uniformBoolCubeMeasure ι = ((2 : ℝ) ^ Fintype.card ι)⁻¹ • ∑ x, f x := by
  rw [integral_fintype (integrable_uniformBoolCubeMeasure f)]
  simp [Finset.smul_sum]

/-- Expectation of a single-coordinate binary function `x ↦ if x i then a else b` under
`uniformBoolCubeMeasure ι`. -/
theorem integral_ite_eval_uniformBoolCubeMeasure {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (i : ι) (a b : E) :
    ∫ x, (if x i then a else b) ∂uniformBoolCubeMeasure ι = (2 : ℝ)⁻¹ • (a + b) := by
  have hm : AEMeasurable (fun x : ι → Bool ↦ x i) (uniformBoolCubeMeasure ι) :=
    (measurable_pi_apply i).aemeasurable
  have hasm : AEStronglyMeasurable (fun t : Bool ↦ if t then a else b)
      ((uniformBoolCubeMeasure ι).map (fun x : ι → Bool ↦ x i)) := .of_discrete
  rw [← integral_map hm hasm,
    (measurePreserving_eval_uniformBoolCubeMeasure i).map_eq,
    integral_fintype Integrable.of_finite]
  simp [measureReal_def, smul_add]

end UniformBoolCube

section LittlewoodOfford

private lemma sum_bool_sub_of_subset {ι G : Type*} [Fintype ι] [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] {v : ι → G} {S : Finset ι}
    (hvS : ∀ j, j ∈ S ↔ v j ≠ 0) {x₁ x₂ : ι → Bool}
    (hsub : Finset.univ.filter (fun j : S ↦ if 0 < v j.val then x₁ j.val else !x₁ j.val) ⊂
      Finset.univ.filter (fun j : S ↦ if 0 < v j.val then x₂ j.val else !x₂ j.val)) :
    (0 : G) < (∑ j, if x₂ j then v j else 0) - ∑ j, if x₁ j then v j else 0 := by
  classical
  let A := Finset.univ.filter (fun j : S ↦ if 0 < v j.val then x₁ j.val else !x₁ j.val)
  let B := Finset.univ.filter (fun j : S ↦ if 0 < v j.val then x₂ j.val else !x₂ j.val)
  change A ⊂ B at hsub
  have hdiff : (∑ j, if x₂ j then v j else 0) - (∑ j, if x₁ j then v j else 0) =
      ∑ j : S, ((if x₂ j.val then v j.val else 0) - (if x₁ j.val then v j.val else 0)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have hzero : ∑ j ∈ Finset.univ.filter (· ∉ S),
        ((if x₂ j then v j else 0) - (if x₁ j then v j else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hv0 : v j = 0 := by simpa [hvS] using (Finset.mem_filter.mp hj).2
      simp [hv0]
    rw [hzero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort S]
  rw [hdiff]
  have hterm : ∀ j : S,
      (if x₂ j.val then v j.val else 0) - (if x₁ j.val then v j.val else 0) =
        if j ∈ B \ A then |v j.val| else 0 := by
    intro j
    have hvne : v j.val ≠ 0 := (hvS j.val).mp j.property
    have hjAB : j ∈ A → j ∈ B := fun h ↦ hsub.subset h
    by_cases hpos : 0 < v j.val
    · have hjA : j ∈ A ↔ x₁ j.val = true := by simp [A, hpos]
      have hjB : j ∈ B ↔ x₂ j.val = true := by simp [B, hpos]
      cases hx₁ : x₁ j.val <;> cases hx₂ : x₂ j.val
      · simp [hjA, hjB, hx₁, hx₂]
      · simp [hjA, hjB, hx₁, hx₂, abs_of_pos hpos]
      · exfalso; exact absurd (hjAB (hjA.mpr hx₁)) (by simp [hjB, hx₂])
      · simp [hjA, hjB, hx₁, hx₂]
    · have hneg : v j.val < 0 := lt_of_le_of_ne (not_lt.mp hpos) hvne
      have hjA : j ∈ A ↔ x₁ j.val = false := by simp [A, hpos]
      have hjB : j ∈ B ↔ x₂ j.val = false := by simp [B, hpos]
      cases hx₁ : x₁ j.val <;> cases hx₂ : x₂ j.val
      · simp [hjA, hjB, hx₁, hx₂]
      · exfalso; exact absurd (hjAB (hjA.mpr hx₁)) (by simp [hjB, hx₂])
      · simp [hjA, hjB, hx₁, hx₂, abs_of_neg hneg]
      · simp [hjA, hjB, hx₁, hx₂]
  simp_rw [hterm, ← Finset.sum_filter]
  obtain ⟨j₀, hj₀B, hj₀A⟩ := (Finset.ssubset_iff_of_subset hsub.subset).mp hsub
  have hne : (B \ A).Nonempty := ⟨j₀, Finset.mem_sdiff.mpr ⟨hj₀B, hj₀A⟩⟩
  have hfilter : Finset.univ.filter (· ∈ B \ A) = B \ A := by ext j; simp
  rw [hfilter]
  exact Finset.sum_pos (fun j _ ↦ abs_pos.mpr ((hvS j.val).mp j.property)) hne

/-- Counting Littlewood–Offord bound via Sperner's theorem: for any `v : ι → G` into a linearly
ordered additive commutative group and any `a : G`, the number of vertices `x : ι → Bool` with
`∑ j, (if x j then v j else 0) = a` is at most
`2 ^ (Fintype.card ι - m) * m.choose (m / 2)`, where `m = (Function.support v).ncard`. -/
theorem ncard_boolCube_sum_eq_le_choose {ι G : Type*} [Fintype ι] [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] (v : ι → G) (a : G) :
    {x : ι → Bool | (∑ j, if x j then v j else 0) = a}.ncard ≤
      2 ^ (Fintype.card ι - (Function.support v).ncard) *
        (Function.support v).ncard.choose ((Function.support v).ncard / 2) := by
  classical
  let S : Finset ι := Finset.univ.filter (fun j ↦ v j ≠ 0)
  have hvS : ∀ j, j ∈ S ↔ v j ≠ 0 := fun j ↦ by simp [S]
  have hScard : S.card = (Function.support v).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext j
    simp [S, Function.mem_support]
  let T : Finset (ι → Bool) := Finset.univ.filter (fun x ↦ (∑ j, if x j then v j else 0) = a)
  have hTcard : {x : ι → Bool | (∑ j, if x j then v j else 0) = a}.ncard = T.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [T]
  rw [hTcard, ← hScard]
  let outside : (ι → Bool) → ({j : ι // j ∉ S} → Bool) := fun x j ↦ x j.val
  let toSubset : (ι → Bool) → Finset S :=
    fun x ↦ Finset.univ.filter (fun j : S ↦ if 0 < v j.val then x j.val else !x j.val)
  have hfiber : ∀ y : {j : ι // j ∉ S} → Bool,
      (T.filter (fun x ↦ outside x = y)).card ≤ S.card.choose (S.card / 2) := by
    intro y
    let Ty := T.filter (fun x ↦ outside x = y)
    have hinj : Set.InjOn toSubset (Ty : Set (ι → Bool)) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      ext j
      by_cases hj : j ∈ S
      · have hjmem := Finset.ext_iff.mp hEq ⟨j, hj⟩
        simp only [toSubset, Finset.mem_filter, Finset.mem_univ, true_and] at hjmem
        split_ifs at hjmem with hpos
        · cases hx₁ : x₁ j <;> cases hx₂ : x₂ j <;> simp_all
        · exact Bool.not_inj (by simpa using hjmem)
      · have hy₁ : outside x₁ = y := (Finset.mem_filter.mp hx₁).2
        have hy₂ : outside x₂ = y := (Finset.mem_filter.mp hx₂).2
        exact congrFun (hy₁.trans hy₂.symm) ⟨j, hj⟩
    have hanti :
        IsAntichain (· ⊆ ·) ((Ty.image toSubset : Finset (Finset S)) : Set (Finset S)) := by
      intro A hA B hB hne hAB
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        T, Ty] at hA hB
      obtain ⟨x₁, ⟨⟨_, hx₁sum⟩, _⟩, rfl⟩ := hA
      obtain ⟨x₂, ⟨⟨_, hx₂sum⟩, _⟩, rfl⟩ := hB
      have hpos := sum_bool_sub_of_subset hvS (lt_of_le_of_ne hAB hne)
      rw [hx₁sum, hx₂sum, sub_self] at hpos
      exact lt_irrefl 0 hpos
    rw [← Finset.card_image_of_injOn hinj]
    simpa [Fintype.card_coe] using hanti.sperner
  calc T.card
    _ = ∑ y : {j : ι // j ∉ S} → Bool, (T.filter (fun x ↦ outside x = y)).card := by
      rw [← Finset.card_eq_sum_card_fiberwise (fun x _ ↦ Finset.mem_univ (outside x))]
    _ ≤ ∑ _ : {j : ι // j ∉ S} → Bool, S.card.choose (S.card / 2) :=
      Finset.sum_le_sum fun y _ ↦ hfiber y
    _ = 2 ^ (Fintype.card ι - S.card) * S.card.choose (S.card / 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, smul_eq_mul]
      have hcard_compl : Fintype.card {j : ι // j ∉ S} = Fintype.card ι - S.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      rw [hcard_compl]

/-- Unconditional Littlewood–Offord counting inequality in `ℝ` with the sharper factor
`√(|supp(v)| + 1)`. -/
theorem sqrt_support_add_one_mul_ncard_boolCube_sum_eq_le {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (a : ℝ) :
    Real.sqrt ((Function.support v).ncard + 1) *
        ({x : ι → Bool | (∑ j, if x j then v j else 0) = a}.ncard : ℝ) ≤
      2 ^ Fintype.card ι := by
  let m : ℕ := (Function.support v).ncard
  have hm_le : m ≤ Fintype.card ι := by
    simpa [m, Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ (Function.support v))
  have hcount : ({x : ι → Bool | (∑ j, if x j then v j else 0) = a}.ncard : ℝ) ≤
      2 ^ (Fintype.card ι - m) * (m.choose (m / 2) : ℝ) := by
    exact_mod_cast ncard_boolCube_sum_eq_le_choose v a
  have hbinom : (m.choose (m / 2) : ℝ) * Real.sqrt (m + 1) ≤ 2 ^ m :=
    Nat.choose_middle_mul_sqrt_le_two_pow m
  calc Real.sqrt ((m : ℝ) + 1) *
        ({x : ι → Bool | (∑ j, if x j then v j else 0) = a}.ncard : ℝ)
    _ ≤ Real.sqrt ((m : ℝ) + 1) * (2 ^ (Fintype.card ι - m) * (m.choose (m / 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcount (Real.sqrt_nonneg _)
    _ = 2 ^ (Fintype.card ι - m) * ((m.choose (m / 2) : ℝ) * Real.sqrt (m + 1)) := by ring
    _ ≤ 2 ^ (Fintype.card ι - m) * 2 ^ m :=
      mul_le_mul_of_nonneg_left hbinom (by positivity)
    _ = 2 ^ Fintype.card ι := by
      rw [← pow_add, Nat.sub_add_cancel hm_le]

/-- Unconditional Littlewood–Offord counting inequality in `ℝ` with factor `√|supp(v)|`. -/
theorem sqrt_support_mul_ncard_boolCube_sum_eq_le {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (a : ℝ) :
    Real.sqrt (Function.support v).ncard *
        ({x : ι → Bool | (∑ j, if x j then v j else 0) = a}.ncard : ℝ) ≤
      2 ^ Fintype.card ι := by
  have hsqrt : Real.sqrt (Function.support v).ncard ≤
      Real.sqrt ((Function.support v).ncard + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  exact (mul_le_mul_of_nonneg_right hsqrt (Nat.cast_nonneg _)).trans
    (sqrt_support_add_one_mul_ncard_boolCube_sum_eq_le v a)

/-- Unconditional Littlewood–Offord anti-concentration inequality with denominator
`√(|supp(v)| + 1)`. -/
theorem littlewood_offord_real_le_inv_sqrt_add_one {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (a : ℝ) :
    (uniformBoolCubeMeasure ι).real {x | (∑ j, if x j then v j else 0) = a} ≤
      1 / Real.sqrt ((Function.support v).ncard + 1) := by
  rw [uniformBoolCubeMeasure_real_apply, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa [one_mul, mul_comm] using sqrt_support_add_one_mul_ncard_boolCube_sum_eq_le v a

/-- **Littlewood–Offord Lemma**: for every nonzero vector `v : ι → ℝ` and every `a : ℝ`, under the
uniform probability measure on `ι → Bool`,
`P(∑ j, x_j v_j = a) ≤ 1 / √|supp(v)|`. -/
theorem littlewood_offord_real_le {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) (a : ℝ) :
    (uniformBoolCubeMeasure ι).real {x | (∑ j, if x j then v j else 0) = a} ≤
      1 / Real.sqrt (Function.support v).ncard := by
  have hsupp_ne : (Function.support v).Nonempty := Function.support_nonempty_iff.mpr hv
  have hsupp_pos : 0 < (Function.support v).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr hsupp_ne
  have hsqrt_pos : 0 < Real.sqrt (Function.support v).ncard :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hsupp_pos)
  rw [uniformBoolCubeMeasure_real_apply, div_le_div_iff₀ (by positivity) hsqrt_pos]
  simpa [one_mul, mul_comm] using sqrt_support_mul_ncard_boolCube_sum_eq_le v a

end LittlewoodOfford

section Witnesses

/-- Concrete `[Nontrivial]` positive witness on `Fin 2`: for `v = ![1, 1]` and `a = 1`, the
uniform Boolean cube probability of `∑ j, (if x j then v j else 0) = 1` is `1 / 2 ≤ 1 / √2`. -/
theorem littlewood_offord_fin2_witness :
    let v : Fin 2 → ℝ := ![1, 1]
    v ≠ 0 ∧ (Function.support v).ncard = 2 ∧
      (uniformBoolCubeMeasure (Fin 2)).real {x | (∑ j, if x j then v j else 0) = 1} = 1 / 2 ∧
      (uniformBoolCubeMeasure (Fin 2)).real {x | (∑ j, if x j then v j else 0) = 1} ≤
        1 / Real.sqrt (Function.support v).ncard := by
  intro v
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [v] at h0
  have hsupp : Function.support v = Set.univ := by
    ext j
    fin_cases j <;> simp [v]
  have hncard : (Function.support v).ncard = 2 := by
    simp [hsupp]
  have hevent : {x : Fin 2 → Bool | (∑ j, if x j then v j else 0) = 1} =
      ({![true, false], ![false, true]} : Set (Fin 2 → Bool)) := by
    ext x
    simp only [Fin.sum_univ_two, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    cases hx0 : x 0 <;> cases hx1 : x 1
    · constructor
      · intro h; simp [v] at h
      · rintro (h | h) <;> have h0 := congrFun h 0 <;> simp_all
    · constructor
      · intro _; right; ext j; fin_cases j <;> simp [hx0, hx1]
      · intro _; simp [v]
    · constructor
      · intro _; left; ext j; fin_cases j <;> simp [hx0, hx1]
      · intro _; simp [v]
    · constructor
      · intro h; simp [v] at h
      · rintro (h | h) <;> have h0 := congrFun h 0 <;> simp_all
  have hprob :
      (uniformBoolCubeMeasure (Fin 2)).real {x | (∑ j, if x j then v j else 0) = 1} = 1 / 2 := by
    have hne : (![true, false] : Fin 2 → Bool) ≠ ![false, true] := by
      intro h; have h0 := congrFun h 0; simp at h0
    have hfin : ({![true, false], ![false, true]} : Set (Fin 2 → Bool)) =
        ({![true, false], ![false, true]} : Finset (Fin 2 → Bool)) := by
      simp
    rw [hevent, hfin, uniformBoolCubeMeasure_real_finset, Finset.card_pair hne]
    norm_num
  refine ⟨hv, hncard, hprob, ?_⟩
  exact littlewood_offord_real_le hv 1

/-- Sharpness witness showing that `v ≠ 0` cannot be omitted from `littlewood_offord_real_le`:
on the nontrivial index type `Fin 2`, `v = 0` gives event probability `1`, whereas
`1 / √|supp(0)| = 1 / √0 = 0 < 1`. -/
theorem littlewood_offord_zero_sharpness_witness :
    (uniformBoolCubeMeasure (Fin 2)).real
        {x : Fin 2 → Bool | (∑ j, if x j then (0 : ℝ) else 0) = 0} = 1 ∧
      1 / Real.sqrt (Function.support (0 : Fin 2 → ℝ)).ncard = 0 := by
  have hevent : {x : Fin 2 → Bool | (∑ j, if x j then (0 : ℝ) else 0) = 0} = Set.univ := by
    ext x; simp
  rw [hevent]
  simp [measureReal_def]

end Witnesses

end ProbabilityTheory
