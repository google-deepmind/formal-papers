/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.NonconvexEnvelope
public import PaperLib.Optimization.Combinatorial.PseudoBoolean.Basic
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Order.Compact

/-!
# Parametric Concave Closures and Hypercube Interpolation

Foundational theory of finite-point parametric LP concave closures, extreme-point exactness,
Boolean hypercube vertex interpolation, and subset-restricted concave closures:

1. **Finite-point parametric concave closure**: `simplexCombSet`, `concaveClosure`,
   convex-hull feasibility equivalence `nonempty_simplexCombSet_iff`, compactness of the simplex
   fiber `isCompact_simplexCombSet`, LP attainment `exists_attains_concaveClosure`, global
   concavity `concaveOn_concaveClosure`, universal concave-majorant minimality
   `concaveClosure_le_of_concaveOn`, bridge `concaveClosure_eq_neg_convexEnvelopeOf` to
   `Convex.convexEnvelopeOf`, and subfamily monotonicity `concaveClosure_mono_sub`.
2. **Extreme-point uniqueness and exactness**: `simplexCombSet_eq_singleton_of_notMem_convexHull`,
   `concaveClosure_eq_of_notMem_convexHull`, and `concaveClosure_eq_of_mem_extremePoints`.
3. **Boolean hypercube vertices and subset interpolation**: `hypercubeVertex`,
   `multilinearWeight`, `convexHull_range_hypercubeVertex`, `hypercubeVertex_notMem_convexHull_ne`,
   `hypercubeVertex_mem_convexHull_image_iff`, `hypercubeConcaveClosure`,
   `hypercubeConcaveClosure_vertex`, `evalReal_le_hypercubeConcaveClosure`,
   `subsetHypercubeConcaveClosure`, `subsetHypercubeConcaveClosure_vertex`, and
   `subsetHypercubeConcaveClosure_le_hypercubeConcaveClosure`.
4. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` hypercube separation witness and
   three-point non-extreme sharpness counterexample.

## Main declarations

- `Optimization.ConcaveClosure.simplexCombSet`, `Optimization.ConcaveClosure.concaveClosure`,
  `Optimization.ConcaveClosure.nonempty_simplexCombSet_iff`,
  `Optimization.ConcaveClosure.exists_attains_concaveClosure`,
  `Optimization.ConcaveClosure.concaveOn_concaveClosure`,
  `Optimization.ConcaveClosure.concaveClosure_le_of_concaveOn`,
  `Optimization.ConcaveClosure.concaveClosure_eq_neg_convexEnvelopeOf`,
  `Optimization.ConcaveClosure.concaveClosure_mono_sub`.
- `Optimization.ConcaveClosure.simplexCombSet_eq_singleton_of_notMem_convexHull`,
  `Optimization.ConcaveClosure.concaveClosure_eq_of_notMem_convexHull`,
  `Optimization.ConcaveClosure.concaveClosure_eq_of_mem_extremePoints`.
- `Optimization.ConcaveClosure.hypercubeVertex`, `Optimization.ConcaveClosure.multilinearWeight`,
  `Optimization.ConcaveClosure.convexHull_range_hypercubeVertex`,
  `Optimization.ConcaveClosure.hypercubeVertex_mem_convexHull_image_iff`,
  `Optimization.ConcaveClosure.hypercubeConcaveClosure`,
  `Optimization.ConcaveClosure.simplexCombSet_hypercubeVertex_eq_singleton`,
  `Optimization.ConcaveClosure.hypercubeConcaveClosure_vertex`,
  `Optimization.ConcaveClosure.evalReal_le_hypercubeConcaveClosure`,
  `Optimization.ConcaveClosure.subsetHypercubeConcaveClosure`,
  `Optimization.ConcaveClosure.simplexCombSet_subsetHypercube_eq_singleton`,
  `Optimization.ConcaveClosure.subsetHypercubeConcaveClosure_vertex`,
  `Optimization.ConcaveClosure.subsetHypercubeConcaveClosure_le_hypercubeConcaveClosure`.
- `Optimization.ConcaveClosure.submodularTwoBitFn`,
  `Optimization.ConcaveClosure.exists_strict_hypercubeConcaveClosure_fin_two`,
  `Optimization.ConcaveClosure.nonExtreme_concaveClosure_threePoint`,
  `Optimization.ConcaveClosure.exists_nonExtreme_concaveClosure_ne`.

## References

* Ugo Rosolia, Marc Bataillou Almagro, George Iosifidis, Martin Gross, Georgios Paschos,
  *Speed-Aware Network Design: A Parametric Optimization Approach*, arXiv:2506.20216 (2025)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open BigOperators Set

namespace Optimization.ConcaveClosure

/-! ### 1. Finite-Point Parametric Concave Closure -/

section FinitePointConcaveClosure

variable {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]

/-- Barycentric simplex fiber `Δ(v, z)` of nonnegative convex-combination weights on `ι`
reproducing `z : E` from the anchor family `v : ι → E`. -/
def simplexCombSet (v : ι → E) (z : E) : Set (ι → ℝ) :=
  {α | (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ (∑ i, α i • v i = z)}

/-- Definitional unfolding of `Optimization.ConcaveClosure.simplexCombSet`. -/
lemma simplexCombSet_def (v : ι → E) (z : E) :
    simplexCombSet v z = {α | (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ (∑ i, α i • v i = z)} := rfl

/-- Membership characterization for `Optimization.ConcaveClosure.simplexCombSet`. -/
@[simp, grind =]
lemma mem_simplexCombSet_iff {v : ι → E} {z : E} {α : ι → ℝ} :
    α ∈ simplexCombSet v z ↔ (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ (∑ i, α i • v i = z) :=
  Iff.rfl

/-- Finite-point parametric LP concave closure of node values `u : ι → ℝ` anchored at
`v : ι → E`, evaluated at `z : E`. -/
noncomputable def concaveClosure (v : ι → E) (u : ι → ℝ) (z : E) : ℝ :=
  sSup ((fun α : ι → ℝ ↦ ∑ i, α i * u i) '' simplexCombSet v z)

/-- Definitional unfolding of `Optimization.ConcaveClosure.concaveClosure`. -/
lemma concaveClosure_def (v : ι → E) (u : ι → ℝ) (z : E) :
    concaveClosure v u z = sSup ((fun α : ι → ℝ ↦ ∑ i, α i * u i) '' simplexCombSet v z) := rfl

/-- Any feasible convex combination `α ∈ simplexCombSet v z` lower-bounds `concaveClosure v u z`. -/
theorem le_concaveClosure_of_mem (v : ι → E) (u : ι → ℝ) {z : E} {α : ι → ℝ}
    (hα : α ∈ simplexCombSet v z) :
    ∑ i, α i * u i ≤ concaveClosure v u z := by
  classical
  have hbdd : BddAbove ((fun β : ι → ℝ ↦ ∑ i, β i * u i) '' simplexCombSet v z) := by
    refine ⟨∑ i, |u i|, ?_⟩
    rintro _ ⟨β, hβ, rfl⟩
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hβi1 : β i ≤ 1 := by
      have hsingle : β i ≤ ∑ j, β j :=
        Finset.single_le_sum (fun j _ ↦ hβ.1 j) (Finset.mem_univ i)
      linarith [hβ.2.1]
    calc
      β i * u i ≤ β i * |u i| := mul_le_mul_of_nonneg_left (le_abs_self (u i)) (hβ.1 i)
      _ ≤ 1 * |u i| := mul_le_mul_of_nonneg_right hβi1 (abs_nonneg (u i))
      _ = |u i| := one_mul _
  exact le_csSup hbdd ⟨α, hα, rfl⟩

end FinitePointConcaveClosure

section FinitePointAttainment

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

/-- `simplexCombSet v z` is nonempty if and only if `z` belongs to `convexHull ℝ (Set.range v)`. -/
theorem nonempty_simplexCombSet_iff (v : ι → E) (z : E) :
    (simplexCombSet v z).Nonempty ↔ z ∈ convexHull ℝ (Set.range v) := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨α, hα0, hα1, hαz⟩
    refine ⟨Finset.univ, α, fun i _ ↦ hα0 i, hα1, ?_⟩
    simpa [Finset.affineCombination_eq_linear_combination _ _ _ hα1] using hαz
  · rintro ⟨s, w, hw0, hw1, hwz⟩
    refine ⟨fun i ↦ if i ∈ s then w i else 0, fun i ↦ ?_, ?_, ?_⟩
    · by_cases hi : i ∈ s <;> simp [hi, hw0]
    · simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact hw1
    · have hsum : (∑ i : ι, (if i ∈ s then w i else (0 : ℝ)) • v i) =
          ∑ i ∈ s, w i • v i := by
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
        · intro i _ hi; simp [hi]
      rw [hsum]
      simpa [Finset.affineCombination_eq_linear_combination _ _ _ hw1] using hwz

/-- The simplex fiber `simplexCombSet v z` is compact in `ι → ℝ`. -/
theorem isCompact_simplexCombSet (v : ι → E) (z : E) :
    IsCompact (simplexCombSet v z) := by
  let V₀ : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  let _ : FiniteDimensional ℝ V₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let eV : V₀ ≃ₗ[ℝ] (Fin (Module.finrank ℝ V₀) → ℝ) :=
    LinearEquiv.ofFinrankEq V₀ (Fin (Module.finrank ℝ V₀) → ℝ) (Module.finrank_fin_fun ℝ).symm
  let L : (ι → ℝ) → V₀ := fun α ↦
    ∑ i : ι, α i • (⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩ : V₀)
  have hL_cont : Continuous (fun α : ι → ℝ ↦ eV (L α)) := by
    have heq : (fun α : ι → ℝ ↦ eV (L α)) =
        fun α ↦ ∑ i : ι, α i • eV ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩ := by
      ext α j
      simp only [L, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eV.map_smul, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    fun_prop
  have hbox : IsCompact (Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset ?_ fun α hα i _ ↦ ⟨hα.1 i, ?_⟩
  · by_cases hz : z ∈ V₀
    · have hset : simplexCombSet v z =
          (⋂ i : ι, {α : ι → ℝ | 0 ≤ α i}) ∩ {α : ι → ℝ | ∑ i, α i = 1} ∩
            {α : ι → ℝ | eV (L α) = eV ⟨z, hz⟩} := by
        ext α
        simp only [mem_simplexCombSet_iff, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_ofPred_eq, eV.injective.eq_iff, Subtype.ext_iff,
          Submodule.coe_sum, SetLike.val_smul, L]
        tauto
      rw [hset]
      refine ((isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
        ?_).inter ?_
      · exact isClosed_eq (by fun_prop) continuous_const
      · exact isClosed_eq hL_cont continuous_const
    · have hempty : simplexCombSet v z = ∅ := by
        ext α
        simp only [mem_simplexCombSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ _ hsum
        exact hz (hsum ▸ Submodule.sum_smul_mem V₀ _ fun i _ ↦
          Submodule.subset_span (Set.mem_range_self i))
      rw [hempty]
      exact isClosed_empty
  · have hsingle : α i ≤ ∑ j, α j :=
      Finset.single_le_sum (fun j _ ↦ hα.1 j) (Finset.mem_univ i)
    linarith [hα.2.1]

/-- For every `z ∈ convexHull ℝ (Set.range v)`, the parametric LP defining `concaveClosure v u z`
attains its maximum at some `α ∈ simplexCombSet v z`. -/
theorem exists_attains_concaveClosure (v : ι → E) (u : ι → ℝ) {z : E}
    (hz : z ∈ convexHull ℝ (Set.range v)) :
    ∃ α ∈ simplexCombSet v z, concaveClosure v u z = ∑ i, α i * u i := by
  have hne : (simplexCombSet v z).Nonempty := (nonempty_simplexCombSet_iff v z).mpr hz
  have hcont : Continuous (fun α : ι → ℝ ↦ ∑ i, α i * u i) := by fun_prop
  obtain ⟨α, hα, hmax⟩ := (isCompact_simplexCombSet v z).exists_isMaxOn hne hcont.continuousOn
  refine ⟨α, hα, le_antisymm ?_ (le_concaveClosure_of_mem v u hα)⟩
  exact csSup_le (hne.image _) fun _ ⟨β, hβ, heq⟩ ↦ heq ▸ hmax hβ

/-- Universal concave-majorant minimality: any function `h : E → ℝ` that is concave on
`convexHull ℝ (Set.range v)` and satisfies `u i ≤ h (v i)` for all `i` dominates
`concaveClosure v u` on `convexHull ℝ (Set.range v)`. -/
theorem concaveClosure_le_of_concaveOn (v : ι → E) (u : ι → ℝ) {h : E → ℝ}
    (hconc : ConcaveOn ℝ (convexHull ℝ (Set.range v)) h)
    (hle : ∀ i, u i ≤ h (v i)) {z : E} (hz : z ∈ convexHull ℝ (Set.range v)) :
    concaveClosure v u z ≤ h z := by
  obtain ⟨α, hα, heq⟩ := exists_attains_concaveClosure v u hz
  rw [heq, ← hα.2.2]
  calc
    ∑ i, α i * u i ≤ ∑ i, α i * h (v i) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hα.1 i)
    _ ≤ h (∑ i, α i • v i) :=
      ConcaveOn.le_map_sum hconc (fun i _ ↦ hα.1 i) hα.2.1
        (fun i _ ↦ subset_convexHull ℝ _ (Set.mem_range_self i))

/-- `concaveClosure v u` is globally concave on `convexHull ℝ (Set.range v)`. -/
theorem concaveOn_concaveClosure (v : ι → E) (u : ι → ℝ) :
    ConcaveOn ℝ (convexHull ℝ (Set.range v)) (concaveClosure v u) := by
  refine ⟨convex_convexHull ℝ (Set.range v), fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨α, hα, hx_eq⟩ := exists_attains_concaveClosure v u hx
  obtain ⟨β, hβ, hy_eq⟩ := exists_attains_concaveClosure v u hy
  let γ : ι → ℝ := fun i ↦ a * α i + b * β i
  have hγ : γ ∈ simplexCombSet v (a • x + b • y) := by
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hα.1 i)) (mul_nonneg hb (hβ.1 i)), ?_, ?_⟩
    · simp only [γ, Finset.sum_add_distrib, ← Finset.mul_sum, hα.2.1, hβ.2.1, mul_one, hab]
    · simp only [γ, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
        hα.2.2, hβ.2.2]
  have hcomb : a * concaveClosure v u x + b * concaveClosure v u y = ∑ i, γ i * u i := by
    rw [hx_eq, hy_eq]
    simp only [γ, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  simpa only [smul_eq_mul, hcomb] using le_concaveClosure_of_mem v u hγ

/-- Bridge to `Convex.convexEnvelopeOf`: when `u i = g (v i)`, `concaveClosure v u z` equals
`-Convex.convexEnvelopeOf (Set.range v) (-g) z` for every `z ∈ convexHull ℝ (Set.range v)`. -/
theorem concaveClosure_eq_neg_convexEnvelopeOf (v : ι → E) (g : E → ℝ) {z : E}
    (hz : z ∈ convexHull ℝ (Set.range v)) :
    concaveClosure v (fun i ↦ g (v i)) z = -Convex.convexEnvelopeOf (Set.range v) (-g) z := by
  have hbdd : BddBelow ((-g) '' Set.range v) := by
    by_cases hne : (Set.range v).Nonempty
    · obtain ⟨i₀⟩ := Set.range_nonempty_iff_nonempty.mp hne
      refine ⟨Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ (fun i ↦ -g (v i)), ?_⟩
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Finset.inf'_le _ (Finset.mem_univ i)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]
      exact bddBelow_empty
  apply le_antisymm
  · obtain ⟨α, hα, heq⟩ := exists_attains_concaveClosure v (fun i ↦ g (v i)) hz
    rw [heq, le_neg]
    have hle := Convex.convexEnvelopeOf_le_sum_of_convexComb hbdd
      (fun i _ ↦ hα.1 i) hα.2.1 (fun i _ ↦ Set.mem_range_self i)
    rw [hα.2.2] at hle
    simpa [Finset.sum_neg_distrib] using hle
  · rw [neg_le]
    have hminor : Convex.IsConvexMinorantOf (Set.range v) (-g) (fun x ↦ -concaveClosure v
        (fun i ↦ g (v i)) x) := by
      refine ⟨(concaveOn_concaveClosure v (fun i ↦ g (v i))).neg, ?_⟩
      rintro _ ⟨i, rfl⟩
      classical
      let αi : ι → ℝ := fun k ↦ if k = i then 1 else 0
      have hαi : αi ∈ simplexCombSet v (v i) :=
        ⟨fun k ↦ by by_cases hk : k = i <;> simp [αi, hk],
          by simp [αi], by simp [αi]⟩
      have hle := le_concaveClosure_of_mem v (fun k ↦ g (v k)) hαi
      simpa [αi] using neg_le_neg hle
    exact Convex.le_convexEnvelopeOf_of_mem hminor hz

/-- Subfamily monotonicity: if `φ : ι₁ → ι₂` embeds `v₁` into `v₂` (`v₁ = v₂ ∘ φ`) with
`u₁ i ≤ u₂ (φ i)`, then `concaveClosure v₁ u₁ z ≤ concaveClosure v₂ u₂ z` for every
`z ∈ convexHull ℝ (Set.range v₁)`. -/
theorem concaveClosure_mono_sub {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (v₁ : ι₁ → E) (v₂ : ι₂ → E) (u₁ : ι₁ → ℝ) (u₂ : ι₂ → ℝ) (φ : ι₁ → ι₂)
    (hv : ∀ i, v₁ i = v₂ (φ i)) (hu : ∀ i, u₁ i ≤ u₂ (φ i)) {z : E}
    (hz : z ∈ convexHull ℝ (Set.range v₁)) :
    concaveClosure v₁ u₁ z ≤ concaveClosure v₂ u₂ z := by
  classical
  obtain ⟨α, hα, heq⟩ := exists_attains_concaveClosure v₁ u₁ hz
  let β : ι₂ → ℝ := fun k ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ φ i = k), α i
  have hβ : β ∈ simplexCombSet v₂ z := by
    refine ⟨fun k ↦ Finset.sum_nonneg fun i _ ↦ hα.1 i, ?_, ?_⟩
    · exact (Finset.sum_fiberwise (Finset.univ : Finset ι₁) φ α).trans hα.2.1
    · simp only [β, Finset.sum_smul]
      have hcongr : ∀ k : ι₂,
          (∑ i ∈ Finset.univ.filter (fun i ↦ φ i = k), α i • v₂ k) =
            ∑ i ∈ Finset.univ.filter (fun i ↦ φ i = k), α i • v₁ i := fun k ↦
        Finset.sum_congr rfl fun i hi ↦ by rw [hv i, (Finset.mem_filter.mp hi).2]
      simp_rw [hcongr]
      exact (Finset.sum_fiberwise (Finset.univ : Finset ι₁) φ (fun i ↦ α i • v₁ i)).trans hα.2.2
  have hobj : ∑ i, α i * u₁ i ≤ ∑ k, β k * u₂ k := by
    calc
      ∑ i, α i * u₁ i ≤ ∑ i, α i * u₂ (φ i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu i) (hα.1 i)
      _ = ∑ k : ι₂, ∑ i ∈ Finset.univ.filter (fun i ↦ φ i = k), α i * u₂ (φ i) :=
        (Finset.sum_fiberwise Finset.univ φ (fun i ↦ α i * u₂ (φ i))).symm
      _ = ∑ k : ι₂, β k * u₂ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  exact heq ▸ hobj.trans (le_concaveClosure_of_mem v₂ u₂ hβ)

end FinitePointAttainment

/-! ### 2. Extreme-Point Uniqueness and Exactness -/

section ExtremeExactness

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

/-- **Extreme-point simplex uniqueness**: if `v j` does not lie in the convex hull of the
remaining anchor points `{v i | i ≠ j}`, then `Pi.single j 1` is the unique element of
`simplexCombSet v (v j)`. -/
theorem simplexCombSet_eq_singleton_of_notMem_convexHull [DecidableEq ι] (v : ι → E) (j : ι)
    (hj : v j ∉ convexHull ℝ (v '' {i : ι | i ≠ j})) :
    simplexCombSet v (v j) = {Pi.single j 1} := by
  ext α
  rw [Set.mem_singleton_iff]
  constructor
  · intro hα
    by_cases hαj : α j = 1
    · ext i
      by_cases hij : i = j
      · subst hij; simp [hαj]
      · simp only [Pi.single_eq_of_ne hij]
        by_contra hne
        have hpos : 0 < α i := lt_of_le_of_ne (hα.1 i) (Ne.symm hne)
        have hsum_ge : α i + α j ≤ ∑ k, α k := by
          have := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
          have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
          have hle := Finset.single_le_sum (fun k _ ↦ hα.1 k) hi_mem
          linarith
        linarith [hα.2.1]
    · have hαj_le : α j ≤ 1 := by
        have := Finset.single_le_sum (fun k _ ↦ hα.1 k) (Finset.mem_univ j)
        linarith [hα.2.1]
      have hrem_pos : 0 < 1 - α j := sub_pos.mpr (lt_of_le_of_ne hαj_le hαj)
      exfalso
      apply hj
      rw [convexHull_eq]
      let e := Fintype.equivFin ι
      let t : Finset (Fin (Fintype.card ι)) := Finset.univ.erase (e j)
      let w : Fin (Fintype.card ι) → ℝ := fun k ↦ α (e.symm k) / (1 - α j)
      have hsum_t : ∑ k ∈ t, α (e.symm k) = 1 - α j := by
        have heq : ∑ k ∈ t, α (e.symm k) = ∑ i ∈ Finset.univ.erase j, α i := by
          refine Finset.sum_bij (fun k _ ↦ e.symm k) ?_ ?_ ?_ fun _ _ ↦ rfl
          · intro k hk
            exact Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (e.symm_apply_eq.mp h), Finset.mem_univ _⟩
          · intro k₁ _ k₂ _ h
            exact e.symm.injective h
          · intro i hi
            exact ⟨e i, Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_erase.mp hi).1 (e.injective h), Finset.mem_univ _⟩,
              e.symm_apply_apply i⟩
        have hsplit := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
        linarith [hα.2.1]
      refine ⟨Fin (Fintype.card ι), t, w, fun k ↦ v (e.symm k),
        fun k _ ↦ div_nonneg (hα.1 (e.symm k)) hrem_pos.le, ?_, ?_, ?_⟩
      · simp only [w, ← Finset.sum_div, hsum_t, div_self hrem_pos.ne']
      · intro k hk
        exact ⟨e.symm k, fun h ↦ (Finset.mem_erase.mp hk).1 (e.symm_apply_eq.mp h), rfl⟩
      · have hsum_vec : ∑ k ∈ t, α (e.symm k) • v (e.symm k) = (1 - α j) • v j := by
          have heq : (∑ k ∈ t, α (e.symm k) • v (e.symm k)) =
              ∑ i ∈ Finset.univ.erase j, α i • v i := by
            refine Finset.sum_bij (fun k _ ↦ e.symm k) ?_ ?_ ?_ fun _ _ ↦ rfl
            · intro k hk
              exact Finset.mem_erase.mpr
                ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (e.symm_apply_eq.mp h), Finset.mem_univ _⟩
            · intro k₁ _ k₂ _ h
              exact e.symm.injective h
            · intro i hi
              exact ⟨e i, Finset.mem_erase.mpr
                ⟨fun h ↦ (Finset.mem_erase.mp hi).1 (e.injective h), Finset.mem_univ _⟩,
                e.symm_apply_apply i⟩
          have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ α i • v i) (Finset.mem_univ j)
          rw [hα.2.2] at hsplit
          rw [heq, sub_smul, one_smul]
          exact eq_sub_of_add_eq' hsplit
        have hsum_w : ∑ k ∈ t, w k = 1 := by
          simp only [w, ← Finset.sum_div, hsum_t, div_self hrem_pos.ne']
        rw [Finset.centerMass, hsum_w, inv_one, one_smul]
        have hsmul_eq : (∑ k ∈ t, (α (e.symm k) / (1 - α j)) • v (e.symm k)) =
            (1 - α j)⁻¹ • ∑ k ∈ t, α (e.symm k) • v (e.symm k) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_inv_mul, mul_smul]
        rw [show (∑ k ∈ t, w k • v (e.symm k)) =
          ∑ k ∈ t, (α (e.symm k) / (1 - α j)) • v (e.symm k) from rfl,
          hsmul_eq, hsum_vec, smul_smul, inv_mul_cancel₀ hrem_pos.ne', one_smul]
  · rintro rfl
    exact ⟨fun i ↦ by by_cases hij : i = j <;> simp [hij], by simp, by simp⟩

/-- **Extreme-point exactness**: if `v j ∉ convexHull ℝ (v '' {i | i ≠ j})`, then
`concaveClosure v u (v j) = u j`. -/
theorem concaveClosure_eq_of_notMem_convexHull (v : ι → E) (u : ι → ℝ) (j : ι)
    (hj : v j ∉ convexHull ℝ (v '' {i : ι | i ≠ j})) :
    concaveClosure v u (v j) = u j := by
  classical
  rw [concaveClosure_def, simplexCombSet_eq_singleton_of_notMem_convexHull v j hj,
    Set.image_singleton, csSup_singleton]
  simp [Pi.single_apply]

/-- If `v` is injective and `v j` is an extreme point of `convexHull ℝ (Set.range v)`, then
`v j ∉ convexHull ℝ (v '' {i | i ≠ j})` and `concaveClosure v u (v j) = u j`. -/
theorem concaveClosure_eq_of_mem_extremePoints (v : ι → E) (u : ι → ℝ) (j : ι)
    (hinj : Function.Injective v)
    (hext : v j ∈ Set.extremePoints ℝ (convexHull ℝ (Set.range v))) :
    concaveClosure v u (v j) = u j := by
  refine concaveClosure_eq_of_notMem_convexHull v u j fun hmem ↦ ?_
  have hnot :=
    ((convex_convexHull ℝ (Set.range v)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff).mp hext
  refine hnot.2 (convexHull_mono (fun y hy ↦ ?_) hmem)
  rcases hy with ⟨i, hi_ne, rfl⟩
  exact ⟨subset_convexHull ℝ _ (Set.mem_range_self i), fun heq ↦ hi_ne (hinj heq)⟩

end ExtremeExactness

/-! ### 3. Boolean Hypercube Vertices, Multilinear Extension, and Subset Interpolation -/

section Hypercube

variable {O : Type*}

/-- Hypercube vertex in `O → ℝ` associated to a Boolean vector `b : O → Bool`. -/
def hypercubeVertex (b : O → Bool) : O → ℝ := fun o ↦ if b o then 1 else 0

/-- Definitional unfolding of `Optimization.ConcaveClosure.hypercubeVertex`. -/
lemma hypercubeVertex_def (b : O → Bool) :
    hypercubeVertex b = fun o ↦ if b o then 1 else 0 := rfl

/-- Coordinatewise evaluation of `Optimization.ConcaveClosure.hypercubeVertex`. -/
@[simp, grind =]
lemma hypercubeVertex_apply (b : O → Bool) (o : O) :
    hypercubeVertex b o = if b o then 1 else 0 := rfl

/-- Distinct Boolean vectors map to distinct hypercube vertices in `O → ℝ`. -/
theorem hypercubeVertex_injective : Function.Injective (hypercubeVertex (O := O)) := by
  intro b₁ b₂ h
  ext o
  have ho : hypercubeVertex b₁ o = hypercubeVertex b₂ o := congrFun h o
  cases hb1 : b₁ o <;> cases hb2 : b₂ o <;> simp_all

/-- Every hypercube vertex lies in the unit box `[0, 1]^O`. -/
theorem hypercubeVertex_mem_Icc (b : O → Bool) :
    hypercubeVertex b ∈ Set.pi Set.univ fun _ : O ↦ Set.Icc (0 : ℝ) 1 := by
  intro o _
  cases hb : b o <;> simp [hb]

/-- Multilinear product barycentric weight `∏ o, (if b o then z o else 1 - z o)` of `z : O → ℝ`
at hypercube vertex `b : O → Bool`. -/
def multilinearWeight [Fintype O] (z : O → ℝ) (b : O → Bool) : ℝ :=
  ∏ o : O, if b o then z o else 1 - z o

/-- Definitional unfolding of `Optimization.ConcaveClosure.multilinearWeight`. -/
lemma multilinearWeight_def [Fintype O] (z : O → ℝ) (b : O → Bool) :
    multilinearWeight z b = ∏ o : O, if b o then z o else 1 - z o := rfl

/-- Evaluation of `Optimization.ConcaveClosure.multilinearWeight`. -/
@[simp, grind =]
lemma multilinearWeight_apply [Fintype O] (z : O → ℝ) (b : O → Bool) :
    multilinearWeight z b = ∏ o : O, if b o then z o else 1 - z o := rfl

/-- For `z ∈ [0, 1]^O`, every multilinear weight `multilinearWeight z b` is nonnegative. -/
theorem multilinearWeight_nonneg [Fintype O]
    {z : O → ℝ} (hz : z ∈ Set.pi Set.univ fun _ : O ↦ Set.Icc (0 : ℝ) 1) (b : O → Bool) :
    0 ≤ multilinearWeight z b := by
  refine Finset.prod_nonneg fun o _ ↦ ?_
  have ho := hz o (Set.mem_univ o)
  cases hb : b o
  · simp [sub_nonneg.mpr ho.2]
  · simp [ho.1]

/-- The multilinear weights `multilinearWeight z b` sum to `1` over all `b : O → Bool`. -/
theorem sum_multilinearWeight_eq_one [Fintype O] [DecidableEq O] (z : O → ℝ) :
    ∑ b : O → Bool, multilinearWeight z b = 1 := by
  let g : O → Bool → ℝ := fun o bit ↦ if bit then z o else 1 - z o
  have hprod : (∑ b : O → Bool, multilinearWeight z b) =
      ∏ o : O, (g o true + g o false) := by
    have h1 : (∑ b : O → Bool, multilinearWeight z b) = ∑ b : O → Bool, ∏ o : O, g o (b o) :=
      Finset.sum_congr rfl fun b _ ↦ rfl
    rw [h1, ← Fintype.prod_sum g]
    simp_rw [Fintype.sum_bool]
  rw [hprod]
  refine Finset.prod_eq_one fun o _ ↦ ?_
  simp [g]

/-- For every `z : O → ℝ`, the weighted barycenter `∑ b, multilinearWeight z b • hypercubeVertex b`
reproduces `z`. -/
theorem sum_multilinearWeight_smul_hypercubeVertex [Fintype O] [DecidableEq O] (z : O → ℝ) :
    (∑ b : O → Bool, multilinearWeight z b • hypercubeVertex b) = z := by
  ext o₀
  rw [Finset.sum_apply]
  let g : O → Bool → ℝ := fun o bit ↦
    (if bit then z o else 1 - z o) * (if o = o₀ then (if bit then 1 else 0) else 1)
  have hterm : ∀ b : O → Bool,
      (multilinearWeight z b • hypercubeVertex b) o₀ = ∏ o : O, g o (b o) := fun b ↦ by
    rw [Pi.smul_apply, smul_eq_mul, multilinearWeight_apply, hypercubeVertex_apply]
    have h1 : (if b o₀ then (1 : ℝ) else 0) =
        ∏ o : O, if o = o₀ then (if b o then 1 else 0) else 1 := by
      rw [Finset.prod_eq_single o₀]
      · simp
      · intro o _ ho
        simp [ho]
      · intro ho₀
        exact False.elim (ho₀ (Finset.mem_univ o₀))
    rw [h1, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum g, Finset.prod_eq_single o₀]
  · simp [g]
  · intro o _ ho
    simp [g, ho]
  · intro ho₀
    exact False.elim (ho₀ (Finset.mem_univ o₀))

/-- For any `z ∈ [0, 1]^O`, `multilinearWeight z` belongs to `simplexCombSet hypercubeVertex z`. -/
theorem multilinearWeight_mem_simplexCombSet [Fintype O] [DecidableEq O]
    {z : O → ℝ} (hz : z ∈ Set.pi Set.univ fun _ : O ↦ Set.Icc (0 : ℝ) 1) :
    multilinearWeight z ∈ simplexCombSet (hypercubeVertex (O := O)) z :=
  ⟨multilinearWeight_nonneg hz, sum_multilinearWeight_eq_one z,
    sum_multilinearWeight_smul_hypercubeVertex z⟩

/-- The convex hull of all hypercube vertices `{hypercubeVertex b | b : O → Bool}` equals the
unit hypercube `[0, 1]^O`. -/
theorem convexHull_range_hypercubeVertex [Finite O] :
    convexHull ℝ (Set.range (hypercubeVertex (O := O))) =
      Set.pi Set.univ fun _ : O ↦ Set.Icc (0 : ℝ) 1 := by
  let _ : Fintype O := Fintype.ofFinite O
  classical
  refine Subset.antisymm (convexHull_min ?_ (convex_pi fun _ _ ↦ convex_Icc 0 1)) fun z hz ↦ ?_
  · rintro _ ⟨b, rfl⟩
    exact hypercubeVertex_mem_Icc b
  · exact (nonempty_simplexCombSet_iff (hypercubeVertex (O := O)) z).mp
      ⟨multilinearWeight z, multilinearWeight_mem_simplexCombSet hz⟩

/-- Every hypercube vertex `hypercubeVertex b` is separated from the convex hull of the remaining
hypercube vertices. -/
theorem hypercubeVertex_notMem_convexHull_ne (b : O → Bool) :
    hypercubeVertex b ∉ convexHull ℝ (hypercubeVertex '' {b' : O → Bool | b' ≠ b}) := by
  classical
  intro hmem
  rw [convexHull_eq] at hmem
  obtain ⟨κ, s, w, p, hw0, hw1, hps, hp_eq⟩ := hmem
  let s' := s.filter (fun k ↦ 0 < w k)
  have hsum' : ∑ k ∈ s', w k = 1 := by
    have h0 : ∑ k ∈ s.filter (fun k ↦ ¬ 0 < w k), w k = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hk).2) (hw0 k (Finset.mem_filter.mp hk).1)
    linarith [Finset.sum_filter_add_sum_filter_not s (fun k ↦ 0 < w k) w]
  have hne' : s'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum'
    linarith
  obtain ⟨k₀, hk₀⟩ := hne'
  obtain ⟨b₀, hb₀_ne, hb₀_eq⟩ := hps k₀ (Finset.mem_filter.mp hk₀).1
  have hex : ∃ o : O, b₀ o ≠ b o := by
    by_contra hall
    push Not at hall
    exact hb₀_ne (funext hall)
  obtain ⟨o, ho⟩ := hex
  have hcoord : (∑ k ∈ s', w k • p k) o = hypercubeVertex b o := by
    have hsub_eq : (∑ k ∈ s', w k • p k) = hypercubeVertex b := by
      rw [← hp_eq]
      simp only [Finset.centerMass, hw1, inv_one, one_smul]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      by_cases hwk : 0 < w k
      · simp [hwk]
      · have h0 : w k = 0 := le_antisymm (not_lt.mp hwk) (hw0 k hk)
        simp [h0]
    exact congrFun hsub_eq o
  rw [Finset.sum_apply] at hcoord
  have hwk₀ : 0 < w k₀ := (Finset.mem_filter.mp hk₀).2
  have hp_box : ∀ k ∈ s', 0 ≤ p k o ∧ p k o ≤ 1 := fun k hk ↦ by
    obtain ⟨b', _, hb'⟩ := hps k (Finset.mem_filter.mp hk).1
    rw [← hb']
    exact hypercubeVertex_mem_Icc b' o (Set.mem_univ o)
  cases hbo : b o
  · have hb₀o : b₀ o = true := by cases h : b₀ o <;> simp_all
    have hpos_term : 0 < (w k₀ • p k₀) o := by
      rw [Pi.smul_apply, smul_eq_mul, ← hb₀_eq, hypercubeVertex_apply, hb₀o]
      simpa using hwk₀
    have hle_sum : (w k₀ • p k₀) o ≤ ∑ k ∈ s', (w k • p k) o :=
      Finset.single_le_sum (fun k hk ↦ mul_nonneg (hw0 k (Finset.mem_filter.mp hk).1)
        (hp_box k hk).1) hk₀
    have hvb : hypercubeVertex b o = 0 := by simp [hbo]
    linarith
  · have hb₀o : b₀ o = false := by cases h : b₀ o <;> simp_all
    have hlt_term : (w k₀ • p k₀) o < w k₀ * 1 := by
      rw [Pi.smul_apply, smul_eq_mul, ← hb₀_eq, hypercubeVertex_apply, hb₀o]
      simpa using hwk₀
    have hle_rest : ∑ k ∈ s'.erase k₀, (w k • p k) o ≤ ∑ k ∈ s'.erase k₀, w k * 1 :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (hp_box k (Finset.mem_erase.mp hk).2).2 (hw0 k (Finset.mem_filter.mp
          (Finset.mem_erase.mp hk).2).1)
    have hsum_split := Finset.add_sum_erase s' (fun k ↦ (w k • p k) o) hk₀
    have hw_split := Finset.add_sum_erase s' w hk₀
    have hvb : hypercubeVertex b o = 1 := by simp [hbo]
    simp only [mul_one] at hlt_term hle_rest
    linarith

/-- Full hypercube concave closure of `f : (O → Bool) → ℝ` on `O → ℝ`. -/
noncomputable def hypercubeConcaveClosure [Fintype O] [DecidableEq O]
    (f : (O → Bool) → ℝ) (z : O → ℝ) : ℝ :=
  concaveClosure (hypercubeVertex (O := O)) f z

/-- Definitional unfolding of `Optimization.ConcaveClosure.hypercubeConcaveClosure`. -/
lemma hypercubeConcaveClosure_def [Fintype O] [DecidableEq O]
    (f : (O → Bool) → ℝ) (z : O → ℝ) :
    hypercubeConcaveClosure f z = concaveClosure (hypercubeVertex (O := O)) f z := rfl

/-- `hypercubeConcaveClosure f` is globally concave on `[0, 1]^O`. -/
theorem concaveOn_hypercubeConcaveClosure [Fintype O] [DecidableEq O] (f : (O → Bool) → ℝ) :
    ConcaveOn ℝ (Set.pi Set.univ fun _ : O ↦ Set.Icc (0 : ℝ) 1) (hypercubeConcaveClosure f) := by
  rw [← convexHull_range_hypercubeVertex]
  exact concaveOn_concaveClosure (hypercubeVertex (O := O)) f

/-- At every hypercube vertex `hypercubeVertex b`, `Pi.single b 1` is the unique element of
`simplexCombSet hypercubeVertex (hypercubeVertex b)`. -/
theorem simplexCombSet_hypercubeVertex_eq_singleton [Fintype O] [DecidableEq O]
    (b : O → Bool) :
    simplexCombSet (hypercubeVertex (O := O)) (hypercubeVertex b) = {Pi.single b 1} :=
  simplexCombSet_eq_singleton_of_notMem_convexHull (hypercubeVertex (O := O)) b
    (hypercubeVertex_notMem_convexHull_ne b)

/-- At every hypercube vertex `hypercubeVertex b`, `hypercubeConcaveClosure f` recovers `f b`. -/
@[simp]
theorem hypercubeConcaveClosure_vertex [Fintype O] [DecidableEq O]
    (f : (O → Bool) → ℝ) (b : O → Bool) :
    hypercubeConcaveClosure f (hypercubeVertex b) = f b := by
  rw [hypercubeConcaveClosure_def]
  exact concaveClosure_eq_of_notMem_convexHull (hypercubeVertex (O := O)) f b
    (hypercubeVertex_notMem_convexHull_ne b)

/-- Bridge between multilinear product weights and `PaperLib.Optimization.PseudoBoolean.evalReal`:
for any `f : (O → Bool) → ℝ`, `∑ b, multilinearWeight z b * f b` equals
`PaperLib.Optimization.PseudoBoolean.evalReal` applied to
`PaperLib.Optimization.PseudoBoolean.mobiusCoeff f` and `z`. -/
theorem sum_multilinearWeight_mul_eq_evalReal [Fintype O] [DecidableEq O]
    (f : (O → Bool) → ℝ) (z : O → ℝ) :
    ∑ b : O → Bool, multilinearWeight z b * f b =
      PaperLib.Optimization.PseudoBoolean.evalReal
        (PaperLib.Optimization.PseudoBoolean.mobiusCoeff f) z := by
  let c := PaperLib.Optimization.PseudoBoolean.mobiusCoeff f
  have hfc : ∀ b : O → Bool, f b = PaperLib.Optimization.PseudoBoolean.evalCube c b := fun b ↦ by
    rw [PaperLib.Optimization.PseudoBoolean.evalCube_mobiusCoeff]
  have heval_ind : ∀ b : O → Bool,
      PaperLib.Optimization.PseudoBoolean.evalCube c b =
        PaperLib.Optimization.PseudoBoolean.evalReal c (hypercubeVertex b) := fun b ↦ by
    change PaperLib.Optimization.PseudoBoolean.evalCube c b =
      PaperLib.Optimization.PseudoBoolean.evalReal c (fun o ↦ if b o then 1 else 0)
    exact (PaperLib.Optimization.PseudoBoolean.evalReal_boolIndicator c b).symm
  simp_rw [hfc, heval_ind, PaperLib.Optimization.PseudoBoolean.evalReal_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hcomm : (∑ b : O → Bool,
      multilinearWeight z b * (c α * ∏ i ∈ BooleanFunction.boolSupport α, hypercubeVertex b i)) =
      c α * ∑ b : O → Bool,
        multilinearWeight z b * ∏ i ∈ BooleanFunction.boolSupport α, hypercubeVertex b i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hcomm]
  congr 1
  set A := BooleanFunction.boolSupport α
  let g : O → Bool → ℝ := fun o bit ↦
    (if bit then z o else 1 - z o) * (if o ∈ A then (if bit then 1 else 0) else 1)
  have hterm : ∀ b : O → Bool,
      multilinearWeight z b * (∏ i ∈ A, hypercubeVertex b i) = ∏ o : O, g o (b o) := fun b ↦ by
    have hprodA : (∏ i ∈ A, hypercubeVertex b i) =
        ∏ o : O, if o ∈ A then hypercubeVertex b o else 1 := by
      rw [← Finset.prod_filter]
      congr 1
      ext o
      simp
    rw [multilinearWeight_apply, hprodA, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun o _ ↦ ?_
    by_cases ho : o ∈ A <;> simp [g, ho]
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hprod_split : (∏ o : O, ∑ bit : Bool, g o bit) =
      ∏ o ∈ A, ∑ bit : Bool, g o bit := by
    rw [← Finset.prod_subset (Finset.subset_univ A)]
    intro o _ ho
    rw [Fintype.sum_bool]
    simp [g, ho]
  rw [hprod_split]
  refine Finset.prod_congr rfl fun o ho ↦ ?_
  rw [Fintype.sum_bool]
  simp [g, ho]

/-- For any `f : (O → Bool) → ℝ` and `z ∈ [0, 1]^O`, the multilinear extension
`PaperLib.Optimization.PseudoBoolean.evalReal` of
`PaperLib.Optimization.PseudoBoolean.mobiusCoeff f` at `z` lower-bounds
`hypercubeConcaveClosure f z`. -/
theorem evalReal_le_hypercubeConcaveClosure [Fintype O] [DecidableEq O] (f : (O → Bool) → ℝ)
    {z : O → ℝ} (hz : z ∈ Set.pi Set.univ fun _ : O ↦ Set.Icc (0 : ℝ) 1) :
    PaperLib.Optimization.PseudoBoolean.evalReal
        (PaperLib.Optimization.PseudoBoolean.mobiusCoeff f) z ≤
      hypercubeConcaveClosure f z := by
  rw [← sum_multilinearWeight_mul_eq_evalReal, hypercubeConcaveClosure_def]
  exact le_concaveClosure_of_mem (hypercubeVertex (O := O)) f
    (multilinearWeight_mem_simplexCombSet hz)

/-- Subset-restricted hypercube concave closure over a finite subset `S : Finset (O → Bool)`. -/
noncomputable def subsetHypercubeConcaveClosure (S : Finset (O → Bool))
    (f : (O → Bool) → ℝ) (z : O → ℝ) : ℝ :=
  concaveClosure (fun b : S ↦ hypercubeVertex b.val) (fun b : S ↦ f b.val) z

/-- Definitional unfolding of `Optimization.ConcaveClosure.subsetHypercubeConcaveClosure`. -/
lemma subsetHypercubeConcaveClosure_def (S : Finset (O → Bool))
    (f : (O → Bool) → ℝ) (z : O → ℝ) :
    subsetHypercubeConcaveClosure S f z =
      concaveClosure (fun b : S ↦ hypercubeVertex b.val) (fun b : S ↦ f b.val) z := rfl

/-- `subsetHypercubeConcaveClosure S f` is concave on the convex hull of `hypercubeVertex '' S`. -/
theorem concaveOn_subsetHypercubeConcaveClosure (S : Finset (O → Bool))
    (f : (O → Bool) → ℝ) :
    ConcaveOn ℝ (convexHull ℝ ((hypercubeVertex (O := O)) '' (S : Set (O → Bool))))
      (subsetHypercubeConcaveClosure S f) := by
  have hrange : Set.range (fun b : S ↦ hypercubeVertex b.val) =
      (hypercubeVertex (O := O)) '' (S : Set (O → Bool)) := by
    ext x
    simp
  rw [← hrange]
  exact concaveOn_concaveClosure (fun b : S ↦ hypercubeVertex b.val) (fun b : S ↦ f b.val)

/-- At every sampled Boolean point `b ∈ S`, `Pi.single ⟨b, hb⟩ 1` is the unique element of
`simplexCombSet (fun x : ↥S ↦ hypercubeVertex x.1) (hypercubeVertex b)`. -/
theorem simplexCombSet_subsetHypercube_eq_singleton [Fintype O]
    {S : Finset (O → Bool)} {b : O → Bool} (hb : b ∈ S) :
    simplexCombSet (fun x : S ↦ hypercubeVertex x.val) (hypercubeVertex b) =
      {Pi.single ⟨b, hb⟩ 1} := by
  let j : S := ⟨b, hb⟩
  refine simplexCombSet_eq_singleton_of_notMem_convexHull (fun x : S ↦ hypercubeVertex x.val) j
    fun hmem ↦ hypercubeVertex_notMem_convexHull_ne b ?_
  refine convexHull_mono (fun y hy ↦ ?_) hmem
  rcases hy with ⟨x, hx_ne, rfl⟩
  exact ⟨x.val, fun heq ↦ hx_ne (Subtype.ext heq), rfl⟩

/-- At every sampled Boolean point `b ∈ S`, `subsetHypercubeConcaveClosure S f` recovers `f b`. -/
theorem subsetHypercubeConcaveClosure_vertex {S : Finset (O → Bool)}
    (f : (O → Bool) → ℝ) {b : O → Bool} (hb : b ∈ S) :
    subsetHypercubeConcaveClosure S f (hypercubeVertex b) = f b := by
  let j : S := ⟨b, hb⟩
  refine concaveClosure_eq_of_notMem_convexHull (fun x : S ↦ hypercubeVertex x.val)
    (fun x : S ↦ f x.val) j fun hmem ↦ hypercubeVertex_notMem_convexHull_ne b ?_
  refine convexHull_mono (fun y hy ↦ ?_) hmem
  rcases hy with ⟨x, hx_ne, rfl⟩
  exact ⟨x.val, fun heq ↦ hx_ne (Subtype.ext heq), rfl⟩

/-- A hypercube vertex `hypercubeVertex b` lies in `convexHull ℝ (hypercubeVertex '' S)` if and
only if `b ∈ S`. -/
theorem hypercubeVertex_mem_convexHull_image_iff (S : Finset (O → Bool))
    (b : O → Bool) :
    hypercubeVertex b ∈ convexHull ℝ ((hypercubeVertex (O := O)) '' (S : Set (O → Bool))) ↔
      b ∈ S := by
  refine ⟨fun hmem ↦ ?_, fun hb ↦ subset_convexHull ℝ _ ⟨b, hb, rfl⟩⟩
  by_contra hb
  apply hypercubeVertex_notMem_convexHull_ne b
  refine convexHull_mono (fun y hy ↦ ?_) hmem
  rcases hy with ⟨b', hb', rfl⟩
  exact ⟨b', fun heq ↦ hb (heq ▸ hb'), rfl⟩

/-- **Subset domination**: on `convexHull ℝ (hypercubeVertex '' S)`, the subset concave closure
`subsetHypercubeConcaveClosure S f` never exceeds `hypercubeConcaveClosure f`. -/
theorem subsetHypercubeConcaveClosure_le_hypercubeConcaveClosure [Fintype O] [DecidableEq O]
    (S : Finset (O → Bool)) (f : (O → Bool) → ℝ) {z : O → ℝ}
    (hz : z ∈ convexHull ℝ ((hypercubeVertex (O := O)) '' (S : Set (O → Bool)))) :
    subsetHypercubeConcaveClosure S f z ≤ hypercubeConcaveClosure f z := by
  have hrange : Set.range (fun b : S ↦ hypercubeVertex b.val) =
      (hypercubeVertex (O := O)) '' (S : Set (O → Bool)) := by
    ext x
    simp
  rw [← hrange] at hz
  exact concaveClosure_mono_sub (fun b : S ↦ hypercubeVertex b.val) (hypercubeVertex (O := O))
    (fun b : S ↦ f b.val) f Subtype.val (fun _ ↦ rfl) (fun _ ↦ le_rfl) hz

end Hypercube

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Submodular pseudo-Boolean function on `Fin 2 → Bool` taking values `0, 3, 2, 4`. -/
def submodularTwoBitFn (b : Fin 2 → Bool) : ℝ :=
  match b 0, b 1 with
  | false, false => 0
  | true, false => 3
  | false, true => 2
  | true, true => 4

private lemma sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    (∑ b : Fin 2 → Bool, f b) =
      f (fun _ ↦ false) + f (fun i ↦ decide (i = 0)) +
        f (fun i ↦ decide (i = 1)) + f (fun _ ↦ true) := by
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
      {(fun _ ↦ false), (fun i ↦ decide (i = 0)),
        (fun i ↦ decide (i = 1)), (fun _ ↦ true)} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- **Positive witness**: on `{0, 1}^2`, `hypercubeConcaveClosure submodularTwoBitFn` equals
`submodularTwoBitFn` at all four vertices while satisfying `evalReal = 9 / 4`,
`5 / 2 ≤ hypercubeConcaveClosure`, and `evalReal < hypercubeConcaveClosure` at `(1/2, 1/2)`. -/
theorem exists_strict_hypercubeConcaveClosure_fin_two :
    (∀ b : Fin 2 → Bool,
      hypercubeConcaveClosure submodularTwoBitFn (hypercubeVertex b) =
        submodularTwoBitFn b) ∧
    PaperLib.Optimization.PseudoBoolean.evalReal
        (PaperLib.Optimization.PseudoBoolean.mobiusCoeff submodularTwoBitFn)
        (fun _ ↦ 1 / 2) = 9 / 4 ∧
    (5 / 2 : ℝ) ≤ hypercubeConcaveClosure submodularTwoBitFn (fun _ ↦ 1 / 2) ∧
    PaperLib.Optimization.PseudoBoolean.evalReal
        (PaperLib.Optimization.PseudoBoolean.mobiusCoeff submodularTwoBitFn)
        (fun _ ↦ 1 / 2) <
      hypercubeConcaveClosure submodularTwoBitFn (fun _ ↦ 1 / 2) := by
  let z : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have heval : PaperLib.Optimization.PseudoBoolean.evalReal
      (PaperLib.Optimization.PseudoBoolean.mobiusCoeff submodularTwoBitFn) z = 9 / 4 := by
    rw [← sum_multilinearWeight_mul_eq_evalReal, sum_fin2_bool]
    simp [z, multilinearWeight_apply, submodularTwoBitFn]
    norm_num
  let α₀ : (Fin 2 → Bool) → ℝ := fun b ↦
    match b 0, b 1 with
    | true, false => 1 / 2
    | false, true => 1 / 2
    | _, _ => 0
  have hα₀ : α₀ ∈ simplexCombSet (hypercubeVertex (O := Fin 2)) z := by
    refine ⟨fun b ↦ ?_, ?_, ?_⟩
    · cases hb0 : b 0 <;> cases hb1 : b 1 <;> simp [α₀, hb0, hb1]
    · rw [sum_fin2_bool]
      simp [α₀]
      norm_num
    · ext i
      fin_cases i
      · rw [Finset.sum_apply, sum_fin2_bool]
        simp [α₀, z]
      · rw [Finset.sum_apply, sum_fin2_bool]
        simp [α₀, z]
  have hobj : ∑ b : Fin 2 → Bool, α₀ b * submodularTwoBitFn b = 5 / 2 := by
    rw [sum_fin2_bool]
    simp [α₀, submodularTwoBitFn]
    norm_num
  have hge : (5 / 2 : ℝ) ≤ hypercubeConcaveClosure submodularTwoBitFn z := by
    rw [hypercubeConcaveClosure_def]
    exact hobj ▸ le_concaveClosure_of_mem (hypercubeVertex (O := Fin 2)) submodularTwoBitFn hα₀
  exact ⟨fun b ↦ hypercubeConcaveClosure_vertex submodularTwoBitFn b, heval, hge, by linarith⟩

/-- **Explicit three-point sharpness witness**: for `v = (0, 1/2, 1)` and `u = (0, 10, 60)` on
`Fin 3`, the interior point `v 1 = 1/2` lies in `convexHull ℝ (v '' {i | i ≠ 1})` and satisfies
`30 ≤ concaveClosure v u (v 1)` and `concaveClosure v u (v 1) ≠ u 1` (`u 1 = 10`). -/
theorem nonExtreme_concaveClosure_threePoint :
    let v : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let u : Fin 3 → ℝ := ![0, 10, 60]
    v 1 ∈ convexHull ℝ (v '' {i : Fin 3 | i ≠ 1}) ∧
      (30 : ℝ) ≤ concaveClosure v u (v 1) ∧
      u 1 = 10 ∧
      concaveClosure v u (v 1) ≠ u 1 := by
  intro v u
  have hmem : v 1 ∈ convexHull ℝ (v '' {i : Fin 3 | i ≠ 1}) := by
    rw [convexHull_eq]
    refine ⟨Fin 2, Finset.univ, fun _ ↦ 1 / 2, ![0, 1], fun _ _ ↦ by norm_num, by norm_num,
      fun i _ ↦ ?_, ?_⟩
    · fin_cases i
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
    · simp [v, Finset.centerMass, Fin.sum_univ_two]
  let α : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
  have hα : α ∈ simplexCombSet v (v 1) := by
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> simp [α]
    · simp [α, Fin.sum_univ_three]
      norm_num
    · simp [α, v, Fin.sum_univ_three]
  have hge : (30 : ℝ) ≤ concaveClosure v u (v 1) := by
    have hobj : ∑ i : Fin 3, α i * u i = 30 := by
      simp [α, u, Fin.sum_univ_three]; norm_num
    exact hobj ▸ le_concaveClosure_of_mem v u hα
  have hu1 : u 1 = 10 := by simp [u]
  exact ⟨hmem, hge, hu1, by linarith⟩

/-- **Sharpness witness**: when an anchor point lies in the convex hull of the remaining anchor
points, `concaveClosure v u` need not recover its prescribed node value. -/
theorem exists_nonExtreme_concaveClosure_ne :
    ∃ (v : Fin 3 → ℝ) (u : Fin 3 → ℝ),
      v 1 ∈ convexHull ℝ (v '' {i : Fin 3 | i ≠ 1}) ∧
      concaveClosure v u (v 1) ≠ u 1 := by
  obtain ⟨hmem, _, _, hne⟩ := nonExtreme_concaveClosure_threePoint
  exact ⟨![0, 1 / 2, 1], ![0, 10, 60], hmem, hne⟩

end Witnesses

end Optimization.ConcaveClosure
