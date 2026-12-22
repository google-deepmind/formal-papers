/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.AlexanderDuality
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.Algebra.Homology.ShortComplex.LeftHomology
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.DirectedUnion
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.Straightening
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
import TauCeti.Analysis.Calculus.Sard.LowDimension

/-!
# Smooth Avoidance, General-Position Cones, and Neighborhood Cohomology Vanishing

This file establishes the real-differentiable avoidance and cohomological vanishing results needed
for the Vassiliev / Nori–Green connectivity proof:

1. `AlgebraicGeometry.CoveredByDiff Z m`: `Z ⊆ E` is covered by countably many images of subsets
   of `Fin m → ℝ` under differentiable maps.
2. Measure-zero bound (`CoveredByDiff.measure_zero_pi`) via low-dimensional Sard
   (`DifferentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank`), yielding density of `Zᶜ`.
3. Codimension-2 path-connectedness (`pathConnectedSpace_compl_of_coveredByDiff`): if
   `CoveredByDiff Z m` and `m + 2 ≤ dim_ℝ E`, then `E \ Z` is path-connected via a generic
   two-segment path.
4. Complement singular homology vanishing (`isZero_singularHomology_compl_of_coveredByDiff`) and
   relative singular homology vanishing (`isZero_relHomology_of_coveredByDiff`): for closed `Z`
   with `CoveredByDiff Z m` and `m + q < dim_ℝ E`, `H_q(E, E \ Z; ℚ) = 0`, proved via small
   chains subordinate to open convex balls in `E \ Z`, affine straightening, filtered colimits of
   finite-vertex affine subcomplexes, skeleton surjectivity on `H_p`, and generic-vertex cones.
5. Alexander duality vanishing for `closedCompactify` and compact subsets.

## Main declarations

* `AlgebraicGeometry.CoveredByDiff`, `AlgebraicGeometry.CoveredByDiff.measure_zero_pi`,
  `AlgebraicGeometry.CoveredByDiff.exists_notMem_of_isOpen`,
  `AlgebraicGeometry.CoveredByDiff.nonempty_compl`,
  `AlgebraicGeometry.CoveredByDiff.dense_compl`:
  countable differentiable covers, closure properties, Sard measure-zero bound, and dense
  complements.
* `AlgebraicGeometry.exists_coveredByDiff_real`,
  `AlgebraicGeometry.not_coveredByDiff_univ_real`:
  non-vacuity and non-tautology witnesses for `CoveredByDiff` on the nontrivial real line `ℝ`.
* `AlgebraicGeometry.pathConnectedSpace_compl_of_coveredByDiff`:
  codimension-2 complement path-connectedness.
* `AlgebraicGeometry.isZero_singularHomology_compl_of_coveredByDiff`,
  `AlgebraicGeometry.isZero_relHomology_of_coveredByDiff`,
  `AlgebraicGeometry.isZero_nbhdCohomology_closedCompactify_of_coveredByDiff`,
  `AlgebraicGeometry.isZero_nbhdCohomology_isCompact_of_coveredByDiff`:
  complement and relative singular homology vanishing and Alexander duality consequences.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Topology AlgebraicTopology MeasureTheory Convexity
open scoped Simplicial

namespace AlgebraicGeometry

/-! ### Section 1: Countable differentiable covers and measure zero -/

section CoveredByDiff

/-- A subset `Z` of a real normed space `E` is covered by countably many images of subsets of
`Fin m → ℝ` under maps differentiable on those subsets. -/
def CoveredByDiff {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : Set E) (m : ℕ) : Prop :=
  ∃ (s : ℕ → Set (Fin m → ℝ)) (f : ℕ → (Fin m → ℝ) → E),
    (∀ i, DifferentiableOn ℝ (f i) (s i)) ∧ Z ⊆ ⋃ i, f i '' s i

/-- The empty set is covered by differentiable images of any dimension `m`. -/
@[simp]
lemma coveredByDiff_empty (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :
    CoveredByDiff (∅ : Set E) m :=
  ⟨fun _ ↦ ∅, fun _ _ ↦ 0, fun _ ↦ differentiableOn_empty, Set.empty_subset _⟩

/-- Every singleton is covered by differentiable images of any dimension `m`. -/
@[simp]
lemma coveredByDiff_singleton {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (m : ℕ) : CoveredByDiff ({x} : Set E) m :=
  ⟨fun _ ↦ Set.univ, fun _ _ ↦ x, fun _ ↦ differentiableOn_const x, fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy
    exact Set.mem_iUnion.2 ⟨0, 0, Set.mem_univ _, hy.symm⟩⟩

/-- `CoveredByDiff` is downward-closed under set inclusion. -/
lemma CoveredByDiff.mono {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z₁ Z₂ : Set E} {m : ℕ} (h : Z₁ ⊆ Z₂) (h₂ : CoveredByDiff Z₂ m) : CoveredByDiff Z₁ m := by
  obtain ⟨s, f, hf, hsub⟩ := h₂
  exact ⟨s, f, hf, h.trans hsub⟩

/-- `CoveredByDiff` is monotone in the covering dimension `m`. -/
lemma CoveredByDiff.mono_dim {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (h : CoveredByDiff Z m₁) : CoveredByDiff Z m₂ := by
  obtain ⟨s, f, hf, hsub⟩ := h
  let π : (Fin m₂ → ℝ) →L[ℝ] (Fin m₁ → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v j ↦ v ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  refine ⟨fun i ↦ π ⁻¹' s i, fun i x ↦ f i (π x),
    fun i ↦ (hf i).comp π.differentiable.differentiableOn (Set.mapsTo_preimage _ _), ?_⟩
  refine hsub.trans (Set.iUnion_mono fun i ↦ ?_)
  rintro _ ⟨u, hu, rfl⟩
  let u' : Fin m₂ → ℝ := fun k ↦ if hk : k.val < m₁ then u ⟨k.val, hk⟩ else 0
  have hπu' : π u' = u := by
    ext j
    simp [π, u', j.isLt]
  exact ⟨u', by simpa [hπu'] using hu, by simp [hπu']⟩

/-- Countable unions of sets satisfying `CoveredByDiff _ m` satisfy `CoveredByDiff _ m`. -/
lemma CoveredByDiff.iUnion {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Countable ι] {Z : ι → Set E} {m : ℕ}
    (h : ∀ i, CoveredByDiff (Z i) m) : CoveredByDiff (⋃ i, Z i) m := by
  rcases isEmpty_or_nonempty ι with hE | hne
  · rw [Set.iUnion_of_empty]
    exact coveredByDiff_empty E m
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    choose s f hf hsub using h
    let p := Nat.unpair
    refine ⟨fun k ↦ s (e (p k).1) (p k).2, fun k ↦ f (e (p k).1) (p k).2,
      fun k ↦ hf (e (p k).1) (p k).2, ?_⟩
    rintro x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 hx
    obtain ⟨a, rfl⟩ := he i
    obtain ⟨b, hxb⟩ := Set.mem_iUnion.1 (hsub (e a) hxi)
    refine Set.mem_iUnion.2 ⟨Nat.pair a b, ?_⟩
    simpa [p, Nat.unpair_pair] using hxb

/-- Binary unions of sets satisfying `CoveredByDiff _ m` satisfy `CoveredByDiff _ m`. -/
lemma CoveredByDiff.union {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z₁ Z₂ : Set E} {m : ℕ} (h₁ : CoveredByDiff Z₁ m) (h₂ : CoveredByDiff Z₂ m) :
    CoveredByDiff (Z₁ ∪ Z₂) m := by
  rw [Set.union_eq_iUnion]
  exact CoveredByDiff.iUnion fun b ↦ Bool.rec h₂ h₁ b

/-- The image of a subset of a finite-dimensional real space `F` under a map differentiable on it
satisfies `CoveredByDiff _ m` for every `m ≥ dim_ℝ F`. -/
lemma CoveredByDiff.of_differentiableOn {F E : Type 0}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set F} {f : F → E} (hf : DifferentiableOn ℝ f s)
    {m : ℕ} (hm : Module.finrank ℝ F ≤ m) : CoveredByDiff (f '' s) m := by
  let e : (Fin (Module.finrank ℝ F) → ℝ) ≃L[ℝ] F :=
    ((Module.finBasis ℝ F).equivFun.symm).toContinuousLinearEquiv
  have h1 : CoveredByDiff (f '' s) (Module.finrank ℝ F) := by
    refine ⟨fun _ ↦ e ⁻¹' s, fun _ x ↦ f (e x),
      fun _ ↦ hf.comp e.differentiable.differentiableOn (Set.mapsTo_preimage _ _), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_iUnion.2 ⟨0, e.symm x, by simpa using hx, by simp⟩
  exact h1.mono_dim hm

/-- Every subset of a finite-dimensional real space `E` satisfies `CoveredByDiff _ m` for every
`m ≥ dim_ℝ E`. -/
lemma CoveredByDiff.of_finrank_le {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Z : Set E) {m : ℕ} (hm : Module.finrank ℝ E ≤ m) : CoveredByDiff Z m :=
  (CoveredByDiff.of_differentiableOn (s := Z) (f := id) differentiableOn_id hm).mono
    (by simp)

/-- The image of a set satisfying `CoveredByDiff Z m` under a map differentiable on a superset
`t ⊇ Z` satisfies `CoveredByDiff _ m`. -/
lemma CoveredByDiff.image_differentiableOn {E E' : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {Z t : Set E} {m : ℕ} (hZ : CoveredByDiff Z m) {g : E → E'}
    (hg : DifferentiableOn ℝ g t) (hZt : Z ⊆ t) : CoveredByDiff (g '' Z) m := by
  obtain ⟨s, f, hf, hsub⟩ := hZ
  refine ⟨fun i ↦ s i ∩ f i ⁻¹' t, fun i x ↦ g (f i x),
    fun i ↦ hg.comp ((hf i).mono Set.inter_subset_left) (fun _ hx ↦ hx.2), ?_⟩
  rintro _ ⟨x, hxZ, rfl⟩
  obtain ⟨i, u, hus, rfl⟩ := Set.mem_iUnion.1 (hsub hxZ)
  exact Set.mem_iUnion.2 ⟨i, u, ⟨hus, hZt hxZ⟩, rfl⟩

/-- Continuous linear maps preserve `CoveredByDiff _ m`. -/
lemma CoveredByDiff.image_continuousLinearMap {E E' : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {Z : Set E} {m : ℕ} (hZ : CoveredByDiff Z m) (L : E →L[ℝ] E') :
    CoveredByDiff (L '' Z) m :=
  hZ.image_differentiableOn L.differentiable.differentiableOn (Set.subset_univ _)

/-- Preimages under linear equivalences into finite-dimensional real spaces preserve
`CoveredByDiff _ m`. -/
lemma CoveredByDiff.preimage_linearEquiv {E E' : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {Z : Set E'} {m : ℕ} (hZ : CoveredByDiff Z m) (e : E ≃ₗ[ℝ] E') :
    CoveredByDiff (e ⁻¹' Z) m := by
  have hImg : e ⁻¹' Z = e.symm.toContinuousLinearEquiv '' Z := by
    ext x
    constructor
    · exact fun hx ↦ ⟨e x, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [hImg]
  exact hZ.image_continuousLinearMap e.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The Cartesian product of sets satisfying `CoveredByDiff Z₁ m₁` and `CoveredByDiff Z₂ m₂`
satisfies `CoveredByDiff _ (m₁ + m₂)`. -/
lemma CoveredByDiff.prod {E₁ E₂ : Type 0}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {Z₁ : Set E₁} {Z₂ : Set E₂} {m₁ m₂ : ℕ}
    (h₁ : CoveredByDiff Z₁ m₁) (h₂ : CoveredByDiff Z₂ m₂) :
    CoveredByDiff (Z₁ ×ˢ Z₂) (m₁ + m₂) := by
  obtain ⟨s₁, f₁, hf₁, hsub₁⟩ := h₁
  obtain ⟨s₂, f₂, hf₂, hsub₂⟩ := h₂
  let e : (Fin (m₁ + m₂) → ℝ) ≃L[ℝ] (Fin m₁ → ℝ) × (Fin m₂ → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v ↦ (fun j ↦ v (Fin.castAdd m₂ j), fun k ↦ v (Fin.natAdd m₁ k))
        invFun := fun p ↦ Fin.append p.1 p.2
        left_inv := fun v ↦ by
          ext i
          refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i <;> simp [Fin.append]
        right_inv := fun p ↦ by
          ext j <;> simp [Fin.append]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hsub : Z₁ ×ˢ Z₂ ⊆ ⋃ p : ℕ × ℕ, (f₁ p.1 '' s₁ p.1) ×ˢ (f₂ p.2 '' s₂ p.2) := by
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    obtain ⟨i₁, hi₁⟩ := Set.mem_iUnion.1 (hsub₁ hx₁)
    obtain ⟨i₂, hi₂⟩ := Set.mem_iUnion.1 (hsub₂ hx₂)
    exact Set.mem_iUnion.2 ⟨(i₁, i₂), hi₁, hi₂⟩
  refine (CoveredByDiff.iUnion fun p : ℕ × ℕ ↦ ?_).mono hsub
  have hπ₁ : Differentiable ℝ (fun u : Fin (m₁ + m₂) → ℝ ↦ (e u).1) :=
    ((ContinuousLinearMap.fst ℝ _ _).comp e.toContinuousLinearMap).differentiable
  have hπ₂ : Differentiable ℝ (fun u : Fin (m₁ + m₂) → ℝ ↦ (e u).2) :=
    ((ContinuousLinearMap.snd ℝ _ _).comp e.toContinuousLinearMap).differentiable
  have hdiff : DifferentiableOn ℝ
      (fun u : Fin (m₁ + m₂) → ℝ ↦ (f₁ p.1 (e u).1, f₂ p.2 (e u).2))
      (e ⁻¹' (s₁ p.1 ×ˢ s₂ p.2)) :=
    ((hf₁ p.1).comp (hπ₁.differentiableOn (s := e ⁻¹' (s₁ p.1 ×ˢ s₂ p.2))) fun _ hx ↦ hx.1).prodMk
      ((hf₂ p.2).comp (hπ₂.differentiableOn (s := e ⁻¹' (s₁ p.1 ×ˢ s₂ p.2))) fun _ hx ↦ hx.2)
  have hcov : CoveredByDiff ((fun u : Fin (m₁ + m₂) → ℝ ↦ (f₁ p.1 (e u).1, f₂ p.2 (e u).2)) ''
      (e ⁻¹' (s₁ p.1 ×ˢ s₂ p.2))) (m₁ + m₂) :=
    ⟨fun _ ↦ e ⁻¹' (s₁ p.1 ×ˢ s₂ p.2), fun _ u ↦ (f₁ p.1 (e u).1, f₂ p.2 (e u).2),
      fun _ ↦ hdiff, fun _ hx ↦ Set.mem_iUnion.2 ⟨0, hx⟩⟩
  refine hcov.mono ?_
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
  obtain ⟨u₁, hu₁, rfl⟩ := hx₁
  obtain ⟨u₂, hu₂, rfl⟩ := hx₂
  exact ⟨e.symm (u₁, u₂), by simpa using And.intro hu₁ hu₂, by simp⟩

/-- A set `Z ⊆ Fin n → ℝ` covered by differentiable images of dimension `m < n` has Lebesgue
measure zero. -/
theorem CoveredByDiff.measure_zero_pi {n m : ℕ} {Z : Set (Fin n → ℝ)}
    (hZ : CoveredByDiff Z m) (hm : m < n) : volume Z = 0 := by
  obtain ⟨s, f, hf, hsub⟩ := hZ
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  exact (hf i).addHaar_image_eq_zero_of_finrank_lt_finrank volume (by simpa using hm)

/-- Every nonempty open set in a finite-dimensional real normed space `E` contains a point outside
any `Z` with `CoveredByDiff Z m` and `m < dim_ℝ E`. -/
theorem CoveredByDiff.exists_notMem_of_isOpen {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Z U : Set E} {m : ℕ} (hZ : CoveredByDiff Z m) (hm : m < Module.finrank ℝ E)
    (hU : IsOpen U) (hUne : U.Nonempty) : ∃ x ∈ U, x ∉ Z := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have hZ' : CoveredByDiff (e '' Z) m := hZ.image_continuousLinearMap e.toContinuousLinearMap
  have hvolZ : volume (e '' Z) = 0 := hZ'.measure_zero_pi hm
  have hU'open : IsOpen (e '' U) := e.toHomeomorph.isOpenMap U hU
  have hU'ne : (e '' U).Nonempty := hUne.image e
  have hvolU : volume (e '' U) ≠ 0 := hU'open.measure_ne_zero volume hU'ne
  have hne : ((e '' U) \ (e '' Z)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hvolU (measure_mono_null hemp hvolZ)
  obtain ⟨y, ⟨x, hxU, rfl⟩, hyZ⟩ := hne
  exact ⟨x, hxU, fun hxZ ↦ hyZ ⟨x, hxZ, rfl⟩⟩

/-- The complement of a set satisfying `CoveredByDiff Z m` with `m < dim_ℝ E` is nonempty. -/
theorem CoveredByDiff.nonempty_compl {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Z : Set E} {m : ℕ} (hZ : CoveredByDiff Z m) (hm : m < Module.finrank ℝ E) :
    Zᶜ.Nonempty := by
  obtain ⟨x, _, hx⟩ := hZ.exists_notMem_of_isOpen hm isOpen_univ ⟨0, trivial⟩
  exact ⟨x, hx⟩

/-- The complement of a set satisfying `CoveredByDiff Z m` with `m < dim_ℝ E` is dense in `E`. -/
theorem CoveredByDiff.dense_compl {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Z : Set E} {m : ℕ} (hZ : CoveredByDiff Z m) (hm : m < Module.finrank ℝ E) :
    Dense Zᶜ :=
  dense_iff_inter_open.2 fun _ hU hUne ↦
    let ⟨x, hxU, hxZ⟩ := hZ.exists_notMem_of_isOpen hm hU hUne
    ⟨x, hxU, hxZ⟩

/-- Non-vacuity witness: the nontrivial real line `ℝ` contains a nonempty subset satisfying
`CoveredByDiff _ 0`. -/
theorem exists_coveredByDiff_real : ∃ Z : Set ℝ, Z.Nonempty ∧ CoveredByDiff Z 0 :=
  ⟨{0}, Set.singleton_nonempty 0, coveredByDiff_singleton 0 0⟩

/-- Non-tautology witness: the whole real line `ℝ` does not satisfy `CoveredByDiff Set.univ 0`. -/
theorem not_coveredByDiff_univ_real : ¬ CoveredByDiff (Set.univ : Set ℝ) 0 := fun h ↦ by
  have hne : (Set.univ : Set ℝ)ᶜ.Nonempty :=
    h.nonempty_compl (by rw [Module.finrank_self]; exact zero_lt_one)
  simp at hne

end CoveredByDiff

/-! ### Section 2: Generic-cone avoidance and codimension-2 path-connectedness -/

section GenericCone

/-- For a subset `Z ⊆ E` with `CoveredByDiff Z m` and a `p`-simplex with vertices
`v : Fin (p + 1) → E` whose convex hull avoids `Z`, the set of bad cone apexes
`{w ∈ E | ∃ x ∈ conv(v), segment ℝ w x ∩ Z ≠ ∅}` is `CoveredByDiff` of dimension `m + p + 1`. -/
private lemma coveredByDiff_coneShadow {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {m : ℕ} (hZ : CoveredByDiff Z m) {p : ℕ} (v : Fin (p + 1) → E)
    (hconv : ∀ t : StdSimplex ℝ (Fin (p + 1)),
      (∑ i, t.weights i • v i) ∉ Z) :
    CoveredByDiff
      ({w | ∃ t : StdSimplex ℝ (Fin (p + 1)),
        ∃ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • w + r • (∑ i, t.weights i • v i) ∈ Z} : Set E)
      (m + p + 1) := by
  obtain ⟨s, f, hf, hsub⟩ := hZ
  -- Parametrize `StdSimplex ℝ (Fin (p + 1))` by `u : Fin p → ℝ` via last weight `1 - ∑ u`.
  let aff : (Fin p → ℝ) → E := fun u ↦
    (∑ j : Fin p, u j • v j.castSucc) + (1 - ∑ j : Fin p, u j) • v (Fin.last p)
  have haff_diff : Differentiable ℝ aff := by
    have h1 : Differentiable ℝ (fun u : Fin p → ℝ ↦ ∑ j : Fin p, u j • v j.castSucc) :=
      Differentiable.fun_sum fun j _ ↦
        (differentiable_apply j).smul (differentiable_const _)
    have h2 : Differentiable ℝ (fun u : Fin p → ℝ ↦ (1 - ∑ j : Fin p, u j) • v (Fin.last p)) :=
      ((differentiable_const _).sub
        (Differentiable.fun_sum fun j _ ↦ differentiable_apply j)).smul (differentiable_const _)
    exact h1.add h2
  let dom (i : ℕ) : Set ((Fin m → ℝ) × (Fin p → ℝ) × ℝ) :=
    (s i) ×ˢ ((Set.univ : Set (Fin p → ℝ)) ×ˢ Set.Iio (1 : ℝ))
  let Ψ (i : ℕ) : ((Fin m → ℝ) × (Fin p → ℝ) × ℝ) → E := fun q ↦
    (1 - q.2.2)⁻¹ • (f i q.1 - q.2.2 • aff q.2.1)
  have hΨ_diff (i : ℕ) : DifferentiableOn ℝ (Ψ i) (dom i) := by
    have hinv : DifferentiableOn ℝ (fun q : (Fin m → ℝ) × (Fin p → ℝ) × ℝ ↦ (1 - q.2.2)⁻¹)
        (dom i) :=
      ((differentiableOn_const 1).sub
        (differentiable_snd.comp differentiable_snd).differentiableOn).inv
        fun q hq ↦ sub_ne_zero.2 (ne_of_gt hq.2.2)
    have hfcomp : DifferentiableOn ℝ (fun q : (Fin m → ℝ) × (Fin p → ℝ) × ℝ ↦ f i q.1)
        (dom i) :=
      (hf i).comp differentiable_fst.differentiableOn (fun _ hq ↦ hq.1)
    have haffcomp : DifferentiableOn ℝ
        (fun q : (Fin m → ℝ) × (Fin p → ℝ) × ℝ ↦ q.2.2 • aff q.2.1) (dom i) :=
      (differentiable_snd.comp differentiable_snd).differentiableOn.smul
        (haff_diff.comp (differentiable_fst.comp differentiable_snd)).differentiableOn
    exact hinv.smul (hfcomp.sub haffcomp)
  have hfin : Module.finrank ℝ ((Fin m → ℝ) × (Fin p → ℝ) × ℝ) ≤ m + p + 1 := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
    omega
  have hU : CoveredByDiff (⋃ i, Ψ i '' dom i) (m + p + 1) :=
    CoveredByDiff.iUnion fun i ↦ CoveredByDiff.of_differentiableOn (hΨ_diff i) hfin
  refine hU.mono ?_
  rintro w ⟨t, r, ⟨hr0, hr1⟩, hmem⟩
  have hr_lt : r < 1 := by
    refine lt_of_le_of_ne hr1 ?_
    rintro rfl
    simp only [sub_self, zero_smul, zero_add, one_smul] at hmem
    exact hconv t hmem
  obtain ⟨i, x, hx, hfx⟩ := Set.mem_iUnion.1 (hsub hmem)
  let u : Fin p → ℝ := fun j ↦ t.weights j.castSucc
  have hsum : ∑ i : Fin (p + 1), t.weights i • v i = aff u := by
    rw [Fin.sum_univ_castSucc]
    have hlast : t.weights (Fin.last p) = 1 - ∑ j : Fin p, u j := by
      have htot := t.total
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_castSucc] at htot
      linarith
    simp [aff, u, hlast]
  refine Set.mem_iUnion.2 ⟨i, (x, u, r), ⟨hx, trivial, hr_lt⟩, ?_⟩
  simp only [Ψ, hfx, ← hsum, add_sub_cancel_right]
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 (ne_of_gt hr_lt)), one_smul]

/-- **Codimension-2 path-connectedness**: if `Z ⊆ E` satisfies `CoveredByDiff Z m` with
`m + 2 ≤ dim_ℝ E`, then `E \ Z` is path-connected. -/
theorem pathConnectedSpace_compl_of_coveredByDiff {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Z : Set E} {m : ℕ} (hZ : CoveredByDiff Z m) (hm : m + 2 ≤ Module.finrank ℝ E) :
    PathConnectedSpace ↥(Zᶜ) := by
  have hne : Nonempty ↥(Zᶜ) :=
    let ⟨x, hx⟩ := hZ.nonempty_compl (by omega)
    ⟨⟨x, hx⟩⟩
  refine PathConnectedSpace.mk hne fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
  have hbx : CoveredByDiff
      ({w | ∃ t : StdSimplex ℝ (Fin 1),
        ∃ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • w + r • (∑ i, t.weights i • (fun _ ↦ x) i) ∈ Z} :
        Set E)
      (m + 0 + 1) :=
    coveredByDiff_coneShadow hZ (fun _ : Fin 1 ↦ x) fun t ↦ by
      have ht : t.weights 0 = 1 := by
        have htot := t.total
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at htot
        exact htot
      simpa [Fin.sum_univ_one, ht] using hx
  have hby : CoveredByDiff
      ({w | ∃ t : StdSimplex ℝ (Fin 1),
        ∃ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • w + r • (∑ i, t.weights i • (fun _ ↦ y) i) ∈ Z} :
        Set E)
      (m + 0 + 1) :=
    coveredByDiff_coneShadow hZ (fun _ : Fin 1 ↦ y) fun t ↦ by
      have ht : t.weights 0 = 1 := by
        have htot := t.total
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at htot
        exact htot
      simpa [Fin.sum_univ_one, ht] using hy
  obtain ⟨v₀, hv₀⟩ := (hbx.union hby).nonempty_compl (by omega)
  have hseg : ∀ (z : E) (hz : z ∉ Z)
      (hbad : v₀ ∉ ({w | ∃ t : StdSimplex ℝ (Fin 1),
        ∃ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • w + r • (∑ i, t.weights i • (fun _ ↦ z) i) ∈ Z} :
        Set E)),
      ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • v₀ + r • z ∉ Z := by
    intro z _ hbad r hr hmem
    refine hbad ⟨StdSimplex.single 0, r, hr, ?_⟩
    simpa [Fin.sum_univ_one] using hmem
  have hvx : ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • v₀ + r • x ∉ Z :=
    hseg x hx (fun h ↦ hv₀ (Or.inl h))
  have hvy : ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • v₀ + r • y ∉ Z :=
    hseg y hy (fun h ↦ hv₀ (Or.inr h))
  have hv₀Z : v₀ ∉ Z := by
    have := hvx 0 ⟨le_rfl, zero_le_one⟩
    simpa using this
  let γ₁ : Path (⟨v₀, hv₀Z⟩ : ↥(Zᶜ)) ⟨x, hx⟩ :=
    { toFun := fun t ↦ ⟨(1 - (t : ℝ)) • v₀ + (t : ℝ) • x, hvx t t.property⟩
      continuous_toFun := by fun_prop
      source' := by apply Subtype.ext; simp
      target' := by apply Subtype.ext; simp }
  let γ₂ : Path (⟨v₀, hv₀Z⟩ : ↥(Zᶜ)) ⟨y, hy⟩ :=
    { toFun := fun t ↦ ⟨(1 - (t : ℝ)) • v₀ + (t : ℝ) • y, hvy t t.property⟩
      continuous_toFun := by fun_prop
      source' := by apply Subtype.ext; simp
      target' := by apply Subtype.ext; simp }
  exact ⟨γ₁.symm.trans γ₂⟩

end GenericCone

/-! ### Section 3: Complement and relative singular homology vanishing -/

section HomologyVanishing

/-- The trivial `ConvexRetract` presenting a real normed space `E` as its own convex carrier. -/
private def selfConvexRetract (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TauCeti.ConvexRetract E E where
  carrier := Set.univ
  convex := convex_univ
  embed := ContinuousMap.id E
  embed_mem _ := trivial
  retraction := ⟨Subtype.val, continuous_subtypeVal⟩
  retraction_embed _ := rfl

/-- The affine subcomplex of `TopCat.toSSet.obj (TopCat.of ↥U)` consisting of singular simplices
in `U ⊆ E` that are affine in `E`, with vertices satisfying `P`. -/
private def affineSubcomplex {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (P : ∀ {n : SimplexCategoryᵒᵖ},
      (Fin (n.unop.len + 1) → ↥U) → Prop)
    (hP : ∀ {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (v : Fin (n.unop.len + 1) → ↥U),
      P v → P (v ∘ θ.unop.toOrderHom)) :
    (TopCat.toSSet.obj (TopCat.of ↥U)).Subcomplex where
  obj n := { σ | (∀ t, ((TopCat.of ↥U).toSSetObjEquiv n σ t).val =
        (selfConvexRetract E).affineSimplex
          (fun i ↦ ((TopCat.of ↥U).toSSetObjEquiv n σ (.single i)).val) t) ∧
      P (fun i ↦ (TopCat.of ↥U).toSSetObjEquiv n σ (.single i)) }
  map {n m} θ σ hσ := by
    have hnat (t) : (TopCat.of ↥U).toSSetObjEquiv m ((TopCat.toSSet.obj (TopCat.of ↥U)).map θ σ) t =
        (TopCat.of ↥U).toSSetObjEquiv n σ (t.map θ.unop.toOrderHom) :=
      TopCat.toSSetObjEquiv_naturality_apply θ.unop σ t
    have hverts : (fun i ↦ (TopCat.of ↥U).toSSetObjEquiv m
        ((TopCat.toSSet.obj (TopCat.of ↥U)).map θ σ) (.single i)) =
        (fun i ↦ (TopCat.of ↥U).toSSetObjEquiv n σ (.single i)) ∘ θ.unop.toOrderHom := by
      ext i
      rw [hnat, StdSimplex.map_single]
      rfl
    refine ⟨fun t ↦ ?_, ?_⟩
    · rw [hnat, hσ.1, (selfConvexRetract E).affineSimplex_map]
      congr 1
      ext i
      exact (congrFun (congrArg (fun f j ↦ (f j).val) hverts) i).symm
    · rw [hverts]
      exact hP θ _ hσ.2

/-- A chain map `φ : K ⟶ L` in `ModuleCat ℚ` which is an isomorphism in degree `p ≥ 1` and a
monomorphism in degree `p - 1` (for `ComplexShape.down ℕ`) induces an epimorphism on `H_p`. -/
private lemma epi_homologyMap_of_isIso_of_mono
    {K L : ChainComplex (ModuleCat.{0} ℚ) ℕ} (φ : K ⟶ L) {p : ℕ} (hp : 1 ≤ p)
    (hiso : IsIso (φ.f p)) (hmono : Mono (φ.f (p - 1))) :
    Epi (HomologicalComplex.homologyMap φ p) := by
  let S₁ := K.sc p
  let S₂ := L.sc p
  let ψ : S₁ ⟶ S₂ := (HomologicalComplex.shortComplexFunctor _ _ p).map φ
  have hτ₂ : IsIso ψ.τ₂ := hiso
  have hτ₃ : Mono ψ.τ₃ := by
    have hrel : (ComplexShape.down ℕ).Rel p (p - 1) := by
      change (p - 1) + 1 = p
      omega
    have heq : (ComplexShape.down ℕ).next p = p - 1 :=
      (ComplexShape.down ℕ).next_eq' hrel
    change Mono (φ.f ((ComplexShape.down ℕ).next p))
    rwa [heq]
  have : IsIso (ShortComplex.cyclesMap ψ) :=
    ShortComplex.isIso_cyclesMap_of_isIso_of_mono' ψ hτ₂ hτ₃
  exact ShortComplex.epi_homologyMap_of_epi_cyclesMap' ψ inferInstance

/-- A star-shaped subset `W ⊆ U` around `v₀ ∈ W` is contractible. -/
private lemma contractibleSpace_starShaped {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {v₀ : E} (hv₀ : v₀ ∈ U) :
    ContractibleSpace ↥({x | ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • v₀ + r • x.val ∈ U} : Set ↥U) := by
  let W : Set ↥U := {x | ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • v₀ + r • x.val ∈ U}
  have hv₀W : (⟨v₀, hv₀⟩ : ↥U) ∈ W := fun r _ ↦ by
    have : (1 - r) • v₀ + r • v₀ = v₀ := by rw [← add_smul, sub_add_cancel, one_smul]
    rwa [this]
  have hmem : ∀ (t : unitInterval) (x : ↥W),
      (1 - (t : ℝ)) • v₀ + (t : ℝ) • x.val.val ∈ U := fun t x ↦ x.property t t.property
  have hmemW : ∀ (t : unitInterval) (x : ↥W),
      (⟨(1 - (t : ℝ)) • v₀ + (t : ℝ) • x.val.val, hmem t x⟩ : ↥U) ∈ W := by
    intro t x r hr
    have hcalc : (1 - r) • v₀ + r • ((1 - (t : ℝ)) • v₀ + (t : ℝ) • x.val.val) =
        (1 - r * (t : ℝ)) • v₀ + (r * (t : ℝ)) • x.val.val := by
      rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      congr 2
      ring
    rw [hcalc]
    exact x.property (r * t) ⟨mul_nonneg hr.1 t.property.1, by nlinarith [hr.1, hr.2,
        t.property.1, t.property.2]⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.const ↥W (⟨⟨v₀, hv₀⟩, hv₀W⟩ : ↥W))
      (ContinuousMap.id ↥W) :=
    { toFun := fun p ↦ ⟨⟨(1 - (p.1 : ℝ)) • v₀ +
        (p.1 : ℝ) • p.2.val.val, hmem p.1 p.2⟩, hmemW p.1 p.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        fun_prop
      map_zero_left := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext; simp
      map_one_left := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext; simp }
  exact ⟨⟨{
    toFun := ContinuousMap.const ↥W ()
    invFun := ContinuousMap.const Unit (⟨⟨v₀, hv₀⟩, hv₀W⟩ : ↥W)
    left_inv := ⟨H⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

private abbrev FiniteSubset (α : Type 0) := { V : Set α // V.Finite }

private instance (α : Type 0) : IsDirectedOrder (FiniteSubset α) :=
  ⟨fun A B ↦ ⟨⟨A.val ∪ B.val, A.property.union B.property⟩, Set.subset_union_left,
      Set.subset_union_right⟩⟩

private instance (α : Type 0) : Nonempty (FiniteSubset α) := ⟨⟨∅, Set.finite_empty⟩⟩

/-- **Complement singular homology vanishing**: if `Z ⊆ E` is closed, `CoveredByDiff Z m`,
`1 ≤ p`, and `m + p + 2 ≤ dim_ℝ E`, then `H_p(E \ Z; ℚ) = 0`. -/
theorem isZero_singularHomology_compl_of_coveredByDiff {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Z : Set E} (hZ : IsClosed Z) {m : ℕ} (hcov : CoveredByDiff Z m)
    {p : ℕ} (hp : 1 ≤ p) (hdim : m + p + 2 ≤ Module.finrank ℝ E) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) p).obj ratMod).obj
      (TopCat.of ↥(Zᶜ))) := by
  let U : Set E := Zᶜ
  have hUopen : IsOpen U := hZ.isOpen_compl
  let XU : TopCat.{0} := TopCat.of ↥U
  let R := selfConvexRetract E
  -- 1. Open cover of `U` by open convex balls inside `U`.
  let ι := { b : ↥U × ℝ // 0 < b.2 ∧ Metric.ball b.1.val b.2 ⊆ U }
  let ℬ : ι → Set XU := fun b ↦ Subtype.val ⁻¹' Metric.ball b.val.1.val b.val.2
  have hℬ_open : ∀ b, IsOpen (ℬ b) := fun b ↦
    Metric.isOpen_ball.preimage continuous_subtypeVal
  have hℬ_cov : ⋃ b, ℬ b = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.1 hUopen x.val x.property
    exact Set.mem_iUnion.2 ⟨⟨(x, r), hr0, hball⟩, Metric.mem_ball_self hr0⟩
  let S : (TopCat.toSSet.obj XU).Subcomplex := XU.smallSingularSubcomplex ℬ
  have hS_iso : IsIso (HomologicalComplex.homologyMap (SSet.chainComplexMap S.ι ratMod) p) :=
    TauCeti.isIso_homologyMap_smallSingularChainι ratMod ℬ hℬ_open hℬ_cov p
  -- 2. All-affine subcomplex `S_aff`, finite-vertex subcomplexes `S_aff_V`, and `≤ p`-vertex
  --    skeleta `S_skel_V`.
  let S_aff : (TopCat.toSSet.obj XU).Subcomplex :=
    affineSubcomplex U (fun _ ↦ True) (fun _ _ _ ↦ trivial)
  let S_aff_V (V : FiniteSubset ↥U) : (TopCat.toSSet.obj XU).Subcomplex :=
    affineSubcomplex U (fun v ↦ ∀ i, v i ∈ V.val) (fun _ _ hv j ↦ hv _)
  let S_skel_V (V : FiniteSubset ↥U) : (TopCat.toSSet.obj XU).Subcomplex :=
    affineSubcomplex U
      (fun v ↦ (∀ i, v i ∈ V.val) ∧ ∃ w : Fin (p + 1) → ↥V.val, ∀ i, ∃ j, v i = (w j).val)
      (fun θ v hv ↦ ⟨fun j ↦ hv.1 _,
        let ⟨w, hw⟩ := hv.2
        ⟨w, fun j ↦ hw (θ.unop.toOrderHom j)⟩⟩)
  -- 3. Straightening on `S` and straight-line homotopy `𝟙 S ≃ strS`, factoring through `S_aff`.
  have hball_aff : ∀ {n : SimplexCategoryᵒᵖ} (σ : (S : SSet).obj n) (b : ι),
      Set.range (XU.toSSetObjEquiv n σ.val) ⊆ ℬ b →
      ∀ t, R.affineSimplex (fun i ↦ (XU.toSSetObjEquiv n σ.val (.single i)).val) t ∈
        Metric.ball b.val.1.val b.val.2 := by
    intro n σ b hb t
    rw [R.affineSimplex_def]
    exact (convex_ball b.val.1.val b.val.2).sum_mem (fun i _ ↦ t.nonneg i) (by simp)
      fun i _ ↦ hb ⟨.single i, rfl⟩
  have hball_cyl : ∀ {n : SimplexCategoryᵒᵖ} (σ : (S : SSet).obj n) (b : ι),
      Set.range (XU.toSSetObjEquiv n σ.val) ⊆ ℬ b →
      ∀ (α : Fin (n.unop.len + 1) → Fin 2) (t),
      (1 - (t.map α).weights 1) • (XU.toSSetObjEquiv n σ.val t).val +
        (t.map α).weights 1 •
          R.affineSimplex (fun i ↦ (XU.toSSetObjEquiv n σ.val (.single i)).val) t ∈
        Metric.ball b.val.1.val b.val.2 := by
    intro n σ b hb α t
    exact (convex_ball b.val.1.val b.val.2) (hb ⟨t, rfl⟩) (hball_aff σ b hb t)
      (sub_nonneg.2 (StdSimplex.weights_apply_le_one _ _)) ((t.map α).nonneg 1)
      (sub_add_cancel 1 _)
  let strRaw (n : SimplexCategoryᵒᵖ) (σ : (S : SSet).obj n) :
      (TopCat.toSSet.obj XU).obj n :=
    (XU.toSSetObjEquiv n).symm
      ⟨fun t ↦ ⟨R.affineSimplex (fun i ↦ (XU.toSSetObjEquiv n σ.val (.single i)).val) t,
          let ⟨b, hb⟩ := (TopCat.mem_smallSingularSubcomplex_iff XU ℬ σ.val).1 σ.property
          b.property.2 (hball_aff σ b hb t)⟩,
        (R.continuous_affineSimplex _).subtype_mk _⟩
  have hstr_memS : ∀ n (σ : (S : SSet).obj n), strRaw n σ ∈ S.obj n := by
    intro n σ
    obtain ⟨b, hb⟩ := (TopCat.mem_smallSingularSubcomplex_iff XU ℬ σ.val).1 σ.property
    refine (TopCat.mem_smallSingularSubcomplex_iff XU ℬ _).2 ⟨b, ?_⟩
    rintro _ ⟨t, rfl⟩
    simp only [strRaw, Equiv.apply_symm_apply, ContinuousMap.coe_mk]
    exact hball_aff σ b hb t
  have hstr_memAff : ∀ n (σ : (S : SSet).obj n), strRaw n σ ∈ S_aff.obj n := by
    intro n σ
    refine ⟨fun t ↦ ?_, trivial⟩
    change (XU.toSSetObjEquiv n (strRaw n σ) t).val =
      R.affineSimplex (fun i ↦ (XU.toSSetObjEquiv n (strRaw n σ) (.single i)).val) t
    simp only [strRaw, Equiv.apply_symm_apply, ContinuousMap.coe_mk, R.affineSimplex_single]
    rfl
  let strS : (S : SSet) ⟶ (S : SSet) :=
    { app := fun n ↦ ↾fun σ ↦ ⟨strRaw n σ, hstr_memS n σ⟩
      naturality := fun n m θ ↦ by
        ext σ
        apply Subtype.ext
        apply (XU.toSSetObjEquiv m).injective
        ext t
        have hnat : XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ (strRaw n σ)) t =
            XU.toSSetObjEquiv n (strRaw n σ) (t.map θ.unop.toOrderHom) :=
          TopCat.toSSetObjEquiv_naturality_apply θ.unop (strRaw n σ) t
        have hnatσ : ∀ i, XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ σ.val) (.single i) =
            XU.toSSetObjEquiv n σ.val (.single (θ.unop.toOrderHom i)) := fun i ↦
          (TopCat.toSSetObjEquiv_naturality_apply θ.unop σ.val (.single i)).trans
            (by rw [StdSimplex.map_single]; rfl)
        simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.ofHom_apply]
        change (XU.toSSetObjEquiv m (strRaw m ((S : SSet).map θ σ)) t).val =
          (XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ (strRaw n σ)) t).val
        rw [hnat]
        simp only [strRaw, Equiv.apply_symm_apply, ContinuousMap.coe_mk,
          R.affineSimplex_map]
        have hv : (fun i ↦ (XU.toSSetObjEquiv m ((S : SSet).map θ σ).val (.single i)).val) =
            (fun i ↦ (XU.toSSetObjEquiv n σ.val (.single i)).val) ∘ θ.unop.toOrderHom := by
          ext i
          change (XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ σ.val) (.single i)).val = _
          rw [hnatσ]; rfl
        rw [hv] }
  let strS_aff : (S : SSet) ⟶ (S_aff : SSet) :=
    { app := fun n ↦ ↾fun σ ↦ ⟨strRaw n σ, hstr_memAff n σ⟩
      naturality := fun n m θ ↦ by
        ext σ
        apply Subtype.ext
        exact congrArg (fun f : (S : SSet).obj n ⟶ (S : SSet).obj m ↦ (f σ).val)
          (strS.naturality θ) }
  have hstr_fac : strS_aff ≫ S_aff.ι = strS ≫ S.ι := by
    ext n σ; rfl
  let cylRaw (n : SimplexCategoryᵒᵖ) (q : ((S : SSet) ⊗ Δ[1]).obj n) :
      (TopCat.toSSet.obj XU).obj n :=
    (XU.toSSetObjEquiv n).symm
      ⟨fun t ↦ ⟨(1 - (t.map (SSet.stdSimplex.objEquiv q.2).toOrderHom).weights 1) •
            (XU.toSSetObjEquiv n q.1.val t).val +
          (t.map (SSet.stdSimplex.objEquiv q.2).toOrderHom).weights 1 •
            R.affineSimplex (fun i ↦ (XU.toSSetObjEquiv n q.1.val (.single i)).val) t,
          let ⟨b, hb⟩ := (TopCat.mem_smallSingularSubcomplex_iff XU ℬ q.1.val).1 q.1.property
          b.property.2 (hball_cyl q.1 b hb _ t)⟩, by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous (fun t ↦ (XU.toSSetObjEquiv n q.1.val t).val) :=
          continuous_subtypeVal.comp (XU.toSSetObjEquiv n q.1.val).continuous
        have h2 : Continuous
            (R.affineSimplex (fun i ↦ (XU.toSSetObjEquiv n q.1.val (.single i)).val)) :=
          R.continuous_affineSimplex _
        have hw : Continuous (fun t : StdSimplex ℝ (Fin (n.unop.len + 1)) ↦
            (t.map (SSet.stdSimplex.objEquiv q.2).toOrderHom).weights 1) :=
          (StdSimplex.continuous_weights_apply ℝ 1).comp (StdSimplex.continuous_map ℝ _)
        exact ((continuous_const.sub hw).smul h1).add (hw.smul h2)⟩
  have hcyl_memS : ∀ n (q : ((S : SSet) ⊗ Δ[1]).obj n), cylRaw n q ∈ S.obj n := by
    intro n q
    obtain ⟨b, hb⟩ := (TopCat.mem_smallSingularSubcomplex_iff XU ℬ q.1.val).1 q.1.property
    refine (TopCat.mem_smallSingularSubcomplex_iff XU ℬ _).2 ⟨b, ?_⟩
    rintro _ ⟨t, rfl⟩
    simp only [cylRaw, Equiv.apply_symm_apply, ContinuousMap.coe_mk]
    exact hball_cyl q.1 b hb _ t
  let cylS : (S : SSet) ⊗ Δ[1] ⟶ (S : SSet) :=
    { app := fun n ↦ ↾fun q ↦ ⟨cylRaw n q, hcyl_memS n q⟩
      naturality := fun n m θ ↦ by
        ext q
        apply Subtype.ext
        apply (XU.toSSetObjEquiv m).injective
        ext t
        have hnat : XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ (cylRaw n q)) t =
            XU.toSSetObjEquiv n (cylRaw n q) (t.map θ.unop.toOrderHom) :=
          TopCat.toSSetObjEquiv_naturality_apply θ.unop (cylRaw n q) t
        have hnatσ : ∀ s, XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ q.1.val) s =
            XU.toSSetObjEquiv n q.1.val (s.map θ.unop.toOrderHom) := fun s ↦
          TopCat.toSSetObjEquiv_naturality_apply θ.unop q.1.val s
        have hα : ⇑(SSet.stdSimplex.objEquiv
            (((S : SSet) ⊗ Δ[1]).map θ q).2).toOrderHom =
            ⇑(SSet.stdSimplex.objEquiv q.2).toOrderHom ∘ ⇑(ConcreteCategory.hom θ.unop) := rfl
        simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.ofHom_apply]
        change (XU.toSSetObjEquiv m (cylRaw m (((S : SSet) ⊗ Δ[1]).map θ q)) t).val =
          (XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ (cylRaw n q)) t).val
        rw [hnat]
        simp only [cylRaw, Equiv.apply_symm_apply, ContinuousMap.coe_mk,
          StdSimplex.map_map, R.affineSimplex_map]
        have hv : (fun i ↦ (XU.toSSetObjEquiv m (((S : SSet) ⊗ Δ[1]).map θ q).1.val
            (.single i)).val) =
            (fun i ↦ (XU.toSSetObjEquiv n q.1.val (.single i)).val) ∘ θ.unop.toOrderHom := by
          ext i
          change (XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ q.1.val) (.single i)).val = _
          rw [hnatσ, StdSimplex.map_single]
          rfl
        have htσ : (XU.toSSetObjEquiv m (((S : SSet) ⊗ Δ[1]).map θ q).1.val t).val =
            (XU.toSSetObjEquiv n q.1.val (t.map θ.unop.toOrderHom)).val := by
          change (XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ q.1.val) t).val = _
          rw [hnatσ]
        rw [hv, htσ, hα]
        rfl }
  let H_strS : SSet.Homotopy (𝟙 (S : SSet)) strS :=
    SSet.Homotopy.mk' cylS
      (by
        ext n σ
        apply (XU.toSSetObjEquiv n).injective
        ext t
        have hα : ⇑(SSet.stdSimplex.objEquiv (SSet.ι₀.app n σ).2).toOrderHom = fun _ ↦ 0 := rfl
        simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, types_comp_apply,
          NatTrans.id_app, types_id_apply]
        change (XU.toSSetObjEquiv n (cylRaw n (SSet.ι₀.app n σ)) t).val =
          (XU.toSSetObjEquiv n σ.val t).val
        simp only [cylRaw, Equiv.apply_symm_apply, ContinuousMap.coe_mk, hα]
        have h0 : (t.map (fun _ : Fin (n.unop.len + 1) ↦ (0 : Fin 2))).weights 1 = 0 := by
          rw [StdSimplex.map_const]; simp
        rw [h0]; simp; rfl)
      (by
        ext n σ
        apply (XU.toSSetObjEquiv n).injective
        ext t
        have hα : ⇑(SSet.stdSimplex.objEquiv (SSet.ι₁.app n σ).2).toOrderHom = fun _ ↦ 1 := rfl
        simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, types_comp_apply]
        change (XU.toSSetObjEquiv n (cylRaw n (SSet.ι₁.app n σ)) t).val =
          (XU.toSSetObjEquiv n (strRaw n σ) t).val
        simp only [cylRaw, strRaw, Equiv.apply_symm_apply, ContinuousMap.coe_mk, hα]
        have h1 : (t.map (fun _ : Fin (n.unop.len + 1) ↦ (1 : Fin 2))).weights 1 = 1 := by
          rw [StdSimplex.map_const]; simp
        rw [h1]; simp; rfl)
  let HFun := (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj ratMod ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) p
  have hstr_hom : HFun.map strS = 𝟙 _ := by
    change HomologicalComplex.homologyMap (SSet.chainComplexMap strS ratMod) p = 𝟙 _
    rw [← (H_strS.chainComplexMap ratMod).homologyMap_eq p,
      show SSet.chainComplexMap (𝟙 (S : SSet)) ratMod = 𝟙 _ from
        ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj ratMod).map_id _,
      HomologicalComplex.homologyMap_id]
  -- 4. Express `S_aff` as the filtered colimit of `S_aff_V V` over `V : FiniteSubset ↥U`.
  let F_aff : FiniteSubset ↥U ⥤ SSet.{0} :=
    { obj := fun V ↦ (S_aff_V V : SSet)
      map := fun {V₁ V₂} f ↦ SSet.Subcomplex.homOfLE
        (fun _ _ hσ ↦ ⟨hσ.1, fun i ↦ f.le (hσ.2 i)⟩) }
  let c_aff : Cocone F_aff :=
    { pt := (S_aff : SSet)
      ι :=
        { app := fun V ↦ SSet.Subcomplex.homOfLE (fun _ _ hσ ↦ ⟨hσ.1, trivial⟩)
          naturality := fun _ _ _ ↦ by ext _ _; rfl } }
  have hc_colim : IsColimit c_aff :=
    evaluationJointlyReflectsColimits _ fun n ↦ by
      refine Types.FilteredColimit.isColimitOf' _ _ (fun σ ↦ ?_) (fun V x y hxy ↦ ?_)
      · let V : FiniteSubset ↥U :=
          ⟨Set.range fun i ↦ XU.toSSetObjEquiv n σ.val (.single i), Set.finite_range _⟩
        refine ⟨V, ⟨σ.val, σ.property.1, fun i ↦ ⟨i, rfl⟩⟩, ?_⟩
        apply Subtype.ext; rfl
      · refine ⟨V, 𝟙 V, ?_⟩
        change x = y
        exact Subtype.ext (show x.val = y.val from
          congrArg (fun z : (S_aff : SSet).obj n ↦ z.val) hxy)
  have hH_colim : IsColimit (HFun.mapCocone c_aff) :=
    isColimitOfPreserves HFun hc_colim
  -- 5. Show `H_p(S_aff.ι) = 0` by checking on each finite-vertex piece `S_aff_V V`.
  have hSaff_zero : HFun.map S_aff.ι = 0 := by
    refine hH_colim.hom_ext fun V ↦ ?_
    rw [comp_zero]
    -- The `≤ p`-vertex skeleton `j_V : S_skel_V V ⟶ S_aff_V V` induces an epimorphism on `H_p`.
    let j_V : (S_skel_V V : SSet) ⟶ (S_aff_V V : SSet) :=
      SSet.Subcomplex.homOfLE fun _ _ hσ ↦ ⟨hσ.1, hσ.2.1⟩
    have hj_epi : Epi (HFun.map j_V) := by
      refine epi_homologyMap_of_isIso_of_mono (SSet.chainComplexMap j_V ratMod) hp ?_ ?_
      · have hbij : Function.Bijective (j_V.app (Opposite.op ⦋p⦌)) := by
          refine ⟨fun a b h ↦ Subtype.ext (show a.val = b.val from
              congrArg (fun z : (S_aff_V V : SSet).obj (Opposite.op ⦋p⦌) ↦ z.val) h), fun σ ↦ ?_⟩
          let w : Fin (p + 1) → ↥V.val := fun i ↦
            ⟨XU.toSSetObjEquiv (Opposite.op ⦋p⦌) σ.val (.single i), σ.property.2 i⟩
          exact ⟨⟨σ.val, σ.property.1, σ.property.2, w, fun i ↦ ⟨i, rfl⟩⟩, Subtype.ext rfl⟩
        have : IsIso (j_V.app (Opposite.op ⦋p⦌)) := (isIso_iff_bijective _).2 hbij
        exact inferInstanceAs (IsIso ((sigmaConst.obj ratMod).map (j_V.app (Opposite.op ⦋p⦌))))
      · have hinj : Function.Injective (j_V.app (Opposite.op ⦋p - 1⦌)) :=
          fun a b h ↦ Subtype.ext (show a.val = b.val from
            congrArg (fun z : (S_aff_V V : SSet).obj (Opposite.op ⦋p - 1⦌) ↦ z.val) h)
        have : Mono (j_V.app (Opposite.op ⦋p - 1⦌)) := (CategoryTheory.mono_iff_injective _).2 hinj
        exact inferInstanceAs
          (Mono ((sigmaConst.obj ratMod).map (j_V.app (Opposite.op ⦋p - 1⦌))))
    -- Cancel the epimorphism `H_p(j_V)`: it suffices to kill `H_p(j_V ≫ c_aff.ι.app V ≫ S_aff.ι)`.
    apply (cancel_epi (HFun.map j_V)).1
    rw [comp_zero]
    -- Find a single generic cone vertex `v₀ ∈ U` avoiding the cone shadow over all valid
    -- `(p + 1)`-tuples of vertices from `V`.
    have : Finite ↥V.val := V.property.to_subtype
    let tuples := { v : Fin (p + 1) → ↥V.val //
      ∀ t : StdSimplex ℝ (Fin (p + 1)), (∑ i, t.weights i • (v i).val.val) ∉ Z }
    have : Finite tuples := Subtype.finite
    have hbad : CoveredByDiff
        (⋃ v : tuples, ({w | ∃ t : StdSimplex ℝ (Fin (p + 1)),
          ∃ r ∈ Set.Icc (0 : ℝ) 1,
            (1 - r) • w + r • (∑ i, t.weights i • (v.val i).val.val) ∈ Z} : Set E)) (m + p + 1) :=
      CoveredByDiff.iUnion fun v ↦ coveredByDiff_coneShadow hcov (fun i ↦
          (v.val i).val.val) v.property
    obtain ⟨v₀, hv₀⟩ := (hbad.union (hcov.mono_dim (by omega))).nonempty_compl (by omega)
    have hv₀U : v₀ ∈ U := fun h ↦ hv₀ (Or.inr h)
    have hv₀_cone : ∀ (v : Fin (p + 1) → ↥V.val),
        (∀ t : StdSimplex ℝ (Fin (p + 1)), (∑ i, t.weights i • (v i).val.val) ∉ Z) →
        ∀ (t : StdSimplex ℝ (Fin (p + 1))) (r : ℝ), r ∈ Set.Icc (0 : ℝ) 1 →
        (1 - r) • v₀ + r • (∑ i, t.weights i • (v i).val.val) ∈ U := by
      intro v hv t r hr hZmem
      exact hv₀ (Or.inl (Set.mem_iUnion.2 ⟨⟨v, hv⟩, t, r, hr, hZmem⟩))
    -- Star-shaped subset `W ⊆ U` around `v₀`: contractible, and every simplex of `S_skel_V V`
    -- lands in `W`.
    let W : Set ↥U := {x | ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • v₀ + r • x.val ∈ U}
    have hW_contr : ContractibleSpace ↥W := contractibleSpace_starShaped hv₀U
    have hskel_in_W : ∀ {n : SimplexCategoryᵒᵖ} (σ : (S_skel_V V : SSet).obj n) (t),
        XU.toSSetObjEquiv n σ.val t ∈ W := by
      intro n σ t r hr
      let verts := fun i ↦ XU.toSSetObjEquiv n σ.val (.single i)
      obtain ⟨w, hw⟩ := σ.property.2.2
      have hμ_ex : ∀ k : Fin (p + 1), ∃ i : Fin (n.unop.len + 1),
          (∃ i', verts i' = (w k).val) → verts i = (w k).val := fun k ↦ by
        by_cases h : ∃ i', verts i' = (w k).val
        · obtain ⟨i, hi⟩ := h
          exact ⟨i, fun _ ↦ hi⟩
        · exact ⟨0, fun h' ↦ (h h').elim⟩
      let μ : Fin (p + 1) → Fin (n.unop.len + 1) := fun k ↦ (hμ_ex k).choose
      have hμ : ∀ k, (∃ i', verts i' = (w k).val) → verts (μ k) = (w k).val :=
        fun k ↦ (hμ_ex k).choose_spec
      let v : Fin (p + 1) → ↥V.val := fun k ↦ ⟨verts (μ k), σ.property.2.1 (μ k)⟩
      have hκ_ex : ∀ i, ∃ k, (v k).val = verts i := fun i ↦ by
        obtain ⟨k, hk⟩ := hw i
        exact ⟨k, (hμ k ⟨i, hk⟩).trans hk.symm⟩
      let κ : Fin (n.unop.len + 1) → Fin (p + 1) := fun i ↦ (hκ_ex i).choose
      have hκ : ∀ i, (v (κ i)).val = verts i := fun i ↦ (hκ_ex i).choose_spec
      have hv_good : ∀ s : StdSimplex ℝ (Fin (p + 1)),
          (∑ k, s.weights k • (v k).val.val) ∉ Z := by
        intro s
        have hEq : ∑ k, s.weights k • (v k).val.val =
            (XU.toSSetObjEquiv n σ.val (s.map μ)).val := by
          rw [σ.property.1 (s.map μ), R.affineSimplex_map, R.affineSimplex_def]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [v, R, selfConvexRetract, verts]; rfl
        rw [hEq]
        exact (XU.toSSetObjEquiv n σ.val (s.map μ)).property
      have hpt : (XU.toSSetObjEquiv n σ.val t).val = ∑ k, (t.map κ).weights k • (v k).val.val := by
        rw [σ.property.1 t, R.affineSimplex_def]
        have hmap := R.affineSimplex_map κ (fun k ↦ (v k).val.val) t
        rw [R.affineSimplex_def, R.affineSimplex_def] at hmap
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hmap.symm
        change t.weights i • (verts i).val = t.weights i • (v (κ i)).val.val
        rw [hκ i]
      rw [hpt]
      exact hv₀_cone v hv_good (t.map κ) r hr
    -- Factor `j_V ≫ c_aff.ι.app V ≫ S_aff.ι` through `TopCat.toSSet.map (W ↪ U)`.
    let inclW : TopCat.of ↥W ⟶ XU := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
    let facW : (S_skel_V V : SSet) ⟶ TopCat.toSSet.obj (TopCat.of ↥W) :=
      { app := fun n ↦ ↾fun σ ↦ ((TopCat.of ↥W).toSSetObjEquiv n).symm
          ⟨fun t ↦ ⟨XU.toSSetObjEquiv n σ.val t, hskel_in_W σ t⟩,
            (XU.toSSetObjEquiv n σ.val).continuous.subtype_mk _⟩
        naturality := fun n m θ ↦ by
          ext σ
          apply ((TopCat.of ↥W).toSSetObjEquiv m).injective
          ext t
          simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.ofHom_apply,
            Equiv.apply_symm_apply]
          have h1 := TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of ↥W) θ.unop
            (((TopCat.of ↥W).toSSetObjEquiv n).symm
              ⟨fun s ↦ ⟨XU.toSSetObjEquiv n σ.val s, hskel_in_W σ s⟩,
                (XU.toSSetObjEquiv n σ.val).continuous.subtype_mk _⟩) t
          have h2 := TopCat.toSSetObjEquiv_naturality_apply (X := XU) θ.unop σ.val t
          exact (congrArg (fun x : ↥W ↦ x.val.val) h1).trans
            (congrArg Subtype.val h2).symm }
    have hfacW : j_V ≫ c_aff.ι.app V ≫ S_aff.ι = facW ≫ TopCat.toSSet.map inclW := by
      ext n σ
      apply (XU.toSSetObjEquiv n).injective
      ext t
      simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, types_comp_apply]
      rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
      simp [facW, inclW, j_V, c_aff, Equiv.apply_symm_apply]; rfl
    have hW0 : IsZero (HFun.obj (TopCat.toSSet.obj (TopCat.of ↥W))) :=
      TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace ratMod (TopCat.of ↥W)
        (Nat.pos_iff_ne_zero.1 hp)
    calc
      HFun.map j_V ≫ (HFun.mapCocone c_aff).ι.app V ≫ HFun.map S_aff.ι
        = HFun.map (j_V ≫ c_aff.ι.app V ≫ S_aff.ι) := by
          simp only [Functor.mapCocone_ι_app, Functor.map_comp]
      _ = HFun.map facW ≫ HFun.map (TopCat.toSSet.map inclW) := by
          rw [hfacW, Functor.map_comp]
      _ = 0 := by
          rw [hW0.eq_of_tgt (HFun.map facW) 0, zero_comp]
  -- 6. Combine `hS_iso`, `hstr_hom`, `hstr_fac`, and `hSaff_zero` to conclude `H_p(U; ℚ) = 0`.
  have hSι_zero : HFun.map S.ι = 0 := by
    calc
      HFun.map S.ι
        = HFun.map strS ≫ HFun.map S.ι := by rw [hstr_hom, Category.id_comp]
      _ = HFun.map (strS ≫ S.ι) := (HFun.map_comp _ _).symm
      _ = HFun.map (strS_aff ≫ S_aff.ι) := by rw [hstr_fac]
      _ = HFun.map strS_aff ≫ HFun.map S_aff.ι := HFun.map_comp _ _
      _ = 0 := by rw [hSaff_zero, comp_zero]
  have : IsIso (HFun.map S.ι) := hS_iso
  change IsZero (HFun.obj (TopCat.toSSet.obj XU))
  rw [IsZero.iff_id_eq_zero]
  exact (cancel_epi (HFun.map S.ι)).1 (by rw [Category.comp_id, comp_zero, hSι_zero])

/-- **Relative singular homology vanishing**: if `Z ⊆ E` is closed, `CoveredByDiff Z m`, and
`m + q < dim_ℝ E`, then `H_q(E, E \ Z; ℚ) = 0`. -/
theorem isZero_relHomology_of_coveredByDiff {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Z : Set E} (hZ : IsClosed Z) {m q : ℕ} (hcov : CoveredByDiff Z m)
    (hdim : m + q < Module.finrank ℝ E) :
    IsZero ((TopPair.ofSubset (Zᶜ : Set (TopCat.of E))).singularHomology ratMod q) := by
  let P := TopPair.ofSubset (Zᶜ : Set (TopCat.of E))
  cases q with
  | zero =>
    obtain ⟨x₀, hx₀⟩ := hcov.nonempty_compl (by omega)
    have hE_pc : PathConnectedSpace P.fst := inferInstanceAs (PathConnectedSpace E)
    -- `H_0(Zᶜ) ⟶ H_0(E)` is an epimorphism via `pt ⟶ Zᶜ ⟶ E`.
    let ptMap : TopCat.of PUnit.{1} ⟶ P.snd := TopCat.ofHom ⟨fun _ ↦ ⟨x₀, hx₀⟩, continuous_const⟩
    have hcomp_iso : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj ratMod).map
        (ptMap ≫ P.map)) := by
      have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj ratMod).map (ptMap ≫ P.map) ≫
          P.fst.singularHomology₀ε ratMod) := by
        rw [TauCeti.singularHomologyMap_singularHomology₀ε ratMod (ptMap ≫ P.map)]
        infer_instance
      exact IsIso.of_isIso_comp_right
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj ratMod).map (ptMap ≫ P.map))
        (P.fst.singularHomology₀ε ratMod)
    have hmap_epi : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) ratMod 0) := by
      have : Epi (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj ratMod).map ptMap ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj ratMod).map P.map) := by
        rw [← Functor.map_comp]; infer_instance
      exact epi_of_epi (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj ratMod).map ptMap)
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj ratMod).map P.map)
    have hπ_zero : P.singularHomologyπ ratMod 0 = 0 :=
      (P.singularHomology_exact_space ratMod 0).epi_f_iff.mp hmap_epi
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_epi (P.singularHomologyπ ratMod 0)).1
      (by rw [Category.comp_id, comp_zero, hπ_zero])
  | succ k =>
    have hE_contr : ContractibleSpace ↥P.fst := inferInstanceAs (ContractibleSpace E)
    have hE_zero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj ratMod).obj
        P.fst) :=
      TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace ratMod P.fst (Nat.succ_ne_zero k)
    cases k with
    | zero =>
      have : PathConnectedSpace ↥P.snd :=
        pathConnectedSpace_compl_of_coveredByDiff (E := E) hcov (by omega)
      have hE_pc : PathConnectedSpace ↥P.fst := inferInstanceAs (PathConnectedSpace E)
      have hmap_iso : IsIso (SSet.homologyMap (TopCat.toSSet.map P.map) ratMod 0) := by
        have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj ratMod).map P.map ≫
            P.fst.singularHomology₀ε ratMod) := by
          rw [TauCeti.singularHomologyMap_singularHomology₀ε ratMod P.map]
          infer_instance
        exact IsIso.of_isIso_comp_right
          (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj ratMod).map P.map)
          (P.fst.singularHomology₀ε ratMod)
      have hδ0 : P.singularHomologyδ ratMod 1 0 rfl = 0 :=
        (P.singularHomology_exact_subspace ratMod 1 0 rfl).mono_g_iff.mp
          (inferInstanceAs (Mono (SSet.homologyMap (TopCat.toSSet.map P.map) ratMod 0)))
      exact (P.singularHomology_exact_relative ratMod 1 0 rfl).isZero_X₂
        (hE_zero.eq_of_src _ _) hδ0
    | succ r =>
      have hU_zero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (r + 1)).obj ratMod).obj
          P.snd) :=
        isZero_singularHomology_compl_of_coveredByDiff hZ hcov (Nat.succ_pos r) (by omega)
      exact (P.singularHomology_exact_relative ratMod (r + 2) (r + 1) rfl).isZero_X₂
        (hE_zero.eq_of_src _ _) (hU_zero.eq_of_tgt _ _)

/-- **Alexander duality vanishing for `closedCompactify`**: if `Z ⊆ E` is closed,
`CoveredByDiff Z m`, `m < p`, and `p + 2 ≤ dim_ℝ E`, then
`ℋ^p(SphereComp E; closedCompactify E Z, {∞}) = 0`. -/
theorem isZero_nbhdCohomology_closedCompactify_of_coveredByDiff {E : Type 0}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Z : Set E} (hZ : IsClosed Z) {m p : ℕ} (hcov : CoveredByDiff Z m)
    (hmp : m < p) (hp : p + 2 ≤ Module.finrank ℝ E) :
    IsZero (nbhdCohomology (TopCat.of (SphereComp E)) (closedCompactify E Z)
      {sphereInfty E} p) :=
  isZero_nbhdCohomology_of_isZero_relHomology hZ hp
    (isZero_relHomology_of_coveredByDiff hZ hcov (by omega))

/-- **Alexander duality vanishing for compact subsets**: if `Z ⊆ E` is compact,
`CoveredByDiff Z m`, `m < p`, and `p + 2 ≤ dim_ℝ E`, then `ℋ^p(E; Z, ∅) = 0`. -/
theorem isZero_nbhdCohomology_isCompact_of_coveredByDiff {E : Type 0}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Z : Set E} (hZ : IsCompact Z) {m p : ℕ} (hcov : CoveredByDiff Z m)
    (hmp : m < p) (hp : p + 2 ≤ Module.finrank ℝ E) :
    IsZero (nbhdCohomology (TopCat.of E) Z ∅ p) :=
  isZero_nbhdCohomology_of_isCompact_of_isZero_relHomology hZ hp
    (isZero_relHomology_of_coveredByDiff hZ.isClosed hcov (by omega))

end HomologyVanishing

end AlgebraicGeometry

end
