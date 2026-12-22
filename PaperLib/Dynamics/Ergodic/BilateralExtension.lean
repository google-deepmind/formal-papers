module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Nat

/-!
# Rokhlin's Bilateral Natural Extension

This file constructs Rokhlin's bilateral natural invertible extension `(BilateralExtension T,
bilateralShift T, bilateralExtensionMeasure hT)` of a measure-preserving endomorphism `T : X → X`
on a standard Borel probability space `(X, μ)` (Rokhlin, 1961), proves uniqueness of the lifted
probability measure from its coordinate marginals, establishes shift-invariance and factor
semiconjugacy, and proves that ergodicity of `(T, μ)` lifts to ergodicity of
`(bilateralShift T, bilateralExtensionMeasure hT)`.

## Main declarations

- `MeasureTheory.bilateralOrbitSet`: the subset `{x : ℤ → X | ∀ k : ℤ, T (x k) = x (k + 1)}` of
  two-sided `T`-orbits.
- `MeasureTheory.BilateralExtension`: the subtype of two-sided `T`-orbits, equipped with the
  subspace measurable structure from `ℤ → X`.
- `MeasureTheory.bilateralShift`, `MeasureTheory.bilateralShiftInv`,
  `MeasureTheory.bilateralShiftEquiv`, `MeasureTheory.bilateralShiftMeasurableEquiv`: the
  invertible left shift `(x ↦ fun k ↦ x (k + 1))` and its measurable equivalence structure.
- `MeasureTheory.bilateralProj`: the coordinate-$k$ factor projection `x ↦ x.1 k`, with
  `bilateralProj_semiconj` (`bilateralProj T k (bilateralShift T x) = T (bilateralProj T k x)`).
- `MeasureTheory.bilateralExtensionMeasure`: the canonical probability measure on
  `BilateralExtension T` constructed via Kolmogorov projective extension (`TauCeti.Measure`),
  with `isProbabilityMeasure_bilateralExtensionMeasure`, `measurePreserving_bilateralProj`,
  `measurePreserving_bilateralShift`, `measurePreserving_bilateralShiftInv`, and
  `bilateralExtensionMeasure_unique`.
- `MeasureTheory.Ergodic.bilateralShift` and `MeasureTheory.ergodic_bilateralShift_iff`: ergodicity
  of `T` with respect to `μ` is equivalent to ergodicity of `bilateralShift T` with respect to
  `bilateralExtensionMeasure hT`.
- Nontrivial positive and negative witnesses on `Bool`: `ergodic_bilateralShift_const_dirac`,
  `not_ergodic_bilateralShift_id_uniformBool`.

## References

* Damla Buldağ, Bhishan Jacelon, Dominik Kwietniak, *Even the vague specification property
  implies density of ergodic measures*, arXiv:2501.17820 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Function MeasurableSpace MeasureTheory Preorder Set
open scoped ENNReal

namespace MeasureTheory

/-! ### Bilateral orbit carrier, shift, and factor projections -/

section Carrier

variable {X : Type*}

/-- The subset of two-sided `T`-orbits `{x : ℤ → X | ∀ k : ℤ, T (x k) = x (k + 1)}`. -/
@[expose] def bilateralOrbitSet (T : X → X) : Set (ℤ → X) :=
  {x | ∀ k : ℤ, T (x k) = x (k + 1)}

/-- Definitional unfolding of `bilateralOrbitSet`. -/
theorem bilateralOrbitSet_def (T : X → X) :
    bilateralOrbitSet T = {x : ℤ → X | ∀ k : ℤ, T (x k) = x (k + 1)} := rfl

@[simp, grind =]
theorem mem_bilateralOrbitSet_iff {T : X → X} {x : ℤ → X} :
    x ∈ bilateralOrbitSet T ↔ ∀ k : ℤ, T (x k) = x (k + 1) := Iff.rfl

/-- Rokhlin's bilateral natural extension carrier of a self-map `T : X → X`: the subtype of
two-sided orbits `x : ℤ → X` satisfying `T (x k) = x (k + 1)` for all `k : ℤ`. -/
abbrev BilateralExtension (T : X → X) : Type _ :=
  bilateralOrbitSet T

/-- The left shift `x ↦ (k ↦ x (k + 1))` on `BilateralExtension T`. -/
@[expose] def bilateralShift (T : X → X) (x : BilateralExtension T) : BilateralExtension T :=
  ⟨fun k ↦ x.val (k + 1), fun k ↦ x.property (k + 1)⟩

/-- Definitional unfolding of `bilateralShift`. -/
theorem bilateralShift_def (T : X → X) (x : BilateralExtension T) :
    bilateralShift T x = ⟨fun k ↦ x.val (k + 1), fun k ↦ x.property (k + 1)⟩ := rfl

@[simp, grind =]
theorem bilateralShift_apply_val (T : X → X) (x : BilateralExtension T) (k : ℤ) :
    (bilateralShift T x).val k = x.val (k + 1) := rfl

/-- The right shift `x ↦ (k ↦ x (k - 1))` on `BilateralExtension T`, inverse to
`bilateralShift T`. -/
@[expose] def bilateralShiftInv (T : X → X) (x : BilateralExtension T) : BilateralExtension T :=
  ⟨fun k ↦ x.val (k - 1), fun k ↦ by simpa [sub_add_cancel] using x.property (k - 1)⟩

/-- Definitional unfolding of `bilateralShiftInv`. -/
theorem bilateralShiftInv_def (T : X → X) (x : BilateralExtension T) :
    bilateralShiftInv T x =
      ⟨fun k ↦ x.val (k - 1), fun k ↦ by simpa [sub_add_cancel] using x.property (k - 1)⟩ := rfl

@[simp, grind =]
theorem bilateralShiftInv_apply_val (T : X → X) (x : BilateralExtension T) (k : ℤ) :
    (bilateralShiftInv T x).val k = x.val (k - 1) := rfl

/-- The bilateral shift as an equivalence `BilateralExtension T ≃ BilateralExtension T`. -/
@[expose] def bilateralShiftEquiv (T : X → X) : BilateralExtension T ≃ BilateralExtension T where
  toFun := bilateralShift T
  invFun := bilateralShiftInv T
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp

/-- Definitional unfolding of `bilateralShiftEquiv`. -/
theorem bilateralShiftEquiv_def (T : X → X) :
    (bilateralShiftEquiv T : BilateralExtension T → BilateralExtension T) = bilateralShift T := rfl

@[simp, grind =]
theorem bilateralShiftEquiv_apply (T : X → X) (x : BilateralExtension T) :
    bilateralShiftEquiv T x = bilateralShift T x := rfl

@[simp, grind =]
theorem bilateralShiftEquiv_symm_apply (T : X → X) (x : BilateralExtension T) :
    (bilateralShiftEquiv T).symm x = bilateralShiftInv T x := rfl

@[simp, grind =]
theorem bilateralShift_bilateralShiftInv (T : X → X) (x : BilateralExtension T) :
    bilateralShift T (bilateralShiftInv T x) = x :=
  (bilateralShiftEquiv T).apply_symm_apply x

@[simp, grind =]
theorem bilateralShiftInv_bilateralShift (T : X → X) (x : BilateralExtension T) :
    bilateralShiftInv T (bilateralShift T x) = x :=
  (bilateralShiftEquiv T).symm_apply_apply x

/-- Forward iterates of `bilateralShift T` translate coordinates by `+ n`. -/
@[simp, grind =]
theorem bilateralShift_iterate_val (T : X → X) (n : ℕ) (x : BilateralExtension T) (k : ℤ) :
    ((bilateralShift T)^[n] x).val k = x.val (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', bilateralShift_apply_val, ih]
    exact congrArg x.val (by omega)

/-- Backward iterates of `bilateralShiftInv T` translate coordinates by `- n`. -/
@[simp, grind =]
theorem bilateralShiftInv_iterate_val (T : X → X) (n : ℕ) (x : BilateralExtension T) (k : ℤ) :
    ((bilateralShiftInv T)^[n] x).val k = x.val (k - n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', bilateralShiftInv_apply_val, ih]
    exact congrArg x.val (by omega)

/-- Forward iterates of `T` advance coordinates along a two-sided orbit. -/
theorem bilateralExtension_iterate_val {T : X → X} (x : BilateralExtension T) (k : ℤ) (n : ℕ) :
    T^[n] (x.val k) = x.val (k + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, x.property (k + n)]
    exact congrArg x.val (by omega)

/-- The coordinate-`k` projection `BilateralExtension T → X`. -/
@[expose] def bilateralProj (T : X → X) (k : ℤ) (x : BilateralExtension T) : X :=
  x.val k

/-- Definitional unfolding of `bilateralProj`. -/
theorem bilateralProj_def (T : X → X) (k : ℤ) (x : BilateralExtension T) :
    bilateralProj T k x = x.val k := rfl

@[simp, grind =]
theorem bilateralProj_apply (T : X → X) (k : ℤ) (x : BilateralExtension T) :
    bilateralProj T k x = x.val k := rfl

/-- Evaluating `bilateralProj T k` on a shifted orbit shifts the coordinate index by `+ 1`. -/
theorem bilateralProj_bilateralShift (T : X → X) (k : ℤ) (x : BilateralExtension T) :
    bilateralProj T k (bilateralShift T x) = bilateralProj T (k + 1) x := rfl

/-- Evaluating `bilateralProj T k` on a back-shifted orbit shifts the coordinate index by `- 1`. -/
theorem bilateralProj_bilateralShiftInv (T : X → X) (k : ℤ) (x : BilateralExtension T) :
    bilateralProj T k (bilateralShiftInv T x) = bilateralProj T (k - 1) x := rfl

/-- **Factor semiconjugacy.** Each coordinate projection intertwines `bilateralShift T` with `T`. -/
theorem bilateralProj_semiconj (T : X → X) (k : ℤ) :
    Semiconj (bilateralProj T k) (bilateralShift T) T :=
  fun x ↦ (x.property k).symm

/-- Iterated factor semiconjugacy between `(bilateralShift T)^[n]` and `T^[n]`. -/
theorem bilateralProj_semiconj_iterate (T : X → X) (k : ℤ) (n : ℕ) :
    Semiconj (bilateralProj T k) ((bilateralShift T)^[n]) (T^[n]) :=
  (bilateralProj_semiconj T k).iterate_right n

/-- Relation between coordinate projections at two ordered indices `j ≤ k`. -/
theorem bilateralProj_eq_iterate_of_le {T : X → X} {j k : ℤ} (hjk : j ≤ k)
    (x : BilateralExtension T) :
    bilateralProj T k x = T^[(k - j).toNat] (bilateralProj T j x) := by
  rw [bilateralProj_apply, bilateralProj_apply, bilateralExtension_iterate_val]
  exact congrArg x.val (by omega)

end Carrier

/-! ### Measurable structure and generating π-system of single-coordinate cylinders -/

section MeasurableStructure

variable {X : Type*} [MeasurableSpace X]

/-- Each coordinate projection `bilateralProj T k` is measurable. -/
@[fun_prop]
theorem measurable_bilateralProj (T : X → X) (k : ℤ) : Measurable (bilateralProj T k) :=
  (measurable_pi_apply k).comp measurable_subtypeVal

/-- The left shift `bilateralShift T` is measurable. -/
@[fun_prop]
theorem measurable_bilateralShift (T : X → X) : Measurable (bilateralShift T) :=
  (Measurable.of_eval fun k ↦ measurable_bilateralProj T (k + 1)).subtype_mk

/-- The right shift `bilateralShiftInv T` is measurable. -/
@[fun_prop]
theorem measurable_bilateralShiftInv (T : X → X) : Measurable (bilateralShiftInv T) :=
  (Measurable.of_eval fun k ↦ measurable_bilateralProj T (k - 1)).subtype_mk

/-- The bilateral shift as a measurable equivalence
`BilateralExtension T ≃ᵐ BilateralExtension T`. -/
@[expose] def bilateralShiftMeasurableEquiv (T : X → X) :
    BilateralExtension T ≃ᵐ BilateralExtension T where
  toEquiv := bilateralShiftEquiv T
  measurable_toFun := measurable_bilateralShift T
  measurable_invFun := measurable_bilateralShiftInv T

/-- Definitional unfolding of `bilateralShiftMeasurableEquiv`. -/
theorem bilateralShiftMeasurableEquiv_def (T : X → X) :
    (bilateralShiftMeasurableEquiv T : BilateralExtension T → BilateralExtension T) =
      bilateralShift T := rfl

@[simp, grind =]
theorem bilateralShiftMeasurableEquiv_apply (T : X → X) (x : BilateralExtension T) :
    bilateralShiftMeasurableEquiv T x = bilateralShift T x := rfl

@[simp, grind =]
theorem bilateralShiftMeasurableEquiv_symm_apply (T : X → X) (x : BilateralExtension T) :
    (bilateralShiftMeasurableEquiv T).symm x = bilateralShiftInv T x := rfl

/-- The family of single-coordinate measurable cylinders `(bilateralProj T k) ⁻¹' s`. -/
private def bilateralCylinders (T : X → X) : Set (Set (BilateralExtension T)) :=
  {E | ∃ (k : ℤ) (s : Set X), MeasurableSet s ∧ E = bilateralProj T k ⁻¹' s}

omit [MeasurableSpace X] in
/-- Every single-coordinate cylinder at time `k` is also a cylinder at any earlier time `j ≤ k`. -/
private lemma bilateralProj_preimage_eq_of_le {T : X → X} {j k : ℤ} (hjk : j ≤ k) (s : Set X) :
    bilateralProj T k ⁻¹' s = bilateralProj T j ⁻¹' ((T^[(k - j).toNat]) ⁻¹' s) := by
  ext x
  simp only [Set.mem_preimage]
  rw [bilateralProj_eq_iterate_of_le hjk x]

/-- When `T` is measurable, `bilateralCylinders T` is a π-system. -/
private lemma isPiSystem_bilateralCylinders {T : X → X} (hT : Measurable T) :
    IsPiSystem (bilateralCylinders T) := by
  rintro E₁ ⟨k₁, s₁, hs₁, rfl⟩ E₂ ⟨k₂, s₂, hs₂, rfl⟩ _
  let j : ℤ := min k₁ k₂
  refine ⟨j, (T^[(k₁ - j).toNat] ⁻¹' s₁) ∩ (T^[(k₂ - j).toNat] ⁻¹' s₂),
    ((hT.iterate _ hs₁).inter (hT.iterate _ hs₂)), ?_⟩
  rw [preimage_inter, ← bilateralProj_preimage_eq_of_le (min_le_left k₁ k₂) s₁,
    ← bilateralProj_preimage_eq_of_le (min_le_right k₁ k₂) s₂]

/-- The σ-algebra on `BilateralExtension T` is generated by `bilateralCylinders T`. -/
private lemma measurableSpace_bilateralExtension_eq_generateFrom (T : X → X) :
    (inferInstance : MeasurableSpace (BilateralExtension T)) =
      generateFrom (bilateralCylinders T) := by
  apply le_antisymm
  · change MeasurableSpace.comap (Subtype.val : BilateralExtension T → ℤ → X)
        (⨆ k : ℤ, MeasurableSpace.comap (fun x : ℤ → X ↦ x k) ‹MeasurableSpace X›) ≤ _
    rw [comap_iSup]
    refine iSup_le fun k ↦ ?_
    rw [comap_comp]
    intro E hE
    rcases hE with ⟨s, hs, rfl⟩
    exact measurableSet_generateFrom ⟨k, s, hs, rfl⟩
  · refine generateFrom_le ?_
    rintro E ⟨k, s, hs, rfl⟩
    exact (measurable_bilateralProj T k) hs

/-- Two finite measures on `BilateralExtension T` that agree on all nonpositive-time coordinate
marginals are equal. -/
private lemma eq_of_map_bilateralProj_eq {T : X → X} (hT : Measurable T)
    {ν₁ ν₂ : Measure (BilateralExtension T)} [IsFiniteMeasure ν₁]
    (h_univ : ν₁ univ = ν₂ univ)
    (h_proj : ∀ k : ℤ, k ≤ 0 → ν₁.map (bilateralProj T k) = ν₂.map (bilateralProj T k)) :
    ν₁ = ν₂ := by
  apply ext_of_generate_finite (bilateralCylinders T)
    (measurableSpace_bilateralExtension_eq_generateFrom T)
    (isPiSystem_bilateralCylinders hT) _ h_univ
  rintro E ⟨k, s, hs, rfl⟩
  let j : ℤ := min k 0
  have hjk : j ≤ k := min_le_left k 0
  have hj0 : j ≤ 0 := min_le_right k 0
  rw [bilateralProj_preimage_eq_of_le hjk s]
  have hs' : MeasurableSet (T^[(k - j).toNat] ⁻¹' s) := hT.iterate _ hs
  have hmap := h_proj j hj0
  calc ν₁ (bilateralProj T j ⁻¹' (T^[(k - j).toNat] ⁻¹' s))
      = (ν₁.map (bilateralProj T j)) (T^[(k - j).toNat] ⁻¹' s) :=
        (Measure.map_apply (measurable_bilateralProj T j) hs').symm
    _ = (ν₂.map (bilateralProj T j)) (T^[(k - j).toNat] ⁻¹' s) := by rw [hmap]
    _ = ν₂ (bilateralProj T j ⁻¹' (T^[(k - j).toNat] ⁻¹' s)) :=
        Measure.map_apply (measurable_bilateralProj T j) hs'

end MeasurableStructure

/-! ### Projective construction and uniqueness of Rokhlin's natural extension measure -/

section NaturalExtensionMeasure

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- Embedding of a single point `x : X` into a finite backward-indexed trajectory
`j ↦ T^[n - j] x` on `Finset.Iic n`. -/
private def backwardPrefixMap (T : X → X) (n : ℕ) (x : X) : ∀ _ : Finset.Iic n, X :=
  fun j ↦ T^[n - j.val] x

omit [StandardBorelSpace X] in
private lemma measurable_backwardPrefixMap {T : X → X} (hT : Measurable T) (n : ℕ) :
    Measurable (backwardPrefixMap T n) :=
  Measurable.of_eval fun j ↦ hT.iterate (n - j.val)

/-- The coherent prefix probability law on `∀ i : Finset.Iic n, X` induced by a `T`-invariant
measure `μ` on `X`. -/
private noncomputable def backwardPrefixMeasure (T : X → X) (μ : Measure X) (n : ℕ) :
    Measure (∀ _ : Finset.Iic n, X) :=
  μ.map (backwardPrefixMap T n)

omit [StandardBorelSpace X] in
private lemma backwardPrefixMeasure_coherent {T : X → X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) (n : ℕ) :
    (backwardPrefixMeasure T μ (n + 1)).map (frestrictLe₂ (π := fun _ : ℕ ↦ X) n.le_succ) =
      backwardPrefixMeasure T μ n := by
  rw [backwardPrefixMeasure, backwardPrefixMeasure,
    Measure.map_map (measurable_frestrictLe₂ (X := fun _ : ℕ ↦ X) n.le_succ)
      (measurable_backwardPrefixMap hT.measurable _)]
  have hcomp : frestrictLe₂ (π := fun _ : ℕ ↦ X) n.le_succ ∘ backwardPrefixMap T (n + 1) =
      backwardPrefixMap T n ∘ T := by
    ext x j
    simp only [Function.comp_apply, frestrictLe₂_apply, backwardPrefixMap]
    have hj : j.val ≤ n := Finset.mem_Iic.mp j.property
    have hsub : n + 1 - j.val = (n - j.val) + 1 := by omega
    rw [hsub, iterate_succ_apply]
  rw [hcomp, ← Measure.map_map (measurable_backwardPrefixMap hT.measurable n) hT.measurable,
    hT.map_eq]

/-- The projective limit probability measure on `ℕ → X` realizing the backward prefix laws
`backwardPrefixMeasure T μ n`. -/
private noncomputable def backwardPathMeasure {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) : Measure (ℕ → X) :=
  have _ : ∀ n : ℕ, IsProbabilityMeasure (backwardPrefixMeasure T μ n) :=
    fun _ ↦ inferInstanceAs (IsProbabilityMeasure (μ.map _))
  Classical.choose
    (TauCeti.Measure.exists_map_frestrictLe_eq (X := fun _ : ℕ ↦ X)
      (backwardPrefixMeasure T μ) (backwardPrefixMeasure_coherent hT))

private lemma backwardPathMeasure_spec {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    IsProbabilityMeasure (backwardPathMeasure hT) ∧
      ∀ n : ℕ, (backwardPathMeasure hT).map (frestrictLe n) = backwardPrefixMeasure T μ n := by
  have _ : ∀ n : ℕ, IsProbabilityMeasure (backwardPrefixMeasure T μ n) :=
    fun _ ↦ inferInstanceAs (IsProbabilityMeasure (μ.map _))
  exact Classical.choose_spec
    (TauCeti.Measure.exists_map_frestrictLe_eq (X := fun _ : ℕ ↦ X)
      (backwardPrefixMeasure T μ) (backwardPrefixMeasure_coherent hT))

/-- The measurable set of valid backward `T`-orbits
`{y : ℕ → X | ∀ n : ℕ, T (y (n + 1)) = y n}`. -/
private def backwardOrbitSet (T : X → X) : Set (ℕ → X) :=
  {y | ∀ n : ℕ, T (y (n + 1)) = y n}

private lemma measurableSet_backwardOrbitSet {T : X → X} (hT : Measurable T) :
    MeasurableSet (backwardOrbitSet T) := by
  have hset : backwardOrbitSet T = ⋂ n : ℕ, {y : ℕ → X | T (y (n + 1)) = y n} := by
    ext y; simp [backwardOrbitSet]
  rw [hset]
  exact MeasurableSet.iInter fun n ↦
    measurableSet_eq_fun (hT.comp (measurable_pi_apply (n + 1))) (measurable_pi_apply n)

private lemma backwardPathMeasure_backwardOrbitSet_compl {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) :
    backwardPathMeasure hT (backwardOrbitSet T)ᶜ = 0 := by
  have hspec := backwardPathMeasure_spec hT
  have hcompl : (backwardOrbitSet T)ᶜ = ⋃ n : ℕ, {y : ℕ → X | T (y (n + 1)) ≠ y n} := by
    ext y; simp [backwardOrbitSet]
  rw [hcompl, measure_iUnion_null_iff]
  intro n
  let S : Set (∀ _ : Finset.Iic (n + 1), X) :=
    {z | T (z ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩) ≠ z ⟨n, Finset.mem_Iic.mpr n.le_succ⟩}
  have hSm : MeasurableSet S :=
    (measurableSet_eq_fun
      (hT.measurable.comp (measurable_pi_apply _)) (measurable_pi_apply _)).compl
  have hpre : {y : ℕ → X | T (y (n + 1)) ≠ y n} =
      frestrictLe (π := fun _ : ℕ ↦ X) (n + 1) ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply (measurable_frestrictLe (n + 1)) hSm, hspec.2 (n + 1),
    backwardPrefixMeasure, Measure.map_apply (measurable_backwardPrefixMap hT.measurable _) hSm]
  have hempty : backwardPrefixMap T (n + 1) ⁻¹' S = ∅ := by
    ext x
    simp [S, backwardPrefixMap]
  rw [hempty, measure_empty]

private lemma backwardPathMeasure_backwardOrbitSet {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) :
    backwardPathMeasure hT (backwardOrbitSet T) = 1 := by
  have _ : IsProbabilityMeasure (backwardPathMeasure hT) := (backwardPathMeasure_spec hT).1
  have hmeas := measurableSet_backwardOrbitSet hT.measurable
  have hcompl := backwardPathMeasure_backwardOrbitSet_compl hT
  have hadd := measure_add_measure_compl hmeas (μ := backwardPathMeasure hT)
  rw [hcompl, add_zero, measure_univ] at hadd
  exact hadd

/-- Extend a valid backward orbit `y ∈ backwardOrbitSet T` to a two-sided orbit in
`BilateralExtension T`, setting `x (-n) = y n` and `x n = T^[n] (y 0)`. -/
private def backwardOrbitToBilateral (T : X → X) (y : backwardOrbitSet T) :
    BilateralExtension T :=
  ⟨fun k ↦ match k with
      | Int.ofNat n => T^[n] (y.val 0)
      | Int.negSucc m => y.val (m + 1),
    fun k ↦ by
      cases k with
      | ofNat n =>
        change T (T^[n] (y.val 0)) = T^[n + 1] (y.val 0)
        rw [iterate_succ_apply']
      | negSucc m =>
        cases m with
        | zero =>
          change T (y.val 1) = T^[0] (y.val 0)
          simpa using y.property 0
        | succ m =>
          have hstep : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
          rw [hstep]
          exact y.property (m + 1)⟩

omit [StandardBorelSpace X] in
private lemma measurable_backwardOrbitToBilateral {T : X → X} (hT : Measurable T) :
    Measurable (backwardOrbitToBilateral T) := by
  refine Measurable.subtype_mk (Measurable.of_eval (f := fun y : backwardOrbitSet T ↦
    (backwardOrbitToBilateral T y).val) fun k ↦ ?_)
  cases k with
  | ofNat n =>
    exact (hT.iterate n).comp ((measurable_pi_apply 0).comp measurable_subtypeVal)
  | negSucc m =>
    exact (measurable_pi_apply (m + 1)).comp measurable_subtypeVal

/-- **Rokhlin's natural extension probability measure.** Given a measure-preserving map `T : X → X`
on a standard Borel probability space `(X, μ)`, `bilateralExtensionMeasure hT` is the unique
probability measure on `BilateralExtension T` whose coordinate projections all have law `μ`. -/
noncomputable def bilateralExtensionMeasure {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) : Measure (BilateralExtension T) :=
  ((backwardPathMeasure hT).comap (Subtype.val : backwardOrbitSet T → ℕ → X)).map
    (backwardOrbitToBilateral T)

/-- `bilateralExtensionMeasure hT` is a probability measure. -/
instance isProbabilityMeasure_bilateralExtensionMeasure {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) :
    IsProbabilityMeasure (bilateralExtensionMeasure hT) := by
  constructor
  rw [bilateralExtensionMeasure,
    Measure.map_apply (measurable_backwardOrbitToBilateral hT.measurable) MeasurableSet.univ,
    preimage_univ,
    Measure.comap_apply _ Subtype.val_injective
      (fun s hs ↦ (MeasurableEmbedding.subtypeVal
        (measurableSet_backwardOrbitSet hT.measurable)).measurableSet_image.mpr hs)
      _ MeasurableSet.univ,
    Subtype.coe_image_univ, backwardPathMeasure_backwardOrbitSet hT]

private lemma map_bilateralProj_neg_nat {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (n : ℕ) :
    (bilateralExtensionMeasure hT).map (bilateralProj T (-(n : ℤ))) = μ := by
  have hspec := backwardPathMeasure_spec hT
  have hmeas_b := measurable_backwardOrbitToBilateral hT.measurable
  have hmeas_o := measurableSet_backwardOrbitSet hT.measurable
  have hproj_eq : bilateralProj T (-(n : ℤ)) ∘ backwardOrbitToBilateral T =
      (fun y : ℕ → X ↦ y n) ∘ (Subtype.val : backwardOrbitSet T → ℕ → X) := by
    ext y
    cases n with
    | zero => rfl
    | succ m => rfl
  rw [bilateralExtensionMeasure,
    Measure.map_map (measurable_bilateralProj T (-(n : ℤ))) hmeas_b,
    hproj_eq, ← Measure.map_map (measurable_pi_apply n) measurable_subtypeVal]
  have hcomap : ((backwardPathMeasure hT).comap
      (Subtype.val : backwardOrbitSet T → ℕ → X)).map Subtype.val =
      (backwardPathMeasure hT).restrict (backwardOrbitSet T) := by
    ext s hs
    rw [Measure.map_apply measurable_subtypeVal hs,
      Measure.comap_apply _ Subtype.val_injective
        (fun t ht ↦ (MeasurableEmbedding.subtypeVal hmeas_o).measurableSet_image.mpr ht)
        _ (measurable_subtypeVal hs),
      Subtype.image_preimage_coe, Measure.restrict_apply hs, inter_comm]
  have hrestrict : (backwardPathMeasure hT).restrict (backwardOrbitSet T) =
      backwardPathMeasure hT :=
    Measure.restrict_eq_self_of_ae_mem
      (by rw [ae_iff]; exact backwardPathMeasure_backwardOrbitSet_compl hT)
  rw [hcomap, hrestrict]
  let ev : (∀ _ : Finset.Iic n, X) → X := fun z ↦ z ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have hev : Measurable ev :=
    measurable_pi_apply (⟨n, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n)
  have heval : (fun y : ℕ → X ↦ y n) = ev ∘ frestrictLe (π := fun _ : ℕ ↦ X) n := rfl
  rw [heval, ← Measure.map_map hev (measurable_frestrictLe (X := fun _ : ℕ ↦ X) n), hspec.2 n,
    backwardPrefixMeasure, Measure.map_map hev (measurable_backwardPrefixMap hT.measurable n)]
  have hid : ev ∘ backwardPrefixMap T n = id := by
    ext x
    simp [ev, backwardPrefixMap]
  rw [hid, Measure.map_id]

/-- **Factor measure preservation.** For every coordinate `k : ℤ`, `bilateralProj T k` is a
measure-preserving factor from `(BilateralExtension T, bilateralExtensionMeasure hT)` onto
`(X, μ)`. -/
theorem measurePreserving_bilateralProj {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (k : ℤ) :
    MeasurePreserving (bilateralProj T k) (bilateralExtensionMeasure hT) μ := by
  refine ⟨measurable_bilateralProj T k, ?_⟩
  cases k with
  | ofNat n =>
    have hcomp : bilateralProj T (Int.ofNat n) = T^[n] ∘ bilateralProj T 0 := by
      ext x
      simpa [Function.comp_apply] using (bilateralProj_eq_iterate_of_le (Nat.cast_nonneg n) x)
    rw [hcomp, ← Measure.map_map (hT.measurable.iterate n) (measurable_bilateralProj T 0),
      show (0 : ℤ) = -((0 : ℕ) : ℤ) from rfl, map_bilateralProj_neg_nat hT 0,
      (hT.iterate n).map_eq]
  | negSucc m =>
    exact map_bilateralProj_neg_nat hT (m + 1)

/-- **Uniqueness of the bilateral natural extension measure.** Any probability measure `ν` on
`BilateralExtension T` whose nonpositive-time coordinate projections all have law `μ` coincides
with `bilateralExtensionMeasure hT`. -/
theorem bilateralExtensionMeasure_unique {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {ν : Measure (BilateralExtension T)} [IsProbabilityMeasure ν]
    (hν : ∀ k : ℤ, k ≤ 0 → ν.map (bilateralProj T k) = μ) :
    ν = bilateralExtensionMeasure hT := by
  refine eq_of_map_bilateralProj_eq hT.measurable (by simp) fun k hk ↦ ?_
  rw [hν k hk, (measurePreserving_bilateralProj hT k).map_eq]

/-- **Shift invariance.** The bilateral left shift preserves `bilateralExtensionMeasure hT`. -/
theorem measurePreserving_bilateralShift {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    MeasurePreserving (bilateralShift T)
      (bilateralExtensionMeasure hT) (bilateralExtensionMeasure hT) := by
  refine ⟨measurable_bilateralShift T, ?_⟩
  apply bilateralExtensionMeasure_unique hT
  intro k _
  rw [Measure.map_map (measurable_bilateralProj T k) (measurable_bilateralShift T)]
  have hcomp : bilateralProj T k ∘ bilateralShift T = bilateralProj T (k + 1) := rfl
  rw [hcomp, (measurePreserving_bilateralProj hT (k + 1)).map_eq]

/-- **Inverse shift invariance.** The bilateral right shift preserves
`bilateralExtensionMeasure hT`. -/
theorem measurePreserving_bilateralShiftInv {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    MeasurePreserving (bilateralShiftInv T)
      (bilateralExtensionMeasure hT) (bilateralExtensionMeasure hT) :=
  (measurePreserving_bilateralShift hT).symm (bilateralShiftMeasurableEquiv T)

end NaturalExtensionMeasure

/-! ### Ergodicity equivalence between `(T, μ)` and its bilateral natural extension -/

section Ergodicity

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- **Ergodicity lift (Rokhlin).** If `T` is ergodic with respect to a probability measure `μ` on a
standard Borel space `X`, then `bilateralShift T` is ergodic with respect to
`bilateralExtensionMeasure hT.toMeasurePreserving`. -/
theorem Ergodic.bilateralShift {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) :
    Ergodic (MeasureTheory.bilateralShift T)
      (bilateralExtensionMeasure hT.toMeasurePreserving) := by
  apply Ergodic.of_mem_extremePoints
  rw [mem_extremePoints_iff_left]
  refine ⟨⟨measurePreserving_bilateralShift hT.toMeasurePreserving, inferInstance⟩, ?_⟩
  rintro ν₁ ⟨hν₁_mp, hν₁_prob⟩ ν₂ ⟨hν₂_mp, hν₂_prob⟩ ⟨a, b, ha, hb, hab, hcomb⟩
  have h_ext := hT.mem_extremePoints
  rw [mem_extremePoints_iff_left] at h_ext
  have h_proj_inv : ∀ (ν : Measure (BilateralExtension T)),
      MeasurePreserving (MeasureTheory.bilateralShift T) ν ν →
      ∀ k : ℤ, MeasurePreserving T (ν.map (bilateralProj T k)) (ν.map (bilateralProj T k)) := by
    intro ν hν k
    refine ⟨hT.measurable, ?_⟩
    rw [Measure.map_map hT.measurable (measurable_bilateralProj T k)]
    have hsemi : T ∘ bilateralProj T k = bilateralProj T k ∘ MeasureTheory.bilateralShift T := by
      ext x
      exact (bilateralProj_semiconj T k x).symm
    rw [hsemi, ← Measure.map_map (measurable_bilateralProj T k) (measurable_bilateralShift T),
      hν.map_eq]
  apply bilateralExtensionMeasure_unique hT.toMeasurePreserving
  intro k _
  have hmap_comb :
      a • ν₁.map (bilateralProj T k) + b • ν₂.map (bilateralProj T k) = μ := by
    have h1 := congrArg (Measure.map (bilateralProj T k)) hcomb
    rw [Measure.map_add _ _ (measurable_bilateralProj T k),
      Measure.map_smul _ (measurable_bilateralProj T k).aemeasurable,
      Measure.map_smul _ (measurable_bilateralProj T k).aemeasurable,
      (measurePreserving_bilateralProj hT.toMeasurePreserving k).map_eq] at h1
    exact h1
  exact h_ext.2 (ν₁.map (bilateralProj T k)) ⟨h_proj_inv ν₁ hν₁_mp k, inferInstance⟩
    (ν₂.map (bilateralProj T k)) ⟨h_proj_inv ν₂ hν₂_mp k, inferInstance⟩
    ⟨a, b, ha, hb, hab, hmap_comb⟩

/-- **Ergodicity equivalence.** A measure-preserving map `T` on a standard Borel probability space
`(X, μ)` is ergodic if and only if its bilateral natural extension shift `bilateralShift T` is
ergodic with respect to `bilateralExtensionMeasure hT`. -/
theorem ergodic_bilateralShift_iff {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    Ergodic (bilateralShift T) (bilateralExtensionMeasure hT) ↔ Ergodic T μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.bilateralShift⟩
  exact (measurePreserving_bilateralProj hT 0).ergodic_of_ergodic_semiconj h hT.measurable
    (bilateralProj_semiconj T 0)

end Ergodicity

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- **Positive witness (non-invertible endomorphism).** On the nontrivial standard Borel space
`Bool`, the non-invertible constant map `fun _ ↦ true` preserves `Measure.dirac true` and is
ergodic, so its bilateral shift is ergodic with respect to its bilateral natural extension
measure. -/
theorem ergodic_bilateralShift_const_dirac :
    let T : Bool → Bool := fun _ ↦ true
    let hT : MeasurePreserving T (Measure.dirac true) (Measure.dirac true) :=
      ⟨measurable_const, by simp [T]⟩
    Ergodic (bilateralShift T) (bilateralExtensionMeasure hT) := by
  intro T hT
  have hErg : Ergodic T (Measure.dirac true) := by
    refine ⟨hT, PreErgodic.of_preimage_eq hT.quasiMeasurePreserving fun s hs _ ↦ ?_⟩
    rw [Filter.eventuallyEmptyOrUniv_iff]
    by_cases hmem : true ∈ s
    · left
      simp [hmem]
    · right
      simp [hmem]
  exact hErg.bilateralShift

/-- **Negative sharpness witness.** On the nontrivial standard Borel space `Bool` equipped with the
uniform probability measure `(1 / 2) • Measure.dirac true + (1 / 2) • Measure.dirac false`, the
identity map preserves the measure but is not ergodic; hence its bilateral natural extension shift
is not ergodic either. -/
theorem not_ergodic_bilateralShift_id_uniformBool :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    have _ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
    let hT : MeasurePreserving (id : Bool → Bool) μ μ := MeasurePreserving.id μ
    ¬ Ergodic (bilateralShift (id : Bool → Bool)) (bilateralExtensionMeasure hT) := by
  intro μ hProb hT hErg
  have hId : Ergodic (id : Bool → Bool) μ := (ergodic_bilateralShift_iff hT).mp hErg
  have hprob := hId.toPreErgodic.prob_eq_zero_or_one (s := {true})
    (measurableSet_singleton true).nullMeasurableSet (by simp)
  have hhalf : μ {true} = 1 / 2 := by simp [μ]
  rw [hhalf] at hprob
  rcases hprob with h0 | h1
  · norm_num at h0
  · have h2 : (1 : ℝ≥0∞) = 2 := by
      calc (1 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * 2 := by
            rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
        _ = 1 * 2 := by rw [h1]
        _ = 2 := one_mul 2
    norm_num at h2

end Witnesses

end MeasureTheory
