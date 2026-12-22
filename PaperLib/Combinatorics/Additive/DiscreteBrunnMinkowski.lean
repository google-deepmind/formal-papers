module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# Discrete Brunn–Minkowski Inequality on Integer Lattices

This module formalizes the Green–Tao / Gardner–Gronchi discrete Brunn–Minkowski inequality on the
integer lattice `ι → ℤ` (for any nonempty finite index type `ι`) by thickening lattice subsets
with open unit cubes in `EuclideanSpace ℝ ι` and applying the continuous real-valued
Brunn–Minkowski inequality `TauCeti.volume_real_rpow_add_volume_real_rpow_le`:

1. **Discrete Boolean cubes** (`Finset.boolCube`, `Finset.negBoolCube`): the coordinatewise
   `{0, 1}`-cube and `{-1, 0}`-cube in `ι → ℤ`, together with membership, cardinality, and
   shift-invariance lemmas (`Finset.card_add_add_singleton_add_boolCube`,
   `Finset.card_add_add_negBoolCube_eq`).
2. **Discrete Brunn–Minkowski inequalities**:
   * `Finset.discrete_brunn_minkowski`: for nonempty finite subsets `X, Y ⊆ ι → ℤ`,
     `(|X| : ℝ) ^ (1 / d) + (|Y| : ℝ) ^ (1 / d) ≤ (|X + Y + boolCube ι| : ℝ) ^ (1 / d)`,
     where `d = Fintype.card ι`.
   * `Finset.discrete_brunn_minkowski_pow`: the `d`-th power form
     `((|X| : ℝ) ^ (1 / d) + (|Y| : ℝ) ^ (1 / d)) ^ d ≤ |X + Y + boolCube ι|`.
   * `Finset.two_pow_mul_card_le_card_add_self_add_boolCube`: the doubling bound
     `2 ^ d * |X| ≤ |X + X + boolCube ι|`.
   * `Finset.card_add_add_negBoolCube_rpow_ge`: the `{-1, 0}`-cube variant.
   * `Finset.discrete_brunn_minkowski_fin` and `Finset.discrete_brunn_minkowski_fin_one`:
     specializations to `Fin d → ℤ` (`1 ≤ d`) and `Fin 1 → ℤ`.
3. **Sharpness and necessity witnesses**: equality for singletons and full Boolean cubes in
   every positive dimension, strict inequality for `{0, e₀} + {0}` in dimension `2`, and a
   counterexample showing that the continuous Brunn–Minkowski inequality fails on `Fin 2 → ℤ`
   without adding `boolCube`.

## Main declarations

* `Finset.boolCube`, `Finset.boolCube_def`, `Finset.mem_boolCube`, `Finset.zero_mem_boolCube`,
  `Finset.boolCube_nonempty`, `Finset.card_boolCube`.
* `Finset.negBoolCube`, `Finset.negBoolCube_def`, `Finset.mem_negBoolCube`,
  `Finset.zero_mem_negBoolCube`, `Finset.negBoolCube_nonempty`, `Finset.card_negBoolCube`,
  `Finset.negBoolCube_eq_neg_boolCube`, `Finset.negBoolCube_eq_singleton_add_boolCube`,
  `Finset.card_add_add_singleton_add_boolCube`, `Finset.card_add_add_negBoolCube_eq`.
* `Finset.discrete_brunn_minkowski`, `Finset.discrete_brunn_minkowski_pow`,
  `Finset.two_pow_mul_card_le_card_add_self_add_boolCube`,
  `Finset.card_add_add_negBoolCube_rpow_ge`, `Finset.discrete_brunn_minkowski_fin`,
  `Finset.discrete_brunn_minkowski_fin_one`.
* `Finset.discrete_brunn_minkowski_singleton_eq`,
  `Finset.discrete_brunn_minkowski_fin_two_singleton_witness`,
  `Finset.discrete_brunn_minkowski_fin_two_axis_witness`,
  `Finset.discrete_brunn_minkowski_cube_eq`,
  `Finset.discrete_brunn_minkowski_without_cube_counterexample`.

## References

* Jeck Lim, Akshat Mudgal, Cosmin Pohoata, Xuancheng Shao, *On exponential Freiman dimension*,
  arXiv:2512.14403 (2025) (source licensed under CC BY 4.0).
-/

public section

open Function MeasureTheory Set
open scoped ENNReal Pointwise

namespace Finset

/-! ### 1. Discrete Boolean cubes -/

section Cubes

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The discrete Boolean cube `{0, 1}^ι` in `ι → ℤ`. -/
def boolCube : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ ↦ ({0, 1} : Finset ℤ)

/-- Definitional unfolding of `Finset.boolCube`. -/
theorem boolCube_def :
    boolCube ι = Fintype.piFinset fun _ ↦ ({0, 1} : Finset ℤ) := by
  rfl

variable {ι} in
/-- Membership in `Finset.boolCube` holds iff every coordinate lies in `{0, 1}`. -/
@[simp, grind =]
theorem mem_boolCube {x : ι → ℤ} :
    x ∈ boolCube ι ↔ ∀ i, x i = 0 ∨ x i = 1 := by
  simp [boolCube_def]

/-- The zero vector belongs to `Finset.boolCube ι`. -/
theorem zero_mem_boolCube : (0 : ι → ℤ) ∈ boolCube ι :=
  mem_boolCube.mpr fun _ ↦ Or.inl rfl

/-- `Finset.boolCube ι` is nonempty. -/
@[simp]
theorem boolCube_nonempty : (boolCube ι).Nonempty :=
  ⟨0, zero_mem_boolCube ι⟩

/-- The cardinality of `Finset.boolCube ι` is `2 ^ Fintype.card ι`. -/
@[simp]
theorem card_boolCube : #(boolCube ι) = 2 ^ Fintype.card ι := by
  rw [boolCube_def, Fintype.card_piFinset]
  simp

/-- The negated discrete Boolean cube `{-1, 0}^ι` in `ι → ℤ`. -/
def negBoolCube : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ ↦ ({-1, 0} : Finset ℤ)

/-- Definitional unfolding of `Finset.negBoolCube`. -/
theorem negBoolCube_def :
    negBoolCube ι = Fintype.piFinset fun _ ↦ ({-1, 0} : Finset ℤ) := by
  rfl

variable {ι} in
/-- Membership in `Finset.negBoolCube` holds iff every coordinate lies in `{-1, 0}`. -/
@[simp, grind =]
theorem mem_negBoolCube {x : ι → ℤ} :
    x ∈ negBoolCube ι ↔ ∀ i, x i = -1 ∨ x i = 0 := by
  simp [negBoolCube_def]

/-- The zero vector belongs to `Finset.negBoolCube ι`. -/
theorem zero_mem_negBoolCube : (0 : ι → ℤ) ∈ negBoolCube ι :=
  mem_negBoolCube.mpr fun _ ↦ Or.inr rfl

/-- `Finset.negBoolCube ι` is nonempty. -/
@[simp]
theorem negBoolCube_nonempty : (negBoolCube ι).Nonempty :=
  ⟨0, zero_mem_negBoolCube ι⟩

/-- The cardinality of `Finset.negBoolCube ι` is `2 ^ Fintype.card ι`. -/
@[simp]
theorem card_negBoolCube : #(negBoolCube ι) = 2 ^ Fintype.card ι := by
  rw [negBoolCube_def, Fintype.card_piFinset]
  simp

/-- `Finset.negBoolCube ι` equals the pointwise negation `-boolCube ι`. -/
theorem negBoolCube_eq_neg_boolCube : negBoolCube ι = -boolCube ι := by
  ext x
  simp only [mem_negBoolCube, mem_neg, mem_boolCube]
  constructor
  · intro hx
    refine ⟨-x, fun i ↦ ?_, neg_neg x⟩
    rcases hx i with h | h <;> simp [h]
  · rintro ⟨y, hy, rfl⟩ i
    rcases hy i with h | h <;> simp [h]

/-- `Finset.negBoolCube ι` is the translate of `Finset.boolCube ι` by the constant vector
`fun _ ↦ -1`. -/
theorem negBoolCube_eq_singleton_add_boolCube :
    negBoolCube ι = ({fun _ ↦ (-1 : ℤ)} : Finset (ι → ℤ)) + boolCube ι := by
  have hcoord : ({-1, 0} : Finset ℤ) = {-1} + {0, 1} := by decide
  rw [negBoolCube_def, boolCube_def]
  simp_rw [hcoord]
  rw [Fintype.piFinset_add, Fintype.piFinset_singleton]

variable {ι} in
/-- Shifting `Finset.boolCube ι` by any vector `c : ι → ℤ` preserves the cardinality of
`X + Y + ({c} + boolCube ι)`. -/
theorem card_add_add_singleton_add_boolCube (X Y : Finset (ι → ℤ)) (c : ι → ℤ) :
    #(X + Y + ({c} + boolCube ι)) = #(X + Y + boolCube ι) := by
  have h : X + Y + ({c} + boolCube ι) = {c} + (X + Y + boolCube ι) := by
    ac_rfl
  rw [h, Finset.card_singleton_add]

variable {ι} in
/-- Replacing `Finset.boolCube ι` by `Finset.negBoolCube ι` preserves the cardinality of the
sumset `X + Y + boolCube ι`. -/
theorem card_add_add_negBoolCube_eq (X Y : Finset (ι → ℤ)) :
    #(X + Y + negBoolCube ι) = #(X + Y + boolCube ι) := by
  rw [negBoolCube_eq_singleton_add_boolCube, card_add_add_singleton_add_boolCube]

end Cubes

/-! ### 2. Euclidean cube thickening and volume identities -/

section EuclideanCubes

private noncomputable def toE {ι : Type*} (z : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ (z i : ℝ)

private lemma toE_apply {ι : Type*} (z : ι → ℤ) (i : ι) : toE z i = (z i : ℝ) :=
  rfl

private lemma toE_add {ι : Type*} (x y : ι → ℤ) : toE (x + y) = toE x + toE y := by
  ext i
  simp [toE_apply]

private def openCube (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  (MeasurableEquiv.toLp 2 (ι → ℝ)) '' (Set.pi Set.univ fun _ : ι ↦ Set.Ioo (0 : ℝ) 1)

private def halfOpenCube (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  (MeasurableEquiv.toLp 2 (ι → ℝ)) '' (Set.pi Set.univ fun _ : ι ↦ Set.Ico (0 : ℝ) 1)

private lemma mem_openCube {ι : Type*} {v : EuclideanSpace ℝ ι} :
    v ∈ openCube ι ↔ ∀ i, v i ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [openCube, Set.mem_image, Set.mem_univ_pi]
  constructor
  · rintro ⟨u, hu, rfl⟩ i
    exact hu i
  · intro hv
    exact ⟨WithLp.ofLp v, hv, WithLp.toLp_ofLp 2 v⟩

private lemma mem_halfOpenCube {ι : Type*} {v : EuclideanSpace ℝ ι} :
    v ∈ halfOpenCube ι ↔ ∀ i, v i ∈ Set.Ico (0 : ℝ) 1 := by
  simp only [halfOpenCube, Set.mem_image, Set.mem_univ_pi]
  constructor
  · rintro ⟨u, hu, rfl⟩ i
    exact hu i
  · intro hv
    exact ⟨WithLp.ofLp v, hv, WithLp.toLp_ofLp 2 v⟩

private lemma openCube_nonempty (ι : Type*) : (openCube ι).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ)), mem_openCube.mpr fun _ ↦ ?_⟩
  norm_num

private lemma openCube_subset_halfOpenCube (ι : Type*) : openCube ι ⊆ halfOpenCube ι := by
  intro v hv
  rw [mem_halfOpenCube]
  intro i
  exact Set.Ioo_subset_Ico_self (mem_openCube.mp hv i)

private lemma openCube_eq_preimage (ι : Type*) :
    openCube ι = (MeasurableEquiv.toLp 2 (ι → ℝ)).symm ⁻¹'
      (Set.pi Set.univ fun _ : ι ↦ Set.Ioo (0 : ℝ) 1) := by
  ext v
  simp [mem_openCube]

private lemma halfOpenCube_eq_preimage (ι : Type*) :
    halfOpenCube ι = (MeasurableEquiv.toLp 2 (ι → ℝ)).symm ⁻¹'
      (Set.pi Set.univ fun _ : ι ↦ Set.Ico (0 : ℝ) 1) := by
  ext v
  simp [mem_halfOpenCube]

private lemma measurableSet_openCube (ι : Type*) [Finite ι] :
    MeasurableSet (openCube ι) := by
  rw [openCube_eq_preimage]
  exact (MeasurableSet.pi Set.finite_univ.countable fun _ _ ↦ measurableSet_Ioo).preimage
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurable

private lemma measurableSet_halfOpenCube (ι : Type*) [Finite ι] :
    MeasurableSet (halfOpenCube ι) := by
  rw [halfOpenCube_eq_preimage]
  exact (MeasurableSet.pi Set.finite_univ.countable fun _ _ ↦ measurableSet_Ico).preimage
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurable

private lemma volume_openCube (ι : Type*) [Fintype ι] : volume (openCube ι) = 1 := by
  rw [openCube_eq_preimage]
  have hm : MeasurableSet (Set.pi Set.univ fun _ : ι ↦ Set.Ioo (0 : ℝ) 1) :=
    MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_Ioo
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).measure_preimage
    hm.nullMeasurableSet, Real.volume_pi_Ioo]
  simp

private lemma volume_halfOpenCube (ι : Type*) [Fintype ι] : volume (halfOpenCube ι) = 1 := by
  rw [halfOpenCube_eq_preimage]
  have hm : MeasurableSet (Set.pi Set.univ fun _ : ι ↦ Set.Ico (0 : ℝ) 1) :=
    MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_Ico
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).measure_preimage
    hm.nullMeasurableSet, Real.volume_pi_Ico]
  simp

private lemma eq_of_mem_vadd_halfOpenCube {ι : Type*} {z₁ z₂ : ι → ℤ}
    {w : EuclideanSpace ℝ ι} (h₁ : w ∈ toE z₁ +ᵥ halfOpenCube ι)
    (h₂ : w ∈ toE z₂ +ᵥ halfOpenCube ι) : z₁ = z₂ := by
  obtain ⟨u₁, hu₁, rfl⟩ := Set.mem_vadd_set.mp h₁
  obtain ⟨u₂, hu₂, hEq⟩ := Set.mem_vadd_set.mp h₂
  rw [mem_halfOpenCube] at hu₁ hu₂
  simp only [vadd_eq_add] at hEq
  ext i
  have h1 : (z₁ i : ℝ) ≤ (toE z₁ + u₁) i ∧ (toE z₁ + u₁) i < (z₁ i : ℝ) + 1 := by
    have hi := hu₁ i
    simp only [PiLp.add_apply, toE_apply]
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have h2 : (z₂ i : ℝ) ≤ (toE z₁ + u₁) i ∧ (toE z₁ + u₁) i < (z₂ i : ℝ) + 1 := by
    have hi := hu₂ i
    rw [← hEq]
    simp only [PiLp.add_apply, toE_apply]
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  rw [← Int.floor_eq_iff.mpr h1, ← Int.floor_eq_iff.mpr h2]

private lemma pairwiseDisjoint_vadd_halfOpenCube (ι : Type*) :
    Pairwise (Disjoint on fun z : ι → ℤ ↦ toE z +ᵥ halfOpenCube ι) := by
  intro z₁ z₂ hne
  refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
  exact eq_of_mem_vadd_halfOpenCube hw₁ hw₂

private lemma pairwiseDisjoint_vadd_openCube (ι : Type*) :
    Pairwise (Disjoint on fun z : ι → ℤ ↦ toE z +ᵥ openCube ι) := by
  intro z₁ z₂ hne
  exact (pairwiseDisjoint_vadd_halfOpenCube ι hne).mono
    (Set.vadd_set_mono (openCube_subset_halfOpenCube ι))
    (Set.vadd_set_mono (openCube_subset_halfOpenCube ι))

private lemma volume_biUnion_vadd_openCube {ι : Type*} [Fintype ι] (X : Finset (ι → ℤ)) :
    volume (⋃ x ∈ X, toE x +ᵥ openCube ι) = (#X : ℝ≥0∞) := by
  rw [MeasureTheory.measure_biUnion_finset
    (fun x _ y _ hxy ↦ pairwiseDisjoint_vadd_openCube ι hxy)
    (fun x _ ↦ (measurableSet_openCube ι).const_vadd (toE x))]
  simp [volume_openCube]

private lemma volume_real_biUnion_vadd_openCube {ι : Type*} [Fintype ι] (X : Finset (ι → ℤ)) :
    volume.real (⋃ x ∈ X, toE x +ᵥ openCube ι) = (#X : ℝ) := by
  simp [MeasureTheory.measureReal_def, volume_biUnion_vadd_openCube]

private lemma volume_biUnion_vadd_halfOpenCube {ι : Type*} [Fintype ι] (Z : Finset (ι → ℤ)) :
    volume (⋃ z ∈ Z, toE z +ᵥ halfOpenCube ι) = (#Z : ℝ≥0∞) := by
  rw [MeasureTheory.measure_biUnion_finset
    (fun x _ y _ hxy ↦ pairwiseDisjoint_vadd_halfOpenCube ι hxy)
    (fun x _ ↦ (measurableSet_halfOpenCube ι).const_vadd (toE x))]
  simp [volume_halfOpenCube]

private lemma volume_real_biUnion_vadd_halfOpenCube {ι : Type*} [Fintype ι] (Z : Finset (ι → ℤ)) :
    volume.real (⋃ z ∈ Z, toE z +ᵥ halfOpenCube ι) = (#Z : ℝ) := by
  simp [MeasureTheory.measureReal_def, volume_biUnion_vadd_halfOpenCube]

private lemma biUnion_openCube_add_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Finset (ι → ℤ)) :
    (⋃ x ∈ X, toE x +ᵥ openCube ι) + (⋃ y ∈ Y, toE y +ᵥ openCube ι) ⊆
      ⋃ z ∈ X + Y + boolCube ι, toE z +ᵥ halfOpenCube ι := by
  classical
  rintro w ⟨a, ha, b, hb, rfl⟩
  simp only [Set.mem_iUnion, exists_prop] at ha hb ⊢
  obtain ⟨x, hx, ha⟩ := ha
  obtain ⟨y, hy, hb⟩ := hb
  obtain ⟨p, hp, rfl⟩ := Set.mem_vadd_set.mp ha
  obtain ⟨q, hq, rfl⟩ := Set.mem_vadd_set.mp hb
  rw [mem_openCube] at hp hq
  let e : ι → ℤ := fun i ↦ if p i + q i < 1 then 0 else 1
  have he : e ∈ boolCube ι := mem_boolCube.mpr fun i ↦ by
    dsimp [e]
    split_ifs <;> simp
  refine ⟨x + y + e, Finset.add_mem_add (Finset.add_mem_add hx hy) he, ?_⟩
  refine Set.mem_vadd_set.mpr ⟨p + q - toE e, mem_halfOpenCube.mpr fun i ↦ ?_, ?_⟩
  · have hpi := hp i
    have hqi := hq i
    simp only [PiLp.sub_apply, PiLp.add_apply, toE_apply]
    dsimp [e]
    split_ifs with hlt
    · simp only [Int.cast_zero, sub_zero]
      exact ⟨by linarith [hpi.1, hqi.1], hlt⟩
    · simp only [Int.cast_one]
      have hge : 1 ≤ p i + q i := le_of_not_gt hlt
      exact ⟨by linarith, by linarith [hpi.2, hqi.2]⟩
  · simp only [vadd_eq_add, toE_add]
    abel

end EuclideanCubes

/-! ### 3. Discrete Brunn–Minkowski inequalities -/

section DiscreteBrunnMinkowski

/-- **Discrete Brunn–Minkowski inequality** (Gardner–Gronchi 2001, Green–Tao 2006):
for any nonempty finite index type `ι` of cardinality `d` and nonempty finite subsets
`X, Y ⊆ ι → ℤ`,
`(|X| : ℝ) ^ (d⁻¹) + (|Y| : ℝ) ^ (d⁻¹) ≤ (|X + Y + boolCube ι| : ℝ) ^ (d⁻¹)`. -/
theorem discrete_brunn_minkowski {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {X Y : Finset (ι → ℤ)} (hX : X.Nonempty) (hY : Y.Nonempty) :
    (#X : ℝ) ^ ((Fintype.card ι : ℝ)⁻¹) + (#Y : ℝ) ^ ((Fintype.card ι : ℝ)⁻¹) ≤
      (#(X + Y + boolCube ι) : ℝ) ^ ((Fintype.card ι : ℝ)⁻¹) := by
  let 𝒜 : Set (EuclideanSpace ℝ ι) := ⋃ x ∈ X, toE x +ᵥ openCube ι
  let ℬ : Set (EuclideanSpace ℝ ι) := ⋃ y ∈ Y, toE y +ᵥ openCube ι
  let 𝒞 : Set (EuclideanSpace ℝ ι) := ⋃ z ∈ X + Y + boolCube ι, toE z +ᵥ halfOpenCube ι
  have hn : Module.finrank ℝ (EuclideanSpace ℝ ι) ≠ 0 := by
    rw [finrank_euclideanSpace]
    exact Fintype.card_ne_zero
  have h𝒜n : 𝒜.Nonempty := by
    obtain ⟨x, hx⟩ := hX
    obtain ⟨u, hu⟩ := openCube_nonempty ι
    exact ⟨toE x +ᵥ u, Set.mem_biUnion hx (Set.vadd_mem_vadd_set hu)⟩
  have hℬn : ℬ.Nonempty := by
    obtain ⟨y, hy⟩ := hY
    obtain ⟨u, hu⟩ := openCube_nonempty ι
    exact ⟨toE y +ᵥ u, Set.mem_biUnion hy (Set.vadd_mem_vadd_set hu)⟩
  have hℬm : NullMeasurableSet ℬ volume :=
    (MeasurableSet.biUnion Y.countable_toSet fun y _ ↦
      (measurableSet_openCube ι).const_vadd (toE y)).nullMeasurableSet
  have hsub : 𝒜 + ℬ ⊆ 𝒞 := biUnion_openCube_add_subset X Y
  have h𝒞vol : volume 𝒞 = (#(X + Y + boolCube ι) : ℝ≥0∞) :=
    volume_biUnion_vadd_halfOpenCube (X + Y + boolCube ι)
  have h𝒞fin : volume 𝒞 ≠ ∞ := by
    rw [h𝒞vol]
    exact ENNReal.natCast_ne_top _
  have hfin : volume (𝒜 + ℬ) ≠ ∞ :=
    ne_top_of_le_ne_top h𝒞fin (measure_mono hsub)
  have hBM := TauCeti.volume_real_rpow_add_volume_real_rpow_le hn h𝒜n hℬn hℬm hfin
  rw [finrank_euclideanSpace, volume_real_biUnion_vadd_openCube X,
    volume_real_biUnion_vadd_openCube Y] at hBM
  have hle : volume.real (𝒜 + ℬ) ≤ (#(X + Y + boolCube ι) : ℝ) := by
    calc
      volume.real (𝒜 + ℬ) ≤ volume.real 𝒞 := MeasureTheory.measureReal_mono hsub h𝒞fin
      _ = (#(X + Y + boolCube ι) : ℝ) :=
        volume_real_biUnion_vadd_halfOpenCube (X + Y + boolCube ι)
  have hrpow : volume.real (𝒜 + ℬ) ^ ((Fintype.card ι : ℝ)⁻¹) ≤
      (#(X + Y + boolCube ι) : ℝ) ^ ((Fintype.card ι : ℝ)⁻¹) :=
    Real.rpow_le_rpow MeasureTheory.measureReal_nonneg hle (by positivity)
  exact hBM.trans hrpow

/-- The `Fintype.card ι`-th power form of `Finset.discrete_brunn_minkowski`:
`((#X : ℝ) ^ (d⁻¹) + (#Y : ℝ) ^ (d⁻¹)) ^ d ≤ #(X + Y + boolCube ι)`. -/
theorem discrete_brunn_minkowski_pow {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {X Y : Finset (ι → ℤ)} (hX : X.Nonempty) (hY : Y.Nonempty) :
    ((#X : ℝ) ^ ((Fintype.card ι : ℝ)⁻¹) + (#Y : ℝ) ^ ((Fintype.card ι : ℝ)⁻¹)) ^
        Fintype.card ι ≤
      #(X + Y + boolCube ι) := by
  have hBM := discrete_brunn_minkowski hX hY
  have hpow := pow_le_pow_left₀ (by positivity) hBM (Fintype.card ι)
  rwa [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) Fintype.card_ne_zero] at hpow

/-- Doubling corollary of `Finset.discrete_brunn_minkowski`: for any nonempty finite
`X ⊆ ι → ℤ` in dimension `d = Fintype.card ι ≥ 1`, `2 ^ d * #X ≤ #(X + X + boolCube ι)`. -/
theorem two_pow_mul_card_le_card_add_self_add_boolCube
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {X : Finset (ι → ℤ)} (hX : X.Nonempty) :
    2 ^ Fintype.card ι * #X ≤ #(X + X + boolCube ι) := by
  have h := discrete_brunn_minkowski_pow hX hX
  rw [← two_mul, mul_pow, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) Fintype.card_ne_zero]
    at h
  exact_mod_cast h

/-- The `{-1, 0}`-cube variant of `Finset.discrete_brunn_minkowski`. -/
theorem card_add_add_negBoolCube_rpow_ge {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {X Y : Finset (ι → ℤ)} (hX : X.Nonempty) (hY : Y.Nonempty) :
    (#X : ℝ) ^ ((Fintype.card ι : ℝ)⁻¹) + (#Y : ℝ) ^ ((Fintype.card ι : ℝ)⁻¹) ≤
      (#(X + Y + negBoolCube ι) : ℝ) ^ ((Fintype.card ι : ℝ)⁻¹) := by
  rw [card_add_add_negBoolCube_eq]
  exact discrete_brunn_minkowski hX hY

/-- Specialization of `Finset.discrete_brunn_minkowski` to `Fin d → ℤ` for `1 ≤ d`. -/
theorem discrete_brunn_minkowski_fin {d : ℕ} (hd : 1 ≤ d) {X Y : Finset (Fin d → ℤ)}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    (#X : ℝ) ^ ((d : ℝ)⁻¹) + (#Y : ℝ) ^ ((d : ℝ)⁻¹) ≤
      (#(X + Y + boolCube (Fin d)) : ℝ) ^ ((d : ℝ)⁻¹) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  simpa using discrete_brunn_minkowski hX hY

/-- One-dimensional discrete Brunn–Minkowski inequality on `Fin 1 → ℤ`:
`#X + #Y ≤ #(X + Y + boolCube (Fin 1))`. -/
theorem discrete_brunn_minkowski_fin_one {X Y : Finset (Fin 1 → ℤ)}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    #X + #Y ≤ #(X + Y + boolCube (Fin 1)) := by
  have h := discrete_brunn_minkowski_fin (d := 1) le_rfl hX hY
  norm_num at h
  exact Nat.cast_le.mp (by simpa using h)

end DiscreteBrunnMinkowski

/-! ### 4. Sharpness and necessity witnesses -/

section Witnesses

private lemma finTwo_zero_ne_single (j : Fin 2) :
    (0 : Fin 2 → ℤ) ≠ Pi.single j 1 := by
  intro h0
  have h := congrFun h0 j
  simp at h

private lemma finTwo_pair_single_eq_piFinset (j : Fin 2) :
    ({0, Pi.single j (1 : ℤ)} : Finset (Fin 2 → ℤ)) =
      Fintype.piFinset fun i : Fin 2 ↦ if i = j then ({0, 1} : Finset ℤ) else {0} := by
  classical
  ext f
  simp only [Finset.mem_insert, Finset.mem_singleton, Fintype.mem_piFinset]
  constructor
  · rintro (rfl | rfl) i
    · split_ifs <;> simp
    · fin_cases j <;> fin_cases i <;> simp
  · intro hf
    have hj := hf j
    have hk : ∀ i, i ≠ j → f i = 0 := fun i hij ↦ by simpa [hij] using hf i
    simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with hj | hj
    · left
      ext i
      by_cases hij : i = j
      · simp [hij, hj]
      · simp [hk i hij]
    · right
      ext i
      by_cases hij : i = j <;> simp [hij, hj, hk]

/-- Equality holds in `Finset.discrete_brunn_minkowski` for singletons `X = Y = {0}` in every
positive dimension `ι`. -/
theorem discrete_brunn_minkowski_singleton_eq
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    let X : Finset (ι → ℤ) := {0}
    #X = 1 ∧ #(X + X + boolCube ι) = 2 ^ Fintype.card ι ∧
      (#X : ℝ) ^ ((Fintype.card ι : ℝ)⁻¹) + (#X : ℝ) ^ ((Fintype.card ι : ℝ)⁻¹) =
        (#(X + X + boolCube ι) : ℝ) ^ ((Fintype.card ι : ℝ)⁻¹) := by
  intro X
  have hsum : X + X + boolCube ι = boolCube ι := by
    change (0 : Finset (ι → ℤ)) + 0 + boolCube ι = boolCube ι
    simp
  refine ⟨Finset.card_singleton 0, by rw [hsum, card_boolCube], ?_⟩
  rw [Finset.card_singleton, hsum, card_boolCube]
  have hd : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  simp only [Nat.cast_one, Real.one_rpow, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.pow_rpow_inv_natCast (by norm_num) hd]
  norm_num

/-- Non-vacuity and equality witness on `Fin 2 → ℤ`: for `X = Y = {0}`,
`#X = 1`, `#(X + X + boolCube (Fin 2)) = 4`, and `1 ^ (2⁻¹) + 1 ^ (2⁻¹) = 4 ^ (2⁻¹)`. -/
theorem discrete_brunn_minkowski_fin_two_singleton_witness :
    let X : Finset (Fin 2 → ℤ) := {0}
    X.Nonempty ∧ #X = 1 ∧ #(X + X + boolCube (Fin 2)) = 4 ∧
      (#X : ℝ) ^ ((2 : ℝ)⁻¹) + (#X : ℝ) ^ ((2 : ℝ)⁻¹) =
        (#(X + X + boolCube (Fin 2)) : ℝ) ^ ((2 : ℝ)⁻¹) := by
  intro X
  obtain ⟨h1, h2, h3⟩ := discrete_brunn_minkowski_singleton_eq (ι := Fin 2)
  rw [Fintype.card_fin] at h2 h3
  refine ⟨Finset.singleton_nonempty 0, h1, by rw [h2]; norm_num, ?_⟩
  convert h3 using 2

/-- Asymmetric non-singleton witness on `Fin 2 → ℤ`: for `X = {0, Pi.single 0 1}` and `Y = {0}`,
`#X = 2`, `#Y = 1`, `#(X + Y + boolCube (Fin 2)) = 6`, and the discrete Brunn–Minkowski
inequality holds strictly (`2 ^ (2⁻¹) + 1 ^ (2⁻¹) < 6 ^ (2⁻¹)`). -/
theorem discrete_brunn_minkowski_fin_two_axis_witness :
    let X : Finset (Fin 2 → ℤ) := {0, Pi.single 0 1}
    let Y : Finset (Fin 2 → ℤ) := {0}
    X.Nonempty ∧ Y.Nonempty ∧ #X = 2 ∧ #Y = 1 ∧ #(X + Y + boolCube (Fin 2)) = 6 ∧
      (#X : ℝ) ^ ((2 : ℝ)⁻¹) + (#Y : ℝ) ^ ((2 : ℝ)⁻¹) <
        (#(X + Y + boolCube (Fin 2)) : ℝ) ^ ((2 : ℝ)⁻¹) := by
  classical
  intro X Y
  have hXcard : #X = 2 := Finset.card_pair (finTwo_zero_ne_single 0)
  have hsum : X + Y + boolCube (Fin 2) = Fintype.piFinset fun i : Fin 2 ↦
      if i = 0 then ({0, 1, 2} : Finset ℤ) else ({0, 1} : Finset ℤ) := by
    have hY0 : Y = (0 : Finset (Fin 2 → ℤ)) := rfl
    rw [hY0, add_zero, show X = _ from finTwo_pair_single_eq_piFinset 0, boolCube_def,
      ← Fintype.piFinset_add]
    refine congrArg Fintype.piFinset (funext fun i ↦ ?_)
    fin_cases i <;> decide
  have hcard : #(X + Y + boolCube (Fin 2)) = 6 := by
    rw [hsum, Fintype.card_piFinset]
    decide
  refine ⟨Finset.insert_nonempty _ _, Finset.singleton_nonempty _, hXcard,
    Finset.card_singleton 0, hcard, ?_⟩
  rw [hXcard, Finset.card_singleton, hcard]
  have h2eq : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  have h2lt : (2 : ℝ) ^ ((2 : ℝ)⁻¹) < 3 / 2 := by
    have hsq : ((2 : ℝ) ^ ((2 : ℝ)⁻¹)) ^ (2 : ℕ) < (3 / 2 : ℝ) ^ (2 : ℕ) := by
      rw [h2eq, Real.rpow_inv_natCast_pow (by norm_num) (by decide)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hsumsq : ((2 : ℝ) ^ ((2 : ℝ)⁻¹) + (1 : ℝ) ^ ((2 : ℝ)⁻¹)) ^ (2 : ℕ) <
      ((6 : ℝ) ^ ((2 : ℝ)⁻¹)) ^ (2 : ℕ) := by
    have hpow6 : ((6 : ℝ) ^ ((2 : ℝ)⁻¹)) ^ (2 : ℕ) = 6 := by
      rw [h2eq, Real.rpow_inv_natCast_pow (by norm_num) (by decide)]
    have hpow2 : ((2 : ℝ) ^ ((2 : ℝ)⁻¹)) ^ (2 : ℕ) = 2 := by
      rw [h2eq, Real.rpow_inv_natCast_pow (by norm_num) (by decide)]
    rw [hpow6]
    simp only [Real.one_rpow]
    nlinarith [h2lt, hpow2]
  have hlt := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsumsq
  simpa using hlt

/-- Non-singleton sharpness in every positive dimension `ι`: setting `X = Y = boolCube ι` gives
`#X = 2 ^ d`, `#(X + Y + boolCube ι) = 4 ^ d`, and exact equality in
`Finset.discrete_brunn_minkowski`. -/
theorem discrete_brunn_minkowski_cube_eq
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    let X : Finset (ι → ℤ) := boolCube ι
    #X = 2 ^ Fintype.card ι ∧ #(X + X + boolCube ι) = 4 ^ Fintype.card ι ∧
      (#X : ℝ) ^ ((Fintype.card ι : ℝ)⁻¹) + (#X : ℝ) ^ ((Fintype.card ι : ℝ)⁻¹) =
        (#(X + X + boolCube ι) : ℝ) ^ ((Fintype.card ι : ℝ)⁻¹) := by
  intro X
  have h23 : ({0, 1} : Finset ℤ) + {0, 1} + {0, 1} = {0, 1, 2, 3} := by decide
  have hsum : X + X + boolCube ι = Fintype.piFinset fun _ ↦ ({0, 1, 2, 3} : Finset ℤ) := by
    simp only [X, boolCube_def, ← Fintype.piFinset_add, h23]
  have hcard : #(X + X + boolCube ι) = 4 ^ Fintype.card ι := by
    rw [hsum, Fintype.card_piFinset]
    simp
  refine ⟨card_boolCube ι, hcard, ?_⟩
  rw [card_boolCube ι, hcard]
  have hd : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.pow_rpow_inv_natCast (by norm_num) hd, Real.pow_rpow_inv_natCast (by norm_num) hd]
  norm_num

/-- Necessity of adding `boolCube`: on `Fin 2 → ℤ`, the axis segments `X = {0, Pi.single 0 1}`
and `Y = {0, Pi.single 1 1}` satisfy `#X = 2`, `#Y = 2`, and `#(X + Y) = 4`, so
`(#(X + Y) : ℝ) ^ (2⁻¹) < (#X : ℝ) ^ (2⁻¹) + (#Y : ℝ) ^ (2⁻¹)`. -/
theorem discrete_brunn_minkowski_without_cube_counterexample :
    let X : Finset (Fin 2 → ℤ) := {0, Pi.single 0 1}
    let Y : Finset (Fin 2 → ℤ) := {0, Pi.single 1 1}
    X.Nonempty ∧ Y.Nonempty ∧ #X = 2 ∧ #Y = 2 ∧ #(X + Y) = 4 ∧
      (#(X + Y) : ℝ) ^ ((2 : ℝ)⁻¹) <
        (#X : ℝ) ^ ((2 : ℝ)⁻¹) + (#Y : ℝ) ^ ((2 : ℝ)⁻¹) := by
  classical
  intro X Y
  have hXcard : #X = 2 := Finset.card_pair (finTwo_zero_ne_single 0)
  have hYcard : #Y = 2 := Finset.card_pair (finTwo_zero_ne_single 1)
  have hsum : X + Y = boolCube (Fin 2) := by
    rw [show X = _ from finTwo_pair_single_eq_piFinset 0,
      show Y = _ from finTwo_pair_single_eq_piFinset 1, boolCube_def, ← Fintype.piFinset_add]
    refine congrArg Fintype.piFinset (funext fun i ↦ ?_)
    fin_cases i <;> decide
  have hcard : #(X + Y) = 4 := by
    rw [hsum, card_boolCube]
    decide
  refine ⟨Finset.insert_nonempty _ _, Finset.insert_nonempty _ _, hXcard, hYcard, hcard, ?_⟩
  rw [hXcard, hYcard, hcard]
  have h4eq : (4 : ℝ) ^ ((2 : ℝ)⁻¹) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have h2eq : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h4, h2eq, Real.pow_rpow_inv_natCast (by norm_num) (by decide)]
  have h1lt2 : (1 : ℝ) < (2 : ℝ) ^ ((2 : ℝ)⁻¹) := by
    simpa using Real.rpow_lt_rpow (by norm_num) (by norm_num : (1 : ℝ) < 2) (by norm_num :
      (0 : ℝ) < (2 : ℝ)⁻¹)
  norm_num
  linarith

end Witnesses

end Finset
