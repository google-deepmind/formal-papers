module

public import PaperLib.Optimization.Complementarity.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Copositive, Monotone, P-Map, and d-Regular Nonlinear Complementarity Problems

Existence, compactness, and uniqueness criteria for finite-dimensional Nonlinear Complementarity
Problems (`Complementarity.IsNCPSolution`) via copositivity, monotonicity, P-maps, positive
homogeneity, `d`-regularity, and augmented variational inequalities (Moré 1974, Karamardian 1972).

## Main declarations

- Orthants & supports: `nonnegOrthant`, `posOrthant`, `ncpSolutionSet`, `isClosed_nonnegOrthant`,
  `isClosed_ncpSolutionSet`, `shiftedMap`, `posSupport`, `zeroSupport`.
- Map classes & uniqueness: `IsPosHomogeneousOfDeg`, `IsPMapOn`, `IsPMapOn.eq_of_isNCPSolution`,
  `IsPMapOn.subsingleton_ncpSolutionSet`, `IsPMapOn.existsUnique_isNCPSolution_of_nonempty`,
  `IsCopositiveMapOn`, `IsStrictlyCopositiveMapOn`, `IsStronglyCopositiveWithMapOn`,
  `IsStronglyCopositiveMapOn`, `IsMonotoneMapOn`, `IsStrictlyMonotoneMapOn`.
- `d`-regularity & augmented NCP: `IsDRegular`, `isDRegular_iff_not_exists_isNCPSolution`,
  `augmentedNCPMap`, `isNCPSolution_of_augmentedNCP_of_dotProduct_lt`,
  `isDRegular_iff_not_exists_augmentedNCP`, `isDRegular_iff_forall_augmentedNCP`,
  `isDRegular_iff_augmentedNCP_of_isPosHomogeneousOfDeg`,
  `isDRegular_iff_exists_not_augmentedNCP_of_posHomog`, `exists_augmentedNCP_sol`,
  `isDRegular_of_isStrictlyCopositiveMapOn`.
- Existence & compactness: `nonempty_and_isCompact_ncpSolutionSet_of_strictlyCopositive_growth`,
  `nonempty_ncpSolutionSet_of_strictlyCopositive_growth`,
  `isCompact_ncpSolutionSet_of_strictlyCopositive_growth`,
  `nonempty_and_isCompact_ncpSolutionSet_of_strictlyCopositive_homog`,
  `nonempty_and_isCompact_ncpSolutionSet_of_isDRegular`,
  `nonempty_ncpSolutionSet_of_isDRegular`, `isCompact_ncpSolutionSet_of_isDRegular`.
- `Fin 2` witnesses: `witnesses_copositive_and_monotone_fin_two`,
  `witnesses_cubic_strict_not_strong_fin_two`, `witnesses_homog_and_dRegular_fin_two`,
  `witnesses_shear_dRegular_pMap_fin_two`, `exists_unique_isNCPSolution_cubic_shift_fin_two`.

## References

* Maolin Che, Liqun Qi, Yimin Wei, *Positive Definite Tensors to Nonlinear Complementarity
  Problems*, arXiv:1501.02546 (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Complementarity

/-! ### Orthant sets, support sets, solution set, and shifted map -/

section OrthantsAndShiftedMap
variable {ι : Type*}

private lemma exists_coord_ne_zero {x : ι → ℝ} (hx : x ≠ 0) : ∃ i : ι, x i ≠ 0 := by
  by_contra hall; push Not at hall; exact hx (funext hall)

/-- The nonnegative orthant `{x : ι → ℝ | ∀ i, 0 ≤ x i}`. -/
def nonnegOrthant (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, 0 ≤ x i}

theorem nonnegOrthant_def (ι : Type*) : nonnegOrthant ι = {x : ι → ℝ | ∀ i, 0 ≤ x i} := rfl

@[simp, grind =] theorem mem_nonnegOrthant {x : ι → ℝ} :
    x ∈ nonnegOrthant ι ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- The zero vector belongs to `nonnegOrthant ι`. -/
theorem zero_mem_nonnegOrthant : (0 : ι → ℝ) ∈ nonnegOrthant ι := fun _ ↦ le_refl 0

/-- Nonnegative scalar multiplication preserves `nonnegOrthant ι`. -/
theorem smul_mem_nonnegOrthant {t : ℝ} (ht : 0 ≤ t) {x : ι → ℝ} (hx : x ∈ nonnegOrthant ι) :
    t • x ∈ nonnegOrthant ι := fun i ↦ mul_nonneg ht (hx i)

/-- Addition preserves `nonnegOrthant ι`. -/
theorem add_mem_nonnegOrthant {x y : ι → ℝ} (hx : x ∈ nonnegOrthant ι) (hy : y ∈ nonnegOrthant ι) :
    x + y ∈ nonnegOrthant ι := fun i ↦ add_nonneg (hx i) (hy i)

/-- `nonnegOrthant ι` is closed in the product topology on `ι → ℝ`. -/
theorem isClosed_nonnegOrthant : IsClosed (nonnegOrthant ι) := by
  rw [show nonnegOrthant ι = ⋂ i : ι, {x : ι → ℝ | 0 ≤ x i} by ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

/-- The strictly positive orthant `{x : ι → ℝ | ∀ i, 0 < x i}`. -/
def posOrthant (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, 0 < x i}

theorem posOrthant_def (ι : Type*) : posOrthant ι = {x : ι → ℝ | ∀ i, 0 < x i} := rfl

@[simp, grind =] theorem mem_posOrthant {x : ι → ℝ} : x ∈ posOrthant ι ↔ ∀ i, 0 < x i := Iff.rfl

/-- Every vector in `posOrthant ι` belongs to `nonnegOrthant ι`. -/
theorem posOrthant_subset_nonnegOrthant : posOrthant ι ⊆ nonnegOrthant ι := fun _ hx i ↦ (hx i).le

/-- Positive scalar multiplication preserves `posOrthant ι`. -/
theorem smul_mem_posOrthant {t : ℝ} (ht : 0 < t) {x : ι → ℝ} (hx : x ∈ posOrthant ι) :
    t • x ∈ posOrthant ι := fun i ↦ mul_pos ht (hx i)

/-- The solution set `{x : ι → ℝ | IsNCPSolution f x}` of `NCP(f)`. -/
def ncpSolutionSet (f : (ι → ℝ) → (ι → ℝ)) : Set (ι → ℝ) := {x | IsNCPSolution f x}

theorem ncpSolutionSet_def (f : (ι → ℝ) → (ι → ℝ)) :
    ncpSolutionSet f = {x : ι → ℝ | IsNCPSolution f x} := rfl

@[simp, grind =] theorem mem_ncpSolutionSet {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} :
    x ∈ ncpSolutionSet f ↔ IsNCPSolution f x := Iff.rfl

/-- Every NCP solution lies in `nonnegOrthant ι`. -/
theorem ncpSolutionSet_subset_nonnegOrthant (f : (ι → ℝ) → (ι → ℝ)) :
    ncpSolutionSet f ⊆ nonnegOrthant ι := fun _ hx ↦ hx.nonneg

/-- If `f` is continuous on `nonnegOrthant ι`, then `ncpSolutionSet f` is closed. -/
theorem isClosed_ncpSolutionSet {f : (ι → ℝ) → (ι → ℝ)}
    (hf : ContinuousOn f (nonnegOrthant ι)) : IsClosed (ncpSolutionSet f) := by
  let S : Set (nonnegOrthant ι) := (⋂ i : ι, {x : nonnegOrthant ι | 0 ≤ f x.val i}) ∩
    (⋂ i : ι, {x : nonnegOrthant ι | x.val i * f x.val i = 0})
  have hfs := continuousOn_iff_continuous_domRestrict.mp hf
  have hSc : IsClosed S :=
    (isClosed_iInter fun i ↦ isClosed_le continuous_const ((continuous_apply i).comp hfs)).inter
    (isClosed_iInter fun i ↦ isClosed_eq (((continuous_apply i).comp continuous_subtypeVal).mul
      ((continuous_apply i).comp hfs)) continuous_const)
  rw [show ncpSolutionSet f = Subtype.val '' S by
    ext x; simp only [S, Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      mem_ncpSolutionSet, isNCPSolution_iff, Subtype.exists]
    exact ⟨fun ⟨hx, hfx, hmul⟩ ↦ ⟨x, hx, ⟨hfx, hmul⟩, rfl⟩,
      fun ⟨_, hw, ⟨hfw, hmul⟩, hwx⟩ ↦ hwx ▸ ⟨hw, hfw, hmul⟩⟩]
  exact isClosed_nonnegOrthant.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hSc

/-- The origin-shifted mapping `x ↦ f x - f 0`. -/
def shiftedMap (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ι → ℝ := f x - f 0

theorem shiftedMap_def (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : shiftedMap f x = f x - f 0 := rfl

@[simp, grind =] theorem shiftedMap_apply (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    shiftedMap f x i = f x i - f 0 i := rfl

/-- `Complementarity.shiftedMap` vanishes at `0`. -/
@[simp] theorem shiftedMap_zero (f : (ι → ℝ) → (ι → ℝ)) : shiftedMap f 0 = 0 := sub_self (f 0)

/-- If `f` is continuous on `X`, then `shiftedMap f` is continuous on `X`. -/
theorem continuousOn_shiftedMap {f : (ι → ℝ) → (ι → ℝ)} {X : Set (ι → ℝ)}
    (hf : ContinuousOn f X) : ContinuousOn (shiftedMap f) X := hf.sub continuousOn_const

/-- Positive coordinate support `I₊(x) = {i | 0 < x i}`. -/
def posSupport (x : ι → ℝ) : Set ι := {i | 0 < x i}

theorem posSupport_def (x : ι → ℝ) : posSupport x = {i : ι | 0 < x i} := rfl

@[simp, grind =] theorem mem_posSupport {x : ι → ℝ} {i : ι} : i ∈ posSupport x ↔ 0 < x i := Iff.rfl

/-- Zero coordinate support `I₀(x) = {i | x i = 0}`. -/
def zeroSupport (x : ι → ℝ) : Set ι := {i | x i = 0}

theorem zeroSupport_def (x : ι → ℝ) : zeroSupport x = {i : ι | x i = 0} := rfl

@[simp, grind =] theorem mem_zeroSupport {x : ι → ℝ} {i : ι} :
    i ∈ zeroSupport x ↔ x i = 0 := Iff.rfl
end OrthantsAndShiftedMap

/-! ### Copositive, positive-homogeneous, P-map, and monotone classes -/

section HomogeneityAndPMap
variable {ι : Type*} {f g : (ι → ℝ) → (ι → ℝ)} {X Y : Set (ι → ℝ)}

/-- `g` is positively homogeneous of degree `α` on `nonnegOrthant ι`. -/
def IsPosHomogeneousOfDeg (g : (ι → ℝ) → (ι → ℝ)) (α : ℝ) : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ x ∈ nonnegOrthant ι, g (t • x) = (t ^ α) • g x

theorem isPosHomogeneousOfDeg_def (g : (ι → ℝ) → (ι → ℝ)) (α : ℝ) :
    IsPosHomogeneousOfDeg g α ↔
      ∀ (t : ℝ), 0 < t → ∀ x ∈ nonnegOrthant ι, g (t • x) = (t ^ α) • g x := Iff.rfl

@[simp, grind =] theorem isPosHomogeneousOfDeg_iff {α : ℝ} :
    IsPosHomogeneousOfDeg g α ↔
      ∀ (t : ℝ), 0 < t → ∀ (x : ι → ℝ), (∀ i, 0 ≤ x i) → g (t • x) = (t ^ α) • g x := Iff.rfl

/-- Any map positively homogeneous of nonzero degree `α ≠ 0` vanishes at `0`. -/
theorem IsPosHomogeneousOfDeg.map_zero {α : ℝ} (hg : IsPosHomogeneousOfDeg g α) (hα : α ≠ 0) :
    g 0 = 0 := by
  have h2 := hg 2 two_pos 0 zero_mem_nonnegOrthant; rw [smul_zero] at h2
  have hne : (2 : ℝ) ^ α ≠ 1 := (lt_or_gt_of_ne hα).elim
    (fun h ↦ (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two h).ne)
    (fun h ↦ (Real.one_lt_rpow one_lt_two h).ne')
  ext i; have hi := congrFun h2 i; simp only [Pi.smul_apply, smul_eq_mul] at hi
  exact (mul_eq_zero.mp (by linarith : (1 - (2 : ℝ) ^ α) * g 0 i = 0)).resolve_left
    (sub_ne_zero.mpr hne.symm)

/-- `f` is a P-map on `X` if distinct `x, y ∈ X` admit `i` with
`0 < (x i - y i) * (f x i - f y i)`. -/
def IsPMapOn (f : (ι → ℝ) → (ι → ℝ)) (X : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ i : ι, 0 < (x i - y i) * (f x i - f y i)

theorem isPMapOn_def (f : (ι → ℝ) → (ι → ℝ)) (X : Set (ι → ℝ)) :
    IsPMapOn f X ↔
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ i : ι, 0 < (x i - y i) * (f x i - f y i) := Iff.rfl

@[simp, grind =] theorem isPMapOn_iff :
    IsPMapOn f X ↔
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ i : ι, 0 < (x i - y i) * (f x i - f y i) := Iff.rfl

/-- Restriction of a P-map to a subset remains a P-map. -/
theorem IsPMapOn.mono (hP : IsPMapOn f X) (hYX : Y ⊆ X) : IsPMapOn f Y :=
  fun x hx y hy hne ↦ hP x (hYX hx) y (hYX hy) hne

/-- Uniqueness for `NCP(f)`: if `f` is a P-map on `nonnegOrthant ι`, any two NCP solutions agree. -/
theorem IsPMapOn.eq_of_isNCPSolution (hP : IsPMapOn f (nonnegOrthant ι)) {x y : ι → ℝ}
    (hx : IsNCPSolution f x) (hy : IsNCPSolution f y) : x = y := by
  by_contra hne; obtain ⟨i, hi⟩ := hP x hx.nonneg y hy.nonneg hne
  have hprod : (x i - y i) * (f x i - f y i) = -(x i * f y i + y i * f x i) := by
    linear_combination hx.mul_eq_zero i + hy.mul_eq_zero i
  linarith [mul_nonneg (hx.nonneg i) (hy.map_nonneg i),
    mul_nonneg (hy.nonneg i) (hx.map_nonneg i)]

/-- If `f` is a P-map on `nonnegOrthant ι`, then `ncpSolutionSet f` is a subsingleton. -/
theorem IsPMapOn.subsingleton_ncpSolutionSet (hP : IsPMapOn f (nonnegOrthant ι)) :
    (ncpSolutionSet f).Subsingleton := fun _ hx _ hy ↦ hP.eq_of_isNCPSolution hx hy

/-- A P-map on `nonnegOrthant ι` with a nonempty solution set admits a unique NCP solution. -/
theorem IsPMapOn.existsUnique_isNCPSolution_of_nonempty (hP : IsPMapOn f (nonnegOrthant ι))
    (hne : (ncpSolutionSet f).Nonempty) : ∃! x : ι → ℝ, IsNCPSolution f x :=
  let ⟨x, hx⟩ := hne; ⟨x, hx, fun _ hy ↦ hP.eq_of_isNCPSolution hy hx⟩
end HomogeneityAndPMap

section CopositiveAndMonotone
variable {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → (ι → ℝ)} {X : Set (ι → ℝ)}

private lemma dotProduct_self_pos_of_ne_zero {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hx
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i))

private lemma dotProduct_pos_of_posOrthant {d x : ι → ℝ} (hd : d ∈ posOrthant ι)
    (hx : x ∈ nonnegOrthant ι) (hne : x ≠ 0) : 0 < d ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hne
  exact lt_of_lt_of_le (mul_pos (hd i) (lt_of_le_of_ne (hx i) hi.symm))
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hd j).le (hx j)) (Finset.mem_univ i))

private lemma coord_le_div_of_dotProduct_le {d x : ι → ℝ} {R : ℝ} (hd : d ∈ posOrthant ι)
    (hx : x ∈ nonnegOrthant ι) (hle : d ⬝ᵥ x ≤ R) (i : ι) : x i ≤ R / d i :=
  (le_div_iff₀' (hd i)).mpr <| le_trans
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hd j).le (hx j)) (Finset.mem_univ i)) hle

private lemma dotProduct_add_sub (x a b c d : ι → ℝ) :
    x ⬝ᵥ ((a + b) - (c + d)) = x ⬝ᵥ (a - c) + x ⬝ᵥ (b - d) := by
  rw [show (a + b) - (c + d) = (a - c) + (b - d) by abel, dotProduct_add]

private lemma dotProduct_sum_sub {κ : Type*} (s : Finset κ) (x : ι → ℝ) (a b : κ → ι → ℝ) :
    x ⬝ᵥ (∑ k ∈ s, a k - ∑ k ∈ s, b k) = ∑ k ∈ s, x ⬝ᵥ (a k - b k) := by
  rw [← Finset.sum_sub_distrib, dotProduct_sum]

/-- `f` is copositive on `X` if `0 ≤ x ⬝ᵥ (f x - f 0)` for all `x ∈ X`. -/
def IsCopositiveMapOn (f : (ι → ℝ) → (ι → ℝ)) (X : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ X, 0 ≤ x ⬝ᵥ (f x - f 0)

theorem isCopositiveMapOn_def (f : (ι → ℝ) → (ι → ℝ)) (X : Set (ι → ℝ)) :
    IsCopositiveMapOn f X ↔ ∀ x ∈ X, 0 ≤ x ⬝ᵥ (f x - f 0) := Iff.rfl

@[simp, grind =] theorem isCopositiveMapOn_iff :
    IsCopositiveMapOn f X ↔ ∀ x ∈ X, 0 ≤ x ⬝ᵥ (f x - f 0) := Iff.rfl

/-- `f` is strictly copositive on `X` if `0 < x ⬝ᵥ (f x - f 0)` for all nonzero `x ∈ X`. -/
def IsStrictlyCopositiveMapOn (f : (ι → ℝ) → (ι → ℝ)) (X : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ X, x ≠ 0 → 0 < x ⬝ᵥ (f x - f 0)

theorem isStrictlyCopositiveMapOn_def (f : (ι → ℝ) → (ι → ℝ)) (X : Set (ι → ℝ)) :
    IsStrictlyCopositiveMapOn f X ↔ ∀ x ∈ X, x ≠ 0 → 0 < x ⬝ᵥ (f x - f 0) := Iff.rfl

@[simp, grind =] theorem isStrictlyCopositiveMapOn_iff :
    IsStrictlyCopositiveMapOn f X ↔ ∀ x ∈ X, x ≠ 0 → 0 < x ⬝ᵥ (f x - f 0) := Iff.rfl

/-- `f` is strongly copositive on `X` with modulus `α > 0` if `α * (x ⬝ᵥ x) ≤ x ⬝ᵥ (f x - f 0)`. -/
def IsStronglyCopositiveWithMapOn (f : (ι → ℝ) → (ι → ℝ)) (X : Set (ι → ℝ)) (α : ℝ) : Prop :=
  0 < α ∧ ∀ x ∈ X, α * (x ⬝ᵥ x) ≤ x ⬝ᵥ (f x - f 0)

theorem isStronglyCopositiveWithMapOn_def (f : (ι → ℝ) → (ι → ℝ)) (X : Set (ι → ℝ)) (α : ℝ) :
    IsStronglyCopositiveWithMapOn f X α ↔
      0 < α ∧ ∀ x ∈ X, α * (x ⬝ᵥ x) ≤ x ⬝ᵥ (f x - f 0) := Iff.rfl

@[simp, grind =] theorem isStronglyCopositiveWithMapOn_iff {α : ℝ} :
    IsStronglyCopositiveWithMapOn f X α ↔
      0 < α ∧ ∀ x ∈ X, α * (x ⬝ᵥ x) ≤ x ⬝ᵥ (f x - f 0) := Iff.rfl

/-- `f` is strongly copositive on `X` if `IsStronglyCopositiveWithMapOn f X α` for some `α > 0`. -/
def IsStronglyCopositiveMapOn (f : (ι → ℝ) → (ι → ℝ)) (X : Set (ι → ℝ)) : Prop :=
  ∃ α : ℝ, IsStronglyCopositiveWithMapOn f X α

theorem isStronglyCopositiveMapOn_def (f : (ι → ℝ) → (ι → ℝ)) (X : Set (ι → ℝ)) :
    IsStronglyCopositiveMapOn f X ↔ ∃ α : ℝ, IsStronglyCopositiveWithMapOn f X α := Iff.rfl

@[simp, grind =] theorem isStronglyCopositiveMapOn_iff :
    IsStronglyCopositiveMapOn f X ↔
      ∃ α : ℝ, 0 < α ∧ ∀ x ∈ X, α * (x ⬝ᵥ x) ≤ x ⬝ᵥ (f x - f 0) := Iff.rfl

/-- Every `α`-strongly copositive map is strongly copositive. -/
theorem IsStronglyCopositiveWithMapOn.isStronglyCopositiveMapOn {α : ℝ}
    (hf : IsStronglyCopositiveWithMapOn f X α) : IsStronglyCopositiveMapOn f X := ⟨α, hf⟩

/-- Every `α`-strongly copositive map is strictly copositive. -/
theorem IsStronglyCopositiveWithMapOn.isStrictlyCopositiveMapOn {α : ℝ}
    (hf : IsStronglyCopositiveWithMapOn f X α) : IsStrictlyCopositiveMapOn f X :=
  fun _ hx hne ↦ lt_of_lt_of_le (mul_pos hf.1 (dotProduct_self_pos_of_ne_zero hne)) (hf.2 _ hx)

/-- Every strongly copositive map is strictly copositive. -/
theorem IsStronglyCopositiveMapOn.isStrictlyCopositiveMapOn
    (hf : IsStronglyCopositiveMapOn f X) : IsStrictlyCopositiveMapOn f X :=
  let ⟨_, hα⟩ := hf; hα.isStrictlyCopositiveMapOn

/-- Every strictly copositive map is copositive. -/
theorem IsStrictlyCopositiveMapOn.isCopositiveMapOn (hf : IsStrictlyCopositiveMapOn f X) :
    IsCopositiveMapOn f X := fun x hx ↦
  (eq_or_ne x 0).elim (fun h ↦ by simp [h]) (fun hne ↦ (hf x hx hne).le)

/-- Every strongly copositive map is copositive. -/
theorem IsStronglyCopositiveMapOn.isCopositiveMapOn (hf : IsStronglyCopositiveMapOn f X) :
    IsCopositiveMapOn f X := hf.isStrictlyCopositiveMapOn.isCopositiveMapOn

/-- Pointwise sum of two copositive maps is copositive. -/
theorem IsCopositiveMapOn.add (hf : IsCopositiveMapOn f X) (hg : IsCopositiveMapOn g X) :
    IsCopositiveMapOn (fun x ↦ f x + g x) X := fun x hx ↦
  (dotProduct_add_sub x (f x) (g x) (f 0) (g 0)).symm ▸ add_nonneg (hf x hx) (hg x hx)

/-- Adding a constant vector preserves copositivity. -/
theorem IsCopositiveMapOn.add_const (hf : IsCopositiveMapOn f X) (q : ι → ℝ) :
    IsCopositiveMapOn (fun x ↦ f x + q) X := fun x hx ↦ by
  rw [add_sub_add_right_eq_sub]; exact hf x hx

/-- Finite pointwise sum of copositive maps is copositive. -/
theorem IsCopositiveMapOn.sum {κ : Type*} (s : Finset κ) (F : κ → (ι → ℝ) → (ι → ℝ))
    (hF : ∀ k ∈ s, IsCopositiveMapOn (F k) X) :
    IsCopositiveMapOn (fun x ↦ ∑ k ∈ s, F k x) X := fun x hx ↦
  (dotProduct_sum_sub s x _ _).symm ▸ Finset.sum_nonneg fun k hk ↦ hF k hk x hx

/-- Sum of a strictly copositive map and a copositive map is strictly copositive. -/
theorem IsStrictlyCopositiveMapOn.add_of_copositive (hf : IsStrictlyCopositiveMapOn f X)
    (hg : IsCopositiveMapOn g X) : IsStrictlyCopositiveMapOn (fun x ↦ f x + g x) X :=
  fun x hx hne ↦ (dotProduct_add_sub x (f x) (g x) (f 0) (g 0)).symm ▸
    add_pos_of_pos_of_nonneg (hf x hx hne) (hg x hx)

/-- Pointwise sum of two strictly copositive maps is strictly copositive. -/
theorem IsStrictlyCopositiveMapOn.add (hf : IsStrictlyCopositiveMapOn f X)
    (hg : IsStrictlyCopositiveMapOn g X) : IsStrictlyCopositiveMapOn (fun x ↦ f x + g x) X :=
  hf.add_of_copositive hg.isCopositiveMapOn

/-- Adding a constant vector preserves strict copositivity. -/
theorem IsStrictlyCopositiveMapOn.add_const (hf : IsStrictlyCopositiveMapOn f X) (q : ι → ℝ) :
    IsStrictlyCopositiveMapOn (fun x ↦ f x + q) X := fun x hx hne ↦ by
  rw [add_sub_add_right_eq_sub]; exact hf x hx hne

/-- Nonempty finite sum of strictly copositive maps is strictly copositive. -/
theorem IsStrictlyCopositiveMapOn.sum {κ : Type*} {s : Finset κ} (hs : s.Nonempty)
    (F : κ → (ι → ℝ) → (ι → ℝ)) (hF : ∀ k ∈ s, IsStrictlyCopositiveMapOn (F k) X) :
    IsStrictlyCopositiveMapOn (fun x ↦ ∑ k ∈ s, F k x) X := fun x hx hne ↦
  (dotProduct_sum_sub s x _ _).symm ▸ Finset.sum_pos (fun k hk ↦ hF k hk x hx hne) hs

/-- Pointwise sum of `α`- and `β`-strongly copositive maps is `(α + β)`-strongly copositive. -/
theorem IsStronglyCopositiveWithMapOn.add {α β : ℝ}
    (hf : IsStronglyCopositiveWithMapOn f X α) (hg : IsStronglyCopositiveWithMapOn g X β) :
    IsStronglyCopositiveWithMapOn (fun x ↦ f x + g x) X (α + β) :=
  ⟨add_pos hf.1 hg.1, fun x hx ↦ by
    rw [dotProduct_add_sub, add_mul]; exact add_le_add (hf.2 x hx) (hg.2 x hx)⟩

/-- Pointwise sum of two strongly copositive maps is strongly copositive. -/
theorem IsStronglyCopositiveMapOn.add (hf : IsStronglyCopositiveMapOn f X)
    (hg : IsStronglyCopositiveMapOn g X) : IsStronglyCopositiveMapOn (fun x ↦ f x + g x) X :=
  let ⟨_, hα⟩ := hf; let ⟨_, hβ⟩ := hg; ⟨_, hα.add hβ⟩

/-- `f` is monotone on `X` if `0 ≤ (x - y) ⬝ᵥ (f x - f y)` for all `x, y ∈ X`. -/
def IsMonotoneMapOn (f : (ι → ℝ) → (ι → ℝ)) (X : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, 0 ≤ (x - y) ⬝ᵥ (f x - f y)

theorem isMonotoneMapOn_def (f : (ι → ℝ) → (ι → ℝ)) (X : Set (ι → ℝ)) :
    IsMonotoneMapOn f X ↔ ∀ x ∈ X, ∀ y ∈ X, 0 ≤ (x - y) ⬝ᵥ (f x - f y) := Iff.rfl

@[simp, grind =] theorem isMonotoneMapOn_iff :
    IsMonotoneMapOn f X ↔ ∀ x ∈ X, ∀ y ∈ X, 0 ≤ (x - y) ⬝ᵥ (f x - f y) := Iff.rfl

/-- `f` is strictly monotone on `X` if `0 < (x - y) ⬝ᵥ (f x - f y)` for distinct `x, y ∈ X`. -/
def IsStrictlyMonotoneMapOn (f : (ι → ℝ) → (ι → ℝ)) (X : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 0 < (x - y) ⬝ᵥ (f x - f y)

theorem isStrictlyMonotoneMapOn_def (f : (ι → ℝ) → (ι → ℝ)) (X : Set (ι → ℝ)) :
    IsStrictlyMonotoneMapOn f X ↔
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 0 < (x - y) ⬝ᵥ (f x - f y) := Iff.rfl

@[simp, grind =] theorem isStrictlyMonotoneMapOn_iff :
    IsStrictlyMonotoneMapOn f X ↔
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 0 < (x - y) ⬝ᵥ (f x - f y) := Iff.rfl

/-- Every strictly monotone map is monotone. -/
theorem IsStrictlyMonotoneMapOn.isMonotoneMapOn (hf : IsStrictlyMonotoneMapOn f X) :
    IsMonotoneMapOn f X := fun x hx y hy ↦
  (eq_or_ne x y).elim (fun h ↦ by simp [h]) (fun hne ↦ (hf x hx y hy hne).le)

/-- Every strictly monotone map on `X` is a P-map on `X`. -/
theorem IsStrictlyMonotoneMapOn.isPMapOn (hf : IsStrictlyMonotoneMapOn f X) : IsPMapOn f X := by
  intro x hx y hy hne; by_contra hno; push Not at hno
  have hle : (x - y) ⬝ᵥ (f x - f y) ≤ 0 := Finset.sum_nonpos fun i _ ↦ hno i
  linarith [hf x hx y hy hne]

/-- Every monotone map on a set containing `0` is copositive. -/
theorem IsMonotoneMapOn.isCopositiveMapOn (hf : IsMonotoneMapOn f X) (h0 : (0 : ι → ℝ) ∈ X) :
    IsCopositiveMapOn f X := fun x hx ↦ by simpa only [sub_zero] using hf x hx 0 h0

/-- Every strictly monotone map on a set containing `0` is strictly copositive. -/
theorem IsStrictlyMonotoneMapOn.isStrictlyCopositiveMapOn (hf : IsStrictlyMonotoneMapOn f X)
    (h0 : (0 : ι → ℝ) ∈ X) : IsStrictlyCopositiveMapOn f X :=
  fun x hx hne ↦ by simpa only [sub_zero] using hf x hx 0 h0 hne

/-- Pointwise sum of two monotone maps is monotone. -/
theorem IsMonotoneMapOn.add (hf : IsMonotoneMapOn f X) (hg : IsMonotoneMapOn g X) :
    IsMonotoneMapOn (fun x ↦ f x + g x) X := fun x hx y hy ↦
  (dotProduct_add_sub (x - y) (f x) (g x) (f y) (g y)).symm ▸
    add_nonneg (hf x hx y hy) (hg x hx y hy)

/-- Finite pointwise sum of monotone maps is monotone. -/
theorem IsMonotoneMapOn.sum {κ : Type*} (s : Finset κ) (F : κ → (ι → ℝ) → (ι → ℝ))
    (hF : ∀ k ∈ s, IsMonotoneMapOn (F k) X) :
    IsMonotoneMapOn (fun x ↦ ∑ k ∈ s, F k x) X := fun x hx y hy ↦
  (dotProduct_sum_sub s (x - y) _ _).symm ▸ Finset.sum_nonneg fun k hk ↦ hF k hk x hx y hy

/-- Sum of a strictly monotone map and a monotone map is strictly monotone. -/
theorem IsStrictlyMonotoneMapOn.add_of_monotone (hf : IsStrictlyMonotoneMapOn f X)
    (hg : IsMonotoneMapOn g X) : IsStrictlyMonotoneMapOn (fun x ↦ f x + g x) X :=
  fun x hx y hy hne ↦ (dotProduct_add_sub (x - y) (f x) (g x) (f y) (g y)).symm ▸
    add_pos_of_pos_of_nonneg (hf x hx y hy hne) (hg x hx y hy)

/-- Pointwise sum of two strictly monotone maps is strictly monotone. -/
theorem IsStrictlyMonotoneMapOn.add (hf : IsStrictlyMonotoneMapOn f X)
    (hg : IsStrictlyMonotoneMapOn g X) : IsStrictlyMonotoneMapOn (fun x ↦ f x + g x) X :=
  hf.add_of_monotone hg.isMonotoneMapOn

/-- Nonempty finite sum of strictly monotone maps is strictly monotone. -/
theorem IsStrictlyMonotoneMapOn.sum {κ : Type*} {s : Finset κ} (hs : s.Nonempty)
    (F : κ → (ι → ℝ) → (ι → ℝ)) (hF : ∀ k ∈ s, IsStrictlyMonotoneMapOn (F k) X) :
    IsStrictlyMonotoneMapOn (fun x ↦ ∑ k ∈ s, F k x) X := fun x hx y hy hne ↦
  (dotProduct_sum_sub s (x - y) _ _).symm ▸ Finset.sum_pos (fun k hk ↦ hF k hk x hx y hy hne) hs
end CopositiveAndMonotone

/-! ### `d`-regularity and augmented NCP via Hartman–Stampacchia -/

section DRegular
variable {ι : Type*}

/-- `g` is `d`-regular if no nonzero `x ∈ nonnegOrthant ι` and `t ≥ 0` satisfy
`g x i + t * d i = 0` for `i ∈ posSupport x` and `0 ≤ g x i + t * d i` for `i ∈ zeroSupport x`. -/
def IsDRegular (g : (ι → ℝ) → (ι → ℝ)) (d : ι → ℝ) : Prop :=
  ¬ ∃ (x : ι → ℝ) (t : ℝ), x ∈ nonnegOrthant ι ∧ x ≠ 0 ∧ 0 ≤ t ∧
    (∀ i, 0 < x i → g x i + t * d i = 0) ∧ (∀ i, x i = 0 → 0 ≤ g x i + t * d i)

theorem isDRegular_def (g : (ι → ℝ) → (ι → ℝ)) (d : ι → ℝ) :
    IsDRegular g d ↔
      ¬ ∃ (x : ι → ℝ) (t : ℝ), x ∈ nonnegOrthant ι ∧ x ≠ 0 ∧ 0 ≤ t ∧
        (∀ i, 0 < x i → g x i + t * d i = 0) ∧ (∀ i, x i = 0 → 0 ≤ g x i + t * d i) := Iff.rfl

@[simp, grind =] theorem isDRegular_iff {g : (ι → ℝ) → (ι → ℝ)} {d : ι → ℝ} :
    IsDRegular g d ↔
      ∀ (x : ι → ℝ) (t : ℝ), ¬ ((∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ 0 ≤ t ∧
        (∀ i, 0 < x i → g x i + t * d i = 0) ∧ (∀ i, x i = 0 → 0 ≤ g x i + t * d i)) := by
  simp only [IsDRegular, mem_nonnegOrthant, not_exists]

/-- Reformulation of `IsDRegular` via `IsNCPSolution` of the tilted map `y ↦ g y + t • d`. -/
theorem isDRegular_iff_not_exists_isNCPSolution {g : (ι → ℝ) → (ι → ℝ)} {d : ι → ℝ} :
    IsDRegular g d ↔ ¬ ∃ (x : ι → ℝ) (t : ℝ), x ≠ 0 ∧ 0 ≤ t ∧
      IsNCPSolution (fun y i ↦ g y i + t * d i) x := by
  rw [isDRegular_def]
  exact not_congr ⟨fun ⟨x, t, hx, hne, ht, hpos, hzero⟩ ↦ ⟨x, t, hne, ht, isNCPSolution_iff.mpr
      ⟨hx, fun i ↦ (hx i).eq_or_lt.elim (fun h0 ↦ hzero i h0.symm) (fun h ↦ (hpos i h).ge),
        fun i ↦ (hx i).eq_or_lt.elim (fun h0 ↦ by rw [← h0, zero_mul])
          (fun h ↦ by rw [hpos i h, mul_zero])⟩⟩,
    fun ⟨x, t, hne, ht, hsol⟩ ↦ ⟨x, t, hsol.nonneg, hne, ht,
      fun i hgt ↦ (mul_eq_zero.mp (hsol.mul_eq_zero i)).resolve_left hgt.ne',
      fun i _ ↦ hsol.map_nonneg i⟩⟩
end DRegular

section AugmentedNCP
variable {ι : Type*} [Fintype ι]

/-- The augmented complementarity map `(x, t) ↦ (g x + t • d, r - d ⬝ᵥ x)` on `ι ⊕ Unit → ℝ`. -/
def augmentedNCPMap (g : (ι → ℝ) → (ι → ℝ)) (d : ι → ℝ) (r : ℝ) :
    (ι ⊕ Unit → ℝ) → (ι ⊕ Unit → ℝ) :=
  fun z ↦ Sum.elim (fun i ↦ g (z ∘ Sum.inl) i + z (Sum.inr ()) * d i)
    (fun _ ↦ r - d ⬝ᵥ (z ∘ Sum.inl))

theorem augmentedNCPMap_def (g : (ι → ℝ) → (ι → ℝ)) (d : ι → ℝ) (r : ℝ) (z : ι ⊕ Unit → ℝ) :
    augmentedNCPMap g d r z = Sum.elim (fun i ↦ g (z ∘ Sum.inl) i + z (Sum.inr ()) * d i)
      (fun _ ↦ r - d ⬝ᵥ (z ∘ Sum.inl)) := rfl

@[simp, grind =] theorem augmentedNCPMap_inl (g : (ι → ℝ) → (ι → ℝ)) (d : ι → ℝ) (r : ℝ)
    (z : ι ⊕ Unit → ℝ) (i : ι) :
    augmentedNCPMap g d r z (Sum.inl i) = g (z ∘ Sum.inl) i + z (Sum.inr ()) * d i := rfl

@[simp, grind =] theorem augmentedNCPMap_inr (g : (ι → ℝ) → (ι → ℝ)) (d : ι → ℝ) (r : ℝ)
    (z : ι ⊕ Unit → ℝ) (u : Unit) :
    augmentedNCPMap g d r z (Sum.inr u) = r - d ⬝ᵥ (z ∘ Sum.inl) := rfl

private lemma isNCPSolution_augmentedNCPMap_elim {g : (ι → ℝ) → (ι → ℝ)} {d x : ι → ℝ} {r t : ℝ}
    (ht : 0 ≤ t) (hle : d ⬝ᵥ x ≤ r) (hcomp_t : t * (r - d ⬝ᵥ x) = 0)
    (hsol : IsNCPSolution (fun v i ↦ g v i + t * d i) x) :
    IsNCPSolution (augmentedNCPMap g d r) (Sum.elim x (fun _ ↦ t)) := by
  have hc : Sum.elim x (fun _ : Unit ↦ t) ∘ Sum.inl = x := rfl
  refine isNCPSolution_iff.mpr ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · cases u with | inl i => exact hsol.nonneg i | inr _ => exact ht
  · cases u with
    | inl i => simpa [hc] using hsol.map_nonneg i
    | inr _ => rw [augmentedNCPMap_inr, hc]; linarith
  · cases u with | inl i => simpa [hc] using hsol.mul_eq_zero i | inr _ => simpa [hc] using hcomp_t

private lemma dotProduct_add_smul_eq (x v d : ι → ℝ) (t : ℝ) :
    x ⬝ᵥ (fun i ↦ v i + t * d i) = x ⬝ᵥ v + t * (d ⬝ᵥ x) := by
  simp only [dotProduct, mul_add, Finset.sum_add_distrib]
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- If `z` solves `NCP(augmentedNCPMap f d r)` with `d ⬝ᵥ (z ∘ Sum.inl) < r`, then `z (Sum.inr ())`
vanishes and `z ∘ Sum.inl` solves `NCP(f)`. -/
theorem isNCPSolution_of_augmentedNCP_of_dotProduct_lt {f : (ι → ℝ) → (ι → ℝ)} {d : ι → ℝ}
    {r : ℝ} {z : ι ⊕ Unit → ℝ} (hz : IsNCPSolution (augmentedNCPMap f d r) z)
    (hlt : d ⬝ᵥ (z ∘ Sum.inl) < r) : z (Sum.inr ()) = 0 ∧ IsNCPSolution f (z ∘ Sum.inl) := by
  have ht0 : z (Sum.inr ()) = 0 := (mul_eq_zero.mp (by
    simpa only [augmentedNCPMap_inr] using hz.mul_eq_zero (Sum.inr ()))).resolve_right
      (sub_pos.mpr hlt).ne'
  exact ⟨ht0, isNCPSolution_iff.mpr ⟨fun i ↦ hz.nonneg (Sum.inl i),
    fun i ↦ by simpa [ht0] using hz.map_nonneg (Sum.inl i),
    fun i ↦ by simpa [ht0] using hz.mul_eq_zero (Sum.inl i)⟩⟩

/-- Without homogeneity, `g` is `d`-regular iff no `r > 0` admits a nonzero augmented solution. -/
theorem isDRegular_iff_not_exists_augmentedNCP {g : (ι → ℝ) → (ι → ℝ)} {d : ι → ℝ}
    (hd : d ∈ posOrthant ι) :
    IsDRegular g d ↔ ¬ ∃ r > 0, ∃ z : ι ⊕ Unit → ℝ,
      IsNCPSolution (augmentedNCPMap g d r) z ∧ (z ∘ Sum.inl) ≠ 0 := by
  rw [isDRegular_iff_not_exists_isNCPSolution]
  exact not_congr ⟨fun ⟨x, t, hne, ht, hsol⟩ ↦
      ⟨d ⬝ᵥ x, dotProduct_pos_of_posOrthant hd hsol.nonneg hne, Sum.elim x (fun _ ↦ t),
        isNCPSolution_augmentedNCPMap_elim ht le_rfl (by simp) hsol, hne⟩,
    fun ⟨_, _, z, hz, hne⟩ ↦ ⟨z ∘ Sum.inl, z (Sum.inr ()), hne, hz.nonneg (Sum.inr ()),
      isNCPSolution_iff.mpr ⟨fun i ↦ hz.nonneg (Sum.inl i),
        fun i ↦ by simpa using hz.map_nonneg (Sum.inl i),
        fun i ↦ by simpa using hz.mul_eq_zero (Sum.inl i)⟩⟩⟩

/-- Universal form of `Complementarity.isDRegular_iff_not_exists_augmentedNCP`. -/
theorem isDRegular_iff_forall_augmentedNCP {g : (ι → ℝ) → (ι → ℝ)} {d : ι → ℝ}
    (hd : d ∈ posOrthant ι) :
    IsDRegular g d ↔ ∀ r > 0, ¬ ∃ z : ι ⊕ Unit → ℝ,
      IsNCPSolution (augmentedNCPMap g d r) z ∧ (z ∘ Sum.inl) ≠ 0 := by
  rw [isDRegular_iff_not_exists_augmentedNCP hd]; push Not; exact Iff.rfl

/-- Under positive homogeneity, `g` is `d`-regular iff `NCP(augmentedNCPMap g d r)` has no nonzero
solution for a fixed `r > 0`. -/
theorem isDRegular_iff_augmentedNCP_of_isPosHomogeneousOfDeg {g : (ι → ℝ) → (ι → ℝ)} {α : ℝ}
    (hhom : IsPosHomogeneousOfDeg g α) {d : ι → ℝ} (hd : d ∈ posOrthant ι) {r : ℝ} (hr : 0 < r) :
    IsDRegular g d ↔ ¬ ∃ z : ι ⊕ Unit → ℝ,
      IsNCPSolution (augmentedNCPMap g d r) z ∧ (z ∘ Sum.inl) ≠ 0 := by
  refine ⟨fun hreg ↦ (isDRegular_iff_forall_augmentedNCP hd).mp hreg r hr, fun hno ↦ ?_⟩
  rw [isDRegular_iff_not_exists_isNCPSolution]; rintro ⟨x, t, hne, ht, hsol⟩
  have hs := dotProduct_pos_of_posOrthant hd hsol.nonneg hne
  set c : ℝ := r / (d ⬝ᵥ x); have hc : 0 < c := div_pos hr hs
  have hcα : 0 < c ^ α := Real.rpow_pos_of_pos hc α
  have hdx' : d ⬝ᵥ (c • x) = r := by
    rw [dotProduct_smul, smul_eq_mul]; exact div_mul_cancel₀ r hs.ne'
  have hgx' : g (c • x) = (c ^ α) • g x := hhom c hc x hsol.nonneg
  have hsol' : IsNCPSolution (fun v i ↦ g v i + (c ^ α * t) * d i) (c • x) :=
    isNCPSolution_iff.mpr ⟨fun i ↦ mul_nonneg hc.le (hsol.nonneg i), fun i ↦ by
      rw [hgx']; simp only [Pi.smul_apply, smul_eq_mul]
      rw [show c ^ α * g x i + c ^ α * t * d i = c ^ α * (g x i + t * d i) by ring]
      exact mul_nonneg hcα.le (hsol.map_nonneg i), fun i ↦ by
      rw [hgx']; simp only [Pi.smul_apply, smul_eq_mul]
      rw [show c * x i * (c ^ α * g x i + c ^ α * t * d i) =
        (c * c ^ α) * (x i * (g x i + t * d i)) by ring, hsol.mul_eq_zero i, mul_zero]⟩
  exact hno ⟨Sum.elim (c • x) (fun _ ↦ c ^ α * t), isNCPSolution_augmentedNCPMap_elim
    (mul_nonneg hcα.le ht) hdx'.le (by simp [hdx']) hsol',
    fun h0 ↦ hne ((smul_eq_zero.mp h0).resolve_left hc.ne')⟩

/-- Under positive homogeneity, `g` is `d`-regular iff some `r > 0` admits no nonzero augmented
NCP solution. -/
theorem isDRegular_iff_exists_not_augmentedNCP_of_posHomog {g : (ι → ℝ) → (ι → ℝ)} {α : ℝ}
    (hhom : IsPosHomogeneousOfDeg g α) {d : ι → ℝ} (hd : d ∈ posOrthant ι) :
    IsDRegular g d ↔ ∃ r > 0, ¬ ∃ z : ι ⊕ Unit → ℝ,
      IsNCPSolution (augmentedNCPMap g d r) z ∧ (z ∘ Sum.inl) ≠ 0 :=
  ⟨fun hreg ↦ ⟨1, one_pos, (isDRegular_iff_forall_augmentedNCP hd).mp hreg 1 one_pos⟩,
    fun ⟨_, hr, hno⟩ ↦ (isDRegular_iff_augmentedNCP_of_isPosHomogeneousOfDeg hhom hd hr).mpr hno⟩

/-- **Augmented NCP existence via Hartman–Stampacchia**: for any `ContinuousOn f (nonnegOrthant ι)`,
`d ∈ posOrthant ι`, and `0 < r`, `NCP(augmentedNCPMap f d r)` admits a solution. -/
theorem exists_augmentedNCP_sol {f : (ι → ℝ) → (ι → ℝ)}
    (hf : ContinuousOn f (nonnegOrthant ι)) {d : ι → ℝ} (hd : d ∈ posOrthant ι)
    {r : ℝ} (hr : 0 < r) : ∃ z : ι ⊕ Unit → ℝ, IsNCPSolution (augmentedNCPMap f d r) z := by
  classical
  let K : Set (EuclideanSpace ℝ ι) := {z | (∀ i, 0 ≤ z.ofLp i) ∧ d ⬝ᵥ z.ofLp ≤ r}
  have hconv : Convex ℝ K := fun u hu v hv a b ha hb hab ↦
    ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), by
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      calc a * (d ⬝ᵥ u.ofLp) + b * (d ⬝ᵥ v.ofLp) ≤ a * r + b * r :=
            add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
        _ = r := by linear_combination r * hab⟩
  have hclosed : IsClosed K := by
    rw [show K = (⋂ i : ι, {z : EuclideanSpace ℝ ι | 0 ≤ z.ofLp i}) ∩
      {z : EuclideanSpace ℝ ι | d ⬝ᵥ z.ofLp ≤ r} by ext z; simp [K]]
    exact (isClosed_iInter fun i ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)).inter
      (isClosed_le (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)) continuous_const)
  have hbound : Bornology.IsBounded K := (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨Real.sqrt (∑ i : ι, (r / d i) ^ 2), fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine Real.le_sqrt_of_sq_le ?_; rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (hz.1 i) (coord_le_div_of_dotProduct_le hd hz.1 hz.2 i) 2⟩
  have hG : ContinuousOn (fun z : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (f z.ofLp)) K :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp_continuousOn <| hf.comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).continuousOn fun _ h ↦ h.1
  have hne : K.Nonempty := ⟨0, fun _ ↦ le_refl 0, by simp [hr.le]⟩
  obtain ⟨x, hx⟩ := GameTheory.exists_isVariationalInequalitySol_of_compact_convex
    hne (Metric.isCompact_of_isClosed_isBounded hclosed hbound) hconv hG
  have hxm : x ∈ K := hx.mem
  have hvi : ∀ y ∈ K, 0 ≤ f x.ofLp ⬝ᵥ (y.ofLp - x.ofLp) := fun y hy ↦ by
    have hi := hx.inner_nonneg hy; rw [PiLp.inner_apply] at hi
    simpa only [dotProduct, WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial,
      mul_comm] using hi
  have hneg : 0 ≤ -(x.ofLp ⬝ᵥ f x.ofLp) := by
    simpa [dotProduct_neg, dotProduct_comm] using hvi 0 ⟨fun _ ↦ le_refl 0, by simp [hr.le]⟩
  have hsing : ∀ (v : ι → ℝ) (i : ι), v ⬝ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp = v i :=
    fun _ _ ↦ by simp [dotProduct, EuclideanSpace.single, PiLp.single_apply]
  rcases hxm.2.lt_or_eq with hlt | heq_r
  · have hfx_nn : ∀ i, 0 ≤ f x.ofLp i := fun i ↦ by
      set ε : ℝ := (r - d ⬝ᵥ x.ofLp) / d i
      let y : EuclideanSpace ℝ ι := x + ε • EuclideanSpace.single i 1
      have htest := hvi y ⟨fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [y, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
            Pi.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, ite_true]
          linarith [hxm.1 j, div_pos (sub_pos.mpr hlt) (hd j)]
        · simp [y, EuclideanSpace.single, hji, hxm.1 j], by
        simp only [y, WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul,
          smul_eq_mul, hsing]; dsimp only [ε]; rw [div_mul_cancel₀ _ (hd i).ne']; linarith⟩
      rw [show y.ofLp - x.ofLp = ε • (EuclideanSpace.single i (1 : ℝ)).ofLp by ext j; simp [y],
        dotProduct_smul, smul_eq_mul, hsing] at htest
      exact nonneg_of_mul_nonneg_right htest (div_pos (sub_pos.mpr hlt) (hd i))
    have hdot_eq : x.ofLp ⬝ᵥ f x.ofLp = 0 := le_antisymm (by linarith)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hxm.1 i) (hfx_nn i))
    exact ⟨Sum.elim x.ofLp (fun _ ↦ 0), isNCPSolution_augmentedNCPMap_elim le_rfl hlt.le
      (zero_mul _)
      (by simpa using isNCPSolution_iff_dotProduct_eq_zero.mpr ⟨hxm.1, hfx_nn, hdot_eq⟩)⟩
  · set t : ℝ := -(x.ofLp ⬝ᵥ f x.ofLp) / r
    have hfx_t : ∀ j, 0 ≤ f x.ofLp j + t * d j := fun j ↦ by
      have hq : 0 < r / d j := div_pos hr (hd j)
      let y : EuclideanSpace ℝ ι := (r / d j) • EuclideanSpace.single j 1
      have htest := hvi y ⟨fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp only [y, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            EuclideanSpace.single, PiLp.single_apply, ite_true, mul_one]; exact hq.le
        · simp [y, EuclideanSpace.single, hij], by
        simp only [y, WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul, hsing]
        rw [div_mul_cancel₀ _ (hd j).ne']⟩
      rw [dotProduct_sub, show f x.ofLp ⬝ᵥ y.ofLp = (r / d j) * f x.ofLp j by
        simp only [y, WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul, hsing],
        dotProduct_comm (f x.ofLp) x.ofLp, show r / d j * f x.ofLp j - x.ofLp ⬝ᵥ f x.ofLp =
          r / d j * (f x.ofLp j + t * d j) by
            dsimp only [t]; have := (hd j).ne'; have := hr.ne'; field_simp; ring] at htest
      exact nonneg_of_mul_nonneg_right htest hq
    have hdot_sum : x.ofLp ⬝ᵥ (fun j ↦ f x.ofLp j + t * d j) = 0 := by
      rw [dotProduct_add_smul_eq, heq_r]; dsimp only [t]; rw [div_mul_cancel₀ _ hr.ne']; ring
    exact ⟨Sum.elim x.ofLp (fun _ ↦ t), isNCPSolution_augmentedNCPMap_elim
      (div_nonneg hneg hr.le) heq_r.le (by simp [heq_r])
      (isNCPSolution_iff_dotProduct_eq_zero.mpr ⟨hxm.1, hfx_t, hdot_sum⟩)⟩

/-- Strict copositivity on `nonnegOrthant ι` implies `d`-regularity of `shiftedMap f`. -/
theorem isDRegular_of_isStrictlyCopositiveMapOn {f : (ι → ℝ) → (ι → ℝ)}
    (hf : IsStrictlyCopositiveMapOn f (nonnegOrthant ι)) {d : ι → ℝ} (hd : d ∈ posOrthant ι) :
    IsDRegular (shiftedMap f) d := by
  rw [isDRegular_iff_not_exists_isNCPSolution]; rintro ⟨x, t, hne, ht, hsol⟩
  have hzero := (isNCPSolution_iff_dotProduct_eq_zero.mp hsol).2.2
  rw [dotProduct_add_smul_eq, shiftedMap_def] at hzero
  linarith [hf x hsol.nonneg hne,
    mul_nonneg ht (dotProduct_pos_of_posOrthant hd hsol.nonneg hne).le]
end AugmentedNCP

/-! ### Moré's and Karamardian's existence and compactness theorems -/

section ExistenceAndCompactness
variable {ι : Type*} [Fintype ι]

private lemma isCompact_weightedSimplex {d : ι → ℝ} (hd : d ∈ posOrthant ι) :
    IsCompact {u : ι → ℝ | u ∈ nonnegOrthant ι ∧ d ⬝ᵥ u = 1} := by
  have hclosed : IsClosed {u : ι → ℝ | u ∈ nonnegOrthant ι ∧ d ⬝ᵥ u = 1} := by
    change IsClosed (nonnegOrthant ι ∩ {u : ι → ℝ | d ⬝ᵥ u = 1})
    exact isClosed_nonnegOrthant.inter (isClosed_eq
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i))
      continuous_const)
  exact (isCompact_univ_pi fun i : ι ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1 / d i))
    |>.of_isClosed_subset hclosed fun u ⟨hu, hdot⟩ i _ ↦
      ⟨hu i, coord_le_div_of_dotProduct_le hd hu hdot.le i⟩

private lemma nonempty_and_isCompact_of_bound {f : (ι → ℝ) → (ι → ℝ)}
    (hf : ContinuousOn f (nonnegOrthant ι)) {d : ι → ℝ} (hd : d ∈ posOrthant ι) {R : ℝ}
    (hR : 0 < R)
    (hb : ∀ (x : ι → ℝ) (t : ℝ), x ∈ nonnegOrthant ι → 0 ≤ t →
      (∀ i, 0 ≤ f x i + t * d i) → (∀ i, x i * (f x i + t * d i) = 0) → d ⬝ᵥ x < R) :
    (ncpSolutionSet f).Nonempty ∧ IsCompact (ncpSolutionSet f) := by
  obtain ⟨z, hz⟩ := exists_augmentedNCP_sol hf hd hR
  have hlt : d ⬝ᵥ (z ∘ Sum.inl) < R := hb (z ∘ Sum.inl) (z (Sum.inr ()))
    (fun i ↦ hz.nonneg (Sum.inl i)) (hz.nonneg (Sum.inr ()))
    (fun i ↦ by simpa using hz.map_nonneg (Sum.inl i))
    (fun i ↦ by simpa using hz.mul_eq_zero (Sum.inl i))
  refine ⟨⟨z ∘ Sum.inl, (isNCPSolution_of_augmentedNCP_of_dotProduct_lt hz hlt).2⟩,
    (isCompact_univ_pi fun i : ι ↦ isCompact_Icc (a := (0 : ℝ)) (b := R / d i)).of_isClosed_subset
      (isClosed_ncpSolutionSet hf) fun x hx i _ ↦ ⟨hx.nonneg i,
        coord_le_div_of_dotProduct_le hd hx.nonneg (hb x 0 hx.nonneg le_rfl
          (fun j ↦ by simpa using hx.map_nonneg j) (fun j ↦ by simpa using hx.mul_eq_zero j)).le i⟩⟩

/-- **Moré's theorem (1974)**: if `f` is continuous and strictly copositive on `nonnegOrthant ι`,
and `c lam → ∞` as `lam → ∞` with `c lam * (x ⬝ᵥ (f x - f 0)) ≤ x ⬝ᵥ (f (lam • x) - f 0)` for
`lam ≥ 1` and `x ∈ nonnegOrthant ι`, then `ncpSolutionSet f` is nonempty and compact. -/
theorem nonempty_and_isCompact_ncpSolutionSet_of_strictlyCopositive_growth
    {f : (ι → ℝ) → (ι → ℝ)} (hf : ContinuousOn f (nonnegOrthant ι))
    (hstrict : IsStrictlyCopositiveMapOn f (nonnegOrthant ι))
    {c : ℝ → ℝ} (hc_top : Tendsto c atTop atTop)
    (hgrow : ∀ lam ≥ (1 : ℝ), ∀ x ∈ nonnegOrthant ι,
      c lam * (x ⬝ᵥ (f x - f 0)) ≤ x ⬝ᵥ (f (lam • x) - f 0)) :
    (ncpSolutionSet f).Nonempty ∧ IsCompact (ncpSolutionSet f) := by
  classical
  let d : ι → ℝ := fun _ ↦ 1; have hd : d ∈ posOrthant ι := fun _ ↦ one_pos
  by_cases hemp : IsEmpty ι
  · exact nonempty_and_isCompact_of_bound hf hd one_pos fun _ _ _ _ _ _ ↦ by simp [dotProduct]
  · rw [not_isEmpty_iff] at hemp; obtain ⟨i₀⟩ := hemp
    let S : Set (ι → ℝ) := {u | u ∈ nonnegOrthant ι ∧ d ⬝ᵥ u = 1}
    have hS_sub : S ⊆ nonnegOrthant ι := fun _ hu ↦ hu.1
    have hS_ne : S.Nonempty := ⟨Pi.single i₀ (1 : ℝ), fun j ↦ by
      by_cases hji : j = i₀
      · subst hji; simp
      · simp [hji], by simp [d, dotProduct]⟩
    have hφ : ContinuousOn (fun u : ι → ℝ ↦ u ⬝ᵥ (f u - f 0)) S :=
      continuousOn_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).continuousOn.mul
        (((continuous_apply i).comp_continuousOn (hf.mono hS_sub)).sub continuousOn_const)
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_weightedSimplex hd).exists_isMinOn hS_ne hφ
    set m : ℝ := u₀ ⬝ᵥ (f u₀ - f 0)
    have hm : 0 < m := hstrict u₀ hu₀S.1 fun h0 ↦ by
      have := hu₀S.2; rw [h0, dotProduct_zero] at this; norm_num at this
    set M : ℝ := ∑ i : ι, |f 0 i|
    have hM_bound : ∀ u ∈ S, -(u ⬝ᵥ f 0) ≤ M := fun u hu ↦ by
      rw [show -(u ⬝ᵥ f 0) = ∑ i : ι, u i * (-f 0 i) by
        simp only [dotProduct, ← Finset.sum_neg_distrib, mul_neg]]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hui : u i ≤ 1 := by simpa [d] using coord_le_div_of_dotProduct_le hd hu.1 hu.2.le i
      calc u i * (-f 0 i) ≤ u i * |f 0 i| := mul_le_mul_of_nonneg_left (neg_le_abs _) (hu.1 i)
        _ ≤ 1 * |f 0 i| := mul_le_mul_of_nonneg_right hui (abs_nonneg _)
        _ = |f 0 i| := one_mul _
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hc_top.eventually_gt_atTop (M / m))
    set R : ℝ := max R₀ 1; have hR_ge : 1 ≤ R := le_max_right R₀ 1
    refine nonempty_and_isCompact_of_bound hf hd (lt_of_lt_of_le one_pos hR_ge)
      fun x t hx ht _ hcomp ↦ ?_
    by_contra hge; push Not at hge
    set lam : ℝ := d ⬝ᵥ x; have hlg : 1 ≤ lam := le_trans hR_ge hge
    have hlp : 0 < lam := lt_of_lt_of_le one_pos hlg
    set u : ι → ℝ := lam⁻¹ • x
    have huS : u ∈ S := ⟨smul_mem_nonnegOrthant (inv_nonneg.mpr hlp.le) hx, by
      rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hlp.ne']⟩
    have hx_eq : lam • u = x := smul_inv_smul₀ hlp.ne' x
    have hcl : M / m < c lam := hR₀ lam (le_trans (le_max_left R₀ 1) hge)
    have hcl_pos : 0 < c lam :=
      lt_of_le_of_lt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hm.le) hcl
    have hmc : M < c lam * m := by
      simpa [div_mul_cancel₀ _ hm.ne'] using mul_lt_mul_of_pos_right hcl hm
    have hgrow_u := hgrow lam hlg u huS.1; rw [hx_eq] at hgrow_u
    have hsplit : u ⬝ᵥ f x = u ⬝ᵥ (f x - f 0) + u ⬝ᵥ f 0 := by rw [dotProduct_sub, sub_add_cancel]
    have hu_fx : 0 < u ⬝ᵥ f x := by
      linarith [mul_le_mul_of_nonneg_left (hu₀_min huS) hcl_pos.le, hM_bound u huS]
    have hpos_fx : 0 < x ⬝ᵥ f x := by
      rw [show x ⬝ᵥ f x = lam * (u ⬝ᵥ f x) by rw [← hx_eq, smul_dotProduct, smul_eq_mul]]
      exact mul_pos hlp hu_fx
    have hzero : x ⬝ᵥ (fun i ↦ f x i + t * d i) = 0 := Finset.sum_eq_zero fun i _ ↦ hcomp i
    rw [dotProduct_add_smul_eq] at hzero; linarith [mul_nonneg ht hlp.le]

/-- Nonemptiness corollary of Moré's theorem. -/
theorem nonempty_ncpSolutionSet_of_strictlyCopositive_growth {f : (ι → ℝ) → (ι → ℝ)}
    (hf : ContinuousOn f (nonnegOrthant ι)) (hs : IsStrictlyCopositiveMapOn f (nonnegOrthant ι))
    {c : ℝ → ℝ} (hc : Tendsto c atTop atTop)
    (hg : ∀ lam ≥ (1 : ℝ), ∀ x ∈ nonnegOrthant ι,
      c lam * (x ⬝ᵥ (f x - f 0)) ≤ x ⬝ᵥ (f (lam • x) - f 0)) : (ncpSolutionSet f).Nonempty :=
  (nonempty_and_isCompact_ncpSolutionSet_of_strictlyCopositive_growth hf hs hc hg).1

/-- Compactness corollary of Moré's theorem. -/
theorem isCompact_ncpSolutionSet_of_strictlyCopositive_growth {f : (ι → ℝ) → (ι → ℝ)}
    (hf : ContinuousOn f (nonnegOrthant ι)) (hs : IsStrictlyCopositiveMapOn f (nonnegOrthant ι))
    {c : ℝ → ℝ} (hc : Tendsto c atTop atTop)
    (hg : ∀ lam ≥ (1 : ℝ), ∀ x ∈ nonnegOrthant ι,
      c lam * (x ⬝ᵥ (f x - f 0)) ≤ x ⬝ᵥ (f (lam • x) - f 0)) : IsCompact (ncpSolutionSet f) :=
  (nonempty_and_isCompact_ncpSolutionSet_of_strictlyCopositive_growth hf hs hc hg).2

/-- Positive-homogeneity specialization of Moré's theorem (`c lam = lam ^ α` for `0 < α`). -/
theorem nonempty_and_isCompact_ncpSolutionSet_of_strictlyCopositive_homog
    {f : (ι → ℝ) → (ι → ℝ)} {α : ℝ} (hf : ContinuousOn f (nonnegOrthant ι))
    (hs : IsStrictlyCopositiveMapOn f (nonnegOrthant ι)) (hα : 0 < α)
    (hhom : IsPosHomogeneousOfDeg (shiftedMap f) α) :
    (ncpSolutionSet f).Nonempty ∧ IsCompact (ncpSolutionSet f) :=
  nonempty_and_isCompact_ncpSolutionSet_of_strictlyCopositive_growth hf hs (tendsto_rpow_atTop hα)
    fun lam hlam x hx ↦ by
      rw [show f (lam • x) - f 0 = (lam ^ α) • (f x - f 0) from
        hhom lam (lt_of_lt_of_le one_pos hlam) x hx, dotProduct_smul, smul_eq_mul]

private lemma exists_bound_of_isDRegular {f : (ι → ℝ) → (ι → ℝ)} {α : ℝ}
    (hf : ContinuousOn f (nonnegOrthant ι)) (hα : 0 < α)
    (hhom : IsPosHomogeneousOfDeg (shiftedMap f) α) {d : ι → ℝ} (hd : d ∈ posOrthant ι)
    (hreg : IsDRegular (shiftedMap f) d) :
    ∃ R > (0 : ℝ), ∀ (x : ι → ℝ) (t : ℝ), x ∈ nonnegOrthant ι → 0 ≤ t →
      (∀ i, 0 ≤ f x i + t * d i) → (∀ i, x i * (f x i + t * d i) = 0) → d ⬝ᵥ x < R := by
  by_contra hno; push Not at hno
  choose x t hx_nn ht_nn hfx_nn hcomp hge using fun n : ℕ ↦ hno ((n : ℝ) + 1) (by positivity)
  let r : ℕ → ℝ := fun n ↦ d ⬝ᵥ x n
  have hr_pos : ∀ n, 0 < r n := fun n ↦ lt_of_lt_of_le (by positivity) (hge n)
  have hr_rpow : ∀ n, 0 < (r n) ^ α := fun n ↦ Real.rpow_pos_of_pos (hr_pos n) α
  let u : ℕ → ι → ℝ := fun n ↦ (r n)⁻¹ • x n
  let s : ℕ → ℝ := fun n ↦ ((r n) ^ α)⁻¹ * t n
  have huS : ∀ n, u n ∈ {v | v ∈ nonnegOrthant ι ∧ d ⬝ᵥ v = 1} := fun n ↦
    ⟨smul_mem_nonnegOrthant (inv_nonneg.mpr (hr_pos n).le) (hx_nn n), by
      rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (hr_pos n).ne']⟩
  obtain ⟨uStar, huStarS, φ, hφ_mono, hu_lim⟩ := (isCompact_weightedSimplex hd).tendsto_subseq huS
  have hr_inv_lim : Tendsto (fun k ↦ ((r (φ k)) ^ α)⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop hα).comp <| tendsto_atTop_mono (fun k ↦ le_trans
      (le_trans (Nat.cast_le.mpr (hφ_mono.id_le k)) (by linarith)) (hge (φ k)))
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hshift_eq : ∀ n i, shiftedMap f (u n) i + ((r n) ^ α)⁻¹ * f 0 i + s n * d i =
      ((r n) ^ α)⁻¹ * (f (x n) i + t n * d i) := fun n i ↦ by
    have hhom_n := congrFun (hhom (r n) (hr_pos n) (u n) (huS n).1) i
    rw [show (r n) • u n = x n from smul_inv_smul₀ (hr_pos n).ne' (x n)] at hhom_n
    simp only [Pi.smul_apply, smul_eq_mul, shiftedMap_apply] at hhom_n ⊢
    rw [show f (x n) i = (r n) ^ α * (f (u n) i - f 0 i) + f 0 i by linarith]; dsimp only [s]
    have hc : ((r n) ^ α)⁻¹ * ((r n) ^ α * (f (u n) i - f 0 i)) = f (u n) i - f 0 i := by
      rw [← mul_assoc, inv_mul_cancel₀ (hr_rpow n).ne', one_mul]
    linear_combination -hc
  have hcomp_u : ∀ n i,
      u n i * (shiftedMap f (u n) i + ((r n) ^ α)⁻¹ * f 0 i + s n * d i) = 0 := fun n i ↦ by
    rw [hshift_eq n i]; simp only [u, Pi.smul_apply, smul_eq_mul]
    rw [show (r n)⁻¹ * x n i * (((r n) ^ α)⁻¹ * (f (x n) i + t n * d i)) =
      ((r n)⁻¹ * ((r n) ^ α)⁻¹) * (x n i * (f (x n) i + t n * d i)) by ring, hcomp n i, mul_zero]
  have hs_eq : ∀ n, s n = -(u n ⬝ᵥ shiftedMap f (u n)) - ((r n) ^ α)⁻¹ * (u n ⬝ᵥ f 0) := fun n ↦ by
    have hsum0 : ∑ i : ι, u n i * (shiftedMap f (u n) i + ((r n) ^ α)⁻¹ * f 0 i + s n * d i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hcomp_u n i
    have hexp : ∑ i : ι, u n i * (shiftedMap f (u n) i + ((r n) ^ α)⁻¹ * f 0 i + s n * d i) =
        u n ⬝ᵥ shiftedMap f (u n) + ((r n) ^ α)⁻¹ * (u n ⬝ᵥ f 0) + s n * (d ⬝ᵥ u n) := by
      simp only [dotProduct, mul_add, Finset.sum_add_distrib]; congr 1
      · congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, (huS n).2, mul_one] at hsum0; linarith
  have hg_lim : Tendsto (fun k ↦ shiftedMap f (u (φ k))) atTop (𝓝 (shiftedMap f uStar)) :=
    ((continuousOn_shiftedMap hf) uStar huStarS.1).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall fun k ↦ (huS (φ k)).1⟩)
  have hu_c : ∀ i, Tendsto (fun k ↦ u (φ k) i) atTop (𝓝 (uStar i)) := fun i ↦
    (continuous_apply i).tendsto uStar |>.comp hu_lim
  have hg_c : ∀ i, Tendsto (fun k ↦ shiftedMap f (u (φ k)) i) atTop (𝓝 (shiftedMap f uStar i)) :=
    fun i ↦ (continuous_apply i).tendsto (shiftedMap f uStar) |>.comp hg_lim
  set sStar : ℝ := -(uStar ⬝ᵥ shiftedMap f uStar)
  have hs_lim : Tendsto (fun k ↦ s (φ k)) atTop (𝓝 sStar) := by
    rw [show (fun k ↦ s (φ k)) = fun k ↦ -(u (φ k) ⬝ᵥ shiftedMap f (u (φ k))) -
      ((r (φ k)) ^ α)⁻¹ * (u (φ k) ⬝ᵥ f 0) from funext fun k ↦ hs_eq (φ k)]
    simpa [sStar, dotProduct] using (tendsto_finsetSum Finset.univ fun i _ ↦
      (hu_c i).mul (hg_c i)).neg.sub (hr_inv_lim.mul <| tendsto_finsetSum Finset.univ fun i _ ↦
        (hu_c i).mul (tendsto_const_nhds (x := f 0 i)))
  have hcoord : ∀ i, Tendsto
      (fun k ↦ shiftedMap f (u (φ k)) i + ((r (φ k)) ^ α)⁻¹ * f 0 i + s (φ k) * d i)
      atTop (𝓝 (shiftedMap f uStar i + sStar * d i)) := fun i ↦ by
    simpa using ((hg_c i).add (hr_inv_lim.mul tendsto_const_nhds)).add
      (hs_lim.mul tendsto_const_nhds)
  rw [isDRegular_iff_not_exists_isNCPSolution] at hreg
  refine hreg ⟨uStar, sStar,
    fun h0 ↦ by have := huStarS.2; rw [h0, dotProduct_zero] at this; norm_num at this,
    ge_of_tendsto' hs_lim fun k ↦ mul_nonneg (inv_nonneg.mpr (hr_rpow (φ k)).le) (ht_nn (φ k)),
    isNCPSolution_iff.mpr ⟨huStarS.1, fun i ↦ ge_of_tendsto' (hcoord i) fun k ↦ by
      rw [hshift_eq (φ k) i]; exact mul_nonneg (inv_nonneg.mpr (hr_rpow (φ k)).le) (hfx_nn (φ k) i),
      fun i ↦ tendsto_nhds_unique (((hu_c i).mul (hcoord i)).congr
        fun k ↦ hcomp_u (φ k) i) tendsto_const_nhds⟩⟩
end ExistenceAndCompactness

section Karamardian
variable {ι : Type*} [Finite ι]

/-- **Karamardian's theorem (1972)**: if `f` is continuous on `nonnegOrthant ι`, `shiftedMap f` is
positively homogeneous of degree `α > 0`, and `shiftedMap f` is `d`-regular for some
`d ∈ posOrthant ι`, then `ncpSolutionSet f` is nonempty and compact. -/
theorem nonempty_and_isCompact_ncpSolutionSet_of_isDRegular
    {f : (ι → ℝ) → (ι → ℝ)} {α : ℝ} (hf : ContinuousOn f (nonnegOrthant ι))
    (hα : 0 < α) (hhom : IsPosHomogeneousOfDeg (shiftedMap f) α)
    {d : ι → ℝ} (hd : d ∈ posOrthant ι) (hreg : IsDRegular (shiftedMap f) d) :
    (ncpSolutionSet f).Nonempty ∧ IsCompact (ncpSolutionSet f) := by
  have := Fintype.ofFinite ι
  obtain ⟨_, hR_pos, hR_bound⟩ := exists_bound_of_isDRegular hf hα hhom hd hreg
  exact nonempty_and_isCompact_of_bound hf hd hR_pos hR_bound

/-- Nonemptiness corollary of Karamardian's theorem. -/
theorem nonempty_ncpSolutionSet_of_isDRegular {f : (ι → ℝ) → (ι → ℝ)} {α : ℝ}
    (hf : ContinuousOn f (nonnegOrthant ι)) (hα : 0 < α)
    (hhom : IsPosHomogeneousOfDeg (shiftedMap f) α) {d : ι → ℝ} (hd : d ∈ posOrthant ι)
    (hreg : IsDRegular (shiftedMap f) d) : (ncpSolutionSet f).Nonempty :=
  (nonempty_and_isCompact_ncpSolutionSet_of_isDRegular hf hα hhom hd hreg).1

/-- Compactness corollary of Karamardian's theorem. -/
theorem isCompact_ncpSolutionSet_of_isDRegular {f : (ι → ℝ) → (ι → ℝ)} {α : ℝ}
    (hf : ContinuousOn f (nonnegOrthant ι)) (hα : 0 < α)
    (hhom : IsPosHomogeneousOfDeg (shiftedMap f) α) {d : ι → ℝ} (hd : d ∈ posOrthant ι)
    (hreg : IsDRegular (shiftedMap f) d) : IsCompact (ncpSolutionSet f) :=
  (nonempty_and_isCompact_ncpSolutionSet_of_isDRegular hf hα hhom hd hreg).2
end Karamardian

/-! ### Concrete `Fin 2` witnesses and separation examples -/

section Witnesses

private lemma e0_mem : (![1, 0] : Fin 2 → ℝ) ∈ nonnegOrthant (Fin 2) := fun i ↦ by
  fin_cases i <;> norm_num

private lemma e0_ne_zero : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0; norm_num at h0

/-- Positive/negative copositivity, monotonicity, and P-map witnesses on `Fin 2`. -/
theorem witnesses_copositive_and_monotone_fin_two :
    IsStronglyCopositiveWithMapOn (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (nonnegOrthant (Fin 2)) 1 ∧
      IsStronglyCopositiveMapOn (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (nonnegOrthant (Fin 2)) ∧
      IsStrictlyCopositiveMapOn (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (nonnegOrthant (Fin 2)) ∧
      IsCopositiveMapOn (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (nonnegOrthant (Fin 2)) ∧
      IsStrictlyMonotoneMapOn (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (nonnegOrthant (Fin 2)) ∧
      IsPMapOn (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (nonnegOrthant (Fin 2)) ∧
      ¬ IsCopositiveMapOn (fun x : Fin 2 → ℝ ↦ -x) (nonnegOrthant (Fin 2)) ∧
      IsCopositiveMapOn (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ)) (nonnegOrthant (Fin 2)) ∧
      IsMonotoneMapOn (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ)) (nonnegOrthant (Fin 2)) ∧
      ¬ IsStrictlyCopositiveMapOn (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ)) (nonnegOrthant (Fin 2)) ∧
      ¬ IsStrictlyMonotoneMapOn (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ)) (nonnegOrthant (Fin 2)) ∧
      ¬ IsPMapOn (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ)) (nonnegOrthant (Fin 2)) := by
  have h1 : IsStronglyCopositiveWithMapOn (id : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (nonnegOrthant (Fin 2)) 1 := ⟨one_pos, fun _ _ ↦ by simp⟩
  have hid : IsStrictlyMonotoneMapOn (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (nonnegOrthant (Fin 2)) :=
    fun _ _ _ _ hne ↦ dotProduct_self_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hnotP : ¬ IsPMapOn (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ)) (nonnegOrthant (Fin 2)) :=
    fun hP ↦ by obtain ⟨_, hi⟩ := hP ![1, 0] e0_mem 0 zero_mem_nonnegOrthant e0_ne_zero; simp at hi
  refine ⟨h1, h1.isStronglyCopositiveMapOn, h1.isStrictlyCopositiveMapOn,
    h1.isStrictlyCopositiveMapOn.isCopositiveMapOn, hid, hid.isPMapOn, fun hcop ↦ ?_,
    fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp,
    fun hstr ↦ by have hpos := hstr ![1, 0] e0_mem e0_ne_zero; simp at hpos,
    fun hs ↦ hnotP hs.isPMapOn, hnotP⟩
  have hle := hcop ![1, 0] e0_mem
  simp only [neg_zero, sub_zero, dotProduct, Fin.sum_univ_two, Pi.neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hle; norm_num at hle

/-- Separation witness on `Fin 2`: `fun x i ↦ x i ^ 3` is strictly copositive and positively
homogeneous of degree `3`, yet NOT strongly copositive on `nonnegOrthant (Fin 2)`. -/
theorem witnesses_cubic_strict_not_strong_fin_two :
    IsStrictlyCopositiveMapOn (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ x i ^ 3) (nonnegOrthant (Fin 2)) ∧
      IsPosHomogeneousOfDeg (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ x i ^ 3) (3 : ℝ) ∧
      ¬ IsStronglyCopositiveMapOn (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ x i ^ 3)
        (nonnegOrthant (Fin 2)) := by
  refine ⟨fun x hx hne ↦ ?_, fun t _ x _ ↦ ?_, ?_⟩
  · have hsum : x ⬝ᵥ ((fun (v : Fin 2 → ℝ) (i : Fin 2) ↦ v i ^ 3) x -
        (fun (v : Fin 2 → ℝ) (i : Fin 2) ↦ v i ^ 3) 0) = x 0 ^ 4 + x 1 ^ 4 := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.zero_apply]; ring
    rw [hsum]
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hne (funext fun i ↦ by fin_cases i <;> assumption)
      have h1_pos : 0 < x 1 := lt_of_le_of_ne (hx 1) (Ne.symm h1); rw [h0]; positivity
    · nlinarith [pow_pos (lt_of_le_of_ne (hx 0) (Ne.symm h0)) 4,
        show (0 : ℝ) ≤ x 1 ^ 4 by positivity]
  · ext i; simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [show (t : ℝ) ^ (3 : ℝ) = t ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast t 3]
  · rintro ⟨α, hα, hbound⟩
    let t : ℝ := Real.sqrt (α / 2); have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    have ht_sq : t ^ 2 = α / 2 := Real.sq_sqrt (by linarith)
    have hle := hbound ![t, 0] fun i ↦ by fin_cases i <;> simp [ht_nn]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hle; norm_num at hle
    nlinarith [show t * t = α / 2 by nlinarith [ht_sq],
      show t * t ^ 3 = (α / 2) ^ 2 by rw [show t * t ^ 3 = (t ^ 2) ^ 2 by ring, ht_sq]]

/-- Positive and negative `IsPosHomogeneousOfDeg` and `IsDRegular` witnesses on `Fin 2`. -/
theorem witnesses_homog_and_dRegular_fin_two :
    IsPosHomogeneousOfDeg (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (1 : ℝ) ∧
      ¬ IsPosHomogeneousOfDeg (fun _ : Fin 2 → ℝ ↦ (![1, 1] : Fin 2 → ℝ)) (1 : ℝ) ∧
      IsDRegular (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (![1, 1] : Fin 2 → ℝ) ∧
      ¬ IsDRegular (fun x : Fin 2 → ℝ ↦ -x) (![1, 1] : Fin 2 → ℝ) := by
  refine ⟨fun _ _ _ _ ↦ by simp,
    fun hhom ↦ by have h0 := congrFun (hhom.map_zero one_ne_zero) 0; norm_num at h0, ?_, ?_⟩
  · rw [show (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) = shiftedMap id by ext x i; simp]
    exact isDRegular_of_isStrictlyCopositiveMapOn
      witnesses_copositive_and_monotone_fin_two.2.2.1 (fun i ↦ by fin_cases i <;> norm_num)
  · rw [isDRegular_def, not_not]
    refine ⟨![1, 0], 1, e0_mem, e0_ne_zero, zero_le_one, fun i hi ↦ ?_,
      fun i _ ↦ by fin_cases i <;> norm_num⟩
    fin_cases i
    · norm_num
    · simp at hi

/-- Separation witness on `Fin 2`: `fun x ↦ ![x 0 - 3 * x 1, x 1]` is `![1, 1]`-regular and a
P-map, yet neither copositive nor monotone on `nonnegOrthant (Fin 2)`. -/
theorem witnesses_shear_dRegular_pMap_fin_two :
    IsDRegular (fun x : Fin 2 → ℝ ↦ ![x 0 - 3 * x 1, x 1]) (![1, 1] : Fin 2 → ℝ) ∧
      IsPMapOn (fun x : Fin 2 → ℝ ↦ ![x 0 - 3 * x 1, x 1]) (nonnegOrthant (Fin 2)) ∧
      ¬ IsCopositiveMapOn (fun x : Fin 2 → ℝ ↦ ![x 0 - 3 * x 1, x 1]) (nonnegOrthant (Fin 2)) ∧
      ¬ IsMonotoneMapOn (fun x : Fin 2 → ℝ ↦ ![x 0 - 3 * x 1, x 1]) (nonnegOrthant (Fin 2)) := by
  have hnot_cop : ¬ IsCopositiveMapOn (fun x : Fin 2 → ℝ ↦ ![x 0 - 3 * x 1, x 1])
      (nonnegOrthant (Fin 2)) := fun hcop ↦ by
    have hle := hcop ![1, 1] (fun i ↦ by fin_cases i <;> norm_num)
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hle; norm_num at hle
  refine ⟨?_, fun x _ y _ hne ↦ ?_, hnot_cop,
    fun hm ↦ hnot_cop (hm.isCopositiveMapOn zero_mem_nonnegOrthant)⟩
  · rw [isDRegular_iff]; rintro x t ⟨hx, hne, ht, hpos, -⟩
    by_cases h1 : x 1 = 0
    · have h0_ne : x 0 ≠ 0 := fun h0 ↦ hne (funext fun i ↦ by fin_cases i <;> assumption)
      have h0_pos : 0 < x 0 := lt_of_le_of_ne (hx 0) (Ne.symm h0_ne)
      have heq := hpos 0 h0_pos
      simp only [Matrix.cons_val_zero, h1, mul_zero, sub_zero, mul_one] at heq; linarith
    · have h1_pos : 0 < x 1 := lt_of_le_of_ne (hx 1) (Ne.symm h1)
      have heq := hpos 1 h1_pos; simp at heq; linarith
  · by_cases h1 : x 1 = y 1
    · have h0 : x 0 ≠ y 0 := fun heq ↦ hne (funext fun i ↦ by fin_cases i <;> assumption)
      refine ⟨0, ?_⟩; simp only [Matrix.cons_val_zero, h1]
      rw [show (x 0 - y 0) * (x 0 - 3 * y 1 - (y 0 - 3 * y 1)) = (x 0 - y 0) ^ 2 by ring]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr h0)
    · refine ⟨1, ?_⟩; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact mul_self_pos.mpr (sub_ne_zero.mpr h1)

/-- Active existence-and-uniqueness witness: `fun v i ↦ v i ^ 3 - 1` admits unique NCP solution
`![1, 1]` on `Fin 2 → ℝ`. -/
theorem exists_unique_isNCPSolution_cubic_shift_fin_two :
    ∃! x : Fin 2 → ℝ, IsNCPSolution (fun (v : Fin 2 → ℝ) (i : Fin 2) ↦ v i ^ 3 - 1) x := by
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v i ↦ v i ^ 3 - 1
  have hP : IsPMapOn f (nonnegOrthant (Fin 2)) := fun x hx y hy hne ↦ by
    obtain ⟨i, hi⟩ := exists_coord_ne_zero (sub_ne_zero.mpr hne)
    have hneq : x i ≠ y i := sub_ne_zero.mp hi
    refine ⟨i, ?_⟩
    rw [show (x i - y i) * ((x i ^ 3 - 1) - (y i ^ 3 - 1)) =
      (x i - y i) ^ 2 * (x i ^ 2 + x i * y i + y i ^ 2) by ring]
    refine mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hneq)) ?_
    rcases (hx i).eq_or_lt with h0 | hpos
    · have hypos : 0 < y i := lt_of_le_of_ne (hy i) (by rw [h0]; exact hneq); nlinarith [hy i]
    · nlinarith [mul_nonneg (hx i) (hy i)]
  exact hP.existsUnique_isNCPSolution_of_nonempty ⟨![1, 1], isNCPSolution_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num [f],
      fun i ↦ by fin_cases i <;> norm_num [f]⟩⟩

end Witnesses

end Complementarity
