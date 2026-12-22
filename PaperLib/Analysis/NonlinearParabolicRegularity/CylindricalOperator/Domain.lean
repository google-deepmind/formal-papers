module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Cylindrical Coordinates, Domains, Slices, and Lifted Inward Normals

Under standard Lean axioms, geometric and topological foundations on unbounded Euclidean cylinders
`D(Ω) = ℝ × Ω ⊆ ℝⁿ`: axial coordinate projection (`axialCoord`), cross-sectional projection
(`cylCrossProj`), coordinate insertion (`cylCoordInsert`), continuous linear splitting equivalence
(`cylSplitEquiv`), cylindrical domains, lateral boundaries, slices, slabs, half-cylinders,
closures, frontiers, openness, connectedness, and lifting of inward unit normals
(`cylLiftNormal`, `hasInwardUnitNormalAt_cylLiftNormal`).

## Main declarations

* `TauCeti.PDE.axialCoord`, `TauCeti.PDE.cylCrossProj`, `TauCeti.PDE.cylCoordInsert`,
  `TauCeti.PDE.cylSplitEquiv`, `TauCeti.PDE.inner_cylCoordInsert`,
  `TauCeti.PDE.norm_cylCoordInsert_sq`.
* `TauCeti.PDE.cylDomain`, `TauCeti.PDE.cylLateralBoundary`, `TauCeti.PDE.cylSlice`,
  `TauCeti.PDE.cylLateralSlice`, `TauCeti.PDE.cylSlab`, `TauCeti.PDE.cylLeftHalf`,
  `TauCeti.PDE.cylRightHalf`, `TauCeti.PDE.cylLiftNormal`, `TauCeti.PDE.openCrossInterval`.
* `TauCeti.PDE.closure_cylDomain`, `TauCeti.PDE.closure_cylLeftHalf`,
  `TauCeti.PDE.closure_cylSlab`, `TauCeti.PDE.frontier_cylDomain`,
  `TauCeti.PDE.isOpen_cylDomain`, `TauCeti.PDE.isOpen_cylSlice`,
  `TauCeti.PDE.isConnected_cylSlice`, `TauCeti.PDE.isConnected_cylDomain`,
  `TauCeti.PDE.hasInwardUnitNormalAt_cylLiftNormal`,
  `TauCeti.PDE.isSmoothConnectedDomain_openCrossInterval`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Set Topology

/-! ### Cylindrical coordinates, splitting equivalence, slices, and lifted normals -/
section CylindricalCoordinates
variable {n : ℕ}
private lemma fin_eq_zero_or_succ (hn : 0 < n) (i : Fin n) :
    i = ⟨0, hn⟩ ∨ ∃ j : Fin (n - 1), i = ⟨j.val + 1, by omega⟩ := by
  by_cases hi : i.val = 0
  · exact Or.inl (Fin.ext hi)
  · exact Or.inr ⟨⟨i.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩

/-- The axial (index-`0`) coordinate of `x : EuclideanSpace ℝ (Fin n)`, or `0` when `n = 0`. -/
def axialCoord (x : EuclideanSpace ℝ (Fin n)) : ℝ := if h : 0 < n then x ⟨0, h⟩ else 0

/-- Definitional equation for `axialCoord`. -/
theorem axialCoord_def (x : EuclideanSpace ℝ (Fin n)) :
    axialCoord x = if h : 0 < n then x ⟨0, h⟩ else 0 := by rw [axialCoord]

/-- In positive dimension `n`, `axialCoord x` equals the index-`0` entry `x ⟨0, hn⟩`. -/
@[simp, grind =] theorem axialCoord_of_pos (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    axialCoord x = x ⟨0, hn⟩ := by rw [axialCoord_def]; simp [hn]

/-- In dimension `0`, `axialCoord x` vanishes identically. -/
@[simp, grind =] theorem axialCoord_zero_dim (x : EuclideanSpace ℝ (Fin 0)) :
    axialCoord x = 0 := by rw [axialCoord_def]; simp

/-- The axial coordinate of the zero vector is `0`. -/
@[simp] theorem axialCoord_zero : axialCoord (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  by_cases hn : 0 < n <;> simp [axialCoord_def, hn]

/-- Additivity of `axialCoord`. -/
theorem axialCoord_add (x y : EuclideanSpace ℝ (Fin n)) :
    axialCoord (x + y) = axialCoord x + axialCoord y := by
  by_cases hn : 0 < n <;> simp [axialCoord_def, hn]

/-- Homogeneity of `axialCoord`. -/
theorem axialCoord_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    axialCoord (r • x) = r * axialCoord x := by by_cases hn : 0 < n <;> simp [axialCoord_def, hn]

/-- Cross-sectional projection `ℝⁿ → ℝⁿ⁻¹` dropping index `0` (or `0` when `n = 0`). -/
def cylCrossProj (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n - 1)) :=
  if h : 0 < n then WithLp.toLp 2 (fun j : Fin (n - 1) ↦ x ⟨j.val + 1, by omega⟩) else 0

/-- Definitional equation for `cylCrossProj`. -/
theorem cylCrossProj_def (x : EuclideanSpace ℝ (Fin n)) :
    cylCrossProj x =
      if h : 0 < n then WithLp.toLp 2 (fun j : Fin (n - 1) ↦ x ⟨j.val + 1, by omega⟩) else 0 := by
  rw [cylCrossProj]

/-- In positive dimension `n`, the `j`-th entry of `cylCrossProj x` is `x ⟨j.1 + 1, _⟩`. -/
@[simp, grind =] theorem cylCrossProj_apply (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin (n - 1)) : cylCrossProj x j = x ⟨j.val + 1, by omega⟩ := by
  rw [cylCrossProj_def]; simp [hn]

/-- In dimension `0`, `cylCrossProj x` vanishes identically. -/
@[simp, grind =] theorem cylCrossProj_zero_dim (x : EuclideanSpace ℝ (Fin 0)) :
    cylCrossProj x = 0 := by rw [cylCrossProj_def]; simp

/-- The cross-sectional projection of the zero vector is `0`. -/
@[simp] theorem cylCrossProj_zero : cylCrossProj (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext j; by_cases hn : 0 < n <;> simp [cylCrossProj_def, hn]

/-- Additivity of `cylCrossProj`. -/
theorem cylCrossProj_add (x y : EuclideanSpace ℝ (Fin n)) :
    cylCrossProj (x + y) = cylCrossProj x + cylCrossProj y := by
  ext j; by_cases hn : 0 < n <;> simp [cylCrossProj_def, hn]

/-- Homogeneity of `cylCrossProj`. -/
theorem cylCrossProj_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cylCrossProj (r • x) = r • cylCrossProj x := by
  ext j; by_cases hn : 0 < n <;> simp [cylCrossProj_def, hn]

/-- Cylindrical coordinate insertion placing `s : ℝ` at index `0` and `y : ℝⁿ⁻¹` in the remaining
coordinates (or `0` when `n = 0`). -/
def cylCoordInsert (y : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if h : 0 < n then
    WithLp.toLp 2 fun i : Fin n ↦ if hi : i.val = 0 then s else y ⟨i.val - 1, by omega⟩
  else 0

/-- Definitional equation for `cylCoordInsert`. -/
theorem cylCoordInsert_def (y : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) :
    cylCoordInsert y s = if h : 0 < n then
      WithLp.toLp 2 fun i : Fin n ↦ if hi : i.val =
          0 then s else y ⟨i.val - 1, by omega⟩ else 0 := by
  rw [cylCoordInsert]

/-- In dimension `0`, `cylCoordInsert y s` vanishes identically. -/
@[simp, grind =] theorem cylCoordInsert_zero_dim (y : EuclideanSpace ℝ (Fin (0 - 1))) (s : ℝ) :
    cylCoordInsert (n := 0) y s = 0 := by rw [cylCoordInsert_def]; simp

/-- In positive dimension `n`, the index-`0` entry of `cylCoordInsert y s` is `s`. -/
@[simp, grind =] theorem cylCoordInsert_apply_zero (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) : cylCoordInsert y s ⟨0, hn⟩ = s := by
  rw [cylCoordInsert_def]; simp [hn]

/-- In positive dimension `n`, the `(j + 1)`-th entry of `cylCoordInsert y s` is `y j`. -/
@[simp, grind =] theorem cylCoordInsert_apply_succ (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) (j : Fin (n - 1)) :
    cylCoordInsert y s ⟨j.val + 1, by omega⟩ = y j := by rw [cylCoordInsert_def]; simp [hn]

/-- Recovering the axial coordinate from `cylCoordInsert y s` in positive dimension. -/
@[grind =] theorem axialCoord_cylCoordInsert (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) : axialCoord (cylCoordInsert y s) = s := by
  rw [axialCoord_of_pos hn, cylCoordInsert_apply_zero hn]

/-- Recovering the cross-sectional component from `cylCoordInsert y s` in positive dimension. -/
@[simp, grind =] theorem cylCrossProj_cylCoordInsert (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) : cylCrossProj (cylCoordInsert y s) = y := by
  ext j; rw [cylCrossProj_apply hn, cylCoordInsert_apply_succ hn]

/-- Reconstructing `x` from `cylCrossProj x` and `axialCoord x` in positive dimension. -/
@[grind =] theorem cylCoordInsert_cylCrossProj_axialCoord (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) : cylCoordInsert (cylCrossProj x) (axialCoord x) = x := by
  ext i; rcases fin_eq_zero_or_succ hn i with rfl | ⟨j, rfl⟩
  · rw [cylCoordInsert_apply_zero hn, axialCoord_of_pos hn]
  · rw [cylCoordInsert_apply_succ hn, cylCrossProj_apply hn]

/-- Additivity of cylindrical coordinate insertion. -/
theorem cylCoordInsert_add (y₁ y₂ : EuclideanSpace ℝ (Fin (n - 1))) (s₁ s₂ : ℝ) :
    cylCoordInsert (y₁ + y₂) (s₁ + s₂) = cylCoordInsert y₁ s₁ + cylCoordInsert y₂ s₂ := by
  by_cases hn : 0 < n
  · ext i; rcases fin_eq_zero_or_succ hn i with rfl | ⟨j, rfl⟩ <;> simp [hn]
  · simp [cylCoordInsert_def, hn]

/-- Homogeneity of cylindrical coordinate insertion. -/
theorem cylCoordInsert_smul (r : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) :
    cylCoordInsert (r • y) (r * s) = r • cylCoordInsert y s := by
  by_cases hn : 0 < n
  · ext i; rcases fin_eq_zero_or_succ hn i with rfl | ⟨j, rfl⟩ <;> simp [hn]
  · simp [cylCoordInsert_def, hn]

/-- Inserting zero cross-section and zero axial coordinate yields `0`. -/
@[simp] theorem cylCoordInsert_zero :
    cylCoordInsert (0 : EuclideanSpace ℝ (Fin (n - 1))) (0 : ℝ) = 0 := by
  simpa using cylCoordInsert_smul (n := n) 0 0 0

/-- Inserting a scalar `s` with zero cross-section equals `s • e₀` in positive dimension. -/
theorem cylCoordInsert_zero_left (hn : 0 < n) (s : ℝ) :
    cylCoordInsert (0 : EuclideanSpace ℝ (Fin (n - 1))) s =
      s • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := by
  ext i; rcases fin_eq_zero_or_succ hn i with rfl | ⟨j, rfl⟩
  · simp
  · have hne : (⟨j.val + 1, by omega⟩ : Fin n) ≠ ⟨0, hn⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    rw [cylCoordInsert_apply_succ hn, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single,
      Pi.single_eq_of_ne hne, mul_zero]; rfl

/-- Continuous linear equivalence splitting `ℝⁿ` into `ℝⁿ⁻¹ × ℝ` for `0 < n`. -/
def cylSplitEquiv (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) × ℝ :=
  ({ toFun := fun x ↦ (cylCrossProj x, axialCoord x)
     invFun := fun p ↦ cylCoordInsert p.1 p.2
     left_inv := cylCoordInsert_cylCrossProj_axialCoord hn
     right_inv := fun ⟨y, s⟩ ↦ Prod.ext (cylCrossProj_cylCoordInsert hn y s)
       (axialCoord_cylCoordInsert hn y s)
     map_add' := fun x y ↦ Prod.ext (cylCrossProj_add x y) (axialCoord_add x y)
     map_smul' := fun r x ↦ Prod.ext (cylCrossProj_smul r x) (axialCoord_smul r x) } :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) × ℝ).toContinuousLinearEquiv

/-- Evaluation formula for the forward map of `cylSplitEquiv`. -/
@[simp, grind =] theorem cylSplitEquiv_apply (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    cylSplitEquiv hn x = (cylCrossProj x, axialCoord x) := by rw [cylSplitEquiv]; rfl

/-- Evaluation formula for the inverse map of `cylSplitEquiv`. -/
@[simp, grind =] theorem cylSplitEquiv_symm_apply (hn : 0 < n)
    (p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    (cylSplitEquiv hn).symm p = cylCoordInsert p.1 p.2 := by rw [cylSplitEquiv]; rfl

/-- Orthogonal decomposition of the Euclidean inner product under `cylCoordInsert`. -/
theorem inner_cylCoordInsert (hn : 0 < n) (y₁ y₂ : EuclideanSpace ℝ (Fin (n - 1))) (s₁ s₂ : ℝ) :
    inner ℝ (cylCoordInsert y₁ s₁) (cylCoordInsert y₂ s₂) = inner ℝ y₁ y₂ + s₁ * s₂ := by
  let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (by omega)
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct, dotProduct, ← Equiv.sum_comp e, Fin.sum_univ_succ]
  have h0 : e 0 = ⟨0, hn⟩ := Fin.ext rfl
  have hs : ∀ j : Fin (n - 1), e j.succ = ⟨j.val + 1, by omega⟩ := fun _ ↦ Fin.ext rfl
  simp only [h0, hs, cylCoordInsert_apply_zero hn, cylCoordInsert_apply_succ hn]; ring

/-- Pythagorean norm-squared identity for `cylCoordInsert`. -/
theorem norm_cylCoordInsert_sq (hn : 0 < n) (y : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) :
    ‖cylCoordInsert y s‖ ^ 2 = ‖y‖ ^ 2 + s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_cylCoordInsert hn, sq]

/-- Continuity of the axial coordinate projection `axialCoord`. -/
theorem continuous_axialCoord : Continuous (axialCoord (n := n)) := by
  by_cases hn : 0 < n
  · exact continuous_snd.comp (cylSplitEquiv hn).continuous
  · rw [show axialCoord (n := n) = fun _ ↦ 0 from funext fun _ ↦ by simp [axialCoord_def, hn]]
    exact continuous_const

/-- Continuity of the cross-sectional projection `cylCrossProj`. -/
theorem continuous_cylCrossProj : Continuous (cylCrossProj (n := n)) := by
  by_cases hn : 0 < n
  · exact continuous_fst.comp (cylSplitEquiv hn).continuous
  · rw [show cylCrossProj (n := n) = fun _ ↦ 0 from funext fun _ ↦ by simp [cylCrossProj_def, hn]]
    exact continuous_const

/-- Joint continuity of cylindrical coordinate insertion `cylCoordInsert`. -/
theorem continuous_cylCoordInsert : Continuous (Function.uncurry (cylCoordInsert (n := n))) := by
  by_cases hn : 0 < n
  · exact (cylSplitEquiv hn).symm.continuous
  · rw [show Function.uncurry (cylCoordInsert (n := n)) = fun _ ↦ 0 from
      funext fun ⟨_, _⟩ ↦ by simp [Function.uncurry, cylCoordInsert_def, hn]]
    exact continuous_const
end CylindricalCoordinates

/-! ### Cylindrical domains, slices, topology, connectedness, and lifted normals -/
section CylindricalDomains
variable {n : ℕ}

/-- Unbounded cylinder `D(Ω) = {x ∈ ℝⁿ | 0 < n ∧ cylCrossProj x ∈ Ω}` over `Ω ⊆ ℝⁿ⁻¹`. -/
def cylDomain (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < n ∧ cylCrossProj x ∈ Ω}

/-- Lateral boundary `Γ(Ω) = {x ∈ ℝⁿ | 0 < n ∧ cylCrossProj x ∈ frontier Ω}` over `Ω ⊆ ℝⁿ⁻¹`. -/
def cylLateralBoundary (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < n ∧ cylCrossProj x ∈ frontier Ω}

/-- Axial slice `D_I(Ω) = {x ∈ D(Ω) | axialCoord x ∈ I}` of `cylDomain Ω` over `I ⊆ ℝ`. -/
def cylSlice (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) (I : Set ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | x ∈ cylDomain Ω ∧ axialCoord x ∈ I}

/-- Lateral boundary slice `Γ_I(Ω) = {x ∈ Γ(Ω) | axialCoord x ∈ I}` over `I ⊆ ℝ`. -/
def cylLateralSlice (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) (I : Set ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | x ∈ cylLateralBoundary Ω ∧ axialCoord x ∈ I}

/-- Truncated cylindrical slab `D_a^b(Ω) := cylSlice Ω (Ioo a b)`. -/
def cylSlab (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) (a b : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := cylSlice Ω (Ioo a b)

/-- Left half-cylinder `D_{-∞}^a(Ω) := cylSlice Ω (Iio a)`. -/
def cylLeftHalf (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) (a : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := cylSlice Ω (Iio a)

/-- Right half-cylinder `D_a^∞(Ω) := cylSlice Ω (Ioi a)`. -/
def cylRightHalf (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) (a : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := cylSlice Ω (Ioi a)

/-- Cylindrical lift of a cross-sectional vector `ν' ∈ ℝⁿ⁻¹` with zero axial component. -/
def cylLiftNormal (ν' : EuclideanSpace ℝ (Fin (n - 1))) : EuclideanSpace ℝ (Fin n) :=
  cylCoordInsert ν' 0

/-- One-dimensional open cross-sectional interval `(a, b) ⊆ EuclideanSpace ℝ (Fin 1)`. -/
def openCrossInterval (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) := {y | a < y 0 ∧ y 0 < b}

section CylDomainDefs
variable (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) (I : Set ℝ) (a b : ℝ)
/-- Definitional equation for `cylDomain`. -/
theorem cylDomain_def : cylDomain Ω = {x | 0 < n ∧ cylCrossProj x ∈ Ω} := by rw [cylDomain]

/-- Definitional equation for `cylLateralBoundary`. -/
theorem cylLateralBoundary_def :
    cylLateralBoundary Ω = {x | 0 < n ∧ cylCrossProj x ∈ frontier Ω} := by rw [cylLateralBoundary]

/-- Definitional equation for `cylSlice`. -/
theorem cylSlice_def : cylSlice Ω I = {x | x ∈ cylDomain Ω ∧ axialCoord x ∈ I} := by rw [cylSlice]

/-- Definitional equation for `cylLateralSlice`. -/
theorem cylLateralSlice_def :
    cylLateralSlice Ω I = {x | x ∈ cylLateralBoundary Ω ∧ axialCoord x ∈ I} := by
  rw [cylLateralSlice]

/-- Definitional equation for `cylSlab`. -/
theorem cylSlab_def : cylSlab Ω a b = cylSlice Ω (Ioo a b) := by rw [cylSlab]

/-- Definitional equation for `cylLeftHalf`. -/
theorem cylLeftHalf_def : cylLeftHalf Ω a = cylSlice Ω (Iio a) := by rw [cylLeftHalf]

/-- Definitional equation for `cylRightHalf`. -/
theorem cylRightHalf_def : cylRightHalf Ω a = cylSlice Ω (Ioi a) := by rw [cylRightHalf]

/-- Definitional equation for `cylLiftNormal`. -/
theorem cylLiftNormal_def (ν' : EuclideanSpace ℝ (Fin (n - 1))) :
    cylLiftNormal ν' = cylCoordInsert ν' 0 := by rw [cylLiftNormal]

/-- Definitional equation for `openCrossInterval`. -/
theorem openCrossInterval_def : openCrossInterval a b = {y | a < y 0 ∧ y 0 < b} := by
  rw [openCrossInterval]
end CylDomainDefs

section SliceMemLemmas
variable {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {I : Set ℝ} {a b : ℝ}
  {x : EuclideanSpace ℝ (Fin n)}
/-- Membership characterization for the unbounded cylinder `cylDomain Ω`. -/
@[simp, grind =] theorem mem_cylDomain_iff :
    x ∈ cylDomain Ω ↔ 0 < n ∧ cylCrossProj x ∈ Ω := by rw [cylDomain_def]; rfl

/-- Membership characterization for the lateral boundary `cylLateralBoundary Ω`. -/
@[simp, grind =] theorem mem_cylLateralBoundary_iff :
    x ∈ cylLateralBoundary Ω ↔ 0 < n ∧ cylCrossProj x ∈ frontier Ω := by
  rw [cylLateralBoundary_def]; rfl

/-- Membership characterization for the axial slice `cylSlice Ω I`. -/
@[simp, grind =] theorem mem_cylSlice_iff :
    x ∈ cylSlice Ω I ↔ x ∈ cylDomain Ω ∧ axialCoord x ∈ I := by rw [cylSlice_def]; rfl

/-- Membership characterization for the lateral boundary slice `cylLateralSlice Ω I`. -/
@[simp, grind =] theorem mem_cylLateralSlice_iff :
    x ∈ cylLateralSlice Ω I ↔ x ∈ cylLateralBoundary Ω ∧ axialCoord x ∈ I := by
  rw [cylLateralSlice_def]; rfl

/-- Membership characterization for the cylindrical slab `cylSlab Ω a b`. -/
@[simp, grind =] theorem mem_cylSlab_iff :
    x ∈ cylSlab Ω a b ↔ x ∈ cylDomain Ω ∧ a < axialCoord x ∧ axialCoord x < b := by
  rw [cylSlab_def, mem_cylSlice_iff, mem_Ioo]

/-- Membership characterization for the left half-cylinder `cylLeftHalf Ω a`. -/
@[simp, grind =] theorem mem_cylLeftHalf_iff :
    x ∈ cylLeftHalf Ω a ↔ x ∈ cylDomain Ω ∧ axialCoord x < a := by
  rw [cylLeftHalf_def, mem_cylSlice_iff, mem_Iio]

/-- Membership characterization for the right half-cylinder `cylRightHalf Ω a`. -/
@[simp, grind =] theorem mem_cylRightHalf_iff :
    x ∈ cylRightHalf Ω a ↔ x ∈ cylDomain Ω ∧ a < axialCoord x := by
  rw [cylRightHalf_def, mem_cylSlice_iff, mem_Ioi]

/-- Membership characterization for the 1D cross-sectional interval `openCrossInterval a b`. -/
@[simp, grind =] theorem mem_openCrossInterval_iff {y : EuclideanSpace ℝ (Fin 1)} :
    y ∈ openCrossInterval a b ↔ a < y 0 ∧ y 0 < b := by rw [openCrossInterval_def]; rfl
end SliceMemLemmas

/-- In dimension `0`, `cylLiftNormal ν'` vanishes identically. -/
@[simp, grind =] theorem cylLiftNormal_zero_dim (ν' : EuclideanSpace ℝ (Fin (0 - 1))) :
    cylLiftNormal (n := 0) ν' = 0 := by rw [cylLiftNormal_def, cylCoordInsert_zero_dim]

/-- The axial coordinate of a lifted cross-sectional normal `cylLiftNormal ν'` is `0`. -/
@[simp, grind =] theorem axialCoord_cylLiftNormal (ν' : EuclideanSpace ℝ (Fin (n - 1))) :
    axialCoord (cylLiftNormal ν') = 0 := by
  by_cases hn : 0 < n
  · rw [cylLiftNormal_def, axialCoord_cylCoordInsert hn]
  · simp [axialCoord_def, hn]

/-- In positive dimension `n`, `cylCrossProj` recovers `ν'` from `cylLiftNormal ν'`. -/
@[simp, grind =] theorem cylCrossProj_cylLiftNormal (hn : 0 < n)
    (ν' : EuclideanSpace ℝ (Fin (n - 1))) : cylCrossProj (cylLiftNormal ν') = ν' := by
  rw [cylLiftNormal_def, cylCrossProj_cylCoordInsert hn]

/-- The Euclidean norm of `cylLiftNormal ν'` equals `‖ν'‖` in positive dimension. -/
theorem norm_cylLiftNormal (hn : 0 < n) (ν' : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖cylLiftNormal ν'‖ = ‖ν'‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [cylLiftNormal_def, norm_cylCoordInsert_sq hn]; ring)

private lemma cylSlice_eq_split_preimage (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) (I : Set ℝ) :
    cylSlice Ω I = (cylSplitEquiv hn).toHomeomorph ⁻¹' (Ω ×ˢ I) := by ext x; simp [hn]

private lemma cylDomain_eq_split_preimage (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) :
    cylDomain Ω = (cylSplitEquiv hn).toHomeomorph ⁻¹' (Ω ×ˢ univ) := by ext x; simp [hn]

/-- In positive dimension `n`, `closure (cylDomain Ω) = cylCrossProj ⁻¹' closure Ω`. -/
theorem closure_cylDomain (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) :
    closure (cylDomain Ω) = cylCrossProj ⁻¹' closure Ω := by
  rw [cylDomain_eq_split_preimage hn, ← Homeomorph.preimage_closure, closure_prod_eq, closure_univ]
  ext x; simp [hn]

/-- In positive dimension `n`, `closure (cylLeftHalf Ω a)` equals
`{x ∈ closure (cylDomain Ω) | axialCoord x ≤ a}`. -/
theorem closure_cylLeftHalf (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) (a : ℝ) :
    closure (cylLeftHalf Ω a) =
      {x : EuclideanSpace ℝ (Fin n) | x ∈ closure (cylDomain Ω) ∧ axialCoord x ≤ a} := by
  rw [cylLeftHalf_def, cylSlice_eq_split_preimage hn, ← Homeomorph.preimage_closure,
    closure_prod_eq, closure_Iio, closure_cylDomain hn]; ext x; simp [hn]

/-- In positive dimension `n` with `R < a`, `closure (cylSlab Ω R a)` equals
`{x ∈ closure (cylDomain Ω) | R ≤ axialCoord x ∧ axialCoord x ≤ a}`. -/
theorem closure_cylSlab (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin (n - 1))))
    {R a : ℝ} (hRa : R < a) :
    closure (cylSlab Ω R a) =
      {x : EuclideanSpace ℝ (Fin n) |
        x ∈ closure (cylDomain Ω) ∧ R ≤ axialCoord x ∧ axialCoord x ≤ a} := by
  rw [cylSlab_def, cylSlice_eq_split_preimage hn, ← Homeomorph.preimage_closure,
    closure_prod_eq, closure_Ioo hRa.ne, closure_cylDomain hn]; ext x; simp [hn]

/-- The topological frontier of `cylDomain Ω` coincides with `cylLateralBoundary Ω`. -/
theorem frontier_cylDomain (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) :
    frontier (cylDomain Ω) = cylLateralBoundary Ω := by
  by_cases hn : 0 < n
  · rw [cylDomain_eq_split_preimage hn, ← Homeomorph.preimage_frontier, frontier_prod_univ_eq]
    ext x; simp [hn]
  · rw [show cylDomain Ω = ∅ by ext x; simp [hn],
      show cylLateralBoundary Ω = ∅ by ext x; simp [hn], frontier_empty]

/-- If `Ω` is open, then `cylDomain Ω` is open. -/
theorem isOpen_cylDomain {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsOpen Ω) :
    IsOpen (cylDomain Ω) := by
  by_cases hn : 0 < n
  · rw [cylDomain_eq_split_preimage hn]
    exact (hΩ.prod isOpen_univ).preimage (cylSplitEquiv hn).continuous
  · rw [show cylDomain Ω = ∅ by ext x; simp [hn]]; exact isOpen_empty

/-- If `Ω` and `I` are open, then `cylSlice Ω I` is open. -/
theorem isOpen_cylSlice {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) : IsOpen (cylSlice Ω I) :=
  (isOpen_cylDomain hΩ).inter (hI.preimage continuous_axialCoord)

/-- If `0 < n` and `Ω` and `I` are connected, then `cylSlice Ω I` is connected. -/
theorem isConnected_cylSlice (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {I : Set ℝ}
    (hΩ : IsConnected Ω) (hI : IsConnected I) : IsConnected (cylSlice Ω I) := by
  have himg : cylSlice Ω I = (cylSplitEquiv hn).symm '' (Ω ×ˢ I) := by
    ext x; constructor
    · rintro ⟨⟨_, hxΩ⟩, hxI⟩
      exact ⟨(cylCrossProj x, axialCoord x), ⟨hxΩ, hxI⟩,
        by rw [cylSplitEquiv_symm_apply, cylCoordInsert_cylCrossProj_axialCoord hn]⟩
    · rintro ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩; simp [hn, hy, hs]
  rw [himg]; exact (hΩ.prod hI).image _ (cylSplitEquiv hn).symm.continuous.continuousOn

/-- If `0 < n` and `Ω` is connected, then `cylDomain Ω` is connected. -/
theorem isConnected_cylDomain (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsConnected Ω) : IsConnected (cylDomain Ω) := by
  rw [show cylDomain Ω = cylSlice Ω univ by ext x; simp]
  exact isConnected_cylSlice hn hΩ isConnected_univ

/-- Lifting an inward unit normal `ν'` to `Ω` at `y₀ ∈ frontier Ω` gives an inward unit normal
`cylLiftNormal ν'` to `cylDomain Ω` at `cylCoordInsert y₀ s` for every `s : ℝ`. -/
theorem hasInwardUnitNormalAt_cylLiftNormal (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {ν' y₀ : EuclideanSpace ℝ (Fin (n - 1))}
    (hν' : HasInwardUnitNormalAt Ω ν' y₀) (s : ℝ) :
    HasInwardUnitNormalAt (cylDomain Ω) (cylLiftNormal ν') (cylCoordInsert y₀ s) := by
  obtain ⟨hy₀, hnorm, ⟨ε, hε, hray⟩, htan⟩ := hasInwardUnitNormalAt_iff.mp hν'
  refine hasInwardUnitNormalAt_iff.mpr ⟨?_, by rw [norm_cylLiftNormal hn, hnorm], ?_, ?_⟩
  · rw [frontier_cylDomain, mem_cylLateralBoundary_iff, cylCrossProj_cylCoordInsert hn]
    exact ⟨hn, hy₀⟩
  · refine ⟨ε, hε, fun r hr ↦ ⟨hn, ?_⟩⟩
    rw [cylCrossProj_add, cylCrossProj_smul, cylCrossProj_cylCoordInsert hn,
      cylCrossProj_cylLiftNormal hn]; exact hray r hr
  · intro τ hτ
    have horth : inner ℝ (cylCrossProj τ) ν' = 0 := by
      have hsplit := inner_cylCoordInsert hn (cylCrossProj τ) ν' (axialCoord τ) 0
      rw [cylCoordInsert_cylCrossProj_axialCoord hn, ← cylLiftNormal_def, hτ, mul_zero,
        add_zero] at hsplit; exact hsplit.symm
    obtain ⟨γ₁, hγ₁0, hγ₁d, hγ₁fr⟩ := htan (cylCrossProj τ) horth
    let S := (cylSplitEquiv hn).symm
    refine ⟨fun r ↦ S (γ₁ r, s + r * axialCoord τ), by simp [S, hγ₁0], ?_, ?_⟩
    · have hlin : HasDerivAt (fun r : ℝ ↦ (γ₁ r, s + r * axialCoord τ))
          (cylCrossProj τ, axialCoord τ) 0 := hγ₁d.prodMk
        (show HasDerivAt (fun r : ℝ ↦ s + r * axialCoord τ) (axialCoord τ) 0 by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (axialCoord τ)).const_add s)
      have hval : S (cylCrossProj τ, axialCoord τ) = τ := by
        rw [cylSplitEquiv_symm_apply, cylCoordInsert_cylCrossProj_axialCoord hn]
      simpa [Function.comp_def, hval] using S.hasFDerivAt.comp_hasDerivAt 0 hlin
    · rw [frontier_cylDomain]; filter_upwards [hγ₁fr] with r hr; simp [S, hn, hr]

/-- Every nonempty bounded open interval `openCrossInterval a b` (`a < b`) in `ℝ¹` is a smooth
connected domain. -/
theorem isSmoothConnectedDomain_openCrossInterval {a b : ℝ} (hab : a < b) :
    IsSmoothConnectedDomain (openCrossInterval a b) := by
  rw [openCrossInterval_def]; exact isSmoothConnectedDomain_Ioo_oneDim hab
end CylindricalDomains

end TauCeti.PDE

end
