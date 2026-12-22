module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
public import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive
public import TauCeti.Geometry.Toric.Delzant.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Reflexive Lattice Polytopes, Polar Duality, and Structural Characterizations

This module develops the foundational theory of lattice polytopes, one-sided lower polar duality,
reflexive lattice polytopes, and classical structural characterizations in an arbitrary finite-rank
integral lattice `i : N →+ V` (`TauCeti.Toric.IsIntegralLattice i`):

1. **Dual Integral Lattice, Bidual Identification, Rank, and Affine Dimension**: `dualCharacter`
   lifts integral characters `m : N →+ ℤ` to `StrongDual ℝ V` as an integral lattice
   `isIntegralLattice_dualCharacter`, while `TauCeti.inclusionInDoubleDualEquiv` and
   `evalEquivInt` identify the bidual lattice `(N →+ ℤ) →+ ℤ` in
   `StrongDual ℝ (StrongDual ℝ V)` with `(N, V, i)`.
2. **One-Sided Lower Polar Duality**: `dualPolar` (`{y ∈ V | ∀ x ∈ Δ, -1 ≤ x y}`) and
   `primalPolar` (`{x ∈ StrongDual ℝ V | ∀ y ∈ P, -1 ≤ x y}`) satisfy closedness, convexity,
   origin-interiority for bounded sets, and Hahn–Banach bipolarity (`primalPolar_dualPolar` and
   `dualPolar_primalPolar`).
3. **Reflexive Lattice Polytopes and Involutivity**: `latticePolytope`, `IsLatticePolytope`,
   `IsReflexivePolytope`, and `IsPrimalReflexivePolytope`, proving involutivity of reflexivity
   under lower polarity (`IsReflexivePolytope.polar` and `IsPrimalReflexivePolytope.polar`).
4. **Hyperplane, Interior-Point, and Primitivity Characterizations**:
   `isReflexivePolytope_iff_exists_facetPolyhedron`,
   `IsReflexivePolytope.dualCharacter_mem_interior_iff`,
   `IsReflexivePolytope.lattice_mem_interior_dualPolar_iff`, and
   `IsReflexivePolytope.isPrimitive_of_mem_extremePoints_dualPolar`.

## Main declarations

- `TauCeti.Toric.latticeRank`, `TauCeti.Toric.affineDim`, `TauCeti.Toric.dualCharacter`,
  `TauCeti.Toric.isIntegralLattice_dualCharacter`, `TauCeti.Toric.evalEquivInt`,
  `TauCeti.Toric.inclusionInDoubleDualEquiv_comp_lattice`.
- `TauCeti.Toric.dualPolar`, `TauCeti.Toric.primalPolar`, `TauCeti.Toric.primalPolar_dualPolar`,
  `TauCeti.Toric.dualPolar_primalPolar`.
- `TauCeti.Toric.latticePolytope`, `TauCeti.Toric.IsLatticePolytope`,
  `TauCeti.Toric.IsReflexivePolytope`, `TauCeti.Toric.IsPrimalReflexivePolytope`,
  `TauCeti.Toric.IsReflexivePolytope.polar`, `TauCeti.Toric.IsPrimalReflexivePolytope.polar`.
- `TauCeti.Toric.isReflexivePolytope_inclusionInDoubleDualEquiv_iff`,
  `TauCeti.Toric.isReflexivePolytope_iff_exists_facetPolyhedron`,
  `TauCeti.Toric.IsReflexivePolytope.dualCharacter_mem_interior_iff`,
  `TauCeti.Toric.IsReflexivePolytope.lattice_mem_interior_dualPolar_iff`,
  `TauCeti.Toric.IsReflexivePolytope.isPrimitive_of_mem_extremePoints_dualPolar`.

## References

* Per Berglund, Yang-Hui He, Elli Heyes, Edward Hirst, Vishnu Jejjala, et al., *New Calabi-Yau
  Manifolds from Genetic Algorithms*, arXiv:2306.06159 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace TauCeti.Toric

/-! ### 1. Dual integral lattice, bidual identification, rank, and affine dimension -/

section LatticeRank

variable {N V : Type*} [AddCommGroup N] [AddZeroClass V]

/-- The integral rank `Module.finrank ℤ N` of the source lattice `N`. -/
noncomputable def latticeRank (i : N →+ V) : ℕ :=
  let _ := i
  Module.finrank ℤ N

/-- Definitional unfolding of `latticeRank`. -/
theorem latticeRank_def (i : N →+ V) : latticeRank i = Module.finrank ℤ N := rfl

end LatticeRank

section DualLattice

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}

/-- The affine dimension `Module.finrank ℝ (vectorSpan ℝ P)` of a subset `P ⊆ V`. -/
noncomputable def affineDim (P : Set V) : ℕ := Module.finrank ℝ (vectorSpan ℝ P)

/-- Definitional unfolding of `affineDim`. -/
theorem affineDim_def (P : Set V) : affineDim P = Module.finrank ℝ (vectorSpan ℝ P) := rfl

@[simp]
theorem affineDim_empty : affineDim (∅ : Set V) = 0 := by
  rw [affineDim_def, vectorSpan_empty, finrank_bot]

@[simp]
theorem affineDim_singleton (x : V) : affineDim ({x} : Set V) = 0 := by
  rw [affineDim_def, vectorSpan_singleton, finrank_bot]

/-- Affine dimension is monotone under set inclusion in finite dimension. -/
theorem affineDim_mono [FiniteDimensional ℝ V] {P Q : Set V} (h : P ⊆ Q) :
    affineDim P ≤ affineDim Q :=
  Submodule.finrank_mono (vectorSpan_mono ℝ h)

/-- Sets with the same affine span have equal affine dimension. -/
theorem affineDim_eq_of_affineSpan_eq {P Q : Set V} (h : affineSpan ℝ P = affineSpan ℝ Q) :
    affineDim P = affineDim Q := by
  rw [affineDim_def, ← direction_affineSpan, h, direction_affineSpan, affineDim_def]

/-- A subset whose affine span is all of `V` has affine dimension equal to `latticeRank i`. -/
theorem affineDim_eq_latticeRank_of_affineSpan_eq_top (hi : IsIntegralLattice i) {P : Set V}
    (h : affineSpan ℝ P = ⊤) : affineDim P = latticeRank i := by
  rw [affineDim_def, ← direction_affineSpan, h, AffineSubspace.direction_top, finrank_top,
    latticeRank_def, hi.finrank_eq]

/-- The continuous real-linear extension `(N →+ ℤ) →+ StrongDual ℝ V` of integral characters. -/
noncomputable def dualCharacter (hi : IsIntegralLattice i) : (N →+ ℤ) →+ StrongDual ℝ V where
  toFun m := let _ := hi.finiteDimensional; (hi.realCharacter m).toContinuousLinearMap
  map_zero' := by ext v; simp
  map_add' m₁ m₂ := by ext v; simp

/-- Definitional unfolding of `dualCharacter`. -/
theorem dualCharacter_def (hi : IsIntegralLattice i) (m : N →+ ℤ) :
    dualCharacter hi m =
      (let _ := hi.finiteDimensional; (hi.realCharacter m).toContinuousLinearMap) := rfl

@[simp, grind =]
theorem dualCharacter_apply (hi : IsIntegralLattice i) (m : N →+ ℤ) (v : V) :
    dualCharacter hi m v = hi.realCharacter m v := rfl

/-- Evaluating `dualCharacter hi m` on an embedded lattice point `i n` recovers `m n`. -/
theorem dualCharacter_apply_lattice (hi : IsIntegralLattice i) (m : N →+ ℤ) (n : N) :
    dualCharacter hi m (i n) = (m n : ℝ) :=
  hi.realCharacter_apply m n

/-- The canonical embedding `dualCharacter hi` of integral characters is injective. -/
theorem dualCharacter_injective (hi : IsIntegralLattice i) :
    Function.Injective (dualCharacter hi) := by
  intro m₁ m₂ h
  exact hi.realCharacter_injective (LinearMap.ext fun v ↦ DFunLike.congr_fun h v)

@[simp]
theorem dualCharacter_eq_zero_iff (hi : IsIntegralLattice i) {m : N →+ ℤ} :
    dualCharacter hi m = 0 ↔ m = 0 := by
  rw [← map_zero (dualCharacter hi), (dualCharacter_injective hi).eq_iff]

/-- The character lattice `N →+ ℤ` embeds via `dualCharacter hi` as an integral lattice in
`StrongDual ℝ V`. -/
theorem isIntegralLattice_dualCharacter (hi : IsIntegralLattice i) :
    IsIntegralLattice (dualCharacter hi) := by
  classical
  let _ := hi.free
  let _ := hi.finite
  let _ := hi.finiteDimensional
  let b := Module.Free.chooseBasis ℤ N
  let bM : Module.Basis (Module.Free.ChooseBasisIndex ℤ N) ℤ (N →+ ℤ) :=
    b.dualBasis.map (addMonoidHomLequivInt ℤ).symm
  let c := hi.isBaseChange.basis b
  let toCLM : Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V :=
    { toFun := LinearMap.toContinuousLinearMap, invFun := ContinuousLinearMap.toLinearMap,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let cDual : Module.Basis (Module.Free.ChooseBasisIndex ℤ N) ℝ (StrongDual ℝ V) :=
    c.dualBasis.map toCLM
  refine isIntegralLattice_of_basis bM cDual fun j ↦ ?_
  ext v
  refine LinearMap.congr_fun (c.ext fun k ↦ ?_) v
  have hck : c k = i (b k) := by simpa [c] using hi.isBaseChange.basis_apply b k
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, hck, dualCharacter_apply_lattice,
    ← hck]
  have hR : (cDual j) (c k) = (c.coord j) (c k) := by
    dsimp only [cDual]; rw [Module.Basis.map_apply, Module.Basis.coe_dualBasis]; rfl
  rw [hR]
  simp [bM, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

private theorem finrank_strongDual_eq (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Module.finrank ℝ (StrongDual ℝ W) = Module.finrank ℝ W := by
  let e : Module.Dual ℝ W ≃ₗ[ℝ] StrongDual ℝ W :=
    { toFun := LinearMap.toContinuousLinearMap, invFun := ContinuousLinearMap.toLinearMap,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← e.finrank_eq, Subspace.dual_finrank_eq]

/-- The dual character lattice has the same integral rank as `N`. -/
theorem latticeRank_dualCharacter (hi : IsIntegralLattice i) :
    latticeRank (dualCharacter hi) = latticeRank i := by
  rw [latticeRank_def, (isIntegralLattice_dualCharacter hi).finrank_eq, latticeRank_def,
    @finrank_strongDual_eq V _ _ hi.finiteDimensional, hi.finrank_eq]

/-- Canonical bidual isomorphism `N ≃+ ((N →+ ℤ) →+ ℤ)` for a finite-free lattice `N`. -/
noncomputable def evalEquivInt (hi : IsIntegralLattice i) : N ≃+ ((N →+ ℤ) →+ ℤ) := by
  classical
  let _ := hi.free
  let _ := hi.finite
  let b := Module.Free.chooseBasis ℤ N
  refine
    { toFun := fun n ↦
        { toFun := fun m ↦ m n
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      invFun := fun μ ↦ ∑ j, μ (b.coord j).toAddMonoidHom • b j
      left_inv := fun n ↦ ?_
      right_inv := fun μ ↦ ?_
      map_add' := fun n₁ n₂ ↦ by ext m; simp }
  · refine b.ext_elem fun k ↦ ?_
    rw [map_sum]
    simp [Module.Basis.coord_apply, Module.Basis.repr_self]
  · ext m
    have hsum_apply (s : Finset (Module.Free.ChooseBasisIndex ℤ N))
        (g : Module.Free.ChooseBasisIndex ℤ N → N →+ ℤ) (n : N) :
        (∑ j ∈ s, g j) n = ∑ j ∈ s, g j n := by
      induction s using Finset.cons_induction_on with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, AddMonoidHom.add_apply, ih]
    have hm : m = ∑ j, (m (b j) : ℤ) • (b.coord j).toAddMonoidHom := by
      ext n
      conv_lhs => rw [← b.sum_repr n]
      rw [map_sum, hsum_apply Finset.univ (fun j ↦ (m (b j) : ℤ) • (b.coord j).toAddMonoidHom) n]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm]
      rfl
    change m (∑ j, μ (b.coord j).toAddMonoidHom • b j) = μ m
    nth_rw 2 [hm]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id, mul_comm]

@[simp]
theorem evalEquivInt_apply (hi : IsIntegralLattice i) (n : N) (m : N →+ ℤ) :
    evalEquivInt hi n m = m n := rfl

/-- Compatibility of bidual evaluation `TauCeti.inclusionInDoubleDualEquiv ℝ V` with
`dualCharacter` and `evalEquivInt`. -/
theorem inclusionInDoubleDualEquiv_comp_lattice (hi : IsIntegralLattice i) (n : N) :
    (let _ := hi.finiteDimensional; TauCeti.inclusionInDoubleDualEquiv ℝ V (i n)) =
      dualCharacter (isIntegralLattice_dualCharacter hi) (evalEquivInt hi n) := by
  let _ := hi.finiteDimensional
  have hlin : (TauCeti.inclusionInDoubleDualEquiv ℝ V (i n)).toLinearMap =
      (isIntegralLattice_dualCharacter hi).realCharacter (evalEquivInt hi n) := by
    refine (isIntegralLattice_dualCharacter hi).eq_realCharacter fun m ↦ ?_
    simp [dualCharacter_apply]
  ext x
  exact LinearMap.congr_fun hlin x

end DualLattice

/-! ### 2. One-sided lower polar duality (`dualPolar` and `primalPolar`) -/

section PolarDuality

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem clm_smul_apply {W : Type*} [AddCommMonoid W] [TopologicalSpace W]
    [Module ℝ W] (a : ℝ) (f : StrongDual ℝ W) (v : W) : (a • f) v = a * f v := rfl

/-- Batyrev's one-sided lower polar `Δ° = {y ∈ V | ∀ x ∈ Δ, -1 ≤ x y}` of `Δ ⊆ StrongDual ℝ V`. -/
def dualPolar (Δ : Set (StrongDual ℝ V)) : Set V :=
  {y : V | ∀ x ∈ Δ, -1 ≤ x y}

/-- Definitional unfolding of `dualPolar`. -/
theorem dualPolar_def (Δ : Set (StrongDual ℝ V)) :
    dualPolar Δ = {y : V | ∀ x ∈ Δ, -1 ≤ x y} := rfl

@[simp, grind =]
theorem mem_dualPolar {Δ : Set (StrongDual ℝ V)} {y : V} :
    y ∈ dualPolar Δ ↔ ∀ x ∈ Δ, -1 ≤ x y := Iff.rfl

/-- Batyrev's one-sided lower polar `P° = {x ∈ StrongDual ℝ V | ∀ y ∈ P, -1 ≤ x y}` of `P ⊆ V`. -/
def primalPolar (P : Set V) : Set (StrongDual ℝ V) :=
  {x : StrongDual ℝ V | ∀ y ∈ P, -1 ≤ x y}

/-- Definitional unfolding of `primalPolar`. -/
theorem primalPolar_def (P : Set V) :
    primalPolar P = {x : StrongDual ℝ V | ∀ y ∈ P, -1 ≤ x y} := rfl

@[simp, grind =]
theorem mem_primalPolar {P : Set V} {x : StrongDual ℝ V} :
    x ∈ primalPolar P ↔ ∀ y ∈ P, -1 ≤ x y := Iff.rfl

/-- The origin `0 : V` lies in `dualPolar Δ` for every `Δ`. -/
theorem zero_mem_dualPolar (Δ : Set (StrongDual ℝ V)) : (0 : V) ∈ dualPolar Δ := by
  intro x _; simp

/-- The origin `0 : StrongDual ℝ V` lies in `primalPolar P` for every `P`. -/
theorem zero_mem_primalPolar (P : Set V) : (0 : StrongDual ℝ V) ∈ primalPolar P := by
  intro y _; simp

/-- `dualPolar Δ` is convex for every `Δ`. -/
theorem convex_dualPolar (Δ : Set (StrongDual ℝ V)) : Convex ℝ (dualPolar Δ) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab x hx
  calc (-1 : ℝ) = a * (-1) + b * (-1) := by linarith
    _ ≤ a * x y₁ + b * x y₂ := add_le_add (mul_le_mul_of_nonneg_left (hy₁ x hx) ha)
        (mul_le_mul_of_nonneg_left (hy₂ x hx) hb)
    _ = x (a • y₁ + b • y₂) := by simp

/-- `primalPolar P` is convex for every `P`. -/
theorem convex_primalPolar (P : Set V) : Convex ℝ (primalPolar P) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab y hy
  calc (-1 : ℝ) = a * (-1) + b * (-1) := by linarith
    _ ≤ a * x₁ y + b * x₂ y := add_le_add (mul_le_mul_of_nonneg_left (hx₁ y hy) ha)
        (mul_le_mul_of_nonneg_left (hx₂ y hy) hb)
    _ = (a • x₁ + b • x₂) y := rfl

/-- `dualPolar Δ` is closed in `V`. -/
theorem isClosed_dualPolar (Δ : Set (StrongDual ℝ V)) : IsClosed (dualPolar Δ) := by
  have heq : dualPolar Δ = ⋂ x ∈ Δ, {y : V | -1 ≤ x y} := by ext y; simp
  rw [heq]
  exact isClosed_biInter fun x _ ↦ isClosed_le continuous_const x.continuous

/-- `primalPolar P` is closed in `StrongDual ℝ V`. -/
theorem isClosed_primalPolar (P : Set V) : IsClosed (primalPolar P) := by
  have heq : primalPolar P = ⋂ y ∈ P, {x : StrongDual ℝ V | -1 ≤ x y} := by ext x; simp
  rw [heq]
  exact isClosed_biInter fun y _ ↦
    isClosed_le continuous_const (ContinuousLinearMap.apply ℝ ℝ y).continuous

/-- `dualPolar` reverses inclusion. -/
theorem dualPolar_antitone : Antitone (dualPolar (V := V)) :=
  fun _ _ h _ hy x hx ↦ hy x (h hx)

/-- `primalPolar` reverses inclusion. -/
theorem primalPolar_antitone : Antitone (primalPolar (V := V)) :=
  fun _ _ h _ hx y hy ↦ hx y (h hy)

@[simp]
theorem dualPolar_empty : dualPolar (∅ : Set (StrongDual ℝ V)) = univ := by ext; simp

@[simp]
theorem primalPolar_empty : primalPolar (∅ : Set V) = univ := by ext; simp

@[simp]
theorem dualPolar_singleton_zero : dualPolar ({0} : Set (StrongDual ℝ V)) = univ := by
  ext; simp

@[simp]
theorem primalPolar_singleton_zero : primalPolar ({0} : Set V) = univ := by ext; simp

@[simp]
theorem dualPolar_convexHull (Δ : Set (StrongDual ℝ V)) :
    dualPolar (convexHull ℝ Δ) = dualPolar Δ := by
  refine Subset.antisymm (dualPolar_antitone (subset_convexHull ℝ Δ)) fun y hy x hx ↦ ?_
  have hconv : Convex ℝ {z : StrongDual ℝ V | -1 ≤ z y} := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    change -1 ≤ a * x₁ y + b * x₂ y
    have h₁ : -1 ≤ x₁ y := hx₁
    have h₂ : -1 ≤ x₂ y := hx₂
    linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
  exact convexHull_min (fun z hz ↦ hy z hz) hconv hx

@[simp]
theorem primalPolar_convexHull (P : Set V) :
    primalPolar (convexHull ℝ P) = primalPolar P := by
  refine Subset.antisymm (primalPolar_antitone (subset_convexHull ℝ P)) fun x hx y hy ↦ ?_
  have hconv : Convex ℝ {z : V | -1 ≤ x z} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at *
    linarith [mul_le_mul_of_nonneg_left hy₁ ha, mul_le_mul_of_nonneg_left hy₂ hb]
  exact convexHull_min (fun z hz ↦ hx z hz) hconv hy

/-- If `Δ` is bounded, then `0` lies in the interior of `dualPolar Δ`. -/
theorem zero_mem_interior_dualPolar_of_isBounded {Δ : Set (StrongDual ℝ V)}
    (hΔ : Bornology.IsBounded Δ) : (0 : V) ∈ interior (dualPolar Δ) := by
  obtain ⟨R, hR, hsub⟩ := hΔ.exists_pos_norm_le
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨R⁻¹, inv_pos.mpr hR, ?_⟩)
  intro y hy x hx
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hnorm : |x y| ≤ ‖x‖ * ‖y‖ := by simpa [Real.norm_eq_abs] using x.le_opNorm y
  have hmul : ‖x‖ * ‖y‖ ≤ R * R⁻¹ :=
    mul_le_mul (hsub x hx) hy.le (norm_nonneg y) hR.le
  rw [mul_inv_cancel₀ hR.ne'] at hmul
  linarith [(abs_le.mp (hnorm.trans hmul)).1]

/-- If `P` is bounded, then `0` lies in the interior of `primalPolar P`. -/
theorem zero_mem_interior_primalPolar_of_isBounded {P : Set V}
    (hP : Bornology.IsBounded P) : (0 : StrongDual ℝ V) ∈ interior (primalPolar P) := by
  obtain ⟨R, hR, hsub⟩ := hP.exists_pos_norm_le
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨R⁻¹, inv_pos.mpr hR, ?_⟩)
  intro x hx y hy
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hnorm : |x y| ≤ ‖x‖ * ‖y‖ := by simpa [Real.norm_eq_abs] using x.le_opNorm y
  have hmul : ‖x‖ * ‖y‖ ≤ R⁻¹ * R :=
    mul_le_mul hx.le (hsub y hy) (norm_nonneg y) (inv_nonneg.mpr hR.le)
  rw [inv_mul_cancel₀ hR.ne'] at hmul
  linarith [(abs_le.mp (hnorm.trans hmul)).1]

/-- Tautological bipolar inclusion `Δ ⊆ primalPolar (dualPolar Δ)`. -/
theorem subset_primalPolar_dualPolar (Δ : Set (StrongDual ℝ V)) :
    Δ ⊆ primalPolar (dualPolar Δ) :=
  fun _ hx _ hy ↦ hy _ hx

/-- Tautological bipolar inclusion `P ⊆ dualPolar (primalPolar P)`. -/
theorem subset_dualPolar_primalPolar (P : Set V) :
    P ⊆ dualPolar (primalPolar P) :=
  fun _ hy _ hx ↦ hx _ hy

/-- **Bipolar Theorem** on `StrongDual ℝ V` in finite dimension. -/
theorem primalPolar_dualPolar [FiniteDimensional ℝ V] {Δ : Set (StrongDual ℝ V)}
    (hclosed : IsClosed Δ) (hconv : Convex ℝ Δ) (h0 : (0 : StrongDual ℝ V) ∈ Δ) :
    primalPolar (dualPolar Δ) = Δ := by
  refine Subset.antisymm (fun x₀ hx₀ ↦ ?_) (subset_primalPolar_dualPolar Δ)
  by_contra hx₀_not
  obtain ⟨f, u, hfu, hfx₀⟩ := geometric_hahn_banach_closed_point hconv hclosed hx₀_not
  have hu : 0 < u := by simpa using hfu 0 h0
  let e := TauCeti.inclusionInDoubleDualEquiv ℝ V
  let y : V := -(u⁻¹ • e.symm f)
  have hy : y ∈ dualPolar Δ := by
    intro x hx
    have h1 : x (e.symm f) < u := by
      simpa [e] using hfu x hx
    have h2 : u⁻¹ * x (e.symm f) ≤ 1 := by
      rw [inv_mul_le_iff₀ hu]; linarith
    simp only [y, map_neg, map_smul, smul_eq_mul]
    linarith
  have hx₀y := hx₀ y hy
  have h1 : u < x₀ (e.symm f) := by
    simpa [e] using hfx₀
  have h2 : 1 < u⁻¹ * x₀ (e.symm f) := by
    rw [lt_inv_mul_iff₀ hu]; linarith
  simp only [y, map_neg, map_smul, smul_eq_mul] at hx₀y
  linarith

/-- **Bipolar Theorem** on `V`. -/
theorem dualPolar_primalPolar {P : Set V}
    (hclosed : IsClosed P) (hconv : Convex ℝ P) (h0 : (0 : V) ∈ P) :
    dualPolar (primalPolar P) = P := by
  refine Subset.antisymm (fun y₀ hy₀ ↦ ?_) (subset_dualPolar_primalPolar P)
  by_contra hy₀_not
  obtain ⟨x, u, hxu, hxy₀⟩ := geometric_hahn_banach_closed_point hconv hclosed hy₀_not
  have hu : 0 < u := by simpa using hxu 0 h0
  let x' : StrongDual ℝ V := -(u⁻¹ • x)
  have hx' : x' ∈ primalPolar P := by
    intro y hy
    have h1 : x y < u := hxu y hy
    have h2 : u⁻¹ * x y ≤ 1 := by rw [inv_mul_le_iff₀ hu]; linarith
    change -1 ≤ -(u⁻¹ * x y)
    linarith
  have hy₀x' := hy₀ x' hx'
  have h2 : 1 < u⁻¹ * x y₀ := by rw [lt_inv_mul_iff₀ hu]; linarith
  change -1 ≤ -(u⁻¹ * x y₀) at hy₀x'
  linarith

/-- If `0` lies in the interior of `dualPolar Δ`, then `Δ` is bounded. -/
theorem isBounded_of_zero_mem_interior_dualPolar
    {Δ : Set (StrongDual ℝ V)} (h0 : (0 : V) ∈ interior (dualPolar Δ)) :
    Bornology.IsBounded Δ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2 / r, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_bound x (by positivity) fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    have hcv_ball : -(c • v) ∈ Metric.ball (0 : V) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_of_nonneg hc.le]
      dsimp [c]; rw [div_mul_cancel₀ _ hpos.ne']; linarith
    have hlow : -1 ≤ x (-(c • v)) := hball hcv_ball x hx
    simp only [map_neg, map_smul, smul_eq_mul] at hlow
    have hcv_ball' : c • v ∈ Metric.ball (0 : V) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
      dsimp [c]; rw [div_mul_cancel₀ _ hpos.ne']; linarith
    have hlow' : -1 ≤ x (c • v) := hball hcv_ball' x hx
    simp only [map_smul, smul_eq_mul] at hlow'
    have habs : c * |x v| ≤ 1 := by
      rw [← abs_of_pos hc, ← abs_mul]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs]
    dsimp [c] at habs
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos] at habs
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith

/-- If `0` lies in the interior of `primalPolar P` in finite dimension, then `P` is bounded. -/
theorem isBounded_of_zero_mem_interior_primalPolar [FiniteDimensional ℝ V]
    {P : Set V} (h0 : (0 : StrongDual ℝ V) ∈ interior (primalPolar P)) :
    Bornology.IsBounded P := by
  let e := TauCeti.inclusionInDoubleDualEquiv ℝ V
  have h0' : (0 : StrongDual ℝ V) ∈ interior (dualPolar (e '' P)) := by
    have heq : dualPolar (e '' P) = primalPolar P := by
      ext x; simp [e, mem_dualPolar, mem_primalPolar]
    rwa [heq]
  have hb := isBounded_of_zero_mem_interior_dualPolar h0'
  have hP : e.symm '' (e '' P) = P := by
    rw [← Set.image_comp]; simp
  rw [← hP]
  exact e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hb

end PolarDuality

/-! ### 3. Lattice polytopes and reflexive polytopes -/

section Reflexive

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {hi : IsIntegralLattice i}

/-- The lattice polytope `conv(j(S))` generated by a finite set `S` of lattice elements. -/
def latticePolytope {L W : Type*} [AddZeroClass L] [AddCommMonoid W] [Module ℝ W]
    (j : L →+ W) (S : Finset L) : Set W :=
  convexHull ℝ (j '' (S : Set L))

/-- Definitional unfolding of `latticePolytope`. -/
theorem latticePolytope_def {L W : Type*} [AddZeroClass L] [AddCommMonoid W] [Module ℝ W]
    (j : L →+ W) (S : Finset L) :
    latticePolytope j S = convexHull ℝ (j '' (S : Set L)) := rfl

@[simp]
theorem latticePolytope_empty {L W : Type*} [AddZeroClass L] [AddCommMonoid W] [Module ℝ W]
    (j : L →+ W) : latticePolytope j ∅ = ∅ := by simp [latticePolytope_def]

@[simp]
theorem latticePolytope_singleton {L W : Type*} [AddZeroClass L] [AddCommMonoid W] [Module ℝ W]
    (j : L →+ W) (l : L) : latticePolytope j {l} = {j l} := by simp [latticePolytope_def]

/-- Every element of a generating set `S` embeds into `latticePolytope j S`. -/
theorem mem_latticePolytope_of_mem {L W : Type*} [AddZeroClass L] [AddCommMonoid W] [Module ℝ W]
    {j : L →+ W} {S : Finset L} {l : L} (hl : l ∈ S) : j l ∈ latticePolytope j S :=
  subset_convexHull ℝ _ ⟨l, hl, rfl⟩

/-- Every lattice polytope is convex. -/
theorem convex_latticePolytope {L W : Type*} [AddZeroClass L] [AddCommMonoid W] [Module ℝ W]
    (j : L →+ W) (S : Finset L) : Convex ℝ (latticePolytope j S) :=
  convex_convexHull ℝ _

/-- Every lattice polytope in a real normed space is compact. -/
theorem isCompact_latticePolytope {L W : Type*} [AddZeroClass L] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (j : L →+ W) (S : Finset L) : IsCompact (latticePolytope j S) :=
  (S.finite_toSet.image j).isCompact_convexHull ℝ

/-- Predicate stating that `P ⊆ W` is the convex hull of the image of a finite subset of `L`. -/
def IsLatticePolytope {L W : Type*} [AddZeroClass L] [AddCommMonoid W] [Module ℝ W]
    (j : L →+ W) (P : Set W) : Prop :=
  ∃ S : Finset L, P = latticePolytope j S

/-- Definitional unfolding of `IsLatticePolytope`. -/
theorem isLatticePolytope_def {L W : Type*} [AddZeroClass L] [AddCommMonoid W] [Module ℝ W]
    (j : L →+ W) (P : Set W) :
    IsLatticePolytope j P ↔ ∃ S : Finset L, P = latticePolytope j S := Iff.rfl

/-- `latticePolytope j S` satisfies `IsLatticePolytope j`. -/
theorem isLatticePolytope_latticePolytope {L W : Type*} [AddZeroClass L] [AddCommMonoid W]
    [Module ℝ W] (j : L →+ W) (S : Finset L) : IsLatticePolytope j (latticePolytope j S) :=
  ⟨S, rfl⟩

namespace IsLatticePolytope

/-- A lattice polytope is convex. -/
theorem convex {L W : Type*} [AddZeroClass L] [AddCommMonoid W] [Module ℝ W]
    {j : L →+ W} {P : Set W} (hP : IsLatticePolytope j P) : Convex ℝ P := by
  obtain ⟨S, rfl⟩ := hP; exact convex_latticePolytope j S

/-- A lattice polytope in a real normed space is compact. -/
theorem isCompact {L W : Type*} [AddZeroClass L] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {j : L →+ W} {P : Set W} (hP : IsLatticePolytope j P) : IsCompact P := by
  obtain ⟨S, rfl⟩ := hP; exact isCompact_latticePolytope j S

/-- A lattice polytope in a real normed space is closed. -/
theorem isClosed {L W : Type*} [AddZeroClass L] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {j : L →+ W} {P : Set W} (hP : IsLatticePolytope j P) : IsClosed P :=
  hP.isCompact.isClosed

/-- A lattice polytope in a real normed space is bounded. -/
theorem isBounded {L W : Type*} [AddZeroClass L] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {j : L →+ W} {P : Set W} (hP : IsLatticePolytope j P) : Bornology.IsBounded P :=
  hP.isCompact.isBounded

/-- Every extreme point of `latticePolytope j S` belongs to the image `j '' S`. -/
theorem extremePoints_subset {L W : Type*} [AddZeroClass L] [AddCommGroup W] [Module ℝ W]
    {j : L →+ W} {S : Finset L} :
    (latticePolytope j S).extremePoints ℝ ⊆ j '' (S : Set L) :=
  extremePoints_convexHull_subset

/-- A lattice polytope has only finitely many extreme points. -/
theorem finite_extremePoints {L W : Type*} [AddZeroClass L] [AddCommGroup W] [Module ℝ W]
    {j : L →+ W} {P : Set W} (hP : IsLatticePolytope j P) : (P.extremePoints ℝ).Finite := by
  obtain ⟨S, rfl⟩ := hP
  exact (S.finite_toSet.image j).subset extremePoints_convexHull_subset

/-- Every lattice polytope in a real normed space is the convex hull of its extreme points. -/
theorem eq_convexHull_extremePoints {L W : Type*} [AddZeroClass L] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {j : L →+ W} {P : Set W}
    (hP : IsLatticePolytope j P) :
    P = convexHull ℝ (P.extremePoints ℝ) := by
  have hc := closure_convexHull_extremePoints hP.isCompact hP.convex
  have hfin : (P.extremePoints ℝ).Finite := hP.finite_extremePoints
  have hcl : IsClosed (convexHull ℝ (P.extremePoints ℝ)) :=
    (hfin.isCompact_convexHull ℝ).isClosed
  rwa [hcl.closure_eq, eq_comm] at hc

end IsLatticePolytope

/-- A **reflexive lattice polytope** in `StrongDual ℝ V` with respect to an integral lattice
`i : N →+ V`: `Δ` is a lattice polytope for `dualCharacter hi`, contains `0` in its interior,
and its lower polar `dualPolar Δ` is a lattice polytope for `i`. -/
def IsReflexivePolytope (hi : IsIntegralLattice i) (Δ : Set (StrongDual ℝ V)) : Prop :=
  IsLatticePolytope (dualCharacter hi) Δ ∧
    (0 : StrongDual ℝ V) ∈ interior Δ ∧
    IsLatticePolytope i (dualPolar Δ)

/-- Definitional unfolding of `IsReflexivePolytope`. -/
theorem isReflexivePolytope_def (hi : IsIntegralLattice i) (Δ : Set (StrongDual ℝ V)) :
    IsReflexivePolytope hi Δ ↔
      IsLatticePolytope (dualCharacter hi) Δ ∧
        (0 : StrongDual ℝ V) ∈ interior Δ ∧
        IsLatticePolytope i (dualPolar Δ) := Iff.rfl

/-- A **primal reflexive lattice polytope** in `V` with respect to `i : N →+ V`: `P` is a
lattice polytope for `i`, contains `0` in its interior, and its lower polar `primalPolar P` is
a lattice polytope for `dualCharacter hi`. -/
def IsPrimalReflexivePolytope (hi : IsIntegralLattice i) (P : Set V) : Prop :=
  IsLatticePolytope i P ∧
    (0 : V) ∈ interior P ∧
    IsLatticePolytope (dualCharacter hi) (primalPolar P)

/-- Definitional unfolding of `IsPrimalReflexivePolytope`. -/
theorem isPrimalReflexivePolytope_def (hi : IsIntegralLattice i) (P : Set V) :
    IsPrimalReflexivePolytope hi P ↔
      IsLatticePolytope i P ∧
        (0 : V) ∈ interior P ∧
        IsLatticePolytope (dualCharacter hi) (primalPolar P) := Iff.rfl

private theorem affineSpan_eq_top_of_zero_mem_interior {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {P : Set W} (h0 : (0 : W) ∈ interior P) : affineSpan ℝ P = ⊤ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · subst hx; exact subset_affineSpan ℝ P (interior_subset h0)
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let t : ℝ := (r / 2) / ‖x‖
    have ht : 0 < t := by positivity
    have htx : t • x ∈ P := by
      refine hball ?_
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]; rw [div_mul_cancel₀ _ hpos.ne']; linarith
    have hsub := vsub_mem_vectorSpan ℝ htx (interior_subset h0)
    rw [vsub_eq_sub, sub_zero] at hsub
    have hx_vec : x ∈ (affineSpan ℝ P).direction := by
      rw [direction_affineSpan]
      simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ P).smul_mem t⁻¹ hsub
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hx_vec
      (subset_affineSpan ℝ P (interior_subset h0))

namespace IsReflexivePolytope

variable {Δ : Set (StrongDual ℝ V)}

/-- A reflexive polytope is a lattice polytope with respect to `dualCharacter hi`. -/
theorem isLatticePolytope (hΔ : IsReflexivePolytope hi Δ) :
    IsLatticePolytope (dualCharacter hi) Δ := hΔ.1

/-- A reflexive polytope contains `0` in its interior. -/
theorem zero_mem_interior (hΔ : IsReflexivePolytope hi Δ) :
    (0 : StrongDual ℝ V) ∈ interior Δ := hΔ.2.1

/-- A reflexive polytope contains `0`. -/
theorem zero_mem (hΔ : IsReflexivePolytope hi Δ) :
    (0 : StrongDual ℝ V) ∈ Δ := interior_subset hΔ.zero_mem_interior

/-- The lower polar `dualPolar Δ` of a reflexive polytope `Δ` is a lattice polytope in `V`. -/
theorem isLatticePolytope_dualPolar (hΔ : IsReflexivePolytope hi Δ) :
    IsLatticePolytope i (dualPolar Δ) := hΔ.2.2

/-- A reflexive polytope is compact. -/
theorem isCompact (hΔ : IsReflexivePolytope hi Δ) : IsCompact Δ :=
  hΔ.isLatticePolytope.isCompact

/-- A reflexive polytope is closed. -/
theorem isClosed (hΔ : IsReflexivePolytope hi Δ) : IsClosed Δ :=
  hΔ.isLatticePolytope.isClosed

/-- A reflexive polytope is bounded. -/
theorem isBounded (hΔ : IsReflexivePolytope hi Δ) : Bornology.IsBounded Δ :=
  hΔ.isLatticePolytope.isBounded

/-- A reflexive polytope is convex. -/
theorem convex (hΔ : IsReflexivePolytope hi Δ) : Convex ℝ Δ :=
  hΔ.isLatticePolytope.convex

/-- The origin `0` lies in the interior of `dualPolar Δ` for a reflexive polytope `Δ`. -/
theorem zero_mem_interior_dualPolar (hΔ : IsReflexivePolytope hi Δ) :
    (0 : V) ∈ interior (dualPolar Δ) :=
  zero_mem_interior_dualPolar_of_isBounded hΔ.isBounded

/-- The origin `0` lies in `dualPolar Δ` for a reflexive polytope `Δ`. -/
theorem zero_mem_dualPolar (_hΔ : IsReflexivePolytope hi Δ) :
    (0 : V) ∈ dualPolar Δ :=
  TauCeti.Toric.zero_mem_dualPolar Δ

/-- Bipolar identity `primalPolar (dualPolar Δ) = Δ` for a reflexive polytope `Δ`. -/
theorem primalPolar_dualPolar (hΔ : IsReflexivePolytope hi Δ) :
    primalPolar (dualPolar Δ) = Δ :=
  let _ := hi.finiteDimensional
  TauCeti.Toric.primalPolar_dualPolar hΔ.isClosed hΔ.convex hΔ.zero_mem

/-- **Involutivity of Reflexivity** (dual-to-primal): the polar `dualPolar Δ` of a reflexive
polytope is a primal reflexive polytope. -/
theorem polar (hΔ : IsReflexivePolytope hi Δ) :
    IsPrimalReflexivePolytope hi (dualPolar Δ) := by
  refine ⟨hΔ.isLatticePolytope_dualPolar, hΔ.zero_mem_interior_dualPolar, ?_⟩
  rw [hΔ.primalPolar_dualPolar]
  exact hΔ.isLatticePolytope

/-- The affine span of a reflexive polytope is `⊤`. -/
theorem affineSpan_eq_top (hΔ : IsReflexivePolytope hi Δ) : affineSpan ℝ Δ = ⊤ :=
  affineSpan_eq_top_of_zero_mem_interior hΔ.zero_mem_interior

/-- The affine dimension of a reflexive polytope equals `latticeRank i`. -/
theorem affineDim_eq (hΔ : IsReflexivePolytope hi Δ) : affineDim Δ = latticeRank i := by
  rw [← latticeRank_dualCharacter hi]
  exact affineDim_eq_latticeRank_of_affineSpan_eq_top
    (isIntegralLattice_dualCharacter hi) hΔ.affineSpan_eq_top

end IsReflexivePolytope

namespace IsPrimalReflexivePolytope

variable {P : Set V}

/-- A primal reflexive polytope is a lattice polytope with respect to `i`. -/
theorem isLatticePolytope (hP : IsPrimalReflexivePolytope hi P) :
    IsLatticePolytope i P := hP.1

/-- A primal reflexive polytope contains `0` in its interior. -/
theorem zero_mem_interior (hP : IsPrimalReflexivePolytope hi P) :
    (0 : V) ∈ interior P := hP.2.1

/-- A primal reflexive polytope contains `0`. -/
theorem zero_mem (hP : IsPrimalReflexivePolytope hi P) :
    (0 : V) ∈ P := interior_subset hP.zero_mem_interior

/-- The lower polar `primalPolar P` of a primal reflexive polytope `P` is a lattice polytope. -/
theorem isLatticePolytope_primalPolar (hP : IsPrimalReflexivePolytope hi P) :
    IsLatticePolytope (dualCharacter hi) (primalPolar P) := hP.2.2

/-- A primal reflexive polytope is compact. -/
theorem isCompact (hP : IsPrimalReflexivePolytope hi P) : IsCompact P :=
  hP.isLatticePolytope.isCompact

/-- A primal reflexive polytope is closed. -/
theorem isClosed (hP : IsPrimalReflexivePolytope hi P) : IsClosed P :=
  hP.isLatticePolytope.isClosed

/-- A primal reflexive polytope is bounded. -/
theorem isBounded (hP : IsPrimalReflexivePolytope hi P) : Bornology.IsBounded P :=
  hP.isLatticePolytope.isBounded

/-- A primal reflexive polytope is convex. -/
theorem convex (hP : IsPrimalReflexivePolytope hi P) : Convex ℝ P :=
  hP.isLatticePolytope.convex

/-- The origin `0` lies in the interior of `primalPolar P` for a primal reflexive polytope `P`. -/
theorem zero_mem_interior_primalPolar (hP : IsPrimalReflexivePolytope hi P) :
    (0 : StrongDual ℝ V) ∈ interior (primalPolar P) :=
  zero_mem_interior_primalPolar_of_isBounded hP.isBounded

/-- Bipolar identity `dualPolar (primalPolar P) = P` for a primal reflexive polytope `P`. -/
theorem dualPolar_primalPolar (hP : IsPrimalReflexivePolytope hi P) :
    dualPolar (primalPolar P) = P :=
  let _ := hi.finiteDimensional
  TauCeti.Toric.dualPolar_primalPolar hP.isClosed hP.convex hP.zero_mem

/-- **Involutivity of Reflexivity** (primal-to-dual): the polar `primalPolar P` of a primal
reflexive polytope is a reflexive polytope in `StrongDual ℝ V`. -/
theorem polar (hP : IsPrimalReflexivePolytope hi P) :
    IsReflexivePolytope hi (primalPolar P) := by
  refine ⟨hP.isLatticePolytope_primalPolar, hP.zero_mem_interior_primalPolar, ?_⟩
  rw [hP.dualPolar_primalPolar]
  exact hP.isLatticePolytope

/-- The affine span of a primal reflexive polytope is `⊤`. -/
theorem affineSpan_eq_top (hP : IsPrimalReflexivePolytope hi P) : affineSpan ℝ P = ⊤ :=
  affineSpan_eq_top_of_zero_mem_interior hP.zero_mem_interior

/-- The affine dimension of a primal reflexive polytope equals `latticeRank i`. -/
theorem affineDim_eq (hP : IsPrimalReflexivePolytope hi P) : affineDim P = latticeRank i :=
  affineDim_eq_latticeRank_of_affineSpan_eq_top hi hP.affineSpan_eq_top

end IsPrimalReflexivePolytope

/-! ### 4. Bidual equivalence and structural characterizations of reflexivity -/

private theorem continuousLinearEquiv_image_convexHull {W₁ W₂ : Type*} [NormedAddCommGroup W₁]
    [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] (e : W₁ ≃L[ℝ] W₂)
    (s : Set W₁) : e '' convexHull ℝ s = convexHull ℝ (e '' s) :=
  e.toLinearEquiv.image_convexHull s

private theorem continuousLinearEquiv_image_interior {W₁ W₂ : Type*} [NormedAddCommGroup W₁]
    [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] (e : W₁ ≃L[ℝ] W₂)
    (s : Set W₁) : e '' interior s = interior (e '' s) :=
  e.toHomeomorph.image_interior s

/-- Equivalence between `IsPrimalReflexivePolytope hi P` in `V` and `IsReflexivePolytope` in
`StrongDual ℝ (StrongDual ℝ V)` under `TauCeti.inclusionInDoubleDualEquiv ℝ V`. -/
theorem isReflexivePolytope_inclusionInDoubleDualEquiv_iff (hi : IsIntegralLattice i) (P : Set V) :
    IsReflexivePolytope (isIntegralLattice_dualCharacter hi)
      (let _ := hi.finiteDimensional; TauCeti.inclusionInDoubleDualEquiv ℝ V '' P) ↔
      IsPrimalReflexivePolytope hi P := by
  let _ := hi.finiteDimensional
  let e := TauCeti.inclusionInDoubleDualEquiv ℝ V
  have himg : ∀ S : Finset N,
      e '' latticePolytope i S =
        latticePolytope (dualCharacter (isIntegralLattice_dualCharacter hi))
          (S.map (evalEquivInt hi).toEmbedding) := by
    intro S
    rw [latticePolytope_def, latticePolytope_def, continuousLinearEquiv_image_convexHull e]
    congr 1; ext f
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, mem_image, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, (inclusionInDoubleDualEquiv_comp_lattice hi a).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, inclusionInDoubleDualEquiv_comp_lattice hi a⟩
  have hpolar : dualPolar (e '' P) = primalPolar P := by
    ext x; simp [e, mem_dualPolar, mem_primalPolar]
  have hint : (0 : StrongDual ℝ (StrongDual ℝ V)) ∈ interior (e '' P) ↔
      (0 : V) ∈ interior P := by
    have h0 : (0 : StrongDual ℝ (StrongDual ℝ V)) = e 0 := by simp
    rw [h0, ← continuousLinearEquiv_image_interior e, e.injective.mem_set_image]
  refine ⟨fun ⟨⟨T, hT⟩, h0, hpol⟩ ↦ ⟨⟨T.map (evalEquivInt hi).symm.toEmbedding, ?_⟩,
      hint.mp h0, ?_⟩,
    fun ⟨⟨S, hS⟩, h0, hpol⟩ ↦ ⟨⟨S.map (evalEquivInt hi).toEmbedding, ?_⟩, hint.mpr h0, ?_⟩⟩
  · apply e.injective.image_injective
    rw [hT, himg, Finset.map_map]
    congr 1; ext μ; simp
  · rwa [hpolar] at hpol
  · rw [hS, himg S]
  · rwa [hpolar]

/-- **Integral Hyperplane Characterization of Reflexivity**: a lattice polytope `Δ` with
`0 ∈ interior Δ` is reflexive if and only if it is cut out by finitely many lattice inequalities
`x (i u) ≥ -1` (i.e., `Δ = facetPolyhedron i (Subtype.val : S → N) (fun _ ↦ -1)`). -/
theorem isReflexivePolytope_iff_exists_facetPolyhedron (hi : IsIntegralLattice i)
    {Δ : Set (StrongDual ℝ V)} (hlat : IsLatticePolytope (dualCharacter hi) Δ)
    (h0 : (0 : StrongDual ℝ V) ∈ interior Δ) :
    IsReflexivePolytope hi Δ ↔
      ∃ S : Finset N, Δ = facetPolyhedron i (Subtype.val : S → N) (fun _ ↦ -1) := by
  let _ := hi.finiteDimensional
  refine ⟨fun hΔ ↦ ?_, fun ⟨S, hS⟩ ↦ ?_⟩
  · obtain ⟨S, hS⟩ := hΔ.isLatticePolytope_dualPolar
    refine ⟨S, ?_⟩
    rw [← hΔ.primalPolar_dualPolar, hS, latticePolytope_def, primalPolar_convexHull]
    ext x
    simp [mem_facetPolyhedron]
  · refine ⟨hlat, h0, ?_⟩
    by_cases hV : Subsingleton V
    · refine ⟨{0}, ?_⟩
      ext y
      rw [Subsingleton.elim y 0]
      exact ⟨fun _ ↦ by simp, fun _ _ _ ↦ by simp⟩
    · rw [not_subsingleton_iff_nontrivial] at hV
      have hΔ_eq : Δ = primalPolar (latticePolytope i S) := by
        rw [hS, latticePolytope_def, primalPolar_convexHull]
        ext x; simp [mem_facetPolyhedron]
      have h0_mem : (0 : V) ∈ latticePolytope i S := by
        by_contra h0_not
        obtain ⟨x₀, u, hxu, hx₀0⟩ := geometric_hahn_banach_closed_point
          (convex_latticePolytope i S) (isCompact_latticePolytope i S).isClosed h0_not
        have hu : u < 0 := by simpa using hx₀0
        have hS_ne : S.Nonempty := by
          by_contra hSne
          rw [Finset.not_nonempty_iff_eq_empty] at hSne
          rw [hSne, latticePolytope_empty, primalPolar_empty] at hΔ_eq
          obtain ⟨v, hv⟩ := exists_ne (0 : V)
          obtain ⟨f, hfv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
          obtain ⟨R, _, hR⟩ := hlat.isBounded.exists_pos_norm_le
          have hmem : ((R + 1) • f) ∈ Δ := by rw [hΔ_eq]; trivial
          have hle := hR _ hmem
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hfv.1, mul_one] at hle
          linarith
        obtain ⟨n₀, hn₀⟩ := hS_ne
        have hy₀ := hxu (i n₀) (mem_latticePolytope_of_mem hn₀)
        have hx₀_ne : x₀ ≠ 0 := by
          intro hzero; rw [hzero] at hy₀; simp at hy₀; linarith
        have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
        obtain ⟨R, _, hR⟩ := hlat.isBounded.exists_pos_norm_le
        let t : ℝ := (R + 1) / ‖x₀‖
        have ht : 0 ≤ t := by positivity
        have htx₀ : t • (-x₀) ∈ Δ := by
          rw [hΔ_eq, mem_primalPolar]
          intro y hy
          have hxy : 0 ≤ (-x₀) y := by
            change 0 ≤ -(x₀ y)
            linarith [hxu y hy]
          rw [clm_smul_apply]
          linarith [mul_nonneg ht hxy]
        have hle := hR _ htx₀
        rw [norm_smul, norm_neg, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hx₀_pos.ne'] at hle
        linarith
      refine ⟨S, ?_⟩
      rw [hΔ_eq, dualPolar_primalPolar (isCompact_latticePolytope i S).isClosed
        (convex_latticePolytope i S) h0_mem]

/-- **Uniqueness of the Interior Lattice Point**: in a reflexive polytope `Δ`, a character
`m : N →+ ℤ` lies in `interior Δ` if and only if `m = 0`. -/
theorem IsReflexivePolytope.dualCharacter_mem_interior_iff {Δ : Set (StrongDual ℝ V)}
    (hΔ : IsReflexivePolytope hi Δ) {m : N →+ ℤ} :
    dualCharacter hi m ∈ interior Δ ↔ m = 0 := by
  let _ := hi.finiteDimensional
  refine ⟨fun hm ↦ ?_, fun hm0 ↦ hm0 ▸ (map_zero (dualCharacter hi)).symm ▸ hΔ.zero_mem_interior⟩
  by_contra hm_ne
  obtain ⟨S, hS⟩ := hΔ.isLatticePolytope_dualPolar
  have hnorm : 0 < ‖dualCharacter hi m‖ :=
    norm_pos_iff.mpr ((dualCharacter_eq_zero_iff hi).not.mpr hm_ne)
  have hex_neg : ∃ n ∈ S, m n < 0 := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ t : ℝ, 0 ≤ t → t • dualCharacter hi m ∈ Δ := by
      intro t ht
      rw [← hΔ.primalPolar_dualPolar, hS, latticePolytope_def, primalPolar_convexHull,
        mem_primalPolar]
      rintro _ ⟨n, hn, rfl⟩
      rw [clm_smul_apply, dualCharacter_apply_lattice]
      have hmn : (0 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hnone n hn
      linarith [mul_nonneg ht hmn]
    obtain ⟨M, _, hM⟩ := hΔ.isBounded.exists_pos_norm_le
    let t : ℝ := (M + 1) / ‖dualCharacter hi m‖
    have ht : 0 ≤ t := by positivity
    have hle := hM _ (hall t ht)
    rw [norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hnorm.ne'] at hle
    linarith
  obtain ⟨n, hnS, hmn⟩ := hex_neg
  have hmn_le : (m n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hmn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hm)
  let ε : ℝ := r / (2 * ‖dualCharacter hi m‖)
  have hε : 0 < ε := by positivity
  have hscaled : (1 + ε) • dualCharacter hi m ∈ Δ := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε.le]
    have hcalc : ε * ‖dualCharacter hi m‖ = r / 2 := by dsimp [ε]; field_simp [hnorm.ne']
    exact hcalc ▸ half_lt_self hr
  have hin_polar : i n ∈ dualPolar Δ := hS ▸ mem_latticePolytope_of_mem hnS
  have hpair := hin_polar _ hscaled
  rw [clm_smul_apply, dualCharacter_apply_lattice] at hpair
  linarith [mul_le_mul_of_nonneg_left hmn_le (by linarith : 0 ≤ 1 + ε)]

/-- Symmetrically, in the polar `dualPolar Δ` of a reflexive polytope `Δ`, a lattice vector
`n : N` lies in `interior (dualPolar Δ)` if and only if `n = 0`. -/
theorem IsReflexivePolytope.lattice_mem_interior_dualPolar_iff {Δ : Set (StrongDual ℝ V)}
    (hΔ : IsReflexivePolytope hi Δ) {n : N} :
    i n ∈ interior (dualPolar Δ) ↔ n = 0 := by
  let _ := hi.finiteDimensional
  let e := TauCeti.inclusionInDoubleDualEquiv ℝ V
  have h0 : i n ∈ interior (dualPolar Δ) ↔
      dualCharacter (isIntegralLattice_dualCharacter hi) (evalEquivInt hi n) ∈
        interior (e '' dualPolar Δ) := by
    rw [← inclusionInDoubleDualEquiv_comp_lattice hi n,
      ← continuousLinearEquiv_image_interior e, e.injective.mem_set_image]
  rw [h0, ((isReflexivePolytope_inclusionInDoubleDualEquiv_iff hi (dualPolar Δ)).mpr
    hΔ.polar).dualCharacter_mem_interior_iff]
  simp

/-- Every vertex of `dualPolar Δ` (for a reflexive polytope `Δ`) is a primitive lattice vector. -/
theorem IsReflexivePolytope.isPrimitive_of_mem_extremePoints_dualPolar [Nontrivial V]
    {Δ : Set (StrongDual ℝ V)} (hΔ : IsReflexivePolytope hi Δ) {v : N}
    (hv : i v ∈ (dualPolar Δ).extremePoints ℝ) :
    IsPrimitive v := by
  let _ := hi.free
  have hv_ne : v ≠ 0 := by
    rintro rfl
    rw [map_zero] at hv
    obtain ⟨y, hy⟩ := exists_ne (0 : V)
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    obtain ⟨r, hr, hball⟩ :=
      Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hΔ.zero_mem_interior_dualPolar)
    let t : ℝ := (r / 2) / ‖y‖
    have ht : 0 < t := by positivity
    have hpos : t • y ∈ dualPolar Δ := by
      refine hball ?_
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]; rw [div_mul_cancel₀ _ hy_pos.ne']; linarith
    have hneg : -(t • y) ∈ dualPolar Δ := by
      refine hball ?_
      rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]; rw [div_mul_cancel₀ _ hy_pos.ne']; linarith
    have hseg : (0 : V) ∈ openSegment ℝ (t • y) (-(t • y)) :=
      ⟨(2⁻¹ : ℝ), (2⁻¹ : ℝ), by norm_num, by norm_num, by norm_num, by
        rw [smul_neg]; exact add_neg_cancel ((2⁻¹ : ℝ) • (t • y))⟩
    have hty0 : t • y = 0 := hv.2 hpos hneg hseg
    exact hy ((smul_eq_zero.mp hty0).resolve_left ht.ne')
  obtain ⟨d, w, hd, hw, rfl⟩ := exists_eq_zsmul_isPrimitive hv_ne
  by_cases hd1 : d = 1
  · subst hd1; simpa using hw
  · exfalso
    have hd2 : 2 ≤ d := by omega
    obtain ⟨T, hT⟩ := hΔ.isLatticePolytope
    have hmw_nonneg : ∀ m ∈ T, 0 ≤ m w := by
      intro m hm
      have hm_mem : dualCharacter hi m ∈ Δ := hT ▸ mem_latticePolytope_of_mem hm
      have hpair := hv.1 _ hm_mem
      rw [dualCharacter_apply_lattice, map_zsmul, zsmul_eq_mul] at hpair
      have hpairZ : -1 ≤ d * m w := by exact_mod_cast hpair
      by_contra hlt
      have hle : m w ≤ -1 := by omega
      nlinarith
    have hw_ne : i w ≠ 0 := by simpa using hi.injective.ne hw.ne_zero
    have hw_pos : 0 < ‖i w‖ := norm_pos_iff.mpr hw_ne
    obtain ⟨M, _, hM⟩ := hΔ.polar.isBounded.exists_pos_norm_le
    let t : ℝ := (M + 1) / ‖i w‖
    have ht : 0 ≤ t := by positivity
    have htw : t • i w ∈ dualPolar Δ := by
      rw [hT, latticePolytope_def, dualPolar_convexHull, mem_dualPolar]
      rintro _ ⟨m, hm, rfl⟩
      simp only [map_smul, smul_eq_mul, dualCharacter_apply_lattice]
      have hmw : (0 : ℝ) ≤ (m w : ℝ) := by exact_mod_cast hmw_nonneg m hm
      linarith [mul_nonneg ht hmw]
    have hle := hM _ htw
    rw [norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hw_pos.ne'] at hle
    linarith

end Reflexive

end TauCeti.Toric
