module

public import PaperLib.Algebra.Lie.CompatibleLie.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

import Mathlib.Tactic.Abel

/-!
# Cohomology and Central Extensions of Compatible Lie Algebras

This module develops compatible Lie algebra representations, trivial-coefficient second cohomology
`H²(L, V)`, central extensions `L_ω`, annihilator and center characterizations, full central
extensions of `L / Z(L)`, the commuting actions of `Aut(L)` and `GL(V)`, and the Skjelbred--Sund
isomorphism criterion for central extensions.

## Main declarations

* `CompatibleLie.CompatibleLieModule`: compatible representation of a compatible Lie algebra `L`
  on `M`.
* `CompatibleLie.CompatibleTwoCocycle`, `CompatibleLie.d₁₂Compatible`,
  `CompatibleLie.CompatibleTwoCoboundary`, `CompatibleLie.CompatibleSecondCohomology`,
  `CompatibleLie.secondCohomologyMk`: trivial-coefficient 2-cocycles, 2-coboundaries, and second
  cohomology `H²(L, V)`.
* `CompatibleLie.CompatibleCentralExtension`: the central extension `L_ω` of `L` by `V`
  determined by a 2-cocycle `ω`.
* `CompatibleLie.CompatibleTwoCocycle.annihilator`,
  `CompatibleLie.mem_center_compatibleCentralExtension`,
  `CompatibleLie.CompatibleTwoCocycle.IsAdmissible`: annihilator of a cocycle, computation of
  `Z(L_ω)`, and full central extensions.
* `CompatibleLie.exists_centralExtension_of_quotientCenter`,
  `CompatibleLie.iso_base_of_iso_fullCentralExtension`: realization of any compatible Lie algebra
  over a field as a full central extension of `L / Z(L)` and uniqueness of the base up to
  isomorphism.
* `CompatibleLie.centralExtension_iso_of_cohom_eq`, `CompatibleLie.CompatibleTwoCocycle.actAut`,
  `CompatibleLie.CompatibleTwoCocycle.actGL`, `CompatibleLie.CompatibleSecondCohomology.actAut`,
  `CompatibleLie.CompatibleSecondCohomology.actGL`, `CompatibleLie.centralExtension_iso_iff`:
  cohomological invariance, commuting `Aut(L)` and `GL(V)` actions, and the Skjelbred--Sund
  isomorphism theorem.

## References

* Manuel Ladra, Bernardo Leite da Cunha, Samuel A. Lopes, *A classification of nilpotent
  compatible Lie algebras*, arXiv:2406.04036 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace CompatibleLie

open scoped CompatibleLie

section Representations

variable (R : Type u) (L : Type v) (M : Type w) [CommRing R]
  [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
  [AddCommGroup M] [Module R M]

/-- A representation of a compatible Lie algebra `L` on an `R`-module `M` consists of two `R`-linear
actions `act₁, act₂ : L →ₗ[R] Module.End R M` forming Lie representations of `FirstLie L`,
`SecondLie L`, and `LinearCombLie R L 1 1`. -/
structure CompatibleLieModule where
  /-- Action corresponding to the first Lie bracket. -/
  act₁ : L →ₗ[R] Module.End R M
  /-- Action corresponding to the second Lie bracket. -/
  act₂ : L →ₗ[R] Module.End R M
  /-- Lie module identity for `act₁`. -/
  act₁_bracket₁ : ∀ (x y : L) (m : M), act₁ ⁅x, y⁆₁ m = act₁ x (act₁ y m) - act₁ y (act₁ x m)
  /-- Lie module identity for `act₂`. -/
  act₂_bracket₂ : ∀ (x y : L) (m : M), act₂ ⁅x, y⁆₂ m = act₂ x (act₂ y m) - act₂ y (act₂ x m)
  /-- Compatibility identity for `act₁ + act₂` with `⁅·,·⁆₁ + ⁅·,·⁆₂`. -/
  act_add_bracket : ∀ (x y : L) (m : M),
    (act₁ + act₂) (⁅x, y⁆₁ + ⁅x, y⁆₂) m =
      (act₁ + act₂) x ((act₁ + act₂) y m) - (act₁ + act₂) y ((act₁ + act₂) x m)

end Representations

section SecondCohomology

variable (R : Type u) (L : Type v) (V : Type w) [CommRing R]
  [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
  [AddCommGroup V] [Module R V]

/-- A trivial-coefficient `2`-cocycle on a compatible Lie algebra `L` with values in `V` is a pair
of trivial-coefficient Chevalley--Eilenberg `2`-cocycles for the two Lie brackets satisfying the
mixed `2`-cocycle identity. -/
@[ext]
structure CompatibleTwoCocycle where
  /-- First Chevalley--Eilenberg `2`-cocycle. -/
  cocycle₁ : LieModule.Cohomology.twoCocycle R
    (CompatibleLieAlgebra.FirstLie L)
    (TrivialLieModule R (CompatibleLieAlgebra.FirstLie L) V)
  /-- Second Chevalley--Eilenberg `2`-cocycle. -/
  cocycle₂ : LieModule.Cohomology.twoCocycle R
    (CompatibleLieAlgebra.SecondLie L)
    (TrivialLieModule R (CompatibleLieAlgebra.SecondLie L) V)
  /-- The mixed `2`-cocycle identity coupling `cocycle₁` and `cocycle₂`. -/
  mixed_cocycle' : ∀ x y z : L,
    (show V from
      (cocycle₁.val : LieModule.Cohomology.twoCochain R (CompatibleLieAlgebra.FirstLie L) V)
        ⟨⁅x, y⁆₂⟩ ⟨z⟩) +
    (show V from
      (cocycle₁.val : LieModule.Cohomology.twoCochain R (CompatibleLieAlgebra.FirstLie L) V)
        ⟨⁅z, x⁆₂⟩ ⟨y⟩) +
    (show V from
      (cocycle₁.val : LieModule.Cohomology.twoCochain R (CompatibleLieAlgebra.FirstLie L) V)
        ⟨⁅y, z⁆₂⟩ ⟨x⟩) +
    (show V from
      (cocycle₂.val : LieModule.Cohomology.twoCochain R (CompatibleLieAlgebra.SecondLie L) V)
        ⟨⁅x, y⁆₁⟩ ⟨z⟩) +
    (show V from
      (cocycle₂.val : LieModule.Cohomology.twoCochain R (CompatibleLieAlgebra.SecondLie L) V)
        ⟨⁅z, x⁆₁⟩ ⟨y⟩) +
    (show V from
      (cocycle₂.val : LieModule.Cohomology.twoCochain R (CompatibleLieAlgebra.SecondLie L) V)
        ⟨⁅y, z⁆₁⟩ ⟨x⟩) = 0

namespace CompatibleTwoCocycle

variable {R L V}

/-- Evaluation of the first component of a compatible `2`-cocycle. -/
@[expose] def val₁ (ω : CompatibleTwoCocycle R L V) (x y : L) : V :=
  (ω.cocycle₁.val : LieModule.Cohomology.twoCochain R (CompatibleLieAlgebra.FirstLie L) V) ⟨x⟩ ⟨y⟩

/-- Evaluation of the second component of a compatible `2`-cocycle. -/
@[expose] def val₂ (ω : CompatibleTwoCocycle R L V) (x y : L) : V :=
  (ω.cocycle₂.val : LieModule.Cohomology.twoCochain R (CompatibleLieAlgebra.SecondLie L) V) ⟨x⟩ ⟨y⟩

@[simp]
theorem val₁_self (ω : CompatibleTwoCocycle R L V) (x : L) : ω.val₁ x x = 0 :=
  LieModule.Cohomology.twoCochain_alt ω.cocycle₁.val ⟨x⟩

@[simp]
theorem val₂_self (ω : CompatibleTwoCocycle R L V) (x : L) : ω.val₂ x x = 0 :=
  LieModule.Cohomology.twoCochain_alt ω.cocycle₂.val ⟨x⟩

theorem val₁_skew (ω : CompatibleTwoCocycle R L V) (x y : L) : ω.val₁ x y = -ω.val₁ y x := by
  have h := LieModule.Cohomology.twoCochain_skew ω.cocycle₁.val ⟨x⟩ ⟨y⟩
  exact neg_eq_iff_eq_neg.mp h

theorem val₂_skew (ω : CompatibleTwoCocycle R L V) (x y : L) : ω.val₂ x y = -ω.val₂ y x := by
  have h := LieModule.Cohomology.twoCochain_skew ω.cocycle₂.val ⟨x⟩ ⟨y⟩
  exact neg_eq_iff_eq_neg.mp h

@[simp]
theorem val₁_add_left (ω : CompatibleTwoCocycle R L V) (x₁ x₂ y : L) :
    ω.val₁ (x₁ + x₂) y = ω.val₁ x₁ y + ω.val₁ x₂ y :=
  LinearMap.congr_fun (map_add ω.cocycle₁.val ⟨x₁⟩ ⟨x₂⟩) ⟨y⟩

@[simp]
theorem val₁_add_right (ω : CompatibleTwoCocycle R L V) (x y₁ y₂ : L) :
    ω.val₁ x (y₁ + y₂) = ω.val₁ x y₁ + ω.val₁ x y₂ :=
  map_add (ω.cocycle₁.val ⟨x⟩) ⟨y₁⟩ ⟨y₂⟩

@[simp]
theorem val₂_add_left (ω : CompatibleTwoCocycle R L V) (x₁ x₂ y : L) :
    ω.val₂ (x₁ + x₂) y = ω.val₂ x₁ y + ω.val₂ x₂ y :=
  LinearMap.congr_fun (map_add ω.cocycle₂.val ⟨x₁⟩ ⟨x₂⟩) ⟨y⟩

@[simp]
theorem val₂_add_right (ω : CompatibleTwoCocycle R L V) (x y₁ y₂ : L) :
    ω.val₂ x (y₁ + y₂) = ω.val₂ x y₁ + ω.val₂ x y₂ :=
  map_add (ω.cocycle₂.val ⟨x⟩) ⟨y₁⟩ ⟨y₂⟩

@[simp]
theorem val₁_smul_left (ω : CompatibleTwoCocycle R L V) (r : R) (x y : L) :
    ω.val₁ (r • x) y = r • ω.val₁ x y :=
  LinearMap.congr_fun (map_smul ω.cocycle₁.val r ⟨x⟩) ⟨y⟩

@[simp]
theorem val₁_smul_right (ω : CompatibleTwoCocycle R L V) (r : R) (x y : L) :
    ω.val₁ x (r • y) = r • ω.val₁ x y :=
  map_smul (ω.cocycle₁.val ⟨x⟩) r ⟨y⟩

@[simp]
theorem val₂_smul_left (ω : CompatibleTwoCocycle R L V) (r : R) (x y : L) :
    ω.val₂ (r • x) y = r • ω.val₂ x y :=
  LinearMap.congr_fun (map_smul ω.cocycle₂.val r ⟨x⟩) ⟨y⟩

@[simp]
theorem val₂_smul_right (ω : CompatibleTwoCocycle R L V) (r : R) (x y : L) :
    ω.val₂ x (r • y) = r • ω.val₂ x y :=
  map_smul (ω.cocycle₂.val ⟨x⟩) r ⟨y⟩

@[simp]
theorem val₁_zero_left (ω : CompatibleTwoCocycle R L V) (y : L) : ω.val₁ 0 y = 0 := by
  have h := ω.val₁_smul_left 0 0 y
  simpa using h

@[simp]
theorem val₁_zero_right (ω : CompatibleTwoCocycle R L V) (x : L) : ω.val₁ x 0 = 0 := by
  have h := ω.val₁_smul_right 0 x 0
  simpa using h

@[simp]
theorem val₂_zero_left (ω : CompatibleTwoCocycle R L V) (y : L) : ω.val₂ 0 y = 0 := by
  have h := ω.val₂_smul_left 0 0 y
  simpa using h

@[simp]
theorem val₂_zero_right (ω : CompatibleTwoCocycle R L V) (x : L) : ω.val₂ x 0 = 0 := by
  have h := ω.val₂_smul_right 0 x 0
  simpa using h

@[simp]
theorem val₁_neg_left (ω : CompatibleTwoCocycle R L V) (x y : L) : ω.val₁ (-x) y = -ω.val₁ x y := by
  have h := ω.val₁_smul_left (-1 : R) x y
  simpa using h

@[simp]
theorem val₁_neg_right (ω : CompatibleTwoCocycle R L V) (x y : L) :
    ω.val₁ x (-y) = -ω.val₁ x y := by
  have h := ω.val₁_smul_right (-1 : R) x y
  simpa using h

@[simp]
theorem val₂_neg_left (ω : CompatibleTwoCocycle R L V) (x y : L) : ω.val₂ (-x) y = -ω.val₂ x y := by
  have h := ω.val₂_smul_left (-1 : R) x y
  simpa using h

@[simp]
theorem val₂_neg_right (ω : CompatibleTwoCocycle R L V) (x y : L) :
    ω.val₂ x (-y) = -ω.val₂ x y := by
  have h := ω.val₂_smul_right (-1 : R) x y
  simpa using h

theorem cocycle₁_id (ω : CompatibleTwoCocycle R L V) (x y z : L) :
    ω.val₁ ⁅x, y⁆₁ z + ω.val₁ ⁅z, x⁆₁ y + ω.val₁ ⁅y, z⁆₁ x = 0 := by
  have h := (LieModule.Cohomology.mem_twoCocycle_iff (R := R)
    (L := CompatibleLieAlgebra.FirstLie L)
    (M := TrivialLieModule R (CompatibleLieAlgebra.FirstLie L) V) ω.cocycle₁.val).mp
    ω.cocycle₁.property
  have hxyz := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h ⟨x⟩) ⟨y⟩) ⟨z⟩
  simp only [LieModule.Cohomology.d₂₃_apply, LinearMap.zero_apply] at hxyz
  change (0 : V) - 0 + 0 - ω.val₁ ⁅x, y⁆₁ z + ω.val₁ ⁅x, z⁆₁ y - ω.val₁ ⁅y, z⁆₁ x = 0 at hxyz
  simp only [zero_sub, sub_self, zero_add] at hxyz
  rw [CompatibleLieAlgebra.bracket₁_skew x z, ω.val₁_neg_left] at hxyz
  calc
    ω.val₁ ⁅x, y⁆₁ z + ω.val₁ ⁅z, x⁆₁ y + ω.val₁ ⁅y, z⁆₁ x
      = -(-ω.val₁ ⁅x, y⁆₁ z + -ω.val₁ ⁅z, x⁆₁ y - ω.val₁ ⁅y, z⁆₁ x) := by abel
    _ = -0 := congr_arg Neg.neg hxyz
    _ = 0 := neg_zero

theorem cocycle₂_id (ω : CompatibleTwoCocycle R L V) (x y z : L) :
    ω.val₂ ⁅x, y⁆₂ z + ω.val₂ ⁅z, x⁆₂ y + ω.val₂ ⁅y, z⁆₂ x = 0 := by
  have h := (LieModule.Cohomology.mem_twoCocycle_iff (R := R)
    (L := CompatibleLieAlgebra.SecondLie L)
    (M := TrivialLieModule R (CompatibleLieAlgebra.SecondLie L) V) ω.cocycle₂.val).mp
    ω.cocycle₂.property
  have hxyz := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h ⟨x⟩) ⟨y⟩) ⟨z⟩
  simp only [LieModule.Cohomology.d₂₃_apply, LinearMap.zero_apply] at hxyz
  change (0 : V) - 0 + 0 - ω.val₂ ⁅x, y⁆₂ z + ω.val₂ ⁅x, z⁆₂ y - ω.val₂ ⁅y, z⁆₂ x = 0 at hxyz
  simp only [zero_sub, sub_self, zero_add] at hxyz
  rw [CompatibleLieAlgebra.bracket₂_skew x z, ω.val₂_neg_left] at hxyz
  calc
    ω.val₂ ⁅x, y⁆₂ z + ω.val₂ ⁅z, x⁆₂ y + ω.val₂ ⁅y, z⁆₂ x
      = -(-ω.val₂ ⁅x, y⁆₂ z + -ω.val₂ ⁅z, x⁆₂ y - ω.val₂ ⁅y, z⁆₂ x) := by abel
    _ = -0 := congr_arg Neg.neg hxyz
    _ = 0 := neg_zero

theorem mixed_cocycle (ω : CompatibleTwoCocycle R L V) (x y z : L) :
    ω.val₁ ⁅x, y⁆₂ z + ω.val₁ ⁅z, x⁆₂ y + ω.val₁ ⁅y, z⁆₂ x +
    ω.val₂ ⁅x, y⁆₁ z + ω.val₂ ⁅z, x⁆₁ y + ω.val₂ ⁅y, z⁆₁ x = 0 :=
  ω.mixed_cocycle' x y z

/-- Construct a `CompatibleTwoCocycle` from two alternating `R`-bilinear maps satisfying the
three `2`-cocycle identities. -/
@[expose] def ofBilin (b₁ b₂ : L →ₗ[R] L →ₗ[R] V)
    (hself₁ : ∀ x, b₁ x x = 0) (hself₂ : ∀ x, b₂ x x = 0)
    (hc₁ : ∀ x y z, b₁ ⁅x, y⁆₁ z + b₁ ⁅z, x⁆₁ y + b₁ ⁅y, z⁆₁ x = 0)
    (hc₂ : ∀ x y z, b₂ ⁅x, y⁆₂ z + b₂ ⁅z, x⁆₂ y + b₂ ⁅y, z⁆₂ x = 0)
    (hmix : ∀ x y z,
      b₁ ⁅x, y⁆₂ z + b₁ ⁅z, x⁆₂ y + b₁ ⁅y, z⁆₂ x +
      b₂ ⁅x, y⁆₁ z + b₂ ⁅z, x⁆₁ y + b₂ ⁅y, z⁆₁ x = 0) :
    CompatibleTwoCocycle R L V :=
  let c₁ : LieModule.Cohomology.twoCochain R (CompatibleLieAlgebra.FirstLie L)
      (TrivialLieModule R (CompatibleLieAlgebra.FirstLie L) V) :=
    { val :=
        { toFun := fun x ↦
            { toFun := fun y ↦ b₁ x.val y.val
              map_add' := fun y z ↦ map_add (b₁ x.val) _ _
              map_smul' := fun r y ↦ map_smul (b₁ x.val) r _ }
          map_add' := fun x y ↦ by
            ext z; exact LinearMap.congr_fun (map_add b₁ x.val y.val) z.val
          map_smul' := fun r x ↦ by
            ext z; exact LinearMap.congr_fun (map_smul b₁ r x.val) z.val }
      property := fun x ↦ hself₁ x.val }
  let c₂ : LieModule.Cohomology.twoCochain R (CompatibleLieAlgebra.SecondLie L)
      (TrivialLieModule R (CompatibleLieAlgebra.SecondLie L) V) :=
    { val :=
        { toFun := fun x ↦
            { toFun := fun y ↦ b₂ x.val y.val
              map_add' := fun y z ↦ map_add (b₂ x.val) _ _
              map_smul' := fun r y ↦ map_smul (b₂ x.val) r _ }
          map_add' := fun x y ↦ by
            ext z; exact LinearMap.congr_fun (map_add b₂ x.val y.val) z.val
          map_smul' := fun r x ↦ by
            ext z; exact LinearMap.congr_fun (map_smul b₂ r x.val) z.val }
      property := fun x ↦ hself₂ x.val }
  { cocycle₁ := ⟨c₁, (LieModule.Cohomology.mem_twoCocycle_iff (R := R)
      (L := CompatibleLieAlgebra.FirstLie L)
      (M := TrivialLieModule R (CompatibleLieAlgebra.FirstLie L) V) c₁).mpr (by
        ext x y z
        simp only [LieModule.Cohomology.d₂₃_apply, LinearMap.zero_apply]
        change (0 : V) - 0 + 0 - b₁ ⁅x.val, y.val⁆₁ z.val + b₁ ⁅x.val, z.val⁆₁ y.val -
          b₁ ⁅y.val, z.val⁆₁ x.val = (0 : V)
        simp only [zero_sub, sub_self, zero_add]
        have hskew : b₁ ⁅x.val, z.val⁆₁ y.val = -b₁ ⁅z.val, x.val⁆₁ y.val := by
          rw [CompatibleLieAlgebra.bracket₁_skew x.val z.val, map_neg, LinearMap.neg_apply]
        rw [hskew]
        calc
          -b₁ ⁅x.val, y.val⁆₁ z.val + -b₁ ⁅z.val, x.val⁆₁ y.val - b₁ ⁅y.val, z.val⁆₁ x.val
            = -(b₁ ⁅x.val, y.val⁆₁ z.val + b₁ ⁅z.val, x.val⁆₁ y.val +
                b₁ ⁅y.val, z.val⁆₁ x.val) := by abel
          _ = -0 := congr_arg Neg.neg (hc₁ x.val y.val z.val)
          _ = 0 := neg_zero)⟩
    cocycle₂ := ⟨c₂, (LieModule.Cohomology.mem_twoCocycle_iff (R := R)
      (L := CompatibleLieAlgebra.SecondLie L)
      (M := TrivialLieModule R (CompatibleLieAlgebra.SecondLie L) V) c₂).mpr (by
        ext x y z
        simp only [LieModule.Cohomology.d₂₃_apply, LinearMap.zero_apply]
        change (0 : V) - 0 + 0 - b₂ ⁅x.val, y.val⁆₂ z.val + b₂ ⁅x.val, z.val⁆₂ y.val -
          b₂ ⁅y.val, z.val⁆₂ x.val = (0 : V)
        simp only [zero_sub, sub_self, zero_add]
        have hskew : b₂ ⁅x.val, z.val⁆₂ y.val = -b₂ ⁅z.val, x.val⁆₂ y.val := by
          rw [CompatibleLieAlgebra.bracket₂_skew x.val z.val, map_neg, LinearMap.neg_apply]
        rw [hskew]
        calc
          -b₂ ⁅x.val, y.val⁆₂ z.val + -b₂ ⁅z.val, x.val⁆₂ y.val - b₂ ⁅y.val, z.val⁆₂ x.val
            = -(b₂ ⁅x.val, y.val⁆₂ z.val + b₂ ⁅z.val, x.val⁆₂ y.val +
                b₂ ⁅y.val, z.val⁆₂ x.val) := by abel
          _ = -0 := congr_arg Neg.neg (hc₂ x.val y.val z.val)
          _ = 0 := neg_zero)⟩
    mixed_cocycle' := hmix }

@[simp]
theorem ofBilin_val₁ (b₁ b₂ : L →ₗ[R] L →ₗ[R] V)
    (hself₁ : ∀ x, b₁ x x = 0) (hself₂ : ∀ x, b₂ x x = 0)
    (hc₁ : ∀ x y z, b₁ ⁅x, y⁆₁ z + b₁ ⁅z, x⁆₁ y + b₁ ⁅y, z⁆₁ x = 0)
    (hc₂ : ∀ x y z, b₂ ⁅x, y⁆₂ z + b₂ ⁅z, x⁆₂ y + b₂ ⁅y, z⁆₂ x = 0)
    (hmix : ∀ x y z,
      b₁ ⁅x, y⁆₂ z + b₁ ⁅z, x⁆₂ y + b₁ ⁅y, z⁆₂ x +
      b₂ ⁅x, y⁆₁ z + b₂ ⁅z, x⁆₁ y + b₂ ⁅y, z⁆₁ x = 0) (x y : L) :
    (ofBilin b₁ b₂ hself₁ hself₂ hc₁ hc₂ hmix).val₁ x y = b₁ x y := rfl

@[simp]
theorem ofBilin_val₂ (b₁ b₂ : L →ₗ[R] L →ₗ[R] V)
    (hself₁ : ∀ x, b₁ x x = 0) (hself₂ : ∀ x, b₂ x x = 0)
    (hc₁ : ∀ x y z, b₁ ⁅x, y⁆₁ z + b₁ ⁅z, x⁆₁ y + b₁ ⁅y, z⁆₁ x = 0)
    (hc₂ : ∀ x y z, b₂ ⁅x, y⁆₂ z + b₂ ⁅z, x⁆₂ y + b₂ ⁅y, z⁆₂ x = 0)
    (hmix : ∀ x y z,
      b₁ ⁅x, y⁆₂ z + b₁ ⁅z, x⁆₂ y + b₁ ⁅y, z⁆₂ x +
      b₂ ⁅x, y⁆₁ z + b₂ ⁅z, x⁆₁ y + b₂ ⁅y, z⁆₁ x = 0) (x y : L) :
    (ofBilin b₁ b₂ hself₁ hself₂ hc₁ hc₂ hmix).val₂ x y = b₂ x y := rfl

@[ext]
theorem ext_val {ω θ : CompatibleTwoCocycle R L V}
    (h₁ : ∀ x y, ω.val₁ x y = θ.val₁ x y) (h₂ : ∀ x y, ω.val₂ x y = θ.val₂ x y) : ω = θ := by
  ext ⟨x⟩ ⟨y⟩
  · exact h₁ x y
  · exact h₂ x y

instance : Zero (CompatibleTwoCocycle R L V) where
  zero :=
    { cocycle₁ := 0
      cocycle₂ := 0
      mixed_cocycle' := fun _ _ _ ↦ by
        change (0 : V) + 0 + 0 + 0 + 0 + 0 = 0
        simp }

instance : Add (CompatibleTwoCocycle R L V) where
  add ω θ :=
    { cocycle₁ := ω.cocycle₁ + θ.cocycle₁
      cocycle₂ := ω.cocycle₂ + θ.cocycle₂
      mixed_cocycle' := fun x y z ↦ by
        change (ω.val₁ ⁅x, y⁆₂ z + θ.val₁ ⁅x, y⁆₂ z) +
          (ω.val₁ ⁅z, x⁆₂ y + θ.val₁ ⁅z, x⁆₂ y) +
          (ω.val₁ ⁅y, z⁆₂ x + θ.val₁ ⁅y, z⁆₂ x) +
          (ω.val₂ ⁅x, y⁆₁ z + θ.val₂ ⁅x, y⁆₁ z) +
          (ω.val₂ ⁅z, x⁆₁ y + θ.val₂ ⁅z, x⁆₁ y) +
          (ω.val₂ ⁅y, z⁆₁ x + θ.val₂ ⁅y, z⁆₁ x) = 0
        calc
          _ = (ω.val₁ ⁅x, y⁆₂ z + ω.val₁ ⁅z, x⁆₂ y + ω.val₁ ⁅y, z⁆₂ x +
                ω.val₂ ⁅x, y⁆₁ z + ω.val₂ ⁅z, x⁆₁ y + ω.val₂ ⁅y, z⁆₁ x) +
              (θ.val₁ ⁅x, y⁆₂ z + θ.val₁ ⁅z, x⁆₂ y + θ.val₁ ⁅y, z⁆₂ x +
                θ.val₂ ⁅x, y⁆₁ z + θ.val₂ ⁅z, x⁆₁ y + θ.val₂ ⁅y, z⁆₁ x) := by abel
          _ = 0 := by rw [ω.mixed_cocycle, θ.mixed_cocycle, add_zero] }

instance : Neg (CompatibleTwoCocycle R L V) where
  neg a :=
    { cocycle₁ := -a.cocycle₁
      cocycle₂ := -a.cocycle₂
      mixed_cocycle' := fun x y z ↦ by
        change -a.val₁ ⁅x, y⁆₂ z + -a.val₁ ⁅z, x⁆₂ y + -a.val₁ ⁅y, z⁆₂ x +
          -a.val₂ ⁅x, y⁆₁ z + -a.val₂ ⁅z, x⁆₁ y + -a.val₂ ⁅y, z⁆₁ x = 0
        have hm := congr_arg Neg.neg (a.mixed_cocycle x y z)
        have hneg : -(a.val₁ ⁅x, y⁆₂ z + a.val₁ ⁅z, x⁆₂ y + a.val₁ ⁅y, z⁆₂ x +
            a.val₂ ⁅x, y⁆₁ z + a.val₂ ⁅z, x⁆₁ y + a.val₂ ⁅y, z⁆₁ x) = 0 := by
          simpa using hm
        calc
          _ = -(a.val₁ ⁅x, y⁆₂ z + a.val₁ ⁅z, x⁆₂ y + a.val₁ ⁅y, z⁆₂ x +
                a.val₂ ⁅x, y⁆₁ z + a.val₂ ⁅z, x⁆₁ y + a.val₂ ⁅y, z⁆₁ x) := by abel
          _ = 0 := hneg }

instance : Sub (CompatibleTwoCocycle R L V) where
  sub ω θ := ω + -θ

@[simp]
theorem val₁_zero (x y : L) : (0 : CompatibleTwoCocycle R L V).val₁ x y = 0 := rfl

@[simp]
theorem val₂_zero (x y : L) : (0 : CompatibleTwoCocycle R L V).val₂ x y = 0 := rfl

@[simp]
theorem val₁_add (ω θ : CompatibleTwoCocycle R L V) (x y : L) :
    (ω + θ).val₁ x y = ω.val₁ x y + θ.val₁ x y := rfl

@[simp]
theorem val₂_add (ω θ : CompatibleTwoCocycle R L V) (x y : L) :
    (ω + θ).val₂ x y = ω.val₂ x y + θ.val₂ x y := rfl

@[simp]
theorem val₁_neg (ω : CompatibleTwoCocycle R L V) (x y : L) :
    (-ω).val₁ x y = -ω.val₁ x y := rfl

@[simp]
theorem val₂_neg (ω : CompatibleTwoCocycle R L V) (x y : L) :
    (-ω).val₂ x y = -ω.val₂ x y := rfl

@[simp]
theorem val₁_sub (ω θ : CompatibleTwoCocycle R L V) (x y : L) :
    (ω - θ).val₁ x y = ω.val₁ x y - θ.val₁ x y :=
  (sub_eq_add_neg _ _).symm

@[simp]
theorem val₂_sub (ω θ : CompatibleTwoCocycle R L V) (x y : L) :
    (ω - θ).val₂ x y = ω.val₂ x y - θ.val₂ x y :=
  (sub_eq_add_neg _ _).symm

instance : AddCommGroup (CompatibleTwoCocycle R L V) where
  add_assoc a b c := by ext x y <;> simp [add_assoc]
  zero_add a := by ext x y <;> simp
  add_zero a := by ext x y <;> simp
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec nsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by ext x y <;> simp
  add_comm a b := by ext x y <;> simp [add_comm]
  sub_eq_add_neg _ _ := rfl

instance : SMul R (CompatibleTwoCocycle R L V) where
  smul r a :=
    { cocycle₁ := r • a.cocycle₁
      cocycle₂ := r • a.cocycle₂
      mixed_cocycle' := fun x y z ↦ by
        change r • a.val₁ ⁅x, y⁆₂ z + r • a.val₁ ⁅z, x⁆₂ y + r • a.val₁ ⁅y, z⁆₂ x +
          r • a.val₂ ⁅x, y⁆₁ z + r • a.val₂ ⁅z, x⁆₁ y + r • a.val₂ ⁅y, z⁆₁ x = 0
        have hm := congr_arg (r • ·) (a.mixed_cocycle x y z)
        simpa [smul_add] using hm }

@[simp]
theorem val₁_smul (r : R) (ω : CompatibleTwoCocycle R L V) (x y : L) :
    (r • ω).val₁ x y = r • ω.val₁ x y := rfl

@[simp]
theorem val₂_smul (r : R) (ω : CompatibleTwoCocycle R L V) (x y : L) :
    (r • ω).val₂ x y = r • ω.val₂ x y := rfl

instance : Module R (CompatibleTwoCocycle R L V) where
  one_smul a := by ext x y <;> simp
  mul_smul r s a := by ext x y <;> simp [mul_smul]
  smul_zero r := by ext x y <;> simp
  smul_add r a b := by ext x y <;> simp [smul_add]
  add_smul r s a := by ext x y <;> simp [add_smul]
  zero_smul a := by ext x y <;> simp

end CompatibleTwoCocycle

/-- The compatible `2`-coboundary map sending a linear map `φ : L →ₗ[R] V` to the `2`-cocycle
`((x, y) ↦ φ ⁅x, y⁆₁, (x, y) ↦ φ ⁅x, y⁆₂)`. -/
def d₁₂Compatible : (L →ₗ[R] V) →ₗ[R] CompatibleTwoCocycle R L V where
  toFun φ := CompatibleTwoCocycle.ofBilin
    { toFun := fun x ↦
        { toFun := fun y ↦ φ ⁅x, y⁆₁
          map_add' := fun y z ↦ by simp [map_add]
          map_smul' := fun r y ↦ by
            rw [CompatibleLieAlgebra.bracket₁_smul, map_smul, RingHom.id_apply] }
      map_add' := fun x y ↦ by ext z; simp [map_add]
      map_smul' := fun r x ↦ by
        ext z; simp [CompatibleLieAlgebra.smul_bracket₁] }
    { toFun := fun x ↦
        { toFun := fun y ↦ φ ⁅x, y⁆₂
          map_add' := fun y z ↦ by simp [map_add]
          map_smul' := fun r y ↦ by
            rw [CompatibleLieAlgebra.bracket₂_smul, map_smul, RingHom.id_apply] }
      map_add' := fun x y ↦ by ext z; simp [map_add]
      map_smul' := fun r x ↦ by
        ext z; simp [CompatibleLieAlgebra.smul_bracket₂] }
    (fun x ↦ by simp)
    (fun x ↦ by simp)
    (fun x y z ↦ by
      dsimp
      have hj := CompatibleLieAlgebra.jacobi₁ x y z
      have hsum : (⁅⁅x, y⁆₁, z⁆₁ : L) + ⁅⁅z, x⁆₁, y⁆₁ + ⁅⁅y, z⁆₁, x⁆₁ = 0 := by
        calc
          _ = (⁅⁅x, y⁆₁, z⁆₁ : L) + ⁅⁅y, z⁆₁, x⁆₁ + ⁅⁅z, x⁆₁, y⁆₁ := by abel
          _ = 0 := hj
      rw [← map_add, ← map_add, hsum, map_zero])
    (fun x y z ↦ by
      dsimp
      have hj := CompatibleLieAlgebra.jacobi₂ x y z
      have hsum : (⁅⁅x, y⁆₂, z⁆₂ : L) + ⁅⁅z, x⁆₂, y⁆₂ + ⁅⁅y, z⁆₂, x⁆₂ = 0 := by
        calc
          _ = (⁅⁅x, y⁆₂, z⁆₂ : L) + ⁅⁅y, z⁆₂, x⁆₂ + ⁅⁅z, x⁆₂, y⁆₂ := by abel
          _ = 0 := hj
      rw [← map_add, ← map_add, hsum, map_zero])
    (fun x y z ↦ by
      dsimp
      have hm := CompatibleLieRing.mixed_jacobi x y z
      have hsum : (⁅⁅x, y⁆₂, z⁆₁ : L) + ⁅⁅z, x⁆₂, y⁆₁ + ⁅⁅y, z⁆₂, x⁆₁ +
          ⁅⁅x, y⁆₁, z⁆₂ + ⁅⁅z, x⁆₁, y⁆₂ + ⁅⁅y, z⁆₁, x⁆₂ = 0 := by
        calc
          _ = (⁅⁅x, y⁆₁, z⁆₂ : L) + ⁅⁅y, z⁆₁, x⁆₂ + ⁅⁅z, x⁆₁, y⁆₂ +
                ⁅⁅x, y⁆₂, z⁆₁ + ⁅⁅y, z⁆₂, x⁆₁ + ⁅⁅z, x⁆₂, y⁆₁ := by abel
          _ = 0 := hm
      rw [← map_add, ← map_add, ← map_add, ← map_add, ← map_add, hsum, map_zero])
  map_add' φ ψ := by ext x y <;> simp
  map_smul' r φ := by ext x y <;> simp

@[simp]
theorem d₁₂Compatible_val₁ (φ : L →ₗ[R] V) (x y : L) :
    (d₁₂Compatible R L V φ).val₁ x y = φ ⁅x, y⁆₁ := by
  simp [d₁₂Compatible]

@[simp]
theorem d₁₂Compatible_val₂ (φ : L →ₗ[R] V) (x y : L) :
    (d₁₂Compatible R L V φ).val₂ x y = φ ⁅x, y⁆₂ := by
  simp [d₁₂Compatible]

/-- The submodule `B²(L, V)` of trivial-coefficient compatible `2`-coboundaries. -/
def CompatibleTwoCoboundary : Submodule R (CompatibleTwoCocycle R L V) :=
  LinearMap.range (d₁₂Compatible R L V)

/-- Trivial-coefficient second compatible Lie cohomology `H²(L, V) = Z²(L, V) / B²(L, V)`. -/
abbrev CompatibleSecondCohomology : Type _ :=
  CompatibleTwoCocycle R L V ⧸ CompatibleTwoCoboundary R L V

/-- Canonical quotient projection `Z²(L, V) →ₗ[R] H²(L, V)`. -/
def secondCohomologyMk : CompatibleTwoCocycle R L V →ₗ[R] CompatibleSecondCohomology R L V :=
  (CompatibleTwoCoboundary R L V).mkQ

theorem secondCohomologyMk_surjective : Function.Surjective (secondCohomologyMk R L V) :=
  Submodule.mkQ_surjective _

@[simp]
theorem secondCohomologyMk_d₁₂Compatible (φ : L →ₗ[R] V) :
    secondCohomologyMk R L V (d₁₂Compatible R L V φ) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨φ, rfl⟩

theorem secondCohomologyMk_eq_iff {ω θ : CompatibleTwoCocycle R L V} :
    secondCohomologyMk R L V ω = secondCohomologyMk R L V θ ↔
      ∃ φ : L →ₗ[R] V, d₁₂Compatible R L V φ = ω - θ :=
  Submodule.Quotient.eq _

@[simp]
theorem mem_compatibleTwoCoboundary_iff {ω : CompatibleTwoCocycle R L V} :
    ω ∈ CompatibleTwoCoboundary R L V ↔ ∃ φ : L →ₗ[R] V, d₁₂Compatible R L V φ = ω :=
  Iff.rfl

theorem secondCohomologyMk_apply (ω : CompatibleTwoCocycle R L V) :
    secondCohomologyMk R L V ω = Submodule.Quotient.mk ω := by
  simp [secondCohomologyMk]

end SecondCohomology

section CentralExtensions

variable (R : Type u) (L : Type v) (V : Type w) [CommRing R]
  [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
  [AddCommGroup V] [Module R V]

/-- Central extension `L_ω` of `L` by `V` determined by a `2`-cocycle
`ω : CompatibleTwoCocycle R L V`, carried on `L × V`. -/
@[ext]
structure CompatibleCentralExtension (_ω : CompatibleTwoCocycle R L V) where
  /-- Base component in `L`. -/
  base : L
  /-- Central fiber component in `V`. -/
  fiber : V

namespace CompatibleCentralExtension

variable {R L V} (ω : CompatibleTwoCocycle R L V)

instance : AddCommGroup (CompatibleCentralExtension R L V ω) where
  add p q := ⟨p.base + q.base, p.fiber + q.fiber⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero := ⟨0, 0⟩
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul n a := ⟨n • a.base, n • a.fiber⟩
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  neg a := ⟨-a.base, -a.fiber⟩
  zsmul n a := ⟨n • a.base, n • a.fiber⟩
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _

instance : Module R (CompatibleCentralExtension R L V ω) where
  smul r a := ⟨r • a.base, r • a.fiber⟩
  one_smul a := by ext <;> exact one_smul _ _
  mul_smul r s a := by ext <;> exact mul_smul _ _ _
  smul_zero r := by ext <;> exact smul_zero _
  smul_add r a b := by ext <;> exact smul_add _ _ _
  add_smul r s a := by ext <;> exact add_smul _ _ _
  zero_smul a := by ext <;> exact zero_smul _ _

@[simp] theorem zero_base : (0 : CompatibleCentralExtension R L V ω).base = 0 := rfl

@[simp] theorem zero_fiber : (0 : CompatibleCentralExtension R L V ω).fiber = 0 := rfl

@[simp] theorem add_base (p q : CompatibleCentralExtension R L V ω) :
    (p + q).base = p.base + q.base := rfl

@[simp] theorem add_fiber (p q : CompatibleCentralExtension R L V ω) :
    (p + q).fiber = p.fiber + q.fiber := rfl

@[simp] theorem neg_base (p : CompatibleCentralExtension R L V ω) :
    (-p).base = -p.base := rfl

@[simp] theorem neg_fiber (p : CompatibleCentralExtension R L V ω) :
    (-p).fiber = -p.fiber := rfl

@[simp] theorem sub_base (p q : CompatibleCentralExtension R L V ω) :
    (p - q).base = p.base - q.base := by simp [sub_eq_add_neg]

@[simp] theorem sub_fiber (p q : CompatibleCentralExtension R L V ω) :
    (p - q).fiber = p.fiber - q.fiber := by simp [sub_eq_add_neg]

@[simp] theorem smul_base (r : R) (p : CompatibleCentralExtension R L V ω) :
    (r • p).base = r • p.base := rfl

@[simp] theorem smul_fiber (r : R) (p : CompatibleCentralExtension R L V ω) :
    (r • p).fiber = r • p.fiber := rfl

instance instCompatibleLieRing :
    CompatibleLieRing (CompatibleCentralExtension R L V ω) where
  bracket₁ :=
    { toFun := fun p ↦
        { toFun := fun q ↦ ⟨⁅p.base, q.base⁆₁, ω.val₁ p.base q.base⟩
          map_add' := fun q₁ q₂ ↦ by ext <;> simp
          map_zero' := by ext <;> simp }
      map_add' := fun p₁ p₂ ↦ by ext q <;> simp
      map_zero' := by ext q <;> simp }
  bracket₂ :=
    { toFun := fun p ↦
        { toFun := fun q ↦ ⟨⁅p.base, q.base⁆₂, ω.val₂ p.base q.base⟩
          map_add' := fun q₁ q₂ ↦ by ext <;> simp
          map_zero' := by ext <;> simp }
      map_add' := fun p₁ p₂ ↦ by ext q <;> simp
      map_zero' := by ext q <;> simp }
  bracket₁_self p := by ext <;> simp
  leibniz₁ p q r := by
    ext
    · exact CompatibleLieRing.leibniz₁ p.base q.base r.base
    · change ω.val₁ p.base ⁅q.base, r.base⁆₁ =
        ω.val₁ ⁅p.base, q.base⁆₁ r.base + ω.val₁ q.base ⁅p.base, r.base⁆₁
      have h := ω.cocycle₁_id p.base q.base r.base
      have h1 : ω.val₁ p.base ⁅q.base, r.base⁆₁ = -ω.val₁ ⁅q.base, r.base⁆₁ p.base :=
        ω.val₁_skew _ _
      have h2 : ω.val₁ q.base ⁅p.base, r.base⁆₁ = ω.val₁ ⁅r.base, p.base⁆₁ q.base := by
        rw [CompatibleLieAlgebra.bracket₁_skew p.base r.base,
          ω.val₁_neg_right, ω.val₁_skew q.base ⁅r.base, p.base⁆₁, neg_neg]
      rw [h1, h2]
      calc
        -ω.val₁ ⁅q.base, r.base⁆₁ p.base
          = -ω.val₁ ⁅q.base, r.base⁆₁ p.base +
              (ω.val₁ ⁅p.base, q.base⁆₁ r.base + ω.val₁ ⁅r.base, p.base⁆₁ q.base +
                ω.val₁ ⁅q.base, r.base⁆₁ p.base) := by rw [h, add_zero]
        _ = ω.val₁ ⁅p.base, q.base⁆₁ r.base + ω.val₁ ⁅r.base, p.base⁆₁ q.base := by abel
  bracket₂_self p := by ext <;> simp
  leibniz₂ p q r := by
    ext
    · exact CompatibleLieRing.leibniz₂ p.base q.base r.base
    · change ω.val₂ p.base ⁅q.base, r.base⁆₂ =
        ω.val₂ ⁅p.base, q.base⁆₂ r.base + ω.val₂ q.base ⁅p.base, r.base⁆₂
      have h := ω.cocycle₂_id p.base q.base r.base
      have h1 : ω.val₂ p.base ⁅q.base, r.base⁆₂ = -ω.val₂ ⁅q.base, r.base⁆₂ p.base :=
        ω.val₂_skew _ _
      have h2 : ω.val₂ q.base ⁅p.base, r.base⁆₂ = ω.val₂ ⁅r.base, p.base⁆₂ q.base := by
        rw [CompatibleLieAlgebra.bracket₂_skew p.base r.base,
          ω.val₂_neg_right, ω.val₂_skew q.base ⁅r.base, p.base⁆₂, neg_neg]
      rw [h1, h2]
      calc
        -ω.val₂ ⁅q.base, r.base⁆₂ p.base
          = -ω.val₂ ⁅q.base, r.base⁆₂ p.base +
              (ω.val₂ ⁅p.base, q.base⁆₂ r.base + ω.val₂ ⁅r.base, p.base⁆₂ q.base +
                ω.val₂ ⁅q.base, r.base⁆₂ p.base) := by rw [h, add_zero]
        _ = ω.val₂ ⁅p.base, q.base⁆₂ r.base + ω.val₂ ⁅r.base, p.base⁆₂ q.base := by abel
  mixed_jacobi p q r := by
    ext
    · exact CompatibleLieRing.mixed_jacobi p.base q.base r.base
    · change ω.val₂ ⁅p.base, q.base⁆₁ r.base + ω.val₂ ⁅q.base, r.base⁆₁ p.base +
        ω.val₂ ⁅r.base, p.base⁆₁ q.base + ω.val₁ ⁅p.base, q.base⁆₂ r.base +
        ω.val₁ ⁅q.base, r.base⁆₂ p.base + ω.val₁ ⁅r.base, p.base⁆₂ q.base = 0
      calc
        _ = ω.val₁ ⁅p.base, q.base⁆₂ r.base + ω.val₁ ⁅r.base, p.base⁆₂ q.base +
              ω.val₁ ⁅q.base, r.base⁆₂ p.base + ω.val₂ ⁅p.base, q.base⁆₁ r.base +
              ω.val₂ ⁅r.base, p.base⁆₁ q.base + ω.val₂ ⁅q.base, r.base⁆₁ p.base := by abel
        _ = 0 := ω.mixed_cocycle p.base q.base r.base

instance instCompatibleLieAlgebra :
    CompatibleLieAlgebra R (CompatibleCentralExtension R L V ω) where
  lie₁_smul r p q := by
    ext
    · exact CompatibleLieAlgebra.bracket₁_smul r p.base q.base
    · exact ω.val₁_smul_right r p.base q.base
  lie₂_smul r p q := by
    ext
    · exact CompatibleLieAlgebra.bracket₂_smul r p.base q.base
    · exact ω.val₂_smul_right r p.base q.base

@[simp]
theorem bracket₁_apply (p q : CompatibleCentralExtension R L V ω) :
    (⁅p, q⁆₁ : CompatibleCentralExtension R L V ω) = ⟨⁅p.base, q.base⁆₁, ω.val₁ p.base q.base⟩ :=
  rfl

@[simp]
theorem bracket₂_apply (p q : CompatibleCentralExtension R L V ω) :
    (⁅p, q⁆₂ : CompatibleCentralExtension R L V ω) = ⟨⁅p.base, q.base⁆₂, ω.val₂ p.base q.base⟩ :=
  rfl

/-- Canonical projection `L_ω → L`. -/
def proj : CompatibleLieHom R (CompatibleCentralExtension R L V ω) L where
  toLinearMap :=
    { toFun := fun p ↦ p.base
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_bracket₁' _ _ := rfl
  map_bracket₂' _ _ := rfl

@[simp]
theorem proj_apply (p : CompatibleCentralExtension R L V ω) : proj ω p = p.base := by
  dsimp only [proj]; rfl

/-- Linear equivalence identifying `L_ω` with `L × V`. -/
def linearEquiv : CompatibleCentralExtension R L V ω ≃ₗ[R] L × V where
  toFun p := (p.base, p.fiber)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end CompatibleCentralExtension

variable {R L V}

/-- The annihilator `ann(ω)` of a compatible `2`-cocycle `ω`. -/
def CompatibleTwoCocycle.annihilator (ω : CompatibleTwoCocycle R L V) : Submodule R L where
  carrier := {x : L | (∀ y : L, ω.val₁ x y = 0) ∧ (∀ y : L, ω.val₂ x y = 0)}
  add_mem' := fun {a b} ha hb ↦
    ⟨fun y ↦ by simp [ha.1 y, hb.1 y], fun y ↦ by simp [ha.2 y, hb.2 y]⟩
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  smul_mem' := fun r {a} ha ↦
    ⟨fun y ↦ by simp [ha.1 y], fun y ↦ by simp [ha.2 y]⟩

@[simp]
theorem CompatibleTwoCocycle.mem_annihilator_iff (ω : CompatibleTwoCocycle R L V) {x : L} :
    x ∈ ω.annihilator ↔ (∀ y : L, ω.val₁ x y = 0) ∧ (∀ y : L, ω.val₂ x y = 0) :=
  Iff.rfl

theorem mem_center_compatibleCentralExtension (ω : CompatibleTwoCocycle R L V)
    (p : CompatibleCentralExtension R L V ω) :
    p ∈ (CompatibleLieAlgebra.center R (CompatibleCentralExtension R L V ω)).toSubmodule ↔
      p.base ∈ (CompatibleLieAlgebra.center R L).toSubmodule ⊓ ω.annihilator := by
  simp only [CompatibleLieAlgebra.mem_center_iff, CompatibleCentralExtension.bracket₁_apply,
    CompatibleCentralExtension.bracket₂_apply, CompatibleCentralExtension.ext_iff,
    CompatibleCentralExtension.zero_base, CompatibleCentralExtension.zero_fiber,
    Submodule.mem_inf, CompatibleTwoCocycle.mem_annihilator_iff, forall_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨fun y ↦ h1 ⟨y, 0⟩, fun y ↦ h3 ⟨y, 0⟩⟩, ⟨fun y ↦ h2 ⟨y, 0⟩, fun y ↦ h4 ⟨y, 0⟩⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨fun x ↦ h1 x.base, fun x ↦ h3 x.base⟩, ⟨fun x ↦ h2 x.base, fun x ↦ h4 x.base⟩⟩

/-- A `2`-cocycle `ω` is admissible if `Z(L) ∩ ann(ω) = 0`, equivalently if `L_ω` is a full
central extension (`Z(L_ω) = 0 × V`). -/
def CompatibleTwoCocycle.IsAdmissible (ω : CompatibleTwoCocycle R L V) : Prop :=
  (CompatibleLieAlgebra.center R L).toSubmodule ⊓ ω.annihilator = ⊥

theorem isAdmissible_iff_center_eq_ker (ω : CompatibleTwoCocycle R L V) :
    ω.IsAdmissible ↔
      ∀ p : CompatibleCentralExtension R L V ω,
        p ∈ (CompatibleLieAlgebra.center R (CompatibleCentralExtension R L V ω)).toSubmodule ↔
          p.base = 0 := by
  rw [CompatibleTwoCocycle.IsAdmissible]
  constructor
  · intro h p
    rw [mem_center_compatibleCentralExtension, h, Submodule.mem_bot]
  · intro h
    ext x
    have hx := h ⟨x, 0⟩
    rw [mem_center_compatibleCentralExtension] at hx
    exact hx

end CentralExtensions

section FullCentralExtensions

/-- Over a field `K`, any compatible Lie algebra `L` is isomorphic to a full central extension
`(L / Z(L))_ω` for an admissible `2`-cocycle `ω ∈ Z²(L / Z(L), Z(L))`. -/
theorem exists_centralExtension_of_quotientCenter {K : Type u} {L : Type v} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L] :
    ∃ (ω : CompatibleTwoCocycle K
      (L ⧸ (CompatibleLieAlgebra.center K L).toSubmodule)
      (CompatibleLieAlgebra.center K L).toSubmodule),
      ω.IsAdmissible ∧
      Nonempty (CompatibleLieEquiv K
        (CompatibleCentralExtension K
          (L ⧸ (CompatibleLieAlgebra.center K L).toSubmodule)
          (CompatibleLieAlgebra.center K L).toSubmodule ω) L) := by
  let Z := (CompatibleLieAlgebra.center K L).toSubmodule
  obtain ⟨H', hcompl⟩ := Submodule.exists_isCompl Z
  let qEquiv : H' ≃ₗ[K] (L ⧸ Z) := LinearEquiv.ofBijective (Z.mkQ.comp H'.subtype)
    ⟨fun x y hxy ↦ by
      have hsub : (x.val - y.val) ∈ Z := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
        exact sub_eq_zero.mpr hxy
      have hmem : (x.val - y.val) ∈ Z ⊓ H' := ⟨hsub, H'.sub_mem x.property y.property⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
      exact Subtype.ext hmem,
     fun q ↦ by
      induction q using Submodule.Quotient.induction_on with
      | H w =>
        have hw : w ∈ Z ⊔ H' := by rw [hcompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hw with ⟨z, hz, y, hy, rfl⟩
        refine ⟨⟨y, hy⟩, ?_⟩
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero Z).mpr hz, zero_add]⟩
  let sec : (L ⧸ Z) →ₗ[K] L :=
    H'.subtype.comp qEquiv.symm.toLinearMap
  have hsec : ∀ q : L ⧸ Z, Submodule.Quotient.mk (sec q) = q := by
    intro q
    change (Z.mkQ.comp H'.subtype) (qEquiv.symm q) = q
    exact qEquiv.apply_symm_apply q
  have hmem₁ : ∀ x y : L ⧸ Z, ⁅sec x, sec y⁆₁ - sec ⁅x, y⁆₁ ∈ Z := by
    intro x y
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hsec]
    have hbr : (Submodule.Quotient.mk ⁅sec x, sec y⁆₁ : L ⧸ Z) =
        ⁅Submodule.Quotient.mk (sec x), Submodule.Quotient.mk (sec y)⁆₁ :=
      (CompatibleLieIdeal.Quotient.mkQ (CompatibleLieAlgebra.center K L)).map_bracket₁
        (sec x) (sec y)
    rw [hbr, hsec, hsec, sub_self]
  have hmem₂ : ∀ x y : L ⧸ Z, ⁅sec x, sec y⁆₂ - sec ⁅x, y⁆₂ ∈ Z := by
    intro x y
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hsec]
    have hbr : (Submodule.Quotient.mk ⁅sec x, sec y⁆₂ : L ⧸ Z) =
        ⁅Submodule.Quotient.mk (sec x), Submodule.Quotient.mk (sec y)⁆₂ :=
      (CompatibleLieIdeal.Quotient.mkQ (CompatibleLieAlgebra.center K L)).map_bracket₂
        (sec x) (sec y)
    rw [hbr, hsec, hsec, sub_self]
  let b₁ : (L ⧸ Z) →ₗ[K] (L ⧸ Z) →ₗ[K] Z :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨⁅sec x, sec y⁆₁ - sec ⁅x, y⁆₁, hmem₁ x y⟩
          map_add' := fun y₁ y₂ ↦ by ext; simp [sub_add_sub_comm]
          map_smul' := fun r y ↦ by ext; simp [smul_sub] }
      map_add' := fun x₁ x₂ ↦ by ext y; simp [sub_add_sub_comm]
      map_smul' := fun r x ↦ by ext y; simp [smul_sub] }
  let b₂ : (L ⧸ Z) →ₗ[K] (L ⧸ Z) →ₗ[K] Z :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨⁅sec x, sec y⁆₂ - sec ⁅x, y⁆₂, hmem₂ x y⟩
          map_add' := fun y₁ y₂ ↦ by ext; simp [sub_add_sub_comm]
          map_smul' := fun r y ↦ by ext; simp [smul_sub] }
      map_add' := fun x₁ x₂ ↦ by ext y; simp [sub_add_sub_comm]
      map_smul' := fun r x ↦ by ext y; simp [smul_sub] }
  have hz₁ : ∀ (u : Z) (w : L), ⁅u.val, w⁆₁ = 0 := fun u w ↦
    ((CompatibleLieAlgebra.mem_center_iff K L u.val).mp u.property).1 w
  have hz₂ : ∀ (u : Z) (w : L), ⁅u.val, w⁆₂ = 0 := fun u w ↦
    ((CompatibleLieAlgebra.mem_center_iff K L u.val).mp u.property).2 w
  let ω : CompatibleTwoCocycle K (L ⧸ Z) Z := CompatibleTwoCocycle.ofBilin b₁ b₂
    (fun x ↦ by ext; simp [b₁])
    (fun x ↦ by ext; simp [b₂])
    (fun x y z ↦ by
      ext
      have h1 : ⁅⁅sec x, sec y⁆₁ - sec ⁅x, y⁆₁, sec z⁆₁ = 0 := hz₁ ⟨_, hmem₁ x y⟩ (sec z)
      have h2 : ⁅⁅sec z, sec x⁆₁ - sec ⁅z, x⁆₁, sec y⁆₁ = 0 := hz₁ ⟨_, hmem₁ z x⟩ (sec y)
      have h3 : ⁅⁅sec y, sec z⁆₁ - sec ⁅y, z⁆₁, sec x⁆₁ = 0 := hz₁ ⟨_, hmem₁ y z⟩ (sec x)
      simp only [map_sub, AddMonoidHom.sub_apply, sub_eq_zero] at h1 h2 h3
      simp only [Submodule.coe_add, ZeroMemClass.coe_zero, b₁, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← h1, ← h2, ← h3]
      have hj1 : (⁅⁅sec x, sec y⁆₁, sec z⁆₁ : L) +
          ⁅⁅sec z, sec x⁆₁, sec y⁆₁ + ⁅⁅sec y, sec z⁆₁, sec x⁆₁ = 0 := by
        calc
          _ = (⁅⁅sec x, sec y⁆₁, sec z⁆₁ : L) +
                ⁅⁅sec y, sec z⁆₁, sec x⁆₁ + ⁅⁅sec z, sec x⁆₁, sec y⁆₁ := by abel
          _ = 0 := CompatibleLieAlgebra.jacobi₁ (sec x) (sec y) (sec z)
      have hj2 : (⁅⁅x, y⁆₁, z⁆₁ : L ⧸ Z) + ⁅⁅z, x⁆₁, y⁆₁ + ⁅⁅y, z⁆₁, x⁆₁ = 0 := by
        calc
          _ = (⁅⁅x, y⁆₁, z⁆₁ : L ⧸ Z) + ⁅⁅y, z⁆₁, x⁆₁ + ⁅⁅z, x⁆₁, y⁆₁ := by abel
          _ = 0 := CompatibleLieAlgebra.jacobi₁ x y z
      have hlin : sec (⁅⁅x, y⁆₁, z⁆₁ + ⁅⁅z, x⁆₁, y⁆₁ + ⁅⁅y, z⁆₁, x⁆₁) = 0 := by
        rw [hj2, map_zero]
      simp only [map_add] at hlin
      calc
        _ = (⁅⁅sec x, sec y⁆₁, sec z⁆₁ + ⁅⁅sec z, sec x⁆₁, sec y⁆₁ + ⁅⁅sec y, sec z⁆₁, sec x⁆₁) -
            (sec ⁅⁅x, y⁆₁, z⁆₁ + sec ⁅⁅z, x⁆₁, y⁆₁ + sec ⁅⁅y, z⁆₁, x⁆₁) := by abel
        _ = 0 := by rw [hj1, hlin, sub_zero])
    (fun x y z ↦ by
      ext
      have h1 : ⁅⁅sec x, sec y⁆₂ - sec ⁅x, y⁆₂, sec z⁆₂ = 0 := hz₂ ⟨_, hmem₂ x y⟩ (sec z)
      have h2 : ⁅⁅sec z, sec x⁆₂ - sec ⁅z, x⁆₂, sec y⁆₂ = 0 := hz₂ ⟨_, hmem₂ z x⟩ (sec y)
      have h3 : ⁅⁅sec y, sec z⁆₂ - sec ⁅y, z⁆₂, sec x⁆₂ = 0 := hz₂ ⟨_, hmem₂ y z⟩ (sec x)
      simp only [map_sub, AddMonoidHom.sub_apply, sub_eq_zero] at h1 h2 h3
      simp only [Submodule.coe_add, ZeroMemClass.coe_zero, b₂, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← h1, ← h2, ← h3]
      have hj1 : (⁅⁅sec x, sec y⁆₂, sec z⁆₂ : L) +
          ⁅⁅sec z, sec x⁆₂, sec y⁆₂ + ⁅⁅sec y, sec z⁆₂, sec x⁆₂ = 0 := by
        calc
          _ = (⁅⁅sec x, sec y⁆₂, sec z⁆₂ : L) +
                ⁅⁅sec y, sec z⁆₂, sec x⁆₂ + ⁅⁅sec z, sec x⁆₂, sec y⁆₂ := by abel
          _ = 0 := CompatibleLieAlgebra.jacobi₂ (sec x) (sec y) (sec z)
      have hj2 : (⁅⁅x, y⁆₂, z⁆₂ : L ⧸ Z) + ⁅⁅z, x⁆₂, y⁆₂ + ⁅⁅y, z⁆₂, x⁆₂ = 0 := by
        calc
          _ = (⁅⁅x, y⁆₂, z⁆₂ : L ⧸ Z) + ⁅⁅y, z⁆₂, x⁆₂ + ⁅⁅z, x⁆₂, y⁆₂ := by abel
          _ = 0 := CompatibleLieAlgebra.jacobi₂ x y z
      have hlin : sec (⁅⁅x, y⁆₂, z⁆₂ + ⁅⁅z, x⁆₂, y⁆₂ + ⁅⁅y, z⁆₂, x⁆₂) = 0 := by
        rw [hj2, map_zero]
      simp only [map_add] at hlin
      calc
        _ = (⁅⁅sec x, sec y⁆₂, sec z⁆₂ + ⁅⁅sec z, sec x⁆₂, sec y⁆₂ + ⁅⁅sec y, sec z⁆₂, sec x⁆₂) -
            (sec ⁅⁅x, y⁆₂, z⁆₂ + sec ⁅⁅z, x⁆₂, y⁆₂ + sec ⁅⁅y, z⁆₂, x⁆₂) := by abel
        _ = 0 := by rw [hj1, hlin, sub_zero])
    (fun x y z ↦ by
      ext
      have h1 : ⁅⁅sec x, sec y⁆₂ - sec ⁅x, y⁆₂, sec z⁆₁ = 0 := hz₁ ⟨_, hmem₂ x y⟩ (sec z)
      have h2 : ⁅⁅sec z, sec x⁆₂ - sec ⁅z, x⁆₂, sec y⁆₁ = 0 := hz₁ ⟨_, hmem₂ z x⟩ (sec y)
      have h3 : ⁅⁅sec y, sec z⁆₂ - sec ⁅y, z⁆₂, sec x⁆₁ = 0 := hz₁ ⟨_, hmem₂ y z⟩ (sec x)
      have h4 : ⁅⁅sec x, sec y⁆₁ - sec ⁅x, y⁆₁, sec z⁆₂ = 0 := hz₂ ⟨_, hmem₁ x y⟩ (sec z)
      have h5 : ⁅⁅sec z, sec x⁆₁ - sec ⁅z, x⁆₁, sec y⁆₂ = 0 := hz₂ ⟨_, hmem₁ z x⟩ (sec y)
      have h6 : ⁅⁅sec y, sec z⁆₁ - sec ⁅y, z⁆₁, sec x⁆₂ = 0 := hz₂ ⟨_, hmem₁ y z⟩ (sec x)
      simp only [map_sub, AddMonoidHom.sub_apply, sub_eq_zero] at h1 h2 h3 h4 h5 h6
      simp only [Submodule.coe_add, ZeroMemClass.coe_zero, b₁, b₂, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
      have hm1 := CompatibleLieRing.mixed_jacobi x y z
      have hm2 := CompatibleLieRing.mixed_jacobi (sec x) (sec y) (sec z)
      have hlin : sec (⁅⁅x, y⁆₁, z⁆₂ + ⁅⁅y, z⁆₁, x⁆₂ + ⁅⁅z, x⁆₁, y⁆₂ +
          ⁅⁅x, y⁆₂, z⁆₁ + ⁅⁅y, z⁆₂, x⁆₁ + ⁅⁅z, x⁆₂, y⁆₁) = 0 := by rw [hm1, map_zero]
      simp only [map_add] at hlin
      calc
        _ = (⁅⁅sec x, sec y⁆₁, sec z⁆₂ + ⁅⁅sec y, sec z⁆₁, sec x⁆₂ + ⁅⁅sec z, sec x⁆₁, sec y⁆₂ +
              ⁅⁅sec x, sec y⁆₂, sec z⁆₁ + ⁅⁅sec y, sec z⁆₂, sec x⁆₁ + ⁅⁅sec z, sec x⁆₂, sec y⁆₁) -
            (sec ⁅⁅x, y⁆₁, z⁆₂ + sec ⁅⁅y, z⁆₁, x⁆₂ + sec ⁅⁅z, x⁆₁, y⁆₂ +
              sec ⁅⁅x, y⁆₂, z⁆₁ + sec ⁅⁅y, z⁆₂, x⁆₁ + sec ⁅⁅z, x⁆₂, y⁆₁) := by abel
        _ = 0 := by rw [hm2, hlin, sub_zero])
  have hmemZ : ∀ w : L, w - sec (Submodule.Quotient.mk w) ∈ Z := by
    intro w
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hsec, sub_self]
  let Φ : CompatibleLieEquiv K (CompatibleCentralExtension K (L ⧸ Z) Z ω) L :=
    { toFun := fun p ↦ sec p.base + p.fiber.val
      invFun := fun w ↦ ⟨Submodule.Quotient.mk w, ⟨w - sec (Submodule.Quotient.mk w), hmemZ w⟩⟩
      left_inv := fun ⟨q, u⟩ ↦ by
        ext
        · change Submodule.Quotient.mk (sec q + u.val) = q
          rw [Submodule.Quotient.mk_add, hsec,
              (Submodule.Quotient.mk_eq_zero Z).mpr u.property, add_zero]
        · have hq : Submodule.Quotient.mk (sec q + u.val) = q := by
            rw [Submodule.Quotient.mk_add, hsec, (Submodule.Quotient.mk_eq_zero Z).mpr u.property,
              add_zero]
          simp [hq]
      right_inv := fun w ↦ add_sub_cancel _ _
      map_add' := fun p q ↦ by simp; abel
      map_smul' := fun r p ↦ by simp [smul_add]
      map_bracket₁' := fun p q ↦ by
        change sec ⁅p.base, q.base⁆₁ + (ω.val₁ p.base q.base).val =
          ⁅sec p.base + p.fiber.val, sec q.base + q.fiber.val⁆₁
        have hval : (ω.val₁ p.base q.base).val =
            ⁅sec p.base, sec q.base⁆₁ - sec ⁅p.base, q.base⁆₁ := by
          simp [ω, b₁]
        rw [hval, add_sub_cancel]
        calc
          ⁅sec p.base, sec q.base⁆₁
            = ⁅sec p.base, sec q.base⁆₁ + ⁅sec p.base, q.fiber.val⁆₁ +
                ⁅p.fiber.val, sec q.base⁆₁ + ⁅p.fiber.val, q.fiber.val⁆₁ := by
              rw [hz₁ p.fiber, hz₁ p.fiber,
                CompatibleLieAlgebra.bracket₁_skew (sec p.base) q.fiber.val,
                hz₁ q.fiber, neg_zero, add_zero, add_zero, add_zero]
          _ = ⁅sec p.base + p.fiber.val, sec q.base + q.fiber.val⁆₁ := by
              simp only [map_add, AddMonoidHom.add_apply]; abel
      map_bracket₂' := fun p q ↦ by
        change sec ⁅p.base, q.base⁆₂ + (ω.val₂ p.base q.base).val =
          ⁅sec p.base + p.fiber.val, sec q.base + q.fiber.val⁆₂
        have hval : (ω.val₂ p.base q.base).val =
            ⁅sec p.base, sec q.base⁆₂ - sec ⁅p.base, q.base⁆₂ := by
          simp [ω, b₂]
        rw [hval, add_sub_cancel]
        calc
          ⁅sec p.base, sec q.base⁆₂
            = ⁅sec p.base, sec q.base⁆₂ + ⁅sec p.base, q.fiber.val⁆₂ +
                ⁅p.fiber.val, sec q.base⁆₂ + ⁅p.fiber.val, q.fiber.val⁆₂ := by
              rw [hz₂ p.fiber, hz₂ p.fiber,
                CompatibleLieAlgebra.bracket₂_skew (sec p.base) q.fiber.val,
                hz₂ q.fiber, neg_zero, add_zero, add_zero, add_zero]
          _ = ⁅sec p.base + p.fiber.val, sec q.base + q.fiber.val⁆₂ := by
              simp only [map_add, AddMonoidHom.add_apply]; abel }
  refine ⟨ω, ?_, ⟨Φ⟩⟩
  rw [isAdmissible_iff_center_eq_ker]
  have hmc := Φ.map_center
  intro p
  have hmem0 : Φ p ∈ Submodule.map Φ.toLinearEquiv.toLinearMap
      (CompatibleLieAlgebra.center K
        (CompatibleCentralExtension K (L ⧸ Z) Z ω)).toSubmodule ↔
      p ∈ (CompatibleLieAlgebra.center K
        (CompatibleCentralExtension K (L ⧸ Z) Z ω)).toSubmodule := by
    rw [Submodule.mem_map]
    exact ⟨fun ⟨r, hr, hreq⟩ ↦ Φ.toLinearEquiv.injective hreq ▸ hr, fun hp ↦ ⟨p, hp, rfl⟩⟩
  have hmem : Φ p ∈ Z ↔ p ∈ (CompatibleLieAlgebra.center K
      (CompatibleCentralExtension K (L ⧸ Z) Z ω)).toSubmodule := by
    have hcongr : (Φ p ∈ Submodule.map Φ.toLinearEquiv.toLinearMap
        (CompatibleLieAlgebra.center K
          (CompatibleCentralExtension K (L ⧸ Z) Z ω)).toSubmodule) =
        (Φ p ∈ (CompatibleLieAlgebra.center K L).toSubmodule) :=
      congr_arg (Φ p ∈ ·) hmc
    exact hcongr.symm.to_iff.trans hmem0
  rw [← hmem]
  change sec p.base + p.fiber.val ∈ Z ↔ p.base = 0
  constructor
  · intro hsum
    have hq : Submodule.Quotient.mk (sec p.base + p.fiber.val) = 0 :=
      (Submodule.Quotient.mk_eq_zero Z).mpr hsum
    rw [Submodule.Quotient.mk_add, hsec, (Submodule.Quotient.mk_eq_zero Z).mpr p.fiber.property,
      add_zero] at hq
    exact hq
  · intro h0
    rw [h0, map_zero, zero_add]
    exact p.fiber.property

/-- If `L_ω ≃ L'_θ` are isomorphic full central extensions, then `L ≃ L'`. -/
theorem iso_base_of_iso_fullCentralExtension {R : Type u} {L : Type v} {V : Type w}
    {L' : Type*} {V' : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
    [AddCommGroup V] [Module R V]
    [AddCommGroup L'] [Module R L'] [CompatibleLieRing L'] [CompatibleLieAlgebra R L']
    [AddCommGroup V'] [Module R V']
    {ω : CompatibleTwoCocycle R L V} {θ : CompatibleTwoCocycle R L' V'}
    (hω : ω.IsAdmissible) (hθ : θ.IsAdmissible)
    (Φ : CompatibleLieEquiv R
      (CompatibleCentralExtension R L V ω) (CompatibleCentralExtension R L' V' θ)) :
    Nonempty (CompatibleLieEquiv R L L') := by
  have hZ : ∀ p : CompatibleCentralExtension R L V ω,
      (Φ p).base = 0 ↔ p.base = 0 := by
    intro p
    have h1 :
        p ∈ (CompatibleLieAlgebra.center R (CompatibleCentralExtension R L V ω)).toSubmodule ↔
        Φ p ∈ (CompatibleLieAlgebra.center R (CompatibleCentralExtension R L' V' θ)).toSubmodule :=
      by
      rw [← Φ.map_center, Submodule.mem_map]
      exact ⟨fun h ↦ ⟨p, h, rfl⟩, fun ⟨q, hq, hqeq⟩ ↦ Φ.toLinearEquiv.injective hqeq ▸ hq⟩
    rw [isAdmissible_iff_center_eq_ker ω] at hω
    rw [isAdmissible_iff_center_eq_ker θ] at hθ
    rw [hω, hθ] at h1
    exact h1.symm
  let φ : L ≃ₗ[R] L' :=
    { toFun := fun x ↦ (Φ ⟨x, 0⟩).base
      invFun := fun y ↦ (Φ.symm ⟨y, 0⟩).base
      left_inv := fun x ↦ by
        have h2 : (⟨(Φ ⟨x, 0⟩).base, (0 : V')⟩ - Φ ⟨x, 0⟩).base = 0 := by simp
        have h3 : (Φ.symm (⟨(Φ ⟨x, 0⟩).base, (0 : V')⟩ - Φ ⟨x, 0⟩)).base = 0 :=
          (hZ _).mp (by simp [h2])
        simp only [map_sub, Φ.symm_apply_apply, CompatibleCentralExtension.sub_base] at h3
        exact sub_eq_zero.mp h3
      right_inv := fun y ↦ by
        have h2 : (⟨(Φ.symm ⟨y, 0⟩).base, (0 : V)⟩ - Φ.symm ⟨y, 0⟩).base = 0 := by simp
        have h3 : (Φ (⟨(Φ.symm ⟨y, 0⟩).base, (0 : V)⟩ - Φ.symm ⟨y, 0⟩)).base = 0 :=
          (hZ _).mpr h2
        simp only [map_sub, Φ.apply_symm_apply, CompatibleCentralExtension.sub_base] at h3
        exact sub_eq_zero.mp h3
      map_add' := fun x₁ x₂ ↦ by
        have : (⟨x₁ + x₂, (0 : V)⟩ : CompatibleCentralExtension R L V ω) =
            ⟨x₁, 0⟩ + ⟨x₂, 0⟩ := by ext <;> simp
        rw [this, map_add]; rfl
      map_smul' := fun r x ↦ by
        have : (⟨r • x, (0 : V)⟩ : CompatibleCentralExtension R L V ω) =
            r • ⟨x, 0⟩ := by ext <;> simp
        rw [this, map_smul]; rfl }
  refine ⟨{ toLinearEquiv := φ, map_bracket₁' := fun x y ↦ ?_, map_bracket₂' := fun x y ↦ ?_ }⟩
  · have hb : Φ ⁅(⟨x, 0⟩ : CompatibleCentralExtension R L V ω), ⟨y, 0⟩⁆₁ =
        ⁅Φ ⟨x, 0⟩, Φ ⟨y, 0⟩⁆₁ := Φ.map_bracket₁ ⟨x, 0⟩ ⟨y, 0⟩
    have hdiff : (⟨⁅x, y⁆₁, ω.val₁ x y⟩ : CompatibleCentralExtension R L V ω) - ⟨⁅x, y⁆₁, 0⟩ =
        ⟨0, ω.val₁ x y⟩ := by ext <;> simp
    have h0 : (Φ (⟨⁅x, y⁆₁, ω.val₁ x y⟩ - ⟨⁅x, y⁆₁, 0⟩)).base = 0 := (hZ _).mpr (by rw [hdiff])
    simp only [map_sub, CompatibleCentralExtension.sub_base] at h0
    have hfst : (Φ ⟨⁅x, y⁆₁, ω.val₁ x y⟩).base = (Φ ⟨⁅x, y⁆₁, 0⟩).base := sub_eq_zero.mp h0
    have hfst2 := congr_arg CompatibleCentralExtension.base hb
    simpa [φ, hfst] using hfst2
  · have hb : Φ ⁅(⟨x, 0⟩ : CompatibleCentralExtension R L V ω), ⟨y, 0⟩⁆₂ =
        ⁅Φ ⟨x, 0⟩, Φ ⟨y, 0⟩⁆₂ := Φ.map_bracket₂ ⟨x, 0⟩ ⟨y, 0⟩
    have hdiff : (⟨⁅x, y⁆₂, ω.val₂ x y⟩ : CompatibleCentralExtension R L V ω) - ⟨⁅x, y⁆₂, 0⟩ =
        ⟨0, ω.val₂ x y⟩ := by ext <;> simp
    have h0 : (Φ (⟨⁅x, y⁆₂, ω.val₂ x y⟩ - ⟨⁅x, y⁆₂, 0⟩)).base = 0 := (hZ _).mpr (by rw [hdiff])
    simp only [map_sub, CompatibleCentralExtension.sub_base] at h0
    have hfst : (Φ ⟨⁅x, y⁆₂, ω.val₂ x y⟩).base = (Φ ⟨⁅x, y⁆₂, 0⟩).base := sub_eq_zero.mp h0
    have hfst2 := congr_arg CompatibleCentralExtension.base hb
    simpa [φ, hfst] using hfst2

end FullCentralExtensions

section Actions

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
  [AddCommGroup V] [Module R V]

/-- Cohomologous `2`-cocycles define isomorphic central extensions. -/
theorem centralExtension_iso_of_cohom_eq
    {ω θ : CompatibleTwoCocycle R L V}
    (h : secondCohomologyMk R L V ω = secondCohomologyMk R L V θ) :
    Nonempty (CompatibleLieEquiv R
      (CompatibleCentralExtension R L V ω) (CompatibleCentralExtension R L V θ)) := by
  rcases (secondCohomologyMk_eq_iff R L V).mp h with ⟨φ, hφ⟩
  refine ⟨{ toFun := fun p ↦ ⟨p.base, p.fiber - φ p.base⟩
            invFun := fun p ↦ ⟨p.base, p.fiber + φ p.base⟩
            left_inv := fun p ↦ by ext <;> simp
            right_inv := fun p ↦ by ext <;> simp
            map_add' := fun p q ↦ by ext <;> simp; abel
            map_smul' := fun r p ↦ by ext <;> simp [smul_sub]
            map_bracket₁' := fun p q ↦ by
              ext
              · rfl
              · change ω.val₁ p.base q.base - φ ⁅p.base, q.base⁆₁ = θ.val₁ p.base q.base
                have h1 := congr_fun₂ (congr_arg CompatibleTwoCocycle.val₁ hφ) p.base q.base
                simp only [d₁₂Compatible_val₁, CompatibleTwoCocycle.val₁_sub] at h1
                rw [h1]
                abel
            map_bracket₂' := fun p q ↦ by
              ext
              · rfl
              · change ω.val₂ p.base q.base - φ ⁅p.base, q.base⁆₂ = θ.val₂ p.base q.base
                have h2 := congr_fun₂ (congr_arg CompatibleTwoCocycle.val₂ hφ) p.base q.base
                simp only [d₁₂Compatible_val₂, CompatibleTwoCocycle.val₂_sub] at h2
                rw [h2]
                abel }⟩

/-- Right action of `Aut(L)` on `Z²(L, V)` given by `(ω · φ)(x, y) = ω(φ(x), φ(y))`. -/
def CompatibleTwoCocycle.actAut (ω : CompatibleTwoCocycle R L V)
    (φ : CompatibleLieEquiv R L L) : CompatibleTwoCocycle R L V :=
  CompatibleTwoCocycle.ofBilin
    { toFun := fun x ↦
        { toFun := fun y ↦ ω.val₁ (φ x) (φ y)
          map_add' := fun y₁ y₂ ↦ by simp
          map_smul' := fun r y ↦ by simp }
      map_add' := fun x₁ x₂ ↦ by ext y; simp
      map_smul' := fun r x ↦ by ext y; simp }
    { toFun := fun x ↦
        { toFun := fun y ↦ ω.val₂ (φ x) (φ y)
          map_add' := fun y₁ y₂ ↦ by simp
          map_smul' := fun r y ↦ by simp }
      map_add' := fun x₁ x₂ ↦ by ext y; simp
      map_smul' := fun r x ↦ by ext y; simp }
    (fun x ↦ by simp)
    (fun x ↦ by simp)
    (fun x y z ↦ by simpa using ω.cocycle₁_id (φ x) (φ y) (φ z))
    (fun x y z ↦ by simpa using ω.cocycle₂_id (φ x) (φ y) (φ z))
    (fun x y z ↦ by simpa using ω.mixed_cocycle (φ x) (φ y) (φ z))

@[simp]
theorem CompatibleTwoCocycle.actAut_val₁ (ω : CompatibleTwoCocycle R L V)
    (φ : CompatibleLieEquiv R L L) (x y : L) :
    (ω.actAut φ).val₁ x y = ω.val₁ (φ x) (φ y) := by
  simp [actAut]

@[simp]
theorem CompatibleTwoCocycle.actAut_val₂ (ω : CompatibleTwoCocycle R L V)
    (φ : CompatibleLieEquiv R L L) (x y : L) :
    (ω.actAut φ).val₂ x y = ω.val₂ (φ x) (φ y) := by
  simp [actAut]

/-- Left action of `GL(V)` on `Z²(L, V)` given by `(f · ω)(x, y) = (f(ω₁(x, y)), f(ω₂(x, y)))`. -/
def CompatibleTwoCocycle.actGL (f : V ≃ₗ[R] V) (ω : CompatibleTwoCocycle R L V) :
    CompatibleTwoCocycle R L V :=
  CompatibleTwoCocycle.ofBilin
    { toFun := fun x ↦
        { toFun := fun y ↦ f (ω.val₁ x y)
          map_add' := fun y₁ y₂ ↦ by simp
          map_smul' := fun r y ↦ by simp }
      map_add' := fun x₁ x₂ ↦ by ext y; simp
      map_smul' := fun r x ↦ by ext y; simp }
    { toFun := fun x ↦
        { toFun := fun y ↦ f (ω.val₂ x y)
          map_add' := fun y₁ y₂ ↦ by simp
          map_smul' := fun r y ↦ by simp }
      map_add' := fun x₁ x₂ ↦ by ext y; simp
      map_smul' := fun r x ↦ by ext y; simp }
    (fun x ↦ by simp)
    (fun x ↦ by simp)
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ← map_add]
      rw [ω.cocycle₁_id, map_zero])
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ← map_add]
      rw [ω.cocycle₂_id, map_zero])
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ← map_add]
      rw [ω.mixed_cocycle, map_zero])

@[simp]
theorem CompatibleTwoCocycle.actGL_val₁ (f : V ≃ₗ[R] V) (ω : CompatibleTwoCocycle R L V)
    (x y : L) :
    (ω.actGL f).val₁ x y = f (ω.val₁ x y) := by
  simp [actGL]

@[simp]
theorem CompatibleTwoCocycle.actGL_val₂ (f : V ≃ₗ[R] V) (ω : CompatibleTwoCocycle R L V)
    (x y : L) :
    (ω.actGL f).val₂ x y = f (ω.val₂ x y) := by
  simp [actGL]

theorem actGL_actAut (f : V ≃ₗ[R] V) (ω : CompatibleTwoCocycle R L V)
    (φ : CompatibleLieEquiv R L L) :
    (ω.actAut φ).actGL f = (ω.actGL f).actAut φ := by
  ext x y <;> simp

/-- Induced right action of `Aut(L)` on `H²(L, V)`. -/
def CompatibleSecondCohomology.actAut (φ : CompatibleLieEquiv R L L) :
    CompatibleSecondCohomology R L V →ₗ[R] CompatibleSecondCohomology R L V :=
  Submodule.liftQ _
    ((secondCohomologyMk R L V).comp
      ({ toFun := fun ω ↦ ω.actAut φ
         map_add' := fun _ _ ↦ by ext x y <;> simp
         map_smul' := fun r ω ↦ by ext x y <;> simp } :
        CompatibleTwoCocycle R L V →ₗ[R] CompatibleTwoCocycle R L V))
    (by
      rintro _ ⟨ψ, rfl⟩
      simp only [LinearMap.mem_ker]
      change secondCohomologyMk R L V ((d₁₂Compatible R L V ψ).actAut φ) = 0
      rw [← secondCohomologyMk_d₁₂Compatible R L V (ψ.comp φ.toLinearEquiv.toLinearMap)]
      congr 1
      ext x y
      · exact congr_arg ψ (φ.map_bracket₁ x y).symm
      · exact congr_arg ψ (φ.map_bracket₂ x y).symm)

@[simp]
theorem CompatibleSecondCohomology.actAut_mk (φ : CompatibleLieEquiv R L L)
    (ω : CompatibleTwoCocycle R L V) :
    CompatibleSecondCohomology.actAut φ (secondCohomologyMk R L V ω) =
      secondCohomologyMk R L V (ω.actAut φ) :=
  Submodule.liftQ_apply _ _ _

/-- Induced left action of `GL(V)` on `H²(L, V)`. -/
def CompatibleSecondCohomology.actGL (f : V ≃ₗ[R] V) :
    CompatibleSecondCohomology R L V →ₗ[R] CompatibleSecondCohomology R L V :=
  Submodule.liftQ _
    ((secondCohomologyMk R L V).comp
      ({ toFun := fun ω ↦ ω.actGL f
         map_add' := fun _ _ ↦ by ext x y <;> simp
         map_smul' := fun r ω ↦ by ext x y <;> simp } :
        CompatibleTwoCocycle R L V →ₗ[R] CompatibleTwoCocycle R L V))
    (by
      rintro _ ⟨ψ, rfl⟩
      simp only [LinearMap.mem_ker]
      change secondCohomologyMk R L V ((d₁₂Compatible R L V ψ).actGL f) = 0
      rw [← secondCohomologyMk_d₁₂Compatible R L V (f.toLinearMap.comp ψ)]
      congr 1)

@[simp]
theorem CompatibleSecondCohomology.actGL_mk (f : V ≃ₗ[R] V)
    (ω : CompatibleTwoCocycle R L V) :
    CompatibleSecondCohomology.actGL f (secondCohomologyMk R L V ω) =
      secondCohomologyMk R L V (ω.actGL f) :=
  Submodule.liftQ_apply _ _ _

/-- Skjelbred--Sund isomorphism criterion: two full central extensions `L_ω` and `L_θ` are
isomorphic if and only if `[θ] · φ = f · [ω]` in `H²(L, V)` for some `φ ∈ Aut(L)` and
`f ∈ GL(V)`. -/
theorem centralExtension_iso_iff
    {ω θ : CompatibleTwoCocycle R L V} (hω : ω.IsAdmissible) (hθ : θ.IsAdmissible) :
    Nonempty (CompatibleLieEquiv R
      (CompatibleCentralExtension R L V ω) (CompatibleCentralExtension R L V θ)) ↔
      ∃ (φ : CompatibleLieEquiv R L L) (f : V ≃ₗ[R] V),
        CompatibleSecondCohomology.actAut φ (secondCohomologyMk R L V θ) =
          CompatibleSecondCohomology.actGL f (secondCohomologyMk R L V ω) := by
  constructor
  · rintro ⟨Φ⟩
    have hZ : ∀ p : CompatibleCentralExtension R L V ω, (Φ p).base = 0 ↔ p.base = 0 := by
      intro p
      have h1 :
          p ∈ (CompatibleLieAlgebra.center R (CompatibleCentralExtension R L V ω)).toSubmodule ↔
          Φ p ∈ (CompatibleLieAlgebra.center R (CompatibleCentralExtension R L V θ)).toSubmodule :=
        by
        rw [← Φ.map_center, Submodule.mem_map]
        exact ⟨fun h ↦ ⟨p, h, rfl⟩, fun ⟨q, hq, hqeq⟩ ↦ Φ.toLinearEquiv.injective hqeq ▸ hq⟩
      rw [isAdmissible_iff_center_eq_ker ω] at hω
      rw [isAdmissible_iff_center_eq_ker θ] at hθ
      rw [hω, hθ] at h1
      exact h1.symm
    let φLin : L ≃ₗ[R] L :=
      { toFun := fun x ↦ (Φ ⟨x, 0⟩).base
        invFun := fun y ↦ (Φ.symm ⟨y, 0⟩).base
        left_inv := fun x ↦ by
          have h2 : (⟨(Φ ⟨x, 0⟩).base, (0 : V)⟩ - Φ ⟨x, 0⟩).base = 0 := by simp
          have h3 : (Φ.symm (⟨(Φ ⟨x, 0⟩).base, (0 : V)⟩ - Φ ⟨x, 0⟩)).base = 0 :=
            (hZ _).mp (by simp [h2])
          simp only [map_sub, Φ.symm_apply_apply, CompatibleCentralExtension.sub_base] at h3
          exact sub_eq_zero.mp h3
        right_inv := fun y ↦ by
          have h2 : (⟨(Φ.symm ⟨y, 0⟩).base, (0 : V)⟩ - Φ.symm ⟨y, 0⟩).base = 0 := by simp
          have h3 : (Φ (⟨(Φ.symm ⟨y, 0⟩).base, (0 : V)⟩ - Φ.symm ⟨y, 0⟩)).base = 0 :=
            (hZ _).mpr h2
          simp only [map_sub, Φ.apply_symm_apply, CompatibleCentralExtension.sub_base] at h3
          exact sub_eq_zero.mp h3
        map_add' := fun x₁ x₂ ↦ by
          have : (⟨x₁ + x₂, (0 : V)⟩ : CompatibleCentralExtension R L V ω) =
              ⟨x₁, 0⟩ + ⟨x₂, 0⟩ := by ext <;> simp
          rw [this, map_add]; rfl
        map_smul' := fun r x ↦ by
          have : (⟨r • x, (0 : V)⟩ : CompatibleCentralExtension R L V ω) =
              r • ⟨x, 0⟩ := by ext <;> simp
          rw [this, map_smul]; rfl }
    let φ : CompatibleLieEquiv R L L :=
      { toLinearEquiv := φLin
        map_bracket₁' := fun x y ↦ by
          have hb := congr_arg CompatibleCentralExtension.base (Φ.map_bracket₁ ⟨x, 0⟩ ⟨y, 0⟩)
          have hdiff : (⟨⁅x, y⁆₁, ω.val₁ x y⟩ : CompatibleCentralExtension R L V ω) - ⟨⁅x, y⁆₁, 0⟩ =
              ⟨0, ω.val₁ x y⟩ := by ext <;> simp
          have h0 : (Φ (⟨⁅x, y⁆₁, ω.val₁ x y⟩ - ⟨⁅x, y⁆₁, 0⟩)).base = 0 :=
            (hZ _).mpr (by rw [hdiff])
          simp only [map_sub, CompatibleCentralExtension.sub_base] at h0
          simpa [φLin, sub_eq_zero.mp h0] using hb
        map_bracket₂' := fun x y ↦ by
          have hb := congr_arg CompatibleCentralExtension.base (Φ.map_bracket₂ ⟨x, 0⟩ ⟨y, 0⟩)
          have hdiff : (⟨⁅x, y⁆₂, ω.val₂ x y⟩ : CompatibleCentralExtension R L V ω) - ⟨⁅x, y⁆₂, 0⟩ =
              ⟨0, ω.val₂ x y⟩ := by ext <;> simp
          have h0 : (Φ (⟨⁅x, y⁆₂, ω.val₂ x y⟩ - ⟨⁅x, y⁆₂, 0⟩)).base = 0 :=
            (hZ _).mpr (by rw [hdiff])
          simp only [map_sub, CompatibleCentralExtension.sub_base] at h0
          simpa [φLin, sub_eq_zero.mp h0] using hb }
    let f : V ≃ₗ[R] V :=
      { toFun := fun u ↦ (Φ ⟨0, u⟩).fiber
        invFun := fun v ↦ (Φ.symm ⟨0, v⟩).fiber
        left_inv := fun u ↦ by
          have h0 : (Φ ⟨0, u⟩).base = 0 := (hZ ⟨0, u⟩).mpr rfl
          have heq : Φ ⟨0, u⟩ = ⟨0, (Φ ⟨0, u⟩).fiber⟩ := by
            ext
            · exact h0
            · rfl
          calc
            (Φ.symm ⟨0, (Φ ⟨0, u⟩).fiber⟩).fiber = (Φ.symm (Φ ⟨0, u⟩)).fiber := by rw [← heq]
            _ = u := by simp
        right_inv := fun v ↦ by
          have h0 : (Φ.symm ⟨0, v⟩).base = 0 := by
            have : (Φ (Φ.symm ⟨0, v⟩)).base = 0 := by simp
            exact (hZ (Φ.symm ⟨0, v⟩)).mp this
          have heq : Φ.symm ⟨0, v⟩ = ⟨0, (Φ.symm ⟨0, v⟩).fiber⟩ := by
            ext
            · exact h0
            · rfl
          calc
            (Φ ⟨0, (Φ.symm ⟨0, v⟩).fiber⟩).fiber = (Φ (Φ.symm ⟨0, v⟩)).fiber := by rw [← heq]
            _ = v := by simp
        map_add' := fun u₁ u₂ ↦ by
          have : (⟨0, u₁ + u₂⟩ : CompatibleCentralExtension R L V ω) =
              ⟨0, u₁⟩ + ⟨0, u₂⟩ := by ext <;> simp
          rw [this, map_add]; rfl
        map_smul' := fun r u ↦ by
          have : (⟨0, r • u⟩ : CompatibleCentralExtension R L V ω) =
              r • ⟨0, u⟩ := by ext <;> simp
          rw [this, map_smul]; rfl }
    let ψ : L →ₗ[R] V :=
      { toFun := fun x ↦ (Φ ⟨x, 0⟩).fiber
        map_add' := fun x₁ x₂ ↦ by
          have : (⟨x₁ + x₂, (0 : V)⟩ : CompatibleCentralExtension R L V ω) =
              ⟨x₁, 0⟩ + ⟨x₂, 0⟩ := by ext <;> simp
          rw [this, map_add]; rfl
        map_smul' := fun r x ↦ by
          have : (⟨r • x, (0 : V)⟩ : CompatibleCentralExtension R L V ω) =
              r • ⟨x, 0⟩ := by ext <;> simp
          rw [this, map_smul]; rfl }
    refine ⟨φ, f, ?_⟩
    simp only [CompatibleSecondCohomology.actAut_mk, CompatibleSecondCohomology.actGL_mk]
    rw [secondCohomologyMk_eq_iff]
    refine ⟨ψ, ?_⟩
    ext x y
    · have hb := congr_arg CompatibleCentralExtension.fiber (Φ.map_bracket₁ ⟨x, 0⟩ ⟨y, 0⟩)
      have hdecomp : (⟨⁅x, y⁆₁, ω.val₁ x y⟩ : CompatibleCentralExtension R L V ω) =
          ⟨⁅x, y⁆₁, 0⟩ + ⟨0, ω.val₁ x y⟩ := by ext <;> simp
      rw [CompatibleCentralExtension.bracket₁_apply, hdecomp, map_add] at hb
      simp only [CompatibleCentralExtension.bracket₁_apply,
        CompatibleCentralExtension.add_fiber] at hb
      simp only [d₁₂Compatible_val₁, CompatibleTwoCocycle.val₁_sub,
        CompatibleTwoCocycle.actAut_val₁, CompatibleTwoCocycle.actGL_val₁]
      have hb' : ψ ⁅x, y⁆₁ + f (ω.val₁ x y) = θ.val₁ (φ x) (φ y) := hb
      exact eq_sub_of_add_eq hb'
    · have hb := congr_arg CompatibleCentralExtension.fiber (Φ.map_bracket₂ ⟨x, 0⟩ ⟨y, 0⟩)
      have hdecomp : (⟨⁅x, y⁆₂, ω.val₂ x y⟩ : CompatibleCentralExtension R L V ω) =
          ⟨⁅x, y⁆₂, 0⟩ + ⟨0, ω.val₂ x y⟩ := by ext <;> simp
      rw [CompatibleCentralExtension.bracket₂_apply, hdecomp, map_add] at hb
      simp only [CompatibleCentralExtension.bracket₂_apply,
        CompatibleCentralExtension.add_fiber] at hb
      simp only [d₁₂Compatible_val₂, CompatibleTwoCocycle.val₂_sub,
        CompatibleTwoCocycle.actAut_val₂, CompatibleTwoCocycle.actGL_val₂]
      have hb' : ψ ⁅x, y⁆₂ + f (ω.val₂ x y) = θ.val₂ (φ x) (φ y) := hb
      exact eq_sub_of_add_eq hb'
  · rintro ⟨φ, f, hcoh⟩
    simp only [CompatibleSecondCohomology.actAut_mk, CompatibleSecondCohomology.actGL_mk] at hcoh
    rcases (secondCohomologyMk_eq_iff R L V).mp hcoh with ⟨ψ, hψ⟩
    refine ⟨{ toFun := fun p ↦ ⟨φ p.base, ψ p.base + f p.fiber⟩
              invFun := fun q ↦ ⟨φ.symm q.base, f.symm (q.fiber - ψ (φ.symm q.base))⟩
              left_inv := fun p ↦ by ext <;> simp
              right_inv := fun q ↦ by ext <;> simp
              map_add' := fun p q ↦ by ext <;> simp; abel
              map_smul' := fun r p ↦ by ext <;> simp [smul_add]
              map_bracket₁' := fun p q ↦ by
                ext
                · change φ ⁅p.base, q.base⁆₁ = ⁅φ p.base, φ q.base⁆₁
                  exact φ.map_bracket₁ p.base q.base
                · change ψ ⁅p.base, q.base⁆₁ + f (ω.val₁ p.base q.base) =
                    θ.val₁ (φ p.base) (φ q.base)
                  have h1 := congr_fun₂ (congr_arg CompatibleTwoCocycle.val₁ hψ) p.base q.base
                  simp only [d₁₂Compatible_val₁, CompatibleTwoCocycle.val₁_sub,
                    CompatibleTwoCocycle.actAut_val₁, CompatibleTwoCocycle.actGL_val₁] at h1
                  rw [h1]
                  abel
              map_bracket₂' := fun p q ↦ by
                ext
                · change φ ⁅p.base, q.base⁆₂ = ⁅φ p.base, φ q.base⁆₂
                  exact φ.map_bracket₂ p.base q.base
                · change ψ ⁅p.base, q.base⁆₂ + f (ω.val₂ p.base q.base) =
                    θ.val₂ (φ p.base) (φ q.base)
                  have h2 := congr_fun₂ (congr_arg CompatibleTwoCocycle.val₂ hψ) p.base q.base
                  simp only [d₁₂Compatible_val₂, CompatibleTwoCocycle.val₂_sub,
                    CompatibleTwoCocycle.actAut_val₂, CompatibleTwoCocycle.actGL_val₂] at h2
                  rw [h2]
                  abel }⟩

end Actions

end CompatibleLie

end
