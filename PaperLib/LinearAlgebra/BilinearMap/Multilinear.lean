module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Equivalences between two-variable multilinear, alternating, and bilinear maps

Given a commutative semiring `R` and `R`-modules `V` and `N`, a multilinear map in two variables
`MultilinearMap R (fun _ : Fin 2 ↦ V) N` carries the same data as an `R`-bilinear map
`LinearMap.BilinMap R V N`. Building on `MultilinearMap.toBilinMap` and
`LinearMap.IsAlt.toAlternatingMap` from `TauCeti.LinearAlgebra.BilinearMap.Multilinear`, this
module constructs the inverse assignment `LinearMap.BilinMap.toMultilinearMap`, upgrades the
correspondence to the `R`-linear isomorphism `MultilinearMap.bilinMapEquiv` compatible with
transposition and `LinearMap.flip`, defines the `R`-submodules `LinearMap.BilinMap.symmSubmodule`
and `LinearMap.BilinMap.altSubmodule` of symmetric and alternating bilinear maps, establishes the
`R`-linear equivalence `AlternatingMap.altBilinSubmoduleEquiv` between alternating maps on `Fin 2`
and `LinearMap.BilinMap.altSubmodule`, and derives the universal exterior-square isomorphism
`exteriorPower.altBilinSubmoduleEquiv` over commutative rings.

## Main declarations

* `LinearMap.BilinMap.toMultilinearMap`: the two-variable multilinear map `v ↦ B (v 0) (v 1)`
  associated to a bilinear map `B`.
* `LinearMap.BilinMap.toMultilinearMap_def`, `LinearMap.BilinMap.toMultilinearMap_apply`,
  `LinearMap.BilinMap.toBilinMap_toMultilinearMap`,
  `LinearMap.BilinMap.toMultilinearMap_toBilinMap`, `LinearMap.BilinMap.toMultilinearMap_zero`,
  `LinearMap.BilinMap.toMultilinearMap_add`, `LinearMap.BilinMap.toMultilinearMap_smul`,
  `LinearMap.BilinMap.toMultilinearMap_flip`: evaluation, round-trip, linearity, and flip formulas
  for `LinearMap.BilinMap.toMultilinearMap`.
* `MultilinearMap.bilinMapEquiv`, `MultilinearMap.bilinMapEquiv_apply`,
  `MultilinearMap.bilinMapEquiv_symm_apply`, `MultilinearMap.toBilinMap_domDomCongr_swap`:
  the `R`-linear isomorphism between two-variable multilinear maps and bilinear maps, and its
  compatibility with swapping the two coordinates.
* `LinearMap.BilinMap.symmSubmodule`, `LinearMap.BilinMap.mem_symmSubmodule_iff`,
  `LinearMap.BilinMap.mem_symmSubmodule_iff_flip`,
  `LinearMap.BilinMap.mem_symmSubmodule_self_iff_isSymm`: the `R`-submodule of symmetric bilinear
  maps `V →ₗ[R] V →ₗ[R] N`.
* `LinearMap.BilinMap.altSubmodule`, `LinearMap.BilinMap.mem_altSubmodule_iff`: the `R`-submodule
  of alternating bilinear maps `V →ₗ[R] V →ₗ[R] N`.
* `AlternatingMap.altBilinSubmoduleEquiv`, `AlternatingMap.coe_altBilinSubmoduleEquiv_apply`,
  `AlternatingMap.altBilinSubmoduleEquiv_symm_apply`: the `R`-linear equivalence between
  `V [⋀^Fin 2]→ₗ[R] N` and `LinearMap.BilinMap.altSubmodule R V N`.
* `exteriorPower.altBilinSubmoduleEquiv`, `exteriorPower.altBilinSubmoduleEquiv_def`,
  `exteriorPower.coe_altBilinSubmoduleEquiv_apply`,
  `exteriorPower.altBilinSubmoduleEquiv_symm_apply_ιMulti`: the canonical `R`-linear equivalence
  `((⋀[R]^2 V) →ₗ[R] N) ≃ₗ[R] LinearMap.BilinMap.altSubmodule R V N`.
* `LinearMap.BilinMap.exists_mem_altSubmodule_ne_zero`,
  `LinearMap.BilinMap.exists_mem_symmSubmodule_notMem_altSubmodule`,
  `LinearMap.BilinMap.exists_notMem_symmSubmodule`: non-vacuity and non-tautology witnesses on
  `ℤ × ℤ`.
-/

@[expose] public section

open scoped TensorProduct

section CommSemiring

variable {R V N : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid N] [Module R N]

namespace LinearMap.BilinMap

/-- The two-variable `R`-multilinear map `v ↦ B (v 0) (v 1)` associated to an `R`-bilinear map
`B : LinearMap.BilinMap R V N`. -/
def toMultilinearMap (B : LinearMap.BilinMap R V N) :
    MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) N where
  toFun v := B (v 0) (v 1)
  map_update_add' v i x y := by fin_cases i <;> simp
  map_update_smul' v i c x := by fin_cases i <;> simp

/-- Underlying function characterization of `LinearMap.BilinMap.toMultilinearMap`. -/
theorem toMultilinearMap_def (B : LinearMap.BilinMap R V N) :
    (toMultilinearMap B : (Fin 2 → V) → N) = fun v ↦ B (v 0) (v 1) :=
  rfl

/-- Evaluating `LinearMap.BilinMap.toMultilinearMap B` at a pair `v : Fin 2 → V` yields
`B (v 0) (v 1)`. -/
@[simp, grind =]
theorem toMultilinearMap_apply (B : LinearMap.BilinMap R V N) (v : Fin 2 → V) :
    toMultilinearMap B v = B (v 0) (v 1) :=
  rfl

/-- Converting an `R`-bilinear map to a two-variable multilinear map and back recovers the
original bilinear map. -/
@[simp]
theorem toBilinMap_toMultilinearMap (B : LinearMap.BilinMap R V N) :
    (toMultilinearMap B).toBilinMap = B := by
  ext x y
  simp

/-- Converting a two-variable `R`-multilinear map to an `R`-bilinear map and back recovers the
original multilinear map. -/
@[simp]
theorem toMultilinearMap_toBilinMap (m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) N) :
    toMultilinearMap m.toBilinMap = m :=
  MultilinearMap.toBilinMap_injective (toBilinMap_toMultilinearMap m.toBilinMap)

/-- `LinearMap.BilinMap.toMultilinearMap` sends the zero bilinear map to `0`. -/
@[simp]
theorem toMultilinearMap_zero :
    toMultilinearMap (0 : LinearMap.BilinMap R V N) = 0 := by
  ext v
  simp

/-- `LinearMap.BilinMap.toMultilinearMap` preserves addition of bilinear maps. -/
@[simp]
theorem toMultilinearMap_add (B₁ B₂ : LinearMap.BilinMap R V N) :
    toMultilinearMap (B₁ + B₂) = toMultilinearMap B₁ + toMultilinearMap B₂ := by
  ext v
  simp

/-- `LinearMap.BilinMap.toMultilinearMap` preserves scalar multiplication of bilinear maps. -/
@[simp]
theorem toMultilinearMap_smul (c : R) (B : LinearMap.BilinMap R V N) :
    toMultilinearMap (c • B) = c • toMultilinearMap B := by
  ext v
  simp

/-- Flipping the arguments of an `R`-bilinear map corresponds under `toMultilinearMap` to
swapping coordinates `0` and `1` of `Fin 2`. -/
theorem toMultilinearMap_flip (B : LinearMap.BilinMap R V N) :
    toMultilinearMap B.flip = (toMultilinearMap B).domDomCongr (Equiv.swap (0 : Fin 2) 1) := by
  ext v
  simp only [toMultilinearMap_apply, flip_apply, MultilinearMap.domDomCongr_apply]
  rfl

end LinearMap.BilinMap

namespace MultilinearMap

variable (R V N) in
/-- The `R`-linear equivalence between two-variable `R`-multilinear maps `V² → N` and
`R`-bilinear maps `LinearMap.BilinMap R V N`. -/
def bilinMapEquiv :
    MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) N ≃ₗ[R] LinearMap.BilinMap R V N where
  toFun := MultilinearMap.toBilinMap
  map_add' m₁ m₂ := by
    ext x y
    simp
  map_smul' c m := by
    ext x y
    simp
  invFun := LinearMap.BilinMap.toMultilinearMap
  left_inv := LinearMap.BilinMap.toMultilinearMap_toBilinMap
  right_inv := LinearMap.BilinMap.toBilinMap_toMultilinearMap

/-- Applying `MultilinearMap.bilinMapEquiv` returns `MultilinearMap.toBilinMap`. -/
@[simp]
theorem bilinMapEquiv_apply (m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) N) :
    bilinMapEquiv R V N m = m.toBilinMap :=
  rfl

/-- Applying the inverse of `MultilinearMap.bilinMapEquiv` returns
`LinearMap.BilinMap.toMultilinearMap`. -/
@[simp]
theorem bilinMapEquiv_symm_apply (B : LinearMap.BilinMap R V N) :
    (bilinMapEquiv R V N).symm B = LinearMap.BilinMap.toMultilinearMap B :=
  rfl

/-- Precomposing a two-variable multilinear map with the transposition `Equiv.swap 0 1`
corresponds under `MultilinearMap.toBilinMap` to flipping the bilinear map. -/
theorem toBilinMap_domDomCongr_swap (m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) N) :
    (m.domDomCongr (Equiv.swap (0 : Fin 2) 1)).toBilinMap = m.toBilinMap.flip := by
  ext x y
  simp only [toBilinMap_apply, domDomCongr_apply, LinearMap.flip_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

end MultilinearMap

namespace LinearMap.BilinMap

variable (R V N) in
/-- The `R`-submodule of symmetric `R`-bilinear maps `B : LinearMap.BilinMap R V N`, defined by
`B.flip = B` (equivalently `∀ x y, B x y = B y x`). -/
def symmSubmodule :
    Submodule R (LinearMap.BilinMap R V N) where
  carrier := {B | B.flip = B}
  zero_mem' := by
    ext x y
    simp
  add_mem' {B₁ B₂} h₁ h₂ := by
    ext x y
    change (B₁ + B₂) y x = (B₁ + B₂) x y
    have h₁' : B₁ y x = B₁ x y := congr($h₁ x y)
    have h₂' : B₂ y x = B₂ x y := congr($h₂ x y)
    simp [h₁', h₂']
  smul_mem' c {B} h := by
    ext x y
    change (c • B) y x = (c • B) x y
    have h' : B y x = B x y := congr($h x y)
    simp [h']

/-- An `R`-bilinear map lies in `LinearMap.BilinMap.symmSubmodule` if and only if its flip equals
itself. -/
theorem mem_symmSubmodule_iff_flip {B : LinearMap.BilinMap R V N} :
    B ∈ symmSubmodule R V N ↔ B.flip = B :=
  Iff.rfl

/-- An `R`-bilinear map lies in `LinearMap.BilinMap.symmSubmodule` if and only if
`B x y = B y x` for all `x, y : V`. -/
@[grind =]
theorem mem_symmSubmodule_iff {B : LinearMap.BilinMap R V N} :
    B ∈ symmSubmodule R V N ↔ ∀ x y, B x y = B y x := by
  rw [mem_symmSubmodule_iff_flip, LinearMap.ext_iff₂]
  exact forall₂_congr fun _ _ ↦ eq_comm

/-- A scalar-valued `R`-bilinear form lies in `LinearMap.BilinMap.symmSubmodule R V R` if and
only if it satisfies `LinearMap.IsSymm`. -/
theorem mem_symmSubmodule_self_iff_isSymm {B : LinearMap.BilinForm R V} :
    B ∈ symmSubmodule R V R ↔ B.IsSymm := by
  rw [mem_symmSubmodule_iff]
  exact ⟨fun h ↦ ⟨fun x y ↦ (h y x).symm⟩, fun h x y ↦ (h.eq y x).symm⟩

variable (R V N) in
/-- The `R`-submodule of alternating `R`-bilinear maps `B : LinearMap.BilinMap R V N`, defined by
`B.IsAlt` (`∀ x, B x x = 0`). -/
def altSubmodule :
    Submodule R (LinearMap.BilinMap R V N) where
  carrier := {B | B.IsAlt}
  zero_mem' x := by simp
  add_mem' {B₁ B₂} h₁ h₂ x := by simp [h₁ x, h₂ x]
  smul_mem' c {B} h x := by simp [h x]

/-- An `R`-bilinear map lies in `LinearMap.BilinMap.altSubmodule` if and only if it is
alternating (`B.IsAlt`). -/
@[simp, grind =]
theorem mem_altSubmodule_iff {B : LinearMap.BilinMap R V N} :
    B ∈ altSubmodule R V N ↔ B.IsAlt :=
  Iff.rfl

end LinearMap.BilinMap

namespace AlternatingMap

variable (R V N) in
/-- The `R`-linear equivalence between alternating maps `V [⋀^Fin 2]→ₗ[R] N` in two variables and
the `R`-submodule `LinearMap.BilinMap.altSubmodule R V N` of alternating `R`-bilinear maps. -/
def altBilinSubmoduleEquiv :
    (V [⋀^Fin 2]→ₗ[R] N) ≃ₗ[R] LinearMap.BilinMap.altSubmodule R V N where
  toFun A := ⟨A.toMultilinearMap.toBilinMap, A.isAlt_toBilinMap⟩
  map_add' A₁ A₂ := by
    ext x y
    simp
  map_smul' c A := by
    ext x y
    simp
  invFun ω := (LinearMap.BilinMap.mem_altSubmodule_iff.mp ω.property).toAlternatingMap
  left_inv A := A.toAlternatingMap_isAlt_toBilinMap
  right_inv ω :=
    Subtype.ext (LinearMap.BilinMap.mem_altSubmodule_iff.mp ω.property).toBilinMap_toAlternatingMap

/-- Coercing `AlternatingMap.altBilinSubmoduleEquiv R V N A` to an `R`-bilinear map recovers
`A.toMultilinearMap.toBilinMap`. -/
@[simp]
theorem coe_altBilinSubmoduleEquiv_apply (A : V [⋀^Fin 2]→ₗ[R] N) :
    (altBilinSubmoduleEquiv R V N A : LinearMap.BilinMap R V N) =
      A.toMultilinearMap.toBilinMap :=
  rfl

/-- Applying the inverse of `AlternatingMap.altBilinSubmoduleEquiv` to `ω` returns
`IsAlt.toAlternatingMap` of the underlying alternating bilinear map. -/
@[simp]
theorem altBilinSubmoduleEquiv_symm_apply (ω : LinearMap.BilinMap.altSubmodule R V N) :
    (altBilinSubmoduleEquiv R V N).symm ω =
      (LinearMap.BilinMap.mem_altSubmodule_iff.mp ω.property).toAlternatingMap :=
  rfl

end AlternatingMap

end CommSemiring

section CommRing

variable {R V N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup N] [Module R N]

namespace exteriorPower

variable (R V N) in
/-- The canonical `R`-linear equivalence between `R`-linear maps `(⋀[R]^2 V) →ₗ[R] N` out of the
second exterior power and the `R`-submodule `LinearMap.BilinMap.altSubmodule R V N` of
alternating `R`-bilinear maps, sending `f` to `(x, y) ↦ f (ιMulti R 2 ![x, y])`. -/
noncomputable def altBilinSubmoduleEquiv :
    ((⋀[R]^2 V) →ₗ[R] N) ≃ₗ[R] LinearMap.BilinMap.altSubmodule R V N :=
  (alternatingMapLinearEquiv (R := R) (M := V) (N := N) (n := 2)).symm.trans
    (AlternatingMap.altBilinSubmoduleEquiv R V N)

variable (R V N) in
/-- Structural factorization of `exteriorPower.altBilinSubmoduleEquiv` through
`exteriorPower.alternatingMapLinearEquiv` and `AlternatingMap.altBilinSubmoduleEquiv`. -/
theorem altBilinSubmoduleEquiv_def :
    altBilinSubmoduleEquiv R V N =
      (alternatingMapLinearEquiv (R := R) (M := V) (N := N) (n := 2)).symm.trans
        (AlternatingMap.altBilinSubmoduleEquiv R V N) :=
  rfl

/-- Evaluating `exteriorPower.altBilinSubmoduleEquiv R V N f` at `(x, y)` gives
`f (exteriorPower.ιMulti R 2 ![x, y])`. -/
@[simp]
theorem coe_altBilinSubmoduleEquiv_apply (f : (⋀[R]^2 V) →ₗ[R] N) (x y : V) :
    (altBilinSubmoduleEquiv R V N f : LinearMap.BilinMap R V N) x y =
      f (ιMulti R 2 ![x, y]) := by
  simp [altBilinSubmoduleEquiv]

/-- Evaluating the inverse `(exteriorPower.altBilinSubmoduleEquiv R V N).symm ω` on a pure
exterior generator `exteriorPower.ιMulti R 2 v` recovers
`(ω : LinearMap.BilinMap R V N) (v 0) (v 1)`. -/
@[simp]
theorem altBilinSubmoduleEquiv_symm_apply_ιMulti (ω : LinearMap.BilinMap.altSubmodule R V N)
    (v : Fin 2 → V) :
    (altBilinSubmoduleEquiv R V N).symm ω (ιMulti R 2 v) =
      (ω : LinearMap.BilinMap R V N) (v 0) (v 1) := by
  simp [altBilinSubmoduleEquiv]

end exteriorPower

end CommRing

namespace LinearMap.BilinMap

/-- Non-vacuity witness on `ℤ × ℤ`: the two-dimensional determinant pairing is a nonzero element
of `LinearMap.BilinMap.altSubmodule ℤ (ℤ × ℤ) ℤ`. -/
theorem exists_mem_altSubmodule_ne_zero :
    ∃ B : LinearMap.BilinMap ℤ (ℤ × ℤ) ℤ,
      B ∈ altSubmodule ℤ (ℤ × ℤ) ℤ ∧ B ≠ 0 := by
  let B : LinearMap.BilinMap ℤ (ℤ × ℤ) ℤ :=
    LinearMap.mk₂ ℤ (fun x y : ℤ × ℤ ↦ x.1 * y.2 - x.2 * y.1)
      (fun x x' y ↦ by dsimp; ring)
      (fun c x y ↦ by dsimp; ring)
      (fun x y y' ↦ by dsimp; ring)
      (fun c x y ↦ by dsimp; ring)
  refine ⟨B, ?_, ?_⟩
  · rw [mem_altSubmodule_iff]
    intro x
    simp [B, mul_comm]
  · intro h0
    have h1 : B (1, 0) (0, 1) = 0 := by
      rw [h0]
      rfl
    simp [B] at h1

/-- Non-tautology witness on `ℤ × ℤ`: the standard dot-product pairing lies in
`LinearMap.BilinMap.symmSubmodule ℤ (ℤ × ℤ) ℤ` but not in
`LinearMap.BilinMap.altSubmodule ℤ (ℤ × ℤ) ℤ`. -/
theorem exists_mem_symmSubmodule_notMem_altSubmodule :
    ∃ B : LinearMap.BilinMap ℤ (ℤ × ℤ) ℤ,
      B ∈ symmSubmodule ℤ (ℤ × ℤ) ℤ ∧ B ∉ altSubmodule ℤ (ℤ × ℤ) ℤ := by
  refine ⟨LinearMap.mk₂ ℤ (fun x y : ℤ × ℤ ↦ x.1 * y.1 + x.2 * y.2)
    (fun x x' y ↦ by dsimp; ring)
    (fun c x y ↦ by dsimp; ring)
    (fun x y y' ↦ by dsimp; ring)
    (fun c x y ↦ by dsimp; ring), ?_, ?_⟩
  · rw [mem_symmSubmodule_iff]
    intro x y
    simp [mul_comm]
  · rw [mem_altSubmodule_iff]
    intro hAlt
    have h1 := hAlt (1, 0)
    norm_num at h1

/-- Negative non-tautology witness on `ℤ × ℤ`: the determinant pairing does not lie in
`LinearMap.BilinMap.symmSubmodule ℤ (ℤ × ℤ) ℤ`. -/
theorem exists_notMem_symmSubmodule :
    ∃ B : LinearMap.BilinMap ℤ (ℤ × ℤ) ℤ,
      B ∉ symmSubmodule ℤ (ℤ × ℤ) ℤ := by
  let B : LinearMap.BilinMap ℤ (ℤ × ℤ) ℤ :=
    LinearMap.mk₂ ℤ (fun x y : ℤ × ℤ ↦ x.1 * y.2 - x.2 * y.1)
      (fun x x' y ↦ by dsimp; ring)
      (fun c x y ↦ by dsimp; ring)
      (fun x y y' ↦ by dsimp; ring)
      (fun c x y ↦ by dsimp; ring)
  refine ⟨B, fun hSymm ↦ ?_⟩
  have h01 := mem_symmSubmodule_iff.mp hSymm (1, 0) (0, 1)
  norm_num [B] at h01

end LinearMap.BilinMap
