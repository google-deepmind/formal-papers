/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Tactic

/-!
# The Quantized Enveloping Algebra $U_q(\mathfrak{gl}_2)$

This file defines the quantized enveloping algebra `UqGl2 𝕜 q` over an arbitrary field `𝕜` with
parameter `q : 𝕜` by generators `E`, `F`, `K₁`, `K₁⁻¹`, `K₂`, `K₂⁻¹` and relations

* `K₁ K₁⁻¹ = K₁⁻¹ K₁ = 1`, `K₂ K₂⁻¹ = K₂⁻¹ K₂ = 1`, `K₁ K₂ = K₂ K₁`,
* `K₁ E = q E K₁`, `K₁ F = q⁻¹ F K₁`, `K₂ E = q⁻¹ E K₂`, `K₂ F = q F K₂`, and
* `E F - F E = (K₁ K₂⁻¹ - K₁⁻¹ K₂) / (q - q⁻¹)`.

It establishes the universal property `QuantumGroup.UqGl2.lift`, algebra-homomorphism
extensionality
`QuantumGroup.UqGl2.hom_ext`, algebraic induction `QuantumGroup.UqGl2.induction`, derived
commutation and unit-cancellation
laws, the two central elements `QuantumGroup.UqGl2.omega1` (`K₁ K₂`) and
`QuantumGroup.UqGl2.omega2` (the quantum Casimir
element), the quotient algebra `QuantumGroup.UqGl2.UqGl2Quot` modulo `K₁ K₂ - 1`, the quantum
`sl₂`-subalgebra
`QuantumGroup.UqGl2.sl2Subalgebra`, fundamental 2-dimensional and character representations,
nontriviality
witnesses, and the specialization at `q = RatFunc.X` over `RatFunc ℚ`.

## Main declarations

* `QuantumGroup.UqGl2.Generator`, `QuantumGroup.UqGl2.Rel`, `QuantumGroup.UqGl2`,
  `QuantumGroup.UqGl2.mkAlgHom`, `QuantumGroup.UqGl2.generator`, `QuantumGroup.UqGl2.e`,
  `QuantumGroup.UqGl2.f`, `QuantumGroup.UqGl2.k₁`, `QuantumGroup.UqGl2.k₁Inv`,
  `QuantumGroup.UqGl2.k₂`, `QuantumGroup.UqGl2.k₂Inv`: generators, defining
  relations, and quotient algebra presentation of $U_q(\mathfrak{gl}_2)$.
* `QuantumGroup.UqGl2.k₁Unit`, `QuantumGroup.UqGl2.k₂Unit`, `QuantumGroup.UqGl2.lift`,
  `QuantumGroup.UqGl2.hom_ext`, `QuantumGroup.UqGl2.induction`,
  `QuantumGroup.UqGl2.commute_of_commute_generators`: Cartan units, derived commutation rules,
  universal
  property, and induction.
* `QuantumGroup.UqGl2.omega1`, `QuantumGroup.UqGl2.omega2`,
  `QuantumGroup.UqGl2.omega2_eq_e_mul_f`, `QuantumGroup.UqGl2.omega1_mem_center`,
  `QuantumGroup.UqGl2.omega2_mem_center`: central elements of $U_q(\mathfrak{gl}_2)$.
* `QuantumGroup.UqGl2.UqGl2Quot`, `QuantumGroup.UqGl2.instIsTwoSidedQuotIdeal`,
  `QuantumGroup.UqGl2.quotMk`, `QuantumGroup.UqGl2.quotMk_k₁_mul_k₂`,
  `QuantumGroup.UqGl2.quotMk_k₂_eq_k₁Inv`, `QuantumGroup.UqGl2.quotMk_k₂Inv_eq_k₁`,
  `QuantumGroup.UqGl2.quotLift`,
  `QuantumGroup.UqGl2.quot_hom_ext`, `QuantumGroup.UqGl2.sl2Subalgebra`: quotient modulo `K₁ K₂
  - 1` and quantum
  $\mathfrak{sl}_2$ subalgebra.
* `QuantumGroup.UqGl2.evalFund`, `QuantumGroup.UqGl2.evalQuotFund`,
  `QuantumGroup.UqGl2.evalChar`, `QuantumGroup.UqGl2.evalQuotChar`,
  `QuantumGroup.UqGl2.instNontrivialUqGl2`, `QuantumGroup.UqGl2.instNontrivialUqGl2Quot`,
  `QuantumGroup.UqGl2.quotMk_k₁_notMem_map_sl2Subalgebra`, `QuantumGroup.UqGl2.ratFunc_X_ne_zero`,
  `QuantumGroup.UqGl2.ratFunc_X_sub_inv_ne_zero`, `QuantumGroup.UqGl2.nontrivial_uqGl2_ratFunc`:
  matrix and character
  representations, nontriviality, non-membership of `K₁` in the image of `sl2Subalgebra`, and
  rational-function field witnesses.

## References

* Pascal Baseilhac, *Freidel-Maillet type presentations of $U_q(sl_2)$*, arXiv:2106.11715 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QuantumGroup

namespace UqGl2

section Presentation

/-- The six generator labels of `UqGl2 𝕜 q`: raising `e`, lowering `f`, Cartan weights `k₁`,
`k₂`, and their formal inverses `k₁Inv`, `k₂Inv`. -/
inductive Generator
  | e
  | f
  | k₁
  | k₁Inv
  | k₂
  | k₂Inv
  deriving DecidableEq

/-- The defining relations of `UqGl2 𝕜 q` on the free `𝕜`-algebra on `Generator`. -/
inductive Rel {𝕜 : Type*} [Field 𝕜] (q : 𝕜) :
    FreeAlgebra 𝕜 Generator → FreeAlgebra 𝕜 Generator → Prop
  | k₁_mul_k₁Inv : Rel q (FreeAlgebra.ι 𝕜 .k₁ * FreeAlgebra.ι 𝕜 .k₁Inv) 1
  | k₁Inv_mul_k₁ : Rel q (FreeAlgebra.ι 𝕜 .k₁Inv * FreeAlgebra.ι 𝕜 .k₁) 1
  | k₂_mul_k₂Inv : Rel q (FreeAlgebra.ι 𝕜 .k₂ * FreeAlgebra.ι 𝕜 .k₂Inv) 1
  | k₂Inv_mul_k₂ : Rel q (FreeAlgebra.ι 𝕜 .k₂Inv * FreeAlgebra.ι 𝕜 .k₂) 1
  | k₁_mul_k₂ :
      Rel q (FreeAlgebra.ι 𝕜 .k₁ * FreeAlgebra.ι 𝕜 .k₂)
        (FreeAlgebra.ι 𝕜 .k₂ * FreeAlgebra.ι 𝕜 .k₁)
  | k₁_mul_e :
      Rel q (FreeAlgebra.ι 𝕜 .k₁ * FreeAlgebra.ι 𝕜 .e)
        (q • (FreeAlgebra.ι 𝕜 .e * FreeAlgebra.ι 𝕜 .k₁))
  | k₁_mul_f :
      Rel q (FreeAlgebra.ι 𝕜 .k₁ * FreeAlgebra.ι 𝕜 .f)
        (q⁻¹ • (FreeAlgebra.ι 𝕜 .f * FreeAlgebra.ι 𝕜 .k₁))
  | k₂_mul_e :
      Rel q (FreeAlgebra.ι 𝕜 .k₂ * FreeAlgebra.ι 𝕜 .e)
        (q⁻¹ • (FreeAlgebra.ι 𝕜 .e * FreeAlgebra.ι 𝕜 .k₂))
  | k₂_mul_f :
      Rel q (FreeAlgebra.ι 𝕜 .k₂ * FreeAlgebra.ι 𝕜 .f)
        (q • (FreeAlgebra.ι 𝕜 .f * FreeAlgebra.ι 𝕜 .k₂))
  | e_mul_f_sub_f_mul_e :
      Rel q (FreeAlgebra.ι 𝕜 .e * FreeAlgebra.ι 𝕜 .f - FreeAlgebra.ι 𝕜 .f * FreeAlgebra.ι 𝕜 .e)
        ((q - q⁻¹)⁻¹ •
          (FreeAlgebra.ι 𝕜 .k₁ * FreeAlgebra.ι 𝕜 .k₂Inv -
            FreeAlgebra.ι 𝕜 .k₁Inv * FreeAlgebra.ι 𝕜 .k₂))

end Presentation

end UqGl2

/-- The quantized enveloping algebra $U_q(\mathfrak{gl}_2)$ over a field `𝕜` with parameter
`q : 𝕜`, presented by generators `e`, `f`, `k₁`, `k₁Inv`, `k₂`, `k₂Inv` and the standard
$U_q(\mathfrak{gl}_2)$ relations. -/
def UqGl2 (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Type _ :=
  RingQuot (UqGl2.Rel (𝕜 := 𝕜) q)

/-- Ring structure on `UqGl2 𝕜 q` inherited from `RingQuot`. -/
instance (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Ring (UqGl2 𝕜 q) :=
  inferInstanceAs (Ring (RingQuot (UqGl2.Rel (𝕜 := 𝕜) q)))

/-- `𝕜`-algebra structure on `UqGl2 𝕜 q` inherited from `RingQuot`. -/
instance (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Algebra 𝕜 (UqGl2 𝕜 q) :=
  inferInstanceAs (Algebra 𝕜 (RingQuot (UqGl2.Rel (𝕜 := 𝕜) q)))

namespace UqGl2

section GeneratorsAndRelations

variable {𝕜 : Type*} [Field 𝕜] {q : 𝕜}

/-- The canonical quotient `𝕜`-algebra homomorphism from the free algebra to `UqGl2 𝕜 q`. -/
def mkAlgHom (q : 𝕜) : FreeAlgebra 𝕜 Generator →ₐ[𝕜] UqGl2 𝕜 q :=
  RingQuot.mkAlgHom 𝕜 (Rel (𝕜 := 𝕜) q)

/-- The image of a generator label in `UqGl2 𝕜 q`. -/
def generator (q : 𝕜) (g : Generator) : UqGl2 𝕜 q :=
  mkAlgHom q (FreeAlgebra.ι 𝕜 g)

/-- The quotient map takes a free generator to the corresponding generator of `UqGl2 𝕜 q`. -/
@[simp]
theorem mkAlgHom_ι (q : 𝕜) (g : Generator) :
    mkAlgHom q (FreeAlgebra.ι 𝕜 g) = generator q g := (rfl)

/-- The raising generator `E` of `UqGl2 𝕜 q`. -/
abbrev e (q : 𝕜) : UqGl2 𝕜 q := generator q .e

/-- The lowering generator `F` of `UqGl2 𝕜 q`. -/
abbrev f (q : 𝕜) : UqGl2 𝕜 q := generator q .f

/-- The first Cartan generator `K₁` of `UqGl2 𝕜 q`. -/
abbrev k₁ (q : 𝕜) : UqGl2 𝕜 q := generator q .k₁

/-- The inverse first Cartan generator `K₁⁻¹` of `UqGl2 𝕜 q`. -/
abbrev k₁Inv (q : 𝕜) : UqGl2 𝕜 q := generator q .k₁Inv

/-- The second Cartan generator `K₂` of `UqGl2 𝕜 q`. -/
abbrev k₂ (q : 𝕜) : UqGl2 𝕜 q := generator q .k₂

/-- The inverse second Cartan generator `K₂⁻¹` of `UqGl2 𝕜 q`. -/
abbrev k₂Inv (q : 𝕜) : UqGl2 𝕜 q := generator q .k₂Inv

private theorem mkAlgHom_rel {x y : FreeAlgebra 𝕜 Generator} (h : Rel (𝕜 := 𝕜) q x y) :
    mkAlgHom q x = mkAlgHom q y :=
  RingQuot.mkAlgHom_rel 𝕜 h

/-- `K₁` is a left inverse of `K₁⁻¹`. -/
@[simp]
theorem k₁_mul_k₁Inv : k₁ q * k₁Inv q = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_ι] using
    mkAlgHom_rel (Rel.k₁_mul_k₁Inv (𝕜 := 𝕜) (q := q))

/-- `K₁⁻¹` is a left inverse of `K₁`. -/
@[simp]
theorem k₁Inv_mul_k₁ : k₁Inv q * k₁ q = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_ι] using
    mkAlgHom_rel (Rel.k₁Inv_mul_k₁ (𝕜 := 𝕜) (q := q))

/-- `K₂` is a left inverse of `K₂⁻¹`. -/
@[simp]
theorem k₂_mul_k₂Inv : k₂ q * k₂Inv q = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_ι] using
    mkAlgHom_rel (Rel.k₂_mul_k₂Inv (𝕜 := 𝕜) (q := q))

/-- `K₂⁻¹` is a left inverse of `K₂`. -/
@[simp]
theorem k₂Inv_mul_k₂ : k₂Inv q * k₂ q = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_ι] using
    mkAlgHom_rel (Rel.k₂Inv_mul_k₂ (𝕜 := 𝕜) (q := q))

/-- The defining commutation relation `K₁ K₂ = K₂ K₁`. -/
theorem k₁_mul_k₂ : k₁ q * k₂ q = k₂ q * k₁ q := by
  simpa only [map_mul, mkAlgHom_ι] using
    mkAlgHom_rel (Rel.k₁_mul_k₂ (𝕜 := 𝕜) (q := q))

/-- The defining commutation relation `K₁ E = q E K₁`. -/
theorem k₁_mul_e : k₁ q * e q = q • (e q * k₁ q) := by
  simpa only [map_mul, map_smul, mkAlgHom_ι] using
    mkAlgHom_rel (Rel.k₁_mul_e (𝕜 := 𝕜) (q := q))

/-- The defining commutation relation `K₁ F = q⁻¹ F K₁`. -/
theorem k₁_mul_f : k₁ q * f q = q⁻¹ • (f q * k₁ q) := by
  simpa only [map_mul, map_smul, mkAlgHom_ι] using
    mkAlgHom_rel (Rel.k₁_mul_f (𝕜 := 𝕜) (q := q))

/-- The defining commutation relation `K₂ E = q⁻¹ E K₂`. -/
theorem k₂_mul_e : k₂ q * e q = q⁻¹ • (e q * k₂ q) := by
  simpa only [map_mul, map_smul, mkAlgHom_ι] using
    mkAlgHom_rel (Rel.k₂_mul_e (𝕜 := 𝕜) (q := q))

/-- The defining commutation relation `K₂ F = q F K₂`. -/
theorem k₂_mul_f : k₂ q * f q = q • (f q * k₂ q) := by
  simpa only [map_mul, map_smul, mkAlgHom_ι] using
    mkAlgHom_rel (Rel.k₂_mul_f (𝕜 := 𝕜) (q := q))

/-- The defining commutator relation `[E, F] = (K₁ K₂⁻¹ - K₁⁻¹ K₂) / (q - q⁻¹)`. -/
theorem e_mul_f_sub_f_mul_e :
    e q * f q - f q * e q = (q - q⁻¹)⁻¹ • (k₁ q * k₂Inv q - k₁Inv q * k₂ q) := by
  simpa only [map_sub, map_mul, map_smul, mkAlgHom_ι] using
    mkAlgHom_rel (Rel.e_mul_f_sub_f_mul_e (𝕜 := 𝕜) (q := q))

/-- The first Cartan generator `K₁`, packaged as a unit with inverse `K₁⁻¹`. -/
def k₁Unit (q : 𝕜) : (UqGl2 𝕜 q)ˣ where
  val := k₁ q
  inv := k₁Inv q
  val_inv := k₁_mul_k₁Inv
  inv_val := k₁Inv_mul_k₁

/-- The value of `k₁Unit q` is `K₁`. -/
@[simp]
theorem k₁Unit_val : (k₁Unit q : UqGl2 𝕜 q) = k₁ q := (rfl)

/-- The inverse of `k₁Unit q` has value `K₁⁻¹`. -/
@[simp]
theorem k₁Unit_inv : ↑(k₁Unit q)⁻¹ = k₁Inv q := (rfl)

/-- The second Cartan generator `K₂`, packaged as a unit with inverse `K₂⁻¹`. -/
def k₂Unit (q : 𝕜) : (UqGl2 𝕜 q)ˣ where
  val := k₂ q
  inv := k₂Inv q
  val_inv := k₂_mul_k₂Inv
  inv_val := k₂Inv_mul_k₂

/-- The value of `k₂Unit q` is `K₂`. -/
@[simp]
theorem k₂Unit_val : (k₂Unit q : UqGl2 𝕜 q) = k₂ q := (rfl)

/-- The inverse of `k₂Unit q` has value `K₂⁻¹`. -/
@[simp]
theorem k₂Unit_inv : ↑(k₂Unit q)⁻¹ = k₂Inv q := (rfl)

/-- Left multiplication by `K₁` cancels left multiplication by `K₁⁻¹`. -/
@[simp]
theorem k₁_mul_k₁Inv_mul (x : UqGl2 𝕜 q) : k₁ q * (k₁Inv q * x) = x :=
  Units.mul_inv_cancel_left (k₁Unit q) x

/-- Left multiplication by `K₁⁻¹` cancels left multiplication by `K₁`. -/
@[simp]
theorem k₁Inv_mul_k₁_mul (x : UqGl2 𝕜 q) : k₁Inv q * (k₁ q * x) = x :=
  Units.inv_mul_cancel_left (k₁Unit q) x

/-- Right multiplication by `K₁⁻¹` cancels right multiplication by `K₁`. -/
@[simp]
theorem mul_k₁_mul_k₁Inv (x : UqGl2 𝕜 q) : x * k₁ q * k₁Inv q = x :=
  Units.mul_inv_cancel_right x (k₁Unit q)

/-- Right multiplication by `K₁` cancels right multiplication by `K₁⁻¹`. -/
@[simp]
theorem mul_k₁Inv_mul_k₁ (x : UqGl2 𝕜 q) : x * k₁Inv q * k₁ q = x :=
  Units.inv_mul_cancel_right x (k₁Unit q)

/-- Left multiplication by `K₂` cancels left multiplication by `K₂⁻¹`. -/
@[simp]
theorem k₂_mul_k₂Inv_mul (x : UqGl2 𝕜 q) : k₂ q * (k₂Inv q * x) = x :=
  Units.mul_inv_cancel_left (k₂Unit q) x

/-- Left multiplication by `K₂⁻¹` cancels left multiplication by `K₂`. -/
@[simp]
theorem k₂Inv_mul_k₂_mul (x : UqGl2 𝕜 q) : k₂Inv q * (k₂ q * x) = x :=
  Units.inv_mul_cancel_left (k₂Unit q) x

/-- Right multiplication by `K₂⁻¹` cancels right multiplication by `K₂`. -/
@[simp]
theorem mul_k₂_mul_k₂Inv (x : UqGl2 𝕜 q) : x * k₂ q * k₂Inv q = x :=
  Units.mul_inv_cancel_right x (k₂Unit q)

/-- Right multiplication by `K₂` cancels right multiplication by `K₂⁻¹`. -/
@[simp]
theorem mul_k₂Inv_mul_k₂ (x : UqGl2 𝕜 q) : x * k₂Inv q * k₂ q = x :=
  Units.inv_mul_cancel_right x (k₂Unit q)

/-- At `q = 0`, the defining relation `K₁ E = 0 • E K₁` forces `E = 0`. -/
theorem e_zero : e (0 : 𝕜) = 0 := by
  rw [← k₁Inv_mul_k₁_mul (e (0 : 𝕜)), k₁_mul_e]
  simp

/-- At `q = 0`, the defining relation `K₁ F = 0⁻¹ • F K₁` forces `F = 0`. -/
theorem f_zero : f (0 : 𝕜) = 0 := by
  rw [← k₁Inv_mul_k₁_mul (f (0 : 𝕜)), k₁_mul_f]
  simp

/-- Derived commutation relation `E K₁⁻¹ = q K₁⁻¹ E`. -/
theorem e_mul_k₁Inv : e q * k₁Inv q = q • (k₁Inv q * e q) := by
  have h := (SemiconjBy.units_inv_symm_left (a := k₁Unit q) (x := e q) (y := q • e q)
    (by rw [SemiconjBy, k₁Unit_val, k₁_mul_e, smul_mul_assoc])).eq
  rw [k₁Unit_inv, mul_smul_comm] at h
  exact h.symm

/-- Derived commutation relation `K₁⁻¹ E = q⁻¹ E K₁⁻¹`. -/
theorem k₁Inv_mul_e : k₁Inv q * e q = q⁻¹ • (e q * k₁Inv q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [e_zero]
  · rw [e_mul_k₁Inv, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- Derived commutation relation `E K₁ = q⁻¹ K₁ E`. -/
theorem e_mul_k₁ : e q * k₁ q = q⁻¹ • (k₁ q * e q) := by
  calc e q * k₁ q = k₁ q * (k₁Inv q * e q) * k₁ q := by rw [k₁_mul_k₁Inv_mul]
    _ = q⁻¹ • (k₁ q * e q) := by
      rw [k₁Inv_mul_e, mul_smul_comm, smul_mul_assoc]
      simp only [mul_assoc, k₁Inv_mul_k₁, mul_one]

/-- Derived commutation relation `F K₁⁻¹ = q⁻¹ K₁⁻¹ F`. -/
theorem f_mul_k₁Inv : f q * k₁Inv q = q⁻¹ • (k₁Inv q * f q) := by
  have h := (SemiconjBy.units_inv_symm_left (a := k₁Unit q) (x := f q) (y := q⁻¹ • f q)
    (by rw [SemiconjBy, k₁Unit_val, k₁_mul_f, smul_mul_assoc])).eq
  rw [k₁Unit_inv, mul_smul_comm] at h
  exact h.symm

/-- Derived commutation relation `K₁⁻¹ F = q F K₁⁻¹`. -/
theorem k₁Inv_mul_f : k₁Inv q * f q = q • (f q * k₁Inv q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [f_zero]
  · rw [f_mul_k₁Inv, smul_smul, mul_inv_cancel₀ hq, one_smul]

/-- Derived commutation relation `F K₁ = q K₁ F`. -/
theorem f_mul_k₁ : f q * k₁ q = q • (k₁ q * f q) := by
  calc f q * k₁ q = k₁ q * (k₁Inv q * f q) * k₁ q := by rw [k₁_mul_k₁Inv_mul]
    _ = q • (k₁ q * f q) := by
      rw [k₁Inv_mul_f, mul_smul_comm, smul_mul_assoc]
      simp only [mul_assoc, k₁Inv_mul_k₁, mul_one]

/-- Derived commutation relation `E K₂⁻¹ = q⁻¹ K₂⁻¹ E`. -/
theorem e_mul_k₂Inv : e q * k₂Inv q = q⁻¹ • (k₂Inv q * e q) := by
  have h := (SemiconjBy.units_inv_symm_left (a := k₂Unit q) (x := e q) (y := q⁻¹ • e q)
    (by rw [SemiconjBy, k₂Unit_val, k₂_mul_e, smul_mul_assoc])).eq
  rw [k₂Unit_inv, mul_smul_comm] at h
  exact h.symm

/-- Derived commutation relation `K₂⁻¹ E = q E K₂⁻¹`. -/
theorem k₂Inv_mul_e : k₂Inv q * e q = q • (e q * k₂Inv q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [e_zero]
  · rw [e_mul_k₂Inv, smul_smul, mul_inv_cancel₀ hq, one_smul]

/-- Derived commutation relation `E K₂ = q K₂ E`. -/
theorem e_mul_k₂ : e q * k₂ q = q • (k₂ q * e q) := by
  calc e q * k₂ q = k₂ q * (k₂Inv q * e q) * k₂ q := by rw [k₂_mul_k₂Inv_mul]
    _ = q • (k₂ q * e q) := by
      rw [k₂Inv_mul_e, mul_smul_comm, smul_mul_assoc]
      simp only [mul_assoc, k₂Inv_mul_k₂, mul_one]

/-- Derived commutation relation `F K₂⁻¹ = q K₂⁻¹ F`. -/
theorem f_mul_k₂Inv : f q * k₂Inv q = q • (k₂Inv q * f q) := by
  have h := (SemiconjBy.units_inv_symm_left (a := k₂Unit q) (x := f q) (y := q • f q)
    (by rw [SemiconjBy, k₂Unit_val, k₂_mul_f, smul_mul_assoc])).eq
  rw [k₂Unit_inv, mul_smul_comm] at h
  exact h.symm

/-- Derived commutation relation `K₂⁻¹ F = q⁻¹ F K₂⁻¹`. -/
theorem k₂Inv_mul_f : k₂Inv q * f q = q⁻¹ • (f q * k₂Inv q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [f_zero]
  · rw [f_mul_k₂Inv, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- Derived commutation relation `F K₂ = q⁻¹ K₂ F`. -/
theorem f_mul_k₂ : f q * k₂ q = q⁻¹ • (k₂ q * f q) := by
  calc f q * k₂ q = k₂ q * (k₂Inv q * f q) * k₂ q := by rw [k₂_mul_k₂Inv_mul]
    _ = q⁻¹ • (k₂ q * f q) := by
      rw [k₂Inv_mul_f, mul_smul_comm, smul_mul_assoc]
      simp only [mul_assoc, k₂Inv_mul_k₂, mul_one]

/-- Cartan commutation relation `K₁ K₂⁻¹ = K₂⁻¹ K₁`. -/
theorem k₁_mul_k₂Inv : k₁ q * k₂Inv q = k₂Inv q * k₁ q := by
  have h : Commute (k₁ q) (k₂Unit q : UqGl2 𝕜 q) := by
    rw [Commute, SemiconjBy, k₂Unit_val]
    exact k₁_mul_k₂
  exact h.units_inv_right.eq

/-- Cartan commutation relation `K₁⁻¹ K₂ = K₂ K₁⁻¹`. -/
theorem k₁Inv_mul_k₂ : k₁Inv q * k₂ q = k₂ q * k₁Inv q := by
  have h : Commute (k₁Unit q : UqGl2 𝕜 q) (k₂ q) := by
    rw [Commute, SemiconjBy, k₁Unit_val]
    exact k₁_mul_k₂
  exact h.units_inv_left.eq

/-- Cartan commutation relation `K₁⁻¹ K₂⁻¹ = K₂⁻¹ K₁⁻¹`. -/
theorem k₁Inv_mul_k₂Inv : k₁Inv q * k₂Inv q = k₂Inv q * k₁Inv q := by
  have h : Commute (k₁Inv q) (k₂Unit q : UqGl2 𝕜 q) := by
    rw [Commute, SemiconjBy, k₂Unit_val]
    exact k₁Inv_mul_k₂
  exact h.units_inv_right.eq

/-- Cartan commutation relation `K₂⁻¹ K₁ = K₁ K₂⁻¹`. -/
theorem k₂Inv_mul_k₁ : k₂Inv q * k₁ q = k₁ q * k₂Inv q :=
  k₁_mul_k₂Inv.symm

/-- Cartan commutation relation `K₂ K₁⁻¹ = K₁⁻¹ K₂`. -/
theorem k₂_mul_k₁Inv : k₂ q * k₁Inv q = k₁Inv q * k₂ q :=
  k₁Inv_mul_k₂.symm

end GeneratorsAndRelations

section UniversalProperty

variable {𝕜 : Type*} [Field 𝕜] {q : 𝕜}

/-- Universal property of `UqGl2 𝕜 q`: six elements in a `𝕜`-algebra `B` satisfying the
defining relations induce a `𝕜`-algebra homomorphism `UqGl2 𝕜 q →ₐ[𝕜] B`. -/
def lift {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (ve vf vk₁ vk₁Inv vk₂ vk₂Inv : B)
    (hk₁ : vk₁ * vk₁Inv = 1) (hk₁' : vk₁Inv * vk₁ = 1)
    (hk₂ : vk₂ * vk₂Inv = 1) (hk₂' : vk₂Inv * vk₂ = 1)
    (hk₁₂ : vk₁ * vk₂ = vk₂ * vk₁)
    (hk₁e : vk₁ * ve = q • (ve * vk₁)) (hk₁f : vk₁ * vf = q⁻¹ • (vf * vk₁))
    (hk₂e : vk₂ * ve = q⁻¹ • (ve * vk₂)) (hk₂f : vk₂ * vf = q • (vf * vk₂))
    (hef : ve * vf - vf * ve = (q - q⁻¹)⁻¹ • (vk₁ * vk₂Inv - vk₁Inv * vk₂)) :
    UqGl2 𝕜 q →ₐ[𝕜] B :=
  RingQuot.liftAlgHom 𝕜 ⟨FreeAlgebra.lift 𝕜
    (fun | .e => ve | .f => vf | .k₁ => vk₁ | .k₁Inv => vk₁Inv | .k₂ => vk₂ | .k₂Inv => vk₂Inv),
    by
      rintro _ _ h
      cases h with
      | k₁_mul_k₁Inv => simpa only [map_mul, map_one, FreeAlgebra.lift_ι_apply] using hk₁
      | k₁Inv_mul_k₁ => simpa only [map_mul, map_one, FreeAlgebra.lift_ι_apply] using hk₁'
      | k₂_mul_k₂Inv => simpa only [map_mul, map_one, FreeAlgebra.lift_ι_apply] using hk₂
      | k₂Inv_mul_k₂ => simpa only [map_mul, map_one, FreeAlgebra.lift_ι_apply] using hk₂'
      | k₁_mul_k₂ => simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hk₁₂
      | k₁_mul_e => simpa only [map_mul, map_smul, FreeAlgebra.lift_ι_apply] using hk₁e
      | k₁_mul_f => simpa only [map_mul, map_smul, FreeAlgebra.lift_ι_apply] using hk₁f
      | k₂_mul_e => simpa only [map_mul, map_smul, FreeAlgebra.lift_ι_apply] using hk₂e
      | k₂_mul_f => simpa only [map_mul, map_smul, FreeAlgebra.lift_ι_apply] using hk₂f
      | e_mul_f_sub_f_mul_e =>
        simpa only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply] using hef⟩

variable {B : Type*} [Ring B] [Algebra 𝕜 B]

@[simp]
theorem lift_e (q : 𝕜) (ve vf vk₁ vk₁Inv vk₂ vk₂Inv : B)
    (hk₁ hk₁' hk₂ hk₂' hk₁₂ hk₁e hk₁f hk₂e hk₂f hef) :
    lift q ve vf vk₁ vk₁Inv vk₂ vk₂Inv hk₁ hk₁' hk₂ hk₂' hk₁₂ hk₁e hk₁f hk₂e hk₂f hef (e q) =
      ve :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp]
theorem lift_f (q : 𝕜) (ve vf vk₁ vk₁Inv vk₂ vk₂Inv : B)
    (hk₁ hk₁' hk₂ hk₂' hk₁₂ hk₁e hk₁f hk₂e hk₂f hef) :
    lift q ve vf vk₁ vk₁Inv vk₂ vk₂Inv hk₁ hk₁' hk₂ hk₂' hk₁₂ hk₁e hk₁f hk₂e hk₂f hef (f q) =
      vf :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp]
theorem lift_k₁ (q : 𝕜) (ve vf vk₁ vk₁Inv vk₂ vk₂Inv : B)
    (hk₁ hk₁' hk₂ hk₂' hk₁₂ hk₁e hk₁f hk₂e hk₂f hef) :
    lift q ve vf vk₁ vk₁Inv vk₂ vk₂Inv hk₁ hk₁' hk₂ hk₂' hk₁₂ hk₁e hk₁f hk₂e hk₂f hef (k₁ q) =
      vk₁ :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp]
theorem lift_k₁Inv (q : 𝕜) (ve vf vk₁ vk₁Inv vk₂ vk₂Inv : B)
    (hk₁ hk₁' hk₂ hk₂' hk₁₂ hk₁e hk₁f hk₂e hk₂f hef) :
    lift q ve vf vk₁ vk₁Inv vk₂ vk₂Inv hk₁ hk₁' hk₂ hk₂' hk₁₂ hk₁e hk₁f hk₂e hk₂f hef
        (k₁Inv q) =
      vk₁Inv :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp]
theorem lift_k₂ (q : 𝕜) (ve vf vk₁ vk₁Inv vk₂ vk₂Inv : B)
    (hk₁ hk₁' hk₂ hk₂' hk₁₂ hk₁e hk₁f hk₂e hk₂f hef) :
    lift q ve vf vk₁ vk₁Inv vk₂ vk₂Inv hk₁ hk₁' hk₂ hk₂' hk₁₂ hk₁e hk₁f hk₂e hk₂f hef (k₂ q) =
      vk₂ :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp]
theorem lift_k₂Inv (q : 𝕜) (ve vf vk₁ vk₁Inv vk₂ vk₂Inv : B)
    (hk₁ hk₁' hk₂ hk₂' hk₁₂ hk₁e hk₁f hk₂e hk₂f hef) :
    lift q ve vf vk₁ vk₁Inv vk₂ vk₂Inv hk₁ hk₁' hk₂ hk₂' hk₁₂ hk₁e hk₁f hk₂e hk₂f hef
        (k₂Inv q) =
      vk₂Inv :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Two `𝕜`-algebra homomorphisms out of `UqGl2 𝕜 q` agreeing on `E`, `F`, `K₁`, and `K₂` are
equal; agreement on `K₁⁻¹` and `K₂⁻¹` is automatic. -/
@[ext high]
theorem hom_ext {F G : UqGl2 𝕜 q →ₐ[𝕜] B}
    (he : F (e q) = G (e q)) (hf : F (f q) = G (f q))
    (hk₁ : F (k₁ q) = G (k₁ q)) (hk₂ : F (k₂ q) = G (k₂ q)) : F = G := by
  have hk₁Inv : F (k₁Inv q) = G (k₁Inv q) :=
    left_inv_eq_right_inv (a := G (k₁ q)) (by rw [← hk₁, ← map_mul, k₁Inv_mul_k₁, map_one])
      (by rw [← map_mul, k₁_mul_k₁Inv, map_one])
  have hk₂Inv : F (k₂Inv q) = G (k₂Inv q) :=
    left_inv_eq_right_inv (a := G (k₂ q)) (by rw [← hk₂, ← map_mul, k₂Inv_mul_k₂, map_one])
      (by rw [← map_mul, k₂_mul_k₂Inv, map_one])
  apply RingQuot.ringQuot_ext' 𝕜 F G
  apply FreeAlgebra.hom_ext
  funext g
  cases g <;> assumption

/-- The six presentation generators generate `UqGl2 𝕜 q` as a `𝕜`-algebra. -/
theorem adjoin_range_generator (q : 𝕜) :
    Algebra.adjoin 𝕜 (Set.range (generator q)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
  have h : FreeAlgebra.lift 𝕜 (generator q) = mkAlgHom q := by
    apply FreeAlgebra.hom_ext
    funext g
    simp
  rw [h, AlgHom.range_eq_top]
  exact RingQuot.mkAlgHom_surjective 𝕜 (Rel (𝕜 := 𝕜) q)

/-- Algebraic induction principle for `UqGl2 𝕜 q`: a property holding on scalars and the six
generators, and closed under multiplication and addition, holds everywhere. -/
@[elab_as_elim]
theorem induction {C : UqGl2 𝕜 q → Prop}
    (algebraMap : ∀ c, C (algebraMap 𝕜 (UqGl2 𝕜 q) c))
    (generator : ∀ g, C (generator q g))
    (mul : ∀ a b, C a → C b → C (a * b))
    (add : ∀ a b, C a → C b → C (a + b)) (a : UqGl2 𝕜 q) : C a := by
  have ha : a ∈ Algebra.adjoin 𝕜 (Set.range (UqGl2.generator q)) := by
    rw [adjoin_range_generator]
    exact Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact generator g
  | algebraMap c => exact algebraMap c
  | add x y _ _ hx hy => exact add x y hx hy
  | mul x y _ _ hx hy => exact mul x y hx hy

/-- An element of `UqGl2 𝕜 q` commuting with `E`, `F`, `K₁`, and `K₂` is central; commutation
with `K₁⁻¹` and `K₂⁻¹` is automatic. -/
theorem commute_of_commute_generators {z : UqGl2 𝕜 q}
    (he : Commute (e q) z) (hf : Commute (f q) z)
    (hk₁ : Commute (k₁ q) z) (hk₂ : Commute (k₂ q) z) (a : UqGl2 𝕜 q) : Commute a z := by
  have hk₁Inv : Commute (k₁Inv q) z := by
    rw [← k₁Unit_inv]
    exact Commute.units_inv_left (by rwa [k₁Unit_val])
  have hk₂Inv : Commute (k₂Inv q) z := by
    rw [← k₂Unit_inv]
    exact Commute.units_inv_left (by rwa [k₂Unit_val])
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (R := 𝕜)
    (s := Set.range (generator q)) ?_ ?_).symm
  · rw [adjoin_range_generator]
    exact Algebra.mem_top
  · rintro _ ⟨g, rfl⟩
    cases g
    exacts [he.symm, hf.symm, hk₁.symm, hk₁Inv.symm, hk₂.symm, hk₂Inv.symm]

end UniversalProperty

section Center

variable {𝕜 : Type*} [Field 𝕜] {q : 𝕜}

/-- The first central element `Ω₁ = K₁ K₂` of `UqGl2 𝕜 q`. -/
def omega1 (q : 𝕜) : UqGl2 𝕜 q :=
  k₁ q * k₂ q

/-- Defining formula for `omega1`. -/
theorem omega1_def (q : 𝕜) : omega1 q = k₁ q * k₂ q := (rfl)

/-- The quantum Casimir element `Ω₂ = F E + (q K₁ K₂⁻¹ + q⁻¹ K₁⁻¹ K₂) / (q - q⁻¹)²`
of `UqGl2 𝕜 q`. -/
def omega2 (q : 𝕜) : UqGl2 𝕜 q :=
  f q * e q + ((q - q⁻¹) ^ 2)⁻¹ • (q • (k₁ q * k₂Inv q) + q⁻¹ • (k₁Inv q * k₂ q))

/-- Defining formula for `omega2`. -/
theorem omega2_def (q : 𝕜) :
    omega2 q =
      f q * e q + ((q - q⁻¹) ^ 2)⁻¹ • (q • (k₁ q * k₂Inv q) + q⁻¹ • (k₁Inv q * k₂ q)) := (rfl)

private lemma ne_zero_of_sub_inv_ne_zero (h : q - q⁻¹ ≠ 0) : q ≠ 0 := by
  rintro rfl
  simp at h

/-- Alternate normal-ordered form `Ω₂ = E F + (q⁻¹ K₁ K₂⁻¹ + q K₁⁻¹ K₂) / (q - q⁻¹)²`. -/
theorem omega2_eq_e_mul_f :
    omega2 q =
      e q * f q + ((q - q⁻¹) ^ 2)⁻¹ • (q⁻¹ • (k₁ q * k₂Inv q) + q • (k₁Inv q * k₂ q)) := by
  rw [omega2_def, eq_add_of_sub_eq' (e_mul_f_sub_f_mul_e (q := q))]
  match_scalars
  · rfl
  all_goals
    rcases eq_or_ne (q - q⁻¹) 0 with hd | hd
    · simp [hd]
    · have hq := ne_zero_of_sub_inv_ne_zero hd
      field_simp
      ring

private lemma commute_e_omega1 : Commute (e q) (omega1 q) := by
  rw [Commute, SemiconjBy, omega1_def]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [e_zero]
  · calc e q * (k₁ q * k₂ q) = (e q * k₁ q) * k₂ q := (mul_assoc _ _ _).symm
      _ = q⁻¹ • (k₁ q * (e q * k₂ q)) := by rw [e_mul_k₁, smul_mul_assoc, mul_assoc]
      _ = (q⁻¹ * q) • (k₁ q * k₂ q * e q) := by
        rw [e_mul_k₂, mul_smul_comm, smul_smul, mul_assoc]
      _ = (k₁ q * k₂ q) * e q := by rw [inv_mul_cancel₀ hq, one_smul]

private lemma commute_f_omega1 : Commute (f q) (omega1 q) := by
  rw [Commute, SemiconjBy, omega1_def]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [f_zero]
  · calc f q * (k₁ q * k₂ q) = (f q * k₁ q) * k₂ q := (mul_assoc _ _ _).symm
      _ = q • (k₁ q * (f q * k₂ q)) := by rw [f_mul_k₁, smul_mul_assoc, mul_assoc]
      _ = (q * q⁻¹) • (k₁ q * k₂ q * f q) := by
        rw [f_mul_k₂, mul_smul_comm, smul_smul, mul_assoc]
      _ = (k₁ q * k₂ q) * f q := by rw [mul_inv_cancel₀ hq, one_smul]

/-- Every element of `UqGl2 𝕜 q` commutes with `omega1 q`. -/
theorem commute_omega1 (a : UqGl2 𝕜 q) : Commute a (omega1 q) := by
  refine commute_of_commute_generators commute_e_omega1 commute_f_omega1 ?_ ?_ a
  · calc k₁ q * (k₁ q * k₂ q) = k₁ q * (k₂ q * k₁ q) := by rw [k₁_mul_k₂]
      _ = (k₁ q * k₂ q) * k₁ q := (mul_assoc _ _ _).symm
  · calc k₂ q * (k₁ q * k₂ q) = (k₂ q * k₁ q) * k₂ q := (mul_assoc _ _ _).symm
      _ = (k₁ q * k₂ q) * k₂ q := by rw [← k₁_mul_k₂]

/-- The element `omega1 q = K₁ K₂` lies in the center of `UqGl2 𝕜 q`. -/
theorem omega1_mem_center : omega1 q ∈ Subalgebra.center 𝕜 (UqGl2 𝕜 q) :=
  Subalgebra.mem_center_iff.mpr fun a ↦ (commute_omega1 a).eq

private lemma k₁_mul_k₂Inv_mul_e :
    (k₁ q * k₂Inv q) * e q = q ^ 2 • (e q * (k₁ q * k₂Inv q)) := by
  rw [mul_assoc, k₂Inv_mul_e, mul_smul_comm, ← mul_assoc, k₁_mul_e, smul_mul_assoc, smul_smul,
    sq, mul_assoc]

private lemma k₁Inv_mul_k₂_mul_e :
    (k₁Inv q * k₂ q) * e q = q⁻¹ ^ 2 • (e q * (k₁Inv q * k₂ q)) := by
  rw [mul_assoc, k₂_mul_e, mul_smul_comm, ← mul_assoc, k₁Inv_mul_e, smul_mul_assoc, smul_smul,
    sq, mul_assoc]

private lemma k₁_mul_k₂Inv_mul_f :
    (k₁ q * k₂Inv q) * f q = q⁻¹ ^ 2 • (f q * (k₁ q * k₂Inv q)) := by
  rw [mul_assoc, k₂Inv_mul_f, mul_smul_comm, ← mul_assoc, k₁_mul_f, smul_mul_assoc, smul_smul,
    sq, mul_assoc]

private lemma k₁Inv_mul_k₂_mul_f :
    (k₁Inv q * k₂ q) * f q = q ^ 2 • (f q * (k₁Inv q * k₂ q)) := by
  rw [mul_assoc, k₂_mul_f, mul_smul_comm, ← mul_assoc, k₁Inv_mul_f, smul_mul_assoc, smul_smul,
    sq, mul_assoc]

private lemma commute_k₁_omega2 : Commute (k₁ q) (omega2 q) := by
  have hfe : Commute (k₁ q) (f q * e q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [e_zero, f_zero]
    · rw [Commute, SemiconjBy, ← mul_assoc, k₁_mul_f, smul_mul_assoc, mul_assoc, k₁_mul_e,
        mul_smul_comm, smul_smul, inv_mul_cancel₀ hq, one_smul, mul_assoc]
  have hc1 : Commute (k₁ q) (k₁ q * k₂Inv q) := by
    calc k₁ q * (k₁ q * k₂Inv q) = k₁ q * (k₂Inv q * k₁ q) := by rw [k₁_mul_k₂Inv]
      _ = (k₁ q * k₂Inv q) * k₁ q := (mul_assoc _ _ _).symm
  have hc2 : Commute (k₁ q) (k₁Inv q * k₂ q) := by
    calc k₁ q * (k₁Inv q * k₂ q) = k₂ q := by rw [k₁_mul_k₁Inv_mul]
      _ = k₂ q * (k₁Inv q * k₁ q) := by rw [k₁Inv_mul_k₁, mul_one]
      _ = (k₁Inv q * k₂ q) * k₁ q := by rw [← mul_assoc, ← k₁Inv_mul_k₂]
  rw [omega2_def]
  exact hfe.add_right (((hc1.smul_right q).add_right (hc2.smul_right q⁻¹)).smul_right _)

private lemma commute_k₂_omega2 : Commute (k₂ q) (omega2 q) := by
  have hfe : Commute (k₂ q) (f q * e q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [e_zero, f_zero]
    · rw [Commute, SemiconjBy, ← mul_assoc, k₂_mul_f, smul_mul_assoc, mul_assoc, k₂_mul_e,
        mul_smul_comm, smul_smul, mul_inv_cancel₀ hq, one_smul, mul_assoc]
  have hc1 : Commute (k₂ q) (k₁ q * k₂Inv q) := by
    calc k₂ q * (k₁ q * k₂Inv q) = (k₂ q * k₁ q) * k₂Inv q := (mul_assoc _ _ _).symm
      _ = (k₁ q * k₂ q) * k₂Inv q := by rw [← k₁_mul_k₂]
      _ = k₁ q := by rw [mul_assoc, k₂_mul_k₂Inv, mul_one]
      _ = (k₁ q * k₂Inv q) * k₂ q := by rw [mul_assoc, k₂Inv_mul_k₂, mul_one]
  have hc2 : Commute (k₂ q) (k₁Inv q * k₂ q) := by
    calc k₂ q * (k₁Inv q * k₂ q) = (k₂ q * k₁Inv q) * k₂ q := (mul_assoc _ _ _).symm
      _ = (k₁Inv q * k₂ q) * k₂ q := by rw [k₂_mul_k₁Inv]
  rw [omega2_def]
  exact hfe.add_right (((hc1.smul_right q).add_right (hc2.smul_right q⁻¹)).smul_right _)

private lemma commute_e_omega2 : Commute (e q) (omega2 q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [omega2_def, e_zero, f_zero]
  · rw [Commute, SemiconjBy, omega2_def, mul_add, add_mul, ← mul_assoc,
      eq_add_of_sub_eq' (e_mul_f_sub_f_mul_e (q := q))]
    simp only [add_mul, sub_mul, smul_mul_assoc, mul_add, mul_smul_comm, k₁_mul_k₂Inv_mul_e,
      k₁Inv_mul_k₂_mul_e]
    match_scalars
    · rfl
    all_goals
      rcases eq_or_ne (q - q⁻¹) 0 with hd | hd
      · simp [hd]
      · field_simp
        ring

private lemma commute_f_omega2 : Commute (f q) (omega2 q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [omega2_def, e_zero, f_zero]
  · have hfe : f q * e q = e q * f q - (q - q⁻¹)⁻¹ • (k₁ q * k₂Inv q - k₁Inv q * k₂ q) := by
      rw [← e_mul_f_sub_f_mul_e]
      abel
    rw [Commute, SemiconjBy, omega2_eq_e_mul_f, mul_add, add_mul, ← mul_assoc, hfe]
    simp only [add_mul, sub_mul, smul_mul_assoc, mul_add, mul_smul_comm, k₁_mul_k₂Inv_mul_f,
      k₁Inv_mul_k₂_mul_f]
    match_scalars
    · rfl
    all_goals
      rcases eq_or_ne (q - q⁻¹) 0 with hd | hd
      · simp [hd]
      · field_simp
        ring

/-- Every element of `UqGl2 𝕜 q` commutes with `omega2 q`. -/
theorem commute_omega2 (a : UqGl2 𝕜 q) : Commute a (omega2 q) :=
  commute_of_commute_generators commute_e_omega2 commute_f_omega2 commute_k₁_omega2
    commute_k₂_omega2 a

/-- The quantum Casimir element `omega2 q` lies in the center of `UqGl2 𝕜 q`. -/
theorem omega2_mem_center : omega2 q ∈ Subalgebra.center 𝕜 (UqGl2 𝕜 q) :=
  Subalgebra.mem_center_iff.mpr fun a ↦ (commute_omega2 a).eq

end Center

section QuotientAndSubalgebra

/-- The central quotient `UqGl2 𝕜 q ⧸ (K₁ K₂ - 1)`, where `K₂` becomes `K₁⁻¹`. -/
abbrev UqGl2Quot (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Type _ :=
  UqGl2 𝕜 q ⧸ Ideal.span {k₁ q * k₂ q - 1}

/-- The quantum `sl₂`-subalgebra of `UqGl2 𝕜 q`, generated by `E`, `F`, `K₁ K₂⁻¹`, and `K₁⁻¹ K₂`.
-/
def sl2Subalgebra (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Subalgebra 𝕜 (UqGl2 𝕜 q) :=
  Algebra.adjoin 𝕜 {e q, f q, k₁ q * k₂Inv q, k₁Inv q * k₂ q}

/-- Defining formula for `sl2Subalgebra`. -/
theorem sl2Subalgebra_def (𝕜 : Type*) [Field 𝕜] (q : 𝕜) :
    sl2Subalgebra 𝕜 q = Algebra.adjoin 𝕜 {e q, f q, k₁ q * k₂Inv q, k₁Inv q * k₂ q} := (rfl)

section

variable {𝕜 : Type*} [Field 𝕜] {q : 𝕜}

/-- Since `K₁ K₂ - 1` is central, the left ideal spanned by `K₁ K₂ - 1` is two-sided. -/
instance instIsTwoSidedQuotIdeal (q : 𝕜) :
    (Ideal.span {k₁ q * k₂ q - 1}).IsTwoSided := by
  refine ⟨fun {x} b hx ↦ ?_⟩
  induction hx using Submodule.span_induction with
  | mem s hs =>
    rcases hs with rfl
    have hsc : k₁ q * k₂ q - 1 ∈ Subalgebra.center 𝕜 (UqGl2 𝕜 q) :=
      sub_mem omega1_mem_center (one_mem _)
    rw [← Subalgebra.mem_center_iff.mp hsc b]
    exact Ideal.mul_mem_left _ b (Ideal.subset_span rfl)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ a hx

/-- The canonical quotient `𝕜`-algebra homomorphism from `UqGl2 𝕜 q` to `UqGl2Quot 𝕜 q`. -/
def quotMk (q : 𝕜) : UqGl2 𝕜 q →ₐ[𝕜] UqGl2Quot 𝕜 q :=
  Ideal.Quotient.mkₐ 𝕜 (Ideal.span {k₁ q * k₂ q - 1})

/-- The quotient map `quotMk q` is surjective. -/
theorem quotMk_surjective (q : 𝕜) : Function.Surjective (quotMk q) :=
  Ideal.Quotient.mkₐ_surjective 𝕜 _

/-- In `UqGl2Quot 𝕜 q`, the product of `K₁` and `K₂` equals `1`. -/
theorem quotMk_k₁_mul_k₂ (q : 𝕜) : quotMk q (k₁ q) * quotMk q (k₂ q) = 1 := by
  have hmem : k₁ q * k₂ q - 1 ∈ Ideal.span {k₁ q * k₂ q - 1} := Ideal.subset_span rfl
  have hz : quotMk q (k₁ q * k₂ q - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_mul, map_one, sub_eq_zero] at hz
  exact hz

/-- In `UqGl2Quot 𝕜 q`, `K₂` equals `K₁⁻¹`. -/
theorem quotMk_k₂_eq_k₁Inv (q : 𝕜) : quotMk q (k₂ q) = quotMk q (k₁Inv q) :=
  (left_inv_eq_right_inv (a := quotMk q (k₁ q))
    (by rw [← map_mul, k₁Inv_mul_k₁, map_one]) (quotMk_k₁_mul_k₂ q)).symm

/-- In `UqGl2Quot 𝕜 q`, `K₂⁻¹` equals `K₁`. -/
theorem quotMk_k₂Inv_eq_k₁ (q : 𝕜) : quotMk q (k₂Inv q) = quotMk q (k₁ q) := by
  calc quotMk q (k₂Inv q) = quotMk q (k₂Inv q) * (quotMk q (k₂ q) * quotMk q (k₁ q)) := by
        rw [← map_mul, ← k₁_mul_k₂, map_mul, quotMk_k₁_mul_k₂, mul_one]
    _ = quotMk q (k₁ q) := by rw [← mul_assoc, ← map_mul, k₂Inv_mul_k₂, map_one, one_mul]

/-- Universal property of `UqGl2Quot 𝕜 q`: an algebra homomorphism out of `UqGl2 𝕜 q` sending
`K₁ K₂` to `1` descends uniquely to `UqGl2Quot 𝕜 q`. -/
def quotLift {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (φ : UqGl2 𝕜 q →ₐ[𝕜] B)
    (hφ : φ (k₁ q) * φ (k₂ q) = 1) : UqGl2Quot 𝕜 q →ₐ[𝕜] B :=
  Ideal.Quotient.liftₐ (Ideal.span {k₁ q * k₂ q - 1}) φ fun a ha ↦ by
    induction ha using Submodule.span_induction with
    | mem s hs =>
      rcases hs with rfl
      rw [map_sub, map_mul, map_one, hφ, sub_self]
    | zero => exact map_zero φ
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]

/-- Evaluating `quotLift` along `quotMk` recovers the original homomorphism. -/
@[simp]
theorem quotLift_quotMk {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (φ : UqGl2 𝕜 q →ₐ[𝕜] B)
    (hφ : φ (k₁ q) * φ (k₂ q) = 1) (x : UqGl2 𝕜 q) :
    quotLift q φ hφ (quotMk q x) = φ x :=
  (rfl)

/-- Two `𝕜`-algebra homomorphisms out of `UqGl2Quot 𝕜 q` agreeing on the images of `E`, `F`,
and `K₁` are equal. -/
@[ext high]
theorem quot_hom_ext {B : Type*} [Ring B] [Algebra 𝕜 B] {F G : UqGl2Quot 𝕜 q →ₐ[𝕜] B}
    (he : F (quotMk q (e q)) = G (quotMk q (e q)))
    (hf : F (quotMk q (f q)) = G (quotMk q (f q)))
    (hk₁ : F (quotMk q (k₁ q)) = G (quotMk q (k₁ q))) : F = G := by
  apply Ideal.Quotient.algHom_ext 𝕜
  apply hom_ext he hf hk₁
  change F (quotMk q (k₂ q)) = G (quotMk q (k₂ q))
  rw [quotMk_k₂_eq_k₁Inv]
  exact left_inv_eq_right_inv (a := G (quotMk q (k₁ q)))
    (by rw [← hk₁, ← map_mul, ← map_mul, k₁Inv_mul_k₁, map_one, map_one])
    (by rw [← map_mul, ← map_mul, k₁_mul_k₁Inv, map_one, map_one])

/-- The generator `E` lies in `sl2Subalgebra 𝕜 q`. -/
theorem e_mem_sl2Subalgebra : e q ∈ sl2Subalgebra 𝕜 q :=
  Algebra.subset_adjoin (by simp)

/-- The generator `F` lies in `sl2Subalgebra 𝕜 q`. -/
theorem f_mem_sl2Subalgebra : f q ∈ sl2Subalgebra 𝕜 q :=
  Algebra.subset_adjoin (by simp)

/-- The element `K₁ K₂⁻¹` lies in `sl2Subalgebra 𝕜 q`. -/
theorem k₁_mul_k₂Inv_mem_sl2Subalgebra : k₁ q * k₂Inv q ∈ sl2Subalgebra 𝕜 q :=
  Algebra.subset_adjoin (by simp)

/-- The element `K₁⁻¹ K₂` lies in `sl2Subalgebra 𝕜 q`. -/
theorem k₁Inv_mul_k₂_mem_sl2Subalgebra : k₁Inv q * k₂ q ∈ sl2Subalgebra 𝕜 q :=
  Algebra.subset_adjoin (by simp)

/-- The quantum Casimir element `omega2 q` lies in `sl2Subalgebra 𝕜 q`. -/
theorem omega2_mem_sl2Subalgebra : omega2 q ∈ sl2Subalgebra 𝕜 q :=
  add_mem (mul_mem f_mem_sl2Subalgebra e_mem_sl2Subalgebra)
    (Subalgebra.smul_mem _ (add_mem (Subalgebra.smul_mem _ k₁_mul_k₂Inv_mem_sl2Subalgebra _)
      (Subalgebra.smul_mem _ k₁Inv_mul_k₂_mem_sl2Subalgebra _)) _)

end

end QuotientAndSubalgebra

section RepresentationsAndWitnesses

variable {𝕜 : Type*} [Field 𝕜]

private lemma matDiag_one_one_of :
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (1 : 𝕜) else if i = 1 ∧ j = 1 then 1 else 0) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma matDiag_mul_matDiag_of (a₁ b₁ a₂ b₂ : 𝕜) :
    (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then a₁ else if i = 1 ∧ j = 1 then b₁ else 0) *
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then a₂ else if i = 1 ∧ j = 1 then b₂ else 0) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then a₁ * a₂ else if i = 1 ∧ j = 1 then b₁ * b₂ else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma matDiag_mul_matE_of (a b : 𝕜) :
    (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then b else 0) *
      (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0) =
      a • Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma matE_mul_matDiag_of (a b : 𝕜) :
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0) *
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then b else 0) =
      b • Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma matDiag_mul_matF_of (a b : 𝕜) :
    (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then b else 0) *
      (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0) =
      b • Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma matF_mul_matDiag_of (a b : 𝕜) :
    (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0) *
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then b else 0) =
      a • Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma matE_mul_matF_sub_diag_of {a₁ b₁ a₂ b₂ s : 𝕜}
    (ha : s * (a₁ - a₂) = 1) (hb : s * (b₁ - b₂) = -1) :
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : 𝕜) else 0) *
        (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0) -
      (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0) *
        (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0) =
      s • ((Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 0 then a₁ else if i = 1 ∧ j = 1 then b₁ else 0) -
        (Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 0 then a₂ else if i = 1 ∧ j = 1 then b₂ else 0)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ha, hb]

/-- Fundamental 2-dimensional matrix representation of `UqGl2 𝕜 q` for `q ≠ 0` and
`q - q⁻¹ ≠ 0`, sending `E ↦ E₀₁`, `F ↦ E₁₀`, `K₁ ↦ diag(q, 1)`, and `K₂ ↦ diag(1, q)`. -/
def evalFund {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    UqGl2 𝕜 q →ₐ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜 :=
  lift q
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then q else if i = 1 ∧ j = 1 then 1 else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then q⁻¹ else if i = 1 ∧ j = 1 then 1 else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then q else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then q⁻¹ else 0)
    (by rw [matDiag_mul_matDiag_of, mul_inv_cancel₀ hq, mul_one, matDiag_one_one_of])
    (by rw [matDiag_mul_matDiag_of, inv_mul_cancel₀ hq, mul_one, matDiag_one_one_of])
    (by rw [matDiag_mul_matDiag_of, one_mul, mul_inv_cancel₀ hq, matDiag_one_one_of])
    (by rw [matDiag_mul_matDiag_of, one_mul, inv_mul_cancel₀ hq, matDiag_one_one_of])
    (by simp only [matDiag_mul_matDiag_of, mul_one, one_mul])
    (by rw [matDiag_mul_matE_of, matE_mul_matDiag_of, smul_smul, mul_one])
    (by rw [matDiag_mul_matF_of, matF_mul_matDiag_of, smul_smul, inv_mul_cancel₀ hq])
    (by rw [matDiag_mul_matE_of, matE_mul_matDiag_of, smul_smul, inv_mul_cancel₀ hq])
    (by rw [matDiag_mul_matF_of, matF_mul_matDiag_of, smul_smul, mul_one])
    (by
      simp only [matDiag_mul_matDiag_of, mul_one, one_mul]
      exact matE_mul_matF_sub_diag_of (inv_mul_cancel₀ hqd) (by
        rw [show q⁻¹ - q = -(q - q⁻¹) by ring, mul_neg, inv_mul_cancel₀ hqd]))

@[simp]
theorem evalFund_e {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    evalFund hq hqd (e q) = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0 :=
  lift_e ..

@[simp]
theorem evalFund_f {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    evalFund hq hqd (f q) = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0 :=
  lift_f ..

@[simp]
theorem evalFund_k₁ {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    evalFund hq hqd (k₁ q) =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then q else if i = 1 ∧ j = 1 then 1 else 0 :=
  lift_k₁ ..

@[simp]
theorem evalFund_k₁Inv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    evalFund hq hqd (k₁Inv q) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then q⁻¹ else if i = 1 ∧ j = 1 then 1 else 0 :=
  lift_k₁Inv ..

@[simp]
theorem evalFund_k₂ {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    evalFund hq hqd (k₂ q) =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then q else 0 :=
  lift_k₂ ..

@[simp]
theorem evalFund_k₂Inv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    evalFund hq hqd (k₂Inv q) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then q⁻¹ else 0 :=
  lift_k₂Inv ..

private lemma ne_zero_of_sq_eq {q qh : 𝕜} (hq : q ≠ 0) (hqh : qh ^ 2 = q) : qh ≠ 0 := by
  intro h
  rw [h, zero_pow two_ne_zero] at hqh
  exact hq hqh.symm

/-- Fundamental 2-dimensional matrix representation of `UqGl2Quot 𝕜 q` given a square root
`qh` of `q` (`qh ^ 2 = q`, `q ≠ 0`, `q - q⁻¹ ≠ 0`), sending `E ↦ E₀₁`, `F ↦ E₁₀`,
`K₁ ↦ diag(qh, qh⁻¹)`, and `K₂ ↦ diag(qh⁻¹, qh)`. -/
def evalQuotFund {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    UqGl2Quot 𝕜 q →ₐ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜 :=
  quotLift q (lift q
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then qh else if i = 1 ∧ j = 1 then qh⁻¹ else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then qh⁻¹ else if i = 1 ∧ j = 1 then qh else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then qh⁻¹ else if i = 1 ∧ j = 1 then qh else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then qh else if i = 1 ∧ j = 1 then qh⁻¹ else 0)
    (by
      have h0 := ne_zero_of_sq_eq hq hqh
      rw [matDiag_mul_matDiag_of, mul_inv_cancel₀ h0, inv_mul_cancel₀ h0, matDiag_one_one_of])
    (by
      have h0 := ne_zero_of_sq_eq hq hqh
      rw [matDiag_mul_matDiag_of, inv_mul_cancel₀ h0, mul_inv_cancel₀ h0, matDiag_one_one_of])
    (by
      have h0 := ne_zero_of_sq_eq hq hqh
      rw [matDiag_mul_matDiag_of, inv_mul_cancel₀ h0, mul_inv_cancel₀ h0, matDiag_one_one_of])
    (by
      have h0 := ne_zero_of_sq_eq hq hqh
      rw [matDiag_mul_matDiag_of, mul_inv_cancel₀ h0, inv_mul_cancel₀ h0, matDiag_one_one_of])
    (by
      have h0 := ne_zero_of_sq_eq hq hqh
      simp only [matDiag_mul_matDiag_of, mul_inv_cancel₀ h0, inv_mul_cancel₀ h0])
    (by
      have h0 := ne_zero_of_sq_eq hq hqh
      rw [matDiag_mul_matE_of, matE_mul_matDiag_of, smul_smul, ← hqh, sq, mul_assoc,
        mul_inv_cancel₀ h0, mul_one])
    (by
      have h0 := ne_zero_of_sq_eq hq hqh
      rw [matDiag_mul_matF_of, matF_mul_matDiag_of, smul_smul, ← hqh, sq, mul_inv, mul_assoc,
        inv_mul_cancel₀ h0, mul_one])
    (by
      have h0 := ne_zero_of_sq_eq hq hqh
      rw [matDiag_mul_matE_of, matE_mul_matDiag_of, smul_smul, ← hqh, sq, mul_inv, mul_assoc,
        inv_mul_cancel₀ h0, mul_one])
    (by
      have h0 := ne_zero_of_sq_eq hq hqh
      rw [matDiag_mul_matF_of, matF_mul_matDiag_of, smul_smul, ← hqh, sq, mul_assoc,
        mul_inv_cancel₀ h0, mul_one])
    (by
      rw [matDiag_mul_matDiag_of, matDiag_mul_matDiag_of]
      simp only [← sq, inv_pow, hqh]
      exact matE_mul_matF_sub_diag_of (inv_mul_cancel₀ hqd) (by
        rw [show q⁻¹ - q = -(q - q⁻¹) by ring, mul_neg, inv_mul_cancel₀ hqd])))
    (by
      have h0 := ne_zero_of_sq_eq hq hqh
      rw [lift_k₁, lift_k₂, matDiag_mul_matDiag_of, mul_inv_cancel₀ h0, inv_mul_cancel₀ h0,
        matDiag_one_one_of])

@[simp]
theorem evalQuotFund_quotMk_e {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    evalQuotFund qh hqh hq hqd (quotMk q (e q)) =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [evalQuotFund, quotLift_quotMk, lift_e]

@[simp]
theorem evalQuotFund_quotMk_f {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    evalQuotFund qh hqh hq hqd (quotMk q (f q)) =
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0 := by
  rw [evalQuotFund, quotLift_quotMk, lift_f]

@[simp]
theorem evalQuotFund_quotMk_k₁ {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    evalQuotFund qh hqh hq hqd (quotMk q (k₁ q)) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then qh else if i = 1 ∧ j = 1 then qh⁻¹ else 0 := by
  rw [evalQuotFund, quotLift_quotMk, lift_k₁]

@[simp]
theorem evalQuotFund_quotMk_k₁Inv {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    evalQuotFund qh hqh hq hqd (quotMk q (k₁Inv q)) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then qh⁻¹ else if i = 1 ∧ j = 1 then qh else 0 := by
  rw [evalQuotFund, quotLift_quotMk, lift_k₁Inv]

@[simp]
theorem evalQuotFund_quotMk_k₂ {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    evalQuotFund qh hqh hq hqd (quotMk q (k₂ q)) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then qh⁻¹ else if i = 1 ∧ j = 1 then qh else 0 := by
  rw [evalQuotFund, quotLift_quotMk, lift_k₂]

@[simp]
theorem evalQuotFund_quotMk_k₂Inv {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    evalQuotFund qh hqh hq hqd (quotMk q (k₂Inv q)) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then qh else if i = 1 ∧ j = 1 then qh⁻¹ else 0 := by
  rw [evalQuotFund, quotLift_quotMk, lift_k₂Inv]

/-- The sign character `UqGl2 𝕜 q →ₐ[𝕜] 𝕜` sending `E, F ↦ 0` and `K₁, K₁⁻¹, K₂, K₂⁻¹ ↦ -1`. -/
def evalChar (q : 𝕜) : UqGl2 𝕜 q →ₐ[𝕜] 𝕜 :=
  lift q 0 0 (-1) (-1) (-1) (-1)
    (by simp) (by simp) (by simp) (by simp) rfl (by simp) (by simp) (by simp) (by simp) (by simp)

@[simp] theorem evalChar_e (q : 𝕜) : evalChar q (e q) = 0 := lift_e ..

@[simp] theorem evalChar_f (q : 𝕜) : evalChar q (f q) = 0 := lift_f ..

@[simp] theorem evalChar_k₁ (q : 𝕜) : evalChar q (k₁ q) = -1 := lift_k₁ ..

@[simp] theorem evalChar_k₁Inv (q : 𝕜) : evalChar q (k₁Inv q) = -1 := lift_k₁Inv ..

@[simp] theorem evalChar_k₂ (q : 𝕜) : evalChar q (k₂ q) = -1 := lift_k₂ ..

@[simp] theorem evalChar_k₂Inv (q : 𝕜) : evalChar q (k₂Inv q) = -1 := lift_k₂Inv ..

/-- The sign character on `UqGl2Quot 𝕜 q →ₐ[𝕜] 𝕜` sending `E, F ↦ 0` and `K₁, K₂ ↦ -1`. -/
def evalQuotChar (q : 𝕜) : UqGl2Quot 𝕜 q →ₐ[𝕜] 𝕜 :=
  quotLift q (evalChar q) (by simp)

@[simp]
theorem evalQuotChar_quotMk_e (q : 𝕜) : evalQuotChar q (quotMk q (e q)) = 0 :=
  (quotLift_quotMk ..).trans (evalChar_e q)

@[simp]
theorem evalQuotChar_quotMk_f (q : 𝕜) : evalQuotChar q (quotMk q (f q)) = 0 :=
  (quotLift_quotMk ..).trans (evalChar_f q)

@[simp]
theorem evalQuotChar_quotMk_k₁ (q : 𝕜) : evalQuotChar q (quotMk q (k₁ q)) = -1 :=
  (quotLift_quotMk ..).trans (evalChar_k₁ q)

@[simp]
theorem evalQuotChar_quotMk_k₁Inv (q : 𝕜) : evalQuotChar q (quotMk q (k₁Inv q)) = -1 :=
  (quotLift_quotMk ..).trans (evalChar_k₁Inv q)

@[simp]
theorem evalQuotChar_quotMk_k₂ (q : 𝕜) : evalQuotChar q (quotMk q (k₂ q)) = -1 :=
  (quotLift_quotMk ..).trans (evalChar_k₂ q)

@[simp]
theorem evalQuotChar_quotMk_k₂Inv (q : 𝕜) : evalQuotChar q (quotMk q (k₂Inv q)) = -1 :=
  (quotLift_quotMk ..).trans (evalChar_k₂Inv q)

/-- `UqGl2 𝕜 q` is nontrivial for every field `𝕜` and every parameter `q : 𝕜`. -/
instance instNontrivialUqGl2 (q : 𝕜) : Nontrivial (UqGl2 𝕜 q) :=
  (evalChar q).toRingHom.domain_nontrivial

/-- `UqGl2Quot 𝕜 q` is nontrivial for every field `𝕜` and every parameter `q : 𝕜`. -/
instance instNontrivialUqGl2Quot (q : 𝕜) : Nontrivial (UqGl2Quot 𝕜 q) :=
  (evalQuotChar q).toRingHom.domain_nontrivial

private def evalQuotOne (q : 𝕜) : UqGl2Quot 𝕜 q →ₐ[𝕜] 𝕜 :=
  quotLift q (lift q 0 0 1 1 1 1
    (by simp) (by simp) (by simp) (by simp) rfl (by simp) (by simp) (by simp) (by simp) (by simp))
    (by simp)

private lemma evalQuotChar_eq_evalQuotOne_of_mem {q : 𝕜} {y : UqGl2 𝕜 q}
    (hy : y ∈ sl2Subalgebra 𝕜 q) :
    evalQuotChar q (quotMk q y) = evalQuotOne q (quotMk q y) := by
  rw [sl2Subalgebra_def] at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl <;> simp [evalQuotOne]
  | algebraMap c => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | mul x y _ _ hx hy => simp [map_mul, hx, hy]

/-- When `(2 : 𝕜) ≠ 0`, the image of `K₁` in `UqGl2Quot 𝕜 q` does not lie in the image of the
quantum `sl₂`-subalgebra `sl2Subalgebra 𝕜 q`. -/
theorem quotMk_k₁_notMem_map_sl2Subalgebra (q : 𝕜) (h2 : (2 : 𝕜) ≠ 0) :
    quotMk q (k₁ q) ∉ (sl2Subalgebra 𝕜 q).map (quotMk q) := by
  rintro ⟨y, hy, hyx⟩
  have heq := evalQuotChar_eq_evalQuotOne_of_mem hy
  change quotMk q y = quotMk q (k₁ q) at hyx
  rw [hyx, evalQuotChar_quotMk_k₁] at heq
  have h1 : evalQuotOne q (quotMk q (k₁ q)) = 1 := by simp [evalQuotOne]
  rw [h1] at heq
  apply h2
  rw [← one_add_one_eq_two]
  nth_rw 2 [← heq]
  exact add_neg_cancel 1

/-- The indeterminate `RatFunc.X` in `RatFunc ℚ` is nonzero. -/
theorem ratFunc_X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0 :=
  RatFunc.X_ne_zero

/-- The quantum parameter denominator `X - X⁻¹` in `RatFunc ℚ` is nonzero. -/
theorem ratFunc_X_sub_inv_ne_zero : (RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹ ≠ 0 := by
  intro h
  have hsq : (RatFunc.X : RatFunc ℚ) ^ 2 = 1 := by
    have hxeq : (RatFunc.X : RatFunc ℚ) = (RatFunc.X : RatFunc ℚ)⁻¹ := sub_eq_zero.mp h
    rw [sq]
    nth_rw 2 [hxeq]
    exact mul_inv_cancel₀ RatFunc.X_ne_zero
  have hp : (Polynomial.X : Polynomial ℚ) ^ 2 = 1 := by
    apply RatFunc.algebraMap_injective ℚ
    simpa [RatFunc.algebraMap_X] using hsq
  have hdeg := congrArg Polynomial.degree hp
  simp at hdeg

/-- `UqGl2 (RatFunc ℚ) RatFunc.X` is nontrivial. -/
theorem nontrivial_uqGl2_ratFunc : Nontrivial (UqGl2 (RatFunc ℚ) RatFunc.X) :=
  (evalFund ratFunc_X_ne_zero ratFunc_X_sub_inv_ne_zero).toRingHom.domain_nontrivial

/-- In `UqGl2 (RatFunc ℚ) RatFunc.X`, the generators `K₁` and `K₂` are distinct, witnessed by
the fundamental representation `evalFund`. -/
theorem ratFunc_k₁_ne_k₂ :
    k₁ (RatFunc.X : RatFunc ℚ) ≠ k₂ (RatFunc.X : RatFunc ℚ) := by
  intro h
  have h00 := congrArg (fun x ↦ evalFund ratFunc_X_ne_zero ratFunc_X_sub_inv_ne_zero x 0 0) h
  simp only [evalFund_k₁, evalFund_k₂, Matrix.of_apply] at h00
  have hp : (Polynomial.X : Polynomial ℚ) = 1 := by
    apply RatFunc.algebraMap_injective ℚ
    simpa [RatFunc.algebraMap_X] using h00
  have hdeg := congrArg Polynomial.degree hp
  simp at hdeg

end RepresentationsAndWitnesses

end UqGl2

end QuantumGroup
