module

public import PaperLib.GroupTheory.Equations.Overgroup
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Exponent-Sum Matrices and Nonsingular, $p$-Nonsingular, and Unimodular Equation Systems

Over a group $G$ and variable alphabet $X$, a formal group equation is an element of the free
product $G[X] = G * F(X)$ (`TauCeti.GroupAlgGeom.GX G X`). Abelianizing the variable factor while
killing all coefficients in $G$ produces the finitely supported integer exponent-sum vector
`exponentSum w : X →₀ ℤ`, its coordinate entries `expSum x w : ℤ`, and its scalar extensions
`expSumRow R w : X →₀ R` to any ring $R$ (with rational and modular specializations
`exponentSumRat` and `exponentSumZMod p`).

This module develops the unified linear-algebraic and functorial theory of exponent sums and of
nonsingular, $p$-nonsingular, and unimodular indexed families and set-indexed systems of group
equations, together with Mikheenko's $3 \times 3$ separation witness:

1. **Exponent-sum homomorphism, coordinates, and ring-valued rows**:
   `TauCeti.GroupAlgGeom.exponentSumHom`, `TauCeti.GroupAlgGeom.exponentSum`,
   `TauCeti.GroupAlgGeom.expSum`, `TauCeti.GroupAlgGeom.expSumRow`,
   `TauCeti.GroupAlgGeom.exponentSumRat`, and `TauCeti.GroupAlgGeom.exponentSumZMod`, with
   multiplicative/commutator/conjugation laws, coefficient-and-variable pushforward
   (`exponentSum_map`, `expSumRow_map`), and word-substitution linearity (`exponentSum_eval_inl`,
   `expSumRow_eval_inl`, `exponentSum_eval_changeVars`).
2. **Nonsingular, $p$-nonsingular, and unimodular families and systems**:
   `TauCeti.GroupAlgGeom.IsNonsingular`, `TauCeti.GroupAlgGeom.IsPNonsingular`,
   `TauCeti.GroupAlgGeom.IsUnimodular` (for indexed families `w : I → GX G X`) and
   `TauCeti.GroupAlgGeom.IsNonsingularSystem`, `TauCeti.GroupAlgGeom.IsPNonsingularSystem`,
   `TauCeti.GroupAlgGeom.IsUnimodularSystem` (for subsets `S : Set (GX G X)`), integer linear
   independence equivalence, prime reduction `IsPNonsingular.isNonsingular` and
   `IsUnimodular.isNonsingular`, single-equation and one-variable criteria, reindexing/subsystem
   monotonicity, injective variable-renaming invariance (`map_id_freeGroup_injective`,
   `isNonsingular_map_iff`, `isNonsingularSystem_image_map_iff`), finite-subsystem
   characterizations,
   and family-vs-range-and-injectivity equivalences.
3. **Mikheenko's $3 \times 3$ separation witness**:
   `TauCeti.GroupAlgGeom.mikheenkoWords`, whose $3 \times 3$ exponent-sum matrix has determinant
   $-5$, hence is nonsingular, $2$-nonsingular, and $3$-nonsingular, but not $5$-nonsingular and
   not unimodular over any group $G$.

## Main declarations

* `TauCeti.GroupAlgGeom.exponentSumHom`, `TauCeti.GroupAlgGeom.exponentSum`,
  `TauCeti.GroupAlgGeom.expSum`, `TauCeti.GroupAlgGeom.expSumRow`,
  `TauCeti.GroupAlgGeom.exponentSumRat`, `TauCeti.GroupAlgGeom.exponentSumZMod`.
* `TauCeti.GroupAlgGeom.IsNonsingular`, `TauCeti.GroupAlgGeom.IsNonsingularSystem`,
  `TauCeti.GroupAlgGeom.IsPNonsingular`, `TauCeti.GroupAlgGeom.IsPNonsingularSystem`,
  `TauCeti.GroupAlgGeom.IsUnimodular`, `TauCeti.GroupAlgGeom.IsUnimodularSystem`.
* `TauCeti.GroupAlgGeom.isNonsingular_iff_linearIndependent_int`,
  `TauCeti.GroupAlgGeom.IsPNonsingular.isNonsingular`,
  `TauCeti.GroupAlgGeom.IsUnimodular.isNonsingular`,
  `TauCeti.GroupAlgGeom.map_id_freeGroup_injective`.
* `TauCeti.GroupAlgGeom.mikheenkoWords`, `TauCeti.GroupAlgGeom.mikheenkoWords_system_properties`.
-/

@[expose] public section

open Monoid.Coprod
open scoped commutatorElement

universe u v₁ v₂

namespace TauCeti.GroupAlgGeom

/-! ### 1. Exponent-Sum Homomorphism, Coordinates, and Ring-Valued Rows -/

section ExponentSum

variable {G H X : Type*} [Group G] [Group H]

/-- The canonical abelianizing exponent-sum homomorphism `G[X] →* Multiplicative (X →₀ ℤ)` killing
all coefficients in `G` and sending each variable `x ∈ X` to `Finsupp.single x 1`. -/
noncomputable def exponentSumHom : GX G X →* Multiplicative (X →₀ ℤ) :=
  Monoid.Coprod.lift 1 (FreeGroup.lift fun x ↦ Multiplicative.ofAdd (Finsupp.single x (1 : ℤ)))

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.exponentSumHom`. -/
theorem exponentSumHom_def :
    (exponentSumHom : GX G X →* Multiplicative (X →₀ ℤ)) =
      Monoid.Coprod.lift 1
        (FreeGroup.lift fun x ↦ Multiplicative.ofAdd (Finsupp.single x (1 : ℤ))) := rfl

/-- `exponentSumHom` sends every coefficient `inl g` to `1`. -/
@[simp, grind =]
theorem exponentSumHom_inl (g : G) : exponentSumHom (inl g : GX G X) = 1 := rfl

/-- `exponentSumHom` sends each variable generator `inr (FreeGroup.of x)` to
`Multiplicative.ofAdd (Finsupp.single x 1)`. -/
@[simp, grind =]
theorem exponentSumHom_inr_of (x : X) :
    exponentSumHom (inr (FreeGroup.of x) : GX G X) =
      Multiplicative.ofAdd (Finsupp.single x (1 : ℤ)) := by simp [exponentSumHom]

/-- The finitely supported integer exponent-sum vector `X →₀ ℤ` of a formal equation word
`w ∈ G[X]`, recording the net exponent of each variable `x ∈ X` in `w`. -/
noncomputable def exponentSum (w : GX G X) : X →₀ ℤ := Multiplicative.toAdd (exponentSumHom w)

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.exponentSum`. -/
theorem exponentSum_def (w : GX G X) :
    exponentSum w = Multiplicative.toAdd (exponentSumHom w) := rfl

/-- The exponent-sum vector of `1` is `0`. -/
@[simp, grind =]
theorem exponentSum_one : exponentSum (1 : GX G X) = 0 := by simp [exponentSum]

/-- The exponent-sum vector of a coefficient `inl g` is `0`. -/
@[simp, grind =]
theorem exponentSum_inl (g : G) : exponentSum (inl g : GX G X) = 0 := by simp [exponentSum]

/-- The exponent-sum vector of a variable generator `x` is `Finsupp.single x 1`. -/
@[simp, grind =]
theorem exponentSum_inr_of (x : X) :
    exponentSum (inr (FreeGroup.of x) : GX G X) = Finsupp.single x (1 : ℤ) := by
  simp [exponentSum]

/-- The exponent-sum vector is additive on word products. -/
@[simp, grind =]
theorem exponentSum_mul (w₁ w₂ : GX G X) :
    exponentSum (w₁ * w₂) = exponentSum w₁ + exponentSum w₂ := by simp [exponentSum]

/-- The exponent-sum vector negates on word inverses. -/
@[simp, grind =]
theorem exponentSum_inv (w : GX G X) : exponentSum w⁻¹ = -exponentSum w := by simp [exponentSum]

/-- The exponent-sum vector scales by natural powers. -/
@[simp, grind =]
theorem exponentSum_pow (w : GX G X) (n : ℕ) :
    exponentSum (w ^ n) = n • exponentSum w := by simp [exponentSum]

/-- The exponent-sum vector scales by integer powers. -/
@[simp, grind =]
theorem exponentSum_zpow (w : GX G X) (n : ℤ) :
    exponentSum (w ^ n) = n • exponentSum w := by simp [exponentSum]

/-- The exponent-sum vector vanishes on group commutators `⁅u, v⁆`. -/
@[simp, grind =]
theorem exponentSum_commutatorElement (u v : GX G X) : exponentSum ⁅u, v⁆ = 0 := by
  rw [commutatorElement_def, exponentSum_mul, exponentSum_mul, exponentSum_mul,
    exponentSum_inv, exponentSum_inv]
  abel

/-- The exponent-sum vector is conjugation-invariant. -/
@[grind =]
theorem exponentSum_conj (u v : GX G X) :
    exponentSum (u * v * u⁻¹) = exponentSum v := by simp [exponentSum_mul, exponentSum_inv]

/-- Every conjugacy equation `x g₁ x⁻¹ = g₂` has zero variable exponent sum. -/
@[simp, grind =]
theorem exponentSum_conjEquationWord (g₁ g₂ : G) :
    exponentSum (conjEquationWord g₁ g₂) = 0 := by rw [conjEquationWord_def]; simp

/-- Mapping coefficients along `f : G →* H` and variables along `e : X → Y` transforms
`exponentSum` via `Finsupp.mapDomain e`. -/
@[simp, grind =]
theorem exponentSum_map {Y : Type*} (f : G →* H) (e : X → Y) (w : GX G X) :
    exponentSum (Monoid.Coprod.map f (FreeGroup.map e) w) =
      Finsupp.mapDomain e (exponentSum w) := by
  have hhom : exponentSumHom.comp (Monoid.Coprod.map f (FreeGroup.map e)) =
      (AddMonoidHom.toMultiplicative (Finsupp.mapDomain.addMonoidHom e)).comp exponentSumHom :=
    Monoid.Coprod.hom_ext (by ext g; simp)
      (FreeGroup.ext_hom _ _ fun x ↦ by simp [AddMonoidHom.toMultiplicative])
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom w)

/-- Pushing coefficients along `φ : G →* H` with fixed variables leaves `exponentSum` invariant. -/
@[simp, grind =]
theorem exponentSum_map_left (φ : G →* H) (w : GX G X) :
    exponentSum (Monoid.Coprod.map φ (MonoidHom.id (FreeGroup X)) w) = exponentSum w := by
  have hhom :
      exponentSumHom.comp (Monoid.Coprod.map φ (MonoidHom.id (FreeGroup X))) =
        (exponentSumHom : GX G X →* Multiplicative (X →₀ ℤ)) :=
    hom_ext (MonoidHom.ext fun g ↦ by simp) (FreeGroup.ext_hom _ _ fun x ↦ by simp)
  simpa [exponentSum] using congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom w)

/-- Word substitution `eval inl σ` transforms `exponentSum` via `Finsupp.linearCombination`. -/
@[simp, grind =]
theorem exponentSum_eval_inl {Y : Type*} (σ : X → GX G Y) (w : GX G X) :
    exponentSum (eval (inl : G →* GX G Y) σ w) =
      Finsupp.linearCombination ℤ (fun x ↦ exponentSum (σ x)) (exponentSum w) := by
  have hhom : exponentSumHom.comp (eval (inl : G →* GX G Y) σ) =
      (AddMonoidHom.toMultiplicative
        (Finsupp.linearCombination ℤ (fun x ↦ exponentSum (σ x))).toAddMonoidHom).comp
        exponentSumHom :=
    Monoid.Coprod.hom_ext (by ext g; simp)
      (FreeGroup.ext_hom _ _ fun x ↦ by simp [AddMonoidHom.toMultiplicative, exponentSum_def])
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom w)

/-- Translating each unknown `x` by a coefficient `inl (c x)` preserves `exponentSum`. -/
@[simp]
theorem exponentSum_eval_changeVars (c : X → G) (w : GX G X) :
    exponentSum (eval (inl : G →* GX G X) (fun x ↦ inl (c x) * inr (FreeGroup.of x)) w) =
      exponentSum w := by
  have hhom :
      exponentSumHom.comp
          (eval (inl : G →* GX G X) (fun x ↦ inl (c x) * inr (FreeGroup.of x))) =
        (exponentSumHom : GX G X →* Multiplicative (X →₀ ℤ)) :=
    hom_ext (MonoidHom.ext fun g ↦ by simp) (FreeGroup.ext_hom _ _ fun x ↦ by simp)
  simpa [exponentSum] using congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom w)

/-- The integer exponent sum `expSum x w = exponentSum w x` of variable `x : X` in `w : GX G X`. -/
noncomputable def expSum (x : X) (w : GX G X) : ℤ := exponentSum w x

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.expSum`. -/
theorem expSum_def (x : X) (w : GX G X) : expSum x w = exponentSum w x := rfl

/-- Exponent sum of variable `x` in `1` is `0`. -/
@[simp, grind =]
theorem expSum_one (x : X) : expSum x (1 : GX G X) = 0 := by simp [expSum]

/-- Exponent sum of variable `x` in coefficient `inl g` is `0`. -/
@[simp, grind =]
theorem expSum_inl (x : X) (g : G) : expSum x (inl g : GX G X) = 0 := by simp [expSum]

/-- Exponent sum of variable `x` in variable `y` is `Finsupp.single y 1 x`. -/
@[simp, grind =]
theorem expSum_inr_of (x y : X) :
    expSum x (inr (FreeGroup.of y) : GX G X) = Finsupp.single y (1 : ℤ) x := by simp [expSum]

/-- Exponent sum of variable `x` is additive on products. -/
@[simp, grind =]
theorem expSum_mul (x : X) (u v : GX G X) :
    expSum x (u * v) = expSum x u + expSum x v := by simp [expSum]

/-- Exponent sum of variable `x` negates on inverses. -/
@[simp, grind =]
theorem expSum_inv (x : X) (w : GX G X) : expSum x w⁻¹ = -expSum x w := by simp [expSum]

/-- Exponent sum of variable `x` scales by integer powers. -/
@[simp, grind =]
theorem expSum_zpow (x : X) (w : GX G X) (n : ℤ) :
    expSum x (w ^ n) = n * expSum x w := by simp [expSum]

/-- Exponent sum of variable `x` scales by natural powers. -/
@[simp, grind =]
theorem expSum_pow (x : X) (w : GX G X) (n : ℕ) :
    expSum x (w ^ n) = (n : ℤ) * expSum x w := by simp [expSum]

/-- Exponent sum of variable `x` vanishes on commutators. -/
@[simp, grind =]
theorem expSum_commutatorElement (x : X) (u v : GX G X) : expSum x ⁅u, v⁆ = 0 := by
  simp [expSum]

/-- Exponent sum of variable `x` is conjugation-invariant. -/
@[grind =]
theorem expSum_conj (x : X) (u v : GX G X) :
    expSum x (u * v * u⁻¹) = expSum x v := by simp [expSum]

/-- Coordinate formula for `expSum` under word substitution `eval inl σ`. -/
@[simp, grind =]
theorem expSum_eval_inl {Y : Type*} (σ : X → GX G Y) (w : GX G X) (y : Y) :
    expSum y (eval (inl : G →* GX G Y) σ w) =
      (exponentSum w).sum fun x k ↦ k * expSum y (σ x) := by
  rw [expSum_def, exponentSum_eval_inl, Finsupp.linearCombination_apply, Finsupp.sum,
    FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [expSum]

/-- The `R`-valued exponent-sum row `expSumRow R w : X →₀ R` of `w : GX G X` for any ring `R`. -/
noncomputable def expSumRow (R : Type*) [Ring R] (w : GX G X) : X →₀ R :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom R) (exponentSum w)

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.expSumRow`. -/
theorem expSumRow_def (R : Type*) [Ring R] (w : GX G X) :
    expSumRow R w = Finsupp.mapRange.addMonoidHom (Int.castAddHom R) (exponentSum w) := rfl

/-- Coordinate evaluation of `expSumRow R w` at variable `x`. -/
@[simp, grind =]
theorem expSumRow_apply (R : Type*) [Ring R] (w : GX G X) (x : X) :
    expSumRow R w x = (expSum x w : R) := rfl

/-- `expSumRow R 1 = 0`. -/
@[simp, grind =]
theorem expSumRow_one (R : Type*) [Ring R] : expSumRow R (1 : GX G X) = 0 := by simp [expSumRow]

/-- `expSumRow R (inl g) = 0`. -/
@[simp, grind =]
theorem expSumRow_inl (R : Type*) [Ring R] (g : G) :
    expSumRow R (inl g : GX G X) = 0 := by simp [expSumRow]

/-- `expSumRow R (inr (FreeGroup.of x)) = Finsupp.single x 1`. -/
@[simp, grind =]
theorem expSumRow_inr_of (R : Type*) [Ring R] (x : X) :
    expSumRow R (inr (FreeGroup.of x) : GX G X) = Finsupp.single x (1 : R) := by
  classical
  ext y; simp [Finsupp.single_apply]

/-- `expSumRow R` is additive on products. -/
@[simp, grind =]
theorem expSumRow_mul (R : Type*) [Ring R] (u v : GX G X) :
    expSumRow R (u * v) = expSumRow R u + expSumRow R v := by
  rw [expSumRow_def, exponentSum_mul, map_add]; rfl

/-- `expSumRow R` negates on inverses. -/
@[simp, grind =]
theorem expSumRow_inv (R : Type*) [Ring R] (w : GX G X) :
    expSumRow R w⁻¹ = -expSumRow R w := by rw [expSumRow_def, exponentSum_inv, map_neg]; rfl

/-- `expSumRow R` scales by integer powers. -/
@[simp, grind =]
theorem expSumRow_zpow (R : Type*) [Ring R] (w : GX G X) (n : ℤ) :
    expSumRow R (w ^ n) = (n : R) • expSumRow R w := by ext x; simp

/-- `expSumRow R` scales by natural powers. -/
@[simp, grind =]
theorem expSumRow_pow (R : Type*) [Ring R] (w : GX G X) (n : ℕ) :
    expSumRow R (w ^ n) = (n : R) • expSumRow R w := by ext x; simp

/-- `expSumRow R` vanishes on commutators. -/
@[simp, grind =]
theorem expSumRow_commutatorElement (R : Type*) [Ring R] (u v : GX G X) :
    expSumRow R ⁅u, v⁆ = 0 := by simp [expSumRow]

/-- `expSumRow R` is conjugation-invariant. -/
@[grind =]
theorem expSumRow_conj (R : Type*) [Ring R] (u v : GX G X) :
    expSumRow R (u * v * u⁻¹) = expSumRow R v := by simp [expSumRow]

/-- Mapping coefficients and variables transforms `expSumRow R` via `Finsupp.mapDomain`. -/
@[simp, grind =]
theorem expSumRow_map (R : Type*) [Ring R] {Y : Type*}
    (f : G →* H) (e : X → Y) (w : GX G X) :
    expSumRow R (Monoid.Coprod.map f (FreeGroup.map e) w) =
      Finsupp.mapDomain e (expSumRow R w) := by
  rw [expSumRow_def, exponentSum_map]
  exact (Finsupp.mapDomain_mapRange e (exponentSum w) Int.cast Int.cast_zero Int.cast_add).symm

/-- Word substitution along `eval inl σ` transforms `expSumRow R` linearly. -/
@[simp, grind =]
theorem expSumRow_eval_inl (R : Type*) [Ring R] {Y : Type*} (σ : X → GX G Y) (w : GX G X) :
    expSumRow R (eval (inl : G →* GX G Y) σ w) =
      Finsupp.linearCombination R (fun x ↦ expSumRow R (σ x)) (expSumRow R w) := by
  ext y
  rw [expSumRow_apply, expSum_eval_inl, Finsupp.linearCombination_apply, expSumRow_def,
    Finsupp.mapRange.addMonoidHom_apply, Finsupp.sum_mapRange_index (by intro; simp),
    Finsupp.sum, Finsupp.sum, FunLike.coe_sum, Finset.sum_apply, Int.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [expSumRow_apply, Int.cast_mul]

/-- The rational exponent-sum vector `X →₀ ℚ` of a formal equation word `w ∈ G[X]`
(definitionally equal to `expSumRow ℚ w`). -/
noncomputable def exponentSumRat (w : GX G X) : X →₀ ℚ := expSumRow ℚ w

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.exponentSumRat`. -/
theorem exponentSumRat_def (w : GX G X) :
    exponentSumRat w = (exponentSum w).mapRange Int.cast Int.cast_zero := rfl

/-- Coordinate evaluation of `exponentSumRat w` at `x`. -/
@[simp, grind =]
theorem exponentSumRat_apply (w : GX G X) (x : X) :
    exponentSumRat w x = (exponentSum w x : ℚ) := rfl

/-- `exponentSumRat 1 = 0`. -/
@[simp, grind =]
theorem exponentSumRat_one : exponentSumRat (1 : GX G X) = 0 := expSumRow_one ℚ

/-- `exponentSumRat (inl g) = 0`. -/
@[simp, grind =]
theorem exponentSumRat_inl (g : G) : exponentSumRat (inl g : GX G X) = 0 := expSumRow_inl ℚ g

/-- `exponentSumRat (inr (FreeGroup.of x)) = Finsupp.single x 1`. -/
@[simp, grind =]
theorem exponentSumRat_inr_of (x : X) :
    exponentSumRat (inr (FreeGroup.of x) : GX G X) = Finsupp.single x (1 : ℚ) :=
  expSumRow_inr_of ℚ x

/-- `exponentSumRat` is additive on products. -/
@[simp, grind =]
theorem exponentSumRat_mul (w₁ w₂ : GX G X) :
    exponentSumRat (w₁ * w₂) = exponentSumRat w₁ + exponentSumRat w₂ := expSumRow_mul ℚ w₁ w₂

/-- `exponentSumRat` negates on inverses. -/
@[simp, grind =]
theorem exponentSumRat_inv (w : GX G X) : exponentSumRat w⁻¹ = -exponentSumRat w :=
  expSumRow_inv ℚ w

/-- `exponentSumRat` scales by natural powers. -/
@[simp, grind =]
theorem exponentSumRat_pow (w : GX G X) (n : ℕ) :
    exponentSumRat (w ^ n) = n • exponentSumRat w := by ext x; simp

/-- `exponentSumRat` scales by integer powers. -/
@[simp, grind =]
theorem exponentSumRat_zpow (w : GX G X) (n : ℤ) :
    exponentSumRat (w ^ n) = n • exponentSumRat w := by ext x; simp

/-- Pushing coefficients along `φ : G →* H` preserves `exponentSumRat`. -/
@[simp, grind =]
theorem exponentSumRat_map_left (φ : G →* H) (w : GX G X) :
    exponentSumRat (Monoid.Coprod.map φ (MonoidHom.id (FreeGroup X)) w) = exponentSumRat w := by
  simp [exponentSumRat_def]

/-- Translating unknowns by coefficients preserves `exponentSumRat`. -/
@[simp]
theorem exponentSumRat_eval_changeVars (c : X → G) (w : GX G X) :
    exponentSumRat (eval (inl : G →* GX G X) (fun x ↦ inl (c x) * inr (FreeGroup.of x)) w) =
      exponentSumRat w := by rw [exponentSumRat_def, exponentSum_eval_changeVars]; rfl

/-- The modulo-`p` exponent-sum vector `X →₀ ZMod p` of a formal equation word `w ∈ G[X]`
(definitionally equal to `expSumRow (ZMod p) w`). -/
noncomputable def exponentSumZMod (p : ℕ) (w : GX G X) : X →₀ ZMod p := expSumRow (ZMod p) w

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.exponentSumZMod`. -/
theorem exponentSumZMod_def (p : ℕ) (w : GX G X) :
    exponentSumZMod p w = (exponentSum w).mapRange Int.cast Int.cast_zero := rfl

/-- Coordinate evaluation of `exponentSumZMod p w` at `x`. -/
@[simp, grind =]
theorem exponentSumZMod_apply (p : ℕ) (w : GX G X) (x : X) :
    exponentSumZMod p w x = (exponentSum w x : ZMod p) := rfl

/-- `exponentSumZMod p 1 = 0`. -/
@[simp, grind =]
theorem exponentSumZMod_one (p : ℕ) : exponentSumZMod p (1 : GX G X) = 0 :=
  expSumRow_one (ZMod p)

/-- `exponentSumZMod p (inl g) = 0`. -/
@[simp, grind =]
theorem exponentSumZMod_inl (p : ℕ) (g : G) :
    exponentSumZMod p (inl g : GX G X) = 0 := expSumRow_inl (ZMod p) g

/-- `exponentSumZMod p (inr (FreeGroup.of x)) = Finsupp.single x 1`. -/
@[simp, grind =]
theorem exponentSumZMod_inr_of (p : ℕ) (x : X) :
    exponentSumZMod p (inr (FreeGroup.of x) : GX G X) = Finsupp.single x (1 : ZMod p) :=
  expSumRow_inr_of (ZMod p) x

/-- `exponentSumZMod p` is additive on products. -/
@[simp, grind =]
theorem exponentSumZMod_mul (p : ℕ) (w₁ w₂ : GX G X) :
    exponentSumZMod p (w₁ * w₂) = exponentSumZMod p w₁ + exponentSumZMod p w₂ :=
  expSumRow_mul (ZMod p) w₁ w₂

/-- `exponentSumZMod p` negates on inverses. -/
@[simp, grind =]
theorem exponentSumZMod_inv (p : ℕ) (w : GX G X) :
    exponentSumZMod p w⁻¹ = -exponentSumZMod p w := expSumRow_inv (ZMod p) w

/-- `exponentSumZMod p` scales by natural powers. -/
@[simp, grind =]
theorem exponentSumZMod_pow (p : ℕ) (w : GX G X) (n : ℕ) :
    exponentSumZMod p (w ^ n) = n • exponentSumZMod p w := by ext x; simp

/-- `exponentSumZMod p` scales by integer powers. -/
@[simp, grind =]
theorem exponentSumZMod_zpow (p : ℕ) (w : GX G X) (n : ℤ) :
    exponentSumZMod p (w ^ n) = n • exponentSumZMod p w := by ext x; simp

/-- Pushing coefficients along `φ : G →* H` preserves `exponentSumZMod p`. -/
@[simp, grind =]
theorem exponentSumZMod_map_left (p : ℕ) (φ : G →* H) (w : GX G X) :
    exponentSumZMod p (Monoid.Coprod.map φ (MonoidHom.id (FreeGroup X)) w) =
      exponentSumZMod p w := by simp [exponentSumZMod_def]

/-- Translating unknowns by coefficients preserves `exponentSumZMod p`. -/
@[simp]
theorem exponentSumZMod_eval_changeVars (p : ℕ) (c : X → G) (w : GX G X) :
    exponentSumZMod p (eval (inl : G →* GX G X) (fun x ↦ inl (c x) * inr (FreeGroup.of x)) w) =
      exponentSumZMod p w := by rw [exponentSumZMod_def, exponentSum_eval_changeVars]; rfl

end ExponentSum

/-! ### 2. Nonsingular, `p`-Nonsingular, and Unimodular Families and Systems -/

section NonsingularSystems

variable {G H X I J : Type*} [Group G] [Group H]

/-- An indexed family of equations `w : I → G[X]` is *nonsingular* if its rational exponent-sum
rows `fun i ↦ expSumRow ℚ (w i)` are `ℚ`-linearly independent in `X →₀ ℚ`. -/
def IsNonsingular (w : I → GX G X) : Prop :=
  LinearIndependent ℚ (fun i ↦ expSumRow ℚ (w i))

/-- A set of equations `S : Set (GX G X)` is a *nonsingular system* if its inclusion family
`Subtype.val : S → GX G X` is nonsingular. -/
def IsNonsingularSystem (S : Set (GX G X)) : Prop :=
  IsNonsingular (Subtype.val : S → GX G X)

/-- An indexed family of equations `w : I → G[X]` is *`p`-nonsingular* if its `(ZMod p)`
exponent-sum rows `fun i ↦ expSumRow (ZMod p) (w i)` are `(ZMod p)`-linearly independent. -/
def IsPNonsingular (p : ℕ) (w : I → GX G X) : Prop :=
  LinearIndependent (ZMod p) (fun i ↦ expSumRow (ZMod p) (w i))

/-- A set of equations `S : Set (GX G X)` is a *`p`-nonsingular system* if its inclusion family
`Subtype.val : S → GX G X` is `p`-nonsingular. -/
def IsPNonsingularSystem (p : ℕ) (S : Set (GX G X)) : Prop :=
  IsPNonsingular p (Subtype.val : S → GX G X)

/-- An indexed family of equations `w : I → G[X]` is *unimodular* if it is `p`-nonsingular for
every prime `p`. -/
def IsUnimodular (w : I → GX G X) : Prop :=
  ∀ p : ℕ, p.Prime → IsPNonsingular p w

/-- A set of equations `S : Set (GX G X)` is a *unimodular system* if it is `p`-nonsingular for
every prime `p`. -/
def IsUnimodularSystem (S : Set (GX G X)) : Prop :=
  IsUnimodular (Subtype.val : S → GX G X)

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.IsNonsingular`. -/
theorem isNonsingular_def (w : I → GX G X) :
    IsNonsingular w = LinearIndependent ℚ (fun i ↦ expSumRow ℚ (w i)) := rfl

/-- Characterization of `TauCeti.GroupAlgGeom.IsNonsingular`. -/
@[simp, grind =]
theorem isNonsingular_iff {w : I → GX G X} :
    IsNonsingular w ↔ LinearIndependent ℚ (fun i ↦ expSumRow ℚ (w i)) := Iff.rfl

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.IsNonsingularSystem`. -/
theorem isNonsingularSystem_def (S : Set (GX G X)) :
    IsNonsingularSystem S = IsNonsingular (Subtype.val : S → GX G X) := rfl

/-- Characterization of `TauCeti.GroupAlgGeom.IsNonsingularSystem`. -/
@[simp, grind =]
theorem isNonsingularSystem_iff {S : Set (GX G X)} :
    IsNonsingularSystem S ↔ LinearIndependent ℚ (fun s : S ↦ expSumRow ℚ s.val) := Iff.rfl

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.IsPNonsingular`. -/
theorem isPNonsingular_def (p : ℕ) (w : I → GX G X) :
    IsPNonsingular p w = LinearIndependent (ZMod p) (fun i ↦ expSumRow (ZMod p) (w i)) := rfl

/-- Characterization of `TauCeti.GroupAlgGeom.IsPNonsingular`. -/
@[simp, grind =]
theorem isPNonsingular_iff {p : ℕ} {w : I → GX G X} :
    IsPNonsingular p w ↔ LinearIndependent (ZMod p) (fun i ↦ expSumRow (ZMod p) (w i)) := Iff.rfl

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.IsPNonsingularSystem`. -/
theorem isPNonsingularSystem_def (p : ℕ) (S : Set (GX G X)) :
    IsPNonsingularSystem p S = IsPNonsingular p (Subtype.val : S → GX G X) := rfl

/-- Characterization of `TauCeti.GroupAlgGeom.IsPNonsingularSystem`. -/
@[simp, grind =]
theorem isPNonsingularSystem_iff {p : ℕ} {S : Set (GX G X)} :
    IsPNonsingularSystem p S ↔ LinearIndependent (ZMod p) (fun s : S ↦ expSumRow (ZMod p) s.val) :=
  Iff.rfl

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.IsUnimodular`. -/
theorem isUnimodular_def (w : I → GX G X) :
    IsUnimodular w = ∀ p : ℕ, p.Prime → IsPNonsingular p w := rfl

/-- Characterization of `TauCeti.GroupAlgGeom.IsUnimodular`. -/
@[simp, grind =]
theorem isUnimodular_iff {w : I → GX G X} :
    IsUnimodular w ↔ ∀ p : ℕ, p.Prime → IsPNonsingular p w := Iff.rfl

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.IsUnimodularSystem`. -/
theorem isUnimodularSystem_def (S : Set (GX G X)) :
    IsUnimodularSystem S = IsUnimodular (Subtype.val : S → GX G X) := rfl

/-- Characterization of `TauCeti.GroupAlgGeom.IsUnimodularSystem`. -/
theorem isUnimodularSystem_iff {S : Set (GX G X)} :
    IsUnimodularSystem S ↔ ∀ p : ℕ, p.Prime → IsPNonsingularSystem p S := Iff.rfl

private lemma mapRange_intCast_linearCombination_int {R : Type*} [CommRing R]
    (w : I → GX G X) (c : I →₀ ℤ) :
    ((Finsupp.linearCombination ℤ (fun i ↦ exponentSum (w i)) c).mapRange
        (Int.cast : ℤ → R) Int.cast_zero) =
      Finsupp.linearCombination R
        (fun i ↦ (exponentSum (w i)).mapRange (Int.cast : ℤ → R) Int.cast_zero)
        (c.mapRange (Int.cast : ℤ → R) Int.cast_zero) := by
  ext x
  simp only [Finsupp.mapRange_apply, Finsupp.linearCombination_apply, Finsupp.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finsupp.sum_mapRange_index (by intro _; simp)]
  simp [Finsupp.sum, Int.cast_sum, Int.cast_mul]

/-- An indexed family `w : I → G[X]` is nonsingular if and only if its integer exponent-sum rows
`fun i ↦ exponentSum (w i)` are `ℤ`-linearly independent in `X →₀ ℤ`. -/
theorem isNonsingular_iff_linearIndependent_int {w : I → GX G X} :
    IsNonsingular w ↔ LinearIndependent ℤ (fun i ↦ exponentSum (w i)) := by
  rw [isNonsingular_iff, linearIndependent_iff, linearIndependent_iff]
  constructor
  · intro hQ c hc
    have hcQ : Finsupp.linearCombination ℚ (fun i ↦ expSumRow ℚ (w i))
        (c.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero) = 0 := by
      have hmap := mapRange_intCast_linearCombination_int (R := ℚ) w c
      rw [hc, Finsupp.mapRange_zero] at hmap
      exact hmap.symm
    exact Finsupp.mapRange_injective (Int.cast : ℤ → ℚ) Int.cast_zero Int.cast_injective
      ((hQ _ hcQ).trans Finsupp.mapRange_zero.symm)
  · intro hZ c hc
    let D : ℕ := ∏ i ∈ c.support, (c i).den
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun i _ ↦ (c i).den_pos).ne'
    let d : I →₀ ℤ := c.mapRange (fun q : ℚ ↦ q.num * (D / q.den : ℕ)) (by simp)
    have hd_cast : d.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero = (D : ℚ) • c := by
      ext i
      simp only [d, Finsupp.mapRange_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Int.cast_mul, Int.cast_natCast]
      by_cases hi : i ∈ c.support
      · have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem _ hi
        have hden_ne : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_pos.ne'
        calc ((c i).num : ℚ) * ((D / (c i).den : ℕ) : ℚ)
            = ((c i).num : ℚ) * ((D : ℚ) / ((c i).den : ℚ)) := by rw [Nat.cast_div hdvd hden_ne]
          _ = (D : ℚ) * (((c i).num : ℚ) / ((c i).den : ℚ)) := by ring
          _ = (D : ℚ) * c i := by rw [Rat.num_div_den]
      · simp [Finsupp.notMem_support_iff.mp hi]
    have hlinZ : Finsupp.linearCombination ℤ (fun i ↦ exponentSum (w i)) d = 0 := by
      apply Finsupp.mapRange_injective (Int.cast : ℤ → ℚ) Int.cast_zero Int.cast_injective
      rw [mapRange_intCast_linearCombination_int (R := ℚ) w d, hd_cast, map_smul]
      change (D : ℚ) • Finsupp.linearCombination ℚ (fun i ↦ expSumRow ℚ (w i)) c =
        Finsupp.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero 0
      rw [hc, smul_zero, Finsupp.mapRange_zero]
    have hDc0 : (D : ℚ) • c = 0 := by rw [← hd_cast, hZ d hlinZ, Finsupp.mapRange_zero]
    exact (smul_eq_zero.mp hDc0).resolve_left hD_ne

/-- For any prime `p`, every `p`-nonsingular family is nonsingular. -/
theorem IsPNonsingular.isNonsingular {w : I → GX G X} {p : ℕ} (hp : p.Prime)
    (hlin : IsPNonsingular p w) : IsNonsingular w := by
  rw [isNonsingular_iff_linearIndependent_int, linearIndependent_iff]
  intro c hc
  by_contra hc_ne
  let g : ℕ := c.support.gcd fun i ↦ (c i).natAbs
  have hg_pos : 0 < g := by
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hc_ne
    have hne : (c i₀).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Finsupp.mem_support_iff.mp hi₀)
    exact Nat.pos_of_ne_zero fun hg0 ↦ hne (zero_dvd_iff.mp (hg0 ▸ Finset.gcd_dvd hi₀))
  have hg_dvd : ∀ i : I, (g : ℤ) ∣ c i := fun i ↦ by
    by_cases hi : i ∈ c.support
    · exact Int.natCast_dvd.mpr (Finset.gcd_dvd hi)
    · rw [Finsupp.notMem_support_iff.mp hi]; exact dvd_zero _
  let c' : I →₀ ℤ := c.mapRange (fun z : ℤ ↦ z / (g : ℤ)) (Int.zero_ediv _)
  have hgc' : (g : ℤ) • c' = c := by
    ext i
    simp only [c', FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
    exact Int.mul_ediv_cancel' (hg_dvd i)
  have hlin' : Finsupp.linearCombination ℤ (fun i ↦ exponentSum (w i)) c' = 0 := by
    have hsmul : (g : ℤ) • Finsupp.linearCombination ℤ (fun i ↦ exponentSum (w i)) c' = 0 := by
      rw [← map_smul, hgc', hc]
    ext x
    have hx := DFunLike.congr_fun hsmul x
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply] at hx
    exact (mul_eq_zero.mp hx).resolve_left (Int.natCast_ne_zero.mpr hg_pos.ne')
  have hmod0 : c'.mapRange (Int.cast : ℤ → ZMod p) Int.cast_zero = 0 :=
    linearIndependent_iff.mp hlin _ (by
      have hmap := mapRange_intCast_linearCombination_int (R := ZMod p) w c'
      rw [hlin', Finsupp.mapRange_zero] at hmap
      exact hmap.symm)
  have hpg_dvd : ∀ i ∈ c.support, p * g ∣ (c i).natAbs := fun i hi ↦ by
    have hci' : (c' i : ZMod p) = 0 := by
      simpa [Finsupp.mapRange_apply] using DFunLike.congr_fun hmod0 i
    have hp_dvd_nat : p ∣ (c' i).natAbs :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (c' i) p).mp hci')
    have hmul_eq : g * (c' i).natAbs = (c i).natAbs := by
      have h1 : (g : ℤ) * c' i = c i := by
        simpa [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using DFunLike.congr_fun hgc' i
      rw [← h1, Int.natAbs_mul, Int.natAbs_natCast]
    rw [← hmul_eq, mul_comm p g]
    exact mul_dvd_mul_left g hp_dvd_nat
  have hle : p * g ≤ g := Nat.le_of_dvd hg_pos (Finset.dvd_gcd hpg_dvd)
  have hp_ge : 2 ≤ p := hp.two_le
  nlinarith

/-- If the modulo-`p` exponent-sum rows of `w : I → G[X]` are `(ZMod p)`-linearly independent for
a prime `p`, then `w` is nonsingular. -/
theorem isNonsingular_of_linearIndependent_exponentSumZMod {w : I → GX G X} {p : ℕ}
    (hp : p.Prime) (hlin : LinearIndependent (ZMod p) (fun i ↦ exponentSumZMod p (w i))) :
    IsNonsingular w :=
  IsPNonsingular.isNonsingular hp hlin

/-- For any prime `p`, every `p`-nonsingular system is nonsingular. -/
theorem IsPNonsingularSystem.isNonsingularSystem {p : ℕ} (hp : p.Prime) {S : Set (GX G X)}
    (hS : IsPNonsingularSystem p S) : IsNonsingularSystem S :=
  IsPNonsingular.isNonsingular hp hS

/-- Every unimodular family is `p`-nonsingular for each prime `p`. -/
theorem IsUnimodular.isPNonsingular {w : I → GX G X}
    (hw : IsUnimodular w) {p : ℕ} (hp : p.Prime) : IsPNonsingular p w := hw p hp

/-- Every unimodular system is `p`-nonsingular for each prime `p`. -/
theorem IsUnimodularSystem.isPNonsingularSystem {S : Set (GX G X)}
    (hS : IsUnimodularSystem S) {p : ℕ} (hp : p.Prime) : IsPNonsingularSystem p S := hS p hp

/-- Every unimodular family of equations is nonsingular. -/
theorem IsUnimodular.isNonsingular {w : I → GX G X} (hw : IsUnimodular w) : IsNonsingular w :=
  (hw 2 Nat.prime_two).isNonsingular Nat.prime_two

/-- Every unimodular system of equations is nonsingular. -/
theorem IsUnimodularSystem.isNonsingularSystem {S : Set (GX G X)} (hS : IsUnimodularSystem S) :
    IsNonsingularSystem S := IsUnimodular.isNonsingular hS

private theorem expSumRow_rat_ne_zero_iff (u : GX G X) :
    expSumRow ℚ u ≠ 0 ↔ ∃ x : X, expSum x u ≠ 0 := by simp [Finsupp.ext_iff, Int.cast_eq_zero]

private theorem expSumRow_zmod_ne_zero_iff (p : ℕ) (u : GX G X) :
    expSumRow (ZMod p) u ≠ 0 ↔ ∃ x : X, ¬ (p : ℤ) ∣ expSum x u := by
  simp [Finsupp.ext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem forall_prime_not_dvd_iff_eq_one_or_neg_one (k : ℤ) :
    (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ k) ↔ k = 1 ∨ k = -1 := by
  refine ⟨fun hk ↦ ?_, fun h _ hp hdvd ↦ ?_⟩
  · by_cases hk0 : k = 0
    · exact False.elim (hk 2 Nat.prime_two (hk0 ▸ dvd_zero 2))
    · by_cases hk1 : k.natAbs = 1
      · exact Int.natAbs_eq_iff.mp hk1
      · have h2 : 2 ≤ k.natAbs := by have := Int.natAbs_pos.mpr hk0; omega
        exact False.elim (hk k.natAbs.minFac (Nat.minFac_prime (by omega))
          (Int.natCast_dvd.mpr (Nat.minFac_dvd k.natAbs)))
  · rcases h with rfl | rfl
    · exact hp.not_dvd_one (Int.natCast_dvd.mp hdvd)
    · exact hp.not_dvd_one (by simpa using Int.natCast_dvd.mp hdvd)

/-- A singleton family `w : PUnit → GX G X` is nonsingular iff some variable has nonzero exponent
sum. -/
theorem isNonsingular_punit_iff {w : PUnit → GX G X} :
    IsNonsingular w ↔ ∃ x : X, expSum x (w PUnit.unit) ≠ 0 := by
  rw [isNonsingular_iff, linearIndependent_unique_iff, ← expSumRow_rat_ne_zero_iff]

/-- A singleton system `{u}` is nonsingular iff `expSum x u ≠ 0` for some variable `x`. -/
theorem isNonsingularSystem_singleton_iff (u : GX G X) :
    IsNonsingularSystem ({u} : Set (GX G X)) ↔ ∃ x : X, expSum x u ≠ 0 := by
  let _ : Unique ({u} : Set (GX G X)) := Set.uniqueSingleton u
  rw [isNonsingularSystem_iff, linearIndependent_unique_iff]
  exact expSumRow_rat_ne_zero_iff u

/-- For prime `p`, `w : PUnit → GX G X` is `p`-nonsingular iff some variable has exponent sum not
divisible by `p`. -/
theorem isPNonsingular_punit_iff {p : ℕ} (hp : p.Prime) {w : PUnit → GX G X} :
    IsPNonsingular p w ↔ ∃ x : X, ¬ (p : ℤ) ∣ expSum x (w PUnit.unit) := by
  have _ : Fact p.Prime := ⟨hp⟩
  rw [isPNonsingular_iff, linearIndependent_unique_iff, ← expSumRow_zmod_ne_zero_iff]

/-- For prime `p`, `{u}` is `p`-nonsingular iff some variable has exponent sum not divisible by
`p`. -/
theorem isPNonsingularSystem_singleton_iff {p : ℕ} (hp : p.Prime) (u : GX G X) :
    IsPNonsingularSystem p ({u} : Set (GX G X)) ↔ ∃ x : X, ¬ (p : ℤ) ∣ expSum x u := by
  have _ : Fact p.Prime := ⟨hp⟩
  let _ : Unique ({u} : Set (GX G X)) := Set.uniqueSingleton u
  rw [isPNonsingularSystem_iff, linearIndependent_unique_iff]
  exact expSumRow_zmod_ne_zero_iff p u

/-- A single equation `{u}` in `[Unique X]` is nonsingular iff `expSum default u ≠ 0`. -/
theorem isNonsingularSystem_singleton_iff_of_unique [Unique X] (u : GX G X) :
    IsNonsingularSystem ({u} : Set (GX G X)) ↔ expSum default u ≠ 0 := by
  rw [isNonsingularSystem_singleton_iff, Unique.exists_iff]

/-- For prime `p`, `{u}` in `[Unique X]` is `p`-nonsingular iff `¬ (p : ℤ) ∣ expSum default u`. -/
theorem isPNonsingularSystem_singleton_iff_of_unique [Unique X] {p : ℕ} (hp : p.Prime)
    (u : GX G X) :
    IsPNonsingularSystem p ({u} : Set (GX G X)) ↔ ¬ (p : ℤ) ∣ expSum default u := by
  rw [isPNonsingularSystem_singleton_iff hp, Unique.exists_iff]

/-- A single equation `{u}` in `[Unique X]` is unimodular iff `expSum default u` is `1` or `-1`. -/
theorem isUnimodularSystem_singleton_iff_of_unique [Unique X] (u : GX G X) :
    IsUnimodularSystem ({u} : Set (GX G X)) ↔ expSum default u = 1 ∨ expSum default u = -1 := by
  rw [isUnimodularSystem_iff,
    forall₂_congr fun p hp ↦ isPNonsingularSystem_singleton_iff_of_unique hp u]
  exact forall_prime_not_dvd_iff_eq_one_or_neg_one (expSum default u)

/-- A single equation `{u}` in `PUnit` variables is unimodular iff `|expSum PUnit.unit u| = 1`. -/
theorem isUnimodularSystem_singleton_punit_iff_abs (u : GX G PUnit) :
    IsUnimodularSystem ({u} : Set (GX G PUnit)) ↔ |expSum PUnit.unit u| = 1 := by
  rw [isUnimodularSystem_singleton_iff_of_unique, abs_eq (by decide : (0 : ℤ) ≤ 1)]

/-- A single equation `w` in a single unknown (`PUnit.{v₁ + 1}`) is nonsingular if and only if the
exponent sum of the unknown in `w` is nonzero. -/
theorem isNonsingular_singleton_iff (w : GX G PUnit.{v₁ + 1}) :
    IsNonsingular (fun _ : PUnit.{v₂ + 1} ↦ w) ↔ exponentSum w PUnit.unit ≠ 0 := by
  rw [isNonsingular_iff, linearIndependent_unique_iff, expSumRow_rat_ne_zero_iff,
    Unique.exists_iff]
  rfl

/-- For prime `p`, a `PUnit → GX G PUnit` family is `p`-nonsingular iff `p` does not divide its
exponent sum. -/
theorem isPNonsingular_punit_punit_iff {p : ℕ} (hp : p.Prime) {w : PUnit → GX G PUnit} :
    IsPNonsingular p w ↔ ¬ (p : ℤ) ∣ expSum PUnit.unit (w PUnit.unit) := by
  rw [isPNonsingular_punit_iff hp, Unique.exists_iff]

/-- A single equation `w` in a single unknown (`PUnit.{v₁ + 1}`) is unimodular if and only if the
exponent sum of the unknown in `w` is `1` or `-1`. -/
theorem isUnimodular_singleton_iff (w : GX G PUnit.{v₁ + 1}) :
    IsUnimodular (fun _ : PUnit.{v₂ + 1} ↦ w) ↔
      exponentSum w PUnit.unit = 1 ∨ exponentSum w PUnit.unit = -1 := by
  have h1 : ∀ p : ℕ, p.Prime →
      (IsPNonsingular p (fun _ : PUnit.{v₂ + 1} ↦ w) ↔
        ¬ (p : ℤ) ∣ exponentSum w PUnit.unit) := fun p hp ↦ by
    have _ : Fact p.Prime := ⟨hp⟩
    rw [isPNonsingular_iff, linearIndependent_unique_iff, expSumRow_zmod_ne_zero_iff,
      Unique.exists_iff]
    rfl
  rw [isUnimodular_iff, forall₂_congr h1]
  exact forall_prime_not_dvd_iff_eq_one_or_neg_one (exponentSum w PUnit.unit)

/-- A `PUnit → GX G PUnit` family is nonsingular iff its exponent sum is nonzero. -/
theorem isNonsingular_punit_punit_iff {w : PUnit → GX G PUnit} :
    IsNonsingular w ↔ expSum PUnit.unit (w PUnit.unit) ≠ 0 := by
  rw [isNonsingular_punit_iff, Unique.exists_iff]

/-- A `PUnit → GX G PUnit` family is unimodular iff its exponent sum is `1` or `-1`. -/
theorem isUnimodular_punit_punit_iff {w : PUnit → GX G PUnit} :
    IsUnimodular w ↔
      expSum PUnit.unit (w PUnit.unit) = 1 ∨ expSum PUnit.unit (w PUnit.unit) = -1 := by
  rw [isUnimodular_iff, forall₂_congr fun p hp ↦ isPNonsingular_punit_punit_iff hp]
  exact forall_prime_not_dvd_iff_eq_one_or_neg_one (expSum PUnit.unit (w PUnit.unit))

/-- Specialization of `isNonsingular_singleton_iff` to `Unit`. -/
theorem isNonsingular_unit_iff (w : GX G Unit) :
    IsNonsingular (fun _ : Unit ↦ w) ↔ exponentSum w () ≠ 0 :=
  isNonsingular_singleton_iff w

/-- Specialization of `isUnimodular_singleton_iff` to `Unit`. -/
theorem isUnimodular_unit_iff (w : GX G Unit) :
    IsUnimodular (fun _ : Unit ↦ w) ↔ exponentSum w () = 1 ∨ exponentSum w () = -1 :=
  isUnimodular_singleton_iff w

/-- No single conjugacy equation `x g₁ x⁻¹ = g₂` is nonsingular. -/
theorem not_isNonsingular_conjEquationWord (g₁ g₂ : G) :
    ¬ IsNonsingular (fun _ : PUnit.{v₁ + 1} ↦ conjEquationWord g₁ g₂) := by
  rw [isNonsingular_singleton_iff, exponentSum_conjEquationWord]; simp

/-- Reindexing along an injective map `f : J → I` preserves nonsingularity. -/
theorem IsNonsingular.comp_injective {w : I → GX G X} (hw : IsNonsingular w)
    {f : J → I} (hf : Function.Injective f) : IsNonsingular (w ∘ f) :=
  LinearIndependent.comp hw f hf

/-- Reindexing along an injective map `f : J → I` preserves `p`-nonsingularity. -/
theorem IsPNonsingular.comp_injective {p : ℕ} {w : I → GX G X} (hw : IsPNonsingular p w)
    {f : J → I} (hf : Function.Injective f) : IsPNonsingular p (w ∘ f) :=
  LinearIndependent.comp hw f hf

/-- Reindexing along an injective map `f : J → I` preserves unimodularity. -/
theorem IsUnimodular.comp_injective {w : I → GX G X} (hw : IsUnimodular w)
    {f : J → I} (hf : Function.Injective f) : IsUnimodular (w ∘ f) :=
  fun p hp ↦ (hw p hp).comp f hf

/-- Nonsingularity passes to subsystems. -/
theorem IsNonsingularSystem.mono {S T : Set (GX G X)} (hST : S ⊆ T) (hT : IsNonsingularSystem T) :
    IsNonsingularSystem S :=
  LinearIndependent.comp hT (Set.inclusion hST) (Set.inclusion_injective hST)

/-- `p`-nonsingularity passes to subsystems. -/
theorem IsPNonsingularSystem.mono {p : ℕ} {S T : Set (GX G X)} (hST : S ⊆ T)
    (hT : IsPNonsingularSystem p T) : IsPNonsingularSystem p S :=
  LinearIndependent.comp hT (Set.inclusion hST) (Set.inclusion_injective hST)

/-- Unimodularity passes to subsystems. -/
theorem IsUnimodularSystem.mono {S T : Set (GX G X)} (hST : S ⊆ T) (hT : IsUnimodularSystem T) :
    IsUnimodularSystem S := fun p hp ↦ IsPNonsingularSystem.mono hST (hT p hp)

/-- The empty system is nonsingular. -/
theorem isNonsingularSystem_empty : IsNonsingularSystem (∅ : Set (GX G X)) :=
  linearIndependent_empty_type

/-- The empty system is `p`-nonsingular. -/
theorem isPNonsingularSystem_empty (p : ℕ) : IsPNonsingularSystem p (∅ : Set (GX G X)) :=
  linearIndependent_empty_type

/-- The empty system is unimodular. -/
@[simp]
theorem isUnimodularSystem_empty : IsUnimodularSystem (∅ : Set (GX G X)) :=
  fun _ _ ↦ isPNonsingularSystem_empty _

/-- Pushing coefficients along `φ : G →* H` preserves nonsingularity. -/
theorem IsNonsingular.map_left (φ : G →* H) {w : I → GX G X} (hw : IsNonsingular w) :
    IsNonsingular (fun i ↦ Monoid.Coprod.map φ (MonoidHom.id (FreeGroup X)) (w i)) := by
  simpa only [IsNonsingular, expSumRow_def, Finsupp.mapRange.addMonoidHom_apply,
    exponentSum_map_left] using hw

/-- Pushing coefficients along `φ : G →* H` preserves unimodularity. -/
theorem IsUnimodular.map_left (φ : G →* H) {w : I → GX G X} (hw : IsUnimodular w) :
    IsUnimodular (fun i ↦ Monoid.Coprod.map φ (MonoidHom.id (FreeGroup X)) (w i)) :=
  fun p hp ↦ by
    simpa only [IsPNonsingular, expSumRow_def, Finsupp.mapRange.addMonoidHom_apply,
      exponentSum_map_left] using hw p hp

private theorem linearIndependent_expSumRow_map_iff (R : Type*) [Ring R] {Y : Type*}
    (f : G →* H) (e : X ↪ Y) (w : I → GX G X) :
    LinearIndependent R (fun i ↦ expSumRow R (Monoid.Coprod.map f (FreeGroup.map e) (w i))) ↔
      LinearIndependent R (fun i ↦ expSumRow R (w i)) := by
  have hker : LinearMap.ker (Finsupp.lmapDomain R R e) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (Finsupp.mapDomain_injective e.injective)
  have hcomp : (fun i ↦ expSumRow R (Monoid.Coprod.map f (FreeGroup.map e) (w i))) =
      (Finsupp.lmapDomain R R e) ∘ (fun i ↦ expSumRow R (w i)) := by
    funext i; simp [Finsupp.lmapDomain_apply]
  rw [hcomp, LinearMap.linearIndependent_iff _ hker]

/-- Changing coefficients and injectively renaming variables preserves nonsingularity. -/
theorem isNonsingular_map_iff {Y : Type*} (f : G →* H) (e : X ↪ Y) (w : I → GX G X) :
    IsNonsingular (fun i ↦ Monoid.Coprod.map f (FreeGroup.map e) (w i)) ↔ IsNonsingular w :=
  linearIndependent_expSumRow_map_iff ℚ f e w

/-- Changing coefficients and injectively renaming variables preserves `p`-nonsingularity. -/
theorem isPNonsingular_map_iff {Y : Type*} (p : ℕ) (f : G →* H) (e : X ↪ Y) (w : I → GX G X) :
    IsPNonsingular p (fun i ↦ Monoid.Coprod.map f (FreeGroup.map e) (w i)) ↔
      IsPNonsingular p w :=
  linearIndependent_expSumRow_map_iff (ZMod p) f e w

/-- Changing coefficients and injectively renaming variables preserves unimodularity. -/
theorem isUnimodular_map_iff {Y : Type*} (f : G →* H) (e : X ↪ Y) (w : I → GX G X) :
    IsUnimodular (fun i ↦ Monoid.Coprod.map f (FreeGroup.map e) (w i)) ↔ IsUnimodular w :=
  forall₂_congr fun p _ ↦ isPNonsingular_map_iff p f e w

private noncomputable def retractMapVars {Y : Type*} (e : X ↪ Y) : GX G Y →* GX G X :=
  eval (inl : G →* GX G X) fun y ↦
    @dite _ (∃ x : X, e x = y) (Classical.dec _) (fun h ↦ inr (FreeGroup.of h.choose)) (fun _ ↦ 1)

private theorem retractMapVars_comp {Y : Type*} (e : X ↪ Y) :
    (retractMapVars (G := G) e).comp (Monoid.Coprod.map (.id G) (FreeGroup.map e)) =
      .id (GX G X) := by
  refine Monoid.Coprod.hom_ext (by ext g; simp [retractMapVars]) (FreeGroup.ext_hom _ _ fun x ↦ ?_)
  have hex : ∃ x' : X, e x' = e x := ⟨x, rfl⟩
  simp only [MonoidHom.comp_apply, Monoid.Coprod.map_apply_inr, FreeGroup.map.of,
    retractMapVars, eval_inr_of, MonoidHom.id_apply, dite_eq_left_of_eq_true (eq_true hex)]
  rw [e.injective hex.choose_spec]

/-- Injectively renaming variables induces an injective homomorphism `GX G X →* GX G Y`. -/
theorem map_id_freeGroup_injective {Y : Type*} (e : X ↪ Y) :
    Function.Injective (Monoid.Coprod.map (.id G) (FreeGroup.map e)) :=
  Function.HasLeftInverse.injective ⟨retractMapVars e, fun w ↦ by
    simpa only [MonoidHom.comp_apply, MonoidHom.id_apply] using
      DFunLike.congr_fun (retractMapVars_comp (G := G) e) w⟩

private theorem linearIndependent_expSumRow_image_map_iff (R : Type*) [Ring R] {Y : Type*}
    (e : X ↪ Y) (S : Set (GX G X)) :
    LinearIndependent R
        (fun s : (Monoid.Coprod.map (.id G) (FreeGroup.map e)) '' S ↦ expSumRow R s.val) ↔
      LinearIndependent R (fun s : S ↦ expSumRow R s.val) := by
  let m : GX G X →* GX G Y := Monoid.Coprod.map (.id G) (FreeGroup.map e)
  let φ : S ≃ (m '' S) := Equiv.Set.image m S (map_id_freeGroup_injective e)
  have h1 : (fun s : S ↦ expSumRow R (m s.val)) =
      (fun t : (m '' S) ↦ expSumRow R t.val) ∘ φ := rfl
  have h2 : (fun t : (m '' S) ↦ expSumRow R t.val) =
      (fun s : S ↦ expSumRow R (m s.val)) ∘ φ.symm := by
    funext t; exact congrArg (expSumRow R) (congrArg Subtype.val (φ.apply_symm_apply t)).symm
  exact ⟨fun h ↦ (linearIndependent_expSumRow_map_iff R (.id G) e Subtype.val).mp
      (h1 ▸ h.comp φ φ.injective),
    fun h ↦ h2 ▸ ((linearIndependent_expSumRow_map_iff R (.id G) e Subtype.val).mpr h).comp
      φ.symm φ.symm.injective⟩

/-- Injectively renaming variables preserves nonsingularity of a system `S`. -/
theorem isNonsingularSystem_image_map_iff {Y : Type*} (e : X ↪ Y) (S : Set (GX G X)) :
    IsNonsingularSystem ((Monoid.Coprod.map (.id G) (FreeGroup.map e)) '' S) ↔
      IsNonsingularSystem S := linearIndependent_expSumRow_image_map_iff ℚ e S

/-- Injectively renaming variables preserves `p`-nonsingularity of a system `S`. -/
theorem isPNonsingularSystem_image_map_iff {Y : Type*} (p : ℕ) (e : X ↪ Y) (S : Set (GX G X)) :
    IsPNonsingularSystem p ((Monoid.Coprod.map (.id G) (FreeGroup.map e)) '' S) ↔
      IsPNonsingularSystem p S := linearIndependent_expSumRow_image_map_iff (ZMod p) e S

/-- Injectively renaming variables preserves unimodularity of a system `S`. -/
theorem isUnimodularSystem_image_map_iff {Y : Type*} (e : X ↪ Y) (S : Set (GX G X)) :
    IsUnimodularSystem ((Monoid.Coprod.map (.id G) (FreeGroup.map e)) '' S) ↔
      IsUnimodularSystem S := forall₂_congr fun p _ ↦ isPNonsingularSystem_image_map_iff p e S

/-- An indexed family is nonsingular iff every finite subfamily is nonsingular. -/
theorem isNonsingular_iff_forall_finset {w : I → GX G X} :
    IsNonsingular w ↔ ∀ s : Finset I, IsNonsingular (w ∘ (Subtype.val : s → I)) :=
  linearIndependent_iff_linearIndepOn_finset

/-- An indexed family is `p`-nonsingular iff every finite subfamily is `p`-nonsingular. -/
theorem isPNonsingular_iff_forall_finset {p : ℕ} {w : I → GX G X} :
    IsPNonsingular p w ↔ ∀ s : Finset I, IsPNonsingular p (w ∘ (Subtype.val : s → I)) :=
  linearIndependent_iff_linearIndepOn_finset

/-- An indexed family is unimodular iff every finite subfamily is unimodular. -/
theorem isUnimodular_iff_forall_finset {w : I → GX G X} :
    IsUnimodular w ↔ ∀ s : Finset I, IsUnimodular (w ∘ (Subtype.val : s → I)) :=
  ⟨fun h s p hp ↦ (isPNonsingular_iff_forall_finset.mp (h p hp)) s,
    fun h p hp ↦ isPNonsingular_iff_forall_finset.mpr fun s ↦ h s p hp⟩

private theorem linearIndependent_expSumRow_iff_forall_finite (R : Type*) [Ring R]
    (S : Set (GX G X)) :
    LinearIndependent R (fun s : S ↦ expSumRow R s.val) ↔
      ∀ S₀ ⊆ S, S₀.Finite → LinearIndependent R (fun s : S₀ ↦ expSumRow R s.val) := by
  refine ⟨fun h S₀ hS₀ _ ↦ h.comp (Set.inclusion hS₀) (Set.inclusion_injective hS₀), fun hfin ↦ ?_⟩
  rw [linearIndependent_iff_linearIndepOn_finset]; intro s
  let S₀ : Set (GX G X) := Subtype.val '' (s : Set S)
  let φ : s → S₀ := fun x ↦ ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
  exact (hfin S₀ (Set.image_subset_iff.mpr fun x _ ↦ x.property)
    (s.finite_toSet.image Subtype.val)).comp
    φ fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : S₀ ↦ z.val) h))

/-- A system `S` is nonsingular iff every finite subsystem `S₀ ⊆ S` is nonsingular. -/
theorem isNonsingularSystem_iff_forall_finite {S : Set (GX G X)} :
    IsNonsingularSystem S ↔ ∀ S₀ ⊆ S, S₀.Finite → IsNonsingularSystem S₀ :=
  linearIndependent_expSumRow_iff_forall_finite ℚ S

/-- A system `S` is `p`-nonsingular iff every finite subsystem `S₀ ⊆ S` is `p`-nonsingular. -/
theorem isPNonsingularSystem_iff_forall_finite {p : ℕ} {S : Set (GX G X)} :
    IsPNonsingularSystem p S ↔ ∀ S₀ ⊆ S, S₀.Finite → IsPNonsingularSystem p S₀ :=
  linearIndependent_expSumRow_iff_forall_finite (ZMod p) S

/-- A system `S` is unimodular iff every finite subsystem `S₀ ⊆ S` is unimodular. -/
theorem isUnimodularSystem_iff_forall_finite {S : Set (GX G X)} :
    IsUnimodularSystem S ↔ ∀ S₀ ⊆ S, S₀.Finite → IsUnimodularSystem S₀ :=
  ⟨fun h S₀ hS₀ hfin p hp ↦ (isPNonsingularSystem_iff_forall_finite.mp (h p hp)) S₀ hS₀ hfin,
    fun h p hp ↦ isPNonsingularSystem_iff_forall_finite.mpr fun S₀ hS₀ hfin ↦ h S₀ hS₀ hfin p hp⟩

/-- Every nonsingular family `w : I → GX G X` is injective. -/
theorem IsNonsingular.injective {w : I → GX G X} (hw : IsNonsingular w) :
    Function.Injective w :=
  fun _ _ heq ↦ LinearIndependent.injective hw (congrArg (expSumRow ℚ) heq)

/-- For prime `p`, every `p`-nonsingular family `w : I → GX G X` is injective. -/
theorem IsPNonsingular.injective {p : ℕ} (hp : p.Prime) {w : I → GX G X}
    (hw : IsPNonsingular p w) : Function.Injective w :=
  have _ : Fact p.Prime := ⟨hp⟩
  fun _ _ heq ↦ LinearIndependent.injective hw (congrArg (expSumRow (ZMod p)) heq)

/-- Every unimodular family `w : I → GX G X` is injective. -/
theorem IsUnimodular.injective {w : I → GX G X} (hw : IsUnimodular w) :
    Function.Injective w := hw.isNonsingular.injective

private theorem linearIndependent_expSumRow_iff_range_and_injective (R : Type*) [Ring R]
    [Nontrivial R] {w : I → GX G X} :
    LinearIndependent R (fun i ↦ expSumRow R (w i)) ↔
      LinearIndependent R (fun s : Set.range w ↦ expSumRow R s.val) ∧ Function.Injective w := by
  constructor
  · intro hw
    have hinj : Function.Injective w := fun _ _ heq ↦ hw.injective (congrArg (expSumRow R) heq)
    let e : I ≃ Set.range w := Equiv.ofInjective w hinj
    refine ⟨?_, hinj⟩
    have hcomp : (fun s : Set.range w ↦ expSumRow R s.val) =
        (fun i ↦ expSumRow R (w i)) ∘ e.symm := by
      funext ⟨y, hy⟩
      exact congrArg (expSumRow R) (congrArg Subtype.val (e.apply_symm_apply _)).symm
    exact hcomp ▸ hw.comp e.symm e.symm.injective
  · rintro ⟨hS, hinj⟩
    exact hS.comp (Equiv.ofInjective w hinj) (Equiv.ofInjective w hinj).injective

/-- An indexed family is nonsingular iff its range is a nonsingular system and `w` is injective. -/
theorem isNonsingular_iff_system_and_injective {w : I → GX G X} :
    IsNonsingular w ↔ IsNonsingularSystem (Set.range w) ∧ Function.Injective w :=
  linearIndependent_expSumRow_iff_range_and_injective ℚ

/-- For prime `p`, `w` is `p`-nonsingular iff its range is a `p`-nonsingular system and `w` is
injective. -/
theorem isPNonsingular_iff_system_and_injective {p : ℕ} (hp : p.Prime) {w : I → GX G X} :
    IsPNonsingular p w ↔ IsPNonsingularSystem p (Set.range w) ∧ Function.Injective w :=
  have _ : Fact p.Prime := ⟨hp⟩
  linearIndependent_expSumRow_iff_range_and_injective (ZMod p)

/-- An indexed family is unimodular iff its range is a unimodular system and `w` is injective. -/
theorem isUnimodular_iff_system_and_injective {w : I → GX G X} :
    IsUnimodular w ↔ IsUnimodularSystem (Set.range w) ∧ Function.Injective w :=
  ⟨fun hw ↦ ⟨fun p hp ↦ ((isPNonsingular_iff_system_and_injective hp).mp (hw p hp)).1,
      hw.injective⟩,
    fun ⟨hS, hinj⟩ p hp ↦ (isPNonsingular_iff_system_and_injective hp).mpr ⟨hS p hp, hinj⟩⟩

end NonsingularSystems

/-! ### 3. Mikheenko's `3 × 3` Example -/

section MikheenkoExample

/-- Mikheenko's `3 × 3` system of equations in `(x, y, z) : Fin 3` over any group `G`:
`[x, y] x^2 g₁ y^{-3} = 1`, `[y, z] z = 1`, `x g₂ y g₃ z = 1`, with `[a, b] = a⁻¹ b⁻¹ a b`. -/
def mikheenkoWords {G : Type*} [Group G] (g₁ g₂ g₃ : G) : Fin 3 → GX G (Fin 3) :=
  let x : GX G (Fin 3) := inr (FreeGroup.of 0)
  let y : GX G (Fin 3) := inr (FreeGroup.of 1)
  let z : GX G (Fin 3) := inr (FreeGroup.of 2)
  fun j ↦ match j with
    | 0 => x⁻¹ * y⁻¹ * x * y * x ^ 2 * inl g₁ * y ^ (-3 : ℤ)
    | 1 => y⁻¹ * z⁻¹ * y * z * z
    | 2 => x * inl g₂ * y * inl g₃ * z

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.mikheenkoWords`. -/
theorem mikheenkoWords_def {G : Type*} [Group G] (g₁ g₂ g₃ : G) :
    mikheenkoWords g₁ g₂ g₃ =
      let x : GX G (Fin 3) := inr (FreeGroup.of 0)
      let y : GX G (Fin 3) := inr (FreeGroup.of 1)
      let z : GX G (Fin 3) := inr (FreeGroup.of 2)
      fun j ↦ match j with
        | 0 => x⁻¹ * y⁻¹ * x * y * x ^ 2 * inl g₁ * y ^ (-3 : ℤ)
        | 1 => y⁻¹ * z⁻¹ * y * z * z
        | 2 => x * inl g₂ * y * inl g₃ * z := rfl

/-- Exponent-sum matrix entries of Mikheenko's `3 × 3` system. -/
@[simp, grind =]
theorem expSum_mikheenkoWords {G : Type*} [Group G] (g₁ g₂ g₃ : G) (j i : Fin 3) :
    expSum i (mikheenkoWords g₁ g₂ g₃ j) =
      match j, i with
      | 0, 0 => 2 | 0, 1 => -3 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 0  | 1, 2 => 1
      | 2, 0 => 1 | 2, 1 => 1  | 2, 2 => 1 := by
  fin_cases j <;> fin_cases i <;> simp [mikheenkoWords]

private theorem mikheenkoWords_linearIndependent_of_five_regular {G R : Type*} [Group G]
    [CommRing R] (g₁ g₂ g₃ : G) (h5 : ∀ r : R, (5 : R) * r = 0 → r = 0) :
    LinearIndependent R (fun j ↦ expSumRow R (mikheenkoWords g₁ g₂ g₃ j)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have h0 : c 0 * 2 + c 2 = 0 := by
    simpa [Fin.sum_univ_three, expSumRow_apply] using congrArg (fun f : Fin 3 →₀ R ↦ f 0) hc
  have h1 : -(c 0 * 3) + c 2 = 0 := by
    simpa [Fin.sum_univ_three, expSumRow_apply] using congrArg (fun f : Fin 3 →₀ R ↦ f 1) hc
  have h2 : c 1 + c 2 = 0 := by
    simpa [Fin.sum_univ_three, expSumRow_apply] using congrArg (fun f : Fin 3 →₀ R ↦ f 2) hc
  have h5c0 : (5 : R) * c 0 = 0 := by
    have hdiff := congrArg₂ (· - ·) h0 h1
    have hcalc : c 0 * 2 + c 2 - (-(c 0 * 3) + c 2) = (5 : R) * c 0 := by ring
    rw [hcalc, sub_zero] at hdiff; exact hdiff
  have hc0 : c 0 = 0 := h5 (c 0) h5c0
  have hc2 : c 2 = 0 := by simpa [hc0] using h0
  have hc1 : c 1 = 0 := by simpa [hc2] using h2
  fin_cases j <;> assumption

/-- Mikheenko's `3 × 3` system is nonsingular over every group `G`. -/
theorem isNonsingular_mikheenkoWords {G : Type*} [Group G] (g₁ g₂ g₃ : G) :
    IsNonsingular (mikheenkoWords g₁ g₂ g₃) :=
  mikheenkoWords_linearIndependent_of_five_regular g₁ g₂ g₃ fun _ hr ↦
    (mul_eq_zero.mp hr).resolve_left (by norm_num)

/-- Mikheenko's `3 × 3` system is `2`-nonsingular over every group `G`. -/
theorem isPNonsingular_two_mikheenkoWords {G : Type*} [Group G] (g₁ g₂ g₃ : G) :
    IsPNonsingular 2 (mikheenkoWords g₁ g₂ g₃) :=
  mikheenkoWords_linearIndependent_of_five_regular g₁ g₂ g₃ fun _ hr ↦ by
    have h1 : (5 : ZMod 2) = 1 := by decide
    simpa [h1] using hr

/-- Mikheenko's `3 × 3` system is `3`-nonsingular over every group `G`. -/
theorem isPNonsingular_three_mikheenkoWords {G : Type*} [Group G] (g₁ g₂ g₃ : G) :
    IsPNonsingular 3 (mikheenkoWords g₁ g₂ g₃) :=
  mikheenkoWords_linearIndependent_of_five_regular g₁ g₂ g₃ fun _ hr ↦ by
    have h2 : (5 : ZMod 3) = 2 := by decide
    rw [h2] at hr; exact (mul_eq_zero.mp hr).resolve_left (by decide)

/-- Mikheenko's `3 × 3` system is not `5`-nonsingular over any group `G`. -/
theorem not_isPNonsingular_five_mikheenkoWords {G : Type*} [Group G] (g₁ g₂ g₃ : G) :
    ¬ IsPNonsingular 5 (mikheenkoWords g₁ g₂ g₃) := by
  intro h5; let c : Fin 3 → ZMod 5 := ![1, 2, 3]
  have hzero : ∑ j : Fin 3, c j • expSumRow (ZMod 5) (mikheenkoWords g₁ g₂ g₃ j) = 0 := by
    ext i; rw [FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_three]
    change c 0 * (expSum i (mikheenkoWords g₁ g₂ g₃ 0) : ZMod 5) +
      c 1 * (expSum i (mikheenkoWords g₁ g₂ g₃ 1) : ZMod 5) +
      c 2 * (expSum i (mikheenkoWords g₁ g₂ g₃ 2) : ZMod 5) = 0
    fin_cases i <;> rw [expSum_mikheenkoWords, expSum_mikheenkoWords, expSum_mikheenkoWords]
    · exact (by decide : (1 : ZMod 5) * ↑(2 : ℤ) + 2 * ↑(0 : ℤ) + 3 * ↑(1 : ℤ) = 0)
    · exact (by decide : (1 : ZMod 5) * ↑(-3 : ℤ) + 2 * ↑(0 : ℤ) + 3 * ↑(1 : ℤ) = 0)
    · exact (by decide : (1 : ZMod 5) * ↑(0 : ℤ) + 2 * ↑(1 : ℤ) + 3 * ↑(1 : ℤ) = 0)
  exact (by decide : (1 : ZMod 5) ≠ 0) (Fintype.linearIndependent_iff.mp h5 c hzero 0)

/-- Mikheenko's `3 × 3` system is not unimodular over any group `G`. -/
theorem not_isUnimodular_mikheenkoWords {G : Type*} [Group G] (g₁ g₂ g₃ : G) :
    ¬ IsUnimodular (mikheenkoWords g₁ g₂ g₃) :=
  fun hU ↦ not_isPNonsingular_five_mikheenkoWords g₁ g₂ g₃ (hU 5 (by decide : Nat.Prime 5))

/-- `Set.range` version of Mikheenko's `3 × 3` witness: nonsingular, `2`-nonsingular,
`3`-nonsingular, not `5`-nonsingular, and not unimodular over every group `G`. -/
theorem mikheenkoWords_system_properties {G : Type*} [Group G] (g₁ g₂ g₃ : G) :
    IsNonsingularSystem (Set.range (mikheenkoWords g₁ g₂ g₃)) ∧
      IsPNonsingularSystem 2 (Set.range (mikheenkoWords g₁ g₂ g₃)) ∧
      IsPNonsingularSystem 3 (Set.range (mikheenkoWords g₁ g₂ g₃)) ∧
      ¬ IsPNonsingularSystem 5 (Set.range (mikheenkoWords g₁ g₂ g₃)) ∧
      ¬ IsUnimodularSystem (Set.range (mikheenkoWords g₁ g₂ g₃)) := by
  have hinj := (isNonsingular_mikheenkoWords g₁ g₂ g₃).injective
  refine ⟨(isNonsingular_iff_system_and_injective.mp
      (isNonsingular_mikheenkoWords g₁ g₂ g₃)).1,
    ((isPNonsingular_iff_system_and_injective Nat.prime_two).mp
      (isPNonsingular_two_mikheenkoWords g₁ g₂ g₃)).1,
    ((isPNonsingular_iff_system_and_injective Nat.prime_three).mp
      (isPNonsingular_three_mikheenkoWords g₁ g₂ g₃)).1,
    fun h5 ↦ not_isPNonsingular_five_mikheenkoWords g₁ g₂ g₃
      ((isPNonsingular_iff_system_and_injective (by decide : Nat.Prime 5)).mpr ⟨h5, hinj⟩),
    fun hU ↦ not_isUnimodular_mikheenkoWords g₁ g₂ g₃
      (isUnimodular_iff_system_and_injective.mpr ⟨hU, hinj⟩)⟩

end MikheenkoExample

end TauCeti.GroupAlgGeom
