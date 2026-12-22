module

public import PaperLib.Algebra.TransposedPoisson.Graded

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.TrivSqZeroExt.Basic
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Graded Poisson Algebras, Gerstenhaber Algebras, and Unital Transposed Rigidity

This module develops `ℤ`-graded Poisson algebras of arbitrary integer degree `k`, Gerstenhaber
algebras (`k = -1`), transposed Gerstenhaber algebras, the trilinear Gerstenhaber transposed
defect, and unital Gerstenhaber rigidity over an arbitrary commutative ring `R`:

1. **Graded Poisson, Gerstenhaber, and transposed Gerstenhaber algebras**:
   `TauCeti.IsGradedPoissonAlgebra`, `TauCeti.IsGerstenhaberAlgebra`,
   `TauCeti.IsTransposedGerstenhaber`, and the `R`-trilinear defect map
   `TauCeti.gerstenhaberTransposedDefect`, with exact homogeneous evaluation and vanishing
   characterization `TauCeti.isTransposedGerstenhaber_iff_defect_eq_zero`.
2. **Unital transposed Gerstenhaber classification**:
   under `[Invertible (2 : R)]`, `TauCeti.transposedGerstenhaberEquiv` establishes an `R`-linear
   isomorphism `𝒜 (-1) ≃ₗ[R] gradedTransposedPoissonSubmodule 𝒜 (-1)` via `oddElementBracket` and
   evaluation at `(1, 1)`, yielding `TauCeti.isTransposedGerstenhaber_iff_eq_zero_of_nonneg` when
   `𝒜 p = ⊥` for all `p < 0`.
3. **Left Leibniz rule and closed defect formula** (non-unital, characteristic-free):
   `TauCeti.IsGerstenhaberAlgebra.leibniz_left` and
   `TauCeti.IsGerstenhaberAlgebra.gerstenhaberTransposedDefect_of_mem`, expressing the transposed
   defect of any Gerstenhaber algebra on homogeneous triples `(x, y, z)` as
   `(-1)^(p * (q - 1)) • (B z y * x) + (-1)^(r * (p - 1)) • (B x z * y)`.
4. **Unital Gerstenhaber rigidity** (characteristic-free, no `[Invertible (2 : R)]`):
   `TauCeti.IsGradedPoissonAlgebra.bracket_one_right`,
   `TauCeti.IsGradedPoissonAlgebra.bracket_one_left`,
   `TauCeti.IsGerstenhaberAlgebra.bracket_one_right`,
   `TauCeti.IsGerstenhaberAlgebra.bracket_one_left`, and
   `TauCeti.IsGerstenhaberAlgebra.isTransposedGerstenhaber_iff_eq_zero`, proving that on any
   unital Koszul graded-commutative algebra, a Gerstenhaber bracket is transposed Gerstenhaber if
   and only if it vanishes identically.
5. **Nontrivial separation witnesses**:
   a nonzero Gerstenhaber algebra on `TrivSqZeroExt R[X] R[X]` (with `R[X]` in degree `0` and
   `R[X] · ε` in degree `1`, bracket `[f · ε, g] = f * g'`), proving it fails
   `IsTransposedGerstenhaber`; failure of `IsGradedPoissonAlgebra` for `oddElementBracket` on
   `ExteriorAlgebra R R`; and a non-unital square-zero witness in degree `-1` showing that the
   odd-element formula vanishes identically even for a nonzero degree-`-1` element `θ ≠ 0`.

## Main declarations

- `TauCeti.IsGradedPoissonAlgebra`, `TauCeti.isGradedPoissonAlgebra_iff`,
  `TauCeti.isGradedPoissonAlgebra_zero`, `TauCeti.IsGradedPoissonAlgebra.leibniz_right_mem`,
  `TauCeti.IsGradedPoissonAlgebra.leibniz_left`,
  `TauCeti.IsGradedPoissonAlgebra.bracket_one_right`,
  `TauCeti.IsGradedPoissonAlgebra.bracket_one_left`.
- `TauCeti.IsGerstenhaberAlgebra`, `TauCeti.isGerstenhaberAlgebra_iff`,
  `TauCeti.isGerstenhaberAlgebra_zero`, `TauCeti.IsTransposedGerstenhaber`,
  `TauCeti.isTransposedGerstenhaber_iff`, `TauCeti.isTransposedGerstenhaber_zero`.
- `TauCeti.gerstenhaberTransposedDefect`, `TauCeti.gerstenhaberTransposedDefect_def`,
  `TauCeti.gerstenhaberTransposedDefect_of_mem`,
  `TauCeti.isTransposedGerstenhaber_iff_defect_eq_zero`.
- `TauCeti.transposedGerstenhaberEquiv`, `TauCeti.transposedGerstenhaberEquiv_def`,
  `TauCeti.coe_transposedGerstenhaberEquiv_apply`,
  `TauCeti.coe_transposedGerstenhaberEquiv_symm_apply`,
  `TauCeti.isTransposedGerstenhaber_iff_eq_zero_of_nonneg`.
- `TauCeti.IsGerstenhaberAlgebra.leibniz_left`,
  `TauCeti.IsGerstenhaberAlgebra.gerstenhaberTransposedDefect_of_mem`,
  `TauCeti.IsGerstenhaberAlgebra.bracket_one_right`,
  `TauCeti.IsGerstenhaberAlgebra.bracket_one_left`,
  `TauCeti.IsGerstenhaberAlgebra.isTransposedGerstenhaber_eq_zero`,
  `TauCeti.IsGerstenhaberAlgebra.isTransposedGerstenhaber_iff_eq_zero`.
- `TauCeti.exists_nontrivial_isGerstenhaberAlgebra_ne_zero`,
  `TauCeti.exists_nontrivial_isGerstenhaberAlgebra_not_isTransposedGerstenhaber`,
  `TauCeti.not_isGerstenhaberAlgebra_oddElementBracket`,
  `TauCeti.exists_nonunital_oddElementBracket_eq_zero_of_ne_zero`.
-/

@[expose] public section

open scoped DirectSum Polynomial

namespace TauCeti

universe u

private lemma units_smul_mul_left'' {A : Type*} [NonUnitalNonAssocRing A] (u : ℤˣ) (x y : A) :
    (u • x) * y = u • (x * y) := by rcases Int.units_eq_one_or u with h | h <;> simp [h]

private lemma mul_units_smul_right'' {A : Type*} [NonUnitalNonAssocRing A] (u : ℤˣ) (x y : A) :
    x * (u • y) = u • (x * y) := by rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-! ### 1. Graded Poisson, Gerstenhaber, and transposed Gerstenhaber algebras -/

section GradedPoissonDefs

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

/-- A **graded Poisson algebra of degree `k`** on an internally `ℤ`-graded ring `(A, 𝒜)`:
a degree-`k` graded Lie bracket `B : A →ₗ[R] A →ₗ[R] A` satisfying the graded right Leibniz rule
`B x (y * z) = B x y * z + (-1)^((p + k) * q) • (y * B x z)` for homogeneous `x ∈ 𝒜 p`,
`y ∈ 𝒜 q` and arbitrary `z : A`. -/
class IsGradedPoissonAlgebra (𝒜 : ℤ → Submodule R A) (k : ℤ) (B : A →ₗ[R] A →ₗ[R] A) :
    Prop extends IsGradedLieAlgebra 𝒜 k B where
  /-- Graded right Leibniz rule with Koszul sign `((p + k) * q).negOnePow`. -/
  leibniz_right : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄ (z : A), x ∈ 𝒜 p → y ∈ 𝒜 q →
    B x (y * z) = B x y * z + ((p + k) * q).negOnePow • (y * B x z)

/-- Characterization of `IsGradedPoissonAlgebra` as `IsGradedLieAlgebra` paired with the graded
right Leibniz rule. -/
@[simp, grind =]
theorem isGradedPoissonAlgebra_iff {𝒜 : ℤ → Submodule R A} {k : ℤ} {B : A →ₗ[R] A →ₗ[R] A} :
    IsGradedPoissonAlgebra 𝒜 k B ↔
      IsGradedLieAlgebra 𝒜 k B ∧
        ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄ (z : A), x ∈ 𝒜 p → y ∈ 𝒜 q →
          B x (y * z) = B x y * z + ((p + k) * q).negOnePow • (y * B x z) :=
  ⟨fun h ↦ ⟨h.toIsGradedLieAlgebra, h.leibniz_right⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsGradedLieAlgebra := h₁, leibniz_right := h₂ }⟩

/-- The zero bracket makes every internally `ℤ`-graded ring a graded Poisson algebra of any
degree `k`. -/
theorem isGradedPoissonAlgebra_zero (𝒜 : ℤ → Submodule R A) (k : ℤ) :
    IsGradedPoissonAlgebra 𝒜 k (0 : A →ₗ[R] A →ₗ[R] A) where
  __ := isGradedLieAlgebra_zero 𝒜 k
  leibniz_right {_ _ _ _} _ _ _ := by simp

/-- Homogeneous degree-checked right Leibniz identity: for `x ∈ 𝒜 p`, `y ∈ 𝒜 q`, `z ∈ 𝒜 r`,
both `B x (y * z)` and `B x y * z + (-1)^((p + k) * q) • (y * B x z)` agree and lie in
`𝒜 (p + q + r + k)`. -/
theorem IsGradedPoissonAlgebra.leibniz_right_mem {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
    {k : ℤ} {B : A →ₗ[R] A →ₗ[R] A} (hP : IsGradedPoissonAlgebra 𝒜 k B) {p q r : ℤ} {x y z : A}
    (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) (hz : z ∈ 𝒜 r) :
    B x (y * z) = B x y * z + ((p + k) * q).negOnePow • (y * B x z) ∧
      B x (y * z) ∈ 𝒜 (p + q + r + k) :=
  ⟨hP.leibniz_right z hx hy, by
    rw [show p + q + r + k = p + (q + r) + k by ring]
    exact hP.bracket_mem hx (SetLike.mul_mem_graded hy hz)⟩

/-- A **Gerstenhaber algebra** over `R` on an internally `ℤ`-graded ring `(A, 𝒜)` is a graded
Poisson algebra of degree `-1`. -/
abbrev IsGerstenhaberAlgebra (𝒜 : ℤ → Submodule R A) (B : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsGradedPoissonAlgebra 𝒜 (-1) B

/-- Characterization of `IsGerstenhaberAlgebra` in terms of `IsGradedLieAlgebra 𝒜 (-1) B` and the
degree-`-1` graded right Leibniz rule. -/
theorem isGerstenhaberAlgebra_iff {𝒜 : ℤ → Submodule R A} {B : A →ₗ[R] A →ₗ[R] A} :
    IsGerstenhaberAlgebra 𝒜 B ↔
      IsGradedLieAlgebra 𝒜 (-1) B ∧
        ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄ (z : A), x ∈ 𝒜 p → y ∈ 𝒜 q →
          B x (y * z) = B x y * z + ((p - 1) * q).negOnePow • (y * B x z) := by
  simpa only [sub_eq_add_neg] using isGradedPoissonAlgebra_iff (𝒜 := 𝒜) (k := -1) (B := B)

/-- The zero bracket makes every internally `ℤ`-graded ring a Gerstenhaber algebra. -/
theorem isGerstenhaberAlgebra_zero (𝒜 : ℤ → Submodule R A) :
    IsGerstenhaberAlgebra 𝒜 (0 : A →ₗ[R] A →ₗ[R] A) :=
  isGradedPoissonAlgebra_zero 𝒜 (-1)

/-- A **transposed Gerstenhaber algebra** over `R` on an internally `ℤ`-graded ring `(A, 𝒜)` is a
graded transposed Poisson algebra of degree `-1`. -/
abbrev IsTransposedGerstenhaber (𝒜 : ℤ → Submodule R A) (B : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsGradedTransposedPoisson 𝒜 (-1) B

/-- Characterization of `IsTransposedGerstenhaber` in terms of `IsGradedLieAlgebra 𝒜 (-1) B` and
the degree-`-1` graded transposed Leibniz identity on homogeneous triples. -/
theorem isTransposedGerstenhaber_iff {𝒜 : ℤ → Submodule R A} {B : A →ₗ[R] A →ₗ[R] A} :
    IsTransposedGerstenhaber 𝒜 B ↔
      IsGradedLieAlgebra 𝒜 (-1) B ∧
        ∀ (p q r : ℤ) (x y z : A), x ∈ 𝒜 p → y ∈ 𝒜 q → z ∈ 𝒜 r →
          (2 : ℕ) • (z * B x y) = B (z * x) y + (r * (p - 1)).negOnePow • B x (z * y) := by
  simpa only [sub_eq_add_neg, isGradedTransposedLeibniz_iff] using
    isGradedTransposedPoisson_iff (𝒜 := 𝒜) (k := -1) (B := B)

/-- The zero bracket makes every internally `ℤ`-graded ring a transposed Gerstenhaber algebra. -/
theorem isTransposedGerstenhaber_zero (𝒜 : ℤ → Submodule R A) :
    IsTransposedGerstenhaber 𝒜 (0 : A →ₗ[R] A →ₗ[R] A) :=
  isGradedTransposedPoisson_zero 𝒜 (-1)

end GradedPoissonDefs

/-! ### 2. The trilinear Gerstenhaber transposed defect -/

section TransposedDefect

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The **Gerstenhaber transposed defect** `Θ_𝒜(B) : A →ₗ[R] A →ₗ[R] A →ₗ[R] A`, the unique
`R`-trilinear map evaluating on homogeneous `x ∈ 𝒜 p`, arbitrary `y : A`, and homogeneous
`z ∈ 𝒜 r` to `B (z * x) y + (-1)^(r * (p - 1)) • B x (z * y) - 2 • (z * B x y)`. -/
noncomputable def gerstenhaberTransposedDefect (𝒜 : ℤ → Submodule R A)
    [DirectSum.Decomposition 𝒜] (B : A →ₗ[R] A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
  (DirectSum.toModule R ℤ (A →ₗ[R] A →ₗ[R] A) fun p ↦
    LinearMap.mk₂' R R
      (fun (x : 𝒜 p) (y : A) ↦
        { toFun := fun z ↦
            B (z * x.val) y +
              B x.val ((InternalGrading.ofDecomposition 𝒜).koszulTwist (p - 1) z * y) -
              (2 : ℕ) • (z * B x.val y)
          map_add' := fun z₁ z₂ ↦ by
            simp only [add_mul, map_add, LinearMap.add_apply, smul_add]
            abel
          map_smul' := fun c z ↦ by
            simp only [map_smul, smul_mul_assoc, LinearMap.smul_apply, smul_sub, smul_add,
              RingHom.id_apply]
            rw [smul_comm (2 : ℕ) c] })
      (fun x₁ x₂ y ↦ LinearMap.ext fun z ↦ by
        simp only [Submodule.coe_add, mul_add, map_add, LinearMap.add_apply, LinearMap.coe_mk,
          AddHom.coe_mk, smul_add]
        abel)
      (fun c x y ↦ LinearMap.ext fun z ↦ by
        simp only [SetLike.val_smul, mul_smul_comm, map_smul, LinearMap.smul_apply,
          LinearMap.coe_mk, AddHom.coe_mk, smul_sub, smul_add]
        rw [smul_comm (2 : ℕ) c])
      (fun x y₁ y₂ ↦ LinearMap.ext fun z ↦ by
        simp only [mul_add, map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_add]
        abel)
      (fun c x y ↦ LinearMap.ext fun z ↦ by
        simp only [mul_smul_comm, map_smul, LinearMap.smul_apply, LinearMap.coe_mk,
          AddHom.coe_mk, smul_sub, smul_add]
        rw [smul_comm (2 : ℕ) c])) ∘ₗ
    (DirectSum.decomposeLinearEquiv (ℳ := 𝒜)).toLinearMap

/-- Definitional formula for `gerstenhaberTransposedDefect` via `DirectSum.toModule` and the
Koszul degree twist on `(A, 𝒜)`. -/
theorem gerstenhaberTransposedDefect_def (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (B : A →ₗ[R] A →ₗ[R] A) {p : ℤ} {x : A} (hx : x ∈ 𝒜 p) (y z : A) :
    gerstenhaberTransposedDefect 𝒜 B x y z =
      B (z * x) y +
        B x ((InternalGrading.ofDecomposition 𝒜).koszulTwist (p - 1) z * y) -
        (2 : ℕ) • (z * B x y) := by
  rw [gerstenhaberTransposedDefect, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (ℳ := 𝒜) hx,
    ← DirectSum.lof_eq_of R ℤ (fun i : ℤ ↦ 𝒜 i), DirectSum.toModule_lof]
  rfl

/-- Evaluation of `gerstenhaberTransposedDefect 𝒜 B x y z` on homogeneous `x ∈ 𝒜 p`, arbitrary
`y : A`, and homogeneous `z ∈ 𝒜 r`. -/
theorem gerstenhaberTransposedDefect_of_mem {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
    (B : A →ₗ[R] A →ₗ[R] A) {p r : ℤ} {x z : A} (y : A) (hx : x ∈ 𝒜 p) (hz : z ∈ 𝒜 r) :
    gerstenhaberTransposedDefect 𝒜 B x y z =
      B (z * x) y + (r * (p - 1)).negOnePow • B x (z * y) - (2 : ℕ) • (z * B x y) := by
  rw [gerstenhaberTransposedDefect_def 𝒜 B hx y z,
    InternalGrading.koszulTwist_ofDecomposition_apply_of_mem 𝒜 hz (p - 1),
    smul_mul_assoc, map_smul, Int.cast_smul_eq_zsmul, ← Units.smul_def, mul_comm (p - 1) r]

/-- For a degree-`-1` graded Lie bracket `B` on a decomposed `ℤ`-graded ring `(A, 𝒜)`,
`B` is a transposed Gerstenhaber bracket if and only if `gerstenhaberTransposedDefect 𝒜 B = 0`. -/
theorem isTransposedGerstenhaber_iff_defect_eq_zero {𝒜 : ℤ → Submodule R A}
    [DirectSum.Decomposition 𝒜] {B : A →ₗ[R] A →ₗ[R] A} [hL : IsGradedLieAlgebra 𝒜 (-1) B] :
    IsTransposedGerstenhaber 𝒜 B ↔ gerstenhaberTransposedDefect 𝒜 B = 0 := by
  rw [isTransposedGerstenhaber_iff]
  constructor
  · rintro ⟨_, htl⟩
    refine (InternalGrading.ofDecomposition 𝒜).linearMap_ext fun p x hx ↦ ?_
    refine (InternalGrading.ofDecomposition 𝒜).linearMap_ext fun q y hy ↦ ?_
    refine (InternalGrading.ofDecomposition 𝒜).linearMap_ext fun r z hz ↦ ?_
    rw [InternalGrading.ofDecomposition_piece] at hx hy hz
    simp only [LinearMap.zero_apply, gerstenhaberTransposedDefect_of_mem B y hx hz]
    exact sub_eq_zero.mpr (htl p q r x y z hx hy hz).symm
  · intro h0
    refine ⟨hL, fun p q r x y z hx hy hz ↦ ?_⟩
    have hval := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h0 x) y) z
    simp only [LinearMap.zero_apply, gerstenhaberTransposedDefect_of_mem B y hx hz] at hval
    exact (sub_eq_zero.mp hval).symm

end TransposedDefect

/-! ### 3. Unital transposed Gerstenhaber classification -/

section UnitalClassification

variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
  (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] [IsGradedCommutative 𝒜]

/-- **Unital transposed Gerstenhaber classification**: when `2` is invertible in `R`, the `R`-module
of transposed Gerstenhaber brackets on a unital Koszul graded-commutative `ℤ`-graded algebra
`(A, 𝒜)` is canonically `R`-linearly isomorphic to `𝒜 (-1)` via `θ ↦ oddElementBracket 𝒜 θ` and
`B ↦ B 1 1`. -/
noncomputable def transposedGerstenhaberEquiv :
    𝒜 (-1) ≃ₗ[R] gradedTransposedPoissonSubmodule 𝒜 (-1) :=
  gradedOddTransposedEquiv 𝒜 (⟨-1, by ring⟩ : Odd (-1 : ℤ))

/-- Definitional equality of `transposedGerstenhaberEquiv` with `gradedOddTransposedEquiv` at
degree `-1`. -/
theorem transposedGerstenhaberEquiv_def :
    transposedGerstenhaberEquiv 𝒜 =
      gradedOddTransposedEquiv 𝒜 (⟨-1, by ring⟩ : Odd (-1 : ℤ)) := rfl

/-- Coercion of `transposedGerstenhaberEquiv 𝒜 θ` equals `oddElementBracket 𝒜 θ`. -/
@[simp, grind =]
theorem coe_transposedGerstenhaberEquiv_apply (θ : 𝒜 (-1)) :
    ((transposedGerstenhaberEquiv 𝒜 θ : gradedTransposedPoissonSubmodule 𝒜 (-1)) :
      A →ₗ[R] A →ₗ[R] A) = oddElementBracket 𝒜 (θ : A) := rfl

/-- Coercion of `(transposedGerstenhaberEquiv 𝒜).symm B` equals `B 1 1`. -/
@[simp, grind =]
theorem coe_transposedGerstenhaberEquiv_symm_apply
    (B : gradedTransposedPoissonSubmodule 𝒜 (-1)) :
    (((transposedGerstenhaberEquiv 𝒜).symm B : 𝒜 (-1)) : A) =
      (B : A →ₗ[R] A →ₗ[R] A) 1 1 := rfl

/-- **Nonnegatively graded unital transposed Gerstenhaber vanishing**: if `2` is invertible in `R`
and `𝒜 p = ⊥` for all `p < 0`, the only transposed Gerstenhaber bracket on `(A, 𝒜)` is `0`. -/
theorem isTransposedGerstenhaber_iff_eq_zero_of_nonneg (hnonneg : ∀ p : ℤ, p < 0 → 𝒜 p = ⊥)
    (B : A →ₗ[R] A →ₗ[R] A) :
    IsTransposedGerstenhaber 𝒜 B ↔ B = 0 :=
  isGradedTransposedPoisson_iff_eq_zero_of_odd_of_neg 𝒜 hnonneg ⟨-1, by ring⟩ (by omega) B

end UnitalClassification

/-! ### 4. Left Leibniz rule and closed Gerstenhaber defect formula -/

section LeftLeibnizAndDefect

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

/-- **Left Leibniz rule for a degree-`k` graded Poisson algebra** (non-unital,
characteristic-free, without even requiring graded commutativity): for any `[SetLike.GradedMul 𝒜]`,
homogeneous `x ∈ 𝒜 p`, `y ∈ 𝒜 q`, `z ∈ 𝒜 r` satisfy
`B (y * z) x = (-1)^(r * (p + k)) • (B y x * z) + y * B z x`. -/
theorem IsGradedPoissonAlgebra.leibniz_left {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
    {k : ℤ} {B : A →ₗ[R] A →ₗ[R] A}
    (hP : IsGradedPoissonAlgebra 𝒜 k B) {p q r : ℤ} {x y z : A}
    (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) (hz : z ∈ 𝒜 r) :
    B (y * z) x = (r * (p + k)).negOnePow • (B y x * z) + y * B z x := by
  have hyz : y * z ∈ 𝒜 (q + r) := SetLike.mul_mem_graded hy hz
  rw [hP.skew hx hyz, hP.leibniz_right z hx hy, smul_add, neg_add, smul_smul,
    hP.skew hx hy, hP.skew hx hz, neg_mul, mul_neg, units_smul_mul_left'', mul_units_smul_right'',
    smul_neg, smul_smul]
  have hs1 : ((p + k) * (q + r + k)).negOnePow =
      (r * (p + k)).negOnePow * ((p + k) * (q + k)).negOnePow :=
    (negOnePow_mul_negOnePow_of_even ⟨0, by ring⟩).symm
  have hs2 : ((p + k) * (q + r + k)).negOnePow * ((p + k) * q).negOnePow =
      ((p + k) * (r + k)).negOnePow :=
    negOnePow_mul_negOnePow_of_even ⟨(p + k) * q, by ring⟩
  rw [hs2, hs1]

/-- **Left Leibniz rule for a Gerstenhaber algebra** (non-unital, characteristic-free):
`B (y * z) x = (-1)^(r * (p - 1)) • (B y x * z) + y * B z x` on homogeneous `x ∈ 𝒜 p`, `y ∈ 𝒜 q`,
`z ∈ 𝒜 r`. -/
theorem IsGerstenhaberAlgebra.leibniz_left {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
    {B : A →ₗ[R] A →ₗ[R] A}
    (hG : IsGerstenhaberAlgebra 𝒜 B) {p q r : ℤ} {x y z : A}
    (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) (hz : z ∈ 𝒜 r) :
    B (y * z) x = (r * (p - 1)).negOnePow • (B y x * z) + y * B z x := by
  simpa only [sub_eq_add_neg] using IsGradedPoissonAlgebra.leibniz_left hG hx hy hz

/-- **Closed defect formula for a Gerstenhaber algebra** (non-unital, characteristic-free):
on homogeneous `x ∈ 𝒜 p`, `y ∈ 𝒜 q`, `z ∈ 𝒜 r`,
`gerstenhaberTransposedDefect 𝒜 B x y z`
`= (-1)^(p * (q - 1)) • (B z y * x) + (-1)^(r * (p - 1)) • (B x z * y)`. -/
theorem IsGerstenhaberAlgebra.gerstenhaberTransposedDefect_of_mem {𝒜 : ℤ → Submodule R A}
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    [IsScalarTower R A A] [SMulCommClass R A A] {B : A →ₗ[R] A →ₗ[R] A}
    (hG : IsGerstenhaberAlgebra 𝒜 B) {p q r : ℤ} {x y z : A}
    (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) (hz : z ∈ 𝒜 r) :
    gerstenhaberTransposedDefect 𝒜 B x y z =
      (p * (q - 1)).negOnePow • (B z y * x) + (r * (p - 1)).negOnePow • (B x z * y) := by
  rw [TauCeti.gerstenhaberTransposedDefect_of_mem B y hx hz,
    IsGerstenhaberAlgebra.leibniz_left hG hy hz hx,
    hG.leibniz_right y hx hz, smul_add, smul_smul]
  have hsign : (r * (p - 1)).negOnePow * ((p + -1) * r).negOnePow = 1 := by
    rw [← sub_eq_add_neg, mul_comm (p - 1) r, Int.units_mul_self]
  rw [hsign, one_smul, two_nsmul]
  abel

end LeftLeibnizAndDefect

/-! ### 5. Unital Gerstenhaber rigidity (characteristic-free) -/

section UnitalRigidity

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]

/-- In any unital graded Poisson algebra of degree `k`, `B w 1 = 0` for all `w : A`. -/
theorem IsGradedPoissonAlgebra.bracket_one_right {k : ℤ} {B : A →ₗ[R] A →ₗ[R] A}
    (hP : IsGradedPoissonAlgebra 𝒜 k B) (w : A) : B w 1 = 0 := by
  induction w using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add u v hu hv => rw [map_add, LinearMap.add_apply, hu, hv, add_zero]
  | @homogeneous p w =>
    have h := hP.leibniz_right (1 : A) w.property (SetLike.one_mem_graded 𝒜)
    simp only [mul_one, one_mul, mul_zero, Int.negOnePow_zero, one_smul] at h
    exact left_eq_add.mp h

/-- In any unital graded Poisson algebra of degree `k`, `B 1 w = 0` for all `w : A`. -/
theorem IsGradedPoissonAlgebra.bracket_one_left {k : ℤ} {B : A →ₗ[R] A →ₗ[R] A}
    (hP : IsGradedPoissonAlgebra 𝒜 k B) (w : A) : B 1 w = 0 := by
  induction w using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add u v hu hv => rw [map_add, hu, hv, add_zero]
  | @homogeneous q w =>
    rw [hP.skew w.property
        (SetLike.one_mem_graded 𝒜), hP.bracket_one_right w.val, smul_zero, neg_zero]

/-- In any unital Gerstenhaber algebra, `B w 1 = 0` for all `w : A`. -/
theorem IsGerstenhaberAlgebra.bracket_one_right {B : A →ₗ[R] A →ₗ[R] A}
    (hG : IsGerstenhaberAlgebra 𝒜 B) (w : A) : B w 1 = 0 :=
  IsGradedPoissonAlgebra.bracket_one_right hG w

/-- In any unital Gerstenhaber algebra, `B 1 w = 0` for all `w : A`. -/
theorem IsGerstenhaberAlgebra.bracket_one_left {B : A →ₗ[R] A →ₗ[R] A}
    (hG : IsGerstenhaberAlgebra 𝒜 B) (w : A) : B 1 w = 0 :=
  IsGradedPoissonAlgebra.bracket_one_left hG w

/-- **Unital Gerstenhaber rigidity** (characteristic-free, no `[Invertible (2 : R)]`): on any unital
`ℤ`-graded algebra `(A, 𝒜)`, a Gerstenhaber bracket that also satisfies
`IsTransposedGerstenhaber 𝒜 B` must vanish identically. -/
theorem IsGerstenhaberAlgebra.isTransposedGerstenhaber_eq_zero
    {B : A →ₗ[R] A →ₗ[R] A} (hG : IsGerstenhaberAlgebra 𝒜 B)
    (hTG : IsTransposedGerstenhaber 𝒜 B) : B = 0 := by
  have hdef0 : gerstenhaberTransposedDefect 𝒜 B = 0 :=
    (@isTransposedGerstenhaber_iff_defect_eq_zero R A _ _ _ _ _ 𝒜 _ B
      hG.toIsGradedLieAlgebra).mp hTG
  refine (InternalGrading.ofDecomposition 𝒜).linearMap_ext fun r z hz ↦ ?_
  refine (InternalGrading.ofDecomposition 𝒜).linearMap_ext fun q y hy ↦ ?_
  rw [InternalGrading.ofDecomposition_piece] at hz hy
  have hval := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hdef0 1) y) z
  rw [IsGerstenhaberAlgebra.gerstenhaberTransposedDefect_of_mem hG (SetLike.one_mem_graded 𝒜) hy hz,
    IsGerstenhaberAlgebra.bracket_one_left hG z] at hval
  simpa only [zero_mul, smul_zero, add_zero, Int.negOnePow_zero, one_smul, mul_one,
    LinearMap.zero_apply] using hval

/-- **Unital Gerstenhaber rigidity equivalence** (characteristic-free): on any unital `ℤ`-graded
algebra `(A, 𝒜)`, a Gerstenhaber bracket `B` is transposed Gerstenhaber if and only if `B = 0`. -/
theorem IsGerstenhaberAlgebra.isTransposedGerstenhaber_iff_eq_zero
    {B : A →ₗ[R] A →ₗ[R] A} (hG : IsGerstenhaberAlgebra 𝒜 B) :
    IsTransposedGerstenhaber 𝒜 B ↔ B = 0 :=
  ⟨hG.isTransposedGerstenhaber_eq_zero, fun h ↦ h ▸ isTransposedGerstenhaber_zero 𝒜⟩

end UnitalRigidity

/-! ### 6. Nontrivial positive, negative, and non-unital separation witnesses -/

section SeparationWitnesses

private noncomputable def gerstWitnessPiece (R : Type u) [CommRing R] :
    ℤ → Submodule R (TrivSqZeroExt R[X] R[X])
  | 0 =>
    { carrier := {x | x.snd = 0}, zero_mem' := rfl
      add_mem' := fun {a b} (ha : a.snd = 0) (hb : b.snd = 0) ↦ by simp [ha, hb]
      smul_mem' := fun _ {a} (ha : a.snd = 0) ↦ by simp [ha] }
  | 1 =>
    { carrier := {x | x.fst = 0}, zero_mem' := rfl
      add_mem' := fun {a b} (ha : a.fst = 0) (hb : b.fst = 0) ↦ by simp [ha, hb]
      smul_mem' := fun _ {a} (ha : a.fst = 0) ↦ by simp [ha] }
  | _ => ⊥

private lemma mem_gerstWitnessPiece_zero {R : Type u} [CommRing R]
    {x : TrivSqZeroExt R[X] R[X]} : x ∈ gerstWitnessPiece R 0 ↔ x.snd = 0 := Iff.rfl

private lemma mem_gerstWitnessPiece_one {R : Type u} [CommRing R]
    {x : TrivSqZeroExt R[X] R[X]} : x ∈ gerstWitnessPiece R 1 ↔ x.fst = 0 := Iff.rfl

private lemma gerstWitnessPiece_eq_bot {R : Type u} [CommRing R] {p : ℤ}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) : gerstWitnessPiece R p = ⊥ := by
  unfold gerstWitnessPiece; split
  · exact absurd rfl hp0
  · exact absurd rfl hp1
  · rfl

private lemma gerstWitness_cases {R : Type u} [CommRing R]
    (P : ℤ → TrivSqZeroExt R[X] R[X] → Prop)
    (h0 : ∀ x : TrivSqZeroExt R[X] R[X], x.snd = 0 → P 0 x)
    (h1 : ∀ x : TrivSqZeroExt R[X] R[X], x.fst = 0 → P 1 x)
    (hbot : ∀ p : ℤ, P p 0) {p : ℤ} {x : TrivSqZeroExt R[X] R[X]}
    (hx : x ∈ gerstWitnessPiece R p) : P p x := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact h0 x (mem_gerstWitnessPiece_zero.mp hx)
  · rcases eq_or_ne p 1 with rfl | hp1
    · exact h1 x (mem_gerstWitnessPiece_one.mp hx)
    · rw [(Submodule.eq_bot_iff _).mp (gerstWitnessPiece_eq_bot hp0 hp1) x hx]; exact hbot p

@[instance_reducible]
private noncomputable def gradedAlgebraGerstWitnessPiece (R : Type u) [CommRing R] :
    GradedAlgebra (gerstWitnessPiece R) := by
  let proj0 : TrivSqZeroExt R[X] R[X] →ₗ[R] gerstWitnessPiece R 0 :=
    { toFun := fun x ↦ ⟨TrivSqZeroExt.inl x.fst, mem_gerstWitnessPiece_zero.mpr rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (by apply TrivSqZeroExt.ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by apply TrivSqZeroExt.ext <;> simp) }
  let proj1 : TrivSqZeroExt R[X] R[X] →ₗ[R] gerstWitnessPiece R 1 :=
    { toFun := fun x ↦ ⟨TrivSqZeroExt.inr x.snd, mem_gerstWitnessPiece_one.mpr rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (by apply TrivSqZeroExt.ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by apply TrivSqZeroExt.ext <;> simp) }
  let dec : TrivSqZeroExt R[X] R[X] →ₗ[R] ⨁ i : ℤ, gerstWitnessPiece R i :=
    (DirectSum.lof R ℤ (fun i : ℤ ↦ gerstWitnessPiece R i) 0).comp proj0 +
      (DirectSum.lof R ℤ (fun i : ℤ ↦ gerstWitnessPiece R i) 1).comp proj1
  have hdec : DirectSum.Decomposition (gerstWitnessPiece R) :=
    DirectSum.Decomposition.ofLinearMap (gerstWitnessPiece R) dec
      (LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.coeLinearMap_of,
          DirectSum.lof_eq_of, LinearMap.id_apply, map_add, dec]
        apply TrivSqZeroExt.ext <;> simp [proj0, proj1])
      (DirectSum.linearMap_ext R fun p ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
        rcases eq_or_ne p 0 with rfl | hp0
        · have hx := mem_gerstWitnessPiece_zero.mp x.property
          have h0 : proj0 x.val = x := Subtype.ext (by apply TrivSqZeroExt.ext <;> simp [proj0, hx])
          have h1 : proj1 x.val = 0 := Subtype.ext (by apply TrivSqZeroExt.ext <;> simp [proj1, hx])
          simp [dec, h0, h1]
        · rcases eq_or_ne p 1 with rfl | hp1
          · have hx := mem_gerstWitnessPiece_one.mp x.property
            have h0 : proj0 x.val = 0 :=
                Subtype.ext (by apply TrivSqZeroExt.ext <;> simp [proj0, hx])
            have h1 : proj1 x.val = x :=
                Subtype.ext (by apply TrivSqZeroExt.ext <;> simp [proj1, hx])
            simp [dec, h0, h1]
          · have hx0 : x = 0 :=
              Subtype.ext ((Submodule.eq_bot_iff _).mp
                  (gerstWitnessPiece_eq_bot hp0 hp1) x.val x.property)
            subst hx0; simp)
  refine { one_mem := mem_gerstWitnessPiece_zero.mpr rfl, mul_mem := ?_, __ := hdec }
  intro p q a b ha hb
  let P (k l : ℤ) (u v : TrivSqZeroExt R[X] R[X]) : Prop := u * v ∈ gerstWitnessPiece R (k + l)
  exact gerstWitness_cases (fun k u ↦ P k q u b)
    (fun u hu ↦ gerstWitness_cases (P 0 · u)
      (fun _ hv ↦ mem_gerstWitnessPiece_zero.mpr (by simp [hu, hv]))
      (fun _ hv ↦ mem_gerstWitnessPiece_one.mpr (by simp [hv])) (fun _ ↦ by simp [P]) hb)
    (fun u hu ↦ gerstWitness_cases (P 1 · u)
      (fun _ _ ↦ mem_gerstWitnessPiece_one.mpr (by simp [hu]))
      (fun v hv ↦ by
        change u * v ∈ _
        rw [show u * v = 0 by apply TrivSqZeroExt.ext <;> simp [hu, hv]]; exact zero_mem _)
      (fun _ ↦ by simp [P]) hb)
    (fun _ ↦ by simp [P]) ha

private noncomputable def gerstWitnessBracket (R : Type u) [CommRing R] :
    TrivSqZeroExt R[X] R[X] →ₗ[R] TrivSqZeroExt R[X] R[X] →ₗ[R] TrivSqZeroExt R[X] R[X] :=
  LinearMap.mk₂ R
    (fun x y ↦
      TrivSqZeroExt.inl
        (x.snd * Polynomial.derivative y.fst - y.snd * Polynomial.derivative x.fst) +
        TrivSqZeroExt.inr
          (x.snd * Polynomial.derivative y.snd - y.snd * Polynomial.derivative x.snd))
    (fun _ _ _ ↦ by apply TrivSqZeroExt.ext <;> simp <;> ring)
    (fun r _ _ ↦ by apply TrivSqZeroExt.ext <;> simp [map_smul Polynomial.derivative r, smul_sub])
    (fun _ _ _ ↦ by apply TrivSqZeroExt.ext <;> simp <;> ring)
    (fun r _ _ ↦ by apply TrivSqZeroExt.ext <;> simp [map_smul Polynomial.derivative r, smul_sub])

private lemma gerstWitness_isGradedCommutative (R : Type u) [CommRing R] :
    IsGradedCommutative (gerstWitnessPiece R) where
  mul_comm_koszul p q a b ha hb := by
    let C (k l : ℤ) (u v : TrivSqZeroExt R[X] R[X]) : Prop :=
      u * v = (k * l).negOnePow • (v * u)
    refine gerstWitness_cases (fun k u ↦ C k q u b)
      (fun u _ ↦ by simp [C, mul_comm u b])
      (fun u hu ↦ gerstWitness_cases (C 1 · u)
        (fun v _ ↦ by simp [C, mul_comm u v])
        (fun v hv ↦ by apply TrivSqZeroExt.ext <;> simp [hu, hv])
        (fun _ ↦ by simp [C]) hb)
      (fun _ ↦ by simp [C]) ha

private lemma gerstWitness_isGerstenhaber (R : Type u) [CommRing R] :
    IsGerstenhaberAlgebra (gerstWitnessPiece R) (gerstWitnessBracket R) := by
  refine isGerstenhaberAlgebra_iff.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro p q x y hx hy
    let M (a b : ℤ) (u v : TrivSqZeroExt R[X] R[X]) : Prop :=
      gerstWitnessBracket R u v ∈ gerstWitnessPiece R (a + b + -1)
    refine gerstWitness_cases (fun a u ↦ M a q u y)
      (fun x hx0 ↦ gerstWitness_cases (M 0 · x)
        (fun y hy0 ↦ by
          change gerstWitnessBracket R x y ∈ _
          rw [show gerstWitnessBracket R x y = 0 by
            apply TrivSqZeroExt.ext <;> simp [gerstWitnessBracket, hx0, hy0]]
          exact zero_mem _)
        (fun _ _ ↦ mem_gerstWitnessPiece_zero.mpr (by simp [gerstWitnessBracket, hx0]))
        (fun _ ↦ by simp [M]) hy)
      (fun x hx1 ↦ gerstWitness_cases (M 1 · x)
        (fun _ hy0 ↦ mem_gerstWitnessPiece_zero.mpr (by simp [gerstWitnessBracket, hy0]))
        (fun _ hy1 ↦ mem_gerstWitnessPiece_one.mpr (by simp [gerstWitnessBracket, hx1, hy1]))
        (fun _ ↦ by simp [M]) hy)
      (fun _ ↦ by simp [M]) hx
  · intro p q x y hx hy
    let S (a b : ℤ) (u v : TrivSqZeroExt R[X] R[X]) : Prop :=
      gerstWitnessBracket R v u = -(((a + -1) * (b + -1)).negOnePow • gerstWitnessBracket R u v)
    refine gerstWitness_cases (fun a u ↦ S a q u y)
      (fun x hx0 ↦ gerstWitness_cases (S 0 · x)
        (fun y hy0 ↦ by apply TrivSqZeroExt.ext <;> simp [gerstWitnessBracket, hx0, hy0])
        (fun y hy1 ↦ by apply TrivSqZeroExt.ext <;> simp [gerstWitnessBracket, hx0, hy1])
        (fun _ ↦ by simp [S]) hy)
      (fun x hx1 ↦ gerstWitness_cases (S 1 · x)
        (fun y hy0 ↦ by apply TrivSqZeroExt.ext <;> simp [gerstWitnessBracket, hx1, hy0])
        (fun y hy1 ↦ by apply TrivSqZeroExt.ext <;> simp [gerstWitnessBracket, hx1, hy1])
        (fun _ ↦ by simp [S]) hy)
      (fun _ ↦ by simp [S]) hx
  · intro p q r x y z hx hy _
    let J (a b : ℤ) (u v : TrivSqZeroExt R[X] R[X]) : Prop :=
      gerstWitnessBracket R u (gerstWitnessBracket R v z) =
        gerstWitnessBracket R (gerstWitnessBracket R u v) z +
          ((a + -1) * (b + -1)).negOnePow • gerstWitnessBracket R v (gerstWitnessBracket R u z)
    refine gerstWitness_cases (fun a u ↦ J a q u y)
      (fun x hx0 ↦ gerstWitness_cases (J 0 · x)
        (fun y hy0 ↦ by apply TrivSqZeroExt.ext <;> simp [gerstWitnessBracket, hx0, hy0])
        (fun y hy1 ↦ by apply TrivSqZeroExt.ext <;> simp [gerstWitnessBracket, hx0, hy1]; ring)
        (fun _ ↦ by simp [J]) hy)
      (fun x hx1 ↦ gerstWitness_cases (J 1 · x)
        (fun y hy0 ↦ by apply TrivSqZeroExt.ext <;> simp [gerstWitnessBracket, hx1, hy0]; ring)
        (fun y hy1 ↦ by apply TrivSqZeroExt.ext <;> simp [gerstWitnessBracket, hx1, hy1] <;> ring)
        (fun _ ↦ by simp [J]) hy)
      (fun _ ↦ by simp [J]) hx
  · intro p q x y z hx hy
    let L (a b : ℤ) (u v : TrivSqZeroExt R[X] R[X]) : Prop :=
      gerstWitnessBracket R u (v * z) =
        gerstWitnessBracket R u v * z + ((a - 1) * b).negOnePow • (v * gerstWitnessBracket R u z)
    refine gerstWitness_cases (fun a u ↦ L a q u y)
      (fun x hx0 ↦ gerstWitness_cases (L 0 · x)
        (fun y hy0 ↦ by apply TrivSqZeroExt.ext <;> simp [gerstWitnessBracket, hx0, hy0]; ring)
        (fun y hy1 ↦ by apply TrivSqZeroExt.ext <;> simp [gerstWitnessBracket, hx0, hy1] <;> ring)
        (fun _ ↦ by simp [L]) hy)
      (fun x hx1 ↦ gerstWitness_cases (L 1 · x)
        (fun y hy0 ↦ by apply TrivSqZeroExt.ext <;> simp [gerstWitnessBracket, hx1, hy0] <;> ring)
        (fun y hy1 ↦ by apply TrivSqZeroExt.ext <;> simp [gerstWitnessBracket, hx1, hy1]; ring)
        (fun _ ↦ by simp [L]) hy)
      (fun _ ↦ by simp [L]) hx

private lemma gerstWitnessBracket_ne_zero (R : Type u) [CommRing R] [Nontrivial R] :
    gerstWitnessBracket R ≠ 0 := fun h0 ↦ by
  have hval := congrArg (fun z : TrivSqZeroExt R[X] R[X] ↦ z.fst)
    (LinearMap.congr_fun (LinearMap.congr_fun h0 (TrivSqZeroExt.inr 1))
      (TrivSqZeroExt.inl Polynomial.X))
  simp [gerstWitnessBracket] at hval

/-- **Positive separation witness (`IsGerstenhaberAlgebra`)**: over every nontrivial commutative
ring `R` (characteristic-free), there exists a nontrivial unital Koszul graded-commutative
`ℤ`-graded `R`-algebra admitting a nonzero Gerstenhaber bracket (realized on
`TrivSqZeroExt R[X] R[X]` via `[f · ε, g] = f * g'`). -/
theorem exists_nontrivial_isGerstenhaberAlgebra_ne_zero (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (_ : Nontrivial A)
      (𝒜 : ℤ → Submodule R A) (_ : GradedAlgebra 𝒜) (_ : IsGradedCommutative 𝒜)
      (B : A →ₗ[R] A →ₗ[R] A), IsGerstenhaberAlgebra 𝒜 B ∧ B ≠ 0 :=
  ⟨TrivSqZeroExt R[X] R[X], inferInstance, inferInstance, inferInstance,
    gerstWitnessPiece R, gradedAlgebraGerstWitnessPiece R, gerstWitness_isGradedCommutative R,
    gerstWitnessBracket R, gerstWitness_isGerstenhaber R, gerstWitnessBracket_ne_zero R⟩

/-- **Negative separation witness (Gerstenhaber ≠ transposed Gerstenhaber)**: over every nontrivial
commutative ring `R`, there exists a nontrivial unital Koszul graded-commutative Gerstenhaber
algebra whose bracket is nonzero and fails `IsTransposedGerstenhaber`. -/
theorem exists_nontrivial_isGerstenhaberAlgebra_not_isTransposedGerstenhaber (R : Type u)
    [CommRing R] [Nontrivial R] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (_ : Nontrivial A)
      (𝒜 : ℤ → Submodule R A) (_ : GradedAlgebra 𝒜) (_ : IsGradedCommutative 𝒜)
      (B : A →ₗ[R] A →ₗ[R] A),
      IsGerstenhaberAlgebra 𝒜 B ∧ B ≠ 0 ∧ ¬ IsTransposedGerstenhaber 𝒜 B := by
  let _ : GradedAlgebra (gerstWitnessPiece R) := gradedAlgebraGerstWitnessPiece R
  let _ : IsGradedCommutative (gerstWitnessPiece R) := gerstWitness_isGradedCommutative R
  have hG := gerstWitness_isGerstenhaber R
  have hne := gerstWitnessBracket_ne_zero R
  exact ⟨TrivSqZeroExt R[X] R[X], inferInstance, inferInstance, inferInstance,
    gerstWitnessPiece R, gradedAlgebraGerstWitnessPiece R, gerstWitness_isGradedCommutative R,
    gerstWitnessBracket R, hG, hne,
    fun hTG ↦ hne (hG.isTransposedGerstenhaber_eq_zero hTG)⟩

/-- **Negative separation witness (`oddElementBracket` is not Gerstenhaber)**: over any nontrivial
commutative ring `R`, `oddElementBracket` on `ExteriorAlgebra R R` with `θ = ι R 1` fails
`IsGradedPoissonAlgebra` of every degree `k` (since `[1, 1]_θ = θ ≠ 0`, violating `[1, w] = 0`). -/
theorem not_isGerstenhaberAlgebra_oddElementBracket (R : Type u) [CommRing R] [Nontrivial R]
    (k : ℤ) :
    ¬ IsGradedPoissonAlgebra (TauCeti.ExteriorAlgebra.integerGrading R R) k
      (oddElementBracket (TauCeti.ExteriorAlgebra.integerGrading R R)
        (_root_.ExteriorAlgebra.ι R (1 : R))) := by
  intro hP
  have h1 := hP.bracket_one_left (1 : ExteriorAlgebra R R)
  rw [oddElementBracket_one_one] at h1
  exact one_ne_zero ((_root_.ExteriorAlgebra.ι_eq_zero_iff (R := R) (1 : R)).mp h1)

private def ZeroMulCarrier (R : Type u) : Type u := R

private def degNegOneOnly (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    ℤ → Submodule R A
  | -1 => ⊤
  | _ => ⊥

private lemma degNegOneOnly_eq_bot {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {p : ℤ} (hp : p ≠ -1) : degNegOneOnly R A p = ⊥ := by
  unfold degNegOneOnly; split
  · exact absurd rfl hp
  · rfl

/-- **Non-unital failure of injectivity (`θ ≠ 0` yet `[x, y]_θ = 0`)**: over every nontrivial
commutative ring `R`, there exists a nontrivial non-unital Koszul graded-commutative `ℤ`-graded
algebra `(A, 𝒜)` concentrated in degree `-1` with zero multiplication (`θ² = 0`) and a nonzero
element `θ ∈ 𝒜 (-1)` such that the non-unital odd-element formula `(-1)^q • ((x * y) * θ)`
vanishes identically. -/
theorem exists_nonunital_oddElementBracket_eq_zero_of_ne_zero (R : Type u) [CommRing R]
    [Nontrivial R] :
    ∃ (A : Type u) (_ : NonUnitalRing A) (_ : Module R A) (_ : Nontrivial A)
      (𝒜 : ℤ → Submodule R A) (_ : DirectSum.Decomposition 𝒜) (_ : SetLike.GradedMul 𝒜)
      (_ : IsNonUnitalGradedCommutative 𝒜) (θ : A),
      θ ∈ 𝒜 (-1) ∧ θ ≠ 0 ∧ ∀ (q : ℤ) (x y : A), y ∈ 𝒜 q → q.negOnePow • ((x * y) * θ) = 0 := by
  let _ : AddCommGroup (ZeroMulCarrier R) := inferInstanceAs (AddCommGroup R)
  let _ : Module R (ZeroMulCarrier R) := inferInstanceAs (Module R R)
  let _ : Nontrivial (ZeroMulCarrier R) := inferInstanceAs (Nontrivial R)
  let _ : NonUnitalRing (ZeroMulCarrier R) :=
    { mul := fun _ _ ↦ (0 : ZeroMulCarrier R)
      left_distrib := fun _ _ _ ↦ (add_zero (0 : ZeroMulCarrier R)).symm
      right_distrib := fun _ _ _ ↦ (add_zero (0 : ZeroMulCarrier R)).symm
      zero_mul := fun _ ↦ rfl, mul_zero := fun _ ↦ rfl, mul_assoc := fun _ _ _ ↦ rfl }
  let toTop : ZeroMulCarrier R →ₗ[R] degNegOneOnly R (ZeroMulCarrier R) (-1) :=
    { toFun := fun x ↦ ⟨x, trivial⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let dec : ZeroMulCarrier R →ₗ[R] ⨁ i : ℤ, degNegOneOnly R (ZeroMulCarrier R) i :=
    (DirectSum.lof R ℤ (fun i : ℤ ↦ degNegOneOnly R (ZeroMulCarrier R) i) (-1)).comp toTop
  let instDec : DirectSum.Decomposition (degNegOneOnly R (ZeroMulCarrier R)) :=
    DirectSum.Decomposition.ofLinearMap (degNegOneOnly R (ZeroMulCarrier R)) dec
      (LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_of, DirectSum.lof_eq_of,
          LinearMap.id_apply, dec, toTop]; rfl)
      (DirectSum.linearMap_ext R fun p ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
        rcases eq_or_ne p (-1) with rfl | hp
        · rfl
        · have hx0 : x = 0 := Subtype.ext
            ((Submodule.eq_bot_iff _).mp (degNegOneOnly_eq_bot hp) x.val x.property)
          subst hx0; simp [dec])
  let θ : ZeroMulCarrier R := (1 : R)
  have hsmul0 (u : ℤˣ) : u • (0 : ZeroMulCarrier R) = 0 := by rw [Units.smul_def, zsmul_zero]
  exact ⟨ZeroMulCarrier R, inferInstance, inferInstance, inferInstance,
    degNegOneOnly R (ZeroMulCarrier R), instDec, ⟨fun _ _ _ _ _ _ ↦ zero_mem _⟩,
    ⟨fun p q _ _ _ _ ↦ (hsmul0 (p * q).negOnePow).symm⟩, θ, trivial, one_ne_zero (α := R),
    fun q _ _ _ ↦ hsmul0 q.negOnePow⟩

end SeparationWitnesses

end TauCeti
