module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Superspace Bilinear Forms and Quasi-Frobenius Lie Superalgebras

Foundational theory of bilinear forms on `ZMod 2`-graded modules (superspaces) and quasi-Frobenius
and Frobenius Lie superalgebras over commutative rings, proved under standard Lean axioms.

## Main declarations

- `LieSuperalgebra.bilinForm_ext_of_mem`, `LieSuperalgebra.IsHomogeneousBilinForm`,
  `LieSuperalgebra.bilinFormHomogeneousPart`, `LieSuperalgebra.upsetBilinForm`,
  `LieSuperalgebra.IsSuperSymmBilinForm`, `LieSuperalgebra.IsSuperSkewBilinForm`,
  `LieSuperalgebra.IsOrthosymplecticForm`, `LieSuperalgebra.IsPeriplecticForm`.
- `LieSuperalgebra.even_finrank_zero_of_orthosymplectic`,
  `LieSuperalgebra.finrank_zero_eq_finrank_one_of_periplectic`.
- `LieSuperalgebra.IsClosedSuperForm`, `LieSuperalgebra.IsExactSuperForm`,
  `LieSuperalgebra.IsQuasiFrobenius`, `LieSuperalgebra.IsOrthosymplecticQuasiFrobenius`,
  `LieSuperalgebra.IsPeriplecticQuasiFrobenius`, `LieSuperalgebra.IsFrobenius`,
  `LieSuperalgebra.isClosedSuperForm_iff_bracket_left`.
- `LieSuperalgebra.IsGradedIdeal`, `LieSuperalgebra.superOrtho`,
  `LieSuperalgebra.IsLagrangianSubmodule`, `LieSuperalgebra.IsLagrangianIdeal`,
  `LieSuperalgebra.IsStrongPolarization`, `LieSuperalgebra.IsLagrangianIdeal.isAbelian`,
  `LieSuperalgebra.finrank_add_finrank_superOrtho`,
  `LieSuperalgebra.two_mul_finrank_of_isLagrangianSubmodule`.
- `LieSuperalgebra.IsHomogeneousDual`, `LieSuperalgebra.superTensorBilin`,
  `LieSuperalgebra.superWedge`, `LieSuperalgebra.isSuperSkewBilinForm_superWedge`,
  `LieSuperalgebra.isHomogeneousBilinForm_superWedge`.
- `LieSuperalgebra.stdSymplecticForm`, `LieSuperalgebra.stdOrthosymplecticForm`,
  `LieSuperalgebra.stdPeriplecticForm`.

## References

* Sofiane Bouarroudj, Ana-Maria Radu, *Lagrangian extensions and left symmetric structures on
  the four-dimensional real Lie superalgebras*, arXiv:2410.01520 (2024) (source licensed under
  CC BY 4.0).
-/

public section

namespace LieSuperalgebra

open Superalgebra

private lemma zmod2_ne_add_one (i : ZMod 2) : i ≠ i + 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

private lemma proj_of_mem_eq_ite {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱] {i j : ZMod 2} {x : V}
    (hx : x ∈ 𝒱 i) : proj 𝒱 j x = if i = j then x else 0 := by
  split_ifs with h
  · subst h; exact proj_of_mem_same 𝒱 hx
  · exact proj_of_mem_ne 𝒱 hx h

private lemma proj_add_proj_add_one {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱] (i : ZMod 2) (x : V) :
    proj 𝒱 i x + proj 𝒱 (i + 1) x = x := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · simp
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, add_comm]; exact proj_zero_add_proj_one 𝒱 x

private lemma units_smul_mul_right {R : Type*} [Ring R] (u : ℤˣ) (a b : R) :
    a * (u • b) = u • (a * b) := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mem {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S : Submodule R M} (u : ℤˣ) {x : M} (hx : x ∈ S) : u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hx
  · simpa using S.neg_mem hx

/-! ### Homogeneous bilinear forms, parity decomposition, and super-symmetry -/

section BilinFormBasics
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Two `R`-bilinear forms on a superspace `(V, 𝒱)` coincide if they agree on homogeneous pairs. -/
theorem bilinForm_ext_of_mem (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]
    {B₁ B₂ : LinearMap.BilinForm R V}
    (h : ∀ (i j : ZMod 2), ∀ x ∈ 𝒱 i, ∀ y ∈ 𝒱 j, B₁ x y = B₂ x y) : B₁ = B₂ :=
  linearMap_ext_of_mem 𝒱 fun i x hx ↦ linearMap_ext_of_mem 𝒱 fun j y hy ↦ h i j x hx y hy

/-- A bilinear form `B` on `(V, 𝒱)` is homogeneous of parity `γ : ZMod 2` if `B x y = 0` whenever
`x ∈ 𝒱 i`, `y ∈ 𝒱 j`, and `i + j ≠ γ`. -/
def IsHomogeneousBilinForm (𝒱 : ZMod 2 → Submodule R V) (γ : ZMod 2)
    (B : LinearMap.BilinForm R V) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃x y : V⦄, x ∈ 𝒱 i → y ∈ 𝒱 j → i + j ≠ γ → B x y = 0

theorem isHomogeneousBilinForm_def (𝒱 : ZMod 2 → Submodule R V) (γ : ZMod 2)
    (B : LinearMap.BilinForm R V) :
    IsHomogeneousBilinForm 𝒱 γ B =
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : V⦄, x ∈ 𝒱 i → y ∈ 𝒱 j → i + j ≠ γ → B x y = 0) := by rfl

@[simp, grind =] theorem isHomogeneousBilinForm_iff {𝒱 : ZMod 2 → Submodule R V} {γ : ZMod 2}
    {B : LinearMap.BilinForm R V} :
    IsHomogeneousBilinForm 𝒱 γ B ↔
      ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → i + j ≠ γ → B x y = 0 :=
  ⟨fun h _ _ _ _ hx hy hne ↦ h hx hy hne, fun h _ _ _ _ hx hy hne ↦ h _ _ _ _ hx hy hne⟩

theorem IsHomogeneousBilinForm.zero (𝒱 : ZMod 2 → Submodule R V) (γ : ZMod 2) :
    IsHomogeneousBilinForm 𝒱 γ (0 : LinearMap.BilinForm R V) := fun _ _ _ _ _ _ _ ↦ rfl

section HomogeneousDot
variable {𝒱 : ZMod 2 → Submodule R V} {γ : ZMod 2} {B B₁ B₂ : LinearMap.BilinForm R V}
theorem IsHomogeneousBilinForm.apply_eq_zero (hB : IsHomogeneousBilinForm 𝒱 γ B)
    {i j : ZMod 2} {x y : V} (hx : x ∈ 𝒱 i) (hy : y ∈ 𝒱 j) (hne : i + j ≠ γ) : B x y = 0 :=
  hB hx hy hne

theorem IsHomogeneousBilinForm.add (h₁ : IsHomogeneousBilinForm 𝒱 γ B₁)
    (h₂ : IsHomogeneousBilinForm 𝒱 γ B₂) : IsHomogeneousBilinForm 𝒱 γ (B₁ + B₂) :=
  fun _ _ _ _ hx hy hne ↦ by simp [h₁ hx hy hne, h₂ hx hy hne]

theorem IsHomogeneousBilinForm.neg (hB : IsHomogeneousBilinForm 𝒱 γ B) :
    IsHomogeneousBilinForm 𝒱 γ (-B) := fun _ _ _ _ hx hy hne ↦ by simp [hB hx hy hne]

theorem IsHomogeneousBilinForm.sub (h₁ : IsHomogeneousBilinForm 𝒱 γ B₁)
    (h₂ : IsHomogeneousBilinForm 𝒱 γ B₂) : IsHomogeneousBilinForm 𝒱 γ (B₁ - B₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsHomogeneousBilinForm.smul (hB : IsHomogeneousBilinForm 𝒱 γ B) (r : R) :
    IsHomogeneousBilinForm 𝒱 γ (r • B) := fun _ _ _ _ hx hy hne ↦ by simp [hB hx hy hne]
end HomogeneousDot

section HomogeneousPart
variable (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]

/-- The parity-`γ` homogeneous part of a bilinear form `B` on `(V, 𝒱)`. -/
def bilinFormHomogeneousPart (γ : ZMod 2) (B : LinearMap.BilinForm R V) :
    LinearMap.BilinForm R V :=
  LinearMap.mk₂ R (fun x y ↦ B (proj 𝒱 0 x) (proj 𝒱 γ y) + B (proj 𝒱 1 x) (proj 𝒱 (γ + 1) y))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_add])

theorem bilinFormHomogeneousPart_apply (γ : ZMod 2) (B : LinearMap.BilinForm R V) (x y : V) :
    bilinFormHomogeneousPart 𝒱 γ B x y =
      B (proj 𝒱 0 x) (proj 𝒱 γ y) + B (proj 𝒱 1 x) (proj 𝒱 (γ + 1) y) := by rfl

/-- On homogeneous `x ∈ 𝒱 i`, `y ∈ 𝒱 j`, `bilinFormHomogeneousPart 𝒱 γ B x y` is `B x y` when
`i + j = γ` and `0` otherwise. -/
theorem bilinFormHomogeneousPart_apply_of_mem (γ : ZMod 2) (B : LinearMap.BilinForm R V)
    {i j : ZMod 2} {x y : V} (hx : x ∈ 𝒱 i) (hy : y ∈ 𝒱 j) :
    bilinFormHomogeneousPart 𝒱 γ B x y = if i + j = γ then B x y else 0 := by
  rw [bilinFormHomogeneousPart_apply, proj_of_mem_eq_ite 𝒱 hx, proj_of_mem_eq_ite 𝒱 hy,
    proj_of_mem_eq_ite 𝒱 hx, proj_of_mem_eq_ite 𝒱 hy]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one γ with rfl | rfl <;> simp [h11]

/-- `bilinFormHomogeneousPart 𝒱 γ B` is homogeneous of parity `γ`. -/
theorem isHomogeneousBilinForm_bilinFormHomogeneousPart (γ : ZMod 2)
    (B : LinearMap.BilinForm R V) : IsHomogeneousBilinForm 𝒱 γ (bilinFormHomogeneousPart 𝒱 γ B) :=
  fun _ _ _ _ hx hy hne ↦ by rw [bilinFormHomogeneousPart_apply_of_mem 𝒱 γ B hx hy]; simp [hne]

/-- Every bilinear form on a superspace is the sum of its even and odd homogeneous parts. -/
@[simp, grind =] theorem bilinFormHomogeneousPart_zero_add_one (B : LinearMap.BilinForm R V) :
    bilinFormHomogeneousPart 𝒱 0 B + bilinFormHomogeneousPart 𝒱 1 B = B :=
  bilinForm_ext_of_mem 𝒱 fun i j x hx y hy ↦ by
    rw [LinearMap.add_apply, LinearMap.add_apply,
      bilinFormHomogeneousPart_apply_of_mem 𝒱 0 B hx hy,
      bilinFormHomogeneousPart_apply_of_mem 𝒱 1 B hx hy]
    rcases eq_zero_or_eq_one (i + j) with hij | hij <;> simp [hij]

theorem IsHomogeneousBilinForm.bilinFormHomogeneousPart_eq_self {γ : ZMod 2}
    {B : LinearMap.BilinForm R V} (hB : IsHomogeneousBilinForm 𝒱 γ B) :
    bilinFormHomogeneousPart 𝒱 γ B = B :=
  bilinForm_ext_of_mem 𝒱 fun _ _ x hx y hy ↦ by
    rw [bilinFormHomogeneousPart_apply_of_mem 𝒱 γ B hx hy]
    split_ifs with h
    · rfl
    · exact (hB hx hy h).symm

theorem IsHomogeneousBilinForm.bilinFormHomogeneousPart_add_one_eq_zero {γ : ZMod 2}
    {B : LinearMap.BilinForm R V} (hB : IsHomogeneousBilinForm 𝒱 γ B) :
    bilinFormHomogeneousPart 𝒱 (γ + 1) B = 0 :=
  bilinForm_ext_of_mem 𝒱 fun _ _ x hx y hy ↦ by
    rw [bilinFormHomogeneousPart_apply_of_mem 𝒱 (γ + 1) B hx hy, LinearMap.zero_apply,
      LinearMap.zero_apply]
    split_ifs with h
    · exact hB hx hy (h ▸ (zmod2_ne_add_one γ).symm)
    · rfl

/-- The graded transpose (upset) involution on bilinear forms, satisfying
`upsetBilinForm 𝒱 B x y = koszulSign i j • B y x` for `x ∈ 𝒱 i` and `y ∈ 𝒱 j`. -/
def upsetBilinForm (B : LinearMap.BilinForm R V) : LinearMap.BilinForm R V :=
  LinearMap.mk₂ R (fun x y ↦ B y (proj 𝒱 0 x) + B (parityInvolution 𝒱 y) (proj 𝒱 1 x))
    (fun _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_add])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])

theorem upsetBilinForm_apply (B : LinearMap.BilinForm R V) (x y : V) :
    upsetBilinForm 𝒱 B x y = B y (proj 𝒱 0 x) + B (parityInvolution 𝒱 y) (proj 𝒱 1 x) := by rfl

/-- On homogeneous `x ∈ 𝒱 i`, `y ∈ 𝒱 j`, `upsetBilinForm 𝒱 B x y = koszulSign i j • B y x`. -/
theorem upsetBilinForm_apply_of_mem (B : LinearMap.BilinForm R V) {i j : ZMod 2} {x y : V}
    (hx : x ∈ 𝒱 i) (hy : y ∈ 𝒱 j) : upsetBilinForm 𝒱 B x y = koszulSign i j • B y x := by
  rw [upsetBilinForm_apply, proj_of_mem_eq_ite 𝒱 hx, proj_of_mem_eq_ite 𝒱 hx]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    simp [parityInvolution_of_mem_zero 𝒱, parityInvolution_of_mem_one 𝒱, hy]

/-- The graded transpose `upsetBilinForm 𝒱` is an involution. -/
@[simp, grind =] theorem upsetBilinForm_involutive (B : LinearMap.BilinForm R V) :
    upsetBilinForm 𝒱 (upsetBilinForm 𝒱 B) = B :=
  bilinForm_ext_of_mem 𝒱 fun i j x hx y hy ↦ by
    rw [upsetBilinForm_apply_of_mem 𝒱 _ hx hy, upsetBilinForm_apply_of_mem 𝒱 _ hy hx,
      smul_smul, koszulSign_comm j i, koszulSign_mul_self, one_smul]
end HomogeneousPart

/-- A bilinear form `B` on `(V, 𝒱)` is super-symmetric if `B x y = koszulSign i j • B y x` for
all homogeneous `x ∈ 𝒱 i` and `y ∈ 𝒱 j`. -/
def IsSuperSymmBilinForm (𝒱 : ZMod 2 → Submodule R V) (B : LinearMap.BilinForm R V) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃x y : V⦄, x ∈ 𝒱 i → y ∈ 𝒱 j → B x y = koszulSign i j • B y x

theorem isSuperSymmBilinForm_def (𝒱 : ZMod 2 → Submodule R V) (B : LinearMap.BilinForm R V) :
    IsSuperSymmBilinForm 𝒱 B =
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : V⦄, x ∈ 𝒱 i → y ∈ 𝒱 j → B x y = koszulSign i j • B y x) := by rfl

@[simp, grind =] theorem isSuperSymmBilinForm_iff {𝒱 : ZMod 2 → Submodule R V}
    {B : LinearMap.BilinForm R V} :
    IsSuperSymmBilinForm 𝒱 B ↔
      ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → B x y = koszulSign i j • B y x :=
  ⟨fun h _ _ _ _ hx hy ↦ h hx hy, fun h _ _ _ _ hx hy ↦ h _ _ _ _ hx hy⟩

theorem IsSuperSymmBilinForm.zero (𝒱 : ZMod 2 → Submodule R V) :
    IsSuperSymmBilinForm 𝒱 (0 : LinearMap.BilinForm R V) := fun _ _ _ _ _ _ ↦ by simp

section SuperSymmDot
variable {𝒱 : ZMod 2 → Submodule R V} {B B₁ B₂ : LinearMap.BilinForm R V}
theorem IsSuperSymmBilinForm.swap (hB : IsSuperSymmBilinForm 𝒱 B) {i j : ZMod 2} {x y : V}
    (hx : x ∈ 𝒱 i) (hy : y ∈ 𝒱 j) : B x y = koszulSign i j • B y x := hB hx hy

theorem IsSuperSymmBilinForm.add (h₁ : IsSuperSymmBilinForm 𝒱 B₁)
    (h₂ : IsSuperSymmBilinForm 𝒱 B₂) : IsSuperSymmBilinForm 𝒱 (B₁ + B₂) :=
  fun _ _ _ _ hx hy ↦ by simp [h₁ hx hy, h₂ hx hy, smul_add]

theorem IsSuperSymmBilinForm.neg (hB : IsSuperSymmBilinForm 𝒱 B) :
    IsSuperSymmBilinForm 𝒱 (-B) := fun _ _ _ _ hx hy ↦ by simp [hB hx hy]

theorem IsSuperSymmBilinForm.sub (h₁ : IsSuperSymmBilinForm 𝒱 B₁)
    (h₂ : IsSuperSymmBilinForm 𝒱 B₂) : IsSuperSymmBilinForm 𝒱 (B₁ - B₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsSuperSymmBilinForm.smul (hB : IsSuperSymmBilinForm 𝒱 B) (r : R) :
    IsSuperSymmBilinForm 𝒱 (r • B) := fun _ _ _ _ hx hy ↦ by
  simp only [LinearMap.smul_apply, smul_eq_mul, hB hx hy, units_smul_mul_right]

/-- A bilinear form is super-symmetric iff it is fixed by `upsetBilinForm 𝒱`. -/
theorem isSuperSymmBilinForm_iff_upset [DirectSum.Decomposition 𝒱] :
    IsSuperSymmBilinForm 𝒱 B ↔ upsetBilinForm 𝒱 B = B := by
  refine ⟨fun hB ↦ bilinForm_ext_of_mem 𝒱 fun _ _ x hx y hy ↦ by
      rw [upsetBilinForm_apply_of_mem 𝒱 B hx hy, hB hx hy], fun h _ _ x y hx hy ↦ ?_⟩
  have hxy := congrArg (fun F : LinearMap.BilinForm R V ↦ F x y) h
  simpa only [upsetBilinForm_apply_of_mem 𝒱 B hx hy] using hxy.symm

/-- Every homogeneous part of a super-symmetric bilinear form is super-symmetric. -/
theorem isSuperSymmBilinForm_bilinFormHomogeneousPart [DirectSum.Decomposition 𝒱] (γ : ZMod 2)
    (hB : IsSuperSymmBilinForm 𝒱 B) :
    IsSuperSymmBilinForm 𝒱 (bilinFormHomogeneousPart 𝒱 γ B) := fun i j _ _ hx hy ↦ by
  rw [bilinFormHomogeneousPart_apply_of_mem 𝒱 γ B hx hy,
    bilinFormHomogeneousPart_apply_of_mem 𝒱 γ B hy hx, add_comm j i]
  split_ifs
  · exact hB hx hy
  · simp
end SuperSymmDot

/-- A bilinear form `B` on `(V, 𝒱)` is super-skew-symmetric if
`B x y = -(koszulSign i j • B y x)` for all homogeneous `x ∈ 𝒱 i` and `y ∈ 𝒱 j`. -/
def IsSuperSkewBilinForm (𝒱 : ZMod 2 → Submodule R V) (B : LinearMap.BilinForm R V) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃x y : V⦄, x ∈ 𝒱 i → y ∈ 𝒱 j → B x y = -(koszulSign i j • B y x)

theorem isSuperSkewBilinForm_def (𝒱 : ZMod 2 → Submodule R V) (B : LinearMap.BilinForm R V) :
    IsSuperSkewBilinForm 𝒱 B =
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : V⦄, x ∈ 𝒱 i → y ∈ 𝒱 j → B x y = -(koszulSign i j • B y x)) := by
  rfl

@[simp, grind =] theorem isSuperSkewBilinForm_iff {𝒱 : ZMod 2 → Submodule R V}
    {B : LinearMap.BilinForm R V} :
    IsSuperSkewBilinForm 𝒱 B ↔
      ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → B x y = -(koszulSign i j • B y x) :=
  ⟨fun h _ _ _ _ hx hy ↦ h hx hy, fun h _ _ _ _ hx hy ↦ h _ _ _ _ hx hy⟩

theorem IsSuperSkewBilinForm.zero (𝒱 : ZMod 2 → Submodule R V) :
    IsSuperSkewBilinForm 𝒱 (0 : LinearMap.BilinForm R V) := fun _ _ _ _ _ _ ↦ by simp

section SuperSkewDot
variable {𝒱 : ZMod 2 → Submodule R V} {B B₁ B₂ : LinearMap.BilinForm R V}
theorem IsSuperSkewBilinForm.swap (hB : IsSuperSkewBilinForm 𝒱 B) {i j : ZMod 2} {x y : V}
    (hx : x ∈ 𝒱 i) (hy : y ∈ 𝒱 j) : B x y = -(koszulSign i j • B y x) := hB hx hy

/-- When `2` is invertible in `R`, a super-skew form vanishes on `(x, x)` for `x ∈ 𝒱 0`. -/
theorem IsSuperSkewBilinForm.apply_zero_self [Invertible (2 : R)] (hB : IsSuperSkewBilinForm 𝒱 B)
    {x : V} (hx : x ∈ 𝒱 0) : B x x = 0 := by
  have hneg : B x x = -B x x := by simpa only [koszulSign_zero_left, one_smul] using hB hx hx
  have h2 : (2 : R) * B x x = 0 := by
    rw [two_mul]; conv_lhs => rhs; rw [hneg]
    exact add_neg_cancel (B x x)
  rw [← one_mul (B x x), ← invOf_mul_self (2 : R), mul_assoc, h2, mul_zero]

theorem IsSuperSkewBilinForm.add (h₁ : IsSuperSkewBilinForm 𝒱 B₁)
    (h₂ : IsSuperSkewBilinForm 𝒱 B₂) : IsSuperSkewBilinForm 𝒱 (B₁ + B₂) :=
  fun _ _ _ _ hx hy ↦ by simp only [LinearMap.add_apply, h₁ hx hy, h₂ hx hy, smul_add]; abel

theorem IsSuperSkewBilinForm.neg (hB : IsSuperSkewBilinForm 𝒱 B) :
    IsSuperSkewBilinForm 𝒱 (-B) := fun _ _ _ _ hx hy ↦ by simp [hB hx hy]

theorem IsSuperSkewBilinForm.sub (h₁ : IsSuperSkewBilinForm 𝒱 B₁)
    (h₂ : IsSuperSkewBilinForm 𝒱 B₂) : IsSuperSkewBilinForm 𝒱 (B₁ - B₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsSuperSkewBilinForm.smul (hB : IsSuperSkewBilinForm 𝒱 B) (r : R) :
    IsSuperSkewBilinForm 𝒱 (r • B) := fun _ _ _ _ hx hy ↦ by
  simp only [LinearMap.smul_apply, smul_eq_mul, hB hx hy, mul_neg, units_smul_mul_right]

/-- A bilinear form is super-skew-symmetric iff `upsetBilinForm 𝒱 B = -B`. -/
theorem isSuperSkewBilinForm_iff_upset [DirectSum.Decomposition 𝒱] :
    IsSuperSkewBilinForm 𝒱 B ↔ upsetBilinForm 𝒱 B = -B := by
  refine ⟨fun hB ↦ bilinForm_ext_of_mem 𝒱 fun _ _ x hx y hy ↦ by
      rw [upsetBilinForm_apply_of_mem 𝒱 B hx hy, LinearMap.neg_apply, LinearMap.neg_apply,
        hB hx hy, neg_neg], fun h _ _ x y hx hy ↦ ?_⟩
  have hxy := congrArg (fun F : LinearMap.BilinForm R V ↦ F x y) h
  rw [upsetBilinForm_apply_of_mem 𝒱 B hx hy, LinearMap.neg_apply, LinearMap.neg_apply] at hxy
  exact neg_eq_iff_eq_neg.mp hxy.symm

/-- Every homogeneous part of a super-skew-symmetric bilinear form is super-skew-symmetric. -/
theorem isSuperSkewBilinForm_bilinFormHomogeneousPart [DirectSum.Decomposition 𝒱] (γ : ZMod 2)
    (hB : IsSuperSkewBilinForm 𝒱 B) :
    IsSuperSkewBilinForm 𝒱 (bilinFormHomogeneousPart 𝒱 γ B) := fun i j _ _ hx hy ↦ by
  rw [bilinFormHomogeneousPart_apply_of_mem 𝒱 γ B hx hy,
    bilinFormHomogeneousPart_apply_of_mem 𝒱 γ B hy hx, add_comm j i]
  split_ifs
  · exact hB hx hy
  · simp
end SuperSkewDot

/-- An orthosymplectic (even super-skew nondegenerate) bilinear form on `(V, 𝒱)`. -/
def IsOrthosymplecticForm (𝒱 : ZMod 2 → Submodule R V) (ω : LinearMap.BilinForm R V) : Prop :=
  IsHomogeneousBilinForm 𝒱 0 ω ∧ IsSuperSkewBilinForm 𝒱 ω ∧ ω.Nondegenerate

theorem isOrthosymplecticForm_def (𝒱 : ZMod 2 → Submodule R V) (ω : LinearMap.BilinForm R V) :
    IsOrthosymplecticForm 𝒱 ω =
      (IsHomogeneousBilinForm 𝒱 0 ω ∧ IsSuperSkewBilinForm 𝒱 ω ∧ ω.Nondegenerate) := by rfl

@[simp, grind =] theorem isOrthosymplecticForm_iff {𝒱 : ZMod 2 → Submodule R V}
    {ω : LinearMap.BilinForm R V} :
    IsOrthosymplecticForm 𝒱 ω ↔
      IsHomogeneousBilinForm 𝒱 0 ω ∧ IsSuperSkewBilinForm 𝒱 ω ∧ ω.Nondegenerate := by rfl

/-- A periplectic (odd super-skew nondegenerate) bilinear form on `(V, 𝒱)`. -/
def IsPeriplecticForm (𝒱 : ZMod 2 → Submodule R V) (ω : LinearMap.BilinForm R V) : Prop :=
  IsHomogeneousBilinForm 𝒱 1 ω ∧ IsSuperSkewBilinForm 𝒱 ω ∧ ω.Nondegenerate

theorem isPeriplecticForm_def (𝒱 : ZMod 2 → Submodule R V) (ω : LinearMap.BilinForm R V) :
    IsPeriplecticForm 𝒱 ω =
      (IsHomogeneousBilinForm 𝒱 1 ω ∧ IsSuperSkewBilinForm 𝒱 ω ∧ ω.Nondegenerate) := by rfl

@[simp, grind =] theorem isPeriplecticForm_iff {𝒱 : ZMod 2 → Submodule R V}
    {ω : LinearMap.BilinForm R V} :
    IsPeriplecticForm 𝒱 ω ↔
      IsHomogeneousBilinForm 𝒱 1 ω ∧ IsSuperSkewBilinForm 𝒱 ω ∧ ω.Nondegenerate := by rfl

section OrthoPeriDot
variable {𝒱 : ZMod 2 → Submodule R V} {ω : LinearMap.BilinForm R V}
theorem IsOrthosymplecticForm.isHomogeneous (h : IsOrthosymplecticForm 𝒱 ω) :
    IsHomogeneousBilinForm 𝒱 0 ω := h.1

theorem IsOrthosymplecticForm.isSuperSkew (h : IsOrthosymplecticForm 𝒱 ω) :
    IsSuperSkewBilinForm 𝒱 ω := h.2.1

theorem IsOrthosymplecticForm.nondegenerate (h : IsOrthosymplecticForm 𝒱 ω) :
    ω.Nondegenerate := h.2.2

theorem IsPeriplecticForm.isHomogeneous (h : IsPeriplecticForm 𝒱 ω) :
    IsHomogeneousBilinForm 𝒱 1 ω := h.1

theorem IsPeriplecticForm.isSuperSkew (h : IsPeriplecticForm 𝒱 ω) :
    IsSuperSkewBilinForm 𝒱 ω := h.2.1

theorem IsPeriplecticForm.nondegenerate (h : IsPeriplecticForm 𝒱 ω) : ω.Nondegenerate := h.2.2
end OrthoPeriDot
end BilinFormBasics

/-! ### Superdimension constraints over a field -/

section SuperdimensionConstraints
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {𝒱 : ZMod 2 → Submodule K V} [DirectSum.Decomposition 𝒱]

/-- If a finite-dimensional superspace `(V, 𝒱)` over a field `K` with `2` invertible admits an
orthosymplectic form, then its even part `𝒱 0` has even dimension. -/
theorem even_finrank_zero_of_orthosymplectic [Invertible (2 : K)]
    {ω : LinearMap.BilinForm K V} (hω : IsOrthosymplecticForm 𝒱 ω) :
    Even (Module.finrank K (𝒱 0)) := by
  let ω₀ : LinearMap.BilinForm K (𝒱 0) := ω.restrict (𝒱 0)
  have hnd : ω₀.Nondegenerate := by
    refine ⟨fun x hx ↦ Subtype.ext (hω.nondegenerate.1 x.val fun z ↦ ?_),
      fun y hy ↦ Subtype.ext (hω.nondegenerate.2 y.val fun z ↦ ?_)⟩
    · have h0 : ω x.val (proj 𝒱 0 z) = 0 := hx ⟨proj 𝒱 0 z, proj_mem 𝒱 0 z⟩
      rw [← proj_zero_add_proj_one 𝒱 z, map_add, h0,
        hω.isHomogeneous x.property (proj_mem 𝒱 1 z) (by decide), add_zero]
    · have h0 : ω (proj 𝒱 0 z) y.val = 0 := hy ⟨proj 𝒱 0 z, proj_mem 𝒱 0 z⟩
      rw [← proj_zero_add_proj_one 𝒱 z, map_add, LinearMap.add_apply, h0,
        hω.isHomogeneous (proj_mem 𝒱 1 z) y.property (by decide), add_zero]
  let b := Module.finBasis K (𝒱 0)
  let A : Matrix (Fin (Module.finrank K (𝒱 0))) (Fin (Module.finrank K (𝒱 0))) K :=
    LinearMap.BilinForm.toMatrix b ω₀
  have hdet : A.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hnd
  have hskew : A.transpose = -A := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    change LinearMap.BilinForm.toMatrix b ω₀ j i = -(LinearMap.BilinForm.toMatrix b ω₀ i j)
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply]
    simpa only [ω₀, LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
      koszulSign_zero_left, one_smul] using hω.isSuperSkew (b j).property (b i).property
  have hpow : (-1 : K) ^ Module.finrank K (𝒱 0) * A.det = A.det := by
    calc (-1 : K) ^ Module.finrank K (𝒱 0) * A.det
        = (-A).det := by rw [Matrix.det_neg, Fintype.card_fin]
      _ = A.transpose.det := by rw [← hskew]
      _ = A.det := Matrix.det_transpose A
  have hsign : (-1 : K) ^ Module.finrank K (𝒱 0) = 1 :=
    mul_right_cancel₀ hdet (by simpa only [one_mul] using hpow)
  rcases Nat.even_or_odd (Module.finrank K (𝒱 0)) with heven | hodd
  · exact heven
  · rw [hodd.neg_one_pow] at hsign
    have h2 : (2 : K) = 0 := calc
      (2 : K) = 1 + 1 := one_add_one_eq_two.symm
      _ = (-1 : K) + 1 := by rw [hsign]
      _ = 0 := neg_add_cancel 1
    have h01 : (0 : K) = 1 := by simpa [h2] using invOf_mul_self (2 : K)
    exact False.elim (zero_ne_one h01)

/-- If a finite-dimensional superspace `(V, 𝒱)` over a field `K` admits a periplectic form, then
its even and odd parts have equal dimension. -/
theorem finrank_zero_eq_finrank_one_of_periplectic {ω : LinearMap.BilinForm K V}
    (hω : IsPeriplecticForm 𝒱 ω) : Module.finrank K (𝒱 0) = Module.finrank K (𝒱 1) := by
  let f₀₁ : 𝒱 0 →ₗ[K] Module.Dual K (𝒱 1) :=
    (𝒱 1).subtype.dualMap.comp (LinearMap.comp ω (𝒱 0).subtype)
  let f₁₀ : 𝒱 1 →ₗ[K] Module.Dual K (𝒱 0) :=
    (𝒱 0).subtype.dualMap.comp (LinearMap.comp ω (𝒱 1).subtype)
  have hf₀₁ : Function.Injective f₀₁ := by
    rw [injective_iff_map_eq_zero]; intro x hx
    refine Subtype.ext (hω.nondegenerate.1 x.val fun z ↦ ?_)
    have hx1 : ∀ y : 𝒱 1, ω x.val y.val = 0 :=
        fun y ↦ congrArg (fun φ : Module.Dual K (𝒱 1) ↦ φ y) hx
    rw [← proj_zero_add_proj_one 𝒱 z, map_add,
      hω.isHomogeneous x.property (proj_mem 𝒱 0 z) (by decide),
      hx1 ⟨proj 𝒱 1 z, proj_mem 𝒱 1 z⟩, add_zero]
  have hf₁₀ : Function.Injective f₁₀ := by
    rw [injective_iff_map_eq_zero]; intro x hx
    refine Subtype.ext (hω.nondegenerate.1 x.val fun z ↦ ?_)
    have hx0 : ∀ y : 𝒱 0, ω x.val y.val = 0 :=
        fun y ↦ congrArg (fun φ : Module.Dual K (𝒱 0) ↦ φ y) hx
    rw [← proj_zero_add_proj_one 𝒱 z, map_add,
      hx0 ⟨proj 𝒱 0 z, proj_mem 𝒱 0 z⟩,
      hω.isHomogeneous x.property (proj_mem 𝒱 1 z) (by decide), add_zero]
  exact le_antisymm
    (le_trans (LinearMap.finrank_le_finrank_of_injective hf₀₁) Subspace.dual_finrank_eq.le)
    (le_trans (LinearMap.finrank_le_finrank_of_injective hf₁₀) Subspace.dual_finrank_eq.le)

end SuperdimensionConstraints

/-! ### Closed forms, exact forms, quasi-Frobenius, and Frobenius Lie superalgebras -/

section ClosedExactForms
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- A bilinear form `ω` on `(L, ℒ)` is closed (`2`-cocycle) if
`koszulSign i k • ω x [y, z] + koszulSign k j • ω z [x, y] + koszulSign j i • ω y [z, x] = 0`
for all homogeneous `x ∈ ℒ i`, `y ∈ ℒ j`, `z ∈ ℒ k`. -/
def IsClosedSuperForm (ω : LinearMap.BilinForm R L) : Prop :=
  ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : L⦄, x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
    koszulSign i k • ω x (bracket ℒ y z) + koszulSign k j • ω z (bracket ℒ x y) +
      koszulSign j i • ω y (bracket ℒ z x) = 0

theorem isClosedSuperForm_def (ω : LinearMap.BilinForm R L) :
    IsClosedSuperForm ℒ ω =
      (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : L⦄, x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
        koszulSign i k • ω x (bracket ℒ y z) + koszulSign k j • ω z (bracket ℒ x y) +
          koszulSign j i • ω y (bracket ℒ z x) = 0) := by rfl

@[simp, grind =] theorem isClosedSuperForm_iff {ω : LinearMap.BilinForm R L} :
    IsClosedSuperForm ℒ ω ↔
      ∀ (i j k : ZMod 2) (x y z : L), x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
        koszulSign i k • ω x (bracket ℒ y z) + koszulSign k j • ω z (bracket ℒ x y) +
          koszulSign j i • ω y (bracket ℒ z x) = 0 :=
  ⟨fun h _ _ _ _ _ _ hx hy hz ↦ h hx hy hz, fun h _ _ _ _ _ _ hx hy hz ↦ h _ _ _ _ _ _ hx hy hz⟩

theorem IsClosedSuperForm.zero : IsClosedSuperForm ℒ (0 : LinearMap.BilinForm R L) :=
  fun _ _ _ _ _ _ _ _ _ ↦ by simp

/-- A bilinear form `ω` on `(L, ℒ)` is exact (`2`-coboundary) if `ω x y = f [x, y]` for some
`f : Module.Dual R L`. -/
def IsExactSuperForm (ω : LinearMap.BilinForm R L) : Prop :=
  ∃ f : Module.Dual R L, ∀ x y : L, ω x y = f (bracket ℒ x y)

theorem isExactSuperForm_def (ω : LinearMap.BilinForm R L) :
    IsExactSuperForm ℒ ω = (∃ f : Module.Dual R L, ∀ x y : L, ω x y = f (bracket ℒ x y)) := by rfl

@[simp, grind =] theorem isExactSuperForm_iff {ω : LinearMap.BilinForm R L} :
    IsExactSuperForm ℒ ω ↔ ∃ f : Module.Dual R L, ∀ x y : L, ω x y = f (bracket ℒ x y) := by rfl

theorem IsExactSuperForm.zero : IsExactSuperForm ℒ (0 : LinearMap.BilinForm R L) :=
  ⟨0, fun _ _ ↦ rfl⟩

/-- A quasi-Frobenius structure on `(L, ℒ)` is a nondegenerate closed super-skew bilinear form. -/
def IsQuasiFrobenius (ω : LinearMap.BilinForm R L) : Prop :=
  IsSuperSkewBilinForm ℒ ω ∧ ω.Nondegenerate ∧ IsClosedSuperForm ℒ ω

theorem isQuasiFrobenius_def (ω : LinearMap.BilinForm R L) :
    IsQuasiFrobenius ℒ ω =
      (IsSuperSkewBilinForm ℒ ω ∧ ω.Nondegenerate ∧ IsClosedSuperForm ℒ ω) := by rfl

@[simp, grind =] theorem isQuasiFrobenius_iff {ω : LinearMap.BilinForm R L} :
    IsQuasiFrobenius ℒ ω ↔
      IsSuperSkewBilinForm ℒ ω ∧ ω.Nondegenerate ∧ IsClosedSuperForm ℒ ω := by rfl

/-- An orthosymplectic quasi-Frobenius structure on `(L, ℒ)`. -/
def IsOrthosymplecticQuasiFrobenius (ω : LinearMap.BilinForm R L) : Prop :=
  IsOrthosymplecticForm ℒ ω ∧ IsClosedSuperForm ℒ ω

theorem isOrthosymplecticQuasiFrobenius_def (ω : LinearMap.BilinForm R L) :
    IsOrthosymplecticQuasiFrobenius ℒ ω =
      (IsOrthosymplecticForm ℒ ω ∧ IsClosedSuperForm ℒ ω) := by rfl

@[simp, grind =] theorem isOrthosymplecticQuasiFrobenius_iff {ω : LinearMap.BilinForm R L} :
    IsOrthosymplecticQuasiFrobenius ℒ ω ↔
      IsOrthosymplecticForm ℒ ω ∧ IsClosedSuperForm ℒ ω := by rfl

/-- A periplectic quasi-Frobenius structure on `(L, ℒ)`. -/
def IsPeriplecticQuasiFrobenius (ω : LinearMap.BilinForm R L) : Prop :=
  IsPeriplecticForm ℒ ω ∧ IsClosedSuperForm ℒ ω

theorem isPeriplecticQuasiFrobenius_def (ω : LinearMap.BilinForm R L) :
    IsPeriplecticQuasiFrobenius ℒ ω = (IsPeriplecticForm ℒ ω ∧ IsClosedSuperForm ℒ ω) := by rfl

@[simp, grind =] theorem isPeriplecticQuasiFrobenius_iff {ω : LinearMap.BilinForm R L} :
    IsPeriplecticQuasiFrobenius ℒ ω ↔ IsPeriplecticForm ℒ ω ∧ IsClosedSuperForm ℒ ω := by rfl

/-- A Frobenius structure on `(L, ℒ)` is an exact quasi-Frobenius bilinear form. -/
def IsFrobenius (ω : LinearMap.BilinForm R L) : Prop :=
  IsQuasiFrobenius ℒ ω ∧ IsExactSuperForm ℒ ω

theorem isFrobenius_def (ω : LinearMap.BilinForm R L) :
    IsFrobenius ℒ ω = (IsQuasiFrobenius ℒ ω ∧ IsExactSuperForm ℒ ω) := by rfl

@[simp, grind =] theorem isFrobenius_iff {ω : LinearMap.BilinForm R L} :
    IsFrobenius ℒ ω ↔ IsQuasiFrobenius ℒ ω ∧ IsExactSuperForm ℒ ω := by rfl
end ClosedExactForms

section ClosedExactDot
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable {ω ω₁ ω₂ : LinearMap.BilinForm R L}

theorem IsClosedSuperForm.add (h₁ : IsClosedSuperForm ℒ ω₁) (h₂ : IsClosedSuperForm ℒ ω₂) :
    IsClosedSuperForm ℒ (ω₁ + ω₂) := fun _ _ _ _ _ _ hx hy hz ↦ by
  have h := congrArg₂ (· + ·) (h₁ hx hy hz) (h₂ hx hy hz)
  simp only [LinearMap.add_apply, smul_add, add_zero] at h ⊢; rw [← h]; abel

theorem IsClosedSuperForm.neg (hω : IsClosedSuperForm ℒ ω) : IsClosedSuperForm ℒ (-ω) :=
  fun _ _ _ _ _ _ hx hy hz ↦ by
    simpa only [LinearMap.neg_apply, smul_neg, neg_add, neg_zero] using
      congrArg Neg.neg (hω hx hy hz)

theorem IsClosedSuperForm.sub (h₁ : IsClosedSuperForm ℒ ω₁) (h₂ : IsClosedSuperForm ℒ ω₂) :
    IsClosedSuperForm ℒ (ω₁ - ω₂) := by simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsClosedSuperForm.smul (hω : IsClosedSuperForm ℒ ω) (r : R) :
    IsClosedSuperForm ℒ (r • ω) := fun _ _ _ _ _ _ hx hy hz ↦ by
  simpa only [LinearMap.smul_apply, smul_eq_mul, mul_add, mul_zero, units_smul_mul_right] using
    congrArg (fun a : R ↦ r * a) (hω hx hy hz)

/-- Every homogeneous part of a closed super form is closed. -/
theorem isClosedSuperForm_bilinFormHomogeneousPart (γ : ZMod 2) (hω : IsClosedSuperForm ℒ ω) :
    IsClosedSuperForm ℒ (bilinFormHomogeneousPart ℒ γ ω) := fun i j k _ _ _ hx hy hz ↦ by
  rw [bilinFormHomogeneousPart_apply_of_mem ℒ γ ω hx (bracket_mem_grading hy hz),
    bilinFormHomogeneousPart_apply_of_mem ℒ γ ω hz (bracket_mem_grading hx hy),
    bilinFormHomogeneousPart_apply_of_mem ℒ γ ω hy (bracket_mem_grading hz hx),
    show k + (i + j) = i + (j + k) by abel, show j + (k + i) = i + (j + k) by abel]
  split_ifs
  · exact hω hx hy hz
  · simp

/-- Left-bracket characterization of closedness for a super-skew bilinear form. -/
theorem isClosedSuperForm_iff_bracket_left (hskew : IsSuperSkewBilinForm ℒ ω) :
    IsClosedSuperForm ℒ ω ↔
      ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : L⦄, x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
        ω (bracket ℒ x y) z =
          ω x (bracket ℒ y z) - koszulSign i j • ω y (bracket ℒ x z) := by
  have hterm : ∀ {i j k : ZMod 2} {x y z : L}, x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
      koszulSign i k • (koszulSign i k • ω x (bracket ℒ y z) +
          koszulSign k j • ω z (bracket ℒ x y) + koszulSign j i • ω y (bracket ℒ z x)) =
        ω x (bracket ℒ y z) - ω (bracket ℒ x y) z - koszulSign i j • ω y (bracket ℒ x z) := by
    intro i j k x y z hx hy hz
    simp only [smul_add, smul_smul, koszulSign_mul_self, one_smul]
    have h2 : (koszulSign i k * koszulSign k j) • ω z (bracket ℒ x y) = -ω (bracket ℒ x y) z := by
      rw [hskew hz (bracket_mem_grading hx hy), smul_neg, smul_smul, koszulSign_add_right,
        koszulSign_comm k i, ← mul_assoc, mul_right_comm (koszulSign i k), koszulSign_mul_self,
        one_mul, koszulSign_mul_self, one_smul]
    have h3 : (koszulSign i k * koszulSign j i) • ω y (bracket ℒ z x) =
        -(koszulSign i j • ω y (bracket ℒ x z)) := by
      rw [bracket_skew hz hx, map_neg, map_units_smul, smul_neg, smul_smul,
        koszulSign_comm k i, mul_right_comm, koszulSign_mul_self, one_mul, koszulSign_comm j i]
    rw [h2, h3]; abel
  refine ⟨fun h i j k x y z hx hy hz ↦ ?_, fun h i j k x y z hx hy hz ↦ ?_⟩
  · have h0 := congrArg (fun a : R ↦ koszulSign i k • a) (h hx hy hz)
    rw [smul_zero, hterm hx hy hz] at h0
    exact (eq_of_sub_eq_zero (by rw [← h0]; abel)).symm
  · have h0 : koszulSign i k • (koszulSign i k • ω x (bracket ℒ y z) +
        koszulSign k j • ω z (bracket ℒ x y) + koszulSign j i • ω y (bracket ℒ z x)) = 0 := by
      rw [hterm hx hy hz, h hx hy hz]; abel
    simpa only [smul_smul, koszulSign_mul_self, one_smul, smul_zero] using
      congrArg (fun a : R ↦ koszulSign i k • a) h0

theorem IsExactSuperForm.add (h₁ : IsExactSuperForm ℒ ω₁) (h₂ : IsExactSuperForm ℒ ω₂) :
    IsExactSuperForm ℒ (ω₁ + ω₂) := by
  rcases h₁ with ⟨f₁, hf₁⟩; rcases h₂ with ⟨f₂, hf₂⟩
  exact ⟨f₁ + f₂, fun x y ↦ by simp [hf₁ x y, hf₂ x y]⟩

theorem IsExactSuperForm.neg (hω : IsExactSuperForm ℒ ω) : IsExactSuperForm ℒ (-ω) := by
  rcases hω with ⟨f, hf⟩; exact ⟨-f, fun x y ↦ by simp [hf x y]⟩

theorem IsExactSuperForm.sub (h₁ : IsExactSuperForm ℒ ω₁) (h₂ : IsExactSuperForm ℒ ω₂) :
    IsExactSuperForm ℒ (ω₁ - ω₂) := by simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsExactSuperForm.smul (hω : IsExactSuperForm ℒ ω) (r : R) :
    IsExactSuperForm ℒ (r • ω) := by
  rcases hω with ⟨f, hf⟩; exact ⟨r • f, fun x y ↦ by simp [hf x y]⟩

/-- Every exact super form is super-skew-symmetric. -/
theorem isSuperSkewBilinForm_of_isExactSuperForm (hω : IsExactSuperForm ℒ ω) :
    IsSuperSkewBilinForm ℒ ω := by
  rcases hω with ⟨f, hf⟩; intro _ _ x y hx hy
  rw [hf x y, hf y x, bracket_skew hx hy, map_neg, map_units_smul f]

/-- Every exact super form is closed. -/
theorem isClosedSuperForm_of_isExactSuperForm (hω : IsExactSuperForm ℒ ω) :
    IsClosedSuperForm ℒ ω := by
  rcases hω with ⟨f, hf⟩; intro _ _ _ _ _ _ hx hy hz
  rw [hf, hf, hf, ← map_units_smul f, ← map_units_smul f, ← map_units_smul f, ← map_add, ← map_add,
    add_right_comm, bracket_jacobi_cyclic ℒ hx hy hz, map_zero]

theorem IsQuasiFrobenius.isSuperSkew (h : IsQuasiFrobenius ℒ ω) : IsSuperSkewBilinForm ℒ ω := h.1

theorem IsQuasiFrobenius.nondegenerate (h : IsQuasiFrobenius ℒ ω) : ω.Nondegenerate := h.2.1

theorem IsQuasiFrobenius.isClosed (h : IsQuasiFrobenius ℒ ω) : IsClosedSuperForm ℒ ω := h.2.2

theorem IsOrthosymplecticQuasiFrobenius.isOrthosymplectic
    (h : IsOrthosymplecticQuasiFrobenius ℒ ω) : IsOrthosymplecticForm ℒ ω := h.1

theorem IsOrthosymplecticQuasiFrobenius.isClosed (h : IsOrthosymplecticQuasiFrobenius ℒ ω) :
    IsClosedSuperForm ℒ ω := h.2

theorem IsOrthosymplecticQuasiFrobenius.isQuasiFrobenius
    (h : IsOrthosymplecticQuasiFrobenius ℒ ω) : IsQuasiFrobenius ℒ ω :=
  ⟨h.1.isSuperSkew, h.1.nondegenerate, h.2⟩

theorem IsPeriplecticQuasiFrobenius.isPeriplectic (h : IsPeriplecticQuasiFrobenius ℒ ω) :
    IsPeriplecticForm ℒ ω := h.1

theorem IsPeriplecticQuasiFrobenius.isClosed (h : IsPeriplecticQuasiFrobenius ℒ ω) :
    IsClosedSuperForm ℒ ω := h.2

theorem IsPeriplecticQuasiFrobenius.isQuasiFrobenius (h : IsPeriplecticQuasiFrobenius ℒ ω) :
    IsQuasiFrobenius ℒ ω := ⟨h.1.isSuperSkew, h.1.nondegenerate, h.2⟩

theorem IsFrobenius.isQuasiFrobenius (h : IsFrobenius ℒ ω) : IsQuasiFrobenius ℒ ω := h.1

theorem IsFrobenius.isExact (h : IsFrobenius ℒ ω) : IsExactSuperForm ℒ ω := h.2
end ClosedExactDot

/-! ### Graded ideals, orthogonal complements, Lagrangian ideals, and strong polarizations -/

section GradedIdealsAndLagrangian
variable {R V L : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup L] [Module R L]

/-- The left orthogonal complement `{v : V | ∀ x ∈ S, ω v x = 0}` of a submodule `S`. -/
def superOrtho (ω : LinearMap.BilinForm R V) (S : Submodule R V) : Submodule R V where
  carrier := {v : V | ∀ x ∈ S, ω v x = 0}
  zero_mem' _ _ := by simp
  add_mem' hv₁ hv₂ x hx := by simp [hv₁ x hx, hv₂ x hx]
  smul_mem' _ _ hv x hx := by simp [hv x hx]

@[simp, grind =] theorem mem_superOrtho_iff {ω : LinearMap.BilinForm R V} {S : Submodule R V}
    {v : V} : v ∈ superOrtho ω S ↔ ∀ x ∈ S, ω v x = 0 := by rfl

theorem superOrtho_anti {ω : LinearMap.BilinForm R V} {S T : Submodule R V} (h : S ≤ T) :
    superOrtho ω T ≤ superOrtho ω S := fun _ hv x hx ↦ hv x (h hx)

@[simp, grind =] theorem superOrtho_bot (ω : LinearMap.BilinForm R V) : superOrtho ω ⊥ = ⊤ :=
  eq_top_iff.mpr fun _ _ x hx ↦ by rw [Submodule.mem_bot] at hx; rw [hx, map_zero]

theorem superOrtho_top_of_nondegenerate {ω : LinearMap.BilinForm R V} (hω : ω.Nondegenerate) :
    superOrtho ω ⊤ = ⊥ :=
  eq_bot_iff.mpr fun v hv ↦ by rw [Submodule.mem_bot]; exact hω.1 v fun x ↦ hv x trivial

/-- The orthogonal complement of a graded submodule under a homogeneous form is graded. -/
theorem isGradedSubmodule_superOrtho {𝒱 : ZMod 2 → Submodule R V} [DirectSum.Decomposition 𝒱]
    {γ : ZMod 2} {ω : LinearMap.BilinForm R V} (hω : IsHomogeneousBilinForm 𝒱 γ ω)
    {S : Submodule R V} (hS : IsGradedSubmodule 𝒱 S) :
    IsGradedSubmodule 𝒱 (superOrtho ω S) := by
  intro i v hv x hx
  have hhom : ∀ {j : ZMod 2} {w : V}, w ∈ S → w ∈ 𝒱 j → ω (proj 𝒱 i v) w = 0 := by
    intro j w hwS hwj
    by_cases h : i + j = γ
    · have hne : (i + 1) + j ≠ γ := by rw [add_right_comm, h]; exact (zmod2_ne_add_one γ).symm
      have hsum : ω (proj 𝒱 i v) w + ω (proj 𝒱 (i + 1) v) w = 0 := by
        rw [← LinearMap.add_apply, ← map_add, proj_add_proj_add_one 𝒱 i v, hv w hwS]
      simpa only [hω (proj_mem 𝒱 (i + 1) v) hwj hne, add_zero] using hsum
    · exact hω (proj_mem 𝒱 i v) hwj h
  rw [← proj_zero_add_proj_one 𝒱 x, map_add, hhom (hS 0 x hx) (proj_mem 𝒱 0 x),
    hhom (hS 1 x hx) (proj_mem 𝒱 1 x), add_zero]

/-- A submodule `S ≤ V` is Lagrangian with respect to `ω` if `superOrtho ω S = S`. -/
def IsLagrangianSubmodule (ω : LinearMap.BilinForm R V) (S : Submodule R V) : Prop :=
  superOrtho ω S = S

theorem isLagrangianSubmodule_def (ω : LinearMap.BilinForm R V) (S : Submodule R V) :
    IsLagrangianSubmodule ω S = (superOrtho ω S = S) := by rfl

@[simp, grind =] theorem isLagrangianSubmodule_iff {ω : LinearMap.BilinForm R V}
    {S : Submodule R V} : IsLagrangianSubmodule ω S ↔ superOrtho ω S = S := by rfl

theorem IsLagrangianSubmodule.apply_eq_zero {ω : LinearMap.BilinForm R V} {S : Submodule R V}
    (hS : IsLagrangianSubmodule ω S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) : ω x y = 0 :=
  (by rwa [hS] : x ∈ superOrtho ω S) y hy

section GradedIdealDefs
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- A submodule `I ≤ L` is a graded ideal of `(L, ℒ)` if it is graded and closed under left
bracketing by arbitrary elements of `L`. -/
def IsGradedIdeal' (I : Submodule R L) : Prop :=
  IsGradedSubmodule ℒ I ∧ ∀ x : L, ∀ a ∈ I, bracket ℒ x a ∈ I

private theorem isGradedIdeal_def (I : Submodule R L) :
    IsGradedIdeal' ℒ I = (IsGradedSubmodule ℒ I ∧ ∀ x : L, ∀ a ∈ I, bracket ℒ x a ∈ I) := by rfl

@[simp, grind =] theorem isGradedIdeal_iff' {I : Submodule R L} :
    IsGradedIdeal' ℒ I ↔ IsGradedSubmodule ℒ I ∧ ∀ x : L, ∀ a ∈ I, bracket ℒ x a ∈ I := by rfl

private theorem isGradedIdeal_bot : IsGradedIdeal' ℒ ⊥ :=
  ⟨fun i _ hx ↦ by rw [Submodule.mem_bot] at hx; rw [hx, map_zero]; exact zero_mem _,
   fun _ _ ha ↦ by rw [Submodule.mem_bot] at ha; rw [ha, map_zero]; exact zero_mem _⟩

private theorem isGradedIdeal_top : IsGradedIdeal' ℒ ⊤ := ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- A graded ideal `I` of `(L, ℒ)` is Lagrangian with respect to `ω` if `superOrtho ω I = I`. -/
def IsLagrangianIdeal (ω : LinearMap.BilinForm R L) (I : Submodule R L) : Prop :=
  IsGradedIdeal' ℒ I ∧ IsLagrangianSubmodule ω I

theorem isLagrangianIdeal_def (ω : LinearMap.BilinForm R L) (I : Submodule R L) :
    IsLagrangianIdeal ℒ ω I = (IsGradedIdeal' ℒ I ∧ IsLagrangianSubmodule ω I) := by rfl

@[simp, grind =] theorem isLagrangianIdeal_iff {ω : LinearMap.BilinForm R L} {I : Submodule R L} :
    IsLagrangianIdeal ℒ ω I ↔ IsGradedIdeal' ℒ I ∧ IsLagrangianSubmodule ω I := by rfl

/-- A strong polarization `(A, N)` of `(L, ℒ, ω)` consists of a Lagrangian ideal `A` and a
complementary graded Lagrangian submodule `N`. -/
def IsStrongPolarization (ω : LinearMap.BilinForm R L) (A N : Submodule R L) : Prop :=
  IsLagrangianIdeal ℒ ω A ∧ IsGradedSubmodule ℒ N ∧ IsLagrangianSubmodule ω N ∧ IsCompl A N

theorem isStrongPolarization_def (ω : LinearMap.BilinForm R L) (A N : Submodule R L) :
    IsStrongPolarization ℒ ω A N =
      (IsLagrangianIdeal ℒ ω A ∧ IsGradedSubmodule ℒ N ∧
        IsLagrangianSubmodule ω N ∧ IsCompl A N) := by rfl

@[simp, grind =] theorem isStrongPolarization_iff {ω : LinearMap.BilinForm R L}
    {A N : Submodule R L} :
    IsStrongPolarization ℒ ω A N ↔
      IsLagrangianIdeal ℒ ω A ∧ IsGradedSubmodule ℒ N ∧
        IsLagrangianSubmodule ω N ∧ IsCompl A N := by rfl
end GradedIdealDefs

section GradedIdealDot
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable {ω : LinearMap.BilinForm R L} {I A N : Submodule R L}

theorem IsGradedIdeal'.isGradedSubmodule (hI : IsGradedIdeal' ℒ I) : IsGradedSubmodule ℒ I := hI.1

theorem IsGradedIdeal'.bracket_mem_of_mem_right (hI : IsGradedIdeal' ℒ I) (x : L) {a : L}
    (ha : a ∈ I) : bracket ℒ x a ∈ I := hI.2 x a ha

/-- A graded ideal is closed under right bracketing `[a, y]` by graded skew-symmetry. -/
theorem IsGradedIdeal'.bracket_mem_of_mem_left (hI : IsGradedIdeal' ℒ I) {a : L} (ha : a ∈ I)
    (y : L) : bracket ℒ a y ∈ I := by
  have hhom : ∀ {i j : ZMod 2} {u v : L}, u ∈ I → u ∈ ℒ i → v ∈ ℒ j → bracket ℒ u v ∈ I := by
    intro _ _ _ _ huI hui hvj
    rw [bracket_skew hui hvj]; exact I.neg_mem (units_smul_mem _ (hI.2 _ _ huI))
  rw [← proj_zero_add_proj_one ℒ a, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
    exact hhom (hI.1 _ a ha) (proj_mem ℒ _ a) (proj_mem ℒ _ y)

theorem IsLagrangianIdeal.isGradedIdeal (hI : IsLagrangianIdeal ℒ ω I) :
    IsGradedIdeal' ℒ I := hI.1

theorem IsLagrangianIdeal.isLagrangianSubmodule (hI : IsLagrangianIdeal ℒ ω I) :
    IsLagrangianSubmodule ω I := hI.2

/-- Every Lagrangian ideal of a quasi-Frobenius Lie superalgebra is abelian. -/
theorem IsLagrangianIdeal.isAbelian (hI : IsLagrangianIdeal ℒ ω I)
    (hQF : IsQuasiFrobenius ℒ ω) : IsAbelianSubalgebra ℒ I := by
  intro a ha b hb
  have hhom : ∀ {i j : ZMod 2} {u v : L}, u ∈ I → u ∈ ℒ i → v ∈ ℒ j → v ∈ I →
      bracket ℒ u v = 0 := by
    intro i j u v huI hui hvj hvI
    refine hQF.nondegenerate.2 (bracket ℒ u v) fun x ↦ ?_
    have hkx : ∀ {k : ZMod 2} {w : L}, w ∈ ℒ k → ω w (bracket ℒ u v) = 0 := by
      intro k w hwk
      have hcl := hQF.isClosed hwk hui hvj
      rw [hI.isLagrangianSubmodule.apply_eq_zero hvI
          (hI.isGradedIdeal.bracket_mem_of_mem_right w huI),
        hI.isLagrangianSubmodule.apply_eq_zero huI
          (hI.isGradedIdeal.bracket_mem_of_mem_left hvI w),
        smul_zero, smul_zero, add_zero, add_zero] at hcl
      simpa only [smul_smul, koszulSign_mul_self, one_smul, smul_zero] using
        congrArg (fun r : R ↦ koszulSign k j • r) hcl
    rw [← proj_zero_add_proj_one ℒ x, map_add, LinearMap.add_apply,
      hkx (proj_mem ℒ 0 x), hkx (proj_mem ℒ 1 x), add_zero]
  rw [← proj_zero_add_proj_one ℒ a, ← proj_zero_add_proj_one ℒ b]
  simp only [map_add, LinearMap.add_apply,
    hhom (hI.1.1 0 a ha) (proj_mem ℒ 0 a) (proj_mem ℒ 0 b) (hI.1.1 0 b hb),
    hhom (hI.1.1 0 a ha) (proj_mem ℒ 0 a) (proj_mem ℒ 1 b) (hI.1.1 1 b hb),
    hhom (hI.1.1 1 a ha) (proj_mem ℒ 1 a) (proj_mem ℒ 0 b) (hI.1.1 0 b hb),
    hhom (hI.1.1 1 a ha) (proj_mem ℒ 1 a) (proj_mem ℒ 1 b) (hI.1.1 1 b hb), add_zero]

theorem IsStrongPolarization.isLagrangianIdeal_left (h : IsStrongPolarization ℒ ω A N) :
    IsLagrangianIdeal ℒ ω A := h.1

theorem IsStrongPolarization.isGradedSubmodule_right (h : IsStrongPolarization ℒ ω A N) :
    IsGradedSubmodule ℒ N := h.2.1

theorem IsStrongPolarization.isLagrangianSubmodule_right (h : IsStrongPolarization ℒ ω A N) :
    IsLagrangianSubmodule ω N := h.2.2.1

theorem IsStrongPolarization.isCompl (h : IsStrongPolarization ℒ ω A N) : IsCompl A N := h.2.2.2
end GradedIdealDot

section LagrangianFinrank
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- For a nondegenerate bilinear form `ω` on a finite-dimensional space `W`,
`finrank K S + finrank K (superOrtho ω S) = finrank K W`. -/
theorem finrank_add_finrank_superOrtho {ω : LinearMap.BilinForm K W} (hω : ω.Nondegenerate)
    (S : Submodule K W) :
    Module.finrank K S + Module.finrank K (superOrtho ω S) = Module.finrank K W := by
  let f : W →ₗ[K] Module.Dual K S := S.subtype.dualMap.comp (ω.toDual hω).toLinearMap
  have hker : LinearMap.ker f = superOrtho ω S := by
    ext v; simp [f, LinearMap.BilinForm.toDual_def, LinearMap.ext_iff]
  have hsurj : Function.Surjective f :=
    (LinearMap.dualMap_surjective_of_injective S.injective_subtype).comp (ω.toDual hω).surjective
  have hrange : Module.finrank K (LinearMap.range f) = Module.finrank K S := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq]
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  rwa [hrange, hker] at hrank

/-- Every Lagrangian subspace of a nondegenerate finite-dimensional bilinear space has half the
ambient dimension. -/
theorem two_mul_finrank_of_isLagrangianSubmodule {ω : LinearMap.BilinForm K W}
    (hω : ω.Nondegenerate) {S : Submodule K W} (hS : IsLagrangianSubmodule ω S) :
    2 * Module.finrank K S = Module.finrank K W := by
  have h := finrank_add_finrank_superOrtho hω S; rwa [hS, ← two_mul] at h
end LagrangianFinrank
end GradedIdealsAndLagrangian

/-! ### Homogeneous covectors and super-wedge forms -/

section SuperWedge
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A linear functional `α : Module.Dual R V` is homogeneous of parity `p : ZMod 2` if it vanishes
on `𝒱 i` for every `i ≠ p`. -/
def IsHomogeneousDual (𝒱 : ZMod 2 → Submodule R V) (p : ZMod 2) (α : Module.Dual R V) : Prop :=
  ∀ ⦃i : ZMod 2⦄ ⦃x : V⦄, x ∈ 𝒱 i → i ≠ p → α x = 0

theorem isHomogeneousDual_def (𝒱 : ZMod 2 → Submodule R V) (p : ZMod 2) (α : Module.Dual R V) :
    IsHomogeneousDual 𝒱 p α = (∀ ⦃i : ZMod 2⦄ ⦃x : V⦄, x ∈ 𝒱 i → i ≠ p → α x = 0) := by rfl

@[simp, grind =] theorem isHomogeneousDual_iff {𝒱 : ZMod 2 → Submodule R V} {p : ZMod 2}
    {α : Module.Dual R V} :
    IsHomogeneousDual 𝒱 p α ↔ ∀ (i : ZMod 2) (x : V), x ∈ 𝒱 i → i ≠ p → α x = 0 :=
  ⟨fun h _ _ hx hne ↦ h hx hne, fun h _ _ hx hne ↦ h _ _ hx hne⟩

theorem IsHomogeneousDual.zero (𝒱 : ZMod 2 → Submodule R V) (p : ZMod 2) :
    IsHomogeneousDual 𝒱 p (0 : Module.Dual R V) := fun _ _ _ _ ↦ rfl

section HomogeneousDualDot
variable {𝒱 : ZMod 2 → Submodule R V} {p : ZMod 2} {α α₁ α₂ : Module.Dual R V}
theorem IsHomogeneousDual.apply_eq_zero (hα : IsHomogeneousDual 𝒱 p α) {i : ZMod 2} {x : V}
    (hx : x ∈ 𝒱 i) (hne : i ≠ p) : α x = 0 := hα hx hne

theorem IsHomogeneousDual.add (h₁ : IsHomogeneousDual 𝒱 p α₁) (h₂ : IsHomogeneousDual 𝒱 p α₂) :
    IsHomogeneousDual 𝒱 p (α₁ + α₂) := fun _ _ hx hne ↦ by simp [h₁ hx hne, h₂ hx hne]

theorem IsHomogeneousDual.neg (hα : IsHomogeneousDual 𝒱 p α) : IsHomogeneousDual 𝒱 p (-α) :=
  fun _ _ hx hne ↦ by simp [hα hx hne]

theorem IsHomogeneousDual.sub (h₁ : IsHomogeneousDual 𝒱 p α₁) (h₂ : IsHomogeneousDual 𝒱 p α₂) :
    IsHomogeneousDual 𝒱 p (α₁ - α₂) := by simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsHomogeneousDual.smul (hα : IsHomogeneousDual 𝒱 p α) (r : R) :
    IsHomogeneousDual 𝒱 p (r • α) := fun _ _ hx hne ↦ by simp [hα hx hne]

/-- A homogeneous covector of parity `p` satisfies `α (proj 𝒱 p x) = α x` for all `x : V`. -/
theorem IsHomogeneousDual.apply_proj_eq [DirectSum.Decomposition 𝒱]
    (hα : IsHomogeneousDual 𝒱 p α) (x : V) : α (proj 𝒱 p x) = α x := by
  conv_rhs => rw [← proj_add_proj_add_one 𝒱 p x, map_add]
  rw [hα (proj_mem 𝒱 (p + 1) x) (zmod2_ne_add_one p).symm, add_zero]
end HomogeneousDualDot

section SuperWedgeDefs
variable (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]

/-- Graded tensor product of covectors `(α, β)` projected to parities `(p, q)`. -/
def superTensorBilin (p q : ZMod 2) (α β : Module.Dual R V) : LinearMap.BilinForm R V :=
  LinearMap.mk₂ R (fun x y ↦ koszulSign p q • (α (proj 𝒱 p x) * β (proj 𝒱 q y)))
    (fun _ _ _ ↦ by simp only [map_add, add_mul, smul_add])
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_assoc, units_smul_mul_right])
    (fun _ _ _ ↦ by simp only [map_add, mul_add, smul_add])
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_left_comm, units_smul_mul_right])

theorem superTensorBilin_apply (p q : ZMod 2) (α β : Module.Dual R V) (x y : V) :
    superTensorBilin 𝒱 p q α β x y =
      koszulSign p q • (α (proj 𝒱 p x) * β (proj 𝒱 q y)) := by rfl

theorem superTensorBilin_apply_of_isHomogeneousDual {p q : ZMod 2} {α β : Module.Dual R V}
    (hα : IsHomogeneousDual 𝒱 p α) (hβ : IsHomogeneousDual 𝒱 q β) (x y : V) :
    superTensorBilin 𝒱 p q α β x y = koszulSign p q • (α x * β y) := by
  rw [superTensorBilin_apply, hα.apply_proj_eq, hβ.apply_proj_eq]

/-- On homogeneous covectors `α, β` of parities `p, q` and `x ∈ 𝒱 i`,
`superTensorBilin 𝒱 p q α β x y = koszulSign i q • (α x * β y)`. -/
theorem superTensorBilin_apply_of_mem {p q i : ZMod 2} {α β : Module.Dual R V} {x : V}
    (hα : IsHomogeneousDual 𝒱 p α) (hβ : IsHomogeneousDual 𝒱 q β) (hx : x ∈ 𝒱 i) (y : V) :
    superTensorBilin 𝒱 p q α β x y = koszulSign i q • (α x * β y) := by
  rw [superTensorBilin_apply_of_isHomogeneousDual 𝒱 hα hβ]
  by_cases hip : i = p
  · rw [hip]
  · rw [hα hx hip, zero_mul, smul_zero, smul_zero]

/-- The super-wedge bilinear form `α ∧ β` of covectors `(α, β)` of parities `(p, q)`. -/
def superWedge (p q : ZMod 2) (α β : Module.Dual R V) : LinearMap.BilinForm R V :=
  superTensorBilin 𝒱 p q α β - koszulSign p q • superTensorBilin 𝒱 q p β α

theorem superWedge_def (p q : ZMod 2) (α β : Module.Dual R V) :
    superWedge 𝒱 p q α β =
      superTensorBilin 𝒱 p q α β - koszulSign p q • superTensorBilin 𝒱 q p β α := by rfl

theorem superWedge_apply (p q : ZMod 2) (α β : Module.Dual R V) (x y : V) :
    superWedge 𝒱 p q α β x y =
      koszulSign p q • (α (proj 𝒱 p x) * β (proj 𝒱 q y)) -
        β (proj 𝒱 q x) * α (proj 𝒱 p y) := by
  rw [superWedge_def]
  change superTensorBilin 𝒱 p q α β x y - koszulSign p q • superTensorBilin 𝒱 q p β α x y = _
  rw [superTensorBilin_apply, superTensorBilin_apply, smul_smul, koszulSign_comm q p,
    koszulSign_mul_self, one_smul]

theorem superWedge_apply_of_isHomogeneousDual {p q : ZMod 2} {α β : Module.Dual R V}
    (hα : IsHomogeneousDual 𝒱 p α) (hβ : IsHomogeneousDual 𝒱 q β) (x y : V) :
    superWedge 𝒱 p q α β x y = koszulSign p q • (α x * β y) - β x * α y := by
  rw [superWedge_apply, hα.apply_proj_eq, hβ.apply_proj_eq, hβ.apply_proj_eq, hα.apply_proj_eq]

/-- On homogeneous covectors `α, β` of parities `p, q` and `x ∈ 𝒱 i`, `superWedge 𝒱 p q α β x y`
agrees with the Koszul alternating sum. -/
theorem superWedge_apply_of_mem {p q i : ZMod 2} {α β : Module.Dual R V} {x : V}
    (hα : IsHomogeneousDual 𝒱 p α) (hβ : IsHomogeneousDual 𝒱 q β) (hx : x ∈ 𝒱 i) (y : V) :
    superWedge 𝒱 p q α β x y =
      koszulSign i q • (α x * β y) - (koszulSign p q * koszulSign i p) • (β x * α y) := by
  rw [superWedge_def]
  change superTensorBilin 𝒱 p q α β x y - koszulSign p q • superTensorBilin 𝒱 q p β α x y = _
  rw [superTensorBilin_apply_of_mem 𝒱 hα hβ hx y, superTensorBilin_apply_of_mem 𝒱 hβ hα hx y,
    smul_smul]

/-- Every super-wedge bilinear form `superWedge 𝒱 p q α β` is super-skew-symmetric. -/
theorem isSuperSkewBilinForm_superWedge (p q : ZMod 2) (α β : Module.Dual R V) :
    IsSuperSkewBilinForm 𝒱 (superWedge 𝒱 p q α β) := fun i j x y hx hy ↦ by
  rw [superWedge_apply, superWedge_apply]
  simp only [proj_of_mem_eq_ite 𝒱 hx, proj_of_mem_eq_ite 𝒱 hy]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl <;>
    simp [mul_comm, sub_eq_add_neg, add_comm]

/-- Every super-wedge bilinear form `superWedge 𝒱 p q α β` is homogeneous of parity `p + q`. -/
theorem isHomogeneousBilinForm_superWedge (p q : ZMod 2) (α β : Module.Dual R V) :
    IsHomogeneousBilinForm 𝒱 (p + q) (superWedge 𝒱 p q α β) := fun i j _ _ hx hy hne ↦ by
  rw [superWedge_apply, proj_of_mem_eq_ite 𝒱 hx, proj_of_mem_eq_ite 𝒱 hy,
    proj_of_mem_eq_ite 𝒱 hx, proj_of_mem_eq_ite 𝒱 hy]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl <;>
    simp_all
end SuperWedgeDefs
end SuperWedge

/-! ### Canonical non-vacuity witnesses -/

section Witnesses
variable (R : Type*) [CommRing R]

/-- The standard symplectic form `((a₁, a₂), (b₁, b₂)) ↦ a₁ * b₂ - a₂ * b₁` on `R × R`. -/
def stdSymplecticForm : LinearMap.BilinForm R (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ x.1 * y.2 - x.2 * y.1)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)

@[simp, grind =] theorem stdSymplecticForm_apply (x y : R × R) :
    stdSymplecticForm R x y = x.1 * y.2 - x.2 * y.1 := by rfl

/-- `stdSymplecticForm R` is nondegenerate over any commutative ring `R`. -/
theorem nondegenerate_stdSymplecticForm : (stdSymplecticForm R).Nondegenerate := by
  refine ⟨fun x hx ↦ Prod.ext ?_ ?_, fun y hy ↦ Prod.ext ?_ ?_⟩
  · simpa using hx (0, 1)
  · simpa using neg_eq_zero.mp (by simpa using hx (1, 0))
  · simpa using neg_eq_zero.mp (by simpa using hy (0, 1))
  · simpa using hy (1, 0)

/-- `stdSymplecticForm R` is an orthosymplectic form on `(R × R, purelyEvenGrading R (R × R))`. -/
theorem isOrthosymplecticForm_stdSymplecticForm :
    IsOrthosymplecticForm (purelyEvenGrading R (R × R)) (stdSymplecticForm R) := by
  refine ⟨fun i j _ _ hx hy hne ↦ ?_, fun i j _ _ hx hy ↦ ?_, nondegenerate_stdSymplecticForm R⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp_all
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [stdSymplecticForm_apply, koszulSign_zero_left, one_smul]; ring
    all_goals simp_all

/-- The standard orthosymplectic form on `((R × R) × R, prodGrading R (R × R) R)` of
superdimension `(2 | 1)`: symplectic on `R × R` and symmetric on `R`. -/
def stdOrthosymplecticForm : LinearMap.BilinForm R ((R × R) × R) :=
  LinearMap.mk₂ R (fun x y ↦ x.1.1 * y.1.2 - x.1.2 * y.1.1 + x.2 * y.2)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)

@[simp, grind =] theorem stdOrthosymplecticForm_apply (x y : (R × R) × R) :
    stdOrthosymplecticForm R x y = x.1.1 * y.1.2 - x.1.2 * y.1.1 + x.2 * y.2 := by rfl

/-- `stdOrthosymplecticForm R` is an orthosymplectic form on `prodGrading R (R × R) R`. -/
theorem isOrthosymplecticForm_stdOrthosymplecticForm :
    IsOrthosymplecticForm (prodGrading R (R × R) R) (stdOrthosymplecticForm R) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨fun i j _ _ hx hy hne ↦ ?_, fun i j _ _ hx hy ↦ ?_, ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp_all [mem_prodGrading_zero_iff, mem_prodGrading_one_iff]
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [mem_prodGrading_zero_iff] at hx hy
      simp only [stdOrthosymplecticForm_apply, koszulSign_zero_left, one_smul, hx, hy]; ring
    · simp only [mem_prodGrading_zero_iff, mem_prodGrading_one_iff] at hx hy; simp [hx, hy]
    · simp only [mem_prodGrading_zero_iff, mem_prodGrading_one_iff] at hx hy; simp [hx, hy]
    · simp only [mem_prodGrading_one_iff] at hx hy
      simp only [stdOrthosymplecticForm_apply, koszulSign_one_one, Units.neg_smul, one_smul,
        neg_neg, hx, hy]; ring
  · refine ⟨fun x hx ↦ Prod.ext (Prod.ext ?_ ?_) ?_, fun y hy ↦ Prod.ext (Prod.ext ?_ ?_) ?_⟩
    · simpa using hx ((0, 1), 0)
    · simpa using neg_eq_zero.mp (by simpa using hx ((1, 0), 0))
    · simpa using hx ((0, 0), 1)
    · simpa using neg_eq_zero.mp (by simpa using hy ((0, 1), 0))
    · simpa using hy ((1, 0), 0)
    · simpa using hy ((0, 0), 1)

/-- The standard periplectic form `((a₁, a₂), (b₁, b₂)) ↦ a₁ * b₂ - a₂ * b₁` on
`(R × R, prodGrading R R R)`. -/
def stdPeriplecticForm : LinearMap.BilinForm R (R × R) := stdSymplecticForm R

@[simp, grind =] theorem stdPeriplecticForm_apply (x y : R × R) :
    stdPeriplecticForm R x y = x.1 * y.2 - x.2 * y.1 := by rfl

/-- `stdPeriplecticForm R` is a periplectic form on `(R × R, prodGrading R R R)`. -/
theorem isPeriplecticForm_stdPeriplecticForm :
    IsPeriplecticForm (prodGrading R R R) (stdPeriplecticForm R) := by
  refine ⟨fun i j _ _ hx hy hne ↦ ?_, fun i j _ _ hx hy ↦ ?_, nondegenerate_stdSymplecticForm R⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp_all [mem_prodGrading_zero_iff, mem_prodGrading_one_iff]
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [mem_prodGrading_zero_iff] at hx hy; simp [hx, hy]
    · simp only [mem_prodGrading_zero_iff, mem_prodGrading_one_iff] at hx hy
      simp only [stdPeriplecticForm_apply, koszulSign_zero_left, one_smul, hx, hy]; ring
    · simp only [mem_prodGrading_zero_iff, mem_prodGrading_one_iff] at hx hy
      simp only [stdPeriplecticForm_apply, koszulSign_zero_right, one_smul, hx, hy]; ring
    · simp only [mem_prodGrading_one_iff] at hx hy; simp [hx, hy]

/-- On the `2`-dimensional affine Lie superalgebra `(R × R, purelyEvenGrading R (R × R))`,
`stdSymplecticForm R` is an exact, orthosymplectic, Frobenius form. -/
theorem isFrobenius_affineLieAlgebra_stdSymplecticForm :
    let _ := affineLieRing R; let _ := affineLieAlgebra R; let _ := ofLieAlgebra R (R × R)
    IsFrobenius (purelyEvenGrading R (R × R)) (stdSymplecticForm R) := by
  let _ := affineLieRing R; let _ := affineLieAlgebra R; let _ := ofLieAlgebra R (R × R)
  have hexact : IsExactSuperForm (purelyEvenGrading R (R × R)) (stdSymplecticForm R) :=
    ⟨LinearMap.snd R R R, fun _ _ ↦ rfl⟩
  have hortho := isOrthosymplecticForm_stdSymplecticForm R
  exact ⟨⟨hortho.isSuperSkew, hortho.nondegenerate,
    isClosedSuperForm_of_isExactSuperForm hexact⟩, hexact⟩

/-- The coordinate axes `({0} × R, R × {0})` form a strong polarization of the `2`-dimensional
affine Frobenius Lie superalgebra `(R × R, stdSymplecticForm R)`. -/
theorem isStrongPolarization_affineLieAlgebra_stdSymplecticForm :
    let _ := affineLieRing R; let _ := affineLieAlgebra R; let _ := ofLieAlgebra R (R × R)
    IsStrongPolarization (purelyEvenGrading R (R × R)) (stdSymplecticForm R)
      (LinearMap.range (LinearMap.inr R R R)) (LinearMap.range (LinearMap.inl R R R)) := by
  let _ := affineLieRing R; let _ := affineLieAlgebra R; let _ := ofLieAlgebra R (R × R)
  have hgr : ∀ S : Submodule R (R × R), IsGradedSubmodule (purelyEvenGrading R (R × R)) S := by
    intro S i x hx
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simpa only [proj_purelyEvenGrading_zero] using hx
    · simp only [proj_purelyEvenGrading_one]; exact zero_mem S
  refine ⟨⟨⟨hgr _, fun x a _ ↦ ⟨x.1 * a.2 - x.2 * a.1, rfl⟩⟩, ?_⟩, hgr _, ?_, ?_⟩
  · ext ⟨u, v⟩; simp only [mem_superOrtho_iff, LinearMap.mem_range, LinearMap.inr_apply]
    refine ⟨fun h ↦ ⟨v, Prod.ext (by simpa using h (0, 1) ⟨1, rfl⟩ : u = 0).symm rfl⟩, ?_⟩
    rintro ⟨b, hb⟩ _ ⟨c, rfl⟩; cases hb; simp
  · ext ⟨u, v⟩; simp only [mem_superOrtho_iff, LinearMap.mem_range, LinearMap.inl_apply]
    refine ⟨fun h ↦
        ⟨u, Prod.ext rfl (neg_eq_zero.mp (by simpa using h (1, 0) ⟨1, rfl⟩) : v = 0).symm⟩, ?_⟩
    rintro ⟨a, ha⟩ _ ⟨c, rfl⟩; cases ha; simp
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · ext ⟨u, v⟩
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.inr_apply,
        LinearMap.inl_apply, Submodule.mem_bot, Prod.mk_eq_zero]
      exact ⟨fun ⟨⟨_, hb⟩, ⟨_, ha⟩⟩ ↦ ⟨(congrArg Prod.fst hb).symm, (congrArg Prod.snd ha).symm⟩,
        fun ⟨hu, hv⟩ ↦ by subst hu; subst hv; exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
    · ext ⟨u, v⟩
      simp only [Submodule.mem_sup, LinearMap.mem_range, LinearMap.inr_apply,
        LinearMap.inl_apply, Submodule.mem_top, iff_true]
      exact ⟨(0, v), ⟨v, rfl⟩, (u, 0), ⟨u, rfl⟩, by ext <;> simp⟩
end Witnesses

end LieSuperalgebra
