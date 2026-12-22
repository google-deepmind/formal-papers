module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.LinearAlgebra.Transvection.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Symplectic Transvections and Artin's Generation of the Symplectic Group

Coordinate-free symplectic transvections on modules carrying an alternating bilinear form over an
arbitrary commutative ring, and Artin's theorem that symplectic transvections generate the full
symplectic isometry group of any finite-dimensional nondegenerate alternating space over any field.

## Main declarations

- `LinearMap.BilinForm.symplecticTransvectionMap`,
  `LinearMap.BilinForm.IsAlt.symplecticTransvection`,
  `LinearMap.BilinForm.IsAlt.transvectionSubgroup`: unbundled and bundled symplectic transvections
  `τ_{v, c}` (`x ↦ x + (c * B v x) • v`) and their generated subgroup.
- `LinearMap.BilinForm.IsAlt.symplecticTransvectionHom`,
  `LinearMap.BilinForm.IsAlt.symplecticTransvectionMulHom`: bundled one-parameter subgroup
  homomorphisms into `B.isometryGroup`.
- `LinearMap.BilinForm.autCongr_symplecticTransvection`,
  `LinearMap.BilinForm.transvectionSubgroup_comap_normal`,
  `LinearMap.BilinForm.transvectionSubgroup_le_specialIsometryGroup`: isometry equivariance,
  normality in `B.isometryGroup`, and determinant-one membership in `B.specialIsometryGroup`.
- `LinearMap.BilinForm.stdAltFinTwo`, `LinearMap.BilinForm.cycleFinTwo`,
  `LinearMap.BilinForm.exists_mem_specialIsometryGroup_symplecticTransvection_ne_one`,
  `LinearMap.BilinForm.exists_mem_specialIsometryGroup_not_symplecticTransvection`,
  `LinearMap.BilinForm.transvectionSubgroup_zero_lt_specialIsometryGroup`: `[Nontrivial R]`
  witnesses on `Fin 2 → R`.
- `LinearMap.BilinForm.exists_mul_symplecticTransvection_apply_eq`,
  `LinearMap.BilinForm.exists_list_symplecticTransvection_hyperbolic_pair`,
  `LinearMap.BilinForm.transvectionSubgroup_eq_isometryGroup`,
  `LinearMap.BilinForm.isometryGroup_eq_specialIsometryGroup_of_isAlt`: transitivity on nonzero
  vectors and hyperbolic pairs, and Artin's generation theorem over arbitrary fields. -/

@[expose] public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module Submodule

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The symplectic transvection endomorphism `x ↦ x + (c * B v x) • v` associated with a bilinear
form `B`, a vector `v : M`, and a scalar `c : R`, realized as `LinearMap.transvection (c • B v) v`.
-/
def symplecticTransvectionMap (B : BilinForm R M) (v : M) (c : R) : M →ₗ[R] M :=
  LinearMap.transvection (c • B v) v

/-- Explicit definition of `LinearMap.BilinForm.symplecticTransvectionMap`. -/
theorem symplecticTransvectionMap_def (B : BilinForm R M) (v : M) (c : R) :
    B.symplecticTransvectionMap v c = LinearMap.transvection (c • B v) v := rfl

/-- Evaluating `B.symplecticTransvectionMap v c` at `x` yields `x + (c * B v x) • v`. -/
@[simp, grind =] theorem symplecticTransvectionMap_apply (B : BilinForm R M) (v : M) (c : R)
    (x : M) : B.symplecticTransvectionMap v c x = x + (c * B v x) • v := rfl

/-- At parameter `0`, the symplectic transvection endomorphism is the identity map. -/
@[simp, grind =] theorem symplecticTransvectionMap_zero_right (B : BilinForm R M) (v : M) :
    B.symplecticTransvectionMap v 0 = LinearMap.id := by ext x; simp

/-- Along the zero vector, the symplectic transvection endomorphism is the identity map. -/
@[simp, grind =] theorem symplecticTransvectionMap_zero_left (B : BilinForm R M) (c : R) :
    B.symplecticTransvectionMap 0 c = LinearMap.id := by ext x; simp

/-- Rescaling the transvection vector by `a : R` rescales the scalar parameter by `a ^ 2`. -/
theorem symplecticTransvectionMap_smul_left (B : BilinForm R M) (a : R) (v : M) (c : R) :
    B.symplecticTransvectionMap (a • v) c = B.symplecticTransvectionMap v (a ^ 2 * c) := by
  ext x
  simp only [symplecticTransvectionMap_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    smul_smul, sq]
  have ha : c * (a * B v x) * a = a * a * c * B v x := by ac_rfl
  rw [ha]

end CommSemiring

section CommRing

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {B : BilinForm R M} {B' : BilinForm R M'}

/-- For an alternating bilinear form `B` over a commutative ring `R`, a vector `v : M`, and a
scalar `c : R`, `hB.symplecticTransvection v c` is the `R`-linear automorphism
`x ↦ x + (c * B v x) • v` with inverse `x ↦ x - (c * B v x) • v`. -/
def IsAlt.symplecticTransvection (hB : B.IsAlt) (v : M) (c : R) : M ≃ₗ[R] M :=
  LinearEquiv.transvection (f := c • B v) (v := v) (by simp [hB.self_eq_zero v])

export IsAlt (symplecticTransvection)

/-- Explicit definition of `IsAlt.symplecticTransvection`. -/
theorem symplecticTransvection_def (hB : B.IsAlt) (v : M) (c : R) :
    hB.symplecticTransvection v c =
      LinearEquiv.transvection (f := c • B v) (v := v) (by simp [hB.self_eq_zero v]) := rfl

/-- The underlying linear map of `hB.symplecticTransvection v c` is
`B.symplecticTransvectionMap v c`. -/
@[simp, grind =] theorem toLinearMap_symplecticTransvection (hB : B.IsAlt) (v : M) (c : R) :
    (hB.symplecticTransvection v c : M →ₗ[R] M) = B.symplecticTransvectionMap v c := rfl

/-- Coercion of `hB.symplecticTransvection v c` to a function agrees with
`B.symplecticTransvectionMap v c`. -/
theorem coe_symplecticTransvection (hB : B.IsAlt) (v : M) (c : R) :
    ⇑(hB.symplecticTransvection v c) = ⇑(B.symplecticTransvectionMap v c) := rfl

/-- Applying `hB.symplecticTransvection v c` to `x` yields `x + (c * B v x) • v`. -/
@[simp, grind =] theorem symplecticTransvection_apply (hB : B.IsAlt) (v : M) (c : R) (x : M) :
    hB.symplecticTransvection v c x = x + (c * B v x) • v := rfl

/-- Applying `(hB.symplecticTransvection v c).symm` to `x` yields `x - (c * B v x) • v`. -/
@[simp, grind =] theorem symplecticTransvection_symm_apply (hB : B.IsAlt) (v : M) (c : R) (x : M) :
    (hB.symplecticTransvection v c).symm x = x - (c * B v x) • v := by
  change x + (c * B v x) • (-v) = x - (c * B v x) • v; rw [smul_neg, sub_eq_add_neg]

/-- The subgroup of `M ≃ₗ[R] M` generated by all symplectic transvections `τ_{v, c}` of an
alternating bilinear form `B`. -/
def IsAlt.transvectionSubgroup (hB : B.IsAlt) : Subgroup (M ≃ₗ[R] M) :=
  Subgroup.closure {g | ∃ (v : M) (c : R), g = hB.symplecticTransvection v c}

export IsAlt (transvectionSubgroup)

/-- Explicit definition of `IsAlt.transvectionSubgroup`. -/
theorem transvectionSubgroup_def (hB : B.IsAlt) :
    hB.transvectionSubgroup =
      Subgroup.closure {g | ∃ (v : M) (c : R), g = hB.symplecticTransvection v c} := rfl

/-- Every symplectic transvection belongs to `hB.transvectionSubgroup`. -/
@[simp] theorem symplecticTransvection_mem_transvectionSubgroup (hB : B.IsAlt) (v : M) (c : R) :
    hB.symplecticTransvection v c ∈ hB.transvectionSubgroup := Subgroup.subset_closure ⟨v, c, rfl⟩

/-- At scalar parameter `0`, the symplectic transvection is the identity automorphism `1`. -/
@[simp, grind =] theorem symplecticTransvection_zero_right (hB : B.IsAlt) (v : M) :
    hB.symplecticTransvection v 0 = 1 := by ext x; simp

/-- Along the zero vector, the symplectic transvection is the identity automorphism `1`. -/
@[simp, grind =] theorem symplecticTransvection_zero_left (hB : B.IsAlt) (c : R) :
    hB.symplecticTransvection 0 c = 1 := by ext x; simp

/-- Pointwise composition of two symplectic transvections along the same vector `v` adds their
scalar parameters. -/
theorem symplecticTransvection_apply_apply (hB : B.IsAlt) (v : M) (c d : R) (x : M) :
    hB.symplecticTransvection v c (hB.symplecticTransvection v d x) =
      hB.symplecticTransvection v (c + d) x := by
  rw [symplecticTransvection_apply, symplecticTransvection_apply, symplecticTransvection_apply,
    map_add, map_smul, hB.self_eq_zero v, smul_zero, add_zero, add_assoc, ← add_smul, add_mul,
    add_comm (d * B v x)]

/-- Group multiplication `(τ_{v, c} * τ_{v, d}) x = τ_{v, c} (τ_{v, d} x)` of symplectic
transvections along the same vector `v` adds their parameters. -/
@[simp, grind =]
theorem symplecticTransvection_mul (hB : B.IsAlt) (v : M) (c d : R) :
    hB.symplecticTransvection v c * hB.symplecticTransvection v d =
      hB.symplecticTransvection v (c + d) := by
  ext x; exact symplecticTransvection_apply_apply hB v c d x

/-- Equivalence composition `LinearEquiv.trans` of symplectic transvections along the same vector
`v` adds their parameters. -/
theorem symplecticTransvection_trans (hB : B.IsAlt) (v : M) (c d : R) :
    (hB.symplecticTransvection v c).trans (hB.symplecticTransvection v d) =
      hB.symplecticTransvection v (c + d) := by
  ext x; rw [LinearEquiv.trans_apply, symplecticTransvection_apply_apply, add_comm]

/-- The inverse linear equivalence of `hB.symplecticTransvection v c` is
`hB.symplecticTransvection v (-c)`. -/
theorem symplecticTransvection_symm (hB : B.IsAlt) (v : M) (c : R) :
    (hB.symplecticTransvection v c).symm = hB.symplecticTransvection v (-c) := by
  ext x; simp [sub_eq_add_neg]

/-- Group inversion of `hB.symplecticTransvection v c` negates the scalar parameter `c`. -/
@[simp, grind =] theorem symplecticTransvection_inv (hB : B.IsAlt) (v : M) (c : R) :
    (hB.symplecticTransvection v c)⁻¹ = hB.symplecticTransvection v (-c) :=
  mul_eq_one_iff_inv_eq.mp (by rw [symplecticTransvection_mul, add_neg_cancel,
    symplecticTransvection_zero_right])

/-- Every symplectic transvection preserves the alternating form `B` and hence belongs to
`B.isometryGroup`. -/
theorem symplecticTransvection_mem_isometryGroup (hB : B.IsAlt) (v : M) (c : R) :
    hB.symplecticTransvection v c ∈ B.isometryGroup := by
  rw [mem_isometryGroup_iff]; intro x y
  simp only [symplecticTransvection_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hB.self_eq_zero v, mul_zero, add_zero]
  rw [← hB.neg_eq v x]; ring

/-- The additive one-parameter subgroup homomorphism `(R, +) →+ Additive B.isometryGroup` sending
`c` to `τ_{v, c}`. -/
def IsAlt.symplecticTransvectionHom (hB : B.IsAlt) (v : M) :
    R →+ Additive B.isometryGroup where
  toFun c := Additive.ofMul ⟨hB.symplecticTransvection v c,
    symplecticTransvection_mem_isometryGroup hB v c⟩
  map_zero' := by rw [← ofMul_one]; congr 1; ext1; exact symplecticTransvection_zero_right hB v
  map_add' c d := by
    rw [← ofMul_mul]; congr 1; ext1; exact (symplecticTransvection_mul hB v c d).symm

export IsAlt (symplecticTransvectionHom)

/-- Explicit definition of `IsAlt.symplecticTransvectionHom`. -/
theorem symplecticTransvectionHom_def (hB : B.IsAlt) (v : M) (c : R) :
    hB.symplecticTransvectionHom v c =
      Additive.ofMul ⟨hB.symplecticTransvection v c,
        symplecticTransvection_mem_isometryGroup hB v c⟩ := rfl

/-- Coercing `Additive.toMul (hB.symplecticTransvectionHom v c)` to `M ≃ₗ[R] M` recovers
`hB.symplecticTransvection v c`. -/
@[simp, grind =] theorem coe_toMul_symplecticTransvectionHom_apply (hB : B.IsAlt) (v : M) (c : R) :
    ((Additive.toMul (hB.symplecticTransvectionHom v c) : B.isometryGroup) : M ≃ₗ[R] M) =
      hB.symplecticTransvection v c := rfl

/-- Multiplicative form `Multiplicative R →* B.isometryGroup` of the one-parameter symplectic
transvection subgroup along `v`. -/
def IsAlt.symplecticTransvectionMulHom (hB : B.IsAlt) (v : M) :
    Multiplicative R →* B.isometryGroup where
  toFun c := ⟨hB.symplecticTransvection v (Multiplicative.toAdd c),
    symplecticTransvection_mem_isometryGroup hB v (Multiplicative.toAdd c)⟩
  map_one' := by ext1; exact symplecticTransvection_zero_right hB v
  map_mul' c d := by
    ext1
    exact (symplecticTransvection_mul hB v
      (Multiplicative.toAdd c) (Multiplicative.toAdd d)).symm

export IsAlt (symplecticTransvectionMulHom)

/-- Explicit definition of `IsAlt.symplecticTransvectionMulHom`. -/
theorem symplecticTransvectionMulHom_def (hB : B.IsAlt) (v : M) (c : Multiplicative R) :
    hB.symplecticTransvectionMulHom v c =
      ⟨hB.symplecticTransvection v (Multiplicative.toAdd c),
        symplecticTransvection_mem_isometryGroup hB v (Multiplicative.toAdd c)⟩ := rfl

/-- Coercing `hB.symplecticTransvectionMulHom v c` to `M ≃ₗ[R] M` recovers
`hB.symplecticTransvection v (Multiplicative.toAdd c)`. -/
@[simp, grind =]
theorem coe_symplecticTransvectionMulHom_apply (hB : B.IsAlt) (v : M) (c : Multiplicative R) :
    ((hB.symplecticTransvectionMulHom v c : B.isometryGroup) : M ≃ₗ[R] M) =
      hB.symplecticTransvection v (Multiplicative.toAdd c) := rfl

/-- Rescaling the transvection vector by `a : R` rescales the parameter by `a ^ 2`:
`τ_{a • v, c} = τ_{v, a ^ 2 * c}`. -/
theorem symplecticTransvection_smul_left (hB : B.IsAlt) (a : R) (v : M) (c : R) :
    hB.symplecticTransvection (a • v) c = hB.symplecticTransvection v (a ^ 2 * c) := by
  rw [← LinearEquiv.toLinearMap_inj]; exact symplecticTransvectionMap_smul_left B a v c

/-- Equivariance of symplectic transvections under an isometric equivalence
`φ : B.IsometryEquiv B'`: conjugating `τ_{v, c}` by `φ` yields `τ_{φ v, c}`. -/
theorem autCongr_symplecticTransvection (hB : B.IsAlt) (hB' : B'.IsAlt)
    (φ : B.IsometryEquiv B') (v : M) (c : R) :
    LinearEquiv.autCongr (φ : M ≃ₗ[R] M') (hB.symplecticTransvection v c) =
      hB'.symplecticTransvection (φ v) c := by
  ext y
  simp only [LinearEquiv.autCongr_apply_apply, symplecticTransvection_apply, map_add, map_smul,
    LinearEquiv.apply_symm_apply, IsometryEquiv.coe_toLinearEquiv]
  have hφ : B' (φ v) y = B v ((φ : M ≃ₗ[R] M').symm y) := by
    conv_lhs => rw [← (φ : M ≃ₗ[R] M').apply_symm_apply y, IsometryEquiv.coe_toLinearEquiv,
      IsometryEquiv.map_app]
  rw [hφ]

/-- Pointwise equivariance `φ (τ_{v, c} (φ.symm y)) = τ_{φ v, c} y` for `φ : B.IsometryEquiv B'`. -/
theorem isometryEquiv_symplecticTransvection_symm_apply (hB : B.IsAlt) (hB' : B'.IsAlt)
    (φ : B.IsometryEquiv B') (v : M) (c : R) (y : M') :
    φ (hB.symplecticTransvection v c (φ.symm y)) = hB'.symplecticTransvection (φ v) c y := by
  have h := DFunLike.congr_fun (autCongr_symplecticTransvection hB hB' φ v c) y
  rwa [LinearEquiv.autCongr_apply_apply, IsometryEquiv.coe_toLinearEquiv] at h

/-- Conjugating a symplectic transvection `τ_{v, c}` by any self-isometry `g ∈ B.isometryGroup`
gives `τ_{g v, c}`. -/
theorem mul_symplecticTransvection_inv_of_mem_isometryGroup (hB : B.IsAlt)
    {g : M ≃ₗ[R] M} (hg : g ∈ B.isometryGroup) (v : M) (c : R) :
    g * hB.symplecticTransvection v c * g⁻¹ = hB.symplecticTransvection (g v) c := by
  apply mul_inv_eq_iff_eq_mul.mpr
  ext x
  simp only [mul_apply_eq_comp, symplecticTransvection_apply, map_add, map_smul,
    mem_isometryGroup_iff.mp hg v x]

/-- The set of symplectic transvections of `(M, B)` is closed under conjugation by elements of
`B.isometryGroup`. -/
theorem conj_symplecticTransvection_mem_setOf (hB : B.IsAlt)
    {g : M ≃ₗ[R] M} (hg : g ∈ B.isometryGroup) {t : M ≃ₗ[R] M}
    (ht : t ∈ {x | ∃ (v : M) (c : R), x = hB.symplecticTransvection v c}) :
    g * t * g⁻¹ ∈ {x | ∃ (v : M) (c : R), x = hB.symplecticTransvection v c} := by
  rcases ht with ⟨v, c, rfl⟩
  exact ⟨g v, c, mul_symplecticTransvection_inv_of_mem_isometryGroup hB hg v c⟩

/-- Every element of `hB.transvectionSubgroup` lies in `B.isometryGroup`. -/
theorem transvectionSubgroup_le_isometryGroup (hB : B.IsAlt) :
    hB.transvectionSubgroup ≤ B.isometryGroup := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro g ⟨v, c, rfl⟩; exact symplecticTransvection_mem_isometryGroup hB v c

/-- The pullback of `hB.transvectionSubgroup` to `B.isometryGroup` is a normal subgroup. -/
instance transvectionSubgroup_comap_normal (hB : B.IsAlt) :
    (hB.transvectionSubgroup.comap B.isometryGroup.subtype).Normal := by
  constructor; intro n hn g
  rw [Subgroup.mem_comap] at hn ⊢
  simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv]
  refine Subgroup.closure_induction
    (p := fun x _ ↦ (g : M ≃ₗ[R] M) * x * (g : M ≃ₗ[R] M)⁻¹ ∈ hB.transvectionSubgroup)
    ?_ ?_ ?_ ?_ hn
  · rintro _ ⟨v, c, rfl⟩
    rw [mul_symplecticTransvection_inv_of_mem_isometryGroup hB g.property v c]
    exact symplecticTransvection_mem_transvectionSubgroup hB ((g : M ≃ₗ[R] M) v) c
  · simp
  · intro x y _ _ hx hy
    have hmul : (g : M ≃ₗ[R] M) * (x * y) * (g : M ≃ₗ[R] M)⁻¹ =
        ((g : M ≃ₗ[R] M) * x * (g : M ≃ₗ[R] M)⁻¹) *
        ((g : M ≃ₗ[R] M) * y * (g : M ≃ₗ[R] M)⁻¹) := by group
    rw [hmul]; exact mul_mem hx hy
  · intro x _ hx
    have hinv : (g : M ≃ₗ[R] M) * x⁻¹ * (g : M ≃ₗ[R] M)⁻¹ =
        ((g : M ≃ₗ[R] M) * x * (g : M ≃ₗ[R] M)⁻¹)⁻¹ := by group
    rw [hinv]; exact inv_mem hx

/-- `hB.transvectionSubgroup` viewed via `Subgroup.subgroupOf` inside `B.isometryGroup` is normal.
-/
instance symplecticTransvection_subgroupOf_normal (hB : B.IsAlt) :
    (hB.transvectionSubgroup.subgroupOf B.isometryGroup).Normal :=
  transvectionSubgroup_comap_normal hB

/-- Any vector `x` with `B v x = 0` is fixed by `hB.symplecticTransvection v c`. -/
theorem symplecticTransvection_apply_eq_self (hB : B.IsAlt) {v x : M} (c : R)
    (hx : B v x = 0) : hB.symplecticTransvection v c x = x := by simp [hx]

/-- Every vector in the orthogonal complement `(R ∙ v)^⊥` is fixed by
`hB.symplecticTransvection v c`. -/
theorem symplecticTransvection_apply_eq_self_of_mem_orthogonal (hB : B.IsAlt) {v x : M} (c : R)
    (hx : x ∈ B.orthogonal (R ∙ v)) : hB.symplecticTransvection v c x = x :=
  symplecticTransvection_apply_eq_self hB c (mem_orthogonal_iff.mp hx v (mem_span_singleton_self v))

/-- Every symplectic transvection `τ_{v, c}` fixes `v` itself. -/
theorem symplecticTransvection_self (hB : B.IsAlt) (v : M) (c : R) :
    hB.symplecticTransvection v c v = v :=
  symplecticTransvection_apply_eq_self hB c (hB.self_eq_zero v)

/-- The orthogonal complement `(R ∙ v)^⊥` is contained in the fixed submodule of
`hB.symplecticTransvection v c`. -/
theorem orthogonal_span_singleton_le_fixedSubmodule_symplecticTransvection
    (hB : B.IsAlt) (v : M) (c : R) :
    B.orthogonal (R ∙ v) ≤ LinearMap.fixedSubmodule (hB.symplecticTransvection v c) := by
  intro x hx; rw [LinearMap.mem_fixedSubmodule_iff, LinearEquiv.coe_toLinearMap]
  exact symplecticTransvection_apply_eq_self_of_mem_orthogonal hB c hx

/-- Every symplectic transvection has `LinearEquiv.det` equal to `1`. -/
@[simp, grind =] theorem det_symplecticTransvection (hB : B.IsAlt) (v : M) (c : R) :
    LinearEquiv.det (hB.symplecticTransvection v c) = 1 := LinearEquiv.transvection.det_eq_one _

/-- On a finite free `R`-module `M`, the `LinearMap.det` of `B.symplecticTransvectionMap v c` for an
alternating form `B` equals `1`. -/
@[simp, grind =]
theorem det_symplecticTransvectionMap [Module.Free R M] [Module.Finite R M]
    (hB : B.IsAlt) (v : M) (c : R) :
    LinearMap.det (B.symplecticTransvectionMap v c) = 1 := by
  rw [symplecticTransvectionMap_def, LinearMap.transvection.det, LinearMap.smul_apply,
    hB.self_eq_zero v, smul_zero, add_zero]

/-- Every symplectic transvection belongs to the determinant-one special isometry group
`B.specialIsometryGroup`. -/
theorem symplecticTransvection_mem_specialIsometryGroup (hB : B.IsAlt) (v : M) (c : R) :
    hB.symplecticTransvection v c ∈ B.specialIsometryGroup :=
  mem_specialIsometryGroup_iff.mpr
    ⟨symplecticTransvection_mem_isometryGroup hB v c, det_symplecticTransvection hB v c⟩

/-- The subgroup generated by all symplectic transvections is contained in `B.specialIsometryGroup`.
-/
theorem transvectionSubgroup_le_specialIsometryGroup (hB : B.IsAlt) :
    hB.transvectionSubgroup ≤ B.specialIsometryGroup := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro g ⟨v, c, rfl⟩; exact symplecticTransvection_mem_specialIsometryGroup hB v c

/-- For the zero bilinear form, every symplectic transvection is `1`, so `transvectionSubgroup` is
the trivial subgroup `⊥`. -/
@[simp] theorem transvectionSubgroup_zero_eq_bot :
    (isAlt_zero (R := R) (M := M) : (0 : BilinForm R M).IsAlt).transvectionSubgroup =
      ⊥ := by
  refine (Subgroup.closure_eq_bot_iff).mpr ?_
  rintro g ⟨v, c, rfl⟩; ext x; simp

end CommRing

section Witnesses

variable {R : Type*} [CommRing R]

/-- The standard alternating bilinear form `x 0 * y 1 - x 1 * y 0` on `Fin 2 → R`. -/
def stdAltFinTwo : BilinForm R (Fin 2 → R) :=
  Matrix.toBilin' (Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then (1 : R) else if i = 1 ∧ j = 0 then (-1 : R) else 0)

/-- Explicit matrix definition of `LinearMap.BilinForm.stdAltFinTwo`. -/
theorem stdAltFinTwo_def :
    stdAltFinTwo (R := R) =
      Matrix.toBilin' (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then (1 : R) else if i = 1 ∧ j = 0 then (-1 : R) else 0) := rfl

/-- Evaluating `stdAltFinTwo` on `x, y : Fin 2 → R` yields `x 0 * y 1 - x 1 * y 0`. -/
@[simp, grind =] theorem stdAltFinTwo_apply (x y : Fin 2 → R) :
    stdAltFinTwo x y = x 0 * y 1 - x 1 * y 0 := by
  simp [stdAltFinTwo, Matrix.toBilin'_apply, Fin.sum_univ_two]; ring

/-- `LinearMap.BilinForm.stdAltFinTwo` is alternating over every commutative ring `R`. -/
theorem isAlt_stdAltFinTwo : (stdAltFinTwo (R := R)).IsAlt := fun x ↦ by
  rw [stdAltFinTwo_apply]; ring

/-- Order-three symplectic automorphism `(x 0, x 1) ↦ (-x 1, x 0 + x 1)` of `Fin 2 → R`, written as
a product of two symplectic transvections so its determinant is manifestly `1` in every
characteristic. -/
def cycleFinTwo : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) :=
  isAlt_stdAltFinTwo.symplecticTransvection ![0, 1] (-1) *
    isAlt_stdAltFinTwo.symplecticTransvection ![1, -1] (-1)

/-- Explicit factorization of `LinearMap.BilinForm.cycleFinTwo` as a product of two symplectic
transvections. -/
theorem cycleFinTwo_def :
    cycleFinTwo (R := R) =
      isAlt_stdAltFinTwo.symplecticTransvection ![0, 1] (-1) *
        isAlt_stdAltFinTwo.symplecticTransvection ![1, -1] (-1) := rfl

/-- Explicit coordinate formula `cycleFinTwo x = ![-x 1, x 0 + x 1]`. -/
@[simp, grind =]
theorem cycleFinTwo_apply (x : Fin 2 → R) : cycleFinTwo x = ![-x 1, x 0 + x 1] := by
  ext i; rw [cycleFinTwo_def, mul_apply_eq_comp]
  fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, symplecticTransvection_apply, stdAltFinTwo_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)

/-- Explicit coordinate formula `(cycleFinTwo).symm x = ![x 0 + x 1, -x 0]`. -/
@[simp, grind =] theorem cycleFinTwo_symm_apply (x : Fin 2 → R) :
    (cycleFinTwo (R := R)).symm x = ![x 0 + x 1, -x 0] := by
  apply (cycleFinTwo (R := R)).injective
  rw [LinearEquiv.apply_symm_apply, cycleFinTwo_apply]
  ext i; fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)

/-- `LinearMap.BilinForm.cycleFinTwo` belongs to `(stdAltFinTwo (R := R)).specialIsometryGroup`. -/
theorem cycleFinTwo_mem_specialIsometryGroup :
    cycleFinTwo (R := R) ∈ (stdAltFinTwo (R := R)).specialIsometryGroup := by
  rw [cycleFinTwo_def]
  exact mul_mem (symplecticTransvection_mem_specialIsometryGroup isAlt_stdAltFinTwo _ _)
    (symplecticTransvection_mem_specialIsometryGroup isAlt_stdAltFinTwo _ _)

/-- Over any nontrivial commutative ring `R`, `cycleFinTwo` is not a single symplectic transvection
of `stdAltFinTwo`. -/
theorem not_exists_symplecticTransvection_eq_cycleFinTwo [Nontrivial R] :
    ¬ ∃ (v : Fin 2 → R) (c : R),
      isAlt_stdAltFinTwo.symplecticTransvection v c = cycleFinTwo (R := R) := by
  rintro ⟨v, c, h⟩
  have h0 := congrFun (DFunLike.congr_fun h ![1, 0]) 0
  have h1 := congrFun (DFunLike.congr_fun h ![0, 1]) 1
  simp only [symplecticTransvection_apply, stdAltFinTwo_apply, cycleFinTwo_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_zero, mul_one, sub_zero, zero_sub, mul_neg, neg_zero, zero_add] at h0 h1
  have h10 : (1 : R) = 0 := by
    calc
      (1 : R) = (1 + -(c * v 1) * v 0) + (1 + c * v 0 * v 1) - (0 + 1) := by ring
      _ = 0 + 1 - (0 + 1) := by rw [h0, h1]
      _ = 0 := by ring
  exact one_ne_zero h10

/-- Positive non-vacuity witness on `Fin 2 → R`: over any nontrivial commutative ring `R`, there
exists a non-identity symplectic transvection in `(stdAltFinTwo (R := R)).specialIsometryGroup`. -/
theorem exists_mem_specialIsometryGroup_symplecticTransvection_ne_one [Nontrivial R] :
    ∃ g ∈ (stdAltFinTwo (R := R)).specialIsometryGroup,
      (∃ (v : Fin 2 → R) (c : R), g = isAlt_stdAltFinTwo.symplecticTransvection v c) ∧ g ≠ 1 := by
  refine ⟨isAlt_stdAltFinTwo.symplecticTransvection ![1, 0] 1,
    symplecticTransvection_mem_specialIsometryGroup isAlt_stdAltFinTwo _ _,
    ⟨![1, 0], 1, rfl⟩, fun h ↦ ?_⟩
  have h0 := congrFun (DFunLike.congr_fun h ![0, 1]) 0; simp at h0

/-- Negative non-tautology witness on `Fin 2 → R`: over any nontrivial commutative ring `R`, there
exists an element of `isAlt_stdAltFinTwo.transvectionSubgroup` (hence of
`(stdAltFinTwo (R := R)).specialIsometryGroup`) that is not a single symplectic transvection. -/
theorem exists_mem_specialIsometryGroup_not_symplecticTransvection [Nontrivial R] :
    ∃ g ∈ (stdAltFinTwo (R := R)).specialIsometryGroup,
      g ∈ isAlt_stdAltFinTwo.transvectionSubgroup ∧
        ¬ ∃ (v : Fin 2 → R) (c : R), g = isAlt_stdAltFinTwo.symplecticTransvection v c := by
  refine ⟨cycleFinTwo, cycleFinTwo_mem_specialIsometryGroup, ?_, ?_⟩
  · rw [cycleFinTwo_def]
    exact mul_mem (symplecticTransvection_mem_transvectionSubgroup isAlt_stdAltFinTwo _ _)
      (symplecticTransvection_mem_transvectionSubgroup isAlt_stdAltFinTwo _ _)
  · rintro ⟨v, c, h⟩; exact not_exists_symplecticTransvection_eq_cycleFinTwo ⟨v, c, h.symm⟩

/-- Degeneracy witness on `Fin 2 → R`: without nondegeneracy, `transvectionSubgroup` can be a
strict subgroup of `specialIsometryGroup` (for the zero alternating form on `Fin 2 → R` over any
nontrivial commutative ring `R`). -/
theorem transvectionSubgroup_zero_lt_specialIsometryGroup [Nontrivial R] :
    (isAlt_zero (R := R) (M := Fin 2 → R) :
        (0 : BilinForm R (Fin 2 → R)).IsAlt).transvectionSubgroup <
      (0 : BilinForm R (Fin 2 → R)).specialIsometryGroup := by
  refine lt_of_le_of_ne (transvectionSubgroup_le_specialIsometryGroup _) fun h ↦ ?_
  rw [transvectionSubgroup_zero_eq_bot] at h
  let g := isAlt_stdAltFinTwo.symplecticTransvection (![(1 : R), 0]) 1
  have hg_det : LinearEquiv.det g = 1 := det_symplecticTransvection isAlt_stdAltFinTwo _ _
  have hg_mem : g ∈ (0 : BilinForm R (Fin 2 → R)).specialIsometryGroup :=
    mem_specialIsometryGroup_iff.mpr ⟨by simp, hg_det⟩
  rw [← h, Subgroup.mem_bot] at hg_mem
  have h0 := congrFun (DFunLike.congr_fun hg_mem ![0, 1]) 0; simp [g] at h0

end Witnesses

section Field

variable {K : Type*} [Field K]

section ArbitraryDim

variable {V : Type*} [AddCommGroup V] [Module K V] {B : BilinForm K V}

/-- If `B x y ≠ 0`, the single symplectic transvection `τ_{y - x, (B y x)⁻¹}` sends `x` to `y`. -/
theorem symplecticTransvection_sub_inv_apply (hB : B.IsAlt) {x y : V} (hxy : B x y ≠ 0) :
    hB.symplecticTransvection (y - x) (B y x)⁻¹ x = y := by
  have hyx : B y x ≠ 0 := by rw [← hB.neg_eq x y, neg_ne_zero]; exact hxy
  have hsub : B (y - x) x = B y x := by simp [hB.self_eq_zero x]
  rw [symplecticTransvection_apply, hsub, inv_mul_cancel₀ hyx, one_smul, add_sub_cancel]

/-- Characteristic-free hyperplane-avoidance lemma: for any left-separating alternating `K`-bilinear
form `B` and any nonzero vectors `x, y ∈ V`, there exists `z ∈ V` with `B x z ≠ 0` and `B z y ≠ 0`.
-/
theorem exists_apply_ne_zero_and_apply_ne_zero (hB : B.IsAlt) (hsep : B.SeparatingLeft)
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ z : V, B x z ≠ 0 ∧ B z y ≠ 0 := by
  obtain ⟨w, hxw⟩ : ∃ w, B x w ≠ 0 := by by_contra! h; exact hx (hsep x h)
  obtain ⟨u, hyu⟩ : ∃ u, B y u ≠ 0 := by by_contra! h; exact hy (hsep y h)
  by_cases hwy : B w y ≠ 0
  · exact ⟨w, hxw, hwy⟩
  push Not at hwy
  by_cases hxu : B x u ≠ 0
  · exact ⟨u, hxu, fun huy ↦ hyu (hB.eq_iff.mp huy)⟩
  push Not at hxu
  refine ⟨u + w, ?_, ?_⟩
  · rw [map_add, hxu, zero_add]; exact hxw
  · rw [map_add, LinearMap.add_apply, hwy, add_zero]
    exact fun huy ↦ hyu (hB.eq_iff.mp huy)

/-- For any left-separating alternating `K`-bilinear form `B` over an arbitrary field `K` and any
nonzero vectors `x, y ∈ V`, a product of two symplectic transvections sends `x` to `y`. -/
theorem exists_mul_symplecticTransvection_apply_eq (hB : B.IsAlt) (hsep : B.SeparatingLeft)
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ (v₁ v₂ : V) (c₁ c₂ : K),
      (hB.symplecticTransvection v₁ c₁ * hB.symplecticTransvection v₂ c₂) x = y := by
  obtain ⟨z, hxz, hzy⟩ := exists_apply_ne_zero_and_apply_ne_zero hB hsep hx hy
  refine ⟨y - z, z - x, (B y z)⁻¹, (B z x)⁻¹, ?_⟩
  rw [mul_apply_eq_comp, symplecticTransvection_sub_inv_apply hB hxz,
    symplecticTransvection_sub_inv_apply hB hzy]

/-- Transitivity of `hB.transvectionSubgroup` on nonzero vectors of a left-separating alternating
space over an arbitrary field. -/
theorem exists_mem_transvectionSubgroup_apply_eq (hB : B.IsAlt) (hsep : B.SeparatingLeft)
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g ∈ hB.transvectionSubgroup, g x = y := by
  obtain ⟨v₁, v₂, c₁, c₂, hxy⟩ := exists_mul_symplecticTransvection_apply_eq hB hsep hx hy
  exact ⟨hB.symplecticTransvection v₁ c₁ * hB.symplecticTransvection v₂ c₂,
    mul_mem (symplecticTransvection_mem_transvectionSubgroup hB v₁ c₁)
      (symplecticTransvection_mem_transvectionSubgroup hB v₂ c₂), hxy⟩

private def transvectionWordProd (hB : B.IsAlt) : List (V × K) → (V ≃ₗ[K] V)
  | [] => 1
  | (v, c) :: L => hB.symplecticTransvection v c * transvectionWordProd hB L

private lemma transvectionWordProd_eq_map_prod (hB : B.IsAlt) (L : List (V × K)) :
    transvectionWordProd hB L = (L.map fun p ↦ hB.symplecticTransvection p.1 p.2).prod := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨v, c⟩; simp only [transvectionWordProd, List.map_cons, List.prod_cons, ih]

private lemma transvectionWordProd_mem (hB : B.IsAlt) (L : List (V × K)) :
    transvectionWordProd hB L ∈ hB.transvectionSubgroup := by
  induction L with
  | nil => exact one_mem _
  | cons p L ih =>
    rcases p with ⟨v, c⟩; exact mul_mem (symplecticTransvection_mem_transvectionSubgroup hB v c) ih

/-- Given two hyperbolic pairs `(e₁, f₁)` and `(e₂, f₂)` (`B e₁ f₁ = 1` and `B e₂ f₂ = 1`) of a
left-separating alternating space over an arbitrary field `K`, a product of at most four symplectic
transvections sends `e₁` to `e₂` and `f₁` to `f₂`. -/
theorem exists_list_symplecticTransvection_hyperbolic_pair (hB : B.IsAlt) (hsep : B.SeparatingLeft)
    {e₁ f₁ e₂ f₂ : V} (h₁ : B e₁ f₁ = 1) (h₂ : B e₂ f₂ = 1) :
    ∃ L : List (V × K), L.length ≤ 4 ∧
      (L.map fun p ↦ hB.symplecticTransvection p.1 p.2).prod e₁ = e₂ ∧
      (L.map fun p ↦ hB.symplecticTransvection p.1 p.2).prod f₁ = f₂ := by
  have he₁ : e₁ ≠ 0 := by rintro rfl; simp at h₁
  have he₂ : e₂ ≠ 0 := by rintro rfl; simp at h₂
  obtain ⟨v₁, v₂, c₁, c₂, he⟩ := exists_mul_symplecticTransvection_apply_eq hB hsep he₁ he₂
  let g₁ := hB.symplecticTransvection v₁ c₁ * hB.symplecticTransvection v₂ c₂
  have hg₁_mem : g₁ ∈ B.isometryGroup :=
    mul_mem (symplecticTransvection_mem_isometryGroup hB v₁ c₁)
      (symplecticTransvection_mem_isometryGroup hB v₂ c₂)
  let f' := g₁ f₁
  have hef' : B e₂ f' = 1 := by rw [← he, mem_isometryGroup_iff.mp hg₁_mem e₁ f₁, h₁]
  by_cases hff : B f' f₂ ≠ 0
  · let w := f₂ - f'
    let d := (B f₂ f')⁻¹
    refine ⟨[(w, d), (v₁, c₁), (v₂, c₂)], by simp, ?_, ?_⟩
    · rw [← transvectionWordProd_eq_map_prod]
      change (hB.symplecticTransvection w d * (g₁ * 1)) e₁ = e₂
      rw [mul_one, mul_apply_eq_comp, he, symplecticTransvection_apply_eq_self hB]
      rw [map_sub, LinearMap.sub_apply, ← hB.neg_eq e₂ f₂, ← hB.neg_eq e₂ f', h₂, hef', sub_self]
    · rw [← transvectionWordProd_eq_map_prod]
      change (hB.symplecticTransvection w d * (g₁ * 1)) f₁ = f₂
      rw [mul_one, mul_apply_eq_comp]; exact symplecticTransvection_sub_inv_apply hB hff
  · push Not at hff
    let f'' := hB.symplecticTransvection e₂ 1 f'
    have hf'' : f'' = f' + e₂ := by simp [f'', hef']
    have hef'' : B e₂ f'' = 1 := by simp [hf'', hef', hB.self_eq_zero e₂]
    have hff'' : B f'' f₂ ≠ 0 := by
      rw [hf'', map_add, LinearMap.add_apply, hff, zero_add, h₂]; exact one_ne_zero
    let w := f₂ - f''
    let d := (B f₂ f'')⁻¹
    refine ⟨[(w, d), (e₂, 1), (v₁, c₁), (v₂, c₂)], by simp, ?_, ?_⟩
    · rw [← transvectionWordProd_eq_map_prod]
      change (hB.symplecticTransvection w d *
        (hB.symplecticTransvection e₂ 1 * (g₁ * 1))) e₁ = e₂
      rw [mul_one, mul_apply_eq_comp, mul_apply_eq_comp, he,
        symplecticTransvection_apply_eq_self hB _ (hB.self_eq_zero e₂),
        symplecticTransvection_apply_eq_self hB]
      rw [map_sub, LinearMap.sub_apply, ← hB.neg_eq e₂ f₂, ← hB.neg_eq e₂ f'', h₂, hef'', sub_self]
    · rw [← transvectionWordProd_eq_map_prod]
      change (hB.symplecticTransvection w d *
        (hB.symplecticTransvection e₂ 1 * (g₁ * 1))) f₁ = f₂
      rw [mul_one, mul_apply_eq_comp, mul_apply_eq_comp]
      exact symplecticTransvection_sub_inv_apply hB hff''

/-- Transitivity of `hB.transvectionSubgroup` on hyperbolic pairs `(e₁, f₁)` and `(e₂, f₂)`
satisfying `B e₁ f₁ = 1` and `B e₂ f₂ = 1`. -/
theorem exists_mem_transvectionSubgroup_hyperbolic_pair (hB : B.IsAlt) (hsep : B.SeparatingLeft)
    {e₁ f₁ e₂ f₂ : V} (h₁ : B e₁ f₁ = 1) (h₂ : B e₂ f₂ = 1) :
    ∃ g ∈ hB.transvectionSubgroup, g e₁ = e₂ ∧ g f₁ = f₂ := by
  obtain ⟨L, -, he, hf⟩ := exists_list_symplecticTransvection_hyperbolic_pair hB hsep h₁ h₂
  rw [← transvectionWordProd_eq_map_prod] at he hf
  exact ⟨transvectionWordProd hB L, transvectionWordProd_mem hB L, he, hf⟩

end ArbitraryDim

private noncomputable def liftOrthogonalAut {V : Type*} [AddCommGroup V] [Module K V]
    {P Z : Submodule K V} (hc : IsCompl P Z) : (Z ≃ₗ[K] Z) →* (V ≃ₗ[K] V) :=
  (LinearEquiv.autCongr (Submodule.prodEquivOfIsCompl P Z hc) : _ →* _).comp
    { toFun := fun g ↦ LinearEquiv.prodCongr (LinearEquiv.refl K P) g
      map_one' := by ext x <;> rfl
      map_mul' := fun g₁ g₂ ↦ by ext x <;> rfl }

private lemma liftOrthogonalAut_apply_left {V : Type*} [AddCommGroup V] [Module K V]
    {P Z : Submodule K V} (hc : IsCompl P Z) (g : Z ≃ₗ[K] Z) {p : V} (hp : p ∈ P) :
    liftOrthogonalAut hc g p = p := by
  let E := Submodule.prodEquivOfIsCompl P Z hc
  have hsymm : E.symm p = (⟨p, hp⟩, 0) := E.symm_apply_eq.mpr (by simp [E])
  simp [liftOrthogonalAut, E, hsymm]

private lemma liftOrthogonalAut_apply_right {V : Type*} [AddCommGroup V] [Module K V]
    {P Z : Submodule K V} (hc : IsCompl P Z) (g : Z ≃ₗ[K] Z) (z : Z) :
    liftOrthogonalAut hc g z.val = (g z).val := by
  let E := Submodule.prodEquivOfIsCompl P Z hc
  have hsymm : E.symm z.val = (0, z) := E.symm_apply_eq.mpr (by simp [E])
  simp [liftOrthogonalAut, E, hsymm]

private lemma liftOrthogonalAut_symplecticTransvection {V : Type*} [AddCommGroup V] [Module K V]
    {B : BilinForm K V} (hB : B.IsAlt) {P : Submodule K V}
    (hc : IsCompl P (B.orthogonal P))
    (hZ_alt : (B.restrict (B.orthogonal P)).IsAlt)
    (w : B.orthogonal P) (c : K) :
    liftOrthogonalAut hc (hZ_alt.symplecticTransvection w c) =
      hB.symplecticTransvection w.val c := by
  ext x
  obtain ⟨p, hp, z, hz, rfl⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top (x := x))
  rw [map_add, map_add, liftOrthogonalAut_apply_left hc _ hp,
    liftOrthogonalAut_apply_right hc _ ⟨z, hz⟩]
  have hwp : B w.val p = 0 := hB.isRefl p w.val (mem_orthogonal_iff.mp w.property p hp)
  rw [symplecticTransvection_apply_eq_self hB c hwp]; simp

private theorem transvectionSubgroup_eq_isometryGroup_aux (n : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      finrank K V = n → ∀ (B : BilinForm K V) (hB : B.IsAlt), B.Nondegenerate →
      hB.transvectionSubgroup = B.isometryGroup := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn B hB hnd
  refine le_antisymm (transvectionSubgroup_le_isometryGroup hB) fun g hg ↦ ?_
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [Subsingleton.elim g 1]; exact one_mem _
  obtain ⟨e, he0⟩ := exists_ne (0 : V)
  obtain ⟨w, hwe⟩ : ∃ w, B w e ≠ 0 := by by_contra! h; exact he0 (hnd.2 e h)
  let f := (B w e)⁻¹ • w
  have hfe : B f e = 1 := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hwe]
  have hgfe : B (g f) (g e) = 1 := by rw [mem_isometryGroup_iff.mp hg f e, hfe]
  obtain ⟨h, hh_mem, hgf, hge⟩ :=
    exists_mem_transvectionSubgroup_hyperbolic_pair hB hnd.1 hfe hgfe
  let u := h⁻¹ * g
  have hu_iso : u ∈ B.isometryGroup :=
    mul_mem (inv_mem (transvectionSubgroup_le_isometryGroup hB hh_mem)) hg
  have hue : u e = e := by
    have : h (u e) = h e := by rw [← mul_apply_eq_comp, mul_inv_cancel_left, hge]
    exact h.injective this
  have huf : u f = f := by
    have : h (u f) = h f := by rw [← mul_apply_eq_comp, mul_inv_cancel_left, hgf]
    exact h.injective this
  let P := span K {e, f}
  let Z := B.orthogonal P
  have huP : ∀ p ∈ P, u p = p := by
    intro p hp; obtain ⟨a, b, rfl⟩ := mem_span_pair.mp hp; simp [hue, huf]
  have huZ : ∀ z ∈ Z, u z ∈ Z := by
    intro z hz; rw [mem_orthogonal_iff] at hz ⊢; intro p hp
    rw [← huP p hp, mem_isometryGroup_iff.mp hu_iso p z]; exact hz p hp
  have huZ_symm : ∀ z ∈ Z, u.symm z ∈ Z := by
    intro z hz; rw [mem_orthogonal_iff] at hz ⊢; intro p hp
    rw [← mem_isometryGroup_iff.mp hu_iso p (u.symm z), huP p hp, u.apply_symm_apply]
    exact hz p hp
  let uZ : Z ≃ₗ[K] Z :=
    { toFun := fun z ↦ ⟨u z.val, huZ z.val z.property⟩
      invFun := fun z ↦ ⟨u.symm z.val, huZ_symm z.val z.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add u x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (map_smul u r x.val)
      left_inv := fun x ↦ Subtype.ext (u.symm_apply_apply x.val)
      right_inv := fun x ↦ Subtype.ext (u.apply_symm_apply x.val) }
  have hZ_alt : (B.restrict Z).IsAlt := fun z ↦ hB.self_eq_zero z.val
  have hZ_nd : (B.restrict Z).Nondegenerate :=
    hB.restrict_nondegenerate_orthogonal_span_pair hfe hnd
  have huZ_iso : uZ ∈ (B.restrict Z).isometryGroup := by
    rw [mem_isometryGroup_iff]; intro x y; exact mem_isometryGroup_iff.mp hu_iso x.val y.val
  have hef : B e f ≠ 0 := fun h ↦ one_ne_zero (hfe.symm.trans (hB.isRefl e f h))
  have hZ_dim : finrank K Z + 2 = n := hn ▸ hB.finrank_orthogonal_span_pair_add_two hef
  have hZ_eq := ih (finrank K Z) (by omega) Z rfl (B.restrict Z) hZ_alt hZ_nd
  rw [← hZ_eq] at huZ_iso
  have hc : IsCompl P Z := hB.isCompl_span_pair_orthogonal hfe
  have hu_lift : liftOrthogonalAut hc uZ = u := by
    ext x
    obtain ⟨p, hp, z, hz, rfl⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top (x := x))
    rw [map_add, map_add, liftOrthogonalAut_apply_left hc uZ hp, huP p hp,
      liftOrthogonalAut_apply_right hc uZ ⟨z, hz⟩]
    rfl
  have hmap_le :
      hZ_alt.transvectionSubgroup.map (liftOrthogonalAut hc) ≤ hB.transvectionSubgroup := by
    rw [Subgroup.map_le_iff_le_comap]
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨w', c, rfl⟩
    change liftOrthogonalAut hc (hZ_alt.symplecticTransvection w' c) ∈ hB.transvectionSubgroup
    rw [liftOrthogonalAut_symplecticTransvection hB hc hZ_alt w' c]
    exact symplecticTransvection_mem_transvectionSubgroup hB w'.val c
  have hu_mem : u ∈ hB.transvectionSubgroup := hmap_le ⟨uZ, huZ_iso, hu_lift⟩
  have hgu : g = h * u := by simp [u]
  rw [hgu]; exact mul_mem hh_mem hu_mem

section FiniteDimensional

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {B : BilinForm K V}

/-- Artin's theorem: on a finite-dimensional vector space `V` over an arbitrary field `K` equipped
with a nondegenerate alternating bilinear form `B`, the subgroup generated by all symplectic
transvections equals the full symplectic isometry group `B.isometryGroup`. -/
theorem transvectionSubgroup_eq_isometryGroup (hB : B.IsAlt) (hnd : B.Nondegenerate) :
    hB.transvectionSubgroup = B.isometryGroup :=
  transvectionSubgroup_eq_isometryGroup_aux (finrank K V) V rfl B hB hnd

/-- On a finite-dimensional nondegenerate alternating bilinear space over an arbitrary field, the
full symplectic isometry group `B.isometryGroup` equals the determinant-one special isometry group
`B.specialIsometryGroup`. -/
theorem isometryGroup_eq_specialIsometryGroup_of_isAlt (hB : B.IsAlt) (hnd : B.Nondegenerate) :
    B.isometryGroup = B.specialIsometryGroup :=
  le_antisymm
    (transvectionSubgroup_eq_isometryGroup hB hnd ▸
      transvectionSubgroup_le_specialIsometryGroup hB)
    (specialIsometryGroup_le_isometryGroup B)

/-- On a finite-dimensional nondegenerate alternating bilinear space over an arbitrary field, the
subgroup generated by symplectic transvections equals `B.specialIsometryGroup`. -/
theorem transvectionSubgroup_eq_specialIsometryGroup (hB : B.IsAlt) (hnd : B.Nondegenerate) :
    hB.transvectionSubgroup = B.specialIsometryGroup :=
  (transvectionSubgroup_eq_isometryGroup hB hnd).trans
    (isometryGroup_eq_specialIsometryGroup_of_isAlt hB hnd)

/-- Every symplectic automorphism of a finite-dimensional nondegenerate alternating bilinear space
over a field has determinant `1`. -/
theorem det_eq_one_of_mem_isometryGroup_of_isAlt (hB : B.IsAlt) (hnd : B.Nondegenerate)
    {g : V ≃ₗ[K] V} (hg : g ∈ B.isometryGroup) :
    LinearEquiv.det g = 1 :=
  (mem_specialIsometryGroup_iff.mp
    ((isometryGroup_eq_specialIsometryGroup_of_isAlt hB hnd) ▸ hg)).2

end FiniteDimensional

end Field

end LinearMap.BilinForm
