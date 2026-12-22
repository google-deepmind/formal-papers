module

public import PaperLib.Algebra.Star.Sesquilinear
public import Mathlib.Basic.Complex.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.Balance

import PaperLib.LinearAlgebra.SesquilinearForm.PosDef

/-!
# `ε`-Hermitian Sesquilinear Forms, Characteristic-Free Polarization, and Orthogonal Diagonalization

This module develops Dieudonné–Taylor `ε`-Hermitian sesquilinear forms (`σ (B x y) = ε * B y x`),
their permanence properties, Hilbert-90 unit rescaling, reflexivity and one-sided nondegeneracy,
involutive scalar rigidity (`σ ε * ε = 1`), star-semilinear balancing bridges, involutive basis and
Gram-matrix criteria, characteristic-free diagonal polarization when `σ ≠ RingHom.id R`, orthogonal
basis nondegeneracy over integral domains, explicit unit-norm orthogonal line projections
`LinearMap.sesqLineProj`, characteristic-free orthogonal diagonalization of `σ`-symmetric forms over
arbitrary fields with `σ ≠ RingHom.id K`, and concrete nontrivial witnesses together with the
characteristic-`2` hyperbolic plane sharpness counterexample when `σ = RingHom.id (ZMod 2)`.

## Main declarations

* `LinearMap.IsEpsilonHermitian`: predicate `∀ x y, σ (B x y) = ε * B y x` on a `σ`-sesquilinear
  form `B : M →ₛₗ[σ] M →ₗ[R] R`, with `isEpsilonHermitian_one_iff` (`B.IsSymm`) and
  `isEpsilonHermitian_neg_one_iff` (`B.IsSkewHermitian`).
* `LinearMap.IsEpsilonHermitian.units_smul`, `LinearMap.IsEpsilonHermitian.involutive_mul_eq_one`,
  `LinearMap.IsEpsilonHermitian.balance`, `LinearMap.isEpsilonHermitian_iff_basis`,
  `LinearMap.isEpsilonHermitian_iff_map_toMatrix₂_eq_smul_transpose`: Hilbert-90 unit cocycle
  rescaling, involutive norm constraint `σ ε * ε = 1`, `LinearMap.balance` preservation when
  `ε * ε = 1`, and involutive basis / Gram-matrix criteria.
* `LinearMap.IsAlt.eq_zero_of_ne_id`, `LinearMap.ext_diag_iff_of_ne_id`,
  `LinearMap.exists_apply_self_ne_zero_of_ne_id`: characteristic-free diagonal polarization of
  `σ`-sesquilinear forms over integral domains whenever `σ ≠ RingHom.id R`.
* `LinearMap.IsOrthoᵢ.separatingLeft_of_injective`,
  `LinearMap.IsOrthoᵢ.separatingRight_of_injective`,
  `LinearMap.IsOrthoᵢ.nondegenerate_of_injective`: nondegeneracy of `(σ₁, σ₂)`-sesquilinear maps
  admitting an anisotropic orthogonal basis over an integral domain.
* `LinearMap.sesqLineProj`, `LinearMap.isCompl_span_singleton_orthogonalBilin_of_isUnit`,
  `LinearMap.isCompl_span_singleton_orthogonalBilin`: explicit unit-norm orthogonal line projection
  `v ↦ (↑hx.unit⁻¹ * B x v) • x` and internal direct-sum splitting `M = (R ∙ x) ⊕ (R ∙ x)⊥`.
* `LinearMap.IsSymm.exists_isOrthoᵢ_finBasis_of_ne_id`: characteristic-free orthogonal
  diagonalization of finite-dimensional `σ`-symmetric sesquilinear forms when `σ ≠ RingHom.id K`.
* `LinearMap.f2HyperbolicBilin`, `LinearMap.not_exists_isOrthoᵢ_basis_f2HyperbolicBilin`:
  characteristic-`2` hyperbolic symmetric bilinear counterexample on `Fin 2 → ZMod 2` when
  `σ = RingHom.id (ZMod 2)`, alongside nontrivial complex witnesses on `Fin 2 → ℂ`.
-/

@[expose] public section

open scoped Matrix

namespace LinearMap

/-! ### Section 1: `ε`-Hermitian Sesquilinear Forms, Permanence, Rigidity, and Gram Criteria -/

section CommSemiring

variable {R M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] {σ : R →+* R}

/-- Given `ε : R` and a ring endomorphism `σ : R →+* R`, a `σ`-sesquilinear form
`B : M →ₛₗ[σ] M →ₗ[R] R` (`σ`-semilinear in its first argument and `R`-linear in its second) is
*`ε`-Hermitian* if `σ (B x y) = ε * B y x` for all `x, y : M`. -/
def IsEpsilonHermitian (B : M →ₛₗ[σ] M →ₗ[R] R) (ε : R) : Prop :=
  ∀ x y : M, σ (B x y) = ε * B y x

/-- Unfolding lemma for `IsEpsilonHermitian`. -/
theorem isEpsilonHermitian_def (B : M →ₛₗ[σ] M →ₗ[R] R) (ε : R) :
    B.IsEpsilonHermitian ε = ∀ x y : M, σ (B x y) = ε * B y x := rfl

/-- Characterization of `B.IsEpsilonHermitian ε` as pointwise `ε`-Hermitian symmetry
`σ (B x y) = ε * B y x`. -/
@[grind =]
theorem isEpsilonHermitian_iff {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R} :
    B.IsEpsilonHermitian ε ↔ ∀ x y : M, σ (B x y) = ε * B y x := Iff.rfl

/-- A `σ`-sesquilinear form `B` is `1`-Hermitian iff `B` is `σ`-symmetric (`B.IsSymm`). -/
@[simp]
theorem isEpsilonHermitian_one_iff {B : M →ₛₗ[σ] M →ₗ[R] R} :
    B.IsEpsilonHermitian 1 ↔ B.IsSymm := by
  rw [isEpsilonHermitian_iff, isSymm_def]
  simp only [one_mul]

/-- The zero `σ`-sesquilinear form is `ε`-Hermitian for every scalar `ε : R`. -/
theorem isEpsilonHermitian_zero (ε : R) : (0 : M →ₛₗ[σ] M →ₗ[R] R).IsEpsilonHermitian ε :=
  fun _ _ ↦ by simp

namespace IsEpsilonHermitian

/-- Pointwise `ε`-Hermitian symmetry `σ (B x y) = ε * B y x`. -/
theorem eq {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R} (hB : B.IsEpsilonHermitian ε) (x y : M) :
    σ (B x y) = ε * B y x := hB x y

/-- Every diagonal value `B x x` of an `ε`-Hermitian form satisfies `σ (B x x) = ε * B x x`. -/
theorem apply_self {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R} (hB : B.IsEpsilonHermitian ε) (x : M) :
    σ (B x x) = ε * B x x := hB x x

/-- The sum of two `ε`-Hermitian `σ`-sesquilinear forms is `ε`-Hermitian. -/
protected theorem add {B₁ B₂ : M →ₛₗ[σ] M →ₗ[R] R} {ε : R}
    (h₁ : B₁.IsEpsilonHermitian ε) (h₂ : B₂.IsEpsilonHermitian ε) :
    (B₁ + B₂).IsEpsilonHermitian ε := fun x y ↦ by
  simp only [LinearMap.add_apply, map_add, h₁.eq x y, h₂.eq x y, mul_add]

/-- Restricting an `ε`-Hermitian form to any `R`-submodule `W ≤ M` preserves `ε`-Hermiticity. -/
theorem domRestrict {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R}
    (hB : B.IsEpsilonHermitian ε) (W : Submodule R M) :
    (B.domRestrict₁₂ W W).IsEpsilonHermitian ε := fun x y ↦ hB x y

/-- Pulling back an `ε`-Hermitian form `B` along an `R`-linear map `f : M' →ₗ[R] M` in both
variables (`(B.comp f).compl₂ f`) preserves `ε`-Hermiticity. -/
theorem compl₁₂ {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R}
    (hB : B.IsEpsilonHermitian ε) (f : M' →ₗ[R] M) :
    ((B.comp f).compl₂ f).IsEpsilonHermitian ε := fun x y ↦ hB (f x) (f y)

/-- Scaling an `ε`-Hermitian form by `c : R` fixed by `σ` (`σ c = c`) preserves `ε`-Hermiticity. -/
theorem smul_of_map_eq {B : M →ₛₗ[σ] M →ₗ[R] R} {ε c : R}
    (hB : B.IsEpsilonHermitian ε) (hc : σ c = c) :
    (c • B).IsEpsilonHermitian ε := fun x y ↦ by
  simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, hc, hB.eq x y, mul_left_comm]

/-- **Hilbert-90 unit rescaling**: for any unit `u : Rˣ` and any `ε`-Hermitian form `B`, the
rescaled form `(u : R) • B` is `(σ u * ↑u⁻¹ * ε)`-Hermitian. -/
theorem units_smul {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R}
    (hB : B.IsEpsilonHermitian ε) (u : Rˣ) :
    ((u : R) • B).IsEpsilonHermitian (σ u * ↑u⁻¹ * ε) := fun x y ↦ by
  simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, hB.eq x y]
  calc σ u * (ε * B y x)
      = (σ u * (↑u⁻¹ * u)) * (ε * B y x) := by rw [u.inv_mul, mul_one]
    _ = σ u * ↑u⁻¹ * ε * (u * B y x) := by ring

/-- If left multiplication by `ε` on `R` is injective (`IsLeftRegular ε`), every `ε`-Hermitian
form is reflexive (`B x y = 0 → B y x = 0`). -/
theorem isRefl {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R}
    (hB : B.IsEpsilonHermitian ε) (hε : IsLeftRegular ε) : B.IsRefl := fun x y hxy ↦
  hε <| by
    calc ε * B y x = σ (B x y) := (hB.eq x y).symm
      _ = 0 := by rw [hxy, map_zero]
      _ = ε * 0 := (mul_zero ε).symm

/-- If `ε` is a unit in `R`, every `ε`-Hermitian form is reflexive. -/
theorem isRefl_of_isUnit {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R}
    (hB : B.IsEpsilonHermitian ε) (hε : IsUnit ε) : B.IsRefl :=
  hB.isRefl hε.isRegular.left

/-- When `IsLeftRegular ε`, the left and right kernels of an `ε`-Hermitian form coincide:
`LinearMap.ker B.flip = LinearMap.ker B`. -/
theorem ker_flip_eq_ker {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R}
    (hB : B.IsEpsilonHermitian ε) (hε : IsLeftRegular ε) :
    LinearMap.ker B.flip = LinearMap.ker B :=
  (hB.isRefl hε).ker_flip

/-- When `IsLeftRegular ε`, a `σ`-sesquilinear `ε`-Hermitian form is nondegenerate if and only if
it is left-separating (`B.SeparatingLeft`). -/
theorem nondegenerate_iff_separatingLeft {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R}
    (hB : B.IsEpsilonHermitian ε) (hε : IsLeftRegular ε) :
    B.Nondegenerate ↔ B.SeparatingLeft :=
  (hB.isRefl hε).nondegenerate_iff_separatingLeft_sesq

/-- When `IsLeftRegular ε`, a `σ`-sesquilinear `ε`-Hermitian form is nondegenerate if and only if
it is right-separating (`B.SeparatingRight`). -/
theorem nondegenerate_iff_separatingRight {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R}
    (hB : B.IsEpsilonHermitian ε) (hε : IsLeftRegular ε) :
    B.Nondegenerate ↔ B.SeparatingRight :=
  (hB.isRefl hε).nondegenerate_iff_separatingRight_sesq

/-- **Involutive scalar identity**: if `σ` is involutive and `B` is `ε`-Hermitian, then
`(σ ε * ε) * B x y = B x y` for all `x, y : M`. -/
theorem involutive_mul_apply_eq {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R}
    (hB : B.IsEpsilonHermitian ε) (hσ : Function.Involutive σ) (x y : M) :
    (σ ε * ε) * B x y = B x y := by
  calc (σ ε * ε) * B x y
      = σ ε * (ε * B x y) := mul_assoc _ _ _
    _ = σ ε * σ (B y x) := by rw [← hB.eq y x]
    _ = σ (ε * B y x) := (map_mul σ _ _).symm
    _ = σ (σ (B x y)) := by rw [← hB.eq x y]
    _ = B x y := hσ (B x y)

end IsEpsilonHermitian

/-- Transport of `IsEpsilonHermitian` across an `R`-linear equivalence `e : M' ≃ₗ[R] M`. -/
theorem isEpsilonHermitian_compl₁₂_equiv_iff {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R} (e : M' ≃ₗ[R] M) :
    ((B.comp e.toLinearMap).compl₂ e.toLinearMap).IsEpsilonHermitian ε ↔
      B.IsEpsilonHermitian ε :=
  ⟨fun h x y ↦ by simpa using h (e.symm x) (e.symm y), fun h ↦ h.compl₁₂ e.toLinearMap⟩

/-- **Involutive basis criterion**: when `σ` is involutive and `b : Module.Basis ι R M` is an
`R`-basis of `M`, `B` is `ε`-Hermitian if and only if `σ (B (b i) (b j)) = ε * B (b j) (b i)` for
all `i, j : ι`. -/
theorem isEpsilonHermitian_iff_basis {ι : Type*} {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R}
    (hσ : Function.Involutive σ) (b : Module.Basis ι R M) :
    B.IsEpsilonHermitian ε ↔ ∀ i j : ι, σ (B (b i) (b j)) = ε * B (b j) (b i) where
  mp h i j := h (b i) (b j)
  mpr h x y := by
    obtain ⟨fx, tx, ix, -, hx⟩ := Submodule.mem_span_iff_exists_finset_subset.1
      (by simp : x ∈ Submodule.span R (Set.range b))
    obtain ⟨fy, ty, iy, -, hy⟩ := Submodule.mem_span_iff_exists_finset_subset.1
      (by simp : y ∈ Submodule.span R (Set.range b))
    rw [← hx, ← hy]
    simp only [map_sum, LinearMap.map_smulₛₗ, map_smul, coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ h₁ ↦ Finset.sum_congr rfl fun b₂ h₂ ↦ ?_
    obtain ⟨i, rfl⟩ := ix h₁
    obtain ⟨j, rfl⟩ := iy h₂
    rw [hσ (fx (b i)), h i j]
    ring

/-- **Involutive Gram-matrix criterion**: when `σ` is involutive and `b : Module.Basis ι R M` is a
finite `R`-basis of `M`, `B` is `ε`-Hermitian if and only if its Gram matrix `G = toMatrix₂ b b B`
satisfies `G.map σ = ε • Gᵀ`. -/
theorem isEpsilonHermitian_iff_map_toMatrix₂_eq_smul_transpose
    {ι : Type*} [Fintype ι] [DecidableEq ι] {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R}
    (hσ : Function.Involutive σ) (b : Module.Basis ι R M) :
    B.IsEpsilonHermitian ε ↔ (toMatrix₂ b b B).map σ = ε • (toMatrix₂ b b B)ᵀ := by
  rw [isEpsilonHermitian_iff_basis hσ b, ← Matrix.ext_iff]
  simp [Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]

end CommSemiring

section StarSemiring

variable {R M : Type*} [CommSemiring R] [StarRing R] [AddCommMonoid M] [Module R M]

/-- **Balancing preserves involutive `ε`-Hermitian symmetry**: for a star-sesquilinear form
`H : M →ₗ⋆[R] M →ₗ[R] R` and a star-semilinear endomorphism `K : M →ₗ⋆[R] M`, if `H` is
`ε`-Hermitian and `ε * ε = 1`, then `H.balance K` is again `ε`-Hermitian. -/
theorem IsEpsilonHermitian.balance {H : M →ₗ⋆[R] M →ₗ[R] R} {ε : R}
    (hH : H.IsEpsilonHermitian ε) (hε : ε * ε = 1) (K : M →ₛₗ[starRingEnd R] M) :
    (H.balance K).IsEpsilonHermitian ε := fun x y ↦ by
  rw [balance_apply, balance_apply, map_add, starRingEnd_self_apply]
  have hxy : starRingEnd R (H x y) = ε * H y x := hH x y
  have hK : starRingEnd R (H (K y) (K x)) = ε * H (K x) (K y) := hH (K y) (K x)
  calc starRingEnd R (H x y) + H (K x) (K y)
      = ε * H y x + (ε * ε) * H (K x) (K y) := by rw [hxy, hε, one_mul]
    _ = ε * H y x + ε * (ε * H (K x) (K y)) := by rw [mul_assoc]
    _ = ε * (H y x + starRingEnd R (H (K y) (K x))) := by rw [← hK, mul_add]

end StarSemiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M] {σ : R →+* R}

/-- Over a commutative star ring `R`, a star-sesquilinear form `B : M →ₗ⋆[R] M →ₗ[R] R` is
`(-1)`-Hermitian if and only if `B` is skew-Hermitian (`B.IsSkewHermitian`). -/
@[simp]
theorem isEpsilonHermitian_neg_one_iff [StarRing R] {B : M →ₗ⋆[R] M →ₗ[R] R} :
    B.IsEpsilonHermitian (-1) ↔ B.IsSkewHermitian := by
  rw [isEpsilonHermitian_iff, isSkewHermitian_iff]
  simp only [starRingEnd_apply, neg_one_mul]

/-- The negation of an `ε`-Hermitian form over a commutative ring is `ε`-Hermitian. -/
protected theorem IsEpsilonHermitian.neg {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R}
    (hB : B.IsEpsilonHermitian ε) : (-B).IsEpsilonHermitian ε := fun x y ↦ by
  simp only [LinearMap.neg_apply, map_neg, hB.eq x y, mul_neg]

/-- The negation `-B` of a `σ`-sesquilinear form is `ε`-Hermitian if and only if `B` is
`ε`-Hermitian. -/
theorem isEpsilonHermitian_neg_iff {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R} :
    (-B).IsEpsilonHermitian ε ↔ B.IsEpsilonHermitian ε :=
  ⟨fun h ↦ neg_neg B ▸ h.neg, IsEpsilonHermitian.neg⟩

/-- The difference of two `ε`-Hermitian forms over a commutative ring is `ε`-Hermitian. -/
protected theorem IsEpsilonHermitian.sub {B₁ B₂ : M →ₛₗ[σ] M →ₗ[R] R} {ε : R}
    (h₁ : B₁.IsEpsilonHermitian ε) (h₂ : B₂.IsEpsilonHermitian ε) :
    (B₁ - B₂).IsEpsilonHermitian ε :=
  sub_eq_add_neg B₁ B₂ ▸ h₁.add h₂.neg

/-- **Involutive norm rigidity**: over an integral domain `R`, if `σ` is involutive and `B ≠ 0` is
an `ε`-Hermitian `σ`-sesquilinear form, then `σ ε * ε = 1`. -/
theorem IsEpsilonHermitian.involutive_mul_eq_one [IsDomain R]
    {B : M →ₛₗ[σ] M →ₗ[R] R} {ε : R}
    (hB : B.IsEpsilonHermitian ε) (hσ : Function.Involutive σ) (hne : B ≠ 0) :
    σ ε * ε = 1 := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : M, B x y ≠ 0 := by
    by_contra! h
    exact hne (ext₂ fun x y ↦ h x y)
  have hmul : (σ ε * ε - 1) * B x y = 0 := by
    rw [sub_mul, one_mul, hB.involutive_mul_apply_eq hσ x y, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hxy)

end CommRing

/-! ### Section 2: Characteristic-Free Diagonal Polarization of `σ`-Sesquilinear Forms -/

section Polarization

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommMonoid M] [Module R M] {σ : R →+* R}

/-- **Characteristic-free vanishing of alternating `σ`-sesquilinear forms**: over an integral
domain `R` (of *any* characteristic, including characteristic `2`) with a non-identity ring
endomorphism `σ ≠ RingHom.id R`, every alternating `σ`-sesquilinear form `B : M →ₛₗ[σ] M →ₗ[R] R`
(`∀ x, B x x = 0`) is identically zero. -/
theorem IsAlt.eq_zero_of_ne_id {B : M →ₛₗ[σ] M →ₗ[R] R}
    (halt : B.IsAlt) (hσ : σ ≠ RingHom.id R) : B = 0 := by
  obtain ⟨α, hα⟩ : ∃ α : R, σ α ≠ α := by
    by_contra! h
    exact hσ (RingHom.ext h)
  refine ext₂ fun x y ↦ ?_
  have hskew : B y x = -B x y := (halt.neg x y).symm
  have hexp : B (α • x + y) (α • x + y) = 0 := halt (α • x + y)
  rw [map_add₂, LinearMap.map_add, LinearMap.map_add, halt (α • x), halt y, zero_add, add_zero,
    map_smulₛₗ₂, map_smul, smul_eq_mul, smul_eq_mul, hskew] at hexp
  have hprod : (σ α - α) * B x y = 0 := by
    calc (σ α - α) * B x y = σ α * B x y + α * (-B x y) := by ring
      _ = 0 := hexp
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hα)

/-- **Characteristic-free diagonal polarization**: over an integral domain `R` with
`σ ≠ RingHom.id R`, any two `σ`-sesquilinear forms `B₁, B₂ : M →ₛₗ[σ] M →ₗ[R] R` are equal if and
only if they agree on the diagonal (`∀ x, B₁ x x = B₂ x x`). -/
theorem ext_diag_iff_of_ne_id {B₁ B₂ : M →ₛₗ[σ] M →ₗ[R] R} (hσ : σ ≠ RingHom.id R) :
    B₁ = B₂ ↔ ∀ x : M, B₁ x x = B₂ x x := by
  refine ⟨fun h x ↦ by rw [h], fun hdiag ↦ ?_⟩
  have halt : (B₁ - B₂).IsAlt := fun x ↦ by
    simp only [LinearMap.sub_apply, hdiag x, sub_self]
  exact sub_eq_zero.mp (halt.eq_zero_of_ne_id hσ)

/-- Over an integral domain `R` with `σ ≠ RingHom.id R`, every nonzero `σ`-sesquilinear form
`B : M →ₛₗ[σ] M →ₗ[R] R` admits an element `x : M` with `B x x ≠ 0`. -/
theorem exists_apply_self_ne_zero_of_ne_id {B : M →ₛₗ[σ] M →ₗ[R] R}
    (hσ : σ ≠ RingHom.id R) (hne : B ≠ 0) : ∃ x : M, B x x ≠ 0 := by
  by_contra! halt
  exact hne (IsAlt.eq_zero_of_ne_id halt hσ)

end Polarization

/-! ### Section 3: Orthogonal Bases, Unit-Norm Line Projections, and Diagonalization -/

section OrthogonalBasisNondegenerate

variable {R M P ι : Type*} [CommSemiring R] [IsDomain R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P] [Module.IsTorsionFree R P]
  {σ₁ σ₂ : R →+* R}

/-- If a `(σ₁, σ₂)`-sesquilinear map `B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P` into an `R`-torsion-free module
`P` over an integral domain `R` admits a pairwise `B`-orthogonal basis `b` with `B (b i) (b i) ≠ 0`
for all `i` and `σ₁` is injective, then `B` is left-separating (`B.SeparatingLeft`). -/
theorem IsOrthoᵢ.separatingLeft_of_injective {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P}
    {b : Module.Basis ι R M} (hb : B.IsOrthoᵢ b) (haniso : ∀ i : ι, B (b i) (b i) ≠ 0)
    (hσ₁ : Function.Injective σ₁) : B.SeparatingLeft := by
  intro m hm
  obtain ⟨c, rfl⟩ := b.repr.symm.surjective m
  rw [LinearEquiv.map_eq_zero_iff]
  ext i
  rw [zero_apply]
  have hbi : B (b.repr.symm c) (b i) = 0 := hm (b i)
  simp_rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum₂, map_smulₛₗ₂] at hbi
  rw [Finset.sum_eq_single i] at hbi
  · have hσ0 : σ₁ (c i) = 0 := (smul_eq_zero.mp hbi).resolve_right (haniso i)
    exact hσ₁ (hσ0.trans (map_zero σ₁).symm)
  · intro j _ hij
    rw [hb hij, smul_zero]
  · intro hi
    rw [Finsupp.notMem_support_iff.mp hi, map_zero, zero_smul]

/-- If a `(σ₁, σ₂)`-sesquilinear map `B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P` into an `R`-torsion-free module
`P` over an integral domain `R` admits a pairwise `B`-orthogonal basis `b` with `B (b i) (b i) ≠ 0`
for all `i` and `σ₂` is injective, then `B` is right-separating (`B.SeparatingRight`). -/
theorem IsOrthoᵢ.separatingRight_of_injective {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P}
    {b : Module.Basis ι R M} (hb : B.IsOrthoᵢ b) (haniso : ∀ i : ι, B (b i) (b i) ≠ 0)
    (hσ₂ : Function.Injective σ₂) : B.SeparatingRight := by
  rw [← flip_separatingLeft]
  exact ((isOrthoᵢ_flip B).mp hb).separatingLeft_of_injective haniso hσ₂

/-- If a `(σ₁, σ₂)`-sesquilinear map `B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P` into an `R`-torsion-free module
`P` over an integral domain `R` admits a pairwise `B`-orthogonal basis `b` with `B (b i) (b i) ≠ 0`
for all `i` and both `σ₁` and `σ₂` are injective, then `B` is nondegenerate. -/
theorem IsOrthoᵢ.nondegenerate_of_injective {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P}
    {b : Module.Basis ι R M} (hb : B.IsOrthoᵢ b) (haniso : ∀ i : ι, B (b i) (b i) ≠ 0)
    (hσ₁ : Function.Injective σ₁) (hσ₂ : Function.Injective σ₂) : B.Nondegenerate :=
  ⟨hb.separatingLeft_of_injective haniso hσ₁, hb.separatingRight_of_injective haniso hσ₂⟩

end OrthogonalBasisNondegenerate

section LineProjectionSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {σ : R →+* R}

/-- **Unit-norm orthogonal line projection**: for any `σ`-sesquilinear form
`B : M →ₛₗ[σ] M →ₗ[R] R` and any element `x : M` whose self-pairing `B x x` is a unit in `R`,
`B.sesqLineProj x hx : Module.End R M` is the `R`-linear endomorphism sending `v` to
`((↑hx.unit⁻¹ : R) * B x v) • x`. Neither symmetry of `B` nor bijectivity of `σ` is needed. -/
noncomputable def sesqLineProj (B : M →ₛₗ[σ] M →ₗ[R] R) (x : M) (hx : IsUnit (B x x)) :
    Module.End R M :=
  ((↑hx.unit⁻¹ : R) • B x).smulRight x

/-- Unfolding lemma for `sesqLineProj`. -/
theorem sesqLineProj_def (B : M →ₛₗ[σ] M →ₗ[R] R) (x : M) (hx : IsUnit (B x x)) :
    B.sesqLineProj x hx = ((↑hx.unit⁻¹ : R) • B x).smulRight x := rfl

/-- Pointwise evaluation formula for `sesqLineProj`. -/
@[simp, grind =]
theorem sesqLineProj_apply (B : M →ₛₗ[σ] M →ₗ[R] R) (x : M) (hx : IsUnit (B x x)) (v : M) :
    B.sesqLineProj x hx v = ((↑hx.unit⁻¹ : R) * B x v) • x := rfl

/-- `B.sesqLineProj x hx` fixes the spanning vector `x`. -/
theorem sesqLineProj_self (B : M →ₛₗ[σ] M →ₗ[R] R) (x : M) (hx : IsUnit (B x x)) :
    B.sesqLineProj x hx x = x := by
  rw [sesqLineProj_apply, hx.val_inv_mul, one_smul]

/-- `B.sesqLineProj x hx` is an idempotent `R`-linear endomorphism (`π ∘ₗ π = π`). -/
@[simp]
theorem sesqLineProj_idem (B : M →ₛₗ[σ] M →ₗ[R] R) (x : M) (hx : IsUnit (B x x)) :
    B.sesqLineProj x hx ∘ₗ B.sesqLineProj x hx = B.sesqLineProj x hx := by
  ext v
  have h1 : B.sesqLineProj x hx v = ((↑hx.unit⁻¹ : R) * B x v) • x := rfl
  rw [LinearMap.comp_apply, h1, map_smul, B.sesqLineProj_self x hx]

/-- The range of `B.sesqLineProj x hx` is the `R`-line `R ∙ x`. -/
@[simp]
theorem range_sesqLineProj (B : M →ₛₗ[σ] M →ₗ[R] R) (x : M) (hx : IsUnit (B x x)) :
    LinearMap.range (B.sesqLineProj x hx) = R ∙ x := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    rw [sesqLineProj_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨x, B.sesqLineProj_self x hx⟩

/-- The kernel of `B.sesqLineProj x hx` is the right orthogonal complement
`(R ∙ x).orthogonalBilin B = {v : M | ∀ y ∈ R ∙ x, B y v = 0}`. -/
@[simp]
theorem ker_sesqLineProj (B : M →ₛₗ[σ] M →ₗ[R] R) (x : M) (hx : IsUnit (B x x)) :
    LinearMap.ker (B.sesqLineProj x hx) = (R ∙ x).orthogonalBilin B := by
  ext v
  rw [LinearMap.mem_ker, Submodule.orthogonalBilin_span_singleton, LinearMap.mem_ker]
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [sesqLineProj_apply, hv, mul_zero, zero_smul]⟩
  have h0 : B x (B.sesqLineProj x hx v) = 0 := by rw [hv, map_zero]
  rw [sesqLineProj_apply, map_smul, smul_eq_mul] at h0
  calc B x v = ((↑hx.unit⁻¹ : R) * B x v) * B x x := by
        rw [mul_comm (↑hx.unit⁻¹ : R) (B x v), mul_assoc, hx.val_inv_mul, mul_one]
    _ = 0 := h0

/-- When `IsUnit (B x x)`, the line `R ∙ x` meets its right orthogonal complement
`(R ∙ x).orthogonalBilin B` trivially (`= ⊥`). -/
theorem span_singleton_inf_orthogonalBilin_eq_bot_of_isUnit
    (B : M →ₛₗ[σ] M →ₗ[R] R) {x : M} (hx : IsUnit (B x x)) :
    (R ∙ x) ⊓ (R ∙ x).orthogonalBilin B = ⊥ := by
  rw [eq_bot_iff]
  rintro y ⟨hy1, hy2⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy1
  have hcx : B x (c • x) = 0 := hy2 x (Submodule.mem_span_singleton_self x)
  rw [map_smul, smul_eq_mul] at hcx
  have hc0 : c = 0 := by
    calc c = c * (B x x * (↑hx.unit⁻¹ : R)) := by rw [hx.mul_val_inv, mul_one]
      _ = (c * B x x) * (↑hx.unit⁻¹ : R) := by rw [mul_assoc]
      _ = 0 := by rw [hcx, zero_mul]
  rw [hc0, zero_smul, Submodule.mem_bot]

end LineProjectionSemiring

section LineProjectionRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {σ : R →+* R}

/-- Over a commutative ring `R`, whenever `IsUnit (B x x)`, the `R`-line `R ∙ x` and its right
orthogonal complement `(R ∙ x).orthogonalBilin B` span the entire module `M`. -/
theorem span_singleton_sup_orthogonalBilin_eq_top_of_isUnit
    (B : M →ₛₗ[σ] M →ₗ[R] R) {x : M} (hx : IsUnit (B x x)) :
    (R ∙ x) ⊔ (R ∙ x).orthogonalBilin B = ⊤ := by
  rw [eq_top_iff]
  intro v _
  refine Submodule.mem_sup.mpr ⟨B.sesqLineProj x hx v, ?_, v - B.sesqLineProj x hx v, ?_,
    add_sub_cancel _ _⟩
  · rw [← B.range_sesqLineProj x hx]
    exact ⟨v, rfl⟩
  · rw [← B.ker_sesqLineProj x hx, LinearMap.mem_ker, map_sub,
      ← LinearMap.comp_apply, B.sesqLineProj_idem x hx, sub_self]

/-- **Unit-norm orthogonal line splitting**: over any commutative ring `R` and any `σ`-sesquilinear
form `B : M →ₛₗ[σ] M →ₗ[R] R`, an element `x : M` with `IsUnit (B x x)` yields the internal
direct-sum decomposition `IsCompl (R ∙ x) ((R ∙ x).orthogonalBilin B)`. -/
theorem isCompl_span_singleton_orthogonalBilin_of_isUnit
    (B : M →ₛₗ[σ] M →ₗ[R] R) {x : M} (hx : IsUnit (B x x)) :
    IsCompl (R ∙ x) ((R ∙ x).orthogonalBilin B) :=
  IsCompl.of_eq (B.span_singleton_inf_orthogonalBilin_eq_bot_of_isUnit hx)
    (B.span_singleton_sup_orthogonalBilin_eq_top_of_isUnit hx)

end LineProjectionRing

section Diagonalization

universe u v

/-- Inductive step for Hermitian orthogonal diagonalization: adjoining a vector `x` with
`IsUnit (B x x)` to a `B`-orthogonal `Fin d`-basis of `(R ∙ x).orthogonalBilin B` for a reflexive
`σ`-sesquilinear form `B` over a commutative ring `R` yields a `B`-orthogonal `Fin (d + 1)`-basis
of `M`. -/
private lemma exists_isOrthoᵢ_finCons_of_isUnit {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {σ : R →+* R} {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsRefl)
    {x : M} (hx : IsUnit (B x x)) {d : ℕ}
    {w : Module.Basis (Fin d) R ((R ∙ x).orthogonalBilin B)}
    (hw : (B.domRestrict₁₂ ((R ∙ x).orthogonalBilin B) ((R ∙ x).orthogonalBilin B)).IsOrthoᵢ w) :
    ∃ b : Module.Basis (Fin (d + 1)) R M, B.IsOrthoᵢ b := by
  have hc : IsCompl (R ∙ x) ((R ∙ x).orthogonalBilin B) :=
    B.isCompl_span_singleton_orthogonalBilin_of_isUnit hx
  have hli : ∀ c : R, ∀ y ∈ (R ∙ x).orthogonalBilin B, c • x + y = 0 → c = 0 :=
    fun c y hy hcy ↦ by
      have hcxW : c • x ∈ (R ∙ x).orthogonalBilin B := by
        rw [eq_neg_of_add_eq_zero_left hcy]
        exact neg_mem hy
      have hcx0 : c • x = 0 :=
        Submodule.disjoint_def.mp hc.disjoint (c • x)
          (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x)) hcxW
      have hBx0 : B x (c • x) = 0 := by rw [hcx0, map_zero]
      rw [map_smul, smul_eq_mul] at hBx0
      calc c = c * (B x x * (↑hx.unit⁻¹ : R)) := by rw [hx.mul_val_inv, mul_one]
        _ = (c * B x x) * (↑hx.unit⁻¹ : R) := by rw [mul_assoc]
        _ = 0 := by rw [hBx0, zero_mul]
  have hsp : ∀ z : M, ∃ c : R, z + c • x ∈ (R ∙ x).orthogonalBilin B := fun z ↦ by
    refine ⟨-((↑hx.unit⁻¹ : R) * B x z), ?_⟩
    rw [neg_smul, ← sub_eq_add_neg, ← B.sesqLineProj_apply x hx z, ← B.ker_sesqLineProj x hx,
      LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, B.sesqLineProj_idem x hx, sub_self]
  refine ⟨Module.Basis.mkFinCons x w hli hsp, ?_⟩
  rw [isOrthoᵢ_def, Module.Basis.coe_mkFinCons]
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;> intro hij <;>
    simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
  · exact (hij rfl).elim
  · exact (w j).property x (Submodule.mem_span_singleton_self x)
  · exact hB.eq_zero ((w i).property x (Submodule.mem_span_singleton_self x))
  · exact isOrthoᵢ_def.mp hw i j fun h ↦ hij (congrArg Fin.succ h)

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K}

/-- Over a field `K`, for any `σ`-sesquilinear form `B : V →ₛₗ[σ] V →ₗ[K] K` and any vector `x : V`
with `B x x ≠ 0`, `K ∙ x` and `(K ∙ x).orthogonalBilin B` are complementary subspaces of `V`. -/
theorem isCompl_span_singleton_orthogonalBilin
    (B : V →ₛₗ[σ] V →ₗ[K] K) {x : V} (hx : B x x ≠ 0) :
    IsCompl (K ∙ x) ((K ∙ x).orthogonalBilin B) :=
  B.isCompl_span_singleton_orthogonalBilin_of_isUnit hx.isUnit

/-- **Characteristic-free orthogonal diagonalization of `σ`-symmetric forms**: over any field `K`
(of *any* characteristic, including characteristic `2`) equipped with a non-identity ring
endomorphism `σ ≠ RingHom.id K`, every `σ`-symmetric sesquilinear form `B : V →ₛₗ[σ] V →ₗ[K] K` on
a finite-dimensional `K`-vector space `V` admits a pairwise `B`-orthogonal `K`-basis indexed by
`Fin (Module.finrank K V)`. -/
theorem IsSymm.exists_isOrthoᵢ_finBasis_of_ne_id [FiniteDimensional K V]
    {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.IsSymm) (hσ : σ ≠ RingHom.id K) :
    ∃ b : Module.Basis (Fin (Module.finrank K V)) K V, B.IsOrthoᵢ b := by
  suffices ∀ n : ℕ, ∀ {U : Type v} [AddCommGroup U] [Module K U] [FiniteDimensional K U],
      Module.finrank K U = n → ∀ (C : U →ₛₗ[σ] U →ₗ[K] K), C.IsSymm →
        ∃ b : Module.Basis (Fin n) K U, C.IsOrthoᵢ b from
    this (Module.finrank K V) rfl B hB
  intro n
  induction n with
  | zero =>
    intro U _ _ _ hdim C _
    exact ⟨Module.finBasisOfFinrankEq K U hdim, fun i _ _ ↦ Fin.elim0 i⟩
  | succ d ih =>
    intro U _ _ _ hdim C hC
    by_cases hC0 : C = 0
    · subst hC0
      exact ⟨Module.finBasisOfFinrankEq K U hdim, fun _ _ _ ↦ rfl⟩
    · obtain ⟨x, hx⟩ := exists_apply_self_ne_zero_of_ne_id hσ hC0
      have hx0 : x ≠ 0 := fun h0 ↦ hx (by rw [h0, map_zero])
      let W := (K ∙ x).orthogonalBilin C
      have hc : IsCompl (K ∙ x) W := C.isCompl_span_singleton_orthogonalBilin hx
      have hdim_sum := Submodule.finrank_add_eq_of_isCompl hc
      rw [finrank_span_singleton hx0] at hdim_sum
      have hdimW : Module.finrank K W = d := by omega
      obtain ⟨w, hw⟩ := ih hdimW (C.domRestrict₁₂ W W) (hC.domRestrict W)
      exact exists_isOrthoᵢ_finCons_of_isUnit hC.isRefl hx.isUnit hw

end Diagonalization

/-! ### Section 4: Nontrivial Witnesses and the Characteristic-`2` Hyperbolic Counterexample -/

section CounterexampleAndWitnesses

/-- **Hyperbolic symmetric bilinear form over `𝔽₂`**: the bilinear form
`B((x₀, x₁), (y₀, y₁)) = x₀ * y₁ + x₁ * y₀` on `Fin 2 → ZMod 2`, corresponding to the trivial
endomorphism `σ = RingHom.id (ZMod 2)`. -/
def f2HyperbolicBilin : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  mk₂ (ZMod 2) (fun x y ↦ x 0 * y 1 + x 1 * y 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Unfolding lemma for `f2HyperbolicBilin`. -/
theorem f2HyperbolicBilin_def :
    f2HyperbolicBilin =
      mk₂ (ZMod 2) (fun x y : Fin 2 → ZMod 2 ↦ x 0 * y 1 + x 1 * y 0)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) :=
  rfl

/-- Pointwise evaluation formula for `f2HyperbolicBilin`. -/
@[simp, grind =]
theorem f2HyperbolicBilin_apply (x y : Fin 2 → ZMod 2) :
    f2HyperbolicBilin x y = x 0 * y 1 + x 1 * y 0 := rfl

/-- `LinearMap.f2HyperbolicBilin` is symmetric (`(RingHom.id (ZMod 2))`-symmetric). -/
theorem isSymm_f2HyperbolicBilin : f2HyperbolicBilin.IsSymm where
  eq x y := by simp only [RingHom.id_apply, f2HyperbolicBilin_apply]; ring

/-- `LinearMap.f2HyperbolicBilin` is alternating (`B x x = 0` for all `x : Fin 2 → ZMod 2`). -/
theorem isAlt_f2HyperbolicBilin : f2HyperbolicBilin.IsAlt := fun x ↦ by
  have htwo : (2 : ZMod 2) = 0 := rfl
  calc f2HyperbolicBilin x x = 2 * (x 0 * x 1) := by rw [f2HyperbolicBilin_apply]; ring
    _ = 0 := by rw [htwo, zero_mul]

/-- `LinearMap.f2HyperbolicBilin` is nondegenerate on `Fin 2 → ZMod 2`. -/
theorem nondegenerate_f2HyperbolicBilin : f2HyperbolicBilin.Nondegenerate := by
  refine (isSymm_f2HyperbolicBilin.isRefl.nondegenerate_iff_separatingLeft).mpr fun x hx ↦ ?_
  ext i
  fin_cases i
  · simpa [f2HyperbolicBilin_apply] using hx ![0, 1]
  · simpa [f2HyperbolicBilin_apply] using hx ![1, 0]

/-- **Sharpness of `σ ≠ RingHom.id K` in characteristic `2`**: when `K = ZMod 2` and
`σ = RingHom.id (ZMod 2)`, `LinearMap.f2HyperbolicBilin` is symmetric and nondegenerate on
`Fin 2 → ZMod 2` yet admits no pairwise orthogonal basis. -/
theorem not_exists_isOrthoᵢ_basis_f2HyperbolicBilin :
    ¬ ∃ b : Module.Basis (Fin 2) (ZMod 2) (Fin 2 → ZMod 2), f2HyperbolicBilin.IsOrthoᵢ b := by
  rintro ⟨b, hb⟩
  have hzero : f2HyperbolicBilin = 0 := by
    refine b.ext fun i ↦ b.ext fun j ↦ ?_
    simp only [LinearMap.zero_apply]
    obtain rfl | hij := eq_or_ne i j
    · exact isAlt_f2HyperbolicBilin (b i)
    · exact hb hij
  have h01 : f2HyperbolicBilin ![1, 0] ![0, 1] = 0 := by rw [hzero]; rfl
  revert h01
  decide

/-- Asymmetric sesquilinear form `(x, y) ↦ star (x 0) * y 1` on `Fin 2 → ℂ`. -/
private def complexAsymSesq : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun x y ↦ star (x 0) * y 1)
    (fun x₁ x₂ y ↦ by simp only [Pi.add_apply, star_add]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, star_mul, starRingEnd_apply]; ring)
    (fun x y₁ y₂ ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

/-- **Positive non-vacuity witness on `Fin 2 → ℂ`**: there exist nonzero `1`-Hermitian and nonzero
`(-1)`-Hermitian (`IsSkewHermitian`) sesquilinear forms on `Fin 2 → ℂ`. -/
theorem exists_isEpsilonHermitian_complex_fin_two :
    (∃ B : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ, B ≠ 0 ∧ B.IsEpsilonHermitian 1) ∧
    (∃ C : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ, C ≠ 0 ∧ C.IsEpsilonHermitian (-1)) := by
  have hsymm : stdHermitianFinTwo.IsSymm :=
    open scoped ComplexOrder in isPosDef_stdHermitianFinTwo.isSymm
  have hI_skew : Complex.I ∈ skewAdjoint ℂ := by
    rw [skewAdjoint.mem_iff, Complex.star_def, Complex.conj_I]
  refine ⟨⟨stdHermitianFinTwo, ?_, isEpsilonHermitian_one_iff.mpr hsymm⟩,
    ⟨Complex.I • stdHermitianFinTwo, ?_,
      isEpsilonHermitian_neg_one_iff.mpr (hsymm.isSkewHermitian_smul hI_skew)⟩⟩
  · intro h0
    have h1 : stdHermitianFinTwo ![1, 0] ![1, 0] = 0 := by rw [h0]; rfl
    simp at h1
  · intro h0
    have h1 : (Complex.I • stdHermitianFinTwo) ![1, 0] ![1, 0] = 0 := by rw [h0]; rfl
    simp at h1

/-- **Negative non-tautology witness on `Fin 2 → ℂ`**: there exists a sesquilinear form on
`Fin 2 → ℂ` that is not `ε`-Hermitian for *any* scalar `ε : ℂ`. -/
theorem exists_not_isEpsilonHermitian_complex_fin_two :
    ∃ B : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ, ∀ ε : ℂ, ¬ B.IsEpsilonHermitian ε := by
  refine ⟨complexAsymSesq, fun ε hB ↦ ?_⟩
  have h01 := hB ![1, 0] ![0, 1]
  simp [complexAsymSesq] at h01

end CounterexampleAndWitnesses

end LinearMap
