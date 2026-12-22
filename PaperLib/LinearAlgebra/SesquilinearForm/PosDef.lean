module

public import PaperLib.LinearAlgebra.SesquilinearForm.Reduction
public import Mathlib.LinearAlgebra.SesquilinearForm.Star
public import TauCeti.LinearAlgebra.SesquilinearForm.Balance

import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Positive Definite Sesquilinear Forms, the Cauchy–Schwarz Inequality, and Induced Seminorms

This module develops strict positive definiteness (`LinearMap.IsPosDef`) for `σ`-sesquilinear forms
`B : M →ₛₗ[σ] M →ₗ[R] R` over preordered and partially ordered commutative semirings and star
rings, bridges positive definiteness to `TauCeti`'s balanced forms (`LinearMap.balance`) and Gram
matrices (`Matrix.PosDef`, `Matrix.toLinearMapₛₗ₂`), and establishes over `RCLike` fields (`ℝ` and
`ℂ` with `ComplexOrder`) diagonal reality, the sesquilinear Cauchy–Schwarz inequality, coincidence
of the isotropic cone with the left and right radicals, positive definite descent to `TauCeti`'s
left numerical quotient (`TauCeti.LeftNumericalQuotient`), the induced `Seminorm 𝕜 M`, and
nontrivial complex separation witnesses on `Fin 2 → ℂ`.

## Main declarations

* `LinearMap.IsPosDef`, `LinearMap.isPosDef_iff`: strict positive definiteness
  `B.IsSymm ∧ ∀ x ≠ 0, 0 < B x x` for `σ`-sesquilinear forms over `[Preorder R]`.
* `LinearMap.IsPosDef.isPosSemidef`, `LinearMap.IsPosDef.apply_self_eq_zero_iff`,
  `LinearMap.isPosDef_iff_isPosSemidef_and_eq_zero`, `LinearMap.IsPosDef.separatingLeft`,
  `LinearMap.IsPosDef.separatingRight`, `LinearMap.IsPosDef.nondegenerate`,
  `LinearMap.IsPosDef.ker_eq_bot`, `LinearMap.IsPosDef.ker_flip_eq_bot`: anisotropy, two-sided
  point separation, and nondegeneracy of positive definite forms.
* `LinearMap.IsPosDef.domRestrict`, `LinearMap.IsPosDef.compl₁₂_of_injective`,
  `LinearMap.IsPosDef.comp_compl₂_of_injective`, `LinearMap.IsPosDef.add_isPosSemidef`,
  `LinearMap.IsPosSemidef.add_isPosDef`, `LinearMap.IsPosDef.add`,
  `LinearMap.IsPosDef.smul_of_pos`, `LinearMap.IsPosDef.balance`: convex cone and functorial
  closure properties, including `TauCeti` star-semilinear balancing.
* `LinearMap.isPosDef_iff_posDef_toMatrix`, `Matrix.isPosDef_toLinearMapₛₗ₂_one`: equivalence
  between `LinearMap.IsPosDef` and `Matrix.PosDef` of the Gram matrix in any finite basis, and
  positive definiteness of the orthonormal-basis form `Matrix.toLinearMapₛₗ₂ (starRingEnd R) b b 1`.
* `LinearMap.IsPosSemidef.im_apply_self_eq_zero`, `LinearMap.IsPosSemidef.coe_re_apply_self`,
  `LinearMap.IsPosSemidef.re_apply_self_nonneg`, `LinearMap.IsPosDef.re_apply_self_pos`,
  `LinearMap.IsPosSemidef.star_mul_self_le`, `LinearMap.IsPosSemidef.norm_sq_apply_le`,
  `LinearMap.IsPosSemidef.norm_apply_le_sqrt`: diagonal reality and sesquilinear Cauchy–Schwarz
  inequalities over `[RCLike 𝕜]`.
* `LinearMap.IsPosSemidef.apply_self_eq_zero_iff_mem_ker`,
  `LinearMap.IsPosSemidef.apply_self_eq_zero_iff_mem_leftRadical`,
  `LinearMap.IsPosSemidef.apply_self_eq_zero_iff_mem_rightRadical`,
  `LinearMap.IsPosSemidef.apply_self_eq_zero_tfae`,
  `LinearMap.IsPosSemidef.nondegenerate_iff_isPosDef`,
  `LinearMap.IsPosSemidef.isPosDef_reflNumericalForm`: four-way isotropic radical equivalence and
  positive definite descent of `LinearMap.IsRefl.reflNumericalForm` (imported alongside
  `LinearMap.IsRefl.leftRadical_eq_rightRadical` from
  `PaperLib.LinearAlgebra.SesquilinearForm.Reduction`) to `TauCeti.LeftNumericalQuotient B`.
* `LinearMap.IsPosSemidef.sesqSeminorm`,
  `LinearMap.IsPosSemidef.sesqSeminorm_eq_zero_iff`,
  `LinearMap.IsPosSemidef.setOf_sesqSeminorm_eq_zero_eq_ker`,
  `LinearMap.IsPosSemidef.setOf_sesqSeminorm_eq_zero_eq_leftRadical`,
  `LinearMap.IsPosSemidef.sesqSeminorm_eq_zero_iff_eq_zero_of_isPosDef`,
  `LinearMap.IsPosSemidef.setOf_sesqSeminorm_eq_zero_eq_singleton_iff_isPosDef`: the
  `𝕜`-seminorm `x ↦ √(re (B x x))` and its kernel/point-separation dictionary.
* `LinearMap.stdHermitianFinTwo`, `LinearMap.rankOneHermitianFinTwo`,
  `LinearMap.lorentzHermitianFinTwo`: explicit complex witnesses on `Fin 2 → ℂ` separating
  `IsPosDef`, `IsPosSemidef`, and `IsSymm` (with non-subspace isotropic cone).

## References

* Siarhei Finski, *Geometry at the infinity of the space of positive metrics: test
  configurations, geodesic rays and chordal distances*, arXiv:2305.15300 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Module

/-! ### Part 1: Positive Definite Sesquilinear Forms, Cone Closure, Balancing, and Gram Matrices -/

namespace LinearMap

section Preorder

variable {R M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] {σ : R →+* R}

/-- A `σ`-sesquilinear form `B : M →ₛₗ[σ] M →ₗ[R] R` is **positive definite** if `B` is
`σ`-symmetric (`σ (B x y) = B y x` for all `x, y`) and strictly positive on every nonzero vector
(`0 < B x x` for all `x ≠ 0`). -/
def IsPosDef [Preorder R] (B : M →ₛₗ[σ] M →ₗ[R] R) : Prop :=
  B.IsSymm ∧ ∀ x ≠ 0, 0 < B x x

/-- Characterization of positive definiteness as `σ`-symmetry together with strict positivity on
all nonzero vectors. -/
@[simp, grind =]
theorem isPosDef_iff [Preorder R] {B : M →ₛₗ[σ] M →ₗ[R] R} :
    B.IsPosDef ↔ B.IsSymm ∧ ∀ x ≠ 0, 0 < B x x :=
  Iff.rfl

/-- Every positive definite sesquilinear form is `σ`-symmetric. -/
theorem IsPosDef.isSymm [Preorder R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsPosDef) : B.IsSymm :=
  hB.1

/-- Every positive definite sesquilinear form is strictly positive at any nonzero vector. -/
theorem IsPosDef.pos_of_ne_zero [Preorder R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsPosDef)
    {x : M} (hx : x ≠ 0) : 0 < B x x :=
  hB.2 x hx

/-- Every positive definite sesquilinear form is nonnegative on the entire module. -/
theorem IsPosDef.isNonneg [Preorder R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsPosDef) : B.IsNonneg where
  nonneg x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hB.pos_of_ne_zero hx).le

/-- Every positive definite sesquilinear form is positive semidefinite. -/
theorem IsPosDef.isPosSemidef [Preorder R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsPosDef) :
    B.IsPosSemidef where
  isSymm := hB.isSymm
  isNonneg := hB.isNonneg

/-- A positive definite sesquilinear form is anisotropic: `B x x ≠ 0` whenever `x ≠ 0`. -/
theorem IsPosDef.apply_self_ne_zero [Preorder R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsPosDef)
    {x : M} (hx : x ≠ 0) : B x x ≠ 0 :=
  (hB.pos_of_ne_zero hx).ne'

/-- For a positive definite sesquilinear form `B`, `B x x = 0` holds if and only if `x = 0`. -/
@[grind =]
theorem IsPosDef.apply_self_eq_zero_iff [Preorder R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsPosDef)
    {x : M} : B x x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  by_contra hne
  exact hB.apply_self_ne_zero hne hx

/-- Every positive definite sesquilinear form is left-separating. -/
theorem IsPosDef.separatingLeft [Preorder R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsPosDef) :
    B.SeparatingLeft :=
  fun _ hx ↦ hB.apply_self_eq_zero_iff.mp (hx _)

/-- Every positive definite sesquilinear form is right-separating. -/
theorem IsPosDef.separatingRight [Preorder R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsPosDef) :
    B.SeparatingRight :=
  fun _ hy ↦ hB.apply_self_eq_zero_iff.mp (hy _)

/-- Every positive definite sesquilinear form is nondegenerate on both sides. -/
theorem IsPosDef.nondegenerate [Preorder R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsPosDef) :
    B.Nondegenerate :=
  ⟨hB.separatingLeft, hB.separatingRight⟩

/-- The left kernel `LinearMap.ker B` of a positive definite sesquilinear form is trivial. -/
theorem IsPosDef.ker_eq_bot [Preorder R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsPosDef) :
    LinearMap.ker B = ⊥ :=
  separatingLeft_iff_ker_eq_bot.mp hB.separatingLeft

/-- The right kernel `LinearMap.ker B.flip` of a positive definite sesquilinear form is trivial. -/
theorem IsPosDef.ker_flip_eq_bot [Preorder R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsPosDef) :
    LinearMap.ker B.flip = ⊥ :=
  separatingRight_iff_flip_ker_eq_bot.mp hB.separatingRight

/-- Over a subsingleton module, every `σ`-sesquilinear form is positive definite. -/
@[nontriviality]
theorem isPosDef_of_subsingleton [Subsingleton M] [Preorder R] (B : M →ₛₗ[σ] M →ₗ[R] R) :
    B.IsPosDef :=
  ⟨⟨fun x y ↦ by simp [Subsingleton.elim x 0, Subsingleton.elim y 0]⟩,
    fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩

/-- In a nontrivial module, the zero sesquilinear form is not positive definite. -/
theorem not_isPosDef_zero [Nontrivial M] [Preorder R] :
    ¬ (0 : M →ₛₗ[σ] M →ₗ[R] R).IsPosDef := by
  intro h0
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  exact (h0.pos_of_ne_zero hx).ne rfl

/-- Restricting a nonnegative sesquilinear form to any submodule preserves nonnegativity. -/
theorem IsNonneg.domRestrict [LE R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsNonneg)
    (W : Submodule R M) : (B.domRestrict₁₂ W W).IsNonneg where
  nonneg w := hB.nonneg w

/-- Restricting a positive semidefinite sesquilinear form to any submodule preserves positive
semidefiniteness. -/
theorem IsPosSemidef.domRestrict [LE R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsPosSemidef)
    (W : Submodule R M) : (B.domRestrict₁₂ W W).IsPosSemidef where
  isSymm := hB.isSymm.domRestrict W
  isNonneg := hB.isNonneg.domRestrict W

/-- Restricting a positive definite sesquilinear form to any submodule `W ≤ M` yields a positive
definite sesquilinear form on `W`. -/
theorem IsPosDef.domRestrict [Preorder R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsPosDef)
    (W : Submodule R M) : (B.domRestrict₁₂ W W).IsPosDef :=
  ⟨hB.isSymm.domRestrict W, fun _ hw ↦ hB.pos_of_ne_zero (Submodule.coe_eq_zero.not.mpr hw)⟩

/-- Pulling back a `σ`-symmetric sesquilinear form along an `R`-linear map `f : M' →ₗ[R] M`
preserves `σ`-symmetry. -/
theorem IsSymm.comp_compl₂ {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsSymm) (f : M' →ₗ[R] M) :
    ((B.comp f).compl₂ f).IsSymm where
  eq x y := hB.eq (f x) (f y)

/-- Pulling back a nonnegative sesquilinear form along an `R`-linear map `f : M' →ₗ[R] M`
preserves nonnegativity. -/
theorem IsNonneg.comp_compl₂ [LE R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsNonneg)
    (f : M' →ₗ[R] M) : ((B.comp f).compl₂ f).IsNonneg where
  nonneg x := hB.nonneg (f x)

/-- Pulling back a positive semidefinite sesquilinear form along an `R`-linear map `f : M' →ₗ[R] M`
preserves positive semidefiniteness. -/
theorem IsPosSemidef.comp_compl₂ [LE R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsPosSemidef)
    (f : M' →ₗ[R] M) : ((B.comp f).compl₂ f).IsPosSemidef where
  isSymm := hB.isSymm.comp_compl₂ f
  isNonneg := hB.isNonneg.comp_compl₂ f

/-- Pulling back a positive semidefinite bilinear form along an `R`-linear map `f : M' →ₗ[R] M`
via `LinearMap.compl₁₂` preserves positive semidefiniteness. -/
theorem IsPosSemidef.compl₁₂ [LE R] {B : M →ₗ[R] M →ₗ[R] R} (hB : B.IsPosSemidef)
    (f : M' →ₗ[R] M) : (B.compl₁₂ f f).IsPosSemidef :=
  hB.comp_compl₂ f

/-- Pulling back a positive definite `σ`-sesquilinear form along an injective `R`-linear map
`f : M' →ₗ[R] M` preserves positive definiteness. -/
theorem IsPosDef.comp_compl₂_of_injective [Preorder R] {B : M →ₛₗ[σ] M →ₗ[R] R}
    (hB : B.IsPosDef) {f : M' →ₗ[R] M} (hf : Function.Injective f) :
    ((B.comp f).compl₂ f).IsPosDef :=
  ⟨hB.isSymm.comp_compl₂ f, fun _ hx ↦ hB.pos_of_ne_zero (hf.ne_iff' (map_zero f) |>.mpr hx)⟩

/-- Pulling back a positive definite bilinear form along an injective `R`-linear map
`f : M' →ₗ[R] M` via `LinearMap.compl₁₂` preserves positive definiteness. -/
theorem IsPosDef.compl₁₂_of_injective [Preorder R] {B : M →ₗ[R] M →ₗ[R] R} (hB : B.IsPosDef)
    {f : M' →ₗ[R] M} (hf : Function.Injective f) : (B.compl₁₂ f f).IsPosDef :=
  hB.comp_compl₂_of_injective hf

/-- Transporting a positive definite sesquilinear form along an `R`-linear equivalence
`e : M' ≃ₗ[R] M` preserves positive definiteness. -/
theorem IsPosDef.congr [Preorder R] {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsPosDef) (e : M' ≃ₗ[R] M) :
    ((B.comp e.toLinearMap).compl₂ e.toLinearMap).IsPosDef :=
  hB.comp_compl₂_of_injective e.injective

/-- Positive definiteness is invariant under pullback along any `R`-linear equivalence. -/
theorem isPosDef_congr_iff [Preorder R] {B : M →ₛₗ[σ] M →ₗ[R] R} (e : M' ≃ₗ[R] M) :
    ((B.comp e.toLinearMap).compl₂ e.toLinearMap).IsPosDef ↔ B.IsPosDef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.congr e⟩
  convert h.congr e.symm
  ext x y
  simp

/-- Scaling a positive semidefinite `σ`-sesquilinear form by `c ≥ 0` fixed by `σ` preserves
positive semidefiniteness. -/
theorem IsPosSemidef.smul_of_nonneg [Preorder R] [PosMulMono R] {B : M →ₛₗ[σ] M →ₗ[R] R}
    (hB : B.IsPosSemidef) {c : R} (hc : 0 ≤ c) (hσc : σ c = c) : (c • B).IsPosSemidef where
  isSymm := ⟨fun x y ↦ by simp [map_mul, hσc, hB.isSymm.eq]⟩
  isNonneg := hB.isNonneg.smul hc

/-- Scaling a positive definite `σ`-sesquilinear form by `c > 0` fixed by `σ` preserves positive
definiteness. -/
theorem IsPosDef.smul_of_pos [Preorder R] [PosMulStrictMono R] {B : M →ₛₗ[σ] M →ₗ[R] R}
    (hB : B.IsPosDef) {c : R} (hc : 0 < c) (hσc : σ c = c) : (c • B).IsPosDef :=
  ⟨⟨fun x y ↦ by simp [map_mul, hσc, hB.isSymm.eq]⟩, fun _ hx ↦ mul_pos hc (hB.pos_of_ne_zero hx)⟩

end Preorder

section PartialOrder

variable {R M : Type*} [CommSemiring R] [PartialOrder R] [AddCommMonoid M] [Module R M]
  {σ : R →+* R}

/-- Over a partially ordered commutative semiring, a `σ`-sesquilinear form `B` is positive definite
if and only if `B` is positive semidefinite and anisotropic (`B x x = 0 → x = 0`). -/
theorem isPosDef_iff_isPosSemidef_and_eq_zero {B : M →ₛₗ[σ] M →ₗ[R] R} :
    B.IsPosDef ↔ B.IsPosSemidef ∧ ∀ x, B x x = 0 → x = 0 :=
  ⟨fun hB ↦ ⟨hB.isPosSemidef, fun _ hx ↦ hB.apply_self_eq_zero_iff.mp hx⟩,
    fun ⟨hpsd, haniso⟩ ↦ ⟨hpsd.isSymm, fun x hx ↦
      lt_of_le_of_ne (hpsd.isNonneg.nonneg x) fun hzero ↦ hx (haniso x hzero.symm)⟩⟩

/-- Adding a positive semidefinite form to a positive definite form yields a positive definite form
over any partially ordered commutative semiring with translation-invariant order. -/
theorem IsPosDef.add_isPosSemidef [AddLeftMono R] {B C : M →ₛₗ[σ] M →ₗ[R] R}
    (hB : B.IsPosDef) (hC : C.IsPosSemidef) : (B + C).IsPosDef :=
  ⟨hB.isSymm.add hC.isSymm,
    fun x hx ↦ add_pos_of_pos_of_nonneg (hB.pos_of_ne_zero hx) (hC.isNonneg.nonneg x)⟩

/-- Adding a positive definite form to a positive semidefinite form yields a positive definite form
over any partially ordered commutative semiring with translation-invariant order. -/
theorem IsPosSemidef.add_isPosDef [AddLeftMono R] {B C : M →ₛₗ[σ] M →ₗ[R] R}
    (hB : B.IsPosSemidef) (hC : C.IsPosDef) : (B + C).IsPosDef :=
  add_comm B C ▸ hC.add_isPosSemidef hB

/-- The sum of two positive definite `σ`-sesquilinear forms is positive definite. -/
protected theorem IsPosDef.add [AddLeftMono R] {B C : M →ₛₗ[σ] M →ₗ[R] R}
    (hB : B.IsPosDef) (hC : C.IsPosDef) : (B + C).IsPosDef :=
  hB.add_isPosSemidef hC.isPosSemidef

end PartialOrder

section Balance

variable {R M : Type*} [CommSemiring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [AddCommMonoid M] [Module R M]

/-- Balancing a positive semidefinite star-sesquilinear form `H` against any star-semilinear
endomorphism `K` preserves positive semidefiniteness. -/
theorem IsPosSemidef.balance {H : M →ₗ⋆[R] M →ₗ[R] R} (hH : H.IsPosSemidef)
    (K : M →ₛₗ[starRingEnd R] M) : (H.balance K).IsPosSemidef where
  isSymm := isSymm_balance hH.isSymm K
  isNonneg := isNonneg_balance hH.isNonneg K

/-- Balancing a positive definite star-sesquilinear form `H` against any star-semilinear
endomorphism `K` preserves positive definiteness over any commutative partially ordered star-ordered
semiring. -/
theorem IsPosDef.balance {H : M →ₗ⋆[R] M →ₗ[R] R} (hH : H.IsPosDef)
    (K : M →ₛₗ[starRingEnd R] M) : (H.balance K).IsPosDef :=
  isPosDef_iff_isPosSemidef_and_eq_zero.mpr
    ⟨hH.isPosSemidef.balance K, fun x hx ↦ by
      by_contra hne
      exact balance_apply_self_ne_zero hH.isNonneg K (hH.apply_self_ne_zero hne) hx⟩

end Balance

section GramMatrix

variable {R M n : Type*} [CommRing R] [PartialOrder R] [StarRing R]
  [AddCommGroup M] [Module R M] [Fintype n] [DecidableEq n]

/-- Let `b : Basis n R M` be a finite `R`-basis of `M` over a commutative partially ordered star
ring `R`. A star-sesquilinear form `B : M →ₗ⋆[R] M →ₗ[R] R` is positive definite if and only if its
Gram matrix `LinearMap.toMatrix₂ b b B` is positive definite (`Matrix.PosDef`). -/
theorem isPosDef_iff_posDef_toMatrix {B : M →ₗ⋆[R] M →ₗ[R] R} (b : Basis n R M) :
    B.IsPosDef ↔ (toMatrix₂ b b B).PosDef := by
  rw [isPosDef_iff, Matrix.posDef_iff_dotProduct_mulVec]
  refine and_congr (B.isSymm_iff_isHermitian_toMatrix b) ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [star_dotProduct_toMatrix₂_mulVec]
    exact h (b.equivFun.symm x) (b.equivFun.symm.map_ne_zero_iff.mpr hx)
  · rw [apply_eq_star_dotProduct_toMatrix₂_mulVec b]
    exact h (b.equivFun.map_ne_zero_iff.mpr hx)

end GramMatrix

end LinearMap

namespace Matrix

section OrthonormalBasisForm

variable {R M n : Type*} [CommSemiring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [AddCommMonoid M] [Module R M] [Fintype n] [DecidableEq n] (b : Basis n R M)

/-- Over a commutative star-ordered semiring, the orthonormal-basis star-sesquilinear form
`Matrix.toLinearMapₛₗ₂ (starRingEnd R) b b 1` is positive semidefinite. -/
theorem isPosSemidef_toLinearMapₛₗ₂_one :
    (toLinearMapₛₗ₂ (starRingEnd R) b b (1 : Matrix n n R)).IsPosSemidef where
  isSymm := ⟨fun x y ↦ star_toLinearMapₛₗ₂_one_apply b x y⟩
  isNonneg := ⟨fun x ↦ toLinearMapₛₗ₂_one_self_nonneg b x⟩

/-- Over a commutative star-ordered semiring without zero divisors, the orthonormal-basis
star-sesquilinear form `Matrix.toLinearMapₛₗ₂ (starRingEnd R) b b 1` is positive definite. -/
theorem isPosDef_toLinearMapₛₗ₂_one [NoZeroDivisors R] :
    (toLinearMapₛₗ₂ (starRingEnd R) b b (1 : Matrix n n R)).IsPosDef :=
  LinearMap.isPosDef_iff_isPosSemidef_and_eq_zero.mpr
    ⟨isPosSemidef_toLinearMapₛₗ₂_one b,
      fun _ hx ↦ (toLinearMapₛₗ₂_one_self_eq_zero_iff b).mp hx⟩

end OrthonormalBasisForm

end Matrix

/-! ### Part 2: Cauchy–Schwarz Inequality, Isotropic Radicals, and Seminorms over `RCLike` -/

namespace LinearMap

section RCLike

open scoped ComplexOrder

variable {𝕜 M : Type*} [RCLike 𝕜] [AddCommGroup M] [Module 𝕜 M]

/-- For a positive semidefinite sesquilinear form `B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜` over `𝕜` (`ℝ` or `ℂ`),
every diagonal value `B x x` has zero imaginary part. -/
theorem IsPosSemidef.im_apply_self_eq_zero {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜} (hB : B.IsPosSemidef)
    (x : M) : RCLike.im (B x x) = 0 :=
  (RCLike.nonneg_iff.mp (hB.isNonneg.nonneg x)).2

/-- For a positive semidefinite sesquilinear form `B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜`, every diagonal value
`B x x` equals the coercion of its real part `(RCLike.re (B x x) : 𝕜)`. -/
theorem IsPosSemidef.coe_re_apply_self {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜} (hB : B.IsPosSemidef)
    (x : M) : (RCLike.re (B x x) : 𝕜) = B x x := by
  simpa [hB.im_apply_self_eq_zero x] using RCLike.re_add_im (B x x)

/-- For a positive semidefinite sesquilinear form `B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜`, the real part of every
diagonal value is nonnegative: `0 ≤ RCLike.re (B x x)`. -/
theorem IsPosSemidef.re_apply_self_nonneg {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜} (hB : B.IsPosSemidef)
    (x : M) : 0 ≤ RCLike.re (B x x) :=
  (RCLike.nonneg_iff.mp (hB.isNonneg.nonneg x)).1

/-- For a positive definite sesquilinear form `B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜`, the real part of `B x x` is
strictly positive for every `x ≠ 0`. -/
theorem IsPosDef.re_apply_self_pos {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜} (hB : B.IsPosDef) {x : M}
    (hx : x ≠ 0) : 0 < RCLike.re (B x x) :=
  (RCLike.pos_iff.mp (hB.pos_of_ne_zero hx)).1

/-- **Sesquilinear Cauchy–Schwarz inequality (squared real norm form)**: for any positive
semidefinite sesquilinear form `B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜` and any `x, y : M`,
`‖B x y‖ ^ 2 ≤ RCLike.re (B x x) * RCLike.re (B y y)`. -/
theorem IsPosSemidef.norm_sq_apply_le {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜} (hB : B.IsPosSemidef)
    (x y : M) : ‖B x y‖ ^ 2 ≤ RCLike.re (B x x) * RCLike.re (B y y) := by
  have hexpand (c : 𝕜) :
      0 ≤ RCLike.re (B x x) + 2 * RCLike.re (c * B x y) + ‖c‖ ^ 2 * RCLike.re (B y y) := by
    have hnn := (RCLike.nonneg_iff.mp (hB.isNonneg.nonneg (x + c • y))).1
    have hxy : B (x + c • y) (x + c • y) =
        B x x + (c * B x y + (starRingEnd 𝕜) (c * B x y)) +
          ((starRingEnd 𝕜) c * c) * B y y := by
      simp only [map_add, LinearMap.add_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply,
        smul_eq_mul, ← hB.isSymm.eq x y, map_mul]
      ring
    have hre1 :
        RCLike.re (c * B x y + (starRingEnd 𝕜) (c * B x y)) = 2 * RCLike.re (c * B x y) := by
      rw [map_add, RCLike.conj_re]; ring
    have hre2 : RCLike.re (((starRingEnd 𝕜) c * c) * B y y) = ‖c‖ ^ 2 * RCLike.re (B y y) := by
      rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]
    rw [hxy, map_add, map_add, hre1, hre2] at hnn
    exact hnn
  by_cases hy : RCLike.re (B y y) = 0
  · by_cases hxy0 : B x y = 0
    · simp [hxy0, hy]
    · exfalso
      have hnorm : 0 < ‖B x y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxy0)
      set t : ℝ := (RCLike.re (B x x) + 1) / (2 * ‖B x y‖ ^ 2)
      have hc := hexpand (-(t : 𝕜) * (starRingEnd 𝕜) (B x y))
      have hprod : (-(t : 𝕜) * (starRingEnd 𝕜) (B x y)) * B x y =
          -((t * ‖B x y‖ ^ 2 : ℝ) : 𝕜) := by
        calc (-(t : 𝕜) * (starRingEnd 𝕜) (B x y)) * B x y
            = -(t : 𝕜) * ((starRingEnd 𝕜) (B x y) * B x y) := by ring
          _ = -(t : 𝕜) * ((‖B x y‖ ^ 2 : ℝ) : 𝕜) := by
              rw [RCLike.conj_mul, RCLike.ofReal_pow]
          _ = -((t * ‖B x y‖ ^ 2 : ℝ) : 𝕜) := by push_cast; ring
      rw [hprod, map_neg, RCLike.ofReal_re, hy, mul_zero, add_zero] at hc
      have ht : 2 * -(t * ‖B x y‖ ^ 2) = -(RCLike.re (B x x) + 1) := by
        dsimp [t]; field_simp
      linarith
  · have hypos : 0 < RCLike.re (B y y) :=
      lt_of_le_of_ne (hB.re_apply_self_nonneg y) (Ne.symm hy)
    set r : ℝ := RCLike.re (B y y)
    have hc := hexpand (-((starRingEnd 𝕜) (B x y) / (r : 𝕜)))
    have h1 : (-((starRingEnd 𝕜) (B x y) / (r : 𝕜))) * B x y =
        -((‖B x y‖ ^ 2 / r : ℝ) : 𝕜) := by
      rw [neg_mul, div_mul_eq_mul_div, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_div]
    have h2 : ‖-((starRingEnd 𝕜) (B x y) / (r : 𝕜))‖ ^ 2 * r = ‖B x y‖ ^ 2 / r := by
      rw [norm_neg, norm_div, RCLike.norm_conj, RCLike.norm_of_nonneg hypos.le, div_pow]
      field_simp
    rw [h1, map_neg, RCLike.ofReal_re, h2] at hc
    have hsub : 0 ≤ RCLike.re (B x x) - ‖B x y‖ ^ 2 / r := by linarith
    exact (div_le_iff₀ hypos).mp (sub_nonneg.mp hsub)

/-- **Sesquilinear Cauchy–Schwarz inequality (`ComplexOrder` form in `𝕜`)**: for any positive
semidefinite sesquilinear form `B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜` and any `x, y : M`,
`star (B x y) * B x y ≤ B x x * B y y`. -/
theorem IsPosSemidef.star_mul_self_le {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜} (hB : B.IsPosSemidef)
    (x y : M) : star (B x y) * B x y ≤ B x x * B y y := by
  rw [← starRingEnd_apply, RCLike.conj_mul, ← RCLike.ofReal_pow,
    ← hB.coe_re_apply_self x, ← hB.coe_re_apply_self y, ← RCLike.ofReal_mul]
  exact RCLike.ofReal_le_ofReal.mpr (hB.norm_sq_apply_le x y)

/-- **Sesquilinear Cauchy–Schwarz inequality (square-root norm form)**: for any positive
semidefinite sesquilinear form `B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜` and any `x, y : M`,
`‖B x y‖ ≤ √(RCLike.re (B x x)) * √(RCLike.re (B y y))`. -/
theorem IsPosSemidef.norm_apply_le_sqrt {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜} (hB : B.IsPosSemidef)
    (x y : M) :
    ‖B x y‖ ≤ Real.sqrt (RCLike.re (B x x)) * Real.sqrt (RCLike.re (B y y)) := by
  rw [← Real.sqrt_mul (hB.re_apply_self_nonneg x), ← Real.sqrt_sq (norm_nonneg (B x y))]
  exact Real.sqrt_le_sqrt (hB.norm_sq_apply_le x y)

/-- For a positive semidefinite sesquilinear form `B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜`, a vector `x` is
isotropic (`B x x = 0`) if and only if `x ∈ LinearMap.ker B`. -/
theorem IsPosSemidef.apply_self_eq_zero_iff_mem_ker {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜}
    (hB : B.IsPosSemidef) {x : M} : B x x = 0 ↔ x ∈ LinearMap.ker B := by
  rw [LinearMap.mem_ker, LinearMap.ext_iff]
  refine ⟨fun hx y ↦ ?_, fun hx ↦ hx x⟩
  have hle := hB.norm_sq_apply_le x y
  rw [hx, map_zero, zero_mul] at hle
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm hle (sq_nonneg ‖B x y‖)))

/-- For a positive semidefinite sesquilinear form `B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜`, `B x x = 0` holds if
and only if `x` lies in `TauCeti.leftRadical B`. -/
theorem IsPosSemidef.apply_self_eq_zero_iff_mem_leftRadical {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜}
    (hB : B.IsPosSemidef) {x : M} : B x x = 0 ↔ x ∈ TauCeti.leftRadical B := by
  rw [hB.apply_self_eq_zero_iff_mem_ker, LinearMap.mem_ker, LinearMap.ext_iff,
    TauCeti.mem_leftRadical_iff]
  rfl

/-- For a positive semidefinite sesquilinear form `B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜`, `B x x = 0` holds if
and only if `x` lies in `TauCeti.rightRadical B`. -/
theorem IsPosSemidef.apply_self_eq_zero_iff_mem_rightRadical {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜}
    (hB : B.IsPosSemidef) {x : M} : B x x = 0 ↔ x ∈ TauCeti.rightRadical B := by
  rw [← hB.isSymm.isRefl.leftRadical_eq_rightRadical]
  exact hB.apply_self_eq_zero_iff_mem_leftRadical

/-- **Isotropic radical coincidence (`List.TFAE`)**: for any positive semidefinite sesquilinear form
`B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜` and any `x : M`, the four conditions `B x x = 0`,
`x ∈ LinearMap.ker B`, `x ∈ TauCeti.leftRadical B`, and `x ∈ TauCeti.rightRadical B` are
equivalent. -/
theorem IsPosSemidef.apply_self_eq_zero_tfae {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜} (hB : B.IsPosSemidef)
    (x : M) :
    List.TFAE [B x x = 0, x ∈ LinearMap.ker B, x ∈ TauCeti.leftRadical B,
      x ∈ TauCeti.rightRadical B] := by
  tfae_have 1 ↔ 2 := hB.apply_self_eq_zero_iff_mem_ker
  tfae_have 1 ↔ 3 := hB.apply_self_eq_zero_iff_mem_leftRadical
  tfae_have 1 ↔ 4 := hB.apply_self_eq_zero_iff_mem_rightRadical
  tfae_finish

/-- Over `𝕜` (`[RCLike 𝕜]`), a positive semidefinite sesquilinear form is nondegenerate if and only
if it is positive definite. -/
theorem IsPosSemidef.nondegenerate_iff_isPosDef {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜}
    (hB : B.IsPosSemidef) : B.Nondegenerate ↔ B.IsPosDef := by
  refine ⟨fun hnd ↦ isPosDef_iff_isPosSemidef_and_eq_zero.mpr ⟨hB, fun x hx ↦ ?_⟩,
    fun hpd ↦ hpd.nondegenerate⟩
  exact hnd.1 x ((TauCeti.mem_leftRadical_iff B x).mp
    (hB.apply_self_eq_zero_iff_mem_leftRadical.mp hx))

/-- Descending a positive semidefinite sesquilinear form `B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜` to its numerical
quotient `TauCeti.LeftNumericalQuotient B` via `IsRefl.reflNumericalForm` produces a strictly
positive definite sesquilinear form. -/
theorem IsPosSemidef.isPosDef_reflNumericalForm {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜}
    (hB : B.IsPosSemidef) : hB.isSymm.isRefl.reflNumericalForm.IsPosDef :=
  hB.isPosSemidef_reflNumericalForm.nondegenerate_iff_isPosDef.mp
    hB.isSymm.isRefl.nondegenerate_reflNumericalForm

/-- The canonical `𝕜`-seminorm `p_B(x) = √(RCLike.re (B x x))` induced on `M` by a positive
semidefinite sesquilinear form `B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜`. -/
noncomputable def IsPosSemidef.sesqSeminorm {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜}
    (hB : B.IsPosSemidef) : Seminorm 𝕜 M :=
  Seminorm.of (fun x ↦ Real.sqrt (RCLike.re (B x x)))
    (fun x y ↦ by
      have hnonneg : 0 ≤ Real.sqrt (RCLike.re (B x x)) + Real.sqrt (RCLike.re (B y y)) :=
        add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq hnonneg]
      refine Real.sqrt_le_sqrt ?_
      have hxy : B (x + y) (x + y) = B x x + (B x y + (starRingEnd 𝕜) (B x y)) + B y y := by
        simp only [map_add, LinearMap.add_apply, ← hB.isSymm.eq x y]
        ring
      have hre : RCLike.re (B (x + y) (x + y)) =
          RCLike.re (B x x) + 2 * RCLike.re (B x y) + RCLike.re (B y y) := by
        rw [hxy, map_add, map_add, map_add, RCLike.conj_re]; ring
      have hcs : RCLike.re (B x y) ≤
          Real.sqrt (RCLike.re (B x x)) * Real.sqrt (RCLike.re (B y y)) :=
        (RCLike.re_le_norm (B x y)).trans (hB.norm_apply_le_sqrt x y)
      calc RCLike.re (B (x + y) (x + y))
          = RCLike.re (B x x) + 2 * RCLike.re (B x y) + RCLike.re (B y y) := hre
        _ ≤ Real.sqrt (RCLike.re (B x x)) ^ 2 +
            2 * (Real.sqrt (RCLike.re (B x x)) * Real.sqrt (RCLike.re (B y y))) +
            Real.sqrt (RCLike.re (B y y)) ^ 2 := by
          rw [Real.sq_sqrt (hB.re_apply_self_nonneg x),
            Real.sq_sqrt (hB.re_apply_self_nonneg y)]
          linarith
        _ = (Real.sqrt (RCLike.re (B x x)) + Real.sqrt (RCLike.re (B y y))) ^ 2 := by ring)
    (fun c x ↦ by
      have hsmul : RCLike.re (B (c • x) (c • x)) = ‖c‖ ^ 2 * RCLike.re (B x x) := by
        calc RCLike.re (B (c • x) (c • x))
            = RCLike.re (((starRingEnd 𝕜) c * c) * B x x) := by
                simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
                ring_nf
          _ = ‖c‖ ^ 2 * RCLike.re (B x x) := by
                rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]
      rw [hsmul, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)])

/-- Unfolding lemma for the underlying function of `IsPosSemidef.sesqSeminorm`. -/
theorem IsPosSemidef.sesqSeminorm_def {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜} (hB : B.IsPosSemidef) :
    ⇑hB.sesqSeminorm = fun x ↦ Real.sqrt (RCLike.re (B x x)) :=
  rfl

/-- Pointwise evaluation formula for `IsPosSemidef.sesqSeminorm`. -/
@[simp, grind =]
theorem IsPosSemidef.sesqSeminorm_apply {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜} (hB : B.IsPosSemidef)
    (x : M) : hB.sesqSeminorm x = Real.sqrt (RCLike.re (B x x)) :=
  rfl

/-- Squaring the induced sesquilinear seminorm recovers the real part of the diagonal value. -/
theorem IsPosSemidef.sesqSeminorm_sq {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜} (hB : B.IsPosSemidef) (x : M) :
    hB.sesqSeminorm x ^ 2 = RCLike.re (B x x) :=
  Real.sq_sqrt (hB.re_apply_self_nonneg x)

/-- Boundedness of `B` with respect to its induced seminorm: `‖B x y‖ ≤ p_B(x) * p_B(y)`. -/
theorem IsPosSemidef.norm_apply_le_sesqSeminorm_mul {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜}
    (hB : B.IsPosSemidef) (x y : M) :
    ‖B x y‖ ≤ hB.sesqSeminorm x * hB.sesqSeminorm y :=
  hB.norm_apply_le_sqrt x y

/-- The induced seminorm `hB.sesqSeminorm` vanishes at `x` if and only if `x ∈ LinearMap.ker B`. -/
theorem IsPosSemidef.sesqSeminorm_eq_zero_iff {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜}
    (hB : B.IsPosSemidef) {x : M} : hB.sesqSeminorm x = 0 ↔ x ∈ LinearMap.ker B := by
  rw [hB.sesqSeminorm_apply, Real.sqrt_eq_zero (hB.re_apply_self_nonneg x),
    ← hB.apply_self_eq_zero_iff_mem_ker]
  exact ⟨fun h ↦ by rw [← hB.coe_re_apply_self x, h, RCLike.ofReal_zero],
    fun h ↦ by rw [h, map_zero]⟩

/-- The zero locus `{x : M | hB.sesqSeminorm x = 0}` of the induced seminorm coincides with
`LinearMap.ker B`. -/
theorem IsPosSemidef.setOf_sesqSeminorm_eq_zero_eq_ker {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜}
    (hB : B.IsPosSemidef) : {x : M | hB.sesqSeminorm x = 0} = (LinearMap.ker B : Set M) := by
  ext x
  exact hB.sesqSeminorm_eq_zero_iff

/-- The zero locus `{x : M | hB.sesqSeminorm x = 0}` of the induced seminorm coincides with
`TauCeti.leftRadical B`. -/
theorem IsPosSemidef.setOf_sesqSeminorm_eq_zero_eq_leftRadical {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜}
    (hB : B.IsPosSemidef) :
    {x : M | hB.sesqSeminorm x = 0} = (TauCeti.leftRadical B : Set M) := by
  ext x
  rw [Set.mem_ofPred_eq, hB.sesqSeminorm_eq_zero_iff, ← hB.apply_self_eq_zero_iff_mem_ker,
    hB.apply_self_eq_zero_iff_mem_leftRadical, SetLike.mem_coe]

/-- When `B` is positive definite, its induced seminorm separates points: `hB.sesqSeminorm x = 0`
if and only if `x = 0`. -/
theorem IsPosSemidef.sesqSeminorm_eq_zero_iff_eq_zero_of_isPosDef {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜}
    (hB : B.IsPosSemidef) (hpd : B.IsPosDef) {x : M} :
    hB.sesqSeminorm x = 0 ↔ x = 0 := by
  rw [hB.sesqSeminorm_eq_zero_iff, hpd.ker_eq_bot, Submodule.mem_bot]

/-- Pointwise separation characterization: `hB.sesqSeminorm x = 0 ↔ x = 0` holds for all `x : M`
if and only if `B` is positive definite. -/
theorem IsPosSemidef.forall_sesqSeminorm_eq_zero_iff_isPosDef {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜}
    (hB : B.IsPosSemidef) :
    (∀ x : M, hB.sesqSeminorm x = 0 ↔ x = 0) ↔ B.IsPosDef := by
  refine ⟨fun h ↦ isPosDef_iff_isPosSemidef_and_eq_zero.mpr ⟨hB, fun x hx ↦ ?_⟩,
    fun hpd x ↦ hB.sesqSeminorm_eq_zero_iff_eq_zero_of_isPosDef hpd⟩
  exact (h x).mp (hB.sesqSeminorm_eq_zero_iff.mpr (hB.apply_self_eq_zero_iff_mem_ker.mp hx))

/-- The zero locus `{x : M | hB.sesqSeminorm x = 0}` of the induced seminorm is `{0}` if and only
if `B` is positive definite. -/
theorem IsPosSemidef.setOf_sesqSeminorm_eq_zero_eq_singleton_iff_isPosDef {B : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜}
    (hB : B.IsPosSemidef) : {x : M | hB.sesqSeminorm x = 0} = {0} ↔ B.IsPosDef := by
  rw [← hB.forall_sesqSeminorm_eq_zero_iff_isPosDef, Set.ext_iff]
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]

end RCLike

/-! ### Part 3: Concrete Separation Witnesses on `Fin 2 → ℂ` -/

section SeparationWitnesses

open scoped ComplexOrder

/-- The standard positive definite Hermitian form `(x, y) ↦ conj (x 0) * y 0 + conj (x 1) * y 1`
on `Fin 2 → ℂ`. -/
def stdHermitianFinTwo : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun x y ↦ star (x 0) * y 0 + star (x 1) * y 1)
    (fun u v y ↦ by simp only [Pi.add_apply, star_add]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, star_mul, starRingEnd_apply]; ring)
    (fun x u v ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

/-- Pointwise evaluation formula for `stdHermitianFinTwo`. -/
@[simp, grind =]
theorem stdHermitianFinTwo_apply (x y : Fin 2 → ℂ) :
    stdHermitianFinTwo x y = star (x 0) * y 0 + star (x 1) * y 1 :=
  rfl

/-- `stdHermitianFinTwo` is strictly positive definite on the nontrivial space `Fin 2 → ℂ`. -/
theorem isPosDef_stdHermitianFinTwo : stdHermitianFinTwo.IsPosDef := by
  refine ⟨⟨fun x y ↦ ?_⟩, fun x hx ↦ ?_⟩
  · simp only [stdHermitianFinTwo_apply, starRingEnd_apply, star_add, star_mul, star_star, mul_comm]
  · rw [stdHermitianFinTwo_apply]
    have hnn0 : 0 ≤ star (x 0) * x 0 := star_mul_self_nonneg (x 0)
    have hnn1 : 0 ≤ star (x 1) * x 1 := star_mul_self_nonneg (x 1)
    refine lt_of_le_of_ne (add_nonneg hnn0 hnn1) fun hzero ↦ hx ?_
    obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg hnn0 hnn1).mp hzero.symm
    ext i
    fin_cases i
    · exact star_mul_self_eq_zero.mp h0
    · exact star_mul_self_eq_zero.mp h1

/-- Rank-one positive semidefinite Hermitian form `(x, y) ↦ conj (x 0) * y 0` on `Fin 2 → ℂ`. -/
def rankOneHermitianFinTwo : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun x y ↦ star (x 0) * y 0)
    (fun u v y ↦ by simp only [Pi.add_apply, star_add]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, star_mul, starRingEnd_apply]; ring)
    (fun x u v ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

/-- Pointwise evaluation formula for `rankOneHermitianFinTwo`. -/
@[simp, grind =]
theorem rankOneHermitianFinTwo_apply (x y : Fin 2 → ℂ) :
    rankOneHermitianFinTwo x y = star (x 0) * y 0 :=
  rfl

/-- `rankOneHermitianFinTwo` is positive semidefinite on `Fin 2 → ℂ`. -/
theorem isPosSemidef_rankOneHermitianFinTwo : rankOneHermitianFinTwo.IsPosSemidef where
  isSymm := ⟨fun x y ↦ by
    simp only [rankOneHermitianFinTwo_apply, starRingEnd_apply, star_mul, star_star, mul_comm]⟩
  isNonneg := ⟨fun x ↦ star_mul_self_nonneg (x 0)⟩

/-- `rankOneHermitianFinTwo` is not positive definite, witnessing `IsPosSemidef ∧ ¬ IsPosDef`. -/
theorem not_isPosDef_rankOneHermitianFinTwo : ¬ rankOneHermitianFinTwo.IsPosDef := by
  rintro ⟨_, hpos⟩
  have hne : (![0, 1] : Fin 2 → ℂ) ≠ 0 := by
    intro h
    have h1 := congr_fun h 1
    norm_num at h1
  have hlt := hpos ![0, 1] hne
  simp at hlt

/-- The left radical of `rankOneHermitianFinTwo` is nontrivial (`≠ ⊥`). -/
theorem leftRadical_rankOneHermitianFinTwo_ne_bot :
    TauCeti.leftRadical rankOneHermitianFinTwo ≠ ⊥ := by
  intro hbot
  have hmem : (![0, 1] : Fin 2 → ℂ) ∈ TauCeti.leftRadical rankOneHermitianFinTwo := by
    rw [TauCeti.mem_leftRadical_iff]
    intro y
    simp
  rw [hbot, Submodule.mem_bot] at hmem
  have h1 := congr_fun hmem 1
  norm_num at h1

/-- Indefinite Lorentz Hermitian form `diag(1, -1)` sending `(x, y)` to
`conj (x 0) * y 0 - conj (x 1) * y 1` on `Fin 2 → ℂ`. -/
def lorentzHermitianFinTwo : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun x y ↦ star (x 0) * y 0 - star (x 1) * y 1)
    (fun u v y ↦ by simp only [Pi.add_apply, star_add]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, star_mul, starRingEnd_apply]; ring)
    (fun x u v ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

/-- Pointwise evaluation formula for `lorentzHermitianFinTwo`. -/
@[simp, grind =]
theorem lorentzHermitianFinTwo_apply (x y : Fin 2 → ℂ) :
    lorentzHermitianFinTwo x y = star (x 0) * y 0 - star (x 1) * y 1 :=
  rfl

/-- `lorentzHermitianFinTwo` is Hermitian (`IsSymm`). -/
theorem isSymm_lorentzHermitianFinTwo : lorentzHermitianFinTwo.IsSymm where
  eq x y := by
    simp only [lorentzHermitianFinTwo_apply, starRingEnd_apply, star_sub, star_mul, star_star,
      mul_comm]

/-- `lorentzHermitianFinTwo` is not positive semidefinite (`IsSymm ∧ ¬ IsPosSemidef`). -/
theorem not_isPosSemidef_lorentzHermitianFinTwo : ¬ lorentzHermitianFinTwo.IsPosSemidef := by
  intro hpsd
  have hre := (RCLike.nonneg_iff.mp (hpsd.isNonneg.nonneg (![0, 1] : Fin 2 → ℂ))).1
  simp at hre
  linarith

/-- Without positive semidefiniteness, the isotropic locus `{x | B x x = 0}` fails to be closed
under addition: for `lorentzHermitianFinTwo` on `Fin 2 → ℂ`, both `![1, 1]` and `![1, -1]` are
isotropic whereas their sum `![2, 0]` has self-pairing `4 ≠ 0`. -/
theorem lorentzHermitianFinTwo_isotropic_sum_ne_zero :
    lorentzHermitianFinTwo (![1, 1] : Fin 2 → ℂ) ![1, 1] = 0 ∧
      lorentzHermitianFinTwo (![1, -1] : Fin 2 → ℂ) ![1, -1] = 0 ∧
      lorentzHermitianFinTwo ((![1, 1] : Fin 2 → ℂ) + ![1, -1])
        ((![1, 1] : Fin 2 → ℂ) + ![1, -1]) = 4 ∧
      lorentzHermitianFinTwo ((![1, 1] : Fin 2 → ℂ) + ![1, -1])
        ((![1, 1] : Fin 2 → ℂ) + ![1, -1]) ≠ 0 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · simp only [lorentzHermitianFinTwo_apply, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  · simp only [lorentzHermitianFinTwo_apply, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num

/-- Non-vacuity and strict hierarchy summary on the nontrivial carrier `Fin 2 → ℂ`:
`(∃ B, B.IsPosDef)`, `(∃ B, B.IsPosSemidef ∧ ¬ B.IsPosDef ∧ TauCeti.leftRadical B ≠ ⊥)`, and
`(∃ B, B.IsSymm ∧ ¬ B.IsPosSemidef)`. -/
theorem exists_posDef_hierarchy_finTwo_complex :
    (∃ B : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ, B.IsPosDef) ∧
      (∃ B : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ,
        B.IsPosSemidef ∧ ¬ B.IsPosDef ∧ TauCeti.leftRadical B ≠ ⊥) ∧
      (∃ B : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ, B.IsSymm ∧ ¬ B.IsPosSemidef) :=
  ⟨⟨stdHermitianFinTwo, isPosDef_stdHermitianFinTwo⟩,
    ⟨rankOneHermitianFinTwo, isPosSemidef_rankOneHermitianFinTwo,
      not_isPosDef_rankOneHermitianFinTwo, leftRadical_rankOneHermitianFinTwo_ne_bot⟩,
    ⟨lorentzHermitianFinTwo, isSymm_lorentzHermitianFinTwo,
      not_isPosSemidef_lorentzHermitianFinTwo⟩⟩

end SeparationWitnesses

end LinearMap
