module

public import PaperLib.LinearAlgebra.Endomorphism.CayleyTransform
public import PaperLib.LinearAlgebra.SesquilinearForm.PosDef
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.Separating

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Sesquilinear Adjoint Pairs, Semilinear Riesz Duality, and Cayley Duality

For a $(\sigma, \mathrm{id}_R)$-sesquilinear pairing $H \colon M \times M \to P$ (and any
$(\sigma_1, \sigma_2)$-sesquilinear map where scalar homogeneity is unused), operator adjointness
twists scalars and polynomials by $\sigma$. This module develops the algebraic and spectral
calculus of sesquilinear adjoint pairs, the finite-dimensional $\sigma$-semilinear right adjoint,
Gram matrix conjugation, conjugate characteristic polynomials, generalized eigenspace dimension
laws, and sesquilinear Cayley transform duality.

## Main declarations

* `LinearMap.IsSesqAdjointPair`, `LinearMap.IsSesqSelfAdjoint`, `LinearMap.IsSesqSkewAdjoint`,
  `LinearMap.IsSesqIsometry`: sesquilinear adjoint-pair, self-adjoint, skew-adjoint, and isometry
  predicates, with `@[simp]` bridges to `IsAdjointPair`, `IsSelfAdjoint`, `IsSkewAdjoint`, and
  `IsOrthogonal` when $\sigma = \mathrm{id}_R$.
* `LinearMap.IsSesqAdjointPair.smul`, `LinearMap.IsSesqAdjointPair.sub_smul_one`,
  `LinearMap.IsSesqAdjointPair.aeval_map`,
  `LinearMap.IsSesqAdjointPair.apply_eq_zero_of_isCoprime_map`,
  `LinearMap.IsSesqAdjointPair.apply_eq_zero_of_mem_genEigenspace`: $\sigma$-twisted scalar and
  polynomial calculus and spectral orthogonality.
* `LinearMap.IsSesqSelfAdjoint.map_eigenvalue_eq_self`,
  `LinearMap.IsSesqSkewAdjoint.map_eigenvalue_eq_neg`,
  `LinearMap.IsSesqIsometry.map_mul_eigenvalue_eq_one`,
  `LinearMap.IsSesqIsometry.apply_eq_zero_of_eigenvalues`: eigenvalue constraints on anisotropic
  eigenvectors and unit-separated eigenspace orthogonality for isometries.
* `LinearMap.SeparatingRight.isUnit_toMatrix₂`, `LinearMap.SeparatingRight.sesqRightAdjoint`,
  `LinearMap.IsSesqAdjointPair.toMatrix₂_mul_toMatrix_eq`,
  `LinearMap.IsSesqAdjointPair.charpoly_eq_map`,
  `LinearMap.IsSesqSelfAdjoint.charpoly_map_eq_self`: finite-dimensional right sesquilinear
  adjoint, Gram matrix conjugation, and conjugate characteristic polynomials.
* `LinearMap.separatingLeft_iff_separatingRight_of_ringHomInvPair`,
  `LinearMap.nondegenerate_iff_separatingLeft_of_ringHomInvPair`,
  `LinearMap.nondegenerate_iff_separatingRight_of_ringHomInvPair`,
  `LinearMap.nondegenerate_iff_bijective_of_ringHomInvPair`,
  `LinearMap.IsSesqAdjointPair.finrank_ker_eq`,
  `LinearMap.IsSesqAdjointPair.finrank_genEigenspace_eq`: field automorphism nondegeneracy and
  generalized eigenspace multiplicity identities.
* `Module.End.isSesqIsometry_cayleyTransform_iff_isSesqSkewAdjoint`,
  `Module.End.isSesqSkewAdjoint_invCayleyTransform_iff_isSesqIsometry`: sesquilinear Cayley
  transform duality over commutative rings with `Invertible (2 : R)`.
* `LinearMap.complexSwapEndoFinTwo`, `LinearMap.complexSkewRotEndoFinTwo`,
  `LinearMap.complexShearEndoFinTwo`, `LinearMap.exists_nontrivial_isSesqAdjointPair_finTwo`,
  `LinearMap.exists_nontrivial_sesqAdjoint_witnesses_finTwo`: nontrivial endomorphism witnesses on
  `Fin 2 → ℂ` for the definite and indefinite Hermitian forms `LinearMap.stdHermitianFinTwo` and
  `LinearMap.lorentzHermitianFinTwo`.

## References

* A. C. M. Ran, *A note on the structure of expansive matrices in indefinite inner product
  spaces*, arXiv:2205.10630 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Module Polynomial Matrix

namespace LinearMap
/-! ### Sesquilinear adjoint pairs, self-adjointness, skew-adjointness, and isometries -/

section DefsSemiring
variable {R M M₁ M₂ P : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid P] [Module R P]
  {σ σ₁ σ₂ : R →+* R}

/-- A pair of maps $f \colon M \to M_1$ and $g \colon M_1 \to M$ forms a **sesquilinear adjoint
pair** with respect to $(\sigma_1, \sigma_2)$-sesquilinear maps $H \colon M \times M \to P$ and
$H_1 \colon M_1 \times M_1 \to P$ if $H_1(f(x), y) = H(x, g(y))$ for all $x \in M, y \in M_1$. -/
def IsSesqAdjointPair (H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) (H₁ : M₁ →ₛₗ[σ₁] M₁ →ₛₗ[σ₂] P)
    (f : M → M₁) (g : M₁ → M) : Prop :=
  ∀ x y, H₁ (f x) y = H x (g y)

/-- Unfolding lemma for `IsSesqAdjointPair`. -/
theorem isSesqAdjointPair_def (H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) (H₁ : M₁ →ₛₗ[σ₁] M₁ →ₛₗ[σ₂] P)
    (f : M → M₁) (g : M₁ → M) :
    IsSesqAdjointPair H H₁ f g = ∀ x y, H₁ (f x) y = H x (g y) := rfl

/-- Characterization of `IsSesqAdjointPair H H₁ f g` as pointwise equality
$H_1(f(x), y) = H(x, g(y))$. -/
@[grind =] theorem isSesqAdjointPair_iff {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P}
    {H₁ : M₁ →ₛₗ[σ₁] M₁ →ₛₗ[σ₂] P} {f : M → M₁} {g : M₁ → M} :
    IsSesqAdjointPair H H₁ f g ↔ ∀ x y, H₁ (f x) y = H x (g y) := Iff.rfl

/-- For $\sigma_1 = \mathrm{id}_R$, `IsSesqAdjointPair` coincides with `LinearMap.IsAdjointPair`. -/
@[simp] theorem isSesqAdjointPair_ringHomId_iff {I : R →+* R}
    (B : M →ₗ[R] M →ₛₗ[I] P) (B₁ : M₁ →ₗ[R] M₁ →ₛₗ[I] P) (f : M → M₁) (g : M₁ → M) :
    IsSesqAdjointPair B B₁ f g ↔ IsAdjointPair B B₁ f g := Iff.rfl

/-- A map $f \colon M \to M$ is **$H$-self-adjoint** if $(f, f)$ is a sesquilinear adjoint pair
for $(H, H)$, that is, $H(f(x), y) = H(x, f(y))$ for all $x, y \in M$. -/
def IsSesqSelfAdjoint (H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) (f : M → M) : Prop :=
  IsSesqAdjointPair H H f f

/-- Unfolding lemma for `IsSesqSelfAdjoint`. -/
theorem isSesqSelfAdjoint_def (H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) (f : M → M) :
    IsSesqSelfAdjoint H f = IsSesqAdjointPair H H f f := rfl

/-- Characterization of `IsSesqSelfAdjoint H f` as pointwise equality
$H(f(x), y) = H(x, f(y))$. -/
@[grind =] theorem isSesqSelfAdjoint_iff {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} {f : M → M} :
    IsSesqSelfAdjoint H f ↔ ∀ x y, H (f x) y = H x (f y) := Iff.rfl

/-- For $\sigma_1 = \mathrm{id}_R$, `IsSesqSelfAdjoint` coincides with `LinearMap.IsSelfAdjoint`. -/
@[simp] theorem isSesqSelfAdjoint_ringHomId_iff {I : R →+* R} (B : M →ₗ[R] M →ₛₗ[I] P)
    (f : M → M) : IsSesqSelfAdjoint B f ↔ B.IsSelfAdjoint f := Iff.rfl

/-- A map $f \colon M \to M$ is **$H$-isometric** with respect to a $(\sigma_1,
\sigma_2)$-sesquilinear map $H \colon M \times M \to P$ if $H(f(x), f(y)) = H(x, y)$ for all
$x, y \in M$. -/
def IsSesqIsometry (H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) (f : M → M) : Prop :=
  ∀ x y, H (f x) (f y) = H x y

/-- Unfolding lemma for `IsSesqIsometry`. -/
theorem isSesqIsometry_def (H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) (f : M → M) :
    IsSesqIsometry H f = ∀ x y, H (f x) (f y) = H x y := rfl

/-- Characterization of `IsSesqIsometry H f` as pointwise preservation
$H(f(x), f(y)) = H(x, y)$. -/
@[grind =] theorem isSesqIsometry_iff {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} {f : M → M} :
    IsSesqIsometry H f ↔ ∀ x y, H (f x) (f y) = H x y := Iff.rfl

/-- The zero maps form a sesquilinear adjoint pair for any $(H, H_1)$. -/
theorem isSesqAdjointPair_zero {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} {H₁ : M₁ →ₛₗ[σ₁] M₁ →ₛₗ[σ₂] P} :
    IsSesqAdjointPair H H₁ 0 0 := fun _ _ ↦ by
  simp only [Pi.zero_apply, map_zero, LinearMap.zero_apply]

/-- The identity map is self-adjoint with respect to any sesquilinear map $H$. -/
theorem isSesqAdjointPair_id {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} :
    IsSesqAdjointPair H H (_root_.id : M → M) (_root_.id : M → M) := fun _ _ ↦ rfl

/-- The identity endomorphism $1 \in \mathrm{End}_R(M)$ forms a sesquilinear adjoint pair with
itself. -/
theorem isSesqAdjointPair_one {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} :
    IsSesqAdjointPair H H ⇑(1 : Module.End R M) ⇑(1 : Module.End R M) := isSesqAdjointPair_id

/-- The zero map is $H$-self-adjoint. -/
theorem isSesqSelfAdjoint_zero {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} : H.IsSesqSelfAdjoint 0 :=
  isSesqAdjointPair_zero

/-- The identity map is $H$-self-adjoint. -/
theorem isSesqSelfAdjoint_id {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} :
    H.IsSesqSelfAdjoint (_root_.id : M → M) := isSesqAdjointPair_id

/-- The identity map is $H$-isometric. -/
theorem isSesqIsometry_id {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} :
    H.IsSesqIsometry (_root_.id : M → M) := fun _ _ ↦ rfl

/-- The identity endomorphism $1 \in \mathrm{End}_R(M)$ is $H$-isometric. -/
theorem isSesqIsometry_one {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} :
    H.IsSesqIsometry ⇑(1 : Module.End R M) := isSesqIsometry_id

/-- Composition of $H$-isometric maps is $H$-isometric. -/
theorem IsSesqIsometry.comp {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} {f g : M → M}
    (hf : H.IsSesqIsometry f) (hg : H.IsSesqIsometry g) : H.IsSesqIsometry (f ∘ g) :=
  fun x y ↦ by rw [Function.comp_apply, Function.comp_apply, hf (g x) (g y), hg x y]

/-- Sesquilinear adjoint pairs are closed under pointwise addition. -/
theorem IsSesqAdjointPair.add {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} {H₁ : M₁ →ₛₗ[σ₁] M₁ →ₛₗ[σ₂] P}
    {f f' : M → M₁} {g g' : M₁ → M}
    (h : IsSesqAdjointPair H H₁ f g) (h' : IsSesqAdjointPair H H₁ f' g') :
    IsSesqAdjointPair H H₁ (f + f') (g + g') := fun x y ↦ by
  rw [Pi.add_apply, Pi.add_apply, map_add₂, map_add, h x y, h' x y]

/-- Composition reverses order in sesquilinear adjoint pairs: if $(f, g)$ is adjoint for
$(H, H_1)$ and $(f', g')$ is adjoint for $(H_1, H_2)$, then $(f' \circ f, g \circ g')$ is adjoint
for $(H, H_2)$. -/
theorem IsSesqAdjointPair.comp {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} {H₁ : M₁ →ₛₗ[σ₁] M₁ →ₛₗ[σ₂] P}
    {H₂ : M₂ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] P} {f : M → M₁} {g : M₁ → M} {f' : M₁ → M₂} {g' : M₂ → M₁}
    (h : IsSesqAdjointPair H H₁ f g) (h' : IsSesqAdjointPair H₁ H₂ f' g') :
    IsSesqAdjointPair H H₂ (f' ∘ f) (g ∘ g') := fun x y ↦ by
  rw [Function.comp_apply, Function.comp_apply, h' (f x) y, h x (g' y)]

/-- Endomorphism multiplication reverses order in sesquilinear adjoint pairs: if $(f, g)$ and
$(f', g')$ are adjoint for $(H, H)$, then $(f f', g' g)$ is adjoint for $(H, H)$. -/
theorem IsSesqAdjointPair.mul {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} {f g f' g' : Module.End R M}
    (h : IsSesqAdjointPair H H f g) (h' : IsSesqAdjointPair H H f' g') :
    IsSesqAdjointPair H H ⇑(f * f') ⇑(g' * g) := h'.comp h

/-- Powers of a sesquilinear adjoint pair $(f, g)$ form sesquilinear adjoint pairs $(f^n, g^n)$
for every $n \in \mathbb{N}$. -/
theorem IsSesqAdjointPair.pow {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} {f g : Module.End R M}
    (h : IsSesqAdjointPair H H f g) (n : ℕ) :
    IsSesqAdjointPair H H ⇑(f ^ n) ⇑(g ^ n) := by
  induction n with
  | zero => exact isSesqAdjointPair_one
  | succ n ih => rw [pow_succ, pow_succ']; exact ih.mul h

/-- Scalar multiplication twists by $\sigma$ across a $(\sigma, \mathrm{id}_R)$-sesquilinear
pairing: if $(f, g)$ is a sesquilinear adjoint pair for $(H, H_1)$, then $(c f, \sigma(c) g)$ is
a sesquilinear adjoint pair for $(H, H_1)$. -/
theorem IsSesqAdjointPair.smul {H : M →ₛₗ[σ] M →ₗ[R] P} {H₁ : M₁ →ₛₗ[σ] M₁ →ₗ[R] P}
    {f : M → M₁} {g : M₁ → M} (c : R) (h : IsSesqAdjointPair H H₁ f g) :
    IsSesqAdjointPair H H₁ (c • f) (σ c • g) := fun x y ↦ by
  rw [Pi.smul_apply, Pi.smul_apply, map_smulₛₗ₂, map_smul, h x y]

/-- **Conjugate polynomial calculus for sesquilinear adjoint pairs**: for any polynomial
$p \in R[X]$ and its coefficientwise $\sigma$-conjugate $p^\sigma = p.\mathrm{map}(\sigma)$, if
$(f, g)$ is a sesquilinear adjoint pair for $(H, H)$, then $(p(f), p^\sigma(g))$ is a sesquilinear
adjoint pair for $(H, H)$. -/
theorem IsSesqAdjointPair.aeval_map {H : M →ₛₗ[σ] M →ₗ[R] P} {f g : Module.End R M}
    (h : IsSesqAdjointPair H H f g) (p : R[X]) :
    IsSesqAdjointPair H H ⇑(Polynomial.aeval f p) ⇑(Polynomial.aeval g (p.map σ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add]; exact hp.add hq
  | monomial n a =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, ← Algebra.smul_def,
      ← Algebra.smul_def]
    exact (h.pow n).smul a
end DefsSemiring

/-! ### Skew-adjointness, coprime kernel orthogonality, and eigenvalue constraints -/

section DefsRing
variable {R M M₁ P : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁] [AddCommGroup P] [Module R P]
  {σ σ₁ σ₂ : R →+* R}

/-- A map $f \colon M \to M$ is **$H$-skew-adjoint** with respect to a $(\sigma_1,
\sigma_2)$-sesquilinear map $H \colon M \times M \to P$ if $(f, -f)$ is a sesquilinear adjoint
pair for $(H, H)$, equivalently $H(f(x), y) = -H(x, f(y))$ for all $x, y \in M$. -/
def IsSesqSkewAdjoint (H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) (f : M → M) : Prop :=
  IsSesqAdjointPair H H f (-f)

/-- Unfolding lemma for `IsSesqSkewAdjoint`. -/
theorem isSesqSkewAdjoint_def (H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) (f : M → M) :
    IsSesqSkewAdjoint H f = IsSesqAdjointPair H H f (-f) := rfl

/-- Characterization of `IsSesqSkewAdjoint H f` as pointwise skew-adjointness
$H(f(x), y) = -H(x, f(y))$. -/
@[grind =] theorem isSesqSkewAdjoint_iff {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} {f : M → M} :
    IsSesqSkewAdjoint H f ↔ ∀ x y, H (f x) y = -H x (f y) := by
  change (∀ x y, H (f x) y = H x ((-f) y)) ↔ _; simp only [Pi.neg_apply, map_neg]

/-- When both ring endomorphisms equal $\mathrm{id}_R$, `IsSesqSkewAdjoint` coincides with
`LinearMap.IsSkewAdjoint`. -/
@[simp] theorem isSesqSkewAdjoint_ringHomId_iff (B : M →ₗ[R] M →ₗ[R] P) (f : M → M) :
    IsSesqSkewAdjoint B f ↔ B.IsSkewAdjoint f := Iff.rfl

/-- For an $R$-bilinear form $B \colon M \to_R M \to_R R$, `IsSesqIsometry` coincides with
`LinearMap.IsOrthogonal`. -/
@[simp] theorem isSesqIsometry_ringHomId_iff (B : LinearMap.BilinForm R M) (f : M → M) :
    IsSesqIsometry B f ↔ B.IsOrthogonal f := Iff.rfl

/-- The zero map is $H$-skew-adjoint. -/
theorem isSesqSkewAdjoint_zero {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} : H.IsSesqSkewAdjoint 0 := by
  rw [IsSesqSkewAdjoint, neg_zero]; exact isSesqAdjointPair_zero

/-- Sesquilinear adjoint pairs are closed under negation. -/
theorem IsSesqAdjointPair.neg {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} {H₁ : M₁ →ₛₗ[σ₁] M₁ →ₛₗ[σ₂] P}
    {f : M → M₁} {g : M₁ → M} (h : IsSesqAdjointPair H H₁ f g) :
    IsSesqAdjointPair H H₁ (-f) (-g) := fun x y ↦ by
  rw [Pi.neg_apply, Pi.neg_apply, map_neg₂, map_neg, h x y]

/-- Sesquilinear adjoint pairs are closed under pointwise subtraction. -/
theorem IsSesqAdjointPair.sub {H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} {H₁ : M₁ →ₛₗ[σ₁] M₁ →ₛₗ[σ₂] P}
    {f f' : M → M₁} {g g' : M₁ → M}
    (h : IsSesqAdjointPair H H₁ f g) (h' : IsSesqAdjointPair H H₁ f' g') :
    IsSesqAdjointPair H H₁ (f - f') (g - g') := fun x y ↦ by
  rw [Pi.sub_apply, Pi.sub_apply, map_sub₂, map_sub, h x y, h' x y]

/-- Shifting a sesquilinear adjoint pair $(f, g)$ by $\mu \cdot 1$ and $\sigma(\mu) \cdot 1$
preserves sesquilinear adjointness. -/
theorem IsSesqAdjointPair.sub_smul_one {H : M →ₛₗ[σ] M →ₗ[R] P} {f g : Module.End R M}
    (h : IsSesqAdjointPair H H f g) (μ : R) :
    IsSesqAdjointPair H H ⇑(f - μ • 1) ⇑(g - σ μ • 1) :=
  h.sub (isSesqAdjointPair_one.smul μ)

/-- **Coprime kernel orthogonality for sesquilinear adjoint pairs**: if $(f, g)$ is a sesquilinear
adjoint pair for $(H, H)$ and $p^\sigma = p.\mathrm{map}(\sigma)$ is coprime to $q$ in $R[X]$,
then $H(v, w) = 0$ whenever $p(f)(v) = 0$ and $q(g)(w) = 0$. -/
theorem IsSesqAdjointPair.apply_eq_zero_of_isCoprime_map {H : M →ₛₗ[σ] M →ₗ[R] P}
    {f g : Module.End R M} (h : IsSesqAdjointPair H H f g) {p q : R[X]}
    (hpq : IsCoprime (p.map σ) q) {v w : M}
    (hv : Polynomial.aeval f p v = 0) (hw : Polynomial.aeval g q w = 0) : H v w = 0 := by
  obtain ⟨a, b, hab⟩ := hpq
  have hw' : w = Polynomial.aeval g (p.map σ) (Polynomial.aeval g a w) := by
    rw [mul_comm a (p.map σ)] at hab
    simpa [mul_apply_eq_comp, hw] using congr(Polynomial.aeval g $hab w).symm
  rw [hw', ← h.aeval_map p, hv, map_zero₂]

/-- **Generalized eigenspace orthogonality for sesquilinear adjoint pairs**: if $(f, g)$ is a
sesquilinear adjoint pair for $(H, H)$ and $\sigma(\mu) - \nu \in R^\times$ is a unit, then $H$
pairs the generalized $\mu$-eigenspace of $f$ of order $k$ to zero against the generalized
$\nu$-eigenspace of $g$ of order $l$ for all $k, l \in \mathbb{N} \cup \{\infty\}$. -/
theorem IsSesqAdjointPair.apply_eq_zero_of_mem_genEigenspace {H : M →ₛₗ[σ] M →ₗ[R] P}
    {f g : Module.End R M} (h : IsSesqAdjointPair H H f g) {μ ν : R}
    (hμν : IsUnit (σ μ - ν)) {k l : ℕ∞} {v w : M}
    (hv : v ∈ f.genEigenspace μ k) (hw : w ∈ g.genEigenspace ν l) : H v w = 0 := by
  obtain ⟨a, -, hva⟩ := Module.End.mem_genEigenspace.mp hv
  obtain ⟨b, -, hwb⟩ := Module.End.mem_genEigenspace.mp hw
  have hcop : IsCoprime (((X - C μ) ^ a).map σ) ((X - C ν) ^ b) := by
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact (isCoprime_X_sub_C_of_isUnit_sub hμν).pow
  refine h.apply_eq_zero_of_isCoprime_map hcop ?_ ?_
  · simpa [Algebra.algebraMap_eq_smul_one] using hva
  · simpa [Algebra.algebraMap_eq_smul_one] using hwb

/-- **Eigenspace orthogonality for sesquilinear isometries**: over any commutative ring $R$, if
$f$ is $H$-isometric with $f(v) = \mu v$, $f(w) = \nu w$, and $1 - \sigma(\mu)\nu \in R^\times$,
then $H(v, w) = 0$. -/
theorem IsSesqIsometry.apply_eq_zero_of_eigenvalues {H : M →ₛₗ[σ] M →ₗ[R] P}
    {f : M → M} (hf : H.IsSesqIsometry f) {v w : M} {μ ν : R}
    (hv : f v = μ • v) (hw : f w = ν • w) (hμν : IsUnit (1 - σ μ * ν)) : H v w = 0 := by
  have heq : (1 - σ μ * ν) • H v w = 0 := by
    calc
      (1 - σ μ * ν) • H v w = H (f v) (f w) - (σ μ * ν) • H v w := by
        rw [sub_smul, one_smul, hf v w]
      _ = 0 := by rw [hv, hw, map_smulₛₗ₂, map_smul, smul_smul, sub_self]
  obtain ⟨u, hu⟩ := hμν
  rw [← hu] at heq
  simpa [← smul_assoc] using congrArg ((u⁻¹ : Rˣ).val • ·) heq
end DefsRing

section DomainEigenvalues
variable {R M P : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] [Module.IsTorsionFree R P]
  {σ : R →+* R} {H : M →ₛₗ[σ] M →ₗ[R] P}

/-- Over an integral domain $R$ with an $R$-torsion-free target $P$, every eigenvalue $\mu$ of an
$H$-self-adjoint map $f$ on an anisotropic eigenvector $v$ ($f(v) = \mu v$, $H(v, v) \neq 0$) is
fixed by $\sigma$: $\sigma(\mu) = \mu$. -/
theorem IsSesqSelfAdjoint.map_eigenvalue_eq_self {f : M → M} (hf : H.IsSesqSelfAdjoint f)
    {v : M} {μ : R} (hv : f v = μ • v) (hvv : H v v ≠ 0) : σ μ = μ := by
  have h1 : (σ μ - μ) • H v v = 0 := by
    calc
      (σ μ - μ) • H v v = H (f v) v - H v (f v) := by rw [sub_smul, hv, map_smulₛₗ₂, map_smul]
      _ = 0 := sub_eq_zero.mpr (hf v v)
  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hvv)

/-- Over an integral domain $R$ with an $R$-torsion-free target $P$, every eigenvalue $\mu$ of an
$H$-skew-adjoint map $f$ on an anisotropic eigenvector $v$ ($f(v) = \mu v$, $H(v, v) \neq 0$) is
negated by $\sigma$: $\sigma(\mu) = -\mu$. -/
theorem IsSesqSkewAdjoint.map_eigenvalue_eq_neg {f : M → M} (hf : H.IsSesqSkewAdjoint f)
    {v : M} {μ : R} (hv : f v = μ • v) (hvv : H v v ≠ 0) : σ μ = -μ := by
  have h1 : (σ μ + μ) • H v v = 0 := by
    calc
      (σ μ + μ) • H v v = H (f v) v - H v ((-f) v) := by
        rw [add_smul, Pi.neg_apply, map_neg, sub_neg_eq_add, hv, map_smulₛₗ₂, map_smul]
      _ = 0 := sub_eq_zero.mpr (hf v v)
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h1).resolve_right hvv)

/-- Over an integral domain $R$ with an $R$-torsion-free target $P$, every eigenvalue $\mu$ of an
$H$-isometric map $f$ on an anisotropic eigenvector $v$ ($f(v) = \mu v$, $H(v, v) \neq 0$) has
unit $\sigma$-norm: $\sigma(\mu)\mu = 1$. -/
theorem IsSesqIsometry.map_mul_eigenvalue_eq_one {f : M → M} (hf : H.IsSesqIsometry f)
    {v : M} {μ : R} (hv : f v = μ • v) (hvv : H v v ≠ 0) : σ μ * μ = 1 := by
  have h1 : (σ μ * μ - 1) • H v v = 0 := by
    calc
      (σ μ * μ - 1) • H v v = H (f v) (f v) - H v v := by
        rw [sub_smul, one_smul, hv, map_smulₛₗ₂, map_smul, smul_smul]
      _ = 0 := sub_eq_zero.mpr (hf v v)
  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hvv)
end DomainEigenvalues

/-! ### Finite-dimensional right adjoint, Gram matrix conjugation, and characteristic polynomials -/

section FieldBasis
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {σ : K →+* K} {H : V →ₛₗ[σ] V →ₗ[K] K}

/-- For a right-separating $\sigma$-sesquilinear form $H \colon V \times V \to K$ on a vector space
$V$ over a field $K$ and any finite basis $b$ of $V$, the Gram matrix `LinearMap.toMatrix₂ b b H`
is invertible. -/
theorem SeparatingRight.isUnit_toMatrix₂ {n : Type*} [Fintype n] [DecidableEq n]
    (hH : H.SeparatingRight) (b : Module.Basis n K V) : IsUnit (LinearMap.toMatrix₂ b b H) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← Matrix.separatingRight_iff_det_ne_zero,
    Matrix.separatingRight_iff_forall_mulVec_eq_zero]
  intro y hy
  have hv : b.equivFun.symm y = 0 := by
    refine hH (b.equivFun.symm y) fun x ↦ ?_
    rw [apply_eq_dotProduct_toMatrix₂_mulVec b b H x (b.equivFun.symm y)]
    have hy' : (RingHom.id K) ∘ b.repr (b.equivFun.symm y) = y := by
      ext j; change b.equivFun (b.equivFun.symm y) j = y j; rw [LinearEquiv.apply_symm_apply]
    rw [hy', hy, dotProduct_zero]
  exact b.equivFun.symm.injective (hv.trans (map_zero _).symm)

/-- **Gram matrix intertwining relation for sesquilinear adjoint pairs**: in any finite basis $b$
with Gram matrix $G = [H]_b$, if $(f, g)$ is a sesquilinear adjoint pair for $(H, H)$ with
matrices $M = [f]_b$ and $N = [g]_b$, then $G N = (M^\sigma)^{\mathsf{T}} G$. -/
theorem IsSesqAdjointPair.toMatrix₂_mul_toMatrix_eq {n : Type*} [Fintype n] [DecidableEq n]
    {f g : Module.End K V} (h : IsSesqAdjointPair H H f g) (b : Module.Basis n K V) :
    LinearMap.toMatrix₂ b b H * LinearMap.toMatrix b b g =
      ((LinearMap.toMatrix b b f).map σ)ᵀ * LinearMap.toMatrix₂ b b H := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    LinearMap.toMatrix₂_apply, LinearMap.toMatrix_apply]
  have hij := (h (b i) (b j)).symm
  conv_lhs at hij => rw [← b.sum_repr (g (b j))]
  conv_rhs at hij => rw [← b.sum_repr (f (b i))]
  simp only [map_sum, map_smul, map_smulₛₗ, coe_sum, Finset.sum_apply, smul_eq_mul] at hij
  exact (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _).trans hij
end FieldBasis

section FieldFinDim
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {σ : K →+* K} {H : V →ₛₗ[σ] V →ₗ[K] K}

/-- The unique **right sesquilinear adjoint** $f^\dagger \in \mathrm{End}_K(V)$ of an endomorphism
$f \in \mathrm{End}_K(V)$ with respect to a right-separating $\sigma$-sesquilinear form $H$ on a
finite-dimensional $K$-vector space $V$, characterized by $H(f(x), y) = H(x, f^\dagger(y))$ for
all $x, y \in V$. -/
noncomputable def SeparatingRight.sesqRightAdjoint (hH : H.SeparatingRight) (f : Module.End K V) :
    Module.End K V :=
  Classical.choose (exists_linearMap_forall_apply_eq_apply hH (H.comp f))

/-- Unfolding lemma for `SeparatingRight.sesqRightAdjoint`. -/
theorem SeparatingRight.sesqRightAdjoint_def (hH : H.SeparatingRight) (f : Module.End K V) :
    hH.sesqRightAdjoint f =
      Classical.choose (exists_linearMap_forall_apply_eq_apply hH (H.comp f)) := rfl

/-- Every endomorphism $f$ and its right sesquilinear adjoint `hH.sesqRightAdjoint f` form a
sesquilinear adjoint pair for $(H, H)$. -/
theorem SeparatingRight.isSesqAdjointPair_sesqRightAdjoint (hH : H.SeparatingRight)
    (f : Module.End K V) : IsSesqAdjointPair H H ⇑f ⇑(hH.sesqRightAdjoint f) :=
  Classical.choose_spec (exists_linearMap_forall_apply_eq_apply hH (H.comp f))

/-- Defining adjointness identity for the right sesquilinear adjoint:
$H(x, f^\dagger(y)) = H(f(x), y)$. -/
@[simp, grind =] theorem SeparatingRight.apply_sesqRightAdjoint (hH : H.SeparatingRight)
    (f : Module.End K V) (x y : V) : H x (hH.sesqRightAdjoint f y) = H (f x) y :=
  (hH.isSesqAdjointPair_sesqRightAdjoint f x y).symm

/-- **Uniqueness of the right sesquilinear adjoint**: for a right-separating form $H$, an
endomorphism $g$ equals `hH.sesqRightAdjoint f` if and only if $(f, g)$ is a sesquilinear adjoint
pair for $(H, H)$. -/
theorem SeparatingRight.eq_sesqRightAdjoint_iff (hH : H.SeparatingRight) {g f : Module.End K V} :
    g = hH.sesqRightAdjoint f ↔ IsSesqAdjointPair H H ⇑f ⇑g := by
  refine ⟨fun h ↦ h ▸ hH.isSesqAdjointPair_sesqRightAdjoint f, fun h ↦ ?_⟩
  ext y; refine sub_eq_zero.mp (hH _ fun x ↦ ?_)
  rw [map_sub, ← h x y, hH.apply_sesqRightAdjoint f x y, sub_self]

/-- An endomorphism $f$ is $H$-self-adjoint under a right-separating form $H$ if and only if
`hH.sesqRightAdjoint f = f`. -/
theorem SeparatingRight.isSesqSelfAdjoint_iff_sesqRightAdjoint_eq_self (hH : H.SeparatingRight)
    {f : Module.End K V} : H.IsSesqSelfAdjoint ⇑f ↔ hH.sesqRightAdjoint f = f := by
  rw [IsSesqSelfAdjoint, ← hH.eq_sesqRightAdjoint_iff, eq_comm]

/-- The right sesquilinear adjoint of the zero endomorphism is zero: $0^\dagger = 0$. -/
@[simp] theorem SeparatingRight.sesqRightAdjoint_zero (hH : H.SeparatingRight) :
    hH.sesqRightAdjoint 0 = 0 :=
  ((hH.eq_sesqRightAdjoint_iff (g := 0) (f := 0)).mpr isSesqAdjointPair_zero).symm

/-- The right sesquilinear adjoint of the identity endomorphism is the identity:
$1^\dagger = 1$. -/
@[simp] theorem SeparatingRight.sesqRightAdjoint_one (hH : H.SeparatingRight) :
    hH.sesqRightAdjoint 1 = 1 :=
  ((hH.eq_sesqRightAdjoint_iff (g := 1) (f := 1)).mpr isSesqAdjointPair_one).symm

/-- The right sesquilinear adjoint is additive:
$(f_1 + f_2)^\dagger = f_1^\dagger + f_2^\dagger$. -/
theorem SeparatingRight.sesqRightAdjoint_add (hH : H.SeparatingRight) (f₁ f₂ : Module.End K V) :
    hH.sesqRightAdjoint (f₁ + f₂) = hH.sesqRightAdjoint f₁ + hH.sesqRightAdjoint f₂ :=
  ((hH.eq_sesqRightAdjoint_iff (f := f₁ + f₂)).mpr
    ((hH.isSesqAdjointPair_sesqRightAdjoint f₁).add
      (hH.isSesqAdjointPair_sesqRightAdjoint f₂))).symm

/-- The right sesquilinear adjoint is $\sigma$-semilinear: $(c f)^\dagger = \sigma(c) f^\dagger$. -/
theorem SeparatingRight.sesqRightAdjoint_smul (hH : H.SeparatingRight) (c : K)
    (f : Module.End K V) : hH.sesqRightAdjoint (c • f) = σ c • hH.sesqRightAdjoint f :=
  ((hH.eq_sesqRightAdjoint_iff (f := c • f)).mpr
    ((hH.isSesqAdjointPair_sesqRightAdjoint f).smul c)).symm

/-- The right sesquilinear adjoint reverses multiplication:
$(f_1 f_2)^\dagger = f_2^\dagger f_1^\dagger$. -/
theorem SeparatingRight.sesqRightAdjoint_mul (hH : H.SeparatingRight) (f₁ f₂ : Module.End K V) :
    hH.sesqRightAdjoint (f₁ * f₂) = hH.sesqRightAdjoint f₂ * hH.sesqRightAdjoint f₁ :=
  ((hH.eq_sesqRightAdjoint_iff (f := f₁ * f₂)).mpr
    ((hH.isSesqAdjointPair_sesqRightAdjoint f₁).mul
      (hH.isSesqAdjointPair_sesqRightAdjoint f₂))).symm

private lemma toMatrix_eq_conj_map_transpose (hH : H.SeparatingRight) {f g : Module.End K V}
    (h : IsSesqAdjointPair H H ⇑f ⇑g) :
    let b := Module.finBasis K V
    let u := (hH.isUnit_toMatrix₂ b).unit
    LinearMap.toMatrix b b g =
      (u⁻¹).val * ((LinearMap.toMatrix b b f).map σ)ᵀ * u.val := by
  intro b u
  have hmat := h.toMatrix₂_mul_toMatrix_eq b
  have hu : (u.val : Matrix _ _ K) = LinearMap.toMatrix₂ b b H := IsUnit.unit_spec _
  rw [← hu] at hmat
  calc
    LinearMap.toMatrix b b g = (u⁻¹).val * (u.val * LinearMap.toMatrix b b g) := by
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    _ = (u⁻¹).val * (((LinearMap.toMatrix b b f).map σ)ᵀ * u.val) := by rw [hmat]
    _ = (u⁻¹).val * ((LinearMap.toMatrix b b f).map σ)ᵀ * u.val :=
      (Matrix.mul_assoc _ _ _).symm

/-- **Conjugate characteristic polynomial of a sesquilinear adjoint pair**: for any
right-separating $\sigma$-sesquilinear form $H$ on a finite-dimensional $K$-vector space $V$ and
any sesquilinear adjoint pair $(f, g)$, $\chi_g(X) = \chi_f^\sigma(X)$. -/
theorem IsSesqAdjointPair.charpoly_eq_map (hH : H.SeparatingRight) {f g : Module.End K V}
    (h : IsSesqAdjointPair H H ⇑f ⇑g) : g.charpoly = f.charpoly.map σ := by
  let b := Module.finBasis K V
  rw [← LinearMap.charpoly_toMatrix g b, ← LinearMap.charpoly_toMatrix f b,
    toMatrix_eq_conj_map_transpose hH h, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Units.mul_inv, Matrix.one_mul, Matrix.charpoly_transpose, Matrix.charpoly_map]

/-- Every $H$-self-adjoint endomorphism under a right-separating $\sigma$-sesquilinear form $H$
has $\sigma$-invariant characteristic polynomial: $\chi_f^\sigma(X) = \chi_f(X)$. -/
theorem IsSesqSelfAdjoint.charpoly_map_eq_self (hH : H.SeparatingRight) {f : Module.End K V}
    (hf : H.IsSesqSelfAdjoint ⇑f) : f.charpoly.map σ = f.charpoly :=
  (IsSesqAdjointPair.charpoly_eq_map hH hf).symm

/-- **Kernel dimension equality for sesquilinear adjoint pairs**: for any right-separating
$\sigma$-sesquilinear form $H$ on a finite-dimensional $K$-vector space $V$ (including in
particular when $H$ is nondegenerate and $\sigma$ is a field automorphism) and any sesquilinear
adjoint pair $(f, g)$, $\dim_K \ker(g) = \dim_K \ker(f)$. -/
theorem IsSesqAdjointPair.finrank_ker_eq (hH : H.SeparatingRight) {f g : Module.End K V}
    (h : IsSesqAdjointPair H H ⇑f ⇑g) : finrank K (ker g) = finrank K (ker f) := by
  let b := Module.finBasis K V
  let u := (hH.isUnit_toMatrix₂ b).unit
  have hrk : (LinearMap.toMatrix b b g).rank = (LinearMap.toMatrix b b f).rank := by
    let g_act : ConjAct (GL _ K) := ConjAct.toConjAct (u⁻¹)
    have hconj : LinearMap.toMatrix b b g = g_act • ((LinearMap.toMatrix b b f).map σ)ᵀ := by
      rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]
      exact toMatrix_eq_conj_map_transpose hH h
    rw [hconj, Matrix.rank_conjAct_smul, Matrix.rank_transpose, Matrix.rank_map]
  rw [LinearMap.rank_toMatrix g b b, LinearMap.rank_toMatrix f b b] at hrk
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  omega

/-- **Generalized eigenspace multiplicity equality for sesquilinear adjoint pairs**: for any
right-separating $\sigma$-sesquilinear form $H$ on a finite-dimensional $K$-vector space $V$, any
sesquilinear adjoint pair $(f, g)$, any scalar $\mu \in K$, and any exponent $k \in \mathbb{N} \cup
\{\infty\}$, $\dim_K \mathrm{genEigenspace}_g(\sigma(\mu), k) = \dim_K
\mathrm{genEigenspace}_f(\mu, k)$. -/
theorem IsSesqAdjointPair.finrank_genEigenspace_eq (hH : H.SeparatingRight) {f g : Module.End K V}
    (h : IsSesqAdjointPair H H ⇑f ⇑g) (μ : K) (k : ℕ∞) :
    finrank K (g.genEigenspace (σ μ) k) = finrank K (f.genEigenspace μ k) := by
  have key : ∀ n : ℕ, finrank K (g.genEigenspace (σ μ) n) = finrank K (f.genEigenspace μ n) :=
    fun n ↦ by
      rw [Module.End.genEigenspace_nat, Module.End.genEigenspace_nat]
      exact ((h.sub_smul_one μ).pow n).finrank_ker_eq hH
  induction k using ENat.recTopCoe with
  | top =>
    rw [show g.genEigenspace (σ μ) ⊤ = _ from g.maxGenEigenspace_eq_genEigenspace_finrank (σ μ),
      show f.genEigenspace μ ⊤ = _ from f.maxGenEigenspace_eq_genEigenspace_finrank μ]
    exact key _
  | coe n => exact key n
end FieldFinDim

/-! ### Field automorphism enhancements for separation and Riesz bijectivity -/

section FieldAutomorphism
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {σ σ' : K →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  {H : V →ₛₗ[σ] V →ₗ[K] K}

include σ' in
/-- When $\sigma \colon K \xrightarrow{\sim} K$ is a field automorphism on a finite-dimensional
$K$-vector space $V$, a $\sigma$-sesquilinear form $H \colon V \times V \to K$ is left-separating
if and only if it is right-separating. -/
theorem separatingLeft_iff_separatingRight_of_ringHomInvPair :
    H.SeparatingLeft ↔ H.SeparatingRight := by
  have hrad : finrank K (TauCeti.leftRadical H) = finrank K (TauCeti.rightRadical H) := by
    have h := TauCeti.finrank_add_finrank_rightRadical_eq (σ' := σ') H
    omega
  rw [TauCeti.separatingLeft_iff_leftRadical_eq_bot,
    TauCeti.separatingRight_iff_rightRadical_eq_bot,
    ← Submodule.finrank_eq_zero (R := K), ← Submodule.finrank_eq_zero (R := K), hrad]

include σ' in
/-- When $\sigma \colon K \xrightarrow{\sim} K$ is a field automorphism on a finite-dimensional
$K$-vector space $V$, $H$ is nondegenerate if and only if $H$ is left-separating. -/
theorem nondegenerate_iff_separatingLeft_of_ringHomInvPair :
    H.Nondegenerate ↔ H.SeparatingLeft :=
  ⟨fun h ↦ h.1, fun h ↦
    ⟨h, (separatingLeft_iff_separatingRight_of_ringHomInvPair (σ := σ) (σ' := σ')).mp h⟩⟩

include σ' in
/-- When $\sigma \colon K \xrightarrow{\sim} K$ is a field automorphism on a finite-dimensional
$K$-vector space $V$, $H$ is nondegenerate if and only if $H$ is right-separating. -/
theorem nondegenerate_iff_separatingRight_of_ringHomInvPair :
    H.Nondegenerate ↔ H.SeparatingRight :=
  ⟨fun h ↦ h.2, fun h ↦
    ⟨(separatingLeft_iff_separatingRight_of_ringHomInvPair (σ := σ) (σ' := σ')).mpr h, h⟩⟩

include σ' in
/-- **Semilinear Riesz bijectivity criterion**: when $\sigma \colon K \xrightarrow{\sim} K$ is a
field automorphism on a finite-dimensional $K$-vector space $V$, a $\sigma$-sesquilinear form
$H \colon V \times V \to K$ is nondegenerate if and only if $H \colon V \to \mathrm{Dual}_K(V)$ is
bijective. -/
theorem nondegenerate_iff_bijective_of_ringHomInvPair :
    H.Nondegenerate ↔ Function.Bijective H := by
  rw [nondegenerate_iff_separatingLeft_of_ringHomInvPair (σ := σ) (σ' := σ'),
    separatingLeft_iff_ker_eq_bot, ker_eq_bot]
  refine ⟨fun hinj ↦ ⟨hinj, fun φ ↦ ?_⟩, fun hbij ↦ hbij.1⟩
  let b := Module.finBasis K V
  have hsepR : H.SeparatingRight :=
    (separatingLeft_iff_separatingRight_of_ringHomInvPair (σ := σ) (σ' := σ')).mp
      (separatingLeft_iff_ker_eq_bot.mpr (ker_eq_bot.mpr hinj))
  let G := LinearMap.toMatrix₂ b b H
  have hGT : IsUnit Gᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hsepR.isUnit_toMatrix₂ b
  let u := hGT.unit
  let c : Fin (finrank K V) → K := fun j ↦ φ (b j)
  let w : Fin (finrank K V) → K := (u⁻¹).val *ᵥ c
  refine ⟨b.equivFun.symm (σ' ∘ w), b.ext fun j ↦ ?_⟩
  rw [apply_eq_dotProduct_toMatrix₂_mulVec b b H _ (b j)]
  have hw' : σ ∘ b.repr (b.equivFun.symm (σ' ∘ w)) = w := by
    ext i; change σ (b.equivFun (b.equivFun.symm (σ' ∘ w)) i) = w i
    rw [LinearEquiv.apply_symm_apply]; exact RingHomInvPair.comp_apply_eq₂
  have hbj : (RingHom.id K) ∘ b.repr (b j) = Pi.single j (1 : K) := by
    ext k; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hmul : Gᵀ *ᵥ w = c := by
    have hut : (u.val : Matrix _ _ K) = Gᵀ := IsUnit.unit_spec hGT
    calc
      Gᵀ *ᵥ w = u.val *ᵥ ((u⁻¹).val *ᵥ c) := by rw [← hut]
      _ = (u.val * (u⁻¹).val) *ᵥ c := by rw [Matrix.mulVec_mulVec]
      _ = c := by rw [Units.mul_inv, Matrix.one_mulVec]
  rw [hw', hbj, dotProduct_mulVec, dotProduct_single_one, ← mulVec_transpose, hmul]
end FieldAutomorphism
end LinearMap

/-! ### Sesquilinear Cayley transform duality -/

namespace Module.End
section SesqPolarization
variable {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] {σ₁ σ₂ : R →+* R}

private theorem sesq_one_add_sub_one_sub (H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) (f : Module.End R M)
    (v w : M) :
    H ((1 + f) v) ((1 + f) w) - H ((1 - f) v) ((1 - f) w) =
      (2 : R) • (H (f v) w + H v (f w)) := by
  simp only [LinearMap.add_apply, LinearMap.sub_apply, _root_.one_apply_eq_self,
    map_add, map_sub, two_smul]
  abel
end SesqPolarization

section SesqCayley
variable {R M P : Type*} [CommRing R] [Invertible (2 : R)]
  [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] {σ₁ σ₂ : R →+* R}

/-- **Sesquilinear Cayley transform duality**: over a commutative ring $R$ with `Invertible (2 : R)`
and for any $(\sigma_1, \sigma_2)$-sesquilinear map $H \colon M \times M \to P$ (without symmetry,
hermiticity, nondegeneracy, or finiteness assumptions), the Cayley transform $\mathcal{C}(f) =
(1 + f)(1 - f)^{-1}$ is $H$-isometric if and only if $f$ is $H$-skew-adjoint. -/
theorem isSesqIsometry_cayleyTransform_iff_isSesqSkewAdjoint
    (H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) (f : Module.End R M) (hf : IsUnit (1 - f)) :
    H.IsSesqIsometry ⇑(cayleyTransform f hf) ↔ H.IsSesqSkewAdjoint ⇑f := by
  rw [LinearMap.isSesqIsometry_iff, LinearMap.isSesqSkewAdjoint_iff]
  constructor
  · intro hiso v w
    have hpol := sesq_one_add_sub_one_sub H f v w
    rw [← cayleyTransform_one_sub_apply f hf v, ← cayleyTransform_one_sub_apply f hf w,
      hiso ((1 - f) v) ((1 - f) w), sub_self] at hpol
    have hzero : H (f v) w + H v (f w) = 0 := by
      simpa [invOf_smul_smul] using congrArg (⅟(2 : R) • ·) hpol.symm
    exact eq_neg_of_add_eq_zero_left hzero
  · intro hskew x y
    let v : M := (↑hf.unit⁻¹ : Module.End R M) x
    let w : M := (↑hf.unit⁻¹ : Module.End R M) y
    have hv : (1 - f) v = x := by
      have h := DFunLike.congr_fun (IsUnit.mul_val_inv hf) x
      rwa [_root_.mul_apply_eq_comp, _root_.one_apply_eq_self] at h
    have hw : (1 - f) w = y := by
      have h := DFunLike.congr_fun (IsUnit.mul_val_inv hf) y
      rwa [_root_.mul_apply_eq_comp, _root_.one_apply_eq_self] at h
    have hpol := sesq_one_add_sub_one_sub H f v w
    rw [← cayleyTransform_one_sub_apply f hf v, ← cayleyTransform_one_sub_apply f hf w,
      hv, hw, hskew v w, neg_add_cancel, smul_zero, sub_eq_zero] at hpol
    exact hpol

/-- **Inverse sesquilinear Cayley transform duality**: over a commutative ring $R$ with
`Invertible (2 : R)` and for any $(\sigma_1, \sigma_2)$-sesquilinear map $H \colon M \times M \to
P$, the inverse Cayley transform $\mathcal{C}^{-1}(u) = (u - 1)(1 + u)^{-1}$ is $H$-skew-adjoint
if and only if $u$ is $H$-isometric. -/
theorem isSesqSkewAdjoint_invCayleyTransform_iff_isSesqIsometry
    (H : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) (u : Module.End R M) (hu : IsUnit (1 + u)) :
    H.IsSesqSkewAdjoint ⇑(invCayleyTransform u hu) ↔ H.IsSesqIsometry ⇑u := by
  have hc := isUnit_one_sub_invCayleyTransform u hu
  rw [← isSesqIsometry_cayleyTransform_iff_isSesqSkewAdjoint H (invCayleyTransform u hu) hc,
    cayleyTransform_invCayleyTransform u hu hc]
end SesqCayley
end Module.End

/-! ### Nontrivial definite and indefinite Hermitian witnesses on `Fin 2 → ℂ` -/

namespace LinearMap
section ComplexWitnesses
open scoped ComplexOrder
/-- Coordinate swap $(x_0, x_1) \mapsto (x_1, x_0)$ on `Fin 2 → ℂ`, serving as a nontrivial
`stdHermitianFinTwo`-self-adjoint operator that is not `stdHermitianFinTwo`-skew-adjoint. -/
def complexSwapEndoFinTwo : Module.End ℂ (Fin 2 → ℂ) where
  toFun x i := if i = 0 then x 1 else x 0
  map_add' x y := by ext i; by_cases hi : i = 0 <;> simp [hi]
  map_smul' c x := by ext i; by_cases hi : i = 0 <;> simp [hi]

/-- Coordinatewise evaluation formula for `complexSwapEndoFinTwo`. -/
theorem complexSwapEndoFinTwo_apply (x : Fin 2 → ℂ) (i : Fin 2) :
    complexSwapEndoFinTwo x i = if i = 0 then x 1 else x 0 := rfl

/-- Zeroth coordinate of `complexSwapEndoFinTwo x`. -/
@[simp, grind =] theorem complexSwapEndoFinTwo_apply_zero (x : Fin 2 → ℂ) :
    complexSwapEndoFinTwo x 0 = x 1 := rfl

/-- First coordinate of `complexSwapEndoFinTwo x`. -/
@[simp, grind =] theorem complexSwapEndoFinTwo_apply_one (x : Fin 2 → ℂ) :
    complexSwapEndoFinTwo x 1 = x 0 := rfl

/-- Skew-Hermitian quarter-turn $(x_0, x_1) \mapsto (-x_1, x_0)$ on `Fin 2 → ℂ`, simultaneously
`stdHermitianFinTwo`-skew-adjoint and `lorentzHermitianFinTwo`-self-adjoint. -/
def complexSkewRotEndoFinTwo : Module.End ℂ (Fin 2 → ℂ) where
  toFun x i := if i = 0 then -x 1 else x 0
  map_add' x y := by ext i; by_cases hi : i = 0 <;> simp [hi, add_comm]
  map_smul' c x := by ext i; by_cases hi : i = 0 <;> simp [hi]

/-- Coordinatewise evaluation formula for `complexSkewRotEndoFinTwo`. -/
theorem complexSkewRotEndoFinTwo_apply (x : Fin 2 → ℂ) (i : Fin 2) :
    complexSkewRotEndoFinTwo x i = if i = 0 then -x 1 else x 0 := rfl

/-- Zeroth coordinate of `complexSkewRotEndoFinTwo x`. -/
@[simp, grind =] theorem complexSkewRotEndoFinTwo_apply_zero (x : Fin 2 → ℂ) :
    complexSkewRotEndoFinTwo x 0 = -x 1 := rfl

/-- First coordinate of `complexSkewRotEndoFinTwo x`. -/
@[simp, grind =] theorem complexSkewRotEndoFinTwo_apply_one (x : Fin 2 → ℂ) :
    complexSkewRotEndoFinTwo x 1 = x 0 := rfl

/-- Nilpotent shear $(x_0, x_1) \mapsto (x_1, 0)$ on `Fin 2 → ℂ`, serving as a negative witness
for self-adjointness, skew-adjointness, and isometry. -/
def complexShearEndoFinTwo : Module.End ℂ (Fin 2 → ℂ) where
  toFun x i := if i = 0 then x 1 else 0
  map_add' x y := by ext i; by_cases hi : i = 0 <;> simp [hi]
  map_smul' c x := by ext i; by_cases hi : i = 0 <;> simp [hi]

/-- Coordinatewise evaluation formula for `complexShearEndoFinTwo`. -/
theorem complexShearEndoFinTwo_apply (x : Fin 2 → ℂ) (i : Fin 2) :
    complexShearEndoFinTwo x i = if i = 0 then x 1 else 0 := rfl

/-- Zeroth coordinate of `complexShearEndoFinTwo x`. -/
@[simp, grind =] theorem complexShearEndoFinTwo_apply_zero (x : Fin 2 → ℂ) :
    complexShearEndoFinTwo x 0 = x 1 := rfl

/-- First coordinate of `complexShearEndoFinTwo x`. -/
@[simp, grind =] theorem complexShearEndoFinTwo_apply_one (x : Fin 2 → ℂ) :
    complexShearEndoFinTwo x 1 = 0 := rfl

/-- `lorentzHermitianFinTwo` is nondegenerate on `Fin 2 → ℂ`. -/
theorem nondegenerate_lorentzHermitianFinTwo : lorentzHermitianFinTwo.Nondegenerate := by
  rw [nondegenerate_iff_separatingRight_of_ringHomInvPair
    (σ := starRingEnd ℂ) (σ' := starRingEnd ℂ)]
  intro y hy; ext i; fin_cases i
  · simpa [Pi.single_apply] using hy (Pi.single 0 1)
  · have h1 := hy (Pi.single 1 1)
    simp only [lorentzHermitianFinTwo_apply, Pi.single_eq_of_ne Fin.zero_ne_one, star_zero,
      zero_mul, Pi.single_eq_same, star_one, one_mul, zero_sub, neg_eq_zero] at h1
    exact h1

/-- `complexSwapEndoFinTwo` is `stdHermitianFinTwo`-self-adjoint. -/
theorem isSesqSelfAdjoint_stdHermitianFinTwo_swap :
    stdHermitianFinTwo.IsSesqSelfAdjoint ⇑complexSwapEndoFinTwo := fun x y ↦ by
  simp only [stdHermitianFinTwo_apply, complexSwapEndoFinTwo_apply_zero,
    complexSwapEndoFinTwo_apply_one]
  ring

/-- `complexShearEndoFinTwo` is not `stdHermitianFinTwo`-self-adjoint. -/
theorem not_isSesqSelfAdjoint_stdHermitianFinTwo_shear :
    ¬ stdHermitianFinTwo.IsSesqSelfAdjoint ⇑complexShearEndoFinTwo := by
  intro h; have h01 := h (Pi.single 1 1) (Pi.single 0 1); simp at h01

/-- `complexSkewRotEndoFinTwo` is `lorentzHermitianFinTwo`-self-adjoint on the indefinite
Hermitian plane `Fin 2 → ℂ` (real characteristic polynomial $X^2 + 1$, isotropic eigenvectors for
$\pm i$). -/
theorem isSesqSelfAdjoint_lorentzHermitianFinTwo_skewRot :
    lorentzHermitianFinTwo.IsSesqSelfAdjoint ⇑complexSkewRotEndoFinTwo := fun x y ↦ by
  simp only [lorentzHermitianFinTwo_apply, complexSkewRotEndoFinTwo_apply_zero,
    complexSkewRotEndoFinTwo_apply_one, star_neg]
  ring

/-- `complexShearEndoFinTwo` is not `lorentzHermitianFinTwo`-self-adjoint. -/
theorem not_isSesqSelfAdjoint_lorentzHermitianFinTwo_shear :
    ¬ lorentzHermitianFinTwo.IsSesqSelfAdjoint ⇑complexShearEndoFinTwo := by
  intro h; have h01 := h (Pi.single 1 1) (Pi.single 0 1); simp at h01

/-- `complexSkewRotEndoFinTwo` is `stdHermitianFinTwo`-skew-adjoint. -/
theorem isSesqSkewAdjoint_stdHermitianFinTwo_skewRot :
    stdHermitianFinTwo.IsSesqSkewAdjoint ⇑complexSkewRotEndoFinTwo := by
  rw [isSesqSkewAdjoint_iff]; intro x y
  simp only [stdHermitianFinTwo_apply, complexSkewRotEndoFinTwo_apply_zero,
    complexSkewRotEndoFinTwo_apply_one, star_neg]
  ring

/-- `complexSwapEndoFinTwo` is not `stdHermitianFinTwo`-skew-adjoint. -/
theorem not_isSesqSkewAdjoint_stdHermitianFinTwo_swap :
    ¬ stdHermitianFinTwo.IsSesqSkewAdjoint ⇑complexSwapEndoFinTwo := by
  rw [isSesqSkewAdjoint_iff]; intro h
  have h01 := h (Pi.single 0 1) (Pi.single 1 1)
  norm_num [Pi.single_apply] at h01

/-- The shifted operator $1 - J$ for $J = \mathrm{complexSkewRotEndoFinTwo}$ is a unit in
`Module.End ℂ (Fin 2 → ℂ)`, with explicit two-sided inverse $\frac{1}{2}(1 + J)$. -/
theorem isUnit_one_sub_complexSkewRotEndoFinTwo :
    IsUnit (1 - complexSkewRotEndoFinTwo) := by
  have hsq : complexSkewRotEndoFinTwo * complexSkewRotEndoFinTwo = -1 := by
    apply LinearMap.ext; intro x; funext i; fin_cases i
    · change complexSkewRotEndoFinTwo (complexSkewRotEndoFinTwo x) 0 = (-x) 0
      rw [complexSkewRotEndoFinTwo_apply_zero, complexSkewRotEndoFinTwo_apply_one, Pi.neg_apply]
    · change complexSkewRotEndoFinTwo (complexSkewRotEndoFinTwo x) 1 = (-x) 1
      rw [complexSkewRotEndoFinTwo_apply_one, complexSkewRotEndoFinTwo_apply_zero, Pi.neg_apply]
  refine isUnit_iff_exists.mpr ⟨(2⁻¹ : ℂ) • (1 + complexSkewRotEndoFinTwo), ?_, ?_⟩
  · calc
      (1 - complexSkewRotEndoFinTwo) * ((2⁻¹ : ℂ) • (1 + complexSkewRotEndoFinTwo))
        = (2⁻¹ : ℂ) • (1 - complexSkewRotEndoFinTwo * complexSkewRotEndoFinTwo) := by
            rw [mul_smul_comm]; congr 1
            simp only [mul_add, sub_mul, mul_one, one_mul]; abel
      _ = 1 := by rw [hsq, sub_neg_eq_add, ← two_smul ℂ (1 : Module.End ℂ _), smul_smul]; norm_num
  · calc
      ((2⁻¹ : ℂ) • (1 + complexSkewRotEndoFinTwo)) * (1 - complexSkewRotEndoFinTwo)
        = (2⁻¹ : ℂ) • (1 - complexSkewRotEndoFinTwo * complexSkewRotEndoFinTwo) := by
            rw [smul_mul_assoc]; congr 1
            simp only [add_mul, mul_sub, mul_one, one_mul]; abel
      _ = 1 := by rw [hsq, sub_neg_eq_add, ← two_smul ℂ (1 : Module.End ℂ _), smul_smul]; norm_num

/-- **Cayley transform unitary witness on `Fin 2 → ℂ`**: the Cayley transform of the
`stdHermitianFinTwo`-skew-adjoint operator `complexSkewRotEndoFinTwo` is a nontrivial
`stdHermitianFinTwo`-isometry distinct from `1`. -/
theorem isSesqIsometry_cayleyTransform_complexSkewRotEndoFinTwo :
    stdHermitianFinTwo.IsSesqIsometry
      ⇑(Module.End.cayleyTransform complexSkewRotEndoFinTwo
        isUnit_one_sub_complexSkewRotEndoFinTwo) ∧
      Module.End.cayleyTransform complexSkewRotEndoFinTwo
        isUnit_one_sub_complexSkewRotEndoFinTwo ≠ 1 := by
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  refine ⟨(Module.End.isSesqIsometry_cayleyTransform_iff_isSesqSkewAdjoint
      stdHermitianFinTwo complexSkewRotEndoFinTwo
      isUnit_one_sub_complexSkewRotEndoFinTwo).mpr
      isSesqSkewAdjoint_stdHermitianFinTwo_skewRot, fun h1 ↦ ?_⟩
  have hpow :
      (Module.End.cayleyTransform complexSkewRotEndoFinTwo
        isUnit_one_sub_complexSkewRotEndoFinTwo - 1) ^ 1 = 0 := by rw [h1, sub_self, pow_one]
  have h0 : complexSkewRotEndoFinTwo = 0 := by
    simpa [pow_one] using
      (Module.End.cayleyTransform_sub_one_pow_eq_zero_iff complexSkewRotEndoFinTwo
        isUnit_one_sub_complexSkewRotEndoFinTwo 1).mp hpow
  have h01 := congrFun (DFunLike.congr_fun h0 (Pi.single 0 1)) 1
  simp at h01

/-- `complexShearEndoFinTwo` is not `stdHermitianFinTwo`-isometric. -/
theorem not_isSesqIsometry_stdHermitianFinTwo_shear :
    ¬ stdHermitianFinTwo.IsSesqIsometry ⇑complexShearEndoFinTwo := by
  intro h; have h00 := h (Pi.single 0 1) (Pi.single 0 1); simp at h00

/-- `(complexSwapEndoFinTwo, complexSkewRotEndoFinTwo)` forms a nontrivial sesquilinear adjoint
pair for `(stdHermitianFinTwo, lorentzHermitianFinTwo)` on `Fin 2 → ℂ`. -/
theorem isSesqAdjointPair_stdHermitianFinTwo_lorentzHermitianFinTwo_swap_skewRot :
    IsSesqAdjointPair stdHermitianFinTwo lorentzHermitianFinTwo
      ⇑complexSwapEndoFinTwo ⇑complexSkewRotEndoFinTwo := fun x y ↦ by
  simp only [lorentzHermitianFinTwo_apply, stdHermitianFinTwo_apply,
    complexSwapEndoFinTwo_apply_zero, complexSwapEndoFinTwo_apply_one,
    complexSkewRotEndoFinTwo_apply_zero, complexSkewRotEndoFinTwo_apply_one]
  ring

/-- `(complexSwapEndoFinTwo, complexSwapEndoFinTwo)` does not form a sesquilinear adjoint pair for
`(stdHermitianFinTwo, lorentzHermitianFinTwo)` on `Fin 2 → ℂ`. -/
theorem not_isSesqAdjointPair_stdHermitianFinTwo_lorentzHermitianFinTwo_swap_swap :
    ¬ IsSesqAdjointPair stdHermitianFinTwo lorentzHermitianFinTwo
      ⇑complexSwapEndoFinTwo ⇑complexSwapEndoFinTwo := by
  intro h
  have h01 := h (Pi.single 0 1) (Pi.single 1 1)
  norm_num [Pi.single_apply] at h01

/-- Non-vacuity and non-tautology witnesses for `IsSesqAdjointPair` on the nontrivial carrier
`Fin 2 → ℂ`: there exist non-zero, distinct endomorphisms forming a sesquilinear adjoint pair for
`(stdHermitianFinTwo, lorentzHermitianFinTwo)`, as well as endomorphisms failing to form a
sesquilinear adjoint pair. -/
theorem exists_nontrivial_isSesqAdjointPair_finTwo :
    (∃ f g : Module.End ℂ (Fin 2 → ℂ),
      IsSesqAdjointPair stdHermitianFinTwo lorentzHermitianFinTwo ⇑f ⇑g ∧
        f ≠ 0 ∧ g ≠ 0 ∧ f ≠ g) ∧
    (∃ f g : Module.End ℂ (Fin 2 → ℂ),
      ¬ IsSesqAdjointPair stdHermitianFinTwo lorentzHermitianFinTwo ⇑f ⇑g) := by
  refine ⟨⟨complexSwapEndoFinTwo, complexSkewRotEndoFinTwo,
      isSesqAdjointPair_stdHermitianFinTwo_lorentzHermitianFinTwo_swap_skewRot, ?_, ?_, ?_⟩,
    ⟨complexSwapEndoFinTwo, complexSwapEndoFinTwo,
      not_isSesqAdjointPair_stdHermitianFinTwo_lorentzHermitianFinTwo_swap_swap⟩⟩
  · intro h; have h0 := congrFun (DFunLike.congr_fun h (Pi.single 1 1)) 0; simp at h0
  · intro h; have h1 := congrFun (DFunLike.congr_fun h (Pi.single 0 1)) 1; simp at h1
  · intro h; have h0 := congrFun (DFunLike.congr_fun h (Pi.single 1 1)) 0; norm_num at h0

/-- Non-vacuity and non-tautology summary on `Fin 2 → ℂ`: both `stdHermitianFinTwo` and
`lorentzHermitianFinTwo` are nondegenerate, and each of `IsSesqSelfAdjoint` (positive-definite and
indefinite Hermitian), `IsSesqSkewAdjoint`, and `IsSesqIsometry` admits both non-scalar/non-zero
positive witnesses and negative witnesses. -/
theorem exists_nontrivial_sesqAdjoint_witnesses_finTwo :
    stdHermitianFinTwo.Nondegenerate ∧
    lorentzHermitianFinTwo.Nondegenerate ∧
    (∃ f : Module.End ℂ (Fin 2 → ℂ),
      stdHermitianFinTwo.IsSesqSelfAdjoint ⇑f ∧ f ≠ 0 ∧ f ≠ 1) ∧
    (∃ f : Module.End ℂ (Fin 2 → ℂ), ¬ stdHermitianFinTwo.IsSesqSelfAdjoint ⇑f) ∧
    (∃ f : Module.End ℂ (Fin 2 → ℂ),
      lorentzHermitianFinTwo.IsSesqSelfAdjoint ⇑f ∧
        ¬ stdHermitianFinTwo.IsSesqSelfAdjoint ⇑f) ∧
    (∃ f : Module.End ℂ (Fin 2 → ℂ), ¬ lorentzHermitianFinTwo.IsSesqSelfAdjoint ⇑f) ∧
    (∃ f : Module.End ℂ (Fin 2 → ℂ),
      stdHermitianFinTwo.IsSesqSkewAdjoint ⇑f ∧ f ≠ 0) ∧
    (∃ f : Module.End ℂ (Fin 2 → ℂ), ¬ stdHermitianFinTwo.IsSesqSkewAdjoint ⇑f) ∧
    (∃ u : Module.End ℂ (Fin 2 → ℂ),
      stdHermitianFinTwo.IsSesqIsometry ⇑u ∧ u ≠ 1) ∧
    (∃ u : Module.End ℂ (Fin 2 → ℂ), ¬ stdHermitianFinTwo.IsSesqIsometry ⇑u) := by
  refine ⟨isPosDef_stdHermitianFinTwo.nondegenerate, nondegenerate_lorentzHermitianFinTwo,
    ⟨complexSwapEndoFinTwo, isSesqSelfAdjoint_stdHermitianFinTwo_swap, ?_, ?_⟩,
    ⟨complexShearEndoFinTwo, not_isSesqSelfAdjoint_stdHermitianFinTwo_shear⟩,
    ⟨complexSkewRotEndoFinTwo, isSesqSelfAdjoint_lorentzHermitianFinTwo_skewRot, ?_⟩,
    ⟨complexShearEndoFinTwo, not_isSesqSelfAdjoint_lorentzHermitianFinTwo_shear⟩,
    ⟨complexSkewRotEndoFinTwo, isSesqSkewAdjoint_stdHermitianFinTwo_skewRot, ?_⟩,
    ⟨complexSwapEndoFinTwo, not_isSesqSkewAdjoint_stdHermitianFinTwo_swap⟩,
    ⟨Module.End.cayleyTransform complexSkewRotEndoFinTwo isUnit_one_sub_complexSkewRotEndoFinTwo,
      isSesqIsometry_cayleyTransform_complexSkewRotEndoFinTwo.1,
      isSesqIsometry_cayleyTransform_complexSkewRotEndoFinTwo.2⟩,
    ⟨complexShearEndoFinTwo, not_isSesqIsometry_stdHermitianFinTwo_shear⟩⟩
  · intro h; have h0 := congrFun (DFunLike.congr_fun h (Pi.single 1 1)) 0; simp at h0
  · intro h; have h0 := congrFun (DFunLike.congr_fun h (Pi.single 0 1)) 0; simp at h0
  · intro h; have h01 := h (Pi.single 0 1) (Pi.single 1 1); norm_num [Pi.single_apply] at h01
  · intro h; have h1 := congrFun (DFunLike.congr_fun h (Pi.single 0 1)) 1; simp at h1
end ComplexWitnesses
end LinearMap
