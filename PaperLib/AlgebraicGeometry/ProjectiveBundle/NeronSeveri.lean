module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.SesquilinearForm.NumericalQuotient.Basic

/-!
# Projective Bundle Néron–Severi Numerical Descent and Hyperbolic Plane Splittings

This module develops the module-theoretic intersection theory of Néron–Severi numerical quotients
and relative hyperplane–fibre pairs on projective bundles on top of
`TauCeti.LeftNumericalQuotient`:

1. **Numerically invariant bilinear forms and descent (`def:neron-severi-lattice`,
   `thm:neron-severi-lattice-parity`)**: given a bilinear pairing `b : L →ₗ[R] M →ₗ[R] P` and a
   bilinear form `B : LinearMap.BilinForm R L`, we define two-sided numerical invariance
   `AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin` with respect to
   `TauCeti.leftRadical`, construct the descended bilinear form
   `AlgebraicGeometry.ProjectiveBundle.descendLeftNumericalBilin` on
   `TauCeti.LeftNumericalQuotient`, characterize its left-separation by
   `LinearMap.ker B ≤ TauCeti.leftRadical b`, specialize to the self-pairing `b = B` with
   canonical isometric identification
   `AlgebraicGeometry.ProjectiveBundle.descendLeftNumericalSelfIsometryEquiv` when
   `B.Nondegenerate`, and prove the unimodular Gram-determinant nondegeneracy criterion
   `AlgebraicGeometry.ProjectiveBundle.nondegenerate_of_isUnit_det_toMatrix`.
2. **Relative hyperplane–fibre pairs, hyperbolic plane orthogonal splitting, and Leray–Hirsch
   direct sum (`def:neron-severi-lattice`, `thm:neron-severi-lattice-parity`)**: for a pair
   $(\xi, F)$ satisfying $B(\xi, \xi) = d$, $B(\xi, F) = 1$, and $B(F, F) = 0$
   (`AlgebraicGeometry.ProjectiveBundle.IsHyperbolicSectionFibrePair`), we compute its $2 \times 2$
   Gram determinant $-1$, deduce linear independence and degree shifts $(\xi + l \cdot F, F)$ of
   degree $d + 2l$, construct the orthogonal complement splitting
   `AlgebraicGeometry.ProjectiveBundle.planeOrthogonalEquiv` with orthogonal intersection expansion,
   and establish the Leray–Hirsch direct-sum linear equivalences
   `AlgebraicGeometry.ProjectiveBundle.projBundleDirectSumEquiv` and
   `AlgebraicGeometry.ProjectiveBundle.projBundleNeronSeveriDirectSumEquiv`.
3. **Numerical-invariance witnesses (`rem:neron-severi-lattice-witnesses`)**: on the nontrivial
   module $\mathbb{Z} \times \mathbb{Z}$, we exhibit positive and negative witnesses for
   `AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin` with nontrivial left radical
   $\{0\} \times \mathbb{Z}$.

## Main declarations

- `AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin`,
  `AlgebraicGeometry.ProjectiveBundle.descendLeftNumericalBilin`,
  `AlgebraicGeometry.ProjectiveBundle.descendLeftNumericalSelfIsometryEquiv`,
  `AlgebraicGeometry.ProjectiveBundle.nondegenerate_of_isUnit_det_toMatrix`: numerical invariance,
  quotient descent to `TauCeti.LeftNumericalQuotient`, self-pairing isometric identification, and
  unimodular Gram-determinant nondegeneracy.
- `AlgebraicGeometry.ProjectiveBundle.IsHyperbolicSectionFibrePair`,
  `AlgebraicGeometry.ProjectiveBundle.planeOrthogonal`,
  `AlgebraicGeometry.ProjectiveBundle.planeOrthogonalProj`,
  `AlgebraicGeometry.ProjectiveBundle.planeOrthogonalEquiv`,
  `AlgebraicGeometry.ProjectiveBundle.projBundleDirectSumMap`,
  `AlgebraicGeometry.ProjectiveBundle.projBundleDirectSumEquiv`,
  `AlgebraicGeometry.ProjectiveBundle.projBundleNeronSeveriDirectSumEquiv`: unimodular section–fibre
  pairs, hyperbolic plane orthogonal splitting, and Leray–Hirsch direct-sum equivalences.
- `AlgebraicGeometry.ProjectiveBundle.fstScalarPairing`,
  `AlgebraicGeometry.ProjectiveBundle.fstProjectionBilinForm`,
  `AlgebraicGeometry.ProjectiveBundle.sndProjectionBilinForm`: nontrivial radical pairings and
  bilinear forms witnessing satisfaction and failure of numerical invariance on
  $\mathbb{Z} \times \mathbb{Z}$.
-/

@[expose] public section

namespace AlgebraicGeometry.ProjectiveBundle

section LeftNumericalDescent

variable {R L M P : Type*} [CommRing R]
variable [AddCommGroup L] [Module R L]
variable [AddCommGroup M] [Module R M]
variable [AddCommGroup P] [Module R P]

/-- Two-sided numerical invariance of an $R$-bilinear form $B$ on $L$ with respect to a bilinear
pairing $b : L \to_R M \to_R P$: $B$ vanishes whenever either argument lies in
`TauCeti.leftRadical b`. -/
def IsNumericallyInvariantBilin (b : L →ₗ[R] M →ₗ[R] P) (B : LinearMap.BilinForm R L) : Prop :=
  (∀ x ∈ TauCeti.leftRadical b, ∀ y : L, B x y = 0) ∧
    (∀ x : L, ∀ y ∈ TauCeti.leftRadical b, B x y = 0)

/-- Characterization of `AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin` by
vanishing on `TauCeti.leftRadical b` in each argument. -/
@[grind =] theorem isNumericallyInvariantBilin_iff (b : L →ₗ[R] M →ₗ[R] P)
    (B : LinearMap.BilinForm R L) :
    IsNumericallyInvariantBilin b B ↔
      (∀ x ∈ TauCeti.leftRadical b, ∀ y : L, B x y = 0) ∧
        (∀ x : L, ∀ y ∈ TauCeti.leftRadical b, B x y = 0) := Iff.rfl

/-- Left-radical vanishing extracted from
`AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin`. -/
theorem IsNumericallyInvariantBilin.leftRadical_le_ker {b : L →ₗ[R] M →ₗ[R] P}
    {B : LinearMap.BilinForm R L} (hB : IsNumericallyInvariantBilin b B) :
    TauCeti.leftRadical b ≤ LinearMap.ker B := fun x hx ↦
  LinearMap.mem_ker.mpr (LinearMap.ext (hB.1 x hx))

/-- Right-argument vanishing on `TauCeti.leftRadical b` expressed via `LinearMap.ker B.flip`. -/
theorem IsNumericallyInvariantBilin.leftRadical_le_ker_flip {b : L →ₗ[R] M →ₗ[R] P}
    {B : LinearMap.BilinForm R L} (hB : IsNumericallyInvariantBilin b B) :
    TauCeti.leftRadical b ≤ LinearMap.ker B.flip := fun y hy ↦
  LinearMap.mem_ker.mpr (LinearMap.ext fun x ↦ hB.2 x y hy)

/-- The zero bilinear form is numerically invariant with respect to every pairing $b$. -/
theorem isNumericallyInvariantBilin_zero (b : L →ₗ[R] M →ₗ[R] P) :
    IsNumericallyInvariantBilin b (0 : LinearMap.BilinForm R L) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Numerical invariance is closed under addition of bilinear forms. -/
theorem IsNumericallyInvariantBilin.add {b : L →ₗ[R] M →ₗ[R] P} {B₁ B₂ : LinearMap.BilinForm R L}
    (h₁ : IsNumericallyInvariantBilin b B₁) (h₂ : IsNumericallyInvariantBilin b B₂) :
    IsNumericallyInvariantBilin b (B₁ + B₂) :=
  ⟨fun x hx y ↦ by simp [h₁.1 x hx y, h₂.1 x hx y],
    fun x y hy ↦ by simp [h₁.2 x y hy, h₂.2 x y hy]⟩

/-- Numerical invariance is closed under scalar multiplication. -/
theorem IsNumericallyInvariantBilin.smul {b : L →ₗ[R] M →ₗ[R] P} {B : LinearMap.BilinForm R L}
    (r : R) (hB : IsNumericallyInvariantBilin b B) :
    IsNumericallyInvariantBilin b (r • B) :=
  ⟨fun x hx y ↦ by simp [hB.1 x hx y], fun x y hy ↦ by simp [hB.2 x y hy]⟩

/-- Numerical invariance is preserved under `LinearMap.flip`. -/
theorem IsNumericallyInvariantBilin.flip {b : L →ₗ[R] M →ₗ[R] P} {B : LinearMap.BilinForm R L}
    (hB : IsNumericallyInvariantBilin b B) :
    IsNumericallyInvariantBilin b B.flip :=
  ⟨fun x hx y ↦ hB.2 y x hx, fun x y hy ↦ hB.1 y hy x⟩

/-- A symmetric $R$-bilinear form vanishing on `TauCeti.leftRadical b` in its first argument is
numerically invariant in both arguments. -/
theorem isNumericallyInvariantBilin_of_isSymm {b : L →ₗ[R] M →ₗ[R] P}
    {B : LinearMap.BilinForm R L} (hSymm : B.IsSymm)
    (hLeft : ∀ x ∈ TauCeti.leftRadical b, ∀ y : L, B x y = 0) :
    IsNumericallyInvariantBilin b B :=
  ⟨hLeft, fun x y hy ↦ (hSymm.eq x y).trans (hLeft y hy x)⟩

/-- Canonical descent of a numerically invariant $R$-bilinear form $B$ on $L$ to a bundled
`LinearMap.BilinForm` on `TauCeti.LeftNumericalQuotient b`. -/
def descendLeftNumericalBilin (b : L →ₗ[R] M →ₗ[R] P) (B : LinearMap.BilinForm R L)
    (hB : IsNumericallyInvariantBilin b B) :
    LinearMap.BilinForm R (TauCeti.LeftNumericalQuotient b) :=
  B.liftQ₂ (TauCeti.leftRadical b) (TauCeti.leftRadical b)
    hB.leftRadical_le_ker hB.leftRadical_le_ker_flip

/-- Definitional unfolding of `descendLeftNumericalBilin` via `LinearMap.liftQ₂`. -/
theorem descendLeftNumericalBilin_def (b : L →ₗ[R] M →ₗ[R] P) (B : LinearMap.BilinForm R L)
    (hB : IsNumericallyInvariantBilin b B) :
    descendLeftNumericalBilin b B hB =
      B.liftQ₂ (TauCeti.leftRadical b) (TauCeti.leftRadical b)
        hB.leftRadical_le_ker hB.leftRadical_le_ker_flip := rfl

/-- Evaluating `AlgebraicGeometry.ProjectiveBundle.descendLeftNumericalBilin` on numerical quotient
classes `[x]` and `[y]` recovers `B x y`. -/
@[simp, grind =] theorem descendLeftNumericalBilin_mk (b : L →ₗ[R] M →ₗ[R] P)
    (B : LinearMap.BilinForm R L) (hB : IsNumericallyInvariantBilin b B) (x y : L) :
    descendLeftNumericalBilin b B hB (TauCeti.leftNumericalQuotientMk b x)
      (TauCeti.leftNumericalQuotientMk b y) = B x y := by
  rw [descendLeftNumericalBilin_def, TauCeti.leftNumericalQuotientMk_apply,
    TauCeti.leftNumericalQuotientMk_apply]
  exact LinearMap.liftQ₂_mk hB.leftRadical_le_ker hB.leftRadical_le_ker_flip x y

/-- `AlgebraicGeometry.ProjectiveBundle.descendLeftNumericalBilin` is the unique $R$-bilinear form
on `TauCeti.LeftNumericalQuotient b` agreeing with $B$ on quotient representatives. -/
theorem descendLeftNumericalBilin_unique (b : L →ₗ[R] M →ₗ[R] P) (B : LinearMap.BilinForm R L)
    (hB : IsNumericallyInvariantBilin b B)
    (C : LinearMap.BilinForm R (TauCeti.LeftNumericalQuotient b))
    (hC : ∀ x y : L,
      C (TauCeti.leftNumericalQuotientMk b x) (TauCeti.leftNumericalQuotientMk b y) = B x y) :
    C = descendLeftNumericalBilin b B hB := by
  apply LinearMap.ext₂; intro q r
  obtain ⟨x, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective b q
  obtain ⟨y, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective b r
  rw [hC, descendLeftNumericalBilin_mk]

/-- Existence and uniqueness of the descended $R$-bilinear form on
`TauCeti.LeftNumericalQuotient b`. -/
theorem existsUnique_descendLeftNumericalBilin (b : L →ₗ[R] M →ₗ[R] P)
    (B : LinearMap.BilinForm R L) (hB : IsNumericallyInvariantBilin b B) :
    ∃! C : LinearMap.BilinForm R (TauCeti.LeftNumericalQuotient b),
      ∀ x y : L,
        C (TauCeti.leftNumericalQuotientMk b x) (TauCeti.leftNumericalQuotientMk b y) = B x y :=
  ⟨descendLeftNumericalBilin b B hB, descendLeftNumericalBilin_mk b B hB,
    descendLeftNumericalBilin_unique b B hB⟩

/-- The descended form `descendLeftNumericalBilin b B hB` is symmetric if and only if $B$ is
symmetric. -/
@[simp, grind =] theorem isSymm_descendLeftNumericalBilin_iff (b : L →ₗ[R] M →ₗ[R] P)
    (B : LinearMap.BilinForm R L) (hB : IsNumericallyInvariantBilin b B) :
    (descendLeftNumericalBilin b B hB).IsSymm ↔ B.IsSymm := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ ⟨fun q r ↦ ?_⟩⟩
  · simpa only [descendLeftNumericalBilin_mk] using
      h.eq (TauCeti.leftNumericalQuotientMk b x) (TauCeti.leftNumericalQuotientMk b y)
  · obtain ⟨x, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective b q
    obtain ⟨y, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective b r
    simpa only [descendLeftNumericalBilin_mk] using h.eq x y

/-- Symmetry transfers from $B$ to `AlgebraicGeometry.ProjectiveBundle.descendLeftNumericalBilin`.
-/
theorem isSymm_descendLeftNumericalBilin {b : L →ₗ[R] M →ₗ[R] P} {B : LinearMap.BilinForm R L}
    (hB : IsNumericallyInvariantBilin b B) (hSymm : B.IsSymm) :
    (descendLeftNumericalBilin b B hB).IsSymm :=
  (isSymm_descendLeftNumericalBilin_iff b B hB).mpr hSymm

/-- The descended $R$-bilinear form on `TauCeti.LeftNumericalQuotient b` is left-separating if and
only if `LinearMap.ker B ≤ TauCeti.leftRadical b`. -/
theorem separatingLeft_descendLeftNumericalBilin_iff (b : L →ₗ[R] M →ₗ[R] P)
    (B : LinearMap.BilinForm R L) (hB : IsNumericallyInvariantBilin b B) :
    (descendLeftNumericalBilin b B hB).SeparatingLeft ↔
      LinearMap.ker B ≤ TauCeti.leftRadical b := by
  refine ⟨fun hSep x hx ↦ ?_, fun hSep q hq ↦ ?_⟩
  · rw [← TauCeti.leftNumericalQuotientMk_eq_zero_iff]
    refine hSep (TauCeti.leftNumericalQuotientMk b x) fun r ↦ ?_
    obtain ⟨y, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective b r
    rw [descendLeftNumericalBilin_mk]
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
  · obtain ⟨x, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective b q
    rw [TauCeti.leftNumericalQuotientMk_eq_zero_iff]
    refine hSep (LinearMap.mem_ker.mpr (LinearMap.ext fun y ↦ ?_))
    simpa only [descendLeftNumericalBilin_mk, LinearMap.zero_apply] using
      hq (TauCeti.leftNumericalQuotientMk b y)

/-- When a symmetric numerically invariant $R$-bilinear form $B$ satisfies
`LinearMap.ker B ≤ TauCeti.leftRadical b`, its descended form on `TauCeti.LeftNumericalQuotient b`
is nondegenerate. -/
theorem nondegenerate_descendLeftNumericalBilin {b : L →ₗ[R] M →ₗ[R] P}
    {B : LinearMap.BilinForm R L} (hB : IsNumericallyInvariantBilin b B) (hSymm : B.IsSymm)
    (hSep : LinearMap.ker B ≤ TauCeti.leftRadical b) :
    (descendLeftNumericalBilin b B hB).Nondegenerate := by
  have hL := (separatingLeft_descendLeftNumericalBilin_iff b B hB).mpr hSep
  exact ⟨hL, fun r hr ↦ hL r fun q ↦
    ((isSymm_descendLeftNumericalBilin hB hSymm).eq r q).symm ▸ hr q⟩

/-- When a bilinear pairing $b$ is left-separating, `TauCeti.leftNumericalQuotientMk b` is
bijective. -/
theorem bijective_leftNumericalQuotientMk_of_separatingLeft {b : L →ₗ[R] M →ₗ[R] P}
    (hSep : b.SeparatingLeft) :
    Function.Bijective (TauCeti.leftNumericalQuotientMk b) :=
  ⟨LinearMap.ker_eq_bot.mp
      ((TauCeti.ker_leftNumericalQuotientMk b).trans
        ((TauCeti.separatingLeft_iff_leftRadical_eq_bot b).mp hSep)),
    TauCeti.leftNumericalQuotientMk_surjective b⟩

end LeftNumericalDescent

section SelfNumericalDescentAndGram

variable {R : Type*} [CommRing R]

/-- Every symmetric $R$-bilinear form $B$ on $L$ is numerically invariant with respect to itself as
the self-pairing $B : L \to_R L \to_R R$. -/
theorem isNumericallyInvariantBilin_self {L : Type*} [AddCommGroup L] [Module R L]
    {B : LinearMap.BilinForm R L} (hSymm : B.IsSymm) :
    IsNumericallyInvariantBilin B B :=
  isNumericallyInvariantBilin_of_isSymm hSymm fun x hx y ↦
    (TauCeti.mem_leftRadical_iff B x).mp hx y

/-- For every symmetric $R$-bilinear form $B$ on $L$, the descended form on
`TauCeti.LeftNumericalQuotient B` is unconditionally nondegenerate. -/
theorem nondegenerate_descendLeftNumericalBilin_self {L : Type*} [AddCommGroup L] [Module R L]
    {B : LinearMap.BilinForm R L} (hSymm : B.IsSymm) :
    (descendLeftNumericalBilin B B (isNumericallyInvariantBilin_self hSymm)).Nondegenerate :=
  nondegenerate_descendLeftNumericalBilin (isNumericallyInvariantBilin_self hSymm) hSymm
    fun x hx ↦ (TauCeti.mem_leftRadical_iff B x).mpr fun y ↦
      LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y

/-- Canonical $R$-bilinear isometry identifying the descended self-pairing form on
`TauCeti.LeftNumericalQuotient B` with $B$ whenever $B$ is symmetric and nondegenerate. -/
noncomputable def descendLeftNumericalSelfIsometryEquiv {L : Type*} [AddCommGroup L] [Module R L]
    {B : LinearMap.BilinForm R L} (hSymm : B.IsSymm) (hNondeg : B.Nondegenerate) :
    (descendLeftNumericalBilin B B (isNumericallyInvariantBilin_self hSymm)).IsometryEquiv B :=
  let eQ : L ≃ₗ[R] TauCeti.LeftNumericalQuotient B :=
    LinearEquiv.ofBijective (TauCeti.leftNumericalQuotientMk B)
      (bijective_leftNumericalQuotientMk_of_separatingLeft hNondeg.1)
  { toLinearEquiv := eQ.symm
    map_app' := fun q r ↦ by
      obtain ⟨x, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective B q
      obtain ⟨y, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective B r
      exact (congrArg₂ (fun u v ↦ B u v) (eQ.symm_apply_apply x) (eQ.symm_apply_apply y)).trans
        (descendLeftNumericalBilin_mk B B (isNumericallyInvariantBilin_self hSymm) x y).symm }

/-- Underlying linear equivalence of `descendLeftNumericalSelfIsometryEquiv`. -/
theorem descendLeftNumericalSelfIsometryEquiv_def {L : Type*} [AddCommGroup L] [Module R L]
    {B : LinearMap.BilinForm R L} (hSymm : B.IsSymm) (hNondeg : B.Nondegenerate) :
    (descendLeftNumericalSelfIsometryEquiv hSymm hNondeg).toLinearEquiv =
      (LinearEquiv.ofBijective (TauCeti.leftNumericalQuotientMk B)
        (bijective_leftNumericalQuotientMk_of_separatingLeft hNondeg.1)).symm := rfl

/-- The inverse of `descendLeftNumericalSelfIsometryEquiv` is the numerical quotient map
`TauCeti.leftNumericalQuotientMk B`. -/
@[simp, grind =] theorem descendLeftNumericalSelfIsometryEquiv_symm_apply {L : Type*}
    [AddCommGroup L] [Module R L] {B : LinearMap.BilinForm R L} (hSymm : B.IsSymm)
    (hNondeg : B.Nondegenerate) (x : L) :
    (descendLeftNumericalSelfIsometryEquiv hSymm hNondeg).symm x =
      TauCeti.leftNumericalQuotientMk B x := rfl

/-- Evaluating `descendLeftNumericalSelfIsometryEquiv` on the quotient class of `x` recovers `x`.
-/
@[simp, grind =] theorem descendLeftNumericalSelfIsometryEquiv_mk {L : Type*} [AddCommGroup L]
    [Module R L] {B : LinearMap.BilinForm R L} (hSymm : B.IsSymm) (hNondeg : B.Nondegenerate)
    (x : L) :
    descendLeftNumericalSelfIsometryEquiv hSymm hNondeg (TauCeti.leftNumericalQuotientMk B x) =
      x :=
  (descendLeftNumericalSelfIsometryEquiv hSymm hNondeg).apply_symm_apply x

/-- Over any commutative ring $R$, if an $R$-module $M$ admits a finite basis $b$ whose Gram matrix
`LinearMap.BilinForm.toMatrix b B` has unit determinant in $R$, then $B$ is nondegenerate. -/
theorem nondegenerate_of_isUnit_det_toMatrix {M ι : Type*} [AddCommGroup M] [Module R M]
    [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm R M} (b : Module.Basis ι R M)
    (hdet : IsUnit (LinearMap.BilinForm.toMatrix b B).det) : B.Nondegenerate :=
  (LinearMap.BilinForm.nondegenerate_toMatrix_iff b).mp
    (Matrix.Nondegenerate.of_det_mem_nonZeroDivisors hdet.mem_nonZeroDivisors)

end SelfNumericalDescentAndGram

section HyperbolicPairIsometry

variable {R : Type*} [CommSemiring R]

/-- A pair $(\xi, F)$ in an $R$-module $M$ equipped with an $R$-bilinear form $B$ is a relative
hyperplane–fibre pair of degree $d \in R$ if $B(\xi, \xi) = d$, $B(\xi, F) = 1$, and
$B(F, F) = 0$. -/
def IsHyperbolicSectionFibrePair {M : Type*} [AddCommMonoid M] [Module R M]
    (B : LinearMap.BilinForm R M) (d : R) (ξ F : M) : Prop :=
  B ξ ξ = d ∧ B ξ F = 1 ∧ B F F = 0

/-- Characterization of `AlgebraicGeometry.ProjectiveBundle.IsHyperbolicSectionFibrePair` by the
three intersection identities $B(\xi, \xi) = d$, $B(\xi, F) = 1$, and $B(F, F) = 0$. -/
@[simp, grind =] theorem isHyperbolicSectionFibrePair_iff {M : Type*} [AddCommMonoid M] [Module R M]
    (B : LinearMap.BilinForm R M) (d : R) (ξ F : M) :
    IsHyperbolicSectionFibrePair B d ξ F ↔ B ξ ξ = d ∧ B ξ F = 1 ∧ B F F = 0 := Iff.rfl

/-- Bilinear isometric equivalences preserve relative hyperplane–fibre pairs of degree $d$. -/
theorem isHyperbolicSectionFibrePair_isometryEquiv_iff {M₁ M₂ : Type*} [AddCommMonoid M₁]
    [Module R M₁] [AddCommMonoid M₂] [Module R M₂] {B₁ : LinearMap.BilinForm R M₁}
    {B₂ : LinearMap.BilinForm R M₂} (e : B₁.IsometryEquiv B₂) (d : R) (ξ F : M₁) :
    IsHyperbolicSectionFibrePair B₂ d (e ξ) (e F) ↔ IsHyperbolicSectionFibrePair B₁ d ξ F := by
  simp [IsHyperbolicSectionFibrePair]

end HyperbolicPairIsometry

section HyperbolicPlaneSplitting

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For a symmetric bilinear form $B$, the $2 \times 2$ Gram matrix of a relative hyperplane–fibre
pair $(\xi, F)$ of degree $d$ is $\begin{pmatrix} d & 1 \\ 1 & 0 \end{pmatrix}$. -/
theorem IsHyperbolicSectionFibrePair.toMatrixAux_eq {B : LinearMap.BilinForm R M} {d : R}
    {ξ F : M} (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F) :
    LinearMap.BilinForm.toMatrixAux ![ξ, F] B =
      Matrix.of fun | 0, 0 => d | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0 := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [h.1]
  · simp [h.2.1]
  · simp [hSymm.eq F ξ, h.2.1]
  · simp [h.2.2]

/-- For a symmetric bilinear form $B$, the $2 \times 2$ Gram matrix of any relative
hyperplane–fibre pair $(\xi, F)$ of degree $d$ has determinant $-1$. -/
theorem IsHyperbolicSectionFibrePair.gram_det_eq_neg_one {B : LinearMap.BilinForm R M} {d : R}
    {ξ F : M} (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F) :
    (LinearMap.BilinForm.toMatrixAux ![ξ, F] B).det = -1 := by
  rw [h.toMatrixAux_eq hSymm, Matrix.det_fin_two]; simp

/-- The $2 \times 2$ Gram determinant of a symmetric relative hyperplane–fibre pair $(\xi, F)$ is a
unit in $R$. -/
theorem IsHyperbolicSectionFibrePair.isUnit_gram_det {B : LinearMap.BilinForm R M} {d : R}
    {ξ F : M} (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F) :
    IsUnit (LinearMap.BilinForm.toMatrixAux ![ξ, F] B).det :=
  (h.gram_det_eq_neg_one hSymm) ▸ isUnit_one.neg

/-- Over any commutative ring $R$, any symmetric relative hyperplane–fibre pair $(\xi, F)$ is
$R$-linearly independent. -/
theorem IsHyperbolicSectionFibrePair.linearIndependent {B : LinearMap.BilinForm R M} {d : R}
    {ξ F : M} (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F) :
    LinearIndependent R ![ξ, F] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum : g 0 • ξ + g 1 • F = 0 := by simpa [Fin.sum_univ_two] using hg
  have ha : g 0 = 0 := by simpa [h.2.1, h.2.2] using congrArg (fun x ↦ B x F) hsum
  have hb : g 1 = 0 := by simpa [ha, hSymm.eq F ξ, h.2.1] using congrArg (fun x ↦ B x ξ) hsum
  intro i; fin_cases i <;> assumption

/-- Over a nontrivial commutative ring $R$, the hyperplane class $\xi$ of a relative
hyperplane–fibre pair is nonzero. -/
theorem IsHyperbolicSectionFibrePair.left_ne_zero [Nontrivial R] {B : LinearMap.BilinForm R M}
    {d : R} {ξ F : M} (h : IsHyperbolicSectionFibrePair B d ξ F) : ξ ≠ 0 := fun h0 ↦ by
  have h1 := h.2.1; rw [h0, LinearMap.BilinForm.zero_left] at h1; exact zero_ne_one h1

/-- Over a nontrivial commutative ring $R$, the fibre class $F$ of a relative hyperplane–fibre pair
is nonzero. -/
theorem IsHyperbolicSectionFibrePair.right_ne_zero [Nontrivial R] {B : LinearMap.BilinForm R M}
    {d : R} {ξ F : M} (h : IsHyperbolicSectionFibrePair B d ξ F) : F ≠ 0 := fun h0 ↦ by
  have h1 := h.2.1; rw [h0, LinearMap.BilinForm.zero_right] at h1; exact zero_ne_one h1

/-- Translating $\xi \mapsto \xi + l \cdot F$ along a symmetric bilinear form shifts the degree of
a relative hyperplane–fibre pair from $d$ to $d + 2l$. -/
theorem IsHyperbolicSectionFibrePair.add_smul_right {B : LinearMap.BilinForm R M} {d : R}
    {ξ F : M} (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F) (l : R) :
    IsHyperbolicSectionFibrePair B (d + 2 * l) (ξ + l • F) F := by
  refine ⟨?_, by simp [h.2.1, h.2.2], h.2.2⟩
  simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hSymm.eq F ξ,
    h.1, h.2.1, h.2.2]; ring

/-- Orthogonal complement submodule $\{x \in M \mid B(x, \xi) = 0 \land B(x, F) = 0\}$ of a pair
$(\xi, F)$ with respect to an $R$-bilinear form $B$. -/
def planeOrthogonal (B : LinearMap.BilinForm R M) (ξ F : M) : Submodule R M :=
  LinearMap.ker (B.flip ξ) ⊓ LinearMap.ker (B.flip F)

/-- Definitional unfolding of `planeOrthogonal` as an intersection of flipped kernels. -/
theorem planeOrthogonal_def (B : LinearMap.BilinForm R M) (ξ F : M) :
    planeOrthogonal B ξ F = LinearMap.ker (B.flip ξ) ⊓ LinearMap.ker (B.flip F) := rfl

/-- Membership in `AlgebraicGeometry.ProjectiveBundle.planeOrthogonal` means $B(x, \xi) = 0$ and
$B(x, F) = 0$. -/
@[simp, grind =] theorem mem_planeOrthogonal_iff (B : LinearMap.BilinForm R M) (ξ F x : M) :
    x ∈ planeOrthogonal B ξ F ↔ B x ξ = 0 ∧ B x F = 0 := Iff.rfl

/-- Linear endomorphism $x \mapsto x - B(x, F)\xi - (B(x, \xi) - d\,B(x, F))F$ projecting along a
pair $(\xi, F)$ of nominal degree $d$ with respect to an $R$-bilinear form $B$. -/
def planeOrthogonalProj (B : LinearMap.BilinForm R M) (d : R) (ξ F : M) : M →ₗ[R] M :=
  LinearMap.id - (B.flip F).smulRight ξ - (B.flip ξ - d • B.flip F).smulRight F

/-- Definitional unfolding of `planeOrthogonalProj` as an $R$-linear endomorphism. -/
theorem planeOrthogonalProj_def (B : LinearMap.BilinForm R M) (d : R) (ξ F : M) :
    planeOrthogonalProj B d ξ F =
      LinearMap.id - (B.flip F).smulRight ξ - (B.flip ξ - d • B.flip F).smulRight F := rfl

/-- Pointwise formula for `AlgebraicGeometry.ProjectiveBundle.planeOrthogonalProj`. -/
@[simp, grind =] theorem planeOrthogonalProj_apply (B : LinearMap.BilinForm R M) (d : R)
    (ξ F x : M) : planeOrthogonalProj B d ξ F x = x - B x F • ξ - (B x ξ - d * B x F) • F := by
  simp [planeOrthogonalProj_def, smul_eq_mul]

/-- `AlgebraicGeometry.ProjectiveBundle.planeOrthogonalProj` acts as the identity on elements of
`AlgebraicGeometry.ProjectiveBundle.planeOrthogonal`. -/
theorem planeOrthogonalProj_eq_self_of_mem {B : LinearMap.BilinForm R M} {d : R} {ξ F x : M}
    (hx : x ∈ planeOrthogonal B ξ F) : planeOrthogonalProj B d ξ F x = x := by
  rcases (mem_planeOrthogonal_iff B ξ F x).mp hx with ⟨hxξ, hxF⟩; simp [hxξ, hxF]

/-- For a symmetric relative hyperplane–fibre pair $(\xi, F)$ of degree $d$,
`AlgebraicGeometry.ProjectiveBundle.planeOrthogonalProj` lands in
`AlgebraicGeometry.ProjectiveBundle.planeOrthogonal`. -/
theorem IsHyperbolicSectionFibrePair.planeOrthogonalProj_mem {B : LinearMap.BilinForm R M} {d : R}
    {ξ F : M} (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F) (x : M) :
    planeOrthogonalProj B d ξ F x ∈ planeOrthogonal B ξ F := by
  rw [mem_planeOrthogonal_iff]; refine ⟨?_, ?_⟩
  · simp only [planeOrthogonalProj_apply, LinearMap.BilinForm.sub_left,
      LinearMap.BilinForm.smul_left, hSymm.eq F ξ, h.1, h.2.1]; ring
  · simp only [planeOrthogonalProj_apply, LinearMap.BilinForm.sub_left,
      LinearMap.BilinForm.smul_left, h.2.1, h.2.2]; ring

/-- Canonical orthogonal direct-sum $R$-linear equivalence
$P_{\xi, F}^\perp \oplus (R \times R) \simeq_R M$ induced by a symmetric relative hyperplane–fibre
pair $(\xi, F)$ of degree $d$. -/
def planeOrthogonalEquiv {B : LinearMap.BilinForm R M} {d : R} {ξ F : M} (hSymm : B.IsSymm)
    (h : IsHyperbolicSectionFibrePair B d ξ F) : (planeOrthogonal B ξ F × (R × R)) ≃ₗ[R] M where
  toFun p := p.1.val + p.2.1 • ξ + p.2.2 • F
  invFun x := (⟨planeOrthogonalProj B d ξ F x, h.planeOrthogonalProj_mem hSymm x⟩,
    (B x F, B x ξ - d * B x F))
  map_add' p₁ p₂ := by simp [add_smul]; abel
  map_smul' r p := by simp [smul_add, mul_smul]
  left_inv p := by
    rcases p with ⟨⟨u, hu⟩, ⟨a, b⟩⟩
    rcases (mem_planeOrthogonal_iff B ξ F u).mp hu with ⟨huξ, huF⟩
    have hF : B (u + a • ξ + b • F) F = a := by simp [huF, h.2.1, h.2.2]
    have hξ : B (u + a • ξ + b • F) ξ = d * a + b := by
      simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left, huξ,
        hSymm.eq F ξ, h.1, h.2.1]; ring
    ext
    · simp only [planeOrthogonalProj_apply, hF, hξ]
      have hsub : d * a + b - d * a = b := by ring
      rw [hsub]; abel
    · exact hF
    · dsimp only; rw [hξ, hF]; ring
  right_inv x := by simp only [planeOrthogonalProj_apply]; abel

/-- Forward formula for `planeOrthogonalEquiv`: $(u, (a, b)) \mapsto u + a\xi + b F$. -/
@[simp, grind =] theorem planeOrthogonalEquiv_apply {B : LinearMap.BilinForm R M} {d : R}
    {ξ F : M} (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F)
    (p : planeOrthogonal B ξ F × (R × R)) :
    planeOrthogonalEquiv hSymm h p = p.1.val + p.2.1 • ξ + p.2.2 • F := rfl

/-- Inverse formula for `planeOrthogonalEquiv`, splitting $x$ into its orthogonal projection and
$(\xi, F)$-coordinates. -/
@[simp, grind =] theorem planeOrthogonalEquiv_symm_apply {B : LinearMap.BilinForm R M} {d : R}
    {ξ F : M} (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F) (x : M) :
    (planeOrthogonalEquiv hSymm h).symm x =
      (⟨planeOrthogonalProj B d ξ F x, h.planeOrthogonalProj_mem hSymm x⟩,
        (B x F, B x ξ - d * B x F)) := rfl

/-- Under `AlgebraicGeometry.ProjectiveBundle.planeOrthogonalEquiv`, $B$ decomposes orthogonally as
$B$ on $P_{\xi, F}^\perp$ plus $d a_1 a_2 + a_1 b_2 + b_1 a_2$. -/
theorem bilin_planeOrthogonalEquiv {B : LinearMap.BilinForm R M} {d : R} {ξ F : M}
    (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F)
    (p₁ p₂ : planeOrthogonal B ξ F × (R × R)) :
    B (planeOrthogonalEquiv hSymm h p₁) (planeOrthogonalEquiv hSymm h p₂) =
      B p₁.1.val p₂.1.val + (d * p₁.2.1 * p₂.2.1 + p₁.2.1 * p₂.2.2 + p₁.2.2 * p₂.2.1) := by
  rcases p₁ with ⟨⟨u₁, hu₁⟩, ⟨a₁, b₁⟩⟩; rcases p₂ with ⟨⟨u₂, hu₂⟩, ⟨a₂, b₂⟩⟩
  rcases (mem_planeOrthogonal_iff B ξ F u₁).mp hu₁ with ⟨hu₁ξ, hu₁F⟩
  rcases (mem_planeOrthogonal_iff B ξ F u₂).mp hu₂ with ⟨hu₂ξ, hu₂F⟩
  have hξu₂ : B ξ u₂ = 0 := (hSymm.eq ξ u₂).trans hu₂ξ
  have hFu₂ : B F u₂ = 0 := (hSymm.eq F u₂).trans hu₂F
  simp only [planeOrthogonalEquiv_apply, LinearMap.BilinForm.add_left,
    LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
    hu₁ξ, hu₁F, hξu₂, hFu₂, hSymm.eq F ξ, h.1, h.2.1, h.2.2]; ring

end HyperbolicPlaneSplitting

section ProjectiveBundleDirectSum

variable {R MB M : Type*} [CommRing R]
variable [AddCommGroup MB] [Module R MB]
variable [AddCommGroup M] [Module R M]

/-- Leray–Hirsch projective-bundle direct-sum homomorphism $M_B \times R \to_R M$ sending
$(b, a) \mapsto \pi^*(b) + a \xi$. -/
def projBundleDirectSumMap (pullback : MB →ₗ[R] M) (ξ : M) : MB × R →ₗ[R] M :=
  pullback.comp (LinearMap.fst R MB R) + (LinearMap.id.smulRight ξ).comp (LinearMap.snd R MB R)

/-- Definitional unfolding of `projBundleDirectSumMap` via product projections. -/
theorem projBundleDirectSumMap_def (pullback : MB →ₗ[R] M) (ξ : M) :
    projBundleDirectSumMap pullback ξ =
      pullback.comp (LinearMap.fst R MB R) +
        (LinearMap.id.smulRight ξ).comp (LinearMap.snd R MB R) := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.ProjectiveBundle.projBundleDirectSumMap`. -/
@[simp, grind =] theorem projBundleDirectSumMap_apply (pullback : MB →ₗ[R] M) (ξ : M)
    (p : MB × R) : projBundleDirectSumMap pullback ξ p = pullback p.1 + p.2 • ξ := rfl

/-- Applying a fibre-degree functional $\delta : M \to_R R$ with $\delta(\pi^*(b)) = 0$ and
$\delta(\xi) = 1$ to $\pi^*(b) + a\xi$ recovers $a$. -/
theorem fibreDeg_projBundleDirectSumMap {pullback : MB →ₗ[R] M} {ξ : M} {fibreDeg : M →ₗ[R] R}
    (hpb : ∀ b : MB, fibreDeg (pullback b) = 0) (hξ : fibreDeg ξ = 1) (p : MB × R) :
    fibreDeg (projBundleDirectSumMap pullback ξ p) = p.2 := by
  simp [hpb p.1, hξ]

/-- Under $\delta(\pi^*(b)) = 0$ and $\delta(\xi) = 1$, $(b, a) \mapsto \pi^*(b) + a\xi$ is
injective if and only if $\pi^*$ is injective. -/
theorem injective_projBundleDirectSumMap_iff {pullback : MB →ₗ[R] M} {ξ : M}
    {fibreDeg : M →ₗ[R] R} (hpb : ∀ b : MB, fibreDeg (pullback b) = 0) (hξ : fibreDeg ξ = 1) :
    Function.Injective (projBundleDirectSumMap pullback ξ) ↔ Function.Injective pullback := by
  refine ⟨fun hInj b₁ b₂ hb ↦ ?_, fun hInj p₁ p₂ hp ↦ ?_⟩
  · exact congrArg Prod.fst (hInj (a₁ := (b₁, 0)) (a₂ := (b₂, 0)) (by simpa using hb))
  · have ha : p₁.2 = p₂.2 := by
      have hf := congrArg fibreDeg hp
      rwa [fibreDeg_projBundleDirectSumMap hpb hξ, fibreDeg_projBundleDirectSumMap hpb hξ] at hf
    exact Prod.ext (hInj (by simpa [projBundleDirectSumMap_apply, ha] using hp)) ha

/-- Under $\delta(\pi^*(b)) = 0$ and $\delta(\xi) = 1$, $(b, a) \mapsto \pi^*(b) + a\xi$ is
surjective if and only if $x - \delta(x)\xi \in \mathrm{im}(\pi^*)$ for every $x \in M$. -/
theorem surjective_projBundleDirectSumMap_iff {pullback : MB →ₗ[R] M} {ξ : M}
    {fibreDeg : M →ₗ[R] R} (hpb : ∀ b : MB, fibreDeg (pullback b) = 0) (hξ : fibreDeg ξ = 1) :
    Function.Surjective (projBundleDirectSumMap pullback ξ) ↔
      ∀ x : M, x - fibreDeg x • ξ ∈ LinearMap.range pullback := by
  refine ⟨fun hSurj x ↦ ?_, fun hSpan x ↦ ?_⟩
  · rcases hSurj x with ⟨p, rfl⟩; rw [fibreDeg_projBundleDirectSumMap hpb hξ]; exact ⟨p.1, by simp⟩
  · rcases hSpan x with ⟨b, hb⟩
    exact ⟨(b, fibreDeg x), by rw [projBundleDirectSumMap_apply, hb, sub_add_cancel]⟩

/-- Canonical Leray–Hirsch direct-sum $R$-linear equivalence $M_B \times R \simeq_R M$ sending
$(b, a) \mapsto \pi^*(b) + a\xi$ when $\pi^*$ is injective, $\delta(\pi^*(b)) = 0$,
$\delta(\xi) = 1$, and $x - \delta(x)\xi \in \mathrm{im}(\pi^*)$. -/
noncomputable def projBundleDirectSumEquiv {pullback : MB →ₗ[R] M} {ξ : M} {fibreDeg : M →ₗ[R] R}
    (hInj : Function.Injective pullback) (hpb : ∀ b : MB, fibreDeg (pullback b) = 0)
    (hξ : fibreDeg ξ = 1) (hSpan : ∀ x : M, x - fibreDeg x • ξ ∈ LinearMap.range pullback) :
    (MB × R) ≃ₗ[R] M :=
  LinearEquiv.ofBijective (projBundleDirectSumMap pullback ξ)
    ⟨(injective_projBundleDirectSumMap_iff hpb hξ).mpr hInj,
      (surjective_projBundleDirectSumMap_iff hpb hξ).mpr hSpan⟩

/-- Definitional unfolding of `projBundleDirectSumEquiv` via `LinearEquiv.ofBijective`. -/
theorem projBundleDirectSumEquiv_def {pullback : MB →ₗ[R] M} {ξ : M} {fibreDeg : M →ₗ[R] R}
    (hInj : Function.Injective pullback) (hpb : ∀ b : MB, fibreDeg (pullback b) = 0)
    (hξ : fibreDeg ξ = 1) (hSpan : ∀ x : M, x - fibreDeg x • ξ ∈ LinearMap.range pullback) :
    projBundleDirectSumEquiv hInj hpb hξ hSpan =
      LinearEquiv.ofBijective (projBundleDirectSumMap pullback ξ)
        ⟨(injective_projBundleDirectSumMap_iff hpb hξ).mpr hInj,
          (surjective_projBundleDirectSumMap_iff hpb hξ).mpr hSpan⟩ := rfl

/-- Forward formula for `projBundleDirectSumEquiv`: $(b, a) \mapsto \pi^*(b) + a\xi$. -/
@[simp, grind =] theorem projBundleDirectSumEquiv_apply {pullback : MB →ₗ[R] M} {ξ : M}
    {fibreDeg : M →ₗ[R] R} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, fibreDeg (pullback b) = 0) (hξ : fibreDeg ξ = 1)
    (hSpan : ∀ x : M, x - fibreDeg x • ξ ∈ LinearMap.range pullback) (p : MB × R) :
    projBundleDirectSumEquiv hInj hpb hξ hSpan p = pullback p.1 + p.2 • ξ := rfl

/-- The second coordinate of `(projBundleDirectSumEquiv hInj hpb hξ hSpan).symm x` equals
`fibreDeg x`. -/
@[simp, grind =] theorem projBundleDirectSumEquiv_symm_snd {pullback : MB →ₗ[R] M} {ξ : M}
    {fibreDeg : M →ₗ[R] R} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, fibreDeg (pullback b) = 0) (hξ : fibreDeg ξ = 1)
    (hSpan : ∀ x : M, x - fibreDeg x • ξ ∈ LinearMap.range pullback) (x : M) :
    ((projBundleDirectSumEquiv hInj hpb hξ hSpan).symm x).2 = fibreDeg x := by
  let e := projBundleDirectSumEquiv hInj hpb hξ hSpan
  have hf := congrArg fibreDeg (e.apply_symm_apply x)
  rw [projBundleDirectSumEquiv_apply] at hf
  have h0 : fibreDeg (pullback (e.symm x).1 + (e.symm x).2 • ξ) = (e.symm x).2 := by simp [hpb, hξ]
  exact h0.symm.trans hf

/-- The inverse of `projBundleDirectSumEquiv` sends `pullback b` to `(b, 0)`. -/
@[simp, grind =] theorem projBundleDirectSumEquiv_symm_pullback {pullback : MB →ₗ[R] M} {ξ : M}
    {fibreDeg : M →ₗ[R] R} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, fibreDeg (pullback b) = 0) (hξ : fibreDeg ξ = 1)
    (hSpan : ∀ x : M, x - fibreDeg x • ξ ∈ LinearMap.range pullback) (b : MB) :
    (projBundleDirectSumEquiv hInj hpb hξ hSpan).symm (pullback b) = (b, 0) :=
  (projBundleDirectSumEquiv hInj hpb hξ hSpan).symm_apply_eq.mpr (by simp)

/-- The inverse of `projBundleDirectSumEquiv` sends $\xi$ to `(0, 1)`. -/
@[simp, grind =] theorem projBundleDirectSumEquiv_symm_xi {pullback : MB →ₗ[R] M} {ξ : M}
    {fibreDeg : M →ₗ[R] R} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, fibreDeg (pullback b) = 0) (hξ : fibreDeg ξ = 1)
    (hSpan : ∀ x : M, x - fibreDeg x • ξ ∈ LinearMap.range pullback) :
    (projBundleDirectSumEquiv hInj hpb hξ hSpan).symm ξ = (0, 1) :=
  (projBundleDirectSumEquiv hInj hpb hξ hSpan).symm_apply_eq.mpr (by simp)

/-- Specialization of `AlgebraicGeometry.ProjectiveBundle.projBundleDirectSumEquiv` to the
intersection-with-fibre functional `B.flip F` for an $R$-bilinear form $B$ on $M$ satisfying
injectivity of $\pi^*$, $B(\pi^*(b), F) = 0$, $B(\xi, F) = 1$, and
$x - B(x, F)\xi \in \mathrm{im}(\pi^*)$. -/
noncomputable def projBundleNeronSeveriDirectSumEquiv {B : LinearMap.BilinForm R M} {ξ F : M}
    {pullback : MB →ₗ[R] M} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, B (pullback b) F = 0) (hξ : B ξ F = 1)
    (hSpan : ∀ x : M, x - B x F • ξ ∈ LinearMap.range pullback) : (MB × R) ≃ₗ[R] M :=
  projBundleDirectSumEquiv (fibreDeg := B.flip F) hInj hpb hξ hSpan

/-- Definitional unfolding of `projBundleNeronSeveriDirectSumEquiv` via
`projBundleDirectSumEquiv`. -/
theorem projBundleNeronSeveriDirectSumEquiv_def {B : LinearMap.BilinForm R M} {ξ F : M}
    {pullback : MB →ₗ[R] M} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, B (pullback b) F = 0) (hξ : B ξ F = 1)
    (hSpan : ∀ x : M, x - B x F • ξ ∈ LinearMap.range pullback) :
    projBundleNeronSeveriDirectSumEquiv hInj hpb hξ hSpan =
      projBundleDirectSumEquiv (fibreDeg := B.flip F) hInj hpb hξ hSpan := rfl

/-- Forward formula for `projBundleNeronSeveriDirectSumEquiv`: $(b, a) \mapsto \pi^*(b) + a\xi$. -/
@[simp, grind =] theorem projBundleNeronSeveriDirectSumEquiv_apply {B : LinearMap.BilinForm R M}
    {ξ F : M} {pullback : MB →ₗ[R] M} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, B (pullback b) F = 0) (hξ : B ξ F = 1)
    (hSpan : ∀ x : M, x - B x F • ξ ∈ LinearMap.range pullback) (p : MB × R) :
    projBundleNeronSeveriDirectSumEquiv hInj hpb hξ hSpan p = pullback p.1 + p.2 • ξ := rfl

/-- The second coordinate of `(projBundleNeronSeveriDirectSumEquiv hInj hpb hξ hSpan).symm x`
equals $B(x, F)$. -/
@[simp, grind =] theorem projBundleNeronSeveriDirectSumEquiv_symm_snd {B : LinearMap.BilinForm R M}
    {ξ F : M} {pullback : MB →ₗ[R] M} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, B (pullback b) F = 0) (hξ : B ξ F = 1)
    (hSpan : ∀ x : M, x - B x F • ξ ∈ LinearMap.range pullback) (x : M) :
    ((projBundleNeronSeveriDirectSumEquiv hInj hpb hξ hSpan).symm x).2 = B x F :=
  projBundleDirectSumEquiv_symm_snd (fibreDeg := B.flip F) hInj hpb hξ hSpan x

/-- The inverse of `projBundleNeronSeveriDirectSumEquiv` sends `pullback b` to `(b, 0)`. -/
@[simp, grind =] theorem projBundleNeronSeveriDirectSumEquiv_symm_pullback
    {B : LinearMap.BilinForm R M} {ξ F : M} {pullback : MB →ₗ[R] M}
    (hInj : Function.Injective pullback) (hpb : ∀ b : MB, B (pullback b) F = 0) (hξ : B ξ F = 1)
    (hSpan : ∀ x : M, x - B x F • ξ ∈ LinearMap.range pullback) (b : MB) :
    (projBundleNeronSeveriDirectSumEquiv hInj hpb hξ hSpan).symm (pullback b) = (b, 0) :=
  projBundleDirectSumEquiv_symm_pullback (fibreDeg := B.flip F) hInj hpb hξ hSpan b

/-- The inverse of `projBundleNeronSeveriDirectSumEquiv` sends $\xi$ to `(0, 1)`. -/
@[simp, grind =] theorem projBundleNeronSeveriDirectSumEquiv_symm_xi {B : LinearMap.BilinForm R M}
    {ξ F : M} {pullback : MB →ₗ[R] M} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, B (pullback b) F = 0) (hξ : B ξ F = 1)
    (hSpan : ∀ x : M, x - B x F • ξ ∈ LinearMap.range pullback) :
    (projBundleNeronSeveriDirectSumEquiv hInj hpb hξ hSpan).symm ξ = (0, 1) :=
  projBundleDirectSumEquiv_symm_xi (fibreDeg := B.flip F) hInj hpb hξ hSpan

end ProjectiveBundleDirectSum

section NumericalInvarianceWitnesses

/-- Asymmetric $\mathbb{Z}$-bilinear pairing $b((a, c))(t) = a t$ from
$\mathbb{Z} \times \mathbb{Z}$ and $\mathbb{Z}$ to $\mathbb{Z}$, whose left radical is
$\{0\} \times \mathbb{Z}$. -/
def fstScalarPairing : (ℤ × ℤ) →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun p t ↦ p.1 * t) (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ mul_left_comm _ _ _)

/-- Definitional unfolding of `fstScalarPairing` via `LinearMap.mk₂`. -/
theorem fstScalarPairing_def :
    fstScalarPairing =
      LinearMap.mk₂ ℤ (fun p t ↦ p.1 * t) (fun _ _ _ ↦ add_mul _ _ _)
        (fun _ _ _ ↦ mul_assoc _ _ _) (fun _ _ _ ↦ mul_add _ _ _)
        (fun _ _ _ ↦ mul_left_comm _ _ _) := rfl

/-- Pointwise evaluation of `fstScalarPairing`: `((a, c), t) ↦ a * t`. -/
@[simp, grind =] theorem fstScalarPairing_apply (p : ℤ × ℤ) (t : ℤ) :
    fstScalarPairing p t = p.1 * t := rfl

/-- Left radical characterization $\mathrm{rad}_L(b) = \{0\} \times \mathbb{Z}$ for
`AlgebraicGeometry.ProjectiveBundle.fstScalarPairing`. -/
@[grind =] theorem mem_leftRadical_fstScalarPairing_iff (p : ℤ × ℤ) :
    p ∈ TauCeti.leftRadical fstScalarPairing ↔ p.1 = 0 := by
  rw [TauCeti.mem_leftRadical_iff]
  exact ⟨fun h ↦ by simpa using h 1, fun hp t ↦ by simp [hp]⟩

/-- First-coordinate $\mathbb{Z}$-bilinear form $((a_1, b_1), (a_2, b_2)) \mapsto a_1 a_2$ on
$\mathbb{Z} \times \mathbb{Z}$, whose left radical is $\{0\} \times \mathbb{Z}$. -/
def fstProjectionBilinForm : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun p q ↦ p.1 * q.1) (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ mul_left_comm _ _ _)

/-- Definitional unfolding of `fstProjectionBilinForm` via `LinearMap.mk₂`. -/
theorem fstProjectionBilinForm_def :
    fstProjectionBilinForm =
      LinearMap.mk₂ ℤ (fun p q ↦ p.1 * q.1) (fun _ _ _ ↦ add_mul _ _ _)
        (fun _ _ _ ↦ mul_assoc _ _ _) (fun _ _ _ ↦ mul_add _ _ _)
        (fun _ _ _ ↦ mul_left_comm _ _ _) := rfl

/-- Pointwise evaluation of `fstProjectionBilinForm`: `(p, q) ↦ p.1 * q.1`. -/
@[simp, grind =] theorem fstProjectionBilinForm_apply (p q : ℤ × ℤ) :
    fstProjectionBilinForm p q = p.1 * q.1 := rfl

/-- Left radical characterization $\mathrm{rad}_L(B_1) = \{0\} \times \mathbb{Z}$ for
`AlgebraicGeometry.ProjectiveBundle.fstProjectionBilinForm`. -/
@[grind =] theorem mem_leftRadical_fstProjectionBilinForm_iff (p : ℤ × ℤ) :
    p ∈ TauCeti.leftRadical fstProjectionBilinForm ↔ p.1 = 0 := by
  rw [TauCeti.mem_leftRadical_iff]
  exact ⟨fun h ↦ by simpa using h (1, 0), fun hp q ↦ by simp [hp]⟩

/-- Second-coordinate $\mathbb{Z}$-bilinear form $((a_1, b_1), (a_2, b_2)) \mapsto b_1 b_2$ on
$\mathbb{Z} \times \mathbb{Z}$. -/
def sndProjectionBilinForm : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun p q ↦ p.2 * q.2) (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ mul_left_comm _ _ _)

/-- Definitional unfolding of `sndProjectionBilinForm` via `LinearMap.mk₂`. -/
theorem sndProjectionBilinForm_def :
    sndProjectionBilinForm =
      LinearMap.mk₂ ℤ (fun p q ↦ p.2 * q.2) (fun _ _ _ ↦ add_mul _ _ _)
        (fun _ _ _ ↦ mul_assoc _ _ _) (fun _ _ _ ↦ mul_add _ _ _)
        (fun _ _ _ ↦ mul_left_comm _ _ _) := rfl

/-- Pointwise evaluation of `sndProjectionBilinForm`: `(p, q) ↦ p.2 * q.2`. -/
@[simp, grind =] theorem sndProjectionBilinForm_apply (p q : ℤ × ℤ) :
    sndProjectionBilinForm p q = p.2 * q.2 := rfl

/-- Symmetry of the second-coordinate $\mathbb{Z}$-bilinear form
`AlgebraicGeometry.ProjectiveBundle.sndProjectionBilinForm`. -/
theorem isSymm_sndProjectionBilinForm : sndProjectionBilinForm.IsSymm :=
  ⟨fun p q ↦ mul_comm p.2 q.2⟩

/-- Positive non-vacuity witness for
`AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin` with respect to
`AlgebraicGeometry.ProjectiveBundle.fstScalarPairing` on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem isNumericallyInvariantBilin_fstScalarPairing :
    IsNumericallyInvariantBilin fstScalarPairing fstProjectionBilinForm :=
  isNumericallyInvariantBilin_of_isSymm ⟨fun p q ↦ mul_comm p.1 q.1⟩ fun x hx y ↦ by
    rw [mem_leftRadical_fstScalarPairing_iff] at hx
    simp [hx]

/-- Negative non-tautology witness for
`AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin` with respect to
`AlgebraicGeometry.ProjectiveBundle.fstScalarPairing`: `sndProjectionBilinForm` is symmetric yet
fails numerical invariance at $(0, 1) \in \mathrm{rad}_L(b)$. -/
theorem not_isNumericallyInvariantBilin_fstScalarPairing :
    ¬ IsNumericallyInvariantBilin fstScalarPairing sndProjectionBilinForm := by
  intro h
  have hmem : ((0 : ℤ), (1 : ℤ)) ∈ TauCeti.leftRadical fstScalarPairing :=
    (mem_leftRadical_fstScalarPairing_iff (0, 1)).mpr rfl
  have h0 := h.1 (0, 1) hmem (0, 1)
  simp at h0

/-- Positive non-vacuity witness for
`AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin` on $\mathbb{Z} \times \mathbb{Z}$
with nontrivial radical $\{0\} \times \mathbb{Z}$. -/
theorem isNumericallyInvariantBilin_fstProjectionBilinForm :
    IsNumericallyInvariantBilin fstProjectionBilinForm fstProjectionBilinForm :=
  isNumericallyInvariantBilin_self ⟨fun p q ↦ mul_comm p.1 q.1⟩

/-- Negative non-tautology witness for
`AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin` on $\mathbb{Z} \times \mathbb{Z}$
with respect to `fstProjectionBilinForm`. -/
theorem not_isNumericallyInvariantBilin_sndProjectionBilinForm :
    ¬ IsNumericallyInvariantBilin fstProjectionBilinForm sndProjectionBilinForm := by
  intro h
  have hmem : ((0 : ℤ), (1 : ℤ)) ∈ TauCeti.leftRadical fstProjectionBilinForm :=
    (mem_leftRadical_fstProjectionBilinForm_iff (0, 1)).mpr rfl
  have h0 := h.1 (0, 1) hmem (0, 1)
  simp at h0

/-- Existential positive witness for
`AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin` on $\mathbb{Z} \times \mathbb{Z}$
that is nonzero and has nontrivial left radical. -/
theorem exists_isNumericallyInvariantBilin_intProd :
    ∃ B : LinearMap.BilinForm ℤ (ℤ × ℤ),
      B ≠ 0 ∧ IsNumericallyInvariantBilin fstProjectionBilinForm B :=
  ⟨fstProjectionBilinForm, fun h0 ↦ by
    have h1 : (1 : ℤ) = 0 := by simpa using LinearMap.congr_fun₂ h0 (1, 0) (1, 0)
    exact one_ne_zero h1,
    isNumericallyInvariantBilin_fstProjectionBilinForm⟩

/-- Existential negative witness for
`AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin` on $\mathbb{Z} \times \mathbb{Z}$.
-/
theorem exists_not_isNumericallyInvariantBilin_intProd :
    ∃ B : LinearMap.BilinForm ℤ (ℤ × ℤ),
      ¬ IsNumericallyInvariantBilin fstProjectionBilinForm B :=
  ⟨sndProjectionBilinForm, not_isNumericallyInvariantBilin_sndProjectionBilinForm⟩

end NumericalInvarianceWitnesses

end AlgebraicGeometry.ProjectiveBundle
