module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import TauCeti.Algebra.Algebra.Frobenius.Basic
public import TauCeti.Algebra.MonoidAlgebra.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent

/-!
# Ring-General Dual Submodules, Self-Duality Rigidity, and Idempotent Corner Algebras

This module develops two domain-agnostic algebraic pillars connecting bilinear submodule duality,
Frobenius functionals, idempotent corner algebras, and character idempotents in group algebras:

1. **Ring-general dual submodules, self-duality rigidity, and algebra trace forms
   (`LinearMap.BilinForm.ringDualSubmodule`, `LinearMap.BilinForm.IsSelfDualSubmodule`,
   `LinearMap.mulBilinForm`)**:
   - Whereas Mathlib's `LinearMap.BilinForm.dualSubmodule` requires a field of scalars, we define
     `B.ringDualSubmodule R N = {x : M | ∀ y ∈ N, B x y ∈ (1 : Submodule R S)}` for any
     `B : LinearMap.BilinForm S M` and `R`-submodule `N : Submodule R M` over arbitrary commutative
     rings `R` and `S` with `[Algebra R S] [IsScalarTower R S M]`, agreeing definitionally with
     `B.dualSubmodule N` when `S` is a field (`ringDualSubmodule_eq_dualSubmodule`).
   - We establish antitonicity (`ringDualSubmodule_anti`), the flip Galois adjunction
     (`le_flip_ringDualSubmodule_iff`), the generator criterion
     (`span_le_ringDualSubmodule_span_iff`), and two-sided self-duality
     `B.IsSelfDualSubmodule R N` (`B.ringDualSubmodule R N = N ∧ B.flip.ringDualSubmodule R N = N`,
     collapsing to `B.ringDualSubmodule R N = N` when `B.IsSymm`).
   - We prove the **Self-Dual Mutual-Pairing Equality Theorem**
     (`eq_of_isSelfDualSubmodule_of_forall_mem_one` and
     `eq_iff_forall_mem_one_of_isSelfDualSubmodule`): any two self-dual `R`-submodules `N₁, N₂`
     whose mutual pairings `B x y` (`x ∈ N₁, y ∈ N₂`) lie in `(1 : Submodule R S)` must coincide
     (`N₁ = N₂`), together with its `[Field S]` corollary for `dualSubmodule` and its
     specialization to multiplication bilinear forms `φ.mulBilinForm` of linear functionals
     `φ : A →ₗ[S] S` on `R`-spanning sets.

2. **Idempotent corner functoriality and subgroup character idempotents
   (`MonoidAlgebra.subgroupCharIdempotent`, `MonoidAlgebra.scaledOneCoeff`)**:
   - Building directly on `TauCeti.cornerSubmodule`, `TauCeti.mul_mem_cornerSubmodule`, and
     `IsIdempotentElem.cornerAlgHom` from `TauCeti.RingTheory.Idempotents.Corner.Basic`, for an
     idempotent `e : A` (`he : IsIdempotentElem e`) in a semiring `A` over a commutative semiring
     `R`, we prove identity membership (`TauCeti.self_mem_cornerSubmodule`) and `AlgHom` pushforward
     on corner submodules (`TauCeti.map_mem_cornerSubmodule`, `TauCeti.map_cornerSubmodule_le`).
   - For a group algebra `MonoidAlgebra R G` over a commutative ring `R`, a finite subgroup
     `U : Subgroup G`, and a linear character `ψ : U →* Rˣ`, we define the embedded character
     idempotent `MonoidAlgebra.subgroupCharIdempotent U ψ` via `U.subtype` and
     `TauCeti.charIdempotent ψ`, establishing idempotence, the piecewise coefficient formula, left
     and right `U`-eigencharacter scaling, and pushforward functoriality along injective group
     homomorphisms `ι : G →* H`.
   - We define the scaled identity-evaluation functional `MonoidAlgebra.scaledOneCoeff c` sending
     `x ↦ c * x.coeff 1`, proving traciality (`scaledOneCoeff_mul_comm`), exact unit normalization
     `scaledOneCoeff (Nat.card U : R) (subgroupCharIdempotent U ψ) = 1` when
     `IsUnit (Nat.card U : R)`, and symmetric Frobenius nondegeneracy over fields (and over any
     commutative ring when `IsUnit c`).

3. **Concrete `[Nontrivial]` witnesses and hypothesis sharpness**:
   - Over `ℤ ⊆ ℚ` on `ℚ`: `(1 : Submodule ℤ ℚ)` is self-dual for
     `(LinearMap.id : ℚ →ₗ[ℚ] ℚ).mulBilinForm`, whereas `Submodule.span ℤ {(2 : ℚ)}` has dual
     `Submodule.span ℤ {(1 / 2 : ℚ)} ≠ Submodule.span ℤ {(2 : ℚ)}` despite pairing into
     `(1 : Submodule ℤ ℚ)` against `(1 : Submodule ℤ ℚ)`, proving that self-duality of *both*
     submodules is sharp in the mutual-pairing equality theorem.
   - On `MonoidAlgebra ℚ (Multiplicative (ZMod 2))` with `U = ⊤` and trivial character `1`:
     `subgroupCharIdempotent` is nontrivial (`≠ 0` and `≠ 1`), idempotent, satisfies
     `scaledOneCoeff 2 e = 1`, and cuts out a nontrivial proper corner submodule (`≠ ⊥` and `≠ ⊤`).

## Main declarations

* `LinearMap.BilinForm.ringDualSubmodule`, `LinearMap.BilinForm.ringDualSubmodule_eq_dualSubmodule`,
  `LinearMap.BilinForm.ringDualSubmodule_anti`, `LinearMap.BilinForm.le_flip_ringDualSubmodule_iff`:
  ring-general dual submodule and its Galois adjunction.
* `LinearMap.BilinForm.IsSelfDualSubmodule`,
  `LinearMap.BilinForm.eq_of_isSelfDualSubmodule_of_forall_mem_one`,
  `LinearMap.BilinForm.eq_iff_forall_mem_one_of_isSelfDualSubmodule`,
  `LinearMap.BilinForm.eq_of_dualSubmodule_eq_of_forall_mem_one`: self-dual submodule predicate and
  mutual-pairing rigidity theorem.
* `LinearMap.mulBilinForm`, `LinearMap.isSymm_mulBilinForm_iff`,
  `LinearMap.nondegenerate_mulBilinForm_iff_isFrobeniusFunctional`,
  `LinearMap.eq_of_isSelfDualSubmodule_mulBilinForm_of_span`: multiplication bilinear form of a
  linear functional and spanning-set self-dual equality criterion.
* `TauCeti.self_mem_cornerSubmodule`, `TauCeti.map_mem_cornerSubmodule`,
  `TauCeti.map_cornerSubmodule_le`: idempotent corner submodule membership and `AlgHom` pushforward.
* `MonoidAlgebra.subgroupCharIdempotent`, `MonoidAlgebra.isIdempotentElem_subgroupCharIdempotent`,
  `MonoidAlgebra.coeff_subgroupCharIdempotent`, `MonoidAlgebra.single_mul_subgroupCharIdempotent`,
  `MonoidAlgebra.subgroupCharIdempotent_mul_single`,
  `MonoidAlgebra.mapDomainRingHom_subgroupCharIdempotent`: embedded subgroup character idempotents.
* `MonoidAlgebra.scaledOneCoeff`, `MonoidAlgebra.scaledOneCoeff_mul_comm`,
  `MonoidAlgebra.scaledOneCoeff_subgroupCharIdempotent`,
  `MonoidAlgebra.isSymmetricFrobeniusFunctional_scaledOneCoeff`: scaled identity-coefficient trace
  forms and Frobenius nondegeneracy.
* `LinearMap.isSelfDualSubmodule_one_int_rat`,
  `LinearMap.ringDualSubmodule_span_two_int_rat`,
  `LinearMap.not_isSelfDualSubmodule_span_two_int_rat`,
  `MonoidAlgebra.subgroupCharIdempotent_zmodTwo_ne_zero`,
  `MonoidAlgebra.subgroupCharIdempotent_zmodTwo_ne_one`,
  `MonoidAlgebra.scaledOneCoeff_two_subgroupCharIdempotent_zmodTwo`,
  `MonoidAlgebra.cornerSubmodule_subgroupCharIdempotent_zmodTwo_ne_bot_and_ne_top`: concrete
  `[Nontrivial]` witnesses and sharpness counterexamples.

## References

* Tzu-Jan Li, Jack Shotton, *On endomorphism algebras of Gelfand-Graev representations II*,
  arXiv:2205.05601 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Ring-General Dual Submodules, Self-Duality Rigidity, and Algebra Trace Forms -/

namespace LinearMap

namespace BilinForm

section RingDual

variable {R S M : Type*} [CommRing R] [CommRing S] [AddCommGroup M]
  [Algebra R S] [Module R M] [Module S M] [IsScalarTower R S M]

variable (R) in
/-- Given a bilinear form `B : LinearMap.BilinForm S M` over a commutative `R`-algebra `S` and an
`R`-submodule `N : Submodule R M`, `B.ringDualSubmodule R N` is the `R`-submodule
`{x : M | ∀ y ∈ N, B x y ∈ (1 : Submodule R S)}` of elements whose right pairings with `N` lie in
the image `(1 : Submodule R S)` of `algebraMap R S`. Unlike `LinearMap.BilinForm.dualSubmodule`,
this construction requires only `[CommRing S]`. -/
def ringDualSubmodule (B : LinearMap.BilinForm S M) (N : Submodule R M) : Submodule R M where
  carrier := {x : M | ∀ y ∈ N, B x y ∈ (1 : Submodule R S)}
  add_mem' {a b} ha hb y hy := by simpa using add_mem (ha y hy) (hb y hy)
  zero_mem' y _ := by rw [B.zero_left]; exact zero_mem _
  smul_mem' r a ha y hy := by
    have hsmul : B (r • a) y = r • B a y := by
      rw [← algebraMap_smul S r a, map_smul, LinearMap.smul_apply, algebraMap_smul]
    rw [hsmul]
    exact (1 : Submodule R S).smul_mem r (ha y hy)

/-- Carrier characterization of `LinearMap.BilinForm.ringDualSubmodule`. -/
theorem ringDualSubmodule_def (B : LinearMap.BilinForm S M) (N : Submodule R M) :
    (B.ringDualSubmodule R N : Set M) = {x : M | ∀ y ∈ N, B x y ∈ (1 : Submodule R S)} := rfl

@[simp, grind =]
theorem mem_ringDualSubmodule_iff {B : LinearMap.BilinForm S M} {N : Submodule R M} {x : M} :
    x ∈ B.ringDualSubmodule R N ↔ ∀ y ∈ N, B x y ∈ (1 : Submodule R S) := Iff.rfl

@[simp]
theorem ringDualSubmodule_bot (B : LinearMap.BilinForm S M) :
    B.ringDualSubmodule R (⊥ : Submodule R M) = ⊤ := by
  ext x
  simp only [mem_ringDualSubmodule_iff, Submodule.mem_bot, forall_eq, map_zero, zero_mem,
    Submodule.mem_top]

/-- Taking `ringDualSubmodule` with respect to a bilinear form reverses submodule inclusions. -/
theorem ringDualSubmodule_anti (B : LinearMap.BilinForm S M) :
    Antitone (B.ringDualSubmodule R) :=
  fun _ _ h _ hx y hy ↦ hx y (h hy)

/-- Flip Galois adjunction for `ringDualSubmodule`: `N₁ ≤ B.flip.ringDualSubmodule R N₂` if and
only if `N₂ ≤ B.ringDualSubmodule R N₁`. -/
theorem le_flip_ringDualSubmodule_iff {B : LinearMap.BilinForm S M} {N₁ N₂ : Submodule R M} :
    N₁ ≤ B.flip.ringDualSubmodule R N₂ ↔ N₂ ≤ B.ringDualSubmodule R N₁ := by
  change (∀ x ∈ N₁, ∀ y ∈ N₂, B y x ∈ (1 : Submodule R S)) ↔
    ∀ y ∈ N₂, ∀ x ∈ N₁, B y x ∈ (1 : Submodule R S)
  exact forall₂_comm

/-- An element lies in `B.ringDualSubmodule R (Submodule.span R s)` if and only if its pairings
with every generator `y ∈ s` lie in `(1 : Submodule R S)`. -/
theorem mem_ringDualSubmodule_span_iff {B : LinearMap.BilinForm S M} {s : Set M} {x : M} :
    x ∈ B.ringDualSubmodule R (Submodule.span R s) ↔
      ∀ y ∈ s, B x y ∈ (1 : Submodule R S) := by
  constructor
  · exact fun hx y hy ↦ hx y (Submodule.subset_span hy)
  · intro hx y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · exact fun z hz ↦ hx z hz
    · rw [map_zero]
      exact zero_mem _
    · intro a b _ _ ha hb
      simpa using add_mem ha hb
    · intro r a _ ha
      have hsmul : B x (r • a) = r • B x a := by
        rw [← algebraMap_smul S r a, map_smul, algebraMap_smul]
      rw [hsmul]
      exact (1 : Submodule R S).smul_mem r ha

/-- A span `Submodule.span R s₁` lies in `B.ringDualSubmodule R (Submodule.span R s₂)` if and only
if every generator pair `(x, y) ∈ s₁ × s₂` pairs into `(1 : Submodule R S)`. -/
theorem span_le_ringDualSubmodule_span_iff {B : LinearMap.BilinForm S M} {s₁ s₂ : Set M} :
    Submodule.span R s₁ ≤ B.ringDualSubmodule R (Submodule.span R s₂) ↔
      ∀ x ∈ s₁, ∀ y ∈ s₂, B x y ∈ (1 : Submodule R S) := by
  rw [Submodule.span_le]
  exact ⟨fun h x hx ↦ mem_ringDualSubmodule_span_iff.mp (h hx),
    fun h x hx ↦ mem_ringDualSubmodule_span_iff.mpr (h x hx)⟩

/-- For a symmetric bilinear form `B`, `B.flip.ringDualSubmodule R N` equals
`B.ringDualSubmodule R N`. -/
theorem flip_ringDualSubmodule_eq_of_isSymm {B : LinearMap.BilinForm S M} (hB : B.IsSymm)
    (N : Submodule R M) :
    B.flip.ringDualSubmodule R N = B.ringDualSubmodule R N := by
  ext x
  simp [hB.eq]

variable (R) in
/-- An `R`-submodule `N : Submodule R M` is **two-sided self-dual** with respect to
`B : LinearMap.BilinForm S M` when both its right dual `B.ringDualSubmodule R N` and its left dual
`B.flip.ringDualSubmodule R N` equal `N`. -/
def IsSelfDualSubmodule (B : LinearMap.BilinForm S M) (N : Submodule R M) : Prop :=
  B.ringDualSubmodule R N = N ∧ B.flip.ringDualSubmodule R N = N

/-- Definitional unfolding of `LinearMap.BilinForm.IsSelfDualSubmodule`. -/
theorem isSelfDualSubmodule_def (B : LinearMap.BilinForm S M) (N : Submodule R M) :
    B.IsSelfDualSubmodule R N = (B.ringDualSubmodule R N = N ∧ B.flip.ringDualSubmodule R N = N) :=
  rfl

@[simp, grind =]
theorem isSelfDualSubmodule_iff {B : LinearMap.BilinForm S M} {N : Submodule R M} :
    B.IsSelfDualSubmodule R N ↔
      B.ringDualSubmodule R N = N ∧ B.flip.ringDualSubmodule R N = N := Iff.rfl

/-- Self-duality is symmetric under replacing `B` by `B.flip`. -/
theorem IsSelfDualSubmodule.flip {B : LinearMap.BilinForm S M} {N : Submodule R M}
    (hN : B.IsSelfDualSubmodule R N) : B.flip.IsSelfDualSubmodule R N :=
  ⟨hN.2, by
    have hflip : B.flip.flip = B := by ext; rfl
    rw [hflip]
    exact hN.1⟩

/-- For a symmetric bilinear form `B`, two-sided self-duality reduces to the single identity
`B.ringDualSubmodule R N = N`. -/
theorem isSelfDualSubmodule_iff_of_isSymm {B : LinearMap.BilinForm S M} (hB : B.IsSymm)
    {N : Submodule R M} :
    B.IsSelfDualSubmodule R N ↔ B.ringDualSubmodule R N = N := by
  rw [isSelfDualSubmodule_iff, flip_ringDualSubmodule_eq_of_isSymm hB, and_self]

/-- Every element of a self-dual submodule pairs with every element of that submodule into
`(1 : Submodule R S)`. -/
theorem IsSelfDualSubmodule.apply_mem_one {B : LinearMap.BilinForm S M} {N : Submodule R M}
    (hN : B.IsSelfDualSubmodule R N) {x y : M} (hx : x ∈ N) (hy : y ∈ N) :
    B x y ∈ (1 : Submodule R S) := by
  have hx' : x ∈ B.ringDualSubmodule R N := hN.1.symm ▸ hx
  exact hx' y hy

/-- **Self-Dual Mutual-Pairing Equality Theorem.** If `N₁, N₂ : Submodule R M` are both self-dual
with respect to `B : LinearMap.BilinForm S M` and every mutual pairing `B x y` (`x ∈ N₁`, `y ∈ N₂`)
lies in `(1 : Submodule R S)`, then `N₁ = N₂`. -/
theorem eq_of_isSelfDualSubmodule_of_forall_mem_one {B : LinearMap.BilinForm S M}
    {N₁ N₂ : Submodule R M} (hN₁ : B.IsSelfDualSubmodule R N₁)
    (hN₂ : B.IsSelfDualSubmodule R N₂)
    (hpair : ∀ x ∈ N₁, ∀ y ∈ N₂, B x y ∈ (1 : Submodule R S)) :
    N₁ = N₂ := by
  have hle₁₂ : N₁ ≤ N₂ := by
    rw [← hN₂.1]
    exact hpair
  have hle₂₁ : N₂ ≤ N₁ := by
    calc
      N₂ = B.flip.ringDualSubmodule R N₂ := hN₂.2.symm
      _ ≤ B.flip.ringDualSubmodule R N₁ := B.flip.ringDualSubmodule_anti hle₁₂
      _ = N₁ := hN₁.2
  exact le_antisymm hle₁₂ hle₂₁

/-- Two self-dual `R`-submodules `N₁, N₂` are equal if and only if every mutual pairing `B x y`
(`x ∈ N₁`, `y ∈ N₂`) lies in `(1 : Submodule R S)`. -/
theorem eq_iff_forall_mem_one_of_isSelfDualSubmodule {B : LinearMap.BilinForm S M}
    {N₁ N₂ : Submodule R M} (hN₁ : B.IsSelfDualSubmodule R N₁)
    (hN₂ : B.IsSelfDualSubmodule R N₂) :
    N₁ = N₂ ↔ ∀ x ∈ N₁, ∀ y ∈ N₂, B x y ∈ (1 : Submodule R S) := by
  refine ⟨?_, eq_of_isSelfDualSubmodule_of_forall_mem_one hN₁ hN₂⟩
  rintro rfl x hx y hy
  exact hN₁.apply_mem_one hx hy

end RingDual

section FieldCompatibility

variable {R K V : Type*} [CommRing R] [Field K] [AddCommGroup V]
  [Algebra R K] [Module R V] [Module K V] [IsScalarTower R K V]

/-- When the ambient scalar ring `K` is a field, `B.ringDualSubmodule R N` agrees with Mathlib's
`B.dualSubmodule N`. -/
@[simp]
theorem ringDualSubmodule_eq_dualSubmodule (B : LinearMap.BilinForm K V) (N : Submodule R V) :
    B.ringDualSubmodule R N = B.dualSubmodule N := rfl

/-- Over a field `K`, if `N₁, N₂ : Submodule R V` satisfy `B.dualSubmodule N₁ = N₁`,
`B.flip.dualSubmodule N₁ = N₁`, `B.dualSubmodule N₂ = N₂`, and `B.flip.dualSubmodule N₂ = N₂`, and
every mutual pairing `B x y` (`x ∈ N₁`, `y ∈ N₂`) lies in `(1 : Submodule R K)`, then `N₁ = N₂`. -/
theorem eq_of_dualSubmodule_eq_of_forall_mem_one {B : LinearMap.BilinForm K V}
    {N₁ N₂ : Submodule R V}
    (hN₁ : B.dualSubmodule N₁ = N₁) (hN₁' : B.flip.dualSubmodule N₁ = N₁)
    (hN₂ : B.dualSubmodule N₂ = N₂) (hN₂' : B.flip.dualSubmodule N₂ = N₂)
    (hpair : ∀ x ∈ N₁, ∀ y ∈ N₂, B x y ∈ (1 : Submodule R K)) :
    N₁ = N₂ :=
  eq_of_isSelfDualSubmodule_of_forall_mem_one ⟨hN₁, hN₁'⟩ ⟨hN₂, hN₂'⟩ hpair

/-- Over a field `K` and a symmetric bilinear form `B`, two self-dual `R`-submodules `N₁, N₂`
(`B.dualSubmodule N₁ = N₁` and `B.dualSubmodule N₂ = N₂`) coincide whenever all mutual pairings lie
in `(1 : Submodule R K)`. -/
theorem eq_of_dualSubmodule_eq_of_isSymm {B : LinearMap.BilinForm K V} (hB : B.IsSymm)
    {N₁ N₂ : Submodule R V} (hN₁ : B.dualSubmodule N₁ = N₁) (hN₂ : B.dualSubmodule N₂ = N₂)
    (hpair : ∀ x ∈ N₁, ∀ y ∈ N₂, B x y ∈ (1 : Submodule R K)) :
    N₁ = N₂ :=
  eq_of_isSelfDualSubmodule_of_forall_mem_one
    ((isSelfDualSubmodule_iff_of_isSymm hB).mpr hN₁)
    ((isSelfDualSubmodule_iff_of_isSymm hB).mpr hN₂)
    hpair

end FieldCompatibility

end BilinForm

section MulBilinForm

variable {S A : Type*} [CommSemiring S] [NonUnitalNonAssocSemiring A]
  [Module S A] [SMulCommClass S A A] [IsScalarTower S A A]

/-- The associative multiplication bilinear form `(a, b) ↦ φ (a * b)` induced on an `S`-algebra
`A` by an `S`-linear functional `φ : A →ₗ[S] S`. -/
def mulBilinForm (φ : A →ₗ[S] S) : LinearMap.BilinForm S A :=
  (LinearMap.mul S A).compr₂ φ

/-- Definitional unfolding of `LinearMap.mulBilinForm`. -/
theorem mulBilinForm_def (φ : A →ₗ[S] S) :
    φ.mulBilinForm = (LinearMap.mul S A).compr₂ φ := rfl

@[simp, grind =]
theorem mulBilinForm_apply (φ : A →ₗ[S] S) (a b : A) :
    φ.mulBilinForm a b = φ (a * b) := rfl

/-- The multiplication bilinear form `φ.mulBilinForm` is symmetric if and only if `φ` is tracial
(`∀ a b, φ (a * b) = φ (b * a)`). -/
@[simp, grind =]
theorem isSymm_mulBilinForm_iff (φ : A →ₗ[S] S) :
    φ.mulBilinForm.IsSymm ↔ ∀ a b : A, φ (a * b) = φ (b * a) := by
  simp [BilinForm.isSymm_def]

end MulBilinForm

section MulBilinFormUnital

variable {S A : Type*} [CommSemiring S] [Semiring A] [Algebra S A]

/-- On a unital `S`-algebra `A`, the multiplication bilinear form `φ.mulBilinForm` is nondegenerate
if and only if `φ` is a Frobenius functional (`φ.IsFrobeniusFunctional`). -/
@[simp, grind =]
theorem nondegenerate_mulBilinForm_iff_isFrobeniusFunctional (φ : A →ₗ[S] S) :
    φ.mulBilinForm.Nondegenerate ↔ φ.IsFrobeniusFunctional := by
  rw [isFrobeniusFunctional_iff]
  simp [LinearMap.Nondegenerate, LinearMap.SeparatingLeft, LinearMap.SeparatingRight]

/-- A functional `φ : A →ₗ[S] S` is a symmetric Frobenius functional if and only if
`φ.mulBilinForm` is both nondegenerate and symmetric. -/
theorem isSymmetricFrobeniusFunctional_iff_mulBilinForm (φ : A →ₗ[S] S) :
    φ.IsSymmetricFrobeniusFunctional ↔
      φ.mulBilinForm.Nondegenerate ∧ φ.mulBilinForm.IsSymm := by
  rw [nondegenerate_mulBilinForm_iff_isFrobeniusFunctional, isSymm_mulBilinForm_iff]
  exact ⟨fun h ↦ ⟨h.isFrobeniusFunctional, h.apply_mul_comm⟩, fun ⟨hnd, hsymm⟩ ↦ ⟨hnd, hsymm⟩⟩

end MulBilinFormUnital

section MulBilinFormSelfDual

variable {R S A : Type*} [CommRing R] [CommRing S] [Ring A]
  [Algebra R S] [Module R A] [Algebra S A] [IsScalarTower R S A]

/-- Direct self-dual submodule equality for the multiplication bilinear form `φ.mulBilinForm` of a
linear functional `φ : A →ₗ[S] S`. -/
theorem eq_of_isSelfDualSubmodule_mulBilinForm {φ : A →ₗ[S] S} {N₁ N₂ : Submodule R A}
    (hN₁ : φ.mulBilinForm.IsSelfDualSubmodule R N₁)
    (hN₂ : φ.mulBilinForm.IsSelfDualSubmodule R N₂)
    (hpair : ∀ x ∈ N₁, ∀ y ∈ N₂, φ (x * y) ∈ (1 : Submodule R S)) :
    N₁ = N₂ :=
  BilinForm.eq_of_isSelfDualSubmodule_of_forall_mem_one hN₁ hN₂ hpair

/-- **Spanning-Set Self-Dual Equality Criterion for Algebra Trace Forms.** If
`N₁, N₂ : Submodule R A` are self-dual with respect to `φ.mulBilinForm`, `Submodule.span R s₁ = N₁`,
and `Submodule.span R s₂ = N₂`, then `N₁ = N₂` as soon as `φ (g₁ * g₂) ∈ (1 : Submodule R S)` for
all generators `g₁ ∈ s₁` and `g₂ ∈ s₂`. -/
theorem eq_of_isSelfDualSubmodule_mulBilinForm_of_span {φ : A →ₗ[S] S}
    {N₁ N₂ : Submodule R A} {s₁ s₂ : Set A}
    (hN₁ : φ.mulBilinForm.IsSelfDualSubmodule R N₁)
    (hN₂ : φ.mulBilinForm.IsSelfDualSubmodule R N₂)
    (hs₁ : Submodule.span R s₁ = N₁) (hs₂ : Submodule.span R s₂ = N₂)
    (hgen : ∀ g₁ ∈ s₁, ∀ g₂ ∈ s₂, φ (g₁ * g₂) ∈ (1 : Submodule R S)) :
    N₁ = N₂ := by
  have hle : N₁ ≤ φ.mulBilinForm.ringDualSubmodule R N₂ := by
    rw [← hs₁, ← hs₂, BilinForm.span_le_ringDualSubmodule_span_iff]
    exact hgen
  exact eq_of_isSelfDualSubmodule_mulBilinForm hN₁ hN₂ fun x hx y hy ↦ hle hx y hy

end MulBilinFormSelfDual

end LinearMap

/-! ### 2. Idempotent Corner Functoriality on `TauCeti.cornerSubmodule` and `Corner` -/

namespace TauCeti

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- An idempotent `e : A` belongs to its own corner submodule `TauCeti.cornerSubmodule R e e`. -/
theorem self_mem_cornerSubmodule {e : A} (he : IsIdempotentElem e) :
    e ∈ TauCeti.cornerSubmodule R e e := by
  simpa [he.eq] using TauCeti.mul_mul_mem_cornerSubmodule R e e e

end Semiring

section AlgHom

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- Any `R`-algebra homomorphism `f : A →ₐ[R] B` sends `TauCeti.cornerSubmodule R e e` into
`TauCeti.cornerSubmodule R (f e) (f e)`. -/
theorem map_mem_cornerSubmodule {e : A} (he : IsIdempotentElem e) (f : A →ₐ[R] B) {x : A}
    (hx : x ∈ TauCeti.cornerSubmodule R e e) :
    f x ∈ TauCeti.cornerSubmodule R (f e) (f e) :=
  (TauCeti.mem_cornerSubmodule_iff R (he.map f.toNonUnitalRingHom)
    (he.map f.toNonUnitalRingHom)).mpr <| by
      have hfx := (TauCeti.mem_cornerSubmodule_iff R he he).mp hx
      calc
        f e * f x * f e = f (e * x * e) := by simp only [← map_mul]
        _ = f x := congrArg f hfx

/-- Submodule pushforward inclusion `Submodule.map f.toLinearMap (TauCeti.cornerSubmodule R e e)`
inside `TauCeti.cornerSubmodule R (f e) (f e)` along `f : A →ₐ[R] B`. -/
theorem map_cornerSubmodule_le {e : A} (he : IsIdempotentElem e) (f : A →ₐ[R] B) :
    Submodule.map f.toLinearMap (TauCeti.cornerSubmodule R e e) ≤
      TauCeti.cornerSubmodule R (f e) (f e) := by
  rintro _ ⟨x, hx, rfl⟩
  exact map_mem_cornerSubmodule he f hx

end AlgHom

end TauCeti

/-! ### 3. Subgroup Character Idempotents and Scaled Identity-Coefficient Trace Forms -/

namespace MonoidAlgebra

section SubgroupCharIdempotent

variable {R G : Type*} [CommRing R] [Group G]

/-- Given a finite subgroup `U : Subgroup G` and a linear character `ψ : U →* Rˣ`,
`MonoidAlgebra.subgroupCharIdempotent U ψ` is the character idempotent `TauCeti.charIdempotent ψ`
embedded into the ambient group algebra `MonoidAlgebra R G` via `U.subtype`. -/
noncomputable def subgroupCharIdempotent (U : Subgroup G) [Fintype U] (ψ : U →* Rˣ) :
    MonoidAlgebra R G :=
  mapDomainRingHom R U.subtype (TauCeti.charIdempotent ψ)

/-- Definitional unfolding of `MonoidAlgebra.subgroupCharIdempotent`. -/
theorem subgroupCharIdempotent_def (U : Subgroup G) [Fintype U] (ψ : U →* Rˣ) :
    subgroupCharIdempotent U ψ = mapDomainRingHom R U.subtype (TauCeti.charIdempotent ψ) := rfl

/-- `MonoidAlgebra.subgroupCharIdempotent U ψ` is idempotent in `MonoidAlgebra R G` (without any
invertibility assumption on `Nat.card U`). -/
theorem isIdempotentElem_subgroupCharIdempotent (U : Subgroup G) [Fintype U] (ψ : U →* Rˣ) :
    IsIdempotentElem (subgroupCharIdempotent U ψ) :=
  (TauCeti.isIdempotentElem_charIdempotent ψ).map (mapDomainRingHom R U.subtype)

private theorem mapDomainRingHom_smul {M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
    (r : R) (x : MonoidAlgebra R M) :
    mapDomainRingHom R f (r • x) = r • mapDomainRingHom R f x := by
  ext n
  simp [Finsupp.mapDomain, Finsupp.sum, Finset.mul_sum]

/-- Explicit sum expansion of `MonoidAlgebra.subgroupCharIdempotent U ψ` over `u : U`. -/
theorem subgroupCharIdempotent_eq_sum (U : Subgroup G) [Fintype U] (ψ : U →* Rˣ) :
    subgroupCharIdempotent U ψ =
      Ring.inverse (Nat.card U : R) •
        ∑ u : U, (((ψ u)⁻¹ : Rˣ) : R) • single (u : G) (1 : R) := by
  rw [subgroupCharIdempotent_def, TauCeti.charIdempotent_eq_sum, mapDomainRingHom_smul, map_sum]
  refine congrArg (Ring.inverse (Nat.card U : R) • ·) (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [mapDomainRingHom_smul]
  simp

/-- Piecewise coefficient formula for `MonoidAlgebra.subgroupCharIdempotent U ψ` at `g : G`: equal
to `Ring.inverse (Nat.card U : R) * (ψ ⟨g, hg⟩)⁻¹` if `hg : g ∈ U`, and `0` otherwise. -/
theorem coeff_subgroupCharIdempotent (U : Subgroup G) [Fintype U] (ψ : U →* Rˣ)
    [DecidablePred (· ∈ U)] (g : G) :
    (subgroupCharIdempotent U ψ).coeff g =
      if hg : g ∈ U then Ring.inverse (Nat.card U : R) * (((ψ ⟨g, hg⟩)⁻¹ : Rˣ) : R) else 0 := by
  rw [subgroupCharIdempotent_def, mapDomainRingHom_apply, coeff_mapDomain]
  split_ifs with hg
  · have hmap :=
      Finsupp.mapDomain_apply_of_injective (f := U.subtype) Subtype.val_injective
        (TauCeti.charIdempotent ψ).coeff ⟨g, hg⟩
    exact hmap.trans (TauCeti.coeff_charIdempotent ψ ⟨g, hg⟩)
  · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨u, hu⟩ ↦ hg (hu ▸ u.property)

@[simp]
theorem coeff_subgroupCharIdempotent_of_mem (U : Subgroup G) [Fintype U] (ψ : U →* Rˣ)
    {g : G} (hg : g ∈ U) :
    (subgroupCharIdempotent U ψ).coeff g =
      Ring.inverse (Nat.card U : R) * (((ψ ⟨g, hg⟩)⁻¹ : Rˣ) : R) := by
  classical
  rw [coeff_subgroupCharIdempotent]
  simp [hg]

@[simp]
theorem coeff_subgroupCharIdempotent_of_notMem (U : Subgroup G) [Fintype U] (ψ : U →* Rˣ)
    {g : G} (hg : g ∉ U) :
    (subgroupCharIdempotent U ψ).coeff g = 0 := by
  classical
  rw [coeff_subgroupCharIdempotent]
  simp [hg]

/-- Coefficient of `subgroupCharIdempotent U ψ` at the identity element `1 : G`. -/
theorem coeff_subgroupCharIdempotent_one (U : Subgroup G) [Fintype U] (ψ : U →* Rˣ) :
    (subgroupCharIdempotent U ψ).coeff 1 = Ring.inverse (Nat.card U : R) := by
  have h1 : (⟨(1 : G), U.one_mem⟩ : U) = 1 := rfl
  rw [coeff_subgroupCharIdempotent_of_mem U ψ U.one_mem, h1, map_one, inv_one, Units.val_one,
    mul_one]

/-- Left multiplication by `single (u : G) 1` (`u : U`) scales `subgroupCharIdempotent U ψ` by
`ψ u`. -/
@[simp]
theorem single_mul_subgroupCharIdempotent (U : Subgroup G) [Fintype U] (ψ : U →* Rˣ) (u : U) :
    single (u : G) (1 : R) * subgroupCharIdempotent U ψ =
      (ψ u : R) • subgroupCharIdempotent U ψ := by
  have hsingle : single (u : G) (1 : R) = mapDomainRingHom R U.subtype (single u (1 : R)) := by
    simp
  rw [hsingle, subgroupCharIdempotent_def, ← map_mul, TauCeti.single_mul_charIdempotent,
    mapDomainRingHom_smul]

/-- Right multiplication by `single (u : G) 1` (`u : U`) scales `subgroupCharIdempotent U ψ` by
`ψ u`. -/
@[simp]
theorem subgroupCharIdempotent_mul_single (U : Subgroup G) [Fintype U] (ψ : U →* Rˣ) (u : U) :
    subgroupCharIdempotent U ψ * single (u : G) (1 : R) =
      (ψ u : R) • subgroupCharIdempotent U ψ := by
  have hsingle : single (u : G) (1 : R) = mapDomainRingHom R U.subtype (single u (1 : R)) := by
    simp
  rw [hsingle, subgroupCharIdempotent_def, ← map_mul, TauCeti.charIdempotent_mul_single,
    mapDomainRingHom_smul]

/-- Compatibility of `MonoidAlgebra.subgroupCharIdempotent` under an injective group homomorphism
`ι : G →* H`: pushing `subgroupCharIdempotent U ψ` forward along `mapDomainRingHom R ι` yields the
character idempotent of `U.map ι` attached to `ψ ∘ (U.equivMapOfInjective ι hι).symm`. -/
theorem mapDomainRingHom_subgroupCharIdempotent {H : Type*} [Group H]
    (U : Subgroup G) [Fintype U] (ψ : U →* Rˣ) (ι : G →* H) (hι : Function.Injective ι)
    [Fintype (U.map ι)] :
    mapDomainRingHom R ι (subgroupCharIdempotent U ψ) =
      subgroupCharIdempotent (U.map ι)
        (ψ.comp (U.equivMapOfInjective ι hι).symm.toMonoidHom) := by
  classical
  let e : U ≃* U.map ι := U.equivMapOfInjective ι hι
  have hcard : Nat.card (U.map ι) = Nat.card U := Nat.card_congr e.symm.toEquiv
  ext h
  rw [mapDomainRingHom_apply, coeff_mapDomain]
  by_cases hh : h ∈ U.map ι
  · obtain ⟨u, huU, rfl⟩ := Subgroup.mem_map.mp hh
    rw [Finsupp.mapDomain_apply_of_injective hι, coeff_subgroupCharIdempotent_of_mem U ψ huU,
      coeff_subgroupCharIdempotent_of_mem (U.map ι) _ hh, hcard]
    have hsymm : e.symm ⟨ι u, hh⟩ = ⟨u, huU⟩ := by
      apply e.injective
      ext
      simp [e]
    simp [e, hsymm]
  · rw [coeff_subgroupCharIdempotent_of_notMem (U.map ι) _ hh]
    by_cases hrange : h ∈ Set.range ι
    · obtain ⟨g, rfl⟩ := hrange
      have hgU : g ∉ U := fun hg ↦ hh (Subgroup.mem_map_of_mem ι hg)
      rw [Finsupp.mapDomain_apply_of_injective hι, coeff_subgroupCharIdempotent_of_notMem U ψ hgU]
    · exact Finsupp.mapDomain_of_notMem_range _ _ hrange

end SubgroupCharIdempotent

section ScaledOneCoeff

variable {R G : Type*} [CommRing R] [Group G]

/-- The **scaled identity-evaluation linear functional** `x ↦ c * x.coeff 1` on the group algebra
`MonoidAlgebra R G`. -/
noncomputable def scaledOneCoeff (c : R) : MonoidAlgebra R G →ₗ[R] R where
  toFun x := c * x.coeff 1
  map_add' x y := by simp [mul_add]
  map_smul' r x := by simp [mul_left_comm]

/-- Definitional unfolding of `MonoidAlgebra.scaledOneCoeff` on elements. -/
theorem scaledOneCoeff_def (c : R) (x : MonoidAlgebra R G) :
    scaledOneCoeff c x = c * x.coeff 1 := rfl

@[simp, grind =]
theorem scaledOneCoeff_apply (c : R) (x : MonoidAlgebra R G) :
    scaledOneCoeff c x = c * x.coeff 1 := rfl

@[simp]
theorem scaledOneCoeff_zero :
    scaledOneCoeff (0 : R) = (0 : MonoidAlgebra R G →ₗ[R] R) := by
  ext x
  simp

/-- **Tracial symmetry of `scaledOneCoeff`.** For every `c : R` and `x, y : MonoidAlgebra R G`,
`scaledOneCoeff c (x * y) = scaledOneCoeff c (y * x)`. -/
theorem scaledOneCoeff_mul_comm (c : R) (x y : MonoidAlgebra R G) :
    scaledOneCoeff c (x * y) = scaledOneCoeff c (y * x) := by
  rw [scaledOneCoeff_apply, scaledOneCoeff_apply, coeff_one_mul_comm]

/-- The multiplication bilinear form `(scaledOneCoeff c).mulBilinForm` on `MonoidAlgebra R G` is
symmetric. -/
theorem isSymm_mulBilinForm_scaledOneCoeff (c : R) :
    (scaledOneCoeff (G := G) c).mulBilinForm.IsSymm :=
  (LinearMap.isSymm_mulBilinForm_iff _).mpr (scaledOneCoeff_mul_comm c)

/-- **Normalization on `subgroupCharIdempotent`.** When `Nat.card U` is invertible in `R`,
evaluating `scaledOneCoeff (Nat.card U : R)` at `subgroupCharIdempotent U ψ` yields `1`. -/
theorem scaledOneCoeff_subgroupCharIdempotent (U : Subgroup G) [Fintype U] (ψ : U →* Rˣ)
    (hU : IsUnit (Nat.card U : R)) :
    scaledOneCoeff (Nat.card U : R) (subgroupCharIdempotent U ψ) = 1 := by
  rw [scaledOneCoeff_apply, coeff_subgroupCharIdempotent_one]
  exact Ring.mul_inverse_cancel (Nat.card U : R) hU

/-- Over any commutative ring `R` and group `G`, if `hc : IsUnit c`, then `scaledOneCoeff c` is a
symmetric Frobenius functional on `MonoidAlgebra R G`. -/
theorem isSymmetricFrobeniusFunctional_scaledOneCoeff_of_isUnit {c : R} (hc : IsUnit c) :
    (scaledOneCoeff (G := G) c).IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := by
    refine LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · ext g
      have hg := hx (single g⁻¹ 1)
      simp only [scaledOneCoeff_apply, coeff_mul_single_apply, inv_inv, mul_one, one_mul] at hg
      exact hc.mul_right_eq_zero.mp hg
    · ext g
      have hg := hy (single g⁻¹ 1)
      simp only [scaledOneCoeff_apply, coeff_single_mul_apply, inv_inv, mul_one, one_mul] at hg
      exact hc.mul_right_eq_zero.mp hg
  apply_mul_comm := scaledOneCoeff_mul_comm c

end ScaledOneCoeff

section ScaledOneCoeffField

variable {K G : Type*} [Field K] [Group G]

/-- Over a field `K` and any group `G` (including finite groups `[Fintype G]`), `scaledOneCoeff c`
is a symmetric Frobenius functional on `MonoidAlgebra K G` whenever `c ≠ 0`. -/
theorem isSymmetricFrobeniusFunctional_scaledOneCoeff {c : K} (hc : c ≠ 0) :
    (scaledOneCoeff (G := G) c).IsSymmetricFrobeniusFunctional :=
  isSymmetricFrobeniusFunctional_scaledOneCoeff_of_isUnit hc.isUnit

/-- Over a field `K` and any group `G`, `scaledOneCoeff c` is a symmetric Frobenius functional on
`MonoidAlgebra K G` if and only if `c ≠ 0`. -/
@[simp]
theorem isSymmetricFrobeniusFunctional_scaledOneCoeff_iff {c : K} :
    (scaledOneCoeff (G := G) c).IsSymmetricFrobeniusFunctional ↔ c ≠ 0 := by
  refine ⟨fun h hc ↦ ?_, isSymmetricFrobeniusFunctional_scaledOneCoeff⟩
  subst hc
  have h1 : (1 : MonoidAlgebra K G) = 0 :=
    h.isFrobeniusFunctional.eq_zero_of_forall_left fun b ↦ by simp
  exact one_ne_zero h1

end ScaledOneCoeffField

end MonoidAlgebra

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Sharpness Counterexamples -/

namespace LinearMap

/-- Over `ℤ ⊆ ℚ` on `ℚ`, `(1 : Submodule ℤ ℚ)` is self-dual for the standard multiplication form
`(LinearMap.id : ℚ →ₗ[ℚ] ℚ).mulBilinForm`. -/
theorem isSelfDualSubmodule_one_int_rat :
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).mulBilinForm.IsSelfDualSubmodule ℤ (1 : Submodule ℤ ℚ) := by
  have hsymm : (LinearMap.id : ℚ →ₗ[ℚ] ℚ).mulBilinForm.IsSymm :=
    (isSymm_mulBilinForm_iff _).mpr fun a b ↦ mul_comm a b
  rw [BilinForm.isSelfDualSubmodule_iff_of_isSymm hsymm]
  apply le_antisymm
  · intro x hx
    have h1 : (1 : ℚ) ∈ (1 : Submodule ℤ ℚ) := Submodule.mem_one.mpr ⟨1, by simp⟩
    simpa using hx 1 h1
  · intro x hx y hy
    obtain ⟨m, rfl⟩ := Submodule.mem_one.mp hx
    obtain ⟨n, rfl⟩ := Submodule.mem_one.mp hy
    exact Submodule.mem_one.mpr ⟨m * n, by simp⟩

/-- Over `ℤ ⊆ ℚ` on `ℚ`, the dual of `Submodule.span ℤ {(2 : ℚ)}` with respect to
`(LinearMap.id : ℚ →ₗ[ℚ] ℚ).mulBilinForm` is `Submodule.span ℤ {(1 / 2 : ℚ)}`. -/
theorem ringDualSubmodule_span_two_int_rat :
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).mulBilinForm.ringDualSubmodule ℤ (Submodule.span ℤ {(2 : ℚ)}) =
      Submodule.span ℤ {(1 / 2 : ℚ)} := by
  ext x
  rw [BilinForm.mem_ringDualSubmodule_span_iff, Submodule.mem_span_singleton]
  simp only [Set.mem_singleton_iff, forall_eq, mulBilinForm_apply, LinearMap.id_apply,
    Submodule.mem_one, eq_intCast, zsmul_eq_mul]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- `Submodule.span ℤ {(1 / 2 : ℚ)} ≠ Submodule.span ℤ {(2 : ℚ)}`, so `Submodule.span ℤ {(2 : ℚ)}`
is not self-dual even though every `x ∈ Submodule.span ℤ {(2 : ℚ)}` and `y ∈ (1 : Submodule ℤ ℚ)`
satisfies `x * y ∈ (1 : Submodule ℤ ℚ)` (showing that self-duality of *both* submodules is sharp
in `eq_of_isSelfDualSubmodule_of_forall_mem_one`). -/
theorem span_half_ne_span_two_int_rat :
    Submodule.span ℤ {(1 / 2 : ℚ)} ≠ Submodule.span ℤ {(2 : ℚ)} := by
  intro h
  have hmem : (1 / 2 : ℚ) ∈ Submodule.span ℤ {(2 : ℚ)} :=
    h ▸ Submodule.subset_span (Set.mem_singleton (1 / 2 : ℚ))
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨k, hk⟩ := hmem
  rw [zsmul_eq_mul] at hk
  have hk_int : 4 * k = 1 := by exact_mod_cast (by linarith : (4 * k : ℚ) = 1)
  omega

/-- Concrete negative witness for `LinearMap.BilinForm.IsSelfDualSubmodule` on `ℚ` over `ℤ`,
accompanied by the mutual-pairing property against `(1 : Submodule ℤ ℚ)` demonstrating sharpness of
the two-sided self-duality hypothesis in `eq_of_isSelfDualSubmodule_of_forall_mem_one`. -/
theorem not_isSelfDualSubmodule_span_two_int_rat :
    ¬ (LinearMap.id : ℚ →ₗ[ℚ] ℚ).mulBilinForm.IsSelfDualSubmodule ℤ
        (Submodule.span ℤ {(2 : ℚ)}) ∧
      (∀ x ∈ Submodule.span ℤ {(2 : ℚ)}, ∀ y ∈ (1 : Submodule ℤ ℚ),
        (LinearMap.id : ℚ →ₗ[ℚ] ℚ).mulBilinForm x y ∈ (1 : Submodule ℤ ℚ)) ∧
      Submodule.span ℤ {(2 : ℚ)} ≠ (1 : Submodule ℤ ℚ) := by
  refine ⟨fun h ↦ span_half_ne_span_two_int_rat (ringDualSubmodule_span_two_int_rat.symm.trans h.1),
    ?_, ?_⟩
  · intro x hx y hy
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨m, rfl⟩ := Submodule.mem_one.mp hy
    refine Submodule.mem_one.mpr ⟨2 * k * m, ?_⟩
    simp only [mulBilinForm_apply, LinearMap.id_apply, zsmul_eq_mul, eq_intCast]
    push_cast
    ring
  · intro h
    have h1 : (1 : ℚ) ∈ (1 : Submodule ℤ ℚ) := Submodule.mem_one.mpr ⟨1, by simp⟩
    have hmem : (1 : ℚ) ∈ Submodule.span ℤ {(2 : ℚ)} := h.symm ▸ h1
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨k, hk⟩ := hmem
    rw [zsmul_eq_mul] at hk
    have hk_int : 2 * k = 1 := by exact_mod_cast (by linarith : (2 * k : ℚ) = 1)
    omega

end LinearMap

namespace MonoidAlgebra

/-- Membership in the top subgroup `⊤ : Subgroup G` is decidable (`true` everywhere), allowing
Mathlib's `Subgroup` `Fintype` instance to fire automatically when `[Fintype G]`. -/
instance _root_.Subgroup.instDecidableMemTop {G : Type*} [Group G] :
    DecidablePred (· ∈ (⊤ : Subgroup G)) :=
  fun _ ↦ isTrue trivial

private theorem card_top_multiplicative_zmodTwo :
    (Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) : ℚ) = 2 := by
  rw [Subgroup.card_top, Nat.card_eq_fintype_card]
  decide

/-- On `MonoidAlgebra ℚ (Multiplicative (ZMod 2))`, the subgroup character idempotent of `⊤` and
the trivial character `1` is nonzero. -/
theorem subgroupCharIdempotent_zmodTwo_ne_zero :
    subgroupCharIdempotent (⊤ : Subgroup (Multiplicative (ZMod 2)))
      (1 : (⊤ : Subgroup (Multiplicative (ZMod 2))) →* ℚˣ) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) ↦ x.coeff 1) h
  rw [coeff_subgroupCharIdempotent_one, coeff_zero, card_top_multiplicative_zmodTwo] at h1
  norm_num at h1

/-- On `MonoidAlgebra ℚ (Multiplicative (ZMod 2))`, the subgroup character idempotent of `⊤` and
the trivial character `1` is distinct from `1`. -/
theorem subgroupCharIdempotent_zmodTwo_ne_one :
    subgroupCharIdempotent (⊤ : Subgroup (Multiplicative (ZMod 2)))
      (1 : (⊤ : Subgroup (Multiplicative (ZMod 2))) →* ℚˣ) ≠ 1 := by
  intro h
  have h1 := congrArg (fun x : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) ↦ x.coeff 1) h
  rw [coeff_subgroupCharIdempotent_one, card_top_multiplicative_zmodTwo] at h1
  norm_num [one_def] at h1

/-- On `MonoidAlgebra ℚ (Multiplicative (ZMod 2))`, `scaledOneCoeff 2` normalizes the subgroup
character idempotent of `⊤` and the trivial character `1` to `1`. -/
theorem scaledOneCoeff_two_subgroupCharIdempotent_zmodTwo :
    scaledOneCoeff (2 : ℚ)
      (subgroupCharIdempotent (⊤ : Subgroup (Multiplicative (ZMod 2)))
        (1 : (⊤ : Subgroup (Multiplicative (ZMod 2))) →* ℚˣ)) = 1 := by
  have hcard : (Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) : ℚ) = 2 :=
    card_top_multiplicative_zmodTwo
  rw [← hcard]
  exact scaledOneCoeff_subgroupCharIdempotent _ _ (by rw [hcard]; norm_num)

/-- On `MonoidAlgebra ℚ (Multiplicative (ZMod 2))`, the corner submodule of the trivial-character
idempotent of `⊤` is nontrivial (`≠ ⊥`) and proper (`≠ ⊤`): it contains the nonzero idempotent
itself, while `1` does not belong to it. -/
theorem cornerSubmodule_subgroupCharIdempotent_zmodTwo_ne_bot_and_ne_top :
    let e := subgroupCharIdempotent (⊤ : Subgroup (Multiplicative (ZMod 2)))
      (1 : (⊤ : Subgroup (Multiplicative (ZMod 2))) →* ℚˣ)
    TauCeti.cornerSubmodule ℚ e e ≠ ⊥ ∧ TauCeti.cornerSubmodule ℚ e e ≠ ⊤ := by
  intro e
  have he := isIdempotentElem_subgroupCharIdempotent (⊤ : Subgroup (Multiplicative (ZMod 2)))
    (1 : (⊤ : Subgroup (Multiplicative (ZMod 2))) →* ℚˣ)
  refine ⟨fun hbot ↦ subgroupCharIdempotent_zmodTwo_ne_zero ?_, fun htop ↦ ?_⟩
  · have hmem : e ∈ (⊥ : Submodule ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) :=
      hbot ▸ TauCeti.self_mem_cornerSubmodule he
    exact (Submodule.mem_bot ℚ).mp hmem
  · have hmem : (1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ∈
        TauCeti.cornerSubmodule ℚ e e := by
      rw [htop]
      trivial
    have he1 : e * 1 = 1 := TauCeti.mul_eq_self_of_mem_cornerSubmodule he hmem
    exact subgroupCharIdempotent_zmodTwo_ne_one (by simpa using he1)

end MonoidAlgebra
