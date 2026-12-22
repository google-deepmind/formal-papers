module

public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.LinearAlgebra.Graded.Multilinear

import Mathlib.Tactic.TFAE

/-!
# Graded Multilinear Algebra and Product Gradings

This file develops even linear maps, even linear equivalences, homogeneous and even multilinear
maps, componentwise surjectivity/injectivity and inverse criteria, grading transport, and binary
and finite direct-sum product gradings on internally decomposed modules over a semiring (or
commutative semiring / ring) `R`:

1. **Even linear maps, equivalences, and even multilinear maps**:
   `ColorAlgebra.IsEvenLinear`, `ColorAlgebra.IsEvenLinearEquiv`,
   `ColorAlgebra.IsEvenMultilinear` (specializing `MultilinearMap.IsHomogeneous` at degree `0`),
   and curried specializations `ColorAlgebra.IsEvenBilinear`,
   `ColorAlgebra.IsEvenTrilinear`, and `ColorAlgebra.IsEvenBilinearEnd`.
2. **Projection intertwining, composition, surjectivity/injectivity, automatic evenness of
   inverses, and grading transport**: `ColorAlgebra.isEvenLinear_iff_decompose_apply`,
   `ColorAlgebra.IsEvenLinear.injective_iff_piece`,
   `ColorAlgebra.IsEvenLinear.surjective_iff_piece`, `ColorAlgebra.isEvenLinearEquiv_tfae`, and
   `ColorAlgebra.transportGrading` via `DirectSum.IsInternal.map_linearEquiv`.
3. **Binary and finite product gradings**: `ColorAlgebra.prodGrading` and `ColorAlgebra.piGrading`
   with `DirectSum.Decomposition` instances and evenness of projections, inclusions, and tuples.
4. **Concrete witness on `ℤ × ℤ`**: `ColorAlgebra.exists_prodGrading_witness_int`.

## References

* Othmen Ncib, Sergei Silvestrov, *Kupershmidt operators on $3$-BiHom-Poisson color algebras and
  $3$-BiHom-pre-Poisson color algebras structures*, arXiv:2411.01413 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum

namespace ColorAlgebra

/-! ### 1. Even linear maps, equivalences, and homogeneous/even multilinear maps -/

section EvenLinear

variable {R I M N P : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]

/-- A linear map `f : M →ₗ[R] N` is even if it maps every piece `ℳ i` into `𝒩 i`. -/
def IsEvenLinear (ℳ : I → Submodule R M) (𝒩 : I → Submodule R N) (f : M →ₗ[R] N) : Prop :=
  ∀ ⦃i : I⦄ ⦃x : M⦄, x ∈ ℳ i → f x ∈ 𝒩 i

/-- Definitional unfolding of `ColorAlgebra.IsEvenLinear`. -/
theorem isEvenLinear_def (ℳ : I → Submodule R M) (𝒩 : I → Submodule R N) (f : M →ₗ[R] N) :
    IsEvenLinear ℳ 𝒩 f = (∀ ⦃i : I⦄ ⦃x : M⦄, x ∈ ℳ i → f x ∈ 𝒩 i) :=
  rfl

/-- Quantifier characterization of `ColorAlgebra.IsEvenLinear`. -/
@[simp, grind =]
theorem isEvenLinear_iff {ℳ : I → Submodule R M} {𝒩 : I → Submodule R N} {f : M →ₗ[R] N} :
    IsEvenLinear ℳ 𝒩 f ↔ ∀ (i : I) (x : M), x ∈ ℳ i → f x ∈ 𝒩 i :=
  ⟨fun h _ _ hx ↦ h hx, fun h _ _ hx ↦ h _ _ hx⟩

/-- Apply an even linear map to a homogeneous element. -/
theorem IsEvenLinear.map_mem {ℳ : I → Submodule R M} {𝒩 : I → Submodule R N} {f : M →ₗ[R] N}
    (hf : IsEvenLinear ℳ 𝒩 f) {i : I} {x : M} (hx : x ∈ ℳ i) : f x ∈ 𝒩 i :=
  hf hx

/-- The identity linear map is even. -/
theorem isEvenLinear_id (ℳ : I → Submodule R M) :
    IsEvenLinear ℳ ℳ (LinearMap.id : M →ₗ[R] M) :=
  fun _ _ hx ↦ hx

/-- The zero linear map is even. -/
theorem isEvenLinear_zero (ℳ : I → Submodule R M) (𝒩 : I → Submodule R N) :
    IsEvenLinear ℳ 𝒩 (0 : M →ₗ[R] N) :=
  fun _ _ _ ↦ Submodule.zero_mem _

/-- The sum of two even linear maps is even. -/
theorem IsEvenLinear.add {ℳ : I → Submodule R M} {𝒩 : I → Submodule R N} {f g : M →ₗ[R] N}
    (hf : IsEvenLinear ℳ 𝒩 f) (hg : IsEvenLinear ℳ 𝒩 g) : IsEvenLinear ℳ 𝒩 (f + g) :=
  fun _ _ hx ↦ Submodule.add_mem _ (hf hx) (hg hx)

/-- The composition of two even linear maps is even. -/
theorem IsEvenLinear.comp {ℳ : I → Submodule R M} {𝒩 : I → Submodule R N}
    {𝒬 : I → Submodule R P} {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hg : IsEvenLinear 𝒩 𝒬 g) (hf : IsEvenLinear ℳ 𝒩 f) : IsEvenLinear ℳ 𝒬 (g.comp f) :=
  fun _ _ hx ↦ hg (hf hx)

/-- Every nonnegative power `f ^ n : Module.End R M` of an even endomorphism is even. -/
theorem IsEvenLinear.iterate {ℳ : I → Submodule R M} {f : Module.End R M}
    (hf : IsEvenLinear ℳ ℳ f) (n : ℕ) : IsEvenLinear ℳ ℳ (f ^ n) := by
  induction n with
  | zero => exact isEvenLinear_id ℳ
  | succ k ih =>
    rw [pow_succ, Module.End.mul_eq_comp]
    exact IsEvenLinear.comp ih hf

/-- A linear equivalence `e : M ≃ₗ[R] N` is an even linear equivalence if both `e` and `e.symm`
are even. -/
def IsEvenLinearEquiv (ℳ : I → Submodule R M) (𝒩 : I → Submodule R N)
    (e : M ≃ₗ[R] N) : Prop :=
  IsEvenLinear ℳ 𝒩 e.toLinearMap ∧ IsEvenLinear 𝒩 ℳ e.symm.toLinearMap

/-- Definitional unfolding of `ColorAlgebra.IsEvenLinearEquiv`. -/
theorem isEvenLinearEquiv_def (ℳ : I → Submodule R M) (𝒩 : I → Submodule R N)
    (e : M ≃ₗ[R] N) :
    IsEvenLinearEquiv ℳ 𝒩 e =
      (IsEvenLinear ℳ 𝒩 e.toLinearMap ∧ IsEvenLinear 𝒩 ℳ e.symm.toLinearMap) :=
  rfl

/-- Componentwise characterization of `ColorAlgebra.IsEvenLinearEquiv`. -/
@[simp, grind =]
theorem isEvenLinearEquiv_iff {ℳ : I → Submodule R M} {𝒩 : I → Submodule R N}
    {e : M ≃ₗ[R] N} :
    IsEvenLinearEquiv ℳ 𝒩 e ↔
      IsEvenLinear ℳ 𝒩 e.toLinearMap ∧ IsEvenLinear 𝒩 ℳ e.symm.toLinearMap :=
  Iff.rfl

/-- Forward map of an even linear equivalence is even. -/
theorem IsEvenLinearEquiv.toIsEvenLinear {ℳ : I → Submodule R M} {𝒩 : I → Submodule R N}
    {e : M ≃ₗ[R] N} (he : IsEvenLinearEquiv ℳ 𝒩 e) : IsEvenLinear ℳ 𝒩 e.toLinearMap :=
  he.1

/-- Inverse map of an even linear equivalence is even. -/
theorem IsEvenLinearEquiv.symm_isEvenLinear {ℳ : I → Submodule R M} {𝒩 : I → Submodule R N}
    {e : M ≃ₗ[R] N} (he : IsEvenLinearEquiv ℳ 𝒩 e) :
    IsEvenLinear 𝒩 ℳ e.symm.toLinearMap :=
  he.2

/-- The identity linear equivalence is an even linear equivalence. -/
theorem isEvenLinearEquiv_refl (ℳ : I → Submodule R M) :
    IsEvenLinearEquiv ℳ ℳ (LinearEquiv.refl R M) :=
  ⟨isEvenLinear_id ℳ, isEvenLinear_id ℳ⟩

/-- Symmetry of `ColorAlgebra.IsEvenLinearEquiv`. -/
theorem IsEvenLinearEquiv.symm {ℳ : I → Submodule R M} {𝒩 : I → Submodule R N}
    {e : M ≃ₗ[R] N} (he : IsEvenLinearEquiv ℳ 𝒩 e) : IsEvenLinearEquiv 𝒩 ℳ e.symm :=
  ⟨he.2, he.1⟩

/-- Transitivity of `ColorAlgebra.IsEvenLinearEquiv`. -/
theorem IsEvenLinearEquiv.trans {ℳ : I → Submodule R M} {𝒩 : I → Submodule R N}
    {𝒬 : I → Submodule R P} {e₁ : M ≃ₗ[R] N} {e₂ : N ≃ₗ[R] P}
    (h₂ : IsEvenLinearEquiv 𝒩 𝒬 e₂) (h₁ : IsEvenLinearEquiv ℳ 𝒩 e₁) :
    IsEvenLinearEquiv ℳ 𝒬 (e₁.trans e₂) :=
  ⟨h₂.1.comp h₁.1, h₁.2.comp h₂.2⟩

end EvenLinear

section EvenLinearTauCeti

variable {R Γ M N : Type*} [Semiring R] [AddMonoid Γ]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- An `R`-linear map is even if and only if it is homogeneous of degree `0` in the sense of
`LinearMap.IsHomogeneous`. -/
theorem isEvenLinear_iff_isHomogeneous_zero {ℳ : Γ → Submodule R M} {𝒩 : Γ → Submodule R N}
    {f : M →ₗ[R] N} :
    IsEvenLinear ℳ 𝒩 f ↔ LinearMap.IsHomogeneous f ℳ 𝒩 0 := by
  simp only [isEvenLinear_iff, LinearMap.isHomogeneous_def, add_zero]

end EvenLinearTauCeti

section EvenLinearSmul

variable {R I M N : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- A scalar multiple of an even linear map is even. -/
theorem IsEvenLinear.smul {ℳ : I → Submodule R M} {𝒩 : I → Submodule R N} {f : M →ₗ[R] N}
    (hf : IsEvenLinear ℳ 𝒩 f) (r : R) : IsEvenLinear ℳ 𝒩 (r • f) :=
  fun _ _ hx ↦ Submodule.smul_mem _ r (hf hx)

end EvenLinearSmul

section EvenLinearNeg

variable {R I M N : Type*} [Ring R]
  [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]

/-- The negation of an even linear map is even. -/
theorem IsEvenLinear.neg {ℳ : I → Submodule R M} {𝒩 : I → Submodule R N} {f : M →ₗ[R] N}
    (hf : IsEvenLinear ℳ 𝒩 f) : IsEvenLinear ℳ 𝒩 (-f) :=
  fun _ _ hx ↦ Submodule.neg_mem _ (hf hx)

/-- The difference of two even linear maps is even. -/
theorem IsEvenLinear.sub {ℳ : I → Submodule R M} {𝒩 : I → Submodule R N} {f g : M →ₗ[R] N}
    (hf : IsEvenLinear ℳ 𝒩 f) (hg : IsEvenLinear ℳ 𝒩 g) : IsEvenLinear ℳ 𝒩 (f - g) :=
  fun _ _ hx ↦ Submodule.sub_mem _ (hf hx) (hg hx)

end EvenLinearNeg

section HomogeneousMultilinear

variable {R Γ ι : Type*} {M : ι → Type*} {N : Type*}
  [Semiring R] [AddCommMonoid Γ] [Fintype ι]
  [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
  [AddCommMonoid N] [Module R N]

/-- A multilinear map `f : MultilinearMap R M N` is even if it is homogeneous of degree `0`. -/
def IsEvenMultilinear (ℳ : ∀ k, Γ → Submodule R (M k))
    (𝒩 : Γ → Submodule R N) (f : MultilinearMap (RingHom.id R) M N) : Prop :=
  MultilinearMap.IsHomogeneous f ℳ 𝒩 0

/-- Definitional unfolding of `ColorAlgebra.IsEvenMultilinear`. -/
theorem isEvenMultilinear_def (ℳ : ∀ k, Γ → Submodule R (M k))
    (𝒩 : Γ → Submodule R N) (f : MultilinearMap (RingHom.id R) M N) :
    IsEvenMultilinear ℳ 𝒩 f = MultilinearMap.IsHomogeneous f ℳ 𝒩 0 :=
  rfl

/-- Bridge identifying even multilinear maps with degree-`0` homogeneity in `TauCeti`. -/
theorem isEvenMultilinear_iff_isHomogeneous_zero {ℳ : ∀ k, Γ → Submodule R (M k)}
    {𝒩 : Γ → Submodule R N} {f : MultilinearMap (RingHom.id R) M N} :
    IsEvenMultilinear ℳ 𝒩 f ↔ MultilinearMap.IsHomogeneous f ℳ 𝒩 0 :=
  Iff.rfl

/-- Quantifier characterization of `ColorAlgebra.IsEvenMultilinear`. -/
@[simp, grind =]
theorem isEvenMultilinear_iff {ℳ : ∀ k, Γ → Submodule R (M k)}
    {𝒩 : Γ → Submodule R N} {f : MultilinearMap (RingHom.id R) M N} :
    IsEvenMultilinear ℳ 𝒩 f ↔
      ∀ (γ : ι → Γ) (x : ∀ k, M k),
        (∀ k, x k ∈ ℳ k (γ k)) → f x ∈ 𝒩 (∑ k, γ k) := by
  simp only [IsEvenMultilinear, MultilinearMap.isHomogeneous_def, add_zero]

/-- Apply an even multilinear map to homogeneous inputs. -/
theorem IsEvenMultilinear.map_mem {ℳ : ∀ k, Γ → Submodule R (M k)}
    {𝒩 : Γ → Submodule R N} {f : MultilinearMap (RingHom.id R) M N}
    (hf : IsEvenMultilinear ℳ 𝒩 f) {γ : ι → Γ} {x : ∀ k, M k}
    (hx : ∀ k, x k ∈ ℳ k (γ k)) : f x ∈ 𝒩 (∑ k, γ k) :=
  isEvenMultilinear_iff.mp hf γ x hx

/-- The zero multilinear map is even. -/
theorem isEvenMultilinear_zero (ℳ : ∀ k, Γ → Submodule R (M k))
    (𝒩 : Γ → Submodule R N) :
    IsEvenMultilinear ℳ 𝒩 (0 : MultilinearMap (RingHom.id R) M N) :=
  MultilinearMap.isHomogeneous_zero ℳ 𝒩 0

/-- The sum of two even multilinear maps is even. -/
theorem IsEvenMultilinear.add {ℳ : ∀ k, Γ → Submodule R (M k)}
    {𝒩 : Γ → Submodule R N} {f g : MultilinearMap (RingHom.id R) M N}
    (hf : IsEvenMultilinear ℳ 𝒩 f) (hg : IsEvenMultilinear ℳ 𝒩 g) :
    IsEvenMultilinear ℳ 𝒩 (f + g) :=
  MultilinearMap.IsHomogeneous.add hf hg

end HomogeneousMultilinear

section HomogeneousMultilinearSmul

variable {R Γ ι : Type*} {M : ι → Type*} {N : Type*}
  [CommSemiring R] [AddCommMonoid Γ] [Fintype ι]
  [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
  [AddCommMonoid N] [Module R N]

/-- A scalar multiple of an even multilinear map is even. -/
theorem IsEvenMultilinear.smul {ℳ : ∀ k, Γ → Submodule R (M k)}
    {𝒩 : Γ → Submodule R N} {f : MultilinearMap (RingHom.id R) M N}
    (hf : IsEvenMultilinear ℳ 𝒩 f) (r : R) : IsEvenMultilinear ℳ 𝒩 (r • f) :=
  MultilinearMap.IsHomogeneous.smul hf r

end HomogeneousMultilinearSmul

section HomogeneousMultilinearNeg

variable {R Γ ι : Type*} {M : ι → Type*} {N : Type*}
  [Ring R] [AddCommMonoid Γ] [Fintype ι]
  [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
  [AddCommGroup N] [Module R N]

/-- The negation of an even multilinear map is even. -/
theorem IsEvenMultilinear.neg {ℳ : ∀ k, Γ → Submodule R (M k)}
    {𝒩 : Γ → Submodule R N} {f : MultilinearMap (RingHom.id R) M N}
    (hf : IsEvenMultilinear ℳ 𝒩 f) : IsEvenMultilinear ℳ 𝒩 (-f) :=
  MultilinearMap.IsHomogeneous.neg hf

/-- The difference of two even multilinear maps is even. -/
theorem IsEvenMultilinear.sub {ℳ : ∀ k, Γ → Submodule R (M k)}
    {𝒩 : Γ → Submodule R N} {f g : MultilinearMap (RingHom.id R) M N}
    (hf : IsEvenMultilinear ℳ 𝒩 f) (hg : IsEvenMultilinear ℳ 𝒩 g) :
    IsEvenMultilinear ℳ 𝒩 (f - g) :=
  MultilinearMap.IsHomogeneous.sub hf hg

end HomogeneousMultilinearNeg

section EvenBilinear

variable {R Γ M N P : Type*} [CommSemiring R] [AddCommMonoid Γ]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]

/-- A bilinear map `B : M →ₗ[R] N →ₗ[R] P` is even if `B x y ∈ 𝒬 (a + b)` for all `x ∈ ℳ a`
and `y ∈ 𝒩 b`. -/
def IsEvenBilinear (ℳ : Γ → Submodule R M) (𝒩 : Γ → Submodule R N) (𝒬 : Γ → Submodule R P)
    (B : M →ₗ[R] N →ₗ[R] P) : Prop :=
  ∀ ⦃a b : Γ⦄ ⦃x : M⦄ ⦃y : N⦄, x ∈ ℳ a → y ∈ 𝒩 b → B x y ∈ 𝒬 (a + b)

/-- Definitional unfolding of `ColorAlgebra.IsEvenBilinear`. -/
theorem isEvenBilinear_def (ℳ : Γ → Submodule R M) (𝒩 : Γ → Submodule R N)
    (𝒬 : Γ → Submodule R P) (B : M →ₗ[R] N →ₗ[R] P) :
    IsEvenBilinear ℳ 𝒩 𝒬 B =
      (∀ ⦃a b : Γ⦄ ⦃x : M⦄ ⦃y : N⦄, x ∈ ℳ a → y ∈ 𝒩 b → B x y ∈ 𝒬 (a + b)) :=
  rfl

/-- Quantifier characterization of `ColorAlgebra.IsEvenBilinear`. -/
@[simp, grind =]
theorem isEvenBilinear_iff {ℳ : Γ → Submodule R M} {𝒩 : Γ → Submodule R N}
    {𝒬 : Γ → Submodule R P} {B : M →ₗ[R] N →ₗ[R] P} :
    IsEvenBilinear ℳ 𝒩 𝒬 B ↔
      ∀ (a b : Γ) (x : M) (y : N), x ∈ ℳ a → y ∈ 𝒩 b → B x y ∈ 𝒬 (a + b) :=
  ⟨fun h _ _ _ _ hx hy ↦ h hx hy, fun h _ _ _ _ hx hy ↦ h _ _ _ _ hx hy⟩

/-- Apply an even bilinear map to homogeneous elements. -/
theorem IsEvenBilinear.map_mem {ℳ : Γ → Submodule R M} {𝒩 : Γ → Submodule R N}
    {𝒬 : Γ → Submodule R P} {B : M →ₗ[R] N →ₗ[R] P} (hB : IsEvenBilinear ℳ 𝒩 𝒬 B)
    {a b : Γ} {x : M} {y : N} (hx : x ∈ ℳ a) (hy : y ∈ 𝒩 b) : B x y ∈ 𝒬 (a + b) :=
  hB hx hy

/-- The zero bilinear map is even. -/
theorem isEvenBilinear_zero (ℳ : Γ → Submodule R M) (𝒩 : Γ → Submodule R N)
    (𝒬 : Γ → Submodule R P) :
    IsEvenBilinear ℳ 𝒩 𝒬 (0 : M →ₗ[R] N →ₗ[R] P) :=
  fun _ _ _ _ _ _ ↦ Submodule.zero_mem _

/-- The sum of two even bilinear maps is even. -/
theorem IsEvenBilinear.add {ℳ : Γ → Submodule R M} {𝒩 : Γ → Submodule R N}
    {𝒬 : Γ → Submodule R P} {B₁ B₂ : M →ₗ[R] N →ₗ[R] P}
    (h₁ : IsEvenBilinear ℳ 𝒩 𝒬 B₁) (h₂ : IsEvenBilinear ℳ 𝒩 𝒬 B₂) :
    IsEvenBilinear ℳ 𝒩 𝒬 (B₁ + B₂) :=
  fun _ _ _ _ hx hy ↦ Submodule.add_mem _ (h₁ hx hy) (h₂ hx hy)

/-- A scalar multiple of an even bilinear map is even. -/
theorem IsEvenBilinear.smul {ℳ : Γ → Submodule R M} {𝒩 : Γ → Submodule R N}
    {𝒬 : Γ → Submodule R P} {B : M →ₗ[R] N →ₗ[R] P}
    (hB : IsEvenBilinear ℳ 𝒩 𝒬 B) (r : R) : IsEvenBilinear ℳ 𝒩 𝒬 (r • B) :=
  fun _ _ _ _ hx hy ↦ Submodule.smul_mem _ r (hB hx hy)

/-- Flipping the arguments of an even bilinear map yields an even bilinear map with swapped domain
gradings. -/
theorem IsEvenBilinear.flip {ℳ : Γ → Submodule R M} {𝒩 : Γ → Submodule R N}
    {𝒬 : Γ → Submodule R P} {B : M →ₗ[R] N →ₗ[R] P} (hB : IsEvenBilinear ℳ 𝒩 𝒬 B) :
    IsEvenBilinear 𝒩 ℳ 𝒬 B.flip := fun _ _ _ _ hy hx ↦ by
  rw [LinearMap.flip_apply, add_comm]
  exact hB hx hy

end EvenBilinear

section EvenBilinearBridge

/-- Equivalence identifying `IsEvenBilinear` with `IsEvenMultilinear` on a `Bool`-indexed
family of `R`-modules. -/
theorem isEvenBilinear_iff_isEvenMultilinear {R Γ : Type*} {M : Bool → Type*} {P : Type*}
    [CommSemiring R] [AddCommMonoid Γ]
    [∀ b, AddCommMonoid (M b)] [∀ b, Module R (M b)]
    [AddCommMonoid P] [Module R P]
    {ℳ : ∀ b : Bool, Γ → Submodule R (M b)} {𝒬 : Γ → Submodule R P}
    {B : M false →ₗ[R] M true →ₗ[R] P} :
    IsEvenBilinear (ℳ false) (ℳ true) 𝒬 B ↔
      IsEvenMultilinear ℳ 𝒬
        { toFun := fun f ↦ B (f false) (f true)
          map_update_add' := fun f k x₁ x₂ ↦ by cases k <;> simp
          map_update_smul' := fun f k r x ↦ by cases k <;> simp } := by
  rw [isEvenBilinear_iff, isEvenMultilinear_iff]
  constructor
  · intro h γ f hf
    have hsum : ∑ b : Bool, γ b = γ false + γ true := by simp [add_comm]
    rw [hsum]
    exact h (γ false) (γ true) (f false) (f true) (hf false) (hf true)
  · intro h a b x y hx hy
    let γ : Bool → Γ := Bool.rec a b
    let f : (k : Bool) → M k := fun k ↦ match k with | false => x | true => y
    have hsum : ∑ k : Bool, γ k = a + b := by simp [γ, add_comm]
    have hmem : ∀ k : Bool, f k ∈ ℳ k (γ k) := by
      intro k; cases k <;> assumption
    simpa only [hsum, MultilinearMap.coe_mk, f] using h γ f hmem

end EvenBilinearBridge

section EvenBilinearNeg

variable {R Γ M N P : Type*} [CommRing R] [AddCommMonoid Γ]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- The negation of an even bilinear map is even. -/
theorem IsEvenBilinear.neg {ℳ : Γ → Submodule R M} {𝒩 : Γ → Submodule R N}
    {𝒬 : Γ → Submodule R P} {B : M →ₗ[R] N →ₗ[R] P} (hB : IsEvenBilinear ℳ 𝒩 𝒬 B) :
    IsEvenBilinear ℳ 𝒩 𝒬 (-B) :=
  fun _ _ _ _ hx hy ↦ Submodule.neg_mem _ (hB hx hy)

/-- The difference of two even bilinear maps is even. -/
theorem IsEvenBilinear.sub {ℳ : Γ → Submodule R M} {𝒩 : Γ → Submodule R N}
    {𝒬 : Γ → Submodule R P} {B₁ B₂ : M →ₗ[R] N →ₗ[R] P}
    (h₁ : IsEvenBilinear ℳ 𝒩 𝒬 B₁) (h₂ : IsEvenBilinear ℳ 𝒩 𝒬 B₂) :
    IsEvenBilinear ℳ 𝒩 𝒬 (B₁ - B₂) :=
  fun _ _ _ _ hx hy ↦ Submodule.sub_mem _ (h₁ hx hy) (h₂ hx hy)

end EvenBilinearNeg

section EvenTrilinear

variable {R Γ M₁ M₂ M₃ P : Type*} [CommSemiring R] [AddCommMonoid Γ]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid P] [Module R P]

/-- A trilinear map `T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P` is even if `T x y z ∈ 𝒬 (a + b + c)` for
all `x ∈ ℳ₁ a`, `y ∈ ℳ₂ b`, and `z ∈ ℳ₃ c`. -/
def IsEvenTrilinear (ℳ₁ : Γ → Submodule R M₁) (ℳ₂ : Γ → Submodule R M₂)
    (ℳ₃ : Γ → Submodule R M₃) (𝒬 : Γ → Submodule R P)
    (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P) : Prop :=
  ∀ ⦃a b c : Γ⦄ ⦃x : M₁⦄ ⦃y : M₂⦄ ⦃z : M₃⦄,
    x ∈ ℳ₁ a → y ∈ ℳ₂ b → z ∈ ℳ₃ c → T x y z ∈ 𝒬 (a + b + c)

/-- Definitional unfolding of `ColorAlgebra.IsEvenTrilinear`. -/
theorem isEvenTrilinear_def (ℳ₁ : Γ → Submodule R M₁) (ℳ₂ : Γ → Submodule R M₂)
    (ℳ₃ : Γ → Submodule R M₃) (𝒬 : Γ → Submodule R P)
    (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P) :
    IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 T =
      (∀ ⦃a b c : Γ⦄ ⦃x : M₁⦄ ⦃y : M₂⦄ ⦃z : M₃⦄,
        x ∈ ℳ₁ a → y ∈ ℳ₂ b → z ∈ ℳ₃ c → T x y z ∈ 𝒬 (a + b + c)) :=
  rfl

/-- Quantifier characterization of `ColorAlgebra.IsEvenTrilinear`. -/
@[simp, grind =]
theorem isEvenTrilinear_iff {ℳ₁ : Γ → Submodule R M₁} {ℳ₂ : Γ → Submodule R M₂}
    {ℳ₃ : Γ → Submodule R M₃} {𝒬 : Γ → Submodule R P}
    {T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P} :
    IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 T ↔
      ∀ (a b c : Γ) (x : M₁) (y : M₂) (z : M₃),
        x ∈ ℳ₁ a → y ∈ ℳ₂ b → z ∈ ℳ₃ c → T x y z ∈ 𝒬 (a + b + c) :=
  ⟨fun h _ _ _ _ _ _ hx hy hz ↦ h hx hy hz, fun h _ _ _ _ _ _ hx hy hz ↦ h _ _ _ _ _ _ hx hy hz⟩

/-- Apply an even trilinear map to homogeneous elements. -/
theorem IsEvenTrilinear.map_mem {ℳ₁ : Γ → Submodule R M₁} {ℳ₂ : Γ → Submodule R M₂}
    {ℳ₃ : Γ → Submodule R M₃} {𝒬 : Γ → Submodule R P}
    {T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P} (hT : IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 T)
    {a b c : Γ} {x : M₁} {y : M₂} {z : M₃} (hx : x ∈ ℳ₁ a) (hy : y ∈ ℳ₂ b) (hz : z ∈ ℳ₃ c) :
    T x y z ∈ 𝒬 (a + b + c) :=
  hT hx hy hz

/-- The zero trilinear map is even. -/
theorem isEvenTrilinear_zero (ℳ₁ : Γ → Submodule R M₁) (ℳ₂ : Γ → Submodule R M₂)
    (ℳ₃ : Γ → Submodule R M₃) (𝒬 : Γ → Submodule R P) :
    IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 (0 : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P) :=
  fun _ _ _ _ _ _ _ _ _ ↦ Submodule.zero_mem _

/-- The sum of two even trilinear maps is even. -/
theorem IsEvenTrilinear.add {ℳ₁ : Γ → Submodule R M₁} {ℳ₂ : Γ → Submodule R M₂}
    {ℳ₃ : Γ → Submodule R M₃} {𝒬 : Γ → Submodule R P}
    {T₁ T₂ : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P}
    (h₁ : IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 T₁) (h₂ : IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 T₂) :
    IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 (T₁ + T₂) :=
  fun _ _ _ _ _ _ hx hy hz ↦ Submodule.add_mem _ (h₁ hx hy hz) (h₂ hx hy hz)

/-- A scalar multiple of an even trilinear map is even. -/
theorem IsEvenTrilinear.smul {ℳ₁ : Γ → Submodule R M₁} {ℳ₂ : Γ → Submodule R M₂}
    {ℳ₃ : Γ → Submodule R M₃} {𝒬 : Γ → Submodule R P}
    {T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P}
    (hT : IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 T) (r : R) : IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 (r • T) :=
  fun _ _ _ _ _ _ hx hy hz ↦ Submodule.smul_mem _ r (hT hx hy hz)

end EvenTrilinear

section EvenTrilinearNeg

variable {R Γ M₁ M₂ M₃ P : Type*} [CommRing R] [AddCommMonoid Γ]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  [AddCommMonoid M₃] [Module R M₃] [AddCommGroup P] [Module R P]

/-- The negation of an even trilinear map is even. -/
theorem IsEvenTrilinear.neg {ℳ₁ : Γ → Submodule R M₁} {ℳ₂ : Γ → Submodule R M₂}
    {ℳ₃ : Γ → Submodule R M₃} {𝒬 : Γ → Submodule R P}
    {T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P} (hT : IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 T) :
    IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 (-T) :=
  fun _ _ _ _ _ _ hx hy hz ↦ Submodule.neg_mem _ (hT hx hy hz)

/-- The difference of two even trilinear maps is even. -/
theorem IsEvenTrilinear.sub {ℳ₁ : Γ → Submodule R M₁} {ℳ₂ : Γ → Submodule R M₂}
    {ℳ₃ : Γ → Submodule R M₃} {𝒬 : Γ → Submodule R P}
    {T₁ T₂ : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P}
    (h₁ : IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 T₁) (h₂ : IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 T₂) :
    IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 (T₁ - T₂) :=
  fun _ _ _ _ _ _ hx hy hz ↦ Submodule.sub_mem _ (h₁ hx hy hz) (h₂ hx hy hz)

end EvenTrilinearNeg

section EvenBilinearEnd

variable {R Γ g V : Type*} [CommSemiring R] [AddCommMonoid Γ]
  [AddCommMonoid g] [Module R g] [AddCommMonoid V] [Module R V]

/-- An endomorphism-valued bilinear map `ρ : g →ₗ[R] g →ₗ[R] (V →ₗ[R] V)` is even if
`ρ x y v ∈ 𝒱 (a + b + c)` for all `x ∈ 𝒢 a`, `y ∈ 𝒢 b`, and `v ∈ 𝒱 c`. -/
def IsEvenBilinearEnd (𝒢 : Γ → Submodule R g) (𝒱 : Γ → Submodule R V)
    (ρ : g →ₗ[R] g →ₗ[R] (V →ₗ[R] V)) : Prop :=
  ∀ ⦃a b c : Γ⦄ ⦃x y : g⦄ ⦃v : V⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → v ∈ 𝒱 c → ρ x y v ∈ 𝒱 (a + b + c)

/-- Definitional unfolding of `ColorAlgebra.IsEvenBilinearEnd`. -/
theorem isEvenBilinearEnd_def (𝒢 : Γ → Submodule R g) (𝒱 : Γ → Submodule R V)
    (ρ : g →ₗ[R] g →ₗ[R] (V →ₗ[R] V)) :
    IsEvenBilinearEnd 𝒢 𝒱 ρ =
      (∀ ⦃a b c : Γ⦄ ⦃x y : g⦄ ⦃v : V⦄,
        x ∈ 𝒢 a → y ∈ 𝒢 b → v ∈ 𝒱 c → ρ x y v ∈ 𝒱 (a + b + c)) :=
  rfl

/-- Quantifier characterization of `ColorAlgebra.IsEvenBilinearEnd`. -/
@[simp, grind =]
theorem isEvenBilinearEnd_iff {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
    {ρ : g →ₗ[R] g →ₗ[R] (V →ₗ[R] V)} :
    IsEvenBilinearEnd 𝒢 𝒱 ρ ↔
      ∀ (a b c : Γ) (x y : g) (v : V),
        x ∈ 𝒢 a → y ∈ 𝒢 b → v ∈ 𝒱 c → ρ x y v ∈ 𝒱 (a + b + c) :=
  ⟨fun h _ _ _ _ _ _ hx hy hv ↦ h hx hy hv, fun h _ _ _ _ _ _ hx hy hv ↦ h _ _ _ _ _ _ hx hy hv⟩

/-- Apply an even endomorphism-valued bilinear map to homogeneous elements. -/
theorem IsEvenBilinearEnd.map_mem {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
    {ρ : g →ₗ[R] g →ₗ[R] (V →ₗ[R] V)} (hρ : IsEvenBilinearEnd 𝒢 𝒱 ρ)
    {a b c : Γ} {x y : g} {v : V} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hv : v ∈ 𝒱 c) :
    ρ x y v ∈ 𝒱 (a + b + c) :=
  hρ hx hy hv

end EvenBilinearEnd

/-! ### 2. Projection intertwining, composition, surjectivity, inverses, and transport -/

section PieceRestriction

variable {R I M N P : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]
  {ℳ : I → Submodule R M} {𝒩 : I → Submodule R N} {𝒬 : I → Submodule R P}

/-- Restriction of an even linear map `f : M →ₗ[R] N` to the `i`-th homogeneous piece. -/
def IsEvenLinear.pieceMap {f : M →ₗ[R] N} (hf : IsEvenLinear ℳ 𝒩 f) (i : I) :
    ℳ i →ₗ[R] 𝒩 i :=
  (f.comp (ℳ i).subtype).codRestrict (𝒩 i) fun x ↦ hf x.property

/-- Pointwise coercion of `IsEvenLinear.pieceMap`. -/
@[simp, grind =]
theorem IsEvenLinear.pieceMap_apply {f : M →ₗ[R] N} (hf : IsEvenLinear ℳ 𝒩 f) (i : I)
    (x : ℳ i) :
    (hf.pieceMap i x : N) = f x :=
  rfl

/-- Piece restriction commutes with composition of even linear maps. -/
theorem IsEvenLinear.pieceMap_comp {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hg : IsEvenLinear 𝒩 𝒬 g) (hf : IsEvenLinear ℳ 𝒩 f) (i : I) :
    (hg.comp hf).pieceMap i = (hg.pieceMap i).comp (hf.pieceMap i) :=
  LinearMap.ext fun _ ↦ Subtype.ext rfl

end PieceRestriction

section SurjectivityAndInverses

variable {R I M N : Type*} [Semiring R] [DecidableEq I]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  {ℳ : I → Submodule R M} {𝒩 : I → Submodule R N}
  [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]

/-- An even linear map `f : M →ₗ[R] N` commutes with homogeneous component projection. -/
theorem IsEvenLinear.decompose_apply {f : M →ₗ[R] N} (hf : IsEvenLinear ℳ 𝒩 f)
    (i : I) (x : M) :
    (DirectSum.decompose 𝒩 (f x) i : N) = f (DirectSum.decompose ℳ x i : M) :=
  (DirectSum.map_decompose_shift ℳ 𝒩 f.toAddMonoidHom id Function.injective_id
    (fun _ _ hx ↦ hf hx) i x).symm

/-- Projection intertwining characterization of even linear maps. -/
theorem isEvenLinear_iff_decompose_apply {f : M →ₗ[R] N} :
    IsEvenLinear ℳ 𝒩 f ↔
      ∀ (i : I) (x : M),
        (DirectSum.decompose 𝒩 (f x) i : N) = f (DirectSum.decompose ℳ x i : M) := by
  refine ⟨fun hf ↦ hf.decompose_apply, fun h i x hx ↦ ?_⟩
  have hi := h i x
  rw [DirectSum.decompose_of_mem_same ℳ hx] at hi
  rw [← hi]
  exact (DirectSum.decompose 𝒩 (f x) i).property

/-- Componentwise injectivity characterization for an even linear map. -/
theorem IsEvenLinear.injective_iff_piece {f : M →ₗ[R] N} (hf : IsEvenLinear ℳ 𝒩 f) :
    Function.Injective f ↔ ∀ i : I, Function.Injective (hf.pieceMap i) := by
  refine ⟨fun hinj i x y hxy ↦ Subtype.ext (hinj ?_), fun hinj x y hxy ↦ ?_⟩
  · simpa only [pieceMap_apply] using congrArg Subtype.val hxy
  · apply (DirectSum.decompose ℳ).injective
    ext i
    exact congrArg Subtype.val <| hinj i <| Subtype.ext <| by
      simpa only [pieceMap_apply, ← hf.decompose_apply] using
        congrArg (fun u ↦ (DirectSum.decompose 𝒩 u i : N)) hxy

/-- Componentwise surjectivity characterization for an even linear map. -/
theorem IsEvenLinear.surjective_iff_piece {f : M →ₗ[R] N} (hf : IsEvenLinear ℳ 𝒩 f) :
    Function.Surjective f ↔ ∀ i : I, Function.Surjective (hf.pieceMap i) := by
  refine ⟨fun hsurj i y ↦ ?_, fun hsurj y ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hsurj y
    refine ⟨DirectSum.decompose ℳ x₀ i, Subtype.ext ?_⟩
    rw [pieceMap_apply, ← hf.decompose_apply, hx₀, DirectSum.decompose_of_mem_same 𝒩 y.property]
  · classical
    choose sec hsec using hsurj
    refine ⟨∑ i ∈ (DirectSum.decompose 𝒩 y).support, (sec i (DirectSum.decompose 𝒩 y i) : M),
      ?_⟩
    rw [map_sum]
    have hsum : ∑ i ∈ (DirectSum.decompose 𝒩 y).support,
        f (sec i (DirectSum.decompose 𝒩 y i) : M) =
        ∑ i ∈ (DirectSum.decompose 𝒩 y).support, (DirectSum.decompose 𝒩 y i : N) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact congrArg Subtype.val (hsec i (DirectSum.decompose 𝒩 y i))
    rw [hsum, DirectSum.sum_support_decompose 𝒩 y]

/-- Surjectivity of an even linear map is equivalent to `Submodule.map f (ℳ i) = 𝒩 i` for all
degrees `i`. -/
theorem IsEvenLinear.surjective_iff_map_eq {f : M →ₗ[R] N} (hf : IsEvenLinear ℳ 𝒩 f) :
    Function.Surjective f ↔ ∀ i : I, (ℳ i).map f = 𝒩 i := by
  rw [hf.surjective_iff_piece]
  refine forall_congr' fun i ↦ ?_
  constructor
  · intro h
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun _ hx ↦ hf hx) fun y hy ↦ ?_
    obtain ⟨x, hx⟩ := h ⟨y, hy⟩
    exact ⟨x, x.property, congrArg Subtype.val hx⟩
  · intro h y
    have hy : (y : N) ∈ (ℳ i).map f := by rw [h]; exact y.property
    obtain ⟨x, hx, hfx⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩

/-- A globally surjective even linear map between internally decomposed modules is surjective on
every homogeneous piece. -/
theorem IsEvenLinear.surjective_on_piece {f : M →ₗ[R] N} (hf : IsEvenLinear ℳ 𝒩 f)
    (hsurj : Function.Surjective f) :
    ∀ i : I, ∀ y ∈ 𝒩 i, ∃ x ∈ ℳ i, f x = y := by
  intro i y hy
  obtain ⟨x, hx⟩ := (hf.surjective_iff_piece.mp hsurj) i ⟨y, hy⟩
  exact ⟨x, x.property, congrArg Subtype.val hx⟩

/-- The inverse of an even linear equivalence between internally decomposed modules is even. -/
theorem IsEvenLinear.symm_of_linearEquiv {e : M ≃ₗ[R] N}
    (he : IsEvenLinear ℳ 𝒩 e.toLinearMap) :
    IsEvenLinear 𝒩 ℳ e.symm.toLinearMap := by
  intro i y hy
  obtain ⟨x, hx, hxy⟩ := he.surjective_on_piece e.surjective i y hy
  rw [LinearEquiv.coe_toLinearMap, ← hxy]
  change e.symm (e x) ∈ ℳ i
  rw [e.symm_apply_apply]
  exact hx

/-- Every integer power `(e ^ n).toLinearMap` of an even linear automorphism `e : M ≃ₗ[R] M` on
an internally decomposed module is even. -/
theorem IsEvenLinear.zpow_of_linearEquiv
    {e : M ≃ₗ[R] M} (he : IsEvenLinear ℳ ℳ e.toLinearMap) (n : ℤ) :
    IsEvenLinear ℳ ℳ (e ^ n).toLinearMap := by
  have hpow : ∀ (k : ℕ) (f : M ≃ₗ[R] M),
      IsEvenLinear ℳ ℳ f.toLinearMap → IsEvenLinear ℳ ℳ (f ^ k).toLinearMap := by
    intro k f hf
    induction k with
    | zero =>
      rw [pow_zero, LinearEquiv.one_eq_refl]
      exact isEvenLinear_id ℳ
    | succ m ih =>
      rw [pow_succ, LinearEquiv.mul_eq_trans]
      exact IsEvenLinear.comp ih hf
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow k e he
  | negSucc k =>
    have hinv : IsEvenLinear ℳ ℳ e⁻¹.toLinearMap := he.symm_of_linearEquiv
    rw [zpow_negSucc, ← inv_pow]
    exact hpow (k + 1) e⁻¹ hinv

/-- A linear equivalence between internally decomposed modules is an even linear equivalence iff
its forward map is even. -/
theorem isEvenLinearEquiv_iff_isEvenLinear {e : M ≃ₗ[R] N} :
    IsEvenLinearEquiv ℳ 𝒩 e ↔ IsEvenLinear ℳ 𝒩 e.toLinearMap :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm_of_linearEquiv⟩⟩

/-- A linear equivalence `e` is even iff `(ℳ i).map e.toLinearMap = 𝒩 i` for every `i`. -/
theorem isEvenLinear_linearEquiv_iff_map_eq {e : M ≃ₗ[R] N} :
    IsEvenLinear ℳ 𝒩 e.toLinearMap ↔ ∀ i : I, (ℳ i).map e.toLinearMap = 𝒩 i :=
  ⟨fun he ↦ he.surjective_iff_map_eq.mp e.surjective,
    fun h i _ hx ↦ h i ▸ Submodule.mem_map_of_mem hx⟩

/-- A linear equivalence `e` is even iff it restricts to a linear equivalence `ℳ i ≃ₗ[R] 𝒩 i` on
every homogeneous piece. -/
theorem isEvenLinear_linearEquiv_iff_pieceEquiv {e : M ≃ₗ[R] N} :
    IsEvenLinear ℳ 𝒩 e.toLinearMap ↔
      ∀ i : I, ∃ eᵢ : ℳ i ≃ₗ[R] 𝒩 i, ∀ x : ℳ i, (eᵢ x : N) = e x := by
  constructor
  · intro he i
    refine ⟨LinearEquiv.ofBijective (he.pieceMap i) ⟨?_, ?_⟩, fun _ ↦ rfl⟩
    · exact he.injective_iff_piece.mp e.injective i
    · exact he.surjective_iff_piece.mp e.surjective i
  · intro h i x hx
    obtain ⟨eᵢ, hei⟩ := h i
    have hmem := (eᵢ ⟨x, hx⟩).property
    change e x ∈ 𝒩 i
    rw [← hei ⟨x, hx⟩]
    exact hmem

/-- Four-way equivalence characterizing even linear equivalences between internally decomposed
modules. -/
theorem isEvenLinearEquiv_tfae (e : M ≃ₗ[R] N) :
    List.TFAE
      [IsEvenLinearEquiv ℳ 𝒩 e,
       IsEvenLinear ℳ 𝒩 e.toLinearMap,
       ∀ i : I, (ℳ i).map e.toLinearMap = 𝒩 i,
       ∀ i : I, ∃ eᵢ : ℳ i ≃ₗ[R] 𝒩 i, ∀ x : ℳ i, (eᵢ x : N) = e x] := by
  tfae_have 1 ↔ 2 := isEvenLinearEquiv_iff_isEvenLinear
  tfae_have 2 ↔ 3 := isEvenLinear_linearEquiv_iff_map_eq
  tfae_have 2 ↔ 4 := isEvenLinear_linearEquiv_iff_pieceEquiv
  tfae_finish

end SurjectivityAndInverses

section TransportGrading

variable {R I M N : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Transport of an internal `I`-grading `ℳ` along a linear equivalence `e : M ≃ₗ[R] N`. -/
def transportGrading (ℳ : I → Submodule R M) (e : M ≃ₗ[R] N) (i : I) : Submodule R N :=
  (ℳ i).map e.toLinearMap

/-- Definitional unfolding of `ColorAlgebra.transportGrading`. -/
theorem transportGrading_def (ℳ : I → Submodule R M) (e : M ≃ₗ[R] N) (i : I) :
    transportGrading ℳ e i = (ℳ i).map e.toLinearMap :=
  rfl

/-- Membership in `transportGrading ℳ e i` is membership of `e.symm y` in `ℳ i`. -/
@[simp, grind =]
theorem mem_transportGrading_iff (ℳ : I → Submodule R M) (e : M ≃ₗ[R] N) {i : I} {y : N} :
    y ∈ transportGrading ℳ e i ↔ e.symm y ∈ ℳ i := by
  simp only [transportGrading, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, e.symm_apply_apply],
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

/-- `e` is an even linear equivalence between `ℳ` and `transportGrading ℳ e`. -/
theorem isEvenLinearEquiv_transportGrading (ℳ : I → Submodule R M) (e : M ≃ₗ[R] N) :
    IsEvenLinearEquiv ℳ (transportGrading ℳ e) e :=
  ⟨fun _ _ hx ↦ Submodule.mem_map_of_mem hx,
    fun _ _ hy ↦ (mem_transportGrading_iff ℳ e).mp hy⟩

/-- Transporting an internal direct sum along `e : M ≃ₗ[R] N` yields an internal direct sum. -/
theorem isInternal_transportGrading [DecidableEq I]
    (ℳ : I → Submodule R M) [DirectSum.Decomposition ℳ] (e : M ≃ₗ[R] N) :
    DirectSum.IsInternal (transportGrading ℳ e) :=
  (DirectSum.Decomposition.isInternal ℳ).map_linearEquiv e

/-- Induced `DirectSum.Decomposition` on `transportGrading ℳ e`. -/
@[instance_reducible]
noncomputable def decompositionTransportGrading [DecidableEq I]
    (ℳ : I → Submodule R M) [DirectSum.Decomposition ℳ] (e : M ≃ₗ[R] N) :
    DirectSum.Decomposition (transportGrading ℳ e) :=
  (isInternal_transportGrading ℳ e).chooseDecomposition

/-- Component projection formula for the transported grading `transportGrading ℳ e`. -/
theorem decompose_transportGrading [DecidableEq I]
    (ℳ : I → Submodule R M) [DirectSum.Decomposition ℳ] (e : M ≃ₗ[R] N) (i : I) (y : N) :
    let _ := decompositionTransportGrading ℳ e
    (DirectSum.decompose (transportGrading ℳ e) y i : N) =
      e (DirectSum.decompose ℳ (e.symm y) i : M) := by
  let _ := decompositionTransportGrading ℳ e
  have hshift := DirectSum.map_decompose_shift ℳ (transportGrading ℳ e)
    e.toLinearMap.toAddMonoidHom id Function.injective_id
    (fun j x hx ↦ Submodule.mem_map_of_mem hx) i (e.symm y)
  simpa only [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, id_eq] using hshift.symm

end TransportGrading

section MultilinearComposition

variable {R Γ ι : Type*} {M M' : ι → Type*} {N Q : Type*}
  [Semiring R] [AddCommMonoid Γ] [Fintype ι]
  [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
  [∀ k, AddCommMonoid (M' k)] [∀ k, Module R (M' k)]
  [AddCommMonoid N] [Module R N] [AddCommMonoid Q] [Module R Q]

/-- Precomposing a degree-`d` homogeneous multilinear map with even linear maps preserves degree
`d`. -/
theorem isHomogeneous_compLinearMap_of_isEvenLinear {ℳ' : ∀ k, Γ → Submodule R (M' k)}
    {ℳ : ∀ k, Γ → Submodule R (M k)} {𝒩 : Γ → Submodule R N} {d : Γ}
    {f : MultilinearMap (RingHom.id R) M N} {g : ∀ k, M' k →ₗ[R] M k}
    (hf : MultilinearMap.IsHomogeneous f ℳ 𝒩 d) (hg : ∀ k, IsEvenLinear (ℳ' k) (ℳ k) (g k)) :
    MultilinearMap.IsHomogeneous (f.compLinearMap g) ℳ' 𝒩 d := by
  have hg' : ∀ k, LinearMap.IsHomogeneous (g k) (ℳ' k) (ℳ k) 0 :=
    fun k ↦ isEvenLinear_iff_isHomogeneous_zero.mp (hg k)
  simpa only [Finset.sum_const_zero, zero_add] using
    MultilinearMap.IsHomogeneous.compLinearMap hf hg'

/-- Precomposing an even multilinear map with even linear maps yields an even multilinear map. -/
theorem IsEvenMultilinear.compLinearMap {ℳ' : ∀ k, Γ → Submodule R (M' k)}
    {ℳ : ∀ k, Γ → Submodule R (M k)} {𝒩 : Γ → Submodule R N}
    {f : MultilinearMap (RingHom.id R) M N} {g : ∀ k, M' k →ₗ[R] M k}
    (hf : IsEvenMultilinear ℳ 𝒩 f) (hg : ∀ k, IsEvenLinear (ℳ' k) (ℳ k) (g k)) :
    IsEvenMultilinear ℳ' 𝒩 (f.compLinearMap g) :=
  isHomogeneous_compLinearMap_of_isEvenLinear hf hg

/-- Postcomposing a degree-`d` homogeneous multilinear map with an even linear map preserves
degree `d`. -/
theorem isHomogeneous_compMultilinearMap_of_isEvenLinear {ℳ : ∀ k, Γ → Submodule R (M k)}
    {𝒩 : Γ → Submodule R N} {𝒬 : Γ → Submodule R Q} {d : Γ}
    {f : MultilinearMap (RingHom.id R) M N} {h : N →ₗ[R] Q}
    (hh : IsEvenLinear 𝒩 𝒬 h) (hf : MultilinearMap.IsHomogeneous f ℳ 𝒩 d) :
    MultilinearMap.IsHomogeneous (h.compMultilinearMap f) ℳ 𝒬 d := by
  have hh' : LinearMap.IsHomogeneous h 𝒩 𝒬 0 :=
    isEvenLinear_iff_isHomogeneous_zero.mp hh
  simpa only [add_zero] using LinearMap.IsHomogeneous.compMultilinearMap hh' hf

/-- Postcomposing an even multilinear map with an even linear map yields an even multilinear map.
-/
theorem IsEvenLinear.compMultilinearMap {ℳ : ∀ k, Γ → Submodule R (M k)}
    {𝒩 : Γ → Submodule R N} {𝒬 : Γ → Submodule R Q}
    {f : MultilinearMap (RingHom.id R) M N} {h : N →ₗ[R] Q}
    (hh : IsEvenLinear 𝒩 𝒬 h) (hf : IsEvenMultilinear ℳ 𝒩 f) :
    IsEvenMultilinear ℳ 𝒬 (h.compMultilinearMap f) :=
  isHomogeneous_compMultilinearMap_of_isEvenLinear hh hf

end MultilinearComposition

/-! ### 3. Binary and finite internal direct-sum product gradings -/

section ProdGrading

variable {R I g V g' V' W : Type*} [Semiring R]
  [AddCommMonoid g] [Module R g] [AddCommMonoid V] [Module R V]
  [AddCommMonoid g'] [Module R g'] [AddCommMonoid V'] [Module R V']
  [AddCommMonoid W] [Module R W]

/-- Componentwise internal grading `i ↦ (𝒢 i).prod (𝒱 i)` on the Cartesian product `g × V`. -/
def prodGrading (𝒢 : I → Submodule R g) (𝒱 : I → Submodule R V) (i : I) :
    Submodule R (g × V) :=
  (𝒢 i).prod (𝒱 i)

/-- Definitional unfolding of `ColorAlgebra.prodGrading`. -/
theorem prodGrading_def (𝒢 : I → Submodule R g) (𝒱 : I → Submodule R V) (i : I) :
    prodGrading 𝒢 𝒱 i = (𝒢 i).prod (𝒱 i) :=
  rfl

/-- Membership of a pair `(x, v)` in `prodGrading 𝒢 𝒱 i` is componentwise membership. -/
@[simp, grind =]
theorem mem_prodGrading_iff {𝒢 : I → Submodule R g} {𝒱 : I → Submodule R V}
    {i : I} {x : g} {v : V} :
    (x, v) ∈ prodGrading 𝒢 𝒱 i ↔ x ∈ 𝒢 i ∧ v ∈ 𝒱 i :=
  Submodule.mem_prod

/-- Internal direct-sum decomposition on `g × V` induced by `DirectSum.Decomposition 𝒢` and
`DirectSum.Decomposition 𝒱`. -/
@[instance_reducible]
noncomputable instance decompositionProdGrading [DecidableEq I]
    (𝒢 : I → Submodule R g) (𝒱 : I → Submodule R V)
    [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱] :
    DirectSum.Decomposition (prodGrading 𝒢 𝒱) :=
  let inlPiece (i : I) : 𝒢 i →ₗ[R] prodGrading 𝒢 𝒱 i :=
    ((LinearMap.inl R g V).comp (𝒢 i).subtype).codRestrict (prodGrading 𝒢 𝒱 i)
      fun x ↦ ⟨x.property, (𝒱 i).zero_mem⟩
  let inrPiece (i : I) : 𝒱 i →ₗ[R] prodGrading 𝒢 𝒱 i :=
    ((LinearMap.inr R g V).comp (𝒱 i).subtype).codRestrict (prodGrading 𝒢 𝒱 i)
      fun v ↦ ⟨(𝒢 i).zero_mem, v.property⟩
  let decomp : g × V →ₗ[R] ⨁ i, prodGrading 𝒢 𝒱 i :=
    (DirectSum.lmap inlPiece).comp
        ((DirectSum.decomposeLinearEquiv 𝒢).toLinearMap.comp (LinearMap.fst R g V)) +
      (DirectSum.lmap inrPiece).comp
        ((DirectSum.decomposeLinearEquiv 𝒱).toLinearMap.comp (LinearMap.snd R g V))
  have hmem : ∀ (i : I) {x : g} {v : V} (hx : x ∈ 𝒢 i) (hv : v ∈ 𝒱 i),
      decomp (x, v) = DirectSum.lof R I (fun k ↦ prodGrading 𝒢 𝒱 k) i ⟨(x, v), hx, hv⟩ := by
    intro i x v hx hv
    simp only [decomp, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearEquiv.coe_toLinearMap]
    rw [DirectSum.decomposeLinearEquiv_apply_coe 𝒢 i ⟨x, hx⟩,
      DirectSum.decomposeLinearEquiv_apply_coe 𝒱 i ⟨v, hv⟩,
      DirectSum.lmap_lof, DirectSum.lmap_lof, ← map_add]
    refine congrArg (DirectSum.lof R I (fun k ↦ prodGrading 𝒢 𝒱 k) i) (Subtype.ext ?_)
    change (x, (0 : V)) + ((0 : g), v) = (x, v)
    simp
  DirectSum.Decomposition.ofLinearMap (prodGrading 𝒢 𝒱) decomp
    (by
      apply LinearMap.prod_ext
      · refine DirectSum.decompose_lhom_ext 𝒢 fun i ↦ LinearMap.ext fun x ↦ ?_
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.inl_apply,
          LinearMap.id_apply]
        rw [hmem i x.property (𝒱 i).zero_mem, DirectSum.coeLinearMap_lof]
      · refine DirectSum.decompose_lhom_ext 𝒱 fun i ↦ LinearMap.ext fun v ↦ ?_
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.inr_apply,
          LinearMap.id_apply]
        rw [hmem i (𝒢 i).zero_mem v.property, DirectSum.coeLinearMap_lof])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun p ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      exact hmem i p.property.1 p.property.2)

/-- First coordinate of the degree-`i` homogeneous component of `(x, v) : g × V`. -/
@[simp, grind =]
theorem decompose_prodGrading_fst [DecidableEq I]
    (𝒢 : I → Submodule R g) (𝒱 : I → Submodule R V)
    [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱]
    (x : g) (v : V) (i : I) :
    ((DirectSum.decompose (prodGrading 𝒢 𝒱) (x, v) i : g × V)).1 =
      (DirectSum.decompose 𝒢 x i : g) := by
  simpa using DirectSum.map_decompose_shift (prodGrading 𝒢 𝒱) 𝒢
    (LinearMap.fst R g V).toAddMonoidHom id Function.injective_id
    (fun _ _ h ↦ (mem_prodGrading_iff.mp h).1) i (x, v)

/-- Second coordinate of the degree-`i` homogeneous component of `(x, v) : g × V`. -/
@[simp, grind =]
theorem decompose_prodGrading_snd [DecidableEq I]
    (𝒢 : I → Submodule R g) (𝒱 : I → Submodule R V)
    [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱]
    (x : g) (v : V) (i : I) :
    ((DirectSum.decompose (prodGrading 𝒢 𝒱) (x, v) i : g × V)).2 =
      (DirectSum.decompose 𝒱 v i : V) := by
  simpa using DirectSum.map_decompose_shift (prodGrading 𝒢 𝒱) 𝒱
    (LinearMap.snd R g V).toAddMonoidHom id Function.injective_id
    (fun _ _ h ↦ (mem_prodGrading_iff.mp h).2) i (x, v)

/-- The first projection `LinearMap.fst R g V` is even for `prodGrading`. -/
theorem isEvenLinear_fst (𝒢 : I → Submodule R g) (𝒱 : I → Submodule R V) :
    IsEvenLinear (prodGrading 𝒢 𝒱) 𝒢 (LinearMap.fst R g V) :=
  fun _ _ h ↦ (mem_prodGrading_iff.mp h).1

/-- The second projection `LinearMap.snd R g V` is even for `prodGrading`. -/
theorem isEvenLinear_snd (𝒢 : I → Submodule R g) (𝒱 : I → Submodule R V) :
    IsEvenLinear (prodGrading 𝒢 𝒱) 𝒱 (LinearMap.snd R g V) :=
  fun _ _ h ↦ (mem_prodGrading_iff.mp h).2

/-- The first inclusion `LinearMap.inl R g V` is even for `prodGrading`. -/
theorem isEvenLinear_inl (𝒢 : I → Submodule R g) (𝒱 : I → Submodule R V) :
    IsEvenLinear 𝒢 (prodGrading 𝒢 𝒱) (LinearMap.inl R g V) :=
  fun _ _ hx ↦ ⟨hx, (𝒱 _).zero_mem⟩

/-- The second inclusion `LinearMap.inr R g V` is even for `prodGrading`. -/
theorem isEvenLinear_inr (𝒢 : I → Submodule R g) (𝒱 : I → Submodule R V) :
    IsEvenLinear 𝒱 (prodGrading 𝒢 𝒱) (LinearMap.inr R g V) :=
  fun _ _ hv ↦ ⟨(𝒢 _).zero_mem, hv⟩

/-- A paired map `f.prod h : W →ₗ[R] g × V` is even iff both `f` and `h` are even. -/
theorem isEvenLinear_prod_iff {𝒬 : I → Submodule R W} {𝒢 : I → Submodule R g}
    {𝒱 : I → Submodule R V} {f : W →ₗ[R] g} {h : W →ₗ[R] V} :
    IsEvenLinear 𝒬 (prodGrading 𝒢 𝒱) (f.prod h) ↔
      IsEvenLinear 𝒬 𝒢 f ∧ IsEvenLinear 𝒬 𝒱 h :=
  ⟨fun hfh ↦ ⟨fun _ _ hw ↦ (hfh hw).1, fun _ _ hw ↦ (hfh hw).2⟩,
    fun ⟨hf, hh⟩ _ _ hw ↦ ⟨hf hw, hh hw⟩⟩

/-- The product map `f.prodMap h` of two even linear maps is even for the product gradings. -/
theorem IsEvenLinear.prodMap {𝒢 : I → Submodule R g} {𝒢' : I → Submodule R g'}
    {𝒱 : I → Submodule R V} {𝒱' : I → Submodule R V'}
    {f : g →ₗ[R] g'} {h : V →ₗ[R] V'}
    (hf : IsEvenLinear 𝒢 𝒢' f) (hh : IsEvenLinear 𝒱 𝒱' h) :
    IsEvenLinear (prodGrading 𝒢 𝒱) (prodGrading 𝒢' 𝒱') (f.prodMap h) := by
  rintro i ⟨x, v⟩ ⟨hx, hv⟩
  exact ⟨hf hx, hh hv⟩

end ProdGrading

section PiGrading

variable {R I ι W : Type*} {M : ι → Type*} [Semiring R]
  [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
  [AddCommMonoid W] [Module R W]

/-- Finite product internal grading `i ↦ Submodule.pi Set.univ (fun k ↦ ℳ k i)` on `∀ k, M k`.
-/
def piGrading (ℳ : ∀ k, I → Submodule R (M k)) (i : I) : Submodule R (∀ k, M k) :=
  Submodule.pi Set.univ fun k ↦ ℳ k i

/-- Definitional unfolding of `ColorAlgebra.piGrading`. -/
theorem piGrading_def (ℳ : ∀ k, I → Submodule R (M k)) (i : I) :
    piGrading ℳ i = Submodule.pi Set.univ fun k ↦ ℳ k i :=
  rfl

/-- Membership in `piGrading ℳ i` is coordinatewise membership in `ℳ k i`. -/
@[simp, grind =]
theorem mem_piGrading_iff {ℳ : ∀ k, I → Submodule R (M k)} {i : I} {x : ∀ k, M k} :
    x ∈ piGrading ℳ i ↔ ∀ k : ι, x k ∈ ℳ k i := by
  simp [piGrading]

/-- Internal direct-sum decomposition on `∀ k, M k` induced by componentwise
`DirectSum.Decomposition (ℳ k)`. -/
@[instance_reducible]
noncomputable instance decompositionPiGrading [DecidableEq I] [Finite ι]
    (ℳ : ∀ k, I → Submodule R (M k)) [∀ k, DirectSum.Decomposition (ℳ k)] :
    DirectSum.Decomposition (piGrading ℳ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let singlePiece (k : ι) (i : I) : ℳ k i →ₗ[R] piGrading ℳ i :=
    ((LinearMap.single R M k).comp (ℳ k i).subtype).codRestrict (piGrading ℳ i) fun x ↦ by
      rw [mem_piGrading_iff]
      intro j
      by_cases hjk : j = k
      · subst hjk
        simpa only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.single_apply,
          Pi.single_eq_same] using x.property
      · simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.single_apply,
          Pi.single_eq_of_ne hjk]
        exact (ℳ j i).zero_mem
  let decomp : (∀ k, M k) →ₗ[R] ⨁ i, piGrading ℳ i :=
    ∑ k : ι, (DirectSum.lmap (singlePiece k)).comp
      ((DirectSum.decomposeLinearEquiv (ℳ k)).toLinearMap.comp (LinearMap.proj k))
  have hmem : ∀ (i : I) (x : ∀ k, M k) (hx : x ∈ piGrading ℳ i),
      decomp x = DirectSum.lof R I (fun j ↦ piGrading ℳ j) i ⟨x, hx⟩ := by
    intro i x hx
    have hxk : ∀ k, x k ∈ ℳ k i := mem_piGrading_iff.mp hx
    simp only [decomp, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearEquiv.coe_toLinearMap]
    have hterm : ∀ k : ι,
        DirectSum.lmap (singlePiece k) (DirectSum.decomposeLinearEquiv (ℳ k) (x k)) =
          DirectSum.lof R I (fun j ↦ piGrading ℳ j) i
            (singlePiece k i ⟨x k, hxk k⟩) := fun k ↦ by
      rw [DirectSum.decomposeLinearEquiv_apply_coe (ℳ k) i ⟨x k, hxk k⟩, DirectSum.lmap_lof]
    simp_rw [hterm, ← map_sum]
    refine congrArg (DirectSum.lof R I (fun j ↦ piGrading ℳ j) i) (Subtype.ext ?_)
    ext k
    simp [singlePiece]
  refine DirectSum.Decomposition.ofLinearMap (piGrading ℳ) decomp ?_ ?_
  · apply LinearMap.pi_ext'
    intro k
    refine DirectSum.decompose_lhom_ext (ℳ k) fun i ↦ LinearMap.ext fun y ↦ ?_
    have hsingle : LinearMap.single R M k (y : M k) ∈ piGrading ℳ i := by
      rw [mem_piGrading_iff]
      intro j
      by_cases hjk : j = k
      · subst hjk; simp [y.property]
      · simp [Pi.single_eq_of_ne hjk]
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.id_apply]
    rw [hmem i _ hsingle, DirectSum.coeLinearMap_lof]
  · refine DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun p ↦ ?_
    simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
    exact hmem i (p : ∀ k, M k) p.property

/-- Coordinate `k` of the degree-`i` homogeneous component of `x : ∀ k, M k` under `piGrading`. -/
@[simp, grind =]
theorem decompose_piGrading_apply [DecidableEq I] [Finite ι]
    (ℳ : ∀ k, I → Submodule R (M k)) [∀ k, DirectSum.Decomposition (ℳ k)]
    (x : ∀ k, M k) (i : I) (k : ι) :
    ((DirectSum.decompose (piGrading ℳ) x i : ∀ k, M k) k) =
      (DirectSum.decompose (ℳ k) (x k) i : M k) := by
  simpa using DirectSum.map_decompose_shift (piGrading ℳ) (ℳ k)
    (LinearMap.proj (R := R) (φ := M) k).toAddMonoidHom id Function.injective_id
    (fun _ _ h ↦ mem_piGrading_iff.mp h k) i x

/-- The coordinate projection `LinearMap.proj k` is even for `piGrading`. -/
theorem isEvenLinear_proj (ℳ : ∀ k, I → Submodule R (M k)) (k : ι) :
    IsEvenLinear (piGrading ℳ) (ℳ k) (LinearMap.proj k) :=
  fun _ _ hx ↦ mem_piGrading_iff.mp hx k

/-- The coordinate inclusion `LinearMap.single R M k` is even for `piGrading`. -/
theorem isEvenLinear_single [DecidableEq ι] (ℳ : ∀ k, I → Submodule R (M k)) (k : ι) :
    IsEvenLinear (ℳ k) (piGrading ℳ) (LinearMap.single R M k) := by
  intro i x hx
  rw [mem_piGrading_iff]
  intro j
  by_cases hjk : j = k
  · subst hjk; simpa using hx
  · simp [Pi.single_eq_of_ne hjk]

/-- A tuple map `LinearMap.pi f : W →ₗ[R] ∀ k, M k` is even iff every coordinate map `f k` is
even. -/
theorem isEvenLinear_pi_iff {𝒬 : I → Submodule R W} {ℳ : ∀ k, I → Submodule R (M k)}
    {f : ∀ k, W →ₗ[R] M k} :
    IsEvenLinear 𝒬 (piGrading ℳ) (LinearMap.pi f) ↔ ∀ k : ι, IsEvenLinear 𝒬 (ℳ k) (f k) :=
  ⟨fun hf k _ _ hw ↦ mem_piGrading_iff.mp (hf hw) k,
    fun hf _ _ hw ↦ mem_piGrading_iff.mpr fun k ↦ hf k hw⟩

end PiGrading

/-! ### 4. Concrete witness on `ℤ × ℤ` -/

section Witnesses

private def intAxisGrading (a : ℤ) : Submodule ℤ (ℤ × ℤ) :=
  if a = 0 then LinearMap.range (LinearMap.inl ℤ ℤ ℤ)
  else if a = 1 then LinearMap.range (LinearMap.inr ℤ ℤ ℤ)
  else ⊥

private lemma mem_intAxisGrading_zero {x : ℤ × ℤ} :
    x ∈ intAxisGrading 0 ↔ x.2 = 0 := by
  simp only [intAxisGrading, ↓reduceIte, LinearMap.mem_range, LinearMap.inl_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ by rw [← hk], fun h ↦ ⟨x.1, Prod.ext rfl h.symm⟩⟩

private lemma mem_intAxisGrading_one {x : ℤ × ℤ} :
    x ∈ intAxisGrading 1 ↔ x.1 = 0 := by
  simp only [intAxisGrading, one_ne_zero, ↓reduceIte, LinearMap.mem_range, LinearMap.inr_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ by rw [← hk], fun h ↦ ⟨x.2, Prod.ext h.symm rfl⟩⟩

@[instance_reducible]
private noncomputable def decompositionIntAxisGrading :
    DirectSum.Decomposition intAxisGrading :=
  let p0 : (ℤ × ℤ) →ₗ[ℤ] intAxisGrading 0 :=
    ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ)).codRestrict (intAxisGrading 0)
      fun _ ↦ mem_intAxisGrading_zero.mpr rfl
  let p1 : (ℤ × ℤ) →ₗ[ℤ] intAxisGrading 1 :=
    ((LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)).codRestrict (intAxisGrading 1)
      fun _ ↦ mem_intAxisGrading_one.mpr rfl
  let decomp : (ℤ × ℤ) →ₗ[ℤ] ⨁ a : ℤ, intAxisGrading a :=
    (DirectSum.lof ℤ ℤ (fun a ↦ intAxisGrading a) 0).comp p0 +
      (DirectSum.lof ℤ ℤ (fun a ↦ intAxisGrading a) 1).comp p1
  DirectSum.Decomposition.ofLinearMap intAxisGrading decomp
    (LinearMap.ext fun x ↦ by
      simp only [decomp, p0, p1, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.inl_apply,
        LinearMap.fst_apply, LinearMap.inr_apply, LinearMap.snd_apply, LinearMap.id_apply]
      ext <;> simp)
    (DirectSum.linearMap_ext ℤ fun a ↦ LinearMap.ext fun y ↦ by
      simp only [decomp, p0, p1, LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
        LinearMap.add_apply, LinearMap.id_apply]
      by_cases ha0 : a = 0
      · subst ha0
        have hy2 : (y : ℤ × ℤ).2 = 0 := mem_intAxisGrading_zero.mp y.property
        have h0 : ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ)).codRestrict
            (intAxisGrading 0) (fun _ ↦ mem_intAxisGrading_zero.mpr rfl) (y : ℤ × ℤ) = y :=
          Subtype.ext (Prod.ext rfl hy2.symm)
        have h1 : ((LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)).codRestrict
            (intAxisGrading 1) (fun _ ↦ mem_intAxisGrading_one.mpr rfl) (y : ℤ × ℤ) = 0 :=
          Subtype.ext (Prod.ext rfl hy2)
        rw [h0, h1, map_zero, add_zero]
      · by_cases ha1 : a = 1
        · subst ha1
          have hy1 : (y : ℤ × ℤ).1 = 0 := mem_intAxisGrading_one.mp y.property
          have h0 : ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ)).codRestrict
              (intAxisGrading 0) (fun _ ↦ mem_intAxisGrading_zero.mpr rfl) (y : ℤ × ℤ) = 0 :=
            Subtype.ext (Prod.ext hy1 rfl)
          have h1 : ((LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)).codRestrict
              (intAxisGrading 1) (fun _ ↦ mem_intAxisGrading_one.mpr rfl) (y : ℤ × ℤ) = y :=
            Subtype.ext (Prod.ext hy1.symm rfl)
          rw [h0, h1, map_zero, zero_add]
        · have hybot : intAxisGrading a = ⊥ := by simp [intAxisGrading, ha0, ha1]
          have hy0 : y = 0 := Subtype.ext (by
            have hy' : (y : ℤ × ℤ) ∈ intAxisGrading a := y.property
            change (y : ℤ × ℤ) ∈ (⊥ : Submodule ℤ (ℤ × ℤ)) at *
            rw [← hybot]
            exact hy')
          subst hy0
          simp)

/-- Positive and negative witnesses on `ℤ × ℤ` showing that `prodGrading` admits nonzero
homogeneous elements, non-homogeneous elements, and non-even linear maps. -/
theorem exists_prodGrading_witness_int :
    ∃ (𝒢 𝒱 : ℤ → Submodule ℤ (ℤ × ℤ)) (_ : DirectSum.Decomposition 𝒢)
      (_ : DirectSum.Decomposition 𝒱),
      (((1, 0), (1, 0)) ∈ prodGrading 𝒢 𝒱 0 ∧
        ((1, 0), (0, 1)) ∉ prodGrading 𝒢 𝒱 0) ∧
        (IsEvenLinear (prodGrading 𝒢 𝒱) (prodGrading 𝒢 𝒱)
            (LinearMap.id.prodMap (-LinearMap.id)) ∧
          ¬ IsEvenLinear (prodGrading 𝒢 𝒱) (prodGrading 𝒢 𝒱)
            ((LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap.prodMap LinearMap.id)) := by
  let _ : DirectSum.Decomposition intAxisGrading := decompositionIntAxisGrading
  refine ⟨intAxisGrading, intAxisGrading, decompositionIntAxisGrading,
    decompositionIntAxisGrading, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨mem_intAxisGrading_zero.mpr rfl, mem_intAxisGrading_zero.mpr rfl⟩
  · intro h
    have h01 := mem_intAxisGrading_zero.mp h.2
    exact one_ne_zero h01
  · exact IsEvenLinear.prodMap (isEvenLinear_id intAxisGrading) (isEvenLinear_id intAxisGrading).neg
  · intro heven
    have hmem : (((1 : ℤ), (0 : ℤ)), ((1 : ℤ), (0 : ℤ))) ∈
        prodGrading intAxisGrading intAxisGrading 0 :=
      ⟨mem_intAxisGrading_zero.mpr rfl, mem_intAxisGrading_zero.mpr rfl⟩
    have himg := heven hmem
    have hfst : ((0 : ℤ), (1 : ℤ)) ∈ intAxisGrading 0 := himg.1
    rw [mem_intAxisGrading_zero] at hfst
    exact one_ne_zero hfst

end Witnesses

end ColorAlgebra
