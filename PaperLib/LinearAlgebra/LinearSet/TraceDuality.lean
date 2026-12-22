module

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

import Mathlib.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.LinearAlgebra.Matrix.Dual.RowRank
import TauCeti.LinearAlgebra.SesquilinearForm.NumericalQuotient.Basic

/-!
# Polverino's Trace-Sesquilinear Duality for Linear Sets

This module develops Polverino's trace-sesquilinear duality for a field extension `E / F` and an
`E`-vector space `V` equipped with a `ρ`-sesquilinear form `B : V →ₛₗ[ρ] V →ₗ[E] E` (`ρ : E →+* E`
compatible with `ρF : F →+* F` via `algebraMap F E ∘ ρF = ρ ∘ algebraMap F E`).

Composing `B` with the field trace `Algebra.trace F E` produces the `ρF`-sesquilinear form
`LinearMap.traceComposeSesqForm F B hcompat : V →ₛₗ[ρF] V →ₗ[F] F` sending
`(u, v) ↦ Algebra.trace F E (B u v)` (generalizing Polverino's `σ'(u, v) = Tr_{q^n/q}(σ(u, v))`
for finite fields `𝔽_{q^n} / 𝔽_q`, without colliding with `TauCeti`'s star-algebra functional
`LinearMap.traceSesqForm`). We establish:

1. **Trace-composed sesquilinear form (`LinearMap.traceComposeSesqForm`)**:
   construction and `_def` / `@[simp, grind =]` evaluation API, specializing immediately to
   bilinear forms (`ρ = RingHom.id E`, `ρF = RingHom.id F`), `F`-algebra automorphisms
   `ρ : E ≃ₐ[F] E` (`ρF = RingHom.id F`), and finite-field Frobenius powers.
2. **Nondegeneracy and reflexivity transfer**:
   * `LinearMap.separatingLeft_traceComposeSesqForm`,
     `LinearMap.separatingRight_traceComposeSesqForm`,
     `LinearMap.nondegenerate_traceComposeSesqForm`: whenever `Algebra.trace F E ≠ 0`,
     left-separation transfers unconditionally from `B` to `traceComposeSesqForm F B hcompat`, and
     right-separation (hence nondegeneracy) transfers whenever `ρ` is surjective.
   * `LinearMap.isRefl_traceComposeSesqForm_of_isEpsilonHermitian`,
     `LinearMap.isSymm_traceComposeSesqForm`,
     `LinearMap.isRefl_traceComposeSesqForm_of_isSymm`,
     `LinearMap.isAlt_traceComposeSesqForm`,
     `LinearMap.isRefl_traceComposeSesqForm_of_isAlt`: whenever `B` is alternating, symmetric
     (with trace-commuting `(ρ, ρF)`), or satisfies `ρ (B u v) = algebraMap F E ε₀ * B v u` with
     `ε₀ ≠ 0` and `Algebra.trace F E (ρ x) = ρF (Algebra.trace F E x)`, the trace-composed form is
     reflexive (`LinearMap.IsRefl`).
3. **Orthogonal complement agreement, codimension, and double orthogonal**:
   Using Mathlib's canonical right orthogonal complement `Submodule.orthogonalBilin`, for every
   `E`-subspace `R : Submodule E V` we prove `R^τ = R^{τ'}`:
   `(R.restrictScalars F).orthogonalBilin (traceComposeSesqForm F B hcompat) =
     (R.orthogonalBilin B).restrictScalars F` (assuming `Algebra.trace F E ≠ 0` and surjective
   `ρ`), together with the left-orthogonal companion
   `orthogonalBilin_flip_traceComposeSesqForm_restrictScalars`.
   For finite-dimensional `V / E` and nondegenerate `B` with surjective `ρ, ρF`, we establish the
   `E`- and `F`-codimension formulas (`finrank_orthogonalBilin_add_finrank_eq`,
   `finrank_orthogonalBilin_traceComposeSesqForm_add_finrank_eq`), left-right double orthogonality
   (`orthogonalBilin_flip_orthogonalBilin_traceComposeSesqForm`), and reflexive involution
   (`orthogonalBilin_orthogonalBilin_traceComposeSesqForm`).
4. **Polverino's fundamental intersection dimension identity**:
   For every `E`-subspace `R : Submodule E V` and `F`-subspace `U : Submodule F V`, we prove both
   the subtraction-free `ℕ` identity (`finrank_inf_orthogonalBilin_traceComposeSesqForm_add`) and
   the signed `ℤ` identity (`finrank_inf_orthogonalBilin_traceComposeSesqForm_sub_int`):
   `dim_F (U^{τ'} ∩ R^τ) - dim_F (U ∩ R) = dim_E V · [E : F] - dim_F U - dim_E R · [E : F]`.
5. **Intermediate-field linearity preservation under trace duality**:
   For any intermediate field `K : IntermediateField F E` mapped bijectively onto itself by `ρ`
   (in particular automatically for `ρ = RingHom.id E`, or for any finite field `E`), an
   `F`-subspace `U` is closed under scalar multiplication by `K` if and only if its trace-dual
   `U.orthogonalBilin (traceComposeSesqForm F B hcompat)` is closed under `K`
   (`smul_mem_orthogonalBilin_traceComposeSesqForm_of_forall_smul_mem`,
   `forall_smul_mem_orthogonalBilin_traceComposeSesqForm_iff`,
   `forall_smul_mem_orthogonalBilin_traceComposeSesqForm_iff_of_finite`).
6. **Canonical dot-product specialization and nontrivial finite-field witnesses**:
   We provide `LinearMap.dotProductBilinForm` on `Fin r → E` (wrapping Mathlib's
   `dotProductBilin E E`) with `SeparatingLeft`, `SeparatingRight`, `Nondegenerate`, `IsSymm`, and
   `IsRefl`, together with concrete positive and negative `[Nontrivial]` witnesses on
   `Fin 2 → GaloisField 2 2` over `ZMod 2`.

## Main declarations

* `LinearMap.traceComposeSesqForm`: trace-composed `ρF`-sesquilinear form
  `(u, v) ↦ Algebra.trace F E (B u v)`.
* `LinearMap.separatingLeft_traceComposeSesqForm`,
  `LinearMap.separatingRight_traceComposeSesqForm`,
  `LinearMap.nondegenerate_traceComposeSesqForm`: nondegeneracy transfer under nonzero trace.
* `LinearMap.isRefl_traceComposeSesqForm_of_isEpsilonHermitian`,
  `LinearMap.isSymm_traceComposeSesqForm`,
  `LinearMap.isRefl_traceComposeSesqForm_of_isSymm`,
  `LinearMap.isAlt_traceComposeSesqForm`,
  `LinearMap.isRefl_traceComposeSesqForm_of_isAlt`: symmetry, alternation, and reflexivity
  transfer.
* `LinearMap.orthogonalBilin_traceComposeSesqForm_restrictScalars`,
  `LinearMap.orthogonalBilin_flip_traceComposeSesqForm_restrictScalars`: `R^{τ'} = R^τ` (and its
  flipped companion) for every `E`-subspace `R`.
* `LinearMap.finrank_orthogonalBilin_add_finrank_eq`,
  `LinearMap.finrank_orthogonalBilin_traceComposeSesqForm_add_finrank_eq`,
  `LinearMap.orthogonalBilin_flip_orthogonalBilin_traceComposeSesqForm`,
  `LinearMap.orthogonalBilin_orthogonalBilin_traceComposeSesqForm`: codimension and double
  orthogonal formulas.
* `LinearMap.finrank_inf_orthogonalBilin_traceComposeSesqForm_add`,
  `LinearMap.finrank_inf_orthogonalBilin_traceComposeSesqForm_sub_int`: Polverino's intersection
  dimension identity (`ℕ` and `ℤ` forms).
* `LinearMap.smul_mem_orthogonalBilin_traceComposeSesqForm_of_forall_smul_mem`,
  `LinearMap.forall_smul_mem_orthogonalBilin_traceComposeSesqForm_iff`,
  `LinearMap.forall_smul_mem_orthogonalBilin_traceComposeSesqForm_iff_of_finite`:
  intermediate-field linearity preservation under trace duality.
* `LinearMap.dotProductBilinForm`: canonical coordinate dot-product bilinear form on `Fin r → E`,
  plus positive and negative witnesses on `Fin 2 → GaloisField 2 2` over `ZMod 2`.

## References

* Damianos Iosifidis, *Solving Linear Tensor Equations*, arXiv:2109.08893 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace LinearMap

/-! ### Section 1: Trace-Composed Sesquilinear Form -/

section TraceComposeDef

variable (F : Type*) {E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  {ρ : E →+* E} {ρF : F →+* F}

/-- Given a field extension `E / F`, an `E`-vector space `V`, compatible endomorphisms
`ρ : E →+* E` and `ρF : F →+* F` satisfying `algebraMap F E (ρF c) = ρ (algebraMap F E c)`,
and a `ρ`-sesquilinear form `B : V →ₛₗ[ρ] V →ₗ[E] E`, the **trace-composed sesquilinear form**
`LinearMap.traceComposeSesqForm F B hcompat : V →ₛₗ[ρF] V →ₗ[F] F` is the `ρF`-sesquilinear form
sending `(u, v) ↦ Algebra.trace F E (B u v)`. -/
noncomputable def traceComposeSesqForm (B : V →ₛₗ[ρ] V →ₗ[E] E)
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c)) :
    V →ₛₗ[ρF] V →ₗ[F] F :=
  mk₂'ₛₗ ρF (RingHom.id F)
    (fun u v ↦ Algebra.trace F E (B u v))
    (fun u₁ u₂ v ↦ by simp only [map_add, LinearMap.add_apply])
    (fun c u v ↦ by
      rw [← algebraMap_smul E c u, map_smulₛₗ₂, smul_eq_mul, ← hcompat c, ← Algebra.smul_def,
        map_smul, smul_eq_mul])
    (fun u v₁ v₂ ↦ by simp only [map_add])
    (fun c u v ↦ by
      rw [RingHom.id_apply, ← algebraMap_smul E c v, map_smul, smul_eq_mul, ← Algebra.smul_def,
        map_smul, smul_eq_mul])

/-- Unfolding lemma for `LinearMap.traceComposeSesqForm`. -/
theorem traceComposeSesqForm_def (B : V →ₛₗ[ρ] V →ₗ[E] E)
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c)) :
    traceComposeSesqForm F B hcompat =
      mk₂'ₛₗ ρF (RingHom.id F)
        (fun u v ↦ Algebra.trace F E (B u v))
        (fun u₁ u₂ v ↦ by simp only [map_add, LinearMap.add_apply])
        (fun c u v ↦ by
          rw [← algebraMap_smul E c u, map_smulₛₗ₂, smul_eq_mul, ← hcompat c, ← Algebra.smul_def,
            map_smul, smul_eq_mul])
        (fun u v₁ v₂ ↦ by simp only [map_add])
        (fun c u v ↦ by
          rw [RingHom.id_apply, ← algebraMap_smul E c v, map_smul, smul_eq_mul, ← Algebra.smul_def,
            map_smul, smul_eq_mul]) :=
  rfl

/-- Pointwise evaluation formula for `LinearMap.traceComposeSesqForm`. -/
@[simp, grind =]
theorem traceComposeSesqForm_apply (B : V →ₛₗ[ρ] V →ₗ[E] E)
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c)) (u v : V) :
    traceComposeSesqForm F B hcompat u v = Algebra.trace F E (B u v) :=
  rfl

end TraceComposeDef

/-! ### Section 2: Nondegeneracy and Reflexivity Transfer -/

section NondegenerateAndReflexive

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  {ρ : E →+* E} {ρF : F →+* F}

private lemma eq_zero_of_forall_trace_mul_eq_zero (htr : Algebra.trace F E ≠ 0) {a : E}
    (ha : ∀ c : E, Algebra.trace F E (c * a) = 0) : a = 0 := by
  by_contra ha0
  obtain ⟨t, ht⟩ : ∃ t : E, Algebra.trace F E t ≠ 0 := by
    by_contra! h0
    exact htr (LinearMap.ext h0)
  have h0 := ha (t * a⁻¹)
  rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one] at h0
  exact ht h0

/-- **Left-separation transfer**: if `Algebra.trace F E ≠ 0` and `B` is left-separating, then
`traceComposeSesqForm F B hcompat` is left-separating. -/
theorem separatingLeft_traceComposeSesqForm {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (htr : Algebra.trace F E ≠ 0) (hB : B.SeparatingLeft) :
    (traceComposeSesqForm F B hcompat).SeparatingLeft := by
  intro u hu
  refine hB u fun v ↦ eq_zero_of_forall_trace_mul_eq_zero htr fun c ↦ ?_
  have hcv := hu (c • v)
  rw [traceComposeSesqForm_apply, map_smul, smul_eq_mul] at hcv
  exact hcv

/-- **Right-separation transfer**: if `Algebra.trace F E ≠ 0`, `ρ` is surjective, and `B` is
right-separating, then `traceComposeSesqForm F B hcompat` is right-separating. -/
theorem separatingRight_traceComposeSesqForm {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (htr : Algebra.trace F E ≠ 0) (hρ : Function.Surjective ρ) (hB : B.SeparatingRight) :
    (traceComposeSesqForm F B hcompat).SeparatingRight := by
  intro v hv
  refine hB v fun u ↦ eq_zero_of_forall_trace_mul_eq_zero htr fun c ↦ ?_
  obtain ⟨d, rfl⟩ := hρ c
  have hdu := hv (d • u)
  rw [traceComposeSesqForm_apply, map_smulₛₗ₂, smul_eq_mul] at hdu
  exact hdu

/-- **Nondegeneracy transfer**: if `Algebra.trace F E ≠ 0`, `ρ` is surjective, and `B` is
nondegenerate, then `traceComposeSesqForm F B hcompat` is nondegenerate. -/
theorem nondegenerate_traceComposeSesqForm {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (htr : Algebra.trace F E ≠ 0) (hρ : Function.Surjective ρ) (hB : B.Nondegenerate) :
    (traceComposeSesqForm F B hcompat).Nondegenerate :=
  ⟨separatingLeft_traceComposeSesqForm hcompat htr hB.1,
    separatingRight_traceComposeSesqForm hcompat htr hρ hB.2⟩

/-- **Reflexivity transfer for `ε`-Hermitian forms**: if `B` satisfies
`∀ u v, ρ (B u v) = algebraMap F E ε₀ * B v u` for a nonzero base-field scalar `ε₀ : F` and
`Algebra.trace F E` commutes with `(ρ, ρF)`, then `traceComposeSesqForm F B hcompat` satisfies
`ρF (B' u v) = ε₀ * B' v u` and is therefore reflexive (`IsRefl`). -/
theorem isRefl_traceComposeSesqForm_of_isEpsilonHermitian {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (htrace : ∀ x : E, Algebra.trace F E (ρ x) = ρF (Algebra.trace F E x))
    {ε₀ : F} (hε₀ : ε₀ ≠ 0) (hB : ∀ u v : V, ρ (B u v) = algebraMap F E ε₀ * B v u) :
    (traceComposeSesqForm F B hcompat).IsRefl := by
  intro u v huv
  rw [traceComposeSesqForm_apply] at huv ⊢
  have hmul : ε₀ * Algebra.trace F E (B v u) = 0 := by
    calc ε₀ * Algebra.trace F E (B v u)
        = Algebra.trace F E (algebraMap F E ε₀ * B v u) := by
            rw [← Algebra.smul_def, map_smul, smul_eq_mul]
      _ = Algebra.trace F E (ρ (B u v)) := by rw [← hB u v]
      _ = ρF (Algebra.trace F E (B u v)) := htrace (B u v)
      _ = 0 := by rw [huv, map_zero]
  exact (mul_eq_zero.mp hmul).resolve_left hε₀

/-- **Symmetry transfer**: if `B` is `ρ`-symmetric (`B.IsSymm`) and `Algebra.trace F E` commutes
with `(ρ, ρF)`, then `traceComposeSesqForm F B hcompat` is `ρF`-symmetric (`IsSymm`). -/
theorem isSymm_traceComposeSesqForm {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (htrace : ∀ x : E, Algebra.trace F E (ρ x) = ρF (Algebra.trace F E x))
    (hB : B.IsSymm) :
    (traceComposeSesqForm F B hcompat).IsSymm where
  eq u v := by
    rw [traceComposeSesqForm_apply, traceComposeSesqForm_apply, ← htrace (B u v), hB.eq u v]

/-- **Reflexivity transfer for `ρ`-symmetric forms**: if `B.IsSymm` and `Algebra.trace F E`
commutes with `(ρ, ρF)`, then `traceComposeSesqForm F B hcompat` is reflexive. -/
theorem isRefl_traceComposeSesqForm_of_isSymm {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (htrace : ∀ x : E, Algebra.trace F E (ρ x) = ρF (Algebra.trace F E x))
    (hB : B.IsSymm) :
    (traceComposeSesqForm F B hcompat).IsRefl :=
  (isSymm_traceComposeSesqForm hcompat htrace hB).isRefl

/-- **Alternating transfer**: if `B` is alternating (`∀ u, B u u = 0`), then
`traceComposeSesqForm F B hcompat` is alternating. -/
theorem isAlt_traceComposeSesqForm {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (hB : B.IsAlt) :
    (traceComposeSesqForm F B hcompat).IsAlt := fun u ↦ by
  rw [traceComposeSesqForm_apply, hB u, map_zero]

/-- **Reflexivity transfer for alternating forms**: if `B.IsAlt`, then
`traceComposeSesqForm F B hcompat` is reflexive. -/
theorem isRefl_traceComposeSesqForm_of_isAlt {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (hB : B.IsAlt) :
    (traceComposeSesqForm F B hcompat).IsRefl :=
  (isAlt_traceComposeSesqForm hcompat hB).isRefl

end NondegenerateAndReflexive

/-! ### Section 3: Orthogonal Complement Agreement and Dimension Formulas -/

section OrthogonalAndDimension

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  {ρ : E →+* E} {ρF : F →+* F}

/-- **Agreement of orthogonal complements on `E`-subspaces (`R^{τ'} = R^τ`)**: whenever
`Algebra.trace F E ≠ 0` and `ρ` is surjective, the right orthogonal complement of any `E`-subspace
`R : Submodule E V` with respect to `traceComposeSesqForm F B hcompat` coincides with
`(R.orthogonalBilin B).restrictScalars F`. -/
theorem orthogonalBilin_traceComposeSesqForm_restrictScalars {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (htr : Algebra.trace F E ≠ 0) (hρ : Function.Surjective ρ) (R : Submodule E V) :
    (R.restrictScalars F).orthogonalBilin (traceComposeSesqForm F B hcompat) =
      (R.orthogonalBilin B).restrictScalars F := by
  ext v
  simp only [Submodule.mem_orthogonalBilin, Submodule.restrictScalars_mem,
    traceComposeSesqForm_apply]
  refine ⟨fun hv u hu ↦ eq_zero_of_forall_trace_mul_eq_zero htr fun c ↦ ?_,
    fun hv u hu ↦ by rw [hv u hu, map_zero]⟩
  obtain ⟨d, rfl⟩ := hρ c
  have hdu := hv (d • u) (R.smul_mem d hu)
  rw [map_smulₛₗ₂, smul_eq_mul] at hdu
  exact hdu

/-- **Left orthogonal complement agreement on `E`-subspaces**: whenever `Algebra.trace F E ≠ 0`,
the left orthogonal complement `(R.restrictScalars F).orthogonalBilin (traceComposeSesqForm F B
hcompat).flip` of any `E`-subspace `R` coincides with `(R.orthogonalBilin B.flip).restrictScalars
F`. No surjectivity of `ρ` is needed here because `B` is `E`-linear in its second argument. -/
theorem orthogonalBilin_flip_traceComposeSesqForm_restrictScalars {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (htr : Algebra.trace F E ≠ 0) (R : Submodule E V) :
    (R.restrictScalars F).orthogonalBilin (traceComposeSesqForm F B hcompat).flip =
      (R.orthogonalBilin B.flip).restrictScalars F := by
  ext u
  simp only [Submodule.mem_orthogonalBilin, Submodule.restrictScalars_mem, LinearMap.flip_apply,
    traceComposeSesqForm_apply]
  refine ⟨fun hu v hv ↦ eq_zero_of_forall_trace_mul_eq_zero htr fun c ↦ ?_,
    fun hu v hv ↦ by rw [hu v hv, map_zero]⟩
  have hcv := hu (c • v) (R.smul_mem c hv)
  rw [map_smul, smul_eq_mul] at hcv
  exact hcv

private lemma finrank_restrictScalars_eq_mul (R : Submodule E V) :
    Module.finrank F (R.restrictScalars F) = Module.finrank E R * Module.finrank F E := by
  have h := Module.finrank_mul_finrank F E R
  rw [mul_comm] at h
  exact h.symm

private lemma finrank_leftNumericalQuotient_eq_right {K L M : Type*} [Field K]
    [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {σ : K →+* K} (hσ : Function.Bijective σ) (b : L →ₛₗ[σ] M →ₗ[K] K) :
    Module.finrank K (TauCeti.LeftNumericalQuotient b) =
      Module.finrank K (TauCeti.RightNumericalQuotient b) := by
  let e : K ≃+* K := RingEquiv.ofBijective σ hσ
  let eL := Module.finBasis K (TauCeti.LeftNumericalQuotient b)
  let eR := Module.finBasis K (TauCeti.RightNumericalQuotient b)
  let ψL : TauCeti.LeftNumericalQuotient b →ₗ[K]
      Fin (Module.finrank K (TauCeti.RightNumericalQuotient b)) → K :=
    { toFun := fun u j ↦ e.symm (TauCeti.numericalPairing b u (eR j))
      map_add' := fun u₁ u₂ ↦ funext fun j ↦ by simp
      map_smul' := fun c u ↦ funext fun j ↦ by
        simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply,
          RingHom.id_apply]
        have hsc : e.symm (σ c) = c := e.symm_apply_apply c
        rw [hsc] }
  have hψL_inj : Function.Injective ψL := (injective_iff_map_eq_zero ψL).mpr fun u hu ↦ by
    have hpair : TauCeti.numericalPairing b u = 0 := eR.ext fun j ↦ by
      have hj : e.symm (TauCeti.numericalPairing b u (eR j)) = 0 := congrFun hu j
      simpa using congrArg e hj
    exact TauCeti.numericalPairing_separatingLeft b u fun v ↦ LinearMap.congr_fun hpair v
  let ψR : TauCeti.RightNumericalQuotient b →ₗ[K]
      Fin (Module.finrank K (TauCeti.LeftNumericalQuotient b)) → K :=
    LinearMap.pi fun i ↦ TauCeti.numericalPairing b (eL i)
  have hψR_inj : Function.Injective ψR := (injective_iff_map_eq_zero ψR).mpr fun v hv ↦ by
    refine TauCeti.numericalPairing_separatingRight b v fun u ↦ ?_
    obtain ⟨c, rfl⟩ := eL.repr.symm.surjective u
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      LinearMap.map_sum₂]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : TauCeti.numericalPairing b (eL i) v = 0 := congrFun hv i
    simp [hi]
  exact le_antisymm (by simpa using LinearMap.finrank_le_finrank_of_injective hψL_inj)
    (by simpa using LinearMap.finrank_le_finrank_of_injective hψR_inj)

private lemma finrank_add_finrank_rightRadical_of_bijective {K L M : Type*} [Field K]
    [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {σ : K →+* K} (hσ : Function.Bijective σ) (b : L →ₛₗ[σ] M →ₗ[K] K) :
    Module.finrank K L + Module.finrank K (TauCeti.rightRadical b) =
      Module.finrank K M + Module.finrank K (TauCeti.leftRadical b) := by
  have hL := Submodule.finrank_quotient_add_finrank (TauCeti.leftRadical b)
  have hR := Submodule.finrank_quotient_add_finrank (TauCeti.rightRadical b)
  have hQ := finrank_leftNumericalQuotient_eq_right hσ b
  change Module.finrank K (TauCeti.LeftNumericalQuotient b) +
      Module.finrank K (TauCeti.leftRadical b) = Module.finrank K L at hL
  change Module.finrank K (TauCeti.RightNumericalQuotient b) +
      Module.finrank K (TauCeti.rightRadical b) = Module.finrank K M at hR
  omega

private lemma finrank_add_finrank_orthogonalBilin_of_bijective {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {σ : K →+* K} (hσ : Function.Bijective σ)
    {B : W →ₛₗ[σ] W →ₗ[K] K} (hB : B.Nondegenerate) (U : Submodule K W) :
    Module.finrank K (U.orthogonalBilin B) + Module.finrank K U = Module.finrank K W := by
  let BU : U →ₛₗ[σ] W →ₗ[K] K := B.comp U.subtype
  have hleft : TauCeti.leftRadical BU = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    exact Subtype.ext (hB.1 u.val fun v ↦ (TauCeti.mem_leftRadical_iff BU u).mp hu v)
  have hright : TauCeti.rightRadical BU = U.orthogonalBilin B := by
    ext v
    simp [BU]
  have hdim := finrank_add_finrank_rightRadical_of_bijective hσ BU
  rw [hleft, hright, finrank_bot, add_zero] at hdim
  omega

private lemma orthogonalBilin_flip_orthogonalBilin_of_bijective {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {σ : K →+* K} (hσ : Function.Bijective σ)
    {B : W →ₛₗ[σ] W →ₗ[K] K} (hB : B.Nondegenerate) (U : Submodule K W) :
    (U.orthogonalBilin B).orthogonalBilin B.flip = U := by
  let BU : W →ₛₗ[σ] U.orthogonalBilin B →ₗ[K] K := B.compl₂ (U.orthogonalBilin B).subtype
  have hright : TauCeti.rightRadical BU = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    exact Subtype.ext (hB.2 u.val fun v ↦ (TauCeti.mem_rightRadical_iff BU u).mp hu v)
  have hleft : TauCeti.leftRadical BU = (U.orthogonalBilin B).orthogonalBilin B.flip := by
    ext x
    simp [BU]
  have hdim := finrank_add_finrank_rightRadical_of_bijective hσ BU
  rw [hright, hleft, finrank_bot, add_zero] at hdim
  have horth := finrank_add_finrank_orthogonalBilin_of_bijective hσ hB U
  exact (Submodule.eq_of_le_of_finrank_eq Submodule.le_orthogonalBilin_flip_orthogonalBilin
    (by omega)).symm

/-- **`E`-codimension formula**: for a nondegenerate `ρ`-sesquilinear form `B` on a
finite-dimensional `E`-vector space `V` with surjective `ρ`, every `E`-subspace `R` satisfies
`dim_E (R^τ) + dim_E R = dim_E V`. -/
theorem finrank_orthogonalBilin_add_finrank_eq [FiniteDimensional E V]
    {B : V →ₛₗ[ρ] V →ₗ[E] E} (hρ : Function.Surjective ρ) (hB : B.Nondegenerate)
    (R : Submodule E V) :
    Module.finrank E (R.orthogonalBilin B) + Module.finrank E R = Module.finrank E V :=
  finrank_add_finrank_orthogonalBilin_of_bijective ⟨ρ.injective, hρ⟩ hB R

/-- **`F`-codimension formula for the trace-composed form**: for a finite extension `E / F` with
`Algebra.trace F E ≠ 0`, a finite-dimensional `E`-space `V`, surjective `ρ` and `ρF`, and
nondegenerate `B`, every `F`-subspace `U` satisfies
`dim_F (U^{τ'}) + dim_F U = dim_E V * [E : F]`. -/
theorem finrank_orthogonalBilin_traceComposeSesqForm_add_finrank_eq
    [FiniteDimensional F E] [FiniteDimensional E V]
    {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (htr : Algebra.trace F E ≠ 0) (hρ : Function.Surjective ρ) (hρF : Function.Surjective ρF)
    (hB : B.Nondegenerate) (U : Submodule F V) :
    Module.finrank F (U.orthogonalBilin (traceComposeSesqForm F B hcompat)) + Module.finrank F U =
      Module.finrank E V * Module.finrank F E := by
  have _ : FiniteDimensional F V := FiniteDimensional.trans F E V
  have hnd := nondegenerate_traceComposeSesqForm hcompat htr hρ hB
  have h := finrank_add_finrank_orthogonalBilin_of_bijective ⟨ρF.injective, hρF⟩ hnd U
  rw [h, ← Module.finrank_mul_finrank F E V, mul_comm]

/-- **Double orthogonal for the trace-composed form (asymmetric)**: under nonzero trace,
surjective `ρ` and `ρF`, and nondegenerate `B`,
`(U^{τ'})^{⊥_{flip}} = U` for every `F`-subspace `U : Submodule F V`. -/
theorem orthogonalBilin_flip_orthogonalBilin_traceComposeSesqForm
    [FiniteDimensional F E] [FiniteDimensional E V]
    {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (htr : Algebra.trace F E ≠ 0) (hρ : Function.Surjective ρ) (hρF : Function.Surjective ρF)
    (hB : B.Nondegenerate) (U : Submodule F V) :
    (U.orthogonalBilin (traceComposeSesqForm F B hcompat)).orthogonalBilin
        (traceComposeSesqForm F B hcompat).flip = U := by
  have _ : FiniteDimensional F V := FiniteDimensional.trans F E V
  exact orthogonalBilin_flip_orthogonalBilin_of_bijective ⟨ρF.injective, hρF⟩
    (nondegenerate_traceComposeSesqForm hcompat htr hρ hB) U

/-- **Double orthogonal for a reflexive trace-composed form**: when
`traceComposeSesqForm F B hcompat` is reflexive (`IsRefl`), `(U^{τ'})^{τ'} = U` for every
`F`-subspace `U : Submodule F V`. -/
theorem orthogonalBilin_orthogonalBilin_traceComposeSesqForm
    [FiniteDimensional F E] [FiniteDimensional E V]
    {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (htr : Algebra.trace F E ≠ 0) (hρ : Function.Surjective ρ) (hρF : Function.Surjective ρF)
    (hB : B.Nondegenerate) (hrefl : (traceComposeSesqForm F B hcompat).IsRefl)
    (U : Submodule F V) :
    (U.orthogonalBilin (traceComposeSesqForm F B hcompat)).orthogonalBilin
        (traceComposeSesqForm F B hcompat) = U := by
  have heq : (U.orthogonalBilin (traceComposeSesqForm F B hcompat)).orthogonalBilin
        (traceComposeSesqForm F B hcompat) =
      (U.orthogonalBilin (traceComposeSesqForm F B hcompat)).orthogonalBilin
        (traceComposeSesqForm F B hcompat).flip := by
    ext x
    simp only [Submodule.mem_orthogonalBilin, LinearMap.flip_apply]
    exact forall₂_congr fun n _ ↦ hrefl.eq_iff
  rw [heq]
  exact orthogonalBilin_flip_orthogonalBilin_traceComposeSesqForm hcompat htr hρ hρF hB U

end OrthogonalAndDimension

/-! ### Section 4: Polverino's Fundamental Intersection Dimension Identity -/

section PolverinoIdentity

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [FiniteDimensional E V] {ρ : E →+* E} {ρF : F →+* F}

/-- **Polverino's fundamental intersection dimension identity (`ℕ` form, no clamping subtraction)**:
for any `E`-subspace `R : Submodule E V` and any `F`-subspace `U : Submodule F V`,
`dim_F (U^{τ'} ∩ R^τ) + dim_F U + dim_E R · [E : F] = dim_F (U ∩ R) + dim_E V · [E : F]`. -/
theorem finrank_inf_orthogonalBilin_traceComposeSesqForm_add
    {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (htr : Algebra.trace F E ≠ 0) (hρ : Function.Surjective ρ) (hρF : Function.Surjective ρF)
    (hB : B.Nondegenerate) (R : Submodule E V) (U : Submodule F V) :
    Module.finrank F
        ↥(U.orthogonalBilin (traceComposeSesqForm F B hcompat) ⊓
          (R.orthogonalBilin B).restrictScalars F) +
      Module.finrank F U + Module.finrank E R * Module.finrank F E =
      Module.finrank F ↥(U ⊓ R.restrictScalars F) + Module.finrank E V * Module.finrank F E := by
  have _ : FiniteDimensional F V := FiniteDimensional.trans F E V
  have hR_eq := orthogonalBilin_traceComposeSesqForm_restrictScalars (B := B) hcompat htr hρ R
  have hsup : U.orthogonalBilin (traceComposeSesqForm F B hcompat) ⊓
        (R.orthogonalBilin B).restrictScalars F =
      (U ⊔ R.restrictScalars F).orthogonalBilin (traceComposeSesqForm F B hcompat) := by
    rw [← hR_eq, Submodule.orthogonalBilin_sup]
  have hcodim := finrank_orthogonalBilin_traceComposeSesqForm_add_finrank_eq
    hcompat htr hρ hρF hB (U ⊔ R.restrictScalars F)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U (R.restrictScalars F)
  have hRdim : Module.finrank F (R.restrictScalars F) =
      Module.finrank E R * Module.finrank F E := finrank_restrictScalars_eq_mul R
  rw [hsup]
  omega

/-- **Polverino's fundamental intersection dimension identity (`ℤ` signed form)**:
`(dim_F (U^{τ'} ∩ R^τ) : ℤ) - dim_F (U ∩ R) = dim_E V · [E : F] - dim_F U - dim_E R · [E : F]`. -/
theorem finrank_inf_orthogonalBilin_traceComposeSesqForm_sub_int
    {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (htr : Algebra.trace F E ≠ 0) (hρ : Function.Surjective ρ) (hρF : Function.Surjective ρF)
    (hB : B.Nondegenerate) (R : Submodule E V) (U : Submodule F V) :
    (Module.finrank F
        ↥(U.orthogonalBilin (traceComposeSesqForm F B hcompat) ⊓
          (R.orthogonalBilin B).restrictScalars F) : ℤ) -
      (Module.finrank F ↥(U ⊓ R.restrictScalars F) : ℤ) =
      (Module.finrank E V : ℤ) * Module.finrank F E -
        (Module.finrank F U : ℤ) - (Module.finrank E R : ℤ) * Module.finrank F E := by
  have hnat := finrank_inf_orthogonalBilin_traceComposeSesqForm_add
    hcompat htr hρ hρF hB R U
  have hint : ((Module.finrank F
        ↥(U.orthogonalBilin (traceComposeSesqForm F B hcompat) ⊓
          (R.orthogonalBilin B).restrictScalars F) +
      Module.finrank F U + Module.finrank E R * Module.finrank F E : ℕ) : ℤ) =
      ((Module.finrank F ↥(U ⊓ R.restrictScalars F) +
        Module.finrank E V * Module.finrank F E : ℕ) : ℤ) :=
    congrArg (Nat.cast : ℕ → ℤ) hnat
  push_cast at hint
  omega

end PolverinoIdentity

/-! ### Section 5: Intermediate-Field Linearity Preservation Under Trace Duality -/

section IntermediateFieldLinearity

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  {ρ : E →+* E} {ρF : F →+* F}

/-- Forward direction of intermediate-field linearity transfer: if `ρ` maps `K` into `K` and an
`F`-subspace `U` is closed under multiplication by `K`, then `U.orthogonalBilin
(traceComposeSesqForm F B hcompat)` is closed under multiplication by `K` provided every element of
`K` is in the `ρ`-image of `K` (or more directly, `K`-closure of `U` pushes forward whenever
`K ⊆ ρ '' K`). -/
theorem smul_mem_orthogonalBilin_traceComposeSesqForm_of_forall_smul_mem
    {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    {K : IntermediateField F E} (hK : ∀ c ∈ K, ∃ d ∈ K, ρ d = c)
    {U : Submodule F V} (hU : ∀ c ∈ K, ∀ u ∈ U, c • u ∈ U)
    {c : E} (hc : c ∈ K) {v : V}
    (hv : v ∈ U.orthogonalBilin (traceComposeSesqForm F B hcompat)) :
    c • v ∈ U.orthogonalBilin (traceComposeSesqForm F B hcompat) := by
  rw [Submodule.mem_orthogonalBilin] at hv ⊢
  intro u hu
  obtain ⟨d, hdK, hd⟩ := hK c hc
  have hdu := hv (d • u) (hU d hdK u hu)
  rw [traceComposeSesqForm_apply, map_smulₛₗ₂, smul_eq_mul, hd] at hdu
  rw [traceComposeSesqForm_apply, map_smul, smul_eq_mul]
  exact hdu

/-- **Intermediate-field linearity preservation under trace duality**: for a finite-dimensional
`E`-space `V` over a finite extension `E / F` with `Algebra.trace F E ≠ 0`, surjective `ρ` and
`ρF`, nondegenerate `B`, and any intermediate field `K : IntermediateField F E` mapped bijectively
onto itself by `ρ` (`∀ c, c ∈ K ↔ ρ c ∈ K` and `∀ c ∈ K, ∃ d ∈ K, ρ d = c`), an `F`-subspace `U`
is `K`-linear if and only if its trace-dual `U^{τ'}` is `K`-linear. -/
theorem forall_smul_mem_orthogonalBilin_traceComposeSesqForm_iff
    [FiniteDimensional F E] [FiniteDimensional E V]
    {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (htr : Algebra.trace F E ≠ 0) (hρ : Function.Surjective ρ) (hρF : Function.Surjective ρF)
    (hB : B.Nondegenerate) {K : IntermediateField F E}
    (hK_mapsTo : ∀ c ∈ K, ρ c ∈ K) (hK_surj : ∀ c ∈ K, ∃ d ∈ K, ρ d = c)
    (U : Submodule F V) :
    (∀ c ∈ K, ∀ u ∈ U, c • u ∈ U) ↔
      (∀ c ∈ K, ∀ v ∈ U.orthogonalBilin (traceComposeSesqForm F B hcompat),
        c • v ∈ U.orthogonalBilin (traceComposeSesqForm F B hcompat)) := by
  refine ⟨fun hU c hc v hv ↦
      smul_mem_orthogonalBilin_traceComposeSesqForm_of_forall_smul_mem hcompat hK_surj hU hc hv,
    fun hU' c hc u hu ↦ ?_⟩
  rw [← orthogonalBilin_flip_orthogonalBilin_traceComposeSesqForm hcompat htr hρ hρF hB U] at hu ⊢
  rw [Submodule.mem_orthogonalBilin] at hu ⊢
  intro v hv
  have hρc : ρ c ∈ K := hK_mapsTo c hc
  have hcv := hu (ρ c • v) (hU' (ρ c) hρc v hv)
  simp only [LinearMap.flip_apply, traceComposeSesqForm_apply, map_smul, smul_eq_mul] at hcv
  simp only [LinearMap.flip_apply, traceComposeSesqForm_apply, map_smulₛₗ₂, smul_eq_mul]
  exact hcv

/-- **Finite-field intermediate-field invariance under any ring endomorphism**: when `E` is a finite
field and `K : IntermediateField F E`, every ring endomorphism `ρ : E →+* E` maps `K` bijectively
onto `K`, because `K` is the unique subfield of `E` of cardinality `Nat.card K`. -/
private lemma finiteField_intermediateField_mapsTo_and_surj [Finite E]
    (ρ : E →+* E) (K : IntermediateField F E) :
    (∀ c ∈ K, ρ c ∈ K) ∧ (∀ c ∈ K, ∃ d ∈ K, ρ d = c) := by
  have hcardK : ∀ x : E, x ∈ K ↔ x ^ Nat.card K = x := fun x ↦ by
    have h1 := IntermediateField.mem_iff_pow_natCard_pow_finrank K x
    have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
    have _ : Finite K := Subtype.finite
    rwa [← Module.natCard_eq_pow_finrank (K := F) (V := K)] at h1
  have hmapsTo : ∀ c ∈ K, ρ c ∈ K := fun c hc ↦ by
    rw [hcardK] at hc ⊢
    rw [← map_pow, hc]
  refine ⟨hmapsTo, ?_⟩
  let f : K → K := fun x ↦ ⟨ρ x.val, hmapsTo x.val x.property⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (ρ.injective (congrArg Subtype.val hxy))
  have _ : Finite K := Subtype.finite
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  intro c hc
  obtain ⟨⟨d, hd⟩, hfd⟩ := hf_surj ⟨c, hc⟩
  exact ⟨d, hd, congrArg Subtype.val hfd⟩

/-- **Intermediate-field linearity preservation over finite fields**: when `E` is finite (so every
ring endomorphism `ρ : E →+* E` is bijective and automatically stabilizes every intermediate field
`K : IntermediateField F E`), an `F`-subspace `U` is `K`-linear if and only if its trace-dual
`U^{τ'}` is `K`-linear. -/
theorem forall_smul_mem_orthogonalBilin_traceComposeSesqForm_iff_of_finite
    [Finite E] [FiniteDimensional E V]
    {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (hB : B.Nondegenerate) (K : IntermediateField F E) (U : Submodule F V) :
    (∀ c ∈ K, ∀ u ∈ U, c • u ∈ U) ↔
      (∀ c ∈ K, ∀ v ∈ U.orthogonalBilin (traceComposeSesqForm F B hcompat),
        c • v ∈ U.orthogonalBilin (traceComposeSesqForm F B hcompat)) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have htr : Algebra.trace F E ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := FiniteField.trace_surjective (K := F) (L := E) 1
    rw [h0, LinearMap.zero_apply] at hx
    exact zero_ne_one hx
  have hρ : Function.Surjective ρ := Finite.injective_iff_surjective.mp ρ.injective
  have hρF : Function.Surjective ρF := Finite.injective_iff_surjective.mp ρF.injective
  obtain ⟨hK_mapsTo, hK_surj⟩ := finiteField_intermediateField_mapsTo_and_surj ρ K
  exact forall_smul_mem_orthogonalBilin_traceComposeSesqForm_iff
    hcompat htr hρ hρF hB hK_mapsTo hK_surj U

end IntermediateFieldLinearity

/-! ### Section 6: Canonical Dot-Product Specialization and Finite-Field Witnesses -/

section DotProductAndWitnesses

variable (E : Type*) [CommSemiring E] (r : ℕ)

/-- The canonical coordinate dot-product bilinear form
`(u, v) ↦ ∑ i : Fin r, u i * v i` on `Fin r → E`, packaging `dotProductBilin E E`. -/
def dotProductBilinForm : (Fin r → E) →ₗ[E] (Fin r → E) →ₗ[E] E :=
  dotProductBilin E E

/-- Unfolding lemma for `LinearMap.dotProductBilinForm`. -/
theorem dotProductBilinForm_def :
    dotProductBilinForm E r = dotProductBilin E E :=
  rfl

/-- Pointwise evaluation formula for `LinearMap.dotProductBilinForm`. -/
@[simp, grind =]
theorem dotProductBilinForm_apply (u v : Fin r → E) :
    dotProductBilinForm E r u v = dotProduct u v :=
  rfl

/-- `LinearMap.dotProductBilinForm E r` is left-separating. -/
theorem separatingLeft_dotProductBilinForm :
    (dotProductBilinForm E r).SeparatingLeft :=
  (TauCeti.dotProductBilin_isPerfPair E (Fin r)).nondegenerate.1

/-- `LinearMap.dotProductBilinForm E r` is right-separating. -/
theorem separatingRight_dotProductBilinForm :
    (dotProductBilinForm E r).SeparatingRight :=
  (TauCeti.dotProductBilin_isPerfPair E (Fin r)).nondegenerate.2

/-- `LinearMap.dotProductBilinForm E r` is nondegenerate. -/
theorem nondegenerate_dotProductBilinForm :
    (dotProductBilinForm E r).Nondegenerate :=
  (TauCeti.dotProductBilin_isPerfPair E (Fin r)).nondegenerate

/-- `LinearMap.dotProductBilinForm E r` is symmetric (`IsSymm`). -/
theorem isSymm_dotProductBilinForm :
    (dotProductBilinForm E r).IsSymm :=
  BilinForm.isSymm_iff.mp (TauCeti.isSymm_dotProductBilin (R := E) (ι := Fin r))

/-- `LinearMap.dotProductBilinForm E r` is reflexive (`IsRefl`). -/
theorem isRefl_dotProductBilinForm :
    (dotProductBilinForm E r).IsRefl :=
  (isSymm_dotProductBilinForm E r).isRefl

/-- **Positive witness on `Fin 2 → GaloisField 2 2` over `ZMod 2`**: the trace-composed dot-product
form is nondegenerate and reflexive on the `4`-dimensional `𝔽₂`-space `𝔽₄²`, with every
`𝔽₄`-line `R` satisfying `R^{τ'} = R^τ` and `dim_{𝔽₂} (R^{τ'}) = 2`. -/
theorem exists_traceComposeSesqForm_nondegenerate_refl_galoisField_two_two :
    let B := dotProductBilinForm (GaloisField 2 2) 2
    let hcompat : ∀ c : ZMod 2,
        algebraMap (ZMod 2) (GaloisField 2 2) (RingHom.id (ZMod 2) c) =
          RingHom.id (GaloisField 2 2) (algebraMap (ZMod 2) (GaloisField 2 2) c) :=
      fun _ ↦ rfl
    let B' := traceComposeSesqForm (ZMod 2) B hcompat
    B'.Nondegenerate ∧ B'.IsRefl ∧
      ∃ R : Submodule (GaloisField 2 2) (Fin 2 → GaloisField 2 2),
        (R.restrictScalars (ZMod 2)).orthogonalBilin B' =
          (R.orthogonalBilin B).restrictScalars (ZMod 2) ∧
        Module.finrank (ZMod 2) ((R.restrictScalars (ZMod 2)).orthogonalBilin B') = 2 := by
  intro B hcompat B'
  have htr : Algebra.trace (ZMod 2) (GaloisField 2 2) ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := FiniteField.exists_trace_ne_zero_galoisField_two_two
    rw [h0, LinearMap.zero_apply] at hx
    exact hx rfl
  have hnd : B'.Nondegenerate :=
    nondegenerate_traceComposeSesqForm hcompat htr Function.surjective_id
      (nondegenerate_dotProductBilinForm (GaloisField 2 2) 2)
  have hrefl : B'.IsRefl :=
    isRefl_traceComposeSesqForm_of_isSymm hcompat (fun _ ↦ rfl)
      (isSymm_dotProductBilinForm (GaloisField 2 2) 2)
  let R : Submodule (GaloisField 2 2) (Fin 2 → GaloisField 2 2) :=
    Submodule.span (GaloisField 2 2) {![(1 : GaloisField 2 2), 0]}
  refine ⟨hnd, hrefl, R, ?_, ?_⟩
  · exact orthogonalBilin_traceComposeSesqForm_restrictScalars hcompat htr Function.surjective_id R
  · have hline : Module.finrank (GaloisField 2 2) R = 1 :=
      finrank_span_singleton (by
        intro h0
        have h := congrFun h0 0
        simp at h)
    have hcodim := finrank_orthogonalBilin_traceComposeSesqForm_add_finrank_eq hcompat htr
      Function.surjective_id Function.surjective_id
      (nondegenerate_dotProductBilinForm (GaloisField 2 2) 2)
      (R.restrictScalars (ZMod 2))
    have hRdim : Module.finrank (ZMod 2) (R.restrictScalars (ZMod 2)) = 2 := by
      rw [finrank_restrictScalars_eq_mul, hline, GaloisField.finrank 2 two_ne_zero, one_mul]
    rw [hRdim, Module.finrank_fin_fun, GaloisField.finrank 2 two_ne_zero] at hcodim
    change Module.finrank (ZMod 2) ↥((R.restrictScalars (ZMod 2)).orthogonalBilin B') + 2 =
      2 * 2 at hcodim
    omega

/-- **Negative witness on `Fin 2 → GaloisField 2 2` over `ZMod 2`**: composing the degenerate zero
bilinear form with `Algebra.trace (ZMod 2) (GaloisField 2 2)` yields a form that is not
left-separating (and hence not nondegenerate). -/
theorem exists_traceComposeSesqForm_not_separatingLeft_galoisField_two_two :
    ∃ (B : (Fin 2 → GaloisField 2 2) →ₗ[GaloisField 2 2]
        (Fin 2 → GaloisField 2 2) →ₗ[GaloisField 2 2] GaloisField 2 2),
      ¬ (traceComposeSesqForm (ZMod 2) (ρF := RingHom.id (ZMod 2)) B
          (fun _ ↦ rfl)).SeparatingLeft := by
  refine ⟨0, fun hsep ↦ ?_⟩
  have h0 : (![(1 : GaloisField 2 2), 0] : Fin 2 → GaloisField 2 2) = 0 :=
    hsep ![1, 0] fun _ ↦ by simp [traceComposeSesqForm_apply]
  have h1 := congrFun h0 0
  simp at h1

end DotProductAndWitnesses

end LinearMap
