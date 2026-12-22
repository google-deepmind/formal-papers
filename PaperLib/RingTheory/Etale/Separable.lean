module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Unramified.Finite
public import TauCeti.Algebra.Algebra.Frobenius.Basic
public import TauCeti.Algebra.Algebra.Frobenius.Coalgebra.Basic
public import TauCeti.Algebra.Algebra.Frobenius.Coalgebra.Handle
public import TauCeti.LinearAlgebra.PerfectPairing.Casimir
public import TauCeti.NumberTheory.Zsqrtd.Basic
public import TauCeti.RingTheory.Trace.Projective

import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.Unramified.Diagonal

/-!
# Commutative Separable Algebras, Separability Idempotents, and the Trace--Casimir Formula

Auslander--Goldman separable algebras and separability idempotents over commutative semirings and
rings, Villamayor--Zelinsky automatic module-finiteness, the five-way finite projective étale
equivalence, the characteristic-free trace-dual Casimir formula, and sharpness witnesses.

## Main declarations

* `Algebra.IsSeparabilityIdempotent`, `Algebra.IsSeparableAlgebra`, `Algebra.separabilityIdempotent`
* `Algebra.IsSeparabilityIdempotent.eq`, `Algebra.lmulLinear`, `Algebra.lmulSection`
* `Algebra.tfae_isSeparableAlgebra`, `Algebra.isSeparableAlgebra_iff_formallyUnramified`
* `Algebra.IsSeparableAlgebra.finite_of_projective`, `Algebra.tfae_etale_of_finite_of_projective`,
  `Algebra.isSymmetricFrobeniusFunctional_projectiveTrace`, `Algebra.isPerfPair_projectiveTraceForm`
* `Algebra.handleElem_frobeniusCoalgebra_projectiveTrace`,
  `Algebra.comul_one_frobeniusCoalgebra_eq_separabilityIdempotent`,
  `Algebra.isSeparabilityIdempotent_casimir_projectiveTraceForm`,
  `Module.Basis.sum_mul_traceDualBasis`,
  `Module.Basis.isSeparabilityIdempotent_sum_tmul_traceDualBasis`
* `Algebra.isSeparableAlgebra_int_rat_and_not_finiteType`, `GaussianInt.not_etale_int`,
  `Algebra.not_isSeparableAlgebra_rat_polynomial`

## Source correspondence

* `def:separability-idempotent-and-separable-algebra`: `Algebra.IsSeparabilityIdempotent`,
  `Algebra.IsSeparableAlgebra`, `Algebra.separabilityIdempotent`.
* `thm:separability-idempotent-uniqueness-and-splitting`:
  `Algebra.IsSeparabilityIdempotent.mul_eq_lmul'_tmul_one_mul`,
  `Algebra.IsSeparabilityIdempotent.isIdempotentElem`, `Algebra.IsSeparabilityIdempotent.eq`,
  `Algebra.IsSeparabilityIdempotent.comm`,
  `Algebra.IsSeparabilityIdempotent.ker_lmul'_eq_span_one_sub`, `Algebra.lmulLinear`,
  `Algebra.lmulSection`, `Algebra.lmulLinear_comp_lmulSection`.
* `thm:auslander-goldman-characterization`: `Algebra.tfae_isSeparableAlgebra`,
  `Algebra.instIsSeparableAlgebraSelf`, `Algebra.IsSeparableAlgebra.of_isLocalization`,
  `Algebra.instIsSeparableAlgebraQuotient`, `Algebra.IsSeparableAlgebra.of_equiv`,
  `Algebra.instIsSeparableAlgebraBaseChange`, `Algebra.IsSeparableAlgebra.trans`,
  `Algebra.IsSeparableAlgebra.of_retract`, `Algebra.instIsSeparableAlgebraProd`,
  `Algebra.instIsSeparableAlgebraPi`, `Algebra.IsSeparableAlgebra.formallyUnramified`,
  `Algebra.isSeparableAlgebra_iff_formallyUnramified`, `Algebra.separabilityIdempotent_eq_elem`.
* `thm:villamayor-zelinsky-and-finite-projective-etale`:
  `Algebra.IsSeparableAlgebra.finite_of_projective`,
  `Algebra.IsSeparableAlgebra.etale_of_projective`,
  `Algebra.projective_and_isSeparableAlgebra_iff_finite_and_etale`,
  `Algebra.tfae_etale_of_finite_of_projective`,
  `Algebra.isSymmetricFrobeniusFunctional_projectiveTrace`,
  `Algebra.isPerfPair_projectiveTraceForm`.
* `rem:gaussian-integers-frobenius-not-etale`:
  `Algebra.isSeparableAlgebra_int_rat_and_not_finiteType`,
  `GaussianInt.isSymmetricFrobeniusFunctional_projectiveTrace`,
  `GaussianInt.not_bijective_projectiveTraceForm`, `GaussianInt.not_etale_int`,
  `Algebra.not_isSeparableAlgebra_rat_polynomial`.
* `thm:trace-casimir-separability-idempotent`: `Algebra.isPerfPair_mul_compr₂_trace_of_etale`,
  `Algebra.handleElem_frobeniusCoalgebra_projectiveTrace`,
  `Algebra.isSeparabilityIdempotent_comul_one_frobeniusCoalgebra`,
  `Algebra.comul_one_frobeniusCoalgebra_eq_separabilityIdempotent`,
  `Algebra.casimir_projectiveTraceForm_eq_separabilityIdempotent`,
  `Module.Basis.sum_mul_traceDualBasis`,
  `Module.Basis.isSeparabilityIdempotent_sum_tmul_traceDualBasis`,
  `Module.Basis.sum_tmul_traceDualBasis_eq_separabilityIdempotent`,
  `Module.Basis.sum_tmul_traceDualBasis_eq_elem`.
-/

public section

open Polynomial
open scoped TensorProduct

namespace Algebra

/-! ### 1. Separability Idempotents, Unconditional Uniqueness, and Diagonal Splitting -/

section CommSemiring

variable (R : Type*) [CommSemiring R] {S : Type*} [CommSemiring S] [Algebra R S]

/-- `e : S ⊗[R] S` is a *separability idempotent* if `lmul' R e = 1` and
`(s ⊗ₜ 1) * e = (1 ⊗ₜ s) * e` for all `s : S`. -/
def IsSeparabilityIdempotent (e : S ⊗[R] S) : Prop :=
  Algebra.TensorProduct.lmul' R e = 1 ∧ ∀ s : S, (s ⊗ₜ[R] (1 : S)) * e = ((1 : S) ⊗ₜ[R] s) * e

theorem isSeparabilityIdempotent_def (e : S ⊗[R] S) :
    IsSeparabilityIdempotent R e = (Algebra.TensorProduct.lmul' R e = 1 ∧
      ∀ s : S, (s ⊗ₜ[R] (1 : S)) * e = ((1 : S) ⊗ₜ[R] s) * e) := by rfl

@[simp, grind =]
theorem isSeparabilityIdempotent_iff (e : S ⊗[R] S) :
    IsSeparabilityIdempotent R e ↔ Algebra.TensorProduct.lmul' R e = 1 ∧
      ∀ s : S, (s ⊗ₜ[R] (1 : S)) * e = ((1 : S) ⊗ₜ[R] s) * e := Iff.rfl

variable (S) in
/-- A commutative `R`-algebra `S` is *separable* over `R` if `S ⊗[R] S` has a separability
idempotent. -/
class IsSeparableAlgebra : Prop where
  /-- Existence of a separability idempotent `e : S ⊗[R] S`. -/
  exists_isSeparabilityIdempotent : ∃ e : S ⊗[R] S, IsSeparabilityIdempotent R e

variable (S) in
theorem isSeparableAlgebra_iff :
    IsSeparableAlgebra R S ↔ ∃ e : S ⊗[R] S, IsSeparabilityIdempotent R e :=
  ⟨fun h ↦ h.exists_isSeparabilityIdempotent, fun h ↦ ⟨h⟩⟩

variable {R}

/-- Left multiplication absorption: `z * e = (lmul' R z ⊗ₜ 1) * e` for every `z : S ⊗[R] S`. -/
theorem IsSeparabilityIdempotent.mul_eq_lmul'_tmul_one_mul {e : S ⊗[R] S}
    (he : IsSeparabilityIdempotent R e) (z : S ⊗[R] S) :
    z * e = (Algebra.TensorProduct.lmul' R z ⊗ₜ[R] (1 : S)) * e := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    calc (a ⊗ₜ[R] b) * e = (a ⊗ₜ[R] (1 : S)) * (((1 : S) ⊗ₜ[R] b) * e) := by
          rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = (Algebra.TensorProduct.lmul' R (a ⊗ₜ[R] b) ⊗ₜ[R] (1 : S)) * e := by
          rw [← he.2 b, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
            Algebra.TensorProduct.lmul'_apply_tmul]
  | add _ _ hx hy => rw [add_mul, hx, hy, map_add, TensorProduct.add_tmul, add_mul]

/-- Right multiplication absorption: `z * e = (1 ⊗ₜ lmul' R z) * e` for every `z : S ⊗[R] S`. -/
theorem IsSeparabilityIdempotent.mul_eq_one_tmul_lmul'_mul {e : S ⊗[R] S}
    (he : IsSeparabilityIdempotent R e) (z : S ⊗[R] S) :
    z * e = ((1 : S) ⊗ₜ[R] Algebra.TensorProduct.lmul' R z) * e := by
  rw [he.mul_eq_lmul'_tmul_one_mul, he.2]

/-- Every separability idempotent is an idempotent element of `S ⊗[R] S`. -/
theorem IsSeparabilityIdempotent.isIdempotentElem {e : S ⊗[R] S}
    (he : IsSeparabilityIdempotent R e) : IsIdempotentElem e := by
  simpa [IsIdempotentElem, he.1, ← Algebra.TensorProduct.one_def] using
    he.mul_eq_lmul'_tmul_one_mul e

/-- **Unconditional uniqueness**: any two separability idempotents of `S` over `R` are equal. -/
theorem IsSeparabilityIdempotent.eq {e₁ e₂ : S ⊗[R] S}
    (he₁ : IsSeparabilityIdempotent R e₁) (he₂ : IsSeparabilityIdempotent R e₂) : e₁ = e₂ := by
  have h12 : e₁ * e₂ = e₂ := by
    simpa [he₁.1, ← Algebra.TensorProduct.one_def] using he₂.mul_eq_lmul'_tmul_one_mul e₁
  have h21 : e₂ * e₁ = e₁ := by
    simpa [he₂.1, ← Algebra.TensorProduct.one_def] using he₁.mul_eq_lmul'_tmul_one_mul e₂
  rw [← h21, mul_comm, h12]

variable (R S) in
/-- The subtype of separability idempotents of `S` over `R` is a subsingleton. -/
instance instSubsingletonSeparabilityIdempotent :
    Subsingleton {e : S ⊗[R] S // IsSeparabilityIdempotent R e} :=
  ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Subtype.ext (h₁.eq h₂)⟩

/-- Every separability idempotent is fixed by `Algebra.TensorProduct.comm R S S`. -/
theorem IsSeparabilityIdempotent.comm {e : S ⊗[R] S} (he : IsSeparabilityIdempotent R e) :
    Algebra.TensorProduct.comm R S S e = e := by
  refine IsSeparabilityIdempotent.eq ⟨?_, fun s ↦ ?_⟩ he
  · have hcomm : (Algebra.TensorProduct.lmul' R).comp
        (Algebra.TensorProduct.comm R S S).toAlgHom = Algebra.TensorProduct.lmul' R :=
      Algebra.TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]
    exact (DFunLike.congr_fun hcomm e).trans he.1
  · simpa [map_mul] using congrArg (Algebra.TensorProduct.comm R S S) (he.2 s).symm

variable (R S) [IsSeparableAlgebra R S]

/-- The unique separability idempotent of a separable commutative `R`-algebra `S`. -/
noncomputable def separabilityIdempotent : S ⊗[R] S :=
  (IsSeparableAlgebra.exists_isSeparabilityIdempotent (R := R) (S := S)).choose

/-- `Algebra.separabilityIdempotent R S` satisfies `Algebra.IsSeparabilityIdempotent`. -/
theorem isSeparabilityIdempotent_separabilityIdempotent :
    IsSeparabilityIdempotent R (separabilityIdempotent R S) :=
  (IsSeparableAlgebra.exists_isSeparabilityIdempotent (R := R) (S := S)).choose_spec

@[simp, grind =]
theorem lmul'_separabilityIdempotent :
    Algebra.TensorProduct.lmul' R (separabilityIdempotent R S) = 1 :=
  (isSeparabilityIdempotent_separabilityIdempotent R S).1

/-- Bimodule intertwining of `Algebra.separabilityIdempotent R S`. -/
theorem tmul_one_mul_separabilityIdempotent (s : S) :
    (s ⊗ₜ[R] (1 : S)) * separabilityIdempotent R S =
      ((1 : S) ⊗ₜ[R] s) * separabilityIdempotent R S :=
  (isSeparabilityIdempotent_separabilityIdempotent R S).2 s

/-- `Algebra.separabilityIdempotent R S` is an idempotent element of `S ⊗[R] S`. -/
theorem isIdempotentElem_separabilityIdempotent : IsIdempotentElem (separabilityIdempotent R S) :=
  (isSeparabilityIdempotent_separabilityIdempotent R S).isIdempotentElem

/-- Swap invariance of `Algebra.separabilityIdempotent R S`. -/
@[simp, grind =]
theorem comm_separabilityIdempotent :
    Algebra.TensorProduct.comm R S S (separabilityIdempotent R S) = separabilityIdempotent R S :=
  (isSeparabilityIdempotent_separabilityIdempotent R S).comm

variable {R S} in
/-- Any separability idempotent of `S` over `R` equals `Algebra.separabilityIdempotent R S`. -/
theorem IsSeparabilityIdempotent.eq_separabilityIdempotent {e : S ⊗[R] S}
    (he : IsSeparabilityIdempotent R e) : e = separabilityIdempotent R S :=
  he.eq (isSeparabilityIdempotent_separabilityIdempotent R S)

end CommSemiring

section ModuleSplitting

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

attribute [local instance] TensorProduct.Algebra.module

private theorem smul_selfTensor_eq_lmul'_mul (z : S ⊗[R] S) (s : S) :
    z • s = Algebra.TensorProduct.lmul' R z * s := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    change TensorProduct.Algebra.moduleAux (a ⊗ₜ[R] b) s = _
    simp [TensorProduct.Algebra.moduleAux_apply, mul_assoc]
  | add _ _ hx hy => rw [add_smul, map_add, add_mul, hx, hy]

/-- `(S ⊗[R] S)`-linear section `s ↦ (s ⊗ₜ 1) * e` of multiplication. -/
noncomputable def IsSeparabilityIdempotent.lmulSection {e : S ⊗[R] S}
    (he : IsSeparabilityIdempotent R e) : S →ₗ[S ⊗[R] S] S ⊗[R] S where
  toFun s := (s ⊗ₜ[R] (1 : S)) * e
  map_add' _ _ := by rw [TensorProduct.add_tmul, add_mul]
  map_smul' z s := by
    simp only [RingHom.id_apply, smul_eq_mul, smul_selfTensor_eq_lmul'_mul]
    calc ((Algebra.TensorProduct.lmul' R z * s) ⊗ₜ[R] (1 : S)) * e
          = (s ⊗ₜ[R] (1 : S)) * ((Algebra.TensorProduct.lmul' R z ⊗ₜ[R] (1 : S)) * e) := by
            rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm s]
      _ = z * ((s ⊗ₜ[R] (1 : S)) * e) := by
            rw [← he.mul_eq_lmul'_tmul_one_mul, ← mul_assoc, mul_comm (s ⊗ₜ[R] 1) z, mul_assoc]

@[simp, grind =]
theorem IsSeparabilityIdempotent.lmulSection_apply {e : S ⊗[R] S}
    (he : IsSeparabilityIdempotent R e) (s : S) : he.lmulSection s = (s ⊗ₜ[R] (1 : S)) * e := by rfl

variable (R S)

/-- Multiplication `S ⊗[R] S → S` bundled as an `(S ⊗[R] S)`-linear map. -/
noncomputable def lmulLinear : (S ⊗[R] S) →ₗ[S ⊗[R] S] S where
  toFun := Algebra.TensorProduct.lmul' R
  map_add' := map_add _
  map_smul' _ _ := by simp [smul_selfTensor_eq_lmul'_mul]

@[simp, grind =]
theorem lmulLinear_apply (z : S ⊗[R] S) :
    lmulLinear R S z = Algebra.TensorProduct.lmul' R z := by rfl

/-- Multiplication `Algebra.lmulLinear R S` is surjective. -/
theorem lmulLinear_surjective : Function.Surjective (lmulLinear R S) := fun s ↦ ⟨s ⊗ₜ[R] 1, by simp⟩

variable {R S} in
@[simp]
theorem IsSeparabilityIdempotent.lmulLinear_comp_lmulSection {e : S ⊗[R] S}
    (he : IsSeparabilityIdempotent R e) :
    (lmulLinear R S).comp he.lmulSection = LinearMap.id := by ext s; simp [he.1]

/-- Canonical `(S ⊗[R] S)`-linear section of multiplication on a separable `R`-algebra `S`. -/
noncomputable def lmulSection [IsSeparableAlgebra R S] : S →ₗ[S ⊗[R] S] S ⊗[R] S :=
  (isSeparabilityIdempotent_separabilityIdempotent R S).lmulSection

@[simp, grind =]
theorem lmulSection_apply [IsSeparableAlgebra R S] (s : S) :
    lmulSection R S s = (s ⊗ₜ[R] (1 : S)) * separabilityIdempotent R S := by rfl

/-- `lmulSection R S` is an `(S ⊗[R] S)`-linear right inverse to `lmulLinear R S`. -/
@[simp]
theorem lmulLinear_comp_lmulSection [IsSeparableAlgebra R S] :
    (lmulLinear R S).comp (lmulSection R S) = LinearMap.id :=
  (isSeparabilityIdempotent_separabilityIdempotent R S).lmulLinear_comp_lmulSection

end ModuleSplitting

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Subtraction form of `IsSeparabilityIdempotent` over commutative rings. -/
theorem isSeparabilityIdempotent_iff_sub_mul_eq_zero (e : S ⊗[R] S) :
    IsSeparabilityIdempotent R e ↔ Algebra.TensorProduct.lmul' R e = 1 ∧
      ∀ s : S, (s ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] s) * e = 0 := by
  simp_rw [isSeparabilityIdempotent_iff, sub_mul, sub_eq_zero]

/-- If `e` is a separability idempotent over a commutative ring, then `1 - e` is idempotent. -/
theorem IsSeparabilityIdempotent.isIdempotentElem_one_sub {e : S ⊗[R] S}
    (he : IsSeparabilityIdempotent R e) : IsIdempotentElem (1 - e) := he.isIdempotentElem.one_sub

/-- **Diagonal kernel generation**: `ker (lmul' R)` is generated by the idempotent `1 - e`. -/
theorem IsSeparabilityIdempotent.ker_lmul'_eq_span_one_sub {e : S ⊗[R] S}
    (he : IsSeparabilityIdempotent R e) :
    RingHom.ker (Algebra.TensorProduct.lmul' R : S ⊗[R] S →ₐ[R] S).toRingHom =
      Ideal.span {1 - e} := by
  refine le_antisymm (fun z hz ↦ Ideal.mem_span_singleton.mpr ⟨z, ?_⟩) ?_
  · have hze : z * e = 0 := by
      rw [he.mul_eq_lmul'_tmul_one_mul, show Algebra.TensorProduct.lmul' R z = 0 from hz,
        TensorProduct.zero_tmul, zero_mul]
    rw [sub_mul, one_mul, mul_comm e z, hze, sub_zero]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, map_one]
    exact sub_eq_zero.mpr he.1.symm

variable (R S)

/-- On a separable `R`-algebra `S`, `1 - separabilityIdempotent R S` generates `ker (lmul' R)`. -/
theorem ker_lmul'_eq_span_one_sub_separabilityIdempotent [IsSeparableAlgebra R S] :
    RingHom.ker (Algebra.TensorProduct.lmul' R : S ⊗[R] S →ₐ[R] S).toRingHom =
      Ideal.span {1 - separabilityIdempotent R S} :=
  (isSeparabilityIdempotent_separabilityIdempotent R S).ker_lmul'_eq_span_one_sub

/-! ### 2. Auslander--Goldman Characterization, Permanence, and Formal Unramifiedness -/

/-- **Auslander--Goldman four-way characterization**: separability of `S`, existence of an
`(S ⊗[R] S)`-linear section of `lmulLinear R S`, `(S ⊗[R] S)`-projectivity of `S`, and idempotent
generation of `ker (lmul' R)` are equivalent. -/
theorem tfae_isSeparableAlgebra :
    let : Module (S ⊗[R] S) S := TensorProduct.Algebra.module
    List.TFAE [IsSeparableAlgebra R S,
      ∃ σ : S →ₗ[S ⊗[R] S] S ⊗[R] S, (lmulLinear R S).comp σ = LinearMap.id,
      Module.Projective (S ⊗[R] S) S,
      ∃ f : S ⊗[R] S, IsIdempotentElem f ∧
        RingHom.ker (Algebra.TensorProduct.lmul' R : S ⊗[R] S →ₐ[R] S).toRingHom =
          Ideal.span {f}] := by
  let _ : Module (S ⊗[R] S) S := TensorProduct.Algebra.module
  change List.TFAE _
  tfae_have 1 → 2 := fun _ ↦ ⟨lmulSection R S, lmulLinear_comp_lmulSection R S⟩
  tfae_have 2 → 3 := fun ⟨σ, hσ⟩ ↦ Module.Projective.of_split σ (lmulLinear R S) hσ
  tfae_have 3 → 2 := fun _ ↦
    Module.projective_lifting_property (lmulLinear R S) LinearMap.id (lmulLinear_surjective R S)
  tfae_have 2 → 1 := fun ⟨σ, hσ⟩ ↦ ⟨⟨σ 1, by simpa using DFunLike.congr_fun hσ 1, fun s ↦ by
    have hs1 : (s ⊗ₜ[R] (1 : S)) * σ 1 = σ s := by
      simpa [smul_selfTensor_eq_lmul'_mul] using (σ.map_smul (s ⊗ₜ[R] (1 : S)) (1 : S)).symm
    have h1s : ((1 : S) ⊗ₜ[R] s) * σ 1 = σ s := by
      simpa [smul_selfTensor_eq_lmul'_mul] using (σ.map_smul ((1 : S) ⊗ₜ[R] s) (1 : S)).symm
    rw [hs1, h1s]⟩⟩
  tfae_have 1 → 4 := fun _ ↦ ⟨1 - separabilityIdempotent R S,
    (isSeparabilityIdempotent_separabilityIdempotent R S).isIdempotentElem_one_sub,
    ker_lmul'_eq_span_one_sub_separabilityIdempotent R S⟩
  tfae_have 4 → 1 := fun ⟨f, hf, hker⟩ ↦ ⟨⟨1 - f, by
    have hf0 : Algebra.TensorProduct.lmul' R f = 0 :=
      RingHom.mem_ker.mp (hker ▸ Ideal.mem_span_singleton_self f)
    rw [map_sub, map_one, hf0, sub_zero],
    fun s ↦ by
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp
        (show s ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] s ∈ Ideal.span {f} by
          rw [← hker, RingHom.mem_ker, map_sub]; simp)
      exact sub_eq_zero.mp
        (by rw [← sub_mul, ← hu, mul_assoc, mul_sub, mul_one, hf.eq, sub_self, mul_zero])⟩⟩
  tfae_finish

end CommRing

section QuotientPermanence

variable {R : Type*} [CommRing R] (I : Ideal R)

private theorem isSeparabilityIdempotent_one_quotient :
    IsSeparabilityIdempotent R (1 : (R ⧸ I) ⊗[R] (R ⧸ I)) := ⟨map_one _, fun s ↦ by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [mul_one, mul_one, ← Ideal.Quotient.algebraMap_eq, Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul]⟩

/-- Every quotient `R ⧸ I` of a commutative ring `R` is separable over `R`. -/
instance instIsSeparableAlgebraQuotient : IsSeparableAlgebra R (R ⧸ I) :=
  ⟨⟨1, isSeparabilityIdempotent_one_quotient I⟩⟩

/-- The separability idempotent of `R ⧸ I` over `R` is `1`. -/
theorem separabilityIdempotent_quotient : separabilityIdempotent R (R ⧸ I) = 1 :=
  (isSeparabilityIdempotent_one_quotient I).eq_separabilityIdempotent.symm

end QuotientPermanence

section FunctorialPermanence

variable (R : Type*) [CommSemiring R]

private theorem isSeparabilityIdempotent_one_self : IsSeparabilityIdempotent R (1 : R ⊗[R] R) :=
  ⟨map_one _, fun r ↦ by
    rw [mul_one, mul_one, ← mul_one r, ← smul_eq_mul, TensorProduct.smul_tmul, smul_eq_mul,
      mul_one]⟩

/-- Every commutative semiring `R` is separable over itself, with separability idempotent `1`. -/
instance instIsSeparableAlgebraSelf : IsSeparableAlgebra R R :=
  ⟨⟨1, isSeparabilityIdempotent_one_self R⟩⟩

/-- The separability idempotent of `R` over itself is `1`. -/
@[simp, grind =]
theorem separabilityIdempotent_self : separabilityIdempotent R R = 1 :=
  (isSeparabilityIdempotent_one_self R).eq_separabilityIdempotent.symm

variable {R}

private theorem isSeparabilityIdempotent_one_of_isLocalization (M : Submonoid R) (S : Type*)
    [CommSemiring S] [Algebra R S] [IsLocalization M S] :
    IsSeparabilityIdempotent R (1 : S ⊗[R] S) := by
  refine ⟨map_one _, fun s ↦ ?_⟩
  rw [mul_one, mul_one]; obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj M s
  apply ((IsLocalization.map_units S m).map
    (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := S) (B := S))).mul_left_cancel
  calc (algebraMap R S m ⊗ₜ[R] (1 : S)) * (s ⊗ₜ[R] 1)
        = 1 ⊗ₜ[R] algebraMap R S r := by
          simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm _ s, hrm]
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
            ← Algebra.algebraMap_eq_smul_one]
    _ = (algebraMap R S m ⊗ₜ[R] 1) * (1 ⊗ₜ[R] s) := by
          rw [← hrm, mul_comm s, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Every localization `M⁻¹ R` of a commutative semiring `R` is separable over `R`. -/
theorem IsSeparableAlgebra.of_isLocalization (M : Submonoid R) (S : Type*) [CommSemiring S]
    [Algebra R S] [IsLocalization M S] : IsSeparableAlgebra R S :=
  ⟨⟨1, isSeparabilityIdempotent_one_of_isLocalization M S⟩⟩

/-- `Localization M` of a commutative semiring `R` is separable over `R`. -/
instance instIsSeparableAlgebraLocalization (M : Submonoid R) :
    IsSeparableAlgebra R (Localization M) := IsSeparableAlgebra.of_isLocalization M (Localization M)

/-- The separability idempotent of any localization `M⁻¹ R` over `R` is `1`. -/
theorem separabilityIdempotent_of_isLocalization (M : Submonoid R) (S : Type*) [CommSemiring S]
    [Algebra R S] [IsLocalization M S] :
    have := IsSeparableAlgebra.of_isLocalization M S; separabilityIdempotent R S = 1 := by
  let _ := IsSeparableAlgebra.of_isLocalization M S
  exact (isSeparabilityIdempotent_one_of_isLocalization M S).eq_separabilityIdempotent.symm

/-- Separability is preserved under `R`-algebra retracts (`β.comp α = id`). -/
theorem IsSeparableAlgebra.of_retract {A C : Type*} [CommSemiring A] [CommSemiring C]
    [Algebra R A] [Algebra R C] [IsSeparableAlgebra R C] (α : A →ₐ[R] C) (β : C →ₐ[R] A)
    (hβα : β.comp α = AlgHom.id R A) : IsSeparableAlgebra R A := by
  have heC := isSeparabilityIdempotent_separabilityIdempotent R C
  refine ⟨⟨Algebra.TensorProduct.map β β (separabilityIdempotent R C), ?_, fun a ↦ ?_⟩⟩
  · rw [Algebra.TensorProduct.lmul'_map_self, heC.1, map_one]
  · have ha : β (α a) = a := DFunLike.congr_fun hβα a
    rw [show (a ⊗ₜ[R] (1 : A)) = Algebra.TensorProduct.map β β (α a ⊗ₜ[R] 1) by simp [ha],
      show ((1 : A) ⊗ₜ[R] a) = Algebra.TensorProduct.map β β (1 ⊗ₜ[R] α a) by simp [ha],
      ← map_mul, ← map_mul, heC.2 (α a)]

/-- Separability is transported along `R`-algebra equivalences. -/
theorem IsSeparableAlgebra.of_equiv {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra R T] [IsSeparableAlgebra R S] (e : S ≃ₐ[R] T) : IsSeparableAlgebra R T :=
  IsSeparableAlgebra.of_retract e.symm.toAlgHom e.toAlgHom (AlgHom.ext e.apply_symm_apply)

/-- `R`-algebra equivalences preserve `Algebra.IsSeparableAlgebra`. -/
theorem isSeparableAlgebra_iff_of_equiv {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra R T] (e : S ≃ₐ[R] T) : IsSeparableAlgebra R S ↔ IsSeparableAlgebra R T :=
  ⟨fun _ ↦ IsSeparableAlgebra.of_equiv e, fun _ ↦ IsSeparableAlgebra.of_equiv e.symm⟩

/-- **Base change**: if `S` is separable over `R`, then `A ⊗[R] S` is separable over `A`. -/
instance instIsSeparableAlgebraBaseChange {S : Type*} [CommSemiring S] [Algebra R S]
    (A : Type*) [CommSemiring A] [Algebra R A] [IsSeparableAlgebra R S] :
    IsSeparableAlgebra A (A ⊗[R] S) := by
  let e := separabilityIdempotent R S
  have he := isSeparabilityIdempotent_separabilityIdempotent R S
  let φ : S ⊗[R] S →+* (A ⊗[R] S) ⊗[A] (A ⊗[R] S) :=
    (Algebra.TensorProduct.cancelBaseChange R A A (A ⊗[R] S) S).symm.toAlgHom.toRingHom.comp
      ((Algebra.TensorProduct.assoc R R R A S S).symm.toAlgHom.toRingHom.comp
        Algebra.TensorProduct.includeRight.toRingHom)
  have hlmul : (Algebra.TensorProduct.lmul' A (S := A ⊗[R] S)).toRingHom.comp φ =
      Algebra.TensorProduct.includeRight.toRingHom.comp
        (Algebra.TensorProduct.lmul' R (S := S)).toRingHom := by
    apply Algebra.TensorProduct.ringHom_ext <;> ext s <;> simp [φ]
  refine ⟨⟨φ e, ?_, fun z ↦ ?_⟩⟩
  · have h1 : Algebra.TensorProduct.lmul' A (φ e) = 1 ⊗ₜ[R] Algebra.TensorProduct.lmul' R e :=
      RingHom.congr_fun hlmul e
    rw [h1, he.1, Algebra.TensorProduct.one_def]
  · induction z using TensorProduct.inductionOn with
    | tmul a s =>
      have hb : (1 : A ⊗[R] S) ⊗ₜ[A] (a ⊗ₜ[R] s) =
          ((a ⊗ₜ[R] (1 : S)) ⊗ₜ[A] (1 : A ⊗[R] S)) * ((1 : A ⊗[R] S) ⊗ₜ[A] (1 ⊗ₜ[R] s)) := by
        calc (1 : A ⊗[R] S) ⊗ₜ[A] (a ⊗ₜ[R] s)
              = (1 : A ⊗[R] S) ⊗ₜ[A] (a • (1 ⊗ₜ[R] s)) := by simp [TensorProduct.smul_tmul']
          _ = (a • (1 : A ⊗[R] S)) ⊗ₜ[A] (1 ⊗ₜ[R] s) := by
                rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          _ = ((a ⊗ₜ[R] (1 : S)) ⊗ₜ[A] (1 : A ⊗[R] S)) * ((1 : A ⊗[R] S) ⊗ₜ[A] (1 ⊗ₜ[R] s)) := by
                simp [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
      rw [show (a ⊗ₜ[R] s) ⊗ₜ[A] (1 : A ⊗[R] S) = ((a ⊗ₜ[R] (1 : S)) ⊗ₜ[A] (1 : A ⊗[R] S)) *
          ((1 ⊗ₜ[R] s) ⊗ₜ[A] (1 : A ⊗[R] S)) by simp, hb, mul_assoc, mul_assoc]; congr 1
      change φ (s ⊗ₜ[R] 1) * φ e = φ (1 ⊗ₜ[R] s) * φ e
      rw [← map_mul, ← map_mul, he.2 s]
    | add _ _ hx hy => rw [TensorProduct.add_tmul, add_mul, TensorProduct.tmul_add, add_mul, hx, hy]

variable (R) in
/-- **Transitivity**: if `S` is separable over `R` and `T` is separable over `S` in `R → S → T`,
then `T` is separable over `R`. -/
theorem IsSeparableAlgebra.trans (S T : Type*) [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [IsSeparableAlgebra R S] [IsSeparableAlgebra S T] : IsSeparableAlgebra R T := by
  let ι : S →ₐ[R] T := IsScalarTower.toAlgHom R S T
  have heS := isSeparabilityIdempotent_separabilityIdempotent R S
  have heT := isSeparabilityIdempotent_separabilityIdempotent S T
  let eS' : T ⊗[R] T := Algebra.TensorProduct.map ι ι (separabilityIdempotent R S)
  have heS'_comm (s : S) : (algebraMap S T s ⊗ₜ[R] (1 : T)) * eS' =
      ((1 : T) ⊗ₜ[R] algebraMap S T s) * eS' := by
    simpa [eS', ι] using congrArg (Algebra.TensorProduct.map ι ι) (heS.2 s)
  let f : T →+ T →+ T ⊗[R] T :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (x ⊗ₜ[R] y) * eS'
          map_zero' := by simp
          map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add, add_mul] }
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp [TensorProduct.add_tmul, add_mul] }
  let Ψ : T ⊗[S] T →+ T ⊗[R] T := TensorProduct.liftAddHom f fun s x y ↦ by
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Algebra.smul_def]
    calc ((algebraMap S T s * x) ⊗ₜ[R] y) * eS'
          = (x ⊗ₜ[R] y) * ((algebraMap S T s ⊗ₜ[R] 1) * eS') := by
              rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm x]
      _ = (x ⊗ₜ[R] (algebraMap S T s * y)) * eS' := by
              rw [heS'_comm, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm y]
  have hΨ (x y : T) : Ψ (x ⊗ₜ[S] y) = (x ⊗ₜ[R] y) * eS' := TensorProduct.liftAddHom_tmul _ _ x y
  have hmul (u v : T) (z : T ⊗[S] T) : (u ⊗ₜ[R] v) * Ψ z = Ψ ((u ⊗ₜ[S] v) * z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [hΨ, Algebra.TensorProduct.tmul_mul_tmul, hΨ, ← mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul]
    | add _ _ h₁ h₂ => rw [map_add, mul_add, mul_add, map_add, h₁, h₂]
  refine ⟨⟨Ψ (separabilityIdempotent S T), ?_, fun t ↦ by rw [hmul, heT.2 t, ← hmul]⟩⟩
  suffices ∀ z : T ⊗[S] T,
      Algebra.TensorProduct.lmul' R (Ψ z) = Algebra.TensorProduct.lmul' S z by rw [this, heT.1]
  intro z; induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [hΨ, map_mul, Algebra.TensorProduct.lmul'_map_self, heS.1, map_one, mul_one,
      Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

private theorem map_isSeparabilityIdempotent_parts {A B : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (ι : A →ₗ[R] B) (π : B →ₐ[R] A)
    (hmul : ∀ x y : A, ι x * ι y = ι (x * y)) (hsmul : ∀ s : B, ∀ x : A, s * ι x = ι (π s * x))
    {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R e) :
    Algebra.TensorProduct.lmul' R (_root_.TensorProduct.map ι ι e) = ι 1 ∧
      ∀ s : B, (s ⊗ₜ[R] (1 : B)) * _root_.TensorProduct.map ι ι e =
        ((1 : B) ⊗ₜ[R] s) * _root_.TensorProduct.map ι ι e := by
  have hlmul (z : A ⊗[R] A) : Algebra.TensorProduct.lmul' R (_root_.TensorProduct.map ι ι z) =
      ι (Algebra.TensorProduct.lmul' R z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [hmul]
    | add _ _ hx hy => simp [hx, hy]
  have htmul (b₁ b₂ : B) (z : A ⊗[R] A) : (b₁ ⊗ₜ[R] b₂) * _root_.TensorProduct.map ι ι z =
      _root_.TensorProduct.map ι ι ((π b₁ ⊗ₜ[R] π b₂) * z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul, hsmul]
    | add _ _ hx hy => simp [mul_add, hx, hy]
  exact ⟨by rw [hlmul, he.1], fun s ↦ by rw [htmul, htmul, map_one, he.2 (π s)]⟩

/-- Finite products of separable `R`-algebras are separable over `R`. -/
instance instIsSeparableAlgebraPi {κ : Type*} [Finite κ] (A : κ → Type*)
    [∀ i, CommSemiring (A i)] [∀ i, Algebra R (A i)] [∀ i, IsSeparableAlgebra R (A i)] :
    IsSeparableAlgebra R (∀ i, A i) := by
  classical
  cases nonempty_fintype κ
  let ι (i : κ) : A i →ₗ[R] ∀ j, A j := LinearMap.single R A i
  have h (i : κ) := map_isSeparabilityIdempotent_parts (ι i) (Pi.evalAlgHom R A i)
    (fun _ _ ↦ by simp [ι, Pi.single_mul])
    (fun s x ↦ by
      ext j; by_cases hj : j = i
      · subst hj; simp [ι]
      · simp [ι, Pi.single_eq_of_ne hj])
    (isSeparabilityIdempotent_separabilityIdempotent R (A i))
  refine ⟨⟨∑ i : κ, _root_.TensorProduct.map (ι i) (ι i) (separabilityIdempotent R (A i)),
    ?_, fun s ↦ by simp_rw [Finset.mul_sum, (h _).2 s]⟩⟩
  rw [map_sum]; simp_rw [(h _).1]; ext j; simp [ι, Finset.sum_apply]

/-- Binary products of separable `R`-algebras are separable over `R`. -/
instance instIsSeparableAlgebraProd {S₁ S₂ : Type*} [CommSemiring S₁] [CommSemiring S₂]
    [Algebra R S₁] [Algebra R S₂] [IsSeparableAlgebra R S₁] [IsSeparableAlgebra R S₂] :
    IsSeparableAlgebra R (S₁ × S₂) := by
  have h₁ := map_isSeparabilityIdempotent_parts (LinearMap.inl R S₁ S₂) (AlgHom.fst R S₁ S₂)
    (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp)
    (isSeparabilityIdempotent_separabilityIdempotent R S₁)
  have h₂ := map_isSeparabilityIdempotent_parts (LinearMap.inr R S₁ S₂) (AlgHom.snd R S₁ S₂)
    (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp)
    (isSeparabilityIdempotent_separabilityIdempotent R S₂)
  refine ⟨⟨_root_.TensorProduct.map (LinearMap.inl R S₁ S₂) (LinearMap.inl R S₁ S₂)
      (separabilityIdempotent R S₁) +
    _root_.TensorProduct.map (LinearMap.inr R S₁ S₂) (LinearMap.inr R S₁ S₂)
      (separabilityIdempotent R S₂),
    by rw [map_add, h₁.1, h₂.1]; ext <;> simp, fun s ↦ by rw [mul_add, mul_add, h₁.2 s, h₂.2 s]⟩⟩

end FunctorialPermanence

section FormallyUnramified

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- Every separable commutative `R`-algebra is formally unramified over `R`. -/
instance IsSeparableAlgebra.formallyUnramified [IsSeparableAlgebra R S] :
    Algebra.FormallyUnramified R S := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ J hJ g₁ g₂ hfg
  let e := separabilityIdempotent R S
  have he := isSeparabilityIdempotent_separabilityIdempotent R S
  have hmem : Algebra.TensorProduct.productMap g₁ g₂ (1 - e) ∈ J :=
    Algebra.TensorProduct.productMap_mem_of_comp_eq (by rw [map_sub, map_one, he.1, sub_self]) J hfg
  have hzero : Algebra.TensorProduct.productMap g₁ g₂ (1 - e) = 0 := by
    rw [← Ideal.mem_bot, ← hJ, ← (he.isIdempotentElem_one_sub.map _).eq, ← pow_two]
    exact Ideal.pow_mem_pow hmem 2
  have hone : Algebra.TensorProduct.productMap g₁ g₂ e = 1 :=
    (sub_eq_zero.mp (by rwa [map_sub, map_one] at hzero)).symm
  ext s
  calc g₁ s = Algebra.TensorProduct.productMap g₁ g₂ ((s ⊗ₜ[R] (1 : S)) * e) := by
        rw [map_mul, hone, mul_one, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
    _ = g₂ s := by
        rw [he.2 s, map_mul, hone, mul_one, Algebra.TensorProduct.productMap_apply_tmul, map_one,
          one_mul]

/-- For `S` essentially of finite type over `R`, `S` is separable iff `S` is formally unramified. -/
theorem isSeparableAlgebra_iff_formallyUnramified [Algebra.EssFiniteType R S] :
    IsSeparableAlgebra R S ↔ Algebra.FormallyUnramified R S :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ ⟨⟨Algebra.FormallyUnramified.elem R S,
    Algebra.FormallyUnramified.lmul_elem,
    fun s ↦ (Algebra.FormallyUnramified.one_tmul_mul_elem (R := R) (S := S) s).symm⟩⟩⟩

/-- Under `[Algebra.EssFiniteType R S]`, `separabilityIdempotent R S` equals `elem R S`. -/
theorem separabilityIdempotent_eq_elem [Algebra.EssFiniteType R S] [IsSeparableAlgebra R S] :
    separabilityIdempotent R S = Algebra.FormallyUnramified.elem R S :=
  (IsSeparabilityIdempotent.eq_separabilityIdempotent ⟨Algebra.FormallyUnramified.lmul_elem,
    fun s ↦ (Algebra.FormallyUnramified.one_tmul_mul_elem (R := R) (S := S) s).symm⟩).symm

end FormallyUnramified

/-! ### 3. Villamayor--Zelinsky Automatic Finiteness and Finite Projective Étale Algebras -/

/-- **Villamayor--Zelinsky theorem**: every projective separable commutative `R`-algebra `S` is
automatically finitely generated as an `R`-module. -/
theorem IsSeparableAlgebra.finite_of_projective (R S : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] [Module.Projective R S] [IsSeparableAlgebra R S] : Module.Finite R S := by
  classical
  have he := isSeparabilityIdempotent_separabilityIdempotent R S
  obtain ⟨n, u, v, he_eq⟩ := TensorProduct.exists_sum_tmul_eq (separabilityIdempotent R S)
  rw [he_eq] at he; obtain ⟨σ, hσ⟩ := Module.projective_def.mp ‹Module.Projective R S›
  let f (x : S) : S →ₗ[R] R := (FunLike.evalLinearMap R (S →₀ R) x).comp σ
  have hintertwine (φ : S →ₗ[R] R) (s : S) :
      ∑ k : Fin n, φ (s * u k) • v k = s * ∑ k : Fin n, φ (u k) • v k := by
    let g : S ⊗[R] S →ₗ[R] S := (_root_.TensorProduct.lid R S).toLinearMap ∘ₗ φ.rTensor S
    have hg₁ : g ((s ⊗ₜ[R] (1 : S)) * ∑ k : Fin n, u k ⊗ₜ[R] v k) =
        ∑ k : Fin n, φ (s * u k) • v k := by
      rw [Finset.mul_sum, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [g]
    have hg₂ : g (((1 : S) ⊗ₜ[R] s) * ∑ k : Fin n, u k ⊗ₜ[R] v k) =
        s * ∑ k : Fin n, φ (u k) • v k := by
      rw [Finset.mul_sum, map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [g]
    rw [← hg₁, he.2 s, hg₂]
  let J : Finset S := Finset.univ.biUnion fun k : Fin n ↦ (σ (u k)).support
  have hsum_J (k : Fin n) : ∑ x ∈ J, f x (u k) • x = u k := by
    conv_rhs => rw [← show (σ (u k)).sum (fun x r ↦ r • x) = u k by
      simpa [Finsupp.linearCombination_apply] using hσ (u k)]
    rw [Finsupp.sum]
    exact (Finset.sum_subset (Finset.subset_biUnion_of_mem (fun k ↦ (σ (u k)).support)
      (Finset.mem_univ k)) fun x _ hx ↦ by simp [f, Finsupp.notMem_support_iff.mp hx]).symm
  have hone : ∑ x ∈ J, (∑ k : Fin n, f x (u k) • v k) * x = 1 := by
    calc ∑ x ∈ J, (∑ k : Fin n, f x (u k) • v k) * x
          = ∑ k : Fin n, v k * ∑ x ∈ J, f x (u k) • x := by
              simp_rw [Finset.sum_mul, smul_mul_assoc]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul_comm]
      _ = Algebra.TensorProduct.lmul' R (∑ k : Fin n, u k ⊗ₜ[R] v k) := by
            simp_rw [hsum_J]; rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
      _ = 1 := he.1
  refine ⟨⟨Finset.univ.biUnion fun k : Fin n ↦ J.image (fun x ↦ v k * x), ?_⟩⟩
  rw [← top_le_iff]; rintro s -
  have hs : s = ∑ x ∈ J, ∑ k : Fin n, f x (s * u k) • (v k * x) := by
    calc s = ∑ x ∈ J, (s * ∑ k : Fin n, f x (u k) • v k) * x := by
            conv_lhs => rw [← mul_one s, ← hone, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
      _ = ∑ x ∈ J, ∑ k : Fin n, f x (s * u k) • (v k * x) := Finset.sum_congr rfl fun x _ ↦ by
            rw [← hintertwine (f x) s, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ smul_mul_assoc _ _ _
  rw [hs]
  refine Submodule.sum_mem _ fun x hx ↦ Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (by simp only [Finset.coe_biUnion, Finset.coe_univ,
    Set.biUnion_univ, Finset.coe_image, Set.mem_iUnion, Set.mem_image]; exact ⟨k, x, hx, rfl⟩)

/-- Every projective separable algebra `S` over a commutative ring `R` is étale over `R`. -/
theorem IsSeparableAlgebra.etale_of_projective (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Projective R S] [IsSeparableAlgebra R S] : Algebra.Etale R S := by
  have := IsSeparableAlgebra.finite_of_projective R S
  have := Module.finitePresentation_of_projective R S
  exact Algebra.Etale.of_formallyUnramified_of_flat

/-- Over a commutative ring, `S` is projective and separable iff module-finite and étale. -/
theorem projective_and_isSeparableAlgebra_iff_finite_and_etale (R S : Type*) [CommRing R]
    [CommRing S] [Algebra R S] :
    Module.Projective R S ∧ IsSeparableAlgebra R S ↔ Module.Finite R S ∧ Algebra.Etale R S := by
  refine ⟨fun ⟨_, _⟩ ↦ ⟨IsSeparableAlgebra.finite_of_projective R S,
    IsSeparableAlgebra.etale_of_projective R S⟩, fun ⟨_, _⟩ ↦ ?_⟩
  have := Module.FinitePresentation.of_finite_of_finitePresentation R S
  have : Module.Projective R S := Module.Flat.projective_of_finitePresentation
  exact ⟨inferInstance, (isSeparableAlgebra_iff_formallyUnramified R S).mpr inferInstance⟩

section FiniteProjective

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S] [Module.Projective R S]

/-- **Five-way characterization of finite projective étale algebras**: étaleness, unramifiedness,
formal unramifiedness, separability, and bijectivity of `projectiveTraceForm` are equivalent. -/
theorem tfae_etale_of_finite_of_projective :
    List.TFAE [Algebra.Etale R S, Algebra.Unramified R S, Algebra.FormallyUnramified R S,
      Algebra.IsSeparableAlgebra R S, Function.Bijective (Algebra.projectiveTraceForm R S)] := by
  have := Module.finitePresentation_of_projective R S
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 ↔ 4 := (isSeparableAlgebra_iff_formallyUnramified R S).symm
  tfae_have 3 → 1 := fun _ ↦ Algebra.Etale.of_formallyUnramified_of_flat
  tfae_have 1 ↔ 5 := Algebra.etale_iff_projectiveTraceForm_bijective
  tfae_finish

/-- On a finite projective étale `R`-algebra, `projectiveTrace R S` is symmetric Frobenius. -/
theorem isSymmetricFrobeniusFunctional_projectiveTrace [Algebra.Etale R S] :
    (Algebra.projectiveTrace R S).IsSymmetricFrobeniusFunctional := by
  have hbij := Algebra.etale_iff_projectiveTraceForm_bijective.mp ‹Algebra.Etale R S›
  refine ⟨LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩,
    fun _ _ ↦ by rw [mul_comm]⟩
  · exact hbij.1 (LinearMap.ext fun b ↦ by simpa using ha b)
  · exact hbij.1 (LinearMap.ext fun a ↦ by simpa [mul_comm] using hb a)

/-- On a finite projective étale `R`-algebra, `Algebra.projectiveTraceForm R S` is a perfect
pairing (giving canonical self-duality `S ≃ₗ[R] Module.Dual R S` via `LinearMap.toPerfPair`). -/
instance isPerfPair_projectiveTraceForm [Algebra.Etale R S] :
    (Algebra.projectiveTraceForm R S).IsPerfPair where
  bijective_left := Algebra.etale_iff_projectiveTraceForm_bijective.mp inferInstance
  bijective_right := by
    have hflip : LinearMap.flip (Algebra.projectiveTraceForm R S) =
        Algebra.projectiveTraceForm R S := by
      ext x y
      exact Algebra.projectiveTraceForm_isSymm.eq y x
    rw [hflip]
    exact Algebra.etale_iff_projectiveTraceForm_bijective.mp inferInstance

/-- On a finite projective étale `R`-algebra, `(LinearMap.mul R S).compr₂ (projectiveTrace R S)`
is a perfect pairing, enabling `LinearMap.frobeniusCoalgebra` and `LinearMap.traceDualBasis`. -/
instance isPerfPair_mul_compr₂_projectiveTrace [Algebra.Etale R S] :
    ((LinearMap.mul R S).compr₂ (Algebra.projectiveTrace R S)).IsPerfPair := by
  have h : (LinearMap.mul R S).compr₂ (Algebra.projectiveTrace R S) =
      Algebra.projectiveTraceForm R S := by
    ext x y
    simp [Algebra.projectiveTraceForm_apply]
  rw [h]
  infer_instance

/-- **Characteristic-free projective Casimir contraction**: on a finite projective étale
`R`-algebra `S`, the Frobenius handle element `Coalgebra.handleElem R S` of
`(Algebra.projectiveTrace R S).frobeniusCoalgebra` equals `1`. -/
theorem handleElem_frobeniusCoalgebra_projectiveTrace [Algebra.Etale R S] :
    let _ : Coalgebra R S := (Algebra.projectiveTrace R S).frobeniusCoalgebra
    Coalgebra.handleElem R S = 1 := by
  let _ : Coalgebra R S := (Algebra.projectiveTrace R S).frobeniusCoalgebra
  change Coalgebra.handleElem R S = 1
  let ε := Algebra.projectiveTrace R S
  let p := Algebra.projectiveTraceForm R S
  apply p.toPerfPair.injective
  ext y
  rw [LinearMap.toPerfPair_apply, LinearMap.toPerfPair_apply, Algebra.projectiveTraceForm_apply,
    Algebra.projectiveTraceForm_apply, one_mul]
  let φ : S ⊗[R] S →ₗ[R] Module.Dual R S ⊗[R] S :=
    _root_.TensorProduct.map p.toPerfPair.toLinearMap (LinearMap.mulLeft R y) ∘ₗ
      (_root_.TensorProduct.comm R S S).toLinearMap
  have hdual : dualTensorHom R S S (φ (Coalgebra.comul (R := R) (1 : S))) = Algebra.lmul R S y := by
    ext x
    apply p.toPerfPair.injective
    ext u
    rw [LinearMap.toPerfPair_apply, LinearMap.toPerfPair_apply, Algebra.projectiveTraceForm_apply,
      Algebra.projectiveTraceForm_apply]
    have hstep (z : S ⊗[R] S) :
        ε (dualTensorHom R S S (φ z) x * u) = ε.traceTensorEquiv z ((u * y) ⊗ₜ[R] x) := by
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        simp [φ, ε, p, LinearMap.traceTensorEquiv_tmul, Algebra.projectiveTraceForm_apply,
          mul_left_comm, mul_comm]
      | add z₁ z₂ h₁ h₂ => simp [map_add, add_mul, h₁, h₂]
    rw [hstep, LinearMap.traceTensorEquiv_frobeniusCoalgebra_comul]
    simp [ε, mul_left_comm, mul_comm]
  have htrace := congrArg (LinearMap.projectiveTrace R S) hdual
  rw [LinearMap.projectiveTrace_dualTensorHom] at htrace
  have hcontract (z : S ⊗[R] S) :
      contractLeft R S (φ z) = ε (LinearMap.mul' R S z * y) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp [φ, ε, p, Algebra.projectiveTraceForm_apply, mul_left_comm, mul_comm]
    | add z₁ z₂ h₁ h₂ => simp [map_add, add_mul, h₁, h₂]
  rw [hcontract, ← Coalgebra.handleElem_def, ← Algebra.projectiveTrace_apply] at htrace
  exact htrace

/-- **Characteristic-free projective Casimir separability**: on a finite projective étale
`R`-algebra `S`, the Frobenius comultiplication of `1` is a separability idempotent. -/
theorem isSeparabilityIdempotent_comul_one_frobeniusCoalgebra [Algebra.Etale R S] :
    let _ : Coalgebra R S := (Algebra.projectiveTrace R S).frobeniusCoalgebra
    IsSeparabilityIdempotent R (Coalgebra.comul (R := R) (1 : S)) := by
  let _ : Coalgebra R S := (Algebra.projectiveTrace R S).frobeniusCoalgebra
  change IsSeparabilityIdempotent R (Coalgebra.comul (R := R) (1 : S))
  refine ⟨?_, fun s ↦ ?_⟩
  · have hmul (z : S ⊗[R] S) : Algebra.TensorProduct.lmul' R z = LinearMap.mul' R S z := by
      induction z using TensorProduct.inductionOn with
      | tmul a b => simp
      | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
    rw [hmul, ← Coalgebra.handleElem_def]
    exact handleElem_frobeniusCoalgebra_projectiveTrace R S
  · have hleft (z : S ⊗[R] S) :
        (s ⊗ₜ[R] (1 : S)) * z = (LinearMap.rTensor S (LinearMap.mulLeft R s)) z := by
      induction z using TensorProduct.inductionOn with
      | tmul a b => simp
      | add z₁ z₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
    have hright (z : S ⊗[R] S) :
        ((1 : S) ⊗ₜ[R] s) * z = (LinearMap.lTensor S (LinearMap.mulRight R s)) z := by
      induction z using TensorProduct.inductionOn with
      | tmul a b => simp [mul_comm]
      | add z₁ z₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
    rw [hleft, hright, ← LinearMap.frobeniusCoalgebra_comul_mul_left,
      ← LinearMap.frobeniusCoalgebra_comul_mul_right, mul_one, one_mul]

/-- The Frobenius comultiplication of `1` equals `Algebra.separabilityIdempotent R S`. -/
theorem comul_one_frobeniusCoalgebra_eq_separabilityIdempotent [Algebra.Etale R S]
    [IsSeparableAlgebra R S] :
    let _ : Coalgebra R S := (Algebra.projectiveTrace R S).frobeniusCoalgebra
    Coalgebra.comul (R := R) (1 : S) = separabilityIdempotent R S :=
  (isSeparabilityIdempotent_comul_one_frobeniusCoalgebra R S).eq_separabilityIdempotent

/-- The Frobenius comultiplication of `1` equals `Algebra.FormallyUnramified.elem R S`. -/
theorem comul_one_frobeniusCoalgebra_eq_elem [Algebra.Etale R S] :
    let _ : Coalgebra R S := (Algebra.projectiveTrace R S).frobeniusCoalgebra
    Coalgebra.comul (R := R) (1 : S) = Algebra.FormallyUnramified.elem R S := by
  let _ : Coalgebra R S := (Algebra.projectiveTrace R S).frobeniusCoalgebra
  let _ : IsSeparableAlgebra R S :=
    (isSeparableAlgebra_iff_formallyUnramified R S).mpr inferInstance
  change Coalgebra.comul (R := R) (1 : S) = Algebra.FormallyUnramified.elem R S
  rw [comul_one_frobeniusCoalgebra_eq_separabilityIdempotent R S, separabilityIdempotent_eq_elem]

end FiniteProjective

/-! ### 4. Characteristic-Free Trace--Casimir Formula for Finite Free Étale Algebras -/

section FiniteFree

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S] [Module.Free R S] [Algebra.Etale R S]

/-- On a finite free étale `R`-algebra, `(LinearMap.mul R S).compr₂ (Algebra.trace R S)` is a
perfect pairing, enabling `LinearMap.traceDualBasis` and `LinearMap.casimir`. -/
instance isPerfPair_mul_compr₂_trace_of_etale :
    ((LinearMap.mul R S).compr₂ (Algebra.trace R S)).IsPerfPair := by
  have h : (LinearMap.mul R S).compr₂ (Algebra.trace R S) = Algebra.projectiveTraceForm R S := by
    ext x y
    simp [Algebra.projectiveTraceForm_apply, Algebra.projectiveTrace_eq_trace]
  rw [h]
  infer_instance

/-- On a finite free étale `R`-algebra, `Algebra.traceForm R S` is a perfect pairing. -/
instance isPerfPair_traceForm_of_etale : (Algebra.traceForm R S).IsPerfPair := by
  rw [← Algebra.projectiveTraceForm_eq_traceForm]
  infer_instance

/-- For a finite free étale `R`-algebra, `(Algebra.projectiveTraceForm R S).casimir` coincides with
the Frobenius comultiplication of `1`. -/
theorem casimir_projectiveTraceForm_eq_comul_one :
    let _ : Coalgebra R S := (Algebra.projectiveTrace R S).frobeniusCoalgebra
    (Algebra.projectiveTraceForm R S).casimir = Coalgebra.comul (R := R) (1 : S) := by
  classical
  let _ : Coalgebra R S := (Algebra.projectiveTrace R S).frobeniusCoalgebra
  have _ : Coalgebra.IsFrobenius R S := (Algebra.projectiveTrace R S).frobeniusCoalgebra_isFrobenius
  change (Algebra.projectiveTraceForm R S).casimir = Coalgebra.comul (R := R) (1 : S)
  let b := Module.Free.chooseBasis R S
  rw [LinearMap.casimir_eq_sum_tmul_leftDualBasis _ b,
    Coalgebra.IsFrobenius.comul_one_eq_sum_traceDualBasis b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  apply (Algebra.projectiveTraceForm R S).toPerfPair.injective
  ext y
  rw [LinearMap.toPerfPair_apply, LinearMap.toPerfPair_apply,
    LinearMap.apply_leftDualBasis_eq_repr, Algebra.projectiveTraceForm_apply,
    ← LinearMap.frobeniusCoalgebra_counit (Algebra.projectiveTrace R S),
    LinearMap.traceDualBasis_mul]

/-- Multiplication sends `(Algebra.projectiveTraceForm R S).casimir` to `1`. -/
@[simp, grind =]
theorem lmul'_casimir_projectiveTraceForm :
    Algebra.TensorProduct.lmul' R (Algebra.projectiveTraceForm R S).casimir = 1 := by
  rw [casimir_projectiveTraceForm_eq_comul_one R S]
  exact (isSeparabilityIdempotent_comul_one_frobeniusCoalgebra R S).1

/-- **Characteristic-free Casimir separability**: `(Algebra.projectiveTraceForm R S).casimir` is a
separability idempotent. -/
theorem isSeparabilityIdempotent_casimir_projectiveTraceForm :
    IsSeparabilityIdempotent R (Algebra.projectiveTraceForm R S).casimir := by
  rw [casimir_projectiveTraceForm_eq_comul_one R S]
  exact isSeparabilityIdempotent_comul_one_frobeniusCoalgebra R S

/-- `(Algebra.projectiveTraceForm R S).casimir` equals `Algebra.separabilityIdempotent R S`. -/
theorem casimir_projectiveTraceForm_eq_separabilityIdempotent [IsSeparableAlgebra R S] :
    (Algebra.projectiveTraceForm R S).casimir = separabilityIdempotent R S :=
  (isSeparabilityIdempotent_casimir_projectiveTraceForm R S).eq_separabilityIdempotent

/-- `(Algebra.projectiveTraceForm R S).casimir` equals `Algebra.FormallyUnramified.elem R S`. -/
theorem casimir_projectiveTraceForm_eq_elem :
    (Algebra.projectiveTraceForm R S).casimir = Algebra.FormallyUnramified.elem R S := by
  rw [casimir_projectiveTraceForm_eq_comul_one R S]
  exact comul_one_frobeniusCoalgebra_eq_elem R S

/-- `((LinearMap.mul R S).compr₂ (Algebra.trace R S)).casimir` coincides with
`(Algebra.projectiveTraceForm R S).casimir`. -/
theorem casimir_mul_compr₂_trace_eq_casimir_projectiveTraceForm :
    ((LinearMap.mul R S).compr₂ (Algebra.trace R S)).casimir =
      (Algebra.projectiveTraceForm R S).casimir := by
  congr 1
  ext x y
  simp [Algebra.projectiveTraceForm_apply, Algebra.projectiveTrace_eq_trace]

end FiniteFree

end Algebra

namespace Module.Basis

section TraceCasimir

variable {ι R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S] [Module.Free R S] [Algebra.Etale R S] [Fintype ι] (b : Module.Basis ι R S)

/-- **Characteristic-free Casimir contraction**: for any finite `R`-basis `b` of an étale
`R`-algebra `S`, `∑ i, b i * ((Algebra.trace R S).traceDualBasis b) i = 1`. -/
theorem sum_mul_traceDualBasis :
    ∑ i : ι, b i * ((Algebra.trace R S).traceDualBasis b) i = 1 := by
  let _ : Coalgebra R S := (Algebra.projectiveTrace R S).frobeniusCoalgebra
  have _ : Coalgebra.IsFrobenius R S := (Algebra.projectiveTrace R S).frobeniusCoalgebra_isFrobenius
  have h : Coalgebra.handleElem R S = 1 :=
    Algebra.handleElem_frobeniusCoalgebra_projectiveTrace R S
  rw [Coalgebra.handleElem_eq_sum_mul_traceDualBasis b] at h
  simpa only [LinearMap.frobeniusCoalgebra_counit, Algebra.projectiveTrace_eq_trace] using h

/-- **Characteristic-free Casimir separability in basis coordinates**:
`∑ i, b i ⊗ₜ[R] ((Algebra.trace R S).traceDualBasis b) i` is a separability idempotent. -/
theorem isSeparabilityIdempotent_sum_tmul_traceDualBasis :
    Algebra.IsSeparabilityIdempotent R
      (∑ i : ι, b i ⊗ₜ[R] ((Algebra.trace R S).traceDualBasis b) i) := by
  let _ : Coalgebra R S := (Algebra.projectiveTrace R S).frobeniusCoalgebra
  have _ : Coalgebra.IsFrobenius R S := (Algebra.projectiveTrace R S).frobeniusCoalgebra_isFrobenius
  have h : Algebra.IsSeparabilityIdempotent R (Coalgebra.comul (R := R) (1 : S)) :=
    Algebra.isSeparabilityIdempotent_comul_one_frobeniusCoalgebra R S
  rw [Coalgebra.IsFrobenius.comul_one_eq_sum_traceDualBasis b] at h
  simpa only [LinearMap.frobeniusCoalgebra_counit, Algebra.projectiveTrace_eq_trace] using h

/-- `∑ i, b i ⊗ₜ[R] ((Algebra.trace R S).traceDualBasis b) i` equals
`Algebra.separabilityIdempotent R S` (and hence is independent of `b`). -/
theorem sum_tmul_traceDualBasis_eq_separabilityIdempotent [Algebra.IsSeparableAlgebra R S] :
    ∑ i : ι, b i ⊗ₜ[R] ((Algebra.trace R S).traceDualBasis b) i =
      Algebra.separabilityIdempotent R S :=
  b.isSeparabilityIdempotent_sum_tmul_traceDualBasis.eq_separabilityIdempotent

/-- `∑ i, b i ⊗ₜ[R] ((Algebra.trace R S).traceDualBasis b) i` equals
`Algebra.FormallyUnramified.elem R S`. -/
theorem sum_tmul_traceDualBasis_eq_elem :
    ∑ i : ι, b i ⊗ₜ[R] ((Algebra.trace R S).traceDualBasis b) i =
      Algebra.FormallyUnramified.elem R S := by
  let _ : Algebra.IsSeparableAlgebra R S :=
    ⟨⟨_, b.isSeparabilityIdempotent_sum_tmul_traceDualBasis⟩⟩
  rw [b.sum_tmul_traceDualBasis_eq_separabilityIdempotent, Algebra.separabilityIdempotent_eq_elem]

end TraceCasimir

end Module.Basis

/-! ### 5. Domain-Authentic Non-Vacuity and Sharpness Witnesses -/

namespace Zsqrtd

@[simp]
theorem trace_int_apply (d : ℤ) (z : ℤ√d) : Algebra.trace ℤ (ℤ√d) z = 2 * z.re := by
  rw [Algebra.trace_eq_matrix_trace (Zsqrtd.basis d), Matrix.trace_fin_two]
  have h (i : Fin 2) : (Algebra.leftMulMatrix (Zsqrtd.basis d) z) i i = z.re := by
    fin_cases i <;>
      simp [Algebra.leftMulMatrix_eq_repr_mul, Zsqrtd.basis_zero, Zsqrtd.basis_one,
        Zsqrtd.basis_repr_apply_zero, Zsqrtd.basis_repr_apply_one]
  rw [h 0, h 1]; ring

end Zsqrtd

namespace GaussianInt

/-- **Sharpness witness (part 1)**: `projectiveTrace ℤ GaussianInt` is symmetric Frobenius. -/
theorem isSymmetricFrobeniusFunctional_projectiveTrace :
    (Algebra.projectiveTrace ℤ GaussianInt).IsSymmetricFrobeniusFunctional := by
  have hleft : ∀ z : GaussianInt,
      (∀ w, Algebra.trace ℤ GaussianInt (z * w) = 0) → z = 0 := fun z hz ↦ by
    have h1 := hz 1; have hi := hz Zsqrtd.sqrtd
    rw [mul_one, Zsqrtd.trace_int_apply] at h1; rw [Zsqrtd.trace_int_apply] at hi
    simp only [Zsqrtd.re_mul, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd, mul_zero, zero_add,
      mul_one, neg_one_mul] at hi
    ext <;> [simp only [Zsqrtd.re_zero]; simp only [Zsqrtd.im_zero]] <;> omega
  rw [Algebra.projectiveTrace_eq_trace]
  exact ⟨LinearMap.isFrobeniusFunctional_iff.mpr
    ⟨hleft, fun z hz ↦ hleft z fun w ↦ by rw [mul_comm, hz]⟩, fun _ _ ↦ by rw [mul_comm]⟩

/-- **Sharpness witness (part 2)**: `projectiveTraceForm ℤ GaussianInt` is NOT bijective. -/
theorem not_bijective_projectiveTraceForm :
    ¬ Function.Bijective (Algebra.projectiveTraceForm ℤ GaussianInt) := by
  intro hbij
  obtain ⟨z, hz⟩ := hbij.2
    { toFun := Zsqrtd.re, map_add' := Zsqrtd.re_add, map_smul' := fun _ _ ↦ by simp [zsmul_eq_mul] }
  have h1 := DFunLike.congr_fun hz 1
  simp only [Algebra.projectiveTraceForm_apply, mul_one, Algebra.projectiveTrace_eq_trace,
    Zsqrtd.trace_int_apply, LinearMap.coe_mk, AddHom.coe_mk, Zsqrtd.re_one] at h1
  omega

/-- **Frobenius vs. étale sharpness witness (part 3)**: `GaussianInt` is NOT étale over `ℤ`. -/
theorem not_etale_int : ¬ Algebra.Etale ℤ GaussianInt :=
  mt Algebra.etale_iff_projectiveTraceForm_bijective.mp not_bijective_projectiveTraceForm

end GaussianInt

namespace Algebra

/-- `ℚ` is separable over `ℤ`, yet NOT a finitely generated `ℤ`-algebra. -/
theorem isSeparableAlgebra_int_rat_and_not_finiteType :
    IsSeparableAlgebra ℤ ℚ ∧ ¬ Algebra.FiniteType ℤ ℚ := by
  refine ⟨IsSeparableAlgebra.of_isLocalization (nonZeroDivisors ℤ) ℚ, fun hft ↦ ?_⟩
  obtain ⟨s, hs⟩ := hft.out; let d : ℕ := ∏ q ∈ s, q.den
  have hd_pos : 0 < d := Finset.prod_pos fun q _ ↦ q.den_pos
  have hmem (x : ℚ) (hx : x ∈ Algebra.adjoin ℤ (s : Set ℚ)) :
      ∃ k : ℕ, ∃ z : ℤ, x * (d : ℚ) ^ k = z := by
    induction hx using Algebra.adjoin_induction with
    | mem q hq =>
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun x : ℚ ↦ x.den) hq
      have hd_eq : (d : ℚ) = (q.den : ℚ) * (m : ℚ) := by exact_mod_cast hm
      exact ⟨1, q.num * m, by rw [pow_one, hd_eq, ← mul_assoc, Rat.mul_den_eq_num]; push_cast; rfl⟩
    | algebraMap r => exact ⟨0, r, by simp⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨kx, zx, hx⟩ := hx; obtain ⟨ky, zy, hy⟩ := hy
      exact ⟨kx + ky, zx * (d : ℤ) ^ ky + zy * (d : ℤ) ^ kx, by
        push_cast; rw [pow_add]; linear_combination hx * (d : ℚ) ^ ky + hy * (d : ℚ) ^ kx⟩
    | mul x y _ _ hx hy =>
      obtain ⟨kx, zx, hx⟩ := hx; obtain ⟨ky, zy, hy⟩ := hy
      exact ⟨kx + ky, zx * zy, by
        rw [pow_add, Int.cast_mul]; linear_combination hx * (y * (d : ℚ) ^ ky) + (zx : ℚ) * hy⟩
  let p : ℕ := Nat.minFac (d + 1); have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  obtain ⟨k, z, hkz⟩ := hmem (p : ℚ)⁻¹ (by rw [hs]; trivial)
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hmul : ((d ^ k : ℕ) : ℚ) = (p : ℚ) * (z : ℚ) := by
    push_cast; rw [← hkz, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul]
  have hdvd : p ∣ d ^ k := Int.ofNat_dvd.mp ⟨z, by exact_mod_cast hmul⟩
  exact hp.ne_one (Nat.dvd_one.mp
    ((Nat.dvd_add_right (hp.dvd_of_dvd_pow hdvd)).mp (Nat.minFac_dvd (d + 1))))

/-- For any nontrivial commutative ring `R`, `R[X]` is NOT separable over `R`. -/
theorem not_isSeparableAlgebra_polynomial (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsSeparableAlgebra R R[X] := fun _ ↦
  zero_ne_one ((KaehlerDifferential.polynomialEquiv (R := R)).symm.injective
    (Subsingleton.elim (α := Ω[R[X]⁄R]) _ _))

/-- Concrete negative witness: `ℚ[X]` is not separable over `ℚ`. -/
theorem not_isSeparableAlgebra_rat_polynomial : ¬ IsSeparableAlgebra ℚ ℚ[X] :=
  not_isSeparableAlgebra_polynomial ℚ

end Algebra
