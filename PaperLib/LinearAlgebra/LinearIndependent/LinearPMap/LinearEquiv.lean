/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow
public import TauCeti.LinearAlgebra.LinearPMap.Shift

/-!
# Transport and Conjugation of Partial Linear Maps Along Linear Equivalences

This module defines the pushforward transport `PaperLib.LinearPMap.congr e₁ e₂ A` of a semilinear
partial map `A : E →ₛₗ.[σ] F` along linear equivalences `e₁ : E ≃ₗ[R] E'` and `e₂ : F ≃ₗ[S] F'`,
together with the similarity conjugation `PaperLib.LinearPMap.conj e A := congr e e A` of a partial
endomorphism `A : E →ₗ.[R] E`, and establishes their algebraic, order-theoretic, and spectral
invariants. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.LinearPMap.congr`: pushforward of a semilinear partial map `A : E →ₛₗ.[σ] F` along
  `e₁ : E ≃ₗ[R] E'` and `e₂ : F ≃ₗ[S] F'`, with domain `A.domain.comap e₁.symm.toLinearMap` and
  action `x' ↦ e₂ (A (e₁.symm x'))`.
* `PaperLib.LinearPMap.congrOrderIso`: bundled order isomorphism
  `(E →ₛₗ.[σ] F) ≃o (E' →ₛₗ.[σ] F')` induced by `congr e₁ e₂`.
* `PaperLib.LinearPMap.conj`: similarity conjugation `congr e e A` of a partial linear endomorphism
  along `e : E ≃ₗ[R] E'`.

## Main results

* `PaperLib.LinearPMap.congr_domain_eq_map`, `PaperLib.LinearPMap.congr_apply_map`,
  `PaperLib.LinearPMap.congr_refl`, `PaperLib.LinearPMap.congr_trans`,
  `PaperLib.LinearPMap.congr_symm_congr`, `PaperLib.LinearPMap.congr_le_congr_iff`,
  `PaperLib.LinearPMap.congrOrderIso_refl`, `PaperLib.LinearPMap.congrOrderIso_trans`: domain,
  intertwining evaluation, functoriality, and order-isomorphism laws for transport.
* `PaperLib.LinearPMap.congr_graph`, `PaperLib.LinearPMap.ker_congr`,
  `PaperLib.LinearPMap.range_congr`, `PaperLib.LinearPMap.inverse_congr`,
  `PaperLib.LinearPMap.toPMap_congr`, `PaperLib.LinearPMap.conj_domainPow`,
  `PaperLib.LinearPMap.conj_subScalar`: transport of graphs, kernels, ranges, partial inverses,
  submodule restrictions, iterated domains, and scalar shifts.
* `PaperLib.LinearPMap.exists_conj_prodComm_domain_ne_and_eq`: non-vacuity witness on `ℤ × ℤ` for
  domain movement and inverse conjugation under `LinearEquiv.prodComm ℤ ℤ ℤ`.

## References

* [J. Weidmann, *Linear Operators in Hilbert Spaces*][weidmann_linear] (1980), Springer,
  DOI 10.1007/978-1-4612-6027-1.
* T. Kato, *Perturbation Theory for Linear Operators* (1995), Springer,
  DOI 10.1007/978-3-642-66282-9.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  ISBN 3-540-64243-9.

## Tags

partial linear map, linear equivalence, transport, conjugation, unbounded operator
-/

public section

open _root_.LinearPMap (mem_ker_iff mem_graph_iff eq_of_eq_graph inverse_graph
  domainPow_zero mem_domainPow_succ subScalar_domain subScalar_apply)

namespace PaperLib.LinearPMap

section Congr

variable {R S : Type*} [Ring R] [Ring S] {σ : R →+* S}
  {E E' : Type*} [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
  {F F' : Type*} [AddCommGroup F] [Module S F] [AddCommGroup F'] [Module S F']

/-- Transport a semilinear partial map `A : E →ₛₗ.[σ] F` along linear equivalences
`e₁ : E ≃ₗ[R] E'` and `e₂ : F ≃ₗ[S] F'` to the partial map `e₂ ∘ A ∘ e₁⁻¹` on
`A.domain.comap e₁.symm.toLinearMap`. -/
def congr (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') (A : E →ₛₗ.[σ] F) : E' →ₛₗ.[σ] F' where
  domain := A.domain.comap e₁.symm.toLinearMap
  toFun :=
    let D := A.domain.comap e₁.symm.toLinearMap
    e₂.toLinearMap.comp (A.toFun.comp
      ((e₁.symm.toLinearMap.comp D.subtype).codRestrict A.domain fun x' ↦ x'.property))

/-- Explicit structural unfolding of `PaperLib.LinearPMap.congr`. -/
theorem congr_def (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') (A : E →ₛₗ.[σ] F) :
    congr e₁ e₂ A =
      { domain := A.domain.comap e₁.symm.toLinearMap
        toFun := e₂.toLinearMap.comp (A.toFun.comp
          ((e₁.symm.toLinearMap.comp
            (A.domain.comap e₁.symm.toLinearMap).subtype).codRestrict
            A.domain fun x' ↦ x'.property)) } := by
  rfl

/-- The domain of `congr e₁ e₂ A` is the preimage of `A.domain` under `e₁.symm`. -/
theorem congr_domain (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') (A : E →ₛₗ.[σ] F) :
    (congr e₁ e₂ A).domain = A.domain.comap e₁.symm.toLinearMap := by
  rfl

/-- The domain of `congr e₁ e₂ A` equals the image of `A.domain` under `e₁`. -/
theorem congr_domain_eq_map (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') (A : E →ₛₗ.[σ] F) :
    (congr e₁ e₂ A).domain = A.domain.map e₁.toLinearMap := by
  rw [congr_domain, Submodule.map_equiv_eq_comap_symm]

/-- A vector `x'` belongs to the domain of `congr e₁ e₂ A` if and only if `e₁.symm x'` belongs to
`A.domain`. -/
@[simp, grind =]
theorem mem_congr_domain {e₁ : E ≃ₗ[R] E'} {e₂ : F ≃ₗ[S] F'} {A : E →ₛₗ.[σ] F} {x' : E'} :
    x' ∈ (congr e₁ e₂ A).domain ↔ e₁.symm x' ∈ A.domain := by
  rfl

/-- Pointwise evaluation of `congr e₁ e₂ A` on its transported domain. -/
@[simp, grind =]
theorem congr_apply (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') (A : E →ₛₗ.[σ] F)
    (x' : (congr e₁ e₂ A).domain) :
    congr e₁ e₂ A x' = e₂ (A ⟨e₁.symm x', mem_congr_domain.mp x'.property⟩) := by
  rfl

/-- The forward equivalence `e₁` carries every vector of `A.domain` into `(congr e₁ e₂ A).domain`.
-/
theorem map_mem_congr_domain (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') (A : E →ₛₗ.[σ] F)
    (x : A.domain) : e₁ x ∈ (congr e₁ e₂ A).domain := by
  simp

/-- Intertwining evaluation law for `congr e₁ e₂ A` at an element `e₁ x` coming from `A.domain`. -/
theorem congr_apply_map (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') (A : E →ₛₗ.[σ] F) (x : A.domain) :
    congr e₁ e₂ A ⟨e₁ x, map_mem_congr_domain e₁ e₂ A x⟩ = e₂ (A x) := by
  rw [congr_apply]
  exact congrArg e₂ (congrArg A (Subtype.ext (e₁.symm_apply_apply x)))

/-- Transporting the everywhere-defined zero partial map yields the zero partial map. -/
@[simp]
theorem congr_zero (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') :
    congr e₁ e₂ (0 : E →ₛₗ.[σ] F) = 0 := by
  ext x hf hg <;> simp [congr_domain]

/-- Transporting the bottom partial map defined on `{0}` yields the bottom partial map. -/
@[simp]
theorem congr_bot (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') :
    congr e₁ e₂ (⊥ : E →ₛₗ.[σ] F) = ⊥ := by
  refine _root_.LinearPMap.ext ?_ fun x hf hg ↦ ?_
  · rw [congr_domain_eq_map]
    exact Submodule.map_bot e₁.toLinearMap
  · have hx0 : x = 0 := (Submodule.mem_bot R).mp hg
    subst hx0
    exact (congr e₁ e₂ (⊥ : E →ₛₗ.[σ] F)).map_zero.trans (⊥ : E' →ₛₗ.[σ] F').map_zero.symm

/-- Transport along linear equivalences commutes with negation. -/
@[simp]
theorem congr_neg (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') (A : E →ₛₗ.[σ] F) :
    congr e₁ e₂ (-A) = -congr e₁ e₂ A := by
  ext x hf hg <;> simp [congr_domain]

/-- Transport along linear equivalences commutes with compatible scalar multiplication on the
codomain. -/
@[simp]
theorem congr_smul {M : Type*} [Monoid M] [DistribMulAction M F] [SMulCommClass S M F]
    [DistribMulAction M F'] [SMulCommClass S M F'] [LinearMap.CompatibleSMul F F' M S]
    (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') (c : M) (A : E →ₛₗ.[σ] F) :
    congr e₁ e₂ (c • A) = c • congr e₁ e₂ A := by
  refine _root_.LinearPMap.ext (by simp [congr_domain]) fun x hf hg ↦ ?_
  rw [congr_apply, _root_.LinearPMap.smul_apply, _root_.LinearPMap.smul_apply, congr_apply,
    LinearMapClass.map_smul_of_tower]

/-- Transport along linear equivalences is monotone with respect to the extension order. -/
theorem congr_mono (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') {A B : E →ₛₗ.[σ] F} (h : A ≤ B) :
    congr e₁ e₂ A ≤ congr e₁ e₂ B := by
  refine ⟨Submodule.comap_mono h.1, fun x y hxy ↦ ?_⟩
  rw [congr_apply, congr_apply]
  exact congrArg e₂ (h.2 (congrArg e₁.symm hxy))

/-- The kernel of `congr e₁ e₂ A` is the image of `A.ker` under `e₁`. -/
theorem ker_congr (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') (A : E →ₛₗ.[σ] F) :
    (congr e₁ e₂ A).ker = A.ker.map e₁.toLinearMap := by
  ext x'
  simp only [mem_ker_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨z', rfl, hz'⟩
    rw [congr_apply, map_eq_zero_iff e₂ e₂.injective] at hz'
    exact ⟨e₁.symm z', ⟨⟨e₁.symm z', mem_congr_domain.mp z'.property⟩, rfl, hz'⟩,
        e₁.apply_symm_apply z'⟩
  · rintro ⟨x, ⟨z, rfl, hz⟩, rfl⟩
    refine ⟨⟨e₁ z, map_mem_congr_domain e₁ e₂ A z⟩, rfl, ?_⟩
    rw [congr_apply_map, hz, _root_.map_zero]

/-- For a surjective ring homomorphism `σ`, the range of `congr e₁ e₂ A` is the image of `range A`
under `e₂`. -/
theorem range_congr [RingHomSurjective σ] (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F')
    (A : E →ₛₗ.[σ] F) :
    range (congr e₁ e₂ A) = (range A).map e₂.toLinearMap := by
  ext y'
  simp only [mem_range, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨x', rfl⟩
    exact ⟨A ⟨e₁.symm x', mem_congr_domain.mp x'.property⟩, ⟨_, rfl⟩, (congr_apply e₁ e₂ A x').symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨⟨e₁ x, map_mem_congr_domain e₁ e₂ A x⟩, congr_apply_map e₁ e₂ A x⟩

/-- Transporting the restriction of a total semilinear map `f` to a submodule `p` restricts the
conjugated total map `e₂ ∘ f ∘ e₁⁻¹` to `p.map e₁`. -/
theorem toPMap_congr (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') (f : E →ₛₗ[σ] F) (p : Submodule R E) :
    congr e₁ e₂ (f.toPMap p) =
      (e₂.toLinearMap.comp (f.comp e₁.symm.toLinearMap)).toPMap (p.map e₁.toLinearMap) := by
  refine _root_.LinearPMap.ext (by rw [congr_domain_eq_map, LinearMap.toPMap_domain,
    LinearMap.toPMap_domain]) fun x' hf hg ↦ ?_
  simp

end Congr

section CongrRefl

variable {R S : Type*} [Ring R] [Ring S] {σ : R →+* S}
  {E : Type*} [AddCommGroup E] [Module R E]
  {F : Type*} [AddCommGroup F] [Module S F]

/-- Transporting a partial map along identity linear equivalences is the identity. -/
@[simp]
theorem congr_refl (A : E →ₛₗ.[σ] F) :
    congr (LinearEquiv.refl R E) (LinearEquiv.refl S F) A = A := by
  ext x hf hg <;> simp [congr_domain]

end CongrRefl

section CongrTrans

variable {R S : Type*} [Ring R] [Ring S] {σ : R →+* S}
  {E E' E'' : Type*} [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
  [AddCommGroup E''] [Module R E'']
  {F F' F'' : Type*} [AddCommGroup F] [Module S F] [AddCommGroup F'] [Module S F']
  [AddCommGroup F''] [Module S F'']

/-- Successive transports along pairs of linear equivalences compose via `LinearEquiv.trans`. -/
theorem congr_trans (e₁ : E ≃ₗ[R] E') (e₁' : E' ≃ₗ[R] E'')
    (e₂ : F ≃ₗ[S] F') (e₂' : F' ≃ₗ[S] F'') (A : E →ₛₗ.[σ] F) :
    congr e₁' e₂' (congr e₁ e₂ A) = congr (e₁.trans e₁') (e₂.trans e₂') A := by
  ext x hf hg <;> simp [congr_domain]

end CongrTrans

section CongrSymmAndOrderIso

variable {R S : Type*} [Ring R] [Ring S] {σ : R →+* S}
  {E E' : Type*} [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
  {F F' : Type*} [AddCommGroup F] [Module S F] [AddCommGroup F'] [Module S F']

/-- Transporting along `(e₁, e₂)` and then `(e₁.symm, e₂.symm)` recovers the original partial map.
-/
@[simp]
theorem congr_symm_congr (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') (A : E →ₛₗ.[σ] F) :
    congr e₁.symm e₂.symm (congr e₁ e₂ A) = A := by
  rw [congr_trans, LinearEquiv.self_trans_symm, LinearEquiv.self_trans_symm, congr_refl]

/-- Transport along linear equivalences preserves and reflects the extension order on partial
linear maps. -/
@[simp]
theorem congr_le_congr_iff (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') {A B : E →ₛₗ.[σ] F} :
    congr e₁ e₂ A ≤ congr e₁ e₂ B ↔ A ≤ B :=
  ⟨fun h ↦ by simpa using congr_mono e₁.symm e₂.symm h, congr_mono e₁ e₂⟩

/-- Transport along linear equivalences `e₁ : E ≃ₗ[R] E'` and `e₂ : F ≃ₗ[S] F'` bundled as an order
isomorphism `(E →ₛₗ.[σ] F) ≃o (E' →ₛₗ.[σ] F')`. -/
def congrOrderIso (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') :
    (E →ₛₗ.[σ] F) ≃o (E' →ₛₗ.[σ] F') where
  toFun := congr e₁ e₂
  invFun := congr e₁.symm e₂.symm
  left_inv := congr_symm_congr e₁ e₂
  right_inv := congr_symm_congr e₁.symm e₂.symm
  map_rel_iff' := congr_le_congr_iff e₁ e₂

/-- Evaluation of `PaperLib.LinearPMap.congrOrderIso` on a partial map. -/
@[simp]
theorem congrOrderIso_apply (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') (A : E →ₛₗ.[σ] F) :
    congrOrderIso e₁ e₂ A = congr e₁ e₂ A := by
  rfl

/-- Evaluation of the inverse of `PaperLib.LinearPMap.congrOrderIso` on a partial map. -/
@[simp]
theorem congrOrderIso_symm_apply (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[S] F') (B : E' →ₛₗ.[σ] F') :
    (congrOrderIso e₁ e₂).symm B = congr e₁.symm e₂.symm B := by
  rfl

end CongrSymmAndOrderIso

section CongrOrderIsoFunctorial

section Refl

variable {R S : Type*} [Ring R] [Ring S] {σ : R →+* S}
  {E : Type*} [AddCommGroup E] [Module R E]
  {F : Type*} [AddCommGroup F] [Module S F]

/-- Transporting along identity linear equivalences induces the identity order isomorphism
`OrderIso.refl`. -/
@[simp]
theorem congrOrderIso_refl :
    congrOrderIso (LinearEquiv.refl R E) (LinearEquiv.refl S F) =
      OrderIso.refl (E →ₛₗ.[σ] F) :=
  OrderIso.ext (funext fun A ↦ congr_refl A)

end Refl

section Trans

variable {R S : Type*} [Ring R] [Ring S] {σ : R →+* S}
  {E E' E'' : Type*} [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
  [AddCommGroup E''] [Module R E'']
  {F F' F'' : Type*} [AddCommGroup F] [Module S F] [AddCommGroup F'] [Module S F']
  [AddCommGroup F''] [Module S F'']

/-- Composing `PaperLib.LinearPMap.congrOrderIso` along successive linear equivalences corresponds
to `LinearEquiv.trans`. -/
theorem congrOrderIso_trans (e₁ : E ≃ₗ[R] E') (e₁' : E' ≃ₗ[R] E'')
    (e₂ : F ≃ₗ[S] F') (e₂' : F' ≃ₗ[S] F'') :
    (congrOrderIso (σ := σ) e₁ e₂).trans (congrOrderIso e₁' e₂') =
      congrOrderIso (e₁.trans e₁') (e₂.trans e₂') :=
  OrderIso.ext (funext fun A ↦ congr_trans e₁ e₁' e₂ e₂' A)

end Trans

end CongrOrderIsoFunctorial

section CongrLinear

variable {R : Type*} [Ring R]
  {E E' : Type*} [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
  {F F' : Type*} [AddCommGroup F] [Module R F] [AddCommGroup F'] [Module R F']

/-- The graph of `congr e₁ e₂ A` is the image of `A.graph` under `e₁.prodCongr e₂`. -/
theorem congr_graph (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[R] F') (A : E →ₗ.[R] F) :
    (congr e₁ e₂ A).graph = A.graph.map (e₁.prodCongr e₂).toLinearMap := by
  ext ⟨x', y'⟩
  simp only [mem_graph_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap, Prod.exists,
    LinearEquiv.prodCongr_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨z', rfl, rfl⟩
    exact ⟨e₁.symm z', A ⟨e₁.symm z', mem_congr_domain.mp z'.property⟩,
      ⟨⟨e₁.symm z', mem_congr_domain.mp z'.property⟩, rfl, rfl⟩, e₁.apply_symm_apply z', rfl⟩
  · rintro ⟨_, _, ⟨z, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨⟨e₁ z, map_mem_congr_domain e₁ e₂ A z⟩, rfl, congr_apply_map e₁ e₂ A z⟩

/-- For an injective `R`-linear partial map (`A.ker = ⊥`), partial inversion swaps the domain and
codomain equivalences in `congr`. -/
theorem inverse_congr (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[R] F') {A : E →ₗ.[R] F} (hA : A.ker = ⊥) :
    (congr e₁ e₂ A).inverse = congr e₂ e₁ A.inverse := by
  have hker : (congr e₁ e₂ A).ker = ⊥ := by
    rw [ker_congr, hA, Submodule.map_bot]
  apply eq_of_eq_graph
  rw [inverse_graph hker, congr_graph, congr_graph, inverse_graph hA, ← Submodule.map_comp,
    ← Submodule.map_comp]
  rfl

end CongrLinear

section Conj

variable {R E E' : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']

/-- Conjugate a partial linear endomorphism `A : E →ₗ.[R] E` along a linear equivalence
`e : E ≃ₗ[R] E'` to `e ∘ A ∘ e⁻¹` on `A.domain.comap e.symm.toLinearMap`. -/
def conj (e : E ≃ₗ[R] E') (A : E →ₗ.[R] E) : E' →ₗ.[R] E' :=
  congr e e A

/-- Unfolding `PaperLib.LinearPMap.conj` in terms of `PaperLib.LinearPMap.congr`. -/
theorem conj_def (e : E ≃ₗ[R] E') (A : E →ₗ.[R] E) : conj e A = congr e e A := by
  rfl

/-- The domain of `conj e A` is the preimage of `A.domain` under `e.symm`. -/
theorem conj_domain (e : E ≃ₗ[R] E') (A : E →ₗ.[R] E) :
    (conj e A).domain = A.domain.comap e.symm.toLinearMap := by
  rfl

/-- The domain of `conj e A` equals the image of `A.domain` under `e`. -/
theorem conj_domain_eq_map (e : E ≃ₗ[R] E') (A : E →ₗ.[R] E) :
    (conj e A).domain = A.domain.map e.toLinearMap :=
  congr_domain_eq_map e e A

/-- A vector `x'` lies in the domain of `conj e A` if and only if `e.symm x'` lies in `A.domain`.
-/
@[simp, grind =]
theorem mem_conj_domain {e : E ≃ₗ[R] E'} {A : E →ₗ.[R] E} {x' : E'} :
    x' ∈ (conj e A).domain ↔ e.symm x' ∈ A.domain := by
  rfl

/-- Pointwise evaluation of `conj e A` on its conjugated domain. -/
@[simp, grind =]
theorem conj_apply (e : E ≃ₗ[R] E') (A : E →ₗ.[R] E) (x' : (conj e A).domain) :
    conj e A x' = e (A ⟨e.symm x', mem_conj_domain.mp x'.property⟩) := by
  rfl

/-- The equivalence `e` carries every vector of `A.domain` into `(conj e A).domain`. -/
theorem map_mem_conj_domain (e : E ≃ₗ[R] E') (A : E →ₗ.[R] E) (x : A.domain) :
    e x ∈ (conj e A).domain :=
  map_mem_congr_domain e e A x

/-- Intertwining evaluation law `(conj e A) (e x) = e (A x)` for `x : A.domain`. -/
theorem conj_apply_map (e : E ≃ₗ[R] E') (A : E →ₗ.[R] E) (x : A.domain) :
    conj e A ⟨e x, map_mem_conj_domain e A x⟩ = e (A x) :=
  congr_apply_map e e A x

/-- Conjugating by `e` and then by `e.symm` recovers the original partial endomorphism. -/
@[simp]
theorem conj_symm_conj (e : E ≃ₗ[R] E') (A : E →ₗ.[R] E) :
    conj e.symm (conj e A) = A :=
  congr_symm_congr e e A

/-- Conjugation by a linear equivalence preserves the extension order. -/
theorem conj_mono (e : E ≃ₗ[R] E') {A B : E →ₗ.[R] E} (h : A ≤ B) :
    conj e A ≤ conj e B :=
  congr_mono e e h

/-- Conjugation by a linear equivalence preserves and reflects the extension order. -/
@[simp]
theorem conj_le_conj_iff (e : E ≃ₗ[R] E') {A B : E →ₗ.[R] E} :
    conj e A ≤ conj e B ↔ A ≤ B :=
  congr_le_congr_iff e e

/-- Conjugation by `e` transports every iterated domain `D(A^n)` by `Submodule.map e.toLinearMap`.
-/
theorem conj_domainPow (e : E ≃ₗ[R] E') (A : E →ₗ.[R] E) (n : ℕ) :
    (conj e A).domainPow n = (A.domainPow n).map e.toLinearMap := by
  induction n with
  | zero =>
    simp only [domainPow_zero, Submodule.map_top, LinearEquiv.range]
  | succ n ih =>
    have ih_mem : ∀ y' : E', y' ∈ (conj e A).domainPow n ↔ e.symm y' ∈ A.domainPow n := by
      intro y'
      rw [ih, Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
    ext x'
    rw [mem_domainPow_succ, Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap,
      LinearEquiv.coe_toLinearMap, mem_domainPow_succ]
    constructor
    · rintro ⟨hx', hAx'⟩
      rw [conj_apply, ih_mem, e.symm_apply_apply] at hAx'
      exact ⟨mem_conj_domain.mp hx', hAx'⟩
    · rintro ⟨hx', hAx'⟩
      refine ⟨mem_conj_domain.mpr hx', ?_⟩
      rw [conj_apply, ih_mem, e.symm_apply_apply]
      exact hAx'

/-- Membership in the `n`-th iterated domain of `conj e A` is membership in `A.domainPow n` after
applying `e.symm`. -/
@[simp]
theorem mem_conj_domainPow {e : E ≃ₗ[R] E'} {A : E →ₗ.[R] E} {n : ℕ} {x' : E'} :
    x' ∈ (conj e A).domainPow n ↔ e.symm x' ∈ A.domainPow n := by
  rw [conj_domainPow, Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap,
      LinearEquiv.coe_toLinearMap]

end Conj

section ConjRefl

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- Conjugating a partial linear endomorphism by `LinearEquiv.refl` is the identity. -/
@[simp]
theorem conj_refl (A : E →ₗ.[R] E) : conj (LinearEquiv.refl R E) A = A :=
  congr_refl A

end ConjRefl

section ConjTrans

variable {R E E' E'' : Type*} [Ring R] [AddCommGroup E] [Module R E]
  [AddCommGroup E'] [Module R E'] [AddCommGroup E''] [Module R E'']

/-- Successive conjugations compose via `LinearEquiv.trans`. -/
theorem conj_trans (e : E ≃ₗ[R] E') (e' : E' ≃ₗ[R] E'') (A : E →ₗ.[R] E) :
    conj e' (conj e A) = conj (e.trans e') A :=
  congr_trans e e' e e' A

end ConjTrans

section ConjSubScalar

variable {R E E' : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup E'] [Module R E']

/-- Conjugation by a linear equivalence commutes with scalar shifts `subScalar`. -/
theorem conj_subScalar (e : E ≃ₗ[R] E') (A : E →ₗ.[R] E) (ω : R) :
    conj e (A.subScalar ω) = (conj e A).subScalar ω := by
  refine _root_.LinearPMap.ext ?_ fun x' hf hg ↦ ?_
  · rw [conj_domain_eq_map, subScalar_domain, subScalar_domain, conj_domain_eq_map]
  · rw [conj_apply, subScalar_apply, subScalar_apply, conj_apply, _root_.map_sub,
      _root_.map_smul, e.apply_symm_apply]

end ConjSubScalar

section NonVacuity

/-- Non-vacuity witness on `ℤ × ℤ` exhibiting an injective partial linear map `A` whose conjugation
by `LinearEquiv.prodComm ℤ ℤ ℤ` genuinely moves its domain (`(conj e A).domain ≠ A.domain`) and
commutes with `LinearPMap.inverse`, alongside a nonzero proper-domain partial map `B` whose domain
is invariant under `LinearEquiv.prodComm ℤ ℤ ℤ`. -/
theorem exists_conj_prodComm_domain_ne_and_eq :
    ∃ A B : (ℤ × ℤ) →ₗ.[ℤ] (ℤ × ℤ),
      A.ker = ⊥ ∧
        (conj (LinearEquiv.prodComm ℤ ℤ ℤ) A).domain ≠ A.domain ∧
        (conj (LinearEquiv.prodComm ℤ ℤ ℤ) A).inverse =
          conj (LinearEquiv.prodComm ℤ ℤ ℤ) A.inverse ∧
        B.domain ≠ ⊥ ∧ B.domain ≠ ⊤ ∧
        (conj (LinearEquiv.prodComm ℤ ℤ ℤ) B).domain = B.domain := by
  let e := LinearEquiv.prodComm ℤ ℤ ℤ
  let pA : Submodule ℤ (ℤ × ℤ) := LinearMap.ker (LinearMap.snd ℤ ℤ ℤ)
  let A : (ℤ × ℤ) →ₗ.[ℤ] (ℤ × ℤ) := (2 • (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ))).toPMap pA
  let pB : Submodule ℤ (ℤ × ℤ) := LinearMap.ker (LinearMap.fst ℤ ℤ ℤ - LinearMap.snd ℤ ℤ ℤ)
  let B : (ℤ × ℤ) →ₗ.[ℤ] (ℤ × ℤ) := (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)).toPMap pB
  have hkerA : A.ker = ⊥ := by
    rw [LinearMap.toPMap_ker, eq_bot_iff]
    rintro ⟨a, b⟩ ⟨-, hab⟩
    have hab0 : (2 : ℤ) • (a, b) = 0 := hab
    exact (Submodule.mem_bot ℤ).mpr ((smul_eq_zero.mp hab0).resolve_left (by decide))
  refine ⟨A, B, hkerA, ?_, inverse_congr e e hkerA, ?_, ?_, ?_⟩
  · intro hdom
    have hmem : ((0 : ℤ), (1 : ℤ)) ∈ (conj e A).domain := by simp [A, pA, e]
    rw [hdom] at hmem
    simp [A, pA] at hmem
  · intro hbot
    have hmem : ((1 : ℤ), (1 : ℤ)) ∈ B.domain := by simp [B, pB]
    rw [hbot, Submodule.mem_bot] at hmem
    simp at hmem
  · intro htop
    have hmem : ((1 : ℤ), (0 : ℤ)) ∈ B.domain := htop ▸ Submodule.mem_top
    simp [B, pB] at hmem
  · ext ⟨a, b⟩
    simp [B, pB, sub_eq_zero, eq_comm]

end NonVacuity

end PaperLib.LinearPMap
