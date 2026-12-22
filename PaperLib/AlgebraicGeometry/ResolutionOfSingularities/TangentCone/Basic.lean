module

public import PaperLib.RingTheory.ReesAlgebra.Deformation
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.Ideal.Order.Basic
public import TauCeti.RingTheory.Ideal.Order.RegularCentre
public import TauCeti.RingTheory.Ideal.Order.Topology
public import TauCeti.RingTheory.RegularLocalRing.AssociatedGraded

import TauCeti.Algebra.Module.SpanRank
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Affine Normal Cones, Zariski Tangent Cones, and Adic Order Multiplicativity

Affine normal cones (`Ideal.affineNormalCone`), Zariski tangent cones (`IsLocalRing.tangentCone`),
Rees and extended-Rees special-fiber scheme isomorphisms, polynomial normal and tangent cones over
regular local rings, and multiplicativity of principal ideal adic orders
(`IsRegularLocalRing.localOrder_span_singleton_mul`).

## Main declarations

* `Ideal.affineNormalCone`, `IsLocalRing.tangentCone`, `Ideal.reesQuotientIsoAffineNormalCone`,
  `Ideal.extendedReesQuotientIsoAffineNormalCone`, `IsRegularLocalRing.tangentConeIsoAffineSpace`.
* `IsRegularLocalRing.isRegularLocalRing_quotient_of_regularSystem`,
  `IsRegularLocalRing.isRegularLocalRing_quotient_iff_exists_regularSystem`,
  `IsRegularLocalRing.ringKrullDim_quotient_of_regularSystem`.
* `IsRegularLocalRing.mvPolynomialAlgEquivAssociatedGraded`,
  `IsRegularLocalRing.tangentConeAlgEquivMvPolynomial`.
* `IsRegularLocalRing.localOrder_span_singleton_mul`.
-/

public section
universe u
open CategoryTheory AlgebraicGeometry DirectSum MvPolynomial IsLocalRing
open scoped DirectSum Polynomial LaurentPolynomial

/-! ### 1. Affine normal cone, Zariski tangent cone, and Rees quotient scheme isomorphisms -/
namespace Ideal
variable {R : Type u} [CommRing R] (I : Ideal R)
/-- The *affine normal cone* $C_I(R) := \mathrm{Spec}\,\mathrm{gr}_I(R)$. -/
@[expose] noncomputable def affineNormalCone : Scheme.{u} := Spec (.of I.AssociatedGraded)

/-- Definitional unfolding of `I.affineNormalCone` as `Spec (.of I.AssociatedGraded)`. -/
theorem affineNormalCone_def : I.affineNormalCone = Spec (.of I.AssociatedGraded) := rfl

/-- Scheme isomorphism $\mathrm{Spec}(R[I t] / (I \cdot R[I t])) \xrightarrow{\sim} C_I(R)$. -/
@[expose] noncomputable def reesQuotientIsoAffineNormalCone :
    Spec (.of (reesAlgebra I ⧸ I.map (algebraMap R (reesAlgebra I)))) ≅ I.affineNormalCone :=
  (Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso
    (Ideal.ReesQuotient.equivAssociatedGraded I).toRingEquiv).op).symm

/-- Definitional unfolding of `I.reesQuotientIsoAffineNormalCone`. -/
theorem reesQuotientIsoAffineNormalCone_def : I.reesQuotientIsoAffineNormalCone =
    (Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso
      (Ideal.ReesQuotient.equivAssociatedGraded I).toRingEquiv).op).symm := rfl

/-- The forward morphism of `I.reesQuotientIsoAffineNormalCone` is `Spec.map` of the inverse
Rees quotient algebra equivalence. -/
@[simp, grind =] theorem reesQuotientIsoAffineNormalCone_hom :
    I.reesQuotientIsoAffineNormalCone.hom = Spec.map (CommRingCat.ofHom
      (Ideal.ReesQuotient.equivAssociatedGraded I).symm.toRingEquiv.toRingHom) := rfl

/-- The inverse morphism of `I.reesQuotientIsoAffineNormalCone` is `Spec.map` of the forward
Rees quotient algebra equivalence. -/
@[simp, grind =] theorem reesQuotientIsoAffineNormalCone_inv :
    I.reesQuotientIsoAffineNormalCone.inv = Spec.map (CommRingCat.ofHom
      (Ideal.ReesQuotient.equivAssociatedGraded I).toRingEquiv.toRingHom) := rfl

/-- Scheme isomorphism $\mathrm{Spec}(R[I t, t^{-1}] / (t^{-1})) \xrightarrow{\sim} C_I(R)$. -/
@[expose] noncomputable def extendedReesQuotientIsoAffineNormalCone :
    Spec (.of (extendedReesAlgebra I ⧸ Ideal.span {extendedReesAlgebra.invParam I})) ≅
      I.affineNormalCone :=
  (Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso
    (extendedReesAlgebra.quotientInvParamEquivAssociatedGraded I).toRingEquiv).op).symm

/-- Definitional unfolding of `I.extendedReesQuotientIsoAffineNormalCone`. -/
theorem extendedReesQuotientIsoAffineNormalCone_def : I.extendedReesQuotientIsoAffineNormalCone =
    (Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso
      (extendedReesAlgebra.quotientInvParamEquivAssociatedGraded I).toRingEquiv).op).symm := rfl

/-- The forward morphism of `I.extendedReesQuotientIsoAffineNormalCone` is `Spec.map` of the
inverse extended-Rees quotient algebra equivalence. -/
@[simp, grind =] theorem extendedReesQuotientIsoAffineNormalCone_hom :
    I.extendedReesQuotientIsoAffineNormalCone.hom = Spec.map (CommRingCat.ofHom
      (extendedReesAlgebra.quotientInvParamEquivAssociatedGraded I).symm.toRingEquiv.toRingHom) :=
  rfl

/-- The inverse morphism of `I.extendedReesQuotientIsoAffineNormalCone` is `Spec.map` of the
forward extended-Rees quotient algebra equivalence. -/
@[simp, grind =] theorem extendedReesQuotientIsoAffineNormalCone_inv :
    I.extendedReesQuotientIsoAffineNormalCone.inv = Spec.map (CommRingCat.ofHom
      (extendedReesAlgebra.quotientInvParamEquivAssociatedGraded I).toRingEquiv.toRingHom) := rfl
end Ideal

namespace IsLocalRing
/-- The *Zariski tangent cone* $\mathrm{TC}(R) := \mathrm{Spec}\,\mathrm{gr}_{\mathfrak{m}}(R)$. -/
@[expose] noncomputable def tangentCone (R : Type u) [CommRing R] [IsLocalRing R] : Scheme.{u} :=
  (maximalIdeal R).affineNormalCone

/-- Definitional unfolding of `IsLocalRing.tangentCone R` as
`(maximalIdeal R).affineNormalCone`. -/
theorem tangentCone_def (R : Type u) [CommRing R] [IsLocalRing R] :
    tangentCone R = (maximalIdeal R).affineNormalCone := rfl
end IsLocalRing

/-! ### 2. Polynomial normal cones, tangent cones, and adic order multiplicativity -/
namespace IsRegularLocalRing
section PolynomialNormalCone
variable {R : Type u} [CommRing R]
private lemma coeff_ne_zero_term_mem {I : Ideal R} {f g : extendedReesAlgebra I} {i : ℤ}
    (hi0 : i ≠ 0) : f.val.coeff i * g.val.coeff (-i) ∈ I := by
  by_cases hipos : 0 ≤ i
  · lift i to ℕ using hipos; have h := Ideal.pow_le_pow_right (by omega : 1 ≤ i)
      (mem_extendedReesAlgebra_iff_nat.mp f.property i); rw [pow_one] at h; exact
          Ideal.mul_mem_right _ _ h
  · obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_not_ge hipos); rw [neg_neg]
    have h := Ideal.pow_le_pow_right (by omega : 1 ≤
        j) (mem_extendedReesAlgebra_iff_nat.mp g.property j)
    rw [pow_one] at h; exact Ideal.mul_mem_left _ _ h

private noncomputable def extendedReesEvalZero (I : Ideal R) : extendedReesAlgebra I →+* R ⧸ I where
  toFun f := Ideal.Quotient.mk I ((f : R[T;T⁻¹]).coeff 0)
  map_one' := by change Ideal.Quotient.mk I ((1 : R[T;T⁻¹]).coeff 0) = 1; simp
  map_mul' f g := by
    classical
    change Ideal.Quotient.mk I ((f.val * g.val).coeff 0) =
      Ideal.Quotient.mk I (f.val.coeff 0) * Ideal.Quotient.mk I (g.val.coeff 0)
    rw [← map_mul, Ideal.Quotient.eq, AddMonoidAlgebra.coeff_mul_apply_left]
    simp only [Finsupp.sum, add_zero]
    by_cases h0 : (0 : ℤ) ∈ f.val.coeff.support
    · rw [← Finset.add_sum_erase _ _ h0, neg_zero, add_sub_cancel_left]
      exact Ideal.sum_mem _ fun i hi ↦ coeff_ne_zero_term_mem (Finset.ne_of_mem_erase hi)
    · rw [Finsupp.notMem_support_iff.mp h0, zero_mul, sub_zero]
      exact Ideal.sum_mem _ fun i hi ↦ coeff_ne_zero_term_mem (fun h ↦ h0 (h ▸ hi))
  map_zero' := map_zero _
  map_add' _ _ := map_add (Ideal.Quotient.mk I) _ _

private noncomputable def liftedPrime (I p : Ideal R) : Ideal (extendedReesAlgebra I) :=
  RingHom.ker ((AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk p)).comp
    (extendedReesAlgebra I).val.toRingHom)

private lemma mem_liftedPrime_iff {I p : Ideal R} {f : extendedReesAlgebra I} :
    f ∈ liftedPrime I p ↔ ∀ k : ℤ, (f : R[T;T⁻¹]).coeff k ∈ p := by
  simp only [liftedPrime, RingHom.mem_ker, RingHom.comp_apply, LaurentPolynomial.ext_iff,
    AddMonoidAlgebra.coeff_zero]
  exact forall_congr' fun k ↦ by
    change (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk p) f.val).coeff k = 0 ↔ _
    rw [AddMonoidAlgebra.coeff_mapRingHom, Ideal.Quotient.eq_zero_iff_mem]

private lemma isPrime_liftedPrime (I p : Ideal R) [p.IsPrime] : (liftedPrime I p).IsPrime := by
  have : IsDomain (R ⧸ p) := (Ideal.Quotient.isDomain_iff_prime p).mpr ‹_›
  exact RingHom.ker_isPrime _

private lemma liftedPrime_strictMono (I : Ideal R) {p q : Ideal R} (hpq : p < q) :
    liftedPrime I p < liftedPrime I q := by
  refine lt_of_le_of_ne (fun f hf ↦ ?_) ?_
  · rw [mem_liftedPrime_iff] at hf ⊢; exact fun k ↦ hpq.le (hf k)
  · obtain ⟨a, haq, hap⟩ := exists_mem_notMem_of_lt hpq; intro heq
    have ha_q : algebraMap R (extendedReesAlgebra I) a ∈ liftedPrime I q := by
      rw [mem_liftedPrime_iff]; intro k
      rw [Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply]
      split_ifs <;> [exact haq; exact q.zero_mem]
    have h0 := (mem_liftedPrime_iff.mp (heq ▸ ha_q)) 0
    rw [Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap,
      LaurentPolynomial.C_apply] at h0; simp only [↓reduceIte] at h0; exact hap h0

private lemma surjective_aeval_subalgebra_quot {σ D E : Type*} [CommRing D] [CommRing E]
    [Algebra R D] {I : Ideal R} [Algebra (R ⧸ I) E] {S : Subalgebra R D} {v : σ → D}
    (hv : ∀ j, v j ∈ S) (hS : S = Algebra.adjoin R (Set.range v)) (q : S →+* E)
    (hq_surj : Function.Surjective q)
    (hq_comm : ∀ r, q (algebraMap R S r) = algebraMap (R ⧸ I) E (Ideal.Quotient.mk I r)) :
    Function.Surjective (aeval (R := R ⧸ I) fun j ↦ q ⟨v j, hv j⟩) := by
  intro e; obtain ⟨s, rfl⟩ := hq_surj e
  have hsub : ∀ d ∈ Algebra.adjoin R (Set.range v), ∀ hd : d ∈ S,
      q ⟨d, hd⟩ ∈ Set.range (aeval (R := R ⧸ I) fun j ↦ q ⟨v j, hv j⟩) := fun d hd_adj ↦ by
    induction hd_adj using Algebra.adjoin_induction with
    | mem _ hy => obtain ⟨j, rfl⟩ := hy; exact fun _ ↦ ⟨X j, aeval_X _ j⟩
    | algebraMap r₀ =>
      exact fun _ ↦ ⟨C (Ideal.Quotient.mk I r₀), (aeval_C _ _).trans (hq_comm _).symm⟩
    | add _ _ h₁ h₂ ih₁ ih₂ =>
      intro _; obtain ⟨p₁, hp₁⟩ := ih₁ (hS.symm ▸ h₁); obtain ⟨p₂, hp₂⟩ := ih₂ (hS.symm ▸ h₂)
      exact ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂, ← map_add]; rfl⟩
    | mul _ _ h₁ h₂ ih₁ ih₂ =>
      intro _; obtain ⟨p₁, hp₁⟩ := ih₁ (hS.symm ▸ h₁); obtain ⟨p₂, hp₂⟩ := ih₂ (hS.symm ▸ h₂)
      exact ⟨p₁ * p₂, by rw [map_mul, hp₁, hp₂, ← map_mul]; rfl⟩
  exact hsub s.val (hS ▸ s.property) s.property

private lemma surjective_aeval_associatedGraded {d r : ℕ} (hr : r ≤ d) (x : Fin d → R)
    (I : Ideal R) (hI : I = Ideal.span (x '' {j : Fin d | (j : ℕ) < r})) :
    Function.Surjective (aeval (R := R ⧸ I) (fun j : Fin r ↦ Ideal.AssociatedGraded.mk I 1
      ⟨x (Fin.castLE hr j), by rw [pow_one, hI]; exact Ideal.subset_span ⟨_, j.isLt, rfl⟩⟩)) := by
  have hv (j : Fin r) : Polynomial.monomial 1 (x (Fin.castLE hr j)) ∈ reesAlgebra I :=
    reesAlgebra.monomial_mem.mpr (by rw [pow_one, hI]; exact Ideal.subset_span ⟨_, j.isLt, rfl⟩)
  have hrees : reesAlgebra I = Algebra.adjoin R
      (Set.range fun j : Fin r ↦ Polynomial.monomial 1 (x (Fin.castLE hr j))) := by
    have hset : (Submodule.map (Polynomial.monomial 1 : R →ₗ[R] R[X]) I : Set R[X]) =
        ↑(Submodule.span R (Set.range fun j : Fin r ↦
          Polynomial.monomial 1 (x (Fin.castLE hr j)))) := by
      rw [hI, Submodule.map_span]; congr 2; ext p
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, hp⟩ ↦ ⟨⟨k.val, hk⟩, hp⟩,
        fun ⟨j, hp⟩ ↦ ⟨_, ⟨Fin.castLE hr j, j.isLt, rfl⟩, hp⟩⟩
    rw [← adjoin_monomial_eq_reesAlgebra, hset, Algebra.adjoin_span]
  have hsurj := surjective_aeval_subalgebra_quot (I := I) (E := I.AssociatedGraded) hv hrees
    (reesAlgebra.toAssociatedGraded I).toRingHom (reesAlgebra.toAssociatedGraded_surjective I)
    fun r₀ ↦ ((reesAlgebra.toAssociatedGraded I).commutes r₀).trans
      (Ideal.AssociatedGraded.algebraMap_quotient_mk (I := I) r₀).symm
  have hfun : (fun j : Fin r ↦ Ideal.AssociatedGraded.mk I 1
        ⟨x (Fin.castLE hr j), by rw [pow_one, hI]; exact Ideal.subset_span ⟨_, j.isLt, rfl⟩⟩) =
      fun j : Fin r ↦ (reesAlgebra.toAssociatedGraded I).toRingHom ⟨_, hv j⟩ :=
    funext fun j ↦ (reesAlgebra.toAssociatedGraded_monomial
      (by rw [pow_one, hI]; exact Ideal.subset_span ⟨_, j.isLt, rfl⟩)).symm
  rwa [hfun]

variable [IsRegularLocalRing R]
private lemma param_notMem_sq {d : ℕ} {x : Fin d → R}
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) (k : Fin d) : x k ∉ maximalIdeal R ^ 2 :=
    fun hsq ↦ by
  classical
  have hsum : ∑ i : Fin d, (if i = k then (1 : R) else 0) * x i ∈ maximalIdeal R ^ 2 := by
    simpa using hsq
  have h1 := TauCeti.IsLocalRing.mem_maximalIdeal_of_sum_mul_mem_sq hx_span hx_rank hsum k
  simp only [↓reduceIte] at h1
  exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

private lemma quotient_regularSystem_aux {d r : ℕ} (hr : r ≤ d) (x : Fin d → R)
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) :
    IsRegularLocalRing (R ⧸ Ideal.span (x '' {j : Fin d | (j : ℕ) < r})) ∧
      ringKrullDim (R ⧸ Ideal.span (x '' {j : Fin d | (j : ℕ) < r})) =
        ((d - r : ℕ) : WithBot ℕ∞) := by
  induction r generalizing R d with
  | zero =>
    rw [show Ideal.span (x '' {j : Fin d | (j : ℕ) < 0}) = ⊥ by simp, Nat.sub_zero]
    exact ⟨.of_ringEquiv (RingEquiv.quotientBot R).symm,
      (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)).trans
        (spanFinrank_maximalIdeal.symm.trans (congrArg _ hx_rank))⟩
  | succ r ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hx0 := param_notMem_sq hx_span hx_rank 0
    have : IsRegularLocalRing (R ⧸ Ideal.span {x 0}) :=
      TauCeti.IsRegularLocalRing.quotient_span_singleton (hx_span ▸ Ideal.subset_span ⟨0, rfl⟩) hx0
    have hrank' : (maximalIdeal (R ⧸ Ideal.span {x 0})).spanFinrank = d := by
      have := TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one
        (fun h0 : x 0 = 0 ↦ hx0 (h0 ▸ zero_mem _)); omega
    let q := Ideal.Quotient.mk (Ideal.span {x 0}); let y := q ∘ Fin.tail x
    have hq0 : q (x 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hy_span : Ideal.span (Set.range y) = maximalIdeal (R ⧸ Ideal.span {x 0}) := by
      rw [← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective, ← hx_span,
        Ideal.map_span, ← Set.range_comp, show q ∘ x = Fin.cons (q (x 0)) y from
          (Fin.cons_self_tail (q ∘ x)).symm, Fin.range_cons, hq0, Ideal.span_insert_zero]
    obtain ⟨_, hdim'⟩ := ih (Nat.le_of_succ_le_succ hr) y hy_span hrank'
    let I := Ideal.span (x '' {j : Fin (d + 1) | (j : ℕ) < r + 1})
    have hx0_I : Ideal.span {x 0} ≤ I :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨0, Nat.succ_pos r, rfl⟩)
    have hmap_I : I.map q = Ideal.span (y '' {i : Fin d | (i : ℕ) < r}) := by
      dsimp only [I, y]; rw [show x '' {j : Fin (d + 1) | (j : ℕ) < r + 1} =
          insert (x 0) (Fin.tail x '' {i : Fin d | (i : ℕ) < r}) by
        conv_lhs => rw [← Fin.cons_self_tail x]
        simp only [Order.lt_add_one_iff, Fin.image_cons_le_eq_insert],
        Ideal.map_span, Set.image_insert_eq, hq0, Ideal.span_insert_zero, Set.image_comp]
    let e := (Ideal.quotEquivOfEq hmap_I.symm).trans (DoubleQuot.quotQuotEquivQuotOfLE hx0_I)
    exact ⟨.of_ringEquiv e, (ringKrullDim_eq_of_ringEquiv e.symm).trans
      (by simpa [Nat.succ_sub_succ_eq_sub] using hdim')⟩

/-- Quotienting $(R, \mathfrak{m})$ by $r \le d$ regular parameters gives a regular local ring. -/
theorem isRegularLocalRing_quotient_of_regularSystem {d r : ℕ} (hr : r ≤ d) {x : Fin d → R}
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) {I : Ideal R}
    (hI : I = Ideal.span (x '' {j : Fin d | (j : ℕ) < r})) : IsRegularLocalRing (R ⧸ I) :=
  hI ▸ (quotient_regularSystem_aux hr x hx_span hx_rank).1

/-- $R / I$ is a regular local ring if and only if $I$ is generated by part of a regular system of
parameters of $R$. -/
theorem isRegularLocalRing_quotient_iff_exists_regularSystem (I : Ideal R) :
    IsRegularLocalRing (R ⧸ I) ↔ ∃ (d r : ℕ) (x : Fin d → R),
      r ≤ d ∧ Ideal.span (Set.range x) = maximalIdeal R ∧
      (maximalIdeal R).spanFinrank = d ∧ I = Ideal.span (x '' {j : Fin d | (j : ℕ) < r}) :=
  ⟨fun _ ↦ Ideal.exists_regularSystem_of_quotient I,
    fun ⟨_, _, _, hr, hx_span, hx_rank, hI⟩ ↦
      isRegularLocalRing_quotient_of_regularSystem hr hx_span hx_rank hI⟩

/-- Quotienting $(R, \mathfrak{m})$ by $r \le d$ regular parameters gives $\dim(R / I) = d - r$. -/
theorem ringKrullDim_quotient_of_regularSystem {d r : ℕ} (hr : r ≤ d) {x : Fin d → R}
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) {I : Ideal R}
    (hI : I = Ideal.span (x '' {j : Fin d | (j : ℕ) < r})) :
    ringKrullDim (R ⧸ I) = ((d - r : ℕ) : WithBot ℕ∞) :=
  hI ▸ (quotient_regularSystem_aux hr x hx_span hx_rank).2

private lemma ringKrullDim_le_associatedGraded {I : Ideal R} (hI : I ≤ maximalIdeal R) :
    ringKrullDim R ≤ ringKrullDim I.AssociatedGraded := by
  let ψ : extendedReesAlgebra I →+* R ⧸ maximalIdeal R :=
    (Ideal.Quotient.factor hI).comp (extendedReesEvalZero I)
  have : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hTInv_M : extendedReesAlgebra.invParam I ∈ RingHom.ker ψ := by
    change Ideal.Quotient.factor hI
      (Ideal.Quotient.mk I ((extendedReesAlgebra.invParam I : R[T;T⁻¹]).coeff 0)) = 0
    rw [extendedReesAlgebra.coe_invParam, LaurentPolynomial.T_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), map_zero, map_zero]
  have hlift_lt_M : liftedPrime I (maximalIdeal R) < RingHom.ker ψ := by
    refine lt_of_le_of_ne (fun f hf ↦ ?_) fun heq ↦ ?_
    · change Ideal.Quotient.factor hI (Ideal.Quotient.mk I ((f : R[T;T⁻¹]).coeff 0)) = 0
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact (mem_liftedPrime_iff.mp hf) 0
    · have hm1 := (mem_liftedPrime_iff.mp (heq ▸ hTInv_M)) (-1)
      rw [extendedReesAlgebra.coe_invParam, LaurentPolynomial.T_apply] at hm1
      simp only [↓reduceIte] at hm1
      exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ hm1 isUnit_one)
  have hlift_m_prime : (liftedPrime I (maximalIdeal R)).IsPrime := isPrime_liftedPrime I _
  let liftSpec : PrimeSpectrum R → PrimeSpectrum (extendedReesAlgebra I) :=
    fun p ↦ ⟨liftedPrime I p.asIdeal, isPrime_liftedPrime I p.asIdeal⟩
  have hheight_le : (maximalIdeal R).height ≤ (liftedPrime I (maximalIdeal R)).height := by
    rw [PrimeSpectrum.height_eq_orderHeight ⟨maximalIdeal R, inferInstance⟩,
      PrimeSpectrum.height_eq_orderHeight ⟨liftedPrime I (maximalIdeal R), hlift_m_prime⟩,
      Order.height_eq_iSup_last_eq]
    refine iSup₂_le fun s hs ↦ Order.length_le_height
      (p := s.map liftSpec fun _ _ hpq ↦ liftedPrime_strictMono I hpq)
      (by change liftSpec s.last ≤ _; rw [hs])
  have hM_height : (maximalIdeal R).height + 1 ≤ (RingHom.ker ψ).height :=
    (add_le_add_left hheight_le 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlift_lt_M)
  have ht_ne' : extendedReesAlgebra.invParam I ≠ 0 := fun h ↦ by
    have hc := congrArg (fun g : R[T;T⁻¹] ↦ g.coeff (-1)) (congrArg Subtype.val h)
    simp [LaurentPolynomial.T_apply] at hc
  have : IsNoetherianRing (extendedReesAlgebra I) :=
    Algebra.FiniteType.isNoetherianRing R (extendedReesAlgebra I)
  have hQ : ((RingHom.ker ψ).map
      (Ideal.Quotient.mk (Ideal.span {extendedReesAlgebra.invParam I}))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rwa [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem])
  have hdrop_le : ((RingHom.ker ψ).height : WithBot ℕ∞) ≤
      ringKrullDim (extendedReesAlgebra I ⧸ Ideal.span {extendedReesAlgebra.invParam I}) + 1 := by
    rw [← Ideal.height_map_quotientMk_span_singleton_add_one
        (mem_nonZeroDivisors_of_ne_zero ht_ne') (RingHom.ker ψ) hTInv_M,
      WithBot.coe_add, WithBot.coe_one, PrimeSpectrum.height_eq_orderHeight ⟨_, hQ⟩]
    exact add_le_add_left (Order.height_le_krullDim (⟨_, hQ⟩ :
      PrimeSpectrum (extendedReesAlgebra I ⧸ Ideal.span {extendedReesAlgebra.invParam I}))) 1
  have heq_gr : ringKrullDim (extendedReesAlgebra I ⧸ Ideal.span {extendedReesAlgebra.invParam I}) =
        ringKrullDim I.AssociatedGraded :=
    @ringKrullDim_eq_of_ringEquiv _ I.AssociatedGraded _ _
      (extendedReesAlgebra.quotientInvParamEquivAssociatedGraded I).toRingEquiv
  have hle_succ : ringKrullDim R + 1 ≤ ringKrullDim I.AssociatedGraded + 1 := by
    refine (?_ : ringKrullDim R + 1 ≤ ((RingHom.ker ψ).height : WithBot ℕ∞)).trans
      (heq_gr ▸ hdrop_le)
    rw [← maximalIdeal_height_eq_ringKrullDim, ← WithBot.coe_one, ← WithBot.coe_add]
    exact WithBot.coe_le_coe.mpr hM_height
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at hle_succ ⊢
  cases hgr : ringKrullDim I.AssociatedGraded with
  | bot => rw [hgr] at hle_succ; exact absurd hle_succ (by simp)
  | coe a => rw [hgr] at hle_succ; cases a with
    | top => exact le_of_lt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))
    | coe n => norm_cast at hle_succ ⊢; omega

/-- *Polynomial normal cone* $(R / I)[X_0, \dots, X_{r-1}] \xrightarrow{\sim} \mathrm{gr}_I(R)$. -/
noncomputable def mvPolynomialAlgEquivAssociatedGraded {d r : ℕ} (hr : r ≤ d) {x : Fin d → R}
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) {I : Ideal R}
    (hI : I = Ideal.span (x '' {j : Fin d | (j : ℕ) < r})) :
    MvPolynomial (Fin r) (R ⧸ I) ≃ₐ[R ⧸ I] I.AssociatedGraded := by
  have : IsRegularLocalRing (R ⧸ I) :=
    isRegularLocalRing_quotient_of_regularSystem hr hx_span hx_rank hI
  have hdim_poly : ringKrullDim (MvPolynomial (Fin r) (R ⧸ I)) = (d : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_quotient_of_regularSystem hr hx_span hx_rank hI, Nat.card_fin]
    exact_mod_cast Nat.sub_add_cancel hr
  have : FiniteRingKrullDim (MvPolynomial (Fin r) (R ⧸ I)) := .of_ringKrullDim_eq_natCast hdim_poly
  have hdim_le : ringKrullDim (MvPolynomial (Fin r) (R ⧸ I)) ≤ ringKrullDim I.AssociatedGraded := by
    rw [hdim_poly, ← hx_rank, IsRegularLocalRing.spanFinrank_maximalIdeal]
    exact ringKrullDim_le_associatedGraded
      (by rw [hI, ← hx_span]; exact Ideal.span_mono (Set.image_subset_range x _))
  have hsurj := surjective_aeval_associatedGraded hr x I hI
  let φ := aeval (R := R ⧸ I) (fun j : Fin r ↦ Ideal.AssociatedGraded.mk I 1
    ⟨x (Fin.castLE hr j), by rw [pow_one, hI]; exact Ideal.subset_span ⟨_, j.isLt, rfl⟩⟩)
  exact AlgEquiv.ofBijective φ
    ⟨(RingHom.injective_iff_ringKrullDim_le_of_surjective φ.toRingHom hsurj).mpr hdim_le, hsurj⟩

/-- `mvPolynomialAlgEquivAssociatedGraded` sends `X j` to the degree-`1` class of
`x (Fin.castLE hr j)` in `I.AssociatedGraded`. -/
@[simp, grind =] theorem mvPolynomialAlgEquivAssociatedGraded_X {d r : ℕ} (hr : r ≤ d)
    {x : Fin d → R} (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) {I : Ideal R}
    (hI : I = Ideal.span (x '' {j : Fin d | (j : ℕ) < r})) (j : Fin r) :
    mvPolynomialAlgEquivAssociatedGraded hr hx_span hx_rank hI (X j) =
      Ideal.AssociatedGraded.mk I 1 ⟨x (Fin.castLE hr j), by
        rw [pow_one, hI]; exact Ideal.subset_span ⟨_, j.isLt, rfl⟩⟩ := by
  change (aeval (R := R ⧸ I) _) (X j) = _; rw [aeval_X]

/-- The inverse of `mvPolynomialAlgEquivAssociatedGraded` sends the degree-`1` class of
`x (Fin.castLE hr j)` in `I.AssociatedGraded` back to `X j`. -/
theorem mvPolynomialAlgEquivAssociatedGraded_symm_mk_one {d r : ℕ} (hr : r ≤ d)
    {x : Fin d → R} (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) {I : Ideal R}
    (hI : I = Ideal.span (x '' {j : Fin d | (j : ℕ) < r})) (j : Fin r) :
    (mvPolynomialAlgEquivAssociatedGraded hr hx_span hx_rank hI).symm
      (Ideal.AssociatedGraded.mk I 1 ⟨x (Fin.castLE hr j), by
        rw [pow_one, hI]; exact Ideal.subset_span ⟨_, j.isLt, rfl⟩⟩) = X j :=
  (mvPolynomialAlgEquivAssociatedGraded hr hx_span hx_rank hI).injective <| by
    rw [AlgEquiv.apply_symm_apply, mvPolynomialAlgEquivAssociatedGraded_X]

/-- *Polynomial normal cone of any regular quotient* $R / I$. -/
theorem exists_mvPolynomialAlgEquivAssociatedGraded_of_quotient (I : Ideal R)
    [IsRegularLocalRing (R ⧸ I)] : ∃ r : ℕ, r ≤ (maximalIdeal R).spanFinrank ∧
      Nonempty (MvPolynomial (Fin r) (R ⧸ I) ≃ₐ[R ⧸ I] I.AssociatedGraded) := by
  obtain ⟨d, r, x, hr, hx_span, hx_rank, hI⟩ := Ideal.exists_regularSystem_of_quotient I
  exact ⟨r, hx_rank ▸ hr, ⟨mvPolynomialAlgEquivAssociatedGraded hr hx_span hx_rank hI⟩⟩

/-- *Polynomial tangent cone* $(R / \mathfrak{m})[X_0, \dots, X_{d-1}] \xrightarrow{\sim}
\mathrm{gr}_{\mathfrak{m}}(R)$. -/
noncomputable def tangentConeAlgEquivMvPolynomial {d : ℕ} {x : Fin d → R}
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) :
    MvPolynomial (Fin d) (R ⧸ maximalIdeal R) ≃ₐ[R ⧸ maximalIdeal R]
      (maximalIdeal R).AssociatedGraded :=
  mvPolynomialAlgEquivAssociatedGraded le_rfl hx_span hx_rank <| by
    rw [← hx_span, show {j : Fin d | (j : ℕ) < d} = Set.univ by ext; simp, Set.image_univ]

/-- `tangentConeAlgEquivMvPolynomial` sends `X j` to the degree-`1` class of `x j` in
`(maximalIdeal R).AssociatedGraded`. -/
@[simp, grind =] theorem tangentConeAlgEquivMvPolynomial_X {d : ℕ} {x : Fin d → R}
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) (j : Fin d) :
    tangentConeAlgEquivMvPolynomial hx_span hx_rank
        (X j : MvPolynomial (Fin d) (R ⧸ maximalIdeal R)) =
      Ideal.AssociatedGraded.mk (maximalIdeal R) 1
        ⟨x j, by rw [pow_one, ← hx_span]; exact Ideal.subset_span ⟨j, rfl⟩⟩ :=
  mvPolynomialAlgEquivAssociatedGraded_X le_rfl hx_span hx_rank _ j

/-- The inverse of `tangentConeAlgEquivMvPolynomial` sends the degree-`1` class of `x j` in
`(maximalIdeal R).AssociatedGraded` back to `X j`. -/
theorem tangentConeAlgEquivMvPolynomial_symm_mk_one {d : ℕ} {x : Fin d → R}
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) (j : Fin d) :
    (tangentConeAlgEquivMvPolynomial hx_span hx_rank).symm
      (Ideal.AssociatedGraded.mk (maximalIdeal R) 1
        ⟨x j, by rw [pow_one, ← hx_span]; exact Ideal.subset_span ⟨j, rfl⟩⟩) = X j :=
  mvPolynomialAlgEquivAssociatedGraded_symm_mk_one le_rfl hx_span hx_rank _ j

/-- *Zariski tangent cone isomorphism with affine $d$-space* $\mathbb{A}^d_{R / \mathfrak{m}}$. -/
@[expose] noncomputable def tangentConeIsoAffineSpace {d : ℕ} {x : Fin d → R}
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) :
    IsLocalRing.tangentCone R ≅ Spec (.of (MvPolynomial (Fin d) (R ⧸ maximalIdeal R))) :=
  Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso
    (tangentConeAlgEquivMvPolynomial hx_span hx_rank).toRingEquiv).op

/-- Definitional unfolding of `tangentConeIsoAffineSpace`. -/
theorem tangentConeIsoAffineSpace_def {d : ℕ} {x : Fin d → R}
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) :
    tangentConeIsoAffineSpace hx_span hx_rank = Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso
      (tangentConeAlgEquivMvPolynomial hx_span hx_rank).toRingEquiv).op := rfl

/-- The forward morphism of `tangentConeIsoAffineSpace` is `Spec.map` of
`tangentConeAlgEquivMvPolynomial`. -/
@[simp, grind =] theorem tangentConeIsoAffineSpace_hom {d : ℕ} {x : Fin d → R}
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) :
    (tangentConeIsoAffineSpace hx_span hx_rank).hom = Spec.map (CommRingCat.ofHom
      (tangentConeAlgEquivMvPolynomial hx_span hx_rank).toRingEquiv.toRingHom) := rfl

/-- The inverse morphism of `tangentConeIsoAffineSpace` is `Spec.map` of the inverse of
`tangentConeAlgEquivMvPolynomial`. -/
@[simp, grind =] theorem tangentConeIsoAffineSpace_inv {d : ℕ} {x : Fin d → R}
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) :
    (tangentConeIsoAffineSpace hx_span hx_rank).inv = Spec.map (CommRingCat.ofHom
      (tangentConeAlgEquivMvPolynomial hx_span hx_rank).symm.toRingEquiv.toRingHom) := rfl

end PolynomialNormalCone

section AdicOrderMultiplicativity
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
/-- $\mathrm{ord}_{\mathfrak{m}}((a b)) = \mathrm{ord}_{\mathfrak{m}}((a)) +
\mathrm{ord}_{\mathfrak{m}}((b))$ on a regular local ring. -/
@[simp, grind =] theorem localOrder_span_singleton_mul (a b : R) :
    (Ideal.span {a * b}).localOrder =
      (Ideal.span {a}).localOrder + (Ideal.span {b}).localOrder := by
  rw [← Ideal.span_singleton_mul_span_singleton, Ideal.localOrder_mul]
end AdicOrderMultiplicativity
end IsRegularLocalRing
