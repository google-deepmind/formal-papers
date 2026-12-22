/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Congruence.Hom
public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.AlgebraicGeometry.Tropical.BerkovichSkeleton

import Mathlib.Algebra.Tropical.BigOperators

/-!
# Giansiracusa Bend Congruences, Affine Bend Loci, and Tropical Schemes

This module develops J. Giansiracusa and N. Giansiracusa's bend congruences on monoid semirings,
finite-infimum double-attainment equivalences on topped linear orders, universal bend quotient
algebras, nonarchimedean and Berkovich tropicalizations into bend loci, closedness of real
extended bend loci, and classical tropical hypersurfaces on `Fin d → ℝ`. All results in this
module are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `IsAddIdempotentSemiring`: typeclass for additively idempotent semirings (`a + a = a`),
  with instances for `IdempotentSemiring`, `AddMonoidAlgebra`, and `RingCon.Quotient`.
* `MinTropical.monoidHomEquivAddMonoidHom`: canonical equivalence
  `(Multiplicative S →* MinTropical α) ≃ (S →+ α)`.
* `AddMonoidAlgebra.eraseTerm`: term-deleted element `f.eraseTerm s₀` in `AddMonoidAlgebra O S`.
* `AddMonoidAlgebra.bendRel`, `AddMonoidAlgebra.bendCon`, `AddMonoidAlgebra.BendQuotient`,
  `AddMonoidAlgebra.bendQuotientMk`, `AddMonoidAlgebra.bendQuotientMapDomain`: elementary bend
  relations, generated Giansiracusa bend congruences, bend quotient algebras, canonical quotient
  maps, and functoriality under injective monoid homomorphisms.
* `AddMonoidAlgebra.tropEval`, `AddMonoidAlgebra.bendLocus`,
  `AddMonoidAlgebra.bendQuotientHomEquiv`: tropical evaluation homomorphisms, `T`-valued bend
  loci, and the universal property `(BendQuotient ℱ →ₐ[O] T) ≃ bendLocus ℱ T`.
* `AddMonoidAlgebra.coeCompAddHom`, `AddMonoidAlgebra.tropBendLocus`: torus embedding into
  `S →+ WithTop Γ` and extended tropical bend loci.
* `AddMonoidAlgebra.coeffTrop`, `AddMonoidAlgebra.semivalTropPoint`,
  `AddMonoidAlgebra.addValCoeffTrop`, `AddMonoidAlgebra.addValTropPoint`: coefficient
  tropicalization and coordinate tropicalization for nonarchimedean semivaluations and bundled
  `AddValuation`s.
* `BerkovichSeminorm.negLog`, `BerkovichSeminorm.tropMonoid`: negative-logarithm additive
  valuation and monoid-algebra tropicalization of Berkovich seminorms.
* `AddMonoidHom.piIntWithTopEquiv`: canonical identification
  `((Fin d → ℤ) →+ WithTop Γ) ≃ (Fin d → Γ)`.

## Main results

* `Finset.forall_inf_erase_eq_iff`, `Finset.forall_inf_erase_eq_iff_inf_eq_top`: in a topped
  linear order, deleting any single element leaves a finite infimum unchanged iff all terms are
  `⊤` or the minimum is attained at least twice.
* `AddMonoidAlgebra.mem_bendLocus_iff_eraseTerm`, `AddMonoidAlgebra.bendLocus_image_mapDomain`:
  elementary-pair characterization and preimage functoriality for `bendLocus`.
* `AddMonoidAlgebra.mem_tropBendLocus_iff`, `AddMonoidAlgebra.coeComp_mem_tropBendLocus_iff`:
  extended and torus double-attainment bend locus theorems.
* `AddMonoidAlgebra.tropBendLocus_singleton_single`,
  `AddMonoidAlgebra.coeComp_notMem_tropBendLocus_singleton_single`,
  `AddMonoidAlgebra.nonempty_tropBendLocus_singleton_single_nat`: boundary monomial vanishing
  versus empty torus bend locus.
* `AddMonoidAlgebra.tropPoint_mem_tropBendLocus_of_eval_eq_top`,
  `AddMonoidAlgebra.addValPoint_mem_tropBendLocus`: nonarchimedean semivaluation and
  `AddValuation` tropicalization into the bend locus.
* `AddMonoidAlgebra.isClosed_tropBendLocus_real`,
  `AddMonoidAlgebra.isClosed_image_coe_tropBendLocus_real`: closedness of real extended affine
  bend loci in `TauCeti.Toric.AffineExtendedTrop S` and `S → WithTop ℝ`.
* `BerkovichSeminorm.tropMonoid_comap_quotient_mem_tropBendLocus`,
  `BerkovichSeminorm.closure_tropMonoid_subset_tropBendLocus`: inclusion of Berkovich quotient
  tropicalizations and their topological closure in the bend locus.
* `AddMonoidAlgebra.piIntWithTopEquiv_symm_mem_tropBendLocus_singleton_iff`,
  `AddMonoidAlgebra.exists_mem_and_notMem_tropBendLocus_fin2_real`: classical tropical
  hypersurface specialization on `Fin d → ℝ` and nontrivial positive/negative witnesses in
  dimension `2`.

## References

* J. Giansiracusa and N. Giansiracusa, *Equations of tropical varieties*, Duke Math. J. **165**
  (2016), no. 18, 3379–3433, doi:10.1215/00127094-3645544.
* D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in
  Mathematics **161**, American Mathematical Society, Providence, RI, 2015,
  doi:10.1090/gsm/161.

## Tags

tropical geometry, bend congruence, tropical scheme, bend locus, Berkovich tropicalization
-/

public section

open scoped Topology

/-! ### 1. Finite-Infimum Deletion Equivalence in Topped Linear Orders -/
namespace Finset
section ToppedLinearOrder
variable {ι L : Type*} [LinearOrder L] [OrderTop L]
/-- In a linearly ordered type `L` with a top element `⊤`, deleting any single element `j ∈ I`
leaves `I.inf a` unchanged iff either `a i = ⊤` on `I` or `I.inf a` is attained twice in `I`. -/
theorem forall_inf_erase_eq_iff [DecidableEq ι] (I : Finset ι) (a : ι → L) :
    (∀ j ∈ I, (I.erase j).inf a = I.inf a) ↔
      (∀ i ∈ I, a i = ⊤) ∨ ∃ i₁ ∈ I, ∃ i₂ ∈ I, i₁ ≠ i₂ ∧ a i₁ = I.inf a ∧ a i₂ = I.inf a := by
  refine ⟨fun h ↦ ?_, fun h j hj ↦ ?_⟩
  · by_cases htop : ∀ i ∈ I, a i = ⊤
    · exact Or.inl htop
    · right; push Not at htop; obtain ⟨i₀, hi₀, hai₀⟩ := htop
      obtain ⟨i₁, hi₁, hmin₁⟩ := Finset.exists_mem_eq_inf I ⟨i₀, hi₀⟩ a
      have hm_ne_top : I.inf a ≠ ⊤ := fun hm ↦ hai₀ (top_unique (hm ▸ Finset.inf_le hi₀))
      have herase_eq : (I.erase i₁).inf a = I.inf a := h i₁ hi₁
      have herase_ne : (I.erase i₁).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.inf_empty] at herase_eq
        exact hm_ne_top herase_eq.symm
      obtain ⟨i₂, hi₂, hmin₂⟩ := Finset.exists_mem_eq_inf (I.erase i₁) herase_ne a
      rw [Finset.mem_erase] at hi₂
      exact ⟨i₁, hi₁, i₂, hi₂.2, hi₂.1.symm, hmin₁.symm, (herase_eq ▸ hmin₂).symm⟩
  · rcases h with htop | ⟨i₁, hi₁, i₂, hi₂, hne, hm₁, hm₂⟩
    · rw [top_unique (Finset.le_inf fun i hi ↦ (htop i (Finset.mem_of_mem_erase hi)).ge),
        top_unique (Finset.le_inf fun i hi ↦ (htop i hi).ge)]
    · refine le_antisymm ?_ (Finset.inf_mono (Finset.erase_subset j I))
      by_cases hj₁ : i₁ = j
      · have hj₂ : i₂ ≠ j := fun h₂ ↦ hne (hj₁.trans h₂.symm)
        exact (Finset.inf_le (Finset.mem_erase.mpr ⟨hj₂, hi₂⟩)).trans_eq hm₂
      · exact (Finset.inf_le (Finset.mem_erase.mpr ⟨hj₁, hi₁⟩)).trans_eq hm₁

/-- Variant of `Finset.forall_inf_erase_eq_iff` phrased with `I.inf a = ⊤`. -/
theorem forall_inf_erase_eq_iff_inf_eq_top [DecidableEq ι] (I : Finset ι) (a : ι → L) :
    (∀ j ∈ I, (I.erase j).inf a = I.inf a) ↔
      I.inf a = ⊤ ∨ ∃ i₁ ∈ I, ∃ i₂ ∈ I, i₁ ≠ i₂ ∧ a i₁ = I.inf a ∧ a i₂ = I.inf a := by
  have htop_iff : (∀ i ∈ I, a i = ⊤) ↔ I.inf a = ⊤ :=
    ⟨fun h ↦ top_unique (Finset.le_inf fun i hi ↦ (h i hi).ge),
      fun h i hi ↦ top_unique (h ▸ Finset.inf_le hi)⟩
  rw [forall_inf_erase_eq_iff, htop_iff]

end ToppedLinearOrder
end Finset

/-! ### 2. Additively Idempotent Semirings and Tropical Monoid Homomorphisms -/
section AddIdempotent
/-- A semiring `R` is additively idempotent if `a + a = a` for every `a : R`. -/
class IsAddIdempotentSemiring (R : Type*) [Semiring R] : Prop where
  /-- Idempotence of addition: `a + a = a`. -/
  add_idem : ∀ a : R, a + a = a

/-- Simp lemma rewriting `a + a` to `a` in any `IsAddIdempotentSemiring`. -/
@[simp, grind =]
theorem IsAddIdempotentSemiring.add_self {R : Type*} [Semiring R] [IsAddIdempotentSemiring R]
    (a : R) : a + a = a := IsAddIdempotentSemiring.add_idem a

namespace IdempotentSemiring
/-- Every absorptive `IdempotentSemiring` is an `IsAddIdempotentSemiring`. -/
instance (priority := low) instIsAddIdempotentSemiring {O : Type*} [IdempotentSemiring O] :
    IsAddIdempotentSemiring O where add_idem := IdempotentSemiring.add_idem

end IdempotentSemiring

namespace AddMonoidAlgebra
/-- `AddMonoidAlgebra O S` over an additively idempotent semiring `O` inherits `a + a = a`. -/
instance instIsAddIdempotentSemiring {O S : Type*} [Semiring O]
    [IsAddIdempotentSemiring O] [AddMonoid S] :
    IsAddIdempotentSemiring (AddMonoidAlgebra O S) where
  add_idem f := by ext s; exact IsAddIdempotentSemiring.add_idem (f.coeff s)

end AddMonoidAlgebra

namespace RingCon.Quotient
/-- Any quotient of an additively idempotent semiring by `c : RingCon B` inherits `a + a = a`. -/
instance instIsAddIdempotentSemiring {B : Type*} [Semiring B]
    [IsAddIdempotentSemiring B] (c : RingCon B) : IsAddIdempotentSemiring c.Quotient where
  add_idem := Quotient.ind fun b ↦ congrArg c.mk' (IsAddIdempotentSemiring.add_idem b)

end RingCon.Quotient

/-- Non-vacuity positive witness: `MinTropical (WithTop ℝ)` is nontrivial and additively
idempotent. -/
theorem isAddIdempotentSemiring_minTropical_withTop_real :
    Nontrivial (MinTropical (WithTop ℝ)) ∧ IsAddIdempotentSemiring (MinTropical (WithTop ℝ)) :=
  ⟨inferInstance, inferInstance⟩

/-- Non-vacuity negative witness: `ℤ` is not additively idempotent since `1 + 1 = 2 ≠ 1`. -/
theorem not_isAddIdempotentSemiring_int : ¬ IsAddIdempotentSemiring ℤ :=
  fun h ↦ absurd (h.add_idem 1) (by decide)

end AddIdempotent

namespace MinTropical
section MonoidHomBridge
variable {S α : Type*} [AddMonoid S] [AddMonoid α]
/-- Canonical bijection `(Multiplicative S →* MinTropical α) ≃ (S →+ α)` via `untrop` and `trop`. -/
@[expose]
def monoidHomEquivAddMonoidHom : (Multiplicative S →* MinTropical α) ≃ (S →+ α) where
  toFun ξ := { toFun := fun s ↦ untrop (ξ (.ofAdd s)), map_zero' := by simp,
               map_add' := fun s t ↦ by simp [ofAdd_add] }
  invFun x := { toFun := fun s ↦ trop (x s.toAdd), map_one' := by simp,
                map_mul' := fun s t ↦ by simp [toAdd_mul] }
  left_inv ξ := by ext s; simp
  right_inv x := by ext s; simp

/-- Forward evaluation of `MinTropical.monoidHomEquivAddMonoidHom`. -/
@[simp, grind =]
theorem monoidHomEquivAddMonoidHom_apply (ξ : Multiplicative S →* MinTropical α) (s : S) :
    monoidHomEquivAddMonoidHom ξ s = untrop (ξ (Multiplicative.ofAdd s)) := rfl

/-- Inverse evaluation of `MinTropical.monoidHomEquivAddMonoidHom`. -/
@[simp, grind =]
theorem monoidHomEquivAddMonoidHom_symm_apply (x : S →+ α) (s : Multiplicative S) :
    monoidHomEquivAddMonoidHom.symm x s = trop (x s.toAdd) := rfl

/-- Evaluation of `monoidHomEquivAddMonoidHom.symm x` on `Multiplicative.ofAdd s`. -/
theorem monoidHomEquivAddMonoidHom_symm_apply_ofAdd (x : S →+ α) (s : S) :
    monoidHomEquivAddMonoidHom.symm x (Multiplicative.ofAdd s) = trop (x s) := rfl

end MonoidHomBridge
end MinTropical

/-! ### 3. Term Deletion, Bend Congruences, Bend Quotients, and Universal Bend Loci -/
namespace AddMonoidAlgebra
section EraseAndCongruence
variable {O S S' : Type*} [Semiring O]
/-- The term-deleted element `f.eraseTerm s₀` in `AddMonoidAlgebra O S`. -/
@[expose]
noncomputable def eraseTerm (f : AddMonoidAlgebra O S) (s₀ : S) : AddMonoidAlgebra O S :=
  f.erase s₀

/-- Definitional unfolding of `AddMonoidAlgebra.eraseTerm`. -/
theorem eraseTerm_def (f : AddMonoidAlgebra O S) (s₀ : S) : f.eraseTerm s₀ = f.erase s₀ := rfl

/-- Coefficient function of `f.eraseTerm s₀` is `f.coeff.erase s₀`. -/
@[simp, grind =]
theorem coeff_eraseTerm (f : AddMonoidAlgebra O S) (s₀ : S) :
    (f.eraseTerm s₀).coeff = f.coeff.erase s₀ := rfl

/-- Pointwise coefficient formula for `f.eraseTerm s₀`. -/
theorem coeff_eraseTerm_apply [DecidableEq S] (f : AddMonoidAlgebra O S) (s₀ s : S) :
    (f.eraseTerm s₀).coeff s = if s = s₀ then 0 else f.coeff s := Finsupp.erase_apply

/-- Deleting term `s₀` sets the coefficient at `s₀` to `0`. -/
theorem coeff_eraseTerm_same (f : AddMonoidAlgebra O S) (s₀ : S) :
    (f.eraseTerm s₀).coeff s₀ = 0 := Finsupp.erase_same

/-- Deleting term `s₀` leaves coefficients at `s ≠ s₀` unchanged. -/
theorem coeff_eraseTerm_of_ne (f : AddMonoidAlgebra O S) {s₀ s : S} (h : s ≠ s₀) :
    (f.eraseTerm s₀).coeff s = f.coeff s := Finsupp.erase_ne h

/-- Support deletion identity `(f.eraseTerm s₀).coeff.support = f.coeff.support.erase s₀`. -/
theorem support_coeff_eraseTerm [DecidableEq S] (f : AddMonoidAlgebra O S) (s₀ : S) :
    (f.eraseTerm s₀).coeff.support = f.coeff.support.erase s₀ := Finsupp.support_erase

/-- Erasing any term from `0` yields `0`. -/
@[simp]
theorem eraseTerm_zero (s₀ : S) : (0 : AddMonoidAlgebra O S).eraseTerm s₀ = 0 := erase_zero s₀

/-- If `s₀` does not lie in `f.coeff.support`, deleting `s₀` leaves `f` unchanged. -/
theorem eraseTerm_of_notMem_support {f : AddMonoidAlgebra O S} {s₀ : S}
    (hs₀ : s₀ ∉ f.coeff.support) : f.eraseTerm s₀ = f := by
  ext s
  classical
  rw [coeff_eraseTerm_apply]
  split_ifs with h
  · subst h; exact (Finsupp.notMem_support_iff.mp hs₀).symm
  · rfl

/-- Decomposition of `f : AddMonoidAlgebra O S` into its `s₀`-monomial plus `f.eraseTerm s₀`. -/
@[simp]
theorem single_add_eraseTerm (f : AddMonoidAlgebra O S) (s₀ : S) :
    single s₀ (f.coeff s₀) + f.eraseTerm s₀ = f := single_add_erase s₀ f

/-- Along an injective map `g : S → S'`, `mapDomain g` commutes with `eraseTerm`. -/
theorem mapDomain_eraseTerm {g : S → S'} (hg : Function.Injective g)
    (f : AddMonoidAlgebra O S) (s₀ : S) :
    mapDomain g (f.eraseTerm s₀) = (mapDomain g f).eraseTerm (g s₀) := by
  ext t
  classical
  simp only [coeff_eraseTerm, coeff_mapDomain, Finsupp.erase_apply]
  split_ifs with hgt
  · subst hgt; rw [Finsupp.mapDomain_apply_of_injective hg, Finsupp.erase_same]
  · by_cases ht : ∃ s, g s = t
    · obtain ⟨s, rfl⟩ := ht
      rw [Finsupp.mapDomain_apply_of_injective hg, Finsupp.mapDomain_apply_of_injective hg,
        Finsupp.erase_ne (fun h ↦ hgt (congrArg g h))]
    · push Not at ht
      rw [Finsupp.mapDomain_of_notMem_range, Finsupp.mapDomain_of_notMem_range] <;>
        exact fun ⟨s, hs⟩ ↦ ht s hs

/-- Elementary Giansiracusa bend relation `bendRel ℱ` relating `f ∈ ℱ` to `f.eraseTerm s` for
`s ∈ f.coeff.support`. -/
@[expose]
def bendRel (ℱ : Set (AddMonoidAlgebra O S)) (g₁ g₂ : AddMonoidAlgebra O S) : Prop :=
  ∃ f ∈ ℱ, ∃ s ∈ f.coeff.support, g₁ = f ∧ g₂ = f.eraseTerm s

/-- Definitional unfolding of `AddMonoidAlgebra.bendRel`. -/
theorem bendRel_def (ℱ : Set (AddMonoidAlgebra O S)) (g₁ g₂ : AddMonoidAlgebra O S) :
    bendRel ℱ g₁ g₂ = (∃ f ∈ ℱ, ∃ s ∈ f.coeff.support, g₁ = f ∧ g₂ = f.eraseTerm s) := rfl

/-- Existential characterization of `AddMonoidAlgebra.bendRel`. -/
@[grind =]
theorem bendRel_iff {ℱ : Set (AddMonoidAlgebra O S)} {g₁ g₂ : AddMonoidAlgebra O S} :
    bendRel ℱ g₁ g₂ ↔ ∃ f ∈ ℱ, ∃ s ∈ f.coeff.support, g₁ = f ∧ g₂ = f.eraseTerm s := Iff.rfl

/-- The bend relation generated by `∅` is empty. -/
theorem bendRel_empty (g₁ g₂ : AddMonoidAlgebra O S) :
    ¬ bendRel (∅ : Set (AddMonoidAlgebra O S)) g₁ g₂ := by simp [bendRel_iff]

/-- Monotonicity of `AddMonoidAlgebra.bendRel` under inclusion of generator sets. -/
theorem bendRel_mono {ℱ₁ ℱ₂ : Set (AddMonoidAlgebra O S)} (h : ℱ₁ ⊆ ℱ₂)
    {g₁ g₂ : AddMonoidAlgebra O S} (hr : bendRel ℱ₁ g₁ g₂) : bendRel ℱ₂ g₁ g₂ := by
  rcases hr with ⟨f₀, hf₀, s, hs, hg₁, hg₂⟩; exact ⟨f₀, h hf₀, s, hs, hg₁, hg₂⟩

end EraseAndCongruence

section BendQuotientAPI
variable {O S : Type*} [Semiring O] [AddMonoid S]
/-- The Giansiracusa bend congruence `bendCon ℱ` generated by `bendRel ℱ`. -/
@[expose]
noncomputable def bendCon (ℱ : Set (AddMonoidAlgebra O S)) : RingCon (AddMonoidAlgebra O S) :=
  ringConGen (bendRel ℱ)

/-- Definitional unfolding of `AddMonoidAlgebra.bendCon`. -/
theorem bendCon_def (ℱ : Set (AddMonoidAlgebra O S)) : bendCon ℱ = ringConGen (bendRel ℱ) := rfl

/-- Generating `bendCon ℱ` over `s ∈ f.coeff.support` agrees with generating over all `s : S`. -/
theorem bendCon_eq_ringConGen_univ (ℱ : Set (AddMonoidAlgebra O S)) :
    bendCon ℱ = ringConGen (fun g₁ g₂ ↦ ∃ f ∈ ℱ, ∃ s : S, g₁ = f ∧ g₂ = f.eraseTerm s) := by
  refine le_antisymm (RingCon.ringConGen_mono ?_) (RingCon.ringConGen_le.mpr ?_)
  · rintro g₁ g₂ ⟨f₀, hf₀, s, -, hg₁, hg₂⟩; exact ⟨f₀, hf₀, s, hg₁, hg₂⟩
  · rintro g₁ g₂ ⟨f₀, hf₀, s, hg₁, hg₂⟩
    by_cases hs : s ∈ f₀.coeff.support
    · exact RingCon.le_ringConGen _ _ ⟨f₀, hf₀, s, hs, hg₁, hg₂⟩
    · rw [hg₁, hg₂, eraseTerm_of_notMem_support hs]; exact (bendCon ℱ).refl f₀

/-- Every `f ∈ ℱ` is `bendCon ℱ`-congruent to `f.eraseTerm s`. -/
theorem eraseTerm_bendCon {ℱ : Set (AddMonoidAlgebra O S)} {f : AddMonoidAlgebra O S}
    (hf : f ∈ ℱ) (s : S) : bendCon ℱ f (f.eraseTerm s) := by
  rw [bendCon_eq_ringConGen_univ]; exact RingCon.le_ringConGen _ _ ⟨f, hf, s, rfl, rfl⟩

/-- The bend congruence of `∅` is the diagonal congruence `⊥`. -/
@[simp]
theorem bendCon_empty : bendCon (∅ : Set (AddMonoidAlgebra O S)) = ⊥ := by
  rw [eq_bot_iff, bendCon, RingCon.ringConGen_le]
  exact fun g₁ g₂ hr ↦ (bendRel_empty g₁ g₂ hr).elim

/-- Monotonicity of `bendCon` with respect to generator inclusion. -/
theorem bendCon_mono {ℱ₁ ℱ₂ : Set (AddMonoidAlgebra O S)} (h : ℱ₁ ⊆ ℱ₂) :
    bendCon ℱ₁ ≤ bendCon ℱ₂ := RingCon.ringConGen_mono fun _ _ hr ↦ bendRel_mono h hr

/-- The Giansiracusa bend quotient semiring `AddMonoidAlgebra O S ⧸ bendCon ℱ`. -/
abbrev BendQuotient (ℱ : Set (AddMonoidAlgebra O S)) : Type _ := (bendCon ℱ).Quotient

end BendQuotientAPI

section BendQuotientMorphisms
variable {O S S' : Type*} [CommSemiring O] [AddMonoid S] [AddMonoid S']
/-- The canonical quotient `O`-algebra homomorphism `AddMonoidAlgebra O S →ₐ[O] BendQuotient ℱ`. -/
@[expose]
noncomputable def bendQuotientMk (ℱ : Set (AddMonoidAlgebra O S)) :
    AddMonoidAlgebra O S →ₐ[O] BendQuotient ℱ := (bendCon ℱ).mkₐ O

/-- Definitional unfolding of `AddMonoidAlgebra.bendQuotientMk`. -/
theorem bendQuotientMk_def (ℱ : Set (AddMonoidAlgebra O S)) :
    bendQuotientMk ℱ = (bendCon ℱ).mkₐ O := rfl

/-- The quotient algebra homomorphism `bendQuotientMk ℱ` is surjective. -/
theorem bendQuotientMk_surjective (ℱ : Set (AddMonoidAlgebra O S)) :
    Function.Surjective (bendQuotientMk ℱ) := (bendCon ℱ).mkₐ_surjective

/-- Equality in `BendQuotient ℱ` holds if and only if the representatives are
`bendCon ℱ`-related. -/
@[simp]
theorem bendQuotientMk_eq_iff {ℱ : Set (AddMonoidAlgebra O S)} {g₁ g₂ : AddMonoidAlgebra O S} :
    bendQuotientMk ℱ g₁ = bendQuotientMk ℱ g₂ ↔ bendCon ℱ g₁ g₂ := (bendCon ℱ).eq

/-- In `BendQuotient ℱ`, `f ∈ ℱ` identifies with `f.eraseTerm s`. -/
theorem bendQuotientMk_eraseTerm {ℱ : Set (AddMonoidAlgebra O S)} {f : AddMonoidAlgebra O S}
    (hf : f ∈ ℱ) (s : S) : bendQuotientMk ℱ f = bendQuotientMk ℱ (f.eraseTerm s) :=
  bendQuotientMk_eq_iff.mpr (eraseTerm_bendCon hf s)

/-- An injective `g : S →+ S'` induces `BendQuotient ℱ →ₐ[O] BendQuotient (mapDomain g '' ℱ)`. -/
@[expose]
noncomputable def bendQuotientMapDomain {g : S →+ S'} (hg : Function.Injective g)
    (ℱ : Set (AddMonoidAlgebra O S)) :
    BendQuotient ℱ →ₐ[O] BendQuotient (mapDomain g '' ℱ) :=
  (bendCon ℱ).liftₐ ((bendQuotientMk (mapDomain g '' ℱ)).comp (mapDomainAlgHom O O g)) <| by
    rw [bendCon, RingCon.ringConGen_le]
    rintro g₁ g₂ ⟨f₀, hf₀, s, -, hg₁, hg₂⟩; rw [hg₁, hg₂]
    change bendQuotientMk (mapDomain g '' ℱ) (mapDomain g f₀) =
      bendQuotientMk (mapDomain g '' ℱ) (mapDomain g (f₀.eraseTerm s))
    rw [mapDomain_eraseTerm hg]
    exact bendQuotientMk_eraseTerm (⟨f₀, hf₀, rfl⟩ : mapDomain g f₀ ∈ mapDomain g '' ℱ) (g s)

/-- Action of `bendQuotientMapDomain hg ℱ` on a quotient class `bendQuotientMk ℱ f`. -/
@[simp]
theorem bendQuotientMapDomain_mk {g : S →+ S'} (hg : Function.Injective g)
    (ℱ : Set (AddMonoidAlgebra O S)) (f : AddMonoidAlgebra O S) :
    bendQuotientMapDomain hg ℱ (bendQuotientMk ℱ f) =
      bendQuotientMk (mapDomain g '' ℱ) (mapDomain g f) := rfl

end BendQuotientMorphisms

section BendEvalAndLocus
variable {O S S' : Type*} [CommSemiring O] [AddMonoid S] [AddMonoid S']
/-- The `O`-algebra evaluation `AddMonoidAlgebra O S →ₐ[O] T` from `ξ : Multiplicative S →* T`. -/
@[expose]
noncomputable def tropEval {T : Type*} [Semiring T] [Algebra O T] (ξ : Multiplicative S →* T) :
    AddMonoidAlgebra O S →ₐ[O] T := AddMonoidAlgebra.lift O T S ξ

/-- The `T`-valued bend locus `bendLocus ℱ T ⊆ (Multiplicative S →* T)` equalizing `bendCon ℱ`. -/
@[expose]
def bendLocus (ℱ : Set (AddMonoidAlgebra O S)) (T : Type*) [Semiring T] [Algebra O T] :
    Set (Multiplicative S →* T) :=
  {ξ | ∀ g₁ g₂, bendCon ℱ g₁ g₂ → tropEval ξ g₁ = tropEval ξ g₂}

variable {T : Type*} [Semiring T] [Algebra O T]
/-- Definitional unfolding of `AddMonoidAlgebra.tropEval`. -/
theorem tropEval_def (ξ : Multiplicative S →* T) :
    tropEval (O := O) ξ = AddMonoidAlgebra.lift O T S ξ := rfl

/-- Evaluation of `tropEval ξ` on a single monomial `single s c`. -/
@[simp, grind =]
theorem tropEval_single (ξ : Multiplicative S →* T) (s : S) (c : O) :
    tropEval ξ (single s c) = algebraMap O T c * ξ (Multiplicative.ofAdd s) := by
  rw [tropEval, lift_single, Algebra.smul_def]

/-- Contravariant compatibility of `tropEval` with `AddMonoidAlgebra.mapDomain`. -/
@[simp]
theorem tropEval_mapDomain (g : S →+ S') (ξ : Multiplicative S' →* T)
    (f : AddMonoidAlgebra O S) :
    tropEval ξ (mapDomain g f) = tropEval (ξ.comp g.toMultiplicative) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [mapDomain_add, ih₁, ih₂]
  | single s c => simp

/-- Definitional unfolding of `AddMonoidAlgebra.bendLocus`. -/
theorem bendLocus_def (ℱ : Set (AddMonoidAlgebra O S)) :
    bendLocus ℱ T = {ξ | ∀ g₁ g₂, bendCon ℱ g₁ g₂ → tropEval ξ g₁ = tropEval ξ g₂} := rfl

/-- Membership characterization of `bendLocus ℱ T` in terms of `bendCon ℱ`. -/
@[grind =]
theorem mem_bendLocus_iff_bendCon {ℱ : Set (AddMonoidAlgebra O S)} {ξ : Multiplicative S →* T} :
    ξ ∈ bendLocus ℱ T ↔ ∀ g₁ g₂, bendCon ℱ g₁ g₂ → tropEval ξ g₁ = tropEval ξ g₂ := Iff.rfl

/-- Elementary-pair characterization of `bendLocus ℱ T` via `f.eraseTerm s` on `f.coeff.support`. -/
theorem mem_bendLocus_iff_eraseTerm {ℱ : Set (AddMonoidAlgebra O S)}
    {ξ : Multiplicative S →* T} :
    ξ ∈ bendLocus ℱ T ↔
      ∀ f ∈ ℱ, ∀ s ∈ f.coeff.support, tropEval ξ f = tropEval ξ (f.eraseTerm s) := by
  change bendCon ℱ ≤ RingCon.ker (tropEval ξ).toRingHom ↔ _
  rw [bendCon, RingCon.ringConGen_le]
  refine ⟨fun h f₀ hf₀ s hs ↦ h _ _ ⟨f₀, hf₀, s, hs, rfl, rfl⟩, ?_⟩
  rintro h g₁ g₂ ⟨f₀, hf₀, s, hs, hg₁, hg₂⟩; rw [hg₁, hg₂]; exact h f₀ hf₀ s hs

/-- Variant of `mem_bendLocus_iff_eraseTerm` quantifying over all `s : S`. -/
theorem mem_bendLocus_iff_forall_eraseTerm {ℱ : Set (AddMonoidAlgebra O S)}
    {ξ : Multiplicative S →* T} :
    ξ ∈ bendLocus ℱ T ↔ ∀ f ∈ ℱ, ∀ s : S, tropEval ξ f = tropEval ξ (f.eraseTerm s) := by
  rw [mem_bendLocus_iff_eraseTerm]
  refine ⟨fun h f₀ hf₀ s ↦ ?_, fun h f₀ hf₀ s _ ↦ h f₀ hf₀ s⟩
  by_cases hs : s ∈ f₀.coeff.support
  · exact h f₀ hf₀ s hs
  · rw [eraseTerm_of_notMem_support hs]

/-- Universal property bijection `(BendQuotient ℱ →ₐ[O] T) ≃ bendLocus ℱ T`. -/
@[expose]
noncomputable def bendQuotientHomEquiv (ℱ : Set (AddMonoidAlgebra O S)) :
    (BendQuotient ℱ →ₐ[O] T) ≃ bendLocus ℱ T :=
  ((bendCon ℱ).liftₐEquiv (R := O) (P := T)).symm.trans
    { toFun := fun f ↦ ⟨(AddMonoidAlgebra.lift O T S).symm f.val, fun g₁ g₂ hg ↦ by
        rw [tropEval_def, Equiv.apply_symm_apply]; exact f.property hg⟩
      invFun := fun ξ ↦ ⟨tropEval ξ.val, fun g₁ g₂ hg ↦ mem_bendLocus_iff_bendCon.mp ξ.property g₁
          g₂ hg⟩
      left_inv := fun f ↦ Subtype.ext ((AddMonoidAlgebra.lift O T S).apply_symm_apply f.val)
      right_inv := fun ξ ↦ Subtype.ext ((AddMonoidAlgebra.lift O T S).symm_apply_apply ξ.val) }

/-- Forward action of `bendQuotientHomEquiv ℱ` evaluated at `s : Multiplicative S`. -/
@[simp, grind =]
theorem bendQuotientHomEquiv_apply_coe (ℱ : Set (AddMonoidAlgebra O S))
    (Φ : BendQuotient ℱ →ₐ[O] T) (s : Multiplicative S) :
    (bendQuotientHomEquiv ℱ Φ : Multiplicative S →* T) s =
      Φ (bendQuotientMk ℱ (single s.toAdd 1)) := rfl

/-- Inverse action of `bendQuotientHomEquiv ℱ` evaluated on `bendQuotientMk ℱ f`. -/
@[simp, grind =]
theorem bendQuotientHomEquiv_symm_apply_mk (ℱ : Set (AddMonoidAlgebra O S))
    (ξ : bendLocus ℱ T) (f : AddMonoidAlgebra O S) :
    (bendQuotientHomEquiv ℱ).symm ξ (bendQuotientMk ℱ f) = tropEval ξ.val f := rfl

/-- The `T`-valued bend locus of `∅` is `Set.univ`. -/
@[simp]
theorem bendLocus_empty : bendLocus (∅ : Set (AddMonoidAlgebra O S)) T = Set.univ := by
  ext ξ; rw [mem_bendLocus_iff_eraseTerm]; simp

/-- Antitonicity of `bendLocus` with respect to generator inclusion. -/
theorem bendLocus_anti {ℱ₁ ℱ₂ : Set (AddMonoidAlgebra O S)} (h : ℱ₁ ⊆ ℱ₂) :
    bendLocus ℱ₂ T ⊆ bendLocus ℱ₁ T := fun _ hξ _ _ hg ↦ hξ _ _ (bendCon_mono h hg)

/-- Arbitrary union-to-intersection identity for `bendLocus`. -/
@[simp]
theorem bendLocus_iUnion {ι : Sort*} (ℱ : ι → Set (AddMonoidAlgebra O S)) :
    bendLocus (⋃ i, ℱ i) T = ⋂ i, bendLocus (ℱ i) T := by
  ext ξ
  simp only [mem_bendLocus_iff_eraseTerm, Set.mem_iUnion, Set.mem_iInter, forall_exists_index]
  exact ⟨fun h i f₀ hf₀ s hs ↦ h f₀ i hf₀ s hs, fun h f₀ i hf₀ s hs ↦ h i f₀ hf₀ s hs⟩

/-- Preimage bend locus identity along an injective `g : S →+ S'`. -/
theorem bendLocus_image_mapDomain {g : S →+ S'} (hg : Function.Injective g)
    (ℱ : Set (AddMonoidAlgebra O S)) :
    bendLocus (mapDomain g '' ℱ) T =
      (fun ξ : Multiplicative S' →* T ↦ ξ.comp g.toMultiplicative) ⁻¹' bendLocus ℱ T := by
  ext ξ
  simp only [Set.mem_preimage, mem_bendLocus_iff_forall_eraseTerm, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun h f₀ hf₀ s ↦ ?_, fun h f₀ hf₀ t ↦ ?_⟩
  · have hgs := h f₀ hf₀ (g s)
    rwa [← mapDomain_eraseTerm hg, tropEval_mapDomain, tropEval_mapDomain] at hgs
  · by_cases ht : ∃ s, g s = t
    · obtain ⟨s, rfl⟩ := ht
      rw [← mapDomain_eraseTerm hg, tropEval_mapDomain, tropEval_mapDomain]; exact h f₀ hf₀ s
    · push Not at ht
      have hnotMem : t ∉ (mapDomain g f₀).coeff.support := by
        rw [coeff_mapDomain, Finsupp.mem_support_iff, Finsupp.mapDomain_of_notMem_range]
        · exact not_not.mpr rfl
        · exact fun ⟨s, hs⟩ ↦ ht s hs
      rw [eraseTerm_of_notMem_support hnotMem]

end BendEvalAndLocus

/-! ### 4. Double-Attainment Bend Locus Theorem and Torus vs. Boundary Monomials -/
section CoeCompAPI
/-- Canonical embedding of finite tropical torus points `S →+ Γ` into `S →+ WithTop Γ`. -/
@[expose]
def coeCompAddHom {S Γ : Type*} [AddCommMonoid S] [AddCommMonoid Γ] (x : S →+ Γ) :
    S →+ WithTop Γ where
  toFun s := (x s : WithTop Γ)
  map_zero' := by simp
  map_add' s t := by simp [WithTop.coe_add]

/-- Pointwise evaluation of `coeCompAddHom x` at `s : S` equals `(x s : WithTop Γ)`. -/
@[simp, grind =]
theorem coeCompAddHom_apply {S Γ : Type*} [AddCommMonoid S] [AddCommMonoid Γ] (x : S →+ Γ)
    (s : S) : coeCompAddHom x s = (x s : WithTop Γ) := rfl

end CoeCompAPI

section DoubleAttainment
variable {S Γ : Type*} [AddCommMonoid S] [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
/-- The `Γ`-valued extended tropical bend locus `tropBendLocus ℱ ⊆ (S →+ WithTop Γ)`. -/
@[expose]
def tropBendLocus (ℱ : Set (AddMonoidAlgebra (MinTropical (WithTop Γ)) S)) :
    Set (S →+ WithTop Γ) :=
  MinTropical.monoidHomEquivAddMonoidHom.symm ⁻¹' bendLocus ℱ (MinTropical (WithTop Γ))

/-- Definitional unfolding of `AddMonoidAlgebra.tropBendLocus`. -/
theorem tropBendLocus_def (ℱ : Set (AddMonoidAlgebra (MinTropical (WithTop Γ)) S)) :
    tropBendLocus ℱ =
      MinTropical.monoidHomEquivAddMonoidHom.symm ⁻¹' bendLocus ℱ (MinTropical (WithTop Γ)) := rfl

/-- Tropical evaluation `tropEval` of `g` at `x : S →+ WithTop Γ` equals the finite infimum of
shifted evaluations over `g.coeff.support`. -/
@[simp, grind =]
theorem untrop_tropEval (x : S →+ WithTop Γ)
    (g : AddMonoidAlgebra (MinTropical (WithTop Γ)) S) :
    MinTropical.untrop (tropEval (MinTropical.monoidHomEquivAddMonoidHom.symm x) g) =
      g.coeff.support.inf (fun s ↦ MinTropical.untrop (g.coeff s) + x s) := by
  rw [tropEval, lift_apply', Finsupp.sum, MinTropical.Finset.untrop_sum']
  exact Finset.inf_congr rfl fun s _ ↦ by simp

/-- Deletion-infimum characterization of membership in `tropBendLocus ℱ`. -/
theorem mem_tropBendLocus_iff_eraseTerm [DecidableEq S]
    {ℱ : Set (AddMonoidAlgebra (MinTropical (WithTop Γ)) S)} {x : S →+ WithTop Γ} :
    x ∈ tropBendLocus ℱ ↔
      ∀ f ∈ ℱ, ∀ s₀ ∈ f.coeff.support,
        (f.coeff.support.erase s₀).inf (fun s ↦ MinTropical.untrop (f.coeff s) + x s) =
          f.coeff.support.inf (fun s ↦ MinTropical.untrop (f.coeff s) + x s) := by
  rw [tropBendLocus_def, Set.mem_preimage, mem_bendLocus_iff_eraseTerm]
  refine forall₂_congr fun f _ ↦ forall₂_congr fun s₀ _ ↦ ?_
  rw [← MinTropical.untrop_inj_iff, untrop_tropEval, untrop_tropEval, support_coeff_eraseTerm,
    eq_comm]
  have hcongr :
      (f.coeff.support.erase s₀).inf
          (fun s ↦ MinTropical.untrop ((f.eraseTerm s₀).coeff s) + x s) =
        (f.coeff.support.erase s₀).inf (fun s ↦ MinTropical.untrop (f.coeff s) + x s) :=
    Finset.inf_congr rfl fun s hs ↦ by rw [coeff_eraseTerm_of_ne f (Finset.mem_erase.mp hs).1]
  rw [hcongr]

/-- **Extended Double-Attainment Bend Locus Theorem**: `x ∈ tropBendLocus ℱ` iff for every `f ∈ ℱ`,
either all terms evaluate to `⊤` or the tropical minimum is attained twice on `f.coeff.support`. -/
theorem mem_tropBendLocus_iff {ℱ : Set (AddMonoidAlgebra (MinTropical (WithTop Γ)) S)}
    {x : S →+ WithTop Γ} :
    x ∈ tropBendLocus ℱ ↔
      ∀ f ∈ ℱ,
        (∀ s ∈ f.coeff.support, MinTropical.untrop (f.coeff s) + x s = ⊤) ∨
          ∃ s₁ ∈ f.coeff.support, ∃ s₂ ∈ f.coeff.support, s₁ ≠ s₂ ∧
            MinTropical.untrop (f.coeff s₁) + x s₁ =
              f.coeff.support.inf (fun s ↦ MinTropical.untrop (f.coeff s) + x s) ∧
            MinTropical.untrop (f.coeff s₂) + x s₂ =
              f.coeff.support.inf (fun s ↦ MinTropical.untrop (f.coeff s) + x s) := by
  classical
  rw [mem_tropBendLocus_iff_eraseTerm]
  exact forall₂_congr fun f _ ↦
    Finset.forall_inf_erase_eq_iff f.coeff.support (fun s ↦ MinTropical.untrop (f.coeff s) + x s)

/-- The tropical bend locus of `∅` is `Set.univ`. -/
@[simp]
theorem tropBendLocus_empty :
    tropBendLocus (∅ : Set (AddMonoidAlgebra (MinTropical (WithTop Γ)) S)) = Set.univ := by
  simp [tropBendLocus_def]

/-- Antitonicity of `tropBendLocus` under inclusion of defining sets. -/
theorem tropBendLocus_anti {ℱ₁ ℱ₂ : Set (AddMonoidAlgebra (MinTropical (WithTop Γ)) S)}
    (h : ℱ₁ ⊆ ℱ₂) : tropBendLocus ℱ₂ ⊆ tropBendLocus ℱ₁ :=
  Set.preimage_mono (bendLocus_anti h)

/-- `tropBendLocus` sends arbitrary unions to intersections. -/
@[simp]
theorem tropBendLocus_iUnion {ι : Sort*}
    (ℱ : ι → Set (AddMonoidAlgebra (MinTropical (WithTop Γ)) S)) :
    tropBendLocus (⋃ i, ℱ i) = ⋂ i, tropBendLocus (ℱ i) := by
  rw [tropBendLocus_def, bendLocus_iUnion, Set.preimage_iInter]; rfl

/-- **Torus Double-Attainment Bend Locus Theorem**: for `x : S →+ Γ`, `coeCompAddHom x` lies in
`tropBendLocus ℱ` iff for every `f ∈ ℱ`, `f = 0` or the minimum is attained twice. -/
theorem coeComp_mem_tropBendLocus_iff
    {ℱ : Set (AddMonoidAlgebra (MinTropical (WithTop Γ)) S)} {x : S →+ Γ} :
    coeCompAddHom x ∈ tropBendLocus ℱ ↔
      ∀ f ∈ ℱ,
        f = 0 ∨
          ∃ s₁ ∈ f.coeff.support, ∃ s₂ ∈ f.coeff.support, s₁ ≠ s₂ ∧
            MinTropical.untrop (f.coeff s₁) + (x s₁ : WithTop Γ) =
              f.coeff.support.inf (fun s ↦ MinTropical.untrop (f.coeff s) + (x s : WithTop Γ)) ∧
            MinTropical.untrop (f.coeff s₂) + (x s₂ : WithTop Γ) =
              f.coeff.support.inf (fun s ↦ MinTropical.untrop (f.coeff s) + (x s : WithTop Γ)) := by
  rw [mem_tropBendLocus_iff]
  refine forall₂_congr fun f _ ↦ or_congr ⟨fun htop ↦ ?_, fun hf0 s hs ↦ ?_⟩ (by simp)
  · ext s; by_contra hs0
    have hsum_top := htop s (Finsupp.mem_support_iff.mpr hs0)
    rw [coeCompAddHom_apply, WithTop.add_eq_top] at hsum_top
    exact hsum_top.elim (fun h1 ↦ hs0 (MinTropical.untrop_injective h1)) WithTop.coe_ne_top
  · subst hf0; simp at hs

/-- **Boundary Monomial Vanishing**: for `c : Γ`, `tropBendLocus {single s₀ (trop (c : WithTop Γ))}`
equals `{x | x s₀ = ⊤}`. -/
theorem tropBendLocus_singleton_single (s₀ : S) (c : Γ) :
    tropBendLocus ({single s₀ (MinTropical.trop (c : WithTop Γ))} :
        Set (AddMonoidAlgebra (MinTropical (WithTop Γ)) S)) =
      {x : S →+ WithTop Γ | x s₀ = ⊤} := by
  have hc0 : MinTropical.trop (c : WithTop Γ) ≠ 0 := by
    rw [ne_eq, ← MinTropical.untrop_inj_iff, MinTropical.untrop_trop, MinTropical.untrop_zero]
    exact WithTop.coe_ne_top
  ext x; rw [mem_tropBendLocus_iff]
  simp only [Set.mem_singleton_iff, forall_eq, coeff_single, Finsupp.support_single s₀ hc0,
    Finset.mem_singleton, exists_eq_left, ne_eq, not_true_eq_false, false_and, or_false,
    Finsupp.single_eq_same, MinTropical.untrop_trop, Set.mem_ofPred_eq, WithTop.add_eq_top]
  simp [WithTop.coe_ne_top]

/-- On the finite torus `S →+ Γ`, the bend locus of `single s₀ (trop (c : WithTop Γ))` is empty. -/
theorem coeComp_notMem_tropBendLocus_singleton_single (s₀ : S) (c : Γ) (x : S →+ Γ) :
    coeCompAddHom x ∉
      tropBendLocus ({single s₀ (MinTropical.trop (c : WithTop Γ))} :
        Set (AddMonoidAlgebra (MinTropical (WithTop Γ)) S)) := by
  rw [tropBendLocus_singleton_single, Set.mem_ofPred_eq, coeCompAddHom_apply]
  exact WithTop.coe_ne_top

/-- Contrast witness on `S = ℕ`: `tropBendLocus {single 1 (trop (c : WithTop Γ))}` is nonempty. -/
theorem nonempty_tropBendLocus_singleton_single_nat (c : Γ) :
    (tropBendLocus ({single (1 : ℕ) (MinTropical.trop (c : WithTop Γ))} :
        Set (AddMonoidAlgebra (MinTropical (WithTop Γ)) ℕ))).Nonempty := by
  refine ⟨{ toFun := fun n ↦ if n = 0 then 0 else ⊤, map_zero' := rfl,
            map_add' := fun m n ↦ by split_ifs with hmn hm hn hn <;> simp_all }, ?_⟩
  rw [tropBendLocus_singleton_single, Set.mem_ofPred_eq]; rfl

end DoubleAttainment

/-! ### 5. Nonarchimedean Semivaluation Tropicalization into the Bend Locus -/
section CoeffTropAPI
variable {R A S Γ : Type*} [CommRing R] [CommRing A]
  [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Coefficient tropicalization `coeffTrop w hw0 ι F` via `ι : R →+* A` and `w : A → WithTop Γ`. -/
@[expose]
noncomputable def coeffTrop (w : A → WithTop Γ) (hw0 : w 0 = ⊤) (ι : R →+* A)
    (F : AddMonoidAlgebra R S) : AddMonoidAlgebra (MinTropical (WithTop Γ)) S :=
  ofCoeff (F.coeff.mapRange (fun r ↦ MinTropical.trop (w (ι r)))
    (by rw [map_zero, hw0, MinTropical.trop_top]))

/-- Definitional unfolding of `AddMonoidAlgebra.coeffTrop`. -/
theorem coeffTrop_def (w : A → WithTop Γ) (hw0 : w 0 = ⊤) (ι : R →+* A)
    (F : AddMonoidAlgebra R S) :
    coeffTrop w hw0 ι F =
      ofCoeff (F.coeff.mapRange (fun r ↦ MinTropical.trop (w (ι r)))
        (by rw [map_zero, hw0, MinTropical.trop_top])) := rfl

/-- Coefficient formula for `AddMonoidAlgebra.coeffTrop`. -/
@[simp, grind =]
theorem coeff_coeffTrop_apply (w : A → WithTop Γ) (hw0 : w 0 = ⊤) (ι : R →+* A)
    (F : AddMonoidAlgebra R S) (s : S) :
    (coeffTrop w hw0 ι F).coeff s = MinTropical.trop (w (ι (F.coeff s))) := rfl

/-- Support membership criterion for `AddMonoidAlgebra.coeffTrop`. -/
theorem mem_support_coeff_coeffTrop_iff {w : A → WithTop Γ} {hw0 : w 0 = ⊤} {ι : R →+* A}
    {F : AddMonoidAlgebra R S} {s : S} :
    s ∈ (coeffTrop w hw0 ι F).coeff.support ↔ w (ι (F.coeff s)) ≠ ⊤ := by
  simp [coeffTrop, Finsupp.mem_support_iff, ← MinTropical.untrop_inj_iff]

end CoeffTropAPI

section NonarchimedeanTropicalization
private lemma semival_inf_le_sum {A Γ ι' : Type*} [CommRing A] [LinearOrder Γ]
    (w : A → WithTop Γ) (hw0 : w 0 = ⊤) (hw_add : ∀ a b : A, min (w a) (w b) ≤ w (a + b))
    (J : Finset ι') (t : ι' → A) : J.inf (fun i ↦ w (t i)) ≤ w (∑ i ∈ J, t i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [hw0]
  | insert j J hj ih =>
    rw [Finset.inf_insert, Finset.sum_insert hj]; exact (inf_le_inf_left _ ih).trans (hw_add _ _)

/-- Tropical coordinate point `s ↦ w (α (ofAdd s))` in `S →+ WithTop Γ`. -/
@[expose]
def semivalTropPoint {A S Γ : Type*} [CommRing A] [AddCommMonoid S] [AddCommMonoid Γ]
    (α : Multiplicative S →* A) (w : A → WithTop Γ) (hw1 : w 1 = 0)
    (hw_mul : ∀ a b : A, w (a * b) = w a + w b) : S →+ WithTop Γ where
  toFun s := w (α (Multiplicative.ofAdd s))
  map_zero' := by rw [ofAdd_zero, map_one, hw1]
  map_add' s t := by rw [ofAdd_add, map_mul, hw_mul]

/-- Evaluation of `semivalTropPoint α w hw1 hw_mul` at `s : S`. -/
@[simp, grind =]
theorem semivalTropPoint_apply {A S Γ : Type*} [CommRing A] [AddCommMonoid S] [AddCommMonoid Γ]
    (α : Multiplicative S →* A) (w : A → WithTop Γ) (hw1 : w 1 = 0)
    (hw_mul : ∀ a b : A, w (a * b) = w a + w b) (s : S) :
    semivalTropPoint α w hw1 hw_mul s = w (α (Multiplicative.ofAdd s)) := rfl

variable {R A S Γ : Type*} [CommRing R] [CommRing A] [AddCommMonoid S]
  [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- **Nonarchimedean Tropicalization into the Bend Locus**: if `w` is an additive nonarchimedean
semivaluation on `A` and `w (eval F) = ⊤` for all `F ∈ J`, then `semivalTropPoint α w` lies in
`tropBendLocus (coeffTrop w hw0 ι '' J)`. -/
theorem tropPoint_mem_tropBendLocus_of_eval_eq_top
    (ι : R →+* A) (α : Multiplicative S →* A)
    (w : A → WithTop Γ) (hw0 : w 0 = ⊤) (hw1 : w 1 = 0)
    (hw_neg : ∀ a : A, w (-a) = w a) (hw_add : ∀ a b : A, min (w a) (w b) ≤ w (a + b))
    (hw_mul : ∀ a b : A, w (a * b) = w a + w b) {J : Set (AddMonoidAlgebra R S)}
    (hJ : ∀ F ∈ J, w (liftNCRingHom ι α (fun _ _ ↦ Commute.all _ _) F) = ⊤) :
    semivalTropPoint α w hw1 hw_mul ∈ tropBendLocus (coeffTrop w hw0 ι '' J) := by
  classical
  -- Step 1: Reduce bend-locus membership to comparing the full and single-term-erased infima.
  let xw := semivalTropPoint α w hw1 hw_mul
  rw [mem_tropBendLocus_iff_eraseTerm]; rintro _ ⟨F, hF, rfl⟩ s₀ hs₀
  set I := (coeffTrop w hw0 ι F).coeff.support
  have hc1 : (I.erase s₀).inf (fun s ↦ MinTropical.untrop ((coeffTrop w hw0 ι F).coeff s) + xw s) =
      (I.erase s₀).inf (fun s ↦ w (ι (F.coeff s)) + xw s) := Finset.inf_congr rfl fun s _ ↦ by simp
  have hc2 : I.inf (fun s ↦ MinTropical.untrop ((coeffTrop w hw0 ι F).coeff s) + xw s) =
      I.inf (fun s ↦ w (ι (F.coeff s)) + xw s) := Finset.inf_congr rfl fun s _ ↦ by simp
  rw [hc1, hc2]
  apply le_antisymm _ (Finset.inf_mono (Finset.erase_subset s₀ I))
  have hins : I.inf (fun s ↦ w (ι (F.coeff s)) + xw s) =
      min (w (ι (F.coeff s₀)) + xw s₀) ((I.erase s₀).inf (fun s ↦ w (ι (F.coeff s)) + xw s)) := by
    conv_lhs => rw [← Finset.insert_erase hs₀, Finset.inf_insert]
  rw [hins, le_inf_iff]; refine ⟨?_, le_rfl⟩
  -- Step 2: Isolate `-term s₀` from the vanishing evaluation `∑ term s` and the `⊤`-valued tail.
  have hsub : I ⊆ F.coeff.support := fun s hs ↦
    Finsupp.mem_support_iff.mpr fun hc0 ↦
      mem_support_coeff_coeffTrop_iff.mp hs (by rw [hc0, map_zero, hw0])
  let term : S → A := fun s ↦ ι (F.coeff s) * α (Multiplicative.ofAdd s)
  have heval : liftNCRingHom ι α (fun _ _ ↦ Commute.all _ _) F = ∑ s ∈ F.coeff.support, term s := by
    simp [liftNCRingHom, liftNC, Finsupp.sum, term]
  have hsum_split :
      -term s₀ = -(∑ s ∈ F.coeff.support, term s) +
        (∑ s ∈ I.erase s₀, term s + ∑ s ∈ F.coeff.support \ I, term s) := by
    have h1 : ∑ s ∈ F.coeff.support, term s =
        ∑ s ∈ I, term s + ∑ s ∈ F.coeff.support \ I, term s := by
      rw [add_comm, Finset.sum_sdiff hsub]
    rw [h1, ← Finset.add_sum_erase I term hs₀]; ring
  have hw_term : ∀ s, w (term s) = w (ι (F.coeff s)) + xw s := fun s ↦ hw_mul _ _
  have hw_rest : w (∑ s ∈ F.coeff.support \ I, term s) = ⊤ := by
    refine top_unique ((semival_inf_le_sum w hw0 hw_add _ term).trans'
      (Finset.le_inf fun s hs ↦ ?_))
    have htop_s : w (ι (F.coeff s)) = ⊤ := by
      by_contra hne
      exact (Finset.mem_sdiff.mp hs).2 (mem_support_coeff_coeffTrop_iff.mpr hne)
    rw [hw_term, htop_s, WithTop.top_add]
  have hw_eval_neg : w (-(∑ s ∈ F.coeff.support, term s)) = ⊤ := by rw [hw_neg, ← heval, hJ F hF]
  -- Step 3: Apply the nonarchimedean ultrametric inequality to bound `w (term s₀)` below.
  calc
    (I.erase s₀).inf (fun s ↦ w (ι (F.coeff s)) + xw s)
      = (I.erase s₀).inf (fun s ↦ w (term s)) := Finset.inf_congr rfl fun s _ ↦ (hw_term s).symm
    _ ≤ w (∑ s ∈ I.erase s₀, term s) := semival_inf_le_sum w hw0 hw_add _ term
    _ = min (w (-(∑ s ∈ F.coeff.support, term s)))
          (min (w (∑ s ∈ I.erase s₀, term s)) (w (∑ s ∈ F.coeff.support \ I, term s))) := by
        rw [hw_eval_neg, hw_rest, min_top_right, min_top_left]
    _ ≤ w (-(∑ s ∈ F.coeff.support, term s) +
          (∑ s ∈ I.erase s₀, term s + ∑ s ∈ F.coeff.support \ I, term s)) :=
        (inf_le_inf_left _ (hw_add _ _)).trans (hw_add _ _)
    _ = w (-term s₀) := by rw [← hsum_split]
    _ = w (ι (F.coeff s₀)) + xw s₀ := by rw [hw_neg, hw_term]

end NonarchimedeanTropicalization

section AddValuationTropicalization
/-- Coefficient tropicalization along a bundled `AddValuation A (WithTop Γ)`. -/
@[expose]
noncomputable def addValCoeffTrop {R A S Γ : Type*} [CommRing R] [CommRing A]
    [AddCancelCommMonoid Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : AddValuation A (WithTop Γ)) (ι : R →+* A) (F : AddMonoidAlgebra R S) :
    AddMonoidAlgebra (MinTropical (WithTop Γ)) S := coeffTrop w w.map_zero ι F

/-- Coefficient formula for `AddMonoidAlgebra.addValCoeffTrop`. -/
@[simp, grind =]
theorem coeff_addValCoeffTrop_apply {R A S Γ : Type*} [CommRing R] [CommRing A]
    [AddCancelCommMonoid Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : AddValuation A (WithTop Γ)) (ι : R →+* A) (F : AddMonoidAlgebra R S) (s : S) :
    (addValCoeffTrop w ι F).coeff s = MinTropical.trop (w (ι (F.coeff s))) := rfl

variable {R A S Γ : Type*} [CommRing R] [CommRing A] [AddCommMonoid S]
  [AddCancelCommMonoid Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Tropical coordinate point in `S →+ WithTop Γ` induced by `w : AddValuation A (WithTop Γ)`. -/
@[expose]
def addValTropPoint (α : Multiplicative S →* A) (w : AddValuation A (WithTop Γ)) :
    S →+ WithTop Γ := semivalTropPoint α w w.map_one w.map_mul

/-- Evaluation of `addValTropPoint α w` at `s : S`. -/
@[simp, grind =]
theorem addValTropPoint_apply (α : Multiplicative S →* A) (w : AddValuation A (WithTop Γ))
    (s : S) : addValTropPoint α w s = w (α (Multiplicative.ofAdd s)) := rfl

/-- Specialization of `tropPoint_mem_tropBendLocus_of_eval_eq_top` to bundled `AddValuation`. -/
theorem addValPoint_mem_tropBendLocus (ι : R →+* A) (α : Multiplicative S →* A)
    (w : AddValuation A (WithTop Γ)) {J : Set (AddMonoidAlgebra R S)}
    (hJ : ∀ F ∈ J, w (liftNCRingHom ι α (fun _ _ ↦ Commute.all _ _) F) = ⊤) :
    addValTropPoint α w ∈ tropBendLocus (addValCoeffTrop w ι '' J) :=
  tropPoint_mem_tropBendLocus_of_eval_eq_top ι α w w.map_zero w.map_one w.map_neg w.map_add
    w.map_mul hJ

end AddValuationTropicalization
end AddMonoidAlgebra

/-! ### 6. Closedness of Real Extended Bend Loci and Berkovich Tropicalization Compatibility -/
section RealTopologyAndBerkovich
namespace AddMonoidAlgebra
section RealClosedness
open scoped TauCeti.Toric
variable {S : Type*} [AddCommMonoid S]
/-- **Closedness of Real Extended Affine Bend Loci**: the bend locus of `ℱ` is closed in
`TauCeti.Toric.AffineExtendedTrop S`. -/
theorem isClosed_tropBendLocus_real
    (ℱ : Set (AddMonoidAlgebra (MinTropical (WithTop ℝ)) S)) :
    IsClosed {x : TauCeti.Toric.AffineExtendedTrop S | x.toAddMonoidHom ∈ tropBendLocus ℱ} := by
  classical
  have hcont_eval : ∀ (J : Finset S) (f : AddMonoidAlgebra (MinTropical (WithTop ℝ)) S),
      Continuous (fun x : TauCeti.Toric.AffineExtendedTrop S ↦
        J.inf fun s ↦ MinTropical.untrop (f.coeff s) + x s) := fun J f ↦
    Continuous.finset_inf_apply fun s _ ↦
      continuous_const.add (TauCeti.Toric.AffineExtendedTrop.continuous_eval s)
  have heq :
      {x : TauCeti.Toric.AffineExtendedTrop S | x.toAddMonoidHom ∈ tropBendLocus ℱ} =
        ⋂ (f : AddMonoidAlgebra (MinTropical (WithTop ℝ)) S) (_ : f ∈ ℱ)
          (s₀ : S) (_ : s₀ ∈ f.coeff.support),
          {x : TauCeti.Toric.AffineExtendedTrop S |
            (f.coeff.support.erase s₀).inf (fun s ↦ MinTropical.untrop (f.coeff s) + x s) =
              f.coeff.support.inf (fun s ↦ MinTropical.untrop (f.coeff s) + x s)} := by
    ext x; simp [mem_tropBendLocus_iff_eraseTerm]
  rw [heq]
  exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun s₀ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hcont_eval (f.coeff.support.erase s₀) f) (hcont_eval f.coeff.support f)

/-- The image of `tropBendLocus ℱ` in `S → WithTop ℝ` is closed. -/
theorem isClosed_image_coe_tropBendLocus_real
    (ℱ : Set (AddMonoidAlgebra (MinTropical (WithTop ℝ)) S)) :
    IsClosed ((DFunLike.coe : (S →+ WithTop ℝ) → S → WithTop ℝ) '' tropBendLocus ℱ) := by
  have himg :
      (DFunLike.coe : (S →+ WithTop ℝ) → S → WithTop ℝ) '' tropBendLocus ℱ =
        (fun x : TauCeti.Toric.AffineExtendedTrop S ↦ (⇑x : S → WithTop ℝ)) ''
          {x : TauCeti.Toric.AffineExtendedTrop S | x.toAddMonoidHom ∈ tropBendLocus ℱ} := by
    ext y
    exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨⟨x⟩, hx, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x.toAddMonoidHom, hx, hy⟩⟩
  rw [himg]
  exact TauCeti.Toric.AffineExtendedTrop.isClosedEmbedding_coeFn.isClosedMap _
    (isClosed_tropBendLocus_real ℱ)

end RealClosedness
end AddMonoidAlgebra

namespace BerkovichSeminorm
section BerkovichBendBridge
open scoped TauCeti.Toric
variable {R A S : Type*} [CommRing R] [CommRing A] [AddCommMonoid S]
/-- Extended negative logarithm `v.negLog : AddValuation A (WithTop ℝ)` attached to a Berkovich
seminorm `v : BerkovichSeminorm A`, wrapping `BerkovichSeminorm.universalLog`. -/
@[expose]
noncomputable def negLog (v : BerkovichSeminorm A) : AddValuation A (WithTop ℝ) :=
  AddValuation.of v.universalLog v.universalLog_zero v.universalLog_one
    v.min_le_universalLog_add v.universalLog_mul

/-- Evaluation of `BerkovichSeminorm.negLog v` at `a : A` agrees with `v.universalLog a`. -/
theorem negLog_apply (v : BerkovichSeminorm A) (a : A) :
    v.negLog a = v.universalLog a := rfl

/-- `BerkovichSeminorm.negLog v a` equals `⊤` whenever `v a = 0`. -/
@[simp]
theorem negLog_apply_of_eq_zero {v : BerkovichSeminorm A} {a : A} (ha : v a = 0) :
    v.negLog a = ⊤ := by
  have h0 : v.toNNReal a = 0 := by ext; simpa using ha
  rw [negLog_apply, universalLog_def, h0, WithTop.negLog_zero]

/-- `BerkovichSeminorm.negLog v a` equals `-Real.log (v a)` whenever `0 < v a`. -/
theorem negLog_apply_of_pos {v : BerkovichSeminorm A} {a : A} (ha : 0 < v a) :
    v.negLog a = ((-Real.log (v a) : ℝ) : WithTop ℝ) := by
  have hne : v.toNNReal a ≠ 0 := fun h0 ↦ ha.ne' (by simpa using congrArg NNReal.toReal h0)
  rw [negLog_apply, universalLog_def, WithTop.negLog_of_ne_zero hne, coe_toNNReal]

/-- Monoid-algebra tropicalization `v.tropMonoid : S →+ WithTop ℝ` on
`BerkovichSeminorm (AddMonoidAlgebra R S)`, obtained as `(monoidAlgTrop R S v).toAddMonoidHom`. -/
@[expose]
noncomputable def tropMonoid (v : BerkovichSeminorm (AddMonoidAlgebra R S)) : S →+ WithTop ℝ :=
  (monoidAlgTrop R S v).toAddMonoidHom

/-- Evaluation of `v.tropMonoid` at `s : S` equals `v.negLog (single s 1)`. -/
@[simp, grind =]
theorem tropMonoid_apply (v : BerkovichSeminorm (AddMonoidAlgebra R S)) (s : S) :
    v.tropMonoid s = v.negLog (AddMonoidAlgebra.single s 1) := rfl

/-- Every Berkovich seminorm `v` on `AddMonoidAlgebra R S ⧸ I` extending `v₀` tropicalizes into the
bend locus of `addValCoeffTrop v₀.negLog (RingHom.id R) '' I`. -/
theorem tropMonoid_comap_quotient_mem_tropBendLocus
    (v₀ : BerkovichSeminorm R) (I : Ideal (AddMonoidAlgebra R S))
    (v : BerkovichSeminorm (AddMonoidAlgebra R S ⧸ I))
    (hext : (v.comap (Ideal.Quotient.mk I)).comap AddMonoidAlgebra.singleZeroRingHom = v₀) :
    (v.comap (Ideal.Quotient.mk I)).tropMonoid ∈
      AddMonoidAlgebra.tropBendLocus
        (AddMonoidAlgebra.addValCoeffTrop v₀.negLog (RingHom.id R) '' (I : Set _)) := by
  let π := Ideal.Quotient.mk I
  let ι : R →+* AddMonoidAlgebra R S ⧸ I := π.comp AddMonoidAlgebra.singleZeroRingHom
  let α : Multiplicative S →* AddMonoidAlgebra R S ⧸ I :=
    π.toMonoidHom.comp (AddMonoidAlgebra.of R S)
  have hlift : AddMonoidAlgebra.liftNCRingHom ι α (fun _ _ ↦ Commute.all _ _) = π := by
    refine AddMonoidAlgebra.ringHom_ext (fun r ↦ by simp [ι]) (fun s ↦ ?_)
    simp only [AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul, α,
      MonoidHom.comp_apply, AddMonoidAlgebra.of_apply]; rfl
  have hmem := AddMonoidAlgebra.addValPoint_mem_tropBendLocus ι α v.negLog
    (J := (I : Set (AddMonoidAlgebra R S))) fun F hF ↦ by
      rw [hlift, Ideal.Quotient.eq_zero_iff_mem.mpr hF, v.negLog.map_zero]
  have hcoeff :
      (AddMonoidAlgebra.addValCoeffTrop (S := S) v.negLog ι) =
        (AddMonoidAlgebra.addValCoeffTrop (S := S) v₀.negLog (RingHom.id R)) := by
    ext F s
    have hv₀ : v.toNNReal (ι (F.coeff s)) = v₀.toNNReal (F.coeff s) := by
      ext; rw [← hext]; rfl
    simp [AddMonoidAlgebra.coeff_addValCoeffTrop_apply, negLog_apply, universalLog_def, hv₀]
  have hpt : (v.comap π).tropMonoid = AddMonoidAlgebra.addValTropPoint α v.negLog := by
    ext s; simp [tropMonoid_apply, negLog_apply, universalLog_def, α]
  rw [hcoeff] at hmem; rwa [hpt]

/-- The topological closure in `TauCeti.Toric.AffineExtendedTrop S` of the `monoidAlgTrop` image of
all Berkovich seminorms on `AddMonoidAlgebra R S ⧸ I` extending `v₀` lies inside `tropBendLocus`. -/
theorem closure_tropMonoid_subset_tropBendLocus
    (v₀ : BerkovichSeminorm R) (I : Ideal (AddMonoidAlgebra R S)) :
    closure
        ((fun v : BerkovichSeminorm (AddMonoidAlgebra R S ⧸ I) ↦
            monoidAlgTrop R S (v.comap (Ideal.Quotient.mk I))) ''
          {v | (v.comap (Ideal.Quotient.mk I)).comap AddMonoidAlgebra.singleZeroRingHom =
            v₀}) ⊆
      {x : TauCeti.Toric.AffineExtendedTrop S |
        x.toAddMonoidHom ∈ AddMonoidAlgebra.tropBendLocus
          (AddMonoidAlgebra.addValCoeffTrop v₀.negLog (RingHom.id R) '' (I : Set _))} := by
  refine closure_minimal ?_ (AddMonoidAlgebra.isClosed_tropBendLocus_real _)
  rintro _ ⟨v, hv, rfl⟩; exact tropMonoid_comap_quotient_mem_tropBendLocus v₀ I v hv

end BerkovichBendBridge
end BerkovichSeminorm
end RealTopologyAndBerkovich

/-! ### 7. Classical Torus Specialization `S = Fin d → ℤ` and Nontrivial Witnesses -/
namespace AddMonoidHom
section PiIntEquiv
variable {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
/-- On `Fin d → ℤ`, no standard basis element `Pi.single i 1` can map to `⊤` in `WithTop Γ`. -/
theorem apply_pi_single_ne_top (x : (Fin d → ℤ) →+ WithTop Γ) (i : Fin d) :
    x (Pi.single i 1) ≠ ⊤ := fun htop ↦ by
  have hsum : x (Pi.single i 1) + x (Pi.single i (-1)) = 0 := by
    rw [← map_add, ← Pi.single_add, add_neg_cancel, Pi.single_zero, map_zero]
  rw [htop, WithTop.top_add] at hsum; exact WithTop.top_ne_zero hsum

/-- Evaluation at the standard basis identifies `((Fin d → ℤ) →+ WithTop Γ)` with `Fin d → Γ`. -/
@[expose]
def piIntWithTopEquiv : ((Fin d → ℤ) →+ WithTop Γ) ≃ (Fin d → Γ) where
  toFun x i := (x (Pi.single i 1)).untop (apply_pi_single_ne_top x i)
  invFun v :=
    { toFun u := ((∑ i : Fin d, u i • v i : Γ) : WithTop Γ)
      map_zero' := by simp
      map_add' u₁ u₂ := by simp [Pi.add_apply, add_zsmul, Finset.sum_add_distrib, WithTop.coe_add] }
  left_inv x := by
    refine AddMonoidHom.ext fun u ↦ ?_
    have hu : u = ∑ i : Fin d, u i • Pi.single i (1 : ℤ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    simp only [coe_mk, ZeroHom.coe_mk, WithTop.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (apply_pi_single_ne_top x i)
    have hneg : x (Pi.single i (-1)) = ((-g : Γ) : WithTop Γ) := by
      have hsum : x (Pi.single i 1) + x (Pi.single i (-1)) = 0 := by
        rw [← map_add, ← Pi.single_add, add_neg_cancel, Pi.single_zero, map_zero]
      rw [← hg] at hsum
      induction hx : x (Pi.single i (-1)) with
      | top => rw [hx, WithTop.add_top] at hsum; exact (WithTop.top_ne_zero hsum).elim
      | coe g' =>
        rw [hx, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at hsum
        exact WithTop.coe_inj.mpr (eq_neg_of_add_eq_zero_right hsum)
    have hzsmul : ∀ n : ℤ, x (n • Pi.single i (1 : ℤ)) = ((n • g : Γ) : WithTop Γ) := by
      intro n; cases n with
      | ofNat k =>
        simp only [Int.ofNat_eq_natCast, natCast_zsmul, map_nsmul, ← hg, WithTop.coe_nsmul]
      | negSucc k =>
        have hns : Int.negSucc k • (Pi.single i (1 : ℤ) : Fin d → ℤ) =
            (k + 1) • (Pi.single i (-1 : ℤ) : Fin d → ℤ) := by
          ext j; simp only [Int.negSucc_eq, Pi.smul_apply, zsmul_eq_mul, nsmul_eq_mul,
            Pi.single_apply]; split_ifs <;> push_cast <;> ring
        rw [hns, map_nsmul, hneg, ← WithTop.coe_nsmul, WithTop.coe_inj, Int.negSucc_eq,
          neg_zsmul, ← Nat.cast_add_one, natCast_zsmul, smul_neg]
    rw [hzsmul (u i)]; congr 2
    exact WithTop.coe_inj.mp (by rw [WithTop.coe_untop, ← hg])
  right_inv v := by
    ext i; apply WithTop.coe_inj.mp; rw [WithTop.coe_untop]
    simp only [coe_mk, ZeroHom.coe_mk, WithTop.coe_inj]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Forward evaluation of `AddMonoidHom.piIntWithTopEquiv`. -/
@[simp]
theorem coe_piIntWithTopEquiv_apply (x : (Fin d → ℤ) →+ WithTop Γ) (i : Fin d) :
    ((piIntWithTopEquiv x i : Γ) : WithTop Γ) = x (Pi.single i 1) :=
  WithTop.coe_untop _ _

/-- Inverse evaluation of `AddMonoidHom.piIntWithTopEquiv`. -/
@[simp, grind =]
theorem piIntWithTopEquiv_symm_apply (v : Fin d → Γ) (u : Fin d → ℤ) :
    piIntWithTopEquiv.symm v u = ((∑ i : Fin d, u i • v i : Γ) : WithTop Γ) := rfl

end PiIntEquiv
end AddMonoidHom

namespace AddMonoidAlgebra
section ClassicalHypersurface
/-- **Classical Tropical Hypersurface Specialization**: for any nonzero tropical Laurent polynomial
`f`, `v : Fin d → ℝ` lies in `tropBendLocus {f}` iff the tropical minimum is attained twice. -/
theorem piIntWithTopEquiv_symm_mem_tropBendLocus_singleton_iff {d : ℕ}
    {f : AddMonoidAlgebra (MinTropical (WithTop ℝ)) (Fin d → ℤ)} (hf : f ≠ 0) (v : Fin d → ℝ) :
    AddMonoidHom.piIntWithTopEquiv.symm v ∈ tropBendLocus ({f} : Set _) ↔
      ∃ u₁ ∈ f.coeff.support, ∃ u₂ ∈ f.coeff.support, u₁ ≠ u₂ ∧
        MinTropical.untrop (f.coeff u₁) + ((∑ i : Fin d, u₁ i • v i : ℝ) : WithTop ℝ) =
          f.coeff.support.inf
            (fun u ↦ MinTropical.untrop (f.coeff u) + ((∑ i : Fin d, u i • v i : ℝ) : WithTop ℝ)) ∧
        MinTropical.untrop (f.coeff u₂) + ((∑ i : Fin d, u₂ i • v i : ℝ) : WithTop ℝ) =
          f.coeff.support.inf
            (fun u ↦ MinTropical.untrop (f.coeff u) +
              ((∑ i : Fin d, u i • v i : ℝ) : WithTop ℝ)) := by
  let xFin : (Fin d → ℤ) →+ ℝ :=
    { toFun := fun u ↦ ∑ i : Fin d, u i • v i, map_zero' := by simp,
      map_add' := fun u₁ u₂ ↦ by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
  have hcoe : AddMonoidHom.piIntWithTopEquiv.symm v = coeCompAddHom xFin :=
    AddMonoidHom.ext fun _ ↦ rfl
  rw [hcoe, coeComp_mem_tropBendLocus_iff]; simp [hf, xFin]

/-- Nontrivial positive and negative witness on `Fin 2 → ℝ`: for `1 + χ^{e₀}` in
`AddMonoidAlgebra (MinTropical (WithTop ℝ)) (Fin 2 → ℤ)`, `(0, 0)` lies in `tropBendLocus` whereas
`(1, 0)` does not. -/
theorem exists_mem_and_notMem_tropBendLocus_fin2_real :
    ∃ f : AddMonoidAlgebra (MinTropical (WithTop ℝ)) (Fin 2 → ℤ),
      f ≠ 0 ∧
      (∃ v₁ : Fin 2 → ℝ, AddMonoidHom.piIntWithTopEquiv.symm v₁ ∈ tropBendLocus {f}) ∧
      (∃ v₂ : Fin 2 → ℝ, AddMonoidHom.piIntWithTopEquiv.symm v₂ ∉ tropBendLocus {f}) := by
  let u₀ : Fin 2 → ℤ := 0
  let u₁ : Fin 2 → ℤ := Pi.single 0 1
  let f : AddMonoidAlgebra (MinTropical (WithTop ℝ)) (Fin 2 → ℤ) := single u₀ 1 + single u₁ 1
  have hu01 : u₀ ≠ u₁ := fun h ↦ by have h0 := congrFun h 0; simp [u₀, u₁] at h0
  have hc0 : f.coeff u₀ = 1 := by
    change Finsupp.single u₀ (1 : MinTropical (WithTop ℝ)) u₀ + Finsupp.single u₁ 1 u₀ = 1
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hu01, add_zero]
  have hc1 : f.coeff u₁ = 1 := by
    change Finsupp.single u₀ (1 : MinTropical (WithTop ℝ)) u₁ + Finsupp.single u₁ 1 u₁ = 1
    rw [Finsupp.single_eq_of_ne hu01.symm, Finsupp.single_eq_same, zero_add]
  have hf_ne : f ≠ 0 := fun h0 ↦ one_ne_zero (hc0.symm.trans (by rw [h0]; rfl))
  have hsupp : f.coeff.support = {u₀, u₁} := by
    ext w; rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hw ↦ ?_, ?_⟩
    · by_contra hnot; push Not at hnot; apply hw
      change Finsupp.single u₀ (1 : MinTropical (WithTop ℝ)) w + Finsupp.single u₁ 1 w = 0
      rw [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2, add_zero]
    · rintro (rfl | rfl) <;> [rw [hc0]; rw [hc1]] <;> exact one_ne_zero
  refine ⟨f, hf_ne, ⟨0, ?_⟩, ⟨![1, 0], ?_⟩⟩
  · rw [piIntWithTopEquiv_symm_mem_tropBendLocus_singleton_iff hf_ne]
    simp only [hsupp, Finset.inf_insert, Finset.inf_singleton]
    refine ⟨u₀, by simp, u₁, by simp, hu01, ?_, ?_⟩ <;> simp [hc0, hc1]
  · rw [piIntWithTopEquiv_symm_mem_tropBendLocus_singleton_iff hf_ne]
    simp only [hsupp, Finset.mem_insert, Finset.mem_singleton, Finset.inf_insert,
      Finset.inf_singleton]
    let v : Fin 2 → ℝ := ![1, 0]
    have hbad : ¬ (((0 + ∑ i : Fin 2, u₁ i • v i : ℝ)) : WithTop ℝ) =
        min (((0 + ∑ i : Fin 2, u₀ i • v i : ℝ)) : WithTop ℝ)
          (((0 + ∑ i : Fin 2, u₁ i • v i : ℝ)) : WithTop ℝ) := by
      rw [← WithTop.coe_min, WithTop.coe_inj]; simp [u₀, u₁, v, Fin.sum_univ_two]
    rintro ⟨w₁, rfl | rfl, w₂, rfl | rfl, hne, hm₁, hm₂⟩
    · exact hne rfl
    · simp only [hc0, hc1, MinTropical.untrop_one, ← WithTop.coe_zero, ← WithTop.coe_add] at hm₂
      exact hbad hm₂
    · simp only [hc0, hc1, MinTropical.untrop_one, ← WithTop.coe_zero, ← WithTop.coe_add] at hm₁
      exact hbad hm₁
    · exact hne rfl

end ClassicalHypersurface
end AddMonoidAlgebra
