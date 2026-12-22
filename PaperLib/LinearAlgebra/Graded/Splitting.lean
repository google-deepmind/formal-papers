module

public import PaperLib.Algebra.DirectSum.Quotient
public import PaperLib.LinearAlgebra.Graded.Endomorphism
public import PaperLib.LinearAlgebra.Quotient.Splitting
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule

import PaperLib.Algebra.DirectSum.Homogeneous

/-!
# Homogeneous Left and Right Inverses and Homogeneous Submodule Retraction Splittings

This module extends `TauCeti.LinearAlgebra.Graded.Splitting` and bridges
`TauCeti.LinearMap.homogeneousPart` (`PaperLib.LinearAlgebra.Graded.Endomorphism`) with bundled
submodule retraction splittings (`PaperLib.LinearAlgebra.Quotient.Splitting`) and induced
homogeneous piece decompositions (`PaperLib.Algebra.DirectSum.Quotient`):

1. **Homogeneous right and left inverses over arbitrary degree groups**: surjective degree-`r`
   homogeneous linear maps onto projective targets admit degree-`(-r)` homogeneous right inverses,
   and any ungraded linear left inverse `p₀` to a degree-`r` homogeneous map homogenizes to a
   degree-`(-r)` homogeneous left inverse `homogeneousPart 𝓝 ℳ p₀ (-r)`.
2. **Degree-zero homogenization of submodule retraction splittings**: for any homogeneous submodule
   `U : Submodule R M` over a semiring `R` and additive monoid `ι`, `RetractionSplitting.homogenize`
   projects any ungraded retraction splitting onto its degree-`0` homogeneous part into
   `U.homogeneousPiece ℳ`, yielding a homogeneous kernel submodule (`IsCompl U ...` over rings) and
   projective quotient splittings over rings.
3. **Shearing retraction witness**: on `R × R` and `ℤ × ℤ` graded in degrees `0` and `1`, the
   inhomogeneous retraction `(a, b) ↦ (a + b, 0)` onto the first coordinate factor homogenizes in
   degree `0` to `(a, b) ↦ (a, 0)`.

## Main declarations

- `LinearMap.IsHomogeneous.exists_rightInverse_of_projective`,
  `LinearMap.IsHomogeneous.homogeneousPart_comp_eq_id`,
  `LinearMap.IsHomogeneous.exists_leftInverse`.
- `Submodule.isHomogeneous_subtype_homogeneousPiece`,
  `Submodule.isRetractionSplitting_homogeneousPart_zero`,
  `Submodule.RetractionSplitting.homogenize`,
  `Submodule.RetractionSplitting.isHomogeneous_ker_homogenize`,
  `Submodule.RetractionSplitting.isCompl_and_isHomogeneous_ker_homogenize`,
  `Submodule.exists_homogeneous_retractionSplitting_of_projective`,
  `Submodule.exists_isCompl_isHomogeneous_of_projective`.
- `Submodule.prodBidegreePiece`, `Submodule.shearedInlRetraction`,
  `Submodule.exists_inhomogeneous_retractionSplitting_homogenize_prod`,
  `Submodule.coe_homogenize_shearedInlRetraction_int_apply`.

## References

* R. García-Delgado, *Homogeneous quadratic Lie super algebras*, arXiv:2411.08830 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open scoped DirectSum

namespace LinearMap

namespace IsHomogeneous

section Inverses

variable {R ι M N : Type*} [Semiring R] [DecidableEq ι] [AddGroup ι]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  {ℳ : ι → Submodule R M} {𝓝 : ι → Submodule R N}
  [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝]

/-- Over an arbitrary additive degree group `ι`, any surjective homogeneous `R`-linear map `f` of
degree `r` onto a projective `R`-module `N` admits a homogeneous `R`-linear right inverse of degree
`-r`. -/
theorem exists_rightInverse_of_projective [Module.Projective R N] {f : M →ₗ[R] N} {r : ι}
    (hf : IsHomogeneous f ℳ 𝓝 r) (hsurj : Function.Surjective f) :
    ∃ g : N →ₗ[R] M, f ∘ₗ g = LinearMap.id ∧ IsHomogeneous g 𝓝 ℳ (-r) := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨TauCeti.LinearMap.homogeneousPart 𝓝 ℳ s (-r), ?_,
    TauCeti.LinearMap.isHomogeneous_homogeneousPart 𝓝 ℳ s (-r)⟩
  rw [TauCeti.LinearMap.comp_homogeneousPart s (-r) hf, hs, neg_add_cancel,
    TauCeti.LinearMap.homogeneousPart_eq_self (isHomogeneous_id 𝓝)]

/-- Over an arbitrary additive degree group `ι`, if a degree-`r` homogeneous `R`-linear map `f`
admits an ungraded `R`-linear left inverse `p₀`, then
`TauCeti.LinearMap.homogeneousPart 𝓝 ℳ p₀ (-r)` is also a left inverse to `f`. -/
theorem homogeneousPart_comp_eq_id {f : M →ₗ[R] N} {p₀ : N →ₗ[R] M} {r : ι}
    (hf : IsHomogeneous f ℳ 𝓝 r) (hp₀ : p₀ ∘ₗ f = LinearMap.id) :
    TauCeti.LinearMap.homogeneousPart 𝓝 ℳ p₀ (-r) ∘ₗ f = LinearMap.id := by
  rw [← TauCeti.LinearMap.homogeneousPart_comp p₀ (-r) hf, hp₀, add_neg_cancel,
    TauCeti.LinearMap.homogeneousPart_eq_self (isHomogeneous_id ℳ)]

/-- Over an arbitrary additive degree group `ι`, if a degree-`r` homogeneous `R`-linear map `f`
admits any ungraded `R`-linear left inverse `p₀`, then it admits a homogeneous `R`-linear left
inverse of degree `-r` (explicitly given by `TauCeti.LinearMap.homogeneousPart 𝓝 ℳ p₀ (-r)`). -/
theorem exists_leftInverse {f : M →ₗ[R] N} {p₀ : N →ₗ[R] M} {r : ι}
    (hf : IsHomogeneous f ℳ 𝓝 r) (hp₀ : p₀ ∘ₗ f = LinearMap.id) :
    ∃ p : N →ₗ[R] M, p ∘ₗ f = LinearMap.id ∧ IsHomogeneous p 𝓝 ℳ (-r) :=
  ⟨TauCeti.LinearMap.homogeneousPart 𝓝 ℳ p₀ (-r), hf.homogeneousPart_comp_eq_id hp₀,
    TauCeti.LinearMap.isHomogeneous_homogeneousPart 𝓝 ℳ p₀ (-r)⟩

end Inverses

end IsHomogeneous

end LinearMap

namespace Submodule

section SubtypeHomogeneousPiece

variable {R ι M : Type*} [Semiring R] [AddMonoid ι] [AddCommMonoid M] [Module R M]

/-- For any submodule `U : Submodule R M` and family `ℳ : ι → Submodule R M`, the canonical
inclusion `U.subtype` is homogeneous of degree `0` from `U.homogeneousPiece ℳ` to `ℳ`. -/
@[simp]
theorem isHomogeneous_subtype_homogeneousPiece (ℳ : ι → Submodule R M) (U : Submodule R M) :
    LinearMap.IsHomogeneous U.subtype (U.homogeneousPiece ℳ) ℳ 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p u hu
  simpa only [coe_subtype, add_zero] using mem_homogeneousPiece_iff.mp hu

end SubtypeHomogeneousPiece

section HomogeneousRetractionSplitting

variable {R ι M : Type*} [Semiring R] [DecidableEq ι] [AddMonoid ι] [AddCommMonoid M] [Module R M]

/-- Given an internal decomposition `ℳ`, a homogeneous submodule `U`, and any ungraded retraction
`r : M →ₗ[R] U` satisfying `U.IsRetractionSplitting r`, its degree-`0` homogeneous part with
respect to `U.homogeneousPiece ℳ` again satisfies `U.IsRetractionSplitting`. -/
theorem isRetractionSplitting_homogeneousPart_zero (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] {U : Submodule R M}
    [DirectSum.Decomposition (U.homogeneousPiece ℳ)] {r : M →ₗ[R] U}
    (hr : U.IsRetractionSplitting r) :
    U.IsRetractionSplitting (TauCeti.LinearMap.homogeneousPart ℳ (U.homogeneousPiece ℳ) r 0) := by
  rw [isRetractionSplitting_def] at hr ⊢
  have hcomp := TauCeti.LinearMap.homogeneousPart_comp (ℳ := U.homogeneousPiece ℳ)
    (𝓝 := ℳ) (𝒞 := U.homogeneousPiece ℳ) r 0 (isHomogeneous_subtype_homogeneousPiece ℳ U)
  rw [add_zero, hr, TauCeti.LinearMap.homogeneousPart_eq_self
    (LinearMap.isHomogeneous_id (U.homogeneousPiece ℳ))] at hcomp
  exact hcomp.symm

/-- Homogenizes any ungraded bundled retraction splitting `s : U.RetractionSplitting` onto a
homogeneous submodule `U : Submodule R M` by taking its degree-`0` homogeneous part with respect to
`ℳ` and `U.homogeneousPiece ℳ`. -/
noncomputable def RetractionSplitting.homogenize {U : Submodule R M} (s : U.RetractionSplitting)
    (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ] (hU : U.IsHomogeneous ℳ) :
    U.RetractionSplitting :=
  let _ : DirectSum.Decomposition (U.homogeneousPiece ℳ) := DirectSum.Decomposition.submodule ℳ U hU
  RetractionSplitting.mk
    (TauCeti.LinearMap.homogeneousPart ℳ (U.homogeneousPiece ℳ) (s : M →ₗ[R] U) 0)
    (isRetractionSplitting_homogeneousPart_zero ℳ s.isRetractionSplitting)

/-- Definitional specification of `Submodule.RetractionSplitting.homogenize`. -/
theorem RetractionSplitting.homogenize_def {U : Submodule R M} (s : U.RetractionSplitting)
    (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ] (hU : U.IsHomogeneous ℳ) :
    s.homogenize ℳ hU =
      let _ : DirectSum.Decomposition (U.homogeneousPiece ℳ) :=
        DirectSum.Decomposition.submodule ℳ U hU
      RetractionSplitting.mk
        (TauCeti.LinearMap.homogeneousPart ℳ (U.homogeneousPiece ℳ) (s : M →ₗ[R] U) 0)
        (isRetractionSplitting_homogeneousPart_zero ℳ s.isRetractionSplitting) :=
  (rfl)

/-- Coercing `s.homogenize ℳ hU` to `M →ₗ[R] U` recovers the degree-`0` homogeneous part of `s`. -/
theorem RetractionSplitting.coe_homogenize {U : Submodule R M} (s : U.RetractionSplitting)
    (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ] (hU : U.IsHomogeneous ℳ) :
    ((s.homogenize ℳ hU : U.RetractionSplitting) : M →ₗ[R] U) =
      let _ : DirectSum.Decomposition (U.homogeneousPiece ℳ) :=
        DirectSum.Decomposition.submodule ℳ U hU
      TauCeti.LinearMap.homogeneousPart ℳ (U.homogeneousPiece ℳ) (s : M →ₗ[R] U) 0 :=
  (rfl)

/-- On `x ∈ ℳ p`, evaluating `s.homogenize ℳ hU x` and coercing to `M` yields the ambient degree-`p`
projection of `(s x : M)`. -/
theorem RetractionSplitting.coe_homogenize_apply_of_mem {U : Submodule R M}
    (s : U.RetractionSplitting) (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (hU : U.IsHomogeneous ℳ) {p : ι} {x : M} (hx : x ∈ ℳ p) :
    ((s.homogenize ℳ hU x : U) : M) = (DirectSum.decompose ℳ (s x : M) p : M) := by
  let _ : DirectSum.Decomposition (U.homogeneousPiece ℳ) := DirectSum.Decomposition.submodule ℳ U hU
  change ((TauCeti.LinearMap.homogeneousPart ℳ (U.homogeneousPiece ℳ) (s : M →ₗ[R] U) 0 x : U) :
      M) = _
  rw [TauCeti.LinearMap.homogeneousPart_apply_of_mem ℳ (U.homogeneousPiece ℳ) (s : M →ₗ[R] U) 0 hx,
    add_zero, DirectSum.coe_decompose_homogeneousPiece ℳ U]
  rfl

/-- `s.homogenize ℳ hU` is homogeneous of degree `0` from `ℳ` to `U.homogeneousPiece ℳ`. -/
@[simp]
theorem RetractionSplitting.isHomogeneous_homogenize {U : Submodule R M}
    (s : U.RetractionSplitting) (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (hU : U.IsHomogeneous ℳ) :
    LinearMap.IsHomogeneous (s.homogenize ℳ hU : M →ₗ[R] U) ℳ (U.homogeneousPiece ℳ) 0 := by
  let _ : DirectSum.Decomposition (U.homogeneousPiece ℳ) := DirectSum.Decomposition.submodule ℳ U hU
  exact TauCeti.LinearMap.isHomogeneous_homogeneousPart ℳ (U.homogeneousPiece ℳ) (s : M →ₗ[R] U) 0

/-- Composing `s.homogenize ℳ hU` with `U.subtype` yields a degree-`0` homogeneous endomorphism of
`M`. -/
@[simp]
theorem RetractionSplitting.isHomogeneous_subtype_comp_homogenize {U : Submodule R M}
    (s : U.RetractionSplitting) (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (hU : U.IsHomogeneous ℳ) :
    LinearMap.IsHomogeneous (U.subtype ∘ₗ (s.homogenize ℳ hU : M →ₗ[R] U)) ℳ ℳ 0 := by
  simpa only [add_zero] using
    (isHomogeneous_subtype_homogeneousPiece ℳ U).comp (s.isHomogeneous_homogenize ℳ hU)

/-- Over any semiring `R` and additive degree monoid `ι`, the kernel of `s.homogenize ℳ hU` is a
homogeneous submodule of `M` with respect to `ℳ`. -/
theorem RetractionSplitting.isHomogeneous_ker_homogenize {U : Submodule R M}
    (s : U.RetractionSplitting) (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (hU : U.IsHomogeneous ℳ) :
    (LinearMap.ker (s.homogenize ℳ hU : M →ₗ[R] U)).IsHomogeneous ℳ := by
  have hker : LinearMap.ker (s.homogenize ℳ hU : M →ₗ[R] U) =
      (⊥ : Submodule R M).comap (U.subtype ∘ₗ (s.homogenize ℳ hU : M →ₗ[R] U)) := by ext x; simp
  rw [Submodule.IsHomogeneous, hker]
  exact isHomogeneous_comap (g := id) Function.injective_id
    (fun p x hx ↦ by
      simpa only [id_eq, add_zero] using
        (s.isHomogeneous_subtype_comp_homogenize ℳ hU).map_mem hx)
    (isHomogeneous_bot ℳ)

end HomogeneousRetractionSplitting

section ProjectiveHomogeneousSplitting

variable {R ι M : Type*} [Ring R] [DecidableEq ι] [AddMonoid ι] [AddCommGroup M] [Module R M]

/-- Over a ring `R`, the kernel of `s.homogenize ℳ hU` is simultaneously a direct-sum complement to
`U` in `M` and a homogeneous submodule with respect to `ℳ`. -/
theorem RetractionSplitting.isCompl_and_isHomogeneous_ker_homogenize {U : Submodule R M}
    (s : U.RetractionSplitting) (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (hU : U.IsHomogeneous ℳ) :
    IsCompl U (LinearMap.ker (s.homogenize ℳ hU : M →ₗ[R] U)) ∧
      (LinearMap.ker (s.homogenize ℳ hU : M →ₗ[R] U)).IsHomogeneous ℳ :=
  ⟨(s.homogenize ℳ hU).isCompl_ker, s.isHomogeneous_ker_homogenize ℳ hU⟩

/-- Over a ring `R`, if `U` is a homogeneous submodule of `M` whose quotient `M ⧸ U` is projective,
then `U` admits a bundled retraction splitting `r : U.RetractionSplitting` that is homogeneous of
degree `0` (both into `U.homogeneousPiece ℳ` and after composing with `U.subtype`). -/
theorem exists_homogeneous_retractionSplitting_of_projective (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (U : Submodule R M) [Module.Projective R (M ⧸ U)]
    (hU : U.IsHomogeneous ℳ) :
    ∃ r : U.RetractionSplitting,
      LinearMap.IsHomogeneous (r : M →ₗ[R] U) ℳ (U.homogeneousPiece ℳ) 0 ∧
        LinearMap.IsHomogeneous (U.subtype ∘ₗ (r : M →ₗ[R] U)) ℳ ℳ 0 :=
  ⟨U.mkQRetractionSplitting.homogenize ℳ hU,
    U.mkQRetractionSplitting.isHomogeneous_homogenize ℳ hU,
    U.mkQRetractionSplitting.isHomogeneous_subtype_comp_homogenize ℳ hU⟩

/-- Over a ring `R`, if `U` is a homogeneous submodule of `M` whose quotient `M ⧸ U` is projective,
then `U` admits a homogeneous direct-sum complement `W` in `M`. -/
theorem exists_isCompl_isHomogeneous_of_projective (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (U : Submodule R M) [Module.Projective R (M ⧸ U)]
    (hU : U.IsHomogeneous ℳ) :
    ∃ W : Submodule R M, IsCompl U W ∧ W.IsHomogeneous ℳ :=
  ⟨LinearMap.ker (U.mkQRetractionSplitting.homogenize ℳ hU : M →ₗ[R] U),
    U.mkQRetractionSplitting.isCompl_and_isHomogeneous_ker_homogenize ℳ hU⟩

end ProjectiveHomogeneousSplitting

section ProdHomogenizeWitness

variable (R : Type*) [Semiring R]

/-- Canonical `ℤ`-indexed grading of `R × R` placing `LinearMap.range (LinearMap.inl R R R)` in
degree `0`, `LinearMap.range (LinearMap.inr R R R)` in degree `1`, and `⊥` in all other degrees. -/
def prodBidegreePiece (n : ℤ) : Submodule R (R × R) :=
  if n = 0 then LinearMap.range (LinearMap.inl R R R)
  else if n = 1 then LinearMap.range (LinearMap.inr R R R) else ⊥

/-- Definitional specification of `Submodule.prodBidegreePiece`. -/
theorem prodBidegreePiece_def (n : ℤ) :
    prodBidegreePiece R n = if n = 0 then LinearMap.range (LinearMap.inl R R R)
      else if n = 1 then LinearMap.range (LinearMap.inr R R R) else ⊥ :=
  (rfl)

/-- Degree-`0` piece of `Submodule.prodBidegreePiece R` is the first coordinate factor. -/
@[simp] theorem prodBidegreePiece_zero :
    prodBidegreePiece R 0 = LinearMap.range (LinearMap.inl R R R) := (rfl)

/-- Degree-`1` piece of `Submodule.prodBidegreePiece R` is the second coordinate factor. -/
@[simp] theorem prodBidegreePiece_one :
    prodBidegreePiece R 1 = LinearMap.range (LinearMap.inr R R R) := (rfl)

/-- `Submodule.prodBidegreePiece R` forms an internal direct-sum decomposition of `R × R`. -/
noncomputable instance instDecompositionProdBidegreePiece :
    DirectSum.Decomposition (prodBidegreePiece R) :=
  let inl0 := (LinearMap.inl R R R).codRestrict (prodBidegreePiece R 0) fun a ↦ by
    rw [prodBidegreePiece_zero]; exact ⟨a, rfl⟩
  let inr1 := (LinearMap.inr R R R).codRestrict (prodBidegreePiece R 1) fun b ↦ by
    rw [prodBidegreePiece_one]; exact ⟨b, rfl⟩
  DirectSum.Decomposition.ofLinearMap (prodBidegreePiece R)
    (DirectSum.lof R ℤ (fun n ↦ prodBidegreePiece R n) 0 ∘ₗ inl0 ∘ₗ LinearMap.fst R R R +
      DirectSum.lof R ℤ (fun n ↦ prodBidegreePiece R n) 1 ∘ₗ inr1 ∘ₗ LinearMap.snd R R R)
    (by ext <;> simp [inl0, inr1])
    (DirectSum.linearMap_ext R fun n ↦ by
      by_cases hn0 : n = 0
      · subst hn0
        refine LinearMap.ext fun x ↦ ?_
        rcases (by simpa only [prodBidegreePiece_zero] using x.property : x.val ∈ _) with ⟨a, ha⟩
        simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.coeLinearMap_lof,
          LinearMap.id_apply]
        have h0 : inl0 (LinearMap.fst R R R x.val) = x := Subtype.ext (by simp [inl0, ← ha])
        have h1 : inr1 (LinearMap.snd R R R x.val) = 0 := Subtype.ext (by simp [inr1, ← ha])
        rw [h0, h1, map_zero, add_zero]
      · by_cases hn1 : n = 1
        · subst hn1
          refine LinearMap.ext fun x ↦ ?_
          rcases (by simpa only [prodBidegreePiece_one] using x.property : x.val ∈ _) with ⟨b, hb⟩
          simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.coeLinearMap_lof,
            LinearMap.id_apply]
          have h0 : inl0 (LinearMap.fst R R R x.val) = 0 := Subtype.ext (by simp [inl0, ← hb])
          have h1 : inr1 (LinearMap.snd R R R x.val) = x := Subtype.ext (by simp [inr1, ← hb])
          rw [h0, h1, map_zero, zero_add]
        · refine LinearMap.ext fun x ↦ ?_
          have hbot : prodBidegreePiece R n = ⊥ := by
            rw [prodBidegreePiece_def, ite_eq_right hn0, ite_eq_right hn1]
          have hx0 : x = 0 := Subtype.ext ((Submodule.eq_bot_iff _).mp hbot x.val x.property)
          rw [hx0, map_zero, map_zero])

/-- Projecting `x : R × R` onto degree `0` of `prodBidegreePiece R` yields `(x.1, 0)`. -/
@[simp, grind =]
theorem coe_decompose_prodBidegreePiece_zero (x : R × R) :
    (DirectSum.decompose (prodBidegreePiece R) x 0 : R × R) = (x.1, 0) := by
  have hx : x = LinearMap.inl R R R x.1 + LinearMap.inr R R R x.2 := by ext <;> simp
  conv_lhs => rw [hx]
  rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
    DirectSum.decompose_of_mem_same (prodBidegreePiece R)
      (by rw [prodBidegreePiece_zero]; exact ⟨x.1, rfl⟩),
    DirectSum.decompose_of_mem_ne (prodBidegreePiece R)
      (by rw [prodBidegreePiece_one]; exact ⟨x.2, rfl⟩) one_ne_zero]
  simp

/-- Projecting `x : R × R` onto degree `1` of `prodBidegreePiece R` yields `(0, x.2)`. -/
@[simp, grind =]
theorem coe_decompose_prodBidegreePiece_one (x : R × R) :
    (DirectSum.decompose (prodBidegreePiece R) x 1 : R × R) = (0, x.2) := by
  have hx : x = LinearMap.inl R R R x.1 + LinearMap.inr R R R x.2 := by ext <;> simp
  conv_lhs => rw [hx]
  rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
    DirectSum.decompose_of_mem_ne (prodBidegreePiece R)
      (by rw [prodBidegreePiece_zero]; exact ⟨x.1, rfl⟩) zero_ne_one,
    DirectSum.decompose_of_mem_same (prodBidegreePiece R)
      (by rw [prodBidegreePiece_one]; exact ⟨x.2, rfl⟩)]
  simp

/-- Projecting `x : R × R` onto any degree `n` distinct from `0` and `1` of `prodBidegreePiece R`
yields `0`. -/
theorem coe_decompose_prodBidegreePiece_of_ne (x : R × R) {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    (DirectSum.decompose (prodBidegreePiece R) x n : R × R) = 0 := by
  have hbot : prodBidegreePiece R n = ⊥ := by
    rw [prodBidegreePiece_def, ite_eq_right hn0, ite_eq_right hn1]
  exact (Submodule.eq_bot_iff _).mp hbot _ (DirectSum.decompose (prodBidegreePiece R) x n).property

/-- The first-factor submodule `LinearMap.range (LinearMap.inl R R R)` is homogeneous with respect
to `prodBidegreePiece R`. -/
theorem isHomogeneous_range_inl_prodBidegreePiece :
    (LinearMap.range (LinearMap.inl R R R)).IsHomogeneous (prodBidegreePiece R) := by
  rintro n _ ⟨a, rfl⟩
  by_cases hn0 : n = 0
  · subst hn0; rw [coe_decompose_prodBidegreePiece_zero]; exact ⟨a, rfl⟩
  · by_cases hn1 : n = 1
    · subst hn1; rw [coe_decompose_prodBidegreePiece_one]; exact Submodule.zero_mem _
    · rw [coe_decompose_prodBidegreePiece_of_ne R _ hn0 hn1]; exact Submodule.zero_mem _

/-- Bundled sheared retraction splitting `(a, b) ↦ (a + b, 0)` from `R × R` onto
`LinearMap.range (LinearMap.inl R R R)`. -/
def shearedInlRetraction : (LinearMap.range (LinearMap.inl R R R)).RetractionSplitting :=
  RetractionSplitting.mk
    ((LinearMap.inl R R R).rangeRestrict ∘ₗ (LinearMap.fst R R R + LinearMap.snd R R R))
    (by rw [isRetractionSplitting_iff]; rintro ⟨_, a, rfl⟩; apply Subtype.ext; simp)

/-- Definitional specification of `Submodule.shearedInlRetraction`. -/
theorem shearedInlRetraction_def :
    shearedInlRetraction R = RetractionSplitting.mk
      ((LinearMap.inl R R R).rangeRestrict ∘ₗ (LinearMap.fst R R R + LinearMap.snd R R R))
      (by rw [isRetractionSplitting_iff]; rintro ⟨_, a, rfl⟩; apply Subtype.ext; simp) :=
  (rfl)

/-- Evaluating `shearedInlRetraction R` on `p : R × R` coerces in `R × R` to `(p.1 + p.2, 0)`. -/
@[simp, grind =]
theorem coe_shearedInlRetraction_apply (p : R × R) :
    (shearedInlRetraction R p : R × R) = (p.1 + p.2, 0) :=
  (rfl)

/-- Over any nontrivial semiring `R`, the sheared retraction `(a, b) ↦ (a + b, 0)` onto
`LinearMap.range (LinearMap.inl R R R)` is not homogeneous of degree `0`. -/
theorem not_isHomogeneous_shearedInlRetraction [Nontrivial R] :
    ¬ LinearMap.IsHomogeneous
        ((LinearMap.range (LinearMap.inl R R R)).subtype ∘ₗ
          (shearedInlRetraction R : (R × R) →ₗ[R] LinearMap.range (LinearMap.inl R R R)))
        (prodBidegreePiece R) (prodBidegreePiece R) 0 := by
  intro h
  have hmem1 : ((0 : R), (1 : R)) ∈ prodBidegreePiece R 1 := by
    rw [prodBidegreePiece_one]; exact ⟨1, rfl⟩
  have himg := h.map_mem hmem1
  rw [add_zero, prodBidegreePiece_one, LinearMap.comp_apply, LinearMap.coe_ofClass, coe_subtype,
    coe_shearedInlRetraction_apply, zero_add] at himg
  rcases himg with ⟨b, hb⟩
  exact zero_ne_one (congrArg Prod.fst hb)

/-- Homogenizing `shearedInlRetraction R` at degree `0` eliminates the inhomogeneous shear and
evaluates on `(a, b) : R × R` to `(a, 0)`. -/
@[simp, grind =]
theorem coe_homogenize_shearedInlRetraction_apply (p : R × R) :
    (((shearedInlRetraction R).homogenize (prodBidegreePiece R)
      (isHomogeneous_range_inl_prodBidegreePiece R) p :
        LinearMap.range (LinearMap.inl R R R)) : R × R) = (p.1, 0) := by
  have hp : p = (p.1, 0) + (0, p.2) := by ext <;> simp
  conv_lhs => rw [hp]
  rw [map_add, AddMemClass.coe_add,
    RetractionSplitting.coe_homogenize_apply_of_mem _ _ _
      (show ((p.1, (0 : R)) : R × R) ∈ prodBidegreePiece R 0 by
        rw [prodBidegreePiece_zero]; exact ⟨p.1, rfl⟩),
    RetractionSplitting.coe_homogenize_apply_of_mem _ _ _
      (show (((0 : R), p.2) : R × R) ∈ prodBidegreePiece R 1 by
        rw [prodBidegreePiece_one]; exact ⟨p.2, rfl⟩)]
  simp

/-- Over any nontrivial semiring `R`, there exists an inhomogeneous retraction splitting onto a
proper nonzero homogeneous submodule of `R × R` whose degree-`0` homogenization recovers `(a, 0)` on
every `(a, b) : R × R`. -/
theorem exists_inhomogeneous_retractionSplitting_homogenize_prod [Nontrivial R] :
    ∃ (U : Submodule R (R × R)) (hU : U.IsHomogeneous (prodBidegreePiece R))
      (s : U.RetractionSplitting),
      U ≠ ⊥ ∧ U ≠ ⊤ ∧
        ¬ LinearMap.IsHomogeneous (U.subtype ∘ₗ (s : (R × R) →ₗ[R] U))
            (prodBidegreePiece R) (prodBidegreePiece R) 0 ∧
        LinearMap.IsHomogeneous
          (U.subtype ∘ₗ (s.homogenize (prodBidegreePiece R) hU : (R × R) →ₗ[R] U))
          (prodBidegreePiece R) (prodBidegreePiece R) 0 ∧
        ∀ a b : R, ((s.homogenize (prodBidegreePiece R) hU (a, b) : U) : R × R) = (a, 0) := by
  refine ⟨LinearMap.range (LinearMap.inl R R R), isHomogeneous_range_inl_prodBidegreePiece R,
    shearedInlRetraction R, ?_, ?_, not_isHomogeneous_shearedInlRetraction R,
    (shearedInlRetraction R).isHomogeneous_subtype_comp_homogenize (prodBidegreePiece R)
      (isHomogeneous_range_inl_prodBidegreePiece R),
    fun a b ↦ coe_homogenize_shearedInlRetraction_apply R (a, b)⟩
  · intro hbot
    have hmem : ((1 : R), (0 : R)) ∈ LinearMap.range (LinearMap.inl R R R) := ⟨1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  · intro htop
    have hmem : ((0 : R), (1 : R)) ∈ (⊤ : Submodule R (R × R)) := Submodule.mem_top
    rw [← htop] at hmem
    rcases hmem with ⟨a, ha⟩
    exact zero_ne_one (congrArg Prod.snd ha)

/-- Concrete `ℤ × ℤ` witness: the inhomogeneous sheared retraction `(a, b) ↦ (a + b, 0)` onto
`LinearMap.range (LinearMap.inl ℤ ℤ ℤ)` is not homogeneous of degree `0`, and its homogenization
evaluates to `(a, 0)` for all `a b : ℤ`. -/
theorem coe_homogenize_shearedInlRetraction_int_apply (a b : ℤ) :
    ((shearedInlRetraction ℤ (a, b) : LinearMap.range (LinearMap.inl ℤ ℤ ℤ)) : ℤ × ℤ) =
        (a + b, 0) ∧
      ¬ LinearMap.IsHomogeneous
          ((LinearMap.range (LinearMap.inl ℤ ℤ ℤ)).subtype ∘ₗ
            (shearedInlRetraction ℤ : (ℤ × ℤ) →ₗ[ℤ] LinearMap.range (LinearMap.inl ℤ ℤ ℤ)))
          (prodBidegreePiece ℤ) (prodBidegreePiece ℤ) 0 ∧
      (((shearedInlRetraction ℤ).homogenize (prodBidegreePiece ℤ)
          (isHomogeneous_range_inl_prodBidegreePiece ℤ) (a, b) :
            LinearMap.range (LinearMap.inl ℤ ℤ ℤ)) : ℤ × ℤ) = (a, 0) :=
  ⟨coe_shearedInlRetraction_apply ℤ (a, b), not_isHomogeneous_shearedInlRetraction ℤ,
    coe_homogenize_shearedInlRetraction_apply ℤ (a, b)⟩

end ProdHomogenizeWitness

end Submodule
