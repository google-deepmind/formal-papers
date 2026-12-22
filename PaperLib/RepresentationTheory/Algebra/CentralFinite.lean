module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Jacobson.Ring

import Mathlib.Algebra.Polynomial.Basis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import TauCeti.RingTheory.Semisimple.DoubleCentralizer

/-!
# Central Finiteness, Zariski's Lemma, and Kaplansky's Theorem for Simple Modules

This module establishes automatic finite-dimensionality and dimension bounds for simple modules
over algebras that are module-finite over a finitely generated commutative base or central
subalgebra, without any a priori finite-dimensionality hypothesis on the module.

## Main definitions

- `PaperLib.Matrix.polyEvalZeroToEnd`: the surjective `k`-algebra homomorphism
  `Matrix (Fin 2) (Fin 2) (Polynomial k) →ₐ[k] Module.End k (Fin 2 → k)` evaluating matrix entries
  at `0 : k`.

## Main results

- `PaperLib.IsSimpleModule.moduleFinite_of_moduleFinite`,
  `PaperLib.IsSimpleModule.finiteDimensional_of_finiteDimensional`,
  `PaperLib.IsSimpleModule.finrank_pos_of_finiteDimensional`,
  `PaperLib.IsSimpleModule.finrank_le_finrank_of_finiteDimensional`: module-finiteness and
  `finrank` bounds for simple modules over module-finite algebras.
- `PaperLib.IsSimpleModule.moduleFinite_of_finiteType_of_isJacobsonRing`,
  `PaperLib.IsSimpleModule.finiteDimensional_of_finiteType`,
  `PaperLib.IsSimpleModule.finrank_eq_one_of_finiteType_of_isAlgClosed`: Zariski finiteness and
  one-dimensionality of simple modules over finite-type commutative algebras.
- `PaperLib.IsSimpleModule.finiteDimensional_of_central_finiteType`,
  `PaperLib.IsSimpleModule.finiteDimensional_end_of_central_finiteType`,
  `PaperLib.IsSimpleModule.finiteDimensional_of_subalgebra_center_finiteType`: Kaplansky's central
  finiteness theorem for simple modules and their endomorphism division algebras.
- `PaperLib.IsSimpleModule.finrank_sq_le_card_of_span_central_of_isAlgClosed`,
  `PaperLib.IsSimpleModule.finrank_sq_le_finrank_central_of_isAlgClosed`: Kaplansky
  squared-dimension bounds over algebraically closed fields.
- `PaperLib.not_finiteDimensional_ratFunc_self`,
  `PaperLib.IsSimpleModule.exists_not_finiteDimensional_of_not_finiteType`,
  `PaperLib.Matrix.polyEvalZeroToEnd_surjective`,
  `PaperLib.not_finiteDimensional_matrix_fin_two_polynomial`,
  `PaperLib.finrank_matrix_fin_two_polynomial`,
  `PaperLib.IsSimpleModule.exists_finrank_sq_eq_finrank_central_matrix_polynomial`,
  `PaperLib.IsSimpleModule.exists_isAlgClosed_finrank_sq_eq_finrank_central`: infinite-dimensional
  counterexample without `Algebra.FiniteType` and sharpness witness for Kaplansky's bound.

## References

- T. Y. Lam, *Lectures on Modules and Rings*, Springer, 1999,
  ISBN 0-387-98428-3, DOI 10.1007/978-1-4612-0525-8.
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Springer, 1995,
  ISBN 978-0-387-94268-1, DOI 10.1007/978-1-4612-5350-1.
- N. Jacobson, *Structure of Rings*, American Mathematical Society, 1956,
  DOI 10.1090/coll/037.
- M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*,
  Addison-Wesley, 1969.
- I. Kaplansky, *Groups with Representations of Bounded Degree*,
  Canadian Journal of Mathematics 1 (1949), no. 1, 105--112, DOI 10.4153/cjm-1949-011-9.
-/

public section

namespace PaperLib

namespace IsSimpleModule

/-! ### Simple modules over module-finite algebras -/

section ModuleFiniteAlgebra

/-- Every simple module `M` over an `R`-algebra `A` that is finitely generated as an `R`-module is
itself finitely generated as an `R`-module. -/
theorem moduleFinite_of_moduleFinite (R A M : Type*)
    [CommSemiring R] [Ring A] [Algebra R A] [Module.Finite R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [IsSimpleModule A M] :
    Module.Finite R M := by
  have := _root_.IsSimpleModule.nontrivial A M
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  exact Module.Finite.of_surjective ((LinearMap.toSpanSingleton A M v).restrictScalars R)
    (_root_.IsSimpleModule.toSpanSingleton_surjective A hv)

/-- Every simple module `M` over a finite-dimensional `k`-algebra `A` is finite-dimensional over
the base field `k`. -/
theorem finiteDimensional_of_finiteDimensional (k A M : Type*)
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [IsSimpleModule A M] :
    FiniteDimensional k M :=
  moduleFinite_of_moduleFinite k A M

/-- Every simple module `M` over a finite-dimensional `k`-algebra `A` has strictly positive
`k`-dimension. -/
theorem finrank_pos_of_finiteDimensional (k A M : Type*)
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [IsSimpleModule A M] :
    0 < Module.finrank k M := by
  have := finiteDimensional_of_finiteDimensional k A M
  have := _root_.IsSimpleModule.nontrivial A M
  exact Module.finrank_pos

/-- The `k`-dimension of a simple module `M` over a finite-dimensional `k`-algebra `A` does not
exceed `Module.finrank k A`. -/
theorem finrank_le_finrank_of_finiteDimensional (k A M : Type*)
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [IsSimpleModule A M] :
    Module.finrank k M ≤ Module.finrank k A := by
  have := _root_.IsSimpleModule.nontrivial A M
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  exact LinearMap.finrank_le_finrank_of_surjective
    (f := (LinearMap.toSpanSingleton A M v).restrictScalars k)
    (_root_.IsSimpleModule.toSpanSingleton_surjective A hv)

end ModuleFiniteAlgebra

/-! ### Zariski's lemma for simple modules over commutative finite-type algebras -/

section ZariskiCommutative

/-- Every simple module `M` over a commutative finite-type `R`-algebra `A` over a Jacobson ring `R`
is finitely generated as an `R`-module. -/
theorem moduleFinite_of_finiteType_of_isJacobsonRing (R A M : Type*)
    [CommRing R] [IsJacobsonRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [IsSimpleModule A M] :
    Module.Finite R M := by
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule A M›
  let _inst := Ideal.Quotient.field I
  have : Module.Finite R (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing R (A ⧸ I)
  exact Module.Finite.equiv (e.symm.restrictScalars R)

/-- Every simple module `M` over a finitely generated commutative `k`-algebra `A` is automatically
finite-dimensional over `k`, without any a priori finiteness hypothesis on `M`. -/
theorem finiteDimensional_of_finiteType (k A M : Type*)
    [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [IsSimpleModule A M] :
    FiniteDimensional k M :=
  moduleFinite_of_finiteType_of_isJacobsonRing k A M

/-- Over an algebraically closed field `k`, every simple module `M` over a finitely generated
commutative `k`-algebra `A` is one-dimensional over `k`, without any a priori finite-dimensionality
assumption on `M`. -/
theorem finrank_eq_one_of_finiteType_of_isAlgClosed (k A M : Type*)
    [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [IsSimpleModule A M] :
    Module.finrank k M = 1 := by
  have := finiteDimensional_of_finiteType k A M
  exact _root_.IsSimpleModule.finrank_eq_one_of_isMulCommutative A M k

end ZariskiCommutative

/-! ### Kaplansky's central finiteness theorem and squared-dimension bounds -/

section KaplanskyCentral

/-- **Kaplansky's central finiteness theorem.** Let `C` be a finitely generated commutative
`k`-algebra and let `A` be a `k`-algebra equipped with a compatible `C`-algebra structure (so `C`
maps into the center of `A`) such that `A` is finitely generated as a `C`-module. Then every simple
`A`-module `M` is automatically finite-dimensional over `k`. -/
theorem finiteDimensional_of_central_finiteType (k C A M : Type*)
    [Field k] [CommRing C] [Algebra k C] [Algebra.FiniteType k C]
    [Ring A] [Algebra k A] [Algebra C A] [Module.Finite C A]
    [AddCommGroup M] [Module k M] [Module C M] [Module A M]
    [IsScalarTower k C M] [IsScalarTower C A M] [IsScalarTower k A M] [IsSimpleModule A M] :
    FiniteDimensional k M := by
  classical
  have : SMulCommClass A C M := ⟨fun a c m ↦ by
    rw [← algebraMap_smul A c m, ← mul_smul, ← Algebra.commutes c a, mul_smul,
      algebraMap_smul]⟩
  have hfinCM : Module.Finite C M := moduleFinite_of_moduleFinite C A M
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  have hNoeth : IsNoetherian C M := inferInstance
  let ψ : C →ₐ[k] Module.End A M :=
    { toRingHom := algebraMap C (Module.End A M)
      commutes' := fun r ↦ by
        ext m
        simp [IsScalarTower.algebraMap_apply k C (Module.End A M)] }
  let R := ψ.range
  have hR_comm : ∀ a b : R, a * b = b * a := by
    rintro ⟨_, c₁, rfl⟩ ⟨_, c₂, rfl⟩
    exact Subtype.ext (by
      change ψ c₁ * ψ c₂ = ψ c₂ * ψ c₁
      rw [← map_mul, mul_comm, map_mul])
  have : Algebra.FiniteType k R :=
    Algebra.FiniteType.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  have : Nontrivial M := _root_.IsSimpleModule.nontrivial A M
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have hR_field : IsField R := by
    refine ⟨⟨0, 1, zero_ne_one⟩, hR_comm, ?_⟩
    rintro x hx
    have hd0 : (x.val : Module.End A M) ≠ 0 := fun h ↦ hx (Subtype.ext h)
    let d : Module.End A M := x.val
    have hd_pow_cancel : ∀ n : ℕ, d ^ n * d⁻¹ ^ n = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc d d⁻¹, mul_inv_cancel₀ hd0, one_mul, ih]
    let f : ℕ →o Submodule C M :=
      { toFun := fun n ↦ Submodule.span C (Set.range fun i : Fin (n + 1) ↦ (d⁻¹ ^ (i : ℕ)) v)
        monotone' := fun _ _ hmn ↦ Submodule.span_mono <| by
          rintro _ ⟨i, rfl⟩
          exact ⟨⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ hmn)⟩, rfl⟩ }
    obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr hNoeth f
    have hmem : (d⁻¹ ^ (m + 1)) v ∈ f m := by
      rw [hm (m + 1) (Nat.le_succ m)]
      exact Submodule.subset_span ⟨⟨m + 1, Nat.lt_succ_self (m + 1)⟩, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun C).mp hmem
    let y : R := ∑ i : Fin (m + 1), ψ.rangeRestrict (c i) * x ^ (m - (i : ℕ))
    refine ⟨y, ?_⟩
    have hxy_v : (x * y).val v = v := by
      have h1 : (d ^ (m + 1)) ((d⁻¹ ^ (m + 1)) v) = v := by
        rw [← mul_apply_eq_comp, hd_pow_cancel (m + 1), one_apply_eq_self]
      have hsum : ∑ i : Fin (m + 1), (d ^ (m + 1)) (c i • (d⁻¹ ^ (i : ℕ)) v) = v := by
        rw [← map_sum, hc, h1]
      have h2 : ((x * y).val : Module.End A M) =
          ∑ i : Fin (m + 1), ψ (c i) * d ^ (m + 1 - (i : ℕ)) := by
        change R.val (x * y) = _
        rw [map_mul, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_pow]
        have hsub : m + 1 - (i : ℕ) = (m - (i : ℕ)) + 1 := by
          have hi : (i : ℕ) ≤ m := Nat.le_of_lt_succ i.isLt
          omega
        change d * (ψ (c i) * d ^ (m - (i : ℕ))) = ψ (c i) * d ^ (m + 1 - (i : ℕ))
        obtain ⟨c₀, hc₀⟩ := x.property
        have hcomm0 : d * ψ (c i) = ψ (c i) * d := by
          have hd_eq : d = ψ c₀ := hc₀.symm
          rw [hd_eq, ← map_mul, mul_comm, map_mul]
        rw [← mul_assoc, hcomm0, mul_assoc, ← pow_succ', ← hsub]
      rw [h2, LinearMap.sum_apply, ← hsum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (i : ℕ) ≤ m + 1 := le_trans (Nat.le_of_lt_succ i.isLt) (Nat.le_succ m)
      have hcomm : d ^ (m + 1) * ψ (c i) = ψ (c i) * d ^ (m + 1) := by
        obtain ⟨c₀, hc₀⟩ := x.property
        have hd_eq : d = ψ c₀ := hc₀.symm
        rw [hd_eq, ← map_pow, ← map_mul, mul_comm, map_mul, map_pow]
      have hterm1 : (d ^ (m + 1)) (c i • (d⁻¹ ^ (i : ℕ)) v) =
          (ψ (c i) * (d ^ (m + 1) * d⁻¹ ^ (i : ℕ))) v := by
        change (d ^ (m + 1)) (ψ (c i) ((d⁻¹ ^ (i : ℕ)) v)) = _
        rw [← mul_apply_eq_comp, hcomm, ← mul_apply_eq_comp, ← mul_assoc]
      rw [hterm1]
      congr 2
      have hpow : d ^ (m + 1) = d ^ (m + 1 - (i : ℕ)) * d ^ (i : ℕ) := by
        rw [← pow_add, Nat.sub_add_cancel hi]
      rw [hpow, mul_assoc, hd_pow_cancel (i : ℕ), mul_one]
    have hdiff : ((x * y).val - 1) v = 0 := by
      rw [LinearMap.sub_apply, one_apply_eq_self, hxy_v, sub_self]
    have hxy1 : (x * y).val = 1 := by
      by_contra hne
      have hbij := LinearMap.bijective_of_ne_zero (sub_ne_zero.mpr hne)
      exact hv (hbij.1 (by rw [map_zero]; exact hdiff))
    exact Subtype.ext hxy1
  let _inst : Field R := hR_field.toField
  have : FiniteDimensional k R := finite_of_finite_type_of_isJacobsonRing k R
  have : Module.Finite R M := by
    obtain ⟨s, hs⟩ := hfinCM.fg_top
    refine ⟨⟨s, top_unique ?_⟩⟩
    intro m hm
    have hm' : m ∈ Submodule.span C (s : Set M) := hs.symm ▸ hm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm'
    · exact fun _ h ↦ Submodule.subset_span h
    · exact Submodule.zero_mem _
    · exact fun _ _ _ _ ↦ Submodule.add_mem _
    · intro c x _ hx
      have hsmul : c • x = ψ.rangeRestrict c • x := rfl
      rw [hsmul]
      exact Submodule.smul_mem _ _ hx
  have : IsScalarTower k R M :=
    ⟨fun a b m ↦ by
      change (a • b).val m = a • (b.val m)
      simp⟩
  exact Module.Finite.trans R M

/-- Under the hypotheses of Kaplansky's central finiteness theorem, the endomorphism division ring
`Module.End A M` of any simple `A`-module `M` is finite-dimensional over `k`. -/
theorem finiteDimensional_end_of_central_finiteType (k C A M : Type*)
    [Field k] [CommRing C] [Algebra k C] [Algebra.FiniteType k C]
    [Ring A] [Algebra k A] [Algebra C A] [Module.Finite C A]
    [AddCommGroup M] [Module k M] [Module C M] [Module A M]
    [IsScalarTower k C M] [IsScalarTower C A M] [IsScalarTower k A M] [IsSimpleModule A M] :
    FiniteDimensional k (Module.End A M) := by
  have := finiteDimensional_of_central_finiteType k C A M
  exact Module.Finite.of_injective (LinearMap.restrictScalarsₗ k A M M k)
    (LinearMap.restrictScalars_injective k)

/-- Convenient subalgebra formulation of Kaplansky's central finiteness theorem: if `S` is a
central finitely generated `k`-subalgebra of `A` over which `A` is module-finite, then every simple
`A`-module `M` is finite-dimensional over `k`. -/
theorem finiteDimensional_of_subalgebra_center_finiteType {k A M : Type*}
    [Field k] [Ring A] [Algebra k A] (S : Subalgebra k A)
    (hcomm : ∀ s ∈ S, ∀ a : A, s * a = a * s) [Algebra.FiniteType k S] [Module.Finite S A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [IsSimpleModule A M] :
    FiniteDimensional k M := by
  let instCommS : CommRing S :=
    { (inferInstance : Ring S) with
      mul_comm := fun a b ↦ Subtype.ext (hcomm a.val a.property b.val) }
  let instAlgSA : Algebra S A :=
    { algebraMap := S.val.toRingHom
      commutes' := fun s a ↦ hcomm s.val s.property a
      smul_def' := fun _ _ ↦ rfl }
  let instModSM : Module S M := Module.compHom M S.val.toRingHom
  have instTowerSAM : @IsScalarTower S A M instAlgSA.toSMul _ instModSM.toSMul :=
    ⟨fun s a m ↦ mul_smul s.val a m⟩
  have instTowerkSM : @IsScalarTower k S M _ instModSM.toSMul _ :=
    ⟨fun r s m ↦ by
      change ((r • s : S) : A) • m = r • ((s : A) • m)
      rw [Subalgebra.coe_smul, smul_assoc]⟩
  exact @finiteDimensional_of_central_finiteType k S A M _ instCommS _ _ _ _ instAlgSA
    _ _ _ instModSM _ instTowerkSM instTowerSAM _ _

/-- **Kaplansky's squared-dimension bound (spanning set form).** Over an algebraically closed field
`k`, if `A` is module-finite over a finitely generated central `k`-algebra `C` and `s : Finset A`
spans `A` as a `C`-module, then every simple `A`-module `M` satisfies
`(Module.finrank k M)² ≤ s.card`. -/
theorem finrank_sq_le_card_of_span_central_of_isAlgClosed (k C A M : Type*)
    [Field k] [IsAlgClosed k] [CommRing C] [Algebra k C] [Algebra.FiniteType k C]
    [Ring A] [Algebra k A] [Algebra C A] [Module.Finite C A]
    [AddCommGroup M] [Module k M] [Module C M] [Module A M]
    [IsScalarTower k C M] [IsScalarTower C A M] [IsScalarTower k A M] [IsSimpleModule A M]
    {s : Finset A} (hs : Submodule.span C (s : Set A) = ⊤) :
    Module.finrank k M ^ 2 ≤ s.card := by
  classical
  have : FiniteDimensional k M := finiteDimensional_of_central_finiteType k C A M
  have hscalar : ∀ g : Module.End A M, ∃ r : k, ∀ m : M, g m = r • m := fun g ↦ by
    obtain ⟨r, hr⟩ := (_root_.IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 g
    exact ⟨r, fun m ↦ by simpa using (LinearMap.congr_fun hr m).symm⟩
  have hsurj : Function.Surjective (Algebra.lsmul k k M : A →ₐ[k] Module.End k M) :=
    Algebra.lsmul_surjective_of_forall_end_eq_smul hscalar
  have : SMulCommClass A C M := ⟨fun a c m ↦ by
    rw [← algebraMap_smul A c m, ← mul_smul, ← Algebra.commutes c a, mul_smul,
      algebraMap_smul]⟩
  let ρ : A →ₐ[k] Module.End k M := Algebra.lsmul k k M
  have hspan : Submodule.span k (s.image ρ : Set (Module.End k M)) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    obtain ⟨a, rfl⟩ := hsurj f
    have ha : a ∈ Submodule.span C (s : Set A) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem ρ hx))
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      obtain ⟨r, hr⟩ := hscalar (algebraMap C (Module.End A M) c)
      have hcx : ρ (c • x) = r • ρ x := by
        ext m
        change (c • x) • m = r • (x • m)
        rw [IsScalarTower.smul_assoc c x m]
        exact hr (x • m)
      rw [hcx]
      exact Submodule.smul_mem _ r hx
  have hfin : Module.finrank k (Module.End k M) ≤ (s.image ρ).card := by
    have h1 := finrank_span_finset_le_card (R := k) (s.image ρ)
    rw [Set.finrank, hspan, finrank_top] at h1
    exact h1
  have hcard : (s.image ρ).card ≤ s.card := Finset.card_image_le
  have hend : Module.finrank k (Module.End k M) = Module.finrank k M ^ 2 := by
    change Module.finrank k (M →ₗ[k] M) = Module.finrank k M ^ 2
    rw [Module.finrank_linearMap, sq]
  omega

/-- **Kaplansky's squared-dimension bound (free central rank form).** Over an algebraically closed
field `k`, if `A` is finite and free over a finitely generated central `k`-algebra `C`, then every
simple `A`-module `M` satisfies `(Module.finrank k M)² ≤ Module.finrank C A`. -/
theorem finrank_sq_le_finrank_central_of_isAlgClosed (k C A M : Type*)
    [Field k] [IsAlgClosed k] [CommRing C] [Algebra k C] [Algebra.FiniteType k C]
    [Ring A] [Algebra k A] [Algebra C A]
    [Module.Free C A] [Module.Finite C A]
    [AddCommGroup M] [Module k M] [Module C M] [Module A M]
    [IsScalarTower k C M] [IsScalarTower C A M] [IsScalarTower k A M] [IsSimpleModule A M] :
    Module.finrank k M ^ 2 ≤ Module.finrank C A := by
  classical
  have : Nontrivial M := _root_.IsSimpleModule.nontrivial A M
  have : Nontrivial A := by
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    refine ⟨0, 1, fun h01 ↦ hv ?_⟩
    have : (0 : A) • v = (1 : A) • v := congrArg (· • v) h01
    simpa using this.symm
  have : Nontrivial C := by
    refine ⟨0, 1, fun h01 ↦ ?_⟩
    have : (algebraMap C A 0 : A) = algebraMap C A 1 := congrArg (algebraMap C A) h01
    simp at this
  let b := Module.Free.chooseBasis C A
  let s : Finset A := Finset.univ.image b
  have hs : Submodule.span C (s : Set A) = ⊤ := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, b.span_eq]
  have hle := finrank_sq_le_card_of_span_central_of_isAlgClosed k C A M hs
  have hcard : s.card ≤ Fintype.card (Module.Free.ChooseBasisIndex C A) :=
    Finset.card_image_le
  have hfr : Module.finrank C A = Fintype.card (Module.Free.ChooseBasisIndex C A) :=
    Module.finrank_eq_card_chooseBasisIndex C A
  omega

end KaplanskyCentral

end IsSimpleModule

/-! ### Counterexample without finite-type generation and sharpness witness -/

section CentralFinitenessWitnesses

/-- The rational function field `RatFunc k` over any field `k` is infinite-dimensional as a
`k`-vector space, providing a simple module over itself (`IsSimpleModule (RatFunc k) (RatFunc k)`)
where Zariski finiteness fails once `Algebra.FiniteType k A` is omitted. -/
theorem not_finiteDimensional_ratFunc_self (k : Type*) [Field k] :
    ¬ FiniteDimensional k (RatFunc k) := by
  intro hfd
  let φ : Polynomial k →ₗ[k] RatFunc k :=
    { toFun := algebraMap (Polynomial k) (RatFunc k)
      map_add' := map_add _
      map_smul' := fun r p ↦ by
        change algebraMap (Polynomial k) (RatFunc k) (r • p) =
          r • algebraMap (Polynomial k) (RatFunc k) p
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def] }
  have hinj : Function.Injective φ := FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k)
  have : FiniteDimensional k (Polynomial k) := Module.Finite.of_injective φ hinj
  exact Infinite.not_finite (Polynomial.basisMonomials k).linearIndependent.finite_of_isNoetherian

/-- Even over an algebraically closed field `k` (witnessed by `AlgebraicClosure ℚ`), dropping
`Algebra.FiniteType k A` admits a commutative `k`-algebra `A` and a simple `A`-module `M` that is
not finite-dimensional over `k`. -/
theorem IsSimpleModule.exists_not_finiteDimensional_of_not_finiteType :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (A : Type) (_ : CommRing A)
      (_ : Algebra k A) (M : Type) (_ : AddCommGroup M) (_ : Module k M) (_ : Module A M)
      (_ : IsScalarTower k A M),
      IsSimpleModule A M ∧ ¬ FiniteDimensional k M := by
  let k := AlgebraicClosure ℚ
  exact ⟨k, inferInstance, inferInstance, RatFunc k, inferInstance, inferInstance,
    RatFunc k, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_finiteDimensional_ratFunc_self k⟩

namespace Matrix

open scoped _root_.Matrix

/-- The `k`-algebra homomorphism `M₂(k[X]) →ₐ[k] End_k(k²)` evaluating matrix entries at `0 : k`
and acting on column vectors `Fin 2 → k`. -/
@[expose] noncomputable def polyEvalZeroToEnd (k : Type*) [Field k] :
    Matrix (Fin 2) (Fin 2) (Polynomial k) →ₐ[k] Module.End k (Fin 2 → k) :=
  (_root_.Matrix.toLinAlgEquiv' (R := k) (n := Fin 2)).toAlgHom.comp
    ((Polynomial.aeval (0 : k)).mapMatrix (m := Fin 2))

/-- Definitional equality for `PaperLib.Matrix.polyEvalZeroToEnd`. -/
lemma polyEvalZeroToEnd_def (k : Type*) [Field k] :
    polyEvalZeroToEnd k =
      (_root_.Matrix.toLinAlgEquiv' (R := k) (n := Fin 2)).toAlgHom.comp
        ((Polynomial.aeval (0 : k)).mapMatrix (m := Fin 2)) :=
  rfl

/-- Evaluating `PaperLib.Matrix.polyEvalZeroToEnd` at a matrix `M` and vector `v` multiplies `v` by
the entrywise evaluation of `M` at `0`. -/
@[simp, grind =]
lemma polyEvalZeroToEnd_apply (k : Type*) [Field k]
    (M : Matrix (Fin 2) (Fin 2) (Polynomial k)) (v : Fin 2 → k) :
    polyEvalZeroToEnd k M v = M.map (Polynomial.eval 0) *ᵥ v := by
  change _root_.Matrix.toLinAlgEquiv' (M.map (Polynomial.aeval (0 : k))) v = _
  rw [_root_.Matrix.toLinAlgEquiv'_apply]
  congr 1

/-- The evaluation-at-zero representation `M₂(k[X]) →ₐ[k] End_k(k²)` is surjective. -/
theorem polyEvalZeroToEnd_surjective (k : Type*) [Field k] :
    Function.Surjective (polyEvalZeroToEnd k) := by
  intro f
  refine ⟨((_root_.Matrix.toLinAlgEquiv' (R := k) (n := Fin 2)).symm f).map Polynomial.C, ?_⟩
  apply LinearMap.ext
  intro v
  have hmap : (((_root_.Matrix.toLinAlgEquiv' (R := k) (n := Fin 2)).symm f).map Polynomial.C).map
      (Polynomial.eval 0) = (_root_.Matrix.toLinAlgEquiv' (R := k) (n := Fin 2)).symm f := by
    ext a b
    simp
  rw [polyEvalZeroToEnd_apply, hmap, ← _root_.Matrix.toLinAlgEquiv'_apply,
    AlgEquiv.apply_symm_apply]

end Matrix

/-- The noncommutative `k`-algebra `Matrix (Fin 2) (Fin 2) (Polynomial k)` is infinite-dimensional
over `k`. -/
theorem not_finiteDimensional_matrix_fin_two_polynomial (k : Type*) [Field k] :
    ¬ FiniteDimensional k (Matrix (Fin 2) (Fin 2) (Polynomial k)) := by
  intro hfd
  let ι : Polynomial k →ₗ[k] Matrix (Fin 2) (Fin 2) (Polynomial k) :=
    { toFun := algebraMap (Polynomial k) (Matrix (Fin 2) (Fin 2) (Polynomial k))
      map_add' := map_add _
      map_smul' := fun r p ↦ by
        change algebraMap (Polynomial k) (Matrix (Fin 2) (Fin 2) (Polynomial k)) (r • p) =
          r • algebraMap (Polynomial k) (Matrix (Fin 2) (Fin 2) (Polynomial k)) p
        ext i j
        simp [_root_.Matrix.algebraMap_matrix_apply, Algebra.smul_def] }
  have hinj : Function.Injective ι := fun p q hpq ↦ by
    have h00 := congrFun (congrFun hpq 0) 0
    simpa [ι, _root_.Matrix.algebraMap_matrix_apply] using h00
  have : FiniteDimensional k (Polynomial k) := Module.Finite.of_injective ι hinj
  exact Infinite.not_finite (Polynomial.basisMonomials k).linearIndependent.finite_of_isNoetherian

/-- The matrix algebra `Matrix (Fin 2) (Fin 2) (Polynomial k)` is free of rank `4` over its center
`Polynomial k`. -/
theorem finrank_matrix_fin_two_polynomial (k : Type*) [Field k] :
    Module.finrank (Polynomial k) (Matrix (Fin 2) (Fin 2) (Polynomial k)) = 4 := by
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]

/-- **Sharpness witness for Kaplansky's squared-dimension bound.** Over any field `k` (in
particular, any algebraically closed field `k`), the infinite-dimensional noncommutative
`k`-algebra `A = Matrix (Fin 2) (Fin 2) (Polynomial k)` is free and finite of rank `4` over the
finitely generated commutative `k`-algebra `C = Polynomial k`, and `M = (Fin 2 → k)` equipped with
the `A`-action via `PaperLib.Matrix.polyEvalZeroToEnd k` is a simple `A`-module achieving equality
`Module.finrank k (Fin 2 → k) ^ 2 = Module.finrank C A` (`4 = 4`). -/
theorem IsSimpleModule.exists_finrank_sq_eq_finrank_central_matrix_polynomial
    (k : Type*) [Field k] :
    ¬ FiniteDimensional k (Matrix (Fin 2) (Fin 2) (Polynomial k)) ∧
      Module.Free (Polynomial k) (Matrix (Fin 2) (Fin 2) (Polynomial k)) ∧
      Module.Finite (Polynomial k) (Matrix (Fin 2) (Fin 2) (Polynomial k)) ∧
      Module.finrank (Polynomial k) (Matrix (Fin 2) (Fin 2) (Polynomial k)) = 4 ∧
      ∃ (instModC : Module (Polynomial k) (Fin 2 → k))
        (instModA : Module (Matrix (Fin 2) (Fin 2) (Polynomial k)) (Fin 2 → k)),
        @IsScalarTower k (Polynomial k) (Fin 2 → k) _ instModC.toSMul _ ∧
        @IsScalarTower (Polynomial k) (Matrix (Fin 2) (Fin 2) (Polynomial k)) (Fin 2 → k)
          _ instModA.toSMul instModC.toSMul ∧
        @IsScalarTower k (Matrix (Fin 2) (Fin 2) (Polynomial k)) (Fin 2 → k) _
          instModA.toSMul _ ∧
        @IsSimpleModule (Matrix (Fin 2) (Fin 2) (Polynomial k)) _ (Fin 2 → k) _ instModA ∧
        Module.finrank k (Fin 2 → k) ^ 2 =
          Module.finrank (Polynomial k) (Matrix (Fin 2) (Fin 2) (Polynomial k)) := by
  let φ := Matrix.polyEvalZeroToEnd k
  let instModC : Module (Polynomial k) (Fin 2 → k) :=
    Module.compHom (Fin 2 → k) (Polynomial.evalRingHom (0 : k))
  let instModA : Module (Matrix (Fin 2) (Fin 2) (Polynomial k)) (Fin 2 → k) :=
    Module.compHom (Fin 2 → k) φ.toRingHom
  refine ⟨not_finiteDimensional_matrix_fin_two_polynomial k, inferInstance, inferInstance,
    finrank_matrix_fin_two_polynomial k, instModC, instModA, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun r p v ↦ ?_⟩
    change Polynomial.eval 0 (r • p) • v = r • (Polynomial.eval 0 p • v)
    rw [Polynomial.eval_smul, smul_assoc]
  · refine ⟨fun p A v ↦ ?_⟩
    change φ (p • A) v = Polynomial.eval 0 p • (φ A v)
    ext i
    simp [φ, _root_.Matrix.mulVec, dotProduct, mul_add, mul_assoc]
  · refine ⟨fun r A v ↦ ?_⟩
    change φ (r • A) v = r • (φ A v)
    rw [map_smul]
    rfl
  · have : Nontrivial (Fin 2 → k) := inferInstance
    have hEndSimple : IsSimpleModule (Module.End k (Fin 2 → k)) (Fin 2 → k) := inferInstance
    have hsurj : RingHomSurjective φ.toRingHom := ⟨Matrix.polyEvalZeroToEnd_surjective k⟩
    let l : @LinearMap (Matrix (Fin 2) (Fin 2) (Polynomial k)) (Module.End k (Fin 2 → k)) _ _
        φ.toRingHom (Fin 2 → k) (Fin 2 → k) _ _ instModA _ :=
      { toFun := id
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact (@LinearMap.isSimpleModule_iff_of_bijective
      (Matrix (Fin 2) (Fin 2) (Polynomial k)) (Module.End k (Fin 2 → k)) _ _
      (Fin 2 → k) _ instModA (Fin 2 → k) _ _ φ.toRingHom hsurj l Function.bijective_id).mpr
      hEndSimple
  · rw [Module.finrank_pi, Fintype.card_fin, finrank_matrix_fin_two_polynomial]
    rfl

/-- Concrete algebraically closed sharpness witness (`k = AlgebraicClosure ℚ`) where all hypotheses
of Kaplansky's squared-dimension bound hold simultaneously on an infinite-dimensional
noncommutative algebra `A = Matrix (Fin 2) (Fin 2) (Polynomial k)` over `C = Polynomial k` and
equality `Module.finrank k M ^ 2 = Module.finrank C A = 4` is attained. -/
theorem IsSimpleModule.exists_isAlgClosed_finrank_sq_eq_finrank_central :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k)
      (C : Type) (_ : CommRing C) (_ : Algebra k C) (_ : Algebra.FiniteType k C)
      (A : Type) (_ : Ring A) (_ : Algebra k A) (_ : Algebra C A) (_ : IsScalarTower k C A)
      (_ : Module.Free C A) (_ : Module.Finite C A)
      (M : Type) (_ : AddCommGroup M) (_ : Module k M) (_ : Module C M) (_ : Module A M)
      (_ : IsScalarTower k C M) (_ : IsScalarTower C A M) (_ : IsScalarTower k A M),
      ¬ FiniteDimensional k A ∧ IsSimpleModule A M ∧
        Module.finrank k M ^ 2 = Module.finrank C A ∧ Module.finrank C A = 4 := by
  let k := AlgebraicClosure ℚ
  obtain ⟨hnotFD, hFree, hFin, hfr, instModC, instModA, hTkCM, hTCAM, hTkAM, hSimple, hsq⟩ :=
    IsSimpleModule.exists_finrank_sq_eq_finrank_central_matrix_polynomial k
  exact ⟨k, inferInstance, inferInstance,
    Polynomial k, inferInstance, inferInstance, inferInstance,
    Matrix (Fin 2) (Fin 2) (Polynomial k), inferInstance, inferInstance, inferInstance,
    inferInstance, hFree, hFin,
    Fin 2 → k, inferInstance, inferInstance, instModC, instModA, hTkCM, hTCAM, hTkAM,
    hnotFD, hSimple, hsq, hfr⟩

end CentralFinitenessWitnesses

end PaperLib
