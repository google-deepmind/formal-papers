/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import PaperLib.RingTheory.IntegralClosure.Ideal

import PaperLib.RingTheory.GradedResolution.MinimalResolution
import PaperLib.RingTheory.GradedResolution.RegularSequencePowers
import PaperLib.RingTheory.IntegralClosure.Graded
import PaperLib.RingTheory.IntegralClosure.Prufer
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Homogeneity and Castelnuovo–Mumford Regularity of Ideal Integral Closures

Over an arbitrary graded commutative ring `R` graded by a cancellative torsion-free commutative
monoid `M`, the integral closure `I.integralClosureIdeal` of any homogeneous ideal `I` remains
homogeneous. Specializing to the standard `ℤ`-graded polynomial ring `MvPolynomial V k` over a
field `k` (`[Finite V]`), this module formulates the Küronya–Pintye inequality
`reg (Ī) ≤ reg (I)` (`Ideal.HasKuronyaPintyeProperty`) together with its fixed-dimension and
global conjecture predicates (`Ideal.KuronyaPintyeConjecture`,
`Ideal.GlobalKuronyaPintyeConjecture`), proves the graded-Nakayama minimal-generator regularity
lower bound, establishes quotient reductions and unconditional zero- and one-variable proofs, and
constructs a strictly non-integrally-closed bivariate monomial witness `(X₀², X₁²)`. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

* `Ideal.HasKuronyaPintyeProperty`: predicate asserting `polyReg (I.integralClosureIdeal) ≤
  polyReg I` whenever `I` is homogeneous for `TauCeti.mvPolynomialGrade V k`.
* `Ideal.KuronyaPintyeConjecture`: fixed-dimension Küronya–Pintye conjecture in `n` variables.
* `Ideal.GlobalKuronyaPintyeConjecture`: global Küronya–Pintye conjecture across all finite
  variable alphabets.

## Main results

* `Ideal.IsHomogeneous.integralClosureIdeal`,
  `Ideal.isHomogeneous_integralClosureIdeal_mvPolynomialGrade`: homogeneity of
  `I.integralClosureIdeal` for any homogeneous ideal over a cancellative torsion-free monoid
  grading, and specialization to `TauCeti.mvPolynomialGrade V k`.
* `Ideal.polyBetti_ofIdealObj_zero_ne_zero_of_notMem_mul`,
  `Ideal.le_polyReg_ofIdealObj_of_notMem_mul`: graded-Nakayama minimal-generator Betti positivity
  and regularity lower bound for homogeneous ideals in `MvPolynomial V k`.
* `Ideal.globalKuronyaPintyeConjecture_iff_forall`: equivalence between the global conjecture and
  holding in every finite dimension `n : ℕ`.
* `Ideal.hasKuronyaPintyeProperty_bot`, `Ideal.hasKuronyaPintyeProperty_top`,
  `Ideal.hasKuronyaPintyeProperty_of_isIntegrallyClosedIdeal`,
  `Ideal.hasKuronyaPintyeProperty_iff_quotient`, `Ideal.hasKuronyaPintyeProperty_of_quotient_le`:
  trivial, integrally closed, and quotient-regularity criteria.
* `Ideal.kuronyaPintyeConjecture_zero`, `Ideal.kuronyaPintyeConjecture_one`: unconditional
  proofs of the Küronya–Pintye property in `0` and `1` variables.
* `Ideal.isHomogeneous_monomialSquareIdeal`, `Ideal.hasKuronyaPintyeProperty_monomialSquareIdeal`:
  strictly non-integrally-closed witness `(X₀², X₁²)` in `MvPolynomial (Fin 2) ℚ` satisfying
  `reg (Ī) = 2 < 3 = reg (I)`.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*,
  Cambridge University Press, 2006.
* D. Eisenbud, *Commutative Algebra: with a View Toward Algebraic Geometry*,
  Springer, 1995, `doi:10.1007/978-1-4612-5350-1`.
* A. Küronya and N. Pintye, *Castelnuovo–Mumford Regularity and Log-canonical Thresholds*,
  `arXiv:1312.7778` (2013).
* Amir Mafi, Rando Rasul Qadir, *On the Regularity of Dominant and Almost Complete Intersection
  Monomial Ideals*, arXiv:2606.08009 (2026) (source licensed under CC BY 4.0).

## Tags

integral closure, homogeneous ideal, Castelnuovo-Mumford regularity, graded Betti numbers
-/

public section

open Polynomial CategoryTheory
open scoped AlgebraMonoidAlgebra

namespace Ideal

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-! ### 1. Homogeneity of `Ideal.integralClosureIdeal` -/

section HomogeneousIntegralClosure

private lemma coeff_mul_single_zero {M A : Type*} [AddMonoid M] [Semiring A]
    (a : AddMonoidAlgebra A M) (b : A) (m : M) :
    (a * AddMonoidAlgebra.single (0 : M) b).coeff m = a.coeff m * b := by
  classical
  induction a using AddMonoidAlgebra.induction_on with
  | of m' =>
      rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.single_mul_single, add_zero, one_mul,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      simp only [Finsupp.single_apply, ite_mul, one_mul, zero_mul]
  | add x y hx hy =>
      rw [add_mul, AddMonoidAlgebra.coeff_add, add_apply, hx, hy,
        AddMonoidAlgebra.coeff_add, add_apply, add_mul]
  | smul r x hx =>
      rw [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, smul_apply, hx,
        AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

private lemma coeff_mapRingHom_C_coaction {M σ R : Type*} [DecidableEq M] [AddMonoid M]
    [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R] (ℬ : M → σ) [GradedRing ℬ]
    (r : R) (m : M) :
    ((AddMonoidAlgebra.mapRingHom M (Polynomial.C : R →+* R[X]))
      (GradedRing.coaction ℬ r)).coeff m =
      Polynomial.C (GradedRing.proj ℬ m r) := by
  rw [AddMonoidAlgebra.coeff_mapRingHom, GradedRing.coeff_coaction]

private noncomputable def evalCoaction {M σ R : Type*} [DecidableEq M] [AddCommMonoid M]
    [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R] (ℬ : M → σ) [GradedRing ℬ] :
    R[X] →+* AddMonoidAlgebra R[X] M :=
  Polynomial.eval₂RingHom
    ((AddMonoidAlgebra.mapRingHom M (Polynomial.C : R →+* R[X])).comp (GradedRing.coaction ℬ))
    (AddMonoidAlgebra.single (0 : M) Polynomial.X)

private lemma coeff_coeff_evalCoaction {M σ R : Type*} [DecidableEq M] [AddCommMonoid M]
    [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R] (ℬ : M → σ) [GradedRing ℬ]
    (f : R[X]) (m : M) (n : ℕ) :
    ((evalCoaction ℬ f).coeff m).coeff n = GradedRing.proj ℬ m (f.coeff n) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, Polynomial.coeff_add,
        Polynomial.coeff_add, map_add, hp, hq]
  | monomial k r =>
      conv_lhs => rw [← Polynomial.C_mul_X_pow_eq_monomial]
      dsimp only [evalCoaction]
      rw [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
        AddMonoidAlgebra.single_pow, nsmul_zero, RingHom.comp_apply, coeff_mul_single_zero,
        coeff_mapRingHom_C_coaction, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
      split_ifs with hkn
      · subst hkn; rfl
      · rw [map_zero]

private lemma coeff_evalCoaction_mem_reesAlgebra {M σ R : Type*} [DecidableEq M] [AddCommMonoid M]
    [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R] (ℬ : M → σ) [GradedRing ℬ]
    {I : Ideal R} (hI : I.IsHomogeneous ℬ) (f : reesAlgebra I) (m : M) :
    (evalCoaction ℬ (f : R[X])).coeff m ∈ reesAlgebra I := by
  intro n
  change ((evalCoaction ℬ (f : R[X])).coeff m).coeff n ∈ I ^ n
  rw [coeff_coeff_evalCoaction, GradedRing.proj_apply]
  exact hI.pow n m (f.property n)

private noncomputable def evalCoactionRees {M σ R : Type*} [DecidableEq M] [AddCommMonoid M]
    [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R] (ℬ : M → σ) [GradedRing ℬ]
    {I : Ideal R} (hI : I.IsHomogeneous ℬ) :
    reesAlgebra I →+* AddMonoidAlgebra (reesAlgebra I) M :=
  let toFun : reesAlgebra I → AddMonoidAlgebra (reesAlgebra I) M := fun f ↦
    .ofCoeff <| Finsupp.onFinset (evalCoaction ℬ (f : R[X])).coeff.support
      (fun m ↦ ⟨(evalCoaction ℬ (f : R[X])).coeff m, coeff_evalCoaction_mem_reesAlgebra ℬ hI f m⟩)
      (fun _ hm ↦ Finsupp.mem_support_iff.mpr fun h0 ↦ hm (Subtype.ext h0))
  have hcomp : ∀ f : reesAlgebra I,
      AddMonoidAlgebra.mapRingHom M (reesAlgebra I).subtype (toFun f) =
        evalCoaction ℬ (f : R[X]) := fun f ↦ by
    ext m
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    rfl
  have hinj : Function.Injective (AddMonoidAlgebra.mapRingHom M (reesAlgebra I).subtype) :=
    AddMonoidAlgebra.map_injective (reesAlgebra I).subtype.toAddMonoidHom Subtype.val_injective
  { toFun := toFun
    map_one' := hinj (by rw [hcomp, OneMemClass.coe_one, map_one, map_one])
    map_mul' := fun x y ↦ hinj (by
      rw [hcomp, Subalgebra.coe_mul, map_mul, map_mul, hcomp, hcomp])
    map_zero' := hinj (by rw [hcomp, ZeroMemClass.coe_zero, map_zero, map_zero])
    map_add' := fun x y ↦ hinj (by
      rw [hcomp, Subalgebra.coe_add, map_add, map_add, hcomp, hcomp]) }

private lemma mapRingHom_evalCoactionRees_comp {M σ R : Type*} [DecidableEq M] [AddCommMonoid M]
    [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R] (ℬ : M → σ) [GradedRing ℬ]
    {I : Ideal R} (hI : I.IsHomogeneous ℬ) :
    (AddMonoidAlgebra.mapRingHom M (reesAlgebra I).subtype).comp (evalCoactionRees ℬ hI) =
      (evalCoaction ℬ).comp (reesAlgebra I).subtype := by
  refine RingHom.ext fun f ↦ AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
  change ((AddMonoidAlgebra.mapRingHom M (reesAlgebra I).subtype
    (evalCoactionRees ℬ hI f)).coeff m) = (evalCoaction ℬ (f : R[X])).coeff m
  rw [AddMonoidAlgebra.coeff_mapRingHom]
  rfl

/-- **Homogeneity of ideal integral closure.** Over a commutative ring `R` graded by a
cancellative torsion-free commutative monoid `M`, the integral closure `I.integralClosureIdeal` of
any homogeneous ideal `I` is homogeneous. -/
theorem IsHomogeneous.integralClosureIdeal {M σ R : Type*} [DecidableEq M] [AddCommMonoid M]
    [IsCancelAdd M] [Module.IsTorsionFree ℕ M] [CommRing R] [SetLike σ R]
    [AddSubmonoidClass σ R] {ℬ : M → σ} [GradedRing ℬ] {I : Ideal R}
    (hI : I.IsHomogeneous ℬ) : I.integralClosureIdeal.IsHomogeneous ℬ := by
  intro m x hx
  -- Step 1: Map the monic integral equation for `x * T` along `evalCoactionRees`.
  rw [mem_integralClosureIdeal_iff] at hx
  obtain ⟨P, hP_monic, hP_eval⟩ := hx
  have hcoact : IsIntegral (AddMonoidAlgebra (reesAlgebra I) M)
      (evalCoaction ℬ (Polynomial.monomial 1 x)) := by
    refine ⟨P.map (evalCoactionRees ℬ hI), hP_monic.map (evalCoactionRees ℬ hI), ?_⟩
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂
        ((AddMonoidAlgebra.mapRingHom M (algebraMap (reesAlgebra I) R[X])).comp
          (evalCoactionRees ℬ hI))
        (evalCoaction ℬ (Polynomial.monomial 1 x)) P = 0
    have hsub : (algebraMap (reesAlgebra I) R[X]) = (reesAlgebra I).subtype := rfl
    rw [hsub, mapRingHom_evalCoactionRees_comp ℬ hI, ← Polynomial.hom_eval₂]
    change evalCoaction ℬ
      (P.eval₂ (algebraMap (reesAlgebra I) R[X]) (Polynomial.monomial 1 x)) = 0
    rw [hP_eval, map_zero]
  -- Step 2: Apply coefficientwise integrality over cancellative torsion-free `M`.
  have hcoeff := (AddMonoidAlgebra.isIntegral_iff_isIntegral_coeff (R := reesAlgebra I)
    (S := R[X]) (M := M)).mp hcoact m
  have hmon : (evalCoaction ℬ (Polynomial.monomial 1 x)).coeff m =
      Polynomial.monomial 1 (GradedRing.proj ℬ m x) := by
    ext n
    rw [coeff_coeff_evalCoaction, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
    split_ifs with h1n
    · subst h1n; rfl
    · exact map_zero (GradedRing.proj ℬ m)
  rw [hmon] at hcoeff
  rw [← mem_integralClosureIdeal_iff I, GradedRing.proj_apply] at hcoeff
  exact hcoeff

/-- Over `MvPolynomial V k` with standard `ℤ`-grading `TauCeti.mvPolynomialGrade V k`, the integral
closure `I.integralClosureIdeal` of any homogeneous ideal `I` is homogeneous. -/
theorem isHomogeneous_integralClosureIdeal_mvPolynomialGrade {V k : Type*} [CommRing k]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    I.integralClosureIdeal.IsHomogeneous (TauCeti.mvPolynomialGrade V k) :=
  hI.integralClosureIdeal

end HomogeneousIntegralClosure

/-! ### 2. Minimal-Generator Betti Positivity via Graded Minimal Resolutions -/

section MinimalGeneratorBetti

universe u

private lemma coeff_zero_of_mem_idealOfVars {V k : Type*} [CommRing k]
    {f : MvPolynomial V k} (hf : f ∈ TauCeti.idealOfVars V k) : f.coeff 0 = 0 := by
  rw [← MvPolynomial.constantCoeff_eq]
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨v, rfl⟩ := hx; simp
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c _ _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]

private lemma mem_idealOfVars_of_coeff_zero {V k : Type*} [CommRing k]
    {f : MvPolynomial V k} (hf0 : f.coeff 0 = 0) : f ∈ TauCeti.idealOfVars V k := by
  classical
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun d hd ↦ ?_
  have hd_ne : d ≠ 0 := fun h0 ↦ MvPolynomial.mem_support_iff.mp hd (h0 ▸ hf0)
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hd_ne
  have hv1 : Finsupp.single v 1 ≤ d := Finsupp.single_le_iff.mpr
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))
  have hfac : MvPolynomial.monomial d (f.coeff d) =
      MvPolynomial.monomial (d - Finsupp.single v 1) (f.coeff d) * MvPolynomial.X v := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hv1]
  rw [hfac]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

private lemma mem_idealOfVars_of_mem_mvPolynomialGrade_pos {V k : Type*} [CommRing k]
    {p : ℤ} (hp : 0 < p) {c : MvPolynomial V k} (hc : c ∈ TauCeti.mvPolynomialGrade V k p) :
    c ∈ TauCeti.idealOfVars V k := by
  classical
  lift p to ℕ using hp.le
  rw [TauCeti.mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hc
  refine mem_idealOfVars_of_coeff_zero (by_contra fun h0 ↦ ?_)
  have hdeg := hc h0
  rw [map_zero] at hdeg
  omega

private lemma mul_graded_decompose_apply {V k : Type*} [CommRing k]
    {a b : MvPolynomial V k} {p q d : ℤ} (ha : a ∈ TauCeti.mvPolynomialGrade V k p)
    (hb : b ∈ TauCeti.mvPolynomialGrade V k q) :
    (DirectSum.decompose (TauCeti.mvPolynomialGrade V k) (a * b) d : MvPolynomial V k) =
      if p + q = d then a * b else 0 := by
  have hab : a * b ∈ TauCeti.mvPolynomialGrade V k (p + q) := SetLike.mul_mem_graded ha hb
  split_ifs with h
  · subst h
    exact DirectSum.decompose_of_mem_same (TauCeti.mvPolynomialGrade V k) hab
  · exact DirectSum.decompose_of_mem_ne (TauCeti.mvPolynomialGrade V k) hab h

/-- **Graded Nakayama minimal-generator Betti positivity**: for any homogeneous ideal `I` in
`MvPolynomial V k` (`[Field k]`, `[Finite V]`) and homogeneous element `f ∈ I` of degree `d` not
lying in `idealOfVars V k * I`, the zeroth graded Betti number `polyBetti (ofIdealObj V k I hI) 0 d`
is nonzero. -/
theorem polyBetti_ofIdealObj_zero_ne_zero_of_notMem_mul {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {d : ℤ} {f : MvPolynomial V k} (hfI : f ∈ I) (hfd : f ∈ TauCeti.mvPolynomialGrade V k d)
    (hf_not : f ∉ TauCeti.idealOfVars V k * I) :
    TauCeti.polyBetti (TauCeti.ofIdealObj V k I hI) 0 d ≠ 0 := by
  classical
  intro hzero
  -- Step 1: Choose a minimal graded free resolution of `I` and lift `f` to `F₀`.
  let M := TauCeti.ofIdealObj V k I hI
  let _ : Module.Finite (MvPolynomial V k) M := inferInstanceAs (Module.Finite (MvPolynomial V k) I)
  obtain ⟨J, hJfin, deg, r, hr, hiso⟩ := TauCeti.exists_minimal_free_resolution M
  let e₀ := (hiso 0).some
  have hsurj_e : Function.Surjective e₀.inv.hom :=
    ((TauCeti.GradedModuleCat.isIso_iff_bijective e₀.inv).mp inferInstance).2
  let φ : TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) (deg 0) ⟶ M :=
    e₀.inv ≫ r.augmentation
  have hsurj : Function.Surjective φ.hom :=
    r.surjective_π.comp hsurj_e
  obtain ⟨y, hy⟩ := hsurj ⟨f, hfI⟩
  have hy_sum : y = ∑ j : J 0, y j • TauCeti.GradedModuleCat.freeGenerator j := by
    clear hy
    induction y using DirectSum.induction_on with
    | zero => simp only [DirectSum.zero_apply, zero_smul, Finset.sum_const_zero]
    | add u v hu hv =>
        conv_lhs => rw [hu, hv]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [DirectSum.add_apply, add_smul]
    | of i a =>
        symm; rw [Finset.sum_eq_single i]
        · rw [DirectSum.of_eq_same, TauCeti.GradedModuleCat.freeGenerator_eq_lof, ← map_smul,
            smul_eq_mul, mul_one, DirectSum.lof_eq_of]
        · intro j _ hne
          rw [DirectSum.of_eq_of_ne (β := fun _ ↦ MvPolynomial V k) i j a hne, zero_smul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
  have hf_eq : f = ∑ j : J 0, y j * (φ.hom (TauCeti.GradedModuleCat.freeGenerator j)).val := by
    have h1 := congrArg Subtype.val hy
    rw [hy_sum, map_sum] at h1
    change ((∑ j : J 0, φ.hom (y j • TauCeti.GradedModuleCat.freeGenerator j) : I) :
      MvPolynomial V k) = f at h1
    rw [Submodule.coe_sum] at h1
    simp only [LinearMap.map_smul] at h1
    exact h1.symm
  -- Step 2: Project `f = ∑ y j * g j` to degree `d`, noting `deg 0 j ≠ d` since `β_{0, d} = 0`.
  have hcard0 : (Finset.univ.filter fun j : J 0 ↦ deg 0 j = d).card = 0 := by
    rwa [← TauCeti.polyBetti_eq_card_of_minimal_free hr e₀ d]
  have hne_d : ∀ j : J 0, deg 0 j ≠ d := fun j hjd ↦ by
    have hmem : j ∈ Finset.univ.filter fun j : J 0 ↦ deg 0 j = d :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjd⟩
    have hpos : 0 < (Finset.univ.filter fun j : J 0 ↦ deg 0 j = d).card :=
      Finset.card_pos.mpr ⟨j, hmem⟩
    omega
  have hg_mem : ∀ j : J 0,
      (φ.hom (TauCeti.GradedModuleCat.freeGenerator j)).val ∈
        TauCeti.mvPolynomialGrade V k (deg 0 j) := fun j ↦
    (TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff hI).mp
      (TauCeti.GradedModuleCat.map_mem φ
        (TauCeti.GradedModuleCat.freeGenerator_mem_free_piece j))
  have hdec_f : (DirectSum.decompose (TauCeti.mvPolynomialGrade V k) f d : MvPolynomial V k) = f :=
    DirectSum.decompose_of_mem_same (TauCeti.mvPolynomialGrade V k) hfd
  have hdec_sum : f = ∑ j : J 0,
      (DirectSum.decompose (TauCeti.mvPolynomialGrade V k) (y j) (d - deg 0 j) :
        MvPolynomial V k) *
        (φ.hom (TauCeti.GradedModuleCat.freeGenerator j)).val := by
    conv_lhs =>
      rw [← hdec_f, hf_eq, ← DirectSum.decomposeAddEquiv_apply, map_sum, DirectSum.sum_apply,
        Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hyj_sum := DirectSum.sum_support_decompose (TauCeti.mvPolynomialGrade V k) (y j)
    conv_lhs =>
      rw [← hyj_sum, Finset.sum_mul, ← DirectSum.decomposeAddEquiv_apply, map_sum,
        DirectSum.sum_apply, Submodule.coe_sum]
    simp only [DirectSum.decomposeAddEquiv_apply]
    by_cases hsup : d - deg 0 j ∈
        (DirectSum.decompose (TauCeti.mvPolynomialGrade V k) (y j)).support
    · rw [Finset.sum_eq_single (d - deg 0 j)]
      · rw [mul_graded_decompose_apply (SetLike.coe_mem _) (hg_mem j),
          ite_eq_left (sub_add_cancel d (deg 0 j))]
      · intro p _ hpne
        rw [mul_graded_decompose_apply (SetLike.coe_mem _) (hg_mem j),
          ite_eq_right fun heq ↦ hpne (eq_sub_of_add_eq heq)]
      · intro hnot; exact absurd hsup hnot
    · have hyj0 : (DirectSum.decompose (TauCeti.mvPolynomialGrade V k) (y j) (d - deg 0 j) :
          MvPolynomial V k) = 0 := by
        rw [DFinsupp.notMem_support_iff.mp hsup, ZeroMemClass.coe_zero]
      rw [hyj0, zero_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [mul_graded_decompose_apply (SetLike.coe_mem _) (hg_mem j), ite_eq_right fun heq ↦ ?_]
      exact hsup (eq_sub_of_add_eq heq ▸ hp)
  -- Step 3: Conclude every coefficient lies in `idealOfVars V k`, contradicting `hf_not`.
  refine hf_not (hdec_sum ▸ Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_mul ?_
    (φ.hom (TauCeti.GradedModuleCat.freeGenerator j)).property)
  set c := (DirectSum.decompose (TauCeti.mvPolynomialGrade V k) (y j) (d - deg 0 j) :
    MvPolynomial V k)
  have hc_mem : c ∈ TauCeti.mvPolynomialGrade V k (d - deg 0 j) := SetLike.coe_mem _
  rcases lt_trichotomy 0 (d - deg 0 j) with hpos | _ | hneg
  · exact mem_idealOfVars_of_mem_mvPolynomialGrade_pos hpos hc_mem
  · exact False.elim (hne_d j (by omega))
  · rw [TauCeti.mvPolynomialGrade_of_neg V k hneg, Submodule.mem_bot] at hc_mem
    rw [hc_mem]; exact zero_mem _

/-- **Minimal-generator regularity lower bound**: if `f ∈ I` is homogeneous of degree `d` and
`f ∉ idealOfVars V k * I`, then `(d : WithBot ℤ) ≤ polyReg (ofIdealObj V k I hI)`. -/
theorem le_polyReg_ofIdealObj_of_notMem_mul {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {d : ℤ} {f : MvPolynomial V k} (hfI : f ∈ I) (hfd : f ∈ TauCeti.mvPolynomialGrade V k d)
    (hf_not : f ∉ TauCeti.idealOfVars V k * I) :
    (d : WithBot ℤ) ≤ TauCeti.polyReg (TauCeti.ofIdealObj V k I hI) := by
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.ofIdealObj V k I hI) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) I)
  simpa using TauCeti.le_polyReg_of_polyBetti_ne_zero
    (polyBetti_ofIdealObj_zero_ne_zero_of_notMem_mul hI hfI hfd hf_not)

end MinimalGeneratorBetti

/-! ### 3. The Küronya–Pintye Regularity Property and Conjecture -/

section KuronyaPintye

universe u

/-- An ideal `I` of `MvPolynomial V k` (`[Field k]`, `[Finite V]`) satisfies the **Küronya–Pintye
regularity property** if whenever `I` is homogeneous for `TauCeti.mvPolynomialGrade V k`,
`polyReg (I.integralClosureIdeal) ≤ polyReg I`. -/
@[expose] def HasKuronyaPintyeProperty {V k : Type u} [Field k] [Finite V]
    (I : Ideal (MvPolynomial V k)) : Prop :=
  ∀ (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)),
    TauCeti.polyReg (TauCeti.ofIdealObj V k I.integralClosureIdeal
      (isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI)) ≤
      TauCeti.polyReg (TauCeti.ofIdealObj V k I hI)

/-- Definitional unfolding of `Ideal.HasKuronyaPintyeProperty`. -/
lemma hasKuronyaPintyeProperty_def {V k : Type u} [Field k] [Finite V]
    (I : Ideal (MvPolynomial V k)) :
    HasKuronyaPintyeProperty I =
      ∀ (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)),
        TauCeti.polyReg (TauCeti.ofIdealObj V k I.integralClosureIdeal
          (isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI)) ≤
          TauCeti.polyReg (TauCeti.ofIdealObj V k I hI) := (rfl)

/-- Unfolding characterization of `Ideal.HasKuronyaPintyeProperty`. -/
@[simp] lemma hasKuronyaPintyeProperty_iff {V k : Type u} [Field k] [Finite V]
    (I : Ideal (MvPolynomial V k)) :
    HasKuronyaPintyeProperty I ↔
      ∀ (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)),
        TauCeti.polyReg (TauCeti.ofIdealObj V k I.integralClosureIdeal
          (isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI)) ≤
          TauCeti.polyReg (TauCeti.ofIdealObj V k I hI) := Iff.rfl

/-- **Fixed-dimension Küronya–Pintye conjecture** (Küronya–Pintye 2013): for every field `k`
and variable alphabet `V` of cardinality `n`, every homogeneous ideal `I` of `MvPolynomial V k`
satisfies `polyReg (I.integralClosureIdeal) ≤ polyReg I`. (Known unconditionally for `n ≤ 3` and
falsified in general at `n = 4` by counterexamples due to Nitsche–Malm and McCullough.) -/
@[expose] def KuronyaPintyeConjecture (n : ℕ) : Prop :=
  ∀ {V k : Type u} [Fintype V] [Field k], Fintype.card V = n →
    ∀ (I : Ideal (MvPolynomial V k)), HasKuronyaPintyeProperty I

/-- Definitional unfolding of `Ideal.KuronyaPintyeConjecture`. -/
lemma kuronyaPintyeConjecture_def (n : ℕ) :
    KuronyaPintyeConjecture.{u} n =
      (∀ {V k : Type u} [Fintype V] [Field k], Fintype.card V = n →
        ∀ (I : Ideal (MvPolynomial V k)), HasKuronyaPintyeProperty I) := (rfl)

/-- Unfolding characterization of `Ideal.KuronyaPintyeConjecture`. -/
@[simp] lemma kuronyaPintyeConjecture_iff (n : ℕ) :
    KuronyaPintyeConjecture.{u} n ↔
      ∀ {V k : Type u} [Fintype V] [Field k], Fintype.card V = n →
        ∀ (I : Ideal (MvPolynomial V k)), HasKuronyaPintyeProperty I := Iff.rfl

/-- **Global Küronya–Pintye conjecture**: every homogeneous ideal of `MvPolynomial V k`
(`[Field k]`, `[Finite V]`) satisfies `polyReg (I.integralClosureIdeal) ≤ polyReg I`. -/
@[expose] def GlobalKuronyaPintyeConjecture : Prop :=
  ∀ {V k : Type u} [Finite V] [Field k] (I : Ideal (MvPolynomial V k)),
    HasKuronyaPintyeProperty I

/-- Definitional unfolding of `Ideal.GlobalKuronyaPintyeConjecture`. -/
lemma globalKuronyaPintyeConjecture_def :
    GlobalKuronyaPintyeConjecture.{u} =
      (∀ {V k : Type u} [Finite V] [Field k] (I : Ideal (MvPolynomial V k)),
        HasKuronyaPintyeProperty I) := (rfl)

/-- Unfolding characterization of `Ideal.GlobalKuronyaPintyeConjecture`. -/
@[simp] lemma globalKuronyaPintyeConjecture_iff :
    GlobalKuronyaPintyeConjecture.{u} ↔
      ∀ {V k : Type u} [Finite V] [Field k] (I : Ideal (MvPolynomial V k)),
        HasKuronyaPintyeProperty I := Iff.rfl

/-- The global Küronya–Pintye conjecture holds if and only if `KuronyaPintyeConjecture.{u} n` holds
for all `n : ℕ`. -/
theorem globalKuronyaPintyeConjecture_iff_forall :
    GlobalKuronyaPintyeConjecture.{u} ↔ ∀ n : ℕ, KuronyaPintyeConjecture.{u} n := by
  refine ⟨fun h n {V k} _ _ _ I ↦ h I, fun h {V k} _ _ I ↦ ?_⟩
  let _ := Fintype.ofFinite V
  exact h (Fintype.card V) rfl I

private noncomputable def ofIdealObjEqIso {V k : Type u} [Field k]
    {I J : Ideal (MvPolynomial V k)} (h : I = J)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.ofIdealObj V k I hI ≅ TauCeti.ofIdealObj V k J hJ :=
  TauCeti.GradedModuleCat.isoMk (LinearEquiv.ofEq I J h) fun _ _ ↦ by
    rw [TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff,
      TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff]
    rfl

private noncomputable def quotientIdealObjEqIso {V k : Type u} [Field k]
    {I J : Ideal (MvPolynomial V k)} (h : I = J)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.quotientIdealObj V k I hI ≅ TauCeti.quotientIdealObj V k J hJ :=
  TauCeti.GradedModuleCat.isoMk (Submodule.quotEquivOfEq I J h) fun _ y ↦ by
    induction y using Submodule.Quotient.induction_on with | H a =>
      simp only [Submodule.quotEquivOfEq_mk, TauCeti.mem_quotientIdealGrading_piece_iff]
      subst h; rfl

private lemma polyReg_ofIdealObj_congr {V k : Type u} [Field k] [Finite V]
    {I J : Ideal (MvPolynomial V k)} (h : I = J)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I hI) =
      TauCeti.polyReg (TauCeti.ofIdealObj V k J hJ) := by
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.ofIdealObj V k I hI) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) I)
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.ofIdealObj V k J hJ) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) J)
  exact TauCeti.polyReg_of_iso (ofIdealObjEqIso h hI hJ)

private lemma polyReg_quotientIdealObj_congr {V k : Type u} [Field k] [Finite V]
    {I J : Ideal (MvPolynomial V k)} (h : I = J)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI) =
      TauCeti.polyReg (TauCeti.quotientIdealObj V k J hJ) := by
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.quotientIdealObj V k I hI) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ I))
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.quotientIdealObj V k J hJ) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ J))
  exact TauCeti.polyReg_of_iso (quotientIdealObjEqIso h hI hJ)

/-- The zero ideal `⊥ : Ideal (MvPolynomial V k)` satisfies `HasKuronyaPintyeProperty`. -/
theorem hasKuronyaPintyeProperty_bot {V k : Type u} [Field k] [Finite V] :
    HasKuronyaPintyeProperty (⊥ : Ideal (MvPolynomial V k)) := fun hI ↦
  (polyReg_ofIdealObj_congr integralClosureIdeal_bot_of_isReduced _ hI).le

/-- The unit ideal `⊤ : Ideal (MvPolynomial V k)` satisfies `HasKuronyaPintyeProperty`. -/
theorem hasKuronyaPintyeProperty_top {V k : Type u} [Field k] [Finite V] :
    HasKuronyaPintyeProperty (⊤ : Ideal (MvPolynomial V k)) := fun hI ↦
  (polyReg_ofIdealObj_congr integralClosureIdeal_top _ hI).le

/-- Every integrally closed homogeneous ideal satisfies `HasKuronyaPintyeProperty` (with
equality). -/
theorem hasKuronyaPintyeProperty_of_isIntegrallyClosedIdeal {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hIC : I.IsIntegrallyClosedIdeal) :
    HasKuronyaPintyeProperty I := fun hI ↦
  (polyReg_ofIdealObj_congr hIC.integralClosureIdeal_eq _ hI).le

private theorem integralClosureIdeal_ne_top_of_ne_top {R : Type*} [CommRing R] {I : Ideal R}
    (hne : I ≠ ⊤) : I.integralClosureIdeal ≠ ⊤ := fun htop ↦
  hne <| (Ideal.eq_top_iff_one I).mpr <| by
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp
      (integralClosureIdeal_le_radical I (htop ▸ Submodule.mem_top))
    rwa [one_pow] at hn

private theorem integralClosureIdeal_ne_bot_of_ne_bot {R : Type*} [CommRing R] {I : Ideal R}
    (hne : I ≠ ⊥) : I.integralClosureIdeal ≠ ⊥ := fun hbot ↦
  hne (le_bot_iff.mp (hbot ▸ le_integralClosureIdeal I))

/-- Equivalence between `HasKuronyaPintyeProperty I` and the quotient regularity inequality
`polyReg (MvPolynomial V k ⧸ I.integralClosureIdeal) ≤ polyReg (MvPolynomial V k ⧸ I)`. -/
theorem hasKuronyaPintyeProperty_iff_quotient {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    HasKuronyaPintyeProperty I ↔
      TauCeti.polyReg (TauCeti.quotientIdealObj V k I.integralClosureIdeal
        (isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI)) ≤
        TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI) := by
  have hIC_hom := isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI
  by_cases hbot : I = ⊥
  · subst hbot
    rw [polyReg_quotientIdealObj_congr integralClosureIdeal_bot_of_isReduced _ hI]
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ hasKuronyaPintyeProperty_bot⟩
  · by_cases htop : I = ⊤
    · subst htop
      rw [polyReg_quotientIdealObj_congr integralClosureIdeal_top _ hI]
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ hasKuronyaPintyeProperty_top⟩
    · have hIC_bot : I.integralClosureIdeal ≠ ⊥ := integralClosureIdeal_ne_bot_of_ne_bot hbot
      have hIC_top : I.integralClosureIdeal ≠ ⊤ := integralClosureIdeal_ne_top_of_ne_top htop
      have hregI := TauCeti.polyReg_quotientIdealObj_add_one hI hbot htop
      have hregIC := TauCeti.polyReg_quotientIdealObj_add_one hIC_hom hIC_bot hIC_top
      refine ⟨fun h ↦ ?_, fun h _ ↦ ?_⟩
      · have hle := h hI
        rw [← hregIC, ← hregI] at hle
        cases ha : TauCeti.polyReg
            (TauCeti.quotientIdealObj V k I.integralClosureIdeal hIC_hom) with
        | bot => exact bot_le
        | coe a =>
            cases hb : TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI) with
            | bot =>
                rw [ha, hb, WithBot.bot_add, ← WithBot.coe_one, ← WithBot.coe_add] at hle
                exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe (a + 1)))
            | coe b =>
                rw [ha, hb, ← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_add,
                  WithBot.coe_le_coe] at hle
                exact WithBot.coe_le_coe.mpr (by omega)
      · rw [← hregIC, ← hregI]
        cases ha : TauCeti.polyReg
            (TauCeti.quotientIdealObj V k I.integralClosureIdeal hIC_hom) with
        | bot => exact bot_le
        | coe a =>
            cases hb : TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI) with
            | bot =>
                rw [ha, hb] at h
                exact absurd h (not_le_of_gt (WithBot.bot_lt_coe a))
            | coe b =>
                rw [ha, hb, WithBot.coe_le_coe] at h
                rw [← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
                omega

/-- If `I` is homogeneous and `polyReg (MvPolynomial V k ⧸ I.integralClosureIdeal) ≤
polyReg (MvPolynomial V k ⧸ I)`, then `I` satisfies `HasKuronyaPintyeProperty`. -/
theorem hasKuronyaPintyeProperty_of_quotient_le {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (h : TauCeti.polyReg (TauCeti.quotientIdealObj V k I.integralClosureIdeal
      (isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI)) ≤
      TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI)) :
    HasKuronyaPintyeProperty I :=
  (hasKuronyaPintyeProperty_iff_quotient hI).mpr h

/-- The Küronya–Pintye conjecture holds unconditionally in `0` variables: over any field `k`,
every ideal of `MvPolynomial V k` (`Fintype.card V = 0`) is integrally closed. -/
theorem kuronyaPintyeConjecture_zero : KuronyaPintyeConjecture.{u} 0 := by
  intro V k _ _ hcard I
  have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
  let e : MvPolynomial V k ≃+* k := (MvPolynomial.isEmptyAlgEquiv k V).toRingEquiv
  have hIC_map : (I.map (e : MvPolynomial V k →+* k)).IsIntegrallyClosedIdeal :=
    isIntegrallyClosedIdeal_of_isPrincipalIdealRing _
  exact hasKuronyaPintyeProperty_of_isIntegrallyClosedIdeal
    ((isIntegrallyClosedIdeal_map_iff e I).mp hIC_map)

/-- The Küronya–Pintye conjecture holds unconditionally in `1` variable: over any field `k`, every
ideal of `MvPolynomial V k` (`Fintype.card V = 1`) is integrally closed since `k[X]` is a
principal ideal domain. -/
theorem kuronyaPintyeConjecture_one : KuronyaPintyeConjecture.{u} 1 := by
  intro V k _ _ hcard I
  obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp hcard
  let _ : Unique V := ⟨⟨v₀⟩, hv₀⟩
  let e : MvPolynomial V k ≃+* k[X] := (MvPolynomial.uniqueAlgEquiv k V).toRingEquiv
  have hIC_map : (I.map (e : MvPolynomial V k →+* k[X])).IsIntegrallyClosedIdeal :=
    isIntegrallyClosedIdeal_of_isPrincipalIdealRing _
  exact hasKuronyaPintyeProperty_of_isIntegrallyClosedIdeal
    ((isIntegrallyClosedIdeal_map_iff e I).mp hIC_map)

end KuronyaPintye

/-! ### 4. Concrete Non-Integrally-Closed Witness in `MvPolynomial (Fin 2) ℚ` -/

section Witness

/-- Homogeneity of `Ideal.monomialSquareIdeal = (X₀², X₁²)` in `MvPolynomial (Fin 2) ℚ`. -/
theorem isHomogeneous_monomialSquareIdeal :
    monomialSquareIdeal.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 2) ℚ) := by
  rw [monomialSquareIdeal_def]
  refine Ideal.homogeneous_span _ _ ?_
  rintro f (rfl | rfl)
  · exact ⟨2, SetLike.pow_mem_graded 2 (TauCeti.X_mem_mvPolynomialGrade_one (Fin 2) ℚ 0)⟩
  · exact ⟨2, SetLike.pow_mem_graded 2 (TauCeti.X_mem_mvPolynomialGrade_one (Fin 2) ℚ 1)⟩

private lemma isWeaklyRegular_finTwo_seq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) ℚ)
      (List.ofFn ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ a, MvPolynomial.X 1 ^ b]) := by
  let x0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
  have ha_hom : x0 ^ a ∈ TauCeti.mvPolynomialGrade (Fin 2) ℚ (a : ℤ) := by
    simpa [x0] using SetLike.pow_mem_graded a (TauCeti.X_mem_mvPolynomialGrade_one (Fin 2) ℚ 0)
  have hb_hom : x1 ^ b ∈ TauCeti.mvPolynomialGrade (Fin 2) ℚ (b : ℤ) := by
    simpa [x1] using SetLike.pow_mem_graded b (TauCeti.X_mem_mvPolynomialGrade_one (Fin 2) ℚ 1)
  have hX := MvPolynomial.isWeaklyRegular_map_X (R := ℚ) [(0 : Fin 2), 1] (by decide)
  rw [List.map_cons, List.map_singleton, RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hX
  have h1_x0 : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) ℚ) [x1 ^ b, x0] := by
    refine TauCeti.isWeaklyRegular_of_perm_mvPolynomialGrade (rs := [x0, x1 ^ b]) ?_
      (List.Perm.swap _ _ []) fun f hf ↦ ?_
    · rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
        RingTheory.Sequence.isWeaklyRegular_singleton_iff]
      exact ⟨hX.1, hX.2.pow b⟩
    · rcases List.mem_cons.mp hf with rfl | hf'
      · exact ⟨1, le_rfl, TauCeti.X_mem_mvPolynomialGrade_one (Fin 2) ℚ 0⟩
      · rcases List.mem_singleton.mp hf' with rfl
        exact ⟨b, hb, hb_hom⟩
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff] at h1_x0
  have hX1 := MvPolynomial.isWeaklyRegular_map_X (R := ℚ) [(1 : Fin 2)] (by decide)
  rw [List.map_singleton, RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hX1
  have hswap : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) ℚ) [x1 ^ b, x0 ^ a] := by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hX1.pow b, h1_x0.2.pow a⟩
  have hofFn :
      List.ofFn ![MvPolynomial.X (0 : Fin 2) ^ a, MvPolynomial.X (1 : Fin 2) ^ b] =
        [x0 ^ a, x1 ^ b] := by simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, x0, x1]
  rw [hofFn]
  refine TauCeti.isWeaklyRegular_of_perm_mvPolynomialGrade hswap (List.Perm.swap _ _ [])
    fun f hf ↦ ?_
  rcases List.mem_cons.mp hf with rfl | hf'
  · exact ⟨b, hb, hb_hom⟩
  · rcases List.mem_singleton.mp hf' with rfl
    exact ⟨a, ha, ha_hom⟩

private lemma polyReg_quotientIdealObj_finTwo_pow_of_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {J : Ideal (MvPolynomial (Fin 2) ℚ)}
    (hJ_eq : J = Ideal.span {MvPolynomial.X (0 : Fin 2) ^ a, MvPolynomial.X 1 ^ b})
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 2) ℚ)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 2) ℚ J hJ) =
      (((a : ℤ) + b - 2 : ℤ) : WithBot ℤ) := by
  let u : Fin 2 → MvPolynomial (Fin 2) ℚ := ![MvPolynomial.X 0 ^ a, MvPolynomial.X 1 ^ b]
  let d : Fin 2 → ℕ := ![a, b]
  have hd : ∀ i : Fin 2, 1 ≤ d i := fun i ↦ by fin_cases i <;> [exact ha; exact hb]
  have hu_hom : ∀ i : Fin 2, u i ∈ TauCeti.mvPolynomialGrade (Fin 2) ℚ (d i) := fun i ↦ by
    fin_cases i
    · simpa [u, d] using SetLike.pow_mem_graded a
        (TauCeti.X_mem_mvPolynomialGrade_one (Fin 2) ℚ 0)
    · simpa [u, d] using SetLike.pow_mem_graded b
        (TauCeti.X_mem_mvPolynomialGrade_one (Fin 2) ℚ 1)
  have hu_span : J = Ideal.span (Set.range u) := by
    rw [hJ_eq]
    congr 1; ext f
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩),
      fun ⟨i, hi⟩ ↦ by fin_cases i <;> [left; right] <;> exact hi.symm⟩
  have hJ' : (Ideal.span (Set.range u)).IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 2) ℚ) :=
    hu_span ▸ hJ
  rw [polyReg_quotientIdealObj_congr hu_span hJ hJ',
    TauCeti.polyReg_quotientIdealObj_of_isWeaklyRegular hd hu_hom (isWeaklyRegular_finTwo_seq ha hb)
      hJ']
  congr 1

private lemma X_sq_eq_monomial (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) ^ 2 =
      MvPolynomial.monomial (Finsupp.single i 2) 1 := by
  rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]

private lemma coeff_eq_zero_of_mem_monomialQuadIdeal {p : MvPolynomial (Fin 2) ℚ}
    (hp : p ∈ monomialQuadIdeal) {α : Fin 2 →₀ ℕ} (hα : α.degree < 2) :
    p.coeff α = 0 := by
  rw [monomialQuadIdeal_def] at hp
  induction hp using Submodule.span_induction generalizing α with
  | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · rw [X_sq_eq_monomial 0, MvPolynomial.coeff_monomial, ite_eq_right]
        rintro rfl
        simp [Finsupp.degree_single] at hα
      · have h01 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) =
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [h01, MvPolynomial.coeff_monomial, ite_eq_right]
        rintro rfl
        simp [Finsupp.degree_eq_sum] at hα
      · rw [X_sq_eq_monomial 1, MvPolynomial.coeff_monomial, ite_eq_right]
        rintro rfl
        simp [Finsupp.degree_single] at hα
  | zero => simp
  | add _ _ _ _ ha hb =>
      rw [← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply,
        MvPolynomial.lcoeff_apply, ha hα, hb hα, add_zero]
  | smul c _ _ hp =>
      rw [smul_eq_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hdeg := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.mp hab)
      rw [map_add] at hdeg
      rw [hp (by omega), mul_zero]

private lemma coeff_eq_zero_of_mem_idealOfVars_mul_monomialQuadIdeal {q : MvPolynomial (Fin 2) ℚ}
    (hq : q ∈ TauCeti.idealOfVars (Fin 2) ℚ * monomialQuadIdeal) {α : Fin 2 →₀ ℕ}
    (hα : α.degree < 3) : q.coeff α = 0 := by
  have main : ∀ α : Fin 2 →₀ ℕ, α.degree < 3 → q.coeff α = 0 := by
    refine Submodule.mul_induction_on hq ?_ ?_
    · intro r hr s hs α hα
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hdeg := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.mp hab)
      rw [map_add] at hdeg
      by_cases h1 : ab.1 = 0
      · rw [h1, coeff_zero_of_mem_idealOfVars hr, zero_mul]
      · have h1_pos : 0 < ab.1.degree := Nat.pos_of_ne_zero fun hz ↦ h1 <| by
          ext i
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp
            (Finsupp.degree_eq_sum (f := ab.1) ▸ hz) i (Finset.mem_univ i)
        rw [coeff_eq_zero_of_mem_monomialQuadIdeal hs (by omega), mul_zero]
    · intro a b ha hb α hα
      rw [← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply,
        MvPolynomial.lcoeff_apply, ha α hα, hb α hα, add_zero]
  exact main α hα

private lemma monomialQuadIdeal_colon_X0 :
    monomialQuadIdeal.colon ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ)) =
      Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1} := by
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
    have hc10 := coeff_eq_zero_of_mem_monomialQuadIdeal hf (α := Finsupp.single 0 1)
      (by simp [Finsupp.degree_single])
    have hf0 : f.coeff 0 = 0 := by
      rwa [MvPolynomial.coeff_mul_X', ite_eq_left (by simp), tsub_self] at hc10
    have hmem_vars : f ∈ TauCeti.idealOfVars (Fin 2) ℚ := mem_idealOfVars_of_coeff_zero hf0
    have hm_eq : TauCeti.idealOfVars (Fin 2) ℚ =
        Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1} := by
      change Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℚ)) = _
      congr 1; ext p; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [left; right] <;> exact hi.symm,
        fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩)⟩
    exact hm_eq ▸ hmem_vars
  · rw [Ideal.span_le]
    rintro f (rfl | rfl) <;>
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, monomialQuadIdeal_def]
    · rw [← sq]; exact Ideal.subset_span (by simp)
    · rw [mul_comm]; exact Ideal.subset_span (by simp)

private lemma monomialQuadIdeal_sup_span_X0 :
    monomialQuadIdeal ⊔ Ideal.span {MvPolynomial.X (0 : Fin 2)} =
      Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1 ^ 2} := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rw [monomialQuadIdeal_def, Ideal.span_le]
    rintro f (rfl | rfl | rfl)
    · have hsq : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 =
          MvPolynomial.X 0 * MvPolynomial.X 0 := sq _
      rw [hsq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))
    · exact Ideal.subset_span (Or.inr rfl)
  · rw [Ideal.span_le]; rintro _ rfl; exact Ideal.subset_span (Or.inl rfl)
  · rw [Ideal.span_le]; rintro f (rfl | rfl)
    · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    · rw [monomialQuadIdeal_def]
      exact Ideal.mem_sup_left (Ideal.subset_span (Or.inr (Or.inr rfl)))

/-- Sharpness witness on `MvPolynomial (Fin 2) ℚ`: `I = (X₀², X₁²)` is not integrally closed
(`I < Ī = (X₀², X₀ X₁, X₁²)`), yet satisfies `HasKuronyaPintyeProperty` strictly with
`polyReg (Ī) = 2 < 3 = polyReg (I)`. -/
theorem hasKuronyaPintyeProperty_monomialSquareIdeal :
    ¬ monomialSquareIdeal.IsIntegrallyClosedIdeal ∧
      HasKuronyaPintyeProperty monomialSquareIdeal ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 2) ℚ monomialSquareIdeal.integralClosureIdeal
        (isHomogeneous_integralClosureIdeal_mvPolynomialGrade
          isHomogeneous_monomialSquareIdeal)) = 2 ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 2) ℚ monomialSquareIdeal
        isHomogeneous_monomialSquareIdeal) = 3 := by
  -- Step 1: Compute `polyReg I = 3` from the homogeneous regular sequence `(X₀², X₁²)`.
  have hsq_bot : monomialSquareIdeal ≠ ⊥ := fun h ↦ by
    have hmem : MvPolynomial.X (0 : Fin 2) ^ 2 ∈ (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) :=
      h ▸ (monomialSquareIdeal_def ▸ Ideal.subset_span (by simp))
    rw [Ideal.mem_bot] at hmem
    exact pow_ne_zero 2 (MvPolynomial.X_ne_zero (0 : Fin 2)) hmem
  have hsq_top : monomialSquareIdeal ≠ ⊤ := fun h ↦ by
    have hmem : (1 : MvPolynomial (Fin 2) ℚ) ∈ monomialSquareIdeal := h ▸ Submodule.mem_top
    rw [monomialSquareIdeal_def, Ideal.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    have hcc := congrArg MvPolynomial.constantCoeff hab
    simp at hcc
  have hreg_q_sq : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 2) ℚ monomialSquareIdeal
      isHomogeneous_monomialSquareIdeal) = 2 := by
    rw [polyReg_quotientIdealObj_finTwo_pow_of_eq (by decide) (by decide) monomialSquareIdeal_def
      isHomogeneous_monomialSquareIdeal]
    rfl
  have hreg_sq : TauCeti.polyReg
      (TauCeti.ofIdealObj (Fin 2) ℚ monomialSquareIdeal isHomogeneous_monomialSquareIdeal) = 3 := by
    let _ : Module.Finite (MvPolynomial (Fin 2) ℚ)
        (TauCeti.quotientIdealObj (Fin 2) ℚ monomialSquareIdeal
          isHomogeneous_monomialSquareIdeal) :=
      inferInstanceAs (Module.Finite (MvPolynomial (Fin 2) ℚ)
        (MvPolynomial (Fin 2) ℚ ⧸ monomialSquareIdeal))
    rw [← TauCeti.polyReg_quotientIdealObj_add_one isHomogeneous_monomialSquareIdeal
      hsq_bot hsq_top, hreg_q_sq]
    rfl
  -- Step 2: Upper-bound `polyReg (Ī) ≤ 2` via the colon short exact sequence on `X₀`.
  have hIC_eq : monomialSquareIdeal.integralClosureIdeal = monomialQuadIdeal :=
    integralClosureIdeal_monomialSquareIdeal
  have hQ_hom : monomialQuadIdeal.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 2) ℚ) :=
    hIC_eq ▸ isHomogeneous_integralClosureIdeal_mvPolynomialGrade isHomogeneous_monomialSquareIdeal
  have hQ_bot : monomialQuadIdeal ≠ ⊥ := fun h ↦ by
    have hmem : MvPolynomial.X (0 : Fin 2) ^ 2 ∈ (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) :=
      h ▸ (monomialQuadIdeal_def ▸ Ideal.subset_span (by simp))
    rw [Ideal.mem_bot] at hmem
    exact pow_ne_zero 2 (MvPolynomial.X_ne_zero (0 : Fin 2)) hmem
  have hQ_top : monomialQuadIdeal ≠ ⊤ := fun h ↦ by
    have hmem : (1 : MvPolynomial (Fin 2) ℚ) ∈ monomialQuadIdeal := h ▸ Submodule.mem_top
    have h0 := coeff_eq_zero_of_mem_monomialQuadIdeal hmem (α := 0) (by simp)
    simp at h0
  have hq_le : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 2) ℚ monomialQuadIdeal hQ_hom) ≤
      (1 : ℤ) := by
    have hbound := TauCeti.polyReg_quotientIdealObj_le_colon_sup
      (TauCeti.X_mem_mvPolynomialGrade_one (Fin 2) ℚ 0) hQ_hom
    let Jcol := monomialQuadIdeal.colon
      ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ))
    have hcol_hom : Jcol.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 2) ℚ) :=
      hQ_hom.colon_singleton ⟨1, TauCeti.X_mem_mvPolynomialGrade_one (Fin 2) ℚ 0⟩
    let Jsup := monomialQuadIdeal ⊔ Ideal.span {MvPolynomial.X (0 : Fin 2)}
    have hsup_hom : Jsup.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 2) ℚ) :=
      hQ_hom.sup (Ideal.homogeneous_span _ _ (by
        rintro _ rfl; exact ⟨1, TauCeti.X_mem_mvPolynomialGrade_one (Fin 2) ℚ 0⟩))
    have hcol_reg : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 2) ℚ Jcol hcol_hom) = 0 := by
      have hcol_eq : Jcol = Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 1, MvPolynomial.X 1 ^ 1} := by
        simpa [Jcol, pow_one] using monomialQuadIdeal_colon_X0
      rw [polyReg_quotientIdealObj_finTwo_pow_of_eq (by decide) (by decide) hcol_eq hcol_hom]
      rfl
    have hsup_reg : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 2) ℚ Jsup hsup_hom) = 1 := by
      have hsup_eq : Jsup = Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 1, MvPolynomial.X 1 ^ 2} := by
        simpa [Jsup, pow_one] using monomialQuadIdeal_sup_span_X0
      rw [polyReg_quotientIdealObj_finTwo_pow_of_eq (by decide) (by decide) hsup_eq hsup_hom]
      rfl
    change TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 2) ℚ monomialQuadIdeal hQ_hom) ≤
        max (TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 2) ℚ Jcol hcol_hom) + (1 : WithBot ℤ))
          (TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 2) ℚ Jsup hsup_hom)) at hbound
    rw [hcol_reg, hsup_reg] at hbound
    exact hbound.trans (max_le (by decide) le_rfl)
  have hQ_le2 : TauCeti.polyReg (TauCeti.ofIdealObj (Fin 2) ℚ monomialQuadIdeal hQ_hom) ≤
      ((2 : ℤ) : WithBot ℤ) := by
    let _ : Module.Finite (MvPolynomial (Fin 2) ℚ)
        (TauCeti.quotientIdealObj (Fin 2) ℚ monomialQuadIdeal hQ_hom) :=
      inferInstanceAs (Module.Finite (MvPolynomial (Fin 2) ℚ)
        (MvPolynomial (Fin 2) ℚ ⧸ monomialQuadIdeal))
    rw [← TauCeti.polyReg_quotientIdealObj_add_one hQ_hom hQ_bot hQ_top]
    cases hq : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 2) ℚ monomialQuadIdeal hQ_hom) with
    | bot => exact bot_le
    | coe c =>
        rw [hq, WithBot.coe_le_coe] at hq_le
        rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe]
        omega
  -- Step 3: Lower-bound `2 ≤ polyReg (Ī)` using minimal generator `X₀² ∈ Ī \ m Ī`.
  have hQ_ge2 : ((2 : ℤ) : WithBot ℤ) ≤
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 2) ℚ monomialQuadIdeal hQ_hom) := by
    have hx0_sq : MvPolynomial.X (0 : Fin 2) ^ 2 ∈ monomialQuadIdeal := by
      rw [monomialQuadIdeal_def]; exact Ideal.subset_span (by simp)
    have hx0_hom : MvPolynomial.X (0 : Fin 2) ^ 2 ∈ TauCeti.mvPolynomialGrade (Fin 2) ℚ 2 :=
      SetLike.pow_mem_graded 2 (TauCeti.X_mem_mvPolynomialGrade_one (Fin 2) ℚ 0)
    have hx0_not : MvPolynomial.X (0 : Fin 2) ^ 2 ∉
        TauCeti.idealOfVars (Fin 2) ℚ * monomialQuadIdeal := fun hmem ↦ by
      have h3 := coeff_eq_zero_of_mem_idealOfVars_mul_monomialQuadIdeal hmem
        (α := Finsupp.single 0 2) (by simp [Finsupp.degree_single])
      have h1 : (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ).coeff
          (Finsupp.single 0 2) = 1 := by
        rw [X_sq_eq_monomial 0, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      rw [h1] at h3
      exact one_ne_zero h3
    exact le_polyReg_ofIdealObj_of_notMem_mul hQ_hom hx0_sq hx0_hom hx0_not
  -- Step 4: Combine `polyReg (Ī) = 2 < 3 = polyReg (I)`.
  have hQ_eq2 : TauCeti.polyReg (TauCeti.ofIdealObj (Fin 2) ℚ monomialQuadIdeal hQ_hom) = 2 :=
    le_antisymm hQ_le2 hQ_ge2
  have hreg_ic : TauCeti.polyReg
      (TauCeti.ofIdealObj (Fin 2) ℚ monomialSquareIdeal.integralClosureIdeal
        (isHomogeneous_integralClosureIdeal_mvPolynomialGrade
          isHomogeneous_monomialSquareIdeal)) = 2 := by
    rw [polyReg_ofIdealObj_congr hIC_eq _ hQ_hom, hQ_eq2]
  refine ⟨not_isIntegrallyClosedIdeal_monomialSquareIdeal, fun _ ↦ ?_, hreg_ic, hreg_sq⟩
  rw [hreg_ic, hreg_sq]
  decide

end Witness

end Ideal
