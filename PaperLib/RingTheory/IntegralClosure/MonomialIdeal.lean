/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.IntegralClosure.Ideal
public import PaperLib.RingTheory.StanleyReisner.Defs

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import PaperLib.RingTheory.IntegralClosure.Graded
import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

/-!
# Integral Closure of Monomial Ideals

This module establishes the exponent-multiple criterion for monomial membership in the integral
closure of a monomial ideal over an arbitrary nontrivial commutative ring, proves Villarreal's
characterization of the integral closure of a monomial ideal over an arbitrary field `k` and
possibly infinite index type `ι` (Villarreal, *Monomial Algebras*, 2nd ed., 2015,
Proposition 12.1.2), and illustrates the theorem with examples over `ℚ` and a counterexample over
`ZMod 4`.

## Main results

* `MvPolynomial.IsMonomialIdeal.monomial_mem_integralClosureIdeal_iff`: over `[CommRing R]`
  `[Nontrivial R]`, `monomial e 1 ∈ I.integralClosureIdeal` iff `(monomial e 1) ^ n ∈ I ^ n`
  for some `n ≥ 1`.
* `MvPolynomial.IsMonomialIdeal.mem_integralClosureIdeal_iff_field`,
  `MvPolynomial.IsMonomialIdeal.integralClosureIdeal_eq_span_field`,
  `MvPolynomial.IsMonomialIdeal.isMonomialIdeal_integralClosureIdeal_field`: Villarreal's
  characterization [Villarreal 2015, Proposition 12.1.2] that over a field `k` (with arbitrary
  variable type `ι`), the integral closure of a monomial ideal `I` is again a monomial ideal
  spanned by monomials `m` satisfying `m ^ n ∈ I ^ n` for some `n ≥ 1`.
* `MvPolynomial.isMonomialIdeal_span_sq_fin_two`,
  `MvPolynomial.isMonomialIdeal_integralClosureIdeal_span_sq_fin_two`,
  `MvPolynomial.X_zero_mul_X_one_mem_integralClosureIdeal_span_sq`,
  `MvPolynomial.X_zero_add_X_one_notMem_integralClosureIdeal_span_sq`: examples for `(X₀², X₁²)`
  in `MvPolynomial (Fin 2) ℚ`.
* `MvPolynomial.isMonomialIdeal_span_sq_fin_one_zmod_four`,
  `MvPolynomial.two_smul_X_zero_mem_integralClosureIdeal_span_sq_zmod_four`,
  `MvPolynomial.X_zero_notMem_integralClosureIdeal_span_sq_zmod_four`,
  `MvPolynomial.not_isMonomialIdeal_integralClosureIdeal_span_sq_zmod_four`: counterexample in
  `MvPolynomial (Fin 1) (ZMod 4)` showing that `[Field k]` cannot be relaxed to `[CommRing R]`.

## References

* R. H. Villarreal, *Monomial Algebras*, 2nd ed., Chapman and Hall/CRC, 2015,
  `doi:10.1201/b18224`, Proposition 12.1.2.
* J. Herzog and T. Hibi, *Monomial Ideals*, Springer, 2010,
  `doi:10.1007/978-0-85729-106-6`.
* C. Huneke and I. Swanson, *Integral Closure of Ideals, Rings, and Modules*,
  Cambridge University Press, 2006, `ISBN 978-0-521-68797-3`.
* Joey Forsman, *Root closure of ideals*, arXiv:2210.11979 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

/-! ### Monomial membership in integral closures of monomial ideals -/

section MonomialIntegralClosure

variable {R ι : Type*} [CommRing R]

private lemma monomial_eq_C_mul_one (e : ι →₀ ℕ) (r : R) :
    monomial e r = C r * monomial e (1 : R) := by
  rw [C_mul_monomial, mul_one]

/-- Over a nontrivial commutative ring `R`, a monic monomial `monomial e 1` lies in the
integral closure `I.integralClosureIdeal` of a monomial ideal `I` if and only if
`(monomial e 1) ^ n ∈ I ^ n` for some `n ≥ 1`. -/
theorem IsMonomialIdeal.monomial_mem_integralClosureIdeal_iff [Nontrivial R]
    {I : Ideal (MvPolynomial ι R)} (hI : IsMonomialIdeal I) {e : ι →₀ ℕ} :
    monomial e (1 : R) ∈ I.integralClosureIdeal ↔
      ∃ n : ℕ, 1 ≤ n ∧ (monomial e (1 : R)) ^ n ∈ I ^ n := by
  refine ⟨fun hx ↦ ?_, fun ⟨_, hn, hmem⟩ ↦ Ideal.pow_mem_pow_imp_mem_integralClosureIdeal hn hmem⟩
  rw [Ideal.mem_integralClosureIdeal_iff_isIntegralOverIdeal, Ideal.isIntegralOverIdeal_iff] at hx
  obtain ⟨n, a, ha, heq⟩ := hx
  have hcoeff := congr_arg (fun p : MvPolynomial ι R ↦ p.coeff ((n + 1) • e)) heq
  rw [AddMonoidAlgebra.coeff_zero, zero_apply, AddMonoidAlgebra.coeff_add,
    add_apply, coeff_sum] at hcoeff
  have hlead : ((monomial e (1 : R)) ^ (n + 1)).coeff ((n + 1) • e) = 1 := by
    classical
    rw [monomial_pow, one_pow, coeff_monomial, ite_eq_left rfl]
  have hsum :
      ∑ k ∈ Finset.range (n + 1), (a k * (monomial e (1 : R)) ^ (n - k)).coeff ((n + 1) • e) =
        ∑ k ∈ Finset.range (n + 1), (a k).coeff ((k + 1) • e) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hidx : (k + 1) • e + (n - k) • e = (n + 1) • e := by
      rw [← add_nsmul]
      congr 1
      omega
    rw [monomial_pow, one_pow, ← hidx, coeff_mul_monomial, mul_one]
  rw [hlead, hsum] at hcoeff
  have hex : ∃ k ∈ Finset.range (n + 1), (a k).coeff ((k + 1) • e) ≠ 0 := by
    by_contra! hzero
    rw [Finset.sum_eq_zero hzero, add_zero] at hcoeff
    exact one_ne_zero hcoeff
  obtain ⟨k, hk, hkne⟩ := hex
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), ?_⟩
  rw [monomial_pow, one_pow]
  exact isMonomialIdeal_iff.mp (hI.pow (k + 1)) (ha k hkle) ((k + 1) • e)
    (mem_support_iff.mpr hkne)

end MonomialIntegralClosure

/-! ### Villarreal's characterization over a field -/

section VillarrealField

variable {k ι : Type*} [Field k]

private lemma weight_single_one_eq_self (d : Option ι →₀ ℕ) :
    Finsupp.weight (fun o : Option ι ↦ Finsupp.single o (1 : ℕ)) d = d := by
  rw [Finsupp.weight_apply]
  conv_rhs => rw [← Finsupp.sum_single d]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  dsimp only
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma weightedHomogeneousComponent_single_one (d : Option ι →₀ ℕ)
    (g : MvPolynomial (Option ι) k) :
    weightedHomogeneousComponent (fun o : Option ι ↦ Finsupp.single o (1 : ℕ)) d g =
      monomial d (g.coeff d) := by
  classical
  ext c
  rw [coeff_weightedHomogeneousComponent, weight_single_one_eq_self, coeff_monomial]
  by_cases hcd : c = d
  · subst hcd
    simp
  · simp [hcd]

private lemma reesAlgebra_comap_optionEquivLeft_isHomogeneous
    [DecidableEq (Option ι →₀ ℕ)] {I : Ideal (MvPolynomial ι k)} (hI : IsMonomialIdeal I) :
    let w : Option ι → (Option ι →₀ ℕ) := fun o ↦ Finsupp.single o (1 : ℕ)
    let ℬ : (Option ι →₀ ℕ) → Submodule k (MvPolynomial (Option ι) k) :=
      weightedHomogeneousSubmodule k w
    let _ : GradedAlgebra ℬ := weightedGradedAlgebra k w
    let eOpt := optionEquivLeft k ι
    let A : Subring (MvPolynomial (Option ι) k) :=
      (_root_.reesAlgebra I).toSubring.comap eOpt.toRingHom
    DirectSum.SetLike.IsHomogeneous ℬ A := by
  intro w ℬ _ eOpt A d g hg
  have hcomp :
      (DirectSum.decompose ℬ g d : MvPolynomial (Option ι) k) = monomial d (g.coeff d) := by
    change ((weightedDecomposition k w).decompose' g d : MvPolynomial (Option ι) k) = _
    rw [weightedDecomposition.decompose'_apply]
    exact weightedHomogeneousComponent_single_one d g
  rw [hcomp]
  change eOpt (monomial d (g.coeff d)) ∈ _root_.reesAlgebra I
  rw [optionEquivLeft_monomial, _root_.reesAlgebra.monomial_mem]
  by_cases hc : g.coeff d = 0
  · rw [hc, map_zero]
    exact zero_mem _
  · have hg' : eOpt g ∈ _root_.reesAlgebra I := hg
    have hcoeff : (eOpt g).coeff (d none) ∈ I ^ (d none) :=
      (_root_.mem_reesAlgebra_iff I _).mp hg' (d none)
    have hsupp : d.some ∈ ((eOpt g).coeff (d none)).support := by
      rw [mem_support_iff, optionEquivLeft_coeff_some_coeff_none]
      exact hc
    have hmono : monomial d.some (1 : k) ∈ I ^ (d none) :=
      isMonomialIdeal_iff.mp (hI.pow (d none)) hcoeff d.some hsupp
    rw [monomial_eq_C_mul_one]
    exact (I ^ (d none)).mul_mem_left (C (g.coeff d)) hmono

/-- **Villarreal (2015, Proposition 12.1.2)**: over a field `k`, a polynomial
`f : MvPolynomial ι k` lies in the integral closure `I.integralClosureIdeal` of a monomial ideal
`I` if and only if for every exponent `e ∈ f.support`, `(monomial e 1) ^ n ∈ I ^ n` for some
`n ≥ 1`. -/
theorem IsMonomialIdeal.mem_integralClosureIdeal_iff_field {I : Ideal (MvPolynomial ι k)}
    (hI : IsMonomialIdeal I) {f : MvPolynomial ι k} :
    f ∈ I.integralClosureIdeal ↔
      ∀ e ∈ f.support, ∃ n : ℕ, 1 ≤ n ∧ (monomial e (1 : k)) ^ n ∈ I ^ n := by
  classical
  refine ⟨fun hf e he ↦ ?_, fun hsupp ↦ ?_⟩
  · -- Step 1: Embed `reesAlgebra I` as a homogeneous subring `A` of `Option ι`-graded polynomials.
    let w : Option ι → (Option ι →₀ ℕ) := fun o ↦ Finsupp.single o (1 : ℕ)
    let ℬ : (Option ι →₀ ℕ) → Submodule k (MvPolynomial (Option ι) k) :=
      weightedHomogeneousSubmodule k w
    let _ : GradedAlgebra ℬ := weightedGradedAlgebra k w
    let eOpt : MvPolynomial (Option ι) k ≃ₐ[k] Polynomial (MvPolynomial ι k) :=
      optionEquivLeft k ι
    let A : Subring (MvPolynomial (Option ι) k) :=
      (_root_.reesAlgebra I).toSubring.comap eOpt.toRingHom
    have hA_hom : DirectSum.SetLike.IsHomogeneous ℬ A :=
      reesAlgebra_comap_optionEquivLeft_isHomogeneous hI
    have hf_int : IsIntegral (_root_.reesAlgebra I) (Polynomial.monomial 1 f) :=
      (Ideal.mem_integralClosureIdeal_iff I f).mp hf
    let φ : _root_.reesAlgebra I →+* A :=
      { toFun := fun a ↦ ⟨eOpt.symm a.val, by simp [A]⟩
        map_one' := Subtype.ext (map_one eOpt.symm)
        map_mul' := fun x y ↦ Subtype.ext (map_mul eOpt.symm x.val y.val)
        map_zero' := Subtype.ext (map_zero eOpt.symm)
        map_add' := fun x y ↦ Subtype.ext (map_add eOpt.symm x.val y.val) }
    have hφ_comp :
        eOpt.symm.toRingHom.comp
            (algebraMap (_root_.reesAlgebra I) (Polynomial (MvPolynomial ι k))) =
          (algebraMap A (MvPolynomial (Option ι) k)).comp φ := by
      ext a
      rfl
    have hfA_int : IsIntegral A (eOpt.symm (Polynomial.monomial 1 f)) :=
      hf_int.map_of_comp_eq φ eOpt.symm.toRingHom hφ_comp
    -- Step 2: Project onto degree `e.optionElim 1` and transfer integrality back.
    let d : Option ι →₀ ℕ := e.optionElim 1
    have hproj_int :
        IsIntegral A (GradedRing.proj ℬ d (eOpt.symm (Polynomial.monomial 1 f))) :=
      GradedRing.isIntegral_proj_of_isHomogeneous ℬ hA_hom hfA_int d
    have hproj_eq :
        GradedRing.proj ℬ d (eOpt.symm (Polynomial.monomial 1 f)) =
          monomial d (f.coeff e) := by
      rw [GradedRing.proj_apply]
      change ((weightedDecomposition k w).decompose' (eOpt.symm (Polynomial.monomial 1 f)) d :
        MvPolynomial (Option ι) k) = _
      rw [weightedDecomposition.decompose'_apply, weightedHomogeneousComponent_single_one]
      have hcoeff : (eOpt.symm (Polynomial.monomial 1 f)).coeff d = f.coeff e := by
        rw [← optionEquivLeft_coeff_some_coeff_none, AlgEquiv.apply_symm_apply]
        simp [d]
      rw [hcoeff]
    rw [hproj_eq] at hproj_int
    let ψ : A →+* _root_.reesAlgebra I :=
      { toFun := fun a ↦ ⟨eOpt a.val, a.property⟩
        map_one' := Subtype.ext (map_one eOpt)
        map_mul' := fun x y ↦ Subtype.ext (map_mul eOpt x.val y.val)
        map_zero' := Subtype.ext (map_zero eOpt)
        map_add' := fun x y ↦ Subtype.ext (map_add eOpt x.val y.val) }
    have hψ_comp :
        eOpt.toRingHom.comp (algebraMap A (MvPolynomial (Option ι) k)) =
          (algebraMap (_root_.reesAlgebra I) (Polynomial (MvPolynomial ι k))).comp ψ := by
      ext a
      rfl
    have hmon_int : IsIntegral (_root_.reesAlgebra I) (eOpt (monomial d (f.coeff e))) :=
      hproj_int.map_of_comp_eq ψ eOpt.toRingHom hψ_comp
    -- Step 3: Cancel the nonzero field coefficient `f.coeff e` and apply the monomial criterion.
    have heOpt_mon :
        eOpt (monomial d (f.coeff e)) = Polynomial.monomial 1 (monomial e (f.coeff e)) := by
      rw [optionEquivLeft_monomial]
      simp [d]
    rw [heOpt_mon] at hmon_int
    have hinv_mem :
        (Polynomial.C (C (R := k) (f.coeff e)⁻¹) : Polynomial (MvPolynomial ι k)) ∈
          _root_.reesAlgebra I := by
      rw [← Polynomial.algebraMap_eq]
      exact Subalgebra.algebraMap_mem (_root_.reesAlgebra I) (C (f.coeff e)⁻¹)
    have hinv_int :
        IsIntegral (_root_.reesAlgebra I) (Polynomial.C (C (R := k) (f.coeff e)⁻¹)) :=
      isIntegral_algebraMap
        (R := _root_.reesAlgebra I) (A := Polynomial (MvPolynomial ι k))
        (x := ⟨Polynomial.C (C (R := k) (f.coeff e)⁻¹), hinv_mem⟩)
    have hmul_int := hinv_int.mul hmon_int
    have hne : f.coeff e ≠ 0 := mem_support_iff.mp he
    have hmul_eq :
        Polynomial.C (C (f.coeff e)⁻¹) * Polynomial.monomial 1 (monomial e (f.coeff e)) =
          Polynomial.monomial 1 (monomial e (1 : k)) := by
      rw [Polynomial.C_mul_monomial, monomial_eq_C_mul_one, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hne, map_one, one_mul]
    rw [hmul_eq] at hmul_int
    exact hI.monomial_mem_integralClosureIdeal_iff.mp
      ((Ideal.mem_integralClosureIdeal_iff I (monomial e (1 : k))).mpr hmul_int)
  · rw [f.as_sum]
    refine Ideal.sum_mem _ fun e he ↦ ?_
    rw [monomial_eq_C_mul_one]
    exact Ideal.mul_mem_left _ (C (f.coeff e))
      (hI.monomial_mem_integralClosureIdeal_iff.mpr (hsupp e he))

/-- **Villarreal (2015, Proposition 12.1.2)**: over a field `k`, the integral closure
`I.integralClosureIdeal` of a monomial ideal `I` is spanned by the monic monomials `m` such that
`m ^ n ∈ I ^ n` for some `n ≥ 1`. -/
theorem IsMonomialIdeal.integralClosureIdeal_eq_span_field {I : Ideal (MvPolynomial ι k)}
    (hI : IsMonomialIdeal I) :
    I.integralClosureIdeal =
      Ideal.span {m : MvPolynomial ι k |
        ∃ e : ι →₀ ℕ, m = monomial e 1 ∧ ∃ n : ℕ, 1 ≤ n ∧ m ^ n ∈ I ^ n} := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [f.as_sum]
    refine Ideal.sum_mem _ fun e he ↦ ?_
    rw [monomial_eq_C_mul_one]
    refine Ideal.mul_mem_left _ (C (f.coeff e)) (Ideal.subset_span ?_)
    exact ⟨e, rfl, (hI.mem_integralClosureIdeal_iff_field.mp hf) e he⟩
  · rintro _ ⟨e, rfl, n, hn, hmem⟩
    exact hI.monomial_mem_integralClosureIdeal_iff.mpr ⟨n, hn, hmem⟩

/-- **Villarreal (2015, Proposition 12.1.2)**: over a field `k`, the integral closure
`I.integralClosureIdeal` of any monomial ideal `I` is again a monomial ideal. -/
theorem IsMonomialIdeal.isMonomialIdeal_integralClosureIdeal_field {I : Ideal (MvPolynomial ι k)}
    (hI : IsMonomialIdeal I) : IsMonomialIdeal I.integralClosureIdeal := by
  rw [isMonomialIdeal_iff]
  intro f hf e he
  exact hI.monomial_mem_integralClosureIdeal_iff.mpr
    (hI.mem_integralClosureIdeal_iff_field.mp hf e he)

end VillarrealField

/-! ### Examples and counterexamples -/

section Examples

private lemma monomial_single_eq_X_pow {σ R : Type*} [CommSemiring R] (i : σ) (n : ℕ) :
    monomial (Finsupp.single i n) (1 : R) = X i ^ n := by
  rw [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- In `MvPolynomial (Fin 2) ℚ`, the ideal `Ideal.span {X 0 ^ 2, X 1 ^ 2}` is a monomial
ideal. -/
theorem isMonomialIdeal_span_sq_fin_two :
    IsMonomialIdeal
      (Ideal.span {X (0 : Fin 2) ^ 2, X 1 ^ 2} : Ideal (MvPolynomial (Fin 2) ℚ)) := by
  have heq :
      (Ideal.span {X (0 : Fin 2) ^ 2, X 1 ^ 2} : Ideal (MvPolynomial (Fin 2) ℚ)) =
        Ideal.span
          ((fun m ↦ monomial m (1 : ℚ)) '' {Finsupp.single 0 2, Finsupp.single 1 2}) := by
    congr 1
    ext p
    have hx0 : monomial (Finsupp.single (0 : Fin 2) 2) (1 : ℚ) = X 0 ^ 2 :=
      monomial_single_eq_X_pow 0 2
    have hx1 : monomial (Finsupp.single (1 : Fin 2) 2) (1 : ℚ) = X 1 ^ 2 :=
      monomial_single_eq_X_pow 1 2
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Finsupp.single 0 2, Or.inl rfl, hx0⟩
      · exact ⟨Finsupp.single 1 2, Or.inr rfl, hx1⟩
    · rintro ⟨m, rfl | rfl, rfl⟩
      · exact Or.inl hx0
      · exact Or.inr hx1
  rw [heq]
  exact isMonomialIdeal_span_monomial_image _

/-- In `MvPolynomial (Fin 2) ℚ`, the integral closure of `(X₀², X₁²)` is a monomial ideal. -/
theorem isMonomialIdeal_integralClosureIdeal_span_sq_fin_two :
    IsMonomialIdeal
      (Ideal.span {X (0 : Fin 2) ^ 2, X 1 ^ 2} :
        Ideal (MvPolynomial (Fin 2) ℚ)).integralClosureIdeal :=
  isMonomialIdeal_span_sq_fin_two.isMonomialIdeal_integralClosureIdeal_field

/-- In `MvPolynomial (Fin 2) ℚ`, `X 0 * X 1` belongs to the integral closure of
`(X₀², X₁²)`. -/
theorem X_zero_mul_X_one_mem_integralClosureIdeal_span_sq :
    X (0 : Fin 2) * X 1 ∈
      (Ideal.span {X (0 : Fin 2) ^ 2, X 1 ^ 2} :
        Ideal (MvPolynomial (Fin 2) ℚ)).integralClosureIdeal := by
  have hmem :
      X (0 : Fin 2) * X 1 =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℚ) := by
    rw [X, X, monomial_mul_monomial, one_mul]
  rw [hmem]
  refine isMonomialIdeal_span_sq_fin_two.monomial_mem_integralClosureIdeal_iff.mpr
    ⟨2, by decide, ?_⟩
  rw [← hmem, mul_pow, sq]
  exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))

/-- In `MvPolynomial (Fin 2) ℚ`, `X 0 + X 1` does not belong to the integral closure of
`(X₀², X₁²)` since its support contains `Finsupp.single 0 1` (corresponding to `X 0`), which
does not belong to the integral closure. -/
theorem X_zero_add_X_one_notMem_integralClosureIdeal_span_sq :
    X (0 : Fin 2) + X 1 ∉
      (Ideal.span {X (0 : Fin 2) ^ 2, X 1 ^ 2} :
        Ideal (MvPolynomial (Fin 2) ℚ)).integralClosureIdeal := by
  intro hmem
  have h01 :
      Finsupp.single (0 : Fin 2) 1 ∈ (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) ℚ).support := by
    have hcoeff :
        (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 1) = 1 := by
      have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
        have := DFunLike.congr_fun h 0
        simp at this
      rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_X, coeff_X,
        ite_eq_left rfl, ite_eq_right hne.symm, add_zero]
    exact mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
  have hx0_mem :
      X (0 : Fin 2) ∈
        (Ideal.span {X (0 : Fin 2) ^ 2, X 1 ^ 2} :
          Ideal (MvPolynomial (Fin 2) ℚ)).integralClosureIdeal := by
    have hx0_eq : X (0 : Fin 2) = monomial (Finsupp.single 0 1) (1 : ℚ) := rfl
    rw [hx0_eq]
    exact isMonomialIdeal_span_sq_fin_two.monomial_mem_integralClosureIdeal_iff.mpr
      ((isMonomialIdeal_span_sq_fin_two.mem_integralClosureIdeal_iff_field.mp hmem) _ h01)
  have hsq :
      (Ideal.span {X (0 : Fin 2) ^ 2, X 1 ^ 2} : Ideal (MvPolynomial (Fin 2) ℚ)) =
        Ideal.monomialSquareIdeal := by
    rw [Ideal.monomialSquareIdeal_def]
  rw [hsq] at hx0_mem
  exact Ideal.X_zero_notMem_integralClosureIdeal_monomialSquareIdeal hx0_mem

/-- In `MvPolynomial (Fin 1) (ZMod 4)`, `Ideal.span {X 0 ^ 2}` is a monomial ideal. -/
theorem isMonomialIdeal_span_sq_fin_one_zmod_four :
    IsMonomialIdeal (Ideal.span {X (0 : Fin 1) ^ 2} : Ideal (MvPolynomial (Fin 1) (ZMod 4))) := by
  have heq :
      (Ideal.span {X (0 : Fin 1) ^ 2} : Ideal (MvPolynomial (Fin 1) (ZMod 4))) =
        Ideal.span ((fun m ↦ monomial m (1 : ZMod 4)) '' {Finsupp.single 0 2}) := by
    congr 1
    ext p
    have hx0 : monomial (Finsupp.single (0 : Fin 1) 2) (1 : ZMod 4) = X 0 ^ 2 :=
      monomial_single_eq_X_pow 0 2
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨Finsupp.single 0 2, rfl, hx0⟩
    · rintro ⟨_, rfl, rfl⟩
      exact hx0
  rw [heq]
  exact isMonomialIdeal_span_monomial_image _

/-- In `MvPolynomial (Fin 1) (ZMod 4)`, `2 • X 0` belongs to the integral closure of
`Ideal.span {X 0 ^ 2}` because `(2 • X 0) ^ 2 = 0`. -/
theorem two_smul_X_zero_mem_integralClosureIdeal_span_sq_zmod_four :
    (2 : ℕ) • X (0 : Fin 1) ∈
      (Ideal.span {X (0 : Fin 1) ^ 2} :
        Ideal (MvPolynomial (Fin 1) (ZMod 4))).integralClosureIdeal := by
  refine Ideal.pow_mem_pow_imp_mem_integralClosureIdeal (n := 2) (by decide) ?_
  have hzero : ((2 : ℕ) • X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 4)) ^ 2 = 0 := by
    rw [nsmul_eq_mul, mul_pow]
    have h4 : ((2 : ℕ) : MvPolynomial (Fin 1) (ZMod 4)) ^ 2 = 0 := by
      rw [← map_natCast C, ← map_pow]
      have hZ4 : ((2 : ℕ) : ZMod 4) ^ 2 = 0 := by decide
      rw [hZ4, map_zero]
    rw [h4, zero_mul]
  rw [hzero]
  exact zero_mem _

/-- In `MvPolynomial (Fin 1) (ZMod 4)`, `X 0` does not belong to the integral closure of
`Ideal.span {X 0 ^ 2}`. -/
theorem X_zero_notMem_integralClosureIdeal_span_sq_zmod_four :
    X (0 : Fin 1) ∉
      (Ideal.span {X (0 : Fin 1) ^ 2} :
        Ideal (MvPolynomial (Fin 1) (ZMod 4))).integralClosureIdeal := by
  intro hx
  have hx' : monomial (Finsupp.single (0 : Fin 1) 1) (1 : ZMod 4) ∈
      (Ideal.span {X (0 : Fin 1) ^ 2} :
        Ideal (MvPolynomial (Fin 1) (ZMod 4))).integralClosureIdeal := hx
  let _ : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  have hpow_ex :
      ∃ n : ℕ, 1 ≤ n ∧
        (monomial (Finsupp.single (0 : Fin 1) 1) (1 : ZMod 4)) ^ n ∈
          (Ideal.span {X (0 : Fin 1) ^ 2} : Ideal (MvPolynomial (Fin 1) (ZMod 4))) ^ n :=
    isMonomialIdeal_span_sq_fin_one_zmod_four.monomial_mem_integralClosureIdeal_iff.mp hx'
  obtain ⟨n, hn, hpow⟩ := hpow_ex
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hpow
  obtain ⟨q, hq⟩ := hpow
  have h1 :
      ((monomial (Finsupp.single (0 : Fin 1) 1) (1 : ZMod 4)) ^ n).coeff
        (Finsupp.single 0 n) = 1 := by
    rw [monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one, coeff_monomial,
      ite_eq_left rfl]
  have h2 :
      ((X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) (ZMod 4)) ^ n * q).coeff
        (Finsupp.single 0 n) = 0 := by
    have hpow2 :
        (X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) (ZMod 4)) ^ n =
          monomial (Finsupp.single 0 (2 * n)) 1 := by
      rw [← pow_mul, ← monomial_single_eq_X_pow]
    rw [hpow2, coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    have hab0 := congr_arg (fun f : Fin 1 →₀ ℕ ↦ f 0) hab
    rw [add_apply, Finsupp.single_eq_same] at hab0
    have hne : Finsupp.single (0 : Fin 1) (2 * n) ≠ ab.1 := by
      intro heq
      have h0 := congr_arg (fun f : Fin 1 →₀ ℕ ↦ f 0) heq
      rw [Finsupp.single_eq_same] at h0
      omega
    rw [coeff_monomial, ite_eq_right hne.symm, zero_mul]
  rw [hq, h2] at h1
  exact (by decide : (0 : ZMod 4) ≠ 1) h1

/-- Over `ZMod 4`, the integral closure of the monomial ideal `Ideal.span {X 0 ^ 2}` in
`MvPolynomial (Fin 1) (ZMod 4)` is not a monomial ideal, because `2 • X 0` lies in the integral
closure with `Finsupp.single 0 1` in its support, yet `X 0` does not. This shows that the
field hypothesis in Villarreal's theorem cannot be relaxed to an arbitrary commutative ring. -/
theorem not_isMonomialIdeal_integralClosureIdeal_span_sq_zmod_four :
    ¬ IsMonomialIdeal
      (Ideal.span {X (0 : Fin 1) ^ 2} :
        Ideal (MvPolynomial (Fin 1) (ZMod 4))).integralClosureIdeal := by
  intro hmon
  have hsupp :
      Finsupp.single (0 : Fin 1) 1 ∈
        ((2 : ℕ) • X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 4)).support := by
    rw [mem_support_iff, nsmul_eq_mul, ← map_natCast C, coeff_C_mul, coeff_X, ite_eq_left rfl,
      mul_one]
    decide
  have hx0_mem :=
    isMonomialIdeal_iff.mp hmon two_smul_X_zero_mem_integralClosureIdeal_span_sq_zmod_four
      (Finsupp.single 0 1) hsupp
  exact X_zero_notMem_integralClosureIdeal_span_sq_zmod_four hx0_mem

end Examples

end MvPolynomial
