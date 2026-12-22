/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.ReesAlgebra.LinearType

import PaperLib.RingTheory.ReesAlgebra.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Regular Sequences of Length at Most Two and Linear-Type Witnesses

This module establishes the explicit Rees presentations and linear-type permanence of the zero
ideal, regular principal ideals, and length-`2` regular sequences over arbitrary commutative rings,
followed by domain-authentic `[Nontrivial]` positive and negative witnesses for
`Ideal.IsLinearType`:

1. **Zero ideal, regular principal ideals, and length-`2` regular sequences**:
   - `Ideal.instIsLinearTypeBot`: `(⊥ : Ideal R)` is of linear type.
   - `reesAlgebra.polynomialEvalSpanSingleton`,
     `Ideal.isLinearType_span_singleton_of_mul_injective`, and
     `reesAlgebra.polynomialEquivOfMulInjective`: if `(a * · : R → R)` is injective, then
     `Ideal.span {a}` is of linear type and `R[X] ≃ₐ[R] reesAlgebra (Ideal.span {a})`.
   - `reesAlgebra.pairEval`, `reesAlgebra.koszulLinearForm`,
     `reesAlgebra.ker_pairEval_eq_span_koszulLinearForm`, `reesAlgebra.quotientKoszulEquiv`, and
     `Ideal.isLinearType_span_pair_of_regular`: Koszul Rees presentation and linear type for any
     length-`2` regular sequence `(a, b)` in `R`.
2. **Positive and negative `[Nontrivial]` witnesses**:
   - Positive witnesses: `Ideal.isLinearType_span_two_int` (`(Ideal.span {(2 : ℤ)}).IsLinearType`),
     `Ideal.isLinearType_span_X_pair_mvPolynomial`
     (`(Ideal.span {X 0, X 1} : Ideal (MvPolynomial (Fin 2) ℤ)).IsLinearType`), and
     `Ideal.exists_isLinearType_int`.
   - Torsion obstruction in `ZMod 4`: `reesAlgebra.linearSyzygyIdeal_zmodFourTwo_eq_span`,
     `reesAlgebra.X_sq_mem_ker_zmodFourTwo`,
     `reesAlgebra.X_sq_notMem_linearSyzygyIdeal_zmodFourTwo`,
     `Ideal.not_isLinearType_span_two_zmod_four`, and `Ideal.exists_not_isLinearType_zmod_four`.
   - Quadratic Veronese obstruction in `MvPolynomial (Fin 2) ℤ`:
     `reesAlgebra.veroneseIdeal_eq_span_pair_sq`, `reesAlgebra.veroneseQuadric_mem_ker`,
     `reesAlgebra.veroneseQuadric_notMem_linearSyzygyIdeal`,
     `Ideal.not_isLinearType_veronese_mvPolynomial`, and `Ideal.exists_not_isLinearType_domain`.

## Main declarations

* `Ideal.instIsLinearTypeBot`.
* `reesAlgebra.polynomialEvalSpanSingleton`, `reesAlgebra.ker_polynomialEvalSpanSingleton`,
  `Ideal.isLinearType_span_singleton_of_mul_injective`,
  `reesAlgebra.polynomialEquivOfMulInjective`.
* `reesAlgebra.pairGenerator`, `reesAlgebra.pairEval`, `reesAlgebra.koszulLinearForm`,
  `reesAlgebra.ker_pairEval_eq_span_koszulLinearForm`, `reesAlgebra.quotientKoszulEquiv`,
  `Ideal.isLinearType_span_pair_of_regular`.
* `Ideal.isLinearType_span_two_int`, `Ideal.isLinearType_span_X_pair_mvPolynomial`,
  `Ideal.exists_isLinearType_int`.
* `reesAlgebra.linearSyzygyIdeal_zmodFourTwo_eq_span`, `reesAlgebra.X_sq_mem_ker_zmodFourTwo`,
  `reesAlgebra.X_sq_notMem_linearSyzygyIdeal_zmodFourTwo`,
  `Ideal.not_isLinearType_span_two_zmod_four`, `Ideal.exists_not_isLinearType_zmod_four`.
* `reesAlgebra.veroneseGenerators`, `reesAlgebra.veroneseIdeal`,
  `reesAlgebra.veroneseIdeal_eq_span`, `reesAlgebra.veroneseIdeal_eq_span_pair_sq`,
  `reesAlgebra.veroneseQuadric`, `reesAlgebra.veroneseQuadric_mem_ker`,
  `reesAlgebra.veroneseQuadric_notMem_linearSyzygyIdeal`,
  `Ideal.not_isLinearType_veronese_mvPolynomial`, `Ideal.exists_not_isLinearType_domain`.
-/

public section

open Polynomial

namespace Ideal

/-- The zero ideal `(⊥ : Ideal R)` of any commutative ring `R` is of linear type. -/
instance instIsLinearTypeBot {R : Type*} [CommRing R] : (⊥ : Ideal R).IsLinearType := by
  rw [isLinearType_iff]
  have hid : ((Algebra.ofId R (SymmetricAlgebra R (⊥ : Ideal R))).comp
      ((reesAlgebra.botEquiv R).toAlgHom.comp (reesAlgebra.fromSymmetricAlgebra ⊥))) =
      AlgHom.id R _ := by
    apply SymmetricAlgebra.algHom_ext; ext a
    rw [Subsingleton.elim a 0, map_zero, map_zero]
  intro x y hxy
  have h1 := congr_arg (Algebra.ofId R (SymmetricAlgebra R (⊥ : Ideal R)) ∘
    (reesAlgebra.botEquiv R).toAlgHom) hxy
  simpa only [Function.comp_apply, ← AlgHom.comp_apply, hid, AlgHom.id_apply] using h1

end Ideal

namespace reesAlgebra

section PrincipalRegular

variable {R : Type*} [CommRing R]

/-- Evaluation `R`-algebra homomorphism `R[X] →ₐ[R] reesAlgebra (Ideal.span {a})` sending `X` to
`reesAlgebra.monomialDegreeOne (Ideal.mem_span_singleton_self a)`. -/
noncomputable def polynomialEvalSpanSingleton (a : R) :
    R[X] →ₐ[R] reesAlgebra (Ideal.span {a}) :=
  Polynomial.aeval (monomialDegreeOne (Ideal.mem_span_singleton_self a))

theorem polynomialEvalSpanSingleton_def (a : R) :
    polynomialEvalSpanSingleton a =
      Polynomial.aeval (monomialDegreeOne (Ideal.mem_span_singleton_self a)) := (rfl)

@[simp, grind =] theorem polynomialEvalSpanSingleton_X (a : R) :
    polynomialEvalSpanSingleton a X = monomialDegreeOne (Ideal.mem_span_singleton_self a) :=
  Polynomial.aeval_X _

/-- Coefficient formula `(polynomialEvalSpanSingleton a p : R[X]).coeff n = a ^ n * p.coeff n`. -/
@[simp] theorem coeff_coe_polynomialEvalSpanSingleton (a : R) (p : R[X]) (n : ℕ) :
    ((polynomialEvalSpanSingleton a p : reesAlgebra (Ideal.span {a})) : R[X]).coeff n =
      a ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, Subalgebra.coe_add, coeff_add, coeff_add, hf, hg, mul_add]
  | monomial k c =>
    rw [polynomialEvalSpanSingleton_def, aeval_monomial, Subalgebra.coe_mul,
      Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq, Subalgebra.coe_pow,
      coe_monomialDegreeOne, monomial_pow, one_mul, C_mul_monomial, coeff_monomial, coeff_monomial,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with hkn
    · subst hkn; exact mul_comm c (a ^ n)
    · rw [mul_zero]

/-- `reesAlgebra.polynomialEvalSpanSingleton a` is surjective for every `a : R`. -/
theorem polynomialEvalSpanSingleton_surjective (a : R) :
    Function.Surjective (polynomialEvalSpanSingleton a) := by
  let s : Unit → R := fun _ ↦ a
  have hs : ∀ i, s i ∈ Ideal.span {a} := fun _ ↦ Ideal.mem_span_singleton_self a
  have hspan : Ideal.span (Set.range s) = Ideal.span {a} := by rw [Set.range_const]
  have hcomp : (mvPolynomialEval s hs).comp (MvPolynomial.uniqueAlgEquiv R Unit).symm.toAlgHom =
      polynomialEvalSpanSingleton a := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    have hX : (MvPolynomial.uniqueAlgEquiv R Unit).symm X = MvPolynomial.X () := by
      rw [MvPolynomial.uniqueAlgEquiv_symm_apply, eval₂_X]
    rw [hX, mvPolynomialEval_X, polynomialEvalSpanSingleton_X]
  rw [← hcomp, AlgHom.coe_comp]
  exact (mvPolynomialEval_surjective hs hspan).comp
    (MvPolynomial.uniqueAlgEquiv R Unit).symm.surjective

/-- If `(a * · : R → R)` is injective, then `reesAlgebra.polynomialEvalSpanSingleton a` is
injective. -/
theorem polynomialEvalSpanSingleton_injective {a : R}
    (ha : Function.Injective (a * · : R → R)) :
    Function.Injective (polynomialEvalSpanSingleton a) := by
  intro p q hpq; ext n; apply IsLeftRegular.pow n ha
  simpa only [coeff_coe_polynomialEvalSpanSingleton] using
    congr_arg (fun f : reesAlgebra (Ideal.span {a}) ↦ (f : R[X]).coeff n) hpq

/-- For a nonzerodivisor `a : R`, `RingHom.ker (reesAlgebra.polynomialEvalSpanSingleton a) = ⊥`. -/
theorem ker_polynomialEvalSpanSingleton {a : R} (ha : Function.Injective (a * · : R → R)) :
    RingHom.ker (polynomialEvalSpanSingleton a : R[X] →+* reesAlgebra (Ideal.span {a})) = ⊥ :=
  (RingHom.injective_iff_ker_eq_bot _).mp (polynomialEvalSpanSingleton_injective ha)

/-- Explicit `R`-algebra isomorphism `R[X] ≃ₐ[R] reesAlgebra (Ideal.span {a})` sending `X` to
`reesAlgebra.monomialDegreeOne (Ideal.mem_span_singleton_self a)` when `(a * ·)` is injective. -/
noncomputable def polynomialEquivOfMulInjective {a : R}
    (ha : Function.Injective (a * · : R → R)) :
    R[X] ≃ₐ[R] reesAlgebra (Ideal.span {a}) :=
  AlgEquiv.ofBijective (polynomialEvalSpanSingleton a)
    ⟨polynomialEvalSpanSingleton_injective ha, polynomialEvalSpanSingleton_surjective a⟩

theorem polynomialEquivOfMulInjective_def {a : R} (ha : Function.Injective (a * · : R → R))
    (p : R[X]) :
    polynomialEquivOfMulInjective ha p = polynomialEvalSpanSingleton a p := (rfl)

@[simp, grind =] theorem polynomialEquivOfMulInjective_X {a : R}
    (ha : Function.Injective (a * · : R → R)) :
    polynomialEquivOfMulInjective ha X =
      monomialDegreeOne (Ideal.mem_span_singleton_self a) :=
  polynomialEvalSpanSingleton_X a

@[simp, grind =] theorem polynomialEquivOfMulInjective_symm_monomialDegreeOne {a : R}
    (ha : Function.Injective (a * · : R → R)) :
    (polynomialEquivOfMulInjective ha).symm (monomialDegreeOne (Ideal.mem_span_singleton_self a)) =
      X :=
  (polynomialEquivOfMulInjective ha).injective <| by
    rw [AlgEquiv.apply_symm_apply, polynomialEquivOfMulInjective_X]

end PrincipalRegular

end reesAlgebra

namespace Ideal

/-- If `a : R` is a nonzerodivisor (`Function.Injective (a * · : R → R)`), then `Ideal.span {a}` is
of linear type. -/
theorem isLinearType_span_singleton_of_mul_injective {R : Type*} [CommRing R] {a : R}
    (ha : Function.Injective (a * · : R → R)) : (Ideal.span {a}).IsLinearType := by
  let s : Unit → R := fun _ ↦ a
  have hs : ∀ i, s i ∈ Ideal.span {a} := fun _ ↦ Ideal.mem_span_singleton_self a
  have hspan : Ideal.span (Set.range s) = Ideal.span {a} := by rw [Set.range_const]
  rw [isLinearType_iff_ker_mvPolynomialEval_eq_linearSyzygyIdeal hs hspan]
  refine le_antisymm ?_ (reesAlgebra.linearSyzygyIdeal_le_ker_mvPolynomialEval s hs)
  have hcomp : reesAlgebra.mvPolynomialEval s hs =
      (reesAlgebra.polynomialEvalSpanSingleton a).comp
        (MvPolynomial.uniqueAlgEquiv R Unit).toAlgHom := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_; cases i
    have hX : (MvPolynomial.uniqueAlgEquiv R Unit) (MvPolynomial.X ()) = X := by
      rw [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X]
    rw [reesAlgebra.mvPolynomialEval_X, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hX,
      reesAlgebra.polynomialEvalSpanSingleton_X]
  intro P hP
  have hP0 : reesAlgebra.mvPolynomialEval s hs P = 0 := hP
  rw [hcomp, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hP0
  have hzero : P = 0 := (MvPolynomial.uniqueAlgEquiv R Unit).injective <| by
    rw [map_zero]
    exact reesAlgebra.polynomialEvalSpanSingleton_injective ha (hP0.trans (map_zero _).symm)
  exact hzero ▸ zero_mem _

end Ideal

namespace reesAlgebra

section PairTuple

variable {α : Type*}

/-- The two-element tuple `![a, b] : Fin 2 → α`. -/
def pairGenerator (a b : α) : Fin 2 → α := ![a, b]

theorem pairGenerator_def (a b : α) : pairGenerator a b = ![a, b] := (rfl)

@[simp, grind =] theorem pairGenerator_zero (a b : α) : pairGenerator a b 0 = a := (rfl)

@[simp, grind =] theorem pairGenerator_one (a b : α) : pairGenerator a b 1 = b := (rfl)

end PairTuple

section RegularSequenceTwo

variable {R : Type*} [CommRing R]

/-- Both entries of `reesAlgebra.pairGenerator a b` belong to `Ideal.span {a, b}`. -/
theorem pairGenerator_mem_span (a b : R) (i : Fin 2) :
    pairGenerator a b i ∈ Ideal.span ({a, b} : Set R) := by
  fin_cases i
  · exact Ideal.subset_span (Set.mem_insert a {b})
  · exact Ideal.subset_span (Set.mem_insert_of_mem a rfl)

/-- The range of `reesAlgebra.pairGenerator a b` spans `Ideal.span {a, b}`. -/
theorem span_range_pairGenerator (a b : R) :
    Ideal.span (Set.range (pairGenerator a b)) = Ideal.span ({a, b} : Set R) := by
  congr 1; ext x
  simp only [Set.mem_range, Fin.exists_fin_two, pairGenerator_zero, pairGenerator_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.imp eq_comm.mp eq_comm.mp, fun h ↦ h.imp eq_comm.mp eq_comm.mp⟩

/-- Evaluation `R`-algebra homomorphism `MvPolynomial (Fin 2) R →ₐ[R] reesAlgebra (span {a, b})`
sending `X 0 ↦ a X` and `X 1 ↦ b X`. -/
noncomputable def pairEval (a b : R) :
    MvPolynomial (Fin 2) R →ₐ[R] reesAlgebra (Ideal.span ({a, b} : Set R)) :=
  mvPolynomialEval (pairGenerator a b) (pairGenerator_mem_span a b)

theorem pairEval_def (a b : R) :
    pairEval a b = mvPolynomialEval (pairGenerator a b) (pairGenerator_mem_span a b) := (rfl)

@[simp, grind =] theorem pairEval_X_zero (a b : R) :
    pairEval a b (MvPolynomial.X 0) = monomialDegreeOne (pairGenerator_mem_span a b 0) :=
  mvPolynomialEval_X (pairGenerator a b) (pairGenerator_mem_span a b) 0

@[simp, grind =] theorem pairEval_X_one (a b : R) :
    pairEval a b (MvPolynomial.X 1) = monomialDegreeOne (pairGenerator_mem_span a b 1) :=
  mvPolynomialEval_X (pairGenerator a b) (pairGenerator_mem_span a b) 1

/-- `reesAlgebra.pairEval a b` is surjective for all `a b : R`. -/
theorem pairEval_surjective (a b : R) : Function.Surjective (pairEval a b) :=
  mvPolynomialEval_surjective (pairGenerator_mem_span a b) (span_range_pairGenerator a b)

/-- The homogeneous degree-`1` Koszul linear form `C b * X 0 - C a * X 1` in
`MvPolynomial (Fin 2) R`. -/
noncomputable def koszulLinearForm (a b : R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.C b * MvPolynomial.X 0 - MvPolynomial.C a * MvPolynomial.X 1

theorem koszulLinearForm_def (a b : R) :
    koszulLinearForm a b =
      MvPolynomial.C b * MvPolynomial.X 0 - MvPolynomial.C a * MvPolynomial.X 1 := (rfl)

/-- `reesAlgebra.koszulLinearForm a b` is homogeneous of degree `1`. -/
theorem koszulLinearForm_isHomogeneous (a b : R) : (koszulLinearForm a b).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_C_mul_X b 0).sub (MvPolynomial.isHomogeneous_C_mul_X a 1)

/-- `reesAlgebra.koszulLinearForm a b` lies in the kernel of `reesAlgebra.pairEval a b`. -/
@[simp, grind =] theorem pairEval_koszulLinearForm (a b : R) :
    pairEval a b (koszulLinearForm a b) = 0 := by
  rw [pairEval_def,
    mvPolynomialEval_eq_zero_iff_aeval_eq_zero _ _ (koszulLinearForm_isHomogeneous a b),
    koszulLinearForm_def, map_sub, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X, pairGenerator_zero, pairGenerator_one, mul_comm b a, sub_self]

/-- `reesAlgebra.koszulLinearForm a b` belongs to the linear-syzygy ideal of `pairGenerator a b`. -/
theorem koszulLinearForm_mem_linearSyzygyIdeal (a b : R) :
    koszulLinearForm a b ∈
      linearSyzygyIdeal (pairGenerator a b) (pairGenerator_mem_span a b) :=
  mem_linearSyzygyIdeal_of_isHomogeneous_one (koszulLinearForm_isHomogeneous a b)
    (pairEval_koszulLinearForm a b)

/-- `Ideal.span {koszulLinearForm a b}` is contained in `RingHom.ker (pairEval a b)`. -/
theorem span_koszulLinearForm_le_ker_pairEval (a b : R) :
    Ideal.span {koszulLinearForm a b} ≤
      RingHom.ker
        (pairEval a b : MvPolynomial (Fin 2) R →+* reesAlgebra (Ideal.span ({a, b} : Set R))) :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (pairEval_koszulLinearForm a b))

private noncomputable def binomMonomial (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

private lemma eq_binomMonomial (m : Fin 2 →₀ ℕ) : m = binomMonomial (m 0) (m 1) := by
  ext k; fin_cases k <;> simp [binomMonomial]

private lemma binomMonomial_degree (i j : ℕ) : (binomMonomial i j).degree = i + j := by
  rw [binomMonomial, map_add, Finsupp.degree_single, Finsupp.degree_single]

private lemma monomial_binomMonomial_eq (c : R) (i j : ℕ) :
    MvPolynomial.monomial (binomMonomial i j) c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j := by
  rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, binomMonomial]

private lemma homogeneous_fin_two_sum_eq {d : ℕ} {P : MvPolynomial (Fin 2) R}
    (hP : P.IsHomogeneous d) :
    P = ∑ i ∈ Finset.range (d + 1),
      MvPolynomial.C (P.coeff (binomMonomial i (d - i))) *
        MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i) := by
  conv_lhs => rw [← P.support_sum_monomial_coeff]
  simp_rw [← monomial_binomMonomial_eq]
  symm
  refine Finset.sum_bij_ne_zero (fun i _ _ ↦ binomMonomial i (d - i)) ?_ ?_ ?_ ?_
  · intro i _ hne; exact MvPolynomial.mem_support_iff.mpr fun hc ↦ hne (by rw [hc, map_zero])
  · intro i₁ _ _ i₂ _ _ heq
    simpa [binomMonomial] using congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) heq
  · intro m hm _
    have hdeg : m 0 + m 1 = d := by
      have h1 : m.degree = d := by
        rw [Finsupp.degree_eq_weight_one]; exact hP (MvPolynomial.mem_support_iff.mp hm)
      have h2 : (binomMonomial (m 0) (m 1)).degree = m.degree := by rw [← eq_binomMonomial m]
      rw [binomMonomial_degree] at h2; omega
    have hsub : d - m 0 = m 1 := by omega
    refine ⟨m 0, Finset.mem_range.mpr (by omega), ?_, by rw [hsub, ← eq_binomMonomial m]⟩
    intro hzero
    rw [hsub, ← eq_binomMonomial m] at hzero
    exact (MvPolynomial.mem_support_iff.mp hm) (MvPolynomial.monomial_eq_zero.mp hzero)
  · intros; rfl

private lemma homogeneous_mem_span_koszul_of_regular {a b : R}
    (ha : Function.Injective (a * · : R → R))
    (hb : Function.Injective
      ((Ideal.Quotient.mk (Ideal.span {a}) b * ·) :
        R ⧸ Ideal.span {a} → R ⧸ Ideal.span {a})) :
    ∀ (d : ℕ) {P : MvPolynomial (Fin 2) R}, P.IsHomogeneous d →
      pairEval a b P = 0 → P ∈ Ideal.span {koszulLinearForm a b}
  | 0, P, hP, hker => by
    have hsum := homogeneous_fin_two_sum_eq hP
    rw [Finset.sum_range_one, Nat.sub_zero, pow_zero, pow_zero, mul_one, mul_one] at hsum
    have haeval : MvPolynomial.aeval (pairGenerator a b) P = 0 :=
      (mvPolynomialEval_eq_zero_iff_aeval_eq_zero _ _ hP).mp hker
    rw [hsum, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at haeval
    rw [hsum, haeval, map_zero]; exact zero_mem _
  | d + 1, P, hP, hker => by
    let c : ℕ → R := fun i ↦ P.coeff (binomMonomial i (d + 1 - i))
    have hsum : P = ∑ i ∈ Finset.range (d + 2),
        MvPolynomial.C (c i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d + 1 - i) :=
      homogeneous_fin_two_sum_eq hP
    have haeval : MvPolynomial.aeval (pairGenerator a b) P = 0 :=
      (mvPolynomialEval_eq_zero_iff_aeval_eq_zero _ _ hP).mp hker
    have heval_sum : ∑ i ∈ Finset.range (d + 2), c i * a ^ i * b ^ (d + 1 - i) = 0 := by
      rw [← haeval, hsum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_mul, map_pow, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        MvPolynomial.aeval_X, pairGenerator_zero, pairGenerator_one]
    have hc0_mem : c 0 ∈ Ideal.span {a} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      let qmk := Ideal.Quotient.mk (Ideal.span {a})
      have hq : qmk (∑ i ∈ Finset.range (d + 2), c i * a ^ i * b ^ (d + 1 - i)) = 0 := by
        rw [heval_sum, map_zero]
      rw [Finset.sum_range_succ', map_add] at hq
      have htail : qmk (∑ k ∈ Finset.range (d + 1),
          c (k + 1) * a ^ (k + 1) * b ^ (d + 1 - (k + 1))) = 0 := by
        rw [map_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        have ha0 : qmk a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
        simp only [pow_succ', map_mul, ha0, zero_mul, mul_zero]
      rw [htail, zero_add, pow_zero, mul_one, Nat.sub_zero, map_mul, map_pow, mul_comm] at hq
      exact IsLeftRegular.pow (d + 1) hb (by simpa only [mul_zero] using hq)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hc0_mem
    have hc0 : c 0 = r * a := hr.symm
    let tailSum : MvPolynomial (Fin 2) R :=
      ∑ k ∈ Finset.range d,
        MvPolynomial.C (c (k + 2)) * MvPolynomial.X 0 ^ (k + 1) * MvPolynomial.X 1 ^ (d - 1 - k)
    let Q : MvPolynomial (Fin 2) R :=
      MvPolynomial.C (c 1 + r * b) * MvPolynomial.X 1 ^ d + tailSum
    have htail_eq :
        (∑ k ∈ Finset.range d,
          MvPolynomial.C (c (k + 1 + 1)) * MvPolynomial.X 0 ^ (k + 1 + 1) *
            MvPolynomial.X 1 ^ (d + 1 - (k + 1 + 1))) =
        MvPolynomial.X 0 * tailSum := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : d + 1 - (k + 1 + 1) = d - 1 - k := by omega
      have hk2 : k + 1 + 1 = k + 2 := rfl
      rw [hsub, hk2, pow_succ' _ (k + 1)]; ring
    have hP_split : P = MvPolynomial.X 0 * tailSum +
        MvPolynomial.C (c 1) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ d +
        MvPolynomial.C (c 0) * MvPolynomial.X 1 ^ (d + 1) := by
      rw [hsum, Finset.sum_range_succ', Finset.sum_range_succ', htail_eq]
      have hsub1 : d + 1 - (0 + 1) = d := by omega
      have hsub0 : d + 1 - 0 = d + 1 := rfl
      rw [hsub1, hsub0, zero_add, pow_one, pow_zero]; ring
    have hPQ : P + MvPolynomial.C r * MvPolynomial.X 1 ^ d * koszulLinearForm a b =
        MvPolynomial.X 0 * Q := by
      rw [hP_split, pow_succ' _ d]
      simp only [Q, koszulLinearForm_def, hc0, MvPolynomial.C_mul, MvPolynomial.C_add]; ring
    have hQ_hom : Q.IsHomogeneous d := by
      refine (MvPolynomial.isHomogeneous_C_mul_X_pow (c 1 + r * b) 1 d).add
        (MvPolynomial.IsHomogeneous.sum _ _ d fun k hk ↦ ?_)
      have hk_lt : k < d := Finset.mem_range.mp hk
      have hdeg : (k + 1) + (d - 1 - k) = d := by omega
      have hterm : (MvPolynomial.C (c (k + 2)) * MvPolynomial.X 0 ^ (k + 1) *
          MvPolynomial.X (1 : Fin 2) ^ (d - 1 - k)).IsHomogeneous
          ((k + 1) + (d - 1 - k)) :=
        (MvPolynomial.isHomogeneous_C_mul_X_pow (c (k + 2)) (0 : Fin 2) (k + 1)).mul
          (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) (d - 1 - k))
      rwa [hdeg] at hterm
    have hQ_ker : pairEval a b Q = 0 := by
      rw [pairEval_def, mvPolynomialEval_eq_zero_iff_aeval_eq_zero _ _ hQ_hom]
      apply ha
      have haeval_PQ := congr_arg (MvPolynomial.aeval (pairGenerator a b)) hPQ
      have hkosz_aeval : MvPolynomial.aeval (pairGenerator a b) (koszulLinearForm a b) = 0 :=
        (mvPolynomialEval_eq_zero_iff_aeval_eq_zero _ _ (koszulLinearForm_isHomogeneous a b)).mp
          (pairEval_koszulLinearForm a b)
      simpa only [map_add, map_mul, haeval, hkosz_aeval, mul_zero, add_zero, MvPolynomial.aeval_X,
        pairGenerator_zero] using haeval_PQ.symm
    have hQ_mem := homogeneous_mem_span_koszul_of_regular ha hb d hQ_hom hQ_ker
    rw [eq_sub_of_add_eq hPQ]
    exact sub_mem (Ideal.mul_mem_left _ _ hQ_mem)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

/-- **Koszul Rees kernel theorem for length-`2` regular sequences**: if multiplication by `a` on `R`
is injective and multiplication by `b̄` on `R ⧸ Ideal.span {a}` is injective, then
`RingHom.ker (reesAlgebra.pairEval a b) = Ideal.span {C b * X 0 - C a * X 1}`. -/
theorem ker_pairEval_eq_span_koszulLinearForm {a b : R}
    (ha : Function.Injective (a * · : R → R))
    (hb : Function.Injective
      ((Ideal.Quotient.mk (Ideal.span {a}) b * ·) :
        R ⧸ Ideal.span {a} → R ⧸ Ideal.span {a})) :
    RingHom.ker
        (pairEval a b : MvPolynomial (Fin 2) R →+* reesAlgebra (Ideal.span ({a, b} : Set R))) =
      Ideal.span {koszulLinearForm a b} := by
  refine le_antisymm (fun P hP ↦ ?_) (span_koszulLinearForm_le_ker_pairEval a b)
  rw [← MvPolynomial.sum_homogeneousComponent P]
  refine Ideal.sum_mem _ fun d _ ↦ ?_
  have hd_hom := MvPolynomial.homogeneousComponent_isHomogeneous d P
  refine homogeneous_mem_span_koszul_of_regular ha hb d hd_hom ?_
  have hsum_zero : ∑ i ∈ Finset.range (P.totalDegree + 1),
      (pairEval a b (MvPolynomial.homogeneousComponent i P) : R[X]) = 0 := by
    rw [← AddSubmonoidClass.coe_finsetSum, ← map_sum, MvPolynomial.sum_homogeneousComponent]
    exact congr_arg Subtype.val (RingHom.mem_ker.mp hP)
  have hcoeff := (map_sum (Polynomial.lcoeff R d) _ _).symm.trans
    (congr_arg (Polynomial.lcoeff R d) hsum_zero)
  simp only [Polynomial.lcoeff_apply, map_zero] at hcoeff
  by_cases hd_le : d < P.totalDegree + 1
  · rw [Finset.sum_eq_single d] at hcoeff
    · rw [pairEval_def, coe_mvPolynomialEval_of_isHomogeneous _ _ hd_hom, coeff_monomial_same]
        at hcoeff
      exact (mvPolynomialEval_eq_zero_iff_aeval_eq_zero _ _ hd_hom).mpr hcoeff
    · intro i _ hid
      rw [pairEval_def,
        coe_mvPolynomialEval_of_isHomogeneous _ _
          (MvPolynomial.homogeneousComponent_isHomogeneous i P),
        coeff_monomial_of_ne _ hid.symm]
    · intro hd_not; exact False.elim (hd_not (Finset.mem_range.mpr hd_le))
  · rw [MvPolynomial.homogeneousComponent_eq_zero d P (by omega), map_zero]

/-- **Koszul quotient presentation of the Rees algebra of a length-`2` regular sequence**:
`(MvPolynomial (Fin 2) R ⧸ Ideal.span {C b * X 0 - C a * X 1}) ≃ₐ[R]
reesAlgebra (Ideal.span {a, b})`. -/
noncomputable def quotientKoszulEquiv {a b : R}
    (ha : Function.Injective (a * · : R → R))
    (hb : Function.Injective
      ((Ideal.Quotient.mk (Ideal.span {a}) b * ·) :
        R ⧸ Ideal.span {a} → R ⧸ Ideal.span {a})) :
    (MvPolynomial (Fin 2) R ⧸ Ideal.span {koszulLinearForm a b}) ≃ₐ[R]
      reesAlgebra (Ideal.span ({a, b} : Set R)) :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ (Ideal.span {koszulLinearForm a b}) (pairEval a b)
      (fun _ h ↦ span_koszulLinearForm_le_ker_pairEval a b h))
    ⟨by
      rw [injective_iff_map_eq_zero]
      refine fun q hq ↦ Submodule.Quotient.induction_on _ q (fun P hP ↦ ?_) hq
      rw [Submodule.Quotient.mk_eq_zero, ← ker_pairEval_eq_span_koszulLinearForm ha hb]
      exact hP,
     fun f ↦ by obtain ⟨P, rfl⟩ := pairEval_surjective a b f; exact ⟨Ideal.Quotient.mk _ P, rfl⟩⟩

theorem quotientKoszulEquiv_def {a b : R}
    (ha : Function.Injective (a * · : R → R))
    (hb : Function.Injective
      ((Ideal.Quotient.mk (Ideal.span {a}) b * ·) :
        R ⧸ Ideal.span {a} → R ⧸ Ideal.span {a})) :
    (quotientKoszulEquiv ha hb).toAlgHom =
      Ideal.Quotient.liftₐ (Ideal.span {koszulLinearForm a b}) (pairEval a b)
        (fun _ h ↦ span_koszulLinearForm_le_ker_pairEval a b h) := (rfl)

@[simp, grind =] theorem quotientKoszulEquiv_mk {a b : R}
    (ha : Function.Injective (a * · : R → R))
    (hb : Function.Injective
      ((Ideal.Quotient.mk (Ideal.span {a}) b * ·) :
        R ⧸ Ideal.span {a} → R ⧸ Ideal.span {a}))
    (P : MvPolynomial (Fin 2) R) :
    quotientKoszulEquiv ha hb (Ideal.Quotient.mk (Ideal.span {koszulLinearForm a b}) P) =
      pairEval a b P :=
  AlgEquiv.ofBijective_apply _ _ (Ideal.Quotient.mk _ P)

end RegularSequenceTwo

end reesAlgebra

namespace Ideal

/-- If `(a, b)` is a regular sequence in `R`, then `Ideal.span {a, b}` is of linear type. -/
theorem isLinearType_span_pair_of_regular {R : Type*} [CommRing R] {a b : R}
    (ha : Function.Injective (a * · : R → R))
    (hb : Function.Injective
      ((Ideal.Quotient.mk (Ideal.span {a}) b * ·) :
        R ⧸ Ideal.span {a} → R ⧸ Ideal.span {a})) :
    (Ideal.span ({a, b} : Set R)).IsLinearType := by
  rw [isLinearType_iff_ker_mvPolynomialEval_eq_linearSyzygyIdeal
    (reesAlgebra.pairGenerator_mem_span a b) (reesAlgebra.span_range_pairGenerator a b)]
  refine le_antisymm ?_ (reesAlgebra.linearSyzygyIdeal_le_ker_mvPolynomialEval _ _)
  rw [← reesAlgebra.pairEval_def, reesAlgebra.ker_pairEval_eq_span_koszulLinearForm ha hb,
    Ideal.span_le, Set.singleton_subset_iff]
  exact reesAlgebra.koszulLinearForm_mem_linearSyzygyIdeal a b

end Ideal

section PositiveWitnesses

namespace Ideal

/-- In `ℤ`, the nonzero proper principal ideal `Ideal.span {(2 : ℤ)}` is of linear type. -/
theorem isLinearType_span_two_int : (Ideal.span {(2 : ℤ)}).IsLinearType :=
  isLinearType_span_singleton_of_mul_injective (mul_right_injective₀ (by decide : (2 : ℤ) ≠ 0))

/-- Over `ℤ`, there exists a nonzero proper ideal of linear type. -/
theorem exists_isLinearType_int :
    ∃ I : Ideal ℤ, I ≠ ⊥ ∧ I ≠ ⊤ ∧ I.IsLinearType := by
  refine ⟨Ideal.span {(2 : ℤ)}, ?_, ?_, isLinearType_span_two_int⟩
  · intro hbot
    exact (by decide : (2 : ℤ) ≠ 0)
      (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self (2 : ℤ)))
  · intro htop
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    omega

private noncomputable def killZeroAlgHom :
    MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval ![0, MvPolynomial.X 1]

private lemma killZeroAlgHom_monomial (d : Fin 2 →₀ ℕ) (c : ℤ) :
    killZeroAlgHom (MvPolynomial.monomial d c) =
      if d 0 = 0 then MvPolynomial.monomial d c else 0 := by
  have hd_eq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
    ext i; fin_cases i <;> simp
  have hmon : MvPolynomial.monomial d c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
    rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, ← hd_eq]
  rw [hmon, killZeroAlgHom, map_mul, map_mul, map_pow, map_pow, MvPolynomial.aeval_C,
    ← MvPolynomial.C_eq_algebraMap, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  split_ifs with hd0
  · rw [hd0, pow_zero, pow_zero]
  · rw [zero_pow hd0, mul_zero, zero_mul]

private lemma killZeroAlgHom_ker_eq_span_X_zero :
    RingHom.ker (killZeroAlgHom : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℤ) =
      Ideal.span {MvPolynomial.X (0 : Fin 2)} := by
  refine le_antisymm (fun p hp ↦ ?_) ?_
  · rw [← p.support_sum_monomial_coeff]
    refine Ideal.sum_mem _ fun m _ ↦ ?_
    by_cases hm0 : m 0 = 0
    · have hp_kill : (killZeroAlgHom p).coeff m = p.coeff m := by
        conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum, MvPolynomial.coeff_sum]
        conv_rhs => rw [← p.support_sum_monomial_coeff, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [killZeroAlgHom_monomial]
        split_ifs with hd0
        · rfl
        · rw [AddMonoidAlgebra.coeff_zero, zero_apply, MvPolynomial.coeff_monomial,
            eq_comm, ite_eq_right_iff]
          exact fun hdm ↦ False.elim (hd0 (hdm ▸ hm0))
      have hzero : p.coeff m = 0 := by
        have hp0 : killZeroAlgHom p = 0 := hp
        rw [← hp_kill, hp0, AddMonoidAlgebra.coeff_zero, zero_apply]
      rw [hzero, map_zero]; exact zero_mem _
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have hm_eq : m = Finsupp.single 0 1 + (Finsupp.single 0 k + Finsupp.single 1 (m 1)) := by
        ext i; fin_cases i <;> simp [hk, add_comm 1 k]
      have hfac : MvPolynomial.monomial m (p.coeff m) =
          MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 (m 1)) (p.coeff m) *
            MvPolynomial.X 0 := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_comm, ← hm_eq]
      rw [hfac]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    change killZeroAlgHom (MvPolynomial.X 0) = 0
    simp [killZeroAlgHom]

/-- In `MvPolynomial (Fin 2) ℤ`, `Ideal.span {X 0, X 1}` is of linear type. -/
theorem isLinearType_span_X_pair_mvPolynomial :
    (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} :
        Set (MvPolynomial (Fin 2) ℤ))).IsLinearType := by
  refine isLinearType_span_pair_of_regular (MvPolynomial.isRegular_X (n := (0 : Fin 2))).left ?_
  intro q₁ q₂ hq
  refine Submodule.Quotient.induction_on _ q₁ (fun p₁ ↦ ?_) hq
  refine Submodule.Quotient.induction_on _ q₂ (fun p₂ hp ↦ ?_)
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ at hp
  rw [Ideal.Quotient.eq, ← killZeroAlgHom_ker_eq_span_X_zero, RingHom.mem_ker, RingHom.coe_coe,
    map_sub, map_mul, map_mul] at hp
  have hX1 : killZeroAlgHom (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [killZeroAlgHom]
  rw [hX1, sub_eq_zero] at hp
  have hp_eq := (MvPolynomial.isRegular_X (n := (1 : Fin 2))).left hp
  exact Ideal.Quotient.eq.mpr
    (killZeroAlgHom_ker_eq_span_X_zero ▸
      RingHom.mem_ker.mpr (by rw [RingHom.coe_coe, map_sub, hp_eq, sub_self]))

end Ideal

end PositiveWitnesses

section TorsionObstruction

namespace reesAlgebra

/-- Single-generator family `fun _ : Unit ↦ (2 : ZMod 4)` for `Ideal.span {(2 : ZMod 4)}`. -/
def zmodFourTwoGen : Unit → ZMod 4 := fun _ ↦ 2

theorem zmodFourTwoGen_def : zmodFourTwoGen = fun _ : Unit ↦ (2 : ZMod 4) := (rfl)

/-- Membership witness `zmodFourTwoGen i ∈ Ideal.span {(2 : ZMod 4)}`. -/
theorem zmodFourTwoGen_mem (i : Unit) : zmodFourTwoGen i ∈ Ideal.span {(2 : ZMod 4)} :=
  Ideal.mem_span_singleton_self (2 : ZMod 4)

/-- `zmodFourTwoGen` spans `Ideal.span {(2 : ZMod 4)}`. -/
theorem span_range_zmodFourTwoGen :
    Ideal.span (Set.range zmodFourTwoGen) = Ideal.span {(2 : ZMod 4)} := by
  rw [zmodFourTwoGen_def, Set.range_const]

/-- In `MvPolynomial Unit (ZMod 4)`, `X () ^ 2` lies in `RingHom.ker (mvPolynomialEval ...)`. -/
theorem X_sq_mem_ker_zmodFourTwo :
    (MvPolynomial.X () ^ 2 : MvPolynomial Unit (ZMod 4)) ∈
      RingHom.ker (mvPolynomialEval zmodFourTwoGen zmodFourTwoGen_mem :
        MvPolynomial Unit (ZMod 4) →+* reesAlgebra (Ideal.span {(2 : ZMod 4)})) := by
  change mvPolynomialEval zmodFourTwoGen zmodFourTwoGen_mem (MvPolynomial.X () ^ 2) = 0
  rw [mvPolynomialEval_eq_zero_iff_aeval_eq_zero _ _ (MvPolynomial.isHomogeneous_X_pow () 2),
    map_pow, MvPolynomial.aeval_X, zmodFourTwoGen_def]
  decide

private lemma zmod_four_exists_eq_two_mul {c : ZMod 4} (hc : c * 2 = 0) :
    ∃ k : ZMod 4, c = k * 2 := by revert c hc; decide

/-- For the single generator `2` of `Ideal.span {(2 : ZMod 4)}`, the linear-syzygy ideal in
`MvPolynomial Unit (ZMod 4)` equals `Ideal.span {C 2 * X ()}`. -/
theorem linearSyzygyIdeal_zmodFourTwo_eq_span :
    linearSyzygyIdeal zmodFourTwoGen zmodFourTwoGen_mem =
      Ideal.span {MvPolynomial.C (2 : ZMod 4) * MvPolynomial.X ()} := by
  refine le_antisymm ?_ ?_
  · rw [linearSyzygyIdeal_eq_span_aeval, Ideal.span_le]
    rintro L ⟨hL, haeval⟩
    have hsupp : L = MvPolynomial.C (L.coeff (Finsupp.single () 1)) * MvPolynomial.X () := by
      ext m
      obtain ⟨k, rfl⟩ : ∃ k, m = Finsupp.single () k :=
        ⟨m (), Finsupp.ext fun u ↦ by cases u; simp⟩
      rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with hk
      · rw [hk]
      · exact hL.coeff_eq_zero (by rw [Finsupp.degree_single]; exact fun hk1 ↦ hk (by rw [hk1]))
    rw [hsupp, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      MvPolynomial.aeval_X, zmodFourTwoGen_def] at haeval
    obtain ⟨k, hk⟩ := zmod_four_exists_eq_two_mul haeval
    rw [hsupp, hk, map_mul, mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    refine mem_linearSyzygyIdeal_of_isHomogeneous_one
      (MvPolynomial.isHomogeneous_C_mul_X (2 : ZMod 4) ()) ?_
    rw [mvPolynomialEval_eq_zero_iff_aeval_eq_zero _ _
        (MvPolynomial.isHomogeneous_C_mul_X (2 : ZMod 4) ()),
      map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      MvPolynomial.aeval_X, zmodFourTwoGen_def]
    decide

/-- In `MvPolynomial Unit (ZMod 4)`, `X () ^ 2` does not lie in `linearSyzygyIdeal` for `2`. -/
theorem X_sq_notMem_linearSyzygyIdeal_zmodFourTwo :
    (MvPolynomial.X () ^ 2 : MvPolynomial Unit (ZMod 4)) ∉
      linearSyzygyIdeal zmodFourTwoGen zmodFourTwoGen_mem := by
  let modTwo : MvPolynomial Unit (ZMod 4) →+* MvPolynomial Unit (ZMod 2) :=
    MvPolynomial.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
  have hle : linearSyzygyIdeal zmodFourTwoGen zmodFourTwoGen_mem ≤ RingHom.ker modTwo := by
    rw [linearSyzygyIdeal_zmodFourTwo_eq_span, Ideal.span_le, Set.singleton_subset_iff,
      SetLike.mem_coe, RingHom.mem_ker, map_mul, MvPolynomial.map_C]
    have h2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0 := by decide
    rw [h2, map_zero, zero_mul]
  intro hmem
  have hzero := RingHom.mem_ker.mp (hle hmem)
  have hmod : modTwo (MvPolynomial.X () ^ 2) = MvPolynomial.monomial (Finsupp.single () 2) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.map_monomial, map_one]
  rw [hmod] at hzero
  have hcoeff := congr_arg (fun p : MvPolynomial Unit (ZMod 2) ↦ p.coeff (Finsupp.single () 2))
    hzero
  rw [MvPolynomial.coeff_monomial, ite_eq_left rfl] at hcoeff
  exact one_ne_zero hcoeff

end reesAlgebra

namespace Ideal

/-- **Torsion obstruction**: in `ZMod 4`, `Ideal.span {(2 : ZMod 4)}` is not of linear type. -/
theorem not_isLinearType_span_two_zmod_four : ¬ (Ideal.span {(2 : ZMod 4)}).IsLinearType := by
  rw [isLinearType_iff_ker_mvPolynomialEval_eq_linearSyzygyIdeal
    reesAlgebra.zmodFourTwoGen_mem reesAlgebra.span_range_zmodFourTwoGen]
  exact fun heq ↦ reesAlgebra.X_sq_notMem_linearSyzygyIdeal_zmodFourTwo
    (heq ▸ reesAlgebra.X_sq_mem_ker_zmodFourTwo)

private lemma zmod_four_one_ne_two_mul : ∀ c : ZMod 4, (1 : ZMod 4) ≠ 2 * c := by decide

/-- In `ZMod 4`, there exists a nonzero proper ideal that is not of linear type. -/
theorem exists_not_isLinearType_zmod_four :
    ∃ I : Ideal (ZMod 4), I ≠ ⊥ ∧ I ≠ ⊤ ∧ ¬ I.IsLinearType := by
  refine ⟨Ideal.span {(2 : ZMod 4)}, ?_, ?_, not_isLinearType_span_two_zmod_four⟩
  · intro hbot
    have h2 : (2 : ZMod 4) = 0 :=
      Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self (2 : ZMod 4))
    exact (by decide : (2 : ZMod 4) ≠ 0) h2
  · intro htop
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : (1 : ZMod 4) ∈ _)
    exact zmod_four_one_ne_two_mul c hc

end Ideal

end TorsionObstruction

section VeroneseObstruction

namespace reesAlgebra

/-- The three quadratic Veronese monomials `![X 0 ^ 2, X 0 * X 1, X 1 ^ 2]` in
`MvPolynomial (Fin 2) ℤ`. -/
noncomputable def veroneseGenerators : Fin 3 → MvPolynomial (Fin 2) ℤ :=
  ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2]

theorem veroneseGenerators_def :
    veroneseGenerators =
      ![(MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℤ),
        MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2] := (rfl)

/-- The quadratic Veronese ideal `Ideal.span (Set.range veroneseGenerators)` in
`MvPolynomial (Fin 2) ℤ`. -/
noncomputable def veroneseIdeal : Ideal (MvPolynomial (Fin 2) ℤ) :=
  Ideal.span (Set.range veroneseGenerators)

theorem veroneseIdeal_def : veroneseIdeal = Ideal.span (Set.range veroneseGenerators) := (rfl)

/-- Explicit 3-generator presentation of `reesAlgebra.veroneseIdeal`. -/
theorem veroneseIdeal_eq_span :
    veroneseIdeal =
      Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1,
        MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℤ)) := by
  rw [veroneseIdeal_def]; congr 1; ext f; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [veroneseGenerators]
  · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- `reesAlgebra.veroneseIdeal` equals the square of `Ideal.span {X 0, X 1}` in
`MvPolynomial (Fin 2) ℤ`. -/
theorem veroneseIdeal_eq_span_pair_sq :
    veroneseIdeal =
      Ideal.span ({MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1} :
        Set (MvPolynomial (Fin 2) ℤ)) ^ 2 := by
  rw [veroneseIdeal_eq_span, sq (Ideal.span _), Ideal.span_mul_span]
  congr 1; ext f; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_mul]; constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨MvPolynomial.X 0, Or.inl rfl, MvPolynomial.X 0, Or.inl rfl, (sq _).symm⟩
    · exact ⟨MvPolynomial.X 0, Or.inl rfl, MvPolynomial.X 1, Or.inr rfl, rfl⟩
    · exact ⟨MvPolynomial.X 1, Or.inr rfl, MvPolynomial.X 1, Or.inr rfl, (sq _).symm⟩
  · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
    exacts [Or.inl (sq _).symm, Or.inr (Or.inl rfl), Or.inr (Or.inl (mul_comm _ _)),
      Or.inr (Or.inr (sq _).symm)]

/-- Membership witness `veroneseGenerators i ∈ veroneseIdeal`. -/
theorem veroneseGenerators_mem (i : Fin 3) : veroneseGenerators i ∈ veroneseIdeal :=
  Ideal.subset_span ⟨i, rfl⟩

/-- The quadratic Veronese relation `X 0 * X 2 - X 1 ^ 2` in
`MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℤ)`. -/
noncomputable def veroneseQuadric : MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℤ) :=
  MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2

theorem veroneseQuadric_def :
    veroneseQuadric =
      (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 :
        MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℤ)) := (rfl)

/-- `reesAlgebra.veroneseQuadric` lies in `RingHom.ker (mvPolynomialEval veroneseGenerators _)`. -/
theorem veroneseQuadric_mem_ker :
    veroneseQuadric ∈
      RingHom.ker (mvPolynomialEval veroneseGenerators veroneseGenerators_mem :
        MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℤ) →+* reesAlgebra veroneseIdeal) := by
  have hhom : veroneseQuadric.IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_X _ (0 : Fin 3)).mul
      (MvPolynomial.isHomogeneous_X _ (2 : Fin 3))).sub
      (MvPolynomial.isHomogeneous_X_pow (1 : Fin 3) 2)
  change mvPolynomialEval veroneseGenerators veroneseGenerators_mem veroneseQuadric = 0
  rw [mvPolynomialEval_eq_zero_iff_aeval_eq_zero _ _ hhom, veroneseQuadric_def]
  simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, veroneseGenerators,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

private lemma linear_degree_one_decomp {S : Type*} [CommRing S] {L : MvPolynomial (Fin 3) S}
    (hL : L.IsHomogeneous 1) :
    L = ∑ i : Fin 3, MvPolynomial.C (L.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
  ext m; rw [MvPolynomial.coeff_sum]
  by_cases hm : m.degree = 1
  · have hsupp : ∃ i : Fin 3, m = Finsupp.single i 1 := by
      have hd : m.degree = ∑ i : Fin 3, m i := by
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype]
        exacts [by simp, fun _ ↦ rfl]
      rw [Fin.sum_univ_three] at hd
      rcases (by omega : (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 0) ∨
          (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1)) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      exacts [⟨0, by ext j; fin_cases j <;> simp [h0, h1, h2]⟩,
        ⟨1, by ext j; fin_cases j <;> simp [h0, h1, h2]⟩,
        ⟨2, by ext j; fin_cases j <;> simp [h0, h1, h2]⟩]
    obtain ⟨i₀, rfl⟩ := hsupp
    rw [Finset.sum_eq_single i₀]
    · rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro j _ hji
      rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro heq
      have h1 := congr_arg (fun d : Fin 3 →₀ ℕ ↦ d j) heq
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hji] at h1
      exact False.elim (zero_ne_one h1)
    · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
  · rw [hL.coeff_eq_zero hm]; symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
    rintro rfl; exact False.elim (hm (Finsupp.degree_single i 1))

private lemma coeff_mul_monomial_one_eq {p : MvPolynomial (Fin 2) ℤ} {d e : Fin 2 →₀ ℕ} :
    (p * MvPolynomial.monomial d 1).coeff e = if d ≤ e then p.coeff (e - d) else 0 := by
  rw [mul_comm, MvPolynomial.coeff_monomial_mul', ite_congr rfl (fun _ ↦ one_mul _) (fun _ ↦ rfl)]

private lemma veronese_syzygy_const_zero {f : Fin 3 → MvPolynomial (Fin 2) ℤ}
    (hrel : f 0 * MvPolynomial.X 0 ^ 2 + f 1 * (MvPolynomial.X 0 * MvPolynomial.X 1) +
      f 2 * MvPolynomial.X 1 ^ 2 = 0) :
    (f 0).coeff 0 = 0 ∧ (f 1).coeff 0 = 0 ∧ (f 2).coeff 0 = 0 := by
  let d20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let d11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let d02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  have hm0 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial d20 1 :=
    MvPolynomial.X_pow_eq_monomial
  have hm1 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial d11 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hm2 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial d02 1 :=
    MvPolynomial.X_pow_eq_monomial
  rw [hm0, hm1, hm2] at hrel
  have hc20 := congr_arg (fun p : MvPolynomial (Fin 2) ℤ ↦ p.coeff d20) hrel
  have hc11 := congr_arg (fun p : MvPolynomial (Fin 2) ℤ ↦ p.coeff d11) hrel
  have hc02 := congr_arg (fun p : MvPolynomial (Fin 2) ℤ ↦ p.coeff d02) hrel
  have hn1 : ¬ d11 ≤ d20 := fun h ↦ by have := h 1; simp [d11, d20] at this
  have hn2 : ¬ d02 ≤ d20 := fun h ↦ by have := h 1; simp [d02, d20] at this
  have hn3 : ¬ d20 ≤ d11 := fun h ↦ by have := h 0; simp [d20, d11] at this
  have hn4 : ¬ d02 ≤ d11 := fun h ↦ by have := h 1; simp [d02, d11] at this
  have hn5 : ¬ d20 ≤ d02 := fun h ↦ by have := h 0; simp [d20, d02] at this
  have hn6 : ¬ d11 ≤ d02 := fun h ↦ by have := h 0; simp [d11, d02] at this
  rw [AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_add, add_apply,
    coeff_mul_monomial_one_eq, coeff_mul_monomial_one_eq, coeff_mul_monomial_one_eq,
    ite_eq_left le_rfl, ite_eq_right hn1, ite_eq_right hn2, tsub_self] at hc20
  rw [AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_add, add_apply,
    coeff_mul_monomial_one_eq, coeff_mul_monomial_one_eq, coeff_mul_monomial_one_eq,
    ite_eq_right hn3, ite_eq_left le_rfl, ite_eq_right hn4, tsub_self] at hc11
  rw [AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_add, add_apply,
    coeff_mul_monomial_one_eq, coeff_mul_monomial_one_eq, coeff_mul_monomial_one_eq,
    ite_eq_right hn5, ite_eq_right hn6, ite_eq_left le_rfl, tsub_self] at hc02
  change (f 0).coeff 0 + 0 + 0 = 0 at hc20
  change 0 + (f 1).coeff 0 + 0 = 0 at hc11
  change 0 + 0 + (f 2).coeff 0 = 0 at hc02
  exact ⟨by omega, by omega, by omega⟩

/-- `reesAlgebra.veroneseQuadric` does not belong to `linearSyzygyIdeal veroneseGenerators _`. -/
theorem veroneseQuadric_notMem_linearSyzygyIdeal :
    veroneseQuadric ∉ linearSyzygyIdeal veroneseGenerators veroneseGenerators_mem := by
  let augCoeff : MvPolynomial (Fin 2) ℤ →+* ℤ := MvPolynomial.constantCoeff
  let ε : MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℤ) →+* MvPolynomial (Fin 3) ℤ :=
    MvPolynomial.map augCoeff
  have haug_zero : ∀ p : MvPolynomial (Fin 2) ℤ, augCoeff p = p.coeff 0 :=
    MvPolynomial.constantCoeff_eq
  have hle : linearSyzygyIdeal veroneseGenerators veroneseGenerators_mem ≤ RingHom.ker ε := by
    rw [linearSyzygyIdeal_eq_span_aeval, Ideal.span_le]
    rintro L ⟨hL, haeval⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    let f : Fin 3 → MvPolynomial (Fin 2) ℤ := fun i ↦ L.coeff (Finsupp.single i 1)
    have hL_eq : L = ∑ i : Fin 3, MvPolynomial.C (f i) * MvPolynomial.X i :=
      linear_degree_one_decomp hL
    have hrel : f 0 * MvPolynomial.X 0 ^ 2 + f 1 * (MvPolynomial.X 0 * MvPolynomial.X 1) +
        f 2 * MvPolynomial.X 1 ^ 2 = 0 := by
      rw [hL_eq, Fin.sum_univ_three] at haeval
      simpa only [map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        MvPolynomial.aeval_X, veroneseGenerators, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using haeval
    obtain ⟨hf0, hf1, hf2⟩ := veronese_syzygy_const_zero hrel
    rw [hL_eq, Fin.sum_univ_three]
    simp only [ε, map_add, map_mul, MvPolynomial.map_C, haug_zero, hf0, hf1, hf2, map_zero,
      zero_mul, add_zero]
  intro hmem
  let d02 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  have hzero := RingHom.mem_ker.mp (hle hmem)
  have heps : ε veroneseQuadric = MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 := by
    rw [veroneseQuadric_def]; simp only [ε, map_sub, map_mul, map_pow, MvPolynomial.map_X]
  rw [heps] at hzero
  have hcoeff := congr_arg (fun p : MvPolynomial (Fin 3) ℤ ↦ p.coeff d02) hzero
  rw [AddMonoidAlgebra.coeff_sub, sub_apply] at hcoeff
  have h1 : (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ).coeff d02 = 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]
  have h2 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℤ).coeff d02 = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq; have h0 := congr_arg (fun d : Fin 3 →₀ ℕ ↦ d 0) heq; simp [d02] at h0
  change (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ).coeff d02 -
    (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℤ).coeff d02 = 0 at hcoeff
  rw [h1, h2] at hcoeff
  omega

end reesAlgebra

namespace Ideal

/-- **Quadratic Veronese obstruction in an integral domain**: in `MvPolynomial (Fin 2) ℤ`, the
ideal `Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 2}` is not of linear type. -/
theorem not_isLinearType_veronese_mvPolynomial :
    ¬ (Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1,
        MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℤ))).IsLinearType := by
  rw [← reesAlgebra.veroneseIdeal_eq_span,
    isLinearType_iff_ker_mvPolynomialEval_eq_linearSyzygyIdeal
      reesAlgebra.veroneseGenerators_mem reesAlgebra.veroneseIdeal_def]
  exact fun heq ↦ reesAlgebra.veroneseQuadric_notMem_linearSyzygyIdeal
    (heq ▸ reesAlgebra.veroneseQuadric_mem_ker)

/-- Over the polynomial integral domain `MvPolynomial (Fin 2) ℤ`, there exists a nonzero proper
ideal that is not of linear type. -/
theorem exists_not_isLinearType_domain :
    ∃ I : Ideal (MvPolynomial (Fin 2) ℤ), I ≠ ⊥ ∧ I ≠ ⊤ ∧ ¬ I.IsLinearType := by
  refine ⟨reesAlgebra.veroneseIdeal, ?_, ?_, ?_⟩
  · intro hbot
    have hzero : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) = 0 :=
      Ideal.mem_bot.mp (hbot ▸ reesAlgebra.veroneseGenerators_mem 0)
    have hc := congr_arg (fun p : MvPolynomial (Fin 2) ℤ ↦ p.coeff (Finsupp.single 0 2)) hzero
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl] at hc
    exact one_ne_zero hc
  · intro htop
    have h1_mem : (1 : MvPolynomial (Fin 2) ℤ) ∈ reesAlgebra.veroneseIdeal :=
      htop.symm ▸ Submodule.mem_top
    have hle : reesAlgebra.veroneseIdeal ≤
        RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℤ →+* ℤ) := by
      rw [reesAlgebra.veroneseIdeal_eq_span, Ideal.span_le]
      rintro f (rfl | rfl | rfl) <;> simp [RingHom.mem_ker]
    have h10 := RingHom.mem_ker.mp (hle h1_mem)
    rw [map_one] at h10; exact one_ne_zero h10
  · rw [reesAlgebra.veroneseIdeal_eq_span]; exact not_isLinearType_veronese_mvPolynomial

end Ideal

end VeroneseObstruction
