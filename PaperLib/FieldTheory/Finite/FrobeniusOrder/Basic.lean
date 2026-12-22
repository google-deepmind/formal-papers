module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.NormalBasis
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.RingTheory.IsAdjoinRoot

/-!
# Frobenius Orders ($F_q$-Orders) of Elements and Polynomials over Finite Fields

Over a finite field $F$ of cardinality $q = |F|$, the $q$-power Frobenius endomorphism
$\phi = \mathrm{frobeniusLinearMap}\, F\, A \in \mathrm{End}_F(A)$ acts $F$-linearly on every
commutative $F$-algebra $A$. The *Frobenius order* (*$F_q$-order*) of $a \in A$ is the normalized
generator of $\mathrm{Ann}_{F[X]}(a) = \{g \in F[X] \mid g(\phi)(a) = 0\}$, and for $f \in F[X]$
the Frobenius order is $0$ when $f = 0$ and the element Frobenius order of $\overline{X}$ in
$F[X] / (f)$ otherwise (the monic $g$ of least degree with $f \mid \mathcal{L}_q(g)$).

## Main declarations

* `PaperLib.FiniteField.fqOrder`, `PaperLib.FiniteField.fqOrder_monic`,
  `PaperLib.FiniteField.fqOrder_dvd_iff`,
  `PaperLib.FiniteField.aeval_frobeniusLinearMap_fqOrder`, `PaperLib.FiniteField.fqOrder_zero`,
  `PaperLib.FiniteField.fqOrder_eq_of_minimal`, `PaperLib.FiniteField.fqOrder_of_field_ne_zero`,
  `PaperLib.FiniteField.fqOrder_dvd_X_pow_finrank_sub_one`,
  `PaperLib.FiniteField.fqOrder_eq_X_pow_finrank_sub_one_iff`,
  `PaperLib.FiniteField.natDegree_fqOrder_eq_finrank_krylovSubmodule`,
  `PaperLib.FiniteField.fqOrder_map_of_injective`,
  `PaperLib.FiniteField.fqOrder_add_of_isCoprime`,
  `PaperLib.FiniteField.fqOrder_sum_of_pairwise_coprime`: element $F_q$-orders and their properties.
* `PaperLib.Polynomial.fqOrder`, `PaperLib.Polynomial.fqOrder_zero`,
  `PaperLib.Polynomial.fqOrder_monic`, `PaperLib.Polynomial.dvd_qLinearizedMap_iff_fqOrder_dvd`,
  `PaperLib.Polynomial.dvd_qLinearizedMap_fqOrder`, `PaperLib.Polynomial.fqOrder_eq_of_minimal`,
  `PaperLib.Polynomial.gcd_qLinearizedMap`, `PaperLib.Polynomial.fqOrder_irreducible_eq`,
  `PaperLib.Polynomial.fqOrder_dvd_X_pow_natDegree_sub_one_of_irreducible`,
  `PaperLib.Polynomial.fqOrder_irreducible_pow`, `PaperLib.Polynomial.fqOrder_mul_of_isCoprime`,
  `PaperLib.Polynomial.fqOrder_prod_of_pairwise`,
  `PaperLib.Polynomial.associated_fqOrder_mul_of_minimal_const`,
  `PaperLib.Polynomial.fqOrder_eq_mul_normalize_of_minimal_const`: polynomial $F_q$-orders.
* `PaperLib.FiniteField.fqOrder_zero_galoisField_two_two`,
  `PaperLib.FiniteField.fqOrder_one_galoisField_two_two`,
  `PaperLib.FiniteField.exists_fqOrder_eq_X_sq_sub_one_galoisField_two_two`,
  `PaperLib.Polynomial.fqOrder_X_add_one_zmod_five`,
  `PaperLib.Polynomial.fqOrder_X_add_one_sq_zmod_two`,
  `PaperLib.Polynomial.not_associated_fqOrder_one_zmod_two`: concrete evaluation and sharpness
  witnesses.

## References

* Maithri K., Vadiraja Bhatta G. R., Indira K. P., Prasanna Poojary, *On \(\mathbb{F}_q\)-Order
  of Polynomials and Properties of \(r\)-Primitive and \(k\)-Normal Elements over Finite
  Fields*, arXiv:2601.09201 (2026) (source licensed under CC BY 4.0).
-/

public section

open _root_.Polynomial

/-! ### 1. Element Frobenius Order (`PaperLib.FiniteField.fqOrder`) -/

namespace PaperLib.FiniteField

open _root_.FiniteField

section Algebra

variable (F : Type*) {A : Type*} [Field F] [Finite F] [CommRing A] [Algebra F A]

/-- The $F_q$-order (Frobenius order) of an element $a \in A$ in a commutative $F$-algebra $A$
over a finite field $F$, defined as the normalized generator of the Krylov polynomial annihilator
ideal of $a$ with respect to `frobeniusLinearMap F A`. -/
noncomputable def fqOrder (a : A) : F[X] :=
  let _ := Fintype.ofFinite F
  let _ := Classical.decEq F
  normalize (Submodule.IsPrincipal.generator ((frobeniusLinearMap F A).krylovAnnihilator a))

/-- Definitional unfolding of `PaperLib.FiniteField.fqOrder`. -/
theorem fqOrder_def (a : A) : fqOrder F a =
    (let _ := Fintype.ofFinite F; let _ := Classical.decEq F
     normalize (Submodule.IsPrincipal.generator ((frobeniusLinearMap F A).krylovAnnihilator a))) :=
  by rfl

end Algebra

private lemma frobeniusLinearMap_congr_fintype {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (inst₁ inst₂ : Fintype F) :
    @frobeniusLinearMap F A _ inst₁ _ _ = @frobeniusLinearMap F A _ inst₂ _ _ := by
  ext x
  rw [@frobeniusLinearMap_apply F A _ inst₁ _ _ x, @frobeniusLinearMap_apply F A _ inst₂ _ _ x,
    ← @Nat.card_eq_fintype_card F inst₁, ← @Nat.card_eq_fintype_card F inst₂]

private lemma aeval_frobeniusLinearMap_eq_aeval_qLinearizedMap {F A : Type*} [Field F]
    [Fintype F] [CommRing A] [Algebra F A] (g : F[X]) (a : A) :
    Polynomial.aeval (frobeniusLinearMap F A) g a =
      Polynomial.aeval a (Polynomial.qLinearizedMap F (Nat.card F) g) := by
  rw [frobeniusLinearMap_def, Polynomial.aeval_qLinearizedMap_natCard_eq_frobeniusAlgHom]

private lemma monic_fqOrder_of_ne_zero {F A : Type*} [Field F] [Finite F] [CommRing A]
    [Algebra F A] {a : A} (hne : fqOrder F a ≠ 0) : (fqOrder F a).Monic := by
  let _ := Fintype.ofFinite F; let _ := Classical.decEq F
  change normalize
    (Submodule.IsPrincipal.generator ((frobeniusLinearMap F A).krylovAnnihilator a)) ≠ 0 at hne
  exact monic_normalize fun h0 ↦ hne (by rw [h0, normalize_zero])

section FintypeBase

variable {F A : Type*} [Field F] [Fintype F] [CommRing A] [Algebra F A]

/-- Divisibility characterization of `PaperLib.FiniteField.fqOrder`: `fqOrder F a ∣ g` if and only
if `g(φ)(a) = 0` for `φ = frobeniusLinearMap F A`. -/
@[simp, grind =]
theorem fqOrder_dvd_iff {a : A} {g : F[X]} :
    fqOrder F a ∣ g ↔ Polynomial.aeval (frobeniusLinearMap F A) g a = 0 := by
  classical
  rw [fqOrder_def]
  change normalize (Submodule.IsPrincipal.generator
      ((@frobeniusLinearMap F A _ (Fintype.ofFinite F) _ _).krylovAnnihilator a)) ∣ g ↔ _
  rw [frobeniusLinearMap_congr_fintype (Fintype.ofFinite F) ‹Fintype F›, normalize_dvd_iff,
    ← Submodule.IsPrincipal.mem_iff_generator_dvd, Module.End.mem_krylovAnnihilator_iff]

/-- Applying `g(frobeniusLinearMap F A)` with `g = fqOrder F a` to `a` yields `0`. -/
theorem aeval_frobeniusLinearMap_fqOrder (a : A) :
    Polynomial.aeval (frobeniusLinearMap F A) (fqOrder F a) a = 0 :=
  fqOrder_dvd_iff.mp dvd_rfl

/-- Minimal-degree uniqueness for `PaperLib.FiniteField.fqOrder`: any monic polynomial of minimal
degree among nonzero polynomials annihilating `a` under `frobeniusLinearMap F A` equals
`fqOrder F a`. -/
theorem fqOrder_eq_of_minimal {a : A} {g : F[X]} (hg_mon : g.Monic)
    (hg0 : Polynomial.aeval (frobeniusLinearMap F A) g a = 0)
    (hmin : ∀ h : F[X], h ≠ 0 → Polynomial.aeval (frobeniusLinearMap F A) h a = 0 →
      g.natDegree ≤ h.natDegree) :
    fqOrder F a = g := by
  have hdvd : fqOrder F a ∣ g := fqOrder_dvd_iff.mpr hg0
  have hne : fqOrder F a ≠ 0 := fun h0 ↦ hg_mon.ne_zero (zero_dvd_iff.mp (h0 ▸ hdvd))
  exact (eq_of_monic_of_dvd_of_natDegree_le (monic_fqOrder_of_ne_zero hne) hg_mon hdvd
    (hmin (fqOrder F a) hne (aeval_frobeniusLinearMap_fqOrder a))).symm

/-- For any finite-dimensional commutative $F$-algebra $A$ and $a \in A$, the degree of
`fqOrder F a` equals the $F$-dimension of the Frobenius Krylov submodule of $a$. -/
theorem natDegree_fqOrder_eq_finrank_krylovSubmodule [Module.Finite F A] (a : A) :
    (fqOrder F a).natDegree = Module.finrank F ((frobeniusLinearMap F A).krylovSubmodule a) := by
  have hmin : Polynomial.aeval (frobeniusLinearMap F A)
      (minpoly F (frobeniusLinearMap F A)) a = 0 := by
    rw [minpoly.aeval, LinearMap.zero_apply]
  have hdvd : fqOrder F a ∣ minpoly F (frobeniusLinearMap F A) := fqOrder_dvd_iff.mpr hmin
  have hne : fqOrder F a ≠ 0 := fun h0 ↦
    (minpoly.ne_zero (LinearMap.isIntegral (frobeniusLinearMap F A)))
      (zero_dvd_iff.mp (h0 ▸ hdvd))
  have hmon : (fqOrder F a).Monic := monic_fqOrder_of_ne_zero hne
  have hann : (frobeniusLinearMap F A).krylovAnnihilator a = Ideal.span {fqOrder F a} := by
    ext g
    rw [Module.End.mem_krylovAnnihilator_iff, Ideal.mem_span_singleton, fqOrder_dvd_iff]
  rw [← ((frobeniusLinearMap F A).krylovQuotientEquiv a).finrank_eq,
    ((Submodule.quotEquivOfEq _ _ hann).restrictScalars F).finrank_eq,
    finrank_quotient_span_eq_natDegree' hmon]

private lemma aeval_frobeniusLinearMap_mul (p q : F[X]) (a : A) :
    Polynomial.aeval (frobeniusLinearMap F A) (p * q) a =
      Polynomial.aeval (frobeniusLinearMap F A) p
        (Polynomial.aeval (frobeniusLinearMap F A) q a) := by
  rw [map_mul, mul_apply_eq_comp]

private lemma aeval_frobeniusLinearMap_of_fix {y : A} (hy : frobeniusLinearMap F A y = y)
    (u : F[X]) :
    Polynomial.aeval (frobeniusLinearMap F A) u y = u.eval 1 • y := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul]
  | monomial i c =>
    have hpow : (frobeniusLinearMap F A ^ i) y = y := by
      induction i with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hy]
    rw [← smul_X_eq_monomial, map_smul, map_pow, aeval_X, LinearMap.smul_apply, hpow,
      eval_smul, eval_X_pow, one_pow, smul_eq_mul, mul_one]

end FintypeBase

section FiniteBase

variable {F A : Type*} [Field F] [Finite F] [CommRing A] [Algebra F A]

/-- Divisibility characterization of `PaperLib.FiniteField.fqOrder` via Ore's linearized lift
`Polynomial.qLinearizedMap`: `fqOrder F a ∣ g` iff
`Polynomial.aeval a (qLinearizedMap F |F| g) = 0`. -/
theorem fqOrder_dvd_iff_aeval_qLinearizedMap {a : A} {g : F[X]} :
    fqOrder F a ∣ g ↔ Polynomial.aeval a (Polynomial.qLinearizedMap F (Nat.card F) g) = 0 := by
  let _ := Fintype.ofFinite F
  rw [fqOrder_dvd_iff, aeval_frobeniusLinearMap_eq_aeval_qLinearizedMap]

/-- For a finite-dimensional commutative $F$-algebra $A$ and any $a \in A$, `fqOrder F a` is
monic. -/
theorem fqOrder_monic [Module.Finite F A] (a : A) : (fqOrder F a).Monic := by
  let _ := Fintype.ofFinite F
  have hmin : Polynomial.aeval (frobeniusLinearMap F A)
      (minpoly F (frobeniusLinearMap F A)) a = 0 := by
    rw [minpoly.aeval, LinearMap.zero_apply]
  have hdvd : fqOrder F a ∣ minpoly F (frobeniusLinearMap F A) := fqOrder_dvd_iff.mpr hmin
  exact monic_fqOrder_of_ne_zero fun h0 ↦
    (minpoly.ne_zero (LinearMap.isIntegral (frobeniusLinearMap F A)))
      (zero_dvd_iff.mp (h0 ▸ hdvd))

/-- The $F_q$-order of `0 : A` is `1`. -/
@[simp]
theorem fqOrder_zero : fqOrder F (0 : A) = 1 := by
  let _ := Fintype.ofFinite F
  exact fqOrder_eq_of_minimal monic_one (by simp) fun _ _ _ ↦ by simp

/-- Every nonzero element $a \in F$ of the base field itself has $F_q$-order $X - 1$. -/
theorem fqOrder_of_field_ne_zero {a : F} (ha : a ≠ 0) : fqOrder F a = X - 1 := by
  let _ := Fintype.ofFinite F
  refine fqOrder_eq_of_minimal (by simpa using monic_X_sub_C (1 : F))
    (by simp [frobeniusLinearMap_apply, _root_.FiniteField.pow_card]) fun h hh h0 ↦ ?_
  have hdeg_pos : 0 < h.natDegree := by
    by_contra hle
    have hc : h = C (h.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hle)
    have hc_ne : h.coeff 0 ≠ 0 := fun hz ↦ hh (by rw [hc, hz, C_0])
    rw [hc, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, smul_eq_mul, mul_eq_zero] at h0
    exact h0.elim hc_ne ha
  rw [show (X - 1 : F[X]) = X - C 1 by simp, natDegree_X_sub_C]
  exact hdeg_pos

/-- Functoriality of `PaperLib.FiniteField.fqOrder` under injective $F$-algebra homomorphisms. -/
theorem fqOrder_map_of_injective {B : Type*} [CommRing B] [Algebra F B] (φ : A →ₐ[F] B)
    (hφ : Function.Injective φ) (a : A) : fqOrder F (φ a) = fqOrder F a := by
  let _ := Fintype.ofFinite F; let _ := Classical.decEq F
  have hann : (frobeniusLinearMap F B).krylovAnnihilator (φ a) =
      (frobeniusLinearMap F A).krylovAnnihilator a := by
    ext g
    simp only [Module.End.mem_krylovAnnihilator_iff,
      aeval_frobeniusLinearMap_eq_aeval_qLinearizedMap]
    rw [Polynomial.aeval_algHom_apply φ a, map_eq_zero_iff φ hφ]
  change normalize
      (Submodule.IsPrincipal.generator ((frobeniusLinearMap F B).krylovAnnihilator (φ a))) =
    normalize (Submodule.IsPrincipal.generator ((frobeniusLinearMap F A).krylovAnnihilator a))
  rw [hann]

/-- Coprime additivity of `PaperLib.FiniteField.fqOrder`: if `fqOrder F a` and `fqOrder F b` are
coprime, then `fqOrder F (a + b) = fqOrder F a * fqOrder F b`. -/
theorem fqOrder_add_of_isCoprime {a b : A} (h : IsCoprime (fqOrder F a) (fqOrder F b)) :
    fqOrder F (a + b) = fqOrder F a * fqOrder F b := by
  let _ := Fintype.ofFinite F; let _ := Classical.decEq F
  set f := fqOrder F a; set g := fqOrder F b
  have h1 : fqOrder F (a + b) ∣ f * g := by
    rw [fqOrder_dvd_iff, map_add, aeval_frobeniusLinearMap_mul]
    have ha0 : Polynomial.aeval (frobeniusLinearMap F A) (f * g) a = 0 := by
      rw [mul_comm f g, aeval_frobeniusLinearMap_mul, aeval_frobeniusLinearMap_fqOrder a, map_zero]
    have hb0 : Polynomial.aeval (frobeniusLinearMap F A) f
        (Polynomial.aeval (frobeniusLinearMap F A) g b) = 0 := by
      rw [aeval_frobeniusLinearMap_fqOrder b, map_zero]
    rw [← aeval_frobeniusLinearMap_mul, ha0, aeval_frobeniusLinearMap_mul, hb0, add_zero]
  have hsum0 : Polynomial.aeval (frobeniusLinearMap F A) (fqOrder F (a + b)) a +
      Polynomial.aeval (frobeniusLinearMap F A) (fqOrder F (a + b)) b = 0 := by
    rw [← map_add]; exact aeval_frobeniusLinearMap_fqOrder (a + b)
  have hf_dvd : f ∣ g * fqOrder F (a + b) := by
    have heq := eq_neg_of_add_eq_zero_left hsum0
    rw [fqOrder_dvd_iff, aeval_frobeniusLinearMap_mul, heq, map_neg,
      ← aeval_frobeniusLinearMap_mul, mul_comm, aeval_frobeniusLinearMap_mul,
      aeval_frobeniusLinearMap_fqOrder b, map_zero, neg_zero]
  have hg_dvd : g ∣ f * fqOrder F (a + b) := by
    have heq := eq_neg_of_add_eq_zero_right hsum0
    rw [fqOrder_dvd_iff, aeval_frobeniusLinearMap_mul, heq, map_neg,
      ← aeval_frobeniusLinearMap_mul, mul_comm, aeval_frobeniusLinearMap_mul,
      aeval_frobeniusLinearMap_fqOrder a, map_zero, neg_zero]
  have h2 : f * g ∣ fqOrder F (a + b) :=
    h.mul_dvd (h.dvd_of_dvd_mul_left hf_dvd) (h.symm.dvd_of_dvd_mul_left hg_dvd)
  have hassoc : Associated (fqOrder F (a + b)) (f * g) := associated_of_dvd_dvd h1 h2
  have hnorm_eq : ∀ x : A, normalize (fqOrder F x) = fqOrder F x := fun x ↦ by
    change normalize (normalize _) = normalize _; rw [normalize_idem]
  have hnorm : normalize (fqOrder F (a + b)) = normalize (f * g) :=
    normalize_eq_normalize hassoc.dvd hassoc.symm.dvd
  rwa [hnorm_eq (a + b), normalize_mul, hnorm_eq a, hnorm_eq b] at hnorm

/-- Pairwise-coprime sum formula for `PaperLib.FiniteField.fqOrder`: if
`{fqOrder F (x i) | i ∈ s}` are pairwise coprime, then
`fqOrder F (∑ i ∈ s, x i) = ∏ i ∈ s, fqOrder F (x i)`. -/
theorem fqOrder_sum_of_pairwise_coprime {ι : Type*} (s : Finset ι) (x : ι → A)
    (h : (s : Set ι).Pairwise fun i j ↦ IsCoprime (fqOrder F (x i)) (fqOrder F (x j))) :
    fqOrder F (∑ i ∈ s, x i) = ∏ i ∈ s, fqOrder F (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hsub : (s : Set ι).Pairwise fun j k ↦ IsCoprime (fqOrder F (x j)) (fqOrder F (x k)) :=
      h.mono (by simp)
    have hcop : IsCoprime (fqOrder F (x i)) (fqOrder F (∑ j ∈ s, x j)) := by
      rw [ih hsub]
      exact IsCoprime.prod_right fun j hj ↦
        h (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj) fun heq ↦ hi (heq ▸ hj)
    rw [fqOrder_add_of_isCoprime hcop, ih hsub]

end FiniteBase

section FieldExtension

variable {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]

/-- For every element $\alpha$ in a finite extension $E / F$ of finite fields, `fqOrder F α`
divides $X^{[E : F]} - 1$. -/
theorem fqOrder_dvd_X_pow_finrank_sub_one [Finite F] (α : E) :
    fqOrder F α ∣ X ^ Module.finrank F E - 1 := by
  let _ := Fintype.ofFinite F
  rw [fqOrder_dvd_iff, ← minpoly_frobeniusLinearMap F E, minpoly.aeval, LinearMap.zero_apply]

/-- An element $\alpha \in E$ of a finite extension $E / F$ of finite fields has maximal Frobenius
order $X^{[E : F]} - 1$ if and only if $\alpha$ is a normal element of $E / F$. -/
theorem fqOrder_eq_X_pow_finrank_sub_one_iff [Fintype F] {α : E} :
    fqOrder F α = X ^ Module.finrank F E - 1 ↔ IsNormalElement F α := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  rw [isNormalElement_iff_isCyclicVector]
  constructor
  · intro heq
    have hfin : Module.finrank F ((frobeniusLinearMap F E).krylovSubmodule α) =
        Module.finrank F E := by
      rw [← natDegree_fqOrder_eq_finrank_krylovSubmodule, heq]
      simpa using natDegree_X_pow_sub_C (n := Module.finrank F E) (1 : F)
    exact Module.End.isCyclicVector_def _ _ |>.mpr (Submodule.eq_top_of_finrank_eq hfin)
  · intro hcyc
    have hmon : (X ^ Module.finrank F E - 1 : F[X]).Monic :=
      monic_X_pow_sub_one Module.finrank_pos.ne'
    have hglobal : Polynomial.aeval (frobeniusLinearMap F E) (fqOrder F α) = 0 :=
      hcyc.aeval_eq_zero_iff_krylovEval_eq_zero.mpr (by
        rw [Module.End.krylovEval_apply]; exact aeval_frobeniusLinearMap_fqOrder α)
    have h1 : X ^ Module.finrank F E - 1 ∣ fqOrder F α := by
      rw [← minpoly_frobeniusLinearMap F E]
      exact minpoly.dvd F (frobeniusLinearMap F E) hglobal
    exact eq_of_monic_of_associated (fqOrder_monic α) hmon
      (associated_of_dvd_dvd (fqOrder_dvd_X_pow_finrank_sub_one α) h1)

end FieldExtension

section Witnesses

/-- Concrete witness: the $F_2$-order of `0 : GaloisField 2 2` is `1`. -/
theorem fqOrder_zero_galoisField_two_two :
    fqOrder (ZMod 2) (0 : GaloisField 2 2) = 1 :=
  fqOrder_zero

/-- Concrete witness: the $F_2$-order of `1 : GaloisField 2 2` is `X - 1` (in particular, `1` is not
normal over `ZMod 2`). -/
theorem fqOrder_one_galoisField_two_two :
    fqOrder (ZMod 2) (1 : GaloisField 2 2) = X - 1 := by
  have h1 : (1 : GaloisField 2 2) = Algebra.ofId (ZMod 2) (GaloisField 2 2) 1 := by simp
  rw [h1, fqOrder_map_of_injective (Algebra.ofId (ZMod 2) (GaloisField 2 2))
    (algebraMap (ZMod 2) (GaloisField 2 2)).injective 1]
  exact fqOrder_of_field_ne_zero one_ne_zero

/-- Concrete witness: `GaloisField 2 2` contains a normal element over `ZMod 2`, whose $F_2$-order
equals $X^2 - 1$. -/
theorem exists_fqOrder_eq_X_sq_sub_one_galoisField_two_two :
    ∃ α : GaloisField 2 2, fqOrder (ZMod 2) α = X ^ 2 - 1 := by
  obtain ⟨α, hα⟩ := exists_isNormalElement (ZMod 2) (GaloisField 2 2)
  have heq := fqOrder_eq_X_pow_finrank_sub_one_iff.mpr hα
  rw [GaloisField.finrank 2 two_ne_zero] at heq
  exact ⟨α, heq⟩

end Witnesses

end PaperLib.FiniteField

/-! ### 2. Polynomial Frobenius Order (`PaperLib.Polynomial.fqOrder`) -/

namespace PaperLib.Polynomial

open _root_.Polynomial

section PolynomialOrder

variable (F : Type*) [Field F] [Finite F]

/-- The $F_q$-order (Frobenius order) of a polynomial $f \in F[X]$, defined as `0` if $f = 0$ and
otherwise the Frobenius order of the residue class $\overline{X} \in F[X] / (f)$. -/
noncomputable def fqOrder (f : F[X]) : F[X] :=
  let _ := Classical.dec (f = 0)
  if f = 0 then 0
  else PaperLib.FiniteField.fqOrder F (Ideal.Quotient.mk (Ideal.span {f}) (X : F[X]))

/-- Definitional unfolding of `PaperLib.Polynomial.fqOrder`. -/
theorem fqOrder_def (f : F[X]) : fqOrder F f = (let _ := Classical.dec (f = 0)
    if f = 0 then 0
    else PaperLib.FiniteField.fqOrder F (Ideal.Quotient.mk (Ideal.span {f}) (X : F[X]))) := by
  rfl

variable {F}

/-- The $F_q$-order of the zero polynomial is `0`. -/
@[simp] theorem fqOrder_zero : fqOrder F (0 : F[X]) = 0 := by
  classical
  change (let _ := Classical.dec ((0 : F[X]) = 0); if (0 : F[X]) = 0 then 0 else _) = 0
  rw [ite_eq_left rfl]

/-- For nonzero $f \in F[X]$, `fqOrder F f` equals the element $F_q$-order of $\overline{X}$ in
$F[X] / (f)$. -/
theorem fqOrder_of_ne_zero {f : F[X]} (hf : f ≠ 0) :
    fqOrder F f =
      PaperLib.FiniteField.fqOrder F (Ideal.Quotient.mk (Ideal.span {f}) (X : F[X])) := by
  classical
  change (let _ := Classical.dec (f = 0); if f = 0 then 0
    else PaperLib.FiniteField.fqOrder F (Ideal.Quotient.mk (Ideal.span {f}) (X : F[X]))) = _
  rw [ite_eq_right hf]

omit [Finite F] in
private noncomputable def quotientSpanEquivNormalize (f : F[X]) [DecidableEq F] :
    (F[X] ⧸ Ideal.span {f}) ≃ₗ[F] AdjoinRoot (normalize f) :=
  (Submodule.quotEquivOfEq (Ideal.span {f}) (Ideal.span {normalize f})
    (Ideal.span_singleton_eq_span_singleton.mpr (normalize_associated f).symm)).restrictScalars F

omit [Finite F] in
private lemma finite_quotient_span_of_ne_zero {f : F[X]} (hf : f ≠ 0) :
    Module.Finite F (F[X] ⧸ Ideal.span {f}) := by
  classical
  have _ : Module.Finite F (AdjoinRoot (normalize f)) := (monic_normalize hf).finite_adjoinRoot
  exact Module.Finite.equiv (quotientSpanEquivNormalize f).symm

omit [Finite F] in
private lemma finrank_quotient_span_of_ne_zero {f : F[X]} (hf : f ≠ 0) :
    Module.finrank F (F[X] ⧸ Ideal.span {f}) = f.natDegree := by
  classical
  rw [(quotientSpanEquivNormalize f).finrank_eq]
  exact (finrank_quotient_span_eq_natDegree' (monic_normalize hf)).trans natDegree_normalize

omit [Finite F] in
private lemma aeval_quotient_mk_X_eq (I : Ideal F[X]) (P : F[X]) :
    aeval (Ideal.Quotient.mk I (X : F[X])) P = Ideal.Quotient.mk I P := by
  change aeval (Ideal.Quotient.mkₐ F I X) P = Ideal.Quotient.mkₐ F I P
  rw [aeval_algHom_apply, aeval_X_left, AlgHom.id_apply]

omit [Finite F] in
private lemma quotient_aeval_qLinearizedMap_eq_zero_iff (f g : F[X]) :
    aeval (Ideal.Quotient.mk (Ideal.span {f}) (X : F[X]))
        (qLinearizedMap F (Nat.card F) g) = 0 ↔
      f ∣ qLinearizedMap F (Nat.card F) g := by
  rw [aeval_quotient_mk_X_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- For every nonzero polynomial $f \in F[X]$, `fqOrder F f` is monic. -/
theorem fqOrder_monic {f : F[X]} (hf : f ≠ 0) : (fqOrder F f).Monic := by
  have _ : Module.Finite F (F[X] ⧸ Ideal.span {f}) := finite_quotient_span_of_ne_zero hf
  rw [fqOrder_of_ne_zero hf]; exact PaperLib.FiniteField.fqOrder_monic _

/-- Divisibility characterization of `PaperLib.Polynomial.fqOrder`: for nonzero $f \in F[X]$,
$f \mid \mathcal{L}_{|F|}(g)$ if and only if `fqOrder F f ∣ g`. -/
@[simp, grind =] theorem dvd_qLinearizedMap_iff_fqOrder_dvd {f : F[X]} (hf : f ≠ 0) {g : F[X]} :
    f ∣ qLinearizedMap F (Nat.card F) g ↔ fqOrder F f ∣ g := by
  rw [fqOrder_of_ne_zero hf, PaperLib.FiniteField.fqOrder_dvd_iff_aeval_qLinearizedMap,
    quotient_aeval_qLinearizedMap_eq_zero_iff]

/-- Every nonzero polynomial $f \in F[X]$ divides $\mathcal{L}_{|F|}(\mathrm{fqOrder}\, F\, f)$. -/
theorem dvd_qLinearizedMap_fqOrder {f : F[X]} (hf : f ≠ 0) :
    f ∣ qLinearizedMap F (Nat.card F) (fqOrder F f) :=
  (dvd_qLinearizedMap_iff_fqOrder_dvd hf).mpr dvd_rfl

/-- The $F_q$-order of `1 : F[X]` is `1`. -/
@[simp] theorem fqOrder_one : fqOrder F (1 : F[X]) = 1 :=
  (eq_of_monic_of_dvd_of_natDegree_le (fqOrder_monic one_ne_zero) monic_one
    ((dvd_qLinearizedMap_iff_fqOrder_dvd one_ne_zero).mp (one_dvd _)) (by simp)).symm

/-- Minimal-degree uniqueness for `PaperLib.Polynomial.fqOrder`: any monic polynomial $g$ of least
degree among nonzero polynomials with $f \mid \mathcal{L}_{|F|}(g)$ equals `fqOrder F f`. -/
theorem fqOrder_eq_of_minimal {f g : F[X]} (hf : f ≠ 0) (hg_mon : g.Monic)
    (hg0 : f ∣ qLinearizedMap F (Nat.card F) g)
    (hmin : ∀ h : F[X], h ≠ 0 → f ∣ qLinearizedMap F (Nat.card F) h → g.natDegree ≤ h.natDegree) :
    fqOrder F f = g := by
  let _ := Fintype.ofFinite F
  rw [fqOrder_of_ne_zero hf]
  refine PaperLib.FiniteField.fqOrder_eq_of_minimal hg_mon ?_ fun h hh hh0 ↦ hmin h hh ?_
  · rwa [_root_.FiniteField.frobeniusLinearMap_def,
      ← aeval_qLinearizedMap_natCard_eq_frobeniusAlgHom,
      quotient_aeval_qLinearizedMap_eq_zero_iff]
  · rwa [← quotient_aeval_qLinearizedMap_eq_zero_iff,
      aeval_qLinearizedMap_natCard_eq_frobeniusAlgHom,
      ← _root_.FiniteField.frobeniusLinearMap_def]

/-- Ore's $q$-linearized lift commutes with normalized polynomial `gcd` over any finite field $F$.
-/
theorem gcd_qLinearizedMap [DecidableEq F] {h g : F[X]} :
    gcd (qLinearizedMap F (Nat.card F) h) (qLinearizedMap F (Nat.card F) g) =
      qLinearizedMap F (Nat.card F) (gcd h g) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  by_cases hzero : h = 0 ∧ g = 0
  · rcases hzero with ⟨rfl, rfl⟩; simp
  have hne : h ≠ 0 ∨ g ≠ 0 := not_and_or.mp hzero
  have hgcd_ne : gcd h g ≠ 0 := fun hz ↦ hne.elim
    (fun h0 ↦ h0 (zero_dvd_iff.mp (hz ▸ gcd_dvd_left h g)))
    (fun g0 ↦ g0 (zero_dvd_iff.mp (hz ▸ gcd_dvd_right h g)))
  have hL_mon : (qLinearizedMap F (Nat.card F) (gcd h g)).Monic :=
    (monic_qLinearizedMap_iff hq).mpr (normalize_gcd h g ▸ monic_normalize hgcd_ne)
  have hdvd₁ : qLinearizedMap F (Nat.card F) (gcd h g) ∣
      gcd (qLinearizedMap F (Nat.card F) h) (qLinearizedMap F (Nat.card F) g) :=
    dvd_gcd ((qLinearizedMap_dvd_iff _ _).mpr (gcd_dvd_left h g))
      ((qLinearizedMap_dvd_iff _ _).mpr (gcd_dvd_right h g))
  have hmem : gcd h g ∈ Ideal.span {h, g} := by
    set d := Submodule.IsPrincipal.generator (Ideal.span {h, g})
    have hs : Ideal.span {d} = Ideal.span {h, g} :=
      Submodule.IsPrincipal.span_singleton_generator (Ideal.span {h, g})
    have hdh : d ∣ h := Ideal.mem_span_singleton.mp (hs ▸ Ideal.subset_span (Set.mem_insert h {g}))
    have hdg : d ∣ g :=
      Ideal.mem_span_singleton.mp (hs ▸ Ideal.subset_span (Set.mem_insert_of_mem h rfl))
    rw [← hs, Ideal.mem_span_singleton]; exact dvd_gcd hdh hdg
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hmem
  have hdvd₂ : gcd (qLinearizedMap F (Nat.card F) h) (qLinearizedMap F (Nat.card F) g) ∣
      qLinearizedMap F (Nat.card F) (gcd h g) := by
    rw [← huv, map_add]
    exact dvd_add ((gcd_dvd_left _ _).trans ((qLinearizedMap_dvd_iff _ _).mpr (dvd_mul_left h u)))
      ((gcd_dvd_right _ _).trans ((qLinearizedMap_dvd_iff _ _).mpr (dvd_mul_left g v)))
  exact dvd_antisymm_of_normalize_eq (normalize_gcd _ _) hL_mon.normalize_eq_self hdvd₂ hdvd₁

/-- For an irreducible polynomial $f \in F[X]$ and any root $\alpha \in E$ of $f$ in a field
extension $E / F$, `PaperLib.Polynomial.fqOrder F f = PaperLib.FiniteField.fqOrder F α`. -/
theorem fqOrder_irreducible_eq {E : Type*} [Field E] [Algebra F E] {f : F[X]} (hf : Irreducible f)
    {α : E} (hα : aeval α f = 0) : fqOrder F f = PaperLib.FiniteField.fqOrder F α := by
  let φ : (F[X] ⧸ Ideal.span {f}) →ₐ[F] E :=
    Ideal.Quotient.liftₐ (Ideal.span {f}) (aeval α) fun p hp ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hp; rw [map_mul, hα, zero_mul]
  have hφ_inj : Function.Injective φ := by
    have _ : (Ideal.span {f}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hf
    let _ := Ideal.Quotient.field (Ideal.span {f}); exact φ.toRingHom.injective
  have hφ_X : φ (Ideal.Quotient.mk (Ideal.span {f}) (X : F[X])) = α := aeval_X (R := F) α
  rw [fqOrder_of_ne_zero hf.ne_zero, ← hφ_X]
  exact (PaperLib.FiniteField.fqOrder_map_of_injective φ hφ_inj _).symm

/-- For every irreducible polynomial $f \in F[X]$, `fqOrder F f` divides $X^{\deg(f)} - 1$. -/
theorem fqOrder_dvd_X_pow_natDegree_sub_one_of_irreducible {f : F[X]} (hf : Irreducible f) :
    fqOrder F f ∣ X ^ f.natDegree - 1 := by
  have _ : (Ideal.span {f}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hf
  let _ := Ideal.Quotient.field (Ideal.span {f})
  have _ : Module.Finite F (F[X] ⧸ Ideal.span {f}) := finite_quotient_span_of_ne_zero hf.ne_zero
  have _ : Finite (F[X] ⧸ Ideal.span {f}) :=
    Module.finite_of_finite F (M := F[X] ⧸ Ideal.span {f})
  rw [fqOrder_of_ne_zero hf.ne_zero, ← finrank_quotient_span_of_ne_zero hf.ne_zero]
  exact PaperLib.FiniteField.fqOrder_dvd_X_pow_finrank_sub_one _

private lemma cast_natCard_eq_zero : (Nat.card F : F) = 0 := by
  let _ := Fintype.ofFinite F; rw [Nat.card_eq_fintype_card, ← nsmul_one, card_nsmul_eq_zero]

private lemma derivative_qLinearizedMap (h₀ : F[X]) :
    (qLinearizedMap F (Nat.card F) h₀).derivative = C (h₀.coeff 0) := by
  induction h₀ using _root_.Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, derivative_add, coeff_add, C_add, hp, hr]
  | monomial i a =>
    rw [qLinearizedMap_monomial, derivative_monomial, coeff_monomial]
    rcases i with _ | i
    · simp
    · have hcast : ((Nat.card F ^ (i + 1) : ℕ) : F) = 0 := by
        push_cast; rw [cast_natCard_eq_zero (F := F), zero_pow (Nat.succ_ne_zero i)]
      rw [hcast, mul_zero, monomial_zero_right]; simp

omit [Finite F] in
private lemma exists_X_pow_mul_not_dvd {H : F[X]} (hH : H ≠ 0) :
    ∃ s : ℕ, ∃ h₀ : F[X], H = X ^ s * h₀ ∧ ¬ X ∣ h₀ := by
  induction hn : H.natDegree using Nat.strong_induction_on generalizing H with
  | ind n ih =>
    by_cases hX : X ∣ H
    · obtain ⟨H', rfl⟩ := hX
      have hH' : H' ≠ 0 := right_ne_zero_of_mul hH
      obtain ⟨s, h₀, rfl, hnot⟩ := ih H'.natDegree
        (by rw [← hn, natDegree_X_mul hH']; exact Nat.lt_succ_self _) hH' rfl
      exact ⟨s + 1, h₀, by rw [pow_succ', mul_assoc], hnot⟩
    · exact ⟨0, H, by simp, hX⟩

private lemma qLinearizedMap_mul_X_pow (p : F[X]) (s : ℕ) :
    qLinearizedMap F (Nat.card F) (p * X ^ s) =
      (qLinearizedMap F (Nat.card F) p) ^ (Nat.card F ^ s) := by
  rw [mul_comm, ← qLinearizedMap_comp, qLinearizedMap_X_pow, pow_comp, X_comp]

/-- Prime-power formula for `PaperLib.Polynomial.fqOrder`: for an irreducible $g \in F[X]$, $b > 0$,
and $t$ minimal with $b \le |F|^t$, `fqOrder F (g ^ b) = fqOrder F g * X ^ t`. -/
theorem fqOrder_irreducible_pow {g : F[X]} (hg : Irreducible g) {b : ℕ} (hb : 0 < b) {t : ℕ}
    (ht : b ≤ Nat.card F ^ t) (ht_min : ∀ s < t, ¬ b ≤ Nat.card F ^ s) :
    fqOrder F (g ^ b) = fqOrder F g * X ^ t := by
  have hgb_ne : g ^ b ≠ 0 := pow_ne_zero b hg.ne_zero
  have hmon_rhs : (fqOrder F g * X ^ t).Monic := (fqOrder_monic hg.ne_zero).mul (monic_X_pow t)
  have hdvd₁ : fqOrder F (g ^ b) ∣ fqOrder F g * X ^ t := by
    rw [← dvd_qLinearizedMap_iff_fqOrder_dvd hgb_ne, qLinearizedMap_mul_X_pow]
    exact (pow_dvd_pow g ht).trans (pow_dvd_pow_of_dvd (dvd_qLinearizedMap_fqOrder hg.ne_zero) _)
  have hH_ne : fqOrder F (g ^ b) ≠ 0 := (fqOrder_monic hgb_ne).ne_zero
  obtain ⟨s, h₀, hs_eq, hnotX⟩ := exists_X_pow_mul_not_dvd hH_ne
  have hL_dvd : g ^ b ∣ (qLinearizedMap F (Nat.card F) h₀) ^ (Nat.card F ^ s) := by
    rw [← qLinearizedMap_mul_X_pow, mul_comm, ← hs_eq]
    exact dvd_qLinearizedMap_fqOrder hgb_ne
  have hnot_sq : ¬ g ^ 2 ∣ qLinearizedMap F (Nat.card F) h₀ := by
    rintro ⟨r, hr⟩
    have hderiv : C (h₀.coeff 0) = g * (2 * g.derivative * r + g * r.derivative) := by
      rw [← derivative_qLinearizedMap h₀, hr, sq, derivative_mul, derivative_mul]; ring
    exact hg.not_isUnit (isUnit_of_dvd_unit ⟨_, hderiv⟩
      (isUnit_C.mpr (IsUnit.mk0 _ (X_dvd_iff.not.mp hnotX))))
  obtain ⟨w, hw⟩ := hg.prime.dvd_of_dvd_pow ((dvd_pow_self g hb.ne').trans hL_dvd)
  have hnot_w : ¬ g ∣ w := fun hgw ↦ hnot_sq (hw ▸ sq g ▸ mul_dvd_mul_left g hgw)
  have hb_le_qs : b ≤ Nat.card F ^ s := by
    by_contra! hgt
    have hpow_dvd : g ^ (Nat.card F ^ s + (b - Nat.card F ^ s)) ∣
        g ^ Nat.card F ^ s * w ^ Nat.card F ^ s := by
      rw [Nat.add_sub_cancel' hgt.le, ← mul_pow, ← hw]; exact hL_dvd
    rw [pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ hg.ne_zero)] at hpow_dvd
    exact hnot_w (hg.prime.dvd_of_dvd_pow
      ((dvd_pow_self g (Nat.sub_pos_of_lt hgt).ne').trans hpow_dvd))
  have hts : t ≤ s := by by_contra! hst; exact ht_min s hst hb_le_qs
  have hX_dvd_H : X ^ t ∣ fqOrder F (g ^ b) :=
    hs_eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow X hts) h₀
  have hg_dvd_H : fqOrder F g ∣ fqOrder F (g ^ b) :=
    (dvd_qLinearizedMap_iff_fqOrder_dvd hg.ne_zero).mp
      ((dvd_pow_self g hb.ne').trans (dvd_qLinearizedMap_fqOrder hgb_ne))
  have hdeg_pos : 0 < g.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hg)
  have hcop_X : IsCoprime (X ^ g.natDegree - 1 : F[X]) X :=
    ⟨-1, X ^ (g.natDegree - 1), by
      rw [neg_one_mul, neg_sub, ← pow_succ, Nat.sub_add_cancel hdeg_pos, sub_add_cancel]⟩
  have hdvd_irr : fqOrder F g ∣ X ^ g.natDegree - 1 :=
    fqOrder_dvd_X_pow_natDegree_sub_one_of_irreducible hg
  have hdvd₂ : fqOrder F g * X ^ t ∣ fqOrder F (g ^ b) :=
    ((hcop_X.of_isCoprime_of_dvd_left hdvd_irr).pow_right).mul_dvd hg_dvd_H hX_dvd_H
  exact (eq_of_monic_of_dvd_of_natDegree_le (fqOrder_monic hgb_ne) hmon_rhs hdvd₁
    (natDegree_le_of_dvd hdvd₂ hH_ne)).symm

/-- Coprime product formula for `PaperLib.Polynomial.fqOrder`: for coprime nonzero polynomials
$g_1, g_2$, `fqOrder F (g₁ * g₂) = lcm (fqOrder F g₁) (fqOrder F g₂)`. -/
theorem fqOrder_mul_of_isCoprime [DecidableEq F] {g₁ g₂ : F[X]} (h1 : g₁ ≠ 0) (h2 : g₂ ≠ 0)
    (hcop : IsCoprime g₁ g₂) :
    fqOrder F (g₁ * g₂) = lcm (fqOrder F g₁) (fqOrder F g₂) := by
  have h12 : g₁ * g₂ ≠ 0 := mul_ne_zero h1 h2
  have hdvd₁ : fqOrder F (g₁ * g₂) ∣ lcm (fqOrder F g₁) (fqOrder F g₂) := by
    rw [← dvd_qLinearizedMap_iff_fqOrder_dvd h12]
    exact hcop.mul_dvd
      ((dvd_qLinearizedMap_iff_fqOrder_dvd h1).mpr (dvd_lcm_left _ _))
      ((dvd_qLinearizedMap_iff_fqOrder_dvd h2).mpr (dvd_lcm_right _ _))
  have hdvd₂ : lcm (fqOrder F g₁) (fqOrder F g₂) ∣ fqOrder F (g₁ * g₂) :=
    lcm_dvd ((dvd_qLinearizedMap_iff_fqOrder_dvd h1).mp
      ((dvd_mul_right g₁ g₂).trans (dvd_qLinearizedMap_fqOrder h12)))
      ((dvd_qLinearizedMap_iff_fqOrder_dvd h2).mp
        ((dvd_mul_left g₂ g₁).trans (dvd_qLinearizedMap_fqOrder h12)))
  exact dvd_antisymm_of_normalize_eq (fqOrder_monic h12).normalize_eq_self (normalize_lcm _ _)
    hdvd₁ hdvd₂

/-- Pairwise-coprime product formula for `PaperLib.Polynomial.fqOrder`: over a finite index set `s`,
`fqOrder F (∏ i ∈ s, g i) = s.lcm (fun i ↦ fqOrder F (g i))`. -/
theorem fqOrder_prod_of_pairwise {ι : Type*} [DecidableEq F] (s : Finset ι) (g : ι → F[X])
    (hne : ∀ i ∈ s, g i ≠ 0) (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (g i) (g j)) :
    fqOrder F (∏ i ∈ s, g i) = s.lcm fun i ↦ fqOrder F (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.lcm_insert]
    have hne_i : g i ≠ 0 := hne i (Finset.mem_insert_self i s)
    have hne_s : ∀ j ∈ s, g j ≠ 0 := fun j hj ↦ hne j (Finset.mem_insert_of_mem hj)
    have hcop_prod : IsCoprime (g i) (∏ j ∈ s, g j) :=
      IsCoprime.prod_right fun j hj ↦
        hcop (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj) fun heq ↦ hi (heq ▸ hj)
    rw [fqOrder_mul_of_isCoprime hne_i (Finset.prod_ne_zero_iff.mpr hne_s) hcop_prod,
      ih hne_s (hcop.mono (by simp))]

/-- Computing `fqOrder F f` up to units from a minimal-degree congruence
$\mathcal{L}_{|F|}(h) \equiv a \pmod{f}$ ($a \in F^\times$): when $0 < \deg(f)$,
`fqOrder F f` is associated to `PaperLib.FiniteField.fqOrder F a * h`. (The hypothesis
`0 < f.natDegree` is sharp: for `f = 1`, `1 ∣ L_q(0) - C 1` holds with `h = 0`, yet
`fqOrder F 1 = 1`.) -/
theorem associated_fqOrder_mul_of_minimal_const {f h : F[X]} (hf : 0 < f.natDegree) {a : F}
    (ha : a ≠ 0) (hdvd : f ∣ qLinearizedMap F (Nat.card F) h - C a)
    (hmin : ∀ p : F[X], f ∣ qLinearizedMap F (Nat.card F) p - C a → h.natDegree ≤ p.natDegree) :
    Associated (fqOrder F f) (PaperLib.FiniteField.fqOrder F a * h) := by
  let _ := Fintype.ofFinite F
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hf
  have hf_nunit : ¬ IsUnit f := fun hu ↦ (natDegree_eq_zero_of_isUnit hu ▸ hf).false
  let A := F[X] ⧸ Ideal.span {f}
  let x₀ : A := Ideal.Quotient.mk (Ideal.span {f}) (X : F[X])
  have haeval_p_iff : ∀ p : F[X], f ∣ qLinearizedMap F (Nat.card F) p - C a ↔
      aeval (_root_.FiniteField.frobeniusLinearMap F A) p x₀ = algebraMap F A a := fun p ↦ by
    rw [_root_.FiniteField.frobeniusLinearMap_def,
      ← aeval_qLinearizedMap_natCard_eq_frobeniusAlgHom,
      aeval_quotient_mk_X_eq, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
      map_sub, sub_eq_zero]; rfl
  have hh_aeval : aeval (_root_.FiniteField.frobeniusLinearMap F A) h x₀ = algebraMap F A a :=
    (haeval_p_iff h).mp hdvd
  set G := fqOrder F f
  have hG_mon : G.Monic := fqOrder_monic hf0
  have hG_aeval : aeval (_root_.FiniteField.frobeniusLinearMap F A) G x₀ = 0 := by
    rw [_root_.FiniteField.frobeniusLinearMap_def,
      ← aeval_qLinearizedMap_natCard_eq_frobeniusAlgHom,
      quotient_aeval_qLinearizedMap_eq_zero_iff]
    exact dvd_qLinearizedMap_fqOrder hf0
  have hG_dvd_rh : G ∣ (X - 1) * h := by
    rw [← dvd_qLinearizedMap_iff_fqOrder_dvd hf0, ← quotient_aeval_qLinearizedMap_eq_zero_iff,
      aeval_qLinearizedMap_natCard_eq_frobeniusAlgHom,
      ← _root_.FiniteField.frobeniusLinearMap_def,
      map_mul, mul_apply_eq_comp, hh_aeval, map_sub, map_one, aeval_X,
      LinearMap.sub_apply, one_apply_eq_self, _root_.FiniteField.frobeniusLinearMap_apply,
      ← map_pow, _root_.FiniteField.pow_card, sub_self]
  have hh_ne : h ≠ 0 := fun h0 ↦
    hf_nunit (isUnit_of_dvd_unit (by simpa [h0] using hdvd) (isUnit_C.mpr (Ne.isUnit ha)))
  have hp_dvd : f ∣ qLinearizedMap F (Nat.card F) (h %ₘ G) - C a := by
    rw [haeval_p_iff]
    have hdiv := modByMonic_add_div h G; rw [mul_comm G (h /ₘ G)] at hdiv
    have heq := congrArg
      (fun q : F[X] ↦ aeval (_root_.FiniteField.frobeniusLinearMap F A) q x₀) hdiv
    simp only [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp,
      hG_aeval, map_zero, add_zero] at heq
    rw [heq, hh_aeval]
  have hp_ne : h %ₘ G ≠ 0 := fun h0 ↦
    hf_nunit (isUnit_of_dvd_unit (by simpa [h0] using hp_dvd) (isUnit_C.mpr (Ne.isUnit ha)))
  have hh_lt_G : h.natDegree < G.natDegree :=
    (hmin (h %ₘ G) hp_dvd).trans_lt (natDegree_lt_natDegree hp_ne (degree_modByMonic_lt h hG_mon))
  have hr_dvd_G : X - 1 ∣ G := by
    rcases EuclideanDomain.dvd_or_coprime (X - 1 : F[X]) G
        (by simpa using irreducible_X_sub_C (1 : F)) with hdiv | hcop
    · exact hdiv
    · exact False.elim ((natDegree_le_of_dvd (hcop.symm.dvd_of_dvd_mul_left hG_dvd_rh)
        hh_ne).not_gt hh_lt_G)
  obtain ⟨G₁, hGG₁⟩ := hr_dvd_G
  have hG₁_ne : G₁ ≠ 0 := right_ne_zero_of_mul (hGG₁ ▸ hG_mon.ne_zero)
  obtain ⟨u, hu⟩ := (mul_dvd_mul_iff_left (by simpa using X_sub_C_ne_zero (1 : F))).mp
    (hGG₁ ▸ hG_dvd_rh)
  have hy_fix : _root_.FiniteField.frobeniusLinearMap F A
      (aeval (_root_.FiniteField.frobeniusLinearMap F A) G₁ x₀) =
      aeval (_root_.FiniteField.frobeniusLinearMap F A) G₁ x₀ := by
    have h0 : aeval (_root_.FiniteField.frobeniusLinearMap F A) (X - 1 : F[X])
        (aeval (_root_.FiniteField.frobeniusLinearMap F A) G₁ x₀) = 0 := by
      rw [← mul_apply_eq_comp, ← map_mul, ← hGG₁, hG_aeval]
    rwa [map_sub, map_one, aeval_X, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at h0
  have hu_eval : u.eval 1 • aeval (_root_.FiniteField.frobeniusLinearMap F A) G₁ x₀ =
      algebraMap F A a := by
    rw [← PaperLib.FiniteField.aeval_frobeniusLinearMap_of_fix hy_fix u, ← mul_apply_eq_comp,
      ← map_mul, mul_comm, ← hu, hh_aeval]
  have hdeg_le : h.natDegree ≤ G₁.natDegree :=
    (hmin _ ((haeval_p_iff _).mpr (by rw [map_smul, LinearMap.smul_apply, hu_eval]))).trans
      (natDegree_smul_le (u.eval 1) G₁)
  have hu_ne : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hh_ne)
  have hu_deg : u.natDegree = 0 := by
    have hmul := natDegree_mul hG₁_ne hu_ne; rw [← hu] at hmul; omega
  have hu_unit : IsUnit u := by
    rw [eq_C_of_natDegree_eq_zero hu_deg]
    exact isUnit_C.mpr
      (Ne.isUnit fun h0 ↦ hu_ne (by rw [eq_C_of_natDegree_eq_zero hu_deg, h0, C_0]))
  have hassoc_G₁h : Associated G₁ h := ⟨hu_unit.unit, by simp [hu]⟩
  rw [PaperLib.FiniteField.fqOrder_of_field_ne_zero ha, hGG₁]
  exact hassoc_G₁h.mul_left (X - 1)

/-- Monic equality form of `PaperLib.Polynomial.associated_fqOrder_mul_of_minimal_const`: under the
same hypotheses, `fqOrder F f = PaperLib.FiniteField.fqOrder F a * normalize h`. -/
theorem fqOrder_eq_mul_normalize_of_minimal_const [DecidableEq F] {f h : F[X]}
    (hf : 0 < f.natDegree) {a : F} (ha : a ≠ 0)
    (hdvd : f ∣ qLinearizedMap F (Nat.card F) h - C a)
    (hmin : ∀ p : F[X], f ∣ qLinearizedMap F (Nat.card F) p - C a → h.natDegree ≤ p.natDegree) :
    fqOrder F f = PaperLib.FiniteField.fqOrder F a * normalize h := by
  have hh_ne : h ≠ 0 := fun h0 ↦
    (natDegree_eq_zero_of_isUnit (isUnit_of_dvd_unit
      (by simpa [h0] using hdvd) (isUnit_C.mpr (Ne.isUnit ha))) ▸ hf).false
  have hX1 : (X - 1 : F[X]).Monic := by simpa using monic_X_sub_C (1 : F)
  have hmon_rhs : (PaperLib.FiniteField.fqOrder F a * normalize h).Monic := by
    rw [PaperLib.FiniteField.fqOrder_of_field_ne_zero ha]; exact hX1.mul (monic_normalize hh_ne)
  exact eq_of_monic_of_associated (fqOrder_monic (ne_zero_of_natDegree_gt hf)) hmon_rhs
    ((associated_fqOrder_mul_of_minimal_const hf ha hdvd hmin).trans
      ((normalize_associated h).symm.mul_left _))

end PolynomialOrder

section Witnesses

/-- Concrete witness over $\mathbb{F}_5$: `fqOrder (ZMod 5) (X + 1) = X - 1`. -/
theorem fqOrder_X_add_one_zmod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    fqOrder (ZMod 5) (X + 1 : (ZMod 5)[X]) = X - 1 := by
  intro _
  have hirr : Irreducible (X + 1 : (ZMod 5)[X]) :=
    irreducible_of_degree_eq_one (by simpa using degree_X_add_C (1 : ZMod 5))
  rw [fqOrder_irreducible_eq hirr (show aeval (-1 : ZMod 5) (X + 1 : (ZMod 5)[X]) = 0 by simp)]
  exact PaperLib.FiniteField.fqOrder_of_field_ne_zero (by decide : (-1 : ZMod 5) ≠ 0)

/-- Concrete prime-power witness over $\mathbb{F}_2$:
`fqOrder (ZMod 2) ((X + 1) ^ 2) = (X - 1) * X`. -/
theorem fqOrder_X_add_one_sq_zmod_two :
    fqOrder (ZMod 2) ((X + 1) ^ 2 : (ZMod 2)[X]) = (X - 1) * X := by
  have hirr : Irreducible (X + 1 : (ZMod 2)[X]) :=
    irreducible_of_degree_eq_one (by simpa using degree_X_add_C (1 : ZMod 2))
  have hroot : aeval (1 : ZMod 2) (X + 1 : (ZMod 2)[X]) = 0 := by
    rw [map_add, aeval_X, map_one]; decide
  have h1 : fqOrder (ZMod 2) (X + 1 : (ZMod 2)[X]) = X - 1 := by
    rw [fqOrder_irreducible_eq hirr hroot]
    exact PaperLib.FiniteField.fqOrder_of_field_ne_zero one_ne_zero
  simpa [h1] using fqOrder_irreducible_pow hirr (b := 2) (by decide) (t := 1)
    (by simp) (fun s hs ↦ by interval_cases s; simp)

/-- Sharpness witness for `PaperLib.Polynomial.associated_fqOrder_mul_of_minimal_const`:
`0 < f.natDegree` cannot be weakened to `f ≠ 0`, since for `f = 1` over `ZMod 2`,
`1 ∣ L_2(0) - C 1` holds with minimal-degree `h = 0` while `fqOrder (ZMod 2) 1 = 1` is not
associated to `0`. -/
theorem not_associated_fqOrder_one_zmod_two :
    ¬ Associated (fqOrder (ZMod 2) (1 : (ZMod 2)[X]))
        (PaperLib.FiniteField.fqOrder (ZMod 2) (1 : ZMod 2) * 0) := by
  rw [fqOrder_one, mul_zero, associated_zero_iff]; exact one_ne_zero

end Witnesses

end PaperLib.Polynomial
