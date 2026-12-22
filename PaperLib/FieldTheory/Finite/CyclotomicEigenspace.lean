module

public import PaperLib.FieldTheory.Finite.CompletelyNormalElement
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import PaperLib.FieldTheory.Finite.CyclotomicOrderBound
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Cyclotomic Frobenius Eigenspaces and Non-Characteristic Prime-Power Extensions

This module develops the cyclotomic Frobenius eigenspace decomposition and proves the
Blessenohl--Johnsen existence theorem for finite-field extensions of prime-power degree $\ell^a$
with $\ell \nmid |F|$:

1. **Cyclotomic Frobenius eigenspaces (`FiniteField.cyclotomicSubspace`)**:
   $V_c = \ker(\Phi_{\ell^c}(\phi)) \le E$ for the $F$-linear Frobenius endomorphism $\phi$,
   compatibility $\Phi_{\ell^{c - b}}(\phi^{\ell^b}) = \Phi_{\ell^c}(\phi)$ over
   $M = \mathrm{frobeniusPow}\,F\,E\,\ell^b$
   (`FiniteField.aeval_frobeniusLinearMap_pow_cyclotomic_eq`), total span and direct-sum
   independence (`FiniteField.iSup_cyclotomicSubspace_eq_top`,
   `FiniteField.iSupIndep_cyclotomicSubspace`), dimension $\dim_F V_c = \varphi(\ell^c)$
   (`FiniteField.finrank_cyclotomicSubspace`), and irreducible factor degrees
   (`FiniteField.natDegree_dvd_cyclotomic_prime_pow`).
2. **Non-characteristic prime-power theorem
   (`FiniteField.exists_isCompletelyNormalElement_of_finrank_eq_prime_pow_coprime`)**:
   combining the cyclotomic union bound (`FiniteField.sum_cyclotomic_unionBound_lt_one`) with a
   polynomial-cofactor avoidance argument yields an element $\alpha_c \in V_c$ generating $V_c$
   over every lower Frobenius subfield $M_b[\phi_b]$ ($b < c$), whose sum
   $\alpha = \sum_{c = 0}^a \alpha_c$ is completely normal over $F$.

## Main declarations

- `FiniteField.cyclotomicSubspace`, `FiniteField.cyclotomicSubspace_def`,
  `FiniteField.mem_cyclotomicSubspace_iff`,
  `FiniteField.aeval_frobeniusLinearMap_pow_cyclotomic_eq`,
  `FiniteField.iSup_cyclotomicSubspace_eq_top`, `FiniteField.iSupIndep_cyclotomicSubspace`,
  `FiniteField.finrank_cyclotomicSubspace`, `FiniteField.natDegree_dvd_cyclotomic_prime_pow`.
- `FiniteField.exists_isCompletelyNormalElement_of_finrank_eq_prime_pow_coprime`.

## References

* Patrik Lundström, *An infinite completely normal basis theorem*, arXiv:2610.22247 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace FiniteField

/-! ### 1. Cyclotomic Eigenspaces and Factor Degrees -/

section CyclotomicEigenspace

/-- The $\ell^c$-th cyclotomic eigenspace
$V_c = \ker(\Phi_{\ell^c}(\phi)) \le E$ of the $F$-linear Frobenius endomorphism $\phi$. -/
noncomputable def cyclotomicSubspace (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    (ℓ c : ℕ) : Submodule F E :=
  LinearMap.ker (aeval (frobeniusLinearMap F E) (cyclotomic (ℓ ^ c) F))

/-- Definitional unfolding of `FiniteField.cyclotomicSubspace`. -/
theorem cyclotomicSubspace_def (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    (ℓ c : ℕ) :
    cyclotomicSubspace F E ℓ c =
      LinearMap.ker (aeval (frobeniusLinearMap F E) (cyclotomic (ℓ ^ c) F)) := by
  rfl

/-- An element $x \in E$ lies in `FiniteField.cyclotomicSubspace F E ℓ c` if and only if
$\Phi_{\ell^c}(\phi)(x) = 0$. -/
@[simp, grind =]
theorem mem_cyclotomicSubspace_iff {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {ℓ c : ℕ} {x : E} :
    x ∈ cyclotomicSubspace F E ℓ c ↔
      aeval (frobeniusLinearMap F E) (cyclotomic (ℓ ^ c) F) x = 0 := by
  rfl

/-- Compatibility of cyclotomic Frobenius evaluation along intermediate fields: for $b < c$ and
$M$ of degree $\ell^b$ over $F$, evaluating $\Phi_{\ell^{c - b}}$ at the $M$-Frobenius
endomorphism agrees pointwise with $\Phi_{\ell^c}(\phi)$. -/
theorem aeval_frobeniusLinearMap_pow_cyclotomic_eq (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (M : IntermediateField F E) [Fintype M]
    {ℓ b c : ℕ} (hℓ : ℓ.Prime) (hM : Module.finrank F M = ℓ ^ b) (hbc : b < c) (x : E) :
    aeval (frobeniusLinearMap M E) (cyclotomic (ℓ ^ (c - b)) M) x =
      aeval (frobeniusLinearMap F E) (cyclotomic (ℓ ^ c) F) x := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hbc
  have hcb : c - b = k + 1 := by omega
  have hc : c = (b + k) + 1 := by omega
  rw [hcb, hc, cyclotomic_prime_pow_eq_geom_sum hℓ, cyclotomic_prime_pow_eq_geom_sum hℓ]
  simp only [map_sum, LinearMap.sum_apply, map_pow, aeval_X]
  have hcard : Fintype.card M = Fintype.card F ^ ℓ ^ b := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := M), hM,
      Nat.card_eq_fintype_card]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, ← pow_mul, frobeniusLinearMap_pow_apply, frobeniusLinearMap_pow_apply, hcard,
    ← pow_mul, pow_add ℓ b k]
  ring_nf

private lemma finrank_ker_aeval_of_dvd_minpoly {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {f : Module.End K V} (hf : f.IsCyclicEnd)
    {p : K[X]} (hp : p ∣ minpoly K f) :
    Module.finrank K (LinearMap.ker (aeval f p)) = p.natDegree := by
  classical
  obtain ⟨v, hv⟩ := Module.End.isCyclicEnd_iff.mp hf
  have hmin0 : minpoly K f ≠ 0 := minpoly.ne_zero (LinearMap.isIntegral f)
  obtain ⟨r, hr⟩ := hp
  have hp0 : p ≠ 0 := left_ne_zero_of_mul (hr ▸ hmin0)
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hmin0)
  let g : K[X] →ₗ[K] LinearMap.ker (aeval f p) :=
    { toFun := fun s ↦ ⟨aeval f (r * s) v, by
        rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul,
          show p * (r * s) = minpoly K f * s by rw [hr, mul_assoc], map_mul, minpoly.aeval,
          zero_mul, LinearMap.zero_apply]⟩
      map_add' := fun s₁ s₂ ↦ by ext; simp [mul_add]
      map_smul' := fun c s ↦ by
        ext
        simp }
  have hker : LinearMap.ker g = (Ideal.span {p}).restrictScalars K := by
    ext s
    rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero]
    change aeval f (r * s) v = 0 ↔ s ∈ Ideal.span {p}
    rw [← Module.End.mem_krylovAnnihilator_iff, hv.krylovAnnihilator_eq_span_minpoly,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton, hr, mul_comm p r,
      mul_dvd_mul_iff_left hr0]
  have hsurj : Function.Surjective g := by
    rintro ⟨x, hx⟩
    obtain ⟨q, hq⟩ := Module.End.mem_krylovSubmodule_iff_exists_aeval.mp
      (hv.krylovSubmodule_eq_top ▸ Submodule.mem_top : x ∈ f.krylovSubmodule v)
    have hmem : p * q ∈ Ideal.span {minpoly K f} := by
      rw [← hv.krylovAnnihilator_eq_span_minpoly, Module.End.mem_krylovAnnihilator_iff, map_mul,
        mul_apply_eq_comp, hq]
      exact LinearMap.mem_ker.mp hx
    have hdvd : r ∣ q := (mul_dvd_mul_iff_left hp0).mp (hr ▸ Ideal.mem_span_singleton.mp hmem)
    obtain ⟨s, rfl⟩ := hdvd
    exact ⟨s, Subtype.ext hq⟩
  have heq : (K[X] ⧸ Ideal.span {p}) ≃ₗ[K] LinearMap.ker (aeval f p) :=
    (Submodule.Quotient.restrictScalarsEquiv K (Ideal.span {p})).symm.trans <|
      (Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hsurj)
  rw [← heq.finrank_eq, finrank_quotient_span_eq_natDegree]

private lemma neZero_prime_pow_cast_of_not_dvd {K : Type*} [Field K] [Fintype K] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ Fintype.card K) (m : ℕ) :
    ((ℓ ^ m : ℕ) : K) ≠ 0 := by
  obtain ⟨p, hchar, f, hp, hcard⟩ := FiniteField.card' K
  have hp_ne : p ≠ ℓ := by
    rintro rfl
    exact hndvd (hcard ▸ dvd_pow_self p f.ne_zero)
  have hnot : ¬ p ∣ ℓ ^ m := fun h ↦
    hp_ne ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp (hp.dvd_of_dvd_pow h))
  exact mt (CharP.cast_eq_zero_iff K p (ℓ ^ m)).mp hnot

private lemma prod_cyclotomic_range_prime_pow {R : Type*} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (a : ℕ) :
    ∏ c ∈ Finset.range (a + 1), cyclotomic (ℓ ^ c) R = X ^ ℓ ^ a - 1 := by
  have hprod := prod_cyclotomic_eq_X_pow_sub_one (pow_pos hℓ.pos a) R
  rw [Nat.divisors_prime_pow hℓ, Finset.prod_map] at hprod
  exact hprod

private lemma isCoprime_of_mul_dvd_squarefree {K : Type*} [Field K] {a b f : K[X]}
    (hsq : Squarefree f) (hdvd : a * b ∣ f) : IsCoprime a b := by
  classical
  set d := EuclideanDomain.gcd a b
  have hd : IsUnit d := hsq d ((mul_dvd_mul (EuclideanDomain.gcd_dvd_left a b)
    (EuclideanDomain.gcd_dvd_right a b)).trans hdvd)
  rcases hd with ⟨u, hu⟩
  refine ⟨EuclideanDomain.gcdA a b * ↑u⁻¹, EuclideanDomain.gcdB a b * ↑u⁻¹, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab a b
  calc EuclideanDomain.gcdA a b * ↑u⁻¹ * a + EuclideanDomain.gcdB a b * ↑u⁻¹ * b
      = (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) * ↑u⁻¹ := by ring
    _ = d * ↑u⁻¹ := by rw [← hbez]
    _ = (u : K[X]) * ↑u⁻¹ := by rw [hu]
    _ = 1 := Units.mul_inv u

private lemma pairwise_isCoprime_cyclotomic_prime_pow (K : Type*) [Field K] [Fintype K]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ Fintype.card K) :
    Pairwise (fun c₁ c₂ : ℕ ↦ IsCoprime (cyclotomic (ℓ ^ c₁) K) (cyclotomic (ℓ ^ c₂) K)) := by
  have hlt_cop : ∀ {c₁ c₂ : ℕ}, c₁ < c₂ →
      IsCoprime (cyclotomic (ℓ ^ c₁) K) (cyclotomic (ℓ ^ c₂) K) := by
    intro c₁ c₂ hlt
    have hsep : Separable (X ^ ℓ ^ c₂ - 1 : K[X]) := by
      simpa using separable_X_pow_sub_C (1 : K) (neZero_prime_pow_cast_of_not_dvd hℓ hndvd c₂)
        one_ne_zero
    have hsq := hsep.squarefree
    have hprod := prod_cyclotomic_range_prime_pow (R := K) hℓ c₂
    have hc₁ : c₁ ∈ (Finset.range (c₂ + 1)).erase c₂ :=
      Finset.mem_erase.mpr ⟨hlt.ne, Finset.mem_range.mpr (by omega)⟩
    have hc₂ : c₂ ∈ Finset.range (c₂ + 1) := Finset.mem_range.mpr (by omega)
    have hmul : cyclotomic (ℓ ^ c₁) K * cyclotomic (ℓ ^ c₂) K ∣ X ^ ℓ ^ c₂ - 1 := by
      rw [← hprod, mul_comm]
      have h1 := Finset.mul_prod_erase (Finset.range (c₂ + 1)) (fun c ↦ cyclotomic (ℓ ^ c) K) hc₂
      have h2 := Finset.dvd_prod_of_mem (fun c ↦ cyclotomic (ℓ ^ c) K) hc₁
      rw [← h1]
      exact mul_dvd_mul_left _ h2
    exact isCoprime_of_mul_dvd_squarefree hsq hmul
  intro c₁ c₂ hne
  rcases Nat.lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · exact hlt_cop hlt
  · exact (hne rfl).elim
  · exact (hlt_cop hgt).symm

private lemma sup_ker_aeval_finset_eq {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (g : ι → K[X])
    (hcop : ∀ i j, i ≠ j → IsCoprime (g i) (g j)) (s : Finset ι) :
    s.sup (fun i ↦ LinearMap.ker (aeval f (g i))) = LinearMap.ker (aeval f (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.prod_empty, map_one, Module.End.one_eq_id, LinearMap.ker_id]
  | insert a s ha ih =>
    rw [Finset.sup_insert, ih, Finset.prod_insert ha]
    have hcop_a : IsCoprime (g a) (∏ i ∈ s, g i) :=
      IsCoprime.prod_right fun i hi ↦ hcop a i (fun heq ↦ ha (heq ▸ hi))
    exact Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime f hcop_a

/-- When $[E : F] = \ell^a$ with $\ell \nmid |F|$, the cyclotomic eigenspaces $V_c$
($0 \le c \le a$) span $E$. -/
theorem iSup_cyclotomicSubspace_eq_top (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {ℓ a : ℕ} (hℓ : ℓ.Prime)
    (hndvd : ¬ ℓ ∣ Fintype.card F) (hfin : Module.finrank F E = ℓ ^ a) :
    ⨆ c : Fin (a + 1), cyclotomicSubspace F E ℓ c = ⊤ := by
  classical
  rw [← Finset.sup_univ_eq_iSup]
  have hcop := pairwise_isCoprime_cyclotomic_prime_pow F hℓ hndvd
  have hsup := sup_ker_aeval_finset_eq (frobeniusLinearMap F E)
    (fun c : Fin (a + 1) ↦ cyclotomic (ℓ ^ (c : ℕ)) F)
    (fun i j hij ↦ hcop (Fin.val_ne_of_ne hij)) Finset.univ
  have hprod : ∏ c : Fin (a + 1), cyclotomic (ℓ ^ (c : ℕ)) F = X ^ ℓ ^ a - 1 := by
    rw [Fin.prod_univ_eq_prod_range (fun c ↦ cyclotomic (ℓ ^ c) F)]
    exact prod_cyclotomic_range_prime_pow hℓ a
  change Finset.univ.sup (fun c : Fin (a + 1) ↦
    LinearMap.ker (aeval (frobeniusLinearMap F E) (cyclotomic (ℓ ^ (c : ℕ)) F))) = ⊤
  rw [hsup, hprod, ← hfin, ← minpoly_frobeniusLinearMap F E, minpoly.aeval, LinearMap.ker_zero]

/-- When $\ell \nmid |F|$, the cyclotomic eigenspaces $V_c$ ($0 \le c \le a$) are independent. -/
theorem iSupIndep_cyclotomicSubspace (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {ℓ a : ℕ} (hℓ : ℓ.Prime)
    (hndvd : ¬ ℓ ∣ Fintype.card F) :
    iSupIndep (fun c : Fin (a + 1) ↦ cyclotomicSubspace F E ℓ c) := by
  classical
  rw [iSupIndep_def]
  intro c
  have hcop := pairwise_isCoprime_cyclotomic_prime_pow F hℓ hndvd
  have hsup_eq : (⨆ (j : Fin (a + 1)) (_ : j ≠ c), cyclotomicSubspace F E ℓ j) =
      (Finset.univ.erase c).sup (fun j : Fin (a + 1) ↦ cyclotomicSubspace F E ℓ j) := by
    rw [Finset.sup_eq_iSup]
    simp [Finset.mem_erase]
  rw [hsup_eq]
  have hsup := sup_ker_aeval_finset_eq (frobeniusLinearMap F E)
    (fun j : Fin (a + 1) ↦ cyclotomic (ℓ ^ (j : ℕ)) F)
    (fun i j hij ↦ hcop (Fin.val_ne_of_ne hij)) (Finset.univ.erase c)
  change Disjoint (LinearMap.ker (aeval (frobeniusLinearMap F E) (cyclotomic (ℓ ^ (c : ℕ)) F)))
    ((Finset.univ.erase c).sup (fun j : Fin (a + 1) ↦
      LinearMap.ker (aeval (frobeniusLinearMap F E) (cyclotomic (ℓ ^ (j : ℕ)) F))))
  rw [hsup]
  refine Polynomial.disjoint_ker_aeval_of_isCoprime (frobeniusLinearMap F E) ?_
  exact IsCoprime.prod_right fun j hj ↦ hcop (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj).symm)

/-- When $[E : F] = \ell^a$ and $c \le a$, the cyclotomic eigenspace $V_c$ has $F$-dimension
$\varphi(\ell^c)$. -/
theorem finrank_cyclotomicSubspace (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {ℓ a c : ℕ}
    (hfin : Module.finrank F E = ℓ ^ a) (hc : c ≤ a) :
    Module.finrank F (cyclotomicSubspace F E ℓ c) = (ℓ ^ c).totient := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hdvd : cyclotomic (ℓ ^ c) F ∣ minpoly F (frobeniusLinearMap F E) := by
    rw [minpoly_frobeniusLinearMap, hfin]
    have hc_dvd : ℓ ^ c ∣ ℓ ^ a := Nat.pow_dvd_pow ℓ hc
    rcases hc_dvd with ⟨k, hk⟩
    refine (cyclotomic.dvd_X_pow_sub_one (ℓ ^ c) F).trans ?_
    rw [hk, pow_mul]
    simpa using sub_dvd_pow_sub_pow (X ^ ℓ ^ c : F[X]) 1 k
  rw [cyclotomicSubspace_def,
    finrank_ker_aeval_of_dvd_minpoly (isCyclicEnd_frobeniusLinearMap F E) hdvd,
    natDegree_cyclotomic]

/-- Over a finite field $K$ with $\ell \nmid |K|$, every irreducible factor $P \in K[X]$ of
$\Phi_{\ell^k}(X)$ has degree equal to the multiplicative order of $|K|$ modulo $\ell^k$. -/
theorem natDegree_dvd_cyclotomic_prime_pow {K : Type*} [Field K] [Fintype K] {ℓ k : ℕ}
    (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ Fintype.card K) {P : K[X]}
    (hP : P ∣ cyclotomic (ℓ ^ k) K) (hPirr : Irreducible P) :
    P.natDegree = orderOf (Fintype.card K : ZMod (ℓ ^ k)) := by
  obtain ⟨p, _, f, hp, hcard⟩ := FiniteField.card' K
  have _ : Fact p.Prime := ⟨hp⟩
  have hp_ne : p ≠ ℓ := by
    rintro rfl
    exact hndvd (hcard ▸ dvd_pow_self p f.ne_zero)
  have hcop : p.Coprime (ℓ ^ k) := (hp.coprime_iff_not_dvd.mpr fun h ↦
    hp_ne ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h)).pow_right k
  rw [Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible hcard hcop hP hPirr,
    ← orderOf_units, ZMod.coe_unitOfCoprime, ← hcard]

end CyclotomicEigenspace

/-! ### 2. Inductive Choice and Non-Characteristic Prime-Power Theorem -/

section NonCharPrimePow

private lemma eval_one_cyclotomic_prime_pow_natCast {K : Type*} [Field K] {ℓ k : ℕ}
    (hℓ : ℓ.Prime) (hk : 1 ≤ k) :
    (cyclotomic (ℓ ^ k) K).eval 1 = (ℓ : K) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [cyclotomic_prime_pow_eq_geom_sum hℓ, ← coe_evalRingHom, map_sum]
  simp

private lemma cyclotomic_dvd_minpoly_frobeniusLinearMap (M E : Type*) [Field M] [Fintype M]
    [Field E] [Finite E] [Algebra M E] {ℓ r s : ℕ} (hfin : Module.finrank M E = ℓ ^ s)
    (hrs : r ≤ s) :
    cyclotomic (ℓ ^ r) M ∣ minpoly M (frobeniusLinearMap M E) := by
  rw [minpoly_frobeniusLinearMap, hfin]
  obtain ⟨k, hk⟩ := Nat.pow_dvd_pow ℓ hrs
  refine (cyclotomic.dvd_X_pow_sub_one (ℓ ^ r) M).trans ?_
  rw [hk, pow_mul]
  simpa using sub_dvd_pow_sub_pow (X ^ ℓ ^ r : M[X]) 1 k

private lemma card_bad_cyclotomic_layer (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {ℓ a b c : ℕ} (hℓ : ℓ.Prime)
    (hndvd : ¬ ℓ ∣ Fintype.card F) (hfin : Module.finrank F E = ℓ ^ a) (hca : c ≤ a)
    (hbc : b < c) [Fintype (cyclotomicSubspace F E ℓ c)]
    [DecidableEq E]
    [Fintype (IntermediateField.frobeniusPow F E (ℓ ^ b))] :
    let M := IntermediateField.frobeniusPow F E (ℓ ^ b)
    let fb := cyclotomic (ℓ ^ (c - b)) M
    let Sb := (UniqueFactorizationMonoid.normalizedFactors fb).toFinset
    let bad := Sb.biUnion fun P ↦ Finset.univ.filter fun x : cyclotomicSubspace F E ℓ c ↦
      aeval (frobeniusLinearMap M E) (fb /ₘ normalize P) (x : E) = 0
    (bad.card : ℚ) ≤ (Fintype.card (cyclotomicSubspace F E ℓ c) : ℚ) *
      (((ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1)) /
        ((orderOf ((Fintype.card F : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b) : ℚ) *
          (Fintype.card F : ℚ) ^
            (ℓ ^ b * orderOf ((Fintype.card F : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b)))) := by
  intro M fb Sb bad
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional M E := Module.Finite.of_finite
  set q := Fintype.card F
  have hba : b ≤ a := hbc.le.trans hca
  have hM_fin : Module.finrank F M = ℓ ^ b :=
    IntermediateField.finrank_frobeniusPow_of_dvd (hfin ▸ Nat.pow_dvd_pow ℓ hba)
  have hME_fin : Module.finrank M E = ℓ ^ (a - b) := by
    have hmul := Module.finrank_mul_finrank F M E
    have hpow : ℓ ^ b * ℓ ^ (a - b) = ℓ ^ a := by rw [← pow_add, Nat.add_sub_cancel' hba]
    rw [hM_fin, hfin, ← hpow] at hmul
    exact mul_left_cancel₀ (pow_ne_zero b hℓ.ne_zero) hmul
  have hcard_M : Fintype.card M = q ^ ℓ ^ b := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := M), hM_fin,
      Nat.card_eq_fintype_card]
  have hnot_M : ¬ ℓ ∣ Fintype.card M := fun h ↦
    hndvd (hℓ.dvd_of_dvd_pow (hcard_M ▸ h))
  have hcard_eq : (Fintype.card M : ZMod (ℓ ^ (c - b))) = (q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b := by
    rw [hcard_M, Nat.cast_pow]
  have hV_card : Fintype.card (cyclotomicSubspace F E ℓ c) = q ^ (ℓ ^ c).totient := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
      finrank_cyclotomicSubspace F hfin hca, Nat.card_eq_fintype_card]
  set φb := frobeniusLinearMap M E
  set db := orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b)
  have hdb_pos : 0 < db := by
    have _ : NeZero (ℓ ^ (c - b)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
    have hcop : q.Coprime (ℓ ^ (c - b)) := (hℓ.coprime_iff_not_dvd.mpr hndvd).symm.pow_right _
    let u : (ZMod (ℓ ^ (c - b)))ˣ := ZMod.unitOfCoprime q hcop ^ ℓ ^ b
    have hu : (u : ZMod (ℓ ^ (c - b))) = (q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b := by simp [u]
    rw [show db = orderOf (u : ZMod (ℓ ^ (c - b))) by rw [hu], orderOf_units]
    exact orderOf_pos u
  have hSb_card : (Sb.card : ℚ) ≤ ((ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1)) / (db : ℚ) := by
    obtain ⟨p₀, _, f₀, hp₀, hcard₀⟩ := FiniteField.card' M
    have _ : Fact p₀.Prime := ⟨hp₀⟩
    have hp₀_ne : p₀ ≠ ℓ := by
      rintro rfl; exact hnot_M (hcard₀ ▸ dvd_pow_self p₀ f₀.ne_zero)
    have hcop₀ : p₀.Coprime (ℓ ^ (c - b)) := (hp₀.coprime_iff_not_dvd.mpr fun h ↦
      hp₀_ne ((Nat.prime_dvd_prime_iff_eq hp₀ hℓ).mp h)).pow_right _
    have hcard_norm := Polynomial.normalizedFactors_cyclotomic_card (K := M) hcard₀ hcop₀
    have hord_eq : orderOf (ZMod.unitOfCoprime (p₀ ^ (f₀ : ℕ)) (hcop₀.pow_left (f₀ : ℕ))) = db := by
      rw [← orderOf_units, ZMod.coe_unitOfCoprime, ← hcard₀, hcard_eq]
    rw [hord_eq] at hcard_norm
    have hnat : Sb.card * db ≤ ℓ ^ (c - b - 1) * (ℓ - 1) := by
      change (UniqueFactorizationMonoid.normalizedFactors fb).toFinset.card * db ≤ _
      rw [hcard_norm, Nat.totient_prime_pow hℓ (by omega)]; exact Nat.div_mul_le_self _ db
    have hrat : (Sb.card : ℚ) * (db : ℚ) ≤ (ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1) := by
      have h1 : ((ℓ ^ (c - b - 1) * (ℓ - 1) : ℕ) : ℚ) = (ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hℓ.pos, Nat.cast_one]
      rw [← h1]; exact_mod_cast hnat
    exact (le_div_iff₀ (by exact_mod_cast hdb_pos)).mpr hrat
  have hP_card : ∀ P ∈ Sb,
      ((Finset.univ.filter fun x : cyclotomicSubspace F E ℓ c ↦
        aeval φb (fb /ₘ normalize P) (x : E) = 0).card : ℚ) =
        (Fintype.card (cyclotomicSubspace F E ℓ c) : ℚ) / (q : ℚ) ^ (ℓ ^ b * db) := by
    intro P hP
    have hPmem := Multiset.mem_toFinset.mp hP
    have hP0 := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hPmem
    have hPirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hPmem
    have hPdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPmem
    have hPdeg : P.natDegree = db := by
      rw [natDegree_dvd_cyclotomic_prime_pow hℓ hnot_M hPdvd hPirr, hcard_eq]
    have hnorm_mon : (normalize P).Monic := Polynomial.monic_normalize hP0
    set Q := fb /ₘ normalize P
    have hQ_mul : normalize P * Q = fb := by
      have h := modByMonic_add_div fb (normalize P)
      rwa [(modByMonic_eq_zero_iff_dvd hnorm_mon).mpr (normalize_dvd_iff.mpr hPdvd), zero_add] at h
    have hQ_dvd_fb : Q ∣ fb := ⟨normalize P, by rw [mul_comm, hQ_mul]⟩
    have hQ_dvd_min : Q ∣ minpoly M φb :=
      hQ_dvd_fb.trans (cyclotomic_dvd_minpoly_frobeniusLinearMap M E hME_fin (by omega))
    have hfin_kerQ : Module.finrank M (LinearMap.ker (aeval φb Q)) =
        (ℓ ^ (c - b)).totient - db := by
      rw [finrank_ker_aeval_of_dvd_minpoly (isCyclicEnd_frobeniusLinearMap M E) hQ_dvd_min,
        Polynomial.natDegree_divByMonic fb hnorm_mon, natDegree_cyclotomic, natDegree_normalize,
        hPdeg]
    let _ := Fintype.ofFinite (LinearMap.ker (aeval φb Q))
    have hbij : (Finset.univ.filter fun x : cyclotomicSubspace F E ℓ c ↦
        aeval φb Q (x : E) = 0) ≃ LinearMap.ker (aeval φb Q) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨(x : E), LinearMap.mem_ker.mpr (Finset.mem_filter.mp hx).2⟩
        invFun := fun ⟨y, hy⟩ ↦
          have hyV : y ∈ cyclotomicSubspace F E ℓ c := by
            rw [mem_cyclotomicSubspace_iff,
              ← aeval_frobeniusLinearMap_pow_cyclotomic_eq F M hℓ hM_fin hbc]
            change aeval φb fb y = 0
            rw [← hQ_mul, map_mul, mul_apply_eq_comp, LinearMap.mem_ker.mp hy, map_zero]
          ⟨⟨y, hyV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, LinearMap.mem_ker.mp hy⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have htot_mul : ℓ ^ b * (ℓ ^ (c - b)).totient = (ℓ ^ c).totient := by
      rw [Nat.totient_prime_pow hℓ (by omega), Nat.totient_prime_pow hℓ (by omega),
        ← mul_assoc, ← pow_add, show b + (c - b - 1) = c - 1 by omega]
    have hdb_le : db ≤ (ℓ ^ (c - b)).totient := by
      rw [← hPdeg, ← natDegree_cyclotomic (ℓ ^ (c - b)) M]
      exact Polynomial.natDegree_le_of_dvd hPdvd (cyclotomic_ne_zero _ _)
    have hcard_filt : (Finset.univ.filter fun x : cyclotomicSubspace F E ℓ c ↦
        aeval φb Q (x : E) = 0).card = q ^ ((ℓ ^ c).totient - ℓ ^ b * db) := by
      rw [← Fintype.card_coe, Fintype.card_congr hbij, ← Nat.card_eq_fintype_card,
        Module.natCard_eq_pow_finrank (K := M), hfin_kerQ, Nat.card_eq_fintype_card, hcard_M,
        ← pow_mul, Nat.mul_sub_left_distrib, htot_mul]
    rw [hcard_filt, hV_card, eq_div_iff (by positivity)]
    norm_cast
    rw [← pow_add, Nat.sub_add_cancel ((Nat.mul_le_mul_left _ hdb_le).trans_eq htot_mul)]
  calc (bad.card : ℚ)
      ≤ ∑ P ∈ Sb, ((Finset.univ.filter fun x : cyclotomicSubspace F E ℓ c ↦
          aeval φb (fb /ₘ normalize P) (x : E) = 0).card : ℚ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ _P ∈ Sb, (Fintype.card (cyclotomicSubspace F E ℓ c) : ℚ) / (q : ℚ) ^ (ℓ ^ b * db) :=
        Finset.sum_congr rfl hP_card
    _ = (Sb.card : ℚ) *
          ((Fintype.card (cyclotomicSubspace F E ℓ c) : ℚ) / (q : ℚ) ^ (ℓ ^ b * db)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1)) / (db : ℚ)) *
          ((Fintype.card (cyclotomicSubspace F E ℓ c) : ℚ) / (q : ℚ) ^ (ℓ ^ b * db)) := by gcongr
    _ = (Fintype.card (cyclotomicSubspace F E ℓ c) : ℚ) *
          (((ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1)) / ((db : ℚ) * (q : ℚ) ^ (ℓ ^ b * db))) := by ring

private lemma cyclotomicSubspace_le_krylov_of_avoid (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {ℓ a b c : ℕ} (hℓ : ℓ.Prime)
    (hfin : Module.finrank F E = ℓ ^ a) (hca : c ≤ a) (hbc : b < c)
    [DecidableEq E] [Fintype (IntermediateField.frobeniusPow F E (ℓ ^ b))] {αc : E}
    (hαc_V : αc ∈ cyclotomicSubspace F E ℓ c)
    (havoid : ∀ P ∈ (UniqueFactorizationMonoid.normalizedFactors
        (cyclotomic (ℓ ^ (c - b)) (IntermediateField.frobeniusPow F E (ℓ ^ b)))).toFinset,
      aeval (frobeniusLinearMap (IntermediateField.frobeniusPow F E (ℓ ^ b)) E)
        (cyclotomic (ℓ ^ (c - b)) (IntermediateField.frobeniusPow F E (ℓ ^ b)) /ₘ normalize P)
        αc ≠ 0) :
    cyclotomicSubspace F E ℓ c ≤
      ((frobeniusLinearMap (IntermediateField.frobeniusPow F E (ℓ ^ b)) E).krylovSubmodule
        αc).restrictScalars F := by
  let M := IntermediateField.frobeniusPow F E (ℓ ^ b)
  let φb := frobeniusLinearMap M E
  let fb := cyclotomic (ℓ ^ (c - b)) M
  have _ : FiniteDimensional M E := Module.Finite.of_finite
  have hba : b ≤ a := hbc.le.trans hca
  have hM_fin : Module.finrank F M = ℓ ^ b :=
    IntermediateField.finrank_frobeniusPow_of_dvd (hfin ▸ Nat.pow_dvd_pow ℓ hba)
  have hME_fin : Module.finrank M E = ℓ ^ (a - b) := by
    have hmul := Module.finrank_mul_finrank F M E
    have hpow : ℓ ^ b * ℓ ^ (a - b) = ℓ ^ a := by rw [← pow_add, Nat.add_sub_cancel' hba]
    rw [hM_fin, hfin, ← hpow] at hmul
    exact mul_left_cancel₀ (pow_ne_zero b hℓ.ne_zero) hmul
  have hfb_ann : fb ∈ φb.krylovAnnihilator αc := by
    rw [Module.End.mem_krylovAnnihilator_iff,
      aeval_frobeniusLinearMap_pow_cyclotomic_eq F M hℓ hM_fin hbc]
    exact hαc_V
  let I := φb.krylovAnnihilator αc
  let g := Submodule.IsPrincipal.generator I
  have hI : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  obtain ⟨h, hh⟩ : g ∣ fb := Ideal.mem_span_singleton.mp (hI ▸ hfb_ann)
  have h_unit : IsUnit h := by
    by_contra hnu
    have hfb0 : fb ≠ 0 := cyclotomic_ne_zero _ _
    have hne0 : h ≠ 0 := right_ne_zero_of_mul (hh ▸ hfb0)
    obtain ⟨P, hPh⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hne0 hnu
    have hPfb : P ∈ UniqueFactorizationMonoid.normalizedFactors fb := Multiset.mem_of_le
      ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hne0 hfb0).mp
        ⟨g, by rw [mul_comm, hh]⟩) hPh
    obtain ⟨h', hh'⟩ : normalize P ∣ h :=
      normalize_dvd_iff.mpr (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPh)
    have hPmon := Polynomial.monic_normalize
      (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hPfb)
    have hQ_mul : normalize P * (fb /ₘ normalize P) = fb := by
      have hm := modByMonic_add_div fb (normalize P)
      rwa [(modByMonic_eq_zero_iff_dvd hPmon).mpr (normalize_dvd_iff.mpr
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPfb)), zero_add] at hm
    have hdiv_eq : fb /ₘ normalize P = g * h' :=
      mul_left_cancel₀ hPmon.ne_zero (by rw [hQ_mul, hh, hh']; ring)
    have hQ_ann : fb /ₘ normalize P ∈ I := by
      rw [hI, Ideal.mem_span_singleton, hdiv_eq]; exact dvd_mul_right g h'
    exact havoid P (Multiset.mem_toFinset.mpr hPfb)
      ((Module.End.mem_krylovAnnihilator_iff).mp hQ_ann)
  have hI_fb : I = Ideal.span {fb} := by
    rw [hI]; exact Ideal.span_singleton_eq_span_singleton.mpr ⟨h_unit.unit, hh.symm⟩
  have hfin_ker : Module.finrank M (LinearMap.ker (aeval φb fb)) = (ℓ ^ (c - b)).totient := by
    rw [finrank_ker_aeval_of_dvd_minpoly (isCyclicEnd_frobeniusLinearMap M E)
      (cyclotomic_dvd_minpoly_frobeniusLinearMap M E hME_fin (by omega)), natDegree_cyclotomic]
  have hfin_krylov : Module.finrank M (φb.krylovSubmodule αc) = (ℓ ^ (c - b)).totient := by
    rw [← (φb.krylovQuotientEquiv αc).finrank_eq]
    change Module.finrank M (M[X] ⧸ I) = _
    rw [hI_fb, finrank_quotient_span_eq_natDegree, natDegree_cyclotomic]
  have hle_ker : φb.krylovSubmodule αc ≤ LinearMap.ker (aeval φb fb) := by
    refine (φb.krylovSubmodule_le_iff_mem ?_).mpr (LinearMap.mem_ker.mpr
      ((Module.End.mem_krylovAnnihilator_iff).mp hfb_ann))
    intro y hy
    rw [Submodule.mem_comap, LinearMap.mem_ker]
    have hcomm : φb * aeval φb fb = aeval φb fb * φb :=
      calc φb * aeval φb fb = aeval φb X * aeval φb fb := by rw [aeval_X]
        _ = aeval φb (X * fb) := (map_mul _ _ _).symm
        _ = aeval φb (fb * X) := by rw [mul_comm]
        _ = aeval φb fb * φb := by rw [map_mul, aeval_X]
    rw [← mul_apply_eq_comp, ← hcomm, mul_apply_eq_comp, LinearMap.mem_ker.mp hy, map_zero]
  have heq_ker : φb.krylovSubmodule αc = LinearMap.ker (aeval φb fb) :=
    Submodule.eq_of_le_of_finrank_eq hle_ker (hfin_krylov.trans hfin_ker.symm)
  intro y hyV
  change y ∈ φb.krylovSubmodule αc
  rw [heq_ker, LinearMap.mem_ker, aeval_frobeniusLinearMap_pow_cyclotomic_eq F M hℓ hM_fin hbc]
  exact hyV

private lemma choose_cyclotomic_generator (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {ℓ a c : ℕ} (hℓ : ℓ.Prime)
    (hndvd : ¬ ℓ ∣ Fintype.card F) (hfin : Module.finrank F E = ℓ ^ a) (hca : c ≤ a) :
    ∃ αc : E, αc ∈ cyclotomicSubspace F E ℓ c ∧ (c = 0 → αc = 1) ∧
      ∀ b < c, let _ := Fintype.ofFinite (IntermediateField.frobeniusPow F E (ℓ ^ b));
        cyclotomicSubspace F E ℓ c ≤
          ((frobeniusLinearMap (IntermediateField.frobeniusPow F E (ℓ ^ b)) E).krylovSubmodule
            αc).restrictScalars F := by
  classical
  rcases eq_or_ne c 0 with rfl | hc_pos
  · refine ⟨1, ?_, fun _ ↦ rfl, fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
    rw [mem_cyclotomicSubspace_iff, pow_zero, cyclotomic_one]
    simp [frobeniusLinearMap_apply]
  · let _ := Fintype.ofFinite (cyclotomicSubspace F E ℓ c)
    let badOf : ℕ → Finset (cyclotomicSubspace F E ℓ c) := fun b ↦
      if _hbc : b < c then
        let _ := Fintype.ofFinite (IntermediateField.frobeniusPow F E (ℓ ^ b))
        let M := IntermediateField.frobeniusPow F E (ℓ ^ b)
        let fb := cyclotomic (ℓ ^ (c - b)) M
        (UniqueFactorizationMonoid.normalizedFactors fb).toFinset.biUnion fun P ↦
          Finset.univ.filter fun x : cyclotomicSubspace F E ℓ c ↦
            aeval (frobeniusLinearMap M E) (fb /ₘ normalize P) (x : E) = 0
      else ∅
    have hbad_lt : ((Finset.range c).biUnion badOf).card <
        Fintype.card (cyclotomicSubspace F E ℓ c) := by
      have hV_pos : (0 : ℚ) < Fintype.card (cyclotomicSubspace F E ℓ c) := by
        exact_mod_cast Fintype.card_pos
      have hlt_q : (((Finset.range c).biUnion badOf).card : ℚ) <
          Fintype.card (cyclotomicSubspace F E ℓ c) :=
        calc (((Finset.range c).biUnion badOf).card : ℚ)
            ≤ ∑ b ∈ Finset.range c, ((badOf b).card : ℚ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ b ∈ Finset.range c, (Fintype.card (cyclotomicSubspace F E ℓ c) : ℚ) *
                (((ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1)) /
                  ((orderOf ((Fintype.card F : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b) : ℚ) *
                    (Fintype.card F : ℚ) ^
                      (ℓ ^ b * orderOf ((Fintype.card F : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b)))) :=
              Finset.sum_le_sum fun b hb ↦ by
                have hbc : b < c := Finset.mem_range.mp hb
                let _ := Fintype.ofFinite (IntermediateField.frobeniusPow F E (ℓ ^ b))
                simpa [badOf, hbc] using card_bad_cyclotomic_layer F hℓ hndvd hfin hca hbc
          _ = (Fintype.card (cyclotomicSubspace F E ℓ c) : ℚ) * ∑ b ∈ Finset.range c, _ := by
              rw [← Finset.mul_sum]
          _ < (Fintype.card (cyclotomicSubspace F E ℓ c) : ℚ) * 1 :=
              mul_lt_mul_of_pos_left
                (sum_cyclotomic_unionBound_lt_one hℓ Fintype.one_lt_card hndvd) hV_pos
          _ = Fintype.card (cyclotomicSubspace F E ℓ c) := mul_one _
      exact_mod_cast hlt_q
    have hne : (Finset.univ \ (Finset.range c).biUnion badOf).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      exact Nat.sub_pos_of_lt hbad_lt
    obtain ⟨⟨αc, hαc_V⟩, hαc_good⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_biUnion, not_exists] at hαc_good
    refine ⟨αc, hαc_V, fun h0 ↦ (hc_pos h0).elim, fun b hbc ↦ ?_⟩
    let _ := Fintype.ofFinite (IntermediateField.frobeniusPow F E (ℓ ^ b))
    refine cyclotomicSubspace_le_krylov_of_avoid F hℓ hfin hca hbc hαc_V fun P hP h0 ↦ ?_
    apply hαc_good.2 b ⟨Finset.mem_range.mpr hbc, ?_⟩
    simp only [badOf, hbc, dite_true]
    exact Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩

/-- **Non-characteristic prime-power theorem**: if $[E : F] = \ell^a$ with $\ell$ prime and
$\ell \nmid |F|$, then $E / F$ admits a completely normal element. -/
theorem exists_isCompletelyNormalElement_of_finrank_eq_prime_pow_coprime (F : Type*)
    {E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E] {ℓ a : ℕ}
    (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ Fintype.card F) (hfin : Module.finrank F E = ℓ ^ a) :
    ∃ α : E, IsCompletelyNormalElement F α := by
  classical
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  set φ := frobeniusLinearMap F E
  let V : ℕ → Submodule F E := cyclotomicSubspace F E ℓ
  let M : ℕ → IntermediateField F E := fun b ↦ IntermediateField.frobeniusPow F E (ℓ ^ b)
  have hM_fin : ∀ b ≤ a, Module.finrank F (M b) = ℓ ^ b := fun b hb ↦
    IntermediateField.finrank_frobeniusPow_of_dvd (hfin ▸ Nat.pow_dvd_pow ℓ hb)
  choose αc hαc_mem hαc_zero hαc_gen using fun c (hc : c ≤ a) ↦
    choose_cyclotomic_generator F hℓ hndvd hfin hc
  let α : E := ∑ c : Fin (a + 1), αc c.val (Nat.le_of_lt_succ c.isLt)
  refine ⟨α, (isCompletelyNormalElement_iff_frobeniusPow F α).mpr fun d hd ↦ ?_⟩
  obtain ⟨b, hba, rfl⟩ := (Nat.dvd_prime_pow hℓ).mp (hfin ▸ hd)
  let _ := Fintype.ofFinite (M b)
  change IsNormalElement (M b) α
  rw [isNormalElement_iff_isCyclicVector, Module.End.isCyclicVector_def]
  set φb := frobeniusLinearMap (M b) E
  set K := φb.krylovSubmodule α
  have hK_invt : K ∈ φb.invtSubmodule := φb.krylovSubmodule_mem_invtSubmodule α
  have hK_aeval : ∀ (p : (M b)[X]) {y : E}, y ∈ K → aeval φb p y ∈ K := by
    intro p y hy
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, LinearMap.add_apply]; exact add_mem hp₁ hp₂
    | monomial n r =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        LinearMap.smul_apply]
      refine Submodule.smul_mem K r ?_
      induction n with
      | zero => simpa using hy
      | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hK_invt ih
  have hmem_Mb : ∀ c ≤ b, V c ≤ (M b).toSubmodule := fun c hcb x hx ↦ by
    have hxpow : aeval φ (X ^ ℓ ^ b - 1 : F[X]) x = 0 := by
      obtain ⟨k, hk⟩ := Nat.pow_dvd_pow ℓ hcb
      have hdvd : cyclotomic (ℓ ^ c) F ∣ X ^ ℓ ^ b - 1 := (cyclotomic.dvd_X_pow_sub_one _ F).trans
        (by rw [hk, pow_mul]; simpa using sub_dvd_pow_sub_pow (X ^ ℓ ^ c : F[X]) 1 k)
      obtain ⟨r, hr⟩ := hdvd
      rw [hr, mul_comm, map_mul, mul_apply_eq_comp, mem_cyclotomicSubspace_iff.mp hx, map_zero]
    rw [map_sub, map_pow, map_one, LinearMap.sub_apply, aeval_X, frobeniusLinearMap_pow_apply,
      one_apply_eq_self, sub_eq_zero] at hxpow
    change x ∈ IntermediateField.frobeniusPow F E (ℓ ^ b)
    rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card]; exact hxpow
  let α_le := ∑ c : Fin (a + 1), if c.val ≤ b then αc c.val (Nat.le_of_lt_succ c.isLt) else 0
  let α_gt := ∑ c : Fin (a + 1), if b < c.val then αc c.val (Nat.le_of_lt_succ c.isLt) else 0
  have hα_split : α = α_le + α_gt := by
    change ∑ c : Fin (a + 1), _ = _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ by
      by_cases hcb : c.val ≤ b
      · simp [hcb, show ¬ b < c.val by omega]
      · simp [hcb, show b < c.val by omega]
  have hα_le_mem : α_le ∈ M b := sum_mem fun c _ ↦ by
    by_cases hcb : c.val ≤ b
    · simp only [hcb, ite_true]; exact hmem_Mb c.val hcb (hαc_mem c.val (Nat.le_of_lt_succ c.isLt))
    · simp only [hcb, ite_false]; exact zero_mem _
  have hα_le_ne0 : α_le ≠ 0 := fun h0 ↦ by
    have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      (iSupIndep_cyclotomicSubspace F (a := a) hℓ hndvd) Finset.univ
      (fun c ↦ if c.val ≤ b then αc c.val (Nat.le_of_lt_succ c.isLt) else 0)
      (fun c _ ↦ by
        by_cases hcb : c.val ≤ b
        · simp only [hcb, ite_true]; exact hαc_mem c.val (Nat.le_of_lt_succ c.isLt)
        · simp only [hcb, ite_false]; exact zero_mem _)
      (by simpa [α_le] using h0) ⟨0, Nat.zero_lt_succ a⟩ (Finset.mem_univ _)
    simp only [Nat.zero_le, ite_true, hαc_zero 0 (Nat.zero_le a) rfl] at hind
    exact one_ne_zero hind
  let g : ℕ → (M b)[X] := fun c ↦ cyclotomic (ℓ ^ (c - b)) (M b)
  let P₀ : (M b)[X] := ∏ c ∈ Finset.Ico (b + 1) (a + 1), g c
  have haeval_gt0 : ∀ c ∈ Finset.Ico (b + 1) (a + 1), ∀ (hc : c ≤ a),
      aeval φb (g c) (αc c hc) = 0 := fun c hc hc_le ↦ by
    rw [aeval_frobeniusLinearMap_pow_cyclotomic_eq F (M b) hℓ (hM_fin b hba)
      (Finset.mem_Ico.mp hc).1]
    exact hαc_mem c hc_le
  have hP₀_gt : aeval φb P₀ α_gt = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hbc : b < c.val
    · simp only [hbc, ite_true]
      have hmem : c.val ∈ Finset.Ico (b + 1) (a + 1) := Finset.mem_Ico.mpr ⟨by omega, c.isLt⟩
      obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem g hmem
      change aeval φb (∏ i ∈ Finset.Ico (b + 1) (a + 1), g i) _ = 0
      rw [hr, mul_comm, map_mul, mul_apply_eq_comp,
        haeval_gt0 c.val hmem (Nat.le_of_lt_succ c.isLt), map_zero]
    · simp only [hbc, ite_false, map_zero]
  have hP₀_le : aeval φb P₀ α_le = (P₀.eval 1) • α_le := by
    have hfix : ∀ (p : (M b)[X]) (x : E), x ∈ M b → aeval φb p x = (p.eval 1) • x := by
      intro p x hx
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, LinearMap.add_apply, hp₁, hp₂, eval_add, add_smul]
      | monomial n r =>
        rw [aeval_monomial, eval_monomial, one_pow, mul_one, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, LinearMap.smul_apply]
        congr 1
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, frobeniusLinearMap_apply,
            ← Nat.card_eq_fintype_card]
          exact (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := M b)
            x).mpr ⟨⟨x, hx⟩, rfl⟩
    exact hfix P₀ α_le hα_le_mem
  have hndvd_Mb : ¬ ℓ ∣ Fintype.card (M b) := fun h ↦ by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := M b),
      hM_fin b hba, Nat.card_eq_fintype_card] at h
    exact hndvd (hℓ.dvd_of_dvd_pow h)
  have hP₀_eval_ne0 : P₀.eval 1 ≠ 0 := by
    have hval : P₀.eval 1 = (ℓ : M b) ^ (a - b) := by
      simp only [P₀, g, eval_prod]
      calc ∏ c ∈ Finset.Ico (b + 1) (a + 1), (cyclotomic (ℓ ^ (c - b)) (M b)).eval 1
          = ∏ _c ∈ Finset.Ico (b + 1) (a + 1), (ℓ : M b) := Finset.prod_congr rfl fun c hc ↦
            eval_one_cyclotomic_prime_pow_natCast hℓ (by have := (Finset.mem_Ico.mp hc).1; omega)
        _ = (ℓ : M b) ^ (a - b) := by rw [Finset.prod_const, Nat.card_Ico]; congr 1; omega
    rw [hval]
    have hne : ((ℓ ^ 1 : ℕ) : M b) ≠ 0 := neZero_prime_pow_cast_of_not_dvd hℓ hndvd_Mb 1
    exact pow_ne_zero _ (by simpa using hne)
  have h1_mem_K : (1 : E) ∈ K := by
    have hmem : aeval φb P₀ α ∈ K := hK_aeval P₀ (φb.mem_krylovSubmodule_self α)
    rw [hα_split, map_add, hP₀_gt, add_zero, hP₀_le] at hmem
    let u : M b := ⟨α_le, hα_le_mem⟩
    have hu0 : u ≠ 0 := fun h ↦ hα_le_ne0 (congrArg Subtype.val h)
    have hscal : (P₀.eval 1 * u) • (1 : E) = (P₀.eval 1) • α_le := by
      rw [mul_smul]; congr 1; rw [Algebra.smul_def, mul_one]; rfl
    rw [← hscal] at hmem
    have h1 := Submodule.smul_mem K (P₀.eval 1 * u)⁻¹ hmem
    rwa [← mul_smul, inv_mul_cancel₀ (mul_ne_zero hP₀_eval_ne0 hu0), one_smul] at h1
  have hMb_le_K : ∀ x ∈ M b, x ∈ K := fun x hx ↦ by
    have : (⟨x, hx⟩ : M b) • (1 : E) = x := by rw [Algebra.smul_def, mul_one]; rfl
    rw [← this]; exact Submodule.smul_mem K ⟨x, hx⟩ h1_mem_K
  have hα_gt_mem_K : α_gt ∈ K :=
    (show α - α_le = α_gt by rw [hα_split, add_sub_cancel_left]) ▸
      sub_mem (φb.mem_krylovSubmodule_self α) (hMb_le_K α_le hα_le_mem)
  have hcop_Mb := pairwise_isCoprime_cyclotomic_prime_pow (M b) hℓ hndvd_Mb
  have hαc_mem_K : ∀ c : Fin (a + 1), αc c.val (Nat.le_of_lt_succ c.isLt) ∈ K := fun c ↦ by
    by_cases hcb : c.val ≤ b
    · exact hMb_le_K _ (hmem_Mb c.val hcb (hαc_mem c.val (Nat.le_of_lt_succ c.isLt)))
    · have hbc : b < c.val := by omega
      have hmem : c.val ∈ Finset.Ico (b + 1) (a + 1) := Finset.mem_Ico.mpr ⟨by omega, c.isLt⟩
      set Q := ∏ c' ∈ (Finset.Ico (b + 1) (a + 1)).erase c.val, g c'
      obtain ⟨A, B, hbez⟩ : IsCoprime (g c.val) Q := IsCoprime.prod_right fun c' hc' ↦ hcop_Mb (by
        have hne := (Finset.mem_erase.mp hc').1
        have hc'1 := (Finset.mem_Ico.mp (Finset.mem_erase.mp hc').2).1; omega)
      have hBQ_eq : aeval φb (B * Q) α_gt = αc c.val (Nat.le_of_lt_succ c.isLt) := by
        rw [map_sum, Finset.sum_eq_single c]
        · simp only [hbc, ite_true]
          rw [eq_sub_of_add_eq' hbez, map_sub, map_one, map_mul, LinearMap.sub_apply,
            one_apply_eq_self, mul_apply_eq_comp, haeval_gt0 c.val hmem (Nat.le_of_lt_succ c.isLt),
            map_zero, sub_zero]
        · intro c' _ hc'ne
          by_cases hbc' : b < c'.val
          · simp only [hbc', ite_true]
            have hc'mem : c'.val ∈ (Finset.Ico (b + 1) (a + 1)).erase c.val :=
              Finset.mem_erase.mpr ⟨Fin.val_ne_of_ne hc'ne, Finset.mem_Ico.mpr ⟨by omega, c'.isLt⟩⟩
            obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem g hc'mem
            have hQ_eq : Q = g c'.val * r := hr
            rw [hQ_eq, mul_comm (g c'.val) r, ← mul_assoc, map_mul, mul_apply_eq_comp,
              haeval_gt0 c'.val (Finset.mem_Ico.mpr ⟨by omega, c'.isLt⟩)
                  (Nat.le_of_lt_succ c'.isLt),
              map_zero]
          · simp only [hbc', ite_false, map_zero]
        · intro hnot; exact (hnot (Finset.mem_univ c)).elim
      exact hBQ_eq ▸ hK_aeval (B * Q) hα_gt_mem_K
  have htop : (⊤ : Submodule F E) ≤ K.restrictScalars F := by
    rw [← iSup_cyclotomicSubspace_eq_top F (a := a) hℓ hndvd hfin]
    refine iSup_le fun c ↦ ?_
    by_cases hcb : c.val ≤ b
    · exact fun y hy ↦ hMb_le_K y (hmem_Mb c.val hcb hy)
    · exact (hαc_gen c.val (Nat.le_of_lt_succ c.isLt) b (by omega)).trans
        ((φb.krylovSubmodule_le_iff_mem hK_invt).mpr (hαc_mem_K c))
  exact eq_top_iff.mpr fun x _ ↦ htop Submodule.mem_top

end NonCharPrimePow

end FiniteField
