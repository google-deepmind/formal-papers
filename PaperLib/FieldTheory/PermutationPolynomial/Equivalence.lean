module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.PermutationPolynomial

/-!
# Linear Equivalence, Quasi-Multiplicative Equivalence, and Additive Radicals

This module develops the equivalence relations and structural invariants used to classify and
separate families of permutation polynomials over finite fields:

1. **Linear equivalence (`FiniteField.IsLinearlyEquivalent`)**: two polynomials $f, g \in K[X]$
   over a field $K$ are linearly equivalent if $f(x) = A_2(g(A_1(x)))$ for all $x \in K$ for some
   $\mathrm{char}(K)$-linearized permutation polynomials $A_1, A_2 \in K[X]$. We establish
   reflexivity, transitivity, preservation of `Polynomial.IsPermutation`, symmetry and
   `Equivalence` over finite fields via iterated composition in `Equiv.Perm K`, single-class
   collapse of $\mathrm{char}(K)$-linearized permutation polynomials, and reduction of
   characteristic-power monomial scalings $a \cdot g(b x^{p^k})$ to linear equivalence.
2. **Quasi-multiplicative equivalence (`FiniteField.IsQMEquivalent`)**: over a field $K$ of finite
   cardinality $q = |K|$, $f, g \in K[X]$ are quasi-multiplicatively (QM) equivalent if
   $f(x) = a \cdot g(b x^d)$ for all $x \in K$ for some $1 \le d \le q - 2$ with
   $\gcd(d, q - 1) = 1$ and $a, b \in K^\times$. We establish reflexivity (for $q \ge 3$),
   symmetry, transitivity, `Equivalence` (for $q \ge 3$), and preservation of
   `Polynomial.IsPermutation`.
3. **Additive radical (`FiniteField.additiveRadical`) and inequivalence engines**: for a polynomial
   $f \in R[X]$ over a ring $R$, the additive radical
   $\mathrm{Rad}_+(f) = \{x \in R \mid \forall y \in R,\, f(x + y) = f(x) + f(y)\}$ measures the
   directions along which $f$ acts additively. Over finite fields, $|\mathrm{Rad}_+(f)|$ is an
   invariant of linear equivalence; $\mathrm{Rad}_+(L) = K$ for $\mathrm{char}(K)$-linearized $L$;
   for $f(x) = L(x) + \Phi(x)^s$ with surjective $F$-linear $\Phi : E \to F$ and non-additive $s$-th
   power on $F$, $\mathrm{Rad}_+(f) = \ker(\Phi)$; and for non-additive binomial perturbations
   $c X^s + L$ ($c \neq 0$), $\mathrm{Rad}_+(c X^s + L) = \{0\}$.
4. **Two-character subfield-homogeneity separation and witnesses**: cyclic-generator character
   separation on $F^\times$ (`FiniteField.exists_ne_zero_pow_ne_self_of_not_dvd`,
   `FiniteField.subfield_homogeneity_dichotomy`, `FiniteField.subfield_homogeneity_eq`) for proving
   QM-inequivalence of subspace-power perturbation families, together with concrete witnesses on
   `ZMod 5` separating linear equivalence from QM-equivalence.

## Main declarations

- `Polynomial.IsQLinearized.comp_ringChar`: closure of $\mathrm{char}(K)$-linearized polynomials in
  $K[X]$ under polynomial composition over any field $K$.
- `FiniteField.IsLinearlyEquivalent`, `FiniteField.IsLinearlyEquivalent.refl`,
  `FiniteField.IsLinearlyEquivalent.symm`, `FiniteField.IsLinearlyEquivalent.trans`,
  `FiniteField.equivalence_isLinearlyEquivalent`,
  `FiniteField.IsLinearlyEquivalent.isPermutation_iff`,
  `FiniteField.isLinearlyEquivalent_of_isQLinearized_ringChar`,
  `FiniteField.isLinearlyEquivalent_of_eval_eq_mul_pow_ringChar`: linear equivalence of polynomials,
  equivalence-relation laws, permutation invariance, and linearized/Frobenius-monomial criteria.
- `FiniteField.IsQMEquivalent`, `FiniteField.IsQMEquivalent.refl`,
  `FiniteField.IsQMEquivalent.symm`, `FiniteField.IsQMEquivalent.trans`,
  `FiniteField.equivalence_isQMEquivalent`, `FiniteField.IsQMEquivalent.isPermutation_iff`:
  quasi-multiplicative equivalence, equivalence-relation laws, and permutation invariance.
- `FiniteField.additiveRadical`, `FiniteField.eval_add_of_isQLinearized_ringChar`,
  `FiniteField.additiveRadical_of_isQLinearized_ringChar`,
  `FiniteField.natCard_additiveRadical_eq_of_isLinearlyEquivalent`,
  `FiniteField.ker_subset_additiveRadical_of_add`,
  `FiniteField.additiveRadical_eq_ker_of_surjective_of_not_add_pow`,
  `FiniteField.additiveRadical_C_mul_X_pow_add_eq_singleton_zero`,
  `FiniteField.additiveRadical_X_pow_add_eq_singleton_zero`: additive radical, cardinality
  invariance under linear equivalence, and exact kernel/singleton evaluations.
- `FiniteField.exists_ne_zero_pow_ne_self_of_not_dvd`,
  `FiniteField.subfield_homogeneity_dichotomy`, `FiniteField.subfield_homogeneity_eq`: two-character
  subfield-homogeneity dichotomy and coefficient identification over finite base fields.
- `FiniteField.isQMEquivalent_X_pow_three_X_zmod_five`,
  `FiniteField.not_isLinearlyEquivalent_X_pow_three_X_zmod_five`,
  `FiniteField.isLinearlyEquivalent_two_mul_X_pow_five_X_zmod_five`,
  `FiniteField.not_isQMEquivalent_X_add_one_X_zmod_five`: concrete positive and negative equivalence
  witnesses over `ZMod 5`.

## References

* Sartaj Ul Hasan, Ramandeep Kaur, *Some new classes of permutation polynomials and their
  compositional inverses*, arXiv:2407.12688 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial

namespace Polynomial

section Field

variable {K : Type*} [Field K]

private lemma isQLinearized_zero_eq_C_mul_X_add_C {P : K[X]} (hP : P.IsQLinearized 0) :
    P = C (P.coeff 1) * X + C (P.coeff 0) := by
  ext m
  rcases m with _ | _ | m
  · simp
  · simp
  · have hm0 : P.coeff (m + 2) = 0 := by
      by_contra hne
      obtain ⟨i, hi⟩ := (isQLinearized_iff.mp hP) (m + 2) hne
      rcases i with _ | i <;> simp at hi
    simp [hm0]

private lemma isQLinearized_pow_prime {p : ℕ} [Fact p.Prime] [CharP K p] {Q : K[X]}
    (hQ : Q.IsQLinearized p) (i : ℕ) : (Q ^ p ^ i).IsQLinearized p := by
  have hsum_Q : Q = ∑ m ∈ Q.support, monomial m (Q.coeff m) := Q.as_sum_support
  have hfrob : Q ^ p ^ i = ∑ m ∈ Q.support, (monomial m (Q.coeff m)) ^ p ^ i := by
    conv_lhs => rw [hsum_Q]
    exact map_sum (iterateFrobenius K[X] p i) (fun m ↦ monomial m (Q.coeff m)) Q.support
  rw [hfrob]
  have hmem : ∀ s : Finset ℕ, (∀ m ∈ s, ((monomial m (Q.coeff m) : K[X]) ^ p ^ i).IsQLinearized p) →
      (∑ m ∈ s, (monomial m (Q.coeff m) : K[X]) ^ p ^ i).IsQLinearized p := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hs a (Finset.mem_insert_self a s)).add
        (ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))
  refine hmem Q.support fun m hm ↦ ?_
  obtain ⟨j, rfl⟩ := (isQLinearized_iff.mp hQ) m (mem_support_iff.mp hm)
  rw [← C_mul_X_pow_eq_monomial, mul_pow, ← C_pow, ← pow_mul, ← pow_add]
  exact IsQLinearized.C_mul_X_pow p (j + i) _

/-- Over any field $K$, the composition of two $\mathrm{char}(K)$-linearized polynomials in $K[X]$
is $\mathrm{char}(K)$-linearized. -/
theorem IsQLinearized.comp_ringChar {P Q : K[X]}
    (hP : P.IsQLinearized (ringChar K)) (hQ : Q.IsQLinearized (ringChar K)) :
    (P.comp Q).IsQLinearized (ringChar K) := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · let p := ringChar K
    have : Fact p.Prime := ⟨hp⟩
    have hsum_P : P.comp Q = ∑ n ∈ P.support, C (P.coeff n) * Q ^ n := by
      conv_lhs => rw [P.as_sum_support]
      simp [sum_comp, monomial_comp]
    rw [hsum_P]
    have hmem : ∀ s : Finset ℕ,
        (∀ n ∈ s, (C (P.coeff n) * Q ^ n).IsQLinearized p) →
          (∑ n ∈ s, C (P.coeff n) * Q ^ n).IsQLinearized p := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hs a (Finset.mem_insert_self a s)).add
          (ih fun n hn ↦ hs n (Finset.mem_insert_of_mem hn))
    refine hmem P.support fun n hn ↦ ?_
    obtain ⟨i, rfl⟩ := (isQLinearized_iff.mp hP) n (mem_support_iff.mp hn)
    exact (isQLinearized_pow_prime hQ i).C_mul (P.coeff (p ^ i))
  · rw [h0] at hP hQ ⊢
    rw [isQLinearized_zero_eq_C_mul_X_add_C hP, isQLinearized_zero_eq_C_mul_X_add_C hQ]
    have hcomp :
        (C (P.coeff 1) * Polynomial.X + C (P.coeff 0)).comp
          (C (Q.coeff 1) * Polynomial.X + C (Q.coeff 0)) =
            C (P.coeff 1 * Q.coeff 1) * Polynomial.X +
              C (P.coeff 1 * Q.coeff 0 + P.coeff 0) := by
      simp only [add_comp, mul_comp, C_comp, X_comp, Polynomial.C_mul, Polynomial.C_add]
      ring
    rw [hcomp]
    refine (IsQLinearized.C_mul_X 0 _).add ?_
    rw [isQLinearized_iff]
    intro m hm
    rw [coeff_C] at hm
    split_ifs at hm with hm0
    · exact ⟨1, by omega⟩
    · exact False.elim (hm rfl)

end Field

end Polynomial

namespace FiniteField

/-! ### 1. Linear Equivalence of Polynomials -/

section LinearEquivalenceField

variable {K : Type*} [Field K]

/-- Two univariate polynomials $f, g \in K[X]$ over a field $K$ are *linearly equivalent* if there
exist $\mathrm{char}(K)$-linearized permutation polynomials $A_1, A_2 \in K[X]$ such that
$f(x) = A_2(g(A_1(x)))$ for all $x \in K$. -/
def IsLinearlyEquivalent (f g : K[X]) : Prop :=
  ∃ A₁ A₂ : K[X], A₁.IsQLinearized (ringChar K) ∧ A₂.IsQLinearized (ringChar K) ∧
    A₁.IsPermutation ∧ A₂.IsPermutation ∧ ∀ x : K, f.eval x = A₂.eval (g.eval (A₁.eval x))

/-- Definitional unfolding of `FiniteField.IsLinearlyEquivalent`. -/
theorem isLinearlyEquivalent_def (f g : K[X]) :
    IsLinearlyEquivalent f g =
      (∃ A₁ A₂ : K[X], A₁.IsQLinearized (ringChar K) ∧ A₂.IsQLinearized (ringChar K) ∧
        A₁.IsPermutation ∧ A₂.IsPermutation ∧ ∀ x : K, f.eval x = A₂.eval (g.eval (A₁.eval x))) :=
  rfl

/-- Equivalence characterization of `FiniteField.IsLinearlyEquivalent`. -/
@[grind =]
theorem isLinearlyEquivalent_iff {f g : K[X]} :
    IsLinearlyEquivalent f g ↔
      ∃ A₁ A₂ : K[X], A₁.IsQLinearized (ringChar K) ∧ A₂.IsQLinearized (ringChar K) ∧
        A₁.IsPermutation ∧ A₂.IsPermutation ∧ ∀ x : K, f.eval x = A₂.eval (g.eval (A₁.eval x)) :=
  Iff.rfl

/-- Linear equivalence of polynomials in $K[X]$ is reflexive. -/
@[refl]
theorem IsLinearlyEquivalent.refl (f : K[X]) : IsLinearlyEquivalent f f :=
  ⟨X, X, IsQLinearized.X _, IsQLinearized.X _, isPermutation_X, isPermutation_X, fun x ↦ by simp⟩

/-- Linear equivalence of polynomials in $K[X]$ is transitive. -/
@[trans]
theorem IsLinearlyEquivalent.trans {f g h : K[X]}
    (h₁ : IsLinearlyEquivalent f g) (h₂ : IsLinearlyEquivalent g h) :
    IsLinearlyEquivalent f h := by
  rcases h₁ with ⟨A₁, A₂, hA₁_lin, hA₂_lin, hA₁_perm, hA₂_perm, heval₁⟩
  rcases h₂ with ⟨B₁, B₂, hB₁_lin, hB₂_lin, hB₁_perm, hB₂_perm, heval₂⟩
  refine ⟨B₁.comp A₁, A₂.comp B₂, hB₁_lin.comp_ringChar hA₁_lin,
    hA₂_lin.comp_ringChar hB₂_lin, hB₁_perm.comp hA₁_perm, hA₂_perm.comp hB₂_perm, fun x ↦ ?_⟩
  simp [eval_comp, heval₁, heval₂]

/-- Linearly equivalent polynomials in $K[X]$ are simultaneously permutation polynomials or
non-permutation polynomials. -/
theorem IsLinearlyEquivalent.isPermutation_iff {f g : K[X]} (h : IsLinearlyEquivalent f g) :
    f.IsPermutation ↔ g.IsPermutation := by
  rcases h with ⟨A₁, A₂, _, _, hA₁_perm, hA₂_perm, heval⟩
  rw [Polynomial.isPermutation_iff, Polynomial.isPermutation_iff]
  have hfn : (fun x : K ↦ f.eval x) =
      (hA₂_perm.toEquiv : K → K) ∘ (fun y : K ↦ g.eval y) ∘ (hA₁_perm.toEquiv : K → K) := by
    ext x
    exact heval x
  rw [hfn, Equiv.comp_bijective, Equiv.bijective_comp]

private noncomputable def iterComp (P : K[X]) : ℕ → K[X]
  | 0 => X
  | n + 1 => P.comp (iterComp P n)

private lemma isQLinearized_iterComp {P : K[X]} (hP : P.IsQLinearized (ringChar K)) (n : ℕ) :
    (iterComp P n).IsQLinearized (ringChar K) := by
  induction n with
  | zero => exact IsQLinearized.X _
  | succ n ih => exact hP.comp_ringChar ih

private lemma isPermutation_iterComp {P : K[X]} (hP : P.IsPermutation) (n : ℕ) :
    (iterComp P n).IsPermutation := by
  induction n with
  | zero => exact isPermutation_X
  | succ n ih => exact hP.comp ih

private lemma eval_iterComp_eq_perm_pow {P : K[X]} (hP : P.IsPermutation) (n : ℕ) (x : K) :
    (iterComp P n).eval x = ((hP.toEquiv : Equiv.Perm K) ^ n) x := by
  induction n with
  | zero => simp [iterComp]
  | succ n ih =>
    rw [iterComp, eval_comp, ih, pow_succ', Equiv.Perm.mul_apply, IsPermutation.toEquiv_apply]

end LinearEquivalenceField

section LinearEquivalenceFinite

variable {K : Type*} [Field K] [Finite K]

private lemma exists_isQLinearized_ringChar_inv {A : K[X]}
    (hA_lin : A.IsQLinearized (ringChar K)) (hA_perm : A.IsPermutation) :
    ∃ B : K[X], B.IsQLinearized (ringChar K) ∧ B.IsPermutation ∧
      (∀ x : K, A.eval (B.eval x) = x) ∧ ∀ x : K, B.eval (A.eval x) = x := by
  let e : Equiv.Perm K := hA_perm.toEquiv
  have hpos : 0 < orderOf e := orderOf_pos e
  let m : ℕ := orderOf e - 1
  have hm : m + 1 = orderOf e := Nat.sub_add_cancel hpos
  refine ⟨iterComp A m, isQLinearized_iterComp hA_lin m, isPermutation_iterComp hA_perm m,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · calc A.eval ((iterComp A m).eval x)
        = (iterComp A (m + 1)).eval x := by rw [iterComp, eval_comp]
      _ = (e ^ orderOf e) x := by rw [hm, eval_iterComp_eq_perm_pow]
      _ = x := by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]
  · calc (iterComp A m).eval (A.eval x)
        = (e ^ m) (e x) := by rw [eval_iterComp_eq_perm_pow]; rfl
      _ = (e ^ (m + 1)) x := by rw [pow_succ, Equiv.Perm.mul_apply]
      _ = x := by rw [hm, pow_orderOf_eq_one, Equiv.Perm.one_apply]

/-- Over a finite field $K$, linear equivalence of polynomials in $K[X]$ is symmetric. -/
@[symm]
theorem IsLinearlyEquivalent.symm {f g : K[X]} (h : IsLinearlyEquivalent f g) :
    IsLinearlyEquivalent g f := by
  rcases h with ⟨A₁, A₂, hA₁_lin, hA₂_lin, hA₁_perm, hA₂_perm, heval⟩
  obtain ⟨B₁, hB₁_lin, hB₁_perm, hAB₁, _⟩ := exists_isQLinearized_ringChar_inv hA₁_lin hA₁_perm
  obtain ⟨B₂, hB₂_lin, hB₂_perm, _, hBA₂⟩ := exists_isQLinearized_ringChar_inv hA₂_lin hA₂_perm
  refine ⟨B₁, B₂, hB₁_lin, hB₂_lin, hB₁_perm, hB₂_perm, fun x ↦ ?_⟩
  rw [heval (B₁.eval x), hBA₂, hAB₁]

/-- Over a finite field $K$, `FiniteField.IsLinearlyEquivalent` is an equivalence relation on
$K[X]$. -/
theorem equivalence_isLinearlyEquivalent : Equivalence (IsLinearlyEquivalent (K := K)) :=
  ⟨IsLinearlyEquivalent.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Over a finite field $K$, any two $\mathrm{char}(K)$-linearized permutation polynomials
$f, g \in K[X]$ are linearly equivalent. -/
theorem isLinearlyEquivalent_of_isQLinearized_ringChar {f g : K[X]}
    (hf_lin : f.IsQLinearized (ringChar K)) (hf_perm : f.IsPermutation)
    (hg_lin : g.IsQLinearized (ringChar K)) (hg_perm : g.IsPermutation) :
    IsLinearlyEquivalent f g := by
  obtain ⟨B, hB_lin, hB_perm, _, hBg⟩ := exists_isQLinearized_ringChar_inv hg_lin hg_perm
  refine ⟨X, f.comp B, IsQLinearized.X _, hf_lin.comp_ringChar hB_lin,
    isPermutation_X, hf_perm.comp hB_perm, fun x ↦ ?_⟩
  rw [eval_X, eval_comp, hBg]

/-- Over a finite field $K$ of characteristic $p = \mathrm{char}(K)$, if
$f(x) = a \cdot g(b x^{p^k})$ for all $x \in K$ with $a \neq 0$ and $b \neq 0$, then $f$ and $g$
are linearly equivalent via $A_1(X) = b X^{p^k}$ and $A_2(X) = a X$. -/
theorem isLinearlyEquivalent_of_eval_eq_mul_pow_ringChar {f g : K[X]} {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (k : ℕ)
    (heval : ∀ x : K, f.eval x = a * g.eval (b * x ^ (ringChar K ^ k))) :
    IsLinearlyEquivalent f g := by
  set p := ringChar K
  have : Fact p.Prime := ⟨CharP.prime_ringChar K⟩
  have hpow_perm : (X ^ (p ^ k) : K[X]).IsPermutation := by
    rw [isPermutation_iff_injective]
    intro x₁ x₂ hx
    have hx' : iterateFrobenius K p k x₁ = iterateFrobenius K p k x₂ := by
      simpa [iterateFrobenius_def] using hx
    exact iterateFrobenius_inj K p k hx'
  have hA₁_eq : (C b * X ^ (p ^ k) : K[X]) = (C b * X).comp (X ^ (p ^ k)) := by
    simp [mul_comp]
  have hA₁_perm : (C b * X ^ (p ^ k) : K[X]).IsPermutation := by
    rw [hA₁_eq]
    exact ((IsUnit.mk0 b hb).isPermutation_C_mul_X).comp hpow_perm
  refine ⟨C b * X ^ (p ^ k), C a * X, IsQLinearized.C_mul_X_pow p k b,
    IsQLinearized.C_mul_X p a, hA₁_perm, (IsUnit.mk0 a ha).isPermutation_C_mul_X, fun x ↦ ?_⟩
  simp [p, heval x]

end LinearEquivalenceFinite

/-! ### 2. Quasi-Multiplicative (QM) Equivalence -/

section QMEquivalence

variable {K : Type*} [Field K]

/-- Two univariate polynomials $f, g \in K[X]$ over a field $K$ of finite cardinality $q = |K|$ are
*quasi-multiplicatively (QM) equivalent* if there exist an exponent $1 \le d \le q - 2$ with
$\gcd(d, q - 1) = 1$ and nonzero scalars $a, b \in K^\times$ such that $f(x) = a \cdot g(b x^d)$
for all $x \in K$. -/
def IsQMEquivalent (f g : K[X]) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ Nat.card K - 2 ∧ d.Coprime (Nat.card K - 1) ∧
    ∃ a : K, a ≠ 0 ∧ ∃ b : K, b ≠ 0 ∧ ∀ x : K, f.eval x = a * g.eval (b * x ^ d)

/-- Definitional unfolding of `FiniteField.IsQMEquivalent`. -/
theorem isQMEquivalent_def (f g : K[X]) :
    IsQMEquivalent f g =
      (∃ d : ℕ, 1 ≤ d ∧ d ≤ Nat.card K - 2 ∧ d.Coprime (Nat.card K - 1) ∧
        ∃ a : K, a ≠ 0 ∧ ∃ b : K, b ≠ 0 ∧ ∀ x : K, f.eval x = a * g.eval (b * x ^ d)) :=
  rfl

/-- Equivalence characterization of `FiniteField.IsQMEquivalent`. -/
@[grind =]
theorem isQMEquivalent_iff {f g : K[X]} :
    IsQMEquivalent f g ↔
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ Nat.card K - 2 ∧ d.Coprime (Nat.card K - 1) ∧
        ∃ a : K, a ≠ 0 ∧ ∃ b : K, b ≠ 0 ∧ ∀ x : K, f.eval x = a * g.eval (b * x ^ d) :=
  Iff.rfl

private lemma pow_eq_pow_of_modEq_card_sub_one [Finite K] {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hmod : r ≡ s [MOD Nat.card K - 1]) (x : K) : x ^ r = x ^ s := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow (by omega), zero_pow (by omega)]
  · let _ := Fintype.ofFinite K
    have hx1 : x ^ (Nat.card K - 1) = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one x hx
    have hpow_mod : ∀ n : ℕ, x ^ n = x ^ (n % (Nat.card K - 1)) := fun n ↦ by
      conv_lhs => rw [← Nat.div_add_mod n (Nat.card K - 1)]
      rw [pow_add, pow_mul, hx1, one_pow, one_mul]
    rw [hpow_mod r, hpow_mod s]
    exact congrArg (x ^ ·) hmod

private lemma qm_reduce_exponent (hK : 3 ≤ Nat.card K) {r : ℕ} (hr : 1 ≤ r)
    (hcop : r.Coprime (Nat.card K - 1)) :
    1 ≤ r % (Nat.card K - 1) ∧ r % (Nat.card K - 1) ≤ Nat.card K - 2 ∧
      (r % (Nat.card K - 1)).Coprime (Nat.card K - 1) ∧
      ∀ x : K, x ^ r = x ^ (r % (Nat.card K - 1)) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  set m := Nat.card K - 1
  have hm2 : 2 ≤ m := by omega
  have hmod_ne0 : r % m ≠ 0 := by
    intro h0
    have hdvd : m ∣ r := Nat.dvd_of_mod_eq_zero h0
    have hm1 : m ∣ 1 := hcop ▸ Nat.dvd_gcd hdvd dvd_rfl
    have : m ≤ 1 := Nat.le_of_dvd one_pos hm1
    omega
  have h1 : 1 ≤ r % m := Nat.pos_of_ne_zero hmod_ne0
  have h2 : r % m ≤ Nat.card K - 2 := by
    have hlt : r % m < m := Nat.mod_lt r (by omega)
    omega
  have hcop' : (r % m).Coprime m := by
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop
  exact ⟨h1, h2, hcop', pow_eq_pow_of_modEq_card_sub_one hr h1 (Nat.mod_modEq r m).symm⟩

/-- Over a finite field $K$ with $|K| \ge 3$, quasi-multiplicative equivalence is reflexive. -/
theorem IsQMEquivalent.refl (hK : 3 ≤ Nat.card K) (f : K[X]) : IsQMEquivalent f f :=
  ⟨1, le_rfl, by omega, Nat.coprime_one_left _, 1, one_ne_zero, 1, one_ne_zero, fun x ↦ by simp⟩

/-- Quasi-multiplicative equivalence of polynomials in $K[X]$ is symmetric. -/
@[symm]
theorem IsQMEquivalent.symm {f g : K[X]} (h : IsQMEquivalent f g) : IsQMEquivalent g f := by
  rcases h with ⟨d, hd1, hd2, hcop, a, ha, b, hb, heval⟩
  have hK : 3 ≤ Nat.card K := by omega
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  set m := Nat.card K - 1
  have htot_pos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  let r : ℕ := d ^ (m.totient - 1)
  have hr1 : 1 ≤ r := Nat.one_le_pow _ _ hd1
  have hr_cop : r.Coprime m := hcop.pow_left _
  obtain ⟨hd'1, hd'2, hd'_cop, _⟩ := qm_reduce_exponent hK hr1 hr_cop
  set d' := r % m
  have hdr_mod : d * d' ≡ 1 [MOD m] := by
    calc d * d' ≡ d * r [MOD m] := (Nat.ModEq.refl d).mul (Nat.mod_modEq r m)
      _ = d ^ m.totient := by
          dsimp [r]
          rw [← pow_succ', Nat.sub_add_cancel htot_pos]
      _ ≡ 1 [MOD m] := Nat.ModEq.pow_totient hcop
  have hpow_inv : ∀ y : K, (y ^ d') ^ d = y := fun y ↦ by
    rw [← pow_mul, mul_comm]
    simpa using pow_eq_pow_of_modEq_card_sub_one (Nat.mul_pos hd1 hd'1) le_rfl hdr_mod y
  let b' : K := b⁻¹ ^ d'
  have hb' : b' ≠ 0 := pow_ne_zero d' (inv_ne_zero hb)
  have hbb' : b * b' ^ d = 1 := by
    dsimp [b']
    rw [hpow_inv, mul_inv_cancel₀ hb]
  refine ⟨d', hd'1, hd'2, hd'_cop, a⁻¹, inv_ne_zero ha, b', hb', fun y ↦ ?_⟩
  rw [heval (b' * y ^ d'), inv_mul_cancel_left₀ ha, mul_pow, ← mul_assoc, hbb', one_mul, hpow_inv]

/-- Quasi-multiplicative equivalence of polynomials in $K[X]$ is transitive. -/
@[trans]
theorem IsQMEquivalent.trans {f g h : K[X]}
    (h₁ : IsQMEquivalent f g) (h₂ : IsQMEquivalent g h) : IsQMEquivalent f h := by
  rcases h₁ with ⟨d₁, hd₁_1, hd₁_2, hcop₁, a₁, ha₁, b₁, hb₁, heval₁⟩
  rcases h₂ with ⟨d₂, hd₂_1, _, hcop₂, a₂, ha₂, b₂, hb₂, heval₂⟩
  have hK : 3 ≤ Nat.card K := by omega
  obtain ⟨hd₃_1, hd₃_2, hcop₃, hpow₃⟩ :=
    qm_reduce_exponent hK (Nat.mul_pos hd₁_1 hd₂_1) (hcop₁.mul_left hcop₂)
  refine ⟨(d₁ * d₂) % (Nat.card K - 1), hd₃_1, hd₃_2, hcop₃, a₁ * a₂, mul_ne_zero ha₁ ha₂,
    b₂ * b₁ ^ d₂, mul_ne_zero hb₂ (pow_ne_zero d₂ hb₁), fun x ↦ ?_⟩
  rw [heval₁ x, heval₂ (b₁ * x ^ d₁), ← mul_assoc, mul_pow, ← pow_mul, ← mul_assoc, hpow₃ x]

/-- Over a finite field $K$ with $|K| \ge 3$, `FiniteField.IsQMEquivalent` is an equivalence
relation on $K[X]$. -/
theorem equivalence_isQMEquivalent (hK : 3 ≤ Nat.card K) :
    Equivalence (IsQMEquivalent (K := K)) :=
  ⟨IsQMEquivalent.refl hK, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private lemma isPermutation_of_isQMEquivalent {f g : K[X]}
    (h : IsQMEquivalent f g) (hg : g.IsPermutation) : f.IsPermutation := by
  rcases h with ⟨d, hd1, hd2, hcop, a, ha, b, hb, heval⟩
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have hd_perm : (X ^ d : K[X]).IsPermutation := (isPermutation_X_pow_iff hd1).mpr hcop
  have hcomp_perm : ((C a * X).comp (g.comp ((C b * X).comp (X ^ d)))).IsPermutation :=
    ((IsUnit.mk0 a ha).isPermutation_C_mul_X).comp
      (hg.comp (((IsUnit.mk0 b hb).isPermutation_C_mul_X).comp hd_perm))
  rw [Polynomial.isPermutation_iff] at hcomp_perm ⊢
  have hfn : (fun x : K ↦ f.eval x) =
      fun x : K ↦ ((C a * X).comp (g.comp ((C b * X).comp (X ^ d)))).eval x := by
    ext x
    simp [eval_comp, heval x]
  rwa [hfn]

/-- Quasi-multiplicatively equivalent polynomials over a finite field $K$ are simultaneously
permutation polynomials or non-permutation polynomials. -/
theorem IsQMEquivalent.isPermutation_iff {f g : K[X]} (h : IsQMEquivalent f g) :
    f.IsPermutation ↔ g.IsPermutation :=
  ⟨fun hf ↦ isPermutation_of_isQMEquivalent h.symm hf, isPermutation_of_isQMEquivalent h⟩

end QMEquivalence

/-! ### 3. Additive Radical and Inequivalence Engines -/

section AdditiveRadicalRing

variable {R : Type*} [Ring R]

/-- The *additive radical* of a polynomial $f \in R[X]$ over a ring $R$ is the set of elements
$x \in R$ along which evaluation of $f$ is additive: $f(x + y) = f(x) + f(y)$ for all $y \in R$. -/
def additiveRadical (f : R[X]) : Set R :=
  {x : R | ∀ y : R, f.eval (x + y) = f.eval x + f.eval y}

/-- Definitional unfolding of `FiniteField.additiveRadical`. -/
theorem additiveRadical_def (f : R[X]) :
    additiveRadical f = {x : R | ∀ y : R, f.eval (x + y) = f.eval x + f.eval y} :=
  rfl

/-- Membership in `FiniteField.additiveRadical` holds iff $f(x + y) = f(x) + f(y)$ for all
$y \in R$. -/
@[simp, grind =]
theorem mem_additiveRadical {f : R[X]} {x : R} :
    x ∈ additiveRadical f ↔ ∀ y : R, f.eval (x + y) = f.eval x + f.eval y :=
  Iff.rfl

/-- Zero belongs to `FiniteField.additiveRadical f` if and only if $f(0) = 0$. -/
theorem zero_mem_additiveRadical_iff {f : R[X]} :
    (0 : R) ∈ additiveRadical f ↔ f.eval 0 = 0 := by
  refine ⟨fun h ↦ ?_, fun h y ↦ by rw [zero_add, h, zero_add]⟩
  have h0 := h 0
  rw [add_zero] at h0
  exact left_eq_add.mp h0

end AdditiveRadicalRing

section AdditiveRadicalPosChar

variable {K : Type*} [Field K]

/-- Over a field $K$ of nonzero characteristic $p = \mathrm{char}(K)$, evaluation of any
$p$-linearized polynomial $L \in K[X]$ is additive on $K$. -/
theorem eval_add_of_isQLinearized_ringChar_of_ringChar_ne_zero (hK : ringChar K ≠ 0)
    {L : K[X]} (hL : L.IsQLinearized (ringChar K)) (x y : K) :
    L.eval (x + y) = L.eval x + L.eval y := by
  let p := ringChar K
  have : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero K hK⟩
  have hsum : ∀ z : K, L.eval z = ∑ m ∈ L.support, L.coeff m * z ^ m := fun z ↦
    L.eval_eq_sum.trans (L.sum_def _)
  rw [hsum (x + y), hsum x, hsum y, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨i, rfl⟩ := (isQLinearized_iff.mp hL) m (mem_support_iff.mp hm)
  rw [add_pow_char_pow, mul_add]

/-- Over a field $K$ of nonzero characteristic $p = \mathrm{char}(K)$, the additive radical of
every $p$-linearized polynomial $L \in K[X]$ is all of $K$. -/
theorem additiveRadical_of_isQLinearized_ringChar_of_ringChar_ne_zero (hK : ringChar K ≠ 0)
    {L : K[X]} (hL : L.IsQLinearized (ringChar K)) :
    additiveRadical L = Set.univ := by
  ext x
  simp [eval_add_of_isQLinearized_ringChar_of_ringChar_ne_zero hK hL x]

end AdditiveRadicalPosChar

section AdditiveRadicalFinite

variable {K : Type*} [Field K] [Finite K]

/-- Over a finite field $K$, evaluation of any $\mathrm{char}(K)$-linearized polynomial
$L \in K[X]$ is additive on $K$. -/
theorem eval_add_of_isQLinearized_ringChar {L : K[X]}
    (hL : L.IsQLinearized (ringChar K)) (x y : K) :
    L.eval (x + y) = L.eval x + L.eval y :=
  eval_add_of_isQLinearized_ringChar_of_ringChar_ne_zero (CharP.ringChar_ne_zero_of_finite K) hL x y

/-- Over a finite field $K$, the additive radical of every $\mathrm{char}(K)$-linearized polynomial
$L \in K[X]$ is `Set.univ`. -/
theorem additiveRadical_of_isQLinearized_ringChar {L : K[X]}
    (hL : L.IsQLinearized (ringChar K)) :
    additiveRadical L = Set.univ :=
  additiveRadical_of_isQLinearized_ringChar_of_ringChar_ne_zero
    (CharP.ringChar_ne_zero_of_finite K) hL

/-- **Cardinality invariance of the additive radical**: over a finite field $K$, linearly
equivalent polynomials $f, g \in K[X]$ have additive radicals of equal cardinality. -/
theorem natCard_additiveRadical_eq_of_isLinearlyEquivalent {f g : K[X]}
    (h : IsLinearlyEquivalent f g) :
    Nat.card (additiveRadical f) = Nat.card (additiveRadical g) := by
  rcases h with ⟨A₁, A₂, hA₁_lin, hA₂_lin, hA₁_perm, hA₂_perm, heval⟩
  have hmem : ∀ x : K, x ∈ additiveRadical f ↔ hA₁_perm.toEquiv x ∈ additiveRadical g := by
    intro x
    rw [mem_additiveRadical, mem_additiveRadical, IsPermutation.toEquiv_apply]
    refine ⟨fun hx z ↦ ?_, fun hx y ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := hA₁_perm.2 z
      apply hA₂_perm.1
      change A₂.eval (g.eval (A₁.eval x + A₁.eval y)) =
        A₂.eval (g.eval (A₁.eval x) + g.eval (A₁.eval y))
      rw [eval_add_of_isQLinearized_ringChar hA₂_lin,
        ← eval_add_of_isQLinearized_ringChar hA₁_lin, ← heval, ← heval, ← heval, hx y]
    · rw [heval (x + y), heval x, heval y, eval_add_of_isQLinearized_ringChar hA₁_lin,
        hx (A₁.eval y), eval_add_of_isQLinearized_ringChar hA₂_lin]
  exact Nat.card_congr (Equiv.subtypeEquiv hA₁_perm.toEquiv hmem)

end AdditiveRadicalFinite

section AdditiveRadicalKer

/-- If $L \in E[X]$ has additive evaluation on a ring $E$, $\Phi : E \to_+ F$ and
$\iota : F \to_+ E$ are additive homomorphisms ($F$ a semiring), $s > 0$, and
$f(x) = L(x) + \iota(\Phi(x)^s)$ for all $x \in E$, then
$\{x \in E \mid \Phi(x) = 0\} \subseteq \mathrm{Rad}_+(f)$. -/
theorem ker_subset_additiveRadical_of_add {E F : Type*} [Ring E] [Semiring F]
    {f L : E[X]} (hL : ∀ x y : E, L.eval (x + y) = L.eval x + L.eval y)
    (Φ : E →+ F) (ι : F →+ E) {s : ℕ} (hs : 0 < s)
    (hf : ∀ x : E, f.eval x = L.eval x + ι ((Φ x) ^ s)) :
    {x : E | Φ x = 0} ⊆ additiveRadical f := by
  intro x hx y
  have hx0 : Φ x = 0 := hx
  rw [hf (x + y), hf x, hf y, hL x y, map_add Φ, hx0, zero_add, zero_pow hs.ne', map_zero ι,
    add_zero, add_assoc]

/-- Over a field extension $E / F$, if $L \in E[X]$ has additive evaluation on $E$,
$\Phi : E \to_F F$ is a surjective $F$-linear map, $s > 0$, $f(x) = L(x) + \Phi(x)^s$ for all
$x \in E$, and $u \mapsto u^s$ is not additive on $F$, then the additive radical of $f$ is
precisely $\ker(\Phi)$. -/
theorem additiveRadical_eq_ker_of_surjective_of_not_add_pow {F E : Type*}
    [Field F] [Field E] [Algebra F E] {f L : E[X]}
    (hL : ∀ x y : E, L.eval (x + y) = L.eval x + L.eval y)
    {Φ : E →ₗ[F] F} (hΦ : Function.Surjective Φ) {s : ℕ} (hs : 0 < s)
    (hf : ∀ x : E, f.eval x = L.eval x + algebraMap F E ((Φ x) ^ s))
    (hpow : ∃ u v : F, (u + v) ^ s ≠ u ^ s + v ^ s) :
    additiveRadical f = (LinearMap.ker Φ : Set E) := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    by_contra hx0
    obtain ⟨u, v, huv⟩ := hpow
    have hu : u ≠ 0 := by
      rintro rfl
      exact huv (by rw [zero_add, zero_pow hs.ne', zero_add])
    obtain ⟨c, hc_def⟩ : ∃ c : F, Φ x * u⁻¹ = c := ⟨_, rfl⟩
    have hc : c ≠ 0 := hc_def ▸ mul_ne_zero hx0 (inv_ne_zero hu)
    obtain ⟨y, hy⟩ := hΦ (c * v)
    have hxy := mem_additiveRadical.mp hx y
    rw [hf (x + y), hf x, hf y, hL x y] at hxy
    have halg : algebraMap F E ((Φ (x + y)) ^ s) =
        algebraMap F E ((Φ x) ^ s + (Φ y) ^ s) := by
      rw [map_add (algebraMap F E)]
      linear_combination hxy
    have hF_eq : (Φ (x + y)) ^ s = (Φ x) ^ s + (Φ y) ^ s :=
      (algebraMap F E).injective halg
    have hx_eq : Φ x = c * u := by rw [← hc_def, inv_mul_cancel_right₀ hu]
    have hmul_eq : c ^ s * (u + v) ^ s = c ^ s * (u ^ s + v ^ s) := by
      calc c ^ s * (u + v) ^ s
          = (c * u + c * v) ^ s := by rw [← mul_add, mul_pow]
        _ = (Φ (x + y)) ^ s := by rw [map_add, hx_eq, hy]
        _ = (Φ x) ^ s + (Φ y) ^ s := hF_eq
        _ = (c * u) ^ s + (c * v) ^ s := by rw [hx_eq, hy]
        _ = c ^ s * (u ^ s + v ^ s) := by rw [mul_pow, mul_pow, mul_add]
    exact huv (mul_left_cancel₀ (pow_ne_zero s hc) hmul_eq)
  · exact ker_subset_additiveRadical_of_add hL Φ.toAddMonoidHom
      (algebraMap F E).toAddMonoidHom hs hf

/-- Over a field $K$, if $c \neq 0$, $L \in K[X]$ has additive evaluation on $K$, $s > 0$, and
$u \mapsto u^s$ is not additive on $K$, then $\mathrm{Rad}_+(c X^s + L) = \{0\}$. -/
theorem additiveRadical_C_mul_X_pow_add_eq_singleton_zero {K : Type*} [Field K]
    {c : K} (hc : c ≠ 0) {L : K[X]} (hL : ∀ x y : K, L.eval (x + y) = L.eval x + L.eval y)
    {s : ℕ} (hs : 0 < s) (hpow : ∃ u v : K, (u + v) ^ s ≠ u ^ s + v ^ s) :
    additiveRadical (C c * X ^ s + L) = {0} := by
  ext x
  rw [mem_additiveRadical, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx y ↦ ?_⟩
  · by_contra hx0
    obtain ⟨u, v, huv⟩ := hpow
    have hu : u ≠ 0 := by
      rintro rfl
      exact huv (by rw [zero_add, zero_pow hs.ne', zero_add])
    obtain ⟨r, hr_def⟩ : ∃ r : K, x * u⁻¹ = r := ⟨_, rfl⟩
    have hr : r ≠ 0 := hr_def ▸ mul_ne_zero hx0 (inv_ne_zero hu)
    obtain ⟨y, hy_eq⟩ : ∃ y : K, y = r * v := ⟨_, rfl⟩
    have hxy := hx y
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hxy
    have hc_eq : c * (x + y) ^ s = c * (x ^ s + y ^ s) := by
      have hLxy := hL x y
      linear_combination hxy - hLxy
    have hpow_eq : (x + y) ^ s = x ^ s + y ^ s := mul_left_cancel₀ hc hc_eq
    have hx_eq : x = r * u := by rw [← hr_def, inv_mul_cancel_right₀ hu]
    have hmul_eq : r ^ s * (u + v) ^ s = r ^ s * (u ^ s + v ^ s) := by
      calc r ^ s * (u + v) ^ s
          = (r * u + r * v) ^ s := by rw [← mul_add, mul_pow]
        _ = (x + y) ^ s := by rw [hx_eq, hy_eq]
        _ = x ^ s + y ^ s := hpow_eq
        _ = (r * u) ^ s + (r * v) ^ s := by rw [hx_eq, hy_eq]
        _ = r ^ s * (u ^ s + v ^ s) := by rw [mul_pow, mul_pow, mul_add]
    exact huv (mul_left_cancel₀ (pow_ne_zero s hr) hmul_eq)
  · subst hx
    have hL0 : L.eval 0 = 0 := by simpa using hL 0 0
    simp [zero_pow hs.ne', hL0]

/-- Over a field $K$, if $L \in K[X]$ has additive evaluation on $K$, $s > 0$, and $u \mapsto u^s$
is not additive on $K$, then $\mathrm{Rad}_+(X^s + L) = \{0\}$. -/
theorem additiveRadical_X_pow_add_eq_singleton_zero {K : Type*} [Field K]
    {L : K[X]} (hL : ∀ x y : K, L.eval (x + y) = L.eval x + L.eval y)
    {s : ℕ} (hs : 0 < s) (hpow : ∃ u v : K, (u + v) ^ s ≠ u ^ s + v ^ s) :
    additiveRadical (X ^ s + L) = {0} := by
  simpa using additiveRadical_C_mul_X_pow_add_eq_singleton_zero (one_ne_zero : (1 : K) ≠ 0)
    hL hs hpow

end AdditiveRadicalKer

/-! ### 4. Two-Character Subfield-Homogeneity Separation -/

section SubfieldHomogeneityBase

variable {F : Type*} [Field F] [Finite F]

/-- Over a finite field $F$, if $1 \le s$ and $(|F| - 1) \nmid (s - 1)$, then there exists a
nonzero scalar $c \in F^\times$ such that $c^s \neq c$. -/
theorem exists_ne_zero_pow_ne_self_of_not_dvd {s : ℕ} (hs : 1 ≤ s)
    (hndvd : ¬ (Nat.card F - 1) ∣ (s - 1)) :
    ∃ c : F, c ≠ 0 ∧ c ^ s ≠ c := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨(g : F), g.ne_zero, fun hcs ↦ hndvd ?_⟩
  have hs1 : s - 1 + 1 = s := Nat.sub_add_cancel hs
  have hmul : (g : F) ^ (s - 1) * (g : F) = 1 * (g : F) := by
    rw [one_mul, ← pow_succ, hs1, hcs]
  have hg_pow : g ^ (s - 1) = 1 :=
    Units.ext (by simpa using mul_right_cancel₀ g.ne_zero hmul)
  have hord : orderOf g = Nat.card F - 1 :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans (Nat.card_units F)
  rwa [← hord, orderOf_dvd_iff_pow_eq_one]

end SubfieldHomogeneityBase

section SubfieldHomogeneityExt

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]

/-- **Subfield-homogeneity dichotomy**: over a field extension $E / F$ with $F$ finite, if
$1 \le s$, $(|F| - 1) \nmid (s - 1)$, $1 \le d$, $\gcd(d, |F| - 1) = 1$, $u_1 \neq 0$ in $E$, and
$c \cdot u_1 = c^d \cdot u_2 + c^{d s} \cdot v_2$ for every $c \in F^\times$, then either
$d \equiv 1 \pmod{|F| - 1}$ and $v_2 = 0$, or $d s \equiv 1 \pmod{|F| - 1}$ and $u_2 = 0$. -/
theorem subfield_homogeneity_dichotomy {s d : ℕ} (hs : 1 ≤ s)
    (hndvd : ¬ (Nat.card F - 1) ∣ (s - 1)) (hd : 1 ≤ d)
    (hcop : d.Coprime (Nat.card F - 1)) {u₁ u₂ v₂ : E} (hu₁ : u₁ ≠ 0)
    (heq : ∀ c : F, c ≠ 0 →
      algebraMap F E c * u₁ = algebraMap F E (c ^ d) * u₂ + algebraMap F E (c ^ (d * s)) * v₂) :
    (d ≡ 1 [MOD Nat.card F - 1] ∧ v₂ = 0) ∨
      (d * s ≡ 1 [MOD Nat.card F - 1] ∧ u₂ = 0) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Nat.card F - 1 :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans (Nat.card_units F)
  set γ : E := algebraMap F E (g : F)
  set α : E := algebraMap F E ((g : F) ^ d)
  set β : E := algebraMap F E ((g : F) ^ (d * s))
  have h0 : u₁ = u₂ + v₂ := by
    simpa using heq 1 one_ne_zero
  have h1 : γ * u₁ = α * u₂ + β * v₂ := heq (g : F) g.ne_zero
  have h2 : γ ^ 2 * u₁ = α ^ 2 * u₂ + β ^ 2 * v₂ := by
    have hg2 := heq ((g : F) ^ 2) (pow_ne_zero 2 g.ne_zero)
    simpa only [pow_right_comm _ 2, map_pow, γ, α, β] using hg2
  have hquad : (γ - α) * (γ - β) * u₁ = 0 := by
    linear_combination h2 - (α + β) * h1 + α * β * h0
  have hαβ : α ≠ β := by
    intro hab
    have hgab : (g : F) ^ d = (g : F) ^ (d * s) := (algebraMap F E).injective hab
    have hs1 : d * (s - 1) + d = d * s := by
      calc d * (s - 1) + d = d * (s - 1 + 1) := by rw [mul_add, mul_one]
        _ = d * s := by rw [Nat.sub_add_cancel hs]
    have hmul : (g : F) ^ (d * (s - 1)) * (g : F) ^ d = 1 * (g : F) ^ d := by
      rw [one_mul, ← pow_add, hs1, hgab.symm]
    have hg_pow : g ^ (d * (s - 1)) = 1 :=
      Units.ext (by simpa using mul_right_cancel₀ (pow_ne_zero d g.ne_zero) hmul)
    have hdvd_mul : (Nat.card F - 1) ∣ d * (s - 1) := by
      rwa [← hord, orderOf_dvd_iff_pow_eq_one]
    exact hndvd (hcop.symm.dvd_of_dvd_mul_left hdvd_mul)
  have hmod_of_eq : ∀ n : ℕ, 1 ≤ n → algebraMap F E ((g : F) ^ n) = γ →
      n ≡ 1 [MOD Nat.card F - 1] := by
    intro n hn hgn
    have hgf : (g : F) ^ n = (g : F) := (algebraMap F E).injective hgn
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hmul : (g : F) ^ (n - 1) * (g : F) = 1 * (g : F) := by
      rw [one_mul, ← pow_succ, hn1, hgf]
    have hg_pow : g ^ (n - 1) = 1 :=
      Units.ext (by simpa using mul_right_cancel₀ g.ne_zero hmul)
    have hdvd : (Nat.card F - 1) ∣ n - 1 := by
      rwa [← hord, orderOf_dvd_iff_pow_eq_one]
    exact ((Nat.modEq_iff_dvd' hn).mpr hdvd).symm
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_right hu₁) with hγα | hγβ
  · have hγα_eq : γ = α := sub_eq_zero.mp hγα
    refine Or.inl ⟨hmod_of_eq d hd hγα_eq.symm, ?_⟩
    rw [hγα_eq] at h1
    have hv : (α - β) * v₂ = 0 := by linear_combination h1 - α * h0
    exact (mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr hαβ)
  · have hγβ_eq : γ = β := sub_eq_zero.mp hγβ
    refine Or.inr ⟨hmod_of_eq (d * s) (Nat.mul_pos hd hs) hγβ_eq.symm, ?_⟩
    rw [hγβ_eq] at h1
    have hu : (β - α) * u₂ = 0 := by linear_combination h1 - β * h0
    exact (mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr hαβ.symm)

/-- **Two-character coefficient identification**: over a field extension $E / F$ with $F$ finite,
if $1 \le s$, $(|F| - 1) \nmid (s - 1)$, $1 \le d$, $d \equiv 1 \pmod{|F| - 1}$, and
$c \cdot u_1 + c^s \cdot v_1 = c^d \cdot u_2 + c^{d s} \cdot v_2$ for all $c \in F^\times$, then
$u_1 = u_2$ and $v_1 = v_2$. -/
theorem subfield_homogeneity_eq {s d : ℕ} (hs : 1 ≤ s)
    (hndvd : ¬ (Nat.card F - 1) ∣ (s - 1)) (hd : 1 ≤ d)
    (hmod : d ≡ 1 [MOD Nat.card F - 1]) {u₁ v₁ u₂ v₂ : E}
    (heq : ∀ c : F, c ≠ 0 →
      algebraMap F E c * u₁ + algebraMap F E (c ^ s) * v₁ =
        algebraMap F E (c ^ d) * u₂ + algebraMap F E (c ^ (d * s)) * v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hpow_d : ∀ c : F, c ≠ 0 → c ^ d = c := by
    intro c hc
    let _ := Fintype.ofFinite F
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hd).mp hmod.symm
    have hd_eq : d = (Nat.card F - 1) * k + 1 := by omega
    have hc1 : c ^ (Nat.card F - 1) = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one c hc
    rw [hd_eq, pow_add, pow_mul, hc1, one_pow, one_mul, pow_one]
  have hdiff : ∀ c : F, c ≠ 0 →
      algebraMap F E c * (u₁ - u₂) + algebraMap F E (c ^ s) * (v₁ - v₂) = 0 := by
    intro c hc
    have hcd : c ^ d = c := hpow_d c hc
    have hcds : c ^ (d * s) = c ^ s := by rw [pow_mul, hcd]
    have h := heq c hc
    rw [hcd, hcds] at h
    linear_combination h
  have h1 : (u₁ - u₂) + (v₁ - v₂) = 0 := by
    simpa using hdiff 1 one_ne_zero
  obtain ⟨c, hc0, hcs⟩ := exists_ne_zero_pow_ne_self_of_not_dvd hs hndvd
  have hc_eq := hdiff c hc0
  have hv_mul : (algebraMap F E (c ^ s) - algebraMap F E c) * (v₁ - v₂) = 0 := by
    linear_combination hc_eq - algebraMap F E c * h1
  have hcs_alg : algebraMap F E (c ^ s) - algebraMap F E c ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hcs ((algebraMap F E).injective h)
  have hv : v₁ = v₂ := sub_eq_zero.mp ((mul_eq_zero.mp hv_mul).resolve_left hcs_alg)
  have hu : u₁ = u₂ := sub_eq_zero.mp (by rw [hv, sub_self, add_zero] at h1; exact h1)
  exact ⟨hu, hv⟩

end SubfieldHomogeneityExt

/-! ### 5. Concrete Equivalence and Separation Witnesses over `ZMod 5` -/

section Witnesses

/-- Primality fact for `5` used by the `ZMod 5` benchmark witnesses. -/
local instance instFactPrimeFiveEquiv : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete positive witness over `ZMod 5`: the permutation polynomials $X^3$ and $X$ are
quasi-multiplicatively equivalent ($d = 3$, $\gcd(3, 4) = 1$). -/
theorem isQMEquivalent_X_pow_three_X_zmod_five :
    IsQMEquivalent (X ^ 3 : (ZMod 5)[X]) (X : (ZMod 5)[X]) := by
  rw [isQMEquivalent_iff, Nat.card_zmod]
  refine ⟨3, by decide, by decide, by decide, 1, one_ne_zero, 1, one_ne_zero, fun x ↦ ?_⟩
  simp

/-- Concrete negative witness over `ZMod 5`: although $X^3$ and $X$ are QM-equivalent permutation
polynomials over `ZMod 5`, they are **not** linearly equivalent because
$|\mathrm{Rad}_+(X^3)| = 1 \neq 5 = |\mathrm{Rad}_+(X)|$. -/
theorem not_isLinearlyEquivalent_X_pow_three_X_zmod_five :
    ¬ IsLinearlyEquivalent (X ^ 3 : (ZMod 5)[X]) (X : (ZMod 5)[X]) := by
  intro h
  have hcard := natCard_additiveRadical_eq_of_isLinearlyEquivalent h
  have hX : additiveRadical (X : (ZMod 5)[X]) = Set.univ :=
    additiveRadical_of_isQLinearized_ringChar (IsQLinearized.X _)
  have hX3 : additiveRadical (X ^ 3 : (ZMod 5)[X]) = {0} := by
    have hpow : ∃ u v : ZMod 5, (u + v) ^ 3 ≠ u ^ 3 + v ^ 3 := ⟨1, 1, by decide⟩
    simpa using additiveRadical_X_pow_add_eq_singleton_zero
      (L := (0 : (ZMod 5)[X])) (fun _ _ ↦ by simp) (by decide : 0 < 3) hpow
  rw [hX, hX3, Nat.card_unique, Nat.card_congr (Equiv.Set.univ (ZMod 5)), Nat.card_zmod] at hcard
  omega

/-- Concrete positive witness over `ZMod 5`: $2 X^5$ and $X$ are linearly equivalent via
`FiniteField.isLinearlyEquivalent_of_eval_eq_mul_pow_ringChar`. -/
theorem isLinearlyEquivalent_two_mul_X_pow_five_X_zmod_five :
    IsLinearlyEquivalent (2 * X ^ 5 : (ZMod 5)[X]) (X : (ZMod 5)[X]) := by
  have hchar : ringChar (ZMod 5) = 5 := ZMod.ringChar_zmod_n 5
  refine isLinearlyEquivalent_of_eval_eq_mul_pow_ringChar
    (a := (2 : ZMod 5)) (b := (1 : ZMod 5)) (by decide) one_ne_zero 1 fun x ↦ ?_
  rw [hchar, pow_one]
  simp

/-- Concrete negative witness over `ZMod 5`: the affine permutation polynomial $X + 1$ is not
QM-equivalent to $X$ because every $a \cdot (b \cdot 0^d)$ with $d \ge 1$ vanishes at $0$. -/
theorem not_isQMEquivalent_X_add_one_X_zmod_five :
    ¬ IsQMEquivalent (X + 1 : (ZMod 5)[X]) (X : (ZMod 5)[X]) := by
  rintro ⟨d, hd1, _, _, a, _, b, _, heval⟩
  have h0 := heval 0
  simp [zero_pow (by omega : d ≠ 0)] at h0

end Witnesses

end FiniteField
