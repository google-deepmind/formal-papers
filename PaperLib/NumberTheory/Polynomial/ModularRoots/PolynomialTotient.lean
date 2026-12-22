module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import PaperLib.NumberTheory.Polynomial.ModularRoots.Basic

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.ZMod.Units
import TauCeti.Data.ZMod.Count

/-!
# Generalized Multivariate Polynomial Totients

This module develops generalized Euler totient functions associated with finite systems of
multivariate integer polynomials $F \subseteq \mathbb{Z}[X_i]_{i \in \sigma}$, extending
`PaperLib.NumberTheory.Polynomial.ModularRoots.Basic` (`PaperLib.MvPolynomial.commonModRootCount`)
following Csizmázia and Tóth (2025, Theorem 2.1) together with the strong polynomial totient
$\phi_F$ and prime-power inclusion–exclusion relations.

For $F \subseteq \mathbb{Z}[X_i]_{i \in \sigma}$ and a modulus $n \in \mathbb{N}$ (guarded to
$0$ at $n = 0$ by convention):
- `PaperLib.MvPolynomial.sysZeroCount`: $N_F(n) = \#\{x : \sigma \to \mathbb{Z}/n\mathbb{Z} :
  \forall f \in F,\ f(x) = 0\}$, the simultaneous modular root count of $F$.
- `PaperLib.MvPolynomial.sysUnionRootCount`: $U_F(n) = \#\{x : \sigma \to \mathbb{Z}/n\mathbb{Z} :
  \exists f \in F,\ f(x) = 0\}$, the union modular root count of $F$.
- `PaperLib.MvPolynomial.sysWeakTotient`: $\varphi_F(n) =
  \#\{x : \sigma \to \mathbb{Z}/n\mathbb{Z} : \gcd(\gcd_{f \in F} \mathrm{val}(f(x)),\, n) = 1\}$,
  the generalized (weak) totient of $F$.
- `PaperLib.MvPolynomial.sysStrongTotient`: $\phi_F(n) = \#\{x : \sigma \to \mathbb{Z}/n\mathbb{Z} :
  \forall f \in F,\ \gcd(\mathrm{val}(f(x)),\, n) = 1\}$, the strong totient of $F$.

## Main declarations

- `PaperLib.MvPolynomial.sysZeroCount`, `PaperLib.MvPolynomial.sysZeroCount_def`,
  `PaperLib.MvPolynomial.sysZeroCount_zero`, `PaperLib.MvPolynomial.sysZeroCount_one`,
  `PaperLib.MvPolynomial.sysZeroCount_eq_card_zmod`, `PaperLib.MvPolynomial.sysZeroCount_empty`,
  `PaperLib.MvPolynomial.sysZeroCount_pair`, `PaperLib.MvPolynomial.sysZeroCount_le`,
  `PaperLib.MvPolynomial.sysZeroCount_mul_of_coprime`,
  `PaperLib.MvPolynomial.sysZeroCount_prod_primeFactors_pow`: simultaneous modular root count,
  bridge to `PaperLib.MvPolynomial.commonModRootCount`, CRT multiplicativity, and prime-power
  factorization.
- `PaperLib.MvPolynomial.sysUnionRootCount`, `PaperLib.MvPolynomial.sysUnionRootCount_def`,
  `PaperLib.MvPolynomial.sysUnionRootCount_zero`,
  `PaperLib.MvPolynomial.sysUnionRootCount_one_of_nonempty`,
  `PaperLib.MvPolynomial.sysUnionRootCount_eq_card_zmod`,
  `PaperLib.MvPolynomial.sysUnionRootCount_empty`, `PaperLib.MvPolynomial.sysUnionRootCount_le`:
  union modular root count and boundary evaluations.
- `PaperLib.MvPolynomial.sysWeakTotient`, `PaperLib.MvPolynomial.sysWeakTotient_def`,
  `PaperLib.MvPolynomial.sysWeakTotient_zero`, `PaperLib.MvPolynomial.sysWeakTotient_one`,
  `PaperLib.MvPolynomial.sysWeakTotient_eq_card_zmod`, `PaperLib.MvPolynomial.sysWeakTotient_empty`,
  `PaperLib.MvPolynomial.sysWeakTotient_le`, `PaperLib.MvPolynomial.sysWeakTotientFun`,
  `PaperLib.MvPolynomial.sysWeakTotientFun_apply`,
  `PaperLib.MvPolynomial.isMultiplicative_sysWeakTotientFun`: weak polynomial totient and
  multiplicative `ArithmeticFunction ℕ` wrapper.
- `PaperLib.MvPolynomial.sysStrongTotient`, `PaperLib.MvPolynomial.sysStrongTotient_def`,
  `PaperLib.MvPolynomial.sysStrongTotient_zero`, `PaperLib.MvPolynomial.sysStrongTotient_one`,
  `PaperLib.MvPolynomial.sysStrongTotient_eq_card_zmod`,
  `PaperLib.MvPolynomial.sysStrongTotient_empty`, `PaperLib.MvPolynomial.sysStrongTotient_le`,
  `PaperLib.MvPolynomial.sysStrongTotient_le_sysWeakTotient`,
  `PaperLib.MvPolynomial.sysStrongTotient_eq_sysWeakTotient_prod`,
  `PaperLib.MvPolynomial.sysStrongTotientFun`, `PaperLib.MvPolynomial.sysStrongTotientFun_apply`,
  `PaperLib.MvPolynomial.isMultiplicative_sysStrongTotientFun`: strong polynomial totient,
  comparison and product-polynomial reduction to `sysWeakTotient`, and multiplicative
  `ArithmeticFunction ℕ` wrapper.
- `PaperLib.MvPolynomial.sysWeakTotient_mul_of_coprime`,
  `PaperLib.MvPolynomial.sysStrongTotient_mul_of_coprime`,
  `PaperLib.MvPolynomial.sysWeakTotient_prime_pow`,
  `PaperLib.MvPolynomial.sysStrongTotient_prime_pow`,
  `PaperLib.MvPolynomial.sysWeakTotient_mul_prod_primeFactors`,
  `PaperLib.MvPolynomial.sysStrongTotient_mul_prod_primeFactors`,
  `PaperLib.MvPolynomial.cast_sysWeakTotient_eq_mul_prod`,
  `PaperLib.MvPolynomial.cast_sysStrongTotient_eq_mul_prod`: CRT multiplicativity, prime-power
  closed forms, integer clearing forms, and Euler product formulas over any characteristic-zero
  field.
- `PaperLib.MvPolynomial.sysUnionRootCount_eq_sum_sysZeroCount`,
  `PaperLib.MvPolynomial.sysStrongTotient_prime_pow_eq_sum_sysWeakTotient`,
  `PaperLib.MvPolynomial.sysWeakTotient_prime_pow_eq_sum_sysStrongTotient`: inclusion–exclusion
  identities relating union and simultaneous root counts and prime-power weak and strong totients.
- Concrete witnesses and boundary sharpness:
  `PaperLib.MvPolynomial.sysWeakTotient_singleton_X`,
  `PaperLib.MvPolynomial.sysStrongTotient_singleton_X`,
  `PaperLib.MvPolynomial.sysStrongTotient_bivariate_fifteen`,
  `PaperLib.MvPolynomial.sysWeakTotient_bivariate_fifteen`,
  `PaperLib.MvPolynomial.sysStrongTotient_empty_prime_ne_sum_weak`.

## References

- N. Csizmázia and L. Tóth, *Generalizations of Euler's $\varphi$-function with respect to
  systems of polynomials of several variables*, 2025, arXiv:2508.19103.
- Tom M. Apostol, *Introduction to Analytic Number Theory*, Springer-Verlag, New York, 1976,
  doi:10.1007/978-3-662-28579-4.
- Kenneth Ireland and Michael Rosen, *A Classical Introduction to Modern Number Theory*,
  Springer-Verlag, New York, 1982, doi:10.1007/978-1-4757-1779-2.
- Gérald Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*,
  American Mathematical Society, Providence, RI, 2015, doi:10.1090/gsm/163.
* Udvas Acharjee, N. Uday Kiran, *Some Generalizations of Totient Function with Elementary
  Symmetric Sums*, arXiv:2511.19502 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### Private Congruence and Coprimality Helpers -/

private lemma ringHom_eval₂_intCast {σ R S : Type*} [CommRing R] [CommRing S]
    (ψ : R →+* S) (f : _root_.MvPolynomial σ ℤ) (x : σ → R) :
    ψ (f.eval₂ (Int.castRingHom R) x) = f.eval₂ (Int.castRingHom S) (ψ ∘ x) := by
  rw [hom_eval₂, RingHom.ext_int (ψ.comp (Int.castRingHom R)) (Int.castRingHom S)]
  rfl

private lemma eval₂_eq_zero_of_dvd_mod {σ : Type*} {d n : ℕ} [NeZero n]
    (hdn : d ∣ n) (f : _root_.MvPolynomial σ ℤ) (x : σ → ZMod n) :
    f.eval₂ (Int.castRingHom (ZMod d)) (fun i ↦ ((x i).val : ZMod d)) = 0 ↔
      (d : ℕ) ∣ (f.eval₂ (Int.castRingHom (ZMod n)) x).val := by
  have hcast : (fun i ↦ ((x i).val : ZMod d)) =
      (ZMod.castHom hdn (ZMod d)) ∘ x := by
    ext i
    rw [Function.comp_apply, ZMod.castHom_apply, ZMod.natCast_val]
  rw [hcast, ← ringHom_eval₂_intCast, ZMod.castHom_apply, ← ZMod.natCast_val,
    ZMod.natCast_eq_zero_iff]

private lemma coprime_finset_gcd_iff_exists_not_dvd {α : Type*} (F : Finset α)
    (g : α → ℕ) (n : ℕ) :
    Nat.Coprime (F.gcd g) n ↔ ∀ p, p.Prime → p ∣ n → ∃ f ∈ F, ¬ p ∣ g f := by
  rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd]
  push Not
  constructor
  · rintro ⟨p, hp, hpg, hpn⟩
    exact ⟨p, hp, hpn, fun f hf ↦ hpg.trans (Finset.gcd_dvd hf)⟩
  · rintro ⟨p, hp, hpn, hfg⟩
    exact ⟨p, hp, Finset.dvd_gcd hfg, hpn⟩

private lemma coprime_finset_gcd_eval_iff {σ : Type*} (F : Finset (_root_.MvPolynomial σ ℤ))
    {n : ℕ} [NeZero n] (x : σ → ZMod n) :
    Nat.Coprime (F.gcd fun f ↦ (f.eval₂ (Int.castRingHom (ZMod n)) x).val) n ↔
      ∀ p, p.Prime → p ∣ n →
        ∃ f ∈ F, f.eval₂ (Int.castRingHom (ZMod p)) (fun i ↦ ((x i).val : ZMod p)) ≠ 0 := by
  rw [coprime_finset_gcd_iff_exists_not_dvd]
  refine forall_congr' fun p ↦ forall_congr' fun _ ↦ forall_congr' fun hpn ↦
    exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  exact (eval₂_eq_zero_of_dvd_mod hpn f x).not.symm

private lemma coprime_prod_eval_iff_forall {σ : Type*} (F : Finset (_root_.MvPolynomial σ ℤ))
    {n : ℕ} [NeZero n] (x : σ → ZMod n) :
    Nat.Coprime ((∏ f ∈ F, f).eval₂ (Int.castRingHom (ZMod n)) x).val n ↔
      ∀ f ∈ F, Nat.Coprime (f.eval₂ (Int.castRingHom (ZMod n)) x).val n := by
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val, ← coe_eval₂Hom, map_prod,
    IsUnit.prod_iff]
  refine forall_congr' fun f ↦ imp_congr_right fun _ ↦ ?_
  rw [coe_eval₂Hom, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

private lemma card_filter_mod_prime {σ : Type*} [Fintype σ] [DecidableEq σ]
    {p r : ℕ} (hp : p.Prime) (hr : 0 < r) [NeZero p] [NeZero (p ^ r)]
    (Q : (σ → ZMod p) → Prop) [DecidablePred Q] :
    ((Finset.univ : Finset (σ → ZMod (p ^ r))).filter fun x ↦
      Q (fun i ↦ ((x i).val : ZMod p))).card =
      p ^ ((r - 1) * Fintype.card σ) *
        ((Finset.univ : Finset (σ → ZMod p)).filter Q).card := by
  have hdp : p ∣ p ^ r := dvd_pow_self p hr.ne'
  let π : (σ → ZMod (p ^ r)) → (σ → ZMod p) := fun x i ↦ ((x i).val : ZMod p)
  have hfib (y : σ → ZMod p) :
      ((Finset.univ : Finset (σ → ZMod (p ^ r))).filter fun x ↦ π x = y).card =
        p ^ ((r - 1) * Fintype.card σ) := by
    have heq :
        ((Finset.univ : Finset (σ → ZMod (p ^ r))).filter fun x ↦ π x = y) =
          Fintype.piFinset fun i ↦
            (Finset.univ : Finset (ZMod (p ^ r))).filter fun z ↦ (z.val : ZMod p) = y i := by
      ext x
      simp [π, funext_iff]
    rw [heq, Fintype.card_piFinset]
    have hsingle (i : σ) :
        ((Finset.univ : Finset (ZMod (p ^ r))).filter fun z ↦ (z.val : ZMod p) = y i).card =
          p ^ (r - 1) := by
      have hmul := ZMod.mul_card_filter_natCast_val hdp (· = y i)
      simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton,
        mul_one] at hmul
      have hpr : p ^ r = p * p ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
      exact mul_left_cancel₀ hp.ne_zero (by simpa using hmul.trans hpr)
    simp_rw [hsingle, Finset.prod_const, Finset.card_univ, ← pow_mul]
  rw [Finset.card_eq_sum_card_fiberwise (f := π)
    (t := (Finset.univ : Finset (σ → ZMod p)).filter Q) (fun x hx ↦ ?_)]
  · calc
      ∑ y ∈ (Finset.univ : Finset (σ → ZMod p)).filter Q,
          ((Finset.univ : Finset (σ → ZMod (p ^ r))).filter
            (fun x ↦ Q (fun i ↦ ((x i).val : ZMod p))) |>.filter fun x ↦ π x = y).card
        = ∑ y ∈ (Finset.univ : Finset (σ → ZMod p)).filter Q,
            ((Finset.univ : Finset (σ → ZMod (p ^ r))).filter fun x ↦ π x = y).card := by
          refine Finset.sum_congr rfl fun y hy ↦ congrArg Finset.card (Finset.ext fun x ↦ ?_)
          have hyQ : Q y := (Finset.mem_filter.mp hy).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by change Q (π x); rwa [h], h⟩⟩
      _ = ∑ _y ∈ (Finset.univ : Finset (σ → ZMod p)).filter Q,
            p ^ ((r - 1) * Fintype.card σ) := Finset.sum_congr rfl fun y _ ↦ hfib y
      _ = p ^ ((r - 1) * Fintype.card σ) *
            ((Finset.univ : Finset (σ → ZMod p)).filter Q).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx

/-! ### Core Definitions and Basic API -/

/-- Number of simultaneous roots $x : \sigma \to \mathbb{Z}/r\mathbb{Z}$ satisfying
$f(x) \equiv 0 \pmod r$ for every $f \in F$, guarded to $0$ at $r = 0$. -/
@[expose]
noncomputable def sysZeroCount {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) (r : ℕ) : ℕ :=
  if hr : r = 0 then 0
  else
    have : NeZero r := ⟨hr⟩
    have : DecidableEq σ := Classical.decEq σ
    ((Finset.univ : Finset (σ → ZMod r)).filter fun x ↦
      ∀ f ∈ F, f.eval₂ (Int.castRingHom (ZMod r)) x = 0).card

/-- Definitional unfolding of `PaperLib.MvPolynomial.sysZeroCount`. -/
lemma sysZeroCount_def {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) (r : ℕ) :
    sysZeroCount F r =
      if hr : r = 0 then 0
      else
        have : NeZero r := ⟨hr⟩
        have : DecidableEq σ := Classical.decEq σ
        ((Finset.univ : Finset (σ → ZMod r)).filter fun x ↦
          ∀ f ∈ F, f.eval₂ (Int.castRingHom (ZMod r)) x = 0).card := rfl

/-- At modulus $r = 0$, `PaperLib.MvPolynomial.sysZeroCount` vanishes by convention. -/
@[simp, grind =]
lemma sysZeroCount_zero {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) :
    sysZeroCount F 0 = 0 := by
  rw [sysZeroCount_def, dite_eq_left rfl]

/-- Characterization of `PaperLib.MvPolynomial.sysZeroCount` as a filtered cardinality over
$\sigma \to \mathbb{Z}/r\mathbb{Z}$ when `[NeZero r]`. -/
lemma sysZeroCount_eq_card_zmod {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) {r : ℕ} [NeZero r] :
    sysZeroCount F r =
      ((Finset.univ : Finset (σ → ZMod r)).filter fun x ↦
        ∀ f ∈ F, f.eval₂ (Int.castRingHom (ZMod r)) x = 0).card := by
  rw [sysZeroCount_def, dite_eq_right (NeZero.ne r)]
  convert rfl

/-- At modulus $r = 1$, every polynomial system has $1$ simultaneous root in
$\sigma \to \mathbb{Z}/1\mathbb{Z}$. -/
@[simp, grind =]
lemma sysZeroCount_one {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) :
    sysZeroCount F 1 = 1 := by
  classical
  rw [sysZeroCount_eq_card_zmod]
  have hsub : ((Finset.univ : Finset (σ → ZMod 1)).filter fun x ↦
      ∀ f ∈ F, f.eval₂ (Int.castRingHom (ZMod 1)) x = 0) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ _ _ ↦ Subsingleton.elim _ _
  rw [hsub, Finset.card_univ, Fintype.card_fun, ZMod.card, one_pow]

/-- For the empty system $F = \emptyset$ and nonzero modulus $r \ne 0$, every point in
$\sigma \to \mathbb{Z}/r\mathbb{Z}$ vacuously satisfies all congruences, so
`sysZeroCount ∅ r = r ^ Fintype.card σ`. -/
lemma sysZeroCount_empty {σ : Type*} [Fintype σ] {r : ℕ} (hr : r ≠ 0) :
    sysZeroCount (∅ : Finset (_root_.MvPolynomial σ ℤ)) r = r ^ Fintype.card σ := by
  classical
  have : NeZero r := ⟨hr⟩
  rw [sysZeroCount_eq_card_zmod]
  have hsub : ((Finset.univ : Finset (σ → ZMod r)).filter fun x ↦
      ∀ f ∈ (∅ : Finset (_root_.MvPolynomial σ ℤ)),
        f.eval₂ (Int.castRingHom (ZMod r)) x = 0) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ _ hf ↦ False.elim (Finset.notMem_empty _ hf)
  rw [hsub, Finset.card_univ, Fintype.card_fun, ZMod.card]

/-- Bridge between `PaperLib.MvPolynomial.sysZeroCount` on a pair `{f, g}` and
`PaperLib.MvPolynomial.commonModRootCount f g r`. -/
lemma sysZeroCount_pair {σ : Type*} [Fintype σ] [DecidableEq (_root_.MvPolynomial σ ℤ)]
    (f g : _root_.MvPolynomial σ ℤ) (r : ℕ) :
    sysZeroCount {f, g} r = commonModRootCount f g r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · classical
    have : NeZero r := ⟨hr⟩
    rw [sysZeroCount_eq_card_zmod, commonModRootCount_eq_card_zmod]
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]

/-- Trivial upper bound: `PaperLib.MvPolynomial.sysZeroCount F r ≤ r ^ Fintype.card σ`. -/
lemma sysZeroCount_le {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) (r : ℕ) :
    sysZeroCount F r ≤ r ^ Fintype.card σ := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · classical
    have : NeZero r := ⟨hr⟩
    rw [sysZeroCount_eq_card_zmod]
    exact (Finset.card_filter_le _ _).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fun, ZMod.card])

/-- Chinese Remainder Theorem multiplicativity of `PaperLib.MvPolynomial.sysZeroCount` for coprime
moduli. -/
theorem sysZeroCount_mul_of_coprime {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) {m n : ℕ} (hcop : m.Coprime n) :
    sysZeroCount F (m * n) = sysZeroCount F m * sysZeroCount F n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  classical
  have : NeZero m := ⟨hm0⟩
  have : NeZero n := ⟨hn0⟩
  have : NeZero (m * n) := ⟨mul_ne_zero hm0 hn0⟩
  rw [sysZeroCount_eq_card_zmod, sysZeroCount_eq_card_zmod, sysZeroCount_eq_card_zmod,
    ← Finset.card_product]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  have heval (h : _root_.MvPolynomial σ ℤ) (x : σ → ZMod (m * n)) :
      h.eval₂ (Int.castRingHom (ZMod (m * n))) x = 0 ↔
        h.eval₂ (Int.castRingHom (ZMod m)) (fun i ↦ (e (x i)).1) = 0 ∧
        h.eval₂ (Int.castRingHom (ZMod n)) (fun i ↦ (e (x i)).2) = 0 := by
    have h1 := ringHom_eval₂_intCast ((RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom) h x
    have h2 := ringHom_eval₂_intCast ((RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom) h x
    change (e (h.eval₂ (Int.castRingHom (ZMod (m * n))) x)).1 =
      h.eval₂ (Int.castRingHom (ZMod m)) (fun i ↦ (e (x i)).1) at h1
    change (e (h.eval₂ (Int.castRingHom (ZMod (m * n))) x)).2 =
      h.eval₂ (Int.castRingHom (ZMod n)) (fun i ↦ (e (x i)).2) at h2
    rw [← h1, ← h2]
    exact ⟨fun hx ↦ by simp [hx],
      fun ⟨hx1, hx2⟩ ↦ e.injective (by rw [map_zero]; exact Prod.ext hx1 hx2)⟩
  refine Finset.card_bij
    (fun x _ ↦ (fun i ↦ (e (x i)).1, fun i ↦ (e (x i)).2))
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) ?_
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨fun f hf ↦ ((heval f x).mp (hx f hf)).1, fun f hf ↦ ((heval f x).mp (hx f hf)).2⟩
  · ext i
    exact e.injective (Prod.ext (congr_fun (congr_arg Prod.fst h) i)
      (congr_fun (congr_arg Prod.snd h) i))
  · rintro ⟨y, z⟩ hyz
    refine ⟨fun i ↦ e.symm (y i, z i), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hyz ⊢
      intro f hf
      refine (heval f _).mpr ?_
      simpa only [e.apply_symm_apply] using ⟨hyz.1 f hf, hyz.2 f hf⟩
    · ext i <;> simp [e.apply_symm_apply]

/-- Prime-power CRT decomposition of `PaperLib.MvPolynomial.sysZeroCount` for any nonzero
modulus $r$. -/
theorem sysZeroCount_prod_primeFactors_pow {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) {r : ℕ} (hr : r ≠ 0) :
    sysZeroCount F r =
      ∏ p ∈ r.primeFactors, sysZeroCount F (p ^ r.factorization p) := by
  classical
  have : NeZero r := ⟨hr⟩
  rw [sysZeroCount_eq_card_zmod]
  let e := ZMod.equivPi r hr
  have he (h : _root_.MvPolynomial σ ℤ) (x : σ → ZMod r) (p : r.primeFactors) :
      h.eval₂ (Int.castRingHom (ZMod ((p : ℕ) ^ r.factorization p))) (fun i ↦ e (x i) p) =
        e (h.eval₂ (Int.castRingHom (ZMod r)) x) p :=
    (ringHom_eval₂_intCast
      ((Pi.evalRingHom (fun q : r.primeFactors ↦ ZMod ((q : ℕ) ^ r.factorization q)) p).comp
        e.toRingHom) h x).symm
  have hiff (x : σ → ZMod r) :
      (∀ f ∈ F, f.eval₂ (Int.castRingHom (ZMod r)) x = 0) ↔
      ∀ p : r.primeFactors, ∀ f ∈ F,
        f.eval₂ (Int.castRingHom (ZMod ((p : ℕ) ^ r.factorization p)))
          (fun i ↦ e (x i) p) = 0 := by
    constructor
    · intro hx p f hf
      rw [he, hx f hf, map_zero, Pi.zero_apply]
    · intro hx f hf
      rw [← map_eq_zero_iff e e.injective, funext_iff]
      intro p
      rw [← he, Pi.zero_apply]
      exact hx p f hf
  let eFn : (σ → ZMod r) ≃ ∀ p : r.primeFactors, σ → ZMod ((p : ℕ) ^ r.factorization p) :=
    (Equiv.piCongrRight fun _ ↦ e.toEquiv).trans (Equiv.piComm _)
  let eqv :
      {x : σ → ZMod r // ∀ f ∈ F, f.eval₂ (Int.castRingHom (ZMod r)) x = 0} ≃
      ∀ p : r.primeFactors,
        {y : σ → ZMod ((p : ℕ) ^ r.factorization p) //
          ∀ f ∈ F, f.eval₂ (Int.castRingHom (ZMod ((p : ℕ) ^ r.factorization p))) y = 0} :=
    (eFn.subtypeEquiv hiff).trans Equiv.subtypePiEquivPi
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr eqv, Nat.card_pi,
    Finset.prod_coe_sort r.primeFactors
      (fun p ↦ Nat.card {y : σ → ZMod (p ^ r.factorization p) //
        ∀ f ∈ F, f.eval₂ (Int.castRingHom (ZMod (p ^ r.factorization p))) y = 0})]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have : NeZero (p ^ r.factorization p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, sysZeroCount_eq_card_zmod]

/-- Number of points $x : \sigma \to \mathbb{Z}/r\mathbb{Z}$ satisfying $f(x) \equiv 0 \pmod r$
for at least one $f \in F$, guarded to $0$ at $r = 0$. -/
@[expose]
noncomputable def sysUnionRootCount {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) (r : ℕ) : ℕ :=
  if hr : r = 0 then 0
  else
    have : NeZero r := ⟨hr⟩
    have : DecidableEq σ := Classical.decEq σ
    ((Finset.univ : Finset (σ → ZMod r)).filter fun x ↦
      ∃ f ∈ F, f.eval₂ (Int.castRingHom (ZMod r)) x = 0).card

/-- Definitional unfolding of `PaperLib.MvPolynomial.sysUnionRootCount`. -/
lemma sysUnionRootCount_def {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) (r : ℕ) :
    sysUnionRootCount F r =
      if hr : r = 0 then 0
      else
        have : NeZero r := ⟨hr⟩
        have : DecidableEq σ := Classical.decEq σ
        ((Finset.univ : Finset (σ → ZMod r)).filter fun x ↦
          ∃ f ∈ F, f.eval₂ (Int.castRingHom (ZMod r)) x = 0).card := rfl

/-- At modulus $r = 0$, `PaperLib.MvPolynomial.sysUnionRootCount` vanishes by convention. -/
@[simp, grind =]
lemma sysUnionRootCount_zero {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) :
    sysUnionRootCount F 0 = 0 := by
  rw [sysUnionRootCount_def, dite_eq_left rfl]

/-- Characterization of `PaperLib.MvPolynomial.sysUnionRootCount` as a filtered cardinality over
$\sigma \to \mathbb{Z}/r\mathbb{Z}$ when `[NeZero r]`. -/
lemma sysUnionRootCount_eq_card_zmod {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) {r : ℕ} [NeZero r] :
    sysUnionRootCount F r =
      ((Finset.univ : Finset (σ → ZMod r)).filter fun x ↦
        ∃ f ∈ F, f.eval₂ (Int.castRingHom (ZMod r)) x = 0).card := by
  rw [sysUnionRootCount_def, dite_eq_right (NeZero.ne r)]
  convert rfl

/-- At modulus $r = 1$, a nonempty polynomial system has `sysUnionRootCount F 1 = 1`. -/
@[simp, grind =]
lemma sysUnionRootCount_one_of_nonempty {σ : Type*} [Fintype σ]
    {F : Finset (_root_.MvPolynomial σ ℤ)} (hF : F.Nonempty) :
    sysUnionRootCount F 1 = 1 := by
  classical
  rw [sysUnionRootCount_eq_card_zmod]
  obtain ⟨f₀, hf₀⟩ := hF
  have hsub : ((Finset.univ : Finset (σ → ZMod 1)).filter fun x ↦
      ∃ f ∈ F, f.eval₂ (Int.castRingHom (ZMod 1)) x = 0) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ ↦ ⟨f₀, hf₀, Subsingleton.elim _ _⟩
  rw [hsub, Finset.card_univ, Fintype.card_fun, ZMod.card, one_pow]

/-- The empty system has no member $f \in \emptyset$, so `sysUnionRootCount ∅ r = 0` for all
$r \in \mathbb{N}$. -/
@[simp, grind =]
lemma sysUnionRootCount_empty {σ : Type*} [Fintype σ] (r : ℕ) :
    sysUnionRootCount (∅ : Finset (_root_.MvPolynomial σ ℤ)) r = 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · classical
    have : NeZero r := ⟨hr⟩
    rw [sysUnionRootCount_eq_card_zmod]
    have hsub : ((Finset.univ : Finset (σ → ZMod r)).filter fun x ↦
        ∃ f ∈ (∅ : Finset (_root_.MvPolynomial σ ℤ)),
          f.eval₂ (Int.castRingHom (ZMod r)) x = 0) = ∅ := by
      ext x
      simp
    rw [hsub, Finset.card_empty]

/-- Trivial upper bound: `PaperLib.MvPolynomial.sysUnionRootCount F r ≤ r ^ Fintype.card σ`. -/
lemma sysUnionRootCount_le {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) (r : ℕ) :
    sysUnionRootCount F r ≤ r ^ Fintype.card σ := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · classical
    have : NeZero r := ⟨hr⟩
    rw [sysUnionRootCount_eq_card_zmod]
    exact (Finset.card_filter_le _ _).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fun, ZMod.card])

/-- Generalized (weak) Euler totient $\varphi_F(n)$ of a polynomial system $F$: the number of
$x : \sigma \to \mathbb{Z}/n\mathbb{Z}$ for which $\gcd(\gcd_{f \in F} \mathrm{val}(f(x)), n) = 1$,
guarded to $0$ at $n = 0$. -/
@[expose]
noncomputable def sysWeakTotient {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) (n : ℕ) : ℕ :=
  if hn : n = 0 then 0
  else
    have : NeZero n := ⟨hn⟩
    have : DecidableEq σ := Classical.decEq σ
    ((Finset.univ : Finset (σ → ZMod n)).filter fun x ↦
      Nat.Coprime (F.gcd fun f ↦ (f.eval₂ (Int.castRingHom (ZMod n)) x).val) n).card

/-- Definitional unfolding of `PaperLib.MvPolynomial.sysWeakTotient`. -/
lemma sysWeakTotient_def {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) (n : ℕ) :
    sysWeakTotient F n =
      if hn : n = 0 then 0
      else
        have : NeZero n := ⟨hn⟩
        have : DecidableEq σ := Classical.decEq σ
        ((Finset.univ : Finset (σ → ZMod n)).filter fun x ↦
          Nat.Coprime (F.gcd fun f ↦ (f.eval₂ (Int.castRingHom (ZMod n)) x).val) n).card := rfl

/-- At modulus $n = 0$, `PaperLib.MvPolynomial.sysWeakTotient` vanishes by convention. -/
@[simp, grind =]
lemma sysWeakTotient_zero {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) :
    sysWeakTotient F 0 = 0 := by
  rw [sysWeakTotient_def, dite_eq_left rfl]

/-- Characterization of `PaperLib.MvPolynomial.sysWeakTotient` as a filtered cardinality over
$\sigma \to \mathbb{Z}/n\mathbb{Z}$ when `[NeZero n]`. -/
lemma sysWeakTotient_eq_card_zmod {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) {n : ℕ} [NeZero n] :
    sysWeakTotient F n =
      ((Finset.univ : Finset (σ → ZMod n)).filter fun x ↦
        Nat.Coprime (F.gcd fun f ↦ (f.eval₂ (Int.castRingHom (ZMod n)) x).val) n).card := by
  rw [sysWeakTotient_def, dite_eq_right (NeZero.ne n)]
  convert rfl

/-- At modulus $n = 1$, every integer is coprime to $1$, so `sysWeakTotient F 1 = 1`. -/
@[simp, grind =]
lemma sysWeakTotient_one {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) :
    sysWeakTotient F 1 = 1 := by
  classical
  rw [sysWeakTotient_eq_card_zmod]
  have hsub : ((Finset.univ : Finset (σ → ZMod 1)).filter fun x ↦
      Nat.Coprime (F.gcd fun f ↦ (f.eval₂ (Int.castRingHom (ZMod 1)) x).val) 1) =
        Finset.univ :=
    Finset.filter_true_of_mem fun _ _ ↦ Nat.coprime_one_right _
  rw [hsub, Finset.card_univ, Fintype.card_fun, ZMod.card, one_pow]

/-- On the empty system $F = \emptyset$, the empty `Finset.gcd` equals $0$, which is coprime to
$n$ iff $n = 1$, so `sysWeakTotient ∅ n = if n = 1 then 1 else 0`. -/
@[simp, grind =]
lemma sysWeakTotient_empty {σ : Type*} [Fintype σ] (n : ℕ) :
    sysWeakTotient (∅ : Finset (_root_.MvPolynomial σ ℤ)) n = if n = 1 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · classical
      have : NeZero n := ⟨hn0⟩
      rw [sysWeakTotient_eq_card_zmod, ite_eq_right hn1]
      have hsub : ((Finset.univ : Finset (σ → ZMod n)).filter fun x ↦
          Nat.Coprime ((∅ : Finset (_root_.MvPolynomial σ ℤ)).gcd fun f ↦
            (f.eval₂ (Int.castRingHom (ZMod n)) x).val) n) = ∅ := by
        ext x
        simp [hn1]
      rw [hsub, Finset.card_empty]

/-- Trivial upper bound: `PaperLib.MvPolynomial.sysWeakTotient F n ≤ n ^ Fintype.card σ`. -/
lemma sysWeakTotient_le {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) (n : ℕ) :
    sysWeakTotient F n ≤ n ^ Fintype.card σ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · classical
    have : NeZero n := ⟨hn⟩
    rw [sysWeakTotient_eq_card_zmod]
    exact (Finset.card_filter_le _ _).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fun, ZMod.card])

/-- Strong Euler totient $\phi_F(n)$ of a polynomial system $F$: the number of
$x : \sigma \to \mathbb{Z}/n\mathbb{Z}$ such that $\gcd(\mathrm{val}(f(x)), n) = 1$ for every
$f \in F$, guarded to $0$ at $n = 0$. -/
@[expose]
noncomputable def sysStrongTotient {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) (n : ℕ) : ℕ :=
  if hn : n = 0 then 0
  else
    have : NeZero n := ⟨hn⟩
    have : DecidableEq σ := Classical.decEq σ
    ((Finset.univ : Finset (σ → ZMod n)).filter fun x ↦
      ∀ f ∈ F, Nat.Coprime (f.eval₂ (Int.castRingHom (ZMod n)) x).val n).card

/-- Definitional unfolding of `PaperLib.MvPolynomial.sysStrongTotient`. -/
lemma sysStrongTotient_def {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) (n : ℕ) :
    sysStrongTotient F n =
      if hn : n = 0 then 0
      else
        have : NeZero n := ⟨hn⟩
        have : DecidableEq σ := Classical.decEq σ
        ((Finset.univ : Finset (σ → ZMod n)).filter fun x ↦
          ∀ f ∈ F, Nat.Coprime (f.eval₂ (Int.castRingHom (ZMod n)) x).val n).card := rfl

/-- At modulus $n = 0$, `PaperLib.MvPolynomial.sysStrongTotient` vanishes by convention. -/
@[simp, grind =]
lemma sysStrongTotient_zero {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) :
    sysStrongTotient F 0 = 0 := by
  rw [sysStrongTotient_def, dite_eq_left rfl]

/-- Characterization of `PaperLib.MvPolynomial.sysStrongTotient` as a filtered cardinality over
$\sigma \to \mathbb{Z}/n\mathbb{Z}$ when `[NeZero n]`. -/
lemma sysStrongTotient_eq_card_zmod {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) {n : ℕ} [NeZero n] :
    sysStrongTotient F n =
      ((Finset.univ : Finset (σ → ZMod n)).filter fun x ↦
        ∀ f ∈ F, Nat.Coprime (f.eval₂ (Int.castRingHom (ZMod n)) x).val n).card := by
  rw [sysStrongTotient_def, dite_eq_right (NeZero.ne n)]
  convert rfl

/-- At modulus $n = 1$, every integer is coprime to $1$, so `sysStrongTotient F 1 = 1`. -/
@[simp, grind =]
lemma sysStrongTotient_one {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) :
    sysStrongTotient F 1 = 1 := by
  classical
  rw [sysStrongTotient_eq_card_zmod]
  have hsub : ((Finset.univ : Finset (σ → ZMod 1)).filter fun x ↦
      ∀ f ∈ F, Nat.Coprime (f.eval₂ (Int.castRingHom (ZMod 1)) x).val 1) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ _ _ ↦ Nat.coprime_one_right _
  rw [hsub, Finset.card_univ, Fintype.card_fun, ZMod.card, one_pow]

/-- On the empty system $F = \emptyset$ and nonzero modulus $n \ne 0$, the universal condition
holds vacuously, so `sysStrongTotient ∅ n = n ^ Fintype.card σ`. -/
lemma sysStrongTotient_empty {σ : Type*} [Fintype σ] {n : ℕ} (hn : n ≠ 0) :
    sysStrongTotient (∅ : Finset (_root_.MvPolynomial σ ℤ)) n = n ^ Fintype.card σ := by
  classical
  have : NeZero n := ⟨hn⟩
  rw [sysStrongTotient_eq_card_zmod]
  have hsub : ((Finset.univ : Finset (σ → ZMod n)).filter fun x ↦
      ∀ f ∈ (∅ : Finset (_root_.MvPolynomial σ ℤ)),
        Nat.Coprime (f.eval₂ (Int.castRingHom (ZMod n)) x).val n) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ _ hf ↦ False.elim (Finset.notMem_empty _ hf)
  rw [hsub, Finset.card_univ, Fintype.card_fun, ZMod.card]

/-- Trivial upper bound: `PaperLib.MvPolynomial.sysStrongTotient F n ≤ n ^ Fintype.card σ`. -/
lemma sysStrongTotient_le {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) (n : ℕ) :
    sysStrongTotient F n ≤ n ^ Fintype.card σ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · classical
    have : NeZero n := ⟨hn⟩
    rw [sysStrongTotient_eq_card_zmod]
    exact (Finset.card_filter_le _ _).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fun, ZMod.card])

/-- Strong totient is at most weak totient for every nonempty system $F$:
`sysStrongTotient F n ≤ sysWeakTotient F n`. -/
lemma sysStrongTotient_le_sysWeakTotient {σ : Type*} [Fintype σ]
    {F : Finset (_root_.MvPolynomial σ ℤ)} (hF : F.Nonempty) (n : ℕ) :
    sysStrongTotient F n ≤ sysWeakTotient F n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · classical
    have : NeZero n := ⟨hn⟩
    obtain ⟨f₀, hf₀⟩ := hF
    rw [sysStrongTotient_eq_card_zmod, sysWeakTotient_eq_card_zmod]
    refine Finset.card_le_card fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (hx f₀ hf₀).coprime_dvd_left (Finset.gcd_dvd hf₀)

/-- Reduction of the strong totient to the weak totient of the product polynomial:
`sysStrongTotient F n = sysWeakTotient {∏ f ∈ F, f} n` for every system $F$ and modulus $n$. -/
lemma sysStrongTotient_eq_sysWeakTotient_prod {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) (n : ℕ) :
    sysStrongTotient F n = sysWeakTotient {∏ f ∈ F, f} n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · classical
    have : NeZero n := ⟨hn⟩
    rw [sysStrongTotient_eq_card_zmod, sysWeakTotient_eq_card_zmod]
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    rw [Finset.gcd_singleton, normalize_eq, coprime_prod_eval_iff_forall]

/-- Packaging `PaperLib.MvPolynomial.sysWeakTotient F` as an `ArithmeticFunction ℕ`. -/
@[expose]
noncomputable def sysWeakTotientFun {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) : ArithmeticFunction ℕ where
  toFun := sysWeakTotient F
  map_zero' := sysWeakTotient_zero F

/-- Unfolded `ZeroHom` definition of `PaperLib.MvPolynomial.sysWeakTotientFun`. -/
lemma sysWeakTotientFun_def {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) :
    sysWeakTotientFun F = ⟨sysWeakTotient F, sysWeakTotient_zero F⟩ := rfl

/-- Pointwise evaluation of `PaperLib.MvPolynomial.sysWeakTotientFun`. -/
@[simp, grind =]
lemma sysWeakTotientFun_apply {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) (n : ℕ) :
    sysWeakTotientFun F n = sysWeakTotient F n := rfl

/-- Packaging `PaperLib.MvPolynomial.sysStrongTotient F` as an `ArithmeticFunction ℕ`. -/
@[expose]
noncomputable def sysStrongTotientFun {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) : ArithmeticFunction ℕ where
  toFun := sysStrongTotient F
  map_zero' := sysStrongTotient_zero F

/-- Unfolded `ZeroHom` definition of `PaperLib.MvPolynomial.sysStrongTotientFun`. -/
lemma sysStrongTotientFun_def {σ : Type*} [Fintype σ] (F : Finset (_root_.MvPolynomial σ ℤ)) :
    sysStrongTotientFun F = ⟨sysStrongTotient F, sysStrongTotient_zero F⟩ := rfl

/-- Pointwise evaluation of `PaperLib.MvPolynomial.sysStrongTotientFun`. -/
@[simp, grind =]
lemma sysStrongTotientFun_apply {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) (n : ℕ) :
    sysStrongTotientFun F n = sysStrongTotient F n := rfl

/-! ### Multiplicativity, Prime-Power Closed Forms, and Euler Products -/

private lemma cast_zmod_crt_fst {m n p : ℕ} [NeZero m] [NeZero (m * n)]
    (hcop : m.Coprime n) (hpm : p ∣ m) (z : ZMod (m * n)) :
    (((ZMod.chineseRemainder hcop z).1).val : ZMod p) = (z.val : ZMod p) := by
  have hcomp : (ZMod.castHom hpm (ZMod p)).comp
      ((RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hcop).toRingHom) =
      ZMod.castHom (hpm.trans (dvd_mul_right m n)) (ZMod p) :=
    Subsingleton.elim _ _
  have hz := DFunLike.congr_fun hcomp z
  simpa [ZMod.castHom_apply, ZMod.natCast_val] using hz

private lemma cast_zmod_crt_snd {m n p : ℕ} [NeZero n] [NeZero (m * n)]
    (hcop : m.Coprime n) (hpn : p ∣ n) (z : ZMod (m * n)) :
    (((ZMod.chineseRemainder hcop z).2).val : ZMod p) = (z.val : ZMod p) := by
  have hcomp : (ZMod.castHom hpn (ZMod p)).comp
      ((RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hcop).toRingHom) =
      ZMod.castHom (hpn.trans (dvd_mul_left n m)) (ZMod p) :=
    Subsingleton.elim _ _
  have hz := DFunLike.congr_fun hcomp z
  simpa [ZMod.castHom_apply, ZMod.natCast_val] using hz

/-- Chinese Remainder Theorem multiplicativity of `PaperLib.MvPolynomial.sysWeakTotient` for coprime
moduli. -/
theorem sysWeakTotient_mul_of_coprime {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) {m n : ℕ} (hcop : m.Coprime n) :
    sysWeakTotient F (m * n) = sysWeakTotient F m * sysWeakTotient F n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  classical
  have : NeZero m := ⟨hm0⟩
  have : NeZero n := ⟨hn0⟩
  have : NeZero (m * n) := ⟨mul_ne_zero hm0 hn0⟩
  rw [sysWeakTotient_eq_card_zmod, sysWeakTotient_eq_card_zmod, sysWeakTotient_eq_card_zmod,
    ← Finset.card_product]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  have hiff (x : σ → ZMod (m * n)) :
      Nat.Coprime (F.gcd fun f ↦ (f.eval₂ (Int.castRingHom (ZMod (m * n))) x).val) (m * n) ↔
        Nat.Coprime (F.gcd fun f ↦
          (f.eval₂ (Int.castRingHom (ZMod m)) (fun i ↦ (e (x i)).1)).val) m ∧
        Nat.Coprime (F.gcd fun f ↦
          (f.eval₂ (Int.castRingHom (ZMod n)) (fun i ↦ (e (x i)).2)).val) n := by
    simp only [coprime_finset_gcd_eval_iff]
    constructor
    · intro h
      refine ⟨fun p hp hpm ↦ ?_, fun p hp hpn ↦ ?_⟩
      · obtain ⟨f, hf, hne⟩ := h p hp (hpm.trans (dvd_mul_right m n))
        refine ⟨f, hf, ?_⟩
        convert hne using 2
        ext i
        exact cast_zmod_crt_fst hcop hpm (x i)
      · obtain ⟨f, hf, hne⟩ := h p hp (hpn.trans (dvd_mul_left n m))
        refine ⟨f, hf, ?_⟩
        convert hne using 2
        ext i
        exact cast_zmod_crt_snd hcop hpn (x i)
    · rintro ⟨hm, hn⟩ p hp hpmn
      rcases hp.dvd_mul.mp hpmn with hpm | hpn
      · obtain ⟨f, hf, hne⟩ := hm p hp hpm
        refine ⟨f, hf, ?_⟩
        convert hne using 2
        ext i
        exact (cast_zmod_crt_fst hcop hpm (x i)).symm
      · obtain ⟨f, hf, hne⟩ := hn p hp hpn
        refine ⟨f, hf, ?_⟩
        convert hne using 2
        ext i
        exact (cast_zmod_crt_snd hcop hpn (x i)).symm
  refine Finset.card_bij
    (fun x _ ↦ (fun i ↦ (e (x i)).1, fun i ↦ (e (x i)).2))
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) ?_
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (hiff x).mp hx
  · ext i
    exact e.injective (Prod.ext (congr_fun (congr_arg Prod.fst h) i)
      (congr_fun (congr_arg Prod.snd h) i))
  · rintro ⟨y, z⟩ hyz
    refine ⟨fun i ↦ e.symm (y i, z i), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hyz ⊢
      rw [hiff]
      simpa only [e.apply_symm_apply] using hyz
    · ext i <;> simp [e.apply_symm_apply]

/-- Chinese Remainder Theorem multiplicativity of `PaperLib.MvPolynomial.sysStrongTotient`
for coprime moduli. -/
theorem sysStrongTotient_mul_of_coprime {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) {m n : ℕ} (hcop : m.Coprime n) :
    sysStrongTotient F (m * n) = sysStrongTotient F m * sysStrongTotient F n := by
  rw [sysStrongTotient_eq_sysWeakTotient_prod, sysStrongTotient_eq_sysWeakTotient_prod,
    sysStrongTotient_eq_sysWeakTotient_prod]
  exact sysWeakTotient_mul_of_coprime _ hcop

/-- `PaperLib.MvPolynomial.sysWeakTotientFun F` is a multiplicative arithmetic function. -/
@[arith_mult]
theorem isMultiplicative_sysWeakTotientFun {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) : (sysWeakTotientFun F).IsMultiplicative :=
  ⟨sysWeakTotient_one F, fun hcop ↦ sysWeakTotient_mul_of_coprime F hcop⟩

/-- `PaperLib.MvPolynomial.sysStrongTotientFun F` is a multiplicative arithmetic function. -/
@[arith_mult]
theorem isMultiplicative_sysStrongTotientFun {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) : (sysStrongTotientFun F).IsMultiplicative :=
  ⟨sysStrongTotient_one F, fun hcop ↦ sysStrongTotient_mul_of_coprime F hcop⟩

/-- Prime-power closed form for the weak polynomial totient: for prime $p$ and $r > 0$,
$\varphi_F(p^r) = p^{(r - 1) |\sigma|} (p^{|\sigma|} - N_F(p))$. -/
theorem sysWeakTotient_prime_pow {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    sysWeakTotient F (p ^ r) =
      p ^ ((r - 1) * Fintype.card σ) * (p ^ Fintype.card σ - sysZeroCount F p) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hdp : p ∣ p ^ r := dvd_pow_self p hr.ne'
  let Q : (σ → ZMod p) → Prop := fun y ↦
    ∃ f ∈ F, f.eval₂ (Int.castRingHom (ZMod p)) y ≠ 0
  have hweak :
      sysWeakTotient F (p ^ r) =
        ((Finset.univ : Finset (σ → ZMod (p ^ r))).filter fun x ↦
          Q (fun i ↦ ((x i).val : ZMod p))).card := by
    rw [sysWeakTotient_eq_card_zmod]
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    rw [coprime_finset_gcd_eval_iff]
    refine ⟨fun h ↦ h p hp hdp, fun ⟨f, hf, hne⟩ q hq hqpr ↦ ?_⟩
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpr)
    subst hqp
    exact ⟨f, hf, hne⟩
  rw [hweak, card_filter_mod_prime hp hr Q]
  congr 1
  have hcompl :
      ((Finset.univ : Finset (σ → ZMod p)).filter Q) =
        ((Finset.univ : Finset (σ → ZMod p)).filter fun y ↦
          ∀ f ∈ F, f.eval₂ (Int.castRingHom (ZMod p)) y = 0)ᶜ := by
    ext y
    simp only [Q, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and, not_forall,
      ne_eq, exists_prop]
  rw [hcompl, Finset.card_compl, Fintype.card_fun, ZMod.card, sysZeroCount_eq_card_zmod]

/-- Prime-power closed form for the strong polynomial totient: for prime $p$ and $r > 0$,
$\phi_F(p^r) = p^{(r - 1) |\sigma|} (p^{|\sigma|} - U_F(p))$. -/
theorem sysStrongTotient_prime_pow {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    sysStrongTotient F (p ^ r) =
      p ^ ((r - 1) * Fintype.card σ) * (p ^ Fintype.card σ - sysUnionRootCount F p) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hdp : p ∣ p ^ r := dvd_pow_self p hr.ne'
  let Q : (σ → ZMod p) → Prop := fun y ↦
    ∀ f ∈ F, f.eval₂ (Int.castRingHom (ZMod p)) y ≠ 0
  have hstrong :
      sysStrongTotient F (p ^ r) =
        @Finset.card (σ → ZMod (p ^ r))
          (@Finset.filter (σ → ZMod (p ^ r)) (fun x ↦ Q (fun i ↦ ((x i).val : ZMod p)))
            (Classical.decPred _) Finset.univ) := by
    rw [sysStrongTotient_eq_card_zmod]
    refine congrArg Finset.card ?_
    ext x
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall₂_congr fun f _ ↦ ?_
    rw [Nat.coprime_pow_right_iff hr, Nat.coprime_comm, hp.coprime_iff_not_dvd,
      ← eval₂_eq_zero_of_dvd_mod hdp f x]
  rw [hstrong, @card_filter_mod_prime _ _ (Classical.decEq σ) _ _ hp hr _ _ Q
    (Classical.decPred _)]
  congr 1
  have hcompl :
      (@Finset.filter (σ → ZMod p) Q (Classical.decPred _) Finset.univ) =
        ((Finset.univ : Finset (σ → ZMod p)).filter fun y ↦
          ∃ f ∈ F, f.eval₂ (Int.castRingHom (ZMod p)) y = 0)ᶜ := by
    ext y
    simp only [Q, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and, not_exists,
      not_and, ne_eq]
  rw [hcompl, Finset.card_compl, Fintype.card_fun, ZMod.card, sysUnionRootCount_eq_card_zmod]

private lemma primeFactors_pow_mul_clearing {σ : Type*} [Fintype σ]
    (n : ℕ) (hn : n ≠ 0) (G C : ℕ → ℕ)
    (hG : ∀ p ∈ n.primeFactors,
      G (p ^ n.factorization p) =
        p ^ ((n.factorization p - 1) * Fintype.card σ) * (p ^ Fintype.card σ - C p))
    (hGn : G n = n.factorization.prod fun p k ↦ G (p ^ k)) :
    G n * ∏ p ∈ n.primeFactors, p ^ Fintype.card σ =
      n ^ Fintype.card σ * ∏ p ∈ n.primeFactors, (p ^ Fintype.card σ - C p) := by
  rw [hGn, Nat.prod_factorization_eq_prod_primeFactors]
  have hprod_eq :
      ∏ p ∈ n.primeFactors, G (p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors,
          p ^ ((n.factorization p - 1) * Fintype.card σ) * (p ^ Fintype.card σ - C p) :=
    Finset.prod_congr rfl hG
  rw [hprod_eq, ← Finset.prod_mul_distrib]
  nth_rw 3 [Nat.prod_primeFactors_pow_factorization hn]
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hk : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hpow : p ^ ((n.factorization p - 1) * Fintype.card σ + Fintype.card σ) =
      p ^ (n.factorization p * Fintype.card σ) := by
    rw [← add_one_mul, Nat.sub_add_cancel hk]
  calc
    p ^ ((n.factorization p - 1) * Fintype.card σ) * (p ^ Fintype.card σ - C p) *
        p ^ Fintype.card σ
      = (p ^ ((n.factorization p - 1) * Fintype.card σ) * p ^ Fintype.card σ) *
          (p ^ Fintype.card σ - C p) := by ring
    _ = (p ^ n.factorization p) ^ Fintype.card σ * (p ^ Fintype.card σ - C p) := by
        rw [← pow_add, hpow, ← pow_mul]

/-- Integer clearing form of Euler's product for `PaperLib.MvPolynomial.sysWeakTotient` when
`[Nonempty σ]`:
$\varphi_F(n) \prod_{p \mid n} p^{|\sigma|} = n^{|\sigma|} \prod_{p \mid n}
(p^{|\sigma|} - N_F(p))$.
At $n = 0$ and empty $\sigma$ (`0 ^ 0 = 1`), the RHS is $1$ while the LHS is $0$, so
`[Nonempty σ]` (or `n ≠ 0`) is required. -/
theorem sysWeakTotient_mul_prod_primeFactors {σ : Type*} [Fintype σ] [Nonempty σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) (n : ℕ) :
    sysWeakTotient F n * ∏ p ∈ n.primeFactors, p ^ Fintype.card σ =
      n ^ Fintype.card σ * ∏ p ∈ n.primeFactors, (p ^ Fintype.card σ - sysZeroCount F p) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zero_pow Fintype.card_ne_zero]
  · refine primeFactors_pow_mul_clearing n hn (sysWeakTotient F) (sysZeroCount F)
      (fun p hp ↦ ?_) ?_
    · have hk : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      exact sysWeakTotient_prime_pow F (Nat.prime_of_mem_primeFactors hp) hk
    · rw [← sysWeakTotientFun_apply,
        (isMultiplicative_sysWeakTotientFun F).multiplicative_factorization _ hn]
      rfl

/-- Integer clearing form of Euler's product for `PaperLib.MvPolynomial.sysStrongTotient` when
`[Nonempty σ]`:
$\phi_F(n) \prod_{p \mid n} p^{|\sigma|} = n^{|\sigma|} \prod_{p \mid n}
(p^{|\sigma|} - U_F(p))$. -/
theorem sysStrongTotient_mul_prod_primeFactors {σ : Type*} [Fintype σ] [Nonempty σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) (n : ℕ) :
    sysStrongTotient F n * ∏ p ∈ n.primeFactors, p ^ Fintype.card σ =
      n ^ Fintype.card σ *
        ∏ p ∈ n.primeFactors, (p ^ Fintype.card σ - sysUnionRootCount F p) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zero_pow Fintype.card_ne_zero]
  · refine primeFactors_pow_mul_clearing n hn (sysStrongTotient F) (sysUnionRootCount F)
      (fun p hp ↦ ?_) ?_
    · have hk : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      exact sysStrongTotient_prime_pow F (Nat.prime_of_mem_primeFactors hp) hk
    · rw [← sysStrongTotientFun_apply,
        (isMultiplicative_sysStrongTotientFun F).multiplicative_factorization _ hn]
      rfl

private lemma cast_euler_product_of_clearing {σ R : Type*} [Fintype σ] [Field R] [CharZero R]
    (n : ℕ) (G C : ℕ → ℕ)
    (hC : ∀ p ∈ n.primeFactors, C p ≤ p ^ Fintype.card σ)
    (hclear :
      G n * ∏ p ∈ n.primeFactors, p ^ Fintype.card σ =
        n ^ Fintype.card σ * ∏ p ∈ n.primeFactors, (p ^ Fintype.card σ - C p)) :
    (G n : R) =
      (n : R) ^ Fintype.card σ *
        ∏ p ∈ n.primeFactors, (1 - (C p : R) / (p : R) ^ Fintype.card σ) := by
  have hprod_ne : (∏ p ∈ n.primeFactors, (p : R) ^ Fintype.card σ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hcast := congrArg (Nat.cast : ℕ → R) hclear
  push_cast at hcast
  have hp_cast :
      (∏ p ∈ n.primeFactors, ((p ^ Fintype.card σ - C p : ℕ) : R)) =
        ∏ p ∈ n.primeFactors, ((p : R) ^ Fintype.card σ - (C p : R)) :=
    Finset.prod_congr rfl fun p hp ↦ by
      rw [Nat.cast_sub (hC p hp), Nat.cast_pow]
  rw [hp_cast] at hcast
  have hdiv := eq_div_of_mul_eq hprod_ne hcast
  rw [hdiv, mul_div_assoc]
  congr 1
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_ne : (p : R) ^ Fintype.card σ ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [sub_div, div_self hp_ne]

/-- **Euler product formula for `PaperLib.MvPolynomial.sysWeakTotient`** (Csizmázia–Tóth, 2025,
Theorem 2.1): over any characteristic-zero field $R$ and for `[Nonempty σ]`,
$\varphi_F(n) = n^{|\sigma|} \prod_{p \mid n} (1 - N_F(p) / p^{|\sigma|})$.
When $n = 0$ and $\sigma$ is empty, $0^0 = 1$ makes the RHS $1$ while $\varphi_F(0) = 0$. -/
theorem cast_sysWeakTotient_eq_mul_prod {σ R : Type*} [Fintype σ] [Nonempty σ]
    [Field R] [CharZero R] (F : Finset (_root_.MvPolynomial σ ℤ)) (n : ℕ) :
    (sysWeakTotient F n : R) =
      (n : R) ^ Fintype.card σ *
        ∏ p ∈ n.primeFactors, (1 - (sysZeroCount F p : R) / (p : R) ^ Fintype.card σ) := by
  rcases eq_or_ne n 0 with rfl | _
  · simp [zero_pow Fintype.card_ne_zero]
  · exact cast_euler_product_of_clearing n (sysWeakTotient F) (sysZeroCount F)
      (fun p _ ↦ sysZeroCount_le F p) (sysWeakTotient_mul_prod_primeFactors F n)

/-- **Euler product formula for `PaperLib.MvPolynomial.sysStrongTotient`**: over any
characteristic-zero field $R$ and for `[Nonempty σ]`,
$\phi_F(n) = n^{|\sigma|} \prod_{p \mid n} (1 - U_F(p) / p^{|\sigma|})$. -/
theorem cast_sysStrongTotient_eq_mul_prod {σ R : Type*} [Fintype σ] [Nonempty σ]
    [Field R] [CharZero R] (F : Finset (_root_.MvPolynomial σ ℤ)) (n : ℕ) :
    (sysStrongTotient F n : R) =
      (n : R) ^ Fintype.card σ *
        ∏ p ∈ n.primeFactors, (1 - (sysUnionRootCount F p : R) / (p : R) ^ Fintype.card σ) := by
  rcases eq_or_ne n 0 with rfl | _
  · simp [zero_pow Fintype.card_ne_zero]
  · exact cast_euler_product_of_clearing n (sysStrongTotient F) (sysUnionRootCount F)
      (fun p _ ↦ sysUnionRootCount_le F p) (sysStrongTotient_mul_prod_primeFactors F n)

/-! ### Inclusion–Exclusion Identities -/

/-- **Inclusion–exclusion for modular root unions**: for any modulus $r \ge 1$ (`[NeZero r]`),
$U_F(r) = \sum_{\emptyset \ne G \subseteq F} (-1)^{|G| + 1} N_G(r)$ in $\mathbb{Z}$. -/
theorem sysUnionRootCount_eq_sum_sysZeroCount {σ : Type*} [Fintype σ]
    (F : Finset (_root_.MvPolynomial σ ℤ)) {r : ℕ} [NeZero r] :
    (sysUnionRootCount F r : ℤ) =
      ∑ G ∈ F.powerset with G.Nonempty, (-1 : ℤ) ^ (G.card + 1) * (sysZeroCount G r : ℤ) := by
  classical
  let A (f : _root_.MvPolynomial σ ℤ) : Finset (σ → ZMod r) :=
    (Finset.univ : Finset (σ → ZMod r)).filter fun x ↦
      f.eval₂ (Int.castRingHom (ZMod r)) x = 0
  have hunion : F.biUnion A =
      (Finset.univ : Finset (σ → ZMod r)).filter fun x ↦
        ∃ f ∈ F, f.eval₂ (Int.castRingHom (ZMod r)) x = 0 := by
    ext x
    simp [A]
  have hie := Finset.inclusion_exclusion_card_biUnion F A
  rw [hunion, ← sysUnionRootCount_eq_card_zmod] at hie
  rw [hie, ← Finset.sum_attach (F.powerset.filter Finset.Nonempty)
    (fun G ↦ (-1 : ℤ) ^ (G.card + 1) * (sysZeroCount G r : ℤ))]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  have hGne : G.val.Nonempty := (Finset.mem_filter.mp G.property).2
  have hinf : G.val.inf' hGne A =
      (Finset.univ : Finset (σ → ZMod r)).filter fun x ↦
        ∀ f ∈ G.val, f.eval₂ (Int.castRingHom (ZMod r)) x = 0 := by
    ext x
    simp [A]
  rw [hinf, ← sysZeroCount_eq_card_zmod]

private lemma sum_powerset_nonempty_neg_one_pow {α : Type*} {F : Finset α}
    (hF : F.Nonempty) :
    ∑ G ∈ F.powerset with G.Nonempty, (-1 : ℤ) ^ (G.card + 1) = 1 := by
  classical
  have hsplit :
      ∑ G ∈ F.powerset, (-1 : ℤ) ^ G.card =
        (-1 : ℤ) ^ (∅ : Finset α).card +
          ∑ G ∈ F.powerset with G.Nonempty, (-1 : ℤ) ^ G.card := by
    rw [← Finset.add_sum_erase F.powerset (fun G ↦ (-1 : ℤ) ^ G.card)
      (Finset.empty_mem_powerset F)]
    congr 1
    refine Finset.sum_congr (Finset.ext fun G ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter,
      Finset.ne_empty_iff_nonempty, and_comm]
  have hsum0 := Finset.sum_powerset_neg_one_pow_card_of_nonempty hF
  rw [hsum0, Finset.card_empty, pow_zero] at hsplit
  have hneg :
      ∑ G ∈ F.powerset with G.Nonempty, (-1 : ℤ) ^ (G.card + 1) =
        -(∑ G ∈ F.powerset with G.Nonempty, (-1 : ℤ) ^ G.card) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [pow_add, pow_one, mul_neg_one]
  linarith

/-- **Prime-power inclusion–exclusion for strong totients**: for a nonempty system
$F \ne \emptyset$, prime $p$, and exponent $r > 0$,
$\phi_F(p^r) = \sum_{\emptyset \ne G \subseteq F} (-1)^{|G| + 1} \varphi_G(p^r)$ in $\mathbb{Z}$.
At $F = \emptyset$, the LHS is $p^{r |\sigma|}$ whereas the RHS is $0$. -/
theorem sysStrongTotient_prime_pow_eq_sum_sysWeakTotient {σ : Type*} [Fintype σ]
    {F : Finset (_root_.MvPolynomial σ ℤ)} (hF : F.Nonempty) {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    (sysStrongTotient F (p ^ r) : ℤ) =
      ∑ G ∈ F.powerset with G.Nonempty,
        (-1 : ℤ) ^ (G.card + 1) * (sysWeakTotient G (p ^ r) : ℤ) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hstrong : (sysStrongTotient F (p ^ r) : ℤ) =
      (p : ℤ) ^ ((r - 1) * Fintype.card σ) *
        ((p : ℤ) ^ Fintype.card σ - (sysUnionRootCount F p : ℤ)) := by
    rw [sysStrongTotient_prime_pow F hp hr, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (sysUnionRootCount_le F p), Nat.cast_pow]
  have hweak (G : Finset (_root_.MvPolynomial σ ℤ)) :
      (sysWeakTotient G (p ^ r) : ℤ) =
        (p : ℤ) ^ ((r - 1) * Fintype.card σ) *
          ((p : ℤ) ^ Fintype.card σ - (sysZeroCount G p : ℤ)) := by
    rw [sysWeakTotient_prime_pow G hp hr, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (sysZeroCount_le G p), Nat.cast_pow]
  have hcoeff := sum_powerset_nonempty_neg_one_pow hF
  calc
    (sysStrongTotient F (p ^ r) : ℤ)
      = (p : ℤ) ^ ((r - 1) * Fintype.card σ) *
          ((p : ℤ) ^ Fintype.card σ -
            ∑ G ∈ F.powerset with G.Nonempty,
              (-1 : ℤ) ^ (G.card + 1) * (sysZeroCount G p : ℤ)) := by
          rw [hstrong, sysUnionRootCount_eq_sum_sysZeroCount]
    _ = (p : ℤ) ^ ((r - 1) * Fintype.card σ) *
          ∑ G ∈ F.powerset with G.Nonempty,
            (-1 : ℤ) ^ (G.card + 1) * ((p : ℤ) ^ Fintype.card σ - (sysZeroCount G p : ℤ)) := by
          congr 1
          calc
            (p : ℤ) ^ Fintype.card σ -
                ∑ G ∈ F.powerset with G.Nonempty,
                  (-1 : ℤ) ^ (G.card + 1) * (sysZeroCount G p : ℤ)
              = (∑ G ∈ F.powerset with G.Nonempty, (-1 : ℤ) ^ (G.card + 1)) *
                  (p : ℤ) ^ Fintype.card σ -
                  ∑ G ∈ F.powerset with G.Nonempty,
                    (-1 : ℤ) ^ (G.card + 1) * (sysZeroCount G p : ℤ) := by
                  rw [hcoeff, one_mul]
            _ = ∑ G ∈ F.powerset with G.Nonempty,
                  (-1 : ℤ) ^ (G.card + 1) *
                    ((p : ℤ) ^ Fintype.card σ - (sysZeroCount G p : ℤ)) := by
                  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun G _ ↦ by ring
    _ = ∑ G ∈ F.powerset with G.Nonempty,
          (-1 : ℤ) ^ (G.card + 1) * (sysWeakTotient G (p ^ r) : ℤ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun G _ ↦ ?_
          rw [hweak G]
          ring

/-- **Prime-power inclusion–exclusion duality for weak totients**: for a nonempty system
$F \ne \emptyset$, prime $p$, and exponent $r > 0$,
$\varphi_F(p^r) = \sum_{\emptyset \ne G \subseteq F} (-1)^{|G| + 1} \phi_G(p^r)$ in $\mathbb{Z}$. -/
theorem sysWeakTotient_prime_pow_eq_sum_sysStrongTotient {σ : Type*} [Fintype σ]
    {F : Finset (_root_.MvPolynomial σ ℤ)} (hF : F.Nonempty) {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    (sysWeakTotient F (p ^ r) : ℤ) =
      ∑ G ∈ F.powerset with G.Nonempty,
        (-1 : ℤ) ^ (G.card + 1) * (sysStrongTotient G (p ^ r) : ℤ) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hweak : (sysWeakTotient F (p ^ r) : ℤ) =
      (p : ℤ) ^ ((r - 1) * Fintype.card σ) *
        ((p : ℤ) ^ Fintype.card σ - (sysZeroCount F p : ℤ)) := by
    rw [sysWeakTotient_prime_pow F hp hr, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (sysZeroCount_le F p), Nat.cast_pow]
  have hstrong (G : Finset (_root_.MvPolynomial σ ℤ)) :
      (sysStrongTotient G (p ^ r) : ℤ) =
        (p : ℤ) ^ ((r - 1) * Fintype.card σ) *
          ((p : ℤ) ^ Fintype.card σ - (sysUnionRootCount G p : ℤ)) := by
    rw [sysStrongTotient_prime_pow G hp hr, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (sysUnionRootCount_le G p), Nat.cast_pow]
  have hcoeff := sum_powerset_nonempty_neg_one_pow hF
  have hdual :
      (sysZeroCount F p : ℤ) =
        ∑ G ∈ F.powerset with G.Nonempty,
          (-1 : ℤ) ^ (G.card + 1) * (sysUnionRootCount G p : ℤ) := by
    let B (f : _root_.MvPolynomial σ ℤ) : Finset (σ → ZMod p) :=
      ((Finset.univ : Finset (σ → ZMod p)).filter fun x ↦
        f.eval₂ (Int.castRingHom (ZMod p)) x = 0)ᶜ
    have hcomp_union :
        F.biUnion B =
          ((Finset.univ : Finset (σ → ZMod p)).filter fun x ↦
            ∀ f ∈ F, f.eval₂ (Int.castRingHom (ZMod p)) x = 0)ᶜ := by
      ext x
      simp [B]
    have hcomp_inf (G : Finset (_root_.MvPolynomial σ ℤ)) (hG : G.Nonempty) :
        G.inf' hG B =
          ((Finset.univ : Finset (σ → ZMod p)).filter fun x ↦
            ∃ f ∈ G, f.eval₂ (Int.castRingHom (ZMod p)) x = 0)ᶜ := by
      ext x
      simp [B]
    have hie := Finset.inclusion_exclusion_card_biUnion F B
    rw [hcomp_union, Finset.card_compl, Fintype.card_fun, ZMod.card,
      ← sysZeroCount_eq_card_zmod, Nat.cast_sub (sysZeroCount_le F p), Nat.cast_pow] at hie
    have hsum_ie :
        ((p : ℤ) ^ Fintype.card σ - (sysZeroCount F p : ℤ)) =
          ∑ G ∈ F.powerset with G.Nonempty,
            (-1 : ℤ) ^ (G.card + 1) *
              ((p : ℤ) ^ Fintype.card σ - (sysUnionRootCount G p : ℤ)) := by
      rw [hie, ← Finset.sum_attach (F.powerset.filter Finset.Nonempty)
        (fun G ↦ (-1 : ℤ) ^ (G.card + 1) *
          ((p : ℤ) ^ Fintype.card σ - (sysUnionRootCount G p : ℤ)))]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      have hGne : G.val.Nonempty := (Finset.mem_filter.mp G.property).2
      rw [hcomp_inf G.val hGne, Finset.card_compl, Fintype.card_fun, ZMod.card,
        ← sysUnionRootCount_eq_card_zmod, Nat.cast_sub (sysUnionRootCount_le G.val p),
        Nat.cast_pow]
    have hsplit_sum :
        ∑ G ∈ F.powerset with G.Nonempty,
          (-1 : ℤ) ^ (G.card + 1) *
            ((p : ℤ) ^ Fintype.card σ - (sysUnionRootCount G p : ℤ)) =
        (∑ G ∈ F.powerset with G.Nonempty, (-1 : ℤ) ^ (G.card + 1)) *
            (p : ℤ) ^ Fintype.card σ -
          ∑ G ∈ F.powerset with G.Nonempty,
            (-1 : ℤ) ^ (G.card + 1) * (sysUnionRootCount G p : ℤ) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun G _ ↦ by ring
    rw [hsplit_sum, hcoeff, one_mul] at hsum_ie
    linarith
  calc
    (sysWeakTotient F (p ^ r) : ℤ)
      = (p : ℤ) ^ ((r - 1) * Fintype.card σ) *
          ((p : ℤ) ^ Fintype.card σ -
            ∑ G ∈ F.powerset with G.Nonempty,
              (-1 : ℤ) ^ (G.card + 1) * (sysUnionRootCount G p : ℤ)) := by
          rw [hweak, hdual]
    _ = (p : ℤ) ^ ((r - 1) * Fintype.card σ) *
          ∑ G ∈ F.powerset with G.Nonempty,
            (-1 : ℤ) ^ (G.card + 1) * ((p : ℤ) ^ Fintype.card σ - (sysUnionRootCount G p : ℤ)) := by
          congr 1
          calc
            (p : ℤ) ^ Fintype.card σ -
                ∑ G ∈ F.powerset with G.Nonempty,
                  (-1 : ℤ) ^ (G.card + 1) * (sysUnionRootCount G p : ℤ)
              = (∑ G ∈ F.powerset with G.Nonempty, (-1 : ℤ) ^ (G.card + 1)) *
                  (p : ℤ) ^ Fintype.card σ -
                  ∑ G ∈ F.powerset with G.Nonempty,
                    (-1 : ℤ) ^ (G.card + 1) * (sysUnionRootCount G p : ℤ) := by
                  rw [hcoeff, one_mul]
            _ = ∑ G ∈ F.powerset with G.Nonempty,
                  (-1 : ℤ) ^ (G.card + 1) *
                    ((p : ℤ) ^ Fintype.card σ - (sysUnionRootCount G p : ℤ)) := by
                  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun G _ ↦ by ring
    _ = ∑ G ∈ F.powerset with G.Nonempty,
          (-1 : ℤ) ^ (G.card + 1) * (sysStrongTotient G (p ^ r) : ℤ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun G _ ↦ ?_
          rw [hstrong G]
          ring

/-! ### Concrete Witnesses and Sharpness Examples -/

/-- Classical Euler totient specialization: for a single variable (`Unit`) and $F = \{X(())\}$,
`sysWeakTotient {X ()} n = Nat.totient n`. -/
theorem sysWeakTotient_singleton_X (n : ℕ) :
    sysWeakTotient ({X ()} : Finset (_root_.MvPolynomial Unit ℤ)) n = n.totient := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · classical
    have : NeZero n := ⟨hn⟩
    rw [sysWeakTotient_eq_card_zmod, ← ZMod.card_units_eq_totient, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (u : (ZMod n)ˣ) _ _ ↦ (u : ZMod n))
      (fun u _ ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_) (fun x hx ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.gcd_singleton,
        normalize_eq, eval₂_X, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact u.isUnit
    · exact Units.ext (congr_fun h ())
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.gcd_singleton,
        normalize_eq, eval₂_X, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val] at hx
      exact ⟨hx.unit, Finset.mem_univ _, funext fun _ ↦ rfl⟩

/-- Strong Euler totient specialization: for a single variable (`Unit`) and $F = \{X(())\}$,
`sysStrongTotient {X ()} n = Nat.totient n`. -/
theorem sysStrongTotient_singleton_X (n : ℕ) :
    sysStrongTotient ({X ()} : Finset (_root_.MvPolynomial Unit ℤ)) n = n.totient := by
  rw [sysStrongTotient_eq_sysWeakTotient_prod, Finset.prod_singleton, sysWeakTotient_singleton_X]

private lemma powerset_nonempty_pair_X0_X1 :
    (({X (0 : Fin 2), X 1} : Finset (_root_.MvPolynomial (Fin 2) ℤ)).powerset.filter
      Finset.Nonempty) =
      {{X (0 : Fin 2)}, {X 1}, {X (0 : Fin 2), X 1}} := by
  classical
  ext G
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hG, hneG⟩
    by_cases h0 : X (0 : Fin 2) ∈ G <;> by_cases h1 : X (1 : Fin 2) ∈ G
    · right; right; ext f; constructor
      · intro hf; exact hG hf
      · intro hf; rcases Finset.mem_insert.mp hf with rfl | hf
        · exact h0
        · rw [Finset.mem_singleton.mp hf]; exact h1
    · left; ext f; constructor
      · intro hf
        rcases Finset.mem_insert.mp (hG hf) with rfl | hf1
        · exact Finset.mem_singleton_self _
        · exact False.elim (h1 (Finset.mem_singleton.mp hf1 ▸ hf))
      · intro hf; rw [Finset.mem_singleton.mp hf]; exact h0
    · right; left; ext f; constructor
      · intro hf
        rcases Finset.mem_insert.mp (hG hf) with rfl | hf1
        · exact False.elim (h0 hf)
        · exact hf1
      · intro hf; rw [Finset.mem_singleton.mp hf]; exact h1
    · exfalso
      obtain ⟨f, hf⟩ := hneG
      rcases Finset.mem_insert.mp (hG hf) with rfl | hf1
      · exact h0 hf
      · exact h1 (Finset.mem_singleton.mp hf1 ▸ hf)
  · rintro (rfl | rfl | rfl)
    · exact ⟨by simp, Finset.singleton_nonempty _⟩
    · exact ⟨by simp, Finset.singleton_nonempty _⟩
    · exact ⟨Finset.Subset.rfl, Finset.insert_nonempty _ _⟩

private lemma sysZeroCount_X_coord_prime {p : ℕ} (hp : p.Prime) (j : Fin 2) :
    sysZeroCount ({X j} : Finset (_root_.MvPolynomial (Fin 2) ℤ)) p = p := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [sysZeroCount_eq_card_zmod]
  trans (Finset.univ : Finset (ZMod p)).card
  · let k : Fin 2 := if j = 0 then 1 else 0
    have hkj : k ≠ j := by fin_cases j <;> simp [k]
    refine Finset.card_bij (fun x _ ↦ x k) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun z _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, forall_eq,
        eval₂_X] at hx₁ hx₂
      ext i
      fin_cases i <;> fin_cases j <;> simp_all [k]
    · refine ⟨fun i ↦ if i = j then 0 else z, ?_, ?_⟩
      · simp [eval₂_X]
      · simp [hkj]
  · rw [Finset.card_univ, ZMod.card p]

private lemma sysZeroCount_X0_X1_prime {p : ℕ} (hp : p.Prime) :
    sysZeroCount ({X (0 : Fin 2), X 1} : Finset (_root_.MvPolynomial (Fin 2) ℤ)) p = 1 := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [sysZeroCount_eq_card_zmod]
  trans ({fun _ : Fin 2 ↦ (0 : ZMod p)} : Finset (Fin 2 → ZMod p)).card
  · refine congrArg Finset.card ?_
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, eval₂_X, funext_iff, Fin.forall_fin_two]
  · exact Finset.card_singleton _

private lemma sysUnionRootCount_X0_X1_prime {p : ℕ} (hp : p.Prime) :
    sysUnionRootCount ({X (0 : Fin 2), X 1} : Finset (_root_.MvPolynomial (Fin 2) ℤ)) p =
      2 * p - 1 := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard := sysUnionRootCount_eq_sum_sysZeroCount
    ({X (0 : Fin 2), X 1} : Finset (_root_.MvPolynomial (Fin 2) ℤ)) (r := p)
  have hne : (X (0 : Fin 2) : _root_.MvPolynomial (Fin 2) ℤ) ≠ X 1 := by
    intro heq
    have hv := congrArg (_root_.MvPolynomial.eval ![0, 1]) heq
    simp at hv
  have hnot1 : ({X (0 : Fin 2)} : Finset (_root_.MvPolynomial (Fin 2) ℤ)) ∉
      ({{X 1}, {X (0 : Fin 2), X 1}} : Finset (Finset (_root_.MvPolynomial (Fin 2) ℤ))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · have h01 : X (0 : Fin 2) ∈ ({X (1 : Fin 2)} : Finset (_root_.MvPolynomial (Fin 2) ℤ)) :=
        h ▸ Finset.mem_singleton_self _
      exact hne (Finset.mem_singleton.mp h01)
    · have h10 : X (1 : Fin 2) ∈ ({X (0 : Fin 2)} : Finset (_root_.MvPolynomial (Fin 2) ℤ)) :=
        h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact hne (Finset.mem_singleton.mp h10).symm
  have hnot2 : ({X (1 : Fin 2)} : Finset (_root_.MvPolynomial (Fin 2) ℤ)) ≠
      {X (0 : Fin 2), X 1} := by
    intro heq
    have h01 : X (0 : Fin 2) ∈ ({X (1 : Fin 2)} : Finset (_root_.MvPolynomial (Fin 2) ℤ)) :=
      heq ▸ Finset.mem_insert_self _ _
    exact hne (Finset.mem_singleton.mp h01)
  rw [powerset_nonempty_pair_X0_X1, Finset.sum_insert hnot1, Finset.sum_pair hnot2] at hcard
  simp only [Finset.card_singleton, Finset.card_pair hne] at hcard
  rw [sysZeroCount_X_coord_prime hp 0, sysZeroCount_X_coord_prime hp 1,
    sysZeroCount_X0_X1_prime hp] at hcard
  have hp2 : 2 ≤ p := hp.two_le
  omega

/-- Concrete bivariate strong totient witness at $n = 15$ for
$F = \{X_0, X_1\} \subseteq \mathbb{Z}[X_0, X_1]$:
$\phi_{\{X_0, X_1\}}(15) = \varphi(15)^2 = 64$. -/
theorem sysStrongTotient_bivariate_fifteen :
    sysStrongTotient ({X (0 : Fin 2), X 1} : Finset (_root_.MvPolynomial (Fin 2) ℤ)) 15 = 64 := by
  have h15 : (15 : ℕ) = 3 * 5 := by norm_num
  have hcop : Nat.Coprime 3 5 := by decide
  rw [h15, sysStrongTotient_mul_of_coprime _ hcop]
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hpow3 :
      sysStrongTotient ({X (0 : Fin 2), X 1} : Finset (_root_.MvPolynomial (Fin 2) ℤ)) 3 = 4 := by
    have h := sysStrongTotient_prime_pow ({X (0 : Fin 2),
      X 1} : Finset (_root_.MvPolynomial (Fin 2) ℤ))
      hp3 (r := 1) one_pos
    simp only [pow_one, Fintype.card_fin] at h
    rw [sysUnionRootCount_X0_X1_prime hp3] at h
    norm_num at h
    exact h
  have hpow5 :
      sysStrongTotient ({X (0 : Fin 2), X 1} : Finset (_root_.MvPolynomial (Fin 2) ℤ)) 5 = 16 := by
    have h := sysStrongTotient_prime_pow ({X (0 : Fin 2),
      X 1} : Finset (_root_.MvPolynomial (Fin 2) ℤ))
      hp5 (r := 1) one_pos
    simp only [pow_one, Fintype.card_fin] at h
    rw [sysUnionRootCount_X0_X1_prime hp5] at h
    norm_num at h
    exact h
  rw [hpow3, hpow5]

/-- Concrete bivariate weak totient witness at $n = 15$ for
$F = \{X_0, X_1\} \subseteq \mathbb{Z}[X_0, X_1]$:
$\varphi_{\{X_0, X_1\}}(15) = (3^2 - 1)(5^2 - 1) = 192$ (Jordan's $J_2(15)$). -/
theorem sysWeakTotient_bivariate_fifteen :
    sysWeakTotient ({X (0 : Fin 2), X 1} : Finset (_root_.MvPolynomial (Fin 2) ℤ)) 15 = 192 := by
  have h15 : (15 : ℕ) = 3 * 5 := by norm_num
  have hcop : Nat.Coprime 3 5 := by decide
  rw [h15, sysWeakTotient_mul_of_coprime _ hcop]
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hpow3 :
      sysWeakTotient ({X (0 : Fin 2), X 1} : Finset (_root_.MvPolynomial (Fin 2) ℤ)) 3 = 8 := by
    have h := sysWeakTotient_prime_pow ({X (0 : Fin 2),
      X 1} : Finset (_root_.MvPolynomial (Fin 2) ℤ))
      hp3 (r := 1) one_pos
    simp only [pow_one, Fintype.card_fin] at h
    rw [sysZeroCount_X0_X1_prime hp3] at h
    norm_num at h
    exact h
  have hpow5 :
      sysWeakTotient ({X (0 : Fin 2), X 1} : Finset (_root_.MvPolynomial (Fin 2) ℤ)) 5 = 24 := by
    have h := sysWeakTotient_prime_pow ({X (0 : Fin 2),
      X 1} : Finset (_root_.MvPolynomial (Fin 2) ℤ))
      hp5 (r := 1) one_pos
    simp only [pow_one, Fintype.card_fin] at h
    rw [sysZeroCount_X0_X1_prime hp5] at h
    norm_num at h
    exact h
  rw [hpow3, hpow5]

/-- Sharpness witness for `F.Nonempty` in inclusion–exclusion and inequality bounds: at
$F = \emptyset$, $\sigma = \mathrm{Unit}$, and prime $p = 2$,
`sysStrongTotient ∅ 2 = 2 ≠ 0 = sysWeakTotient ∅ 2` and the empty alternating sum is $0$. -/
theorem sysStrongTotient_empty_prime_ne_sum_weak :
    sysStrongTotient (∅ : Finset (_root_.MvPolynomial Unit ℤ)) 2 = 2 ∧
      sysWeakTotient (∅ : Finset (_root_.MvPolynomial Unit ℤ)) 2 = 0 ∧
      ∑ G ∈ (∅ : Finset (_root_.MvPolynomial Unit ℤ)).powerset with G.Nonempty,
        (-1 : ℤ) ^ (G.card + 1) * (sysWeakTotient G 2 : ℤ) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using sysStrongTotient_empty (σ := Unit) (n := 2) (by decide)
  · simp [sysWeakTotient_empty]
  · simp only [Finset.powerset_empty]
    decide

end PaperLib.MvPolynomial
