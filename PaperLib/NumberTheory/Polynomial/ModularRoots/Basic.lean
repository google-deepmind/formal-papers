module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Data.ZMod.Count

/-!
# Modular Root Counting for Univariate and Multivariate Integral Polynomials

This module develops foundational congruence root counting infrastructure modulo $r \in \mathbb{N}$
for univariate polynomials $f \in \mathbb{Z}[X]$ and pairs of multivariate polynomials
$f, g \in \mathbb{Z}[X_i]_{i \in \sigma}$ (`PaperLib.Polynomial.modRootCount`,
`PaperLib.Polynomial.modRootFiberCount`, and `PaperLib.MvPolynomial.commonModRootCount`), guarded
at $0$.

## Main declarations

- `PaperLib.Polynomial.modRootCount`, `PaperLib.Polynomial.modRootCount_def`,
  `PaperLib.Polynomial.modRootCount_zero`, `PaperLib.Polynomial.modRootCount_one`,
  `PaperLib.Polynomial.modRootCount_eq_card_zmod`,
  `PaperLib.Polynomial.modRootCount_eq_card_range`, `PaperLib.Polynomial.modRootCount_le`:
  modular root count $\#\{x \in \mathbb{Z}/r\mathbb{Z} : f(x) \equiv 0 \pmod r\}$ (with value
  $0$ at $r = 0$), finite-range description, and trivial upper bound.
- `PaperLib.Polynomial.modRootCount_mul_of_coprime`,
  `PaperLib.Polynomial.modRootCount_prod_primeFactors_pow`: Chinese Remainder Theorem
  multiplicativity and prime-power factorization of `PaperLib.Polynomial.modRootCount`.
- `PaperLib.Polynomial.modRootCount_comp_X_add_C`, `PaperLib.Polynomial.modRootCount_taylor`:
  translation invariance of modular root counts under $X \mapsto X + c$ and Taylor shift.
- `PaperLib.Polynomial.map_intCastRingHom_zmod_ne_zero_iff`,
  `PaperLib.Polynomial.map_intCastRingHom_zmod_ne_zero_of_monic`,
  `PaperLib.Polynomial.modRootCount_prime_le_of_degree_le`: nonvanishing of $f \bmod r$ and
  Lagrange's degree bound modulo primes.
- `PaperLib.Polynomial.modRootFiberCount`, `PaperLib.Polynomial.modRootFiberCount_def`,
  `PaperLib.Polynomial.modRootFiberCount_zero_left`,
  `PaperLib.Polynomial.modRootFiberCount_eq_card_zmod`,
  `PaperLib.Polynomial.modRootFiberCount_eq_card_castHom`,
  `PaperLib.Polynomial.modRootFiberCount_congr`, `PaperLib.Polynomial.modRootFiberCount_le`,
  `PaperLib.Polynomial.modRootCount_prime_pow_eq_sum_modRootFiberCount`,
  `PaperLib.Polynomial.modRootCount_prime_pow_eq_sum_range_modRootFiberCount`: prime-power fiber
  root count $|\mathcal{F}_{e,k}(f; x_0)|$ above $x_0 \bmod p^k$ (guarded to $0$ at $p = 0$),
  compatibility with `ZMod.castHom`, fiber upper bound $p^{e-k}$, and fiberwise decomposition of
  `PaperLib.Polynomial.modRootCount f (p ^ e)`.
- `PaperLib.Polynomial.modRootFiberCount_eq_pow_of_le`,
  `PaperLib.Polynomial.modRootFiberCount_le_modRootCount_of_le`,
  `PaperLib.Polynomial.modRootFiberCount_eq_modRootCount`: specialization of
  `PaperLib.Polynomial.modRootFiberCount` under $f(x_0 + p^k X) = p^m h(X)$ across the regimes
  $e \le m$, $m \le k$, and $m = k$.
- `PaperLib.Polynomial.modRootCount_prime_pow_dvd_le`,
  `PaperLib.Polynomial.modRootCount_prime_pow_le_mul_prime`,
  `PaperLib.Polynomial.modRootCount_eq_one_of_monic_degree_one`: divisor fiber bounds for
  prime-power moduli and exact root count for monic degree-one polynomials.
- `PaperLib.Polynomial.modRootCount_X_sq_sub_one_eight`,
  `PaperLib.Polynomial.modRootCount_X_sq_add_one_three`,
  `PaperLib.Polynomial.modRootCount_X_sq_sub_one_fifteen`,
  `PaperLib.Polynomial.modRootFiberCount_X_sq_sub_one_two_one_two`,
  `PaperLib.Polynomial.modRootFiberCount_X_sq_sub_one_three_one_two`: concrete univariate
  root-count and prime-power fiber witnesses.
- `PaperLib.MvPolynomial.commonModRootCount`, `PaperLib.MvPolynomial.commonModRootCount_def`,
  `PaperLib.MvPolynomial.commonModRootCount_zero`, `PaperLib.MvPolynomial.commonModRootCount_one`,
  `PaperLib.MvPolynomial.commonModRootCount_eq_card_zmod`,
  `PaperLib.MvPolynomial.commonModRootCount_le`: common modular root count for pairs in
  $\mathbb{Z}[X_i]_{i \in \sigma}$ and trivial bound.
- `PaperLib.MvPolynomial.commonModRootCount_mul_of_coprime`,
  `PaperLib.MvPolynomial.commonModRootCount_prod_primeFactors_pow`,
  `PaperLib.MvPolynomial.commonModRootCount_bind₁_add_C`,
  `PaperLib.MvPolynomial.commonModRootCount_fin_two_bind₁_add_C`,
  `PaperLib.MvPolynomial.commonModRootCount_rename_swap`,
  `PaperLib.MvPolynomial.commonModRootCount_fin_two_le_sum_modRootCount`,
  `PaperLib.MvPolynomial.commonModRootCount_X_sq_sub_one_three`: CRT multiplicativity, prime-power
  decomposition, multivariate and bivariate translation invariance, variable swap invariance,
  fibered sum bound in two variables, and a concrete bivariate witness.

## References

- Kenneth Ireland and Michael Rosen, *A Classical Introduction to Modern Number Theory*,
  Springer-Verlag, New York, 1982, doi:10.1007/978-1-4757-1779-2.
- Godfrey H. Hardy and Edward M. Wright, *An Introduction to the Theory of Numbers*,
  Oxford University Press, Oxford, 2008, doi:10.1093/oso/9780199219858.001.0001.
- Cameron L. Stewart, *On the Number of Solutions of Polynomial Congruences and Thue Equations*,
  Journal of the American Mathematical Society, 1991, doi:10.1090/s0894-0347-1991-1119199-x.
- Christopher Hooley, *On the distribution of the roots of polynomial congruences*,
  Mathematika, 1964, doi:10.1112/s0025579300003466.
* Philipp Habegger, *Counting Integral Matrices with Given Cubic Characteristic Polynomial*,
  arXiv:2610.34973 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Univariate Modular Root Counting -/

/-- Number of solutions $x \in \mathbb{Z}/r\mathbb{Z}$ to $f(x) \equiv 0 \pmod r$ for an integral
polynomial $f \in \mathbb{Z}[X]$ and modulus $r \in \mathbb{N}$, guarded to $0$ at $r = 0$. -/
@[expose]
noncomputable def modRootCount (f : ℤ[X]) (r : ℕ) : ℕ :=
  if hr : r = 0 then 0
  else
    have : NeZero r := ⟨hr⟩
    ((Finset.univ : Finset (ZMod r)).filter fun x ↦
      (f.map (Int.castRingHom (ZMod r))).eval x = 0).card

/-- Definitional unfolding of `PaperLib.Polynomial.modRootCount`. -/
lemma modRootCount_def (f : ℤ[X]) (r : ℕ) :
    modRootCount f r =
      if hr : r = 0 then 0
      else
        have : NeZero r := ⟨hr⟩
        ((Finset.univ : Finset (ZMod r)).filter fun x ↦
          (f.map (Int.castRingHom (ZMod r))).eval x = 0).card := rfl

/-- At modulus $r = 0$, `PaperLib.Polynomial.modRootCount` vanishes by convention. -/
@[simp, grind =]
lemma modRootCount_zero (f : ℤ[X]) : modRootCount f 0 = 0 := by
  rw [modRootCount_def, dite_eq_left rfl]

/-- Characterization of `PaperLib.Polynomial.modRootCount` as a filtered cardinality over `ZMod r`
when `[NeZero r]`. -/
lemma modRootCount_eq_card_zmod (f : ℤ[X]) {r : ℕ} [NeZero r] :
    modRootCount f r = ((Finset.univ : Finset (ZMod r)).filter fun x ↦
      (f.map (Int.castRingHom (ZMod r))).eval x = 0).card := by
  rw [modRootCount_def, dite_eq_right (NeZero.ne r)]

/-- At modulus $r = 1$, every integral polynomial has exactly $1$ root in
$\mathbb{Z}/1\mathbb{Z}$. -/
@[simp, grind =]
lemma modRootCount_one (f : ℤ[X]) : modRootCount f 1 = 1 := by
  rw [modRootCount_eq_card_zmod]
  have hsub : ((Finset.univ : Finset (ZMod 1)).filter fun x ↦
      (f.map (Int.castRingHom (ZMod 1))).eval x = 0) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ ↦ Subsingleton.elim _ _
  rw [hsub, Finset.card_univ, ZMod.card]

private lemma ringHom_eval_map_intCast {R S : Type*} [CommRing R] [CommRing S]
    (ψ : R →+* S) (f : ℤ[X]) (x : R) :
    ψ ((f.map (Int.castRingHom R)).eval x) = (f.map (Int.castRingHom S)).eval (ψ x) := by
  rw [eval_map, hom_eval₂, RingHom.ext_int (ψ.comp (Int.castRingHom R)) (Int.castRingHom S),
    ← eval_map]

private lemma eval_map_intCast_natCast (f : ℤ[X]) (r x : ℕ) :
    (f.map (Int.castRingHom (ZMod r))).eval (x : ZMod r) =
      ((f.eval (x : ℤ) : ℤ) : ZMod r) := by
  rw [eval_map, ← Int.cast_natCast x]
  exact eval₂_at_apply (Int.castRingHom (ZMod r)) (x : ℤ)

private lemma eval_map_intCast_eq_intCast (f : ℤ[X]) (r : ℕ) (x : ℤ) :
    (f.map (Int.castRingHom (ZMod r))).eval (x : ZMod r) = ((f.eval x : ℤ) : ZMod r) := by
  rw [eval_map]
  exact eval₂_at_apply (Int.castRingHom (ZMod r)) x

private lemma eval_map_intCast_eq_zero_iff (f : ℤ[X]) (r : ℕ) (x : ℤ) :
    (f.map (Int.castRingHom (ZMod r))).eval (x : ZMod r) = 0 ↔ (r : ℤ) ∣ f.eval x := by
  rw [eval_map_intCast_eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Characterization of `PaperLib.Polynomial.modRootCount` as the number of $x \in [0, r)$ such
that $r \mid f(x)$, valid for all $r \in \mathbb{N}$ including $r = 0$. -/
lemma modRootCount_eq_card_range (f : ℤ[X]) (r : ℕ) :
    modRootCount f r =
      ((Finset.range r).filter fun x : ℕ ↦ (r : ℤ) ∣ f.eval (x : ℤ)).card := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have : NeZero r := ⟨hr⟩
    rw [modRootCount_eq_card_zmod]
    symm
    refine Finset.card_bij (fun n _ ↦ (n : ZMod r)) (fun n hn ↦ ?_)
      (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
      rw [eval_map_intCast_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hn.2
    · simp only [Finset.mem_filter] at hn₁ hn₂
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hn₁.1),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hn₂.1)] at hval
    · intro x hx
      simp only [Finset.mem_filter] at hx
      refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
      simp only [Finset.mem_filter, Finset.mem_range, ZMod.val_lt, true_and,
        ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eval_map_intCast_natCast, ZMod.natCast_zmod_val]
      exact hx.2

/-- Trivial upper bound: `PaperLib.Polynomial.modRootCount f r ≤ r` for all $f \in \mathbb{Z}[X]$
and $r \in \mathbb{N}$. -/
lemma modRootCount_le (f : ℤ[X]) (r : ℕ) : modRootCount f r ≤ r := by
  rw [modRootCount_eq_card_range]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range r)

/-- Chinese Remainder Theorem multiplicativity of `PaperLib.Polynomial.modRootCount` for coprime
moduli. -/
theorem modRootCount_mul_of_coprime (f : ℤ[X]) {m n : ℕ} (hcop : m.Coprime n) :
    modRootCount f (m * n) = modRootCount f m * modRootCount f n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have : NeZero m := ⟨hm0⟩
  have : NeZero n := ⟨hn0⟩
  have : NeZero (m * n) := ⟨mul_ne_zero hm0 hn0⟩
  rw [modRootCount_eq_card_zmod, modRootCount_eq_card_zmod, modRootCount_eq_card_zmod,
    ← Finset.card_product]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  have hiff (x : ZMod (m * n)) :
      (f.map (Int.castRingHom (ZMod (m * n)))).eval x = 0 ↔
        (f.map (Int.castRingHom (ZMod m))).eval (e x).1 = 0 ∧
        (f.map (Int.castRingHom (ZMod n))).eval (e x).2 = 0 := by
    have h1 := ringHom_eval_map_intCast ((RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom) f x
    have h2 := ringHom_eval_map_intCast ((RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom) f x
    change (e ((f.map (Int.castRingHom (ZMod (m * n)))).eval x)).1 =
      (f.map (Int.castRingHom (ZMod m))).eval (e x).1 at h1
    change (e ((f.map (Int.castRingHom (ZMod (m * n)))).eval x)).2 =
      (f.map (Int.castRingHom (ZMod n))).eval (e x).2 at h2
    rw [← h1, ← h2]
    constructor
    · intro hx
      simp [hx]
    · rintro ⟨hx1, hx2⟩
      exact e.injective (by rw [map_zero]; exact Prod.ext hx1 hx2)
  refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ e.injective h) ?_
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (hiff x).mp hx
  · rintro ⟨y, z⟩ hyz
    refine ⟨e.symm (y, z), ?_, e.apply_symm_apply (y, z)⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hyz ⊢
    rwa [hiff, e.apply_symm_apply]

/-- Prime-power CRT decomposition of `PaperLib.Polynomial.modRootCount` for any nonzero modulus
$r$. -/
theorem modRootCount_prod_primeFactors_pow (f : ℤ[X]) {r : ℕ} (hr : r ≠ 0) :
    modRootCount f r = ∏ p ∈ r.primeFactors, modRootCount f (p ^ r.factorization p) := by
  have : NeZero r := ⟨hr⟩
  rw [modRootCount_eq_card_zmod]
  let e := ZMod.equivPi r hr
  have he (x : ZMod r) (p : r.primeFactors) :
      (f.map (Int.castRingHom (ZMod ((p : ℕ) ^ r.factorization p)))).eval (e x p) =
        e ((f.map (Int.castRingHom (ZMod r))).eval x) p :=
    (ringHom_eval_map_intCast
      ((Pi.evalRingHom (fun q : r.primeFactors ↦ ZMod ((q : ℕ) ^ r.factorization q)) p).comp
        e.toRingHom) f x).symm
  have hiff (x : ZMod r) :
      (f.map (Int.castRingHom (ZMod r))).eval x = 0 ↔
        ∀ p : r.primeFactors,
          (f.map (Int.castRingHom (ZMod ((p : ℕ) ^ r.factorization p)))).eval (e x p) = 0 := by
    rw [← map_eq_zero_iff e e.injective, funext_iff]
    simp only [he, Pi.zero_apply]
  let eqv :
      {x : ZMod r // (f.map (Int.castRingHom (ZMod r))).eval x = 0} ≃
        ∀ p : r.primeFactors,
          {y : ZMod ((p : ℕ) ^ r.factorization p) //
            (f.map (Int.castRingHom (ZMod ((p : ℕ) ^ r.factorization p)))).eval y = 0} :=
    (e.toEquiv.subtypeEquiv hiff).trans Equiv.subtypePiEquivPi
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr eqv, Nat.card_pi,
    Finset.prod_coe_sort r.primeFactors
      (fun p ↦ Nat.card {y : ZMod (p ^ r.factorization p) //
        (f.map (Int.castRingHom (ZMod (p ^ r.factorization p)))).eval y = 0})]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have : NeZero (p ^ r.factorization p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, modRootCount_eq_card_zmod]

/-- Translation invariance of `PaperLib.Polynomial.modRootCount` under $f(X) \mapsto f(X + c)$. -/
theorem modRootCount_comp_X_add_C (f : ℤ[X]) (c : ℤ) (r : ℕ) :
    modRootCount (f.comp (X + C c)) r = modRootCount f r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have : NeZero r := ⟨hr⟩
    rw [modRootCount_eq_card_zmod, modRootCount_eq_card_zmod]
    have heval (x : ZMod r) :
        ((f.comp (X + C c)).map (Int.castRingHom (ZMod r))).eval x =
          (f.map (Int.castRingHom (ZMod r))).eval (x + (c : ZMod r)) := by
      rw [_root_.Polynomial.map_comp, eval_comp, _root_.Polynomial.map_add, map_X, map_C, eval_add,
        eval_X, eval_C]
      rfl
    refine Finset.card_bij (fun x _ ↦ x + (c : ZMod r)) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ add_right_cancel h) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rwa [← heval]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y - (c : ZMod r), ?_, sub_add_cancel y (c : ZMod r)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval, sub_add_cancel]
      exact hy

/-- Invariance of `PaperLib.Polynomial.modRootCount` under Taylor shift
`Polynomial.taylor c f`. -/
theorem modRootCount_taylor (f : ℤ[X]) (c : ℤ) (r : ℕ) :
    modRootCount (f.taylor c) r = modRootCount f r := by
  rw [taylor_apply, modRootCount_comp_X_add_C]

/-- Reduction of $f \in \mathbb{Z}[X]$ modulo $r$ is nonzero if and only if $r$ fails to divide
some coefficient of $f$. -/
lemma map_intCastRingHom_zmod_ne_zero_iff {f : ℤ[X]} {r : ℕ} :
    f.map (Int.castRingHom (ZMod r)) ≠ 0 ↔ ∃ i : ℕ, ¬ (r : ℤ) ∣ f.coeff i := by
  rw [ne_eq, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  push Not
  refine exists_congr fun i ↦ ?_
  rw [coeff_map, coeff_zero]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff i) r |>.not

/-- Any monic integral polynomial remains nonzero modulo every modulus $r > 1$. -/
lemma map_intCastRingHom_zmod_ne_zero_of_monic {f : ℤ[X]} (hf : f.Monic) {r : ℕ} (hr : 1 < r) :
    f.map (Int.castRingHom (ZMod r)) ≠ 0 := by
  have : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr hr.ne'
  exact (hf.map (Int.castRingHom (ZMod r))).ne_zero

/-- Lagrange's bound: if $p$ is prime, $f \not\equiv 0 \pmod p$, and $\deg f \le D$, then
`PaperLib.Polynomial.modRootCount f p ≤ D`. -/
theorem modRootCount_prime_le_of_degree_le (f : ℤ[X]) {p D : ℕ} (hp : p.Prime)
    (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) (hD : f.degree ≤ (D : WithBot ℕ)) :
    modRootCount f p ≤ D := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [modRootCount_eq_card_zmod]
  let g : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
  have hsub : ((Finset.univ : Finset (ZMod p)).filter fun x ↦ g.eval x = 0).val ⊆ g.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_filter] at hx
    exact (mem_roots hf).mpr hx.2
  have hcard : (((Finset.univ : Finset (ZMod p)).filter fun x ↦ g.eval x = 0).card : WithBot ℕ) ≤
      (g.roots.card : WithBot ℕ) :=
    WithBot.coe_le_coe.mpr (Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub))
  exact WithBot.coe_le_coe.mp ((hcard.trans (card_roots hf)).trans (degree_map_le.trans hD))

/-! ### Prime-Power Fiber Reduction and Specialization -/

/-- Number of roots $x \in \mathbb{Z}/p^e\mathbb{Z}$ of $f(x) \equiv 0 \pmod{p^e}$ whose canonical
representative satisfies $x \equiv x_0 \pmod{p^k}$, guarded to $0$ at $p = 0$. -/
@[expose]
noncomputable def modRootFiberCount (f : ℤ[X]) (p k e : ℕ) (x₀ : ℤ) : ℕ :=
  if hp : p = 0 then 0
  else
    have : NeZero p := ⟨hp⟩
    ((Finset.univ : Finset (ZMod (p ^ e))).filter fun x ↦
      (x.val : ZMod (p ^ k)) = (x₀ : ZMod (p ^ k)) ∧
      (f.map (Int.castRingHom (ZMod (p ^ e)))).eval x = 0).card

/-- Definitional unfolding of `PaperLib.Polynomial.modRootFiberCount`. -/
lemma modRootFiberCount_def (f : ℤ[X]) (p k e : ℕ) (x₀ : ℤ) :
    modRootFiberCount f p k e x₀ =
      if hp : p = 0 then 0
      else
        have : NeZero p := ⟨hp⟩
        ((Finset.univ : Finset (ZMod (p ^ e))).filter fun x ↦
          (x.val : ZMod (p ^ k)) = (x₀ : ZMod (p ^ k)) ∧
          (f.map (Int.castRingHom (ZMod (p ^ e)))).eval x = 0).card := rfl

/-- At base $p = 0$, `PaperLib.Polynomial.modRootFiberCount` vanishes by convention. -/
@[simp, grind =]
lemma modRootFiberCount_zero_left (f : ℤ[X]) (k e : ℕ) (x₀ : ℤ) :
    modRootFiberCount f 0 k e x₀ = 0 := by
  rw [modRootFiberCount_def, dite_eq_left rfl]

/-- Characterization of `PaperLib.Polynomial.modRootFiberCount` as a filtered cardinality over
`ZMod (p ^ e)` when `[NeZero p]`. -/
lemma modRootFiberCount_eq_card_zmod (f : ℤ[X]) {p : ℕ} [NeZero p] (k e : ℕ) (x₀ : ℤ) :
    modRootFiberCount f p k e x₀ =
      ((Finset.univ : Finset (ZMod (p ^ e))).filter fun x ↦
        (x.val : ZMod (p ^ k)) = (x₀ : ZMod (p ^ k)) ∧
        (f.map (Int.castRingHom (ZMod (p ^ e)))).eval x = 0).card := by
  rw [modRootFiberCount_def, dite_eq_right (NeZero.ne p)]

/-- When `[NeZero p]` and $k \le e$, `PaperLib.Polynomial.modRootFiberCount` counts the roots of
$f \bmod p^e$ in the fiber of `ZMod.castHom (pow_dvd_pow p hke) (ZMod (p ^ k))` above
$(x_0 : \mathbb{Z}/p^k\mathbb{Z})$. -/
lemma modRootFiberCount_eq_card_castHom (f : ℤ[X]) {p k e : ℕ} [NeZero p] (hke : k ≤ e) (x₀ : ℤ) :
    modRootFiberCount f p k e x₀ =
      ((Finset.univ : Finset (ZMod (p ^ e))).filter fun x ↦
        ZMod.castHom (pow_dvd_pow p hke) (ZMod (p ^ k)) x = (x₀ : ZMod (p ^ k)) ∧
        (f.map (Int.castRingHom (ZMod (p ^ e)))).eval x = 0).card := by
  rw [modRootFiberCount_eq_card_zmod]
  refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
  rw [ZMod.castHom_apply, ZMod.natCast_val]

/-- `PaperLib.Polynomial.modRootFiberCount` depends on $x_0 \in \mathbb{Z}$ only through its
residue class modulo $p^k$. -/
lemma modRootFiberCount_congr (f : ℤ[X]) {p k e : ℕ} {x₀ x₁ : ℤ}
    (hx : (x₀ : ZMod (p ^ k)) = (x₁ : ZMod (p ^ k))) :
    modRootFiberCount f p k e x₀ = modRootFiberCount f p k e x₁ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have : NeZero p := ⟨hp⟩
    simp only [modRootFiberCount_eq_card_zmod, hx]

private lemma card_fiber_prime_pow_eq {p k e : ℕ} [NeZero p] (hke : k ≤ e) (x₀ : ℤ)
    (P : ZMod (p ^ e) → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (ZMod (p ^ e))).filter fun x ↦
      (x.val : ZMod (p ^ k)) = (x₀ : ZMod (p ^ k)) ∧ P x).card =
    ((Finset.univ : Finset (ZMod (p ^ (e - k)))).filter fun y ↦
      P ((x₀ + (p : ℤ) ^ k * (y.val : ℤ) : ℤ) : ZMod (p ^ e))).card := by
  have hp_ne : p ≠ 0 := NeZero.ne p
  have hdvd : p ^ k ∣ p ^ e := pow_dvd_pow p hke
  have hpow : p ^ e = p ^ k * p ^ (e - k) := by rw [← pow_add, Nat.add_sub_cancel' hke]
  symm
  refine Finset.card_bij
    (fun y _ ↦ ((x₀ + (p : ℤ) ^ k * (y.val : ℤ) : ℤ) : ZMod (p ^ e)))
    (fun y hy ↦ ?_) (fun y₁ _ y₂ _ heq ↦ ?_) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    refine ⟨?_, hy⟩
    rw [ZMod.natCast_val, ← ZMod.castHom_apply (h := hdvd), map_intCast]
    push_cast
    rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]
  · have hdvd_pe : ((p ^ e : ℕ) : ℤ) ∣
        (x₀ + (p : ℤ) ^ k * (y₁.val : ℤ)) - (x₀ + (p : ℤ) ^ k * (y₂.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, heq, sub_self]
    have hdiff : (x₀ + (p : ℤ) ^ k * (y₁.val : ℤ)) - (x₀ + (p : ℤ) ^ k * (y₂.val : ℤ)) =
        (p : ℤ) ^ k * ((y₁.val : ℤ) - (y₂.val : ℤ)) := by ring
    have hpe_eq : ((p ^ e : ℕ) : ℤ) = (p : ℤ) ^ k * ((p ^ (e - k) : ℕ) : ℤ) := by
      rw [hpow, Nat.cast_mul, Nat.cast_pow]
    rw [hdiff, hpe_eq] at hdvd_pe
    have hpk_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k (Int.natCast_ne_zero.mpr hp_ne)
    have hdvd_y : ((p ^ (e - k) : ℕ) : ℤ) ∣ (y₁.val : ℤ) - (y₂.val : ℤ) :=
      (mul_dvd_mul_iff_left hpk_ne).mp hdvd_pe
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd_y
    push_cast at hdvd_y
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero] at hdvd_y
    exact hdvd_y
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hdvd_x : ((p ^ k : ℕ) : ℤ) ∣ (x.val : ℤ) - x₀ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hx.1, sub_self]
    obtain ⟨t, ht⟩ := hdvd_x
    let y : ZMod (p ^ (e - k)) := (t : ZMod (p ^ (e - k)))
    have ht_mod : ((p ^ (e - k) : ℕ) : ℤ) ∣ t - (y.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
        ZMod.natCast_zmod_val]
      simp [y]
    obtain ⟨q, hq⟩ := ht_mod
    have hx_eq : ((x₀ + (p : ℤ) ^ k * (y.val : ℤ) : ℤ) : ZMod (p ^ e)) = x := by
      have hdvd_pe : ((p ^ e : ℕ) : ℤ) ∣ (x₀ + (p : ℤ) ^ k * (y.val : ℤ)) - (x.val : ℤ) := by
        refine ⟨-q, ?_⟩
        have h1 : (x.val : ℤ) = x₀ + (p : ℤ) ^ k * t := by
          rw [Nat.cast_pow] at ht
          linarith
        have h2 : t = (y.val : ℤ) + ((p ^ (e - k) : ℕ) : ℤ) * q := by linarith
        rw [h1, h2, hpow]
        push_cast
        ring
      rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast x.val, ← sub_eq_zero, ← Int.cast_sub,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd_pe
    refine ⟨y, ?_, hx_eq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx_eq]
    exact hx.2

/-- Upper bound on a prime-power fiber: for prime $p$ and $k \le e$,
`PaperLib.Polynomial.modRootFiberCount f p k e x₀ ≤ p ^ (e - k)`. -/
theorem modRootFiberCount_le (f : ℤ[X]) {p : ℕ} (hp : p.Prime) {k e : ℕ} (hke : k ≤ e) (x₀ : ℤ) :
    modRootFiberCount f p k e x₀ ≤ p ^ (e - k) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [modRootFiberCount_eq_card_zmod, card_fiber_prime_pow_eq hke x₀]
  exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, ZMod.card])

/-- Fiberwise decomposition of `PaperLib.Polynomial.modRootCount f (p ^ e)` over the roots of
$f \bmod p^k$ in `ZMod (p ^ k)` when `[NeZero p]` and $k \le e$. -/
theorem modRootCount_prime_pow_eq_sum_modRootFiberCount (f : ℤ[X]) {p : ℕ} [NeZero p] {k e : ℕ}
    (hke : k ≤ e) :
    modRootCount f (p ^ e) =
      ∑ r ∈ (Finset.univ : Finset (ZMod (p ^ k))).filter
          (fun r ↦ (f.map (Int.castRingHom (ZMod (p ^ k)))).eval r = 0),
        modRootFiberCount f p k e (r.val : ℤ) := by
  have hdvd : p ^ k ∣ p ^ e := pow_dvd_pow p hke
  rw [modRootCount_eq_card_zmod]
  let Rk := (Finset.univ : Finset (ZMod (p ^ k))).filter
    fun r ↦ (f.map (Int.castRingHom (ZMod (p ^ k)))).eval r = 0
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : ZMod (p ^ e) ↦ (x.val : ZMod (p ^ k)))
    (t := Rk) (fun x hx ↦ ?_)]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [modRootFiberCount_eq_card_zmod, Int.cast_natCast, ZMod.natCast_zmod_val]
    refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  · have hx' := (Finset.mem_filter.mp hx).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    have hred := ringHom_eval_map_intCast (ZMod.castHom hdvd (ZMod (p ^ k))) f x
    rw [hx', map_zero, ZMod.castHom_apply, ← ZMod.natCast_val] at hred
    exact hred.symm

/-- Finite-range fiberwise decomposition of `PaperLib.Polynomial.modRootCount f (p ^ e)` over
canonical representatives $x_0 \in [0, p^k)$ with $p^k \mid f(x_0)$ for prime $p$ and
$k \le e$. -/
theorem modRootCount_prime_pow_eq_sum_range_modRootFiberCount (f : ℤ[X]) {p : ℕ} (hp : p.Prime)
    {k e : ℕ} (hke : k ≤ e) :
    modRootCount f (p ^ e) =
      ∑ x₀ ∈ (Finset.range (p ^ k)).filter (fun x₀ : ℕ ↦ ((p ^ k : ℕ) : ℤ) ∣ f.eval (x₀ : ℤ)),
        modRootFiberCount f p k e (x₀ : ℤ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [modRootCount_prime_pow_eq_sum_modRootFiberCount f hke]
  symm
  refine Finset.sum_bij (fun x₀ _ ↦ (x₀ : ZMod (p ^ k)))
    (fun x₀ hx₀ ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) ?_ fun x₀ hx₀ ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hx₀ ⊢
    rw [eval_map_intCast_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hx₀.2
  · simp only [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt ha₁.1, ZMod.val_natCast_of_lt ha₂.1] at hval
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨r.val, ?_, ZMod.natCast_zmod_val r⟩
    simp only [Finset.mem_filter, Finset.mem_range, ZMod.val_lt, true_and,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eval_map_intCast_natCast, ZMod.natCast_zmod_val]
    exact hr
  · simp only [Finset.mem_filter, Finset.mem_range] at hx₀
    rw [ZMod.val_natCast_of_lt hx₀.1]

/-- Prime-power fiber specialization in the full-lift regime: if $p$ is prime, $k \le e \le m$, and
$f(x_0 + p^k X) = p^m h(X)$ in $\mathbb{Z}[X]$, then every lift of $x_0 \bmod p^k$ to
$\mathbb{Z}/p^e\mathbb{Z}$ is a root of $f \bmod p^e$, so
`PaperLib.Polynomial.modRootFiberCount f p k e x₀ = p ^ (e - k)`. -/
theorem modRootFiberCount_eq_pow_of_le {f h : ℤ[X]} {p k e m : ℕ} (hp : p.Prime)
    (hke : k ≤ e) {x₀ : ℤ}
    (hcomp : f.comp (C x₀ + C ((p : ℤ) ^ k) * X) = C ((p : ℤ) ^ m) * h) (hem : e ≤ m) :
    modRootFiberCount f p k e x₀ = p ^ (e - k) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [modRootFiberCount_eq_card_zmod, card_fiber_prime_pow_eq hke x₀]
  have htrue :
      ((Finset.univ : Finset (ZMod (p ^ (e - k)))).filter fun y ↦
        (f.map (Int.castRingHom (ZMod (p ^ e)))).eval
          ((x₀ + (p : ℤ) ^ k * (y.val : ℤ) : ℤ) : ZMod (p ^ e)) = 0) = Finset.univ := by
    refine Finset.filter_true_of_mem fun y _ ↦ ?_
    rw [eval_map_intCast_eq_zero_iff]
    have hev := congrArg (eval (y.val : ℤ)) hcomp
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X] at hev
    rw [hev, Nat.cast_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hem) _
  rw [htrue, Finset.card_univ, ZMod.card]

/-- Prime-power fiber specialization when $m \le k \le e$: if $p$ is prime and
$f(x_0 + p^k X) = p^m h(X)$ in $\mathbb{Z}[X]$, then
`PaperLib.Polynomial.modRootFiberCount f p k e x₀ ≤
PaperLib.Polynomial.modRootCount h (p ^ (e - k))`. -/
theorem modRootFiberCount_le_modRootCount_of_le {f h : ℤ[X]} {p k e m : ℕ} (hp : p.Prime)
    (hke : k ≤ e) {x₀ : ℤ}
    (hcomp : f.comp (C x₀ + C ((p : ℤ) ^ k) * X) = C ((p : ℤ) ^ m) * h) (hmk : m ≤ k) :
    modRootFiberCount f p k e x₀ ≤ modRootCount h (p ^ (e - k)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [modRootFiberCount_eq_card_zmod, card_fiber_prime_pow_eq hke x₀, modRootCount_eq_card_zmod]
  refine Finset.card_le_card fun y hy ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  rw [eval_map_intCast_eq_zero_iff] at hy
  have hev := congrArg (eval (y.val : ℤ)) hcomp
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X] at hev
  rw [hev] at hy
  have hpe_eq : ((p ^ e : ℕ) : ℤ) = (p : ℤ) ^ m * (p : ℤ) ^ (e - m) := by
    rw [Nat.cast_pow, ← pow_add, Nat.add_sub_cancel' (hmk.trans hke)]
  rw [hpe_eq] at hy
  have hpm_ne : (p : ℤ) ^ m ≠ 0 := pow_ne_zero m (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hdvd_em : (p : ℤ) ^ (e - m) ∣ h.eval (y.val : ℤ) :=
    (mul_dvd_mul_iff_left hpm_ne).mp hy
  have hdvd_ek : ((p ^ (e - k) : ℕ) : ℤ) ∣ h.eval (y.val : ℤ) := by
    rw [Nat.cast_pow]
    exact (pow_dvd_pow (p : ℤ) (Nat.sub_le_sub_left hmk e)).trans hdvd_em
  have hy_val : (y : ZMod (p ^ (e - k))) = ((y.val : ℤ) : ZMod (p ^ (e - k))) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hy_val, eval_map_intCast_eq_zero_iff]
  exact hdvd_ek

/-- Exact prime-power fiber reduction when $m = k$: if $p$ is prime, $k \le e$, and
$f(x_0 + p^k X) = p^k h(X)$ in $\mathbb{Z}[X]$, then
`PaperLib.Polynomial.modRootFiberCount f p k e x₀ =
PaperLib.Polynomial.modRootCount h (p ^ (e - k))`. -/
theorem modRootFiberCount_eq_modRootCount {f h : ℤ[X]} {p k e : ℕ} (hp : p.Prime)
    (hke : k ≤ e) {x₀ : ℤ}
    (hcomp : f.comp (C x₀ + C ((p : ℤ) ^ k) * X) = C ((p : ℤ) ^ k) * h) :
    modRootFiberCount f p k e x₀ = modRootCount h (p ^ (e - k)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [modRootFiberCount_eq_card_zmod, card_fiber_prime_pow_eq hke x₀, modRootCount_eq_card_zmod]
  refine congrArg Finset.card (Finset.filter_congr fun y _ ↦ ?_)
  have hy_val : (y : ZMod (p ^ (e - k))) = ((y.val : ℤ) : ZMod (p ^ (e - k))) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_rhs => rw [hy_val]
  rw [eval_map_intCast_eq_zero_iff, eval_map_intCast_eq_zero_iff]
  have hev := congrArg (eval (y.val : ℤ)) hcomp
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X] at hev
  rw [hev]
  have hpe_eq : ((p ^ e : ℕ) : ℤ) = (p : ℤ) ^ k * ((p ^ (e - k) : ℕ) : ℤ) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_add, Nat.add_sub_cancel' hke]
  rw [hpe_eq]
  have hpk_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k (Int.natCast_ne_zero.mpr hp.ne_zero)
  exact mul_dvd_mul_iff_left hpk_ne

/-- Fiber counting bound for prime-power moduli: for prime $p$ and $k \le e$,
`PaperLib.Polynomial.modRootCount f (p ^ e) ≤`
`p ^ (e - k) * PaperLib.Polynomial.modRootCount f (p ^ k)`. -/
theorem modRootCount_prime_pow_dvd_le (f : ℤ[X]) {p : ℕ} (hp : p.Prime) {k e : ℕ} (hke : k ≤ e) :
    modRootCount f (p ^ e) ≤ p ^ (e - k) * modRootCount f (p ^ k) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [modRootCount_prime_pow_eq_sum_modRootFiberCount f hke, modRootCount_eq_card_zmod]
  calc
    ∑ r ∈ (Finset.univ : Finset (ZMod (p ^ k))).filter
        (fun r ↦ (f.map (Int.castRingHom (ZMod (p ^ k)))).eval r = 0),
        modRootFiberCount f p k e (r.val : ℤ)
      ≤ ∑ _r ∈ (Finset.univ : Finset (ZMod (p ^ k))).filter
          (fun r ↦ (f.map (Int.castRingHom (ZMod (p ^ k)))).eval r = 0), p ^ (e - k) :=
        Finset.sum_le_sum fun r _ ↦ modRootFiberCount_le f hp hke (r.val : ℤ)
    _ = p ^ (e - k) * ((Finset.univ : Finset (ZMod (p ^ k))).filter
          fun r ↦ (f.map (Int.castRingHom (ZMod (p ^ k)))).eval r = 0).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Prime-power lift bound relative to the prime modulus: for prime $p$ and $e \ge 1$,
`PaperLib.Polynomial.modRootCount f (p ^ e) ≤`
`p ^ (e - 1) * PaperLib.Polynomial.modRootCount f p`. -/
theorem modRootCount_prime_pow_le_mul_prime (f : ℤ[X]) {p : ℕ} (hp : p.Prime) {e : ℕ}
    (he : 1 ≤ e) :
    modRootCount f (p ^ e) ≤ p ^ (e - 1) * modRootCount f p := by
  simpa only [pow_one] using modRootCount_prime_pow_dvd_le f hp he

/-- Every monic integral polynomial of degree $1$ has a unique root modulo $r$ for every
$r \ge 1$. -/
theorem modRootCount_eq_one_of_monic_degree_one {f : ℤ[X]} (hf : f.Monic) (hd : f.degree = 1)
    {r : ℕ} (hr : 1 ≤ r) : modRootCount f r = 1 := by
  have : NeZero r := ⟨by omega⟩
  have hf0 : f ≠ 0 := ne_zero_of_degree_gt (hd ▸ zero_lt_one)
  have hnat : f.natDegree = 1 := (degree_eq_iff_natDegree_eq hf0).mp hd
  have hform : f = X + C (f.coeff 0) := by
    have h := eq_X_add_C_of_degree_le_one hd.le
    rw [← hnat, ← leadingCoeff, hf.leadingCoeff, C_1, one_mul] at h
    exact h
  rw [modRootCount_eq_card_zmod]
  have hset :
      ((Finset.univ : Finset (ZMod r)).filter fun x ↦
        (f.map (Int.castRingHom (ZMod r))).eval x = 0) = {-(f.coeff 0 : ZMod r)} := by
    ext x
    rw [hform]
    simp [add_eq_zero_iff_eq_neg]
  rw [hset, Finset.card_singleton]

/-- Concrete witness: $X^2 - 1 \equiv 0 \pmod 8$ has $4$ roots. -/
theorem modRootCount_X_sq_sub_one_eight : modRootCount (X ^ 2 - 1) 8 = 4 := by
  rw [modRootCount_eq_card_range]
  simp only [eval_sub, eval_pow, eval_X, eval_one]
  decide

/-- Concrete witness: $X^2 + 1 \equiv 0 \pmod 3$ has no roots. -/
theorem modRootCount_X_sq_add_one_three : modRootCount (X ^ 2 + 1) 3 = 0 := by
  rw [modRootCount_eq_card_range]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  decide

/-- Concrete witness: $X^2 - 1 \equiv 0 \pmod{15}$ has $4$ roots. -/
theorem modRootCount_X_sq_sub_one_fifteen : modRootCount (X ^ 2 - 1) 15 = 4 := by
  rw [modRootCount_eq_card_range]
  simp only [eval_sub, eval_pow, eval_X, eval_one]
  decide

/-- Concrete fiber witness (full-lift regime $e = m = 2$): since $(1 + 2X)^2 - 1 = 2^2(X^2 + X)$,
the fiber of $X^2 - 1 \equiv 0 \pmod{2^2}$ above $1 \bmod 2$ has $2$ roots. -/
theorem modRootFiberCount_X_sq_sub_one_two_one_two :
    modRootFiberCount (X ^ 2 - 1) 2 1 2 1 = 2 := by
  have hcomp :
      (X ^ 2 - 1 : ℤ[X]).comp (C 1 + C ((2 : ℤ) ^ 1) * X) = C ((2 : ℤ) ^ 2) * (X ^ 2 + X) := by
    rw [sub_comp, pow_comp, X_comp, one_comp]
    simp only [pow_one, C_1, C_pow, C_ofNat]
    ring
  exact modRootFiberCount_eq_pow_of_le Nat.prime_two (by decide) hcomp le_rfl

/-- Concrete fiber witness (exact Hensel regime $m = k = 1$): since
$(1 + 3X)^2 - 1 = 3(3X^2 + 2X)$, the fiber of $X^2 - 1 \equiv 0 \pmod{3^2}$ above $1 \bmod 3$ has
a unique root. -/
theorem modRootFiberCount_X_sq_sub_one_three_one_two :
    modRootFiberCount (X ^ 2 - 1) 3 1 2 1 = 1 := by
  have hcomp :
      (X ^ 2 - 1 : ℤ[X]).comp (C 1 + C ((3 : ℤ) ^ 1) * X) =
        C ((3 : ℤ) ^ 1) * (C 3 * X ^ 2 + C 2 * X) := by
    rw [sub_comp, pow_comp, X_comp, one_comp]
    simp only [pow_one, C_1, C_ofNat]
    ring
  rw [modRootFiberCount_eq_modRootCount Nat.prime_three (by decide) hcomp,
    modRootCount_eq_card_range]
  simp only [Nat.reduceSub, pow_one, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  decide

end PaperLib.Polynomial

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### Multivariate Common Modular Root Counting -/

/-- Number of common solutions $x : \sigma \to \mathbb{Z}/r\mathbb{Z}$ to
$f(x) \equiv g(x) \equiv 0 \pmod r$ for integral multivariate polynomials $f, g$ and modulus
$r \in \mathbb{N}$, guarded to $0$ at $r = 0$. -/
@[expose]
noncomputable def commonModRootCount {σ : Type*} [Fintype σ]
    (f g : _root_.MvPolynomial σ ℤ) (r : ℕ) : ℕ :=
  if hr : r = 0 then 0
  else
    have : NeZero r := ⟨hr⟩
    have : DecidableEq σ := Classical.decEq σ
    ((Finset.univ : Finset (σ → ZMod r)).filter fun x ↦
      f.eval₂ (Int.castRingHom (ZMod r)) x = 0 ∧
      g.eval₂ (Int.castRingHom (ZMod r)) x = 0).card

/-- Definitional unfolding of `PaperLib.MvPolynomial.commonModRootCount`. -/
lemma commonModRootCount_def {σ : Type*} [Fintype σ] (f g : _root_.MvPolynomial σ ℤ) (r : ℕ) :
    commonModRootCount f g r =
      if hr : r = 0 then 0
      else
        have : NeZero r := ⟨hr⟩
        have : DecidableEq σ := Classical.decEq σ
        ((Finset.univ : Finset (σ → ZMod r)).filter fun x ↦
          f.eval₂ (Int.castRingHom (ZMod r)) x = 0 ∧
          g.eval₂ (Int.castRingHom (ZMod r)) x = 0).card := rfl

/-- At modulus $r = 0$, `PaperLib.MvPolynomial.commonModRootCount` vanishes by convention. -/
@[simp, grind =]
lemma commonModRootCount_zero {σ : Type*} [Fintype σ] (f g : _root_.MvPolynomial σ ℤ) :
    commonModRootCount f g 0 = 0 := by
  rw [commonModRootCount_def, dite_eq_left rfl]

/-- Characterization of `PaperLib.MvPolynomial.commonModRootCount` as a filtered cardinality over
$\sigma \to \mathbb{Z}/r\mathbb{Z}$ when `[NeZero r]`. -/
lemma commonModRootCount_eq_card_zmod {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f g : _root_.MvPolynomial σ ℤ) {r : ℕ} [NeZero r] :
    commonModRootCount f g r =
      ((Finset.univ : Finset (σ → ZMod r)).filter fun x ↦
        f.eval₂ (Int.castRingHom (ZMod r)) x = 0 ∧
        g.eval₂ (Int.castRingHom (ZMod r)) x = 0).card := by
  rw [commonModRootCount_def, dite_eq_right (NeZero.ne r)]
  convert rfl

/-- At modulus $r = 1$, every pair of integral multivariate polynomials has $1$ common root in
$\sigma \to \mathbb{Z}/1\mathbb{Z}$. -/
@[simp, grind =]
lemma commonModRootCount_one {σ : Type*} [Fintype σ] (f g : _root_.MvPolynomial σ ℤ) :
    commonModRootCount f g 1 = 1 := by
  classical
  rw [commonModRootCount_eq_card_zmod]
  have hsub : ((Finset.univ : Finset (σ → ZMod 1)).filter fun x ↦
      f.eval₂ (Int.castRingHom (ZMod 1)) x = 0 ∧
      g.eval₂ (Int.castRingHom (ZMod 1)) x = 0) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [hsub, Finset.card_univ, Fintype.card_fun, ZMod.card, one_pow]

/-- Trivial upper bound: `PaperLib.MvPolynomial.commonModRootCount f g r ≤ r ^ Fintype.card σ`. -/
lemma commonModRootCount_le {σ : Type*} [Fintype σ] (f g : _root_.MvPolynomial σ ℤ) (r : ℕ) :
    commonModRootCount f g r ≤ r ^ Fintype.card σ := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · classical
    have : NeZero r := ⟨hr⟩
    rw [commonModRootCount_eq_card_zmod]
    exact (Finset.card_filter_le _ _).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fun, ZMod.card])

private lemma ringHom_eval₂_intCast {σ R S : Type*} [CommRing R] [CommRing S]
    (ψ : R →+* S) (f : _root_.MvPolynomial σ ℤ) (x : σ → R) :
    ψ (f.eval₂ (Int.castRingHom R) x) = f.eval₂ (Int.castRingHom S) (ψ ∘ x) := by
  rw [hom_eval₂, RingHom.ext_int (ψ.comp (Int.castRingHom R)) (Int.castRingHom S)]
  rfl

/-- Chinese Remainder Theorem multiplicativity of `PaperLib.MvPolynomial.commonModRootCount` for
coprime moduli. -/
theorem commonModRootCount_mul_of_coprime {σ : Type*} [Fintype σ]
    (f g : _root_.MvPolynomial σ ℤ) {m n : ℕ} (hcop : m.Coprime n) :
    commonModRootCount f g (m * n) = commonModRootCount f g m * commonModRootCount f g n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  classical
  have : NeZero m := ⟨hm0⟩
  have : NeZero n := ⟨hn0⟩
  have : NeZero (m * n) := ⟨mul_ne_zero hm0 hn0⟩
  rw [commonModRootCount_eq_card_zmod, commonModRootCount_eq_card_zmod,
    commonModRootCount_eq_card_zmod, ← Finset.card_product]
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
    exact ⟨⟨(heval f x).mp hx.1 |>.1, (heval g x).mp hx.2 |>.1⟩,
      ⟨(heval f x).mp hx.1 |>.2, (heval g x).mp hx.2 |>.2⟩⟩
  · ext i
    exact e.injective (Prod.ext (congr_fun (congr_arg Prod.fst h) i)
      (congr_fun (congr_arg Prod.snd h) i))
  · rintro ⟨y, z⟩ hyz
    refine ⟨fun i ↦ e.symm (y i, z i), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hyz ⊢
      refine ⟨(heval f _).mpr ?_, (heval g _).mpr ?_⟩
      · simpa only [e.apply_symm_apply] using ⟨hyz.1.1, hyz.2.1⟩
      · simpa only [e.apply_symm_apply] using ⟨hyz.1.2, hyz.2.2⟩
    · ext i <;> simp [e.apply_symm_apply]

/-- Prime-power CRT decomposition of `PaperLib.MvPolynomial.commonModRootCount` for any nonzero
modulus $r$. -/
theorem commonModRootCount_prod_primeFactors_pow {σ : Type*} [Fintype σ]
    (f g : _root_.MvPolynomial σ ℤ) {r : ℕ} (hr : r ≠ 0) :
    commonModRootCount f g r =
      ∏ p ∈ r.primeFactors, commonModRootCount f g (p ^ r.factorization p) := by
  classical
  have : NeZero r := ⟨hr⟩
  rw [commonModRootCount_eq_card_zmod]
  let e := ZMod.equivPi r hr
  have he (h : _root_.MvPolynomial σ ℤ) (x : σ → ZMod r) (p : r.primeFactors) :
      h.eval₂ (Int.castRingHom (ZMod ((p : ℕ) ^ r.factorization p))) (fun i ↦ e (x i) p) =
        e (h.eval₂ (Int.castRingHom (ZMod r)) x) p :=
    (ringHom_eval₂_intCast
      ((Pi.evalRingHom (fun q : r.primeFactors ↦ ZMod ((q : ℕ) ^ r.factorization q)) p).comp
        e.toRingHom) h x).symm
  have hiff (x : σ → ZMod r) :
      (f.eval₂ (Int.castRingHom (ZMod r)) x = 0 ∧
        g.eval₂ (Int.castRingHom (ZMod r)) x = 0) ↔
      ∀ p : r.primeFactors,
        f.eval₂ (Int.castRingHom (ZMod ((p : ℕ) ^ r.factorization p))) (fun i ↦ e (x i) p) = 0 ∧
        g.eval₂ (Int.castRingHom (ZMod ((p : ℕ) ^ r.factorization p))) (fun i ↦ e (x i) p) = 0 := by
    rw [← map_eq_zero_iff e e.injective, ← map_eq_zero_iff e e.injective, funext_iff, funext_iff]
    simp only [he, Pi.zero_apply, forall_and]
  let eFn : (σ → ZMod r) ≃ ∀ p : r.primeFactors, σ → ZMod ((p : ℕ) ^ r.factorization p) :=
    (Equiv.piCongrRight fun _ ↦ e.toEquiv).trans (Equiv.piComm _)
  let eqv :
      {x : σ → ZMod r //
        f.eval₂ (Int.castRingHom (ZMod r)) x = 0 ∧
        g.eval₂ (Int.castRingHom (ZMod r)) x = 0} ≃
      ∀ p : r.primeFactors,
        {y : σ → ZMod ((p : ℕ) ^ r.factorization p) //
          f.eval₂ (Int.castRingHom (ZMod ((p : ℕ) ^ r.factorization p))) y = 0 ∧
          g.eval₂ (Int.castRingHom (ZMod ((p : ℕ) ^ r.factorization p))) y = 0} :=
    (eFn.subtypeEquiv hiff).trans Equiv.subtypePiEquivPi
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr eqv, Nat.card_pi,
    Finset.prod_coe_sort r.primeFactors
      (fun p ↦ Nat.card {y : σ → ZMod (p ^ r.factorization p) //
        f.eval₂ (Int.castRingHom (ZMod (p ^ r.factorization p))) y = 0 ∧
        g.eval₂ (Int.castRingHom (ZMod (p ^ r.factorization p))) y = 0})]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have : NeZero (p ^ r.factorization p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, commonModRootCount_eq_card_zmod]

/-- Multivariate translation invariance: shifting each variable $X_i \mapsto X_i + c_i$ via
`MvPolynomial.aeval` preserves `PaperLib.MvPolynomial.commonModRootCount` for every modulus
$r$. -/
theorem commonModRootCount_bind₁_add_C {σ : Type*} [Fintype σ]
    (f g : _root_.MvPolynomial σ ℤ) (c : σ → ℤ) (r : ℕ) :
    commonModRootCount (aeval (fun i ↦ X i + C (c i)) f)
      (aeval (fun i ↦ X i + C (c i)) g) r = commonModRootCount f g r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · classical
    have : NeZero r := ⟨hr⟩
    rw [commonModRootCount_eq_card_zmod, commonModRootCount_eq_card_zmod]
    have heval (h : _root_.MvPolynomial σ ℤ) (x : σ → ZMod r) :
        (aeval (fun i ↦ X i + C (c i)) h).eval₂ (Int.castRingHom (ZMod r)) x =
          h.eval₂ (Int.castRingHom (ZMod r)) (fun i ↦ x i + (c i : ZMod r)) := by
      rw [← coe_eval₂Hom, map_aeval, coe_eval₂Hom]
      congr 1
      · exact Subsingleton.elim _ _
      · ext i
        rw [coe_eval₂Hom, eval₂_add, eval₂_X, eval₂_C, eq_intCast]
    refine Finset.card_bij (fun x _ i ↦ x i + (c i : ZMod r)) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rwa [← heval f x, ← heval g x]
    · ext i
      exact add_right_cancel (congr_fun h i)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨fun i ↦ y i - (c i : ZMod r), ?_,
        funext fun i ↦ sub_add_cancel (y i) (c i : ZMod r)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval, sub_add_cancel]
      exact hy

/-- Bivariate translation invariance: shifting $(X_0, X_1) \mapsto (X_0 + c_1, X_1 + c_2)$ in
$\mathbb{Z}[X_0, X_1]$ preserves `PaperLib.MvPolynomial.commonModRootCount` for every modulus
$r$. -/
theorem commonModRootCount_fin_two_bind₁_add_C
    (f g : _root_.MvPolynomial (Fin 2) ℤ) (c₁ c₂ : ℤ) (r : ℕ) :
    commonModRootCount
      (aeval ![X (0 : Fin 2) + C c₁, X (1 : Fin 2) + C c₂] f)
      (aeval ![X (0 : Fin 2) + C c₁, X (1 : Fin 2) + C c₂] g) r =
        commonModRootCount f g r := by
  have hfn : (![X (0 : Fin 2) + C c₁, X (1 : Fin 2) + C c₂] :
      Fin 2 → _root_.MvPolynomial (Fin 2) ℤ) = fun i ↦ X i + C (![c₁, c₂] i) := by
    ext i
    fin_cases i <;> rfl
  rw [hfn, commonModRootCount_bind₁_add_C]

/-- Swapping the two variables preserves `PaperLib.MvPolynomial.commonModRootCount` in
`Fin 2`. -/
theorem commonModRootCount_rename_swap (f g : _root_.MvPolynomial (Fin 2) ℤ) (r : ℕ) :
    commonModRootCount (rename (Equiv.swap (0 : Fin 2) 1) f)
      (rename (Equiv.swap (0 : Fin 2) 1) g) r = commonModRootCount f g r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have : NeZero r := ⟨hr⟩
    rw [commonModRootCount_eq_card_zmod, commonModRootCount_eq_card_zmod]
    refine Finset.card_bij (fun x _ ↦ x ∘ Equiv.swap (0 : Fin 2) 1)
      (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval₂_rename] at hx ⊢
      exact hx
    · ext i
      simpa using congr_fun h (Equiv.swap (0 : Fin 2) 1 i)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hy_comp : (y ∘ Equiv.swap (0 : Fin 2) 1) ∘ Equiv.swap (0 : Fin 2) 1 = y := by
        ext i
        simp
      refine ⟨y ∘ Equiv.swap (0 : Fin 2) 1, ?_, hy_comp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval₂_rename]
      rwa [hy_comp]

/-- Bounding the common root count of $f, g \in \mathbb{Z}[X_0, X_1]$ modulo $r$ by the sum over
$y \in [0, r)$ of the univariate modular root counts of $f(X, y) \bmod r$. -/
theorem commonModRootCount_fin_two_le_sum_modRootCount
    (f g : _root_.MvPolynomial (Fin 2) ℤ) (r : ℕ) :
    commonModRootCount f g r ≤
      ∑ y ∈ Finset.range r,
        PaperLib.Polynomial.modRootCount
          (eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C (y : ℤ)] f) r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have : NeZero r := ⟨hr⟩
    rw [commonModRootCount_eq_card_zmod]
    have hdrop :
        ((Finset.univ : Finset (Fin 2 → ZMod r)).filter fun x ↦
          f.eval₂ (Int.castRingHom (ZMod r)) x = 0 ∧
          g.eval₂ (Int.castRingHom (ZMod r)) x = 0).card ≤
        ((Finset.univ : Finset (Fin 2 → ZMod r)).filter fun x ↦
          f.eval₂ (Int.castRingHom (ZMod r)) x = 0).card :=
      Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.1
    refine hdrop.trans_eq ?_
    have heval (y : ℕ) (x0 : ZMod r) :
        ((eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C (y : ℤ)] f).map
            (Int.castRingHom (ZMod r))).eval x0 =
          f.eval₂ (Int.castRingHom (ZMod r)) ![x0, (y : ZMod r)] := by
      rw [_root_.Polynomial.eval_map]
      change (_root_.Polynomial.eval₂RingHom (Int.castRingHom (ZMod r)) x0)
          (eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C (y : ℤ)] f) =
        f.eval₂ (Int.castRingHom (ZMod r)) ![x0, (y : ZMod r)]
      rw [hom_eval₂]
      congr 1
      · ext a
        simp
      · ext i
        fin_cases i <;> simp
    have hsum :
        ∑ y ∈ Finset.range r,
          PaperLib.Polynomial.modRootCount
            (eval₂ _root_.Polynomial.C ![_root_.Polynomial.X, _root_.Polynomial.C (y : ℤ)] f) r =
        ∑ y : ZMod r, ((Finset.univ : Finset (ZMod r)).filter fun x0 ↦
          f.eval₂ (Int.castRingHom (ZMod r)) ![x0, y] = 0).card := by
      refine Finset.sum_bij (fun y _ ↦ (y : ZMod r)) (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) ?_ fun y _ ↦ ?_
      · simp only [Finset.mem_range] at ha₁ ha₂
        have hval := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt ha₁, ZMod.val_natCast_of_lt ha₂] at hval
      · intro y _
        exact ⟨y.val, Finset.mem_range.mpr y.val_lt, ZMod.natCast_zmod_val y⟩
      · rw [PaperLib.Polynomial.modRootCount_eq_card_zmod]
        simp_rw [heval]
    rw [hsum, Finset.card_eq_sum_card_fiberwise (f := fun x : Fin 2 → ZMod r ↦ x 1)
      (t := (Finset.univ : Finset (ZMod r))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    refine Finset.card_bij (fun x _ ↦ x 0) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hxvec : ![x 0, y] = x := by
        ext i
        fin_cases i
        · rfl
        · exact hx.2.symm
      rw [hxvec]
      exact hx.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      ext i
      fin_cases i
      · exact heq
      · exact hx₁.2.trans hx₂.2.symm
    · intro x0 hx0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0
      exact ⟨![x0, y], by simp [hx0], rfl⟩

/-- Concrete witness: $X_0^2 - 1 \equiv X_1^2 - 1 \equiv 0 \pmod 3$ has $4$ common roots. -/
theorem commonModRootCount_X_sq_sub_one_three :
    commonModRootCount (X (0 : Fin 2) ^ 2 - 1 : _root_.MvPolynomial (Fin 2) ℤ)
      (X (1 : Fin 2) ^ 2 - 1 : _root_.MvPolynomial (Fin 2) ℤ) 3 = 4 := by
  rw [commonModRootCount_eq_card_zmod]
  simp only [← coe_eval₂Hom, map_sub, map_pow, map_one, eval₂Hom_X']
  decide

end PaperLib.MvPolynomial
