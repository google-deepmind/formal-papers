module

public import PaperLib.FieldTheory.RatFunc.PolarConstantTerm
public import PaperLib.RingTheory.Derivation.Wronskian
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

import PaperLib.Combinatorics.Enumerative.UmbralCalculus.Basic
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Translation Covariance, Order at Infinity, and Multi-Pole Wronskians in `RatFunc`

This module develops the differential-algebraic theory of Wronskians on the univariate rational
function field $K(X)$ over a field $K$:

1. **Translation covariance (`RatFunc.translationAut_derivation`,
   `RatFunc.wronskian_comp_translationAut`, `RatFunc.wronskian_comp_translationAut_of_eq_C`)**:
   for every $b \in K$, the translation automorphism $X \mapsto X + b$ commutes with
   `RatFunc.derivation K` and therefore preserves Wronskians (and constant Wronskians).
2. **Differential covariance of the Laurent polynomial embedding
   (`RatFunc.derivation_laurentPolyAlgHom`, `RatFunc.wronskian_comp_laurentPolyAlgHom`)**:
   the canonical $K$-algebra embedding
   `PaperLib.RatFunc.laurentPolyAlgHom K : K[T; T⁻¹] →ₐ[K] K(X)` intertwines
   `LaurentPolynomial.derivative' K` with `RatFunc.derivation K` and preserves Wronskians.
3. **Order at infinity and bounded-at-infinity obstruction (`RatFunc.inftyOrder`,
   `RatFunc.inftyOrder_wronskian_add_choose_le`, `RatFunc.wronskian_ne_C_of_natDegree_le`,
   `RatFunc.wronskian_ne_C_of_natDegree_le_of_linearIndependent`)**:
   the $\mathrm{WithBot}\,\mathbb{Z}$-valued order at $\infty$ satisfies
   $\mathrm{inftyOrder}(W(f)) + \binom{n}{2} \le \sum_{j=0}^{n-1} \mathrm{inftyOrder}(f_j)$.
   Consequently, for $n \ge 2$, any $n$-tuple of rational functions bounded at $\infty$
   ($\deg f_j.\mathrm{num} \le \deg f_j.\mathrm{denom}$) cannot have a nonzero constant Wronskian,
   and in characteristic zero no linearly independent tuple bounded at $\infty$ can have any
   constant Wronskian $C(c)$ ($c \in K$).
4. **Constructive multi-pole constant-Wronskian families
   (`RatFunc.exists_wronskian_eq_one_two_poles`)**:
   over any characteristic-zero field $K$ and for every $n \ge 2$, an explicit $K$-linearly
   independent $n$-tuple $p_0, \dots, p_{n-1} \in K(X)$ whose denominators all vanish at both $0$
   and $1$ and whose Wronskian equals $1$.
5. **Explicit witnesses (`RatFunc.wronskian_two_poles_counterexample_pair`,
   `RatFunc.wronskian_proper_pair_rat`, `RatFunc.wronskian_proper_pair_zmod2`)**:
   explicit $n = 2$ two-pole constant-Wronskian pair $f_1 = X^2 - X - 1 + X^{-1}$,
   $f_2 = -X^2 + X + 1 + (X - 1)^{-1}$ with $W(f_1, f_2) = C(-6)$, proper rational function
   witness over $\mathbb{Q}$, and characteristic-$2$ sharpness witness over $\mathbb{F}_2$.

## Main declarations

* `RatFunc.translationAut_C`, `RatFunc.translationAut_derivation`,
  `RatFunc.wronskian_comp_translationAut`, `RatFunc.wronskian_comp_translationAut_of_eq_C`:
  translation covariance of `RatFunc.derivation` and Wronskians.
* `RatFunc.derivation_laurentPolyAlgHom`, `RatFunc.wronskian_comp_laurentPolyAlgHom`:
  differential and Wronskian covariance of the canonical Laurent polynomial embedding
  `PaperLib.RatFunc.laurentPolyAlgHom`.
* `RatFunc.inftyOrder`, `RatFunc.inftyOrder_def`, `RatFunc.inftyOrder_zero`,
  `RatFunc.inftyOrder_eq_bot_iff`, `RatFunc.inftyOrder_of_ne_zero`, `RatFunc.inftyOrder_C`,
  `RatFunc.inftyOrder_one`, `RatFunc.inftyOrder_X`, `RatFunc.inftyOrder_neg`,
  `RatFunc.inftyOrder_div`, `RatFunc.inftyOrder_add_le`, `RatFunc.inftyOrder_mul`,
  `RatFunc.inftyOrder_mul_le`, `RatFunc.inftyOrder_derivation_le`,
  `RatFunc.inftyOrder_iterate_derivation_le`, `RatFunc.inftyOrder_wronskian_add_choose_le`:
  order at infinity and Wronskian degree bound.
* `RatFunc.wronskian_ne_C_of_natDegree_le`, `RatFunc.exists_C_eq_of_derivation_eq_zero`,
  `RatFunc.wronskian_ne_zero_iff`, `RatFunc.wronskian_ne_C_of_natDegree_le_of_linearIndependent`:
  impossibility of constant Wronskians for rational functions bounded at infinity.
* `RatFunc.exists_wronskian_eq_one_two_poles`: constructive existence of $K$-linearly independent
  $n$-tuples ($n \ge 2$) with poles at $0$ and $1$ and Wronskian $1$ in characteristic zero.
* `RatFunc.wronskian_two_poles_counterexample_pair`, `RatFunc.wronskian_proper_pair`,
  `RatFunc.wronskian_proper_pair_rat`, `RatFunc.wronskian_proper_pair_zmod2`: explicit $n = 2$
  witnesses and sharpness examples.

## References

* Carlos Hermoso, Juan Gerardo Alcázar, *Nonzero Constant Wronskians of Polynomials and Laurent
  Polynomials, and Geometric Consequences*, arXiv:2410.18867 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped LaurentPolynomial Polynomial

/-! ### Section 1: Translation covariance of `RatFunc.derivation` and Wronskians -/

namespace RatFunc

section TranslationCovariance

open TauCeti.RatFunc (translationAut translationAut_X)

variable {K : Type*} [Field K]

/-- Translation automorphisms fix constant rational functions. -/
theorem translationAut_C (b c : K) : translationAut b (C c) = C c := by
  rw [← algebraMap_eq_C, AlgEquiv.commutes]

private theorem translationAut_derivation_algebraMap (b : K) (p : K[X]) :
    derivation K (translationAut b (algebraMap K[X] (RatFunc K) p)) =
      translationAut b (derivation K (algebraMap K[X] (RatFunc K) p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | monomial n a =>
    rcases n with _ | n
    · simp only [Polynomial.monomial_zero_left, algebraMap_C, translationAut_C, derivation_C,
        map_zero]
    · rw [← Polynomial.C_mul_X_pow_eq_monomial, derivation_algebraMap,
        Polynomial.derivative_C_mul_X_pow]
      simp only [map_mul, map_pow, algebraMap_C, algebraMap_X, translationAut_C, translationAut_X]
      rw [(derivation K).leibniz, derivation_C, smul_zero, add_zero, smul_eq_mul,
        derivation_pow, map_add, derivation_X, derivation_C, add_zero, mul_one,
        Nat.add_sub_cancel, map_natCast (C (K := K))]
      ring

/-- Translation $X \mapsto X + b$ commutes with `RatFunc.derivation K` on all of $K(X)$. -/
theorem translationAut_derivation (b : K) (f : RatFunc K) :
    derivation K (translationAut b f) = translationAut b (derivation K f) := by
  conv_lhs => rw [← num_div_denom f]
  conv_rhs => rw [← num_div_denom f]
  rw [map_div₀, derivation_div, derivation_div, map_div₀, map_sub, map_mul, map_mul, map_pow,
    translationAut_derivation_algebraMap b f.num,
    translationAut_derivation_algebraMap b f.denom]

/-- Precomposing a tuple $f \in K(X)^n$ with `TauCeti.RatFunc.translationAut b` transforms its
Wronskian by `TauCeti.RatFunc.translationAut b`. -/
theorem wronskian_comp_translationAut (b : K) {n : ℕ} (f : Fin n → RatFunc K) :
    (derivation K).wronskian (translationAut b ∘ f) =
      translationAut b ((derivation K).wronskian f) :=
  ((derivation K).map_wronskian (derivation K) (translationAut b)
    (fun a ↦ (translationAut_derivation b a).symm) f).symm

/-- Constant Wronskians are invariant under precomposition with
`TauCeti.RatFunc.translationAut b`. -/
theorem wronskian_comp_translationAut_of_eq_C (b : K) {n : ℕ} {f : Fin n → RatFunc K} {c : K}
    (hw : (derivation K).wronskian f = C c) :
    (derivation K).wronskian (translationAut b ∘ f) = C c := by
  rw [wronskian_comp_translationAut, hw, translationAut_C]

end TranslationCovariance

end RatFunc

/-! ### Section 2: Differential covariance of `PaperLib.RatFunc.laurentPolyAlgHom` -/

namespace RatFunc

section LaurentEmbedding

open PaperLib.RatFunc

variable {K : Type*} [Field K]

private theorem derivation_zpow_X (m : ℤ) :
    derivation K ((X : RatFunc K) ^ m) =
      (m : RatFunc K) * (X : RatFunc K) ^ (m - 1) := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, derivation_pow, derivation_X, mul_one,
      Int.cast_natCast]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, Int.natCast_succ, add_sub_cancel_right, zpow_natCast]
  | negSucc n =>
    rw [Int.negSucc_eq, ← Int.natCast_succ, zpow_neg, zpow_natCast, derivation_inv,
      derivation_pow, derivation_X, mul_one, Nat.succ_sub_one]
    have hX : (X : RatFunc K) ≠ 0 := X_ne_zero
    rw [← neg_div, div_eq_mul_inv, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
      neg_mul, mul_assoc, ← zpow_add₀ hX]
    push_cast
    ring_nf

/-- `PaperLib.RatFunc.laurentPolyAlgHom` intertwines `LaurentPolynomial.derivative' K` with
`RatFunc.derivation K`. -/
theorem derivation_laurentPolyAlgHom (f : K[T;T⁻¹]) :
    derivation K (laurentPolyAlgHom K f) =
      laurentPolyAlgHom K (LaurentPolynomial.derivative' K f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, laurentPolyAlgHom_C, laurentPolyAlgHom_T, (derivation K).leibniz, derivation_C,
      smul_zero, add_zero, smul_eq_mul, derivation_zpow_X, LaurentPolynomial.derivative'_apply,
      LaurentPolynomial.derivative_C_mul_T, map_mul, laurentPolyAlgHom_C, laurentPolyAlgHom_T,
      map_mul, map_intCast (C (K := K))]
    ring

/-- `PaperLib.RatFunc.laurentPolyAlgHom` commutes with taking Wronskians. -/
theorem wronskian_comp_laurentPolyAlgHom {n : ℕ} (f : Fin n → K[T;T⁻¹]) :
    (derivation K).wronskian (laurentPolyAlgHom K ∘ f) =
      laurentPolyAlgHom K ((LaurentPolynomial.derivative' K).wronskian f) :=
  ((LaurentPolynomial.derivative' K).map_wronskian (derivation K) (laurentPolyAlgHom K)
    (fun a ↦ (derivation_laurentPolyAlgHom a).symm) f).symm

end LaurentEmbedding

end RatFunc

/-! ### Section 3: Order at infinity and bounded-at-infinity Wronskian obstruction -/

namespace RatFunc

section InftyOrder

variable {K : Type*} [Field K]

/-- Order at $\infty$ of a rational function $f \in K(X)$, taking values in
$\mathrm{WithBot}\,\mathbb{Z}$: $\mathrm{inftyOrder}(0) = \bot$ and
$\mathrm{inftyOrder}(f) = \deg(f.\mathrm{num}) - \deg(f.\mathrm{denom}) \in \mathbb{Z}$ for
$f \neq 0$. -/
noncomputable def inftyOrder (f : RatFunc K) : WithBot ℤ := by
  classical
  exact if f = 0 then ⊥ else (((f.num.natDegree : ℤ) - (f.denom.natDegree : ℤ)) : WithBot ℤ)

/-- Definitional unfolding of `RatFunc.inftyOrder`. -/
theorem inftyOrder_def (f : RatFunc K) :
    inftyOrder f =
      @ite (WithBot ℤ) (f = 0) (Classical.propDecidable (f = 0)) ⊥
        (((f.num.natDegree : ℤ) - (f.denom.natDegree : ℤ)) : WithBot ℤ) :=
  rfl

/-- The order at $\infty$ of $0 \in K(X)$ is $\bot$. -/
@[simp, grind =]
theorem inftyOrder_zero : inftyOrder (0 : RatFunc K) = ⊥ := by
  classical
  change (if (0 : RatFunc K) = 0 then (⊥ : WithBot ℤ) else _) = ⊥
  simp

/-- A rational function has order $\bot$ at $\infty$ if and only if it is $0$. -/
@[simp, grind =]
theorem inftyOrder_eq_bot_iff {f : RatFunc K} : inftyOrder f = ⊥ ↔ f = 0 := by
  classical
  change (if f = 0 then (⊥ : WithBot ℤ) else
    (((f.num.natDegree : ℤ) - (f.denom.natDegree : ℤ)) : WithBot ℤ)) = ⊥ ↔ f = 0
  split_ifs with hf
  · simp [hf]
  · simp [hf]

/-- Explicit formula for `RatFunc.inftyOrder` at a nonzero rational function $f \neq 0$. -/
theorem inftyOrder_of_ne_zero {f : RatFunc K} (hf : f ≠ 0) :
    inftyOrder f = ((f.num.natDegree : ℤ) - (f.denom.natDegree : ℤ)) := by
  classical
  change (if f = 0 then (⊥ : WithBot ℤ) else
    (((f.num.natDegree : ℤ) - (f.denom.natDegree : ℤ)) : WithBot ℤ)) = _
  rw [ite_eq_right_iff]
  intro h
  exact (hf h).elim

private theorem inftyOrder_of_ne_zero_eq_intDegree {f : RatFunc K} (hf : f ≠ 0) :
    inftyOrder f = (f.intDegree : WithBot ℤ) :=
  inftyOrder_of_ne_zero hf

/-- Every nonzero constant rational function $C(c)$ ($c \neq 0$) has order $0$ at $\infty$. -/
@[simp, grind =]
theorem inftyOrder_C {c : K} (hc : c ≠ 0) : inftyOrder (C c) = 0 := by
  have hc_ne : C c ≠ (0 : RatFunc K) := by
    rw [← algebraMap_C]
    exact algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)
  rw [inftyOrder_of_ne_zero_eq_intDegree hc_ne, intDegree_C, WithBot.coe_zero]

/-- The multiplicative identity $1 \in K(X)$ has order $0$ at $\infty$. -/
@[simp, grind =]
theorem inftyOrder_one : inftyOrder (1 : RatFunc K) = 0 := by
  simpa using inftyOrder_C (one_ne_zero (α := K))

/-- The indeterminate $X \in K(X)$ has order $1$ at $\infty$. -/
@[simp, grind =]
theorem inftyOrder_X : inftyOrder (X : RatFunc K) = 1 := by
  rw [inftyOrder_of_ne_zero_eq_intDegree X_ne_zero, intDegree_X, WithBot.coe_one]

/-- Negation preserves `RatFunc.inftyOrder`. -/
@[simp, grind =]
theorem inftyOrder_neg (f : RatFunc K) : inftyOrder (-f) = inftyOrder f := by
  by_cases hf : f = 0
  · subst hf
    simp
  · have hneg : -f ≠ 0 := neg_ne_zero.mpr hf
    rw [inftyOrder_of_ne_zero_eq_intDegree hf, inftyOrder_of_ne_zero_eq_intDegree hneg,
      intDegree_neg]

/-- Exact order at $\infty$ of a fraction $p / q$ of nonzero polynomials $p, q \in K[X]$. -/
theorem inftyOrder_div {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    inftyOrder (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      (p.natDegree : ℤ) - (q.natDegree : ℤ) := by
  have hp' : algebraMap K[X] (RatFunc K) p ≠ 0 := algebraMap_ne_zero hp
  have hq' : algebraMap K[X] (RatFunc K) q ≠ 0 := algebraMap_ne_zero hq
  rw [inftyOrder_of_ne_zero_eq_intDegree (div_ne_zero hp' hq'), intDegree_div hp' hq',
    intDegree_polynomial, intDegree_polynomial]

/-- Ultrametric inequality at $\infty$: $\mathrm{inftyOrder}(f + g) \le
\max(\mathrm{inftyOrder}(f), \mathrm{inftyOrder}(g))$. -/
theorem inftyOrder_add_le (f g : RatFunc K) :
    inftyOrder (f + g) ≤ max (inftyOrder f) (inftyOrder g) := by
  by_cases hfg : f + g = 0
  · rw [hfg, inftyOrder_zero]
    exact bot_le
  · by_cases hf : f = 0
    · subst hf
      simp
    · by_cases hg : g = 0
      · subst hg
        simp
      · rw [inftyOrder_of_ne_zero_eq_intDegree hfg, inftyOrder_of_ne_zero_eq_intDegree hf,
          inftyOrder_of_ne_zero_eq_intDegree hg, ← WithBot.coe_max, WithBot.coe_le_coe]
        exact intDegree_add_le hfg

/-- Multiplicativity of `RatFunc.inftyOrder`: $\mathrm{inftyOrder}(f g) =
\mathrm{inftyOrder}(f) + \mathrm{inftyOrder}(g)$. -/
theorem inftyOrder_mul (f g : RatFunc K) :
    inftyOrder (f * g) = inftyOrder f + inftyOrder g := by
  by_cases hf : f = 0
  · subst hf
    simp
  · by_cases hg : g = 0
    · subst hg
      simp
    · rw [inftyOrder_of_ne_zero_eq_intDegree (mul_ne_zero hf hg),
        inftyOrder_of_ne_zero_eq_intDegree hf, inftyOrder_of_ne_zero_eq_intDegree hg,
        ← WithBot.coe_add, WithBot.coe_inj]
      exact intDegree_mul hf hg

/-- Submultiplicativity inequality for `RatFunc.inftyOrder`. -/
theorem inftyOrder_mul_le (f g : RatFunc K) :
    inftyOrder (f * g) ≤ inftyOrder f + inftyOrder g :=
  (inftyOrder_mul f g).le

private lemma natDegree_ne_zero_of_derivative_ne_zero {u : K[X]}
    (hu : u.derivative ≠ 0) : u.natDegree ≠ 0 := by
  intro h0
  apply hu
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]

private lemma natDegree_deriv_cross_add_one_le {a b : K[X]}
    (hdiff : a.derivative * b - a * b.derivative ≠ 0) :
    (a.derivative * b - a * b.derivative).natDegree + 1 ≤ a.natDegree + b.natDegree := by
  have hmul_le (u v : K[X]) (hu : u.derivative ≠ 0) :
      (u.derivative * v).natDegree + 1 ≤ u.natDegree + v.natDegree := by
    have hlt : u.derivative.natDegree + 1 ≤ u.natDegree :=
      Polynomial.natDegree_derivative_lt (natDegree_ne_zero_of_derivative_ne_zero hu)
    exact (Nat.add_le_add_right Polynomial.natDegree_mul_le 1).trans (by omega)
  have hnot_both : ¬ (a.derivative = 0 ∧ b.derivative = 0) := by
    rintro ⟨ha0, hb0⟩
    apply hdiff
    rw [ha0, hb0, zero_mul, mul_zero, sub_self]
  have h1 : (a.derivative * b).natDegree + 1 ≤ a.natDegree + b.natDegree := by
    by_cases ha : a.derivative = 0
    · have hb : b.derivative ≠ 0 := fun hb0 ↦ hnot_both ⟨ha, hb0⟩
      have hb_deg : b.natDegree ≠ 0 := natDegree_ne_zero_of_derivative_ne_zero hb
      rw [ha, zero_mul, Polynomial.natDegree_zero]
      omega
    · exact hmul_le a b ha
  have h2 : (a * b.derivative).natDegree + 1 ≤ a.natDegree + b.natDegree := by
    by_cases hb : b.derivative = 0
    · have ha : a.derivative ≠ 0 := fun ha0 ↦ hnot_both ⟨ha0, hb⟩
      have ha_deg : a.natDegree ≠ 0 := natDegree_ne_zero_of_derivative_ne_zero ha
      rw [hb, mul_zero, Polynomial.natDegree_zero]
      omega
    · rw [mul_comm a b.derivative, add_comm a.natDegree b.natDegree]
      exact hmul_le b a hb
  have hsub := Polynomial.natDegree_sub_le (a.derivative * b) (a * b.derivative)
  omega

/-- Differentiation drops the order at $\infty$ by at least $1$:
$\mathrm{inftyOrder}(f') + 1 \le \mathrm{inftyOrder}(f)$ for every $f \in K(X)$. -/
theorem inftyOrder_derivation_le (f : RatFunc K) :
    inftyOrder (derivation K f) + 1 ≤ inftyOrder f := by
  by_cases hf : f = 0
  · subst hf
    simp
  · by_cases hdf : derivation K f = 0
    · rw [hdf, inftyOrder_zero, WithBot.bot_add]
      exact bot_le
    · set a : K[X] := f.num
      set b : K[X] := f.denom
      have hb : b ≠ 0 := f.denom_ne_zero
      have hdiv : derivation K f =
          algebraMap K[X] (RatFunc K) (a.derivative * b - a * b.derivative) /
            algebraMap K[X] (RatFunc K) (b ^ 2) := by
        conv_lhs => rw [← f.num_div_denom]
        rw [derivation_div, derivation_algebraMap, derivation_algebraMap, ← map_mul, ← map_mul,
          ← map_sub, ← map_pow]
      have hdiff : a.derivative * b - a * b.derivative ≠ 0 := by
        intro h0
        apply hdf
        rw [hdiv, h0, map_zero, zero_div]
      rw [hdiv, inftyOrder_div hdiff (pow_ne_zero 2 hb), inftyOrder_of_ne_zero hf,
        ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe, Polynomial.natDegree_pow]
      have hnat := natDegree_deriv_cross_add_one_le hdiff
      change ((a.derivative * b - a * b.derivative).natDegree : ℤ) -
          ((2 * b.natDegree : ℕ) : ℤ) + 1 ≤
        (a.natDegree : ℤ) - (b.natDegree : ℤ)
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      omega

/-- Iterating `RatFunc.derivation K` $k$ times drops the order at $\infty$ by at least $k$:
$\mathrm{inftyOrder}(f^{(k)}) + k \le \mathrm{inftyOrder}(f)$. -/
theorem inftyOrder_iterate_derivation_le (k : ℕ) (f : RatFunc K) :
    inftyOrder ((derivation K : RatFunc K → RatFunc K)^[k] f) + (k : ℤ) ≤ inftyOrder f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := inftyOrder_derivation_le ((derivation K : RatFunc K → RatFunc K)^[k] f)
    have hstep' :
        inftyOrder (derivation K ((derivation K : RatFunc K → RatFunc K)^[k] f)) + 1 + (k : ℤ) ≤
          inftyOrder ((derivation K : RatFunc K → RatFunc K)^[k] f) + (k : ℤ) := by
      gcongr
    have hcast :
        inftyOrder (derivation K ((derivation K : RatFunc K → RatFunc K)^[k] f)) +
            ((k + 1 : ℕ) : ℤ) =
          inftyOrder (derivation K ((derivation K : RatFunc K → RatFunc K)^[k] f)) + 1 +
            (k : ℤ) := by
      rw [add_assoc, ← WithBot.coe_one, ← WithBot.coe_add]
      congr 2
      omega
    rw [hcast]
    exact hstep'.trans ih

private lemma withBot_add_coe_le_iff {x B : WithBot ℤ} {c : ℤ} :
    x + (c : WithBot ℤ) ≤ B ↔ x ≤ B + ((-c : ℤ) : WithBot ℤ) := by
  cases x with
  | bot => simp
  | coe a =>
    cases B with
    | bot => simp
    | coe b => simp [← WithBot.coe_add]

private theorem inftyOrder_sum_le {ι : Type*} (s : Finset ι) (g : ι → RatFunc K)
    (B : WithBot ℤ) (hg : ∀ i ∈ s, inftyOrder (g i) ≤ B) :
    inftyOrder (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (inftyOrder_add_le _ _).trans
      (max_le (hg a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

private theorem inftyOrder_prod {ι : Type*} (s : Finset ι) (g : ι → RatFunc K) :
    inftyOrder (∏ i ∈ s, g i) = ∑ i ∈ s, inftyOrder (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, inftyOrder_mul, ih]

private theorem inftyOrder_zsmul_units (u : ℤˣ) (f : RatFunc K) :
    inftyOrder (u • f) = inftyOrder f := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp

private lemma sum_withBot_coe_nat {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    (∑ i ∈ s, ((g i : ℤ) : WithBot ℤ)) = ((∑ i ∈ s, g i : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← WithBot.coe_add]
    congr 1

/-- Wronskian order-at-infinity bound: for every $n$-tuple $f \in K(X)^n$,
$\mathrm{inftyOrder}(W(f)) + \binom{n}{2} \le \sum_{j=0}^{n-1} \mathrm{inftyOrder}(f_j)$. -/
theorem inftyOrder_wronskian_add_choose_le {n : ℕ} (f : Fin n → RatFunc K) :
    inftyOrder ((derivation K).wronskian f) + (n.choose 2 : ℤ) ≤
      ∑ j : Fin n, inftyOrder (f j) := by
  rw [Derivation.wronskian_def, Matrix.det_apply, withBot_add_coe_le_iff]
  refine inftyOrder_sum_le Finset.univ _ _ fun σ _ ↦ ?_
  rw [← withBot_add_coe_le_iff, inftyOrder_zsmul_units, inftyOrder_prod]
  have hchoose : (n.choose 2 : ℤ) = ∑ j : Fin n, (((σ j).val : ℤ) : WithBot ℤ) := by
    rw [sum_withBot_coe_nat]
    congr 1
    rw [Equiv.sum_comp σ (fun i : Fin n ↦ i.val),
      Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) n, Finset.sum_range_id, Nat.choose_two_right]
  rw [hchoose, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ inftyOrder_iterate_derivation_le (σ j).val (f j)

/-- For $n \ge 2$, any $n$-tuple $f \in K(X)^n$ bounded at $\infty$
($\deg f_j.\mathrm{num} \le \deg f_j.\mathrm{denom}$ for all $j$) has Wronskian distinct from every
nonzero constant $C(c)$ ($c \neq 0$), in arbitrary characteristic. -/
theorem wronskian_ne_C_of_natDegree_le {n : ℕ} (hn : 2 ≤ n) (f : Fin n → RatFunc K)
    (hdeg : ∀ j : Fin n, (f j).num.natDegree ≤ (f j).denom.natDegree)
    {c : K} (hc : c ≠ 0) :
    (derivation K).wronskian f ≠ C c := by
  intro hw
  have hle_zero : ∀ j : Fin n, inftyOrder (f j) ≤ 0 := fun j ↦ by
    by_cases hj : f j = 0
    · rw [hj, inftyOrder_zero]
      exact bot_le
    · rw [inftyOrder_of_ne_zero hj, ← WithBot.coe_zero, WithBot.coe_le_coe]
      have h := hdeg j
      omega
  have hsum_le : ∑ j : Fin n, inftyOrder (f j) ≤ 0 := by
    calc
      ∑ j : Fin n, inftyOrder (f j) ≤ ∑ _j : Fin n, (0 : WithBot ℤ) :=
        Finset.sum_le_sum fun j _ ↦ hle_zero j
      _ = 0 := by simp
  have hbound := (inftyOrder_wronskian_add_choose_le f).trans hsum_le
  rw [hw, inftyOrder_C hc, zero_add, ← WithBot.coe_zero, WithBot.coe_le_coe] at hbound
  have hpos : 0 < n.choose 2 := Nat.choose_pos hn
  omega

section CharZeroObstruction

variable [CharZero K]

/-- Over a field $K$ of characteristic zero, every element of $K(X)$ annihilated by
`RatFunc.derivation K` is a constant $C(c)$. -/
theorem exists_C_eq_of_derivation_eq_zero {f : RatFunc K} (hf : derivation K f = 0) :
    ∃ c : K, C c = f := by
  rw [derivation_def] at hf
  obtain ⟨c, hc⟩ := Polynomial.exists_C_eq_of_isFractionRing_derivative'_eq_zero hf
  exact ⟨c, by rwa [← algebraMap_eq_C]⟩

/-- Over a field $K$ of characteristic zero, the Wronskian of $f \in K(X)^n$ with respect to
`RatFunc.derivation K` is nonzero if and only if $f$ is $K$-linearly independent. -/
theorem wronskian_ne_zero_iff {n : ℕ} (f : Fin n → RatFunc K) :
    (derivation K).wronskian f ≠ 0 ↔ LinearIndependent K f :=
  (derivation K).wronskian_ne_zero_iff (fun _ hy ↦ exists_C_eq_of_derivation_eq_zero hy) f

/-- Over a field $K$ of characteristic zero, for any $n \ge 2$, the Wronskian of a $K$-linearly
independent $n$-tuple $f \in K(X)^n$ bounded at $\infty$ ($\deg f_j.\mathrm{num} \le
\deg f_j.\mathrm{denom}$) is never equal to any constant $C(c)$ ($c \in K$). -/
theorem wronskian_ne_C_of_natDegree_le_of_linearIndependent {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → RatFunc K) (hlin : LinearIndependent K f)
    (hdeg : ∀ j : Fin n, (f j).num.natDegree ≤ (f j).denom.natDegree) (c : K) :
    (derivation K).wronskian f ≠ C c := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero]
    exact (wronskian_ne_zero_iff f).mpr hlin
  · exact wronskian_ne_C_of_natDegree_le hn f hdeg hc

end CharZeroObstruction

end InftyOrder

end RatFunc

/-! ### Section 4: Constructive multi-pole constant-Wronskian families for all `n ≥ 2` -/

namespace RatFunc

section ConstructiveMultiPole

private noncomputable def wronskianPolySeq {K : Type*} [Field K] [CharZero K] (g : K[X]) (n : ℕ) :
    (m : ℕ) → Fin m → K[X]
  | 0 => Fin.elim0
  | m + 1 =>
    fun j ↦ g ^ n *
      @Fin.cons m (fun _ ↦ K[X]) (1 : K[X])
        (fun i ↦ PaperLib.Polynomial.antideriv (wronskianPolySeq g n m i)) j

private lemma add_mul_succ_div_two (m : ℕ) :
    (m + 1) + m * (m + 1) / 2 = (m + 1) * (m + 2) / 2 := by
  have h1 : (m * (m + 1) + 2 * (m + 1)) / 2 = m * (m + 1) / 2 + 2 * (m + 1) / 2 :=
    Nat.add_div_of_dvd_left (dvd_mul_right 2 (m + 1))
  rw [Nat.mul_div_cancel_left (m + 1) (by decide)] at h1
  rw [add_comm (m + 1), ← h1]
  congr 1
  ring

private theorem wronskian_wronskianPolySeq {K : Type*} [Field K] [CharZero K]
    (g : K[X]) (n m : ℕ) :
    (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian (wronskianPolySeq g n m) =
      g ^ (n * (m * (m + 1) / 2)) := by
  let Dpoly : Derivation K K[X] K[X] := Polynomial.derivative'
  induction m with
  | zero =>
    simp [wronskianPolySeq]
  | succ m ih =>
    change Dpoly.wronskian
        (fun j ↦ g ^ n *
          @Fin.cons m (fun _ ↦ K[X]) (1 : K[X])
            (fun i ↦ PaperLib.Polynomial.antideriv (wronskianPolySeq g n m i)) j) =
      g ^ (n * ((m + 1) * (m + 1 + 1) / 2))
    rw [Dpoly.wronskian_mul_left, Dpoly.wronskian_cons_one]
    have hcomp :
        (Dpoly ∘ fun i : Fin m ↦ PaperLib.Polynomial.antideriv (wronskianPolySeq g n m i)) =
          wronskianPolySeq g n m := by
      funext i
      exact PaperLib.Polynomial.derivative_antideriv (wronskianPolySeq g n m i)
    rw [hcomp, ih, ← pow_mul, ← pow_add, ← mul_add, add_mul_succ_div_two]

private lemma denom_isRoot_of_dvd_of_eval_ne_zero {K : Type*} [Field K]
    {numPoly denPoly : K[X]} (hden : denPoly ≠ 0) {r : K}
    (hdvd : Polynomial.X - Polynomial.C r ∣ denPoly) (hnum : numPoly.eval r ≠ 0) :
    (algebraMap K[X] (RatFunc K) numPoly /
      algebraMap K[X] (RatFunc K) denPoly).denom.IsRoot r := by
  set f := algebraMap K[X] (RatFunc K) numPoly / algebraMap K[X] (RatFunc K) denPoly
  have hcross : f.num * denPoly = numPoly * f.denom := (num_mul_eq_mul_denom_iff hden).2 rfl
  have hprime : Prime (Polynomial.X - Polynomial.C r) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (Polynomial.irreducible_X_sub_C r)
  have hdvd_prod : Polynomial.X - Polynomial.C r ∣ numPoly * f.denom :=
    hcross ▸ dvd_mul_of_dvd_right hdvd f.num
  have hnot_dvd : ¬ Polynomial.X - Polynomial.C r ∣ numPoly := by
    rwa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
  have hdvd_denom : Polynomial.X - Polynomial.C r ∣ f.denom :=
    (hprime.dvd_mul.mp hdvd_prod).resolve_left hnot_dvd
  exact Polynomial.dvd_iff_isRoot.mp hdvd_denom

/-- Over any field $K$ of characteristic zero and for every integer $n \ge 2$, there exists a
$K$-linearly independent $n$-tuple $p \in K(X)^n$ whose reduced denominators all vanish at both
$0$ and $1$ and whose Wronskian equals $1$. -/
theorem exists_wronskian_eq_one_two_poles {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : Fin n → RatFunc K,
      LinearIndependent K p ∧
      (∀ i : Fin n, (p i).denom.IsRoot 0 ∧ (p i).denom.IsRoot 1) ∧
      (derivation K).wronskian p = 1 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 1 ≤ m := by omega
  let g : K[X] := Polynomial.X * (Polynomial.X - 1)
  let M : Fin m → K[X] := wronskianPolySeq g (m + 1) m
  let k : ℕ := m * (m + 1) / 2
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
  let D : K[X] := g ^ k
  let I : Fin m → K[X] := fun i ↦ PaperLib.Polynomial.antideriv (M i)
  let c : Fin m → K := fun i ↦ if 1 + (I i).eval 1 = 0 then 2 else 1
  let N : Fin (m + 1) → K[X] := Fin.cons 1 (fun i ↦ Polynomial.C (c i) + I i)
  let p : Fin (m + 1) → RatFunc K :=
    fun j ↦ algebraMap K[X] (RatFunc K) (N j) / algebraMap K[X] (RatFunc K) D
  have hWN : (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian N = D ^ (m + 1) := by
    rw [Derivation.wronskian_cons_one]
    have hcomp :
        ((Polynomial.derivative' : Derivation K K[X] K[X]) ∘
          fun i : Fin m ↦ Polynomial.C (c i) + I i) = M := by
      ext i
      simp [I, PaperLib.Polynomial.derivative_antideriv]
    rw [hcomp, wronskian_wronskianPolySeq g (m + 1) m, ← pow_mul, mul_comm (m + 1) k]
  have hg_ne : g ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1)
  have hD_ne : D ≠ 0 := pow_ne_zero k hg_ne
  have hD_rat : algebraMap K[X] (RatFunc K) D ≠ 0 := algebraMap_ne_zero hD_ne
  have hp_eq :
      p = fun j ↦ (algebraMap K[X] (RatFunc K) D)⁻¹ * algebraMap K[X] (RatFunc K) (N j) := by
    ext j
    dsimp [p]
    rw [div_eq_inv_mul]
  have hWp : (derivation K).wronskian p = 1 := by
    rw [hp_eq, Derivation.wronskian_mul_left]
    have hmap :
        (derivation K).wronskian (fun j ↦ algebraMap K[X] (RatFunc K) (N j)) =
          algebraMap K[X] (RatFunc K)
            ((Polynomial.derivative' : Derivation K K[X] K[X]).wronskian N) :=
      ((Polynomial.derivative' : Derivation K K[X] K[X]).map_wronskian (derivation K)
        (algebraMap K[X] (RatFunc K)) (fun a ↦ (derivation_algebraMap a).symm) N).symm
    simp only [hmap, hWN, D, map_pow]
    rw [← mul_pow, inv_mul_cancel₀ (pow_ne_zero k (algebraMap_ne_zero hg_ne)), one_pow]
  have hlin : LinearIndependent K p :=
    (derivation K).linearIndependent_of_wronskian_ne_zero (hWp ▸ one_ne_zero)
  have hN0 : ∀ j : Fin (m + 1), (N j).eval 0 ≠ 0 := by
    refine Fin.cases (by simp [N]) (fun i ↦ ?_)
    simp only [N, Fin.cons_succ, Polynomial.eval_add, Polynomial.eval_C, I,
      PaperLib.Polynomial.eval_zero_antideriv, add_zero, c]
    split_ifs <;> norm_num
  have hN1 : ∀ j : Fin (m + 1), (N j).eval 1 ≠ 0 := by
    refine Fin.cases (by simp [N]) (fun i ↦ ?_)
    simp only [N, Fin.cons_succ, Polynomial.eval_add, Polynomial.eval_C, c]
    split_ifs with h
    · intro h2
      have h1 : (1 : K) = 0 := by linear_combination h2 - h
      exact one_ne_zero h1
    · exact h
  have hgD : g ∣ D := ⟨g ^ (k - 1), by rw [← pow_succ', Nat.sub_add_cancel hk]⟩
  have hX0_dvd : Polynomial.X - Polynomial.C 0 ∣ D := by
    rw [map_zero, sub_zero]
    exact dvd_trans (dvd_mul_right Polynomial.X (Polynomial.X - 1)) hgD
  have hX1_dvd : Polynomial.X - Polynomial.C 1 ∣ D := by
    rw [map_one]
    exact dvd_trans (dvd_mul_left (Polynomial.X - 1) Polynomial.X) hgD
  refine ⟨p, hlin, fun j ↦ ⟨?_, ?_⟩, hWp⟩
  · exact denom_isRoot_of_dvd_of_eval_ne_zero hD_ne hX0_dvd (hN0 j)
  · exact denom_isRoot_of_dvd_of_eval_ne_zero hD_ne hX1_dvd (hN1 j)

end ConstructiveMultiPole

end RatFunc

/-! ### Section 5: Concrete two-pole constant-Wronskian witnesses and sharpness -/

namespace RatFunc

section Witnesses

private lemma natDegree_one_div_poly_le {K : Type*} [Field K] {q : K[X]} (hq : q ≠ 0) :
    (1 / algebraMap K[X] (RatFunc K) q).num.natDegree ≤
      (1 / algebraMap K[X] (RatFunc K) q).denom.natDegree := by
  rw [← map_one (algebraMap K[X] (RatFunc K))]
  have hdvd := num_div_dvd (1 : K[X]) hq
  have h0 : (algebraMap K[X] (RatFunc K) 1 / algebraMap K[X] (RatFunc K) q).num.natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd)
  rw [h0]
  exact Nat.zero_le _

/-- Concrete two-pole constant-Wronskian pair in $K(X)$ ($\mathrm{char}(K) = 0$):
$f_1 = X^2 - X - 1 + X^{-1}$ and $f_2 = -X^2 + X + 1 + (X - 1)^{-1}$ satisfy
$W(f_1, f_2) = C(-6)$. -/
theorem wronskian_two_poles_counterexample_pair {K : Type*} [Field K] [CharZero K] :
    (derivation K).wronskian
      ![(X : RatFunc K) ^ 2 - X - 1 + X⁻¹, -(X : RatFunc K) ^ 2 + X + 1 + (X - 1)⁻¹] =
      C (-6) := by
  have hX : (X : RatFunc K) ≠ 0 := X_ne_zero
  have hX1 : (X : RatFunc K) - 1 ≠ 0 := by
    rw [← algebraMap_X, ← map_one (algebraMap K[X] (RatFunc K)), ← map_sub]
    exact algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero 1)
  have hd1 :
      derivation K ((X : RatFunc K) ^ 2 - X - 1 + X⁻¹) =
        2 * (X : RatFunc K) - 1 - 1 / X ^ 2 := by
    rw [map_add, map_sub, map_sub, derivation_pow, derivation_X,
      (derivation K).map_one_eq_zero, derivation_inv, derivation_X]
    simp only [Nat.cast_ofNat, mul_one, sub_zero]
    ring
  have hd2 :
      derivation K (-(X : RatFunc K) ^ 2 + X + 1 + (X - 1)⁻¹) =
        -(2 * (X : RatFunc K)) + 1 - 1 / (X - 1) ^ 2 := by
    rw [map_add, map_add, map_add, map_neg, derivation_pow, derivation_X,
      (derivation K).map_one_eq_zero, derivation_inv, map_sub, derivation_X,
      (derivation K).map_one_eq_zero, sub_zero]
    simp only [Nat.cast_ofNat, mul_one, add_zero]
    ring
  rw [Derivation.wronskian_pair, hd1, hd2, map_neg, map_ofNat]
  field_simp
  ring

/-- Proper rational function witness over any characteristic-zero field $K$:
$g_1 = 1 / X$ and $g_2 = 1 / (X - 1)$ are $K$-linearly independent with bounded order at $\infty$,
so their Wronskian is never constant ($W(g_1, g_2) = -1 / (X^2 (X - 1)^2) \neq C(c)$ for all
$c \in K$). -/
theorem wronskian_proper_pair {K : Type*} [Field K] [CharZero K] :
    LinearIndependent K ![(1 : RatFunc K) / X, 1 / (X - 1)] ∧
      (∀ c : K,
        (derivation K).wronskian ![(1 : RatFunc K) / X, 1 / (X - 1)] ≠ C c) ∧
      (derivation K).wronskian ![(1 : RatFunc K) / X, 1 / (X - 1)] =
        (-1 : RatFunc K) / (X ^ 2 * (X - 1) ^ 2) := by
  have hX : (X : RatFunc K) ≠ 0 := X_ne_zero
  have hX1 : (X : RatFunc K) - 1 ≠ 0 := by
    rw [← algebraMap_X, ← map_one (algebraMap K[X] (RatFunc K)), ← map_sub]
    exact algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero 1)
  have hw :
      (derivation K).wronskian ![(1 : RatFunc K) / X, 1 / (X - 1)] =
        (-1 : RatFunc K) / (X ^ 2 * (X - 1) ^ 2) := by
    rw [Derivation.wronskian_pair]
    simp only [one_div, derivation_inv, derivation_X, map_sub,
      (derivation K).map_one_eq_zero, sub_zero]
    field_simp
    ring
  have hw_ne : (derivation K).wronskian ![(1 : RatFunc K) / X, 1 / (X - 1)] ≠ 0 := by
    rw [hw]
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero)
      (mul_ne_zero (pow_ne_zero 2 hX) (pow_ne_zero 2 hX1))
  have hlin : LinearIndependent K ![(1 : RatFunc K) / X, 1 / (X - 1)] :=
    (derivation K).linearIndependent_of_wronskian_ne_zero hw_ne
  have hdeg : ∀ j : Fin 2,
      (![(1 : RatFunc K) / X, 1 / (X - 1)] j).num.natDegree ≤
        (![(1 : RatFunc K) / X, 1 / (X - 1)] j).denom.natDegree := by
    intro j
    fin_cases j
    · dsimp only
      rw [← algebraMap_X]
      exact natDegree_one_div_poly_le Polynomial.X_ne_zero
    · dsimp only
      have hsub :
          (X : RatFunc K) - 1 = algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C 1) := by
        simp
      rw [hsub]
      exact natDegree_one_div_poly_le (Polynomial.X_sub_C_ne_zero (1 : K))
  exact ⟨hlin, wronskian_ne_C_of_natDegree_le_of_linearIndependent le_rfl _ hlin hdeg, hw⟩

/-- Specialization of `RatFunc.wronskian_proper_pair` to $\mathbb{Q}$: $1 / X$ and $1 / (X - 1)$
are $\mathbb{Q}$-linearly independent with bounded order at $\infty$ and non-constant Wronskian. -/
theorem wronskian_proper_pair_rat :
    LinearIndependent ℚ ![(1 : RatFunc ℚ) / X, 1 / (X - 1)] ∧
      (∀ c : ℚ,
        @Derivation.wronskian ℚ (RatFunc ℚ) _ _ (instAlgebraOfPolynomial ℚ ℚ) (derivation ℚ) 2
          ![(1 : RatFunc ℚ) / X, 1 / (X - 1)] ≠ C c) ∧
      @Derivation.wronskian ℚ (RatFunc ℚ) _ _ (instAlgebraOfPolynomial ℚ ℚ) (derivation ℚ) 2
          ![(1 : RatFunc ℚ) / X, 1 / (X - 1)] =
        (-1 : RatFunc ℚ) / (X ^ 2 * (X - 1) ^ 2) := by
  obtain ⟨hlin, hne, hw⟩ := wronskian_proper_pair (K := ℚ)
  have halg : (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) = instAlgebraOfPolynomial ℚ ℚ :=
    Algebra.algebra_ext _ _ fun r ↦ (map_ratCast (C (K := ℚ)) r).symm
  refine ⟨?_, hne, hw⟩
  convert hlin

/-- Positive-characteristic sharpness witness over $\mathbb{F}_2 = \mathrm{ZMod}\,2$: the pair
$![1, 1 / X^2] \in \mathbb{F}_2(X)^2$ is $\mathbb{F}_2$-linearly independent and bounded at
$\infty$, yet its Wronskian vanishes ($W(1, 1 / X^2) = 0 = C(0)$), showing that `[CharZero K]` is
necessary for `c = 0` in `RatFunc.wronskian_ne_C_of_natDegree_le_of_linearIndependent`. -/
theorem wronskian_proper_pair_zmod2 :
    LinearIndependent (ZMod 2) ![(1 : RatFunc (ZMod 2)), 1 / X ^ 2] ∧
      (∀ j : Fin 2,
        (![(1 : RatFunc (ZMod 2)), 1 / X ^ 2] j).num.natDegree ≤
          (![(1 : RatFunc (ZMod 2)), 1 / X ^ 2] j).denom.natDegree) ∧
      (derivation (ZMod 2)).wronskian ![(1 : RatFunc (ZMod 2)), 1 / X ^ 2] = C 0 := by
  have hX : (X : RatFunc (ZMod 2)) ≠ 0 := X_ne_zero
  have hd_X2 : derivation (ZMod 2) ((X : RatFunc (ZMod 2)) ^ 2) = 0 := by
    rw [derivation_pow, derivation_X, mul_one]
    have h2 : ((2 : ℕ) : RatFunc (ZMod 2)) = 0 := by
      rw [← map_natCast (C (K := ZMod 2))]
      have hz : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [hz, map_zero]
    change ((2 : ℕ) : RatFunc (ZMod 2)) * X ^ (2 - 1) = 0
    rw [h2, zero_mul]
  have hw : (derivation (ZMod 2)).wronskian ![(1 : RatFunc (ZMod 2)), 1 / X ^ 2] = C 0 := by
    rw [Derivation.wronskian_pair, (derivation (ZMod 2)).map_one_eq_zero, mul_zero, sub_zero,
      one_div, derivation_inv, hd_X2, zero_div, neg_zero, mul_zero, map_zero]
  have hlin : LinearIndependent (ZMod 2) ![(1 : RatFunc (ZMod 2)), 1 / X ^ 2] := by
    classical
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have hmul : (a 0 • (1 : RatFunc (ZMod 2)) + a 1 • (1 / X ^ 2)) * X ^ 2 = 0 := by
      have h0 : a 0 • (1 : RatFunc (ZMod 2)) + a 1 • (1 / X ^ 2) = 0 := by
        simpa [Fin.sum_univ_two] using ha
      rw [h0, zero_mul]
    have hpoly : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2))
        (Polynomial.C (a 0) * Polynomial.X ^ 2 + Polynomial.C (a 1)) = 0 := by
      rw [map_add, map_mul, map_pow, algebraMap_C, algebraMap_C, algebraMap_X]
      rw [smul_eq_C_mul, smul_eq_C_mul, mul_one, add_mul, mul_assoc, one_div,
        inv_mul_cancel₀ (pow_ne_zero 2 hX), mul_one] at hmul
      exact hmul
    have hp0 : Polynomial.C (a 0) * Polynomial.X ^ 2 + Polynomial.C (a 1) = 0 :=
      algebraMap_injective (ZMod 2) (hpoly.trans (map_zero _).symm)
    fin_cases j
    · simpa using congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) hp0
    · simpa using congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hp0
  have hdeg : ∀ j : Fin 2,
      (![(1 : RatFunc (ZMod 2)), 1 / X ^ 2] j).num.natDegree ≤
        (![(1 : RatFunc (ZMod 2)), 1 / X ^ 2] j).denom.natDegree := by
    intro j
    fin_cases j
    · simp
    · dsimp only
      rw [← algebraMap_X, ← map_pow]
      exact natDegree_one_div_poly_le (pow_ne_zero 2 Polynomial.X_ne_zero)
  exact ⟨hlin, hdeg, hw⟩

end Witnesses

end RatFunc
