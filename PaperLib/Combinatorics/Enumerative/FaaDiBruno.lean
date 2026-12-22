module

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.Bernoulli

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Univariate Faà di Bruno Formula, Bell Polynomials, and Bernoulli Identities

This module extends `PaperLib.Combinatorics.Enumerative.ExponentialBell` with three core
results on incomplete (exponential partial) Bell polynomials `Combinatorics.incompleteBellPoly`:

1. **Double homogeneity and reciprocal-shifted evaluation**: the combined scaling law
   $B_{n, k}(a b^m x_m) = a^k b^n B_{n, k}(x)$ and the closed-form alternating binomial-Stirling
   evaluation
   $$B_{n, k}\!\left(\frac{1}{2}, \frac{1}{3}, \dots\right)
     = \frac{n!}{(n + k)!} \sum_{l = 0}^{k} (-1)^{k - l} \binom{n + k}{k - l}
       \genfrac{\{}{\}}{0pt}{}{n + l}{l}$$
   over arbitrary commutative rings $R$ (for double homogeneity) and commutative
   $\mathbb{Q}$-algebras $R$ (for the reciprocal-shifted evaluation).
2. **Univariate Faà di Bruno formula**: the derivative identity
   $\frac{\mathrm{d}}{\mathrm{d}t} B_{n, k}(g'(t), g''(t), \dots)
     = B_{n + 1, k}(g'(t), \dots) - g'(t) B_{n, k - 1}(g'(t), \dots)$
   and the $n$-th derivative of a composition
   $$(f \circ g)^{(n)}(v) = \sum_{k = 0}^{n} f^{(k)}(g(v))\, B_{n, k}(g'(v), g''(v), \dots)$$
   over any nontrivially normed field $\mathbb{k}$ and over $\mathbb{R}$.
3. **Explicit Bernoulli--Stirling identities**: the closed-form expressions
   $$B_n = \sum_{i = 0}^{n} (-1)^i \frac{\binom{n + 1}{i + 1}}{\binom{n + i}{i}}
     \genfrac{\{}{\}}{0pt}{}{n + i}{i}$$
   and
   $$B_{j + 1} = (j + 1)!\, (j + 2)! \sum_{q = 0}^{j + 1} \frac{(-1)^q}{q + 1}
     \frac{\genfrac{\{}{\}}{0pt}{}{j + q + 1}{q}}{(j + 1 - q)!\, (j + q + 1)!}.$$

## Main declarations

- `Combinatorics.incompleteBellPoly_mul_pow_mul`: double homogeneity
  $B_{n, k}(a b^m x_m) = a^k b^n B_{n, k}(x)$.
- `Combinatorics.incompleteBellPoly_inv_add_one`: closed-form evaluation of
  `Combinatorics.incompleteBellPoly` at $x_m = 1 / (m + 1)$.
- `Combinatorics.hasDerivAt_incompleteBellPoly_iteratedDeriv`,
  `Combinatorics.iteratedDeriv_comp_eq_sum_incompleteBellPoly_of_normedField`,
  `Combinatorics.iteratedDeriv_comp_eq_sum_incompleteBellPoly`: derivative identity along iterated
  derivatives and the univariate Faà di Bruno formula over nontrivially normed fields and
  $\mathbb{R}$.
- `Combinatorics.bernoulli_eq_sum_stirlingSecond`,
  `Combinatorics.bernoulli_succ_eq_factorial_mul_sum_stirlingSecond`: explicit Bernoulli--Stirling
  formulas.

## References

- L. Comtet, *Advanced Combinatorics*, Springer, 1974.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge Univ. Press, 1999.
- W. P. Johnson, *The curious history of Faà di Bruno's formula*, Amer. Math. Monthly **109**
  (2002), 217–234.
- A. D. D. Craik, *Prehistory of Faà di Bruno's formula*, Amer. Math. Monthly **112** (2005),
  119–130.
-/

public section

open Finset
open scoped Topology ContDiff

namespace Combinatorics

/-! ### Double homogeneity and reciprocal-shifted Bell polynomial evaluation -/

section ReciprocalShifted

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- Double homogeneity of incomplete exponential Bell polynomials:
$B_{n, k}(a b^m x_m) = a^k b^n B_{n, k}(x)$. -/
theorem incompleteBellPoly_mul_pow_mul (n k : ℕ) (a b : R) (x : ℕ → R) :
    incompleteBellPoly n k (fun m ↦ a * b ^ m * x m) =
      a ^ k * b ^ n * incompleteBellPoly n k x := by
  have hrew : incompleteBellPoly n k (fun m ↦ a * b ^ m * x m) =
      incompleteBellPoly n k (fun m ↦ a * (b ^ m * x m)) :=
    incompleteBellPoly_congr fun m _ _ ↦ by ring
  rw [hrew, incompleteBellPoly_smul, incompleteBellPoly_pow_mul, mul_assoc]

private noncomputable def invSuccSeries : PowerSeries ℚ :=
  PowerSeries.expGenSeries fun m : ℕ ↦ 1 / ((m : ℚ) + 1)

private lemma coeff_invSuccSeries_ne_zero {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.coeff m invSuccSeries = 1 / ((m + 1).factorial : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [invSuccSeries, PowerSeries.coeff_expGenSeries_succ, Nat.factorial_succ (k + 1)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_succ]
  push_cast
  have hkf : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
  field_simp [hkf]

private lemma X_mul_invSuccSeries :
    PowerSeries.X * invSuccSeries = PowerSeries.exp ℚ - 1 - PowerSeries.X := by
  ext n
  rcases n with _ | _ | n
  · simp [invSuccSeries]
  · simp [invSuccSeries]
  · rw [PowerSeries.coeff_succ_X_mul, coeff_invSuccSeries_ne_zero (Nat.succ_ne_zero n)]
    simp [PowerSeries.coeff_exp, PowerSeries.coeff_X]

private lemma choose_mul_factorial_rat {a b : ℕ} (h : b ≤ a) :
    (a.choose b : ℚ) * (b.factorial : ℚ) * ((a - b).factorial : ℚ) = (a.factorial : ℚ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private lemma inv_add_one_choose_mul_factorial (n k l : ℕ) (hl : l ≤ k) :
    (n.factorial : ℚ) / ((k.factorial : ℚ) * ((n + l).factorial : ℚ)) *
        ((k.choose l : ℚ) * (l.factorial : ℚ)) =
      (n.factorial : ℚ) / ((n + k).factorial : ℚ) * ((n + k).choose (k - l) : ℚ) := by
  have hk_ch := choose_mul_factorial_rat hl
  have hnk_ch := choose_mul_factorial_rat (show k - l ≤ n + k by omega)
  rw [show n + k - (k - l) = n + l by omega] at hnk_ch
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hklf : ((k - l).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnlf : ((n + l).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnkf : ((n + k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hkf, hklf, hnlf, hnkf]
  calc
    (k.choose l : ℚ) * (l.factorial : ℚ) * ((n + k).factorial : ℚ)
        = (k.choose l : ℚ) * (l.factorial : ℚ) *
            (((n + k).choose (k - l) : ℚ) * ((k - l).factorial : ℚ) *
              ((n + l).factorial : ℚ)) := by rw [hnk_ch]
    _ = ((k.choose l : ℚ) * (l.factorial : ℚ) * ((k - l).factorial : ℚ)) *
            ((n + k).choose (k - l) : ℚ) * ((n + l).factorial : ℚ) := by ring
    _ = (k.factorial : ℚ) * ((n + k).choose (k - l) : ℚ) * ((n + l).factorial : ℚ) := by
          rw [hk_ch]
    _ = (k.factorial : ℚ) * ((n + l).factorial : ℚ) * ((n + k).choose (k - l) : ℚ) := by ring

/-- Explicit closed-form evaluation of `incompleteBellPoly` at the reciprocal-shifted sequence
$x_m = 1 / (m + 1)$ over any commutative $\mathbb{Q}$-algebra $R$:
$$B_{n, k}\!\left(\frac{1}{2}, \frac{1}{3}, \dots\right)
  = \frac{n!}{(n + k)!} \sum_{l=0}^{k} (-1)^{k - l} \binom{n + k}{k - l}
    \genfrac{\{}{\}}{0pt}{}{n + l}{l}.$$ -/
theorem incompleteBellPoly_inv_add_one (n k : ℕ) :
    incompleteBellPoly n k (fun m ↦ algebraMap ℚ R (1 / ((m : ℚ) + 1))) =
      algebraMap ℚ R
        ((n.factorial : ℚ) / ((n + k).factorial : ℚ) *
          ∑ l ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ (k - l) * (((n + k).choose (k - l) : ℚ) *
              (Nat.stirlingSecond (n + l) l : ℚ))) := by
  have hrat :
      incompleteBellPoly (R := ℚ) n k (fun m ↦ 1 / ((m : ℚ) + 1)) =
        (n.factorial : ℚ) / ((n + k).factorial : ℚ) *
          ∑ l ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ (k - l) * (((n + k).choose (k - l) : ℚ) *
              (Nat.stirlingSecond (n + l) l : ℚ)) := by
    have hpow_series :
        PowerSeries.X ^ k * invSuccSeries ^ k =
          ∑ l ∈ Finset.range (k + 1),
            PowerSeries.C ((k.choose l : ℚ) * (-1 : ℚ) ^ (k - l)) *
              (PowerSeries.X ^ (k - l) * (PowerSeries.exp ℚ - 1) ^ l) := by
      rw [← mul_pow, X_mul_invSuccSeries, sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [neg_pow PowerSeries.X (k - l), ← map_natCast (PowerSeries.C (R := ℚ))]
      have hneg1 : (-1 : PowerSeries ℚ) ^ (k - l) = PowerSeries.C ((-1 : ℚ) ^ (k - l)) := by
        simp
      rw [hneg1]
      simp only [map_mul]
      ring
    have hcoeff := congrArg (PowerSeries.coeff (n + k)) hpow_series
    rw [PowerSeries.coeff_X_pow_mul] at hcoeff
    have hcoeff_lhs :
        PowerSeries.coeff n (invSuccSeries ^ k) =
          (k.factorial : ℚ) / (n.factorial : ℚ) *
            incompleteBellPoly (R := ℚ) n k (fun m ↦ 1 / ((m : ℚ) + 1)) := by
      have hbell :=
        PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k (fun m : ℕ ↦ 1 / ((m : ℚ) + 1))
      simp only [PowerSeries.coeff_smul, smul_eq_mul, Algebra.algebraMap_self,
        RingHom.id_apply] at hbell
      have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [← invSuccSeries] at hbell
      field_simp [hkf] at hbell ⊢
      linarith
    rw [hcoeff_lhs] at hcoeff
    have hcoeff_rhs :
        PowerSeries.coeff (n + k)
            (∑ l ∈ Finset.range (k + 1),
              PowerSeries.C ((k.choose l : ℚ) * (-1 : ℚ) ^ (k - l)) *
                (PowerSeries.X ^ (k - l) * (PowerSeries.exp ℚ - 1) ^ l)) =
          ∑ l ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ (k - l) * ((k.choose l : ℚ) * (l.factorial : ℚ)) *
              ((Nat.stirlingSecond (n + l) l : ℚ) / ((n + l).factorial : ℚ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [PowerSeries.coeff_C_mul, show n + k = (n + l) + (k - l) by omega,
        PowerSeries.coeff_X_pow_mul,
        PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
        PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      ring
    rw [hcoeff_rhs] at hcoeff
    have hmul := congrArg (fun z : ℚ ↦ (n.factorial : ℚ) / (k.factorial : ℚ) * z) hcoeff
    have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hcancel : (n.factorial : ℚ) / (k.factorial : ℚ) *
        ((k.factorial : ℚ) / (n.factorial : ℚ)) = 1 := by
      field_simp [hnf, hkf]
    rw [← mul_assoc, hcancel, one_mul, Finset.mul_sum] at hmul
    rw [hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hcomb := inv_add_one_choose_mul_factorial n k l hlk
    calc
      (n.factorial : ℚ) / (k.factorial : ℚ) *
          ((-1 : ℚ) ^ (k - l) * ((k.choose l : ℚ) * (l.factorial : ℚ)) *
            ((Nat.stirlingSecond (n + l) l : ℚ) / ((n + l).factorial : ℚ)))
          = (-1 : ℚ) ^ (k - l) *
              ((n.factorial : ℚ) / ((k.factorial : ℚ) * ((n + l).factorial : ℚ)) *
                ((k.choose l : ℚ) * (l.factorial : ℚ))) *
              (Nat.stirlingSecond (n + l) l : ℚ) := by ring
      _ = (-1 : ℚ) ^ (k - l) *
            ((n.factorial : ℚ) / ((n + k).factorial : ℚ) * ((n + k).choose (k - l) : ℚ)) *
            (Nat.stirlingSecond (n + l) l : ℚ) := by rw [hcomb]
      _ = (n.factorial : ℚ) / ((n + k).factorial : ℚ) *
            ((-1 : ℚ) ^ (k - l) * (((n + k).choose (k - l) : ℚ) *
              (Nat.stirlingSecond (n + l) l : ℚ))) := by ring
  simpa [map_incompleteBellPoly] using congrArg (algebraMap ℚ R) hrat

end ReciprocalShifted

/-! ### Univariate Faà di Bruno formula for iterated derivatives -/

section FaaDiBruno

private lemma differentiableAt_iteratedDeriv_of_contDiffAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {g : 𝕜 → 𝕜} {v : 𝕜} {n : ℕ∞ω} {m : ℕ} (hg : ContDiffAt 𝕜 n g v) (hm : (m : ℕ∞ω) < n) :
    DifferentiableAt 𝕜 (iteratedDeriv m g) v := by
  rw [← differentiableWithinAt_univ, ← iteratedDerivWithin_univ]
  exact hg.differentiableWithinAt_iteratedDerivWithin hm (by simp [uniqueDiffOn_univ])

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {g : 𝕜 → 𝕜} {v : 𝕜} {n : ℕ∞ω} {m : ℕ} (hg : ContDiffAt 𝕜 n g v) (hm : (m : ℕ∞ω) < n) :
    HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g v) v := by
  rw [iteratedDeriv_succ]
  exact (differentiableAt_iteratedDeriv_of_contDiffAt hg hm).hasDerivAt

/-- Derivative identity for incomplete exponential Bell polynomials evaluated along iterated
derivatives of $g$: for $g$ of class $C^{n + 1}$ at $v$,
$$\frac{\mathrm{d}}{\mathrm{d}t}\Big|_{t=v} B_{n, k}(g'(t), g''(t), \dots)
  = B_{n + 1, k}(g'(v), g''(v), \dots) - g'(v) B_{n, k - 1}(g'(v), g''(v), \dots)$$
(with the second term omitted when $k = 0$). -/
theorem hasDerivAt_incompleteBellPoly_iteratedDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {g : 𝕜 → 𝕜} {v : 𝕜} (n k : ℕ) (hg : ContDiffAt 𝕜 (n + 1 : ℕ) g v) :
    HasDerivAt (fun t ↦ incompleteBellPoly n k (fun m ↦ iteratedDeriv m g t))
      (incompleteBellPoly (n + 1) k (fun m ↦ iteratedDeriv m g v) -
        if k = 0 then 0
        else deriv g v * incompleteBellPoly n (k - 1) (fun m ↦ iteratedDeriv m g v)) v := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [incompleteBellPoly_zero_zero, incompleteBellPoly_succ_zero, ↓reduceIte, sub_zero]
      exact hasDerivAt_const v (1 : 𝕜)
    | succ n =>
      simp only [incompleteBellPoly_succ_zero, ↓reduceIte, sub_zero]
      exact hasDerivAt_const v (0 : 𝕜)
  | succ k ih =>
    cases n with
    | zero =>
      simp only [incompleteBellPoly_zero_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel]
      cases k with
      | zero =>
        rw [incompleteBellPoly_zero_zero, incompleteBellPoly_self,
          iteratedDeriv_one, pow_one, mul_one, sub_self]
        exact hasDerivAt_const v (0 : 𝕜)
      | succ k =>
        simp only [incompleteBellPoly_eq_zero_of_lt (by omega : 1 < k + 2),
          incompleteBellPoly_zero_succ, mul_zero, sub_self]
        exact hasDerivAt_const v (0 : 𝕜)
    | succ n =>
      let a : ℕ → 𝕜 := fun m ↦ iteratedDeriv m g v
      have hfun :
          (fun t ↦ incompleteBellPoly (n + 1) (k + 1) (fun m ↦ iteratedDeriv m g t)) =
            fun t ↦ ∑ j ∈ Finset.range (n + 1),
              ((n.choose j : 𝕜) * iteratedDeriv (j + 1) g t) *
                incompleteBellPoly (n - j) k (fun m ↦ iteratedDeriv m g t) := by
        ext t
        rw [incompleteBellPoly_succ_succ]
      rw [hfun]
      have hsum :
          HasDerivAt
            (fun t ↦ ∑ j ∈ Finset.range (n + 1),
              ((n.choose j : 𝕜) * iteratedDeriv (j + 1) g t) *
                incompleteBellPoly (n - j) k (fun m ↦ iteratedDeriv m g t))
            (∑ j ∈ Finset.range (n + 1),
              (((n.choose j : 𝕜) * a (j + 2)) * incompleteBellPoly (n - j) k a +
                ((n.choose j : 𝕜) * a (j + 1)) *
                  (incompleteBellPoly (n - j + 1) k a -
                    if k = 0 then 0 else deriv g v * incompleteBellPoly (n - j) (k - 1) a))) v := by
        refine HasDerivAt.fun_sum fun j hj ↦ ?_
        have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hlt1 : ((j + 1 : ℕ) : ℕ∞ω) < ((n + 1 + 1 : ℕ) : ℕ∞ω) := by norm_cast; omega
        have hleft :
            HasDerivAt (fun t ↦ (n.choose j : 𝕜) * iteratedDeriv (j + 1) g t)
              ((n.choose j : 𝕜) * a (j + 2)) v :=
          (hasDerivAt_iteratedDeriv_of_contDiffAt hg hlt1).const_mul (n.choose j : 𝕜)
        have hg_sub : ContDiffAt 𝕜 (n - j + 1 : ℕ) g v :=
          hg.of_le (by norm_cast; omega)
        have hright := ih (n - j) hg_sub
        exact hleft.mul hright
      refine hsum.congr_deriv ?_
      have hsplit1 :
          ∑ j ∈ Finset.range (n + 1),
              (((n.choose j : 𝕜) * a (j + 2)) * incompleteBellPoly (n - j) k a +
                ((n.choose j : 𝕜) * a (j + 1)) *
                  (incompleteBellPoly (n - j + 1) k a -
                    if k = 0 then 0 else deriv g v * incompleteBellPoly (n - j) (k - 1) a)) =
            (∑ j ∈ Finset.range (n + 1),
              (n.choose j : 𝕜) * a (j + 2) * incompleteBellPoly (n - j) k a) +
            (∑ j ∈ Finset.range (n + 1),
              (n.choose j : 𝕜) * a (j + 1) * incompleteBellPoly (n + 1 - j) k a) -
            (∑ j ∈ Finset.range (n + 1),
              (n.choose j : 𝕜) * a (j + 1) *
                (if k = 0 then 0 else deriv g v * incompleteBellPoly (n - j) (k - 1) a)) := by
        simp only [mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show n - j + 1 = n + 1 - j by omega]
        ring
      have hpascal :
          (∑ j ∈ Finset.range (n + 1),
              (n.choose j : 𝕜) * a (j + 2) * incompleteBellPoly (n - j) k a) +
            (∑ j ∈ Finset.range (n + 1),
              (n.choose j : 𝕜) * a (j + 1) * incompleteBellPoly (n + 1 - j) k a) =
            incompleteBellPoly (n + 2) (k + 1) a := by
        rw [incompleteBellPoly_succ_succ (n + 1) k a]
        conv_lhs => arg 1; rw [Finset.sum_range_succ]
        conv_lhs => arg 2; rw [Finset.sum_range_succ']
        conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero,
          Nat.sub_self, one_mul, Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add,
          add_mul]
        have hmid :
            (∑ j ∈ Finset.range n,
                (n.choose j : 𝕜) * a (j + 2) * incompleteBellPoly (n - j) k a) +
              (∑ j ∈ Finset.range n,
                (n.choose (j + 1) : 𝕜) * a (j + 2) * incompleteBellPoly (n - j) k a) =
              ∑ j ∈ Finset.range n,
                ((n.choose j : 𝕜) * a (j + 1 + 1) * incompleteBellPoly (n - j) k a +
                  (n.choose j.succ : 𝕜) * a (j + 1 + 1) * incompleteBellPoly (n - j) k a) := by
          rw [← Finset.sum_add_distrib]
        rw [add_add_add_comm, hmid]
        ring
      have htail :
          ∑ j ∈ Finset.range (n + 1),
              (n.choose j : 𝕜) * a (j + 1) *
                (if k = 0 then 0 else deriv g v * incompleteBellPoly (n - j) (k - 1) a) =
            if k + 1 = 0 then 0 else deriv g v * incompleteBellPoly (n + 1) k a := by
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        cases k with
        | zero => simp
        | succ k =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          rw [incompleteBellPoly_succ_succ n k a, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit1, hpascal, htail]
      simp only [Nat.add_sub_cancel, a]

/-- Univariate Faà di Bruno formula over any nontrivially normed commutative field
$\mathbb{k}$: if $f$ is $C^n$ at $g(v)$ and $g$ is $C^n$ at $v$, then
$$(f \circ g)^{(n)}(v) = \sum_{k=0}^{n} f^{(k)}(g(v))\, B_{n, k}(g'(v), g''(v), \dots).$$ -/
theorem iteratedDeriv_comp_eq_sum_incompleteBellPoly_of_normedField
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f g : 𝕜 → 𝕜} {v : 𝕜} {n : ℕ}
    (hf : ContDiffAt 𝕜 n f (g v)) (hg : ContDiffAt 𝕜 n g v) :
    iteratedDeriv n (f ∘ g) v =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f (g v) * incompleteBellPoly n k (fun m ↦ iteratedDeriv m g v) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hf_ev : ∀ᶠ t in 𝓝 v, ContDiffAt 𝕜 (n : ℕ) f (g t) := by
      have h1 : ∀ᶠ w in 𝓝 (g v), ContDiffAt 𝕜 (n + 1 : ℕ) f w := hf.eventually (by simp)
      exact (hg.continuousAt.eventually h1).mono fun t (ht : ContDiffAt 𝕜 (n + 1 : ℕ) f (g t)) ↦
        ht.of_le (by norm_cast; omega)
    have hg_ev : ∀ᶠ t in 𝓝 v, ContDiffAt 𝕜 (n : ℕ) g t :=
      (hg.eventually (by simp)).mono fun t (ht : ContDiffAt 𝕜 (n + 1 : ℕ) g t) ↦
        ht.of_le (by norm_cast; omega)
    have heq_ev :
        iteratedDeriv n (f ∘ g) =ᶠ[𝓝 v]
          fun t ↦ ∑ k ∈ Finset.range (n + 1),
            iteratedDeriv k f (g t) * incompleteBellPoly n k (fun m ↦ iteratedDeriv m g t) :=
      (hf_ev.and hg_ev).mono fun t ⟨hft, hgt⟩ ↦ ih hft hgt
    rw [heq_ev.deriv_eq]
    let a : ℕ → 𝕜 := fun m ↦ iteratedDeriv m g v
    let b : ℕ → 𝕜 := fun k ↦ iteratedDeriv k f (g v)
    have hderiv_sum :
        HasDerivAt
          (fun t ↦ ∑ k ∈ Finset.range (n + 1),
            iteratedDeriv k f (g t) * incompleteBellPoly n k (fun m ↦ iteratedDeriv m g t))
          (∑ k ∈ Finset.range (n + 1),
            (b (k + 1) * deriv g v * incompleteBellPoly n k a +
              b k * (incompleteBellPoly (n + 1) k a -
                if k = 0 then 0 else deriv g v * incompleteBellPoly n (k - 1) a))) v := by
      refine HasDerivAt.fun_sum fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkf : ((k : ℕ) : ℕ∞ω) < ((n + 1 : ℕ) : ℕ∞ω) := by norm_cast; omega
      have hcomp :
          HasDerivAt (fun t ↦ iteratedDeriv k f (g t)) (b (k + 1) * deriv g v) v :=
        (hasDerivAt_iteratedDeriv_of_contDiffAt hf hkf).comp v
          (hg.differentiableAt (by simp)).hasDerivAt
      exact hcomp.mul (hasDerivAt_incompleteBellPoly_iteratedDeriv n k hg)
    rw [hderiv_sum.deriv]
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
            (b (k + 1) * deriv g v * incompleteBellPoly n k a +
              b k * (incompleteBellPoly (n + 1) k a -
                if k = 0 then 0 else deriv g v * incompleteBellPoly n (k - 1) a)) =
          (∑ k ∈ Finset.range (n + 1), b k * incompleteBellPoly (n + 1) k a) +
            ∑ k ∈ Finset.range (n + 1),
              (b (k + 1) * deriv g v * incompleteBellPoly n k a -
                if k = 0 then 0 else b k * deriv g v * incompleteBellPoly n (k - 1) a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp [hk0]; ring
    have htele :
        ∑ k ∈ Finset.range (n + 1),
            (b (k + 1) * deriv g v * incompleteBellPoly n k a -
              if k = 0 then 0 else b k * deriv g v * incompleteBellPoly n (k - 1) a) =
          b (n + 1) * incompleteBellPoly (n + 1) (n + 1) a := by
      have htel_aux : ∀ M : ℕ,
          ∑ k ∈ Finset.range (M + 1),
              (b (k + 1) * deriv g v * incompleteBellPoly n k a -
                if k = 0 then 0 else b k * deriv g v * incompleteBellPoly n (k - 1) a) =
            b (M + 1) * deriv g v * incompleteBellPoly n M a := by
        intro M
        induction M with
        | zero => simp
        | succ M ihM =>
          rw [Finset.sum_range_succ, ihM]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          ring
      rw [htel_aux n, incompleteBellPoly_self, incompleteBellPoly_self]
      have ha1 : a 1 = deriv g v := by simp [a, iteratedDeriv_one]
      rw [ha1, pow_succ']
      ring
    rw [hsplit, htele, ← Finset.sum_range_succ]

/-- Univariate Faà di Bruno formula over $\mathbb{R}$: for $f$ of class $C^n$ at $g(v)$ and $g$
of class $C^n$ at $v$,
$$(f \circ g)^{(n)}(v) = \sum_{k=0}^{n} f^{(k)}(g(v))\, B_{n, k}(g'(v), g''(v), \dots).$$ -/
theorem iteratedDeriv_comp_eq_sum_incompleteBellPoly {f g : ℝ → ℝ} {v : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f (g v)) (hg : ContDiffAt ℝ n g v) :
    iteratedDeriv n (f ∘ g) v =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f (g v) * incompleteBellPoly n k (fun m ↦ iteratedDeriv m g v) :=
  iteratedDeriv_comp_eq_sum_incompleteBellPoly_of_normedField hf hg

end FaaDiBruno

/-! ### Explicit Bernoulli--Stirling identities -/

section BernoulliStirling

private lemma sum_range_choose_eq (n k : ℕ) :
    ∑ m ∈ Finset.range n, m.choose k = n.choose (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, add_comm, Nat.choose_succ_succ]

private lemma sum_Icc_choose_eq (l n : ℕ) :
    ∑ m ∈ Finset.Icc l n, (m.choose l : ℚ) = ((n + 1).choose (l + 1) : ℚ) := by
  rw [← Nat.cast_sum, ← sum_range_choose_eq (n + 1) l]
  congr 1
  refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hm
    exact Finset.mem_range.mpr (by omega)
  · rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc] at hnot
    exact Nat.choose_eq_zero_of_lt (by omega)

private lemma bernoulliPowerSeries_mul_one_add_invSuccSeries :
    bernoulliPowerSeries ℚ * (1 + invSuccSeries) = 1 := by
  have hexp : PowerSeries.X * (1 + invSuccSeries) = PowerSeries.exp ℚ - 1 := by
    rw [mul_add, mul_one, X_mul_invSuccSeries]
    ring
  have hmul : bernoulliPowerSeries ℚ * (1 + invSuccSeries) * PowerSeries.X = PowerSeries.X := by
    calc
      bernoulliPowerSeries ℚ * (1 + invSuccSeries) * PowerSeries.X
          = bernoulliPowerSeries ℚ * (PowerSeries.X * (1 + invSuccSeries)) := by ring
      _ = bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) := by rw [hexp]
      _ = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  ext k
  have hk := congrArg (PowerSeries.coeff (k + 1)) hmul
  simpa [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_X] using hk

private lemma coeff_bernoulliPowerSeries_eq_sum (n : ℕ) :
    PowerSeries.coeff n (bernoulliPowerSeries ℚ) =
      ∑ m ∈ Finset.range (n + 1), (-1 : ℚ) ^ m * PowerSeries.coeff n (invSuccSeries ^ m) := by
  let S : PowerSeries ℚ := ∑ m ∈ Finset.range (n + 1), (-invSuccSeries) ^ m
  have hgeom : (1 + invSuccSeries) * S = 1 - (-invSuccSeries) ^ (n + 1) := by
    dsimp only [S]
    rw [mul_comm, show (1 + invSuccSeries : PowerSeries ℚ) = 1 - (-invSuccSeries) by ring,
      geom_sum_mul_neg]
  have hS : bernoulliPowerSeries ℚ * (1 - (-invSuccSeries) ^ (n + 1)) = S := by
    calc
      bernoulliPowerSeries ℚ * (1 - (-invSuccSeries) ^ (n + 1))
          = (bernoulliPowerSeries ℚ * (1 + invSuccSeries)) * S := by rw [← hgeom, mul_assoc]
      _ = S := by rw [bernoulliPowerSeries_mul_one_add_invSuccSeries, one_mul]
  have hvanish : ∀ r ≤ n, PowerSeries.coeff r ((-invSuccSeries) ^ (n + 1)) = 0 := fun r hr ↦ by
    have hneg1 : (-1 : PowerSeries ℚ) ^ (n + 1) = PowerSeries.C ((-1 : ℚ) ^ (n + 1)) := by simp
    have h0 : PowerSeries.constantCoeff invSuccSeries = 0 := by simp [invSuccSeries]
    rw [neg_pow, hneg1, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_pow_of_constantCoeff_eq_zero h0,
      ordBellPoly_eq_zero_of_lt (by omega), mul_zero]
  have hcoeff := congrArg (PowerSeries.coeff n) hS
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul] at hcoeff
  have htail :
      PowerSeries.coeff n (bernoulliPowerSeries ℚ * (-invSuccSeries) ^ (n + 1)) = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [hvanish ab.2 (by omega), mul_zero]
  rw [← PowerSeries.coeff_mul, htail, sub_zero] at hcoeff
  rw [hcoeff]
  dsimp only [S]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hneg1 : (-1 : PowerSeries ℚ) ^ m = PowerSeries.C ((-1 : ℚ) ^ m) := by simp
  rw [neg_pow invSuccSeries m, hneg1, PowerSeries.coeff_C_mul]

/-- Explicit formula expressing the $n$-th Bernoulli number in terms of Stirling numbers of the
second kind:
$$B_n = \sum_{i = 0}^{n} (-1)^i \frac{\binom{n + 1}{i + 1}}{\binom{n + i}{i}}
  \genfrac{\{}{\}}{0pt}{}{n + i}{i}.$$ -/
theorem bernoulli_eq_sum_stirlingSecond (n : ℕ) :
    bernoulli n =
      ∑ i ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ i * (((n + 1).choose (i + 1) : ℚ) / ((n + i).choose i : ℚ)) *
          (Nat.stirlingSecond (n + i) i : ℚ) := by
  have hB : bernoulli n / (n.factorial : ℚ) =
      ∑ m ∈ Finset.range (n + 1), (-1 : ℚ) ^ m * PowerSeries.coeff n (invSuccSeries ^ m) := by
    simpa [bernoulliPowerSeries] using coeff_bernoulliPowerSeries_eq_sum n
  have hbell_inv : ∀ m,
      PowerSeries.coeff n (invSuccSeries ^ m) =
        (m.factorial : ℚ) / ((n + m).factorial : ℚ) *
          ∑ l ∈ Finset.range (m + 1),
            (-1 : ℚ) ^ (m - l) * (((n + m).choose (m - l) : ℚ) *
              (Nat.stirlingSecond (n + l) l : ℚ)) := fun m ↦ by
    have hbell :=
      PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n m (fun l : ℕ ↦ 1 / ((l : ℚ) + 1))
    simp only [PowerSeries.coeff_smul, smul_eq_mul, Algebra.algebraMap_self,
      RingHom.id_apply] at hbell
    rw [← invSuccSeries] at hbell
    have hinv := incompleteBellPoly_inv_add_one (R := ℚ) n m
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hinv
    rw [hinv] at hbell
    have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hnf, hmf] at hbell ⊢
    linarith
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hB' : bernoulli n =
      ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ l * ((n.factorial : ℚ) / ((n + l).factorial : ℚ)) *
            ((m.factorial : ℚ) / ((m - l).factorial : ℚ)) *
            (Nat.stirlingSecond (n + l) l : ℚ) := by
    rw [← div_mul_cancel₀ (bernoulli n) hnf, hB, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hbell_inv m, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsign : (-1 : ℚ) ^ m * (-1 : ℚ) ^ (m - l) = (-1 : ℚ) ^ l := by
      calc
        (-1 : ℚ) ^ m * (-1 : ℚ) ^ (m - l)
            = (-1 : ℚ) ^ (l + (m - l)) * (-1 : ℚ) ^ (m - l) := by
              rw [Nat.add_sub_of_le hlm]
        _ = (-1 : ℚ) ^ l * ((-1 : ℚ) ^ (m - l) * (-1 : ℚ) ^ (m - l)) := by
              rw [pow_add]; ring
        _ = (-1 : ℚ) ^ l * ((-1 : ℚ) * (-1 : ℚ)) ^ (m - l) := by rw [mul_pow]
        _ = (-1 : ℚ) ^ l := by norm_num
    have hnk_ch := choose_mul_factorial_rat (show m - l ≤ n + m by omega)
    rw [show n + m - (m - l) = n + l by omega] at hnk_ch
    have hnmf : ((n + m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnlf : ((n + l).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmlf : ((m - l).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfrac :
        ((n.factorial : ℚ) * (m.factorial : ℚ) * ((n + m).choose (m - l) : ℚ)) /
            ((n + m).factorial : ℚ) =
          ((n.factorial : ℚ) / ((n + l).factorial : ℚ)) *
            ((m.factorial : ℚ) / ((m - l).factorial : ℚ)) := by
      field_simp [hnmf, hnlf, hmlf]
      rw [mul_right_comm, hnk_ch]
    calc
      (-1 : ℚ) ^ m *
          ((m.factorial : ℚ) / ((n + m).factorial : ℚ) *
            ((-1 : ℚ) ^ (m - l) * (((n + m).choose (m - l) : ℚ) *
              (Nat.stirlingSecond (n + l) l : ℚ)))) * (n.factorial : ℚ)
          = ((-1 : ℚ) ^ m * (-1 : ℚ) ^ (m - l)) *
              (((n.factorial : ℚ) * (m.factorial : ℚ) * ((n + m).choose (m - l) : ℚ)) /
                ((n + m).factorial : ℚ)) * (Nat.stirlingSecond (n + l) l : ℚ) := by ring
      _ = (-1 : ℚ) ^ l * ((n.factorial : ℚ) / ((n + l).factorial : ℚ)) *
            ((m.factorial : ℚ) / ((m - l).factorial : ℚ)) *
            (Nat.stirlingSecond (n + l) l : ℚ) := by rw [hsign, hfrac]; ring
  rw [hB']
  have hswap :
      (∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ l * ((n.factorial : ℚ) / ((n + l).factorial : ℚ)) *
            ((m.factorial : ℚ) / ((m - l).factorial : ℚ)) *
            (Nat.stirlingSecond (n + l) l : ℚ)) =
        ∑ l ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ l * ((n.factorial : ℚ) / ((n + l).factorial : ℚ)) *
            (Nat.stirlingSecond (n + l) l : ℚ) *
            ∑ m ∈ Finset.Icc l n, ((m.factorial : ℚ) / ((m - l).factorial : ℚ)) := by
    rw [Finset.sum_sigma']
    have hsigma :
        ∑ l ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ l * ((n.factorial : ℚ) / ((n + l).factorial : ℚ)) *
              (Nat.stirlingSecond (n + l) l : ℚ) *
              ∑ m ∈ Finset.Icc l n, ((m.factorial : ℚ) / ((m - l).factorial : ℚ)) =
          ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.Icc l n,
            (-1 : ℚ) ^ l * ((n.factorial : ℚ) / ((n + l).factorial : ℚ)) *
              ((m.factorial : ℚ) / ((m - l).factorial : ℚ)) *
              (Nat.stirlingSecond (n + l) l : ℚ) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsigma, Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      exact ⟨by omega, by omega, by omega⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at heq; rcases heq with ⟨h1, h2⟩
      subst h1; subst h2; rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro p _; rfl
  rw [hswap]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hinner :
      ∑ m ∈ Finset.Icc l n, ((m.factorial : ℚ) / ((m - l).factorial : ℚ)) =
        (l.factorial : ℚ) * ((n + 1).choose (l + 1) : ℚ) := by
    rw [← sum_Icc_choose_eq l n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_ch := choose_mul_factorial_rat (Finset.mem_Icc.mp hm).1
    have hmlf : ((m - l).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hmlf]
    linarith [hm_ch]
  rw [hinner]
  have hnl_ch := choose_mul_factorial_rat (Nat.le_add_left l n)
  rw [Nat.add_sub_cancel_right] at hnl_ch
  have hnlf : ((n + l).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_ne : ((n + l).choose l : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_left l n)))
  have hfac_eq :
      (n.factorial : ℚ) * (l.factorial : ℚ) / ((n + l).factorial : ℚ) =
        1 / ((n + l).choose l : ℚ) := by
    field_simp [hnlf, hch_ne]
    rw [← hnl_ch]
    ring
  rw [show (-1 : ℚ) ^ l * ((n.factorial : ℚ) / ((n + l).factorial : ℚ)) *
        (Nat.stirlingSecond (n + l) l : ℚ) *
        ((l.factorial : ℚ) * ((n + 1).choose (l + 1) : ℚ)) =
      (-1 : ℚ) ^ l *
        (((n.factorial : ℚ) * (l.factorial : ℚ) / ((n + l).factorial : ℚ)) *
          ((n + 1).choose (l + 1) : ℚ)) * (Nat.stirlingSecond (n + l) l : ℚ) by ring,
    hfac_eq]
  ring

/-- Factorial-denominated explicit formula for $B_{j + 1}$:
$$B_{j + 1} = (j + 1)!\, (j + 2)! \sum_{q = 0}^{j + 1}
  \frac{(-1)^q}{q + 1} \frac{\genfrac{\{}{\}}{0pt}{}{j + q + 1}{q}}{(j + 1 - q)!\,
    (j + q + 1)!}.$$ -/
theorem bernoulli_succ_eq_factorial_mul_sum_stirlingSecond (j : ℕ) :
    bernoulli (j + 1) =
      ((j + 1).factorial : ℚ) * ((j + 2).factorial : ℚ) *
        ∑ q ∈ Finset.range (j + 2),
          (-1 : ℚ) ^ q / ((q : ℚ) + 1) *
            (Nat.stirlingSecond (j + q + 1) q : ℚ) /
              (((j + 1 - q).factorial : ℚ) * ((j + q + 1).factorial : ℚ)) := by
  rw [bernoulli_eq_sum_stirlingSecond (j + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqle : q ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have h1 := choose_mul_factorial_rat (show q + 1 ≤ j + 2 by omega)
  rw [show j + 2 - (q + 1) = j + 1 - q by omega, Nat.factorial_succ q] at h1
  push_cast at h1
  have h2 := choose_mul_factorial_rat (Nat.le_add_left q (j + 1))
  rw [Nat.add_sub_cancel_right] at h2
  have hq1_ne : ((q : ℚ) + 1) ≠ 0 := by positivity
  have hqf_ne : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hjqf_ne : ((j + 1 - q).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hjq1_ne : ((j + q + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_ne : ((j + 1 + q).choose q : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_left q (j + 1))))
  have hadd_eq : j + 1 + q = j + q + 1 := by omega
  rw [hadd_eq] at h2 hch_ne ⊢
  field_simp [hq1_ne, hqf_ne, hjqf_ne, hjq1_ne, hch_ne]
  calc
    ((j + 1 + 1).choose (q + 1) : ℚ) * (Nat.stirlingSecond (j + q + 1) q : ℚ) *
        ((q : ℚ) + 1) * ((j + 1 - q).factorial : ℚ) * ((j + q + 1).factorial : ℚ)
        = (Nat.stirlingSecond (j + q + 1) q : ℚ) *
            (((j + 2).choose (q + 1) : ℚ) * ((q : ℚ) + 1) * ((j + 1 - q).factorial : ℚ) *
              (((j + q + 1).choose q : ℚ) * (q.factorial : ℚ) * ((j + 1).factorial : ℚ))) := by
          rw [h2, show j + 1 + 1 = j + 2 by omega]; ring
    _ = (Nat.stirlingSecond (j + q + 1) q : ℚ) *
          ((((j + 2).choose (q + 1) : ℚ) * (((q : ℚ) + 1) * (q.factorial : ℚ)) *
              ((j + 1 - q).factorial : ℚ)) * ((j + 1).factorial : ℚ) *
            ((j + q + 1).choose q : ℚ)) := by ring
    _ = ((j + q + 1).choose q : ℚ) * (Nat.stirlingSecond (j + q + 1) q : ℚ) *
          ((j + 1).factorial : ℚ) * ((j + 2).factorial : ℚ) := by rw [h1]; ring

-- Non-vacuity and sanity witness over $\mathbb{Q}$ verifying `incompleteBellPoly_mul_pow_mul`,
-- `incompleteBellPoly_inv_add_one` at $(2, 1)$, and `bernoulli_eq_sum_stirlingSecond 4 = -1 / 30`.
example :
    incompleteBellPoly (R := ℚ) 3 2 (fun m ↦ 2 * (3 : ℚ) ^ m * (m : ℚ)) = 648 ∧
      incompleteBellPoly (R := ℚ) 2 1 (fun m ↦ 1 / ((m : ℚ) + 1)) = 1 / 3 ∧
      bernoulli 4 = -1 / 30 ∧
      (∑ i ∈ Finset.range 5,
        (-1 : ℚ) ^ i * (((5 : ℕ).choose (i + 1) : ℚ) / ((4 + i).choose i : ℚ)) *
          (Nat.stirlingSecond (4 + i) i : ℚ)) = -1 / 30 := by
  have h1 : incompleteBellPoly (R := ℚ) 3 2 (fun m ↦ 2 * (3 : ℚ) ^ m * (m : ℚ)) = 648 := by
    rw [incompleteBellPoly_mul_pow_mul, incompleteBellPoly_three_two]
    norm_num
  have h2 : incompleteBellPoly (R := ℚ) 2 1 (fun m ↦ 1 / ((m : ℚ) + 1)) = 1 / 3 := by
    have hinv := incompleteBellPoly_inv_add_one (R := ℚ) 2 1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hinv
    rw [hinv]
    norm_num [Finset.sum_range_succ, Nat.stirlingSecond]
  have h4 :
      (∑ i ∈ Finset.range 5,
        (-1 : ℚ) ^ i * (((5 : ℕ).choose (i + 1) : ℚ) / ((4 + i).choose i : ℚ)) *
          (Nat.stirlingSecond (4 + i) i : ℚ)) = -1 / 30 := by
    norm_num [Finset.sum_range_succ, Nat.choose, Nat.stirlingSecond]
  have h3 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_sum_stirlingSecond 4]
    exact h4
  exact ⟨h1, h2, h3, h4⟩

end BernoulliStirling

end Combinatorics
