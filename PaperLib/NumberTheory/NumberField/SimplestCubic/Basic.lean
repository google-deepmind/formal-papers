module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Shanks's Simplest Cubic Polynomials and Real Roots

This module develops the foundational algebra, irreducibility, real root isolation, cyclic Möbius
relations, and logarithmic bounds for **Shanks's simplest cubic polynomials**
$$f_n(X) = X^3 - (n - 1) X^2 - (n + 2) X - 1 \in \mathbb{Z}[X]$$
parametrized by $n \in \mathbb{Z}$.

For every $n \in \mathbb{Z}$, $f_n$ is monic of degree $3$ and has no root modulo $2$ (since
$f_n(x) \equiv 1 \pmod 2$ for all $x \in \mathbb{Z}/2\mathbb{Z}$), hence is irreducible over
$\mathbb{Q}$. For $n \ge 2$, sign changes on $(n + 1/n, n + 2/n)$ isolate the largest real root
$r_0 \in (n + 1/n, n + 2/n)$, and the order-$3$ Möbius automorphism $x \mapsto -1 / (x + 1)$
generates the remaining two real roots $r_1 = -1 / (r_0 + 1)$ and $r_2 = -(r_0 + 1) / r_0$,
giving the complete real linear factorization, Vieta relations, strict ordering $r_2 < r_1 < r_0$,
uniqueness of ordered real roots, and sharp asymptotic bounds on $\log r_0$, $\log |r_1|$, and
$\log |r_2|$.

## Main declarations

* `PaperLib.Polynomial.simplestCubic`, `PaperLib.Polynomial.simplestCubic_def`,
  `PaperLib.Polynomial.simplestCubic_natDegree`, `PaperLib.Polynomial.simplestCubic_monic`,
  `PaperLib.Polynomial.simplestCubic_eval`, `PaperLib.Polynomial.simplestCubic_aeval`,
  `PaperLib.Polynomial.irreducible_simplestCubic_rat`: definition, degree, monicity, evaluation,
  and $\mathbb{Q}$-irreducibility of $f_n$.
* `PaperLib.NumberField.simplestCubic_eval_add_one_div_lt_zero`,
  `PaperLib.NumberField.simplestCubic_eval_add_two_div_pos`: sign bounds at $n + 1/n$ and
  $n + 2/n$.
* `PaperLib.NumberField.simplestCubicRoot₀`, `PaperLib.NumberField.simplestCubicRoot₁`,
  `PaperLib.NumberField.simplestCubicRoot₂`, `PaperLib.NumberField.simplestCubicRoot₁_def`,
  `PaperLib.NumberField.simplestCubicRoot₂_def`: the three real roots of $f_n$ for $n \ge 2$.
* `PaperLib.NumberField.simplestCubicRoot₀_gt`, `PaperLib.NumberField.simplestCubicRoot₀_lt`,
  `PaperLib.NumberField.simplestCubicRoot₀_pos`, `PaperLib.NumberField.simplestCubicRoot₀_eval`,
  `PaperLib.NumberField.simplestCubicRoot₁_eval`, `PaperLib.NumberField.simplestCubicRoot₂_eval`:
  root isolation and vanishing for $n \ge 2$.
* `PaperLib.NumberField.simplestCubic_map_eq_prod`,
  `PaperLib.NumberField.simplestCubicRoot_prod_eq_one`,
  `PaperLib.NumberField.simplestCubicRoot_sum_eq`,
  `PaperLib.NumberField.simplestCubicRoot₀_eq_of_root₂`,
  `PaperLib.NumberField.simplestCubicRoot₁_eq_of_root₂`: real linear factorization, Vieta
  identities, and cyclic Möbius relations.
* `PaperLib.NumberField.simplestCubicRoot₁_gt`, `PaperLib.NumberField.simplestCubicRoot₁_lt`,
  `PaperLib.NumberField.simplestCubicRoot₂_gt`, `PaperLib.NumberField.simplestCubicRoot₂_lt`,
  `PaperLib.NumberField.simplestCubicRoot_strictAnti`,
  `PaperLib.NumberField.eq_simplestCubicRoots_of_prod_eq`: rational enclosures, strict ordering
  $r_2 < r_1 < r_0$, and uniqueness of ordered roots.
* `PaperLib.NumberField.log_simplestCubicRoot₀_gt`,
  `PaperLib.NumberField.log_simplestCubicRoot₀_lt`,
  `PaperLib.NumberField.log_abs_simplestCubicRoot₁_gt`,
  `PaperLib.NumberField.log_abs_simplestCubicRoot₁_lt`,
  `PaperLib.NumberField.log_abs_simplestCubicRoot₂_gt`,
  `PaperLib.NumberField.log_abs_simplestCubicRoot₂_lt`,
  `PaperLib.NumberField.log_abs_simplestCubicRoot_sum_eq_zero`: logarithmic enclosures and
  zero-sum identity for $n \ge 2$.

## References

* Tobias Hilgart, Volker Ziegler, *On a conjecture of Levesque and Waldschmidt*,
  arXiv:2306.11331 (2023) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

/-! ### 1. Definition, evaluation, and irreducibility over `ℚ` -/

namespace PaperLib.Polynomial

/-- Shanks's simplest cubic polynomial `X ^ 3 - (n - 1) * X ^ 2 - (n + 2) * X - 1` over `ℤ`. -/
noncomputable def simplestCubic (n : ℤ) : ℤ[X] :=
  X ^ 3 - C (n - 1) * X ^ 2 - C (n + 2) * X - 1

/-- Definitional expansion of `PaperLib.Polynomial.simplestCubic`. -/
theorem simplestCubic_def (n : ℤ) :
    simplestCubic n = X ^ 3 - C (n - 1) * X ^ 2 - C (n + 2) * X - 1 := by
  rfl

@[simp]
theorem simplestCubic_natDegree (n : ℤ) : (simplestCubic n).natDegree = 3 := by
  rw [simplestCubic_def]
  compute_degree!

@[simp]
theorem simplestCubic_monic (n : ℤ) : (simplestCubic n).Monic := by
  rw [simplestCubic_def]
  monicity!

/-- Evaluation of `(PaperLib.Polynomial.simplestCubic n).map (Int.castRingHom R)` in any
commutative ring `R`. -/
theorem simplestCubic_eval (n : ℤ) {R : Type*} [CommRing R] (x : R) :
    ((simplestCubic n).map (Int.castRingHom R)).eval x =
      x ^ 3 - (n - 1 : R) * x ^ 2 - (n + 2 : R) * x - 1 := by
  rw [simplestCubic_def]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_one]
  simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one, eq_intCast, Int.cast_sub,
    Int.cast_add, Int.cast_one, Int.cast_ofNat]

/-- Algebra evaluation of `PaperLib.Polynomial.simplestCubic n` in any commutative `ℤ`-algebra
`R`. -/
theorem simplestCubic_aeval (n : ℤ) {R : Type*} [CommRing R] [Algebra ℤ R] (x : R) :
    aeval x (simplestCubic n) = x ^ 3 - (n - 1 : R) * x ^ 2 - (n + 2 : R) * x - 1 := by
  have hmap : algebraMap ℤ R = Int.castRingHom R := Subsingleton.elim _ _
  rw [aeval_def, ← eval_map, hmap, simplestCubic_eval]

/-- For every `n : ℤ`, `PaperLib.Polynomial.simplestCubic n` is irreducible over `ℚ` (it has no
integral root modulo `2`). -/
theorem irreducible_simplestCubic_rat (n : ℤ) :
    Irreducible ((simplestCubic n).map (Int.castRingHom ℚ)) := by
  have hmap : Int.castRingHom ℚ = algebraMap ℤ ℚ := Subsingleton.elim _ _
  rw [hmap]
  refine (simplestCubic_monic n).irreducible_map_of_natDegree_eq_three
    (simplestCubic_natDegree n) fun m hm ↦ ?_
  have hid : Int.castRingHom ℤ = RingHom.id ℤ := Subsingleton.elim _ _
  have hm' : ((simplestCubic n).map (Int.castRingHom ℤ)).eval m = 0 := by
    rwa [hid, map_id]
  rw [simplestCubic_eval] at hm'
  have hmod := congrArg (Int.cast : ℤ → ZMod 2) hm'
  push_cast at hmod
  have hzero : ∀ x y : ZMod 2, x ^ 3 - (y - 1) * x ^ 2 - (y + 2) * x - 1 ≠ 0 := by
    decide
  exact hzero (m : ZMod 2) (n : ZMod 2) hmod

end PaperLib.Polynomial

/-! ### 2. Real root isolation and Möbius conjugates -/

namespace PaperLib.NumberField

/-- For `n ≥ 2`, `(PaperLib.Polynomial.simplestCubic n).map (Int.castRingHom ℝ)` is strictly
negative at `n + 1 / n`. -/
theorem simplestCubic_eval_add_one_div_lt_zero {n : ℤ} (hn : 2 ≤ n) :
    ((Polynomial.simplestCubic n).map (Int.castRingHom ℝ)).eval ((n : ℝ) + 1 / (n : ℝ)) < 0 := by
  rw [Polynomial.simplestCubic_eval]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by simpa using (Int.cast_le (R := ℝ)).mpr hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hid :
      ((n : ℝ) + 1 / (n : ℝ)) ^ 3 - ((n : ℝ) - 1) * ((n : ℝ) + 1 / (n : ℝ)) ^ 2 -
          ((n : ℝ) + 2) * ((n : ℝ) + 1 / (n : ℝ)) - 1 =
        (-(n : ℝ) ^ 4 + (n : ℝ) + 1) / (n : ℝ) ^ 3 := by
    field_simp
    ring
  rw [hid]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have h4 : 0 < (n : ℝ) ^ 4 - (n : ℝ) - 1 := by
    have hsq : 4 ≤ (n : ℝ) ^ 2 := by nlinarith
    have _hcb : 4 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    nlinarith
  linarith

/-- For `n ≥ 1`, `(PaperLib.Polynomial.simplestCubic n).map (Int.castRingHom ℝ)` is strictly
positive at `n + 2 / n`. -/
theorem simplestCubic_eval_add_two_div_pos {n : ℤ} (hn : 1 ≤ n) :
    0 < ((Polynomial.simplestCubic n).map (Int.castRingHom ℝ)).eval ((n : ℝ) + 2 / (n : ℝ)) := by
  rw [Polynomial.simplestCubic_eval]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by simpa using (Int.cast_le (R := ℝ)).mpr hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hid :
      ((n : ℝ) + 2 / (n : ℝ)) ^ 3 - ((n : ℝ) - 1) * ((n : ℝ) + 2 / (n : ℝ)) ^ 2 -
          ((n : ℝ) + 2) * ((n : ℝ) + 2 / (n : ℝ)) - 1 =
        1 + 4 / (n : ℝ) + 4 / (n : ℝ) ^ 2 + 8 / (n : ℝ) ^ 3 := by
    field_simp
    ring
  rw [hid]
  positivity

private lemma exists_simplestCubicRoot₀ {n : ℤ} (hn : 2 ≤ n) :
    ∃ x ∈ Set.Ioo ((n : ℝ) + 1 / (n : ℝ)) ((n : ℝ) + 2 / (n : ℝ)),
      ((Polynomial.simplestCubic n).map (Int.castRingHom ℝ)).eval x = 0 := by
  have hn1 : 1 ≤ n := by omega
  have _hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  have hab : (n : ℝ) + 1 / (n : ℝ) ≤ (n : ℝ) + 2 / (n : ℝ) := by
    gcongr
    norm_num
  have h0 : (0 : ℝ) ∈ Set.Ioo
      (((Polynomial.simplestCubic n).map (Int.castRingHom ℝ)).eval ((n : ℝ) + 1 / (n : ℝ)))
      (((Polynomial.simplestCubic n).map (Int.castRingHom ℝ)).eval ((n : ℝ) + 2 / (n : ℝ))) :=
    ⟨simplestCubic_eval_add_one_div_lt_zero hn, simplestCubic_eval_add_two_div_pos hn1⟩
  exact intermediate_value_Ioo hab
    ((Polynomial.simplestCubic n).map (Int.castRingHom ℝ)).continuousOn h0

/-- The largest real root `r₀` of `PaperLib.Polynomial.simplestCubic n` for `n ≥ 2`, chosen in
`((n : ℝ) + 1 / (n : ℝ), (n : ℝ) + 2 / (n : ℝ))`, and `0` for `n < 2`. -/
noncomputable def simplestCubicRoot₀ (n : ℤ) : ℝ :=
  if hn : 2 ≤ n then Classical.choose (exists_simplestCubicRoot₀ hn) else 0

/-- The middle real root `r₁ = -1 / (r₀ + 1)` of `PaperLib.Polynomial.simplestCubic n` for
`n ≥ 2`. -/
noncomputable def simplestCubicRoot₁ (n : ℤ) : ℝ :=
  -1 / (simplestCubicRoot₀ n + 1)

/-- The smallest real root `r₂ = -(r₀ + 1) / r₀` of `PaperLib.Polynomial.simplestCubic n` for
`n ≥ 2`. -/
noncomputable def simplestCubicRoot₂ (n : ℤ) : ℝ :=
  -(simplestCubicRoot₀ n + 1) / simplestCubicRoot₀ n

/-- Definitional formula for `PaperLib.NumberField.simplestCubicRoot₁`. -/
theorem simplestCubicRoot₁_def (n : ℤ) :
    simplestCubicRoot₁ n = -1 / (simplestCubicRoot₀ n + 1) := by
  rfl

/-- Definitional formula for `PaperLib.NumberField.simplestCubicRoot₂`. -/
theorem simplestCubicRoot₂_def (n : ℤ) :
    simplestCubicRoot₂ n = -(simplestCubicRoot₀ n + 1) / simplestCubicRoot₀ n := by
  rfl

/-- Lower bound `(n : ℝ) + 1 / (n : ℝ) < simplestCubicRoot₀ n` for `n ≥ 2`. -/
theorem simplestCubicRoot₀_gt {n : ℤ} (hn : 2 ≤ n) :
    (n : ℝ) + 1 / (n : ℝ) < simplestCubicRoot₀ n := by
  rw [simplestCubicRoot₀]
  split_ifs
  exact (Classical.choose_spec (exists_simplestCubicRoot₀ hn)).1.1

/-- Upper bound `simplestCubicRoot₀ n < (n : ℝ) + 2 / (n : ℝ)` for `n ≥ 2`. -/
theorem simplestCubicRoot₀_lt {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₀ n < (n : ℝ) + 2 / (n : ℝ) := by
  rw [simplestCubicRoot₀]
  split_ifs
  exact (Classical.choose_spec (exists_simplestCubicRoot₀ hn)).1.2

/-- Strict positivity `0 < simplestCubicRoot₀ n` for `n ≥ 2`. -/
theorem simplestCubicRoot₀_pos {n : ℤ} (hn : 2 ≤ n) :
    0 < simplestCubicRoot₀ n := by
  have _hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 / (n : ℝ) := by positivity
  exact hpos.trans (simplestCubicRoot₀_gt hn)

/-- Vanishing of `(PaperLib.Polynomial.simplestCubic n).map (Int.castRingHom ℝ)` at
`simplestCubicRoot₀ n` for `n ≥ 2`. -/
theorem simplestCubicRoot₀_eval {n : ℤ} (hn : 2 ≤ n) :
    ((Polynomial.simplestCubic n).map (Int.castRingHom ℝ)).eval (simplestCubicRoot₀ n) = 0 := by
  rw [simplestCubicRoot₀]
  split_ifs
  exact (Classical.choose_spec (exists_simplestCubicRoot₀ hn)).2

private lemma eval_neg_one_div_add_one {n : ℤ} {x : ℝ} (hx : x + 1 ≠ 0)
    (h : ((Polynomial.simplestCubic n).map (Int.castRingHom ℝ)).eval x = 0) :
    ((Polynomial.simplestCubic n).map (Int.castRingHom ℝ)).eval (-1 / (x + 1)) = 0 := by
  rw [Polynomial.simplestCubic_eval] at h ⊢
  have hid :
      (-1 / (x + 1)) ^ 3 - ((n : ℝ) - 1) * (-1 / (x + 1)) ^ 2 -
          ((n : ℝ) + 2) * (-1 / (x + 1)) - 1 =
        -(x ^ 3 - ((n : ℝ) - 1) * x ^ 2 - ((n : ℝ) + 2) * x - 1) / (x + 1) ^ 3 := by
    field_simp
    ring
  rw [hid, h, neg_zero, zero_div]

/-- Vanishing of `(PaperLib.Polynomial.simplestCubic n).map (Int.castRingHom ℝ)` at
`simplestCubicRoot₁ n` for `n ≥ 2`. -/
theorem simplestCubicRoot₁_eval {n : ℤ} (hn : 2 ≤ n) :
    ((Polynomial.simplestCubic n).map (Int.castRingHom ℝ)).eval (simplestCubicRoot₁ n) = 0 := by
  rw [simplestCubicRoot₁_def]
  exact eval_neg_one_div_add_one (by linarith [simplestCubicRoot₀_pos hn])
    (simplestCubicRoot₀_eval hn)

/-- Vanishing of `(PaperLib.Polynomial.simplestCubic n).map (Int.castRingHom ℝ)` at
`simplestCubicRoot₂ n` for `n ≥ 2`. -/
theorem simplestCubicRoot₂_eval {n : ℤ} (hn : 2 ≤ n) :
    ((Polynomial.simplestCubic n).map (Int.castRingHom ℝ)).eval (simplestCubicRoot₂ n) = 0 := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  have hr1 : simplestCubicRoot₀ n + 1 ≠ 0 := by linarith [simplestCubicRoot₀_pos hn]
  have hid : simplestCubicRoot₁ n + 1 = simplestCubicRoot₀ n / (simplestCubicRoot₀ n + 1) := by
    rw [simplestCubicRoot₁_def]
    field_simp
    ring
  have h2 : simplestCubicRoot₂ n = -1 / (simplestCubicRoot₁ n + 1) := by
    rw [hid, simplestCubicRoot₂_def]
    field_simp
  have hne : simplestCubicRoot₁ n + 1 ≠ 0 := by
    rw [hid]
    exact div_ne_zero hr0 hr1
  rw [h2]
  exact eval_neg_one_div_add_one hne (simplestCubicRoot₁_eval hn)

/-! ### 3. Linear factorization, Vieta relations, and cyclic identities -/

/-- Product of the three real roots of `PaperLib.Polynomial.simplestCubic n` equals `1` for
`n ≥ 2`. -/
theorem simplestCubicRoot_prod_eq_one {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₀ n * simplestCubicRoot₁ n * simplestCubicRoot₂ n = 1 := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  have hr1 : simplestCubicRoot₀ n + 1 ≠ 0 := by linarith [simplestCubicRoot₀_pos hn]
  rw [simplestCubicRoot₁_def, simplestCubicRoot₂_def]
  field_simp

/-- Sum of the three real roots of `PaperLib.Polynomial.simplestCubic n` equals `(n : ℝ) - 1`
for `n ≥ 2`. -/
theorem simplestCubicRoot_sum_eq {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₀ n + simplestCubicRoot₁ n + simplestCubicRoot₂ n = (n : ℝ) - 1 := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  have hr1 : simplestCubicRoot₀ n + 1 ≠ 0 := by linarith [simplestCubicRoot₀_pos hn]
  have hev := simplestCubicRoot₀_eval hn
  rw [Polynomial.simplestCubic_eval] at hev
  rw [simplestCubicRoot₁_def, simplestCubicRoot₂_def]
  field_simp
  linear_combination hev

private lemma simplestCubicRoot_pair_sum_eq {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₀ n * simplestCubicRoot₁ n +
        simplestCubicRoot₁ n * simplestCubicRoot₂ n +
        simplestCubicRoot₂ n * simplestCubicRoot₀ n =
      -((n : ℝ) + 2) := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  have hr1 : simplestCubicRoot₀ n + 1 ≠ 0 := by linarith [simplestCubicRoot₀_pos hn]
  have hev := simplestCubicRoot₀_eval hn
  rw [Polynomial.simplestCubic_eval] at hev
  rw [simplestCubicRoot₁_def, simplestCubicRoot₂_def]
  field_simp
  linear_combination -hev

/-- Real linear factorization of `(PaperLib.Polynomial.simplestCubic n).map (Int.castRingHom ℝ)`
for `n ≥ 2`. -/
theorem simplestCubic_map_eq_prod {n : ℤ} (hn : 2 ≤ n) :
    (Polynomial.simplestCubic n).map (Int.castRingHom ℝ) =
      (Polynomial.X - Polynomial.C (simplestCubicRoot₀ n)) *
        (Polynomial.X - Polynomial.C (simplestCubicRoot₁ n)) *
        (Polynomial.X - Polynomial.C (simplestCubicRoot₂ n)) := by
  have hsum := simplestCubicRoot_sum_eq hn
  have hpair := simplestCubicRoot_pair_sum_eq hn
  have hprod := simplestCubicRoot_prod_eq_one hn
  have hlin :
      (Polynomial.X - Polynomial.C (simplestCubicRoot₀ n)) *
          (Polynomial.X - Polynomial.C (simplestCubicRoot₁ n)) *
          (Polynomial.X - Polynomial.C (simplestCubicRoot₂ n)) =
        Polynomial.X ^ 3 -
          Polynomial.C (simplestCubicRoot₀ n + simplestCubicRoot₁ n + simplestCubicRoot₂ n) *
            Polynomial.X ^ 2 +
          Polynomial.C (simplestCubicRoot₀ n * simplestCubicRoot₁ n +
            simplestCubicRoot₁ n * simplestCubicRoot₂ n +
            simplestCubicRoot₂ n * simplestCubicRoot₀ n) *
            Polynomial.X -
          Polynomial.C (simplestCubicRoot₀ n * simplestCubicRoot₁ n * simplestCubicRoot₂ n) := by
    simp only [Polynomial.C_add, Polynomial.C_mul]
    ring
  rw [hlin, hsum, hpair, hprod, Polynomial.simplestCubic_def]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_one]
  simp only [eq_intCast, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_ofNat,
    Polynomial.C_neg, Polynomial.C_1]
  ring

/-- Cyclic expression of `simplestCubicRoot₀ n` in terms of `simplestCubicRoot₂ n`
for `n ≥ 2`. -/
theorem simplestCubicRoot₀_eq_of_root₂ {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₀ n = -1 / (simplestCubicRoot₂ n + 1) := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  rw [simplestCubicRoot₂_def]
  field_simp
  ring

/-- Cyclic expression of `simplestCubicRoot₁ n` in terms of `simplestCubicRoot₂ n`
for `n ≥ 2`. -/
theorem simplestCubicRoot₁_eq_of_root₂ {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₁ n = -(simplestCubicRoot₂ n + 1) / simplestCubicRoot₂ n := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  have hr1 : simplestCubicRoot₀ n + 1 ≠ 0 := by linarith [simplestCubicRoot₀_pos hn]
  rw [simplestCubicRoot₁_def, simplestCubicRoot₂_def]
  field_simp
  ring

/-! ### 4. Root ordering and uniqueness -/

/-- Lower bound `-1 / ((n : ℝ) + 1) < simplestCubicRoot₁ n` for `n ≥ 2`. -/
theorem simplestCubicRoot₁_gt {n : ℤ} (hn : 2 ≤ n) :
    -1 / ((n : ℝ) + 1) < simplestCubicRoot₁ n := by
  have hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  have hgt : (n : ℝ) < simplestCubicRoot₀ n := by
    linarith [simplestCubicRoot₀_gt hn, one_div_pos.mpr hn0]
  rw [simplestCubicRoot₁_def, neg_div, neg_div, neg_lt_neg_iff]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Upper bound `simplestCubicRoot₁ n < -1 / ((n : ℝ) + 2)` for `n ≥ 2`. -/
theorem simplestCubicRoot₁_lt {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₁ n < -1 / ((n : ℝ) + 2) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by simpa using (Int.cast_le (R := ℝ)).mpr hn
  have h2n : 2 / (n : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hn2
  have hlt : simplestCubicRoot₀ n < (n : ℝ) + 1 := by
    linarith [simplestCubicRoot₀_lt hn]
  rw [simplestCubicRoot₁_def, neg_div, neg_div, neg_lt_neg_iff]
  exact one_div_lt_one_div_of_lt (by linarith [simplestCubicRoot₀_pos hn]) (by linarith)

/-- Lower bound `-1 - 1 / (n : ℝ) < simplestCubicRoot₂ n` for `n ≥ 2`. -/
theorem simplestCubicRoot₂_gt {n : ℤ} (hn : 2 ≤ n) :
    -1 - 1 / (n : ℝ) < simplestCubicRoot₂ n := by
  have hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  have hgt : (n : ℝ) < simplestCubicRoot₀ n := by
    linarith [simplestCubicRoot₀_gt hn, one_div_pos.mpr hn0]
  have hid : simplestCubicRoot₂ n = -1 - 1 / simplestCubicRoot₀ n := by
    have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
    rw [simplestCubicRoot₂_def]
    field_simp
    ring
  rw [hid]
  linarith [one_div_lt_one_div_of_lt hn0 hgt]

/-- Upper bound `simplestCubicRoot₂ n < -1 - 1 / ((n : ℝ) + 1)` for `n ≥ 2`. -/
theorem simplestCubicRoot₂_lt {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₂ n < -1 - 1 / ((n : ℝ) + 1) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by simpa using (Int.cast_le (R := ℝ)).mpr hn
  have hr0 : 0 < simplestCubicRoot₀ n := simplestCubicRoot₀_pos hn
  have h2n : 2 / (n : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hn2
  have hlt : simplestCubicRoot₀ n < (n : ℝ) + 1 := by
    linarith [simplestCubicRoot₀_lt hn]
  have hid : simplestCubicRoot₂ n = -1 - 1 / simplestCubicRoot₀ n := by
    rw [simplestCubicRoot₂_def]
    field_simp
    ring
  rw [hid]
  linarith [one_div_lt_one_div_of_lt hr0 hlt]

/-- Strict decreasing order `r₂ < r₁ < r₀` of the three real roots of
`PaperLib.Polynomial.simplestCubic n` for `n ≥ 2`. -/
theorem simplestCubicRoot_strictAnti {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₂ n < simplestCubicRoot₁ n ∧
      simplestCubicRoot₁ n < simplestCubicRoot₀ n := by
  have hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  have h2 : simplestCubicRoot₂ n < -1 := by
    linarith [simplestCubicRoot₂_lt hn, one_div_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 1)]
  have h1_gt : -1 < simplestCubicRoot₁ n := by
    have hlt : 1 / ((n : ℝ) + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hid : -1 / ((n : ℝ) + 1) = -(1 / ((n : ℝ) + 1)) := neg_div _ _
    linarith [simplestCubicRoot₁_gt hn]
  have h1_lt : simplestCubicRoot₁ n < 0 := by
    have hid : -1 / ((n : ℝ) + 2) = -(1 / ((n : ℝ) + 2)) := neg_div _ _
    linarith [simplestCubicRoot₁_lt hn, one_div_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 2)]
  exact ⟨h2.trans h1_gt, h1_lt.trans (simplestCubicRoot₀_pos hn)⟩

private lemma mem_three_of_prod_eq {a b c x y z : ℝ}
    (h : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
        (Polynomial.X - Polynomial.C c) =
      (Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C y) *
        (Polynomial.X - Polynomial.C z))
    {t : ℝ} (ht : t = a ∨ t = b ∨ t = c) :
    t = x ∨ t = y ∨ t = z := by
  have hev := congrArg (Polynomial.eval t) h
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
  have hlhs : (t - a) * (t - b) * (t - c) = 0 := by
    rcases ht with rfl | rfl | rfl <;> ring
  rw [hlhs, eq_comm, mul_eq_zero, mul_eq_zero] at hev
  rcases hev with (h1 | h1) | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h1))

/-- Uniqueness of ordered real roots `r₀ > r₁ > r₂` factoring
`(PaperLib.Polynomial.simplestCubic n).map (Int.castRingHom ℝ)` for `n ≥ 2`. -/
theorem eq_simplestCubicRoots_of_prod_eq {n : ℤ} (hn : 2 ≤ n) {r₀ r₁ r₂ : ℝ}
    (hprod : (Polynomial.simplestCubic n).map (Int.castRingHom ℝ) =
      (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂))
    (h01 : r₁ < r₀) (h12 : r₂ < r₁) :
    r₀ = simplestCubicRoot₀ n ∧ r₁ = simplestCubicRoot₁ n ∧ r₂ = simplestCubicRoot₂ n := by
  have heq : (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
      (Polynomial.X - Polynomial.C r₂) =
      (Polynomial.X - Polynomial.C (simplestCubicRoot₀ n)) *
        (Polynomial.X - Polynomial.C (simplestCubicRoot₁ n)) *
        (Polynomial.X - Polynomial.C (simplestCubicRoot₂ n)) :=
    hprod.symm.trans (simplestCubic_map_eq_prod hn)
  obtain ⟨hs21, hs10⟩ := simplestCubicRoot_strictAnti hn
  have hr0 := mem_three_of_prod_eq heq (Or.inl rfl)
  have hr1 := mem_three_of_prod_eq heq (Or.inr (Or.inl rfl))
  have hr2 := mem_three_of_prod_eq heq (Or.inr (Or.inr rfl))
  rcases hr0 with h0 | h0 | h0 <;>
    rcases hr1 with h1 | h1 | h1 <;>
    rcases hr2 with h2 | h2 | h2 <;>
    first
    | exact ⟨h0, h1, h2⟩
    | linarith

/-! ### 5. Logarithmic enclosures and zero-sum identity -/

/-- Logarithmic lower bound `Real.log (n : ℝ) < Real.log (simplestCubicRoot₀ n)` for `n ≥ 2`. -/
theorem log_simplestCubicRoot₀_gt {n : ℤ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) < Real.log (simplestCubicRoot₀ n) := by
  have hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  have hlt : (n : ℝ) < simplestCubicRoot₀ n := by
    linarith [simplestCubicRoot₀_gt hn, one_div_pos.mpr hn0]
  exact Real.log_lt_log hn0 hlt

/-- Logarithmic upper bound
`Real.log (simplestCubicRoot₀ n) < Real.log (n : ℝ) + 2 / (n : ℝ) ^ 2` for `n ≥ 2`. -/
theorem log_simplestCubicRoot₀_lt {n : ℤ} (hn : 2 ≤ n) :
    Real.log (simplestCubicRoot₀ n) < Real.log (n : ℝ) + 2 / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  have hr0 : 0 < simplestCubicRoot₀ n := simplestCubicRoot₀_pos hn
  have hlt : simplestCubicRoot₀ n < (n : ℝ) * (1 + 2 / (n : ℝ) ^ 2) := by
    have hid : (n : ℝ) * (1 + 2 / (n : ℝ) ^ 2) = (n : ℝ) + 2 / (n : ℝ) := by field_simp
    rw [hid]
    exact simplestCubicRoot₀_lt hn
  have h1 : Real.log (simplestCubicRoot₀ n) < Real.log ((n : ℝ) * (1 + 2 / (n : ℝ) ^ 2)) :=
    Real.log_lt_log hr0 hlt
  rw [Real.log_mul hn0.ne' (by positivity)] at h1
  have h2 : Real.log (1 + 2 / (n : ℝ) ^ 2) ≤ 2 / (n : ℝ) ^ 2 := by
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / (n : ℝ) ^ 2)
  linarith

private lemma simplestCubicRoot₁_neg {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₁ n < 0 := by
  have hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  have hid : -1 / ((n : ℝ) + 2) = -(1 / ((n : ℝ) + 2)) := neg_div _ _
  linarith [simplestCubicRoot₁_lt hn, one_div_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 2)]

/-- Logarithmic lower bound
`-Real.log (n : ℝ) - 2 / (n : ℝ) < Real.log |simplestCubicRoot₁ n|` for `n ≥ 2`. -/
theorem log_abs_simplestCubicRoot₁_gt {n : ℤ} (hn : 2 ≤ n) :
    -Real.log (n : ℝ) - 2 / (n : ℝ) < Real.log |simplestCubicRoot₁ n| := by
  have hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  have h1_neg : simplestCubicRoot₁ n < 0 := simplestCubicRoot₁_neg hn
  have habs : |simplestCubicRoot₁ n| = -simplestCubicRoot₁ n := abs_of_neg h1_neg
  have hgt : 1 / ((n : ℝ) + 2) < |simplestCubicRoot₁ n| := by
    rw [habs]
    have hid : -1 / ((n : ℝ) + 2) = -(1 / ((n : ℝ) + 2)) := neg_div _ _
    linarith [simplestCubicRoot₁_lt hn]
  have hlog1 : Real.log (1 / ((n : ℝ) + 2)) < Real.log |simplestCubicRoot₁ n| :=
    Real.log_lt_log (by positivity) hgt
  rw [one_div, Real.log_inv] at hlog1
  have hmul : (n : ℝ) + 2 = (n : ℝ) * (1 + 2 / (n : ℝ)) := by field_simp
  have hlog2 : Real.log ((n : ℝ) + 2) = Real.log (n : ℝ) + Real.log (1 + 2 / (n : ℝ)) := by
    rw [hmul, Real.log_mul hn0.ne' (by positivity)]
  have hlog3 : Real.log (1 + 2 / (n : ℝ)) ≤ 2 / (n : ℝ) := by
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / (n : ℝ))
  linarith

/-- Logarithmic upper bound
`Real.log |simplestCubicRoot₁ n| < -Real.log (n : ℝ) - 1 / (2 * (n : ℝ))` for `n ≥ 2`. -/
theorem log_abs_simplestCubicRoot₁_lt {n : ℤ} (hn : 2 ≤ n) :
    Real.log |simplestCubicRoot₁ n| < -Real.log (n : ℝ) - 1 / (2 * (n : ℝ)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by simpa using (Int.cast_le (R := ℝ)).mpr hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1_neg : simplestCubicRoot₁ n < 0 := simplestCubicRoot₁_neg hn
  have habs : |simplestCubicRoot₁ n| = -simplestCubicRoot₁ n := abs_of_neg h1_neg
  have habs_pos : 0 < |simplestCubicRoot₁ n| := abs_pos.mpr h1_neg.ne
  have hlt : |simplestCubicRoot₁ n| < 1 / ((n : ℝ) + 1) := by
    rw [habs]
    have hid : -1 / ((n : ℝ) + 1) = -(1 / ((n : ℝ) + 1)) := neg_div _ _
    linarith [simplestCubicRoot₁_gt hn]
  have hlog1 : Real.log |simplestCubicRoot₁ n| < Real.log (1 / ((n : ℝ) + 1)) :=
    Real.log_lt_log habs_pos hlt
  rw [one_div, Real.log_inv] at hlog1
  have hmul : (n : ℝ) + 1 = (n : ℝ) * (1 + 1 / (n : ℝ)) := by field_simp
  have hlog2 : Real.log ((n : ℝ) + 1) = Real.log (n : ℝ) + Real.log (1 + 1 / (n : ℝ)) := by
    rw [hmul, Real.log_mul hn0.ne' (by positivity)]
  have hlog3 : 1 / ((n : ℝ) + 1) ≤ Real.log (1 + 1 / (n : ℝ)) := by
    have h := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + 1 / (n : ℝ))
    have hid : 1 - (1 + 1 / (n : ℝ))⁻¹ = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    linarith
  have hle : 1 / (2 * (n : ℝ)) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

private lemma simplestCubicRoot₂_lt_neg_one {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₂ n < -1 := by
  have hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  linarith [simplestCubicRoot₂_lt hn, one_div_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 1)]

/-- Logarithmic lower bound
`1 / (n : ℝ) - 2 / (n : ℝ) ^ 2 < Real.log |simplestCubicRoot₂ n|` for `n ≥ 2`. -/
theorem log_abs_simplestCubicRoot₂_gt {n : ℤ} (hn : 2 ≤ n) :
    1 / (n : ℝ) - 2 / (n : ℝ) ^ 2 < Real.log |simplestCubicRoot₂ n| := by
  have _hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  have h2_lt : simplestCubicRoot₂ n < -1 := simplestCubicRoot₂_lt_neg_one hn
  have habs : |simplestCubicRoot₂ n| = -simplestCubicRoot₂ n := abs_of_neg (by linarith)
  have hgt : ((n : ℝ) + 2) / ((n : ℝ) + 1) < |simplestCubicRoot₂ n| := by
    rw [habs]
    have hid : ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 + 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    linarith [simplestCubicRoot₂_lt hn]
  have hlog1 : Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) < Real.log |simplestCubicRoot₂ n| :=
    Real.log_lt_log (by positivity) hgt
  have hlog2 : 1 / ((n : ℝ) + 2) ≤ Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
    have h := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < ((n : ℝ) + 2) / ((n : ℝ) + 1))
    have hid : 1 - (((n : ℝ) + 2) / ((n : ℝ) + 1))⁻¹ = 1 / ((n : ℝ) + 2) := by
      field_simp
      ring
    linarith
  have hlt2 : 1 / (n : ℝ) - 2 / (n : ℝ) ^ 2 < 1 / ((n : ℝ) + 2) := by
    have hid : 1 / ((n : ℝ) + 2) - (1 / (n : ℝ) - 2 / (n : ℝ) ^ 2) =
        4 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) := by
      field_simp
      ring
    have hpos : 0 < 4 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) := by positivity
    linarith
  linarith

/-- Logarithmic upper bound
`Real.log |simplestCubicRoot₂ n| < 1 / (n : ℝ) + 1 / (n : ℝ) ^ 2` for `n ≥ 2`. -/
theorem log_abs_simplestCubicRoot₂_lt {n : ℤ} (hn : 2 ≤ n) :
    Real.log |simplestCubicRoot₂ n| < 1 / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by
  have _hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  have h2_lt : simplestCubicRoot₂ n < -1 := simplestCubicRoot₂_lt_neg_one hn
  have habs : |simplestCubicRoot₂ n| = -simplestCubicRoot₂ n := abs_of_neg (by linarith)
  have habs_pos : 0 < |simplestCubicRoot₂ n| := abs_pos.mpr (by linarith)
  have hlt : |simplestCubicRoot₂ n| < 1 + 1 / (n : ℝ) := by
    rw [habs]
    linarith [simplestCubicRoot₂_gt hn]
  have hlog1 : Real.log |simplestCubicRoot₂ n| < Real.log (1 + 1 / (n : ℝ)) :=
    Real.log_lt_log habs_pos hlt
  have hlog2 : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (n : ℝ))
  have hpos : 0 < 1 / (n : ℝ) ^ 2 := by positivity
  linarith

/-- Zero-sum identity for the logarithms of the absolute values of the three real roots
for `n ≥ 2`. -/
theorem log_abs_simplestCubicRoot_sum_eq_zero {n : ℤ} (hn : 2 ≤ n) :
    Real.log (simplestCubicRoot₀ n) + Real.log |simplestCubicRoot₁ n| +
      Real.log |simplestCubicRoot₂ n| = 0 := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  have hr1 : simplestCubicRoot₁ n ≠ 0 := (simplestCubicRoot₁_neg hn).ne
  have hr2 : simplestCubicRoot₂ n ≠ 0 := (by linarith [simplestCubicRoot₂_lt_neg_one hn] :
    simplestCubicRoot₂ n ≠ 0)
  rw [← Real.log_mul hr0 (abs_ne_zero.mpr hr1),
    ← Real.log_mul (mul_ne_zero hr0 (abs_ne_zero.mpr hr1)) (abs_ne_zero.mpr hr2)]
  have habs : simplestCubicRoot₀ n * |simplestCubicRoot₁ n| * |simplestCubicRoot₂ n| = 1 := by
    rw [← abs_of_pos (simplestCubicRoot₀_pos hn), ← abs_mul, ← abs_mul,
      simplestCubicRoot_prod_eq_one hn, abs_one]
  rw [habs, Real.log_one]

end PaperLib.NumberField

end
