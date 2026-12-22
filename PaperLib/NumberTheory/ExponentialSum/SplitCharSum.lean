module

public import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.NumberTheory.LSeries.MonicPolynomial

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.FunctionFieldWeil
import PaperLib.NumberTheory.ExponentialSum.KummerCount
import PaperLib.NumberTheory.FunctionField.ZetaSeries
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.IntervalCases
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Multi-Exponent Split Multiplicative Character Sums over Finite Fields

This module establishes the multi-exponent multiplicative Weil bound over an arbitrary finite
field $F$ (`[Field F] [Fintype F]`) under standard Lean axioms: for a finite index set $S$,
injective nodes $c : S \to F$, a multiplicative character $\chi : F^\times \to \mathbb{C}^\times$,
and exponents $e : S \to \mathbb{N}$ such that $\chi^{e_i} \ne 1$ for at least one $i \in S$,
$$
  \left\| \sum_{x \in F} \prod_{i \in S} \chi^{e_i}(x - c_i) \right\|
    \le (|S| - 1) \sqrt{|F|}.
$$

The proof develops three reusable components:
1. **Multi-exponent split-product weight (`ExponentialSum.splitPolyWeight`)**: completely
   multiplicative on monic polynomials in $F[X]$ and evaluating at $X - C(x)$ to
   $\prod_{i \in S} \chi^{e_i}(x - c_i)$.
2. **Formal $L$-series and Lagrange-interpolation polynomiality
   (`ExponentialSum.splitCharLSeries`, `ExponentialSum.splitCharLPoly`)**: using
   `Lagrange.funEquivDegreeLT`, every degree-$n$ coefficient with $n \ge |S|$ vanishes whenever
   $\chi^{e_i} \ne 1$ for some $i \in S$, so the generating series is a polynomial in
   $\mathbb{C}[X]$ of degree at most $|S| - 1$.
3. **Cyclic Kummer cover and Riemann Hypothesis bound
   (`ExponentialSum.norm_sum_mulChar_prod_sub_pow_le`)**: after separating trivial factors
   $\chi^{e_i} = 1$ and dividing by $\gcd(\mathrm{ord}(\chi), \gcd_{i \in S'} e'_i)$, constructs
   the irreducible Kummer extension $K = F(X)[Y]/(Y^d - \prod_{i \in S'} (X - c_i)^{e''_i})$ with
   exact constant field $F$, matches unramified Euler factors against `PowerSeries.seqZeta`, and
   bounds reciprocal roots via the curve Riemann Hypothesis.

## Main declarations

- `ExponentialSum.splitPolyWeight`, `ExponentialSum.splitPolyWeight_def`,
  `ExponentialSum.splitPolyWeight_eq_prod`, `ExponentialSum.splitPolyWeight_one`,
  `ExponentialSum.splitPolyWeight_mul`, `ExponentialSum.splitPolyWeight_X_sub_C`
- `ExponentialSum.splitCharLSeries`, `ExponentialSum.splitCharLSeries_def`,
  `ExponentialSum.coeff_zero_splitCharLSeries`, `ExponentialSum.coeff_one_splitCharLSeries`,
  `ExponentialSum.splitCharLSeries_eq_seqZeta`, `ExponentialSum.coeff_splitCharLSeries_eq_zero`
- `ExponentialSum.splitCharLPoly`, `ExponentialSum.splitCharLPoly_def`,
  `ExponentialSum.coeff_splitCharLPoly`, `ExponentialSum.natDegree_splitCharLPoly_le`,
  `ExponentialSum.coeff_zero_splitCharLPoly`, `ExponentialSum.coeff_one_splitCharLPoly`,
  `ExponentialSum.coe_splitCharLPoly_eq`, `ExponentialSum.coe_splitCharLPoly_sub_one_eq`
- `ExponentialSum.norm_sum_mulChar_prod_sub_pow_le`
- `ExponentialSum.nonvacuity_norm_sum_mulChar_prod_sub_pow_zmod_five`,
  `ExponentialSum.nonvacuity_norm_sum_mulChar_prod_sub_pow_zmod_seven`,
  `ExponentialSum.necessity_nontrivial_mulChar_prod_sub_pow_zmod_five`

## References

* Marco Buratti, Anamari Nakić, *Super-regular Steiner 2-designs*, arXiv:2202.04588 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Polynomial Finset TauCeti
open scoped BigOperators IntermediateField PowerSeries

namespace ExponentialSum

/-! ### 1. Multi-exponent split-product weight on `F[X]` -/

section SplitPolyWeight

variable {F ι : Type*} [Field F]

/-- Multi-exponent split-product weight on $F[X]$: returns $0$ if $h(c_i) = 0$ for some
$i \in S$, and $\prod_{i \in S} \chi^{e_i}((-1)^{\deg h} h(c_i))$ otherwise. -/
noncomputable def splitPolyWeight (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ) (S : Finset ι)
    (h : F[X]) : ℂ :=
  let _ := Classical.propDecidable
  if ∃ i ∈ S, h.eval (c i) = 0 then 0
  else ∏ i ∈ S, (χ ^ e i) ((-1 : F) ^ h.natDegree * h.eval (c i))

/-- Definitional unfolding of `ExponentialSum.splitPolyWeight`. -/
lemma splitPolyWeight_def (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ) (S : Finset ι) (h : F[X]) :
    splitPolyWeight χ c e S h =
      let _ := Classical.propDecidable
      if ∃ i ∈ S, h.eval (c i) = 0 then 0
      else ∏ i ∈ S, (χ ^ e i) ((-1 : F) ^ h.natDegree * h.eval (c i)) := by rfl

/-- Product formula for `ExponentialSum.splitPolyWeight` (using `(χ ^ e i) 0 = 0`). -/
theorem splitPolyWeight_eq_prod (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ) (S : Finset ι)
    (h : F[X]) :
    splitPolyWeight χ c e S h =
      ∏ i ∈ S, (χ ^ e i) ((-1 : F) ^ h.natDegree * h.eval (c i)) := by
  classical
  rw [splitPolyWeight_def]
  split_ifs with h0
  · obtain ⟨i, hi, hei⟩ := h0
    exact (prod_eq_zero hi (by rw [hei, mul_zero, MulChar.map_nonunit _ not_isUnit_zero])).symm
  · rfl

@[simp, grind =]
theorem splitPolyWeight_one (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ) (S : Finset ι) :
    splitPolyWeight χ c e S 1 = 1 := by
  rw [splitPolyWeight_eq_prod]; simp

/-- Multiplicativity of `ExponentialSum.splitPolyWeight` on monic polynomials in $F[X]$. -/
theorem splitPolyWeight_mul (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ) (S : Finset ι)
    {h₁ h₂ : F[X]} (hm₁ : h₁.Monic) (hm₂ : h₂.Monic) :
    splitPolyWeight χ c e S (h₁ * h₂) =
      splitPolyWeight χ c e S h₁ * splitPolyWeight χ c e S h₂ := by
  rw [splitPolyWeight_eq_prod, splitPolyWeight_eq_prod, splitPolyWeight_eq_prod,
    hm₁.natDegree_mul hm₂, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [eval_mul, pow_add, ← map_mul]; congr 1; ring

@[simp, grind =]
theorem splitPolyWeight_X_sub_C (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ) (S : Finset ι)
    (x : F) :
    splitPolyWeight χ c e S (X - C x) = ∏ i ∈ S, (χ ^ e i) (x - c i) := by
  rw [splitPolyWeight_eq_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [natDegree_X_sub_C, pow_one, eval_sub, eval_X, eval_C]; congr 1; ring

end SplitPolyWeight

/-! ### 2. Formal $L$-series, Lagrange-interpolation polynomiality, and $L$-polynomial -/

section SplitCharLSeries

variable {F ι : Type*} [Field F]

private noncomputable def evalDegLTEquiv {c : ι → F} {S : Finset ι} (hc : Set.InjOn c S) :
    (Fin S.card → F) ≃ (S → F) := by
  classical
  exact ((Polynomial.degreeLTEquiv F S.card).symm.trans (Lagrange.funEquivDegreeLT hc)).toEquiv

private lemma evalDegLTEquiv_apply {c : ι → F} {S : Finset ι} (hc : Set.InjOn c S)
    (a : Fin S.card → F) (i : S) :
    evalDegLTEquiv hc a i = (∑ j : Fin S.card, C (a j) * X ^ (j : ℕ)).eval (c i.val) := by
  classical
  change ((Polynomial.degreeLTEquiv F S.card).symm a : F[X]).eval (c i.val) = _
  congr 1; change (∑ j : Fin S.card, monomial (j : ℕ) (a j)) = _
  exact sum_congr rfl fun j _ ↦ C_mul_X_pow_eq_monomial.symm

/-- Formal generating $L$-series $\sum_{n \ge 0} (\sum_{h \in \mathcal{M}_n} w(h)) X^n$ for the
multi-exponent split-product weight `ExponentialSum.splitPolyWeight`. -/
noncomputable def splitCharLSeries [Finite F] (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ)
    (S : Finset ι) : PowerSeries ℂ :=
  TauCeti.Polynomial.lSeries (splitPolyWeight χ c e S)

/-- Definitional unfolding of `ExponentialSum.splitCharLSeries`. -/
lemma splitCharLSeries_def [Finite F] (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ)
    (S : Finset ι) :
    splitCharLSeries χ c e S = TauCeti.Polynomial.lSeries (splitPolyWeight χ c e S) := by rfl

@[simp, grind =]
theorem coeff_zero_splitCharLSeries [Finite F] (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ)
    (S : Finset ι) :
    PowerSeries.coeff 0 (splitCharLSeries χ c e S) = 1 := by
  rw [splitCharLSeries_def, PowerSeries.coeff_zero_eq_constantCoeff,
    TauCeti.Polynomial.constantCoeff_lSeries, splitPolyWeight_one]

/-- Linear coefficient of `ExponentialSum.splitCharLSeries`: recovers
$\sum_{x \in F} \prod_{i \in S} \chi^{e_i}(x - c_i)$. -/
theorem coeff_one_splitCharLSeries [Fintype F] (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ)
    (S : Finset ι) :
    PowerSeries.coeff 1 (splitCharLSeries χ c e S) =
      ∑ x : F, ∏ i ∈ S, (χ ^ e i) (x - c i) := by
  rw [splitCharLSeries_def, TauCeti.Polynomial.coeff_one_lSeries]
  exact sum_congr rfl fun x _ ↦ splitPolyWeight_X_sub_C χ c e S x

private lemma lSeries_eq_seqZeta [Finite F] {w : F[X] → ℂ}
    (hw : TauCeti.Polynomial.IsMonicMultiplicative w) :
    TauCeti.Polynomial.lSeries w = PowerSeries.seqZeta (TauCeti.Polynomial.lSeriesPowerSum w) := by
  set L := TauCeti.Polynomial.lSeries w
  set c := TauCeti.Polynomial.lSeriesPowerSum w
  set Z := PowerSeries.seqZeta c
  have hL0 : PowerSeries.constantCoeff L = 1 :=
    TauCeti.Polynomial.constantCoeff_lSeries_of_isMonicMultiplicative hw
  have hZ0 : PowerSeries.constantCoeff Z = 1 := PowerSeries.constantCoeff_seqZeta c
  have hL_ode : PowerSeries.X * PowerSeries.derivative L = PowerSeries.mk c * L := by
    have hinv := TauCeti.Polynomial.X_mul_derivative_lSeries_mul_inv hw
    have hu : PowerSeries.constantCoeff L ≠ 0 := by rw [hL0]; exact one_ne_zero
    calc PowerSeries.X * PowerSeries.derivative L
        = PowerSeries.X * PowerSeries.derivative L * (L⁻¹ * L) := by
          rw [PowerSeries.inv_mul_cancel L hu, mul_one]
      _ = PowerSeries.X * PowerSeries.derivative L * L⁻¹ * L := by ring
      _ = PowerSeries.mk c * L := by rw [hinv]
  have hZ_ode : PowerSeries.X * PowerSeries.derivative Z = PowerSeries.mk c * Z := by
    have hZ := PowerSeries.mk_succ_mul_seqZeta c
    have hXmk : PowerSeries.X * PowerSeries.mk (fun n ↦ c (n + 1)) = PowerSeries.mk c := by
      ext n; cases n with
      | zero => simp [c, TauCeti.Polynomial.lSeriesPowerSum_zero]
      | succ k => simp [PowerSeries.coeff_succ_X_mul]
    calc PowerSeries.X * PowerSeries.derivative Z
        = PowerSeries.X * (PowerSeries.mk (fun n ↦ c (n + 1)) * Z) := by rw [hZ]
      _ = PowerSeries.X * PowerSeries.mk (fun n ↦ c (n + 1)) * Z := by ring
      _ = PowerSeries.mk c * Z := by rw [hXmk]
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hL0.trans hZ0.symm
    | succ k =>
      have hLHS : PowerSeries.coeff (k + 1) (PowerSeries.X * PowerSeries.derivative L) =
          ((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) L := by
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
      have hRHS : PowerSeries.coeff (k + 1) (PowerSeries.X * PowerSeries.derivative Z) =
          ((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) Z := by
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
      have hmul : PowerSeries.coeff (k + 1) (PowerSeries.mk c * L) =
          PowerSeries.coeff (k + 1) (PowerSeries.mk c * Z) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine sum_congr rfl fun pq hpq ↦ ?_
        rw [mem_antidiagonal] at hpq
        rcases eq_or_ne pq.1 0 with h0 | hne
        · simp [h0, c, TauCeti.Polynomial.lSeriesPowerSum_zero]
        · rw [ih pq.2 (by omega)]
      have heq : ((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) L =
          ((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) Z := by
        rw [← hLHS, hL_ode, hmul, ← hZ_ode, hRHS]
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) heq

/-- `PowerSeries.seqZeta` Euler-product representation of `ExponentialSum.splitCharLSeries`. -/
theorem splitCharLSeries_eq_seqZeta [Finite F] (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ)
    (S : Finset ι) :
    splitCharLSeries χ c e S =
      PowerSeries.seqZeta (TauCeti.Polynomial.lSeriesPowerSum (splitPolyWeight χ c e S)) := by
  rw [splitCharLSeries_def]
  exact lSeries_eq_seqZeta (TauCeti.Polynomial.isMonicMultiplicative_iff.mpr
    ⟨splitPolyWeight_one χ c e S, fun _ _ h₁ h₂ ↦ splitPolyWeight_mul χ c e S h₁ h₂⟩)

/-- **Lagrange-interpolation polynomiality of `ExponentialSum.splitCharLSeries`**: when $c$ is
injective on $S$ and $\chi^{e_i} \ne 1$ for some $i \in S$, the $n$-th coefficient of
`splitCharLSeries χ c e S` vanishes for all $n \ge |S|$. -/
theorem coeff_splitCharLSeries_eq_zero [Finite F] {χ : MulChar F ℂ} {c : ι → F} {e : ι → ℕ}
    {S : Finset ι} (hc : Set.InjOn c S) (hnt : ∃ i ∈ S, χ ^ e i ≠ 1)
    {n : ℕ} (hn : S.card ≤ n) :
    PowerSeries.coeff n (splitCharLSeries χ c e S) = 0 := by
  classical
  let _ := Fintype.ofFinite F
  rw [splitCharLSeries_def, TauCeti.Polynomial.coeff_lSeries_eq_sum_monicOfCoeff]
  set r := S.card
  let splitEquiv : (Fin r → F) × (Fin (n - r) → F) ≃ (Fin n → F) :=
    { toFun := fun ⟨c₁, c₂⟩ i ↦ if hi : i.val < r then c₁ ⟨i.val, hi⟩ else c₂ ⟨i.val - r, by omega⟩
      invFun := fun f ↦ (fun i ↦ f ⟨i.val, by omega⟩, fun j ↦ f ⟨r + j.val, by omega⟩)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by simp [i.isLt])
        (funext fun j ↦ by simp [show ¬ r + j.val < r by omega])
      right_inv := fun f ↦ funext fun i ↦ by
        dsimp only; split_ifs with hi
        · rfl
        · exact congrArg f (Fin.ext (by change r + (i.val - r) = i.val; omega)) }
  rw [← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type_right]
  refine sum_eq_zero fun c₂ _ ↦ ?_
  set polyHi : F[X] := X ^ n + ∑ j : Fin (n - r), C (c₂ j) * X ^ (r + j.val)
  have hdecomp : ∀ c₁, TauCeti.Polynomial.monicOfCoeff (splitEquiv (c₁, c₂)) =
      polyHi + ∑ i : Fin r, C (c₁ i) * X ^ (i : ℕ) := fun c₁ ↦ by
    have hsplit : ∑ i : Fin n, C (splitEquiv (c₁, c₂) i) * X ^ (i : ℕ) =
        (∑ i : Fin r, C (c₁ i) * X ^ (i : ℕ)) +
          ∑ j : Fin (n - r), C (c₂ j) * X ^ (r + j.val) := by
      rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hn)), Fin.sum_univ_add]
      congr 1
      · exact sum_congr rfl fun i _ ↦ by simp [splitEquiv, Fin.castAdd, i.isLt]
      · exact sum_congr rfl fun j _ ↦ by
          simp [splitEquiv, Fin.natAdd, show ¬ r + j.val < r by omega]
    have hmon : TauCeti.Polynomial.monicOfCoeff (splitEquiv (c₁, c₂)) =
        X ^ n + ∑ i : Fin n, C (splitEquiv (c₁, c₂) i) * X ^ (i : ℕ) := by
      rw [TauCeti.Polynomial.monicOfCoeff_eq_X_pow_add]; congr 1
      change (∑ i : Fin n, monomial (i : ℕ) (splitEquiv (c₁, c₂) i)) = _
      exact sum_congr rfl fun i _ ↦ C_mul_X_pow_eq_monomial.symm
    rw [hmon, hsplit]; simp only [polyHi]; ring
  have hfac : ∑ c₁, splitPolyWeight χ c e S
        (TauCeti.Polynomial.monicOfCoeff (splitEquiv (c₁, c₂))) =
      (∏ i ∈ S, (χ ^ e i) ((-1 : F) ^ n)) *
        ∑ c₁, ∏ i : S, (χ ^ e i.val) (polyHi.eval (c i.val) + evalDegLTEquiv hc c₁ i) := by
    rw [mul_sum]; refine sum_congr rfl fun c₁ _ ↦ ?_
    rw [splitPolyWeight_eq_prod, TauCeti.Polynomial.natDegree_monicOfCoeff]
    simp_rw [← prod_coe_sort S]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [← map_mul, hdecomp c₁, eval_add, evalDegLTEquiv_apply hc c₁ i]
  have hshift : ∑ v : S → F, ∏ i : S, (χ ^ e i.val) (polyHi.eval (c i.val) + v i) =
      ∑ v : S → F, ∏ i : S, (χ ^ e i.val) (v i) :=
    Equiv.sum_comp (Equiv.addLeft fun i : S ↦ polyHi.eval (c i.val))
      (fun v ↦ ∏ i : S, (χ ^ e i.val) (v i))
  rw [hfac, Equiv.sum_comp (evalDegLTEquiv hc)
    (fun v : S → F ↦ ∏ i : S, (χ ^ e i.val) (polyHi.eval (c i.val) + v i)),
    hshift, ← Fintype.prod_sum]
  obtain ⟨i₀, hi₀, hχ₀⟩ := hnt
  rw [prod_eq_zero (mem_univ (⟨i₀, hi₀⟩ : S)) (MulChar.sum_eq_zero_of_ne_one hχ₀), mul_zero]

/-- Truncated split-product character $L$-polynomial in $\mathbb{C}[X]$ up to degree `D`. -/
noncomputable def splitCharLPoly [Finite F] (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ)
    (S : Finset ι) (D : ℕ) : ℂ[X] :=
  ∑ i ∈ range (D + 1), monomial i (PowerSeries.coeff i (splitCharLSeries χ c e S))

/-- Definitional unfolding of `ExponentialSum.splitCharLPoly`. -/
lemma splitCharLPoly_def [Finite F] (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ) (S : Finset ι)
    (D : ℕ) :
    splitCharLPoly χ c e S D =
      ∑ i ∈ range (D + 1), monomial i (PowerSeries.coeff i (splitCharLSeries χ c e S)) := by rfl

@[simp, grind =]
theorem coeff_splitCharLPoly [Finite F] (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ) (S : Finset ι)
    (D k : ℕ) :
    (splitCharLPoly χ c e S D).coeff k =
      if k ≤ D then PowerSeries.coeff k (splitCharLSeries χ c e S) else 0 := by
  simp only [splitCharLPoly_def, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq, mem_range,
    Nat.lt_succ_iff]

/-- Degree bound `(splitCharLPoly χ c e S D).natDegree ≤ D`. -/
theorem natDegree_splitCharLPoly_le [Finite F] (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ)
    (S : Finset ι) (D : ℕ) :
    (splitCharLPoly χ c e S D).natDegree ≤ D :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by
    rw [coeff_splitCharLPoly]; simp [not_le.mpr hk]

/-- Constant coefficient `(splitCharLPoly χ c e S D).coeff 0 = 1`. -/
@[grind =]
theorem coeff_zero_splitCharLPoly [Finite F] (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ)
    (S : Finset ι) (D : ℕ) :
    (splitCharLPoly χ c e S D).coeff 0 = 1 := by
  rw [coeff_splitCharLPoly]; simp

/-- When `1 ≤ D`, `[X^1] splitCharLPoly χ c e S D` equals
$\sum_{x \in F} \prod_{i \in S} \chi^{e_i}(x - c_i)$. -/
theorem coeff_one_splitCharLPoly [Fintype F] (χ : MulChar F ℂ) (c : ι → F) (e : ι → ℕ)
    (S : Finset ι) {D : ℕ} (hD : 1 ≤ D) :
    (splitCharLPoly χ c e S D).coeff 1 = ∑ x : F, ∏ i ∈ S, (χ ^ e i) (x - c i) := by
  simp only [coeff_splitCharLPoly, hD, ↓reduceIte, coeff_one_splitCharLSeries]

/-- When `S.card ≤ D`, `splitCharLPoly χ c e S D` coerces in $\mathbb{C}\llbracket X \rrbracket$
to the full `splitCharLSeries χ c e S`. -/
theorem coe_splitCharLPoly_eq [Finite F] {χ : MulChar F ℂ} {c : ι → F} {e : ι → ℕ}
    {S : Finset ι} (hc : Set.InjOn c S) (hnt : ∃ i ∈ S, χ ^ e i ≠ 1)
    {D : ℕ} (hD : S.card ≤ D) :
    ((splitCharLPoly χ c e S D : ℂ[X]) : PowerSeries ℂ) = splitCharLSeries χ c e S := by
  ext n; rw [coeff_coe, coeff_splitCharLPoly]
  split_ifs with hle
  · rfl
  · exact (coeff_splitCharLSeries_eq_zero hc hnt (by omega)).symm

/-- `splitCharLPoly χ c e S (S.card - 1)` coerces in $\mathbb{C}\llbracket X \rrbracket$ to the
full `splitCharLSeries χ c e S`. -/
theorem coe_splitCharLPoly_sub_one_eq [Finite F] {χ : MulChar F ℂ} {c : ι → F} {e : ι → ℕ}
    {S : Finset ι} (hc : Set.InjOn c S) (hnt : ∃ i ∈ S, χ ^ e i ≠ 1) :
    ((splitCharLPoly χ c e S (S.card - 1) : ℂ[X]) : PowerSeries ℂ) =
      splitCharLSeries χ c e S := by
  have hpos : 0 < S.card := by obtain ⟨i₀, hi₀, _⟩ := hnt; exact card_pos.mpr ⟨i₀, hi₀⟩
  ext n; rw [coeff_coe, coeff_splitCharLPoly]
  split_ifs with hle
  · rfl
  · exact (coeff_splitCharLSeries_eq_zero hc hnt (by omega)).symm

end SplitCharLSeries

/-! ### 3. Kummer cover of `F(X)` and multi-exponent multiplicative Weil bound -/

section MultiExponentWeil

private lemma norm_mulChar_eq_one {F : Type*} [Field F] [Finite F] (ψ : MulChar F ℂ) {y : F}
    (hy : y ≠ 0) : ‖ψ y‖ = 1 := by
  have hd := orderOf_mulChar_pos ψ
  have hpow : (ψ y) ^ orderOf ψ = 1 := by
    have h := congrArg (fun ξ : MulChar F ℂ ↦ ξ y) (pow_orderOf_eq_one ψ)
    rwa [MulChar.pow_apply' ψ hd.ne' y, MulChar.one_apply (isUnit_iff_ne_zero.mpr hy)] at h
  have hn : ‖ψ y‖ ^ orderOf ψ = 1 := by rw [← norm_pow, hpow, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg _) hlt hd.ne').ne hn
  · exact (one_lt_pow₀ hgt hd.ne').ne' hn

private lemma norm_le_sqrt_of_eval_zetaPoly {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] (hK : IsFunctionField F K) (hex : IsIntegrallyClosedIn F K) {ω : ℂ}
    (h0 : ((zetaPolynomial F K).map (Int.castRingHom ℂ)).eval ω⁻¹ = 0) :
    ‖ω‖ ≤ Real.sqrt (Fintype.card F) := by
  obtain ⟨R, _, _, hRprod, hRtrace⟩ := exists_reciprocalRoots_and_trace_formula hK hex
  have hω_mem : ω ∈ R := by
    rw [hRprod, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
    obtain ⟨p, hp, hp0⟩ := h0
    obtain ⟨α, hαR, rfl⟩ := Multiset.mem_map.mp hp
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero] at hp0
    have hω_ne : ω ≠ 0 := by
      intro h; rw [h, inv_zero, mul_zero] at hp0; exact one_ne_zero hp0
    have hαω : α = ω := by
      have := congrArg (· * ω) hp0.symm
      simpa [mul_assoc, inv_mul_cancel₀ hω_ne] using this
    exact hαω ▸ hαR
  let L := R.toList
  let α : Fin L.length → ℂ := fun i ↦ L.get i
  have hsum_eq : ∀ n : ℕ, ∑ i : Fin L.length, α i ^ n = (R.map (· ^ n)).sum := fun n ↦ by
    rw [show R = (L : Multiset ℂ) from (Multiset.coe_toList R).symm, Multiset.map_coe,
      Multiset.sum_coe, Fin.sum_univ_def]
    congr 1
    exact List.ext_get (by simp) (by simp [α])
  have hcard_pos : 0 < (Nat.card F : ℝ) := by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos (α := F)
  have hsqrt_pos : 0 < Real.sqrt (Nat.card F) := Real.sqrt_pos.mpr hcard_pos
  have hsq : ∀ m : ℕ, Real.sqrt ((Nat.card F : ℝ) ^ m) = (Real.sqrt (Nat.card F)) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) _), ih]
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ‖∑ i : Fin L.length, α i ^ (1 * n)‖ ≤
        (2 * (genus F K : ℝ)) * (Real.sqrt (Nat.card F)) ^ (1 * n) := by
    intro n hn
    simp only [one_mul]
    obtain ⟨F', k', _, _, hsplit, hcomp, hcard_k, _, hex', hF', hgen'⟩ :=
      exists_constantExtension_of_pos hK hex hn
    have _ : Finite k' := Module.finite_of_finite F
    have hcount := rationalPlaceCount_constantExtension hK hex hn hsplit hcomp
    rw [rationalPlaceCount_def] at hcount
    have hweil := abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt hF' hex'
    rw [hcount, hcard_k, hgen'] at hweil
    have htr := hRtrace n hn
    rw [← hsum_eq n] at htr
    have hsub : ∑ i : Fin L.length, α i ^ n =
        Complex.ofReal ((Nat.card F : ℝ) ^ n + 1 - (placeDegreeDivSum F K n : ℝ)) := by
      push_cast; linear_combination htr
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, ← hsq n]
    simpa [Nat.cast_pow] using hweil
  have hall := norm_le_of_power_sum_bound α one_pos hsqrt_pos 1 hbound
  have hmemL : ω ∈ L := Multiset.mem_toList.mpr hω_mem
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmemL
  rw [← Nat.card_eq_fintype_card, ← hi]
  exact hall i

private lemma norm_coeff_one_le_of_roots_bound {P : ℂ[X]} {B : ℝ} (hB : 0 ≤ B)
    (h0 : P.coeff 0 = 1) {D : ℕ} (hdeg : P.natDegree ≤ D)
    (hroots : ∀ ω : ℂ, ω ≠ 0 → P.eval ω⁻¹ = 0 → ‖ω‖ ≤ B) :
    ‖P.coeff 1‖ ≤ D * B := by
  obtain ⟨R, hRcard, hRne, hRprod⟩ := exists_multiset_one_sub_mul_X_eq h0
  have hcoeff01 : ∀ S : Multiset ℂ,
      ((S.map fun α ↦ 1 - C α * X).prod).coeff 0 = 1 ∧
      ((S.map fun α ↦ 1 - C α * X).prod).coeff 1 = -S.sum := by
    intro S
    induction S using Multiset.induction with
    | empty => simp [coeff_one]
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      refine ⟨?_, ?_⟩
      · simp [mul_coeff_zero, ih.1]
      · rw [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul, ih.1, ih.2]; ring
  have hbound : ∀ α ∈ R, ‖α‖ ≤ B := fun α hα ↦ by
    refine hroots α (hRne α hα) ?_
    rw [hRprod, eval_multiset_prod]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr
      ⟨1 - C α * X, Multiset.mem_map.mpr ⟨α, hα, rfl⟩, by simp [mul_inv_cancel₀ (hRne α hα)]⟩)
  have hsum_le : ∀ S : Multiset ℂ, (∀ α ∈ S, ‖α‖ ≤ B) → ‖S.sum‖ ≤ (S.card : ℝ) * B := by
    intro S hS
    induction S using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm ((s.card : ℝ) * B) B]
      exact (norm_add_le _ _).trans (add_le_add (hS a (Multiset.mem_cons_self _ _))
        (ih fun x hx ↦ hS x (Multiset.mem_cons_of_mem hx)))
  calc ‖P.coeff 1‖ = ‖-R.sum‖ := by rw [hRprod, (hcoeff01 R).2]
    _ = ‖R.sum‖ := norm_neg _
    _ ≤ (R.card : ℝ) * B := hsum_le R hbound
    _ ≤ (D : ℝ) * B := by
      gcongr; exact_mod_cast hRcard.trans_le hdeg

private lemma norm_le_sqrt_of_eval_one_sub_X_pow {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hd : 0 < d) {ω : ℂ} (h0 : (1 - (X : ℂ[X]) ^ d).eval ω⁻¹ = 0) :
    ‖ω‖ ≤ Real.sqrt (Fintype.card F) := by
  simp only [eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero] at h0
  have h1 : ‖ω⁻¹‖ ^ d = 1 := by rw [← norm_pow, h0.symm, norm_one]
  have hnorm_inv : ‖ω⁻¹‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ (norm_nonneg _) hlt hd.ne').ne h1
    · exact (one_lt_pow₀ hgt hd.ne').ne' h1
  rw [norm_inv, inv_eq_one] at hnorm_inv
  exact hnorm_inv ▸ Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))

private lemma irreducible_X_pow_sub_C_of_ord_not_dvd {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hd_pos : 0 < d) (hd : d ∣ Fintype.card F - 1) (u : RatFunc F)
    (hord : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d → ∃ P : Place F (RatFunc F), ¬ (ℓ : ℤ) ∣ P.ord u) :
    Irreducible (X ^ d - C u : (RatFunc F)[X]) := by
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (F := F) hd_pos hd
  have hζ_rf : IsPrimitiveRoot (algebraMap F (RatFunc F) ζ) d :=
    hζ.map_of_injective (algebraMap F (RatFunc F)).injective
  refine TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot hζ_rf fun ℓ hℓ hℓd c hc ↦ ?_
  obtain ⟨P, hP⟩ := hord ℓ hℓ hℓd
  exact hP ⟨P.ord c, by rw [← hc, P.ord_pow]⟩

private lemma isIntegrallyClosedIn_adjoinRoot_X_pow_sub_C {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hd_pos : 0 < d) (hd : d ∣ Fintype.card F - 1) (u : RatFunc F)
    (hord : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d → ∃ P : Place F (RatFunc F), ¬ (ℓ : ℤ) ∣ P.ord u)
    [Fact (Irreducible (X ^ d - C u : (RatFunc F)[X]))] :
    IsIntegrallyClosedIn F (AdjoinRoot (X ^ d - C u : (RatFunc F)[X])) := by
  let K := AdjoinRoot (X ^ d - C u : (RatFunc F)[X])
  set y : K := AdjoinRoot.root (X ^ d - C u : (RatFunc F)[X])
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hmon : (X ^ d - C u : (RatFunc F)[X]).Monic := monic_X_pow_sub_C u hd_pos.ne'
  have hy_pow : y ^ d = algebraMap (RatFunc F) K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : (RatFunc F)[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0; exact sub_eq_zero.mp h0
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  let _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmon.ne_zero).finite
  have hfin : Module.finrank (RatFunc F) K = d := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim hmon.ne_zero,
      natDegree_X_pow_sub_C]
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (F := F) hd_pos hd
  refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun c hc ↦ ?_
  let k' := F⟮c⟯; let E := constantCompositum (RatFunc F) k' K
  let _ : FiniteDimensional F k' := IntermediateField.adjoin.finiteDimensional hc.isIntegral
  have _ : Finite k' := Module.finite_of_finite F
  let _ : Algebra.IsSeparable F k' := inferInstance
  let _ : Algebra k' E := constantCompositumAlgebra (RatFunc F) k' K
  have _ : IsScalarTower F k' E := isScalarTower_base_constantCompositum F (RatFunc F) k' K
  have _ : IsScalarTower k' E K := isScalarTower_constantCompositum (RatFunc F) k' K
  have hcomp : constantCompositum (RatFunc F) k' E = ⊤ :=
    (constantCompositum_eq_top_iff (RatFunc F) k' K E).mpr rfl
  let _ : FiniteDimensional (RatFunc F) E :=
    finiteDimensional_of_constantCompositum_eq_top (k := F) hcomp
  let _ : FiniteDimensional E K := FiniteDimensional.right (RatFunc F) E K
  have hK_gen : E⟮y⟯ = ⊤ := top_unique fun z _ ↦
    (IntermediateField.adjoin_le_iff.mpr fun w hw ↦ by
      simp only [Set.mem_singleton_iff] at hw; subst hw
      exact IntermediateField.mem_adjoin_simple_self E y :
        (RatFunc F)⟮y⟯ ≤ (E⟮y⟯).restrictScalars _) (by rw [hgen]; trivial)
  have hζE : IsPrimitiveRoot (algebraMap (RatFunc F) E (algebraMap F (RatFunc F) ζ)) d :=
    (hζ.map_of_injective (algebraMap F (RatFunc F)).injective).map_of_injective
      (algebraMap (RatFunc F) E).injective
  obtain ⟨w, _, hw_pow⟩ := TauCeti.exists_pow_finrank_eq_algebraMap hζE
    (by rw [hy_pow, ← IsScalarTower.algebraMap_apply (RatFunc F) E K]) hK_gen
  set m := Module.finrank E K; set r := Module.finrank (RatFunc F) E
  have hrm : r * m = d := (Module.finrank_mul_finrank (RatFunc F) E K).trans hfin
  rw [show d / m = r by rw [← hrm, Nat.mul_div_cancel _ Module.finrank_pos]] at hw_pow
  have hr1 : r = 1 := by
    by_contra hrne1
    obtain ⟨ℓ, hℓ, hℓr⟩ := Nat.exists_prime_and_dvd hrne1
    obtain ⟨P, hP⟩ := hord ℓ hℓ (hℓr.trans ⟨m, hrm.symm⟩)
    obtain ⟨Q_F, hQF⟩ :=
      Place.restrict_surjective_of_finiteDimensional (k' := F) (F' := E) hF hF.finite_extension P
    let Q : Place k' E := Place.constantsEquiv F k' E Q_F
    have he1 : Q_F.ramificationIdx (RatFunc F) = 1 := by
      simpa only [Q, Place.ramificationIdx_def, Place.valuation_constantsEquiv] using
        Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := F) hcomp Q
    have hord_eq : Q_F.ord (algebraMap (RatFunc F) E u) = P.ord u := by
      have h := Place.ord_algebraMap_restrict (k := F) (k' := F) (F := RatFunc F) (F' := E) Q_F u
      change Q_F.restrict F (RatFunc F) = P at hQF
      rwa [he1, hQF, Nat.cast_one, one_mul] at h
    exact hP (dvd_trans (Int.natCast_dvd_natCast.mpr hℓr)
      ⟨Q_F.ord w, by rw [← hord_eq, ← hw_pow, Q_F.ord_pow]⟩)
  have hcE : c ∈ E := algebraMap_mem_constantCompositum (RatFunc F) k' K
    ⟨c, IntermediateField.mem_adjoin_simple_self F c⟩
  rw [IntermediateField.finrank_eq_one_iff.mp hr1, IntermediateField.mem_bot] at hcE
  obtain ⟨f, hf⟩ := hcE
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp (hf ▸ hc.isIntegral))
  exact ⟨a, by rw [IsScalarTower.algebraMap_apply F (RatFunc F) K, ha, hf]⟩

private lemma algebraMap_mem_integers_adicOfIrreducible {F : Type*} [Field F] {q : F[X]}
    (hq : Irreducible q) (r : F[X]) :
    algebraMap F[X] (RatFunc F) r ∈ (Place.adicOfIrreducible hq).integers := by
  rw [Place.mem_integers_iff_ord_nonneg, Place.ord_adicOfIrreducible_algebraMap hq]
  exact Nat.cast_nonneg _

private lemma norm_residue_X_sub_C_adicOfIrreducible {F : Type*} [Field F] {q : F[X]}
    (hqm : q.Monic) (hqi : Irreducible q) (a : F)
    (hf : algebraMap F[X] (RatFunc F) (X - C a) ∈ (Place.adicOfIrreducible hqi).integers) :
    Algebra.norm F (IsLocalRing.residue (Place.adicOfIrreducible hqi).integers ⟨_, hf⟩) =
      (-1 : F) ^ q.natDegree * q.eval a := by
  revert hf; rw [Place.adicOfIrreducible_def hqi]; intro hf
  set P := Place.ofPrime F (RatFunc F) (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi)
  rw [show IsLocalRing.residue P.integers ⟨_, hf⟩ =
      algebraMap F[X] P.ResidueField (X - C a) by rw [Place.algebraMap_residueField]; congr 1,
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk F
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm,
    Algebra.norm_eq_of_algEquiv]
  change Algebra.norm F (AdjoinRoot.mk q (X - C a)) = (-1 : F) ^ q.natDegree * q.eval a
  have _ : Fact (Irreducible q) := ⟨hqi⟩
  have hfr : Module.finrank F (AdjoinRoot q) = q.natDegree := by
    rw [(AdjoinRoot.powerBasis hqi.ne_zero).finrank, AdjoinRoot.powerBasis_dim hqi.ne_zero]
  rw [show AdjoinRoot.mk q (X - C a) =
        algebraMap F (AdjoinRoot q) (-1) * (AdjoinRoot.of q a - AdjoinRoot.root q) by
      rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_neg, map_one]; ring,
    map_mul, Algebra.norm_algebraMap, hfr, AdjoinRoot.norm_algebraMap_sub_root hqm a]

private lemma ord_prod_X_sub_C_pow_adicOfIrreducible {F ι : Type*} [Field F] [DecidableEq F]
    (S : Finset ι) (c : ι → F) (e : ι → ℕ)
    {q : F[X]} (hqm : q.Monic) (hqi : Irreducible q) :
    let u : RatFunc F := algebraMap F[X] (RatFunc F) (∏ i ∈ S, (X - C (c i)) ^ e i)
    (Place.adicOfIrreducible hqi).ord u =
      ∑ i ∈ S, if q = X - C (c i) then (e i : ℤ) else 0 := by
  intro u
  set P := Place.adicOfIrreducible hqi
  have hu_eq : u = ∏ i ∈ S, (RatFunc.X - RatFunc.C (c i)) ^ e i := by
    simp only [u, map_prod, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [hu_eq, P.ord_prod S (f := fun i ↦ (RatFunc.X - RatFunc.C (c i)) ^ e i)
    fun i _ ↦ pow_ne_zero _ (RatFunc.X_sub_C_ne_zero (c i))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [P.ord_pow]
  split_ifs with hq
  · subst hq; rw [Place.ord_adicOfIrreducible_X_sub_C_self, mul_one]
  · have hna : ¬ Associated q (X - C (c i)) := fun hass ↦
      hq (eq_of_monic_of_associated hqm (monic_X_sub_C (c i)) hass)
    rw [Place.ord_adicOfIrreducible_X_sub_C_of_not_associated hqi hna, mul_zero]

private lemma map_ratCast_seqZeta (a : ℕ → ℚ) :
    PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta a) =
      PowerSeries.seqZeta (fun n ↦ (a n : ℂ)) := by
  set L := PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta a)
  set R := PowerSeries.seqZeta (fun n ↦ (a n : ℂ))
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp [L, R, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_seqZeta]
    | succ k =>
      have hQ := congrArg (PowerSeries.coeff k) (PowerSeries.mk_succ_mul_seqZeta a)
      have hC := congrArg (PowerSeries.coeff k)
        (PowerSeries.mk_succ_mul_seqZeta (fun m ↦ (a m : ℂ)))
      rw [PowerSeries.coeff_derivative] at hQ hC
      have hQ' := congrArg (Rat.castHom ℂ) hQ
      simp only [PowerSeries.coeff_mul, map_sum, map_mul, PowerSeries.coeff_mk, map_add,
        map_natCast, map_one] at hQ' hC
      have hsum : (∑ x ∈ antidiagonal k,
            (a (x.1 + 1) : ℂ) * ((PowerSeries.coeff x.2 (PowerSeries.seqZeta a) : ℚ) : ℂ)) =
          ∑ x ∈ antidiagonal k, (a (x.1 + 1) : ℂ) * (PowerSeries.coeff x.2) R := by
        refine sum_congr rfl fun x hx ↦ ?_
        rw [mem_antidiagonal] at hx
        have hih := ih x.2 (by omega)
        simpa [L, PowerSeries.coeff_map] using congrArg ((a (x.1 + 1) : ℂ) * ·) hih
      have heq : (PowerSeries.coeff (k + 1) L) * ((k + 1 : ℕ) : ℂ) =
          (PowerSeries.coeff (k + 1) R) * ((k + 1 : ℕ) : ℂ) := by
        have h1 : (PowerSeries.coeff (k + 1) L) * ((k + 1 : ℕ) : ℂ) =
            ∑ x ∈ antidiagonal k,
              (a (x.1 + 1) : ℂ) * ((PowerSeries.coeff x.2 (PowerSeries.seqZeta a) : ℚ) : ℂ) := by
          simpa [L, PowerSeries.coeff_map] using hQ'.symm
        rw [h1, hsum]; simpa using hC
      exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) heq

private noncomputable def monicIrredsLe (F : Type*) [Field F] [Finite F] [DecidableEq F]
    (n : ℕ) : Finset F[X] :=
  (TauCeti.finite_monicIrreducible_natDegree_le F n).toFinset.image Subtype.val

private lemma mem_monicIrredsLe {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {n : ℕ} {q : F[X]} :
    q ∈ monicIrredsLe F n ↔ q.Monic ∧ Irreducible q ∧ q.natDegree ≤ n := by
  simp only [monicIrredsLe, mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Subtype.exists]
  exact ⟨fun ⟨p, ⟨hm, hi⟩, hd, hpq⟩ ↦ hpq ▸ ⟨hm, hi, hd⟩,
    fun ⟨hm, hi, hd⟩ ↦ ⟨q, ⟨hm, hi⟩, hd, rfl⟩⟩

private lemma lSeriesPowerSum_eq_sum_monicIrredsLe {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (w : F[X] → ℂ) {n : ℕ} (hn : 0 < n) :
    TauCeti.Polynomial.lSeriesPowerSum w n =
      ∑ q ∈ monicIrredsLe F n,
        if q.natDegree ∣ n then (q.natDegree : ℂ) * w q ^ (n / q.natDegree) else 0 := by
  classical
  have hS : ∀ P : F[X], P ∈ (monicIrredsLe F n).filter (fun q ↦ q.natDegree ∣ n) ↔
      P.Monic ∧ Irreducible P ∧ P.natDegree ∣ n ∧ n ≠ 0 := fun P ↦ by
    simp only [mem_filter, mem_monicIrredsLe]
    exact ⟨fun ⟨⟨hm, hi, _⟩, hd⟩ ↦ ⟨hm, hi, hd, hn.ne'⟩,
      fun ⟨hm, hi, hd, _⟩ ↦ ⟨⟨hm, hi, Nat.le_of_dvd hn hd⟩, hd⟩⟩
  rw [TauCeti.Polynomial.lSeriesPowerSum_eq_sum w hS, Finset.sum_filter]

private lemma map_zetaSeries_complex_eq_seqZeta {F L : Type*} [Field F] [Finite F] [Field L]
    [Algebra F L] (hL : IsFunctionField F L) :
    PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F L) =
      PowerSeries.seqZeta (fun n ↦ (placeDegreeDivSum F L n : ℂ)) := by
  let _ := Fintype.ofFinite F
  rw [show PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F L) =
      PowerSeries.map (Rat.castHom ℂ) (PowerSeries.map (Int.castRingHom ℚ) (zetaSeries F L)) by
        ext k; simp, map_zetaSeries_eq_seqZeta hL, map_ratCast_seqZeta]
  exact PowerSeries.seqZeta_congr fun _ _ ↦ by simp

private lemma prod_eulerFactor_complex_eq_seqZeta {κ : Type*} (S : Finset κ) (deg : κ → ℕ)
    (hpos : ∀ i ∈ S, 0 < deg i) :
    (∏ i ∈ S, PowerSeries.eulerFactor ℂ (deg i)) =
      PowerSeries.seqZeta (fun n ↦ ∑ i ∈ S, if deg i ∣ n then (deg i : ℂ) else 0) := by
  rw [PowerSeries.seqZeta_sum]
  refine prod_congr rfl fun i hi ↦ ?_
  rw [← show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.eulerFactor ℚ (deg i)) =
      PowerSeries.eulerFactor ℂ (deg i) by ext k; simp [PowerSeries.coeff_eulerFactor],
    PowerSeries.eulerFactor_eq_seqZeta (hpos i hi), map_ratCast_seqZeta]
  exact PowerSeries.seqZeta_congr fun _ _ ↦ by split_ifs <;> simp

private lemma finset_gcd_mul_left {ι : Type*} (S : Finset ι) (g : ℕ) (e : ι → ℕ) :
    S.gcd (fun i ↦ g * e i) = g * S.gcd e := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.gcd_insert, Finset.gcd_insert, ih]
    change Nat.gcd (g * e a) (g * s.gcd e) = g * Nat.gcd (e a) (s.gcd e)
    rw [Nat.gcd_mul_left]

private lemma placeDegreeDivSum_split_fiberwise {F : Type*} {L : Type*} [Field F] [Finite F]
    [DecidableEq F] [Field L] [Algebra F L] [DecidableEq (Place F L)]
    (hL : IsFunctionField F L) (res : Place F L → Place F (RatFunc F))
    (hdeg : ∀ Q : Place F L, (res Q).degree ≤ Q.degree)
    (S : Finset (Place F L)) (S_F : Finset (Place F (RatFunc F)))
    (hsub : ∀ Q : Place F L, res Q ∈ S_F → Q ∈ S)
    (hinf : Place.infty F ∈ S_F) (toPoly : Place F L → F[X])
    (hto : ∀ Q, res Q ≠ Place.infty F →
      ∃ (q : F[X]) (_ : q.Monic) (hqi : Irreducible q),
        toPoly Q = q ∧ res Q = Place.adicOfIrreducible hqi)
    (n : ℕ) (hn : 0 < n) :
    (placeDegreeDivSum F L n : ℂ) =
      (∑ P ∈ S, if P.degree ∣ n then (P.degree : ℂ) else 0) +
      ∑ q ∈ monicIrredsLe F n,
        ∑ Q ∈ ((Place.finite_setOf_degree_le hL n).toFinset.filter (· ∉ S)).filter
          (fun Q ↦ toPoly Q = q), if Q.degree ∣ n then (Q.degree : ℂ) else 0 := by
  have hsupp : (Function.support fun P : Place F L ↦ if P.degree ∣ n then P.degree else 0) ⊆
      ((Place.finite_setOf_degree_le hL n).toFinset : Set (Place F L)) := fun P hP ↦ by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
    exact (Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hP.1)
  rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsupp, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_zero]
  rw [← sum_filter_add_sum_filter_not _ (· ∈ S)]
  congr 1
  · refine sum_subset (fun _ hP ↦ (mem_filter.mp hP).2) fun P hP hnot ↦ ?_
    by_cases hdvd : P.degree ∣ n
    · exact absurd (mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hdvd), hP⟩)
        hnot
    · simp [hdvd]
  · refine (sum_fiberwise_of_maps_to (t := monicIrredsLe F n) (g := toPoly)
      (fun Q hQ ↦ ?_) _).symm
    obtain ⟨hQdeg, hQnot⟩ := mem_filter.mp hQ
    obtain ⟨q, hqm, hqi, htoQ, hQr⟩ := hto Q fun h ↦ hQnot (hsub Q (h ▸ hinf))
    rw [htoQ, mem_monicIrredsLe]
    have hle : q.natDegree ≤ Q.degree := by
      rw [← Place.degree_adicOfIrreducible hqi, ← hQr]
      exact hdeg Q
    exact ⟨hqm, hqi, hle.trans ((Set.Finite.mem_toFinset _).mp hQdeg)⟩

private lemma filter_toPoly_eq_empty_of_bad {F : Type*} {L : Type*} [Field F]
    [DecidableEq F] [Field L] [Algebra F L]
    (res : Place F L → Place F (RatFunc F)) (T : Finset (Place F L))
    (S_F : Finset (Place F (RatFunc F))) (hT : ∀ Q ∈ T, res Q ∉ S_F)
    (toPoly : Place F L → F[X])
    (hto : ∀ Q, res Q ≠ Place.infty F →
      ∃ (q : F[X]) (_ : q.Monic) (hqi : Irreducible q),
        toPoly Q = q ∧ res Q = Place.adicOfIrreducible hqi)
    {q : F[X]} (hqi : Irreducible q) (hqS : Place.adicOfIrreducible hqi ∈ S_F)
    (hinf : Place.infty F ∈ S_F) :
    T.filter (fun Q ↦ toPoly Q = q) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro Q hQ
  obtain ⟨hQT, htoQ⟩ := mem_filter.mp hQ
  obtain ⟨q', _, _, hto', hQr⟩ := hto Q fun h ↦ hT Q hQT (h ▸ hinf)
  have hqq' : q' = q := hto'.symm.trans htoQ
  subst hqq'
  exact hT Q hQT (hQr ▸ hqS)

private lemma placeDegreeDivSum_kummer_split_prod {F : Type*} [Field F] [Fintype F]
    [DecidableEq (Place F (RatFunc F))] {ι : Type*} (S : Finset ι)
    (c : ι → F) {η : MulChar F ℂ} {d : ℕ} (hd_ord : orderOf η = d)
    (hd_pos : 0 < d) (hd_dvd : d ∣ Fintype.card F - 1) {e : ι → ℕ}
    (he_pos : ∀ i ∈ S, 0 < e i) {u : RatFunc F}
    (hu_eq : u = algebraMap F[X] (RatFunc F) (∏ i ∈ S, (X - C (c i)) ^ e i))
    (hu_ne : u ≠ 0) {K : Type*} [Field K] [Algebra (RatFunc F) K]
    [FiniteDimensional (RatFunc F) K] [Algebra F K] [IsScalarTower F (RatFunc F) K]
    [DecidableEq (Place F K)] (y : K) (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hmin : minpoly (RatFunc F) y = X ^ d - C u) {n : ℕ} (hn : 0 < n) :
    let S_F : Finset (Place F (RatFunc F)) :=
      insert (Place.infty F) (S.image fun i ↦ Place.adicOfIrreducible (irreducible_X_sub_C (c i)))
    let S_K : Finset (Place F K) :=
      S_F.biUnion fun P ↦
        (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
    (placeDegreeDivSum F K n : ℂ) + (∑ P ∈ S_F, if P.degree ∣ n then (P.degree : ℂ) else 0) =
      (placeDegreeDivSum F (RatFunc F) n : ℂ) +
        (∑ Q ∈ S_K, if Q.degree ∣ n then (Q.degree : ℂ) else 0) +
        ∑ j ∈ Ico 1 d, TauCeti.Polynomial.lSeriesPowerSum (splitPolyWeight (η ^ j) c e S) n := by
  classical
  intro S_F S_K
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hF.finite_extension
  have hmem_SK : ∀ Q : Place F K, Q ∈ S_K ↔ Q.restrict F (RatFunc F) ∈ S_F := fun Q ↦ by
    change Q ∈ S_F.biUnion (fun P ↦
      (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset) ↔ _
    rw [mem_biUnion]
    exact ⟨fun ⟨P, hP, hQr⟩ ↦ ((Set.Finite.mem_toFinset _).mp hQr) ▸ hP,
      fun h ↦ ⟨Q.restrict F (RatFunc F), h, (Set.Finite.mem_toFinset _).mpr rfl⟩⟩
  set T_K := (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ S_K)
  set T_F := (Place.finite_setOf_degree_le hF n).toFinset.filter (· ∉ S_F)
  let toPolyF : Place F (RatFunc F) → F[X] := fun P ↦
    match (Place.ratFuncEquivMonicIrreducible F).symm P with | none => 0 | some q => q.val
  let toPolyK : Place F K → F[X] := fun Q ↦ toPolyF (Q.restrict F (RatFunc F))
  have htoPoly : ∀ P : Place F (RatFunc F), P ≠ Place.infty F →
      ∃ (q : F[X]) (_ : q.Monic) (hqi : Irreducible q),
        toPolyF P = q ∧ P = Place.adicOfIrreducible hqi := fun P hne ↦ by
    rcases hopt : (Place.ratFuncEquivMonicIrreducible F).symm P with _ | ⟨q, hqm, hqi⟩
    · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at this
      exact absurd this hne
    · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at this
      exact ⟨q, hqm, hqi, by simp [toPolyF, hopt], this⟩
  have hmatch : ∀ q ∈ monicIrredsLe F n,
      (∑ Q ∈ T_K.filter (fun Q ↦ toPolyK Q = q), if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
      (∑ P ∈ T_F.filter (fun P ↦ toPolyF P = q), if P.degree ∣ n then (P.degree : ℂ) else 0) +
      ∑ j ∈ Ico 1 d,
        if q.natDegree ∣ n then
          (q.natDegree : ℂ) * (splitPolyWeight (η ^ j) c e S q) ^ (n / q.natDegree) else 0 := by
    intro q hq
    obtain ⟨hqm, hqi, hqle⟩ := mem_monicIrredsLe.mp hq
    set P := Place.adicOfIrreducible hqi
    have hP_deg : P.degree = q.natDegree := Place.degree_adicOfIrreducible hqi
    have hq_pos : 0 < q.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
    by_cases hbad : ∃ i ∈ S, q = X - C (c i)
    · obtain ⟨i₀, hi₀, hqi₀⟩ := hbad
      have hP_in_SF : P ∈ S_F :=
        mem_insert_of_mem (mem_image.mpr ⟨i₀, hi₀, by subst hqi₀; rfl⟩)
      have hTK_empty := filter_toPoly_eq_empty_of_bad
        (fun Q : Place F K ↦ Q.restrict F (RatFunc F))
        T_K S_F (fun Q hQ ↦ (hmem_SK Q).not.mp (mem_filter.mp hQ).2) toPolyK
        (fun Q hne ↦ htoPoly (Q.restrict F (RatFunc F)) hne) hqi hP_in_SF (mem_insert_self _ _)
      have hTF_empty := filter_toPoly_eq_empty_of_bad id T_F S_F
        (fun P' hP' ↦ (mem_filter.mp hP').2) toPolyF
        htoPoly hqi hP_in_SF (mem_insert_self _ _)
      have hw0 : ∀ j, splitPolyWeight (η ^ j) c e S q = 0 := fun j ↦ by
        rw [splitPolyWeight_eq_prod]
        exact prod_eq_zero hi₀ (by
          rw [hqi₀, eval_sub, eval_X, eval_C, sub_self, mul_zero,
            MulChar.map_nonunit _ not_isUnit_zero])
      rw [hTK_empty, hTF_empty, sum_empty, sum_empty, zero_add]
      refine (sum_eq_zero fun j _ ↦ ?_).symm
      by_cases hqn : q.natDegree ∣ n
      · have hk_pos : 0 < n / q.natDegree := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
        simp [hqn, hw0 j, zero_pow hk_pos.ne']
      · simp [hqn]
    · have hP_notin_SF : P ∉ S_F := by
        rw [mem_insert]; rintro (hinf | h0)
        · exact Place.adicOfIrreducible_ne_infty hqi hinf
        · obtain ⟨i, hi, hPi⟩ := mem_image.mp h0
          exact hbad ⟨i, hi, (eq_of_monic_of_associated (monic_X_sub_C (c i)) hqm
            ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff
              (irreducible_X_sub_C (c i)) hqi).mp hPi)).symm⟩
      have hTF_sing : T_F.filter (fun P' ↦ toPolyF P' = q) = {P} := by
        ext P'; simp only [mem_filter, mem_singleton, T_F, Set.Finite.mem_toFinset]
        refine ⟨fun ⟨⟨_, hP'not⟩, hto⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨by
          change P.degree ≤ n; rw [hP_deg]; exact hqle, hP_notin_SF⟩, by
          simp only [toPolyF, show P = Place.adicOfIrreducible hqi from rfl,
            Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible F ⟨q, hqm, hqi⟩]⟩⟩
        obtain ⟨q', _, _, hto', hP'eq⟩ := htoPoly P' fun h ↦ hP'not (h ▸ mem_insert_self _ _)
        have hqq' : q' = q := hto'.symm.trans hto; subst hqq'; exact hP'eq
      rw [hTF_sing, sum_singleton, hP_deg]
      set fib := (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
      rw [show (∑ Q ∈ T_K.filter (fun Q ↦ toPolyK Q = q),
            if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
          ∑ Q ∈ fib, if Q.degree ∣ n then (Q.degree : ℂ) else 0 by
        refine sum_subset (fun Q hQ ↦ by
          obtain ⟨hQT, hto⟩ := mem_filter.mp hQ
          obtain ⟨q', _, _, hto', hQr⟩ := htoPoly (Q.restrict F (RatFunc F))
            fun h ↦ (mem_filter.mp hQT).2 ((hmem_SK Q).mpr (h ▸ mem_insert_self _ _))
          have hqq' : q' = q := hto'.symm.trans hto; subst hqq'
          exact (Set.Finite.mem_toFinset _).mpr hQr) fun Q hQ hnot ↦ ?_
        · by_cases hdvd : Q.degree ∣ n
          · exfalso; apply hnot
            have hQr : Q.restrict F (RatFunc F) = P := (Set.Finite.mem_toFinset _).mp hQ
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
              (Nat.le_of_dvd hn hdvd), (hmem_SK Q).not.mpr (hQr ▸ hP_notin_SF)⟩, ?_⟩
            simp only [toPolyK, toPolyF, hQr, show P = Place.adicOfIrreducible hqi from rfl,
              Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible F ⟨q, hqm, hqi⟩]
          · simp [hdvd]]
      by_cases hqn : q.natDegree ∣ n
      · simp only [hqn, ↓reduceIte]
        set k := n / q.natDegree
        have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
        have hk_mul : q.natDegree * k = n := Nat.mul_div_cancel' hqn
        have hterm : ∀ Q ∈ fib,
            (if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
            (q.natDegree : ℂ) *
              (if Place.relativeDegree F (RatFunc F) Q ∣ k then
                (Place.relativeDegree F (RatFunc F) Q : ℂ) else 0) := fun Q hQ ↦ by
          have hQdeg : Q.degree = q.natDegree * Place.relativeDegree F (RatFunc F) Q := by
            rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q,
              (Set.Finite.mem_toFinset _).mp hQ, hP_deg]
          have hdvd_iff : Q.degree ∣ n ↔ Place.relativeDegree F (RatFunc F) Q ∣ k := by
            rw [hQdeg, ← hk_mul, mul_dvd_mul_iff_left hq_pos.ne']
          by_cases h1 : Q.degree ∣ n
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
              ite_eq_left_iff.mpr fun h ↦ absurd (hdvd_iff.mp h1) h, hQdeg, Nat.cast_mul]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_right_iff.mpr fun h ↦ absurd (hdvd_iff.mpr h) h1, mul_zero]
        rw [sum_congr rfl hterm, ← mul_sum]
        have hu_ord0 : P.ord u = 0 := by
          rw [hu_eq, ord_prod_X_sub_C_pow_adicOfIrreducible S c e hqm hqi]
          exact sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun hqeq ↦ absurd ⟨i, hi, hqeq⟩ hbad
        have hu_mem : u ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
        set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨u, hu_mem⟩
        have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
          have hpos := (P.mem_maximalIdeal_iff_ord_pos hu_ne).mp
            ((IsLocalRing.residue_eq_zero_iff _).mp h0)
          change 0 < P.ord u at hpos; omega
        set φ : P.integers[X] := X ^ d - C ⟨u, hu_mem⟩
        have hφ_min : φ.map (algebraMap P.integers (RatFunc F)) = minpoly (RatFunc F) y := by
          rw [hmin]; simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]; rfl
        have _ := P.finiteDimensional_residueField hF
        have _ : Finite P.ResidueField := Module.finite_of_finite F
        have hdL : (d : P.ResidueField) ≠ 0 := by
          rw [← map_natCast (algebraMap F P.ResidueField)]
          exact (_root_.map_ne_zero _).mpr (natCast_ne_zero_of_dvd_card_sub_one hd_dvd)
        have hsep := separable_X_pow_sub_C c₀ hdL hc₀_ne
        have hmonP : (X ^ d - C c₀ : P.ResidueField[X]).Monic := monic_X_pow_sub_C c₀ hd_pos.ne'
        let _ : DecidableEq P.ResidueField := Classical.decEq _
        set Sfac := (UniqueFactorizationMonoid.normalizedFactors
          (X ^ d - C c₀ : P.ResidueField[X])).toFinset
        have hprod_fac : ∏ γ : Sfac, (γ : P.ResidueField[X]) =
            φ.map (IsLocalRing.residue P.integers) := by
          rw [show φ.map (IsLocalRing.residue P.integers) = X ^ d - C c₀ by simp [φ, c₀],
            show (∏ γ : Sfac, (γ : P.ResidueField[X])) = ∏ γ ∈ Sfac, γ from
              prod_coe_sort Sfac (fun γ ↦ γ),
            prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
              ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hmonP.ne_zero).mp
                hsep.squarefree),
            Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hmonP.ne_zero,
            hmonP.normalize_eq_self]
        obtain ⟨eFac, heFac⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue
          (k := F) (k' := F) hF P hgen hφ_min (ι := Sfac) (γ := Subtype.val)
          (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
            (Multiset.mem_toFinset.mp i.property)).2.1)
          (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
            (Multiset.mem_toFinset.mp i.property)).1)
          Subtype.val_injective hprod_fac
        have hsum_fib : (∑ Q ∈ fib, if Place.relativeDegree F (RatFunc F) Q ∣ k then
            (Place.relativeDegree F (RatFunc F) Q : ℂ) else 0) =
            ∑ γ ∈ Sfac, if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0 :=
          (Finset.sum_bij (fun γ hγ ↦ (eFac ⟨γ, hγ⟩).val)
            (fun γ hγ ↦ (Set.Finite.mem_toFinset _).mpr (eFac ⟨γ, hγ⟩).property)
            (fun _ _ _ _ h ↦ congrArg Subtype.val (eFac.injective (Subtype.ext h)))
            (fun Q hQ ↦ ⟨(eFac.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).val,
              (eFac.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).property, by simp⟩)
            fun γ hγ ↦ by rw [heFac ⟨γ, hγ⟩]).symm
        rw [hsum_fib, show Sfac = (UniqueFactorizationMonoid.normalizedFactors
            (X ^ orderOf η - C c₀ : P.ResidueField[X])).toFinset by rw [hd_ord],
          sum_natDegree_factors_X_pow_sub_C η hc₀_ne hk_pos, hd_ord, mul_add, mul_one, mul_sum]
        congr 1; refine sum_congr rfl fun j _ ↦ ?_
        have hnorm_c0 : Algebra.norm F c₀ =
            ∏ i ∈ S, ((-1 : F) ^ q.natDegree * q.eval (c i)) ^ e i := by
          have hu_int : (⟨u, hu_mem⟩ : P.integers) =
              ∏ i ∈ S, (⟨algebraMap F[X] (RatFunc F) (X - C (c i)),
                algebraMap_mem_integers_adicOfIrreducible hqi (X - C (c i))⟩ :
                  P.integers) ^ e i :=
            Subtype.ext (by
              have hval : P.integers.subtype ⟨u, hu_mem⟩ =
                  P.integers.subtype (∏ i ∈ S, (⟨algebraMap F[X] (RatFunc F) (X - C (c i)),
                    algebraMap_mem_integers_adicOfIrreducible hqi (X - C (c i))⟩ :
                      P.integers) ^ e i) := by
                rw [map_prod]; simp only [ValuationSubring.coe_subtype, map_pow, hu_eq, map_prod]
              exact hval)
          rw [show c₀ = IsLocalRing.residue P.integers ⟨u, hu_mem⟩ from rfl, hu_int,
            map_prod, map_prod]
          exact prod_congr rfl fun i _ ↦ by
            rw [map_pow, map_pow, norm_residue_X_sub_C_adicOfIrreducible hqm hqi (c i)]
        rw [hnorm_c0, splitPolyWeight_eq_prod, map_prod]
        congr 1; congr 1
        refine prod_congr rfl fun i hi ↦ ?_
        rw [map_pow, ← MulChar.pow_apply' (η ^ j) (he_pos i hi).ne']
      · simp only [hqn, ↓reduceIte, sum_const_zero, add_zero]
        refine sum_eq_zero fun Q hQ ↦ ite_eq_right_iff.mpr fun hdvd ↦ (hqn ?_).elim
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q,
          (Set.Finite.mem_toFinset _).mp hQ, hP_deg] at hdvd
        exact dvd_trans (dvd_mul_right _ _) hdvd
  have hdegK : ∀ Q : Place F K, (Q.restrict F (RatFunc F)).degree ≤ Q.degree := fun Q ↦ by
    rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q]
    exact Nat.le_mul_of_pos_right _ (Place.one_le_relativeDegree F (RatFunc F) Q)
  rw [placeDegreeDivSum_split_fiberwise hK (fun Q : Place F K ↦ Q.restrict F (RatFunc F)) hdegK
      S_K S_F (fun Q hQ ↦ (hmem_SK Q).mpr hQ) (mem_insert_self _ _) toPolyK
      (fun Q hne ↦ htoPoly (Q.restrict F (RatFunc F)) hne) n hn,
    placeDegreeDivSum_split_fiberwise hF id (fun _ ↦ le_rfl) S_F S_F (fun _ hP ↦ hP)
      (mem_insert_self _ _) toPolyF htoPoly n hn,
    sum_congr rfl hmatch, sum_add_distrib, sum_comm]
  simp only [lSeriesPowerSum_eq_sum_monicIrredsLe _ hn]; ring

private lemma norm_sum_mulChar_prod_sub_pow_core {F : Type*} [Field F] [Fintype F] {ι : Type*}
    {S : Finset ι} (hS2 : 2 ≤ S.card) {c : ι → F} (hc : Set.InjOn c S)
    {η : MulChar F ℂ} (hd_ge2 : 2 ≤ orderOf η) {e : ι → ℕ}
    (he_pos : ∀ i ∈ S, 0 < e i) (hgcd : Nat.gcd (orderOf η) (S.gcd e) = 1) :
    ‖∑ x : F, ∏ i ∈ S, (η ^ e i) (x - c i)‖ ≤
      ((S.card : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  set d := orderOf η; have hd_pos : 0 < d := by omega
  have hd_dvd : d ∣ Fintype.card F - 1 := orderOf_mulChar_dvd_card_sub_one η
  set u : RatFunc F := algebraMap F[X] (RatFunc F) (∏ i ∈ S, (X - C (c i)) ^ e i)
  have hu_ne : u ≠ 0 := RatFunc.algebraMap_ne_zero
    (prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (X_sub_C_ne_zero (c i)))
  have hord_u : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d →
      ∃ P : Place F (RatFunc F), ¬ (ℓ : ℤ) ∣ P.ord u := by
    intro ℓ hℓ hℓd
    have hex : ∃ i ∈ S, ¬ ℓ ∣ e i := by
      by_contra hall; push Not at hall
      exact hℓ.not_dvd_one (hgcd ▸ Nat.dvd_gcd hℓd (Finset.dvd_gcd hall))
    obtain ⟨i, hi, hnd⟩ := hex
    refine ⟨Place.adicOfIrreducible (irreducible_X_sub_C (c i)), ?_⟩
    rw [ord_prod_X_sub_C_pow_adicOfIrreducible S c e (monic_X_sub_C (c i))
      (irreducible_X_sub_C (c i)), sum_eq_single i (fun j hj hji ↦ by
        have hne : (X - C (c i) : F[X]) ≠ X - C (c j) := fun heq ↦ by
          have h0 := congrArg (eval 0) heq
          simp only [eval_sub, eval_X, eval_C, zero_sub, neg_inj] at h0
          exact hji (hc hj hi h0.symm)
        simp [hne]) (fun h ↦ absurd hi h)]
    simpa [Int.natCast_dvd_natCast] using hnd
  have hirr : Irreducible (X ^ d - C u : (RatFunc F)[X]) :=
    irreducible_X_pow_sub_C_of_ord_not_dvd hd_pos hd_dvd u hord_u
  have _ : Fact (Irreducible (X ^ d - C u : (RatFunc F)[X])) := ⟨hirr⟩
  let K := AdjoinRoot (X ^ d - C u : (RatFunc F)[X])
  have hmonK : (X ^ d - C u : (RatFunc F)[X]).Monic := monic_X_pow_sub_C u hd_pos.ne'
  have _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmonK.ne_zero).finite
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hF.finite_extension
  have hexK : IsIntegrallyClosedIn F K :=
    isIntegrallyClosedIn_adjoinRoot_X_pow_sub_C hd_pos hd_dvd u hord_u
  set y : K := AdjoinRoot.root (X ^ d - C u : (RatFunc F)[X])
  have hmin : minpoly (RatFunc F) y = X ^ d - C u :=
    (minpoly.eq_of_irreducible_of_monic hirr
      (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _) hmonK).symm
  set S_F : Finset (Place F (RatFunc F)) :=
    insert (Place.infty F) (S.image fun i ↦ Place.adicOfIrreducible (irreducible_X_sub_C (c i)))
  set S_K : Finset (Place F K) :=
    S_F.biUnion fun P ↦
      (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
  have hSF_pos : ∀ P ∈ S_F, 0 < P.degree := fun P _ ↦ P.one_le_degree_of_isFunctionField hF
  have hSK_pos : ∀ Q ∈ S_K, 0 < Q.degree := fun Q _ ↦ Q.one_le_degree_of_isFunctionField hK
  have hZ_rel :
      PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) *
          (∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree) =
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F (RatFunc F)) *
          (∏ Q ∈ S_K, PowerSeries.eulerFactor ℂ Q.degree) *
          ∏ j ∈ Ico 1 d, splitCharLSeries (η ^ j) c e S := by
    rw [map_zetaSeries_complex_eq_seqZeta hK, map_zetaSeries_complex_eq_seqZeta hF,
      prod_eulerFactor_complex_eq_seqZeta S_F Place.degree hSF_pos,
      prod_eulerFactor_complex_eq_seqZeta S_K Place.degree hSK_pos]
    simp_rw [splitCharLSeries_eq_seqZeta]
    rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply,
      ← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply]
    exact PowerSeries.seqZeta_congr fun n hn ↦
      placeDegreeDivSum_kummer_split_prod S c rfl hd_pos hd_dvd he_pos rfl hu_ne y
        (IntermediateField.adjoin_root_eq_top _) hmin (Nat.pos_of_ne_zero hn)
  have hj_nontriv : ∀ j ∈ Ico 1 d, ∃ i ∈ S, (η ^ j) ^ e i ≠ 1 := fun j hj ↦ by
    by_contra hall; push Not at hall
    have hdvd_j : d ∣ j * S.gcd e := by
      rw [← finset_gcd_mul_left]
      exact Finset.dvd_gcd fun i hi ↦
        orderOf_dvd_of_pow_eq_one (by have h := hall i hi; rwa [← pow_mul] at h)
    have ⟨_, hjd⟩ := mem_Ico.mp hj
    have := Nat.le_of_dvd (by omega) (Nat.Coprime.dvd_of_dvd_mul_right hgcd hdvd_j)
    omega
  have hcoe_L : ∀ j ∈ Ico 1 d,
      ((splitCharLPoly (η ^ j) c e S (S.card - 1) : ℂ[X]) : PowerSeries ℂ) =
        splitCharLSeries (η ^ j) c e S := fun j hj ↦
    coe_splitCharLPoly_sub_one_eq hc (hj_nontriv j hj)
  have hLK_coe : (((zetaPolynomial F K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) := by
    rw [show (((zetaPolynomial F K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) (clearedZetaSeries F K) by
        rw [← coe_zetaPolynomial hK (exists_divisor_degree_eq_one hK hexK)]; ext k; simp,
      clearedZetaSeries_def]
    simp only [map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast]
  have hLF_coe : (1 : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F (RatFunc F)) := by
    have h1 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (clearedZetaSeries_ratFunc (k := F))
    rw [map_one, clearedZetaSeries_def] at h1
    simpa only [map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast] using h1.symm
  have hpoly_ps :
      (((zetaPolynomial F K).map (Int.castRingHom ℂ) *
          ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree) : ℂ[X]) : PowerSeries ℂ) =
      (((∏ P ∈ S_F, (1 - (X : ℂ[X]) ^ P.degree)) *
          ∏ j ∈ Ico 1 d, splitCharLPoly (η ^ j) c e S (S.card - 1) : ℂ[X]) :
        PowerSeries ℂ) := by
    change coeToPowerSeries.ringHom _ = coeToPowerSeries.ringHom _
    simp only [map_mul, map_prod, map_sub, map_one, map_pow,
      coeToPowerSeries.ringHom_apply, coe_X]
    rw [prod_congr rfl hcoe_L, hLK_coe]
    calc ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
            PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K)) *
          ∏ Q ∈ S_K, (1 - PowerSeries.X ^ Q.degree)
        = ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
            PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K)) *
          ((∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree) *
            ∏ P ∈ S_F, (1 - PowerSeries.X ^ P.degree)) *
          ∏ Q ∈ S_K, (1 - PowerSeries.X ^ Q.degree) := by
            rw [PowerSeries.prod_eulerFactor_mul_prod ℂ S_F Place.degree hSF_pos, mul_one]
      _ = ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X)) *
            (PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) *
              ∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree) *
            (∏ P ∈ S_F, (1 - PowerSeries.X ^ P.degree)) *
            (∏ Q ∈ S_K, (1 - PowerSeries.X ^ Q.degree)) := by ring
      _ = ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
            PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F (RatFunc F))) *
          ((∏ Q ∈ S_K, PowerSeries.eulerFactor ℂ Q.degree) *
            (∏ Q ∈ S_K, (1 - PowerSeries.X ^ Q.degree))) *
          (∏ P ∈ S_F, (1 - PowerSeries.X ^ P.degree)) *
          (∏ j ∈ Ico 1 d, splitCharLSeries (η ^ j) c e S) := by
            rw [hZ_rel]; ring
      _ = (∏ P ∈ S_F, (1 - PowerSeries.X ^ P.degree)) *
            ∏ j ∈ Ico 1 d, splitCharLSeries (η ^ j) c e S := by
            rw [← hLF_coe, PowerSeries.prod_eulerFactor_mul_prod ℂ S_K Place.degree hSK_pos,
              one_mul, one_mul]
  set P := splitCharLPoly η c e S (S.card - 1)
  have hP_dvd : P ∣ (zetaPolynomial F K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree) := by
    rw [coe_injective ℂ hpoly_ps]
    have hdvd := dvd_prod_of_mem (fun j ↦ splitCharLPoly (η ^ j) c e S (S.card - 1))
      (mem_Ico.mpr ⟨le_rfl, hd_ge2⟩)
    rw [pow_one] at hdvd; exact hdvd.mul_left _
  rw [← coeff_one_splitCharLPoly η c e S (Nat.le_sub_one_of_lt hS2), show ((S.card : ℝ) - 1) =
    ((S.card - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; simp]
  refine norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg _)
    (coeff_zero_splitCharLPoly η c e S (S.card - 1))
    (natDegree_splitCharLPoly_le η c e S (S.card - 1)) fun ω _ hω_eval ↦ ?_
  obtain ⟨R, hR⟩ := hP_dvd
  have hev : ((zetaPolynomial F K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree)).eval ω⁻¹ = 0 := by
    rw [hR, eval_mul, hω_eval, zero_mul]
  rcases mul_eq_zero.mp (by rwa [eval_mul] at hev) with hLK0 | hbad0
  · exact norm_le_sqrt_of_eval_zetaPoly hK hexK hLK0
  · rw [eval_prod, prod_eq_zero_iff] at hbad0; obtain ⟨Q, hQ, hQ0⟩ := hbad0
    exact norm_le_sqrt_of_eval_one_sub_X_pow (hSK_pos Q hQ) hQ0

/-- **Multi-exponent multiplicative Weil bound over an arbitrary finite field**: for a finite
index set $S$, injective nodes $c : S \to F$, a multiplicative character
$\chi : F^\times \to \mathbb{C}^\times$, and exponents $e : S \to \mathbb{N}$ such that
$\chi^{e_i} \ne 1$ for at least one $i \in S$,
$$
  \left\| \sum_{x \in F} \prod_{i \in S} \chi^{e_i}(x - c_i) \right\|
    \le (|S| - 1) \sqrt{|F|}.
$$ -/
theorem norm_sum_mulChar_prod_sub_pow_le {F : Type*} [Field F] [Fintype F]
    {ι : Type*} {S : Finset ι} {c : ι → F} (hc : Set.InjOn c S)
    {χ : MulChar F ℂ} {e : ι → ℕ} (hnt : ∃ i ∈ S, χ ^ e i ≠ 1) :
    ‖∑ x : F, ∏ i ∈ S, (χ ^ e i) (x - c i)‖ ≤
      ((S.card : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  set S' : Finset ι := S.filter (fun i ↦ χ ^ e i ≠ 1)
  set S₀ : Finset ι := S \ S'
  have hS'_ne : S'.Nonempty := by
    obtain ⟨i, hi, hne⟩ := hnt; exact ⟨i, mem_filter.mpr ⟨hi, hne⟩⟩
  have hS'_sub : S' ⊆ S := filter_subset _ _
  have hcard_add : S'.card + S₀.card = S.card := by
    rw [add_comm]; exact card_sdiff_add_card_eq_card hS'_sub
  set T₀ : Finset F := S₀.image c
  have hsum_split : (∑ x : F, ∏ i ∈ S, (χ ^ e i) (x - c i)) =
      (∑ x : F, ∏ i ∈ S', (χ ^ e i) (x - c i)) -
        ∑ x ∈ T₀, ∏ i ∈ S', (χ ^ e i) (x - c i) := by
    rw [← sum_sdiff_eq_sub (subset_univ T₀)]
    have hT₀_zero : ∑ x ∈ T₀, ∏ i ∈ S, (χ ^ e i) (x - c i) = 0 := by
      refine sum_eq_zero fun x hx ↦ ?_
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact prod_eq_zero (sdiff_subset hi)
        (by rw [sub_self, MulChar.map_nonunit _ not_isUnit_zero])
    rw [← sum_sdiff (subset_univ T₀), hT₀_zero, add_zero]
    refine sum_congr rfl fun x hx ↦ ?_
    have hx_not : x ∉ T₀ := (mem_sdiff.mp hx).2
    rw [← prod_sdiff hS'_sub]
    have hS₀_one : (∏ i ∈ S₀, (χ ^ e i) (x - c i)) = 1 := by
      refine prod_eq_one fun i hi ↦ ?_
      have hχ1 : χ ^ e i = 1 := by
        by_contra hne; exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, hne⟩)
      rw [hχ1, MulChar.one_apply (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr fun h ↦ hx_not (mem_image.mpr ⟨i, hi, h.symm⟩)))]
    change (∏ i ∈ S₀, (χ ^ e i) (x - c i)) * (∏ i ∈ S', (χ ^ e i) (x - c i)) = _
    rw [hS₀_one, one_mul]
  have hT₀_norm : ‖∑ x ∈ T₀, ∏ i ∈ S', (χ ^ e i) (x - c i)‖ ≤ (T₀.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ x ∈ T₀, ‖∏ i ∈ S', (χ ^ e i) (x - c i)‖ = 1 := fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      rw [norm_prod]
      refine prod_eq_one fun j hj ↦ norm_mulChar_eq_one _ (sub_ne_zero.mpr fun heq ↦ ?_)
      exact (mem_sdiff.mp hi).2 ((hc (hS'_sub hj) (sdiff_subset hi) heq.symm) ▸ hj)
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
  have hS'_bound : ‖∑ x : F, ∏ i ∈ S', (χ ^ e i) (x - c i)‖ ≤
      ((S'.card : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
    set d := orderOf χ; have hd_pos : 0 < d := orderOf_mulChar_pos χ
    set e' : ι → ℕ := fun i ↦ e i % d
    have he'_eq : ∀ i, χ ^ e' i = χ ^ e i := fun i ↦ by
      conv_rhs => rw [← Nat.div_add_mod (e i) d, pow_add, pow_mul, pow_orderOf_eq_one χ,
        one_pow, one_mul]
    have hsum_e' : (∑ x : F, ∏ i ∈ S', (χ ^ e i) (x - c i)) =
        ∑ x : F, ∏ i ∈ S', (χ ^ e' i) (x - c i) :=
      sum_congr rfl fun x _ ↦ prod_congr rfl fun i _ ↦ by rw [he'_eq i]
    rw [hsum_e']
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hS'_ne.card_pos) with h1 | hgt1
    · obtain ⟨i₀, hi₀⟩ := card_eq_one.mp h1.symm
      have hi₀_mem : i₀ ∈ S' := hi₀ ▸ mem_singleton_self i₀
      have hχ_i₀ : χ ^ e' i₀ ≠ 1 := he'_eq i₀ ▸ (mem_filter.mp hi₀_mem).2
      rw [hi₀]
      simp only [prod_singleton, card_singleton, Nat.cast_one, sub_self, zero_mul]
      have hshift : (∑ x : F, (χ ^ e' i₀) (x - c i₀)) = ∑ y : F, (χ ^ e' i₀) y :=
        Equiv.sum_comp (Equiv.subRight (c i₀)) (fun y ↦ (χ ^ e' i₀) y)
      rw [hshift, MulChar.sum_eq_zero_of_ne_one hχ_i₀, norm_zero]
    · set g := Nat.gcd d (S'.gcd e'); have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hd_pos
      have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left _ _
      have hg_dvd_e' : ∀ i ∈ S', g ∣ e' i := fun i hi ↦
        (Nat.gcd_dvd_right d (S'.gcd e')).trans (Finset.gcd_dvd hi)
      set η : MulChar F ℂ := χ ^ g; set e'' : ι → ℕ := fun i ↦ e' i / g
      have hg_e'' : ∀ i ∈ S', g * e'' i = e' i := fun i hi ↦ Nat.mul_div_cancel' (hg_dvd_e' i hi)
      have hη_ord : orderOf η = d / g := by
        rw [orderOf_pow' χ hg_pos.ne', show orderOf χ = d from rfl, Nat.gcd_eq_right hg_dvd_d]
      have hη_ge2 : 2 ≤ orderOf η := by
        rw [hη_ord]
        have hpos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd_pos hg_dvd_d) hg_pos
        by_contra hlt
        have hd1 : d / g = 1 := by omega
        have hdg : d = g := by rw [← Nat.mul_div_cancel' hg_dvd_d, hd1, mul_one]
        obtain ⟨i₀, hi₀⟩ := hS'_ne
        obtain ⟨m, hm⟩ := hdg ▸ hg_dvd_e' i₀ hi₀
        exact (mem_filter.mp hi₀).2
          (he'_eq i₀ ▸ by rw [hm, pow_mul, pow_orderOf_eq_one χ, one_pow])
      have he''_pos : ∀ i ∈ S', 0 < e'' i := fun i hi ↦ by
        by_contra hle
        have he'0 : e' i = 0 := by rw [← hg_e'' i hi, show e'' i = 0 by omega, mul_zero]
        exact (mem_filter.mp hi).2 (he'_eq i ▸ by rw [he'0, pow_zero])
      have hgcd_one : Nat.gcd (orderOf η) (S'.gcd e'') = 1 := by
        rw [hη_ord]
        have hmul : g * Nat.gcd (d / g) (S'.gcd e'') = g := by
          rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hg_dvd_d, ← finset_gcd_mul_left]
          have heq : S'.gcd (fun i ↦ g * e'' i) = S'.gcd e' := Nat.dvd_antisymm
            (Finset.dvd_gcd fun i hi ↦ by
              rw [← hg_e'' i hi]; exact Finset.gcd_dvd (f := fun i ↦ g * e'' i) hi)
            (Finset.dvd_gcd fun i hi ↦ by
              rw [hg_e'' i hi]; exact Finset.gcd_dvd hi)
          rw [heq]
        exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
      have hη_eq : ∀ i ∈ S', η ^ e'' i = χ ^ e' i := fun i hi ↦ by rw [← pow_mul, hg_e'' i hi]
      rw [sum_congr rfl fun x _ ↦ prod_congr rfl fun i hi ↦ by rw [← hη_eq i hi]]
      exact norm_sum_mulChar_prod_sub_pow_core hgt1 (hc.mono hS'_sub) hη_ge2 he''_pos hgcd_one
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))
  calc ‖∑ x : F, ∏ i ∈ S, (χ ^ e i) (x - c i)‖
      = ‖(∑ x : F, ∏ i ∈ S', (χ ^ e i) (x - c i)) -
          ∑ x ∈ T₀, ∏ i ∈ S', (χ ^ e i) (x - c i)‖ := by rw [hsum_split]
    _ ≤ ‖∑ x : F, ∏ i ∈ S', (χ ^ e i) (x - c i)‖ +
          ‖∑ x ∈ T₀, ∏ i ∈ S', (χ ^ e i) (x - c i)‖ := norm_sub_le _ _
    _ ≤ ((S'.card : ℝ) - 1) * Real.sqrt (Fintype.card F) + (T₀.card : ℝ) :=
        add_le_add hS'_bound hT₀_norm
    _ ≤ ((S'.card : ℝ) - 1) * Real.sqrt (Fintype.card F) +
          (S₀.card : ℝ) * Real.sqrt (Fintype.card F) := by
        gcongr
        calc (T₀.card : ℝ) ≤ (S₀.card : ℝ) := by
              exact_mod_cast (card_image_le : T₀.card ≤ S₀.card)
          _ = (S₀.card : ℝ) * 1 := (mul_one _).symm
          _ ≤ (S₀.card : ℝ) * Real.sqrt (Fintype.card F) := by gcongr
    _ = ((S.card : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
        have hcast : (S'.card : ℝ) + (S₀.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hcard_add
        linear_combination hcast * Real.sqrt (Fintype.card F)

end MultiExponentWeil

/-! ### 4. Concrete non-vacuity and hypothesis-necessity witnesses -/

section Witnesses

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma zpowers_unit_eq_top_of_pow {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg0 : g ≠ 0) (hp : 0 < p - 1) (h1 : g ^ (p - 1) = 1)
    (h2 : ∀ r, 0 < r → r < p - 1 → g ^ r ≠ 1) :
    ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers (Units.mk0 g hg0) := by
  have hr : IsPrimitiveRoot g (Fintype.card (ZMod p) - 1) := by
    rw [ZMod.card, IsPrimitiveRoot.iff_def]
    refine ⟨h1, fun l hl ↦ ?_⟩
    rw [← Nat.div_add_mod l (p - 1), pow_add, pow_mul, h1, one_pow, one_mul] at hl
    by_cases h0 : l % (p - 1) = 0
    · exact Nat.dvd_of_mod_eq_zero h0
    · exact absurd hl (h2 (l % (p - 1)) (Nat.pos_of_ne_zero h0) (Nat.mod_lt l hp))
  have htop : Subgroup.zpowers (Units.mk0 g hg0) = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, ← orderOf_units, Units.val_mk0, ← hr.eq_orderOf,
      Nat.card_eq_fintype_card, Fintype.card_units])
  exact fun u ↦ htop ▸ Subgroup.mem_top u

/-- Concrete non-vacuity witness for `ExponentialSum.norm_sum_mulChar_prod_sub_pow_le` over
$F = \mathbb{Z}/5\mathbb{Z}$: there exists an order-$4$ character $\chi$ sending $2 \mapsto i$
such that for distinct nodes $c = (0, 1)$ and distinct exponents $e = (1, 2)$,
$\|\sum_{x \in \mathbb{Z}/5\mathbb{Z}} \chi(x)\chi^2(x - 1)\| \le \sqrt{5}$ and the degree-$2$
$L$-series coefficient vanishes. -/
theorem nonvacuity_norm_sum_mulChar_prod_sub_pow_zmod_five :
    ∃ χ : MulChar (ZMod 5) ℂ, orderOf χ = 4 ∧ χ 2 = Complex.I ∧
      let c : Fin 2 → ZMod 5 := fun j ↦ (j.val : ZMod 5)
      let e : Fin 2 → ℕ := ![1, 2]
      (∃ j ∈ (univ : Finset (Fin 2)), χ ^ e j ≠ 1) ∧
        PowerSeries.coeff 2 (splitCharLSeries χ c e univ) = 0 ∧
        ‖∑ x : ZMod 5, ∏ j : Fin 2, (χ ^ e j) (x - c j)‖ ≤ Real.sqrt 5 := by
  have hgen := zpowers_unit_eq_top_of_pow (p := 5) (g := 2) (by decide) (by decide) (by decide)
    fun r hr1 hr2 ↦ by interval_cases r <;> decide
  let iu : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hiu : iu ∈ rootsOfUnity (Fintype.card (ZMod 5)ˣ) ℂ := by
    rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one,
      Fintype.card_units, ZMod.card]
    norm_num [Complex.I_pow_four]
  let χ : MulChar (ZMod 5) ℂ := MulChar.ofRootOfUnity hiu hgen
  have hχ2 : χ 2 = Complex.I := by
    change χ (Units.mk0 (2 : ZMod 5) (by decide) : ZMod 5) = (iu : ℂ)
    exact MulChar.ofRootOfUnity_spec hiu hgen
  have hχ4 : χ ^ 4 = 1 := by
    rw [MulChar.eq_iff hgen, MulChar.pow_apply' χ (by decide) _,
      MulChar.one_apply (Units.isUnit _), Units.val_mk0, hχ2]
    norm_num [Complex.I_pow_four]
  have hord : orderOf χ = 4 := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hχ4) ?_
    have hd_pos := orderOf_mulChar_pos χ
    have hd_le : orderOf χ ≤ 4 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hχ4)
    have hpow : Complex.I ^ orderOf χ = 1 := by
      have h := congrArg (fun ξ : MulChar (ZMod 5) ℂ ↦ ξ 2) (pow_orderOf_eq_one χ)
      rwa [MulChar.pow_apply' χ hd_pos.ne' 2,
        MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide)), hχ2] at h
    interval_cases h : orderOf χ
    · exfalso; rw [pow_one] at hpow
      have him := congrArg Complex.im hpow; norm_num at him
    · exfalso; norm_num at hpow
    · exfalso
      have : Complex.I ^ 3 = -Complex.I := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, Complex.I_sq]; ring
      rw [this] at hpow
      have him := congrArg Complex.im hpow; norm_num at him
    · exact dvd_rfl
  set c : Fin 2 → ZMod 5 := fun j ↦ (j.val : ZMod 5)
  set e : Fin 2 → ℕ := ![1, 2]
  have hc : Set.InjOn c (univ : Finset (Fin 2)) := fun i _ j _ hij ↦ by
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hnt : ∃ j ∈ (univ : Finset (Fin 2)), χ ^ e j ≠ 1 := by
    refine ⟨0, mem_univ 0, ?_⟩
    change χ ^ 1 ≠ 1; rw [pow_one]
    intro h1; rw [h1, orderOf_one] at hord; omega
  have hbound := norm_sum_mulChar_prod_sub_pow_le hc hnt
  rw [card_univ, Fintype.card_fin, ZMod.card] at hbound
  refine ⟨χ, hord, hχ2, hnt, coeff_splitCharLSeries_eq_zero hc hnt (by simp), ?_⟩
  norm_num at hbound ⊢
  exact hbound

/-- Concrete non-vacuity witness over $F = \mathbb{Z}/7\mathbb{Z}$ exercising the mixed
trivial/nontrivial exponent reduction ($S_0 \ne \emptyset$): for the quadratic character $\chi$ of
order $2$ ($\chi(3) = -1$), nodes $c = (0, 1, 2)$, and exponents $e = (1, 2, 1)$, we have
$\chi^{e_1} = 1$, $\chi^{e_0} \ne 1$, and
$\|\sum_{x \in \mathbb{Z}/7\mathbb{Z}} \prod_{j < 3} \chi^{e_j}(x - c_j)\| \le 2\sqrt{7}$. -/
theorem nonvacuity_norm_sum_mulChar_prod_sub_pow_zmod_seven :
    ∃ χ : MulChar (ZMod 7) ℂ, orderOf χ = 2 ∧ χ 3 = -1 ∧
      let c : Fin 3 → ZMod 7 := fun j ↦ (j.val : ZMod 7)
      let e : Fin 3 → ℕ := ![1, 2, 1]
      χ ^ e 1 = 1 ∧ (∃ j ∈ (univ : Finset (Fin 3)), χ ^ e j ≠ 1) ∧
        ‖∑ x : ZMod 7, ∏ j : Fin 3, (χ ^ e j) (x - c j)‖ ≤ 2 * Real.sqrt 7 := by
  have hgen := zpowers_unit_eq_top_of_pow (p := 7) (g := 3) (by decide) (by decide) (by decide)
    fun r hr1 hr2 ↦ by interval_cases r <;> decide
  let mu : ℂˣ := Units.mk0 (-1 : ℂ) (by norm_num)
  have hmu : mu ∈ rootsOfUnity (Fintype.card (ZMod 7)ˣ) ℂ := by
    rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one,
      Fintype.card_units, ZMod.card]
    norm_num
  let χ : MulChar (ZMod 7) ℂ := MulChar.ofRootOfUnity hmu hgen
  have hχ3 : χ 3 = -1 := by
    change χ (Units.mk0 (3 : ZMod 7) (by decide) : ZMod 7) = (mu : ℂ)
    exact MulChar.ofRootOfUnity_spec hmu hgen
  have hχ2 : χ ^ 2 = 1 := by
    rw [MulChar.eq_iff hgen, MulChar.pow_apply' χ (by decide) _,
      MulChar.one_apply (Units.isUnit _), Units.val_mk0, hχ3]
    norm_num
  have hχ_ne1 : χ ≠ 1 := fun h1 ↦ by
    have h := congrArg (fun ξ : MulChar (ZMod 7) ℂ ↦ ξ 3) h1
    rw [hχ3, MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide))] at h
    norm_num at h
  have hord : orderOf χ = 2 := by
    have hd_pos := orderOf_mulChar_pos χ
    have hd_le : orderOf χ ≤ 2 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hχ2)
    interval_cases h : orderOf χ
    · exact absurd (orderOf_eq_one_iff.mp h) hχ_ne1
    · rfl
  set c : Fin 3 → ZMod 7 := fun j ↦ (j.val : ZMod 7)
  set e : Fin 3 → ℕ := ![1, 2, 1]
  have hc : Set.InjOn c (univ : Finset (Fin 3)) := fun i _ j _ hij ↦ by
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hnt : ∃ j ∈ (univ : Finset (Fin 3)), χ ^ e j ≠ 1 :=
    ⟨0, mem_univ 0, by change χ ^ 1 ≠ 1; rwa [pow_one]⟩
  have hbound := norm_sum_mulChar_prod_sub_pow_le hc hnt
  rw [card_univ, Fintype.card_fin, ZMod.card] at hbound
  refine ⟨χ, hord, hχ3, by change χ ^ 2 = 1; exact hχ2, hnt, ?_⟩
  norm_num at hbound ⊢
  exact hbound

/-- Necessity of the nontriviality hypothesis `∃ i ∈ S, χ ^ e i ≠ 1` in
`ExponentialSum.norm_sum_mulChar_prod_sub_pow_le`: at $\chi = 1$, $S = \{0\}$, over
$F = \mathbb{Z}/5\mathbb{Z}$, the sum equals $4 > (|S| - 1)\sqrt{5} = 0$. -/
theorem necessity_nontrivial_mulChar_prod_sub_pow_zmod_five :
    ‖∑ x : ZMod 5, ∏ _i ∈ ({0} : Finset (ZMod 5)), (1 : MulChar (ZMod 5) ℂ) x‖ = 4 ∧
      ¬ (‖∑ x : ZMod 5, ∏ _i ∈ ({0} : Finset (ZMod 5)), (1 : MulChar (ZMod 5) ℂ) x‖ ≤
        ((({0} : Finset (ZMod 5)).card : ℝ) - 1) * Real.sqrt (Fintype.card (ZMod 5))) := by
  have hsum : (∑ x : ZMod 5, ∏ _i ∈ ({0} : Finset (ZMod 5)), (1 : MulChar (ZMod 5) ℂ) x) = 4 := by
    simp only [prod_singleton]
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod 5)), MulChar.map_nonunit _ not_isUnit_zero,
      zero_add, sum_congr rfl fun x hx ↦
        MulChar.one_apply (isUnit_iff_ne_zero.mpr (mem_erase.mp hx).1),
      sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    norm_num
  have hnorm :
      ‖∑ x : ZMod 5, ∏ _i ∈ ({0} : Finset (ZMod 5)), (1 : MulChar (ZMod 5) ℂ) x‖ = 4 := by
    rw [hsum]; norm_num
  refine ⟨hnorm, ?_⟩
  rw [hnorm, card_singleton, Nat.cast_one, sub_self, zero_mul]
  norm_num

end Witnesses

end ExponentialSum
