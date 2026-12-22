module

public import PaperLib.RingTheory.LaurentSeries.PolarDecomposition
public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# Laurent Series Completion at Infinity of Rational Function Fields

This module develops the arithmetic and ultrametric structure of the completion $k_\infty =
k((T^{-1}))$ of the rational function field $k(T)$ at the place at infinity $\infty$, realized
canonically via `LaurentSeries k` (`HahnSeries ℤ k`) under the uniformizer $T^{-1}$
(`RatFunc.X⁻¹`).

Under this uniformizer convention, `RatFunc.toLaurentInf k` sends $T^{-1} \mapsto X$
(`HahnSeries.single 1 1`) and $T \mapsto X^{-1}$ (`HahnSeries.single (-1) 1`), so polynomials
$p(T) \in k[T]$ embed with support in exponents $n \le 0$ and power series in $T^{-1}$ occupy
exponents $n \ge 0$. Consequently:

1. **Embedding at infinity (`RatFunc.toLaurentInf`)**: specializes
   `TauCeti.Place.laurentSeriesExpansion` at `TauCeti.Place.infty k` and `RatFunc.X⁻¹`,
   relating Laurent order to `-f.intDegree` and polynomial coefficients to non-positive exponents.
2. **Degree, leading sign, and principal units (`LaurentSeries.infDeg`, `LaurentSeries.infSgn`,
   `LaurentSeries.principalUnits`, `LaurentSeries.principalUnitPart`,
   `LaurentSeries.unitsMulEquiv`)**: establishes the unique multiplicative decomposition
   $k_\infty^\times \simeq k^\times \times \mathbb{Z} \times U^{(1)}$, where
   $U^{(1)} = 1 + T^{-1} k\llbracket T^{-1} \rrbracket$ is identified with
   `HahnSeries.orderTopSubOnePos ℤ k`.
3. **Ultrametric absolute value (`LaurentSeries.infNorm`)**: for a real base $q$, defines
   $|x|_\infty = q^{\deg_\infty(x)}$ for $x \neq 0$ and $|0|_\infty = 0$, proving multiplicativity,
   the strong triangle inequality, equality when norms differ, and $|p|_\infty = q^{\deg p}$ for
   nonzero polynomials $p \in k[T]$.
4. **Polynomial floor, fractional part, and tail projections (`LaurentSeries.infPolyPart`,
   `LaurentSeries.infFracPart`, `LaurentSeries.infTailCoords`)**: builds the unique $k$-linear
   splitting $w = [w] + \{w\}$ with $[w] \in k[T]$ and $\{w\} \in T^{-1} k\llbracket T^{-1}
   \rrbracket$, proves the nearest-polynomial distance property
   $|\{w\}|_\infty = \min_{a \in k[T]} |w - a|_\infty$, and characterizes vanishing of the first
   $m$ tail coordinates $\mathrm{pr}_m(w) = 0 \iff |\{w\}|_\infty \le q^{-m - 1}$ for all $m \ge 0$.
5. **Hensel square roots**: lifts square roots in $U^{(1)}$ via
   `TauCeti.RingTheory.PowerSeries.Hensel` when $2 \neq 0$ in $k$, yielding unique normalized
   square roots in $k_\infty$ for monic even-degree polynomials $D \in k[T]$.

## Main declarations

- `RatFunc.toLaurentInf`, `RatFunc.toLaurentInf_X`, `RatFunc.toLaurentInf_inv_X`,
  `RatFunc.coeff_toLaurentInf_poly`, `RatFunc.order_toLaurentInf`
- `LaurentSeries.infDeg`, `LaurentSeries.infDeg_mul`, `LaurentSeries.infDeg_toLaurentInf`
- `LaurentSeries.infSgn`, `LaurentSeries.infSgn_mul`, `LaurentSeries.infSgn_toLaurentInf_poly`
- `LaurentSeries.principalUnits`, `LaurentSeries.mem_principalUnits_iff`,
  `LaurentSeries.mem_principalUnits_iff_exists_powerSeries`,
  `LaurentSeries.principalUnitOfPowerSeries`, `LaurentSeries.principalUnitPart`,
  `LaurentSeries.infSgnUnit`, `LaurentSeries.infDegHom`, `LaurentSeries.principalUnitHom`,
  `LaurentSeries.unitsMulEquiv`, `LaurentSeries.eq_infSgn_mul_single_mul_principalUnitPart`,
  `LaurentSeries.eq_decomp_unique`
- `LaurentSeries.infNorm`, `LaurentSeries.infNorm_nonneg`, `LaurentSeries.infNorm_pos_iff`,
  `LaurentSeries.infNorm_mul`, `LaurentSeries.infNorm_add_le_max`,
  `LaurentSeries.infNorm_add_eq_max_of_ne`, `LaurentSeries.infNorm_toLaurentInf_poly`
- `LaurentSeries.infPolyPart`, `LaurentSeries.infFracPart`,
  `LaurentSeries.toLaurentInf_infPolyPart_add_infFracPart`,
  `LaurentSeries.infPolyPart_eq_and_infFracPart_eq_of_eq_add`,
  `LaurentSeries.infNorm_infFracPart_le_sub_toLaurentInf_poly`,
  `LaurentSeries.isLeast_infNorm_sub_toLaurentInf_poly`,
  `LaurentSeries.infTailCoords`, `LaurentSeries.infTailCoords_eq_zero_iff`
- `LaurentSeries.existsUnique_sq_eq_of_mem_principalUnits`,
  `LaurentSeries.existsUnique_sq_eq_of_infDeg_eq_two_mul`,
  `LaurentSeries.existsUnique_sq_eq_toLaurentInf_of_monic_even`,
  `LaurentSeries.exists_sq_eq_toLaurentInf_of_monic_even`

## References

* Xiyu Hu, *Lonely Runners over Function Fields: Quantized Phase--Riesz product*,
  arXiv:2608.18818 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped LaurentSeries PowerSeries Polynomial WithZero

/-! ### Embedding of `RatFunc k` into `LaurentSeries k` at infinity -/

namespace RatFunc

variable (k : Type*) [Field k]

/-- The canonical $k$-algebra embedding $k(T) \hookrightarrow k((T^{-1}))$ given by the Laurent
expansion at `TauCeti.Place.infty k` in the uniformizer `RatFunc.X⁻¹`. -/
noncomputable def toLaurentInf : RatFunc k →ₐ[k] LaurentSeries k :=
  (TauCeti.Place.infty k).laurentSeriesExpansion
    (TauCeti.Place.degree_infty k) TauCeti.Place.ord_infty_inv_X

/-- Definitional characterization of `RatFunc.toLaurentInf`. -/
lemma toLaurentInf_def :
    toLaurentInf k = (TauCeti.Place.infty k).laurentSeriesExpansion
      (TauCeti.Place.degree_infty k) TauCeti.Place.ord_infty_inv_X := rfl

/-- The embedding at infinity `RatFunc.toLaurentInf k` is injective. -/
theorem toLaurentInf_injective : Function.Injective (toLaurentInf k) :=
  (toLaurentInf k).toRingHom.injective

/-- The uniformizer `RatFunc.X⁻¹` maps to `HahnSeries.single 1 1`. -/
@[grind =] theorem toLaurentInf_inv_X :
    toLaurentInf k (RatFunc.X : RatFunc k)⁻¹ = HahnSeries.single 1 1 := by
  rw [toLaurentInf_def, TauCeti.Place.laurentSeriesExpansion_uniformizer]

/-- The indeterminate `RatFunc.X` maps to `HahnSeries.single (-1) 1`. -/
@[simp, grind =] theorem toLaurentInf_X :
    toLaurentInf k (RatFunc.X : RatFunc k) = HahnSeries.single (-1) 1 := by
  have h := congrArg Inv.inv (toLaurentInf_inv_X k)
  rw [← map_inv₀, inv_inv] at h
  rw [h]; refine inv_eq_of_mul_eq_one_right ?_
  rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]

/-- Integer powers of `RatFunc.X` map to negatively indexed monomials. -/
theorem toLaurentInf_X_zpow (n : ℤ) :
    toLaurentInf k ((RatFunc.X : RatFunc k) ^ n) = HahnSeries.single (-n) 1 := by
  have h := (TauCeti.Place.infty k).laurentSeriesExpansion_zpow_uniformizer
    (TauCeti.Place.degree_infty k) TauCeti.Place.ord_infty_inv_X (-n)
  rwa [← toLaurentInf_def, inv_zpow, zpow_neg, inv_inv] at h

/-- Natural powers of `RatFunc.X` map to negatively indexed monomials. -/
@[simp, grind =] theorem toLaurentInf_X_pow (n : ℕ) :
    toLaurentInf k ((RatFunc.X : RatFunc k) ^ n) = HahnSeries.single (-(n : ℤ)) 1 := by
  simpa only [zpow_natCast] using toLaurentInf_X_zpow k (n : ℤ)

/-- Constants `RatFunc.C c` map to constant Laurent series `HahnSeries.C c`. -/
@[simp, grind =] theorem toLaurentInf_C (c : k) :
    toLaurentInf k (RatFunc.C c) = HahnSeries.C c := by
  rw [← RatFunc.algebraMap_eq_C, AlgHom.commutes, HahnSeries.algebraMap_apply',
    PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]

/-- A polynomial monomial $c T^n$ maps to $c X^{-n}$ under `RatFunc.toLaurentInf`. -/
theorem toLaurentInf_algebraMap_monomial (n : ℕ) (c : k) :
    toLaurentInf k (algebraMap k[X] (RatFunc k) (Polynomial.monomial n c)) =
      HahnSeries.single (-(n : ℤ)) c := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X, map_mul, toLaurentInf_C, toLaurentInf_X_pow,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-- Coefficient formula for the Laurent expansion at infinity of a polynomial $p \in k[T]$. -/
@[simp, grind =] theorem coeff_toLaurentInf_poly (p : k[X]) (n : ℤ) :
    (toLaurentInf k (algebraMap k[X] (RatFunc k) p)).coeff n =
      if n ≤ 0 then p.coeff (-n).toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, HahnSeries.coeff_add, hp, hq]
    split_ifs <;> simp only [Polynomial.coeff_add, add_zero]
  | monomial m c =>
    rw [toLaurentInf_algebraMap_monomial, HahnSeries.coeff_single]
    by_cases hn : n = -(m : ℤ)
    · subst hn
      rw [ite_eq_left rfl, ite_eq_left (by omega),
        show (-(-(m : ℤ))).toNat = m by omega, Polynomial.coeff_monomial_same]
    · rw [ite_eq_right hn]
      split_ifs
      · exact (Polynomial.coeff_monomial_of_ne c (by omega)).symm
      · rfl

/-- The image of any polynomial under `RatFunc.toLaurentInf` lies in the cutoff-$1$ polar
submodule (all strictly positive-exponent coefficients vanish). -/
theorem toLaurentInf_poly_mem_polarCutoffSubmodule_one (p : k[X]) :
    toLaurentInf k (algebraMap k[X] (RatFunc k) p) ∈ LaurentSeries.polarCutoffSubmodule k k 1 := by
  rw [LaurentSeries.mem_polarCutoffSubmodule_iff]
  intro n hn; rw [coeff_toLaurentInf_poly, ite_eq_right (by omega)]

/-- `RatFunc.toLaurentInf` carries the valuation at infinity to the $X$-adic valuation on
`LaurentSeries k`. -/
@[simp, grind =] theorem valuation_toLaurentInf (f : RatFunc k) :
    Valued.v (toLaurentInf k f) = (TauCeti.Place.infty k).valuation f := by
  rw [toLaurentInf_def, TauCeti.Place.valuation_laurentSeriesExpansion]

/-- The Laurent order of `toLaurentInf k f` equals `-f.intDegree` (including the matching
convention `0 = -0` at `f = 0`). -/
@[simp, grind =] theorem order_toLaurentInf (f : RatFunc k) :
    (toLaurentInf k f).order = -f.intDegree := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have hne : toLaurentInf k f ≠ 0 := (map_ne_zero_iff _ (toLaurentInf_injective k)).mpr hf
    have hv := valuation_toLaurentInf k f
    rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hne,
      TauCeti.Place.valuation_infty_apply hf] at hv
    have hneg : -(toLaurentInf k f).order = f.intDegree := WithZero.exp_injective hv
    omega

/-- The Laurent order of an embedded polynomial $p \in k[T]$ equals `-p.natDegree`. -/
theorem order_toLaurentInf_poly (p : k[X]) :
    (toLaurentInf k (algebraMap k[X] (RatFunc k) p)).order = -(p.natDegree : ℤ) := by
  rw [order_toLaurentInf, RatFunc.intDegree_polynomial]

end RatFunc

/-! ### Degree at infinity, leading sign, and principal units -/

namespace LaurentSeries

section InfDegSgnZero

variable {k : Type*} [Zero k]

/-- The degree at infinity of a Laurent series $x \in k((T^{-1}))$, defined as
$\deg_\infty(x) = -\mathrm{ord}(x)$. By convention $\deg_\infty(0) = 0$; multiplicative and
ultrametric identities guard against `x = 0` explicitly. -/
noncomputable def infDeg (x : LaurentSeries k) : ℤ := -x.order

lemma infDeg_def (x : LaurentSeries k) : infDeg x = -x.order := rfl

/-- The leading sign (highest-$T$-degree coefficient) of a Laurent series $x \in k((T^{-1}))$,
defined as `x.coeff x.order` (taking the value `0` at `x = 0`). -/
noncomputable def infSgn (x : LaurentSeries k) : k := x.coeff x.order

lemma infSgn_def (x : LaurentSeries k) : infSgn x = x.coeff x.order := rfl

/-- `infSgn` coincides with `HahnSeries.leadingCoeff`. -/
theorem infSgn_eq_leadingCoeff (x : LaurentSeries k) : infSgn x = x.leadingCoeff :=
  HahnSeries.leadingCoeff_eq.symm

@[simp, grind =] theorem infDeg_zero : infDeg (0 : LaurentSeries k) = 0 := by
  rw [infDeg_def, HahnSeries.order_zero, neg_zero]

@[simp, grind =] theorem infDeg_single {n : ℤ} {c : k} (hc : c ≠ 0) :
    infDeg (HahnSeries.single n c) = -n := by
  rw [infDeg_def, HahnSeries.order_single hc]

/-- For a nonzero series $x$, $\deg_\infty(x) \le d$ holds iff all coefficients at exponents
strictly below $-d$ vanish. -/
theorem infDeg_le_iff_forall_coeff_eq_zero {x : LaurentSeries k} (hx : x ≠ 0) {d : ℤ} :
    infDeg x ≤ d ↔ ∀ n < -d, x.coeff n = 0 := by
  rw [infDeg_def]
  refine ⟨fun h n hn ↦ HahnSeries.coeff_eq_zero_of_lt_order (by omega), fun h ↦ ?_⟩
  have hle : -d ≤ x.order := by
    by_contra hlt
    have hne : x.coeff x.order ≠ 0 := by
      rw [← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr hx
    exact hne (h x.order (not_le.mp hlt))
  omega

@[simp, grind =] theorem infSgn_zero : infSgn (0 : LaurentSeries k) = 0 := by
  rw [infSgn_eq_leadingCoeff, HahnSeries.leadingCoeff_zero]

@[simp, grind =] theorem infSgn_single (n : ℤ) (c : k) : infSgn (HahnSeries.single n c) = c := by
  rw [infSgn_eq_leadingCoeff, HahnSeries.leadingCoeff_of_single]

@[simp, grind =] theorem infSgn_eq_zero_iff {x : LaurentSeries k} : infSgn x = 0 ↔ x = 0 := by
  rw [infSgn_eq_leadingCoeff, HahnSeries.leadingCoeff_eq_zero]

theorem infSgn_ne_zero_iff {x : LaurentSeries k} : infSgn x ≠ 0 ↔ x ≠ 0 :=
  infSgn_eq_zero_iff.not

end InfDegSgnZero

section InfDegSgnAlg

@[simp, grind =] theorem infDeg_one {k : Type*} [MulZeroOneClass k] :
    infDeg (1 : LaurentSeries k) = 0 := by
  rw [infDeg_def, HahnSeries.order_one, neg_zero]

@[simp, grind =] theorem infSgn_one {k : Type*} [MulZeroOneClass k] :
    infSgn (1 : LaurentSeries k) = 1 := by
  rw [infSgn_eq_leadingCoeff, HahnSeries.leadingCoeff_one]

@[grind =] theorem infDeg_C {k : Type*} [NonAssocSemiring k] (c : k) :
    infDeg (HahnSeries.C c : LaurentSeries k) = 0 := by
  rw [infDeg_def, HahnSeries.order_C, neg_zero]

@[grind =] theorem infSgn_C {k : Type*} [NonAssocSemiring k] (c : k) :
    infSgn (HahnSeries.C c : LaurentSeries k) = c := by
  rw [HahnSeries.C_apply, infSgn_single]

@[simp, grind =] theorem infDeg_neg {k : Type*} [AddGroup k] (x : LaurentSeries k) :
    infDeg (-x) = infDeg x := by
  rw [infDeg_def, infDeg_def, HahnSeries.order_neg]

@[simp, grind =] theorem infSgn_neg {k : Type*} [AddGroup k] (x : LaurentSeries k) :
    infSgn (-x) = -infSgn x := by
  rw [infSgn_eq_leadingCoeff, infSgn_eq_leadingCoeff, HahnSeries.leadingCoeff_neg]

@[simp, grind =] theorem infDeg_algebraMap {k : Type*} [CommSemiring k] (c : k) :
    infDeg (algebraMap k (LaurentSeries k) c) = 0 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    infDeg_C]

@[simp, grind =] theorem infSgn_algebraMap {k : Type*} [CommSemiring k] (c : k) :
    infSgn (algebraMap k (LaurentSeries k) c) = c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    infSgn_C]

/-- Ultrametric inequality for `infDeg` on nonzero series with nonzero sum. -/
theorem infDeg_add_le_max {k : Type*} [AddCommGroup k] {x y : LaurentSeries k}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    infDeg (x + y) ≤ max (infDeg x) (infDeg y) := by
  have hmin : min x.orderTop y.orderTop ≤ (x + y).orderTop :=
    HahnSeries.min_orderTop_le_orderTop_add
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx, ← HahnSeries.order_eq_orderTop_of_ne_zero hy,
    ← HahnSeries.order_eq_orderTop_of_ne_zero hxy, ← WithTop.coe_min, WithTop.coe_le_coe] at hmin
  rw [infDeg_def, infDeg_def, infDeg_def]; omega

/-- If $\deg_\infty(y) < \deg_\infty(x)$, then $x + y \neq 0$. -/
theorem add_ne_zero_of_infDeg_lt {k : Type*} [AddCommGroup k] {x y : LaurentSeries k}
    (h : infDeg y < infDeg x) : x + y ≠ 0 := by
  intro hzero; have hyx : y = -x := eq_neg_of_add_eq_zero_right hzero
  rw [hyx, infDeg_neg] at h; exact lt_irrefl _ h

/-- Strict dominance for `infDeg`: when $\deg_\infty(y) < \deg_\infty(x)$ for nonzero $x, y$,
$\deg_\infty(x + y) = \deg_\infty(x)$. -/
theorem infDeg_add_eq_left {k : Type*} [AddCommGroup k] {x y : LaurentSeries k}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : infDeg y < infDeg x) : infDeg (x + y) = infDeg x := by
  have hlt : x.orderTop < y.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hy, WithTop.coe_lt_coe]
    rw [infDeg_def, infDeg_def] at h; omega
  have htop := HahnSeries.orderTop_add_eq_left hlt
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero (add_ne_zero_of_infDeg_lt h),
    ← HahnSeries.order_eq_orderTop_of_ne_zero hx, WithTop.coe_inj] at htop
  rw [infDeg_def, infDeg_def, htop]

/-- Strict dominance for `infSgn`: when $\deg_\infty(y) < \deg_\infty(x)$ for nonzero $x, y$,
$\mathrm{sgn}(x + y) = \mathrm{sgn}(x)$. -/
theorem infSgn_add_eq_left {k : Type*} [AddCommGroup k] {x y : LaurentSeries k}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : infDeg y < infDeg x) : infSgn (x + y) = infSgn x := by
  have hlt : x.orderTop < y.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hy, WithTop.coe_lt_coe]
    rw [infDeg_def, infDeg_def] at h; omega
  rw [infSgn_eq_leadingCoeff, infSgn_eq_leadingCoeff]
  exact HahnSeries.leadingCoeff_add_eq_left hlt

/-- If nonzero $x, y$ have distinct degrees at infinity, then $\deg_\infty(x + y) =
\max(\deg_\infty(x), \deg_\infty(y))$. -/
theorem infDeg_add_eq_max_of_ne {k : Type*} [AddCommGroup k] {x y : LaurentSeries k}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : infDeg x ≠ infDeg y) :
    infDeg (x + y) = max (infDeg x) (infDeg y) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [add_comm, infDeg_add_eq_left hy hx hlt, max_eq_right hlt.le]
  · rw [infDeg_add_eq_left hx hy hgt, max_eq_left hgt.le]

/-- Degree at infinity of a coerced power series equals minus its power-series order. -/
theorem infDeg_coe_powerSeries {k : Type*} [Semiring k] (f : PowerSeries k) :
    infDeg (f : LaurentSeries k) = -(f.order.toNat : ℤ) := by
  rw [infDeg_def, PowerSeries.order_coe]

/-- Every power series in $k\llbracket T^{-1} \rrbracket$ has degree at infinity $\le 0$. -/
theorem infDeg_coe_powerSeries_le_zero {k : Type*} [Semiring k] (f : PowerSeries k) :
    infDeg (f : LaurentSeries k) ≤ 0 := by
  rw [infDeg_coe_powerSeries]; omega

/-- A power series with nonzero constant term has degree at infinity `0`. -/
theorem infDeg_coe_powerSeries_eq_zero {k : Type*} [Semiring k] {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f ≠ 0) : infDeg (f : LaurentSeries k) = 0 := by
  have hord : f.order = 0 :=
    nonpos_iff_eq_zero.mp (PowerSeries.order_le 0
        (by rwa [PowerSeries.coeff_zero_eq_constantCoeff]))
  rw [infDeg_coe_powerSeries, hord, ENat.toNat_zero, Nat.cast_zero, neg_zero]

/-- The leading sign of a power series with nonzero constant term is its constant term. -/
theorem infSgn_coe_powerSeries {k : Type*} [Semiring k] {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f ≠ 0) :
    infSgn (f : LaurentSeries k) = PowerSeries.constantCoeff f := by
  have hord : (f : LaurentSeries k).order = 0 := by
    have h0 := infDeg_coe_powerSeries_eq_zero hf; rw [infDeg_def] at h0; omega
  rw [infSgn_def, hord, PowerSeries.coeff_coe, ite_eq_right (lt_irrefl _), Int.natAbs_zero,
    PowerSeries.coeff_zero_eq_constantCoeff]

/-- Multiplicativity of `infDeg` on nonzero Laurent series. -/
theorem infDeg_mul {k : Type*} [Semiring k] [NoZeroDivisors k] {x y : LaurentSeries k}
    (hx : x ≠ 0) (hy : y ≠ 0) : infDeg (x * y) = infDeg x + infDeg y := by
  have hmul : x.leadingCoeff * y.leadingCoeff ≠ 0 :=
    mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hx) (HahnSeries.leadingCoeff_ne_zero.mpr hy)
  rw [infDeg_def, infDeg_def, infDeg_def, HahnSeries.order_mul_of_ne_zero hmul, neg_add]

@[simp, grind =] theorem infSgn_mul {k : Type*} [Semiring k] [NoZeroDivisors k]
    (x y : LaurentSeries k) : infSgn (x * y) = infSgn x * infSgn y := by
  rw [infSgn_eq_leadingCoeff, infSgn_eq_leadingCoeff, infSgn_eq_leadingCoeff,
    HahnSeries.leadingCoeff_mul]

/-- Power law for `infDeg` on nonzero Laurent series. -/
theorem infDeg_pow {k : Type*} [Semiring k] [NoZeroDivisors k] {x : LaurentSeries k}
    (hx : x ≠ 0) (n : ℕ) : infDeg (x ^ n) = n * infDeg x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, infDeg_mul (pow_ne_zero n hx) hx, ih]; push_cast; ring

@[simp, grind =] theorem infSgn_pow {k : Type*} [Semiring k] [NoZeroDivisors k]
    (x : LaurentSeries k) (n : ℕ) : infSgn (x ^ n) = infSgn x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, infSgn_mul, ih, pow_succ]

section Field

variable {k : Type*} [Field k]

@[simp, grind =] theorem infDeg_inv (x : LaurentSeries k) : infDeg x⁻¹ = -infDeg x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h := infDeg_mul hx (inv_ne_zero hx); rw [mul_inv_cancel₀ hx, infDeg_one] at h; omega

theorem infDeg_div {x y : LaurentSeries k} (hx : x ≠ 0) (hy : y ≠ 0) :
    infDeg (x / y) = infDeg x - infDeg y := by
  rw [div_eq_mul_inv, infDeg_mul hx (inv_ne_zero hy), infDeg_inv, sub_eq_add_neg]

theorem infDeg_zpow {x : LaurentSeries k} (hx : x ≠ 0) (n : ℤ) :
    infDeg (x ^ n) = n * infDeg x := by
  rcases n with n | n
  · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using infDeg_pow hx n
  · rw [zpow_negSucc, infDeg_inv, infDeg_pow hx (n + 1), Int.negSucc_eq]; push_cast; ring

@[simp, grind =] theorem infSgn_inv (x : LaurentSeries k) : infSgn x⁻¹ = (infSgn x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← infSgn_mul, inv_mul_cancel₀ hx, infSgn_one]

@[simp, grind =] theorem infSgn_div (x y : LaurentSeries k) :
    infSgn (x / y) = infSgn x / infSgn y := by
  rw [div_eq_mul_inv, infSgn_mul, infSgn_inv, div_eq_mul_inv]

@[simp, grind =] theorem infSgn_zpow (x : LaurentSeries k) (n : ℤ) :
    infSgn (x ^ n) = infSgn x ^ n := by
  rcases n with n | n
  · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using infSgn_pow x n
  · rw [zpow_negSucc, zpow_negSucc, infSgn_inv, infSgn_pow]

/-- `infDeg` of `RatFunc.toLaurentInf k f` equals `f.intDegree` (including at `f = 0`). -/
@[simp, grind =] theorem infDeg_toLaurentInf (f : RatFunc k) :
    infDeg (RatFunc.toLaurentInf k f) = f.intDegree := by
  rw [infDeg_def, RatFunc.order_toLaurentInf, neg_neg]

/-- `infDeg` of an embedded polynomial $p \in k[T]$ equals `p.natDegree`. -/
theorem infDeg_toLaurentInf_poly (p : k[X]) :
    infDeg (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p)) = p.natDegree := by
  rw [infDeg_toLaurentInf, RatFunc.intDegree_polynomial]

/-- The leading sign of an embedded polynomial $p \in k[T]$ equals `p.leadingCoeff`. -/
theorem infSgn_toLaurentInf_poly (p : k[X]) :
    infSgn (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p)) = p.leadingCoeff := by
  rw [infSgn_def, RatFunc.order_toLaurentInf_poly, RatFunc.coeff_toLaurentInf_poly,
    ite_eq_left (by omega), show (-(-(p.natDegree : ℤ))).toNat = p.natDegree by omega]
  rfl

end Field

end InfDegSgnAlg

/-! ### Principal units and multiplicative decomposition -/

section PrincipalUnits

/-- The subgroup $U^{(1)} = 1 + T^{-1} k\llbracket T^{-1} \rrbracket$ of principal units in
`(LaurentSeries k)ˣ`, realized canonically as `HahnSeries.orderTopSubOnePos ℤ k`. -/
def principalUnits (k : Type*) [CommRing k] : Subgroup (LaurentSeries k)ˣ :=
  HahnSeries.orderTopSubOnePos ℤ k

lemma principalUnits_def (k : Type*) [CommRing k] :
    principalUnits k = HahnSeries.orderTopSubOnePos ℤ k := rfl

/-- Coefficient characterization of principal units: $u \in U^{(1)}$ iff its constant coefficient
is `1` and all negative-exponent coefficients vanish. -/
theorem mem_principalUnits_iff {k : Type*} [CommRing k] {u : (LaurentSeries k)ˣ} :
    u ∈ principalUnits k ↔
      (u : LaurentSeries k).coeff 0 = 1 ∧ ∀ n < 0, (u : LaurentSeries k).coeff n = 0 := by
  rw [principalUnits_def, HahnSeries.mem_orderTopSubOnePos_iff]
  have hpos : (0 : WithTop ℤ) < ((u : LaurentSeries k) - 1).orderTop ↔
      ∀ n ≤ (0 : ℤ), ((u : LaurentSeries k) - 1).coeff n = 0 := by
    have h1 : (0 : WithTop ℤ) < ((u : LaurentSeries k) - 1).orderTop ↔
        ((1 : ℤ) : WithTop ℤ) ≤ ((u : LaurentSeries k) - 1).orderTop := by
      cases h : ((u : LaurentSeries k) - 1).orderTop with
      | top => simp
      | coe m =>
        change ((0 : ℤ) : WithTop ℤ) < (m : WithTop ℤ) ↔ ((1 : ℤ) : WithTop ℤ) ≤ (m : WithTop ℤ)
        rw [WithTop.coe_lt_coe, WithTop.coe_le_coe]; omega
    rw [h1, HahnSeries.le_orderTop_iff_forall]
    exact ⟨fun h n hn ↦ h n (by exact_mod_cast (by omega : n < 1)),
      fun h n hn ↦ h n (by have : n < 1 := WithTop.coe_lt_coe.mp hn; omega)⟩
  rw [hpos]
  constructor
  · intro h
    refine ⟨?_, fun n hn ↦ ?_⟩
    · have h0 := h 0 le_rfl
      rwa [HahnSeries.coeff_sub, HahnSeries.coeff_one, ite_eq_left rfl, sub_eq_zero] at h0
    · have hn' := h n hn.le
      rwa [HahnSeries.coeff_sub, HahnSeries.coeff_one, ite_eq_right hn.ne, sub_zero] at hn'
  · rintro ⟨h0, hneg⟩ n hn
    rcases lt_or_eq_of_le hn with hlt | rfl
    · rw [HahnSeries.coeff_sub, HahnSeries.coeff_one, ite_eq_right hlt.ne, hneg n hlt, sub_zero]
    · rw [HahnSeries.coeff_sub, HahnSeries.coeff_one, ite_eq_left rfl, h0, sub_self]

/-- Power-series characterization of principal units: $u \in U^{(1)}$ iff `u` is the coercion of
a formal power series $f \in k\llbracket T^{-1} \rrbracket$ with constant coefficient `1`. -/
theorem mem_principalUnits_iff_exists_powerSeries {k : Type*} [CommRing k]
    {u : (LaurentSeries k)ˣ} :
    u ∈ principalUnits k ↔
      ∃ f : PowerSeries k, PowerSeries.constantCoeff f = 1 ∧ (u : LaurentSeries k) = f := by
  rw [mem_principalUnits_iff]
  constructor
  · rintro ⟨h0, hneg⟩
    refine ⟨toPowerSeriesLinearMap k (u : LaurentSeries k), ?_, ?_⟩
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_toPowerSeriesLinearMap,
        Nat.cast_zero, h0]
    · rw [coe_toPowerSeriesLinearMap_eq_integralProj]
      ext n; rw [coeff_integralProj]; split_ifs with hn <;> [rfl; exact hneg n (not_le.mp hn)]
  · rintro ⟨f, hf, heq⟩
    rw [heq]
    refine ⟨?_, fun n hn ↦ by rw [PowerSeries.coeff_coe, ite_eq_left hn]⟩
    rw [PowerSeries.coeff_coe, ite_eq_right (lt_irrefl _), Int.natAbs_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]

/-- Over a nontrivial commutative ring, $u \in U^{(1)}$ iff $\deg_\infty(u) = 0$ and
$\mathrm{sgn}(u) = 1$. -/
theorem mem_principalUnits_iff_infDeg_and_infSgn {k : Type*} [CommRing k] [Nontrivial k]
    {u : (LaurentSeries k)ˣ} :
    u ∈ principalUnits k ↔
      infDeg (u : LaurentSeries k) = 0 ∧ infSgn (u : LaurentSeries k) = 1 := by
  rw [principalUnits_def, HahnSeries.mem_orderTopSubOnePos_iff,
    HahnSeries.orderTop_self_sub_one_pos_iff, ← HahnSeries.order_eq_orderTop_of_ne_zero u.ne_zero,
    ← WithTop.coe_zero, WithTop.coe_inj, infDeg_def, infSgn_eq_leadingCoeff, neg_eq_zero]

/-- Construct a principal unit in `principalUnits k` from a power series with constant
coefficient `1`. -/
noncomputable def principalUnitOfPowerSeries {k : Type*} [CommRing k] (f : PowerSeries k)
    (hf : PowerSeries.constantCoeff f = 1) : principalUnits k :=
  ⟨((PowerSeries.isUnit_iff_constantCoeff.mpr (hf ▸ isUnit_one)).unit).map
      (HahnSeries.ofPowerSeries ℤ k).toMonoidHom,
    mem_principalUnits_iff_exists_powerSeries.mpr ⟨f, hf, rfl⟩⟩

@[simp, grind =] theorem coe_principalUnitOfPowerSeries {k : Type*} [CommRing k]
    (f : PowerSeries k) (hf : PowerSeries.constantCoeff f = 1) :
    ((principalUnitOfPowerSeries f hf : (LaurentSeries k)ˣ) : LaurentSeries k) = f := rfl

end PrincipalUnits

section MultiplicativeDecomp

variable {k : Type*} [Field k]

private lemma single_neg_one_zpow (d : ℤ) :
    (HahnSeries.single (-1) (1 : k) : LaurentSeries k) ^ d = HahnSeries.single (-d) 1 := by
  have h1 : (HahnSeries.single (-1) (1 : k) : LaurentSeries k) =
      (HahnSeries.single (1 : ℤ) (1 : k) : LaurentSeries k)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one]
  rw [h1, inv_zpow, ← zpow_neg, ← RatFunc.single_zpow]

/-- The principal-unit part $\langle x \rangle := \mathrm{sgn}(x)^{-1} T^{-\deg_\infty(x)} x$ of
a Laurent series $x \in k((T^{-1}))$ (taking the value `0` at `x = 0`). -/
noncomputable def principalUnitPart (x : LaurentSeries k) : LaurentSeries k :=
  HahnSeries.single (-x.order) (infSgn x)⁻¹ * x

lemma principalUnitPart_def (x : LaurentSeries k) :
    principalUnitPart x = HahnSeries.single (-x.order) (infSgn x)⁻¹ * x := rfl

@[simp, grind =] theorem principalUnitPart_zero :
    principalUnitPart (0 : LaurentSeries k) = 0 := by
  rw [principalUnitPart_def, mul_zero]

@[simp, grind =] theorem principalUnitPart_one :
    principalUnitPart (1 : LaurentSeries k) = 1 := by
  rw [principalUnitPart_def, HahnSeries.order_one, neg_zero, infSgn_one, inv_one, mul_one,
    HahnSeries.single_zero_one]

@[simp, grind =] theorem principalUnitPart_single {n : ℤ} {c : k} (hc : c ≠ 0) :
    principalUnitPart (HahnSeries.single n c) = 1 := by
  rw [principalUnitPart_def, HahnSeries.order_single hc, infSgn_single,
    HahnSeries.single_mul_single, neg_add_cancel, inv_mul_cancel₀ hc, HahnSeries.single_zero_one]

@[grind =] theorem principalUnitPart_C {c : k} (hc : c ≠ 0) :
    principalUnitPart (HahnSeries.C c : LaurentSeries k) = 1 := by
  rw [HahnSeries.C_apply, principalUnitPart_single hc]

@[simp, grind =] theorem principalUnitPart_algebraMap {c : k} (hc : c ≠ 0) :
    principalUnitPart (algebraMap k (LaurentSeries k) c) = 1 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    principalUnitPart_C hc]

/-- `principalUnitPart` is multiplicative on all of `LaurentSeries k`. -/
@[simp, grind =] theorem principalUnitPart_mul (x y : LaurentSeries k) :
    principalUnitPart (x * y) = principalUnitPart x * principalUnitPart y := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  have hord : (x * y).order = x.order + y.order := by
    have h := infDeg_mul hx hy; rw [infDeg_def, infDeg_def, infDeg_def] at h; omega
  rw [principalUnitPart_def, principalUnitPart_def, principalUnitPart_def, hord, infSgn_mul,
    mul_inv, neg_add]
  calc HahnSeries.single (-x.order + -y.order) ((infSgn x)⁻¹ * (infSgn y)⁻¹) * (x * y)
      = (HahnSeries.single (-x.order) (infSgn x)⁻¹ *
          HahnSeries.single (-y.order) (infSgn y)⁻¹) * (x * y) := by
        rw [HahnSeries.single_mul_single]
    _ = (HahnSeries.single (-x.order) (infSgn x)⁻¹ * x) *
          (HahnSeries.single (-y.order) (infSgn y)⁻¹ * y) := by ring

@[simp, grind =] theorem principalUnitPart_eq_zero_iff {x : LaurentSeries k} :
    principalUnitPart x = 0 ↔ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [principalUnitPart_def, mul_eq_zero, or_iff_left hx]
    exact ⟨fun h ↦ absurd h (HahnSeries.single_ne_zero (inv_ne_zero (infSgn_ne_zero_iff.mpr hx))),
      fun h ↦ absurd h hx⟩

theorem principalUnitPart_ne_zero_iff {x : LaurentSeries k} :
    principalUnitPart x ≠ 0 ↔ x ≠ 0 :=
  principalUnitPart_eq_zero_iff.not

@[simp, grind =] theorem principalUnitPart_inv (x : LaurentSeries k) :
    principalUnitPart x⁻¹ = (principalUnitPart x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← principalUnitPart_mul, inv_mul_cancel₀ hx, principalUnitPart_one]

@[simp, grind =] theorem principalUnitPart_div (x y : LaurentSeries k) :
    principalUnitPart (x / y) = principalUnitPart x / principalUnitPart y := by
  rw [div_eq_mul_inv, principalUnitPart_mul, principalUnitPart_inv, div_eq_mul_inv]

@[simp, grind =] theorem principalUnitPart_pow (x : LaurentSeries k) (n : ℕ) :
    principalUnitPart (x ^ n) = principalUnitPart x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, principalUnitPart_mul, ih, pow_succ]

@[simp, grind =] theorem principalUnitPart_zpow (x : LaurentSeries k) (n : ℤ) :
    principalUnitPart (x ^ n) = principalUnitPart x ^ n := by
  rcases n with n | n
  · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using principalUnitPart_pow x n
  · rw [zpow_negSucc, zpow_negSucc, principalUnitPart_inv, principalUnitPart_pow]

/-- Every series $x \in k((T^{-1}))$ satisfies the canonical decomposition
$x = \mathrm{sgn}(x) \cdot T^{\deg_\infty(x)} \cdot \langle x \rangle$. -/
theorem eq_infSgn_mul_single_mul_principalUnitPart (x : LaurentSeries k) :
    HahnSeries.C (infSgn x) * (HahnSeries.single (-1) (1 : k)) ^ (infDeg x) *
      principalUnitPart x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [single_neg_one_zpow, infDeg_def, neg_neg, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one, principalUnitPart_def, ← mul_assoc,
      HahnSeries.single_mul_single, add_neg_cancel,
      mul_inv_cancel₀ (infSgn_ne_zero_iff.mpr hx), HahnSeries.single_zero_one, one_mul]

/-- The principal-unit part of any series has degree `0` at infinity. -/
theorem infDeg_principalUnitPart (x : LaurentSeries k) : infDeg (principalUnitPart x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [principalUnitPart_def, infDeg_mul
      (HahnSeries.single_ne_zero (inv_ne_zero (infSgn_ne_zero_iff.mpr hx))) hx,
      infDeg_single (inv_ne_zero (infSgn_ne_zero_iff.mpr hx)), infDeg_def]; ring

theorem infSgn_principalUnitPart {x : LaurentSeries k} (hx : x ≠ 0) :
    infSgn (principalUnitPart x) = 1 := by
  rw [principalUnitPart_def, infSgn_mul, infSgn_single,
    inv_mul_cancel₀ (infSgn_ne_zero_iff.mpr hx)]

/-- If $u \in U^{(1)}$, then $\langle u \rangle = u$. -/
@[simp, grind =] theorem principalUnitPart_of_mem_principalUnits (u : principalUnits k) :
    principalUnitPart ((u : (LaurentSeries k)ˣ) : LaurentSeries k) =
      ((u : (LaurentSeries k)ˣ) : LaurentSeries k) := by
  obtain ⟨hdeg, hsgn⟩ := mem_principalUnits_iff_infDeg_and_infSgn.mp u.property
  rw [infDeg_def, neg_eq_zero] at hdeg
  rw [principalUnitPart_def, hdeg, neg_zero, hsgn, inv_one, HahnSeries.single_zero_one, one_mul]

variable (k) in
/-- The leading-sign homomorphism $\mathrm{sgn} : k_\infty^\times \to k^\times$. -/
noncomputable def infSgnUnit : (LaurentSeries k)ˣ →* kˣ where
  toFun u := Units.mk0 (infSgn (u : LaurentSeries k)) (infSgn_ne_zero_iff.mpr u.ne_zero)
  map_one' := by ext; simp
  map_mul' u v := by ext; simp

@[simp, grind =] theorem coe_infSgnUnit (u : (LaurentSeries k)ˣ) :
    (infSgnUnit k u : k) = infSgn (u : LaurentSeries k) := rfl

variable (k) in
/-- The degree homomorphism
$\deg_\infty : k_\infty^\times \to \mathrm{Multiplicative}\,\mathbb{Z}$. -/
noncomputable def infDegHom : (LaurentSeries k)ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (infDeg (u : LaurentSeries k))
  map_one' := by simp
  map_mul' u v := by
    change Multiplicative.ofAdd (infDeg ((u : LaurentSeries k) * (v : LaurentSeries k))) =
      Multiplicative.ofAdd (infDeg (u : LaurentSeries k) + infDeg (v : LaurentSeries k))
    rw [infDeg_mul u.ne_zero v.ne_zero]

@[simp, grind =] theorem toAdd_infDegHom (u : (LaurentSeries k)ˣ) :
    Multiplicative.toAdd (infDegHom k u) = infDeg (u : LaurentSeries k) := rfl

variable (k) in
/-- The principal-unit projection $\langle \cdot \rangle : k_\infty^\times \to U^{(1)}$. -/
noncomputable def principalUnitHom : (LaurentSeries k)ˣ →* principalUnits k where
  toFun u :=
    ⟨Units.mk0 (principalUnitPart (u : LaurentSeries k))
      (principalUnitPart_ne_zero_iff.mpr u.ne_zero),
      mem_principalUnits_iff_infDeg_and_infSgn.mpr
        ⟨infDeg_principalUnitPart _, infSgn_principalUnitPart u.ne_zero⟩⟩
  map_one' := by ext; simp
  map_mul' u v := by ext; simp

@[simp, grind =] theorem coe_principalUnitHom (u : (LaurentSeries k)ˣ) :
    ((principalUnitHom k u : (LaurentSeries k)ˣ) : LaurentSeries k) =
      principalUnitPart (u : LaurentSeries k) := rfl

variable (k) in
/-- The canonical multiplicative decomposition
$k_\infty^\times \simeq k^\times \times \mathbb{Z} \times U^{(1)}$ sending
$u \mapsto (\mathrm{sgn}(u), \deg_\infty(u), \langle u \rangle)$. -/
noncomputable def unitsMulEquiv :
    (LaurentSeries k)ˣ ≃* kˣ × Multiplicative ℤ × principalUnits k where
  toFun u := (infSgnUnit k u, infDegHom k u, principalUnitHom k u)
  invFun t :=
    Units.mk0 (HahnSeries.single (-(Multiplicative.toAdd t.2.1)) (t.1 : k))
      (HahnSeries.single_ne_zero t.1.ne_zero) * (t.2.2 : (LaurentSeries k)ˣ)
  left_inv u := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0, toAdd_infDegHom, coe_infSgnUnit, coe_principalUnitHom,
      infDeg_def, neg_neg, principalUnitPart_def, ← mul_assoc, HahnSeries.single_mul_single,
      add_neg_cancel, mul_inv_cancel₀ (infSgn_ne_zero_iff.mpr u.ne_zero),
      HahnSeries.single_zero_one, one_mul]
  right_inv := by
    rintro ⟨c, d, p⟩
    have hp : ((p : (LaurentSeries k)ˣ) : LaurentSeries k) ≠ 0 := (p : (LaurentSeries k)ˣ).ne_zero
    obtain ⟨hdegp, hsgnp⟩ := mem_principalUnits_iff_infDeg_and_infSgn.mp p.property
    have hsing : (HahnSeries.single (-(Multiplicative.toAdd d)) (c : k) : LaurentSeries k) ≠ 0 :=
      HahnSeries.single_ne_zero c.ne_zero
    refine Prod.ext (by ext; simp [Units.val_mul, hsgnp]) (Prod.ext ?_ ?_)
    · apply Multiplicative.toAdd.injective
      change infDeg (HahnSeries.single (-(Multiplicative.toAdd d)) (c : k) *
        ((p : (LaurentSeries k)ˣ) : LaurentSeries k)) = Multiplicative.toAdd d
      rw [infDeg_mul hsing hp, infDeg_single c.ne_zero, neg_neg, hdegp, add_zero]
    · ext; simp [Units.val_mul, c.ne_zero]
  map_mul' u v := by simp only [map_mul, Prod.mk_mul_mk]

@[simp, grind =] theorem unitsMulEquiv_apply (u : (LaurentSeries k)ˣ) :
    unitsMulEquiv k u = (infSgnUnit k u, infDegHom k u, principalUnitHom k u) := rfl

@[simp, grind =] theorem coe_unitsMulEquiv_symm_apply
    (t : kˣ × Multiplicative ℤ × principalUnits k) :
    ((unitsMulEquiv k).symm t : LaurentSeries k) =
      HahnSeries.single (-(Multiplicative.toAdd t.2.1)) (t.1 : k) *
        ((t.2.2 : (LaurentSeries k)ˣ) : LaurentSeries k) := rfl

/-- Uniqueness of the multiplicative decomposition $x = c \cdot T^d \cdot p$ with $c \in k^\times$,
$d \in \mathbb{Z}$, and $p \in U^{(1)}$. -/
theorem eq_decomp_unique {c₁ c₂ : kˣ} {d₁ d₂ : ℤ} {p₁ p₂ : principalUnits k}
    (h : HahnSeries.C (c₁ : k) * (HahnSeries.single (-1) (1 : k)) ^ d₁ *
        ((p₁ : (LaurentSeries k)ˣ) : LaurentSeries k) =
      HahnSeries.C (c₂ : k) * (HahnSeries.single (-1) (1 : k)) ^ d₂ *
        ((p₂ : (LaurentSeries k)ˣ) : LaurentSeries k)) :
    c₁ = c₂ ∧ d₁ = d₂ ∧ p₁ = p₂ := by
  have hsymm : (unitsMulEquiv k).symm (c₁, Multiplicative.ofAdd d₁, p₁) =
      (unitsMulEquiv k).symm (c₂, Multiplicative.ofAdd d₂, p₂) := by
    apply Units.ext
    simp only [coe_unitsMulEquiv_symm_apply, toAdd_ofAdd]
    simpa only [single_neg_one_zpow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add,
      mul_one] using h
  have heq := (unitsMulEquiv k).symm.injective hsymm
  exact ⟨congrArg Prod.fst heq,
    Multiplicative.ofAdd.injective (congrArg (fun t ↦ t.2.1) heq),
    congrArg (fun t ↦ t.2.2) heq⟩

end MultiplicativeDecomp

/-! ### Ultrametric absolute value at infinity -/

section InfNorm

/-- The ultrametric absolute value $|x|_\infty = q^{\deg_\infty(x)}$ (with $|0|_\infty = 0$) on
`LaurentSeries k` for a real base $q$. Standard ultrametric properties assume $1 < q$. -/
noncomputable def infNorm {k : Type*} [Zero k] (q : ℝ) (x : LaurentSeries k) : ℝ :=
  @ite _ (x = 0) (Classical.propDecidable _) 0 (q ^ infDeg x)

/-- Definitional formula for `infNorm`. -/
lemma infNorm_def {k : Type*} [Zero k] (q : ℝ) (x : LaurentSeries k) :
    infNorm q x = @ite _ (x = 0) (Classical.propDecidable _) 0 (q ^ (-x.order)) := rfl

@[simp, grind =] theorem infNorm_zero {k : Type*} [Zero k] (q : ℝ) :
    infNorm q (0 : LaurentSeries k) = 0 :=
  ite_eq_left rfl

theorem infNorm_of_ne_zero {k : Type*} [Zero k] (q : ℝ) {x : LaurentSeries k} (hx : x ≠ 0) :
    infNorm q x = q ^ infDeg x :=
  ite_eq_right hx

@[simp, grind =] theorem infNorm_one {k : Type*} [Semiring k] [Nontrivial k] (q : ℝ) :
    infNorm q (1 : LaurentSeries k) = 1 := by
  rw [infNorm_of_ne_zero q one_ne_zero, infDeg_one, zpow_zero]

@[simp, grind =] theorem infNorm_neg {k : Type*} [AddGroup k] (q : ℝ) (x : LaurentSeries k) :
    infNorm q (-x) = infNorm q x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [infNorm_of_ne_zero q (neg_ne_zero.mpr hx), infNorm_of_ne_zero q hx, infDeg_neg]

theorem infNorm_single {k : Type*} [Zero k] (q : ℝ) {n : ℤ} {c : k} (hc : c ≠ 0) :
    infNorm q (HahnSeries.single n c) = q ^ (-n) := by
  rw [infNorm_of_ne_zero q (HahnSeries.single_ne_zero hc), infDeg_single hc]

theorem infNorm_C {k : Type*} [NonAssocSemiring k] (q : ℝ) {c : k} (hc : c ≠ 0) :
    infNorm q (HahnSeries.C c : LaurentSeries k) = 1 := by
  rw [HahnSeries.C_apply, infNorm_single q hc, neg_zero, zpow_zero]

theorem infNorm_algebraMap {k : Type*} [CommSemiring k] (q : ℝ) {c : k} (hc : c ≠ 0) :
    infNorm q (algebraMap k (LaurentSeries k) c) = 1 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    infNorm_C q hc]

theorem infNorm_nonneg {k : Type*} [Zero k] {q : ℝ} (hq : 0 ≤ q) (x : LaurentSeries k) :
    0 ≤ infNorm q x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [infNorm_of_ne_zero q hx]; exact zpow_nonneg hq _

theorem infNorm_pos_iff {k : Type*} [Zero k] {q : ℝ} (hq : 0 < q) {x : LaurentSeries k} :
    0 < infNorm q x ↔ x ≠ 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [infNorm_of_ne_zero q hx]; exact ⟨fun _ ↦ hx, fun _ ↦ zpow_pos hq _⟩

theorem infNorm_eq_zero_iff {k : Type*} [Zero k] {q : ℝ} (hq : 0 < q) {x : LaurentSeries k} :
    infNorm q x = 0 ↔ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [infNorm_of_ne_zero q hx]
    exact ⟨fun h ↦ absurd h (zpow_ne_zero _ hq.ne'), fun h ↦ absurd h hx⟩

/-- Multiplicativity of `infNorm` for $q \neq 0$. -/
theorem infNorm_mul {k : Type*} [Semiring k] [NoZeroDivisors k] {q : ℝ} (hq : q ≠ 0)
    (x y : LaurentSeries k) : infNorm q (x * y) = infNorm q x * infNorm q y := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  rw [infNorm_of_ne_zero q (mul_ne_zero hx hy), infNorm_of_ne_zero q hx, infNorm_of_ne_zero q hy,
    infDeg_mul hx hy, zpow_add₀ hq]

theorem infNorm_inv {k : Type*} [Field k] (q : ℝ) (x : LaurentSeries k) :
    infNorm q x⁻¹ = (infNorm q x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [infNorm_of_ne_zero q (inv_ne_zero hx), infNorm_of_ne_zero q hx, infDeg_inv, zpow_neg]

theorem infNorm_div {k : Type*} [Field k] {q : ℝ} (hq : q ≠ 0) (x y : LaurentSeries k) :
    infNorm q (x / y) = infNorm q x / infNorm q y := by
  rw [div_eq_mul_inv, infNorm_mul hq, infNorm_inv, div_eq_mul_inv]

theorem infNorm_pow {k : Type*} [Semiring k] [NoZeroDivisors k] [Nontrivial k] {q : ℝ}
    (hq : q ≠ 0) (x : LaurentSeries k) (n : ℕ) : infNorm q (x ^ n) = infNorm q x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, infNorm_mul hq, ih, pow_succ]

theorem infNorm_zpow {k : Type*} [Field k] {q : ℝ} (hq : q ≠ 0) (x : LaurentSeries k) (n : ℤ) :
    infNorm q (x ^ n) = infNorm q x ^ n := by
  rcases n with n | n
  · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using infNorm_pow hq x n
  · rw [zpow_negSucc, zpow_negSucc, infNorm_inv, infNorm_pow hq]

/-- For $1 < q$, $|x|_\infty \le q^d$ holds iff $x = 0$ or $\deg_\infty(x) \le d$. -/
theorem infNorm_le_zpow_iff {k : Type*} [Zero k] {q : ℝ} (hq : 1 < q) {x : LaurentSeries k}
    {d : ℤ} : infNorm q x ≤ q ^ d ↔ x = 0 ∨ infDeg x ≤ d := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [zpow_nonneg (zero_lt_one.trans hq).le]
  · rw [infNorm_of_ne_zero q hx, zpow_le_zpow_iff_right₀ hq]; simp [hx]

/-- For $1 < q$, $|x|_\infty \le q^d$ holds iff all Laurent coefficients of $x$ at exponents
strictly below $-d$ vanish. -/
theorem infNorm_le_zpow_iff_forall_coeff_eq_zero {k : Type*} [Zero k] {q : ℝ} (hq : 1 < q)
    {x : LaurentSeries k} {d : ℤ} :
    infNorm q x ≤ q ^ d ↔ ∀ n < -d, x.coeff n = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [zpow_nonneg (zero_lt_one.trans hq).le]
  · rw [infNorm_le_zpow_iff hq, or_iff_right hx, infDeg_le_iff_forall_coeff_eq_zero hx]

/-- Ultrametric (strong triangle) inequality: $|x + y|_\infty \le \max(|x|_\infty, |y|_\infty)$
for $1 < q$. -/
theorem infNorm_add_le_max {k : Type*} [AddCommGroup k] {q : ℝ} (hq : 1 < q)
    (x y : LaurentSeries k) :
    infNorm q (x + y) ≤ max (infNorm q x) (infNorm q y) := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  rcases eq_or_ne x 0 with rfl | hx; · simp [max_eq_right (infNorm_nonneg hq0 y)]
  rcases eq_or_ne y 0 with rfl | hy; · simp [max_eq_left (infNorm_nonneg hq0 x)]
  rcases eq_or_ne (x + y) 0 with hxy | hxy
  · rw [hxy, infNorm_zero]; exact le_max_of_le_left (infNorm_nonneg hq0 x)
  · rw [infNorm_of_ne_zero q hxy, infNorm_of_ne_zero q hx, infNorm_of_ne_zero q hy]
    rcases le_total (infDeg x) (infDeg y) with hle | hle
    · exact le_max_of_le_right ((zpow_le_zpow_iff_right₀ hq).mpr
        ((infDeg_add_le_max hx hy hxy).trans (max_eq_right hle).le))
    · exact le_max_of_le_left ((zpow_le_zpow_iff_right₀ hq).mpr
        ((infDeg_add_le_max hx hy hxy).trans (max_eq_left hle).le))

/-- Ultrametric subtraction inequality: $|x - y|_\infty \le \max(|x|_\infty, |y|_\infty)$
for $1 < q$. -/
theorem infNorm_sub_le_max {k : Type*} [AddCommGroup k] {q : ℝ} (hq : 1 < q)
    (x y : LaurentSeries k) :
    infNorm q (x - y) ≤ max (infNorm q x) (infNorm q y) := by
  rw [sub_eq_add_neg, ← infNorm_neg q y]; exact infNorm_add_le_max hq x (-y)

/-- Ultrametric equality: if $|x|_\infty \neq |y|_\infty$ and $1 < q$, then
$|x + y|_\infty = \max(|x|_\infty, |y|_\infty)$. -/
theorem infNorm_add_eq_max_of_ne {k : Type*} [AddCommGroup k] {q : ℝ} (hq : 1 < q)
    {x y : LaurentSeries k} (h : infNorm q x ≠ infNorm q y) :
    infNorm q (x + y) = max (infNorm q x) (infNorm q y) := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  rcases eq_or_ne x 0 with rfl | hx; · simp [max_eq_right (infNorm_nonneg hq0 y)]
  rcases eq_or_ne y 0 with rfl | hy; · simp [max_eq_left (infNorm_nonneg hq0 x)]
  have hdeg : infDeg x ≠ infDeg y := fun heq ↦
    h (by rw [infNorm_of_ne_zero q hx, infNorm_of_ne_zero q hy, heq])
  have hxy : x + y ≠ 0 := by
    rcases lt_or_gt_of_ne hdeg with hlt | hgt
    · rw [add_comm]; exact add_ne_zero_of_infDeg_lt hlt
    · exact add_ne_zero_of_infDeg_lt hgt
  rw [infNorm_of_ne_zero q hxy, infNorm_of_ne_zero q hx, infNorm_of_ne_zero q hy,
    infDeg_add_eq_max_of_ne hx hy hdeg]
  rcases le_total (infDeg x) (infDeg y) with hle | hle
  · rw [max_eq_right hle, max_eq_right ((zpow_le_zpow_iff_right₀ hq).mpr hle)]
  · rw [max_eq_left hle, max_eq_left ((zpow_le_zpow_iff_right₀ hq).mpr hle)]

/-- Absolute value at infinity of a nonzero rational function $f \in k(T)$. -/
theorem infNorm_toLaurentInf {k : Type*} [Field k] (q : ℝ) {f : RatFunc k} (hf : f ≠ 0) :
    infNorm q (RatFunc.toLaurentInf k f) = q ^ f.intDegree := by
  rw [infNorm_of_ne_zero q ((map_ne_zero_iff _ (RatFunc.toLaurentInf_injective k)).mpr hf),
    infDeg_toLaurentInf]

/-- Absolute value at infinity of a nonzero polynomial $p \in k[T]$ equals $q^{\deg p}$. -/
theorem infNorm_toLaurentInf_poly {k : Type*} [Field k] (q : ℝ) {p : k[X]} (hp : p ≠ 0) :
    infNorm q (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p)) = q ^ p.natDegree := by
  have hp' : algebraMap k[X] (RatFunc k) p ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hp
  rw [infNorm_toLaurentInf q hp', RatFunc.intDegree_polynomial, zpow_natCast]

/-- Every principal unit has absolute value `1` at infinity. -/
@[simp, grind =] theorem infNorm_principalUnits {k : Type*} [CommRing k] [Nontrivial k]
    (q : ℝ) (u : principalUnits k) :
    infNorm q ((u : (LaurentSeries k)ˣ) : LaurentSeries k) = 1 := by
  obtain ⟨hdeg, -⟩ := mem_principalUnits_iff_infDeg_and_infSgn.mp u.property
  rw [infNorm_of_ne_zero q (u : (LaurentSeries k)ˣ).ne_zero, hdeg, zpow_zero]

/-- Every power series in $k\llbracket T^{-1} \rrbracket$ has absolute value at most `1`. -/
theorem infNorm_coe_powerSeries_le_one {k : Type*} [Semiring k] {q : ℝ} (hq : 1 < q)
    (f : PowerSeries k) : infNorm q (f : LaurentSeries k) ≤ 1 := by
  rw [← zpow_zero q, infNorm_le_zpow_iff hq]
  exact Or.inr (infDeg_coe_powerSeries_le_zero f)

end InfNorm

/-! ### Polynomial floor `[w]`, fractional part `{w}`, and tail projections `pr_m` -/

section FloorAndTail

/-- The polynomial (integral) floor $[w] \in k[T]$ of a Laurent series $w \in k((T^{-1}))$,
sending $w = \sum_n c_n T^{-n}$ to $\sum_{j \ge 0} c_{-j} T^j$. -/
noncomputable def infPolyPart (k : Type*) [CommSemiring k] : LaurentSeries k →ₗ[k] k[X] :=
  (Algebra.linearMap k k[X]).comp (HahnSeries.coeff.linearMap 0) +
    (LinearMap.mulLeft k Polynomial.X).comp (polarToPolyLinearMap k)

/-- Definitional formula for `infPolyPart`. -/
lemma infPolyPart_def (k : Type*) [CommSemiring k] (w : LaurentSeries k) :
    infPolyPart k w = Polynomial.C (w.coeff 0) + Polynomial.X * polarToPolyLinearMap k w := by
  simp only [infPolyPart, LinearMap.add_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
    Polynomial.algebraMap_eq, HahnSeries.coeff.linearMap_apply, LinearMap.mulLeft_apply]
  rfl

/-- The fractional part $\{w\} \in T^{-1} k\llbracket T^{-1} \rrbracket$ of a Laurent series
$w \in k((T^{-1}))$, retaining exponents $n \ge 1$. -/
noncomputable def infFracPart (k : Type*) [Semiring k] :
    LaurentSeries k →ₗ[k] LaurentSeries k :=
  tailCutoffProj k 1

lemma infFracPart_def (k : Type*) [Semiring k] : infFracPart k = tailCutoffProj k 1 := rfl

/-- The $j$-th polynomial coefficient of $[w]$ is the $(-j)$-th Laurent coefficient of $w$. -/
@[simp, grind =] theorem coeff_infPolyPart {k : Type*} [CommSemiring k]
    (w : LaurentSeries k) (j : ℕ) :
    (infPolyPart k w).coeff j = w.coeff (-(j : ℤ)) := by
  rw [infPolyPart_def, Polynomial.coeff_add, Polynomial.coeff_C]
  rcases j with _ | j
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero j), zero_add, Polynomial.coeff_X_mul,
      coeff_polarToPolyLinearMap]
    congr 1; omega

@[simp, grind =] theorem coeff_infFracPart {k : Type*} [Semiring k]
    (w : LaurentSeries k) (n : ℤ) :
    (infFracPart k w).coeff n = if 1 ≤ n then w.coeff n else 0 := rfl

@[simp, grind =] theorem infPolyPart_infFracPart {k : Type*} [CommSemiring k]
    (w : LaurentSeries k) : infPolyPart k (infFracPart k w) = 0 := by
  ext j; rw [coeff_infPolyPart, coeff_infFracPart, ite_eq_right (by omega), Polynomial.coeff_zero]

@[simp, grind =] theorem infFracPart_infFracPart {k : Type*} [Semiring k]
    (w : LaurentSeries k) : infFracPart k (infFracPart k w) = infFracPart k w :=
  tailCutoffProj_tailCutoffProj k 1 w

/-- For $1 < q$, the fractional part $\{w\}$ satisfies $|\{w\}|_\infty \le q^{-1}$. -/
theorem infNorm_infFracPart_le_zpow_neg_one {k : Type*} [Semiring k] {q : ℝ} (hq : 1 < q)
    (w : LaurentSeries k) : infNorm q (infFracPart k w) ≤ q ^ (-1 : ℤ) := by
  rw [infNorm_le_zpow_iff_forall_coeff_eq_zero hq]
  intro n hn; rw [coeff_infFracPart, ite_eq_right (by omega)]

/-- For $1 < q$, the fractional part $\{w\}$ satisfies $|\{w\}|_\infty < 1$. -/
theorem infNorm_infFracPart_lt_one {k : Type*} [Semiring k] {q : ℝ} (hq : 1 < q)
    (w : LaurentSeries k) : infNorm q (infFracPart k w) < 1 := by
  have h1 : q ^ (-1 : ℤ) < q ^ (0 : ℤ) := (zpow_lt_zpow_iff_right₀ hq).mpr (by omega)
  rw [zpow_zero] at h1
  exact (infNorm_infFracPart_le_zpow_neg_one hq w).trans_lt h1

section FieldFloor

variable {k : Type*} [Field k]

/-- Embedding `[w]` back via `RatFunc.toLaurentInf` recovers `polarCutoffProj k 1 w`. -/
theorem toLaurentInf_infPolyPart (w : LaurentSeries k) :
    RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) (infPolyPart k w)) =
      polarCutoffProj k 1 w := by
  ext n; rw [RatFunc.coeff_toLaurentInf_poly, coeff_polarCutoffProj]
  split_ifs with h1 h2 h2
  · rw [coeff_infPolyPart, show -((-n).toNat : ℤ) = n by omega]
  · omega
  · omega
  · rfl

/-- Additive decomposition $w = [w] + \{w\}$ in $k_\infty$. -/
theorem toLaurentInf_infPolyPart_add_infFracPart (w : LaurentSeries k) :
    RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) (infPolyPart k w)) + infFracPart k w =
      w := by
  rw [toLaurentInf_infPolyPart, infFracPart_def, polarCutoffProj_add_tailCutoffProj_apply]

@[simp, grind =] theorem infPolyPart_toLaurentInf_poly (p : k[X]) :
    infPolyPart k (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p)) = p := by
  ext j; rw [coeff_infPolyPart, RatFunc.coeff_toLaurentInf_poly, ite_eq_left (by omega),
    show (-(-(j : ℤ))).toNat = j by omega]

@[simp, grind =] theorem infFracPart_toLaurentInf_poly (p : k[X]) :
    infFracPart k (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p)) = 0 := by
  ext n; rw [coeff_infFracPart, RatFunc.coeff_toLaurentInf_poly, HahnSeries.coeff_zero]
  split_ifs <;> first | omega | rfl

theorem infPolyPart_add_toLaurentInf_poly (w : LaurentSeries k) (p : k[X]) :
    infPolyPart k (w + RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p)) =
      infPolyPart k w + p := by
  rw [map_add, infPolyPart_toLaurentInf_poly]

theorem infFracPart_add_toLaurentInf_poly (w : LaurentSeries k) (p : k[X]) :
    infFracPart k (w + RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p)) =
      infFracPart k w := by
  rw [map_add, infFracPart_toLaurentInf_poly, add_zero]

/-- Uniqueness of the decomposition $w = a + r$ with $a \in k[T]$ and
$r \in T^{-1} k\llbracket T^{-1} \rrbracket$. -/
theorem infPolyPart_eq_and_infFracPart_eq_of_eq_add {w r : LaurentSeries k} {a : k[X]}
    (hw : w = RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) a) + r)
    (hr : ∀ n ≤ 0, r.coeff n = 0) :
    infPolyPart k w = a ∧ infFracPart k w = r := by
  have hr_frac : infFracPart k r = r := by
    ext n; rw [coeff_infFracPart]; split_ifs with hn <;> [rfl; exact (hr n (by omega)).symm]
  have hr_poly : infPolyPart k r = 0 := by
    ext j; rw [coeff_infPolyPart, Polynomial.coeff_zero]; exact hr (-(j : ℤ)) (by omega)
  exact ⟨by rw [hw, map_add, infPolyPart_toLaurentInf_poly, hr_poly, add_zero],
    by rw [hw, map_add, infFracPart_toLaurentInf_poly, zero_add, hr_frac]⟩

/-- Ultrametric nearest-polynomial distance property: for $1 < q$ and every $a \in k[T]$,
$|\{w\}|_\infty \le |w - a|_\infty$. -/
theorem infNorm_infFracPart_le_sub_toLaurentInf_poly {q : ℝ} (hq : 1 < q)
    (w : LaurentSeries k) (a : k[X]) :
    infNorm q (infFracPart k w) ≤
      infNorm q (w - RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) a)) := by
  have hsplit : w - RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) a) =
      RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) (infPolyPart k w - a)) +
        infFracPart k w := by
    rw [map_sub, map_sub]
    calc w - RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) a)
        = (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) (infPolyPart k w)) +
            infFracPart k w) - RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) a) := by
          rw [toLaurentInf_infPolyPart_add_infFracPart]
      _ = (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) (infPolyPart k w)) -
            RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) a)) + infFracPart k w := by abel
  rw [hsplit]
  by_cases ha : infPolyPart k w - a = 0
  · rw [ha, map_zero, map_zero, zero_add]
  · have hpoly : (1 : ℝ) ≤
        infNorm q (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) (infPolyPart k w - a))) := by
      rw [infNorm_toLaurentInf_poly q ha]; exact one_le_pow₀ hq.le
    have hlt : infNorm q (infFracPart k w) <
        infNorm q (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) (infPolyPart k w - a))) :=
      (infNorm_infFracPart_lt_one hq w).trans_le hpoly
    rw [infNorm_add_eq_max_of_ne hq hlt.ne']; exact le_max_right _ _

/-- The fractional-part norm $|\{w\}|_\infty$ is the exact minimum distance
$\min_{a \in k[T]} |w - a|_\infty$ to the polynomial ring $k[T]$. -/
theorem isLeast_infNorm_sub_toLaurentInf_poly {q : ℝ} (hq : 1 < q) (w : LaurentSeries k) :
    IsLeast
      (Set.range fun a : k[X] ↦
        infNorm q (w - RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) a)))
      (infNorm q (infFracPart k w)) := by
  refine ⟨⟨infPolyPart k w, ?_⟩, ?_⟩
  · dsimp only
    rw [← eq_sub_of_add_eq' (toLaurentInf_infPolyPart_add_infFracPart w)]
  · rintro _ ⟨a, rfl⟩; exact infNorm_infFracPart_le_sub_toLaurentInf_poly hq w a

end FieldFloor

/-- The $k$-linear tail projection $\mathrm{pr}_m : k((T^{-1})) \to k^m$ extracting the
coefficients of $T^{-1}, \dots, T^{-m}$ (i.e. Laurent exponents $1, \dots, m$). -/
noncomputable def infTailCoords (k : Type*) [Semiring k] (m : ℕ) :
    LaurentSeries k →ₗ[k] (Fin m → k) where
  toFun w i := w.coeff ((i : ℤ) + 1)
  map_add' _ _ := by ext _; exact HahnSeries.coeff_add
  map_smul' _ _ := by ext _; exact HahnSeries.coeff_smul

lemma infTailCoords_def (k : Type*) [Semiring k] (m : ℕ) (w : LaurentSeries k) (i : Fin m) :
    infTailCoords k m w i = w.coeff ((i : ℤ) + 1) := rfl

@[simp, grind =] theorem infTailCoords_apply {k : Type*} [Semiring k] (m : ℕ)
    (w : LaurentSeries k) (i : Fin m) :
    infTailCoords k m w i = w.coeff ((i : ℤ) + 1) := rfl

@[simp, grind =] theorem infTailCoords_infFracPart {k : Type*} [Semiring k] (m : ℕ)
    (w : LaurentSeries k) : infTailCoords k m (infFracPart k w) = infTailCoords k m w := by
  ext i; rw [infTailCoords_apply, infTailCoords_apply, coeff_infFracPart, ite_eq_left (by omega)]

@[simp, grind =] theorem infTailCoords_toLaurentInf_poly {k : Type*} [Field k] (m : ℕ)
    (p : k[X]) :
    infTailCoords k m (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p)) = 0 := by
  ext i
  rw [infTailCoords_apply, RatFunc.coeff_toLaurentInf_poly, ite_eq_right (by omega), Pi.zero_apply]

/-- For every $m \ge 0$ (including $m = 0$) and $1 < q$, $\mathrm{pr}_m(w) = 0$ holds iff
$|\{w\}|_\infty \le q^{-m - 1}$. -/
theorem infTailCoords_eq_zero_iff {k : Type*} [Semiring k] {q : ℝ} (hq : 1 < q) (m : ℕ)
    (w : LaurentSeries k) :
    infTailCoords k m w = 0 ↔ infNorm q (infFracPart k w) ≤ q ^ (-(m : ℤ) - 1) := by
  rw [infNorm_le_zpow_iff_forall_coeff_eq_zero hq]
  constructor
  · intro h n hn
    rw [coeff_infFracPart]
    split_ifs with h1
    · have hi : (n - 1).toNat < m := by omega
      have h0 := congrFun h ⟨(n - 1).toNat, hi⟩
      rw [infTailCoords_apply, Pi.zero_apply] at h0
      have hidx : (((⟨(n - 1).toNat, hi⟩ : Fin m) : ℤ) + 1) = n := by dsimp only; omega
      rwa [hidx] at h0
    · rfl
  · intro h
    ext i; rw [infTailCoords_apply, Pi.zero_apply]
    have hn := h ((i : ℤ) + 1) (by omega)
    rwa [coeff_infFracPart, ite_eq_left (by omega)] at hn

end FloorAndTail

/-! ### Hensel square roots in `LaurentSeries k` -/

section HenselSqrt

variable {k : Type*} [Field k]

/-- When $2 \neq 0$ in $k$, every principal unit $u \in U^{(1)}$ has a unique square root in
$U^{(1)}$. -/
theorem existsUnique_sq_eq_of_mem_principalUnits (h2 : (2 : k) ≠ 0) (u : principalUnits k) :
    ∃! v : principalUnits k, v ^ 2 = u := by
  obtain ⟨f, hf1, huf⟩ := mem_principalUnits_iff_exists_powerSeries.mp u.property
  have h2' : ((2 : ℕ) : k) ≠ 0 := by simpa only [Nat.cast_ofNat] using h2
  obtain ⟨g, hgsq, hg1⟩ := PowerSeries.exists_pow_eq_of_constantCoeff_eq_pow (n := 2) h2'
    one_ne_zero (by rw [one_pow]; exact hf1)
  refine ⟨principalUnitOfPowerSeries g hg1, ?_, ?_⟩
  · ext
    simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, coe_principalUnitOfPowerSeries,
      ← PowerSeries.coe_pow, hgsq, huf]
  · intro w hw
    have hsq : ((w : (LaurentSeries k)ˣ) : LaurentSeries k) ^ 2 =
        ((principalUnitOfPowerSeries g hg1 : (LaurentSeries k)ˣ) : LaurentSeries k) ^ 2 := by
      have hw' : ((w : (LaurentSeries k)ˣ) : LaurentSeries k) ^ 2 =
          ((u : (LaurentSeries k)ˣ) : LaurentSeries k) := by
        simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val] using
          congrArg (fun x : principalUnits k ↦ ((x : (LaurentSeries k)ˣ) : LaurentSeries k)) hw
      rw [hw', coe_principalUnitOfPowerSeries, ← PowerSeries.coe_pow, hgsq, huf]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · exact Subtype.ext (Units.ext heq)
    · exfalso
      have hc0 := congrArg (fun s : LaurentSeries k ↦ s.coeff 0) hneg
      rw [HahnSeries.coeff_neg, (mem_principalUnits_iff.mp w.property).1,
        (mem_principalUnits_iff.mp (principalUnitOfPowerSeries g hg1).property).1] at hc0
      apply h2
      have : (1 : k) + 1 = 0 := by
        calc (1 : k) + 1 = -1 + 1 := by rw [← hc0]
          _ = 0 := neg_add_cancel 1
      simpa only [one_add_one_eq_two] using this

/-- When $2 \neq 0$ in $k$, any nonzero Laurent series $x$ of even degree $\deg_\infty(x) = 2m$
whose leading sign is $c^2$ has a unique square root $s \in k_\infty$ with $\mathrm{sgn}(s) = c$. -/
theorem existsUnique_sq_eq_of_infDeg_eq_two_mul (h2 : (2 : k) ≠ 0) {x : LaurentSeries k}
    (hx : x ≠ 0) {m : ℤ} (hdeg : infDeg x = 2 * m) {c : k} (hc : c ^ 2 = infSgn x) :
    ∃! s : LaurentSeries k, s ^ 2 = x ∧ infSgn s = c := by
  have hc0 : c ≠ 0 := fun h0 ↦
    infSgn_ne_zero_iff.mpr hx (hc.symm.trans (by rw [h0, zero_pow two_ne_zero]))
  set u := principalUnitHom k (Units.mk0 x hx)
  obtain ⟨v, hv, -⟩ := existsUnique_sq_eq_of_mem_principalUnits h2 u
  set s : LaurentSeries k := HahnSeries.single (-m) c * ((v : (LaurentSeries k)ˣ) : LaurentSeries k)
  have hvsgn : infSgn ((v : (LaurentSeries k)ˣ) : LaurentSeries k) = 1 :=
    (mem_principalUnits_iff_infDeg_and_infSgn.mp v.property).2
  have hs_sq : s ^ 2 = x := by
    have hvsq : ((v : (LaurentSeries k)ˣ) : LaurentSeries k) ^ 2 = principalUnitPart x := by
      have h := congrArg (fun y : principalUnits k ↦
        ((y : (LaurentSeries k)ˣ) : LaurentSeries k)) hv
      simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, u, coe_principalUnitHom,
        Units.val_mk0] using h
    have hxord : x.order = -2 * m := by rw [infDeg_def] at hdeg; omega
    rw [mul_pow, hvsq, sq, HahnSeries.single_mul_single, ← sq, hc, principalUnitPart_def,
      ← mul_assoc, HahnSeries.single_mul_single, hxord]
    have hexp : -m + -m + -(-2 * m) = 0 := by ring
    rw [hexp, mul_inv_cancel₀ (infSgn_ne_zero_iff.mpr hx), HahnSeries.single_zero_one, one_mul]
  have hs_sgn : infSgn s = c := by rw [infSgn_mul, infSgn_single, hvsgn, mul_one]
  refine ⟨s, ⟨hs_sq, hs_sgn⟩, ?_⟩
  rintro t ⟨htsq, htsgn⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (htsq.trans hs_sq.symm) with rfl | hneg
  · rfl
  · exfalso
    have hcs := congrArg infSgn hneg
    rw [htsgn, infSgn_neg, hs_sgn] at hcs
    apply h2
    have h2c : (2 : k) * c = 0 := by
      calc (2 : k) * c = c + c := two_mul c
        _ = -c + c := by nth_rw 1 [hcs]
        _ = 0 := neg_add_cancel c
    exact (mul_eq_zero.mp h2c).resolve_right hc0

/-- When $2 \neq 0$ in $k$, every monic even-degree polynomial $D \in k[T]$ has a unique
normalized square root $s \in k_\infty$ with $\mathrm{sgn}(s) = 1$. -/
theorem existsUnique_sq_eq_toLaurentInf_of_monic_even (h2 : (2 : k) ≠ 0) {D : k[X]}
    (hD : D.Monic) (hEven : Even D.natDegree) :
    ∃! s : LaurentSeries k,
      s ^ 2 = RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) D) ∧ infSgn s = 1 := by
  have hDne : RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) D) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.toLaurentInf_injective k)).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hD.ne_zero)
  obtain ⟨m, hm⟩ := hEven
  refine existsUnique_sq_eq_of_infDeg_eq_two_mul h2 hDne (m := (m : ℤ)) ?_ ?_
  · rw [infDeg_toLaurentInf_poly, hm]; push_cast; ring
  · rw [one_pow, infSgn_toLaurentInf_poly, hD.leadingCoeff]

/-- When $2 \neq 0$ in $k$, every monic even-degree polynomial $D \in k[T]$ has a square root
$s \in k_\infty$ with $s^2 = D$, $\deg_\infty(s) = \deg(D) / 2$, and $\mathrm{sgn}(s) = 1$. -/
theorem exists_sq_eq_toLaurentInf_of_monic_even (h2 : (2 : k) ≠ 0) {D : k[X]}
    (hD : D.Monic) (hEven : Even D.natDegree) :
    ∃ s : LaurentSeries k,
      s ^ 2 = RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) D) ∧
      infDeg s = (D.natDegree / 2 : ℕ) ∧ infSgn s = 1 := by
  obtain ⟨s, ⟨hsq, hsgn⟩, -⟩ := existsUnique_sq_eq_toLaurentInf_of_monic_even h2 hD hEven
  have hsne : s ≠ 0 := infSgn_ne_zero_iff.mp (hsgn ▸ one_ne_zero)
  have hdeg : infDeg s = (D.natDegree / 2 : ℕ) := by
    have h2s := infDeg_pow hsne 2
    rw [hsq, infDeg_toLaurentInf_poly] at h2s
    obtain ⟨m, hm⟩ := hEven
    have hdiv : D.natDegree / 2 = m := by omega
    rw [hdiv]; rw [hm] at h2s; omega
  exact ⟨s, hsq, hdeg, hsgn⟩

end HenselSqrt

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness for `principalUnits ℚ`: $1 + T^{-1} \in U^{(1)}(\mathbb{Q}_\infty)$ is a
nontrivial principal unit. -/
theorem exists_ne_one_mem_principalUnits_rat :
    ∃ u : (LaurentSeries ℚ)ˣ, u ≠ 1 ∧ u ∈ principalUnits ℚ := by
  let f : PowerSeries ℚ := 1 + PowerSeries.X
  have hf1 : PowerSeries.constantCoeff f = 1 := by simp [f]
  refine ⟨principalUnitOfPowerSeries f hf1, ?_, (principalUnitOfPowerSeries f hf1).property⟩
  intro h
  have hc := congrArg (fun u : (LaurentSeries ℚ)ˣ ↦ (u : LaurentSeries ℚ).coeff 1) h
  rw [coe_principalUnitOfPowerSeries, Units.val_one, HahnSeries.coeff_one,
    ite_eq_right (by decide : (1 : ℤ) ≠ 0)] at hc
  simp [f] at hc

/-- Negative witness for `principalUnits ℚ`: $T = X^{-1}$ is a unit outside $U^{(1)}$. -/
theorem exists_notMem_principalUnits_rat :
    ∃ u : (LaurentSeries ℚ)ˣ, u ∉ principalUnits ℚ := by
  refine ⟨Units.mk0 (HahnSeries.single (-1) (1 : ℚ)) (HahnSeries.single_ne_zero one_ne_zero), ?_⟩
  intro hmem
  have h0 := (mem_principalUnits_iff.mp hmem).1
  simp at h0

/-- Active witness for `exists_sq_eq_toLaurentInf_of_monic_even` over $\mathbb{F}_3$:
$D = T^2 + 1 \in \mathbb{F}_3[T]$ has a square root in $\mathbb{F}_3((T^{-1}))$ of degree `1`
and leading sign `1`. -/
theorem exists_sq_eq_X_sq_add_one_zmod3 :
    ∃ s : LaurentSeries (ZMod 3),
      s ^ 2 = RatFunc.toLaurentInf (ZMod 3)
        (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) (Polynomial.X ^ 2 + 1)) ∧
      infDeg s = 1 ∧ infSgn s = 1 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have hmonic : (Polynomial.X ^ 2 + 1 : (ZMod 3)[X]).Monic := by
    refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2) ?_
    rw [Polynomial.degree_one, Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (by decide)
  have hdeg : (Polynomial.X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by
    have hlt : (1 : (ZMod 3)[X]).natDegree < (Polynomial.X ^ 2 : (ZMod 3)[X]).natDegree := by simp
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  obtain ⟨s, hsq, hds, hsgn⟩ := exists_sq_eq_toLaurentInf_of_monic_even h2 hmonic
    (by rw [hdeg]; exact ⟨1, rfl⟩)
  exact ⟨s, hsq, by simpa [hdeg] using hds, hsgn⟩

/-- Non-vacuity witness for `infPolyPart`, `infFracPart`, and `infTailCoords` over $\mathbb{Q}$. -/
theorem exists_infPolyPart_and_infTailCoords_witness_rat :
    ∃ w : LaurentSeries ℚ,
      infPolyPart ℚ w = Polynomial.C 3 + Polynomial.X * Polynomial.C 2 ∧
      infTailCoords ℚ 1 w = 0 ∧ infTailCoords ℚ 2 w ≠ 0 := by
  refine ⟨HahnSeries.single (-1) 2 + HahnSeries.single 0 3 + HahnSeries.single 2 5, ?_, ?_, ?_⟩
  · ext j; rw [coeff_infPolyPart]
    rcases j with _ | j
    · simp
    · rcases j with _ | j
      · simp
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (Nat.succ_ne_zero _),
          Polynomial.coeff_X_mul, zero_add, HahnSeries.coeff_add, HahnSeries.coeff_single]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          add_zero, add_zero]
  · ext i; fin_cases i; simp [infTailCoords_apply]
  · intro h
    have h1 := congrFun h ⟨1, by decide⟩
    simp [infTailCoords_apply] at h1

end Witnesses

end LaurentSeries
