module

public import PaperLib.FieldTheory.RatFunc.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Local Laurent Expansions, Residues on `ℙ¹(ℂ)`, and Analytic Evaluation Calculus

This module develops the local Laurent series theory, residue calculus on the complex projective
line $\mathbb{P}^1(\mathbb{C})$, and pointwise analytic differentiation for univariate rational
functions in `RatFunc ℂ`.

## Main declarations

- `RatFunc.laurentAtFinite`, `RatFunc.laurentAtFinite_C`, `RatFunc.laurentAtFinite_X`,
  `RatFunc.laurentAtFinite_X_sub_C`, `RatFunc.laurentAtFinite_algebraMap`,
  `RatFunc.laurentAtFinite_injective`, `RatFunc.zero_le_orderTop_laurentAtFinite_of_eval_ne_zero`,
  `RatFunc.laurentAtFinite_coeff_zero_of_eval_ne_zero`: local Laurent series expansion homomorphism
  at any finite point $\sigma \in \mathbb{C}$, valuation bounds at regular points, and constant-term
  evaluation.
- `RatFunc.laurentAtInfty`, `RatFunc.laurentAtInfty_C`, `RatFunc.laurentAtInfty_X`,
  `RatFunc.laurentAtInfty_algebraMap`, `RatFunc.laurentAtInfty_injective`,
  `RatFunc.orderTop_laurentAtInfty_algebraMap`, `RatFunc.order_laurentAtInfty_algebraMap`,
  `RatFunc.orderTop_laurentAtInfty_eq_neg_intDegree`,
  `RatFunc.order_laurentAtInfty_eq_neg_intDegree`: local Laurent series expansion homomorphism at
  $\infty$ in the uniformizer $t = 1/X$, and exact valuation correspondence with
  `-RatFunc.intDegree`.
- `RatFunc.laurentAtFinite_deriv`, `RatFunc.laurentAtInfty_deriv`: intertwining of `RatFunc.deriv`
  with `LaurentSeries.derivative` at finite points and at $\infty$.
- `RatFunc.resFinite`, `RatFunc.resInfty`, `RatFunc.resFinite_sum`, `RatFunc.resInfty_sum`,
  `RatFunc.resFinite_inv_X_sub_C_pow`, `RatFunc.resInfty_inv_X_sub_C_pow`,
  `RatFunc.sum_resFinite_add_resInfty_eq_zero`: local residues at finite points and at $\infty$,
  exact residue formulas for principal parts $(X - a)^{-k}$, and the Residue Sum Theorem on
  $\mathbb{P}^1(\mathbb{C})$.
- `RatFunc.evalFun`, `RatFunc.evalFun_eq_eval`, `RatFunc.denom_add_eval_ne_zero`,
  `RatFunc.denom_mul_eval_ne_zero`, `RatFunc.denom_neg_eval_ne_zero`,
  `RatFunc.denom_sub_eval_ne_zero`, `RatFunc.denom_deriv_eval_ne_zero`, `RatFunc.evalFun_add`,
  `RatFunc.evalFun_mul`, `RatFunc.evalFun_neg`, `RatFunc.evalFun_sub`, `RatFunc.hasDerivAt_evalFun`,
  `RatFunc.deriv_evalFun`, `RatFunc.hasDerivAt_eval`, `RatFunc.deriv_eval`: pointwise evaluation
  as a function `K → K`, denominator non-vanishing under rational operations and differentiation,
  and analytic differentiation matching `RatFunc.deriv`.
- `RatFunc.resFinite_zero_one_div_X`, `RatFunc.resInfty_one_div_X`,
  `RatFunc.resFinite_zero_one_div_X_sq`, `RatFunc.hasDerivAt_evalFun_one_div_X`: concrete
  non-vacuity witnesses.

All results are proved under standard Lean axioms.
-/

public section

open scoped Polynomial LaurentSeries PowerSeries

namespace PaperLib.RatFunc

open _root_.RatFunc

/-! ### Local Laurent expansions at finite points -/

section LaurentAtFinite

private theorem laurentAtFinitePoly_eq (σ : ℂ) (p : ℂ[X]) :
    Polynomial.eval₂RingHom HahnSeries.C
        (HahnSeries.C σ + HahnSeries.single (1 : ℤ) (1 : ℂ)) p =
      HahnSeries.ofPowerSeries ℤ ℂ (p.taylor σ : PowerSeries ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.coe_add] at hp hq ⊢
    rw [hp, hq]
  | monomial n c =>
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.taylor_monomial,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_add,
      Polynomial.coe_X, map_mul, map_pow, map_add, HahnSeries.ofPowerSeries_C,
      HahnSeries.ofPowerSeries_X, add_comm]

private theorem laurentAtFinitePoly_injective (σ : ℂ) :
    Function.Injective (Polynomial.eval₂RingHom HahnSeries.C
      (HahnSeries.C σ + HahnSeries.single (1 : ℤ) (1 : ℂ))) := fun p q hpq ↦ by
  rw [laurentAtFinitePoly_eq, laurentAtFinitePoly_eq] at hpq
  exact (Polynomial.taylor_injective σ)
    (Polynomial.coe_injective ℂ (HahnSeries.ofPowerSeries_injective hpq))

/-- Local Laurent series expansion homomorphism `RatFunc ℂ →+* LaurentSeries ℂ` at a finite point
$\sigma \in \mathbb{C}$, sending $X \mapsto \sigma + t$. -/
noncomputable def laurentAtFinite (σ : ℂ) : RatFunc ℂ →+* LaurentSeries ℂ :=
  RatFunc.liftRingHom
    (Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.C σ + HahnSeries.single (1 : ℤ) (1 : ℂ)))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (laurentAtFinitePoly_injective σ))

/-- `laurentAtFinite σ` maps constants `C c` to constant Laurent series `HahnSeries.C c`. -/
@[simp]
theorem laurentAtFinite_C (σ c : ℂ) :
    laurentAtFinite σ (C c) = HahnSeries.C c := by
  rw [laurentAtFinite, ← algebraMap_C, liftRingHom_algebraMap]
  simp

/-- `laurentAtFinite σ` maps the indeterminate `X` to $\sigma + t$. -/
@[simp]
theorem laurentAtFinite_X (σ : ℂ) :
    laurentAtFinite σ X = HahnSeries.C σ + HahnSeries.single (1 : ℤ) (1 : ℂ) := by
  rw [laurentAtFinite, ← algebraMap_X, liftRingHom_algebraMap]
  simp

/-- `laurentAtFinite σ` maps the local coordinate $X - \sigma$ to the uniformizer $t$. -/
theorem laurentAtFinite_X_sub_C (σ : ℂ) :
    laurentAtFinite σ (X - C σ) = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
  rw [map_sub, laurentAtFinite_X, laurentAtFinite_C]
  ring

/-- On polynomials, `laurentAtFinite σ` agrees with the Taylor series centered at $\sigma$. -/
@[simp]
theorem laurentAtFinite_algebraMap (σ : ℂ) (p : ℂ[X]) :
    laurentAtFinite σ (algebraMap ℂ[X] (RatFunc ℂ) p) =
      HahnSeries.ofPowerSeries ℤ ℂ (p.taylor σ : PowerSeries ℂ) := by
  rw [laurentAtFinite, liftRingHom_algebraMap, laurentAtFinitePoly_eq]

/-- The local Laurent expansion homomorphism at any finite point $\sigma \in \mathbb{C}$ is
injective. -/
theorem laurentAtFinite_injective (σ : ℂ) : Function.Injective (laurentAtFinite σ) :=
  RingHom.injective (laurentAtFinite σ)

private theorem laurentAtFinite_eq_ofPowerSeries_of_eval_ne_zero {r : RatFunc ℂ} {σ : ℂ}
    (hσ : r.denom.eval σ ≠ 0) :
    ∃ f : PowerSeries ℂ,
      laurentAtFinite σ r = HahnSeries.ofPowerSeries ℤ ℂ f ∧
      PowerSeries.constantCoeff f = r.num.eval σ / r.denom.eval σ := by
  let u : PowerSeries ℂ := (r.denom.taylor σ : PowerSeries ℂ)
  have hu_const : PowerSeries.constantCoeff u = r.denom.eval σ := by
    simp [u]
  have hu : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (hu_const.symm ▸ hσ.isUnit)
  obtain ⟨v, hv⟩ := hu
  have hinv : (HahnSeries.ofPowerSeries ℤ ℂ u)⁻¹ =
      HahnSeries.ofPowerSeries ℤ ℂ ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
    rw [← hv]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← map_mul, Units.mul_inv, map_one]
  refine ⟨(r.num.taylor σ : PowerSeries ℂ) * ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ), ?_, ?_⟩
  · conv_lhs => rw [← num_div_denom r]
    rw [map_div₀, laurentAtFinite_algebraMap, laurentAtFinite_algebraMap,
      div_eq_mul_inv, hinv, ← map_mul]
  · have hmul_const : PowerSeries.constantCoeff u *
        PowerSeries.constantCoeff ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 := by
      rw [← map_mul, ← hv, Units.mul_inv, map_one]
    have hv_const : PowerSeries.constantCoeff ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
        (r.denom.eval σ)⁻¹ := by
      rw [hu_const] at hmul_const
      exact eq_inv_of_mul_eq_one_right hmul_const
    have hnum_const : PowerSeries.constantCoeff (r.num.taylor σ : PowerSeries ℂ) =
        r.num.eval σ := by
      simp
    rw [map_mul, hnum_const, hv_const, div_eq_mul_inv]

/-- If the reduced denominator of $r \in \mathbb{C}(X)$ does not vanish at $\sigma$, then
`laurentAtFinite σ r` has nonnegative Laurent order. -/
theorem zero_le_orderTop_laurentAtFinite_of_eval_ne_zero {r : RatFunc ℂ} {σ : ℂ}
    (hσ : r.denom.eval σ ≠ 0) :
    (0 : WithTop ℤ) ≤ (laurentAtFinite σ r).orderTop := by
  obtain ⟨f, hf, _⟩ := laurentAtFinite_eq_ofPowerSeries_of_eval_ne_zero hσ
  rw [hf, PowerSeries.orderTop_coe]
  cases f.order with
  | top => simp
  | coe n => simp

/-- If the reduced denominator of $r \in \mathbb{C}(X)$ does not vanish at $\sigma$, then every
negative-index Laurent coefficient of `laurentAtFinite σ r` vanishes. -/
theorem laurentAtFinite_coeff_eq_zero_of_neg {r : RatFunc ℂ} {σ : ℂ}
    (hσ : r.denom.eval σ ≠ 0) {n : ℤ} (hn : n < 0) :
    (laurentAtFinite σ r).coeff n = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop <|
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hn)
      (zero_le_orderTop_laurentAtFinite_of_eval_ne_zero hσ)

/-- If the reduced denominator of $r \in \mathbb{C}(X)$ does not vanish at $\sigma$, then the
constant term of `laurentAtFinite σ r` equals
$r_{\mathrm{num}}(\sigma) / r_{\mathrm{denom}}(\sigma)$. -/
theorem laurentAtFinite_coeff_zero_of_eval_ne_zero {r : RatFunc ℂ} {σ : ℂ}
    (hσ : r.denom.eval σ ≠ 0) :
    (laurentAtFinite σ r).coeff 0 = r.num.eval σ / r.denom.eval σ := by
  obtain ⟨f, hf, hconst⟩ := laurentAtFinite_eq_ofPowerSeries_of_eval_ne_zero hσ
  rw [hf, PowerSeries.coeff_coe]
  simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hconst

end LaurentAtFinite

/-! ### Local Laurent expansions at `∞` -/

section LaurentAtInfty

private theorem single_neg_one_pow (k : ℕ) :
    (HahnSeries.single (-1 : ℤ) (1 : ℂ)) ^ k = HahnSeries.single (-(k : ℤ)) (1 : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one,
      show -(k : ℤ) + -1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring]

private theorem laurentAtInftyPoly_eq (p : ℂ[X]) :
    Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) p =
      ∑ k ∈ Finset.range (p.natDegree + 1), HahnSeries.single (-(k : ℤ)) (p.coeff k) := by
  conv_lhs => rw [Polynomial.as_sum_range p]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, single_neg_one_pow,
      HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

private theorem laurentAtInftyPoly_coeff_neg (p : ℂ[X]) (d : ℕ) :
    (Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) p).coeff
        (-(d : ℤ)) = p.coeff d := by
  rw [laurentAtInftyPoly_eq, HahnSeries.coeff_sum]
  have hsum :
      (∑ k ∈ Finset.range (p.natDegree + 1),
        (HahnSeries.single (-(k : ℤ)) (p.coeff k)).coeff (-(d : ℤ))) =
      ∑ k ∈ Finset.range (p.natDegree + 1), if k = d then p.coeff k else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [HahnSeries.coeff_single]
      simp [show -(d : ℤ) = -(k : ℤ) ↔ k = d by omega]
  rw [hsum, Finset.sum_ite_eq']
  split_ifs with hd
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range] using hd)]

private theorem laurentAtInftyPoly_injective :
    Function.Injective (Polynomial.eval₂RingHom HahnSeries.C
      (HahnSeries.single (-1 : ℤ) (1 : ℂ))) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext d
  rw [← laurentAtInftyPoly_coeff_neg p d, hp, HahnSeries.coeff_zero, Polynomial.coeff_zero]

/-- Local Laurent series expansion homomorphism `RatFunc ℂ →+* LaurentSeries ℂ` at $\infty$,
sending $X \mapsto t^{-1}$. -/
noncomputable def laurentAtInfty : RatFunc ℂ →+* LaurentSeries ℂ :=
  RatFunc.liftRingHom
    (Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ laurentAtInftyPoly_injective)

/-- `laurentAtInfty` maps constants `C c` to constant Laurent series `HahnSeries.C c`. -/
@[simp]
theorem laurentAtInfty_C (c : ℂ) : laurentAtInfty (C c) = HahnSeries.C c := by
  rw [laurentAtInfty, ← algebraMap_C, liftRingHom_algebraMap]
  simp

/-- `laurentAtInfty` maps the indeterminate `X` to $t^{-1}$. -/
@[simp]
theorem laurentAtInfty_X :
    laurentAtInfty X = HahnSeries.single (-1 : ℤ) (1 : ℂ) := by
  rw [laurentAtInfty, ← algebraMap_X, liftRingHom_algebraMap]
  simp

/-- Explicit expansion of a polynomial under `laurentAtInfty` in powers of $t = X^{-1}$. -/
theorem laurentAtInfty_algebraMap (p : ℂ[X]) :
    laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) p) =
      ∑ k ∈ Finset.range (p.natDegree + 1), HahnSeries.single (-(k : ℤ)) (p.coeff k) := by
  rw [laurentAtInfty, liftRingHom_algebraMap, laurentAtInftyPoly_eq]

/-- The local Laurent expansion homomorphism at $\infty$ is injective. -/
theorem laurentAtInfty_injective : Function.Injective laurentAtInfty :=
  RingHom.injective laurentAtInfty

private theorem neg_natDegree_le_orderTop_laurentAtInfty_algebraMap (p : ℂ[X]) :
    ((-(p.natDegree : ℤ) : ℤ) : WithTop ℤ) ≤
      (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) p)).orderTop := by
  rw [laurentAtInfty, liftRingHom_algebraMap, HahnSeries.le_orderTop_iff_forall]
  intro j hj
  have hj_neg : j < -(p.natDegree : ℤ) := by exact_mod_cast hj
  rw [show j = -((-j).toNat : ℤ) by rw [Int.toNat_of_nonneg (by omega), neg_neg],
    laurentAtInftyPoly_coeff_neg]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- At $\infty$, the `orderTop` of any nonzero polynomial $p \in \mathbb{C}[X]$ equals
$-\deg p$. -/
theorem orderTop_laurentAtInfty_algebraMap {p : ℂ[X]} (hp : p ≠ 0) :
    (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) p)).orderTop =
      ((-(p.natDegree : ℤ) : ℤ) : WithTop ℤ) :=
  le_antisymm
    (HahnSeries.orderTop_le_of_coeff_ne_zero <| by
      rw [laurentAtInfty, liftRingHom_algebraMap, laurentAtInftyPoly_coeff_neg]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp)
    (neg_natDegree_le_orderTop_laurentAtInfty_algebraMap p)

/-- At $\infty$, the integer Laurent order of any nonzero polynomial $p \in \mathbb{C}[X]$ equals
$-\deg p$. -/
theorem order_laurentAtInfty_algebraMap {p : ℂ[X]} (hp : p ≠ 0) :
    (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) p)).order = -(p.natDegree : ℤ) := by
  have hne : laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) p) ≠ 0 := by
    intro h0
    exact hp (algebraMap_injective ℂ (laurentAtInfty_injective (by simpa using h0)))
  have htop := orderTop_laurentAtInfty_algebraMap hp
  rw [HahnSeries.orderTop_of_ne_zero hne, ← HahnSeries.order_of_ne hne] at htop
  exact WithTop.coe_injective htop

/-- At $\infty$, the `orderTop` of any nonzero rational function $r \in \mathbb{C}(X)$ equals
$-\mathrm{intDegree}(r)$. -/
theorem orderTop_laurentAtInfty_eq_neg_intDegree {r : RatFunc ℂ} (hr : r ≠ 0) :
    (laurentAtInfty r).orderTop = ((-r.intDegree : ℤ) : WithTop ℤ) := by
  have hnum0 : r.num ≠ 0 := num_ne_zero hr
  have hden0 : r.denom ≠ 0 := r.denom_ne_zero
  have hdeg_eq : (r.num.natDegree : ℤ) - (r.denom.natDegree : ℤ) = r.intDegree := by
    conv_rhs => rw [← num_div_denom r]
    rw [intDegree_div (algebraMap_ne_zero hnum0) (algebraMap_ne_zero hden0),
      intDegree_polynomial, intDegree_polynomial]
  have hmul : r * algebraMap ℂ[X] (RatFunc ℂ) r.denom = algebraMap ℂ[X] (RatFunc ℂ) r.num := by
    conv_lhs =>
      arg 1
      rw [← num_div_denom r]
    exact div_mul_cancel₀ _ (algebraMap_ne_zero hden0)
  have hne : laurentAtInfty r ≠ 0 := fun h0 ↦
    hr (laurentAtInfty_injective (by simpa using h0))
  have hord := congrArg (fun x : LaurentSeries ℂ ↦ x.orderTop) (congrArg laurentAtInfty hmul)
  rw [map_mul, HahnSeries.orderTop_mul, orderTop_laurentAtInfty_algebraMap hden0,
    orderTop_laurentAtInfty_algebraMap hnum0, HahnSeries.orderTop_of_ne_zero hne,
    ← HahnSeries.order_of_ne hne] at hord
  have hsum : (laurentAtInfty r).order + -(r.denom.natDegree : ℤ) = -(r.num.natDegree : ℤ) := by
    exact_mod_cast hord
  rw [HahnSeries.orderTop_of_ne_zero hne, ← HahnSeries.order_of_ne hne]
  congr 1
  omega

/-- At $\infty$, the integer Laurent order of any nonzero rational function $r \in \mathbb{C}(X)$
equals $-\mathrm{intDegree}(r)$. -/
theorem order_laurentAtInfty_eq_neg_intDegree {r : RatFunc ℂ} (hr : r ≠ 0) :
    (laurentAtInfty r).order = -r.intDegree := by
  have hne : laurentAtInfty r ≠ 0 := fun h0 ↦
    hr (laurentAtInfty_injective (by simpa using h0))
  have htop := orderTop_laurentAtInfty_eq_neg_intDegree hr
  rw [HahnSeries.orderTop_of_ne_zero hne, ← HahnSeries.order_of_ne hne] at htop
  exact WithTop.coe_injective htop

end LaurentAtInfty

/-! ### Intertwining with `RatFunc.deriv` -/

section Intertwining

/-- `laurentAtFinite σ` intertwines `RatFunc.deriv` with `LaurentSeries.derivative`. -/
theorem laurentAtFinite_deriv (σ : ℂ) (r : RatFunc ℂ) :
    LaurentSeries.derivative ℂ (laurentAtFinite σ r) = laurentAtFinite σ (RatFunc.deriv r) := by
  have hpoly (p : ℂ[X]) :
      LaurentSeries.derivative ℂ (laurentAtFinite σ (algebraMap ℂ[X] (RatFunc ℂ) p)) =
        laurentAtFinite σ (RatFunc.deriv (algebraMap ℂ[X] (RatFunc ℂ) p)) := by
    rw [deriv_algebraMap, laurentAtFinite_algebraMap, laurentAtFinite_algebraMap,
      ← PowerSeries.coe_derivative, PowerSeries.derivative_coe]
    congr 2
    rw [Polynomial.taylor_apply, Polynomial.taylor_apply, Polynomial.derivative_comp,
      Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero,
      one_mul]
  conv_lhs => rw [← num_div_denom r]
  conv_rhs => rw [← num_div_denom r]
  simp only [map_div₀, LaurentSeries.derivative_div, hpoly, RatFunc.deriv_div, deriv_algebraMap,
    map_sub, map_mul, map_pow]

/-- `laurentAtInfty` intertwines `RatFunc.deriv` with $-t^2 \frac{d}{dt}$ on Laurent series. -/
theorem laurentAtInfty_deriv (r : RatFunc ℂ) :
    -(HahnSeries.single (2 : ℤ) (1 : ℂ)) * LaurentSeries.derivative ℂ (laurentAtInfty r) =
      laurentAtInfty (RatFunc.deriv r) := by
  have hX :
      -(HahnSeries.single (2 : ℤ) (1 : ℂ)) * LaurentSeries.derivative ℂ (laurentAtInfty X) =
        laurentAtInfty (RatFunc.deriv X) := by
    rw [deriv_X, map_one laurentAtInfty, laurentAtInfty_X]
    ext m
    rw [neg_mul, HahnSeries.coeff_neg, HahnSeries.coeff_single_mul, one_mul,
      LaurentSeries.coeff_derivative, HahnSeries.coeff_single, HahnSeries.coeff_one]
    simp only [show m - 2 + 1 = -1 ↔ m = 0 by omega]
    split_ifs with hm
    · subst hm
      norm_num
    · simp
  have hpoly (p : ℂ[X]) :
      -(HahnSeries.single (2 : ℤ) (1 : ℂ)) *
          LaurentSeries.derivative ℂ (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) p)) =
        laurentAtInfty (RatFunc.deriv (algebraMap ℂ[X] (RatFunc ℂ) p)) := by
    induction p using Polynomial.induction_on with
    | C c =>
      rw [deriv_algebraMap, Polynomial.derivative_C, map_zero, map_zero, algebraMap_C,
        laurentAtInfty_C]
      have hd : LaurentSeries.derivative ℂ (HahnSeries.C c) = 0 :=
        LaurentSeries.derivative_eq_zero_iff_exists_C.mpr ⟨c, rfl⟩
      rw [hd, mul_zero]
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, RatFunc.deriv_add, map_add, mul_add, h₁, h₂]
    | monomial n c h =>
      rw [pow_succ, ← mul_assoc]
      set q₀ : ℂ[X] := Polynomial.C c * Polynomial.X ^ n
      have hmul : algebraMap ℂ[X] (RatFunc ℂ) (q₀ * Polynomial.X) =
          algebraMap ℂ[X] (RatFunc ℂ) q₀ * X := by
        rw [map_mul, algebraMap_X]
      rw [hmul, RatFunc.deriv_mul, map_add, map_mul laurentAtInfty, map_mul laurentAtInfty,
        map_mul laurentAtInfty, LaurentSeries.derivative_mul, ← h, ← hX]
      ring
  conv_lhs => rw [← num_div_denom r]
  conv_rhs => rw [← num_div_denom r]
  simp only [map_div₀, LaurentSeries.derivative_div, RatFunc.deriv_div, map_sub, map_mul, map_pow,
    ← deriv_algebraMap, ← hpoly]
  ring

end Intertwining

/-! ### Local residues and the Residue Sum Theorem on `ℙ¹(ℂ)` -/

section Residues

/-- The local residue of $r \in \mathbb{C}(X)$ at a finite point $\sigma \in \mathbb{C}$, defined
as the coefficient of $(X - \sigma)^{-1}$ in its Laurent expansion at $\sigma$. -/
noncomputable def resFinite (σ : ℂ) (r : RatFunc ℂ) : ℂ :=
  (laurentAtFinite σ r).coeff (-1)

/-- Definitional formula for `RatFunc.resFinite`. -/
theorem resFinite_def (σ : ℂ) (r : RatFunc ℂ) :
    resFinite σ r = (laurentAtFinite σ r).coeff (-1) := by
  rfl

/-- The local residue of $r \in \mathbb{C}(X)$ at $\infty$, defined as
$-\mathrm{coeff}_1(\mathrm{laurentAtInfty}(r))$ (corresponding to the differential $r(z)\,dz =
-r(t^{-1}) t^{-2}\,dt$). -/
noncomputable def resInfty (r : RatFunc ℂ) : ℂ :=
  -((laurentAtInfty r).coeff 1)

/-- Definitional formula for `RatFunc.resInfty`. -/
theorem resInfty_def (r : RatFunc ℂ) :
    resInfty r = -((laurentAtInfty r).coeff 1) := by
  rfl

/-- `resFinite σ` vanishes at `0`. -/
@[simp]
theorem resFinite_zero (σ : ℂ) : resFinite σ 0 = 0 := by
  simp [resFinite_def]

/-- `resFinite σ` is additive. -/
theorem resFinite_add (σ : ℂ) (r s : RatFunc ℂ) :
    resFinite σ (r + s) = resFinite σ r + resFinite σ s := by
  simp [resFinite_def]

/-- `resFinite σ` commutes with finite sums. -/
theorem resFinite_sum {ι : Type*} (σ : ℂ) (t : Finset ι) (f : ι → RatFunc ℂ) :
    resFinite σ (∑ i ∈ t, f i) = ∑ i ∈ t, resFinite σ (f i) := by
  classical
  induction t using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => rw [Finset.sum_cons, resFinite_add, ih, Finset.sum_cons]

/-- `resFinite σ` commutes with negation. -/
theorem resFinite_neg (σ : ℂ) (r : RatFunc ℂ) :
    resFinite σ (-r) = -resFinite σ r := by
  simp [resFinite_def]

/-- `resFinite σ` commutes with subtraction. -/
theorem resFinite_sub (σ : ℂ) (r s : RatFunc ℂ) :
    resFinite σ (r - s) = resFinite σ r - resFinite σ s := by
  simp [resFinite_def]

/-- `resFinite σ` is $\mathbb{C}$-linear with respect to scalar multiplication. -/
theorem resFinite_smul (σ c : ℂ) (r : RatFunc ℂ) :
    resFinite σ (c • r) = c * resFinite σ r := by
  rw [resFinite_def, resFinite_def, smul_eq_C_mul, map_mul, laurentAtFinite_C,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

/-- `resInfty` vanishes at `0`. -/
@[simp]
theorem resInfty_zero : resInfty 0 = 0 := by
  simp [resInfty_def]

/-- `resInfty` is additive. -/
theorem resInfty_add (r s : RatFunc ℂ) :
    resInfty (r + s) = resInfty r + resInfty s := by
  rw [resInfty_def, resInfty_def, resInfty_def, map_add, HahnSeries.coeff_add, neg_add]

/-- `resInfty` commutes with finite sums. -/
theorem resInfty_sum {ι : Type*} (t : Finset ι) (f : ι → RatFunc ℂ) :
    resInfty (∑ i ∈ t, f i) = ∑ i ∈ t, resInfty (f i) := by
  classical
  induction t using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => rw [Finset.sum_cons, resInfty_add, ih, Finset.sum_cons]

/-- `resInfty` commutes with negation. -/
theorem resInfty_neg (r : RatFunc ℂ) :
    resInfty (-r) = -resInfty r := by
  simp [resInfty_def]

/-- `resInfty` commutes with subtraction. -/
theorem resInfty_sub (r s : RatFunc ℂ) :
    resInfty (r - s) = resInfty r - resInfty s := by
  rw [sub_eq_add_neg, resInfty_add, resInfty_neg, sub_eq_add_neg]

/-- `resInfty` is $\mathbb{C}$-linear with respect to scalar multiplication. -/
theorem resInfty_smul (c : ℂ) (r : RatFunc ℂ) :
    resInfty (c • r) = c * resInfty r := by
  rw [resInfty_def, resInfty_def, smul_eq_C_mul, map_mul, laurentAtInfty_C,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, mul_neg]

/-- Every polynomial has zero residue at every finite point $\sigma \in \mathbb{C}$. -/
@[simp]
theorem resFinite_algebraMap (σ : ℂ) (p : ℂ[X]) :
    resFinite σ (algebraMap ℂ[X] (RatFunc ℂ) p) = 0 := by
  rw [resFinite_def, laurentAtFinite_algebraMap, PowerSeries.coeff_coe]
  simp

/-- Every polynomial has zero residue at $\infty$. -/
@[simp]
theorem resInfty_algebraMap (p : ℂ[X]) :
    resInfty (algebraMap ℂ[X] (RatFunc ℂ) p) = 0 := by
  rw [resInfty_def, laurentAtInfty_algebraMap, HahnSeries.coeff_sum]
  have hsum :
      (∑ k ∈ Finset.range (p.natDegree + 1),
        (HahnSeries.single (-(k : ℤ)) (p.coeff k)).coeff 1) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ HahnSeries.coeff_single_of_ne (by omega)
  rw [hsum, neg_zero]

/-- If the reduced denominator of $r \in \mathbb{C}(X)$ does not vanish at $\sigma$, then
`resFinite σ r = 0`. -/
theorem resFinite_eq_zero_of_denom_eval_ne_zero {r : RatFunc ℂ} {σ : ℂ}
    (hσ : r.denom.eval σ ≠ 0) :
    resFinite σ r = 0 :=
  laurentAtFinite_coeff_eq_zero_of_neg hσ (by omega)

/-- Exact finite residue of the principal-part monomial $(X - a)^{-k}$ ($k \in \mathbb{N}$): it
equals $1$ when $a = \sigma$ and $k = 1$, and $0$ otherwise. -/
theorem resFinite_inv_X_sub_C_pow (σ a : ℂ) (k : ℕ) :
    resFinite σ (((X - C a) ^ k)⁻¹) = if a = σ ∧ k = 1 then 1 else 0 := by
  cases k with
  | zero =>
    simp only [pow_zero, inv_one]
    have h1 : resFinite σ (1 : RatFunc ℂ) = 0 := by
      simpa [map_one] using resFinite_algebraMap σ 1
    simp [h1]
  | succ k =>
    rw [resFinite_def, map_inv₀, map_pow, map_sub, laurentAtFinite_X, laurentAtFinite_C]
    by_cases hσ : a = σ
    · subst hσ
      rw [show HahnSeries.C a + HahnSeries.single (1 : ℤ) (1 : ℂ) - HahnSeries.C a =
            HahnSeries.single (1 : ℤ) (1 : ℂ) by ring,
        HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one, HahnSeries.inv_single, inv_one,
        HahnSeries.coeff_single]
      rcases k with _ | k
      · simp
      · simp only [show (-1 : ℤ) ≠ -((k + 1 + 1 : ℕ) : ℤ) by omega,
          show k + 1 + 1 ≠ 1 by omega, and_false, ↓reduceIte]
    · let u : PowerSeries ℂ := PowerSeries.C (σ - a) + PowerSeries.X
      have hu : IsUnit u :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [u, sub_ne_zero.mpr (Ne.symm hσ)])
      obtain ⟨v, hv⟩ := hu
      have hu_eq : HahnSeries.C σ + HahnSeries.single (1 : ℤ) (1 : ℂ) - HahnSeries.C a =
          HahnSeries.ofPowerSeries ℤ ℂ u := by
        simp only [u, map_add, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, map_sub]
        ring
      have hv_pow : (HahnSeries.ofPowerSeries ℤ ℂ (u ^ (k + 1)))⁻¹ =
          HahnSeries.ofPowerSeries ℤ ℂ
            (((v⁻¹ : (PowerSeries ℂ)ˣ) ^ (k + 1) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
        rw [← hv]
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← map_mul, Units.val_pow_eq_pow_val, ← mul_pow, Units.mul_inv, one_pow, map_one]
      rw [hu_eq, ← map_pow, hv_pow, PowerSeries.coeff_coe]
      simp [hσ]

/-- Exact residue at $\infty$ of the principal-part monomial $(X - a)^{-k}$ ($k \in \mathbb{N}$):
it equals $-1$ when $k = 1$, and $0$ otherwise. -/
theorem resInfty_inv_X_sub_C_pow (a : ℂ) (k : ℕ) :
    resInfty (((X - C a) ^ k)⁻¹) = if k = 1 then -1 else 0 := by
  cases k with
  | zero =>
    simp only [pow_zero, inv_one]
    have h1 : resInfty (1 : RatFunc ℂ) = 0 := by
      simpa [map_one] using resInfty_algebraMap 1
    simp [h1]
  | succ k =>
    rw [resInfty_def, map_inv₀, map_pow, map_sub, laurentAtInfty_X, laurentAtInfty_C]
    let u : PowerSeries ℂ := 1 - PowerSeries.C a * PowerSeries.X
    have hu : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [u])
    obtain ⟨v, hv⟩ := hu
    have hu_eq : HahnSeries.single (-1 : ℤ) (1 : ℂ) - HahnSeries.C a =
        HahnSeries.single (-1 : ℤ) (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ u := by
      simp only [u, map_sub, map_one, map_mul, HahnSeries.ofPowerSeries_C,
        HahnSeries.ofPowerSeries_X, mul_sub, mul_one]
      rw [mul_comm (HahnSeries.C a), ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel,
        mul_one, HahnSeries.C_apply, HahnSeries.single_zero_one, one_mul]
    have hv_pow : (HahnSeries.ofPowerSeries ℤ ℂ (u ^ (k + 1)))⁻¹ =
        HahnSeries.ofPowerSeries ℤ ℂ
          (((v⁻¹ : (PowerSeries ℂ)ˣ) ^ (k + 1) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
      rw [← hv]
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← map_mul, Units.val_pow_eq_pow_val, ← mul_pow, Units.mul_inv, one_pow, map_one]
    rw [hu_eq, mul_pow, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_neg_one, ← map_pow,
      mul_inv, HahnSeries.inv_single, inv_one, neg_neg, hv_pow,
      HahnSeries.coeff_single_mul, one_mul]
    rcases k with _ | k
    · simp only [zero_add, Nat.cast_one, pow_one, sub_self, ↓reduceIte]
      have hc0 : PowerSeries.constantCoeff ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 := by
        have hmul : PowerSeries.constantCoeff u *
            PowerSeries.constantCoeff ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 := by
          rw [← map_mul, ← hv, Units.mul_inv, map_one]
        simpa [u] using hmul
      rw [PowerSeries.coeff_coe]
      simp [PowerSeries.coeff_zero_eq_constantCoeff, hc0]
    · rw [PowerSeries.coeff_coe]
      have hneg : (1 : ℤ) - ((k + 1 + 1 : ℕ) : ℤ) < 0 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hneg).elim), neg_zero]
      simp

/-- **Residue Sum Theorem on $\mathbb{P}^1(\mathbb{C})$**: for any rational function
$r \in \mathbb{C}(X)$ and any finite set $S \subset \mathbb{C}$ containing all roots of
`r.denom`, the sum of the finite residues over $S$ plus the residue at $\infty$ vanishes. -/
theorem sum_resFinite_add_resInfty_eq_zero (r : RatFunc ℂ) (S : Finset ℂ)
    (hS : ∀ σ : ℂ, r.denom.eval σ = 0 → σ ∈ S) :
    (∑ σ ∈ S, resFinite σ r) + resInfty r = 0 := by
  classical
  let S₀ : Finset ℂ := r.denom.roots.toFinset
  have hS₀_sub : S₀ ⊆ S := fun a ha ↦ by
    have hroot : a ∈ r.denom.roots := Multiset.mem_toFinset.mp ha
    exact hS a ((Polynomial.mem_roots r.denom_ne_zero).mp hroot)
  let g : ℂ → ℂ[X] := fun a ↦ Polynomial.X - Polynomial.C a
  let n : ℂ → ℕ := fun a ↦ r.denom.roots.count a
  have hden : r.denom = ∏ a ∈ S₀, g a ^ n a := by
    rw [(IsAlgClosed.splits r.denom).eq_prod_roots_of_monic (monic_denom r)]
    exact Finset.prod_multiset_map_count r.denom.roots g
  have hcop : Set.Pairwise (S₀ : Set ℂ) fun a b ↦ IsCoprime (g a) (g b) := fun a _ b _ hab ↦
    ⟨-Polynomial.C (a - b)⁻¹, Polynomial.C (a - b)⁻¹, by
      calc -Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C a) +
            Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C b)
          = Polynomial.C ((a - b)⁻¹ * (a - b)) := by
            simp only [map_mul, map_sub]
            ring
        _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hab), map_one]⟩
  let gi : ℂ → RatFunc ℂ := fun a ↦ (algebraMap ℂ[X] (RatFunc ℂ) (g a))⁻¹
  have hgi : ∀ a ∈ S₀, gi a * algebraMap ℂ[X] (RatFunc ℂ) (g a) = 1 := fun a _ ↦
    inv_mul_cancel₀ (algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a))
  obtain ⟨q, rem, hdeg, hr_eq⟩ :=
    Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
      (K := RatFunc ℂ) r.num (fun a _ ↦ Polynomial.monic_X_sub_C a) hcop n hgi
  have hr_lhs : r = algebraMap ℂ[X] (RatFunc ℂ) r.num * ∏ a ∈ S₀, gi a ^ n a := by
    conv_lhs => rw [← num_div_denom r, hden, map_prod]
    simp only [map_pow, div_eq_mul_inv, gi, Finset.prod_inv_distrib, inv_pow]
  rw [← hr_lhs] at hr_eq
  have hterm : ∀ a ∈ S₀, ∀ j : Fin (n a),
      algebraMap ℂ[X] (RatFunc ℂ) (rem a j) * gi a ^ (j.val + 1) =
        ((rem a j).coeff 0) • (((X - C a) ^ (j.val + 1))⁻¹) := by
    intro a ha j
    have hlt := hdeg a ha j
    rw [Polynomial.degree_X_sub_C a] at hlt
    have hrem : rem a j = Polynomial.C ((rem a j).coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero <| by
        cases hd : (rem a j).degree with
        | bot => exact bot_le
        | coe d =>
          rw [hd] at hlt
          simp [Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hlt)]
    conv_lhs => rw [hrem]
    rw [algebraMap_C, smul_eq_C_mul]
    congr 1
    change (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C a))⁻¹ ^ (j.val + 1) = _
    rw [map_sub, algebraMap_X, algebraMap_C, inv_pow]
  have hres_fin (σ : ℂ) : resFinite σ r =
      ∑ a ∈ S₀, ∑ j : Fin (n a), if a = σ ∧ j.val = 0 then (rem a j).coeff 0 else 0 := by
    rw [hr_eq, resFinite_add, resFinite_algebraMap, zero_add, resFinite_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [resFinite_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hterm a ha j, resFinite_smul, resFinite_inv_X_sub_C_pow]
    by_cases hcond : a = σ ∧ j.val = 0 <;> simp [hcond]
  have hres_inf : resInfty r =
      ∑ a ∈ S₀, ∑ j : Fin (n a), if j.val = 0 then -((rem a j).coeff 0) else 0 := by
    rw [hr_eq, resInfty_add, resInfty_algebraMap, zero_add, resInfty_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [resInfty_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hterm a ha j, resInfty_smul, resInfty_inv_X_sub_C_pow]
    by_cases hj : j.val = 0 <;> simp [hj]
  simp_rw [hres_fin]
  rw [Finset.sum_comm]
  have hinner : ∀ a ∈ S₀,
      (∑ σ ∈ S, ∑ j : Fin (n a), if a = σ ∧ j.val = 0 then (rem a j).coeff 0 else 0) =
        ∑ j : Fin (n a), if j.val = 0 then (rem a j).coeff 0 else 0 := fun a ha ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j.val = 0 <;> simp [hj, hS₀_sub ha]
  rw [Finset.sum_congr rfl hinner, hres_inf, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by
    by_cases hj : j.val = 0 <;> simp [hj]

end Residues

/-! ### Pointwise evaluation and analytic differentiation -/

section EvalFun

variable {K : Type*} [Field K]

/-- Pointwise evaluation of a rational function $r \in K(X)$ as a function $K \to K$ via its
reduced fraction $z \mapsto r_{\mathrm{num}}(z) / r_{\mathrm{denom}}(z)$. -/
noncomputable def evalFun (r : RatFunc K) (z : K) : K :=
  r.num.eval z / r.denom.eval z

/-- Definitional formula for `RatFunc.evalFun`. -/
theorem evalFun_def (r : RatFunc K) (z : K) :
    evalFun r z = r.num.eval z / r.denom.eval z := by
  rfl

/-- `evalFun r z` agrees with Mathlib's `RatFunc.eval (RingHom.id K) z r`. -/
theorem evalFun_eq_eval (r : RatFunc K) (z : K) :
    evalFun r z = RatFunc.eval (RingHom.id K) z r := by
  rfl

/-- If $r = p / q$ in $K(X)$ and $q(z) \ne 0$, then the reduced denominator of $r$ does not vanish
at $z$. -/
theorem denom_eval_ne_zero_of_eq_div {r : RatFunc K} {p q : K[X]} {z : K}
    (hq : q.eval z ≠ 0)
    (hr : r = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) :
    r.denom.eval z ≠ 0 := by
  have hq0 : q ≠ 0 := fun h ↦ hq (by simp [h])
  obtain ⟨t, ht⟩ := (denom_dvd hq0).2 ⟨p, hr⟩
  intro h0
  apply hq
  rw [ht, Polynomial.eval_mul, h0, zero_mul]

/-- If $r = p / q$ in $K(X)$ and $q(z) \ne 0$, then `evalFun r z = p.eval z / q.eval z`. -/
theorem evalFun_eq_div_of_eq_div {r : RatFunc K} {p q : K[X]} {z : K}
    (hq : q.eval z ≠ 0)
    (hr : r = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) :
    evalFun r z = p.eval z / q.eval z := by
  have hq0 : q ≠ 0 := fun h ↦ hq (by simp [h])
  have hrd : r.denom.eval z ≠ 0 := denom_eval_ne_zero_of_eq_div hq hr
  have hcross := congrArg (Polynomial.eval z) ((num_mul_eq_mul_denom_iff hq0).2 hr)
  simp only [Polynomial.eval_mul] at hcross
  rw [evalFun_def, div_eq_div_iff hrd hq]
  exact hcross

/-- Non-vanishing of reduced denominators at $z$ is preserved by addition. -/
theorem denom_add_eval_ne_zero {r s : RatFunc K} {z : K}
    (hr : r.denom.eval z ≠ 0) (hs : s.denom.eval z ≠ 0) :
    (r + s).denom.eval z ≠ 0 := by
  refine denom_eval_ne_zero_of_eq_div (p := r.num * s.denom + r.denom * s.num)
    (q := r.denom * s.denom) (by simp [hr, hs]) ?_
  conv_lhs => rw [← num_div_denom r, ← num_div_denom s]
  rw [div_add_div _ _ (algebraMap_ne_zero r.denom_ne_zero) (algebraMap_ne_zero s.denom_ne_zero),
    map_add, map_mul, map_mul, map_mul]

/-- Non-vanishing of reduced denominators at $z$ is preserved by multiplication. -/
theorem denom_mul_eval_ne_zero {r s : RatFunc K} {z : K}
    (hr : r.denom.eval z ≠ 0) (hs : s.denom.eval z ≠ 0) :
    (r * s).denom.eval z ≠ 0 := by
  refine denom_eval_ne_zero_of_eq_div (p := r.num * s.num) (q := r.denom * s.denom)
    (by simp [hr, hs]) ?_
  conv_lhs => rw [← num_div_denom r, ← num_div_denom s]
  rw [div_mul_div_comm, ← map_mul, ← map_mul]

/-- Non-vanishing of reduced denominators at $z$ is preserved by negation. -/
theorem denom_neg_eval_ne_zero {r : RatFunc K} {z : K} (hr : r.denom.eval z ≠ 0) :
    (-r).denom.eval z ≠ 0 := by
  refine denom_eval_ne_zero_of_eq_div (p := -r.num) (q := r.denom) hr ?_
  conv_lhs => rw [← num_div_denom r]
  rw [map_neg, neg_div]

/-- Non-vanishing of reduced denominators at $z$ is preserved by subtraction. -/
theorem denom_sub_eval_ne_zero {r s : RatFunc K} {z : K}
    (hr : r.denom.eval z ≠ 0) (hs : s.denom.eval z ≠ 0) :
    (r - s).denom.eval z ≠ 0 := by
  rw [sub_eq_add_neg]
  exact denom_add_eval_ne_zero hr (denom_neg_eval_ne_zero hs)

/-- Non-vanishing of reduced denominators at $z$ is preserved by `RatFunc.deriv`. -/
theorem denom_deriv_eval_ne_zero {r : RatFunc K} {z : K} (hr : r.denom.eval z ≠ 0) :
    (RatFunc.deriv r).denom.eval z ≠ 0 :=
  denom_eval_ne_zero_of_eq_div (by simp [hr]) (deriv_def r)

/-- Pointwise evaluation of `0` is `0`. -/
@[simp]
theorem evalFun_zero (z : K) : evalFun (0 : RatFunc K) z = 0 := by
  simp [evalFun_def]

/-- Pointwise evaluation of `1` is `1`. -/
@[simp]
theorem evalFun_one (z : K) : evalFun (1 : RatFunc K) z = 1 := by
  simp [evalFun_def]

/-- Pointwise evaluation of an embedded polynomial agrees with `Polynomial.eval`. -/
@[simp]
theorem evalFun_algebraMap (p : K[X]) (z : K) :
    evalFun (algebraMap K[X] (RatFunc K) p) z = p.eval z := by
  simp [evalFun_def]

/-- Pointwise evaluation of a constant rational function `C c` is `c`. -/
@[simp]
theorem evalFun_C (c z : K) : evalFun (C c) z = c := by
  simp [evalFun_def]

/-- Pointwise evaluation of the indeterminate `X` at $z$ is $z$. -/
@[simp]
theorem evalFun_X (z : K) : evalFun (X : RatFunc K) z = z := by
  simp [evalFun_def]

/-- Additivity of `evalFun` at points where both denominators are nonzero. -/
theorem evalFun_add {r s : RatFunc K} {z : K}
    (hr : r.denom.eval z ≠ 0) (hs : s.denom.eval z ≠ 0) :
    evalFun (r + s) z = evalFun r z + evalFun s z := by
  have hsum : r + s =
      algebraMap K[X] (RatFunc K) (r.num * s.denom + r.denom * s.num) /
        algebraMap K[X] (RatFunc K) (r.denom * s.denom) := by
    conv_lhs => rw [← num_div_denom r, ← num_div_denom s]
    rw [div_add_div _ _ (algebraMap_ne_zero r.denom_ne_zero) (algebraMap_ne_zero s.denom_ne_zero),
      map_add, map_mul, map_mul, map_mul]
  rw [evalFun_eq_div_of_eq_div (by simp [hr, hs]) hsum, evalFun_def, evalFun_def,
    div_add_div _ _ hr hs]
  simp

/-- Multiplicativity of `evalFun` at points where both denominators are nonzero. -/
theorem evalFun_mul {r s : RatFunc K} {z : K}
    (hr : r.denom.eval z ≠ 0) (hs : s.denom.eval z ≠ 0) :
    evalFun (r * s) z = evalFun r z * evalFun s z := by
  have hmul : r * s =
      algebraMap K[X] (RatFunc K) (r.num * s.num) /
        algebraMap K[X] (RatFunc K) (r.denom * s.denom) := by
    conv_lhs => rw [← num_div_denom r, ← num_div_denom s]
    rw [div_mul_div_comm, ← map_mul, ← map_mul]
  rw [evalFun_eq_div_of_eq_div (by simp [hr, hs]) hmul, evalFun_def, evalFun_def, div_mul_div_comm]
  simp

/-- Negation commutes with `evalFun` at points where the denominator is nonzero. -/
theorem evalFun_neg {r : RatFunc K} {z : K} (hr : r.denom.eval z ≠ 0) :
    evalFun (-r) z = -evalFun r z := by
  have hneg : -r =
      algebraMap K[X] (RatFunc K) (-r.num) / algebraMap K[X] (RatFunc K) r.denom := by
    conv_lhs => rw [← num_div_denom r]
    rw [map_neg, neg_div]
  rw [evalFun_eq_div_of_eq_div hr hneg, evalFun_def, Polynomial.eval_neg, neg_div]

/-- Subtraction commutes with `evalFun` at points where both denominators are nonzero. -/
theorem evalFun_sub {r s : RatFunc K} {z : K}
    (hr : r.denom.eval z ≠ 0) (hs : s.denom.eval z ≠ 0) :
    evalFun (r - s) z = evalFun r z - evalFun s z := by
  rw [sub_eq_add_neg, evalFun_add hr (denom_neg_eval_ne_zero hs), evalFun_neg hs, ← sub_eq_add_neg]

/-- Evaluation of `RatFunc.deriv r` at a point where `r.denom` does not vanish agrees with the
quotient-rule formula. -/
theorem evalFun_deriv {r : RatFunc K} {z : K} (hr : r.denom.eval z ≠ 0) :
    evalFun (RatFunc.deriv r) z =
      (r.num.derivative.eval z * r.denom.eval z - r.num.eval z * r.denom.derivative.eval z) /
        (r.denom.eval z) ^ 2 := by
  rw [evalFun_eq_div_of_eq_div (by simp [hr]) (deriv_def r)]
  simp

end EvalFun

section AnalyticDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- At any point $z$ where `r.denom.eval z ≠ 0`, the pointwise evaluation map `evalFun r` is
differentiable at $z$ with derivative `evalFun (RatFunc.deriv r) z`. -/
theorem hasDerivAt_evalFun {r : RatFunc 𝕜} {z : 𝕜} (hr : r.denom.eval z ≠ 0) :
    HasDerivAt (evalFun r) (evalFun (RatFunc.deriv r) z) z := by
  rw [evalFun_deriv hr]
  exact (r.num.hasDerivAt z).div (r.denom.hasDerivAt z) hr

/-- At any point $z$ where `r.denom.eval z ≠ 0`, the analytic derivative of `evalFun r` at $z$
equals `evalFun (RatFunc.deriv r) z`. -/
theorem deriv_evalFun {r : RatFunc 𝕜} {z : 𝕜} (hr : r.denom.eval z ≠ 0) :
    _root_.deriv (evalFun r) z = evalFun (RatFunc.deriv r) z :=
  (hasDerivAt_evalFun hr).deriv

/-- Analytic differentiation of Mathlib's `RatFunc.eval (RingHom.id 𝕜)`: at any point $z$ where
`r.denom.eval z ≠ 0`, `fun w ↦ RatFunc.eval (RingHom.id 𝕜) w r` has derivative
`RatFunc.eval (RingHom.id 𝕜) z (RatFunc.deriv r)`. -/
theorem hasDerivAt_eval {r : RatFunc 𝕜} {z : 𝕜} (hr : r.denom.eval z ≠ 0) :
    HasDerivAt (fun w ↦ RatFunc.eval (RingHom.id 𝕜) w r)
      (RatFunc.eval (RingHom.id 𝕜) z (RatFunc.deriv r)) z := by
  simpa only [← evalFun_eq_eval] using hasDerivAt_evalFun hr

/-- At any point $z$ where `r.denom.eval z ≠ 0`, the analytic derivative of
`fun w ↦ RatFunc.eval (RingHom.id 𝕜) w r` at $z$ equals
`RatFunc.eval (RingHom.id 𝕜) z (RatFunc.deriv r)`. -/
theorem deriv_eval {r : RatFunc 𝕜} {z : 𝕜} (hr : r.denom.eval z ≠ 0) :
    _root_.deriv (fun w ↦ RatFunc.eval (RingHom.id 𝕜) w r) z =
      RatFunc.eval (RingHom.id 𝕜) z (RatFunc.deriv r) :=
  (hasDerivAt_eval hr).deriv

end AnalyticDeriv

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete finite residue witness: $\mathrm{Res}_{0}(1 / X) = 1$. -/
theorem resFinite_zero_one_div_X : resFinite 0 (1 / X) = 1 := by
  have h : (1 / X : RatFunc ℂ) = ((X - C 0) ^ 1)⁻¹ := by simp
  rw [h, resFinite_inv_X_sub_C_pow]
  simp

/-- Concrete residue-at-infinity witness: $\mathrm{Res}_{\infty}(1 / X) = -1$. -/
theorem resInfty_one_div_X : resInfty (1 / X) = -1 := by
  have h : (1 / X : RatFunc ℂ) = ((X - C 0) ^ 1)⁻¹ := by simp
  rw [h, resInfty_inv_X_sub_C_pow]
  simp

/-- Higher-order pole witness: $\mathrm{Res}_{0}(1 / X^2) = 0$. -/
theorem resFinite_zero_one_div_X_sq : resFinite 0 (1 / X ^ 2) = 0 := by
  have h : (1 / X ^ 2 : RatFunc ℂ) = ((X - C 0) ^ 2)⁻¹ := by simp
  rw [h, resFinite_inv_X_sub_C_pow]
  simp

/-- Concrete analytic-differentiation witness: the derivative of `evalFun (1 / X)` at $z = 1$
equals $-1$. -/
theorem hasDerivAt_evalFun_one_div_X :
    HasDerivAt (evalFun (1 / (X : RatFunc ℂ))) (-1) 1 := by
  have hX : (1 / (X : RatFunc ℂ)) =
      algebraMap ℂ[X] (RatFunc ℂ) 1 / algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X := by
    simp
  have hden : (1 / (X : RatFunc ℂ)).denom.eval 1 ≠ 0 :=
    denom_eval_ne_zero_of_eq_div (by simp) hX
  have hd := hasDerivAt_evalFun (r := (1 / (X : RatFunc ℂ))) (z := (1 : ℂ)) hden
  have hval : evalFun (RatFunc.deriv (1 / (X : RatFunc ℂ))) 1 = -1 := by
    have hderiv_eq : RatFunc.deriv (1 / (X : RatFunc ℂ)) =
        algebraMap ℂ[X] (RatFunc ℂ) (-1) / algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ 2) := by
      rw [hX, RatFunc.deriv_div]
      simp
    rw [evalFun_eq_div_of_eq_div (by simp) hderiv_eq]
    simp
  rwa [hval] at hd

end Witnesses

end PaperLib.RatFunc
