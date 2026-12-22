module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.PowerSeries.Inverse
public import PaperLib.FieldTheory.RatFunc.PolarConstantTerm
public import TauCeti.FieldTheory.RatFunc.Map
public import TauCeti.FieldTheory.RatFunc.NumDenom

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Multi-Point Padé Approximation, Evaluation, Partial Fractions, and Expansions at Infinity

Foundational algebraic and complex-analytic API for multi-point Padé rational approximation over
fields and over `ℂ`: reduced poles and pole-free evaluation of rational functions `R : RatFunc K`,
compatibility with coefficient automorphisms `TauCeti.RatFunc.mapRingEquiv`, exact degree types
`[n₁ / n₂]`, simple-pole partial fraction sums and derivative-formula residue recovery, formal
power series expansions at `∞` via reciprocal polynomials, the complex big-`O` bridge along
`Filter.cocompact ℂ`, uniqueness and conjugation invariance at the dimension threshold
`p + n_inf = 2 * M`, and non-uniqueness below the threshold.

## Main declarations

* `RatFunc.HasPoleAt`, `RatFunc.hasPoleAt_mapRingEquiv_iff`, `RatFunc.evalAt_mapRingEquiv`:
  reduced poles, pole-free evaluation arithmetic laws on `RatFunc K`, and compatibility with
  `TauCeti.RatFunc.mapRingEquiv`.
* `RatFunc.HasExactDegree`, `RatFunc.simplePoleSum`, `RatFunc.eq_of_simplePoleSum_eq`,
  `RatFunc.eq_simplePoleSum_of_denom_eq_prod`: exact degree `[n₁ / n₂]`, simple-pole partial
  fraction sums, properness, and residue recovery `P(-λ_j) / Q'(-λ_j)`.
* `RatFunc.revPoly`, `RatFunc.inftySeries`, `RatFunc.coe_revPoly_denom_mul_inftySeries`,
  `RatFunc.coeff_zero_inftySeries_eq_zero_iff`, `RatFunc.coeff_one_inftySeries_of_degree_lt`,
  `RatFunc.coeff_succ_inftySeries_simplePoleSum`, `RatFunc.map_inftySeries`: reciprocal polynomials
  and formal `X⁻¹`-power-series expansions at `∞`.
* `RatFunc.isBigO_evalAt_sub_sum_range_iff`, `RatFunc.isBigO_evalAt_sub_sum_range_succ_iff`,
  `RatFunc.isBigO_evalAt_sub_sum_fin_iff`: exact equivalence over `ℂ` between asymptotic big-`O`
  expansions along `Filter.cocompact ℂ` and formal `inftySeries` coefficient matching.
* `RatFunc.IsMultipointPade`, `RatFunc.eq_of_isMultipointPade`,
  `RatFunc.mapRingEquiv_eq_self_of_isMultipointPade`,
  `RatFunc.im_coeff_num_eq_zero_of_isMultipointPade`,
  `RatFunc.im_coeff_denom_eq_zero_of_isMultipointPade`,
  `RatFunc.im_evalAt_ofReal_eq_zero_of_isMultipointPade`,
  `RatFunc.exists_ne_isMultipointPade_underdetermined`: multi-point Padé uniqueness, automorphism
  and complex-conjugation invariance, and sharpness witness at `p + n_inf = 2 * M - 1`.

## References

* Alexey Kuznetsov, Armin Mohammadioroojeh, *Approximating functions on ${\mathbb R}^+$ by
  exponential sums*, arXiv:2508.19095 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Asymptotics Polynomial PowerSeries

namespace RatFunc

/-! ### 1. Reduced poles, pole-free evaluation, and coefficient automorphisms -/

section PolesAndEval

variable {K L : Type*} [Field K] [Field L]

private lemma num_neg_eq (R : RatFunc K) : (-R).num = -R.num := by
  refine ((TauCeti.RatFunc.num_eq_and_denom_eq_iff_eq_div (z := -R) (p := -R.num) (q := R.denom)
    (isCoprime_num_denom R).neg_left R.monic_denom).mpr ?_).1
  rw [map_neg, neg_div, num_div_denom]

private lemma denom_neg_eq (R : RatFunc K) : (-R).denom = R.denom := by
  refine ((TauCeti.RatFunc.num_eq_and_denom_eq_iff_eq_div (z := -R) (p := -R.num) (q := R.denom)
    (isCoprime_num_denom R).neg_left R.monic_denom).mpr ?_).2
  rw [map_neg, neg_div, num_div_denom]

private lemma eval_eq_zero_of_dvd {p q : K[X]} {z : K} (hdvd : p ∣ q) (hz : p.eval z = 0) :
    q.eval z = 0 := by
  rcases hdvd with ⟨r, rfl⟩
  rw [Polynomial.eval_mul, hz, zero_mul]

private lemma isCoprime_C_mul_inv {p q : K[X]} (hpq : IsCoprime p q) {c : K} (hc : c ≠ 0) :
    IsCoprime (Polynomial.C c⁻¹ * p) (Polynomial.C c⁻¹ * q) := by
  rcases hpq with ⟨a, b, hab⟩
  refine ⟨a * Polynomial.C c, b * Polynomial.C c, ?_⟩
  calc
    a * Polynomial.C c * (Polynomial.C c⁻¹ * p) +
        b * Polynomial.C c * (Polynomial.C c⁻¹ * q)
      = (a * p + b * q) * (Polynomial.C c * Polynomial.C c⁻¹) := by ring
    _ = 1 := by rw [hab, one_mul, ← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1]

private lemma eval_map_ringEquiv (σ : K ≃+* L) (P : K[X]) (z : K) :
    (P.map (σ : K →+* L)).eval (σ z) = σ (P.eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

/-- A rational function `R : RatFunc K` has a (reduced) pole at `z : K` when its normalized monic
denominator `R.denom` vanishes at `z`. -/
def HasPoleAt (R : RatFunc K) (z : K) : Prop := R.denom.eval z = 0

theorem hasPoleAt_def (R : RatFunc K) (z : K) : R.HasPoleAt z = (R.denom.eval z = 0) := rfl

@[simp, grind =]
theorem hasPoleAt_iff (R : RatFunc K) (z : K) : R.HasPoleAt z ↔ R.denom.eval z = 0 := Iff.rfl

/-- `0 : RatFunc K` has no poles. -/
theorem not_hasPoleAt_zero (z : K) : ¬ (0 : RatFunc K).HasPoleAt z := by simp

/-- `1 : RatFunc K` has no poles. -/
theorem not_hasPoleAt_one (z : K) : ¬ (1 : RatFunc K).HasPoleAt z := by simp

/-- A constant rational function `C c` has no poles. -/
theorem not_hasPoleAt_C (c z : K) : ¬ (C c : RatFunc K).HasPoleAt z := by simp

/-- The indeterminate `X : RatFunc K` has no poles. -/
theorem not_hasPoleAt_X (z : K) : ¬ (X : RatFunc K).HasPoleAt z := by simp

/-- A polynomial viewed in `RatFunc K` via `algebraMap` has no poles. -/
theorem not_hasPoleAt_algebraMap (p : K[X]) (z : K) :
    ¬ (algebraMap K[X] (RatFunc K) p).HasPoleAt z := by simp

/-- Negation preserves poles. -/
theorem hasPoleAt_neg_iff (R : RatFunc K) (z : K) : (-R).HasPoleAt z ↔ R.HasPoleAt z := by
  rw [hasPoleAt_iff, hasPoleAt_iff, denom_neg_eq]

/-- Negation preserves absence of a pole at `z`. -/
theorem not_hasPoleAt_neg {R : RatFunc K} {z : K} (h : ¬ R.HasPoleAt z) : ¬ (-R).HasPoleAt z :=
  mt (hasPoleAt_neg_iff R z).mp h

/-- If neither `R₁` nor `R₂` has a pole at `z`, then `R₁ + R₂` has no pole at `z`. -/
theorem not_hasPoleAt_add {R₁ R₂ : RatFunc K} {z : K}
    (h₁ : ¬ R₁.HasPoleAt z) (h₂ : ¬ R₂.HasPoleAt z) : ¬ (R₁ + R₂).HasPoleAt z := by
  rw [hasPoleAt_iff] at h₁ h₂ ⊢
  intro hsum
  have hp := eval_eq_zero_of_dvd (denom_add_dvd R₁ R₂) hsum
  rw [Polynomial.eval_mul] at hp
  exact mul_ne_zero h₁ h₂ hp

/-- If neither `R₁` nor `R₂` has a pole at `z`, then `R₁ - R₂` has no pole at `z`. -/
theorem not_hasPoleAt_sub {R₁ R₂ : RatFunc K} {z : K}
    (h₁ : ¬ R₁.HasPoleAt z) (h₂ : ¬ R₂.HasPoleAt z) : ¬ (R₁ - R₂).HasPoleAt z :=
  sub_eq_add_neg R₁ R₂ ▸ not_hasPoleAt_add h₁ (not_hasPoleAt_neg h₂)

/-- If neither `R₁` nor `R₂` has a pole at `z`, then `R₁ * R₂` has no pole at `z`. -/
theorem not_hasPoleAt_mul {R₁ R₂ : RatFunc K} {z : K}
    (h₁ : ¬ R₁.HasPoleAt z) (h₂ : ¬ R₂.HasPoleAt z) : ¬ (R₁ * R₂).HasPoleAt z := by
  rw [hasPoleAt_iff] at h₁ h₂ ⊢
  intro hprod0
  have hp := eval_eq_zero_of_dvd (denom_mul_dvd R₁ R₂) hprod0
  rw [Polynomial.eval_mul] at hp
  exact mul_ne_zero h₁ h₂ hp

/-- Finite sums preserve absence of a pole at `z`. -/
theorem not_hasPoleAt_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc K) (z : K)
    (h : ∀ i ∈ s, ¬ (f i).HasPoleAt z) : ¬ (∑ i ∈ s, f i).HasPoleAt z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact not_hasPoleAt_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma num_denom_div_of_isCoprime {p q : K[X]} (hpq : IsCoprime p q) (hq : q ≠ 0) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).num =
      Polynomial.C q.leadingCoeff⁻¹ * p ∧
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).denom =
      Polynomial.C q.leadingCoeff⁻¹ * q := by
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  have hlci : q.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hlc
  have hmonic : (Polynomial.C q.leadingCoeff⁻¹ * q).Monic :=
    mul_comm (Polynomial.C q.leadingCoeff⁻¹) q ▸ Polynomial.monic_mul_leadingCoeff_inv hq
  refine (TauCeti.RatFunc.num_eq_and_denom_eq_iff_eq_div
    (isCoprime_C_mul_inv hpq hlc) hmonic).mpr ?_
  rw [map_mul, map_mul, mul_div_mul_left _ _ (algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hlci))]

/-- For coprime `p, q : K[X]` with `q ≠ 0`, `p / q` has a pole at `z` iff `q.eval z = 0`. -/
theorem hasPoleAt_div_algebraMap_iff_of_isCoprime {p q : K[X]}
    (hpq : IsCoprime p q) (hq : q ≠ 0) (z : K) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).HasPoleAt z ↔ q.eval z = 0 := by
  rw [hasPoleAt_iff, (num_denom_div_of_isCoprime hpq hq).2, Polynomial.eval_mul, Polynomial.eval_C,
    mul_eq_zero, or_iff_right (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq))]

/-- Whenever `q.eval z ≠ 0`, the fraction `p / q` in `RatFunc K` has no pole at `z`. -/
theorem not_hasPoleAt_div_algebraMap {p q : K[X]} {z : K} (hq : q.eval z ≠ 0) :
    ¬ (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).HasPoleAt z :=
  fun hpole ↦ hq (eval_eq_zero_of_dvd (denom_div_dvd p q) ((hasPoleAt_iff _ z).mp hpole))

/-- Negation commutes with `evalAt`. -/
theorem evalAt_neg (R : RatFunc K) (z : K) : evalAt z (-R) = -evalAt z R := by
  rw [evalAt_def, evalAt_def, num_neg_eq, denom_neg_eq, Polynomial.eval_neg, neg_div]

/-- Pole-free subtractivity of `evalAt`. -/
theorem evalAt_sub {R₁ R₂ : RatFunc K} {z : K}
    (h₁ : ¬ R₁.HasPoleAt z) (h₂ : ¬ R₂.HasPoleAt z) :
    evalAt z (R₁ - R₂) = evalAt z R₁ - evalAt z R₂ := by
  rw [sub_eq_add_neg, evalAt_add (mt (hasPoleAt_iff R₁ z).mpr h₁)
    (mt (hasPoleAt_iff (-R₂) z).mpr (not_hasPoleAt_neg h₂)), evalAt_neg, sub_eq_add_neg]

/-- Pole-free evaluation of a finite sum of rational functions. -/
theorem evalAt_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc K) (z : K)
    (h : ∀ i ∈ s, ¬ (f i).HasPoleAt z) :
    evalAt z (∑ i ∈ s, f i) = ∑ i ∈ s, evalAt z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, ¬ (f i).HasPoleAt z := fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha,
      evalAt_add (mt (hasPoleAt_iff (f a) z).mpr (h a (Finset.mem_insert_self a s)))
        (mt (hasPoleAt_iff (∑ i ∈ s, f i) z).mpr (not_hasPoleAt_sum s f z hs)),
      ih hs, Finset.sum_insert ha]

/-- If `R` has no pole at `z` and `evalAt z R ≠ 0`, then `R⁻¹` has no pole at `z`. -/
theorem not_hasPoleAt_inv {R : RatFunc K} {z : K}
    (h : ¬ R.HasPoleAt z) (hz : evalAt z R ≠ 0) : ¬ R⁻¹.HasPoleAt z := by
  rw [hasPoleAt_iff] at h ⊢
  have hnum_eq : R.num.eval z = evalAt z R * R.denom.eval z := (div_mul_cancel₀ _ h).symm
  have hnum : R.num.eval z ≠ 0 := hnum_eq ▸ mul_ne_zero hz h
  exact fun hpole ↦ hnum (eval_eq_zero_of_dvd (denom_inv_dvd R) hpole)

/-- If `R` has no pole at `z` and `evalAt z R ≠ 0`, then `evalAt z R⁻¹ = (evalAt z R)⁻¹`. -/
theorem evalAt_inv {R : RatFunc K} {z : K}
    (h : ¬ R.HasPoleAt z) (hz : evalAt z R ≠ 0) : evalAt z R⁻¹ = (evalAt z R)⁻¹ := by
  have hR0 : R ≠ 0 := fun h0 ↦ hz (by simp [h0])
  have hmul := evalAt_mul (mt (hasPoleAt_iff R z).mpr h)
    (mt (hasPoleAt_iff R⁻¹ z).mpr (not_hasPoleAt_inv h hz))
  rw [RatFunc.mul_inv_cancel hR0, evalAt_one] at hmul
  exact eq_inv_of_mul_eq_one_right hmul.symm

/-- If `R₁` and `R₂` have no pole at `z` and `evalAt z R₂ ≠ 0`, then `R₁ / R₂` has no pole at `z`.
-/
theorem not_hasPoleAt_div {R₁ R₂ : RatFunc K} {z : K}
    (h₁ : ¬ R₁.HasPoleAt z) (h₂ : ¬ R₂.HasPoleAt z) (hz₂ : evalAt z R₂ ≠ 0) :
    ¬ (R₁ / R₂).HasPoleAt z :=
  div_eq_mul_inv R₁ R₂ ▸ not_hasPoleAt_mul h₁ (not_hasPoleAt_inv h₂ hz₂)

/-- Pole-free division rule for `evalAt`. -/
theorem evalAt_div {R₁ R₂ : RatFunc K} {z : K}
    (h₁ : ¬ R₁.HasPoleAt z) (h₂ : ¬ R₂.HasPoleAt z) (hz₂ : evalAt z R₂ ≠ 0) :
    evalAt z (R₁ / R₂) = evalAt z R₁ / evalAt z R₂ := by
  rw [div_eq_mul_inv,
    evalAt_mul (mt (hasPoleAt_iff R₁ z).mpr h₁)
      (mt (hasPoleAt_iff R₂⁻¹ z).mpr (not_hasPoleAt_inv h₂ hz₂)),
    evalAt_inv h₂ hz₂, div_eq_mul_inv]

/-- When `q.eval z ≠ 0`, `p / q` in `RatFunc K` evaluates at `z` to `p.eval z / q.eval z`. -/
theorem evalAt_div_algebraMap {p q : K[X]} {z : K} (hq : q.eval z ≠ 0) :
    evalAt z (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      p.eval z / q.eval z :=
  evalAt_div_of_eval_ne_zero p hq

/-- Combined pole-freeness and evaluation formula for `p / q` when `q.eval z ≠ 0`. -/
theorem not_hasPoleAt_and_evalAt_div_algebraMap {p q : K[X]} {z : K} (hq : q.eval z ≠ 0) :
    ¬ (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).HasPoleAt z ∧
      evalAt z (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
        p.eval z / q.eval z :=
  ⟨not_hasPoleAt_div_algebraMap hq, evalAt_div_algebraMap hq⟩

/-- `TauCeti.RatFunc.mapRingEquiv σ` maps the normalized numerator by `Polynomial.map σ`. -/
theorem num_mapRingEquiv (σ : K ≃+* L) (R : RatFunc K) :
    (TauCeti.RatFunc.mapRingEquiv σ R).num = R.num.map (σ : K →+* L) := by
  rw [congrFun (TauCeti.RatFunc.coe_mapRingEquiv σ) R, num_mapRingHom]

/-- `TauCeti.RatFunc.mapRingEquiv σ` maps the normalized monic denominator by `Polynomial.map σ`.
-/
theorem denom_mapRingEquiv (σ : K ≃+* L) (R : RatFunc K) :
    (TauCeti.RatFunc.mapRingEquiv σ R).denom = R.denom.map (σ : K →+* L) := by
  rw [congrFun (TauCeti.RatFunc.coe_mapRingEquiv σ) R, denom_mapRingHom]

/-- `TauCeti.RatFunc.mapRingEquiv σ R` has a pole at `σ z` if and only if `R` has a pole at `z`. -/
theorem hasPoleAt_mapRingEquiv_iff (σ : K ≃+* L) (R : RatFunc K) (z : K) :
    (TauCeti.RatFunc.mapRingEquiv σ R).HasPoleAt (σ z) ↔ R.HasPoleAt z := by
  rw [hasPoleAt_iff, hasPoleAt_iff, denom_mapRingEquiv, eval_map_ringEquiv,
    map_eq_zero_iff σ σ.injective]

/-- Compatibility of `evalAt` with `TauCeti.RatFunc.mapRingEquiv σ`. -/
theorem evalAt_mapRingEquiv (σ : K ≃+* L) (R : RatFunc K) (z : K) :
    evalAt (σ z) (TauCeti.RatFunc.mapRingEquiv σ R) = σ (evalAt z R) := by
  rw [evalAt_def, evalAt_def, num_mapRingEquiv, denom_mapRingEquiv, eval_map_ringEquiv,
    eval_map_ringEquiv, map_div₀]

end PolesAndEval

/-! ### 2. Exact degree `[n₁ / n₂]` and simple-pole partial fractions -/

section ExactDegreeAndSimplePoles

variable {K : Type*} [Field K]

private lemma degree_lt_of_mul_eq {p q r s : K[X]} (hq : q ≠ 0) (hs : s ≠ 0)
    (heq : p * q = r * s) (hlt : r.degree < q.degree) : p.degree < s.degree := by
  by_cases hp : p = 0
  · rw [hp, Polynomial.degree_zero]
    exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hs)
  · have hr : r ≠ 0 := fun h0 ↦ mul_ne_zero hp hq (by rw [heq, h0, zero_mul])
    have hnat := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_mul hp hq, Polynomial.natDegree_mul hr hs] at hnat
    rw [Polynomial.degree_eq_natDegree hr, Polynomial.degree_eq_natDegree hq] at hlt
    norm_cast at hlt
    rw [Polynomial.degree_eq_natDegree hp, Polynomial.degree_eq_natDegree hs]
    exact Nat.cast_lt.mpr (by omega)

private lemma degree_le_of_mul_eq {p q r s : K[X]} (hq : q ≠ 0) (hs : s ≠ 0)
    (heq : p * q = r * s) (hle : r.degree ≤ q.degree) : p.degree ≤ s.degree := by
  by_cases hp : p = 0
  · simp [hp]
  · have hr : r ≠ 0 := fun h0 ↦ mul_ne_zero hp hq (by rw [heq, h0, zero_mul])
    have hnat := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_mul hp hq, Polynomial.natDegree_mul hr hs] at hnat
    rw [Polynomial.degree_eq_natDegree hr, Polynomial.degree_eq_natDegree hq] at hle
    norm_cast at hle
    rw [Polynomial.degree_eq_natDegree hp, Polynomial.degree_eq_natDegree hs]
    exact Nat.cast_le.mpr (by omega)

/-- A rational function `R : RatFunc K` has exact degree `[n₁ / n₂]` when `R ≠ 0`,
`R.num.natDegree = n₁`, and `R.denom.natDegree = n₂`. -/
def HasExactDegree (R : RatFunc K) (n₁ n₂ : ℕ) : Prop :=
  R ≠ 0 ∧ R.num.natDegree = n₁ ∧ R.denom.natDegree = n₂

theorem hasExactDegree_def (R : RatFunc K) (n₁ n₂ : ℕ) :
    R.HasExactDegree n₁ n₂ = (R ≠ 0 ∧ R.num.natDegree = n₁ ∧ R.denom.natDegree = n₂) := rfl

@[simp, grind =]
theorem hasExactDegree_iff (R : RatFunc K) (n₁ n₂ : ℕ) :
    R.HasExactDegree n₁ n₂ ↔ R ≠ 0 ∧ R.num.natDegree = n₁ ∧ R.denom.natDegree = n₂ := Iff.rfl

/-- Any quotient `p / q` of coprime nonzero polynomials `p, q : K[X]` of degrees `n₁, n₂` has
exact degree `[n₁ / n₂]`. -/
theorem hasExactDegree_of_isCoprime {p q : K[X]} {n₁ n₂ : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : IsCoprime p q)
    (hp_deg : p.natDegree = n₁) (hq_deg : q.natDegree = n₂) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).HasExactDegree n₁ n₂ := by
  have hlci : q.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq)
  obtain ⟨hnum, hden⟩ := num_denom_div_of_isCoprime hpq hq
  exact ⟨div_ne_zero (algebraMap_ne_zero hp) (algebraMap_ne_zero hq),
    by rw [hnum, Polynomial.natDegree_C_mul hlci, hp_deg],
    by rw [hden, Polynomial.natDegree_C_mul hlci, hq_deg]⟩

/-- Simple-pole partial fraction sum `∑ j : Fin M, c_j / (X + λ_j)` in `RatFunc K`. -/
noncomputable def simplePoleSum {M : ℕ} (c lam : Fin M → K) : RatFunc K :=
  ∑ j : Fin M, C (c j) / (X + C (lam j))

theorem simplePoleSum_def {M : ℕ} (c lam : Fin M → K) :
    simplePoleSum c lam = ∑ j : Fin M, C (c j) / (X + C (lam j)) := rfl

private noncomputable def simplePoleDenPoly {M : ℕ} (lam : Fin M → K) : K[X] :=
  ∏ j : Fin M, (Polynomial.X + Polynomial.C (lam j))

private noncomputable def simplePoleNumPoly {M : ℕ} (c lam : Fin M → K) : K[X] :=
  ∑ j : Fin M, Polynomial.C (c j) *
    ∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (lam k))

private lemma monic_simplePoleDenPoly {M : ℕ} (lam : Fin M → K) :
    (simplePoleDenPoly lam).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C (lam j)

private lemma natDegree_simplePoleDenPoly {M : ℕ} (lam : Fin M → K) :
    (simplePoleDenPoly lam).natDegree = M := by
  rw [simplePoleDenPoly, Polynomial.natDegree_prod _ _ fun j _ ↦
    (Polynomial.monic_X_add_C (lam j)).ne_zero]; simp

private lemma degree_simplePoleDenPoly {M : ℕ} (lam : Fin M → K) :
    (simplePoleDenPoly lam).degree = M := by
  rw [Polynomial.degree_eq_natDegree (monic_simplePoleDenPoly lam).ne_zero,
    natDegree_simplePoleDenPoly]

private lemma degree_simplePoleNumPoly_lt {M : ℕ} (c lam : Fin M → K) :
    (simplePoleNumPoly c lam).degree < (M : WithBot ℕ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [simplePoleNumPoly]
  · refine (Polynomial.degree_sum_le _ _).trans_lt <|
      (Finset.sup_lt_iff (WithBot.bot_lt_coe M)).mpr fun j _ ↦ ?_
    have hprod_monic :
        (∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (lam k))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_add_C (lam k)
    have hprod_deg :
        (∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (lam k))).natDegree = M - 1 := by
      rw [Polynomial.natDegree_prod _ _ fun k _ ↦ (Polynomial.monic_X_add_C (lam k)).ne_zero]
      simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    by_cases hcj : c j = 0
    · simp [hcj]
    · rw [Polynomial.degree_eq_natDegree (mul_ne_zero (Polynomial.C_ne_zero.mpr hcj)
        hprod_monic.ne_zero), Polynomial.natDegree_C_mul hcj, hprod_deg]
      exact Nat.cast_lt.mpr (by omega)

private lemma simplePoleSum_eq_div {M : ℕ} (c lam : Fin M → K) :
    simplePoleSum c lam = algebraMap K[X] (RatFunc K) (simplePoleNumPoly c lam) /
      algebraMap K[X] (RatFunc K) (simplePoleDenPoly lam) := by
  rw [eq_div_iff (algebraMap_ne_zero (monic_simplePoleDenPoly lam).ne_zero),
    simplePoleSum_def, Finset.sum_mul, simplePoleNumPoly, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfac : simplePoleDenPoly lam = (Polynomial.X + Polynomial.C (lam j)) *
      ∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (lam k)) := by
    rw [simplePoleDenPoly, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hlin_alg : algebraMap K[X] (RatFunc K) (Polynomial.X + Polynomial.C (lam j)) =
      X + C (lam j) := by rw [map_add, algebraMap_X, algebraMap_C]
  rw [hfac, map_mul, hlin_alg, map_mul, algebraMap_C, ← mul_assoc, div_mul_cancel₀ _
    (hlin_alg ▸ algebraMap_ne_zero (Polynomial.monic_X_add_C (lam j)).ne_zero)]

/-- The reduced denominator of `simplePoleSum c lam` has degree at most `M`. -/
theorem natDegree_denom_simplePoleSum_le {M : ℕ} (c lam : Fin M → K) :
    (simplePoleSum c lam).denom.natDegree ≤ M :=
  (Polynomial.natDegree_le_of_dvd
    ((denom_dvd (monic_simplePoleDenPoly lam).ne_zero).mpr
      ⟨simplePoleNumPoly c lam, simplePoleSum_eq_div c lam⟩)
    (monic_simplePoleDenPoly lam).ne_zero).trans_eq (natDegree_simplePoleDenPoly lam)

/-- Every `simplePoleSum c lam` is strictly proper (`num.degree < denom.degree`). -/
theorem degree_num_lt_degree_denom_simplePoleSum {M : ℕ} (c lam : Fin M → K) :
    (simplePoleSum c lam).num.degree < (simplePoleSum c lam).denom.degree :=
  degree_lt_of_mul_eq (monic_simplePoleDenPoly lam).ne_zero (simplePoleSum c lam).denom_ne_zero
    ((num_mul_eq_mul_denom_iff (x := simplePoleSum c lam) (p := simplePoleNumPoly c lam)
      (monic_simplePoleDenPoly lam).ne_zero).mpr (simplePoleSum_eq_div c lam))
    ((degree_simplePoleNumPoly_lt c lam).trans_eq (degree_simplePoleDenPoly lam).symm)

private lemma single_pole_eq_div_algebraMap (c₀ lam₀ : K) :
    (C c₀ / (X + C lam₀) : RatFunc K) =
      algebraMap K[X] (RatFunc K) (Polynomial.C c₀) /
        algebraMap K[X] (RatFunc K) (Polynomial.X + Polynomial.C lam₀) := by
  rw [algebraMap_C, map_add, algebraMap_X, algebraMap_C]

/-- When `z + lam j ≠ 0` for all `j`, `simplePoleSum c lam` has no pole at `z`. -/
theorem not_hasPoleAt_simplePoleSum {M : ℕ} (c lam : Fin M → K) {z : K}
    (hz : ∀ j : Fin M, z + lam j ≠ 0) : ¬ (simplePoleSum c lam).HasPoleAt z :=
  simplePoleSum_def c lam ▸ not_hasPoleAt_sum Finset.univ _ z fun j _ ↦
    single_pole_eq_div_algebraMap (c j) (lam j) ▸
      not_hasPoleAt_div_algebraMap (by simpa using hz j)

/-- Pole-free evaluation formula for `simplePoleSum c lam`. -/
theorem evalAt_simplePoleSum {M : ℕ} (c lam : Fin M → K) {z : K}
    (hz : ∀ j : Fin M, z + lam j ≠ 0) :
    evalAt z (simplePoleSum c lam) = ∑ j : Fin M, c j / (z + lam j) := by
  rw [simplePoleSum_def, evalAt_sum Finset.univ _ z fun j _ ↦
    single_pole_eq_div_algebraMap (c j) (lam j) ▸
      not_hasPoleAt_div_algebraMap (by simpa using hz j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [single_pole_eq_div_algebraMap, evalAt_div_algebraMap (by simpa using hz j)]; simp

private lemma eval_derivative_simplePoleDenPoly {M : ℕ} (lam : Fin M → K) (j : Fin M) :
    (simplePoleDenPoly lam).derivative.eval (-lam j) =
      ∏ k ∈ Finset.univ.erase j, (-lam j + lam k) := by
  classical
  rw [simplePoleDenPoly, Polynomial.derivative_prod_finset, ← Polynomial.coe_evalRingHom, map_sum]
  simp_rw [Polynomial.coe_evalRingHom]
  rw [Finset.sum_eq_single j]
  · simp [Polynomial.eval_prod]
  · intro i _ hij
    rw [Polynomial.eval_mul, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) (by simp), zero_mul]
  · exact fun hmem ↦ absurd (Finset.mem_univ j) hmem

private lemma eval_simplePoleNumPoly_neg {M : ℕ} (c lam : Fin M → K) (j : Fin M) :
    (simplePoleNumPoly c lam).eval (-lam j) =
      c j * (simplePoleDenPoly lam).derivative.eval (-lam j) := by
  classical
  rw [simplePoleNumPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp_rw [Polynomial.coe_evalRingHom]
  rw [eval_derivative_simplePoleDenPoly, Finset.sum_eq_single j]
  · simp [Polynomial.eval_prod]
  · intro i _ hij
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) (by simp), mul_zero]
  · exact fun hmem ↦ absurd (Finset.mem_univ j) hmem

private lemma eval_derivative_simplePoleDenPoly_ne_zero {M : ℕ} {lam : Fin M → K}
    (hlam : Function.Injective lam) (j : Fin M) :
    (simplePoleDenPoly lam).derivative.eval (-lam j) ≠ 0 := by
  classical
  rw [eval_derivative_simplePoleDenPoly, Finset.prod_ne_zero_iff]
  intro k hk hsum
  exact (Finset.mem_erase.mp hk).1 (hlam (by linear_combination hsum))

/-- If `lam` is injective and `R.denom = ∏ j, (X + C (lam j))`, then `R.denom.derivative` does not
vanish at any pole `-lam j`. -/
theorem eval_derivative_denom_ne_zero_of_denom_eq_prod {M : ℕ} {lam : Fin M → K} {R : RatFunc K}
    (hlam : Function.Injective lam)
    (hdenom : R.denom = ∏ j : Fin M, (Polynomial.X + Polynomial.C (lam j))) (j : Fin M) :
    R.denom.derivative.eval (-lam j) ≠ 0 :=
  hdenom ▸ eval_derivative_simplePoleDenPoly_ne_zero hlam j

/-- Uniqueness of the residue vector `c` in `simplePoleSum c lam` when `lam` is injective. -/
theorem eq_of_simplePoleSum_eq {M : ℕ} {c₁ c₂ lam : Fin M → K}
    (hlam : Function.Injective lam) (heq : simplePoleSum c₁ lam = simplePoleSum c₂ lam) :
    c₁ = c₂ := by
  have hQ0 : algebraMap K[X] (RatFunc K) (simplePoleDenPoly lam) ≠ 0 :=
    algebraMap_ne_zero (monic_simplePoleDenPoly lam).ne_zero
  rw [simplePoleSum_eq_div, simplePoleSum_eq_div, div_left_inj₀ hQ0] at heq
  have hpoly : simplePoleNumPoly c₁ lam = simplePoleNumPoly c₂ lam := algebraMap_injective K heq
  funext j
  have heval := congrArg (Polynomial.eval (-lam j)) hpoly
  rw [eval_simplePoleNumPoly_neg, eval_simplePoleNumPoly_neg] at heval
  exact mul_right_cancel₀ (eval_derivative_simplePoleDenPoly_ne_zero hlam j) heval

private lemma eq_zero_of_degree_lt_of_eval_eq_zero {p : ℕ} {D : K[X]} {z : Fin p → K}
    (hz : Function.Injective z) (hdeg : D.degree < (p : WithBot ℕ))
    (heval : ∀ j : Fin p, D.eval (z j) = 0) : D = 0 := by
  classical
  by_contra hD
  rw [Polynomial.degree_eq_natDegree hD] at hdeg; norm_cast at hdeg
  have hsub : Finset.univ.image z ⊆ D.roots.toFinset := fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨j, -, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD).mpr (heval j))
  have hcard : p ≤ D.natDegree := by
    calc
      p = (Finset.univ.image z).card := by rw [Finset.card_image_of_injective _ hz, Finset.card_fin]
      _ ≤ D.roots.card := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le D.roots)
      _ ≤ D.natDegree := Polynomial.card_roots' D
  omega

/-- **Residue recovery for simple-pole rational functions**: if `lam` is injective,
`R.denom = ∏ j : Fin M, (X + C (lam j))`, and `R.num.degree < R.denom.degree`, then
`R = simplePoleSum (fun j ↦ R.num.eval (-lam j) / R.denom.derivative.eval (-lam j)) lam`. -/
theorem eq_simplePoleSum_of_denom_eq_prod {M : ℕ} {lam : Fin M → K} {R : RatFunc K}
    (hlam : Function.Injective lam)
    (hdenom : R.denom = ∏ j : Fin M, (Polynomial.X + Polynomial.C (lam j)))
    (hdeg : R.num.degree < R.denom.degree) :
    R = simplePoleSum (fun j ↦ R.num.eval (-lam j) / R.denom.derivative.eval (-lam j)) lam := by
  let c : Fin M → K := fun j ↦ R.num.eval (-lam j) / R.denom.derivative.eval (-lam j)
  have hden_eq : R.denom = simplePoleDenPoly lam := hdenom
  have hnum_lt : R.num.degree < (M : WithBot ℕ) := by
    rwa [hden_eq, degree_simplePoleDenPoly] at hdeg
  have hD_deg : (R.num - simplePoleNumPoly c lam).degree < (M : WithBot ℕ) :=
    (Polynomial.degree_sub_le _ _).trans_lt (max_lt hnum_lt (degree_simplePoleNumPoly_lt c lam))
  have hD_zero : R.num - simplePoleNumPoly c lam = 0 :=
    eq_zero_of_degree_lt_of_eval_eq_zero (fun _ _ hij ↦ hlam (neg_inj.mp hij)) hD_deg fun j ↦ by
      rw [Polynomial.eval_sub, eval_simplePoleNumPoly_neg, ← hden_eq]; dsimp [c]
      rw [div_mul_cancel₀ _ (eval_derivative_denom_ne_zero_of_denom_eq_prod hlam hdenom j),
        sub_self]
  calc
    R = algebraMap K[X] (RatFunc K) R.num / algebraMap K[X] (RatFunc K) R.denom :=
      (num_div_denom R).symm
    _ = algebraMap K[X] (RatFunc K) (simplePoleNumPoly c lam) /
          algebraMap K[X] (RatFunc K) (simplePoleDenPoly lam) := by
      rw [sub_eq_zero.mp hD_zero, hden_eq]
    _ = simplePoleSum c lam := (simplePoleSum_eq_div c lam).symm

/-- Existence and uniqueness of the partial-fraction residue vector `c` when `lam` is injective,
`R.denom = ∏ j : Fin M, (X + C (lam j))`, and `R.num.degree < R.denom.degree`. -/
theorem existsUnique_simplePoleSum_of_denom_eq_prod {M : ℕ} {lam : Fin M → K} {R : RatFunc K}
    (hlam : Function.Injective lam)
    (hdenom : R.denom = ∏ j : Fin M, (Polynomial.X + Polynomial.C (lam j)))
    (hdeg : R.num.degree < R.denom.degree) : ∃! c : Fin M → K, R = simplePoleSum c lam :=
  ⟨fun j ↦ R.num.eval (-lam j) / R.denom.derivative.eval (-lam j),
    eq_simplePoleSum_of_denom_eq_prod hlam hdenom hdeg, fun _ hc ↦
      eq_of_simplePoleSum_eq hlam
        (hc.symm.trans (eq_simplePoleSum_of_denom_eq_prod hlam hdenom hdeg))⟩

end ExactDegreeAndSimplePoles

/-! ### 3. Reciprocal polynomials, formal expansion at `∞`, and the complex big-`O` bridge -/

section InftySeries

variable {K L : Type*} [Field K] [Field L]

private lemma coeff_sum_range_monomial {R : Type*} [Semiring R] (d : ℕ) (f : ℕ → R) (k : ℕ) :
    (∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (f i)).coeff k =
      if k ≤ d then f k else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
  by_cases hk : k ≤ d
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · exact fun i _ hik ↦ ite_eq_right hik.symm
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right ?_
    have hid : i < d + 1 := Finset.mem_range.mp hi
    omega

/-- The degree-`d` reciprocal polynomial `∑ i ∈ range (d + 1), P.coeff (d - i) X^i` of `P : K[X]`.
When `P.degree ≤ d`, this reverses the coefficients of `P`; coefficients of degree `> d` are
truncated. -/
noncomputable def revPoly (d : ℕ) (P : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (P.coeff (d - i))

theorem revPoly_def (d : ℕ) (P : K[X]) :
    revPoly d P = ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (P.coeff (d - i)) := rfl

@[simp, grind =]
theorem coeff_revPoly (d : ℕ) (P : K[X]) (k : ℕ) :
    (revPoly d P).coeff k = if k ≤ d then P.coeff (d - k) else 0 :=
  coeff_sum_range_monomial d (fun i ↦ P.coeff (d - i)) k

/-- `revPoly d P` has `natDegree ≤ d`. -/
theorem natDegree_revPoly_le (d : ℕ) (P : K[X]) : (revPoly d P).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_revPoly, ite_eq_right (by omega)]

/-- For monic `Q`, `(revPoly Q.natDegree Q).eval 0 = 1`. -/
theorem eval_zero_revPoly_of_monic {Q : K[X]} (hQ : Q.Monic) :
    (revPoly Q.natDegree Q).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_revPoly, ite_eq_left (Nat.zero_le _),
    Nat.sub_zero, ← Polynomial.leadingCoeff, hQ.leadingCoeff]

private lemma natDegree_lt_succ_of_degree_le {d : ℕ} {P : K[X]} (hP : P.degree ≤ (d : WithBot ℕ)) :
    P.natDegree < d + 1 := by
  by_cases hP0 : P = 0
  · simp [hP0]
  · rw [Polynomial.degree_eq_natDegree hP0] at hP; norm_cast at hP; omega

/-- Evaluating `revPoly d P` at `z⁻¹` equals `(z ^ d)⁻¹ * P.eval z` when `z ≠ 0` and
`P.degree ≤ d`. -/
theorem eval_revPoly_inv {d : ℕ} {P : K[X]} {z : K} (hz : z ≠ 0) (hP : P.degree ≤ d) :
    (revPoly d P).eval z⁻¹ = (z ^ d)⁻¹ * P.eval z := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_revPoly_le d P)),
    Polynomial.eval_eq_sum_range' (natDegree_lt_succ_of_degree_le hP)]
  have hsum : ∑ i ∈ Finset.range (d + 1), (revPoly d P).coeff i * (z⁻¹) ^ i =
      ∑ i ∈ Finset.range (d + 1), P.coeff (d - i) * (z⁻¹) ^ i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [coeff_revPoly, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [hsum, ← Finset.sum_range_reflect (fun i ↦ P.coeff (d - i) * (z⁻¹) ^ i) (d + 1),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : (z⁻¹) ^ (d - j) = (z ^ d)⁻¹ * z ^ j := by
    rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero d hz)]
    have hsplit : z ^ d = z ^ j * z ^ (d - j) := by rw [← pow_add, Nat.add_sub_of_le hjd]
    rw [hsplit, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
  rw [show d + 1 - 1 - j = d - j by omega, show d - (d - j) = j by omega, hpow]; ring

/-- Involution property of `revPoly d` on polynomials of degree at most `d`. -/
theorem revPoly_revPoly {d : ℕ} {P : K[X]} (hP : P.degree ≤ d) : revPoly d (revPoly d P) = P := by
  ext k; by_cases hk : k ≤ d
  · rw [coeff_revPoly, ite_eq_left hk, coeff_revPoly, ite_eq_left (by omega)]; congr 1; omega
  · exact (coeff_revPoly d _ k).trans <| (ite_eq_right hk).trans
      (Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hP (Nat.cast_lt.mpr (by omega)))).symm

/-- `revPoly d 0 = 0`. -/
@[simp] theorem revPoly_zero (d : ℕ) : revPoly d (0 : K[X]) = 0 := by ext k; simp [coeff_revPoly]

/-- Linearity of `revPoly d` under addition. -/
theorem revPoly_add (d : ℕ) (P Q : K[X]) : revPoly d (P + Q) = revPoly d P + revPoly d Q := by
  ext k; by_cases hk : k ≤ d <;> simp [coeff_revPoly, hk]

/-- Linearity of `revPoly d` under subtraction. -/
theorem revPoly_sub (d : ℕ) (P Q : K[X]) : revPoly d (P - Q) = revPoly d P - revPoly d Q := by
  ext k; by_cases hk : k ≤ d <;> simp [coeff_revPoly, hk]

private lemma revPoly_sum {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → K[X]) :
    revPoly d (∑ i ∈ s, f i) = ∑ i ∈ s, revPoly d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, revPoly_add, ih, Finset.sum_insert ha]

private lemma revPoly_monomial {d r : ℕ} (hr : r ≤ d) (a : K) :
    revPoly d (Polynomial.monomial r a) = Polynomial.monomial (d - r) a := by
  ext k; rw [coeff_revPoly, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
  by_cases hk : k ≤ d
  · rw [ite_eq_left hk]; by_cases hkr : k = d - r
    · rw [ite_eq_left (by omega), ite_eq_left hkr]
    · rw [ite_eq_right (by omega), ite_eq_right hkr]
  · rw [ite_eq_right hk, ite_eq_right (by omega)]

/-- Multiplicativity of `revPoly`: if `P.degree ≤ d₁` and `Q.degree ≤ d₂`, then
`revPoly (d₁ + d₂) (P * Q) = revPoly d₁ P * revPoly d₂ Q`. -/
theorem revPoly_mul {d₁ d₂ : ℕ} {P Q : K[X]} (hP : P.degree ≤ d₁) (hQ : Q.degree ≤ d₂) :
    revPoly (d₁ + d₂) (P * Q) = revPoly d₁ P * revPoly d₂ Q := by
  have hP_nat := natDegree_lt_succ_of_degree_le hP; have hQ_nat := natDegree_lt_succ_of_degree_le hQ
  conv_lhs => rw [Polynomial.as_sum_range' P (d₁ + 1) hP_nat,
    Polynomial.as_sum_range' Q (d₂ + 1) hQ_nat]
  conv_rhs => rw [Polynomial.as_sum_range' P (d₁ + 1) hP_nat,
    Polynomial.as_sum_range' Q (d₂ + 1) hQ_nat]
  rw [Finset.sum_mul_sum, revPoly_sum, revPoly_sum, revPoly_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [revPoly_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hrd : r ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsd : s ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [Polynomial.monomial_mul_monomial, revPoly_monomial (by omega), revPoly_monomial hrd,
    revPoly_monomial hsd, Polynomial.monomial_mul_monomial,
    show d₁ + d₂ - (r + s) = d₁ - r + (d₂ - s) by omega]

/-- Compatibility of `revPoly d` with `Polynomial.map`. -/
theorem map_revPoly (f : K →+* L) (d : ℕ) (P : K[X]) :
    (revPoly d P).map f = revPoly d (P.map f) := by
  ext k; by_cases hk : k ≤ d <;> simp [coeff_revPoly, hk]

/-- Formal `X⁻¹`-power-series expansion of `R : RatFunc K` at `∞`, defined via reciprocal
polynomials of degree `R.denom.natDegree`. In the proper regime `R.num.degree ≤ R.denom.degree`,
this is the exact expansion at `∞`; outside that regime, numerator coefficients of degree
`> R.denom.natDegree` are truncated by `revPoly`. -/
noncomputable def inftySeries (R : RatFunc K) : K⟦X⟧ :=
  (revPoly R.denom.natDegree R.num : K⟦X⟧) *
    PowerSeries.invOfUnit (revPoly R.denom.natDegree R.denom : K⟦X⟧) 1

theorem inftySeries_def (R : RatFunc K) : R.inftySeries =
    (revPoly R.denom.natDegree R.num : K⟦X⟧) *
      PowerSeries.invOfUnit (revPoly R.denom.natDegree R.denom : K⟦X⟧) 1 := rfl

private lemma constantCoeff_revPoly_denom (R : RatFunc K) :
    PowerSeries.constantCoeff ((revPoly R.denom.natDegree R.denom : K[X]) : K⟦X⟧) = (1 : Kˣ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    Polynomial.coeff_zero_eq_eval_zero, eval_zero_revPoly_of_monic R.monic_denom, Units.val_one]

/-- Multiplication law for `inftySeries`:
`(revPoly R.denom.natDegree R.denom : K⟦X⟧) * R.inftySeries` equals
`(revPoly R.denom.natDegree R.num : K⟦X⟧)`. -/
theorem coe_revPoly_denom_mul_inftySeries (R : RatFunc K) :
    ((revPoly R.denom.natDegree R.denom : K[X]) : K⟦X⟧) * R.inftySeries =
      (revPoly R.denom.natDegree R.num : K⟦X⟧) := by
  rw [inftySeries_def, mul_left_comm,
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_revPoly_denom R), mul_one]

/-- Generalized multiplication law for `inftySeries` across any proper fraction representation
`R = p / q` with `p.degree ≤ d` and `q.degree ≤ d`. -/
theorem coe_revPoly_mul_inftySeries_of_eq_div {R : RatFunc K} {p q : K[X]} {d : ℕ}
    (hq : q ≠ 0) (hR : R = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)
    (hproper : R.num.degree ≤ R.denom.degree) (hp : p.degree ≤ d) (hqd : q.degree ≤ d) :
    ((revPoly d q : K[X]) : K⟦X⟧) * R.inftySeries = (revPoly d p : K⟦X⟧) := by
  set d₀ := R.denom.natDegree
  have hden_deg : R.denom.degree = (d₀ : WithBot ℕ) :=
    Polynomial.degree_eq_natDegree R.denom_ne_zero
  have hrev_eq : revPoly d₀ R.num * revPoly d q = revPoly d p * revPoly d₀ R.denom := by
    rw [← revPoly_mul (hden_deg ▸ hproper) hqd, (num_mul_eq_mul_denom_iff (x := R) (p := p) hq).mpr
      hR, add_comm, revPoly_mul hp hden_deg.le]
  have hcoe := congrArg (fun S : K[X] ↦ (S : K⟦X⟧)) hrev_eq
  simp only [Polynomial.coe_mul] at hcoe
  rw [inftySeries_def, ← mul_assoc, mul_comm ((revPoly d q : K[X]) : K⟦X⟧), hcoe, mul_assoc,
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_revPoly_denom R), mul_one]

/-- When `R` is proper (`R.num.degree ≤ R.denom.degree`), `(R.inftySeries).coeff 0 = 0` holds if
and only if `R` is strictly proper (`R.num.degree < R.denom.degree`). -/
theorem coeff_zero_inftySeries_eq_zero_iff {R : RatFunc K}
    (hdeg : R.num.degree ≤ R.denom.degree) :
    (R.inftySeries).coeff 0 = 0 ↔ R.num.degree < R.denom.degree := by
  set d := R.denom.natDegree
  have hden_deg : R.denom.degree = (d : WithBot ℕ) :=
    Polynomial.degree_eq_natDegree R.denom_ne_zero
  have h0 := congrArg (PowerSeries.coeff 0) (coe_revPoly_denom_mul_inftySeries R)
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero,
    eval_zero_revPoly_of_monic R.monic_denom, one_mul, coeff_revPoly,
    ite_eq_left (Nat.zero_le d), Nat.sub_zero] at h0
  rw [h0, hden_deg]
  by_cases hnum : R.num = 0
  · simp [hnum]
  · rw [hden_deg] at hdeg; rw [Polynomial.degree_eq_natDegree hnum] at hdeg ⊢
    norm_cast at hdeg ⊢
    refine ⟨fun hc0 ↦ ?_, Polynomial.coeff_eq_zero_of_natDegree_lt⟩
    by_contra hnot_lt
    have heq : R.num.natDegree = R.denom.natDegree := by omega
    exact (Polynomial.leadingCoeff_ne_zero.mpr hnum)
      (by rw [Polynomial.leadingCoeff, heq]; exact hc0)

/-- Leading asymptotic coefficient: when `R.num.degree < R.denom.degree`,
`(R.inftySeries).coeff 1` equals `0` if `R.denom.natDegree = 0` and
`R.num.coeff (R.denom.natDegree - 1)` otherwise. -/
theorem coeff_one_inftySeries_of_degree_lt {R : RatFunc K} (hlt : R.num.degree < R.denom.degree) :
    (R.inftySeries).coeff 1 =
      if R.denom.natDegree = 0 then 0 else R.num.coeff (R.denom.natDegree - 1) := by
  have hc0 := (coeff_zero_inftySeries_eq_zero_iff hlt.le).mpr hlt
  have h1 := congrArg (PowerSeries.coeff 1) (coe_revPoly_denom_mul_inftySeries R)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [Nat.sub_zero, Nat.sub_self, Polynomial.coeff_coe,
    Polynomial.coeff_zero_eq_eval_zero, eval_zero_revPoly_of_monic R.monic_denom, one_mul, hc0,
    mul_zero, add_zero, coeff_revPoly] at h1
  rw [h1]; by_cases hd : R.denom.natDegree = 0
  · simp [hd]
  · rw [ite_eq_right hd, ite_eq_left (by omega)]

private lemma degree_num_add_le_degree_denom_add {R₁ R₂ : RatFunc K}
    (h₁ : R₁.num.degree ≤ R₁.denom.degree) (h₂ : R₂.num.degree ≤ R₂.denom.degree) :
    (R₁ + R₂).num.degree ≤ (R₁ + R₂).denom.degree :=
  degree_le_of_mul_eq (mul_ne_zero R₁.denom_ne_zero R₂.denom_ne_zero) (R₁ + R₂).denom_ne_zero
    (num_denom_add R₁ R₂) <| (Polynomial.degree_add_le _ _).trans <| max_le
      (by rw [Polynomial.degree_mul, Polynomial.degree_mul]; exact add_le_add_left h₁ _)
      (by rw [Polynomial.degree_mul, Polynomial.degree_mul]; exact add_le_add_right h₂ _)

private lemma eq_of_mul_left_eq_of_constantCoeff_one {S : Type*} [CommRing S] {u f g : S⟦X⟧}
    (hu : PowerSeries.constantCoeff u = (1 : Sˣ)) (h : u * f = u * g) : f = g := by
  have hc := congrArg (PowerSeries.invOfUnit u 1 * ·) h
  rwa [← mul_assoc, ← mul_assoc, PowerSeries.invOfUnit_mul u 1 hu, one_mul, one_mul] at hc

private lemma inftySeries_add_of_proper {R₁ R₂ : RatFunc K}
    (h₁ : R₁.num.degree ≤ R₁.denom.degree) (h₂ : R₂.num.degree ≤ R₂.denom.degree) :
    (R₁ + R₂).inftySeries = R₁.inftySeries + R₂.inftySeries := by
  set d₁ := R₁.denom.natDegree; set d₂ := R₂.denom.natDegree
  let P : K[X] := R₁.num * R₂.denom + R₁.denom * R₂.num
  let Q : K[X] := R₁.denom * R₂.denom
  have hd₁ : R₁.denom.degree = (d₁ : WithBot ℕ) := Polynomial.degree_eq_natDegree R₁.denom_ne_zero
  have hd₂ : R₂.denom.degree = (d₂ : WithBot ℕ) := Polynomial.degree_eq_natDegree R₂.denom_ne_zero
  have hQd : Q.degree ≤ ((d₁ + d₂ : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_mul, hd₁, hd₂]; rfl
  have hPd : P.degree ≤ ((d₁ + d₂ : ℕ) : WithBot ℕ) := (Polynomial.degree_add_le _ _).trans <|
    max_le (by rw [Polynomial.degree_mul, hd₂]; exact (add_le_add_left (hd₁ ▸ h₁) _).trans_eq rfl)
      (by rw [Polynomial.degree_mul, hd₁]; exact (add_le_add_right (hd₂ ▸ h₂) _).trans_eq rfl)
  have hR_sum : R₁ + R₂ = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q := by
    conv_lhs => rw [← num_div_denom R₁, ← num_div_denom R₂]
    rw [div_add_div _ _ (algebraMap_ne_zero R₁.denom_ne_zero)
      (algebraMap_ne_zero R₂.denom_ne_zero), ← map_mul, ← map_mul, ← map_add, ← map_mul]
  have hmul_lhs := coe_revPoly_mul_inftySeries_of_eq_div
    (mul_ne_zero R₁.denom_ne_zero R₂.denom_ne_zero) hR_sum
    (degree_num_add_le_degree_denom_add h₁ h₂) hPd hQd
  have hrevQ : revPoly (d₁ + d₂) Q = revPoly d₁ R₁.denom * revPoly d₂ R₂.denom :=
    revPoly_mul hd₁.le hd₂.le
  have hconstQ : PowerSeries.constantCoeff ((revPoly (d₁ + d₂) Q : K[X]) : K⟦X⟧) = (1 : Kˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, hrevQ, Polynomial.eval_mul,
      eval_zero_revPoly_of_monic R₁.monic_denom, eval_zero_revPoly_of_monic R₂.monic_denom,
      mul_one, Units.val_one]
  have hmul_rhs : ((revPoly (d₁ + d₂) Q : K[X]) : K⟦X⟧) * (R₁.inftySeries + R₂.inftySeries) =
      (revPoly (d₁ + d₂) P : K⟦X⟧) := by
    rw [hrevQ, revPoly_add, revPoly_mul (hd₁ ▸ h₁) hd₂.le, revPoly_mul hd₁.le (hd₂ ▸ h₂),
      Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul]
    linear_combination
      ((revPoly d₂ R₂.denom : K[X]) : K⟦X⟧) * coe_revPoly_denom_mul_inftySeries R₁ +
      ((revPoly d₁ R₁.denom : K[X]) : K⟦X⟧) * coe_revPoly_denom_mul_inftySeries R₂
  exact eq_of_mul_left_eq_of_constantCoeff_one hconstQ (hmul_lhs.trans hmul_rhs.symm)

private lemma inftySeries_sum_of_proper {ι : Type*} (s : Finset ι) (f : ι → RatFunc K)
    (h : ∀ i ∈ s, (f i).num.degree ≤ (f i).denom.degree) :
    (∑ i ∈ s, f i).num.degree ≤ (∑ i ∈ s, f i).denom.degree ∧
      (∑ i ∈ s, f i).inftySeries = ∑ i ∈ s, (f i).inftySeries := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inftySeries_def]
  | @insert a s ha ih =>
    obtain ⟨hsum_deg, hsum_eq⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have ha_deg := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨degree_num_add_le_degree_denom_add ha_deg hsum_deg,
      (inftySeries_add_of_proper ha_deg hsum_deg).trans (by rw [hsum_eq])⟩

private lemma coeff_succ_inftySeries_single_pole (c₀ lam₀ : K) (j : ℕ) :
    ((C c₀ / (X + C lam₀) : RatFunc K).inftySeries).coeff (j + 1) = c₀ * (-lam₀) ^ j := by
  have hproper : (C c₀ / (X + C lam₀) : RatFunc K).num.degree ≤
      (C c₀ / (X + C lam₀) : RatFunc K).denom.degree := by
    have hR_sum : (C c₀ / (X + C lam₀) : RatFunc K) = simplePoleSum ![c₀] ![lam₀] := by
      simp [simplePoleSum_def]
    rw [hR_sum]; exact (degree_num_lt_degree_denom_simplePoleSum ![c₀] ![lam₀]).le
  have hmul_R := coe_revPoly_mul_inftySeries_of_eq_div (Polynomial.monic_X_add_C lam₀).ne_zero
    (single_pole_eq_div_algebraMap c₀ lam₀) hproper
    (Polynomial.degree_C_le.trans (Nat.cast_le.mpr (Nat.zero_le 1))) (by simp)
  let g : K⟦X⟧ := PowerSeries.mk fun n ↦ if n = 0 then 0 else c₀ * (-lam₀) ^ (n - 1)
  have hrevQ_ps : ((revPoly 1 (Polynomial.X + Polynomial.C lam₀) : K[X]) : K⟦X⟧) =
      1 + PowerSeries.C lam₀ * PowerSeries.X := by
    ext k; rcases k with _ | _ | k <;> simp [Polynomial.coeff_coe, coeff_revPoly]
  have hrevP : revPoly 1 (Polynomial.C c₀) = Polynomial.monomial 1 c₀ := by
    rw [← Polynomial.monomial_zero_left, revPoly_monomial (Nat.zero_le 1)]
  have hconstQ : PowerSeries.constantCoeff
      ((revPoly 1 (Polynomial.X + Polynomial.C lam₀) : K[X]) : K⟦X⟧) = (1 : Kˣ) := by
    rw [hrevQ_ps]; simp
  have hmul_g : ((revPoly 1 (Polynomial.X + Polynomial.C lam₀) : K[X]) : K⟦X⟧) * g =
      (revPoly 1 (Polynomial.C c₀) : K⟦X⟧) := by
    rw [hrevQ_ps, add_mul, one_mul, mul_assoc]; ext k
    rw [Polynomial.coeff_coe, hrevP, Polynomial.coeff_monomial_apply]
    rcases k with _ | _ | k
    · simp [g]
    · simp [g, PowerSeries.coeff_succ_X_mul]
    · rw [ite_eq_right (by omega), map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp only [g, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, reduceIte,
        Nat.add_sub_cancel]
      rw [pow_succ']; ring
  rw [eq_of_mul_left_eq_of_constantCoeff_one hconstQ (hmul_R.trans hmul_g.symm)]; simp [g]

/-- Exact asymptotic coefficients of `simplePoleSum c lam`: for all `j : ℕ`,
`((simplePoleSum c lam).inftySeries).coeff (j + 1) = ∑ k : Fin M, c k * (-lam k) ^ j`. -/
theorem coeff_succ_inftySeries_simplePoleSum {M : ℕ} (c lam : Fin M → K) (j : ℕ) :
    ((simplePoleSum c lam).inftySeries).coeff (j + 1) = ∑ k : Fin M, c k * (-lam k) ^ j := by
  have hsum := (inftySeries_sum_of_proper Finset.univ
    (fun k : Fin M ↦ C (c k) / (X + C (lam k))) fun k _ ↦ by
      have hk : C (c k) / (X + C (lam k)) = simplePoleSum ![c k] ![lam k] := by
        simp [simplePoleSum_def]
      exact hk ▸ (degree_num_lt_degree_denom_simplePoleSum _ _).le).2
  rw [simplePoleSum_def, hsum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ coeff_succ_inftySeries_single_pole (c k) (lam k) j

/-- Compatibility of `inftySeries` with `TauCeti.RatFunc.mapRingEquiv σ`. -/
theorem map_inftySeries (σ : K ≃+* L) (R : RatFunc K) :
    PowerSeries.map (σ : K →+* L) R.inftySeries =
      (TauCeti.RatFunc.mapRingEquiv σ R).inftySeries := by
  set R' := TauCeti.RatFunc.mapRingEquiv σ R
  have hd : R'.denom.natDegree = R.denom.natDegree := by
    rw [denom_mapRingEquiv, Polynomial.natDegree_map_eq_of_injective σ.injective]
  have hcoe_map : ∀ A : K[X],
      PowerSeries.map (σ : K →+* L) (A : K⟦X⟧) = ((A.map (σ : K →+* L) : L[X]) : L⟦X⟧) :=
    fun A ↦ PowerSeries.ext fun _ ↦ by simp
  have hmul_lhs : ((revPoly R'.denom.natDegree R'.denom : L[X]) : L⟦X⟧) *
      PowerSeries.map (σ : K →+* L) R.inftySeries =
      ((revPoly R'.denom.natDegree R'.num : L[X]) : L⟦X⟧) := by
    rw [hd, num_mapRingEquiv, denom_mapRingEquiv, ← map_revPoly, ← map_revPoly, ← hcoe_map,
      ← hcoe_map, ← map_mul, coe_revPoly_denom_mul_inftySeries]
  exact eq_of_mul_left_eq_of_constantCoeff_one (constantCoeff_revPoly_denom R')
    (hmul_lhs.trans (coe_revPoly_denom_mul_inftySeries R').symm)

end InftySeries

section ComplexAsymptotics

private lemma norm_le_norm_sub_add (a b : ℂ) : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
  calc
    ‖a‖ = ‖(a - b) + b‖ := by ring_nf
    _ ≤ ‖a - b‖ + ‖b‖ := norm_add_le _ _

private lemma sub_lt_norm_of_norm_sub_lt {a b : ℂ} {c : ℝ} (h : ‖a - b‖ < c) :
    ‖b‖ - c < ‖a‖ := by
  have htri := norm_le_norm_sub_add b a
  rw [norm_sub_rev] at htri
  linarith

private lemma poly_norm_eval_le_of_norm_le_one (P : ℂ[X]) :
    ∃ B > 0, ∀ w : ℂ, ‖w‖ ≤ 1 → ‖P.eval w‖ ≤ B := by
  refine ⟨(∑ i ∈ P.support, ‖P.coeff i‖) + 1, ?_, fun w hw ↦ ?_⟩
  · have hnn : 0 ≤ ∑ i ∈ P.support, ‖P.coeff i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  · rw [Polynomial.eval_eq_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans (by linarith))
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)

private lemma exists_norm_eval_inv_sub_lt (P : ℂ[X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 1, ∀ z : ℂ, r < ‖z‖ → ‖P.eval z⁻¹ - P.eval 0‖ < ε := by
  have hdvd : Polynomial.X ∣ (P - Polynomial.C (P.eval 0)) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero_eq_eval_zero, sub_self]
  rcases hdvd with ⟨P₁, hP₁⟩
  obtain ⟨B, hBpos, hB⟩ := poly_norm_eval_le_of_norm_le_one P₁
  refine ⟨max 2 (B / ε + 1), lt_of_lt_of_le one_lt_two (le_max_left _ _), fun z hz ↦ ?_⟩
  have hz2 : 2 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hz
  have hz_pos : 0 < ‖z‖ := by linarith
  have hwinv_le1 : ‖z⁻¹‖ ≤ 1 := norm_inv z ▸ inv_le_one_of_one_le₀ (by linarith)
  have hev := congrArg (Polynomial.eval z⁻¹) hP₁
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X] at hev
  have hle : ‖P.eval z⁻¹ - P.eval 0‖ ≤ B * ‖z⁻¹‖ := by
    rw [hev, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB z⁻¹ hwinv_le1) (norm_nonneg _)
  have hgt : B / ε < ‖z‖ := by
    have : B / ε + 1 ≤ max 2 (B / ε + 1) := le_max_right _ _
    linarith
  have hBε : B < ε * ‖z‖ := by
    rw [div_lt_iff₀ hε] at hgt
    linarith
  exact hle.trans_lt (norm_inv z ▸ (mul_inv_lt_iff₀ hz_pos).mpr hBε)

private lemma eventually_cocompact_of_norm_gt {P : ℂ → Prop} {r : ℝ}
    (hr : ∀ z : ℂ, r < ‖z‖ → P z) : ∀ᶠ z in Filter.cocompact ℂ, P z := by
  refine Filter.mem_of_superset
    (Metric.mem_cocompact_of_closedBall_compl_subset (0 : ℂ) ⟨r, Set.Subset.rfl⟩) fun z hz ↦ ?_
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
  exact hr z hz

private lemma exists_norm_gt_of_eventually_cocompact {P : ℂ → Prop}
    (hP : ∀ᶠ z in Filter.cocompact ℂ, P z) : ∃ r > 1, ∀ z : ℂ, r < ‖z‖ → P z := by
  rcases Metric.closedBall_compl_subset_of_mem_cocompact hP (0 : ℂ) with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun z hz ↦ hr₀ ?_⟩
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
  exact lt_of_le_of_lt (le_max_left r₀ 2) hz

private lemma eval_eq_pow_mul_eval_revPoly_inv {d : ℕ} {P : ℂ[X]} {z : ℂ}
    (hz : z ≠ 0) (hP : P.degree ≤ d) : P.eval z = z ^ d * (revPoly d P).eval z⁻¹ := by
  rw [eval_revPoly_inv hz hP, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hz), one_mul]

private lemma isBigO_evalAt_sub_of_proper (R : RatFunc ℂ) (N : ℕ) (γ : ℕ → ℂ)
    (hdeg : R.num.degree ≤ R.denom.degree)
    (hγ : ∀ k ≤ N, (R.inftySeries).coeff k = γ k) :
    (fun z : ℂ ↦ evalAt z R - ∑ k ∈ Finset.range (N + 1), γ k * (z ^ k)⁻¹) =O[Filter.cocompact ℂ]
      (fun z : ℂ ↦ (‖z‖ ^ (N + 1))⁻¹) := by
  set d := R.denom.natDegree
  have hQ_deg : R.denom.degree = (d : WithBot ℕ) := Polynomial.degree_eq_natDegree R.denom_ne_zero
  set Pstar := revPoly d R.num; set Qstar := revPoly d R.denom
  let T : ℂ[X] := ∑ k ∈ Finset.range (N + 1), Polynomial.monomial k (γ k)
  let E : ℂ[X] := Pstar - Qstar * T
  have hE_coeff : ∀ k < N + 1, E.coeff k = 0 := fun k hk ↦ by
    have hE_ps : (E : ℂ⟦X⟧) = (Qstar : ℂ⟦X⟧) * (R.inftySeries - (T : ℂ⟦X⟧)) := by
      rw [mul_sub, coe_revPoly_denom_mul_inftySeries, ← Polynomial.coe_mul, ← Polynomial.coe_sub]
    rw [← Polynomial.coeff_coe, hE_ps, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hij2 : ij.2 ≤ N := by omega
    rw [map_sub, Polynomial.coeff_coe T ij.2, coeff_sum_range_monomial N γ ij.2,
      ite_eq_left hij2, hγ ij.2 hij2, sub_self, mul_zero]
  rcases Polynomial.X_pow_dvd_iff.mpr hE_coeff with ⟨H, hEH⟩
  obtain ⟨B_H, _, hBH⟩ := poly_norm_eval_le_of_norm_le_one H
  obtain ⟨r_Q, hrQ_gt1, hrQ⟩ := exists_norm_eval_inv_sub_lt Qstar (by norm_num : (0 : ℝ) < 1 / 2)
  refine Asymptotics.IsBigO.of_bound (2 * B_H) (eventually_cocompact_of_norm_gt (r := r_Q) ?_)
  intro z hz
  have hz1 : 1 < ‖z‖ := hrQ_gt1.trans hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hQ_sub : ‖Qstar.eval z⁻¹ - 1‖ < 1 / 2 :=
    eval_zero_revPoly_of_monic R.monic_denom ▸ hrQ z hz
  have hQ_lb : (1 / 2 : ℝ) ≤ ‖Qstar.eval z⁻¹‖ := by
    have h1 := sub_lt_norm_of_norm_sub_lt hQ_sub; rw [norm_one] at h1; linarith
  have hQstar_ne : Qstar.eval z⁻¹ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hR_eq : evalAt z R = Pstar.eval z⁻¹ / Qstar.eval z⁻¹ := by
    rw [eval_revPoly_inv hz0 (hQ_deg ▸ hdeg), eval_revPoly_inv hz0 hQ_deg.le,
      mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero d hz0)), evalAt_def]
  have hT_eval : T.eval z⁻¹ = ∑ k ∈ Finset.range (N + 1), γ k * (z ^ k)⁻¹ := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [inv_pow]
  have hE_eval := congrArg (Polynomial.eval z⁻¹) hEH
  simp only [E, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X] at hE_eval
  have hdiff : evalAt z R - ∑ k ∈ Finset.range (N + 1), γ k * (z ^ k)⁻¹ =
      ((z⁻¹) ^ (N + 1) * H.eval z⁻¹) / Qstar.eval z⁻¹ := by
    rw [hR_eq, ← hT_eval, div_sub' hQstar_ne, hE_eval]
  rw [hdiff, norm_div, norm_mul, norm_pow, norm_inv, inv_pow,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) (N + 1))),
    div_le_iff₀ (by linarith)]
  have hH_le := hBH z⁻¹ (norm_inv z ▸ inv_le_one_of_one_le₀ hz1.le)
  have hpow_nn : 0 ≤ (‖z‖ ^ (N + 1))⁻¹ := inv_nonneg.mpr (pow_nonneg (norm_nonneg z) (N + 1))
  calc
    (‖z‖ ^ (N + 1))⁻¹ * ‖H.eval z⁻¹‖ ≤ (‖z‖ ^ (N + 1))⁻¹ * B_H :=
      mul_le_mul_of_nonneg_left hH_le hpow_nn
    _ = 2 * B_H * (‖z‖ ^ (N + 1))⁻¹ * (1 / 2) := by ring
    _ ≤ 2 * B_H * (‖z‖ ^ (N + 1))⁻¹ * ‖Qstar.eval z⁻¹‖ :=
      mul_le_mul_of_nonneg_left hQ_lb (by positivity)

private lemma degree_num_le_degree_denom_of_isBigO {R : RatFunc ℂ} {N : ℕ} {γ : ℕ → ℂ}
    (hO : (fun z : ℂ ↦ evalAt z R - ∑ k ∈ Finset.range (N + 1), γ k * (z ^ k)⁻¹) =O[
      Filter.cocompact ℂ] (fun z : ℂ ↦ (‖z‖ ^ (N + 1))⁻¹)) :
    R.num.degree ≤ R.denom.degree := by
  by_contra hnot
  have hlt : R.denom.degree < R.num.degree := not_le.mp hnot
  have hP0 : R.num ≠ 0 := fun h0 ↦ not_lt_bot (by rwa [h0, Polynomial.degree_zero] at hlt)
  set m := R.num.natDegree; set d := R.denom.natDegree
  have hdm : d + 1 ≤ m := by
    rw [Polynomial.degree_eq_natDegree R.denom_ne_zero,
      Polynomial.degree_eq_natDegree hP0] at hlt
    exact_mod_cast hlt
  obtain ⟨C, hC_ev⟩ := hO.bound
  obtain ⟨r₀, hr₀_gt1, hr₀⟩ := exists_norm_gt_of_eventually_cocompact hC_ev
  have hlc_pos : 0 < ‖R.num.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
  obtain ⟨r_P, _, hrP⟩ := exists_norm_eval_inv_sub_lt (revPoly m R.num) (half_pos hlc_pos)
  obtain ⟨r_Q, _, hrQ⟩ := exists_norm_eval_inv_sub_lt (revPoly d R.denom)
    (by norm_num : (0 : ℝ) < 1 / 2)
  let S_bound : ℝ := |C| + ∑ k ∈ Finset.range (N + 1), ‖γ k‖
  let K_big : ℝ := 4 * (S_bound + 1) / ‖R.num.leadingCoeff‖
  let R_big : ℝ := max (max r₀ r_P) (max r_Q K_big) + 1
  have hr0_lt : r₀ < R_big :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (lt_add_one _)
  have hrP_lt : r_P < R_big :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (lt_add_one _)
  have hrQ_lt : r_Q < R_big :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (lt_add_one _)
  have hK_lt : K_big < R_big :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (lt_add_one _)
  let z : ℂ := (R_big : ℂ)
  have hnorm_z : ‖z‖ = R_big := by
    have : 1 < R_big := hr₀_gt1.trans hr0_lt
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hz1 : 1 < ‖z‖ := hnorm_z ▸ hr₀_gt1.trans hr0_lt
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by positivity)
  have hO_z := hr₀ z (hnorm_z ▸ hr0_lt)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) (N + 1)))] at hO_z
  have hsum_le : ‖∑ k ∈ Finset.range (N + 1), γ k * (z ^ k)⁻¹‖ ≤
      ∑ k ∈ Finset.range (N + 1), ‖γ k‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_mul, norm_inv, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hz1.le)))
  have hR_ub : ‖evalAt z R‖ ≤ S_bound := by
    have htri := norm_le_norm_sub_add (evalAt z R) (∑ k ∈ Finset.range (N + 1), γ k * (z ^ k)⁻¹)
    have hC_le : C * (‖z‖ ^ (N + 1))⁻¹ ≤ |C| :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_of_le_one_right (abs_nonneg C) (inv_le_one_of_one_le₀ (one_le_pow₀ hz1.le)))
    linarith
  have hP_lb : ‖R.num.leadingCoeff‖ / 2 ≤ ‖(revPoly m R.num).eval z⁻¹‖ := by
    have hsub := hrP z (hnorm_z ▸ hrP_lt)
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_revPoly, ite_eq_left (Nat.zero_le m),
      Nat.sub_zero, ← Polynomial.leadingCoeff] at hsub
    linarith [sub_lt_norm_of_norm_sub_lt hsub]
  have hQ_sub : ‖(revPoly d R.denom).eval z⁻¹ - 1‖ < 1 / 2 :=
    eval_zero_revPoly_of_monic R.monic_denom ▸ hrQ z (hnorm_z ▸ hrQ_lt)
  have hQ_lb : (1 / 2 : ℝ) ≤ ‖(revPoly d R.denom).eval z⁻¹‖ := by
    have h1 := sub_lt_norm_of_norm_sub_lt hQ_sub; rw [norm_one] at h1; linarith
  have hQ_ub : ‖(revPoly d R.denom).eval z⁻¹‖ ≤ 2 := by
    have htri := norm_le_norm_sub_add ((revPoly d R.denom).eval z⁻¹) 1
    rw [norm_one] at htri; linarith
  have hP_eval_lb : (‖R.num.leadingCoeff‖ / 2) * ‖z‖ ^ m ≤ ‖R.num.eval z‖ := by
    rw [eval_eq_pow_mul_eval_revPoly_inv hz0 (Polynomial.degree_eq_natDegree hP0).le,
      norm_mul, norm_pow, mul_comm (‖z‖ ^ m)]
    exact mul_le_mul_of_nonneg_right hP_lb (pow_nonneg (norm_nonneg z) m)
  have hQ_eval_eq : ‖R.denom.eval z‖ = ‖z‖ ^ d * ‖(revPoly d R.denom).eval z⁻¹‖ := by
    rw [eval_eq_pow_mul_eval_revPoly_inv hz0 (Polynomial.degree_eq_natDegree R.denom_ne_zero).le,
      norm_mul, norm_pow]
  have hzd_pos : 0 < ‖z‖ ^ d := pow_pos (by positivity) d
  have hQ_eval_pos : 0 < ‖R.denom.eval z‖ := hQ_eval_eq ▸ mul_pos hzd_pos (by linarith)
  have hQ_eval_ub : ‖R.denom.eval z‖ ≤ 2 * ‖z‖ ^ d := by
    rw [hQ_eval_eq, mul_comm]; exact mul_le_mul_of_nonneg_right hQ_ub hzd_pos.le
  have hpow_step : ‖z‖ ^ d * ‖z‖ ≤ ‖z‖ ^ m :=
    (pow_succ ‖z‖ d).symm ▸ pow_le_pow_right₀ hz1.le hdm
  have hprod_ineq :
      (‖R.num.leadingCoeff‖ / 4 * ‖z‖) * (2 * ‖z‖ ^ d) ≤ S_bound * (2 * ‖z‖ ^ d) := by
    calc
      (‖R.num.leadingCoeff‖ / 4 * ‖z‖) * (2 * ‖z‖ ^ d)
        = (‖R.num.leadingCoeff‖ / 2) * (‖z‖ ^ d * ‖z‖) := by ring
      _ ≤ ‖R.num.eval z‖ := (mul_le_mul_of_nonneg_left hpow_step (by positivity)).trans hP_eval_lb
      _ = ‖evalAt z R‖ * ‖R.denom.eval z‖ := by
          rw [evalAt_def, norm_div, div_mul_cancel₀ _ hQ_eval_pos.ne']
      _ ≤ S_bound * (2 * ‖z‖ ^ d) :=
          mul_le_mul hR_ub hQ_eval_ub (norm_nonneg _) ((norm_nonneg _).trans hR_ub)
  have hlin : ‖R.num.leadingCoeff‖ / 4 * R_big ≤ S_bound :=
    hnorm_z ▸ le_of_mul_le_mul_right hprod_ineq (by positivity)
  have hgt : 4 * (S_bound + 1) < R_big * ‖R.num.leadingCoeff‖ := (div_lt_iff₀ hlc_pos).mp hK_lt
  linarith

/-- **Complex Analytic–Algebraic Asymptotic Equivalence at `∞`**: over `ℂ`,
`R(z) - ∑_{k=0}^N γ_k z^{-k} = O(‖z‖^{-(N+1)})` along `Filter.cocompact ℂ` holds if and only if
`R.num.degree ≤ R.denom.degree` and `(R.inftySeries).coeff k = γ k` for all `k ≤ N`. -/
theorem isBigO_evalAt_sub_sum_range_iff (R : RatFunc ℂ) (N : ℕ) (γ : ℕ → ℂ) :
    (fun z : ℂ ↦ evalAt z R - ∑ k ∈ Finset.range (N + 1), γ k * (z ^ k)⁻¹) =O[Filter.cocompact ℂ]
      (fun z : ℂ ↦ (‖z‖ ^ (N + 1))⁻¹) ↔
      R.num.degree ≤ R.denom.degree ∧ ∀ k ≤ N, (R.inftySeries).coeff k = γ k := by
  refine ⟨fun hO ↦ ?_, fun ⟨hdeg, hγ⟩ ↦ isBigO_evalAt_sub_of_proper R N γ hdeg hγ⟩
  have hdeg := degree_num_le_degree_denom_of_isBigO hO
  refine ⟨hdeg, ?_⟩
  have hO_diff := (isBigO_evalAt_sub_of_proper R N (fun k ↦ (R.inftySeries).coeff k) hdeg
    (fun _ _ ↦ rfl)).sub hO
  obtain ⟨C, hC_ev⟩ := hO_diff.bound
  obtain ⟨r₀, hr₀_gt1, hr₀⟩ := exists_norm_gt_of_eventually_cocompact hC_ev
  let D : ℂ[X] := ∑ k ∈ Finset.range (N + 1), Polynomial.monomial k (γ k - (R.inftySeries).coeff k)
  have hD_eval : ∀ z : ℂ, D.eval z⁻¹ =
      (evalAt z R - ∑ k ∈ Finset.range (N + 1), (R.inftySeries).coeff k * (z ^ k)⁻¹) -
        (evalAt z R - ∑ k ∈ Finset.range (N + 1), γ k * (z ^ k)⁻¹) := fun z ↦ by
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, ← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, inv_pow, sub_mul]
  have hD_coeff_zero : ∀ k ≤ N, D.coeff k = 0 := fun k ↦ by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hkN
      rcases Polynomial.X_pow_dvd_iff.mpr (fun j hj ↦ ih j hj (by omega)) with ⟨G, hDG⟩
      have hG0 : G.eval 0 = D.coeff k := by
        rw [hDG, ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_X_pow_mul G k 0,
          zero_add]
      by_contra hck
      have hG0_pos : 0 < ‖G.eval 0‖ := norm_pos_iff.mpr (hG0 ▸ hck)
      obtain ⟨r_G, _, hrG⟩ := exists_norm_eval_inv_sub_lt G (half_pos hG0_pos)
      let K_t : ℝ := 2 * (|C| + 1) / ‖G.eval 0‖
      let R_t : ℝ := max (max r₀ r_G) K_t + 1
      have hr0_lt : r₀ < R_t :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (lt_add_one _)
      have hrG_lt : r_G < R_t :=
        lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (lt_add_one _)
      have hKt_lt : K_t < R_t := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
      have hRt1 : 1 < R_t := hr₀_gt1.trans hr0_lt
      let z : ℂ := (R_t : ℂ)
      have hnorm_z : ‖z‖ = R_t := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hwinv_pos : 0 < ‖z⁻¹‖ := norm_inv z ▸ hnorm_z ▸ by positivity
      have hwinv_le1 : ‖z⁻¹‖ ≤ 1 := norm_inv z ▸ hnorm_z ▸ inv_le_one_of_one_le₀ hRt1.le
      have hD_ub : ‖D.eval z⁻¹‖ ≤ (|C| + 1) * ‖z⁻¹‖ ^ (N + 1) := by
        have h1 := hr₀ z (hnorm_z ▸ hr0_lt)
        rw [← hD_eval z,
          Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) (N + 1))),
          ← inv_pow, ← norm_inv] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right
          zero_le_one)) (by positivity))
      have hG_lb : ‖G.eval 0‖ / 2 ≤ ‖G.eval z⁻¹‖ :=
        (sub_lt_norm_of_norm_sub_lt (hrG z (hnorm_z ▸ hrG_lt))).le.trans_eq' (by ring)
      have hD_lb : ‖G.eval 0‖ / 2 * ‖z⁻¹‖ ^ k ≤ ‖D.eval z⁻¹‖ := by
        have hev := congrArg (Polynomial.eval z⁻¹) hDG
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hev
        rw [hev, norm_mul, norm_pow, mul_comm (‖z⁻¹‖ ^ k)]
        exact mul_le_mul_of_nonneg_right hG_lb (pow_nonneg hwinv_pos.le k)
      have hpow_le : ‖z⁻¹‖ ^ (N + 1) ≤ ‖z⁻¹‖ ^ k * ‖z⁻¹‖ :=
        (pow_succ ‖z⁻¹‖ k) ▸ pow_le_pow_of_le_one hwinv_pos.le hwinv_le1 (by omega)
      have hprod : (‖G.eval 0‖ / 2) * ‖z⁻¹‖ ^ k ≤ ((|C| + 1) * ‖z⁻¹‖) * ‖z⁻¹‖ ^ k :=
        (hD_lb.trans hD_ub).trans <| (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq
          (by ring)
      have hstep : ‖G.eval 0‖ / 2 ≤ (|C| + 1) * ‖z⁻¹‖ :=
        le_of_mul_le_mul_right hprod (pow_pos hwinv_pos k)
      have hgt : 2 * (|C| + 1) < R_t * ‖G.eval 0‖ := (div_lt_iff₀ hG0_pos).mp hKt_lt
      have hRt_pos : 0 < R_t := by positivity
      have hC_small : (|C| + 1) * ‖z⁻¹‖ < ‖G.eval 0‖ / 2 :=
        norm_inv z ▸ hnorm_z ▸ (mul_inv_lt_iff₀ hRt_pos).mpr (by linarith)
      linarith
  intro k hk
  have hcoeff0 := hD_coeff_zero k hk
  rw [coeff_sum_range_monomial N (fun i ↦ γ i - (R.inftySeries).coeff i) k,
    ite_eq_left hk, sub_eq_zero] at hcoeff0
  exact hcoeff0.symm

/-- Strictly proper shifted asymptotic equivalence over `ℂ` (`γ 0 = 0`, `γ (j + 1) = ξ j` with
`ξ : ℕ → ℂ`): `R(z) - ∑_{j < n_inf} ξ_j z^{-(j+1)} = O(‖z‖^{-(n_inf+1)})` holds iff
`R.num.degree < R.denom.degree` and `(R.inftySeries).coeff (j.val + 1) = ξ j` for all
`j : Fin n_inf`. -/
theorem isBigO_evalAt_sub_sum_range_succ_iff (R : RatFunc ℂ) (n_inf : ℕ) (ξ : ℕ → ℂ) :
    (fun z : ℂ ↦ evalAt z R - ∑ j ∈ Finset.range n_inf, ξ j * (z ^ (j + 1))⁻¹) =O[
      Filter.cocompact ℂ] (fun z : ℂ ↦ (‖z‖ ^ (n_inf + 1))⁻¹) ↔
      R.num.degree < R.denom.degree ∧
        ∀ j : Fin n_inf, (R.inftySeries).coeff (j.val + 1) = ξ j := by
  let γ : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | j + 1 => ξ j
  have hsum_eq : (fun z : ℂ ↦ evalAt z R - ∑ j ∈ Finset.range n_inf, ξ j * (z ^ (j + 1))⁻¹) =
      (fun z : ℂ ↦ evalAt z R - ∑ k ∈ Finset.range (n_inf + 1), γ k * (z ^ k)⁻¹) := by
    funext z; rw [Finset.sum_range_succ']; simp [γ]
  rw [hsum_eq, isBigO_evalAt_sub_sum_range_iff]
  refine ⟨fun ⟨hdeg, hγ⟩ ↦ ⟨(coeff_zero_inftySeries_eq_zero_iff hdeg).mp (hγ 0 (Nat.zero_le _)),
    fun j ↦ hγ (j.val + 1) (Nat.succ_le_of_lt j.isLt)⟩, fun ⟨hlt, hξ⟩ ↦ ⟨hlt.le, fun k hk ↦ ?_⟩⟩
  rcases k with _ | j
  · exact (coeff_zero_inftySeries_eq_zero_iff hlt.le).mpr hlt
  · exact hξ ⟨j, by omega⟩

/-- Strictly proper shifted asymptotic equivalence over `ℂ` indexed by `ξ : Fin n_inf → ℂ`. -/
theorem isBigO_evalAt_sub_sum_fin_iff (R : RatFunc ℂ) {n_inf : ℕ} (ξ : Fin n_inf → ℂ) :
    (fun z : ℂ ↦ evalAt z R - ∑ j : Fin n_inf, ξ j * (z ^ (j.val + 1))⁻¹) =O[Filter.cocompact ℂ]
      (fun z : ℂ ↦ (‖z‖ ^ (n_inf + 1))⁻¹) ↔
      R.num.degree < R.denom.degree ∧
        ∀ j : Fin n_inf, (R.inftySeries).coeff (j.val + 1) = ξ j := by
  let ξ_nat : ℕ → ℂ := fun j ↦ if h : j < n_inf then ξ ⟨j, h⟩ else 0
  have hsum : (fun z : ℂ ↦ evalAt z R - ∑ j : Fin n_inf, ξ j * (z ^ (j.val + 1))⁻¹) =
      (fun z : ℂ ↦ evalAt z R - ∑ j ∈ Finset.range n_inf, ξ_nat j * (z ^ (j + 1))⁻¹) := by
    funext z; congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ξ_nat j * (z ^ (j + 1))⁻¹)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [ξ_nat, j.isLt]
  rw [hsum, isBigO_evalAt_sub_sum_range_succ_iff]
  exact and_congr_right' (forall_congr' fun j ↦ by simp [ξ_nat, j.isLt])

end ComplexAsymptotics

/-! ### 4. Multi-point Padé uniqueness, automorphism invariance, reality, and sharpness -/

section MultipointPade

variable {K : Type*} [Field K]

/-- `R : RatFunc K` is a multi-point Padé rational approximant of denominator degree bound `M`
interpolating `a : Fin p → K` at finite nodes `z : Fin p → K` (without poles) and matching `n_inf`
post-zero asymptotic coefficients `ξ : Fin n_inf → K` at `∞`. -/
def IsMultipointPade (M : ℕ) {p n_inf : ℕ} (z a : Fin p → K) (ξ : Fin n_inf → K)
    (R : RatFunc K) : Prop :=
  R.denom.natDegree ≤ M ∧ R.num.degree < R.denom.degree ∧
    (∀ j : Fin p, ¬ R.HasPoleAt (z j) ∧ evalAt (z j) R = a j) ∧
    (∀ k : Fin n_inf, (R.inftySeries).coeff (k.val + 1) = ξ k)

theorem isMultipointPade_def (M : ℕ) {p n_inf : ℕ} (z a : Fin p → K) (ξ : Fin n_inf → K)
    (R : RatFunc K) :
    IsMultipointPade M z a ξ R =
      (R.denom.natDegree ≤ M ∧ R.num.degree < R.denom.degree ∧
        (∀ j : Fin p, ¬ R.HasPoleAt (z j) ∧ evalAt (z j) R = a j) ∧
        (∀ k : Fin n_inf, (R.inftySeries).coeff (k.val + 1) = ξ k)) := rfl

@[simp, grind =]
theorem isMultipointPade_iff (M : ℕ) {p n_inf : ℕ} (z a : Fin p → K) (ξ : Fin n_inf → K)
    (R : RatFunc K) :
    IsMultipointPade M z a ξ R ↔
      R.denom.natDegree ≤ M ∧ R.num.degree < R.denom.degree ∧
        (∀ j : Fin p, ¬ R.HasPoleAt (z j) ∧ evalAt (z j) R = a j) ∧
        (∀ k : Fin n_inf, (R.inftySeries).coeff (k.val + 1) = ξ k) := Iff.rfl

private lemma degree_mul_lt_of_degree_lt {P Q : K[X]} {d₁ d₂ : ℕ}
    (hP : P.degree < (d₁ : WithBot ℕ)) (hQ0 : Q ≠ 0) (hQ : Q.natDegree = d₂) :
    (P * Q).degree < ((d₁ + d₂ : ℕ) : WithBot ℕ) := by
  by_cases hP0 : P = 0
  · simp [hP0]
  · rw [Polynomial.degree_eq_natDegree hP0] at hP
    norm_cast at hP
    rw [Polynomial.degree_eq_natDegree (mul_ne_zero hP0 hQ0), Polynomial.natDegree_mul hP0 hQ0, hQ]
    exact Nat.cast_lt.mpr (by omega)

/-- **Uniqueness of multi-point Padé approximants** at the threshold `p + n_inf = 2 * M` when the
finite interpolation nodes `z` are pairwise distinct. -/
theorem eq_of_isMultipointPade {M p n_inf : ℕ} {z a : Fin p → K} {ξ : Fin n_inf → K}
    {R₁ R₂ : RatFunc K} (hdim : p + n_inf = 2 * M) (hz : Function.Injective z)
    (h₁ : IsMultipointPade M z a ξ R₁) (h₂ : IsMultipointPade M z a ξ R₂) : R₁ = R₂ := by
  rcases h₁ with ⟨hd₁_le, hlt₁, hint₁, hinf₁⟩
  rcases h₂ with ⟨hd₂_le, hlt₂, hint₂, hinf₂⟩
  let d₁ := R₁.denom.natDegree; let d₂ := R₂.denom.natDegree
  let H : K[X] := R₁.num * R₂.denom - R₂.num * R₁.denom
  have hQ₁_deg : R₁.denom.degree = (d₁ : WithBot ℕ) :=
    Polynomial.degree_eq_natDegree R₁.denom_ne_zero
  have hQ₂_deg : R₂.denom.degree = (d₂ : WithBot ℕ) :=
    Polynomial.degree_eq_natDegree R₂.denom_ne_zero
  have hH_deg_lt : H.degree < ((d₁ + d₂ : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_sub_le _ _).trans_lt <| max_lt
      (degree_mul_lt_of_degree_lt (hQ₁_deg ▸ hlt₁) R₂.denom_ne_zero rfl)
      (add_comm d₂ d₁ ▸ degree_mul_lt_of_degree_lt (hQ₂_deg ▸ hlt₂) R₁.denom_ne_zero rfl)
  have hdiff_coeff : ∀ m < n_inf + 1, (R₁.inftySeries - R₂.inftySeries).coeff m = 0 := fun m hm ↦ by
    rw [map_sub, sub_eq_zero]
    rcases m with _ | k
    · rw [(coeff_zero_inftySeries_eq_zero_iff hlt₁.le).mpr hlt₁,
        (coeff_zero_inftySeries_eq_zero_iff hlt₂.le).mpr hlt₂]
    · exact (hinf₁ ⟨k, by omega⟩).trans (hinf₂ ⟨k, by omega⟩).symm
  have hrevH : ((revPoly (d₁ + d₂) H : K[X]) : K⟦X⟧) =
      ((revPoly d₁ R₁.denom : K[X]) : K⟦X⟧) * ((revPoly d₂ R₂.denom : K[X]) : K⟦X⟧) *
        (R₁.inftySeries - R₂.inftySeries) := by
    have h1 : revPoly (d₁ + d₂) H =
        revPoly d₁ R₁.num * revPoly d₂ R₂.denom - revPoly d₂ R₂.num * revPoly d₁ R₁.denom := by
      dsimp only [H]
      rw [revPoly_sub, revPoly_mul (hQ₁_deg ▸ hlt₁.le) hQ₂_deg.le,
        show revPoly (d₁ + d₂) (R₂.num * R₁.denom) = revPoly d₂ R₂.num * revPoly d₁ R₁.denom by
          rw [add_comm d₁ d₂]; exact revPoly_mul (hQ₂_deg ▸ hlt₂.le) hQ₁_deg.le]
    rw [h1, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul]
    linear_combination
      -((revPoly d₂ R₂.denom : K[X]) : K⟦X⟧) * coe_revPoly_denom_mul_inftySeries R₁ +
      ((revPoly d₁ R₁.denom : K[X]) : K⟦X⟧) * coe_revPoly_denom_mul_inftySeries R₂
  have hrevH_zero : ∀ m < n_inf + 1, (revPoly (d₁ + d₂) H).coeff m = 0 := fun m hm ↦ by
    rw [← Polynomial.coeff_coe, hrevH, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij; rw [hdiff_coeff ij.2 (by omega), mul_zero]
  have hd_sum_le : d₁ + d₂ ≤ 2 * M := (add_le_add hd₁_le hd₂_le).trans_eq (by omega)
  have hH_coeff_ge_p : ∀ r ≥ p, H.coeff r = 0 := fun r hr ↦ by
    by_cases hrd : r ≤ d₁ + d₂
    · have h0 := hrevH_zero (d₁ + d₂ - r) (by omega)
      rwa [coeff_revPoly, ite_eq_left (by omega),
        show d₁ + d₂ - (d₁ + d₂ - r) = r by omega] at h0
    · exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hH_deg_lt (Nat.cast_le.mpr (by omega)))
  have hH_zero : H = 0 := by
    rcases Nat.eq_zero_or_pos p with rfl | hp_pos
    · ext r; simpa using hH_coeff_ge_p r (Nat.zero_le r)
    · have hH_lt_p : H.degree < (p : WithBot ℕ) := by
        by_cases hH0 : H = 0
        · simp [hH0]
        · rw [Polynomial.degree_eq_natDegree hH0]; norm_cast; by_contra hge
          exact (Polynomial.leadingCoeff_ne_zero.mpr hH0) (hH_coeff_ge_p H.natDegree (by omega))
      refine eq_zero_of_degree_lt_of_eval_eq_zero hz hH_lt_p fun j ↦ ?_
      obtain ⟨hpole₁, hev₁⟩ := hint₁ j; obtain ⟨hpole₂, hev₂⟩ := hint₂ j
      rw [hasPoleAt_iff] at hpole₁ hpole₂; rw [evalAt_def] at hev₁ hev₂
      dsimp only [H]
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        (div_eq_div_iff hpole₁ hpole₂).mp (hev₁.trans hev₂.symm), sub_self]
  rw [← num_div_denom R₁, ← num_div_denom R₂,
    div_eq_div_iff (algebraMap_ne_zero R₁.denom_ne_zero) (algebraMap_ne_zero R₂.denom_ne_zero),
    ← map_mul, ← map_mul, sub_eq_zero.mp hH_zero]

/-- Symmetry preservation of `IsMultipointPade` under a field automorphism `σ : K ≃+* K`
respecting the reversed node/value pairing and fixing `ξ`. -/
theorem IsMultipointPade.mapRingEquiv {M p n_inf : ℕ} {z a : Fin p → K} {ξ : Fin n_inf → K}
    {R : RatFunc K} (σ : K ≃+* K) (hz_symm : ∀ j : Fin p, z (Fin.rev j) = σ (z j))
    (ha_symm : ∀ j : Fin p, a (Fin.rev j) = σ (a j)) (hξ_symm : ∀ k : Fin n_inf, σ (ξ k) = ξ k)
    (hR : IsMultipointPade M z a ξ R) :
    IsMultipointPade M z a ξ (TauCeti.RatFunc.mapRingEquiv σ R) := by
  rcases hR with ⟨hd_le, hlt, hint, hinf⟩
  refine ⟨?_, ?_, fun i ↦ ?_, fun k ↦ ?_⟩
  · rw [denom_mapRingEquiv, Polynomial.natDegree_map_eq_of_injective σ.injective]; exact hd_le
  · rw [num_mapRingEquiv, denom_mapRingEquiv, Polynomial.degree_map_eq_of_injective σ.injective,
      Polynomial.degree_map_eq_of_injective σ.injective]; exact hlt
  · have hzi : z i = σ (z (Fin.rev i)) := by simpa using hz_symm (Fin.rev i)
    have hai : a i = σ (a (Fin.rev i)) := by simpa using ha_symm (Fin.rev i)
    rw [hzi, hai, hasPoleAt_mapRingEquiv_iff, evalAt_mapRingEquiv]
    exact ⟨(hint (Fin.rev i)).1, by rw [(hint (Fin.rev i)).2]⟩
  · rw [← map_inftySeries, PowerSeries.coeff_map, RingHom.coe_coe, hinf k, hξ_symm k]

/-- **Coefficient-automorphism invariance** of the unique multi-point Padé approximant when
`p + n_inf = 2 * M`, `z` is injective, `z (Fin.rev j) = σ (z j)`, `a (Fin.rev j) = σ (a j)`, and
`σ (ξ k) = ξ k`. -/
theorem mapRingEquiv_eq_self_of_isMultipointPade {M p n_inf : ℕ} {z a : Fin p → K}
    {ξ : Fin n_inf → K} {R : RatFunc K} (σ : K ≃+* K)
    (hdim : p + n_inf = 2 * M) (hz : Function.Injective z)
    (hz_symm : ∀ j : Fin p, z (Fin.rev j) = σ (z j))
    (ha_symm : ∀ j : Fin p, a (Fin.rev j) = σ (a j))
    (hξ_symm : ∀ k : Fin n_inf, σ (ξ k) = ξ k) (hR : IsMultipointPade M z a ξ R) :
    TauCeti.RatFunc.mapRingEquiv σ R = R :=
  eq_of_isMultipointPade hdim hz (hR.mapRingEquiv σ hz_symm ha_symm hξ_symm) hR

/-- **Sharpness counterexample (`1 / X`)**: `(X : RatFunc K)⁻¹` satisfies
`IsMultipointPade 1 ![] ![] ![1]`. -/
theorem isMultipointPade_inv_X :
    IsMultipointPade 1 (![] : Fin 0 → K) ![] ![1] (X : RatFunc K)⁻¹ := by
  have hS : (X : RatFunc K)⁻¹ = simplePoleSum ![1] ![0] := by simp [simplePoleSum_def]
  rw [hS]
  refine ⟨natDegree_denom_simplePoleSum_le _ _, degree_num_lt_degree_denom_simplePoleSum _ _,
    fun j ↦ Fin.elim0 j, fun k ↦ ?_⟩
  fin_cases k; simpa using coeff_succ_inftySeries_simplePoleSum (![1] : Fin 1 → K) ![0] 0

/-- **Sharpness counterexample (`1 / (X + 1)`)**: `(X + 1 : RatFunc K)⁻¹` satisfies
`IsMultipointPade 1 ![] ![] ![1]`. -/
theorem isMultipointPade_inv_X_add_one :
    IsMultipointPade 1 (![] : Fin 0 → K) ![] ![1] (X + 1 : RatFunc K)⁻¹ := by
  have hS : (X + 1 : RatFunc K)⁻¹ = simplePoleSum ![1] ![1] := by simp [simplePoleSum_def]
  rw [hS]
  refine ⟨natDegree_denom_simplePoleSum_le _ _, degree_num_lt_degree_denom_simplePoleSum _ _,
    fun j ↦ Fin.elim0 j, fun k ↦ ?_⟩
  fin_cases k; simpa using coeff_succ_inftySeries_simplePoleSum (![1] : Fin 1 → K) ![1] 0

/-- `(X : RatFunc K)⁻¹` and `(X + 1 : RatFunc K)⁻¹` are distinct over every field `K`. -/
theorem inv_X_ne_inv_X_add_one : (X : RatFunc K)⁻¹ ≠ (X + 1 : RatFunc K)⁻¹ := fun heq ↦
  zero_ne_one (add_left_cancel (a := (X : RatFunc K)) (by simpa using inv_inj.mp heq))

/-- Underdetermined sharpness witness at `p + n_inf = 2 * M - 1` (`M = 1, p = 0, n_inf = 1`):
`(X : RatFunc K)⁻¹` and `(X + 1 : RatFunc K)⁻¹` both satisfy `IsMultipointPade 1 ![] ![] ![1]`
and are distinct. -/
theorem exists_ne_isMultipointPade_underdetermined :
    IsMultipointPade 1 (![] : Fin 0 → K) ![] ![1] (X : RatFunc K)⁻¹ ∧
      IsMultipointPade 1 (![] : Fin 0 → K) ![] ![1] (X + 1 : RatFunc K)⁻¹ ∧
      (X : RatFunc K)⁻¹ ≠ (X + 1 : RatFunc K)⁻¹ :=
  ⟨isMultipointPade_inv_X, isMultipointPade_inv_X_add_one, inv_X_ne_inv_X_add_one⟩

end MultipointPade

section ComplexMultipointPade

/-- Over `ℂ`, under conjugate-symmetric nodes/values and real asymptotic coefficients `ξ`, every
coefficient of `R.num` has zero imaginary part. -/
theorem im_coeff_num_eq_zero_of_isMultipointPade {M p n_inf : ℕ} {z a : Fin p → ℂ}
    {ξ : Fin n_inf → ℂ} {R : RatFunc ℂ} (hdim : p + n_inf = 2 * M) (hz : Function.Injective z)
    (hz_symm : ∀ j : Fin p, z (Fin.rev j) = starRingEnd ℂ (z j))
    (ha_symm : ∀ j : Fin p, a (Fin.rev j) = starRingEnd ℂ (a j))
    (hξ_symm : ∀ k : Fin n_inf, starRingEnd ℂ (ξ k) = ξ k)
    (hR : IsMultipointPade M z a ξ R) (m : ℕ) : (R.num.coeff m).im = 0 := by
  have hnum := congrArg (fun S : RatFunc ℂ ↦ S.num.coeff m)
    (mapRingEquiv_eq_self_of_isMultipointPade Complex.conjAe.toRingEquiv
      hdim hz hz_symm ha_symm hξ_symm hR)
  rw [num_mapRingEquiv, Polynomial.coeff_map] at hnum
  exact Complex.conj_eq_iff_im.mp hnum

/-- Over `ℂ`, under conjugate-symmetric nodes/values and real asymptotic coefficients `ξ`, every
coefficient of `R.denom` has zero imaginary part. -/
theorem im_coeff_denom_eq_zero_of_isMultipointPade {M p n_inf : ℕ} {z a : Fin p → ℂ}
    {ξ : Fin n_inf → ℂ} {R : RatFunc ℂ} (hdim : p + n_inf = 2 * M) (hz : Function.Injective z)
    (hz_symm : ∀ j : Fin p, z (Fin.rev j) = starRingEnd ℂ (z j))
    (ha_symm : ∀ j : Fin p, a (Fin.rev j) = starRingEnd ℂ (a j))
    (hξ_symm : ∀ k : Fin n_inf, starRingEnd ℂ (ξ k) = ξ k)
    (hR : IsMultipointPade M z a ξ R) (m : ℕ) : (R.denom.coeff m).im = 0 := by
  have hden := congrArg (fun S : RatFunc ℂ ↦ S.denom.coeff m)
    (mapRingEquiv_eq_self_of_isMultipointPade Complex.conjAe.toRingEquiv
      hdim hz hz_symm ha_symm hξ_symm hR)
  rw [denom_mapRingEquiv, Polynomial.coeff_map] at hden
  exact Complex.conj_eq_iff_im.mp hden

/-- Over `ℂ`, under conjugate-symmetric nodes/values and real asymptotic coefficients `ξ`, `R`
takes real values on the real axis: `(evalAt (x : ℂ) R).im = 0` for all `x : ℝ`. -/
theorem im_evalAt_ofReal_eq_zero_of_isMultipointPade {M p n_inf : ℕ} {z a : Fin p → ℂ}
    {ξ : Fin n_inf → ℂ} {R : RatFunc ℂ} (hdim : p + n_inf = 2 * M) (hz : Function.Injective z)
    (hz_symm : ∀ j : Fin p, z (Fin.rev j) = starRingEnd ℂ (z j))
    (ha_symm : ∀ j : Fin p, a (Fin.rev j) = starRingEnd ℂ (a j))
    (hξ_symm : ∀ k : Fin n_inf, starRingEnd ℂ (ξ k) = ξ k)
    (hR : IsMultipointPade M z a ξ R) (x : ℝ) : (evalAt (x : ℂ) R).im = 0 := by
  have hfix := mapRingEquiv_eq_self_of_isMultipointPade Complex.conjAe.toRingEquiv
    hdim hz hz_symm ha_symm hξ_symm hR
  have hev := (evalAt_mapRingEquiv Complex.conjAe.toRingEquiv R (x : ℂ)).symm
  have hreal : Complex.conjAe.toRingEquiv (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  rw [hfix, hreal] at hev
  exact Complex.conj_eq_iff_im.mp hev

end ComplexMultipointPade

end RatFunc
