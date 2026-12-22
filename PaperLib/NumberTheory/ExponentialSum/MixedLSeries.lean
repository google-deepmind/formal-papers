module

public import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierField
public import PaperLib.NumberTheory.ExponentialSum.MonicEuler
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.MulChar.Basic

import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound
import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
import PaperLib.NumberTheory.FunctionField.ZetaSeries
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue

/-!
# Reciprocal Power Sums, Additive Polynomial Weil Bound, and Mixed Polynomial $L$-Series

For an arbitrary finite field $F$ (`[Field F] [Fintype F]`), this module develops the algebraic
and $L$-series machinery needed for mixed multiplicative-additive polynomial character sums:

1. **Logarithmic-derivative power sums (`ExponentialSum.polyTracePowerSum`)**: using Mathlib's
   reciprocal polynomial $h^* = \mathrm{Polynomial.reverse}\ h$, extracts root power sums $p_k(h)$
   in $F\llbracket X\rrbracket$ via $-(h^*)' / h^*$ in arbitrary characteristic, proving
   multiplicativity, base-change equivariance, and low-degree congruence for monic polynomials
   sharing high-degree coefficients.
2. **Local place-trace evaluations (`ExponentialSum.placeFieldTraceEval_adicOfIrreducible_X_pow`)**:
   proves that $\mathrm{Tr}_{F_{P_q}/F}(X^k(P_q)) = p_k(q)$ at every finite place $P_q$ of
   $F(X)$, extending linearly to polynomials $g \in F[X]$ with $g(0) = 0$.
3. **Pure additive polynomial Weil bound (`ExponentialSum.norm_sum_addChar_poly_le`)**: proves
   $\|\sum_{x \in F} \psi(g(x))\| \le (\deg g - 1)\sqrt{|F|}$ whenever $\psi \ne 1$,
   $1 \le \deg g$, and $\mathrm{char}(F) \nmid \deg g$.
4. **Mixed polynomial weight and $L$-series polynomiality (`ExponentialSum.polyMixedWeight`,
   `ExponentialSum.polyMixedLSeries`, `ExponentialSum.polyMixedLPoly`)**: establishes
   multiplicativity, Euler-product expansion via `PowerSeries.seqZeta`, and vanishing of
   coefficients $[T^n] L(\chi, \psi, g, T)$ for all $n > \deg g$ when $\chi \ne 1$.

## Main declarations

- `ExponentialSum.polyTracePowerSum`, `ExponentialSum.polyTracePowerSum_mul`,
  `ExponentialSum.polyTracePowerSum_X_sub_C`, `ExponentialSum.polyTracePowerSum_map`,
  `ExponentialSum.polyTracePowerSum_congr_of_lt`
- `ExponentialSum.placeFieldTraceEval_adicOfIrreducible_X_pow`,
  `ExponentialSum.placeFieldTraceEval_adicOfIrreducible_X_sub_C`,
  `ExponentialSum.placeFieldTraceEval_adicOfIrreducible_poly`
- `ExponentialSum.norm_sum_addChar_poly_le`
- `ExponentialSum.polyMixedWeight`, `ExponentialSum.polyMixedLSeries`,
  `ExponentialSum.coeff_polyMixedLSeries_eq_zero`, `ExponentialSum.polyMixedLPoly`,
  `ExponentialSum.coe_polyMixedLPoly_eq`

## References

* Francisco-Javier Soto, Ana I. Gómez, Domingo Gómez-Pérez, *Generating gaussian pseudorandom
  noise with binary sequences*, arXiv:2404.02251 (2024) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Finset TauCeti
open scoped BigOperators IntermediateField PowerSeries

namespace ExponentialSum

/-! ### 1. Logarithmic-Derivative Power Sums via `Polynomial.reverse` -/

section RecipPolyPowerSum

/-- $k$-th power sum of the roots of a polynomial $h \in F[X]$ ($k \ge 1$, returning $0$ at
$k = 0$), computed algebraically via the logarithmic derivative $-(h^*)' / h^*$ in
$F\llbracket X\rrbracket$ (where $h^* = h.\mathrm{reverse}$) so it is valid in every
characteristic. -/
@[expose] noncomputable def polyTracePowerSum {F : Type*} [Field F] (h : F[X]) (k : ℕ) : F :=
  if k = 0 then 0
  else PowerSeries.coeff (k - 1)
    (-(PowerSeries.derivative (h.reverse : PowerSeries F)) * (h.reverse : PowerSeries F)⁻¹)

theorem polyTracePowerSum_def {F : Type*} [Field F] (h : F[X]) (k : ℕ) :
    polyTracePowerSum h k =
      if k = 0 then 0
      else PowerSeries.coeff (k - 1)
        (-(PowerSeries.derivative (h.reverse : PowerSeries F)) *
          (h.reverse : PowerSeries F)⁻¹) :=
  rfl

@[simp]
theorem polyTracePowerSum_zero {F : Type*} [Field F] (h : F[X]) : polyTracePowerSum h 0 = 0 := by
  simp [polyTracePowerSum_def]

private lemma constantCoeff_reverse_ps {F : Type*} [Field F] {h : F[X]} (hm : h.Monic) :
    PowerSeries.constantCoeff (h.reverse : PowerSeries F) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe, Polynomial.coeff_zero_reverse,
    hm.leadingCoeff]

private lemma reverse_ps_mul_inv {F : Type*} [Field F] {h : F[X]} (hm : h.Monic) :
    (h.reverse : PowerSeries F) * (h.reverse : PowerSeries F)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_reverse_ps hm]; exact one_ne_zero)

private lemma reverse_one_eq {F : Type*} [Field F] : (1 : F[X]).reverse = 1 := by
  simpa using Polynomial.reverse_C (1 : F)

/-- Additivity of `polyTracePowerSum` under multiplication of monic polynomials. -/
theorem polyTracePowerSum_mul {F : Type*} [Field F] {h₁ h₂ : F[X]}
    (hm₁ : h₁.Monic) (hm₂ : h₂.Monic) (k : ℕ) :
    polyTracePowerSum (h₁ * h₂) k = polyTracePowerSum h₁ k + polyTracePowerSum h₂ k := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [polyTracePowerSum_def, hk, ↓reduceIte, Polynomial.reverse_mul_of_domain,
      Polynomial.coe_mul]
    set R₁ : PowerSeries F := (h₁.reverse : PowerSeries F)
    set R₂ : PowerSeries F := (h₂.reverse : PowerSeries F)
    have h1 := reverse_ps_mul_inv hm₁
    have h2 := reverse_ps_mul_inv hm₂
    have hinv : (R₁ * R₂)⁻¹ = R₂⁻¹ * R₁⁻¹ := PowerSeries.mul_inv_rev R₁ R₂
    have hderiv : -(d⁄dX (R₁ * R₂)) * (R₁ * R₂)⁻¹ =
        (-(d⁄dX R₁) * R₁⁻¹) + (-(d⁄dX R₂) * R₂⁻¹) := by
      rw [hinv, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      calc -(R₁ * d⁄dX R₂ + R₂ * d⁄dX R₁) * (R₂⁻¹ * R₁⁻¹)
          = -((R₁ * R₁⁻¹) * (d⁄dX R₂ * R₂⁻¹) + (R₂ * R₂⁻¹) * (d⁄dX R₁ * R₁⁻¹)) := by ring
        _ = (-(d⁄dX R₁) * R₁⁻¹) + (-(d⁄dX R₂) * R₂⁻¹) := by rw [h1, h2]; ring
    change PowerSeries.coeff (k - 1) (-(d⁄dX (R₁ * R₂)) * (R₁ * R₂)⁻¹) =
      PowerSeries.coeff (k - 1) (-(d⁄dX R₁) * R₁⁻¹) +
        PowerSeries.coeff (k - 1) (-(d⁄dX R₂) * R₂⁻¹)
    rw [hderiv, map_add]

/-- Additivity of `polyTracePowerSum` over a `Multiset` product of monic polynomials. -/
theorem polyTracePowerSum_multiset_prod {F : Type*} [Field F] (M : Multiset F[X])
    (hM : ∀ f ∈ M, f.Monic) (k : ℕ) :
    polyTracePowerSum M.prod k = (M.map fun f ↦ polyTracePowerSum f k).sum := by
  induction M using Multiset.induction with
  | empty =>
    rw [Multiset.prod_zero, Multiset.map_zero, Multiset.sum_zero]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [polyTracePowerSum_def, hk, reverse_one_eq]
  | cons f S ih =>
    have hS : S.prod.Monic := by
      simpa using Polynomial.monic_multiset_prod_of_monic S id
        fun g hg ↦ hM g (Multiset.mem_cons_of_mem hg)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      polyTracePowerSum_mul (hM f (Multiset.mem_cons_self f S)) hS,
      ih fun g hg ↦ hM g (Multiset.mem_cons_of_mem hg)]

/-- Power sum of a linear monic polynomial `X - C x`: equals `x ^ k` for `1 ≤ k`. -/
theorem polyTracePowerSum_X_sub_C {F : Type*} [Field F] (x : F) {k : ℕ} (hk : 1 ≤ k) :
    polyTracePowerSum (X - C x) k = x ^ k := by
  have hk0 : k ≠ 0 := by omega
  have hrev : (X - C x : F[X]).reverse = 1 - C x * X := by
    rw [sub_eq_add_neg, ← map_neg, Polynomial.reverse_add_C, Polynomial.reverse, natDegree_X,
      Polynomial.reflect_one_X, pow_one, map_neg, neg_mul, ← sub_eq_add_neg]
  rw [polyTracePowerSum_def, ite_eq_right hk0, hrev]
  set R : PowerSeries F := ((1 - C x * X : F[X]) : PowerSeries F)
  set S : PowerSeries F := PowerSeries.mk fun m ↦ x ^ m
  have hSR : S * R = 1 := by
    ext m
    rw [PowerSeries.coeff_one]
    have hR_eq : R = 1 - PowerSeries.C x * PowerSeries.X := by
      simp [R, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, coe_C, coe_X]
    rw [hR_eq, mul_sub, mul_one, map_sub,
      show S * (PowerSeries.C x * PowerSeries.X) =
        PowerSeries.X * (PowerSeries.C x * S) by ring]
    cases m with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
        zero_mul, sub_zero]
      simp [S]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
      simp [S, pow_succ']
  have hcR : PowerSeries.constantCoeff R = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe]; simp
  have hR_inv : R⁻¹ = S :=
    (PowerSeries.inv_eq_iff_mul_eq_one (by rw [hcR]; exact one_ne_zero)).mpr hSR
  have hdR : d⁄dX R = -PowerSeries.C x := by
    have hR_eq : R = 1 - PowerSeries.C x * PowerSeries.X := by
      simp [R, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, coe_C, coe_X]
    rw [hR_eq, map_sub, PowerSeries.derivative_one, Derivation.leibniz,
      PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul]
    ring
  rw [hR_inv, hdR, neg_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← pow_succ',
    Nat.sub_add_cancel hk]

/-- Equivariance of `polyTracePowerSum` under field homomorphisms on monic polynomials. -/
theorem polyTracePowerSum_map {F L : Type*} [Field F] [Field L] (f : F →+* L)
    {h : F[X]} (hm : h.Monic) (k : ℕ) :
    polyTracePowerSum (h.map f) k = f (polyTracePowerSum h k) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hrev_map : (h.map f).reverse = h.reverse.map f := by
      rw [Polynomial.reverse, Polynomial.reverse, hm.natDegree_map, Polynomial.reflect_map]
    simp only [polyTracePowerSum_def, hk, ↓reduceIte, hrev_map]
    set R : PowerSeries F := (h.reverse : PowerSeries F)
    have hR_map : (h.reverse.map f : PowerSeries L) = PowerSeries.map f R := by
      ext m; simp [R]
    have hinv_map : (PowerSeries.map f R)⁻¹ = PowerSeries.map f (R⁻¹) := by
      refine (PowerSeries.inv_eq_iff_mul_eq_one ?_).mpr ?_
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_reverse_ps hm, map_one]
        exact one_ne_zero
      · rw [← map_mul, PowerSeries.inv_mul_cancel _
          (by rw [constantCoeff_reverse_ps hm]; exact one_ne_zero), map_one]
    have hd_map : d⁄dX (PowerSeries.map f R) = PowerSeries.map f (d⁄dX R) := by
      ext m
      simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_map, map_mul, map_add,
        map_natCast, map_one]
    rw [hR_map, hinv_map, hd_map, ← map_neg, ← map_mul, PowerSeries.coeff_map]

private lemma coeff_mul_eq_sum_range {R : Type*} [CommRing R] (f g : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k (f * g) =
      ∑ i ∈ range (k + 1), PowerSeries.coeff i f * PowerSeries.coeff (k - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a f * PowerSeries.coeff b g)]

private lemma coeff_inv_eq_of_coeff_eq {F : Type*} [Field F] {g₁ g₂ : PowerSeries F}
    (hg₁ : PowerSeries.constantCoeff g₁ ≠ 0) (hg₂ : PowerSeries.constantCoeff g₂ ≠ 0)
    {m : ℕ} (hcoeff : ∀ i ≤ m, PowerSeries.coeff i g₁ = PowerSeries.coeff i g₂) :
    ∀ k ≤ m, PowerSeries.coeff k g₁⁻¹ = PowerSeries.coeff k g₂⁻¹ := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have heq : PowerSeries.coeff k (g₁ * g₁⁻¹) = PowerSeries.coeff k (g₂ * g₂⁻¹) := by
      rw [PowerSeries.mul_inv_cancel g₁ hg₁, PowerSeries.mul_inv_cancel g₂ hg₂]
    rw [coeff_mul_eq_sum_range, coeff_mul_eq_sum_range,
      ← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos k)),
      ← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos k)),
      sum_congr rfl fun i hi ↦ by
        have hi0 := (mem_erase.mp hi).1
        have hik := Nat.lt_succ_iff.mp (mem_range.mp (mem_erase.mp hi).2)
        rw [hcoeff i (hik.trans hk), ih (k - i) (by omega) (by omega)],
      Nat.sub_zero, hcoeff 0 (Nat.zero_le m)] at heq
    have hmul := add_right_cancel heq
    rw [← hcoeff 0 (Nat.zero_le m)] at hmul
    have hc0 : PowerSeries.coeff 0 g₁ ≠ 0 := by
      rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact mul_left_cancel₀ hc0 hmul

/-- Low-degree invariance of `polyTracePowerSum`: monic polynomials of equal degree `d` agreeing
in all coefficients of degree `≥ 1` have the same `k`-th root power sum for every `k < d`. -/
theorem polyTracePowerSum_congr_of_lt {F : Type*} [Field F] {h₁ h₂ : F[X]}
    (hm₁ : h₁.Monic) (hm₂ : h₂.Monic) (hdeg : h₁.natDegree = h₂.natDegree)
    (hcoeff : ∀ i, 1 ≤ i → h₁.coeff i = h₂.coeff i) {k : ℕ} (hk : k < h₁.natDegree) :
    polyTracePowerSum h₁ k = polyTracePowerSum h₂ k := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · simp only [polyTracePowerSum_def, hk0, ↓reduceIte]
    set R₁ : PowerSeries F := (h₁.reverse : PowerSeries F)
    set R₂ : PowerSeries F := (h₂.reverse : PowerSeries F)
    have hR : ∀ i ≤ k, PowerSeries.coeff i R₁ = PowerSeries.coeff i R₂ := fun i hi ↦ by
      rw [coeff_coe, coeff_coe, Polynomial.coeff_reverse, Polynomial.coeff_reverse,
        Polynomial.revAt_le (by omega), Polynomial.revAt_le (by omega), ← hdeg]
      exact hcoeff (h₁.natDegree - i) (by omega)
    have hinv := coeff_inv_eq_of_coeff_eq
      (by rw [constantCoeff_reverse_ps hm₁]; exact one_ne_zero)
      (by rw [constantCoeff_reverse_ps hm₂]; exact one_ne_zero) hR
    rw [coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
    refine sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k - 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [map_neg, map_neg, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, hR (i + 1) (by omega), hinv (k - 1 - i) (by omega)]

end RecipPolyPowerSum

/-! ### 2. Local Place-Trace Evaluation of $X^k$ and Polynomials -/

section PlaceTracePoly

variable {F : Type*} [Field F]

/-- Every polynomial in $F[X]$ is integral at every finite place $P_q$ of $F(X)$. -/
theorem algebraMap_mem_integers_adicOfIrreducible {q : F[X]} (hq : Irreducible q)
    (r : F[X]) : algebraMap F[X] (RatFunc F) r ∈ (Place.adicOfIrreducible hq).integers := by
  rw [Place.mem_integers_iff_ord_nonneg, Place.ord_adicOfIrreducible_algebraMap hq]
  exact Nat.cast_nonneg _

private lemma placeFieldTraceEval_add {K : Type*} [Field K] [Algebra F K] (P : Place F K)
    {x y : K} (hx : x ∈ P.integers) (hy : y ∈ P.integers) :
    placeFieldTraceEval P (x + y) = placeFieldTraceEval P x + placeFieldTraceEval P y := by
  have hxy : x + y ∈ P.integers := add_mem hx hy
  rw [placeFieldTraceEval_of_mem_integers hxy, placeFieldTraceEval_of_mem_integers hx,
    placeFieldTraceEval_of_mem_integers hy,
    show (⟨x + y, hxy⟩ : P.integers) = ⟨x, hx⟩ + ⟨y, hy⟩ from Subtype.ext rfl, map_add, map_add]

private lemma placeFieldTraceEval_sum {ι : Type*} {K : Type*} [Field K] [Algebra F K]
    (P : Place F K) (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ P.integers) :
    placeFieldTraceEval P (∑ i ∈ s, f i) = ∑ i ∈ s, placeFieldTraceEval P (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha,
      placeFieldTraceEval_add P (hf a (mem_insert_self a s))
        (sum_mem fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

/-- Local place-trace evaluation of $X^k$ at a finite place $P_q$ ($q \in F[X]$ monic
irreducible): $\mathrm{Tr}_{F_{P_q}/F}(X^k(P_q)) = p_k(q)$ for every $k \ge 1$. -/
theorem placeFieldTraceEval_adicOfIrreducible_X_pow [Finite F] {q : F[X]} (hqm : q.Monic)
    (hqi : Irreducible q) {k : ℕ} (hk : 1 ≤ k) :
    placeFieldTraceEval (Place.adicOfIrreducible hqi) (RatFunc.X ^ k) = polyTracePowerSum q k := by
  classical
  set P := Place.adicOfIrreducible hqi
  have hXk_mem : (RatFunc.X : RatFunc F) ^ k ∈ P.integers := by
    rw [show (RatFunc.X : RatFunc F) ^ k = algebraMap F[X] (RatFunc F) (X ^ k) by
      rw [map_pow, RatFunc.algebraMap_X]]
    exact algebraMap_mem_integers_adicOfIrreducible hqi (X ^ k)
  have htr : placeFieldTraceEval P (RatFunc.X ^ k) =
      Algebra.trace F (AdjoinRoot q) (AdjoinRoot.root q ^ k) := by
    rw [placeFieldTraceEval_of_mem_integers hXk_mem]
    revert hXk_mem
    rw [show P = Place.adicOfIrreducible hqi from rfl, Place.adicOfIrreducible_def hqi]
    intro hXk_mem
    set P' := Place.ofPrime F (RatFunc F) (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi)
    have hres_eq : IsLocalRing.residue P'.integers ⟨RatFunc.X ^ k, hXk_mem⟩ =
        algebraMap F[X] P'.ResidueField (X ^ k) := by
      have hsub : (⟨RatFunc.X ^ k, hXk_mem⟩ : P'.integers) =
          algebraMap F[X] P'.integers (X ^ k) := Subtype.ext <| by
        change (RatFunc.X : RatFunc F) ^ k =
          algebraMap P'.integers (RatFunc F) (algebraMap F[X] P'.integers (X ^ k))
        rw [← IsScalarTower.algebraMap_apply F[X] P'.integers (RatFunc F),
          map_pow, RatFunc.algebraMap_X]
      rw [hsub, ← Place.algebraMap_residueField]
    rw [hres_eq,
      ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.trace_eq_of_algEquiv,
      ← Ideal.quotientEquivAlgOfEq_mk F
        (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm,
      Algebra.trace_eq_of_algEquiv]
    change Algebra.trace F (AdjoinRoot q) (AdjoinRoot.mk q (X ^ k)) = _
    rw [map_pow, AdjoinRoot.mk_X]
  rw [htr]
  let E := AlgebraicClosure F
  apply (algebraMap F E).injective
  have _ : Fact (Irreducible q) := ⟨hqi⟩
  let pb := AdjoinRoot.powerBasis' hqm
  have _ : FiniteDimensional F (AdjoinRoot q) := pb.finite
  have _ : Algebra.IsAlgebraic F (AdjoinRoot q) := Algebra.IsAlgebraic.of_finite F (AdjoinRoot q)
  have _ : Algebra.IsSeparable F (AdjoinRoot q) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  rw [trace_eq_sum_embeddings E]
  have hmin : minpoly F pb.gen = q :=
    (minpoly.eq_of_irreducible_of_monic hqi
      (by change eval₂ (algebraMap F (AdjoinRoot q)) (AdjoinRoot.root q) q = 0
          exact AdjoinRoot.eval₂_root q) hqm).symm
  have hsep : q.Separable := PerfectField.separable_of_irreducible hqi
  have hroots_nodup : (q.map (algebraMap F E)).roots.Nodup :=
    nodup_roots ((separable_map _).mpr hsep)
  have hsumL : (∑ σ : AdjoinRoot q →ₐ[F] E, σ (AdjoinRoot.root q ^ k)) =
      ((q.map (algebraMap F E)).roots.map fun r : E ↦ r ^ k).sum := by
    let e : (AdjoinRoot q →ₐ[F] E) ≃
        ↥(((minpoly F pb.gen).map (algebraMap F E)).roots.toFinset) :=
      pb.liftEquiv'.trans (Equiv.subtypeEquivRight fun y ↦ by
        rw [Polynomial.aroots_def, Multiset.mem_toFinset])
    have h1 : (∑ σ : AdjoinRoot q →ₐ[F] E, σ (AdjoinRoot.root q ^ k)) =
        ∑ r ∈ ((minpoly F pb.gen).map (algebraMap F E)).roots.toFinset, r ^ k := by
      rw [Fintype.sum_equiv e _ (fun r ↦ r.val ^ k)]
      · exact Finset.sum_coe_sort _ (fun r : E ↦ r ^ k)
      · intro σ
        rw [map_pow]
        change (σ pb.gen) ^ k = (pb.liftEquiv' σ).val ^ k
        rw [pb.liftEquiv'_apply_coe]
    rw [h1, hmin, Finset.sum_eq_multiset_sum, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hroots_nodup]
  have hsp : (q.map (algebraMap F E)).Splits := IsAlgClosed.splits _
  have hprod : q.map (algebraMap F E) =
      ((q.map (algebraMap F E)).roots.map fun r : E ↦ X - C r).prod :=
    hsp.eq_prod_roots_of_monic (hqm.map _)
  rw [hsumL, ← polyTracePowerSum_map (algebraMap F E) hqm k]
  conv_rhs => rw [hprod]
  rw [polyTracePowerSum_multiset_prod _ (fun g hg ↦ by
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hg; exact monic_X_sub_C r) k,
    Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun r _ ↦ (polyTracePowerSum_X_sub_C r hk).symm

/-- Local place-trace evaluation of $g \in F[X]$ at a degree-1 place $P_{X - x}$ recovers
$g(x)$. -/
theorem placeFieldTraceEval_adicOfIrreducible_X_sub_C (x : F) (g : F[X]) :
    placeFieldTraceEval (Place.adicOfIrreducible (irreducible_X_sub_C x))
        (algebraMap F[X] (RatFunc F) g) =
      g.eval x := by
  set P := Place.adicOfIrreducible (irreducible_X_sub_C x)
  have hdeg : P.degree = 1 := Place.degree_adicOfIrreducible_X_sub_C x
  have hg_mem : algebraMap F[X] (RatFunc F) g ∈ P.integers :=
    algebraMap_mem_integers_adicOfIrreducible (irreducible_X_sub_C x) g
  have hres : IsLocalRing.residue P.integers ⟨algebraMap F[X] (RatFunc F) g, hg_mem⟩ =
      algebraMap F P.ResidueField (g.eval x) := by
    induction g using Polynomial.induction_on' with
    | add p q ihp ihq =>
      have hp_mem : algebraMap F[X] (RatFunc F) p ∈ P.integers :=
        algebraMap_mem_integers_adicOfIrreducible (irreducible_X_sub_C x) p
      have hq_mem : algebraMap F[X] (RatFunc F) q ∈ P.integers :=
        algebraMap_mem_integers_adicOfIrreducible (irreducible_X_sub_C x) q
      rw [show (⟨algebraMap F[X] (RatFunc F) (p + q), hg_mem⟩ : P.integers) =
          ⟨_, hp_mem⟩ + ⟨_, hq_mem⟩ from Subtype.ext (map_add _ p q),
        map_add, ihp hp_mem, ihq hq_mem, eval_add, map_add]
    | monomial m a =>
      have hX_mem : (RatFunc.X : RatFunc F) ∈ P.integers :=
        algebraMap_mem_integers_adicOfIrreducible (irreducible_X_sub_C x) X
      have ha_mem : algebraMap F (RatFunc F) a ∈ P.integers := P.algebraMap_mem_integers a
      have hsub : (⟨algebraMap F[X] (RatFunc F) (monomial m a), hg_mem⟩ : P.integers) =
          ⟨algebraMap F (RatFunc F) a, ha_mem⟩ * ⟨RatFunc.X, hX_mem⟩ ^ m := Subtype.ext <| by
        change algebraMap F[X] (RatFunc F) (monomial m a) =
          algebraMap F (RatFunc F) a * (RatFunc.X : RatFunc F) ^ m
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X]
        simp [RatFunc.algebraMap_C]
      have ha_int : (⟨algebraMap F (RatFunc F) a, ha_mem⟩ : P.integers) =
          algebraMap F P.integers a := Subtype.ext rfl
      rw [hsub, map_mul, map_pow, Place.residue_X_adicOfIrreducible_X_sub_C x, ha_int,
        ← IsLocalRing.ResidueField.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F P.integers P.ResidueField,
        eval_monomial, map_mul, map_pow]
  exact placeFieldTraceEval_eq_of_degree_eq_one hdeg hg_mem (g.eval x) hres

/-- Local place-trace evaluation of $g \in F[X]$ with $g(0) = 0$ at a finite place $P_q$:
$\mathrm{Tr}_{F_{P_q}/F}(g(P_q)) = \sum_{i=0}^{\deg g} g_i\,p_i(q)$. -/
theorem placeFieldTraceEval_adicOfIrreducible_poly [Finite F] {q : F[X]} (hqm : q.Monic)
    (hqi : Irreducible q) {g : F[X]} (hg0 : g.coeff 0 = 0) :
    placeFieldTraceEval (Place.adicOfIrreducible hqi) (algebraMap F[X] (RatFunc F) g) =
      ∑ i ∈ range (g.natDegree + 1), g.coeff i * polyTracePowerSum q i := by
  set P := Place.adicOfIrreducible hqi
  have hg_eq : g = ∑ i ∈ range (g.natDegree + 1), C (g.coeff i) * X ^ i :=
    as_sum_range_C_mul_X_pow g
  have hterm_mem : ∀ i ∈ range (g.natDegree + 1),
      algebraMap F (RatFunc F) (g.coeff i) * (RatFunc.X : RatFunc F) ^ i ∈ P.integers := fun i _ ↦
    mul_mem (P.algebraMap_mem_integers _) (by
      rw [show (RatFunc.X : RatFunc F) ^ i = algebraMap F[X] (RatFunc F) (X ^ i) by
        rw [map_pow, RatFunc.algebraMap_X]]
      exact algebraMap_mem_integers_adicOfIrreducible hqi (X ^ i))
  have hmap_sum : algebraMap F[X] (RatFunc F) g =
      ∑ i ∈ range (g.natDegree + 1),
        algebraMap F (RatFunc F) (g.coeff i) * (RatFunc.X : RatFunc F) ^ i := by
    conv_lhs => rw [hg_eq, map_sum]
    exact sum_congr rfl fun i _ ↦ by
      rw [map_mul, map_pow, RatFunc.algebraMap_X]
      simp [RatFunc.algebraMap_C]
  rw [hmap_sum, placeFieldTraceEval_sum P _ _ hterm_mem]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [placeFieldTraceEval_smul]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [hg0]
  · rw [placeFieldTraceEval_adicOfIrreducible_X_pow hqm hqi (Nat.pos_of_ne_zero hi0)]

end PlaceTracePoly

/-! ### 3. Pure Additive Polynomial Weil Bound -/

section AdditivePolyBound

/-- **Pure additive polynomial Weil bound over an arbitrary finite field**: for any finite field
$F$, nontrivial $\psi : \mathrm{AddChar}\,F\,\mathbb{C}$, and $g \in F[X]$ with
$1 \le \deg g$ and $\mathrm{char}(F) \nmid \deg g$,
$\|\sum_{x \in F} \psi(g(x))\| \le (\deg g - 1)\sqrt{|F|}$. -/
theorem norm_sum_addChar_poly_le {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {g : F[X]}
    (hg_deg : 1 ≤ g.natDegree) (hg_char : ¬ ringChar F ∣ g.natDegree) :
    ‖∑ x : F, (ψ (g.eval x) : ℂ)‖ ≤
      ((g.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP F p := ringChar.charP F
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  set xK : RatFunc F := algebraMap F[X] (RatFunc F) g
  set S : Finset (Place F (RatFunc F)) := {Place.infty F}
  have hord : ∀ P ∈ S, P.ord xK = -(g.natDegree : ℤ) := fun P hP ↦ by
    rw [mem_singleton.mp hP, Place.ord_infty, RatFunc.intDegree_polynomial]
  have hreg : ∀ P : Place F (RatFunc F), P ∉ S → xK ∈ P.integers := fun P hP ↦ by
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hqi, rfl⟩
    · exact absurd (mem_singleton_self _) hP
    · exact algebraMap_mem_integers_adicOfIrreducible hqi g
  have hbound := norm_sum_addChar_placeFieldTraceEval_le p hF isIntegrallyClosedIn_ratFunc
    S (fun _ ↦ g.natDegree) ⟨Place.infty F, mem_singleton_self _⟩ hord
    (fun _ _ ↦ hg_char) hreg hψ
  rw [genus_ratFunc, sum_singleton, Place.degree_infty, Nat.cast_zero, mul_zero, zero_sub,
    Nat.cast_one, mul_one, ← Nat.cast_add_one, show (-2 : ℤ) + (g.natDegree + 1 : ℕ) =
      ((g.natDegree - 1 : ℕ) : ℤ) by omega,
    Int.cast_natCast, Nat.card_eq_fintype_card] at hbound
  have hsum_eq : (∑ x : F, (ψ (g.eval x) : ℂ)) =
      ∑ P ∈ (finite_setOf_degree_eq_one hF).toFinset.filter (· ∉ S),
        (ψ (placeFieldTraceEval P xK) : ℂ) := by
    refine sum_bij (fun x _ ↦ Place.adicOfIrreducible (irreducible_X_sub_C x))
      (fun x _ ↦ mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
          (Place.degree_adicOfIrreducible_X_sub_C x), fun hmem ↦
          Place.adicOfIrreducible_ne_infty (irreducible_X_sub_C x) (mem_singleton.mp hmem)⟩)
      (fun _ _ _ _ h ↦ Place.adicOfIrreducible_X_sub_C_injective h)
      (fun P hP ↦ by
        obtain ⟨hdeg1, hnot⟩ := mem_filter.mp hP
        rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C
            ((Set.Finite.mem_toFinset _).mp hdeg1) with rfl | ⟨x, rfl⟩
        · exact absurd (mem_singleton_self _) hnot
        · exact ⟨x, mem_univ x, rfl⟩)
      (fun x _ ↦ by rw [placeFieldTraceEval_adicOfIrreducible_X_sub_C x g])
  rwa [hsum_eq]

end AdditivePolyBound

/-! ### 4. Mixed Polynomial Weight and $L$-Series Polynomiality -/

section PolyMixedLSeries

/-- Multiplicatively-additively twisted weight on $F[X]$ associated to $(\chi, \psi, g)$:
vanishes when $h(0) = 0$, and otherwise equals
$\chi((-1)^{\deg h} h(0))\,\psi\bigl(\sum_{i=0}^{\deg g} g_i\, p_i(h)\bigr)$. -/
@[expose] noncomputable def polyMixedWeight {F : Type*} [Field F] (χ : MulChar F ℂ)
    (ψ : AddChar F ℂ) (g h : F[X]) : ℂ :=
  let _ := Classical.decEq F
  if h.coeff 0 = 0 then 0
  else χ ((-1 : F) ^ h.natDegree * h.coeff 0) *
    (ψ (∑ i ∈ range (g.natDegree + 1), g.coeff i * polyTracePowerSum h i) : ℂ)

theorem polyMixedWeight_def {F : Type*} [Field F] [DecidableEq F] (χ : MulChar F ℂ)
    (ψ : AddChar F ℂ) (g h : F[X]) :
    polyMixedWeight χ ψ g h =
      if h.coeff 0 = 0 then 0
      else χ ((-1 : F) ^ h.natDegree * h.coeff 0) *
        (ψ (∑ i ∈ range (g.natDegree + 1), g.coeff i * polyTracePowerSum h i) : ℂ) := by
  classical unfold polyMixedWeight; split_ifs <;> rfl

@[simp]
theorem polyMixedWeight_one {F : Type*} [Field F] (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (g : F[X]) :
    polyMixedWeight χ ψ g 1 = 1 := by
  classical
  rw [polyMixedWeight_def]
  have htr : ∀ i : ℕ, polyTracePowerSum (1 : F[X]) i = 0 := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp
    · simp [polyTracePowerSum_def, hi, reverse_one_eq]
  simp [htr]

/-- Complete multiplicativity of `polyMixedWeight` on monic polynomials. -/
theorem polyMixedWeight_mul {F : Type*} [Field F] (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (g : F[X]) {h₁ h₂ : F[X]} (hm₁ : h₁.Monic) (hm₂ : h₂.Monic) :
    polyMixedWeight χ ψ g (h₁ * h₂) =
      polyMixedWeight χ ψ g h₁ * polyMixedWeight χ ψ g h₂ := by
  classical
  simp only [polyMixedWeight_def, mul_coeff_zero, mul_eq_zero]
  by_cases h01 : h₁.coeff 0 = 0
  · simp [h01]
  · by_cases h02 : h₂.coeff 0 = 0
    · simp [h02]
    · simp only [h01, h02, or_self, ↓reduceIte, hm₁.natDegree_mul hm₂, pow_add]
      have hc : (-1 : F) ^ h₁.natDegree * (-1 : F) ^ h₂.natDegree *
          (h₁.coeff 0 * h₂.coeff 0) =
          ((-1 : F) ^ h₁.natDegree * h₁.coeff 0) *
            ((-1 : F) ^ h₂.natDegree * h₂.coeff 0) := by ring
      have ha : (∑ i ∈ range (g.natDegree + 1), g.coeff i * polyTracePowerSum (h₁ * h₂) i) =
          (∑ i ∈ range (g.natDegree + 1), g.coeff i * polyTracePowerSum h₁ i) +
          (∑ i ∈ range (g.natDegree + 1), g.coeff i * polyTracePowerSum h₂ i) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by
          rw [polyTracePowerSum_mul hm₁ hm₂ i, mul_add]
      rw [hc, map_mul, ha, AddChar.map_add_eq_mul]; ring

/-- Value of `polyMixedWeight χ ψ g` on a linear monic polynomial `X - C x` when `g.coeff 0 = 0`:
returns `0` at `x = 0` and `χ x * ψ (g.eval x)` otherwise. -/
theorem polyMixedWeight_X_sub_C {F : Type*} [Field F] [DecidableEq F] (χ : MulChar F ℂ)
    (ψ : AddChar F ℂ) {g : F[X]} (hg0 : g.coeff 0 = 0) (x : F) :
    polyMixedWeight χ ψ g (X - C x) =
      if x = 0 then 0 else χ x * (ψ (g.eval x) : ℂ) := by
  rw [polyMixedWeight_def]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnx : (-x : F) ≠ 0 := neg_ne_zero.mpr hx
    simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, hnx, ↓reduceIte, hx,
      natDegree_X_sub_C, pow_one, neg_mul, one_mul, neg_neg]
    congr 2
    rw [eval_eq_sum_range]
    exact sum_congr rfl fun i _ ↦ by
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [hg0]
      · rw [polyTracePowerSum_X_sub_C x (Nat.pos_of_ne_zero hi0), mul_comm]

variable {F : Type*} [Field F] [Fintype F]

/-- Formal $L$-series $\sum_{n \ge 0} (\sum_{h \in \mathcal{M}_n} w_{\chi, \psi, g}(h)) T^n$
in $\mathbb{C}\llbracket X\rrbracket$. -/
@[expose] noncomputable def polyMixedLSeries (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (g : F[X]) : PowerSeries ℂ :=
  monicLSeries (polyMixedWeight χ ψ g)

theorem polyMixedLSeries_def (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (g : F[X]) :
    polyMixedLSeries χ ψ g = monicLSeries (polyMixedWeight χ ψ g) :=
  rfl

@[simp]
theorem coeff_zero_polyMixedLSeries (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (g : F[X]) :
    PowerSeries.coeff 0 (polyMixedLSeries χ ψ g) = 1 := by
  rw [polyMixedLSeries_def, coeff_zero_monicLSeries, polyMixedWeight_one]

/-- Linear coefficient `[T^1] polyMixedLSeries χ ψ g` when `g.coeff 0 = 0`, recovering the
incomplete character sum over $F^\times$. -/
theorem coeff_one_polyMixedLSeries [DecidableEq F] (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    {g : F[X]} (hg0 : g.coeff 0 = 0) :
    PowerSeries.coeff 1 (polyMixedLSeries χ ψ g) =
      ∑ x ∈ univ.erase (0 : F), χ x * (ψ (g.eval x) : ℂ) := by
  rw [polyMixedLSeries_def, coeff_monicLSeries, monicPolys_one,
    sum_image fun _ _ _ _ h ↦ by simpa using congrArg (fun p : F[X] ↦ p.coeff 0) h]
  simp_rw [polyMixedWeight_X_sub_C χ ψ hg0]
  rw [← add_sum_erase _ _ (mem_univ (0 : F))]
  simp only [↓reduceIte, zero_add]
  exact sum_congr rfl fun x hx ↦ by simp [(mem_erase.mp hx).1]

/-- Exponential-Euler expansion of `polyMixedLSeries χ ψ g` via `PowerSeries.seqZeta` and
`monicTraceSum`. -/
theorem polyMixedLSeries_eq_seqZeta (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (g : F[X]) :
    polyMixedLSeries χ ψ g = PowerSeries.seqZeta (monicTraceSum (polyMixedWeight χ ψ g)) :=
  monicLSeries_eq_seqZeta (polyMixedWeight_one χ ψ g)
    (fun _ _ hm₁ hm₂ ↦ polyMixedWeight_mul χ ψ g hm₁ hm₂)

private def polyFinSplitZero {n : ℕ} (h0 : 0 < n) :
    F × ({i : Fin n // i ≠ ⟨0, h0⟩} → F) ≃ (Fin n → F) where
  toFun p i := if h : i = ⟨0, h0⟩ then p.1 else p.2 ⟨i, h⟩
  invFun c := (c ⟨0, h0⟩, fun i ↦ c i.val)
  left_inv p := Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ by simp [hi])
  right_inv c := funext fun i ↦ by dsimp only; split_ifs with h <;> [rw [h]; rfl]

/-- **Polynomiality of `polyMixedLSeries`**: for $\chi \ne 1$ and $n > \deg g$, the $n$-th
coefficient of `polyMixedLSeries χ ψ g` vanishes. -/
theorem coeff_polyMixedLSeries_eq_zero {χ : MulChar F ℂ} (hχ : χ ≠ 1) (ψ : AddChar F ℂ)
    (g : F[X]) {n : ℕ} (hn : g.natDegree < n) :
    PowerSeries.coeff n (polyMixedLSeries χ ψ g) = 0 := by
  classical
  have h0 : 0 < n := by omega
  rw [polyMixedLSeries_def, coeff_monicLSeries, monicPolys_eq_image_mkMonic,
    sum_image fun _ _ _ _ h ↦ mkMonic_injective n h,
    ← Equiv.sum_comp (polyFinSplitZero h0), Fintype.sum_prod_type_right]
  refine sum_eq_zero fun r _ ↦ ?_
  set base : F[X] := mkMonic n (polyFinSplitZero h0 (0, r))
  have hc_hi : ∀ (a : F) (i : ℕ), 1 ≤ i →
      (mkMonic n (polyFinSplitZero h0 (a, r))).coeff i = base.coeff i := fun a i hi ↦ by
    rw [coeff_mkMonic, coeff_mkMonic]
    split_ifs with hin heq
    · have hne : (⟨i, hin⟩ : Fin n) ≠ ⟨0, h0⟩ := fun h ↦ by
        simp only [Fin.ext_iff] at h; omega
      simp [polyFinSplitZero, hne]
    · rfl
    · rfl
  have hc0 : ∀ a : F, (mkMonic n (polyFinSplitZero h0 (a, r))).coeff 0 = a := fun a ↦ by
    rw [coeff_mkMonic, dite_eq_left h0]; simp [polyFinSplitZero]
  have htr : ∀ a : F,
      (∑ i ∈ range (g.natDegree + 1),
        g.coeff i * polyTracePowerSum (mkMonic n (polyFinSplitZero h0 (a, r))) i) =
      ∑ i ∈ range (g.natDegree + 1), g.coeff i * polyTracePowerSum base i := fun a ↦ by
    refine sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < (mkMonic n (polyFinSplitZero h0 (a, r))).natDegree := by
      rw [mkMonic_natDegree]; have := mem_range.mp hi; omega
    rw [polyTracePowerSum_congr_of_lt (mkMonic_monic _) (mkMonic_monic _)
      (by simp only [mkMonic_natDegree]) (hc_hi a) hi_lt]
  set C_fac : ℂ := χ ((-1 : F) ^ n) *
    (ψ (∑ i ∈ range (g.natDegree + 1), g.coeff i * polyTracePowerSum base i) : ℂ)
  have hsum : (∑ a : F, polyMixedWeight χ ψ g (mkMonic n (polyFinSplitZero h0 (a, r)))) =
      C_fac * ∑ a : F, χ a := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [polyMixedWeight_def, hc0, mkMonic_natDegree, htr]
    rcases eq_or_ne a 0 with rfl | ha
    · rw [ite_eq_left rfl, MulChar.map_zero, mul_zero]
    · rw [ite_eq_right ha, map_mul]; ring
  rw [hsum, MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]

/-- Truncated polynomial $P_{\chi, \psi, g, B} \in \mathbb{C}[X]$. -/
@[expose] noncomputable def polyMixedLPoly (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (g : F[X])
    (degBound : ℕ) : ℂ[X] :=
  ∑ i ∈ range (degBound + 1), monomial i (PowerSeries.coeff i (polyMixedLSeries χ ψ g))

theorem polyMixedLPoly_def (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (g : F[X]) (degBound : ℕ) :
    polyMixedLPoly χ ψ g degBound =
      ∑ i ∈ range (degBound + 1), monomial i (PowerSeries.coeff i (polyMixedLSeries χ ψ g)) :=
  rfl

@[simp]
theorem coeff_polyMixedLPoly (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (g : F[X])
    (degBound k : ℕ) :
    (polyMixedLPoly χ ψ g degBound).coeff k =
      if k ≤ degBound then PowerSeries.coeff k (polyMixedLSeries χ ψ g) else 0 := by
  simp only [polyMixedLPoly_def, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq, mem_range,
    Nat.lt_succ_iff]

/-- Degree bound for the truncated polynomial `polyMixedLPoly χ ψ g degBound`. -/
theorem natDegree_polyMixedLPoly_le (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (g : F[X])
    (degBound : ℕ) : (polyMixedLPoly χ ψ g degBound).natDegree ≤ degBound :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by rw [coeff_polyMixedLPoly]; simp [not_le.mpr hk]

/-- Constant coefficient of `polyMixedLPoly χ ψ g degBound` equals `1`. -/
theorem coeff_zero_polyMixedLPoly (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (g : F[X])
    (degBound : ℕ) :
    (polyMixedLPoly χ ψ g degBound).coeff 0 = 1 := by
  rw [coeff_polyMixedLPoly, ite_eq_left (Nat.zero_le _), coeff_zero_polyMixedLSeries]

/-- Exact power-series equality `((polyMixedLPoly χ ψ g g.natDegree : ℂ[X]) : PowerSeries ℂ) =
polyMixedLSeries χ ψ g` when `χ ≠ 1`. -/
theorem coe_polyMixedLPoly_eq {χ : MulChar F ℂ} (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (g : F[X]) :
    ((polyMixedLPoly χ ψ g g.natDegree : ℂ[X]) : PowerSeries ℂ) = polyMixedLSeries χ ψ g := by
  ext n
  rw [coeff_coe, coeff_polyMixedLPoly]
  split_ifs with hle
  · rfl
  · exact (coeff_polyMixedLSeries_eq_zero hχ ψ g (not_le.mp hle)).symm

end PolyMixedLSeries

end ExponentialSum
