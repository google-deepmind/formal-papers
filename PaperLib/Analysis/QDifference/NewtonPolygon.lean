module

public import PaperLib.Analysis.QDifference.Operator
public import TauCeti.Algebra.OreExtension.Degree
public import TauCeti.NumberTheory.NewtonPolygon.Mul

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Newton Polygons and Integer Slopes for $q$-Difference Operators

Newton-polygon theory for skew-polynomial rings `TauCeti.OreExtension σ 0` equipped with a
$\sigma$-invariant real additive valuation, specialized to formal and convergent $q$-difference
operators `QDifference.LaurentOp` and `QDifference.ConvergentOp` under `LaurentSeries.realAddVal`:

1. **Twisted multiplication coefficients (`OreExtension.coeff_mul_eq_sum_antidiagonal`)**: explicit
   expansion $(p q)_n = \sum_{i+j=n} p_i \sigma^i(q_j)$ in `OreExtension σ 0`.
2. **Associated polynomial and Ore Newton polygon (`OreExtension.toPolynomial`,
   `QDifference.oreNewtonPolygon`, `QDifference.oreNewtonSlopes`)**: Minkowski-sum multiplicativity
   `oreNewtonPolygon_mul` and slope-multiset additivity `oreNewtonSlopes_mul` whenever the twist
   $\sigma$ preserves the additive valuation $v$.
3. **$q$-Difference Newton polygons and $K^+$ (`QDifference.newtonPolygon`,
   `QDifference.newtonSlopes`, `QDifference.positiveIntSlopeSet`,
   `QDifference.positiveIntSlopes`)**: multiplicativity of slopes under products, preservation under
   left/right multiplication by nonvanishing Laurent or convergent units, exact slopes of order-$1$
   factors $a \sigma_q \pm b$, and the strictly increasing positive integer slope list
   $\vec k = (k_1 < \dots < k_m)$ from $K^+ = \mathbb{Z}_{>0} \cap \{\kappa_j\}$.
4. **Positive and negative witnesses**: explicit computation of slopes `[1, 2]` on
   $(x \sigma_q + 1)(x^2 \sigma_q - 1)$ and empty slopes on constant operators.

## Main declarations

* `TauCeti.OreExtension.toPolynomial`, `TauCeti.OreExtension.coeff_mul_eq_sum_antidiagonal`:
  coefficient-preserving polynomial projection and twisted product formula in `OreExtension σ 0`.
* `QDifference.oreNewtonPolygon`, `QDifference.oreNewtonSlopes`,
  `QDifference.oreNewtonPolygon_mul`, `QDifference.oreNewtonSlopes_mul`: Minkowski-sum and
  slope-additivity theorems for valuation-preserving Ore extensions.
* `QDifference.newtonPolygon`, `QDifference.newtonSlopes`,
  `QDifference.positiveIntSlopeSet`, `QDifference.positiveIntSlopes`: Newton polygons, slope
  multisets, and sorted positive integer slope levels $K^+$ for $q$-difference operators.
* `QDifference.newtonSlopes_C_mul_X_sub_C`, `QDifference.newtonSlopes_C_mul_X_add_C`,
  `QDifference.newtonSlopes_list_prod`, `QDifference.mem_positiveIntSlopes_list_prod`: exact slope
  computations on factored operators.

## References

* Changgui Zhang, *On the positive powers of $q$-analogs of Euler series*, arXiv:2107.03536
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open TauCeti
open scoped LaurentSeries PowerSeries

namespace TauCeti.OreExtension

section PolynomialProjection

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- Polynomial over `R` having the same left coefficients as an Ore polynomial. -/
noncomputable def toPolynomial (p : OreExtension σ δ) : Polynomial R :=
  ∑ n ∈ p.toFinsupp.support, Polynomial.monomial n (p.coeff n)

theorem toPolynomial_def (p : OreExtension σ δ) :
    p.toPolynomial = ∑ n ∈ p.toFinsupp.support, Polynomial.monomial n (p.coeff n) :=
  rfl

@[simp]
theorem coeff_toPolynomial (p : OreExtension σ δ) (n : ℕ) :
    p.toPolynomial.coeff n = p.coeff n := by
  rw [toPolynomial_def, Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ p.toFinsupp.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hm
      simp [Polynomial.coeff_monomial, hm]
    · intro h
      exact (h hn).elim
  · rw [Finset.sum_eq_zero]
    · have hc : p.coeff n = 0 := by simpa [coeff_def] using Finsupp.notMem_support_iff.mp hn
      exact hc.symm
    · intro m hm
      have hmn : m ≠ n := fun h ↦ hn (h ▸ hm)
      simp [Polynomial.coeff_monomial, hmn]

@[simp]
theorem toPolynomial_zero : (0 : OreExtension σ δ).toPolynomial = 0 := by
  ext n; simp

@[simp]
theorem toPolynomial_C (a : R) : (C (σ := σ) (δ := δ) a).toPolynomial = Polynomial.C a := by
  ext n; simp [Polynomial.coeff_C]

@[simp]
theorem toPolynomial_X : (X (σ := σ) (δ := δ)).toPolynomial = Polynomial.X := by
  ext n; simp [Polynomial.coeff_X]

@[simp]
theorem toPolynomial_one : (1 : OreExtension σ δ).toPolynomial = 1 := by
  rw [← C_one, toPolynomial_C, map_one]

@[simp]
theorem toPolynomial_add (p q : OreExtension σ δ) :
    (p + q).toPolynomial = p.toPolynomial + q.toPolynomial := by
  ext n; simp

@[simp]
theorem toPolynomial_monomial (m : ℕ) (a : R) :
    (monomial (σ := σ) (δ := δ) m a).toPolynomial = Polynomial.monomial m a := by
  ext n
  rw [coeff_toPolynomial, coeff_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

theorem toPolynomial_injective :
    Function.Injective (toPolynomial (σ := σ) (δ := δ)) := by
  intro p q h
  ext n
  have h1 := congrArg (fun P : Polynomial R ↦ P.coeff n) h
  simpa using h1

@[simp]
theorem natDegree_toPolynomial (p : OreExtension σ δ) :
    p.toPolynomial.natDegree = p.natDegree := by
  by_cases hp : p = 0
  · subst hp; simp
  refine le_antisymm ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [coeff_toPolynomial]
    exact coeff_eq_zero_of_natDegree_lt hn
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_toPolynomial, ← leadingCoeff_def]
    exact leadingCoeff_eq_zero.not.mpr hp

end PolynomialProjection

section RingProjection

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

@[simp]
theorem toPolynomial_neg (p : OreExtension σ δ) : (-p).toPolynomial = -p.toPolynomial := by
  ext n; simp

@[simp]
theorem toPolynomial_sub (p q : OreExtension σ δ) :
    (p - q).toPolynomial = p.toPolynomial - q.toPolynomial := by
  ext n; simp

end RingProjection

section ShiftCoeffMul

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- Coefficient of degree `n` in `X ^ m * q` inside a pure-shift Ore extension `OreExtension σ 0`.
-/
theorem coeff_X_pow_mul (q : OreExtension σ 0) (m n : ℕ) :
    coeff (X ^ m * q) n = if m ≤ n then (σ^[m]) (coeff q (n - m)) else 0 := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero =>
      rw [coeff_X_mul_zero, SigmaDerivation.coe_zero, Pi.zero_apply]
      simp
    | succ n =>
      rw [coeff_X_mul_succ, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero, ih n]
      by_cases h : m ≤ n
      · rw [ite_eq_left h, ite_eq_left (Nat.succ_le_succ h), Nat.succ_sub_succ_eq_sub,
          Function.iterate_succ_apply']
      · rw [ite_eq_right h, ite_eq_right (fun hs ↦ h (Nat.le_of_succ_le_succ hs)), map_zero]

/-- Twisted multiplication formula in `OreExtension σ 0`:
`(p * q)_n = ∑_{i+j=n} p_i * σ^i(q_j)`. -/
theorem coeff_mul_eq_sum_antidiagonal (p q : OreExtension σ 0) (n : ℕ) :
    coeff (p * q) n =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p x.1 * (σ^[x.1]) (coeff q x.2) := by
  induction p using induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    rw [add_mul, coeff_add, ih, ← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul]
    simp only [coeff_add, add_mul, Finset.sum_add_distrib]
    congr 1
    symm
    by_cases hm : m ≤ n
    · refine (Finset.sum_eq_single (m, n - m) ?_ ?_).trans ?_
      · intro x hx hne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hx1 : m ≠ x.1 := fun h ↦ hne (Prod.ext h.symm (by omega))
        rw [C_mul_X_pow_eq_monomial, coeff_monomial, ite_eq_right hx1, zero_mul]
      · intro hmem
        exact (hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
      · rw [C_mul_X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl, ite_eq_left hm]
    · rw [ite_eq_right hm, mul_zero]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hx1 : m ≠ x.1 := by omega
      rw [C_mul_X_pow_eq_monomial, coeff_monomial, ite_eq_right hx1, zero_mul]

end ShiftCoeffMul

end TauCeti.OreExtension

namespace QDifference

section GeneralOre

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}
  {δ : SigmaDerivation σ}

/-- Newton polygon of an Ore polynomial with respect to a real additive valuation `v`, defined as
the lower convex envelope of `n ↦ v (L.coeff n)`. -/
noncomputable def oreNewtonPolygon (v : AddValuation R (WithTop ℝ)) (L : OreExtension σ δ) :
    ℕ → WithTop ℝ :=
  (OreExtension.toPolynomial L).newtonPolygon v

theorem oreNewtonPolygon_def (v : AddValuation R (WithTop ℝ)) (L : OreExtension σ δ) :
    oreNewtonPolygon v L = (OreExtension.toPolynomial L).newtonPolygon v :=
  rfl

/-- Finite slope multiset of the Newton polygon of an Ore polynomial with respect to `v`. -/
noncomputable def oreNewtonSlopes (v : AddValuation R (WithTop ℝ)) (L : OreExtension σ δ) :
    Multiset ℝ :=
  (OreExtension.toPolynomial L).newtonSlopes v

theorem oreNewtonSlopes_def (v : AddValuation R (WithTop ℝ)) (L : OreExtension σ δ) :
    oreNewtonSlopes v L = (OreExtension.toPolynomial L).newtonSlopes v :=
  rfl

@[simp]
theorem oreNewtonPolygon_zero (v : AddValuation R (WithTop ℝ)) :
    oreNewtonPolygon v (0 : OreExtension σ δ) = ⊤ := by
  simp [oreNewtonPolygon_def]

@[simp]
theorem oreNewtonSlopes_zero (v : AddValuation R (WithTop ℝ)) :
    oreNewtonSlopes v (0 : OreExtension σ δ) = 0 := by
  simp [oreNewtonSlopes_def]

@[simp]
theorem oreNewtonSlopes_C (v : AddValuation R (WithTop ℝ)) (a : R) :
    oreNewtonSlopes v (OreExtension.C (σ := σ) (δ := δ) a) = 0 := by
  simp [oreNewtonSlopes_def]

@[simp]
theorem oreNewtonSlopes_one (v : AddValuation R (WithTop ℝ)) :
    oreNewtonSlopes v (1 : OreExtension σ δ) = 0 := by
  rw [oreNewtonSlopes_def, OreExtension.toPolynomial_one, ← Polynomial.C_1,
    Polynomial.newtonSlopes_C]

@[simp]
theorem oreNewtonSlopes_monomial (v : AddValuation R (WithTop ℝ)) (m : ℕ) (a : R) :
    oreNewtonSlopes v (OreExtension.monomial (σ := σ) (δ := δ) m a) = 0 := by
  simp [oreNewtonSlopes_def]

@[simp]
theorem oreNewtonSlopes_neg (v : AddValuation R (WithTop ℝ)) (L : OreExtension σ δ) :
    oreNewtonSlopes v (-L) = oreNewtonSlopes v L := by
  rw [oreNewtonSlopes_def, oreNewtonSlopes_def, OreExtension.toPolynomial_neg]
  exact Polynomial.newtonSlopes_congr (Polynomial.newtonPolygon_neg _ v)

theorem oreNewtonPolygon_ne_top_of_ne_zero {v : AddValuation R (WithTop ℝ)}
    (hv : ∀ x, v x = ⊤ → x = 0) {L : OreExtension σ δ} (hL : L ≠ 0) :
    oreNewtonPolygon v L ≠ ⊤ :=
  Polynomial.newtonPolygon_ne_top_of_ne_zero hv
    (fun h ↦ hL (OreExtension.toPolynomial_injective (by simpa using h)))

theorem oreNewtonSlopes_C_mul_X_sub_C (v : AddValuation R (WithTop ℝ)) {a b : R}
    (ha : v a ≠ ⊤) (hb : v b ≠ ⊤) :
    oreNewtonSlopes v (OreExtension.C (σ := σ) (δ := δ) a * OreExtension.X - OreExtension.C b) =
      {(v a).untop₀ - (v b).untop₀} := by
  let P : Polynomial R :=
    (OreExtension.C (σ := σ) (δ := δ) a * OreExtension.X - OreExtension.C b).toPolynomial
  have hP0 : P.coeff 0 = -b := by
    simp [P]
  have hP1 : P.coeff 1 = a := by
    simp [P]
  have hPn (n : ℕ) : P.coeff (n + 2) = 0 := by
    simp [P]
  let d : FiniteSlopeData ℝ :=
    ⟨0, (v b).untop₀, 1, fun _ ↦ (v a).untop₀ - (v b).untop₀, monotone_const⟩
  have hd : d.heights = P.newtonPolygon v := by
    have ha_eq : (fun n ↦ v (P.coeff n)) = d.heights := by
      funext n
      rcases n with _ | _ | n
      · rw [hP0, AddValuation.map_neg]
        simp [d, FiniteSlopeData.heights_def, prefixSum_zero, WithTop.coe_untop₀_of_ne_top hb]
      · rw [hP1]
        simp [d, FiniteSlopeData.heights_def, prefixSum_succ, prefixSum_zero,
          WithTop.coe_untop₀_of_ne_top ha]
      · rw [hPn n, v.map_zero]
        simp [d, FiniteSlopeData.heights_def]
    rw [Polynomial.newtonPolygon_def, ha_eq, d.isConvexSeq_heights.lowerConvexEnvelope_eq]
  rw [oreNewtonSlopes_def, Polynomial.newtonSlopes_eq_slopeMultiset hd,
    FiniteSlopeData.slopeMultiset_def]
  simp [d]

theorem oreNewtonSlopes_C_mul_X_add_C (v : AddValuation R (WithTop ℝ)) {a b : R}
    (ha : v a ≠ ⊤) (hb : v b ≠ ⊤) :
    oreNewtonSlopes v (OreExtension.C (σ := σ) (δ := δ) a * OreExtension.X + OreExtension.C b) =
      {(v a).untop₀ - (v b).untop₀} := by
  have hsub :
      (OreExtension.C (σ := σ) (δ := δ) a * OreExtension.X + OreExtension.C b) =
        OreExtension.C a * OreExtension.X - OreExtension.C (-b) := by
    rw [map_neg, sub_neg_eq_add]
  have hnb : v (-b) ≠ ⊤ := by simpa using hb
  rw [hsub, oreNewtonSlopes_C_mul_X_sub_C v ha hnb, AddValuation.map_neg]

end GeneralOre

section ShiftMul

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}

private lemma addValuation_iterate_eq (v : AddValuation R (WithTop ℝ))
    (hvσ : ∀ a, v (σ a) = v a) (m : ℕ) (a : R) :
    v ((σ^[m]) a) = v a := by
  induction m generalizing a with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', hvσ, ih]

private lemma minkowskiSum_le_addValuation_coeff_mul (v : AddValuation R (WithTop ℝ))
    (hvσ : ∀ a, v (σ a) = v a) (p q : OreExtension σ 0) (n : ℕ) :
    minkowskiSum (fun n ↦ v (p.coeff n)) (fun n ↦ v (q.coeff n)) n ≤ v ((p * q).coeff n) := by
  rw [OreExtension.coeff_mul_eq_sum_antidiagonal]
  refine AddValuation.map_le_sum v fun x hx ↦ ?_
  rw [AddValuation.map_mul, addValuation_iterate_eq v hvσ]
  exact minkowskiSum_le_add_of_add_eq (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)

private lemma addValuation_coeff_mul_eq_add_of_isLeast (v : AddValuation R (WithTop ℝ))
    (hvσ : ∀ a, v (σ a) = v a) {p q : OreExtension σ 0} {s₀ c d : ℝ} {i j : ℕ}
    (hp : IsSupportingLine (fun n ↦ v (p.coeff n)) s₀ c)
    (hi : IsLeast (supportingFace (fun n ↦ v (p.coeff n)) s₀ c) i)
    (hq : IsSupportingLine (fun n ↦ v (q.coeff n)) s₀ d)
    (hj : IsLeast (supportingFace (fun n ↦ v (q.coeff n)) s₀ d) j) :
    v ((p * q).coeff (i + j)) = v (p.coeff i) + v (q.coeff j) := by
  have hi1 := mem_supportingFace.mp hi.1
  have hj1 := mem_supportingFace.mp hj.1
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [OreExtension.coeff_mul_eq_sum_antidiagonal, ← Finset.add_sum_erase _ _ hmem,
    ← addValuation_iterate_eq v hvσ i (q.coeff j), ← AddValuation.map_mul]
  refine AddValuation.map_add_eq_of_lt_left v ?_
  rw [AddValuation.map_mul, addValuation_iterate_eq v hvσ, hi1, hj1, ← WithTop.coe_add]
  refine AddValuation.map_lt_sum v WithTop.coe_ne_top fun x hx ↦ ?_
  obtain ⟨hxij, hx⟩ := Finset.mem_erase.mp hx
  have hpq := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hxp : x.1 ≠ i := fun h ↦ hxij (Prod.ext h (by omega))
  have hline : (c + s₀ * i) + (d + s₀ * j) = (c + s₀ * x.1) + (d + s₀ * x.2) := by
    have hcast : (x.1 : ℝ) + x.2 = i + j := by exact_mod_cast hpq
    linear_combination (-s₀) * hcast
  rw [AddValuation.map_mul, addValuation_iterate_eq v hvσ, hline, WithTop.coe_add]
  rcases lt_or_gt_of_ne hxp with hlt | hgt
  · have hslt : ((c + s₀ * x.1 : ℝ) : WithTop ℝ) < v (p.coeff x.1) :=
      (isSupportingLine_iff_forall.mp hp x.1).lt_of_ne fun h ↦ by
        have := hi.2 (mem_supportingFace.mpr h.symm)
        omega
    exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top hslt
      (isSupportingLine_iff_forall.mp hq x.2)
  · have hslt : ((d + s₀ * x.2 : ℝ) : WithTop ℝ) < v (q.coeff x.2) :=
      (isSupportingLine_iff_forall.mp hq x.2).lt_of_ne fun h ↦ by
        have := hj.2 (mem_supportingFace.mpr h.symm)
        omega
    exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top
      (isSupportingLine_iff_forall.mp hp x.1) hslt

private lemma oreNewtonPolygon_mul_of_ne_top (v : AddValuation R (WithTop ℝ))
    (hvσ : ∀ a, v (σ a) = v a) {p q : OreExtension σ 0}
    (hp : oreNewtonPolygon v p ≠ ⊤) (hq : oreNewtonPolygon v q ≠ ⊤) :
    oreNewtonPolygon v (p * q) = minkowskiSum (oreNewtonPolygon v p) (oreNewtonPolygon v q) := by
  have hge : minkowskiSum (oreNewtonPolygon v p) (oreNewtonPolygon v q) ≤
      oreNewtonPolygon v (p * q) := by
    refine Polynomial.le_newtonPolygon
      ((Polynomial.isConvexSeq_newtonPolygon p.toPolynomial v).minkowskiSum
        (Polynomial.isConvexSeq_newtonPolygon q.toPolynomial v)) fun n ↦ ?_
    rw [OreExtension.coeff_toPolynomial]
    have hm := minkowskiSum_mono (Polynomial.newtonPolygon_le p.toPolynomial v)
      (Polynomial.newtonPolygon_le q.toPolynomial v) n
    have hcoeff_p : (fun i ↦ v (p.toPolynomial.coeff i)) = fun i ↦ v (p.coeff i) := by
      funext i; rw [OreExtension.coeff_toPolynomial]
    have hcoeff_q : (fun i ↦ v (q.toPolynomial.coeff i)) = fun i ↦ v (q.coeff i) := by
      funext i; rw [OreExtension.coeff_toPolynomial]
    rw [hcoeff_p, hcoeff_q] at hm
    exact hm.trans (minkowskiSum_le_addValuation_coeff_mul v hvσ p q n)
  refine le_antisymm ?_ hge
  rw [oreNewtonPolygon_def,
    (Polynomial.isConvexSeq_newtonPolygon (p * q).toPolynomial v).le_iff_forall_supportingValue_le]
  intro s₀
  have hp_fin : {n | v (p.coeff n) ≠ ⊤}.Finite := by
    simpa only [OreExtension.coeff_toPolynomial] using
      Polynomial.finite_setOf_addValuation_coeff_ne_top p.toPolynomial v
  have hp_ne : {n | v (p.coeff n) ≠ ⊤}.Nonempty := by
    obtain ⟨n, hn⟩ := not_forall.mp
      (mt (Polynomial.newtonPolygon_eq_top_iff p.toPolynomial v).mpr hp)
    exact ⟨n, by simpa only [Set.mem_ofPred_eq, OreExtension.coeff_toPolynomial] using hn⟩
  have hq_fin : {n | v (q.coeff n) ≠ ⊤}.Finite := by
    simpa only [OreExtension.coeff_toPolynomial] using
      Polynomial.finite_setOf_addValuation_coeff_ne_top q.toPolynomial v
  have hq_ne : {n | v (q.coeff n) ≠ ⊤}.Nonempty := by
    obtain ⟨n, hn⟩ := not_forall.mp
      (mt (Polynomial.newtonPolygon_eq_top_iff q.toPolynomial v).mpr hq)
    exact ⟨n, by simpa only [Set.mem_ofPred_eq, OreExtension.coeff_toPolynomial] using hn⟩
  obtain ⟨c, i, hc, hi⟩ := exists_isSupportingLine_isLeast_supportingFace hp_fin hp_ne s₀
  obtain ⟨d, j, hd, hj⟩ := exists_isSupportingLine_isLeast_supportingFace hq_fin hq_ne s₀
  have hline : IsSupportingLine (fun n ↦ v ((p * q).coeff n)) s₀ (c + d) :=
    isSupportingLine_iff_forall.mpr fun n ↦
      (isSupportingLine_iff_forall.mp (hc.minkowskiSum hd) n).trans
        (minkowskiSum_le_addValuation_coeff_mul v hvσ p q n)
  have hmem : i + j ∈ supportingFace (fun n ↦ v ((p * q).coeff n)) s₀ (c + d) := by
    have hkey := addValuation_coeff_mul_eq_add_of_isLeast v hvσ hc hi hd hj
    have hi1 := mem_supportingFace.mp hi.1
    have hj1 := mem_supportingFace.mp hj.1
    rw [mem_supportingFace, hkey, hi1, hj1, ← WithTop.coe_add, WithTop.coe_eq_coe, Nat.cast_add]
    ring
  have hsv_coeff : supportingValue (fun n ↦ v ((p * q).coeff n)) s₀ =
      supportingValue (fun n ↦ v (p.coeff n)) s₀ + supportingValue (fun n ↦ v (q.coeff n)) s₀ := by
    rw [supportingValue_eq_coe_of_mem_supportingFace hline hmem,
      supportingValue_eq_coe_of_mem_supportingFace hc hi.1,
      supportingValue_eq_coe_of_mem_supportingFace hd hj.1, EReal.coe_add]
  have hsv_poly (r : OreExtension σ 0) :
      supportingValue (oreNewtonPolygon v r) s₀ = supportingValue (fun n ↦ v (r.coeff n)) s₀ := by
    have h := congrFun (Polynomial.supportingValue_newtonPolygon r.toPolynomial v) s₀
    simpa only [oreNewtonPolygon_def, OreExtension.coeff_toPolynomial] using h
  rw [← oreNewtonPolygon_def v (p * q), supportingValue_minkowskiSum hp hq, hsv_poly (p * q),
    hsv_poly p, hsv_poly q]
  exact hsv_coeff.le

/-- **Minkowski-sum theorem for Ore extensions**: when `σ` preserves `v`, the Newton polygon of
`p * q` in `OreExtension σ 0` is the Minkowski sum of the Newton polygons of `p` and `q`. -/
theorem oreNewtonPolygon_mul (v : AddValuation R (WithTop ℝ)) (hvσ : ∀ a, v (σ a) = v a)
    (p q : OreExtension σ 0) :
    oreNewtonPolygon v (p * q) = minkowskiSum (oreNewtonPolygon v p) (oreNewtonPolygon v q) := by
  by_cases hp : oreNewtonPolygon v p = ⊤
  · have hp_all : ∀ n, v (p.coeff n) = ⊤ := by
      simpa only [OreExtension.coeff_toPolynomial] using
        (Polynomial.newtonPolygon_eq_top_iff p.toPolynomial v).mp hp
    have hpq_all : ∀ n, v ((p * q).coeff n) = ⊤ := fun n ↦ by
      rw [OreExtension.coeff_mul_eq_sum_antidiagonal]
      refine top_le_iff.mp (AddValuation.map_le_sum v (g := ⊤) fun x _ ↦ ?_)
      rw [AddValuation.map_mul, hp_all, top_add]
    have hpq : oreNewtonPolygon v (p * q) = ⊤ :=
      (Polynomial.newtonPolygon_eq_top_iff (p * q).toPolynomial v).mpr
        (by simpa only [OreExtension.coeff_toPolynomial] using hpq_all)
    rw [hp, hpq, top_minkowskiSum]
  · by_cases hq : oreNewtonPolygon v q = ⊤
    · have hq_all : ∀ n, v (q.coeff n) = ⊤ := by
        simpa only [OreExtension.coeff_toPolynomial] using
          (Polynomial.newtonPolygon_eq_top_iff q.toPolynomial v).mp hq
      have hpq_all : ∀ n, v ((p * q).coeff n) = ⊤ := fun n ↦ by
        rw [OreExtension.coeff_mul_eq_sum_antidiagonal]
        refine top_le_iff.mp (AddValuation.map_le_sum v (g := ⊤) fun x _ ↦ ?_)
        rw [AddValuation.map_mul, addValuation_iterate_eq v hvσ, hq_all, add_top]
      have hpq : oreNewtonPolygon v (p * q) = ⊤ :=
        (Polynomial.newtonPolygon_eq_top_iff (p * q).toPolynomial v).mpr
          (by simpa only [OreExtension.coeff_toPolynomial] using hpq_all)
      rw [hq, hpq, minkowskiSum_top]
    · exact oreNewtonPolygon_mul_of_ne_top v hvσ hp hq

/-- **Additivity of Newton slopes in `OreExtension σ 0`**: when `σ` preserves `v` and both factors
have nonempty Newton polygons, the finite slope multiset of `p * q` is the sum of the slope
multisets of `p` and `q`. -/
theorem oreNewtonSlopes_mul (v : AddValuation R (WithTop ℝ)) (hvσ : ∀ a, v (σ a) = v a)
    {p q : OreExtension σ 0} (hp : oreNewtonPolygon v p ≠ ⊤) (hq : oreNewtonPolygon v q ≠ ⊤) :
    oreNewtonSlopes v (p * q) = oreNewtonSlopes v p + oreNewtonSlopes v q := by
  obtain ⟨d₁, hd₁⟩ :=
    (Polynomial.exists_finiteSlopeData_heights_eq_iff p.toPolynomial v).mpr hp
  obtain ⟨d₂, hd₂⟩ :=
    (Polynomial.exists_finiteSlopeData_heights_eq_iff q.toPolynomial v).mpr hq
  rw [oreNewtonSlopes_def, oreNewtonSlopes_def, oreNewtonSlopes_def,
    Polynomial.newtonSlopes_eq_slopeMultiset hd₁, Polynomial.newtonSlopes_eq_slopeMultiset hd₂,
    ← FiniteSlopeData.slopeMultiset_minkowskiSum]
  refine Polynomial.newtonSlopes_eq_slopeMultiset ?_
  rw [FiniteSlopeData.heights_minkowskiSum, hd₁, hd₂]
  exact (oreNewtonPolygon_mul v hvσ p q).symm

theorem oreNewtonPolygon_ne_top_mul (v : AddValuation R (WithTop ℝ)) (hvσ : ∀ a, v (σ a) = v a)
    {p q : OreExtension σ 0} (hp : oreNewtonPolygon v p ≠ ⊤) (hq : oreNewtonPolygon v q ≠ ⊤) :
    oreNewtonPolygon v (p * q) ≠ ⊤ := by
  rw [oreNewtonPolygon_mul v hvσ p q]
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hp
  obtain ⟨n, hn⟩ := Function.ne_iff.mp hq
  intro htop
  exact (minkowskiSum_ne_top_iff.mpr ⟨m, n, rfl, hm, hn⟩) (congrFun htop (m + n))

private lemma oreNewtonSlopes_eq_zero_of_newtonPolygon_eq_top (v : AddValuation R (WithTop ℝ))
    {p : OreExtension σ 0} (hp : oreNewtonPolygon v p = ⊤) :
    oreNewtonSlopes v p = 0 := by
  rw [oreNewtonSlopes_def, Polynomial.newtonSlopes_def, Multiset.map_eq_zero,
    Finset.val_eq_zero, Set.Finite.toFinset_eq_empty]
  ext n
  simp only [mem_finiteEdges, ne_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ h
  exact h (congrFun hp _)

theorem oreNewtonSlopes_C_mul (v : AddValuation R (WithTop ℝ)) (hvσ : ∀ a, v (σ a) = v a)
    {c : R} (hc : v c ≠ ⊤) (p : OreExtension σ 0) :
    oreNewtonSlopes v (OreExtension.C c * p) = oreNewtonSlopes v p := by
  by_cases hp : oreNewtonPolygon v p = ⊤
  · have hcp : oreNewtonPolygon v (OreExtension.C c * p) = ⊤ := by
      rw [oreNewtonPolygon_mul v hvσ, hp, minkowskiSum_top]
    rw [oreNewtonSlopes_eq_zero_of_newtonPolygon_eq_top v hp,
      oreNewtonSlopes_eq_zero_of_newtonPolygon_eq_top v hcp]
  · have hcp : oreNewtonPolygon v (OreExtension.C (σ := σ) (δ := 0) c) ≠ ⊤ := by
      intro htop
      have h0 := (Polynomial.newtonPolygon_eq_top_iff
        (OreExtension.C (σ := σ) (δ := 0) c).toPolynomial v).mp htop 0
      rw [OreExtension.coeff_toPolynomial, OreExtension.coeff_C, ite_eq_left rfl] at h0
      exact hc h0
    rw [oreNewtonSlopes_mul v hvσ hcp hp, oreNewtonSlopes_C, zero_add]

theorem oreNewtonSlopes_mul_C (v : AddValuation R (WithTop ℝ)) (hvσ : ∀ a, v (σ a) = v a)
    {c : R} (hc : v c ≠ ⊤) (p : OreExtension σ 0) :
    oreNewtonSlopes v (p * OreExtension.C c) = oreNewtonSlopes v p := by
  by_cases hp : oreNewtonPolygon v p = ⊤
  · have hpc : oreNewtonPolygon v (p * OreExtension.C c) = ⊤ := by
      rw [oreNewtonPolygon_mul v hvσ, hp, top_minkowskiSum]
    rw [oreNewtonSlopes_eq_zero_of_newtonPolygon_eq_top v hp,
      oreNewtonSlopes_eq_zero_of_newtonPolygon_eq_top v hpc]
  · have hcp : oreNewtonPolygon v (OreExtension.C (σ := σ) (δ := 0) c) ≠ ⊤ := by
      intro htop
      have h0 := (Polynomial.newtonPolygon_eq_top_iff
        (OreExtension.C (σ := σ) (δ := 0) c).toPolynomial v).mp htop 0
      rw [OreExtension.coeff_toPolynomial, OreExtension.coeff_C, ite_eq_left rfl] at h0
      exact hc h0
    rw [oreNewtonSlopes_mul v hvσ hp hcp, oreNewtonSlopes_C, add_zero]

theorem oreNewtonPolygon_ne_top_list_prod (v : AddValuation R (WithTop ℝ))
    (hvσ : ∀ a, v (σ a) = v a) (L : List (OreExtension σ 0))
    (hL : ∀ p ∈ L, oreNewtonPolygon v p ≠ ⊤) :
    oreNewtonPolygon v L.prod ≠ ⊤ := by
  induction L with
  | nil =>
    rw [List.prod_nil]
    intro htop
    have h0 := (Polynomial.newtonPolygon_eq_top_iff
      (1 : OreExtension σ 0).toPolynomial v).mp htop 0
    simp at h0
  | cons p ps ih =>
    rw [List.prod_cons]
    exact oreNewtonPolygon_ne_top_mul v hvσ (hL p (List.mem_cons_self ..))
      (ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq))

theorem oreNewtonSlopes_list_prod (v : AddValuation R (WithTop ℝ)) (hvσ : ∀ a, v (σ a) = v a)
    (L : List (OreExtension σ 0)) (hL : ∀ p ∈ L, oreNewtonPolygon v p ≠ ⊤) :
    oreNewtonSlopes v L.prod = (L.map (oreNewtonSlopes v)).sum := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons,
      oreNewtonSlopes_mul v hvσ (hL p (List.mem_cons_self ..))
        (oreNewtonPolygon_ne_top_list_prod v hvσ ps fun q hq ↦ hL q (List.mem_cons_of_mem p hq)),
      ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq)]

end ShiftMul

section LaurentQDifference

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ}

/-- Newton polygon of a Laurent $q$-difference operator
$L \in (R\llparenthesis X\rrparenthesis)[\sigma_q]$ using `LaurentSeries.realAddVal R`. -/
noncomputable def newtonPolygon (L : LaurentOp R q) : ℕ → WithTop ℝ :=
  oreNewtonPolygon (LaurentSeries.realAddVal R) L

/-- Finite slope multiset of the Newton polygon of
$L \in (R\llparenthesis X\rrparenthesis)[\sigma_q]$. -/
noncomputable def newtonSlopes (L : LaurentOp R q) : Multiset ℝ :=
  oreNewtonSlopes (LaurentSeries.realAddVal R) L

theorem newtonPolygon_def (L : LaurentOp R q) :
    newtonPolygon L = oreNewtonPolygon (LaurentSeries.realAddVal R) L :=
  rfl

theorem newtonSlopes_def (L : LaurentOp R q) :
    newtonSlopes L = oreNewtonSlopes (LaurentSeries.realAddVal R) L :=
  rfl

private lemma realAddVal_rescale_eq (a : R⸨X⸩) :
    LaurentSeries.realAddVal R (laurentRescaleAlgHom q a) =
      LaurentSeries.realAddVal R a :=
  TauCeti.LaurentSeries.realAddVal_rescale q a

theorem newtonPolygon_ne_top_of_ne_zero {L : LaurentOp R q} (hL : L ≠ 0) :
    newtonPolygon L ≠ ⊤ :=
  oreNewtonPolygon_ne_top_of_ne_zero (fun _ h ↦ LaurentSeries.realAddVal_eq_top_iff.mp h) hL

theorem newtonPolygon_mul (L₁ L₂ : LaurentOp R q) :
    newtonPolygon (L₁ * L₂) = minkowskiSum (newtonPolygon L₁) (newtonPolygon L₂) :=
  oreNewtonPolygon_mul (LaurentSeries.realAddVal R) realAddVal_rescale_eq L₁ L₂

theorem newtonSlopes_mul {L₁ L₂ : LaurentOp R q} (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0) :
    newtonSlopes (L₁ * L₂) = newtonSlopes L₁ + newtonSlopes L₂ :=
  oreNewtonSlopes_mul (LaurentSeries.realAddVal R) realAddVal_rescale_eq
    (newtonPolygon_ne_top_of_ne_zero h₁) (newtonPolygon_ne_top_of_ne_zero h₂)

@[simp]
theorem newtonSlopes_zero : newtonSlopes (0 : LaurentOp R q) = 0 :=
  oreNewtonSlopes_zero _

@[simp]
theorem newtonSlopes_one : newtonSlopes (1 : LaurentOp R q) = 0 :=
  oreNewtonSlopes_one _

@[simp]
theorem newtonSlopes_C (a : R⸨X⸩) : newtonSlopes (OreExtension.C a : LaurentOp R q) = 0 :=
  oreNewtonSlopes_C _ a

theorem newtonSlopes_C_mul {c : R⸨X⸩} (hc : c ≠ 0) (L : LaurentOp R q) :
    newtonSlopes (OreExtension.C c * L) = newtonSlopes L :=
  oreNewtonSlopes_C_mul (LaurentSeries.realAddVal R) realAddVal_rescale_eq
    (fun h ↦ hc (LaurentSeries.realAddVal_eq_top_iff.mp h)) L

theorem newtonSlopes_mul_C {c : R⸨X⸩} (hc : c ≠ 0) (L : LaurentOp R q) :
    newtonSlopes (L * OreExtension.C c) = newtonSlopes L :=
  oreNewtonSlopes_mul_C (LaurentSeries.realAddVal R) realAddVal_rescale_eq
    (fun h ↦ hc (LaurentSeries.realAddVal_eq_top_iff.mp h)) L

theorem newtonSlopes_list_prod (L : List (LaurentOp R q)) (hL : ∀ p ∈ L, p ≠ 0) :
    newtonSlopes L.prod = (L.map newtonSlopes).sum :=
  oreNewtonSlopes_list_prod (LaurentSeries.realAddVal R) realAddVal_rescale_eq L
    fun p hp ↦ newtonPolygon_ne_top_of_ne_zero (hL p hp)

theorem newtonSlopes_C_mul_X_sub_C {a b : R⸨X⸩} (ha : a ≠ 0) (hb : b ≠ 0) :
    newtonSlopes (OreExtension.C a * OreExtension.X - OreExtension.C b : LaurentOp R q) =
      {(a.order : ℝ) - (b.order : ℝ)} := by
  have hva : LaurentSeries.realAddVal R a ≠ ⊤ :=
    fun h ↦ ha (LaurentSeries.realAddVal_eq_top_iff.mp h)
  have hvb : LaurentSeries.realAddVal R b ≠ ⊤ :=
    fun h ↦ hb (LaurentSeries.realAddVal_eq_top_iff.mp h)
  rw [newtonSlopes_def, oreNewtonSlopes_C_mul_X_sub_C (LaurentSeries.realAddVal R) hva hvb,
    LaurentSeries.realAddVal_of_ne_zero ha, LaurentSeries.realAddVal_of_ne_zero hb,
    WithTop.untop₀_coe, WithTop.untop₀_coe]

theorem newtonSlopes_C_mul_X_add_C {a b : R⸨X⸩} (ha : a ≠ 0) (hb : b ≠ 0) :
    newtonSlopes (OreExtension.C a * OreExtension.X + OreExtension.C b : LaurentOp R q) =
      {(a.order : ℝ) - (b.order : ℝ)} := by
  have hva : LaurentSeries.realAddVal R a ≠ ⊤ :=
    fun h ↦ ha (LaurentSeries.realAddVal_eq_top_iff.mp h)
  have hvb : LaurentSeries.realAddVal R b ≠ ⊤ :=
    fun h ↦ hb (LaurentSeries.realAddVal_eq_top_iff.mp h)
  rw [newtonSlopes_def, oreNewtonSlopes_C_mul_X_add_C (LaurentSeries.realAddVal R) hva hvb,
    LaurentSeries.realAddVal_of_ne_zero ha, LaurentSeries.realAddVal_of_ne_zero hb,
    WithTop.untop₀_coe, WithTop.untop₀_coe]

@[simp]
theorem newtonSlopes_single_X_sub_single {r s : ℤ} {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    newtonSlopes (OreExtension.C (HahnSeries.single r a) * OreExtension.X -
        OreExtension.C (HahnSeries.single s b) : LaurentOp R q) =
      {(r : ℝ) - (s : ℝ)} := by
  rw [newtonSlopes_C_mul_X_sub_C (HahnSeries.single_ne_zero ha) (HahnSeries.single_ne_zero hb),
    HahnSeries.order_single ha, HahnSeries.order_single hb]

@[simp]
theorem newtonSlopes_single_X_add_single {r s : ℤ} {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    newtonSlopes (OreExtension.C (HahnSeries.single r a) * OreExtension.X +
        OreExtension.C (HahnSeries.single s b) : LaurentOp R q) =
      {(r : ℝ) - (s : ℝ)} := by
  rw [newtonSlopes_C_mul_X_add_C (HahnSeries.single_ne_zero ha) (HahnSeries.single_ne_zero hb),
    HahnSeries.order_single ha, HahnSeries.order_single hb]

/-- Finite set $K^+ = \mathbb{Z}_{>0} \cap \{\kappa_j\}$ of strictly positive integer slopes of a
$q$-difference operator $L \in (R\llparenthesis X\rrparenthesis)[\sigma_q]$. -/
noncomputable def positiveIntSlopeSet (L : LaurentOp R q) : Finset ℕ+ := by
  classical
  exact (newtonSlopes L).toFinset.preimage (fun k : ℕ+ ↦ ((k : ℕ) : ℝ))
    (Nat.cast_injective.comp PNat.coe_injective).injOn

/-- Strictly increasing list $\vec k = (k_1 < \dots < k_m)$ of strictly positive integer slopes in
$K^+$, empty iff $K^+ = \emptyset$. -/
noncomputable def positiveIntSlopes (L : LaurentOp R q) : List ℕ+ :=
  (positiveIntSlopeSet L).sort (· ≤ ·)

@[simp]
theorem mem_positiveIntSlopeSet_iff {L : LaurentOp R q} {k : ℕ+} :
    k ∈ positiveIntSlopeSet L ↔ (((k : ℕ) : ℝ) ∈ newtonSlopes L) := by
  classical
  rw [positiveIntSlopeSet, Finset.mem_preimage, Multiset.mem_toFinset]

@[simp]
theorem mem_positiveIntSlopes_iff {L : LaurentOp R q} {k : ℕ+} :
    k ∈ positiveIntSlopes L ↔ (((k : ℕ) : ℝ) ∈ newtonSlopes L) := by
  rw [positiveIntSlopes, Finset.mem_sort, mem_positiveIntSlopeSet_iff]

theorem positiveIntSlopes_eq_nil_iff {L : LaurentOp R q} :
    positiveIntSlopes L = [] ↔ positiveIntSlopeSet L = ∅ := by
  constructor
  · intro h
    ext k
    rw [← Finset.mem_sort (· ≤ ·) (s := positiveIntSlopeSet L), ← positiveIntSlopes, h]
    simp
  · intro h
    rw [positiveIntSlopes, h, Finset.sort_empty]

theorem pairwise_lt_positiveIntSlopes (L : LaurentOp R q) :
    (positiveIntSlopes L).Pairwise (· < ·) :=
  (Finset.sortedLT_sort (positiveIntSlopeSet L)).pairwise

@[simp]
theorem positiveIntSlopes_zero : positiveIntSlopes (0 : LaurentOp R q) = [] := by
  rw [positiveIntSlopes_eq_nil_iff]
  ext k; simp

@[simp]
theorem positiveIntSlopes_C (a : R⸨X⸩) :
    positiveIntSlopes (OreExtension.C a : LaurentOp R q) = [] := by
  rw [positiveIntSlopes_eq_nil_iff]
  ext k; simp

theorem positiveIntSlopes_C_mul {c : R⸨X⸩} (hc : c ≠ 0) (L : LaurentOp R q) :
    positiveIntSlopes (OreExtension.C c * L) = positiveIntSlopes L := by
  have hset : positiveIntSlopeSet (OreExtension.C c * L) = positiveIntSlopeSet L := by
    ext k
    rw [mem_positiveIntSlopeSet_iff, mem_positiveIntSlopeSet_iff, newtonSlopes_C_mul hc]
  rw [positiveIntSlopes, positiveIntSlopes, hset]

theorem positiveIntSlopes_mul_C {c : R⸨X⸩} (hc : c ≠ 0) (L : LaurentOp R q) :
    positiveIntSlopes (L * OreExtension.C c) = positiveIntSlopes L := by
  have hset : positiveIntSlopeSet (L * OreExtension.C c) = positiveIntSlopeSet L := by
    ext k
    rw [mem_positiveIntSlopeSet_iff, mem_positiveIntSlopeSet_iff, newtonSlopes_mul_C hc]
  rw [positiveIntSlopes, positiveIntSlopes, hset]

/-- For a list of nonzero operators whose Newton slopes are positive integers, `positiveIntSlopes`
is the strictly sorted deduplication of all factor slopes. -/
theorem mem_positiveIntSlopes_list_prod {L : List (LaurentOp R q)} (hL : ∀ p ∈ L, p ≠ 0)
    {k : ℕ+} :
    k ∈ positiveIntSlopes L.prod ↔ ∃ p ∈ L, ((k : ℕ) : ℝ) ∈ newtonSlopes p := by
  rw [mem_positiveIntSlopes_iff, newtonSlopes_list_prod L hL]
  induction L with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, Multiset.mem_add,
      ih fun r hr ↦ hL r (List.mem_cons_of_mem p hr)]
    simp only [List.mem_cons, exists_eq_or_imp]

end LaurentQDifference

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Positive witness: `(x σ_2 + 1)(x^2 σ_2 - 1)` has Newton slope multiset `{1, 2}` and
positive integer slope list `[1, 2]`. -/
theorem newtonSlopes_orderOne_orderTwo_witness :
    let q : ℂˣ := Units.mk0 2 (by norm_num)
    let L : LaurentOp ℂ q :=
      (OreExtension.C (HahnSeries.single (1 : ℤ) (1 : ℂ)) * OreExtension.X + 1) *
        (OreExtension.C (HahnSeries.single (2 : ℤ) (1 : ℂ)) * OreExtension.X - 1)
    newtonSlopes L = {1, 2} ∧ positiveIntSlopes L = [1, 2] := by
  dsimp only
  set q : ℂˣ := Units.mk0 2 (by norm_num)
  set F₁ : LaurentOp ℂ q :=
    OreExtension.C (HahnSeries.single (1 : ℤ) (1 : ℂ)) * OreExtension.X + 1
  set F₂ : LaurentOp ℂ q :=
    OreExtension.C (HahnSeries.single (2 : ℤ) (1 : ℂ)) * OreExtension.X - 1
  have hF₁ : F₁ ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : LaurentOp ℂ q ↦ p.coeff 0) h
    simp only [F₁, OreExtension.coeff_add, OreExtension.coeff_zero] at h0
    rw [← pow_one (OreExtension.X : LaurentOp ℂ q), OreExtension.C_mul_X_pow_eq_monomial,
      OreExtension.coeff_monomial, ite_eq_right (by omega), zero_add,
      ← OreExtension.C_one, OreExtension.coeff_C, ite_eq_left rfl] at h0
    exact one_ne_zero h0
  have hF₂ : F₂ ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : LaurentOp ℂ q ↦ p.coeff 0) h
    simp only [F₂, OreExtension.coeff_sub, OreExtension.coeff_zero] at h0
    rw [← pow_one (OreExtension.X : LaurentOp ℂ q), OreExtension.C_mul_X_pow_eq_monomial,
      OreExtension.coeff_monomial, ite_eq_right (by omega), zero_sub,
      ← OreExtension.C_one, OreExtension.coeff_C, ite_eq_left rfl] at h0
    exact neg_ne_zero.mpr one_ne_zero h0
  have h1c : (1 : LaurentOp ℂ q) = OreExtension.C (HahnSeries.single (0 : ℤ) (1 : ℂ)) := by
    rw [← OreExtension.C_one, HahnSeries.single_zero_one]
  have hslopes : newtonSlopes (F₁ * F₂) = {1, 2} := by
    rw [newtonSlopes_mul hF₁ hF₂]
    have hs₁ : newtonSlopes F₁ = {1} := by
      have h := newtonSlopes_single_X_add_single (q := q) (r := 1) (s := 0) one_ne_zero one_ne_zero
      rw [← h1c] at h
      simpa [F₁] using h
    have hs₂ : newtonSlopes F₂ = {2} := by
      have h := newtonSlopes_single_X_sub_single (q := q) (r := 2) (s := 0) one_ne_zero one_ne_zero
      rw [← h1c] at h
      simpa [F₂] using h
    rw [hs₁, hs₂]
    rfl
  refine ⟨hslopes, ?_⟩
  have hset : positiveIntSlopeSet (F₁ * F₂) = {1, 2} := by
    ext k
    rw [mem_positiveIntSlopeSet_iff, hslopes]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hk | hk)
      · left; exact_mod_cast hk
      · right; exact_mod_cast hk
    · rintro (rfl | rfl)
      · left; norm_num
      · right; norm_num
  have hperm : List.Perm (positiveIntSlopes (F₁ * F₂)) [1, 2] := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by decide)).mpr fun k ↦ ?_
    rw [Finset.mem_sort, hset]
    simp
  exact hperm.eq_of_pairwise'
    ((pairwise_lt_positiveIntSlopes _).imp le_of_lt) (by decide)

/-- Negative/boundary witness: a constant operator `C a` has empty Newton slope multiset and empty
positive integer slope list `[]`. -/
theorem newtonSlopes_C_empty_witness (a : ℂ⸨X⸩) :
    let q : ℂˣ := Units.mk0 2 (by norm_num)
    newtonSlopes (OreExtension.C a : LaurentOp ℂ q) = 0 ∧
      positiveIntSlopes (OreExtension.C a : LaurentOp ℂ q) = [] :=
  ⟨newtonSlopes_C a, positiveIntSlopes_C a⟩

end Witnesses

end QDifference
