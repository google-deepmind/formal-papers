/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.RingTheory.Polynomial.Wronskian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Rational Critical Points, Double-Pole Partial Fractions, and Conjugation Symmetry

Reusable complex-analytic and algebraic theory of rational functions with prescribed critical
points (Wronskian zeros) and double-pole derivatives:
1. **Polynomial Wronskians and simple-pole genericity**: evaluation of `Polynomial.wronskian Q P`
   at roots of `Q`, multiplicity drop by one for coprime pairs in characteristic zero, simple-root
   characterization, multiplicity-two recovery, and degree cases.
2. **Double-pole partial fractions, stationary and centroid relations**: `doublePoleResidue`,
   `simplePoleResidue`, `SatisfiesStationaryRelation`, `SatisfiesCentroidRelation`, exact
   partial-fraction decompositions, residue sum formula, centroid consequence, `canonicalRational`.
3. **Zero-residue theorem and rational primitives**: vanishing of `(z - c)⁻¹` residues via
   `circleIntegral` and equivalence between rational primitives and the stationary relation.
4. **Conjugation invariance, real descent, and positivity**: `IsConjInvariant`, conjugation
   equivariance, coprime real polynomial descent, positivity of `∏_{i < j} (ζ_i - ζ_j)^8` and
   `∏_{j, k} (x_j - ζ_k)^{-4}`, and the logarithmic-derivative pole-zero identity.

## Main declarations

* `Complex.RationalCritical.wronskian_eval_of_root`,
  `isRoot_wronskian_iff_isRoot_derivative_of_isCoprime`,
  `wronskian_ne_zero_of_isCoprime_of_isRoot`, `rootMultiplicity_wronskian_of_isCoprime`,
  `simple_roots_iff_disjoint_wronskian`, `rootMultiplicity_eq_two_of_common_root`,
  `natDegree_cases_of_wronskian`.
* `Complex.RationalCritical.doublePoleResidue`, `simplePoleResidue`, `SatisfiesStationaryRelation`,
  `SatisfiesCentroidRelation`, `canonicalRational`, `partialFraction_doublePole_general`,
  `partialFraction_doublePole`, `sum_simplePoleResidue_eq`, `centroid_of_stationary`,
  `hasDerivAt_canonicalRational_of_stationary`.
* `Complex.RationalCritical.residue_eq_zero_of_hasDerivAt_sub_inv`,
  `simplePoleResidues_eq_zero_of_hasDerivAt`, `hasRationalPrimitive_iff_stationary`.
* `Complex.RationalCritical.IsConjInvariant`, `sum_inv_im_eq_zero_of_isConjInvariant`,
  `sum_im_eq_zero_of_isConjInvariant`, `prod_X_sub_C_map_conj_of_isConjInvariant`,
  `doublePoleResidue_conj`, `canonicalRational_conj`, `exists_real_polys_canonicalRational`,
  `prod_sub_pow_eight_im_eq_zero`, `prod_sub_pow_eight_re_pos`,
  `prod_real_sub_pow_neg_four_im_eq_zero`, `prod_real_sub_pow_neg_four_re_pos`,
  `sum_inv_roots_eq_of_wronskian_root`.
* Witnesses: `witness_stationary_one`, `witness_not_stationary_one`, `witness_centroid_one`,
  `witness_not_centroid_one`, `witness_isConjInvariant_one`, `witness_not_isConjInvariant_one`.

## References

* Tom Alberts, Sung-Soo Byun, Nam-Gyu Kang, Nikolai Makarov, *Pole dynamics and an integral of
  motion for multiple SLE(0)*, arXiv:2011.05714 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace Complex.RationalCritical

section Wronskian
open Polynomial

/-- At any root `ζ` of `Q`, `W(Q, P)` evaluates to `-Q'(ζ) * P(ζ)`. -/
theorem wronskian_eval_of_root {K : Type*} [CommRing K] (P Q : K[X]) {ζ : K} (hQ : Q.eval ζ = 0) :
    (Polynomial.wronskian Q P).eval ζ = -(Polynomial.derivative Q).eval ζ * P.eval ζ := by
  rw [Polynomial.wronskian, eval_sub, eval_mul, eval_mul, hQ, zero_mul, zero_sub, neg_mul]

private lemma eval_ne_zero_of_isCoprime_of_isRoot {K : Type*} [CommRing K] [Nontrivial K]
    {P Q : K[X]} (hcop : IsCoprime P Q) {ζ : K} (hQ : Q.IsRoot ζ) : P.eval ζ ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hcop
  intro hP; have h1 := congrArg (eval ζ) hab
  simp only [eval_add, eval_mul, hP, hQ.eq_zero, mul_zero, add_zero, eval_one] at h1
  exact zero_ne_one h1

/-- For coprime polynomials `P, Q` over a domain and a root `ζ` of `Q`, `ζ` is a root of the
Wronskian `W(Q, P)` if and only if `ζ` is a root of `Q'`. -/
theorem isRoot_wronskian_iff_isRoot_derivative_of_isCoprime {K : Type*} [CommRing K] [IsDomain K]
    {P Q : K[X]} (hcop : IsCoprime P Q) {ζ : K} (hQ : Q.IsRoot ζ) :
    (Polynomial.wronskian Q P).IsRoot ζ ↔ (Polynomial.derivative Q).IsRoot ζ := by
  rw [IsRoot, IsRoot, wronskian_eval_of_root P Q hQ.eq_zero, mul_eq_zero, neg_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (eval_ne_zero_of_isCoprime_of_isRoot hcop hQ), Or.inl⟩

private lemma exists_wronskian_eq_pow_mul_not_dvd {K : Type*} [CommRing K] [IsDomain K]
    [CharZero K] {P Q : K[X]} (hcop : IsCoprime P Q) (hQ0 : Q ≠ 0) {ζ : K} (hQ : Q.IsRoot ζ) :
    ∃ R : K[X],
      Polynomial.wronskian Q P = (X - C ζ) ^ (Q.rootMultiplicity ζ - 1) * R ∧ R.eval ζ ≠ 0 := by
  set m := Q.rootMultiplicity ζ
  have hm_pos : 0 < m := (rootMultiplicity_pos hQ0).mpr hQ
  obtain ⟨Q₀, hQeq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ0 ζ
  have hpow : (X - C ζ) ^ m = (X - C ζ) ^ (m - 1) * (X - C ζ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ]
  have hQ' : derivative Q =
      (X - C ζ) ^ (m - 1) * (C (m : K) * Q₀ + (X - C ζ) * derivative Q₀) := by
    conv_lhs => rw [hQeq]
    rw [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one, hpow]; ring
  refine ⟨(X - C ζ) * Q₀ * derivative P - (C (m : K) * Q₀ + (X - C ζ) * derivative Q₀) * P, ?_, ?_⟩
  · change Q * derivative P - derivative Q * P = _; rw [hQ', hQeq, hpow]; ring
  · simp only [eval_sub, eval_mul, eval_add, eval_X, eval_C, sub_self, zero_mul, zero_sub,
      add_zero, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne')
      (fun h0 ↦ hndvd (dvd_iff_isRoot.mpr h0))) (eval_ne_zero_of_isCoprime_of_isRoot hcop hQ)

/-- In characteristic zero, for coprime polynomials `P, Q` with `Q ≠ 0` and a root `ζ` of `Q`,
the Wronskian `W(Q, P)` is nonzero. -/
theorem wronskian_ne_zero_of_isCoprime_of_isRoot {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {P Q : K[X]} (hcop : IsCoprime P Q) (hQ0 : Q ≠ 0) {ζ : K} (hQ : Q.IsRoot ζ) :
    Polynomial.wronskian Q P ≠ 0 := by
  obtain ⟨R, hW, hR⟩ := exists_wronskian_eq_pow_mul_not_dvd hcop hQ0 hQ
  rw [hW]; exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero ζ)) (fun h ↦ hR (by simp [h]))

/-- In characteristic zero, for coprime polynomials `P, Q` over a domain with `Q ≠ 0` and a root
`ζ` of `Q`, the multiplicity of `ζ` as a root of `W(Q, P)` is `Q.rootMultiplicity ζ - 1`. -/
theorem rootMultiplicity_wronskian_of_isCoprime {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {P Q : K[X]} (hcop : IsCoprime P Q) (hQ0 : Q ≠ 0) {ζ : K} (hQ : Q.IsRoot ζ) :
    (Polynomial.wronskian Q P).rootMultiplicity ζ = Q.rootMultiplicity ζ - 1 := by
  obtain ⟨R, hW, hR⟩ := exists_wronskian_eq_pow_mul_not_dvd hcop hQ0 hQ
  rw [hW, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero ζ))
    (fun h ↦ hR (by simp [h]))), rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hR,
    add_zero]

/-- In characteristic zero, for coprime polynomials `P, Q` over a domain with `Q ≠ 0`, every root
of `Q` is simple if and only if `Q` shares no roots with the Wronskian `W(Q, P)`. -/
theorem simple_roots_iff_disjoint_wronskian {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {P Q : K[X]} (hcop : IsCoprime P Q) (hQ0 : Q ≠ 0) :
    (∀ ζ, Q.IsRoot ζ → Q.rootMultiplicity ζ = 1) ↔
      (∀ ζ, Q.IsRoot ζ → ¬ (Polynomial.wronskian Q P).IsRoot ζ) := by
  refine ⟨fun hsimple ζ hQ hW ↦ ?_, fun hdisj ζ hQ ↦ ?_⟩
  · have hpos :=
      (rootMultiplicity_pos (wronskian_ne_zero_of_isCoprime_of_isRoot hcop hQ0 hQ)).mpr hW
    rw [rootMultiplicity_wronskian_of_isCoprime hcop hQ0 hQ, hsimple ζ hQ] at hpos; omega
  · have hm_pos := (rootMultiplicity_pos hQ0).mpr hQ
    have hmult0 := rootMultiplicity_eq_zero (hdisj ζ hQ)
    rw [rootMultiplicity_wronskian_of_isCoprime hcop hQ0 hQ] at hmult0; omega

/-- If `ζ` is a common root of `Q` and `W(Q, P)` for coprime polynomials `P, Q` (`Q ≠ 0`) in
characteristic zero, and `ζ` has multiplicity at most `1` in `W(Q, P)`, then `ζ` is a double root
of `Q`. -/
theorem rootMultiplicity_eq_two_of_common_root {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {P Q : K[X]} (hcop : IsCoprime P Q) (hQ0 : Q ≠ 0) {ζ : K} (hQ : Q.IsRoot ζ)
    (hW : (Polynomial.wronskian Q P).IsRoot ζ)
    (hWmult : (Polynomial.wronskian Q P).rootMultiplicity ζ ≤ 1) : Q.rootMultiplicity ζ = 2 := by
  have h1 := (rootMultiplicity_pos (wronskian_ne_zero_of_isCoprime_of_isRoot hcop hQ0 hQ)).mpr hW
  have hmult : (Polynomial.wronskian Q P).rootMultiplicity ζ = 1 := by omega
  rw [rootMultiplicity_wronskian_of_isCoprime hcop hQ0 hQ] at hmult; omega

/-- If `max P.natDegree Q.natDegree = n + 1` and `(W(Q, P)).natDegree = 2 * n`, then the pair
`(P.natDegree, Q.natDegree)` is `(n + 1, n)`, `(n, n + 1)`, or `(n + 1, n + 1)`. -/
theorem natDegree_cases_of_wronskian {K : Type*} [CommRing K] {P Q : K[X]} {n : ℕ}
    (hmax : max P.natDegree Q.natDegree = n + 1)
    (hW : (Polynomial.wronskian Q P).natDegree = 2 * n) :
    (P.natDegree = n + 1 ∧ Q.natDegree = n) ∨ (P.natDegree = n ∧ Q.natDegree = n + 1) ∨
      (P.natDegree = n + 1 ∧ Q.natDegree = n + 1) := by
  have hP : P.natDegree ≤ n + 1 := le_trans (le_max_left _ _) hmax.le
  have hQ : Q.natDegree ≤ n + 1 := le_trans (le_max_right _ _) hmax.le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases max_choice P.natDegree Q.natDegree with h | h <;> rw [h] at hmax <;> omega
  · have hlt := Polynomial.natDegree_wronskian_lt_add fun h0 ↦ by
      rw [h0, natDegree_zero] at hW; omega
    rw [hW] at hlt
    rcases max_choice P.natDegree Q.natDegree with h | h <;> rw [h] at hmax <;> omega

end Wronskian

section PartialFractions
open Polynomial

/-- The double-pole residue `A_k = ∏ j, (ζ k - x j) / ∏ l ≠ k, (ζ k - ζ l)^2`. -/
noncomputable def doublePoleResidue {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ) (k : Fin d) : ℂ :=
  (∏ j : Fin m, (ζ k - x j)) / (∏ l ∈ Finset.univ.erase k, (ζ k - ζ l) ^ 2)

theorem doublePoleResidue_def {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ) (k : Fin d) :
    doublePoleResidue x ζ k =
      (∏ j : Fin m, (ζ k - x j)) / (∏ l ∈ Finset.univ.erase k, (ζ k - ζ l) ^ 2) := rfl

/-- Under injectivity of `ζ` and disjointness of `x` from `ζ`, every double-pole residue is
nonzero. -/
theorem doublePoleResidue_ne_zero {m d : ℕ} {x : Fin m → ℂ} {ζ : Fin d → ℂ}
    (hζ : Function.Injective ζ) (hdisj : ∀ j l, x j ≠ ζ l) (k : Fin d) :
    doublePoleResidue x ζ k ≠ 0 :=
  div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hdisj j k).symm)
    (Finset.prod_ne_zero_iff.mpr fun _ hl ↦
      pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hl).1 (hζ h).symm))

/-- The simple-pole residue `B_k` in the partial-fraction expansion of
`∏ j, (z - x j) / ∏ k, (z - ζ k)^2`. -/
noncomputable def simplePoleResidue {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ) (k : Fin d) : ℂ :=
  doublePoleResidue x ζ k *
    (∑ j : Fin m, (ζ k - x j)⁻¹ - ∑ l ∈ Finset.univ.erase k, 2 * (ζ k - ζ l)⁻¹)

theorem simplePoleResidue_def {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ) (k : Fin d) :
    simplePoleResidue x ζ k = doublePoleResidue x ζ k *
      (∑ j : Fin m, (ζ k - x j)⁻¹ - ∑ l ∈ Finset.univ.erase k, 2 * (ζ k - ζ l)⁻¹) := rfl

/-- The stationary (equilibrium) relation between zeros `x` and double-pole locations `ζ`:
for each `k`, `∑ j, (ζ k - x j)⁻¹ = ∑ l ≠ k, 2 * (ζ k - ζ l)⁻¹`. -/
def SatisfiesStationaryRelation {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ) : Prop :=
  ∀ k : Fin d, ∑ j : Fin m, (ζ k - x j)⁻¹ = ∑ l ∈ Finset.univ.erase k, 2 * (ζ k - ζ l)⁻¹

theorem satisfiesStationaryRelation_def {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ) :
    SatisfiesStationaryRelation x ζ ↔
      ∀ k : Fin d, ∑ j : Fin m, (ζ k - x j)⁻¹ = ∑ l ∈ Finset.univ.erase k, 2 * (ζ k - ζ l)⁻¹ :=
  Iff.rfl

theorem satisfiesStationaryRelation_iff {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ) :
    SatisfiesStationaryRelation x ζ ↔
      ∀ k : Fin d, ∑ j : Fin m, (ζ k - x j)⁻¹ = ∑ l ∈ Finset.univ.erase k, 2 * (ζ k - ζ l)⁻¹ :=
  Iff.rfl

/-- Under injectivity of `ζ` and disjointness of `x` from `ζ`, vanishing of all simple-pole
residues is equivalent to the stationary relation. -/
theorem simplePoleResidue_eq_zero_iff_stationary {m d : ℕ} {x : Fin m → ℂ} {ζ : Fin d → ℂ}
    (hζ : Function.Injective ζ) (hdisj : ∀ j l, x j ≠ ζ l) :
    (∀ k : Fin d, simplePoleResidue x ζ k = 0) ↔ SatisfiesStationaryRelation x ζ := by
  simp only [simplePoleResidue_def, mul_eq_zero,
    or_iff_right (doublePoleResidue_ne_zero hζ hdisj _), sub_eq_zero,
    satisfiesStationaryRelation_iff]

/-- Under the stationary relation, every simple-pole residue vanishes. -/
@[simp]
theorem simplePoleResidue_eq_zero_of_stationary {m d : ℕ} {x : Fin m → ℂ} {ζ : Fin d → ℂ}
    (hstat : SatisfiesStationaryRelation x ζ) (k : Fin d) : simplePoleResidue x ζ k = 0 := by
  rw [simplePoleResidue_def, (satisfiesStationaryRelation_iff x ζ).mp hstat k, sub_self, mul_zero]

/-- The centroid balance relation `2 * ∑ k, ζ k = ∑ j, x j`. -/
def SatisfiesCentroidRelation {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ) : Prop :=
  2 * ∑ k : Fin d, ζ k = ∑ j : Fin m, x j

theorem satisfiesCentroidRelation_def {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ) :
    SatisfiesCentroidRelation x ζ ↔ 2 * ∑ k : Fin d, ζ k = ∑ j : Fin m, x j := Iff.rfl

theorem satisfiesCentroidRelation_iff {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ) :
    SatisfiesCentroidRelation x ζ ↔ 2 * ∑ k : Fin d, ζ k = ∑ j : Fin m, x j := Iff.rfl

private lemma derivative_prod_X_sub_C_eval {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) (c : ι → K) {z : K} (hz : ∀ i ∈ s, z ≠ c i) :
    (derivative (∏ i ∈ s, (X - C (c i)))).eval z =
      (∏ i ∈ s, (z - c i)) * ∑ i ∈ s, (z - c i)⁻¹ := by
  classical
  rw [derivative_prod_finset, eval_finsetSum, Finset.sum_congr rfl fun i hi ↦ ?_, ← Finset.mul_sum]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod, eval_sub,
    eval_X, eval_C, ← Finset.prod_erase_mul s (fun j ↦ z - c j) hi]
  field_simp [sub_ne_zero.mpr (hz i hi)]

private lemma derivative_prod_X_sub_C_sq_eval {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) (c : ι → K) {z : K} (hz : ∀ i ∈ s, z ≠ c i) :
    (derivative (∏ i ∈ s, (X - C (c i)) ^ 2)).eval z =
      (∏ i ∈ s, (z - c i) ^ 2) * ∑ i ∈ s, 2 * (z - c i)⁻¹ := by
  classical
  rw [derivative_prod_finset, eval_finsetSum]
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans (Finset.mul_sum _ _ _).symm
  simp only [derivative_pow, derivative_X_sub_C, mul_one, eval_mul, eval_C, eval_pow, eval_sub,
    eval_X, eval_prod, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    ← Finset.prod_erase_mul s (fun j ↦ (z - c j) ^ 2) hi]
  field_simp [sub_ne_zero.mpr (hz i hi)]

private lemma X_sub_C_sq_dvd_of_eval_eq_zero {K : Type*} [Field K] {f : K[X]} {c : K}
    (hf : f.eval c = 0) (hf' : (derivative f).eval c = 0) : (X - C c) ^ 2 ∣ f := by
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hf
  have hdg : (derivative f).eval c = g.eval c := by
    rw [hg, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X,
      eval_C, sub_self, zero_mul, add_zero]
  obtain ⟨h, hh⟩ := dvd_iff_isRoot.mpr (hdg ▸ hf'); exact ⟨h, by rw [hg, hh]; ring⟩

private lemma prod_X_sub_C_sq_monic {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (c : ι → K) : (∏ i ∈ s, (X - C (c i)) ^ 2).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (c i)).pow 2

private lemma natDegree_prod_X_sub_C_sq {K : Type*} [Field K] {d : ℕ} (ζ : Fin d → K) :
    (∏ k : Fin d, (X - C (ζ k)) ^ 2).natDegree = 2 * d := by
  rw [natDegree_prod_of_monic _ _ (fun k _ ↦ (monic_X_sub_C (ζ k)).pow 2)]
  simp [Finset.sum_const, mul_comm]

private lemma degree_C_mul_le' {K : Type*} [Semiring K] (a : K) (p : K[X]) :
    (C a * p).degree ≤ p.degree := by
  by_cases ha : a = 0; · simp [ha]
  · exact (degree_mul_le (C a) p).trans (by rw [degree_C ha, zero_add])

private lemma partialFraction_poly_identity {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ)
    (hζ : Function.Injective ζ) (hdisj : ∀ j k, x j ≠ ζ k) :
    let numPoly : ℂ[X] := ∏ j : Fin m, (X - C (x j))
    let denPoly : ℂ[X] := ∏ k : Fin d, (X - C (ζ k)) ^ 2
    numPoly %ₘ denPoly =
      ∑ k : Fin d, (C (doublePoleResidue x ζ k) + C (simplePoleResidue x ζ k) * (X - C (ζ k))) *
        ∏ l ∈ Finset.univ.erase k, (X - C (ζ l)) ^ 2 := by
  classical
  intro numPoly denPoly
  have hden_monic : denPoly.Monic := prod_X_sub_C_sq_monic Finset.univ ζ
  have hden_deg : denPoly.natDegree = 2 * d := natDegree_prod_X_sub_C_sq ζ
  let G : Fin d → ℂ[X] := fun k ↦ ∏ l ∈ Finset.univ.erase k, (X - C (ζ l)) ^ 2
  let rhs : ℂ[X] :=
    ∑ k : Fin d, (C (doublePoleResidue x ζ k) + C (simplePoleResidue x ζ k) * (X - C (ζ k))) * G k
  have hsub_dvd : denPoly ∣ (numPoly %ₘ denPoly - rhs) := by
    refine Finset.prod_dvd_of_coprime (fun k₁ _ k₂ _ hne ↦
      ((isCoprime_X_sub_C_of_isUnit_sub <|
        IsUnit.mk0 _ (sub_ne_zero.mpr fun h ↦ hne (hζ h))).pow_left).pow_right) fun k _ ↦ ?_
    have hG_eval : (G k).eval (ζ k) = ∏ l ∈ Finset.univ.erase k, (ζ k - ζ l) ^ 2 := by
      simp [G, eval_prod]
    have hG_ne : (G k).eval (ζ k) ≠ 0 := hG_eval ▸ Finset.prod_ne_zero_iff.mpr fun _ hl ↦
      pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hl).1 (hζ h).symm)
    have hden_factor : denPoly = (X - C (ζ k)) ^ 2 * G k := by
      simpa [denPoly, G] using (Finset.mul_prod_erase Finset.univ
        (fun l ↦ (X - C (ζ l)) ^ 2) (Finset.mem_univ k)).symm
    have hrem_eq : numPoly %ₘ denPoly = numPoly - (numPoly /ₘ denPoly) * denPoly :=
      eq_sub_of_add_eq (by rw [mul_comm]; exact modByMonic_add_div numPoly denPoly)
    have hrhs_split : rhs =
        (C (doublePoleResidue x ζ k) + C (simplePoleResidue x ζ k) * (X - C (ζ k))) * G k +
          ∑ l ∈ Finset.univ.erase k,
            (C (doublePoleResidue x ζ l) + C (simplePoleResidue x ζ l) * (X - C (ζ l))) * G l :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
    rw [show numPoly %ₘ denPoly - rhs =
        (numPoly - (C (doublePoleResidue x ζ k) +
          C (simplePoleResidue x ζ k) * (X - C (ζ k))) * G k) -
        ((numPoly /ₘ denPoly) * denPoly + ∑ l ∈ Finset.univ.erase k,
          (C (doublePoleResidue x ζ l) + C (simplePoleResidue x ζ l) * (X - C (ζ l))) * G l) by
      rw [hrem_eq, hrhs_split]; ring]
    refine dvd_sub (X_sub_C_sq_dvd_of_eval_eq_zero ?_ ?_)
      (dvd_add (dvd_mul_of_dvd_right ⟨G k, hden_factor⟩ _) (Finset.dvd_sum fun l hl ↦
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1.symm, Finset.mem_univ k⟩)) _))
    · simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, sub_self, mul_zero, add_zero]
      rw [doublePoleResidue_def, ← hG_eval, div_mul_cancel₀ _ hG_ne]; simp [numPoly, eval_prod]
    · have hnum' := derivative_prod_X_sub_C_eval Finset.univ x (fun j _ ↦ (hdisj j k).symm)
      have hG' : (derivative (G k)).eval (ζ k) =
          (G k).eval (ζ k) * ∑ l ∈ Finset.univ.erase k, 2 * (ζ k - ζ l)⁻¹ := by
        dsimp only [G]; rw [hG_eval]
        exact derivative_prod_X_sub_C_sq_eval (Finset.univ.erase k) ζ fun _ hl h ↦
          (Finset.mem_erase.mp hl).1 (hζ h).symm
      simp only [derivative_sub, derivative_mul, derivative_add, derivative_C, derivative_X,
        zero_add, sub_zero, mul_one, zero_mul, eval_sub, eval_add, eval_mul, eval_C, eval_X,
        sub_self]
      rw [hnum', hG', simplePoleResidue_def, doublePoleResidue_def, ← hG_eval]
      field_simp [hG_ne]; ring
  by_cases hd : d = 0
  · subst hd; simp [denPoly]
  · have hdeg_rem : (numPoly %ₘ denPoly).degree < (2 * d : ℕ) := by
      rw [← hden_deg, ← degree_eq_natDegree hden_monic.ne_zero]
      exact degree_modByMonic_lt numPoly hden_monic
    have hdeg_rhs : rhs.degree < (2 * d : ℕ) := by
      refine (degree_sum_le Finset.univ _).trans_lt ((Finset.sup_lt_iff
        (WithBot.bot_lt_coe _)).mpr fun k _ ↦ ?_)
      have hG_monic : (G k).Monic := prod_X_sub_C_sq_monic _ ζ
      have hG_deg : (G k).natDegree = 2 * (d - 1) := by
        rw [natDegree_prod_of_monic _ _ (fun l _ ↦ (monic_X_sub_C (ζ l)).pow 2)]
        simp only [natDegree_pow, natDegree_X_sub_C, mul_one, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]; omega
      have hlin_deg : (C (doublePoleResidue x ζ k) +
          C (simplePoleResidue x ζ k) * (X - C (ζ k))).degree ≤ 1 :=
        degree_add_le_of_le (degree_C_le.trans zero_le_one)
          ((degree_C_mul_le' _ _).trans (degree_X_sub_C_le _))
      calc ((C (doublePoleResidue x ζ k) + C (simplePoleResidue x ζ k) * (X - C (ζ k))) *
              G k).degree
          ≤ (1 : WithBot ℕ) + (2 * (d - 1) : ℕ) := (degree_mul_le _ _).trans (by
              rw [degree_eq_natDegree hG_monic.ne_zero, hG_deg]
              exact add_le_add_left hlin_deg _)
        _ < (2 * d : ℕ) := by norm_cast; omega
    have hdeg_diff : (numPoly %ₘ denPoly - rhs).degree < denPoly.degree := by
      rw [degree_eq_natDegree hden_monic.ne_zero, hden_deg]
      exact (degree_sub_le _ _).trans_lt (max_lt hdeg_rem hdeg_rhs)
    by_contra hne
    exact (not_le_of_gt hdeg_diff) (degree_le_of_dvd hsub_dvd (sub_ne_zero.mpr hne))

private lemma divByMonic_eq_one_of_same_natDegree {d : ℕ} (x : Fin (2 * d) → ℂ) (ζ : Fin d → ℂ) :
    (∏ j : Fin (2 * d), (X - C (x j))) /ₘ (∏ k : Fin d, (X - C (ζ k)) ^ 2) = 1 := by
  let numPoly : ℂ[X] := ∏ j : Fin (2 * d), (X - C (x j))
  let denPoly : ℂ[X] := ∏ k : Fin d, (X - C (ζ k)) ^ 2
  have hnum_monic : numPoly.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (x j)
  have hden_monic : denPoly.Monic := prod_X_sub_C_sq_monic Finset.univ ζ
  have hdeg_eq : numPoly.degree = denPoly.degree := by
    rw [degree_eq_natDegree hnum_monic.ne_zero, degree_eq_natDegree hden_monic.ne_zero,
      natDegree_prod_X_sub_C_sq ζ, natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (x j)]; simp
  exact (div_modByMonic_unique 1 (numPoly - denPoly) hden_monic ⟨by ring,
    degree_sub_lt_right hdeg_eq hden_monic.ne_zero
      (hnum_monic.leadingCoeff.trans hden_monic.leadingCoeff.symm)⟩).1

/-- General double-pole partial fraction decomposition for arbitrary numerator degree `m` and `d`
distinct poles `ζ` disjoint from `x`. -/
theorem partialFraction_doublePole_general {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ)
    (hζ : Function.Injective ζ) (hdisj : ∀ j k, x j ≠ ζ k) {z : ℂ} (hz : ∀ k, z ≠ ζ k) :
    let numPoly : ℂ[X] := ∏ j : Fin m, (X - C (x j))
    let denPoly : ℂ[X] := ∏ k : Fin d, (X - C (ζ k)) ^ 2
    let qPoly : ℂ[X] := numPoly /ₘ denPoly
    (∏ j : Fin m, (z - x j)) / (∏ k : Fin d, (z - ζ k) ^ 2) =
      qPoly.eval z + ∑ k : Fin d, doublePoleResidue x ζ k / (z - ζ k) ^ 2 +
        ∑ k : Fin d, simplePoleResidue x ζ k / (z - ζ k) := by
  intro numPoly denPoly qPoly
  have hid := congrArg (eval z) (partialFraction_poly_identity x ζ hζ hdisj)
  have hdiv : numPoly = numPoly %ₘ denPoly + qPoly * denPoly := by
    rw [mul_comm qPoly denPoly]; exact (modByMonic_add_div numPoly denPoly).symm
  have hden_ne : ∏ k : Fin d, (z - ζ k) ^ 2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero 2 (sub_ne_zero.mpr (hz k))
  rw [show ∏ j : Fin m, (z - x j) = numPoly.eval z by simp [numPoly, eval_prod], hdiv, eval_add,
    eval_mul, hid, show denPoly.eval z = ∏ k : Fin d, (z - ζ k) ^ 2 by simp [denPoly, eval_prod],
    eval_finsetSum]
  simp only [eval_mul, eval_add, eval_C, eval_prod, eval_pow, eval_sub, eval_X]
  have hrhs :
      (∑ k : Fin d, (doublePoleResidue x ζ k + simplePoleResidue x ζ k * (z - ζ k)) *
        ∏ l ∈ Finset.univ.erase k, (z - ζ l) ^ 2) / (∏ k : Fin d, (z - ζ k) ^ 2) =
      ∑ k : Fin d, doublePoleResidue x ζ k / (z - ζ k) ^ 2 +
        ∑ k : Fin d, simplePoleResidue x ζ k / (z - ζ k) := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsplit : ∏ l : Fin d, (z - ζ l) ^ 2 =
        (z - ζ k) ^ 2 * ∏ l ∈ Finset.univ.erase k, (z - ζ l) ^ 2 :=
      (Finset.mul_prod_erase Finset.univ (fun l ↦ (z - ζ l) ^ 2) (Finset.mem_univ k)).symm
    rw [hsplit]; field_simp [sub_ne_zero.mpr (hz k), right_ne_zero_of_mul (hsplit ▸ hden_ne)]
  rw [add_div, mul_div_cancel_right₀ _ hden_ne, hrhs]; ring

/-- Double-pole partial fraction decomposition when the numerator has degree `2 * d`: the quotient
term is `1`. -/
theorem partialFraction_doublePole {d : ℕ} (x : Fin (2 * d) → ℂ) (ζ : Fin d → ℂ)
    (hζ : Function.Injective ζ) (hdisj : ∀ j k, x j ≠ ζ k) {z : ℂ} (hz : ∀ k, z ≠ ζ k) :
    (∏ j : Fin (2 * d), (z - x j)) / (∏ k : Fin d, (z - ζ k) ^ 2) =
      1 + ∑ k : Fin d, doublePoleResidue x ζ k / (z - ζ k) ^ 2 +
        ∑ k : Fin d, simplePoleResidue x ζ k / (z - ζ k) := by
  have hgen := partialFraction_doublePole_general x ζ hζ hdisj hz
  dsimp only at hgen; rw [divByMonic_eq_one_of_same_natDegree, eval_one] at hgen; exact hgen

/-- Sum of simple-pole residues for degree-`2d` numerator:
`∑ k, simplePoleResidue x ζ k = 2 * ∑ k, ζ k - ∑ j, x j`. -/
theorem sum_simplePoleResidue_eq {d : ℕ} (x : Fin (2 * d) → ℂ) (ζ : Fin d → ℂ)
    (hζ : Function.Injective ζ) (hdisj : ∀ j k, x j ≠ ζ k) :
    ∑ k : Fin d, simplePoleResidue x ζ k = 2 * ∑ k : Fin d, ζ k - ∑ j : Fin (2 * d), x j := by
  classical
  by_cases hd : d = 0
  · subst hd; simp
  let numPoly : ℂ[X] := ∏ j : Fin (2 * d), (X - C (x j))
  let denPoly : ℂ[X] := ∏ k : Fin d, (X - C (ζ k)) ^ 2
  have hnum_deg : numPoly.natDegree = 2 * d := by
    rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C (x j))]; simp
  have hden_deg : denPoly.natDegree = 2 * d := natDegree_prod_X_sub_C_sq ζ
  have hid := partialFraction_poly_identity x ζ hζ hdisj; dsimp only at hid
  rw [show numPoly %ₘ denPoly = numPoly - denPoly from eq_sub_of_add_eq
    (by have hdiv := modByMonic_add_div numPoly denPoly
        rwa [divByMonic_eq_one_of_same_natDegree, mul_one] at hdiv)] at hid
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff (2 * d - 1)) hid
  have hnum_next : numPoly.coeff (2 * d - 1) = -∑ j : Fin (2 * d), x j := by
    simpa [hnum_deg] using
      (nextCoeff_of_natDegree_pos (p := numPoly) (hnum_deg ▸ by omega)).symm.trans
        (prod_X_sub_C_nextCoeff x)
  have hden_next : denPoly.coeff (2 * d - 1) = -2 * ∑ k : Fin d, ζ k := by
    have h1 : denPoly.coeff (denPoly.natDegree - 1) = -2 * ∑ k : Fin d, ζ k := by
      rw [← nextCoeff_of_natDegree_pos (hden_deg ▸ by omega),
        Monic.nextCoeff_prod Finset.univ _ (fun k _ ↦ (monic_X_sub_C (ζ k)).pow 2)]
      simp only [Monic.nextCoeff_pow (monic_X_sub_C _), nextCoeff_X_sub_C, nsmul_eq_mul,
        Nat.cast_ofNat, mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
    rwa [hden_deg] at h1
  have hrhs_coeff : (∑ k : Fin d, (C (doublePoleResidue x ζ k) +
      C (simplePoleResidue x ζ k) * (X - C (ζ k))) *
        ∏ l ∈ Finset.univ.erase k, (X - C (ζ l)) ^ 2).coeff (2 * d - 1) =
      ∑ k : Fin d, simplePoleResidue x ζ k := by
    rw [finsetSum_coeff]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    let G : ℂ[X] := ∏ l ∈ Finset.univ.erase k, (X - C (ζ l)) ^ 2
    have hG_monic : G.Monic := prod_X_sub_C_sq_monic _ ζ
    have hG_deg : G.natDegree = 2 * d - 2 := by
      rw [natDegree_prod_of_monic _ _ (fun l _ ↦ (monic_X_sub_C (ζ l)).pow 2)]
      simp only [natDegree_pow, natDegree_X_sub_C, mul_one, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]; omega
    have hXG_monic : ((X - C (ζ k)) * G).Monic := (monic_X_sub_C _).mul hG_monic
    have hXG_deg : ((X - C (ζ k)) * G).natDegree = 2 * d - 1 := by
      rw [natDegree_mul (X_sub_C_ne_zero _) hG_monic.ne_zero, natDegree_X_sub_C, hG_deg]; omega
    rw [add_mul, mul_assoc, coeff_add,
      coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_le _ G).trans_lt (by omega)),
      zero_add, coeff_C_mul, ← hXG_deg, hXG_monic.coeff_natDegree, mul_one]
  rw [coeff_sub, hnum_next, hden_next, hrhs_coeff] at hcoeff; linear_combination -hcoeff

/-- Any stationary configuration `(x, ζ)` with `m = 2 * d`, injective `ζ`, and `x` disjoint
from `ζ` satisfies the centroid relation `2 * ∑ k, ζ k = ∑ j, x j`. -/
theorem centroid_of_stationary {d : ℕ} (x : Fin (2 * d) → ℂ) (ζ : Fin d → ℂ)
    (hζ : Function.Injective ζ) (hdisj : ∀ j k, x j ≠ ζ k)
    (hstat : SatisfiesStationaryRelation x ζ) : SatisfiesCentroidRelation x ζ := by
  have hsum := sum_simplePoleResidue_eq x ζ hζ hdisj
  rw [Finset.sum_eq_zero fun k _ ↦ simplePoleResidue_eq_zero_of_stationary hstat k] at hsum
  exact (satisfiesCentroidRelation_iff x ζ).mpr (sub_eq_zero.mp hsum.symm)

/-- The canonical rational primitive `z - ∑ k, doublePoleResidue x ζ k / (z - ζ k)` associated
to `x` and `ζ`. -/
noncomputable def canonicalRational {d : ℕ} (x : Fin (2 * d) → ℂ) (ζ : Fin d → ℂ) (z : ℂ) : ℂ :=
  z - ∑ k : Fin d, doublePoleResidue x ζ k / (z - ζ k)

theorem canonicalRational_def {d : ℕ} (x : Fin (2 * d) → ℂ) (ζ : Fin d → ℂ) (z : ℂ) :
    canonicalRational x ζ z = z - ∑ k : Fin d, doublePoleResidue x ζ k / (z - ζ k) := rfl

private lemma hasDerivAt_canonicalRational_aux {d : ℕ} (x : Fin (2 * d) → ℂ) (ζ : Fin d → ℂ)
    {z : ℂ} (hz : ∀ k, z ≠ ζ k) :
    HasDerivAt (canonicalRational x ζ)
      (1 + ∑ k : Fin d, doublePoleResidue x ζ k / (z - ζ k) ^ 2) z := by
  have hterm : ∀ k : Fin d, HasDerivAt (fun w ↦ doublePoleResidue x ζ k / (w - ζ k))
      (-(doublePoleResidue x ζ k / (z - ζ k) ^ 2)) z := fun k ↦
    (((((hasDerivAt_id z).sub_const (ζ k)).inv (sub_ne_zero.mpr (hz k))).const_mul
      (doublePoleResidue x ζ k)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [div_eq_mul_inv])).congr_deriv
      (by simp only [id_eq]; ring)
  have hdiff : HasDerivAt (canonicalRational x ζ)
      (1 - ∑ k : Fin d, -(doublePoleResidue x ζ k / (z - ζ k) ^ 2)) z :=
    (hasDerivAt_id z).sub (HasDerivAt.fun_sum fun k _ ↦ hterm k)
  exact hdiff.congr_deriv (by simp [sub_eq_add_neg, Finset.sum_neg_distrib])

/-- Under the stationary relation, `canonicalRational x ζ` is a complex primitive of
`∏ j, (z - x j) / ∏ k, (z - ζ k) ^ 2` away from the poles `ζ`. -/
theorem hasDerivAt_canonicalRational_of_stationary {d : ℕ} (x : Fin (2 * d) → ℂ) (ζ : Fin d → ℂ)
    (hζ : Function.Injective ζ) (hdisj : ∀ j k, x j ≠ ζ k)
    (hstat : SatisfiesStationaryRelation x ζ) {z : ℂ} (hz : ∀ k, z ≠ ζ k) :
    HasDerivAt (canonicalRational x ζ)
      ((∏ j : Fin (2 * d), (z - x j)) / (∏ k : Fin d, (z - ζ k) ^ 2)) z := by
  have hpf := partialFraction_doublePole x ζ hζ hdisj hz
  have hstat0 : ∑ k : Fin d, simplePoleResidue x ζ k / (z - ζ k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [simplePoleResidue_eq_zero_of_stationary hstat k, zero_div]
  rw [hstat0, add_zero] at hpf; rw [hpf]; exact hasDerivAt_canonicalRational_aux x ζ hz

private lemma canonicalRational_eq_poly_div {d : ℕ} (x : Fin (2 * d) → ℂ) (ζ : Fin d → ℂ)
    {w : ℂ} (hw : ∀ k, w ≠ ζ k) :
    (X * (∏ k : Fin d, (X - C (ζ k))) - ∑ k : Fin d, C (doublePoleResidue x ζ k) *
      ∏ l ∈ Finset.univ.erase k, (X - C (ζ l))).eval w / (∏ k : Fin d, (w - ζ k)) =
      canonicalRational x ζ w := by
  have hQ_ne : ∏ k : Fin d, (w - ζ k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hw k)
  rw [canonicalRational_def]
  simp only [eval_sub, eval_mul, eval_X, eval_prod, eval_C, eval_finsetSum]
  rw [sub_div, mul_div_cancel_right₀ _ hQ_ne, Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsplit : ∏ l : Fin d, (w - ζ l) = (w - ζ k) * ∏ l ∈ Finset.univ.erase k, (w - ζ l) :=
    (Finset.mul_prod_erase Finset.univ (fun l ↦ w - ζ l) (Finset.mem_univ k)).symm
  rw [hsplit]; field_simp [sub_ne_zero.mpr (hw k), right_ne_zero_of_mul (hsplit ▸ hQ_ne)]

end PartialFractions

section ZeroResidue

private noncomputable def sepRadius {d : ℕ} (ζ : Fin d → ℂ) (k : Fin d) : ℝ :=
  if hne : (Finset.univ.erase k).Nonempty then
    ((Finset.univ.erase k).inf' hne fun l ↦ dist (ζ k) (ζ l)) / 2
  else 1

private lemma sepRadius_pos {d : ℕ} {ζ : Fin d → ℂ} (hζ : Function.Injective ζ) (k : Fin d) :
    0 < sepRadius ζ k := by
  by_cases hne : (Finset.univ.erase k).Nonempty
  · simp only [sepRadius, hne, ↓reduceDIte]
    exact half_pos ((Finset.lt_inf'_iff hne).mpr fun l hl ↦
      dist_pos.mpr fun h ↦ (Finset.mem_erase.mp hl).1 (hζ h).symm)
  · simp [sepRadius, hne]

private lemma ne_of_mem_ball_sepRadius {d : ℕ} {ζ : Fin d → ℂ} (hζ : Function.Injective ζ)
    {k l : Fin d} (hl : l ∈ Finset.univ.erase k) {z : ℂ}
    (hz : z ∈ Metric.ball (ζ k) (sepRadius ζ k)) : z ≠ ζ l := by
  intro hzl
  have hne : (Finset.univ.erase k).Nonempty := ⟨l, hl⟩
  have hlt : dist z (ζ k) < sepRadius ζ k := Metric.mem_ball.mp hz
  simp only [sepRadius, hne, ↓reduceDIte, hzl, dist_comm] at hlt
  linarith [Finset.inf'_le (fun j ↦ dist (ζ k) (ζ j)) hl,
    dist_pos.mpr (fun h ↦ (Finset.mem_erase.mp hl).1 (hζ h).symm)]

/-- If `H` has derivative `B * (z - c)⁻¹ + f z` on a punctured ball `Metric.ball c r \ {c}`, `f`
is continuous on `Metric.ball c r`, and every circle integral `∮ z in C(c, ρ), f z` vanishes for
`ρ ∈ (0, r)`, then the residue `B` is zero. -/
theorem residue_eq_zero_of_hasDerivAt_sub_inv {H f : ℂ → ℂ} {c B : ℂ} {r : ℝ} (hr : 0 < r)
    (hH : ∀ z ∈ Metric.ball c r \ {c}, HasDerivAt H (B * (z - c)⁻¹ + f z) z)
    (hf_cont : ContinuousOn f (Metric.ball c r))
    (hf_int : ∀ ρ ∈ Set.Ioo 0 r, (∮ z in C(c, ρ), f z) = 0) : B = 0 := by
  set ρ := r / 2
  have hρ_pos : 0 < ρ := half_pos hr
  have hsphere : Metric.sphere c ρ ⊆ Metric.ball c r \ {c} := fun z hz ↦
    ⟨Metric.mem_ball.mpr ((Metric.mem_sphere.mp hz).symm ▸ half_lt_self hr),
      fun hzc ↦ hρ_pos.ne' (by
        simpa [Set.mem_singleton_iff.mp hzc] using (Metric.mem_sphere.mp hz).symm)⟩
  have htot : (∮ z in C(c, ρ), (B * (z - c)⁻¹ + f z)) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hρ_pos.le
      fun z hz ↦ (hH z (hsphere hz)).hasDerivWithinAt
  have hc1 : CircleIntegrable (fun z ↦ B * (z - c)⁻¹) c ρ :=
    (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun z hz ↦ sub_ne_zero.mpr (hsphere hz).2)).circleIntegrable hρ_pos.le
  rw [circleIntegral.integral_add hc1 ((hf_cont.mono fun z hz ↦ (hsphere hz).1).circleIntegrable
      hρ_pos.le), circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_center_inv c hρ_pos.ne', hf_int ρ ⟨hρ_pos, half_lt_self hr⟩,
    add_zero, mul_eq_zero] at htot
  exact htot.resolve_right (by simp [Real.pi_ne_zero, Complex.I_ne_zero])

/-- If `ζ : Fin d → ℂ` is injective and `∑ l, B l / (z - ζ l)` admits a local complex
antiderivative on a punctured ball around each `ζ k`, then every coefficient `B k` vanishes. -/
theorem simplePoleResidues_eq_zero_of_hasDerivAt {d : ℕ} (ζ : Fin d → ℂ)
    (hζ : Function.Injective ζ) (B : Fin d → ℂ)
    (hH : ∀ k : Fin d, ∃ (r : ℝ) (H : ℂ → ℂ), 0 < r ∧
      ∀ z ∈ Metric.ball (ζ k) r \ {ζ k}, HasDerivAt H (∑ l : Fin d, B l / (z - ζ l)) z) :
    ∀ k : Fin d, B k = 0 := by
  classical
  intro k
  obtain ⟨r, H, hr, hderiv⟩ := hH k
  let r₀ : ℝ := min r (sepRadius ζ k)
  let f : ℂ → ℂ := fun z ↦ ∑ l ∈ Finset.univ.erase k, B l / (z - ζ l)
  have hf_diff : ∀ z ∈ Metric.ball (ζ k) r₀, DifferentiableAt ℂ f z := fun z hz ↦
    DifferentiableAt.fun_sum fun l hl ↦
      (differentiableAt_const (B l)).div (differentiableAt_id.sub_const (ζ l))
        (sub_ne_zero.mpr (ne_of_mem_ball_sepRadius hζ hl
          (Metric.ball_subset_ball (min_le_right _ _) hz)))
  have hf_cont : ContinuousOn f (Metric.ball (ζ k) r₀) :=
    fun z hz ↦ (hf_diff z hz).continuousAt.continuousWithinAt
  refine residue_eq_zero_of_hasDerivAt_sub_inv (H := H) (lt_min hr (sepRadius_pos hζ k))
    (fun z hz ↦ ?_) hf_cont fun ρ hρ ↦ DiffContOnCl.circleIntegral_eq_zero hρ.1.le
      ⟨fun z hz ↦ (hf_diff z (Metric.ball_subset_ball hρ.2.le hz)).differentiableWithinAt,
        hf_cont.mono (Metric.closure_ball_subset_closedBall.trans
          (Metric.closedBall_subset_ball hρ.2))⟩
  have hsum_eq : ∑ l : Fin d, B l / (z - ζ l) = B k * (z - ζ k)⁻¹ + f z := by
    rw [← Finset.add_sum_erase Finset.univ (fun l ↦ B l / (z - ζ l)) (Finset.mem_univ k),
      div_eq_mul_inv]
  exact hsum_eq ▸ hderiv z ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩

/-- For `x : Fin (2 * d) → ℂ` and injective `ζ : Fin d → ℂ` disjoint from `x`, the rational
derivative `∏ j, (z - x j) / ∏ k, (z - ζ k) ^ 2` admits a rational primitive `P(z) / ∏ k, (z - ζ k)`
away from `ζ` if and only if `(x, ζ)` satisfies the stationary relation. -/
theorem hasRationalPrimitive_iff_stationary {d : ℕ} (x : Fin (2 * d) → ℂ) (ζ : Fin d → ℂ)
    (hζ : Function.Injective ζ) (hdisj : ∀ j k, x j ≠ ζ k) :
    (∃ P : ℂ[X], ∀ z, (∀ k, z ≠ ζ k) →
      HasDerivAt (fun w ↦ P.eval w / ∏ k : Fin d, (w - ζ k))
        ((∏ j : Fin (2 * d), (z - x j)) / (∏ k : Fin d, (z - ζ k) ^ 2)) z) ↔
      SatisfiesStationaryRelation x ζ := by
  classical
  refine ⟨?_, fun hstat ↦ ?_⟩
  · rintro ⟨P, hP⟩
    refine (simplePoleResidue_eq_zero_iff_stationary hζ hdisj).mp
      (simplePoleResidues_eq_zero_of_hasDerivAt ζ hζ (simplePoleResidue x ζ) fun k ↦
        ⟨sepRadius ζ k, fun w ↦ P.eval w / (∏ l : Fin d, (w - ζ l)) - canonicalRational x ζ w,
          sepRadius_pos hζ k, fun z hz ↦ ?_⟩)
    have hzk : ∀ l : Fin d, z ≠ ζ l := fun l ↦
      if hlk : l = k then hlk ▸ hz.2
      else ne_of_mem_ball_sepRadius hζ (Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩) hz.1
    exact (show (∏ j : Fin (2 * d), (z - x j)) / (∏ l : Fin d, (z - ζ l) ^ 2) -
        (1 + ∑ l : Fin d, doublePoleResidue x ζ l / (z - ζ l) ^ 2) =
        ∑ l : Fin d, simplePoleResidue x ζ l / (z - ζ l) by
      rw [partialFraction_doublePole x ζ hζ hdisj hzk]; ring) ▸
      (hP z hzk).sub (hasDerivAt_canonicalRational_aux x ζ hzk)
  · refine ⟨Polynomial.X * (∏ k : Fin d, (Polynomial.X - Polynomial.C (ζ k))) -
      ∑ k : Fin d, Polynomial.C (doublePoleResidue x ζ k) *
        ∏ l ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (ζ l)), fun z hz ↦ ?_⟩
    refine (hasDerivAt_canonicalRational_of_stationary x ζ hζ hdisj hstat hz).congr_of_eventuallyEq
      ?_
    filter_upwards [(Set.finite_range ζ).isClosed.isOpen_compl.mem_nhds
      (fun ⟨k, hk⟩ ↦ hz k hk.symm)] with w hw
    exact canonicalRational_eq_poly_div x ζ fun k h ↦ hw ⟨k, h.symm⟩

end ZeroResidue

section ConjugationAndPositivity

open Polynomial

/-- A tuple `ζ : Fin d → ℂ` is conjugation-invariant if complex conjugation permutes its
coordinates. -/
def IsConjInvariant {d : ℕ} (ζ : Fin d → ℂ) : Prop :=
  ∃ σ : Equiv.Perm (Fin d), ∀ k : Fin d, star (ζ k) = ζ (σ k)

theorem isConjInvariant_def {d : ℕ} (ζ : Fin d → ℂ) :
    IsConjInvariant ζ ↔ ∃ σ : Equiv.Perm (Fin d), ∀ k : Fin d, star (ζ k) = ζ (σ k) := Iff.rfl

theorem isConjInvariant_iff {d : ℕ} (ζ : Fin d → ℂ) :
    IsConjInvariant ζ ↔ ∃ σ : Equiv.Perm (Fin d), ∀ k : Fin d, star (ζ k) = ζ (σ k) := Iff.rfl

/-- If `ζ` is injective and conjugation-invariant, the conjugating permutation is an
involution. -/
theorem isConjInvariant_involutive_perm {d : ℕ} {ζ : Fin d → ℂ}
    (hζ : Function.Injective ζ) (hconj : IsConjInvariant ζ) :
    ∃ σ : Equiv.Perm (Fin d), Function.Involutive σ ∧ ∀ k : Fin d, star (ζ k) = ζ (σ k) := by
  obtain ⟨σ, hσ⟩ := hconj; exact ⟨σ, fun k ↦ hζ (by rw [← hσ, ← hσ, star_star]), hσ⟩

/-- For any real `x` and conjugation-invariant `ζ : Fin d → ℂ`, the sum `∑ k, (ζ k - x)⁻¹`
has zero imaginary part. -/
theorem sum_inv_im_eq_zero_of_isConjInvariant {d : ℕ} {ζ : Fin d → ℂ}
    (hconj : IsConjInvariant ζ) (x : ℝ) :
    (∑ k : Fin d, (ζ k - (x : ℂ))⁻¹).im = 0 := by
  obtain ⟨σ, hσ⟩ := hconj
  refine Complex.conj_eq_iff_im.mp ?_
  rw [map_sum]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (Equiv.sum_comp σ (fun k ↦ (ζ k - (x : ℂ))⁻¹))
  simp [← Complex.star_def, hσ k]

/-- For a conjugation-invariant tuple `ζ : Fin d → ℂ`, the sum `∑ k, ζ k` has zero imaginary
part. -/
theorem sum_im_eq_zero_of_isConjInvariant {d : ℕ} {ζ : Fin d → ℂ}
    (hconj : IsConjInvariant ζ) : (∑ k : Fin d, ζ k).im = 0 := by
  obtain ⟨σ, hσ⟩ := hconj
  refine Complex.conj_eq_iff_im.mp ?_
  rw [map_sum]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (Equiv.sum_comp σ ζ)
  rw [← Complex.star_def, hσ k]

/-- For a conjugation-invariant tuple `ζ : Fin d → ℂ`, the monic polynomial
`∏ k, (X - C (ζ k))` is invariant under complex conjugation of its coefficients. -/
theorem prod_X_sub_C_map_conj_of_isConjInvariant {d : ℕ} {ζ : Fin d → ℂ}
    (hconj : IsConjInvariant ζ) :
    (∏ k : Fin d, (X - C (ζ k))).map (starRingEnd ℂ) = ∏ k : Fin d, (X - C (ζ k)) := by
  obtain ⟨σ, hσ⟩ := hconj
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  refine (Finset.prod_congr rfl fun k _ ↦ ?_).trans
    (Equiv.prod_comp σ (fun k ↦ X - C (ζ k)))
  rw [← Complex.star_def, hσ k]

private lemma prod_erase_perm {α : Type*} [CommMonoid α] {d : ℕ} (σ : Equiv.Perm (Fin d))
    (k : Fin d) (f : Fin d → α) :
    (∏ l ∈ Finset.univ.erase k, f (σ l)) = ∏ l ∈ Finset.univ.erase (σ k), f l :=
  Finset.prod_nbij (fun l ↦ σ l)
    (fun _ hl ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hl).1 (σ.injective h), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun l hl ↦ ⟨σ.symm l, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hl).1 (by rw [← h, σ.apply_symm_apply]),
        Finset.mem_univ _⟩, σ.apply_symm_apply l⟩) (fun _ _ ↦ rfl)

/-- Complex conjugation permutes the double-pole residues of a real-zero, conjugation-invariant
pole configuration. -/
theorem doublePoleResidue_conj {m d : ℕ} (x : Fin m → ℝ) {ζ : Fin d → ℂ}
    {σ : Equiv.Perm (Fin d)} (hσ : ∀ k : Fin d, star (ζ k) = ζ (σ k)) (k : Fin d) :
    star (doublePoleResidue (Complex.ofReal ∘ x) ζ k) =
      doublePoleResidue (Complex.ofReal ∘ x) ζ (σ k) := by
  rw [doublePoleResidue_def, doublePoleResidue_def, Complex.star_def, map_div₀, map_prod, map_prod]
  rw [show (∏ j : Fin m, (starRingEnd ℂ) (ζ k - (Complex.ofReal ∘ x) j)) =
      ∏ j : Fin m, (ζ (σ k) - (Complex.ofReal ∘ x) j) from
        Finset.prod_congr rfl fun j _ ↦ by simp [← Complex.star_def, hσ k],
    show (∏ l ∈ Finset.univ.erase k, (starRingEnd ℂ) ((ζ k - ζ l) ^ 2)) =
      ∏ l ∈ Finset.univ.erase (σ k), (ζ (σ k) - ζ l) ^ 2 from
        (Finset.prod_congr rfl fun l _ ↦ by simp [← Complex.star_def, hσ k, hσ l]).trans
          (prod_erase_perm σ k (fun l ↦ (ζ (σ k) - ζ l) ^ 2))]

/-- For real zeros `x : Fin (2 * d) → ℝ` and a conjugation-invariant pole tuple `ζ`, the canonical
rational primitive commutes with complex conjugation. -/
@[simp]
theorem canonicalRational_conj {d : ℕ} (x : Fin (2 * d) → ℝ) {ζ : Fin d → ℂ}
    (hconj : IsConjInvariant ζ) (z : ℂ) :
    canonicalRational (Complex.ofReal ∘ x) ζ ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) (canonicalRational (Complex.ofReal ∘ x) ζ z) := by
  obtain ⟨σ, hσ⟩ := hconj
  rw [canonicalRational_def, canonicalRational_def, map_sub, map_sum]
  congr 1
  refine (Equiv.sum_comp σ
    (fun k ↦ doublePoleResidue (Complex.ofReal ∘ x) ζ k / ((starRingEnd ℂ) z - ζ k))).symm.trans ?_
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← Complex.star_def, star_div₀, star_sub, doublePoleResidue_conj x hσ k, hσ k]

private noncomputable def realPartPoly (F : ℂ[X]) : ℝ[X] :=
  ∑ i ∈ F.support, C (F.coeff i).re * X ^ i

private lemma map_realPartPoly_eq_of_map_conj {F : ℂ[X]} (hF : F.map (starRingEnd ℂ) = F) :
    (realPartPoly F).map (algebraMap ℝ ℂ) = F := by
  rw [realPartPoly, Polynomial.map_sum]; conv_rhs => rw [F.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff i) hF; rw [coeff_map] at hcoeff
  have hre : ((F.coeff i).re : ℂ) = F.coeff i :=
    Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hcoeff])
  simp [hre]

private lemma isCoprime_of_map_conj {P Q : ℝ[X]}
    (hcop : IsCoprime (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ))) : IsCoprime P Q := by
  obtain ⟨U, V, hUV⟩ := hcop
  set conjHom := starRingEnd ℂ
  have hreal_map : ∀ R : ℝ[X], (R.map (algebraMap ℝ ℂ)).map conjHom = R.map (algebraMap ℝ ℂ) :=
    fun R ↦ by rw [Polynomial.map_map]; congr 1; ext r; simp [conjHom]
  have hUVconj : U.map conjHom * P.map (algebraMap ℝ ℂ) +
      V.map conjHom * Q.map (algebraMap ℝ ℂ) = 1 := by
    simpa [Polynomial.map_add, Polynomial.map_mul, hreal_map P, hreal_map Q] using
      congrArg (Polynomial.map conjHom) hUV
  have havg_conj : ∀ W : ℂ[X], (C (1 / 2 : ℂ) * (W + W.map conjHom)).map conjHom =
      C (1 / 2 : ℂ) * (W + W.map conjHom) := fun W ↦ by
    have hc : conjHom (1 / 2 : ℂ) = 1 / 2 := by simp [conjHom, map_ofNat]
    have hcomp : conjHom.comp conjHom = RingHom.id ℂ := by ext z; simp [conjHom]
    simp only [Polynomial.map_mul, Polynomial.map_C, hc, Polynomial.map_add, Polynomial.map_map,
      hcomp, Polynomial.map_id, add_comm]
  refine ⟨realPartPoly (C (1 / 2 : ℂ) * (U + U.map conjHom)),
    realPartPoly (C (1 / 2 : ℂ) * (V + V.map conjHom)),
    Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective ?_⟩
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    map_realPartPoly_eq_of_map_conj (havg_conj U), map_realPartPoly_eq_of_map_conj (havg_conj V),
    Polynomial.map_one]
  calc C (1 / 2 : ℂ) * (U + U.map conjHom) * P.map (algebraMap ℝ ℂ) +
        C (1 / 2 : ℂ) * (V + V.map conjHom) * Q.map (algebraMap ℝ ℂ)
      = C (1 / 2 : ℂ) * ((U * P.map (algebraMap ℝ ℂ) + V * Q.map (algebraMap ℝ ℂ)) +
          (U.map conjHom * P.map (algebraMap ℝ ℂ) + V.map conjHom * Q.map (algebraMap ℝ ℂ))) := by
            ring
    _ = C (1 / 2 : ℂ) * (1 + 1) := by rw [hUV, hUVconj]
    _ = 1 := by rw [show (1 + 1 : ℂ[X]) = C 2 by simp [map_ofNat]; norm_num, ← C_mul,
                  show (1 / 2 : ℂ) * 2 = 1 by norm_num, map_one]

/-- For real critical points `x : Fin (2 * d) → ℝ` and an injective conjugation-invariant pole
configuration `ζ : Fin d → ℂ` disjoint from `x`, `canonicalRational (Complex.ofReal ∘ x) ζ`
descends to a quotient `P / Q` of coprime real polynomials `P, Q : ℝ[X]` of degrees `d + 1` and
`d`. When the stationary relation holds, `W(Q, P)` factors over `ℂ` as `∏ j, (X - C (x j : ℂ))`. -/
theorem exists_real_polys_canonicalRational {d : ℕ} (x : Fin (2 * d) → ℝ) (ζ : Fin d → ℂ)
    (hζ : Function.Injective ζ) (hconj : IsConjInvariant ζ) (hdisj : ∀ j k, (x j : ℂ) ≠ ζ k) :
    ∃ P Q : ℝ[X], IsCoprime P Q ∧ Q.map (algebraMap ℝ ℂ) = ∏ k : Fin d, (X - C (ζ k)) ∧
      Q.natDegree = d ∧ P.natDegree = d + 1 ∧
      (∀ z : ℂ, (∀ k, z ≠ ζ k) →
        (P.map (algebraMap ℝ ℂ)).eval z / (Q.map (algebraMap ℝ ℂ)).eval z =
          canonicalRational (Complex.ofReal ∘ x) ζ z) ∧
      (SatisfiesStationaryRelation (Complex.ofReal ∘ x) ζ →
        (Polynomial.wronskian Q P).map (algebraMap ℝ ℂ) =
          ∏ j : Fin (2 * d), (X - C (x j : ℂ))) := by
  classical
  let Qℂ : ℂ[X] := ∏ k : Fin d, (X - C (ζ k))
  have hQconj : Qℂ.map (starRingEnd ℂ) = Qℂ :=
    prod_X_sub_C_map_conj_of_isConjInvariant hconj
  obtain ⟨σ, hσ⟩ := hconj
  let tail : ℂ[X] := ∑ k : Fin d, C (doublePoleResidue (Complex.ofReal ∘ x) ζ k) *
    ∏ l ∈ Finset.univ.erase k, (X - C (ζ l))
  let Pℂ : ℂ[X] := X * Qℂ - tail
  have hPconj : Pℂ.map (starRingEnd ℂ) = Pℂ := by
    simp only [Pℂ, tail, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, hQconj,
      Polynomial.map_sum, Polynomial.map_C, Polynomial.map_prod]
    congr 1; refine Finset.sum_nbij (fun k ↦ σ k) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun k _ ↦ ⟨σ.symm k, Finset.mem_univ _, σ.apply_symm_apply k⟩) fun k _ ↦ ?_
    rw [show starRingEnd ℂ (doublePoleResidue (Complex.ofReal ∘ x) ζ k) =
      doublePoleResidue (Complex.ofReal ∘ x) ζ (σ k) from doublePoleResidue_conj x hσ k]; congr 1
    exact (Finset.prod_congr rfl fun l _ ↦ by rw [← Complex.star_def, hσ l]).trans
      (prod_erase_perm σ k (fun l ↦ X - C (ζ l)))
  let Q : ℝ[X] := realPartPoly Qℂ; let P : ℝ[X] := realPartPoly Pℂ
  have hQmap : Q.map (algebraMap ℝ ℂ) = Qℂ := map_realPartPoly_eq_of_map_conj hQconj
  have hPmap : P.map (algebraMap ℝ ℂ) = Pℂ := map_realPartPoly_eq_of_map_conj hPconj
  have hQmonic : Qℂ.Monic := monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (ζ k)
  have hQdeg : Qℂ.natDegree = d := by
    rw [natDegree_prod_of_monic _ _ (fun k _ ↦ monic_X_sub_C (ζ k))]; simp
  have hPdeg : Pℂ.natDegree = d + 1 := by
    have htail_deg : tail.degree < (X * Qℂ).degree := by
      rw [degree_mul, degree_X, degree_eq_natDegree hQmonic.ne_zero, hQdeg,
        show (1 : WithBot ℕ) + (d : ℕ) = ((d + 1 : ℕ) : WithBot ℕ) by norm_cast; omega]
      by_cases hd : d = 0
      · subst hd; simp [tail]
      · refine (degree_sum_le Finset.univ _).trans_lt ((Finset.sup_lt_iff
          (WithBot.bot_lt_coe _)).mpr fun k _ ↦ (degree_C_mul_le' _ _).trans_lt ?_)
        have hGm : (∏ l ∈ Finset.univ.erase k, (X - C (ζ l))).Monic :=
          monic_prod_of_monic _ _ fun l _ ↦ monic_X_sub_C (ζ l)
        rw [degree_eq_natDegree hGm.ne_zero,
          natDegree_prod_of_monic _ _ (fun l _ ↦ monic_X_sub_C (ζ l))]
        simp only [natDegree_X_sub_C, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]; norm_cast; omega
    rw [show Pℂ = X * Qℂ - tail from rfl, sub_eq_add_neg,
      natDegree_add_eq_left_of_degree_lt (degree_neg tail ▸ htail_deg),
      natDegree_mul X_ne_zero hQmonic.ne_zero, natDegree_X, hQdeg, add_comm]
  have hcopℂ : IsCoprime Pℂ Qℂ := IsCoprime.prod_right fun k _ ↦ by
    have hQeval : Qℂ.eval (ζ k) = 0 :=
      (eval_prod _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ k) (by simp))
    have hsum : (∑ l : Fin d, (doublePoleResidue (Complex.ofReal ∘ x) ζ l) *
        ∏ r ∈ Finset.univ.erase l, (ζ k - ζ r)) =
        doublePoleResidue (Complex.ofReal ∘ x) ζ k * ∏ r ∈ Finset.univ.erase k, (ζ k - ζ r) :=
      Finset.sum_eq_single k (fun l _ hlk ↦ by
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlk.symm, Finset.mem_univ k⟩) (sub_self _),
          mul_zero]) (fun hk ↦ absurd (Finset.mem_univ k) hk)
    have hPeval : Pℂ.eval (ζ k) ≠ 0 := by
      simp only [Pℂ, tail, eval_sub, eval_mul, eval_X, hQeval, mul_zero, zero_sub,
        eval_finsetSum, eval_C, eval_prod, hsum, neg_ne_zero]
      exact mul_ne_zero (doublePoleResidue_ne_zero hζ hdisj k) (Finset.prod_ne_zero_iff.mpr
        fun _ hr ↦ sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hr).1 (hζ h).symm)
    exact ((irreducible_X_sub_C (ζ k)).prime.coprime_iff_not_dvd.mpr
      fun hdvd ↦ hPeval (dvd_iff_isRoot.mp hdvd)).symm
  have hdiv_eq : ∀ z : ℂ, (∀ k, z ≠ ζ k) →
      Pℂ.eval z / Qℂ.eval z = canonicalRational (Complex.ofReal ∘ x) ζ z := fun z hz ↦ by
    simpa [Qℂ, Pℂ, tail, eval_prod] using canonicalRational_eq_poly_div (Complex.ofReal ∘ x) ζ hz
  refine ⟨P, Q, isCoprime_of_map_conj (hPmap ▸ hQmap ▸ hcopℂ), hQmap, ?_, ?_, ?_, ?_⟩
  · rw [← natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)), hQmap, hQdeg]
  · rw [← natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)), hPmap, hPdeg]
  · intro z hz; rw [hPmap, hQmap]; exact hdiv_eq z hz
  · intro hstat
    rw [show (Polynomial.wronskian Q P).map (algebraMap ℝ ℂ) = Polynomial.wronskian Qℂ Pℂ by
      rw [Polynomial.wronskian, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
        ← derivative_map, ← derivative_map, hQmap, hPmap, Polynomial.wronskian]]
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.compl_eq_univ_sdiff (Set.range ζ) ▸
      Set.infinite_univ.sdiff (Set.finite_range ζ)).mono fun z hz ↦ ?_
    have hzk : ∀ k : Fin d, z ≠ ζ k := fun k h ↦ hz ⟨k, h.symm⟩
    have hQ_eval : Qℂ.eval z = ∏ k : Fin d, (z - ζ k) := by simp [Qℂ, eval_prod]
    have hQ_ne : Qℂ.eval z ≠ 0 :=
      hQ_eval ▸ Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hzk k)
    have hdiv_deriv : HasDerivAt (fun w ↦ Pℂ.eval w / Qℂ.eval w)
        ((Polynomial.wronskian Qℂ Pℂ).eval z / (Qℂ.eval z) ^ 2) z := by
      convert (Pℂ.hasDerivAt z).div (Qℂ.hasDerivAt z) hQ_ne using 1
      rw [Polynomial.wronskian, eval_sub, eval_mul, eval_mul]; ring
    have hev : (fun w ↦ Pℂ.eval w / Qℂ.eval w) =ᶠ[nhds z]
        canonicalRational (Complex.ofReal ∘ x) ζ := by
      filter_upwards [(Set.finite_range ζ).isClosed.isOpen_compl.mem_nhds hz] with w hw
      exact hdiv_eq w fun k h ↦ hw ⟨k, h.symm⟩
    have heq := hdiv_deriv.unique ((hasDerivAt_canonicalRational_of_stationary
      (Complex.ofReal ∘ x) ζ hζ hdisj hstat hzk).congr_of_eventuallyEq hev)
    rw [← (by rw [hQ_eval, Finset.prod_pow] : (Qℂ.eval z) ^ 2 = ∏ k : Fin d, (z - ζ k) ^ 2)] at heq
    simpa [eval_prod] using mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 2 hQ_ne))
      (by simpa [div_eq_mul_inv] using heq)

private lemma prod_sub_pow_eight_eq_ofReal {d : ℕ} {ζ : Fin d → ℂ}
    (hζ : Function.Injective ζ) (hconj : IsConjInvariant ζ) :
    ∃ r : ℝ, r ≠ 0 ∧
      (∏ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2), (ζ p.1 - ζ p.2) ^ 8) =
        ((r ^ 4 : ℝ) : ℂ) := by
  classical
  let S := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2)
  let P : ℂ := ∏ p ∈ S, (ζ p.1 - ζ p.2)
  obtain ⟨σ, hσ_inv, hσ⟩ := isConjInvariant_involutive_perm hζ hconj
  let τ : Fin d × Fin d → Fin d × Fin d :=
    fun p ↦ if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  have hτ_mem : ∀ p ∈ S, τ p ∈ S := fun p hp ↦ by
    have hne : σ p.1 ≠ σ p.2 := fun h ↦ (Finset.mem_filter.mp hp).2.ne (σ.injective h)
    by_cases hlt : σ p.1 < σ p.2
    · simp [τ, hlt, S]
    · simp [τ, hlt, lt_of_le_of_ne (not_lt.mp hlt) hne.symm, S]
  have hτ_inv : ∀ p ∈ S, τ (τ p) = p := fun p hp ↦ by
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    by_cases hlt : σ p.1 < σ p.2 <;> simp [τ, hlt, hσ_inv p.1, hσ_inv p.2, hp_lt, hp_lt.not_gt]
  let ε : ℂ := ∏ p ∈ S, (if σ p.1 < σ p.2 then (1 : ℂ) else -1)
  have hstar_P : star P = ε * P := by
    calc star P = ∏ p ∈ S, (star (ζ p.1) - star (ζ p.2)) := by simp [P]
      _ = ∏ p ∈ S, ((if σ p.1 < σ p.2 then (1 : ℂ) else -1) * (ζ (τ p).1 - ζ (τ p).2)) :=
          Finset.prod_congr rfl fun p _ ↦ by
            rw [hσ p.1, hσ p.2]; by_cases hlt : σ p.1 < σ p.2 <;> simp [τ, hlt]
      _ = ε * ∏ p ∈ S, (ζ (τ p).1 - ζ (τ p).2) := Finset.prod_mul_distrib
      _ = ε * P := congrArg (ε * ·) (Finset.prod_nbij τ hτ_mem
            (fun p₁ hp₁ p₂ hp₂ h ↦ by simpa [hτ_inv p₁ hp₁, hτ_inv p₂ hp₂] using congrArg τ h)
            (fun q hq ↦ ⟨τ q, hτ_mem q hq, hτ_inv q hq⟩) (fun _ _ ↦ rfl))
  have hε_sq : ε ^ 2 = 1 :=
    (Finset.prod_pow _ _ _).symm.trans (Finset.prod_eq_one fun _ _ ↦ by split_ifs <;> norm_num)
  have hstar_sq : star (P ^ 2) = P ^ 2 := by rw [star_pow, hstar_P, mul_pow, hε_sq, one_mul]
  have hne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
    sub_ne_zero.mpr fun h ↦ (Finset.mem_filter.mp hp).2.ne (hζ h)
  have hreal : ((P ^ 2).re : ℂ) = P ^ 2 :=
    Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hstar_sq])
  refine ⟨(P ^ 2).re, fun h0 ↦ hne (sq_eq_zero_iff.mp
    (by rw [← hreal, h0, Complex.ofReal_zero])), ?_⟩
  rw [Finset.prod_pow, Complex.ofReal_pow, hreal]; ring

/-- For an injective conjugation-invariant tuple `ζ : Fin d → ℂ`, the product
`∏_{i < j} (ζ i - ζ j) ^ 8` has zero imaginary part. -/
theorem prod_sub_pow_eight_im_eq_zero {d : ℕ} {ζ : Fin d → ℂ}
    (hζ : Function.Injective ζ) (hconj : IsConjInvariant ζ) :
    (∏ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2), (ζ p.1 - ζ p.2) ^ 8).im = 0 := by
  obtain ⟨r, -, hr⟩ := prod_sub_pow_eight_eq_ofReal hζ hconj; rw [hr, Complex.ofReal_im]

/-- For an injective conjugation-invariant tuple `ζ : Fin d → ℂ`, the product
`∏_{i < j} (ζ i - ζ j) ^ 8` has strictly positive real part. -/
theorem prod_sub_pow_eight_re_pos {d : ℕ} {ζ : Fin d → ℂ}
    (hζ : Function.Injective ζ) (hconj : IsConjInvariant ζ) :
    0 < (∏ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2), (ζ p.1 - ζ p.2) ^ 8).re := by
  obtain ⟨r, hr0, hr⟩ := prod_sub_pow_eight_eq_ofReal hζ hconj
  rw [hr, Complex.ofReal_re, show (r ^ 4 : ℝ) = (r ^ 2) ^ 2 by ring]
  exact sq_pos_of_pos (sq_pos_of_ne_zero hr0)

private lemma prod_real_sub_pow_neg_four_eq_ofReal {m d : ℕ} (x : Fin m → ℝ) {ζ : Fin d → ℂ}
    (hconj : IsConjInvariant ζ) (hdisj : ∀ j k, (x j : ℂ) ≠ ζ k) :
    ∃ r : ℝ, r ≠ 0 ∧
      (∏ j : Fin m, ∏ k : Fin d, ((x j : ℂ) - ζ k) ^ (-4 : ℤ)) = ((r ^ (-4 : ℤ) : ℝ) : ℂ) := by
  obtain ⟨σ, hσ⟩ := hconj
  set P : ℂ := ∏ j : Fin m, ∏ k : Fin d, ((x j : ℂ) - ζ k)
  have hstar : star P = P := by
    simp only [P, star_prod]
    exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_nbij (fun k ↦ σ k)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ σ.injective h)
      (fun k _ ↦ ⟨σ.symm k, Finset.mem_univ _, σ.apply_symm_apply k⟩) fun k _ ↦ by simp [hσ k]
  have hne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hdisj j k)
  have hreal : (P.re : ℂ) = P := Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hstar])
  refine ⟨P.re, fun h0 ↦ hne (by rw [← hreal, h0, Complex.ofReal_zero]), ?_⟩
  have hpow : (∏ j : Fin m, ∏ k : Fin d, ((x j : ℂ) - ζ k) ^ (-4 : ℤ)) = P ^ (-4 : ℤ) := by
    simp only [Finset.prod_zpow, P]
  rw [hpow, ← hreal]; exact (Complex.ofReal_zpow P.re (-4)).symm

/-- For real `x : Fin m → ℝ` and a conjugation-invariant tuple `ζ : Fin d → ℂ` disjoint from `x`,
the product `∏ j, ∏ k, ((x j : ℂ) - ζ k) ^ (-4 : ℤ)` has zero imaginary part. -/
theorem prod_real_sub_pow_neg_four_im_eq_zero {m d : ℕ} (x : Fin m → ℝ) {ζ : Fin d → ℂ}
    (hconj : IsConjInvariant ζ) (hdisj : ∀ j k, (x j : ℂ) ≠ ζ k) :
    (∏ j : Fin m, ∏ k : Fin d, ((x j : ℂ) - ζ k) ^ (-4 : ℤ)).im = 0 := by
  obtain ⟨r, -, hr⟩ := prod_real_sub_pow_neg_four_eq_ofReal x hconj hdisj
  rw [hr, Complex.ofReal_im]

/-- For real `x : Fin m → ℝ` and a conjugation-invariant tuple `ζ : Fin d → ℂ` disjoint from `x`,
the product `∏ j, ∏ k, ((x j : ℂ) - ζ k) ^ (-4 : ℤ)` has strictly positive real part. -/
theorem prod_real_sub_pow_neg_four_re_pos {m d : ℕ} (x : Fin m → ℝ) {ζ : Fin d → ℂ}
    (hconj : IsConjInvariant ζ) (hdisj : ∀ j k, (x j : ℂ) ≠ ζ k) :
    0 < (∏ j : Fin m, ∏ k : Fin d, ((x j : ℂ) - ζ k) ^ (-4 : ℤ)).re := by
  obtain ⟨r, hr0, hr⟩ := prod_real_sub_pow_neg_four_eq_ofReal x hconj hdisj
  rw [hr, Complex.ofReal_re, zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast,
    inv_pos, show (r ^ 4 : ℝ) = (r ^ 2) ^ 2 by ring]
  exact sq_pos_of_pos (sq_pos_of_ne_zero hr0)

/-- Logarithmic-derivative pole-zero identity at a Wronskian root: if `P` and `Q` split as
`C a * ∏ m, (X - C (η m))` and `C b * ∏ k, (X - C (ζ k))`, and `x` is a root of `W(Q, P)`
that is not a root of `P` or `Q`, then `∑ k, (x - ζ k)⁻¹ = ∑ m, (x - η m)⁻¹`. -/
theorem sum_inv_roots_eq_of_wronskian_root {p q : ℕ} {P Q : ℂ[X]} {a b x : ℂ}
    {η : Fin p → ℂ} {ζ : Fin q → ℂ}
    (hP : P = C a * ∏ m : Fin p, (X - C (η m))) (hQ : Q = C b * ∏ k : Fin q, (X - C (ζ k)))
    (hW : (Polynomial.wronskian Q P).IsRoot x) (hPx : P.eval x ≠ 0) (hQx : Q.eval x ≠ 0) :
    ∑ k : Fin q, (x - ζ k)⁻¹ = ∑ m : Fin p, (x - η m)⁻¹ := by
  have hxη : ∀ m ∈ (Finset.univ : Finset (Fin p)), x ≠ η m := fun m _ hm ↦ hPx <| by
    rw [hP, eval_mul, eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm]))
  have hxζ : ∀ k ∈ (Finset.univ : Finset (Fin q)), x ≠ ζ k := fun k _ hk ↦ hQx <| by
    rw [hQ, eval_mul, eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]))
  have hP' : (derivative P).eval x = P.eval x * ∑ m : Fin p, (x - η m)⁻¹ := by
    rw [hP, derivative_C_mul, eval_mul, derivative_prod_X_sub_C_eval Finset.univ η hxη, ← mul_assoc]
    simp [eval_mul, eval_C, eval_prod]
  have hQ' : (derivative Q).eval x = Q.eval x * ∑ k : Fin q, (x - ζ k)⁻¹ := by
    rw [hQ, derivative_C_mul, eval_mul, derivative_prod_X_sub_C_eval Finset.univ ζ hxζ, ← mul_assoc]
    simp [eval_mul, eval_C, eval_prod]
  have hev := hW.eq_zero
  rw [Polynomial.wronskian, eval_sub, eval_mul, eval_mul, hP', hQ'] at hev
  exact (sub_eq_zero.mp ((mul_eq_zero.mp
    (show Q.eval x * P.eval x * (∑ m : Fin p, (x - η m)⁻¹ - ∑ k : Fin q, (x - ζ k)⁻¹) = 0 by
      linear_combination hev)).resolve_left (mul_ne_zero hQx hPx))).symm

end ConjugationAndPositivity

section Witnesses

/-- Positive witness (`d = 1`, `x = ![-1, 1]`, `ζ = ![0]`): satisfies the stationary relation. -/
theorem witness_stationary_one : SatisfiesStationaryRelation ![(-1 : ℂ), 1] ![(0 : ℂ)] := by
  intro k; fin_cases k; simp [Fin.sum_univ_two]

/-- Positive witness (`d = 1`, `x = ![-1, 1]`, `ζ = ![0]`): satisfies the centroid relation. -/
theorem witness_centroid_one : SatisfiesCentroidRelation ![(-1 : ℂ), 1] ![(0 : ℂ)] := by
  simp [SatisfiesCentroidRelation, Fin.sum_univ_two]

/-- Positive witness (`d = 1`, `ζ = ![0]`): satisfies conjugation invariance. -/
theorem witness_isConjInvariant_one : IsConjInvariant ![(0 : ℂ)] :=
  ⟨Equiv.refl _, fun k ↦ by fin_cases k; simp⟩

/-- Positive witness (`d = 1`, `x = ![-1, 1]`, `ζ = ![0]`): `doublePoleResidue` equals `-1`. -/
theorem witness_doublePoleResidue_one : doublePoleResidue ![(-1 : ℂ), 1] ![(0 : ℂ)] 0 = -1 := by
  simp [doublePoleResidue, Fin.prod_univ_two]

/-- Positive witness (`d = 1`, `x = ![-1, 1]`, `ζ = ![0]`): `canonicalRational` is `z + z⁻¹`. -/
theorem witness_canonicalRational_one (z : ℂ) :
    canonicalRational ![(-1 : ℂ), 1] ![(0 : ℂ)] z = z + z⁻¹ := by
  simp [canonicalRational, witness_doublePoleResidue_one, div_eq_mul_inv]

/-- Sharpness witness (`d = 1`, `x = ![-1, 1]`, `ζ = ![1 / 2]`): fails stationary relation. -/
theorem witness_not_stationary_one :
    ¬ SatisfiesStationaryRelation ![(-1 : ℂ), 1] ![(1 / 2 : ℂ)] := by
  intro h; have h0 := h 0; simp [Fin.sum_univ_two] at h0; norm_num at h0

/-- Sharpness witness (`d = 1`, `x = ![-1, 1]`, `ζ = ![1 / 2]`): simple-pole residue is nonzero. -/
theorem witness_simplePoleResidue_ne_zero_one :
    simplePoleResidue ![(-1 : ℂ), 1] ![(1 / 2 : ℂ)] 0 ≠ 0 := by
  simp [simplePoleResidue, doublePoleResidue, Fin.prod_univ_two, Fin.sum_univ_two]; norm_num

/-- Negative witness (`d = 1`, `x = ![-1, 1]`, `ζ = ![1 / 2]`): fails the centroid relation. -/
theorem witness_not_centroid_one : ¬ SatisfiesCentroidRelation ![(-1 : ℂ), 1] ![(1 / 2 : ℂ)] := by
  simp [SatisfiesCentroidRelation, Fin.sum_univ_two]

/-- Negative witness (`d = 1`, `ζ = ![Complex.I]`): fails conjugation invariance. -/
theorem witness_not_isConjInvariant_one : ¬ IsConjInvariant ![Complex.I] := by
  rintro ⟨σ, hσ⟩; have h0 := hσ 0; rw [Subsingleton.elim (σ 0) 0] at h0
  simp [Complex.ext_iff] at h0; norm_num at h0

end Witnesses

end Complex.RationalCritical
