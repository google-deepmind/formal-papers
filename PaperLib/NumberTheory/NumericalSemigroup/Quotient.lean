module

public import PaperLib.NumberTheory.NumericalSemigroup.Apery
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Semigroup Polynomials, Apéry Multisection, and Quotient Numerical Semigroups

This module develops the semigroup polynomial `A_S(X) = 1 - (1 - X) * Φ_S(X)`, the residue-class
minimal representative function `aperyMin S s k = inf {u ∈ S | u ≡ k [MOD s]}` with its gap-counting
and root-of-unity multisection identities, and the quotient numerical semigroup
`S / d = {n ∈ ℕ | d * n ∈ S}` together with root-of-unity and rational Apéry genus formulas.

## Main declarations

- `AddSubmonoid.semigroupPolynomial`: the polynomial `1 - (1 - X) * S.gapPolynomial R` satisfying
  `(S.semigroupPolynomial R : R⟦X⟧) = (1 - X) * S.hilbertSeries R`, together with evaluation API
  and the coprime two-generator identity `AddSubmonoid.mul_semigroupPolynomial_closure_pair`.
- `AddSubmonoid.aperyMin`: minimal representative `inf {u ∈ S | u ≡ k [MOD s]}`, residue-class
  gap characterizations, Apéry geometric decompositions of `S.gapPolynomial R`, Selmer's genus
  formula `AddSubmonoid.numericalGenus_eq_sum_aperyMin_div`, root-of-unity multisection formulas
  `AddSubmonoid.sum_primitiveRoot_eval_gapPolynomial_mul`,
  `AddSubmonoid.pow_aperyMin_div_eq_one_add_sum_gapPolynomial`, and
  `AddSubmonoid.aperyMin_div_eq_sum_gapPolynomial`, and the two-generator formula
  `AddSubmonoid.aperyMin_closure_pair`.
- `AddSubmonoid.numericalQuotient`, `AddSubmonoid.IsNumericalSemigroup.numericalQuotient`:
  quotient submonoid `S / d` and closure of numerical semigroups under quotients.
- `AddSubmonoid.numericalGenus_numericalQuotient_eq_sum_range`,
  `AddSubmonoid.numericalGenus_numericalQuotient_eq_add_sum_Ico`,
  `AddSubmonoid.numericalGenus_numericalQuotient_eq_semigroupPolynomial`,
  `AddSubmonoid.sum_Ico_one_div_one_sub_primitiveRoot`,
  `AddSubmonoid.numericalGenus_numericalQuotient_eq_sub_hilbertRat`,
  `AddSubmonoid.mul_aperyMin_numericalQuotient`,
  `AddSubmonoid.numericalGenus_numericalQuotient_eq_sum_aperyMin`: root-of-unity and rational
  Apéry formulas for the genus of `S / d`, verified on `⟨3, 5⟩ / 2` and `⟨3, 5⟩ / 4`.

## References

* Gennadiy Ilyuta, *Numerical semigroups, Dedekind sums and Alexander polynomials of torus
  knots*, arXiv:2112.14098 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial PowerSeries

namespace AddSubmonoid

section SemigroupPolynomial

section Ring

variable (S : AddSubmonoid ℕ) (R : Type*) [Ring R]

/-- The semigroup polynomial `A_S(X) = 1 - (1 - X) * Φ_S(X)` of an additive submonoid `S ≤ ℕ`
over a ring `R`. When `S` is a numerical semigroup and `R` is commutative, its coercion to `R⟦X⟧`
equals `(1 - X) * H_S(X)`. -/
noncomputable def semigroupPolynomial : Polynomial R :=
  1 - (1 - Polynomial.X) * S.gapPolynomial R

/-- Definitional unfolding of `AddSubmonoid.semigroupPolynomial`. -/
theorem semigroupPolynomial_def :
    S.semigroupPolynomial R = 1 - (1 - Polynomial.X) * S.gapPolynomial R := by rfl

/-- The semigroup polynomial of `⊤ : AddSubmonoid ℕ` is `1`. -/
@[simp, grind =]
theorem semigroupPolynomial_top : (⊤ : AddSubmonoid ℕ).semigroupPolynomial R = 1 := by
  simp [semigroupPolynomial_def]

variable {S}

/-- When `S` is not a numerical semigroup, `S.semigroupPolynomial R` defaults to `1` since
`S.gapPolynomial R = 0`. -/
theorem semigroupPolynomial_of_not_isNumericalSemigroup (hS : ¬ S.IsNumericalSemigroup) :
    S.semigroupPolynomial R = 1 := by
  simp [semigroupPolynomial_def, gapPolynomial_of_not_isNumericalSemigroup R hS]

variable {R}

/-- Base change commutes with `semigroupPolynomial`. -/
theorem map_semigroupPolynomial {A : Type*} [Ring A] (f : R →+* A) (S : AddSubmonoid ℕ) :
    (S.semigroupPolynomial R).map f = S.semigroupPolynomial A := by
  simp [semigroupPolynomial_def, map_gapPolynomial]

/-- Evaluating `S.semigroupPolynomial R` at `1` over any ring `R` yields `1`. -/
@[simp, grind =]
theorem eval_one_semigroupPolynomial (S : AddSubmonoid ℕ) :
    (S.semigroupPolynomial R).eval 1 = 1 := by
  rw [semigroupPolynomial_def, Polynomial.eval_sub, Polynomial.eval_one, ← Polynomial.eval₂_id,
    Polynomial.eval₂_mul_noncomm _ _ fun _ ↦ Commute.one_right _]
  simp

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Evaluation formula for `S.semigroupPolynomial R` over a commutative ring `R`. -/
@[simp, grind =]
theorem eval_semigroupPolynomial (S : AddSubmonoid ℕ) (x : R) :
    (S.semigroupPolynomial R).eval x = 1 - (1 - x) * (S.gapPolynomial R).eval x := by
  simp [semigroupPolynomial_def]

/-- Coercing `S.semigroupPolynomial R` to `R⟦X⟧` yields `(1 - X) * S.hilbertSeries R` whenever
`S` is a numerical semigroup. -/
theorem coe_semigroupPolynomial_eq_one_sub_X_mul_hilbertSeries {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    ((S.semigroupPolynomial R : Polynomial R) : R⟦X⟧) =
      (1 - PowerSeries.X) * S.hilbertSeries R := by
  rw [one_sub_X_mul_hilbertSeries hS, semigroupPolynomial_def]
  simp [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_X]

/-- Polynomial relation `(1 - X) * Q_{S, d}(X) = P_d(X) * A_S(X)` in `ℤ[X]` for any nonempty
degree family `d`. -/
theorem one_sub_X_mul_hilbertNumerator_eq_mul_semigroupPolynomial (S : AddSubmonoid ℕ)
    {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℕ) :
    (1 - Polynomial.X) * S.hilbertNumerator d =
      hilbertDenominator ℤ d * S.semigroupPolynomial ℤ := by
  rw [one_sub_X_mul_hilbertNumerator, semigroupPolynomial_def]

/-- Two-generator polynomial identity for `semigroupPolynomial`: for positive coprime integers
`a, b`, `(1 - X^a) * (1 - X^b) * A_{⟨a, b⟩}(X) = (1 - X^{a * b}) * (1 - X)`. -/
theorem mul_semigroupPolynomial_closure_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    (1 - Polynomial.X ^ a) * (1 - Polynomial.X ^ b) *
        (closure ({a, b} : Set ℕ)).semigroupPolynomial R =
      (1 - Polynomial.X ^ (a * b)) * (1 - Polynomial.X) := by
  have hZ : (1 - Polynomial.X ^ a) * (1 - Polynomial.X ^ b) *
        (closure ({a, b} : Set ℕ)).semigroupPolynomial ℤ =
      (1 - Polynomial.X ^ (a * b)) * (1 - Polynomial.X) := by
    have hnum := one_sub_X_mul_hilbertNumerator_eq_mul_semigroupPolynomial
      (closure ({a, b} : Set ℕ)) ![a, b]
    rw [hilbertNumerator_closure_pair ha hb hab, hilbertDenominator_def, Fin.prod_univ_two] at hnum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hnum
    linear_combination -hnum
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hZ
  simpa [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_semigroupPolynomial]
    using hmap

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Over a field `K`, for `x ≠ 1`, dividing `A_S(x) - 1` by `x - 1` recovers `Φ_S(x)`. -/
theorem semigroupPolynomial_sub_one_div (S : AddSubmonoid ℕ) {x : K} (hx : x ≠ 1) :
    ((S.semigroupPolynomial K).eval x - 1) / (x - 1) = (S.gapPolynomial K).eval x := by
  have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eval_semigroupPolynomial]
  have hnum : 1 - (1 - x) * (S.gapPolynomial K).eval x - 1 =
      (x - 1) * (S.gapPolynomial K).eval x := by ring
  rw [hnum, mul_div_cancel_left₀ _ hsub]

/-- Rational evaluation formula for the semigroup polynomial of `⟨a, b⟩` at `x : K` whenever
`a, b > 0` are coprime and `x^a ≠ 1`, `x^b ≠ 1`. -/
theorem eval_semigroupPolynomial_closure_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) {x : K} (hxa : x ^ a ≠ 1) (hxb : x ^ b ≠ 1) :
    ((closure ({a, b} : Set ℕ)).semigroupPolynomial K).eval x =
      (1 - x ^ (a * b)) * (1 - x) / ((1 - x ^ a) * (1 - x ^ b)) := by
  have h := congrArg (Polynomial.eval x) (mul_semigroupPolynomial_closure_pair (R := K) ha hb hab)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X] at h
  have hden : (1 - x ^ a) * (1 - x ^ b) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hxa.symm) (sub_ne_zero.mpr hxb.symm)
  rw [eq_div_iff hden, mul_comm]
  exact h

end Field

end SemigroupPolynomial

section AperyMin

/-- The minimal representative `inf {u ∈ S | u ≡ k [MOD s]}` of `S` in the residue class of `k`
modulo `s` (defaulting to `0` if the residue class does not meet `S`). -/
noncomputable def aperyMin (S : AddSubmonoid ℕ) (s k : ℕ) : ℕ :=
  sInf {u : ℕ | u ∈ S ∧ u ≡ k [MOD s]}

/-- Definitional unfolding of `AddSubmonoid.aperyMin`. -/
theorem aperyMin_def (S : AddSubmonoid ℕ) (s k : ℕ) :
    S.aperyMin s k = sInf {u : ℕ | u ∈ S ∧ u ≡ k [MOD s]} := by rfl

/-- Since `0 ∈ S` and `0 ≡ 0 [MOD s]`, the minimal representative of residue class `0` is `0`. -/
@[simp, grind =]
theorem aperyMin_zero_right (S : AddSubmonoid ℕ) (s : ℕ) : S.aperyMin s 0 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨S.zero_mem, Nat.ModEq.refl 0⟩)

/-- `aperyMin` depends on `k` only through its congruence class modulo `s`. -/
theorem aperyMin_congr_modEq (S : AddSubmonoid ℕ) {s k₁ k₂ : ℕ} (h : k₁ ≡ k₂ [MOD s]) :
    S.aperyMin s k₁ = S.aperyMin s k₂ := by
  simp only [aperyMin_def]; congr 1; ext u
  exact and_congr_right fun _ ↦ ⟨fun hu ↦ hu.trans h, fun hu ↦ hu.trans h.symm⟩

/-- Reducing `k` modulo `s` leaves `S.aperyMin s k` unchanged. -/
theorem aperyMin_mod_eq (S : AddSubmonoid ℕ) (s k : ℕ) :
    S.aperyMin s (k % s) = S.aperyMin s k :=
  S.aperyMin_congr_modEq (Nat.mod_modEq k s)

/-- Any `u ∈ S` with `u ≡ k [MOD s]` is at least `S.aperyMin s k`. -/
theorem aperyMin_le_of_mem_of_modEq {S : AddSubmonoid ℕ} {s k u : ℕ} (hu : u ∈ S)
    (hmod : u ≡ k [MOD s]) :
    S.aperyMin s k ≤ u :=
  Nat.sInf_le ⟨hu, hmod⟩

/-- For a numerical semigroup `S` and `0 < s`, `S.aperyMin s k` is the least element of `S`
congruent to `k` modulo `s`. -/
theorem isLeast_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {s : ℕ}
    (hs_pos : 0 < s) (k : ℕ) :
    IsLeast {u : ℕ | u ∈ S ∧ u ≡ k [MOD s]} (S.aperyMin s k) :=
  ⟨Nat.sInf_mem (exists_mem_modEq hS hs_pos k), fun _ hu ↦ Nat.sInf_le hu⟩

/-- For a numerical semigroup `S` and `0 < s`, `S.aperyMin s k` belongs to `S`. -/
theorem aperyMin_mem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {s : ℕ}
    (hs_pos : 0 < s) (k : ℕ) :
    S.aperyMin s k ∈ S :=
  (isLeast_aperyMin hS hs_pos k).1.1

/-- For a numerical semigroup `S` and `0 < s`, `S.aperyMin s k ≡ k [MOD s]`. -/
theorem aperyMin_modEq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {s : ℕ}
    (hs_pos : 0 < s) (k : ℕ) :
    S.aperyMin s k ≡ k [MOD s] :=
  (isLeast_aperyMin hS hs_pos k).1.2

/-- For a numerical semigroup `S` and `k < s`, `S.aperyMin s k % s = k`. -/
theorem aperyMin_mod {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {s k : ℕ}
    (hk : k < s) :
    S.aperyMin s k % s = k := by
  have hmod := aperyMin_modEq hS (Nat.zero_lt_of_lt hk) k
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hk] at hmod

/-- Euclidean decomposition `s * (S.aperyMin s k / s) + k = S.aperyMin s k` when `k < s`. -/
theorem div_mul_add_eq_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {s k : ℕ}
    (hk : k < s) :
    s * (S.aperyMin s k / s) + k = S.aperyMin s k := by
  have h := Nat.div_add_mod (S.aperyMin s k) s
  rwa [aperyMin_mod hS hk] at h

/-- When `S` is a numerical semigroup, `s ∈ S`, and `0 < s`, `S.aperyMin s k` belongs to the
Apéry set `S.aperySet s`. -/
theorem aperyMin_mem_aperySet {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {s : ℕ}
    (hs : s ∈ S) (hs_pos : 0 < s) (k : ℕ) :
    S.aperyMin s k ∈ S.aperySet s := by
  have hleast := isLeast_aperyMin hS hs_pos k
  have hmod : S.aperyMin s k ≡ k [MOD s] := hleast.1.2
  refine (mem_aperySet_iff_isLeast hs hs_pos).mpr ⟨⟨hleast.1.1, Nat.ModEq.refl _⟩, ?_⟩
  exact fun t ⟨htS, htmod⟩ ↦ hleast.2 ⟨htS, htmod.trans hmod⟩

/-- Every element `u ∈ S.aperySet s` (with `s ∈ S`) equals `S.aperyMin s (u % s)`. -/
theorem eq_aperyMin_of_mem_aperySet {S : AddSubmonoid ℕ} {s : ℕ} (hs : s ∈ S) {u : ℕ}
    (hu : u ∈ S.aperySet s) : S.aperyMin s (u % s) = u := by
  have hs_pos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · simp at hu
    · exact hpos
  rw [aperyMin_mod_eq]
  exact ((mem_aperySet_iff_isLeast hs hs_pos).mp hu).csInf_eq

/-- For a numerical semigroup `S` and `s ∈ S`, `S.aperySet s` is the image of `{0, ..., s - 1}`
under `S.aperyMin s`. -/
theorem aperySet_eq_image_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {s : ℕ}
    (hs : s ∈ S) : S.aperySet s = (S.aperyMin s) '' Set.Iio s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  · ext u
    simp only [Set.mem_image, Set.mem_Iio]
    exact ⟨fun hu ↦ ⟨u % s, Nat.mod_lt u hs_pos, eq_aperyMin_of_mem_aperySet hs hu⟩,
      fun ⟨k, _, hk⟩ ↦ hk ▸ aperyMin_mem_aperySet hS hs hs_pos k⟩

/-- Residue-class membership criterion: for `s ∈ S` and `k < s`, `k + m * s ∈ S` if and only if
`S.aperyMin s k / s ≤ m`. -/
theorem add_mul_mem_iff_aperyMin_div_le {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {s : ℕ} (hs : s ∈ S) {k m : ℕ} (hk : k < s) :
    k + m * s ∈ S ↔ S.aperyMin s k / s ≤ m := by
  have hs_pos : 0 < s := Nat.zero_lt_of_lt hk
  have hdiv := div_mul_add_eq_aperyMin hS hk
  constructor
  · intro hmem
    have hmod : k + m * s ≡ k [MOD s] := by
      rw [Nat.ModEq, Nat.add_mul_mod_self_right]
    have hle := aperyMin_le_of_mem_of_modEq hmem hmod
    rw [← hdiv, mul_comm m s] at hle
    have hmul : s * (S.aperyMin s k / s) ≤ s * m := by omega
    exact Nat.le_of_mul_le_mul_left hmul hs_pos
  · intro hle
    let q := S.aperyMin s k / s
    have hq_div : s * q + k = S.aperyMin s k := hdiv
    have hdecomp : k + m * s = S.aperyMin s k + (m - q) • s := by
      have hsub : (q + (m - q)) * s = m * s := by rw [Nat.add_sub_of_le hle]
      calc
        k + m * s = k + (q + (m - q)) * s := by rw [hsub]
        _ = (s * q + k) + (m - q) * s := by ring
        _ = S.aperyMin s k + (m - q) • s := by rw [hq_div, smul_eq_mul]
    rw [hdecomp]
    exact S.add_mem (aperyMin_mem hS hs_pos k) (S.nsmul_mem hs _)

/-- Residue-class gap characterization: for `s ∈ S` and `k < s`, `k + m * s` is a gap of `S` if
and only if `m < S.aperyMin s k / s`. -/
theorem add_mul_mem_numericalGaps_iff_lt_aperyMin_div {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {s : ℕ} (hs : s ∈ S) {k m : ℕ} (hk : k < s) :
    k + m * s ∈ S.numericalGaps ↔ m < S.aperyMin s k / s := by
  rw [mem_numericalGaps, add_mul_mem_iff_aperyMin_div_le hS hs hk, not_le]

/-- Explicit enumeration of the gaps of `S` in the residue class `k mod s` (`k < s`) as
`{k + m * s | m < S.aperyMin s k / s}`. -/
theorem modEq_inter_numericalGaps_eq_image {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {s : ℕ} (hs : s ∈ S) {k : ℕ} (hk : k < s) :
    {n : ℕ | n ≡ k [MOD s]} ∩ S.numericalGaps =
      (fun m ↦ k + m * s) '' Set.Iio (S.aperyMin s k / s) := by
  ext n
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨hmod, hgap⟩
    have hn_mod : n % s = k := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hk] at hmod
    have hn_eq : k + (n / s) * s = n := by
      have h := Nat.div_add_mod n s
      rw [hn_mod, mul_comm] at h
      omega
    refine ⟨n / s, ?_, hn_eq⟩
    rwa [← add_mul_mem_numericalGaps_iff_lt_aperyMin_div hS hs hk, hn_eq]
  · rintro ⟨m, hm, rfl⟩
    refine ⟨?_, (add_mul_mem_numericalGaps_iff_lt_aperyMin_div hS hs hk).mpr hm⟩
    rw [Nat.ModEq, Nat.add_mul_mod_self_right]

/-- The residue class `k mod s` (`k < s`) contains no gaps of `S` if and only if
`S.aperyMin s k / s = 0` (i.e. `k ∈ S`). -/
theorem modEq_inter_numericalGaps_eq_empty_iff {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {s : ℕ} (hs : s ∈ S) {k : ℕ} (hk : k < s) :
    {n : ℕ | n ≡ k [MOD s]} ∩ S.numericalGaps = ∅ ↔ S.aperyMin s k / s = 0 := by
  rw [modEq_inter_numericalGaps_eq_image hS hs hk, Set.image_eq_empty]
  rcases Nat.eq_zero_or_pos (S.aperyMin s k / s) with h0 | hpos
  · simp [h0]
  · refine ⟨fun hemp ↦ absurd ?_ (Set.eq_empty_iff_forall_notMem.mp hemp 0), fun h0 ↦ by omega⟩
    exact hpos

/-- Two-generator formula for `aperyMin`: for coprime `a, b` and `k < b`,
`(closure {a, b}).aperyMin b (a * k % b) = a * k`. -/
theorem aperyMin_closure_pair {a b k : ℕ} (hab : a.Coprime b) (hk : k < b) :
    (closure ({a, b} : Set ℕ)).aperyMin b (a * k % b) = a * k := by
  have hb_mem : b ∈ closure ({a, b} : Set ℕ) := subset_closure (by simp)
  have hap : a * k ∈ (closure ({a, b} : Set ℕ)).aperySet b := by
    rw [Set.pair_comm a b, aperySet_closure_pair hab.symm]
    exact ⟨k, hk, mul_comm k a⟩
  exact eq_aperyMin_of_mem_aperySet hb_mem hap

end AperyMin

section GapPolynomialApery

section Semiring

variable {R : Type*} [Semiring R]

/-- Residue-class geometric-sum decomposition of `S.gapPolynomial R` with respect to a positive
element `s ∈ S`. -/
theorem gapPolynomial_eq_sum_aperyMin_geom {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {s : ℕ} (hs : s ∈ S) (hs_pos : 0 < s) :
    S.gapPolynomial R =
      ∑ k ∈ Finset.range s,
        Polynomial.X ^ k * ∑ m ∈ Finset.range (S.aperyMin s k / s), (Polynomial.X ^ s) ^ m := by
  classical
  ext n
  rw [coeff_gapPolynomial hS n]
  have hcoeff_sum : ∀ (t : Finset ℕ) (f : ℕ → Polynomial R),
      (∑ i ∈ t, f i).coeff n = ∑ i ∈ t, (f i).coeff n := fun t f ↦ by
    rw [← Polynomial.lcoeff_apply, map_sum]; rfl
  rw [hcoeff_sum]
  have hterm : ∀ k : ℕ,
      (Polynomial.X ^ k * ∑ m ∈ Finset.range (S.aperyMin s k / s),
          ((Polynomial.X : Polynomial R) ^ s) ^ m).coeff n =
        ∑ m ∈ Finset.range (S.aperyMin s k / s),
          if n = k + m * s then (1 : R) else 0 := by
    intro k
    rw [Finset.mul_sum, hcoeff_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← pow_mul, mul_comm s m, ← pow_add, Polynomial.coeff_X_pow]
  simp_rw [hterm]
  let k₀ := n % s
  let m₀ := n / s
  have hk₀ : k₀ < s := Nat.mod_lt n hs_pos
  have hn_eq : n = k₀ + m₀ * s := by
    have h := Nat.div_add_mod n s
    dsimp only [k₀, m₀]
    rw [mul_comm] at h
    omega
  rw [Finset.sum_eq_single k₀]
  · have hinner :
        (∑ m ∈ Finset.range (S.aperyMin s k₀ / s),
          if n = k₀ + m * s then (1 : R) else 0) =
        if m₀ < S.aperyMin s k₀ / s then 1 else 0 := by
      have heq_m : ∀ m, (n = k₀ + m * s) ↔ m = m₀ := fun m ↦ by
        rw [hn_eq, add_right_inj]
        exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right hs_pos h.symm, fun h ↦ by rw [h]⟩
      simp_rw [heq_m]
      by_cases hm₀ : m₀ < S.aperyMin s k₀ / s
      · rw [Finset.sum_eq_single m₀]
        · simp [hm₀]
        · intro m _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hm₀) hnot
      · simp only [hm₀, ↓reduceIte]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hne : m ≠ m₀ := fun h ↦ hm₀ (h ▸ Finset.mem_range.mp hm)
        simp [hne]
    rw [hinner]
    have hmem : n ∈ S ↔ S.aperyMin s k₀ / s ≤ m₀ := by
      conv_lhs => rw [hn_eq]
      exact add_mul_mem_iff_aperyMin_div_le hS hs hk₀
    by_cases hnS : n ∈ S
    · have hnot : ¬ m₀ < S.aperyMin s k₀ / s := not_lt.mpr (hmem.mp hnS)
      simp [hnS, hnot]
    · have hlt : m₀ < S.aperyMin s k₀ / s := not_le.mp (hmem.not.mp hnS)
      simp [hnS, hlt]
  · intro k hk hne
    rw [Finset.mem_range] at hk
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hneq : n ≠ k + m * s := by
      intro heq
      have hmod : n % s = k := by
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      exact hne hmod.symm
    simp [hneq]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hk₀) hnot

/-- Positive-residue form (`Finset.Ico 1 s`) of `gapPolynomial_eq_sum_aperyMin_geom`. -/
theorem gapPolynomial_eq_sum_Ico_aperyMin_geom {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {s : ℕ} (hs : s ∈ S) (hs_pos : 0 < s) :
    S.gapPolynomial R =
      ∑ k ∈ Finset.Ico 1 s,
        Polynomial.X ^ k * ∑ m ∈ Finset.range (S.aperyMin s k / s), (Polynomial.X ^ s) ^ m := by
  rw [gapPolynomial_eq_sum_aperyMin_geom hS hs hs_pos, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot hs_pos]
  simp

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Telescoped Apéry identity `(X^s - 1) * Φ_S(X) = ∑_{k=1}^{s-1} (X^{aperyMin S s k} - X^k)` for
any numerical semigroup `S` and positive `s ∈ S`. -/
theorem X_pow_sub_one_mul_gapPolynomial_eq_sum_aperyMin {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {s : ℕ} (hs : s ∈ S) (hs_pos : 0 < s) :
    (Polynomial.X ^ s - 1) * S.gapPolynomial R =
      ∑ k ∈ Finset.Ico 1 s, (Polynomial.X ^ S.aperyMin s k - Polynomial.X ^ k) := by
  rw [gapPolynomial_eq_sum_Ico_aperyMin_geom hS hs hs_pos, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < s := (Finset.mem_Ico.mp hk).2
  have hgeom : ((Polynomial.X : Polynomial R) ^ s - 1) *
      ∑ m ∈ Finset.range (S.aperyMin s k / s), ((Polynomial.X : Polynomial R) ^ s) ^ m =
      (Polynomial.X : Polynomial R) ^ (s * (S.aperyMin s k / s)) - 1 := by
    rw [mul_comm, geom_sum_mul, ← pow_mul]
  calc
    ((Polynomial.X : Polynomial R) ^ s - 1) *
        (Polynomial.X ^ k *
          ∑ m ∈ Finset.range (S.aperyMin s k / s), ((Polynomial.X : Polynomial R) ^ s) ^ m)
      = Polynomial.X ^ k *
          (((Polynomial.X : Polynomial R) ^ s - 1) *
            ∑ m ∈ Finset.range (S.aperyMin s k / s), ((Polynomial.X : Polynomial R) ^ s) ^ m) := by
        ring
    _ = Polynomial.X ^ k * ((Polynomial.X : Polynomial R) ^ (s * (S.aperyMin s k / s)) - 1) := by
        rw [hgeom]
    _ = Polynomial.X ^ (s * (S.aperyMin s k / s) + k) - Polynomial.X ^ k := by
        rw [mul_sub, mul_one, ← pow_add, add_comm]
    _ = Polynomial.X ^ S.aperyMin s k - Polynomial.X ^ k := by
        rw [div_mul_add_eq_aperyMin hS hk_lt]

/-- Full-range (`Finset.range s`) variant of
`X_pow_sub_one_mul_gapPolynomial_eq_sum_aperyMin`. -/
theorem X_pow_sub_one_mul_gapPolynomial_eq_sum_range_aperyMin {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {s : ℕ} (hs : s ∈ S) (hs_pos : 0 < s) :
    (Polynomial.X ^ s - 1) * S.gapPolynomial R =
      ∑ k ∈ Finset.range s, (Polynomial.X ^ S.aperyMin s k - Polynomial.X ^ k) := by
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hs_pos, aperyMin_zero_right,
    sub_self, zero_add, X_pow_sub_one_mul_gapPolynomial_eq_sum_aperyMin hS hs hs_pos]

/-- Root-of-unity evaluation of `S.gapPolynomial R`: whenever `ζ ^ s = 1` for a positive `s ∈ S`,
`Φ_S(ζ) = ∑_{k=1}^{s-1} (aperyMin S s k / s) * ζ^k`. -/
theorem eval_gapPolynomial_of_pow_eq_one {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {s : ℕ} (hs : s ∈ S) (hs_pos : 0 < s) {ζ : R} (hζ : ζ ^ s = 1) :
    (S.gapPolynomial R).eval ζ =
      ∑ k ∈ Finset.Ico 1 s, ((S.aperyMin s k / s : ℕ) : R) * ζ ^ k := by
  rw [gapPolynomial_eq_sum_Ico_aperyMin_geom hS hs hs_pos, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, hζ, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, mul_comm]

/-- Full-range (`Finset.range s`) variant of `eval_gapPolynomial_of_pow_eq_one`. -/
theorem eval_gapPolynomial_of_pow_eq_one_range {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {s : ℕ} (hs : s ∈ S) (hs_pos : 0 < s) {ζ : R}
    (hζ : ζ ^ s = 1) :
    (S.gapPolynomial R).eval ζ =
      ∑ k ∈ Finset.range s, ((S.aperyMin s k / s : ℕ) : R) * ζ ^ k := by
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hs_pos, aperyMin_zero_right,
    Nat.zero_div, Nat.cast_zero, zero_mul, zero_add,
    eval_gapPolynomial_of_pow_eq_one hS hs hs_pos hζ]

/-- **Selmer's genus formula**: for any numerical semigroup `S` and positive `s ∈ S`,
`S.numericalGenus = ∑_{k=1}^{s-1} (S.aperyMin s k / s)`. -/
theorem numericalGenus_eq_sum_aperyMin_div {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {s : ℕ} (hs : s ∈ S) (hs_pos : 0 < s) :
    S.numericalGenus = ∑ k ∈ Finset.Ico 1 s, S.aperyMin s k / s := by
  apply Nat.cast_injective (R := ℤ)
  rw [← eval_one_gapPolynomial (R := ℤ) hS,
    eval_gapPolynomial_of_pow_eq_one hS hs hs_pos (one_pow s), Nat.cast_sum]
  simp

/-- Full-range (`Finset.range s`) variant of Selmer's genus formula
`numericalGenus_eq_sum_aperyMin_div`. -/
theorem numericalGenus_eq_sum_range_aperyMin_div {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {s : ℕ} (hs : s ∈ S) (hs_pos : 0 < s) :
    S.numericalGenus = ∑ k ∈ Finset.range s, S.aperyMin s k / s := by
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hs_pos, aperyMin_zero_right,
    Nat.zero_div, zero_add, numericalGenus_eq_sum_aperyMin_div hS hs hs_pos]

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Rational Apéry formula for `Φ_S(q)` over a field `K` whenever `q^s ≠ 1` (`s ∈ S`, `0 < s`). -/
theorem eval_gapPolynomial_eq_div_sum_aperyMin {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {s : ℕ} (hs : s ∈ S) (hs_pos : 0 < s) {q : K}
    (hq : q ^ s ≠ 1) :
    (S.gapPolynomial K).eval q =
      (∑ k ∈ Finset.Ico 1 s, (q ^ S.aperyMin s k - q ^ k)) / (q ^ s - 1) := by
  have h := congrArg (Polynomial.eval q)
    (X_pow_sub_one_mul_gapPolynomial_eq_sum_aperyMin (R := K) hS hs hs_pos)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_finsetSum] at h
  rw [eq_div_iff (sub_ne_zero.mpr hq), mul_comm]
  exact h

private lemma sum_primitiveRoot_inv_pow_mul_pow {s : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ s)
    {k r : ℕ} (hk : k < s) (hr : r < s) :
    (∑ j ∈ Finset.range s, (ζ ^ j)⁻¹ ^ k * (ζ ^ j) ^ r) =
      if r = k then (s : K) else 0 := by
  have hs_pos : 0 < s := Nat.zero_lt_of_lt hk
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hs_pos.ne'
  have hterm : ∀ j : ℕ, (ζ ^ j)⁻¹ ^ k * (ζ ^ j) ^ r = ((ζ ^ k)⁻¹ * ζ ^ r) ^ j := fun j ↦ by
    rw [inv_pow, ← pow_mul, mul_comm j k, pow_mul, ← inv_pow, ← pow_mul, mul_comm j r, pow_mul,
      ← mul_pow]
  simp_rw [hterm]
  by_cases hrk : r = k
  · subst hrk
    have hone : (ζ ^ r)⁻¹ * ζ ^ r = 1 := inv_mul_cancel₀ (pow_ne_zero r hζ0)
    simp [hone]
  · simp only [hrk, ↓reduceIte]
    let ξ : K := (ζ ^ k)⁻¹ * ζ ^ r
    have hξ_pow : ξ ^ s = 1 := by
      have hks : (ζ ^ k) ^ s = 1 := by rw [← pow_mul, mul_comm k s, pow_mul, hζ.pow_eq_one, one_pow]
      have hrs : (ζ ^ r) ^ s = 1 := by rw [← pow_mul, mul_comm r s, pow_mul, hζ.pow_eq_one, one_pow]
      rw [mul_pow, inv_pow, hks, hrs, inv_one, mul_one]
    have hξ_ne : ξ ≠ 1 := by
      intro h1
      have heq : ζ ^ r = ζ ^ k := by
        calc
          ζ ^ r = ζ ^ k * (ζ ^ k)⁻¹ * ζ ^ r := by
            rw [mul_inv_cancel₀ (pow_ne_zero k hζ0), one_mul]
          _ = ζ ^ k * ξ := by simp [ξ, mul_assoc]
          _ = ζ ^ k := by rw [h1, mul_one]
      exact hrk (hζ.pow_inj hr hk heq)
    have hmul : (ξ - 1) * ∑ j ∈ Finset.range s, ξ ^ j = 0 := by
      rw [mul_comm, geom_sum_mul, hξ_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hξ_ne)

end Field

section Multisection

variable {K : Type*} [Field K] [CharZero K]

/-- **Root-of-unity multisection of the gap polynomial**: for a primitive `s`-th root of unity
`ζ` in a characteristic-zero field `K`, `s ∈ S`, and `k < s`, averaging `(ζ^j)^{-k} * Φ_S(ζ^j q)`
isolates the residue-class geometric sum `q^k * ∑_{m < aperyMin S s k / s} (q^s)^m`. -/
theorem sum_primitiveRoot_eval_gapPolynomial_mul {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {s : ℕ} (hs : s ∈ S) {ζ : K} (hζ : IsPrimitiveRoot ζ s)
    {k : ℕ} (hk : k < s) (q : K) :
    (1 / (s : K)) *
        ∑ j ∈ Finset.range s, (ζ ^ j)⁻¹ ^ k * (S.gapPolynomial K).eval (ζ ^ j * q) =
      q ^ k * ∑ m ∈ Finset.range (S.aperyMin s k / s), (q ^ s) ^ m := by
  have hs_pos : 0 < s := Nat.zero_lt_of_lt hk
  have hs_ne : (s : K) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
  have heval : ∀ j : ℕ,
      (S.gapPolynomial K).eval (ζ ^ j * q) =
        ∑ r ∈ Finset.range s,
          (ζ ^ j) ^ r * (q ^ r * ∑ m ∈ Finset.range (S.aperyMin s r / s), (q ^ s) ^ m) := by
    intro j
    rw [gapPolynomial_eq_sum_aperyMin_geom (R := K) hS hs hs_pos, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpow_s : (ζ ^ j * q) ^ s = q ^ s := by
      rw [mul_pow, ← pow_mul, mul_comm j s, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, hpow_s]
    rw [mul_pow, mul_assoc]
  have hcollapse :
      (∑ j ∈ Finset.range s, (ζ ^ j)⁻¹ ^ k * (S.gapPolynomial K).eval (ζ ^ j * q)) =
        (s : K) * (q ^ k * ∑ m ∈ Finset.range (S.aperyMin s k / s), (q ^ s) ^ m) := by
    have hstep : ∀ j : ℕ,
        (ζ ^ j)⁻¹ ^ k * (S.gapPolynomial K).eval (ζ ^ j * q) =
          ∑ r ∈ Finset.range s,
            ((ζ ^ j)⁻¹ ^ k * (ζ ^ j) ^ r) *
              (q ^ r * ∑ m ∈ Finset.range (S.aperyMin s r / s), (q ^ s) ^ m) := fun j ↦ by
      rw [heval j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
    simp_rw [hstep]
    rw [Finset.sum_comm, Finset.sum_eq_single k]
    · rw [← Finset.sum_mul, sum_primitiveRoot_inv_pow_mul_pow hζ hk hk, ite_eq_left rfl]
    · intro r hr hne
      rw [← Finset.sum_mul,
        sum_primitiveRoot_inv_pow_mul_pow hζ hk (Finset.mem_range.mp hr), ite_eq_right hne,
        zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  rw [hcollapse]
  field_simp [hs_ne]

/-- **Apéry exponent multisection identity**: for `q ≠ 0` and a primitive `s`-th root of unity
`ζ` in a characteristic-zero field `K` (`s ∈ S`, `k < s`),
`q^{s * (aperyMin S s k / s)} = 1 + (q^s - 1) / (s * q^k) * ∑_j (ζ^j)^{-k} Φ_S(ζ^j q)`. -/
theorem pow_aperyMin_div_eq_one_add_sum_gapPolynomial {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {s : ℕ} (hs : s ∈ S) {ζ : K} (hζ : IsPrimitiveRoot ζ s)
    {k : ℕ} (hk : k < s) {q : K} (hq : q ≠ 0) :
    q ^ (s * (S.aperyMin s k / s)) =
      1 + (q ^ s - 1) / ((s : K) * q ^ k) *
        ∑ j ∈ Finset.range s, (ζ ^ j)⁻¹ ^ k * (S.gapPolynomial K).eval (ζ ^ j * q) := by
  have hs_pos : 0 < s := Nat.zero_lt_of_lt hk
  have hs_ne : (s : K) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
  have hqk_ne : q ^ k ≠ 0 := pow_ne_zero k hq
  have hsum := sum_primitiveRoot_eval_gapPolynomial_mul hS hs hζ hk q
  have hsum' :
      (∑ j ∈ Finset.range s, (ζ ^ j)⁻¹ ^ k * (S.gapPolynomial K).eval (ζ ^ j * q)) =
        (s : K) * q ^ k * ∑ m ∈ Finset.range (S.aperyMin s k / s), (q ^ s) ^ m := by
    have h := congrArg ((s : K) * ·) hsum
    rwa [← mul_assoc, mul_one_div_cancel hs_ne, one_mul, ← mul_assoc] at h
  have hgeom : (q ^ s - 1) * ∑ m ∈ Finset.range (S.aperyMin s k / s), (q ^ s) ^ m =
      q ^ (s * (S.aperyMin s k / s)) - 1 := by
    rw [mul_comm, geom_sum_mul, ← pow_mul]
  rw [hsum']
  have hcancel :
      (q ^ s - 1) / ((s : K) * q ^ k) *
          ((s : K) * q ^ k * ∑ m ∈ Finset.range (S.aperyMin s k / s), (q ^ s) ^ m) =
        (q ^ s - 1) * ∑ m ∈ Finset.range (S.aperyMin s k / s), (q ^ s) ^ m := by
    field_simp [hs_ne, hqk_ne]
  rw [hcancel, hgeom]
  ring

/-- **Fourier formula for Apéry quotients**: for a primitive `s`-th root of unity `ζ` in a
characteristic-zero field `K` (`s ∈ S`, `k < s`),
`(aperyMin S s k / s : K) = (1 / s) * ∑_{j=0}^{s-1} (ζ^j)^{-k} Φ_S(ζ^j)`. -/
theorem aperyMin_div_eq_sum_gapPolynomial {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {s : ℕ} (hs : s ∈ S) {ζ : K} (hζ : IsPrimitiveRoot ζ s)
    {k : ℕ} (hk : k < s) :
    ((S.aperyMin s k / s : ℕ) : K) =
      (1 / (s : K)) * ∑ j ∈ Finset.range s, (ζ ^ j)⁻¹ ^ k * (S.gapPolynomial K).eval (ζ ^ j) := by
  have h := sum_primitiveRoot_eval_gapPolynomial_mul hS hs hζ hk 1
  simpa using h.symm

end Multisection

end GapPolynomialApery

section NumericalQuotient

/-- The quotient `S / d = {n ∈ ℕ | d * n ∈ S}` of an additive submonoid `S ≤ ℕ` by `d : ℕ`. -/
def numericalQuotient (S : AddSubmonoid ℕ) (d : ℕ) : AddSubmonoid ℕ :=
  S.comap (AddMonoidHom.mulLeft d)

/-- Definitional unfolding of `AddSubmonoid.numericalQuotient`. -/
theorem numericalQuotient_def (S : AddSubmonoid ℕ) (d : ℕ) :
    S.numericalQuotient d = S.comap (AddMonoidHom.mulLeft d) := by rfl

/-- Membership characterization for `S.numericalQuotient d`: `n ∈ S / d ↔ d * n ∈ S`. -/
@[simp, grind =]
theorem mem_numericalQuotient_iff {S : AddSubmonoid ℕ} {d n : ℕ} :
    n ∈ S.numericalQuotient d ↔ d * n ∈ S := Iff.rfl

/-- Taking the quotient by `1` leaves `S` unchanged. -/
@[simp, grind =]
theorem numericalQuotient_one (S : AddSubmonoid ℕ) : S.numericalQuotient 1 = S := by ext n; simp

/-- Taking the quotient by `0` gives the full monoid `⊤ : AddSubmonoid ℕ` since `0 ∈ S`. -/
@[simp, grind =]
theorem numericalQuotient_zero (S : AddSubmonoid ℕ) : S.numericalQuotient 0 = ⊤ := by ext n; simp

/-- Any quotient of `⊤ : AddSubmonoid ℕ` is `⊤`. -/
@[simp, grind =]
theorem numericalQuotient_top (d : ℕ) : (⊤ : AddSubmonoid ℕ).numericalQuotient d = ⊤ := by
  ext n; simp

/-- Iterated quotients compose multiplicatively: `(S / d₁) / d₂ = S / (d₁ * d₂)`. -/
theorem numericalQuotient_numericalQuotient (S : AddSubmonoid ℕ) (d₁ d₂ : ℕ) :
    (S.numericalQuotient d₁).numericalQuotient d₂ = S.numericalQuotient (d₁ * d₂) := by
  ext n; simp [mul_assoc]

/-- The quotient `S.numericalQuotient d` of a numerical semigroup `S` by any `d : ℕ` is again a
numerical semigroup. -/
theorem IsNumericalSemigroup.numericalQuotient {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (d : ℕ) :
    (S.numericalQuotient d).IsNumericalSemigroup := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · refine (isNumericalSemigroup_iff_exists_bound _).mpr ⟨S.numericalConductor, fun n hn ↦ ?_⟩
    rw [mem_numericalQuotient_iff]
    refine mem_of_numericalConductor_le hS (hn.trans ?_)
    simpa using Nat.mul_le_mul_right n hd

section GenusRootOfUnity

variable {K : Type*} [Field K] [CharZero K]

/-- For a primitive `d`-th root of unity `ζ` (`0 < d`) in a characteristic-zero field `K`,
`∑_{k=1}^{d-1} 1 / (1 - ζ^k) = (d - 1) / 2`. -/
theorem sum_Ico_one_div_one_sub_primitiveRoot {d : ℕ} (hd : 0 < d) {ζ : K}
    (hζ : IsPrimitiveRoot ζ d) :
    (∑ k ∈ Finset.Ico 1 d, (1 : K) / (1 - ζ ^ k)) = ((d : K) - 1) / 2 := by
  have hrev :
      (∑ k ∈ Finset.Ico 1 d, (1 : K) / (1 - ζ ^ (d - k))) =
        ∑ k ∈ Finset.Ico 1 d, (1 : K) / (1 - ζ ^ k) := by
    refine Finset.sum_nbij (fun k ↦ d - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
      dsimp only at heq
      omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Ico] at hk
      exact ⟨d - k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
        by dsimp only; omega⟩
  have hdouble :
      (∑ k ∈ Finset.Ico 1 d, (1 : K) / (1 - ζ ^ k)) +
          ∑ k ∈ Finset.Ico 1 d, (1 : K) / (1 - ζ ^ k) =
        (d : K) - 1 := by
    nth_rw 2 [← hrev]
    rw [← Finset.sum_add_distrib]
    have hpair : ∀ k ∈ Finset.Ico 1 d,
        (1 : K) / (1 - ζ ^ k) + (1 : K) / (1 - ζ ^ (d - k)) = 1 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hzk : ζ ^ k ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) hk.2
      have hzdk : ζ ^ (d - k) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      have h1 : 1 - ζ ^ k ≠ 0 := sub_ne_zero.mpr hzk.symm
      have h2 : 1 - ζ ^ (d - k) ≠ 0 := sub_ne_zero.mpr hzdk.symm
      have hmul : ζ ^ k * ζ ^ (d - k) = 1 := by
        rw [← pow_add, Nat.add_sub_of_le hk.2.le, hζ.pow_eq_one]
      field_simp [h1, h2]
      linear_combination -hmul
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_sub hd, Nat.cast_one]
  rw [eq_div_iff (two_ne_zero : (2 : K) ≠ 0)]
  linear_combination hdouble

/-- **Root-of-unity genus formula for `S / d`** (Adeniran et al.): for a numerical semigroup `S`,
`0 < d`, and a primitive `d`-th root of unity `ζ` in a characteristic-zero field `K`,
`g(S / d) = (1 / d) * ∑_{k=0}^{d-1} Φ_S(ζ^k)`. -/
theorem numericalGenus_numericalQuotient_eq_sum_range {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : IsPrimitiveRoot ζ d) :
    ((S.numericalQuotient d).numericalGenus : K) =
      (1 / (d : K)) * ∑ k ∈ Finset.range d, (S.gapPolynomial K).eval (ζ ^ k) := by
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have heval : ∀ k : ℕ,
      (S.gapPolynomial K).eval (ζ ^ k) =
        ∑ g ∈ hS.finite_numericalGaps.toFinset, (ζ ^ g) ^ k := fun k ↦ by
    rw [gapPolynomial_of_isNumericalSemigroup K hS, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul, mul_comm k g, pow_mul]
  simp_rw [heval]
  rw [Finset.sum_comm]
  have hinner : ∀ g : ℕ,
      (∑ k ∈ Finset.range d, (ζ ^ g) ^ k) = if d ∣ g then (d : K) else 0 := by
    intro g
    by_cases hdvd : d ∣ g
    · have h1 : ζ ^ g = 1 := (hζ.pow_eq_one_iff_dvd g).mpr hdvd
      simp [hdvd, h1]
    · simp only [hdvd, ↓reduceIte]
      have hne1 : ζ ^ g ≠ 1 := (hζ.pow_eq_one_iff_dvd g).not.mpr hdvd
      have hmul : (ζ ^ g - 1) * ∑ k ∈ Finset.range d, (ζ ^ g) ^ k = 0 := by
        rw [mul_comm, geom_sum_mul, ← pow_mul, mul_comm g d, pow_mul, hζ.pow_eq_one, one_pow,
          sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)
  simp_rw [hinner]
  classical
  have hfilter :
      (∑ g ∈ hS.finite_numericalGaps.toFinset, if d ∣ g then (d : K) else 0) =
        ((hS.finite_numericalGaps.toFinset.filter (d ∣ ·)).card : K) * (d : K) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hfilter]
  have hcard :
      ((hS.numericalQuotient d).finite_numericalGaps.toFinset).card =
        (hS.finite_numericalGaps.toFinset.filter (d ∣ ·)).card := by
    have himg :
        ((hS.numericalQuotient d).finite_numericalGaps.toFinset).image (d * ·) =
          hS.finite_numericalGaps.toFinset.filter (d ∣ ·) := by
      ext g
      simp only [Finset.mem_image, Set.Finite.mem_toFinset, mem_numericalGaps,
        mem_numericalQuotient_iff, Finset.mem_filter]
      exact ⟨fun ⟨n, hn, hgn⟩ ↦ ⟨hgn ▸ hn, n, hgn.symm⟩,
        fun ⟨hg, n, hgn⟩ ↦ ⟨n, hgn ▸ hg, hgn.symm⟩⟩
    rw [← himg, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne')]
  have hgenus :
      (S.numericalQuotient d).numericalGenus =
        ((hS.numericalQuotient d).finite_numericalGaps.toFinset).card := by
    rw [numericalGenus_def,
      Set.ncard_eq_toFinset_card _ (hS.numericalQuotient d).finite_numericalGaps]
  rw [hgenus, hcard]
  field_simp [hd_ne]

/-- Separating the `k = 0` term in the root-of-unity genus formula:
`g(S / d) = (1 / d) * (g(S) + ∑_{k=1}^{d-1} Φ_S(ζ^k))`. -/
theorem numericalGenus_numericalQuotient_eq_add_sum_Ico {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : IsPrimitiveRoot ζ d) :
    ((S.numericalQuotient d).numericalGenus : K) =
      (1 / (d : K)) *
        ((S.numericalGenus : K) + ∑ k ∈ Finset.Ico 1 d, (S.gapPolynomial K).eval (ζ ^ k)) := by
  rw [numericalGenus_numericalQuotient_eq_sum_range hS hd hζ, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot hd, pow_zero, eval_one_gapPolynomial hS]

/-- Semigroup-polynomial form of the genus of `S / d`:
`g(S / d) = (1 / d) * (g(S) + ∑_{k=1}^{d-1} (A_S(ζ^k) - 1) / (ζ^k - 1))`. -/
theorem numericalGenus_numericalQuotient_eq_semigroupPolynomial {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : IsPrimitiveRoot ζ d) :
    ((S.numericalQuotient d).numericalGenus : K) =
      (1 / (d : K)) *
        ((S.numericalGenus : K) +
          ∑ k ∈ Finset.Ico 1 d, ((S.semigroupPolynomial K).eval (ζ ^ k) - 1) / (ζ ^ k - 1)) := by
  rw [numericalGenus_numericalQuotient_eq_add_sum_Ico hS hd hζ]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  exact (semigroupPolynomial_sub_one_div S (hζ.pow_ne_one_of_pos_of_lt (by omega) hk.2)).symm

/-- Rational Hilbert-series form of the genus of `S / d`:
`g(S / d) = (1 / d) * (g(S) + (d - 1) / 2 - ∑_{k=1}^{d-1} A_S(ζ^k) / (1 - ζ^k))`. -/
theorem numericalGenus_numericalQuotient_eq_sub_hilbertRat {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : IsPrimitiveRoot ζ d) :
    ((S.numericalQuotient d).numericalGenus : K) =
      (1 / (d : K)) *
        ((S.numericalGenus : K) + ((d : K) - 1) / 2 -
          ∑ k ∈ Finset.Ico 1 d, (S.semigroupPolynomial K).eval (ζ ^ k) / (1 - ζ ^ k)) := by
  rw [numericalGenus_numericalQuotient_eq_semigroupPolynomial hS hd hζ]
  have hrewrite :
      (∑ k ∈ Finset.Ico 1 d, ((S.semigroupPolynomial K).eval (ζ ^ k) - 1) / (ζ ^ k - 1)) =
        (∑ k ∈ Finset.Ico 1 d, (1 : K) / (1 - ζ ^ k)) -
          ∑ k ∈ Finset.Ico 1 d, (S.semigroupPolynomial K).eval (ζ ^ k) / (1 - ζ ^ k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hzk : ζ ^ k ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) hk.2
    have h1 : ζ ^ k - 1 ≠ 0 := sub_ne_zero.mpr hzk
    have h2 : 1 - ζ ^ k ≠ 0 := sub_ne_zero.mpr hzk.symm
    field_simp [h1, h2]
    ring
  rw [hrewrite, sum_Ico_one_div_one_sub_primitiveRoot hd hζ]
  ring

end GenusRootOfUnity

section GenusApery

/-- Scaling law for minimal residue representatives under `numericalQuotient`: for all `d, s, i`,
`d * (S / d).aperyMin s i = S.aperyMin (d * s) (d * i)`. -/
theorem mul_aperyMin_numericalQuotient (S : AddSubmonoid ℕ) (d s i : ℕ) :
    d * (S.numericalQuotient d).aperyMin s i = S.aperyMin (d * s) (d * i) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · let A : Set ℕ := {v : ℕ | v ∈ S.numericalQuotient d ∧ v ≡ i [MOD s]}
    let B : Set ℕ := {u : ℕ | u ∈ S ∧ u ≡ d * i [MOD d * s]}
    change d * sInf A = sInf B
    have hB_eq : B = (d * ·) '' A := by
      ext u
      simp only [B, A, Set.mem_ofPred_eq, Set.mem_image, mem_numericalQuotient_iff]
      constructor
      · rintro ⟨huS, humod⟩
        have hdvd : d ∣ u := by
          have hmod_d : u ≡ d * i [MOD d] := humod.of_dvd (dvd_mul_right d s)
          rw [Nat.ModEq, Nat.mul_mod_right] at hmod_d
          exact Nat.dvd_of_mod_eq_zero hmod_d
        obtain ⟨v, rfl⟩ := hdvd
        refine ⟨v, ⟨huS, ?_⟩, rfl⟩
        rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at humod
        exact mul_left_cancel₀ hd.ne' humod
      · rintro ⟨v, ⟨hvS, hvmod⟩, rfl⟩
        refine ⟨hvS, ?_⟩
        rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hvmod]
    rcases A.eq_empty_or_nonempty with hA_empty | hA_ne
    · rw [hB_eq, hA_empty, Set.image_empty, Nat.sInf_empty, mul_zero]
    · have hB_ne : B.Nonempty := hB_eq ▸ hA_ne.image _
      apply le_antisymm
      · have hmemB : sInf B ∈ (d * ·) '' A := by
          rw [← hB_eq]
          exact Nat.sInf_mem hB_ne
        obtain ⟨v, hvA, hv_eq⟩ := hmemB
        rw [← hv_eq]
        exact Nat.mul_le_mul_left d (Nat.sInf_le hvA)
      · refine Nat.sInf_le ?_
        rw [hB_eq]
        exact ⟨sInf A, Nat.sInf_mem hA_ne, rfl⟩

/-- Quotient equality `(S / d).aperyMin s i / s = S.aperyMin (d * s) (d * i) / (d * s)` whenever
`0 < d`. -/
theorem aperyMin_div_numericalQuotient (S : AddSubmonoid ℕ) {d : ℕ} (hd : 0 < d) (s i : ℕ) :
    (S.numericalQuotient d).aperyMin s i / s = S.aperyMin (d * s) (d * i) / (d * s) := by
  rw [← mul_aperyMin_numericalQuotient S d s i, Nat.mul_div_mul_left _ _ hd]

/-- **Rational Apéry genus formula for `S / d`**: for any numerical semigroup `S`, `0 < d`, and
any positive `s ∈ S / d` (equivalently `d * s ∈ S` with `0 < s`),
`g(S / d) = ∑_{i=1}^{s-1} (S.aperyMin (d * s) (d * i) / (d * s))`. -/
theorem numericalGenus_numericalQuotient_eq_sum_aperyMin {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : 0 < d) {s : ℕ}
    (hs : s ∈ S.numericalQuotient d) (hs_pos : 0 < s) :
    (S.numericalQuotient d).numericalGenus =
      ∑ i ∈ Finset.Ico 1 s, S.aperyMin (d * s) (d * i) / (d * s) := by
  rw [numericalGenus_eq_sum_aperyMin_div (hS.numericalQuotient d) hs hs_pos]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact aperyMin_div_numericalQuotient S hd s i

/-- Full-range (`Finset.range s`) variant of
`numericalGenus_numericalQuotient_eq_sum_aperyMin`. -/
theorem numericalGenus_numericalQuotient_eq_sum_range_aperyMin {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : 0 < d) {s : ℕ}
    (hs : s ∈ S.numericalQuotient d) (hs_pos : 0 < s) :
    (S.numericalQuotient d).numericalGenus =
      ∑ i ∈ Finset.range s, S.aperyMin (d * s) (d * i) / (d * s) := by
  rw [numericalGenus_eq_sum_range_aperyMin_div (hS.numericalQuotient d) hs hs_pos]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact aperyMin_div_numericalQuotient S hd s i

end GenusApery

section Witnesses

private lemma mem_closure_three_five_iff (n : ℕ) :
    n ∈ closure ({3, 5} : Set ℕ) ↔ n = 0 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ 8 ≤ n := by
  have hf := frobeniusNumber_iff.mp
    (frobeniusNumber_pair (m := 3) (n := 5) (by decide) (by decide) (by decide))
  by_cases hn : n ≤ 7
  · simp only [mem_closure_pair, smul_eq_mul]
    interval_cases n <;> norm_num
    all_goals first | omega | exact ⟨1, 0, rfl⟩ | exact ⟨0, 1, rfl⟩ | exact ⟨2, 0, rfl⟩
  · exact ⟨fun _ ↦ .inr (.inr (.inr (.inr (by omega)))), fun _ ↦ hf.2 n (by omega)⟩

/-- Concrete witness: the quotient `(closure {3, 5}).numericalQuotient 2` equals `⟨3, 4, 5⟩` and
has genus `2`. -/
theorem numericalGenus_numericalQuotient_closure_three_five_two :
    ((closure ({3, 5} : Set ℕ)).numericalQuotient 2).numericalGenus = 2 := by
  have hgaps : ((closure ({3, 5} : Set ℕ)).numericalQuotient 2).numericalGaps = {1, 2} := by
    ext n
    rw [mem_numericalGaps, mem_numericalQuotient_iff, mem_closure_three_five_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  rw [numericalGenus_def, hgaps]; norm_num

/-- Concrete witness: the quotient `(closure {3, 5}).numericalQuotient 4` equals `⟨2, 3⟩` and
has genus `1`. -/
theorem numericalGenus_numericalQuotient_closure_three_five_four :
    ((closure ({3, 5} : Set ℕ)).numericalQuotient 4).numericalGenus = 1 := by
  have hgaps : ((closure ({3, 5} : Set ℕ)).numericalQuotient 4).numericalGaps = {1} := by
    ext n
    rw [mem_numericalGaps, mem_numericalQuotient_iff, mem_closure_three_five_iff]
    simp only [Set.mem_singleton_iff]; omega
  rw [numericalGenus_def, hgaps]; norm_num

/-- Sanity check verifying both the root-of-unity genus formula (over `ℚ` at `ζ = -1`) and the
rational Apéry genus formula (at `s = 3 ∈ ⟨3, 5⟩ / 2`) on `⟨3, 5⟩ / 2`. -/
example :
    (((closure ({3, 5} : Set ℕ)).numericalQuotient 2).numericalGenus : ℚ) =
        (1 / (2 : ℚ)) *
          ∑ k ∈ Finset.range 2, ((closure ({3, 5} : Set ℕ)).gapPolynomial ℚ).eval ((-1 : ℚ) ^ k) ∧
      ((closure ({3, 5} : Set ℕ)).numericalQuotient 2).numericalGenus =
        ∑ i ∈ Finset.Ico 1 3, (closure ({3, 5} : Set ℕ)).aperyMin 6 (2 * i) / 6 := by
  have hS : (closure ({3, 5} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide)
  have hζ : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  have hs3 : 3 ∈ (closure ({3, 5} : Set ℕ)).numericalQuotient 2 := by
    rw [mem_numericalQuotient_iff, mem_closure_three_five_iff]; omega
  exact ⟨numericalGenus_numericalQuotient_eq_sum_range hS (by decide) hζ,
    numericalGenus_numericalQuotient_eq_sum_aperyMin hS (by decide) hs3 (by decide)⟩

end Witnesses

end NumericalQuotient

end AddSubmonoid
