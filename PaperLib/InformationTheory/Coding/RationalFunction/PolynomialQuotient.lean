module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Polynomial.Quotient

import Mathlib.RingTheory.AdjoinRoot

/-!
# Polynomial Quotients, Chinese Remainder Decomposition, and Truncated Valuations

This module develops the polynomial-ring foundations for simultaneous multiplicity rational
function codes over a field `F`:

1. **Truncated root-multiplicity valuations (`Polynomial.truncVal`, `Polynomial.quotTruncVal`,
   `Polynomial.vecTruncVal`)**: the precision-`k` truncated valuation `min (p.rootMultiplicity α) k`
   (guarded to `k` at `p = 0`), its descent to the quotient ring
   `F[X] ⧸ Ideal.span {(X - C α) ^ k}`, and the coordinatewise minimum over `Fin ℓ` (`ℓ > 0`).
2. **Chinese Remainder decomposition (`Polynomial.quotProdEquivPi`,
   `Polynomial.quotModPowEquivPi`)**: the ring isomorphism from
   `F[X] ⧸ Ideal.span {∏ j : ι, m j}` onto `(j : ι) → F[X] ⧸ Ideal.span {m j}` for pairwise
   coprime moduli `m : ι → F[X]`, specialized to powers `(X - C (α j)) ^ lam j` at distinct
   evaluation points `α : ι → F`.
3. **Canonical quotient remainders and degree-bounded subsets (`Polynomial.quotRem`,
   `Polynomial.polyModDegLe`, `Polynomial.natCard_polyQuot`, `Polynomial.ncard_polyModDegLe`)**:
   unique Euclidean remainder representatives modulo `m`, degree-bounded quotient subsets
   `{x | ∂(x rem m) ≤ C}`, and their exact cardinalities over finite fields.

## Main declarations

* `Polynomial.truncVal`, `Polynomial.truncVal_zero`, `Polynomial.truncVal_of_ne_zero`,
  `Polynomial.truncVal_le`, `Polynomial.truncVal_eq_self_iff`, `Polynomial.le_truncVal_iff`,
  `Polynomial.le_truncVal_iff_of_le`, `Polynomial.truncVal_mul`,
  `Polynomial.truncVal_mul_of_ne_zero`, `Polynomial.truncVal_X_sub_C_pow_mul`,
  `Polynomial.truncVal_neg`, `Polynomial.truncVal_add`, `Polynomial.truncVal_eq_of_sub_mem`.
* `Polynomial.quotTruncVal`, `Polynomial.quotTruncVal_mk`, `Polynomial.quotTruncVal_zero`,
  `Polynomial.quotTruncVal_le`, `Polynomial.quotTruncVal_eq_self_iff`,
  `Polynomial.le_quotTruncVal_iff`, `Polynomial.le_quotTruncVal_iff_factor`,
  `Polynomial.quotTruncVal_neg`, `Polynomial.quotTruncVal_add`.
* `Polynomial.vecTruncVal`, `Polynomial.vecTruncVal_zero`, `Polynomial.vecTruncVal_le`,
  `Polynomial.vecTruncVal_le_quotTruncVal`, `Polynomial.vecTruncVal_eq_self_iff`,
  `Polynomial.le_vecTruncVal_iff`, `Polynomial.vecTruncVal_neg`, `Polynomial.vecTruncVal_add`.
* `Polynomial.quotProdEquivPi`, `Polynomial.quotProdEquivPi_def`, `Polynomial.quotProdEquivPi_mk`,
  `Polynomial.quotProdEquivPi_symm_mk`, `Polynomial.quotProdEquivPi_apply`,
  `Polynomial.factor_quotProdEquivPi_symm`, `Polynomial.quotProdEquivPi_symm_eq_iff`,
  `Polynomial.quotModPowEquivPi`, `Polynomial.quotModPowEquivPi_def`,
  `Polynomial.quotModPowEquivPi_mk`, `Polynomial.quotModPowEquivPi_symm_mk`.
* `Polynomial.quotRem`, `Polynomial.quotRem_mk`, `Polynomial.mk_quotRem`,
  `Polynomial.quotRem_zero`, `Polynomial.degree_quotRem_lt`, `Polynomial.quotRem_eq_zero_iff`,
  `Polynomial.mk_quotRem_quotProdEquivPi_symm`.
* `Polynomial.polyModDegLe`, `Polynomial.mem_polyModDegLe_iff`,
  `Polynomial.zero_mem_polyModDegLe`, `Polynomial.polyModDegLe_eq_singleton_zero_of_lt_zero`,
  `Polynomial.polyModDegLe_eq_univ_of_natDegree_le`, `Polynomial.natCard_polyQuot`,
  `Polynomial.ncard_polyModDegLe`.

## References

* Matteo Abbondati, Eleonora Guerrini, Romain Lebreton, *Simultaneous Rational Function Codes:
  Improved Analysis Beyond Half the Minimum Distance with Multiplicities and Poles*,
  arXiv:2508.05284 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Polynomial

section TruncatedValuation

variable {F : Type*} [Field F]

/-- The valuation of `p : F[X]` at `α : F` truncated to precision `k : ℕ`, defined as
`min (p.rootMultiplicity α) k` for `p ≠ 0` and `k` for `p = 0`. -/
def truncVal (α : F) (k : ℕ) (p : F[X]) : ℕ := by
  classical
  exact if p = 0 then k else min (p.rootMultiplicity α) k

/-- The truncated valuation of the zero polynomial equals the precision bound `k`. -/
@[simp, grind =]
theorem truncVal_zero (α : F) (k : ℕ) : truncVal α k (0 : F[X]) = k := by
  classical
  simp [truncVal]

/-- For a nonzero polynomial `p`, `truncVal α k p` equals `min (p.rootMultiplicity α) k`. -/
theorem truncVal_of_ne_zero {α : F} {k : ℕ} {p : F[X]} (hp : p ≠ 0) :
    truncVal α k p = min (p.rootMultiplicity α) k := by
  classical
  simp [truncVal, hp]

/-- The truncated valuation `truncVal α k p` never exceeds the precision bound `k`. -/
theorem truncVal_le (α : F) (k : ℕ) (p : F[X]) : truncVal α k p ≤ k := by
  by_cases hp : p = 0
  · simp [hp]
  · simp [truncVal_of_ne_zero hp]

/-- `truncVal α k p` equals `k` if and only if `(X - C α) ^ k ∣ p`. -/
theorem truncVal_eq_self_iff (α : F) (k : ℕ) (p : F[X]) :
    truncVal α k p = k ↔ (X - C α) ^ k ∣ p := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [truncVal_of_ne_zero hp, min_eq_right_iff, le_rootMultiplicity_iff hp]

/-- Lower bound characterization for `Polynomial.truncVal`: `j ≤ truncVal α k p` holds if and
only if `j ≤ k` and `(X - C α) ^ j ∣ p`. -/
theorem le_truncVal_iff (α : F) (j k : ℕ) (p : F[X]) :
    j ≤ truncVal α k p ↔ j ≤ k ∧ (X - C α) ^ j ∣ p := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [truncVal_of_ne_zero hp, le_min_iff, le_rootMultiplicity_iff hp, and_comm]

/-- When `j ≤ k`, `j ≤ truncVal α k p` holds if and only if `(X - C α) ^ j ∣ p`. -/
theorem le_truncVal_iff_of_le (α : F) {j k : ℕ} (hj : j ≤ k) (p : F[X]) :
    j ≤ truncVal α k p ↔ (X - C α) ^ j ∣ p := by
  rw [le_truncVal_iff, and_iff_right hj]

/-- Multiplicativity of `Polynomial.truncVal`: `truncVal α k (p * q)` equals
`min (truncVal α k p + truncVal α k q) k`. -/
theorem truncVal_mul (α : F) (k : ℕ) (p q : F[X]) :
    truncVal α k (p * q) = min (truncVal α k p + truncVal α k q) k := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  rw [truncVal_of_ne_zero hpq, truncVal_of_ne_zero hp, truncVal_of_ne_zero hq,
    rootMultiplicity_mul hpq]
  omega

/-- For nonzero polynomials `p` and `q`, `truncVal α k (p * q)` equals
`min (p.rootMultiplicity α + q.rootMultiplicity α) k`. -/
theorem truncVal_mul_of_ne_zero {α : F} (k : ℕ) {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    truncVal α k (p * q) = min (p.rootMultiplicity α + q.rootMultiplicity α) k := by
  rw [truncVal_of_ne_zero (mul_ne_zero hp hq), rootMultiplicity_mul (mul_ne_zero hp hq)]

/-- Shifting a polynomial by `(X - C α) ^ j` increases `truncVal α k` by `j`, truncated at `k`. -/
theorem truncVal_X_sub_C_pow_mul (α : F) (j k : ℕ) (p : F[X]) :
    truncVal α k ((X - C α) ^ j * p) = min (j + truncVal α k p) k := by
  by_cases hp : p = 0
  · simp [hp]
  have hne : (X - C α) ^ j * p ≠ 0 :=
    mul_ne_zero ((monic_X_sub_C α).pow j).ne_zero hp
  rw [truncVal_of_ne_zero hne, truncVal_of_ne_zero hp, mul_comm,
    rootMultiplicity_mul_X_sub_C_pow hp, add_comm]
  omega

/-- Negation preserves `Polynomial.truncVal`. -/
@[simp]
theorem truncVal_neg (α : F) (k : ℕ) (p : F[X]) : truncVal α k (-p) = truncVal α k p := by
  refine le_antisymm ?_ ?_ <;> rw [le_truncVal_iff]
  · have h := (le_truncVal_iff α (truncVal α k (-p)) k (-p)).mp le_rfl
    exact ⟨h.1, dvd_neg.mp h.2⟩
  · have h := (le_truncVal_iff α (truncVal α k p) k p).mp le_rfl
    exact ⟨h.1, dvd_neg.mpr h.2⟩

/-- Ultrametric inequality for `Polynomial.truncVal`:
`min (truncVal α k p) (truncVal α k q) ≤ truncVal α k (p + q)`. -/
theorem truncVal_add (α : F) (k : ℕ) (p q : F[X]) :
    min (truncVal α k p) (truncVal α k q) ≤ truncVal α k (p + q) := by
  rw [le_truncVal_iff]
  have hp := (le_truncVal_iff α (truncVal α k p) k p).mp le_rfl
  have hq := (le_truncVal_iff α (truncVal α k q) k q).mp le_rfl
  refine ⟨(min_le_left _ _).trans hp.1, dvd_add ?_ ?_⟩
  · exact (pow_dvd_pow (X - C α) (min_le_left _ _)).trans hp.2
  · exact (pow_dvd_pow (X - C α) (min_le_right _ _)).trans hq.2

/-- `truncVal α k` is invariant under congruence modulo `(X - C α) ^ k`. -/
theorem truncVal_eq_of_sub_mem {α : F} {k : ℕ} {p q : F[X]}
    (hpq : p - q ∈ Ideal.span {(X - C α) ^ k}) :
    truncVal α k p = truncVal α k q := by
  have hle : ∀ a b : F[X], a - b ∈ Ideal.span {(X - C α) ^ k} →
      truncVal α k a ≤ truncVal α k b := by
    intro a b hab
    have ha : truncVal α k a ≤ truncVal α k a := le_rfl
    rw [le_truncVal_iff] at ha
    have hdvd : (X - C α) ^ truncVal α k a ∣ b := by
      have h1 : (X - C α) ^ truncVal α k a ∣ a - b :=
        (pow_dvd_pow (X - C α) ha.1).trans (Ideal.mem_span_singleton.mp hab)
      simpa using dvd_sub ha.2 h1
    exact (le_truncVal_iff α (truncVal α k a) k b).mpr ⟨ha.1, hdvd⟩
  exact le_antisymm (hle p q hpq) (hle q p (neg_sub p q ▸ Submodule.neg_mem _ hpq))

/-- Truncated valuation at `α` of precision `k` descended to `F[X] ⧸ Ideal.span {(X - C α) ^ k}`.
-/
def quotTruncVal (α : F) (k : ℕ) : (F[X] ⧸ Ideal.span {(X - C α) ^ k}) → ℕ :=
  Quotient.lift (truncVal α k) fun _ _ hab ↦
    truncVal_eq_of_sub_mem ((Submodule.quotientRel_def _).mp hab)

/-- Evaluation of `Polynomial.quotTruncVal` on a quotient representative. -/
@[simp, grind =]
theorem quotTruncVal_mk (α : F) (k : ℕ) (p : F[X]) :
    quotTruncVal α k (Ideal.Quotient.mk (Ideal.span {(X - C α) ^ k}) p) = truncVal α k p :=
  rfl

/-- The quotient truncated valuation of `0` equals `k`. -/
@[simp, grind =]
theorem quotTruncVal_zero (α : F) (k : ℕ) :
    quotTruncVal α k (0 : F[X] ⧸ Ideal.span {(X - C α) ^ k}) = k :=
  truncVal_zero α k

/-- The quotient truncated valuation never exceeds `k`. -/
theorem quotTruncVal_le (α : F) (k : ℕ) (x : F[X] ⧸ Ideal.span {(X - C α) ^ k}) :
    quotTruncVal α k x ≤ k := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact truncVal_le α k p

/-- `quotTruncVal α k x` equals `k` if and only if `x = 0`. -/
theorem quotTruncVal_eq_self_iff (α : F) (k : ℕ) (x : F[X] ⧸ Ideal.span {(X - C α) ^ k}) :
    quotTruncVal α k x = k ↔ x = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotTruncVal_mk, truncVal_eq_self_iff, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

/-- Lower bound characterization for `Polynomial.quotTruncVal`: `j ≤ quotTruncVal α k x` holds if
and only if `j ≤ k` and `x` is divisible by `mk ((X - C α) ^ j)` in the quotient ring. -/
theorem le_quotTruncVal_iff (α : F) (j k : ℕ) (x : F[X] ⧸ Ideal.span {(X - C α) ^ k}) :
    j ≤ quotTruncVal α k x ↔
      j ≤ k ∧ ∃ y : F[X] ⧸ Ideal.span {(X - C α) ^ k},
        x = Ideal.Quotient.mk (Ideal.span {(X - C α) ^ k}) ((X - C α) ^ j) * y := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotTruncVal_mk, le_truncVal_iff]
  refine and_congr_right fun hj ↦ ⟨?_, ?_⟩
  · rintro ⟨q, rfl⟩
    exact ⟨Ideal.Quotient.mk _ q, by rw [map_mul]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
    have hdvd : (X - C α) ^ j ∣ p - (X - C α) ^ j * q :=
      (pow_dvd_pow (X - C α) hj).trans hy
    simpa using dvd_add hdvd (dvd_mul_right ((X - C α) ^ j) q)

/-- When `j ≤ k`, `j ≤ quotTruncVal α k x` holds if and only if `x` vanishes under the canonical
quotient projection modulo `(X - C α) ^ j`. -/
theorem le_quotTruncVal_iff_factor (α : F) {j k : ℕ} (hj : j ≤ k)
    (x : F[X] ⧸ Ideal.span {(X - C α) ^ k}) :
    j ≤ quotTruncVal α k x ↔
      Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (X - C α) hj)) x = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotTruncVal_mk, le_truncVal_iff_of_le α hj, Ideal.Quotient.factor_mk,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- Negation preserves `Polynomial.quotTruncVal`. -/
@[simp]
theorem quotTruncVal_neg (α : F) (k : ℕ) (x : F[X] ⧸ Ideal.span {(X - C α) ^ k}) :
    quotTruncVal α k (-x) = quotTruncVal α k x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact truncVal_neg α k p

/-- Ultrametric inequality for `Polynomial.quotTruncVal`:
`min (quotTruncVal α k x) (quotTruncVal α k y) ≤ quotTruncVal α k (x + y)`. -/
theorem quotTruncVal_add (α : F) (k : ℕ) (x y : F[X] ⧸ Ideal.span {(X - C α) ^ k}) :
    min (quotTruncVal α k x) (quotTruncVal α k y) ≤ quotTruncVal α k (x + y) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact truncVal_add α k p q

/-- Coordinatewise minimum of `Polynomial.quotTruncVal` across a nonempty vector
`v : Fin ℓ → F[X] ⧸ Ideal.span {(X - C α) ^ k}`. -/
def vecTruncVal {ℓ : ℕ} (hℓ : 0 < ℓ) (α : F) (k : ℕ)
    (v : Fin ℓ → F[X] ⧸ Ideal.span {(X - C α) ^ k}) : ℕ :=
  Finset.univ.inf' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ fun i ↦ quotTruncVal α k (v i)

/-- The vector truncated valuation of the zero vector equals `k`. -/
@[simp, grind =]
theorem vecTruncVal_zero {ℓ : ℕ} (hℓ : 0 < ℓ) (α : F) (k : ℕ) :
    vecTruncVal hℓ α k 0 = k := by
  simp only [vecTruncVal, Pi.zero_apply, quotTruncVal_zero]
  exact Finset.inf'_const _ k

/-- The vector truncated valuation never exceeds `k`. -/
theorem vecTruncVal_le {ℓ : ℕ} (hℓ : 0 < ℓ) (α : F) (k : ℕ)
    (v : Fin ℓ → F[X] ⧸ Ideal.span {(X - C α) ^ k}) :
    vecTruncVal hℓ α k v ≤ k :=
  (Finset.inf'_le _ (Finset.mem_univ ⟨0, hℓ⟩)).trans (quotTruncVal_le α k (v ⟨0, hℓ⟩))

/-- `vecTruncVal hℓ α k v` is bounded above by each coordinate's truncated valuation. -/
theorem vecTruncVal_le_quotTruncVal {ℓ : ℕ} (hℓ : 0 < ℓ) (α : F) (k : ℕ)
    (v : Fin ℓ → F[X] ⧸ Ideal.span {(X - C α) ^ k}) (i : Fin ℓ) :
    vecTruncVal hℓ α k v ≤ quotTruncVal α k (v i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Lower bound characterization for `Polynomial.vecTruncVal`: `j ≤ vecTruncVal hℓ α k v` holds
if and only if `j ≤ quotTruncVal α k (v i)` for every coordinate `i`. -/
theorem le_vecTruncVal_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (α : F) (j k : ℕ)
    (v : Fin ℓ → F[X] ⧸ Ideal.span {(X - C α) ^ k}) :
    j ≤ vecTruncVal hℓ α k v ↔ ∀ i : Fin ℓ, j ≤ quotTruncVal α k (v i) :=
  ⟨fun h i ↦ h.trans (vecTruncVal_le_quotTruncVal hℓ α k v i),
    fun h ↦ Finset.le_inf' _ _ fun i _ ↦ h i⟩

/-- `vecTruncVal hℓ α k v` equals `k` if and only if `v = 0`. -/
theorem vecTruncVal_eq_self_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (α : F) (k : ℕ)
    (v : Fin ℓ → F[X] ⧸ Ideal.span {(X - C α) ^ k}) :
    vecTruncVal hℓ α k v = k ↔ v = 0 := by
  rw [le_antisymm_iff, and_iff_right (vecTruncVal_le hℓ α k v), le_vecTruncVal_iff, funext_iff]
  simp only [Pi.zero_apply]
  refine forall_congr' fun i ↦ ?_
  rw [← quotTruncVal_eq_self_iff α k (v i), le_antisymm_iff,
    and_iff_right (quotTruncVal_le α k (v i))]

/-- Negation preserves `Polynomial.vecTruncVal`. -/
@[simp]
theorem vecTruncVal_neg {ℓ : ℕ} (hℓ : 0 < ℓ) (α : F) (k : ℕ)
    (v : Fin ℓ → F[X] ⧸ Ideal.span {(X - C α) ^ k}) :
    vecTruncVal hℓ α k (-v) = vecTruncVal hℓ α k v := by
  simp [vecTruncVal]

/-- Ultrametric inequality for `Polynomial.vecTruncVal`:
`min (vecTruncVal hℓ α k u) (vecTruncVal hℓ α k v) ≤ vecTruncVal hℓ α k (u + v)`. -/
theorem vecTruncVal_add {ℓ : ℕ} (hℓ : 0 < ℓ) (α : F) (k : ℕ)
    (u v : Fin ℓ → F[X] ⧸ Ideal.span {(X - C α) ^ k}) :
    min (vecTruncVal hℓ α k u) (vecTruncVal hℓ α k v) ≤ vecTruncVal hℓ α k (u + v) := by
  rw [le_vecTruncVal_iff]
  intro i
  refine le_trans (min_le_min ?_ ?_) (quotTruncVal_add α k (u i) (v i))
  · exact vecTruncVal_le_quotTruncVal hℓ α k u i
  · exact vecTruncVal_le_quotTruncVal hℓ α k v i

end TruncatedValuation

section ChineseRemainder

variable {F : Type*} [Field F]

/-- **Chinese Remainder Theorem** for pairwise coprime polynomials `m : ι → F[X]`: canonical ring
isomorphism `F[X] ⧸ Ideal.span {∏ j : ι, m j} ≃+* ((j : ι) → F[X] ⧸ Ideal.span {m j})`. -/
def quotProdEquivPi {ι : Type*} [Fintype ι] {m : ι → F[X]}
    (hm : Pairwise fun i j ↦ IsCoprime (m i) (m j)) :
    F[X] ⧸ Ideal.span {∏ j : ι, m j} ≃+* ((j : ι) → F[X] ⧸ Ideal.span {m j}) :=
  (Ideal.quotEquivOfEq (Ideal.iInf_span_singleton hm).symm).trans
    (Ideal.quotientInfRingEquivPiQuotient (fun j ↦ Ideal.span {m j})
      fun i j hij ↦ (Ideal.isCoprime_span_singleton_iff (m i) (m j)).mpr (hm hij))

/-- Definitional expansion of `Polynomial.quotProdEquivPi`. -/
theorem quotProdEquivPi_def {ι : Type*} [Fintype ι] {m : ι → F[X]}
    (hm : Pairwise fun i j ↦ IsCoprime (m i) (m j)) :
    quotProdEquivPi hm =
      (Ideal.quotEquivOfEq (Ideal.iInf_span_singleton hm).symm).trans
        (Ideal.quotientInfRingEquivPiQuotient (fun j ↦ Ideal.span {m j})
          fun i j hij ↦ (Ideal.isCoprime_span_singleton_iff (m i) (m j)).mpr (hm hij)) :=
  rfl

/-- Evaluation of `Polynomial.quotProdEquivPi` on a polynomial residue class. -/
@[simp, grind =]
theorem quotProdEquivPi_mk {ι : Type*} [Fintype ι] {m : ι → F[X]}
    (hm : Pairwise fun i j ↦ IsCoprime (m i) (m j)) (p : F[X]) :
    quotProdEquivPi hm (Ideal.Quotient.mk (Ideal.span {∏ j : ι, m j}) p) =
      fun j ↦ Ideal.Quotient.mk (Ideal.span {m j}) p :=
  rfl

/-- Evaluation of `(Polynomial.quotProdEquivPi hm).symm` on a constant tuple of residue classes. -/
@[simp]
theorem quotProdEquivPi_symm_mk {ι : Type*} [Fintype ι] {m : ι → F[X]}
    (hm : Pairwise fun i j ↦ IsCoprime (m i) (m j)) (p : F[X]) :
    (quotProdEquivPi hm).symm (fun j ↦ Ideal.Quotient.mk (Ideal.span {m j}) p) =
      Ideal.Quotient.mk (Ideal.span {∏ j : ι, m j}) p := by
  apply (quotProdEquivPi hm).injective
  simp

/-- The `j`-th coordinate of `Polynomial.quotProdEquivPi hm x` is the canonical quotient projection
`Ideal.Quotient.factor`. -/
theorem quotProdEquivPi_apply {ι : Type*} [Fintype ι] {m : ι → F[X]}
    (hm : Pairwise fun i j ↦ IsCoprime (m i) (m j))
    (x : F[X] ⧸ Ideal.span {∏ j : ι, m j}) (j : ι) :
    quotProdEquivPi hm x j =
      Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr (Finset.dvd_prod_of_mem m (Finset.mem_univ j)))
        x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Canonical quotient projection of `(Polynomial.quotProdEquivPi hm).symm y` onto the `j`-th
factor recovers `y j`. -/
theorem factor_quotProdEquivPi_symm {ι : Type*} [Fintype ι] {m : ι → F[X]}
    (hm : Pairwise fun i j ↦ IsCoprime (m i) (m j))
    (y : (j : ι) → F[X] ⧸ Ideal.span {m j}) (j : ι) :
    Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr (Finset.dvd_prod_of_mem m (Finset.mem_univ j)))
        ((quotProdEquivPi hm).symm y) = y j := by
  rw [← quotProdEquivPi_apply hm, RingEquiv.apply_symm_apply]

/-- Characterization of `(Polynomial.quotProdEquivPi hm).symm y = x` via coordinatewise
projections. -/
theorem quotProdEquivPi_symm_eq_iff {ι : Type*} [Fintype ι] {m : ι → F[X]}
    (hm : Pairwise fun i j ↦ IsCoprime (m i) (m j))
    (y : (j : ι) → F[X] ⧸ Ideal.span {m j}) (x : F[X] ⧸ Ideal.span {∏ j : ι, m j}) :
    (quotProdEquivPi hm).symm y = x ↔ ∀ j, quotProdEquivPi hm x j = y j := by
  rw [RingEquiv.symm_apply_eq, eq_comm, funext_iff]

/-- Chinese Remainder ring isomorphism specialized to powers `(X - C (α j)) ^ lam j` at
distinct evaluation points `α : ι → F`. -/
def quotModPowEquivPi {ι : Type*} [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) :
    F[X] ⧸ Ideal.span {∏ j : ι, (X - C (α j)) ^ lam j} ≃+*
      ((j : ι) → F[X] ⧸ Ideal.span {(X - C (α j)) ^ lam j}) :=
  quotProdEquivPi fun _ _ hij ↦ (pairwise_coprime_X_sub_C hα hij).pow

/-- Definitional expansion of `Polynomial.quotModPowEquivPi`. -/
theorem quotModPowEquivPi_def {ι : Type*} [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) :
    quotModPowEquivPi hα lam =
      quotProdEquivPi fun _ _ hij ↦ (pairwise_coprime_X_sub_C hα hij).pow :=
  rfl

/-- Evaluation of `Polynomial.quotModPowEquivPi` on a polynomial residue class. -/
@[simp, grind =]
theorem quotModPowEquivPi_mk {ι : Type*} [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) (p : F[X]) :
    quotModPowEquivPi hα lam
        (Ideal.Quotient.mk (Ideal.span {∏ j : ι, (X - C (α j)) ^ lam j}) p) =
      fun j ↦ Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) p :=
  rfl

/-- Evaluation of `(Polynomial.quotModPowEquivPi hα lam).symm` on a constant tuple of residue
classes. -/
@[simp]
theorem quotModPowEquivPi_symm_mk {ι : Type*} [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) (p : F[X]) :
    (quotModPowEquivPi hα lam).symm
        (fun j ↦ Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) p) =
      Ideal.Quotient.mk (Ideal.span {∏ j : ι, (X - C (α j)) ^ lam j}) p := by
  apply (quotModPowEquivPi hα lam).injective
  simp

end ChineseRemainder

section RemainderAndCardinality

variable {F : Type*} [Field F]

/-- Canonical Euclidean remainder representative in `F[X]` of a residue class in
`F[X] ⧸ Ideal.span {m}`. -/
def quotRem (m : F[X]) : (F[X] ⧸ Ideal.span {m}) → F[X] :=
  Quotient.lift (· % m) fun a b hab ↦ by
    rw [← sub_eq_zero, ← Polynomial.sub_mod, EuclideanDomain.mod_eq_zero]
    exact Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hab)

/-- Evaluation of `Polynomial.quotRem` on a residue class `Ideal.Quotient.mk (Ideal.span {m}) p`.
-/
@[simp, grind =]
theorem quotRem_mk (m p : F[X]) :
    quotRem m (Ideal.Quotient.mk (Ideal.span {m}) p) = p % m :=
  rfl

/-- Re-reducing the canonical remainder `quotRem m x` modulo `m` recovers `x`. -/
@[simp, grind =]
theorem mk_quotRem (m : F[X]) (x : F[X] ⧸ Ideal.span {m}) :
    Ideal.Quotient.mk (Ideal.span {m}) (quotRem m x) = x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotRem_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨-(p / m), ?_⟩
  calc
    p % m - p = p % m - (m * (p / m) + p % m) := by
      nth_rw 2 [← EuclideanDomain.div_add_mod p m]
    _ = m * -(p / m) := by rw [sub_add_cancel_right, mul_neg]

/-- The canonical remainder of `0` modulo `m` is `0`. -/
@[simp, grind =]
theorem quotRem_zero (m : F[X]) :
    quotRem m (0 : F[X] ⧸ Ideal.span {m}) = 0 :=
  EuclideanDomain.zero_mod m

/-- For nonzero `m`, the canonical remainder `quotRem m x` has degree strictly less than
`m.degree`. -/
theorem degree_quotRem_lt {m : F[X]} (hm : m ≠ 0) (x : F[X] ⧸ Ideal.span {m}) :
    (quotRem m x).degree < m.degree := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Polynomial.degree_mod_lt p hm

/-- The canonical remainder `quotRem m x` vanishes if and only if `x = 0`. -/
theorem quotRem_eq_zero_iff (m : F[X]) (x : F[X] ⧸ Ideal.span {m}) :
    quotRem m x = 0 ↔ x = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotRem_mk, EuclideanDomain.mod_eq_zero, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

/-- Reducing the canonical remainder of `(quotProdEquivPi hm).symm y` modulo `m j` recovers `y j`.
-/
@[simp]
theorem mk_quotRem_quotProdEquivPi_symm {ι : Type*} [Fintype ι] {m : ι → F[X]}
    (hm : Pairwise fun i j ↦ IsCoprime (m i) (m j))
    (y : (j : ι) → F[X] ⧸ Ideal.span {m j}) (j : ι) :
    Ideal.Quotient.mk (Ideal.span {m j})
        (quotRem (∏ i : ι, m i) ((quotProdEquivPi hm).symm y)) = y j := by
  have h := factor_quotProdEquivPi_symm hm y j
  rwa [← mk_quotRem (∏ i : ι, m i) ((quotProdEquivPi hm).symm y),
    Ideal.Quotient.factor_mk] at h

/-- Subset of `F[X] ⧸ Ideal.span {m}` consisting of classes whose canonical remainder has degree
at most `C : ℤ` (interpreted as `quotRem m x = 0` when `C < 0`). -/
def polyModDegLe (m : F[X]) (C : ℤ) : Set (F[X] ⧸ Ideal.span {m}) :=
  {x | if C < 0 then quotRem m x = 0 else (quotRem m x).degree ≤ (C.toNat : WithBot ℕ)}

/-- Membership characterization for `Polynomial.polyModDegLe`. -/
theorem mem_polyModDegLe_iff (m : F[X]) (C : ℤ) (x : F[X] ⧸ Ideal.span {m}) :
    x ∈ polyModDegLe m C ↔
      if C < 0 then quotRem m x = 0 else (quotRem m x).degree ≤ (C.toNat : WithBot ℕ) :=
  Iff.rfl

/-- The zero residue class always belongs to `Polynomial.polyModDegLe m C`. -/
@[simp]
theorem zero_mem_polyModDegLe (m : F[X]) (C : ℤ) :
    (0 : F[X] ⧸ Ideal.span {m}) ∈ polyModDegLe m C := by
  rw [mem_polyModDegLe_iff, quotRem_zero, degree_zero]
  split_ifs <;> simp

/-- When `C < 0`, `Polynomial.polyModDegLe m C` is the singleton `{0}`. -/
theorem polyModDegLe_eq_singleton_zero_of_lt_zero (m : F[X]) {C : ℤ} (hC : C < 0) :
    polyModDegLe m C = {0} := by
  ext x
  rw [mem_polyModDegLe_iff, ite_eq_left hC, quotRem_eq_zero_iff, Set.mem_singleton_iff]

/-- When `m ≠ 0` and `m.natDegree ≤ C`, `Polynomial.polyModDegLe m C` is all of
`F[X] ⧸ Ideal.span {m}`. -/
theorem polyModDegLe_eq_univ_of_natDegree_le {m : F[X]} (hm : m ≠ 0) {C : ℤ}
    (hC : (m.natDegree : ℤ) ≤ C) :
    polyModDegLe m C = Set.univ := by
  ext x
  simp only [mem_polyModDegLe_iff, Set.mem_univ, iff_true]
  have hnot : ¬ C < 0 := by omega
  rw [ite_eq_right hnot]
  have hlt : (quotRem m x).degree < (m.natDegree : WithBot ℕ) := by
    simpa [degree_eq_natDegree hm] using degree_quotRem_lt hm x
  have hle : (m.natDegree : WithBot ℕ) ≤ (C.toNat : WithBot ℕ) := by
    exact_mod_cast (by omega : m.natDegree ≤ C.toNat)
  exact hlt.le.trans hle

/-- Over a finite field `F`, `F[X] ⧸ Ideal.span {m}` has cardinality
`(Fintype.card F) ^ m.natDegree` for any nonzero `m : F[X]`. -/
theorem natCard_polyQuot [Fintype F] {m : F[X]} (hm : m ≠ 0) :
    Nat.card (F[X] ⧸ Ideal.span {m}) = (Fintype.card F) ^ m.natDegree := by
  change Nat.card (AdjoinRoot m) = (Fintype.card F) ^ m.natDegree
  rw [Nat.card_congr (AdjoinRoot.powerBasis hm).basis.equivFun.toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    AdjoinRoot.powerBasis_dim hm]

/-- Exact cardinality of `Polynomial.polyModDegLe m C` over a finite field `F` for `m ≠ 0`. -/
theorem ncard_polyModDegLe [Fintype F] {m : F[X]} (hm : m ≠ 0) (C : ℤ) :
    (polyModDegLe m C).ncard =
      if C + 1 ≤ 0 then 1
      else if C + 1 ≤ m.natDegree then (Fintype.card F) ^ (C + 1).toNat
      else (Fintype.card F) ^ m.natDegree := by
  split_ifs with h1 h2
  · rw [polyModDegLe_eq_singleton_zero_of_lt_zero m (by omega), Set.ncard_singleton]
  · set k : ℕ := (C + 1).toNat
    have hk_eq : k = C.toNat + 1 := by omega
    have hk_le : k ≤ m.natDegree := by omega
    let φ : degreeLT F k → F[X] ⧸ Ideal.span {m} := fun p ↦ Ideal.Quotient.mk (Ideal.span {m}) p.val
    have hφ_inj : Function.Injective φ := by
      intro p q hpq
      apply Subtype.ext
      rw [← sub_eq_zero]
      by_contra hne
      have hdvd : m ∣ p.val - q.val :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hpq)
      have hdeg_le : m.degree ≤ (p.val - q.val).degree := degree_le_of_dvd hdvd hne
      have hsub_mem : p.val - q.val ∈ degreeLT F k := Submodule.sub_mem _ p.property q.property
      have hdeg_lt : (p.val - q.val).degree < (k : WithBot ℕ) := mem_degreeLT.mp hsub_mem
      have hdeg_m : (k : WithBot ℕ) ≤ m.degree := by
        rw [degree_eq_natDegree hm]
        exact_mod_cast hk_le
      exact (hdeg_le.trans_lt (hdeg_lt.trans_le hdeg_m)).false
    have hrange : Set.range φ = polyModDegLe m C := by
      ext x
      rw [Set.mem_range, mem_polyModDegLe_iff, ite_eq_right (by omega : ¬ C < 0)]
      constructor
      · rintro ⟨p, rfl⟩
        have hp_lt : p.val.degree < m.degree := by
          refine (mem_degreeLT.mp p.property).trans_le ?_
          rw [degree_eq_natDegree hm]
          exact_mod_cast hk_le
        rw [quotRem_mk, (mod_eq_self_iff hm).mpr hp_lt]
        have hp_lt' : p.val.degree < ((C.toNat + 1 : ℕ) : WithBot ℕ) :=
          hk_eq ▸ mem_degreeLT.mp p.property
        rcases eq_or_ne p.val 0 with hp0 | hp0
        · simp [hp0]
        · rw [degree_eq_natDegree hp0] at hp_lt' ⊢
          exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hp_lt')
      · intro hx
        have hlt : (quotRem m x).degree < (k : WithBot ℕ) := by
          rw [hk_eq]
          rcases eq_or_ne (quotRem m x) 0 with h0 | h0
          · simp [h0]
          · rw [degree_eq_natDegree h0] at hx ⊢
            exact_mod_cast Nat.lt_succ_iff.mpr (by exact_mod_cast hx)
        exact ⟨⟨quotRem m x, mem_degreeLT.mpr hlt⟩, mk_quotRem m x⟩
    rw [← hrange, Set.ncard_range_of_injective hφ_inj,
      Nat.card_congr (degreeLTEquiv F k).toEquiv, Nat.card_fun,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [polyModDegLe_eq_univ_of_natDegree_le hm (by omega), Set.ncard_univ, natCard_polyQuot hm]

end RemainderAndCardinality

end Polynomial
