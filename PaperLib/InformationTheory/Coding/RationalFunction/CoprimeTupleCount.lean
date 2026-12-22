module

public import PaperLib.InformationTheory.Coding.RationalFunction.PolynomialQuotient
public import PaperLib.InformationTheory.Coding.RationalFunction.SplitPolynomial
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Polynomial.Content

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Coprime Polynomial Tuple Counting in Quotient Rings

This module defines the modular greatest common divisor of a tuple of polynomial residue classes
and counts coprime polynomial tuples modulo split polynomials over finite fields under standard
Lean axioms:

1. **Modular tuple GCD (`Polynomial.tupleModGcd`)**:
   `GCDMonoid.gcd Λ (Finset.univ.gcd (quotRem Λ ∘ v))` for `v : Fin ℓ → F[X] ⧸ Ideal.span {Λ}`,
   lift invariance on quotient representatives, divisibility characterizations, monicity when
   `Λ ≠ 0`, and invariance under unit scaling.
2. **Coprime tuple sets and reductions (`Polynomial.coprimeTupleSet`)**: the fiber
   `{v | tupleModGcd Λ v = η}`, unit-scaling equivalence, reduction from modulus `Λ` and monic
   divisor `η ∣ Λ` to `(Λ / η)` with unit gcd (`coprimeTupleSetDivEquiv`), and Chinese
   Remainder product decompositions (`coprimeTupleSetFactorProdEquiv`,
   `coprimeTupleSetSplitPolyProdEquiv`).
3. **Finite-field counts and nonemptiness (`Polynomial.ncard_coprimeTupleSet_pow_linear`,
   `Polynomial.ncard_coprimeTupleSet`, `Polynomial.coprimeTupleSet_nonempty`,
   `Polynomial.real_ncard_coprimeTupleSet`, `Polynomial.ncard_coprimeTupleSet_one`)**: exact
   counting formulas over finite fields and explicit nonemptiness witnesses over arbitrary fields.

## Main declarations

* `Polynomial.tupleModGcd`, `Polynomial.tupleModGcd_def`, `Polynomial.tupleModGcd_mk`,
  `Polynomial.tupleModGcd_dvd_left`, `Polynomial.tupleModGcd_dvd_quotRem`,
  `Polynomial.dvd_tupleModGcd_iff`, `Polynomial.tupleModGcd_monic`,
  `Polynomial.tupleModGcd_mul_unit_mk`.
* `Polynomial.coprimeTupleSet`, `Polynomial.mem_coprimeTupleSet_iff`,
  `Polynomial.coprimeTupleSetMulUnitEquiv`, `Polynomial.coe_coprimeTupleSetMulUnitEquiv`,
  `Polynomial.coprimeTupleSetDivEquiv`, `Polynomial.coe_coprimeTupleSetDivEquiv`,
  `Polynomial.coe_coprimeTupleSetDivEquiv_symm`, `Polynomial.coprimeTupleSetFactorProdEquiv`,
  `Polynomial.coe_coprimeTupleSetFactorProdEquiv`,
  `Polynomial.coprimeTupleSetSplitPolyProdEquiv`,
  `Polynomial.coe_coprimeTupleSetSplitPolyProdEquiv`,
  `Polynomial.coe_coprimeTupleSetSplitPolyProdEquiv_symm`.
* `Polynomial.ncard_coprimeTupleSet_pow_linear`, `Polynomial.ncard_coprimeTupleSet`,
  `Polynomial.coprimeTupleSet_nonempty`, `Polynomial.real_ncard_coprimeTupleSet`,
  `Polynomial.ncard_coprimeTupleSet_one`, `Polynomial.real_ncard_coprimeTupleSet_one`.

## References

* Matteo Abbondati, Eleonora Guerrini, Romain Lebreton, *Simultaneous Rational Function Codes:
  Improved Analysis Beyond Half the Minimum Distance with Multiplicities and Poles*,
  arXiv:2508.05284 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Polynomial

section TupleModGcd

variable {F : Type*} [Field F] [DecidableEq F]

/-- Greatest common divisor of `Λ : F[X]` and the canonical remainder representatives of a
tuple `v : Fin ℓ → F[X] ⧸ Ideal.span {Λ}`. -/
def tupleModGcd (Λ : F[X]) {ℓ : ℕ} (v : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) : F[X] :=
  GCDMonoid.gcd Λ (Finset.univ.gcd fun i ↦ quotRem Λ (v i))

/-- Definitional expansion of `Polynomial.tupleModGcd`. -/
theorem tupleModGcd_def (Λ : F[X]) {ℓ : ℕ} (v : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) :
    tupleModGcd Λ v = GCDMonoid.gcd Λ (Finset.univ.gcd fun i ↦ quotRem Λ (v i)) := by
  rfl

/-- Evaluating `Polynomial.tupleModGcd` on residue classes
`Ideal.Quotient.mk (Ideal.span {Λ}) (p i)` reduces to `GCDMonoid.gcd Λ (Finset.univ.gcd p)`. -/
@[simp]
theorem tupleModGcd_mk (Λ : F[X]) {ℓ : ℕ} (p : Fin ℓ → F[X]) :
    tupleModGcd Λ (fun i ↦ Ideal.Quotient.mk (Ideal.span {Λ}) (p i)) =
      GCDMonoid.gcd Λ (Finset.univ.gcd p) := by
  rw [tupleModGcd_def]
  refine Finset.gcd_eq_of_dvd_sub fun i _ ↦ ?_
  rw [quotRem_mk]
  refine ⟨-(p i / Λ), ?_⟩
  calc
    p i % Λ - p i = p i % Λ - (Λ * (p i / Λ) + p i % Λ) := by
      nth_rw 2 [← EuclideanDomain.div_add_mod (p i) Λ]
    _ = Λ * -(p i / Λ) := by rw [sub_add_cancel_right, mul_neg]

/-- `Polynomial.tupleModGcd Λ v` always divides the modulus `Λ`. -/
theorem tupleModGcd_dvd_left (Λ : F[X]) {ℓ : ℕ} (v : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) :
    tupleModGcd Λ v ∣ Λ :=
  GCDMonoid.gcd_dvd_left _ _

/-- `Polynomial.tupleModGcd Λ v` divides every coordinate remainder `quotRem Λ (v i)`. -/
theorem tupleModGcd_dvd_quotRem (Λ : F[X]) {ℓ : ℕ} (v : Fin ℓ → F[X] ⧸ Ideal.span {Λ})
    (i : Fin ℓ) :
    tupleModGcd Λ v ∣ quotRem Λ (v i) :=
  (GCDMonoid.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))

/-- Divisibility characterization for `Polynomial.tupleModGcd`: `d` divides `tupleModGcd Λ v`
if and only if `d` divides `Λ` and every coordinate remainder `quotRem Λ (v i)`. -/
theorem dvd_tupleModGcd_iff (Λ d : F[X]) {ℓ : ℕ} (v : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) :
    d ∣ tupleModGcd Λ v ↔ d ∣ Λ ∧ ∀ i : Fin ℓ, d ∣ quotRem Λ (v i) := by
  rw [tupleModGcd_def, dvd_gcd_iff, Finset.dvd_gcd_iff]
  simp

private theorem normalize_tupleModGcd (Λ : F[X]) {ℓ : ℕ} (v : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) :
    normalize (tupleModGcd Λ v) = tupleModGcd Λ v := by
  rw [tupleModGcd_def]
  exact normalize_gcd _ _

/-- For any nonzero modulus `Λ : F[X]`, `Polynomial.tupleModGcd Λ v` is monic. -/
theorem tupleModGcd_monic {Λ : F[X]} (hΛ : Λ ≠ 0) {ℓ : ℕ}
    (v : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) :
    (tupleModGcd Λ v).Monic := by
  have hne : tupleModGcd Λ v ≠ 0 := fun h0 ↦ hΛ (zero_dvd_iff.mp (h0 ▸ tupleModGcd_dvd_left Λ v))
  exact normalize_tupleModGcd Λ v ▸ monic_normalize hne

/-- Multiplying every coordinate of `v` by a unit `u : (F[X] ⧸ Ideal.span {Λ})ˣ` leaves
`Polynomial.tupleModGcd Λ v` invariant. -/
@[simp]
theorem tupleModGcd_mul_unit_mk (Λ : F[X]) {ℓ : ℕ}
    (u : (F[X] ⧸ Ideal.span {Λ})ˣ) (v : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) :
    tupleModGcd Λ (fun i ↦ (u : F[X] ⧸ Ideal.span {Λ}) * v i) = tupleModGcd Λ v := by
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (u : F[X] ⧸ Ideal.span {Λ})
  obtain ⟨q', hq'⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (F[X] ⧸ Ideal.span {Λ})ˣ) :
    F[X] ⧸ Ideal.span {Λ})
  have hmul : q * q' - 1 ∈ Ideal.span {Λ} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hq, hq', Units.mul_inv,
      sub_self]
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hmul
  have hv_eq : v = fun i ↦ Ideal.Quotient.mk (Ideal.span {Λ}) (quotRem Λ (v i)) :=
    _root_.funext fun i ↦ (mk_quotRem Λ (v i)).symm
  have huv_eq : (fun i ↦ (u : F[X] ⧸ Ideal.span {Λ}) * v i) =
      fun i ↦ Ideal.Quotient.mk (Ideal.span {Λ}) (q * quotRem Λ (v i)) :=
    _root_.funext fun i ↦ by
      conv_lhs => rw [← hq, ← mk_quotRem Λ (v i), ← map_mul]
  have hdvd_iff : ∀ d : F[X],
      d ∣ tupleModGcd Λ (fun i ↦ (u : F[X] ⧸ Ideal.span {Λ}) * v i) ↔ d ∣ tupleModGcd Λ v := by
    intro d
    rw [huv_eq, tupleModGcd_mk]
    conv_rhs => rw [hv_eq, tupleModGcd_mk]
    rw [dvd_gcd_iff, dvd_gcd_iff, Finset.dvd_gcd_iff, Finset.dvd_gcd_iff]
    refine and_congr_right fun hdΛ ↦ ⟨fun h i _ ↦ ?_,
      fun h i _ ↦ dvd_mul_of_dvd_right (h i (Finset.mem_univ i)) q⟩
    have hqi : d ∣ q' * (q * quotRem Λ (v i)) := dvd_mul_of_dvd_right (h i (Finset.mem_univ i)) q'
    have hrew : q' * (q * quotRem Λ (v i)) = quotRem Λ (v i) + Λ * (k * quotRem Λ (v i)) := by
      have hqq' : q * q' = 1 + Λ * k := eq_add_of_sub_eq' hk
      calc
        q' * (q * quotRem Λ (v i)) = (q * q') * quotRem Λ (v i) := by ring
        _ = (1 + Λ * k) * quotRem Λ (v i) := by rw [hqq']
        _ = quotRem Λ (v i) + Λ * (k * quotRem Λ (v i)) := by ring
    rw [hrew] at hqi
    exact (dvd_add_left (hdΛ.trans (dvd_mul_right Λ _))).mp hqi
  have hassoc : Associated (tupleModGcd Λ (fun i ↦ (u : F[X] ⧸ Ideal.span {Λ}) * v i))
      (tupleModGcd Λ v) :=
    associated_of_dvd_dvd ((hdvd_iff _).mp dvd_rfl) ((hdvd_iff _).mpr dvd_rfl)
  exact hassoc.eq_of_normalized (normalize_tupleModGcd _ _) (normalize_tupleModGcd _ _)

end TupleModGcd

section CoprimeTupleSet

variable {F : Type*} [Field F] [DecidableEq F]

private theorem gcd_eq_one_iff_isCoprime {a b : F[X]} :
    GCDMonoid.gcd a b = 1 ↔ IsCoprime a b := by
  rw [← gcd_isUnit_iff, ← normalize_eq_one, normalize_gcd]

/-- Set of `ℓ`-tuples in `(F[X] ⧸ Ideal.span {Λ})` whose modular greatest common divisor with `Λ`
equals `η`. -/
def coprimeTupleSet (Λ η : F[X]) (ℓ : ℕ) : Set (Fin ℓ → F[X] ⧸ Ideal.span {Λ}) :=
  {v | tupleModGcd Λ v = η}

/-- Membership characterization for `Polynomial.coprimeTupleSet`. -/
@[simp, grind =]
theorem mem_coprimeTupleSet_iff (Λ η : F[X]) (ℓ : ℕ) (v : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) :
    v ∈ coprimeTupleSet Λ η ℓ ↔ tupleModGcd Λ v = η :=
  Iff.rfl

/-- Coordinatewise multiplication by a unit `u : (F[X] ⧸ Ideal.span {Λ})ˣ` restricts to a
self-equivalence of `Polynomial.coprimeTupleSet Λ η ℓ`. -/
def coprimeTupleSetMulUnitEquiv (Λ η : F[X]) (ℓ : ℕ)
    (u : (F[X] ⧸ Ideal.span {Λ})ˣ) :
    coprimeTupleSet Λ η ℓ ≃ coprimeTupleSet Λ η ℓ where
  toFun v := ⟨fun i ↦ (u : F[X] ⧸ Ideal.span {Λ}) * v.val i, by
    rw [mem_coprimeTupleSet_iff, tupleModGcd_mul_unit_mk]
    exact v.property⟩
  invFun v := ⟨fun i ↦ ((u⁻¹ : (F[X] ⧸ Ideal.span {Λ})ˣ) :
      F[X] ⧸ Ideal.span {Λ}) * v.val i, by
    rw [mem_coprimeTupleSet_iff, tupleModGcd_mul_unit_mk]
    exact v.property⟩
  left_inv v := Subtype.ext <| _root_.funext fun i ↦ by
    dsimp only
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv v := Subtype.ext <| _root_.funext fun i ↦ by
    dsimp only
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- Application formula for `Polynomial.coprimeTupleSetMulUnitEquiv`. -/
@[simp]
theorem coe_coprimeTupleSetMulUnitEquiv (Λ η : F[X]) (ℓ : ℕ)
    (u : (F[X] ⧸ Ideal.span {Λ})ˣ) (v : coprimeTupleSet Λ η ℓ) :
    ((coprimeTupleSetMulUnitEquiv Λ η ℓ u v : Fin ℓ → F[X] ⧸ Ideal.span {Λ})) =
      fun i ↦ (u : F[X] ⧸ Ideal.span {Λ}) * v.val i := by
  rfl

/-- For nonzero `Λ` and a monic divisor `η ∣ Λ`, `Polynomial.coprimeTupleSet Λ η ℓ` is in
bijection with `Polynomial.coprimeTupleSet (Λ / η) 1 ℓ` via exact division by `η`. -/
def coprimeTupleSetDivEquiv {Λ η : F[X]} (ℓ : ℕ) (hΛ : Λ ≠ 0) (hηm : η.Monic)
    (hηd : η ∣ Λ) :
    coprimeTupleSet Λ η ℓ ≃ coprimeTupleSet (Λ / η) 1 ℓ where
  toFun v := ⟨fun i ↦ Ideal.Quotient.mk (Ideal.span {Λ / η}) (quotRem Λ (v.val i) / η), by
    have hv := v.property
    rw [mem_coprimeTupleSet_iff] at hv ⊢
    let g' := tupleModGcd (Λ / η)
      fun i ↦ Ideal.Quotient.mk (Ideal.span {Λ / η}) (quotRem Λ (v.val i) / η)
    change g' = 1
    have hη_mul : η * (Λ / η) = Λ := EuclideanDomain.mul_div_cancel' hηm.ne_zero hηd
    have hη_dvd : ∀ i : Fin ℓ, η ∣ quotRem Λ (v.val i) := fun i ↦ by
      conv_lhs => rw [← hv]
      exact tupleModGcd_dvd_quotRem Λ v.val i
    have hg'_dvd : g' ∣ Λ / η ∧ ∀ i : Fin ℓ, g' ∣ quotRem Λ (v.val i) / η := by
      have hg' : g' ∣ GCDMonoid.gcd (Λ / η) (Finset.univ.gcd fun i ↦ quotRem Λ (v.val i) / η) := by
        rw [← tupleModGcd_mk]
      rw [dvd_gcd_iff, Finset.dvd_gcd_iff] at hg'
      exact ⟨hg'.1, fun i ↦ hg'.2 i (Finset.mem_univ i)⟩
    have hmul_dvd : η * g' ∣ tupleModGcd Λ v.val := by
      rw [dvd_tupleModGcd_iff]
      refine ⟨hη_mul ▸ mul_dvd_mul_left η hg'_dvd.1, fun i ↦ ?_⟩
      have hi := mul_dvd_mul_left η (hg'_dvd.2 i)
      rwa [EuclideanDomain.mul_div_cancel' hηm.ne_zero (hη_dvd i)] at hi
    rw [hv] at hmul_dvd
    have hg'_dvd_one : g' ∣ 1 :=
      (mul_dvd_mul_iff_left hηm.ne_zero).mp (by simpa using hmul_dvd)
    have hassoc : Associated g' 1 := associated_of_dvd_dvd hg'_dvd_one (one_dvd g')
    exact hassoc.eq_of_normalized (normalize_tupleModGcd _ _) normalize_one⟩
  invFun w := ⟨fun i ↦ Ideal.Quotient.mk (Ideal.span {Λ}) (η * quotRem (Λ / η) (w.val i)), by
    have hw := w.property
    rw [mem_coprimeTupleSet_iff] at hw ⊢
    rw [tupleModGcd_mk]
    have hη_mul : η * (Λ / η) = Λ := EuclideanDomain.mul_div_cancel' hηm.ne_zero hηd
    let g := GCDMonoid.gcd Λ (Finset.univ.gcd fun i ↦ η * quotRem (Λ / η) (w.val i))
    change g = η
    have hη_dvd_g : η ∣ g := by
      rw [dvd_gcd_iff, Finset.dvd_gcd_iff]
      exact ⟨hηd, fun i _ ↦ dvd_mul_right η _⟩
    obtain ⟨d, hd⟩ := hη_dvd_g
    have hd_dvd_one : d ∣ 1 := by
      have hd_dvd_left : η * d ∣ η * (Λ / η) := by
        rw [← hd, hη_mul]
        exact gcd_dvd_left _ _
      have hd_dvd_right : ∀ i : Fin ℓ, η * d ∣ η * quotRem (Λ / η) (w.val i) := fun i ↦ by
        rw [← hd]
        exact (gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))
      have hd_dvd : d ∣ tupleModGcd (Λ / η) w.val := by
        rw [dvd_tupleModGcd_iff]
        exact ⟨(mul_dvd_mul_iff_left hηm.ne_zero).mp hd_dvd_left,
          fun i ↦ (mul_dvd_mul_iff_left hηm.ne_zero).mp (hd_dvd_right i)⟩
      rwa [hw] at hd_dvd
    have hg_dvd_η : g ∣ η := by
      rw [hd]
      simpa using mul_dvd_mul_left η hd_dvd_one
    have hη_dvd_g' : η ∣ g := ⟨d, hd⟩
    exact (associated_of_dvd_dvd hg_dvd_η hη_dvd_g').eq_of_normalized
      (normalize_gcd _ _) hηm.normalize_eq_self⟩
  left_inv v := Subtype.ext <| _root_.funext fun i ↦ by
    dsimp only
    have hv := v.property
    rw [mem_coprimeTupleSet_iff] at hv
    have hη_mul : η * (Λ / η) = Λ := EuclideanDomain.mul_div_cancel' hηm.ne_zero hηd
    have hη_dvd : η ∣ quotRem Λ (v.val i) := by
      conv_lhs => rw [← hv]
      exact tupleModGcd_dvd_quotRem Λ v.val i
    rw [quotRem_mk]
    have hdiv_sub : Λ / η ∣ quotRem Λ (v.val i) / η % (Λ / η) - quotRem Λ (v.val i) / η := by
      refine ⟨-(quotRem Λ (v.val i) / η / (Λ / η)), ?_⟩
      calc
        quotRem Λ (v.val i) / η % (Λ / η) - quotRem Λ (v.val i) / η =
            quotRem Λ (v.val i) / η % (Λ / η) -
              ((Λ / η) * (quotRem Λ (v.val i) / η / (Λ / η)) +
                quotRem Λ (v.val i) / η % (Λ / η)) := by
          nth_rw 2 [← EuclideanDomain.div_add_mod (quotRem Λ (v.val i) / η) (Λ / η)]
        _ = (Λ / η) * -(quotRem Λ (v.val i) / η / (Λ / η)) := by
          rw [sub_add_cancel_right, mul_neg]
    have h1 : Λ ∣ η * (quotRem Λ (v.val i) / η % (Λ / η)) - quotRem Λ (v.val i) := by
      have hmul := mul_dvd_mul_left η hdiv_sub
      rwa [hη_mul, mul_sub, EuclideanDomain.mul_div_cancel' hηm.ne_zero hη_dvd] at hmul
    have hmk : Ideal.Quotient.mk (Ideal.span {Λ}) (η * (quotRem Λ (v.val i) / η % (Λ / η))) =
        Ideal.Quotient.mk (Ideal.span {Λ}) (quotRem Λ (v.val i)) :=
      Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h1)
    rw [hmk, mk_quotRem]
  right_inv w := Subtype.ext <| _root_.funext fun i ↦ by
    dsimp only
    have hη_mul : η * (Λ / η) = Λ := EuclideanDomain.mul_div_cancel' hηm.ne_zero hηd
    have hquot_ne : Λ / η ≠ 0 := fun h0 ↦ hΛ (by rw [← hη_mul, h0, mul_zero])
    have hmod : η * quotRem (Λ / η) (w.val i) % Λ = η * quotRem (Λ / η) (w.val i) := by
      conv_lhs => rhs; rw [← hη_mul]
      rw [mul_mod_mul_left, (mod_eq_self_iff hquot_ne).mpr (degree_quotRem_lt hquot_ne (w.val i))]
    rw [quotRem_mk, hmod, mul_div_cancel_left₀ _ hηm.ne_zero, mk_quotRem]

/-- Forward coordinate formula for `Polynomial.coprimeTupleSetDivEquiv`. -/
@[simp]
theorem coe_coprimeTupleSetDivEquiv {Λ η : F[X]} (ℓ : ℕ) (hΛ : Λ ≠ 0) (hηm : η.Monic)
    (hηd : η ∣ Λ) (v : coprimeTupleSet Λ η ℓ) (i : Fin ℓ) :
    (coprimeTupleSetDivEquiv ℓ hΛ hηm hηd v).val i =
      Ideal.Quotient.mk (Ideal.span {Λ / η}) (quotRem Λ (v.val i) / η) := by
  rfl

/-- Inverse coordinate formula for `Polynomial.coprimeTupleSetDivEquiv`. -/
@[simp]
theorem coe_coprimeTupleSetDivEquiv_symm {Λ η : F[X]} (ℓ : ℕ) (hΛ : Λ ≠ 0) (hηm : η.Monic)
    (hηd : η ∣ Λ) (w : coprimeTupleSet (Λ / η) 1 ℓ) (i : Fin ℓ) :
    ((coprimeTupleSetDivEquiv ℓ hΛ hηm hηd).symm w).val i =
      Ideal.Quotient.mk (Ideal.span {Λ}) (η * quotRem (Λ / η) (w.val i)) := by
  rfl

private def coprimeTupleSet_of_ringEquiv {ι : Type*} [Fintype ι] {Λ : F[X]} {m : ι → F[X]}
    (hΛ : Λ = ∏ j : ι, m j)
    (Φ : F[X] ⧸ Ideal.span {Λ} ≃+* ((j : ι) → F[X] ⧸ Ideal.span {m j}))
    (hΦ : ∀ (p : F[X]) (j : ι),
      Φ (Ideal.Quotient.mk (Ideal.span {Λ}) p) j = Ideal.Quotient.mk (Ideal.span {m j}) p)
    (ℓ : ℕ) :
    coprimeTupleSet Λ 1 ℓ ≃ ((j : ι) → coprimeTupleSet (m j) 1 ℓ) where
  toFun v j := ⟨fun i ↦ Φ (v.val i) j, by
    have hv := v.property
    rw [mem_coprimeTupleSet_iff] at hv ⊢
    let p : Fin ℓ → F[X] := fun i ↦ quotRem Λ (v.val i)
    have hvp : v.val = fun i ↦ Ideal.Quotient.mk (Ideal.span {Λ}) (p i) :=
      _root_.funext fun i ↦ (mk_quotRem Λ (v.val i)).symm
    have hjp : (fun i ↦ Φ (v.val i) j) =
        fun i ↦ Ideal.Quotient.mk (Ideal.span {m j}) (p i) :=
      _root_.funext fun i ↦ by rw [hvp, hΦ]
    rw [hvp, tupleModGcd_mk, hΛ, gcd_eq_one_iff_isCoprime, IsCoprime.prod_left_iff] at hv
    rw [hjp, tupleModGcd_mk, gcd_eq_one_iff_isCoprime]
    exact hv j (Finset.mem_univ j)⟩
  invFun w := ⟨fun i ↦ Φ.symm (fun j ↦ (w j).val i), by
    rw [mem_coprimeTupleSet_iff]
    let p : Fin ℓ → F[X] := fun i ↦ quotRem Λ (Φ.symm (fun j ↦ (w j).val i))
    have hΦsymm : (fun i ↦ Φ.symm (fun j ↦ (w j).val i)) =
        fun i ↦ Ideal.Quotient.mk (Ideal.span {Λ}) (p i) :=
      _root_.funext fun i ↦ (mk_quotRem Λ _).symm
    have hwp : ∀ j : ι, (w j).val = fun i ↦ Ideal.Quotient.mk (Ideal.span {m j}) (p i) := by
      intro j
      refine _root_.funext fun i ↦ ?_
      have h1 : Φ (Ideal.Quotient.mk (Ideal.span {Λ}) (p i)) j = (w j).val i := by
        have hmk : Ideal.Quotient.mk (Ideal.span {Λ}) (p i) =
            Φ.symm (fun k ↦ (w k).val i) := mk_quotRem Λ _
        rw [hmk, Φ.apply_symm_apply]
      rw [hΦ] at h1
      exact h1.symm
    rw [hΦsymm, tupleModGcd_mk, hΛ, gcd_eq_one_iff_isCoprime, IsCoprime.prod_left_iff]
    intro j _
    have hwj := (w j).property
    rw [mem_coprimeTupleSet_iff, hwp j, tupleModGcd_mk, gcd_eq_one_iff_isCoprime] at hwj
    exact hwj⟩
  left_inv v := Subtype.ext <| _root_.funext fun i ↦ Φ.symm_apply_apply (v.val i)
  right_inv w := _root_.funext fun j ↦ Subtype.ext <| _root_.funext fun i ↦
    congr_fun (Φ.apply_symm_apply (fun k ↦ (w k).val i)) j

/-- Chinese Remainder product decomposition of `Polynomial.coprimeTupleSet Λ 1 ℓ` across the
linear-power factors `(X - C a) ^ Λ.rootMultiplicity a` for a monic split polynomial `Λ`. -/
def coprimeTupleSetFactorProdEquiv {Λ : F[X]} (ℓ : ℕ) (hΛm : Λ.Monic) (hΛs : Λ.Splits) :
    coprimeTupleSet Λ 1 ℓ ≃
      ((a : Λ.roots.toFinset) →
        coprimeTupleSet ((X - C (a : F)) ^ Λ.rootMultiplicity (a : F)) 1 ℓ) :=
  coprimeTupleSet_of_ringEquiv (splits_eq_splitPoly_roots hΛm hΛs)
    ((Ideal.quotEquivOfEq (congrArg (fun p ↦ Ideal.span {p})
      (splits_eq_splitPoly_roots hΛm hΛs))).trans
      (quotProdEquivPi (fun _ _ hij ↦ (pairwise_coprime_X_sub_C Subtype.val_injective hij).pow)))
    (fun _ _ ↦ by rfl) ℓ

/-- Coordinate projection formula for `Polynomial.coprimeTupleSetFactorProdEquiv` via
`Ideal.Quotient.factor`. -/
@[simp]
theorem coe_coprimeTupleSetFactorProdEquiv {Λ : F[X]} (ℓ : ℕ) (hΛm : Λ.Monic)
    (hΛs : Λ.Splits) (v : coprimeTupleSet Λ 1 ℓ) (a : Λ.roots.toFinset) (i : Fin ℓ) :
    (coprimeTupleSetFactorProdEquiv ℓ hΛm hΛs v a).val i =
      Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr (pow_rootMultiplicity_dvd Λ (a : F)))
        (v.val i) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (v.val i)
  change ((Ideal.quotEquivOfEq (congrArg (fun q ↦ Ideal.span {q})
    (splits_eq_splitPoly_roots hΛm hΛs))).trans
    (quotProdEquivPi
      (fun _ _ hij ↦ (pairwise_coprime_X_sub_C Subtype.val_injective hij).pow)))
    (v.val i) a = _
  rw [← hp]
  rfl

/-- Chinese Remainder product decomposition of `Polynomial.coprimeTupleSet (splitPoly α e) 1 ℓ`
via `Polynomial.quotModPowEquivPi`. -/
def coprimeTupleSetSplitPolyProdEquiv {ι : Type*} [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (e : ι → ℕ) (ℓ : ℕ) :
    coprimeTupleSet (splitPoly α e) 1 ℓ ≃
      ((j : ι) → coprimeTupleSet ((X - C (α j)) ^ e j) 1 ℓ) :=
  coprimeTupleSet_of_ringEquiv (splitPoly_def α e) (quotModPowEquivPi hα e)
    (fun _ _ ↦ by rfl) ℓ

/-- Coordinate evaluation formula for `Polynomial.coprimeTupleSetSplitPolyProdEquiv` via
`Polynomial.quotModPowEquivPi`. -/
@[simp]
theorem coe_coprimeTupleSetSplitPolyProdEquiv {ι : Type*} [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (e : ι → ℕ) (ℓ : ℕ)
    (v : coprimeTupleSet (splitPoly α e) 1 ℓ) (j : ι) (i : Fin ℓ) :
    (coprimeTupleSetSplitPolyProdEquiv hα e ℓ v j).val i =
      quotModPowEquivPi hα e (v.val i) j := by
  rfl

/-- Inverse coordinate formula for `Polynomial.coprimeTupleSetSplitPolyProdEquiv` via
`Polynomial.quotModPowEquivPi`. -/
@[simp]
theorem coe_coprimeTupleSetSplitPolyProdEquiv_symm {ι : Type*} [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (e : ι → ℕ) (ℓ : ℕ)
    (w : (j : ι) → coprimeTupleSet ((X - C (α j)) ^ e j) 1 ℓ) (i : Fin ℓ) :
    ((coprimeTupleSetSplitPolyProdEquiv hα e ℓ).symm w).val i =
      (quotModPowEquivPi hα e).symm (fun j ↦ (w j).val i) := by
  rfl

end CoprimeTupleSet

section Cardinality

variable {F : Type*} [Field F] [DecidableEq F]

/-- Over a finite field `F`, the number of `ℓ`-tuples modulo `(X - C a) ^ k` (`k > 0`) that are
coprime to `(X - C a) ^ k` equals `(Fintype.card F ^ ℓ - 1) * Fintype.card F ^ (ℓ * (k - 1))`. -/
theorem ncard_coprimeTupleSet_pow_linear [Fintype F] (a : F) {k : ℕ} (hk : 0 < k) (ℓ : ℕ) :
    (coprimeTupleSet ((X - C a) ^ k) 1 ℓ).ncard =
      (Fintype.card F ^ ℓ - 1) * Fintype.card F ^ (ℓ * (k - 1)) := by
  let m : F[X] := (X - C a) ^ k
  let m₁ : F[X] := (X - C a) ^ (k - 1)
  have hm_ne : m ≠ 0 := ((monic_X_sub_C a).pow k).ne_zero
  have hm₁_ne : m₁ ≠ 0 := ((monic_X_sub_C a).pow (k - 1)).ne_zero
  have hm_eq : m = (X - C a) * m₁ := by
    dsimp [m, m₁]
    rw [← pow_succ', Nat.sub_add_cancel hk]
  let S : Set (F[X] ⧸ Ideal.span {m}) := {x | (X - C a) ∣ quotRem m x}
  have hcompl : coprimeTupleSet m 1 ℓ = (Set.pi Set.univ fun _ : Fin ℓ ↦ S)ᶜ := by
    ext v
    simp only [mem_coprimeTupleSet_iff, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_ofPred_eq, S]
    let p : Fin ℓ → F[X] := fun i ↦ quotRem m (v i)
    have hvp : v = fun i ↦ Ideal.Quotient.mk (Ideal.span {m}) (p i) :=
      _root_.funext fun i ↦ (mk_quotRem m (v i)).symm
    rw [hvp, tupleModGcd_mk, gcd_eq_one_iff_isCoprime, IsCoprime.pow_left_iff hk,
      (irreducible_X_sub_C a).prime.coprime_iff_not_dvd, Finset.dvd_gcd_iff]
    refine not_congr ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
    · simpa [p] using h i (Finset.mem_univ i)
    · simpa [p] using h i
  have hS_equiv : S ≃ (F[X] ⧸ Ideal.span {m₁}) :=
    { toFun := fun x ↦ Ideal.Quotient.mk (Ideal.span {m₁}) (quotRem m x.val / (X - C a))
      invFun := fun y ↦ ⟨Ideal.Quotient.mk (Ideal.span {m}) ((X - C a) * quotRem m₁ y), by
        simp only [Set.mem_ofPred_eq, S]
        rw [quotRem_mk, hm_eq, mul_mod_mul_left,
          (mod_eq_self_iff hm₁_ne).mpr (degree_quotRem_lt hm₁_ne y)]
        exact dvd_mul_right _ _⟩
      left_inv := fun x ↦ Subtype.ext <| by
        dsimp only
        have hx_dvd : (X - C a) ∣ quotRem m x.val := x.property
        have hdiv_mod : (X - C a) * (quotRem m x.val / (X - C a) % m₁) = quotRem m x.val % m := by
          conv_rhs => rhs; rw [hm_eq]
          rw [← mul_mod_mul_left, EuclideanDomain.mul_div_cancel' (X_sub_C_ne_zero a) hx_dvd]
        rw [quotRem_mk, hdiv_mod, (mod_eq_self_iff hm_ne).mpr (degree_quotRem_lt hm_ne x.val),
          mk_quotRem]
      right_inv := fun y ↦ by
        dsimp only
        rw [quotRem_mk, hm_eq, mul_mod_mul_left,
          (mod_eq_self_iff hm₁_ne).mpr (degree_quotRem_lt hm₁_ne y),
          mul_div_cancel_left₀ _ (X_sub_C_ne_zero a), mk_quotRem] }
  have hS_card : S.ncard = Fintype.card F ^ (k - 1) := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr hS_equiv, natCard_polyQuot hm₁_ne]
    simp [m₁]
  have hQ_fin : Finite (F[X] ⧸ Ideal.span {m}) :=
    Nat.finite_of_card_ne_zero
      (by rw [natCard_polyQuot hm_ne]; exact pow_ne_zero _ Fintype.card_ne_zero)
  have hPi_card : (Set.pi Set.univ fun _ : Fin ℓ ↦ S).ncard = Fintype.card F ^ (ℓ * (k - 1)) := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi fun _ : Fin ℓ ↦ S), Nat.card_fun,
      Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin, hS_card, ← pow_mul,
      mul_comm]
  rw [hcompl, Set.ncard_compl, Nat.card_fun, natCard_polyQuot hm_ne, Nat.card_eq_fintype_card,
    Fintype.card_fin, hPi_card]
  have hm_deg : m.natDegree = k := by simp [m]
  have hmul_k : ℓ * m.natDegree = ℓ + ℓ * (k - 1) := by
    rw [hm_deg]
    calc
      ℓ * k = ℓ * (1 + (k - 1)) := by rw [Nat.add_sub_of_le hk]
      _ = ℓ + ℓ * (k - 1) := by ring
  rw [← pow_mul, mul_comm m.natDegree ℓ, hmul_k, pow_add, ← Nat.sub_one_mul]

/-- Exact cardinality of `Polynomial.coprimeTupleSet Λ η ℓ` over a finite field `F` when `Λ` is
monic and splits over `F`, and `η` is a monic divisor of `Λ`. -/
theorem ncard_coprimeTupleSet [Fintype F] {Λ η : F[X]} (ℓ : ℕ) (hΛm : Λ.Monic)
    (hΛs : Λ.Splits) (hηm : η.Monic) (hηd : η ∣ Λ) :
    (coprimeTupleSet Λ η ℓ).ncard =
      ∏ a ∈ (Λ / η).roots.toFinset,
        (Fintype.card F ^ ℓ - 1) * Fintype.card F ^ (ℓ * ((Λ / η).rootMultiplicity a - 1)) := by
  have hη_mul : η * (Λ / η) = Λ := EuclideanDomain.mul_div_cancel' hηm.ne_zero hηd
  have hq_monic : (Λ / η).Monic := by
    rw [Monic]
    have hlc : η.leadingCoeff * (Λ / η).leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, hη_mul, hΛm.leadingCoeff]
    rwa [hηm.leadingCoeff, one_mul] at hlc
  have hq_dvd : Λ / η ∣ Λ := ⟨η, by rw [mul_comm, hη_mul]⟩
  have hq_splits : (Λ / η).Splits := hΛs.of_dvd hΛm.ne_zero hq_dvd
  have heq1 : (coprimeTupleSet Λ η ℓ).ncard = (coprimeTupleSet (Λ / η) 1 ℓ).ncard :=
    Set.ncard_congr' (coprimeTupleSetDivEquiv ℓ hΛm.ne_zero hηm hηd)
  have heq2 : (coprimeTupleSet (Λ / η) 1 ℓ).ncard =
      ∏ a : (Λ / η).roots.toFinset,
        (coprimeTupleSet ((X - C (a : F)) ^ (Λ / η).rootMultiplicity (a : F)) 1 ℓ).ncard := by
    rw [← Nat.card_coe_set_eq,
      Nat.card_congr (coprimeTupleSetFactorProdEquiv ℓ hq_monic hq_splits), Nat.card_pi]
    simp only [Nat.card_coe_set_eq]
  rw [heq1, heq2]
  have hprod :
      (∏ a : (Λ / η).roots.toFinset,
        (coprimeTupleSet ((X - C (a : F)) ^ (Λ / η).rootMultiplicity (a : F)) 1 ℓ).ncard) =
      ∏ a : (Λ / η).roots.toFinset,
        (Fintype.card F ^ ℓ - 1) *
          Fintype.card F ^ (ℓ * ((Λ / η).rootMultiplicity (a : F) - 1)) := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hpos : 0 < (Λ / η).rootMultiplicity (a : F) :=
      (rootMultiplicity_pos hq_monic.ne_zero).mpr
        ((mem_roots hq_monic.ne_zero).mp (Multiset.mem_toFinset.mp a.property))
    exact ncard_coprimeTupleSet_pow_linear (a : F) hpos ℓ
  rw [hprod]
  exact Finset.prod_coe_sort (Λ / η).roots.toFinset fun a ↦
    (Fintype.card F ^ ℓ - 1) * Fintype.card F ^ (ℓ * ((Λ / η).rootMultiplicity a - 1))

/-- For any `ℓ > 0` and any monic divisor `η ∣ Λ`, `Polynomial.coprimeTupleSet Λ η ℓ` is
nonempty over an arbitrary field `F`. -/
theorem coprimeTupleSet_nonempty {Λ η : F[X]} {ℓ : ℕ} (hℓ : 0 < ℓ) (hηm : η.Monic)
    (hηd : η ∣ Λ) :
    (coprimeTupleSet Λ η ℓ).Nonempty := by
  refine ⟨fun _ : Fin ℓ ↦ Ideal.Quotient.mk (Ideal.span {Λ}) η, ?_⟩
  rw [mem_coprimeTupleSet_iff, tupleModGcd_mk]
  have hconst : (Finset.univ.gcd fun _ : Fin ℓ ↦ η) = η := by
    have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
    rw [Finset.gcd_eq_gcd_image, Finset.image_const hne, Finset.gcd_singleton, id_eq,
      hηm.normalize_eq_self]
  rw [hconst, gcd_eq_right_iff _ _ hηm.normalize_eq_self]
  exact hηd

/-- Real-valued cardinality formula for `Polynomial.coprimeTupleSet Λ η ℓ` over a finite field `F`
when `Λ` is monic and splits over `F`, and `η` is a monic divisor of `Λ`. -/
theorem real_ncard_coprimeTupleSet [Fintype F] {Λ η : F[X]} (ℓ : ℕ) (hΛm : Λ.Monic)
    (hΛs : Λ.Splits) (hηm : η.Monic) (hηd : η ∣ Λ) :
    ((coprimeTupleSet Λ η ℓ).ncard : ℝ) =
      (Fintype.card F : ℝ) ^ (ℓ * (Λ / η).natDegree) *
        ∏ _a ∈ (Λ / η).roots.toFinset, (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by
  have hη_mul : η * (Λ / η) = Λ := EuclideanDomain.mul_div_cancel' hηm.ne_zero hηd
  have hq_monic : (Λ / η).Monic := by
    rw [Monic]
    have hlc : η.leadingCoeff * (Λ / η).leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, hη_mul, hΛm.leadingCoeff]
    rwa [hηm.leadingCoeff, one_mul] at hlc
  have hq_dvd : Λ / η ∣ Λ := ⟨η, by rw [mul_comm, hη_mul]⟩
  have hq_splits : (Λ / η).Splits := hΛs.of_dvd hΛm.ne_zero hq_dvd
  have hdeg : (Λ / η).natDegree = ∑ a ∈ (Λ / η).roots.toFinset, (Λ / η).rootMultiplicity a := by
    conv_lhs => rw [splits_eq_splitPoly_roots hq_monic hq_splits, natDegree_splitPoly]
    exact Finset.sum_coe_sort (Λ / η).roots.toFinset fun a ↦ (Λ / η).rootMultiplicity a
  have hcard := ncard_coprimeTupleSet ℓ hΛm hΛs hηm hηd
  have hcast : ((coprimeTupleSet Λ η ℓ).ncard : ℝ) =
      ∏ a ∈ (Λ / η).roots.toFinset,
        ((Fintype.card F : ℝ) ^ ℓ - 1) *
          (Fintype.card F : ℝ) ^ (ℓ * ((Λ / η).rootMultiplicity a - 1)) := by
    rw [hcard, Nat.cast_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hpow_ge : 1 ≤ Fintype.card F ^ ℓ := Nat.one_le_pow ℓ _ Fintype.card_pos
    rw [Nat.cast_mul, Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_one, Nat.cast_pow]
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqℓ_ne : (Fintype.card F : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ hq_pos.ne'
  have hfactor : ∀ a ∈ (Λ / η).roots.toFinset,
      ((Fintype.card F : ℝ) ^ ℓ - 1) *
        (Fintype.card F : ℝ) ^ (ℓ * ((Λ / η).rootMultiplicity a - 1)) =
      (Fintype.card F : ℝ) ^ (ℓ * (Λ / η).rootMultiplicity a) *
        (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by
    intro a ha
    have hm_pos : 1 ≤ (Λ / η).rootMultiplicity a :=
      (rootMultiplicity_pos hq_monic.ne_zero).mpr
        ((mem_roots hq_monic.ne_zero).mp (Multiset.mem_toFinset.mp ha))
    have hexp : ℓ + ℓ * ((Λ / η).rootMultiplicity a - 1) = ℓ * (Λ / η).rootMultiplicity a := by
      calc
        ℓ + ℓ * ((Λ / η).rootMultiplicity a - 1) =
            ℓ * (1 + ((Λ / η).rootMultiplicity a - 1)) := by ring
        _ = ℓ * (Λ / η).rootMultiplicity a := by rw [Nat.add_sub_of_le hm_pos]
    have hsub : (Fintype.card F : ℝ) ^ ℓ - 1 =
        (Fintype.card F : ℝ) ^ ℓ * (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by
      field_simp [hqℓ_ne]
    rw [hsub]
    calc
      (Fintype.card F : ℝ) ^ ℓ * (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) *
          (Fintype.card F : ℝ) ^ (ℓ * ((Λ / η).rootMultiplicity a - 1)) =
          ((Fintype.card F : ℝ) ^ ℓ *
            (Fintype.card F : ℝ) ^ (ℓ * ((Λ / η).rootMultiplicity a - 1))) *
            (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by ring
      _ = (Fintype.card F : ℝ) ^ (ℓ + ℓ * ((Λ / η).rootMultiplicity a - 1)) *
            (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by rw [pow_add]
      _ = (Fintype.card F : ℝ) ^ (ℓ * (Λ / η).rootMultiplicity a) *
            (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by rw [hexp]
  rw [hcast, Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hdeg, Finset.mul_sum]

/-- Euler-totient specialization (`ℓ = 1`) of `Polynomial.ncard_coprimeTupleSet`. -/
theorem ncard_coprimeTupleSet_one [Fintype F] {Λ η : F[X]} (hΛm : Λ.Monic)
    (hΛs : Λ.Splits) (hηm : η.Monic) (hηd : η ∣ Λ) :
    (coprimeTupleSet Λ η 1).ncard =
      ∏ a ∈ (Λ / η).roots.toFinset,
        (Fintype.card F - 1) * Fintype.card F ^ ((Λ / η).rootMultiplicity a - 1) := by
  simpa using ncard_coprimeTupleSet 1 hΛm hΛs hηm hηd

/-- Real-valued Euler-totient specialization (`ℓ = 1`) of `Polynomial.real_ncard_coprimeTupleSet`.
-/
theorem real_ncard_coprimeTupleSet_one [Fintype F] {Λ η : F[X]} (hΛm : Λ.Monic)
    (hΛs : Λ.Splits) (hηm : η.Monic) (hηd : η ∣ Λ) :
    ((coprimeTupleSet Λ η 1).ncard : ℝ) =
      (Fintype.card F : ℝ) ^ (Λ / η).natDegree *
        ∏ _a ∈ (Λ / η).roots.toFinset, (1 - 1 / (Fintype.card F : ℝ)) := by
  simpa using real_ncard_coprimeTupleSet 1 hΛm hΛs hηm hηd

end Cardinality

end Polynomial
