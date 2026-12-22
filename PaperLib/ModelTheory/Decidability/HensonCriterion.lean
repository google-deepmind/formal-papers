module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs

import PaperLib.NumberTheory.Diophantine.DPRM
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Henson's Undecidability Criterion for Rings of Algebraic Integers

Formalization of **Henson's Criterion** under standard Lean axioms: if an integral domain `R` of
characteristic
zero integral over `ℤ` admits a uniformly definable family of arbitrarily large finite subsets in
`FirstOrder.Language.ring`, then `FirstOrder.Language.ring.completeTheory R` is undecidable.

## Main declarations

- `FirstOrder.Ring.HasArbitrarilyLargeFiniteDefinableFamily` (`_def`, `_iff`, `of_formula`,
  `infinite`, `not_hasArbitrarilyLargeFiniteDefinableFamily_of_finite`).
- `FirstOrder.Ring.exists_not_isCoprime_iff_mem`,
  `FirstOrder.Ring.exists_not_isCoprime_pair_iff`,
  `FirstOrder.Ring.exists_not_isCoprime_triple_iff`: uniform coding of subsets, binary relations,
  and ternary relations on finite subsets of integral domains of algebraic integers.
- `FirstOrder.Ring.isUndecidable_completeTheory_of_hasArbitrarilyLargeFiniteDefinableFamily`:
  **Henson's Criterion** via Rosser's inseparable c.e. sets, DPRM, and initial-segment arithmetic.
- Witnesses: `FirstOrder.Ring.hasArbitrarilyLargeFiniteDefinableFamily_int`,
  `FirstOrder.Ring.isUndecidable_completeTheory_int`,
  `FirstOrder.Ring.not_hasArbitrarilyLargeFiniteDefinableFamily_zmod_two`.

## References

* Caleb Springer, *Definability and decidability for rings of integers in totally imaginary
  fields*, arXiv:2207.00140 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FirstOrder.Ring

open FirstOrder FirstOrder.Language
open scoped BigOperators

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ### 1. Arbitrarily Large Finite Definable Families -/

section DefinableFamily

/-- A ring `R` has an *arbitrarily large finite definable family* if some `Language.ring`-formula
`φ(p, x)` has finite parameter fibers `{x : R | φ(p, x)}` of arbitrarily large cardinality. -/
def HasArbitrarilyLargeFiniteDefinableFamily (R : Type*) [Ring R] : Prop :=
  ∃ (k : ℕ) (φ : Language.ring.Formula (Fin k ⊕ Fin 1)),
    ∀ N : ℕ, ∃ p : Fin k → R,
      let S : Set R := {x : R | φ.Realize (Sum.elim p (fun _ ↦ x))}
      S.Finite ∧ N ≤ S.ncard
theorem hasArbitrarilyLargeFiniteDefinableFamily_def (R : Type*) [Ring R] :
    HasArbitrarilyLargeFiniteDefinableFamily R =
      (∃ (k : ℕ) (φ : Language.ring.Formula (Fin k ⊕ Fin 1)), ∀ N : ℕ, ∃ p : Fin k → R,
        let S : Set R := {x : R | φ.Realize (Sum.elim p (fun _ ↦ x))}
        S.Finite ∧ N ≤ S.ncard) := rfl
@[simp, grind =]
theorem hasArbitrarilyLargeFiniteDefinableFamily_iff (R : Type*) [Ring R] :
    HasArbitrarilyLargeFiniteDefinableFamily R ↔
      ∃ (k : ℕ) (φ : Language.ring.Formula (Fin k ⊕ Fin 1)), ∀ N : ℕ, ∃ p : Fin k → R,
        let S : Set R := {x : R | φ.Realize (Sum.elim p (fun _ ↦ x))}
        S.Finite ∧ N ≤ S.ncard := Iff.rfl

/-- Constructor for `HasArbitrarilyLargeFiniteDefinableFamily` from an explicit formula `φ`. -/
theorem HasArbitrarilyLargeFiniteDefinableFamily.of_formula {R : Type*} [Ring R] {k : ℕ}
    (φ : Language.ring.Formula (Fin k ⊕ Fin 1))
    (hφ : ∀ N : ℕ, ∃ p : Fin k → R,
      let S : Set R := {x : R | φ.Realize (Sum.elim p (fun _ ↦ x))}
      S.Finite ∧ N ≤ S.ncard) : HasArbitrarilyLargeFiniteDefinableFamily R := ⟨k, φ, hφ⟩

/-- Every ring admitting an arbitrarily large finite definable family is infinite. -/
theorem HasArbitrarilyLargeFiniteDefinableFamily.infinite {R : Type*} [Ring R]
    (hF : HasArbitrarilyLargeFiniteDefinableFamily R) : Infinite R := by
  by_contra hnot; rw [not_infinite_iff_finite] at hnot
  obtain ⟨k, φ, hφ⟩ := hF; obtain ⟨p, -, hcard⟩ := hφ (Nat.card R + 1)
  have hle : ({x : R | φ.Realize (Sum.elim p (fun _ ↦ x))}).ncard ≤ Nat.card R :=
    (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq (Set.ncard_univ R)
  omega

/-- No finite ring admits an arbitrarily large finite definable family. -/
theorem not_hasArbitrarilyLargeFiniteDefinableFamily_of_finite (R : Type*) [Ring R] [Finite R] :
    ¬ HasArbitrarilyLargeFiniteDefinableFamily R :=
  fun hF ↦ not_finite_iff_infinite.mpr hF.infinite ‹Finite R›

end DefinableFamily

/-! ### 2. Uniform Subset, Pair, and Triple Coding in Integral Domains of Algebraic Integers -/

section AlgebraicIntegerCoding

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Algebra.IsIntegral ℤ R]

omit [IsDomain R] in
private lemma not_isUnit_natPrime_cast {p : ℕ} (hp : p.Prime) : ¬ IsUnit ((p : ℕ) : R) := by
  rintro ⟨u, hu⟩; set w : R := ((u⁻¹ : Rˣ) : R)
  have hpw : ((p : ℕ) : R) * w = 1 := by simp [← hu, w]
  obtain ⟨f, hf_monic, hf_root⟩ := Algebra.IsIntegral.isIntegral (R := ℤ) w
  set d := f.natDegree
  have hsum : ∑ i ∈ Finset.range (d + 1), (f.coeff i : R) * w ^ i = 0 := by
    have h := Polynomial.aeval_eq_sum_range (x := w) (p := f)
    rw [Polynomial.aeval_def, hf_root] at h; simpa [Algebra.smul_def, d] using h.symm
  have hmul : ((∑ i ∈ Finset.range (d + 1), f.coeff i * (p : ℤ) ^ (d - i) : ℤ) : R) = 0 := by
    have h0 : ((p : ℕ) : R) ^ d * ∑ i ∈ Finset.range (d + 1), (f.coeff i : R) * w ^ i = 0 := by
      rw [hsum, mul_zero]
    rw [Finset.mul_sum] at h0; push_cast; convert h0 using 2 with i hi
    have hsp : ((p : ℕ) : R) ^ d = ((p : ℕ) : R) ^ (d - i) * ((p : ℕ) : R) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    calc (f.coeff i : R) * ((p : ℕ) : R) ^ (d - i)
        = (f.coeff i : R) * ((p : ℕ) : R) ^ (d - i) * (((p : ℕ) : R) * w) ^ i := by
            rw [hpw, one_pow, mul_one]
      _ = ((p : ℕ) : R) ^ d * ((f.coeff i : R) * w ^ i) := by rw [mul_pow, hsp]; ring
  have hint := Int.cast_eq_zero.mp hmul
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hf_monic.coeff_natDegree] at hint
  have hdvd : (p : ℤ) ∣ ∑ i ∈ Finset.range d, f.coeff i * (p : ℤ) ^ (d - i) :=
    Finset.dvd_sum fun i hi ↦ have := Finset.mem_range.mp hi
      dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (dvd_neg.mp (by
    rwa [show ∑ i ∈ Finset.range d, f.coeff i * (p : ℤ) ^ (d - i) = -1 by linarith] at hdvd)))

omit [CharZero R] in
private lemma exists_pos_nat_dvd {z : R} (hz : z ≠ 0) : ∃ c : ℕ, 0 < c ∧ z ∣ ((c : ℕ) : R) := by
  obtain ⟨f, hf_monic, hf_root⟩ := Algebra.IsIntegral.isIntegral (R := ℤ) z
  have hconst : ∀ g : Polynomial ℤ, Polynomial.aeval z g = 0 → z ∣ (g.coeff 0 : R) := fun g hr ↦ by
    have hs := congrArg (Polynomial.aeval z) (Polynomial.divX_mul_X_add g)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast, hr] at hs
    exact ⟨-Polynomial.aeval z g.divX, by linear_combination hs⟩
  have haux : ∀ n : ℕ, ∀ g : Polynomial ℤ,
      g ≠ 0 → g.natDegree ≤ n → Polynomial.aeval z g = 0 → ∃ c : ℤ, c ≠ 0 ∧ z ∣ (c : R) := by
    intro n; induction n with
    | zero =>
      intro g hg_ne hg_deg hg_root
      refine ⟨g.coeff 0, fun hc ↦ hg_ne (by ext i; cases i with
        | zero => exact hc
        | succ _ => exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)), hconst g hg_root⟩
    | succ n ih =>
      intro g hg_ne hg_deg hg_root; by_cases hc0 : g.coeff 0 = 0
      · have hmul : g.divX * Polynomial.X = g := by
          have h := Polynomial.divX_mul_X_add g; rwa [hc0, map_zero, add_zero] at h
        have hdiv_ne : g.divX ≠ 0 := fun h0 ↦ hg_ne (by rw [← hmul, h0, zero_mul])
        have hdiv_root : Polynomial.aeval z g.divX = 0 := by
          have h := congrArg (Polynomial.aeval z) hmul
          rw [map_mul, Polynomial.aeval_X, hg_root] at h
          exact (mul_eq_zero.mp h).resolve_right hz
        have hlt : g.divX.natDegree < g.natDegree := by
          conv_rhs => rw [← hmul]
          rw [Polynomial.natDegree_mul_X hdiv_ne]; exact Nat.lt_succ_self _
        exact ih g.divX hdiv_ne (by omega) hdiv_root
      · exact ⟨g.coeff 0, hc0, hconst g hg_root⟩
  obtain ⟨c, hc0, hdvd⟩ := haux f.natDegree f hf_monic.ne_zero le_rfl hf_root
  refine ⟨c.natAbs, Int.natAbs_pos.mpr hc0, ?_⟩
  rcases Int.natAbs_eq c with h | h
  · have hc : ((c.natAbs : ℕ) : R) = (c : R) := by rw [← Int.cast_natCast, ← h]
    rwa [hc]
  · have hc : ((c.natAbs : ℕ) : R) = -(c : R) := by
      rw [← Int.cast_natCast, show (c.natAbs : ℤ) = -c by omega, Int.cast_neg]
    rw [hc]; exact dvd_neg.mpr hdvd

private noncomputable def largePrimeSeq (B : ℕ) : ℕ → ℕ
  | 0 => Nat.find (Nat.exists_infinite_primes (B + 1))
  | n + 1 => Nat.find (Nat.exists_infinite_primes (largePrimeSeq B n + 1))
private lemma largePrimeSeq_spec (B : ℕ) :
    (∀ n, (largePrimeSeq B n).Prime) ∧ StrictMono (largePrimeSeq B) ∧
      ∀ n, B < largePrimeSeq B n := by
  have hp : ∀ n, (largePrimeSeq B n).Prime
    | 0 => (Nat.find_spec (Nat.exists_infinite_primes (B + 1))).2
    | n + 1 => (Nat.find_spec (Nat.exists_infinite_primes (largePrimeSeq B n + 1))).2
  have hm : StrictMono (largePrimeSeq B) := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Nat.find_spec (Nat.exists_infinite_primes (largePrimeSeq B n + 1))).1
  exact ⟨hp, hm, fun n ↦ lt_of_lt_of_le
    (Nat.lt_of_succ_le (Nat.find_spec (Nat.exists_infinite_primes (B + 1))).1)
    (hm.monotone (Nat.zero_le n))⟩

/-- **Uniform Subset Coding**: for any finite `S : Finset R` and subset `T ⊆ S` in an integral
domain of algebraic integers, there exist `a, q : R` cutting out `T` inside `S` via
`¬ IsCoprime (a - x) q`. -/
theorem exists_not_isCoprime_iff_mem (S T : Finset R) (hTS : T ⊆ S) :
    ∃ a q : R, ∀ x ∈ S, ¬ IsCoprime (a - x) q ↔ x ∈ T := by
  classical
  let cNat : R × R → ℕ := fun p ↦
    if h : p.1 ≠ p.2 then (exists_pos_nat_dvd (sub_ne_zero.mpr h)).choose else 0
  have hc_pos : ∀ x y : R, x ≠ y → 0 < cNat (x, y) := fun x y h ↦ by
    simpa [cNat, h] using (exists_pos_nat_dvd (sub_ne_zero.mpr h)).choose_spec.1
  have hc_dvd : ∀ x y : R, x ≠ y → (x - y) ∣ ((cNat (x, y) : ℕ) : R) := fun x y h ↦ by
    simpa [cNat, h] using (exists_pos_nat_dvd (sub_ne_zero.mpr h)).choose_spec.2
  let B : ℕ := (S ×ˢ S).sup cNat; obtain ⟨hlp, hlm, hlt⟩ := largePrimeSeq_spec B
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let pFun : R → ℕ := fun t ↦ if ht : t ∈ T then largePrimeSeq B (e.symm ⟨t, ht⟩).val else 2
  have hp_p : ∀ t ∈ T, (pFun t).Prime := fun t ht ↦ by simpa [pFun, ht] using hlp _
  have hp_gt : ∀ t ∈ T, B < pFun t := fun t ht ↦ by simpa [pFun, ht] using hlt _
  have hp_ne : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → pFun t₁ ≠ pFun t₂ := fun t₁ ht₁ t₂ ht₂ hne heq ↦ by
    simp only [pFun, ht₁, ht₂, ↓reduceDIte] at heq
    exact hne (congrArg Subtype.val (e.symm.injective (Fin.ext (hlm.injective heq))))
  let Q : R → ℕ := fun t ↦ ∏ t' ∈ T.erase t, pFun t'
  have hbez : ∀ t ∈ T, ∃ u v : ℤ, u * (Q t : ℤ) + v * (pFun t : ℤ) = 1 := fun t ht ↦
    Int.isCoprime_iff_gcd_eq_one.mpr (by
      rw [Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast]
      exact Nat.Coprime.prod_left fun t' ht' ↦
        (Nat.coprime_primes (hp_p t' (Finset.mem_erase.mp ht').2) (hp_p t ht)).mpr
          (hp_ne t' (Finset.mem_erase.mp ht').2 t ht (Finset.mem_erase.mp ht').1))
  let eInt : R → ℤ := fun t ↦ (if ht : t ∈ T then (hbez t ht).choose else 0) * (Q t : ℤ)
  have he_s : ∀ t ∈ T, (pFun t : ℤ) ∣ (eInt t - 1) := fun t ht ↦ by
    obtain ⟨v, hv⟩ := (hbez t ht).choose_spec
    exact ⟨-v, by dsimp [eInt]; simp only [ht, ↓reduceDIte]; linarith⟩
  have he_o : ∀ t ∈ T, ∀ t' ∈ T, t' ≠ t → (pFun t : ℤ) ∣ eInt t' := fun t ht _ _ hne ↦
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr
      (Finset.dvd_prod_of_mem pFun (Finset.mem_erase.mpr ⟨hne.symm, ht⟩))) _
  let a : R := ∑ t ∈ T, (eInt t : R) * t; let q : R := ∏ t ∈ T, ((pFun t : ℕ) : R)
  have hmod : ∀ t ∈ T, ((pFun t : ℕ) : R) ∣ (a - t) := fun t ht ↦ by
    rw [show a - t = ((eInt t - 1 : ℤ) : R) * t + ∑ t' ∈ T.erase t, (eInt t' : R) * t' by
      rw [show a = (eInt t : R) * t + ∑ t' ∈ T.erase t, (eInt t' : R) * t' from
        (Finset.add_sum_erase T (fun t' ↦ (eInt t' : R) * t') ht).symm]; push_cast; ring]
    refine dvd_add ?_ (Finset.dvd_sum fun t' ht' ↦ ?_)
    · obtain ⟨w, hw⟩ := he_s t ht; refine ⟨(w : R) * t, ?_⟩
      have hc := congrArg (Int.cast : ℤ → R) hw
      simp only [Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_natCast] at hc
      rw [show ((eInt t - 1 : ℤ) : R) = (eInt t : R) - 1 by push_cast; rfl, hc]; ring
    · obtain ⟨w, hw⟩ := he_o t ht t' (Finset.mem_erase.mp ht').2 (Finset.mem_erase.mp ht').1
      refine ⟨(w : R) * t', ?_⟩
      have hc := congrArg (Int.cast : ℤ → R) hw
      simp only [Int.cast_mul, Int.cast_natCast] at hc; rw [hc]; ring
  refine ⟨a, q, fun x hxS ↦ ⟨fun hnc ↦ ?_, fun hxT ⟨r, s, hrs⟩ ↦ ?_⟩⟩
  · by_contra hxT; refine hnc (IsCoprime.prod_right fun t ht ↦ ?_)
    have htx : t ≠ x := fun h ↦ hxT (h ▸ ht)
    obtain ⟨r, s, hrs⟩ : IsCoprime (cNat (t, x) : ℤ) (pFun t : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by
        rw [Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast]
        exact ((hp_p t ht).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (hc_pos t x htx)
          (lt_of_le_of_lt (Finset.le_sup (f := cNat) (Finset.mem_product.mpr ⟨hTS ht, hxS⟩))
            (hp_gt t ht)))).symm)
    obtain ⟨w, hw⟩ := hc_dvd t x htx; obtain ⟨m, hm⟩ := hmod t ht
    refine ⟨(r : R) * w, (s : R) - (r : R) * w * m, ?_⟩
    have hc : (r : R) * ((cNat (t, x) : ℕ) : R) + (s : R) * ((pFun t : ℕ) : R) = 1 := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using
        congrArg (Int.cast : ℤ → R) hrs
    linear_combination hc - (r : R) * hw + (r : R) * w * hm
  · exact not_isUnit_natPrime_cast (R := R) (hp_p x hxT) (isUnit_of_dvd_one (by
      rw [← hrs]; exact dvd_add (dvd_mul_of_dvd_right (hmod x hxT) r)
        (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t ↦ ((pFun t : ℕ) : R)) hxT) s)))

omit [Algebra.IsIntegral ℤ R] in
private lemma exists_nat_add_mul_injOn (S : Finset R) :
    ∃ c : ℕ, ∀ x₁ ∈ S, ∀ y₁ ∈ S, ∀ x₂ ∈ S, ∀ y₂ ∈ S,
      x₁ + (c : R) * y₁ = x₂ + (c : R) * y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
  classical
  let bad : (R × R) × (R × R) → ℕ := fun p ↦
    if h : ∃ c : ℕ, (p.1.1 ≠ p.2.1 ∨ p.1.2 ≠ p.2.2) ∧
        p.1.1 + (c : R) * p.1.2 = p.2.1 + (c : R) * p.2.2 then h.choose else 0
  let c : ℕ := ((S ×ˢ S) ×ˢ (S ×ˢ S)).sup bad + 1
  refine ⟨c, fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ heq ↦ ?_⟩; by_contra hne
  have hex : ∃ c' : ℕ, (x₁ ≠ x₂ ∨ y₁ ≠ y₂) ∧ x₁ + (c' : R) * y₁ = x₂ + (c' : R) * y₂ :=
    ⟨c, not_and_or.mp hne, heq⟩
  set c₀ := bad ((x₁, y₁), (x₂, y₂))
  have hc₀_eq : x₁ + (c₀ : R) * y₁ = x₂ + (c₀ : R) * y₂ := by
    have hval : c₀ = hex.choose := by simp only [c₀, bad, hex, ↓reduceDIte]
    rw [hval]; exact hex.choose_spec.2
  have hc₀_lt : c₀ < c := Nat.lt_succ_of_le (Finset.le_sup (f := bad) (Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨hx₁, hy₁⟩, Finset.mem_product.mpr ⟨hx₂, hy₂⟩⟩))
  by_cases hy : y₁ = y₂
  · rw [hy] at heq; exact hne ⟨by linear_combination heq, hy⟩
  · have hmul : ((c : R) - (c₀ : R)) * (y₁ - y₂) = 0 := by linear_combination heq - hc₀_eq
    exact (Nat.ne_of_lt hc₀_lt) (Nat.cast_injective (sub_eq_zero.mp
      ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hy)))).symm

private lemma exists_not_isCoprime_of_injOn {α : Type*} (S : Finset α) (f : α → R)
    (hf : Set.InjOn f S) (P : α → Prop) : ∃ a q : R, ∀ x ∈ S, ¬ IsCoprime (a - f x) q ↔ P x := by
  classical
  obtain ⟨a, q, haq⟩ := exists_not_isCoprime_iff_mem (S.image f) ((S.filter P).image f)
    (Finset.image_subset_image (Finset.filter_subset _ _))
  refine ⟨a, q, fun x hx ↦ ?_⟩
  rw [haq (f x) (Finset.mem_image_of_mem f hx)]; simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨x', ⟨hx', hP⟩, heq⟩ ↦ hf hx' hx heq ▸ hP, fun hP ↦ ⟨x, ⟨hx, hP⟩, rfl⟩⟩

private lemma exists_shared_coding (S : Finset R) (P : R → R → Prop) (Q₁ Q₂ : R → R → R → Prop) :
    ∃ c₁ c₂ aP qP a₁ q₁ a₂ q₂ : R,
      (∀ x ∈ S, ∀ y ∈ S, ¬ IsCoprime (aP - (x + c₁ * y)) qP ↔ P x y) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ IsCoprime (a₁ - (x + c₂ * (y + c₁ * z))) q₁ ↔ Q₁ x y z) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ IsCoprime (a₂ - (x + c₂ * (y + c₁ * z))) q₂ ↔ Q₂ x y z) := by
  classical
  obtain ⟨c₁, hc₁⟩ := exists_nat_add_mul_injOn S
  let f₁ : R × R → R := fun p ↦ p.1 + (c₁ : R) * p.2; let S' := (S ×ˢ S).image f₁
  obtain ⟨c₂, hc₂⟩ := exists_nat_add_mul_injOn (S ∪ S')
  let f₂ : R × (R × R) → R := fun p ↦ p.1 + (c₂ : R) * (p.2.1 + (c₁ : R) * p.2.2)
  let S3 := S ×ˢ (S ×ˢ S)
  have hf₁ : Set.InjOn f₁ (S ×ˢ S : Finset (R × R)) := fun ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq ↦ by
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := hc₁ x₁ h₁.1 y₁ h₁.2 x₂ h₂.1 y₂ h₂.2 heq; rfl
  have hf₂ : Set.InjOn f₂ S3 := fun ⟨x₁, y₁, z₁⟩ h₁ ⟨x₂, y₂, z₂⟩ h₂ heq ↦ by
    simp only [S3, Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h₁ h₂
    obtain ⟨rfl, hm⟩ := hc₂ x₁ (Finset.mem_union_left S' h₁.1) (f₁ (y₁, z₁))
      (Finset.mem_union_right S (Finset.mem_image_of_mem f₁ (Finset.mem_product.mpr h₁.2)))
      x₂ (Finset.mem_union_left S' h₂.1) (f₁ (y₂, z₂))
      (Finset.mem_union_right S (Finset.mem_image_of_mem f₁ (Finset.mem_product.mpr h₂.2))) heq
    obtain ⟨rfl, rfl⟩ := hc₁ y₁ h₁.2.1 z₁ h₁.2.2 y₂ h₂.2.1 z₂ h₂.2.2 hm; rfl
  obtain ⟨aP, qP, hP⟩ := exists_not_isCoprime_of_injOn (S ×ˢ S) f₁ hf₁ fun p ↦ P p.1 p.2
  obtain ⟨a₁, q₁, h₁⟩ := exists_not_isCoprime_of_injOn S3 f₂ hf₂ fun p ↦ Q₁ p.1 p.2.1 p.2.2
  obtain ⟨a₂, q₂, h₂⟩ := exists_not_isCoprime_of_injOn S3 f₂ hf₂ fun p ↦ Q₂ p.1 p.2.1 p.2.2
  have hm3 : ∀ {x y z}, x ∈ S → y ∈ S → z ∈ S → (x, (y, z)) ∈ S3 := fun hx hy hz ↦
    Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hy, hz⟩⟩
  exact ⟨(c₁ : R), (c₂ : R), aP, qP, a₁, q₁, a₂, q₂,
    fun x hx y hy ↦ hP (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩),
    fun x hx y hy z hz ↦ h₁ _ (hm3 hx hy hz), fun x hx y hy z hz ↦ h₂ _ (hm3 hx hy hz)⟩

/-- **Uniform Binary-Relation Coding**: for any finite `S : Finset R` and binary predicate `P` on
`R`, there exist `a, q, c : R` cutting out `P` on `S × S` via `¬ IsCoprime (a - (x + c * y)) q`. -/
theorem exists_not_isCoprime_pair_iff (S : Finset R) (P : R → R → Prop) :
    ∃ a q c : R, ∀ x ∈ S, ∀ y ∈ S, ¬ IsCoprime (a - (x + c * y)) q ↔ P x y :=
  let ⟨c₁, _, aP, qP, _, _, _, _, hP, _, _⟩ :=
    exists_shared_coding S P (fun _ _ _ ↦ False) (fun _ _ _ ↦ False)
  ⟨aP, qP, c₁, hP⟩

/-- **Uniform Ternary-Relation Coding**: for any finite `S : Finset R` and ternary predicate `Q` on
`R`, there exist `a, q, c₁, c₂ : R` cutting out `Q` on `S × S × S` via
`¬ IsCoprime (a - (x + c₂ * (y + c₁ * z))) q`. -/
theorem exists_not_isCoprime_triple_iff (S : Finset R) (Q : R → R → R → Prop) :
    ∃ a q c₁ c₂ : R, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      ¬ IsCoprime (a - (x + c₂ * (y + c₁ * z))) q ↔ Q x y z :=
  let ⟨c₁, c₂, _, _, a₁, q₁, _, _, _, hQ, _⟩ :=
    exists_shared_coding S (fun _ _ ↦ False) Q (fun _ _ _ ↦ False)
  ⟨a₁, q₁, c₁, c₂, hQ⟩

end AlgebraicIntegerCoding

/-! ### 3. Rosser's Recursively Inseparable Sets and Positive Polynomial Expressions -/

section RosserAndArithExpr

private def rosserSet (k e : ℕ) : Prop := k ∈ (Denumerable.ofNat Nat.Partrec.Code e).eval e
private lemma rePred_rosserSet (k : ℕ) : REPred (rosserSet k) := by
  have hevaln : Primrec fun p : ℕ × ℕ ↦ (Denumerable.ofNat Nat.Partrec.Code p.1).evaln p.2 p.1 :=
    Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst)).pair Primrec.fst)
  have hcomp : ComputablePred fun p : ℕ × ℕ ↦
      (Denumerable.ofNat Nat.Partrec.Code p.1).evaln p.2 p.1 = some k :=
    (Primrec.eq.decide.comp hevaln (Primrec.const (some k))).to_comp.computablePred.of_eq
      fun _ ↦ by simp
  refine (ComputablePred.rePred_exists
    (p := fun e s ↦ (Denumerable.ofNat Nat.Partrec.Code e).evaln s e = some k) hcomp).of_eq
    fun e ↦ by simp only [rosserSet, Nat.Partrec.Code.evaln_complete, Option.mem_def, eq_comm]
private lemma rosserSet_disjoint (e : ℕ) : ¬ (rosserSet 0 e ∧ rosserSet 1 e) :=
  fun ⟨h0, h1⟩ ↦ absurd (Part.mem_unique h0 h1) (by decide)
private lemma rosserSet_inseparable {C : ℕ → Prop} (hC : ComputablePred C)
    (h0 : ∀ e, rosserSet 0 e → C e) (h1 : ∀ e, rosserSet 1 e → ¬ C e) : False := by
  classical
  have hf : Computable fun e : ℕ ↦ bif decide (C e) then (1 : ℕ) else 0 :=
    Computable.cond hC.decide (Computable.const 1) (Computable.const 0)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf.partrec)
  set e₀ := Encodable.encode c
  have heval : (Denumerable.ofNat Nat.Partrec.Code e₀).eval e₀ =
      Part.some (bif decide (C e₀) then (1 : ℕ) else 0) := by simpa [e₀] using congrFun hc e₀
  by_cases hCe : C e₀
  · exact h1 e₀ (by change (1 : ℕ) ∈ _; rw [heval]; simp [hCe]) hCe
  · exact hCe (h0 e₀ (by change (0 : ℕ) ∈ _; rw [heval]; simp [hCe]))

private inductive ArithExpr (r : ℕ) : Type
  | zero | one | var (i : Fin r) | add (t₁ t₂ : ArithExpr r) | mul (t₁ t₂ : ArithExpr r)
private def ArithExpr.eval {r : ℕ} (v : Fin r → ℕ) : ArithExpr r → ℕ
  | .zero => 0 | .one => 1 | .var i => v i
  | .add t₁ t₂ => t₁.eval v + t₂.eval v | .mul t₁ t₂ => t₁.eval v * t₂.eval v
private def ArithExpr.bound {r : ℕ} (v : Fin r → ℕ) : ArithExpr r → ℕ
  | .zero => 0 | .one => 1 | .var i => v i
  | .add t₁ t₂ => max (t₁.bound v) (max (t₂.bound v) (t₁.eval v + t₂.eval v))
  | .mul t₁ t₂ => max (t₁.bound v) (max (t₂.bound v) (t₁.eval v * t₂.eval v))
private def ArithExpr.ofNat {r : ℕ} : ℕ → ArithExpr r
  | 0 => .zero | n + 1 => .add (ofNat n) .one
private lemma ArithExpr.eval_ofNat {r : ℕ} (v : Fin r → ℕ) (n : ℕ) :
    (ArithExpr.ofNat n : ArithExpr r).eval v = n := by
  induction n with | zero => rfl | succ n ih => simp [ArithExpr.ofNat, ArithExpr.eval, ih]
private lemma exists_pos_neg_arithExpr {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    ∃ posT negT : ArithExpr (m + 1), ∀ (e : ℕ) (w : Fin m → ℕ),
      MvPolynomial.eval (Sum.elim ![(e : ℤ)] (fun j ↦ (w j : ℤ))) P =
        (posT.eval (Fin.cons e w) : ℤ) - (negT.eval (Fin.cons e w) : ℤ) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    cases c with
    | ofNat n => exact ⟨.ofNat n, .zero, fun _ _ ↦ by simp [ArithExpr.eval_ofNat, ArithExpr.eval]⟩
    | negSucc n =>
      exact ⟨.zero, .ofNat (n + 1), fun _ _ ↦ by simp [ArithExpr.eval_ofNat, ArithExpr.eval]⟩
  | add _ _ ihp ihq =>
    obtain ⟨p₁, p₂, hp⟩ := ihp; obtain ⟨q₁, q₂, hq⟩ := ihq
    refine ⟨.add p₁ q₁, .add p₂ q₂, fun e w ↦ ?_⟩
    simp only [map_add, hp e w, hq e w, ArithExpr.eval, Nat.cast_add]; ring
  | mul_X _ s ih =>
    obtain ⟨p₁, p₂, hp⟩ := ih
    let idx : Fin (m + 1) := match s with | .inl _ => 0 | .inr j => j.succ
    refine ⟨.mul p₁ (.var idx), .mul p₂ (.var idx), fun e w ↦ ?_⟩
    simp only [map_mul, MvPolynomial.eval_X, hp e w, ArithExpr.eval, Nat.cast_mul]
    have hidx : (((Fin.cons e w : Fin (m + 1) → ℕ) idx : ℕ) : ℤ) =
        Sum.elim ![(e : ℤ)] (fun j ↦ (w j : ℤ)) s := by
      rcases s with i | j
      · fin_cases i; rfl
      · simp [idx]
    rw [hidx]; ring
private lemma exists_dioph_pair_of_rePred {P : ℕ → Prop} (hP : REPred P) :
    ∃ (m : ℕ) (posT negT : ArithExpr (m + 1)), ∀ e : ℕ,
      P e ↔ ∃ w : Fin m → ℕ, posT.eval (Fin.cons e w) = negT.eval (Fin.cons e w) := by
  have hFin : REPred (· ∈ ({v : Fin 1 → ℕ | P (v 0)} : Set (Fin 1 → ℕ))) :=
    REPred.of_manyOneReducible
      ⟨fun v : Fin 1 → ℕ ↦ v 0, (Primrec.fin_app.comp Primrec.id (Primrec.const 0)).to_comp,
        fun _ ↦ Iff.rfl⟩ hP
  obtain ⟨m, poly, hpoly⟩ := MvPolynomial.isNatDiophantine_iff.mp
    (MvPolynomial.isNatDiophantine_of_rePred hFin)
  obtain ⟨posT, negT, hPN⟩ := exists_pos_neg_arithExpr poly
  refine ⟨m, posT, negT, fun e ↦ ?_⟩
  have h1 := hpoly ![e]
  have heq : (fun i : Fin 1 ↦ ((![e] i : ℕ) : ℤ)) = ![(e : ℤ)] := by ext i; fin_cases i; rfl
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, heq] at h1
  rw [h1]; refine exists_congr fun w ↦ ?_; rw [hPN e w, sub_eq_zero]; exact Nat.cast_inj

end RosserAndArithExpr

/-! ### 4. Abstract Initial-Segment Arithmetic Structures -/

section InitialSegment

private structure SegStruct (R : Type*) where
  V : Set R
  z₀ : R
  le : R → R → Prop
  addR : R → R → R → Prop
  mulR : R → R → R → Prop

variable {R : Type*}

private def SegStruct.IsSucc (S : SegStruct R) (x y : R) : Prop :=
  x ∈ S.V ∧ y ∈ S.V ∧ S.le x y ∧ x ≠ y ∧ ∀ w ∈ S.V, S.le x w → x ≠ w → S.le y w
private def SegStruct.SatisfiesAxioms (S : SegStruct R) : Prop :=
  S.z₀ ∈ S.V ∧ (∀ x ∈ S.V, S.le x x) ∧
  (∀ x ∈ S.V, ∀ y ∈ S.V, S.le x y → S.le y x → x = y) ∧
  (∀ x ∈ S.V, ∀ y ∈ S.V, ∀ z ∈ S.V, S.le x y → S.le y z → S.le x z) ∧
  (∀ x ∈ S.V, ∀ y ∈ S.V, S.le x y ∨ S.le y x) ∧ (∀ x ∈ S.V, S.le S.z₀ x) ∧
  (∀ x ∈ S.V, (∀ y ∈ S.V, S.le y x) ∨ ∃ y ∈ S.V, S.IsSucc x y) ∧
  (∀ x ∈ S.V, ∀ z ∈ S.V, S.addR x S.z₀ z ↔ z = x) ∧
  (∀ x ∈ S.V, ∀ y ∈ S.V, ∀ y' ∈ S.V, ∀ z ∈ S.V,
    S.IsSucc y y' → (S.addR x y' z ↔ ∃ w ∈ S.V, S.addR x y w ∧ S.IsSucc w z)) ∧
  (∀ x ∈ S.V, ∀ z ∈ S.V, S.mulR x S.z₀ z ↔ z = S.z₀) ∧
  (∀ x ∈ S.V, ∀ y ∈ S.V, ∀ y' ∈ S.V, ∀ z ∈ S.V,
    S.IsSucc y y' → (S.mulR x y' z ↔ ∃ w ∈ S.V, S.mulR x y w ∧ S.addR w x z))
private lemma SegStruct.add_s1_iff_isSucc {S : SegStruct R} (hS : S.SatisfiesAxioms) {s₁ x z : R}
    (hs₁ : S.IsSucc S.z₀ s₁) (hx : x ∈ S.V) (hz : z ∈ S.V) : S.addR x s₁ z ↔ S.IsSucc x z := by
  rw [hS.2.2.2.2.2.2.2.2.1 x hx S.z₀ hS.1 s₁ hs₁.2.1 z hz hs₁]
  exact ⟨fun ⟨w, hwV, hadd, hws⟩ ↦ (hS.2.2.2.2.2.2.2.1 x hx w hwV).mp hadd ▸ hws,
    fun hxs ↦ ⟨x, hx, (hS.2.2.2.2.2.2.2.1 x hx x hx).mpr rfl, hxs⟩⟩

private noncomputable def SegStruct.embed (S : SegStruct R) : ℕ → Option R
  | 0 => some S.z₀
  | n + 1 => match S.embed n with
    | none => none
    | some v => @dite _ (∃ y, S.IsSucc v y) (Classical.propDecidable _)
        (fun h ↦ some h.choose) (fun _ ↦ none)
private lemma SegStruct.embed_mem {S : SegStruct R} (hS : S.SatisfiesAxioms) :
    ∀ {n : ℕ} {v : R}, S.embed n = some v → v ∈ S.V
  | 0, _, h => (Option.some.inj h) ▸ hS.1
  | n + 1, _, h => by
    unfold SegStruct.embed at h; cases he : S.embed n with
    | none => rw [he] at h; cases h
    | some _ =>
      rw [he] at h; dsimp only at h; split_ifs at h with hex
      exact (Option.some.inj h) ▸ hex.choose_spec.2.1
private lemma SegStruct.embed_succ_iff {S : SegStruct R} (hS : S.SatisfiesAxioms) (n : ℕ) (y : R) :
    S.embed (n + 1) = some y ↔ ∃ x, S.embed n = some x ∧ S.IsSucc x y := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hsucc⟩ ↦ ?_⟩
  · unfold SegStruct.embed at h; cases he : S.embed n with
    | none => rw [he] at h; cases h
    | some x =>
      rw [he] at h; dsimp only at h; split_ifs at h with hex
      exact ⟨x, rfl, (Option.some.inj h) ▸ hex.choose_spec⟩
  · have hex : ∃ y', S.IsSucc x y' := ⟨y, hsucc⟩
    unfold SegStruct.embed; simp only [hx, hex, ↓reduceDIte, Option.some.injEq]
    have h1 := hex.choose_spec
    exact hS.2.2.1 _ h1.2.1 y hsucc.2.1 (h1.2.2.2.2 y hsucc.2.1 hsucc.2.2.1 hsucc.2.2.2.1)
      (hsucc.2.2.2.2 _ h1.2.1 h1.2.2.1 h1.2.2.2.1)
private lemma SegStruct.embed_isSome_of_le {S : SegStruct R} (hS : S.SatisfiesAxioms) :
    ∀ {m n : ℕ} {v : R}, m ≤ n → S.embed n = some v → ∃ u, S.embed m = some u
  | m, 0, v, hmn, hv => ⟨v, (Nat.eq_zero_of_le_zero hmn).symm ▸ hv⟩
  | m, n + 1, v, hmn, hv => by
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact ⟨v, hv⟩
    · exact S.embed_isSome_of_le hS (Nat.lt_succ_iff.mp hlt)
        ((S.embed_succ_iff hS n v).mp hv).choose_spec.1
private lemma SegStruct.embed_lt_of_lt {S : SegStruct R} (hS : S.SatisfiesAxioms) :
    ∀ {m n : ℕ} {u v : R}, m < n → S.embed m = some u → S.embed n = some v → S.le u v ∧ u ≠ v := by
  intro m n; induction n with
  | zero => intro _ _ hlt; omega
  | succ n ih =>
    intro u v hlt hu hv; obtain ⟨w, hw, hsucc⟩ := (S.embed_succ_iff hS n v).mp hv
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
    · exact (Option.some.inj (hu.symm.trans hw)) ▸ ⟨hsucc.2.2.1, hsucc.2.2.2.1⟩
    · obtain ⟨hle, -⟩ := ih hlt' hu hw
      refine ⟨hS.2.2.2.1 u (S.embed_mem hS hu) w hsucc.1 v hsucc.2.1 hle hsucc.2.2.1, fun heq ↦ ?_⟩
      subst heq; exact hsucc.2.2.2.1 (hS.2.2.1 w hsucc.1 u hsucc.2.1 hsucc.2.2.1 hle)
private lemma SegStruct.embed_le_iff {S : SegStruct R} (hS : S.SatisfiesAxioms) {m n : ℕ} {u v : R}
    (hu : S.embed m = some u) (hv : S.embed n = some v) : S.le u v ↔ m ≤ n := by
  refine ⟨fun hle ↦ ?_, fun hmn ↦ ?_⟩
  · by_contra hnot; obtain ⟨hvu, hne⟩ := S.embed_lt_of_lt hS (Nat.lt_of_not_ge hnot) hv hu
    exact hne (hS.2.2.1 v (S.embed_mem hS hv) u (S.embed_mem hS hu) hvu hle)
  · rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact (Option.some.inj (hu.symm.trans hv)) ▸ hS.2.1 u (S.embed_mem hS hu)
    · exact (S.embed_lt_of_lt hS hlt hu hv).1
private lemma SegStruct.initial_segment {S : SegStruct R} (hS : S.SatisfiesAxioms) :
    ∀ {n : ℕ} {v : R}, S.embed n = some v → ∀ x ∈ S.V, S.le x v → ∃ k ≤ n, S.embed k = some x
  | 0, _, hv, x, hxV, hle => by
    obtain rfl := Option.some.inj hv
    exact ⟨0, le_rfl, congrArg some (hS.2.2.1 x hxV S.z₀ hS.1 hle (hS.2.2.2.2.2.1 x hxV)).symm⟩
  | n + 1, v', hv', x, hxV, hle => by
    obtain ⟨v, hv, hsucc⟩ := (S.embed_succ_iff hS n v').mp hv'
    rcases hS.2.2.2.2.1 x hxV v hsucc.1 with hxv | hvx
    · obtain ⟨k, hk, he⟩ := S.initial_segment hS hv x hxV hxv; exact ⟨k, Nat.le_succ_of_le hk, he⟩
    · by_cases hxeq : v = x
      · exact ⟨n, Nat.le_succ n, hxeq ▸ hv⟩
      · exact ⟨n + 1, le_rfl,
          (hS.2.2.1 x hxV v' hsucc.2.1 hle (hsucc.2.2.2.2 x hxV hvx hxeq)) ▸ hv'⟩
private lemma SegStruct.nonstandard_gt_all {S : SegStruct R} (hS : S.SatisfiesAxioms) {u : R}
    (huV : u ∈ S.V) (hns : ∀ k : ℕ, S.embed k ≠ some u) :
    ∀ k : ℕ, ∃ vk, S.embed k = some vk ∧ S.le vk u ∧ vk ≠ u := by
  intro k; induction k with
  | zero => exact ⟨S.z₀, rfl, hS.2.2.2.2.2.1 u huV, fun h ↦ hns 0 (congrArg some h)⟩
  | succ k ih =>
    obtain ⟨vk, hvk, hle, hne⟩ := ih; have hvkV := S.embed_mem hS hvk
    obtain ⟨vk', -, hsucc⟩ := (hS.2.2.2.2.2.2.1 vk hvkV).resolve_left fun hmax ↦
      hne (hS.2.2.1 vk hvkV u huV hle (hmax u huV))
    have hvk'_eq := (S.embed_succ_iff hS k vk').mpr ⟨vk, hvk, hsucc⟩
    exact ⟨vk', hvk'_eq, hsucc.2.2.2.2 u huV hle hne, fun h ↦ hns (k + 1) (h ▸ hvk'_eq)⟩
private lemma SegStruct.embed_add_iff {S : SegStruct R} (hS : S.SatisfiesAxioms) :
    ∀ {a b : ℕ} {va vb : R}, S.embed a = some va → S.embed b = some vb →
      ∀ z ∈ S.V, S.addR va vb z ↔ S.embed (a + b) = some z := by
  intro a b; induction b with
  | zero =>
    intro va vb hva hvb z hzV; obtain rfl := Option.some.inj hvb
    rw [hS.2.2.2.2.2.2.2.1 va (S.embed_mem hS hva) z hzV, Nat.add_zero, hva, Option.some.injEq,
      eq_comm]
  | succ b ih =>
    intro va vb' hva hvb' z hzV; obtain ⟨vb, hvb, hsucc⟩ := (S.embed_succ_iff hS b vb').mp hvb'
    rw [hS.2.2.2.2.2.2.2.2.1 va (S.embed_mem hS hva) vb hsucc.1 vb' hsucc.2.1 z hzV hsucc,
      Nat.add_succ, S.embed_succ_iff hS (a + b) z]
    exact ⟨fun ⟨w, hwV, hadd, hws⟩ ↦ ⟨w, (ih hva hvb w hwV).mp hadd, hws⟩,
      fun ⟨w, hw, hws⟩ ↦ ⟨w, S.embed_mem hS hw, (ih hva hvb w (S.embed_mem hS hw)).mpr hw, hws⟩⟩
private lemma SegStruct.embed_mul_iff {S : SegStruct R} (hS : S.SatisfiesAxioms) :
    ∀ {a b : ℕ} {va vb : R}, S.embed a = some va → S.embed b = some vb →
      ∀ z ∈ S.V, S.mulR va vb z ↔ S.embed (a * b) = some z := by
  intro a b; induction b with
  | zero =>
    intro va vb hva hvb z hzV; obtain rfl := Option.some.inj hvb
    rw [hS.2.2.2.2.2.2.2.2.2.1 va (S.embed_mem hS hva) z hzV, Nat.mul_zero]
    simp [SegStruct.embed, eq_comm]
  | succ b ih =>
    intro va vb' hva hvb' z hzV; obtain ⟨vb, hvb, hsucc⟩ := (S.embed_succ_iff hS b vb').mp hvb'
    rw [hS.2.2.2.2.2.2.2.2.2.2 va (S.embed_mem hS hva) vb hsucc.1 vb' hsucc.2.1 z hzV hsucc]
    refine ⟨fun ⟨w, hwV, hmul, hadd⟩ ↦ ?_, fun hmul ↦ ?_⟩
    · rw [Nat.mul_succ]; exact (S.embed_add_iff hS ((ih hva hvb w hwV).mp hmul) hva z hzV).mp hadd
    · rw [Nat.mul_succ] at hmul
      obtain ⟨w, hw⟩ := S.embed_isSome_of_le hS (Nat.le_add_right (a * b) a) hmul
      exact ⟨w, S.embed_mem hS hw, (ih hva hvb w (S.embed_mem hS hw)).mpr hw,
        (S.embed_add_iff hS hw hva z hzV).mpr hmul⟩

private def ArithExpr.EvalIn (S : SegStruct R) {r : ℕ} (xs : Fin r → R) : ArithExpr r → R → Prop
  | .zero, out => out = S.z₀ | .one, out => S.IsSucc S.z₀ out | .var i, out => out = xs i
  | .add t₁ t₂, out =>
      ∃ y₁ ∈ S.V, ∃ y₂ ∈ S.V, t₁.EvalIn S xs y₁ ∧ t₂.EvalIn S xs y₂ ∧ S.addR y₁ y₂ out
  | .mul t₁ t₂, out =>
      ∃ y₁ ∈ S.V, ∃ y₂ ∈ S.V, t₁.EvalIn S xs y₁ ∧ t₂.EvalIn S xs y₂ ∧ S.mulR y₁ y₂ out
private lemma ArithExpr.evalIn_sound {S : SegStruct R} (hS : S.SatisfiesAxioms) {r : ℕ}
    {n : Fin r → ℕ} {xs : Fin r → R} (hxs : ∀ i, S.embed (n i) = some (xs i)) :
    ∀ (t : ArithExpr r) {out : R}, out ∈ S.V → t.EvalIn S xs out → S.embed (t.eval n) = some out
  | .zero, _, _, h => congrArg some h.symm
  | .one, _, _, h => (S.embed_succ_iff hS 0 _).mpr ⟨S.z₀, rfl, h⟩
  | .var i, _, _, h => h ▸ hxs i
  | .add t₁ t₂, out, houtV, ⟨_, hy₁V, _, hy₂V, h1, h2, hadd⟩ =>
    (S.embed_add_iff hS (evalIn_sound hS hxs t₁ hy₁V h1)
      (evalIn_sound hS hxs t₂ hy₂V h2) out houtV).mp hadd
  | .mul t₁ t₂, out, houtV, ⟨_, hy₁V, _, hy₂V, h1, h2, hmul⟩ =>
    (S.embed_mul_iff hS (evalIn_sound hS hxs t₁ hy₁V h1)
      (evalIn_sound hS hxs t₂ hy₂V h2) out houtV).mp hmul
private lemma ArithExpr.evalIn_complete {S : SegStruct R} (hS : S.SatisfiesAxioms) {r : ℕ}
    {n : Fin r → ℕ} {xs : Fin r → R} (hxs : ∀ i, S.embed (n i) = some (xs i)) {M : ℕ} {uM : R}
    (huM : S.embed M = some uM) :
    ∀ (t : ArithExpr r), t.bound n ≤ M →
      ∃ out ∈ S.V, S.embed (t.eval n) = some out ∧ t.EvalIn S xs out
  | .zero, _ => ⟨S.z₀, hS.1, rfl, rfl⟩
  | .one, hle => by
    obtain ⟨v1, hv1⟩ := S.embed_isSome_of_le hS hle huM
    obtain ⟨z, hz, hsucc⟩ := (S.embed_succ_iff hS 0 v1).mp hv1
    obtain rfl := Option.some.inj hz; exact ⟨v1, S.embed_mem hS hv1, hv1, hsucc⟩
  | .var i, _ => ⟨xs i, S.embed_mem hS (hxs i), hxs i, rfl⟩
  | .add t₁ t₂, hle => by
    obtain ⟨y₁, hy₁V, he1, h1⟩ := evalIn_complete hS hxs huM t₁ (le_trans (le_max_left _ _) hle)
    obtain ⟨y₂, hy₂V, he2, h2⟩ := evalIn_complete hS hxs huM t₂
      (by simp [ArithExpr.bound] at hle; omega)
    obtain ⟨out, hout⟩ := S.embed_isSome_of_le hS (m := t₁.eval n + t₂.eval n)
      (by simp [ArithExpr.bound] at hle; omega) huM
    exact ⟨out, S.embed_mem hS hout, hout, y₁, hy₁V, y₂, hy₂V, h1, h2,
      (S.embed_add_iff hS he1 he2 out (S.embed_mem hS hout)).mpr hout⟩
  | .mul t₁ t₂, hle => by
    obtain ⟨y₁, hy₁V, he1, h1⟩ := evalIn_complete hS hxs huM t₁ (le_trans (le_max_left _ _) hle)
    obtain ⟨y₂, hy₂V, he2, h2⟩ := evalIn_complete hS hxs huM t₂
      (by simp [ArithExpr.bound] at hle; omega)
    obtain ⟨out, hout⟩ := S.embed_isSome_of_le hS (m := t₁.eval n * t₂.eval n)
      (by simp [ArithExpr.bound] at hle; omega) huM
    exact ⟨out, S.embed_mem hS hout, hout, y₁, hy₁V, y₂, hy₂V, h1, h2,
      (S.embed_mul_iff hS he1 he2 out (S.embed_mem hS hout)).mpr hout⟩

private def SegStruct.WitnessPred (S : SegStruct R) {m : ℕ}
    (posT negT : ArithExpr (m + 1)) (xe u : R) : Prop :=
  ∃ w : Fin m → R, (∀ i, w i ∈ S.V ∧ S.le (w i) u) ∧
    ∃ out ∈ S.V, posT.EvalIn S (Fin.cons xe w) out ∧ negT.EvalIn S (Fin.cons xe w) out
private lemma SegStruct.witnessPred_sound {S : SegStruct R} (hS : S.SatisfiesAxioms) {m : ℕ}
    {posT negT : ArithExpr (m + 1)} {e k : ℕ} {xe u : R} (he : S.embed e = some xe)
    (hu : S.embed k = some u) (hw : S.WitnessPred posT negT xe u) :
    ∃ nw : Fin m → ℕ, posT.eval (Fin.cons e nw) = negT.eval (Fin.cons e nw) := by
  obtain ⟨w, hw_le, out, houtV, hpos, hneg⟩ := hw
  have hstd : ∀ i : Fin m, ∃ ni ≤ k, S.embed ni = some (w i) := fun i ↦
    S.initial_segment hS hu (w i) (hw_le i).1 (hw_le i).2
  let nw : Fin m → ℕ := fun i ↦ (hstd i).choose
  have hnw : ∀ i : Fin (m + 1), S.embed ((Fin.cons e nw : Fin (m + 1) → ℕ) i) =
      some ((Fin.cons xe w : Fin (m + 1) → R) i) := fun i ↦
    Fin.cases (by simpa using he) (fun j ↦ by simpa [nw] using (hstd j).choose_spec.2) i
  have h1 := posT.evalIn_sound hS hnw houtV hpos; have h2 := negT.evalIn_sound hS hnw houtV hneg
  exact ⟨nw, le_antisymm ((S.embed_le_iff hS h1 h2).mp (hS.2.1 out houtV))
    ((S.embed_le_iff hS h2 h1).mp (hS.2.1 out houtV))⟩
private def witnessBound {m : ℕ} (posT negT : ArithExpr (m + 1)) (e : ℕ) (nw : Fin m → ℕ) : ℕ :=
  max 1 (max e (max ((Finset.univ : Finset (Fin m)).sup nw)
    (max (posT.bound (Fin.cons e nw)) (negT.bound (Fin.cons e nw)))))
private lemma SegStruct.witnessPred_complete {S : SegStruct R} (hS : S.SatisfiesAxioms) {m : ℕ}
    {posT negT : ArithExpr (m + 1)} {e : ℕ} {nw : Fin m → ℕ}
    (heq : posT.eval (Fin.cons e nw) = negT.eval (Fin.cons e nw))
    {uM : R} (huM : S.embed (witnessBound posT negT e nw) = some uM) :
    ∃ xe, S.embed e = some xe ∧ S.WitnessPred posT negT xe uM := by
  have hMw : ∀ i, nw i ≤ witnessBound posT negT e nw := fun i ↦ by
    have := Finset.le_sup (f := nw) (Finset.mem_univ i); simp only [witnessBound]; omega
  obtain ⟨xe, hxe⟩ := S.embed_isSome_of_le hS (m := e) (by simp only [witnessBound]; omega) huM
  have hwi : ∀ i : Fin m, ∃ wi, S.embed (nw i) = some wi := fun i ↦
    S.embed_isSome_of_le hS (hMw i) huM
  let w : Fin m → R := fun i ↦ (hwi i).choose
  have hcons : ∀ i : Fin (m + 1), S.embed ((Fin.cons e nw : Fin (m + 1) → ℕ) i) =
      some ((Fin.cons xe w : Fin (m + 1) → R) i) := fun i ↦
    Fin.cases (by simpa using hxe) (fun j ↦ by simpa [w] using (hwi j).choose_spec) i
  obtain ⟨out₁, hout₁V, he1, hpos⟩ :=
    posT.evalIn_complete hS hcons huM (by simp only [witnessBound]; omega)
  obtain ⟨out₂, -, he2, hneg⟩ :=
    negT.evalIn_complete hS hcons huM (by simp only [witnessBound]; omega)
  refine ⟨xe, hxe, w, fun i ↦ ⟨S.embed_mem hS (hwi i).choose_spec,
    (S.embed_le_iff hS (hwi i).choose_spec huM).mpr (hMw i)⟩,
    out₁, hout₁V, hpos, (Option.some.inj ((heq ▸ he1).symm.trans he2)) ▸ hneg⟩

end InitialSegment

/-! ### 5. First-Order Ring Formulas, Effective Gödel Coding, and Henson's Criterion -/

section HensonProof

private lemma compatibleRing_toStructure_eq (R : Type*) [Ring R]
    (h₁ h₂ : CompatibleRing R) : h₁.toStructure = h₂.toStructure := by
  apply Language.Structure.ext
  · funext _ f x; cases f
    · exact (h₁.funMap_add x).trans (h₂.funMap_add x).symm
    · exact (h₁.funMap_mul x).trans (h₂.funMap_mul x).symm
    · exact (h₁.funMap_neg x).trans (h₂.funMap_neg x).symm
    · exact (h₁.funMap_zero x).trans (h₂.funMap_zero x).symm
    · exact (h₁.funMap_one x).trans (h₂.funMap_one x).symm
  · funext _ r; exact r.elim

private def substFreeTerm {m n k : ℕ} (σ : Fin m → Fin n) :
    Language.ring.Term (Fin m ⊕ Fin k) → Language.ring.Term (Empty ⊕ Fin (n + k))
  | .var (.inl i) => .var (.inr (Fin.castAdd k (σ i)))
  | .var (.inr j) => .var (.inr (Fin.natAdd n j))
  | .func f ts => .func f (fun i ↦ substFreeTerm σ (ts i))
private def substFree {m n : ℕ} (σ : Fin m → Fin n) :
    ∀ {k : ℕ}, Language.ring.BoundedFormula (Fin m) k → Language.ring.BoundedFormula Empty (n + k)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (substFreeTerm σ t₁) (substFreeTerm σ t₂)
  | _, .rel R _ => R.elim
  | _, .imp ψ₁ ψ₂ => .imp (substFree σ ψ₁) (substFree σ ψ₂)
  | _, .all ψ => .all (substFree σ ψ)
private lemma fin_snoc_append {α : Type*} {n k : ℕ} (xs : Fin n → α) (ys : Fin k → α) (a : α) :
    Fin.snoc (Fin.append xs ys) a = Fin.append xs (Fin.snoc ys a) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last,
      show Fin.last (n.add k) = Fin.natAdd n (Fin.last k) from Fin.ext (by simp [Nat.add_eq]),
      Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) j
    · rw [Fin.append_left,
        show (Fin.castAdd k i₁).castSucc = Fin.castAdd (k + 1) i₁ from Fin.ext rfl, Fin.append_left]
    · rw [Fin.append_right,
        show (Fin.natAdd n i₂).castSucc = Fin.natAdd n i₂.castSucc from Fin.ext (by simp),
        Fin.append_right, Fin.snoc_castSucc]
private lemma realize_substFreeTerm {R : Type*} [Language.ring.Structure R] {m n k : ℕ}
    (σ : Fin m → Fin n) (t : Language.ring.Term (Fin m ⊕ Fin k)) (xs : Fin n → R) (ys : Fin k → R) :
    (substFreeTerm σ t).realize (Sum.elim Empty.elim (Fin.append xs ys)) =
      t.realize (Sum.elim (xs ∘ σ) ys) := by
  induction t with
  | var x => rcases x with i | j <;> simp [substFreeTerm, Fin.append_left, Fin.append_right]
  | func f ts ih => simp only [substFreeTerm, Term.realize_func]; congr 1; funext i; exact ih i
private lemma realize_substFree {R : Type*} [Language.ring.Structure R] {m n k : ℕ}
    (σ : Fin m → Fin n) (ψ : Language.ring.BoundedFormula (Fin m) k)
    (xs : Fin n → R) (ys : Fin k → R) :
    (substFree σ ψ).Realize Empty.elim (Fin.append xs ys) ↔ ψ.Realize (xs ∘ σ) ys := by
  induction ψ with
  | falsum => rfl
  | equal _ _ => simp only [substFree, BoundedFormula.Realize, realize_substFreeTerm]
  | rel R _ => exact R.elim
  | imp _ _ ih₁ ih₂ => simp only [substFree, BoundedFormula.realize_imp, ih₁, ih₂]
  | all _ ih =>
    simp only [substFree, BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ by rw [fin_snoc_append]; exact ih (Fin.snoc ys a)
private lemma realize_substFree_formula {R : Type*} [Language.ring.Structure R] {m n : ℕ}
    (σ : Fin m → Fin n) (ψ : Language.ring.Formula (Fin m)) (xs : Fin n → R) :
    (substFree σ ψ).Realize Empty.elim xs ↔ ψ.Realize (xs ∘ σ) := by
  have h := realize_substFree σ ψ xs Fin.elim0
  rwa [show Fin.append xs Fin.elim0 = xs from funext fun i ↦ Fin.append_left xs Fin.elim0 i] at h

private def substFreeTermCode {m k : ℕ} (n : ℕ) (f : Fin m → ℕ) :
    Language.ring.Term (Fin m ⊕ Fin k) → ℕ
  | .var (.inl i) => varCode (2 * f i + 1)
  | .var (.inr j) => varCode (2 * (n + j.val) + 1)
  | .func (l := l) fn ts => funcCode l (ComputableLanguage.encodeFunc fn)
      (Encodable.encode (List.ofFn fun i ↦ substFreeTermCode n f (ts i)))
private def substFreeCode {m k : ℕ} (n : ℕ) (f : Fin m → ℕ) :
    Language.ring.BoundedFormula (Fin m) k → ℕ
  | .falsum => falsumCode
  | .equal t₁ t₂ => equalCode (substFreeTermCode n f t₁) (substFreeTermCode n f t₂)
  | .rel R _ => R.elim
  | .imp ψ₁ ψ₂ => impCode (substFreeCode n f ψ₁) (substFreeCode n f ψ₂)
  | .all ψ => allCode (substFreeCode n f ψ)
private lemma encode_fin_val {r : ℕ} (j : Fin r) : Encodable.encode j = j.val := rfl
private lemma encodeTerm_substFreeTerm {m n k : ℕ} (σ : Fin m → Fin n)
    (t : Language.ring.Term (Fin m ⊕ Fin k)) :
    encodeTerm (substFreeTerm σ t) = substFreeTermCode n (fun i ↦ (σ i).val) t := by
  induction t with
  | var x =>
    rcases x with i | j <;> simp [substFreeTerm, substFreeTermCode, encodeTerm_var, encode_fin_val]
  | func _ _ ih => simp only [substFreeTerm, substFreeTermCode, encodeTerm_func, ih]
private lemma encodeBoundedFormula_substFree {m n k : ℕ} (σ : Fin m → Fin n)
    (ψ : Language.ring.BoundedFormula (Fin m) k) :
    encodeBoundedFormula (substFree σ ψ) = substFreeCode n (fun i ↦ (σ i).val) ψ := by
  induction ψ with
  | falsum => rfl
  | equal _ _ =>
    simp only [substFree, substFreeCode, encodeBoundedFormula_equal, encodeTerm_substFreeTerm]
  | rel R _ => exact R.elim
  | imp _ _ ih₁ ih₂ => simp only [substFree, substFreeCode, encodeBoundedFormula_imp, ih₁, ih₂]
  | all _ ih => simp only [substFree, substFreeCode, encodeBoundedFormula_all, ih]
private lemma primrec_list_ofFn {α : Type*} [Primcodable α] :
    ∀ {l : ℕ} {h : Fin l → α → ℕ}, (∀ i, Primrec (h i)) →
      Primrec fun a ↦ List.ofFn fun i : Fin l ↦ h i a
  | 0, _, _ => (Primrec.const []).of_eq fun _ ↦ rfl
  | _ + 1, h, hh => (Primrec.list_cons.comp (hh 0)
      (primrec_list_ofFn (h := fun i ↦ h i.succ) fun i ↦ hh i.succ)).of_eq
      fun _ ↦ by simp [List.ofFn_succ]
private lemma primrec_substFreeTermCode {α : Type*} [Primcodable α] {m k : ℕ}
    {gn : α → ℕ} {gf : Fin m → α → ℕ} (hgn : Primrec gn) (hgf : ∀ i, Primrec (gf i))
    (t : Language.ring.Term (Fin m ⊕ Fin k)) :
    Primrec fun a ↦ substFreeTermCode (gn a) (fun i ↦ gf i a) t := by
  induction t with
  | var x =>
    rcases x with i | j
    · exact (primrec_varCode.comp
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (hgf i)))).of_eq fun _ ↦ rfl
    · exact (primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_add.comp hgn (Primrec.const j.val))))).of_eq fun _ ↦ rfl
  | @func l fn _ ih =>
    exact (primrec_funcCode.comp ((Primrec.const (l, ComputableLanguage.encodeFunc fn)).pair
      (Primrec.encode.comp (primrec_list_ofFn ih)))).of_eq fun _ ↦ rfl
private lemma primrec_substFreeCode {α : Type*} [Primcodable α] {m k : ℕ}
    {gn : α → ℕ} {gf : Fin m → α → ℕ} (hgn : Primrec gn) (hgf : ∀ i, Primrec (gf i))
    (ψ : Language.ring.BoundedFormula (Fin m) k) :
    Primrec fun a ↦ substFreeCode (gn a) (fun i ↦ gf i a) ψ := by
  induction ψ with
  | falsum => exact Primrec.const falsumCode
  | equal t₁ t₂ =>
    exact primrec₂_equalCode.comp
      (primrec_substFreeTermCode hgn hgf t₁) (primrec_substFreeTermCode hgn hgf t₂)
  | rel R _ => exact R.elim
  | imp _ _ ih₁ ih₂ => exact primrec₂_impCode.comp ih₁ ih₂
  | all _ ih => exact primrec_allCode.comp ih

private def liftRT {α : Type*} {n : ℕ} (t : Language.ring.Term (α ⊕ Fin n)) :
    Language.ring.Term (α ⊕ Fin (n + 1)) := t.relabel (Sum.map id Fin.castSucc)
private lemma realize_liftRT {R α : Type*} [Ring R] [CompatibleRing R] {n : ℕ}
    (t : Language.ring.Term (α ⊕ Fin n)) (v : α → R) (xs : Fin n → R) (a : R) :
    (liftRT t).realize (Sum.elim v (Fin.snoc xs a)) = t.realize (Sum.elim v xs) := by
  rw [liftRT, Term.realize_relabel]; congr 1; ext i; cases i <;> simp
private def notCoprimeF {α : Type*} {n : ℕ} (u q : Language.ring.Term (α ⊕ Fin n)) :
    Language.ring.BoundedFormula α n :=
  (BoundedFormula.ex (BoundedFormula.ex (Term.bdEqual
    (Term.var (Sum.inr (Fin.last n).castSucc) * liftRT (liftRT u) +
      Term.var (Sum.inr (Fin.last (n + 1))) * liftRT (liftRT q)) 1))).not
private lemma realize_notCoprimeF {R α : Type*} [CommRing R] [CompatibleRing R] {n : ℕ}
    (u q : Language.ring.Term (α ⊕ Fin n)) (v : α → R) (xs : Fin n → R) :
    (notCoprimeF u q).Realize v xs ↔
      ¬ IsCoprime (u.realize (Sum.elim v xs)) (q.realize (Sum.elim v xs)) := by
  simp only [notCoprimeF, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_mul,
    FirstOrder.Ring.realize_one, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last,
    realize_liftRT, IsCoprime]

private def segOfParams {R : Type*} [CommRing R] [CompatibleRing R] {k : ℕ}
    (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) (params : Fin (k + 12) → R) : SegStruct R where
  V := {x : R | φ.Realize (Sum.elim (fun i ↦ params ⟨i.val, by omega⟩) (fun _ ↦ x)) ∧
    ¬ IsCoprime (params ⟨k + 1, by omega⟩ - x) (params ⟨k + 2, by omega⟩)}
  z₀ := params ⟨k, by omega⟩
  le := fun x y ↦ ¬ IsCoprime
    (params ⟨k + 5, by omega⟩ - (x + params ⟨k + 3, by omega⟩ * y)) (params ⟨k + 6, by omega⟩)
  addR := fun x y z ↦ ¬ IsCoprime (params ⟨k + 7, by omega⟩ -
    (x + params ⟨k + 4, by omega⟩ * (y + params ⟨k + 3, by omega⟩ * z))) (params ⟨k + 8, by omega⟩)
  mulR := fun x y z ↦ ¬ IsCoprime (params ⟨k + 9, by omega⟩ -
    (x + params ⟨k + 4, by omega⟩ * (y + params ⟨k + 3, by omega⟩ * z))) (params ⟨k + 10, by omega⟩)
private def paramsOf {R : Type*} {k n : ℕ} (hP : k + 12 ≤ n) (xs : Fin n → R) :
    Fin (k + 12) → R := fun i ↦ xs ⟨i.val, lt_of_lt_of_le i.isLt hP⟩
private lemma paramsOf_snoc {R : Type*} {k n : ℕ} (hP : k + 12 ≤ n) (hP' : k + 12 ≤ n + 1)
    (xs : Fin n → R) (a : R) : paramsOf hP' (Fin.snoc xs a) = paramsOf hP xs :=
  funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ R) a xs ⟨i.val, lt_of_lt_of_le i.isLt hP⟩
private lemma paramsOf_append {R : Type*} {k n m : ℕ} (hP : k + 12 ≤ n) (hPm : k + 12 ≤ n + m)
    (xs : Fin n → R) (ws : Fin m → R) : paramsOf hPm (Fin.append xs ws) = paramsOf hP xs :=
  funext fun i ↦ Fin.append_left xs ws ⟨i.val, lt_of_lt_of_le i.isLt hP⟩
private lemma fin_snoc_castLE {α : Type*} {m n : ℕ} (h : m ≤ n) (h' : m ≤ n + 1)
    (xs : Fin n → α) (a : α) (i : Fin m) :
    Fin.snoc (α := fun _ ↦ α) xs a (Fin.castLE h' i) = xs (Fin.castLE h i) :=
  Fin.snoc_castSucc (α := fun _ ↦ α) a xs (Fin.castLE h i)

private def bV {n : ℕ} (x : Fin n) : Language.ring.Term (Empty ⊕ Fin n) := Term.var (Sum.inr x)
private def eqVar {n : ℕ} (x y : Fin n) : Language.ring.BoundedFormula Empty n :=
  Term.bdEqual (bV x) (bV y)
private def iffF {n : ℕ} (a b : Language.ring.BoundedFormula Empty n) :
    Language.ring.BoundedFormula Empty n := (a.imp b) ⊓ (b.imp a)
private def z0Idx {k n : ℕ} (hP : k + 12 ≤ n) : Fin n := Fin.castLE hP ⟨k, by omega⟩
private def phiFlat {k : ℕ} (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) :
    Language.ring.Formula (Fin (k + 1)) := φ.relabel (Sum.elim Fin.castSucc (fun _ ↦ Fin.last k))
private def memV {k : ℕ} (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) {n : ℕ} (hP : k + 12 ≤ n)
    (x : Fin n) : Language.ring.BoundedFormula Empty n :=
  substFree (Fin.snoc (fun i : Fin k ↦ ⟨i.val, by omega⟩) x) (phiFlat φ) ⊓
    notCoprimeF (bV ⟨k + 1, by omega⟩ + -bV x) (bV ⟨k + 2, by omega⟩)
private def leF (k : ℕ) {n : ℕ} (hP : k + 12 ≤ n) (x y : Fin n) :
    Language.ring.BoundedFormula Empty n :=
  notCoprimeF (bV ⟨k + 5, by omega⟩ + -(bV x + bV ⟨k + 3, by omega⟩ * bV y)) (bV ⟨k + 6, by omega⟩)
private def triF (k aI qI : ℕ) {n : ℕ} (hP : k + 12 ≤ n) (ha : aI < n) (hq : qI < n)
    (x y z : Fin n) : Language.ring.BoundedFormula Empty n :=
  notCoprimeF (bV ⟨aI, ha⟩ + -(bV x + bV ⟨k + 4, by omega⟩ * (bV y + bV ⟨k + 3, by omega⟩ * bV z)))
    (bV ⟨qI, hq⟩)
private def allVF {k : ℕ} (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) {n : ℕ} (hP : k + 12 ≤ n)
    (body : Language.ring.BoundedFormula Empty (n + 1)) : Language.ring.BoundedFormula Empty n :=
  BoundedFormula.all ((memV φ (Nat.le_succ_of_le hP) (Fin.last n)).imp body)
private def exVF {k : ℕ} (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) {n : ℕ} (hP : k + 12 ≤ n)
    (body : Language.ring.BoundedFormula Empty (n + 1)) : Language.ring.BoundedFormula Empty n :=
  BoundedFormula.ex (memV φ (Nat.le_succ_of_le hP) (Fin.last n) ⊓ body)
private def isSuccF {k : ℕ} (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) {n : ℕ} (hP : k + 12 ≤ n)
    (x y : Fin n) : Language.ring.BoundedFormula Empty n :=
  memV φ hP x ⊓ memV φ hP y ⊓ leF k hP x y ⊓ (eqVar x y).not ⊓
    allVF φ hP ((leF k (Nat.le_succ_of_le hP) x.castSucc (Fin.last n) ⊓
      (eqVar x.castSucc (Fin.last n)).not).imp
      (leF k (Nat.le_succ_of_le hP) y.castSucc (Fin.last n)))

section RealizeBuildingBlocks
variable {R : Type*} [CommRing R] [CompatibleRing R] {k : ℕ}
  (φ : Language.ring.Formula (Fin k ⊕ Fin 1))
private lemma realize_memV {n : ℕ} (hP : k + 12 ≤ n) (x : Fin n) (xs : Fin n → R) :
    (memV φ hP x).Realize Empty.elim xs ↔ xs x ∈ (segOfParams φ (paramsOf hP xs)).V := by
  rw [memV, BoundedFormula.realize_inf, realize_substFree_formula, phiFlat,
    Formula.realize_relabel, realize_notCoprimeF]
  have h1 : (xs ∘ Fin.snoc (fun i : Fin k ↦ (⟨i.val, by omega⟩ : Fin n)) x) ∘
      Sum.elim Fin.castSucc (fun _ : Fin 1 ↦ Fin.last k) =
      Sum.elim (fun i : Fin k ↦ paramsOf hP xs ⟨i.val, by omega⟩) (fun _ ↦ xs x) := by
    ext j; rcases j with i | i <;> simp [paramsOf]
  rw [h1]; simp only [bV, FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_neg,
    Term.realize_var, Sum.elim_inr, ← sub_eq_add_neg, segOfParams, paramsOf, Set.mem_ofPred_eq]
private lemma realize_leF {n : ℕ} (hP : k + 12 ≤ n) (x y : Fin n) (xs : Fin n → R) :
    (leF k hP x y).Realize Empty.elim xs ↔ (segOfParams φ (paramsOf hP xs)).le (xs x) (xs y) := by
  simp only [leF, realize_notCoprimeF, bV, FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_neg,
    FirstOrder.Ring.realize_mul, Term.realize_var, Sum.elim_inr, ← sub_eq_add_neg, segOfParams,
    paramsOf]
private lemma realize_addF {n : ℕ} (hP : k + 12 ≤ n) (x y z : Fin n) (xs : Fin n → R) :
    (triF k (k + 7) (k + 8) hP (by omega) (by omega) x y z).Realize Empty.elim xs ↔
      (segOfParams φ (paramsOf hP xs)).addR (xs x) (xs y) (xs z) := by
  simp only [triF, realize_notCoprimeF, bV, FirstOrder.Ring.realize_add,
    FirstOrder.Ring.realize_neg, FirstOrder.Ring.realize_mul, Term.realize_var, Sum.elim_inr,
    ← sub_eq_add_neg, segOfParams, paramsOf]
private lemma realize_mulF {n : ℕ} (hP : k + 12 ≤ n) (x y z : Fin n) (xs : Fin n → R) :
    (triF k (k + 9) (k + 10) hP (by omega) (by omega) x y z).Realize Empty.elim xs ↔
      (segOfParams φ (paramsOf hP xs)).mulR (xs x) (xs y) (xs z) := by
  simp only [triF, realize_notCoprimeF, bV, FirstOrder.Ring.realize_add,
    FirstOrder.Ring.realize_neg, FirstOrder.Ring.realize_mul, Term.realize_var, Sum.elim_inr,
    ← sub_eq_add_neg, segOfParams, paramsOf]
private lemma realize_eqVar {n : ℕ} (x y : Fin n) (xs : Fin n → R) :
    (eqVar x y).Realize Empty.elim xs ↔ xs x = xs y := by simp [eqVar, bV]
private lemma realize_iffF {n : ℕ} (a b : Language.ring.BoundedFormula Empty n) (xs : Fin n → R) :
    (iffF a b).Realize Empty.elim xs ↔ (a.Realize Empty.elim xs ↔ b.Realize Empty.elim xs) := by
  simp [iffF, iff_iff_implies_and_implies]
private lemma realize_allVF {n : ℕ} (hP : k + 12 ≤ n)
    (body : Language.ring.BoundedFormula Empty (n + 1)) (xs : Fin n → R) :
    (allVF φ hP body).Realize Empty.elim xs ↔
      ∀ a ∈ (segOfParams φ (paramsOf hP xs)).V, body.Realize Empty.elim (Fin.snoc xs a) := by
  simp only [allVF, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_memV,
    Fin.snoc_last, paramsOf_snoc hP]
private lemma realize_exVF {n : ℕ} (hP : k + 12 ≤ n)
    (body : Language.ring.BoundedFormula Empty (n + 1)) (xs : Fin n → R) :
    (exVF φ hP body).Realize Empty.elim xs ↔
      ∃ a ∈ (segOfParams φ (paramsOf hP xs)).V, body.Realize Empty.elim (Fin.snoc xs a) := by
  simp only [exVF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memV,
    Fin.snoc_last, paramsOf_snoc hP]
private lemma realize_isSuccF {n : ℕ} (hP : k + 12 ≤ n) (x y : Fin n) (xs : Fin n → R) :
    (isSuccF φ hP x y).Realize Empty.elim xs ↔
      (segOfParams φ (paramsOf hP xs)).IsSucc (xs x) (xs y) := by
  simp only [isSuccF, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_imp, realize_memV, realize_leF φ, realize_eqVar, realize_allVF,
    Fin.snoc_castSucc, Fin.snoc_last, paramsOf_snoc hP, SegStruct.IsSucc, and_assoc, and_imp]
end RealizeBuildingBlocks

private def segmentAxiomsF {k : ℕ} (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) :
    Language.ring.BoundedFormula Empty (k + 12) :=
  let h0 : k + 12 ≤ k + 12 := le_rfl
  let h1 : k + 12 ≤ k + 13 := by omega
  let h2 : k + 12 ≤ k + 14 := by omega
  let h3 : k + 12 ≤ k + 15 := by omega
  let h4 : k + 12 ≤ k + 16 := by omega
  let h5 : k + 12 ≤ k + 17 := by omega
  let aF {n} (h : k + 12 ≤ n) := triF k (k + 7) (k + 8) h (by omega) (by omega)
  let mF {n} (h : k + 12 ≤ n) := triF k (k + 9) (k + 10) h (by omega) (by omega)
  let x1 : Fin (k + 13) := Fin.last (k + 12)
  let x2 := x1.castSucc; let y2 := Fin.last (k + 13)
  let x3 := x2.castSucc; let y3 := y2.castSucc; let z3 := Fin.last (k + 14)
  let x4 := x3.castSucc; let y4 := y3.castSucc; let y4' := z3.castSucc; let z4 := Fin.last (k + 15)
  let x5 := x4.castSucc; let y5 := y4.castSucc; let z5 := z4.castSucc; let w5 := Fin.last (k + 16)
  (memV φ h0 (z0Idx h0) ⊓ allVF φ h0 (leF k h1 x1 x1) ⊓
    allVF φ h0 (allVF φ h1 ((leF k h2 x2 y2 ⊓ leF k h2 y2 x2).imp (eqVar x2 y2))) ⊓
    allVF φ h0 (allVF φ h1 (allVF φ h2 ((leF k h3 x3 y3 ⊓ leF k h3 y3 z3).imp (leF k h3 x3 z3)))) ⊓
    allVF φ h0 (allVF φ h1 (leF k h2 x2 y2 ⊔ leF k h2 y2 x2)) ⊓
    allVF φ h0 (leF k h1 (z0Idx h1) x1) ⊓
    allVF φ h0 (allVF φ h1 (leF k h2 y2 x2) ⊔ exVF φ h1 (isSuccF φ h2 x2 y2)) ⊓
    allVF φ h0 (allVF φ h1 (iffF (aF h2 x2 (z0Idx h2) y2) (eqVar y2 x2))) ⊓
    allVF φ h0 (allVF φ h1 (allVF φ h2 (allVF φ h3 ((isSuccF φ h4 y4 y4').imp
      (iffF (aF h4 x4 y4' z4) (exVF φ h4 (aF h5 x5 y5 w5 ⊓ isSuccF φ h5 w5 z5))))))) ⊓
    allVF φ h0 (allVF φ h1 (iffF (mF h2 x2 (z0Idx h2) y2) (eqVar y2 (z0Idx h2)))) ⊓
    allVF φ h0 (allVF φ h1 (allVF φ h2 (allVF φ h3 ((isSuccF φ h4 y4 y4').imp
      (iffF (mF h4 x4 y4' z4) (exVF φ h4 (mF h5 x5 y5 w5 ⊓ aF h5 w5 x5 z5)))))))) ⊓
  isSuccF φ h0 (z0Idx h0) ⟨k + 11, by omega⟩
private lemma realize_segmentAxiomsF {R : Type*} [CommRing R] [CompatibleRing R] {k : ℕ}
    (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) (params : Fin (k + 12) → R) :
    (segmentAxiomsF φ).Realize Empty.elim params ↔
      (segOfParams φ params).SatisfiesAxioms ∧
        (segOfParams φ params).IsSucc (segOfParams φ params).z₀ (params ⟨k + 11, by omega⟩) := by
  have hpo : paramsOf (k := k) (n := k + 12) le_rfl params = params := by ext i; rfl
  simp only [segmentAxiomsF, z0Idx, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_imp, realize_memV, realize_leF φ, realize_addF φ, realize_mulF φ,
    realize_isSuccF, realize_eqVar, realize_iffF, realize_allVF, realize_exVF,
    Fin.snoc_last, Fin.snoc_castSucc, fin_snoc_castLE (by omega : k + 12 ≤ k + 13),
    fin_snoc_castLE (le_rfl : k + 12 ≤ k + 12), Fin.castLE_rfl,
    paramsOf_snoc (le_rfl : k + 12 ≤ k + 12), paramsOf_snoc (by omega : k + 12 ≤ k + 13),
    paramsOf_snoc (by omega : k + 12 ≤ k + 14), paramsOf_snoc (by omega : k + 12 ≤ k + 15),
    paramsOf_snoc (by omega : k + 12 ≤ k + 16), hpo, SegStruct.SatisfiesAxioms, and_assoc, and_imp]
  rfl

private def exMany : ∀ (m : ℕ) {n : ℕ},
    Language.ring.BoundedFormula Empty (n + m) → Language.ring.BoundedFormula Empty n
  | 0, _, ψ => ψ | m + 1, _, ψ => exMany m ψ.ex
private lemma realize_exMany {R : Type*} [Language.ring.Structure R] :
    ∀ (m : ℕ) {n : ℕ} (ψ : Language.ring.BoundedFormula Empty (n + m)) (xs : Fin n → R),
      (exMany m ψ).Realize Empty.elim xs ↔ ∃ ws : Fin m → R, ψ.Realize Empty.elim (Fin.append xs ws)
  | 0, _, _, xs => by
    have happ : ∀ ws : Fin 0 → R, Fin.append xs ws = xs := fun ws ↦
      funext fun i ↦ Fin.append_left xs ws i
    simp [exMany, happ]
  | m + 1, _, ψ, xs => by
    rw [exMany, realize_exMany m ψ.ex xs]
    refine ⟨fun ⟨ws, h⟩ ↦ ?_, fun ⟨ws, h⟩ ↦ ⟨Fin.init ws, ?_⟩⟩
    · obtain ⟨a, ha⟩ := BoundedFormula.realize_ex.mp h
      rw [fin_snoc_append] at ha; exact ⟨Fin.snoc ws a, ha⟩
    · rw [BoundedFormula.realize_ex]
      exact ⟨ws (Fin.last m), by rwa [fin_snoc_append, Fin.snoc_init_self]⟩
private lemma encodeBoundedFormula_exMany :
    ∀ (m : ℕ) {n : ℕ} (ψ : Language.ring.BoundedFormula Empty (n + m)),
      encodeBoundedFormula (exMany m ψ) = exCode^[m] (encodeBoundedFormula ψ)
  | 0, _, _ => rfl
  | m + 1, _, ψ => by
    rw [exMany, encodeBoundedFormula_exMany m ψ.ex, encodeBoundedFormula_ex,
      Function.iterate_succ_apply]

private def evalExprF {k : ℕ} (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) {r : ℕ} :
    (t : ArithExpr r) → {n : ℕ} → (hP : k + 12 ≤ n) →
    (xsIdx : Fin r → Fin n) → (outIdx : Fin n) → Language.ring.BoundedFormula Empty n
  | .zero, _, hP, _, outIdx => eqVar outIdx (z0Idx hP)
  | .one, _, hP, _, outIdx => isSuccF φ hP (z0Idx hP) outIdx
  | .var i, _, _, xsIdx, outIdx => eqVar outIdx (xsIdx i)
  | .add t₁ t₂, n, hP, xsIdx, outIdx => exVF φ hP (exVF φ (by omega) (
      evalExprF φ t₁ (by omega) (fun i ↦ (xsIdx i).castSucc.castSucc) (Fin.last n).castSucc ⊓
      evalExprF φ t₂ (by omega) (fun i ↦ (xsIdx i).castSucc.castSucc) (Fin.last (n + 1)) ⊓
      triF k (k + 7) (k + 8) (by omega) (by omega) (by omega)
        (Fin.last n).castSucc (Fin.last (n + 1)) outIdx.castSucc.castSucc))
  | .mul t₁ t₂, n, hP, xsIdx, outIdx => exVF φ hP (exVF φ (by omega) (
      evalExprF φ t₁ (by omega) (fun i ↦ (xsIdx i).castSucc.castSucc) (Fin.last n).castSucc ⊓
      evalExprF φ t₂ (by omega) (fun i ↦ (xsIdx i).castSucc.castSucc) (Fin.last (n + 1)) ⊓
      triF k (k + 9) (k + 10) (by omega) (by omega) (by omega)
        (Fin.last n).castSucc (Fin.last (n + 1)) outIdx.castSucc.castSucc))
private lemma realize_evalExprF {R : Type*} [CommRing R] [CompatibleRing R] {k r : ℕ}
    (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) :
    ∀ (t : ArithExpr r) {n : ℕ} (hP : k + 12 ≤ n)
      (xsIdx : Fin r → Fin n) (outIdx : Fin n) (xs : Fin n → R),
      (evalExprF φ t hP xsIdx outIdx).Realize Empty.elim xs ↔
        t.EvalIn (segOfParams φ (paramsOf hP xs)) (fun i ↦ xs (xsIdx i)) (xs outIdx)
  | .zero, _, _, _, _, _ => by
    simp [evalExprF, z0Idx, realize_eqVar, ArithExpr.EvalIn, segOfParams, paramsOf]
  | .one, _, _, _, _, _ => by
    simp [evalExprF, z0Idx, realize_isSuccF, ArithExpr.EvalIn, segOfParams, paramsOf]
  | .var _, _, _, _, _, _ => by simp [evalExprF, realize_eqVar, ArithExpr.EvalIn]
  | .add t₁ t₂, _, hP, _, _, _ => by
    simp only [evalExprF, realize_exVF, BoundedFormula.realize_inf, realize_evalExprF φ t₁,
      realize_evalExprF φ t₂, realize_addF φ, Fin.snoc_castSucc, Fin.snoc_last,
      paramsOf_snoc (Nat.le_succ_of_le hP), paramsOf_snoc hP, ArithExpr.EvalIn, and_assoc]
  | .mul t₁ t₂, _, hP, _, _, _ => by
    simp only [evalExprF, realize_exVF, BoundedFormula.realize_inf, realize_evalExprF φ t₁,
      realize_evalExprF φ t₂, realize_mulF φ, Fin.snoc_castSucc, Fin.snoc_last,
      paramsOf_snoc (Nat.le_succ_of_le hP), paramsOf_snoc hP, ArithExpr.EvalIn, and_assoc]

private def witnessF {k m : ℕ} (φ : Language.ring.Formula (Fin k ⊕ Fin 1))
    (posT negT : ArithExpr (m + 1)) {n : ℕ} (hP : k + 12 ≤ n) (xeIdx uIdx : Fin n) :
    Language.ring.BoundedFormula Empty n :=
  let hPm : k + 12 ≤ n + m := le_trans hP (Nat.le_add_right n m)
  let varsIdx : Fin (m + 1) → Fin (n + m + 1) :=
    Fin.cons (Fin.castAdd m xeIdx).castSucc (fun i ↦ (Fin.natAdd n i).castSucc)
  exMany m (((List.finRange m).map fun i ↦
      memV φ hPm (Fin.natAdd n i) ⊓ leF k hPm (Fin.natAdd n i) (Fin.castAdd m uIdx)).foldr
    (· ⊓ ·) ⊤ ⊓ exVF φ hPm (evalExprF φ posT (Nat.le_succ_of_le hPm) varsIdx (Fin.last (n + m)) ⊓
      evalExprF φ negT (Nat.le_succ_of_le hPm) varsIdx (Fin.last (n + m))))
private lemma realize_witnessF {R : Type*} [CommRing R] [CompatibleRing R] {k m n : ℕ}
    (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) (posT negT : ArithExpr (m + 1))
    (hP : k + 12 ≤ n) (xeIdx uIdx : Fin n) (xs : Fin n → R) :
    (witnessF φ posT negT hP xeIdx uIdx).Realize Empty.elim xs ↔
      (segOfParams φ (paramsOf hP xs)).WitnessPred posT negT (xs xeIdx) (xs uIdx) := by
  rw [witnessF, realize_exMany]; refine exists_congr fun ws ↦ ?_
  have hPm : k + 12 ≤ n + m := le_trans hP (Nat.le_add_right n m)
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_foldr_inf, List.mem_map,
    List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff, realize_memV,
    realize_leF φ, realize_exVF, realize_evalExprF φ, Fin.append_left, Fin.append_right,
    Fin.snoc_last, paramsOf_snoc hPm, paramsOf_append hP hPm]
  refine and_congr Iff.rfl (exists_congr fun out ↦ and_congr Iff.rfl ?_)
  have hcons : ∀ i : Fin (m + 1), (Fin.snoc (Fin.append xs ws) out : Fin (n + m + 1) → R)
        ((Fin.cons (Fin.castAdd m xeIdx).castSucc
          (fun j ↦ (Fin.natAdd n j).castSucc) : Fin (m + 1) → Fin (n + m + 1)) i) =
      (Fin.cons (xs xeIdx) ws : Fin (m + 1) → R) i := fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero, Fin.snoc_castSucc, Fin.append_left]
    · simp only [Fin.cons_succ, Fin.snoc_castSucc, Fin.append_right]
  rw [funext hcons]

private def stepClosed {k : ℕ} (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) :
    Language.ring.Formula (Fin (k + 14)) :=
  let v (j : ℕ) (hj : j < k + 14) : Language.ring.Term (Fin (k + 14) ⊕ Fin 0) :=
    Term.var (Sum.inl ⟨j, hj⟩)
  (φ.relabel (Sum.elim (fun i : Fin k ↦ ⟨i.val, by omega⟩) (fun _ : Fin 1 ↦ ⟨k + 12, by omega⟩))) ⊓
  notCoprimeF (v (k + 1) (by omega) + -v (k + 12) (by omega)) (v (k + 2) (by omega)) ⊓
  (φ.relabel (Sum.elim (fun i : Fin k ↦ ⟨i.val, by omega⟩) (fun _ : Fin 1 ↦ ⟨k + 13, by omega⟩))) ⊓
  notCoprimeF (v (k + 1) (by omega) + -v (k + 13) (by omega)) (v (k + 2) (by omega)) ⊓
  notCoprimeF (v (k + 7) (by omega) + -(v (k + 12) (by omega) + v (k + 4) (by omega) *
    (v (k + 11) (by omega) + v (k + 3) (by omega) * v (k + 13) (by omega)))) (v (k + 8) (by omega))
private def stepIdx (k e : ℕ) (i : Fin e) : Fin (k + 14) → Fin ((k + 13) + (e + 1)) :=
  fun j ↦ if h : j.val < k + 12 then ⟨j.val, by omega⟩
    else if j.val = k + 12 then Fin.natAdd (k + 13) i.castSucc else Fin.natAdd (k + 13) i.succ
private lemma realize_stepClosed {R : Type*} [CommRing R] [CompatibleRing R] {k e : ℕ}
    (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) (i : Fin e)
    (xs : Fin (k + 13) → R) (ys : Fin (e + 1) → R) :
    (substFree (stepIdx k e i) (stepClosed φ)).Realize Empty.elim
      (Fin.append xs ys : Fin ((k + 13) + (e + 1)) → R) ↔
      let S := segOfParams φ (paramsOf (Nat.le_succ (k + 12)) xs)
      ys i.castSucc ∈ S.V ∧ ys i.succ ∈ S.V ∧
        S.addR (ys i.castSucc) (xs ⟨k + 11, by omega⟩) (ys i.succ) := by
  rw [realize_substFree_formula]
  have hf : ∀ (j : Fin (k + 12)), Fin.append xs ys (stepIdx k e i ⟨j.val, by omega⟩) =
      paramsOf (Nat.le_succ (k + 12)) xs j := fun j ↦ by
    rw [show stepIdx k e i ⟨j.val, by omega⟩ =
        Fin.castAdd (e + 1) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ from
      Fin.ext (by simp [stepIdx, j.isLt]), Fin.append_left]; rfl
  have hx : Fin.append xs ys (stepIdx k e i ⟨k + 12, by omega⟩) = ys i.castSucc := by
    simp [stepIdx, Fin.append_right]
  have hy : Fin.append xs ys (stepIdx k e i ⟨k + 13, by omega⟩) = ys i.succ := by
    simp [stepIdx, Fin.append_right]
  have hrel : ∀ (q : Fin (k + 14)) (v : R), Fin.append xs ys (stepIdx k e i q) = v →
      (BoundedFormula.Realize (M := R)
        (Formula.relabel (Sum.elim (fun r : Fin k ↦ ⟨r.val, by omega⟩) (fun _ : Fin 1 ↦ q)) φ)
        (Fin.append xs ys ∘ stepIdx k e i) default ↔
      φ.Realize (Sum.elim (fun r : Fin k ↦ paramsOf (Nat.le_succ (k + 12)) xs ⟨r.val, by omega⟩)
        (fun _ ↦ v))) := fun q v hqv ↦ by
    rw [show BoundedFormula.Realize (M := R) (Formula.relabel _ φ) _ default ↔ _ from
      Formula.realize_relabel]
    refine iff_of_eq (congrArg φ.Realize ?_); ext r; rcases r with r | r
    · exact hf ⟨r.val, by omega⟩
    · exact hqv
  simp only [stepClosed, Formula.Realize, BoundedFormula.realize_inf, realize_notCoprimeF,
    FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_neg, FirstOrder.Ring.realize_mul,
    Term.realize_var, Sum.elim_inl, Function.comp_apply, ← sub_eq_add_neg,
    hrel ⟨k + 12, by omega⟩ _ hx, hrel ⟨k + 13, by omega⟩ _ hy, hx, hy,
    hf ⟨k + 1, by omega⟩, hf ⟨k + 2, by omega⟩, hf ⟨k + 3, by omega⟩, hf ⟨k + 4, by omega⟩,
    hf ⟨k + 7, by omega⟩, hf ⟨k + 8, by omega⟩, hf ⟨k + 11, by omega⟩,
    segOfParams, paramsOf, Set.mem_ofPred_eq, and_assoc]

private def isNatFlat {k : ℕ} (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) (e : ℕ) :
    Language.ring.BoundedFormula Empty (k + 13) :=
  exMany (e + 1)
    (eqVar (Fin.natAdd (k + 13) ⟨0, Nat.succ_pos e⟩) (Fin.castAdd (e + 1) ⟨k, by omega⟩) ⊓
      eqVar (Fin.natAdd (k + 13) (Fin.last e)) (Fin.castAdd (e + 1) (Fin.last (k + 12))) ⊓
      ((List.finRange e).map fun i : Fin e ↦ substFree (stepIdx k e i) (stepClosed φ)).foldr
        (· ⊓ ·) ⊤)
private lemma realize_isNatFlat {R : Type*} [CommRing R] [CompatibleRing R] {k : ℕ}
    (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) (e : ℕ) (xs : Fin (k + 13) → R)
    (hS : (segOfParams φ (paramsOf (Nat.le_succ (k + 12)) xs)).SatisfiesAxioms)
    (hs1 : (segOfParams φ (paramsOf (Nat.le_succ (k + 12)) xs)).IsSucc
      (segOfParams φ (paramsOf (Nat.le_succ (k + 12)) xs)).z₀ (xs ⟨k + 11, by omega⟩)) :
    (isNatFlat φ e).Realize Empty.elim xs ↔
      (segOfParams φ (paramsOf (Nat.le_succ (k + 12)) xs)).embed e =
        some (xs (Fin.last (k + 12))) := by
  set S := segOfParams φ (paramsOf (Nat.le_succ (k + 12)) xs)
  rw [isNatFlat, realize_exMany]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_foldr_inf, List.mem_map,
    List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    realize_eqVar, realize_stepClosed, Fin.append_left, Fin.append_right]
  refine ⟨fun ⟨ys, ⟨h0, he⟩, hstep⟩ ↦ ?_, fun he ↦ ?_⟩
  · have hind : ∀ j : ℕ, (hj : j ≤ e) → S.embed j = some (ys ⟨j, Nat.lt_succ_of_le hj⟩) := by
      intro j; induction j with
      | zero => intro _; exact congrArg some h0.symm
      | succ j ih =>
        intro hj; obtain ⟨hxV, hyV, hadd⟩ := hstep ⟨j, Nat.lt_of_succ_le hj⟩
        exact (S.embed_succ_iff hS j _).mpr ⟨ys ⟨j, by omega⟩, ih (Nat.le_of_succ_le hj),
          (S.add_s1_iff_isSucc hS hs1 hxV hyV).mp hadd⟩
    exact (hind e le_rfl).trans (congrArg some he)
  · have hex : ∀ j : Fin (e + 1), ∃ y, S.embed j.val = some y := fun j ↦
      S.embed_isSome_of_le hS (Nat.lt_succ_iff.mp j.isLt) he
    let ys : Fin (e + 1) → R := fun j ↦ (hex j).choose
    have hys : ∀ j : Fin (e + 1), S.embed j.val = some (ys j) := fun j ↦ (hex j).choose_spec
    refine ⟨ys, ⟨Option.some.inj (hys ⟨0, Nat.succ_pos e⟩).symm,
      Option.some.inj ((hys (Fin.last e)).symm.trans he)⟩, fun i ↦ ?_⟩
    obtain ⟨x, hx, hsucc⟩ := (S.embed_succ_iff hS i.val (ys i.succ)).mp (hys i.succ)
    have hsucc' : S.IsSucc (ys i.castSucc) (ys i.succ) :=
      (Option.some.inj (hx.symm.trans (hys i.castSucc))) ▸ hsucc
    exact ⟨hsucc'.1, hsucc'.2.1, (S.add_s1_iff_isSucc hS hs1 hsucc'.1 hsucc'.2.1).mpr hsucc'⟩

private lemma encodeBoundedFormula_foldr_inf {n : ℕ}
    (l : List (Language.ring.BoundedFormula Empty n)) :
    encodeBoundedFormula (l.foldr (· ⊓ ·) ⊤) =
      (l.map encodeBoundedFormula).foldr andCode topCode := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, List.map_cons, encodeBoundedFormula_inf, ih]
private lemma encodeBoundedFormula_exs {n : ℕ} (ψ : Language.ring.BoundedFormula Empty n) :
    encodeBoundedFormula ψ.exs = exCode^[n] (encodeBoundedFormula ψ) := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    rw [BoundedFormula.exs, ih ψ.ex, encodeBoundedFormula_ex, Function.iterate_succ_apply]
private lemma primrec_encode_isNatFlat {k : ℕ} (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) :
    Primrec fun e : ℕ ↦ encodeBoundedFormula (isNatFlat φ e) := by
  let n0 := k + 13
  let eqC (x y : ℕ) : ℕ := equalCode (varCode (2 * x + 1)) (varCode (2 * y + 1))
  let stepC (e i : ℕ) : ℕ := substFreeCode (n0 + (e + 1))
    (fun j : Fin (k + 14) ↦
      if j.val < k + 12 then j.val else if j.val =
          k + 12 then n0 + i else n0 + (i + 1)) (stepClosed φ)
  have hcode_flat : ∀ e : ℕ, encodeBoundedFormula (isNatFlat φ e) =
      exCode^[e + 1] (andCode (andCode (eqC n0 k) (eqC (n0 + e) (k + 12)))
        (((List.range e).map (stepC e)).foldr andCode topCode)) := fun e ↦ by
    rw [isNatFlat, encodeBoundedFormula_exMany]; congr 1
    simp only [encodeBoundedFormula_inf, encodeBoundedFormula_foldr_inf, eqVar, bV,
      encodeBoundedFormula_bdEqual, encodeTerm_var, eqC]
    have henc : ∀ {m : ℕ} (j : Fin m),
        Encodable.encode (Sum.inr j : Empty ⊕ Fin m) = 2 * j.val + 1 := fun j ↦ by
      change Nat.bit true j.val = 2 * j.val + 1; simp [Nat.bit]
    have hfr : (List.finRange e).map Fin.val = List.range e :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    have hlist : ((List.finRange e).map fun i ↦
        substFree (stepIdx k e i) (stepClosed φ)).map encodeBoundedFormula =
        (List.range e).map (stepC e) := by
      rw [List.map_map, ← hfr, List.map_map]; refine List.map_congr_left fun i _ ↦ ?_
      simp only [Function.comp_apply, encodeBoundedFormula_substFree, stepC]
      congr 1; funext j; dsimp [stepIdx]; split_ifs <;> simp [n0]
    rw [hlist]; simp only [henc, Fin.val_natAdd, Fin.val_castAdd, Fin.val_last, Nat.add_zero, n0]
  have hp_vC : Primrec fun x : ℕ ↦ varCode (2 * x + 1) :=
    primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
  have hp_step : Primrec₂ stepC :=
    (primrec_substFreeCode (α := ℕ × ℕ) (gn := fun p ↦ n0 + (p.1 + 1))
      (gf := fun j p ↦
        if j.val < k + 12 then j.val else if j.val = k + 12 then n0 + p.2 else n0 + (p.2 + 1))
      (Primrec.nat_add.comp (Primrec.const n0) (Primrec.succ.comp Primrec.fst))
      (fun j ↦ by
        by_cases h1 : j.val < k + 12
        · simp [h1, Primrec.const]
        · by_cases h2 : j.val = k + 12
          · simp [h2, Primrec.nat_add.comp (Primrec.const n0) Primrec.snd]
          · simp [h1, h2, Primrec.nat_add.comp (Primrec.const n0) (Primrec.succ.comp Primrec.snd)])
      (stepClosed φ)).to₂
  have hp_body := primrec₂_andCode.comp
    (primrec₂_andCode.comp (Primrec.const (eqC n0 k))
      (primrec₂_equalCode.comp (hp_vC.comp (Primrec.nat_add.comp (Primrec.const n0) Primrec.id))
        (Primrec.const (varCode (2 * (k + 12) + 1)))))
    (Primrec.list_foldr (Primrec.list_map Primrec.list_range hp_step) (Primrec.const topCode)
      (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)
  exact (Primrec.nat_iterate Primrec.succ hp_body (primrec_exCode.comp Primrec.snd).to₂).of_eq
    fun e ↦ (hcode_flat e).symm

private def hensonTail {k mA mB : ℕ} (φ : Language.ring.Formula (Fin k ⊕ Fin 1))
    (posA negA : ArithExpr (mA + 1)) (posB negB : ArithExpr (mB + 1)) :
    Language.ring.BoundedFormula Empty (k + 13) :=
  let h2 : k + 12 ≤ k + 14 := by omega
  let h3 : k + 12 ≤ k + 15 := by omega
  let xe2 : Fin (k + 14) := (Fin.last (k + 12)).castSucc; let u2 : Fin (k + 14) := Fin.last (k + 13)
  exVF φ (by omega) (witnessF φ posA negA h2 xe2 u2 ⊓
    allVF φ h2 ((leF k h3 (Fin.last (k + 14)) u2.castSucc).imp
      (witnessF φ posB negB h3 xe2.castSucc (Fin.last (k + 14))).not))
private def hensonSent {k mA mB : ℕ} (φ : Language.ring.Formula (Fin k ⊕ Fin 1))
    (posA negA : ArithExpr (mA + 1)) (posB negB : ArithExpr (mB + 1)) (e : ℕ) :
    Language.ring.Sentence :=
  BoundedFormula.exs (n := k + 12) (
    segmentAxiomsF φ ⊓ exVF φ le_rfl (isNatFlat φ e ⊓ hensonTail φ posA negA posB negB))
private lemma realize_hensonSent {R : Type*} [CommRing R] [CompatibleRing R] {k mA mB : ℕ}
    (φ : Language.ring.Formula (Fin k ⊕ Fin 1))
    (posA negA : ArithExpr (mA + 1)) (posB negB : ArithExpr (mB + 1)) (e : ℕ) :
    (R ⊨ hensonSent φ posA negA posB negB e) ↔
      ∃ params : Fin (k + 12) → R, let S := segOfParams φ params
        (S.SatisfiesAxioms ∧ S.IsSucc S.z₀ (params ⟨k + 11, by omega⟩)) ∧
        ∃ xe ∈ S.V, S.embed e = some xe ∧ ∃ u ∈ S.V, S.WitnessPred posA negA xe u ∧
          ∀ v ∈ S.V, S.le v u → ¬ S.WitnessPred posB negB xe v := by
  rw [Sentence.Realize, Subsingleton.elim (default : Empty → R) Empty.elim,
    hensonSent, BoundedFormula.realize_exs]; refine exists_congr fun params ↦ ?_
  have hpo : paramsOf (k := k) (n := k + 12) le_rfl params = params := by ext i; rfl
  rw [BoundedFormula.realize_inf, realize_segmentAxiomsF]
  refine and_congr_right fun ⟨hS, hs1⟩ ↦ ?_
  simp only [realize_exVF, BoundedFormula.realize_inf, hpo]
  refine exists_congr fun xe ↦ and_congr_right fun _ ↦ ?_
  have hS1 :
      (segOfParams φ (paramsOf (Nat.le_succ (k + 12)) (Fin.snoc params xe))).SatisfiesAxioms := by
    rwa [paramsOf_snoc (le_rfl : k + 12 ≤ k + 12), hpo]
  have hs1' : (segOfParams φ (paramsOf (Nat.le_succ (k + 12)) (Fin.snoc params xe))).IsSucc
      (segOfParams φ (paramsOf (Nat.le_succ (k + 12)) (Fin.snoc params xe))).z₀
      ((Fin.snoc params xe : Fin (k + 13) → R) ⟨k + 11, by omega⟩) := by
    rw [paramsOf_snoc (le_rfl : k + 12 ≤ k + 12), hpo,
      show (⟨k + 11, by omega⟩ : Fin (k + 13)) = (⟨k + 11, by omega⟩ : Fin (k + 12)).castSucc
        from rfl, Fin.snoc_castSucc]; exact hs1
  rw [realize_isNatFlat φ e (Fin.snoc params xe) hS1 hs1']
  simp only [hensonTail, realize_exVF, BoundedFormula.realize_inf, realize_allVF,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_witnessF, realize_leF φ,
    Fin.snoc_last, Fin.snoc_castSucc, paramsOf_snoc (le_rfl : k + 12 ≤ k + 12),
    paramsOf_snoc (by omega : k + 12 ≤ k + 13), paramsOf_snoc (by omega : k + 12 ≤ k + 14), hpo]
private lemma primrec_encode_hensonSent {k mA mB : ℕ}
    (φ : Language.ring.Formula (Fin k ⊕ Fin 1))
    (posA negA : ArithExpr (mA + 1)) (posB negB : ArithExpr (mB + 1)) :
    Primrec fun e : ℕ ↦ encodeSentence (hensonSent φ posA negA posB negB e) := by
  let cAx := encodeBoundedFormula (segmentAxiomsF φ)
  let cMem := encodeBoundedFormula (memV φ (Nat.le_succ (k + 12)) (Fin.last (k + 12)))
  let cTail := encodeBoundedFormula (hensonTail φ posA negA posB negB)
  have heq : ∀ e : ℕ, encodeSentence (hensonSent φ posA negA posB negB e) = exCode^[k + 12]
      (andCode cAx
        (exCode (andCode cMem (andCode (encodeBoundedFormula (isNatFlat φ e)) cTail)))) :=
    fun e ↦ by
      change encodeBoundedFormula (hensonSent φ posA negA posB negB e) = _
      rw [hensonSent, encodeBoundedFormula_exs]
      simp only [exVF, encodeBoundedFormula_inf, encodeBoundedFormula_ex, cAx, cMem, cTail]
  have hp_in := primrec₂_andCode.comp (Primrec.const cAx) (primrec_exCode.comp
    (primrec₂_andCode.comp (Primrec.const cMem)
      (primrec₂_andCode.comp (primrec_encode_isNatFlat φ) (Primrec.const cTail))))
  exact (Primrec.nat_iterate (Primrec.const (k + 12)) hp_in
    (primrec_exCode.comp Primrec.snd).to₂).of_eq fun e ↦ (heq e).symm

private lemma exists_coded_finite_segment {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [Algebra.IsIntegral ℤ R] [CompatibleRing R] {k : ℕ}
    (φ : Language.ring.Formula (Fin k ⊕ Fin 1)) (p : Fin k → R)
    (hfin : ({x : R | φ.Realize (Sum.elim p (fun _ ↦ x))}).Finite)
    {M : ℕ} (hM : 1 ≤ M) (hcard : M + 1 ≤ ({x : R | φ.Realize (Sum.elim p (fun _ ↦ x))}).ncard) :
    ∃ params : Fin (k + 12) → R, let S := segOfParams φ params
      (S.SatisfiesAxioms ∧ S.IsSucc S.z₀ (params ⟨k + 11, by omega⟩)) ∧
        (∃ uM, S.embed M = some uM) ∧ ∀ x ∈ S.V, ∃ j ≤ M, S.embed j = some x := by
  classical
  let Sfin : Finset R := hfin.toFinset
  obtain ⟨Vfin, hVsub, hVcard⟩ := Finset.exists_subset_card_eq (by
    simpa [Sfin, Set.ncard_eq_toFinset_card _ hfin] using hcard : M + 1 ≤ Sfin.card)
  let bij : Fin (M + 1) ≃ Vfin := (Fintype.equivFinOfCardEq (by simp [hVcard])).symm
  let idx (x : R) : ℕ := if hx : x ∈ Vfin then (bij.symm ⟨x, hx⟩).val else 0
  have hidx_lt : ∀ {x}, x ∈ Vfin → idx x < M + 1 := fun hx ↦ by
    simp only [idx, hx, ↓reduceDIte]; exact (bij.symm ⟨_, hx⟩).isLt
  have hidx_bij : ∀ (m : ℕ) (hm : m < M + 1), idx (bij ⟨m, hm⟩).val = m := fun m hm ↦ by
    simp [idx, (bij ⟨m, hm⟩).property]
  have hidx_inj : ∀ {x y}, x ∈ Vfin → y ∈ Vfin → idx x = idx y → x = y := fun hx hy h ↦ by
    simp only [idx, hx, hy, ↓reduceDIte] at h
    exact congrArg Subtype.val (bij.symm.injective (Fin.ext h))
  obtain ⟨aV, qV, hVcode⟩ := exists_not_isCoprime_iff_mem Sfin Vfin hVsub
  obtain ⟨c₁, c₂, aLe, qLe, aAdd, qAdd, aMul, qMul, hLe, hAdd, hMul⟩ := exists_shared_coding Vfin
    (fun x y ↦ idx x ≤ idx y) (fun x y z ↦ idx x + idx y = idx z)
    (fun x y z ↦ idx x * idx y = idx z)
  let z₀ : R := (bij ⟨0, Nat.succ_pos M⟩).val; let s₁ : R := (bij ⟨1, by omega⟩).val
  let params : Fin (k + 12) → R := fun i ↦ if h : i.val < k then p ⟨i.val, h⟩
    else match i.val - k with
      | 0 => z₀ | 1 => aV | 2 => qV | 3 => c₁ | 4 => c₂ | 5 => aLe
      | 6 => qLe | 7 => aAdd | 8 => qAdd | 9 => aMul | 10 => qMul | _ => s₁
  set S := segOfParams φ params
  have hp_eq : (fun i : Fin k ↦ params ⟨i.val, by omega⟩) = p :=
      funext fun i ↦ by simp [params, i.isLt]
  have hV_eq : ∀ x : R, x ∈ S.V ↔ x ∈ Vfin := fun x ↦ by
    change (φ.Realize (Sum.elim (fun i : Fin k ↦ params ⟨i.val, by omega⟩) (fun _ ↦ x)) ∧
      ¬ IsCoprime (params ⟨k + 1, by omega⟩ - x) (params ⟨k + 2, by omega⟩)) ↔ x ∈ Vfin
    have h1 : params ⟨k + 1, by omega⟩ = aV := by simp [params]
    have h2 : params ⟨k + 2, by omega⟩ = qV := by simp [params]
    rw [hp_eq, h1, h2]
    exact ⟨fun ⟨hφx, hnc⟩ ↦ (hVcode x ((Set.Finite.mem_toFinset hfin).mpr hφx)).mp hnc,
      fun hxV ↦ ⟨(Set.Finite.mem_toFinset hfin).mp (hVsub hxV), (hVcode x (hVsub hxV)).mpr hxV⟩⟩
  have hz₀_eq : S.z₀ = z₀ := by simp [S, segOfParams, params]
  have hle_eq : ∀ {x y}, x ∈ Vfin → y ∈ Vfin → (S.le x y ↔ idx x ≤ idx y) := fun hx hy ↦ by
    simpa [S, segOfParams, params] using hLe _ hx _ hy
  have hadd_eq : ∀ {x y z}, x ∈ Vfin → y ∈ Vfin → z ∈ Vfin →
      (S.addR x y z ↔ idx x + idx y = idx z) := fun hx hy hz ↦ by
    simpa [S, segOfParams, params] using hAdd _ hx _ hy _ hz
  have hmul_eq : ∀ {x y z}, x ∈ Vfin → y ∈ Vfin → z ∈ Vfin →
      (S.mulR x y z ↔ idx x * idx y = idx z) := fun hx hy hz ↦ by
    simpa [S, segOfParams, params] using hMul _ hx _ hy _ hz
  have hisSucc : ∀ {x y}, S.IsSucc x y ↔ x ∈ Vfin ∧ y ∈ Vfin ∧ idx y = idx x + 1 := fun {x y} ↦ by
    simp only [SegStruct.IsSucc, hV_eq]
    refine ⟨fun ⟨hx, hy, hxy, hne, hmin⟩ ↦ ⟨hx, hy, ?_⟩,
      fun ⟨hx, hy, hval⟩ ↦ ⟨hx, hy, (hle_eq hx hy).mpr (by omega), fun h ↦ by subst h; omega,
        fun w hw hxw hxne ↦ (hle_eq hy hw).mpr (by
          have := (hle_eq hx hw).mp hxw; have : idx x ≠ idx w := fun h ↦ hxne (hidx_inj hx hw h)
          omega)⟩⟩
    have hle := (hle_eq hx hy).mp hxy; have hne' : idx x ≠ idx y := fun h ↦ hne (hidx_inj hx hy h)
    have hltM : idx x + 1 < M + 1 := by have := hidx_lt hy; omega
    let w := bij ⟨idx x + 1, hltM⟩; have hw_idx : idx w.val = idx x + 1 := hidx_bij _ hltM
    have hyw := (hle_eq hy w.property).mp (hmin w.val w.property ((hle_eq hx w.property).mpr
        (by omega))
      (fun h ↦ by rw [h] at hw_idx; omega))
    omega
  have hz₀_mem : z₀ ∈ Vfin := (bij ⟨0, Nat.succ_pos M⟩).property
  have hz₀_idx : idx z₀ = 0 := hidx_bij 0 (Nat.succ_pos M)
  have hAx : S.SatisfiesAxioms := by
    simp only [SegStruct.SatisfiesAxioms, hV_eq, hz₀_eq, hisSucc]
    refine ⟨hz₀_mem, fun x hx ↦ (hle_eq hx hx).mpr le_rfl,
      fun x hx y hy h1 h2 ↦
        hidx_inj hx hy (le_antisymm ((hle_eq hx hy).mp h1) ((hle_eq hy hx).mp h2)),
      fun x hx y hy z hz h1 h2 ↦
        (hle_eq hx hz).mpr (le_trans ((hle_eq hx hy).mp h1) ((hle_eq hy hz).mp h2)),
      fun x hx y hy ↦ (le_total (idx x) (idx y)).imp (hle_eq hx hy).mpr (hle_eq hy hx).mpr,
      fun x hx ↦ (hle_eq hz₀_mem hx).mpr (hz₀_idx ▸ Nat.zero_le _), ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; by_cases htop : idx x = M
      · exact Or.inl fun y hy ↦ (hle_eq hy hx).mpr (by have := hidx_lt hy; omega)
      · let y := bij ⟨idx x + 1, by have := hidx_lt hx; omega⟩
        exact Or.inr ⟨y.val, y.property, hx, y.property, hidx_bij _ _⟩
    · intro x hx z hz; rw [hadd_eq hx hz₀_mem hz, hz₀_idx, Nat.add_zero]
      exact ⟨fun h ↦ (hidx_inj hx hz h).symm, fun h ↦ by rw [h]⟩
    · intro x hx y hy y' hy' z hz ⟨_, _, hy'v⟩; rw [hadd_eq hx hy' hz]
      refine ⟨fun hsum ↦ ?_, fun ⟨w, hw, ha, _, _, hsw⟩ ↦ by
        have h1 := (hadd_eq hx hy hw).mp ha; omega⟩
      let w := bij ⟨idx x + idx y, by have := hidx_lt hz; omega⟩
      exact ⟨w.val, w.property, (hadd_eq hx hy w.property).mpr (hidx_bij _ _).symm,
        w.property, hz, by rw [hidx_bij]; omega⟩
    · intro x hx z hz; rw [hmul_eq hx hz₀_mem hz, hz₀_idx, Nat.mul_zero]
      exact ⟨fun h ↦ hidx_inj hz hz₀_mem (h.symm.trans hz₀_idx.symm), fun h ↦ by rw [h, hz₀_idx]⟩
    · intro x hx y hy y' hy' z hz ⟨_, _, hy'v⟩; rw [hmul_eq hx hy' hz]
      refine ⟨fun hprod ↦ ?_, fun ⟨w, hw, hm, ha⟩ ↦ by
        rw [hy'v, Nat.mul_succ, (hmul_eq hx hy hw).mp hm, (hadd_eq hw hx hz).mp ha]⟩
      let w := bij ⟨idx x * idx y, by
        have := hidx_lt hz; have := Nat.mul_le_mul_left (idx x) (by omega : idx y ≤ idx y'); omega⟩
      exact ⟨w.val, w.property, (hmul_eq hx hy w.property).mpr (hidx_bij _ _).symm,
        (hadd_eq w.property hx hz).mpr
            (by rw [hy'v, Nat.mul_succ] at hprod; rw [hidx_bij]; exact hprod)⟩
  have hs1 : S.IsSucc S.z₀ (params ⟨k + 11, by omega⟩) := by
    rw [hz₀_eq, show params ⟨k + 11, by omega⟩ = s₁ by simp [params], hisSucc]
    exact ⟨hz₀_mem, (bij ⟨1, by omega⟩).property, by rw [hidx_bij 1 (by omega), hz₀_idx]⟩
  have hembed : ∀ j : ℕ, (hj : j ≤ M) → S.embed j = some (bij ⟨j, Nat.lt_succ_of_le hj⟩).val := by
    intro j; induction j with
    | zero => intro _; simp [SegStruct.embed, hz₀_eq, z₀]
    | succ j ih =>
      intro hj; exact (S.embed_succ_iff hAx j _).mpr ⟨(bij ⟨j, by omega⟩).val,
        ih (Nat.le_of_succ_le hj), hisSucc.mpr ⟨(bij ⟨j, by omega⟩).property, (bij ⟨j +
            1, by omega⟩).property,
          by rw [hidx_bij, hidx_bij]⟩⟩
  refine ⟨params, ⟨hAx, hs1⟩, ⟨(bij ⟨M, Nat.lt_succ_self M⟩).val, hembed M le_rfl⟩, fun x hx ↦ ?_⟩
  have hx' := (hV_eq x).mp hx; refine ⟨idx x, Nat.lt_succ_iff.mp (hidx_lt hx'), ?_⟩
  rw [hembed _ (Nat.lt_succ_iff.mp (hidx_lt hx'))]
  exact congrArg some (hidx_inj (bij ⟨idx x, hidx_lt hx'⟩).property hx' (hidx_bij _ _))

/-- **Henson's Criterion**: if an integral domain `R` of characteristic zero that is integral over
`ℤ` admits a uniformly definable family of arbitrarily large finite subsets in `Language.ring`,
then the complete first-order ring theory `Language.ring.completeTheory R` is undecidable. -/
theorem isUndecidable_completeTheory_of_hasArbitrarilyLargeFiniteDefinableFamily
    (R : Type*) [CommRing R] [IsDomain R] [CharZero R] [Algebra.IsIntegral ℤ R]
    [hCR : CompatibleRing R] (hF : HasArbitrarilyLargeFiniteDefinableFamily R) :
    (Language.ring.completeTheory R).IsUndecidable := by
  have hstruct : hCR.toStructure = (compatibleRingOfRing R).toStructure :=
    compatibleRing_toStructure_eq R hCR (compatibleRingOfRing R)
  obtain ⟨k, φ, hφ⟩ := hF
  obtain ⟨mA, posA, negA, hA⟩ := exists_dioph_pair_of_rePred (rePred_rosserSet 0)
  obtain ⟨mB, posB, negB, hB⟩ := exists_dioph_pair_of_rePred (rePred_rosserSet 1)
  have hφ' : ∀ N : ℕ, ∃ p : Fin k → R,
      let S : Set R := {x : R | φ.Realize (Sum.elim p (fun _ ↦ x))}
      S.Finite ∧ N ≤ S.ncard := fun N ↦ by
    obtain ⟨p, hfin, hcard⟩ := hφ N; refine ⟨p, ?_, ?_⟩
    · convert hfin using 1; congr 1; ext x; exact iff_of_eq (by rw [hstruct])
    · convert hcard using 2; ext x; exact iff_of_eq (by rw [hstruct])
  intro hdec
  have hC_comp : ComputablePred fun e ↦ R ⊨ hensonSent φ posA negA posB negB e :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun e ↦ encodeSentence (hensonSent φ posA negA posB negB e),
        (primrec_encode_hensonSent φ posA negA posB negB).to_comp, fun e ↦ by
          rw [theoryCodes_encodeSentence_iff, Language.mem_completeTheory]⟩
      ((Theory.completeTheory_isDeductivelyClosed R).isDecidable_iff.mp hdec)
  refine rosserSet_inseparable hC_comp (fun e hAe ↦ ?_) (fun e hBe hCe ↦ ?_)
  · obtain ⟨nw, hnw⟩ := (hA e).mp hAe; set M := witnessBound posA negA e nw
    obtain ⟨p, hfin, hcard⟩ := hφ' (M + 1)
    obtain ⟨params, ⟨hAx, hs1⟩, ⟨uM, huM⟩, hall_std⟩ :=
      exists_coded_finite_segment φ p hfin (le_max_left 1 _) hcard
    rw [realize_hensonSent]
    obtain ⟨xe, hxe, hwA⟩ := (segOfParams φ params).witnessPred_complete hAx hnw huM
    refine ⟨params, ⟨hAx, hs1⟩, xe, (segOfParams φ params).embed_mem hAx hxe, hxe,
      uM, (segOfParams φ params).embed_mem hAx huM, hwA, fun v hvV _ hwB ↦ ?_⟩
    obtain ⟨j, -, hvj⟩ := hall_std v hvV
    exact rosserSet_disjoint e ⟨hAe,
      (hB e).mpr ((segOfParams φ params).witnessPred_sound hAx hxe hvj hwB)⟩
  · rw [realize_hensonSent] at hCe
    obtain ⟨params, ⟨hAx, -⟩, xe, -, hxe, u, huV, hwA, hnoB⟩ := hCe
    set S := segOfParams φ params
    by_cases hstd : ∃ n : ℕ, S.embed n = some u
    · obtain ⟨n, hn⟩ := hstd
      exact rosserSet_disjoint e ⟨(hA e).mpr (S.witnessPred_sound hAx hxe hn hwA), hBe⟩
    · push Not at hstd; obtain ⟨nw, hnw⟩ := (hB e).mp hBe
      obtain ⟨vM, hvM, hle, -⟩ := S.nonstandard_gt_all hAx huV hstd (witnessBound posB negB e nw)
      obtain ⟨xe', hxe', hwB⟩ := S.witnessPred_complete hAx hnw hvM
      exact hnoB vM (S.embed_mem hAx hvM) hle (Option.some.inj (hxe'.symm.trans hxe) ▸ hwB)

end HensonProof

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The rational integers `ℤ` admit an arbitrarily large finite definable family (the divisor sets
of nonzero factorials `p = (N + 1)!`). -/
theorem hasArbitrarilyLargeFiniteDefinableFamily_int :
    HasArbitrarilyLargeFiniteDefinableFamily ℤ := by
  let φ : Language.ring.Formula (Fin 1 ⊕ Fin 1) :=
    (Term.bdEqual (Term.var (Sum.inl (Sum.inl 0))) 0).not ⊓ BoundedFormula.ex (Term.bdEqual
      (Term.var (Sum.inl (Sum.inr 0)) * Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inl 0))))
  have hφ_iff : ∀ (m x : ℤ), φ.Realize (Sum.elim (fun _ ↦ m) (fun _ ↦ x)) ↔ m ≠ 0 ∧ x ∣ m :=
    fun m x ↦ by
      simp only [φ, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_zero,
        FirstOrder.Ring.realize_mul, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Dvd.dvd]
      refine and_congr Iff.rfl (exists_congr fun y ↦ ?_)
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl; simp only [h0, Fin.snoc_last, eq_comm]
  refine HasArbitrarilyLargeFiniteDefinableFamily.of_formula φ fun N ↦ ?_
  let M : ℕ := (N + 1).factorial; have hM_pos : 0 < M := Nat.factorial_pos (N + 1)
  have hfin : ({x : ℤ | φ.Realize (Sum.elim (fun _ ↦ (M : ℤ)) (fun _ ↦ x))}).Finite := by
    let F : Finset ℤ :=
      (Finset.range (M + 1)).image Int.ofNat ∪ (Finset.range (M + 1)).image (fun n : ℕ ↦ -(n : ℤ))
    refine F.finite_toSet.subset fun x hx ↦ ?_
    obtain ⟨-, hdvd⟩ := (hφ_iff (M : ℤ) x).mp hx
    have habs : x.natAbs < M + 1 :=
      Nat.lt_succ_of_le (Nat.le_of_dvd hM_pos (Int.natAbs_dvd_natAbs.mpr hdvd))
    simp only [F, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rcases Int.natAbs_eq x with h | h
    · exact Or.inl ⟨x.natAbs, habs, h.symm⟩
    · exact Or.inr ⟨x.natAbs, habs, by omega⟩
  refine ⟨fun _ ↦ (M : ℤ), hfin, ?_⟩
  let img : Set ℤ := Set.range (fun i : Fin N ↦ ((i.val + 1 : ℕ) : ℤ))
  have himg_sub : img ⊆ {x : ℤ | φ.Realize (Sum.elim (fun _ ↦ (M : ℤ)) (fun _ ↦ x))} := by
    rintro _ ⟨i, rfl⟩
    exact (hφ_iff (M : ℤ) _).mpr ⟨Int.natCast_ne_zero.mpr hM_pos.ne',
      Int.ofNat_dvd.mpr (Nat.dvd_factorial (Nat.succ_pos i.val) (by omega : i.val + 1 ≤ N + 1))⟩
  have hinj : Function.Injective (fun i : Fin N ↦ ((i.val + 1 : ℕ) : ℤ)) := fun i j h ↦
    Fin.ext (Nat.succ.inj (Nat.cast_injective h))
  exact (by rw [Set.ncard_range_of_injective hinj, Nat.card_fin] : img.ncard = N) ▸
    Set.ncard_le_ncard himg_sub hfin

/-- The complete first-order ring theory of `ℤ` is undecidable (as an immediate corollary of
Henson's Criterion). -/
theorem isUndecidable_completeTheory_int : (Language.ring.completeTheory ℤ).IsUndecidable := by
  have : Algebra.IsIntegral ℤ ℤ := ⟨fun _ ↦ isIntegral_algebraMap⟩
  exact isUndecidable_completeTheory_of_hasArbitrarilyLargeFiniteDefinableFamily ℤ
    hasArbitrarilyLargeFiniteDefinableFamily_int

/-- Negative witness on a nontrivial finite ring: `ZMod 2` does not admit an arbitrarily large
finite definable family. -/
theorem not_hasArbitrarilyLargeFiniteDefinableFamily_zmod_two :
    ¬ HasArbitrarilyLargeFiniteDefinableFamily (ZMod 2) :=
  not_hasArbitrarilyLargeFiniteDefinableFamily_of_finite (ZMod 2)

end Witnesses

end FirstOrder.Ring
