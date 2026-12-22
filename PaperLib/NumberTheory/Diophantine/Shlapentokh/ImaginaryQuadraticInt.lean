module

public import PaperLib.NumberTheory.Diophantine.PosExistential
public import PaperLib.NumberTheory.Diophantine.Shlapentokh.PellChebyshev
public import PaperLib.NumberTheory.Diophantine.Shlapentokh.ValuationDescent
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive-Existential Definability of `ℤ` in Imaginary Quadratic Rings of Integers

This module proves that for any imaginary quadratic number field `K` (equivalently,
`InfinitePlace.nrRealPlaces K = 0` and `InfinitePlace.nrComplexPlaces K ≤ 1`), the subring
`ℤ ⊆ 𝓞 K` is parameter-free positive-existentially definable in
`(𝓞 K, FirstOrder.Language.ring)`.

We also provide two small ring-language definability helpers reused in
`PaperLib.NumberTheory.Diophantine.Shlapentokh.IntegerDef`:
- `NumberField.posExistDefinable₁_ne_zero_ringOfIntegers`: `{x : 𝓞 K | x ≠ 0}` is
  parameter-free positive-existentially definable in `𝓞 K`.
- `empty_posExistDefinable_mvPolynomial_ne_zero`: nonvanishing of any integer
  multivariate polynomial `p : MvPolynomial α ℤ` is parameter-free positive-existentially
  definable whenever `{x : R | x ≠ 0}` is.

## Proof Strategy (Denef–Lipshitz 1978, `K(√3)` unit-rank-1 method)

Since `K` is imaginary quadratic, `3` is not a square in `K`, so `L = K[X]/(X² - 3)` is a totally
complex quartic number field with Dirichlet unit rank `r₁(L) + r₂(L) - 1 = 0 + 2 - 1 = 1`.
The fundamental unit `η₀ = 2 + √3` of `ℤ[√3]` is non-torsion in `(𝓞 L)ˣ`, so there is a
positive integer `e` (explicitly `torsionOrder L * |d|`) such that `u ^ e ∈ ⟨η₀⟩` for every
`u ∈ (𝓞 L)ˣ`. Consequently, for every Pell solution `x² - 3 y² = 1` in `𝓞 K`, the
`√3`-coordinate `pow3Y e x y` of `(x + y √3) ^ e` lies in `ℤ`. Combining the Chebyshev
congruence `pellY 2 ((e * n₁) * (2 r + 1)) ≡ (2 r + 1) * pellY 2 (e * n₁)` modulo
`pellY 2 (e * n₁) ^ 3` with an imaginary-part norm-growth bound cuts out `ℤ ⊆ 𝓞 K` by a
parameter-free positive-existential formula.

## Main declarations

- `empty_posExistDefinable_mvPolynomial_ne_zero`
- `NumberField.posExistDefinable₁_ne_zero_ringOfIntegers`
- `NumberField.posExistDefinable₁_int_ringOfIntegers_of_nrRealPlaces_eq_zero`

## References

- J. Denef and L. Lipshitz, *Diophantine sets over some rings of algebraic integers*,
  J. London Math. Soc. (2) **18** (1978), 385–391.
- A. Shlapentokh, *Hilbert's Tenth Problem: Diophantine Classes and Extensions to Global Fields*,
  New Mathematical Monographs, vol. 7, Cambridge University Press, 2007.
* Natalia Hormazábal, Carlos Martínez-Ranero, *The Diophantine problem for addition and
  divisibility for rings of $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$*,
  arXiv:2510.15758 (2025) (source licensed under CC BY 4.0).
-/

public section

open FirstOrder FirstOrder.Language

/-! ### 1. Ring-Language Definability Helpers -/

namespace PaperLib.Shlapentokh

open FirstOrder.Ring NumberField

/-- If `{x : R | x ≠ 0}` is parameter-free positive-existentially definable in
`(R, Language.ring)`, then so is the nonvanishing locus
`{v : α → R | MvPolynomial.eval₂ (Int.castRingHom R) v p ≠ 0}` of any integer multivariate
polynomial `p : MvPolynomial α ℤ`. -/
theorem empty_posExistDefinable_mvPolynomial_ne_zero {R α : Type*} [CommRing R] [CompatibleRing R]
    (h_ne : (∅ : Set R).PosExistDefinable₁ Language.ring {x : R | x ≠ 0})
    (p : MvPolynomial α ℤ) :
    (∅ : Set R).PosExistDefinable Language.ring
      {v : α → R | MvPolynomial.eval₂ (Int.castRingHom R) v p ≠ 0} := by
  let q : MvPolynomial (Option α) ℤ := MvPolynomial.X none - MvPolynomial.rename some p
  have h1 : (∅ : Set R).PosExistDefinable Language.ring
      {w : Option α → R | MvPolynomial.eval₂ (Int.castRingHom R) w q = 0} :=
    empty_posExistDefinable_mvPolynomial_eq q
  have h2 : (∅ : Set R).PosExistDefinable Language.ring {w : Option α → R | w none ≠ 0} := by
    refine (h_ne.preimage_comp (fun _ : Fin 1 => (none : Option α))).congr ?_
    ext w
    rfl
  refine ((h1.inter h2).exists_option).congr ?_
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  have heval : ∀ y : R,
      MvPolynomial.eval₂ (Int.castRingHom R) (Option.elim' y v) q =
        y - MvPolynomial.eval₂ (Int.castRingHom R) v p := fun y => by
    change MvPolynomial.eval₂Hom (Int.castRingHom R) (Option.elim' y v) q = _
    simp only [q, map_sub, MvPolynomial.eval₂Hom_X', Option.elim'_none]
    congr 1
    exact MvPolynomial.eval₂_rename _ _ _ _
  constructor
  · rintro ⟨y, hy0, hy_ne⟩
    rw [heval y, sub_eq_zero] at hy0
    rwa [← hy0]
  · intro hp_ne
    refine ⟨MvPolynomial.eval₂ (Int.castRingHom R) v p, ?_, hp_ne⟩
    rw [heval, sub_self]


open IsDedekindDomain

/-- For any number field `K`, the set of nonzero algebraic integers `{x : 𝓞 K | x ≠ 0}` is
parameter-free positive-existentially definable in `(𝓞 K, Language.ring)`. -/
theorem posExistDefinable₁_ne_zero_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    [FirstOrder.Ring.CompatibleRing (𝓞 K)] :
    (∅ : Set (𝓞 K)).PosExistDefinable₁ Language.ring {x : 𝓞 K | x ≠ 0} := by
  let E := (∅ : Set (HeightOneSpectrum (𝓞 K))).integer K
  let _ := FirstOrder.Ring.compatibleRingOfRing E
  have hE_ne : (∅ : Set E).PosExistDefinable₁ Language.ring {z : E | z ≠ 0} :=
    posExistDefinable₁_ne_zero_sInteger Set.finite_empty
  have hf_bij : Function.Bijective (algebraMap (𝓞 K) E) := by
    refine ⟨fun a b hab => ?_, fun z => ?_⟩
    · apply IsFractionRing.injective (𝓞 K) K
      exact congrArg (Subtype.val : E → K) hab
    · have hz_mem : (z : K) ∈ (⊥ : Subalgebra (𝓞 K) K) := by
        rw [← IsDedekindDomain.integer_empty (R := 𝓞 K) (K := K)]
        exact z.property
      obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hz_mem
      exact ⟨r, Subtype.ext hr⟩
  let e : 𝓞 K ≃+* E := RingEquiv.ofBijective (algebraMap (𝓞 K) E) hf_bij
  have hRange : (∅ : Set (𝓞 K)).PosExistDefinable₁ Language.ring
      (Set.range e.symm.toRingHom) := by
    have huniv : (∅ : Set (𝓞 K)).PosExistDefinable Language.ring
        (Set.univ : Set (Fin 1 → 𝓞 K)) := Set.posExistDefinable_univ
    refine huniv.congr ?_
    ext w
    simp only [Set.mem_univ, Set.mem_ofPred_eq, Set.mem_range, true_iff]
    exact ⟨e (w 0), e.symm_apply_apply (w 0)⟩
  have htr := empty_posExistDefinable₁_subring_transfer
    (f := e.symm.toRingHom) e.symm.injective hRange hE_ne
  refine htr.congr ?_
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz_ne, rfl⟩
    intro h0
    exact hz_ne (e.symm.injective (by simpa using h0))
  · intro hx_ne
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    intro h0
    exact hx_ne (e.injective (by simpa using h0))

/-! ### 2. Powers of `x + y √3` and Pell Polynomials -/

section Pow3

/-- `(pow3X e x y, pow3Y e x y)` gives the `(1, √3)`-coordinates of `(x + y √3) ^ e`. -/
private def pow3Pair {R : Type*} [CommRing R] (x y : R) : ℕ → R × R
  | 0 => (1, 0)
  | n + 1 =>
    let p := pow3Pair x y n
    (x * p.1 + 3 * y * p.2, y * p.1 + x * p.2)

private def pow3X {R : Type*} [CommRing R] (e : ℕ) (x y : R) : R := (pow3Pair x y e).1

private def pow3Y {R : Type*} [CommRing R] (e : ℕ) (x y : R) : R := (pow3Pair x y e).2

private lemma map_pow3Pair {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (e : ℕ) (x y : R) :
    (f (pow3X e x y), f (pow3Y e x y)) = (pow3X e (f x) (f y), pow3Y e (f x) (f y)) := by
  induction e with
  | zero => simp [pow3X, pow3Y, pow3Pair]
  | succ n ih =>
    have h1 : f (pow3X n x y) = pow3X n (f x) (f y) := congrArg Prod.fst ih
    have h2 : f (pow3Y n x y) = pow3Y n (f x) (f y) := congrArg Prod.snd ih
    ext
    · simp only [pow3X, pow3Y, pow3Pair] at h1 h2 ⊢
      simp only [map_add, map_mul, map_ofNat, h1, h2]
    · simp only [pow3X, pow3Y, pow3Pair] at h1 h2 ⊢
      simp only [map_add, map_mul, h1, h2]

private lemma map_pow3X {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (e : ℕ) (x y : R) :
    f (pow3X e x y) = pow3X e (f x) (f y) :=
  congrArg Prod.fst (map_pow3Pair f e x y)

private lemma map_pow3Y {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (e : ℕ) (x y : R) :
    f (pow3Y e x y) = pow3Y e (f x) (f y) :=
  congrArg Prod.snd (map_pow3Pair f e x y)

private lemma pow3_spec {R : Type*} [CommRing R] {a : R} (ha : a ^ 2 = 3)
    (e : ℕ) (x y : R) :
    (x + y * a) ^ e = pow3X e x y + pow3Y e x y * a := by
  induction e with
  | zero => simp [pow3X, pow3Y, pow3Pair]
  | succ n ih =>
    rw [pow_succ', ih]
    simp only [pow3X, pow3Y, pow3Pair]
    linear_combination y * (pow3Pair x y n).2 * ha

private lemma pow3_pell {R : Type*} [CommRing R] (e n : ℕ) :
    pow3X e (pellX (2 : R) n) (pellY (2 : R) n) = pellX (2 : R) (e * n) ∧
    pow3Y e (pellX (2 : R) n) (pellY (2 : R) n) = pellY (2 : R) (e * n) := by
  induction e with
  | zero => simp [pow3X, pow3Y, pow3Pair]
  | succ k ih =>
    rcases ih with ⟨ihX, ihY⟩
    have hmul : (k + 1) * n = n + k * n := by ring
    constructor
    · simp only [pow3X, pow3Y, pow3Pair] at ihX ihY ⊢
      rw [ihX, ihY, hmul, pellX_add]
      ring
    · simp only [pow3X, pow3Y, pow3Pair] at ihX ihY ⊢
      rw [ihX, ihY, hmul, pellY_add]
      ring

private lemma pow3_two_neg_one {R : Type*} [CommRing R] (e : ℕ) :
    pow3X e (2 : R) (-1) = pellX (2 : R) e ∧
    pow3Y e (2 : R) (-1) = -pellY (2 : R) e := by
  induction e with
  | zero => simp [pow3X, pow3Y, pow3Pair]
  | succ k ih =>
    rcases ih with ⟨ihX, ihY⟩
    have h1 : k + 1 = 1 + k := by ring
    constructor
    · simp only [pow3X, pow3Y, pow3Pair] at ihX ihY ⊢
      rw [ihX, ihY, h1, pellX_add]
      simp only [pellX_one, pellY_one]
      ring
    · simp only [pow3X, pow3Y, pow3Pair] at ihX ihY ⊢
      rw [ihX, ihY, h1, pellY_add]
      simp only [pellX_one, pellY_one]
      ring

private lemma pellX_two_pos_and_pellY_two_ge (k : ℕ) :
    1 ≤ pellX (2 : ℤ) k ∧ (k : ℤ) ≤ pellY (2 : ℤ) k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hX, hY⟩
    have h1 : n + 1 = 1 + n := by ring
    rw [h1, pellX_add, pellY_add]
    simp only [pellX_one, pellY_one]
    push_cast
    constructor <;> nlinarith

private lemma exists_pos_pellY_two_dvd {e : ℕ} (_he : 1 ≤ e) {M₀ : ℕ} (hM₀ : 1 ≤ M₀) :
    ∃ n : ℕ, 1 ≤ n ∧ (M₀ : ℤ) ∣ pellY (2 : ℤ) (e * n) := by
  have : NeZero M₀ := ⟨by omega⟩
  let g : Fin (M₀ ^ 2 + 1) → ZMod M₀ × ZMod M₀ :=
    fun i => (Int.cast (pellX (2 : ℤ) (e * i.val)), Int.cast (pellY (2 : ℤ) (e * i.val)))
  have hcard : Fintype.card (ZMod M₀ × ZMod M₀) < Fintype.card (Fin (M₀ ^ 2 + 1)) := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    nlinarith
  obtain ⟨i, j, hij, hge⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hpair : ∀ a b : Fin (M₀ ^ 2 + 1), a.val < b.val → g a = g b →
      ∃ n : ℕ, 1 ≤ n ∧ (M₀ : ℤ) ∣ pellY (2 : ℤ) (e * n) := fun a b hab hgab => by
    refine ⟨b.val - a.val, by omega, ?_⟩
    have hadd : e * (b.val - a.val) + e * a.val = e * b.val := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hab)]
    rw [pellY_sub (2 : ℤ) (e * (b.val - a.val)) (e * a.val), hadd]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hx : (Int.cast (pellX (2 : ℤ) (e * a.val)) : ZMod M₀) =
        Int.cast (pellX (2 : ℤ) (e * b.val)) := congrArg Prod.fst hgab
    have hy : (Int.cast (pellY (2 : ℤ) (e * a.val)) : ZMod M₀) =
        Int.cast (pellY (2 : ℤ) (e * b.val)) := congrArg Prod.snd hgab
    rw [← hx, ← hy]
    ring
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hpair i j hlt hge
  · exact hpair j i hgt hge.symm

end Pow3

/-! ### 3. Imaginary Quadratic Structure and `K(√3)` Unit Rank One -/

section ImagQuad

variable {K : Type*} [Field K] [NumberField K]

private lemma finrank_eq_two_of_nrReal_zero
    (hr1 : InfinitePlace.nrRealPlaces K = 0)
    (hr2 : InfinitePlace.nrComplexPlaces K ≤ 1) :
    Module.finrank ℚ K = 2 ∧ InfinitePlace.nrComplexPlaces K = 1 := by
  have hrank := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  omega

private lemma not_isSquare_three_rat (q : ℚ) : q ^ 2 ≠ 3 := by
  intro hq
  have hnum : (q.num : ℤ) ^ 2 = 3 * (q.den : ℤ) ^ 2 := by
    have hq' : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = 3 := by
      rwa [Rat.num_div_den]
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    field_simp [hden_ne] at hq'
    have hq'' : ((q.num : ℤ) : ℚ) ^ 2 = ((3 * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hq''
  have h3_dvd_num_sq : (3 : ℤ) ∣ q.num ^ 2 := ⟨(q.den : ℤ) ^ 2, hnum⟩
  have h3_prime : Prime (3 : ℤ) := Int.prime_three
  have h3_dvd_num : (3 : ℤ) ∣ q.num := h3_prime.dvd_of_dvd_pow h3_dvd_num_sq
  have h3_dvd_num_nat : 3 ∣ q.num.natAbs := Int.ofNat_dvd_left.mp h3_dvd_num
  obtain ⟨k, hk⟩ := h3_dvd_num
  have h3_dvd_den_sq : (3 : ℤ) ∣ (q.den : ℤ) ^ 2 := by
    refine ⟨k ^ 2, ?_⟩
    rw [hk] at hnum
    linarith
  have h3_dvd_den : (3 : ℤ) ∣ (q.den : ℤ) := h3_prime.dvd_of_dvd_pow h3_dvd_den_sq
  have h3_dvd_den_nat : 3 ∣ q.den := Int.ofNat_dvd.mp h3_dvd_den
  have h3_dvd_gcd : 3 ∣ Nat.gcd q.num.natAbs q.den :=
    Nat.dvd_gcd h3_dvd_num_nat h3_dvd_den_nat
  rw [q.reduced] at h3_dvd_gcd
  omega

private lemma complex_im_eq_zero_of_sq_eq_three {z : ℂ} (hz : z ^ 2 = 3) : z.im = 0 := by
  have hre : z.re ^ 2 - z.im ^ 2 = 3 := by
    have := congrArg Complex.re hz
    simpa [sq, Complex.mul_re] using this
  have him : 2 * z.re * z.im = 0 := by
    have h0 : z.re * z.im + z.im * z.re = 0 := by
      have := congrArg Complex.im hz
      simpa [sq, Complex.mul_im] using this
    linarith
  by_contra hne
  have hre0 : z.re = 0 := by
    have : 2 * z.re = 0 := mul_right_cancel₀ hne (by linarith)
    linarith
  rw [hre0] at hre
  nlinarith [sq_nonneg z.im]

private lemma not_isSquare_three_of_nrReal_zero
    (hr1 : InfinitePlace.nrRealPlaces K = 0)
    (hr2 : InfinitePlace.nrComplexPlaces K ≤ 1) :
    ¬ IsSquare (3 : K) := by
  classical
  have hdim := (finrank_eq_two_of_nrReal_zero hr1 hr2).1
  rintro ⟨s, hs⟩
  have hs_sq : s ^ 2 = 3 := by rw [sq, ← hs]
  have hs_not_rat : ∀ q : ℚ, algebraMap ℚ K q ≠ s := by
    intro q hq
    have hq_sq : (q : ℚ) ^ 2 = 3 := by
      apply (algebraMap ℚ K).injective
      rw [map_pow, hq, hs_sq, map_ofNat]
    exact not_isSquare_three_rat q hq_sq
  have hli : LinearIndependent ℚ ![((1 : K)), s] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : algebraMap ℚ K (c 0) + algebraMap ℚ K (c 1) * s = 0 := by
      have h0 : c 0 • (1 : K) + c 1 • s = 0 := by
        simpa [Fin.sum_univ_two] using hc
      simpa [Algebra.smul_def] using h0
    have hc1 : c 1 = 0 := by
      by_contra hne
      have : algebraMap ℚ K (-(c 0) / c 1) = s := by
        have h1 : algebraMap ℚ K (c 1) ≠ 0 := by
          intro h0
          exact hne ((algebraMap ℚ K).injective (by simpa using h0))
        rw [map_div₀, map_neg, div_eq_iff h1]
        linear_combination -hsum
      exact hs_not_rat (-(c 0) / c 1) this
    have hc0 : c 0 = 0 := by
      rw [hc1, map_zero, zero_mul, add_zero] at hsum
      exact (algebraMap ℚ K).injective (by simpa using hsum)
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  have hspan : Submodule.span ℚ (Set.range ![((1 : K)), s]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hw_real : w.IsReal := by
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    ext x
    have hx_mem : x ∈ Submodule.span ℚ (Set.range ![((1 : K)), s]) := by
      rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_mem
    obtain ⟨c, hc⟩ := hx_mem
    have hx_eq : x = algebraMap ℚ K (c 0) + algebraMap ℚ K (c 1) * s := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hc.symm
    have hφs_im : (w.embedding s).im = 0 := by
      apply complex_im_eq_zero_of_sq_eq_three
      rw [← map_pow, hs_sq, map_ofNat]
    have hrat_im : ∀ q : ℚ, (w.embedding (algebraMap ℚ K q)).im = 0 := fun q => by
      have : w.embedding (algebraMap ℚ K q) = (q : ℂ) := by simp
      rw [this, Complex.ratCast_im]
    have hφx_im : (w.embedding x).im = 0 := by
      rw [hx_eq, map_add, map_mul, Complex.add_im, Complex.mul_im, hrat_im, hrat_im, hφs_im]
      ring
    exact Complex.conj_eq_iff_im.mpr hφx_im
  have hpos : 0 < InfinitePlace.nrRealPlaces K := by
    rw [InfinitePlace.nrRealPlaces]
    exact Fintype.card_pos_iff.mpr ⟨⟨w, hw_real⟩⟩
  omega

omit [NumberField K] in
private lemma irred_X_sq_sub_three (h3 : ¬ IsSquare (3 : K)) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (3 : K)) := by
  let f : Polynomial K := Polynomial.X ^ 2 - Polynomial.C (3 : K)
  have hdeg : f.degree = 2 := by
    change (Polynomial.X ^ 2 - Polynomial.C (3 : K)).degree = 2
    rw [Polynomial.degree_sub_eq_left_of_degree_lt]
    · simp
    · simp only [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hnatDeg : f.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hno_root : ∀ r : K, f.eval r ≠ 0 := fun r hr => by
    have hsq : r ^ 2 = 3 := by
      have h0 : r ^ 2 - 3 = 0 := by simpa [f] using hr
      linear_combination h0
    exact h3 ⟨r, by rw [← sq, hsq]⟩
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have hdeg0 : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · by_contra hboth
    push Not at hboth
    rcases hboth with ⟨ha, hb⟩
    have ha_ne : a ≠ 0 := fun h0 => by
      have hf0 : f = 0 := by simpa [f, h0] using hab
      have : f.natDegree = 0 := by rw [hf0]; simp
      omega
    have hb_ne : b ≠ 0 := fun h0 => by
      have hf0 : f = 0 := by simpa [f, h0] using hab
      have : f.natDegree = 0 := by rw [hf0]; simp
      omega
    have hdeg_add : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hnatDeg]
    have ha_pos : 0 < a.natDegree := by
      by_contra h0
      have ha0 : a.natDegree = 0 := by omega
      have hda : a.degree = 0 := by rw [Polynomial.degree_eq_natDegree ha_ne, ha0]; rfl
      exact ha (Polynomial.isUnit_iff_degree_eq_zero.mpr hda)
    have hb_pos : 0 < b.natDegree := by
      by_contra h0
      have hb0 : b.natDegree = 0 := by omega
      have hdb : b.degree = 0 := by rw [Polynomial.degree_eq_natDegree hb_ne, hb0]; rfl
      exact hb (Polynomial.isUnit_iff_degree_eq_zero.mpr hdb)
    have ha1 : a.natDegree = 1 := by omega
    have hda1 : a.degree = 1 := by rw [Polynomial.degree_eq_natDegree ha_ne, ha1]; rfl
    obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one hda1
    have hfr : f.eval r = 0 := by
      change (Polynomial.X ^ 2 - Polynomial.C (3 : K)).eval r = 0
      rw [hab, Polynomial.eval_mul, hr, zero_mul]
    exact hno_root r hfr

/-- Unit-rank-1 exponent property for imaginary quadratic `K`: there exists `e ≥ 1` such that for
every Pell solution `x ^ 2 - 3 * y ^ 2 = 1` in `𝓞 K`, the `√3`-coordinate `pow3Y e x y` is a
rational integer. -/
private lemma exists_pow3Y_mem_int_of_nrReal_zero
    (hr1 : InfinitePlace.nrRealPlaces K = 0)
    (hr2 : InfinitePlace.nrComplexPlaces K ≤ 1) :
    ∃ e : ℕ, 1 ≤ e ∧
      ∀ x y : 𝓞 K, x ^ 2 - 3 * y ^ 2 = 1 →
        pow3Y e x y ∈ Set.range (Int.cast : ℤ → 𝓞 K) := by
  classical
  have hdimK := (finrank_eq_two_of_nrReal_zero hr1 hr2).1
  have h3 : ¬ IsSquare (3 : K) := not_isSquare_three_of_nrReal_zero hr1 hr2
  let f : Polynomial K := Polynomial.X ^ 2 - Polynomial.C (3 : K)
  have hf_irr : Irreducible f := irred_X_sq_sub_three h3
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  let L := AdjoinRoot f
  have hf_ne : f ≠ 0 := hf_irr.ne_zero
  have hf_deg : f.natDegree = 2 := by
    have hdeg : f.degree = 2 := by
      change (Polynomial.X ^ 2 - Polynomial.C (3 : K)).degree = 2
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · simp
      · simp only [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hfinKL : Module.finrank K L = 2 := by
    rw [(AdjoinRoot.powerBasis hf_ne).finrank, AdjoinRoot.powerBasis_dim, hf_deg]
  have : Module.Finite K L := (AdjoinRoot.powerBasis hf_ne).finite
  have : Module.Finite ℚ L := Module.Finite.trans K L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have : NumberField L := ⟨⟩
  have hfinQL : Module.finrank ℚ L = 4 := by
    rw [← Module.finrank_mul_finrank ℚ K L, hdimK, hfinKL]
  have hr1L : InfinitePlace.nrRealPlaces L = 0 := by
    by_contra hne
    have hpos : 0 < InfinitePlace.nrRealPlaces L := Nat.pos_of_ne_zero hne
    rw [InfinitePlace.nrRealPlaces, Fintype.card_pos_iff] at hpos
    obtain ⟨⟨v, hv⟩⟩ := hpos
    let σK : K →+* ℝ := (InfinitePlace.embedding_of_isReal hv).comp (algebraMap K L)
    let wK : InfinitePlace K := InfinitePlace.mk (Complex.ofRealHom.comp σK)
    have hwK_real : wK.IsReal :=
      ⟨Complex.ofRealHom.comp σK, by rw [ComplexEmbedding.isReal_iff]; ext x; simp, rfl⟩
    have hposK : 0 < InfinitePlace.nrRealPlaces K := by
      rw [InfinitePlace.nrRealPlaces]
      exact Fintype.card_pos_iff.mpr ⟨⟨wK, hwK_real⟩⟩
    omega
  have hr2L : InfinitePlace.nrComplexPlaces L = 2 := by
    have hrank := InfinitePlace.card_add_two_mul_card_eq_rank L
    omega
  have hrankL : Units.rank L = 1 := by
    rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr1L, hr2L]
  let α : L := AdjoinRoot.root f
  have hα_sq : α ^ 2 = 3 := by
    have h0 : Polynomial.aeval α f = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have h1 : α ^ 2 - 3 = 0 := by simpa [f, map_ofNat] using h0
    linear_combination h1
  have hα_int : IsIntegral ℤ α := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 3, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C 3 (by decide)
    · simp [hα_sq]
  let αO : 𝓞 L := ⟨α, hα_int⟩
  have hαO_sq : αO ^ 2 = 3 := Subtype.ext (by change α ^ 2 = 3; exact hα_sq)
  let η₀ : (𝓞 L)ˣ :=
    { val := 2 + αO
      inv := 2 - αO
      val_inv := by linear_combination -hαO_sq
      inv_val := by linear_combination -hαO_sq }
  have hη₀_not_torsion : η₀ ∉ Units.torsion L := by
    intro hmem
    have hfin : IsOfFinOrder η₀ := hmem
    rw [isOfFinOrder_iff_pow_eq_one] at hfin
    obtain ⟨n, hn_pos, hn_pow⟩ := hfin
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace L))
    let ψ : L →+* ℂ := v.embedding
    have hψα_sq : (ψ α) ^ 2 = 3 := by
      rw [← map_pow, hα_sq, map_ofNat]
    have hψα_im : (ψ α).im = 0 := complex_im_eq_zero_of_sq_eq_three hψα_sq
    have hψα_re_sq : (ψ α).re ^ 2 = 3 := by
      have := congrArg Complex.re hψα_sq
      simpa [sq, Complex.mul_re, hψα_im] using this
    have hnorm_pow : ‖ψ ((η₀ : 𝓞 L) : L)‖ ^ n = 1 := by
      have h1 : ((η₀ ^ n : (𝓞 L)ˣ) : L) = 1 := by simp [hn_pow]
      have h2 : ψ (((η₀ : 𝓞 L) : L) ^ n) = 1 := by
        simpa using congrArg ψ h1
      rw [← norm_pow, ← map_pow, h2, norm_one]
    have hnorm_eq : ‖ψ ((η₀ : 𝓞 L) : L)‖ = 1 := by
      have hnn : 0 ≤ ‖ψ ((η₀ : 𝓞 L) : L)‖ := norm_nonneg _
      have hne : (n : ℕ) ≠ 0 := Nat.ne_of_gt hn_pos
      exact (pow_eq_one_iff_of_nonneg hnn hne).mp hnorm_pow
    have hη_im : (ψ ((η₀ : 𝓞 L) : L)).im = 0 := by
      change (ψ (2 + α)).im = 0
      simp [map_add, map_ofNat, hψα_im]
    have hη_re : (ψ ((η₀ : 𝓞 L) : L)).re = 2 + (ψ α).re := by
      change (ψ (2 + α)).re = 2 + (ψ α).re
      simp [map_add, map_ofNat]
    have hnorm_sq : (2 + (ψ α).re) ^ 2 = 1 := by
      have hsq : ‖ψ ((η₀ : 𝓞 L) : L)‖ ^ 2 = 1 := by rw [hnorm_eq]; ring
      rw [Complex.sq_norm, Complex.normSq_apply, hη_re, hη_im] at hsq
      linarith
    have hlin : 4 * (ψ α).re = -6 := by nlinarith
    nlinarith
  let i₀ : Fin (Units.rank L) := ⟨0, by rw [hrankL]; omega⟩
  have hfin_eq : ∀ i : Fin (Units.rank L), i = i₀ := fun i => by
    ext
    have hi : i.val < 1 := hrankL ▸ i.isLt
    change i.val = 0
    omega
  let ε : (𝓞 L)ˣ := Units.fundSystem L i₀
  have hunit_decomp : ∀ u : (𝓞 L)ˣ,
      ∃ ζ : Units.torsion L, ∃ m : ℤ, u = (ζ : (𝓞 L)ˣ) * ε ^ m :=
    fun u => by
      obtain ⟨⟨ζ, m⟩, hzm, -⟩ := Units.exist_unique_eq_mul_prod L u
      refine ⟨ζ, m i₀, ?_⟩
      have hprod : ∏ i : Fin (Units.rank L), Units.fundSystem L i ^ m i = ε ^ m i₀ := by
        rw [Finset.prod_eq_single i₀]
        · intro i _ hi; exact absurd (hfin_eq i) hi
        · intro h; exact absurd (Finset.mem_univ i₀) h
      simpa [hprod] using hzm
  obtain ⟨ζ₀, d, hη₀_eq⟩ := hunit_decomp η₀
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, zpow_zero, mul_one] at hη₀_eq
    exact hη₀_not_torsion (hη₀_eq ▸ ζ₀.property)
  let T : ℕ := Units.torsionOrder L
  have hT_pos : 0 < T := Units.torsionOrder_pos L
  let e : ℕ := T * d.natAbs
  have he_pos : 1 ≤ e := Nat.mul_pos hT_pos (Int.natAbs_pos.mpr hd_ne)
  have hpow_mem : ∀ u : (𝓞 L)ˣ, ∃ k : ℤ, u ^ e = η₀ ^ k := fun u => by
    obtain ⟨ζ, m, hu_eq⟩ := hunit_decomp u
    have hζ_T : (ζ : (𝓞 L)ˣ) ^ T = 1 := Units.pow_torsionOrder_eq_one L ζ.property
    have hζ₀_T : (ζ₀ : (𝓞 L)ˣ) ^ T = 1 := Units.pow_torsionOrder_eq_one L ζ₀.property
    have hη₀_T : η₀ ^ (T : ℤ) = ε ^ (d * (T : ℤ)) := by
      rw [hη₀_eq, mul_zpow, zpow_natCast, hζ₀_T, one_mul, ← zpow_mul]
    let s : ℤ := d.sign
    have hsd : s * d = (d.natAbs : ℤ) := by
      have h := Int.sign_mul_natAbs d
      rcases lt_or_gt_of_ne hd_ne with hlt | hgt
      · have hs : d.sign = -1 := Int.sign_eq_neg_one_of_neg hlt
        change d.sign * d = (d.natAbs : ℤ)
        rw [hs] at h ⊢
        linarith
      · have hs : d.sign = 1 := Int.sign_eq_one_of_pos hgt
        change d.sign * d = (d.natAbs : ℤ)
        rw [hs] at h ⊢
        linarith
    refine ⟨(T : ℤ) * (s * m), ?_⟩
    calc u ^ e
        = ((ζ : (𝓞 L)ˣ) * ε ^ m) ^ (T * d.natAbs) := by rw [hu_eq]
      _ = ((ζ : (𝓞 L)ˣ) ^ T) ^ d.natAbs * (ε ^ m) ^ (T * d.natAbs) := by
            rw [mul_pow, pow_mul]
      _ = (ε ^ m) ^ ((T * d.natAbs : ℕ) : ℤ) := by rw [hζ_T, one_pow, one_mul, zpow_natCast]
      _ = ε ^ (m * ((T : ℤ) * (d.natAbs : ℤ))) := by rw [← zpow_mul]; push_cast; rfl
      _ = ε ^ ((d * (T : ℤ)) * (s * m)) := by
            congr 1
            rw [← hsd]
            ring
      _ = (ε ^ (d * (T : ℤ))) ^ (s * m) := by rw [zpow_mul]
      _ = (η₀ ^ (T : ℤ)) ^ (s * m) := by rw [← hη₀_T]
      _ = η₀ ^ ((T : ℤ) * (s * m)) := by rw [← zpow_mul]
  refine ⟨e, he_pos, fun x y hxy => ?_⟩
  let ι : 𝓞 K →+* 𝓞 L :=
    { toFun := fun r => ⟨algebraMap K L (r : K), r.property.map (IsScalarTower.toAlgHom ℤ K L)⟩
      map_one' := Subtype.ext (map_one (algebraMap K L))
      map_mul' := fun a b => Subtype.ext (map_mul (algebraMap K L) (a : K) (b : K))
      map_zero' := Subtype.ext (map_zero (algebraMap K L))
      map_add' := fun a b => Subtype.ext (map_add (algebraMap K L) (a : K) (b : K)) }
  have hxyL : ι x ^ 2 - 3 * ι y ^ 2 = 1 := by
    have := congrArg ι hxy
    simpa [map_sub, map_mul, map_pow, map_ofNat, map_one] using this
  let u : (𝓞 L)ˣ :=
    { val := ι x + ι y * αO
      inv := ι x - ι y * αO
      val_inv := by linear_combination hxyL - ι y ^ 2 * hαO_sq
      inv_val := by linear_combination hxyL - ι y ^ 2 * hαO_sq }
  obtain ⟨k, huk⟩ := hpow_mem u
  have hηk_int : ∃ A B : ℤ, ((η₀ ^ k : (𝓞 L)ˣ) : L) = (A : L) + (B : L) * α := by
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · refine ⟨pellX (2 : ℤ) m, pellY (2 : ℤ) m, ?_⟩
      have h1 : ((η₀ ^ (m : ℤ) : (𝓞 L)ˣ) : L) = ((2 : L) + 1 * α) ^ m := by
        rw [zpow_natCast]
        have hval : algebraMap (𝓞 L) L (η₀ : 𝓞 L) = (2 : L) + 1 * α := by
          change algebraMap (𝓞 L) L (2 + αO) = (2 : L) + 1 * α
          rw [map_add, map_ofNat]
          change (2 : L) + α = (2 : L) + 1 * α
          ring
        rw [Units.val_pow_eq_pow_val, map_pow, hval]
      rw [h1, pow3_spec hα_sq m (2 : L) 1]
      have hp := pow3_pell (R := L) m 1
      simp only [pellX_one, pellY_one, mul_one] at hp
      rw [hp.1, hp.2]
      have hX : ((pellX (2 : ℤ) m : ℤ) : L) = pellX (2 : L) m := by
        simpa using map_pellX (Int.castRingHom L) (2 : ℤ) m
      have hY : ((pellY (2 : ℤ) m : ℤ) : L) = pellY (2 : L) m := by
        simpa using map_pellY (Int.castRingHom L) (2 : ℤ) m
      rw [hX, hY]
    · refine ⟨pellX (2 : ℤ) m, -pellY (2 : ℤ) m, ?_⟩
      have h1 : ((η₀ ^ (-(m : ℤ)) : (𝓞 L)ˣ) : L) = ((2 : L) + (-1) * α) ^ m := by
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        have hinv : algebraMap (𝓞 L) L ((η₀⁻¹ : (𝓞 L)ˣ) : 𝓞 L) = (2 : L) + (-1) * α := by
          change algebraMap (𝓞 L) L (2 - αO) = (2 : L) + (-1) * α
          rw [map_sub, map_ofNat]
          change (2 : L) - α = (2 : L) + (-1) * α
          ring
        rw [Units.val_pow_eq_pow_val, map_pow, hinv]
      rw [h1, pow3_spec hα_sq m (2 : L) (-1)]
      have hp := pow3_two_neg_one (R := L) m
      rw [hp.1, hp.2]
      have hX : ((pellX (2 : ℤ) m : ℤ) : L) = pellX (2 : L) m := by
        simpa using map_pellX (Int.castRingHom L) (2 : ℤ) m
      have hY : ((pellY (2 : ℤ) m : ℤ) : L) = pellY (2 : L) m := by
        simpa using map_pellY (Int.castRingHom L) (2 : ℤ) m
      push_cast
      rw [hX, hY]
  obtain ⟨A, B, hAB⟩ := hηk_int
  let px : 𝓞 K := pow3X e x y
  let py : 𝓞 K := pow3Y e x y
  have hu_lhs : ((u ^ e : (𝓞 L)ˣ) : L) =
      algebraMap K L (px : K) + algebraMap K L (py : K) * α := by
    have h1 : ((u ^ e : (𝓞 L)ˣ) : L) =
        (algebraMap K L (x : K) + algebraMap K L (y : K) * α) ^ e := by
      have huval : algebraMap (𝓞 L) L (u : 𝓞 L) =
          algebraMap K L (x : K) + algebraMap K L (y : K) * α := by
        change algebraMap (𝓞 L) L (ι x + ι y * αO) = _
        rw [map_add, map_mul]
        rfl
      rw [Units.val_pow_eq_pow_val, map_pow, huval]
    rw [h1, pow3_spec hα_sq e]
    have hX : pow3X e (algebraMap K L (x : K)) (algebraMap K L (y : K)) =
        algebraMap K L (px : K) := by
      simpa [px, RingHom.comp_apply] using
        (map_pow3X ((algebraMap K L).comp (algebraMap (𝓞 K) K)) e x y).symm
    have hY : pow3Y e (algebraMap K L (x : K)) (algebraMap K L (y : K)) =
        algebraMap K L (py : K) := by
      simpa [py, RingHom.comp_apply] using
        (map_pow3Y ((algebraMap K L).comp (algebraMap (𝓞 K) K)) e x y).symm
    rw [hX, hY]
  have hcomb : algebraMap K L ((px : K) - (A : K)) +
      algebraMap K L ((py : K) - (B : K)) * α = 0 := by
    have heq : ((u ^ e : (𝓞 L)ˣ) : L) = ((η₀ ^ k : (𝓞 L)ˣ) : L) := by rw [huk]
    rw [hu_lhs, hAB] at heq
    simp only [map_sub, map_intCast]
    linear_combination heq
  have hY_eqK : (py : K) = (B : K) := by
    by_contra hne
    have hsub_ne : (py : K) - (B : K) ≠ 0 := sub_ne_zero.mpr hne
    let r : K := -((px : K) - (A : K)) / ((py : K) - (B : K))
    have hα_eq : α = algebraMap K L r := by
      have hd_ne' : algebraMap K L ((py : K) - (B : K)) ≠ 0 := by
        intro h0
        exact hsub_ne ((algebraMap K L).injective (by simpa using h0))
      rw [map_div₀, map_neg]
      field_simp [hd_ne']
      linear_combination hcomb
    have hr_sq : r ^ 2 = 3 := by
      apply (algebraMap K L).injective
      rw [map_pow, ← hα_eq, hα_sq, map_ofNat]
    exact h3 ⟨r, by rw [← sq, hr_sq]⟩
  refine ⟨B, ?_⟩
  apply IsFractionRing.injective (𝓞 K) K
  change ((B : 𝓞 K) : K) = (py : K)
  rw [hY_eqK]
  simp

/-! ### 4. Trace/Norm Integrality and Imaginary-Part Bound -/

private lemma imagQuad_trace_norm
    (hr1 : InfinitePlace.nrRealPlaces K = 0)
    (hr2 : InfinitePlace.nrComplexPlaces K ≤ 1)
    (w : InfinitePlace K) (z : 𝓞 K) :
    ∃ T N : ℤ,
      2 * (w.embedding (z : K)).re = (T : ℝ) ∧
      (w.embedding (z : K)).re ^ 2 + (w.embedding (z : K)).im ^ 2 = (N : ℝ) := by
  classical
  have hdimK := (finrank_eq_two_of_nrReal_zero hr1 hr2).1
  let φ : K →ₐ[ℚ] ℂ := w.embedding.toRatAlgHom
  let φc : K →ₐ[ℚ] ℂ := (ComplexEmbedding.conjugate w.embedding).toRatAlgHom
  have hφ_ne : φ ≠ φc := by
    intro heq
    have hw_real : w.IsReal := by
      rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
      ext x
      have hx := AlgHom.congr_fun heq x
      exact hx.symm
    have hpos : 0 < InfinitePlace.nrRealPlaces K := by
      rw [InfinitePlace.nrRealPlaces]
      exact Fintype.card_pos_iff.mpr ⟨⟨w, hw_real⟩⟩
    omega
  have huniv : ({φ, φc} : Finset (K →ₐ[ℚ] ℂ)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hcard_all : Fintype.card (K →ₐ[ℚ] ℂ) = 2 := by
      let eAlg : (K →ₐ[ℚ] ℂ) ≃ (K →+* ℂ) :=
        { toFun := fun f => f.toRingHom
          invFun := fun f => f.toRatAlgHom
          left_inv := fun f => by ext x; rfl
          right_inv := fun f => by ext x; rfl }
      have heq : Fintype.card (K →ₐ[ℚ] ℂ) = Fintype.card (K →+* ℂ) :=
        Fintype.card_congr eAlg
      rw [heq, Embeddings.card K ℂ, hdimK]
    rw [Finset.card_pair hφ_ne, hcard_all]
  have hz2 : IsIntegral ℤ (z : K) := z.property
  obtain ⟨T, hT⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (R := ℤ) (L := ℚ) hz2)
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_norm (R := ℤ) ℚ hz2)
  refine ⟨T, N, ?_, ?_⟩
  · have htrC : (T : ℂ) = ∑ ψ : K →ₐ[ℚ] ℂ, ψ (z : K) := by
      have h1 := trace_eq_sum_embeddings (K := ℚ) (L := K) (E := ℂ) (x := (z : K))
      have h2 : algebraMap ℚ ℂ (Algebra.trace ℚ K (z : K)) = (T : ℂ) := by
        rw [← hT]
        simp
      rw [← h2, h1]
    rw [← huniv, Finset.sum_pair hφ_ne] at htrC
    have hre := congrArg Complex.re htrC
    simp only [Complex.intCast_re, Complex.add_re] at hre
    have hφc_re : (φc (z : K)).re = (w.embedding (z : K)).re := by
      change (starRingEnd ℂ (w.embedding (z : K))).re = _
      exact Complex.conj_re _
    have hφ_re : (φ (z : K)).re = (w.embedding (z : K)).re := rfl
    linarith
  · have hnmC : (N : ℂ) = ∏ ψ : K →ₐ[ℚ] ℂ, ψ (z : K) := by
      have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x := (z : K))
      have h2 : algebraMap ℚ ℂ (Algebra.norm ℚ (z : K)) = (N : ℂ) := by
        rw [← hN]
        simp
      rw [← h2, h1]
    rw [← huniv, Finset.prod_pair hφ_ne] at hnmC
    have hre := congrArg Complex.re hnmC
    simp only [Complex.intCast_re, Complex.mul_re] at hre
    have hφc_re : (φc (z : K)).re = (w.embedding (z : K)).re := by
      change (starRingEnd ℂ (w.embedding (z : K))).re = _
      exact Complex.conj_re _
    have hφc_im : (φc (z : K)).im = -(w.embedding (z : K)).im := by
      change (starRingEnd ℂ (w.embedding (z : K))).im = _
      exact Complex.conj_im _
    have hφ_re : (φ (z : K)).re = (w.embedding (z : K)).re := rfl
    have hφ_im : (φ (z : K)).im = (w.embedding (z : K)).im := rfl
    rw [hφ_re, hφ_im, hφc_re, hφc_im] at hre
    linear_combination -hre

private lemma imagQuad_mem_int_of_im_eq_zero
    (hr1 : InfinitePlace.nrRealPlaces K = 0)
    (hr2 : InfinitePlace.nrComplexPlaces K ≤ 1)
    (w : InfinitePlace K) {z : 𝓞 K} (hz : (w.embedding (z : K)).im = 0) :
    z ∈ Set.range (Int.cast : ℤ → 𝓞 K) := by
  obtain ⟨T, _, hT, _⟩ := imagQuad_trace_norm hr1 hr2 w z
  have h2zC : w.embedding ((2 : K) * (z : K)) = ((T : ℚ) : ℂ) := by
    apply Complex.ext
    · simp only [map_mul, map_ofNat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero, Complex.ratCast_re]
      simpa using hT
    · simp only [map_mul, map_ofNat, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, add_zero, hz, mul_zero, Complex.ratCast_im]
  have hz_rat : (z : K) = algebraMap ℚ K ((T : ℚ) / 2) := by
    apply w.embedding.injective
    have hrat : w.embedding (algebraMap ℚ K ((T : ℚ) / 2)) = (((T : ℚ) / 2 : ℚ) : ℂ) := by
      simpa using map_ratCast w.embedding ((T : ℚ) / 2)
    rw [hrat]
    have hmul : (2 : ℂ) * w.embedding (z : K) = (T : ℂ) := by
      simpa [map_mul, map_ofNat] using h2zC
    push_cast
    linear_combination hmul / 2
  have hq_int : IsIntegral ℤ ((T : ℚ) / 2) := by
    have hK_int : IsIntegral ℤ (algebraMap ℚ K ((T : ℚ) / 2)) := hz_rat ▸ z.property
    exact isIntegral_algebraMap_iff.mp hK_int
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  refine ⟨n, ?_⟩
  apply IsFractionRing.injective (𝓞 K) K
  change ((n : 𝓞 K) : K) = (z : K)
  rw [hz_rat, ← hn]
  simp

/-! ### 5. Parameter-Free Positive-Existential Definition of `ℤ` -/

/-- For any imaginary quadratic number field `K` (`nrRealPlaces K = 0`, `nrComplexPlaces K ≤ 1`),
the subring `ℤ` is parameter-free positive-existentially definable in
`(𝓞 K, FirstOrder.Language.ring)`. -/
theorem posExistDefinable₁_int_ringOfIntegers_of_nrRealPlaces_eq_zero
    (hr1 : InfinitePlace.nrRealPlaces K = 0)
    (hr2 : InfinitePlace.nrComplexPlaces K ≤ 1)
    [FirstOrder.Ring.CompatibleRing (𝓞 K)] :
    (∅ : Set (𝓞 K)).PosExistDefinable₁ Language.ring
      (Set.range (Int.cast : ℤ → 𝓞 K)) := by
  obtain ⟨e, he, he_int⟩ := exists_pow3Y_mem_int_of_nrReal_zero hr1 hr2
  have h_ne : (∅ : Set (𝓞 K)).PosExistDefinable₁ Language.ring {x : 𝓞 K | x ≠ 0} :=
    posExistDefinable₁_ne_zero_ringOfIntegers
  let X0 : MvPolynomial (Fin 1 ⊕ Fin 6) ℤ := MvPolynomial.X (.inl 0)
  let Xx₁ : MvPolynomial (Fin 1 ⊕ Fin 6) ℤ := MvPolynomial.X (.inr 0)
  let Xy₁ : MvPolynomial (Fin 1 ⊕ Fin 6) ℤ := MvPolynomial.X (.inr 1)
  let Xx₂ : MvPolynomial (Fin 1 ⊕ Fin 6) ℤ := MvPolynomial.X (.inr 2)
  let Xy₂ : MvPolynomial (Fin 1 ⊕ Fin 6) ℤ := MvPolynomial.X (.inr 3)
  let XX : MvPolynomial (Fin 1 ⊕ Fin 6) ℤ := MvPolynomial.X (.inr 4)
  let XM : MvPolynomial (Fin 1 ⊕ Fin 6) ℤ := MvPolynomial.X (.inr 5)
  let PY₁ : MvPolynomial (Fin 1 ⊕ Fin 6) ℤ := pow3Y e Xx₁ Xy₁
  let PY₂ : MvPolynomial (Fin 1 ⊕ Fin 6) ℤ := pow3Y e Xx₂ Xy₂
  let p₁ : MvPolynomial (Fin 1 ⊕ Fin 6) ℤ := Xx₁ ^ 2 - 3 * Xy₁ ^ 2 - 1
  let p₂ : MvPolynomial (Fin 1 ⊕ Fin 6) ℤ := Xx₂ ^ 2 - 3 * Xy₂ ^ 2 - 1
  let p₃ : MvPolynomial (Fin 1 ⊕ Fin 6) ℤ := PY₁ - (2 * (4 * X0 + 1) ^ 2 + 1) * XM
  let p₄ : MvPolynomial (Fin 1 ⊕ Fin 6) ℤ := PY₂ - PY₁ * (2 * X0 + 1 - XX * PY₁)
  have hdef : (∅ : Set (𝓞 K)).PosExistDefinable Language.ring
      {v : Fin 1 → 𝓞 K | ∃ u : Fin 6 → 𝓞 K,
        MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) p₁ = 0 ∧
        MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) p₂ = 0 ∧
        MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) PY₁ ≠ 0 ∧
        MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) p₃ = 0 ∧
        MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) p₄ = 0} := by
    have h1 := empty_posExistDefinable_mvPolynomial_eq (R := 𝓞 K) p₁
    have h2 := empty_posExistDefinable_mvPolynomial_eq (R := 𝓞 K) p₂
    have h3 := empty_posExistDefinable_mvPolynomial_ne_zero (R := 𝓞 K) h_ne PY₁
    have h4 := empty_posExistDefinable_mvPolynomial_eq (R := 𝓞 K) p₃
    have h5 := empty_posExistDefinable_mvPolynomial_eq (R := 𝓞 K) p₄
    refine ((h1.inter (h2.inter (h3.inter (h4.inter h5)))).exists_of_finite).congr ?_
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  refine hdef.congr ?_
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  set U : 𝓞 K := v 0
  have hev_PY₁ : ∀ u : Fin 6 → 𝓞 K,
      MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) PY₁ = pow3Y e (u 0) (u 1) :=
    fun u => by
      change MvPolynomial.eval₂Hom (Int.castRingHom (𝓞 K)) (Sum.elim v u)
        (pow3Y e Xx₁ Xy₁) = _
      rw [map_pow3Y]
      simp [Xx₁, Xy₁]
  have hev_PY₂ : ∀ u : Fin 6 → 𝓞 K,
      MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) PY₂ = pow3Y e (u 2) (u 3) :=
    fun u => by
      change MvPolynomial.eval₂Hom (Int.castRingHom (𝓞 K)) (Sum.elim v u)
        (pow3Y e Xx₂ Xy₂) = _
      rw [map_pow3Y]
      simp [Xx₂, Xy₂]
  have hev : ∀ u : Fin 6 → 𝓞 K,
      (MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) p₁ = 0 ∧
       MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) p₂ = 0 ∧
       MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) PY₁ ≠ 0 ∧
       MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) p₃ = 0 ∧
       MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) p₄ = 0) ↔
      (u 0 ^ 2 - 3 * u 1 ^ 2 = 1 ∧
       u 2 ^ 2 - 3 * u 3 ^ 2 = 1 ∧
       pow3Y e (u 0) (u 1) ≠ 0 ∧
       pow3Y e (u 0) (u 1) = (2 * (4 * U + 1) ^ 2 + 1) * u 5 ∧
       pow3Y e (u 2) (u 3) = pow3Y e (u 0) (u 1) * (2 * U + 1 - u 4 * pow3Y e (u 0) (u 1))) := by
    intro u
    have hp1 : MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) p₁ = 0 ↔
        u 0 ^ 2 - 3 * u 1 ^ 2 = 1 := by
      change MvPolynomial.eval₂Hom (Int.castRingHom (𝓞 K)) (Sum.elim v u) p₁ = 0 ↔ _
      simp [p₁, Xx₁, Xy₁, sub_eq_zero]
    have hp2 : MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) p₂ = 0 ↔
        u 2 ^ 2 - 3 * u 3 ^ 2 = 1 := by
      change MvPolynomial.eval₂Hom (Int.castRingHom (𝓞 K)) (Sum.elim v u) p₂ = 0 ↔ _
      simp [p₂, Xx₂, Xy₂, sub_eq_zero]
    have hp3 : MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) p₃ = 0 ↔
        pow3Y e (u 0) (u 1) = (2 * (4 * U + 1) ^ 2 + 1) * u 5 := by
      change MvPolynomial.eval₂Hom (Int.castRingHom (𝓞 K)) (Sum.elim v u) p₃ = 0 ↔ _
      simp only [p₃, map_sub, map_mul, map_add, map_pow, map_ofNat, map_one,
        MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr, sub_eq_zero, X0, XM]
      change MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) PY₁ = _ ↔ _
      rw [hev_PY₁ u]
    have hp4 : MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) p₄ = 0 ↔
        pow3Y e (u 2) (u 3) = pow3Y e (u 0) (u 1) * (2 * U + 1 - u 4 * pow3Y e (u 0) (u 1)) := by
      change MvPolynomial.eval₂Hom (Int.castRingHom (𝓞 K)) (Sum.elim v u) p₄ = 0 ↔ _
      simp only [p₄, map_sub, map_mul, map_add, map_ofNat, map_one,
        MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr, sub_eq_zero, X0, XX]
      change MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) PY₂ =
        MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) PY₁ *
          (2 * U + 1 - u 4 *
            MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) PY₁) ↔ _
      rw [hev_PY₁ u, hev_PY₂ u]
    rw [hp1, hp2, hev_PY₁ u, hp3, hp4]
  simp_rw [hev]
  constructor
  · rintro ⟨u, h1, h2, hne1, h3, h4⟩
    obtain ⟨Y, hY⟩ := he_int (u 0) (u 1) h1
    obtain ⟨V, hV⟩ := he_int (u 2) (u 3) h2
    rw [← hY] at hne1 h3 h4
    rw [← hV] at h4
    have hY_ne : Y ≠ 0 := fun h0 => hne1 (by simp [h0])
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    let φ : K →+* ℂ := w.embedding
    by_contra hU_not_int
    have hU_im_ne : (φ (U : K)).im ≠ 0 := fun h0 =>
      hU_not_int (imagQuad_mem_int_of_im_eq_zero hr1 hr2 w h0)
    have h4C : (V : ℂ) =
        (Y : ℂ) * (2 * φ (U : K) + 1 - φ ((u 4 : 𝓞 K) : K) * (Y : ℂ)) := by
      have hC := congrArg (φ.comp (algebraMap (𝓞 K) K)) h4
      simpa [φ, map_mul, map_add, map_sub, map_ofNat, map_one, map_intCast] using hC
    have him_rel : 2 * (φ (U : K)).im = (Y : ℝ) * (φ ((u 4 : 𝓞 K) : K)).im := by
      have him := congrArg Complex.im h4C
      simp only [Complex.intCast_im, Complex.mul_im, Complex.intCast_re, zero_mul, add_zero,
        Complex.sub_im, Complex.add_im, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
        mul_zero] at him
      have hYR_ne : (Y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hY_ne
      have hfac : 2 * (φ (U : K)).im - (φ ((u 4 : 𝓞 K) : K)).im * (Y : ℝ) = 0 :=
        mul_left_cancel₀ hYR_ne (by linarith)
      linarith
    have hX_im_ne : (φ ((u 4 : 𝓞 K) : K)).im ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at him_rel
      exact hU_im_ne (by linarith)
    obtain ⟨TX, NX, hTX, hNX⟩ := imagQuad_trace_norm hr1 hr2 w (u 4)
    have h4X_ge : (1 : ℝ) ≤ 4 * (φ ((u 4 : 𝓞 K) : K)).im ^ 2 := by
      have hEq : 4 * (φ ((u 4 : 𝓞 K) : K)).im ^ 2 = ((4 * NX - TX ^ 2 : ℤ) : ℝ) := by
        push_cast
        change 4 * (w.embedding ((u 4 : 𝓞 K) : K)).im ^ 2 = _
        have hTX2 : (TX : ℝ) ^ 2 = 4 * (w.embedding ((u 4 : 𝓞 K) : K)).re ^ 2 := by
          rw [← hTX]; ring
        linarith [hNX, hTX2]
      have hpos : (0 : ℝ) < ((4 * NX - TX ^ 2 : ℤ) : ℝ) := by
        rw [← hEq]
        positivity
      have hposZ : (0 : ℤ) < 4 * NX - TX ^ 2 := by exact_mod_cast hpos
      have hgeZ : (1 : ℤ) ≤ 4 * NX - TX ^ 2 := by omega
      rw [hEq]
      exact_mod_cast hgeZ
    have hY_sq_le : (Y : ℝ) ^ 2 ≤ 16 * (φ (U : K)).im ^ 2 := by
      have hsq : 4 * (2 * (φ (U : K)).im) ^ 2 =
          (Y : ℝ) ^ 2 * (4 * (φ ((u 4 : 𝓞 K) : K)).im ^ 2) := by
        rw [him_rel]; ring
      nlinarith [sq_nonneg (Y : ℝ)]
    have hM_ne : u 5 ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h3
      exact hne1 h3
    obtain ⟨_, NM, _, hNM⟩ := imagQuad_trace_norm hr1 hr2 w (u 5)
    have hM_norm_ge : (1 : ℝ) ≤ ‖φ ((u 5 : 𝓞 K) : K)‖ ^ 2 := by
      have hφM_ne : φ ((u 5 : 𝓞 K) : K) ≠ 0 := by
        intro h0
        apply hM_ne
        apply IsFractionRing.injective (𝓞 K) K
        apply φ.injective
        change φ ((u 5 : 𝓞 K) : K) = φ (algebraMap (𝓞 K) K 0)
        rw [map_zero, map_zero]
        exact h0
      have hpos : (0 : ℝ) < ‖φ ((u 5 : 𝓞 K) : K)‖ ^ 2 := by positivity
      have hsq : ‖φ ((u 5 : 𝓞 K) : K)‖ ^ 2 = (NM : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        change (w.embedding ((u 5 : 𝓞 K) : K)).re * (w.embedding ((u 5 : 𝓞 K) : K)).re +
          (w.embedding ((u 5 : 𝓞 K) : K)).im * (w.embedding ((u 5 : 𝓞 K) : K)).im = (NM : ℝ)
        nlinarith [hNM]
      rw [hsq] at hpos ⊢
      have hNM_pos : (0 : ℤ) < NM := by exact_mod_cast hpos
      exact_mod_cast (by omega : (1 : ℤ) ≤ NM)
    have h3C : (Y : ℂ) = (2 * (4 * φ (U : K) + 1) ^ 2 + 1) * φ ((u 5 : 𝓞 K) : K) := by
      have hC := congrArg (φ.comp (algebraMap (𝓞 K) K)) h3
      simpa [φ, map_mul, map_add, map_pow, map_ofNat, map_one, map_intCast] using hC
    have hnorm_le : ‖(2 : ℂ) * (4 * φ (U : K) + 1) ^ 2 + 1‖ ^ 2 ≤ (Y : ℝ) ^ 2 := by
      have h1 : ‖(Y : ℂ)‖ ^ 2 =
          ‖(2 : ℂ) * (4 * φ (U : K) + 1) ^ 2 + 1‖ ^ 2 *
            ‖φ ((u 5 : 𝓞 K) : K)‖ ^ 2 := by
        rw [h3C, norm_mul, mul_pow]
      have h2 : ‖(Y : ℂ)‖ ^ 2 = (Y : ℝ) ^ 2 := by
        rw [Complex.norm_intCast, sq_abs]
      rw [h2] at h1
      nlinarith [sq_nonneg ‖(2 : ℂ) * (4 * φ (U : K) + 1) ^ 2 + 1‖]
    obtain ⟨TU, _, hTU, _⟩ := imagQuad_trace_norm hr1 hr2 w U
    set a : ℝ := 4 * (φ (U : K)).re + 1
    set b : ℝ := 4 * (φ (U : K)).im
    have ha_int : a = ((2 * TU + 1 : ℤ) : ℝ) := by
      push_cast
      change 4 * (w.embedding (U : K)).re + 1 = _
      linarith [hTU]
    have ha_sq_ge : (1 : ℝ) ≤ a ^ 2 := by
      rw [ha_int]
      have hodd : (1 : ℤ) ≤ (2 * TU + 1) ^ 2 := by
        rcases le_or_gt 0 TU with h | h <;> nlinarith
      exact_mod_cast hodd
    have hnorm_expand :
        ‖(2 : ℂ) * (4 * φ (U : K) + 1) ^ 2 + 1‖ ^ 2 =
          4 * a ^ 4 + 8 * a ^ 2 * b ^ 2 + 4 * b ^ 4 + 4 * a ^ 2 - 4 * b ^ 2 + 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : ((2 : ℂ) * (4 * φ (U : K) + 1) ^ 2 + 1).re = 2 * a ^ 2 - 2 * b ^ 2 + 1 := by
        simp [sq, a, b]
        ring
      have him : ((2 : ℂ) * (4 * φ (U : K) + 1) ^ 2 + 1).im = 4 * a * b := by
        simp [sq, a, b]
        ring
      rw [hre, him]
      ring
    have hb_sq : b ^ 2 = 16 * (φ (U : K)).im ^ 2 := by simp only [b]; ring
    have hdiff : (4 * a ^ 4 + 8 * a ^ 2 * b ^ 2 + 4 * b ^ 4 + 4 * a ^ 2 - 4 * b ^ 2 + 1) - b ^ 2 =
        4 * (a ^ 2) ^ 2 + (8 * a ^ 2 - 5) * b ^ 2 + 4 * (b ^ 2) ^ 2 + 4 * a ^ 2 + 1 := by
      ring
    have hterm1 : 0 ≤ (8 * a ^ 2 - 5) * b ^ 2 := mul_nonneg (by linarith) (sq_nonneg b)
    have hterm2 : 0 ≤ (a ^ 2) ^ 2 := sq_nonneg (a ^ 2)
    have hterm3 : 0 ≤ (b ^ 2) ^ 2 := sq_nonneg (b ^ 2)
    linarith
  · rintro ⟨z, hz⟩
    let M₀ : ℕ := (2 * (4 * z + 1) ^ 2 + 1).natAbs
    have hM₀_eq : (M₀ : ℤ) = 2 * (4 * z + 1) ^ 2 + 1 := by
      apply Int.natAbs_of_nonneg
      nlinarith [sq_nonneg (4 * z + 1)]
    have hM₀_ge : 1 ≤ M₀ := by
      have : (1 : ℤ) ≤ (M₀ : ℤ) := by rw [hM₀_eq]; nlinarith [sq_nonneg (4 * z + 1)]
      exact_mod_cast this
    obtain ⟨n₁, hn₁, hdvd⟩ := exists_pos_pellY_two_dvd he hM₀_ge
    let Y : ℤ := pellY (2 : ℤ) (e * n₁)
    have hY_pos : 1 ≤ Y := by
      have hge := (pellX_two_pos_and_pellY_two_ge (e * n₁)).2
      have h1 : 1 ≤ e * n₁ := Nat.mul_pos he hn₁
      have h1' : (1 : ℤ) ≤ ((e * n₁ : ℕ) : ℤ) := by exact_mod_cast h1
      linarith
    obtain ⟨m₀, hm₀⟩ := hdvd
    rw [hM₀_eq] at hm₀
    let k : ℤ := (z.natAbs : ℤ)
    have hk_nonneg : 0 ≤ z + k * Y := by
      have habs : -k ≤ z := by
        have := neg_abs_le z
        simpa [k] using this
      nlinarith [Int.natCast_nonneg z.natAbs]
    let r : ℕ := (z + k * Y).toNat
    have hr_eq : (r : ℤ) = z + k * Y := Int.toNat_of_nonneg hk_nonneg
    let n₂ : ℕ := n₁ * (2 * r + 1)
    obtain ⟨q, hq⟩ := pellY_mul_odd_mod_cube (2 : ℤ) (e * n₁) r
    have hmul_assoc : e * n₂ = e * n₁ * (2 * r + 1) := by
      simp only [n₂]
      ring
    have hY₂ : pellY (2 : ℤ) (e * n₂) =
        Y * (2 * z + 1 - (-2 * k - Y * q) * Y) := by
      rw [hmul_assoc, hq]
      change ((2 * r + 1 : ℕ) : ℤ) * Y + q * Y ^ 3 = _
      push_cast
      rw [hr_eq]
      ring
    refine ⟨![pellX (2 : 𝓞 K) n₁, pellY (2 : 𝓞 K) n₁,
      pellX (2 : 𝓞 K) n₂, pellY (2 : 𝓞 K) n₂,
      ((-2 * k - Y * q : ℤ) : 𝓞 K), (m₀ : 𝓞 K)], ?_, ?_, ?_, ?_, ?_⟩
    · have hp := pell_eq (2 : 𝓞 K) n₁
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hp
    · have hp := pell_eq (2 : 𝓞 K) n₂
      simp only [Matrix.cons_val]
      linear_combination hp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [(pow3_pell (R := 𝓞 K) e n₁).2]
      have hcast : pellY (2 : 𝓞 K) (e * n₁) = (Y : 𝓞 K) := by
        simpa [Y] using (map_pellY (Int.castRingHom (𝓞 K)) (2 : ℤ) (e * n₁)).symm
      rw [hcast]
      exact Int.cast_ne_zero.mpr (by omega)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [(pow3_pell (R := 𝓞 K) e n₁).2]
      have hcast : pellY (2 : 𝓞 K) (e * n₁) = (Y : 𝓞 K) := by
        simpa [Y] using (map_pellY (Int.castRingHom (𝓞 K)) (2 : ℤ) (e * n₁)).symm
      rw [hcast, ← hz]
      have := congrArg (Int.castRingHom (𝓞 K)) hm₀
      simpa [Y] using this
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [(pow3_pell (R := 𝓞 K) e n₁).2, (pow3_pell (R := 𝓞 K) e n₂).2]
      have hcast1 : pellY (2 : 𝓞 K) (e * n₁) = (Y : 𝓞 K) := by
        simpa [Y] using (map_pellY (Int.castRingHom (𝓞 K)) (2 : ℤ) (e * n₁)).symm
      have hcast2 : pellY (2 : 𝓞 K) (e * n₂) =
          ((pellY (2 : ℤ) (e * n₂) : ℤ) : 𝓞 K) := by
        simpa using (map_pellY (Int.castRingHom (𝓞 K)) (2 : ℤ) (e * n₂)).symm
      rw [hcast1, hcast2, ← hz]
      have := congrArg (Int.castRingHom (𝓞 K)) hY₂
      simpa using this

end ImagQuad

end PaperLib.Shlapentokh
