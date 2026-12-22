module

public import PaperLib.Algebra.CharP.ArtinSchreier
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

import PaperLib.NumberTheory.Kloosterman.LaurentStepanov.AuxPoly
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.FieldTheory.Finite.Polynomial

/-!
# Stepanov Trace-Fiber Multiplicity and Kloosterman Bounds over Even Extensions

This module combines the pole-cleared Hasse-derivative jets (`TracePoly`) and Artin–Schreier
auxiliary polynomial non-vanishing (`AuxPoly`) to establish Stepanov's trace-fiber multiplicity
bounds and $O_p(|E|^{1/2})$ Kloosterman sum estimates over even-degree finite fields
$|E| = p^{2m}$ in arbitrary prime characteristic $p$, together with a concrete characteristic-$2$
witness over $\mathbb{F}_4$.

## Main declarations

* `FiniteField.card_mul_le_of_forall_frobeniusTrace_eq`,
  `FiniteField.card_le_of_forall_frobeniusTrace_eq_even`,
  `FiniteField.card_filter_frobeniusTrace_le`,
  `FiniteField.abs_card_filter_frobeniusTrace_sub_le`: one-sided and two-sided Stepanov
  multiplicity bounds for Frobenius-trace fibers of $a x + b x^{-1}$.
* `FiniteField.norm_sum_units_of_factors_frobeniusTrace_le`,
  `FiniteField.norm_sum_kloosterman_addChar_even_le`,
  `FiniteField.norm_sum_filter_ne_zero_kloosterman_addChar_even_le`: $8 p^4 \sqrt{|E|}$
  Kloosterman sum bounds over even-degree finite fields $|E| = p^{2m}$.
* `FiniteField.exists_even_char_two_kloosterman_addChar_ne_zero`: concrete `[Nontrivial]` witness
  in characteristic $2$ over $\mathbb{F}_4$.
-/

@[expose] public section

namespace FiniteField

/-! ### Stepanov trace-fiber multiplicity and Kloosterman bounds over even extensions -/
section StepanovEvenExtensionBounds
open _root_.Polynomial
private noncomputable def auxCoeffPoly {R : Type*} [Semiring R] {L p K : ℕ}
    (w : Fin L × Fin p × Fin K → R) (l : Fin L) (j : Fin p) : R[X] :=
  ∑ k : Fin K, monomial (k : ℕ) (w (l, j, k))

private lemma auxCoeffPoly_sub {R : Type*} [Ring R] {L p K : ℕ}
    (w₁ w₂ : Fin L × Fin p × Fin K → R) (l : Fin L) (j : Fin p) :
    auxCoeffPoly (w₁ - w₂) l j = auxCoeffPoly w₁ l j - auxCoeffPoly w₂ l j := by
  simp only [auxCoeffPoly, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

private lemma auxCoeffPoly_natDegree_lt {R : Type*} [Semiring R] {L p K : ℕ} (hK : 1 ≤ K)
    (w : Fin L × Fin p × Fin K → R) (l : Fin L) (j : Fin p) :
    (auxCoeffPoly w l j).natDegree < K := by
  refine (natDegree_sum_le _ _).trans_lt ?_; rw [Finset.fold_max_lt]
  exact ⟨hK, fun k _ ↦ (natDegree_monomial_le _).trans_lt k.isLt⟩

private noncomputable def reducedJetAuxPoly {R : Type*} [CommSemiring R] {L p M : ℕ}
    (B : Fin p → Fin M → R[X]) (u : Fin L → Fin p → R[X]) (n : Fin M) : R[X] :=
  ∑ l : Fin L, ∑ j : Fin p, X ^ (p - 1 - (j : ℕ) + (l : ℕ)) *
    ∑ qr ∈ Finset.antidiagonal (n : ℕ),
      if hr : qr.2 < M then X ^ (2 * qr.1) * hasseDeriv qr.1 (u l j) * B j ⟨qr.2, hr⟩ else 0

private lemma reducedJetAuxPoly_sub {R : Type*} [CommRing R] {L p M : ℕ}
    (B : Fin p → Fin M → R[X]) (u₁ u₂ : Fin L → Fin p → R[X]) (n : Fin M) :
    reducedJetAuxPoly B (u₁ - u₂) n = reducedJetAuxPoly B u₁ n - reducedJetAuxPoly B u₂ n := by
  dsimp [reducedJetAuxPoly]; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← mul_sub]
  congr 1; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun qr _ ↦ ?_
  by_cases hr : qr.2 < M
  · simp only [hr, ↓reduceDIte, map_sub]; ring
  · simp [hr]

private lemma natDegree_reducedJetAuxPoly_lt {R : Type*} [CommSemiring R] {L p K M : ℕ}
    (hp : 2 ≤ p) (hL : 1 ≤ L) (hK : 1 ≤ K) {B : Fin p → Fin M → R[X]}
    (hB : ∀ (j : Fin p) (r : Fin M), (B j r).natDegree ≤ 2 * (r : ℕ) + (j : ℕ))
    {u : Fin L → Fin p → R[X]} (hu : ∀ l j, (u l j).natDegree < K) (n : Fin M) :
    (reducedJetAuxPoly B u n).natDegree < K + L + p + 2 * M := by
  have hnM : (n : ℕ) < M := n.isLt; dsimp [reducedJetAuxPoly]
  refine (natDegree_sum_le _ _).trans_lt ?_; rw [Finset.fold_max_lt]
  refine ⟨by omega, fun l _ ↦ (natDegree_sum_le _ _).trans_lt ?_⟩; rw [Finset.fold_max_lt]
  refine ⟨by omega, fun j _ ↦ natDegree_mul_le.trans_lt ?_⟩
  have hX1 : (X ^ (p - 1 - (j : ℕ) + (l : ℕ)) : R[X]).natDegree ≤ p - 1 - (j : ℕ) + (L - 1) :=
    (natDegree_X_pow_le _).trans (by have := l.isLt; omega)
  have hsum : (∑ qr ∈ Finset.antidiagonal (n : ℕ), if hr : qr.2 < M then
      X ^ (2 * qr.1) * hasseDeriv qr.1 (u l j) * B j ⟨qr.2, hr⟩ else 0).natDegree ≤
      K - 1 + 2 * (M - 1) + (j : ℕ) := by
    refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun qr hqr ↦ ?_⟩; rw [Finset.mem_antidiagonal] at hqr
    have hrM : qr.2 < M := by omega
    dsimp only [Function.comp_apply]; rw [dite_eq_left hrM]
    by_cases hzero : hasseDeriv qr.1 (u l j) = 0
    · simp [hzero]
    · have hle_deg : qr.1 ≤ (u l j).natDegree := by
        by_contra hgt
        exact hzero (hasseDeriv_eq_zero_of_lt_natDegree (p := u l j) (n := qr.1) (not_le.mp hgt))
      have hu_lt := hu l j
      have hd1 : (X ^ (2 * qr.1) * hasseDeriv qr.1 (u l j)).natDegree ≤ K - 1 + qr.1 :=
        natDegree_mul_le.trans (by
          have := natDegree_X_pow_le (R := R) (2 * qr.1)
          have := natDegree_hasseDeriv_le (u l j) qr.1; omega)
      have hB_le : (B j ⟨qr.2, hrM⟩).natDegree ≤ 2 * qr.2 + (j : ℕ) := hB j ⟨qr.2, hrM⟩
      exact natDegree_mul_le.trans ((add_le_add hd1 hB_le).trans (by omega))
  have := j.isLt; omega

/-- Over a finite field $E$ of prime characteristic $p$ and cardinality $Q = |E| = p^d$ ($d \ge 2$),
if $b \neq 0$, $L, K \ge 1$, $M < Q$, $M(K + L + p + 2 M) < p L K$, and $p(K + 1) < Q$, then any
$S \subseteq E \setminus \{0\}$ with $\mathrm{Tr}_{p, d}(a x + b x^{-1}) = c$ satisfies
$M |S| \le (L - 1) Q + (2 p - 1) p^{d - 1} + K$. -/
theorem card_mul_le_of_forall_frobeniusTrace_eq {E : Type*} [Field E] [Fintype E] (p d : ℕ)
    [Fact p.Prime] [CharP E p] (hcard : Fintype.card E = p ^ d) (hd : 2 ≤ d) {a b : E}
    (hb : b ≠ 0) (c : E) {L K M : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hMQ : M < Fintype.card E)
    (hdim : M * (K + L + p + 2 * M) < p * L * K) (hKdeg : p * (K + 1) < Fintype.card E)
    {S : Finset E} (hS : ∀ x ∈ S, x ≠ 0 ∧ ExpChar.frobeniusTrace E p d (a * x + b * x⁻¹) = c) :
    M * S.card ≤ (L - 1) * Fintype.card E + (2 * p - 1) * p ^ (d - 1) + K := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set Q := Fintype.card E; set N := K + L + p + 2 * M
  choose B hB using fun jr : Fin p × Fin M ↦
    exists_eval_eq_pow_mul_hasseDeriv_shiftedKloostermanTracePoly_pow p d hcard a b c (jr.1 : ℕ)
      (jr.2.isLt.trans hMQ)
  let B' : Fin p → Fin M → E[X] := fun j r ↦ B (j, r)
  have hcard_lt : Fintype.card (Fin M × Fin N → E) < Fintype.card (Fin L × Fin p × Fin K → E) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card (by linarith)
  obtain ⟨w₁, w₂, hw_ne, hw_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (w : Fin L × Fin p × Fin K → E) (nm : Fin M × Fin N) ↦
      (reducedJetAuxPoly B' (auxCoeffPoly w) nm.1).coeff (nm.2 : ℕ)) hcard_lt
  set w := w₁ - w₂; set u : Fin L → Fin p → E[X] := auxCoeffPoly w
  have hP_zero (n : Fin M) : reducedJetAuxPoly B' u n = 0 := by
    ext m; rw [coeff_zero]
    by_cases hm : m < N
    · have hu_sub : u = auxCoeffPoly w₁ - auxCoeffPoly w₂ :=
        funext fun l ↦ funext fun j ↦ auxCoeffPoly_sub w₁ w₂ l j
      rw [hu_sub, reducedJetAuxPoly_sub B' _ _ n, coeff_sub, congrFun hw_eq (n, ⟨m, hm⟩), sub_self]
    · exact coeff_eq_zero_of_natDegree_lt
        ((natDegree_reducedJetAuxPoly_lt hp2 hL hK (fun j r ↦ (hB (j, r)).1)
          (auxCoeffPoly_natDegree_lt hK w) n).trans_le (not_lt.mp hm))
  have hu_ne : ∃ l j, u l j ≠ 0 := by
    obtain ⟨⟨l, j, k⟩, hne⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hw_ne)
    refine ⟨l, j, fun h0 ↦ hne ?_⟩
    have hc := congrArg (·.coeff (k : ℕ)) h0; dsimp [u, auxCoeffPoly] at hc
    rw [finsetSum_coeff, Finset.sum_eq_single k] at hc
    · rw [coeff_monomial_apply, ite_eq_left rfl] at hc; exact hc
    · intro k' _ hkk; rw [coeff_monomial_apply, ite_eq_right]; exact fun h ↦ hkk (Fin.ext h.symm)
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hu_deg : ∀ l j, (u l j).natDegree < K := auxCoeffPoly_natDegree_lt hK w
  have hW_ne : artinSchreierAuxPoly p d a b u ≠ 0 :=
    artinSchreierAuxPoly_ne_zero p d hcard hd hb hu_ne hu_deg hKdeg
  have hdvd (x : E) (hx : x ∈ S) : (X - C x) ^ M ∣ artinSchreierAuxPoly p d a b u := by
    obtain ⟨hx0, htr⟩ := hS x hx
    have hx_eval : (shiftedKloostermanTracePoly p d a b).eval x = c * x := by
      rw [eval_shiftedKloostermanTracePoly p d hcard a b hx0, htr, mul_comm]
    have hdvd_shift : (X - C x) ^ M ∣ shiftedArtinSchreierAuxPoly p d a b u := by
      rw [X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero]; intro n hn
      have hev_jet : x ^ (2 * n) * (hasseDeriv n (shiftedArtinSchreierAuxPoly p d a b u)).eval x =
          (reducedJetAuxPoly B' u ⟨n, hn⟩).eval x := by
        rw [shiftedArtinSchreierAuxPoly_def, map_sum, eval_finsetSum, Finset.mul_sum,
          reducedJetAuxPoly, eval_finsetSum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_sum, eval_finsetSum, Finset.mul_sum, eval_finsetSum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        set e := p - 1 - (j : ℕ) + (l : ℕ)
        have hpow : (X : E[X]) ^ (e * p ^ d) = (X ^ e) ^ Nat.card E := by
          rw [pow_mul, ← hcard, Nat.card_eq_fintype_card]
        have hn_card : n < Nat.card E := (Nat.card_eq_fintype_card (α := E)).symm ▸ hn.trans hMQ
        have hx_pow : (x ^ e) ^ Nat.card E = x ^ e := by
          rw [Nat.card_eq_fintype_card, FiniteField.pow_card]
        rw [hpow, hasseDeriv_mul_pow_natCard hn_card, eval_mul, eval_pow, eval_pow, eval_X,
          hx_pow, mul_comm _ (x ^ e), mul_left_comm (x ^ (2 * n)), hasseDeriv_mul,
          eval_finsetSum, Finset.mul_sum, eval_mul, eval_pow, eval_X, eval_finsetSum]
        congr 1; refine Finset.sum_congr rfl fun qr hqr ↦ ?_
        change qr ∈ Finset.antidiagonal n at hqr; rw [Finset.mem_antidiagonal] at hqr
        have hrM : qr.2 < M := by omega
        rw [dite_eq_left hrM, eval_mul, eval_mul, eval_mul, eval_pow, eval_X,
          ← (hB (j, ⟨qr.2, hrM⟩)).2 x hx_eval, show 2 * n = 2 * qr.1 + 2 * qr.2 by omega,
          pow_add]; ring
      rw [hP_zero ⟨n, hn⟩, eval_zero] at hev_jet
      exact (mul_eq_zero.mp hev_jet).resolve_left (pow_ne_zero _ hx0)
    rw [shiftedArtinSchreierAuxPoly_eq_X_pow_mul (by omega) d] at hdvd_shift
    have h0 : IsCoprime (X - C x) (X - C 0) :=
      isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr hx0))
    exact (IsCoprime.pow (by simpa using h0)).dvd_of_dvd_mul_left hdvd_shift
  rw [hcard]
  exact (mul_card_le_natDegree_of_le_rootMultiplicity fun x hx ↦
    (le_rootMultiplicity_iff hW_ne).mpr (hdvd x hx)).trans
    (natDegree_artinSchreierAuxPoly_le (by omega) d a b hu_deg)

private lemma stepanov_even_fiber_upper_of_ge_four {E : Type*} [Field E] [Fintype E] (p m : ℕ)
    [Fact p.Prime] [CharP E p] (hcard : Fintype.card E = p ^ (2 * m)) (hm4 : 4 ≤ m) {a b : E}
    (hb : b ≠ 0) (c : E) {S : Finset E}
    (hS : ∀ x ∈ S, x ≠ 0 ∧ ExpChar.frobeniusTrace E p (2 * m) (a * x + b * x⁻¹) = c) :
    (S.card : ℝ) - (Fintype.card E : ℝ) / p ≤ 8 * (p : ℝ) ^ 2 * (p : ℝ) ^ m := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set q₀ := p ^ m; set Q := p ^ (2 * m); set L := p ^ (m - 1)
  set s := p ^ (2 * m - 1); set K := p ^ (2 * m - 2); set M := q₀ - 3 * p ^ 2
  have hp2_ge : 2 * p ≤ p ^ 2 := by nlinarith
  have hp4 : 4 * p ^ 2 ≤ p ^ 4 := by nlinarith [show 4 ≤ p ^ 2 by nlinarith]
  have hq₀ : 4 * p ^ 2 ≤ q₀ := hp4.trans (Nat.pow_le_pow_right (by omega) hm4)
  have hsub : 3 * p ^ 2 < q₀ := by nlinarith
  have h1 : p * L = q₀ := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h2 : p * s = Q := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h2' : p ^ 2 * K = Q := by rw [← pow_add, show 2 + (2 * m - 2) = 2 * m by omega]
  have h3 : q₀ * q₀ = Q := by rw [← pow_add, ← two_mul]
  have hMQ : M < Fintype.card E := by
    rw [hcard, ← h3]
    exact (by omega : M < q₀).trans_le (by simpa using Nat.mul_le_mul_left q₀ (by omega : 1 ≤ q₀))
  have hdim : M * (K + L + p + 2 * M) < p * L * K := by
    have hLp : L + p ≤ q₀ := by
      have : p ≤ p ^ 2 := by nlinarith
      nlinarith
    calc M * (K + L + p + 2 * M) = M * K + M * (L + p + 2 * M) := by ring
      _ < M * K + q₀ * (3 * q₀) := Nat.add_lt_add_left
          (Nat.mul_lt_mul_of_le_of_lt (by omega) (by omega) (by positivity)) _
      _ = M * K + 3 * p ^ 2 * K := by
          rw [show q₀ * (3 * q₀) = 3 * (q₀ * q₀) by ring, h3, ← h2']; ring
      _ = p * L * K := by rw [← add_mul, Nat.sub_add_cancel hsub.le, h1]
  have hKdeg : p * (K + 1) < Fintype.card E := by
    rw [hcard]
    have hpK : p * (p * K) = Q := by rw [← mul_assoc, ← sq, h2']
    have : p ^ 6 ≤ K := Nat.pow_le_pow_right (by omega) (by omega)
    have : 64 ≤ p ^ 6 := Nat.pow_le_pow_left hp2 6; nlinarith
  have hmul := card_mul_le_of_forall_frobeniusTrace_eq p (2 * m) hcard (by omega) hb c
    (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) hMQ hdim hKdeg hS
  rw [hcard] at hmul
  have hKs : K ≤ s := Nat.pow_le_pow_right (by omega) (by omega)
  have hrhs : p * ((L - 1) * Q + (2 * p - 1) * s + K) ≤ q₀ * Q + 2 * p * Q := by
    calc p * ((L - 1) * Q + (2 * p - 1) * s + K)
        ≤ p * (L * Q + ((2 * p - 1) * s + s)) := by rw [add_assoc]; gcongr; exact Nat.sub_le L 1
      _ = p * L * Q + 2 * p * (p * s) := by
          rw [show (2 * p - 1) * s + s = (2 * p - 1 + 1) * s by ring,
            Nat.sub_add_cancel (by omega)]; ring
      _ = q₀ * Q + 2 * p * Q := by rw [h1, h2]
  have hstep : M * (p * S.card) ≤ M * (Q + 8 * p ^ 3 * q₀) := by
    have h4p2 : 4 * p ^ 2 * Q ≤ M * (8 * p ^ 3 * q₀) := by
      have hp3 : 16 * p ^ 2 ≤ 8 * p ^ 3 := by
        rw [show 16 * p ^ 2 = (8 * 2) * p ^ 2 by ring, show 8 * p ^ 3 = (8 * p) * p ^ 2 by ring]
        exact Nat.mul_le_mul_right _ (by omega)
      calc 4 * p ^ 2 * Q = 4 * p ^ 2 * q₀ * q₀ := by rw [← h3]; ring
        _ ≤ 4 * p ^ 2 * q₀ * (4 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = M * (16 * p ^ 2 * q₀) := by ring
        _ ≤ M * (8 * p ^ 3 * q₀) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp3)
    have hMQ_le : q₀ * Q + 2 * p * Q ≤ M * Q + 4 * p ^ 2 * Q := by
      rw [← add_mul, ← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    calc M * (p * S.card) = p * (M * S.card) := by ring
      _ ≤ q₀ * Q + 2 * p * Q := (Nat.mul_le_mul_left p hmul).trans hrhs
      _ ≤ M * (Q + 8 * p ^ 3 * q₀) := by
          rw [mul_add]; exact hMQ_le.trans (Nat.add_le_add_left h4p2 _)
  have hp_sc : p * S.card ≤ Q + 8 * p ^ 3 * q₀ :=
    Nat.le_of_mul_le_mul_left hstep (Nat.sub_pos_of_lt hsub)
  have hreal : (p : ℝ) * (S.card : ℝ) ≤ (p : ℝ) ^ (2 * m) + 8 * (p : ℝ) ^ 3 * (p : ℝ) ^ m := by
    exact_mod_cast hp_sc
  have hp_pos : (0 : ℝ) < p := by positivity
  have hdiv := div_le_div_of_nonneg_right hreal hp_pos.le
  rw [mul_div_cancel_left₀ _ hp_pos.ne', add_div] at hdiv
  have hpow3 : 8 * (p : ℝ) ^ 3 * (p : ℝ) ^ m / p = 8 * (p : ℝ) ^ 2 * (p : ℝ) ^ m := by field_simp
  rw [hcard, Nat.cast_pow]; linarith

private lemma sqrt_card_even_eq {E : Type*} [Fintype E] {p m : ℕ}
    (hcard : Fintype.card E = p ^ (2 * m)) :
    Real.sqrt (Fintype.card E : ℝ) = (p : ℝ) ^ m := by
  rw [hcard, Nat.cast_pow, two_mul, pow_add, ← sq, Real.sqrt_sq (by positivity)]

private lemma pow_two_mul_le_eight_mul_pow_three {p m : ℕ} (hp2 : 2 ≤ p) (hm4 : m < 4) :
    (p : ℝ) ^ (2 * m) ≤ 8 * (p : ℝ) ^ 3 * (p : ℝ) ^ m := by
  have hq₀_le : (p : ℝ) ^ m ≤ (p : ℝ) ^ 3 :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by omega)
  calc (p : ℝ) ^ (2 * m) = (p : ℝ) ^ m * (p : ℝ) ^ m := by rw [two_mul, pow_add]
    _ ≤ (p : ℝ) ^ 3 * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right hq₀_le (by positivity)
    _ ≤ 8 * (p : ℝ) ^ 3 * (p : ℝ) ^ m := by
        have : 0 ≤ (p : ℝ) ^ 3 * (p : ℝ) ^ m := by positivity
        linarith

/-- Over an even-degree finite field $E$ of prime characteristic $p$ and cardinality
$|E| = p^{2 m}$ if $b \neq 0$, then any subset $S \subseteq E$ of nonzero elements on
which $\mathrm{Tr}_{p, 2 m}(a x + b x^{-1}) = c$ satisfies
$|S| \le |E| / p + 8 p^3 \sqrt{|E|}$. -/
theorem card_le_of_forall_frobeniusTrace_eq_even {E : Type*} [Field E] [Fintype E] (p m : ℕ)
    [Fact p.Prime] [CharP E p] (hcard : Fintype.card E = p ^ (2 * m)) {a b : E}
    (hb : b ≠ 0) (c : E) {S : Finset E}
    (hS : ∀ x ∈ S, x ≠ 0 ∧ ExpChar.frobeniusTrace E p (2 * m) (a * x + b * x⁻¹) = c) :
    (S.card : ℝ) ≤ (Fintype.card E : ℝ) / p + 8 * (p : ℝ) ^ 3 * Real.sqrt (Fintype.card E) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [sqrt_card_even_eq hcard]
  by_cases hm4 : m < 4
  · rw [hcard, Nat.cast_pow]
    have hSc : (S.card : ℝ) ≤ (p : ℝ) ^ (2 * m) := by
      exact_mod_cast (by rw [← hcard]; exact S.card_le_univ : S.card ≤ p ^ (2 * m))
    have := pow_two_mul_le_eight_mul_pow_three hp2 hm4
    have : 0 ≤ (p : ℝ) ^ (2 * m) / p := by positivity
    linarith
  · have hup := stepanov_even_fiber_upper_of_ge_four p m hcard (not_lt.mp hm4) hb c hS
    have hp_real : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have : 8 * (p : ℝ) ^ 2 * (p : ℝ) ^ m ≤ 8 * (p : ℝ) ^ 3 * (p : ℝ) ^ m := by
      have := le_mul_of_one_le_right (by positivity : 0 ≤ 8 * (p : ℝ) ^ 2 * (p : ℝ) ^ m)
        (by linarith : (1 : ℝ) ≤ p)
      linarith [show 8 * (p : ℝ) ^ 2 * (p : ℝ) ^ m * p = 8 * (p : ℝ) ^ 3 * (p : ℝ) ^ m by ring]
    linarith

/-- Over an even-degree finite field $E$ of prime characteristic $p$ and cardinality
$|E| = p^{2 m}$ if $b \neq 0$, the Frobenius-trace fiber
$\{x \in E : x \neq 0 \wedge \mathrm{Tr}_{p, 2 m}(a x + b x^{-1}) = c\}$ has cardinality at most
$|E| / p + 8 p^3 \sqrt{|E|}$. -/
theorem card_filter_frobeniusTrace_le {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p m : ℕ) [Fact p.Prime] [CharP E p] (hcard : Fintype.card E = p ^ (2 * m))
    (a : E) {b : E} (hb : b ≠ 0) (c : E) :
    ((Finset.univ.filter fun x : E ↦
        x ≠ 0 ∧ ExpChar.frobeniusTrace E p (2 * m) (a * x + b * x⁻¹) = c).card : ℝ) ≤
      (Fintype.card E : ℝ) / p + 8 * (p : ℝ) ^ 3 * Real.sqrt (Fintype.card E) :=
  card_le_of_forall_frobeniusTrace_eq_even p m hcard hb c fun _ hx ↦ (Finset.mem_filter.mp hx).2

private lemma sum_card_filter_frobeniusTrace_eq {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p d : ℕ) [Fact p.Prime] [CharP E p] (hcard : Fintype.card E = p ^ d) (a b : E) :
    ∑ c : ZMod p,
      (Finset.univ.filter fun x : E ↦ x ≠ 0 ∧
        ExpChar.frobeniusTrace E p d (a * x + b * x⁻¹) = ZMod.castHom dvd_rfl E c).card =
      Fintype.card E - 1 := by
  have hmem (x : E) : ∃ c : ZMod p,
      ExpChar.frobeniusTrace E p d (a * x + b * x⁻¹) = ZMod.castHom dvd_rfl E c := by
    have hm : ExpChar.frobeniusTrace E p d (a * x + b * x⁻¹) ∈ (ZMod.castHom dvd_rfl E).range := by
      rw [← ExpChar.frobeniusFixedSubring_one_eq_range_castHom,
        ← TauCeti.toSubring_frobeniusFixedSubfield, Subfield.mem_toSubring]
      exact ExpChar.frobeniusTrace_mem_frobeniusFixedSubfield p hcard _
    obtain ⟨c, hc⟩ := hm; exact ⟨c, hc.symm⟩
  have hbi : (Finset.univ.filter fun x : E ↦ x ≠ 0).card = Fintype.card E - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  rw [← hbi, ← Finset.card_biUnion]
  · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun ⟨_, hx0, _⟩ ↦ hx0, fun hx0 ↦ let ⟨c, hc⟩ := hmem x; ⟨c, hx0, hc⟩⟩
  · intro c₁ _ c₂ _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦
      hne (ZMod.castHom_injective E (h₁.2.symm.trans h₂.2))

/-- **Two-sided Stepanov trace-fiber bound over even extensions**: over a finite field $E$ of
prime characteristic $p$ and cardinality $Q = |E| = p^{2 m}$ if $b \neq 0$, then for
every $c \in \mathbb{Z}/p\mathbb{Z}$ the trace fiber
$S_c = \{x \in E : x \neq 0 \wedge \mathrm{Tr}_{p, 2 m}(a x + b x^{-1}) = c\}$ satisfies
$||S_c| - Q / p| \le 8 p^3 \sqrt{Q}$. -/
theorem abs_card_filter_frobeniusTrace_sub_le {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p m : ℕ) [Fact p.Prime] [CharP E p] (hcard : Fintype.card E = p ^ (2 * m))
    {a b : E} (hb : b ≠ 0) (c : ZMod p) :
    |((Finset.univ.filter fun x : E ↦ x ≠ 0 ∧
        ExpChar.frobeniusTrace E p (2 * m) (a * x + b * x⁻¹) =
          ZMod.castHom dvd_rfl E c).card : ℝ) - (Fintype.card E : ℝ) / p| ≤
      8 * (p : ℝ) ^ 3 * Real.sqrt (Fintype.card E) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set f : ZMod p → ℕ := fun c' ↦ (Finset.univ.filter fun x : E ↦ x ≠ 0 ∧
    ExpChar.frobeniusTrace E p (2 * m) (a * x + b * x⁻¹) = ZMod.castHom dvd_rfl E c').card
  change |(f c : ℝ) - (Fintype.card E : ℝ) / p| ≤ 8 * (p : ℝ) ^ 3 * Real.sqrt (Fintype.card E)
  by_cases hm4 : m < 4
  · rw [sqrt_card_even_eq hcard, hcard, Nat.cast_pow, abs_le]
    have hf_le : (f c : ℝ) ≤ (p : ℝ) ^ (2 * m) := by
      exact_mod_cast (hcard ▸ (Finset.univ.filter _).card_le_univ : f c ≤ p ^ (2 * m))
    have := Nat.cast_nonneg (α := ℝ) (f c)
    have : (0 : ℝ) ≤ (p : ℝ) ^ (2 * m) / p := by positivity
    have := div_le_self (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (2 * m))
      (by exact_mod_cast (by omega : 1 ≤ p) : (1 : ℝ) ≤ p)
    have := pow_two_mul_le_eight_mul_pow_three hp2 hm4
    exact ⟨by linarith, by linarith⟩
  · push Not at hm4
    set Q := Fintype.card E; set S := Real.sqrt (Q : ℝ)
    have hp_real : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have hp_pos : (0 : ℝ) < p := by positivity
    have hS_eq : S = (p : ℝ) ^ m := sqrt_card_even_eq hcard
    have hS_ge : (1 : ℝ) ≤ S := by rw [hS_eq]; exact one_le_pow₀ (by linarith)
    have hup (c' : ZMod p) : (f c' : ℝ) - (Q : ℝ) / p ≤ 8 * (p : ℝ) ^ 2 * S := by
      rw [hS_eq]
      exact stepanov_even_fiber_upper_of_ge_four p m hcard hm4 hb (ZMod.castHom dvd_rfl E c')
        fun _ hx ↦ (Finset.mem_filter.mp hx).2
    rw [abs_le]; refine ⟨?_, ?_⟩
    · have hsum_nat := sum_card_filter_frobeniusTrace_eq p (2 * m) hcard a b
      have hsumR : ∑ c' : ZMod p, (f c' : ℝ) = (Q : ℝ) - 1 := by
        have h1 : ((∑ c' : ZMod p, f c' : ℕ) : ℝ) = ((Q - 1 : ℕ) : ℝ) := by exact_mod_cast hsum_nat
        rwa [Nat.cast_sum, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h1
      have hsplit := Finset.add_sum_erase Finset.univ (fun c' : ZMod p ↦ (f c' : ℝ) - (Q : ℝ) / p)
        (Finset.mem_univ c)
      have htot : ∑ c' : ZMod p, ((f c' : ℝ) - (Q : ℝ) / p) = -1 := by
        rw [Finset.sum_sub_distrib, hsumR, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_div_cancel₀ _ hp_pos.ne']; ring
      rw [htot] at hsplit
      have herase : ∑ c' ∈ Finset.univ.erase c, ((f c' : ℝ) - (Q : ℝ) / p) ≤
          ((p : ℝ) - 1) * (8 * (p : ℝ) ^ 2 * S) := by
        refine (Finset.sum_le_sum fun c' _ ↦ hup c').trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ c),
          Finset.card_univ, ZMod.card, Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]
      have hp_sq : (1 : ℝ) ≤ 8 * (p : ℝ) ^ 2 * S := by
        have : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
        nlinarith
      have : ((p : ℝ) - 1) * (8 * (p : ℝ) ^ 2 * S) + 1 ≤ 8 * (p : ℝ) ^ 3 * S := by
        linarith [show ((p : ℝ) - 1) * (8 * (p : ℝ) ^ 2 * S) =
          8 * (p : ℝ) ^ 3 * S - 8 * (p : ℝ) ^ 2 * S by ring]
      linarith
    · calc (f c : ℝ) - (Q : ℝ) / p ≤ 8 * (p : ℝ) ^ 2 * S := hup c
        _ ≤ 8 * (p : ℝ) ^ 2 * S * p := le_mul_of_one_le_right (by positivity) (by linarith)
        _ = 8 * (p : ℝ) ^ 3 * S := by ring

private lemma sum_units_eq_sum_filter_ne_zero {E M : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Fintype Eˣ] [AddCommMonoid M] (g : E → M) :
    ∑ u : Eˣ, g (u : E) = ∑ x ∈ Finset.univ.filter (fun x : E ↦ x ≠ 0), g x := by
  rw [Fintype.sum_equiv unitsEquivNeZero (fun u : Eˣ ↦ g (u : E))
      (fun x : {x : E // x ≠ 0} ↦ g (x : E)) fun _ ↦ rfl,
    ← Finset.sum_subtype (Finset.univ.filter fun x : E ↦ x ≠ 0)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]

/-- Over an even-degree finite field $E$ of prime characteristic $p$ and cardinality
$|E| = p^{2 m}$ if $b \neq 0$ and a phase $\varphi : E \to \mathbb{C}$ factors through
a nontrivial additive character $\psi_0$ on $\mathbb{Z}/p\mathbb{Z}$ composed with
`ExpChar.frobeniusTrace E p (2 * m)`, then
$\|\sum_{u \in E^\times} \varphi(a u + b u^{-1})\| \le 8 p^4 \sqrt{|E|}$. -/
theorem norm_sum_units_of_factors_frobeniusTrace_le {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    (p m : ℕ) [Fact p.Prime] [CharP E p] (hcard : Fintype.card E = p ^ (2 * m))
    {a b : E} (hb : b ≠ 0) {φ : E → ℂ} {ψ₀ : AddChar (ZMod p) ℂ} (hψ₀ : ψ₀ ≠ 1)
    (hφ : ∀ x : E, ∃ c : ZMod p,
      ExpChar.frobeniusTrace E p (2 * m) x = ZMod.castHom dvd_rfl E c ∧ φ x = ψ₀ c) :
    ‖∑ u : Eˣ, φ (a * (u : E) + b * (↑u⁻¹ : E))‖ ≤
      8 * (p : ℝ) ^ 4 * Real.sqrt (Fintype.card E) := by
  classical
  set f : ZMod p → ℕ := fun c ↦ (Finset.univ.filter fun x : E ↦ x ≠ 0 ∧
    ExpChar.frobeniusTrace E p (2 * m) (a * x + b * x⁻¹) = ZMod.castHom dvd_rfl E c).card
  have hsum_units : ∑ u : Eˣ, φ (a * (u : E) + b * (↑u⁻¹ : E)) =
      ∑ x ∈ Finset.univ.filter (fun x : E ↦ x ≠ 0), φ (a * x + b * x⁻¹) := by
    simpa only [Units.val_inv_eq_inv_val] using
      sum_units_eq_sum_filter_ne_zero (fun x : E ↦ φ (a * x + b * x⁻¹))
  have hfiber : ∑ x ∈ Finset.univ.filter (fun x : E ↦ x ≠ 0), φ (a * x + b * x⁻¹) =
      ∑ c : ZMod p, (f c : ℂ) * ψ₀ c := by
    rw [show Finset.univ.filter (fun x : E ↦ x ≠ 0) = Finset.univ.biUnion fun c : ZMod p ↦
        Finset.univ.filter fun x : E ↦ x ≠ 0 ∧
          ExpChar.frobeniusTrace E p (2 * m) (a * x + b * x⁻¹) = ZMod.castHom dvd_rfl E c by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun hx0 ↦ let ⟨c, hc, _⟩ := hφ (a * x + b * x⁻¹); ⟨c, hx0, hc⟩,
        fun ⟨_, hx0, _⟩ ↦ hx0⟩, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_congr rfl fun x hx ↦ by
        obtain ⟨c', hc', hφx⟩ := hφ (a * x + b * x⁻¹); rw [hφx]
        exact congrArg ψ₀ (ZMod.castHom_injective E (hc'.symm.trans (Finset.mem_filter.mp hx).2.2)),
        Finset.sum_const, nsmul_eq_mul]
    · exact fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦
        hne (ZMod.castHom_injective E (h₁.2.symm.trans h₂.2))
  have hshift : ∑ c : ZMod p, (f c : ℂ) * ψ₀ c =
      ∑ c : ZMod p, (((f c : ℝ) - (Fintype.card E : ℝ) / p : ℝ) : ℂ) * ψ₀ c := by
    have hzero : ∑ c : ZMod p, (((Fintype.card E : ℝ) / p : ℝ) : ℂ) * ψ₀ c = 0 := by
      rw [← Finset.mul_sum, AddChar.sum_eq_zero_of_ne_one hψ₀, mul_zero]
    rw [← sub_zero (∑ c : ZMod p, (f c : ℂ) * ψ₀ c), ← hzero, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by push_cast; ring
  rw [hsum_units, hfiber, hshift]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ ↦ 8 * (p : ℝ) ^ 3 * Real.sqrt (Fintype.card E)) fun c _ ↦ ?_).trans ?_)
  · rw [norm_mul, ψ₀.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_card_filter_frobeniusTrace_sub_le p m hcard hb c
  · rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; exact le_of_eq (by ring)

private lemma exists_factors_frobeniusTrace_of_addChar_ne_one {E : Type*} [Field E] [Fintype E]
    (p d : ℕ) [Fact p.Prime] [CharP E p] (hcard : Fintype.card E = p ^ d)
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) :
    ∃ (ψ₀ : AddChar (ZMod p) ℂ) (l : E), ψ₀ ≠ 1 ∧ l ≠ 0 ∧
      ∀ x : E, ∃ c : ZMod p,
        ExpChar.frobeniusTrace E p d (l * x) = ZMod.castHom dvd_rfl E c ∧ ψ x = ψ₀ c := by
  let alg : Algebra (ZMod p) E := ZMod.algebra E p; let _ := alg
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero
  set ψ₀ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hprim.pow_eq_one
  have hψ₀_prim : ψ₀.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hprim
  have hψ₀_ne : ψ₀ ≠ 1 := (AddChar.zmod_char_ne_one_iff p _).mpr fun h1 ↦
    one_ne_zero ((hψ₀_prim.zmod_char_eq_one_iff p 1).mp h1)
  set ψ_std : AddChar E ℂ := ψ₀.compAddMonoidHom (Algebra.trace (ZMod p) E).toAddMonoidHom
  have hstd_ne : ψ_std ≠ 1 := by
    have htr := (traceForm_nondegenerate (ZMod p) E).1 (1 : E)
    obtain ⟨y, hy⟩ : ∃ y : E, Algebra.trace (ZMod p) E y ≠ 0 := by
      by_contra! hall
      exact one_ne_zero (htr fun y ↦ by simpa [Algebra.traceForm_apply] using hall y)
    exact AddChar.ne_one_iff.mpr ⟨y, fun h1 ↦ hy ((hψ₀_prim.zmod_char_eq_one_iff p _).mp h1)⟩
  obtain ⟨l, hl⟩ := ((Fintype.bijective_iff_injective_and_card ψ_std.mulShift).mpr
    ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hstd_ne),
      (AddChar.card_eq (α := E)).symm⟩).2 ψ
  have hl_ne : l ≠ 0 := by rintro rfl; exact hψ (by rw [← hl, AddChar.mulShift_zero])
  have hfinrank : Module.finrank (ZMod p) E = d := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := E)
    rw [hcard, ZMod.card] at hc; exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hc.symm
  refine ⟨ψ₀, l, hψ₀_ne, hl_ne, fun x ↦ ⟨Algebra.trace (ZMod p) E (l * x), ?_, ?_⟩⟩
  · have htr_eq := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) E (l * x)
    rw [hfinrank, Nat.card_zmod, ← ExpChar.frobeniusTrace_apply] at htr_eq
    rw [Subsingleton.elim (algebraMap (ZMod p) E) (ZMod.castHom dvd_rfl E)] at htr_eq
    exact htr_eq.symm
  · rw [← hl, AddChar.mulShift_apply]; rfl

/-- **Stepanov's Kloosterman sum bound over even-degree finite fields**: for every finite field $E$
of prime characteristic $p$ and cardinality $|E| = p^{2 m}$ every nontrivial additive
character $\psi : E \to \mathbb{C}^\times$, and every $(a, b) \neq (0, 0)$ in $E \times E$,
$\|\sum_{u \in E^\times} \psi(a u + b u^{-1})\| \le 8 p^4 \sqrt{|E|}$. -/
theorem norm_sum_kloosterman_addChar_even_le {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    (p m : ℕ) [Fact p.Prime] [CharP E p] (hcard : Fintype.card E = p ^ (2 * m))
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) {a b : E} (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖∑ u : Eˣ, ψ (a * (u : E) + b * (↑u⁻¹ : E))‖ ≤
      8 * (p : ℝ) ^ 4 * Real.sqrt (Fintype.card E) := by
  have hwlog {a' b' : E} (hb' : b' ≠ 0) :
      ‖∑ u : Eˣ, ψ (a' * (u : E) + b' * (↑u⁻¹ : E))‖ ≤
        8 * (p : ℝ) ^ 4 * Real.sqrt (Fintype.card E) := by
    obtain ⟨ψ₀, l, hψ₀, hl, hfac⟩ :=
      exists_factors_frobeniusTrace_of_addChar_ne_one p (2 * m) hcard hψ
    rw [show (∑ u : Eˣ, ψ (a' * (u : E) + b' * (↑u⁻¹ : E))) =
        ∑ u : Eˣ, (fun z ↦ ψ (l⁻¹ * z)) ((l * a') * (u : E) + (l * b') * (↑u⁻¹ : E)) from
      Finset.sum_congr rfl fun u _ ↦ congrArg ψ (by
        linear_combination -(a' * (u : E) + b' * (↑u⁻¹ : E)) * inv_mul_cancel₀ hl)]
    refine norm_sum_units_of_factors_frobeniusTrace_le p m hcard
      (a := l * a') (b := l * b') (mul_ne_zero hl hb') (φ := fun z ↦ ψ (l⁻¹ * z)) hψ₀ fun x ↦ ?_
    obtain ⟨c, hc, hψx⟩ := hfac (l⁻¹ * x); rw [mul_inv_cancel_left₀ hl] at hc; exact ⟨c, hc, hψx⟩
  rcases eq_or_ne b 0 with rfl | hb
  · rw [show (∑ u : Eˣ, ψ (a * (u : E) + 0 * (↑u⁻¹ : E))) =
        ∑ u : Eˣ, ψ (0 * (u : E) + a * (↑u⁻¹ : E)) from
        Fintype.sum_equiv (Equiv.inv Eˣ) _ _ fun u ↦ by simp [Equiv.inv_apply]]
    exact hwlog (hab.resolve_right (not_not.mpr rfl))
  · exact hwlog hb

/-- Punctured-field formulation of `FiniteField.norm_sum_kloosterman_addChar_even_le` over
`Finset.univ.filter (· ≠ 0)`. -/
theorem norm_sum_filter_ne_zero_kloosterman_addChar_even_le {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] (p m : ℕ) [Fact p.Prime] [CharP E p] (hcard : Fintype.card E = p ^ (2 * m))
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) {a b : E} (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖∑ x ∈ Finset.univ.filter (fun x : E ↦ x ≠ 0), ψ (a * x + b * x⁻¹)‖ ≤
      8 * (p : ℝ) ^ 4 * Real.sqrt (Fintype.card E) := by
  classical
  have h := (sum_units_eq_sum_filter_ne_zero (fun x : E ↦ ψ (a * x + b * x⁻¹))).symm
  rw [Finset.filter_congr_decidable] at h
  rw [show ∑ x ∈ Finset.univ.filter (fun x : E ↦ x ≠ 0), ψ (a * x + b * x⁻¹) =
      ∑ u : Eˣ, ψ (a * (u : E) + b * (↑u⁻¹ : E)) by simpa only [Units.val_inv_eq_inv_val] using h]
  exact norm_sum_kloosterman_addChar_even_le p m hcard hψ hab

/-- Concrete `[Nontrivial]` non-vacuity witness in characteristic $2$: there exists a finite field
$E$ of characteristic $2$ and cardinality $2^{2 \cdot 1} = 4$ together with a nontrivial complex
additive character $\psi$ on $E$ whose Kloosterman sum at $(1, 0)$ has norm $1 > 0$ and satisfies
the even-extension Stepanov bound. -/
theorem exists_even_char_two_kloosterman_addChar_ne_zero :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fintype Eˣ) (_ : CharP E 2)
      (ψ : AddChar E ℂ),
      Fintype.card E = 2 ^ (2 * 1) ∧ ψ ≠ 1 ∧
      ‖∑ u : Eˣ, ψ (1 * (u : E) + 0 * (↑u⁻¹ : E))‖ = 1 ∧
      ‖∑ u : Eˣ, ψ (1 * (u : E) + 0 * (↑u⁻¹ : E))‖ ≤
        8 * (2 : ℝ) ^ 4 * Real.sqrt (Fintype.card E) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Irreducible (X ^ 2 - X - C (1 : ZMod 2))) :=
    ⟨TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C 2 fun w ↦ by
      rw [ZMod.pow_card, sub_self]; exact zero_ne_one⟩
  let E := AdjoinRoot (X ^ 2 - X - C (1 : ZMod 2))
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hmon : (X ^ 2 - X - C (1 : ZMod 2)).Monic := by
    convert monic_X_pow_sub (p := (X + C (1 : ZMod 2) : (ZMod 2)[X])) (n := 2)
      (by rw [degree_X_add_C]; decide) using 1; ring
  let pb := AdjoinRoot.powerBasis' hmon
  have : Finite E := pb.basis.equivFun.symm.finite_iff.mp inferInstance
  let fE : Fintype E := Fintype.ofFinite E; let fEu : Fintype Eˣ := Fintype.ofFinite Eˣ
  have hcard : Fintype.card E = 2 ^ (2 * 1) := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
    rwa [ZMod.card, pb.finrank, AdjoinRoot.powerBasis'_dim, natDegree_sub_C,
      natDegree_X_pow_sub_X (by decide)] at hc
  obtain ⟨ψ, hψ1⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero (α := E))
  have hψ : ψ ≠ 1 := AddChar.ne_one_iff.mpr ⟨1, hψ1⟩
  refine ⟨E, inferInstance, fE, fEu, hchar, ψ, hcard, hψ, ?_,
    norm_sum_kloosterman_addChar_even_le 2 1 hcard hψ (Or.inl one_ne_zero)⟩
  simp only [one_mul, zero_mul, add_zero]
  rw [sum_units_eq_sum_filter_ne_zero ψ, Finset.filter_ne']
  have htot : ∑ x : E, ψ x = 0 := AddChar.sum_eq_zero_of_ne_one hψ
  have hsplit := Finset.add_sum_erase Finset.univ ψ (Finset.mem_univ (0 : E))
  rw [htot, ψ.map_zero_eq_one] at hsplit
  rw [eq_neg_of_add_eq_zero_right hsplit, norm_neg, norm_one]
end StepanovEvenExtensionBounds

end FiniteField
