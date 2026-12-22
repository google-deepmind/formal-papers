module

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.NumberTheory.LehmerSequence.LucasBridge
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Lucas Sequences Modulo Odd Primes, Rank of Appearance, and Somer's Criterion

This module develops the arithmetic of two-parameter Lucas sequences $(U_n(P, Q))$ and
$(V_n(P, Q))$ modulo odd primes $p \nmid Q$ without coprimality or non-degeneracy assumptions:

1. **Odd-index binomial expansions and prime-index congruences**: over any commutative ring $R$,
   the scaled odd-index expansions $2^{2s} U_{2s + 1}(P, Q)$ and $2^{2s} V_{2s + 1}(P, Q)$ in terms
   of $P$ and $D = P^2 - 4 Q$; specialization to commutative rings of prime characteristic
   $p \ne 2$, yielding $U_p(P, Q) = (P^2 - 4 Q)^{(p - 1) / 2}$ and $V_p(P, Q) = P^p$; and integer
   and $\mathrm{ZMod}\, p$ congruences involving the Legendre symbol and quadratic character.
2. **Rank of appearance and Carmichael--Lehmer divisibility without coprimality**: vanishing of
   $U_{p - \varepsilon}(P, Q)$ modulo $p$ when $p \nmid Q$ (where
   $\varepsilon = \left(\frac{P^2 - 4 Q}{p}\right)$), lower bound $r(p) \ge 2$, the divisibility
   equivalence $p \mid U_m(P, Q) \iff r(p) \mid m$ for all $m \in \mathbb{N}$ via Cassini--Simson
   and shifted addition (without assuming $\gcd(P, Q) = 1$ or non-degeneracy), and the rank
   relations $r(p) \mid p - \varepsilon$, $p \mid D \implies r(p) = p$, and
   $p \mid P \implies r(p) = 2$.
3. **Somer's parity criterion**: when $p \nmid Q$ and $p \nmid D$, the cofactor
   $s(p) = (p - \varepsilon) / r(p)$ is even if and only if $\left(\frac{Q}{p}\right) = 1$.
4. **Concrete and sharpness witnesses**: degenerate and non-coprime positive witnesses
   ($(P, Q, p) = (1, 1, 5)$ and $(2, 2, 5)$), plus sharpness witnesses for $p \nmid D$ at
   $(2, 1, 5)$ and $p \nmid Q$ at $(1, 5, 5)$.

## Main declarations

* `PaperLib.LucasSequence.two_pow_mul_lucasU_odd`, `PaperLib.LucasSequence.two_pow_mul_lucasV_odd`,
  `PaperLib.LucasSequence.lucasU_prime_charP`, `PaperLib.LucasSequence.lucasV_prime_charP`,
  `PaperLib.LucasSequence.lucasU_prime_zmod'`, `PaperLib.LucasSequence.lucasV_prime_zmod'`,
  `PaperLib.LucasSequence.lucasU_prime_zmod`, `PaperLib.LucasSequence.lucasV_prime_zmod`,
  `PaperLib.LucasSequence.int_dvd_lucasU_prime_sub_legendreSym`,
  `PaperLib.LucasSequence.int_dvd_lucasV_prime_sub`.
* `PaperLib.LucasSequence.lucasU_sub_quadraticChar_eq_zero_zmod`,
  `PaperLib.LucasSequence.int_dvd_lucasU_sub_legendreSym`,
  `PaperLib.LucasSequence.two_le_lucasRank_of_prime_not_dvd_Q`,
  `PaperLib.LucasSequence.zmod_lucasU_eq_zero_iff_lucasRank_dvd`,
  `PaperLib.LucasSequence.dvd_lucasSeqInt_iff_lucasRank_dvd`,
  `PaperLib.LucasSequence.int_dvd_lucasU_iff_lucasRank_dvd`,
  `PaperLib.LucasSequence.lucasRank_dvd_sub_legendreSym`,
  `PaperLib.LucasSequence.lucasRank_eq_self_of_dvd_disc`,
  `PaperLib.LucasSequence.lucasRank_eq_two_of_dvd_P`.
* `PaperLib.LucasSequence.two_dvd_sub_legendreSym_div_lucasRank_iff`.
* `PaperLib.LucasSequence.lucasRank_one_one_five`, `PaperLib.LucasSequence.lucasRank_two_two_five`,
  `PaperLib.LucasSequence.not_two_dvd_sub_legendreSym_div_lucasRank_two_one_five`,
  `PaperLib.LucasSequence.lucasRank_one_five_five_eq_zero`.

## References

* Futa Matsumoto, *Relationship between Vieta-Lucas polynomials and Lucas sequences*,
  arXiv:2212.07690 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.LucasSequence

open LinearRecurrence

section PrimeIndexCongruences

private lemma add_sub_pow_two_mul_add_one {R : Type*} [CommRing R] (A B : R) (s : ℕ) :
    ((A + B) ^ (2 * s + 1) + (A - B) ^ (2 * s + 1) =
      2 * ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j) : R) * A ^ (2 * (s - j) + 1) * B ^ (2 * j)) ∧
    ((A + B) ^ (2 * s + 1) - (A - B) ^ (2 * s + 1) =
      2 * B * ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j + 1) : R) * A ^ (2 * (s - j)) * B ^ (2 * j)) := by
  have hstep : ∀ sgn : R,
      (A + B) ^ (2 * s + 1) + sgn * (A - B) ^ (2 * s + 1) =
        ∑ j ∈ Finset.range (s + 1),
          ((1 + sgn) * ((2 * s + 1).choose (2 * j) : R) * A ^ (2 * (s - j) + 1) * B ^ (2 * j) +
            (1 - sgn) * ((2 * s + 1).choose (2 * j + 1) : R) *
              A ^ (2 * (s - j)) * B ^ (2 * j + 1)) := by
    intro sgn
    have heq : A - B = A + -B := sub_eq_add_neg A B
    rw [heq, add_comm A B, add_comm A (-B), add_pow B A (2 * s + 1), add_pow (-B) A (2 * s + 1),
      Finset.mul_sum, ← Finset.sum_add_distrib, show 2 * s + 1 + 1 = 2 * (s + 1) by omega,
      Finset.sum_range_mul_eq_sum_sum _ 2 (s + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt : j < s + 1 := Finset.mem_range.mp hj
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    rw [(even_two_mul j).neg_pow B, ((even_two_mul j).add_one).neg_pow B,
      show 2 * s + 1 - 2 * j = 2 * (s - j) + 1 by omega,
      show 2 * s + 1 - (2 * j + 1) = 2 * (s - j) by omega]
    ring
  refine ⟨?_, ?_⟩
  · have h := hstep 1
    simp only [one_mul, one_add_one_eq_two, sub_self, zero_mul, add_zero] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · have h := hstep (-1)
    rw [neg_one_mul, ← sub_eq_add_neg, add_neg_cancel] at h
    simp only [zero_mul, zero_add, sub_neg_eq_add, one_add_one_eq_two] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

private noncomputable def evalPQ {R : Type*} [CommRing R] (P Q : R) :
    Polynomial (Polynomial ℤ) →+* R :=
  (Polynomial.evalRingHom Q).comp
    (Polynomial.mapRingHom (Polynomial.eval₂RingHom (Int.castRingHom R) P))

private lemma evalPQ_C_X {R : Type*} [CommRing R] (P Q : R) :
    evalPQ P Q (Polynomial.C Polynomial.X) = P := by
  simp [evalPQ]

private lemma evalPQ_X {R : Type*} [CommRing R] (P Q : R) :
    evalPQ P Q Polynomial.X = Q := by
  simp [evalPQ]

private lemma evalPQ_eq_zero_of_eval_add_mul (F : Polynomial (Polynomial ℤ))
    (hF : ∀ α β : ℤ, α ≠ β → evalPQ (α + β) (α * β) F = 0)
    {R : Type*} [CommRing R] (P Q : R) : evalPQ P Q F = 0 := by
  classical
  have hmap : ∀ p : ℤ, F.map (Polynomial.eval₂RingHom (Int.castRingHom ℤ) p) = 0 := by
    intro p
    by_contra hg
    set g : Polynomial ℤ := F.map (Polynomial.eval₂RingHom (Int.castRingHom ℤ) p)
    set B : ℕ := g.roots.toFinset.sup Int.natAbs
    set k : ℤ := ((p.natAbs + B + 1 : ℕ) : ℤ)
    have hne : k ≠ p - k := by omega
    have hroot : g.eval (k * (p - k)) = 0 := by
      simpa [g, evalPQ] using hF k (p - k) hne
    have hmem : k * (p - k) ∈ g.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr hroot)
    have hle : (k * (p - k)).natAbs ≤ B := Finset.le_sup hmem
    have hkp : 1 ≤ (p - k).natAbs := by omega
    have hge : B + 1 ≤ (k * (p - k)).natAbs := by
      rw [Int.natAbs_mul]
      calc B + 1 ≤ p.natAbs + B + 1 := by omega
        _ = k.natAbs := (Int.natAbs_natCast _).symm
        _ ≤ k.natAbs * (p - k).natAbs := Nat.le_mul_of_pos_right _ hkp
    omega
  have hF0 : F = 0 := by
    refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun j ↦ ?_)
    simp only [Polynomial.coeff_zero]
    by_contra hcj
    set c : Polynomial ℤ := F.coeff j
    set p : ℤ := ((c.roots.toFinset.sup Int.natAbs + 1 : ℕ) : ℤ)
    have hzero : c.eval p = 0 := by
      have hm := congrArg (fun q : Polynomial ℤ ↦ q.coeff j) (hmap p)
      simpa [c, Polynomial.coeff_map, Polynomial.eval₂_eq_eval_map, Polynomial.map_id] using hm
    have hmem : p ∈ c.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hcj).mpr hzero)
    have hle : p.natAbs ≤ c.roots.toFinset.sup Int.natAbs := Finset.le_sup hmem
    have hgt : c.roots.toFinset.sup Int.natAbs + 1 = p.natAbs := (Int.natAbs_natCast _).symm
    omega
  rw [hF0, map_zero]

/-- Odd-index binomial expansion for `LinearRecurrence.lucasU` over any commutative ring $R$:
$2^{2s} U_{2s + 1}(P, Q) = \sum_{j = 0}^s \binom{2s + 1}{2j + 1} P^{2(s - j)} (P^2 - 4 Q)^j$. -/
theorem two_pow_mul_lucasU_odd {R : Type*} [CommRing R] (P Q : R) (s : ℕ) :
    (2 : R) ^ (2 * s) * lucasU P Q (2 * s + 1) =
      ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j + 1) : R) * P ^ (2 * (s - j)) * (P ^ 2 - 4 * Q) ^ j := by
  let P₀ : Polynomial (Polynomial ℤ) := Polynomial.C Polynomial.X
  let Q₀ : Polynomial (Polynomial ℤ) := Polynomial.X
  let F : Polynomial (Polynomial ℤ) :=
    (2 : Polynomial (Polynomial ℤ)) ^ (2 * s) * lucasU P₀ Q₀ (2 * s + 1) -
      ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j + 1) : Polynomial (Polynomial ℤ)) *
          P₀ ^ (2 * (s - j)) * (P₀ ^ 2 - 4 * Q₀) ^ j
  have hF : ∀ α β : ℤ, α ≠ β → evalPQ (α + β) (α * β) F = 0 := by
    intro α β hne
    have heval : evalPQ (α + β) (α * β) F =
        (2 : ℤ) ^ (2 * s) * lucasU (α + β) (α * β) (2 * s + 1) -
          ∑ j ∈ Finset.range (s + 1),
            ((2 * s + 1).choose (2 * j + 1) : ℤ) * (α + β) ^ (2 * (s - j)) *
              ((α + β) ^ 2 - 4 * (α * β)) ^ j := by
      simp only [F, map_sub, map_mul, map_pow, map_ofNat, map_lucasU, map_sum, map_natCast,
        evalPQ_C_X, evalPQ_X, P₀, Q₀]
    rw [heval, sub_eq_zero]
    have hbin := (add_sub_pow_two_mul_add_one (α + β) (α - β) s).2
    have h2a : (α + β) + (α - β) = 2 * α := by ring
    have h2b : (α + β) - (α - β) = 2 * β := by ring
    have hdisc : (α + β) ^ 2 - 4 * (α * β) = (α - β) ^ 2 := by ring
    rw [h2a, h2b, mul_pow, mul_pow] at hbin
    refine mul_left_cancel₀ (mul_ne_zero (by decide : (2 : ℤ) ≠ 0) (sub_ne_zero.mpr hne)) ?_
    calc (2 * (α - β)) * ((2 : ℤ) ^ (2 * s) * lucasU (α + β) (α * β) (2 * s + 1))
      _ = (2 : ℤ) ^ (2 * s + 1) * ((α - β) * lucasU (α + β) (α * β) (2 * s + 1)) := by
          rw [pow_succ]; ring
      _ = (2 : ℤ) ^ (2 * s + 1) * α ^ (2 * s + 1) -
            (2 : ℤ) ^ (2 * s + 1) * β ^ (2 * s + 1) := by
          rw [sub_mul_lucasU_eq_sub_pow]; ring
      _ = (2 * (α - β)) * ∑ j ∈ Finset.range (s + 1),
            ((2 * s + 1).choose (2 * j + 1) : ℤ) * (α + β) ^ (2 * (s - j)) *
              ((α + β) ^ 2 - 4 * (α * β)) ^ j := by
          rw [hbin, hdisc]
          refine congrArg ((2 * (α - β)) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [← pow_mul (α - β) 2 j, mul_comm 2 j]
  have hzero := evalPQ_eq_zero_of_eval_add_mul F hF P Q
  simpa only [F, map_sub, map_mul, map_pow, map_ofNat, map_lucasU, map_sum, map_natCast,
    evalPQ_C_X, evalPQ_X, sub_eq_zero, P₀, Q₀] using hzero

/-- Odd-index binomial expansion for `LinearRecurrence.lucasV` over any commutative ring $R$:
$2^{2s} V_{2s + 1}(P, Q) = \sum_{j = 0}^s \binom{2s + 1}{2j} P^{2(s - j) + 1} (P^2 - 4 Q)^j$. -/
theorem two_pow_mul_lucasV_odd {R : Type*} [CommRing R] (P Q : R) (s : ℕ) :
    (2 : R) ^ (2 * s) * lucasV P Q (2 * s + 1) =
      ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j) : R) * P ^ (2 * (s - j) + 1) * (P ^ 2 - 4 * Q) ^ j := by
  let P₀ : Polynomial (Polynomial ℤ) := Polynomial.C Polynomial.X
  let Q₀ : Polynomial (Polynomial ℤ) := Polynomial.X
  let F : Polynomial (Polynomial ℤ) :=
    (2 : Polynomial (Polynomial ℤ)) ^ (2 * s) * lucasV P₀ Q₀ (2 * s + 1) -
      ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j) : Polynomial (Polynomial ℤ)) *
          P₀ ^ (2 * (s - j) + 1) * (P₀ ^ 2 - 4 * Q₀) ^ j
  have hF : ∀ α β : ℤ, α ≠ β → evalPQ (α + β) (α * β) F = 0 := by
    intro α β _
    have heval : evalPQ (α + β) (α * β) F =
        (2 : ℤ) ^ (2 * s) * lucasV (α + β) (α * β) (2 * s + 1) -
          ∑ j ∈ Finset.range (s + 1),
            ((2 * s + 1).choose (2 * j) : ℤ) * (α + β) ^ (2 * (s - j) + 1) *
              ((α + β) ^ 2 - 4 * (α * β)) ^ j := by
      simp only [F, map_sub, map_mul, map_pow, map_ofNat, map_lucasV, map_sum, map_natCast,
        evalPQ_C_X, evalPQ_X, P₀, Q₀]
    rw [heval, sub_eq_zero]
    have hbin := (add_sub_pow_two_mul_add_one (α + β) (α - β) s).1
    have h2a : (α + β) + (α - β) = 2 * α := by ring
    have h2b : (α + β) - (α - β) = 2 * β := by ring
    have hdisc : (α + β) ^ 2 - 4 * (α * β) = (α - β) ^ 2 := by ring
    rw [h2a, h2b, mul_pow, mul_pow] at hbin
    refine mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) ?_
    calc (2 : ℤ) * ((2 : ℤ) ^ (2 * s) * lucasV (α + β) (α * β) (2 * s + 1))
      _ = (2 : ℤ) ^ (2 * s + 1) * α ^ (2 * s + 1) +
            (2 : ℤ) ^ (2 * s + 1) * β ^ (2 * s + 1) := by
          rw [lucasV_eq_add_pow, pow_succ]; ring
      _ = (2 : ℤ) * ∑ j ∈ Finset.range (s + 1),
            ((2 * s + 1).choose (2 * j) : ℤ) * (α + β) ^ (2 * (s - j) + 1) *
              ((α + β) ^ 2 - 4 * (α * β)) ^ j := by
          rw [hbin, hdisc]
          refine congrArg ((2 : ℤ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [← pow_mul (α - β) 2 j, mul_comm 2 j]
  have hzero := evalPQ_eq_zero_of_eval_add_mul F hF P Q
  simpa only [F, map_sub, map_mul, map_pow, map_ofNat, map_lucasV, map_sum, map_natCast,
    evalPQ_C_X, evalPQ_X, sub_eq_zero, P₀, Q₀] using hzero

private lemma two_pow_sub_one_eq_one_of_charP {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) (hp_odd : p ≠ 2) [CharP R p] : (2 : R) ^ (p - 1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have hz : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne
  have hcast := congrArg (ZMod.castHom (dvd_refl p) R) hz
  simpa only [map_pow, map_ofNat, map_one] using hcast

/-- Prime-index evaluation of `LinearRecurrence.lucasU` in any commutative ring $R$ of odd
prime characteristic $p$: $U_p(P, Q) = (P^2 - 4 Q)^{(p - 1) / 2}$. -/
theorem lucasU_prime_charP {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    [CharP R p] (P Q : R) :
    lucasU P Q p = (P ^ 2 - 4 * Q) ^ ((p - 1) / 2) := by
  set s : ℕ := (p - 1) / 2
  have hp_eq : 2 * s + 1 = p := by obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp_odd; omega
  have hs2 : 2 * s = p - 1 := by omega
  have hbin := two_pow_mul_lucasU_odd P Q s
  rw [hp_eq, hs2, two_pow_sub_one_eq_one_of_charP hp hp_odd, one_mul, Finset.sum_range_succ] at hbin
  simp_rw [hp_eq] at hbin
  have hinit : ∑ j ∈ Finset.range s,
      ((p.choose (2 * j + 1) : ℕ) : R) * P ^ (2 * (s - j)) * (P ^ 2 - 4 * Q) ^ j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hlt : j < s := Finset.mem_range.mp hj
    have hdvd : p ∣ p.choose (2 * j + 1) := hp.dvd_choose_self (by omega) (by omega)
    rw [(CharP.cast_eq_zero_iff R p (p.choose (2 * j + 1))).mpr hdvd]
    ring
  rw [hinit, zero_add, Nat.choose_self, Nat.sub_self] at hbin
  simpa using hbin

/-- Prime-index evaluation of `LinearRecurrence.lucasV` in any commutative ring $R$ of odd
prime characteristic $p$: $V_p(P, Q) = P^p$. -/
theorem lucasV_prime_charP {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    [CharP R p] (P Q : R) :
    lucasV P Q p = P ^ p := by
  set s : ℕ := (p - 1) / 2
  have hp_eq : 2 * s + 1 = p := by obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp_odd; omega
  have hs2 : 2 * s = p - 1 := by omega
  have hbin := two_pow_mul_lucasV_odd P Q s
  rw [hp_eq, hs2, two_pow_sub_one_eq_one_of_charP hp hp_odd, one_mul,
    Finset.sum_range_succ'] at hbin
  have htail : ∑ j ∈ Finset.range s,
      ((p.choose (2 * (j + 1)) : ℕ) : R) * P ^ (2 * (s - (j + 1)) + 1) *
        (P ^ 2 - 4 * Q) ^ (j + 1) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hlt : j < s := Finset.mem_range.mp hj
    have hdvd : p ∣ p.choose (2 * (j + 1)) := hp.dvd_choose_self (by omega) (by omega)
    rw [(CharP.cast_eq_zero_iff R p (p.choose (2 * (j + 1)))).mpr hdvd]
    ring
  rw [htail, zero_add, mul_zero, Nat.choose_zero_right, Nat.sub_zero, hp_eq] at hbin
  simpa using hbin

/-- Prime-index evaluation of `LinearRecurrence.lucasU` over $\mathrm{ZMod}\, p$ for an odd
prime $p$:
$U_p(P, Q) = (\mathrm{quadraticChar}(\mathrm{ZMod}\, p)(P^2 - 4 Q) : \mathrm{ZMod}\, p)$. -/
theorem lucasU_prime_zmod' {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (P Q : ZMod p) :
    lucasU P Q p = (quadraticChar (ZMod p) (P ^ 2 - 4 * Q) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hdiv : (p - 1) / 2 = Fintype.card (ZMod p) / 2 := by
    rw [ZMod.card p]
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp_odd
    omega
  rw [lucasU_prime_charP hp hp_odd P Q, hdiv, quadraticChar_eq_pow_of_char_ne_two' hchar]

/-- Prime-index evaluation of `LinearRecurrence.lucasV` over $\mathrm{ZMod}\, p$ for an odd
prime $p$: $V_p(P, Q) = P$. -/
theorem lucasV_prime_zmod' {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (P Q : ZMod p) :
    lucasV P Q p = P := by
  rw [lucasV_prime_charP Fact.out hp_odd P Q, ZMod.pow_card]

/-- Prime-index evaluation of `LinearRecurrence.lucasU` for integer parameters cast into
$\mathrm{ZMod}\, p$: $U_p(P, Q) = \left(\frac{P^2 - 4 Q}{p}\right)$ in $\mathrm{ZMod}\, p$. -/
theorem lucasU_prime_zmod {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (P Q : ℤ) :
    lucasU (P : ZMod p) (Q : ZMod p) p = (legendreSym p (P ^ 2 - 4 * Q) : ZMod p) := by
  have h := lucasU_prime_zmod' hp_odd (P : ZMod p) (Q : ZMod p)
  simpa [legendreSym] using h

/-- Prime-index evaluation of `LinearRecurrence.lucasV` for integer parameters cast into
$\mathrm{ZMod}\, p$: $V_p(P, Q) = P$ in $\mathrm{ZMod}\, p$. -/
theorem lucasV_prime_zmod {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (P Q : ℤ) :
    lucasV (P : ZMod p) (Q : ZMod p) p = (P : ZMod p) :=
  lucasV_prime_zmod' hp_odd (P : ZMod p) (Q : ZMod p)

/-- Prime-index integer congruence: for any odd prime $p$ and $P, Q \in \mathbb{Z}$,
$(p : \mathbb{Z}) \mid U_p(P, Q) - \left(\frac{P^2 - 4 Q}{p}\right)$. -/
theorem int_dvd_lucasU_prime_sub_legendreSym {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (P Q : ℤ) :
    (p : ℤ) ∣ lucasU P Q p - legendreSym p (P ^ 2 - 4 * Q) := by
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp ?_
  have hmap := map_lucasU (Int.castRingHom (ZMod p)) P Q p
  simp only [eq_intCast] at hmap
  rw [eq_comm, hmap, lucasU_prime_zmod hp_odd]

/-- Prime-index integer congruence: for any odd prime $p$ and $P, Q \in \mathbb{Z}$,
$(p : \mathbb{Z}) \mid V_p(P, Q) - P$. -/
theorem int_dvd_lucasV_prime_sub {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (P Q : ℤ) :
    (p : ℤ) ∣ lucasV P Q p - P := by
  have : Fact p.Prime := ⟨hp⟩
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp ?_
  have hmap := map_lucasV (Int.castRingHom (ZMod p)) P Q p
  simp only [eq_intCast] at hmap
  rw [eq_comm, hmap, lucasV_prime_zmod hp_odd]

end PrimeIndexCongruences

section RankAndCarmichael

private lemma zmod_lucasU_eq_zero_iff_int_dvd (p : ℕ) (P Q : ℤ) (m : ℕ) :
    lucasU (P : ZMod p) (Q : ZMod p) m = 0 ↔ (p : ℤ) ∣ lucasU P Q m := by
  have hmap := map_lucasU (Int.castRingHom (ZMod p)) P Q m
  simp only [eq_intCast] at hmap
  rw [← hmap, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Vanishing of $U_{p - \varepsilon}(P, Q)$ in $\mathrm{ZMod}\, p$ when $p$ is an odd prime and
$Q \ne 0$, where $\varepsilon = \mathrm{quadraticChar}(\mathrm{ZMod}\, p)(P^2 - 4 Q)$. -/
theorem lucasU_sub_quadraticChar_eq_zero_zmod {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    {P Q : ZMod p} (hQ : Q ≠ 0) :
    lucasU P Q ((p : ℤ) - quadraticChar (ZMod p) (P ^ 2 - 4 * Q)).natAbs = 0 := by
  have hp : p.Prime := Fact.out
  have h2_ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have hu := lucasU_prime_zmod' hp_odd P Q
  have hv := lucasV_prime_zmod' hp_odd P Q
  by_cases hD : P ^ 2 - 4 * Q = 0
  · have hq0 : quadraticChar (ZMod p) (P ^ 2 - 4 * Q) = 0 := quadraticChar_eq_zero_iff.mpr hD
    rw [hq0, sub_zero, Int.natAbs_natCast, hu, hq0, Int.cast_zero]
  · rcases quadraticChar_dichotomy hD with h1 | hm1
    · have hnat : ((p : ℤ) - quadraticChar (ZMod p) (P ^ 2 - 4 * Q)).natAbs = p - 1 := by
        rw [h1, ← Nat.cast_one, ← Int.ofNat_sub hp.one_lt.le, Int.natAbs_natCast]
      have hcomp := lucasV_succ_eq P Q (p - 1)
      have hp_succ : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      rw [hp_succ, hv, hu, h1, Int.cast_one, mul_one] at hcomp
      have hzero : 2 * Q * lucasU P Q (p - 1) = 0 := sub_eq_self.mp hcomp.symm
      rw [hnat]
      exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero h2_ne hQ)
    · have hnat : ((p : ℤ) - quadraticChar (ZMod p) (P ^ 2 - 4 * Q)).natAbs = p + 1 := by
        rw [hm1, sub_neg_eq_add, ← Int.natCast_succ, Int.natAbs_natCast]
      have hcomp := lucasV_eq_two_mul_lucasU_succ_sub P Q p
      rw [hv, hu, hm1, Int.cast_neg, Int.cast_one, mul_neg, mul_one, sub_neg_eq_add] at hcomp
      have hzero : 2 * lucasU P Q (p + 1) = 0 := by linear_combination -hcomp
      rw [hnat]
      exact (mul_eq_zero.mp hzero).resolve_left h2_ne

/-- Carmichael--Lehmer divisibility without coprimality or non-degeneracy: for any odd prime
$p \nmid Q$, $(p : \mathbb{Z}) \mid U_{|p - \varepsilon|}(P, Q)$ where
$\varepsilon = \left(\frac{P^2 - 4 Q}{p}\right)$. -/
theorem int_dvd_lucasU_sub_legendreSym {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    {P Q : ℤ} (hQ : ¬ (p : ℤ) ∣ Q) :
    (p : ℤ) ∣ lucasU P Q ((p : ℤ) - legendreSym p (P ^ 2 - 4 * Q)).natAbs := by
  have hQ_zmod : (Q : ZMod p) ≠ 0 := fun h0 ↦
    hQ ((ZMod.intCast_zmod_eq_zero_iff_dvd Q p).mp h0)
  have hz := lucasU_sub_quadraticChar_eq_zero_zmod hp_odd (P := (P : ZMod p)) hQ_zmod
  have hleg : legendreSym p (P ^ 2 - 4 * Q) =
      quadraticChar (ZMod p) ((P : ZMod p) ^ 2 - 4 * (Q : ZMod p)) := by
    simp [legendreSym]
  rw [← hleg] at hz
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
  have hmap := map_lucasU (Int.castRingHom (ZMod p)) P Q
    ((p : ℤ) - legendreSym p (P ^ 2 - 4 * Q)).natAbs
  simp only [eq_intCast] at hmap
  rwa [← hmap] at hz

/-- Lower bound $r(p) \ge 2$ on `lucasRank P Q p` whenever $p$ is prime and $p \nmid Q$. -/
theorem two_le_lucasRank_of_prime_not_dvd_Q {p : ℕ} (hp : p.Prime) {P Q : ℤ}
    (hQ : ¬ (p : ℤ) ∣ Q) : 2 ≤ lucasRank P Q p :=
  _root_.two_le_lucasRank_of_not_dvd_Q P hp hQ

/-- Divisibility characterization in $\mathrm{ZMod}\, p$ without coprimality or non-degeneracy:
for an odd prime $p$ and $P, Q \in \mathbb{Z}$ with $p \nmid Q$,
$U_m(P, Q) = 0$ in $\mathrm{ZMod}\, p$ if and only if $\mathrm{lucasRank}(P, Q, p) \mid m$. -/
theorem zmod_lucasU_eq_zero_iff_lucasRank_dvd {p : ℕ} (hp : p.Prime) (_hp_odd : p ≠ 2)
    {P Q : ℤ} (hQ : ¬ (p : ℤ) ∣ Q) (m : ℕ) :
    lucasU (P : ZMod p) (Q : ZMod p) m = 0 ↔ lucasRank P Q p ∣ m := by
  have : Fact p.Prime := ⟨hp⟩
  set r : ℕ := lucasRank P Q p
  have hcop : Nat.Coprime p Q.natAbs :=
    hp.coprime_iff_not_dvd.mpr fun h ↦ hQ (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  have hr2 : 2 ≤ r := two_le_lucasRank_of_prime_not_dvd_Q hp hQ
  have hur : lucasU (P : ZMod p) (Q : ZMod p) r = 0 :=
    (zmod_lucasU_eq_zero_iff_int_dvd p P Q r).mpr (dvd_lucasSeqInt_lucasRank P hp.one_lt.le hcop)
  refine ⟨fun hm ↦ ?_, fun hrm ↦ ?_⟩
  · have hdiv := Nat.div_add_mod m r
    set q : ℕ := m / r
    set k : ℕ := m % r
    have hkr : k < r := Nat.mod_lt m (by omega)
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · exact ⟨q, by omega⟩
    · exfalso
      have hm_eq : m = r * q + (k - 1) + 1 := by omega
      have hurq : lucasU (P : ZMod p) (Q : ZMod p) (r * q) = 0 :=
        zero_dvd_iff.mp (hur ▸ lucasU_dvd_of_dvd (P : ZMod p) (Q : ZMod p) (dvd_mul_right r q))
      have hadd := lucasU_add_one (P : ZMod p) (Q : ZMod p) (r * q) (k - 1)
      rw [← hm_eq, hm, hurq, mul_zero, zero_mul, sub_zero,
        Nat.sub_add_cancel hkpos] at hadd
      have hcass := lucasU_sq_sub_mul (P : ZMod p) (Q : ZMod p) (r * q)
      rw [hurq, mul_zero, sub_zero] at hcass
      have hQ_ne : (Q : ZMod p) ≠ 0 := fun h0 ↦
        hQ ((ZMod.intCast_zmod_eq_zero_iff_dvd Q p).mp h0)
      have hsucc_ne : lucasU (P : ZMod p) (Q : ZMod p) (r * q + 1) ≠ 0 := by
        intro h0
        rw [h0, zero_pow two_ne_zero] at hcass
        exact pow_ne_zero (r * q) hQ_ne hcass.symm
      have huk : lucasU (P : ZMod p) (Q : ZMod p) k = 0 :=
        (mul_eq_zero.mp hadd.symm).resolve_left hsucc_ne
      have hdvd_k : (p : ℤ) ∣ lucasU P Q k :=
        (zmod_lucasU_eq_zero_iff_int_dvd p P Q k).mp huk
      have hle := lucasRank_le_of_dvd hp.one_lt.le hcop hkpos hdvd_k
      omega
  · exact zero_dvd_iff.mp (hur ▸ lucasU_dvd_of_dvd (P : ZMod p) (Q : ZMod p) hrm)

/-- Divisibility characterization for `LinearRecurrence.lucasU` over $\mathbb{Z}$ without
coprimality or non-degeneracy: for an odd prime $p \nmid Q$,
$(p : \mathbb{Z}) \mid U_m(P, Q) \iff \mathrm{lucasRank}(P, Q, p) \mid m$. -/
theorem int_dvd_lucasU_iff_lucasRank_dvd {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {P Q : ℤ} (hQ : ¬ (p : ℤ) ∣ Q) (m : ℕ) :
    (p : ℤ) ∣ lucasU P Q m ↔ lucasRank P Q p ∣ m :=
  (zmod_lucasU_eq_zero_iff_int_dvd p P Q m).symm.trans
    (zmod_lucasU_eq_zero_iff_lucasRank_dvd hp hp_odd hQ m)

/-- Divisibility characterization for `lucasSeqInt` without coprimality or non-degeneracy:
for an odd prime $p$ and $P, Q \in \mathbb{Z}$ with $p \nmid Q$,
$(p : \mathbb{Z}) \mid L_m(P, Q) \iff \mathrm{lucasRank}(P, Q, p) \mid m$. -/
theorem dvd_lucasSeqInt_iff_lucasRank_dvd {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {P Q : ℤ} (hQ : ¬ (p : ℤ) ∣ Q) (m : ℕ) :
    (p : ℤ) ∣ lucasSeqInt P Q m ↔ lucasRank P Q p ∣ m :=
  int_dvd_lucasU_iff_lucasRank_dvd hp hp_odd hQ m

/-- Rank divisibility without coprimality: for an odd prime $p \nmid Q$,
$\mathrm{lucasRank}(P, Q, p) \mid |p - \left(\frac{P^2 - 4 Q}{p}\right)|$. -/
theorem lucasRank_dvd_sub_legendreSym {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    {P Q : ℤ} (hQ : ¬ (p : ℤ) ∣ Q) :
    lucasRank P Q p ∣ ((p : ℤ) - legendreSym p (P ^ 2 - 4 * Q)).natAbs :=
  (int_dvd_lucasU_iff_lucasRank_dvd Fact.out hp_odd hQ _).mp
    (int_dvd_lucasU_sub_legendreSym hp_odd hQ)

/-- Discriminant case without coprimality or non-degeneracy: for an odd prime $p \nmid Q$ with
$(p : \mathbb{Z}) \mid P^2 - 4 Q$, $\mathrm{lucasRank}(P, Q, p) = p$. -/
theorem lucasRank_eq_self_of_dvd_disc {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {P Q : ℤ} (hQ : ¬ (p : ℤ) ∣ Q) (hD : (p : ℤ) ∣ P ^ 2 - 4 * Q) :
    lucasRank P Q p = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hleg0 : legendreSym p (P ^ 2 - 4 * Q) = 0 :=
    (legendreSym.eq_zero_iff p (P ^ 2 - 4 * Q)).mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hD)
  have hdvd := lucasRank_dvd_sub_legendreSym (P := P) hp_odd hQ
  rw [hleg0, sub_zero, Int.natAbs_natCast] at hdvd
  have hr2 := two_le_lucasRank_of_prime_not_dvd_Q (P := P) hp hQ
  exact ((Nat.dvd_prime hp).mp hdvd).resolve_left (by omega)

/-- Even-rank case without coprimality: for an odd prime $p \nmid Q$ with $(p : \mathbb{Z}) \mid P$,
$\mathrm{lucasRank}(P, Q, p) = 2$. -/
theorem lucasRank_eq_two_of_dvd_P {p : ℕ} (hp : p.Prime) (_hp_odd : p ≠ 2)
    {P Q : ℤ} (hQ : ¬ (p : ℤ) ∣ Q) (hP : (p : ℤ) ∣ P) :
    lucasRank P Q p = 2 :=
  _root_.lucasRank_eq_two_of_dvd_P hp hP hQ

end RankAndCarmichael

section SomerParityCriterion

private lemma two_dvd_two_mul_div_iff {k r : ℕ} (hr_pos : 0 < r) (hdvd : r ∣ 2 * k) :
    2 ∣ (2 * k) / r ↔ r ∣ k := by
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, Nat.mul_div_cancel_left q hr_pos]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, Nat.mul_left_cancel two_pos (hq.trans (by ring))⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, Nat.mul_left_cancel hr_pos (hq.symm.trans (by ring))⟩

/-- Somer's parity criterion: for an odd prime $p$ and $P, Q \in \mathbb{Z}$ with $p \nmid Q$ and
$p \nmid P^2 - 4 Q$, the cofactor $s(p) = (p - \varepsilon) / r(p)$ (where
$\varepsilon = \left(\frac{P^2 - 4 Q}{p}\right)$) is divisible by $2$ if and only if
$\left(\frac{Q}{p}\right) = 1$. -/
theorem two_dvd_sub_legendreSym_div_lucasRank_iff
    {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) {P Q : ℤ}
    (hQ : ¬ (p : ℤ) ∣ Q) (hD : ¬ (p : ℤ) ∣ P ^ 2 - 4 * Q) :
    2 ∣ ((p : ℤ) - legendreSym p (P ^ 2 - 4 * Q)).natAbs / lucasRank P Q p ↔
      legendreSym p Q = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp_odd
  set ε : ℤ := legendreSym p (P ^ 2 - 4 * Q)
  set N : ℕ := ((p : ℤ) - ε).natAbs
  set k : ℕ := N / 2
  have hD_zmod : ((P ^ 2 - 4 * Q : ℤ) : ZMod p) ≠ 0 := fun h0 ↦
    hD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  have hQ_zmod : (Q : ZMod p) ≠ 0 := fun h0 ↦
    hQ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  have hε_cases : ε = 1 ∨ ε = -1 := legendreSym.eq_one_or_neg_one p hD_zmod
  have hQ_cases : legendreSym p Q = 1 ∨ legendreSym p Q = -1 :=
    legendreSym.eq_one_or_neg_one p hQ_zmod
  have hN_even : N = 2 * k := by
    rcases hε_cases with h1 | hm1
    · have : N = p - 1 := by simp only [N, h1]; omega
      omega
    · have : N = p + 1 := by simp only [N, hm1]; omega
      omega
  have hr_pos : 0 < lucasRank P Q p :=
    lt_of_lt_of_le zero_lt_two (two_le_lucasRank_of_prime_not_dvd_Q hp hQ)
  have hr_dvd : lucasRank P Q p ∣ 2 * k := hN_even ▸ lucasRank_dvd_sub_legendreSym hp_odd hQ
  rw [hN_even, two_dvd_two_mul_div_iff hr_pos hr_dvd,
    ← zmod_lucasU_eq_zero_iff_lucasRank_dvd hp hp_odd hQ k]
  set p' : ZMod p := (P : ZMod p)
  set q' : ZMod p := (Q : ZMod p)
  have h2_ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have hneg2_ne : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2_ne
  have hdup : lucasU p' q' k * lucasV p' q' k = 0 := by
    rw [← lucasU_two_mul, ← hN_even]
    have hmap := map_lucasU (Int.castRingHom (ZMod p)) P Q N
    simp only [eq_intCast] at hmap
    rw [← hmap]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (int_dvd_lucasU_sub_legendreSym hp_odd hQ)
  set a : ℕ := (p + 1) / 2
  set b : ℕ := (p - 1) / 2
  have hba : b ≤ a := by omega
  have hab_add : a + b = p := by omega
  have hab_sub : a - b = 1 := by omega
  have hqpow : q' ^ b = (legendreSym p Q : ZMod p) := by
    have hb_eq : b = p / 2 := by omega
    rw [hb_eq, ← legendreSym.eq_pow p Q]
  have hup : lucasU p' q' p = (ε : ZMod p) := lucasU_prime_zmod hp_odd P Q
  have hadd := lucasU_add_add_mul_sub p' q' hba
  have hsub := lucasU_add_sub_mul_sub p' q' hba
  rw [hab_add, hab_sub, hup, lucasU_one, mul_one, hqpow] at hadd hsub
  have hcast_eq_one : (legendreSym p Q : ZMod p) = 1 → legendreSym p Q = 1 := by
    intro hcast
    rcases hQ_cases with h1 | hm1
    · exact h1
    · exfalso
      rw [hm1, Int.cast_neg, Int.cast_one] at hcast
      exact h2_ne (by linear_combination -hcast)
  rcases hε_cases with h1 | hm1
  · have hk_eq : k = b := by
      have : N = p - 1 := by simp only [N, h1]; omega
      omega
    rw [hk_eq] at hdup ⊢
    rw [h1, Int.cast_one] at hadd hsub
    refine ⟨fun hu ↦ hcast_eq_one ?_, fun hq1 ↦ ?_⟩
    · rw [hu, zero_mul] at hsub
      linear_combination -hsub
    · have hprod_ne : lucasV p' q' b * lucasU p' q' a ≠ 0 := by
        rw [← hadd, hq1, Int.cast_one, one_add_one_eq_two]
        exact h2_ne
      exact (mul_eq_zero.mp hdup).resolve_right (left_ne_zero_of_mul hprod_ne)
  · have hk_eq : k = a := by
      have : N = p + 1 := by simp only [N, hm1]; omega
      omega
    rw [hk_eq] at hdup ⊢
    rw [hm1, Int.cast_neg, Int.cast_one] at hadd hsub
    refine ⟨fun hu ↦ hcast_eq_one ?_, fun hq1 ↦ ?_⟩
    · rw [hu, mul_zero] at hadd
      linear_combination hadd
    · have hprod_ne : lucasU p' q' b * lucasV p' q' a ≠ 0 := by
        rw [← hsub, hq1, Int.cast_one]
        simpa [show (-1 : ZMod p) - 1 = -2 by ring] using hneg2_ne
      exact (mul_eq_zero.mp hdup).resolve_right (right_ne_zero_of_mul hprod_ne)

end SomerParityCriterion

section Witnesses

/-- Degenerate positive witness: for $(P, Q) = (1, 1)$ and $p = 5$ (where the characteristic roots
are primitive $6$-th roots of unity), `lucasRank 1 1 5 = 3`, $2 \mid s(5)$, and
$\left(\frac{1}{5}\right) = 1$. -/
theorem lucasRank_one_one_five :
    lucasRank 1 1 5 = 3 ∧
      ∀ [Fact (Nat.Prime 5)],
        2 ∣ ((5 : ℤ) - legendreSym 5 (1 ^ 2 - 4 * 1)).natAbs / lucasRank 1 1 5 ∧
          legendreSym 5 1 = 1 := by
  have hr2 : 2 ≤ lucasRank 1 1 5 :=
    two_le_lucasRank_of_prime_not_dvd_Q (by decide) (by decide)
  have hdvd3 : lucasRank 1 1 5 ∣ 3 :=
    (dvd_lucasSeqInt_iff_lucasRank_dvd (by decide) (by decide) (by decide) 3).mp (by decide)
  have hr3 : lucasRank 1 1 5 = 3 :=
    ((Nat.dvd_prime (by decide)).mp hdvd3).resolve_left (by omega)
  refine ⟨hr3, fun [Fact (Nat.Prime 5)] ↦ ?_⟩
  have hs : 2 ∣ ((5 : ℤ) - legendreSym 5 (1 ^ 2 - 4 * 1)).natAbs / lucasRank 1 1 5 :=
    (two_dvd_sub_legendreSym_div_lucasRank_iff (p := 5) (by decide)
      (by decide) (by decide)).mpr (by simp)
  exact ⟨hs, by simp⟩

/-- Non-coprime witness: for $(P, Q) = (2, 2)$ and $p = 5$
(where $\neg \mathrm{IsCoprime}\, 2\, 2$), `lucasRank 2 2 5 = 4`. -/
theorem lucasRank_two_two_five : lucasRank 2 2 5 = 4 ∧ ¬ IsCoprime (2 : ℤ) 2 := by
  have hr2 : 2 ≤ lucasRank 2 2 5 :=
    two_le_lucasRank_of_prime_not_dvd_Q (by decide) (by decide)
  have hdvd4 : lucasRank 2 2 5 ∣ 4 :=
    (dvd_lucasSeqInt_iff_lucasRank_dvd (by decide) (by decide) (by decide) 4).mp (by decide)
  have hndvd2 : ¬ lucasRank 2 2 5 ∣ 2 := fun h ↦ by
    have h5 := (dvd_lucasSeqInt_iff_lucasRank_dvd (by decide) (by decide) (by decide) 2).mpr h
    exact absurd h5 (by decide)
  have hr4 : lucasRank 2 2 5 = 4 := by
    have hle : lucasRank 2 2 5 ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    interval_cases lucasRank 2 2 5 <;> simp_all
  exact ⟨hr4, fun ⟨a, b, hab⟩ ↦ by omega⟩

/-- Sharpness witness for $p \nmid P^2 - 4 Q$ in
`PaperLib.LucasSequence.two_dvd_sub_legendreSym_div_lucasRank_iff`: at $(P, Q, p) = (2, 1, 5)$,
$5 \mid 2^2 - 4 \cdot 1$, $r(5) = 5$, and $2 \nmid 5 / 5$ even though
$\left(\frac{1}{5}\right) = 1$. -/
theorem not_two_dvd_sub_legendreSym_div_lucasRank_two_one_five :
    (5 : ℤ) ∣ (2 ^ 2 - 4 * 1) ∧ lucasRank 2 1 5 = 5 ∧
      ∀ [Fact (Nat.Prime 5)],
        ¬ 2 ∣ ((5 : ℤ) - legendreSym 5 (2 ^ 2 - 4 * 1)).natAbs / lucasRank 2 1 5 ∧
          legendreSym 5 1 = 1 := by
  have hr5 : lucasRank 2 1 5 = 5 :=
    lucasRank_eq_self_of_dvd_disc (by decide) (by decide) (by decide) (by decide)
  refine ⟨by decide, hr5, fun [Fact (Nat.Prime 5)] ↦ ?_⟩
  have hleg0 : legendreSym 5 (2 ^ 2 - 4 * 1) = 0 := by norm_num
  refine ⟨?_, by simp⟩
  rw [hleg0, hr5]
  decide

/-- Sharpness witness for $p \nmid Q$: at $(P, Q, p) = (1, 5, 5)$, $5 \mid Q$,
`lucasRank 1 5 5 = 0`, and $5 \nmid U_m(1, 5)$ for every $m \ge 1$. -/
theorem lucasRank_one_five_five_eq_zero :
    (5 : ℤ) ∣ 5 ∧ lucasRank 1 5 5 = 0 ∧ ∀ m : ℕ, 1 ≤ m → ¬ (5 : ℤ) ∣ lucasU 1 5 m := by
  refine ⟨dvd_rfl, lucasRank_eq_zero_of_dvd_Q (by decide) (by decide), fun m hm h5 ↦ ?_⟩
  have hz : lucasU (1 : ZMod 5) (5 : ZMod 5) m = 0 := by
    have hmap := map_lucasU (Int.castRingHom (ZMod 5)) 1 5 m
    simp only [eq_intCast, Int.cast_one, Int.cast_ofNat] at hmap
    rw [← hmap]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5
  have h5_zero : (5 : ZMod 5) = 0 := by decide
  have hone : ∀ n : ℕ, 1 ≤ n → lucasU (1 : ZMod 5) (0 : ZMod 5) n = 1 := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => intro h; omega
    | one => intro _; simp
    | more n _ ih1 =>
      intro _
      rw [lucasU_add_two, one_mul, zero_mul, sub_zero]
      exact ih1 (by omega)
  rw [h5_zero, hone m hm] at hz
  exact absurd hz (by decide)

end Witnesses

end PaperLib.LucasSequence
