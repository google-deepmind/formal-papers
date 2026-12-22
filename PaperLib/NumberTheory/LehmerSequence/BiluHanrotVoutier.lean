module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.LehmerSequence.RealPrimitiveDivisor

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Bilu–Hanrot–Voutier and Ward Primitive Divisor Theorems for Lehmer Sequences

This module develops primitive prime divisors of integer Lehmer sequences $\widetilde{u}_k(c_1,
c_2)$, proves sign-flip invariance, congruence laws, Lucas primitive-divisor compatibility,
Ward's (1955) real Lehmer primitive divisor theorem, the unconditional defectiveness converse,
and sporadic/boundary sharpness witnesses in Lean with standard Lean axioms, declares the unified
Bilu–Hanrot–Voutier (2001) and Abouzaid (2006) primitive divisor classification for all $k \ge 5$
with $k \ne 6$ as a canonical `PaperLib` megatheorem, and derives its `@[megatheorem_corollary]`
consequences:

1. **Lehmer primitive divisors, rank, congruence, sign-flip invariance, and Lucas bridge (in Lean
   with standard Lean axioms)**: defines `LehmerSequence.IsLehmerPrimitiveDivisor c₁ c₂ k p`
   ($p$ prime, $p \mid \widetilde{u}_k(c_1, c_2)$, $p \nmid c_1 (c_1 - 4 c_2)$, and
   $p \nmid \widetilde{u}_j(c_1, c_2)$ for $1 \le j < k$), proves $\varrho(p) = k$, $p \nmid c_2$,
   and $k \mid p - 1 \lor k \mid p + 1$ ($k \ge 5$), establishes sign-flip invariance between
   $(c_1, c_2)$ and $(-c_1, -c_2)$, and bridges `IsLehmerPrimitiveDivisor (P ^ 2) Q m ℓ` with
   `IsLucasPrimitiveDivisor P Q m ℓ`.
2. **Sporadic triples, defective classification predicate, and sharpness witnesses (in Lean with
   standard Lean axioms)**: defines the $17$-element finite set
   `LehmerSequence.bhvSporadicLehmerTriples` ($13 \le k \le 30$), its $26$-element extension
   `LehmerSequence.bhvSporadicLehmerTriplesGeSeven` ($7 \le k \le 30$, $k \notin \{8, 10, 12\}$),
   and the complete defective Lehmer predicate `LehmerSequence.IsBhvDefectiveLehmer`
   ($k \ge 5, k \ne 6$); proves under standard Lean axioms that every triple satisfying
   `IsBhvDefectiveLehmer` admits no primitive prime divisor, that every triple in
   `bhvSporadicLehmerTriplesGeSeven` is realized by a Lehmer pair, and records explicit sharpness
   witnesses at $(1, 2), k = 13$, $(-1, -2), k = 13$, $(1, 2), k = 30$, $(9, 4), k = 4$, and
   $(5, 2), k = 6$.
3. **Ward's real primitive divisor theorem (in Lean with standard Lean axioms)**: proves
   unconditionally in Lean with standard Lean axioms that every Lehmer pair
   $(\zeta, \eta, c_1, c_2)$ with $c_1 > 0$ and $c_1 - 4 c_2 > 0$ admits a
   `LehmerSequence.IsLehmerPrimitiveDivisor` for every $k \ge 13$.
4. **Unified Bilu–Hanrot–Voutier / Abouzaid theorem and corollaries (`megatheorem` /
   `@[megatheorem_corollary]`)**: states `LehmerSequence.biluHanrotVoutier_ge_five` for all
   $k \ge 5$ with $k \ne 6$ and derives the $k \ge 13$ sporadic dichotomy
   (`LehmerSequence.biluHanrotVoutier_ge_thirteen`), exact characterizations for $k \ge 5, k \ne 6$
   and $k \ge 13$, uniform existence of primitive prime divisors for all Lehmer and Lucas pairs
   when $k \ge 31$, and existence at $k = 2 p$ ($p \ge 7$ prime) for Lehmer pairs of the form
   $(\zeta, \eta, 2 u^2, c_2)$.

## Main declarations

* `LehmerSequence.IsLehmerPrimitiveDivisor`, `LehmerSequence.isLehmerPrimitiveDivisor_def`,
  `LehmerSequence.isLehmerPrimitiveDivisor_iff`, `LehmerSequence.lehmerSeqInt_neg_neg`,
  `LehmerSequence.lehmerSeqInt_neg_neg_natAbs`, `LehmerSequence.isLehmerPrimitiveDivisor_neg_iff`,
  `LehmerSequence.IsLehmerPrimitiveDivisor.toIsLucasPrimitiveDivisor`,
  `LehmerSequence.isLucasPrimitiveDivisor_iff_isLehmerPrimitiveDivisor`,
  `IsLehmerPair.not_dvd_c2_of_isLehmerPrimitiveDivisor`,
  `IsLehmerPair.lehmerRank_eq_of_isLehmerPrimitiveDivisor`,
  `IsLehmerPair.ne_two_of_isLehmerPrimitiveDivisor`,
  `IsLehmerPair.dvd_sub_one_or_add_one_of_isLehmerPrimitiveDivisor`: proved in Lean with
  standard Lean axioms, definition and arithmetic API for Lehmer primitive prime divisors.
* `LehmerSequence.bhvSporadicLehmerTriples`, `LehmerSequence.bhvSporadicLehmerTriples_def`,
  `LehmerSequence.card_bhvSporadicLehmerTriples`,
  `LehmerSequence.bounds_of_mem_bhvSporadicLehmerTriples`: the $17$ sign-normalized
  Bilu–Hanrot–Voutier sporadic Lehmer triples $(k, a, c_2)$ for $13 \le k \le 30$.
* `LehmerSequence.bhvSporadicLehmerTriplesGeSeven`,
  `LehmerSequence.bhvSporadicLehmerTriplesGeSeven_def`,
  `LehmerSequence.card_bhvSporadicLehmerTriplesGeSeven`,
  `LehmerSequence.bounds_of_mem_bhvSporadicLehmerTriplesGeSeven`,
  `LehmerSequence.IsBhvDefectiveLehmer`, `LehmerSequence.isBhvDefectiveLehmer_def`,
  `LehmerSequence.isBhvDefectiveLehmer_iff`: the $26$ sporadic triples for $7 \le k \le 30$,
  $k \notin \{8, 10, 12\}$ and the complete $k \ge 5, k \ne 6$ defective Lehmer classification
  predicate.
* `IsLehmerPair.exists_isLehmerPrimitiveDivisor_of_real`: Ward's (1955) real primitive divisor
  theorem proved in Lean with standard Lean axioms ($c_1 > 0$, $c_1 - 4 c_2 > 0$, $k \ge 13$).
* `LehmerSequence.not_exists_isLehmerPrimitiveDivisor_one_two_thirteen`,
  `LehmerSequence.not_exists_isLehmerPrimitiveDivisor_neg_one_neg_two_thirteen`,
  `LehmerSequence.not_exists_isLehmerPrimitiveDivisor_one_two_thirty`,
  `LehmerSequence.not_exists_isLehmerPrimitiveDivisor_of_mem_bhvSporadicLehmerTriples`,
  `LehmerSequence.not_exists_isLehmerPrimitiveDivisor_of_mem_bhvSporadicLehmerTriplesGeSeven`,
  `LehmerSequence.not_exists_isLehmerPrimitiveDivisor_of_isBhvDefectiveLehmer`,
  `LehmerSequence.not_exists_isLehmerPrimitiveDivisor_nine_four_four`,
  `LehmerSequence.not_exists_isLehmerPrimitiveDivisor_five_two_six`: unconditional defectiveness
  converse and sharpness witnesses proved in Lean with standard Lean axioms.
* `LehmerSequence.biluHanrotVoutier_ge_five`: unified Bilu–Hanrot–Voutier (2001) and Abouzaid
  (2006) primitive divisor `megatheorem` for all $k \ge 5$ with $k \ne 6$.
* `IsLehmerPair.exists_isLehmerPrimitiveDivisor_iff_not_isBhvDefectiveLehmer`,
  `LehmerSequence.biluHanrotVoutier_ge_thirteen`,
  `IsLehmerPair.exists_isLehmerPrimitiveDivisor_iff_not_mem_bhvSporadicLehmerTriples`,
  `IsLehmerPair.exists_isLehmerPrimitiveDivisor_of_gt_thirty`,
  `IsLucasPair.exists_isLucasPrimitiveDivisor_of_gt_thirty`,
  `IsLehmerPair.exists_isLehmerPrimitiveDivisor_two_mul_prime_of_two_mul_sq`:
  `@[megatheorem_corollary]` consequences of `LehmerSequence.biluHanrotVoutier_ge_five`.

## References

* Y. Bilu, G. Hanrot, and P. M. Voutier, *Existence of primitive divisors of Lucas and Lehmer
  numbers*, J. Reine Angew. Math. **539** (2001), 75–122, Theorem 1.4 and Tables 1, 2, 4.
  DOI: `10.1515/crll.2001.080`, MR1863855, Zbl 0995.11010.
* M. Abouzaid, *Les nombres de Lucas et Lehmer sans diviseur primitif*, J. Théor. Nombres
  Bordeaux **18** (2006), no. 2, 299–313, Theorem 1.1.
  DOI: `10.5802/jtnb.545`, MR2289425, Zbl 1138.11007.
* P. M. Voutier, *Primitive divisors of Lucas and Lehmer sequences*, Math. Comp. **64** (1995),
  no. 210, 869–888. DOI: `10.1090/S0025-5718-1995-1284673-6`, MR1284673, Zbl 0829.11011.
* M. Ward, *The intrinsic divisors of Lehmer numbers*, Ann. of Math. (2) **62** (1955),
  230–236. DOI: `10.2307/1969677`, MR0072160, Zbl 0065.02501.
* Refik Keskin, Zafer Şiar, *A Note on Terai's Conjecture Concerning the Exponential Diophantine
  Equation x^{2}+b^{y}=c^{z}*, arXiv:2105.14814 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section LehmerPrimitiveDivisorAPI

namespace LehmerSequence

/-- Predicate asserting that $p$ is a primitive prime divisor of the integer Lehmer number
$\widetilde{u}_k(c_1, c_2)$: $p$ is prime, $(p : \mathbb{Z}) \mid \widetilde{u}_k(c_1, c_2)$,
$(p : \mathbb{Z}) \nmid c_1 (c_1 - 4 c_2)$, and $(p : \mathbb{Z}) \nmid \widetilde{u}_j(c_1, c_2)$
for every $1 \le j < k$. -/
def IsLehmerPrimitiveDivisor (c₁ c₂ : ℤ) (k p : ℕ) : Prop :=
  p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ k ∧ ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
    ∀ j : ℕ, 1 ≤ j → j < k → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j

/-- Definitional unfolding of `LehmerSequence.IsLehmerPrimitiveDivisor`. -/
lemma isLehmerPrimitiveDivisor_def (c₁ c₂ : ℤ) (k p : ℕ) :
    IsLehmerPrimitiveDivisor c₁ c₂ k p =
      (p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ k ∧ ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
        ∀ j : ℕ, 1 ≤ j → j < k → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j) :=
  rfl

/-- Logical characterization of `LehmerSequence.IsLehmerPrimitiveDivisor`. -/
@[simp, grind =]
theorem isLehmerPrimitiveDivisor_iff {c₁ c₂ : ℤ} {k p : ℕ} :
    IsLehmerPrimitiveDivisor c₁ c₂ k p ↔
      p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ k ∧ ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
        ∀ j : ℕ, 1 ≤ j → j < k → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j :=
  Iff.rfl

/-- Sign-flip relation for `lehmerSeqInt`: negating both parameters $(c_1, c_2) \mapsto (-c_1,
-c_2)$ multiplies $\widetilde{u}_k$ by $(-1)^{\lfloor (k - 1) / 2 \rfloor}$ for all $k \ge 0$. -/
theorem lehmerSeqInt_neg_neg (c₁ c₂ : ℤ) (k : ℕ) :
    lehmerSeqInt (-c₁) (-c₂) k = (-1) ^ ((k - 1) / 2) * lehmerSeqInt c₁ c₂ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    cases n with
    | zero => simp
    | succ m =>
      rcases Nat.even_or_odd (m + 1) with hn | hn
      · have ⟨r, hr⟩ := hn
        have hr_pos : 1 ≤ r := by omega
        have he0 : (m + 1 - 1) / 2 = r - 1 := by omega
        have he1 : (m + 1 + 1 - 1) / 2 = r := by omega
        have he2 : (m + 1 + 2 - 1) / 2 = r := by omega
        have hpow : (-1 : ℤ) ^ r = (-1 : ℤ) ^ (r - 1) * (-1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
        rw [lehmerSeqInt_add_two_of_even (-c₁) (-c₂) hn,
          lehmerSeqInt_add_two_of_even c₁ c₂ hn, ih0, ih1, he0, he1, he2, hpow]
        ring
      · have ⟨r, hr⟩ := hn
        have he0 : (m + 1 - 1) / 2 = r := by omega
        have he1 : (m + 1 + 1 - 1) / 2 = r := by omega
        have he2 : (m + 1 + 2 - 1) / 2 = r + 1 := by omega
        rw [lehmerSeqInt_add_two_of_odd (-c₁) (-c₂) hn,
          lehmerSeqInt_add_two_of_odd c₁ c₂ hn, ih0, ih1, he0, he1, he2, pow_succ (-1 : ℤ) r]
        ring

/-- Absolute-value sign-flip invariance of `lehmerSeqInt`:
$|\widetilde{u}_k(-c_1, -c_2)| = |\widetilde{u}_k(c_1, c_2)|$ for all $c_1, c_2 \in \mathbb{Z}$
and $k \in \mathbb{N}$. -/
theorem lehmerSeqInt_neg_neg_natAbs (c₁ c₂ : ℤ) (k : ℕ) :
    (lehmerSeqInt (-c₁) (-c₂) k).natAbs = (lehmerSeqInt c₁ c₂ k).natAbs := by
  rw [lehmerSeqInt_neg_neg, Int.natAbs_mul, Int.natAbs_pow,
    show (-1 : ℤ).natAbs = 1 by decide, one_pow, one_mul]

private lemma dvd_lehmerSeqInt_neg_neg_iff {c₁ c₂ d : ℤ} {k : ℕ} :
    d ∣ lehmerSeqInt (-c₁) (-c₂) k ↔ d ∣ lehmerSeqInt c₁ c₂ k := by
  rw [← Int.dvd_natAbs, lehmerSeqInt_neg_neg_natAbs, Int.dvd_natAbs]

/-- Sign-flip invariance of `LehmerSequence.IsLehmerPrimitiveDivisor`: $p$ is a primitive prime
divisor of $\widetilde{u}_k(-c_1, -c_2)$ if and only if $p$ is a primitive prime divisor of
$\widetilde{u}_k(c_1, c_2)$. -/
@[grind =]
theorem isLehmerPrimitiveDivisor_neg_iff {c₁ c₂ : ℤ} {k p : ℕ} :
    IsLehmerPrimitiveDivisor (-c₁) (-c₂) k p ↔ IsLehmerPrimitiveDivisor c₁ c₂ k p := by
  have hdisc : (-c₁) * (-c₁ - 4 * (-c₂)) = c₁ * (c₁ - 4 * c₂) := by ring
  simp only [isLehmerPrimitiveDivisor_iff, dvd_lehmerSeqInt_neg_neg_iff, hdisc]

/-- Every Lehmer primitive prime divisor $\ell$ of $\widetilde{u}_m(P^2, Q)$ is a Lucas primitive
prime divisor of $L_m(P, Q)$. -/
theorem IsLehmerPrimitiveDivisor.toIsLucasPrimitiveDivisor {P Q : ℤ} {m ℓ : ℕ}
    (h : IsLehmerPrimitiveDivisor (P ^ 2) Q m ℓ) :
    IsLucasPrimitiveDivisor P Q m ℓ := by
  rw [isLehmerPrimitiveDivisor_iff] at h
  obtain ⟨hℓ, hdvd_m, hndvd_prod, hlt⟩ := h
  have hndvd_P : ¬ (ℓ : ℤ) ∣ P := fun hP ↦
    hndvd_prod (dvd_mul_of_dvd_left (dvd_pow hP two_ne_zero) _)
  have hndvd_disc : ¬ (ℓ : ℤ) ∣ (P ^ 2 - 4 * Q) := fun hD ↦
    hndvd_prod (dvd_mul_of_dvd_right hD _)
  rw [isLucasPrimitiveDivisor_iff]
  refine ⟨hℓ, dvd_trans hdvd_m (lehmerSeqInt_dvd_lucasSeqInt P Q m), hndvd_disc,
    fun j hj1 hjm hdvd_Lj ↦ ?_⟩
  rcases Nat.even_or_odd j with he | ho
  · rw [lucasSeqInt_of_even P Q he] at hdvd_Lj
    exact hlt j hj1 hjm (((Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd hdvd_Lj).resolve_left hndvd_P)
  · rw [lucasSeqInt_of_odd P Q ho] at hdvd_Lj
    exact hlt j hj1 hjm hdvd_Lj

/-- For $m \ge 3$, $\ell$ is a Lucas primitive prime divisor of $L_m(P, Q)$ if and only if $\ell$
is a Lehmer primitive prime divisor of $\widetilde{u}_m(P^2, Q)$. -/
theorem isLucasPrimitiveDivisor_iff_isLehmerPrimitiveDivisor {P Q : ℤ} {m ℓ : ℕ} (hm : 3 ≤ m) :
    IsLucasPrimitiveDivisor P Q m ℓ ↔ IsLehmerPrimitiveDivisor (P ^ 2) Q m ℓ := by
  refine ⟨fun h ↦ ?_, IsLehmerPrimitiveDivisor.toIsLucasPrimitiveDivisor⟩
  have hndvd_P : ¬ (ℓ : ℤ) ∣ P := IsLucasPair.not_dvd_P_of_isLucasPrimitiveDivisor hm h
  rw [isLucasPrimitiveDivisor_iff] at h
  obtain ⟨hℓ, hdvd_Lm, hndvd_disc, hlt⟩ := h
  have hℓ_int : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hdvd_um : (ℓ : ℤ) ∣ lehmerSeqInt (P ^ 2) Q m := by
    rcases Nat.even_or_odd m with he | ho
    · rw [lucasSeqInt_of_even P Q he] at hdvd_Lm
      exact (hℓ_int.dvd_or_dvd hdvd_Lm).resolve_left hndvd_P
    · rwa [lucasSeqInt_of_odd P Q ho] at hdvd_Lm
  have hndvd_prod : ¬ (ℓ : ℤ) ∣ P ^ 2 * (P ^ 2 - 4 * Q) := fun hprod ↦ by
    rcases hℓ_int.dvd_or_dvd hprod with hP2 | hD
    · exact hndvd_P (hℓ_int.dvd_of_dvd_pow hP2)
    · exact hndvd_disc hD
  rw [isLehmerPrimitiveDivisor_iff]
  refine ⟨hℓ, hdvd_um, hndvd_prod, fun j hj1 hjm hdvd_uj ↦ ?_⟩
  exact hlt j hj1 hjm (dvd_trans hdvd_uj (lehmerSeqInt_dvd_lucasSeqInt P Q j))

end LehmerSequence

namespace IsLehmerPair

open LehmerSequence

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

/-- Any primitive prime divisor $p$ of $\widetilde{u}_k(c_1, c_2)$ ($k \ge 1$) for a Lehmer pair
$(\zeta, \eta, c_1, c_2)$ satisfies $(p : \mathbb{Z}) \nmid c_2$. -/
theorem not_dvd_c2_of_isLehmerPrimitiveDivisor [IsLehmerPair ζ η c₁ c₂]
    {k p : ℕ} (hk : 1 ≤ k) (hprim : IsLehmerPrimitiveDivisor c₁ c₂ k p) :
    ¬ (p : ℤ) ∣ c₂ := by
  rw [isLehmerPrimitiveDivisor_iff] at hprim
  intro hpc₂
  have hcop := coprime_lehmerSeqInt_c2 (c₁ := c₁) (c₂ := c₂) ζ η hk
  exact hprim.1.not_dvd_one <| hcop.gcd_eq_one ▸ Nat.dvd_gcd
    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hprim.2.1))
    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpc₂))

/-- Any primitive prime divisor $p$ of $\widetilde{u}_k(c_1, c_2)$ ($k \ge 1$) for a Lehmer pair
$(\zeta, \eta, c_1, c_2)$ has rank of appearance $\varrho(p) = k$. -/
theorem lehmerRank_eq_of_isLehmerPrimitiveDivisor [IsLehmerPair ζ η c₁ c₂]
    {k p : ℕ} (hk : 1 ≤ k) (hprim : IsLehmerPrimitiveDivisor c₁ c₂ k p) :
    lehmerRank c₁ c₂ p = k := by
  have hpc₂ : ¬ (p : ℤ) ∣ c₂ :=
    not_dvd_c2_of_isLehmerPrimitiveDivisor (ζ := ζ) (η := η) hk hprim
  rw [isLehmerPrimitiveDivisor_iff] at hprim
  have hcop : Nat.Coprime p c₂.natAbs := hprim.1.coprime_iff_not_dvd.mpr fun h ↦
    hpc₂ (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  refine le_antisymm (lehmerRank_le_of_dvd hprim.1.one_lt.le hcop hk hprim.2.1) ?_
  by_contra! hlt
  exact hprim.2.2.2 (lehmerRank c₁ c₂ p) (lehmerRank_pos c₁ hprim.1.one_lt.le hcop) hlt
    (dvd_lehmerSeqInt_lehmerRank c₁ hprim.1.one_lt.le hcop)

/-- For $k \ge 5$, every primitive prime divisor $p$ of $\widetilde{u}_k(c_1, c_2)$ for a Lehmer
pair $(\zeta, \eta, c_1, c_2)$ is odd ($p \ne 2$). -/
theorem ne_two_of_isLehmerPrimitiveDivisor [IsLehmerPair ζ η c₁ c₂]
    {k p : ℕ} (hk : 5 ≤ k) (hprim : IsLehmerPrimitiveDivisor c₁ c₂ k p) :
    p ≠ 2 := by
  rintro rfl
  have hrank := lehmerRank_eq_of_isLehmerPrimitiveDivisor (ζ := ζ) (η := η) (by omega) hprim
  have hr_pos : 1 ≤ lehmerRank c₁ c₂ 2 := by omega
  have hcop : Nat.Coprime 2 c₂.natAbs := (pos_and_coprime_of_lehmerRank_pos hr_pos).2
  have hle4 := lehmerRank_two_le_four (c₁ := c₁) ζ η hcop
  omega

/-- Congruence law for Lehmer primitive prime divisors: for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$, any $k \ge 5$, and any primitive prime divisor $p$ of
$\widetilde{u}_k(c_1, c_2)$, either $k \mid p - 1$ or $k \mid p + 1$. -/
theorem dvd_sub_one_or_add_one_of_isLehmerPrimitiveDivisor [IsLehmerPair ζ η c₁ c₂]
    {k p : ℕ} (hk : 5 ≤ k) (hprim : IsLehmerPrimitiveDivisor c₁ c₂ k p) :
    k ∣ p - 1 ∨ k ∣ p + 1 := by
  have hp_odd : p ≠ 2 := ne_two_of_isLehmerPrimitiveDivisor (ζ := ζ) (η := η) hk hprim
  have hrank : lehmerRank c₁ c₂ p = k :=
    lehmerRank_eq_of_isLehmerPrimitiveDivisor (ζ := ζ) (η := η) (by omega) hprim
  have hr_pos : 1 ≤ lehmerRank c₁ c₂ p := by omega
  have hcop : Nat.Coprime p c₂.natAbs := (pos_and_coprime_of_lehmerRank_pos hr_pos).2
  rw [isLehmerPrimitiveDivisor_iff] at hprim
  obtain ⟨hp, _, hndvd_prod, _⟩ := hprim
  have hndisc : ¬ (p : ℤ) ∣ c₁ - 4 * c₂ := fun hD ↦ hndvd_prod (dvd_mul_of_dvd_right hD _)
  have hnc1 : ¬ (p : ℤ) ∣ c₁ := fun hc1 ↦ hndvd_prod (dvd_mul_of_dvd_left hc1 _)
  simpa only [hrank] using lehmerRank_dvd_sub_one_or_add_one ζ η hp hp_odd hcop hndisc hnc1

end IsLehmerPair

end LehmerPrimitiveDivisorAPI

section BhvSporadicTriples

namespace LehmerSequence

/-- The $17$ sign-normalized sporadic Lehmer triples $(k, a, c_2)$ for $13 \le k \le 30$ (with
$a = |c_1| > 0$) whose $k$-th Lehmer number $\widetilde{u}_k(a, c_2)$ has no primitive prime
divisor, classified by Bilu, Hanrot, and Voutier (2001). -/
def bhvSporadicLehmerTriples : Finset (ℕ × ℤ × ℤ) :=
  {(13, 1, 2), (14, 3, 4), (14, 5, 2), (14, 7, 2), (14, 7, 3), (14, 19, 5), (14, 22, 9),
    (15, 7, 2), (15, 10, 3), (18, 1, 2), (18, 3, 2), (18, 5, 3), (24, 3, 2), (24, 5, 2),
    (26, 7, 2), (30, 1, 2), (30, 2, 3)}

/-- Definitional unfolding of `LehmerSequence.bhvSporadicLehmerTriples`. -/
lemma bhvSporadicLehmerTriples_def :
    bhvSporadicLehmerTriples =
      {(13, 1, 2), (14, 3, 4), (14, 5, 2), (14, 7, 2), (14, 7, 3), (14, 19, 5), (14, 22, 9),
        (15, 7, 2), (15, 10, 3), (18, 1, 2), (18, 3, 2), (18, 5, 3), (24, 3, 2), (24, 5, 2),
        (26, 7, 2), (30, 1, 2), (30, 2, 3)} :=
  rfl

/-- `LehmerSequence.bhvSporadicLehmerTriples` contains exactly $17$ triples. -/
@[simp, grind =]
theorem card_bhvSporadicLehmerTriples : bhvSporadicLehmerTriples.card = 17 := by decide

/-- Every sporadic triple $(k, a, c_2) \in \mathcal{S}_{\mathrm{BHV}}$ satisfies $13 \le k \le 30$,
$a > 0$, $c_2 \ge 2$, $\gcd(|a|, |c_2|) = 1$, and negative discriminant $a - 4 c_2 < 0$. -/
theorem bounds_of_mem_bhvSporadicLehmerTriples {k : ℕ} {a c₂ : ℤ}
    (h : (k, a, c₂) ∈ bhvSporadicLehmerTriples) :
    13 ≤ k ∧ k ≤ 30 ∧ 0 < a ∧ 2 ≤ c₂ ∧ Nat.Coprime a.natAbs c₂.natAbs ∧ a - 4 * c₂ < 0 := by
  have hall : ∀ t ∈ bhvSporadicLehmerTriples,
      13 ≤ t.1 ∧ t.1 ≤ 30 ∧ 0 < t.2.1 ∧ 2 ≤ t.2.2 ∧
        Nat.Coprime t.2.1.natAbs t.2.2.natAbs ∧ t.2.1 - 4 * t.2.2 < 0 := by decide
  exact hall (k, a, c₂) h

/-- The $26$ sign-normalized sporadic Lehmer triples $(k, a, c_2)$ for $7 \le k \le 30$ with
$k \notin \{8, 10, 12\}$ (with $a = |c_1| > 0$) whose $k$-th Lehmer number
$\widetilde{u}_k(a, c_2)$ has no primitive prime divisor, classified by Bilu, Hanrot, and
Voutier (2001), Table 2. -/
def bhvSporadicLehmerTriplesGeSeven : Finset (ℕ × ℤ × ℤ) :=
  {(7, 1, 2), (7, 1, 5), (7, 3, 2), (7, 5, 3), (7, 13, 4), (7, 14, 9),
    (9, 5, 2), (9, 7, 2), (9, 7, 3),
    (13, 1, 2), (14, 3, 4), (14, 5, 2), (14, 7, 2), (14, 7, 3), (14, 19, 5), (14, 22, 9),
    (15, 7, 2), (15, 10, 3), (18, 1, 2), (18, 3, 2), (18, 5, 3), (24, 3, 2), (24, 5, 2),
    (26, 7, 2), (30, 1, 2), (30, 2, 3)}

/-- Definitional unfolding of `LehmerSequence.bhvSporadicLehmerTriplesGeSeven`. -/
lemma bhvSporadicLehmerTriplesGeSeven_def :
    bhvSporadicLehmerTriplesGeSeven =
      {(7, 1, 2), (7, 1, 5), (7, 3, 2), (7, 5, 3), (7, 13, 4), (7, 14, 9),
        (9, 5, 2), (9, 7, 2), (9, 7, 3),
        (13, 1, 2), (14, 3, 4), (14, 5, 2), (14, 7, 2), (14, 7, 3), (14, 19, 5), (14, 22, 9),
        (15, 7, 2), (15, 10, 3), (18, 1, 2), (18, 3, 2), (18, 5, 3), (24, 3, 2), (24, 5, 2),
        (26, 7, 2), (30, 1, 2), (30, 2, 3)} :=
  rfl

/-- `LehmerSequence.bhvSporadicLehmerTriplesGeSeven` contains exactly $26$ triples. -/
@[simp, grind =]
theorem card_bhvSporadicLehmerTriplesGeSeven :
    bhvSporadicLehmerTriplesGeSeven.card = 26 := by decide

/-- Every sporadic triple $(k, a, c_2) \in \mathcal{S}_{\mathrm{BHV}}^{\ge 7}$ satisfies
$7 \le k \le 30$, $a > 0$, $c_2 \ge 2$, $\gcd(|a|, |c_2|) = 1$, and $a - 4 c_2 < 0$. -/
theorem bounds_of_mem_bhvSporadicLehmerTriplesGeSeven {k : ℕ} {a c₂ : ℤ}
    (h : (k, a, c₂) ∈ bhvSporadicLehmerTriplesGeSeven) :
    7 ≤ k ∧ k ≤ 30 ∧ 0 < a ∧ 2 ≤ c₂ ∧ Nat.Coprime a.natAbs c₂.natAbs ∧ a - 4 * c₂ < 0 := by
  have hall : ∀ t ∈ bhvSporadicLehmerTriplesGeSeven,
      7 ≤ t.1 ∧ t.1 ≤ 30 ∧ 0 < t.2.1 ∧ 2 ≤ t.2.2 ∧
        Nat.Coprime t.2.1.natAbs t.2.2.natAbs ∧ t.2.1 - 4 * t.2.2 < 0 := by decide
  exact hall (k, a, c₂) h

/-- Complete Bilu–Hanrot–Voutier (2001) and Abouzaid (2006) classification predicate for
$k$-defective sign-normalized Lehmer parameter triples $(k, a, b)$ ($a = |c_1| > 0$, $k \ge 5$,
$k \ne 6$):
* for $k \ge 7$ with $k \notin \{8, 10, 12\}$, $(k, a, b)$ belongs to the $26$-element sporadic set
  `LehmerSequence.bhvSporadicLehmerTriplesGeSeven` (BHV 2001, Table 2);
* for $k \in \{5, 8, 10, 12\}$ and $a$ a perfect square (the Lucas case $a = P^2$), $(a, b)$
  belongs to the finite exceptional list of BHV (2001), Table 1, and Abouzaid (2006), Theorem 1.1;
* for $k \in \{5, 8, 10, 12\}$ and $a$ non-square, the $k$-th cyclotomic factor $\Phi_k(a, b)$
  satisfies the exact finite-value condition of BHV (2001), Table 4. -/
def IsBhvDefectiveLehmer (k : ℕ) (a b : ℤ) : Prop :=
  (k, a, b) ∈ bhvSporadicLehmerTriplesGeSeven ∨
  (k = 5 ∧ ((IsSquare a ∧ ((a = 1 ∧ b = -1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
      (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 11) ∨ (a = 144 ∧ b = 55) ∨ (a = 144 ∧ b = 377))) ∨
    (¬ IsSquare a ∧ ((a ^ 2 - 3 * a * b + b ^ 2).natAbs = 1 ∨
      (a ^ 2 - 3 * a * b + b ^ 2).natAbs = 5)))) ∨
  (k = 8 ∧ ((IsSquare a ∧ ((a = 1 ∧ b = 2) ∨ (a = 4 ∧ b = 7))) ∨
    (¬ IsSquare a ∧ ((a ^ 2 - 4 * a * b + 2 * b ^ 2).natAbs = 1 ∨
      (a ^ 2 - 4 * a * b + 2 * b ^ 2).natAbs = 2)))) ∨
  (k = 10 ∧ ((IsSquare a ∧ ((a = 4 ∧ b = 3) ∨ (a = 25 ∧ b = 7) ∨ (a = 25 ∧ b = 18))) ∨
    (¬ IsSquare a ∧ ((a ^ 2 - 5 * a * b + 5 * b ^ 2).natAbs = 1 ∨
      (a ^ 2 - 5 * a * b + 5 * b ^ 2).natAbs = 5)))) ∨
  (k = 12 ∧ ((IsSquare a ∧ ((a = 1 ∧ b = -1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
      (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 5) ∨ (a = 4 ∧ b = 15))) ∨
    (¬ IsSquare a ∧ ((a ^ 2 - 4 * a * b + b ^ 2).natAbs = 1 ∨
      (a ^ 2 - 4 * a * b + b ^ 2).natAbs = 2 ∨
      (a ^ 2 - 4 * a * b + b ^ 2).natAbs = 3 ∨
      (a ^ 2 - 4 * a * b + b ^ 2).natAbs = 6))))

/-- Definitional unfolding of `LehmerSequence.IsBhvDefectiveLehmer`. -/
lemma isBhvDefectiveLehmer_def (k : ℕ) (a b : ℤ) :
    IsBhvDefectiveLehmer k a b =
      ((k, a, b) ∈ bhvSporadicLehmerTriplesGeSeven ∨
      (k = 5 ∧ ((IsSquare a ∧ ((a = 1 ∧ b = -1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
          (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 11) ∨ (a = 144 ∧ b = 55) ∨ (a = 144 ∧ b = 377))) ∨
        (¬ IsSquare a ∧ ((a ^ 2 - 3 * a * b + b ^ 2).natAbs = 1 ∨
          (a ^ 2 - 3 * a * b + b ^ 2).natAbs = 5)))) ∨
      (k = 8 ∧ ((IsSquare a ∧ ((a = 1 ∧ b = 2) ∨ (a = 4 ∧ b = 7))) ∨
        (¬ IsSquare a ∧ ((a ^ 2 - 4 * a * b + 2 * b ^ 2).natAbs = 1 ∨
          (a ^ 2 - 4 * a * b + 2 * b ^ 2).natAbs = 2)))) ∨
      (k = 10 ∧ ((IsSquare a ∧ ((a = 4 ∧ b = 3) ∨ (a = 25 ∧ b = 7) ∨ (a = 25 ∧ b = 18))) ∨
        (¬ IsSquare a ∧ ((a ^ 2 - 5 * a * b + 5 * b ^ 2).natAbs = 1 ∨
          (a ^ 2 - 5 * a * b + 5 * b ^ 2).natAbs = 5)))) ∨
      (k = 12 ∧ ((IsSquare a ∧ ((a = 1 ∧ b = -1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
          (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 5) ∨ (a = 4 ∧ b = 15))) ∨
        (¬ IsSquare a ∧ ((a ^ 2 - 4 * a * b + b ^ 2).natAbs = 1 ∨
          (a ^ 2 - 4 * a * b + b ^ 2).natAbs = 2 ∨
          (a ^ 2 - 4 * a * b + b ^ 2).natAbs = 3 ∨
          (a ^ 2 - 4 * a * b + b ^ 2).natAbs = 6))))) :=
  rfl

/-- Logical unfolding of `LehmerSequence.IsBhvDefectiveLehmer`. -/
theorem isBhvDefectiveLehmer_iff {k : ℕ} {a b : ℤ} :
    IsBhvDefectiveLehmer k a b ↔
      (k, a, b) ∈ bhvSporadicLehmerTriplesGeSeven ∨
      (k = 5 ∧ ((IsSquare a ∧ ((a = 1 ∧ b = -1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
          (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 11) ∨ (a = 144 ∧ b = 55) ∨ (a = 144 ∧ b = 377))) ∨
        (¬ IsSquare a ∧ ((a ^ 2 - 3 * a * b + b ^ 2).natAbs = 1 ∨
          (a ^ 2 - 3 * a * b + b ^ 2).natAbs = 5)))) ∨
      (k = 8 ∧ ((IsSquare a ∧ ((a = 1 ∧ b = 2) ∨ (a = 4 ∧ b = 7))) ∨
        (¬ IsSquare a ∧ ((a ^ 2 - 4 * a * b + 2 * b ^ 2).natAbs = 1 ∨
          (a ^ 2 - 4 * a * b + 2 * b ^ 2).natAbs = 2)))) ∨
      (k = 10 ∧ ((IsSquare a ∧ ((a = 4 ∧ b = 3) ∨ (a = 25 ∧ b = 7) ∨ (a = 25 ∧ b = 18))) ∨
        (¬ IsSquare a ∧ ((a ^ 2 - 5 * a * b + 5 * b ^ 2).natAbs = 1 ∨
          (a ^ 2 - 5 * a * b + 5 * b ^ 2).natAbs = 5)))) ∨
      (k = 12 ∧ ((IsSquare a ∧ ((a = 1 ∧ b = -1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
          (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 5) ∨ (a = 4 ∧ b = 15))) ∨
        (¬ IsSquare a ∧ ((a ^ 2 - 4 * a * b + b ^ 2).natAbs = 1 ∨
          (a ^ 2 - 4 * a * b + b ^ 2).natAbs = 2 ∨
          (a ^ 2 - 4 * a * b + b ^ 2).natAbs = 3 ∨
          (a ^ 2 - 4 * a * b + b ^ 2).natAbs = 6)))) :=
  Iff.rfl

end LehmerSequence

end BhvSporadicTriples

section WardRealTheoremAndSharpness

namespace IsLehmerPair

open LehmerSequence

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

private lemma int_prime_dvd_of_dvd_pow_bhv {p : ℕ} (hp : p.Prime) {a : ℤ} {n : ℕ}
    (h : (p : ℤ) ∣ a ^ n) : (p : ℤ) ∣ a :=
  (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h

private lemma lehmerEntryVal_eq_one_of_dvd_c1 [IsLehmerPair ζ η c₁ c₂]
    {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) (hcop : Nat.Coprime q c₂.natAbs)
    (hqc₂ : ¬ (q : ℤ) ∣ c₂) (hqc₁ : (q : ℤ) ∣ c₁) (hr_ge13 : 13 ≤ lehmerRank c₁ c₂ q) :
    lehmerRank c₁ c₂ q = 2 * q ∧ lehmerEntryVal c₁ c₂ q = 1 := by
  have hq_int_ne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hq_ndisc : ¬ (q : ℤ) ∣ c₁ - 4 * c₂ := by
    intro hdisc
    have h4c₂ : (q : ℤ) ∣ 4 * c₂ := by
      have h := dvd_sub hqc₁ hdisc
      rwa [sub_sub_cancel] at h
    rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd h4c₂ with hq4 | hqc₂'
    · have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow (n := 2)
        (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hq4))
      exact hq_odd ((Nat.dvd_prime Nat.prime_two).mp hq2 |>.resolve_left hq.ne_one)
    · exact hqc₂ hqc₂'
  have hrank : lehmerRank c₁ c₂ q = 2 * q :=
    lehmerRank_eq_two_mul_of_not_dvd_disc_of_dvd_c1 ζ η hq hq_odd hcop hq_ndisc hqc₁
  have hk_ge : 13 ≤ 2 * q := hrank ▸ hr_ge13
  refine ⟨hrank, ?_⟩
  have : Fact q.Prime := ⟨hq⟩
  rw [lehmerEntryVal_def, hrank]
  have hu2q_ne : lehmerSeqInt c₁ c₂ (2 * q) ≠ 0 := lehmerSeqInt_ne_zero ζ η (by omega)
  have hq_dvd_u2q : (q : ℤ) ∣ lehmerSeqInt c₁ c₂ (2 * q) :=
    hrank ▸ dvd_lehmerSeqInt_lehmerRank c₁ hq.one_lt.le hcop
  have hge1 : 1 ≤ padicValInt q (lehmerSeqInt c₁ c₂ (2 * q)) :=
    ((padicValInt_dvd_iff 1 _).mp (by simpa using hq_dvd_u2q)).resolve_left hu2q_ne
  have hndvd_sq : ¬ (q : ℤ) ^ 2 ∣ lehmerSeqInt c₁ c₂ (2 * q) := by
    intro hqsq
    rw [lehmerSeqInt_two_mul ζ η q] at hqsq
    have hndvd_uq : ¬ (q : ℤ) ∣ lehmerSeqInt c₁ c₂ q := fun huq ↦ by
      have hle := lehmerRank_le_of_dvd hq.one_lt.le hcop hq.one_lt.le huq
      omega
    have hcop_uq : Nat.Coprime (q ^ 2) (lehmerSeqInt c₁ c₂ q).natAbs :=
      (hq.coprime_iff_not_dvd.mpr fun h ↦
        hndvd_uq (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))).pow_left 2
    have hqsq_nat : q ^ 2 ∣ (lehmerSeqInt c₁ c₂ q).natAbs *
        (lehmerCompanionInt c₁ c₂ q).natAbs := by
      rw [← Int.natAbs_mul]
      simpa [Int.natAbs_pow] using Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hqsq)
    have hqsq_vq : (q : ℤ) ^ 2 ∣ lehmerCompanionInt c₁ c₂ q := by
      simpa using Int.dvd_natAbs.mp
        (Int.natCast_dvd_natCast.mpr (hcop_uq.dvd_of_dvd_mul_left hqsq_nat))
    set s : ℕ := (q - 1) / 2
    have hq_eq : 2 * s + 1 = q := by obtain ⟨m, hm⟩ := hq.odd_of_ne_two hq_odd; omega
    have hs_ge3 : 3 ≤ s := by omega
    have hbin := two_pow_mul_lehmerCompanionInt_odd ζ η (c₁ := c₁) (c₂ := c₂) s
    have hqsq_lhs : (q : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j) : ℤ) * c₁ ^ (s - j) * (c₁ - 4 * c₂) ^ j := by
      rw [← hbin]
      exact dvd_mul_of_dvd_right (hq_eq ▸ hqsq_vq) _
    rw [Finset.sum_range_succ] at hqsq_lhs
    have hqsq_init : (q : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range s,
        ((2 * s + 1).choose (2 * j) : ℤ) * c₁ ^ (s - j) * (c₁ - 4 * c₂) ^ j := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      have hlt : j < s := Finset.mem_range.mp hj
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have hqsq_c1s : (q : ℤ) ^ 2 ∣ c₁ ^ (s - 0) :=
          dvd_trans (pow_dvd_pow_of_dvd hqc₁ 2) (pow_dvd_pow c₁ (by omega : 2 ≤ s - 0))
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqsq_c1s _) _
      · have hchoose_dvd : q ∣ (2 * s + 1).choose (2 * j) := by
          rw [hq_eq]
          exact hq.dvd_choose_self (by omega) (by omega)
        have h1 : (q : ℤ) ∣ ((2 * s + 1).choose (2 * j) : ℤ) :=
          Int.natCast_dvd_natCast.mpr hchoose_dvd
        have h2 : (q : ℤ) ∣ c₁ ^ (s - j) := dvd_pow hqc₁ (by omega)
        rw [sq]
        exact dvd_mul_of_dvd_left (mul_dvd_mul h1 h2) _
    have hqsq_last : (q : ℤ) ^ 2 ∣
        ((2 * s + 1).choose (2 * s) : ℤ) * c₁ ^ (s - s) * (c₁ - 4 * c₂) ^ s :=
      (dvd_add_right hqsq_init).mp hqsq_lhs
    have hchoose : (2 * s + 1).choose (2 * s) = q := by
      rw [← Nat.choose_symm (by omega : 2 * s ≤ 2 * s + 1),
        show 2 * s + 1 - 2 * s = 1 by omega, Nat.choose_one_right, hq_eq]
    rw [hchoose, Nat.sub_self, pow_zero, mul_one, sq] at hqsq_last
    have hq_disc_pow : (q : ℤ) ∣ (c₁ - 4 * c₂) ^ s :=
      (mul_dvd_mul_iff_left hq_int_ne).mp hqsq_last
    exact hq_ndisc (int_prime_dvd_of_dvd_pow_bhv hq hq_disc_pow)
  have hlt2 : ¬ 2 ≤ padicValInt q (lehmerSeqInt c₁ c₂ (2 * q)) := fun h ↦
    hndvd_sq (by simpa using (padicValInt_dvd_iff 2 _).mpr (Or.inr h))
  omega

private lemma lehmerEntryVal_eq_one_of_dvd_disc_c1 [IsLehmerPair ζ η c₁ c₂]
    {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) (hcop : Nat.Coprime q c₂.natAbs)
    (hnc₁ : ¬ (q : ℤ) ∣ c₁) (hdisc : (q : ℤ) ∣ c₁ - 4 * c₂)
    (hr_ge13 : 13 ≤ lehmerRank c₁ c₂ q) :
    lehmerRank c₁ c₂ q = q ∧ lehmerEntryVal c₁ c₂ q = 1 := by
  have hq_int_ne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hrank : lehmerRank c₁ c₂ q = q :=
    lehmerRank_eq_self_of_dvd_disc ζ η hq hq_odd hcop hdisc
  have hk_ge : 13 ≤ q := hrank ▸ hr_ge13
  refine ⟨hrank, ?_⟩
  have : Fact q.Prime := ⟨hq⟩
  rw [lehmerEntryVal_def, hrank]
  have huq_ne : lehmerSeqInt c₁ c₂ q ≠ 0 := lehmerSeqInt_ne_zero ζ η hq.one_lt.le
  have hq_dvd_uq : (q : ℤ) ∣ lehmerSeqInt c₁ c₂ q := by
    have hd := dvd_lehmerSeqInt_lehmerRank c₁ hq.one_lt.le hcop
    rwa [hrank] at hd
  have hge1 : 1 ≤ padicValInt q (lehmerSeqInt c₁ c₂ q) :=
    ((padicValInt_dvd_iff 1 _).mp (by simpa using hq_dvd_uq)).resolve_left huq_ne
  have hndvd_sq : ¬ (q : ℤ) ^ 2 ∣ lehmerSeqInt c₁ c₂ q := by
    intro hqsq
    set s : ℕ := (q - 1) / 2
    have hq_eq : 2 * s + 1 = q := by obtain ⟨m, hm⟩ := hq.odd_of_ne_two hq_odd; omega
    have hs_ge6 : 6 ≤ s := by omega
    have hbin := two_pow_mul_lehmerSeqInt_mul_odd_of_odd ζ η
      (c₁ := c₁) (c₂ := c₂) (d := 1) odd_one s
    rw [one_mul, lehmerCompanionInt_one, lehmerSeqInt_one] at hbin
    simp only [one_pow, mul_one] at hbin
    have hqsq_lhs : (q : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j + 1) : ℤ) * c₁ ^ (s - j) * (c₁ - 4 * c₂) ^ j := by
      rw [← hbin]
      exact dvd_mul_of_dvd_right (hq_eq ▸ hqsq) _
    rw [Finset.sum_range_succ'] at hqsq_lhs
    have hqsq_tail : (q : ℤ) ^ 2 ∣ ∑ i ∈ Finset.range s,
        ((2 * s + 1).choose (2 * (i + 1) + 1) : ℤ) * c₁ ^ (s - (i + 1)) *
          (c₁ - 4 * c₂) ^ (i + 1) := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      have hlt : i < s := Finset.mem_range.mp hi
      by_cases his : i + 1 = s
      · have hqsq_disc : (q : ℤ) ^ 2 ∣ (c₁ - 4 * c₂) ^ (i + 1) := by
          rw [his]
          exact dvd_trans (pow_dvd_pow_of_dvd hdisc 2) (pow_dvd_pow _ (by omega : 2 ≤ s))
        exact dvd_mul_of_dvd_right hqsq_disc _
      · have hchoose_dvd : q ∣ (2 * s + 1).choose (2 * (i + 1) + 1) := by
          rw [hq_eq]
          exact hq.dvd_choose_self (by omega) (by omega)
        have h1 : (q : ℤ) ∣ ((2 * s + 1).choose (2 * (i + 1) + 1) : ℤ) :=
          Int.natCast_dvd_natCast.mpr hchoose_dvd
        have h2 : (q : ℤ) ∣ (c₁ - 4 * c₂) ^ (i + 1) := dvd_pow hdisc (by omega)
        rw [sq]
        exact mul_dvd_mul (dvd_mul_of_dvd_left h1 _) h2
    have hqsq_first : (q : ℤ) ^ 2 ∣
        ((2 * s + 1).choose (2 * 0 + 1) : ℤ) * c₁ ^ (s - 0) * (c₁ - 4 * c₂) ^ 0 :=
      (dvd_add_right hqsq_tail).mp hqsq_lhs
    rw [mul_zero, zero_add, Nat.choose_one_right, Nat.sub_zero, pow_zero, mul_one,
      hq_eq, sq (q : ℤ)] at hqsq_first
    have hq_c1_pow : (q : ℤ) ∣ c₁ ^ s := (mul_dvd_mul_iff_left hq_int_ne).mp hqsq_first
    exact hnc₁ (int_prime_dvd_of_dvd_pow_bhv hq hq_c1_pow)
  have hlt2 : ¬ 2 ≤ padicValInt q (lehmerSeqInt c₁ c₂ q) := fun h ↦
    hndvd_sq (by simpa using (padicValInt_dvd_iff 2 _).mpr (Or.inr h))
  omega

private lemma rank_and_coprime_of_dvd_intrinsic_c1 [IsLehmerPair ζ η c₁ c₂]
    {k q : ℕ} (hk : 13 ≤ k) (hq : q.Prime) (hq_pi : q ∣ lehmerIntrinsicPart c₁ c₂ k) :
    lehmerRank c₁ c₂ q = k ∧ Nat.Coprime q c₂.natAbs ∧ ¬ (q : ℤ) ∣ c₂ ∧ q ≠ 2 := by
  have hpi_pos := lehmerIntrinsicPart_pos c₁ c₂ k
  have hfac_pos : 0 < (lehmerIntrinsicPart c₁ c₂ k).factorization q :=
    hq.factorization_pos_of_dvd (by omega) hq_pi
  rw [factorization_lehmerIntrinsicPart ζ η (by omega) hq] at hfac_pos
  have hr_eq : lehmerRank c₁ c₂ q = k := by
    by_contra hne
    simp [hne] at hfac_pos
  have hr_pos : 1 ≤ lehmerRank c₁ c₂ q := by omega
  have hcop : Nat.Coprime q c₂.natAbs := (pos_and_coprime_of_lehmerRank_pos hr_pos).2
  have hqc₂ : ¬ (q : ℤ) ∣ c₂ := fun hc₂ ↦
    hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hc₂)))
  have hq_odd : q ≠ 2 := by
    rintro rfl
    have h2le4 := lehmerRank_two_le_four (c₁ := c₁) ζ η hcop
    omega
  exact ⟨hr_eq, hcop, hqc₂, hq_odd⟩

private lemma maxPrimeFac_div_gcd_three_eq {k ℓ₀ : ℕ} (hk : 13 ≤ k)
    (hℓ₀ : ℓ₀.Prime) (hk_eq : k = 2 * ℓ₀ ∨ k = ℓ₀) :
    (k / Nat.gcd k 3).maxPrimeFac = ℓ₀ := by
  have hℓ₀_ge7 : 7 ≤ ℓ₀ := by rcases hk_eq with rfl | rfl <;> omega
  have hcop_ℓ₀3 : Nat.Coprime ℓ₀ 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr fun h3 ↦ by
    have := ((Nat.dvd_prime hℓ₀).mp h3).resolve_left (by decide)
    omega).symm
  have hcop3 : Nat.Coprime k 3 := by
    rcases hk_eq with rfl | rfl
    · exact Nat.Coprime.mul_left (by decide) hcop_ℓ₀3
    · exact hcop_ℓ₀3
  rw [hcop3.gcd_eq_one, Nat.div_one]
  rcases hk_eq with rfl | rfl
  · refine le_antisymm ((Nat.maxPrimeFac_le_iff (by omega)).mpr fun q hq hq2 ↦ ?_)
      (Nat.le_maxPrimeFac (by omega) hℓ₀ (dvd_mul_left ℓ₀ 2))
    rcases hq.dvd_mul.mp hq2 with hq2' | hqℓ₀
    · exact (Nat.le_of_dvd (by decide) hq2').trans (by omega)
    · exact Nat.le_of_dvd hℓ₀.pos hqℓ₀
  · exact le_antisymm Nat.maxPrimeFac_le (Nat.le_maxPrimeFac hℓ₀.ne_zero hℓ₀ dvd_rfl)

/-- Ward's (1955) real primitive divisor theorem for Lehmer sequences: whenever
$(\zeta, \eta, c_1, c_2)$ is a Lehmer pair with $c_1 > 0$ and $c_1 - 4 c_2 > 0$, every index
$k \ge 13$ admits a primitive prime divisor $p$ of $\widetilde{u}_k(c_1, c_2)$ (including
$(p : \mathbb{Z}) \nmid c_1 (c_1 - 4 c_2)$).

Reference: Morgan Ward (1955), *The intrinsic divisors of Lehmer numbers*, Ann. of Math. (2) 62,
230–236. -/
theorem exists_isLehmerPrimitiveDivisor_of_real [IsLehmerPair ζ η c₁ c₂]
    (hc₁ : 0 < c₁) (hdisc : 0 < c₁ - 4 * c₂) {k : ℕ} (hk : 13 ≤ k) :
    ∃ p : ℕ, IsLehmerPrimitiveDivisor c₁ c₂ k p := by
  by_cases hex : ∃ p : ℕ, p.Prime ∧ p ∣ lehmerIntrinsicPart c₁ c₂ k ∧
      ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂)
  · obtain ⟨p, hp, hp_pi, hndvd_prod⟩ := hex
    obtain ⟨hr_eq, hcop, _, _⟩ :=
      rank_and_coprime_of_dvd_intrinsic_c1 (ζ := ζ) (η := η) hk hp hp_pi
    have hdvd_uk : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ k :=
      hr_eq ▸ dvd_lehmerSeqInt_lehmerRank c₁ hp.one_lt.le hcop
    refine ⟨p, ?_⟩
    rw [isLehmerPrimitiveDivisor_iff]
    refine ⟨hp, hdvd_uk, hndvd_prod, fun j hj1 hjk hdvd_uj ↦ ?_⟩
    have hle := lehmerRank_le_of_dvd hp.one_lt.le hcop hj1 hdvd_uj
    omega
  · exfalso
    have hcase : ∀ q : ℕ, q.Prime → q ∣ lehmerIntrinsicPart c₁ c₂ k →
        (k = 2 * q ∨ k = q) ∧ lehmerEntryVal c₁ c₂ q = 1 := by
      intro q hq hq_pi
      have hprod : (q : ℤ) ∣ c₁ * (c₁ - 4 * c₂) := by
        by_contra hnd
        exact hex ⟨q, hq, hq_pi, hnd⟩
      obtain ⟨hr_eq, hcop, hqc₂, hq_odd⟩ :=
        rank_and_coprime_of_dvd_intrinsic_c1 (ζ := ζ) (η := η) hk hq hq_pi
      by_cases hqc₁ : (q : ℤ) ∣ c₁
      · obtain ⟨hrank, hval⟩ := lehmerEntryVal_eq_one_of_dvd_c1 (ζ := ζ) (η := η)
          hq hq_odd hcop hqc₂ hqc₁ (hr_eq.symm ▸ hk)
        exact ⟨Or.inl (hr_eq.symm.trans hrank), hval⟩
      · have hqD : (q : ℤ) ∣ c₁ - 4 * c₂ :=
          ((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hprod).resolve_left hqc₁
        obtain ⟨hrank, hval⟩ := lehmerEntryVal_eq_one_of_dvd_disc_c1 (ζ := ζ) (η := η)
          hq hq_odd hcop hqc₁ hqD (hr_eq.symm ▸ hk)
        exact ⟨Or.inr (hr_eq.symm.trans hrank), hval⟩
    have hpi_gt1 := one_lt_lehmerIntrinsicPart_of_real (ζ := ζ) (η := η) hc₁ hdisc hk
    obtain ⟨ℓ₀, hℓ₀, hℓ₀_pi⟩ :=
      Nat.exists_prime_and_dvd (by omega : lehmerIntrinsicPart c₁ c₂ k ≠ 1)
    obtain ⟨hr₀_eq, _, _, hℓ₀_odd⟩ :=
      rank_and_coprime_of_dvd_intrinsic_c1 (ζ := ζ) (η := η) hk hℓ₀ hℓ₀_pi
    obtain ⟨hk_eq, hκ₁⟩ := hcase ℓ₀ hℓ₀ hℓ₀_pi
    have huniq : ∀ q : ℕ, q.Prime → q ∣ lehmerIntrinsicPart c₁ c₂ k → q = ℓ₀ := by
      intro q hq hq_pi
      obtain ⟨_, _, _, hq_odd⟩ :=
        rank_and_coprime_of_dvd_intrinsic_c1 (ζ := ζ) (η := η) hk hq hq_pi
      obtain ⟨hk_q, _⟩ := hcase q hq hq_pi
      rcases hk_eq with rfl | rfl <;> rcases hk_q with hkq | hkq
      · omega
      · exact absurd (((Nat.dvd_prime hq).mp ⟨ℓ₀, hkq.symm⟩).resolve_left (by decide)) hq_odd.symm
      · exact absurd (((Nat.dvd_prime hℓ₀).mp ⟨q, hkq⟩).resolve_left (by decide)) hℓ₀_odd.symm
      · exact hkq.symm
    have hpi_eq : lehmerIntrinsicPart c₁ c₂ k = ℓ₀ := by
      refine Nat.eq_of_factorization_eq (by omega) hℓ₀.ne_zero fun q ↦ ?_
      by_cases hq : q.Prime
      · by_cases hqℓ₀ : q = ℓ₀
        · subst hqℓ₀
          rw [factorization_lehmerIntrinsicPart ζ η (by omega) hq,
            ite_eq_left_iff.mpr fun hne ↦ absurd hr₀_eq hne, hκ₁, hq.factorization_self]
        · have hq_ndvd_pi : ¬ q ∣ lehmerIntrinsicPart c₁ c₂ k := fun hdiv ↦
            hqℓ₀ (huniq q hq hdiv)
          rw [Nat.factorization_eq_zero_of_not_dvd hq_ndvd_pi,
            Nat.factorization_eq_zero_of_not_dvd fun hqℓ ↦
              hqℓ₀ (((Nat.dvd_prime hℓ₀).mp hqℓ).resolve_left hq.ne_one)]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
    have hmax_eq : (k / Nat.gcd k 3).maxPrimeFac = ℓ₀ :=
      maxPrimeFac_div_gcd_three_eq hk hℓ₀ hk_eq
    have hextr_eq : lehmerExtrinsicFactor c₁ c₂ k = 1 := by
      rcases lehmerExtrinsicFactor_eq_one_or_maxPrimeFac (c₁ := c₁) (c₂ := c₂) ζ η hk with
          h1 | hQ
      · exact h1
      · exfalso
        have hfac_zero := factorization_lehmerExtrinsicFactor
          (c₁ := c₁) (c₂ := c₂) ζ η (k := k) (by omega) hℓ₀
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd hr₀_eq hne, hQ, hmax_eq,
          hℓ₀.factorization_self] at hfac_zero
        omega
    have hmul := natAbs_lehmerCyclotomicInt_eq_mul_lehmerIntrinsicPart (c₁ := c₁) (c₂ := c₂) ζ η k
    rw [hextr_eq, one_mul, hpi_eq] at hmul
    have hlt := maxPrimeFac_lt_natAbs_lehmerCyclotomicInt_of_real (ζ := ζ) (η := η) hc₁ hdisc hk
    omega

end IsLehmerPair

private lemma exists_isLehmerPair_of_pos_of_disc_neg {a c₂ : ℤ}
    (ha : 0 < a) (hc₂ : 2 ≤ c₂) (hcop : Nat.Coprime a.natAbs c₂.natAbs)
    (hdisc : a - 4 * c₂ < 0) :
    ∃ ζ η : ℂ, IsLehmerPair ζ η a c₂ := by
  set r₁ : ℝ := Real.sqrt (a : ℝ)
  set r₂ : ℝ := Real.sqrt ((4 * c₂ - a : ℤ) : ℝ)
  have hr₁_sq : ((r₁ : ℂ) ^ 2) = (a : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by exact_mod_cast ha.le)
  have hr₂_sq : ((r₂ : ℂ) ^ 2) = ((4 * c₂ - a : ℤ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ 4 * c₂ - a))
  let ζ : ℂ := ((r₁ : ℂ) + Complex.I * (r₂ : ℂ)) / 2
  let η : ℂ := ((r₁ : ℂ) - Complex.I * (r₂ : ℂ)) / 2
  have hadd_sq : (ζ + η) ^ 2 = (a : ℂ) := by
    calc (ζ + η) ^ 2 = (r₁ : ℂ) ^ 2 := by dsimp [ζ, η]; ring
      _ = (a : ℂ) := hr₁_sq
  have hmul : ζ * η = (c₂ : ℂ) := by
    calc ζ * η = ((r₁ : ℂ) ^ 2 - Complex.I ^ 2 * (r₂ : ℂ) ^ 2) / 4 := by dsimp [ζ, η]; ring
      _ = (c₂ : ℂ) := by rw [Complex.I_sq, hr₁_sq, hr₂_sq]; push_cast; ring
  have hc₂_ne : (c₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hζ_ne : ζ ≠ 0 := left_ne_zero_of_mul (hmul.symm ▸ hc₂_ne)
  have hη_ne : η ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hc₂_ne)
  have hnorm_eq : ‖η‖ = ‖ζ‖ := by
    have hconj : starRingEnd ℂ ζ = η := by
      dsimp [ζ, η]
      simp [sub_eq_add_neg, map_ofNat]
    rw [← hconj, Complex.norm_conj]
  refine ⟨ζ, η, ⟨hadd_sq, hmul, by omega, by omega, hcop, hnorm_eq.le, fun {m} hm hpow ↦ ?_⟩⟩
  set z : ℂ := ζ / η
  have hz_int : IsIntegral ℤ z :=
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [hpow]⟩
  have hz_inv : z⁻¹ = z ^ (m - 1) :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel hm, hpow])).symm
  have hsum : z + z⁻¹ = (((a : ℚ) / (c₂ : ℚ) - 2 : ℚ) : ℂ) := by
    rw [inv_div]
    dsimp [z]
    push_cast
    have h1 : ζ ^ 2 + η ^ 2 = (ζ + η) ^ 2 - 2 * (ζ * η) := by ring
    field_simp [hζ_ne, hη_ne, hc₂_ne]
    rw [h1, hadd_sq, hmul]
    ring
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp <| (isIntegral_algebraMap_iff
    (A := ℚ) (B := ℂ)).mp (hsum ▸ hz_int.add (hz_inv ▸ hz_int.pow (m - 1)))
  have hmul_int : (n + 2) * c₂ = a := by
    have hc₂_q : (c₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    exact_mod_cast (by
      have hn' : (n : ℚ) = (a : ℚ) / (c₂ : ℚ) - 2 := hn
      push_cast; field_simp [hc₂_q] at hn' ⊢; linarith :
      ((n + 2 : ℤ) : ℚ) * (c₂ : ℚ) = ((a : ℤ) : ℚ))
  have hdvd_nat : c₂.natAbs ∣ a.natAbs :=
    Int.natAbs_dvd_natAbs.mpr ⟨n + 2, by linarith⟩
  have hdvd1 : c₂.natAbs ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_nat dvd_rfl
  have hle1 : c₂.natAbs ≤ 1 := Nat.le_of_dvd (by decide) hdvd1
  omega

namespace LehmerSequence

/-- Sharpness witness at $(c_1, c_2) = (1, 2)$ and $k = 13$: $(1, 2)$ is realized by a Lehmer pair,
$(13, 1, 2) \in \mathcal{S}_{\mathrm{BHV}}$, and $\widetilde{u}_{13}(1, 2) = -1$ admits no
primitive prime divisor. -/
theorem not_exists_isLehmerPrimitiveDivisor_one_two_thirteen :
    (∃ ζ η : ℂ, IsLehmerPair ζ η 1 2) ∧
      (13, (1 : ℤ), (2 : ℤ)) ∈ bhvSporadicLehmerTriples ∧
      ¬ ∃ p : ℕ, IsLehmerPrimitiveDivisor 1 2 13 p := by
  obtain ⟨hex, _, _, _, hno⟩ := not_exists_prime_dvd_lehmerSeqInt_one_two_thirteen
  refine ⟨hex, by decide, ?_⟩
  rintro ⟨p, hp⟩
  rw [isLehmerPrimitiveDivisor_iff] at hp
  exact hno ⟨p, hp.1, hp.2.1⟩

/-- Sharpness witness at $(c_1, c_2) = (-1, -2)$ and $k = 13$: $(-1, -2)$ is realized by a Lehmer
pair, $(13, -1, -2) \notin \mathcal{S}_{\mathrm{BHV}}$, and $\widetilde{u}_{13}(-1, -2) = -1$
admits no primitive prime divisor, demonstrating necessity of the sign normalization
$(c_1, c_2) \mapsto (-c_1, -c_2)$ when $c_1 < 0$. -/
theorem not_exists_isLehmerPrimitiveDivisor_neg_one_neg_two_thirteen :
    (∃ ζ η : ℂ, IsLehmerPair ζ η (-1) (-2)) ∧
      (13, (-1 : ℤ), (-2 : ℤ)) ∉ bhvSporadicLehmerTriples ∧
      ¬ ∃ p : ℕ, IsLehmerPrimitiveDivisor (-1) (-2) 13 p := by
  obtain ⟨hex, _, _, _, hno⟩ := not_exists_prime_dvd_lehmerSeqInt_neg_one_neg_two_thirteen
  refine ⟨hex, by decide, ?_⟩
  rintro ⟨p, hp⟩
  rw [isLehmerPrimitiveDivisor_iff] at hp
  exact hno ⟨p, hp.1, hp.2.1⟩

/-- Sharpness witness at $(c_1, c_2) = (1, 2)$ and $k = 30$ (demonstrating sharpness of the uniform
threshold $31 \le k$): $(1, 2)$ is realized by a Lehmer pair, while
$\widetilde{u}_{30}(1, 2) = -24475 = -5^2 \cdot 11 \cdot 89$ has prime divisors $5, 11, 89$ already
dividing $\widetilde{u}_6(1, 2) = 5$, $\widetilde{u}_{10}(1, 2) = -11$, and
$\widetilde{u}_{15}(1, 2) = -89$, so no primitive prime divisor exists at $k = 30$. -/
theorem not_exists_isLehmerPrimitiveDivisor_one_two_thirty :
    (∃ ζ η : ℂ, IsLehmerPair ζ η 1 2) ∧
      ¬ ∃ p : ℕ, IsLehmerPrimitiveDivisor 1 2 30 p := by
  refine ⟨not_exists_prime_dvd_lehmerSeqInt_one_two_thirteen.1, ?_⟩
  rintro ⟨p, hprim⟩
  rw [isLehmerPrimitiveDivisor_iff] at hprim
  obtain ⟨hp, hdvd30, _, hlt⟩ := hprim
  have hu30 : (lehmerSeqInt 1 2 30).natAbs = 5 ^ 2 * (11 * 89) := by decide
  have hnat : p ∣ 5 ^ 2 * (11 * 89) :=
    hu30 ▸ Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd30)
  rcases hp.dvd_mul.mp hnat with h5pow | h11_89
  · have hp5 : p = 5 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow h5pow)).resolve_left
        hp.ne_one
    exact hlt 6 (by decide) (by decide) (by rw [hp5]; decide)
  · rcases hp.dvd_mul.mp h11_89 with h11 | h89
    · have hp11 : p = 11 :=
        ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp h11).resolve_left hp.ne_one
      exact hlt 10 (by decide) (by decide) (by rw [hp11]; decide)
    · have hp89 : p = 89 :=
        ((Nat.dvd_prime (by decide : Nat.Prime 89)).mp h89).resolve_left hp.ne_one
      exact hlt 15 (by decide) (by decide) (by rw [hp89]; decide)

/-- Every triple $(k, a, c_2) \in \mathcal{S}_{\mathrm{BHV}}$ is realized by a Lehmer pair and
admits no primitive prime divisor at index $k$ (proved in Lean with standard Lean axioms). -/
theorem not_exists_isLehmerPrimitiveDivisor_of_mem_bhvSporadicLehmerTriples
    {k : ℕ} {a c₂ : ℤ} (h : (k, a, c₂) ∈ bhvSporadicLehmerTriples) :
    (∃ ζ η : ℂ, IsLehmerPair ζ η a c₂) ∧ ¬ ∃ p : ℕ, IsLehmerPrimitiveDivisor a c₂ k p := by
  obtain ⟨_, _, ha, hc₂, hcop, hdisc⟩ := bounds_of_mem_bhvSporadicLehmerTriples h
  refine ⟨exists_isLehmerPair_of_pos_of_disc_neg ha hc₂ hcop hdisc, ?_⟩
  have hall : ∀ t ∈ bhvSporadicLehmerTriples,
      (lehmerSeqInt t.2.1 t.2.2 t.1).natAbs ∣
        ((t.2.1 * (t.2.1 - 4 * t.2.2)).natAbs *
          ∏ d ∈ t.1.properDivisors.erase 0, (lehmerSeqInt t.2.1 t.2.2 d).natAbs) ^ 3 := by
    decide
  have hdvd_cube := hall (k, a, c₂) h
  rintro ⟨p, hprim⟩
  rw [isLehmerPrimitiveDivisor_iff] at hprim
  obtain ⟨hp, hdvd_k, hndvd_prod, hlt⟩ := hprim
  have hp_uk : p ∣ (lehmerSeqInt a c₂ k).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd_k)
  have hp_base : p ∣ (a * (a - 4 * c₂)).natAbs *
      ∏ d ∈ k.properDivisors.erase 0, (lehmerSeqInt a c₂ d).natAbs :=
    hp.dvd_of_dvd_pow (dvd_trans hp_uk hdvd_cube)
  rcases hp.dvd_mul.mp hp_base with hp_disc | hp_prod
  · exact hndvd_prod (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hp_disc))
  · obtain ⟨d, hd_mem, hpd⟩ := Prime.exists_mem_finset_dvd hp.prime hp_prod
    have hd_ne0 : d ≠ 0 := (Finset.mem_erase.mp hd_mem).1
    have hd_lt : d < k := (Nat.mem_properDivisors.mp (Finset.mem_erase.mp hd_mem).2).2
    exact hlt d (Nat.pos_of_ne_zero hd_ne0) hd_lt
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpd))

/-- Every triple $(k, a, c_2) \in \mathcal{S}_{\mathrm{BHV}}^{\ge 7}$ is realized by a Lehmer
pair and admits no primitive prime divisor at index $k$ (proved in Lean with standard Lean
axioms). -/
theorem not_exists_isLehmerPrimitiveDivisor_of_mem_bhvSporadicLehmerTriplesGeSeven
    {k : ℕ} {a c₂ : ℤ} (h : (k, a, c₂) ∈ bhvSporadicLehmerTriplesGeSeven) :
    (∃ ζ η : ℂ, IsLehmerPair ζ η a c₂) ∧ ¬ ∃ p : ℕ, IsLehmerPrimitiveDivisor a c₂ k p := by
  obtain ⟨_, _, ha, hc₂, hcop, hdisc⟩ := bounds_of_mem_bhvSporadicLehmerTriplesGeSeven h
  refine ⟨exists_isLehmerPair_of_pos_of_disc_neg ha hc₂ hcop hdisc, ?_⟩
  have hall : ∀ t ∈ bhvSporadicLehmerTriplesGeSeven,
      (lehmerSeqInt t.2.1 t.2.2 t.1).natAbs ∣
        ((t.2.1 * (t.2.1 - 4 * t.2.2)).natAbs *
          ∏ d ∈ t.1.properDivisors.erase 0, (lehmerSeqInt t.2.1 t.2.2 d).natAbs) ^ 3 := by
    decide
  have hdvd_cube := hall (k, a, c₂) h
  rintro ⟨p, hprim⟩
  rw [isLehmerPrimitiveDivisor_iff] at hprim
  obtain ⟨hp, hdvd_k, hndvd_prod, hlt⟩ := hprim
  have hp_uk : p ∣ (lehmerSeqInt a c₂ k).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd_k)
  have hp_base : p ∣ (a * (a - 4 * c₂)).natAbs *
      ∏ d ∈ k.properDivisors.erase 0, (lehmerSeqInt a c₂ d).natAbs :=
    hp.dvd_of_dvd_pow (dvd_trans hp_uk hdvd_cube)
  rcases hp.dvd_mul.mp hp_base with hp_disc | hp_prod
  · exact hndvd_prod (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hp_disc))
  · obtain ⟨d, hd_mem, hpd⟩ := Prime.exists_mem_finset_dvd hp.prime hp_prod
    have hd_ne0 : d ≠ 0 := (Finset.mem_erase.mp hd_mem).1
    have hd_lt : d < k := (Nat.mem_properDivisors.mp (Finset.mem_erase.mp hd_mem).2).2
    exact hlt d (Nat.pos_of_ne_zero hd_ne0) hd_lt
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpd))

private lemma lehmerSeqInt_three_eq (a b : ℤ) : lehmerSeqInt a b 3 = a - b :=
  lehmerSeqInt_three a b

private lemma lehmerSeqInt_four_eq (a b : ℤ) : lehmerSeqInt a b 4 = a - 2 * b :=
  lehmerSeqInt_four a b

private lemma lehmerSeqInt_five_eq (a b : ℤ) :
    lehmerSeqInt a b 5 = a ^ 2 - 3 * a * b + b ^ 2 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, lehmerSeqInt_add_two_of_odd a b (by decide : Odd 3),
    lehmerSeqInt_four, lehmerSeqInt_three]
  ring

private lemma lehmerSeqInt_six_eq (a b : ℤ) :
    lehmerSeqInt a b 6 = (a - b) * (a - 3 * b) := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, lehmerSeqInt_add_two_of_even a b (by decide : Even 4),
    lehmerSeqInt_five_eq, lehmerSeqInt_four]
  ring

private lemma lehmerSeqInt_seven_eq (a b : ℤ) :
    lehmerSeqInt a b 7 = a ^ 3 - 5 * a ^ 2 * b + 6 * a * b ^ 2 - b ^ 3 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, lehmerSeqInt_add_two_of_odd a b (by decide : Odd 5),
    lehmerSeqInt_six_eq, lehmerSeqInt_five_eq]
  ring

private lemma lehmerSeqInt_eight_eq (a b : ℤ) :
    lehmerSeqInt a b 8 = lehmerSeqInt a b 4 * (a ^ 2 - 4 * a * b + 2 * b ^ 2) := by
  rw [show (8 : ℕ) = 6 + 2 from rfl, lehmerSeqInt_add_two_of_even a b (by decide : Even 6),
    lehmerSeqInt_seven_eq, lehmerSeqInt_six_eq, lehmerSeqInt_four]
  ring

private lemma lehmerSeqInt_nine_eq (a b : ℤ) :
    lehmerSeqInt a b 9 = a * lehmerSeqInt a b 8 - b * lehmerSeqInt a b 7 :=
  lehmerSeqInt_add_two_of_odd a b (by decide : Odd 7)

private lemma lehmerSeqInt_ten_eq (a b : ℤ) :
    lehmerSeqInt a b 10 = lehmerSeqInt a b 5 * (a ^ 2 - 5 * a * b + 5 * b ^ 2) := by
  rw [show (10 : ℕ) = 8 + 2 from rfl, lehmerSeqInt_add_two_of_even a b (by decide : Even 8),
    lehmerSeqInt_nine_eq, lehmerSeqInt_eight_eq, lehmerSeqInt_seven_eq, lehmerSeqInt_five_eq,
    lehmerSeqInt_four]
  ring

private lemma lehmerSeqInt_eleven_eq (a b : ℤ) :
    lehmerSeqInt a b 11 = a * lehmerSeqInt a b 10 - b * lehmerSeqInt a b 9 :=
  lehmerSeqInt_add_two_of_odd a b (by decide : Odd 9)

private lemma lehmerSeqInt_twelve_eq (a b : ℤ) :
    lehmerSeqInt a b 12 =
      lehmerSeqInt a b 6 * lehmerSeqInt a b 4 * (a ^ 2 - 4 * a * b + b ^ 2) := by
  rw [show (12 : ℕ) = 10 + 2 from rfl, lehmerSeqInt_add_two_of_even a b (by decide : Even 10),
    lehmerSeqInt_eleven_eq, lehmerSeqInt_ten_eq, lehmerSeqInt_nine_eq, lehmerSeqInt_eight_eq,
    lehmerSeqInt_seven_eq, lehmerSeqInt_six_eq, lehmerSeqInt_five_eq, lehmerSeqInt_four]
  ring

/-- Unconditional converse to `LehmerSequence.biluHanrotVoutier_ge_five` (proved in Lean with
standard Lean axioms): every triple $(k, a, b)$ satisfying `LehmerSequence.IsBhvDefectiveLehmer`
admits no primitive prime divisor of $\widetilde{u}_k(a, b)$. -/
theorem not_exists_isLehmerPrimitiveDivisor_of_isBhvDefectiveLehmer
    {k : ℕ} {a b : ℤ} (h : IsBhvDefectiveLehmer k a b) :
    ¬ ∃ p : ℕ, IsLehmerPrimitiveDivisor a b k p := by
  rcases h with hmem | ⟨rfl, h5⟩ | ⟨rfl, h8⟩ | ⟨rfl, h10⟩ | ⟨rfl, h12⟩
  · exact (not_exists_isLehmerPrimitiveDivisor_of_mem_bhvSporadicLehmerTriplesGeSeven hmem).2
  · have hphi : (a ^ 2 - 3 * a * b + b ^ 2).natAbs = 1 ∨
        (a ^ 2 - 3 * a * b + b ^ 2).natAbs = 5 := by
      rcases h5 with ⟨_, hcases⟩ | ⟨_, hphi⟩
      · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · exact hphi
    rintro ⟨p, hprim⟩
    rw [isLehmerPrimitiveDivisor_iff] at hprim
    obtain ⟨hp, hdvd, hndvd_prod, _⟩ := hprim
    rw [lehmerSeqInt_five_eq] at hdvd
    have hp_nat : p ∣ (a ^ 2 - 3 * a * b + b ^ 2).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd)
    rcases hphi with h1 | h5'
    · rw [h1] at hp_nat; exact hp.not_dvd_one hp_nat
    · rw [h5'] at hp_nat
      have hp5 : p = 5 :=
        ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hp_nat).resolve_left hp.ne_one
      subst hp5
      have h5_sq : (5 : ℤ) ∣ (a - 4 * b) ^ 2 := by
        have hid : (a - 4 * b) ^ 2 = (a ^ 2 - 3 * a * b + b ^ 2) - 5 * (b * (a - 3 * b)) := by
          ring
        rw [hid]; exact dvd_sub hdvd (dvd_mul_right 5 _)
      have h5_disc : (5 : ℤ) ∣ a - 4 * b :=
        (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)).dvd_of_dvd_pow h5_sq
      exact hndvd_prod (dvd_mul_of_dvd_right h5_disc a)
  · have hphi : (a ^ 2 - 4 * a * b + 2 * b ^ 2).natAbs = 1 ∨
        (a ^ 2 - 4 * a * b + 2 * b ^ 2).natAbs = 2 := by
      rcases h8 with ⟨_, hcases⟩ | ⟨_, hphi⟩
      · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · exact hphi
    rintro ⟨p, hprim⟩
    rw [isLehmerPrimitiveDivisor_iff] at hprim
    obtain ⟨hp, hdvd, hndvd_prod, hlt⟩ := hprim
    rw [lehmerSeqInt_eight_eq] at hdvd
    have hp_phi : (p : ℤ) ∣ a ^ 2 - 4 * a * b + 2 * b ^ 2 :=
      ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd).resolve_left
        (hlt 4 (by decide) (by decide))
    have hp_nat : p ∣ (a ^ 2 - 4 * a * b + 2 * b ^ 2).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hp_phi)
    rcases hphi with h1 | h2
    · rw [h1] at hp_nat; exact hp.not_dvd_one hp_nat
    · rw [h2] at hp_nat
      have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hp_nat).resolve_left hp.ne_one
      subst hp2
      have h2_sq : (2 : ℤ) ∣ a ^ 2 := by
        have hid : a ^ 2 = (a ^ 2 - 4 * a * b + 2 * b ^ 2) - 2 * (b * (b - 2 * a)) := by ring
        rw [hid]; exact dvd_sub hp_phi (dvd_mul_right 2 _)
      have h2_a : (2 : ℤ) ∣ a :=
        (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2_sq
      exact hndvd_prod (dvd_mul_of_dvd_left h2_a _)
  · have hphi : (a ^ 2 - 5 * a * b + 5 * b ^ 2).natAbs = 1 ∨
        (a ^ 2 - 5 * a * b + 5 * b ^ 2).natAbs = 5 := by
      rcases h10 with ⟨_, hcases⟩ | ⟨_, hphi⟩
      · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · exact hphi
    rintro ⟨p, hprim⟩
    rw [isLehmerPrimitiveDivisor_iff] at hprim
    obtain ⟨hp, hdvd, hndvd_prod, hlt⟩ := hprim
    rw [lehmerSeqInt_ten_eq] at hdvd
    have hp_phi : (p : ℤ) ∣ a ^ 2 - 5 * a * b + 5 * b ^ 2 :=
      ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd).resolve_left
        (hlt 5 (by decide) (by decide))
    have hp_nat : p ∣ (a ^ 2 - 5 * a * b + 5 * b ^ 2).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hp_phi)
    rcases hphi with h1 | h5'
    · rw [h1] at hp_nat; exact hp.not_dvd_one hp_nat
    · rw [h5'] at hp_nat
      have hp5 : p = 5 :=
        ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hp_nat).resolve_left hp.ne_one
      subst hp5
      have h5_sq : (5 : ℤ) ∣ a ^ 2 := by
        have hid : a ^ 2 = (a ^ 2 - 5 * a * b + 5 * b ^ 2) - 5 * (b * (b - a)) := by ring
        rw [hid]; exact dvd_sub hp_phi (dvd_mul_right 5 _)
      have h5_a : (5 : ℤ) ∣ a :=
        (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)).dvd_of_dvd_pow h5_sq
      exact hndvd_prod (dvd_mul_of_dvd_left h5_a _)
  · have hphi : (a ^ 2 - 4 * a * b + b ^ 2).natAbs = 1 ∨
        (a ^ 2 - 4 * a * b + b ^ 2).natAbs = 2 ∨
        (a ^ 2 - 4 * a * b + b ^ 2).natAbs = 3 ∨
        (a ^ 2 - 4 * a * b + b ^ 2).natAbs = 6 := by
      rcases h12 with ⟨_, hcases⟩ | ⟨_, hphi⟩
      · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · exact hphi
    rintro ⟨p, hprim⟩
    rw [isLehmerPrimitiveDivisor_iff] at hprim
    obtain ⟨hp, hdvd, _, hlt⟩ := hprim
    rw [lehmerSeqInt_twelve_eq] at hdvd
    have hp_int := Nat.prime_iff_prime_int.mp hp
    have hp_phi : (p : ℤ) ∣ a ^ 2 - 4 * a * b + b ^ 2 := by
      rcases hp_int.dvd_or_dvd hdvd with h64 | hphi_dvd
      · rcases hp_int.dvd_or_dvd h64 with h6 | h4
        · exact absurd h6 (hlt 6 (by decide) (by decide))
        · exact absurd h4 (hlt 4 (by decide) (by decide))
      · exact hphi_dvd
    have hp_nat : p ∣ (a ^ 2 - 4 * a * b + b ^ 2).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hp_phi)
    have hp23 : p = 2 ∨ p = 3 := by
      rcases hphi with h1 | h2 | h3 | h6
      · rw [h1] at hp_nat; exact absurd hp_nat hp.not_dvd_one
      · rw [h2] at hp_nat
        exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp hp_nat).resolve_left hp.ne_one)
      · rw [h3] at hp_nat
        exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp_nat).resolve_left
          hp.ne_one)
      · rw [h6] at hp_nat
        rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from hp_nat) with h2 | h3
        · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hp.ne_one)
        · exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3).resolve_left hp.ne_one)
    rcases hp23 with rfl | rfl
    · have h2_sq : (2 : ℤ) ∣ (a - b) ^ 2 := by
        have hid : (a - b) ^ 2 = (a ^ 2 - 4 * a * b + b ^ 2) + 2 * (a * b) := by ring
        rw [hid]; exact dvd_add hp_phi (dvd_mul_right 2 _)
      have h2_u3 : (2 : ℤ) ∣ lehmerSeqInt a b 3 := by
        rw [lehmerSeqInt_three_eq]
        exact (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2_sq
      exact hlt 3 (by decide) (by decide) h2_u3
    · have h3_sq : (3 : ℤ) ∣ (a - 2 * b) ^ 2 := by
        have hid : (a - 2 * b) ^ 2 = (a ^ 2 - 4 * a * b + b ^ 2) + 3 * b ^ 2 := by ring
        rw [hid]; exact dvd_add hp_phi (dvd_mul_right 3 _)
      have h3_u4 : (3 : ℤ) ∣ lehmerSeqInt a b 4 := by
        rw [lehmerSeqInt_four_eq]
        exact (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).dvd_of_dvd_pow h3_sq
      exact hlt 4 (by decide) (by decide) h3_u4

/-- Hypothesis-sharpness witness for $5 \le k$ in `LehmerSequence.biluHanrotVoutier_ge_five`:
$(c_1, c_2) = (9, 4)$ is realized by a Lehmer pair, has $\widetilde{u}_4(9, 4) = 1$ (no primitive
prime divisor at $k = 4$), and does not satisfy `LehmerSequence.IsBhvDefectiveLehmer 4 9 4`. -/
theorem not_exists_isLehmerPrimitiveDivisor_nine_four_four :
    (∃ ζ η : ℂ, IsLehmerPair ζ η 9 4) ∧
      ¬ IsBhvDefectiveLehmer 4 9 4 ∧
      ¬ ∃ p : ℕ, IsLehmerPrimitiveDivisor 9 4 4 p := by
  refine ⟨exists_isLehmerPair_of_pos_of_disc_neg (by decide) (by decide) (by decide) (by decide),
    ?_, ?_⟩
  · intro h
    rcases h with hmem | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd hmem (by decide)
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨p, hprim⟩
    rw [isLehmerPrimitiveDivisor_iff] at hprim
    have hu4 : lehmerSeqInt 9 4 4 = 1 := by decide
    rw [hu4] at hprim
    exact hprim.1.not_dvd_one (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hprim.2.1))

/-- Hypothesis-sharpness witness for $k \ne 6$ in `LehmerSequence.biluHanrotVoutier_ge_five`:
$(c_1, c_2) = (5, 2)$ is realized by a Lehmer pair, has $\widetilde{u}_6(5, 2) = -3$ and
$\widetilde{u}_3(5, 2) = 3$ (no primitive prime divisor at $k = 6$), and does not satisfy
`LehmerSequence.IsBhvDefectiveLehmer 6 5 2`. -/
theorem not_exists_isLehmerPrimitiveDivisor_five_two_six :
    (∃ ζ η : ℂ, IsLehmerPair ζ η 5 2) ∧
      ¬ IsBhvDefectiveLehmer 6 5 2 ∧
      ¬ ∃ p : ℕ, IsLehmerPrimitiveDivisor 5 2 6 p := by
  refine ⟨exists_isLehmerPair_of_pos_of_disc_neg (by decide) (by decide) (by decide) (by decide),
    ?_, ?_⟩
  · intro h
    rcases h with hmem | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd hmem (by decide)
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨p, hprim⟩
    rw [isLehmerPrimitiveDivisor_iff] at hprim
    obtain ⟨hp, hdvd6, _, hlt⟩ := hprim
    have hu6 : (lehmerSeqInt 5 2 6).natAbs = 3 := by decide
    have hp3 : p = 3 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
        (hu6 ▸ Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd6))).resolve_left hp.ne_one
    exact hlt 3 (by decide) (by decide) (by rw [hp3]; decide)

end LehmerSequence

end WardRealTheoremAndSharpness

section BiluHanrotVoutierMegatheorem

namespace LehmerSequence

/-- **Unified Bilu–Hanrot–Voutier and Abouzaid Primitive Divisor Theorem** for all indices
$k \ge 5$ with $k \ne 6$: for any Lehmer pair $(\zeta, \eta, c_1, c_2)$ and every integer
$k \ge 5$ with $k \ne 6$, either the sign-normalized triple $(k, a, b)$ (with $(a, b) = (c_1, c_2)$
when $c_1 > 0$ and $(a, b) = (-c_1, -c_2)$ when $c_1 \le 0$) satisfies the complete defective
classification predicate `LehmerSequence.IsBhvDefectiveLehmer`, or $\widetilde{u}_k(c_1, c_2)$
admits a primitive prime divisor.

References:
* Y. Bilu, G. Hanrot, and P. M. Voutier, *Existence of primitive divisors of Lucas and Lehmer
  numbers*, J. Reine Angew. Math. **539** (2001), 75–122, Theorem 1.4 and Tables 1, 2, 4.
  DOI: `10.1515/crll.2001.080`, MR1863855, Zbl 0995.11010.
* M. Abouzaid, *Les nombres de Lucas et Lehmer sans diviseur primitif*, J. Théor. Nombres
  Bordeaux **18** (2006), no. 2, 299–313, Theorem 1.1.
  DOI: `10.5802/jtnb.545`, MR2289425, Zbl 1138.11007.
* P. M. Voutier, *Primitive divisors of Lucas and Lehmer sequences*, Math. Comp. **64** (1995),
  no. 210, 869–888. DOI: `10.1090/S0025-5718-1995-1284673-6`, MR1284673, Zbl 0829.11011. -/
megatheorem biluHanrotVoutier_ge_five {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk5 : 5 ≤ k) (hk6 : k ≠ 6) :
    IsBhvDefectiveLehmer k (if 0 < c₁ then c₁ else -c₁) (if 0 < c₁ then c₂ else -c₂) ∨
      ∃ p : ℕ, IsLehmerPrimitiveDivisor c₁ c₂ k p

/-- **Bilu–Hanrot–Voutier primitive divisor theorem** for indices $k \ge 13$: for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$ and every integer $k \ge 13$, either the sign-normalized triple
$(k, a, b)$ (with $(a, b) = (c_1, c_2)$ when $c_1 > 0$ and $(a, b) = (-c_1, -c_2)$ when $c_1 < 0$)
belongs to the $17$-element finite set `LehmerSequence.bhvSporadicLehmerTriples`, or
$\widetilde{u}_k(c_1, c_2)$ admits a primitive prime divisor.

Reference: Yuri Bilu, Guillaume Hanrot, and Paul M. Voutier (2001), *Existence of primitive
divisors of Lucas and Lehmer numbers*, J. Reine Angew. Math. 539, 75–122. -/
@[megatheorem_corollary]
theorem biluHanrotVoutier_ge_thirteen {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk : 13 ≤ k) :
    (k, if 0 < c₁ then c₁ else -c₁, if 0 < c₁ then c₂ else -c₂) ∈ bhvSporadicLehmerTriples ∨
      ∃ p : ℕ, IsLehmerPrimitiveDivisor c₁ c₂ k p := by
  rcases biluHanrotVoutier_ge_five (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂)
      (by omega : 5 ≤ k) (by omega : k ≠ 6) with hdef | hex
  · left
    rcases hdef with hmem | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · have hsub : ∀ t ∈ bhvSporadicLehmerTriplesGeSeven,
          13 ≤ t.1 → t ∈ bhvSporadicLehmerTriples := by decide
      exact hsub _ hmem hk
    · omega
    · omega
    · omega
    · omega
  · exact Or.inr hex

end LehmerSequence

namespace IsLehmerPair

open LehmerSequence

/-- Exact defective-classification characterization for $k \ge 5$, $k \ne 6$: for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$ and every $k \ge 5$ with $k \ne 6$, $\widetilde{u}_k(c_1, c_2)$ admits a
primitive prime divisor if and only if its sign-normalized triple does not satisfy
`LehmerSequence.IsBhvDefectiveLehmer`. -/
@[megatheorem_corollary]
theorem exists_isLehmerPrimitiveDivisor_iff_not_isBhvDefectiveLehmer
    {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk5 : 5 ≤ k) (hk6 : k ≠ 6) :
    (∃ p : ℕ, IsLehmerPrimitiveDivisor c₁ c₂ k p) ↔
      ¬ IsBhvDefectiveLehmer k (if 0 < c₁ then c₁ else -c₁) (if 0 < c₁ then c₂ else -c₂) := by
  refine ⟨fun hex hdef ↦ ?_, fun hnot ↦
    (biluHanrotVoutier_ge_five (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂) hk5 hk6).resolve_left
      hnot⟩
  by_cases hc₁ : 0 < c₁
  · simp only [hc₁, ↓reduceIte] at hdef
    exact not_exists_isLehmerPrimitiveDivisor_of_isBhvDefectiveLehmer hdef hex
  · simp only [hc₁, ↓reduceIte] at hdef
    obtain ⟨p, hp⟩ := hex
    exact not_exists_isLehmerPrimitiveDivisor_of_isBhvDefectiveLehmer hdef
      ⟨p, isLehmerPrimitiveDivisor_neg_iff.mpr hp⟩

/-- Exact sporadic-set characterization for $k \ge 13$: for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$ and every $k \ge 13$, $\widetilde{u}_k(c_1, c_2)$ admits a primitive
prime divisor if and only if its sign-normalized triple is not in
`LehmerSequence.bhvSporadicLehmerTriples`. -/
@[megatheorem_corollary]
theorem exists_isLehmerPrimitiveDivisor_iff_not_mem_bhvSporadicLehmerTriples
    {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk : 13 ≤ k) :
    (∃ p : ℕ, IsLehmerPrimitiveDivisor c₁ c₂ k p) ↔
      (k, if 0 < c₁ then c₁ else -c₁, if 0 < c₁ then c₂ else -c₂) ∉ bhvSporadicLehmerTriples := by
  refine ⟨fun hex hmem ↦ ?_, fun hnot ↦
    (biluHanrotVoutier_ge_thirteen (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂) hk).resolve_left hnot⟩
  by_cases hc₁ : 0 < c₁
  · simp only [hc₁, ↓reduceIte] at hmem
    exact (not_exists_isLehmerPrimitiveDivisor_of_mem_bhvSporadicLehmerTriples hmem).2 hex
  · simp only [hc₁, ↓reduceIte] at hmem
    obtain ⟨p, hp⟩ := hex
    exact (not_exists_isLehmerPrimitiveDivisor_of_mem_bhvSporadicLehmerTriples hmem).2
      ⟨p, isLehmerPrimitiveDivisor_neg_iff.mpr hp⟩

/-- Uniform Bilu–Hanrot–Voutier threshold for Lehmer sequences: for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$ and every integer $k \ge 31$, $\widetilde{u}_k(c_1, c_2)$ admits a
primitive prime divisor. -/
@[megatheorem_corollary]
theorem exists_isLehmerPrimitiveDivisor_of_gt_thirty
    {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk : 31 ≤ k) :
    ∃ p : ℕ, IsLehmerPrimitiveDivisor c₁ c₂ k p := by
  rcases biluHanrotVoutier_ge_thirteen (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂)
      (by omega : 13 ≤ k) with hmem | hex
  · exfalso
    have hb := bounds_of_mem_bhvSporadicLehmerTriples hmem
    omega
  · exact hex

/-- Twice-prime specialization of the Bilu–Hanrot–Voutier theorem: for any Lehmer pair of the form
$(\zeta, \eta, 2 u^2, c_2)$ and any prime $p \ge 7$, $\widetilde{u}_{2 p}(2 u^2, c_2)$ admits a
primitive prime divisor. -/
@[megatheorem_corollary]
theorem exists_isLehmerPrimitiveDivisor_two_mul_prime_of_two_mul_sq
    {ζ η : ℂ} {u c₂ : ℤ} (hP : IsLehmerPair ζ η (2 * u ^ 2) c₂)
    {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∃ q : ℕ, IsLehmerPrimitiveDivisor (2 * u ^ 2) c₂ (2 * p) q := by
  have hu_ne : u ≠ 0 := fun h0 ↦ hP.c1_ne_zero (by rw [h0]; ring)
  have hc₁_pos : 0 < 2 * u ^ 2 := by positivity
  rcases @biluHanrotVoutier_ge_thirteen ζ η (2 * u ^ 2) c₂ hP (2 * p) (by omega) with hmem | hex
  · exfalso
    simp only [hc₁_pos, ↓reduceIte] at hmem
    have hnot11 : 2 * u ^ 2 ≠ 22 := by
      intro hsq
      have habs : u.natAbs ^ 2 = 11 := by
        have h1 : ((u.natAbs ^ 2 : ℕ) : ℤ) = u ^ 2 := by simp
        exact_mod_cast (by omega : ((u.natAbs ^ 2 : ℕ) : ℤ) = 11)
      rcases le_or_gt u.natAbs 3 with hle | hgt
      · interval_cases u.natAbs <;> omega
      · have h16 : 16 ≤ u.natAbs ^ 2 := Nat.pow_le_pow_left hgt 2
        omega
    have hall : ∀ t ∈ bhvSporadicLehmerTriples,
        ¬ (2 ∣ t.1 ∧ (t.1 / 2).Prime ∧ (2 : ℤ) ∣ t.2.1 ∧ t.2.1 ≠ 22) := by decide
    exact hall _ hmem ⟨⟨p, rfl⟩, by simpa using hp, ⟨u ^ 2, rfl⟩, hnot11⟩
  · exact hex

end IsLehmerPair

namespace IsLucasPair

/-- Uniform Bilu–Hanrot–Voutier threshold for Lucas sequences: for any Lucas pair
$(\gamma, \delta, P, Q)$ and every integer $m \ge 31$, $L_m(P, Q)$ admits a Lucas primitive prime
divisor. -/
@[megatheorem_corollary]
theorem exists_isLucasPrimitiveDivisor_of_gt_thirty
    {γ δ : ℂ} {P Q : ℤ} [IsLucasPair γ δ P Q] {m : ℕ} (hm : 31 ≤ m) :
    ∃ ℓ : ℕ, IsLucasPrimitiveDivisor P Q m ℓ := by
  obtain ⟨ζ, η, _, hL⟩ := exists_isLehmerPair (γ := γ) (δ := δ) (P := P) (Q := Q)
  obtain ⟨ℓ, hℓ⟩ := @IsLehmerPair.exists_isLehmerPrimitiveDivisor_of_gt_thirty ζ η (P ^ 2) Q hL m hm
  exact ⟨ℓ, hℓ.toIsLucasPrimitiveDivisor⟩

end IsLucasPair

end BiluHanrotVoutierMegatheorem
