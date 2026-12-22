module

public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.PowerGraph.Basic
public import PaperLib.Meta.Megatheorem
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Generated

import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Simple
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Cograph Power Graphs of Cyclic Groups and Finite Non-Abelian Simple Groups

This module characterizes when the power graph `Group.powerGraph G` of a finite cyclic group is a
cograph (`P₄`-free graph), establishes induced-subgraph heredity and the prime-order cograph
criterion for arbitrary groups, and states the canonical **Cameron–Manna–Mehatari** classification
megatheorem for finite non-abelian simple groups whose power graph is a cograph together with its
`@[megatheorem_corollary]` consequences and witnesses under standard Lean axioms:

1. **Prime-power or semiprime arithmetic**:
   - `Nat.IsPrimePowOrSemiprime`: natural numbers equal to `1`, a prime power `p ^ k` (`k ≥ 1`),
     or a product `p * q` of two distinct primes.
   - Closure under divisors (`Nat.IsPrimePowOrSemiprime.of_dvd`), equivalence for `n ≥ 2` with
     prime powers or arbitrary products of two primes (`Nat.isPrimePowOrSemiprime_iff_of_two_le`),
     and the sharp divisibility obstruction trichotomy (`Nat.not_isPrimePowOrSemiprime_iff`): for
     `n > 0`, `¬ n.IsPrimePowOrSemiprime` holds if and only if `n` is divisible either by a product
     `p * q * r` of three pairwise distinct primes or by `p ^ 2 * q` for distinct primes `p ≠ q`.
2. **Subgroup heredity and prime-order cograph criterion
**:
   - `Subgroup.powerGraphEmbedding`: induced-subgraph embedding `Group.powerGraph H ↪g
     Group.powerGraph G` for any subgroup `H ≤ G`, transferring `SimpleGraph.IsCograph` to
     subgroups (`Subgroup.isCograph_powerGraph`) and across group isomorphisms
     (`MulEquiv.isCograph_powerGraph_iff`).
   - `Group.isCograph_powerGraph_of_forall_prime_orderOf`: if every non-identity element of `G` has
     prime order, then `Group.powerGraph G` is a cograph.
3. **Cyclic power graph cograph characterization**:
   - `Group.mem_zpowers_iff_orderOf_dvd_of_isCyclic` and
     `Group.powerGraph_adj_iff_orderOf_dvd_of_isCyclic`: order-divisibility characterizations of
     cyclic containment and power-graph adjacency in finite cyclic groups.
   - `Group.isCograph_powerGraph_of_isCyclic_iff`: for any finite cyclic group `G`,
     `(Group.powerGraph G).IsCograph ↔ (Nat.card G).IsPrimePowOrSemiprime`.
4. **Canonical Cameron–Manna–Mehatari megatheorem and witnesses
**:
   - `Group.IsPSL2CographParam`, `Group.IsSuzukiCographParam`, and `Group.IsCMMCographSimpleFamily`:
     canonical arithmetic and group-isomorphism predicates for `PSL(2, q)`, `Sz(2 ^ (2m + 1))`, and
     `PSL(3, 4)`, with proofs under standard Lean axioms that every member of
     `Group.IsCMMCographSimpleFamily` is finite (`Group.IsCMMCographSimpleFamily.finite`) and
     non-abelian simple (`Group.IsCMMCographSimpleFamily.isNonabelianSimple`).
   - Unmarked witnesses and hypothesis-sharpness counterexamples under standard Lean axioms on
     `alternatingGroup (Fin 5)`, `alternatingGroup (Fin 7)`, `Multiplicative (ZMod 6)`,
     `Multiplicative (ZMod 2)`, `Multiplicative (ZMod 12)`, `PSL(2, q)` parameters, and
     `Sz(2 ^ (2m + 1))` parameters (`m = 1` vs `m = 7`).
   - Canonical `megatheorem` `Group.cameronMannaMehatari_isCograph_powerGraph_iff` and
     `@[megatheorem_corollary]` consequences.

## Main declarations

- `Nat.IsPrimePowOrSemiprime`, `Nat.isPrimePowOrSemiprime_iff_of_two_le`,
  `Nat.IsPrimePowOrSemiprime.of_dvd`, `Nat.not_isPrimePowOrSemiprime_iff`.
- `Subgroup.powerGraphEmbedding`, `Subgroup.isCograph_powerGraph`,
  `MulEquiv.isCograph_powerGraph_iff`, `Group.isCograph_powerGraph_of_forall_prime_orderOf`.
- `Group.mem_zpowers_iff_orderOf_dvd_of_isCyclic`,
  `Group.powerGraph_adj_iff_orderOf_dvd_of_isCyclic`,
  `Group.isCograph_powerGraph_of_isCyclic_iff`.
- `Group.IsPSL2CographParam`, `Group.IsSuzukiCographParam`, `Group.IsCMMCographSimpleFamily`,
  `Group.IsCMMCographSimpleFamily.finite`, `Group.IsCMMCographSimpleFamily.isNonabelianSimple`.
- `Group.isCograph_powerGraph_alternatingGroup_fin_five`,
  `Group.not_isCograph_powerGraph_alternatingGroup_fin_seven`,
  `Group.isCograph_powerGraph_and_not_isCMMCographSimpleFamily_zmod_six`,
  `Group.isSimpleGroup_and_not_isCMMCographSimpleFamily_zmod_two`,
  `Group.not_isCograph_powerGraph_zmod_twelve`,
  `Group.isSuzukiCographParam_one`, `Group.not_isSuzukiCographParam_seven`,
  `Group.isPSL2CographParam_two_two`, `Group.isPSL2CographParam_eleven_one`,
  `Group.not_isPSL2CographParam_twentyThree_one`.
- `Group.cameronMannaMehatari_isCograph_powerGraph_iff`,
  `Group.isCMMCographSimpleFamily_of_isCograph_powerGraph`,
  `Group.isCograph_powerGraph_of_isCMMCographSimpleFamily`,
  `Group.isCograph_powerGraph_psl_two_of_isPSL2CographParam`,
  `Group.isCograph_powerGraph_suzukiGroup_of_isSuzukiCographParam`,
  `Group.isCograph_powerGraph_psl_three_four`.

## References

* Sudip Bera, Peter J. Cameron, *On the difference of the intersection power graph and the power
  graph of a finite group*, arXiv:2509.03919 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

/-! ### 1. Prime-Power or Semiprime Arithmetic -/

namespace Nat

/-- A natural number `n` is `1`, a prime power (`p ^ k` with `p` prime and `k ≥ 1`), or a product
`p * q` of two distinct primes. -/
def IsPrimePowOrSemiprime (n : ℕ) : Prop :=
  n = 1 ∨ IsPrimePow n ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q

/-- Definitional expansion of `Nat.IsPrimePowOrSemiprime`. -/
lemma isPrimePowOrSemiprime_def (n : ℕ) :
    n.IsPrimePowOrSemiprime =
      (n = 1 ∨ IsPrimePow n ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) :=
  rfl

-- `@[simp]` omitted on `isPrimePowOrSemiprime_iff` so `@[simp]` lemmas at `0` and `1` stay in
-- `simpNF`.
/-- Logical characterization of `Nat.IsPrimePowOrSemiprime`. -/
@[grind =]
theorem isPrimePowOrSemiprime_iff {n : ℕ} :
    n.IsPrimePowOrSemiprime ↔
      n = 1 ∨ IsPrimePow n ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q :=
  Iff.rfl

/-- `1` satisfies `Nat.IsPrimePowOrSemiprime`. -/
@[simp]
theorem isPrimePowOrSemiprime_one : (1 : ℕ).IsPrimePowOrSemiprime :=
  Or.inl rfl

/-- `0` does not satisfy `Nat.IsPrimePowOrSemiprime`. -/
@[simp]
theorem not_isPrimePowOrSemiprime_zero : ¬ (0 : ℕ).IsPrimePowOrSemiprime := by
  rintro (h | h | ⟨p, q, hp, hq, -, h⟩)
  · exact Nat.zero_ne_one h
  · exact not_isPrimePow_zero h
  · exact mul_ne_zero hp.ne_zero hq.ne_zero h.symm

/-- Every number satisfying `Nat.IsPrimePowOrSemiprime` is nonzero. -/
theorem IsPrimePowOrSemiprime.ne_zero {n : ℕ} (h : n.IsPrimePowOrSemiprime) : n ≠ 0 := by
  rintro rfl
  exact not_isPrimePowOrSemiprime_zero h

/-- Every number satisfying `Nat.IsPrimePowOrSemiprime` is positive. -/
theorem IsPrimePowOrSemiprime.pos {n : ℕ} (h : n.IsPrimePowOrSemiprime) : 0 < n :=
  Nat.pos_of_ne_zero h.ne_zero

end Nat

/-- Every prime power satisfies `Nat.IsPrimePowOrSemiprime`. -/
theorem IsPrimePow.isPrimePowOrSemiprime {n : ℕ} (h : IsPrimePow n) :
    n.IsPrimePowOrSemiprime :=
  Or.inr (Or.inl h)

namespace Nat

/-- Every prime number satisfies `Nat.IsPrimePowOrSemiprime`. -/
theorem Prime.isPrimePowOrSemiprime {p : ℕ} (hp : p.Prime) : p.IsPrimePowOrSemiprime :=
  hp.isPrimePow.isPrimePowOrSemiprime

/-- The product `p * q` of any two (equal or distinct) primes satisfies
`Nat.IsPrimePowOrSemiprime`. -/
theorem isPrimePowOrSemiprime_mul_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).IsPrimePowOrSemiprime := by
  by_cases hpq : p = q
  · subst hpq
    rw [← sq]
    exact (hp.isPrimePow.pow (by decide)).isPrimePowOrSemiprime
  · exact Or.inr (Or.inr ⟨p, q, hp, hq, hpq, rfl⟩)

/-- For `n ≥ 2`, `n.IsPrimePowOrSemiprime` holds if and only if `n` is either a prime power or the
product of two (not necessarily distinct) primes. -/
theorem isPrimePowOrSemiprime_iff_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    n.IsPrimePowOrSemiprime ↔ IsPrimePow n ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q := by
  rw [isPrimePowOrSemiprime_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | hpp | ⟨p, q, hp, hq, -, rfl⟩)
    · omega
    · exact Or.inl hpp
    · exact Or.inr ⟨p, q, hp, hq, rfl⟩
  · rintro (hpp | ⟨p, q, hp, hq, rfl⟩)
    · exact Or.inr (Or.inl hpp)
    · exact isPrimePowOrSemiprime_mul_of_prime hp hq

/-- Divisor closure of `Nat.IsPrimePowOrSemiprime`: every divisor of a number that is `1`, a prime
power, or a product of two distinct primes has the same property. -/
theorem IsPrimePowOrSemiprime.of_dvd {m n : ℕ} (hdvd : m ∣ n) (hn : n.IsPrimePowOrSemiprime) :
    m.IsPrimePowOrSemiprime := by
  rcases hn with rfl | hpp | ⟨p, q, hp, hq, -, rfl⟩
  · rw [Nat.eq_one_of_dvd_one hdvd]
    exact isPrimePowOrSemiprime_one
  · obtain ⟨p, k, hp, -, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rcases eq_or_ne j 0 with rfl | hj
    · exact isPrimePowOrSemiprime_one
    · exact ((isPrimePow_nat_iff (p ^ j)).mpr
        ⟨p, j, hp, Nat.pos_of_ne_zero hj, rfl⟩).isPrimePowOrSemiprime
  · obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hdvd
    rcases (Nat.dvd_prime hp).mp hd₁ with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hd₂ with rfl | rfl
    · exact isPrimePowOrSemiprime_one
    · simpa using hq.isPrimePowOrSemiprime
    · simpa using hp.isPrimePowOrSemiprime
    · exact isPrimePowOrSemiprime_mul_of_prime hp hq

private lemma false_of_mul_primes_eq_prime {a b v : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hv : v.Prime) (heq : a * b = v) : False := by
  rcases (Nat.dvd_prime hv).mp ⟨b, heq.symm⟩ with rfl | rfl
  · exact ha.ne_one rfl
  · have hb1 : b = 1 := mul_left_cancel₀ ha.ne_zero (heq.trans (mul_one a).symm)
    exact hb.ne_one hb1

private lemma not_isPrimePowOrSemiprime_mul_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) :
    ¬ (p * q * r).IsPrimePowOrSemiprime := by
  rintro (h1 | hpp | ⟨u, v, hu, hv, -, huv⟩)
  · have hpq_le : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    have hr2 := hr.two_le
    nlinarith
  · obtain ⟨s, k, hs, -, hsk⟩ := (isPrimePow_nat_iff _).mp hpp
    have hsp : s = p :=
      (hs.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow ⟨q * r, by rw [hsk]; ring⟩)
    have hsq : s = q :=
      (hs.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow ⟨p * r, by rw [hsk]; ring⟩)
    exact hpq (hsp.symm.trans hsq)
  · have hudvd : u ∣ (p * q) * r := ⟨v, huv⟩
    rcases hu.dvd_mul.mp hudvd with hupq | hur
    · rcases hu.dvd_mul.mp hupq with hup | huq
      · have hup' : p = u := (hp.dvd_iff_eq hu.ne_one).mp hup
        subst hup'
        exact false_of_mul_primes_eq_prime hq hr hv
          (mul_left_cancel₀ hu.ne_zero (by linarith))
      · have huq' : q = u := (hq.dvd_iff_eq hu.ne_one).mp huq
        subst huq'
        exact false_of_mul_primes_eq_prime hp hr hv
          (mul_left_cancel₀ hu.ne_zero (by linarith))
    · have hur' : r = u := (hr.dvd_iff_eq hu.ne_one).mp hur
      subst hur'
      exact false_of_mul_primes_eq_prime hp hq hv
        (mul_left_cancel₀ hu.ne_zero (by linarith))

private lemma not_isPrimePowOrSemiprime_sq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    ¬ (p ^ 2 * q).IsPrimePowOrSemiprime := by
  rintro (h1 | hpp | ⟨u, v, hu, hv, -, huv⟩)
  · have hp2 := hp.two_le
    have hq2 := hq.two_le
    nlinarith
  · obtain ⟨s, k, hs, -, hsk⟩ := (isPrimePow_nat_iff _).mp hpp
    have hsp : s = p :=
      (hs.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow ⟨p * q, by rw [hsk]; ring⟩)
    have hsq : s = q :=
      (hs.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow ⟨p ^ 2, by rw [hsk]; ring⟩)
    exact hpq (hsp.symm.trans hsq)
  · have hudvd : u ∣ p ^ 2 * q := ⟨v, huv⟩
    rcases hu.dvd_mul.mp hudvd with hup2 | huq
    · have hup' : p = u := (hp.dvd_iff_eq hu.ne_one).mp (hu.dvd_of_dvd_pow hup2)
      subst hup'
      exact false_of_mul_primes_eq_prime hu hq hv
        (mul_left_cancel₀ hu.ne_zero (by linarith))
    · have huq' : q = u := (hq.dvd_iff_eq hu.ne_one).mp huq
      subst huq'
      exact false_of_mul_primes_eq_prime hp hp hv
        (mul_left_cancel₀ hu.ne_zero (by linarith))

/-- Sharp obstruction trichotomy for `Nat.IsPrimePowOrSemiprime`: a positive integer `n > 0` fails
to satisfy `Nat.IsPrimePowOrSemiprime` if and only if `n` is divisible either by `p * q * r` for
three pairwise distinct primes `p, q, r` or by `p ^ 2 * q` for two distinct primes `p ≠ q`. -/
theorem not_isPrimePowOrSemiprime_iff {n : ℕ} (hn : 0 < n) :
    ¬ n.IsPrimePowOrSemiprime ↔
      (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p * q * r ∣ n) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ 2 * q ∣ n) := by
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · have hn1 : n ≠ 1 := fun h1 ↦ hnot (h1 ▸ isPrimePowOrSemiprime_one)
    have hn0 : n ≠ 0 := hn.ne'
    have hnp : ¬ IsPrimePow n := fun hpp ↦ hnot hpp.isPrimePowOrSemiprime
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    set a := n.factorization p
    have hapos : 0 < a := hp.factorization_pos_of_dvd hn0 hpdvd
    have hpa_dvd : p ^ a ∣ n := Nat.ordProj_dvd n p
    set m := n / p ^ a
    have hmul : p ^ a * m = n := Nat.mul_div_cancel' hpa_dvd
    have hp_ndvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
    have hm0 : m ≠ 0 := fun h ↦ hn0 (by simp [← hmul, h])
    have hm1 : m ≠ 1 := fun h ↦
      hnp ((isPrimePow_nat_iff n).mpr ⟨p, a, hp, hapos, by simp [← hmul, h]⟩)
    set q := m.minFac
    have hq : q.Prime := Nat.minFac_prime hm1
    have hqdvd_m : q ∣ m := Nat.minFac_dvd m
    have hpq : p ≠ q := fun h ↦ hp_ndvd_m (h ▸ hqdvd_m)
    by_cases ha2 : 2 ≤ a
    · exact Or.inr ⟨p, q, hp, hq, hpq, hmul ▸ mul_dvd_mul (Nat.pow_dvd_pow p ha2) hqdvd_m⟩
    · have ha1 : a = 1 := by omega
      have hpm : p * m = n := by simpa [ha1] using hmul
      set b := m.factorization q
      have hbpos : 0 < b := hq.factorization_pos_of_dvd hm0 hqdvd_m
      have hqb_dvd : q ^ b ∣ m := Nat.ordProj_dvd m q
      set k := m / q ^ b
      have hmk : q ^ b * k = m := Nat.mul_div_cancel' hqb_dvd
      have hq_ndvd_k : ¬ q ∣ k := Nat.not_dvd_ordCompl hq hm0
      by_cases hb2 : 2 ≤ b
      · refine Or.inr ⟨q, p, hq, hp, hpq.symm, ?_⟩
        calc
          q ^ 2 * p ∣ q ^ b * k * p :=
            mul_dvd_mul_right ((Nat.pow_dvd_pow q hb2).trans ⟨k, rfl⟩) p
          _ = n := by rw [hmk, mul_comm, hpm]
      · have hb1 : b = 1 := by omega
        have hqk : q * k = m := by simpa [hb1] using hmk
        have hnk : p * q * k = n := by rw [mul_assoc, hqk, hpm]
        have hk0 : k ≠ 0 := fun h ↦ hm0 (by simp [← hqk, h])
        have hk1 : k ≠ 1 := fun h ↦ hnot (by
          have hneq : n = p * q := by simpa [h] using hnk.symm
          exact hneq ▸ isPrimePowOrSemiprime_mul_of_prime hp hq)
        set r := k.minFac
        have hr : r.Prime := Nat.minFac_prime hk1
        have hrdvd_k : r ∣ k := Nat.minFac_dvd k
        have hpr : p ≠ r := fun h ↦ hp_ndvd_m (hqk ▸ dvd_mul_of_dvd_right (h ▸ hrdvd_k) q)
        have hqr : q ≠ r := fun h ↦ hq_ndvd_k (h ▸ hrdvd_k)
        exact Or.inl ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr, hnk ▸ mul_dvd_mul_left (p * q) hrdvd_k⟩
  · rintro (⟨p, q, r, hp, hq, hr, hpq, -, -, hdvd⟩ | ⟨p, q, hp, hq, hpq, hdvd⟩) h
    · exact not_isPrimePowOrSemiprime_mul_three_primes hp hq hr hpq (h.of_dvd hdvd)
    · exact not_isPrimePowOrSemiprime_sq_mul_prime hp hq hpq (h.of_dvd hdvd)

end Nat

/-! ### 2. Subgroup Induced Embedding and Prime-Order Cograph Criterion -/

namespace Subgroup

/-- For any subgroup `H ≤ G`, the inclusion `Subtype.val : H → G` is an induced-subgraph embedding
from `Group.powerGraph H` into `Group.powerGraph G`. -/
def powerGraphEmbedding {G : Type*} [Group G] (H : Subgroup G) :
    Group.powerGraph H ↪g Group.powerGraph G where
  toFun := Subtype.val
  inj' := Subtype.coe_injective
  map_rel_iff' {u v} := by
    simp only [Function.Embedding.coeFn_mk, Group.powerGraph_adj, ne_eq, Subtype.ext_iff,
      Subgroup.mem_zpowers_iff]
    refine and_congr_right fun _ ↦ or_congr ?_ ?_ <;>
      exact exists_congr fun k ↦ by rw [← Subgroup.coe_zpow]

/-- Definitional expansion of `Subgroup.powerGraphEmbedding`. -/
lemma powerGraphEmbedding_def {G : Type*} [Group G] (H : Subgroup G) :
    (H.powerGraphEmbedding : H → G) = Subtype.val :=
  rfl

@[simp, grind =]
theorem powerGraphEmbedding_apply {G : Type*} [Group G] (H : Subgroup G) (x : H) :
    H.powerGraphEmbedding x = (x : G) :=
  rfl

/-- Hereditary transfer of the cograph property for power graphs: if `Group.powerGraph G` is a
cograph, then `Group.powerGraph H` is a cograph for every subgroup `H ≤ G`. -/
theorem isCograph_powerGraph {G : Type*} [Group G] (H : Subgroup G)
    (hG : (Group.powerGraph G).IsCograph) :
    (Group.powerGraph H).IsCograph :=
  H.powerGraphEmbedding.isCograph hG

end Subgroup

namespace MulEquiv

/-- Group isomorphisms preserve and reflect the cograph property of `Group.powerGraph`. -/
theorem isCograph_powerGraph_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (Group.powerGraph G).IsCograph ↔ (Group.powerGraph H).IsCograph :=
  e.powerGraphIso.isCograph_iff

end MulEquiv

namespace Group

section PrimeOrderCograph

variable {G : Type*} [Group G]

private lemma orderOf_dvd_of_mem_zpowers' {u v : G} (h : u ∈ Subgroup.zpowers v) :
    orderOf u ∣ orderOf v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [← orderOf_pow_natAbs]
  exact orderOf_pow_dvd k.natAbs

private lemma zpowers_eq_of_mem_of_prime_orderOf {u v : G} (hu : (orderOf u).Prime)
    (hv : (orderOf v).Prime) (hmem : u ∈ Subgroup.zpowers v) :
    Subgroup.zpowers u = Subgroup.zpowers v := by
  have hdvd : orderOf u ∣ orderOf v := orderOf_dvd_of_mem_zpowers' hmem
  have hord : orderOf u = orderOf v := ((hv.dvd_iff_eq hu.ne_one).mp hdvd).symm
  have hfinv : Finite (Subgroup.zpowers v) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; exact hv.ne_zero)
  have hfinu : Finite (Subgroup.zpowers u) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; exact hu.ne_zero)
  let _ : Fintype (Subgroup.zpowers v) := Fintype.ofFinite _
  let _ : Fintype (Subgroup.zpowers u) := Fintype.ofFinite _
  have hle : Subgroup.zpowers u ≤ Subgroup.zpowers v := Subgroup.zpowers_le.mpr hmem
  have hcard : Nat.card (Subgroup.zpowers v) ≤ Nat.card (Subgroup.zpowers u) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, hord]
  apply SetLike.coe_injective
  exact Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hle
    (by simpa [Nat.card_eq_fintype_card] using hcard)

private lemma zpowers_eq_of_powerGraph_adj_of_prime_orderOf {u v : G} (hu : (orderOf u).Prime)
    (hv : (orderOf v).Prime) (hadj : (powerGraph G).Adj u v) :
    Subgroup.zpowers u = Subgroup.zpowers v := by
  rcases hadj.2 with hmem | hmem
  · exact zpowers_eq_of_mem_of_prime_orderOf hu hv hmem
  · exact (zpowers_eq_of_mem_of_prime_orderOf hv hu hmem).symm

/-- **Prime-Order Cograph Criterion**: if every non-identity element of a group `G` has prime
order, then `Group.powerGraph G` is a cograph. -/
theorem isCograph_powerGraph_of_forall_prime_orderOf (h : ∀ x : G, x ≠ 1 → (orderOf x).Prime) :
    (powerGraph G).IsCograph := by
  rw [SimpleGraph.isCograph_iff_forall_four]
  rintro a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
  have hne_ac : a ≠ c := fun hac ↦ hnad (hac ▸ hcd)
  have hne_bd : b ≠ d := fun hbd ↦ hnad (hbd ▸ hab)
  have ha1 : a ≠ 1 := by rintro rfl; exact hnac (powerGraph_adj_one_left.mpr hne_ac.symm)
  have hb1 : b ≠ 1 := by rintro rfl; exact hnbd (powerGraph_adj_one_left.mpr hne_bd.symm)
  have hc1 : c ≠ 1 := by rintro rfl; exact hnac (powerGraph_adj_one_right.mpr hne_ac)
  have hab_eq := zpowers_eq_of_powerGraph_adj_of_prime_orderOf (h a ha1) (h b hb1) hab
  have hbc_eq := zpowers_eq_of_powerGraph_adj_of_prime_orderOf (h b hb1) (h c hc1) hbc
  have hac_mem : a ∈ Subgroup.zpowers c := hab_eq.trans hbc_eq ▸ Subgroup.mem_zpowers a
  exact hnac ⟨hne_ac, Or.inl hac_mem⟩

end PrimeOrderCograph

/-! ### 3. Cyclic Power Graph Cograph Characterization -/

section CyclicCograph

variable {G : Type*} [Group G] [Finite G] [IsCyclic G]

/-- In a finite cyclic group `G`, an element `u` lies in `Subgroup.zpowers v` if and only if
`orderOf u` divides `orderOf v`. -/
theorem mem_zpowers_iff_orderOf_dvd_of_isCyclic {u v : G} :
    u ∈ Subgroup.zpowers v ↔ orderOf u ∣ orderOf v := by
  refine ⟨orderOf_dvd_of_mem_zpowers', fun hdvd ↦ ?_⟩
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hsub : (Subgroup.zpowers v : Set G).toFinset ⊆
      Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1) := fun a ha ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ a,
      orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem_zpowers' (Set.mem_toFinset.mp ha))⟩
  have hcard : (Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1)).card ≤
      (Subgroup.zpowers v : Set G).toFinset.card := by
    calc
      (Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1)).card ≤ orderOf v :=
        IsCyclic.card_pow_eq_one_le (orderOf_pos v)
      _ = Nat.card (Subgroup.zpowers v) := (Nat.card_zpowers v).symm
      _ = (Subgroup.zpowers v : Set G).toFinset.card := by
        rw [Nat.card_eq_fintype_card, Set.toFinset_card]
        exact Fintype.card_congr (Equiv.refl _)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hu : u ∈ Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, orderOf_dvd_iff_pow_eq_one.mp hdvd⟩
  rwa [← heq, Set.mem_toFinset] at hu

/-- In a finite cyclic group `G`, two elements are adjacent in `Group.powerGraph G` if and only if
they are distinct and one element's order divides the other's. -/
theorem powerGraph_adj_iff_orderOf_dvd_of_isCyclic {u v : G} :
    (powerGraph G).Adj u v ↔ u ≠ v ∧ (orderOf u ∣ orderOf v ∨ orderOf v ∣ orderOf u) := by
  rw [powerGraph_adj, mem_zpowers_iff_orderOf_dvd_of_isCyclic,
    mem_zpowers_iff_orderOf_dvd_of_isCyclic]

private lemma exists_orderOf_eq_of_dvd_natCard {k : ℕ} (hkpos : 0 < k) (hk : k ∣ Nat.card G) :
    ∃ x : G, orderOf x = k := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
  have hordg : orderOf g = Nat.card G := by
    rw [← Nat.card_zpowers, hg, Subgroup.card_top]
  have hdiv_ne : Nat.card G / k ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hkpos.ne', Nat.le_of_dvd Nat.card_pos hk⟩
  refine ⟨g ^ (Nat.card G / k), ?_⟩
  rw [orderOf_pow' g hdiv_ne, hordg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hk),
    Nat.div_div_self hk Nat.card_pos.ne']

private lemma powerGraph_adj_universal_of_orderOf_eq_natCard {u v : G}
    (hu : orderOf u = Nat.card G) (hne : u ≠ v) :
    (powerGraph G).Adj u v :=
  powerGraph_adj_iff_orderOf_dvd_of_isCyclic.mpr ⟨hne, Or.inr (hu ▸ orderOf_dvd_natCard v)⟩

/-- **Cyclic Power Graph Cograph Theorem**: for any finite cyclic group `G`, the power graph
`Group.powerGraph G` is a cograph if and only if `Nat.card G` is `1`, a prime power, or a product
of two distinct primes (`(Nat.card G).IsPrimePowOrSemiprime`). -/
theorem isCograph_powerGraph_of_isCyclic_iff :
    (powerGraph G).IsCograph ↔ (Nat.card G).IsPrimePowOrSemiprime := by
  refine ⟨fun hG ↦ ?_, fun hcard ↦ ?_⟩
  · by_contra hnot
    rcases (Nat.not_isPrimePowOrSemiprime_iff Nat.card_pos).mp hnot with
      ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr, hdvd⟩ | ⟨p, q, hp, hq, hpq, hdvd⟩
    · obtain ⟨a, ha⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) hp.pos
        ((dvd_mul_right p q).trans ((dvd_mul_right (p * q) r).trans hdvd))
      obtain ⟨b, hb⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) (mul_pos hp.pos hq.pos)
        ((dvd_mul_right (p * q) r).trans hdvd)
      obtain ⟨c, hc⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) hq.pos
        ((dvd_mul_left q p).trans ((dvd_mul_right (p * q) r).trans hdvd))
      obtain ⟨d, hd⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) (mul_pos hq.pos hr.pos)
        ((show q * r ∣ p * q * r from ⟨p, by ring⟩).trans hdvd)
      have hp2 := hp.two_le; have hq2 := hq.two_le; have hr2 := hr.two_le
      have hab : (powerGraph G).Adj a b := powerGraph_adj_iff_orderOf_dvd_of_isCyclic.mpr
        ⟨fun h ↦ by have := ha.symm.trans ((congrArg orderOf h).trans hb); nlinarith,
         Or.inl (ha ▸ hb ▸ dvd_mul_right p q)⟩
      have hbc : (powerGraph G).Adj b c := powerGraph_adj_iff_orderOf_dvd_of_isCyclic.mpr
        ⟨fun h ↦ by have := hb.symm.trans ((congrArg orderOf h).trans hc); nlinarith,
         Or.inr (hb ▸ hc ▸ dvd_mul_left q p)⟩
      have hcd : (powerGraph G).Adj c d := powerGraph_adj_iff_orderOf_dvd_of_isCyclic.mpr
        ⟨fun h ↦ by have := hc.symm.trans ((congrArg orderOf h).trans hd); nlinarith,
         Or.inl (hc ▸ hd ▸ dvd_mul_right q r)⟩
      have hnac : ¬ (powerGraph G).Adj a c := by
        rw [powerGraph_adj_iff_orderOf_dvd_of_isCyclic, ha, hc]
        rintro ⟨-, h | h⟩
        · exact hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm
        · exact hpq ((hp.dvd_iff_eq hq.ne_one).mp h)
      have hnad : ¬ (powerGraph G).Adj a d := by
        rw [powerGraph_adj_iff_orderOf_dvd_of_isCyclic, ha, hd]
        rintro ⟨-, h | h⟩
        · rcases hp.dvd_mul.mp h with hpq' | hpr'
          · exact hpq ((hq.dvd_iff_eq hp.ne_one).mp hpq').symm
          · exact hpr ((hr.dvd_iff_eq hp.ne_one).mp hpr').symm
        · exact hpq ((hp.dvd_iff_eq hq.ne_one).mp ((dvd_mul_right q r).trans h))
      have hnbd : ¬ (powerGraph G).Adj b d := by
        rw [powerGraph_adj_iff_orderOf_dvd_of_isCyclic, hb, hd]
        rintro ⟨-, h | h⟩
        · have hpr' : p ∣ r := (Nat.mul_dvd_mul_iff_left hq.pos).mp (by rwa [mul_comm q p])
          exact hpr ((hr.dvd_iff_eq hp.ne_one).mp hpr').symm
        · have hrp' : r ∣ p := (Nat.mul_dvd_mul_iff_left hq.pos).mp (by rwa [mul_comm q p])
          exact hpr ((hp.dvd_iff_eq hr.ne_one).mp hrp')
      exact (SimpleGraph.isCograph_iff_forall_four.mp hG) a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
    · obtain ⟨a, ha⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) (pow_pos hp.pos 2)
        ((dvd_mul_right (p ^ 2) q).trans hdvd)
      obtain ⟨b, hb⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) hp.pos
        ((dvd_pow_self p (by decide : 2 ≠ 0)).trans ((dvd_mul_right (p ^ 2) q).trans hdvd))
      obtain ⟨c, hc⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) (mul_pos hp.pos hq.pos)
        ((show p * q ∣ p ^ 2 * q from ⟨p, by ring⟩).trans hdvd)
      obtain ⟨d, hd⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) hq.pos
        ((dvd_mul_left q (p ^ 2)).trans hdvd)
      have hp2 := hp.two_le; have hq2 := hq.two_le
      have hab : (powerGraph G).Adj a b := powerGraph_adj_iff_orderOf_dvd_of_isCyclic.mpr
        ⟨fun h ↦ by have := ha.symm.trans ((congrArg orderOf h).trans hb); nlinarith,
         Or.inr (ha ▸ hb ▸ dvd_pow_self p (by decide : 2 ≠ 0))⟩
      have hbc : (powerGraph G).Adj b c := powerGraph_adj_iff_orderOf_dvd_of_isCyclic.mpr
        ⟨fun h ↦ by have := hb.symm.trans ((congrArg orderOf h).trans hc); nlinarith,
         Or.inl (hb ▸ hc ▸ dvd_mul_right p q)⟩
      have hcd : (powerGraph G).Adj c d := powerGraph_adj_iff_orderOf_dvd_of_isCyclic.mpr
        ⟨fun h ↦ by have := hc.symm.trans ((congrArg orderOf h).trans hd); nlinarith,
         Or.inr (hc ▸ hd ▸ dvd_mul_left q p)⟩
      have hnac : ¬ (powerGraph G).Adj a c := by
        rw [powerGraph_adj_iff_orderOf_dvd_of_isCyclic, ha, hc]
        rintro ⟨-, h | h⟩
        · have hpq' : p ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [sq] using h)
          exact hpq ((hq.dvd_iff_eq hp.ne_one).mp hpq').symm
        · have hqp' : q ∣ p := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [sq] using h)
          exact hpq ((hp.dvd_iff_eq hq.ne_one).mp hqp')
      have hnad : ¬ (powerGraph G).Adj a d := by
        rw [powerGraph_adj_iff_orderOf_dvd_of_isCyclic, ha, hd]
        rintro ⟨-, h | h⟩
        · exact hpq ((hq.dvd_iff_eq hp.ne_one).mp
            ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h)).symm
        · exact hpq ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow h))
      have hnbd : ¬ (powerGraph G).Adj b d := by
        rw [powerGraph_adj_iff_orderOf_dvd_of_isCyclic, hb, hd]
        rintro ⟨-, h | h⟩
        · exact hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm
        · exact hpq ((hp.dvd_iff_eq hq.ne_one).mp h)
      exact (SimpleGraph.isCograph_iff_forall_four.mp hG) a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
  · rcases hcard with h1 | hpp | ⟨p, q, hp, hq, -, hmul⟩
    · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp h1.le
      exact SimpleGraph.isCograph_of_subsingleton
    · rw [powerGraph_eq_top_iff.mpr ⟨‹IsCyclic G›, Or.inr hpp⟩]
      exact SimpleGraph.isCograph_top
    · rw [SimpleGraph.isCograph_iff_forall_four]
      rintro a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
      have hne_ac : a ≠ c := fun hac ↦ hnad (hac ▸ hcd)
      have hne_bd : b ≠ d := fun hbd ↦ hnad (hbd ▸ hab)
      have hprime_of_nonuniv : ∀ u v : G, u ≠ v → ¬ (powerGraph G).Adj u v → (orderOf u).Prime := by
        intro u v huv hnadj
        have hu1 : orderOf u ≠ 1 := fun h1 ↦ by
          have hu_eq := orderOf_eq_one_iff.mp h1
          subst hu_eq
          exact hnadj (powerGraph_adj_one_left.mpr huv.symm)
        have hun : orderOf u ≠ Nat.card G := fun hn ↦
          hnadj (powerGraph_adj_universal_of_orderOf_eq_natCard hn huv)
        obtain ⟨d₁, d₂, hd₁, hd₂, hd⟩ := Nat.dvd_mul.mp (hmul ▸ orderOf_dvd_natCard u)
        rcases (Nat.dvd_prime hp).mp hd₁ with rfl | rfl <;>
          rcases (Nat.dvd_prime hq).mp hd₂ with rfl | rfl
        · exact (hu1 hd.symm).elim
        · simpa [← hd] using hq
        · simpa [← hd] using hp
        · exact (hun (hd.symm.trans hmul.symm)).elim
      have ha_prime : (orderOf a).Prime := hprime_of_nonuniv a c hne_ac hnac
      have hb_prime : (orderOf b).Prime := hprime_of_nonuniv b d hne_bd hnbd
      have hc_prime : (orderOf c).Prime :=
        hprime_of_nonuniv c a hne_ac.symm fun h ↦ hnac h.symm
      have hab_eq := zpowers_eq_of_powerGraph_adj_of_prime_orderOf ha_prime hb_prime hab
      have hbc_eq := zpowers_eq_of_powerGraph_adj_of_prime_orderOf hb_prime hc_prime hbc
      exact hnac ⟨hne_ac, Or.inl (hab_eq.trans hbc_eq ▸ Subgroup.mem_zpowers a)⟩

end CyclicCograph

/-! ### 4. Cameron–Manna–Mehatari Family Predicates and Properties (under standard Lean axioms) -/

section CMMFamily

/-- Arithmetic parameter condition for `PSL(2, p ^ k)` in the Cameron–Manna–Mehatari classification:
`p` is prime, `k > 0`, `q = p ^ k ≥ 4`, and setting `d = gcd(q - 1, 2)`, both `(q - 1) / d` and
`(q + 1) / d` satisfy `Nat.IsPrimePowOrSemiprime`. -/
def IsPSL2CographParam (p k : ℕ) : Prop :=
  p.Prime ∧ 0 < k ∧ 4 ≤ p ^ k ∧
    ((p ^ k - 1) / Nat.gcd (p ^ k - 1) 2).IsPrimePowOrSemiprime ∧
    ((p ^ k + 1) / Nat.gcd (p ^ k - 1) 2).IsPrimePowOrSemiprime

/-- Definitional expansion of `Group.IsPSL2CographParam`. -/
lemma isPSL2CographParam_def (p k : ℕ) :
    IsPSL2CographParam p k =
      (p.Prime ∧ 0 < k ∧ 4 ≤ p ^ k ∧
        ((p ^ k - 1) / Nat.gcd (p ^ k - 1) 2).IsPrimePowOrSemiprime ∧
        ((p ^ k + 1) / Nat.gcd (p ^ k - 1) 2).IsPrimePowOrSemiprime) :=
  rfl

@[simp, grind =]
theorem isPSL2CographParam_iff {p k : ℕ} :
    IsPSL2CographParam p k ↔
      p.Prime ∧ 0 < k ∧ 4 ≤ p ^ k ∧
        ((p ^ k - 1) / Nat.gcd (p ^ k - 1) 2).IsPrimePowOrSemiprime ∧
        ((p ^ k + 1) / Nat.gcd (p ^ k - 1) 2).IsPrimePowOrSemiprime :=
  Iff.rfl

/-- Exact divisibility guard for `Group.IsPSL2CographParam`: `gcd(p ^ k - 1, 2)` divides both
`p ^ k - 1` and `p ^ k + 1`. -/
theorem IsPSL2CographParam.gcd_dvd_sub_and_add {p k : ℕ} (h : IsPSL2CographParam p k) :
    Nat.gcd (p ^ k - 1) 2 ∣ p ^ k - 1 ∧ Nat.gcd (p ^ k - 1) 2 ∣ p ^ k + 1 := by
  refine ⟨Nat.gcd_dvd_left _ _, ?_⟩
  have heq : p ^ k + 1 = p ^ k - 1 + 2 := by
    have := h.2.2.1
    omega
  rw [heq]
  exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

/-- Arithmetic parameter condition for the Suzuki group `Sz(2 ^ (2m + 1))` (`TauCeti.suzukiGroup m`)
in the Cameron–Manna–Mehatari classification: `m ≥ 1` and each of the three odd Hall cyclic orders
`2 ^ (2m + 1) - 1`, `2 ^ (2m + 1) + 2 ^ (m + 1) + 1`, and `2 ^ (2m + 1) - 2 ^ (m + 1) + 1`
satisfies `Nat.IsPrimePowOrSemiprime`. -/
def IsSuzukiCographParam (m : ℕ) : Prop :=
  1 ≤ m ∧
    (2 ^ (2 * m + 1) - 1).IsPrimePowOrSemiprime ∧
    (2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1).IsPrimePowOrSemiprime ∧
    (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1).IsPrimePowOrSemiprime

/-- Definitional expansion of `Group.IsSuzukiCographParam`. -/
lemma isSuzukiCographParam_def (m : ℕ) :
    IsSuzukiCographParam m =
      (1 ≤ m ∧
        (2 ^ (2 * m + 1) - 1).IsPrimePowOrSemiprime ∧
        (2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1).IsPrimePowOrSemiprime ∧
        (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1).IsPrimePowOrSemiprime) :=
  rfl

@[simp, grind =]
theorem isSuzukiCographParam_iff {m : ℕ} :
    IsSuzukiCographParam m ↔
      1 ≤ m ∧
        (2 ^ (2 * m + 1) - 1).IsPrimePowOrSemiprime ∧
        (2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1).IsPrimePowOrSemiprime ∧
        (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1).IsPrimePowOrSemiprime :=
  Iff.rfl

/-- Membership in the Cameron–Manna–Mehatari classification family of finite non-abelian simple
groups whose power graph is a cograph:
1. `PSL(2, p ^ k)` (`Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k)`) with
   `Group.IsPSL2CographParam p k`;
2. `Sz(2 ^ (2m + 1))` (`↥(TauCeti.suzukiGroup m)`) with `Group.IsSuzukiCographParam m`; or
3. `PSL(3, 4)` (`Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2)`). -/
def IsCMMCographSimpleFamily (G : Type u) [Group G] : Prop :=
  (∃ (p k : ℕ) (_ : Fact p.Prime),
    IsPSL2CographParam p k ∧
      Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k))) ∨
  (∃ m : ℕ, IsSuzukiCographParam m ∧ Nonempty (G ≃* ↥(TauCeti.suzukiGroup m))) ∨
  Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2))

/-- Definitional expansion of `Group.IsCMMCographSimpleFamily`. -/
lemma isCMMCographSimpleFamily_def (G : Type u) [Group G] :
    IsCMMCographSimpleFamily G =
      ((∃ (p k : ℕ) (_ : Fact p.Prime),
        IsPSL2CographParam p k ∧
          Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k))) ∨
      (∃ m : ℕ, IsSuzukiCographParam m ∧ Nonempty (G ≃* ↥(TauCeti.suzukiGroup m))) ∨
      Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2))) :=
  rfl

@[grind =]
theorem isCMMCographSimpleFamily_iff {G : Type u} [Group G] :
    IsCMMCographSimpleFamily G ↔
      (∃ (p k : ℕ) (_ : Fact p.Prime),
        IsPSL2CographParam p k ∧
          Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k))) ∨
      (∃ m : ℕ, IsSuzukiCographParam m ∧ Nonempty (G ≃* ↥(TauCeti.suzukiGroup m))) ∨
      Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2)) :=
  Iff.rfl

end CMMFamily

end Group

namespace MulEquiv

/-- Universe-polymorphic group-isomorphism invariance of `Group.IsCMMCographSimpleFamily`. -/
theorem isCMMCographSimpleFamily_iff {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    Group.IsCMMCographSimpleFamily G ↔ Group.IsCMMCographSimpleFamily H := by
  refine ⟨?_, ?_⟩
  · rintro (⟨p, k, hp, hpk, ⟨f⟩⟩ | ⟨m, hm, ⟨f⟩⟩ | hf)
    · exact Or.inl ⟨p, k, hp, hpk, ⟨e.symm.trans f⟩⟩
    · exact Or.inr (Or.inl ⟨m, hm, ⟨e.symm.trans f⟩⟩)
    · obtain ⟨f⟩ := hf
      exact Or.inr (Or.inr ⟨e.symm.trans f⟩)
  · rintro (⟨p, k, hp, hpk, ⟨f⟩⟩ | ⟨m, hm, ⟨f⟩⟩ | hf)
    · exact Or.inl ⟨p, k, hp, hpk, ⟨e.trans f⟩⟩
    · exact Or.inr (Or.inl ⟨m, hm, ⟨e.trans f⟩⟩)
    · obtain ⟨f⟩ := hf
      exact Or.inr (Or.inr ⟨e.trans f⟩)

end MulEquiv

namespace Group

section CMMStandardAxioms

private lemma not_isMulCommutative_of_commutator_eq_top_of_surjective {S Q : Type*} [Group S]
    [Group Q] [Nontrivial Q] (hcomm : commutator S = ⊤) {f : S →* Q}
    (hsurj : Function.Surjective f) :
    ¬ IsMulCommutative Q := by
  intro hQ
  have hker : commutator S ≤ f.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (hQ.is_comm.comm (f x) (f y))
  rw [hcomm, top_le_iff] at hker
  obtain ⟨q₁, q₂, hne⟩ := exists_pair_ne Q
  obtain ⟨s₁, rfl⟩ := hsurj q₁
  obtain ⟨s₂, rfl⟩ := hsurj q₂
  have hs₁ : f s₁ = 1 := MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_top s₁)
  have hs₂ : f s₂ = 1 := MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_top s₂)
  exact hne (hs₁.trans hs₂.symm)

/-- Every group belonging to `Group.IsCMMCographSimpleFamily` is finite. -/
theorem IsCMMCographSimpleFamily.finite {G : Type u} [Group G]
    (h : IsCMMCographSimpleFamily G) :
    Finite G := by
  rcases h with ⟨p, k, _, -, ⟨e⟩⟩ | ⟨m, -, ⟨e⟩⟩ | he
  · exact Finite.of_equiv _ e.symm.toEquiv
  · exact Finite.of_equiv _ e.symm.toEquiv
  · obtain ⟨e⟩ := he
    exact Finite.of_equiv _ e.symm.toEquiv

/-- Every group belonging to `Group.IsCMMCographSimpleFamily` is a non-abelian simple group. -/
theorem IsCMMCographSimpleFamily.isNonabelianSimple {G : Type u} [Group G]
    (h : IsCMMCographSimpleFamily G) :
    IsNonabelianSimple G := by
  rcases h with ⟨p, k, _, ⟨-, hk, hq4, -, -⟩, ⟨e⟩⟩ | ⟨m, ⟨hm, -, -, -⟩, ⟨e⟩⟩ | he
  · have hcard : 4 ≤ Nat.card (GaloisField p k) := by
      rw [GaloisField.card p k hk.ne']
      exact hq4
    have hsimp : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k)) :=
      Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard hcard
    have hncomm : ¬ IsMulCommutative
        (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k)) :=
      not_isMulCommutative_of_commutator_eq_top_of_surjective
        (Matrix.SpecialLinearGroup.commutator_eq_top_of_four_le_natCard hcard)
        (QuotientGroup.mk'_surjective _)
    have hns : IsNonabelianSimple
        (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k)) :=
      @IsNonabelianSimple.mk _ _ hsimp hncomm
    exact IsNonabelianSimple.of_mulEquiv (h := hns) e.symm
  · have hm0 : m ≠ 0 := by omega
    have hsimp : IsSimpleGroup ↥(TauCeti.suzukiGroup m) :=
      TauCeti.Suzuki.isSimpleGroup_suzukiGroup m hm0
    have hperf : IsPerfect ↥(TauCeti.suzukiGroup m) :=
      TauCeti.Suzuki.isPerfect_suzukiGroup hm0
    have hncomm : ¬ IsMulCommutative ↥(TauCeti.suzukiGroup m) :=
      IsPerfect.not_isMulCommutative ↥(TauCeti.suzukiGroup m)
    have hns : IsNonabelianSimple ↥(TauCeti.suzukiGroup m) :=
      @IsNonabelianSimple.mk _ _ hsimp hncomm
    exact IsNonabelianSimple.of_mulEquiv (h := hns) e.symm
  · obtain ⟨e⟩ := he
    have hsimp :
        IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2)) :=
      Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_three_le_card (by simp)
    have hncomm : ¬ IsMulCommutative
        (Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2)) :=
      not_isMulCommutative_of_commutator_eq_top_of_surjective
        (Matrix.SpecialLinearGroup.commutator_eq_top_of_three_le_card (by simp))
        (QuotientGroup.mk'_surjective _)
    have hns : IsNonabelianSimple
        (Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2)) :=
      @IsNonabelianSimple.mk _ _ hsimp hncomm
    exact IsNonabelianSimple.of_mulEquiv (h := hns) e.symm

end CMMStandardAxioms

/-! ### 5. Unmarked Witnesses and Hypothesis-Sharpness Counterexamples -/

section StandardAxiomWitnesses

/-- Positive non-abelian simple witness under standard Lean axioms: the power graph of `A₅`
(`alternatingGroup (Fin 5)`) is a cograph, since every non-identity element of `A₅` has prime
order `2`, `3`, or `5`. -/
theorem isCograph_powerGraph_alternatingGroup_fin_five :
    (powerGraph (alternatingGroup (Fin 5))).IsCograph := by
  apply isCograph_powerGraph_of_forall_prime_orderOf
  intro x hx1
  let σ : Equiv.Perm (Fin 5) := x.val
  have hσ1 : σ ≠ 1 := fun h ↦ hx1 (Subtype.ext h)
  have hsign : Equiv.Perm.sign σ = 1 := Equiv.Perm.mem_alternatingGroup.mp x.property
  have hct_ne : σ.cycleType ≠ 0 := mt Equiv.Perm.cycleType_eq_zero.mp hσ1
  have hsum_le : σ.cycleType.sum ≤ 5 := by simpa using σ.sum_cycleType_le
  have h2le : ∀ m ∈ σ.cycleType, 2 ≤ m := fun _ hm ↦ Equiv.Perm.two_le_of_mem_cycleType hm
  have hcard_mul : 2 * Multiset.card σ.cycleType ≤ σ.cycleType.sum := by
    simpa [mul_comm] using Multiset.card_nsmul_le_sum h2le
  rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType]
  obtain ⟨m₁, hm₁⟩ := Multiset.exists_mem_of_ne_zero hct_ne
  set s := σ.cycleType.erase m₁
  have hct₁ : σ.cycleType = m₁ ::ₘ s := (Multiset.cons_erase hm₁).symm
  rcases eq_or_ne s 0 with hs0 | hs
  · rw [hs0] at hct₁
    have hm₁_2 : 2 ≤ m₁ := h2le m₁ hm₁
    have hm₁_5 : m₁ ≤ 5 := by simpa [hct₁] using hsum_le
    rw [Equiv.Perm.sign_of_cycleType, hct₁] at hsign
    rw [hct₁]
    interval_cases m₁
    · exact absurd hsign (by decide)
    · decide
    · exact absurd hsign (by decide)
    · decide
  · obtain ⟨m₂, hm₂⟩ := Multiset.exists_mem_of_ne_zero hs
    set t := s.erase m₂
    have hct : σ.cycleType = m₁ ::ₘ m₂ ::ₘ t :=
      hct₁.trans (congrArg (m₁ ::ₘ ·) (Multiset.cons_erase hm₂).symm)
    have ht0 : t = 0 := by
      rw [← Multiset.card_eq_zero]
      have hcard_le : Multiset.card σ.cycleType ≤ 2 := by omega
      simpa [hct] using hcard_le
    rw [ht0] at hct
    have hm₁_2 : 2 ≤ m₁ := h2le m₁ hm₁
    have hm₂_2 : 2 ≤ m₂ := h2le m₂ (by simp [hct])
    have hm_sum : m₁ + m₂ ≤ 5 := by simpa [hct] using hsum_le
    have hm₁_3 : m₁ ≤ 3 := by omega
    have hm₂_3 : m₂ ≤ 3 := by omega
    rw [Equiv.Perm.sign_of_cycleType, hct] at hsign
    rw [hct]
    interval_cases m₁ <;> interval_cases m₂
    · decide
    · exact absurd hsign (by decide)
    · exact absurd hsign (by decide)
    · omega

/-- Negative non-abelian simple witness under standard Lean axioms: `alternatingGroup (Fin 7)`
is a finite non-abelian simple group whose power graph is **not** a cograph, witnessed by an
explicit induced `P₄` on elements of orders `4`, `2`, `6`, and `3`. -/
theorem not_isCograph_powerGraph_alternatingGroup_fin_seven :
    ¬ (powerGraph (alternatingGroup (Fin 7))).IsCograph := by
  intro hG
  let σa : Equiv.Perm (Fin 7) :=
    Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 4 5
  let σb : Equiv.Perm (Fin 7) := Equiv.swap 0 2 * Equiv.swap 1 3
  let σt : Equiv.Perm (Fin 7) := Equiv.swap 4 5 * Equiv.swap 5 6
  have hσa_sq : σa ^ 2 = σb := by
    ext i; fin_cases i <;> simp [σa, σb, sq, Equiv.swap_apply_def]
  have hσb_sq : σb ^ 2 = 1 := by
    ext i; fin_cases i <;> simp [σb, sq, Equiv.swap_apply_def]
  have hσt_cb : σt ^ 3 = 1 := by
    ext i; fin_cases i <;> simp [σt, pow_three, Equiv.swap_apply_def]
  have hcomm : Commute σt σb := by
    change σt * σb = σb * σt
    ext i; fin_cases i <;> simp [σt, σb, Equiv.swap_apply_def]
  have hσb_ne : σb ≠ 1 := by
    intro h
    have h0 : σb 0 = 0 := congrArg (fun g : Equiv.Perm (Fin 7) ↦ g 0) h
    simp [σb, Equiv.swap_apply_def] at h0
  have hσt2_ne : σt ^ 2 ≠ 1 := by
    intro h
    have h4 : (σt ^ 2) 4 = 4 := congrArg (fun g : Equiv.Perm (Fin 7) ↦ g 4) h
    simp [σt, sq, Equiv.swap_apply_def] at h4
  have hσa4 : σa ^ 4 = 1 := by
    calc
      σa ^ 4 = (σa ^ 2) ^ 2 := by rw [← pow_mul]
      _ = σb ^ 2 := by rw [hσa_sq]
      _ = 1 := hσb_sq
  have hσc3_eq : (σt * σb) ^ 3 = σb := by
    rw [hcomm.mul_pow, hσt_cb, one_mul, pow_succ, hσb_sq, one_mul]
  have hσc6 : (σt * σb) ^ 6 = 1 := by
    calc
      (σt * σb) ^ 6 = ((σt * σb) ^ 3) ^ 2 := by rw [← pow_mul]
      _ = σb ^ 2 := by rw [hσc3_eq]
      _ = 1 := hσb_sq
  have hσc2_eq : (σt * σb) ^ 2 = σt ^ 2 := by
    rw [hcomm.mul_pow, hσb_sq, mul_one]
  have hσd3 : (σt ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm 2 3, pow_mul, hσt_cb, one_pow]
  have hσa_mem : σa ∈ alternatingGroup (Fin 7) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 7) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 7) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 7) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (4 : Fin 7) ≠ 5)]
    decide
  have hσt_mem : σt ∈ alternatingGroup (Fin 7) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide : (4 : Fin 7) ≠ 5),
      Equiv.Perm.sign_swap (by decide : (5 : Fin 7) ≠ 6)]
    decide
  let a : alternatingGroup (Fin 7) := ⟨σa, hσa_mem⟩
  let b : alternatingGroup (Fin 7) := a ^ 2
  let c : alternatingGroup (Fin 7) := ⟨σt, hσt_mem⟩ * b
  let d : alternatingGroup (Fin 7) := c ^ 2
  have hcoe_a : (a : Equiv.Perm (Fin 7)) = σa := rfl
  have hcoe_b : (b : Equiv.Perm (Fin 7)) = σb := by
    rw [Subgroup.coe_pow, hcoe_a, hσa_sq]
  have hcoe_c : (c : Equiv.Perm (Fin 7)) = σt * σb := by
    rw [Subgroup.coe_mul, hcoe_b]
  have hcoe_d : (d : Equiv.Perm (Fin 7)) = σt ^ 2 := by
    rw [Subgroup.coe_pow, hcoe_c, hσc2_eq]
  have ha_ord : orderOf a = 4 := by
    rw [← Subgroup.orderOf_coe, hcoe_a]
    have hd4 : orderOf σa ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hσa4
    have hnd1 : orderOf σa ≠ 1 := mt orderOf_eq_one_iff.mp fun h ↦ hσb_ne (by simp [← hσa_sq, h])
    have hnd2 : orderOf σa ≠ 2 := fun h ↦ hσb_ne (hσa_sq ▸ h ▸ pow_orderOf_eq_one σa)
    have hle : orderOf σa ≤ 4 := Nat.le_of_dvd (by decide) hd4
    have hne3 : orderOf σa ≠ 3 := fun h ↦ by rw [h] at hd4; exact absurd hd4 (by decide)
    have hpos : 0 < orderOf σa := orderOf_pos σa
    omega
  have hb_ord : orderOf b = 2 := by
    rw [← Subgroup.orderOf_coe, hcoe_b]
    exact orderOf_eq_prime hσb_sq hσb_ne
  have hc_ord : orderOf c = 6 := by
    rw [← Subgroup.orderOf_coe, hcoe_c]
    have hd6 : orderOf (σt * σb) ∣ 6 := orderOf_dvd_iff_pow_eq_one.mpr hσc6
    have hnd2 : ¬ orderOf (σt * σb) ∣ 2 :=
      mt orderOf_dvd_iff_pow_eq_one.mp (hσc2_eq.symm ▸ hσt2_ne)
    have hnd3 : ¬ orderOf (σt * σb) ∣ 3 :=
      mt orderOf_dvd_iff_pow_eq_one.mp (hσc3_eq.symm ▸ hσb_ne)
    have hpos : 0 < orderOf (σt * σb) := orderOf_pos _
    have hle : orderOf (σt * σb) ≤ 6 := Nat.le_of_dvd (by decide) hd6
    have hne1 : orderOf (σt * σb) ≠ 1 := fun h ↦ by rw [h] at hnd2; exact hnd2 (one_dvd 2)
    have hne2 : orderOf (σt * σb) ≠ 2 := fun h ↦ by rw [h] at hnd2; exact hnd2 dvd_rfl
    have hne3 : orderOf (σt * σb) ≠ 3 := fun h ↦ by rw [h] at hnd3; exact hnd3 dvd_rfl
    have hne4 : orderOf (σt * σb) ≠ 4 := fun h ↦ by rw [h] at hd6; exact absurd hd6 (by decide)
    have hne5 : orderOf (σt * σb) ≠ 5 := fun h ↦ by rw [h] at hd6; exact absurd hd6 (by decide)
    omega
  have hd_ord : orderOf d = 3 := by
    rw [← Subgroup.orderOf_coe, hcoe_d]
    exact orderOf_eq_prime hσd3 hσt2_ne
  have hc3_eq_b : c ^ 3 = b := Subtype.ext (by rw [Subgroup.coe_pow, hcoe_c, hcoe_b, hσc3_eq])
  have hab : (powerGraph (alternatingGroup (Fin 7))).Adj a b :=
    ⟨fun h ↦ by have := ha_ord.symm.trans ((congrArg orderOf h).trans hb_ord); omega,
     Or.inr (Subgroup.npow_mem_zpowers a 2)⟩
  have hbc : (powerGraph (alternatingGroup (Fin 7))).Adj b c :=
    ⟨fun h ↦ by have := hb_ord.symm.trans ((congrArg orderOf h).trans hc_ord); omega,
     Or.inl (hc3_eq_b ▸ Subgroup.npow_mem_zpowers c 3)⟩
  have hcd : (powerGraph (alternatingGroup (Fin 7))).Adj c d :=
    ⟨fun h ↦ by have := hc_ord.symm.trans ((congrArg orderOf h).trans hd_ord); omega,
     Or.inr (Subgroup.npow_mem_zpowers c 2)⟩
  have not_adj_of_ord : ∀ {u v : alternatingGroup (Fin 7)},
      ¬ orderOf u ∣ orderOf v → ¬ orderOf v ∣ orderOf u →
      ¬ (powerGraph (alternatingGroup (Fin 7))).Adj u v := by
    rintro u v h1 h2 ⟨-, h | h⟩
    · exact h1 (orderOf_dvd_of_mem_zpowers' h)
    · exact h2 (orderOf_dvd_of_mem_zpowers' h)
  have hnac : ¬ (powerGraph (alternatingGroup (Fin 7))).Adj a c :=
    not_adj_of_ord (by rw [ha_ord, hc_ord]; decide) (by rw [ha_ord, hc_ord]; decide)
  have hnad : ¬ (powerGraph (alternatingGroup (Fin 7))).Adj a d :=
    not_adj_of_ord (by rw [ha_ord, hd_ord]; decide) (by rw [ha_ord, hd_ord]; decide)
  have hnbd : ¬ (powerGraph (alternatingGroup (Fin 7))).Adj b d :=
    not_adj_of_ord (by rw [hb_ord, hd_ord]; decide) (by rw [hb_ord, hd_ord]; decide)
  exact (SimpleGraph.isCograph_iff_forall_four.mp hG) a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩

/-- Hypothesis-sharpness counterexample (dropping `[Group.IsNonabelianSimple G]`): the finite
cyclic group `Multiplicative (ZMod 6)` of semiprime order `6 = 2 * 3` has a cograph power graph,
yet is neither non-abelian simple nor a member of `Group.IsCMMCographSimpleFamily`. -/
theorem isCograph_powerGraph_and_not_isCMMCographSimpleFamily_zmod_six :
    (powerGraph (Multiplicative (ZMod 6))).IsCograph ∧
      ¬ IsNonabelianSimple (Multiplicative (ZMod 6)) ∧
      ¬ IsCMMCographSimpleFamily (Multiplicative (ZMod 6)) := by
  have hcograph : (powerGraph (Multiplicative (ZMod 6))).IsCograph := by
    rw [isCograph_powerGraph_of_isCyclic_iff, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact Nat.isPrimePowOrSemiprime_mul_of_prime Nat.prime_two Nat.prime_three
  have hnot_ns : ¬ IsNonabelianSimple (Multiplicative (ZMod 6)) :=
    fun h ↦ h.not_isMulCommutative inferInstance
  exact ⟨hcograph, hnot_ns, fun h ↦ hnot_ns h.isNonabelianSimple⟩

/-- Hypothesis-sharpness counterexample (dropping non-commutativity while keeping `[Finite G]` and
`[IsSimpleGroup G]`): the prime-order simple group `Multiplicative (ZMod 2)` is finite and simple
and has a cograph power graph, yet does not belong to `Group.IsCMMCographSimpleFamily`. -/
theorem isSimpleGroup_and_not_isCMMCographSimpleFamily_zmod_two :
    IsSimpleGroup (Multiplicative (ZMod 2)) ∧
      (powerGraph (Multiplicative (ZMod 2))).IsCograph ∧
      ¬ IsCMMCographSimpleFamily (Multiplicative (ZMod 2)) := by
  have hsimp : IsSimpleGroup (Multiplicative (ZMod 2)) :=
    Group.isPrimeCyclicSimple_multiplicative_zmod_two.isSimpleGroup
  have hcograph : (powerGraph (Multiplicative (ZMod 2))).IsCograph := by
    rw [isCograph_powerGraph_of_isCyclic_iff, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact Nat.prime_two.isPrimePowOrSemiprime
  have hnot_cmm : ¬ IsCMMCographSimpleFamily (Multiplicative (ZMod 2)) :=
    fun h ↦ h.isNonabelianSimple.not_isMulCommutative inferInstance
  exact ⟨hsimp, hcograph, hnot_cmm⟩

/-- Negative cyclic witness: the power graph of `Multiplicative (ZMod 12)` is not a cograph since
`12 = 2 ^ 2 * 3` fails `Nat.IsPrimePowOrSemiprime`. -/
theorem not_isCograph_powerGraph_zmod_twelve :
    ¬ (powerGraph (Multiplicative (ZMod 12))).IsCograph := by
  rw [isCograph_powerGraph_of_isCyclic_iff, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact (Nat.not_isPrimePowOrSemiprime_iff (by decide : 0 < 12)).mpr
    (Or.inr ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, by decide⟩)

/-- Positive parameter witness for Suzuki groups: `m = 1` (`Sz(8)`) satisfies
`Group.IsSuzukiCographParam`, since the odd Hall cyclic orders `7`, `13`, and `5` are all prime. -/
theorem isSuzukiCographParam_one : IsSuzukiCographParam 1 := by
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · exact (by decide : Nat.Prime 7).isPrimePowOrSemiprime
  · exact (by decide : Nat.Prime 13).isPrimePowOrSemiprime
  · exact (by decide : Nat.Prime 5).isPrimePowOrSemiprime

/-- Negative parameter witness for Suzuki groups: `m = 7` (`Sz(32768)`) fails
`Group.IsSuzukiCographParam`, because `2 ^ 15 - 1 = 32767 = 7 * 31 * 151` is a product of three
distinct primes. -/
theorem not_isSuzukiCographParam_seven : ¬ IsSuzukiCographParam 7 := by
  intro h
  have hnot : ¬ (2 ^ (2 * 7 + 1) - 1).IsPrimePowOrSemiprime :=
    (Nat.not_isPrimePowOrSemiprime_iff (by decide)).mpr
      (Or.inl ⟨7, 31, 151, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide⟩)
  exact hnot h.2.1

/-- Positive parameter witness for `PSL(2, 4)` (`p = 2, k = 2`): `(4 - 1) / 1 = 3` and
`(4 + 1) / 1 = 5` are prime. -/
theorem isPSL2CographParam_two_two : IsPSL2CographParam 2 2 :=
  ⟨Nat.prime_two, by decide, by decide,
    Nat.prime_three.isPrimePowOrSemiprime, (by decide : Nat.Prime 5).isPrimePowOrSemiprime⟩

/-- Positive parameter witness for `PSL(2, 11)` (`p = 11, k = 1`): `(11 - 1) / 2 = 5` is prime and
`(11 + 1) / 2 = 6 = 2 * 3` is semiprime. -/
theorem isPSL2CographParam_eleven_one : IsPSL2CographParam 11 1 :=
  ⟨by decide, by decide, by decide,
    (by decide : Nat.Prime 5).isPrimePowOrSemiprime,
    Nat.isPrimePowOrSemiprime_mul_of_prime Nat.prime_two Nat.prime_three⟩

/-- Negative parameter witness for `PSL(2, 23)` (`p = 23, k = 1`): `(23 + 1) / 2 = 12 = 2 ^ 2 * 3`
fails `Nat.IsPrimePowOrSemiprime`. -/
theorem not_isPSL2CographParam_twentyThree_one : ¬ IsPSL2CographParam 23 1 := by
  intro h
  have hnot : ¬ ((23 ^ 1 + 1) / Nat.gcd (23 ^ 1 - 1) 2).IsPrimePowOrSemiprime :=
    (Nat.not_isPrimePowOrSemiprime_iff (by decide)).mpr
      (Or.inr ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, by decide⟩)
  exact hnot h.2.2.2.2

end StandardAxiomWitnesses

/-! ### 6. Canonical Cameron–Manna–Mehatari Megatheorem and Corollaries -/

section CMMMegatheorem

/-- **Cameron–Manna–Mehatari Classification of Finite Non-Abelian Simple Groups with Cograph Power
Graph** (P. J. Cameron, P. Manna, and R. Mehatari, *On finite groups whose power graph is a
cograph*, J. Algebra **591** (2022), 59–74, Theorem 1.3): for every finite non-abelian simple
group `G`, the power graph `Group.powerGraph G` is a cograph if and only if `G` belongs to
`Group.IsCMMCographSimpleFamily` (that is, `G` is isomorphic to `PSL(2, q)` with
`Group.IsPSL2CographParam`, to `Sz(2 ^ (2m + 1))` with `Group.IsSuzukiCographParam`, or to
`PSL(3, 4)`). -/
megatheorem cameronMannaMehatari_isCograph_powerGraph_iff {G : Type u} [Group G] [Finite G]
    [IsNonabelianSimple G] :
    (powerGraph G).IsCograph ↔ IsCMMCographSimpleFamily G

/-- Forward implication of the Cameron–Manna–Mehatari theorem: every finite non-abelian simple
group whose power graph is a cograph belongs to `Group.IsCMMCographSimpleFamily`. -/
@[megatheorem_corollary]
theorem isCMMCographSimpleFamily_of_isCograph_powerGraph {G : Type u} [Group G] [Finite G]
    [IsNonabelianSimple G] (h : (powerGraph G).IsCograph) :
    IsCMMCographSimpleFamily G :=
  cameronMannaMehatari_isCograph_powerGraph_iff.mp h

/-- Reverse implication of the Cameron–Manna–Mehatari theorem (requiring no finiteness or
simplicity typeclass assumptions on `G`, since `Group.IsCMMCographSimpleFamily` implies both under
standard Lean axioms): every group in `Group.IsCMMCographSimpleFamily` has a cograph power
graph. -/
@[megatheorem_corollary]
theorem isCograph_powerGraph_of_isCMMCographSimpleFamily {G : Type u} [Group G]
    (h : IsCMMCographSimpleFamily G) :
    (powerGraph G).IsCograph := by
  have := h.finite
  have := h.isNonabelianSimple
  exact cameronMannaMehatari_isCograph_powerGraph_iff.mpr h

/-- If `(p, k)` satisfies `Group.IsPSL2CographParam`, then the power graph of
`Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k)` is a cograph. -/
@[megatheorem_corollary]
theorem isCograph_powerGraph_psl_two_of_isPSL2CographParam {p k : ℕ} [hp : Fact p.Prime]
    (h : IsPSL2CographParam p k) :
    (powerGraph (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k))).IsCograph :=
  isCograph_powerGraph_of_isCMMCographSimpleFamily (Or.inl ⟨p, k, hp, h, ⟨MulEquiv.refl _⟩⟩)

/-- If `m` satisfies `Group.IsSuzukiCographParam`, then the power graph of
`↥(TauCeti.suzukiGroup m)` is a cograph. -/
@[megatheorem_corollary]
theorem isCograph_powerGraph_suzukiGroup_of_isSuzukiCographParam {m : ℕ}
    (h : IsSuzukiCographParam m) :
    (powerGraph ↥(TauCeti.suzukiGroup m)).IsCograph :=
  isCograph_powerGraph_of_isCMMCographSimpleFamily (Or.inr (Or.inl ⟨m, h, ⟨MulEquiv.refl _⟩⟩))

/-- The power graph of `PSL(3, 4)` (`Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2)`)
is a cograph. -/
@[megatheorem_corollary]
theorem isCograph_powerGraph_psl_three_four :
    (powerGraph (Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2))).IsCograph :=
  isCograph_powerGraph_of_isCMMCographSimpleFamily (Or.inr (Or.inr ⟨MulEquiv.refl _⟩))

end CMMMegatheorem

end Group
