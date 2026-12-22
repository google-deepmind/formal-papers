module

public import PaperLib.GroupTheory.ElementOrderSum.Basic
public import Mathlib.Algebra.Squarefree.Basic

import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.ZGroup

/-!
# Divisibility Properties of Element-Order Sums and $\psi$-Divisible Finite Groups

Divisibility arithmetic of the sum of element orders $\psi(M) = \sum_{x \in M} \mathrm{ord}(x)$
and structural characterizations of $\psi$-divisible finite groups:

1. **Multiplicativity equivalence (`Monoid.elementOrderSum_prod_eq_mul_iff`)**: for finite groups
   $G_1, G_2$, $\psi(G_1 \times G_2) = \psi(G_1) \psi(G_2)$ if and only if
   $\gcd(|G_1|, |G_2|) = 1$ (Amiri--Jafarian Amiri 2011).
2. **Prime-power divisibility and coprimality**:
   - `Nat.Prime.cyclicElementOrderSum_pow_dvd_iff`: for a prime $p$ and $a, b \in \mathbb{N}$,
     $\psi(C_{p^a}) \mid \psi(C_{p^b})$ if and only if $(2a + 1) \mid (2b + 1)$.
   - `Nat.Prime.coprime_cyclicElementOrderSum_pow`: for a prime $p$ and coprime odd numbers
     $2a + 1$ and $2b + 1$, $\gcd(\psi(C_{p^a}), \psi(C_{p^b})) = 1$, specializing to pairwise
     coprimality of $\psi(C_p)$, $\psi(C_{p^2})$, and $\psi(C_{p^3})$.
3. **$\psi$-divisible groups (`Group.IsPsiDivisible`)**: a group $G$ is $\psi$-divisible when
   $\psi(H) \mid \psi(G)$ for every subgroup $H \le G$ (intended for finite groups; infinite
   groups satisfy the predicate vacuously via the junk value $\psi(G) = 0$). A finite commutative
   group is $\psi$-divisible if and only if it is cyclic of squarefree order
   (Harrington--Jones--Lamarche 2014, `Group.isPsiDivisible_iff_isCyclic_and_squarefree`), and an
   arbitrary finite group has every subgroup $\psi$-divisible if and only if it is cyclic of
   squarefree order (Lazorec 2021, `Group.forall_subgroup_isPsiDivisible_iff`).

## Main declarations

* `Monoid.elementOrderSum_prod_lt_mul_of_not_coprime`, `Monoid.elementOrderSum_prod_eq_mul_iff`.
* `Nat.Prime.cyclicElementOrderSum_pow_dvd_iff`, `Nat.Prime.coprime_cyclicElementOrderSum_pow`,
  `Nat.Prime.coprime_cyclicElementOrderSum_one_two`,
  `Nat.Prime.coprime_cyclicElementOrderSum_one_three`,
  `Nat.Prime.coprime_cyclicElementOrderSum_two_three`,
  `Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture`,
  `Nat.noMutualPrimeCyclicOrderSumOneTwoDvdConjecture_def`,
  `Nat.noMutualPrimeCyclicOrderSumOneTwoDvdConjecture_iff`.
* `Group.IsPsiDivisible`, `Group.isPsiDivisible_def`, `Group.isPsiDivisible_iff`,
  `MulEquiv.isPsiDivisible_iff`, `Group.IsPsiDivisible.of_isCyclic_squarefree`,
  `Group.isPsiDivisible_iff_isCyclic_and_squarefree`,
  `Group.forall_subgroup_isPsiDivisible_iff`.

## References

* Mihai-Silviu Lazorec, *A graph related to the sum of element orders of a finite group*,
  arXiv:2203.00071 (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Exact Coprimality Criterion for Direct-Product Multiplicativity -/

section MultiplicativeIff

/-- If two finite groups $G_1, G_2$ have $\gcd(|G_1|, |G_2|) \ne 1$, then
$\psi(G_1 \times G_2) < \psi(G_1)\psi(G_2)$. -/
theorem Monoid.elementOrderSum_prod_lt_mul_of_not_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (hncop : ¬ (Nat.card G₁).Coprime (Nat.card G₂)) :
    Monoid.elementOrderSum (G₁ × G₂) <
      Monoid.elementOrderSum G₁ * Monoid.elementOrderSum G₂ := by
  classical
  let _ := Fintype.ofFinite G₁
  let _ := Fintype.ofFinite G₂
  have hnot : ¬ (Fintype.card G₁).Coprime (Fintype.card G₂) := by
    simpa [Nat.card_eq_fintype_card] using hncop
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  obtain ⟨x₁, hx₁⟩ := exists_prime_orderOf_dvd_card p (hp := ⟨hp⟩) hp1
  obtain ⟨x₂, hx₂⟩ := exists_prime_orderOf_dvd_card p (hp := ⟨hp⟩) hp2
  have hle : ∀ z : G₁ × G₂, orderOf z ≤ orderOf z.1 * orderOf z.2 := fun z ↦ by
    rw [Prod.orderOf_mk]
    exact Nat.le_of_dvd (mul_pos (orderOf_pos z.1) (orderOf_pos z.2))
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have hlt : orderOf (x₁, x₂) < orderOf x₁ * orderOf x₂ := by
    rw [Prod.orderOf_mk, hx₁, hx₂, Nat.lcm_self]
    exact lt_mul_of_one_lt_right hp.pos hp.one_lt
  rw [Monoid.elementOrderSum_eq_sum, Monoid.elementOrderSum_eq_sum,
    Monoid.elementOrderSum_eq_sum, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type' (fun a b ↦ orderOf a * orderOf b)]
  exact Finset.sum_lt_sum (fun z _ ↦ hle z) ⟨(x₁, x₂), Finset.mem_univ _, hlt⟩

/-- For finite groups $G_1, G_2$, $\psi(G_1 \times G_2) = \psi(G_1)\psi(G_2)$ if and only if
$\gcd(|G_1|, |G_2|) = 1$. -/
theorem Monoid.elementOrderSum_prod_eq_mul_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] :
    Monoid.elementOrderSum (G₁ × G₂) =
        Monoid.elementOrderSum G₁ * Monoid.elementOrderSum G₂ ↔
      (Nat.card G₁).Coprime (Nat.card G₂) :=
  ⟨fun heq ↦ by_contra fun hncop ↦
      (Monoid.elementOrderSum_prod_lt_mul_of_not_coprime hncop).ne heq,
    Monoid.elementOrderSum_prod_of_coprime⟩

end MultiplicativeIff

/-! ### 2. Prime-Power Cyclic Divisibility and Coprimality -/

section PrimePowerDivisibility

private lemma int_neg_pow_odd_sub_one (p : ℕ) (n : ℕ) :
    ((- (p : ℤ)) ^ (2 * n + 1) - 1) = - ((p : ℤ) ^ (2 * n + 1) + 1) := by
  have hodd : Odd (2 * n + 1) := ⟨n, by omega⟩
  rw [hodd.neg_pow]
  ring

private lemma nat_pow_odd_add_one_dvd_iff {p : ℕ} (hp : 2 ≤ p) (a b : ℕ) :
    p ^ (2 * a + 1) + 1 ∣ p ^ (2 * b + 1) + 1 ↔ 2 * a + 1 ∣ 2 * b + 1 := by
  let m := 2 * a + 1
  let n := 2 * b + 1
  change p ^ m + 1 ∣ p ^ n + 1 ↔ m ∣ n
  refine ⟨fun hdvd ↦ ?_, fun hmn ↦ ?_⟩
  · have hmod : n % m = 0 := by
      by_contra hrem
      have hm_pos : 0 < m := by omega
      have hrem_pos : 0 < n % m := Nat.pos_of_ne_zero hrem
      have hrem_lt : n % m < m := Nat.mod_lt n hm_pos
      let q := n / m
      let r := n % m
      have hdiv_add : n = m * q + r := (Nat.div_add_mod n m).symm
      have hm_odd : Odd m := ⟨a, rfl⟩
      have hn_odd : Odd n := ⟨b, rfl⟩
      have hd1 : ((- (p : ℤ)) ^ m - 1) ∣ ((- (p : ℤ)) ^ (m * q) - 1) := by
        rw [pow_mul]
        exact sub_one_dvd_pow_sub_one _ q
      have hd_n : ((- (p : ℤ)) ^ m - 1) ∣ ((- (p : ℤ)) ^ n - 1) := by
        have hm' : ((- (p : ℤ)) ^ m - 1) = - ((p : ℤ) ^ m + 1) := int_neg_pow_odd_sub_one p a
        have hn' : ((- (p : ℤ)) ^ n - 1) = - ((p : ℤ) ^ n + 1) := int_neg_pow_odd_sub_one p b
        rw [hm', hn', neg_dvd, dvd_neg]
        exact_mod_cast hdvd
      have h1 : ((- (p : ℤ)) ^ n - 1) =
          (- (p : ℤ)) ^ r * (((- (p : ℤ)) ^ (m * q) - 1)) + (((- (p : ℤ)) ^ r - 1)) := by
        conv_lhs => rw [hdiv_add, pow_add, mul_comm ((- (p : ℤ)) ^ (m * q))]
        ring
      have hd_rem : ((- (p : ℤ)) ^ m - 1) ∣ ((- (p : ℤ)) ^ r - 1) := by
        have hsub := dvd_sub hd_n (dvd_mul_of_dvd_right hd1 ((- (p : ℤ)) ^ r))
        rwa [h1, add_sub_cancel_left] at hsub
      have hpm_eq : |(- (p : ℤ)) ^ m - 1| = (p : ℤ) ^ m + 1 := by
        rw [int_neg_pow_odd_sub_one p a, abs_neg, abs_of_pos (by positivity)]
      have hpr_ne : (- (p : ℤ)) ^ r - 1 ≠ 0 := by
        intro hz
        have hpr1 : |(- (p : ℤ)) ^ r| = 1 := by
          rw [sub_eq_zero.mp hz, abs_one]
        rw [abs_pow, abs_neg, abs_of_nonneg (by positivity)] at hpr1
        have hp_gt : (1 : ℤ) < (p : ℤ) ^ r :=
          one_lt_pow₀ (by exact_mod_cast hp) hrem_pos.ne'
        linarith
      have hle_abs : (p : ℤ) ^ m + 1 ≤ |(- (p : ℤ)) ^ r - 1| := by
        rw [← hpm_eq]
        exact Int.le_abs_of_dvd hpr_ne ((abs_dvd _ _).mpr hd_rem)
      have htri : |(- (p : ℤ)) ^ r - 1| ≤ (p : ℤ) ^ r + 1 := by
        have ht := abs_sub_le ((- (p : ℤ)) ^ r) 0 1
        simpa [abs_pow, abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ p)] using ht
      have hpow_lt : (p : ℤ) ^ r < (p : ℤ) ^ m :=
        pow_lt_pow_right₀ (by exact_mod_cast hp) hrem_lt
      linarith
    exact Nat.dvd_of_mod_eq_zero hmod
  · obtain ⟨k, hnk⟩ := hmn
    have hk_odd : Odd k := by
      have hn_odd : Odd n := ⟨b, rfl⟩
      rw [hnk] at hn_odd
      exact (Nat.odd_mul.mp hn_odd).2
    have hd1 : ((- (p : ℤ)) ^ m - 1) ∣ ((- (p : ℤ)) ^ n - 1) := by
      rw [hnk, pow_mul]
      exact sub_one_dvd_pow_sub_one _ k
    have hm' : ((- (p : ℤ)) ^ m - 1) = - ((p : ℤ) ^ m + 1) := int_neg_pow_odd_sub_one p a
    have hn' : ((- (p : ℤ)) ^ n - 1) = - ((p : ℤ) ^ n + 1) := int_neg_pow_odd_sub_one p b
    rw [hm', hn', neg_dvd, dvd_neg] at hd1
    exact_mod_cast hd1

/-- For every prime $p$ and all $a, b \in \mathbb{N}$, $\psi(C_{p^a}) \mid \psi(C_{p^b})$ if and
only if $(2a + 1) \mid (2b + 1)$. -/
theorem Nat.Prime.cyclicElementOrderSum_pow_dvd_iff {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    Nat.cyclicElementOrderSum (p ^ a) ∣ Nat.cyclicElementOrderSum (p ^ b) ↔
      2 * a + 1 ∣ 2 * b + 1 := by
  have hp1 : (0 : ℕ) < p + 1 := Nat.succ_pos p
  rw [← Nat.mul_dvd_mul_iff_left hp1, hp.add_one_mul_cyclicElementOrderSum_pow a,
    hp.add_one_mul_cyclicElementOrderSum_pow b]
  exact nat_pow_odd_add_one_dvd_iff hp.two_le a b

/-- If $p$ is prime and $(2a + 1)$ is coprime to $(2b + 1)$, then
$\gcd(\psi(C_{p^a}), \psi(C_{p^b})) = 1$. -/
theorem Nat.Prime.coprime_cyclicElementOrderSum_pow {p a b : ℕ} (hp : p.Prime)
    (hcop : (2 * a + 1).Coprime (2 * b + 1)) :
    (Nat.cyclicElementOrderSum (p ^ a)).Coprime (Nat.cyclicElementOrderSum (p ^ b)) := by
  refine Nat.coprime_of_dvd fun q hq hqa hqb ↦ ?_
  have hqd_a : (q : ℤ) ∣ (-(p : ℤ)) ^ (2 * a + 1) - 1 := by
    rw [int_neg_pow_odd_sub_one, dvd_neg]
    have hmul : q ∣ (p + 1) * Nat.cyclicElementOrderSum (p ^ a) := dvd_mul_of_dvd_right hqa _
    rw [hp.add_one_mul_cyclicElementOrderSum_pow a] at hmul
    exact_mod_cast hmul
  have hqd_b : (q : ℤ) ∣ (-(p : ℤ)) ^ (2 * b + 1) - 1 := by
    rw [int_neg_pow_odd_sub_one, dvd_neg]
    have hmul : q ∣ (p + 1) * Nat.cyclicElementOrderSum (p ^ b) := dvd_mul_of_dvd_right hqb _
    rw [hp.add_one_mul_cyclicElementOrderSum_pow b] at hmul
    exact_mod_cast hmul
  have hmod_a : (-(p : ZMod q)) ^ (2 * a + 1) = 1 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hqd_a
    push_cast at h
    exact sub_eq_zero.mp h
  have hmod_b : (-(p : ZMod q)) ^ (2 * b + 1) = 1 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hqd_b
    push_cast at h
    exact sub_eq_zero.mp h
  have hord : orderOf (-(p : ZMod q)) = 1 := by
    have hd1 : orderOf (-(p : ZMod q)) ∣ 2 * a + 1 := orderOf_dvd_of_pow_eq_one hmod_a
    have hd2 : orderOf (-(p : ZMod q)) ∣ 2 * b + 1 := orderOf_dvd_of_pow_eq_one hmod_b
    exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  have hnegp : (-(p : ZMod q)) = 1 := orderOf_eq_one_iff.mp hord
  have hgeom_val : ∀ k : ℕ, (Nat.cyclicElementOrderSum (p ^ k) : ℤ) =
      ∑ i ∈ Finset.range (2 * k + 1), (- (p : ℤ)) ^ i := fun k ↦ by
    have hodd : Odd (2 * k + 1) := ⟨k, by omega⟩
    have hs := geom_sum_mul_neg (-(p : ℤ)) (2 * k + 1)
    rw [hodd.neg_pow] at hs
    have hmul_eq : ((p : ℤ) + 1) * Nat.cyclicElementOrderSum (p ^ k) =
        ((p : ℤ) + 1) * ∑ i ∈ Finset.range (2 * k + 1), (- (p : ℤ)) ^ i := by
      calc ((p : ℤ) + 1) * Nat.cyclicElementOrderSum (p ^ k)
          = (p : ℤ) ^ (2 * k + 1) + 1 := by
            exact_mod_cast hp.add_one_mul_cyclicElementOrderSum_pow k
        _ = ((p : ℤ) + 1) * ∑ i ∈ Finset.range (2 * k + 1), (- (p : ℤ)) ^ i := by linarith
    exact mul_left_cancel₀ (by positivity : ((p : ℤ) + 1) ≠ 0) hmul_eq
  have hq_div_2a : q ∣ 2 * a + 1 := by
    have hz : ((Nat.cyclicElementOrderSum (p ^ a) : ℕ) : ZMod q) = ((2 * a + 1 : ℕ) : ZMod q) := by
      have h := congrArg (Int.cast : ℤ → ZMod q) (hgeom_val a)
      push_cast at h
      simpa [hnegp] using h
    rw [(ZMod.natCast_eq_zero_iff _ q).mpr hqa] at hz
    exact (ZMod.natCast_eq_zero_iff _ q).mp hz.symm
  have hq_div_2b : q ∣ 2 * b + 1 := by
    have hz : ((Nat.cyclicElementOrderSum (p ^ b) : ℕ) : ZMod q) = ((2 * b + 1 : ℕ) : ZMod q) := by
      have h := congrArg (Int.cast : ℤ → ZMod q) (hgeom_val b)
      push_cast at h
      simpa [hnegp] using h
    rw [(ZMod.natCast_eq_zero_iff _ q).mpr hqb] at hz
    exact (ZMod.natCast_eq_zero_iff _ q).mp hz.symm
  exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hq_div_2a hq_div_2b)

/-- For every prime $p$, $\gcd(\psi(C_p), \psi(C_{p^2})) = 1$. -/
theorem Nat.Prime.coprime_cyclicElementOrderSum_one_two {p : ℕ} (hp : p.Prime) :
    (Nat.cyclicElementOrderSum p).Coprime (Nat.cyclicElementOrderSum (p ^ 2)) := by
  simpa using hp.coprime_cyclicElementOrderSum_pow (a := 1) (b := 2) (by decide)

/-- For every prime $p$, $\gcd(\psi(C_p), \psi(C_{p^3})) = 1$. -/
theorem Nat.Prime.coprime_cyclicElementOrderSum_one_three {p : ℕ} (hp : p.Prime) :
    (Nat.cyclicElementOrderSum p).Coprime (Nat.cyclicElementOrderSum (p ^ 3)) := by
  simpa using hp.coprime_cyclicElementOrderSum_pow (a := 1) (b := 3) (by decide)

/-- For every prime $p$, $\gcd(\psi(C_{p^2}), \psi(C_{p^3})) = 1$. -/
theorem Nat.Prime.coprime_cyclicElementOrderSum_two_three {p : ℕ} (hp : p.Prime) :
    (Nat.cyclicElementOrderSum (p ^ 2)).Coprime (Nat.cyclicElementOrderSum (p ^ 3)) := by
  simpa using hp.coprime_cyclicElementOrderSum_pow (a := 2) (b := 3) (by decide)

/-- Open cyclotomic divisibility conjecture: there do not exist primes $p, q$ such that
$\psi(C_p) \mid \psi(C_{q^2})$ and simultaneously $\psi(C_q) \mid \psi(C_{p^2})$, that is,
$p^2 - p + 1 \mid q^4 - q^3 + q^2 - q + 1$ and $q^2 - q + 1 \mid p^4 - p^3 + p^2 - p + 1$. Note
that the diagonal case $p = q$ is already excluded unconditionally by
`Nat.Prime.coprime_cyclicElementOrderSum_one_two`. -/
def Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture : Prop :=
  ∀ ⦃p q : ℕ⦄, p.Prime → q.Prime →
    ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
      Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2))

/-- Definitional formula for `Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture`. -/
lemma Nat.noMutualPrimeCyclicOrderSumOneTwoDvdConjecture_def :
    Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture =
      (∀ ⦃p q : ℕ⦄, p.Prime → q.Prime →
        ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2))) := by rfl

/-- Unfolding characterization of `Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture`. -/
theorem Nat.noMutualPrimeCyclicOrderSumOneTwoDvdConjecture_iff :
    Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture ↔
      ∀ ⦃p q : ℕ⦄, p.Prime → q.Prime →
        ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2)) := by rfl

end PrimePowerDivisibility

/-! ### 3. $\psi$-Divisible Groups and Classification Theorems -/

section PsiDivisible

/-- A group $G$ is *$\psi$-divisible* if $\psi(H) \mid \psi(G)$ for every subgroup $H \le G$.

Note: this predicate is intended for finite groups. By the junk-value convention
`Monoid.elementOrderSum G = 0` for infinite `G`, every infinite group satisfies
`Group.IsPsiDivisible G` vacuously (since `d ∣ 0` for all `d`). -/
def Group.IsPsiDivisible (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, Monoid.elementOrderSum H ∣ Monoid.elementOrderSum G

/-- Definitional formula for `Group.IsPsiDivisible`. -/
lemma Group.isPsiDivisible_def (G : Type*) [Group G] :
    Group.IsPsiDivisible G =
      (∀ H : Subgroup G, Monoid.elementOrderSum H ∣ Monoid.elementOrderSum G) := by rfl

/-- Unfolding characterization of `Group.IsPsiDivisible`. -/
theorem Group.isPsiDivisible_iff (G : Type*) [Group G] :
    Group.IsPsiDivisible G ↔
      ∀ H : Subgroup G, Monoid.elementOrderSum H ∣ Monoid.elementOrderSum G := by rfl

/-- `Group.IsPsiDivisible` is preserved under group isomorphisms. -/
theorem MulEquiv.isPsiDivisible_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsPsiDivisible G ↔ Group.IsPsiDivisible H := by
  refine ⟨fun hG K ↦ ?_, fun hH L ↦ ?_⟩
  · rw [Monoid.elementOrderSum_congr (e.symm.subgroupMap K), ← Monoid.elementOrderSum_congr e]
    exact hG (K.map e.symm.toMonoidHom)
  · rw [Monoid.elementOrderSum_congr (e.subgroupMap L), Monoid.elementOrderSum_congr e]
    exact hH (L.map e.toMonoidHom)

/-- Every finite cyclic group of squarefree order is $\psi$-divisible. -/
theorem Group.IsPsiDivisible.of_isCyclic_squarefree {G : Type*} [Group G]
    [IsCyclic G] (hsq : Squarefree (Nat.card G)) : Group.IsPsiDivisible G := by
  have _ : Finite G := Nat.finite_of_card_ne_zero hsq.ne_zero
  intro H
  obtain ⟨k, hk⟩ := Subgroup.card_subgroup_dvd_card H
  have hsq' : Squarefree (Nat.card H * k) := by rwa [← hk]
  have hcop : (Nat.card H).Coprime k :=
    Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul hsq')
  rw [IsCyclic.elementOrderSum_eq H, IsCyclic.elementOrderSum_eq G, hk,
    hcop.cyclicElementOrderSum_mul]
  exact dvd_mul_right _ _

private lemma cyclicElementOrderSum_prime_eq {p : ℕ} (hp : p.Prime) :
    Nat.cyclicElementOrderSum p = p ^ 2 - p + 1 := by
  have hmul := hp.add_one_mul_cyclicElementOrderSum_pow 1
  rw [pow_one] at hmul
  have hp1 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
  have hpoly : (p + 1) * (p ^ 2 - p + 1) = p ^ (2 * 1 + 1) + 1 := by
    zify [hp1]; ring
  exact mul_left_cancel₀ (by omega : p + 1 ≠ 0) (hmul.trans hpoly.symm)

private lemma one_lt_cyclicElementOrderSum_prime {p : ℕ} (hp : p.Prime) :
    1 < Nat.cyclicElementOrderSum p := by
  rw [cyclicElementOrderSum_prime_eq hp]
  have hp2 : 2 ≤ p := hp.two_le
  have hp_le : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
  zify [hp_le]
  nlinarith

private lemma not_isPsiDivisible_of_card_eq_prime_sq {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ 2) : ¬ Group.IsPsiDivisible G := by
  intro hpsi
  have : Fact p.Prime := ⟨hp⟩
  have hdvd_p1 : p ^ 1 ∣ Nat.card G := by
    rw [hcard, pow_one]
    exact dvd_pow_self p (by decide)
  obtain ⟨K, hK_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p hdvd_p1
  have hK_card' : Nat.card K = p := by simpa using hK_card
  have hK_cyc : IsCyclic K := isCyclic_of_prime_card hK_card'
  have hK_psi : Monoid.elementOrderSum K = Nat.cyclicElementOrderSum p := by
    rw [IsCyclic.elementOrderSum_eq K, hK_card']
  have hdvd := hpsi K
  rw [hK_psi] at hdvd
  by_cases hcyc : IsCyclic G
  · rw [IsCyclic.elementOrderSum_eq G, hcard] at hdvd
    have hcop := hp.coprime_cyclicElementOrderSum_one_two
    have hd_gcd : Nat.cyclicElementOrderSum p ∣ 1 :=
      hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd
    have hgt := one_lt_cyclicElementOrderSum_prime hp
    exact absurd (Nat.le_of_dvd zero_lt_one hd_gcd) (by omega)
  · have hord_ne : ∀ x : G, orderOf x ≠ p ^ 2 := fun x hx ↦
      hcyc (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x, hx.trans hcard.symm⟩)
    have hord_eq : ∀ x : G, x ≠ 1 → orderOf x = p := fun x hx ↦ by
      obtain ⟨j, hj_le, hj⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ orderOf_dvd_natCard x)
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj_cases with rfl | rfl | rfl
      · exact absurd (orderOf_eq_one_iff.mp (by simpa using hj)) hx
      · simpa using hj
      · exact absurd hj (hord_ne x)
    let _ := Fintype.ofFinite G
    have hpsi_G : Monoid.elementOrderSum G = 1 + (p ^ 2 - 1) * p := by
      classical
      rw [Monoid.elementOrderSum_eq_sum,
        ← Finset.add_sum_erase Finset.univ (fun x : G ↦ orderOf x) (Finset.mem_univ (1 : G)),
        orderOf_one]
      congr 1
      have hconst : ∑ x ∈ Finset.univ.erase (1 : G), orderOf x =
          ∑ _x ∈ Finset.univ.erase (1 : G), p :=
        Finset.sum_congr rfl fun x hx ↦ hord_eq x (Finset.mem_erase.mp hx).1
      rw [hconst, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
    have hpsi_p := cyclicElementOrderSum_prime_eq hp
    rw [hpsi_p, hpsi_G] at hdvd
    have hp_le : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
    have hp2_1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    have hident : 1 + (p ^ 2 - 1) * p + p = (p + 1) * (p ^ 2 - p + 1) := by
      zify [hp_le, hp2_1]; ring
    have hd_p : p ^ 2 - p + 1 ∣ p := by
      have hd_sum : p ^ 2 - p + 1 ∣ (p + 1) * (p ^ 2 - p + 1) := dvd_mul_left _ _
      rw [← hident] at hd_sum
      exact (Nat.dvd_add_right hdvd).mp hd_sum
    have hle : p ^ 2 - p + 1 ≤ p := Nat.le_of_dvd hp.pos hd_p
    have hp2 : 2 ≤ p := hp.two_le
    zify [hp_le] at hle
    nlinarith

private lemma not_isPsiDivisible_nonabelian_prime_mul {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hcard : Nat.card G = p * q)
    (hnc : ¬ IsCyclic G) : ¬ Group.IsPsiDivisible G := by
  classical
  intro hpsi
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hdvd_q1 : q ^ 1 ∣ Nat.card G := by
    rw [hcard, pow_one]
    exact dvd_mul_left q p
  obtain ⟨Q, hQ_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) q hdvd_q1
  have hQ_card' : Nat.card Q = q := by simpa using hQ_card
  have hQ_idx : Q.index = p := by
    have hmul := Q.card_mul_index
    rw [hQ_card', hcard, mul_comm p q] at hmul
    exact mul_left_cancel₀ hq.pos.ne' hmul
  have hQ_norm : Q.Normal := by
    have hpq_gt1 : 1 < p * q := by
      have hp2 := hp.two_le
      nlinarith
    have hmin : (Nat.card G).minFac = p := by
      rw [hcard]
      have hm_dvd : (p * q).minFac ∣ p * q := Nat.minFac_dvd (p * q)
      have hm_pr : (p * q).minFac.Prime := Nat.minFac_prime hpq_gt1.ne'
      rcases hm_pr.dvd_mul.mp hm_dvd with h1 | h2
      · exact (hp.dvd_iff_eq hm_pr.ne_one).mp h1 |>.symm
      · have hle := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
        have heq := (hq.dvd_iff_eq hm_pr.ne_one).mp h2
        omega
    exact Subgroup.normal_of_index_eq_minFac_card (hQ_idx.trans hmin.symm)
  have hno_pq : ∀ x : G, orderOf x ≠ p * q := fun x hx ↦
    hnc (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x, hx.trans hcard.symm⟩)
  have hord_mem : ∀ x : G, orderOf x = 1 ∨ orderOf x = p ∨ orderOf x = q := fun x ↦ by
    have hd := hcard ▸ orderOf_dvd_natCard x
    have hc : (p * q).divisors = {1, p, q, p * q} := by
      rw [Nat.divisors_mul, hp.divisors, hq.divisors]
      ext d; simp [Finset.mem_mul]; tauto
    have hmem : orderOf x ∈ (p * q).divisors :=
      Nat.mem_divisors.mpr ⟨hd, (mul_pos hp.pos hq.pos).ne'⟩
    rw [hc] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | hp' | hq' | hpq'
    · exact Or.inl h1
    · exact Or.inr (Or.inl hp')
    · exact Or.inr (Or.inr hq')
    · exact absurd hpq' (hno_pq x)
  have hsub_q : ∀ x : G, orderOf x = q → x ∈ Q := fun x hx ↦ by
    have hq_mem : QuotientGroup.mk' Q x = 1 := by
      have hord_q : orderOf (QuotientGroup.mk' Q x) ∣ q :=
        hx ▸ orderOf_map_dvd (QuotientGroup.mk' Q) x
      have hord_p : orderOf (QuotientGroup.mk' Q x) ∣ p := by
        have h := orderOf_dvd_natCard (QuotientGroup.mk' Q x)
        rwa [← Subgroup.index_eq_card, hQ_idx] at h
      have hcop : q.Coprime p := (Nat.coprime_primes hq hp).mpr hpq.ne'
      have h1 : orderOf (QuotientGroup.mk' Q x) = 1 :=
        Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord_q hord_p)
      exact orderOf_eq_one_iff.mp h1
    exact (QuotientGroup.eq_one_iff x).mp hq_mem
  have hq_sub : ∀ x : G, x ∈ Q → x ≠ 1 → orderOf x = q := fun x hx hx1 ↦ by
    have hd : orderOf x ∣ Nat.card Q := Q.orderOf_dvd_natCard hx
    rw [hQ_card'] at hd
    rcases (Nat.dvd_prime hq).mp hd with h1 | hq'
    · exact absurd (orderOf_eq_one_iff.mp h1) hx1
    · exact hq'
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite Q
  have hcount_q : (Finset.univ.filter fun x : G ↦ orderOf x = q) =
      ((Finset.univ : Finset Q).map ⟨Subtype.val, Subtype.val_injective⟩).erase 1 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hx ↦ ⟨fun h1 ↦ by simp [h1] at hx; exact hq.ne_one hx.symm, ⟨x, hsub_q x hx⟩, rfl⟩,
      fun ⟨hx1, ⟨y, hy⟩, hyx⟩ ↦ hq_sub x (hyx ▸ hy) hx1⟩
  have hcard_Q_map :
      ((Finset.univ : Finset Q).map ⟨Subtype.val, Subtype.val_injective⟩).card = q := by
    rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card, hQ_card']
  have hcard_1 : (Finset.univ.filter fun x : G ↦ orderOf x = 1).card = 1 := by
    have heq : (Finset.univ.filter fun x : G ↦ orderOf x = 1) = {1} := by
      ext x; simp [orderOf_eq_one_iff]
    rw [heq, Finset.card_singleton]
  have hcard_q_cnt : (Finset.univ.filter fun x : G ↦ orderOf x = q).card = q - 1 := by
    have h1_mem : (1 : G) ∈ (Finset.univ : Finset Q).map ⟨Subtype.val, Subtype.val_injective⟩ :=
      Finset.mem_map.mpr ⟨⟨1, Q.one_mem⟩, Finset.mem_univ _, rfl⟩
    rw [hcount_q, Finset.card_erase_of_mem h1_mem, hcard_Q_map]
  have hunion : (Finset.univ : Finset G) =
      (Finset.univ.filter fun x : G ↦ orderOf x = 1) ∪
        ((Finset.univ.filter fun x : G ↦ orderOf x = p) ∪
          (Finset.univ.filter fun x : G ↦ orderOf x = q)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact hord_mem x
  have hdisj1 : Disjoint (Finset.univ.filter fun x : G ↦ orderOf x = 1)
      ((Finset.univ.filter fun x : G ↦ orderOf x = p) ∪
        (Finset.univ.filter fun x : G ↦ orderOf x = q)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hx2
    rcases hx2 with ⟨_, hx2⟩ | ⟨_, hx2⟩ <;> [exact hp.ne_one (hx2.symm.trans hx1.2);
      exact hq.ne_one (hx2.symm.trans hx1.2)]
  have hdisj2 : Disjoint (Finset.univ.filter fun x : G ↦ orderOf x = p)
      (Finset.univ.filter fun x : G ↦ orderOf x = q) := by
    rw [Finset.disjoint_left]
    intro x hxp hxq
    rw [Finset.mem_filter] at hxp hxq
    exact hpq.ne (hxp.2.symm.trans hxq.2)
  have hpart : (Finset.univ.filter fun x : G ↦ orderOf x = 1).card +
      (Finset.univ.filter fun x : G ↦ orderOf x = p).card +
      (Finset.univ.filter fun x : G ↦ orderOf x = q).card = p * q := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard, Finset.card_union_of_disjoint hdisj1,
      Finset.card_union_of_disjoint hdisj2] at hc
    omega
  have hcard_p : (Finset.univ.filter fun x : G ↦ orderOf x = p).card = q * (p - 1) := by
    rw [hcard_1, hcard_q_cnt] at hpart
    have hq1 : 1 ≤ q := hq.one_le
    have hp1 : 1 ≤ p := hp.one_le
    zify [hq1, hp1] at hpart ⊢
    linarith
  have hpsi_q := cyclicElementOrderSum_prime_eq hq
  have hsum_G : Monoid.elementOrderSum G =
      Nat.cyclicElementOrderSum q + q * p * (p - 1) := by
    have hsum_1 : ∑ x ∈ Finset.univ.filter (fun x : G ↦ orderOf x = 1), orderOf x = 1 := by
      have heq : (Finset.univ.filter fun x : G ↦ orderOf x = 1) = {1} := by
        ext x; simp [orderOf_eq_one_iff]
      rw [heq, Finset.sum_singleton, orderOf_one]
    have hsum_q : ∑ x ∈ Finset.univ.filter (fun x : G ↦ orderOf x = q), orderOf x =
        (q - 1) * q := by
      rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const,
        smul_eq_mul, hcard_q_cnt]
    have hsum_p : ∑ x ∈ Finset.univ.filter (fun x : G ↦ orderOf x = p), orderOf x =
        q * p * (p - 1) := by
      rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const,
        smul_eq_mul, hcard_p]
      ring
    have hq_le : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
    have hq1 : 1 ≤ q := hq.one_le
    have hpsi_q' : 1 + (q - 1) * q = Nat.cyclicElementOrderSum q := by
      rw [hpsi_q]
      zify [hq_le, hq1]; ring
    rw [Monoid.elementOrderSum_eq_sum]
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, hsum_1, hsum_p, hsum_q]
    omega
  have hdvd := hpsi Q
  have hQ_cyc : IsCyclic Q := isCyclic_of_prime_card hQ_card'
  have hQ_sum : Monoid.elementOrderSum Q = Nat.cyclicElementOrderSum q := by
    rw [IsCyclic.elementOrderSum_eq Q, hQ_card']
  rw [hQ_sum, hsum_G, Nat.dvd_add_right dvd_rfl] at hdvd
  have hcop_q : (Nat.cyclicElementOrderSum q).Coprime q := by
    rw [hpsi_q]
    refine Nat.coprime_of_dvd fun r hr hr1 hrq ↦ ?_
    have hqr : q = r := (hq.dvd_iff_eq hr.ne_one).mp hrq
    subst hqr
    have h1 : q ∣ q ^ 2 - q := Nat.dvd_sub (dvd_pow_self q (by decide)) dvd_rfl
    have h2 : q ∣ 1 := (Nat.dvd_add_right h1).mp hr1
    exact hq.not_dvd_one h2
  have hdvd_p : Nat.cyclicElementOrderSum q ∣ p * (p - 1) := by
    rw [mul_assoc] at hdvd
    exact hcop_q.dvd_of_dvd_mul_left hdvd
  have hpos_p : 0 < p * (p - 1) := mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt)
  have hle : q ^ 2 - q + 1 ≤ p * (p - 1) := hpsi_q ▸ Nat.le_of_dvd hpos_p hdvd_p
  have hp1 : 1 ≤ p := hp.one_le
  have hq2 : 2 ≤ q := hq.two_le
  have hp_le : p ≤ q - 1 := by omega
  have hp_sub : p - 1 ≤ q - 2 := by omega
  have h1 : p * (p - 1) ≤ (q - 1) * (q - 2) := Nat.mul_le_mul hp_le hp_sub
  have hq_le : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
  zify [hq2, show 1 ≤ q by omega, hq_le, hp1] at h1 hle
  nlinarith

private lemma not_isPsiDivisible_zmod_pow_prod {p a₀ : ℕ} (hp : p.Prime) (ha₀ : 1 ≤ a₀)
    {C : Type*} [CommGroup C] [Finite C] (hC : IsPGroup p C)
    {a₁ : ℕ} (ha₁ : a₀ ≤ a₁) (π : C →* Multiplicative (ZMod (p ^ a₁)))
    (hπ : Function.Surjective π) :
    ¬ Group.IsPsiDivisible (Multiplicative (ZMod (p ^ a₀)) × C) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpa₀_pos : 0 < p ^ a₀ := pow_pos hp.pos a₀
  have hpa₁_pos : 0 < p ^ a₁ := pow_pos hp.pos a₁
  have : NeZero (p ^ a₀) := ⟨hpa₀_pos.ne'⟩
  have : NeZero (p ^ a₁) := ⟨hpa₁_pos.ne'⟩
  let A := Multiplicative (ZMod (p ^ a₀))
  let _ := Fintype.ofFinite C
  let A' : Subgroup A := (powMonoidHom (p ^ (a₀ - 1)) : A →* A).ker
  have hA_card : Nat.card A = p ^ a₀ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hA'_card : Nat.card A' = p ^ (a₀ - 1) := by
    rw [IsCyclic.card_powMonoidHom_ker, hA_card]
    exact Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega))
  have hmem_A' : ∀ u : A, u ∈ A' ↔ orderOf u ≤ p ^ (a₀ - 1) := fun u ↦ by
    simp only [A', MonoidHom.mem_ker, powMonoidHom_apply, ← orderOf_dvd_iff_pow_eq_one]
    refine ⟨fun hd ↦ Nat.le_of_dvd (pow_pos hp.pos _) hd, fun hle ↦ ?_⟩
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (hA_card ▸ orderOf_dvd_natCard u)
    have hj_le : j ≤ a₀ - 1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hj ▸ hle)
    rw [hj]
    exact Nat.pow_dvd_pow p hj_le
  have hnot_mem_A' : ∀ u : A, u ∉ A' → orderOf u = p ^ a₀ := fun u hu ↦ by
    obtain ⟨j, hj_le, hj⟩ := (Nat.dvd_prime_pow hp).mp (hA_card ▸ orderOf_dvd_natCard u)
    have hj_gt : ¬ j ≤ a₀ - 1 := fun hle ↦
      hu ((hmem_A' u).mpr (hj ▸ Nat.pow_le_pow_right hp.pos hle))
    have hjeq : j = a₀ := by omega
    exact hj.trans (hjeq ▸ rfl)
  let H : Subgroup (A × C) := A'.prod ⊤
  let eH : A' × C ≃* H :=
    (MulEquiv.prodCongr (MulEquiv.refl A') Subgroup.topEquiv.symm).trans
      (Subgroup.prodEquiv A' ⊤).symm
  have hpsi_H : Monoid.elementOrderSum H = ∑ c : C, ∑ u : A', orderOf ((u : A), c) := by
    rw [← Monoid.elementOrderSum_congr eH, Monoid.elementOrderSum_eq_sum,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Prod.orderOf_mk, Prod.orderOf_mk, Subgroup.orderOf_coe]
  have hpsi_G : Monoid.elementOrderSum (A × C) = ∑ c : C, ∑ u : A, orderOf (u, c) := by
    rw [Monoid.elementOrderSum_eq_sum, Fintype.sum_prod_type_right]
  let S₁ : C → ℕ := fun c ↦ ∑ u : A, orderOf (u, c)
  let S₂ : C → ℕ := fun c ↦ ∑ u : A', orderOf ((u : A), c)
  have hS₂_eq_sub : ∀ c : C, S₂ c = ∑ u ∈ (Finset.univ : Finset A).filter (· ∈ A'),
      orderOf (u, c) := fun c ↦ by
    dsimp [S₂]
    symm
    refine Finset.sum_bij (fun u hu ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u _ ↦ ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hcard_in : ((Finset.univ : Finset A).filter (· ∈ A')).card = p ^ (a₀ - 1) := by
    have hbij : ((Finset.univ : Finset A).filter (· ∈ A')).card = Fintype.card A' := by
      refine Finset.card_bij (fun u hu ↦ (⟨u, (Finset.mem_filter.mp hu).2⟩ : A'))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun u _ ↦ ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩, rfl⟩)
    rw [hbij, ← Nat.card_eq_fintype_card, hA'_card]
  have hcard_out : ((Finset.univ : Finset A).filter (· ∉ A')).card =
      (p - 1) * p ^ (a₀ - 1) := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset A))
      (p := (· ∈ A'))
    rw [hcard_in, Finset.card_univ, ← Nat.card_eq_fintype_card, hA_card] at hadd
    have hp_pow : p ^ a₀ = p * p ^ (a₀ - 1) := by
      conv_lhs => rw [show a₀ = (a₀ - 1) + 1 by omega, pow_succ']
    have hadd' : p ^ (a₀ - 1) + ((Finset.univ : Finset A).filter (· ∉ A')).card =
        p * p ^ (a₀ - 1) := hadd.trans hp_pow
    have hp1 : 1 ≤ p := hp.one_le
    zify [hp1] at hadd' ⊢
    linarith
  have hC_ord : ∀ c : C, ∃ k : ℕ, orderOf c = p ^ k := fun c ↦
    (IsPGroup.iff_orderOf.mp hC) c
  have hbig_eq : ∀ c : C, p ^ a₀ ≤ orderOf c → S₁ c = p * S₂ c ∧
      p ^ (2 * a₀ - 1) ≤ S₂ c := fun c hbig ↦ by
    obtain ⟨k, hk⟩ := hC_ord c
    have hk_ge : a₀ ≤ k := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hk ▸ hbig)
    have hdvd_c : p ^ a₀ ∣ orderOf c := hk ▸ Nat.pow_dvd_pow p hk_ge
    have hord_eq : ∀ u : A, orderOf (u, c) = orderOf c := fun u ↦ by
      rw [Prod.orderOf_mk]
      have hu_dvd_A : orderOf u ∣ Nat.card A := orderOf_dvd_natCard u
      have hu_dvd : orderOf u ∣ p ^ a₀ := by
        obtain ⟨t, ht⟩ := hu_dvd_A
        exact ⟨t, hA_card.symm.trans ht⟩
      exact Nat.lcm_eq_right (dvd_trans hu_dvd hdvd_c)
    have hS₁ : S₁ c = p ^ a₀ * orderOf c := by
      dsimp [S₁]
      rw [Finset.sum_congr rfl fun u _ ↦ hord_eq u, Finset.sum_const, smul_eq_mul,
        Finset.card_univ, ← Nat.card_eq_fintype_card, hA_card]
    have hS₂ : S₂ c = p ^ (a₀ - 1) * orderOf c := by
      dsimp [S₂]
      rw [Finset.sum_congr rfl fun u _ ↦ hord_eq u.val, Finset.sum_const, smul_eq_mul,
        Finset.card_univ, ← Nat.card_eq_fintype_card, hA'_card]
    refine ⟨?_, ?_⟩
    · rw [hS₁, hS₂, ← mul_assoc, ← pow_succ', show a₀ - 1 + 1 = a₀ by omega]
    · rw [hS₂]
      calc p ^ (2 * a₀ - 1) = p ^ (a₀ - 1) * p ^ a₀ := by
            rw [← pow_add, show a₀ - 1 + a₀ = 2 * a₀ - 1 by omega]
        _ ≤ p ^ (a₀ - 1) * orderOf c := Nat.mul_le_mul_left _ hbig
  have hsmall_ineq : ∀ c : C, orderOf c < p ^ a₀ →
      p * S₂ c < S₁ c ∧ S₁ c - p * S₂ c < p ^ (2 * a₀ - 1) * (p - 1) := fun c hsmall ↦ by
    obtain ⟨k, hk⟩ := hC_ord c
    have hk_lt : k < a₀ := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hk ▸ hsmall)
    have hsplit : S₁ c = S₂ c + ∑ u ∈ (Finset.univ : Finset A).filter (· ∉ A'),
        orderOf (u, c) := by
      dsimp [S₁]
      rw [hS₂_eq_sub c, Finset.sum_filter_add_sum_filter_not]
    have hout_sum : ∑ u ∈ (Finset.univ : Finset A).filter (· ∉ A'), orderOf (u, c) =
        p ^ (2 * a₀ - 1) * (p - 1) := by
      have hord_out : ∀ u ∈ (Finset.univ : Finset A).filter (· ∉ A'),
          orderOf (u, c) = p ^ a₀ := fun u hu ↦ by
        have hu_ord := hnot_mem_A' u (Finset.mem_filter.mp hu).2
        rw [Prod.orderOf_mk, hu_ord, hk]
        exact Nat.lcm_eq_left (Nat.pow_dvd_pow p (by omega))
      rw [Finset.sum_congr rfl hord_out, Finset.sum_const, smul_eq_mul, hcard_out]
      calc (p - 1) * p ^ (a₀ - 1) * p ^ a₀
          = (p ^ (a₀ - 1) * p ^ a₀) * (p - 1) := by ring
        _ = p ^ (2 * a₀ - 1) * (p - 1) := by
            rw [← pow_add, show a₀ - 1 + a₀ = 2 * a₀ - 1 by omega]
    have hS₂_pos : 0 < S₂ c := by
      dsimp [S₂]
      exact Finset.sum_pos (fun u _ ↦ orderOf_pos _) Finset.univ_nonempty
    have hS₂_ub : S₂ c ≤ p ^ (2 * a₀ - 2) := by
      have hterm_le : ∀ u : A', orderOf ((u : A), c) ≤ p ^ (a₀ - 1) := fun u ↦ by
        rw [Prod.orderOf_mk]
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (hA_card ▸ orderOf_dvd_natCard u.val)
        have hj_le : j ≤ a₀ - 1 :=
          (Nat.pow_le_pow_iff_right hp.one_lt).mp (hj ▸ (hmem_A' u.val).mp u.property)
        rw [hj, hk]
        exact Nat.le_of_dvd (pow_pos hp.pos _)
          (Nat.lcm_dvd (Nat.pow_dvd_pow p hj_le) (Nat.pow_dvd_pow p (by omega)))
      dsimp [S₂]
      calc ∑ u : A', orderOf ((u : A), c)
          ≤ ∑ _u : A', p ^ (a₀ - 1) := Finset.sum_le_sum fun u _ ↦ hterm_le u
        _ = p ^ (2 * a₀ - 2) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
            hA'_card, ← pow_add, show a₀ - 1 + (a₀ - 1) = 2 * a₀ - 2 by omega]
    have hpow_strict : p ^ (2 * a₀ - 2) < p ^ (2 * a₀ - 1) :=
      Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hS₂_lt : S₂ c < p ^ (2 * a₀ - 1) := lt_of_le_of_lt hS₂_ub hpow_strict
    have hp2 : 2 ≤ p := hp.two_le
    have hdiff_id : S₂ c + p ^ (2 * a₀ - 1) * (p - 1) > p * S₂ c ∧
        S₂ c + p ^ (2 * a₀ - 1) * (p - 1) - p * S₂ c < p ^ (2 * a₀ - 1) * (p - 1) := by
      have hp1 : 1 ≤ p := hp.one_le
      have hgt : p * S₂ c < S₂ c + p ^ (2 * a₀ - 1) * (p - 1) := by
        zify [hp1]
        nlinarith
      refine ⟨hgt, ?_⟩
      zify [hp1, hgt.le]
      nlinarith
    rw [hsplit, hout_sum]
    exact hdiff_id
  let B₁ := Multiplicative (ZMod (p ^ a₁))
  let B₁' : Subgroup B₁ := (powMonoidHom (p ^ (a₀ - 1)) : B₁ →* B₁).ker
  have hB₁_card : Nat.card B₁ = p ^ a₁ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hB₁'_card : Nat.card B₁' = p ^ (a₀ - 1) := by
    rw [IsCyclic.card_powMonoidHom_ker, hB₁_card]
    exact Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega))
  let K : Subgroup C := B₁'.comap π
  have hK_idx : K.index = p ^ (a₁ - (a₀ - 1)) := by
    have hidx_eq : K.index = B₁'.index := Subgroup.index_comap_of_surjective B₁' hπ
    have hmul := B₁'.card_mul_index
    rw [hB₁'_card, hB₁_card] at hmul
    have hpow_eq : p ^ (a₀ - 1) * p ^ (a₁ - (a₀ - 1)) = p ^ a₁ := by
      rw [← pow_add, show a₀ - 1 + (a₁ - (a₀ - 1)) = a₁ by omega]
    rw [hidx_eq]
    exact mul_left_cancel₀ (pow_pos hp.pos _).ne' (hmul.trans hpow_eq.symm)
  have hK_idx_ge : p ≤ K.index := by
    rw [hK_idx]
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (a₁ - (a₀ - 1)) := Nat.pow_le_pow_right hp.pos (by omega)
  let Nsmall : Finset C := Finset.univ.filter fun c ↦ orderOf c < p ^ a₀
  let Nbig : Finset C := Finset.univ.filter fun c ↦ p ^ a₀ ≤ orderOf c
  have hNsmall_sub : Nsmall ⊆ Finset.univ.filter (· ∈ K) := fun c hc ↦ by
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨k, hk⟩ := hC_ord c
    have hk_lt : k < a₀ := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hk ▸ hc.2)
    have hc_pow : c ^ (p ^ (a₀ - 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hk ▸ Nat.pow_dvd_pow p (by omega))
    simp only [K, B₁', Subgroup.mem_comap, MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow,
      hc_pow, map_one]
  have hK_card_filter : (Finset.univ.filter (· ∈ K)).card = Nat.card K := by
    have hbij : (Finset.univ.filter (· ∈ K)).card = Fintype.card K := by
      refine Finset.card_bij (fun c hc ↦ (⟨c, (Finset.mem_filter.mp hc).2⟩ : K))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun c _ ↦ ⟨c.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property⟩, rfl⟩)
    rw [hbij, Nat.card_eq_fintype_card]
  have hcard_C_mul : Nat.card K * K.index = Fintype.card C := by
    rw [K.card_mul_index, Nat.card_eq_fintype_card]
  have hNsmall_card_mul : p * Nsmall.card ≤ Fintype.card C := by
    calc p * Nsmall.card
        ≤ K.index * (Finset.univ.filter (· ∈ K)).card :=
          Nat.mul_le_mul hK_idx_ge (Finset.card_le_card hNsmall_sub)
      _ = Fintype.card C := by rw [hK_card_filter, mul_comm, hcard_C_mul]
  have hpart_N : Nsmall.card + Nbig.card = Fintype.card C := by
    dsimp [Nsmall, Nbig]
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset C))
      (p := fun c ↦ orderOf c < p ^ a₀)
    simpa [not_lt] using h
  have hNbig_ge : Nsmall.card * (p - 1) ≤ Nbig.card := by
    have hp1 : 1 ≤ p := hp.one_le
    zify [hp1] at hNsmall_card_mul hpart_N ⊢
    nlinarith
  have h1_mem_Nsmall : (1 : C) ∈ Nsmall := by
    simp [Nsmall, show 1 < p ^ a₀ from one_lt_pow₀ hp.one_lt (by omega)]
  have hNsmall_pos : 0 < Nsmall.card := Finset.card_pos.mpr ⟨1, h1_mem_Nsmall⟩
  have hNbig_pos : 0 < Nbig.card :=
    lt_of_lt_of_le (mul_pos hNsmall_pos (Nat.sub_pos_of_lt hp.one_lt)) hNbig_ge
  have hsum_G_split : Monoid.elementOrderSum (A × C) =
      ∑ c ∈ Nsmall, S₁ c + ∑ c ∈ Nbig, S₁ c := by
    rw [hpsi_G]
    dsimp [Nsmall, Nbig, S₁]
    have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset C))
      (p := fun c ↦ orderOf c < p ^ a₀) (f := S₁)
    simpa [not_lt] using h.symm
  have hsum_H_split : Monoid.elementOrderSum H =
      ∑ c ∈ Nsmall, S₂ c + ∑ c ∈ Nbig, S₂ c := by
    rw [hpsi_H]
    dsimp [Nsmall, Nbig, S₂]
    have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset C))
      (p := fun c ↦ orderOf c < p ^ a₀) (f := S₂)
    simpa [not_lt] using h.symm
  have hbig_sum_eq : ∑ c ∈ Nbig, S₁ c = p * ∑ c ∈ Nbig, S₂ c := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c hc ↦ (hbig_eq c (Finset.mem_filter.mp hc).2).1
  have hgt_sum : p * Monoid.elementOrderSum H < Monoid.elementOrderSum (A × C) := by
    rw [hsum_H_split, mul_add, hsum_G_split, ← hbig_sum_eq]
    refine Nat.add_lt_add_right ?_ _
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum (fun c hc ↦ (hsmall_ineq c (Finset.mem_filter.mp hc).2).1.le)
      ⟨1, h1_mem_Nsmall, (hsmall_ineq 1 (Finset.mem_filter.mp h1_mem_Nsmall).2).1⟩
  have hlt_sum : Monoid.elementOrderSum (A × C) < (p + 1) * Monoid.elementOrderSum H := by
    have hsmall_le : p * ∑ c ∈ Nsmall, S₂ c ≤ ∑ c ∈ Nsmall, S₁ c := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun c hc ↦ (hsmall_ineq c (Finset.mem_filter.mp hc).2).1.le
    have hadd_sub : ∑ c ∈ Nsmall, (S₁ c - p * S₂ c) + p * ∑ c ∈ Nsmall, S₂ c =
        ∑ c ∈ Nsmall, S₁ c := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c hc ↦
        Nat.sub_add_cancel (hsmall_ineq c (Finset.mem_filter.mp hc).2).1.le
    have hrem_lt : ∑ c ∈ Nsmall, (S₁ c - p * S₂ c) <
        Nsmall.card * (p ^ (2 * a₀ - 1) * (p - 1)) := by
      calc ∑ c ∈ Nsmall, (S₁ c - p * S₂ c)
          < ∑ _c ∈ Nsmall, (p ^ (2 * a₀ - 1) * (p - 1)) :=
            Finset.sum_lt_sum
              (fun c hc ↦ (hsmall_ineq c (Finset.mem_filter.mp hc).2).2.le)
              ⟨1, h1_mem_Nsmall, (hsmall_ineq 1 (Finset.mem_filter.mp h1_mem_Nsmall).2).2⟩
        _ = Nsmall.card * (p ^ (2 * a₀ - 1) * (p - 1)) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hH_ge_big : Nsmall.card * (p ^ (2 * a₀ - 1) * (p - 1)) ≤ Monoid.elementOrderSum H := by
      calc Nsmall.card * (p ^ (2 * a₀ - 1) * (p - 1))
          = (Nsmall.card * (p - 1)) * p ^ (2 * a₀ - 1) := by ring
        _ ≤ Nbig.card * p ^ (2 * a₀ - 1) := Nat.mul_le_mul_right _ hNbig_ge
        _ = ∑ _c ∈ Nbig, p ^ (2 * a₀ - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ c ∈ Nbig, S₂ c :=
            Finset.sum_le_sum fun c hc ↦ (hbig_eq c (Finset.mem_filter.mp hc).2).2
        _ ≤ Monoid.elementOrderSum H := by rw [hsum_H_split]; omega
    have hsmall_lt : ∑ c ∈ Nsmall, S₁ c < p * ∑ c ∈ Nsmall, S₂ c + Monoid.elementOrderSum H := by
      rw [← hadd_sub, add_comm _ (p * ∑ c ∈ Nsmall, S₂ c)]
      exact Nat.add_lt_add_left (lt_of_lt_of_le hrem_lt hH_ge_big) _
    calc Monoid.elementOrderSum (A × C)
        = ∑ c ∈ Nsmall, S₁ c + p * ∑ c ∈ Nbig, S₂ c := by rw [hsum_G_split, hbig_sum_eq]
      _ < (p * ∑ c ∈ Nsmall, S₂ c + Monoid.elementOrderSum H) + p * ∑ c ∈ Nbig, S₂ c :=
          Nat.add_lt_add_right hsmall_lt _
      _ = (p + 1) * Monoid.elementOrderSum H := by rw [hsum_H_split]; ring
  intro hpsi
  obtain ⟨q, hq⟩ := hpsi H
  have hpos_H : 0 < Monoid.elementOrderSum H := Monoid.elementOrderSum_pos H
  have hq' : Monoid.elementOrderSum (A × C) = q * Monoid.elementOrderSum H :=
    hq.trans (mul_comm _ _)
  rw [hq'] at hgt_sum hlt_sum
  have hq_gt : p < q := (Nat.mul_lt_mul_right hpos_H).mp hgt_sum
  have hq_lt : q < p + 1 := (Nat.mul_lt_mul_right hpos_H).mp hlt_sum
  omega

private lemma not_isPsiDivisible_abelian_pGroup_of_not_prime_card {P : Type*} [CommGroup P]
    [Finite P] {p : ℕ} (hp : p.Prime) (hP : IsPGroup p P) [Nontrivial P]
    (hnp : Nat.card P ≠ p) : ¬ Group.IsPsiDivisible P := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  by_cases hcyc : IsCyclic P
  · intro hpsi
    obtain ⟨n, hn⟩ := hP.exists_card_eq
    have hn_ge2 : 2 ≤ n := by
      rcases n with _ | _ | n'
      · exfalso
        have h1 : Nat.card P = 1 := by simpa using hn
        exact not_subsingleton P (Nat.card_eq_one_iff_unique.mp h1).1
      · exact absurd (by simpa using hn) hnp
      · omega
    have hdvd_sub : p ^ (n - 1) ∣ Nat.card P := by
      rw [hn]
      exact Nat.pow_dvd_pow p (by omega)
    obtain ⟨K, hK_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := P) p hdvd_sub
    have hdvd := hpsi K
    rw [IsCyclic.elementOrderSum_eq K, hK_card, IsCyclic.elementOrderSum_eq P, hn] at hdvd
    have hcop : (2 * (n - 1) + 1).Coprime (2 * n + 1) := by
      have heq : 2 * n + 1 = (2 * (n - 1) + 1) + 2 := by omega
      rw [heq, Nat.coprime_self_add_right]
      exact Nat.coprime_two_right.mpr ⟨n - 1, rfl⟩
    have hcop_psi := hp.coprime_cyclicElementOrderSum_pow hcop
    have hd_gcd := Nat.dvd_gcd (dvd_refl (Nat.cyclicElementOrderSum (p ^ (n - 1)))) hdvd
    rw [hcop_psi.gcd_eq_one] at hd_gcd
    have hge : Nat.cyclicElementOrderSum p ≤ Nat.cyclicElementOrderSum (p ^ (n - 1)) :=
      Nat.cyclicElementOrderSum_mono_dvd
        (by simpa using Nat.pow_dvd_pow p (by omega : 1 ≤ n - 1)) (pow_pos hp.pos _)
    have hgt := one_lt_cyclicElementOrderSum_prime hp
    exact absurd (Nat.le_of_dvd zero_lt_one hd_gcd) (by omega)
  · obtain ⟨ι, hι, m, hm_gt1, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite P
    have hm_pow : ∀ i : ι, ∃ a ≥ 1, m i = p ^ a := fun i ↦ by
      have hdvd_P : m i ∣ Nat.card P := by
        have hcard_e := Nat.card_congr e.toEquiv
        rw [Nat.card_pi] at hcard_e
        rw [hcard_e]
        have : NeZero (m i) := ⟨(zero_lt_one.trans (hm_gt1 i)).ne'⟩
        have hmi : Nat.card (Multiplicative (ZMod (m i))) = m i := by
          rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
        rw [← hmi]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      obtain ⟨n, hn⟩ := hP.exists_card_eq
      obtain ⟨a, _, ha_eq⟩ := (Nat.dvd_prime_pow hp).mp (hn ▸ hdvd_P)
      refine ⟨a, ?_, ha_eq⟩
      rcases eq_or_ne a 0 with rfl | ha0
      · have h1 := hm_gt1 i; rw [ha_eq, pow_zero] at h1; omega
      · omega
    have hcard_ι : 2 ≤ Fintype.card ι := by
      by_contra hlt
      have hle1 : Fintype.card ι ≤ 1 := by omega
      have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hle1
      have hpi_cyc : IsCyclic ((i : ι) → Multiplicative (ZMod (m i))) := by
        by_cases hempty : IsEmpty ι
        · infer_instance
        · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hempty
          let _ : Unique ι := ⟨⟨i₀⟩, fun j ↦ Subsingleton.elim j i₀⟩
          let heq_z : ((i : ι) → Multiplicative (ZMod (m i))) ≃* Multiplicative (ZMod (m i₀)) :=
            MulEquiv.piUnique _
          have : NeZero (m i₀) := ⟨(zero_lt_one.trans (hm_gt1 i₀)).ne'⟩
          exact isCyclic_of_surjective heq_z.symm.toMonoidHom heq_z.symm.surjective
      exact hcyc (isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective)
    have hcard_univ : 2 ≤ (Finset.univ : Finset ι).card := by rwa [Finset.card_univ]
    have hne_ι : (Finset.univ : Finset ι).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ m hne_ι
    obtain ⟨a₀, ha₀_ge1, hm_i₀⟩ := hm_pow i₀
    have hex_i₁ : ∃ i₁ : ι, i₁ ≠ i₀ := by
      have hcard_er : 0 < ((Finset.univ : Finset ι).erase i₀).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
        omega
      obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp hcard_er
      exact ⟨i₁, (Finset.mem_erase.mp hi₁).1⟩
    obtain ⟨i₁, hi₁_ne⟩ := hex_i₁
    obtain ⟨a₁, _, hm_i₁⟩ := hm_pow i₁
    have ha₁_ge : a₀ ≤ a₁ := by
      have hle_m := hi₀_min i₁ (Finset.mem_univ i₁)
      rw [hm_i₀, hm_i₁] at hle_m
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_m
    let C := (j : {k : ι // k ≠ i₀}) → Multiplicative (ZMod (m j.val))
    let e_split : ((i : ι) → Multiplicative (ZMod (m i))) ≃*
        Multiplicative (ZMod (m i₀)) × C :=
      { toFun := fun f ↦ (f i₀, fun j ↦ f j.val)
        invFun := fun x i ↦ if h : i = i₀ then h ▸ x.1 else x.2 ⟨i, h⟩
        left_inv := fun f ↦ by
          ext i
          by_cases h : i = i₀
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨x₁, x₂⟩ ↦ by
          ext
          · simp
          · rename_i j
            simp [j.property]
        map_mul' := fun _ _ ↦ rfl }
    let e_m₀ : Multiplicative (ZMod (m i₀)) ≃* Multiplicative (ZMod (p ^ a₀)) :=
      hm_i₀ ▸ MulEquiv.refl _
    let e_m₁ : Multiplicative (ZMod (m i₁)) ≃* Multiplicative (ZMod (p ^ a₁)) :=
      hm_i₁ ▸ MulEquiv.refl _
    let e_full : P ≃* Multiplicative (ZMod (p ^ a₀)) × C :=
      e.trans (e_split.trans (MulEquiv.prodCongr e_m₀ (MulEquiv.refl C)))
    have hC_pGroup : IsPGroup p C := by
      rw [IsPGroup.iff_orderOf]
      intro c
      have hdvd_C : orderOf c ∣ Nat.card P := by
        let fC : C →* P := e_full.symm.toMonoidHom.comp (MonoidHom.inr _ C)
        have hinj : Function.Injective fC :=
          e_full.symm.injective.comp fun _ _ h ↦ Prod.ext_iff.mp h |>.2
        rw [← orderOf_injective fC hinj c]
        exact orderOf_dvd_natCard _
      obtain ⟨n, hn⟩ := hP.exists_card_eq
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (hn ▸ hdvd_C)
      exact ⟨k, hk⟩
    have _ : ∀ i : ι, NeZero (m i) := fun i ↦ ⟨(zero_lt_one.trans (hm_gt1 i)).ne'⟩
    let j₁ : {k : ι // k ≠ i₀} := ⟨i₁, hi₁_ne⟩
    let π : C →* Multiplicative (ZMod (p ^ a₁)) :=
      e_m₁.toMonoidHom.comp (Pi.evalMonoidHom (fun j : {k : ι // k ≠ i₀} ↦
        Multiplicative (ZMod (m j.val))) j₁)
    have hπ : Function.Surjective π := fun y ↦ by
      classical
      refine ⟨Function.update 1 j₁ (e_m₁.symm y), ?_⟩
      rw [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, Function.update_self,
        MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
    rw [e_full.isPsiDivisible_iff]
    exact not_isPsiDivisible_zmod_pow_prod hp ha₀_ge1 hC_pGroup ha₁_ge π hπ

private lemma prime_coprime_div_ordProj_aux {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    p.Coprime (n / p ^ n.factorization p) :=
  hp.coprime_iff_not_dvd.mpr fun hdiv ↦ by
    have hpow : p ^ (n.factorization p + 1) ∣ n := by
      rw [pow_succ]
      conv_rhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd n p)]
      exact Nat.mul_dvd_mul_left _ hdiv
    have hle := (hp.pow_dvd_iff_le_factorization hn).mp hpow
    omega

/-- **Harrington--Jones--Lamarche (2014)**: A finite commutative group $G$ is $\psi$-divisible if
and only if $G$ is cyclic of squarefree order. -/
theorem Group.isPsiDivisible_iff_isCyclic_and_squarefree (G : Type*) [CommGroup G] [Finite G] :
    Group.IsPsiDivisible G ↔ IsCyclic G ∧ Squarefree (Nat.card G) := by
  classical
  refine ⟨fun hpsi ↦ ?_, fun ⟨_, hsq⟩ ↦ Group.IsPsiDivisible.of_isCyclic_squarefree hsq⟩
  have hsq : Squarefree (Nat.card G) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p G := default
    let Psub : Subgroup G := P.toSubgroup
    let _ : Unique (Sylow p G) := Sylow.unique_of_normal P inferInstance
    let K : Subgroup G :=
      { carrier := {g : G | p.Coprime (orderOf g)}
        mul_mem' := fun {a b} ha hb ↦ by
          have hd : orderOf (a * b) ∣ orderOf a * orderOf b :=
            (Commute.all a b).orderOf_mul_dvd_mul_orderOf
          exact (ha.mul_right hb).coprime_dvd_right hd
        one_mem' := by simp
        inv_mem' := fun {a} ha ↦ by simpa using ha }
    have hPK_cop : (Nat.card Psub).Coprime (Nat.card K) := by
      obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
      change (Nat.card P).Coprime (Nat.card K)
      rw [hk]
      refine (Nat.coprime_pow_left_iff ?_ _ _).mpr ?_
      · rcases eq_or_ne k 0 with rfl | hk0
        · exfalso
          have hge2 : 2 ≤ (Nat.card G).factorization p :=
            (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (by rwa [sq])
          have hc := P.card_eq_multiplicity
          rw [hk, pow_zero] at hc
          have hp_ge2 : 2 ≤ p ^ (Nat.card G).factorization p :=
            le_trans hp.two_le (Nat.le_self_pow (by omega) p)
          omega
        · exact Nat.pos_of_ne_zero hk0
      · refine hp.coprime_iff_not_dvd.mpr fun hpK ↦ ?_
        let _ := Fintype.ofFinite K
        obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := K) p
          (by rwa [← Nat.card_eq_fintype_card])
        have hcop_x : p.Coprime (orderOf (x : G)) := x.property
        rw [Subgroup.orderOf_coe, hx, Nat.coprime_self] at hcop_x
        exact hp.ne_one hcop_x
    have hPK_compl : Psub.IsComplement' K := by
      refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
      · exact Subgroup.disjoint_of_coprime_natCard hPK_cop
      · ext g
        simp only [Set.mem_univ, iff_true, Set.mem_mul]
        let a := (orderOf g).factorization p
        let m := orderOf g / p ^ a
        have hfac : p ^ a * m = orderOf g :=
          Nat.mul_div_cancel' (Nat.ordProj_dvd (orderOf g) p)
        have hm_cop : p.Coprime m := prime_coprime_div_ordProj_aux (orderOf_pos g).ne' hp
        have hcop_pm : (p ^ a).Coprime m := hm_cop.pow_left a
        have hbez := Int.gcd_eq_gcd_ab (p ^ a) m
        have hgcd1 : (Int.gcd (p ^ a) m : ℤ) = 1 := by exact_mod_cast hcop_pm.gcd_eq_one
        rw [hgcd1] at hbez
        let g₁ : G := (g ^ m) ^ Int.gcdB (p ^ a) m
        let g₂ : G := (g ^ (p ^ a)) ^ Int.gcdA (p ^ a) m
        have hg₁_pow : g₁ ^ (p ^ a) = 1 := by
          dsimp [g₁]
          rw [← zpow_natCast, ← zpow_mul, mul_comm _ ((p ^ a : ℕ) : ℤ), zpow_mul, zpow_natCast,
            ← pow_mul, mul_comm m (p ^ a), hfac, pow_orderOf_eq_one, one_zpow]
        have hg₁_P : g₁ ∈ Psub := by
          have hg₁_pgrp : IsPGroup p (Subgroup.zpowers g₁) := by
            intro ⟨z, hz⟩
            obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
            refine ⟨a, ?_⟩
            ext
            simp only [Subgroup.coe_pow, Subgroup.coe_one]
            rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, hg₁_pow,
              one_zpow]
          obtain ⟨P', hP'⟩ := hg₁_pgrp.exists_le_sylow
          have hPP' : P' = P := Subsingleton.elim P' P
          exact (hPP' ▸ hP') (Subgroup.mem_zpowers g₁)
        have hg₂_pow : g₂ ^ m = 1 := by
          dsimp [g₂]
          rw [← zpow_natCast, ← zpow_mul, mul_comm _ (m : ℤ), zpow_mul, zpow_natCast,
            ← pow_mul, hfac, pow_orderOf_eq_one, one_zpow]
        have hg₂_K : g₂ ∈ K :=
          hm_cop.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hg₂_pow)
        refine ⟨g₁, hg₁_P, g₂, hg₂_K, ?_⟩
        dsimp [g₁, g₂]
        rw [← zpow_natCast g m, ← zpow_natCast g (p ^ a), ← zpow_mul, ← zpow_mul, ← zpow_add]
        have hexp : (m : ℤ) * Int.gcdB (p ^ a) m + ((p ^ a : ℕ) : ℤ) * Int.gcdA (p ^ a) m = 1 := by
          push_cast at hbez ⊢
          linarith
        rw [hexp, zpow_one]
    let eG : Psub × K ≃* G := Subgroup.mulEquivProdOfNormalIsComplement hPK_compl
    have hP_psi : Group.IsPsiDivisible Psub := by
      intro Q
      let H : Subgroup (Psub × K) := Q.prod ⊤
      let eH : Q × K ≃* H :=
        (MulEquiv.prodCongr (MulEquiv.refl Q) (Subgroup.topEquiv (G := K)).symm).trans
          (Subgroup.prodEquiv Q (⊤ : Subgroup K)).symm
      have hQK_cop : (Nat.card Q).Coprime (Nat.card K) :=
        hPK_cop.coprime_dvd_left (Subgroup.card_subgroup_dvd_card Q)
      have hdvd_prod : Monoid.elementOrderSum H ∣ Monoid.elementOrderSum (Psub × K) :=
        (eG.symm.isPsiDivisible_iff.mp hpsi) H
      rw [← Monoid.elementOrderSum_congr eH, Monoid.elementOrderSum_prod_of_coprime hQK_cop,
        Monoid.elementOrderSum_prod_of_coprime hPK_cop] at hdvd_prod
      exact (Nat.mul_dvd_mul_iff_right (Monoid.elementOrderSum_pos K)).mp hdvd_prod
    have hP_ge2 : p ^ 2 ∣ Nat.card Psub := by
      change p ^ 2 ∣ Nat.card P
      rw [P.card_eq_multiplicity]
      have hge2 : 2 ≤ (Nat.card G).factorization p :=
        (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (by rwa [sq])
      exact Nat.pow_dvd_pow p hge2
    have hP_gt_p : p < Nat.card Psub := by
      have hle : p ^ 2 ≤ Nat.card Psub := Nat.le_of_dvd Nat.card_pos hP_ge2
      have hp2 : p < p ^ 2 := by
        have := hp.one_lt
        nlinarith
      omega
    have _ : Nontrivial Psub := Finite.one_lt_card_iff_nontrivial.mp (lt_trans hp.one_lt hP_gt_p)
    exact not_isPsiDivisible_abelian_pGroup_of_not_prime_card hp P.isPGroup hP_gt_p.ne' hP_psi
  let _ : IsZGroup G := IsZGroup.of_squarefree hsq
  exact ⟨inferInstance, hsq⟩

/-- All subgroups of a finite group $G$ are $\psi$-divisible if and only if $G$ is cyclic of
squarefree order (Lazorec 2021). -/
theorem Group.forall_subgroup_isPsiDivisible_iff (G : Type*) [Group G] [Finite G] :
    (∀ H : Subgroup G, Group.IsPsiDivisible H) ↔ IsCyclic G ∧ Squarefree (Nat.card G) := by
  refine ⟨fun hall ↦ ?_, fun ⟨_, hsq⟩ H ↦ ?_⟩
  · have hsq : Squarefree (Nat.card G) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdvd
      have : Fact p.Prime := ⟨hp⟩
      have hdvd' : p ^ 2 ∣ Nat.card G := by rwa [sq]
      obtain ⟨H, hH_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p hdvd'
      exact not_isPsiDivisible_of_card_eq_prime_sq hp hH_card (hall H)
    let _ : IsZGroup G := IsZGroup.of_squarefree hsq
    have hcyc : IsCyclic G := by
      by_contra hnc
      have hcomm_not_le_Z : ¬ (commutator G ≤ Subgroup.center G) := by
        intro hle
        have _ : Group.IsNilpotent G := by
          refine ⟨2, ?_⟩
          rw [eq_top_iff]
          intro x _
          rw [Subgroup.mem_upperCentralSeries_succ_iff]
          intro y
          rw [Subgroup.upperCentralSeries_one]
          exact hle (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
        exact hnc inferInstance
      have hC_cyc : IsCyclic (commutator G) := IsZGroup.isCyclic_commutator G
      obtain ⟨c, hc_mem, hc_nmem⟩ : ∃ c ∈ commutator G, c ∉ Subgroup.center G := by
        by_contra! hall_Z
        exact hcomm_not_le_Z hall_Z
      have hc_ord_gt1 : 1 < orderOf c := by
        by_contra hle
        have h1 : orderOf c = 1 := le_antisymm (by omega) (orderOf_pos c)
        exact hc_nmem ((orderOf_eq_one_iff.mp h1) ▸ (Subgroup.center G).one_mem)
      obtain ⟨q, hq, hq_dvd_c, hpow_nmem⟩ :
          ∃ q, q.Prime ∧ q ∣ orderOf c ∧ c ^ (orderOf c / q) ∉ Subgroup.center G := by
        by_contra! hall_pow
        have hcop_fold :
            ∀ d : ℕ, d ∣ orderOf c → Squarefree d → c ^ (orderOf c / d) ∈ Subgroup.center G := by
          intro d
          induction d using Nat.strongRecOn with
          | ind d ih =>
            intro hd_dvd hd_sq
            have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (orderOf_pos c)
            rcases eq_or_ne d 1 with rfl | hd_ne1
            · simp
            · let r := d.minFac
              have hr : r.Prime := Nat.minFac_prime hd_ne1
              have hr_dvd_d : r ∣ d := Nat.minFac_dvd d
              let d' := d / r
              have hd_eq : r * d' = d := Nat.mul_div_cancel' hr_dvd_d
              have hd'_pos : 0 < d' := Nat.pos_of_ne_zero fun h0 ↦ by
                rw [h0, mul_zero] at hd_eq; omega
              have hsq_mul : Squarefree (r * d') := by rwa [hd_eq]
              have hcop_rd : r.Coprime d' :=
                Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul hsq_mul)
              have hd'_lt : d' < d := Nat.div_lt_self hd_pos hr.one_lt
              have hd'_dvd : d' ∣ orderOf c :=
                dvd_trans ⟨r, hd_eq.symm.trans (mul_comm _ _)⟩ hd_dvd
              have hd'_sq : Squarefree d' :=
                hd_sq.squarefree_of_dvd ⟨r, hd_eq.symm.trans (mul_comm _ _)⟩
              have hz_r : c ^ (orderOf c / r) ∈ Subgroup.center G :=
                hall_pow r hr (dvd_trans hr_dvd_d hd_dvd)
              have hz_d' : c ^ (orderOf c / d') ∈ Subgroup.center G :=
                ih d' hd'_lt hd'_dvd hd'_sq
              have h1_pow : c ^ (orderOf c / r) = (c ^ (orderOf c / d)) ^ d' := by
                rw [← pow_mul]
                congr 1
                obtain ⟨k, hk⟩ := hd_dvd
                rw [hk, ← hd_eq, mul_assoc, Nat.mul_div_cancel_left _ hr.pos]
                have hdk : r * (d' * k) / (r * d') = k := by
                  rw [← mul_assoc]
                  exact Nat.mul_div_cancel_left k (mul_pos hr.pos hd'_pos)
                rw [hdk]
                ring
              have h2_pow : c ^ (orderOf c / d') = (c ^ (orderOf c / d)) ^ r := by
                rw [← pow_mul]
                congr 1
                obtain ⟨k, hk⟩ := hd_dvd
                rw [hk, ← hd_eq]
                have h1' : r * d' * k / d' = r * k := by
                  rw [mul_comm r d', mul_assoc]
                  exact Nat.mul_div_cancel_left _ hd'_pos
                have h2' : r * d' * k / (r * d') = k :=
                  Nat.mul_div_cancel_left k (mul_pos hr.pos hd'_pos)
                rw [h1', h2', mul_comm]
              let y : G := c ^ (orderOf c / d)
              have hy_d' : y ^ (d' : ℤ) ∈ Subgroup.center G := by simpa [y, ← h1_pow] using hz_r
              have hy_r : y ^ (r : ℤ) ∈ Subgroup.center G := by simpa [y, ← h2_pow] using hz_d'
              have hbez := Int.gcd_eq_gcd_ab r d'
              have hgcd1 : (Int.gcd r d' : ℤ) = 1 := by exact_mod_cast hcop_rd.gcd_eq_one
              rw [hgcd1] at hbez
              have hy1 : y = (y ^ (r : ℤ)) ^ Int.gcdA r d' * (y ^ (d' : ℤ)) ^ Int.gcdB r d' := by
                rw [← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez, zpow_one]
              rw [show c ^ (orderOf c / d) = y from rfl, hy1]
              exact mul_mem (zpow_mem hy_r _) (zpow_mem hy_d' _)
        have hord_sq : Squarefree (orderOf c) := hsq.squarefree_of_dvd (orderOf_dvd_natCard c)
        have hc_in := hcop_fold (orderOf c) dvd_rfl hord_sq
        rw [Nat.div_self (orderOf_pos c), pow_one] at hc_in
        exact hc_nmem hc_in
      let y : G := c ^ (orderOf c / q)
      have hy_ord : orderOf y = q := by
        rw [orderOf_pow' c (Nat.div_pos (Nat.le_of_dvd (orderOf_pos c) hq_dvd_c) hq.pos).ne']
        have hdiv : Nat.gcd (orderOf c) (orderOf c / q) = orderOf c / q :=
          Nat.gcd_eq_right (Nat.div_dvd_of_dvd hq_dvd_c)
        rw [hdiv]
        exact Nat.div_div_self hq_dvd_c (orderOf_pos c).ne'
      have hy_comm : y ∈ commutator G := pow_mem hc_mem _
      let Q₀ : Subgroup (commutator G) := Subgroup.zpowers ⟨y, hy_comm⟩
      have hQ₀_card : Nat.card Q₀ = q := by
        rw [Nat.card_zpowers, Subgroup.orderOf_mk, hy_ord]
      let Q : Subgroup G := Subgroup.zpowers y
      have hQ_eq_map : Q = Q₀.map (commutator G).subtype := by
        simp [Q, Q₀]
      have hQ_card : Nat.card Q = q := by rw [Nat.card_zpowers, hy_ord]
      have hQ_cyc : IsCyclic Q := inferInstanceAs (IsCyclic (Subgroup.zpowers y))
      have hQ₀_char : Q₀.Characteristic := by
        rw [Subgroup.characteristic_iff_map_eq]
        intro ϕ
        refine IsCyclic.subgroup_eq_iff_card_eq.mpr ?_
        exact (Nat.card_congr (ϕ.subgroupMap Q₀).toEquiv).symm
      have hQ_norm : Q.Normal := by
        rw [hQ_eq_map]
        infer_instance
      let φ : G →* MulAut Q := MulAut.conjNormal
      have hker_cent : φ.ker = Subgroup.centralizer (Q : Set G) := by
        ext g
        simp only [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
        refine ⟨fun hg x hx ↦ ?_, fun hg ↦ ?_⟩
        · have hx' : (⟨x, hx⟩ : Q) = φ g ⟨x, hx⟩ := by rw [hg]; rfl
          have hx'' : x = g * x * g⁻¹ := by
            simpa [φ, MulAut.conjNormal_apply] using congrArg Subtype.val hx'
          calc x * g = (g * x * g⁻¹) * g := by rw [← hx'']
            _ = g * x := by group
        · ext ⟨x, hx⟩
          simp only [φ, MulAut.conjNormal_apply, MulAut.one_apply]
          have hgx := hg x hx
          calc g * x * g⁻¹ = (x * g) * g⁻¹ := by rw [hgx]
            _ = x := by group
      have hker_ne_top : φ.ker ≠ ⊤ := by
        intro htop
        apply hpow_nmem
        rw [Subgroup.mem_center_iff]
        intro g
        have hg : g ∈ Subgroup.centralizer (Q : Set G) :=
          hker_cent ▸ htop ▸ Subgroup.mem_top g
        exact (Subgroup.mem_centralizer_iff.mp hg y (Subgroup.mem_zpowers y)).symm
      have hidx_gt1 : 1 < φ.ker.index := by
        by_contra hle
        have h1 : φ.ker.index = 1 := le_antisymm (by omega)
          (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
        exact hker_ne_top (Subgroup.index_eq_one.mp h1)
      have hidx_dvd_aut : φ.ker.index ∣ q - 1 := by
        have hcard_range : Nat.card φ.range = φ.ker.index := by
          rw [Subgroup.index_eq_card]
          exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).symm.toEquiv
        have hdvd_aut : Nat.card φ.range ∣ Nat.card (MulAut Q) :=
          Subgroup.card_subgroup_dvd_card φ.range
        rw [IsCyclic.card_mulAut Q, hQ_card, Nat.totient_prime hq, hcard_range] at hdvd_aut
        exact hdvd_aut
      let p := φ.ker.index.minFac
      have hp : p.Prime := Nat.minFac_prime hidx_gt1.ne'
      have hp_dvd_idx : p ∣ φ.ker.index := Nat.minFac_dvd _
      have hp_dvd_qm1 : p ∣ q - 1 := dvd_trans hp_dvd_idx hidx_dvd_aut
      have hp_lt_q : p < q := by
        have hq2 : 2 ≤ q := hq.two_le
        have hle := Nat.le_of_dvd (by omega : 0 < q - 1) hp_dvd_qm1
        omega
      have : Fact p.Prime := ⟨hp⟩
      let _ := Fintype.ofFinite (G ⧸ φ.ker)
      obtain ⟨ubar, hubar_ord⟩ :=
        exists_prime_orderOf_dvd_card p (G := G ⧸ φ.ker)
          (by simpa [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] using hp_dvd_idx)
      obtain ⟨u₀, rfl⟩ := QuotientGroup.mk'_surjective φ.ker ubar
      have hp_dvd_u₀ : p ∣ orderOf u₀ :=
        hubar_ord ▸ orderOf_map_dvd (QuotientGroup.mk' φ.ker) u₀
      let x : G := u₀ ^ (orderOf u₀ / p)
      have hx_ord : orderOf x = p := by
        rw [orderOf_pow' u₀ (Nat.div_pos (Nat.le_of_dvd (orderOf_pos u₀) hp_dvd_u₀) hp.pos).ne',
          Nat.gcd_eq_right (Nat.div_dvd_of_dvd hp_dvd_u₀)]
        exact Nat.div_div_self hp_dvd_u₀ (orderOf_pos u₀).ne'
      have hx_not_ker : x ∉ φ.ker := by
        intro hx_in
        have hmk_one : (QuotientGroup.mk' φ.ker x) = 1 :=
          (QuotientGroup.eq_one_iff x).mpr hx_in
        have hpow_bar : (QuotientGroup.mk' φ.ker u₀) ^ (orderOf u₀ / p) = 1 := by
          simpa [x, map_pow] using hmk_one
        have hdvd_div : p ∣ orderOf u₀ / p := by
          have hd_ord := orderOf_dvd_of_pow_eq_one hpow_bar
          rwa [hubar_ord] at hd_ord
        have hp2_dvd : p * p ∣ orderOf u₀ := by
          obtain ⟨k, hk⟩ := hdvd_div
          have hm := Nat.div_mul_cancel hp_dvd_u₀
          refine ⟨k, ?_⟩
          calc orderOf u₀ = (orderOf u₀ / p) * p := hm.symm
            _ = (p * k) * p := by rw [hk]
            _ = p * p * k := by ring
        exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp
          (dvd_trans hp2_dvd (orderOf_dvd_natCard u₀))
      let P : Subgroup G := Subgroup.zpowers x
      have hP_card : Nat.card P = p := by rw [Nat.card_zpowers, hx_ord]
      have hQP_disj : Disjoint Q P := by
        rw [Subgroup.disjoint_def]
        intro z hzQ hzP
        have hd1 : orderOf z ∣ q := hQ_card ▸ Q.orderOf_dvd_natCard hzQ
        have hd2 : orderOf z ∣ p := hP_card ▸ P.orderOf_dvd_natCard hzP
        have hcop_qp : q.Coprime p := (Nat.coprime_primes hq hp).mpr hp_lt_q.ne'
        exact orderOf_eq_one_iff.mp
          (Nat.eq_one_of_dvd_one (hcop_qp.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
      let H : Subgroup G := Q ⊔ P
      have hH_card : Nat.card H = p * q := by
        have hrel_mul : Nat.card (Q.subgroupOf H) * Q.relIndex H = Nat.card H :=
          Subgroup.card_mul_index (Q.subgroupOf H)
        have hQ_sub_card : Nat.card (Q.subgroupOf H) = Nat.card Q :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : Q ≤ H)).toEquiv
        have hrel_sup : Q.relIndex (P ⊔ Q) = Q.relIndex P := Subgroup.relIndex_sup_right P Q
        have hrel_P : Q.relIndex P = Nat.card P := by
          rw [← Subgroup.inf_relIndex_right, hQP_disj.eq_bot]
          have hbot : ((⊥ : Subgroup G).subgroupOf P) = ⊥ := by ext; simp
          rw [Subgroup.relIndex, hbot, Subgroup.index_bot]
        rw [← hrel_mul, hQ_sub_card, show H = P ⊔ Q from sup_comm Q P, hrel_sup, hrel_P,
          hQ_card, hP_card, mul_comm]
      have hH_nc : ¬ IsCyclic H := by
        intro hH_cyc
        let _ : CommGroup H := hH_cyc.commGroup
        apply hx_not_ker
        rw [hker_cent, Subgroup.mem_centralizer_iff]
        intro z hzQ
        have hzH : z ∈ H := Subgroup.mem_sup_left hzQ
        have hxH : x ∈ H := Subgroup.mem_sup_right (Subgroup.mem_zpowers x)
        have hcomm_H : (⟨z, hzH⟩ : H) * ⟨x, hxH⟩ = ⟨x, hxH⟩ * ⟨z, hzH⟩ := mul_comm _ _
        exact congrArg Subtype.val hcomm_H
      exact not_isPsiDivisible_nonabelian_prime_mul hp hq hp_lt_q hH_card hH_nc (hall H)
    exact ⟨hcyc, hsq⟩
  · have _ : IsCyclic H := Subgroup.isCyclic H
    have hH_sq : Squarefree (Nat.card H) :=
      hsq.squarefree_of_dvd (Subgroup.card_subgroup_dvd_card H)
    exact Group.IsPsiDivisible.of_isCyclic_squarefree hH_sq

end PsiDivisible

