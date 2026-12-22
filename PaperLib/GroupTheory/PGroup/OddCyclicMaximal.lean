module

public import PaperLib.GroupTheory.PGroup.CyclicMaximal

import Mathlib.GroupTheory.IndexNormal
import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import PaperLib.GroupTheory.Order.MinMax
import PaperLib.GroupTheory.PGroup.Frattini

/-!
# Classification of Finite Odd $p$-Groups with a Cyclic Maximal Subgroup

Hall's classification of finite non-cyclic odd $p$-groups admitting a cyclic subgroup of index $p$,
together with the unified all-prime classification combining the odd-$p$ case with Suzuki's
$2$-group classification (`PaperLib.GroupTheory.PGroup.CyclicMaximal`), formalized on PaperLib's
canonical group carriers `Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))` and
`ModularMaximalCyclicGroup p (n - 3)`.

## Main declarations

* `IsPGroup.two_le_of_card_prime_pow_not_isCyclic`: non-cyclic $p$-groups ($p$ prime) have order
  $p^n$ with $n \ge 2$.
* `IsPGroup.exists_isCyclic_index_eq_prime_of_exponent_eq`: exponent $p^{n-1}$ in a non-cyclic
  group of order $p^n$ implies existence of a cyclic subgroup of index $p$.
* `ZMod.pow_prime_eq_one_self_iff`, `ZMod.pow_prime_eq_one_odd_pow_iff`: solutions to $u^p = 1$
  in $\mathbb{Z}/p\mathbb{Z}$ and $\mathbb{Z}/p^m\mathbb{Z}$ for odd prime $p$ and $m \ge 2$.
* `IsPGroup.nonempty_mulEquiv_prod_prime_pow`,
  `IsPGroup.nonempty_mulEquiv_modular_odd_prime_pow`: recognition isomorphisms for the abelian
  direct-product and odd-$p$ modular conjugation actions.
* `IsPGroup.nonempty_mulEquiv_of_card_odd_prime_pow_of_index_eq`: Hall's classification for odd
  primes.
* `IsPGroup.exists_isCyclic_index_eq_prime_prod_pow`,
  `IsPGroup.exists_isCyclic_index_eq_prime_modular`,
  `IsPGroup.card_odd_prime_pow_not_isCyclic_exists_index_iff`: converse existence lemmas and
  complete equivalence for odd primes.
* `IsPGroup.nonempty_mulEquiv_of_card_prime_pow_of_index_eq`: unified all-prime classification of
  finite non-cyclic $p$-groups admitting a cyclic subgroup of index $p$.
* `IsPGroup.witness_prod_three_two`, `IsPGroup.witness_modular_three_zero`,
  `IsPGroup.not_exists_isCyclic_index_eq_three_elemAbelian27`: concrete `[Nontrivial]` witnesses at
  $p = 3$ and a negative separation witness in $C_3^3$.

## References

* Jiangtao Shi, Wenjing Liu, *A note on Frobenius quotient for prime-power divisor of the
  exponent of finite groups*, arXiv:2502.06400 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. $p$-th Roots of Unity Modulo Odd Prime Powers -/

namespace ZMod

/-- In $\mathbb{Z}/p\mathbb{Z}$ for prime $p$, $u^p = 1$ if and only if $u = 1$. -/
theorem pow_prime_eq_one_self_iff {p : ℕ} (hp : p.Prime) (u : ZMod p) :
    u ^ p = 1 ↔ u = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [ZMod.pow_card]

private lemma one_add_pow_of_sq_eq_zero {R : Type*} [CommRing R] {x : R} (hx : x ^ 2 = 0)
    (j : ℕ) : (1 + x) ^ j = 1 + (j : R) * x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one]
    calc (1 + (j : R) * x) * (1 + x)
        = 1 + ((j : R) + 1) * x + (j : R) * x ^ 2 := by ring
      _ = 1 + ((j : R) + 1) * x := by rw [hx, mul_zero, add_zero]

/-- For an odd prime $p$ and $m \ge 2$, an element $u \in \mathbb{Z}/p^m\mathbb{Z}$ satisfies
$u^p = 1$ if and only if there exists $c < p$ with $u = 1 + c p^{m-1}$. -/
theorem pow_prime_eq_one_odd_pow_iff {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 2 ≤ m)
    (u : ZMod (p ^ m)) :
    u ^ p = 1 ↔ ∃ c < p, u = 1 + (c : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ (m - 1) := by
  have hpm_zero : (p : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ (m - 1) = 0 := by
    rw [← pow_succ', show m - 1 + 1 = m by omega]
    exact_mod_cast ZMod.natCast_self (p ^ m)
  have hsq_zero : ((p : ZMod (p ^ m)) ^ (m - 1)) ^ 2 = 0 := by
    rw [← pow_mul]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr
      (Nat.pow_dvd_pow p (by omega : m ≤ (m - 1) * 2))
  constructor
  · intro hu
    obtain ⟨c₀, hc₀⟩ := Group.zmod_pow_prime_eq_one_odd hp hp2 hm hu
    refine ⟨c₀ % p, Nat.mod_lt c₀ hp.pos, ?_⟩
    rw [hc₀]
    conv_lhs => rw [← Nat.div_add_mod c₀ p]
    push_cast
    calc 1 + ((p : ZMod (p ^ m)) * (c₀ / p : ZMod (p ^ m)) + (c₀ % p : ZMod (p ^ m))) *
          (p : ZMod (p ^ m)) ^ (m - 1)
        = 1 + (c₀ / p : ZMod (p ^ m)) *
            ((p : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ (m - 1)) +
            (c₀ % p : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ (m - 1) := by ring
      _ = 1 + (c₀ % p : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ (m - 1) := by
            rw [hpm_zero, mul_zero, add_zero]
  · rintro ⟨c, -, rfl⟩
    have hxsq : ((c : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ (m - 1)) ^ 2 = 0 := by
      rw [mul_pow, hsq_zero, mul_zero]
    rw [one_add_pow_of_sq_eq_zero hxsq p]
    calc 1 + (p : ZMod (p ^ m)) *
          ((c : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ (m - 1))
        = 1 + (c : ZMod (p ^ m)) *
            ((p : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ (m - 1)) := by ring
      _ = 1 := by rw [hpm_zero, mul_zero, add_zero]

end ZMod

/-! ### 2. Order Lower Bound, Exponent Bridge, and Recognition Isomorphisms -/

namespace IsPGroup

section Helpers

variable {G : Type*} [Group G]

/-- Every non-cyclic group $G$ of prime-power order $p^n$ ($p$ prime) satisfies $2 \le n$. -/
theorem two_le_of_card_prime_pow_not_isCyclic {p n : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p ^ n) (hnc : ¬ IsCyclic G) : 2 ≤ n := by
  by_contra hlt
  have hle : n ≤ 1 := by omega
  interval_cases n
  · rw [pow_zero] at hcard
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard).1
    exact hnc inferInstance
  · rw [pow_one] at hcard
    have : Fact p.Prime := ⟨hp⟩
    exact hnc (isCyclic_of_prime_card hcard)

/-- If a non-cyclic group $G$ of prime-power order $p^n$ ($p$ prime) has exponent $p^{n-1}$, then
$G$ contains a cyclic subgroup $A \le G$ of index $p$. -/
theorem exists_isCyclic_index_eq_prime_of_exponent_eq {p n : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p ^ n) (hnc : ¬ IsCyclic G)
    (hexp : Monoid.exponent G = p ^ (n - 1)) :
    ∃ A : Subgroup G, IsCyclic A ∧ A.index = p := by
  have hn2 : 2 ≤ n := two_le_of_card_prime_pow_not_isCyclic hp hcard hnc
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.ne_zero)
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨a, ha⟩ := Group.exists_orderOf_eq_exponent_of_finite_of_isNilpotent G
  rw [hexp] at ha
  refine ⟨Subgroup.zpowers a, inferInstance, ?_⟩
  have hmul := (Subgroup.zpowers a).card_mul_index
  rw [Nat.card_zpowers, ha, hcard,
    show p ^ n = p ^ (n - 1) * p by rw [← pow_succ]; congr 1; omega] at hmul
  exact Nat.mul_left_cancel (pow_pos hp.pos (n - 1)) hmul

private lemma p_dvd_exponent_of_pow_prime_eq_zpow {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (hcard : Nat.card G = p ^ n) (hnc : ¬ IsCyclic G) {a b : G}
    (hord : orderOf a = p ^ (n - 1)) {s : ℤ} (hbp : b ^ p = a ^ s) : (p : ℤ) ∣ s := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.ne_zero)
  by_contra hndvd
  have hpow_ne : b ^ (p ^ (n - 1)) ≠ 1 := by
    have hmul : p ^ (n - 1) = p * p ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
    rw [hmul, pow_mul, hbp, ← zpow_natCast, ← zpow_mul, ← zpow_zero a, ne_eq,
      zpow_eq_zpow_iff_modEq, hord, Int.modEq_zero_iff_dvd]
    intro hmod
    rw [show ((p ^ (n - 1) : ℕ) : ℤ) = ((p ^ (n - 2) : ℕ) : ℤ) * p by
      rw [hmul]; push_cast; ring, mul_comm s] at hmod
    have hpos : ((p ^ (n - 2) : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast pow_ne_zero (n - 2) hp.ne_zero
    exact hndvd ((mul_dvd_mul_iff_left hpos).mp hmod)
  obtain ⟨k, hkn, hk⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ orderOf_dvd_natCard b)
  have hkeq : k = n := by
    by_contra hne
    exact hpow_ne (orderOf_dvd_iff_pow_eq_one.mp (hk ▸ Nat.pow_dvd_pow p (by omega)))
  exact hnc (isCyclic_of_orderOf_eq_card b (by rw [hk, hkeq, hcard]))

private lemma zpow_mul_notMem_zpowers {a b : G} (hb : b ∉ Subgroup.zpowers a) (k : ℤ) :
    a ^ k * b ∉ Subgroup.zpowers a := fun h ↦ by
  have h1 := mul_mem (zpow_mem (Subgroup.mem_zpowers a) (-k)) h
  rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul] at h1
  exact hb h1

private lemma conj_zpow_mul {a b : G} {r : ℤ} (hconj : b * a * b⁻¹ = a ^ r) (k : ℤ) :
    (a ^ k * b) * a * (a ^ k * b)⁻¹ = a ^ r := by
  calc (a ^ k * b) * a * (a ^ k * b)⁻¹ = a ^ k * (b * a * b⁻¹) * (a ^ k)⁻¹ := by group
    _ = a ^ k * a ^ r * a ^ (-k) := by rw [hconj, zpow_neg]
    _ = a ^ (k + r + -k) := by rw [← zpow_add, ← zpow_add]
    _ = a ^ r := by congr 1; ring

private lemma zpow_eq_zpow_of_zmod_eq {m : ℕ} {a : G} (hord : orderOf a = m) {z₁ z₂ : ℤ}
    (hz : (z₁ : ZMod m) = (z₂ : ZMod m)) : a ^ z₁ = a ^ z₂ := by
  rw [zpow_eq_zpow_iff_modEq, hord, ← ZMod.intCast_eq_intCast_iff, hz]

private lemma orderOf_eq_prime_and_disjoint_of_pow_prime_eq_one {p : ℕ} (hp : p.Prime)
    {a b : G} (hb_notMem : b ∉ Subgroup.zpowers a) (hbp : b ^ p = 1) :
    orderOf b = p ∧ Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have hne1 : b ≠ 1 := fun h1 ↦ hb_notMem (h1 ▸ (Subgroup.zpowers a).one_mem)
  have hord_b : orderOf b = p := orderOf_eq_prime hbp hne1
  refine ⟨hord_b, ?_⟩
  have : Finite (Subgroup.zpowers b) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hord_b]; exact hp.ne_zero)
  have hdvd : Nat.card (Subgroup.zpowers a ⊓ Subgroup.zpowers b : Subgroup G) ∣ p := by
    simpa [Nat.card_zpowers, hord_b] using Subgroup.card_dvd_of_le
      (inf_le_right : Subgroup.zpowers a ⊓ Subgroup.zpowers b ≤ Subgroup.zpowers b)
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hpeq
  · exact (Subgroup.eq_bot_iff_card _).mpr h1
  · exfalso
    have hinf_eq : Subgroup.zpowers a ⊓ Subgroup.zpowers b = Subgroup.zpowers b :=
      Subgroup.eq_of_le_of_card_ge
        (inf_le_right : Subgroup.zpowers a ⊓ Subgroup.zpowers b ≤ Subgroup.zpowers b)
        (by rw [hpeq, Nat.card_zpowers, hord_b])
    exact hb_notMem (hinf_eq ▸ Subgroup.mem_zpowers b).1

private lemma conj_pow_eq {a b : G} {r : ℤ} (hconj : b * a * b⁻¹ = a ^ r) (k : ℕ) :
    b ^ k * a * (b ^ k)⁻¹ = a ^ (r ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc b ^ (k + 1) * a * (b ^ (k + 1))⁻¹
        = b * (b ^ k * a * (b ^ k)⁻¹) * b⁻¹ := by rw [pow_succ']; group
      _ = (b * a * b⁻¹) ^ (r ^ k) := by
            rw [ih, ← MulAut.conj_apply b, map_zpow, MulAut.conj_apply]
      _ = a ^ (r ^ (k + 1)) := by rw [hconj, ← zpow_mul, pow_succ']

end Helpers

section Recognition

variable {G : Type*} [Group G]

/-- **Abelian recognition**: if $G$ is a non-cyclic group of prime-power order $p^n$ ($p$ prime)
containing commuting elements $a, b \in G$ with $\mathrm{ord}(a) = p^{n-1}$,
$b \notin \langle a \rangle$, and $b^p \in \langle a \rangle$, then
$G \simeq* (\mathbb{Z}/p\mathbb{Z}) \times (\mathbb{Z}/p^{n-1}\mathbb{Z})$. -/
theorem nonempty_mulEquiv_prod_prime_pow {p n : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p ^ n) (hnc : ¬ IsCyclic G) {a b : G}
    (hord : orderOf a = p ^ (n - 1)) (hb_notMem : b ∉ Subgroup.zpowers a)
    (hb_pow : b ^ p ∈ Subgroup.zpowers a) (hcomm : b * a = a * b) :
    Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) := by
  have hn2 : 2 ≤ n := two_le_of_card_prime_pow_not_isCyclic hp hcard hnc
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.ne_zero)
  obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hb_pow
  obtain ⟨t, rfl⟩ := p_dvd_exponent_of_pow_prime_eq_zpow hp hn2 hcard hnc hord hs.symm
  have hconj : b * a * b⁻¹ = a ^ (1 : ℤ) := by rw [hcomm, mul_inv_cancel_right, zpow_one]
  let b' : G := a ^ (-t) * b
  have hcomm_at_b : Commute (a ^ (-t)) b := (Commute.zpow_left (show Commute a b from hcomm.symm) _)
  have hb'p : b' ^ p = 1 := by
    dsimp only [b']
    rw [hcomm_at_b.mul_pow, ← hs, ← zpow_natCast (a ^ (-t)), ← zpow_mul, ← zpow_add,
      show -t * (p : ℤ) + (p : ℤ) * t = 0 by ring, zpow_zero]
  obtain ⟨hb'_ord, hdisj⟩ := orderOf_eq_prime_and_disjoint_of_pow_prime_eq_one hp
    (zpow_mul_notMem_zpowers hb_notMem (-t)) hb'p
  have hb'_conj : b' * a * b'⁻¹ =
      a ^ (ZMod.cast ((1 : (ZMod (p ^ (n - 1)))ˣ) : ZMod (p ^ (n - 1))) : ℤ) := by
    rw [conj_zpow_mul hconj (-t), Units.val_one]
    exact zpow_eq_zpow_of_zmod_eq hord (by simp)
  have hcard_mul : Nat.card G = p ^ (n - 1) * p := by
    rw [hcard, ← pow_succ]; congr 1; omega
  let e1 : SplitMetacyclicGroup (p ^ (n - 1)) p 1 (one_pow p) ≃* G :=
    SplitMetacyclicGroup.mulEquivOfOrder (pow_ne_zero _ hp.ne_zero) hp.ne_zero
      (one_pow p) hord hb'_ord hb'_conj hdisj hcard_mul
  have hact1 : SplitMetacyclicGroup.action (p ^ (n - 1)) p 1 (one_pow p) = 1 := by
    ext y x; apply Multiplicative.toAdd.injective; simp
  let e2 : SplitMetacyclicGroup (p ^ (n - 1)) p 1 (one_pow p) ≃*
      Multiplicative (ZMod (p ^ (n - 1))) × Multiplicative (ZMod p) :=
    { toFun := fun g ↦ (g.left, g.right), invFun := fun p ↦ ⟨p.1, p.2⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl,
      map_mul' := fun x y ↦ Prod.ext (by simp [SemidirectProduct.mul_left, hact1]) rfl }
  exact ⟨(e1.symm.trans e2).trans MulEquiv.prodComm⟩

/-- **Odd-$p$ modular recognition**: let $p$ be an odd prime and $n \ge 3$. If $G$ is a non-cyclic
group of order $p^n$ containing elements $a, b \in G$ with $\mathrm{ord}(a) = p^{n-1}$,
$b \notin \langle a \rangle$, $b^p \in \langle a \rangle$, and $b a b^{-1} = a^{1 + c p^{n-2}}$
for some $1 \le c < p$, then adjusting $b$ produces an element of order $p$ outside
$\langle a \rangle$ conjugating $a$ to $a^{1 + p^{n-2}}$, yielding
$G \simeq* \mathrm{Mod}_{p, n-3}$. -/
theorem nonempty_mulEquiv_modular_odd_prime_pow {p n c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 3 ≤ n) (hcard : Nat.card G = p ^ n) (hnc : ¬ IsCyclic G) {a b : G}
    (hord : orderOf a = p ^ (n - 1)) (hb_notMem : b ∉ Subgroup.zpowers a)
    (hb_pow : b ^ p ∈ Subgroup.zpowers a) (hc1 : 1 ≤ c) (hcp : c < p)
    (hconj : b * a * b⁻¹ = a ^ (1 + c * p ^ (n - 2))) :
    Nonempty (G ≃* ModularMaximalCyclicGroup p (n - 3)) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.ne_zero)
  obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hb_pow
  obtain ⟨t, rfl⟩ := p_dvd_exponent_of_pow_prime_eq_zpow hp (by omega) hcard hnc hord hs.symm
  have hconjZ : b * a * b⁻¹ = a ^ ((1 + c * p ^ (n - 2) : ℕ) : ℤ) := by
    rw [zpow_natCast]; exact hconj
  let b' : G := a ^ (-t) * b
  let z : G := a ^ (-t * (c : ℤ) * ((p ^ (n - 2) : ℕ) : ℤ))
  have hba_swap : b * a ^ (-t) = z * (a ^ (-t) * b) := by
    have hbt : b * a ^ (-t) * b⁻¹ = z * a ^ (-t) := by
      have h1 := map_zpow (MulAut.conj b) a (-t)
      simp only [MulAut.conj_apply, hconjZ, ← zpow_mul] at h1
      rw [h1, ← zpow_add]
      congr 1; push_cast; ring
    calc b * a ^ (-t) = (b * a ^ (-t) * b⁻¹) * b := by group
      _ = z * (a ^ (-t) * b) := by rw [hbt, mul_assoc]
  have hza : Commute z (a ^ (-t)) := Commute.zpow_zpow (Commute.refl a) _ _
  have hcomm_b_ap : Commute b (a ^ (p ^ (n - 2))) := by
    rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul]
    have h1 := map_pow (MulAut.conj b) a (p ^ (n - 2))
    simp only [MulAut.conj_apply, hconj, ← pow_mul] at h1
    have hpow_z : ((1 + c * p ^ (n - 2)) * p ^ (n - 2)) =
        p ^ (n - 2) + p ^ (n - 1) * (c * p ^ (n - 3)) := by
      have hsplit : p ^ (n - 2) * p ^ (n - 2) = p ^ (n - 1) * p ^ (n - 3) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc (1 + c * p ^ (n - 2)) * p ^ (n - 2)
          = p ^ (n - 2) + c * (p ^ (n - 2) * p ^ (n - 2)) := by ring
        _ = p ^ (n - 2) + p ^ (n - 1) * (c * p ^ (n - 3)) := by rw [hsplit]; ring
    rw [h1, hpow_z, pow_add, pow_mul, ← hord, pow_orderOf_eq_one, one_pow, mul_one]
  have hzb : Commute z b := by
    dsimp only [z]
    rw [show -t * (c : ℤ) * ((p ^ (n - 2) : ℕ) : ℤ) = ((p ^ (n - 2) : ℕ) : ℤ) * (-t * (c : ℤ)) by
      ring, zpow_mul, zpow_natCast]
    exact hcomm_b_ap.symm.zpow_left _
  have hzp : z ^ p = 1 := by
    dsimp only [z]
    rw [← zpow_natCast, ← zpow_mul, show -t * (c : ℤ) * ((p ^ (n - 2) : ℕ) : ℤ) * (p : ℤ) =
      ((p ^ (n - 1) : ℕ) : ℤ) * (-t * (c : ℤ)) by
        have hp_mul : p ^ (n - 2) * p = p ^ (n - 1) := by rw [← pow_succ]; congr 1; omega
        rw [← hp_mul]; push_cast; ring,
      zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow]
  have hb'p : b' ^ p = 1 := by
    dsimp only [b']
    rw [Group.mul_pow_of_commutator_central hba_swap hza hzb p]
    obtain ⟨u, hu⟩ := hp.odd_of_ne_two hp2
    have htri : p * (p - 1) / 2 = p * u := by
      rw [show p - 1 = 2 * u by omega, show p * (2 * u) = 2 * (p * u) by ring,
        Nat.mul_div_cancel_left _ (by decide)]
    rw [htri, pow_mul, hzp, one_pow, one_mul, ← zpow_natCast (a ^ (-t)), ← zpow_mul, ← hs,
      ← zpow_add, show -t * (p : ℤ) + (p : ℤ) * t = 0 by ring, zpow_zero]
  have hb'_notMem : b' ∉ Subgroup.zpowers a := zpow_mul_notMem_zpowers hb_notMem (-t)
  obtain ⟨hb'_ord, -⟩ := orderOf_eq_prime_and_disjoint_of_pow_prime_eq_one hp hb'_notMem hb'p
  have hc_ne0 : (c : ZMod p) ≠ 0 := fun h0 ↦ by
    have hdvd := (ZMod.natCast_eq_zero_iff c p).mp h0
    exact Nat.not_dvd_of_pos_of_lt hc1 hcp hdvd
  have : Fact p.Prime := ⟨hp⟩
  let d : ℕ := ((c : ZMod p)⁻¹).val
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦
    inv_ne_zero hc_ne0 ((ZMod.val_eq_zero _).mp h0)
  have hd_lt : d < p := ZMod.val_lt _
  let b'' : G := b' ^ d
  have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)
  have hb''_ord : orderOf b'' = p := by
    rw [orderOf_pow' b' hd_pos.ne', hb'_ord, hcop.gcd_eq_one, Nat.div_one]
  have hb''_notMem : b'' ∉ Subgroup.zpowers a := fun h ↦ by
    have : Finite (Subgroup.zpowers b') :=
      Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hb'_ord]; exact hp.ne_zero)
    have heq : Subgroup.zpowers b'' = Subgroup.zpowers b' := Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers b') d))
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hb''_ord, hb'_ord])
    exact hb'_notMem ((Subgroup.zpowers_le.mpr h) (heq ▸ Subgroup.mem_zpowers b'))
  obtain ⟨-, hdisj⟩ := orderOf_eq_prime_and_disjoint_of_pow_prime_eq_one hp hb''_notMem
    (hb''_ord ▸ pow_orderOf_eq_one b'')
  have hord' : orderOf a = p ^ ((n - 3) + 2) := by rw [hord]; congr 1; omega
  have hconj'' : b'' * a * b''⁻¹ =
      a ^ (ZMod.cast ((ModularMaximalCyclicGroup.scaleUnit p (n - 3) :
        (ZMod (p ^ ((n - 3) + 2)))ˣ) : ZMod (p ^ ((n - 3) + 2))) : ℤ) := by
    have hconj' : b' * a * b'⁻¹ = a ^ ((1 + c * p ^ (n - 2) : ℕ) : ℤ) := conj_zpow_mul hconjZ (-t)
    have hdc_mod : ((d * c : ℕ) : ZMod p) = 1 := by
      have : NeZero p := ⟨hp.ne_zero⟩
      push_cast; simp only [d, ZMod.natCast_zmod_val, inv_mul_cancel₀ hc_ne0]
    obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (((d * c : ℕ) : ℤ) - 1) p).mp
      (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, hdc_mod, sub_self])
    have hsq0 : ((p : ZMod (p ^ ((n - 3) + 2))) ^ (n - 2)) ^ 2 = 0 := by
      rw [← pow_mul]
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr
        (Nat.pow_dvd_pow p (by omega : (n - 3) + 2 ≤ (n - 2) * 2))
    have hzmod_eq : ((((1 + c * p ^ (n - 2) : ℕ) : ℤ) ^ d : ℤ) : ZMod (p ^ ((n - 3) + 2))) =
        (ZMod.cast ((ModularMaximalCyclicGroup.scaleUnit p (n - 3) :
          (ZMod (p ^ ((n - 3) + 2)))ˣ) : ZMod (p ^ ((n - 3) + 2))) : ℤ) := by
      push_cast
      rw [ZMod.one_add_pow_of_sq_eq_zero (by rw [mul_pow, hsq0, mul_zero]) d,
        ModularMaximalCyclicGroup.val_scaleUnit,
        show n - 3 + 1 = n - 2 by omega, ← mul_assoc]
      have hw' : ((d * c : ℕ) : ZMod (p ^ ((n - 3) + 2))) =
          1 + (p : ZMod (p ^ ((n - 3) + 2))) * (w : ZMod (p ^ ((n - 3) + 2))) := by
        have h := congrArg (Int.cast : ℤ → ZMod (p ^ ((n - 3) + 2)))
          (show ((d * c : ℕ) : ℤ) = 1 + (p : ℤ) * w by linarith)
        simpa using h
      have hpp0 :
          (p : ZMod (p ^ ((n - 3) + 2))) * (p : ZMod (p ^ ((n - 3) + 2))) ^ (n - 2) = 0 := by
        rw [← pow_succ', show n - 2 + 1 = (n - 3) + 2 by omega]
        exact_mod_cast ZMod.natCast_self (p ^ ((n - 3) + 2))
      rw [← Nat.cast_mul, hw']
      calc 1 + (1 + (p : ZMod (p ^ ((n - 3) + 2))) * (w : ZMod (p ^ ((n - 3) + 2)))) *
            (p : ZMod (p ^ ((n - 3) + 2))) ^ (n - 2)
          = 1 + (p : ZMod (p ^ ((n - 3) + 2))) ^ (n - 2) +
              (w : ZMod (p ^ ((n - 3) + 2))) *
                ((p : ZMod (p ^ ((n - 3) + 2))) *
                  (p : ZMod (p ^ ((n - 3) + 2))) ^ (n - 2)) := by ring
        _ = 1 + (p : ZMod (p ^ ((n - 3) + 2))) ^ (n - 2) := by
              rw [hpp0, mul_zero, add_zero]
    exact (conj_pow_eq hconj' d).trans (zpow_eq_zpow_of_zmod_eq hord' hzmod_eq)
  have hcard_mul : Nat.card G = p ^ ((n - 3) + 2) * p := by
    rw [hcard, ← pow_succ]; congr 1; omega
  exact ⟨(SplitMetacyclicGroup.mulEquivOfOrder (pow_ne_zero _ hp.ne_zero) hp.ne_zero
    (ModularMaximalCyclicGroup.scaleUnit_pow p (n - 3))
    hord' hb''_ord hconj'' hdisj hcard_mul).symm⟩

end Recognition

/-! ### 3. Hall's Classification of Finite Odd $p$-Groups with a Cyclic Maximal Subgroup -/

section Classification

variable {G : Type*} [Group G]

/-- **Hall's classification of finite odd $p$-groups with a cyclic maximal subgroup**: for an odd
prime $p$ ($p \neq 2$), every non-cyclic group $G$ of order $p^n$ admitting a cyclic subgroup
$A \le G$ of index $p$ is isomorphic either to $(\mathbb{Z}/p\mathbb{Z}) \times
(\mathbb{Z}/p^{n-1}\mathbb{Z})$ or (with $n \ge 3$) to $\mathrm{Mod}_{p, n-3}$. -/
theorem nonempty_mulEquiv_of_card_odd_prime_pow_of_index_eq {p n : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hcard : Nat.card G = p ^ n) (hnc : ¬ IsCyclic G) {A : Subgroup G}
    [IsCyclic A] (hA : A.index = p) :
    Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) ∨
      (3 ≤ n ∧ Nonempty (G ≃* ModularMaximalCyclicGroup p (n - 3))) := by
  have hn2 : 2 ≤ n := two_le_of_card_prime_pow_not_isCyclic hp hcard hnc
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.ne_zero)
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have : Group.IsNilpotent G := hG.isNilpotent
  have hA_coatom : IsCoatom A := Subgroup.isCoatom_of_index_prime (hA.symm ▸ hp)
  have : A.Normal := (hG.normal_and_index_eq_prime_of_isCoatom hA_coatom).1
  have hcardA : Nat.card A = p ^ (n - 1) := by
    have hmul := A.card_mul_index
    rw [hA, hcard, show p ^ n = p ^ (n - 1) * p by rw [← pow_succ]; congr 1; omega] at hmul
    exact Nat.mul_right_cancel hp.pos hmul
  obtain ⟨a₀, ha₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic A)
  let a : G := a₀.val
  have hA_eq : A = Subgroup.zpowers a := by
    ext g
    refine ⟨fun hg ↦ ?_, fun hg ↦ Subgroup.zpowers_le.mpr a₀.property hg⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ha₀.symm ▸ Subgroup.mem_top (⟨g, hg⟩ : A))
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
  have hord : orderOf a = p ^ (n - 1) := by rw [← Nat.card_zpowers, ← hA_eq, hcardA]
  obtain ⟨b, hb_notA⟩ : ∃ b : G, b ∉ A := by
    by_contra hall; push Not at hall
    have htop : A = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
    rw [htop, Subgroup.index_top] at hA
    exact hp.ne_one hA.symm
  have hb_notMem : b ∉ Subgroup.zpowers a := hA_eq ▸ hb_notA
  have hb_pow : b ^ p ∈ Subgroup.zpowers a := by
    rw [← hA_eq]
    have : Fintype (G ⧸ A) := Fintype.ofFinite _
    have hq : (QuotientGroup.mk b : G ⧸ A) ^ p = 1 := by
      rw [← show Fintype.card (G ⧸ A) = p by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hA]]
      exact pow_card_eq_one
    rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
  obtain ⟨r₀, hr₀⟩ := Subgroup.mem_zpowers_iff.mp
    (hA_eq ▸ (inferInstance : A.Normal).conj_mem a (hA_eq ▸ Subgroup.mem_zpowers a) b)
  let r : ZMod (p ^ (n - 1)) := r₀
  have hconj_r : b * a * b⁻¹ = a ^ r₀ := hr₀.symm
  have hr_pow : r ^ p = 1 := by
    have hcomm_bp : b ^ p * a * (b ^ p)⁻¹ = a := by
      obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hb_pow; rw [← hs]; group
    have hmod : a ^ (r₀ ^ p) = a ^ (1 : ℤ) := by
      rw [← conj_pow_eq hconj_r p, hcomm_bp, zpow_one]
    rw [zpow_eq_zpow_iff_modEq, hord, ← ZMod.intCast_eq_intCast_iff] at hmod
    simpa only [r, Int.cast_pow, Int.cast_one] using hmod
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · have hr1_p : (r₀ : ZMod p) = 1 := by
      refine (ZMod.pow_prime_eq_one_self_iff hp (r₀ : ZMod p)).mp ?_
      have hdvd : ((p ^ (2 - 1) : ℕ) : ℤ) ∣ r₀ ^ p - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hr_pow
      rw [show 2 - 1 = 1 by rfl, pow_one] at hdvd
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (r₀ ^ p - 1) p).mpr hdvd
      push_cast at hz; exact sub_eq_zero.mp hz
    have hcomm : b * a = a * b := by
      refine mul_inv_eq_iff_eq_mul.mp (hconj_r.trans ?_)
      have hdvd : (p : ℤ) ∣ r₀ - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hr1_p
      rw [show (p ^ (2 - 1) : ℕ) = p by simp] at hord
      have heq : a ^ r₀ = a ^ (1 : ℤ) := zpow_eq_zpow_of_zmod_eq hord (by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; exact dvd_sub_comm.mp hdvd)
      simpa using heq
    exact Or.inl (nonempty_mulEquiv_prod_prime_pow hp hcard hnc hord hb_notMem hb_pow hcomm)
  · obtain ⟨c, hcp, hrc⟩ := (ZMod.pow_prime_eq_one_odd_pow_iff hp hp2 (by omega : 2 ≤ n - 1) r).mp
      hr_pow
    rw [show n - 1 - 1 = n - 2 by omega] at hrc
    rcases Nat.eq_zero_or_pos c with rfl | hc1
    · have hr1 : r = 1 := by simpa using hrc
      have hcomm : b * a = a * b := by
        refine mul_inv_eq_iff_eq_mul.mp (hconj_r.trans ?_)
        have heq : a ^ r₀ = a ^ (1 : ℤ) := zpow_eq_zpow_of_zmod_eq hord (by simpa [r] using hr1)
        simpa using heq
      exact Or.inl (nonempty_mulEquiv_prod_prime_pow hp hcard hnc hord hb_notMem hb_pow hcomm)
    · have hconj_c : b * a * b⁻¹ = a ^ (1 + c * p ^ (n - 2)) := by
        refine hconj_r.trans ?_
        rw [← zpow_natCast]
        refine zpow_eq_zpow_of_zmod_eq hord ?_
        simpa [r] using hrc
      exact Or.inr ⟨hn3, nonempty_mulEquiv_modular_odd_prime_pow hp hp2 hn3 hcard hnc hord
        hb_notMem hb_pow hc1 hcp hconj_c⟩

end Classification

/-! ### 4. Converse Existence, Full Equivalence, Unified Theorem, and Witnesses -/

section ConverseAndUnified

/-- For every prime $p$ and $n \ge 2$, $(\mathbb{Z}/p\mathbb{Z}) \times
(\mathbb{Z}/p^{n-1}\mathbb{Z})$ has order $p^n$, is non-cyclic, and admits a cyclic subgroup of
index $p$. -/
theorem exists_isCyclic_index_eq_prime_prod_pow {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) = p ^ n ∧
      ¬ IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) ∧
      ∃ A : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))),
        IsCyclic A ∧ A.index = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcard :
      Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) = p ^ n := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod, ← pow_succ']
    congr 1; omega
  have hnc : ¬ IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) := by
    rw [Group.isCyclic_prod_iff]; rintro ⟨-, -, hcop⟩
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod] at hcop
    have hp_dvd : p ∣ Nat.gcd p (p ^ (n - 1)) := Nat.dvd_gcd dvd_rfl (dvd_pow_self p (by omega))
    rw [hcop.gcd_eq_one] at hp_dvd
    exact hp.not_dvd_one hp_dvd
  refine ⟨hcard, hnc, (MonoidHom.fst (Multiplicative (ZMod p))
      (Multiplicative (ZMod (p ^ (n - 1))))).ker, ?_, ?_⟩
  · let e : Multiplicative (ZMod (p ^ (n - 1))) ≃*
        (MonoidHom.fst (Multiplicative (ZMod p)) (Multiplicative (ZMod (p ^ (n - 1))))).ker :=
      { toFun := fun y ↦ ⟨(1, y), rfl⟩, invFun := fun x ↦ x.val.2, left_inv := fun _ ↦ rfl,
        right_inv := fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext hx.symm rfl),
        map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (mul_one 1).symm rfl) }
    exact isCyclic_of_surjective e e.surjective
  · rw [Subgroup.index_eq_card]
    let e := QuotientGroup.quotientKerEquivOfRightInverse
      (MonoidHom.fst (Multiplicative (ZMod p)) (Multiplicative (ZMod (p ^ (n - 1)))))
      (fun x ↦ (x, 1)) (fun _ ↦ rfl)
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- For every prime $p$ and $n \ge 3$, `ModularMaximalCyclicGroup p (n - 3)` has order $p^n$, is
non-cyclic, and admits a cyclic subgroup of index $p$. -/
theorem exists_isCyclic_index_eq_prime_modular {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) :
    Nat.card (ModularMaximalCyclicGroup p (n - 3)) = p ^ n ∧
      ¬ IsCyclic (ModularMaximalCyclicGroup p (n - 3)) ∧
      ∃ A : Subgroup (ModularMaximalCyclicGroup p (n - 3)), IsCyclic A ∧ A.index = p :=
  ⟨by rw [ModularMaximalCyclicGroup.nat_card]; congr 1; omega,
    fun h ↦ ModularMaximalCyclicGroup.not_isMulCommutative hp (n - 3) h.isMulCommutative,
    SplitMetacyclicGroup.baseSubgroup _ _ _ _, inferInstance,
    SplitMetacyclicGroup.index_baseSubgroup _ _ _ _⟩

private lemma transport_cyclic_maximal_prime {G H : Type*} [Group G] [Group H] {p n : ℕ}
    (e : G ≃* H)
    (hH : Nat.card H = p ^ n ∧ ¬ IsCyclic H ∧ ∃ A : Subgroup H, IsCyclic A ∧ A.index = p) :
    Nat.card G = p ^ n ∧ ¬ IsCyclic G ∧ ∃ A : Subgroup G, IsCyclic A ∧ A.index = p := by
  rcases hH with ⟨hcard, hnc, A, _, hAidx⟩
  refine ⟨(Nat.card_congr e.toEquiv).trans hcard,
    fun _ ↦ hnc (isCyclic_of_surjective e e.surjective), A.comap e.toMonoidHom, ?_, ?_⟩
  · let eA : A.comap e.toMonoidHom ≃* A :=
      { toFun := fun x ↦ ⟨e x.val, x.property⟩, invFun :=
          fun y ↦ ⟨e.symm y.val, by simp [y.property]⟩,
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val),
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val),
        map_mul' := fun x y ↦ Subtype.ext (map_mul e x.val y.val) }
    exact isCyclic_of_surjective eA.symm eA.symm.surjective
  · rw [Subgroup.index_comap_of_surjective A e.surjective, hAidx]

/-- **Complete iff form of Hall's odd-$p$ classification**: for an odd prime $p$ ($p \neq 2$), a
group $G$ has order $p^n$, is non-cyclic, and possesses a cyclic subgroup of index $p$ if and only
if either $n \ge 2$ and $G \simeq* (\mathbb{Z}/p\mathbb{Z}) \times
(\mathbb{Z}/p^{n-1}\mathbb{Z})$, or $n \ge 3$ and $G \simeq* \mathrm{Mod}_{p, n-3}$. -/
theorem card_odd_prime_pow_not_isCyclic_exists_index_iff {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (Nat.card G = p ^ n ∧ ¬ IsCyclic G ∧ ∃ A : Subgroup G, IsCyclic A ∧ A.index = p) ↔
      (2 ≤ n ∧ Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1))))) ∨
        (3 ≤ n ∧ Nonempty (G ≃* ModularMaximalCyclicGroup p (n - 3))) := by
  constructor
  · rintro ⟨hcard, hnc, A, hAcyc, hAidx⟩
    rcases nonempty_mulEquiv_of_card_odd_prime_pow_of_index_eq hp hp2 hcard hnc hAidx with
      h | h
    · exact Or.inl ⟨two_le_of_card_prime_pow_not_isCyclic hp hcard hnc, h⟩
    · exact Or.inr h
  · rintro (⟨hn, ⟨e⟩⟩ | ⟨hn, ⟨e⟩⟩)
    · exact transport_cyclic_maximal_prime e (exists_isCyclic_index_eq_prime_prod_pow hp hn)
    · exact transport_cyclic_maximal_prime e (exists_isCyclic_index_eq_prime_modular hp hn)

/-- **Unified all-prime classification of finite $p$-groups with a cyclic maximal subgroup**
(Marshall Hall's classification): for any prime $p$, every non-cyclic group $G$ of order $p^n$
admitting a cyclic subgroup $A \le G$ of index $p$ is isomorphic to one of
$(\mathbb{Z}/p\mathbb{Z}) \times (\mathbb{Z}/p^{n-1}\mathbb{Z})$ ($n \ge 2$),
$\mathrm{Mod}_{p, n-3}$ ($p \neq 2$, $n \ge 3$), $\mathrm{Mod}_{2, n-3}$ ($p = 2$, $n \ge 4$),
$D_{2^{n-1}}$ ($p = 2$, $n \ge 3$), $Q_{2^{n-2}}$ ($p = 2$, $n \ge 3$), or
$SD_{n-4}$ ($p = 2$, $n \ge 4$). -/
theorem nonempty_mulEquiv_of_card_prime_pow_of_index_eq {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p ^ n) (hnc : ¬ IsCyclic G) {A : Subgroup G}
    [IsCyclic A] (hA : A.index = p) :
    (2 ≤ n ∧ Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1))))) ∨
      (p ≠ 2 ∧ 3 ≤ n ∧ Nonempty (G ≃* ModularMaximalCyclicGroup p (n - 3))) ∨
      (p = 2 ∧ 4 ≤ n ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 2 (n - 3))) ∨
      (p = 2 ∧ 3 ≤ n ∧ Nonempty (G ≃* DihedralGroup (2 ^ (n - 1)))) ∨
      (p = 2 ∧ 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
      (p = 2 ∧ 4 ≤ n ∧ Nonempty (G ≃* SemidihedralGroup (n - 4))) := by
  by_cases hp2 : p = 2
  · subst hp2
    rcases nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hcard hnc hA with
      h | h | h | h | h
    · exact Or.inl ⟨two_le_of_card_two_pow_not_isCyclic hcard hnc, h⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))))
  · rcases nonempty_mulEquiv_of_card_odd_prime_pow_of_index_eq hp hp2 hcard hnc hA with h | h
    · exact Or.inl ⟨two_le_of_card_prime_pow_not_isCyclic hp hcard hnc, h⟩
    · exact Or.inr (Or.inl ⟨hp2, h⟩)

/-- Concrete `[Nontrivial]` witness for the abelian branch at $p = 3$ ($n = 2$):
$C_3 \times C_3$. -/
theorem witness_prod_three_two :
    Nontrivial (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ∧
      Nat.card (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) = 3 ^ 2 ∧
      ¬ IsCyclic (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ∧
      ∃ A : Subgroup (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)),
        IsCyclic A ∧ A.index = 3 :=
  ⟨inferInstance, exists_isCyclic_index_eq_prime_prod_pow (n := 2) (by decide) le_rfl⟩

private lemma nontrivial_splitMetacyclic_three {m : ℕ} {u : (ZMod m)ˣ} {hu : u ^ 3 = 1} :
    Nontrivial (SplitMetacyclicGroup m 3 u hu) :=
  ⟨⟨1, SplitMetacyclicGroup.s _ _ _ _, fun h ↦
    absurd (Multiplicative.ofAdd.injective (congrArg SemidirectProduct.right h :
      (1 : Multiplicative (ZMod 3)) = Multiplicative.ofAdd 1)) (by decide)⟩⟩

/-- Concrete `[Nontrivial]` witness for the odd-$p$ modular branch at $p = 3$ ($n = 3$):
`ModularMaximalCyclicGroup 3 0` of order $27$. -/
theorem witness_modular_three_zero :
    Nontrivial (ModularMaximalCyclicGroup 3 0) ∧
      Nat.card (ModularMaximalCyclicGroup 3 0) = 3 ^ 3 ∧
      ¬ IsCyclic (ModularMaximalCyclicGroup 3 0) ∧
      ∃ A : Subgroup (ModularMaximalCyclicGroup 3 0), IsCyclic A ∧ A.index = 3 :=
  ⟨nontrivial_splitMetacyclic_three,
    exists_isCyclic_index_eq_prime_modular (n := 3) (by decide) le_rfl⟩

/-- Negative separation witness at $p = 3$ ($n = 3$): $C_3 \times C_3 \times C_3$ has order
$3^3$, yet possesses no cyclic subgroup of index $3$. -/
theorem not_exists_isCyclic_index_eq_three_elemAbelian27 :
    Nat.card (Multiplicative (ZMod 3) × Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) = 3 ^ 3 ∧
      ¬ ∃ A : Subgroup (Multiplicative (ZMod 3) × Multiplicative (ZMod 3) ×
          Multiplicative (ZMod 3)), IsCyclic A ∧ A.index = 3 := by
  have hcard : Nat.card (Multiplicative (ZMod 3) × Multiplicative (ZMod 3) ×
      Multiplicative (ZMod 3)) = 3 ^ 3 := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; norm_num
  refine ⟨hcard, ?_⟩
  rintro ⟨A, hAcyc, hAidx⟩
  have hcardA : Nat.card A = 9 := by
    have hmul := A.card_mul_index; rw [hAidx, hcard] at hmul; omega
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hAcyc
  have hord : orderOf g = 9 := by rw [← Nat.card_zpowers, hg, Subgroup.card_top, hcardA]
  have hg3 : g ^ 3 = 1 := by
    rcases g with ⟨⟨x, y, z⟩, _⟩
    apply Subtype.ext
    have h3 : ∀ u : Multiplicative (ZMod 3), u ^ 3 = 1 := by decide
    exact Prod.ext (h3 x) (Prod.ext (h3 y) (h3 z))
  have hdvd : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one hg3
  rw [hord] at hdvd; omega

end ConverseAndUnified

end IsPGroup

end
