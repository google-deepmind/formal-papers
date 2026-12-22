module

public import TauCeti.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.Solvable.Basic
public import PaperLib.GroupTheory.Order.FrobeniusCount
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Order Types, Exponent Types, Revolved Exponent Types, and Semidirect Counting

This module develops quantitative element-order invariants in monoids and groups: the *order type*
$o_G(n) = |\Omega_n(G)|$, the *exponent type* $e_G(n) = |S_n(G)|$, and the *revolved exponent type*
$r_G(n) = \prod_{d \mid n} e_G(n / d)^{\mu(d)} \in \mathbb{Q}$. Using additive and multiplicative
Möbius inversion, we prove that $o_G$ and $e_G$ determine each other on finite groups, establish
multiplicativity and exponent-support vanishing of $r_G$, compute $e_G$ on cyclic, dihedral, and
generalized quaternion groups, and prove fiberwise and finite-order-automorphism power formulas for
semidirect products.

## Main declarations

- **Order type and exponent type**: `Monoid.orderType`, `Monoid.orderType_def`,
  `Monoid.orderType_one`, `Group.orderType_zero_of_finite`, `MulEquiv.orderType_eq`,
  `Monoid.exponentType`, `Monoid.exponentType_def`, `Monoid.exponentType_zero`,
  `Monoid.exponentType_one`, `Group.exponentType_pos`, `MulEquiv.exponentType_eq`,
  `Monoid.exponentType_prod`, `Monoid.powSolSet_pi`, `Monoid.exponentType_pi`,
  `Monoid.exponentType_fun`, `Monoid.powSolSet_eq_powSolSet_gcd_of_forall_pow_eq_one`,
  `Monoid.exponentType_eq_gcd_of_forall_pow_eq_one`, `Monoid.exponentType_eq_gcd_exponent`,
  `Monoid.exponentType_eq_sum_divisors`, `Group.orderType_eq_sum_moebius_exponentType`,
  `Group.orderType_eq_iff_exponentType_eq`, `Group.exponentType_of_pow_prime_eq_one`,
  `Group.orderType_of_pow_prime_eq_one`.
- **Revolved exponent type**: `Monoid.revolvedExponentType`, `Monoid.revolvedExponentType_def`,
  `Monoid.revolvedExponentType_zero`, `Monoid.revolvedExponentType_one`,
  `MulEquiv.revolvedExponentType_eq`, `Group.revolvedExponentType_pos`,
  `Group.revolvedExponentType_prod`, `Group.exponentType_eq_prod_revolvedExponentType`,
  `Group.revolvedExponentType_mul_of_coprime`, `Group.revolvedExponentType_eq_one_of_not_dvd`.
- **Canonical groups**: `Monoid.exponentType_multiplicative_zmod`,
  `DihedralGroup.exponentType_eq`, `QuaternionGroup.exponentType_eq`.
- **Semidirect product power and fiber formulas**: `SemidirectProduct.pow_right`,
  `SemidirectProduct.pow_eq_one_iff`, `SemidirectProduct.pow_of_mem_ker`,
  `SemidirectProduct.exponentType_eq_sum_fibers`, `SemidirectProduct.involutionAction`,
  `SemidirectProduct.involutionAction_def`, `SemidirectProduct.pow_involutionAction_even`,
  `SemidirectProduct.pow_involutionAction_odd`, `SemidirectProduct.signInvAction`,
  `SemidirectProduct.signInvAction_def`, `SemidirectProduct.exponentType_signInvAction`,
  `SemidirectProduct.orderThreeAction`, `SemidirectProduct.orderThreeAction_def`,
  `SemidirectProduct.pow_orderThreeAction_left_of_dvd`,
  `SemidirectProduct.pow_orderThreeAction_left_of_mod_eq_one`,
  `SemidirectProduct.pow_orderThreeAction_left_of_mod_eq_two`.
- **Witnesses**: `Group.orderType_witness_zmod_six_vs_dihedral_three`,
  `Group.orderType_witness_elemAbelian_three`,
  `Group.orderType_witness_quaternion_two_vs_dihedral_four`.

## References

* Cheryl E. Praeger, Enoch Suleiman, *On the proportion of elements of prime order in finite
  symmetric groups*, arXiv:2210.15355 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

private lemma natCard_subtype_const (α : Type*) (p : Prop) [Decidable p] :
    Nat.card { _x : α // p } = if p then Nat.card α else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp]
    exact Nat.card_congr ⟨Subtype.val, fun a ↦ ⟨a, hp⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rw [ite_eq_right hp]
    have : IsEmpty { _x : α // p } := ⟨fun x ↦ hp x.property⟩
    exact Nat.card_of_isEmpty

/-! ### 1. Order Type and Exponent Type -/

namespace Monoid

/-- The order type $o_M(n) = |\Omega_n(M)|$ of a monoid $M$, counting elements of order $n$. -/
noncomputable def orderType (M : Type*) [Monoid M] (n : ℕ) : ℕ := Nat.card (orderSlice n M)

/-- Definitional expansion of `Monoid.orderType`. -/
theorem orderType_def (M : Type*) [Monoid M] (n : ℕ) :
    orderType M n = Nat.card (orderSlice n M) := rfl

/-- Every monoid has exactly one element of order $1$, namely the identity. -/
@[simp]
theorem orderType_one (M : Type*) [Monoid M] : orderType M 1 = 1 := by
  rw [orderType_def, orderSlice_one, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- The exponent type $e_M(n) = |S_n(M)|$ of a monoid $M$, counting solutions to $x^n = 1$. -/
noncomputable def exponentType (M : Type*) [Monoid M] (n : ℕ) : ℕ := Nat.card (powSolSet n M)

/-- Definitional expansion of `Monoid.exponentType`. -/
theorem exponentType_def (M : Type*) [Monoid M] (n : ℕ) :
    exponentType M n = Nat.card (powSolSet n M) := rfl

/-- At $n = 0$, the exponent type of any monoid $M$ equals $|M|$. -/
@[simp]
theorem exponentType_zero (M : Type*) [Monoid M] : exponentType M 0 = Nat.card M := by
  rw [exponentType_def, powSolSet_zero]; exact Nat.card_congr (Equiv.Set.univ M)

/-- At $n = 1$, the exponent type of any monoid $M$ equals $1$. -/
@[simp]
theorem exponentType_one (M : Type*) [Monoid M] : exponentType M 1 = 1 := by
  rw [exponentType_def, powSolSet_one, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- Multiplicativity of `exponentType` on direct products: $e_{M_1 \times M_2}(n) =
e_{M_1}(n) e_{M_2}(n)$. -/
theorem exponentType_prod (M₁ M₂ : Type*) [Monoid M₁] [Monoid M₂] (n : ℕ) :
    exponentType (M₁ × M₂) n = exponentType M₁ n * exponentType M₂ n :=
  natCard_powSolSet_prod n M₁ M₂

/-- On a dependent product of monoids, $S_n(\prod_i M_i) = \prod_i S_n(M_i)$. -/
theorem powSolSet_pi {ι : Type*} (M : ι → Type*) [∀ i, Monoid (M i)] (n : ℕ) :
    powSolSet n (∀ i, M i) = Set.univ.pi fun i ↦ powSolSet n (M i) := by
  ext f; simp [funext_iff]

/-- Multiplicativity of `exponentType` on finite dependent products:
$e_{\prod_i M_i}(n) = \prod_i e_{M_i}(n)$. -/
theorem exponentType_pi {ι : Type*} [Fintype ι] (M : ι → Type*) [∀ i, Monoid (M i)] (n : ℕ) :
    exponentType (∀ i, M i) n = ∏ i, exponentType (M i) n := by
  let e : powSolSet n (∀ i, M i) ≃ ∀ i, powSolSet n (M i) :=
    { toFun f i := ⟨f.val i, by
        simpa only [mem_powSolSet_iff, Pi.pow_apply, Pi.one_apply] using congr_fun f.property i⟩
      invFun g := ⟨fun i ↦ (g i).val, by rw [mem_powSolSet_iff]; ext i; exact (g i).property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [exponentType_def, Nat.card_congr e, Nat.card_pi]; rfl

/-- On a finite direct power `Fin m → M`, $e_{M^m}(n) = e_M(n)^m$. -/
theorem exponentType_fun (M : Type*) [Monoid M] (m n : ℕ) :
    exponentType (Fin m → M) n = exponentType M n ^ m := by
  rw [exponentType_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- If $x^E = 1$ for all $x \in M$, then $S_n(M) = S_{\gcd(n, E)}(M)$ for all $n \in \mathbb{N}$. -/
theorem powSolSet_eq_powSolSet_gcd_of_forall_pow_eq_one {M : Type*} [Monoid M] {E : ℕ}
    (hE : ∀ x : M, x ^ E = 1) (n : ℕ) : powSolSet n M = powSolSet (n.gcd E) M := by
  ext x
  simp only [mem_powSolSet_iff, ← orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun hx ↦ Nat.dvd_gcd hx (orderOf_dvd_of_pow_eq_one (hE x)),
    fun hx ↦ hx.trans (Nat.gcd_dvd_left n E)⟩

/-- If $x^E = 1$ for all $x \in M$, then $e_M(n) = e_M(\gcd(n, E))$ for all $n \in \mathbb{N}$. -/
theorem exponentType_eq_gcd_of_forall_pow_eq_one {M : Type*} [Monoid M] {E : ℕ}
    (hE : ∀ x : M, x ^ E = 1) (n : ℕ) : exponentType M n = exponentType M (n.gcd E) := by
  rw [exponentType_def, exponentType_def, powSolSet_eq_powSolSet_gcd_of_forall_pow_eq_one hE]

/-- For every monoid $M$ and $n \in \mathbb{N}$, $e_M(n) = e_M(\gcd(n, \mathrm{exp}(M)))$. -/
theorem exponentType_eq_gcd_exponent (M : Type*) [Monoid M] (n : ℕ) :
    exponentType M n = exponentType M (n.gcd (Monoid.exponent M)) :=
  exponentType_eq_gcd_of_forall_pow_eq_one Monoid.pow_exponent_eq_one n

/-- In any finite monoid $M$, for every nonzero $n \in \mathbb{N}$,
$e_M(n) = \sum_{d \mid n} o_M(d)$. -/
theorem exponentType_eq_sum_divisors {M : Type*} [Monoid M] [Finite M] {n : ℕ} (hn : n ≠ 0) :
    exponentType M n = ∑ d ∈ n.divisors, orderType M d :=
  natCard_powSolSet_eq_sum_divisors hn

/-- The revolved exponent type $r_M(n) = \prod_{d \mid n} e_M(n / d)^{\mu(d)} \in \mathbb{Q}$. -/
noncomputable def revolvedExponentType (M : Type*) [Monoid M] (n : ℕ) : ℚ :=
  ∏ d ∈ n.divisors, (exponentType M (n / d) : ℚ) ^ ArithmeticFunction.moebius d

/-- Definitional expansion of `Monoid.revolvedExponentType`. -/
theorem revolvedExponentType_def (M : Type*) [Monoid M] (n : ℕ) :
    revolvedExponentType M n =
      ∏ d ∈ n.divisors, (exponentType M (n / d) : ℚ) ^ ArithmeticFunction.moebius d := rfl

/-- At $n = 0$, the revolved exponent type equals $1$ (empty product over `0.divisors`). -/
@[simp]
theorem revolvedExponentType_zero (M : Type*) [Monoid M] : revolvedExponentType M 0 = 1 := by
  simp [revolvedExponentType_def]

/-- At $n = 1$, the revolved exponent type equals $1$. -/
@[simp]
theorem revolvedExponentType_one (M : Type*) [Monoid M] : revolvedExponentType M 1 = 1 := by
  simp [revolvedExponentType_def]

end Monoid

namespace MulEquiv

/-- Multiplicative isomorphisms preserve the order type. -/
theorem orderType_eq {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (n : ℕ) :
    Monoid.orderType M₁ n = Monoid.orderType M₂ n := e.natCard_orderSlice_eq n

/-- Multiplicative isomorphisms preserve the exponent type. -/
theorem exponentType_eq {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (n : ℕ) :
    Monoid.exponentType M₁ n = Monoid.exponentType M₂ n := e.natCard_powSolSet_eq n

/-- Multiplicative isomorphisms preserve the revolved exponent type. -/
theorem revolvedExponentType_eq {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (n : ℕ) :
    Monoid.revolvedExponentType M₁ n = Monoid.revolvedExponentType M₂ n := by
  simp only [Monoid.revolvedExponentType_def]
  exact Finset.prod_congr rfl fun d _ ↦ by rw [e.exponentType_eq]

end MulEquiv

/-! ### 2. Möbius Inversion and Revolved Exponent Type on Finite Groups -/

namespace Group

section OrderAndExponentType

private lemma exponentType_eq_natCard_of_forall_pow {H : Type*} [Group H] {N : ℕ}
    (hN : ∀ x : H, x ^ N = 1) : Monoid.exponentType H N = Nat.card H := by
  rw [Monoid.exponentType_def]
  have huniv : Monoid.powSolSet N H = Set.univ := by ext x; simp [hN x]
  rw [huniv]; exact Nat.card_congr (Equiv.Set.univ H)

/-- Exponent type of a group of prime exponent dividing $p$:
$e_G(n) = |G|$ if $p \mid n$, and $e_G(n) = 1$ otherwise. -/
theorem exponentType_of_pow_prime_eq_one {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hG : ∀ x : G, x ^ p = 1) (n : ℕ) :
    Monoid.exponentType G n = if p ∣ n then Nat.card G else 1 := by
  rw [Monoid.exponentType_eq_gcd_of_forall_pow_eq_one hG n]
  by_cases hpn : p ∣ n
  · rw [ite_eq_left hpn, Nat.gcd_eq_right hpn]; exact exponentType_eq_natCard_of_forall_pow hG
  · rw [ite_eq_right hpn, (hp.coprime_iff_not_dvd.mpr hpn).symm.gcd_eq_one,
      Monoid.exponentType_one]

variable {G : Type*} [Group G] [Finite G]

/-- In any finite group $G$, no element has infinite order, so $o_G(0) = 0$. -/
@[simp]
theorem orderType_zero_of_finite : Monoid.orderType G 0 = 0 := by
  rw [Monoid.orderType_def]
  have hemp : Monoid.orderSlice 0 G = ∅ := by
    ext x; simp only [Monoid.mem_orderSlice_iff, Set.mem_empty_iff_false, iff_false]
    exact (orderOf_pos x).ne'
  rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]

/-- In any finite group $G$, $1 \in S_n(G)$ implies $e_G(n) > 0$ for all $n \in \mathbb{N}$. -/
theorem exponentType_pos (n : ℕ) : 0 < Monoid.exponentType G n := by
  rw [Monoid.exponentType_def]
  have : Nonempty (Monoid.powSolSet n G) := ⟨⟨1, by simp⟩⟩
  exact Nat.card_pos

/-- Additive Möbius inversion for finite groups: for every nonzero $n \in \mathbb{N}$,
$o_G(n) = \sum_{d \mid n} \mu(d)\, e_G(n / d)$ in $\mathbb{Z}$. -/
theorem orderType_eq_sum_moebius_exponentType {n : ℕ} (hn : n ≠ 0) :
    (Monoid.orderType G n : ℤ) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * (Monoid.exponentType G (n / d) : ℤ) := by
  have hsum : ∀ k > 0, ∑ d ∈ k.divisors, (Monoid.orderType G d : ℤ) =
      (Monoid.exponentType G k : ℤ) := fun k hk ↦ by
    rw [Monoid.exponentType_eq_sum_divisors hk.ne', Nat.cast_sum]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum) n (Nat.pos_of_ne_zero hn)
  simp only [Int.cast_id] at hinv
  rw [← hinv, Nat.sum_divisorsAntidiagonal (f := fun a b ↦
    ArithmeticFunction.moebius a * (Monoid.exponentType G b : ℤ))]

/-- Two finite groups have the same order type function if and only if they have the same
exponent type function. -/
theorem orderType_eq_iff_exponentType_eq {H : Type*} [Group H] [Finite H] :
    Monoid.orderType G = Monoid.orderType H ↔ Monoid.exponentType G = Monoid.exponentType H := by
  refine ⟨fun h ↦ funext fun n ↦ ?_, fun h ↦ funext fun n ↦ ?_⟩
  · by_cases hn : n = 0
    · subst hn; rw [Monoid.exponentType_zero, Monoid.exponentType_zero]
      let N : ℕ := Nat.card G * Nat.card H
      have hN : N ≠ 0 := mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
      have hGN : Monoid.exponentType G N = Nat.card G := exponentType_eq_natCard_of_forall_pow
        fun x ↦ by simp only [N, pow_mul, pow_card_eq_one', one_pow]
      have hHN : Monoid.exponentType H N = Nat.card H := exponentType_eq_natCard_of_forall_pow
        fun x ↦ by simp only [N, pow_mul', pow_card_eq_one', one_pow]
      rw [← hGN, ← hHN, Monoid.exponentType_eq_sum_divisors hN,
        Monoid.exponentType_eq_sum_divisors hN, h]
    · rw [Monoid.exponentType_eq_sum_divisors hn, Monoid.exponentType_eq_sum_divisors hn, h]
  · by_cases hn : n = 0
    · subst hn; rw [orderType_zero_of_finite, orderType_zero_of_finite]
    · exact Nat.cast_inj (R := ℤ).mp (by
        rw [orderType_eq_sum_moebius_exponentType hn, orderType_eq_sum_moebius_exponentType hn, h])

/-- Order type of a finite group of prime exponent dividing $p$:
$o_G(1) = 1$, $o_G(p) = |G| - 1$, and $o_G(n) = 0$ for all $n \notin \{1, p\}$. -/
theorem orderType_of_pow_prime_eq_one {p : ℕ} (hp : p.Prime)
    (hG : ∀ x : G, x ^ p = 1) (n : ℕ) :
    Monoid.orderType G n = if n = 1 then 1 else if n = p then Nat.card G - 1 else 0 := by
  rcases eq_or_ne n 1 with rfl | h1
  · simp
  · rw [ite_eq_right h1]
    rcases eq_or_ne n p with rfl | hnp
    · rw [ite_eq_left rfl]
      have hexp := Monoid.exponentType_eq_sum_divisors (M := G) hp.ne_zero
      rw [exponentType_of_pow_prime_eq_one hp hG n, ite_eq_left dvd_rfl,
        hp.divisors, Finset.sum_pair hp.ne_one.symm, Monoid.orderType_one] at hexp
      omega
    · rw [ite_eq_right hnp, Monoid.orderType_def]
      have hemp : Monoid.orderSlice n G = ∅ := by
        ext x; simp only [Monoid.mem_orderSlice_iff, Set.mem_empty_iff_false, iff_false]
        intro hx
        rcases hp.eq_one_or_self_of_dvd (orderOf x) (orderOf_dvd_of_pow_eq_one (hG x)) with
          h | h
        · exact h1 (hx.symm.trans h)
        · exact hnp (hx.symm.trans h)
      rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]

end OrderAndExponentType

section RevolvedExponentType

variable {G : Type*} [Group G] [Finite G]

/-- In any finite group $G$, $r_G(n) \in \mathbb{Q}$ is strictly positive for all $n$. -/
theorem revolvedExponentType_pos (n : ℕ) : 0 < Monoid.revolvedExponentType G n := by
  rw [Monoid.revolvedExponentType_def]
  exact Finset.prod_pos fun d _ ↦ zpow_pos (Nat.cast_pos.mpr (exponentType_pos (n / d))) _

/-- Multiplicativity of `revolvedExponentType` across direct products of groups:
$r_{G_1 \times G_2}(n) = r_{G_1}(n) \cdot r_{G_2}(n)$. -/
theorem revolvedExponentType_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂] (n : ℕ) :
    Monoid.revolvedExponentType (G₁ × G₂) n =
      Monoid.revolvedExponentType G₁ n * Monoid.revolvedExponentType G₂ n := by
  simp only [Monoid.revolvedExponentType_def, Monoid.exponentType_prod, Nat.cast_mul, mul_zpow,
    Finset.prod_mul_distrib]

/-- Multiplicative Möbius inversion for finite groups: for every nonzero $n \in \mathbb{N}$,
$e_G(n) = \prod_{d \mid n} r_G(d)$ in $\mathbb{Q}$. -/
theorem exponentType_eq_prod_revolvedExponentType {n : ℕ} (hn : n ≠ 0) :
    (Monoid.exponentType G n : ℚ) = ∏ d ∈ n.divisors, Monoid.revolvedExponentType G d := by
  have hf : ∀ k : ℕ, 0 < k → Monoid.revolvedExponentType G k ≠ 0 :=
    fun k _ ↦ (revolvedExponentType_pos k).ne'
  have hg : ∀ k : ℕ, 0 < k → (Monoid.exponentType G k : ℚ) ≠ 0 :=
    fun k _ ↦ Nat.cast_ne_zero.mpr (exponentType_pos k).ne'
  have hinv : ∀ k > 0, ∏ x ∈ k.divisorsAntidiagonal,
      (Monoid.exponentType G x.2 : ℚ) ^ ArithmeticFunction.moebius x.1 =
        Monoid.revolvedExponentType G k := fun k _ ↦ by
    rw [Nat.prod_divisorsAntidiagonal (f := fun a b ↦
      (Monoid.exponentType G b : ℚ) ^ ArithmeticFunction.moebius a),
      Monoid.revolvedExponentType_def]
  exact ((ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero hf hg).mpr hinv n
    (Nat.pos_of_ne_zero hn)).symm

private lemma prod_divisors_mul_of_coprime {m k : ℕ} (hcop : Nat.Coprime m k) (f : ℕ → ℚ) :
    ∏ d ∈ (m * k).divisors, f d = ∏ a ∈ m.divisors, ∏ b ∈ k.divisors, f (a * b) := by
  have hbij : (m.divisors ×ˢ k.divisors).image (fun p : ℕ × ℕ ↦ p.1 * p.2) = (m * k).divisors := by
    ext d
    simp only [Finset.mem_image, Finset.mem_product, Nat.mem_divisors, Prod.exists]
    refine ⟨fun ⟨a, b, ⟨⟨ha, hm0⟩, ⟨hb, hk0⟩⟩, hab⟩ ↦
      ⟨hab ▸ mul_dvd_mul ha hb, mul_ne_zero hm0 hk0⟩, fun ⟨hd, hmk0⟩ ↦ ?_⟩
    refine ⟨d.gcd m, d.gcd k, ⟨⟨Nat.gcd_dvd_right d m, left_ne_zero_of_mul hmk0⟩,
      ⟨Nat.gcd_dvd_right d k, right_ne_zero_of_mul hmk0⟩⟩, ?_⟩
    rw [← hcop.gcd_mul, Nat.gcd_eq_left hd]
  rw [← hbij, Finset.prod_image, Finset.prod_product]
  intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
  rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at h₁ h₂
  dsimp only at heq
  exact Prod.ext
    (Nat.dvd_antisymm
      (((hcop.coprime_dvd_left h₁.1.1).coprime_dvd_right h₂.2.1).dvd_of_dvd_mul_right
        (heq ▸ dvd_mul_right a₁ b₁))
      (((hcop.coprime_dvd_left h₂.1.1).coprime_dvd_right h₁.2.1).dvd_of_dvd_mul_right
        (heq.symm ▸ dvd_mul_right a₂ b₂)))
    (Nat.dvd_antisymm
      (((hcop.coprime_dvd_left h₂.1.1).coprime_dvd_right h₁.2.1).symm.dvd_of_dvd_mul_left
        (heq ▸ dvd_mul_left b₁ a₁))
      (((hcop.coprime_dvd_left h₁.1.1).coprime_dvd_right h₂.2.1).symm.dvd_of_dvd_mul_left
        (heq.symm ▸ dvd_mul_left b₂ a₂)))

private lemma prod_zpow_eq_zpow_sum {α : Type*} (s : Finset α) (x : ℚ) (hx : x ≠ 0) (f : α → ℤ) :
    ∏ a ∈ s, x ^ f a = x ^ (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

/-- Coprime-factor collapse of `revolvedExponentType`: if $x^E = 1$ for all $x \in G$,
$k \mid E$, and $\gcd(m, E) = 1$, then $r_G(m k) = r_G(k)$ when $m = 1$ and $1$ otherwise. -/
theorem revolvedExponentType_mul_of_coprime {E k m : ℕ} (hE : ∀ x : G, x ^ E = 1)
    (hk : k ∣ E) (hcop : Nat.Coprime m E) :
    Monoid.revolvedExponentType G (m * k) =
      if m = 1 then Monoid.revolvedExponentType G k else 1 := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  · rw [ite_eq_right hm1]
    by_cases hm0 : m = 0
    · subst hm0; simp
    by_cases hk0 : k = 0
    · subst hk0; simp
    have hcop_mk : Nat.Coprime m k := hcop.coprime_dvd_right hk
    rw [Monoid.revolvedExponentType_def, prod_divisors_mul_of_coprime hcop_mk]
    have hterm : ∀ a ∈ m.divisors, ∀ b ∈ k.divisors,
        (Monoid.exponentType G ((m * k) / (a * b)) : ℚ) ^ ArithmeticFunction.moebius (a * b) =
          ((Monoid.exponentType G (k / b) : ℚ) ^ ArithmeticFunction.moebius b) ^
            ArithmeticFunction.moebius a := fun a ha b hb ↦ by
      have ha_dvd : a ∣ m := (Nat.mem_divisors.mp ha).1
      have hb_dvd : b ∣ k := (Nat.mem_divisors.mp hb).1
      have hcop_ab : Nat.Coprime a b := (hcop_mk.coprime_dvd_left ha_dvd).coprime_dvd_right hb_dvd
      have hcop_ma : Nat.Coprime (m / a) E := hcop.coprime_dvd_left (Nat.div_dvd_of_dvd ha_dvd)
      have hexp_eq : Monoid.exponentType G ((m / a) * (k / b)) = Monoid.exponentType G (k / b) := by
        rw [Monoid.exponentType_eq_gcd_of_forall_pow_eq_one hE ((m / a) * (k / b)),
          Monoid.exponentType_eq_gcd_of_forall_pow_eq_one hE (k / b), hcop_ma.gcd_mul_left_cancel]
      rw [Nat.mul_div_mul_comm ha_dvd hb_dvd, hexp_eq,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ab,
        mul_comm (ArithmeticFunction.moebius a), zpow_mul]
    rw [Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun b hb ↦ hterm a ha b hb,
      Finset.prod_comm]
    refine Finset.prod_eq_one fun b _ ↦ ?_
    rw [prod_zpow_eq_zpow_sum _ _
      (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (exponentType_pos (k / b)).ne')) _]
    have hsum_zero : ∑ a ∈ m.divisors, ArithmeticFunction.moebius a = 0 := by
      have hmz := congr_arg (fun f : ArithmeticFunction ℤ ↦ f m)
        ArithmeticFunction.moebius_mul_coe_zeta
      rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply_ne hm1] at hmz
    rw [hsum_zero, zpow_zero]

/-- Exponent-support theorem for `revolvedExponentType`: if $E \neq 0$, $x^E = 1$ for all
$x \in G$, and $n \nmid E$, then $r_G(n) = 1$. -/
theorem revolvedExponentType_eq_one_of_not_dvd {E n : ℕ} (hE0 : E ≠ 0)
    (hE : ∀ x : G, x ^ E = 1) (hn : ¬ n ∣ E) : Monoid.revolvedExponentType G n = 1 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hnotle : ¬ n.factorization ≤ E.factorization := by
    rwa [Nat.factorization_le_iff_dvd hn0 hE0]
  rw [Finsupp.le_def] at hnotle; push Not at hnotle
  obtain ⟨p, hp_lt⟩ := hnotle
  have hp_pos : 0 < n.factorization p := Nat.zero_le _ |>.trans_lt hp_lt
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸
    Finsupp.mem_support_iff.mpr hp_pos.ne')
  let a : ℕ := n.factorization p; let r : ℕ := ordCompl[p] n
  have ha1 : 1 ≤ a := hp_pos; have hnr : p ^ a * r = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : Nat.Coprime (p ^ a) r := (Nat.coprime_ordCompl hp hn0).pow_left a
  have hr0 : r ≠ 0 := fun h0 ↦ hn0 (by rw [← hnr, h0, mul_zero])
  rw [Monoid.revolvedExponentType_def, ← hnr, prod_divisors_mul_of_coprime hcop, Finset.prod_comm]
  refine Finset.prod_eq_one fun b hb ↦ ?_
  have hb_dvd : b ∣ r := (Nat.mem_divisors.mp hb).1
  have hrb0 : r / b ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hb_dvd)
    (Nat.pos_of_mem_divisors hb)).ne'
  rw [Nat.divisors_prime_pow hp, Finset.prod_map, Finset.prod_range_succ']
  have htail : ∀ k ∈ Finset.range a,
      (Monoid.exponentType G ((p ^ a * r) / (p ^ (k + 1) * b)) : ℚ) ^
          ArithmeticFunction.moebius (p ^ (k + 1) * b) =
        if k = 0 then
          ((Monoid.exponentType G (p ^ a * (r / b)) : ℚ) ^ ArithmeticFunction.moebius b)⁻¹
        else 1 := fun k hk ↦ by
    have hcop_kb : Nat.Coprime (p ^ (k + 1)) b :=
      (hcop.coprime_dvd_left (pow_dvd_pow p (Finset.mem_range.mp hk))).coprime_dvd_right hb_dvd
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_kb,
      ArithmeticFunction.moebius_apply_prime_pow hp (Nat.succ_ne_zero k)]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.zero_add, ↓reduceIte, neg_mul, one_mul, zpow_neg]
      have hdiv : (p ^ a * r) / (p ^ 1 * b) = p ^ (a - 1) * (r / b) := by
        rw [Nat.mul_div_mul_comm (pow_dvd_pow p ha1) hb_dvd, Nat.pow_div ha1 hp.pos]
      have hgcd : (p ^ (a - 1) * (r / b)).gcd E = (p ^ a * (r / b)).gcd E := by
        apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_right hE0) (Nat.gcd_ne_zero_right hE0)
        intro q
        rw [Nat.factorization_gcd (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hrb0) hE0,
          Nat.factorization_gcd (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hrb0) hE0,
          Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hrb0,
          Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hrb0]
        simp only [Finsupp.inf_apply, add_apply, hp.factorization_pow]
        by_cases hqp : q = p
        · subst hqp; simp only [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hqp, Finsupp.single_eq_of_ne hqp]
      rw [hdiv, Monoid.exponentType_eq_gcd_of_forall_pow_eq_one hE (p ^ (a - 1) * (r / b)),
        Monoid.exponentType_eq_gcd_of_forall_pow_eq_one hE (p ^ a * (r / b)), hgcd]
    · simp [hk0]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.prod_congr rfl htail, Finset.prod_ite_eq', ite_eq_left (Finset.mem_range.mpr ha1),
    pow_zero, one_mul, Nat.mul_div_assoc _ hb_dvd]
  exact inv_mul_cancel₀ (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (exponentType_pos _).ne'))

end RevolvedExponentType

end Group

/-! ### 3. Canonical Group Exponent Types -/

namespace Monoid

/-- Exponent type of the finite cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z})$
for $m \neq 0$: $e_{\mathbb{Z}/m\mathbb{Z}}(n) = \gcd(n, m)$. -/
theorem exponentType_multiplicative_zmod (m : ℕ) [NeZero m] (n : ℕ) :
    exponentType (Multiplicative (ZMod m)) n = n.gcd m := by
  have hcyc : IsCyclic (Multiplicative (ZMod m)) := isAddCyclic_additive_iff.mp inferInstance
  have hcard : Nat.card (Multiplicative (ZMod m)) = m := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hpow : ∀ x : Multiplicative (ZMod m), x ^ m = 1 := fun x ↦
    (congrArg (x ^ ·) hcard.symm).trans pow_card_eq_one'
  rw [exponentType_eq_gcd_of_forall_pow_eq_one hpow n, exponentType_def]
  exact (Group.isCyclic_iff_forall_dvd_natCard_powSolSet.mp hcyc) (n.gcd m)
    (hcard.symm ▸ Nat.gcd_dvd_right n m)

end Monoid

namespace DihedralGroup

/-- Exponent type of the finite dihedral group $D_m$ ($m \neq 0$):
$e_{D_m}(n) = \gcd(n, m) + m$ if $n$ is even, and $\gcd(n, m)$ if $n$ is odd. -/
theorem exponentType_eq (m : ℕ) [NeZero m] (n : ℕ) :
    Monoid.exponentType (DihedralGroup m) n = n.gcd m + if Even n then m else 0 := by
  have hr_iff : ∀ i : ZMod m, (r i) ^ n = 1 ↔ (Multiplicative.ofAdd i) ^ n = 1 := fun i ↦ by
    rw [r_pow, ← r_zero, r.injEq, ← ofAdd_nsmul, ← ofAdd_zero, Equiv.apply_eq_iff_eq, nsmul_eq_mul,
      mul_comm]
  have hsr_iff : ∀ i : ZMod m, (sr i) ^ n = 1 ↔ Even n := fun i ↦ by
    rw [← orderOf_dvd_iff_pow_eq_one, orderOf_sr, even_iff_two_dvd]
  let e : Monoid.powSolSet n (DihedralGroup m) ≃
      Monoid.powSolSet n (Multiplicative (ZMod m)) ⊕ { _i : ZMod m // Even n } :=
    ⟨fun | ⟨r i, hi⟩ => Sum.inl ⟨Multiplicative.ofAdd i, (hr_iff i).mp hi⟩
         | ⟨sr i, hi⟩ => Sum.inr ⟨i, (hsr_iff i).mp hi⟩,
     fun | Sum.inl ⟨x, hx⟩ => ⟨r (Multiplicative.toAdd x), (hr_iff _).mpr hx⟩
         | Sum.inr ⟨i, hi⟩ => ⟨sr i, (hsr_iff i).mpr hi⟩,
     fun g ↦ by rcases g with ⟨i | i, hi⟩ <;> rfl,
     fun s ↦ by rcases s with ⟨x, hx⟩ | ⟨i, hi⟩ <;> rfl⟩
  rw [Monoid.exponentType_def, Nat.card_congr e, Nat.card_sum, ← Monoid.exponentType_def,
    Monoid.exponentType_multiplicative_zmod, natCard_subtype_const, Nat.card_zmod]

end DihedralGroup

namespace QuaternionGroup

private lemma a_pow (m : ℕ) (i : ZMod (2 * m)) (n : ℕ) :
    (a i : QuaternionGroup m) ^ n = a (n • i) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, a_mul_a, succ_nsmul]

/-- Exponent type of the finite generalized quaternion (dicyclic) group $Q_{4m}$ ($m \neq 0$):
$e_{Q_{4m}}(n) = \gcd(n, 2m) + 2m$ if $4 \mid n$, and $\gcd(n, 2m)$ otherwise. -/
theorem exponentType_eq (m : ℕ) [NeZero m] (n : ℕ) :
    Monoid.exponentType (QuaternionGroup m) n = n.gcd (2 * m) + if 4 ∣ n then 2 * m else 0 := by
  have ha_iff : ∀ i : ZMod (2 * m),
      (a i : QuaternionGroup m) ^ n = 1 ↔ (Multiplicative.ofAdd i) ^ n = 1 := fun i ↦ by
    rw [a_pow, ← a_zero, a.injEq, ← ofAdd_nsmul, ← ofAdd_zero, Equiv.apply_eq_iff_eq]
  have hxa_iff : ∀ i : ZMod (2 * m), (xa i : QuaternionGroup m) ^ n = 1 ↔ 4 ∣ n := fun i ↦ by
    rw [← orderOf_dvd_iff_pow_eq_one, orderOf_xa]
  let e : Monoid.powSolSet n (QuaternionGroup m) ≃
      Monoid.powSolSet n (Multiplicative (ZMod (2 * m))) ⊕ { _i : ZMod (2 * m) // 4 ∣ n } :=
    ⟨fun | ⟨a i, hi⟩ => Sum.inl ⟨Multiplicative.ofAdd i, (ha_iff i).mp hi⟩
         | ⟨xa i, hi⟩ => Sum.inr ⟨i, (hxa_iff i).mp hi⟩,
     fun | Sum.inl ⟨x, hx⟩ => ⟨a (Multiplicative.toAdd x), (ha_iff _).mpr hx⟩
         | Sum.inr ⟨i, hi⟩ => ⟨xa i, (hxa_iff i).mpr hi⟩,
     fun g ↦ by rcases g with ⟨i | i, hi⟩ <;> rfl,
     fun s ↦ by rcases s with ⟨x, hx⟩ | ⟨i, hi⟩ <;> rfl⟩
  rw [Monoid.exponentType_def, Nat.card_congr e, Nat.card_sum, ← Monoid.exponentType_def,
    Monoid.exponentType_multiplicative_zmod, natCard_subtype_const, Nat.card_zmod]

end QuaternionGroup

/-! ### 4. Semidirect Product Power and Fiberwise Counting Formulas -/

namespace SemidirectProduct

section GeneralPowers

variable {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N}

/-- The right projection of a power in a semidirect product is the power of the right
projection. -/
@[simp]
theorem pow_right (g : N ⋊[φ] H) (n : ℕ) : (g ^ n).right = g.right ^ n := map_pow rightHom g n

/-- An element $g$ of a semidirect product satisfies $g^n = 1$ iff $(g^n)_N = 1$ and
$g_H^n = 1$. -/
theorem pow_eq_one_iff (g : N ⋊[φ] H) (n : ℕ) : g ^ n = 1 ↔ (g ^ n).left = 1 ∧ g.right ^ n = 1 := by
  rw [SemidirectProduct.ext_iff, one_left, one_right, pow_right]

/-- If $g_H \in \ker \varphi$, then powers are computed componentwise: $g^n = (g_N^n, g_H^n)$. -/
theorem pow_of_mem_ker {g : N ⋊[φ] H} (hg : g.right ∈ φ.ker) (n : ℕ) :
    g ^ n = ⟨g.left ^ n, g.right ^ n⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    refine SemidirectProduct.ext ?_ (by simp only [mul_right, pow_succ])
    simp only [mul_left, map_pow, MonoidHom.mem_ker.mp hg, one_pow, MulAut.one_apply, pow_succ]

/-- Fiberwise decomposition of the exponent type of a semidirect product over the right factor:
$e_{N \rtimes_\varphi H}(n) = \sum_{h \in H} |\{x \in N \mid (x, h)^n = 1\}|$. -/
theorem exponentType_eq_sum_fibers [Finite N] [Fintype H] (n : ℕ) :
    Monoid.exponentType (N ⋊[φ] H) n =
      ∑ h : H, Nat.card {x : N // (⟨x, h⟩ : N ⋊[φ] H) ^ n = 1} := by
  classical
  let _ := Fintype.ofFinite N
  let e : Monoid.powSolSet n (N ⋊[φ] H) ≃ Σ h : H, {x : N // (⟨x, h⟩ : N ⋊[φ] H) ^ n = 1} :=
    ⟨fun g ↦ ⟨g.val.right, ⟨g.val.left, g.property⟩⟩, fun p ↦ ⟨⟨p.2.val, p.1⟩, p.2.property⟩,
      fun g ↦ by rcases g with ⟨⟨x, h⟩, hg⟩; rfl, fun p ↦ by rcases p with ⟨h, ⟨x, hx⟩⟩; rfl⟩
  rw [Monoid.exponentType_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card]

end GeneralPowers

section InvolutionAndSignActions

private lemma eq_one_or_ofAdd_one_zmod_two (u : Multiplicative (ZMod 2)) :
    u = 1 ∨ u = Multiplicative.ofAdd 1 := by
  have h : Multiplicative.toAdd u = 0 ∨ Multiplicative.toAdd u = 1 := by
    generalize Multiplicative.toAdd u = a; fin_cases a <;> first | left; rfl | right; rfl
  rcases h with h | h
  · left; exact Multiplicative.toAdd.injective (by simpa using h)
  · right; exact Multiplicative.toAdd.injective (by simpa using h)

private lemma sq_eq_one_zmod_two (u : Multiplicative (ZMod 2)) : u ^ 2 = 1 := by
  rcases eq_one_or_ofAdd_one_zmod_two u with rfl | rfl <;> decide

private lemma card_filter_eq_natCard {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = Nat.card {x : α // p x} := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩,
    fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩, fun _ ↦ rfl, fun _ ↦
        rfl⟩

section Involution

variable {N H : Type*} [Group N] [Group H]
  (χ : H →* Multiplicative (ZMod 2)) (σ : MulAut N) (hσ : σ ^ 2 = 1)

/-- Action of $H$ on $N$ via a quadratic character $\chi : H \to \mathrm{Multiplicative}(
\mathbb{Z}/2\mathbb{Z})$ and an involutive automorphism $\sigma \in \mathrm{Aut}(N)$
($\sigma^2 = 1$). -/
def involutionAction : H →* MulAut N where
  toFun h := if χ h = 1 then 1 else σ
  map_one' := by simp
  map_mul' h₁ h₂ := by
    rw [map_mul]
    rcases eq_one_or_ofAdd_one_zmod_two (χ h₁) with h1 | h1 <;>
      rcases eq_one_or_ofAdd_one_zmod_two (χ h₂) with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · have hmul : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        decide
      have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
      simp [h1, h2, hmul, hne, ← sq, hσ]

/-- Definitional expansion of `SemidirectProduct.involutionAction`. -/
theorem involutionAction_def (h : H) :
    involutionAction χ σ hσ h = if χ h = 1 then 1 else σ := rfl

@[simp]
theorem involutionAction_apply_of_eq_one {h : H} (hh : χ h = 1) :
    involutionAction χ σ hσ h = 1 := ite_eq_left hh

@[simp]
theorem involutionAction_apply_of_ne_one {h : H} (hh : χ h ≠ 1) :
    involutionAction χ σ hσ h = σ := ite_eq_right hh

/-- Even-power left coordinate under an involution action: for $\chi(h) \neq 1$,
$((x, h)^{2k})_N = (x \cdot \sigma(x))^k$. -/
theorem pow_involutionAction_even (x : N) {h : H} (hh : χ h ≠ 1) (k : ℕ) :
    ((⟨x, h⟩ : N ⋊[involutionAction χ σ hσ] H) ^ (2 * k)).left = (x * σ x) ^ k := by
  have hsq : (⟨x, h⟩ : N ⋊[involutionAction χ σ hσ] H) ^ 2 = ⟨x * σ x, h ^ 2⟩ := by
    rw [sq]; exact SemidirectProduct.ext (by simp [hh]) (by simp [sq])
  have hker : (⟨x * σ x, h ^ 2⟩ : N ⋊[involutionAction χ σ hσ] H).right ∈
      (involutionAction χ σ hσ).ker :=
    MonoidHom.mem_ker.mpr (involutionAction_apply_of_eq_one χ σ hσ
      (by rw [map_pow]; exact sq_eq_one_zmod_two (χ h)))
  rw [pow_mul, hsq, pow_of_mem_ker hker]

/-- Odd-power left coordinate under an involution action: for $\chi(h) \neq 1$,
$((x, h)^{2k+1})_N = (x \cdot \sigma(x))^k \cdot x$. -/
theorem pow_involutionAction_odd (x : N) {h : H} (hh : χ h ≠ 1) (k : ℕ) :
    ((⟨x, h⟩ : N ⋊[involutionAction χ σ hσ] H) ^ (2 * k + 1)).left = (x * σ x) ^ k * x := by
  rw [pow_succ, mul_left, pow_involutionAction_even χ σ hσ x hh k, pow_right,
    involutionAction_apply_of_eq_one χ σ hσ
      (by rw [map_pow, pow_mul, sq_eq_one_zmod_two, one_pow]), MulAut.one_apply]

end Involution

section SignInv

variable {N H : Type*} [CommGroup N] [Group H] (χ : H →* Multiplicative (ZMod 2))

/-- Sign-inversion action of $H$ on an abelian group $N$ via a quadratic character
$\chi : H \to \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$, acting by $x \mapsto x^{-1}$
whenever $\chi(h) \neq 1$. -/
def signInvAction : H →* MulAut N :=
  involutionAction χ (MulEquiv.inv N) (by ext (x : N); simp [sq])

/-- Definitional expansion of `SemidirectProduct.signInvAction`. -/
theorem signInvAction_def (h : H) :
    signInvAction (N := N) χ h = if χ h = 1 then 1 else MulEquiv.inv N := rfl

@[simp]
theorem signInvAction_apply_of_eq_one {h : H} (hh : χ h = 1) :
    signInvAction (N := N) χ h = 1 := involutionAction_apply_of_eq_one χ (MulEquiv.inv N) _ hh

@[simp]
theorem signInvAction_apply_of_ne_one {h : H} (hh : χ h ≠ 1) :
    signInvAction (N := N) χ h = MulEquiv.inv N :=
  involutionAction_apply_of_ne_one χ (MulEquiv.inv N) _ hh

/-- Explicit exponent-type formula for a sign-inversion semidirect product
$N \rtimes_{\mathrm{signInvAction}\,\chi} H$ of finite groups ($N$ abelian). -/
theorem exponentType_signInvAction [Finite N] [Finite H] (n : ℕ) :
    Monoid.exponentType (N ⋊[signInvAction χ] H) n =
      Monoid.exponentType N n * Nat.card {h : H // h ∈ Monoid.powSolSet n H ∧ χ h = 1} +
      Nat.card N * Nat.card {h : H // h ∈ Monoid.powSolSet n H ∧ χ h ≠ 1} := by
  classical
  let _ := Fintype.ofFinite N; let _ := Fintype.ofFinite H
  rw [exponentType_eq_sum_fibers,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h : H ↦ h ^ n = 1)]
  have hzero : ∑ h ∈ Finset.univ.filter fun h : H ↦ ¬ h ^ n = 1,
      Nat.card {x : N // (⟨x, h⟩ : N ⋊[signInvAction χ] H) ^ n = 1} = 0 :=
    Finset.sum_eq_zero fun h hh ↦ by
      have : IsEmpty {x : N // (⟨x, h⟩ : N ⋊[signInvAction χ] H) ^ n = 1} :=
        ⟨fun x ↦ (Finset.mem_filter.mp hh).2 ((pow_eq_one_iff ⟨x.val, h⟩ n).mp x.property).2⟩
      exact Nat.card_of_isEmpty
  rw [hzero, add_zero, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun h : H ↦ h ^ n = 1) (fun h : H ↦ χ h = 1)]
  simp only [Finset.filter_filter]
  congr 1
  · have hfib1 : ∀ h ∈ Finset.univ.filter fun h : H ↦ h ^ n = 1 ∧ χ h = 1,
        Nat.card {x : N // (⟨x, h⟩ : N ⋊[signInvAction χ] H) ^ n = 1} =
          Monoid.exponentType N n := fun h hh ↦ by
      obtain ⟨hn_h, hχ⟩ := (Finset.mem_filter.mp hh).2
      have hker : ∀ x : N, (⟨x, h⟩ : N ⋊[signInvAction χ] H).right ∈ (signInvAction χ).ker :=
        fun _ ↦ MonoidHom.mem_ker.mpr (signInvAction_apply_of_eq_one (N := N) χ hχ)
      rw [Monoid.exponentType_def]
      exact Nat.card_congr
        ⟨fun x ↦ ⟨x.val, by
            have hx := ((pow_eq_one_iff ⟨x.val, h⟩ n).mp x.property).1
            rwa [pow_of_mem_ker (hker x.val)] at hx⟩,
          fun x ↦ ⟨x.val, by rw [pow_of_mem_ker
              (hker x.val)]; exact SemidirectProduct.ext x.property hn_h⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Finset.sum_congr rfl hfib1, Finset.sum_const, smul_eq_mul, mul_comm, card_filter_eq_natCard]
    rfl
  · have hfib2 : ∀ h ∈ Finset.univ.filter fun h : H ↦ h ^ n = 1 ∧ χ h ≠ 1,
        Nat.card {x : N // (⟨x, h⟩ : N ⋊[signInvAction χ] H) ^ n = 1} = Nat.card N :=
      fun h hh ↦ by
        obtain ⟨hn_h, hχ⟩ := (Finset.mem_filter.mp hh).2
        have heven : Even n := by
          have hpow1 : (χ h) ^ n = 1 := by rw [← map_pow, hn_h, map_one]
          rw [(eq_one_or_ofAdd_one_zmod_two (χ h)).resolve_left hχ, ← ofAdd_nsmul, ← ofAdd_zero,
            Equiv.apply_eq_iff_eq, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hpow1
          exact even_iff_two_dvd.mpr hpow1
        obtain ⟨k, rfl⟩ := heven
        have hleft : ∀ x : N, ((⟨x, h⟩ : N ⋊[signInvAction χ] H) ^ (k + k)).left = 1 := fun x ↦ by
          rw [← two_mul, signInvAction, pow_involutionAction_even χ (MulEquiv.inv N) _ x hχ k]
          simp
        exact Nat.card_congr ⟨Subtype.val,
          fun x ↦ ⟨x, (pow_eq_one_iff _ _).mpr ⟨hleft x, hn_h⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm, card_filter_eq_natCard]
    rfl

end SignInv

end InvolutionAndSignActions

section OrderThreeAction

private lemma eq_one_or_ofAdd_one_or_two_zmod_three (u : Multiplicative (ZMod 3)) :
    u = 1 ∨ u = Multiplicative.ofAdd 1 ∨ u = Multiplicative.ofAdd 2 := by
  have h : Multiplicative.toAdd u = 0 ∨ Multiplicative.toAdd u = 1 ∨
      Multiplicative.toAdd u = 2 := by
    generalize Multiplicative.toAdd u = a
    fin_cases a <;> first | left; rfl | right; left; rfl | right; right; rfl
  rcases h with h | h | h
  · left; exact Multiplicative.toAdd.injective (by simpa using h)
  · right; left; exact Multiplicative.toAdd.injective (by simpa using h)
  · right; right; exact Multiplicative.toAdd.injective (by simpa using h)

private lemma cube_eq_one_zmod_three (u : Multiplicative (ZMod 3)) : u ^ 3 = 1 := by
  rcases eq_one_or_ofAdd_one_or_two_zmod_three u with rfl | rfl | rfl <;> decide

variable {N H : Type*} [Group N] [Group H]
  (χ : H →* Multiplicative (ZMod 3)) (σ : MulAut N) (hσ : σ ^ 3 = 1)

/-- Action of $H$ on $N$ via a cubic character $\chi : H \to \mathrm{Multiplicative}(
\mathbb{Z}/3\mathbb{Z})$ and an order-dividing-$3$ automorphism $\sigma \in \mathrm{Aut}(N)$
($\sigma^3 = 1$). -/
def orderThreeAction : H →* MulAut N where
  toFun h := σ ^ (Multiplicative.toAdd (χ h)).val
  map_one' := by simp
  map_mul' h₁ h₂ := by
    rw [map_mul, toAdd_mul, ZMod.val_add, ← pow_add]
    conv_rhs =>
      rw [← Nat.div_add_mod ((Multiplicative.toAdd (χ h₁)).val +
        (Multiplicative.toAdd (χ h₂)).val) 3]
    rw [pow_add, pow_mul, hσ, one_pow, one_mul]

/-- Definitional expansion of `SemidirectProduct.orderThreeAction`. -/
theorem orderThreeAction_def (h : H) :
    orderThreeAction χ σ hσ h = σ ^ (Multiplicative.toAdd (χ h)).val := rfl

@[simp]
theorem orderThreeAction_apply_of_eq_one {h : H} (hh : χ h = 1) :
    orderThreeAction χ σ hσ h = 1 := by simp [orderThreeAction_def, hh]

@[simp]
theorem orderThreeAction_apply_of_eq_ofAdd_one {h : H} (hh : χ h = Multiplicative.ofAdd 1) :
    orderThreeAction χ σ hσ h = σ := by
  rw [orderThreeAction_def, hh, toAdd_ofAdd, (by decide : ZMod.val (1 : ZMod 3) = 1), pow_one]

@[simp]
theorem orderThreeAction_apply_of_eq_ofAdd_two {h : H} (hh : χ h = Multiplicative.ofAdd 2) :
    orderThreeAction χ σ hσ h = σ ^ 2 := by
  rw [orderThreeAction_def, hh, toAdd_ofAdd, (by decide : ZMod.val (2 : ZMod 3) = 2)]

private lemma orderThreeAction_cube (hnorm : ∀ y : N, y * σ y * (σ ^ 2) y = 1) (x : N)
    {h : H} (hh : χ h ≠ 1) :
    (⟨x, h⟩ : N ⋊[orderThreeAction χ σ hσ] H) ^ 3 = ⟨1, h ^ 3⟩ := by
  have hrev : x * (σ ^ 2) x * σ x = 1 := by
    have hinv := hnorm x⁻¹
    rw [map_inv, map_inv] at hinv
    have h1 : (σ ^ 2) x * σ x * x = 1 :=
      inv_eq_one.mp (by simpa [mul_inv_rev, mul_assoc] using hinv)
    simpa [mul_assoc] using congr_arg (fun z ↦ x * z * x⁻¹) h1
  ext
  · rw [pow_succ, pow_succ, pow_one, mul_left, mul_left, mul_right]
    rcases (eq_one_or_ofAdd_one_or_two_zmod_three (χ h)).resolve_left hh with h1 | h2
    · have hsq : χ (h * h) = Multiplicative.ofAdd 2 := by rw [map_mul, h1]; decide
      rw [orderThreeAction_apply_of_eq_ofAdd_one χ σ hσ h1,
        orderThreeAction_apply_of_eq_ofAdd_two χ σ hσ hsq]
      exact hnorm x
    · have hsq : χ (h * h) = Multiplicative.ofAdd 1 := by rw [map_mul, h2]; decide
      rw [orderThreeAction_apply_of_eq_ofAdd_two χ σ hσ h2,
        orderThreeAction_apply_of_eq_ofAdd_one χ σ hσ hsq]
      exact hrev
  · exact pow_right ⟨x, h⟩ 3

private lemma pow_orderThreeAction_left_mod (hnorm : ∀ y : N, y * σ y * (σ ^ 2) y = 1) (x : N)
    {h : H} (hh : χ h ≠ 1) (n : ℕ) :
    ((⟨x, h⟩ : N ⋊[orderThreeAction χ σ hσ] H) ^ n).left =
      ((⟨x, h⟩ : N ⋊[orderThreeAction χ σ hσ] H) ^ (n % 3)).left := by
  have hker : (⟨1, h ^ 3⟩ : N ⋊[orderThreeAction χ σ hσ] H).right ∈
      (orderThreeAction χ σ hσ).ker :=
    MonoidHom.mem_ker.mpr (orderThreeAction_apply_of_eq_one χ σ hσ
      (by rw [map_pow]; exact cube_eq_one_zmod_three (χ h)))
  have h3k : (⟨x, h⟩ : N ⋊[orderThreeAction χ σ hσ] H) ^ (3 * (n / 3)) =
      ⟨1, (h ^ 3) ^ (n / 3)⟩ := by
    rw [pow_mul, orderThreeAction_cube χ σ hσ hnorm x hh, pow_of_mem_ker hker, one_pow]
  conv_lhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, h3k, mul_left, orderThreeAction_apply_of_eq_one χ σ hσ
    (by rw [map_pow, map_pow, cube_eq_one_zmod_three, one_pow]), MulAut.one_apply, one_mul]

/-- Under a norm-trivial order-$3$ semidirect action, if $\chi(h) \neq 1$ and $3 \mid n$, then
$((x, h)^n)_N = 1$. -/
theorem pow_orderThreeAction_left_of_dvd (hnorm : ∀ y : N, y * σ y * (σ ^ 2) y = 1) (x : N)
    {h : H} (hh : χ h ≠ 1) {n : ℕ} (hn : 3 ∣ n) :
    ((⟨x, h⟩ : N ⋊[orderThreeAction χ σ hσ] H) ^ n).left = 1 := by
  rw [pow_orderThreeAction_left_mod χ σ hσ hnorm x hh n, Nat.mod_eq_zero_of_dvd hn, pow_zero,
    one_left]

/-- Under a norm-trivial order-$3$ semidirect action, if $\chi(h) \neq 1$ and $n \equiv 1 \pmod 3$,
then $((x, h)^n)_N = x$. -/
theorem pow_orderThreeAction_left_of_mod_eq_one (hnorm : ∀ y : N, y * σ y * (σ ^ 2) y = 1) (x : N)
    {h : H} (hh : χ h ≠ 1) {n : ℕ} (hn : n % 3 = 1) :
    ((⟨x, h⟩ : N ⋊[orderThreeAction χ σ hσ] H) ^ n).left = x := by
  rw [pow_orderThreeAction_left_mod χ σ hσ hnorm x hh n, hn, pow_one]

/-- Under a norm-trivial order-$3$ semidirect action, if $\chi(h) \neq 1$ and $n \equiv 2 \pmod 3$,
then $((x, h)^n)_N = x \cdot \varphi(h)(x)$. -/
theorem pow_orderThreeAction_left_of_mod_eq_two (hnorm : ∀ y : N, y * σ y * (σ ^ 2) y = 1) (x : N)
    {h : H} (hh : χ h ≠ 1) {n : ℕ} (hn : n % 3 = 2) :
    ((⟨x, h⟩ : N ⋊[orderThreeAction χ σ hσ] H) ^ n).left =
      x * orderThreeAction χ σ hσ h x := by
  rw [pow_orderThreeAction_left_mod χ σ hσ hnorm x hh n, hn, sq, mul_left]

end OrderThreeAction

end SemidirectProduct

/-! ### 5. Concrete Separation and Prime-Exponent Witnesses -/

namespace Group

private lemma orderType_two_eq (G : Type*) [Group G] [Finite G] :
    Monoid.orderType G 2 = Monoid.exponentType G 2 - 1 := by
  have h := Monoid.exponentType_eq_sum_divisors (M := G) (by decide : 2 ≠ 0)
  rw [(by decide : Nat.divisors 2 = {1, 2}), Finset.sum_pair (by decide), Monoid.orderType_one] at h
  omega

private lemma orderType_four_eq (G : Type*) [Group G] [Finite G] :
    Monoid.orderType G 4 = Monoid.exponentType G 4 - Monoid.exponentType G 2 := by
  have h4 := Monoid.exponentType_eq_sum_divisors (M := G) (by decide : 4 ≠ 0)
  have h2 := Monoid.exponentType_eq_sum_divisors (M := G) (by decide : 2 ≠ 0)
  rw [(by decide : Nat.divisors 4 = {1, 2, 4})] at h4
  rw [(by decide : Nat.divisors 2 = {1, 2}), Finset.sum_pair (by decide)] at h2
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton] at h4
  omega

private lemma revolvedExponentType_prime_eq (G : Type*) [Group G] {p : ℕ} (hp : p.Prime) :
    Monoid.revolvedExponentType G p = (Monoid.exponentType G p : ℚ) := by
  rw [Monoid.revolvedExponentType_def, hp.divisors, Finset.prod_pair hp.ne_one.symm]
  simp [ArithmeticFunction.moebius_apply_prime hp, Nat.div_self hp.pos]

/-- Concrete separation witness comparing $\mathbb{Z}/6\mathbb{Z}$ and $D_3$: both have order $6$
and identical exponent types at $1, 3, 6$, while $o_{\mathbb{Z}/6\mathbb{Z}}(2) = 1 \neq 3 =
o_{D_3}(2)$ and $r_{\mathbb{Z}/6\mathbb{Z}}(2) = 2 \neq 4 = r_{D_3}(2)$. -/
theorem orderType_witness_zmod_six_vs_dihedral_three :
    Nat.card (Multiplicative (ZMod 6)) = 6 ∧ Nat.card (DihedralGroup 3) = 6 ∧
    Monoid.exponentType (Multiplicative (ZMod 6)) 3 = Monoid.exponentType (DihedralGroup 3) 3 ∧
    Monoid.exponentType (Multiplicative (ZMod 6)) 6 = Monoid.exponentType (DihedralGroup 3) 6 ∧
    Monoid.orderType (Multiplicative (ZMod 6)) 2 = 1 ∧
    Monoid.orderType (DihedralGroup 3) 2 = 3 ∧
    Monoid.revolvedExponentType (Multiplicative (ZMod 6)) 2 = 2 ∧
    Monoid.revolvedExponentType (DihedralGroup 3) 2 = 4 := by
  have hC2 : Monoid.exponentType (Multiplicative (ZMod 6)) 2 = 2 := by
    rw [Monoid.exponentType_multiplicative_zmod]; decide
  have hD2 : Monoid.exponentType (DihedralGroup 3) 2 = 4 := by
    rw [DihedralGroup.exponentType_eq]; decide
  exact ⟨by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod], DihedralGroup.nat_card,
    by rw [Monoid.exponentType_multiplicative_zmod, DihedralGroup.exponentType_eq]; decide,
    by rw [Monoid.exponentType_multiplicative_zmod, DihedralGroup.exponentType_eq]; decide,
    by rw [orderType_two_eq, hC2], by rw [orderType_two_eq, hD2],
    by rw [revolvedExponentType_prime_eq _ Nat.prime_two, hC2]; norm_num,
    by rw [revolvedExponentType_prime_eq _ Nat.prime_two, hD2]; norm_num⟩

/-- Concrete prime-exponent witness comparing $C_3$ and $C_3^2$: both satisfy $x^3 = 1$, with
$o_{C_3}(3) = 2$, $o_{C_3^2}(3) = 8$, $r_{C_3^2}(3) = 9$, and $r_{C_3^2}(2) = 1$. -/
theorem orderType_witness_elemAbelian_three :
    Monoid.orderType (Multiplicative (ZMod 3)) 3 = 2 ∧
    Monoid.orderType (Fin 2 → Multiplicative (ZMod 3)) 3 = 8 ∧
    Monoid.exponentType (Fin 2 → Multiplicative (ZMod 3)) 3 = 9 ∧
    Monoid.revolvedExponentType (Fin 2 → Multiplicative (ZMod 3)) 3 = 9 ∧
    Monoid.revolvedExponentType (Fin 2 → Multiplicative (ZMod 3)) 2 = 1 := by
  have hcard1 : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hpow1 : ∀ x : Multiplicative (ZMod 3), x ^ 3 = 1 := fun x ↦
    (congrArg (x ^ ·) hcard1.symm).trans pow_card_eq_one'
  have hpow2 : ∀ f : Fin 2 → Multiplicative (ZMod 3), f ^ 3 = 1 := fun f ↦ by
    ext i; exact hpow1 (f i)
  have hcard2 : Nat.card (Fin 2 → Multiplicative (ZMod 3)) = 9 := by
    rw [Nat.card_fun, hcard1, Nat.card_fin]; decide
  have he3 : Monoid.exponentType (Fin 2 → Multiplicative (ZMod 3)) 3 = 9 := by
    rw [Monoid.exponentType_fun, Monoid.exponentType_multiplicative_zmod]; decide
  exact ⟨by rw [orderType_of_pow_prime_eq_one Nat.prime_three hpow1 3, hcard1]; decide,
    by rw [orderType_of_pow_prime_eq_one Nat.prime_three hpow2 3, hcard2]; decide, he3,
    by rw [revolvedExponentType_prime_eq _ Nat.prime_three, he3]; norm_num,
    revolvedExponentType_eq_one_of_not_dvd (by decide) hpow2 (by decide)⟩

/-- Concrete order-$8$, exponent-$4$ witness separating $Q_8$ and $D_4$: both have order $8$ and
exponent $4$, yet $o_{Q_8}(2) = 1$, $o_{Q_8}(4) = 6$, whereas $o_{D_4}(2) = 5$, $o_{D_4}(4) = 2$. -/
theorem orderType_witness_quaternion_two_vs_dihedral_four :
    Monoid.exponentType (QuaternionGroup 2) 2 = 2 ∧ Monoid.exponentType (DihedralGroup 4) 2 = 6 ∧
    Monoid.orderType (QuaternionGroup 2) 2 = 1 ∧ Monoid.orderType (QuaternionGroup 2) 4 = 6 ∧
    Monoid.orderType (DihedralGroup 4) 2 = 5 ∧ Monoid.orderType (DihedralGroup 4) 4 = 2 := by
  have hQ2 : Monoid.exponentType (QuaternionGroup 2) 2 = 2 := by
    rw [QuaternionGroup.exponentType_eq]; decide
  have hQ4 : Monoid.exponentType (QuaternionGroup 2) 4 = 8 := by
    rw [QuaternionGroup.exponentType_eq]; decide
  have hD2 : Monoid.exponentType (DihedralGroup 4) 2 = 6 := by
    rw [DihedralGroup.exponentType_eq]; decide
  have hD4 : Monoid.exponentType (DihedralGroup 4) 4 = 8 := by
    rw [DihedralGroup.exponentType_eq]; decide
  exact ⟨hQ2, hD2, by rw [orderType_two_eq, hQ2], by rw [orderType_four_eq, hQ4, hQ2],
    by rw [orderType_two_eq, hD2], by rw [orderType_four_eq, hD4, hD2]⟩

end Group
