module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import TauCeti.GroupTheory.OrderOfElement.PPart

/-!
# Power-Solution Loci, Exact-Order Slices, Frobenius's Theorem, and Sharp Cyclicity Criteria

This module formalizes power-solution loci $S_n(M) = \{x \in M \mid x^n = 1\}$ and exact-order
slices $\Omega_d(M) = \{x \in M \mid \mathrm{ord}(x) = d\}$ in monoids and groups, divisor-slice
decompositions, central coprime quotient descent, Euler totient divisibility of finite exact-order
slices, Frobenius's 1895 divisibility theorem ($n \mid |S_n(G)|$ whenever $n \mid |G|$, and
$\gcd(n, |G|) \mid |S_n(G)|$ unconditionally), and the resulting extremal lower bounds and sharp
cyclicity characterizations on finite groups.

## Main declarations

- **Power-solution loci and exact-order slices (`Monoid`, `MulEquiv`)**:
  - `Monoid.powSolSet`, `Monoid.powSolSet_def`, `Monoid.mem_powSolSet_iff`,
    `Monoid.powSolSet_zero`, `Monoid.powSolSet_one`, `Monoid.natCard_powSolSet_zero`,
    `Monoid.natCard_powSolSet_one`, `Monoid.natCard_powSolSet_pos`.
  - `Monoid.orderSlice`, `Monoid.orderSlice_def`, `Monoid.mem_orderSlice_iff`,
    `Monoid.orderSlice_one`, `Monoid.natCard_orderSlice_one`.
  - `MulEquiv.image_powSolSet`, `MulEquiv.image_orderSlice`, `MulEquiv.powSolSetEquiv`,
    `MulEquiv.orderSliceEquiv`, `MulEquiv.natCard_powSolSet_eq`, `MulEquiv.natCard_orderSlice_eq`.
  - `Monoid.powSolSet_prod`, `Monoid.natCard_powSolSet_prod`.
  - `Monoid.powSolSet_eq_biUnion_orderSlice`, `Monoid.pairwiseDisjoint_orderSlice`,
    `Monoid.natCard_powSolSet_eq_sum_divisors`.
- **Central coprime quotient descent and totient divisibility (`Group`)**:
  - `Group.bijOn_mk_powSolSet_of_le_center_of_coprime`,
    `Group.powSolSetQuotientEquivOfLeCenterOfCoprime`,
    `Group.natCard_powSolSet_quotient_of_le_center_of_coprime`.
  - `Group.natCard_orderSlice_zero_of_finite`,
    `Group.totient_dvd_natCard_orderSlice`, `Group.totient_dvd_natCard_orderSlice_of_finite`.
- **Frobenius's 1895 solution-count theorem (`Group`)**:
  - `Group.dvd_natCard_powSolSet`, `Group.gcd_natCard_dvd_natCard_powSolSet`.
- **Extremal Frobenius inequality, cyclicity criterion, and witnesses (`Group`)**:
  - `Group.le_natCard_powSolSet`, `Group.isCyclic_iff_forall_dvd_natCard_powSolSet`,
    `Group.isCyclic_iff_forall_dvd_natCard_powSolSet_le`,
    `Group.isCyclic_iff_forall_dvd_natCard_orderSlice_eq_totient`,
    `Group.isCyclic_iff_forall_dvd_natCard_orderSlice_le_totient`,
    `Group.exists_dvd_two_mul_le_natCard_powSolSet_of_not_isCyclic`,
    `Group.natCard_subgroup_eq_prime_modEq_one`.
  - `Group.natCard_powSolSet_perm_fin_three`, `Group.natCard_powSolSet_multiplicative_zmod_six`,
    `Group.natCard_subgroup_eq_two_perm_fin_three_modEq`.

## References

* Marius Tărnăuceanu, *A new Menon-type identity derived from group actions*, arXiv:2105.12241
  (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

/-! ### 1. Power-Solution Loci and Exact-Order Slices in Monoids -/

namespace Monoid

/-- The $n$-th power-solution locus $S_n(M) = \{x \in M \mid x^n = 1\}$ of a monoid $M$. -/
@[expose] def powSolSet (n : ℕ) (M : Type*) [Monoid M] : Set M := {x : M | x ^ n = 1}

/-- Definitional expansion of `Monoid.powSolSet`. -/
theorem powSolSet_def (n : ℕ) (M : Type*) [Monoid M] : powSolSet n M = {x : M | x ^ n = 1} := rfl

/-- An element $x \in M$ lies in `Monoid.powSolSet n M` if and only if $x^n = 1$. -/
@[simp, grind =]
theorem mem_powSolSet_iff {M : Type*} [Monoid M] {n : ℕ} {x : M} :
    x ∈ powSolSet n M ↔ x ^ n = 1 := Iff.rfl

/-- The exact-order-$d$ slice $\Omega_d(M) = \{x \in M \mid \mathrm{ord}(x) = d\}$ of a
monoid $M$. -/
@[expose] def orderSlice (d : ℕ) (M : Type*) [Monoid M] : Set M := {x : M | orderOf x = d}

/-- Definitional expansion of `Monoid.orderSlice`. -/
theorem orderSlice_def (d : ℕ) (M : Type*) [Monoid M] : orderSlice d M = {x : M | orderOf x = d} :=
  rfl

/-- An element $x \in M$ lies in `Monoid.orderSlice d M` if and only if `orderOf x = d`. -/
@[simp, grind =]
theorem mem_orderSlice_iff {M : Type*} [Monoid M] {d : ℕ} {x : M} :
    x ∈ orderSlice d M ↔ orderOf x = d := Iff.rfl

/-- The $0$-th power-solution locus of any monoid $M$ is the whole carrier: $S_0(M) = M$. -/
@[simp]
theorem powSolSet_zero (M : Type*) [Monoid M] : powSolSet 0 M = Set.univ := by ext; simp

/-- The $1$-st power-solution locus of any monoid $M$ is $\{1\}$. -/
@[simp]
theorem powSolSet_one (M : Type*) [Monoid M] : powSolSet 1 M = {1} := by ext; simp

/-- The exact-order-$1$ slice of any monoid $M$ is $\{1\}$. -/
@[simp]
theorem orderSlice_one (M : Type*) [Monoid M] : orderSlice 1 M = {1} := by ext; simp

/-- In any monoid $M$, $|S_0(M)| = |M|$. -/
theorem natCard_powSolSet_zero (M : Type*) [Monoid M] :
    Nat.card (powSolSet 0 M) = Nat.card M := by
  rw [powSolSet_zero, Nat.card_coe_set_eq, Set.ncard_univ]

/-- In any monoid $M$, $|S_1(M)| = 1$. -/
theorem natCard_powSolSet_one (M : Type*) [Monoid M] :
    Nat.card (powSolSet 1 M) = 1 := by
  rw [powSolSet_one, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- In any monoid $M$, $|\Omega_1(M)| = 1$. -/
theorem natCard_orderSlice_one (M : Type*) [Monoid M] :
    Nat.card (orderSlice 1 M) = 1 := by
  rw [orderSlice_one, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- In any finite monoid $M$, $|S_n(M)| > 0$ for all $n \in \mathbb{N}$ since $1 \in S_n(M)$. -/
theorem natCard_powSolSet_pos {M : Type*} [Monoid M] [Finite M] (n : ℕ) :
    0 < Nat.card (powSolSet n M) := by
  have : Nonempty (powSolSet n M) := ⟨⟨1, by simp⟩⟩
  exact Nat.card_pos

/-- On a direct product of monoids, $S_n(M_1 \times M_2) = S_n(M_1) \times S_n(M_2)$. -/
theorem powSolSet_prod (n : ℕ) (M₁ M₂ : Type*) [Monoid M₁] [Monoid M₂] :
    powSolSet n (M₁ × M₂) = powSolSet n M₁ ×ˢ powSolSet n M₂ := by
  ext ⟨x₁, x₂⟩; simp [Prod.ext_iff]

/-- Multiplicativity of `Nat.card` for power-solution loci across direct products:
$|S_n(M_1 \times M_2)| = |S_n(M_1)| \cdot |S_n(M_2)|$. -/
theorem natCard_powSolSet_prod (n : ℕ) (M₁ M₂ : Type*) [Monoid M₁] [Monoid M₂] :
    Nat.card (powSolSet n (M₁ × M₂)) =
      Nat.card (powSolSet n M₁) * Nat.card (powSolSet n M₂) := by
  rw [powSolSet_prod, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.Set.prod (powSolSet n M₁) (powSolSet n M₂))

/-- For every nonzero $n \in \mathbb{N}$, the power-solution locus $S_n(M)$ decomposes as the
union of the exact-order slices $\Omega_d(M)$ over the positive divisors $d \mid n$. -/
theorem powSolSet_eq_biUnion_orderSlice {M : Type*} [Monoid M] {n : ℕ} (hn : n ≠ 0) :
    powSolSet n M = ⋃ d ∈ n.divisors, orderSlice d M := by
  ext x
  simp only [mem_powSolSet_iff, Set.mem_iUnion, Nat.mem_divisors, mem_orderSlice_iff]
  exact ⟨fun hx ↦ ⟨orderOf x, ⟨orderOf_dvd_of_pow_eq_one hx, hn⟩, rfl⟩,
    fun ⟨d, ⟨hd, _⟩, hxd⟩ ↦ orderOf_dvd_iff_pow_eq_one.mp (hxd ▸ hd)⟩

/-- Distinct exact-order slices $\Omega_d(M)$ ($d \in \mathbb{N}$) of a monoid $M$ are pairwise
disjoint. -/
theorem pairwiseDisjoint_orderSlice (M : Type*) [Monoid M] :
    (Set.univ : Set ℕ).PairwiseDisjoint (fun d ↦ orderSlice d M) :=
  fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)

/-- In a finite monoid $M$, for every nonzero $n \in \mathbb{N}$,
$|S_n(M)| = \sum_{d \mid n} |\Omega_d(M)|$. -/
theorem natCard_powSolSet_eq_sum_divisors {M : Type*} [Monoid M] [Finite M] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (powSolSet n M) = ∑ d ∈ n.divisors, Nat.card (orderSlice d M) := by
  classical
  let _ := Fintype.ofFinite M
  have hpow : Nat.card (powSolSet n M) = (Finset.univ.filter fun x : M ↦ x ^ n = 1).card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (powSolSet n M)]
    congr 1; ext; simp
  have hslice : ∀ d : ℕ,
      Nat.card (orderSlice d M) = (Finset.univ.filter fun x : M ↦ orderOf x = d).card := by
    intro d
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (orderSlice d M)]
    congr 1; ext; simp
  have hsum := sum_card_orderOf_eq_card_pow_eq_one (G := M) hn
  rw [hpow, ← hsum]
  exact Finset.sum_congr rfl fun d _ ↦ (hslice d).symm

end Monoid

/-! ### 2. Multiplicative Isomorphism Transport -/

namespace MulEquiv

/-- Any multiplicative equivalence $e : M_1 \simeq_* M_2$ maps $S_n(M_1)$ onto $S_n(M_2)$. -/
theorem image_powSolSet {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (n : ℕ) :
    e '' Monoid.powSolSet n M₁ = Monoid.powSolSet n M₂ := by
  ext y
  simp only [Set.mem_image, Monoid.mem_powSolSet_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rw [← hxy, ← map_pow, hx, map_one]
  · rw [← map_pow, hy, map_one]

/-- Any multiplicative equivalence $e : M_1 \simeq_* M_2$ maps $\Omega_d(M_1)$ onto
$\Omega_d(M_2)$. -/
theorem image_orderSlice {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (d : ℕ) :
    e '' Monoid.orderSlice d M₁ = Monoid.orderSlice d M₂ := by
  ext y
  simp only [Set.mem_image, Monoid.mem_orderSlice_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rw [← hxy, e.orderOf_eq, hx]
  · rw [e.symm.orderOf_eq, hy]

/-- Explicit equivalence between $n$-th power-solution loci induced by a multiplicative
isomorphism $e : M_1 \simeq_* M_2$. -/
@[expose] def powSolSetEquiv {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (n : ℕ) :
    Monoid.powSolSet n M₁ ≃ Monoid.powSolSet n M₂ where
  toFun x := ⟨e x.val, by rw [Monoid.mem_powSolSet_iff, ← map_pow, x.property, map_one]⟩
  invFun y := ⟨e.symm y.val, by rw [Monoid.mem_powSolSet_iff, ← map_pow, y.property, map_one]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

/-- Forward evaluation of `MulEquiv.powSolSetEquiv` applies the underlying isomorphism $e$. -/
@[simp, grind =]
theorem powSolSetEquiv_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (x : Monoid.powSolSet n M₁) :
    (e.powSolSetEquiv n x : M₂) = e x.val := rfl

/-- Inverse evaluation of `MulEquiv.powSolSetEquiv` applies $e^{-1}$. -/
@[simp, grind =]
theorem powSolSetEquiv_symm_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (y : Monoid.powSolSet n M₂) :
    ((e.powSolSetEquiv n).symm y : M₁) = e.symm y.val := rfl

/-- The identity monoid isomorphism induces `Equiv.refl` on `Monoid.powSolSet`. -/
@[simp]
theorem powSolSetEquiv_refl (M : Type*) [Monoid M] (n : ℕ) :
    (MulEquiv.refl M).powSolSetEquiv n = Equiv.refl _ := rfl

/-- `MulEquiv.powSolSetEquiv` respects composition of monoid isomorphisms. -/
@[simp]
theorem powSolSetEquiv_trans {M₁ M₂ M₃ : Type*} [Monoid M₁] [Monoid M₂] [Monoid M₃]
    (e₁₂ : M₁ ≃* M₂) (e₂₃ : M₂ ≃* M₃) (n : ℕ) :
    (e₁₂.trans e₂₃).powSolSetEquiv n = (e₁₂.powSolSetEquiv n).trans (e₂₃.powSolSetEquiv n) := rfl

/-- Explicit equivalence between exact-order-$d$ slices induced by a multiplicative
isomorphism $e : M_1 \simeq_* M_2$. -/
@[expose] def orderSliceEquiv {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (d : ℕ) :
    Monoid.orderSlice d M₁ ≃ Monoid.orderSlice d M₂ where
  toFun x := ⟨e x.val, by rw [Monoid.mem_orderSlice_iff, e.orderOf_eq, x.property]⟩
  invFun y := ⟨e.symm y.val, by rw [Monoid.mem_orderSlice_iff, e.symm.orderOf_eq, y.property]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

/-- Forward evaluation of `MulEquiv.orderSliceEquiv` applies the underlying isomorphism $e$. -/
@[simp, grind =]
theorem orderSliceEquiv_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (d : ℕ) (x : Monoid.orderSlice d M₁) :
    (e.orderSliceEquiv d x : M₂) = e x.val := rfl

/-- Inverse evaluation of `MulEquiv.orderSliceEquiv` applies $e^{-1}$. -/
@[simp, grind =]
theorem orderSliceEquiv_symm_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (d : ℕ) (y : Monoid.orderSlice d M₂) :
    ((e.orderSliceEquiv d).symm y : M₁) = e.symm y.val := rfl

/-- The identity monoid isomorphism induces `Equiv.refl` on `Monoid.orderSlice`. -/
@[simp]
theorem orderSliceEquiv_refl (M : Type*) [Monoid M] (d : ℕ) :
    (MulEquiv.refl M).orderSliceEquiv d = Equiv.refl _ := rfl

/-- `MulEquiv.orderSliceEquiv` respects composition of monoid isomorphisms. -/
@[simp]
theorem orderSliceEquiv_trans {M₁ M₂ M₃ : Type*} [Monoid M₁] [Monoid M₂] [Monoid M₃]
    (e₁₂ : M₁ ≃* M₂) (e₂₃ : M₂ ≃* M₃) (d : ℕ) :
    (e₁₂.trans e₂₃).orderSliceEquiv d = (e₁₂.orderSliceEquiv d).trans (e₂₃.orderSliceEquiv d) := rfl

/-- Multiplicative isomorphisms preserve the cardinality of $n$-th power-solution loci. -/
theorem natCard_powSolSet_eq {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (n : ℕ) :
    Nat.card (Monoid.powSolSet n M₁) = Nat.card (Monoid.powSolSet n M₂) :=
  Nat.card_congr (e.powSolSetEquiv n)

/-- Multiplicative isomorphisms preserve the cardinality of exact-order-$d$ slices. -/
theorem natCard_orderSlice_eq {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (d : ℕ) :
    Nat.card (Monoid.orderSlice d M₁) = Nat.card (Monoid.orderSlice d M₂) :=
  Nat.card_congr (e.orderSliceEquiv d)

end MulEquiv

/-! ### 3. Central Coprime Quotient Descent and Euler Totient Divisibility -/

namespace Group

section CentralCoprimeQuotient

variable {G : Type*} [Group G]

/-- Let $P \le Z(G)$ be a central normal subgroup of a group $G$ and let $m \in \mathbb{N}$ be
coprime to $|P|$ (covering any finite central subgroup $P$ with $\gcd(|P|, m) = 1$, as well as
$m = 1$ for infinite $P$). Then the quotient projection $q : G \twoheadrightarrow G / P$ restricts
to a bijection from $S_m(G)$ onto $S_m(G / P)$ (without requiring $G$ itself to be finite). -/
theorem bijOn_mk_powSolSet_of_le_center_of_coprime
    (P : Subgroup G) [P.Normal] (hP : P ≤ Subgroup.center G)
    {m : ℕ} (hcop : Nat.Coprime (Nat.card P) m) :
    Set.BijOn (QuotientGroup.mk' P) (Monoid.powSolSet m G) (Monoid.powSolSet m (G ⧸ P)) := by
  refine ⟨fun s hs ↦ ?_, fun s₁ hs₁ s₂ hs₂ hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [Monoid.mem_powSolSet_iff] at hs ⊢; rw [← map_pow, hs, map_one]
  · have hz : s₁⁻¹ * s₂ ∈ P := by
      rwa [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hq
    have hz_card : (s₁⁻¹ * s₂) ^ Nat.card P = 1 := by
      have hzP : (⟨s₁⁻¹ * s₂, hz⟩ : P) ^ Nat.card P = 1 := pow_card_eq_one'
      simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hzP
    have hcomm : Commute s₁ (s₁⁻¹ * s₂) := Subgroup.mem_center_iff.mp (hP hz) s₁
    have hz_m : (s₁⁻¹ * s₂) ^ m = 1 := by
      have hmul : (s₁ * (s₁⁻¹ * s₂)) ^ m = 1 := by
        rw [mul_inv_cancel_left]; exact Monoid.mem_powSolSet_iff.mp hs₂
      rwa [hcomm.mul_pow, Monoid.mem_powSolSet_iff.mp hs₁, one_mul] at hmul
    have hdvd : orderOf (s₁⁻¹ * s₂) ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz_card) (orderOf_dvd_of_pow_eq_one hz_m)
    exact inv_mul_eq_one.mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd))
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective P q
    have hxm : x ^ m ∈ P := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_pow]
      exact Monoid.mem_powSolSet_iff.mp hq
    have hx_card : x ^ (m * Nat.card P) = 1 := by
      rw [pow_mul]
      have hP_pow : (⟨x ^ m, hxm⟩ : P) ^ Nat.card P = 1 := pow_card_eq_one'
      simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hP_pow
    let k : ℕ := Nat.card P
    let s : G := x ^ ((k : ℤ) * Nat.gcdA k m)
    have hbez : (k : ℤ) * Nat.gcdA k m + (m : ℤ) * Nat.gcdB k m = 1 := by
      have h := (Nat.gcd_eq_gcd_ab k m).symm
      rwa [Nat.coprime_iff_gcd_eq_one.mp hcop, Nat.cast_one] at h
    refine ⟨s, ?_, ?_⟩
    · rw [Monoid.mem_powSolSet_iff, ← zpow_natCast]
      dsimp only [s]
      rw [← zpow_mul, show (k : ℤ) * Nat.gcdA k m * m = ((m * k : ℕ) : ℤ) * Nat.gcdA k m by
        push_cast; ring, zpow_mul, zpow_natCast, hx_card, one_zpow]
    · have hxs : x = s * (x ^ m) ^ Nat.gcdB k m := by
        dsimp only [s]; rw [← zpow_natCast x m, ← zpow_mul, ← zpow_add, hbez, zpow_one]
      conv_rhs => rw [hxs]
      rw [map_mul, QuotientGroup.mk'_apply P ((x ^ m) ^ _),
        (QuotientGroup.eq_one_iff _).mpr (zpow_mem hxm _), mul_one]

/-- Bundled equivalence $S_m(G) \simeq S_m(G / P)$ induced by the quotient projection modulo a
central subgroup $P \le Z(G)$ with $\gcd(|P|, m) = 1$. -/
@[expose] noncomputable def powSolSetQuotientEquivOfLeCenterOfCoprime
    (P : Subgroup G) [P.Normal] (hP : P ≤ Subgroup.center G)
    {m : ℕ} (hcop : Nat.Coprime (Nat.card P) m) :
    Monoid.powSolSet m G ≃ Monoid.powSolSet m (G ⧸ P) :=
  (bijOn_mk_powSolSet_of_le_center_of_coprime P hP hcop).equiv

/-- Forward evaluation of `Group.powSolSetQuotientEquivOfLeCenterOfCoprime` applies the quotient
homomorphism `QuotientGroup.mk' P`. -/
@[simp, grind =]
theorem powSolSetQuotientEquivOfLeCenterOfCoprime_apply
    (P : Subgroup G) [P.Normal] (hP : P ≤ Subgroup.center G)
    {m : ℕ} (hcop : Nat.Coprime (Nat.card P) m) (s : Monoid.powSolSet m G) :
    (powSolSetQuotientEquivOfLeCenterOfCoprime P hP hcop s : G ⧸ P) = QuotientGroup.mk' P s.val :=
      rfl

/-- For any central normal subgroup $P \le Z(G)$ of a group $G$ and any $m \in \mathbb{N}$ coprime
to $|P|$, $|S_m(G)| = |S_m(G / P)|$. -/
theorem natCard_powSolSet_quotient_of_le_center_of_coprime
    (P : Subgroup G) [P.Normal] (hP : P ≤ Subgroup.center G)
    {m : ℕ} (hcop : Nat.Coprime (Nat.card P) m) :
    Nat.card (Monoid.powSolSet m G) = Nat.card (Monoid.powSolSet m (G ⧸ P)) :=
  Nat.card_congr (powSolSetQuotientEquivOfLeCenterOfCoprime P hP hcop)

end CentralCoprimeQuotient

section TotientDivisibility

variable {G : Type*} [Group G]

private lemma card_orderSlice_cyclic (H : Type*) [Group H] [IsCyclic H] [Finite H]
    {d : ℕ} (hd : d ∣ Nat.card H) :
    Nat.card (Monoid.orderSlice d H) = d.totient := by
  classical
  let _ := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at hd ⊢
  rw [← Set.toFinset_card (Monoid.orderSlice d H)]
  have heq : (Monoid.orderSlice d H).toFinset = Finset.univ.filter fun x : H ↦ orderOf x = d := by
    ext; simp
  rw [heq]
  exact IsCyclic.card_orderOf_eq_totient hd

private lemma eq_zpowers_iff_of_orderOf_eq {H : Subgroup G} [Finite H]
    {d : ℕ} (hd : Nat.card H = d) {x : G} :
    (Subgroup.zpowers x = H ∧ orderOf x = d) ↔ x ∈ H ∧ orderOf x = d := by
  refine ⟨fun ⟨hH, hx⟩ ↦ ⟨hH ▸ Subgroup.mem_zpowers x, hx⟩, fun ⟨hxH, hx⟩ ↦ ⟨?_, hx⟩⟩
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxH) ?_
  rw [Nat.card_zpowers, hx, hd]

/-- In a finite group $G$, $|\Omega_0(G)| = 0$ since every element has finite positive order. -/
theorem natCard_orderSlice_zero_of_finite [Finite G] :
    Nat.card (Monoid.orderSlice 0 G) = 0 := by
  have hemp : Monoid.orderSlice 0 G = ∅ := by
    ext x; simp only [Monoid.mem_orderSlice_iff, Set.mem_empty_iff_false, iff_false]
    exact (orderOf_pos x).ne'
  rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]

/-- For every group $G$ and every $d \ge 1$ whose exact-order slice $\Omega_d(G)$ is finite,
Euler's totient $\varphi(d)$ divides $|\Omega_d(G)|$. -/
theorem totient_dvd_natCard_orderSlice {d : ℕ} (hd : 0 < d)
    (hfin : (Monoid.orderSlice d G).Finite) :
    d.totient ∣ Nat.card (Monoid.orderSlice d G) := by
  classical
  let s : Finset G := hfin.toFinset
  have hcard : Nat.card (Monoid.orderSlice d G) = s.card := by
    let _ : Fintype (Monoid.orderSlice d G) := hfin.fintype
    rw [Nat.card_eq_fintype_card, Set.Finite.card_toFinset]
  have hpart : s = (s.image fun x ↦ Subgroup.zpowers x).biUnion
      (fun H ↦ s.filter fun x ↦ Subgroup.zpowers x = H) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨Subgroup.zpowers x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hdisj : (s.image fun x ↦ Subgroup.zpowers x : Set (Subgroup G)).PairwiseDisjoint
      (fun H ↦ s.filter fun x ↦ Subgroup.zpowers x = H) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [hcard, hpart, Finset.card_biUnion hdisj]
  refine Finset.dvd_sum fun H hH ↦ ?_
  obtain ⟨x₀, hx₀s, rfl⟩ := Finset.mem_image.mp hH
  have hx₀ : orderOf x₀ = d := hfin.mem_toFinset.mp hx₀s
  have hfinH : Finite (Subgroup.zpowers x₀) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hx₀]; exact hd.ne')
  have hcardH : Nat.card (Subgroup.zpowers x₀) = d := by rw [Nat.card_zpowers, hx₀]
  have hfib : (s.filter fun x ↦ Subgroup.zpowers x = Subgroup.zpowers x₀).card =
      Nat.card (Monoid.orderSlice d (Subgroup.zpowers x₀)) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun y ↦
          have hy_ord : orderOf y.val = d :=
            hfin.mem_toFinset.mp (Finset.mem_filter.mp y.property).1
          ⟨⟨y.val, ((eq_zpowers_iff_of_orderOf_eq hcardH).mp
            ⟨(Finset.mem_filter.mp y.property).2, hy_ord⟩).1⟩,
            by rw [Monoid.mem_orderSlice_iff, ← Subgroup.orderOf_coe]; exact hy_ord⟩
        invFun := fun z ↦
          have hz_ord : orderOf z.val.val = d := by rw [Subgroup.orderOf_coe]; exact z.property
          ⟨z.val.val, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hz_ord,
            ((eq_zpowers_iff_of_orderOf_eq hcardH).mpr ⟨z.val.property, hz_ord⟩).1⟩⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
  rw [hfib, card_orderSlice_cyclic (Subgroup.zpowers x₀) hcardH.symm.dvd]

/-- In a finite group $G$, Euler's totient $\varphi(d)$ divides $|\Omega_d(G)|$ unconditionally
for all $d \in \mathbb{N}$. -/
theorem totient_dvd_natCard_orderSlice_of_finite [Finite G] (d : ℕ) :
    d.totient ∣ Nat.card (Monoid.orderSlice d G) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.totient_zero, natCard_orderSlice_zero_of_finite]
  · exact totient_dvd_natCard_orderSlice hd (Set.toFinite _)

end TotientDivisibility

/-! ### 4. Frobenius's 1895 Theorem on Solutions to $x^n = 1$ -/

section FrobeniusTheorem

universe u

private lemma powSolSet_eq_powSolSet_gcd_natCard {G : Type u} [Group G] (n : ℕ) :
    Monoid.powSolSet n G = Monoid.powSolSet (Nat.gcd n (Nat.card G)) G := by
  ext x; simp only [Monoid.mem_powSolSet_iff, ← orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun hx ↦ Nat.dvd_gcd hx (orderOf_dvd_natCard x),
    fun hx ↦ hx.trans (Nat.gcd_dvd_left n (Nat.card G))⟩

private lemma orderOf_pPart_eq_pow_succ_and_pFreePart_pow_eq_one
    {G : Type u} [Group G] {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) {x : G}
    (hx_pn : x ∈ Monoid.powSolSet (p * n) G) (hx_n : x ∉ Monoid.powSolSet n G) :
    orderOf (TauCeti.pPart p x) = p ^ (n.factorization p + 1) ∧
      TauCeti.pFreePart p x ∈ Subgroup.centralizer {TauCeti.pPart p x} ∧
      TauCeti.pFreePart p x ^ (ordCompl[p] n) = 1 := by
  have hpn0 : p * n ≠ 0 := mul_ne_zero hp.ne_zero hn
  have hdvd_pn : orderOf x ∣ p * n := orderOf_dvd_of_pow_eq_one hx_pn
  have hndvd_n : ¬ orderOf x ∣ n := by rwa [orderOf_dvd_iff_pow_eq_one]
  have hcompl_pn : ordCompl[p] (p * n) = ordCompl[p] n := by
    rw [Nat.ordCompl_mul, hp.factorization_self, pow_one, Nat.div_self hp.pos, one_mul]
  have hs_dvd : orderOf (TauCeti.pFreePart p x) ∣ ordCompl[p] n := by
    rw [TauCeti.orderOf_pFreePart, ← hcompl_pn]
    exact Nat.ordCompl_dvd_ordCompl_of_dvd hdvd_pn p
  have hu_dvd : orderOf (TauCeti.pPart p x) ∣ p ^ (n.factorization p + 1) := by
    rw [TauCeti.orderOf_pPart]
    have hproj := Nat.ordProj_dvd_ordProj_of_dvd hpn0 hdvd_pn p
    rwa [Nat.factorization_mul hp.ne_zero hn, add_apply, hp.factorization_self,
      add_comm 1] at hproj
  have hu_ndvd : ¬ orderOf (TauCeti.pPart p x) ∣ p ^ n.factorization p := fun hle ↦ by
    apply hndvd_n
    rw [← Nat.ordProj_mul_ordCompl_eq_self (orderOf x) p, ← Nat.ordProj_mul_ordCompl_eq_self n p]
    rw [TauCeti.orderOf_pPart] at hle
    rw [TauCeti.orderOf_pFreePart] at hs_dvd
    exact mul_dvd_mul hle hs_dvd
  have hu_eq : orderOf (TauCeti.pPart p x) = p ^ (n.factorization p + 1) := by
    obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow hp).mp hu_dvd
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact hkeq
    · exact False.elim (hu_ndvd (hkeq ▸ pow_dvd_pow p (Nat.lt_succ_iff.mp hlt)))
  refine ⟨hu_eq, ?_, orderOf_dvd_iff_pow_eq_one.mp hs_dvd⟩
  rw [Subgroup.mem_centralizer_iff]; intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  exact (TauCeti.commute_pFreePart_pPart p x).symm.eq

private lemma mul_mem_diff_powSolSet_of_orderOf_eq_pow_succ
    {G : Type u} [Group G] {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (u : Monoid.orderSlice (p ^ (n.factorization p + 1)) G)
    (s : Monoid.powSolSet (ordCompl[p] n) (Subgroup.centralizer {(u : G)})) :
    ((s.val : G) * (u : G) ∈ Monoid.powSolSet (p * n) G \ Monoid.powSolSet n G) ∧
      TauCeti.pPart p ((s.val : G) * (u : G)) = (u : G) ∧
      TauCeti.pFreePart p ((s.val : G) * (u : G)) = (s.val : G) := by
  let a := n.factorization p
  let m := ordCompl[p] n
  have hcomm : Commute (s.val : G) (u : G) :=
    (Subgroup.mem_centralizer_iff.mp s.val.property u.val rfl).symm
  have hs_pow : (s.val : G) ^ m = 1 := by
    simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val s.property
  have hs_dvd : orderOf (s.val : G) ∣ m := orderOf_dvd_of_pow_eq_one hs_pow
  have hs_not_p : ¬ p ∣ orderOf (s.val : G) :=
    fun hp_dvd ↦ Nat.not_dvd_ordCompl hp hn (hp_dvd.trans hs_dvd)
  have hu_ord : orderOf (u : G) = p ^ (a + 1) := u.property
  have heq_s : (s.val : G) = TauCeti.pFreePart p ((s.val : G) * (u : G)) :=
    TauCeti.eq_pFreePart hp hcomm rfl hs_not_p hu_ord
  have heq_u : (u : G) = TauCeti.pPart p ((s.val : G) * (u : G)) :=
    TauCeti.eq_pPart hp hcomm rfl hs_not_p hu_ord
  have hcop : Nat.Coprime (orderOf (s.val : G)) (orderOf (u : G)) := by
    rw [hu_ord]; exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hs_not_p).symm.pow_right _
  have hord_mul : orderOf ((s.val : G) * (u : G)) = orderOf (s.val : G) * p ^ (a + 1) := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hu_ord]
  have hnm : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hpnm : m * p ^ (a + 1) = p * n := by rw [mul_comm, pow_succ', mul_assoc, hnm]
  have hmem_pn : (s.val : G) * (u : G) ∈ Monoid.powSolSet (p * n) G := by
    rw [Monoid.mem_powSolSet_iff, ← orderOf_dvd_iff_pow_eq_one, hord_mul, ← hpnm]
    exact mul_dvd_mul_right hs_dvd _
  have hnot_n : (s.val : G) * (u : G) ∉ Monoid.powSolSet n G := by
    rw [Monoid.mem_powSolSet_iff, ← orderOf_dvd_iff_pow_eq_one, hord_mul]
    intro hdvd
    have hp_dvd : p ^ (a + 1) ∣ p ^ a * m :=
      hnm.symm ▸ (dvd_mul_left _ (orderOf (s.val : G))).trans hdvd
    have hcop_pow : Nat.Coprime (p ^ (a + 1)) m := (Nat.coprime_ordCompl hp hn).pow_left _
    have hle := Nat.le_of_dvd (pow_pos hp.pos _) (hcop_pow.dvd_of_dvd_mul_right hp_dvd)
    exact Nat.not_succ_le_self a ((Nat.pow_le_pow_iff_right hp.one_lt).mp hle)
  exact ⟨⟨hmem_pn, hnot_n⟩, heq_u.symm, heq_s.symm⟩

private lemma sigma_heq_mk {G : Type u} [Group G] {d m : ℕ}
    {u₁ u₂ : Monoid.orderSlice d G}
    {s₁ : Monoid.powSolSet m (Subgroup.centralizer {(u₁ : G)})}
    {s₂ : Monoid.powSolSet m (Subgroup.centralizer {(u₂ : G)})}
    (hu : (u₁ : G) = (u₂ : G)) (hs : (s₁.val : G) = (s₂.val : G)) :
    (⟨u₁, s₁⟩ : Σ u : Monoid.orderSlice d G,
      Monoid.powSolSet m (Subgroup.centralizer {(u : G)})) = ⟨u₂, s₂⟩ := by
  have hu' : u₁ = u₂ := Subtype.ext hu
  subst hu'
  exact congrArg (Sigma.mk u₁) (Subtype.ext (Subtype.ext hs))

/-- Step (i) of Frobenius's double induction: splitting each element of
$S_{pn}(G) \setminus S_n(G)$ into its commuting $p$-part and $p$-free part (`TauCeti.pPart` and
`TauCeti.pFreePart`) establishes a bijection onto
$\bigsqcup_{u \in \Omega_{p^{a+1}}(G)} S_m(C_G(u))$. -/
private noncomputable def diffPowSolSetEquivSigma {G : Type u} [Group G] {p n : ℕ}
    (hp : p.Prime) (hn : n ≠ 0) :
    ↥(Monoid.powSolSet (p * n) G \ Monoid.powSolSet n G) ≃
      Σ u : Monoid.orderSlice (p ^ (n.factorization p + 1)) G,
        Monoid.powSolSet (ordCompl[p] n) (Subgroup.centralizer {(u : G)}) where
  toFun x :=
    let h := orderOf_pPart_eq_pow_succ_and_pFreePart_pow_eq_one hp hn x.property.1 x.property.2
    ⟨⟨TauCeti.pPart p x.val, h.1⟩,
      ⟨⟨TauCeti.pFreePart p x.val, h.2.1⟩, Monoid.mem_powSolSet_iff.mpr (Subtype.ext h.2.2)⟩⟩
  invFun us := ⟨(us.2.val : G) * (us.1 : G),
    (mul_mem_diff_powSolSet_of_orderOf_eq_pow_succ hp hn us.1 us.2).1⟩
  left_inv x := Subtype.ext (TauCeti.pFreePart_mul_pPart p x.val)
  right_inv us := by
    obtain ⟨_, hu, hs⟩ := mul_mem_diff_powSolSet_of_orderOf_eq_pow_succ hp hn us.1 us.2
    exact sigma_heq_mk hu hs

private lemma natCard_sigma_eq_sum_finset {α : Type*} (s : Finset α) (β : α → Type*)
    [∀ a, Finite (β a)] :
    Nat.card (Σ a : {x // x ∈ s}, β a.val) = ∑ a ∈ s, Nat.card (β a) := by
  classical
  let _ : ∀ a, Fintype (β a) := fun a ↦ Fintype.ofFinite (β a)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card]
  exact Finset.sum_coe_sort s (fun a ↦ Nat.card (β a))

/-- Step (ii) of Frobenius's double induction: grouping elements $u \in \Omega_{p^{a+1}}(G)$ by
the cyclic subgroup $P = \langle u \rangle$ of cardinality $p^{a+1}$ yields
$|S_{pn}(G) \setminus S_n(G)| = \sum_{P \in \mathcal{C}} p^a (p - 1) |S_m(C_G(P))|$. -/
private lemma natCard_diff_powSolSet_eq_sum_cyclicSubgroups {G : Type u} [Group G] [Finite G]
    {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ∃ C : Finset (Subgroup G),
      (∀ P : Subgroup G, P ∈ C ↔ IsCyclic P ∧ Nat.card P = p ^ (n.factorization p + 1)) ∧
      Nat.card ↥(Monoid.powSolSet (p * n) G \ Monoid.powSolSet n G) =
        ∑ P ∈ C, p ^ n.factorization p * (p - 1) *
          Nat.card (Monoid.powSolSet (ordCompl[p] n) (Subgroup.centralizer (P : Set G))) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Subgroup G)
  let a := n.factorization p
  let m := ordCompl[p] n
  let Ω : Finset G := Finset.univ.filter fun u : G ↦ orderOf u = p ^ (a + 1)
  let C : Finset (Subgroup G) :=
    Finset.univ.filter fun P : Subgroup G ↦ IsCyclic P ∧ Nat.card P = p ^ (a + 1)
  refine ⟨C, fun P ↦ by simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; rfl, ?_⟩
  have hsum1 : Nat.card ↥(Monoid.powSolSet (p * n) G \ Monoid.powSolSet n G) =
      ∑ u ∈ Ω, Nat.card (Monoid.powSolSet m (Subgroup.centralizer {u})) := by
    rw [Nat.card_congr (diffPowSolSetEquivSigma hp hn),
      ← natCard_sigma_eq_sum_finset Ω (fun u ↦ Monoid.powSolSet m (Subgroup.centralizer {u}))]
    refine Nat.card_congr
      { toFun := fun us ↦ ⟨⟨us.1.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, us.1.property⟩⟩,
        us.2⟩
        invFun := fun us ↦ ⟨⟨us.1.val, (Finset.mem_filter.mp us.1.property).2⟩, us.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hsum1]
  have hmaps : ∀ u ∈ Ω, Subgroup.zpowers u ∈ C := fun u hu ↦ by
    have hu_ord : orderOf u = p ^ (a + 1) := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance, by rw [Nat.card_zpowers, hu_ord]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  obtain ⟨_, hP_cyc, hP_card⟩ := Finset.mem_filter.mp hP
  have hcent_eq : ∀ u ∈ Ω.filter (fun u ↦ Subgroup.zpowers u = P),
      Nat.card (Monoid.powSolSet m (Subgroup.centralizer {u})) =
        Nat.card (Monoid.powSolSet m (Subgroup.centralizer (P : Set G))) := fun u hu ↦ by
    have huP : Subgroup.zpowers u = P := (Finset.mem_filter.mp hu).2
    have hcent : Subgroup.centralizer ({u} : Set G) = Subgroup.centralizer (P : Set G) := by
      rw [← huP, Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
    rw [hcent]
  rw [Finset.sum_congr rfl hcent_eq, Finset.sum_const, smul_eq_mul]
  congr 1
  have hfib_card : (Ω.filter fun u ↦ Subgroup.zpowers u = P).card =
      Nat.card (Monoid.orderSlice (p ^ (a + 1)) P) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun u ↦
          have hu_ord : orderOf u.val = p ^ (a + 1) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp u.property).1).2
          ⟨⟨u.val, ((eq_zpowers_iff_of_orderOf_eq hP_card).mp
            ⟨(Finset.mem_filter.mp u.property).2, hu_ord⟩).1⟩,
            by rw [Monoid.mem_orderSlice_iff, ← Subgroup.orderOf_coe]; exact hu_ord⟩
        invFun := fun z ↦
          have hz_ord : orderOf z.val.val = p ^ (a + 1) := by
            rw [Subgroup.orderOf_coe]; exact z.property
          ⟨z.val.val, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_ord⟩,
              ((eq_zpowers_iff_of_orderOf_eq hP_card).mpr ⟨z.val.property, hz_ord⟩).1⟩⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
  rw [hfib_card, @card_orderSlice_cyclic P _ hP_cyc _ _ hP_card.symm.dvd,
    Nat.totient_prime_pow_succ hp]

private lemma natCard_orbit_conjAct_subgroup {G : Type u} [Group G] (P : Subgroup G) :
    Nat.card (MulAction.orbit (ConjAct G) P) = (Subgroup.normalizer (P : Set G)).index := by
  have hcomap : Subgroup.comap ConjAct.toConjAct.toMonoidHom
      (MulAction.stabilizer (ConjAct G) P) = Subgroup.normalizer (P : Set G) :=
    Subgroup.ext fun _ ↦ Subgroup.conjAct_pointwise_smul_iff
  have hidx : (Subgroup.comap ConjAct.toConjAct.toMonoidHom
      (MulAction.stabilizer (ConjAct G) P)).index =
      (MulAction.stabilizer (ConjAct G) P).index :=
    Subgroup.index_comap_of_surjective (MulAction.stabilizer (ConjAct G) P)
      ConjAct.toConjAct.surjective
  exact (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) P)).trans
    ((Subgroup.index_eq_card (MulAction.stabilizer (ConjAct G) P)).symm.trans
      (hidx.symm.trans (congrArg Subgroup.index hcomap)))

/-- Step (iii) of Frobenius's double induction: partitioning a conjugation-invariant family of
subgroups into `ConjAct G`-orbits of size $[G : N_G(P)]$ reduces divisibility of the total sum to
divisibility of each orbit term $[G : N_G(P)] \cdot f(P)$. -/
private lemma dvd_sum_conjAct_invariant {G : Type u} [Group G]
    (s : Finset (Subgroup G)) (hs : ∀ (g : ConjAct G), ∀ P ∈ s, g • P ∈ s)
    (f : Subgroup G → ℕ) (hf : ∀ (g : ConjAct G), ∀ P ∈ s, f (g • P) = f P)
    {n : ℕ} (hdvd : ∀ P ∈ s, n ∣ (Subgroup.normalizer (P : Set G)).index * f P) :
    n ∣ ∑ P ∈ s, f P := by
  classical
  let Ω : Finset (MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)) :=
    s.image (Quotient.mk (MulAction.orbitRel (ConjAct G) (Subgroup G)))
  have hmaps : ∀ P ∈ s, Quotient.mk (MulAction.orbitRel (ConjAct G) (Subgroup G)) P ∈ Ω :=
    fun P hP ↦ Finset.mem_image_of_mem _ hP
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.dvd_sum fun ω hω ↦ ?_
  obtain ⟨P, hPs, rfl⟩ := Finset.mem_image.mp hω
  let fib := s.filter fun Q ↦
    Quotient.mk (MulAction.orbitRel (ConjAct G) (Subgroup G)) Q =
      Quotient.mk (MulAction.orbitRel (ConjAct G) (Subgroup G)) P
  have hmem_fib : ∀ Q, Q ∈ fib ↔ Q ∈ MulAction.orbit (ConjAct G) P := fun Q ↦ by
    simp only [fib, Finset.mem_filter, Quotient.eq, MulAction.orbitRel_apply]
    exact ⟨fun h ↦ h.2, fun ⟨g, hg⟩ ↦ ⟨hg ▸ hs g P hPs, ⟨g, hg⟩⟩⟩
  have hconst : ∀ Q ∈ fib, f Q = f P := fun Q hQ ↦ by
    obtain ⟨g, rfl⟩ := (hmem_fib Q).mp hQ
    exact hf g P hPs
  have hcard_fib : fib.card = (Subgroup.normalizer (P : Set G)).index := by
    rw [← natCard_orbit_conjAct_subgroup P, ← Fintype.card_coe fib, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight hmem_fib)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hcard_fib]
  exact hdvd P hPs

private lemma centralizer_conjAct_smul {G : Type u} [Group G] (g : ConjAct G) (P : Subgroup G) :
    Subgroup.centralizer ((g • P : Subgroup G) : Set G) =
      g • Subgroup.centralizer (P : Set G) := by
  ext x
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    Subgroup.mem_centralizer_iff]
  refine ⟨fun hx y hy ↦ ?_, fun hx y hy ↦ ?_⟩
  · have hgy : g • y ∈ (g • P : Subgroup G) := Subgroup.smul_mem_pointwise_smul y g P hy
    simpa only [smul_mul', inv_smul_smul] using congrArg (g⁻¹ • ·) (hx (g • y) hgy)
  · have hinv : g⁻¹ • y ∈ P := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hy
    simpa only [smul_mul', smul_inv_smul] using congrArg (g • ·) (hx (g⁻¹ • y) hinv)

private lemma natCard_powSolSet_centralizer_conjAct_smul {G : Type u} [Group G]
    (g : ConjAct G) (P : Subgroup G) (m : ℕ) :
    Nat.card (Monoid.powSolSet m (Subgroup.centralizer ((g • P : Subgroup G) : Set G))) =
      Nat.card (Monoid.powSolSet m (Subgroup.centralizer (P : Set G))) := by
  rw [centralizer_conjAct_smul]
  exact ((Subgroup.equivSMul g (Subgroup.centralizer (P : Set G))).natCard_powSolSet_eq m).symm

/-- Embedding $N_G(P) / C_G(P)$ into $\mathrm{Aut}(P)$ for a cyclic subgroup $P \le G$ shows
that $[G : C_G(P)]$ divides $[G : N_G(P)] \cdot \varphi(|P|)$. -/
private lemma index_centralizer_dvd_index_normalizer_mul_totient {G : Type u} [Group G] [Finite G]
    (P : Subgroup G) [IsCyclic P] :
    (Subgroup.centralizer (P : Set G)).index ∣
      (Subgroup.normalizer (P : Set G)).index * (Nat.card P).totient := by
  have hrel : (Subgroup.centralizer (P : Set G)).relIndex (Subgroup.normalizer (P : Set G)) ∣
      (Nat.card P).totient := by
    rw [← IsCyclic.card_mulAut P]
    have key := Subgroup.card_dvd_of_injective _
      (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
    rwa [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index, ← Subgroup.relIndex] at key
  have hle : Subgroup.centralizer (P : Set G) ≤ Subgroup.normalizer (P : Set G) :=
    Subgroup.centralizer_le_normalizer (P : Set G)
  rw [← Subgroup.relIndex_mul_index hle, mul_comm]
  exact mul_dvd_mul_left (Subgroup.normalizer (P : Set G)).index hrel

/-- Step (iv) of Frobenius's double induction: under the outer strong induction hypothesis on all
groups of order strictly less than $N = |G|$, every orbit term
$T(P) = [G : N_G(P)] \cdot p^a (p - 1) \cdot |S_m(C_G(P))|$ is divisible by $n = p^a m$. -/
private lemma dvd_orbit_term_of_ih {N : ℕ}
    (ih_outer : ∀ k < N, ∀ {H : Type u} [Group H] [Finite H], Nat.card H = k →
      (∀ d : ℕ, d ∣ Nat.card H → d ∣ Nat.card (Monoid.powSolSet d H)) ∧
      (∀ d : ℕ, Nat.gcd d (Nat.card H) ∣ Nat.card (Monoid.powSolSet d H)))
    {G : Type u} [Group G] [Finite G] (hN : Nat.card G = N)
    {p n : ℕ} (hp : p.Prime) (hn0 : n ≠ 0) (hn : n ∣ N) (hpn_dvd : p * n ∣ N)
    (P : Subgroup G) (hP_cyc : IsCyclic P) (hP_card : Nat.card P = p ^ (n.factorization p + 1)) :
    n ∣ (Subgroup.normalizer (P : Set G)).index *
      (p ^ n.factorization p * (p - 1) *
        Nat.card (Monoid.powSolSet (ordCompl[p] n) (Subgroup.centralizer (P : Set G)))) := by
  let a := n.factorization p
  let m := ordCompl[p] n
  let T := (Subgroup.normalizer (P : Set G)).index *
    (p ^ a * (p - 1) * Nat.card (Monoid.powSolSet m (Subgroup.centralizer (P : Set G))))
  change n ∣ T
  have hnm : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop_pm : Nat.Coprime (p ^ a) m := (Nat.coprime_ordCompl hp hn0).pow_left a
  rw [← hnm]
  refine hcop_pm.mul_dvd_of_dvd_of_dvd ?_ ?_
  · exact ⟨(Subgroup.normalizer (P : Set G)).index * (p - 1) *
      Nat.card (Monoid.powSolSet m (Subgroup.centralizer (P : Set G))), by dsimp only [T]; ring⟩
  · have hidx_dvd : (Subgroup.centralizer (P : Set G)).index *
        Nat.card (Monoid.powSolSet m (Subgroup.centralizer (P : Set G))) ∣ T := by
      have htot : (Nat.card P).totient = p ^ a * (p - 1) := by
        rw [hP_card, Nat.totient_prime_pow_succ hp]
      have h1 := @index_centralizer_dvd_index_normalizer_mul_totient G _ _ P hP_cyc
      rw [htot] at h1; dsimp only [T]; rw [← mul_assoc]
      exact mul_dvd_mul_right h1 _
    by_cases hcent_top : Subgroup.centralizer (P : Set G) = ⊤
    · have hP_cent : P ≤ Subgroup.center G := by
        rw [← Subgroup.centralizer_univ, ← Subgroup.coe_top, ← hcent_top]
        exact Subgroup.le_centralizer_iff.mp le_rfl
      let _ : P.Normal := Subgroup.normal_of_le_center hP_cent
      have hcard_lt : Nat.card (G ⧸ P) < N := by
        have hmul_quot := Subgroup.card_eq_card_quotient_mul_card_subgroup P
        rw [hN, hP_card] at hmul_quot
        have hp_gt : 1 < p ^ (a + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero a)
        have hq_pos' : 0 < Nat.card (G ⧸ P) := Nat.card_pos
        nlinarith
      have hm_dvd_quot : m ∣ Nat.card (G ⧸ P) := by
        have hmul_quot := Subgroup.card_eq_card_quotient_mul_card_subgroup P
        rw [hN, hP_card] at hmul_quot
        have hpnm : p ^ (a + 1) * m = p * n := by rw [pow_succ', mul_assoc, hnm]
        have hdvd' : p ^ (a + 1) * m ∣ Nat.card (G ⧸ P) * p ^ (a + 1) := by
          rw [← hmul_quot, hpnm]; exact hpn_dvd
        rw [mul_comm (Nat.card (G ⧸ P))] at hdvd'
        exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (a + 1))).mp hdvd'
      have hcop_Pm : Nat.Coprime (Nat.card P) m := by
        rw [hP_card]; exact (Nat.coprime_ordCompl hp hn0).pow_left (a + 1)
      have hm_dvd_Q : m ∣ Nat.card (Monoid.powSolSet m (G ⧸ P)) :=
        (ih_outer (Nat.card (G ⧸ P)) hcard_lt rfl).1 m hm_dvd_quot
      have heq_G : Nat.card (Monoid.powSolSet m G) = Nat.card (Monoid.powSolSet m (G ⧸ P)) :=
        natCard_powSolSet_quotient_of_le_center_of_coprime P hP_cent hcop_Pm
      have heq_cent : Nat.card (Monoid.powSolSet m (Subgroup.centralizer (P : Set G))) =
          Nat.card (Monoid.powSolSet m G) := by
        rw [hcent_top]; exact Subgroup.topEquiv.natCard_powSolSet_eq m
      refine (hm_dvd_Q.trans ?_).trans hidx_dvd
      rw [← heq_G, ← heq_cent]; exact dvd_mul_left _ _
    · have hcard_lt : Nat.card (Subgroup.centralizer (P : Set G)) < N := by
        have hmul_idx := Subgroup.card_mul_index (Subgroup.centralizer (P : Set G))
        rw [hN] at hmul_idx
        have hidx_ne_one : (Subgroup.centralizer (P : Set G)).index ≠ 1 :=
          mt Subgroup.index_eq_one.mp hcent_top
        have hidx_pos : 0 < (Subgroup.centralizer (P : Set G)).index := Subgroup.index_pos
        have hc_pos : 0 < Nat.card (Subgroup.centralizer (P : Set G)) := Nat.card_pos
        have hidx_gt : 1 < (Subgroup.centralizer (P : Set G)).index := by omega
        nlinarith
      have hgcd_dvd : Nat.gcd m (Nat.card (Subgroup.centralizer (P : Set G))) ∣
          Nat.card (Monoid.powSolSet m (Subgroup.centralizer (P : Set G))) :=
        (ih_outer _ hcard_lt rfl).2 m
      have hmul_gcd := mul_dvd_mul_left (Subgroup.centralizer (P : Set G)).index hgcd_dvd
      rw [← Nat.gcd_mul_left, mul_comm (Subgroup.centralizer (P : Set G)).index
        (Nat.card (Subgroup.centralizer (P : Set G))), Subgroup.card_mul_index, hN] at hmul_gcd
      have hm_dvd_gcd : m ∣ Nat.gcd ((Subgroup.centralizer (P : Set G)).index * m) N :=
        Nat.dvd_gcd (dvd_mul_left m _) ((Nat.ordCompl_dvd n p).trans hn)
      exact (hm_dvd_gcd.trans hmul_gcd).trans hidx_dvd

private lemma frobenius_aux :
    ∀ (N : ℕ), ∀ {G : Type u} [Group G] [Finite G], Nat.card G = N →
      (∀ n : ℕ, n ∣ Nat.card G → n ∣ Nat.card (Monoid.powSolSet n G)) ∧
      (∀ n : ℕ, Nat.gcd n (Nat.card G) ∣ Nat.card (Monoid.powSolSet n G)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih_outer =>
    intro G _ _ hN
    suffices ha : ∀ n : ℕ, n ∣ Nat.card G → n ∣ Nat.card (Monoid.powSolSet n G) by
      exact ⟨ha, fun n ↦ powSolSet_eq_powSolSet_gcd_natCard (G := G) n ▸
        ha _ (Nat.gcd_dvd_right n (Nat.card G))⟩
    have hN_pos : 0 < N := hN ▸ Nat.card_pos
    suffices hq_ind : ∀ q : ℕ, ∀ n : ℕ, n ∣ N → N / n = q → n ∣ Nat.card (Monoid.powSolSet n G) by
      intro n hn; rw [hN] at hn; exact hq_ind (N / n) n hn rfl
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih_inner =>
      intro n hn hq_eq
      have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero hN_pos.ne' hn
      have hq_pos : 0 < q := hq_eq ▸ Nat.div_pos (Nat.le_of_dvd hN_pos hn) hn0.bot_lt
      rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hq_pos.ne') with hq1 | hq_gt
      · have hn_eq_N : n = N := by
          have hmul := Nat.div_mul_cancel hn; rwa [hq_eq, ← hq1, one_mul] at hmul
        subst hn_eq_N
        have huniv : Monoid.powSolSet (Nat.card G) G = Set.univ := by ext; simp [pow_card_eq_one']
        rw [← hN, huniv, Nat.card_coe_set_eq, Set.ncard_univ]
      · obtain ⟨p, hp, hp_dvd_q⟩ := Nat.exists_prime_and_dvd hq_gt.ne'
        have hpn_dvd : p * n ∣ N := by
          have hmul := Nat.div_mul_cancel hn; rw [hq_eq] at hmul
          obtain ⟨r, hr⟩ := hp_dvd_q; exact ⟨r, by rw [← hmul, hr]; ring⟩
        have hq_div_lt : N / (p * n) < q := by
          rw [mul_comm p n, ← Nat.div_div_eq_div_mul, hq_eq]
          exact Nat.div_lt_self hq_pos hp.one_lt
        have hn_dvd_pn_sol : n ∣ Nat.card (Monoid.powSolSet (p * n) G) :=
          (dvd_mul_left n p).trans (ih_inner (N / (p * n)) hq_div_lt (p * n) hpn_dvd rfl)
        have hsub : Monoid.powSolSet n G ⊆ Monoid.powSolSet (p * n) G := fun x hx ↦ by
          rw [Monoid.mem_powSolSet_iff] at hx ⊢; rw [mul_comm, pow_mul, hx, one_pow]
        have hcard_add : Nat.card (Monoid.powSolSet (p * n) G) =
            Nat.card (Monoid.powSolSet n G) +
              Nat.card ↥(Monoid.powSolSet (p * n) G \ Monoid.powSolSet n G) := by
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
            ← Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _), add_comm]
        suffices hdiff : n ∣ Nat.card ↥(Monoid.powSolSet (p * n) G \ Monoid.powSolSet n G) by
          exact (Nat.dvd_add_iff_left hdiff).mpr (hcard_add ▸ hn_dvd_pn_sol)
        obtain ⟨C, hC_mem, hC_sum⟩ := natCard_diff_powSolSet_eq_sum_cyclicSubgroups (G := G) hp hn0
        rw [hC_sum]
        have hC_inv : ∀ (g : ConjAct G), ∀ P ∈ C, g • P ∈ C := fun g P hP ↦ by
          obtain ⟨hP_cyc, hP_card⟩ := (hC_mem P).mp hP
          exact (hC_mem (g • P)).mpr ⟨(Subgroup.equivSMul g P).isCyclic.mp hP_cyc,
            by rw [← Nat.card_congr (Subgroup.equivSMul g P).toEquiv, hP_card]⟩
        refine dvd_sum_conjAct_invariant C hC_inv
          (fun P ↦ p ^ n.factorization p * (p - 1) *
            Nat.card (Monoid.powSolSet (ordCompl[p] n) (Subgroup.centralizer (P : Set G))))
          (fun g P _ ↦ by rw [natCard_powSolSet_centralizer_conjAct_smul]) fun P hP ↦ ?_
        obtain ⟨hP_cyc, hP_card⟩ := (hC_mem P).mp hP
        exact dvd_orbit_term_of_ih ih_outer hN hp hn0 hn hpn_dvd P hP_cyc hP_card

/-- **Frobenius's Theorem (1895), divisor form**: in any finite group $G$, for every divisor
$n \mid |G|$, $n$ divides $|S_n(G)| = |\{x \in G \mid x^n = 1\}|$. -/
theorem dvd_natCard_powSolSet {G : Type u} [Group G] [Finite G] {n : ℕ}
    (hn : n ∣ Nat.card G) :
    n ∣ Nat.card (Monoid.powSolSet n G) :=
  (frobenius_aux (Nat.card G) rfl).1 n hn

/-- **Frobenius's Theorem (1895), unconditional greatest-common-divisor form**: in any finite
group $G$, for every $n \in \mathbb{N}$, $\gcd(n, |G|)$ divides $|S_n(G)|$. -/
theorem gcd_natCard_dvd_natCard_powSolSet {G : Type u} [Group G] [Finite G] (n : ℕ) :
    Nat.gcd n (Nat.card G) ∣ Nat.card (Monoid.powSolSet n G) :=
  (frobenius_aux (Nat.card G) rfl).2 n

end FrobeniusTheorem

/-! ### 5. Extremal Frobenius Inequality, Sharp Cyclicity Criterion, and Separation Witnesses -/

section CyclicityAndExtremalBounds

variable {G : Type*} [Group G] [Finite G]

/-- **Extremal Frobenius inequality**: in any finite group $G$, for every divisor $n \mid |G|$,
one has $n \le |S_n(G)|$. -/
theorem le_natCard_powSolSet {n : ℕ} (hn : n ∣ Nat.card G) :
    n ≤ Nat.card (Monoid.powSolSet n G) := by
  have _ : Nonempty (Monoid.powSolSet n G) := ⟨⟨1, by simp⟩⟩
  exact Nat.le_of_dvd Nat.card_pos (dvd_natCard_powSolSet hn)

/-- **Sharp Frobenius cyclicity criterion**: a finite group $G$ is cyclic if and only if
$|S_n(G)| = n$ for every divisor $n \mid |G|$. -/
theorem isCyclic_iff_forall_dvd_natCard_powSolSet :
    IsCyclic G ↔ ∀ n : ℕ, n ∣ Nat.card G → Nat.card (Monoid.powSolSet n G) = n := by
  classical
  let _ := Fintype.ofFinite G
  have hcard_eq : ∀ k : ℕ,
      Nat.card (Monoid.powSolSet k G) = (Finset.univ.filter fun a : G ↦ a ^ k = 1).card := by
    intro k
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (Monoid.powSolSet k G)]
    congr 1; ext; simp
  refine ⟨fun _ n hn ↦ ?_, fun h ↦ ?_⟩
  · have hn_pos : 0 < n := Nat.pos_of_dvd_of_pos hn Nat.card_pos
    have hle : Nat.card (Monoid.powSolSet n G) ≤ n := by
      rw [hcard_eq]; exact IsCyclic.card_pow_eq_one_le hn_pos
    exact le_antisymm hle (le_natCard_powSolSet hn)
  · refine isCyclic_of_card_pow_eq_one_le fun k hk ↦ ?_
    rw [← hcard_eq k, powSolSet_eq_powSolSet_gcd_natCard k,
      h _ (Nat.gcd_dvd_right k (Nat.card G))]
    exact Nat.gcd_le_left (Nat.card G) hk

/-- **Frobenius upper-bound cyclicity criterion**: a finite group $G$ is cyclic if and only if
$|S_n(G)| \le n$ for every divisor $n \mid |G|$. -/
theorem isCyclic_iff_forall_dvd_natCard_powSolSet_le :
    IsCyclic G ↔ ∀ n : ℕ, n ∣ Nat.card G → Nat.card (Monoid.powSolSet n G) ≤ n := by
  refine ⟨fun hcyc n hn ↦ le_of_eq (isCyclic_iff_forall_dvd_natCard_powSolSet.mp hcyc n hn),
    fun h ↦ isCyclic_iff_forall_dvd_natCard_powSolSet.mpr fun n hn ↦
      le_antisymm (h n hn) (le_natCard_powSolSet hn)⟩

/-- **Euler-totient characterization of finite cyclic groups (equality form)**: a finite group $G$
is cyclic if and only if $|\Omega_d(G)| = \varphi(d)$ for every divisor $d \mid |G|$. -/
theorem isCyclic_iff_forall_dvd_natCard_orderSlice_eq_totient :
    IsCyclic G ↔ ∀ d : ℕ, d ∣ Nat.card G → Nat.card (Monoid.orderSlice d G) = d.totient := by
  refine ⟨fun hcyc d hd ↦ card_orderSlice_cyclic G hd, fun h ↦ ?_⟩
  refine isCyclic_iff_forall_dvd_natCard_powSolSet.mpr fun n hn ↦ ?_
  have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero Nat.card_pos.ne' hn
  rw [Monoid.natCard_powSolSet_eq_sum_divisors hn0]
  calc
    ∑ d ∈ n.divisors, Nat.card (Monoid.orderSlice d G)
        = ∑ d ∈ n.divisors, d.totient :=
      Finset.sum_congr rfl fun d hd ↦ h d ((Nat.dvd_of_mem_divisors hd).trans hn)
    _ = n := Nat.sum_totient n

/-- **Euler-totient characterization of finite cyclic groups (inequality form)**: a finite group $G$
is cyclic if and only if $|\Omega_d(G)| \le \varphi(d)$ for every divisor $d \mid |G|$. -/
theorem isCyclic_iff_forall_dvd_natCard_orderSlice_le_totient :
    IsCyclic G ↔ ∀ d : ℕ, d ∣ Nat.card G → Nat.card (Monoid.orderSlice d G) ≤ d.totient := by
  refine ⟨fun hcyc d hd ↦
      le_of_eq (isCyclic_iff_forall_dvd_natCard_orderSlice_eq_totient.mp hcyc d hd),
    fun hle ↦ isCyclic_iff_forall_dvd_natCard_powSolSet_le.mpr fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero Nat.card_pos.ne' hn
  rw [Monoid.natCard_powSolSet_eq_sum_divisors hn0]
  calc
    ∑ d ∈ n.divisors, Nat.card (Monoid.orderSlice d G)
        ≤ ∑ d ∈ n.divisors, d.totient :=
      Finset.sum_le_sum fun d hd ↦ hle d ((Nat.dvd_of_mem_divisors hd).trans hn)
    _ = n := Nat.sum_totient n

/-- In any non-cyclic finite group $G$, there exists a divisor $n \mid |G|$ such that
$2 n \le |S_n(G)|$. -/
theorem exists_dvd_two_mul_le_natCard_powSolSet_of_not_isCyclic (hnc : ¬ IsCyclic G) :
    ∃ n : ℕ, n ∣ Nat.card G ∧ 2 * n ≤ Nat.card (Monoid.powSolSet n G) := by
  have hnot := (not_congr (isCyclic_iff_forall_dvd_natCard_powSolSet (G := G))).mp hnc
  push Not at hnot
  obtain ⟨n, hn, hne⟩ := hnot
  obtain ⟨k, hk⟩ := dvd_natCard_powSolSet hn
  have hle := le_natCard_powSolSet hn
  have hn_pos : 0 < n := Nat.pos_of_dvd_of_pos hn Nat.card_pos
  have hk_ge_two : 2 ≤ k := by
    rcases k with _ | _ | k'
    · rw [mul_zero] at hk; omega
    · rw [Nat.zero_add, mul_one] at hk; exact False.elim (hne hk)
    · omega
  refine ⟨n, hn, ?_⟩
  rw [hk, mul_comm n k]
  exact Nat.mul_le_mul_right n hk_ge_two

/-- For a prime $p \mid |G|$, the number of order-$p$ subgroups of $G$ is $\equiv 1 \pmod p$. -/
theorem natCard_subgroup_eq_prime_modEq_one {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) :
    Nat.card {H : Subgroup G // Nat.card H = p} ≡ 1 [MOD p] := by
  classical
  let _ := Fintype.ofFinite G
  let _ := @Fintype.ofFinite (Subgroup G) (Finite.of_injective _ SetLike.coe_injective)
  let S : Finset (Subgroup G) := Finset.univ.filter fun H ↦ Nat.card H = p
  let F (H : Subgroup G) : Finset G := (Finset.univ.filter (· ∈ H)).erase 1
  have hord : ∀ H ∈ S, ∀ x ∈ F H, orderOf x = p := fun H hH x hx ↦ by
    simp only [S, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hH hx
    exact (hp.eq_one_or_self_of_dvd _ (hH ▸ H.orderOf_dvd_natCard hx.2)).resolve_left fun h1 ↦
      hx.1 (orderOf_eq_one_iff.mp h1)
  have hdisj : Set.PairwiseDisjoint (S : Set (Subgroup G)) F := fun H₁ h₁ H₂ h₂ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| by
      have hsub : ∀ H ∈ S, x ∈ F H → Subgroup.zpowers x = H := fun H hH hxH ↦
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (Finset.mem_filter.mp
          (Finset.mem_erase.mp hxH).2).2) (by rw [Nat.card_zpowers, hord H hH x hxH,
            (Finset.mem_filter.mp hH).2])
      exact (hsub H₁ h₁ hx₁).symm.trans (hsub H₂ h₂ hx₂)
  have hslice : (Monoid.orderSlice p G).toFinset = S.biUnion F := by
    ext x; simp only [Set.mem_toFinset, Monoid.mem_orderSlice_iff, Finset.mem_biUnion]
    exact ⟨fun hx ↦ ⟨Subgroup.zpowers x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw
      [Nat.card_zpowers, hx]⟩, Finset.mem_erase.mpr ⟨fun h1 ↦ hp.ne_one (Eq.symm (by simpa [h1]
        using hx)), by simp [Subgroup.mem_zpowers]⟩⟩, fun ⟨H, hH, hx⟩ ↦ hord H hH x hx⟩
  have hfib : ∀ H ∈ S, (F H).card = p - 1 := fun H hH ↦ by
    dsimp only [F]; rw [Finset.card_erase_of_mem (by simp)]; congr 1
    simpa [S, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] using hH
  have hd := dvd_natCard_powSolSet hdvd
  rw [Monoid.natCard_powSolSet_eq_sum_divisors hp.ne_zero, hp.divisors, Finset.sum_pair
    hp.ne_one.symm, Monoid.orderSlice_one, Nat.card_coe_set_eq, Set.ncard_singleton,
    Nat.card_eq_fintype_card, ← Set.toFinset_card, hslice, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hd
  have hz : (1 : ZMod p) + S.card * ((p : ZMod p) - 1) = 0 := by
    simpa [hp.pos] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [ZMod.natCast_self, zero_sub, mul_neg_one, ← sub_eq_add_neg, sub_eq_zero] at hz
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (ZMod.natCast_eq_natCast_iff S.card 1 p).mp (hz.symm.trans Nat.cast_one.symm)

end CyclicityAndExtremalBounds

section Witnesses

private lemma natCard_powSolSet_eq_card_filter {M : Type*} [Monoid M] [Fintype M]
    (n : ℕ) [DecidablePred fun x : M ↦ x ^ n = 1] :
    Nat.card (Monoid.powSolSet n M) = (Finset.univ.filter fun x : M ↦ x ^ n = 1).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (Monoid.powSolSet n M)]
  congr 1; ext; simp

/-- Non-cyclic separation witness on $S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$ of order $6$:
$S_3$ is nontrivial and non-cyclic, with $|S_2(S_3)| = 4 = 2 \cdot 2$ attaining the extremal
non-cyclic doubling bound at $n = 2 \mid 6$, while $|S_3(S_3)| = 3$. -/
theorem natCard_powSolSet_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
    ¬ IsCyclic (Equiv.Perm (Fin 3)) ∧
    Nat.card (Monoid.powSolSet 2 (Equiv.Perm (Fin 3))) = 4 ∧
    Nat.card (Monoid.powSolSet 3 (Equiv.Perm (Fin 3))) = 3 := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro hcyc
    have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
        Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by decide
    exact hne (hcyc.commGroup.mul_comm _ _)
  · rw [natCard_powSolSet_eq_card_filter]; decide
  · rw [natCard_powSolSet_eq_card_filter]; decide

/-- Cyclic extremal witness on $\mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})$ of order $6$:
$\mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})$ is nontrivial and cyclic, and satisfies
$|S_n(\mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z}))| = n$ for every divisor $n \mid 6$. -/
theorem natCard_powSolSet_multiplicative_zmod_six :
    Nontrivial (Multiplicative (ZMod 6)) ∧
    IsCyclic (Multiplicative (ZMod 6)) ∧
    ∀ n : ℕ, n ∣ 6 → Nat.card (Monoid.powSolSet n (Multiplicative (ZMod 6))) = n := by
  have hcyc : IsCyclic (Multiplicative (ZMod 6)) := isAddCyclic_additive_iff.mp inferInstance
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  refine ⟨?_, hcyc, fun n hn ↦ ?_⟩
  · exact Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; omega)
  · exact (isCyclic_iff_forall_dvd_natCard_powSolSet.mp hcyc) n (hcard.symm ▸ hn)

/-- Witness and divisibility sharpness for `Group.natCard_subgroup_eq_prime_modEq_one`. -/
theorem natCard_subgroup_eq_two_perm_fin_three_modEq :
    (Nat.card {H : Subgroup (Equiv.Perm (Fin 3)) // Nat.card H = 2} ≡ 1 [MOD 2]) ∧
    ¬ (Nat.card {H : Subgroup (Multiplicative (ZMod 3)) // Nat.card H = 2} ≡ 1 [MOD 2]) := by
  refine ⟨natCard_subgroup_eq_prime_modEq_one Nat.prime_two ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [show Nat.card {H : Subgroup (Multiplicative (ZMod 3)) // Nat.card H = 2} = 0 from
      @Nat.card_of_isEmpty _ ⟨fun ⟨H, hH⟩ ↦ absurd (hH ▸ H.card_subgroup_dvd_card)
        (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide)⟩]; decide

end Witnesses

end Group
