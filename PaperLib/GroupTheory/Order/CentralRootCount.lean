module

public import PaperLib.GroupTheory.Order.FrobeniusRoots

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Units

/-!
# Shifted Power Fibers and Generalized Frobenius Divisibility

This module provides the `Monoid.powFiber` view of `Monoid.powEqSet` from
`PaperLib.GroupTheory.Order.FrobeniusRoots`, factoring all shifted power-fiber lemmas,
`MulEquiv` transports, centralizer reductions, and generalized Frobenius divisibility results onto
`Monoid.powEqSet`, `MulEquiv.powEqSetEquiv`, and the Frobenius 1903 theorems proved there.

Power images (`Monoid.powImage`, `CommGroup.powImage_eq_range_powMonoidHom`,
`MulEquiv.powImageEquiv`) and the prime-exponent order dichotomy
(`Group.orderOf_eq_or_eq_prime_mul_of_pow_eq`) are also re-exported publicly from
`PaperLib.GroupTheory.Order.FrobeniusRoots`.

## Main declarations

- `Monoid.powFiber` (factored onto `Monoid.powEqSet`), `Monoid.powFiber_def`,
  `Monoid.mem_powFiber_iff`, `Monoid.powFiber_one_eq_powSolSet`,
  `Monoid.powFiber_zero_of_eq_one`, `Monoid.powFiber_zero_of_ne_one`, `Monoid.powFiber_one`,
  `Monoid.powFiber_prod`, `Monoid.natCard_powFiber_prod`.
- `MulEquiv.image_powFiber`, `MulEquiv.powFiberEquiv`, `MulEquiv.powFiberEquiv_apply`,
  `MulEquiv.powFiberEquiv_symm_apply`, `MulEquiv.powFiberEquiv_refl`,
  `MulEquiv.powFiberEquiv_trans`, `MulEquiv.natCard_powFiber_eq`.
- `Group.powFiber_subset_centralizer`, `Group.natCard_powFiber_eq_centralizer`,
  `Group.prime_pow_dvd_natCard_powFiber_of_mem_center`,
  `Group.gcd_natCard_dvd_natCard_powFiber_of_mem_center`,
  `Group.gcd_natCard_centralizer_dvd_natCard_powFiber`.

## References

* Elaheh Khamseh, Mohammed Reza R. Moghaddam, Francesco G. Russo, Farshid Saeedi, *Elements with
  r-th roots in finite groups*, arXiv:1008.2055 (2010) (source licensed under CC BY 3.0).
-/

public section

/-! ### 1. Shifted Power Fibers in Monoids (Factored onto `Monoid.powEqSet`) -/

namespace Monoid

/-- The shifted $n$-th power fiber $\{x \in M \mid x^n = a\}$ at $a \in M$, factored onto
`Monoid.powEqSet`. -/
@[expose]
def powFiber (n : ℕ) {M : Type*} [Monoid M] (a : M) : Set M := powEqSet n a

/-- Definitional expansion of `Monoid.powFiber`. -/
theorem powFiber_def (n : ℕ) {M : Type*} [Monoid M] (a : M) :
    powFiber n a = {x : M | x ^ n = a} :=
  powEqSet_def n a

/-- An element $x \in M$ lies in `Monoid.powFiber n a` if and only if $x^n = a$. -/
@[simp, grind =]
theorem mem_powFiber_iff {M : Type*} [Monoid M] {n : ℕ} {a x : M} :
    x ∈ powFiber n a ↔ x ^ n = a :=
  mem_powEqSet_iff

/-- At $a = 1$, `Monoid.powFiber n 1` coincides with `Monoid.powSolSet n M`. -/
@[simp]
theorem powFiber_one_eq_powSolSet (n : ℕ) (M : Type*) [Monoid M] :
    powFiber n (1 : M) = powSolSet n M :=
  powEqSet_one_eq_powSolSet n M

/-- At $n = 0$ and $a = 1$, the fiber `Monoid.powFiber 0 (1 : M)` is `Set.univ`. -/
theorem powFiber_zero_of_eq_one (M : Type*) [Monoid M] : powFiber 0 (1 : M) = Set.univ :=
  powEqSet_zero_one M

/-- At $n = 0$ and $a \ne 1$, the fiber `Monoid.powFiber 0 a` is empty. -/
theorem powFiber_zero_of_ne_one {M : Type*} [Monoid M] {a : M} (ha : a ≠ 1) :
    powFiber 0 a = ∅ :=
  powEqSet_zero_of_ne_one ha

/-- At $n = 1$, `Monoid.powFiber 1 a` is the singleton $\{a\}$. -/
@[simp]
theorem powFiber_one {M : Type*} [Monoid M] (a : M) : powFiber 1 a = {a} :=
  powEqSet_one a

/-- On a direct product of monoids, the fiber of $(a_1, a_2)$ is the Cartesian product of the
fibers of $a_1$ and $a_2$. -/
theorem powFiber_prod (n : ℕ) {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (a₁ : M₁) (a₂ : M₂) :
    powFiber n (a₁, a₂) = powFiber n a₁ ×ˢ powFiber n a₂ :=
  powEqSet_prod n a₁ a₂

/-- Multiplicativity of `Nat.card` for power fibers across direct products. -/
theorem natCard_powFiber_prod (n : ℕ) {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (a₁ : M₁) (a₂ : M₂) :
    Nat.card (powFiber n (a₁, a₂)) = Nat.card (powFiber n a₁) * Nat.card (powFiber n a₂) :=
  natCard_powEqSet_prod n a₁ a₂

end Monoid

/-! ### 2. Multiplicative Isomorphism Transport -/

namespace MulEquiv

/-- Any multiplicative equivalence $e : M_1 \simeq_* M_2$ maps `powFiber n a` onto
`powFiber n (e a)`. -/
theorem image_powFiber {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (a : M₁) :
    e '' Monoid.powFiber n a = Monoid.powFiber n (e a) :=
  e.image_powEqSet n a

/-- Explicit equivalence between shifted power fibers induced by $e : M_1 \simeq_* M_2$. -/
@[expose]
def powFiberEquiv {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (n : ℕ) (a : M₁) :
    Monoid.powFiber n a ≃ Monoid.powFiber n (e a) :=
  e.powEqSetEquiv n a

/-- Forward evaluation of `MulEquiv.powFiberEquiv` applies $e$. -/
@[simp, grind =]
theorem powFiberEquiv_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (a : M₁) (x : Monoid.powFiber n a) :
    (e.powFiberEquiv n a x : M₂) = e x.val :=
  e.powEqSetEquiv_apply n a x

/-- Inverse evaluation of `MulEquiv.powFiberEquiv` applies $e^{-1}$. -/
@[simp, grind =]
theorem powFiberEquiv_symm_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (a : M₁) (y : Monoid.powFiber n (e a)) :
    ((e.powFiberEquiv n a).symm y : M₁) = e.symm y.val :=
  e.powEqSetEquiv_symm_apply n a y

/-- The identity monoid isomorphism induces `Equiv.refl` on `Monoid.powFiber`. -/
@[simp]
theorem powFiberEquiv_refl (M : Type*) [Monoid M] (n : ℕ) (a : M) :
    (MulEquiv.refl M).powFiberEquiv n a = Equiv.refl _ :=
  powEqSetEquiv_refl M n a

/-- `MulEquiv.powFiberEquiv` respects composition of monoid isomorphisms. -/
@[simp]
theorem powFiberEquiv_trans {M₁ M₂ M₃ : Type*} [Monoid M₁] [Monoid M₂] [Monoid M₃]
    (e₁₂ : M₁ ≃* M₂) (e₂₃ : M₂ ≃* M₃) (n : ℕ) (a : M₁) :
    (e₁₂.trans e₂₃).powFiberEquiv n a =
      (e₁₂.powFiberEquiv n a).trans (e₂₃.powFiberEquiv n (e₁₂ a)) :=
  powEqSetEquiv_trans e₁₂ e₂₃ n a

/-- Multiplicative isomorphisms preserve the cardinality of shifted power fibers. -/
theorem natCard_powFiber_eq {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (a : M₁) :
    Nat.card (Monoid.powFiber n a) = Nat.card (Monoid.powFiber n (e a)) :=
  e.natCard_powEqSet_eq n a

end MulEquiv

/-! ### 3. Centralizer Reduction and Generalized Frobenius Divisibility -/

namespace Group

universe u

/-- Every solution $x \in G$ to $x^r = a$ commutes with $a$, hence lies in $C_G(a)$. -/
theorem powFiber_subset_centralizer {G : Type*} [Group G] (r : ℕ) (a : G) :
    Monoid.powFiber r a ⊆ (Subgroup.centralizer ({a} : Set G) : Set G) :=
  powEqSet_subset_centralizer r a

/-- Identifying the $r$-th root fiber of $a$ in $G$ with its fiber inside $C_G(a)$. -/
theorem natCard_powFiber_eq_centralizer {G : Type*} [Group G] (r : ℕ) (a : G) :
    Nat.card (Monoid.powFiber r a) =
      Nat.card (Monoid.powFiber r
        (⟨a, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ :
          Subgroup.centralizer ({a} : Set G))) :=
  natCard_powEqSet_eq_centralizer r a

/-- For any finite group `K`, prime `p`, central element `b ∈ Subgroup.center K` of `p`-power
order, and exponent `e`, `Nat.gcd (p ^ e) (Nat.card K)` divides
`Nat.card (Monoid.powFiber (p ^ e) b)`. -/
theorem prime_pow_dvd_natCard_powFiber_of_mem_center {K : Type u} [Group K] [Finite K]
    {p e f : ℕ} (_hp : p.Prime) {b : K} (hbZ : b ∈ Subgroup.center K)
    (_hord : orderOf b = p ^ f) :
    Nat.gcd (p ^ e) (Nat.card K) ∣ Nat.card (Monoid.powFiber (p ^ e) b) :=
  gcd_natCard_dvd_natCard_powEqSet_of_mem_center (p ^ e) hbZ

/-- **Generalized Frobenius theorem (central target)**: for any finite group `H`, any `r : ℕ`,
and any central element `a ∈ Subgroup.center H`, `Nat.gcd r (Nat.card H)` divides
`Nat.card (Monoid.powFiber r a)`. -/
theorem gcd_natCard_dvd_natCard_powFiber_of_mem_center {H : Type u} [Group H] [Finite H]
    (r : ℕ) {a : H} (haZ : a ∈ Subgroup.center H) :
    Nat.gcd r (Nat.card H) ∣ Nat.card (Monoid.powFiber r a) :=
  gcd_natCard_dvd_natCard_powEqSet_of_mem_center r haZ

/-- **Generalized Frobenius theorem (`C_G(a)` form)**: in any finite group `G`, for every
`r : ℕ` and every `a : G`, `Nat.gcd r (Nat.card (Subgroup.centralizer {a}))` divides
`Nat.card (Monoid.powFiber r a)`. -/
theorem gcd_natCard_centralizer_dvd_natCard_powFiber {G : Type u} [Group G] [Finite G]
    (r : ℕ) (a : G) :
    Nat.gcd r (Nat.card (Subgroup.centralizer ({a} : Set G))) ∣
      Nat.card (Monoid.powFiber r a) :=
  gcd_natCard_centralizer_dvd_natCard_powEqSet r a

/-! ### 4. Concrete Positive and Centralizer-Sharpness Witnesses -/

section Witnesses

private lemma natCard_powFiber_eq_card_filter {M : Type*} [Monoid M] [Fintype M]
    (n : ℕ) (a : M) [DecidablePred fun x : M ↦ x ^ n = a] :
    Nat.card (Monoid.powFiber n a) = (Finset.univ.filter fun x : M ↦ x ^ n = a).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (Monoid.powFiber n a)]
  congr 1; ext; simp

private lemma natCard_centralizer_singleton_eq_card_filter {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (a : G) :
    Nat.card (Subgroup.centralizer ({a} : Set G)) =
      (Finset.univ.filter fun x : G ↦ a * x = x * a).card := by
  classical
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (Subgroup.centralizer ({a} : Set G) : Set G) = _
  rw [← Set.toFinset_card (Subgroup.centralizer ({a} : Set G) : Set G)]
  congr 1; ext x; simp [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, eq_comm]

/-- Centralizer-sharpness witness on $S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$:
for the transposition $a = \mathrm{swap}\;0\;1$ (centralizer order $2$) and $r = 3$, there is
exactly $1$ cube root ($x^3 = a$ only for $x = a$), matching
$\gcd(3, |C_{S_3}(a)|) = 1 \mid 1$, whereas $\gcd(3, |S_3|) = 3 \nmid 1$; at $r = 2$,
`Monoid.powFiber 2 a` is empty (size $0$, divisible by $\gcd(2, 2) = 2$), while for the
$3$-cycle $c = \mathrm{swap}\;0\;1 \cdot \mathrm{swap}\;1\;2$, `Monoid.powFiber 2 c` has
cardinality $1$. -/
private theorem natCard_powFiber_perm_fin_three_witness :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    Nat.card (Subgroup.centralizer ({a} : Set (Equiv.Perm (Fin 3)))) = 2 ∧
    Nat.card (Monoid.powFiber 3 a) = 1 ∧
    Nat.gcd 3 (Nat.card (Subgroup.centralizer ({a} : Set (Equiv.Perm (Fin 3))))) ∣
      Nat.card (Monoid.powFiber 3 a) ∧
    ¬ (Nat.gcd 3 (Nat.card (Equiv.Perm (Fin 3))) ∣ Nat.card (Monoid.powFiber 3 a)) ∧
    Nat.card (Monoid.powFiber 2 a) = 0 ∧
    Nat.card (Monoid.powFiber 2 c) = 1 := by
  dsimp only
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hcent : Nat.card (Subgroup.centralizer ({a} : Set (Equiv.Perm (Fin 3)))) = 2 := by
    rw [natCard_centralizer_singleton_eq_card_filter]; decide
  have hfib3a : Nat.card (Monoid.powFiber 3 a) = 1 := by
    rw [natCard_powFiber_eq_card_filter]; decide
  have hfib2a : Nat.card (Monoid.powFiber 2 a) = 0 := by
    rw [natCard_powFiber_eq_card_filter]; decide
  have hfib2c : Nat.card (Monoid.powFiber 2 c) = 1 := by
    rw [natCard_powFiber_eq_card_filter]; decide
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨hcent, hfib3a, ?_, ?_, hfib2a, hfib2c⟩
  · rw [hcent, hfib3a]; norm_num
  · rw [hcardS3, hfib3a]; norm_num

/-- Non-identity central fiber witness on `Multiplicative (ZMod 6)`:
$|C_G(a)| = 6$ for $a = \mathrm{ofAdd}\;2$ and $b = \mathrm{ofAdd}\;3$, with
`Nat.card (Monoid.powFiber 2 a) = 2` (divisible by $\gcd(2, 6) = 2$) and
`Nat.card (Monoid.powFiber 3 b) = 3` (divisible by $\gcd(3, 6) = 3$). -/
private theorem natCard_powFiber_multiplicative_zmod_six_witness :
    let a : Multiplicative (ZMod 6) := Multiplicative.ofAdd (2 : ZMod 6)
    let b : Multiplicative (ZMod 6) := Multiplicative.ofAdd (3 : ZMod 6)
    Nat.card (Subgroup.centralizer ({a} : Set (Multiplicative (ZMod 6)))) = 6 ∧
    Nat.card (Monoid.powFiber 2 a) = 2 ∧
    Nat.gcd 2 (Nat.card (Subgroup.centralizer ({a} : Set (Multiplicative (ZMod 6))))) ∣
      Nat.card (Monoid.powFiber 2 a) ∧
    Nat.card (Monoid.powFiber 3 b) = 3 ∧
    Nat.gcd 3 (Nat.card (Subgroup.centralizer ({b} : Set (Multiplicative (ZMod 6))))) ∣
      Nat.card (Monoid.powFiber 3 b) := by
  dsimp only
  let a : Multiplicative (ZMod 6) := Multiplicative.ofAdd (2 : ZMod 6)
  let b : Multiplicative (ZMod 6) := Multiplicative.ofAdd (3 : ZMod 6)
  have hcent_a : Nat.card (Subgroup.centralizer ({a} : Set (Multiplicative (ZMod 6)))) = 6 := by
    rw [Subgroup.centralizer_eq_top_iff_subset.mpr (fun _ _ ↦ Subgroup.mem_center_iff.mpr
      (fun _ ↦ mul_comm _ _)), Subgroup.card_top, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  have hcent_b : Nat.card (Subgroup.centralizer ({b} : Set (Multiplicative (ZMod 6)))) = 6 := by
    rw [Subgroup.centralizer_eq_top_iff_subset.mpr (fun _ _ ↦ Subgroup.mem_center_iff.mpr
      (fun _ ↦ mul_comm _ _)), Subgroup.card_top, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  have hfib2 : Nat.card (Monoid.powFiber 2 a) = 2 := by
    rw [natCard_powFiber_eq_card_filter]; decide
  have hfib3 : Nat.card (Monoid.powFiber 3 b) = 3 := by
    rw [natCard_powFiber_eq_card_filter]; decide
  refine ⟨hcent_a, hfib2, ?_, hfib3, ?_⟩
  · rw [hcent_a, hfib2]; norm_num
  · rw [hcent_b, hfib3]; norm_num

end Witnesses

end Group
