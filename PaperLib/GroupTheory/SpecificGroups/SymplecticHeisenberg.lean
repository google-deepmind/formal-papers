/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Nilpotent
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Symplectic Heisenberg Groups over Commutative Rings

This module defines the rank-$n$ **symplectic Heisenberg group** $\mathbb{H}_n(R)$
(`SymplecticHeisenberg R n`) over a commutative ring $R$, realized on $R^n \times R^n \times R$
with the balanced symplectic multiplication law
\[
  (\mathbf{x}, \mathbf{y}, t) \cdot (\mathbf{x}', \mathbf{y}', t')
  = (\mathbf{x} + \mathbf{x}',\, \mathbf{y} + \mathbf{y}',\,
    t + t' + (\mathbf{x} \cdot \mathbf{y}' - \mathbf{y} \cdot \mathbf{x}')).
\]
Unlike the upper-unitriangular realization (`TauCeti.HeisenbergGroup R`), the balanced symplectic
law avoids introducing $\frac{1}{2}$ in the group multiplication while making inversion purely
additive inversion on all three coordinates; consequently, commutators acquire a factor of $2$:
$[(\mathbf{x}, \mathbf{y}, t), (\mathbf{x}', \mathbf{y}', t')] =
(\mathbf{0}, \mathbf{0}, 2(\mathbf{x} \cdot \mathbf{y}' - \mathbf{y} \cdot \mathbf{x}'))$.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `SymplecticHeisenberg`, `SymplecticHeisenberg.equivProd`, `SymplecticHeisenberg.instGroup`:
  carrier structure, product equivalence, finiteness/decidability instances, and group structure.
* `SymplecticHeisenberg.zAxis`, `SymplecticHeisenberg.zAxisMulEquiv`,
  `SymplecticHeisenberg.mulEquivMultiplicativeZero`, `SymplecticHeisenberg.projXY`,
  `SymplecticHeisenberg.abelianizationMulEquiv`: central $z$-axis, rank-$0$ equivalence, horizontal
  projection, and abelianization isomorphism when $2$ is a unit.
* `SymplecticHeisenberg.map`, `SymplecticHeisenberg.congr`, `SymplecticHeisenberg.swapXY`,
  `SymplecticHeisenberg.opMulEquiv`: ring functoriality, swap automorphism, and opposite
  isomorphism.
* `SymplecticHeisenberg.mk1`, `SymplecticHeisenberg.equivProd3`, `SymplecticHeisenberg.ofTauCeti`,
  `SymplecticHeisenberg.mulEquivTauCeti`: rank-$1$ specialization and bridge to
  `TauCeti.HeisenbergGroup R`.

## Main results

* `SymplecticHeisenberg.card_eq`, `SymplecticHeisenberg.natCard_eq`: cardinality $|R|^{2n+1}$.
* `SymplecticHeisenberg.pow_eq`, `SymplecticHeisenberg.zpow_eq`,
  `SymplecticHeisenberg.commutatorElement_eq`, `SymplecticHeisenberg.conj_eq`,
  `SymplecticHeisenberg.mul_comm_iff`: linear power formulas, commutator/conjugation formulas, and
  commutation criterion.
* `SymplecticHeisenberg.zAxis_le_center`, `SymplecticHeisenberg.lowerCentralSeries_top_two_eq_bot`,
  `SymplecticHeisenberg.instIsNilpotent`, `SymplecticHeisenberg.nilpotencyClass_le_two`:
  centrality of the $z$-axis and nilpotency of class at most $2$.
* `SymplecticHeisenberg.mem_center_iff`,
  `SymplecticHeisenberg.center_eq_zAxis_of_two_mul_injective`,
  `SymplecticHeisenberg.isMulCommutative_iff_of_pos`, `SymplecticHeisenberg.ker_projXY`,
  `SymplecticHeisenberg.commutator_eq_zAxis`, `SymplecticHeisenberg.isPGroup_zmod`:
  center characterization, commutativity dichotomy, derived subgroup, and $p$-group structure
  over $\mathbb{Z}/p\mathbb{Z}$.
* `SymplecticHeisenberg.not_isMulCommutative_int`, `SymplecticHeisenberg.nilpotencyClass_int_one`,
  `SymplecticHeisenberg.mk1_zero_zero_one_notMem_commutator_int`,
  `SymplecticHeisenberg.commutator_lt_zAxis_int`,
  `SymplecticHeisenberg.isMulCommutative_zmod_two`, `SymplecticHeisenberg.center_zmod_two`:
  sharpness witnesses over $\mathbb{Z}$ and $\mathbb{Z}/2\mathbb{Z}$.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY, Ch. I,
  Sections 2–6 (Group Theory, Nilpotent Groups, and Commutators),
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [D. Gorenstein, *Finite Groups*][Gorenstein1968] (2007), American Mathematical Society 301,
  Ch. 2 and Ch. 5 (Nilpotent Groups and $p$-Groups), ISBN 978-0-8218-4342-0.
* Thang Pham, Andrea Pinamonti, Dung The Tran, Boqing Xue, *Horizontal Kakeya maximal operators
  in finite Heisenberg groups: Exact exponents and applications*, arXiv:2603.02111 (2026)
  (source licensed under CC BY 4.0).

## Tags

Heisenberg group, symplectic group law, nilpotent group, p-group, central extension
-/

public section

open Subgroup
open scoped commutatorElement

/-- The rank-$n$ **symplectic Heisenberg group** $\mathbb{H}_n(R)$ over a commutative ring $R$,
with underlying carrier $R^n \times R^n \times R$ and multiplication
`(x, y, t) * (x', y', t') = (x + x', y + y', t + t' + (x ⬝ᵥ y' - y ⬝ᵥ x'))`. -/
@[ext]
structure SymplecticHeisenberg (R : Type*) (n : ℕ) where
  /-- First horizontal vector coordinate $\mathbf{x} \in R^n$. -/
  x : Fin n → R
  /-- Second horizontal vector coordinate $\mathbf{y} \in R^n$. -/
  y : Fin n → R
  /-- Central vertical coordinate $t \in R$. -/
  t : R

namespace SymplecticHeisenberg

/-! ### 1. Carrier Equivalences, Decidability, Finiteness, and Cardinality -/

section Carrier

variable {R : Type*} {n : ℕ}

/-- Equivalence between `SymplecticHeisenberg R n` and `(Fin n → R) × (Fin n → R) × R`. -/
@[expose] def equivProd : SymplecticHeisenberg R n ≃ (Fin n → R) × (Fin n → R) × R where
  toFun a := (a.x, a.y, a.t)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivProd_apply (a : SymplecticHeisenberg R n) : equivProd a = (a.x, a.y, a.t) := rfl

@[simp, grind =]
theorem equivProd_symm_apply (p : (Fin n → R) × (Fin n → R) × R) :
    equivProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

/-- Decidable equality on `SymplecticHeisenberg R n` inherited from `R`. -/
instance instDecidableEq [DecidableEq R] :
    DecidableEq (SymplecticHeisenberg R n) := fun a b ↦
  decidable_of_iff (a.x = b.x ∧ a.y = b.y ∧ a.t = b.t)
    ⟨fun ⟨hx, hy, ht⟩ ↦ SymplecticHeisenberg.ext hx hy ht, fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- Finite-type instance on `SymplecticHeisenberg R n` inherited from `R`. -/
instance instFintype [Fintype R] : Fintype (SymplecticHeisenberg R n) :=
  Fintype.ofEquiv _ equivProd.symm

/-- Finiteness instance on `SymplecticHeisenberg R n` inherited from `R`. -/
instance instFinite [Finite R] : Finite (SymplecticHeisenberg R n) :=
  Finite.of_equiv _ equivProd.symm

/-- Inhabited instance on `SymplecticHeisenberg R n` inherited from `R`. -/
instance instInhabited [Inhabited R] : Inhabited (SymplecticHeisenberg R n) :=
  ⟨⟨default, default, default⟩⟩

/-- Cardinality of `SymplecticHeisenberg R n` over a finite type `R` is `|R| ^ (2 * n + 1)`. -/
theorem card_eq [Fintype R] :
    Fintype.card (SymplecticHeisenberg R n) = Fintype.card R ^ (2 * n + 1) := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin]
  ring

/-- `Nat.card` of `SymplecticHeisenberg R n` equals `Nat.card R ^ (2 * n + 1)`. -/
theorem natCard_eq : Nat.card (SymplecticHeisenberg R n) = Nat.card R ^ (2 * n + 1) := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin]
  ring

end Carrier

/-! ### 2. Group Structure, Power Formulas, Commutators, and Conjugation -/

section GroupStructure

variable {R : Type*} {n : ℕ} [CommRing R]

/-- Symplectic Heisenberg multiplication
`(x, y, t) * (x', y', t') = (x + x', y + y', t + t' + (x ⬝ᵥ y' - y ⬝ᵥ x'))`. -/
instance instMul : Mul (SymplecticHeisenberg R n) :=
  ⟨fun a b ↦ ⟨a.x + b.x, a.y + b.y, a.t + b.t + (dotProduct a.x b.y - dotProduct a.y b.x)⟩⟩

/-- Identity element `⟨0, 0, 0⟩` of `SymplecticHeisenberg R n`. -/
instance instOne : One (SymplecticHeisenberg R n) := ⟨⟨0, 0, 0⟩⟩

/-- Group inverse `⟨-a.x, -a.y, -a.t⟩` in `SymplecticHeisenberg R n`. -/
instance instInv : Inv (SymplecticHeisenberg R n) := ⟨fun a ↦ ⟨-a.x, -a.y, -a.t⟩⟩

@[simp, grind =]
theorem mul_x (a b : SymplecticHeisenberg R n) : (a * b).x = a.x + b.x := rfl

@[simp, grind =]
theorem mul_y (a b : SymplecticHeisenberg R n) : (a * b).y = a.y + b.y := rfl

@[simp, grind =]
theorem mul_t (a b : SymplecticHeisenberg R n) :
    (a * b).t = a.t + b.t + (dotProduct a.x b.y - dotProduct a.y b.x) := rfl

@[simp, grind =]
theorem one_x : (1 : SymplecticHeisenberg R n).x = 0 := rfl

@[simp, grind =]
theorem one_y : (1 : SymplecticHeisenberg R n).y = 0 := rfl

@[simp, grind =]
theorem one_t : (1 : SymplecticHeisenberg R n).t = 0 := rfl

@[simp, grind =]
theorem inv_x (a : SymplecticHeisenberg R n) : a⁻¹.x = -a.x := rfl

@[simp, grind =]
theorem inv_y (a : SymplecticHeisenberg R n) : a⁻¹.y = -a.y := rfl

@[simp, grind =]
theorem inv_t (a : SymplecticHeisenberg R n) : a⁻¹.t = -a.t := rfl

/-- Group instance on `SymplecticHeisenberg R n` over any commutative ring `R`. -/
instance instGroup : Group (SymplecticHeisenberg R n) where
  mul_assoc a b c := by
    ext <;> simp only [mul_x, mul_y, mul_t, add_assoc, add_dotProduct, dotProduct_add]
    ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by
    ext <;> simp [dotProduct_comm a.y a.x]

/-- Natural-number power formula `(x, y, t) ^ k = (k • x, k • y, k • t)` in
`SymplecticHeisenberg R n`. -/
theorem pow_eq (a : SymplecticHeisenberg R n) (k : ℕ) :
    a ^ k = ⟨k • a.x, k • a.y, k • a.t⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    apply SymplecticHeisenberg.ext
    · simp only [mul_x, add_nsmul, one_nsmul]
    · simp only [mul_y, add_nsmul, one_nsmul]
    · simp only [mul_t, smul_dotProduct, dotProduct_comm a.y a.x, sub_self, add_zero,
        add_nsmul, one_nsmul]

@[simp, grind =]
theorem pow_x (a : SymplecticHeisenberg R n) (k : ℕ) : (a ^ k).x = k • a.x := by
  rw [pow_eq]

@[simp, grind =]
theorem pow_y (a : SymplecticHeisenberg R n) (k : ℕ) : (a ^ k).y = k • a.y := by
  rw [pow_eq]

@[simp, grind =]
theorem pow_t (a : SymplecticHeisenberg R n) (k : ℕ) : (a ^ k).t = k • a.t := by
  rw [pow_eq]

/-- Integer power formula `(x, y, t) ^ k = (k • x, k • y, k • t)` in
`SymplecticHeisenberg R n`. -/
theorem zpow_eq (a : SymplecticHeisenberg R n) (k : ℤ) :
    a ^ k = ⟨k • a.x, k • a.y, k • a.t⟩ := by
  cases k with
  | ofNat m => simp [pow_eq]
  | negSucc m =>
    rw [zpow_negSucc, pow_eq]
    apply SymplecticHeisenberg.ext
    · simp only [inv_x, negSucc_zsmul]
    · simp only [inv_y, negSucc_zsmul]
    · simp only [inv_t, negSucc_zsmul]

@[simp, grind =]
theorem zpow_x (a : SymplecticHeisenberg R n) (k : ℤ) : (a ^ k).x = k • a.x := by
  rw [zpow_eq]

@[simp, grind =]
theorem zpow_y (a : SymplecticHeisenberg R n) (k : ℤ) : (a ^ k).y = k • a.y := by
  rw [zpow_eq]

@[simp, grind =]
theorem zpow_t (a : SymplecticHeisenberg R n) (k : ℤ) : (a ^ k).t = k • a.t := by
  rw [zpow_eq]

/-- **Commutator formula**: `⁅a, b⁆ = ⟨0, 0, 2 * (dotProduct a.x b.y - dotProduct a.y b.x)⟩`. -/
theorem commutatorElement_eq (a b : SymplecticHeisenberg R n) :
    ⁅a, b⁆ = ⟨0, 0, 2 * (dotProduct a.x b.y - dotProduct a.y b.x)⟩ := by
  rw [commutatorElement_def]
  ext
  · simp
  · simp
  · simp only [mul_t, mul_x, mul_y, inv_t, inv_x, inv_y, add_dotProduct, dotProduct_neg,
      neg_dotProduct, dotProduct_comm a.y a.x, dotProduct_comm b.y b.x, dotProduct_comm b.x a.y,
      dotProduct_comm b.y a.x]
    ring

/-- **Conjugation formula**:
`a * b * a⁻¹ = ⟨b.x, b.y, b.t + 2 * (dotProduct a.x b.y - dotProduct a.y b.x)⟩`. -/
theorem conj_eq (a b : SymplecticHeisenberg R n) :
    a * b * a⁻¹ = ⟨b.x, b.y, b.t + 2 * (dotProduct a.x b.y - dotProduct a.y b.x)⟩ := by
  ext
  · simp [add_comm, add_left_comm]
  · simp [add_comm, add_left_comm]
  · simp only [mul_t, mul_x, mul_y, inv_t, inv_x, inv_y, add_dotProduct, dotProduct_neg,
      dotProduct_comm a.y a.x, dotProduct_comm b.x a.y, dotProduct_comm b.y a.x]
    ring

/-- Two elements `a, b : SymplecticHeisenberg R n` commute iff
`2 * (dotProduct a.x b.y - dotProduct a.y b.x) = 0`. -/
theorem mul_comm_iff (a b : SymplecticHeisenberg R n) :
    a * b = b * a ↔ 2 * (dotProduct a.x b.y - dotProduct a.y b.x) = 0 := by
  rw [← commutatorElement_eq_one_iff_mul_comm, commutatorElement_eq,
    SymplecticHeisenberg.ext_iff]
  simp

end GroupStructure

/-! ### 3. The `z`-Axis, Center, Nilpotency, and Abelianization -/

section StructureTheorems

variable {R : Type*} {n : ℕ} [CommRing R]

/-- The **`z`-axis** `{(0, 0, t) | t ∈ R}` in `SymplecticHeisenberg R n`, a central subgroup. -/
def zAxis : Subgroup (SymplecticHeisenberg R n) where
  carrier := {a | a.x = 0 ∧ a.y = 0}
  mul_mem' := by
    rintro a b ⟨hax, hay⟩ ⟨hbx, hby⟩
    simp [hax, hay, hbx, hby]
  one_mem' := by simp
  inv_mem' := by
    rintro a ⟨hax, hay⟩
    simp [hax, hay]

@[simp, grind =]
theorem mem_zAxis_iff {a : SymplecticHeisenberg R n} :
    a ∈ zAxis ↔ a.x = 0 ∧ a.y = 0 := Iff.rfl

/-- The `z`-axis is contained in the center of `SymplecticHeisenberg R n`. -/
theorem zAxis_le_center : zAxis ≤ Subgroup.center (SymplecticHeisenberg R n) := by
  rintro a ⟨hax, hay⟩
  rw [Subgroup.mem_center_iff]
  intro b
  exact (mul_comm_iff b a).mpr (by simp [hax, hay])

/-- Canonical isomorphism `Multiplicative R ≃* zAxis` sending `t` to `(0, 0, t)`. -/
def zAxisMulEquiv : Multiplicative R ≃* zAxis (R := R) (n := n) where
  toFun t := ⟨⟨0, 0, t.toAdd⟩, rfl, rfl⟩
  invFun a := Multiplicative.ofAdd a.val.t
  left_inv _ := rfl
  right_inv a := by
    obtain ⟨a, hax, hay⟩ := a
    ext <;> simp [hax, hay]
  map_mul' _ _ := by
    ext <;> simp

@[simp]
theorem zAxisMulEquiv_apply (t : Multiplicative R) :
    (zAxisMulEquiv (R := R) (n := n) t : SymplecticHeisenberg R n) = ⟨0, 0, t.toAdd⟩ := by
  rfl

@[simp]
theorem zAxisMulEquiv_symm_apply (a : zAxis (R := R) (n := n)) :
    (zAxisMulEquiv (R := R) (n := n)).symm a = Multiplicative.ofAdd a.val.t := by
  rfl

/-- Every commutator lies on the `z`-axis. -/
theorem commutatorElement_mem_zAxis (a b : SymplecticHeisenberg R n) : ⁅a, b⁆ ∈ zAxis := by
  rw [commutatorElement_eq]
  exact ⟨rfl, rfl⟩

/-- The commutator of an element on the `z`-axis with any element is trivial. -/
theorem commutatorElement_eq_one_of_mem_zAxis {a : SymplecticHeisenberg R n} (ha : a ∈ zAxis)
    (b : SymplecticHeisenberg R n) : ⁅a, b⁆ = 1 :=
  commutatorElement_eq_one_iff_mul_comm.mpr
    ((Subgroup.mem_center_iff.mp (zAxis_le_center ha) b).symm)

/-- The derived subgroup of `SymplecticHeisenberg R n` is contained in `zAxis`. -/
theorem commutator_le_zAxis : commutator (SymplecticHeisenberg R n) ≤ zAxis :=
  commutator_le.mpr fun a _ b _ ↦ commutatorElement_mem_zAxis a b

/-- The first term of the lower central series of `SymplecticHeisenberg R n` lies in `zAxis`. -/
theorem lowerCentralSeries_top_one_le_zAxis :
    (⊤ : Subgroup (SymplecticHeisenberg R n)).lowerCentralSeries 1 ≤ zAxis := by
  rw [Subgroup.top_lowerCentralSeries_one]
  exact commutator_le_zAxis

/-- The second term of the lower central series of `SymplecticHeisenberg R n` is trivial. -/
theorem lowerCentralSeries_top_two_eq_bot :
    (⊤ : Subgroup (SymplecticHeisenberg R n)).lowerCentralSeries 2 = ⊥ := by
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro a ha b _
  exact Subgroup.mem_center_iff.mp (zAxis_le_center (lowerCentralSeries_top_one_le_zAxis ha)) b

/-- `SymplecticHeisenberg R n` is nilpotent for every commutative ring `R` and rank `n`. -/
instance instIsNilpotent : Group.IsNilpotent (SymplecticHeisenberg R n) :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, lowerCentralSeries_top_two_eq_bot⟩

/-- The nilpotency class of `SymplecticHeisenberg R n` is at most `2`. -/
theorem nilpotencyClass_le_two : Group.nilpotencyClass (SymplecticHeisenberg R n) ≤ 2 :=
  Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp lowerCentralSeries_top_two_eq_bot

private lemma two_mul_dotProduct_eq_zero_of_two_mul {v w : Fin n → R}
    (hv : ∀ i, 2 * v i = 0) : 2 * dotProduct v w = 0 := by
  rw [dotProduct, Finset.mul_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [← mul_assoc, hv i, zero_mul]

/-- Exact characterization of the center of `SymplecticHeisenberg R n`:
`a ∈ center` iff `2 * a.x i = 0` and `2 * a.y i = 0` for all `i : Fin n`. -/
theorem mem_center_iff (a : SymplecticHeisenberg R n) :
    a ∈ Subgroup.center (SymplecticHeisenberg R n) ↔
      (∀ i, 2 * a.x i = 0) ∧ (∀ i, 2 * a.y i = 0) := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro ha
    classical
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h := (mul_comm_iff ⟨0, Pi.single i 1, 0⟩ a).mp (ha ⟨0, Pi.single i 1, 0⟩)
      simpa using h
    · have h := (mul_comm_iff ⟨Pi.single i 1, 0, 0⟩ a).mp (ha ⟨Pi.single i 1, 0, 0⟩)
      simpa using h
  · rintro ⟨hx, hy⟩ b
    refine (mul_comm_iff b a).mpr ?_
    rw [mul_sub, dotProduct_comm b.x a.y, dotProduct_comm b.y a.x,
      two_mul_dotProduct_eq_zero_of_two_mul hy, two_mul_dotProduct_eq_zero_of_two_mul hx, sub_self]

/-- When multiplication by `2` is injective on `R`, the center of `SymplecticHeisenberg R n`
equals `zAxis`. -/
theorem center_eq_zAxis_of_two_mul_injective (h2 : Function.Injective ((2 : R) * ·)) :
    Subgroup.center (SymplecticHeisenberg R n) = zAxis := by
  ext a
  rw [mem_center_iff, mem_zAxis_iff]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨funext fun i ↦ h2 ?_, funext fun i ↦ h2 ?_⟩
    · simpa using hx i
    · simpa using hy i
  · rintro ⟨hx, hy⟩
    simp [hx, hy]

/-- When `2` is a unit in `R`, the center of `SymplecticHeisenberg R n` equals `zAxis`. -/
theorem center_eq_zAxis_of_isUnit (h2 : IsUnit (2 : R)) :
    Subgroup.center (SymplecticHeisenberg R n) = zAxis :=
  center_eq_zAxis_of_two_mul_injective h2.mul_right_injective

/-- For `0 < n`, `SymplecticHeisenberg R n` is commutative iff `(2 : R) = 0`. -/
theorem isMulCommutative_iff_of_pos (hn : 0 < n) :
    IsMulCommutative (SymplecticHeisenberg R n) ↔ (2 : R) = 0 := by
  constructor
  · intro hcomm
    classical
    let i₀ : Fin n := ⟨0, hn⟩
    have h := (mul_comm_iff (⟨Pi.single i₀ 1, 0, 0⟩ : SymplecticHeisenberg R n)
      ⟨0, Pi.single i₀ 1, 0⟩).mp (mul_comm' _ _)
    simpa using h
  · intro h2
    refine ⟨⟨fun a b ↦ (mul_comm_iff a b).mpr (by simp [h2])⟩⟩

/-- At rank `n = 0`, `SymplecticHeisenberg R 0` is isomorphic to `Multiplicative R`. -/
def mulEquivMultiplicativeZero : SymplecticHeisenberg R 0 ≃* Multiplicative R where
  toFun a := Multiplicative.ofAdd a.t
  invFun t := ⟨0, 0, t.toAdd⟩
  left_inv a := by ext i <;> [exact Fin.elim0 i; exact Fin.elim0 i; rfl]
  right_inv _ := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    simp [dotProduct]

@[simp]
theorem mulEquivMultiplicativeZero_apply (a : SymplecticHeisenberg R 0) :
    mulEquivMultiplicativeZero a = Multiplicative.ofAdd a.t := by
  rfl

@[simp]
theorem mulEquivMultiplicativeZero_symm_apply (t : Multiplicative R) :
    (mulEquivMultiplicativeZero (R := R)).symm t = ⟨0, 0, t.toAdd⟩ := by
  rfl

/-- At rank `n = 0`, `SymplecticHeisenberg R 0` is commutative over any commutative ring `R`. -/
instance instIsMulCommutativeZero : IsMulCommutative (SymplecticHeisenberg R 0) :=
  ⟨⟨fun a b ↦ (mul_comm_iff a b).mpr (by simp [dotProduct])⟩⟩

/-- The horizontal projection `(x, y, t) ↦ (x, y)` from `SymplecticHeisenberg R n` onto
`Multiplicative ((Fin n → R) × (Fin n → R))`. -/
def projXY : SymplecticHeisenberg R n →* Multiplicative ((Fin n → R) × (Fin n → R)) where
  toFun a := Multiplicative.ofAdd (a.x, a.y)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem projXY_apply (a : SymplecticHeisenberg R n) :
    projXY a = Multiplicative.ofAdd (a.x, a.y) := by
  rfl

/-- The horizontal projection `SymplecticHeisenberg.projXY` is surjective. -/
theorem projXY_surjective : Function.Surjective (projXY (R := R) (n := n)) := fun v ↦
  ⟨⟨v.toAdd.1, v.toAdd.2, 0⟩, by rfl⟩

/-- The kernel of `SymplecticHeisenberg.projXY` is `zAxis`. -/
theorem ker_projXY : (projXY (R := R) (n := n)).ker = zAxis := by
  ext a
  simp [MonoidHom.mem_ker, Prod.ext_iff]

/-- For `0 < n` and `IsUnit (2 : R)`, the derived subgroup of `SymplecticHeisenberg R n` equals
`zAxis`. -/
theorem commutator_eq_zAxis (hn : 0 < n) (h2 : IsUnit (2 : R)) :
    commutator (SymplecticHeisenberg R n) = zAxis := by
  refine le_antisymm commutator_le_zAxis fun a ha ↦ ?_
  classical
  obtain ⟨hax, hay⟩ := mem_zAxis_iff.mp ha
  obtain ⟨u, hu⟩ := h2
  let i₀ : Fin n := ⟨0, hn⟩
  have h : ⁅(⟨Pi.single i₀ (↑u⁻¹ * a.t), 0, 0⟩ : SymplecticHeisenberg R n),
      ⟨0, Pi.single i₀ 1, 0⟩⁆ = a := by
    rw [commutatorElement_eq]
    ext
    · simp [hax]
    · simp [hay]
    · simp only [dotProduct_single, mul_one, dotProduct_zero, sub_zero]
      rw [Pi.single_eq_same, ← mul_assoc, ← hu, Units.mul_inv, one_mul]
  rw [← h]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- For `0 < n` and `IsUnit (2 : R)`, the abelianization of `SymplecticHeisenberg R n` is
isomorphic to `Multiplicative ((Fin n → R) × (Fin n → R))`. -/
def abelianizationMulEquiv (hn : 0 < n) (h2 : IsUnit (2 : R)) :
    Group.Abelianization (SymplecticHeisenberg R n) ≃*
      Multiplicative ((Fin n → R) × (Fin n → R)) :=
  (QuotientGroup.quotientMulEquivOfEq ((commutator_eq_zAxis hn h2).trans ker_projXY.symm)).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (projXY (R := R) (n := n))
      (fun v ↦ ⟨v.toAdd.1, v.toAdd.2, 0⟩) fun _ ↦ rfl)

@[simp]
theorem abelianizationMulEquiv_of (hn : 0 < n) (h2 : IsUnit (2 : R))
    (a : SymplecticHeisenberg R n) :
    abelianizationMulEquiv hn h2 (Group.Abelianization.of a) = Multiplicative.ofAdd (a.x, a.y) := by
  rfl

@[simp]
theorem abelianizationMulEquiv_symm_apply (hn : 0 < n) (h2 : IsUnit (2 : R))
    (v : Multiplicative ((Fin n → R) × (Fin n → R))) :
    (abelianizationMulEquiv hn h2).symm v =
      Group.Abelianization.of (⟨v.toAdd.1, v.toAdd.2, 0⟩ : SymplecticHeisenberg R n) := by
  rfl

end StructureTheorems

/-! ### 4. Functoriality, Symmetries, and $p$-Group Structure -/

section Functoriality

variable {R : Type*} {n : ℕ} [CommRing R]

/-- A ring homomorphism `f : R →+* S` induces `SymplecticHeisenberg R n →* SymplecticHeisenberg S n`
coordinatewise. -/
def map {S : Type*} [CommRing S] (f : R →+* S) :
    SymplecticHeisenberg R n →* SymplecticHeisenberg S n where
  toFun a := ⟨f ∘ a.x, f ∘ a.y, f a.t⟩
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp
    · simp [dotProduct, map_sum, map_sub, map_mul]

@[simp, grind =]
theorem map_apply {S : Type*} [CommRing S] (f : R →+* S) (a : SymplecticHeisenberg R n) :
    map f a = ⟨f ∘ a.x, f ∘ a.y, f a.t⟩ := by
  rfl

@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (SymplecticHeisenberg R n) := by
  ext <;> simp

@[simp]
theorem map_comp {S T : Type*} [CommRing S] [CommRing T] (g : S →+* T) (f : R →+* S) :
    map (n := n) (g.comp f) = (map (n := n) g).comp (map (n := n) f) := by
  ext <;> simp

/-- `SymplecticHeisenberg.map f` is injective whenever `f` is injective. -/
theorem map_injective {S : Type*} [CommRing S] {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map (n := n) f) := by
  intro a b hab
  have hx := congrArg SymplecticHeisenberg.x hab
  have hy := congrArg SymplecticHeisenberg.y hab
  have ht := congrArg SymplecticHeisenberg.t hab
  simp only [map_apply] at hx hy ht
  exact SymplecticHeisenberg.ext (funext fun i ↦ hf (congrFun hx i))
    (funext fun i ↦ hf (congrFun hy i)) (hf ht)

/-- `SymplecticHeisenberg.map f` is surjective whenever `f` is surjective. -/
theorem map_surjective {S : Type*} [CommRing S] {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (map (n := n) f) := fun b ↦ by
  choose x hx using fun i ↦ hf (b.x i)
  choose y hy using fun i ↦ hf (b.y i)
  obtain ⟨t, ht⟩ := hf b.t
  exact ⟨⟨x, y, t⟩, by ext <;> simp [hx, hy, ht]⟩

/-- A ring isomorphism `e : R ≃+* S` induces the group isomorphism
`SymplecticHeisenberg R n ≃* SymplecticHeisenberg S n`. -/
def congr {S : Type*} [CommRing S] (e : R ≃+* S) :
    SymplecticHeisenberg R n ≃* SymplecticHeisenberg S n where
  toFun := map e.toRingHom
  invFun := map e.symm.toRingHom
  left_inv a := by ext <;> simp
  right_inv b := by ext <;> simp
  map_mul' := (map (n := n) e.toRingHom).map_mul

@[simp]
theorem congr_apply {S : Type*} [CommRing S] (e : R ≃+* S) (a : SymplecticHeisenberg R n) :
    congr e a = map e.toRingHom a := by
  rfl

@[simp]
theorem congr_symm {S : Type*} [CommRing S] (e : R ≃+* S) :
    (congr e (n := n)).symm = congr e.symm := by
  rfl

/-- The involutive group automorphism `(x, y, t) ↦ (y, x, -t)` of `SymplecticHeisenberg R n`. -/
def swapXY : SymplecticHeisenberg R n ≃* SymplecticHeisenberg R n where
  toFun a := ⟨a.y, a.x, -a.t⟩
  invFun a := ⟨a.y, a.x, -a.t⟩
  left_inv a := by ext <;> simp
  right_inv a := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp
    · simp only [mul_t]
      ring

@[simp, grind =]
theorem swapXY_x (a : SymplecticHeisenberg R n) : (swapXY a).x = a.y := by rfl

@[simp, grind =]
theorem swapXY_y (a : SymplecticHeisenberg R n) : (swapXY a).y = a.x := by rfl

@[simp, grind =]
theorem swapXY_t (a : SymplecticHeisenberg R n) : (swapXY a).t = -a.t := by rfl

@[simp]
theorem swapXY_symm : (swapXY (R := R) (n := n)).symm = swapXY := by rfl

/-- Isomorphism `(x, y, t) ↦ op (x, y, -t)` from `SymplecticHeisenberg R n` to its opposite
group. -/
def opMulEquiv : SymplecticHeisenberg R n ≃* (SymplecticHeisenberg R n)ᵐᵒᵖ where
  toFun a := MulOpposite.op ⟨a.x, a.y, -a.t⟩
  invFun a := ⟨a.unop.x, a.unop.y, -a.unop.t⟩
  left_inv a := by ext <;> simp
  right_inv a := MulOpposite.unop_injective <| by ext <;> simp
  map_mul' a b := MulOpposite.unop_injective <| by
    ext
    · simp [add_comm]
    · simp [add_comm]
    · simp only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_t, dotProduct_comm b.x a.y,
        dotProduct_comm b.y a.x]
      ring

@[simp]
theorem unop_opMulEquiv (a : SymplecticHeisenberg R n) :
    (opMulEquiv a).unop = ⟨a.x, a.y, -a.t⟩ := by
  rfl

@[simp]
theorem opMulEquiv_symm_apply (a : (SymplecticHeisenberg R n)ᵐᵒᵖ) :
    opMulEquiv.symm a = ⟨a.unop.x, a.unop.y, -a.unop.t⟩ := by
  rfl

/-- Over `ZMod p`, `SymplecticHeisenberg (ZMod p) n` is a `p`-group (of order `p ^ (2 * n + 1)`
when `p ≠ 0`). -/
theorem isPGroup_zmod (p : ℕ) : IsPGroup p (SymplecticHeisenberg (ZMod p) n) :=
  IsPGroup.of_card (n := 2 * n + 1) (by rw [natCard_eq, Nat.card_zmod])

end Functoriality

/-! ### 5. Rank-1 Specialization (`n = 1`) and Bridge to `TauCeti.HeisenbergGroup` -/

section RankOne

variable {R : Type*}

/-- Canonical rank-1 constructor `mk1 x y t : SymplecticHeisenberg R 1`. -/
@[expose] def mk1 (x y t : R) : SymplecticHeisenberg R 1 := ⟨fun _ ↦ x, fun _ ↦ y, t⟩

@[simp, grind =]
theorem mk1_x (x y t : R) : (mk1 x y t).x = fun _ ↦ x := rfl

@[simp, grind =]
theorem mk1_y (x y t : R) : (mk1 x y t).y = fun _ ↦ y := rfl

@[simp, grind =]
theorem mk1_t (x y t : R) : (mk1 x y t).t = t := rfl

/-- Equivalence between `SymplecticHeisenberg R 1` and `R × R × R`. -/
@[expose] def equivProd3 : SymplecticHeisenberg R 1 ≃ R × R × R where
  toFun a := (a.x 0, a.y 0, a.t)
  invFun p := mk1 p.1 p.2.1 p.2.2
  left_inv a := by
    ext i
    · rw [mk1_x, Fin.eq_zero i]
    · rw [mk1_y, Fin.eq_zero i]
    · rfl
  right_inv _ := rfl

/-- Evaluation formula for `SymplecticHeisenberg.equivProd3`. -/
theorem equivProd3_apply (a : SymplecticHeisenberg R 1) :
    equivProd3 a = (a.x 0, a.y 0, a.t) := rfl

@[simp, grind =]
theorem equivProd3_mk1 (x y t : R) : equivProd3 (mk1 x y t) = (x, y, t) := rfl

@[simp, grind =]
theorem equivProd3_symm_apply (p : R × R × R) :
    equivProd3.symm p = mk1 p.1 p.2.1 p.2.2 := rfl

@[simp]
theorem card_one [Fintype R] : Fintype.card (SymplecticHeisenberg R 1) = Fintype.card R ^ 3 := by
  simpa using card_eq (R := R) (n := 1)

section RankOneCommRing

variable [CommRing R]

@[simp]
theorem one_eq_mk1 : (1 : SymplecticHeisenberg R 1) = mk1 0 0 0 := by
  ext <;> rfl

@[simp]
theorem mul_mk1 (x₁ y₁ t₁ x₂ y₂ t₂ : R) :
    mk1 x₁ y₁ t₁ * mk1 x₂ y₂ t₂ = mk1 (x₁ + x₂) (y₁ + y₂) (t₁ + t₂ + (x₁ * y₂ - y₁ * x₂)) := by
  ext <;> simp [dotProduct]

@[simp]
theorem inv_mk1 (x y t : R) : (mk1 x y t)⁻¹ = mk1 (-x) (-y) (-t) := by
  ext <;> rfl

/-- Rank-1 commutator formula in `mk1` coordinates. -/
theorem commutatorElement_mk1 (x₁ y₁ t₁ x₂ y₂ t₂ : R) :
    ⁅mk1 x₁ y₁ t₁, mk1 x₂ y₂ t₂⁆ = mk1 0 0 (2 * (x₁ * y₂ - y₁ * x₂)) := by
  rw [commutatorElement_eq]
  ext <;> simp [dotProduct]

/-- Canonical group homomorphism `TauCeti.HeisenbergGroup R →* SymplecticHeisenberg R 1`
sending `(x, y, z)` to `mk1 x y (2 * z - x * y)`. -/
def ofTauCeti : TauCeti.HeisenbergGroup R →* SymplecticHeisenberg R 1 where
  toFun a := mk1 a.x a.y (2 * a.z - a.x * a.y)
  map_one' := by simp
  map_mul' a b := by
    simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.mul_z, mul_mk1]
    congr 1
    ring

@[simp, grind =]
theorem ofTauCeti_apply (a : TauCeti.HeisenbergGroup R) :
    ofTauCeti a = mk1 a.x a.y (2 * a.z - a.x * a.y) := by
  rfl

/-- When `2` is invertible in `R`, `SymplecticHeisenberg R 1` is isomorphic to
`TauCeti.HeisenbergGroup R` via `(x, y, t) ↦ (x, y, ⅟2 * (t + x * y))`. -/
def mulEquivTauCeti [Invertible (2 : R)] :
    SymplecticHeisenberg R 1 ≃* TauCeti.HeisenbergGroup R where
  toFun a := ⟨a.x 0, a.y 0, ⅟(2 : R) * (a.t + a.x 0 * a.y 0)⟩
  invFun := ofTauCeti
  left_inv a := by
    ext i
    · rw [ofTauCeti_apply, mk1_x, Fin.eq_zero i]
    · rw [ofTauCeti_apply, mk1_y, Fin.eq_zero i]
    · simp only [ofTauCeti_apply, mk1_t, ← mul_assoc, mul_invOf_self, one_mul]
      ring
  right_inv b := by
    ext
    · simp
    · simp
    · simp only [ofTauCeti_apply, mk1_x, mk1_y, mk1_t]
      rw [sub_add_cancel, ← mul_assoc, invOf_mul_self, one_mul]
  map_mul' a b := by
    ext
    · simp
    · simp
    · simp only [mul_x, mul_y, mul_t, Pi.add_apply, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, TauCeti.HeisenbergGroup.mul_z]
      calc ⅟(2 : R) * (a.t + b.t + (a.x 0 * b.y 0 - a.y 0 * b.x 0) +
              (a.x 0 + b.x 0) * (a.y 0 + b.y 0))
          = ⅟(2 : R) * ((a.t + a.x 0 * a.y 0) + (b.t + b.x 0 * b.y 0) +
              2 * (a.x 0 * b.y 0)) := by ring
        _ = ⅟(2 : R) * (a.t + a.x 0 * a.y 0) + ⅟(2 : R) * (b.t + b.x 0 * b.y 0) +
              (⅟(2 : R) * 2) * (a.x 0 * b.y 0) := by ring
        _ = ⅟(2 : R) * (a.t + a.x 0 * a.y 0) + ⅟(2 : R) * (b.t + b.x 0 * b.y 0) +
              a.x 0 * b.y 0 := by rw [invOf_mul_self, one_mul]

@[simp, grind =]
theorem mulEquivTauCeti_apply [Invertible (2 : R)] (a : SymplecticHeisenberg R 1) :
    mulEquivTauCeti a = ⟨a.x 0, a.y 0, ⅟(2 : R) * (a.t + a.x 0 * a.y 0)⟩ := by
  rfl

@[simp, grind =]
theorem mulEquivTauCeti_symm_apply [Invertible (2 : R)] (b : TauCeti.HeisenbergGroup R) :
    mulEquivTauCeti.symm b = ofTauCeti b := by
  rfl

end RankOneCommRing

end RankOne

/-! ### 6. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Over `ℤ`, `SymplecticHeisenberg ℤ 1` is non-abelian. -/
theorem not_isMulCommutative_int : ¬ IsMulCommutative (SymplecticHeisenberg ℤ 1) := by
  rw [isMulCommutative_iff_of_pos one_pos]
  norm_num

/-- Over `ℤ`, `SymplecticHeisenberg ℤ 1` has exact nilpotency class `2`. -/
theorem nilpotencyClass_int_one :
    Group.nilpotencyClass (SymplecticHeisenberg ℤ 1) = 2 := by
  refine le_antisymm nilpotencyClass_le_two ?_
  by_contra hlt
  have hle : Group.nilpotencyClass (SymplecticHeisenberg ℤ 1) ≤ 1 := by omega
  have h1 : (⊤ : Subgroup (SymplecticHeisenberg ℤ 1)).lowerCentralSeries 1 = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hle
  rw [Subgroup.top_lowerCentralSeries_one, commutator_eq_bot_iff] at h1
  exact not_isMulCommutative_int h1

/-- In `SymplecticHeisenberg ℤ 1`, every element of the derived subgroup has even `t`-coordinate,
so `mk1 0 0 1` is not in the commutator subgroup. -/
theorem mk1_zero_zero_one_notMem_commutator_int :
    mk1 (0 : ℤ) 0 1 ∉ commutator (SymplecticHeisenberg ℤ 1) := by
  have heven : ∀ g ∈ commutator (SymplecticHeisenberg ℤ 1), Even g.t := by
    intro g hg
    rw [commutator_eq_closure] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, b, rfl⟩ := hx
      rw [commutatorElement_eq]
      exact even_two_mul _
    | one => exact ⟨0, rfl⟩
    | mul x y hxmem _ hx hy =>
      have hxz : x ∈ zAxis :=
        commutator_le_zAxis (commutator_eq_closure (SymplecticHeisenberg ℤ 1) ▸ hxmem)
      obtain ⟨hx0, hy0⟩ := mem_zAxis_iff.mp hxz
      simp only [mul_t, hx0, hy0, zero_dotProduct, sub_self, add_zero]
      exact hx.add hy
    | inv x _ hx => exact hx.neg
  intro hmem
  obtain ⟨k, hk⟩ := heven (mk1 0 0 1) hmem
  simp only [mk1_t] at hk
  omega

/-- Over `ℤ`, the derived subgroup of `SymplecticHeisenberg ℤ 1` is strictly contained in `zAxis`,
showing that `IsUnit (2 : R)` in `commutator_eq_zAxis` cannot be weakened to regularity of `2`. -/
theorem commutator_lt_zAxis_int :
    commutator (SymplecticHeisenberg ℤ 1) < zAxis :=
  lt_of_le_of_ne commutator_le_zAxis fun heq ↦
    mk1_zero_zero_one_notMem_commutator_int (heq ▸ ⟨rfl, rfl⟩)

/-- Over `ZMod 2`, `SymplecticHeisenberg (ZMod 2) n` is commutative for every `n : ℕ`. -/
theorem isMulCommutative_zmod_two (n : ℕ) :
    IsMulCommutative (SymplecticHeisenberg (ZMod 2) n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact instIsMulCommutativeZero
  · exact (isMulCommutative_iff_of_pos hn).mpr (by decide)

/-- Over `ZMod 2`, the center of `SymplecticHeisenberg (ZMod 2) n` is the whole group, showing
that the injectivity hypothesis on `2 * ·` in `center_eq_zAxis_of_two_mul_injective` is sharp. -/
theorem center_zmod_two (n : ℕ) :
    Subgroup.center (SymplecticHeisenberg (ZMod 2) n) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  rw [mem_center_iff]
  constructor <;> intro _ <;> simp [show (2 : ZMod 2) = 0 from by decide]

end Witnesses

end SymplecticHeisenberg
