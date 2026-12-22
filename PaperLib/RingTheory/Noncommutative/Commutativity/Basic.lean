module

public import PaperLib.GroupTheory.Semigroup.Monogenic
public import PaperLib.RingTheory.Nilpotent.ReducedHierarchy
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.RingTheory.NonUnitalSubring.Basic

import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic.Abel

/-!
# Commutativity Criteria for Non-Unital Rings: Reversible, Reduced, and $n$-Potent Rings

This module provides reusable non-unital ring commutativity infrastructure built on
`NonUnitalRing`, `Semigroup.ppow`, `Ring.IsReversible`, and `NonUnitalSubring.center`:

- **Non-unital reduced rings** (`PaperLib.Ring.IsNonUnitalReduced`): the condition
  $x^2 = 0 \implies x = 0$ for non-unital associative rings (equivalent to having no nonzero
  nilpotent positive powers), together with `PaperLib.Ring.IsNonUnitalReduced.toIsReversible`,
  isomorphism/product invariance, and agreement with Mathlib's `IsReduced` on unital rings.
- **Potent and $n$-potent rings** (`PaperLib.Ring.IsPotent`, `PaperLib.Ring.IsNPotent`): rings in
  which every element satisfies $x^n = x$ for some $n > 1$ (resp. a fixed $n > 1$), showing every
  potent ring is non-unital reduced and reversible, and every even-exponent $n$-potent ring
  satisfies $2x = 0$.
- **Centrality lemmas**:
  - In a reversible non-unital ring, every idempotent is central
    (`PaperLib.IsIdempotentElem.mem_center_of_isReversible`).
  - In a reduced non-unital ring, any element satisfying $c^2 = t \cdot c$ for $t \in \mathbb{Z}$ is
    central (`PaperLib.Ring.mem_center_of_sq_eq_zsmul`), and any $n$-potent element $c$ ($n > 1$)
    yields a central idempotent $c^{n - 1}$
    (`PaperLib.Ring.isIdempotentElem_ppow_pred_of_ppow_eq`,
    `PaperLib.Ring.ppow_pred_mem_center_of_ppow_eq`).
  - **Buckley's lemma** (`PaperLib.Ring.ppow_mem_center_of_isNPotent_two_mul_add_one`): in a
    $(2k + 1)$-potent non-unital ring ($k \ge 1$), $x^k \in Z(R)$ for all $x \in R$.
  - **Anticommutator and quadratic centrality criteria**: if $k(xy + yx) \in Z(R)$ for all
    $x, y \in R$, then $kx^2 \in Z(R)$
    (`PaperLib.Ring.zsmul_sq_mem_center_of_anticommutator_mem_center`), and if $x^2 + x \in Z(R)$
    for all $x \in R$, then $R$ is commutative
    (`PaperLib.Ring.mul_comm_of_sq_add_self_mem_center`).
  - **Two-power binomial parity** (`PaperLib.Nat.even_choose_two_pow`) and characteristic-2
    Freshman's dream (`PaperLib.Ring.add_ppow_two_pow_of_two_nsmul_eq_zero`) for commuting elements
    in a non-unital ring satisfying $2x = 0$.

## Main declarations

- `PaperLib.Ring.IsNonUnitalReduced`, `PaperLib.Ring.isNonUnitalReduced_iff`,
  `PaperLib.Ring.isNonUnitalReduced_iff_forall_ppow_eq_zero`,
  `PaperLib.Ring.isNonUnitalReduced_iff_isReduced`,
  `PaperLib.Ring.IsNonUnitalReduced.toIsReversible`.
- `PaperLib.Ring.IsPotent`, `PaperLib.Ring.IsNPotent`, `PaperLib.Ring.IsNPotent.toIsPotent`,
  `PaperLib.Ring.IsPotent.toIsNonUnitalReduced`, `PaperLib.Ring.IsPotent.toIsReversible`,
  `PaperLib.Ring.IsNPotent.two_nsmul_eq_zero_of_even`.
- `PaperLib.IsIdempotentElem.mem_center_of_isReversible`,
  `PaperLib.Ring.mem_center_of_sq_eq_zsmul`,
  `PaperLib.Ring.isIdempotentElem_ppow_pred_of_ppow_eq`,
  `PaperLib.Ring.ppow_pred_mem_center_of_ppow_eq`,
  `PaperLib.Ring.ppow_mem_center_of_isNPotent_two_mul_add_one`.
- `PaperLib.Ring.zsmul_sq_mem_center_of_anticommutator_mem_center`,
  `PaperLib.Ring.mul_comm_of_sq_add_self_mem_center`, `PaperLib.Nat.even_choose_two_pow`,
  `PaperLib.Ring.add_ppow_two_pow_of_two_nsmul_eq_zero`.

## References

* Michael Kinyon, Desmond MacHale, *Elementary proofs of ring commutativity theorems*,
  arXiv:2601.12599 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Semigroup

namespace Ring

/-! ### Non-Unital Reduced, Potent, and $n$-Potent Rings -/

section ReducedPotentDefs

variable (R : Type*)

/-- A magma with zero `R` is *non-unital reduced* if `x * x = 0` implies `x = 0` for all `x : R`.
For associative non-unital rings, this is equivalent to having no nonzero nilpotent positive powers,
and on unital monoids with zero it coincides with Mathlib's `IsReduced R`. -/
class IsNonUnitalReduced [Mul R] [Zero R] : Prop where
  /-- No nonzero element has zero square. -/
  eq_zero_of_mul_self_eq_zero : ∀ ⦃x : R⦄, x * x = 0 → x = 0

/-- A semigroup `R` is *potent* (a Jacobson $J$-ring when `R` is a ring) if for every `x : R`
there exists `n : ℕ+` with `1 < n` such that `ppow x n = x`. -/
class IsPotent [Semigroup R] : Prop where
  /-- Every element equals some strict positive power of itself. -/
  exists_ppow_eq : ∀ x : R, ∃ n : ℕ+, 1 < n ∧ ppow x n = x

/-- A semigroup `R` is *$n$-potent* (for a fixed `n : ℕ+` with `1 < n`) if `ppow x n = x` for
every `x : R`. -/
class IsNPotent [Semigroup R] (n : ℕ+) : Prop where
  /-- The exponent satisfies `1 < n`. -/
  one_lt : 1 < n
  /-- Every element satisfies `x ^ n = x`. -/
  ppow_eq : ∀ x : R, ppow x n = x

end ReducedPotentDefs

section ReducedAPI

variable {R : Type*}

/-- Characterization of `PaperLib.Ring.IsNonUnitalReduced R`. -/
@[grind =] theorem isNonUnitalReduced_iff [Mul R] [Zero R] :
    IsNonUnitalReduced R ↔ ∀ ⦃x : R⦄, x * x = 0 → x = 0 :=
  ⟨fun h ↦ h.eq_zero_of_mul_self_eq_zero, fun h ↦ ⟨h⟩⟩

/-- In a non-unital reduced magma with zero, `x * x = 0` forces `x = 0`. -/
theorem eq_zero_of_mul_self_eq_zero [Mul R] [Zero R] [IsNonUnitalReduced R] {x : R}
    (hx : x * x = 0) : x = 0 :=
  IsNonUnitalReduced.eq_zero_of_mul_self_eq_zero hx

/-- In a non-unital reduced semigroup with zero, any element with a vanishing positive power is
zero. -/
theorem eq_zero_of_ppow_eq_zero [SemigroupWithZero R] [IsNonUnitalReduced R] {x : R} {n : ℕ+}
    (hn : ppow x n = 0) : x = 0 := by
  have hmain : ∀ m : ℕ, ∀ y : R, ppow y (⟨m + 1, Nat.succ_pos m⟩ : ℕ+) = 0 → y = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro y hy
      rcases m with _ | m
      · simpa using hy
      · let r : ℕ+ := ⟨(m + 1) / 2 + 1, Nat.succ_pos _⟩
        let s : ℕ+ := ⟨2 * ((m + 1) / 2) + 2, Nat.succ_pos _⟩
        let t : ℕ+ := ⟨m + 2, Nat.succ_pos _⟩
        have hrs : r + r = s := PNat.eq (by
          rw [PNat.add_coe]
          change ((m + 1) / 2 + 1) + ((m + 1) / 2 + 1) = 2 * ((m + 1) / 2) + 2
          omega)
        have h2 : ppow y r * ppow y r = 0 := by
          rw [← ppow_add, hrs]
          have hle : m + 2 ≤ 2 * ((m + 1) / 2) + 2 := by omega
          rcases eq_or_lt_of_le hle with heq | hlt
          · have hst : s = t := PNat.eq (by change 2 * ((m + 1) / 2) + 2 = m + 2; omega)
            rw [hst]
            exact hy
          · let d : ℕ+ := ⟨2 * ((m + 1) / 2) + 2 - (m + 2), Nat.sub_pos_of_lt hlt⟩
            have hadd : s = t + d := PNat.eq (by
              rw [PNat.add_coe]
              change 2 * ((m + 1) / 2) + 2 = (m + 2) + (2 * ((m + 1) / 2) + 2 - (m + 2))
              omega)
            rw [hadd, ppow_add, hy, zero_mul]
        exact ih ((m + 1) / 2) (by omega) y (eq_zero_of_mul_self_eq_zero h2)
  have hne : n = (⟨(n : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) :=
    PNat.eq (by have := n.pos; change (n : ℕ) = (n : ℕ) - 1 + 1; omega)
  exact hmain ((n : ℕ) - 1) x (hne ▸ hn)

/-- A semigroup with zero is non-unital reduced if and only if it has no nonzero element with a
vanishing positive power. -/
theorem isNonUnitalReduced_iff_forall_ppow_eq_zero [SemigroupWithZero R] :
    IsNonUnitalReduced R ↔ ∀ ⦃x : R⦄ (n : ℕ+), ppow x n = 0 → x = 0 :=
  ⟨fun _ _ _ h ↦ eq_zero_of_ppow_eq_zero h,
   fun h ↦ ⟨fun x hx ↦ h 2 (by simpa [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ] using hx)⟩⟩

/-- On any unital `MonoidWithZero`, `PaperLib.Ring.IsNonUnitalReduced R` is equivalent to
Mathlib's `IsReduced R`. -/
theorem isNonUnitalReduced_iff_isReduced [MonoidWithZero R] :
    IsNonUnitalReduced R ↔ IsReduced R := by
  constructor
  · intro _
    refine ⟨fun x ⟨n, hn⟩ ↦ ?_⟩
    rcases n with _ | n
    · have h10 : (1 : R) = 0 := by simpa using hn
      calc x = x * 1 := (mul_one x).symm
        _ = x * 0 := by rw [h10]
        _ = 0 := mul_zero x
    · let np : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      have hpp : ppow x np = 0 := by
        rw [ppow_eq_pow]
        exact hn
      exact eq_zero_of_ppow_eq_zero hpp
  · intro _
    exact ⟨fun x hx ↦ IsReduced.eq_zero x ⟨2, by simpa [sq] using hx⟩⟩

/-- Every unital reduced `MonoidWithZero` is non-unital reduced. -/
instance instIsNonUnitalReducedOfIsReduced [MonoidWithZero R] [IsReduced R] :
    IsNonUnitalReduced R :=
  isNonUnitalReduced_iff_isReduced.mpr inferInstance

/-- Every non-unital reduced semigroup with zero is reversible (`x * y = 0 → y * x = 0`). -/
theorem isReversible_of_isNonUnitalReduced [SemigroupWithZero R] [IsNonUnitalReduced R] :
    _root_.Ring.IsReversible R :=
  ⟨fun {x y} hxy ↦ eq_zero_of_mul_self_eq_zero <| by
    calc (y * x) * (y * x) = y * (x * y) * x := by simp only [mul_assoc]
      _ = 0 := by rw [hxy, mul_zero, zero_mul]⟩

/-- Every non-unital reduced semigroup with zero is reversible. -/
instance IsNonUnitalReduced.toIsReversible [SemigroupWithZero R] [IsNonUnitalReduced R] :
    _root_.Ring.IsReversible R :=
  isReversible_of_isNonUnitalReduced

/-- Non-unital reducedness is preserved by multiplicative isomorphisms preserving zero. -/
theorem isNonUnitalReduced_of_mulEquiv {S : Type*} [MulZeroClass R] [MulZeroClass S]
    (e : R ≃* S) (he0 : e 0 = 0) [IsNonUnitalReduced S] : IsNonUnitalReduced R :=
  ⟨fun {x} hx ↦ e.injective <| by
    rw [he0]
    exact eq_zero_of_mul_self_eq_zero (by rw [← map_mul, hx, he0])⟩

/-- Products of non-unital reduced magmas with zero are non-unital reduced. -/
instance instIsNonUnitalReducedProd {S : Type*} [Mul R] [Zero R] [Mul S] [Zero S]
    [IsNonUnitalReduced R] [IsNonUnitalReduced S] : IsNonUnitalReduced (R × S) :=
  ⟨fun {_} hp ↦ Prod.ext (eq_zero_of_mul_self_eq_zero (congrArg Prod.fst hp))
    (eq_zero_of_mul_self_eq_zero (congrArg Prod.snd hp))⟩

end ReducedAPI

section PotentAPI

variable {R : Type*}

/-- Characterization of `PaperLib.Ring.IsPotent R`. -/
@[grind =] theorem isPotent_iff [Semigroup R] :
    IsPotent R ↔ ∀ x : R, ∃ n : ℕ+, 1 < n ∧ ppow x n = x :=
  ⟨fun h ↦ h.exists_ppow_eq, fun h ↦ ⟨h⟩⟩

/-- Characterization of `PaperLib.Ring.IsNPotent R n`. -/
@[grind =] theorem isNPotent_iff [Semigroup R] (n : ℕ+) :
    IsNPotent R n ↔ 1 < n ∧ ∀ x : R, ppow x n = x :=
  ⟨fun h ↦ ⟨h.one_lt, h.ppow_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Every $n$-potent semigroup is potent. -/
theorem IsNPotent.toIsPotent [Semigroup R] (n : ℕ+) [IsNPotent R n] : IsPotent R :=
  ⟨fun x ↦ ⟨n, IsNPotent.one_lt (R := R) (n := n), IsNPotent.ppow_eq x⟩⟩

/-- Every potent semigroup with zero is non-unital reduced. -/
theorem isNonUnitalReduced_of_isPotent [SemigroupWithZero R] [IsPotent R] :
    IsNonUnitalReduced R := by
  refine ⟨fun {x} hx ↦ ?_⟩
  obtain ⟨n, hn, hxn⟩ := IsPotent.exists_ppow_eq x
  rcases eq_or_lt_of_le (show (2 : ℕ+) ≤ n from hn) with rfl | h2lt
  · rw [← hxn]
    simpa [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ] using hx
  · have h2lt_nat : 2 < (n : ℕ) := h2lt
    let m : ℕ+ := ⟨(n : ℕ) - 2, Nat.sub_pos_of_lt h2lt_nat⟩
    have hn_eq : n = 2 + m := PNat.eq (by
      rw [PNat.add_coe]; change (n : ℕ) = 2 + ((n : ℕ) - 2); omega)
    rw [← hxn, hn_eq, ppow_add, show ppow x 2 = x * x from by
      simp [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ], hx, zero_mul]

/-- Every potent semigroup with zero is non-unital reduced. -/
instance IsPotent.toIsNonUnitalReduced [SemigroupWithZero R] [IsPotent R] :
    IsNonUnitalReduced R :=
  isNonUnitalReduced_of_isPotent

/-- Every potent semigroup with zero is reversible. -/
theorem isReversible_of_isPotent [SemigroupWithZero R] [IsPotent R] :
    _root_.Ring.IsReversible R :=
  isReversible_of_isNonUnitalReduced

/-- Every potent semigroup with zero is reversible. -/
instance IsPotent.toIsReversible [SemigroupWithZero R] [IsPotent R] :
    _root_.Ring.IsReversible R :=
  isReversible_of_isPotent

/-- Positive powers of `-x` in a non-unital ring satisfy `(-x)^n = x^n` when `n` is even. -/
theorem ppow_neg_of_even [NonUnitalRing R] (x : R) {n : ℕ+} (hn : Even (n : ℕ)) :
    ppow (-x) n = ppow x n := by
  obtain ⟨k, hk⟩ := hn
  have hkpos : 0 < k := by have := n.pos; omega
  let kp : ℕ+ := ⟨k, hkpos⟩
  have hneq : n = 2 * kp := PNat.eq (by
    rw [PNat.mul_coe]; change (n : ℕ) = 2 * k; omega)
  rw [hneq, ppow_mul, ppow_mul, show ppow (-x) 2 = (-x) * (-x) from by
    simp [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ], neg_mul_neg,
    show x * x = ppow x 2 from by simp [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ]]

/-- In an $n$-potent non-unital ring with $n > 1$ even, $2x = 0$ for all $x \in R$. -/
theorem IsNPotent.two_nsmul_eq_zero_of_even [NonUnitalRing R] (n : ℕ+) [IsNPotent R n]
    (hn : Even (n : ℕ)) (x : R) : 2 • x = 0 := by
  have hneg : -x = x := by
    calc -x = ppow (-x) n := (IsNPotent.ppow_eq (-x)).symm
      _ = ppow x n := ppow_neg_of_even x hn
      _ = x := IsNPotent.ppow_eq x
  rw [two_nsmul]
  calc x + x = -x + x := by rw [hneg]
    _ = 0 := neg_add_cancel x

/-- In an $n$-potent non-unital ring with $n > 1$ even, $-x = x$ for all $x \in R$. -/
theorem IsNPotent.neg_eq_self_of_even [NonUnitalRing R] (n : ℕ+) [IsNPotent R n]
    (hn : Even (n : ℕ)) (x : R) : -x = x := by
  calc -x = ppow (-x) n := (IsNPotent.ppow_eq (-x)).symm
    _ = ppow x n := ppow_neg_of_even x hn
    _ = x := IsNPotent.ppow_eq x

end PotentAPI

/-! ### Centrality Lemmas in Reversible, Reduced, and $n$-Potent Non-Unital Rings -/

end Ring

section Centrality

variable {R : Type*}

/-- In any reversible non-unital ring, every idempotent element is central. -/
theorem IsIdempotentElem.mem_center_of_isReversible [NonUnitalRing R]
    [_root_.Ring.IsReversible R] {e : R} (he : IsIdempotentElem e) :
    e ∈ NonUnitalSubring.center R := by
  rw [NonUnitalSubring.mem_center_iff]
  intro x
  have h1 : e * (x - e * x) = 0 := by
    rw [mul_sub, ← mul_assoc, he.eq, sub_self]
  have h2 : (x - x * e) * e = 0 := by
    rw [sub_mul, mul_assoc, he.eq, sub_self]
  have h1' : (x - e * x) * e = 0 := _root_.Ring.IsReversible.mul_zero_comm h1
  have h2' : e * (x - x * e) = 0 := _root_.Ring.IsReversible.mul_zero_comm h2
  have hxe : x * e = e * x * e := sub_eq_zero.mp (by simpa [sub_mul] using h1')
  have hex : e * x = e * x * e := sub_eq_zero.mp (by simpa [mul_sub, mul_assoc] using h2')
  exact hxe.trans hex.symm

namespace Ring

/-- In a non-unital reduced ring, if `c * c = t • c` for some integer `t : ℤ`, then `c` is central.
-/
theorem mem_center_of_sq_eq_zsmul [NonUnitalRing R] [IsNonUnitalReduced R] {c : R} {t : ℤ}
    (hc : c * c = t • c) : c ∈ NonUnitalSubring.center R := by
  rw [NonUnitalSubring.mem_center_iff]
  intro x
  have hcc : c * c * x * c = c * x * (c * c) := by
    rw [hc, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc]
  have hcomm_c : c * ⁅c, x⁆ * c = 0 := by
    calc c * ⁅c, x⁆ * c = c * (c * x - x * c) * c := rfl
      _ = c * c * x * c - c * x * (c * c) := by
          rw [mul_sub, sub_mul]; simp only [mul_assoc]
      _ = 0 := sub_eq_zero.mpr hcc
  have hc_lie : c * ⁅c, x⁆ = 0 := eq_zero_of_mul_self_eq_zero <| by
    calc (c * ⁅c, x⁆) * (c * ⁅c, x⁆) = (c * ⁅c, x⁆ * c) * ⁅c, x⁆ := by simp only [mul_assoc]
      _ = 0 := by rw [hcomm_c, zero_mul]
  have hlie_c : ⁅c, x⁆ * c = 0 := eq_zero_of_mul_self_eq_zero <| by
    calc (⁅c, x⁆ * c) * (⁅c, x⁆ * c) = ⁅c, x⁆ * (c * ⁅c, x⁆ * c) := by simp only [mul_assoc]
      _ = 0 := by rw [hcomm_c, mul_zero]
  have hic1 : x * c * ⁅c, x⁆ = 0 := by rw [mul_assoc, hc_lie, mul_zero]
  have hic2 : ⁅c, x⁆ * c * x = 0 := by rw [hlie_c, zero_mul]
  have hic3 : ⁅c, x⁆ * x * c = 0 := by
    have hrev := _root_.Ring.IsReversible.mul_zero_comm hic1
    simpa only [mul_assoc] using hrev
  have hsq : ⁅c, x⁆ * ⁅c, x⁆ = 0 := by
    calc ⁅c, x⁆ * ⁅c, x⁆ = ⁅c, x⁆ * (c * x - x * c) := rfl
      _ = ⁅c, x⁆ * c * x - ⁅c, x⁆ * x * c := by rw [mul_sub, mul_assoc, mul_assoc]
      _ = 0 - 0 := by rw [hic2, hic3]
      _ = 0 := sub_self 0
  have hlie0 : ⁅c, x⁆ = 0 := eq_zero_of_mul_self_eq_zero hsq
  exact (sub_eq_zero.mp hlie0).symm

/-- If `c` satisfies `ppow c n = c` for `1 < n` in a semigroup, then `ppow c ⟨n - 1, _⟩` is
idempotent. -/
theorem isIdempotentElem_ppow_pred_of_ppow_eq [Semigroup R] {c : R} {n : ℕ+} (hn : 1 < n)
    (hc : ppow c n = c) :
    IsIdempotentElem (ppow c (⟨(n : ℕ) - 1, Nat.sub_pos_of_lt hn⟩ : ℕ+)) := by
  let p : ℕ+ := ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt hn⟩
  change ppow c p * ppow c p = ppow c p
  rcases eq_or_lt_of_le (show (2 : ℕ+) ≤ n from hn) with rfl | h2lt
  · have h1 : p = 1 := PNat.eq (by change ((2 : ℕ+) : ℕ) - 1 = 1; rfl)
    rw [h1, ppow_one]
    simpa [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ] using hc
  · have h2lt_nat : 2 < (n : ℕ) := h2lt
    let m : ℕ+ := ⟨(n : ℕ) - 2, Nat.sub_pos_of_lt h2lt_nat⟩
    have hpp : p + p = n + m := PNat.eq (by
      rw [PNat.add_coe, PNat.add_coe]
      change ((n : ℕ) - 1) + ((n : ℕ) - 1) = (n : ℕ) + ((n : ℕ) - 2)
      omega)
    have h1m : 1 + m = p := PNat.eq (by
      rw [PNat.add_coe, PNat.one_coe]; change 1 + ((n : ℕ) - 2) = (n : ℕ) - 1; omega)
    calc ppow c p * ppow c p = ppow c (p + p) := (ppow_add c p p).symm
      _ = ppow c (n + m) := by rw [hpp]
      _ = ppow c n * ppow c m := ppow_add c n m
      _ = c * ppow c m := by rw [hc]
      _ = ppow c 1 * ppow c m := rfl
      _ = ppow c (1 + m) := (ppow_add c 1 m).symm
      _ = ppow c p := by rw [h1m]

/-- In a non-unital reduced ring, if `ppow c n = c` for `1 < n`, then `ppow c ⟨n - 1, _⟩` is a
central idempotent. -/
theorem ppow_pred_mem_center_of_ppow_eq [NonUnitalRing R] [IsNonUnitalReduced R] {c : R} {n : ℕ+}
    (hn : 1 < n) (hc : ppow c n = c) :
    ppow c (⟨(n : ℕ) - 1, Nat.sub_pos_of_lt hn⟩ : ℕ+) ∈ NonUnitalSubring.center R :=
  PaperLib.IsIdempotentElem.mem_center_of_isReversible
    (isIdempotentElem_ppow_pred_of_ppow_eq hn hc)

/-- **Buckley's lemma**: in a $(2k + 1)$-potent non-unital ring ($k \ge 1$), the $k$-th positive
power $x^k$ is central for every $x \in R$. -/
theorem ppow_mem_center_of_isNPotent_two_mul_add_one [NonUnitalRing R] (k : ℕ+)
    [IsNPotent R (2 * k + 1)] (x : R) : ppow x k ∈ NonUnitalSubring.center R := by
  have : IsPotent R := IsNPotent.toIsPotent (2 * k + 1)
  have h1lt : (1 : ℕ+) < 2 * k + 1 := by
    change 1 < ((2 * k + 1 : ℕ+) : ℕ)
    rw [PNat.add_coe, PNat.mul_coe, PNat.one_coe]
    have := k.pos
    change 1 < 2 * (k : ℕ) + 1
    omega
  let p2k : ℕ+ := ⟨((2 * k + 1 : ℕ+) : ℕ) - 1, Nat.sub_pos_of_lt h1lt⟩
  have hpred : p2k = 2 * k := PNat.eq (by
    change ((2 * k + 1 : ℕ+) : ℕ) - 1 = ((2 * k : ℕ+) : ℕ)
    rw [PNat.add_coe, PNat.one_coe]; omega)
  have h2k_idem : IsIdempotentElem (ppow x (2 * k)) := by
    rw [← hpred]
    exact isIdempotentElem_ppow_pred_of_ppow_eq h1lt (IsNPotent.ppow_eq x)
  have h2k_center : ppow x (2 * k) ∈ NonUnitalSubring.center R :=
    PaperLib.IsIdempotentElem.mem_center_of_isReversible h2k_idem
  have h3k : ppow x (3 * k) = ppow x k := by
    rcases eq_or_lt_of_le (show (1 : ℕ+) ≤ k from k.pos) with rfl | h1k
    · simpa [show (3 * 1 : ℕ+) = 2 * 1 + 1 from rfl] using IsNPotent.ppow_eq (n := 2 * 1 + 1) x
    · have h1k_nat : 1 < (k : ℕ) := h1k
      let km : ℕ+ := ⟨(k : ℕ) - 1, Nat.sub_pos_of_lt h1k_nat⟩
      have h3k_eq : 3 * k = (2 * k + 1) + km := PNat.eq (by
        rw [PNat.mul_coe, PNat.add_coe, PNat.add_coe, PNat.mul_coe, PNat.one_coe]
        change 3 * (k : ℕ) = 2 * (k : ℕ) + 1 + ((k : ℕ) - 1); omega)
      have h1km : 1 + km = k := PNat.eq (by
        rw [PNat.add_coe, PNat.one_coe]; change 1 + ((k : ℕ) - 1) = (k : ℕ); omega)
      calc ppow x (3 * k) = ppow x ((2 * k + 1) + km) := by rw [h3k_eq]
        _ = ppow x (2 * k + 1) * ppow x km := ppow_add x (2 * k + 1) km
        _ = x * ppow x km := by rw [IsNPotent.ppow_eq (n := 2 * k + 1) x]
        _ = ppow x 1 * ppow x km := rfl
        _ = ppow x (1 + km) := (ppow_add x 1 km).symm
        _ = ppow x k := by rw [h1km]
  have hsq : (ppow x (2 * k) + ppow x k) * (ppow x (2 * k) + ppow x k) =
      (2 : ℤ) • (ppow x (2 * k) + ppow x k) := by
    have h2k_k : ppow x (2 * k) * ppow x k = ppow x k := by
      rw [← ppow_add, show 2 * k + k = 3 * k from PNat.eq (by
        rw [PNat.add_coe, PNat.mul_coe, PNat.mul_coe]; change 2 * (k : ℕ) + k = 3 * k; omega), h3k]
    have hk_2k : ppow x k * ppow x (2 * k) = ppow x k := by
      rw [← ppow_add, show k + 2 * k = 3 * k from PNat.eq (by
        rw [PNat.add_coe, PNat.mul_coe, PNat.mul_coe]; change (k : ℕ) + 2 * k = 3 * k; omega), h3k]
    have hk_k : ppow x k * ppow x k = ppow x (2 * k) := by
      rw [← ppow_add, show k + k = 2 * k from PNat.eq (by
        rw [PNat.add_coe, PNat.mul_coe]; change (k : ℕ) + k = 2 * k; omega)]
    rw [add_mul, mul_add, mul_add, h2k_idem.eq, h2k_k, hk_2k, hk_k, two_zsmul]
    abel
  have hsum_center : ppow x (2 * k) + ppow x k ∈ NonUnitalSubring.center R :=
    mem_center_of_sq_eq_zsmul hsq
  have hsub : ppow x k = (ppow x (2 * k) + ppow x k) - ppow x (2 * k) := by abel
  rw [hsub]
  exact sub_mem hsum_center h2k_center

/-- If `k • (x * y + y * x)` is central for all `x, y : R` in a non-unital ring, then `k • (x * x)`
is central for all `x : R`. -/
theorem zsmul_sq_mem_center_of_anticommutator_mem_center [NonUnitalRing R] (k : ℤ)
    (h : ∀ x y : R, k • (x * y + y * x) ∈ NonUnitalSubring.center R) (x : R) :
    k • (x * x) ∈ NonUnitalSubring.center R := by
  rw [NonUnitalSubring.mem_center_iff]
  intro y
  have hc := NonUnitalSubring.mem_center_iff.mp (h x y) x
  have h1 : x * (k • (x * y + y * x)) = k • (x * x) * y + k • (x * y * x) := by
    rw [mul_smul_comm, mul_add, smul_add, smul_mul_assoc, mul_assoc, mul_assoc]
  have h2 : k • (x * y + y * x) * x = k • (x * y * x) + y * (k • (x * x)) := by
    rw [smul_mul_assoc, add_mul, smul_add, mul_smul_comm, mul_assoc, mul_assoc, add_comm]
  have heq : k • (x * x) * y + k • (x * y * x) = k • (x * y * x) + y * (k • (x * x)) := by
    rw [← h1, hc, h2]
  rw [add_comm (k • (x * y * x))] at heq
  exact (add_right_cancel heq).symm

/-- If `x * x + x` is central for every `x : R` in a non-unital ring `R`, then `R` is commutative.
-/
theorem mul_comm_of_sq_add_self_mem_center [NonUnitalRing R]
    (h : ∀ x : R, x * x + x ∈ NonUnitalSubring.center R) (x y : R) : x * y = y * x := by
  have hanti : ∀ a b : R, (1 : ℤ) • (a * b + b * a) ∈ NonUnitalSubring.center R := by
    intro a b
    rw [one_zsmul]
    have hsum := h (a + b)
    have hsplit : a * b + b * a = ((a + b) * (a + b) + (a + b)) - (a * a + a) - (b * b + b) := by
      simp only [add_mul, mul_add]; abel
    rw [hsplit]
    exact sub_mem (sub_mem hsum (h a)) (h b)
  have hsq : x * x ∈ NonUnitalSubring.center R := by
    simpa only [one_zsmul] using zsmul_sq_mem_center_of_anticommutator_mem_center 1 hanti x
  have hx : x ∈ NonUnitalSubring.center R := by
    have : x = (x * x + x) - x * x := by abel
    rw [this]
    exact sub_mem (h x) hsq
  exact (NonUnitalSubring.mem_center_iff.mp hx y).symm

end Ring

end Centrality

/-! ### Power-of-Two Binomial Parity and Characteristic-2 Freshman's Dream -/

section PowerOfTwoBinomial

/-- For any power of two $2^m$ and any $0 < k < 2^m$, the binomial coefficient
$\binom{2^m}{k}$ is even. -/
theorem Nat.even_choose_two_pow {m k : ℕ} (hk0 : k ≠ 0) (hklt : k < 2 ^ m) :
    Even ((2 ^ m).choose k) :=
  even_iff_two_dvd.mpr (Nat.Prime.dvd_choose_pow Nat.prime_two hk0 hklt.ne)

namespace Ring

/-- In a non-unital ring satisfying `2 • z = 0` for all `z : R`, commuting elements satisfy
`(x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m)` for every `m : ℕ`. -/
theorem add_ppow_two_pow_of_two_nsmul_eq_zero {R : Type*} [NonUnitalRing R]
    (h2 : ∀ z : R, 2 • z = 0) {x y : R} (hxy : x * y = y * x) (m : ℕ) :
    ppow (x + y) (⟨2 ^ m, Nat.two_pow_pos m⟩ : ℕ+) =
      ppow x (⟨2 ^ m, Nat.two_pow_pos m⟩ : ℕ+) + ppow y (⟨2 ^ m, Nat.two_pow_pos m⟩ : ℕ+) := by
  induction m with
  | zero =>
    change ppow (x + y) 1 = ppow x 1 + ppow y 1
    simp
  | succ m ih =>
    let pm : ℕ+ := ⟨2 ^ m, Nat.two_pow_pos m⟩
    let pm1 : ℕ+ := ⟨2 ^ (m + 1), Nat.two_pow_pos (m + 1)⟩
    have hpow : pm1 = pm + pm := PNat.eq (by
      rw [PNat.add_coe]; change 2 ^ (m + 1) = 2 ^ m + 2 ^ m; rw [pow_succ, mul_two])
    have ih' : ppow (x + y) pm = ppow x pm + ppow y pm := ih
    have hcomm : ppow x pm * ppow y pm = ppow y pm * ppow x pm := by
      have hcomm_one : ∀ (a b : R), a * b = b * a → ∀ n : ℕ+, ppow a n * b = b * ppow a n := by
        intro a b hab n
        induction n using PNat.recOn with
        | one => simpa using hab
        | succ k ihk => rw [ppow_succ, mul_assoc, hab, ← mul_assoc, ihk, mul_assoc]
      exact (hcomm_one y (ppow x pm) (hcomm_one x y hxy pm).symm pm).symm
    set u := ppow x pm
    set v := ppow y pm
    have huv : u * v + v * u = 0 := by
      rw [hcomm, ← two_nsmul]
      exact h2 _
    change ppow (x + y) pm1 = ppow x pm1 + ppow y pm1
    calc ppow (x + y) pm1 = ppow (x + y) (pm + pm) := by rw [hpow]
      _ = (u + v) * (u + v) := by rw [ppow_add, ih']
      _ = u * u + (u * v + v * u) + v * v := by rw [add_mul, mul_add, mul_add]; abel
      _ = u * u + v * v := by rw [huv, add_zero]
      _ = ppow x (pm + pm) + ppow y (pm + pm) := by rw [ppow_add, ppow_add]
      _ = ppow x pm1 + ppow y pm1 := by rw [← hpow]

end Ring

end PowerOfTwoBinomial

end PaperLib
