/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Commutator.RelativeProbability
public import PaperLib.GroupTheory.Commutator.ThreeSubgroups
public import PaperLib.GroupTheory.Nilpotent.CentralSeries
public import PaperLib.GroupTheory.Nilpotent.LocallyNilpotent

import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup

/-!
# Lower Central Series Congruences, Quotient Factors, and Torsion Criteria

This module develops Mikhailov–Passi / Hall commutator congruences modulo terms of the zero-based
lower central series `(⊤ : Subgroup G).lowerCentralSeries n` (where `L 0 = ⊤` and
`L (n + 1) = ⁅L n, ⊤⁆`, corresponding to the one-based series $\Gamma_{n+1}(G)$), quotient
isomorphisms for lower central factors, Magnus–Karrass–Solitar Theorem 5.4 on simple commutator
generators of lower central quotients, a nilpotent finite-factor torsion criterion forcing
$[G, G] \le \tau(G)$, and concrete positive and sharpness witnesses on `DihedralGroup 4`,
`DihedralGroup 4 × Multiplicative ℤ`, and `TauCeti.HeisenbergGroup ℤ`.

## Main declarations

* **Commutator congruences modulo lower central terms**:
  `Commute.commutatorElement_zpow_left`, `Commute.commutatorElement_zpow_right`,
  `Subgroup.commutatorElement_mem_lowerCentralSeries`,
  `QuotientGroup.commute_mk_lowerCentralSeries_of_le`,
  `QuotientGroup.commute_mk_lowerCentralSeries`, `QuotientGroup.mk_mul_comm_lowerCentralSeries`,
  `QuotientGroup.mk_commutatorElement_mul_right_lowerCentralSeries`,
  `Subgroup.commutatorElement_mul_right_mul_inv_mem_lowerCentralSeries`,
  `QuotientGroup.mk_commutatorElement_mul_left_lowerCentralSeries`,
  `Subgroup.commutatorElement_mul_left_mul_inv_mem_lowerCentralSeries`,
  `QuotientGroup.mk_commutatorElement_zpow_left_lowerCentralSeries`,
  `QuotientGroup.mk_commutatorElement_zpow_left_lowerCentralSeries_top`,
  `Subgroup.commutatorElement_zpow_left_mul_inv_mem_lowerCentralSeries`,
  `QuotientGroup.mk_commutatorElement_zpow_right_lowerCentralSeries`,
  `QuotientGroup.mk_commutatorElement_zpow_right_lowerCentralSeries_top`,
  `Subgroup.commutatorElement_zpow_right_mul_inv_mem_lowerCentralSeries`.
* **Quotient compatibility and isomorphism for lower central factors**:
  `Subgroup.map_top_lowerCentralSeries_le`, `Subgroup.map_top_lowerCentralSeries_of_surjective`,
  `Subgroup.map_top_lowerCentralSeries_mk'`, `QuotientGroup.lowerCentralFactorMap`,
  `QuotientGroup.lowerCentralFactorEquivOfSurjective`,
  `QuotientGroup.lowerCentralFactorQuotientEquiv`.
* **Magnus–Karrass–Solitar Theorem 5.4**:
  `Subgroup.leftIteratedComm_const_eq_lowerCentralSeries`,
  `Group.leftIteratedComm_mem_lowerCentralSeries`,
  `QuotientGroup.instIsMulCommutativeLowerCentralFactor`,
  `QuotientGroup.isMulCommutative_lowerCentralSeries_quotient`,
  `Subgroup.lowerCentralSeries_eq_closure_leftIteratedComm_sup`,
  `QuotientGroup.closure_mk_leftIteratedComm_eq_top`,
  `Group.fg_quotient_lowerCentralSeries_of_finite`,
  `Group.instFGQuotientLowerCentralSeries`.
* **Nilpotent finite-factor torsion criterion**:
  `Subgroup.finite_lowerCentralSeries_of_finite_quotients`,
  `Subgroup.finite_lowerCentralSeries_one_of_finite_quotients`,
  `Subgroup.isMulTorsion_lowerCentralSeries_one_of_finite_quotients`,
  `Subgroup.isOfFinOrder_of_mem_lowerCentralSeries_one`,
  `Subgroup.lowerCentralSeries_one_le_periodicTorsion_of_finite_quotients`,
  `Subgroup.lowerCentralSeries_one_le_periodicTorsion`.
* **Concrete positive and sharpness witnesses**:
  `DihedralGroup.lowerCentralSeries_one_four_eq_zpowers_r_two`,
  `DihedralGroup.card_lowerCentralSeries_one_four`,
  `DihedralGroup.finite_quotient_lowerCentralSeries_four`,
  `DihedralGroup.nontrivial_quotient_lowerCentralSeries_one_four`,
  `DihedralGroup.lowerCentralSeries_one_le_periodicTorsion_four`,
  `DihedralGroup.lowerCentralQuotient_torsion_witness_four`,
  `Group.dihedralFour_prod_int_lowerCentralQuotient_witness`,
  `TauCeti.HeisenbergGroup.lowerCentralSeries_one_int_ne_bot`,
  `TauCeti.HeisenbergGroup.quotientLowerCentralSeriesOneMulEquivInt`,
  `TauCeti.HeisenbergGroup.instInfiniteQuotientLowerCentralSeriesOneInt`,
  `TauCeti.HeisenbergGroup.isMulTorsionFree_lowerCentralSeries_one_int`,
  `TauCeti.HeisenbergGroup.not_lowerCentralSeries_one_le_periodicTorsion_int`,
  `TauCeti.HeisenbergGroup.lowerCentralQuotient_sharpness_witness_int`.

## References

* Wagner C. Sgobbi, Dalton C. Silva, Daniel Vendrúscolo, *The $R_\infty$ property for nilpotent
  quotients of generalized solvable Baumslag-Solitar groups*, arXiv:2208.02647 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement

/-! ### 1. Commutator Congruences Modulo Lower Central Series Terms -/

namespace Commute

section ZPowCommutator

variable {G : Type*} [Group G]

/-- When $a$ commutes with $[a, b]$, integer powers linearize in the left argument:
$[a, b]^n = [a^n, b]$ for all $n \in \mathbb{Z}$. -/
theorem commutatorElement_zpow_left {a b : G} (h : Commute a ⁅a, b⁆) (n : ℤ) :
    ⁅a, b⁆ ^ n = ⁅a ^ n, b⁆ := by
  cases n with
  | ofNat k =>
    change ⁅a, b⁆ ^ (k : ℤ) = ⁅a ^ (k : ℤ), b⁆
    rw [zpow_natCast, zpow_natCast, h.commutatorElement_pow_left]
  | negSucc k =>
    have hk := h.commutatorElement_pow_left (k + 1)
    have hcomm : Commute (a ^ (k + 1)) (⁅a, b⁆ ^ (k + 1))⁻¹ :=
      ((h.pow_left (k + 1)).pow_right (k + 1)).inv_right
    rw [zpow_negSucc, zpow_negSucc, commutatorElement_inv_left,
      ← commutatorElement_inv (a ^ (k + 1)) b, ← hk,
      mul_assoc ((a ^ (k + 1))⁻¹), hcomm.symm.eq, inv_mul_cancel_left]

/-- When $b$ commutes with $[a, b]$, integer powers linearize in the right argument:
$[a, b]^n = [a, b^n]$ for all $n \in \mathbb{Z}$. -/
theorem commutatorElement_zpow_right {a b : G} (h : Commute b ⁅a, b⁆) (n : ℤ) :
    ⁅a, b⁆ ^ n = ⁅a, b ^ n⁆ := by
  cases n with
  | ofNat k =>
    change ⁅a, b⁆ ^ (k : ℤ) = ⁅a, b ^ (k : ℤ)⁆
    rw [zpow_natCast, zpow_natCast, h.commutatorElement_pow_right]
  | negSucc k =>
    have hk := h.commutatorElement_pow_right (k + 1)
    have hcomm : Commute (b ^ (k + 1)) (⁅a, b⁆ ^ (k + 1))⁻¹ :=
      ((h.pow_left (k + 1)).pow_right (k + 1)).inv_right
    rw [zpow_negSucc, zpow_negSucc, commutatorElement_inv_right,
      ← commutatorElement_inv a (b ^ (k + 1)), ← hk,
      mul_assoc ((b ^ (k + 1))⁻¹), hcomm.symm.eq, inv_mul_cancel_left]

end ZPowCommutator

end Commute

section LowerCentralCongruences

variable {G : Type*} [Group G]

namespace Subgroup

/-- Elementwise lower central commutator filtration: if $x \in \gamma_a(G)$ and $y \in \gamma_b(G)$,
then $[x, y] \in \gamma_{a + b + 1}(G)$. -/
theorem commutatorElement_mem_lowerCentralSeries {a b : ℕ} {x y : G}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries a)
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries b) :
    ⁅x, y⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (a + b + 1) :=
  commutator_lowerCentralSeries_le (⊤ : Subgroup G) a b (commutator_mem_commutator hx hy)

end Subgroup

namespace QuotientGroup

/-- Elements $x \in \gamma_a(G)$ and $y \in \gamma_b(G)$ commute in $G / \gamma_k(G)$ whenever
$k \le a + b + 1$. -/
theorem commute_mk_lowerCentralSeries_of_le {k a b : ℕ} {x y : G} (hk : k ≤ a + b + 1)
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries a)
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries b) :
    Commute (x : G ⧸ (⊤ : Subgroup G).lowerCentralSeries k)
      (y : G ⧸ (⊤ : Subgroup G).lowerCentralSeries k) :=
  QuotientGroup.commute_mk_iff.mpr <|
    (⊤ : Subgroup G).lowerCentralSeries_antitone hk
      (Subgroup.commutatorElement_mem_lowerCentralSeries hx hy)

/-- Elements $x \in \gamma_a(G)$ and $y \in \gamma_b(G)$ commute in $G / \gamma_{a + b + 1}(G)$. -/
theorem commute_mk_lowerCentralSeries {a b : ℕ} {x y : G}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries a)
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries b) :
    Commute (x : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + b + 1))
      (y : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + b + 1)) :=
  commute_mk_lowerCentralSeries_of_le le_rfl hx hy

/-- Equational form of `QuotientGroup.commute_mk_lowerCentralSeries`: $x y = y x$ in
$G / \gamma_{a + b + 1}(G)$ for $x \in \gamma_a(G)$ and $y \in \gamma_b(G)$. -/
theorem mk_mul_comm_lowerCentralSeries {a b : ℕ} {x y : G}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries a)
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries b) :
    (x : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + b + 1)) * y = y * x :=
  (commute_mk_lowerCentralSeries hx hy).eq

/-- Right multiplicativity modulo $\gamma_{a + b + c + 2}(G)$: for $x \in \gamma_a(G)$,
$y \in \gamma_b(G)$, and $z \in \gamma_c(G)$, one has
$[x, y z] \equiv [x, y] [x, z] \pmod{\gamma_{a + b + c + 2}(G)}$. -/
theorem mk_commutatorElement_mul_right_lowerCentralSeries {a b c : ℕ} {x y z : G}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries a)
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries b)
    (hz : z ∈ (⊤ : Subgroup G).lowerCentralSeries c) :
    ((⁅x, y * z⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + b + c + 2)) =
      ((⁅x, y⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + b + c + 2)) *
        ((⁅x, z⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + b + c + 2)) := by
  let N := (⊤ : Subgroup G).lowerCentralSeries (a + b + c + 2)
  have hcomm : Commute (y : G ⧸ N) ((⁅x, z⁆ : G) : G ⧸ N) :=
    commute_mk_lowerCentralSeries_of_le (by omega) hy
      (Subgroup.commutatorElement_mem_lowerCentralSeries hx hz)
  rw [commutatorElement_mul_right_eq_mul_conj]
  change ((⁅x, y⁆ : G) : G ⧸ N) * (y : G ⧸ N) * ((⁅x, z⁆ : G) : G ⧸ N) * (y : G ⧸ N)⁻¹ = _
  rw [mul_assoc ((⁅x, y⁆ : G) : G ⧸ N) (y : G ⧸ N), hcomm.eq, mul_assoc ((⁅x, y⁆ : G) : G ⧸ N),
    mul_inv_cancel_right]

/-- Left multiplicativity modulo $\gamma_{a + b + c + 2}(G)$: for $x \in \gamma_a(G)$,
$y \in \gamma_b(G)$, and $z \in \gamma_c(G)$, one has
$[x y, z] \equiv [x, z] [y, z] \pmod{\gamma_{a + b + c + 2}(G)}$. -/
theorem mk_commutatorElement_mul_left_lowerCentralSeries {a b c : ℕ} {x y z : G}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries a)
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries b)
    (hz : z ∈ (⊤ : Subgroup G).lowerCentralSeries c) :
    ((⁅x * y, z⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + b + c + 2)) =
      ((⁅x, z⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + b + c + 2)) *
        ((⁅y, z⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + b + c + 2)) := by
  let N := (⊤ : Subgroup G).lowerCentralSeries (a + b + c + 2)
  have hconj : Commute (x : G ⧸ N) ((⁅y, z⁆ : G) : G ⧸ N) :=
    commute_mk_lowerCentralSeries_of_le (by omega) hx
      (Subgroup.commutatorElement_mem_lowerCentralSeries hy hz)
  have hswap : Commute ((⁅y, z⁆ : G) : G ⧸ N) ((⁅x, z⁆ : G) : G ⧸ N) :=
    commute_mk_lowerCentralSeries_of_le (by omega)
      (Subgroup.commutatorElement_mem_lowerCentralSeries hy hz)
      (Subgroup.commutatorElement_mem_lowerCentralSeries hx hz)
  rw [commutatorElement_mul_left_eq_conj_mul]
  change (x : G ⧸ N) * ((⁅y, z⁆ : G) : G ⧸ N) * (x : G ⧸ N)⁻¹ * ((⁅x, z⁆ : G) : G ⧸ N) = _
  rw [hconj.eq, mul_inv_cancel_right, hswap.eq]

/-- Sharp integer-power linearity in the left argument modulo $\gamma_{2 a + b + 2}(G)$: for
$x \in \gamma_a(G)$, $y \in \gamma_b(G)$, and $n \in \mathbb{Z}$,
$[x^n, y] \equiv [x, y]^n \pmod{\gamma_{2 a + b + 2}(G)}$. -/
theorem mk_commutatorElement_zpow_left_lowerCentralSeries_sharp {a b : ℕ} {x y : G}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries a)
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries b) (n : ℤ) :
    ((⁅x ^ n, y⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (2 * a + b + 2)) =
      ((⁅x, y⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (2 * a + b + 2)) ^ n := by
  let N := (⊤ : Subgroup G).lowerCentralSeries (2 * a + b + 2)
  have hcomm : Commute (x : G ⧸ N) ⁅(x : G ⧸ N), (y : G ⧸ N)⁆ := by
    have h := commute_mk_lowerCentralSeries_of_le (k := 2 * a + b + 2) (by omega) hx
      (Subgroup.commutatorElement_mem_lowerCentralSeries hx hy)
    simpa only [← QuotientGroup.mk'_apply N, ← map_commutatorElement] using h
  have hpow := (hcomm.commutatorElement_zpow_left n).symm
  simpa only [← QuotientGroup.mk'_apply N, ← map_commutatorElement, ← map_zpow] using hpow

/-- Integer-power linearity in the left argument modulo $\gamma_{a + b + 2}(G)$: for
$x \in \gamma_a(G)$, $y \in \gamma_b(G)$, and $n \in \mathbb{Z}$,
$[x^n, y] \equiv [x, y]^n \pmod{\gamma_{a + b + 2}(G)}$. -/
theorem mk_commutatorElement_zpow_left_lowerCentralSeries {a b : ℕ} {x y : G}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries a)
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries b) (n : ℤ) :
    ((⁅x ^ n, y⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + b + 2)) =
      ((⁅x, y⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + b + 2)) ^ n := by
  let q : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (2 * a + b + 2) →*
      G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + b + 2) :=
    QuotientGroup.map _ _ (MonoidHom.id G)
      ((⊤ : Subgroup G).lowerCentralSeries_antitone (by omega))
  have h := congrArg q (mk_commutatorElement_zpow_left_lowerCentralSeries_sharp hx hy n)
  rw [map_zpow] at h
  exact h

/-- Integer-power linearity in the left argument modulo $\gamma_{a + 2}(G)$: for
$x \in \gamma_a(G)$, $g \in G$, and $n \in \mathbb{Z}$,
$[x^n, g] \equiv [x, g]^n \pmod{\gamma_{a + 2}(G)}$. -/
theorem mk_commutatorElement_zpow_left_lowerCentralSeries_top {a : ℕ} {x : G} (g : G)
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries a) (n : ℤ) :
    ((⁅x ^ n, g⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + 2)) =
      ((⁅x, g⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + 2)) ^ n :=
  mk_commutatorElement_zpow_left_lowerCentralSeries (b := 0) hx (Subgroup.mem_top g) n

/-- Sharp integer-power linearity in the right argument modulo $\gamma_{2 a + b + 2}(G)$: for
$x \in \gamma_a(G)$, $y \in \gamma_b(G)$, and $n \in \mathbb{Z}$,
$[y, x^n] \equiv [y, x]^n \pmod{\gamma_{2 a + b + 2}(G)}$. -/
theorem mk_commutatorElement_zpow_right_lowerCentralSeries_sharp {a b : ℕ} {x y : G}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries a)
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries b) (n : ℤ) :
    ((⁅y, x ^ n⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (2 * a + b + 2)) =
      ((⁅y, x⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (2 * a + b + 2)) ^ n := by
  let N := (⊤ : Subgroup G).lowerCentralSeries (2 * a + b + 2)
  have hcomm : Commute (x : G ⧸ N) ⁅(y : G ⧸ N), (x : G ⧸ N)⁆ := by
    have h := commute_mk_lowerCentralSeries_of_le (k := 2 * a + b + 2) (by omega) hx
      (Subgroup.commutatorElement_mem_lowerCentralSeries hy hx)
    simpa only [← QuotientGroup.mk'_apply N, ← map_commutatorElement] using h
  have hpow := (hcomm.commutatorElement_zpow_right n).symm
  simpa only [← QuotientGroup.mk'_apply N, ← map_commutatorElement, ← map_zpow] using hpow

/-- Integer-power linearity in the right argument modulo $\gamma_{a + b + 2}(G)$: for
$x \in \gamma_a(G)$, $y \in \gamma_b(G)$, and $n \in \mathbb{Z}$,
$[y, x^n] \equiv [y, x]^n \pmod{\gamma_{a + b + 2}(G)}$. -/
theorem mk_commutatorElement_zpow_right_lowerCentralSeries {a b : ℕ} {x y : G}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries a)
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries b) (n : ℤ) :
    ((⁅y, x ^ n⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + b + 2)) =
      ((⁅y, x⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + b + 2)) ^ n := by
  let q : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (2 * a + b + 2) →*
      G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + b + 2) :=
    QuotientGroup.map _ _ (MonoidHom.id G)
      ((⊤ : Subgroup G).lowerCentralSeries_antitone (by omega))
  have h := congrArg q (mk_commutatorElement_zpow_right_lowerCentralSeries_sharp hx hy n)
  rw [map_zpow] at h
  exact h

/-- Integer-power linearity in the right argument modulo $\gamma_{a + 2}(G)$: for
$x \in \gamma_a(G)$, $g \in G$, and $n \in \mathbb{Z}$,
$[g, x^n] \equiv [g, x]^n \pmod{\gamma_{a + 2}(G)}$. -/
theorem mk_commutatorElement_zpow_right_lowerCentralSeries_top {a : ℕ} {x : G} (g : G)
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries a) (n : ℤ) :
    ((⁅g, x ^ n⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + 2)) =
      ((⁅g, x⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (a + 2)) ^ n :=
  mk_commutatorElement_zpow_right_lowerCentralSeries (b := 0) hx (Subgroup.mem_top g) n

end QuotientGroup

namespace Subgroup

/-- Subgroup-membership form of right-multiplicative commutator congruence modulo
$\gamma_{a + b + c + 2}(G)$. -/
theorem commutatorElement_mul_right_mul_inv_mem_lowerCentralSeries {a b c : ℕ} {x y z : G}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries a)
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries b)
    (hz : z ∈ (⊤ : Subgroup G).lowerCentralSeries c) :
    ⁅x, y * z⁆ * (⁅x, y⁆ * ⁅x, z⁆)⁻¹ ∈
      (⊤ : Subgroup G).lowerCentralSeries (a + b + c + 2) := by
  rw [← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem]
  exact QuotientGroup.mk_commutatorElement_mul_right_lowerCentralSeries hx hy hz

/-- Subgroup-membership form of left-multiplicative commutator congruence modulo
$\gamma_{a + b + c + 2}(G)$. -/
theorem commutatorElement_mul_left_mul_inv_mem_lowerCentralSeries {a b c : ℕ} {x y z : G}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries a)
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries b)
    (hz : z ∈ (⊤ : Subgroup G).lowerCentralSeries c) :
    ⁅x * y, z⁆ * (⁅x, z⁆ * ⁅y, z⁆)⁻¹ ∈
      (⊤ : Subgroup G).lowerCentralSeries (a + b + c + 2) := by
  rw [← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem]
  exact QuotientGroup.mk_commutatorElement_mul_left_lowerCentralSeries hx hy hz

/-- Subgroup-membership form of left integer-power commutator linearity modulo
$\gamma_{a + 2}(G)$. -/
theorem commutatorElement_zpow_left_mul_inv_mem_lowerCentralSeries {a : ℕ} {x : G} (g : G)
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries a) (n : ℤ) :
    ⁅x ^ n, g⁆ * (⁅x, g⁆ ^ n)⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries (a + 2) := by
  rw [← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem]
  exact QuotientGroup.mk_commutatorElement_zpow_left_lowerCentralSeries_top g hx n

/-- Subgroup-membership form of right integer-power commutator linearity modulo
$\gamma_{a + 2}(G)$. -/
theorem commutatorElement_zpow_right_mul_inv_mem_lowerCentralSeries {a : ℕ} {x : G} (g : G)
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries a) (n : ℤ) :
    ⁅g, x ^ n⁆ * (⁅g, x⁆ ^ n)⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries (a + 2) := by
  rw [← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem]
  exact QuotientGroup.mk_commutatorElement_zpow_right_lowerCentralSeries_top g hx n

end Subgroup

end LowerCentralCongruences

/-! ### 2. Quotient Isomorphism for Lower Central Factors -/

section QuotientIsomorphism

namespace Subgroup

variable {G Q : Type*} [Group G] [Group Q]

/-- Every group homomorphism $f : G \to^* Q$ maps $\gamma_k(G)$ into $\gamma_k(Q)$. -/
theorem map_top_lowerCentralSeries_le (f : G →* Q) (k : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries k).map f ≤ (⊤ : Subgroup Q).lowerCentralSeries k := by
  rw [map_lowerCentralSeries]
  exact lowerCentralSeries_mono k le_top

/-- Surjective group homomorphisms map $\gamma_k(G)$ onto $\gamma_k(Q)$. -/
theorem map_top_lowerCentralSeries_of_surjective {f : G →* Q} (hf : Function.Surjective f)
    (k : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries k).map f = (⊤ : Subgroup Q).lowerCentralSeries k := by
  rw [map_lowerCentralSeries, map_top_of_surjective f hf]

/-- Quotient projection compatibility: for $N \trianglelefteq G$,
$\pi_N(\gamma_k(G)) = \gamma_k(G / N)$. -/
@[simp]
theorem map_top_lowerCentralSeries_mk' (N : Subgroup G) [N.Normal] (k : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries k).map (QuotientGroup.mk' N) =
      (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries k :=
  map_top_lowerCentralSeries_of_surjective (QuotientGroup.mk'_surjective N) k

end Subgroup

namespace QuotientGroup

variable {G Q R : Type*} [Group G] [Group Q] [Group R]

/-- The canonical homomorphism on $k$-th lower central factor quotients
$\gamma_k(G) / \gamma_{k+1}(G) \to^* \gamma_k(Q) / \gamma_{k+1}(Q)$ induced by $f : G \to^* Q$. -/
def lowerCentralFactorMap (f : G →* Q) (k : ℕ) :
    ↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
        ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries k) →*
      ↥((⊤ : Subgroup Q).lowerCentralSeries k) ⧸
        ((⊤ : Subgroup Q).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup Q).lowerCentralSeries k) :=
  QuotientGroup.map
    (((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
      ((⊤ : Subgroup G).lowerCentralSeries k))
    (((⊤ : Subgroup Q).lowerCentralSeries (k + 1)).subgroupOf
      ((⊤ : Subgroup Q).lowerCentralSeries k))
    { toFun := fun x ↦
        ⟨f x.val, Subgroup.map_top_lowerCentralSeries_le f k (Subgroup.mem_map_of_mem f x.property)⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp }
    fun x hx ↦ by
      rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
      exact Subgroup.map_top_lowerCentralSeries_le f (k + 1)
        (Subgroup.mem_map_of_mem f (Subgroup.mem_subgroupOf.mp hx))

/-- Definitional unfolding of `QuotientGroup.lowerCentralFactorMap`. -/
theorem lowerCentralFactorMap_def (f : G →* Q) (k : ℕ) :
    lowerCentralFactorMap f k =
      QuotientGroup.map
        (((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries k))
        (((⊤ : Subgroup Q).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup Q).lowerCentralSeries k))
        { toFun := fun x ↦
            ⟨f x.val, Subgroup.map_top_lowerCentralSeries_le f k
                (Subgroup.mem_map_of_mem f x.property)⟩
          map_one' := by ext; simp
          map_mul' := fun _ _ ↦ by ext; simp }
        (fun x hx ↦ by
          rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
          exact Subgroup.map_top_lowerCentralSeries_le f (k + 1)
            (Subgroup.mem_map_of_mem f (Subgroup.mem_subgroupOf.mp hx))) :=
  rfl

/-- Evaluation of `QuotientGroup.lowerCentralFactorMap` on a coset representative. -/
@[grind =]
theorem lowerCentralFactorMap_mk (f : G →* Q) (k : ℕ)
    (x : ↥((⊤ : Subgroup G).lowerCentralSeries k)) :
    lowerCentralFactorMap f k (QuotientGroup.mk x) =
      QuotientGroup.mk
        ⟨f x.val, Subgroup.map_top_lowerCentralSeries_le f k
            (Subgroup.mem_map_of_mem f x.property)⟩ :=
  rfl

omit [Group Q] in
/-- Identity functoriality for `QuotientGroup.lowerCentralFactorMap`. -/
@[simp]
theorem lowerCentralFactorMap_id (k : ℕ) :
    lowerCentralFactorMap (MonoidHom.id G) k = MonoidHom.id _ := by
  ext x
  rfl

/-- Composition functoriality for `QuotientGroup.lowerCentralFactorMap`. -/
theorem lowerCentralFactorMap_comp (g : Q →* R) (f : G →* Q) (k : ℕ) :
    lowerCentralFactorMap (g.comp f) k =
      (lowerCentralFactorMap g k).comp (lowerCentralFactorMap f k) := by
  ext x
  rfl

/-- When $f : G \to^* Q$ is surjective, the induced map `lowerCentralFactorMap f k` is
surjective. -/
theorem lowerCentralFactorMap_surjective {f : G →* Q} (hf : Function.Surjective f) (k : ℕ) :
    Function.Surjective (lowerCentralFactorMap f k) := fun q ↦ by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  have hy : y.val ∈ ((⊤ : Subgroup G).lowerCentralSeries k).map f := by
    rw [Subgroup.map_top_lowerCentralSeries_of_surjective hf k]
    exact y.property
  obtain ⟨x, hx, hfx⟩ := Subgroup.mem_map.mp hy
  refine ⟨QuotientGroup.mk ⟨x, hx⟩, ?_⟩
  rw [lowerCentralFactorMap_mk]
  congr 1
  exact Subtype.ext hfx

/-- If $f : G \to^* Q$ is surjective with $\ker(f) \le \gamma_{k+1}(G)$, then
$\ker(\mathrm{lowerCentralFactorMap}\; f\; k) = \bot$. -/
theorem ker_lowerCentralFactorMap_eq_bot {f : G →* Q} (hf : Function.Surjective f) {k : ℕ}
    (hker : f.ker ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) :
    (lowerCentralFactorMap f k).ker = ⊥ := by
  rw [_root_.eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MonoidHom.mem_ker, lowerCentralFactorMap_mk, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf] at hq
  have hfx : f x.val ∈ ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).map f := by
    rw [Subgroup.map_top_lowerCentralSeries_of_surjective hf (k + 1)]
    exact hq
  obtain ⟨y, hy, hfy⟩ := Subgroup.mem_map.mp hfx
  have hyx_ker : y⁻¹ * x.val ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hfy, inv_mul_cancel]
  have hx_mem : x.val ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1) := by
    rw [show x.val = y * (y⁻¹ * x.val) by group]
    exact Subgroup.mul_mem _ hy (hker hyx_ker)
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hx_mem)

/-- If $f : G \to^* Q$ is surjective with $\ker(f) \le \gamma_{k+1}(G)$, then
`lowerCentralFactorMap f k` is injective. -/
theorem lowerCentralFactorMap_injective {f : G →* Q} (hf : Function.Surjective f) {k : ℕ}
    (hker : f.ker ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) :
    Function.Injective (lowerCentralFactorMap f k) :=
  (MonoidHom.ker_eq_bot_iff _).mp (ker_lowerCentralFactorMap_eq_bot hf hker)

/-- Canonical isomorphism between $k$-th lower central factors induced by a surjective
homomorphism $f : G \to^* Q$ with $\ker(f) \le \gamma_{k+1}(G)$. -/
noncomputable def lowerCentralFactorEquivOfSurjective (f : G →* Q) (k : ℕ)
    (hf : Function.Surjective f) (hker : f.ker ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) :
    ↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
        ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries k) ≃*
      ↥((⊤ : Subgroup Q).lowerCentralSeries k) ⧸
        ((⊤ : Subgroup Q).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup Q).lowerCentralSeries k) :=
  MulEquiv.ofBijective (lowerCentralFactorMap f k)
    ⟨lowerCentralFactorMap_injective hf hker, lowerCentralFactorMap_surjective hf k⟩

/-- Definitional unfolding of `QuotientGroup.lowerCentralFactorEquivOfSurjective`. -/
theorem lowerCentralFactorEquivOfSurjective_def (f : G →* Q) (k : ℕ)
    (hf : Function.Surjective f) (hker : f.ker ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) :
    lowerCentralFactorEquivOfSurjective f k hf hker =
      MulEquiv.ofBijective (lowerCentralFactorMap f k)
        ⟨lowerCentralFactorMap_injective hf hker, lowerCentralFactorMap_surjective hf k⟩ :=
  rfl

/-- Forward evaluation of `QuotientGroup.lowerCentralFactorEquivOfSurjective` on cosets. -/
@[grind =]
theorem lowerCentralFactorEquivOfSurjective_mk (f : G →* Q) (k : ℕ)
    (hf : Function.Surjective f) (hker : f.ker ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 1))
    (x : ↥((⊤ : Subgroup G).lowerCentralSeries k)) :
    lowerCentralFactorEquivOfSurjective f k hf hker (QuotientGroup.mk x) =
      QuotientGroup.mk
        ⟨f x.val, Subgroup.map_top_lowerCentralSeries_le f k
            (Subgroup.mem_map_of_mem f x.property)⟩ :=
  rfl

/-- Inverse evaluation of `QuotientGroup.lowerCentralFactorEquivOfSurjective` on image cosets. -/
@[grind =]
theorem lowerCentralFactorEquivOfSurjective_symm_mk (f : G →* Q) (k : ℕ)
    (hf : Function.Surjective f) (hker : f.ker ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 1))
    (x : ↥((⊤ : Subgroup G).lowerCentralSeries k)) :
    (lowerCentralFactorEquivOfSurjective f k hf hker).symm
        (QuotientGroup.mk
          ⟨f x.val, Subgroup.map_top_lowerCentralSeries_le f k
              (Subgroup.mem_map_of_mem f x.property)⟩) =
      QuotientGroup.mk x := by
  rw [← lowerCentralFactorEquivOfSurjective_mk f k hf hker x, MulEquiv.symm_apply_apply]

omit [Group Q] in
/-- Canonical isomorphism between the $k$-th lower central factor of $G / N$ and the $k$-th lower
central factor of $G$ whenever $N \trianglelefteq G$ satisfies $N \le \gamma_{k+1}(G)$. -/
noncomputable def lowerCentralFactorQuotientEquiv (N : Subgroup G) [N.Normal] (k : ℕ)
    (hN : N ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) :
    ↥((⊤ : Subgroup (G ⧸ N)).lowerCentralSeries k) ⧸
        ((⊤ : Subgroup (G ⧸ N)).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup (G ⧸ N)).lowerCentralSeries k) ≃*
      ↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
        ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries k) :=
  (lowerCentralFactorEquivOfSurjective (QuotientGroup.mk' N) k
    (QuotientGroup.mk'_surjective N) (by simpa only [QuotientGroup.ker_mk'] using hN)).symm

omit [Group Q] in
/-- Definitional unfolding of `QuotientGroup.lowerCentralFactorQuotientEquiv`. -/
theorem lowerCentralFactorQuotientEquiv_def (N : Subgroup G) [N.Normal] (k : ℕ)
    (hN : N ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) :
    lowerCentralFactorQuotientEquiv N k hN =
      (lowerCentralFactorEquivOfSurjective (QuotientGroup.mk' N) k
        (QuotientGroup.mk'_surjective N)
        (by simpa only [QuotientGroup.ker_mk'] using hN)).symm :=
  rfl

omit [Group Q] in
/-- Evaluation of `QuotientGroup.lowerCentralFactorQuotientEquiv` on the image coset of
$x \in \gamma_k(G)$. -/
@[grind =]
theorem lowerCentralFactorQuotientEquiv_mk (N : Subgroup G) [N.Normal] (k : ℕ)
    (hN : N ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 1))
    (x : ↥((⊤ : Subgroup G).lowerCentralSeries k)) :
    lowerCentralFactorQuotientEquiv N k hN
        (QuotientGroup.mk
          ⟨QuotientGroup.mk' N x.val,
            Subgroup.map_top_lowerCentralSeries_le (QuotientGroup.mk' N) k
              (Subgroup.mem_map_of_mem (QuotientGroup.mk' N) x.property)⟩) =
      QuotientGroup.mk x := by
  rw [lowerCentralFactorQuotientEquiv_def, lowerCentralFactorEquivOfSurjective_symm_mk]

omit [Group Q] in
/-- Inverse evaluation of `QuotientGroup.lowerCentralFactorQuotientEquiv` on a coset of
$\gamma_k(G) / \gamma_{k+1}(G)$. -/
@[grind =]
theorem lowerCentralFactorQuotientEquiv_symm_mk (N : Subgroup G) [N.Normal] (k : ℕ)
    (hN : N ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 1))
    (x : ↥((⊤ : Subgroup G).lowerCentralSeries k)) :
    (lowerCentralFactorQuotientEquiv N k hN).symm (QuotientGroup.mk x) =
      QuotientGroup.mk
        ⟨QuotientGroup.mk' N x.val,
          Subgroup.map_top_lowerCentralSeries_le (QuotientGroup.mk' N) k
            (Subgroup.mem_map_of_mem (QuotientGroup.mk' N) x.property)⟩ :=
  (lowerCentralFactorQuotientEquiv N k hN).symm_apply_eq.mpr
    (lowerCentralFactorQuotientEquiv_mk N k hN x).symm

end QuotientGroup

end QuotientIsomorphism

/-! ### 3. Magnus–Karrass–Solitar Theorem 5.4: Generators of Lower Central Quotients -/

section MagnusKarrassSolitar

namespace Subgroup

variable {G : Type*} [Group G]

/-- Constant-argument left-normed iterated subgroup commutator coincides with
`Subgroup.lowerCentralSeries`. -/
theorem leftIteratedComm_const_eq_lowerCentralSeries (H : Subgroup G) (k : ℕ) :
    Subgroup.leftIteratedComm k (fun _ ↦ H) = H.lowerCentralSeries k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Subgroup.leftIteratedComm_succ, Subgroup.lowerCentralSeries_succ]
    exact congrArg (⁅·, H⁆) ih

end Subgroup

namespace Group

variable {G : Type*} [Group G]

/-- Every left-normed iterated element commutator `Group.leftIteratedComm k f` belongs to
`(⊤ : Subgroup G).lowerCentralSeries k`. -/
theorem leftIteratedComm_mem_lowerCentralSeries (k : ℕ) (f : Fin (k + 1) → G) :
    Group.leftIteratedComm k f ∈ (⊤ : Subgroup G).lowerCentralSeries k := by
  rw [← Subgroup.leftIteratedComm_const_eq_lowerCentralSeries]
  exact Group.leftIteratedComm_mem_leftIteratedComm (L := fun _ ↦ (⊤ : Subgroup G))
    fun _ ↦ Subgroup.mem_top _

end Group

namespace QuotientGroup

/-- Every lower central factor quotient
`↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸`
`((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf ((⊤ : Subgroup G).lowerCentralSeries k)`
is commutative. -/
instance instIsMulCommutativeLowerCentralFactor (G : Type*) [Group G] (k : ℕ) :
    IsMulCommutative (↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
      ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
        ((⊤ : Subgroup G).lowerCentralSeries k)) :=
  ⟨⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    change (x.val * y.val)⁻¹ * (y.val * x.val) ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1)
    rw [show (x.val * y.val)⁻¹ * (y.val * x.val) =
        ⁅y.val⁻¹, x.val⁻¹⁆ by rw [commutatorElement_def]; group]
    exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)
      (Subgroup.commutatorElement_mem_lowerCentralSeries (inv_mem y.property)
          (inv_mem x.property))⟩⟩

/-- Every lower central factor quotient is commutative (`IsMulCommutative`). -/
theorem isMulCommutative_lowerCentralSeries_quotient (G : Type*) [Group G] (k : ℕ) :
    IsMulCommutative (↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
      ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
        ((⊤ : Subgroup G).lowerCentralSeries k)) :=
  inferInstance

end QuotientGroup

namespace Subgroup

variable {G : Type*} [Group G]

/-- **Magnus–Karrass–Solitar generator theorem (subgroup join form)**: if `Subgroup.closure X = ⊤`,
then `(⊤ : Subgroup G).lowerCentralSeries k` equals the join of
`(⊤ : Subgroup G).lowerCentralSeries (k + 1)` and the subgroup generated by all
`Group.leftIteratedComm k f` with `∀ i, f i ∈ X`. -/
theorem lowerCentralSeries_eq_closure_leftIteratedComm_sup {X : Set G}
    (hX : Subgroup.closure X = ⊤) (k : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries k =
      Subgroup.closure { g : G | ∃ f : Fin (k + 1) → G,
        (∀ i, f i ∈ X) ∧ g = Group.leftIteratedComm k f } ⊔
        (⊤ : Subgroup G).lowerCentralSeries (k + 1) := by
  refine le_antisymm ?_ (sup_le ((Subgroup.closure_le _).mpr ?_)
    ((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ k)))
  · induction k with
    | zero =>
      rw [Subgroup.lowerCentralSeries_zero, ← hX, Subgroup.closure_le]
      intro x hx
      refine Subgroup.mem_sup_left (Subgroup.subset_closure ⟨fun _ ↦ x, fun _ ↦ hx, ?_⟩)
      simp
    | succ k ih =>
      set Wk : Set G := { g : G | ∃ f : Fin (k + 1) → G,
        (∀ i, f i ∈ X) ∧ g = Group.leftIteratedComm k f }
      set Wk1 : Set G := { g : G | ∃ f : Fin (k + 2) → G,
        (∀ i, f i ∈ X) ∧ g = Group.leftIteratedComm (k + 1) f }
      set M : Subgroup G :=
        Subgroup.closure Wk1 ⊔ (⊤ : Subgroup G).lowerCentralSeries (k + 2)
      have hM_le : M ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 1) :=
        sup_le ((Subgroup.closure_le _).mpr fun _ ⟨f, _, hf⟩ ↦
          hf ▸ Group.leftIteratedComm_mem_lowerCentralSeries (k + 1) f)
          ((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ (k + 1)))
      have hM_norm : M.Normal := by
        rw [← Subgroup.normalizer_eq_top_iff, ← top_le_iff,
          Subgroup.le_normalizer_iff_commutator_le_left]
        exact (Subgroup.commutator_mono_left hM_le).trans le_sup_right
      rw [Subgroup.lowerCentralSeries_succ]
      have hsub : ⁅(⊤ : Subgroup G).lowerCentralSeries k, (⊤ : Subgroup G)⁆ ≤
          ⁅Subgroup.closure (Wk ∪ ((⊤ : Subgroup G).lowerCentralSeries (k + 1) : Set G)),
            Subgroup.closure X⁆ := by
        refine Subgroup.commutator_mono ?_ hX.symm.le
        refine ih.trans ?_
        rw [Subgroup.closure_union, Subgroup.closure_eq]
      refine hsub.trans (TauCeti.commutator_closure_closure_le
        Subgroup.le_normalizer_of_normal Subgroup.le_normalizer_of_normal ?_)
      intro u hu y hy
      rcases hu with ⟨f, hfX, rfl⟩ | huL
      · refine Subgroup.mem_sup_left (Subgroup.subset_closure ⟨Fin.snoc f y, fun i ↦ ?_, ?_⟩)
        · refine Fin.lastCases ?_ ?_ i
          · simpa using hy
          · intro j; simpa using hfX j
        · exact (Group.leftIteratedComm_snoc k f y).symm
      · exact Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator huL (Subgroup.mem_top y))
  · rintro _ ⟨f, _, rfl⟩
    exact Group.leftIteratedComm_mem_lowerCentralSeries k f

end Subgroup

namespace QuotientGroup

variable {G : Type*} [Group G]

/-- **Magnus–Karrass–Solitar generator theorem (factor quotient form)**: if
`Subgroup.closure X = ⊤`, then for every `k : ℕ`, the abelian factor
`↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸`
`((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf ((⊤ : Subgroup G).lowerCentralSeries k)`
is generated by the cosets of `Group.leftIteratedComm k f` with `∀ i, f i ∈ X`. -/
theorem closure_mk_leftIteratedComm_eq_top {X : Set G} (hX : Subgroup.closure X = ⊤) (k : ℕ) :
    Subgroup.closure
        { q : ↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
            ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
              ((⊤ : Subgroup G).lowerCentralSeries k) |
          ∃ f : Fin (k + 1) → G, (∀ i, f i ∈ X) ∧
            q = QuotientGroup.mk
              ⟨Group.leftIteratedComm k f, Group.leftIteratedComm_mem_lowerCentralSeries k f⟩ } =
      ⊤ := by
  let L := (⊤ : Subgroup G).lowerCentralSeries
  let S : Subgroup ↥(L k) := Subgroup.closure
    { x : ↥(L k) | ∃ f : Fin (k + 1) → G, (∀ i, f i ∈ X) ∧ x.val = Group.leftIteratedComm k f }
  let K : Subgroup ↥(L k) := (L (k + 1)).subgroupOf (L k)
  have hSK_map : (S ⊔ K).map (L k).subtype = L k := by
    rw [Subgroup.map_sup, MonoidHom.map_closure,
      Subgroup.map_subgroupOf_eq_of_le ((⊤ : Subgroup G).lowerCentralSeries_antitone
        (Nat.le_succ k))]
    have hset : (L k).subtype '' { x : ↥(L k) |
        ∃ f : Fin (k + 1) → G, (∀ i, f i ∈ X) ∧ x.val = Group.leftIteratedComm k f } =
        { g : G | ∃ f : Fin (k + 1) → G,
          (∀ i, f i ∈ X) ∧ g = Group.leftIteratedComm k f } := by
      ext g
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨f, hfX, hfx⟩, rfl⟩; exact ⟨f, hfX, hfx⟩
      · rintro ⟨f, hfX, rfl⟩
        exact ⟨⟨Group.leftIteratedComm k f, Group.leftIteratedComm_mem_lowerCentralSeries k f⟩,
          ⟨f, hfX, rfl⟩, rfl⟩
    rw [hset]
    exact (Subgroup.lowerCentralSeries_eq_closure_leftIteratedComm_sup hX k).symm
  have hSK_top : S ⊔ K = ⊤ := by
    apply Subgroup.map_injective (L k).subtype_injective
    rw [hSK_map, Subgroup.map_top, Subgroup.range_subtype]
  let π := QuotientGroup.mk' K
  have hS_map : S.map π = ⊤ := by
    have hsup := congrArg (Subgroup.map π) hSK_top
    rw [Subgroup.map_sup, Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective K),
      QuotientGroup.map_mk'_self K, sup_bot_eq] at hsup
    exact hsup
  rw [← hS_map, MonoidHom.map_closure]
  congr 1
  ext q
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hfX, rfl⟩
    exact ⟨⟨Group.leftIteratedComm k f, Group.leftIteratedComm_mem_lowerCentralSeries k f⟩,
      ⟨f, hfX, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨f, hfX, hfx⟩, rfl⟩
    exact ⟨f, hfX, congrArg QuotientGroup.mk (Subtype.ext hfx)⟩

end QuotientGroup

namespace Group

variable {G : Type*} [Group G]

/-- **Magnus–Karrass–Solitar finite-generation corollary**: if $G$ is generated by
a finite subset $X \subseteq G$, then every lower central factor quotient
`↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸`
`((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf ((⊤ : Subgroup G).lowerCentralSeries k)`
is finitely generated. -/
theorem fg_quotient_lowerCentralSeries_of_finite {X : Set G} (hX : Subgroup.closure X = ⊤)
    (hXfin : X.Finite) (k : ℕ) :
    Group.FG (↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
      ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
        ((⊤ : Subgroup G).lowerCentralSeries k)) := by
  let _ := hXfin.to_subtype
  let gen : (Fin (k + 1) → X) →
      ↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
        ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries k) :=
    fun f ↦ QuotientGroup.mk
      ⟨Group.leftIteratedComm k (fun i ↦ (f i : G)),
        Group.leftIteratedComm_mem_lowerCentralSeries k _⟩
  have hrange : Set.range gen =
      { q | ∃ f : Fin (k + 1) → G, (∀ i, f i ∈ X) ∧
        q = QuotientGroup.mk
          ⟨Group.leftIteratedComm k f, Group.leftIteratedComm_mem_lowerCentralSeries k f⟩ } := by
    ext q
    refine ⟨?_, ?_⟩
    · rintro ⟨f, rfl⟩
      exact ⟨fun i ↦ (f i : G), fun i ↦ (f i).property, rfl⟩
    · rintro ⟨f, hfX, rfl⟩
      exact ⟨fun i ↦ ⟨f i, hfX i⟩, rfl⟩
  rw [Group.fg_iff]
  refine ⟨Set.range gen, ?_, Set.finite_range gen⟩
  rw [hrange]
  exact QuotientGroup.closure_mk_leftIteratedComm_eq_top hX k

/-- Every lower central factor quotient of a finitely generated group `G` is finitely generated. -/
instance instFGQuotientLowerCentralSeries [Group.FG G] (k : ℕ) :
    Group.FG (↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
      ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
        ((⊤ : Subgroup G).lowerCentralSeries k)) := by
  obtain ⟨_, hXfin, hX⟩ := Group.exists_finite_of_isMulFG G
  exact fg_quotient_lowerCentralSeries_of_finite hX hXfin k

end Group

end MagnusKarrassSolitar

/-! ### 4. Nilpotent Finite-Factor Torsion Criterion -/

section FiniteFactorTorsion

namespace Subgroup

variable {G : Type*} [Group G]

/-- Downward finiteness along the lower central series: if $\gamma_c(G) = \bot$ and every
lower central factor $\gamma_k(G) / \gamma_{k+1}(G)$ for $m \le k < c$ is finite, then
$\gamma_m(G)$ is finite. -/
theorem finite_lowerCentralSeries_of_finite_quotients {c m : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥)
    (hfin : ∀ k : ℕ, m ≤ k → k < c →
      Finite (↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
        ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries k))) :
    Finite ↥((⊤ : Subgroup G).lowerCentralSeries m) := by
  induction hd : c - m generalizing m with
  | zero =>
    have hcm : c ≤ m := Nat.sub_eq_zero_iff_le.mp hd
    have hm_bot : (⊤ : Subgroup G).lowerCentralSeries m = ⊥ :=
      le_bot_iff.mp (((⊤ : Subgroup G).lowerCentralSeries_antitone hcm).trans_eq hc)
    have : Subsingleton ↥((⊤ : Subgroup G).lowerCentralSeries m) := by
      rw [hm_bot]
      infer_instance
    infer_instance
  | succ d ih =>
    have hmc : m < c := by omega
    have hfin_next : Finite ↥((⊤ : Subgroup G).lowerCentralSeries (m + 1)) :=
      ih (fun k hk1 hk2 ↦ hfin k (by omega) hk2) (by omega)
    let K : Subgroup ↥((⊤ : Subgroup G).lowerCentralSeries m) :=
      ((⊤ : Subgroup G).lowerCentralSeries (m + 1)).subgroupOf
        ((⊤ : Subgroup G).lowerCentralSeries m)
    have hK_fin : Finite ↥K := Finite.of_equiv _
      (Subgroup.subgroupOfEquivOfLe
        ((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ m))).symm.toEquiv
    have hQ_fin : Finite (↥((⊤ : Subgroup G).lowerCentralSeries m) ⧸ K) :=
      hfin m le_rfl hmc
    exact Finite.of_subgroup_quotient K

/-- Finiteness of $[G, G] = \gamma_1(G)$ when $\gamma_c(G) = \bot$ and all positive-degree
lower central factors $\gamma_k(G) / \gamma_{k+1}(G)$ ($1 \le k < c$) are finite. -/
theorem finite_lowerCentralSeries_one_of_finite_quotients {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥)
    (hfin : ∀ k : ℕ, 1 ≤ k → k < c →
      Finite (↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
        ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries k))) :
    Finite ↥((⊤ : Subgroup G).lowerCentralSeries 1) :=
  finite_lowerCentralSeries_of_finite_quotients hc hfin

/-- **Nilpotent finite-factor torsion criterion (`IsMulTorsion` form)**: if $\gamma_c(G) = \bot$
and $\gamma_k(G) / \gamma_{k+1}(G)$ is finite for every $1 \le k < c$, then
`(⊤ : Subgroup G).lowerCentralSeries 1` is a torsion group (`IsMulTorsion`). -/
theorem isMulTorsion_lowerCentralSeries_one_of_finite_quotients {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥)
    (hfin : ∀ k : ℕ, 1 ≤ k → k < c →
      Finite (↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
        ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries k))) :
    IsMulTorsion ↥((⊤ : Subgroup G).lowerCentralSeries 1) :=
  have : Finite ↥((⊤ : Subgroup G).lowerCentralSeries 1) :=
    finite_lowerCentralSeries_one_of_finite_quotients hc hfin
  isMulTorsion_of_finite

/-- Elementwise order finiteness in $[G, G] = \gamma_1(G)$ under finite positive-degree lower
central factors. -/
theorem isOfFinOrder_of_mem_lowerCentralSeries_one {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥)
    (hfin : ∀ k : ℕ, 1 ≤ k → k < c →
      Finite (↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
        ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries k)))
    {x : G} (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries 1) :
    IsOfFinOrder x :=
  Submonoid.isOfFinOrder_coe.mpr
    (isMulTorsion_lowerCentralSeries_one_of_finite_quotients hc hfin ⟨x, hx⟩)

/-- **Nilpotent finite-factor torsion criterion (`Group.periodicTorsion` form)**: if
$\gamma_c(G) = \bot$ (making $G$ automatically nilpotent, hence locally nilpotent) and every factor
$\gamma_k(G) / \gamma_{k+1}(G)$ ($1 \le k < c$) is finite, then
`(⊤ : Subgroup G).lowerCentralSeries 1 ≤ Group.periodicTorsion G`. -/
theorem lowerCentralSeries_one_le_periodicTorsion_of_finite_quotients {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥)
    (hfin : ∀ k : ℕ, 1 ≤ k → k < c →
      Finite (↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
        ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries k))) :
    let _ : Group.IsNilpotent G := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨c, hc⟩
    (⊤ : Subgroup G).lowerCentralSeries 1 ≤ Group.periodicTorsion G := by
  let _ : Group.IsNilpotent G := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨c, hc⟩
  exact fun _ hx ↦ Group.mem_periodicTorsion_iff.mpr
    (isOfFinOrder_of_mem_lowerCentralSeries_one hc hfin hx)

/-- Specialization of `Subgroup.lowerCentralSeries_one_le_periodicTorsion_of_finite_quotients`
under an existing `[Group.IsNilpotent G]` instance. -/
theorem lowerCentralSeries_one_le_periodicTorsion [Group.IsNilpotent G]
    (hfin : ∀ k : ℕ, 1 ≤ k → k < Group.nilpotencyClass G →
      Finite (↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
        ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries k))) :
    (⊤ : Subgroup G).lowerCentralSeries 1 ≤ Group.periodicTorsion G :=
  lowerCentralSeries_one_le_periodicTorsion_of_finite_quotients
    Subgroup.lowerCentralSeries_nilpotencyClass hfin

end Subgroup

end FiniteFactorTorsion

/-! ### 5. Concrete Positive and Sharpness Witnesses -/

namespace DihedralGroup

/-- In $D_4$ of order $8$, the derived subgroup $\gamma_1(D_4) = [D_4, D_4]$ equals the order-$2$
cyclic subgroup generated by $r^2$. -/
theorem lowerCentralSeries_one_four_eq_zpowers_r_two :
    (⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1 =
      Subgroup.zpowers (r (2 : ZMod 4)) := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.top_lowerCentralSeries_one, _root_.commutator_def, Subgroup.commutator_le]
    rintro a - b -
    have hcases : ⁅a, b⁆ = 1 ∨ ⁅a, b⁆ = r (2 : ZMod 4) :=
      (by decide : ∀ x y : DihedralGroup 4, ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = r (2 : ZMod 4)) a b
    rcases hcases with h1 | h2
    · exact h1 ▸ Subgroup.one_mem _
    · exact h2 ▸ Subgroup.mem_zpowers _
  · rw [Subgroup.zpowers_le, Subgroup.top_lowerCentralSeries_one, _root_.commutator_def]
    have hsr : ⁅sr (0 : ZMod 4), r (1 : ZMod 4)⁆ = r (2 : ZMod 4) := by decide
    exact hsr ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- In $D_4$ of order $8$, the derived subgroup $\gamma_1(D_4)$ has cardinality $2$. -/
theorem card_lowerCentralSeries_one_four :
    Nat.card ↥((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1) = 2 := by
  rw [lowerCentralSeries_one_four_eq_zpowers_r_two, Nat.card_zpowers]
  have hsq : r (2 : ZMod 4) ^ 2 = 1 := by decide
  have hne : r (2 : ZMod 4) ≠ 1 := by decide
  have hdvd : orderOf (r (2 : ZMod 4)) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hne1 : orderOf (r (2 : ZMod 4)) ≠ 1 := mt orderOf_eq_one_iff.mp hne
  exact (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hne1

/-- Every lower central factor quotient of $D_4$ is finite. -/
theorem finite_quotient_lowerCentralSeries_four (k : ℕ) :
    Finite (↥((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries k) ⧸
      ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries (k + 1)).subgroupOf
        ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries k)) := by
  have : NeZero 4 := ⟨by decide⟩
  infer_instance

/-- In $D_4$, the degree-$1$ lower central factor $\gamma_1(D_4) / \gamma_2(D_4)$ is nontrivial. -/
theorem nontrivial_quotient_lowerCentralSeries_one_four :
    Nontrivial (↥((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1) ⧸
      ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 2).subgroupOf
        ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1)) := by
  have hsub : ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 2).subgroupOf
      ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1) = ⊥ := by
    rw [lowerCentralSeries_two_four_eq_bot, Subgroup.bot_subgroupOf]
  have e : ↥((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1) ⧸
      ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 2).subgroupOf
        ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1) ≃*
      ↥((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1) :=
    (QuotientGroup.quotientMulEquivOfEq hsub).trans QuotientGroup.quotientBot
  have hmem : r (2 : ZMod 4) ∈ (⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1 := by
    rw [lowerCentralSeries_one_four_eq_zpowers_r_two]
    exact Subgroup.mem_zpowers _
  have hnt : Nontrivial ↥((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1) :=
    ⟨⟨⟨r (2 : ZMod 4), hmem⟩, 1, fun h ↦
      (by decide : r (2 : ZMod 4) ≠ 1) (congrArg Subtype.val h)⟩⟩
  exact e.symm.injective.nontrivial

/-- In $D_4$, the derived subgroup $\gamma_1(D_4) = [D_4, D_4]$ is contained in
`Group.periodicTorsion (DihedralGroup 4)`. -/
theorem lowerCentralSeries_one_le_periodicTorsion_four :
    let _ : Group.IsNilpotent (DihedralGroup 4) :=
      Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, lowerCentralSeries_two_four_eq_bot⟩
    (⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1 ≤
      Group.periodicTorsion (DihedralGroup 4) := by
  let _ : Group.IsNilpotent (DihedralGroup 4) :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, lowerCentralSeries_two_four_eq_bot⟩
  exact Subgroup.lowerCentralSeries_one_le_periodicTorsion_of_finite_quotients
    lowerCentralSeries_two_four_eq_bot fun k _ _ ↦ finite_quotient_lowerCentralSeries_four k

/-- Positive non-abelian witness on $D_4$: $D_4$ is nontrivial with
$\gamma_1(D_4) \ne \bot$ of cardinality $2$, $\gamma_2(D_4) = \bot$, every lower central factor
is finite (and nontrivial at $k = 1$), and $\gamma_1(D_4) \le \tau(D_4)$. -/
theorem lowerCentralQuotient_torsion_witness_four :
    let _ : Group.IsNilpotent (DihedralGroup 4) :=
      Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, lowerCentralSeries_two_four_eq_bot⟩
    Nontrivial (DihedralGroup 4) ∧
      (⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1 ≠ ⊥ ∧
      Nat.card ↥((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1) = 2 ∧
      (⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 2 = ⊥ ∧
      (∀ k : ℕ, Finite (↥((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries k) ⧸
        ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries k))) ∧
      Nontrivial (↥((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1) ⧸
        ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 2).subgroupOf
          ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1)) ∧
      (⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1 ≤
        Group.periodicTorsion (DihedralGroup 4) := by
  let _ : Group.IsNilpotent (DihedralGroup 4) :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, lowerCentralSeries_two_four_eq_bot⟩
  exact ⟨⟨⟨r 1, 1, by decide⟩⟩, lowerCentralSeries_one_four_ne_bot,
    card_lowerCentralSeries_one_four, lowerCentralSeries_two_four_eq_bot,
    finite_quotient_lowerCentralSeries_four, nontrivial_quotient_lowerCentralSeries_one_four,
    lowerCentralSeries_one_le_periodicTorsion_four⟩

end DihedralGroup

namespace Group

/-- Infinite-abelianization positive witness on `DihedralGroup 4 × Multiplicative ℤ`: the group
and its degree-$0$ factor are infinite, yet $\gamma_2(G) = \bot$, $\gamma_1(G) \ne \bot$, the
degree-$1$ factor $\gamma_1(G) / \gamma_2(G)$ is finite, and $\gamma_1(G) \le \tau(G)$. -/
theorem dihedralFour_prod_int_lowerCentralQuotient_witness :
    let G := DihedralGroup 4 × Multiplicative ℤ
    have hL2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ := by
      rw [Subgroup.top_lowerCentralSeries_prod, DihedralGroup.lowerCentralSeries_two_four_eq_bot,
        Subgroup.lowerCentralSeries_antitone _ (by omega : 1 ≤ 2) |> fun h ↦ le_bot_iff.mp
          (h.trans_eq (Subgroup.lowerCentralSeries_one_eq_bot_iff.mpr inferInstance)),
        Subgroup.bot_prod_bot]
    let _ : IsNilpotent G := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, hL2⟩
    Infinite G ∧
      Infinite (↥((⊤ : Subgroup G).lowerCentralSeries 0) ⧸
        ((⊤ : Subgroup G).lowerCentralSeries 1).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries 0)) ∧
      (⊤ : Subgroup G).lowerCentralSeries 1 ≠ ⊥ ∧
      (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ ∧
      Finite (↥((⊤ : Subgroup G).lowerCentralSeries 1) ⧸
        ((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries 1)) ∧
      (⊤ : Subgroup G).lowerCentralSeries 1 ≤ periodicTorsion G := by
  intro G
  have hZ1 : (⊤ : Subgroup (Multiplicative ℤ)).lowerCentralSeries 1 = ⊥ :=
    Subgroup.lowerCentralSeries_one_eq_bot_iff.mpr inferInstance
  have hZ2 : (⊤ : Subgroup (Multiplicative ℤ)).lowerCentralSeries 2 = ⊥ :=
    le_bot_iff.mp
      (((⊤ : Subgroup (Multiplicative ℤ)).lowerCentralSeries_antitone (by omega : 1 ≤ 2)).trans_eq
        hZ1)
  have hL1 : (⊤ : Subgroup G).lowerCentralSeries 1 =
      ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1).prod ⊥ := by
    rw [Subgroup.top_lowerCentralSeries_prod, hZ1]
  have hL2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ := by
    rw [Subgroup.top_lowerCentralSeries_prod, DihedralGroup.lowerCentralSeries_two_four_eq_bot,
      hZ2, Subgroup.bot_prod_bot]
  let _ : IsNilpotent G := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, hL2⟩
  have hL1_ne : (⊤ : Subgroup G).lowerCentralSeries 1 ≠ ⊥ := by
    intro hbot
    rw [hL1, Subgroup.prod_eq_bot_iff] at hbot
    exact DihedralGroup.lowerCentralSeries_one_four_ne_bot hbot.1
  have hL1_fin : Finite ↥((⊤ : Subgroup G).lowerCentralSeries 1) := by
    rw [hL1]
    have : NeZero 4 := ⟨by decide⟩
    exact Finite.of_equiv _
      (((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1).prodEquiv
        (⊥ : Subgroup (Multiplicative ℤ))).toEquiv.symm
  have hQ1_fin : Finite (↥((⊤ : Subgroup G).lowerCentralSeries 1) ⧸
      ((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf
        ((⊤ : Subgroup G).lowerCentralSeries 1)) := by
    let _ := hL1_fin
    infer_instance
  have hQ0_inf : Infinite (↥((⊤ : Subgroup G).lowerCentralSeries 0) ⧸
      ((⊤ : Subgroup G).lowerCentralSeries 1).subgroupOf
        ((⊤ : Subgroup G).lowerCentralSeries 0)) := by
    let proj : ↥((⊤ : Subgroup G).lowerCentralSeries 0) ⧸
        ((⊤ : Subgroup G).lowerCentralSeries 1).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries 0) →* Multiplicative ℤ :=
      QuotientGroup.lift _
        ((MonoidHom.snd (DihedralGroup 4) (Multiplicative ℤ)).comp
          ((⊤ : Subgroup G).lowerCentralSeries 0).subtype)
        fun x hx ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype]
          have hx1 : x.val ∈ ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1).prod
              (⊥ : Subgroup (Multiplicative ℤ)) := hL1 ▸ Subgroup.mem_subgroupOf.mp hx
          exact Subgroup.mem_bot.mp hx1.2
    have hproj_surj : Function.Surjective proj := fun z ↦
      ⟨QuotientGroup.mk ⟨(1, z), Subgroup.lowerCentralSeries_zero (⊤ : Subgroup G) ▸
        Subgroup.mem_top _⟩, rfl⟩
    exact Infinite.of_surjective proj hproj_surj
  have htor : (⊤ : Subgroup G).lowerCentralSeries 1 ≤ periodicTorsion G :=
    Subgroup.lowerCentralSeries_one_le_periodicTorsion_of_finite_quotients hL2 fun k hk1 hk2 ↦ by
      have hk : k = 1 := by omega
      subst hk
      exact hQ1_fin
  exact ⟨inferInstance, hQ0_inf, hL1_ne, hL2, hQ1_fin, htor⟩

end Group

namespace TauCeti.HeisenbergGroup

private lemma isMulTorsionFree_heisenbergInt : IsMulTorsionFree (HeisenbergGroup ℤ) :=
  Group.isMulTorsionFree_iff_pow_eq_one.mpr fun n hn a han ↦ by
    have hx : (n : ℤ) * a.x = 0 := by
      simpa [pow_eq, Int.nsmul_eq_mul] using congrArg HeisenbergGroup.x han
    have hy : (n : ℤ) * a.y = 0 := by
      simpa [pow_eq, Int.nsmul_eq_mul] using congrArg HeisenbergGroup.y han
    have hax : a.x = 0 := (mul_eq_zero.mp hx).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
    have hay : a.y = 0 := (mul_eq_zero.mp hy).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
    have hz : (n : ℤ) * a.z = 0 := by
      simpa [pow_eq, hax, hay, Int.nsmul_eq_mul] using congrArg HeisenbergGroup.z han
    have haz : a.z = 0 := (mul_eq_zero.mp hz).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
    ext <;> simp [hax, hay, haz]

/-- In the integer Heisenberg group $H_3(\mathbb{Z})$, the derived subgroup
$\gamma_1(H_3(\mathbb{Z})) = [H_3(\mathbb{Z}), H_3(\mathbb{Z})]$ is nontrivial ($\ne \bot$). -/
theorem lowerCentralSeries_one_int_ne_bot :
    (⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 1 ≠ ⊥ := by
  intro hbot
  have hmem : (⟨0, 0, 1⟩ : HeisenbergGroup ℤ) ∈
      (⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 1 := by
    rw [lowerCentralSeries_one_int, mem_zAxis_iff]
    exact ⟨rfl, rfl⟩
  have hne : (⟨0, 0, 1⟩ : HeisenbergGroup ℤ) ≠ 1 := fun h ↦ one_ne_zero (congrArg z h)
  exact hne (Subgroup.mem_bot.mp (hbot ▸ hmem))

/-- Canonical isomorphism identifying the degree-$1$ lower central factor of $H_3(\mathbb{Z})$
with `Multiplicative ℤ`. -/
def quotientLowerCentralSeriesOneMulEquivInt :
    ↥((⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 1) ⧸
        ((⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 2).subgroupOf
          ((⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 1) ≃*
      Multiplicative ℤ :=
  (QuotientGroup.quotientMulEquivOfEq
    (by rw [lowerCentralSeries_two_int, Subgroup.bot_subgroupOf])).trans
    (QuotientGroup.quotientBot.trans
      ((MulEquiv.subgroupCongr lowerCentralSeries_one_int).trans zAxisMulEquivInt))

/-- Definitional unfolding of `TauCeti.HeisenbergGroup.quotientLowerCentralSeriesOneMulEquivInt`. -/
theorem quotientLowerCentralSeriesOneMulEquivInt_def :
    quotientLowerCentralSeriesOneMulEquivInt =
      (QuotientGroup.quotientMulEquivOfEq
        (by rw [lowerCentralSeries_two_int, Subgroup.bot_subgroupOf])).trans
        (QuotientGroup.quotientBot.trans
          ((MulEquiv.subgroupCongr lowerCentralSeries_one_int).trans zAxisMulEquivInt)) :=
  rfl

/-- Evaluation of `TauCeti.HeisenbergGroup.quotientLowerCentralSeriesOneMulEquivInt` on cosets. -/
@[grind =]
theorem quotientLowerCentralSeriesOneMulEquivInt_mk
    (a : ↥((⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 1)) :
    quotientLowerCentralSeriesOneMulEquivInt (QuotientGroup.mk a) =
      Multiplicative.ofAdd a.val.z := by
  rw [quotientLowerCentralSeriesOneMulEquivInt_def, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk, MulEquiv.trans_apply, MulEquiv.trans_apply,
    zAxisMulEquivInt_apply]
  rfl

/-- Evaluation of `TauCeti.HeisenbergGroup.quotientLowerCentralSeriesOneMulEquivInt.symm` on
`Multiplicative ℤ`. -/
@[grind =]
theorem quotientLowerCentralSeriesOneMulEquivInt_symm (m : Multiplicative ℤ) :
    quotientLowerCentralSeriesOneMulEquivInt.symm m =
      QuotientGroup.mk
        ⟨⟨0, 0, Multiplicative.toAdd m⟩,
          lowerCentralSeries_one_int.symm ▸ mem_zAxis_iff.mpr ⟨rfl, rfl⟩⟩ :=
  quotientLowerCentralSeriesOneMulEquivInt.symm_apply_eq.mpr
    (by rw [quotientLowerCentralSeriesOneMulEquivInt_mk, ofAdd_toAdd])

/-- The degree-$1$ lower central factor of $H_3(\mathbb{Z})$ is infinite. -/
instance instInfiniteQuotientLowerCentralSeriesOneInt :
    Infinite (↥((⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 1) ⧸
      ((⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 2).subgroupOf
        ((⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 1)) :=
  Infinite.of_injective _ quotientLowerCentralSeriesOneMulEquivInt.symm.injective

/-- In $H_3(\mathbb{Z})$, the derived subgroup $\gamma_1(H_3(\mathbb{Z}))$ is torsion-free. -/
theorem isMulTorsionFree_lowerCentralSeries_one_int :
    IsMulTorsionFree ↥((⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 1) := by
  have e : ↥((⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 1) ≃* Multiplicative ℤ :=
    (MulEquiv.subgroupCongr lowerCentralSeries_one_int).trans zAxisMulEquivInt
  exact Group.isMulTorsionFree_iff_pow_eq_one.mpr fun n hn x hxn ↦
    e.injective (map_one e ▸ (Group.isMulTorsionFree_iff_pow_eq_one.mp inferInstance n hn
      (e x) (map_pow e x n ▸ hxn ▸ map_one e)))

/-- In $H_3(\mathbb{Z})$, $\gamma_1(H_3(\mathbb{Z}))$ is not contained in
`Group.periodicTorsion (HeisenbergGroup ℤ)`. -/
theorem not_lowerCentralSeries_one_le_periodicTorsion_int :
    ¬ (⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 1 ≤
        Group.periodicTorsion (HeisenbergGroup ℤ) := by
  intro hle
  have htf := isMulTorsionFree_heisenbergInt
  have htor : Group.periodicTorsion (HeisenbergGroup ℤ) = ⊥ :=
    Group.periodicTorsion_eq_bot_iff_isMulTorsionFree.mpr htf
  exact lowerCentralSeries_one_int_ne_bot (le_bot_iff.mp (hle.trans_eq htor))

/-- **Sharpness witness on $H_3(\mathbb{Z})$**: $H_3(\mathbb{Z})$ is nontrivial and nilpotent
with $\gamma_2(H_3(\mathbb{Z})) = \bot$ and $\gamma_1(H_3(\mathbb{Z})) \ne \bot$, yet its
degree-$1$ lower central factor is infinite, $\gamma_1(H_3(\mathbb{Z}))$ is torsion-free, and
$\gamma_1(H_3(\mathbb{Z})) \not\le \tau(H_3(\mathbb{Z}))$. Thus the finiteness hypothesis on
positive-degree lower central factors cannot be dropped. -/
theorem lowerCentralQuotient_sharpness_witness_int :
    Nontrivial (HeisenbergGroup ℤ) ∧
      (⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 1 ≠ ⊥ ∧
      (⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 2 = ⊥ ∧
      Infinite (↥((⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 1) ⧸
        ((⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 2).subgroupOf
          ((⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 1)) ∧
      IsMulTorsionFree ↥((⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 1) ∧
      ¬ (⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 1 ≤
          Group.periodicTorsion (HeisenbergGroup ℤ) :=
  ⟨⟨⟨⟨1, 0, 0⟩, 1, fun h ↦ one_ne_zero (congrArg x h)⟩⟩,
    lowerCentralSeries_one_int_ne_bot, lowerCentralSeries_two_int,
    instInfiniteQuotientLowerCentralSeriesOneInt, isMulTorsionFree_lowerCentralSeries_one_int,
    not_lowerCentralSeries_one_le_periodicTorsion_int⟩

end TauCeti.HeisenbergGroup

end
