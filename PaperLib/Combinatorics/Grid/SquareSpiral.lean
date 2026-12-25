/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Square-Spiral Lattice Bijection

This module constructs the explicit planar square-spiral bijection
`PaperLib.Combinatorics.Grid.squareSpiral : ℕ → ℤ × ℤ` together with its explicit inverse
`PaperLib.Combinatorics.Grid.squareSpiralIdx : ℤ × ℤ → ℕ`, packages them as the canonical
equivalence `PaperLib.Combinatorics.Grid.squareSpiralEquiv : ℕ ≃ ℤ × ℤ`, and establishes centered
square box containment and cardinality formulas, the nearest-neighbor unit $\ell_1$ step property,
and complete grid-search first-hit bounds.

Starting from `squareSpiral 0 = (0, 0)`, each $\ell_\infty$ shell $r \ge 1$ is traversed
counterclockwise over indices $(2r - 1)^2 \le n < (2r + 1)^2$ along four edges of length $2r$:
the right edge $(r, t + 1 - r)$ for $0 \le t < 2r$, the top edge $(r - 1 - (t - 2r), r)$ for
$2r \le t < 4r$, the left edge $(-r, r - 1 - (t - 4r))$ for $4r \le t < 6r$, and the bottom edge
$(-r + 1 + (t - 6r), -r)$ for $6r \le t < 8r$, where $t = n - (2r - 1)^2$.

## Main definitions

- `PaperLib.Combinatorics.Grid.squareSpiral`, `PaperLib.Combinatorics.Grid.squareSpiralIdx`:
  explicit forward and inverse square-spiral maps between $\mathbb{N}$ and $\mathbb{Z} \times
  \mathbb{Z}$.
- `PaperLib.Combinatorics.Grid.squareSpiralEquiv`: canonical equivalence
  $\mathbb{N} \simeq \mathbb{Z} \times \mathbb{Z}$.

## Main results

- `PaperLib.Combinatorics.Grid.squareSpiral_def`,
  `PaperLib.Combinatorics.Grid.squareSpiralIdx_def`,
  `PaperLib.Combinatorics.Grid.squareSpiral_zero`,
  `PaperLib.Combinatorics.Grid.squareSpiralIdx_zero`,
  `PaperLib.Combinatorics.Grid.squareSpiralIdx_squareSpiral`,
  `PaperLib.Combinatorics.Grid.squareSpiral_squareSpiralIdx`: definitional unfolding and `@[simp]`
  cancellation API.
- `PaperLib.Combinatorics.Grid.squareSpiralEquiv_def`,
  `PaperLib.Combinatorics.Grid.squareSpiralEquiv_apply`,
  `PaperLib.Combinatorics.Grid.squareSpiralEquiv_symm_apply`,
  `PaperLib.Combinatorics.Grid.squareSpiral_injective`,
  `PaperLib.Combinatorics.Grid.squareSpiral_surjective`,
  `PaperLib.Combinatorics.Grid.squareSpiral_eq_zero_iff`,
  `PaperLib.Combinatorics.Grid.squareSpiralIdx_eq_zero_iff`: equivalence API and origin
  characterizations.
- `PaperLib.Combinatorics.Grid.squareSpiral_mem_box_iff`,
  `PaperLib.Combinatorics.Grid.image_range_squareSpiral`,
  `PaperLib.Combinatorics.Grid.card_box_eq`,
  `PaperLib.Combinatorics.Grid.card_image_range_squareSpiral`: exact centered square box
  characterization $|x|, |y| \le M \iff n < (2M + 1)^2$, image identity, and box cardinality
  $(2M + 1)^2$.
- `PaperLib.Combinatorics.Grid.squareSpiral_step_l1`: unit $\ell_1$ step identity
  $|x_{n+1} - x_n| + |y_{n+1} - y_n| = 1$ for all $n \in \mathbb{N}$.
- `PaperLib.Combinatorics.Grid.exists_lt_sq_of_mem_box`,
  `PaperLib.Combinatorics.Grid.exists_lt_sq_mem_of_nonempty`,
  `PaperLib.Combinatorics.Grid.card_box_ten`, `PaperLib.Combinatorics.Grid.card_box_fifteen`,
  `PaperLib.Combinatorics.Grid.squareSpiral_one` through
  `PaperLib.Combinatorics.Grid.squareSpiral_eight`: grid-search completeness, first-hit index upper
  bounds, and concrete trajectory and cardinality evaluations.

## Implementation notes

Shell indices for $n \ge 1$ are recovered explicitly via `spiralShell n = (Nat.sqrt n + 1) / 2`,
giving the unique $r \ge 1$ with $(2r - 1)^2 \le n < (2r + 1)^2$. Only `squareSpiral`,
`squareSpiralIdx`, and `squareSpiralEquiv` are marked `@[expose]`.

## References

- M. L. Stein, S. M. Ulam and M. B. Wells, *A Visual Display of Some Properties of the
  Distribution of Primes*, Amer. Math. Monthly **71** (1964), 516–520, `doi:10.2307/2312588`.
  Their numbering on p. 516 (Fig. 1 on p. 517) assigns label `n + 1` to `squareSpiral n`.
  The orientation is unchanged. This module proves inverse laws and box bounds locally.

Background on lattices, the Lee metric and enumeration:

- J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Springer, 1999,
  `doi:10.1007/978-1-4757-6568-7`.
- S. W. Golomb and L. R. Welch, *Perfect Codes in the Lee Metric and the Packing of Polyominoes*,
  SIAM J. Appl. Math. **18** (1970), 302–317, `doi:10.1137/0118025`.
- R. P. Stanley, *Enumerative Combinatorics*, vol. 1, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.

Source attribution:

- Pouya Agheli, Hamzeh Beyranvand, Mohammad Javad Emadi, *UAV-Assisted Underwater Sensor
  Networks using RF and Optical Wireless Links*, arXiv:2104.13236 (2021) (source licensed under
  CC BY 4.0).

## Tags

square spiral, integer lattice, grid enumeration, Manhattan distance, bijection
-/

public section

namespace PaperLib.Combinatorics.Grid

section ShellArithmetic

private def spiralShell (n : ℕ) : ℕ :=
  (Nat.sqrt n + 1) / 2

private lemma shell_sq_add_eight_mul {r : ℕ} (hr : 1 ≤ r) :
    (2 * r - 1) ^ 2 + 8 * r = (2 * r + 1) ^ 2 := by
  rcases r with _ | k
  · omega
  · have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub]
    ring

private lemma spiralShell_spec {n : ℕ} (hn : n ≠ 0) :
    1 ≤ spiralShell n ∧ (2 * spiralShell n - 1) ^ 2 ≤ n ∧ n < (2 * spiralShell n + 1) ^ 2 := by
  set s := Nat.sqrt n
  have hs_le : s * s ≤ n := Nat.sqrt_le n
  have hs_lt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have hs_pos : 1 ≤ s := by
    by_contra hlt
    have hs0 : s = 0 := by omega
    rw [hs0] at hs_lt
    omega
  rcases Nat.mod_two_eq_zero_or_one s with hpar | hpar
  · set m := s / 2 - 1
    have hs_eq : s = 2 * m + 2 := by omega
    have hr_eq : spiralShell n = m + 1 := by
      dsimp only [spiralShell]
      omega
    rw [hr_eq]
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hsub]
    refine ⟨by omega, ?_, ?_⟩
    · have h1 : (2 * m + 1) ^ 2 ≤ (2 * m + 2) * (2 * m + 2) := by nlinarith
      exact h1.trans (hs_eq ▸ hs_le)
    · have h2 : (2 * m + 2 + 1) * (2 * m + 2 + 1) = (2 * (m + 1) + 1) ^ 2 := by ring
      exact (hs_eq ▸ hs_lt).trans_eq h2
  · set m := s / 2
    have hs_eq : s = 2 * m + 1 := by omega
    have hr_eq : spiralShell n = m + 1 := by
      dsimp only [spiralShell]
      omega
    rw [hr_eq]
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hsub]
    refine ⟨by omega, ?_, ?_⟩
    · have h1 : (2 * m + 1) ^ 2 = (2 * m + 1) * (2 * m + 1) := by ring
      exact h1.trans_le (hs_eq ▸ hs_le)
    · have h2 : (2 * m + 1 + 1) * (2 * m + 1 + 1) < (2 * (m + 1) + 1) ^ 2 := by nlinarith
      exact (hs_eq ▸ hs_lt).trans h2

private lemma spiralShell_unique {n r : ℕ} (hr : 1 ≤ r)
    (hlo : (2 * r - 1) ^ 2 ≤ n) (hhi : n < (2 * r + 1) ^ 2) :
    spiralShell n = r := by
  rcases r with _ | m
  · omega
  · have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hsub] at hlo
    have h1 : (2 * m + 1) * (2 * m + 1) ≤ n := by
      have heq : (2 * m + 1) * (2 * m + 1) = (2 * m + 1) ^ 2 := by ring
      exact heq.trans_le hlo
    have h2 : n < (2 * m + 3) ^ 2 := by
      have heq : (2 * (m + 1) + 1) ^ 2 = (2 * m + 3) ^ 2 := by ring
      exact hhi.trans_eq heq
    have hs1 : 2 * m + 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr h1
    have hs2 : Nat.sqrt n < 2 * m + 3 := Nat.sqrt_lt'.mpr h2
    dsimp only [spiralShell]
    omega

private lemma max_natAbs_eq_of_bounds {x y : ℤ} {r : ℕ}
    (hx1 : -(r : ℤ) ≤ x) (hx2 : x ≤ r) (hy1 : -(r : ℤ) ≤ y) (hy2 : y ≤ r)
    (hat : x = r ∨ x = -(r : ℤ) ∨ y = r ∨ y = -(r : ℤ)) :
    max x.natAbs y.natAbs = r := by
  have hxle : x.natAbs ≤ r := by omega
  have hyle : y.natAbs ≤ r := by omega
  rcases hat with rfl | h | rfl | h
  · rw [Int.natAbs_natCast, max_eq_left hyle]
  · rw [h, Int.natAbs_neg, Int.natAbs_natCast, max_eq_left hyle]
  · rw [Int.natAbs_natCast, max_eq_right hxle]
  · rw [h, Int.natAbs_neg, Int.natAbs_natCast, max_eq_right hxle]

private lemma bounds_of_max_natAbs_eq {x y : ℤ} {r : ℕ}
    (h : max x.natAbs y.natAbs = r) :
    -(r : ℤ) ≤ x ∧ x ≤ r ∧ -(r : ℤ) ≤ y ∧ y ≤ r ∧
      (x = r ∨ x = -(r : ℤ) ∨ y = r ∨ y = -(r : ℤ)) := by
  have hx : x.natAbs ≤ r := h ▸ le_max_left _ _
  have hy : y.natAbs ≤ r := h ▸ le_max_right _ _
  have hmax : x.natAbs = r ∨ y.natAbs = r := by
    rcases le_total x.natAbs y.natAbs with hxy | hyx
    · right; rwa [max_eq_right hxy] at h
    · left; rwa [max_eq_left hyx] at h
  omega

end ShellArithmetic

section SquareSpiralDefs

/-- Explicit planar square-spiral bijection $\mathbb{N} \to \mathbb{Z} \times \mathbb{Z}$
starting at `squareSpiral 0 = (0, 0)` and traversing each $\ell_\infty$ shell $r \ge 1$
counterclockwise over $(2r - 1)^2 \le n < (2r + 1)^2$ along four edges of length $2r$. -/
@[expose]
def squareSpiral (n : ℕ) : ℤ × ℤ :=
  if n = 0 then (0, 0)
  else
    let r : ℕ := (Nat.sqrt n + 1) / 2
    let t : ℕ := n - (2 * r - 1) ^ 2
    let ri : ℤ := r
    let ti : ℤ := t
    if t < 2 * r then (ri, ti + 1 - ri)
    else if t < 4 * r then (ri - 1 - (ti - 2 * ri), ri)
    else if t < 6 * r then (-ri, ri - 1 - (ti - 4 * ri))
    else (-ri + 1 + (ti - 6 * ri), -ri)

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.squareSpiral`. -/
lemma squareSpiral_def (n : ℕ) :
    squareSpiral n =
      if n = 0 then (0, 0)
      else
        let r : ℕ := (Nat.sqrt n + 1) / 2
        let t : ℕ := n - (2 * r - 1) ^ 2
        let ri : ℤ := r
        let ti : ℤ := t
        if t < 2 * r then (ri, ti + 1 - ri)
        else if t < 4 * r then (ri - 1 - (ti - 2 * ri), ri)
        else if t < 6 * r then (-ri, ri - 1 - (ti - 4 * ri))
        else (-ri + 1 + (ti - 6 * ri), -ri) := rfl

/-- Explicit inverse index map $\mathbb{Z} \times \mathbb{Z} \to \mathbb{N}$ of
`PaperLib.Combinatorics.Grid.squareSpiral`, mapping $(0, 0) \mapsto 0$ and each lattice point $p$
on $\ell_\infty$ shell $r = \max(|p_1|, |p_2|) \ge 1$ to its unique index in
$[(2r - 1)^2, (2r + 1)^2)$. -/
@[expose]
def squareSpiralIdx (p : ℤ × ℤ) : ℕ :=
  let r : ℕ := max p.1.natAbs p.2.natAbs
  if r = 0 then 0
  else
    let base : ℕ := (2 * r - 1) ^ 2
    let ri : ℤ := r
    if p.1 = ri ∧ -ri < p.2 then base + (p.2 + ri - 1).toNat
    else if p.2 = ri ∧ p.1 < ri then base + (3 * ri - 1 - p.1).toNat
    else if p.1 = -ri ∧ p.2 < ri then base + (5 * ri - 1 - p.2).toNat
    else base + (7 * ri - 1 + p.1).toNat

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.squareSpiralIdx`. -/
lemma squareSpiralIdx_def (p : ℤ × ℤ) :
    squareSpiralIdx p =
      let r : ℕ := max p.1.natAbs p.2.natAbs
      if r = 0 then 0
      else
        let base : ℕ := (2 * r - 1) ^ 2
        let ri : ℤ := r
        if p.1 = ri ∧ -ri < p.2 then base + (p.2 + ri - 1).toNat
        else if p.2 = ri ∧ p.1 < ri then base + (3 * ri - 1 - p.1).toNat
        else if p.1 = -ri ∧ p.2 < ri then base + (5 * ri - 1 - p.2).toNat
        else base + (7 * ri - 1 + p.1).toNat := rfl

/-- The square spiral starts at the origin $(0, 0)$. -/
@[simp, grind =]
lemma squareSpiral_zero : squareSpiral 0 = (0, 0) := rfl

/-- The inverse spiral index of the origin $(0, 0)$ is $0$. -/
@[simp, grind =]
lemma squareSpiralIdx_zero : squareSpiralIdx (0, 0) = 0 := rfl

private lemma squareSpiral_shell_offset {r t : ℕ} (hr : 1 ≤ r) (ht : t < 8 * r) :
    squareSpiral ((2 * r - 1) ^ 2 + t) =
      if t < 2 * r then ((r : ℤ), (t : ℤ) + 1 - r)
      else if t < 4 * r then ((r : ℤ) - 1 - ((t : ℤ) - 2 * r), (r : ℤ))
      else if t < 6 * r then (-(r : ℤ), (r : ℤ) - 1 - ((t : ℤ) - 4 * r))
      else (-(r : ℤ) + 1 + ((t : ℤ) - 6 * r), -(r : ℤ)) := by
  have h8 : (2 * r - 1) ^ 2 + 8 * r = (2 * r + 1) ^ 2 := shell_sq_add_eight_mul hr
  have hpos : 1 ≤ (2 * r - 1) ^ 2 := Nat.one_le_pow 2 (2 * r - 1) (by omega)
  have hn0 : (2 * r - 1) ^ 2 + t ≠ 0 := by omega
  have hr_eq : (Nat.sqrt ((2 * r - 1) ^ 2 + t) + 1) / 2 = r :=
    spiralShell_unique hr (Nat.le_add_right _ _) (by omega)
  rw [squareSpiral_def]
  simp only [hn0, ↓reduceIte, hr_eq, Nat.add_sub_cancel_left]

private lemma squareSpiral_shell_max_natAbs {n r : ℕ} (hr : 1 ≤ r)
    (hlo : (2 * r - 1) ^ 2 ≤ n) (hhi : n < (2 * r + 1) ^ 2) :
    max (squareSpiral n).1.natAbs (squareSpiral n).2.natAbs = r := by
  have h8 : (2 * r - 1) ^ 2 + 8 * r = (2 * r + 1) ^ 2 := shell_sq_add_eight_mul hr
  set t := n - (2 * r - 1) ^ 2
  have ht_lt : t < 8 * r := by omega
  rw [← Nat.add_sub_cancel' hlo, squareSpiral_shell_offset hr ht_lt]
  split_ifs <;>
    exact max_natAbs_eq_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega)

end SquareSpiralDefs

section SquareSpiralBijection

/-- `PaperLib.Combinatorics.Grid.squareSpiralIdx` is a left inverse to
`PaperLib.Combinatorics.Grid.squareSpiral`. -/
@[simp, grind =]
theorem squareSpiralIdx_squareSpiral (n : ℕ) :
    squareSpiralIdx (squareSpiral n) = n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  obtain ⟨hr, hlo, hhi⟩ := spiralShell_spec hn0
  set r := spiralShell n
  have h8 : (2 * r - 1) ^ 2 + 8 * r = (2 * r + 1) ^ 2 := shell_sq_add_eight_mul hr
  have hmax : max (squareSpiral n).1.natAbs (squareSpiral n).2.natAbs = r :=
    squareSpiral_shell_max_natAbs hr hlo hhi
  have hr0 : r ≠ 0 := by omega
  set t := n - (2 * r - 1) ^ 2
  have ht_lt : t < 8 * r := by omega
  rw [squareSpiralIdx_def]
  simp only [hmax, hr0, ↓reduceIte]
  rw [← Nat.add_sub_cancel' hlo, squareSpiral_shell_offset hr ht_lt]
  split_ifs <;> omega

/-- `PaperLib.Combinatorics.Grid.squareSpiralIdx` is a right inverse to
`PaperLib.Combinatorics.Grid.squareSpiral`. -/
@[simp, grind =]
theorem squareSpiral_squareSpiralIdx (p : ℤ × ℤ) :
    squareSpiral (squareSpiralIdx p) = p := by
  rcases p with ⟨x, y⟩
  set r := max x.natAbs y.natAbs
  by_cases hr0 : r = 0
  · have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0 hy0
    simp
  have hr : 1 ≤ r := by omega
  obtain ⟨hx1, hx2, hy1, hy2, hat⟩ := bounds_of_max_natAbs_eq (rfl : max x.natAbs y.natAbs = r)
  rw [squareSpiralIdx_def]
  simp only [r, hr0, ↓reduceIte]
  split_ifs <;>
  · rw [squareSpiral_shell_offset hr (by omega)]
    split_ifs <;> ext <;> omega

/-- Canonical equivalence $\mathbb{N} \simeq \mathbb{Z} \times \mathbb{Z}$ given by the planar
square spiral. -/
@[expose]
def squareSpiralEquiv : ℕ ≃ ℤ × ℤ where
  toFun := squareSpiral
  invFun := squareSpiralIdx
  left_inv := squareSpiralIdx_squareSpiral
  right_inv := squareSpiral_squareSpiralIdx

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.squareSpiralEquiv`. -/
lemma squareSpiralEquiv_def :
    (squareSpiralEquiv : ℕ → ℤ × ℤ) = squareSpiral := rfl

/-- Forward evaluation of `PaperLib.Combinatorics.Grid.squareSpiralEquiv`. -/
@[simp, grind =]
lemma squareSpiralEquiv_apply (n : ℕ) :
    squareSpiralEquiv n = squareSpiral n := rfl

/-- Inverse evaluation of `PaperLib.Combinatorics.Grid.squareSpiralEquiv`. -/
@[simp, grind =]
lemma squareSpiralEquiv_symm_apply (p : ℤ × ℤ) :
    squareSpiralEquiv.symm p = squareSpiralIdx p := rfl

/-- Injectivity of `PaperLib.Combinatorics.Grid.squareSpiral`. -/
theorem squareSpiral_injective : Function.Injective squareSpiral :=
  squareSpiralEquiv.injective

/-- Surjectivity of `PaperLib.Combinatorics.Grid.squareSpiral`. -/
theorem squareSpiral_surjective : Function.Surjective squareSpiral :=
  squareSpiralEquiv.surjective

/-- `PaperLib.Combinatorics.Grid.squareSpiral n` equals $(0, 0)$ if and only if $n = 0$. -/
lemma squareSpiral_eq_zero_iff (n : ℕ) :
    squareSpiral n = (0, 0) ↔ n = 0 := by
  constructor
  · intro h
    simpa using congrArg squareSpiralIdx h
  · rintro rfl
    exact squareSpiral_zero

/-- `PaperLib.Combinatorics.Grid.squareSpiralIdx p` equals $0$ if and only if $p = (0, 0)$. -/
lemma squareSpiralIdx_eq_zero_iff (p : ℤ × ℤ) :
    squareSpiralIdx p = 0 ↔ p = (0, 0) := by
  constructor
  · intro h
    simpa using congrArg squareSpiral h
  · rintro rfl
    exact squareSpiralIdx_zero

end SquareSpiralBijection

section BoxContainmentAndCardinality

/-- Centered square box containment characterization: `squareSpiral n` lies in
$[-M, M]^2$ if and only if $n < (2M + 1)^2$. -/
theorem squareSpiral_mem_box_iff (M n : ℕ) :
    (squareSpiral n).1.natAbs ≤ M ∧ (squareSpiral n).2.natAbs ≤ M ↔ n < (2 * M + 1) ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hpos : 0 < (2 * M + 1) ^ 2 := sq_pos_of_pos (Nat.succ_pos (2 * M))
    simp [hpos]
  obtain ⟨hr, hlo, hhi⟩ := spiralShell_spec hn0
  set r := spiralShell n
  have hmax : max (squareSpiral n).1.natAbs (squareSpiral n).2.natAbs = r :=
    squareSpiral_shell_max_natAbs hr hlo hhi
  have hbox : ((squareSpiral n).1.natAbs ≤ M ∧ (squareSpiral n).2.natAbs ≤ M) ↔ r ≤ M := by
    omega
  rw [hbox]
  constructor
  · intro hrM
    have hle : (2 * r + 1) ^ 2 ≤ (2 * M + 1) ^ 2 := by nlinarith
    exact hhi.trans_le hle
  · intro hnM
    have hlt : (2 * r - 1) ^ 2 < (2 * M + 1) ^ 2 := hlo.trans_lt hnM
    rcases r with _ | k
    · omega
    · have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub] at hlt
      nlinarith

/-- The first $(2M + 1)^2$ points of `PaperLib.Combinatorics.Grid.squareSpiral` enumerate the
centered square box $[-M, M] \times [-M, M]$ in $\mathbb{Z} \times \mathbb{Z}$. -/
theorem image_range_squareSpiral (M : ℕ) :
    (Finset.range ((2 * M + 1) ^ 2)).image squareSpiral =
      Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M := by
  ext ⟨x, y⟩
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨n, hn, hsp⟩
    have hbox : (squareSpiral n).1.natAbs ≤ M ∧ (squareSpiral n).2.natAbs ≤ M :=
      (squareSpiral_mem_box_iff M n).mpr hn
    rw [hsp] at hbox
    omega
  · rintro ⟨hx, hy⟩
    refine ⟨squareSpiralIdx (x, y), ?_, squareSpiral_squareSpiralIdx (x, y)⟩
    rw [← squareSpiral_mem_box_iff M (squareSpiralIdx (x, y)), squareSpiral_squareSpiralIdx]
    omega

/-- The centered square integer box $[-M, M] \times [-M, M]$ has cardinality $(2M + 1)^2$. -/
theorem card_box_eq (M : ℕ) :
    (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).card = (2 * M + 1) ^ 2 := by
  rw [Finset.card_product, Int.card_Icc]
  have hcast : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by omega
  rw [hcast, Int.toNat_natCast, sq]

/-- The image of `Finset.range ((2 * M + 1) ^ 2)` under
`PaperLib.Combinatorics.Grid.squareSpiral` has cardinality $(2M + 1)^2$. -/
theorem card_image_range_squareSpiral (M : ℕ) :
    ((Finset.range ((2 * M + 1) ^ 2)).image squareSpiral).card = (2 * M + 1) ^ 2 := by
  rw [image_range_squareSpiral, card_box_eq]

end BoxContainmentAndCardinality

section ShellOneValues

/-- Shell-$1$ value at index $1$: `squareSpiral 1 = (1, 0)`. -/
theorem squareSpiral_one : squareSpiral 1 = (1, 0) := by
  rw [show (1 : ℕ) = (2 * 1 - 1) ^ 2 + 0 by decide,
    squareSpiral_shell_offset (r := 1) (by decide) (by decide)]
  rfl

/-- Shell-$1$ value at index $2$: `squareSpiral 2 = (1, 1)`. -/
theorem squareSpiral_two : squareSpiral 2 = (1, 1) := by
  rw [show (2 : ℕ) = (2 * 1 - 1) ^ 2 + 1 by decide,
    squareSpiral_shell_offset (r := 1) (by decide) (by decide)]
  rfl

/-- Shell-$1$ value at index $3$: `squareSpiral 3 = (0, 1)`. -/
theorem squareSpiral_three : squareSpiral 3 = (0, 1) := by
  rw [show (3 : ℕ) = (2 * 1 - 1) ^ 2 + 2 by decide,
    squareSpiral_shell_offset (r := 1) (by decide) (by decide)]
  rfl

/-- Shell-$1$ value at index $4$: `squareSpiral 4 = (-1, 1)`. -/
theorem squareSpiral_four : squareSpiral 4 = (-1, 1) := by
  rw [show (4 : ℕ) = (2 * 1 - 1) ^ 2 + 3 by decide,
    squareSpiral_shell_offset (r := 1) (by decide) (by decide)]
  rfl

/-- Shell-$1$ value at index $5$: `squareSpiral 5 = (-1, 0)`. -/
theorem squareSpiral_five : squareSpiral 5 = (-1, 0) := by
  rw [show (5 : ℕ) = (2 * 1 - 1) ^ 2 + 4 by decide,
    squareSpiral_shell_offset (r := 1) (by decide) (by decide)]
  rfl

/-- Shell-$1$ value at index $6$: `squareSpiral 6 = (-1, -1)`. -/
theorem squareSpiral_six : squareSpiral 6 = (-1, -1) := by
  rw [show (6 : ℕ) = (2 * 1 - 1) ^ 2 + 5 by decide,
    squareSpiral_shell_offset (r := 1) (by decide) (by decide)]
  rfl

/-- Shell-$1$ value at index $7$: `squareSpiral 7 = (0, -1)`. -/
theorem squareSpiral_seven : squareSpiral 7 = (0, -1) := by
  rw [show (7 : ℕ) = (2 * 1 - 1) ^ 2 + 6 by decide,
    squareSpiral_shell_offset (r := 1) (by decide) (by decide)]
  rfl

/-- Shell-$1$ value at index $8$: `squareSpiral 8 = (1, -1)`. -/
theorem squareSpiral_eight : squareSpiral 8 = (1, -1) := by
  rw [show (8 : ℕ) = (2 * 1 - 1) ^ 2 + 7 by decide,
    squareSpiral_shell_offset (r := 1) (by decide) (by decide)]
  rfl

end ShellOneValues

section UnitStepProperty

/-- Consecutive points of `PaperLib.Combinatorics.Grid.squareSpiral` are $\ell_1$ nearest
neighbors in $\mathbb{Z} \times \mathbb{Z}$, differing by unit Manhattan distance $1$. -/
theorem squareSpiral_step_l1 (n : ℕ) :
    ((squareSpiral (n + 1)).1 - (squareSpiral n).1).natAbs +
      ((squareSpiral (n + 1)).2 - (squareSpiral n).2).natAbs = 1 := by
  -- Step 1: Handle the initial step from the origin (0, 0) to (1, 0).
  by_cases hn0 : n = 0
  · subst hn0
    rw [squareSpiral_zero, Nat.zero_add, squareSpiral_one]
    omega
  -- Step 2: Decompose n ≥ 1 by shell r and offset t < 8r.
  obtain ⟨hr, hlo, hhi⟩ := spiralShell_spec hn0
  set r := spiralShell n
  have h8 : (2 * r - 1) ^ 2 + 8 * r = (2 * r + 1) ^ 2 := shell_sq_add_eight_mul hr
  set t := n - (2 * r - 1) ^ 2
  have ht_lt : t < 8 * r := by omega
  have hn_eq : n = (2 * r - 1) ^ 2 + t := (Nat.add_sub_cancel' hlo).symm
  -- Step 3: Distinguish shell transition t + 1 = 8r from intra-shell step t + 1 < 8r.
  by_cases ht_end : t + 1 = 8 * r
  · have hr1 : 1 ≤ r + 1 := by omega
    have hsub_eq : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    have hsq_eq : (2 * (r + 1) - 1) ^ 2 = (2 * r + 1) ^ 2 := by rw [hsub_eq]
    have hn1_eq : n + 1 = (2 * (r + 1) - 1) ^ 2 + 0 := by omega
    rw [hn1_eq, hn_eq, squareSpiral_shell_offset hr1 (by omega),
      squareSpiral_shell_offset hr ht_lt]
    split_ifs <;> omega
  · have hn1_eq : n + 1 = (2 * r - 1) ^ 2 + (t + 1) := by omega
    rw [hn1_eq, hn_eq, squareSpiral_shell_offset hr (by omega),
      squareSpiral_shell_offset hr ht_lt]
    split_ifs <;> omega

end UnitStepProperty

section GridSearchCompleteness

/-- Every lattice point $p \in \mathbb{Z} \times \mathbb{Z}$ inside the centered box $[-M, M]^2$
appears along `PaperLib.Combinatorics.Grid.squareSpiral` at an index strictly below
$(2M + 1)^2$. -/
theorem exists_lt_sq_of_mem_box {M : ℕ} {p : ℤ × ℤ}
    (hp1 : p.1.natAbs ≤ M) (hp2 : p.2.natAbs ≤ M) :
    ∃ i < (2 * M + 1) ^ 2, squareSpiral i = p := by
  refine ⟨squareSpiralIdx p, ?_, squareSpiral_squareSpiralIdx p⟩
  rw [← squareSpiral_mem_box_iff M (squareSpiralIdx p), squareSpiral_squareSpiralIdx p]
  exact ⟨hp1, hp2⟩

/-- Any subset $S \subseteq \mathbb{Z} \times \mathbb{Z}$ intersecting the centered box $[-M, M]^2$
is hit by `PaperLib.Combinatorics.Grid.squareSpiral` within the first $(2M + 1)^2$ steps. -/
theorem exists_lt_sq_mem_of_nonempty {M : ℕ} {S : Set (ℤ × ℤ)}
    (hne : ∃ p ∈ S, p.1.natAbs ≤ M ∧ p.2.natAbs ≤ M) :
    ∃ i < (2 * M + 1) ^ 2, squareSpiral i ∈ S := by
  obtain ⟨p, hpS, hp1, hp2⟩ := hne
  obtain ⟨i, hi, rfl⟩ := exists_lt_sq_of_mem_box hp1 hp2
  exact ⟨i, hi, hpS⟩

/-- Cardinality $(2 \cdot 10 + 1)^2 = 441$ of the radius-$10$ centered square box. -/
theorem card_box_ten : (2 * 10 + 1) ^ 2 = 441 := rfl

/-- Cardinality $(2 \cdot 15 + 1)^2 = 961$ of the radius-$15$ centered square box. -/
theorem card_box_fifteen : (2 * 15 + 1) ^ 2 = 961 := rfl

end GridSearchCompleteness

end PaperLib.Combinatorics.Grid

end
