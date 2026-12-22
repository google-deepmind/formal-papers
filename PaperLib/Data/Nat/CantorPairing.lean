module

public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Ring

/-!
# Cantor Diagonal Pairing, Order Rigidity, and Coordinate Slices

Cantor's diagonal pairing function `Nat.cantorPair` enumerates `ℕ × ℕ` along successive
antidiagonals `x + y = s` (`s = 0, 1, 2, …`) in increasing order of `y`:
`cantorPair x y = (x + y + 1).choose 2 + y = (x + y) * (x + y + 1) / 2 + y`.

This module develops:
1. **Explicit triangular inversion (`Nat.cantorDiag`, `Nat.cantorUnpair`, `Nat.cantorEquiv`)**:
   the closed-form diagonal root `cantorDiag z = (Nat.sqrt (8 * z + 1) - 1) / 2`, the Galois
   equivalence `(s + 1).choose 2 ≤ z ↔ s ≤ cantorDiag z`, two-sided triangular interval bounds,
   bijectivity of `Function.uncurry cantorPair` onto `ℕ`, and the antidiagonal-to-interval
   equivalence `Nat.cantorAntidiagEquiv`.
2. **Antidiagonal-lexicographic order isomorphism and rigidity**: characterization of `<` and `≤`
   under `cantorPair` by the antidiagonal-lexicographic well-order on `ℕ × ℕ`, together with
   order-theoretic rigidity showing that any bijection `ℕ × ℕ → ℕ` strictly monotone for this
   order equals `cantorPair`.
3. **Coordinate slices (`Nat.cantorLeftSlice`, `Nat.cantorRightSlice`)**: pairwise disjoint
   partitions of `ℕ` into infinite coordinate fibers `{cantorPair e y | y : ℕ}` and
   `{cantorPair x e | x : ℕ}`, parallel to `Nat.pairColumn` in `TauCeti.Data.Nat.Pairing`.

## Main declarations

* `Nat.cantorPair`, `Nat.cantorDiag`, `Nat.cantorUnpair`, `Nat.cantorEquiv`: Cantor's diagonal
  pairing function, closed-form integer-square-root diagonal index, explicit unpairing map, and
  canonical equivalence `ℕ × ℕ ≃ ℕ`.
* `Nat.choose_succ_two_le_iff_le_cantorDiag`, `Nat.cantorDiag_cantorPair`,
  `Nat.cantorUnpair_cantorPair`, `Nat.cantorPair_cantorUnpair`, `Nat.bijective_uncurry_cantorPair`,
  `Nat.cantorAntidiagEquiv`, `Nat.image_uncurry_cantorPair_antidiagonal`,
  `Nat.card_Ico_choose_succ_two`: Galois inversion, left/right inverse laws, and antidiagonal
  interval bijection of length `s + 1`.
* `Nat.cantorPair_lt_cantorPair_iff`, `Nat.cantorPair_le_cantorPair_iff`,
  `Nat.eq_cantorPair_of_bijective_of_antidiag_lt`,
  `Nat.eq_uncurry_cantorPair_of_bijective_of_antidiag_lt`: antidiagonal-lexicographic order
  isomorphism and well-order rigidity.
* `Nat.cantorLeftSlice`, `Nat.cantorRightSlice`, `Nat.pairwise_disjoint_cantorLeftSlice`,
  `Nat.iUnion_cantorLeftSlice`, `Nat.infinite_cantorLeftSlice`,
  `Nat.cantorLeftSlice_eq_range_cantorPair`, `Nat.pairwise_disjoint_cantorRightSlice`,
  `Nat.iUnion_cantorRightSlice`, `Nat.infinite_cantorRightSlice`,
  `Nat.cantorRightSlice_eq_range_cantorPair`: left and right Cantor coordinate slice partitions.
-/

public section

namespace Nat

open Function

/-! ### Cantor pairing, diagonal root, unpairing, and coordinate slices -/

/-- Cantor's diagonal pairing function `π(x, y) = (x + y + 1).choose 2 + y` on `ℕ × ℕ`,
enumerating antidiagonals `x + y = s` in increasing order of the second coordinate `y`. -/
@[pp_nodot]
def cantorPair (x y : ℕ) : ℕ :=
  (x + y + 1).choose 2 + y

/-- Definitional formula for `Nat.cantorPair` in terms of `(x + y + 1).choose 2`. -/
theorem cantorPair_def (x y : ℕ) : cantorPair x y = (x + y + 1).choose 2 + y := by
  rfl

/-- Closed-form arithmetic expression `cantorPair x y = (x + y) * (x + y + 1) / 2 + y`. -/
theorem cantorPair_eq_mul_div_two (x y : ℕ) :
    cantorPair x y = (x + y) * (x + y + 1) / 2 + y := by
  rw [cantorPair_def, choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- Twice `cantorPair x y` clears the division by `2`:
`2 * cantorPair x y = (x + y) * (x + y + 1) + 2 * y`. -/
theorem two_mul_cantorPair (x y : ℕ) :
    2 * cantorPair x y = (x + y) * (x + y + 1) + 2 * y := by
  have htri : 2 * (x + y + 1).choose 2 = (x + y) * (x + y + 1) := by
    simpa [mul_comm] using choose_succ_right_eq (x + y + 1) 1
  rw [cantorPair_def, mul_add, htri]

/-- Base value `cantorPair 0 0 = 0`. -/
@[simp, grind =]
theorem cantorPair_zero_zero : cantorPair 0 0 = 0 := by
  simp [cantorPair_def]

/-- Evaluation of `cantorPair` on `(x, 0)`: `cantorPair x 0 = (x + 1).choose 2`. -/
@[grind =]
theorem cantorPair_zero_right (x : ℕ) : cantorPair x 0 = (x + 1).choose 2 := by
  simp [cantorPair_def]

/-- Evaluation of `cantorPair` on `(0, y)`: `cantorPair 0 y = (y + 1).choose 2 + y`. -/
@[grind =]
theorem cantorPair_zero_left (y : ℕ) : cantorPair 0 y = (y + 1).choose 2 + y := by
  simp [cantorPair_def]

/-- The Cantor diagonal root `w(z) = ⌊(⌊√(8z + 1)⌋ - 1) / 2⌋`, giving the antidiagonal sum
`x + y` of the pair encoded by `z`. -/
@[pp_nodot]
def cantorDiag (z : ℕ) : ℕ :=
  (Nat.sqrt (8 * z + 1) - 1) / 2

/-- Definitional formula for `Nat.cantorDiag`. -/
theorem cantorDiag_def (z : ℕ) : cantorDiag z = (Nat.sqrt (8 * z + 1) - 1) / 2 := by
  rfl

/-- Base value `cantorDiag 0 = 0`. -/
@[simp, grind =]
theorem cantorDiag_zero : cantorDiag 0 = 0 := by
  simp [cantorDiag_def]

/-- The Cantor unpairing map `π⁻¹(z) = (w(z) - t, t)` where `w = cantorDiag z` and
`t = z - (w + 1).choose 2`. -/
@[pp_nodot]
def cantorUnpair (z : ℕ) : ℕ × ℕ :=
  let w := cantorDiag z
  let t := z - (w + 1).choose 2
  (w - t, t)

/-- Definitional formula for `Nat.cantorUnpair`. -/
theorem cantorUnpair_def (z : ℕ) :
    cantorUnpair z =
      (cantorDiag z - (z - (cantorDiag z + 1).choose 2), z - (cantorDiag z + 1).choose 2) := by
  rfl

/-- Base value `cantorUnpair 0 = (0, 0)`. -/
@[simp, grind =]
theorem cantorUnpair_zero : cantorUnpair 0 = (0, 0) := by
  simp [cantorUnpair_def]

/-- Galois equivalence between triangular numbers and `Nat.cantorDiag`:
`(s + 1).choose 2 ≤ z ↔ s ≤ cantorDiag z`. -/
theorem choose_succ_two_le_iff_le_cantorDiag {s z : ℕ} :
    (s + 1).choose 2 ≤ z ↔ s ≤ cantorDiag z := by
  have htri : 2 * (s + 1).choose 2 = s * (s + 1) := by
    simpa [mul_comm] using choose_succ_right_eq (s + 1) 1
  have hpos : 1 ≤ Nat.sqrt (8 * z + 1) := Nat.le_sqrt.mpr (by omega)
  calc
    (s + 1).choose 2 ≤ z ↔ 4 * (2 * (s + 1).choose 2) ≤ 8 * z := by omega
    _ ↔ (2 * s + 1) * (2 * s + 1) ≤ 8 * z + 1 := by
      rw [htri]
      have hsq : (2 * s + 1) * (2 * s + 1) = 4 * (s * (s + 1)) + 1 := by ring
      omega
    _ ↔ 2 * s + 1 ≤ Nat.sqrt (8 * z + 1) := Nat.le_sqrt.symm
    _ ↔ s ≤ (Nat.sqrt (8 * z + 1) - 1) / 2 := by omega
    _ ↔ s ≤ cantorDiag z := Iff.rfl

/-- Strict counterpart of `choose_succ_two_le_iff_le_cantorDiag`:
`z < (s + 1).choose 2 ↔ cantorDiag z < s`. -/
theorem lt_choose_succ_two_iff_cantorDiag_lt {s z : ℕ} :
    z < (s + 1).choose 2 ↔ cantorDiag z < s := by
  rw [← not_le, choose_succ_two_le_iff_le_cantorDiag, not_le]

/-- Monotonicity of `Nat.cantorDiag`. -/
theorem monotone_cantorDiag : Monotone cantorDiag := by
  intro z₁ z₂ hz
  exact choose_succ_two_le_iff_le_cantorDiag.mp
    ((choose_succ_two_le_iff_le_cantorDiag.mpr le_rfl).trans hz)

/-- Lower triangular bound `(cantorDiag z + 1).choose 2 ≤ z`. -/
theorem choose_cantorDiag_succ_two_le (z : ℕ) : (cantorDiag z + 1).choose 2 ≤ z :=
  choose_succ_two_le_iff_le_cantorDiag.mpr le_rfl

/-- Upper triangular bound `z < (cantorDiag z + 2).choose 2`. -/
theorem lt_choose_cantorDiag_add_two_two (z : ℕ) : z < (cantorDiag z + 2).choose 2 := by
  rw [show cantorDiag z + 2 = (cantorDiag z + 1) + 1 from rfl,
    lt_choose_succ_two_iff_cantorDiag_lt]
  exact lt_succ_self (cantorDiag z)

/-- Unique characterization of `cantorDiag z` by its enclosing consecutive triangular numbers. -/
theorem cantorDiag_eq_iff {z s : ℕ} :
    cantorDiag z = s ↔ (s + 1).choose 2 ≤ z ∧ z < (s + 2).choose 2 := by
  rw [show s + 2 = (s + 1) + 1 from rfl, choose_succ_two_le_iff_le_cantorDiag,
    lt_choose_succ_two_iff_cantorDiag_lt]
  omega

/-- Lower triangular bound `(x + y + 1).choose 2 ≤ cantorPair x y`. -/
theorem choose_add_succ_two_le_cantorPair (x y : ℕ) :
    (x + y + 1).choose 2 ≤ cantorPair x y :=
  Nat.le_add_right _ _

/-- Strict upper triangular bound `cantorPair x y < (x + y + 2).choose 2`. -/
theorem cantorPair_lt_choose_add_two_two (x y : ℕ) :
    cantorPair x y < (x + y + 2).choose 2 := by
  simp only [cantorPair_def, choose_succ_succ' (x + y + 1) 1, choose_one_right, Nat.reduceAdd]
  omega

/-- `cantorDiag` recovers the antidiagonal sum `x + y` of `cantorPair x y`. -/
@[simp, grind =]
theorem cantorDiag_cantorPair (x y : ℕ) : cantorDiag (cantorPair x y) = x + y :=
  cantorDiag_eq_iff.mpr
    ⟨choose_add_succ_two_le_cantorPair x y, cantorPair_lt_choose_add_two_two x y⟩

/-- Left-inverse law: `cantorUnpair (cantorPair x y) = (x, y)`. -/
@[simp, grind =]
theorem cantorUnpair_cantorPair (x y : ℕ) : cantorUnpair (cantorPair x y) = (x, y) := by
  rw [cantorUnpair_def, cantorDiag_cantorPair, cantorPair_def]
  ext <;> dsimp <;> omega

/-- The coordinates of `cantorUnpair z` sum to `cantorDiag z`. -/
@[simp, grind =]
theorem cantorUnpair_fst_add_snd (z : ℕ) :
    (cantorUnpair z).1 + (cantorUnpair z).2 = cantorDiag z := by
  have hle := choose_cantorDiag_succ_two_le z
  have hlt := lt_choose_cantorDiag_add_two_two z
  simp only [choose_succ_succ' (cantorDiag z + 1) 1, choose_one_right, Nat.reduceAdd] at hlt
  rw [cantorUnpair_def]
  dsimp
  omega

/-- Right-inverse law: `cantorPair (cantorUnpair z).1 (cantorUnpair z).2 = z`. -/
@[simp, grind =]
theorem cantorPair_cantorUnpair (z : ℕ) :
    cantorPair (cantorUnpair z).1 (cantorUnpair z).2 = z := by
  have hle := choose_cantorDiag_succ_two_le z
  rw [cantorPair_def, cantorUnpair_fst_add_snd, cantorUnpair_def]
  dsimp
  omega

/-- Equivalently, `Function.uncurry cantorPair (cantorUnpair z) = z`. -/
@[simp]
theorem uncurry_cantorPair_cantorUnpair (z : ℕ) :
    uncurry cantorPair (cantorUnpair z) = z :=
  cantorPair_cantorUnpair z

/-- Explicit bijection `ℕ × ℕ ≃ ℕ` given by `Function.uncurry cantorPair` and `cantorUnpair`. -/
def cantorEquiv : ℕ × ℕ ≃ ℕ where
  toFun := uncurry cantorPair
  invFun := cantorUnpair
  left_inv := fun ⟨x, y⟩ ↦ cantorUnpair_cantorPair x y
  right_inv := cantorPair_cantorUnpair

/-- Definitional characterization of `Nat.cantorEquiv`. -/
theorem cantorEquiv_def :
    cantorEquiv =
      ⟨uncurry cantorPair, cantorUnpair, fun ⟨x, y⟩ ↦ cantorUnpair_cantorPair x y,
        cantorPair_cantorUnpair⟩ := by
  rfl

/-- Forward evaluation of `Nat.cantorEquiv`: `cantorEquiv p = cantorPair p.1 p.2`. -/
@[simp, grind =]
theorem cantorEquiv_apply (p : ℕ × ℕ) : cantorEquiv p = cantorPair p.1 p.2 := by
  rfl

/-- Inverse evaluation of `Nat.cantorEquiv`: `cantorEquiv.symm z = cantorUnpair z`. -/
@[simp, grind =]
theorem cantorEquiv_symm_apply (z : ℕ) : cantorEquiv.symm z = cantorUnpair z := by
  rfl

/-- `Function.uncurry cantorPair : ℕ × ℕ → ℕ` is bijective. -/
theorem bijective_uncurry_cantorPair : Bijective (uncurry cantorPair) :=
  cantorEquiv.bijective

/-- `cantorUnpair : ℕ → ℕ × ℕ` is bijective. -/
theorem bijective_cantorUnpair : Bijective cantorUnpair :=
  cantorEquiv.symm.bijective

/-- `cantorUnpair : ℕ → ℕ × ℕ` is surjective. -/
theorem surjective_cantorUnpair : Surjective cantorUnpair :=
  cantorEquiv.symm.surjective

/-- Injectivity equivalence for `Nat.cantorPair`:
`cantorPair x₁ y₁ = cantorPair x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂`. -/
@[simp, grind =]
theorem cantorPair_eq_cantorPair {x₁ y₁ x₂ y₂ : ℕ} :
    cantorPair x₁ y₁ = cantorPair x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  (cantorEquiv.injective.eq_iff (a := (x₁, y₁)) (b := (x₂, y₂))).trans Prod.ext_iff

/-- `cantorPair x y = 0` holds if and only if `x = 0` and `y = 0`. -/
@[simp, grind =]
theorem cantorPair_eq_zero_iff {x y : ℕ} : cantorPair x y = 0 ↔ x = 0 ∧ y = 0 := by
  conv_lhs => rw [← cantorPair_zero_zero, cantorPair_eq_cantorPair]

/-- `x + y ≤ cantorPair x y` for all `x, y : ℕ`. -/
theorem add_le_cantorPair (x y : ℕ) : x + y ≤ cantorPair x y := by
  rcases eq_or_ne (x + y) 0 with h0 | hne
  · omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [cantorPair_def, hk, choose_succ_succ' _ 1, choose_one_right]
    omega

/-- The first coordinate `x` is at most `cantorPair x y`. -/
theorem left_le_cantorPair (x y : ℕ) : x ≤ cantorPair x y :=
  (Nat.le_add_right x y).trans (add_le_cantorPair x y)

/-- The second coordinate `y` is at most `cantorPair x y`. -/
theorem right_le_cantorPair (x y : ℕ) : y ≤ cantorPair x y :=
  Nat.le_add_left y _

/-- The coordinate sum `(cantorUnpair z).1 + (cantorUnpair z).2` is at most `z`. -/
theorem cantorUnpair_add_le (z : ℕ) : (cantorUnpair z).1 + (cantorUnpair z).2 ≤ z :=
  (add_le_cantorPair _ _).trans_eq (cantorPair_cantorUnpair z)

/-- The first coordinate of `cantorUnpair z` is at most `z`. -/
theorem cantorUnpair_left_le (z : ℕ) : (cantorUnpair z).1 ≤ z :=
  (left_le_cantorPair _ _).trans_eq (cantorPair_cantorUnpair z)

/-- The second coordinate of `cantorUnpair z` is at most `z`. -/
theorem cantorUnpair_right_le (z : ℕ) : (cantorUnpair z).2 ≤ z :=
  (right_le_cantorPair _ _).trans_eq (cantorPair_cantorUnpair z)

/-- Explicit bijection from the `s`-th antidiagonal `{p ∈ ℕ × ℕ | p.1 + p.2 = s}` onto the
consecutive-triangular interval `Finset.Ico ((s + 1).choose 2) ((s + 2).choose 2)`. -/
def cantorAntidiagEquiv (s : ℕ) :
    {p : ℕ × ℕ // p ∈ Finset.antidiagonal s} ≃
      {z : ℕ // z ∈ Finset.Ico ((s + 1).choose 2) ((s + 2).choose 2)} where
  toFun p :=
    ⟨cantorPair p.val.1 p.val.2, by
      rcases p with ⟨⟨x, y⟩, hp⟩
      dsimp
      have hs : x + y = s := Finset.mem_antidiagonal.mp hp
      rw [Finset.mem_Ico, ← hs]
      exact ⟨choose_add_succ_two_le_cantorPair x y, cantorPair_lt_choose_add_two_two x y⟩⟩
  invFun z :=
    ⟨cantorUnpair z.val, by
      rw [Finset.mem_antidiagonal, cantorUnpair_fst_add_snd]
      exact cantorDiag_eq_iff.mpr (Finset.mem_Ico.mp z.property)⟩
  left_inv p := Subtype.ext (cantorUnpair_cantorPair p.val.1 p.val.2)
  right_inv z := Subtype.ext (cantorPair_cantorUnpair z.val)

/-- Underlying natural-number evaluation of `Nat.cantorAntidiagEquiv`:
`(cantorAntidiagEquiv s p : ℕ) = cantorPair p.1.1 p.1.2`. -/
@[simp]
theorem coe_cantorAntidiagEquiv_apply (s : ℕ)
    (p : {p : ℕ × ℕ // p ∈ Finset.antidiagonal s}) :
    (cantorAntidiagEquiv s p : ℕ) = cantorPair p.val.1 p.val.2 := by
  rfl

/-- Underlying pair evaluation of `(Nat.cantorAntidiagEquiv s).symm`:
`((cantorAntidiagEquiv s).symm z : ℕ × ℕ) = cantorUnpair z.1`. -/
@[simp]
theorem coe_cantorAntidiagEquiv_symm_apply (s : ℕ)
    (z : {z : ℕ // z ∈ Finset.Ico ((s + 1).choose 2) ((s + 2).choose 2)}) :
    ((cantorAntidiagEquiv s).symm z : ℕ × ℕ) = cantorUnpair z.val := by
  rfl

/-- `cantorPair` maps the `s`-th antidiagonal `Finset.antidiagonal s` onto the integer interval
`Finset.Ico ((s + 1).choose 2) ((s + 2).choose 2)`. -/
theorem image_uncurry_cantorPair_antidiagonal (s : ℕ) :
    Finset.image (uncurry cantorPair) (Finset.antidiagonal s) =
      Finset.Ico ((s + 1).choose 2) ((s + 2).choose 2) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_antidiagonal, Finset.mem_Ico, Prod.exists, uncurry]
  constructor
  · rintro ⟨x, y, rfl, rfl⟩
    exact ⟨choose_add_succ_two_le_cantorPair x y, cantorPair_lt_choose_add_two_two x y⟩
  · intro hz
    refine ⟨(cantorUnpair z).1, (cantorUnpair z).2, ?_, cantorPair_cantorUnpair z⟩
    rw [cantorUnpair_fst_add_snd]
    exact cantorDiag_eq_iff.mpr hz

/-- The half-open interval between consecutive triangular numbers `(s + 1).choose 2` and
`(s + 2).choose 2` has cardinality `s + 1`. -/
theorem card_Ico_choose_succ_two (s : ℕ) :
    (Finset.Ico ((s + 1).choose 2) ((s + 2).choose 2)).card = s + 1 := by
  simp only [Nat.card_Ico, choose_succ_succ' (s + 1) 1, choose_one_right, Nat.reduceAdd]
  omega

/-! ### Antidiagonal-lexicographic order isomorphism and rigidity -/

/-- `cantorPair` is an order isomorphism from `ℕ × ℕ` with the antidiagonal-lexicographic strict
order `(x₁, y₁) ≺ (x₂, y₂) ↔ x₁ + y₁ < x₂ + y₂ ∨ (x₁ + y₁ = x₂ + y₂ ∧ y₁ < y₂)` onto `(ℕ, <)`. -/
theorem cantorPair_lt_cantorPair_iff {x₁ y₁ x₂ y₂ : ℕ} :
    cantorPair x₁ y₁ < cantorPair x₂ y₂ ↔
      x₁ + y₁ < x₂ + y₂ ∨ (x₁ + y₁ = x₂ + y₂ ∧ y₁ < y₂) := by
  have forward {a₁ b₁ a₂ b₂ : ℕ}
      (h : a₁ + b₁ < a₂ + b₂ ∨ (a₁ + b₁ = a₂ + b₂ ∧ b₁ < b₂)) :
      cantorPair a₁ b₁ < cantorPair a₂ b₂ := by
    rcases h with hsum | ⟨hsum, hb⟩
    · calc
        cantorPair a₁ b₁ < (a₁ + b₁ + 2).choose 2 := cantorPair_lt_choose_add_two_two a₁ b₁
        _ ≤ (a₂ + b₂ + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
        _ ≤ cantorPair a₂ b₂ := choose_add_succ_two_le_cantorPair a₂ b₂
    · rw [cantorPair_def, cantorPair_def, hsum]
      omega
  refine ⟨fun hlt ↦ ?_, forward⟩
  rcases lt_trichotomy (x₁ + y₁) (x₂ + y₂) with hsum | hsum | hsum
  · exact Or.inl hsum
  · refine Or.inr ⟨hsum, ?_⟩
    rw [cantorPair_def, cantorPair_def, hsum] at hlt
    omega
  · exact absurd (forward (Or.inl hsum)) (lt_asymm hlt)

/-- Non-strict antidiagonal-lexicographic order characterization for `cantorPair`:
`cantorPair x₁ y₁ ≤ cantorPair x₂ y₂ ↔ x₁ + y₁ < x₂ + y₂ ∨ (x₁ + y₁ = x₂ + y₂ ∧ y₁ ≤ y₂)`. -/
theorem cantorPair_le_cantorPair_iff {x₁ y₁ x₂ y₂ : ℕ} :
    cantorPair x₁ y₁ ≤ cantorPair x₂ y₂ ↔
      x₁ + y₁ < x₂ + y₂ ∨ (x₁ + y₁ = x₂ + y₂ ∧ y₁ ≤ y₂) := by
  rw [Nat.le_iff_lt_or_eq, cantorPair_lt_cantorPair_iff, cantorPair_eq_cantorPair]
  constructor
  · rintro ((hsum | ⟨hsum, hy⟩) | ⟨rfl, rfl⟩)
    · exact Or.inl hsum
    · exact Or.inr ⟨hsum, hy.le⟩
    · exact Or.inr ⟨rfl, le_rfl⟩
  · rintro (hsum | ⟨hsum, hy⟩)
    · exact Or.inl (Or.inl hsum)
    · rcases lt_or_eq_of_le hy with hylt | rfl
      · exact Or.inl (Or.inr ⟨hsum, hylt⟩)
      · exact Or.inr ⟨by omega, rfl⟩

/-- `cantorPair` is strictly monotone in the first coordinate. -/
theorem cantorPair_lt_cantorPair_left {x₁ x₂ : ℕ} (y : ℕ) (h : x₁ < x₂) :
    cantorPair x₁ y < cantorPair x₂ y :=
  cantorPair_lt_cantorPair_iff.mpr (Or.inl (by omega))

/-- `cantorPair` is strictly monotone in the second coordinate. -/
theorem cantorPair_lt_cantorPair_right (x : ℕ) {y₁ y₂ : ℕ} (h : y₁ < y₂) :
    cantorPair x y₁ < cantorPair x y₂ :=
  cantorPair_lt_cantorPair_iff.mpr (Or.inl (by omega))

/-- **Order-theoretic rigidity of Cantor pairing** (uncurried form): any bijection
`g : ℕ × ℕ → ℕ` strictly monotone with respect to the antidiagonal-lexicographic order equals
`Function.uncurry cantorPair`. -/
theorem eq_uncurry_cantorPair_of_bijective_of_antidiag_lt {g : ℕ × ℕ → ℕ}
    (hbij : Bijective g)
    (hmono : ∀ x₁ y₁ x₂ y₂,
      (x₁ + y₁ < x₂ + y₂ ∨ (x₁ + y₁ = x₂ + y₂ ∧ y₁ < y₂)) → g (x₁, y₁) < g (x₂, y₂)) :
    g = uncurry cantorPair := by
  have hcomp_bij : Bijective (g ∘ cantorUnpair) := hbij.comp bijective_cantorUnpair
  have hcomp_mono : StrictMono (g ∘ cantorUnpair) := by
    intro z₁ z₂ hz
    rw [← cantorPair_cantorUnpair z₁, ← cantorPair_cantorUnpair z₂,
      cantorPair_lt_cantorPair_iff] at hz
    exact hmono (cantorUnpair z₁).1 (cantorUnpair z₁).2
      (cantorUnpair z₂).1 (cantorUnpair z₂).2 hz
  have hid : g ∘ cantorUnpair = id :=
    (hcomp_mono.range_inj_of_wellFoundedLT strictMono_id).mp
      (hcomp_bij.surjective.range_eq.trans Set.range_id.symm)
  funext ⟨x, y⟩
  simpa only [Function.comp_apply, cantorUnpair_cantorPair, uncurry, id_eq] using
    congrFun hid (cantorPair x y)

/-- **Order-theoretic rigidity of Cantor pairing** (curried form): any `f : ℕ → ℕ → ℕ` such that
`Function.uncurry f` is bijective and strictly monotone for the antidiagonal-lexicographic order
satisfies `f = cantorPair`. -/
theorem eq_cantorPair_of_bijective_of_antidiag_lt {f : ℕ → ℕ → ℕ}
    (hbij : Bijective (uncurry f))
    (hmono : ∀ x₁ y₁ x₂ y₂,
      (x₁ + y₁ < x₂ + y₂ ∨ (x₁ + y₁ = x₂ + y₂ ∧ y₁ < y₂)) → f x₁ y₁ < f x₂ y₂) :
    f = cantorPair := by
  have hg := eq_uncurry_cantorPair_of_bijective_of_antidiag_lt hbij hmono
  funext x y
  exact congrFun hg (x, y)

/-! ### Left and right Cantor coordinate slices -/

/-- The `e`-th left Cantor slice `{z : ℕ | (cantorUnpair z).1 = e}`, consisting of all codes
`cantorPair e y` with first coordinate `e`. -/
def cantorLeftSlice (e : ℕ) : Set ℕ :=
  {z | (cantorUnpair z).1 = e}

/-- Definitional formula for `Nat.cantorLeftSlice`. -/
theorem cantorLeftSlice_def (e : ℕ) : cantorLeftSlice e = {z | (cantorUnpair z).1 = e} := by
  rfl

/-- Membership in `e.cantorLeftSlice` means having first `cantorUnpair` coordinate `e`. -/
@[simp, grind =]
theorem mem_cantorLeftSlice {e z : ℕ} : z ∈ cantorLeftSlice e ↔ (cantorUnpair z).1 = e :=
  Iff.rfl

/-- Membership in `cantorLeftSlice e` is decidable. -/
instance instDecidablePredMemCantorLeftSlice (e : ℕ) : DecidablePred (· ∈ cantorLeftSlice e) :=
  fun z ↦ inferInstanceAs (Decidable ((cantorUnpair z).1 = e))

/-- `cantorPair e y` belongs to `cantorLeftSlice e`. -/
theorem cantorPair_mem_cantorLeftSlice (e y : ℕ) : cantorPair e y ∈ cantorLeftSlice e := by
  simp [mem_cantorLeftSlice]

/-- The `e`-th left Cantor slice is the range of `y ↦ cantorPair e y`. -/
theorem cantorLeftSlice_eq_range_cantorPair (e : ℕ) :
    cantorLeftSlice e = Set.range (cantorPair e ·) := by
  ext z
  refine ⟨fun h ↦ ⟨(cantorUnpair z).2, ?_⟩,
    fun ⟨y, hy⟩ ↦ hy ▸ cantorPair_mem_cantorLeftSlice e y⟩
  dsimp
  rw [← mem_cantorLeftSlice.mp h, cantorPair_cantorUnpair]

/-- Distinct left Cantor slices are disjoint. -/
theorem disjoint_cantorLeftSlice {d e : ℕ} (h : d ≠ e) :
    Disjoint (cantorLeftSlice d) (cantorLeftSlice e) :=
  Set.disjoint_left.mpr fun _ hd he ↦ h (hd.symm.trans he)

/-- The family of left Cantor slices is pairwise disjoint. -/
theorem pairwise_disjoint_cantorLeftSlice : Pairwise (Disjoint on cantorLeftSlice) :=
  fun _ _ ↦ disjoint_cantorLeftSlice

/-- The left Cantor slices partition `ℕ`. -/
@[simp]
theorem iUnion_cantorLeftSlice : ⋃ e : ℕ, cantorLeftSlice e = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun z : ℕ ↦ Set.mem_iUnion.mpr ⟨(cantorUnpair z).1, rfl⟩

/-- Every left Cantor slice is infinite. -/
theorem infinite_cantorLeftSlice (e : ℕ) : (cantorLeftSlice e).Infinite :=
  cantorLeftSlice_eq_range_cantorPair e ▸ Set.infinite_range_of_injective
    (StrictMono.injective fun _ _ ↦ cantorPair_lt_cantorPair_right e)

/-- The `e`-th right Cantor slice `{z : ℕ | (cantorUnpair z).2 = e}`, consisting of all codes
`cantorPair x e` with second coordinate `e`. -/
def cantorRightSlice (e : ℕ) : Set ℕ :=
  {z | (cantorUnpair z).2 = e}

/-- Definitional formula for `Nat.cantorRightSlice`. -/
theorem cantorRightSlice_def (e : ℕ) : cantorRightSlice e = {z | (cantorUnpair z).2 = e} := by
  rfl

/-- Membership in `e.cantorRightSlice` means having second `cantorUnpair` coordinate `e`. -/
@[simp, grind =]
theorem mem_cantorRightSlice {e z : ℕ} : z ∈ cantorRightSlice e ↔ (cantorUnpair z).2 = e :=
  Iff.rfl

/-- Membership in `cantorRightSlice e` is decidable. -/
instance instDecidablePredMemCantorRightSlice (e : ℕ) : DecidablePred (· ∈ cantorRightSlice e) :=
  fun z ↦ inferInstanceAs (Decidable ((cantorUnpair z).2 = e))

/-- `cantorPair x e` belongs to `cantorRightSlice e`. -/
theorem cantorPair_mem_cantorRightSlice (x e : ℕ) : cantorPair x e ∈ cantorRightSlice e := by
  simp [mem_cantorRightSlice]

/-- The `e`-th right Cantor slice is the range of `x ↦ cantorPair x e`. -/
theorem cantorRightSlice_eq_range_cantorPair (e : ℕ) :
    cantorRightSlice e = Set.range (cantorPair · e) := by
  ext z
  refine ⟨fun h ↦ ⟨(cantorUnpair z).1, ?_⟩,
    fun ⟨x, hx⟩ ↦ hx ▸ cantorPair_mem_cantorRightSlice x e⟩
  dsimp
  rw [← mem_cantorRightSlice.mp h, cantorPair_cantorUnpair]

/-- Distinct right Cantor slices are disjoint. -/
theorem disjoint_cantorRightSlice {d e : ℕ} (h : d ≠ e) :
    Disjoint (cantorRightSlice d) (cantorRightSlice e) :=
  Set.disjoint_left.mpr fun _ hd he ↦ h (hd.symm.trans he)

/-- The family of right Cantor slices is pairwise disjoint. -/
theorem pairwise_disjoint_cantorRightSlice : Pairwise (Disjoint on cantorRightSlice) :=
  fun _ _ ↦ disjoint_cantorRightSlice

/-- The right Cantor slices partition `ℕ`. -/
@[simp]
theorem iUnion_cantorRightSlice : ⋃ e : ℕ, cantorRightSlice e = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun z : ℕ ↦ Set.mem_iUnion.mpr ⟨(cantorUnpair z).2, rfl⟩

/-- Every right Cantor slice is infinite. -/
theorem infinite_cantorRightSlice (e : ℕ) : (cantorRightSlice e).Infinite :=
  cantorRightSlice_eq_range_cantorPair e ▸ Set.infinite_range_of_injective
    (StrictMono.injective fun _ _ ↦ cantorPair_lt_cantorPair_left e)

end Nat
