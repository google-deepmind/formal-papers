module

public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Regularity Polynomial, Dual Roots, and Descent on Classical Triples

This module develops the algebraic and descent theory of regular Diophantine triples and quadruples
around the shift-$n$ symmetric regularity polynomial
$$\Psi_n(x, y, z, w) = n^2\bigl(x^2 + y^2 + z^2 + w^2 - 2(xy + xz + xw + yz + yw + zw)\bigr)
  - 4nxyzw - 4n^3.$$

We prove full $S_4$ permutation invariance of $\Psi_n$, define Euler-regular $D(n)$-triples and
regular $D(n)$-quadruples ($n \ne 0$) with single-presentation criteria and benchmark witnesses
($\{1, 3, 8, 120\}$ for $D(1)$ and the irregular $D(-7)$-quadruple $\{1, 8, 11, 16\}$), establish
the universal dual-root identities $a D_\varepsilon + n^2 = (at + \varepsilon rs)^2$ and
$(nw - D_+)(nw - D_-) = \Psi_n(a, b, c, w)$, and deduce for classical $D(1)$-triples
$0 < a < b < c$ the gap bound $c \ge a + b + 2r$, the downward regular quadruple $\{a, b, c, d_-\}$
with $c = d_+(a, b, d_-)$, tree generation of all classical $D(1)$-triples from Euler-regular
triples, and infinite strictly increasing chains of regular $D(1)$-quadruples.

## Main declarations

- `PaperLib.Int.diophantineRegPoly`, `PaperLib.Int.diophantineRegPoly_def`,
  `PaperLib.Int.diophantineRegPoly_zero`, `PaperLib.Int.diophantineRegPoly_one`,
  `PaperLib.Int.diophantineRegPoly_perm`, `PaperLib.Int.diophantineRegPoly_swap_xy`,
  `PaperLib.Int.diophantineRegPoly_swap_xz`, `PaperLib.Int.diophantineRegPoly_swap_xw`,
  `PaperLib.Int.diophantineRegPoly_swap_yz`, `PaperLib.Int.diophantineRegPoly_swap_yw`,
  `PaperLib.Int.diophantineRegPoly_swap_zw`: shift-$n$ regularity polynomial $\Psi_n$ and $S_4$
  symmetry.
- `PaperLib.Int.diophantineDualRoot`, `PaperLib.Int.diophantineDualRoot_def`,
  `PaperLib.Int.diophantineDualRoot_one`, `PaperLib.Int.diophantineDualRoot_neg_one`,
  `PaperLib.Int.mul_diophantineDualRoot_add_sq_left`,
  `PaperLib.Int.mul_diophantineDualRoot_add_sq_mid`,
  `PaperLib.Int.mul_diophantineDualRoot_add_sq_right`,
  `PaperLib.Int.mul_diophantineDualRoot_one_add_sq`,
  `PaperLib.Int.mul_diophantineDualRoot_neg_one_add_sq`,
  `PaperLib.Int.diophantineDualRoot_add_neg_one`,
  `PaperLib.Int.diophantineDualRoot_mul_neg_one`,
  `PaperLib.Int.diophantineDualRoot_mul_neg_one_factored`,
  `PaperLib.Int.mul_sub_diophantineDualRoot_eq_diophantineRegPoly`: dual roots $D_\pm$ and
  $\Psi_n$.
- `PaperLib.Nat.diophantineDPlus`, `PaperLib.Nat.diophantineDPlus_def`,
  `PaperLib.Nat.diophantineDPlus_eq_of_sq`, `PaperLib.Nat.diophantineDPlus_perm`,
  `PaperLib.Nat.diophantineDPlus_swap_ab`, `PaperLib.Nat.diophantineDPlus_swap_ac`,
  `PaperLib.Nat.diophantineDPlus_swap_bc`, `PaperLib.Nat.max_lt_diophantineDPlus`,
  `PaperLib.Int.diophantineDMinus`, `PaperLib.Int.diophantineDMinus_def`,
  `PaperLib.Int.diophantineDMinus_eq_of_sq`,
  `PaperLib.Int.diophantineDMinus_eq_diophantineDualRoot`,
  `PaperLib.Int.diophantineDMinus_perm`, `PaperLib.Int.diophantineDMinus_swap_ab`,
  `PaperLib.Int.diophantineDMinus_swap_ac`, `PaperLib.Int.diophantineDMinus_swap_bc`: classical
  root operators $d_+$ and $d_-$ and $S_3$ symmetry.
- `PaperLib.Finset.IsEulerRegularTriple`, `PaperLib.Finset.isEulerRegularTriple_def`,
  `PaperLib.Finset.isEulerRegularTriple_iff`,
  `PaperLib.Finset.IsEulerRegularTriple.isDiophantineTuple`,
  `PaperLib.Finset.isEulerRegularTriple_iff_exists`,
  `PaperLib.Finset.isEulerRegularTriple_triple_iff_of_lt`,
  `PaperLib.Finset.isEulerRegularTriple_euler_triple`: Euler-regular $D(n)$-triples.
- `PaperLib.Finset.IsRegularDiophantineQuadruple`,
  `PaperLib.Finset.isRegularDiophantineQuadruple_def`,
  `PaperLib.Finset.isRegularDiophantineQuadruple_iff`,
  `PaperLib.Finset.IsRegularDiophantineQuadruple.ne_zero`,
  `PaperLib.Finset.IsRegularDiophantineQuadruple.isDiophantineTuple`,
  `PaperLib.Finset.IsRegularDiophantineQuadruple.diophantineRegPoly_eq_zero`,
  `PaperLib.Finset.isRegularDiophantineQuadruple_quadruple_iff`,
  `PaperLib.Finset.isRegularDiophantineQuadruple_iff_exists`,
  `PaperLib.Finset.isRegularDiophantineQuadruple_arkin_hoggatt_bergum`,
  `PaperLib.Finset.isRegularDiophantineQuadruple_fermat`,
  `PaperLib.Finset.isDiophantineTuple_neg_seven_irregular`,
  `PaperLib.Finset.not_isRegularDiophantineQuadruple_neg_seven_irregular`: regular
  $D(n)$-quadruples.
- `PaperLib.Finset.diophantineDualRoot_neg_one_nonneg`,
  `PaperLib.Finset.euler_le_of_sq_one`,
  `PaperLib.Finset.diophantineDualRoot_neg_one_eq_zero_iff`,
  `PaperLib.Finset.euler_le_of_isDiophantineTuple_one_three`,
  `PaperLib.Finset.isLeast_isDiophantineTuple_one_three`,
  `PaperLib.Finset.diophantineDualRoot_neg_one_pos_of_lt`,
  `PaperLib.Finset.diophantineDualRoot_neg_one_lt_of_lt`,
  `PaperLib.Finset.downward_isRegularDiophantineQuadruple_of_lt`,
  `PaperLib.Finset.eq_diophantineDPlus_of_downward_lt`,
  `PaperLib.Finset.exists_downward_regularQuadruple_of_lt`,
  `PaperLib.Finset.IsClassicalTripleTreeGenerated`,
  `PaperLib.Finset.IsClassicalTripleTreeGenerated.isDiophantineTuple`,
  `PaperLib.Finset.IsDiophantineTuple.isClassicalTripleTreeGenerated`,
  `PaperLib.Finset.isClassicalTripleTreeGenerated_iff`,
  `PaperLib.Nat.diophantineQuadrupleChain`, `PaperLib.Nat.diophantineQuadrupleChain_zero`,
  `PaperLib.Nat.diophantineQuadrupleChain_succ`,
  `PaperLib.Finset.isDiophantineTuple_diophantineQuadrupleChain`,
  `PaperLib.Finset.strictMono_diophantineQuadrupleChain`,
  `PaperLib.Finset.isRegularDiophantineQuadruple_diophantineQuadrupleChain`: descent and tree
  generation.

## References

* Marija Bliznac Trebješanin, *On Diophantine triples containing a triangular number*,
  arXiv:2510.26617 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Int

/-! ### Shift-$n$ symmetric regularity polynomial and $S_4$ invariance -/

/-- The shift-$n$ symmetric Diophantine regularity polynomial $\Psi_n(x, y, z, w)$ over
$\mathbb{Z}$. -/
@[expose]
def diophantineRegPoly (n x y z w : ℤ) : ℤ :=
  n ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 -
    2 * (x * y + x * z + x * w + y * z + y * w + z * w)) - 4 * n * x * y * z * w - 4 * n ^ 3

/-- Defining formula for `PaperLib.Int.diophantineRegPoly`. -/
theorem diophantineRegPoly_def (n x y z w : ℤ) :
    diophantineRegPoly n x y z w = n ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 -
      2 * (x * y + x * z + x * w + y * z + y * w + z * w)) -
      4 * n * x * y * z * w - 4 * n ^ 3 := rfl

/-- At shift $n = 0$, the regularity polynomial vanishes identically. -/
@[simp, grind =]
theorem diophantineRegPoly_zero (x y z w : ℤ) : diophantineRegPoly 0 x y z w = 0 := by
  simp [diophantineRegPoly]

/-- Specialization of `PaperLib.Int.diophantineRegPoly` to the classical shift $n = 1$. -/
theorem diophantineRegPoly_one (x y z w : ℤ) :
    diophantineRegPoly 1 x y z w = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 -
      2 * (x * y + x * z + x * w + y * z + y * w + z * w) - 4 * x * y * z * w - 4 := by
  rw [diophantineRegPoly_def]; ring

/-- Full $S_4$ permutation invariance of `PaperLib.Int.diophantineRegPoly`. -/
theorem diophantineRegPoly_perm (n : ℤ) (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → ℤ) :
    diophantineRegPoly n (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) =
      diophantineRegPoly n (v 0) (v 1) (v 2) (v 3) := by
  have hEq (u : Fin 4 → ℤ) : diophantineRegPoly n (u 0) (u 1) (u 2) (u 3) =
      n ^ 2 * (2 * ∑ i : Fin 4, u i ^ 2 - (∑ i : Fin 4, u i) ^ 2) -
        4 * n * (∏ i : Fin 4, u i) - 4 * n ^ 3 := by
    simp only [Fin.sum_univ_four, Fin.prod_univ_four, diophantineRegPoly]; ring
  refine (hEq (v ∘ σ)).trans ((?_ : _ = _).trans (hEq v).symm)
  simp only [Function.comp_apply, Equiv.sum_comp σ (fun i ↦ v i ^ 2), Equiv.sum_comp σ v,
    Equiv.prod_comp σ v]

/-- Invariance of `PaperLib.Int.diophantineRegPoly` under swapping the first and second
variables. -/
theorem diophantineRegPoly_swap_xy (n x y z w : ℤ) :
    diophantineRegPoly n y x z w = diophantineRegPoly n x y z w := by
  simp only [diophantineRegPoly]; ring

/-- Invariance of `PaperLib.Int.diophantineRegPoly` under swapping the first and third
variables. -/
theorem diophantineRegPoly_swap_xz (n x y z w : ℤ) :
    diophantineRegPoly n z y x w = diophantineRegPoly n x y z w := by
  simp only [diophantineRegPoly]; ring

/-- Invariance of `PaperLib.Int.diophantineRegPoly` under swapping the first and fourth
variables. -/
theorem diophantineRegPoly_swap_xw (n x y z w : ℤ) :
    diophantineRegPoly n w y z x = diophantineRegPoly n x y z w := by
  simp only [diophantineRegPoly]; ring

/-- Invariance of `PaperLib.Int.diophantineRegPoly` under swapping the second and third
variables. -/
theorem diophantineRegPoly_swap_yz (n x y z w : ℤ) :
    diophantineRegPoly n x z y w = diophantineRegPoly n x y z w := by
  simp only [diophantineRegPoly]; ring

/-- Invariance of `PaperLib.Int.diophantineRegPoly` under swapping the second and fourth
variables. -/
theorem diophantineRegPoly_swap_yw (n x y z w : ℤ) :
    diophantineRegPoly n x w z y = diophantineRegPoly n x y z w := by
  simp only [diophantineRegPoly]; ring

/-- Invariance of `PaperLib.Int.diophantineRegPoly` under swapping the third and fourth
variables. -/
theorem diophantineRegPoly_swap_zw (n x y z w : ℤ) :
    diophantineRegPoly n x y w z = diophantineRegPoly n x y z w := by
  simp only [diophantineRegPoly]; ring

/-! ### Universal dual-root identities for shifted triples -/

/-- The signed dual-root expression $D_\varepsilon = n(a + b + c) + 2abc + 2\varepsilon rst$. -/
@[expose]
def diophantineDualRoot (n a b c r s t ε : ℤ) : ℤ :=
  n * (a + b + c) + 2 * a * b * c + 2 * ε * r * s * t

/-- Defining formula for `PaperLib.Int.diophantineDualRoot`. -/
theorem diophantineDualRoot_def (n a b c r s t ε : ℤ) :
    diophantineDualRoot n a b c r s t ε = n * (a + b + c) + 2 * a * b * c + 2 * ε * r * s * t := rfl

/-- Positive-branch specialization $D_+ = n(a + b + c) + 2abc + 2rst$ at $\varepsilon = 1$. -/
theorem diophantineDualRoot_one (n a b c r s t : ℤ) :
    diophantineDualRoot n a b c r s t 1 = n * (a + b + c) + 2 * a * b * c + 2 * r * s * t := by
  rw [diophantineDualRoot_def]; ring

/-- Negative-branch specialization $D_- = n(a + b + c) + 2abc - 2rst$ at $\varepsilon = -1$. -/
theorem diophantineDualRoot_neg_one (n a b c r s t : ℤ) :
    diophantineDualRoot n a b c r s t (-1) = n * (a + b + c) + 2 * a * b * c - 2 * r * s * t := by
  rw [diophantineDualRoot_def]; ring

/-- First universal square completion $a D_\varepsilon + n^2 = (at + \varepsilon rs)^2$ when
$\varepsilon^2 = 1$, $ab + n = r^2$, $ac + n = s^2$, and $bc + n = t^2$. -/
theorem mul_diophantineDualRoot_add_sq_left {n a b c r s t ε : ℤ}
    (hr : a * b + n = r ^ 2) (hs : a * c + n = s ^ 2) (ht : b * c + n = t ^ 2) (hε : ε ^ 2 = 1) :
    a * diophantineDualRoot n a b c r s t ε + n ^ 2 = (a * t + ε * r * s) ^ 2 := by
  rw [show (a * t + ε * r * s) ^ 2 = a ^ 2 * t ^ 2 + 2 * ε * a * r * s * t + ε ^ 2 * r ^ 2 * s ^ 2
    by ring, hε, ← ht, ← hr, ← hs, diophantineDualRoot_def]; ring

/-- Second universal square completion $b D_\varepsilon + n^2 = (bs + \varepsilon rt)^2$. -/
theorem mul_diophantineDualRoot_add_sq_mid {n a b c r s t ε : ℤ}
    (hr : a * b + n = r ^ 2) (hs : a * c + n = s ^ 2) (ht : b * c + n = t ^ 2) (hε : ε ^ 2 = 1) :
    b * diophantineDualRoot n a b c r s t ε + n ^ 2 = (b * s + ε * r * t) ^ 2 := by
  rw [show diophantineDualRoot n a b c r s t ε = diophantineDualRoot n b a c r t s ε by
    rw [diophantineDualRoot_def, diophantineDualRoot_def]; ring]
  exact mul_diophantineDualRoot_add_sq_left (by rw [mul_comm, hr]) ht hs hε

/-- Third universal square completion $c D_\varepsilon + n^2 = (cr + \varepsilon st)^2$. -/
theorem mul_diophantineDualRoot_add_sq_right {n a b c r s t ε : ℤ}
    (hr : a * b + n = r ^ 2) (hs : a * c + n = s ^ 2) (ht : b * c + n = t ^ 2) (hε : ε ^ 2 = 1) :
    c * diophantineDualRoot n a b c r s t ε + n ^ 2 = (c * r + ε * s * t) ^ 2 := by
  rw [show diophantineDualRoot n a b c r s t ε = diophantineDualRoot n c a b s t r ε by
    rw [diophantineDualRoot_def, diophantineDualRoot_def]; ring]
  exact mul_diophantineDualRoot_add_sq_left (by rw [mul_comm, hs]) (by rw [mul_comm, ht]) hr hε

/-- Positive-sign ($\varepsilon = 1$) square completions for $D_+$. -/
theorem mul_diophantineDualRoot_one_add_sq {n a b c r s t : ℤ}
    (hr : a * b + n = r ^ 2) (hs : a * c + n = s ^ 2) (ht : b * c + n = t ^ 2) :
    a * diophantineDualRoot n a b c r s t 1 + n ^ 2 = (a * t + r * s) ^ 2 ∧
      b * diophantineDualRoot n a b c r s t 1 + n ^ 2 = (b * s + r * t) ^ 2 ∧
      c * diophantineDualRoot n a b c r s t 1 + n ^ 2 = (c * r + s * t) ^ 2 :=
  ⟨by simpa using mul_diophantineDualRoot_add_sq_left hr hs ht (one_pow 2),
    by simpa using mul_diophantineDualRoot_add_sq_mid hr hs ht (one_pow 2),
    by simpa using mul_diophantineDualRoot_add_sq_right hr hs ht (one_pow 2)⟩

/-- Negative-sign ($\varepsilon = -1$) square completions for $D_-$. -/
theorem mul_diophantineDualRoot_neg_one_add_sq {n a b c r s t : ℤ}
    (hr : a * b + n = r ^ 2) (hs : a * c + n = s ^ 2) (ht : b * c + n = t ^ 2) :
    a * diophantineDualRoot n a b c r s t (-1) + n ^ 2 = (a * t - r * s) ^ 2 ∧
      b * diophantineDualRoot n a b c r s t (-1) + n ^ 2 = (b * s - r * t) ^ 2 ∧
      c * diophantineDualRoot n a b c r s t (-1) + n ^ 2 = (c * r - s * t) ^ 2 := by
  have h1 : (-1 : ℤ) ^ 2 = 1 := by ring
  exact ⟨by simpa [sub_eq_add_neg] using mul_diophantineDualRoot_add_sq_left hr hs ht h1,
    by simpa [sub_eq_add_neg] using mul_diophantineDualRoot_add_sq_mid hr hs ht h1,
    by simpa [sub_eq_add_neg] using mul_diophantineDualRoot_add_sq_right hr hs ht h1⟩

/-- Sum identity $D_+ + D_- = 2\bigl(n(a + b + c) + 2abc\bigr)$. -/
theorem diophantineDualRoot_add_neg_one (n a b c r s t : ℤ) :
    diophantineDualRoot n a b c r s t 1 + diophantineDualRoot n a b c r s t (-1) =
      2 * (n * (a + b + c) + 2 * a * b * c) := by
  rw [diophantineDualRoot_def, diophantineDualRoot_def]; ring

/-- Symmetric product identity $D_+ D_- = n^2(a^2 + b^2 + c^2 - 2ab - 2ac - 2bc - 4n)$. -/
theorem diophantineDualRoot_mul_neg_one {n a b c r s t : ℤ}
    (hr : a * b + n = r ^ 2) (hs : a * c + n = s ^ 2) (ht : b * c + n = t ^ 2) :
    diophantineDualRoot n a b c r s t 1 * diophantineDualRoot n a b c r s t (-1) =
      n ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c - 4 * n) := by
  rw [show diophantineDualRoot n a b c r s t 1 * diophantineDualRoot n a b c r s t (-1) =
      (n * (a + b + c) + 2 * a * b * c) ^ 2 - 4 * r ^ 2 * s ^ 2 * t ^ 2 by
    rw [diophantineDualRoot_def, diophantineDualRoot_def]; ring, ← hr, ← hs, ← ht]
  ring

/-- Factored gap product identity $D_+ D_- = n^2(c - a - b - 2r)(c - a - b + 2r)$. -/
theorem diophantineDualRoot_mul_neg_one_factored {n a b c r s t : ℤ}
    (hr : a * b + n = r ^ 2) (hs : a * c + n = s ^ 2) (ht : b * c + n = t ^ 2) :
    diophantineDualRoot n a b c r s t 1 * diophantineDualRoot n a b c r s t (-1) =
      n ^ 2 * (c - a - b - 2 * r) * (c - a - b + 2 * r) := by
  rw [diophantineDualRoot_mul_neg_one hr hs ht]
  nth_rw 2 [show n = r ^ 2 - a * b by linarith]; ring

/-- Universal quadratic factorization $(nw - D_+)(nw - D_-) = \Psi_n(a, b, c, w)$. -/
theorem mul_sub_diophantineDualRoot_eq_diophantineRegPoly {n a b c r s t : ℤ}
    (hr : a * b + n = r ^ 2) (hs : a * c + n = s ^ 2) (ht : b * c + n = t ^ 2) (w : ℤ) :
    (n * w - diophantineDualRoot n a b c r s t 1) *
        (n * w - diophantineDualRoot n a b c r s t (-1)) = diophantineRegPoly n a b c w := by
  rw [show (n * w - diophantineDualRoot n a b c r s t 1) *
      (n * w - diophantineDualRoot n a b c r s t (-1)) = n ^ 2 * w ^ 2 -
      n * w * (diophantineDualRoot n a b c r s t 1 + diophantineDualRoot n a b c r s t (-1)) +
      diophantineDualRoot n a b c r s t 1 * diophantineDualRoot n a b c r s t (-1) by ring,
    diophantineDualRoot_add_neg_one, diophantineDualRoot_mul_neg_one hr hs ht,
    diophantineRegPoly_def]
  ring

end PaperLib.Int

namespace PaperLib.Nat

/-! ### Classical upward root operator $d_+$ and infinite quadruple chain -/

private lemma sqrt_prod_three_perm (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℕ) :
    (v (σ 0) * v (σ 1) + 1).sqrt * (v (σ 0) * v (σ 2) + 1).sqrt * (v (σ 1) * v (σ 2) + 1).sqrt =
      (v 0 * v 1 + 1).sqrt * (v 0 * v 2 + 1).sqrt * (v 1 * v 2 + 1).sqrt := by
  have hsq (u : Fin 3 → ℕ) :
      ((u 0 * u 1 + 1).sqrt * (u 0 * u 2 + 1).sqrt * (u 1 * u 2 + 1).sqrt) ^ 2 =
        ∏ i : Fin 3, ∏ j : Fin 3, if i = j then 1 else (u i * u j + 1).sqrt := by
    simp only [Fin.prod_univ_three, Fin.isValue, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]
    rw [Nat.mul_comm (u 1) (u 0), Nat.mul_comm (u 2) (u 0), Nat.mul_comm (u 2) (u 1)]; ring
  refine Nat.pow_left_injective (by decide : 2 ≠ 0) ?_
  dsimp only
  refine (hsq (v ∘ σ)).trans ((?_ : _ = _).trans (hsq v).symm)
  rw [← Equiv.prod_comp σ (fun i ↦ ∏ j : Fin 3, if i = j then 1 else (v i * v j + 1).sqrt)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Equiv.prod_comp σ (fun j ↦ if σ i = j then 1 else (v (σ i) * v j + 1).sqrt)]
  simp only [Function.comp_apply, σ.injective.eq_iff]

/-- The symmetric Arkin--Hoggatt--Bergum upward extension value
$d_+(a, b, c) = a + b + c + 2abc + 2\sqrt{ab + 1}\sqrt{ac + 1}\sqrt{bc + 1}$ on $\mathbb{N}$. -/
@[expose]
def diophantineDPlus (a b c : ℕ) : ℕ :=
  a + b + c + 2 * a * b * c + 2 * (a * b + 1).sqrt * (a * c + 1).sqrt * (b * c + 1).sqrt

/-- Defining formula for `PaperLib.Nat.diophantineDPlus`. -/
theorem diophantineDPlus_def (a b c : ℕ) :
    diophantineDPlus a b c =
      a + b + c + 2 * a * b * c + 2 * (a * b + 1).sqrt * (a * c + 1).sqrt * (b * c + 1).sqrt := rfl

/-- Exact evaluation $d_+(a, b, c) = a + b + c + 2abc + 2rst$ from integer square roots. -/
theorem diophantineDPlus_eq_of_sq {a b c r s t : ℕ}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    diophantineDPlus a b c = a + b + c + 2 * a * b * c + 2 * r * s * t := by
  rw [diophantineDPlus_def, hr, hs, ht, Nat.sqrt_eq', Nat.sqrt_eq', Nat.sqrt_eq']

/-- Full $S_3$ permutation invariance of `PaperLib.Nat.diophantineDPlus`. -/
theorem diophantineDPlus_perm (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℕ) :
    diophantineDPlus (v (σ 0)) (v (σ 1)) (v (σ 2)) = diophantineDPlus (v 0) (v 1) (v 2) := by
  have hEq (u : Fin 3 → ℕ) : diophantineDPlus (u 0) (u 1) (u 2) = (∑ i : Fin 3, u i) +
      2 * (∏ i : Fin 3, u i) +
      2 * ((u 0 * u 1 + 1).sqrt * (u 0 * u 2 + 1).sqrt * (u 1 * u 2 + 1).sqrt) := by
    simp only [Fin.sum_univ_three, Fin.prod_univ_three, diophantineDPlus]; ring
  refine (hEq (v ∘ σ)).trans ((?_ : _ = _).trans (hEq v).symm)
  simp only [Function.comp_apply, Equiv.sum_comp σ v, Equiv.prod_comp σ v, sqrt_prod_three_perm σ v]

/-- Invariance of `PaperLib.Nat.diophantineDPlus` under swapping the first and second arguments. -/
theorem diophantineDPlus_swap_ab (a b c : ℕ) :
    diophantineDPlus b a c = diophantineDPlus a b c := by
  rw [diophantineDPlus_def, diophantineDPlus_def, Nat.mul_comm b a]; ring

/-- Invariance of `PaperLib.Nat.diophantineDPlus` under swapping the first and third arguments. -/
theorem diophantineDPlus_swap_ac (a b c : ℕ) :
    diophantineDPlus c b a = diophantineDPlus a b c := by
  rw [diophantineDPlus_def, diophantineDPlus_def, Nat.mul_comm c b, Nat.mul_comm c a,
    Nat.mul_comm b a]; ring

/-- Invariance of `PaperLib.Nat.diophantineDPlus` under swapping the second and third arguments. -/
theorem diophantineDPlus_swap_bc (a b c : ℕ) :
    diophantineDPlus a c b = diophantineDPlus a b c := by
  rw [diophantineDPlus_def, diophantineDPlus_def, Nat.mul_comm c b]; ring

/-- For positive integers $a, b, c$, $d_+(a, b, c)$ strictly exceeds $\max(a, b, c)$. -/
theorem max_lt_diophantineDPlus {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    max a (max b c) < diophantineDPlus a b c := by
  rw [diophantineDPlus_def]
  have habc : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc
  omega

/-- Infinite upward chain attached to $a, b, r \in \mathbb{N}$ with $c_0 = a + b + 2r$ and
$c_{k+1} = d_+(a, b, c_k)$. -/
@[expose]
def diophantineQuadrupleChain (a b r : ℕ) : ℕ → ℕ
  | 0 => a + b + 2 * r
  | k + 1 => diophantineDPlus a b (diophantineQuadrupleChain a b r k)

/-- Initial value $c_0 = a + b + 2r$ of `PaperLib.Nat.diophantineQuadrupleChain`. -/
@[simp, grind =]
theorem diophantineQuadrupleChain_zero (a b r : ℕ) :
    diophantineQuadrupleChain a b r 0 = a + b + 2 * r := rfl

/-- Recurrence $c_{k+1} = d_+(a, b, c_k)$ of `PaperLib.Nat.diophantineQuadrupleChain`. -/
@[simp, grind =]
theorem diophantineQuadrupleChain_succ (a b r k : ℕ) :
    diophantineQuadrupleChain a b r (k + 1) =
      diophantineDPlus a b (diophantineQuadrupleChain a b r k) := rfl

end PaperLib.Nat

namespace PaperLib.Int

/-! ### Classical downward root operator $d_-$ -/

/-- The symmetric downward conjugate root
$d_-(a, b, c) = a + b + c + 2abc - 2\sqrt{ab + 1}\sqrt{ac + 1}\sqrt{bc + 1}$ in $\mathbb{Z}$. -/
@[expose]
def diophantineDMinus (a b c : ℕ) : ℤ :=
  (a : ℤ) + b + c + 2 * a * b * c -
    2 * ((a * b + 1).sqrt : ℤ) * ((a * c + 1).sqrt : ℤ) * ((b * c + 1).sqrt : ℤ)

/-- Defining formula for `PaperLib.Int.diophantineDMinus`. -/
theorem diophantineDMinus_def (a b c : ℕ) :
    diophantineDMinus a b c = (a : ℤ) + b + c + 2 * a * b * c -
      2 * ((a * b + 1).sqrt : ℤ) * ((a * c + 1).sqrt : ℤ) * ((b * c + 1).sqrt : ℤ) := rfl

/-- Exact evaluation $d_-(a, b, c) = a + b + c + 2abc - 2rst$ from integer square roots. -/
theorem diophantineDMinus_eq_of_sq {a b c r s t : ℕ}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    diophantineDMinus a b c = (a : ℤ) + b + c + 2 * a * b * c - 2 * (r : ℤ) * s * t := by
  rw [diophantineDMinus_def, hr, hs, ht, Nat.sqrt_eq', Nat.sqrt_eq', Nat.sqrt_eq']

/-- Agreement of `PaperLib.Int.diophantineDMinus` with `PaperLib.Int.diophantineDualRoot` at
$n = 1$ and $\varepsilon = -1$. -/
theorem diophantineDMinus_eq_diophantineDualRoot {a b c r s t : ℕ}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    diophantineDMinus a b c = diophantineDualRoot 1 a b c r s t (-1) := by
  rw [diophantineDMinus_eq_of_sq hr hs ht, diophantineDualRoot_neg_one]; ring

/-- Full $S_3$ permutation invariance of `PaperLib.Int.diophantineDMinus`. -/
theorem diophantineDMinus_perm (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℕ) :
    diophantineDMinus (v (σ 0)) (v (σ 1)) (v (σ 2)) = diophantineDMinus (v 0) (v 1) (v 2) := by
  have hadd (u : Fin 3 → ℕ) :
      diophantineDMinus (u 0) (u 1) (u 2) +
          (PaperLib.Nat.diophantineDPlus (u 0) (u 1) (u 2) : ℤ) =
        2 * (∑ i : Fin 3, (u i : ℤ) + 2 * ∏ i : Fin 3, (u i : ℤ)) := by
    simp only [diophantineDMinus_def, PaperLib.Nat.diophantineDPlus_def, Fin.sum_univ_three,
      Fin.prod_univ_three]; push_cast; ring
  have h1 := hadd (v ∘ σ); have h2 := hadd v
  simp only [Function.comp_apply, Equiv.sum_comp σ (fun i ↦ (v i : ℤ)),
    Equiv.prod_comp σ (fun i ↦ (v i : ℤ)),
    congrArg Nat.cast (PaperLib.Nat.diophantineDPlus_perm σ v)] at h1
  linarith

/-- Invariance of `PaperLib.Int.diophantineDMinus` under swapping the first and second
arguments. -/
theorem diophantineDMinus_swap_ab (a b c : ℕ) :
    diophantineDMinus b a c = diophantineDMinus a b c := by
  rw [diophantineDMinus_def, diophantineDMinus_def, Nat.mul_comm b a]; ring

/-- Invariance of `PaperLib.Int.diophantineDMinus` under swapping the first and third
arguments. -/
theorem diophantineDMinus_swap_ac (a b c : ℕ) :
    diophantineDMinus c b a = diophantineDMinus a b c := by
  rw [diophantineDMinus_def, diophantineDMinus_def, Nat.mul_comm c b, Nat.mul_comm c a,
    Nat.mul_comm b a]; ring

/-- Invariance of `PaperLib.Int.diophantineDMinus` under swapping the second and third
arguments. -/
theorem diophantineDMinus_swap_bc (a b c : ℕ) :
    diophantineDMinus a c b = diophantineDMinus a b c := by
  rw [diophantineDMinus_def, diophantineDMinus_def, Nat.mul_comm c b]; ring

end PaperLib.Int

namespace PaperLib.Finset

/-! ### Euler-regular $D(n)$-triples -/

/-- A finite set $S \subseteq \mathbb{N}$ is an Euler-regular $D(n)$-triple if $S$ is a
$D(n)$-triple whose strictly ordered elements $0 < a < b < c$ satisfy $c = a + b + 2r$ for some
$r \in \mathbb{N}$ with $ab + n = r^2$. -/
@[expose]
def IsEulerRegularTriple (S : Finset ℕ) (n : ℤ) : Prop :=
  IsDiophantineTuple S n 3 ∧ ∃ a b c r : ℕ, 0 < a ∧ a < b ∧ b < c ∧ S = {a, b, c} ∧
    (a : ℤ) * (b : ℤ) + n = (r : ℤ) ^ 2 ∧ c = a + b + 2 * r

/-- Defining formula for `PaperLib.Finset.IsEulerRegularTriple`. -/
theorem isEulerRegularTriple_def (S : Finset ℕ) (n : ℤ) :
    IsEulerRegularTriple S n = (IsDiophantineTuple S n 3 ∧
      ∃ a b c r : ℕ, 0 < a ∧ a < b ∧ b < c ∧ S = {a, b, c} ∧
        (a : ℤ) * (b : ℤ) + n = (r : ℤ) ^ 2 ∧ c = a + b + 2 * r) := rfl

/-- Unfolding characterization of `PaperLib.Finset.IsEulerRegularTriple`. -/
@[grind =]
theorem isEulerRegularTriple_iff {S : Finset ℕ} {n : ℤ} :
    IsEulerRegularTriple S n ↔ IsDiophantineTuple S n 3 ∧
      ∃ a b c r : ℕ, 0 < a ∧ a < b ∧ b < c ∧ S = {a, b, c} ∧
        (a : ℤ) * (b : ℤ) + n = (r : ℤ) ^ 2 ∧ c = a + b + 2 * r := Iff.rfl

/-- Every Euler-regular $D(n)$-triple is a $D(n)$-triple. -/
theorem IsEulerRegularTriple.isDiophantineTuple {S : Finset ℕ} {n : ℤ}
    (h : IsEulerRegularTriple S n) : IsDiophantineTuple S n 3 := h.1

/-- Parametric presentation $S = \{a, b, a + b + 2r\}$ ($0 < a < b$, $ab + n = r^2$) of
`PaperLib.Finset.IsEulerRegularTriple`. -/
theorem isEulerRegularTriple_iff_exists {S : Finset ℕ} {n : ℤ} :
    IsEulerRegularTriple S n ↔ ∃ a b r : ℕ, 0 < a ∧ a < b ∧
      (a : ℤ) * (b : ℤ) + n = (r : ℤ) ^ 2 ∧ S = {a, b, a + b + 2 * r} := by
  rw [isEulerRegularTriple_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, a, b, _, r, ha, hab, _, rfl, hr, rfl⟩; exact ⟨a, b, r, ha, hab, hr, rfl⟩
  · rintro ⟨a, b, r, ha, hab, hr, rfl⟩
    exact ⟨isDiophantineTuple_euler_triple ha (ha.trans hab) hab.ne hr,
      a, b, a + b + 2 * r, r, ha, hab, by omega, rfl, hr, rfl⟩

/-- Ordered characterization of `PaperLib.Finset.IsEulerRegularTriple` for $0 < a < b < c$. -/
theorem isEulerRegularTriple_triple_iff_of_lt {a b c : ℕ} {n : ℤ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    IsEulerRegularTriple ({a, b, c} : Finset ℕ) n ↔
      ∃ r : ℕ, (a : ℤ) * (b : ℤ) + n = (r : ℤ) ^ 2 ∧ c = a + b + 2 * r := by
  rw [isEulerRegularTriple_iff_exists]
  refine ⟨?_, fun ⟨r, hr, hc⟩ ↦ ⟨a, b, r, ha, hab, hr, hc ▸ rfl⟩⟩
  rintro ⟨a', b', r, _, hab', hr, hEq⟩
  have hmem (x : ℕ) : x ∈ ({a, b, c} : Finset ℕ) ↔ x ∈ ({a', b', a' + b' + 2 * r} : Finset ℕ) := by
    rw [hEq]
  have h1 := (hmem a').mpr (by simp); have h2 := (hmem b').mpr (by simp)
  have h3 := (hmem (a' + b' + 2 * r)).mpr (by simp)
  have h4 := (hmem a).mp (by simp); have h5 := (hmem c).mp (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
  obtain ⟨rfl, rfl⟩ : a' = a ∧ b' = b := ⟨by omega, by omega⟩
  exact ⟨r, hr, by omega⟩

/-- Euler's triple $\{a, b, a + b + 2r\}$ is Euler-regular for any distinct $a, b > 0$ with
$ab + n = r^2$. -/
theorem isEulerRegularTriple_euler_triple {a b r : ℕ} {n : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hr : (a : ℤ) * (b : ℤ) + n = (r : ℤ) ^ 2) :
    IsEulerRegularTriple ({a, b, a + b + 2 * r} : Finset ℕ) n := by
  rw [isEulerRegularTriple_iff_exists]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, r, ha, hlt, hr, rfl⟩
  · refine ⟨b, a, r, hb, hgt, by rw [mul_comm, hr], ?_⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Nat.add_comm a b]; tauto

/-! ### Regular $D(n)$-quadruples and benchmark witnesses -/

private def vec4 (a b c d : ℕ) : Fin 4 → ℕ
  | 0 => a | 1 => b | 2 => c | 3 => d

private lemma mem_quad_exists_vec4 {a b c d x : ℕ} (hx : x ∈ ({a, b, c, d} : Finset ℕ)) :
    ∃ j : Fin 4, vec4 a b c d j = x := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨0, rfl⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨1, rfl⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨2, rfl⟩
      · exact ⟨3, (Finset.mem_singleton.mp hx).symm⟩

/-- For $n \ne 0$, a finite set $S \subseteq \mathbb{N}$ is a regular $D(n)$-quadruple if $S$ is a
$D(n)$-quadruple whose four distinct elements satisfy $\Psi_n(a, b, c, d) = 0$. -/
@[expose]
def IsRegularDiophantineQuadruple (S : Finset ℕ) (n : ℤ) : Prop :=
  n ≠ 0 ∧ IsDiophantineTuple S n 4 ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        PaperLib.Int.diophantineRegPoly n a b c d = 0

/-- Defining formula for `PaperLib.Finset.IsRegularDiophantineQuadruple`. -/
theorem isRegularDiophantineQuadruple_def (S : Finset ℕ) (n : ℤ) :
    IsRegularDiophantineQuadruple S n = (n ≠ 0 ∧ IsDiophantineTuple S n 4 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          PaperLib.Int.diophantineRegPoly n a b c d = 0) := rfl

/-- Unfolding characterization of `PaperLib.Finset.IsRegularDiophantineQuadruple`. -/
@[grind =]
theorem isRegularDiophantineQuadruple_iff {S : Finset ℕ} {n : ℤ} :
    IsRegularDiophantineQuadruple S n ↔ n ≠ 0 ∧ IsDiophantineTuple S n 4 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          PaperLib.Int.diophantineRegPoly n a b c d = 0 := Iff.rfl

/-- A regular $D(n)$-quadruple has nonzero shift $n \ne 0$. -/
theorem IsRegularDiophantineQuadruple.ne_zero {S : Finset ℕ} {n : ℤ}
    (h : IsRegularDiophantineQuadruple S n) : n ≠ 0 := h.1

/-- Underlying `PaperLib.Finset.IsDiophantineTuple` of a regular $D(n)$-quadruple. -/
theorem IsRegularDiophantineQuadruple.isDiophantineTuple {S : Finset ℕ} {n : ℤ}
    (h : IsRegularDiophantineQuadruple S n) : IsDiophantineTuple S n 4 := h.2.1

/-- Vanishing of $\Psi_n(a, b, c, d)$ on any four pairwise distinct elements of $S$. -/
theorem IsRegularDiophantineQuadruple.diophantineRegPoly_eq_zero {S : Finset ℕ} {n : ℤ}
    (h : IsRegularDiophantineQuadruple S n) {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    PaperLib.Int.diophantineRegPoly n a b c d = 0 :=
  h.2.2 a ha b hb c hc d hd hab hac had hbc hbd hcd

/-- Single-presentation criterion via $S_4$ symmetry: $\{a, b, c, d\}$ is a regular
$D(n)$-quadruple if and only if $n \ne 0$, $\{a, b, c, d\}$ is a $D(n)$-quadruple, and
$\Psi_n(a, b, c, d) = 0$. -/
theorem isRegularDiophantineQuadruple_quadruple_iff {a b c d : ℕ} {n : ℤ} :
    IsRegularDiophantineQuadruple ({a, b, c, d} : Finset ℕ) n ↔
      n ≠ 0 ∧ IsDiophantineTuple ({a, b, c, d} : Finset ℕ) n 4 ∧
        PaperLib.Int.diophantineRegPoly n a b c d = 0 := by
  rw [isRegularDiophantineQuadruple_iff]
  refine ⟨fun ⟨hn, hT, hreg⟩ ↦ ?_, fun ⟨hn, hT, hzero⟩ ↦ ⟨hn, hT, ?_⟩⟩
  · obtain ⟨_, _, _, _, hab, hac, had, hbc, hbd, hcd, _⟩ := isDiophantineTuple_quadruple_iff.mp hT
    exact ⟨hn, hT, hreg a (by simp) b (by simp) c (by simp) d (by simp) hab hac had hbc hbd hcd⟩
  · intro a' ha' b' hb' c' hc' d' hd' hab' hac' had' hbc' hbd' hcd'
    classical
    have hex (i : Fin 4) : ∃ j : Fin 4, vec4 a b c d j = vec4 a' b' c' d' i := by
      rcases i with ⟨_ | _ | _ | _ | k, hk⟩
      · exact mem_quad_exists_vec4 ha'
      · exact mem_quad_exists_vec4 hb'
      · exact mem_quad_exists_vec4 hc'
      · exact mem_quad_exists_vec4 hd'
      · omega
    choose g hg using hex
    have hinj_u' : Function.Injective (vec4 a' b' c' d') := by
      rintro ⟨_ | _ | _ | _ | i, hi⟩ ⟨_ | _ | _ | _ | j, hj⟩ h <;>
        simp only [vec4, Fin.mk.injEq] at h ⊢ <;> omega
    have hg_inj : Function.Injective g := fun i j hij ↦
      hinj_u' ((hg i).symm.trans ((congrArg (vec4 a b c d) hij).trans (hg j)))
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    have hcomp (i : Fin 4) : (vec4 a b c d (σ i) : ℤ) = (vec4 a' b' c' d' i : ℤ) :=
      congrArg Nat.cast (hg i)
    have hperm := PaperLib.Int.diophantineRegPoly_perm n σ (fun j ↦ (vec4 a b c d j : ℤ))
    rw [hcomp 0, hcomp 1, hcomp 2, hcomp 3] at hperm
    exact hperm.trans hzero

/-- Existential single-presentation characterization of
`PaperLib.Finset.IsRegularDiophantineQuadruple`. -/
theorem isRegularDiophantineQuadruple_iff_exists {S : Finset ℕ} {n : ℤ} :
    IsRegularDiophantineQuadruple S n ↔ n ≠ 0 ∧ IsDiophantineTuple S n 4 ∧
      ∃ a b c d : ℕ, S = {a, b, c, d} ∧ PaperLib.Int.diophantineRegPoly n a b c d = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hn, hT, a, b, c, d, hS, h0⟩ ↦
    hS ▸ isRegularDiophantineQuadruple_quadruple_iff.mpr ⟨hn, hS ▸ hT, h0⟩⟩
  obtain ⟨a, b, c, d, _, _, _, _, _, _, rfl⟩ := Finset.card_eq_four.mp h.isDiophantineTuple.card_eq
  exact ⟨h.ne_zero, h.isDiophantineTuple, a, b, c, d, rfl,
    (isRegularDiophantineQuadruple_quadruple_iff.mp h).2.2⟩

private lemma cast_sq_one {x y u : ℕ} (h : x * y + 1 = u ^ 2) :
    (x : ℤ) * (y : ℤ) + 1 = (u : ℤ) ^ 2 := by exact_mod_cast h

/-- Every Arkin--Hoggatt--Bergum extension of a classical $D(1)$-triple is a regular classical
$D(1)$-quadruple. -/
theorem isRegularDiophantineQuadruple_arkin_hoggatt_bergum {a b c r s t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    IsRegularDiophantineQuadruple
      ({a, b, c, a + b + c + 2 * a * b * c + 2 * r * s * t} : Finset ℕ) 1 := by
  rw [isRegularDiophantineQuadruple_quadruple_iff]
  refine ⟨one_ne_zero, isDiophantineTuple_arkin_hoggatt_bergum ha hb hc hab hac hbc hr hs ht, ?_⟩
  rw [← PaperLib.Int.mul_sub_diophantineDualRoot_eq_diophantineRegPoly
    (cast_sq_one hr) (cast_sq_one hs) (cast_sq_one ht), PaperLib.Int.diophantineDualRoot_one]
  push_cast; ring

/-- Positive benchmark witness: Fermat's quadruple $\{1, 3, 8, 120\}$ is a regular classical
$D(1)$-quadruple. -/
theorem isRegularDiophantineQuadruple_fermat :
    IsRegularDiophantineQuadruple ({1, 3, 8, 120} : Finset ℕ) 1 :=
  isRegularDiophantineQuadruple_quadruple_iff.mpr
    ⟨one_ne_zero, isDiophantineTuple_fermat, by decide⟩

/-- Genuine $D(-7)$-quadruple $\{1, 8, 11, 16\}$. -/
theorem isDiophantineTuple_neg_seven_irregular :
    IsDiophantineTuple ({1, 8, 11, 16} : Finset ℕ) (-7) 4 :=
  isDiophantineTuple_quadruple_iff.mpr ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
    ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩⟩

/-- Negative benchmark witness: $\{1, 8, 11, 16\}$ is a $D(-7)$-quadruple with $-7 \ne 0$ that is
not regular ($\Psi_{-7}(1, 8, 11, 16) = 20608 \ne 0$). -/
theorem not_isRegularDiophantineQuadruple_neg_seven_irregular :
    ¬ IsRegularDiophantineQuadruple ({1, 8, 11, 16} : Finset ℕ) (-7) := by
  rw [isRegularDiophantineQuadruple_quadruple_iff]
  rintro ⟨_, _, hreg⟩; exact absurd hreg (by decide)

/-! ### Gap bound, dual-root descent, and inverse property on classical $D(1)$-triples -/

/-- For any classical $D(1)$-triple $\{a, b, c\}$ ordered as $0 < a < b < c$ with $ab + 1 = r^2$,
$ac + 1 = s^2$, and $bc + 1 = t^2$, the downward root $d_-$ satisfies $0 \le d_-$. -/
theorem diophantineDualRoot_neg_one_nonneg {a b c r s t : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    0 ≤ PaperLib.Int.diophantineDualRoot 1 a b c r s t (-1) := by
  have hsq := (PaperLib.Int.mul_diophantineDualRoot_neg_one_add_sq
    (cast_sq_one hr) (cast_sq_one hs) (cast_sq_one ht)).2.2
  nlinarith [sq_nonneg ((c : ℤ) * r - (s : ℤ) * t), show (3 : ℤ) ≤ c by omega]

private lemma dualRoot_factored_one_aux {a b c r s t : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    0 < PaperLib.Int.diophantineDualRoot 1 a b c r s t 1 ∧ 0 < (c : ℤ) - a - b + 2 * r ∧
      PaperLib.Int.diophantineDualRoot 1 a b c r s t 1 *
          PaperLib.Int.diophantineDualRoot 1 a b c r s t (-1) =
        ((c : ℤ) - a - b - 2 * r) * ((c : ℤ) - a - b + 2 * r) := by
  have har : a + 1 ≤ r := by nlinarith
  refine ⟨by rw [PaperLib.Int.diophantineDualRoot_one]; positivity, by omega, ?_⟩
  simpa using PaperLib.Int.diophantineDualRoot_mul_neg_one_factored
    (cast_sq_one hr) (cast_sq_one hs) (cast_sq_one ht)

/-- Gap bound $a + b + 2r \le c$ for any ordered classical $D(1)$-triple $0 < a < b < c$. -/
theorem euler_le_of_sq_one {a b c r s t : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    a + b + 2 * r ≤ c := by
  have hd0 := diophantineDualRoot_neg_one_nonneg ha hab hbc hr hs ht
  obtain ⟨hd1, hpos, hprod⟩ := dualRoot_factored_one_aux ha hab hbc hr hs ht
  have hge : 0 ≤ (c : ℤ) - a - b - 2 * r := by nlinarith
  omega

/-- For $0 < a < b < c$, the downward root $d_-$ vanishes if and only if $c = a + b + 2r$. -/
theorem diophantineDualRoot_neg_one_eq_zero_iff {a b c r s t : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    PaperLib.Int.diophantineDualRoot 1 a b c r s t (-1) = 0 ↔ c = a + b + 2 * r := by
  obtain ⟨hd1, hpos, hprod⟩ := dualRoot_factored_one_aux ha hab hbc hr hs ht
  refine ⟨fun h0 ↦ ?_, fun hc ↦ (mul_eq_zero.mp
    (by rw [hprod, hc]; push_cast; ring)).resolve_left hd1.ne'⟩
  rw [h0, mul_zero] at hprod
  have : (c : ℤ) - a - b - 2 * r = 0 := by nlinarith
  omega

/-- Every classical $D(1)$-triple $\{a, b, c\}$ ($a < b < c$, $ab + 1 = r^2$) satisfies
$a + b + 2r \le c$. -/
theorem euler_le_of_isDiophantineTuple_one_three {a b c r : ℕ}
    (hab : a < b) (hbc : b < c) (hr : a * b + 1 = r ^ 2)
    (hT : IsDiophantineTuple ({a, b, c} : Finset ℕ) 1 3) : a + b + 2 * r ≤ c := by
  have hS : IsDiophantineSet ({a, b, c} : Finset ℕ) (1 : ℕ) := hT.isDiophantineSet
  obtain ⟨s, hs⟩ := hS.exists_nat_sq_natCast_of_ne (by simp) (by simp) (hab.trans hbc).ne
  obtain ⟨t, ht⟩ := hS.exists_nat_sq_natCast_of_ne (by simp) (by simp) hbc.ne
  exact euler_le_of_sq_one (hS.pos (by simp)) hab hbc hr hs ht

/-- Euler's regular element $a + b + 2r$ is the least integer $c > b$ extending $0 < a < b$
($ab + 1 = r^2$) to a classical $D(1)$-triple $\{a, b, c\}$. -/
theorem isLeast_isDiophantineTuple_one_three {a b r : ℕ}
    (ha : 0 < a) (hab : a < b) (hr : a * b + 1 = r ^ 2) :
    IsLeast {c : ℕ | b < c ∧ IsDiophantineTuple ({a, b, c} : Finset ℕ) 1 3} (a + b + 2 * r) :=
  ⟨⟨by omega, isDiophantineTuple_euler_triple ha (ha.trans hab) hab.ne (cast_sq_one hr)⟩,
    fun _ ⟨hbc, hT⟩ ↦ euler_le_of_isDiophantineTuple_one_three hab hbc hr hT⟩

/-- When $a + b + 2r < c$, the downward conjugate root $d_-$ is strictly positive. -/
theorem diophantineDualRoot_neg_one_pos_of_lt {a b c r s t : ℕ}
    (ha : 0 < a) (hab : a < b) (hlt : a + b + 2 * r < c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    0 < PaperLib.Int.diophantineDualRoot 1 a b c r s t (-1) := by
  have hbc : b < c := by omega
  have hle := diophantineDualRoot_neg_one_nonneg ha hab hbc hr hs ht
  have hne : PaperLib.Int.diophantineDualRoot 1 a b c r s t (-1) ≠ 0 := by
    rw [Ne, diophantineDualRoot_neg_one_eq_zero_iff ha hab hbc hr hs ht]; omega
  omega

/-- When $a + b + 2r < c$, the downward conjugate root $d_-$ satisfies $d_- < c$. -/
theorem diophantineDualRoot_neg_one_lt_of_lt {a b c r s t : ℕ}
    (ha : 0 < a) (hab : a < b) (hlt : a + b + 2 * r < c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    PaperLib.Int.diophantineDualRoot 1 a b c r s t (-1) < (c : ℤ) := by
  have hbc : b < c := by omega
  have hd_pos := diophantineDualRoot_neg_one_pos_of_lt ha hab hlt hr hs ht
  have hd_plus_gt : (c : ℤ) < PaperLib.Int.diophantineDualRoot 1 a b c r s t 1 := by
    rw [PaperLib.Int.diophantineDualRoot_one]
    have : (1 : ℤ) ≤ (a : ℤ) * b * c := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos ha (ha.trans hab)) ((ha.trans hab).trans hbc)
    linarith [show (0 : ℤ) ≤ (r : ℤ) * s * t by positivity]
  have hp := PaperLib.Int.diophantineDualRoot_mul_neg_one
    (cast_sq_one hr) (cast_sq_one hs) (cast_sq_one ht)
  have : ((b : ℤ) - a) ^ 2 < 2 * ((a : ℤ) + b) * c := by
    nlinarith [show 0 < (b : ℤ) - a by omega, show (b : ℤ) - a < (a : ℤ) + b by omega,
      show (b : ℤ) - a < 2 * (c : ℤ) by omega]
  nlinarith

private lemma not_isSquare_mul_self_add_one {x : ℕ} (hx : 0 < x) :
    ¬ IsSquare ((x : ℤ) * (x : ℤ) + 1) := by
  rintro ⟨k, hk⟩
  have hx1 : (1 : ℤ) ≤ (x : ℤ) := by omega
  rcases le_or_gt k (x : ℤ) with h1 | h1 <;> rcases le_or_gt (-k) (x : ℤ) with h2 | h2 <;> nlinarith

private lemma exists_lt_lt_of_ne_three {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ ({x, y, z} : Finset ℕ) = {a, b, c} ∧
      PaperLib.Int.diophantineDMinus x y z = PaperLib.Int.diophantineDMinus a b c := by
  rcases lt_or_gt_of_ne hxy with hxy' | hyx'
  · rcases lt_or_gt_of_ne hyz with hyz' | hzy'
    · exact ⟨x, y, z, hxy', hyz', rfl, rfl⟩
    · rcases lt_or_gt_of_ne hxz with hxz' | hzx'
      · exact ⟨x, z, y, hxz', hzy', by ext u; simp; tauto,
          PaperLib.Int.diophantineDMinus_swap_bc x z y⟩
      · exact ⟨z, x, y, hzx', hxy', by ext u; simp; tauto, by
          rw [PaperLib.Int.diophantineDMinus_swap_bc, PaperLib.Int.diophantineDMinus_swap_ab]⟩
  · rcases lt_or_gt_of_ne hxz with hxz' | hzx'
    · exact ⟨y, x, z, hyx', hxz', by ext u; simp; tauto,
        PaperLib.Int.diophantineDMinus_swap_ab y x z⟩
    · rcases lt_or_gt_of_ne hyz with hyz' | hzy'
      · exact ⟨y, z, x, hyz', hzx', by ext u; simp; tauto, by
          rw [PaperLib.Int.diophantineDMinus_swap_ab, PaperLib.Int.diophantineDMinus_swap_bc]⟩
      · exact ⟨z, y, x, hzy', hyx', by ext u; simp; tauto,
          PaperLib.Int.diophantineDMinus_swap_ac z y x⟩

private lemma triple_dminus_lt_max_and_factor {x y z : ℕ}
    (hT : IsDiophantineTuple ({x, y, z} : Finset ℕ) 1 3) :
    PaperLib.Int.diophantineDMinus x y z < ((max x (max y z) : ℕ) : ℤ) ∧
      ∀ w : ℤ, (w - (PaperLib.Nat.diophantineDPlus x y z : ℤ)) *
          (w - PaperLib.Int.diophantineDMinus x y z) =
        PaperLib.Int.diophantineRegPoly 1 x y z w := by
  have hS : IsDiophantineSet ({x, y, z} : Finset ℕ) (1 : ℕ) := hT.isDiophantineSet
  obtain ⟨_, _, _, hxy, hxz, hyz, _, _, _⟩ := isDiophantineTuple_triple_iff.mp hT
  obtain ⟨r, hr⟩ := hS.exists_nat_sq_natCast_of_ne (by simp) (by simp) hxy
  obtain ⟨s, hs⟩ := hS.exists_nat_sq_natCast_of_ne (by simp) (by simp) hxz
  obtain ⟨t, ht⟩ := hS.exists_nat_sq_natCast_of_ne (by simp) (by simp) hyz
  refine ⟨?_, fun w ↦ ?_⟩
  · obtain ⟨a, b, c, hab, hbc, hEq, hdEq⟩ := exists_lt_lt_of_ne_three hxy hxz hyz
    have hS' : IsDiophantineSet ({a, b, c} : Finset ℕ) (1 : ℕ) := hEq ▸ hS
    have ha : 0 < a := hS'.pos (by simp)
    obtain ⟨ra, hra⟩ := hS'.exists_nat_sq_natCast_of_ne (by simp) (by simp) hab.ne
    obtain ⟨sa, hsa⟩ := hS'.exists_nat_sq_natCast_of_ne (by simp) (by simp) (hab.trans hbc).ne
    obtain ⟨ta, hta⟩ := hS'.exists_nat_sq_natCast_of_ne (by simp) (by simp) hbc.ne
    have hc_mem : c ∈ ({x, y, z} : Finset ℕ) := by rw [hEq]; simp
    have hc_le : c ≤ max x (max y z) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem; omega
    have hlt_c : PaperLib.Int.diophantineDMinus a b c < (c : ℤ) := by
      rw [PaperLib.Int.diophantineDMinus_eq_diophantineDualRoot hra hsa hta]
      rcases eq_or_lt_of_le (euler_le_of_sq_one ha hab hbc hra hsa hta) with h0 | hlt
      · rw [(diophantineDualRoot_neg_one_eq_zero_iff ha hab hbc hra hsa hta).mpr h0.symm]; omega
      · exact diophantineDualRoot_neg_one_lt_of_lt ha hab hlt hra hsa hta
    exact (hdEq ▸ hlt_c).trans_le (by exact_mod_cast hc_le)
  · rw [PaperLib.Nat.diophantineDPlus_eq_of_sq hr hs ht,
      PaperLib.Int.diophantineDMinus_eq_diophantineDualRoot hr hs ht,
      show ((x + y + z + 2 * x * y * z + 2 * r * s * t : ℕ) : ℤ) =
        PaperLib.Int.diophantineDualRoot 1 x y z r s t 1 by
          rw [PaperLib.Int.diophantineDualRoot_one]; push_cast; ring]
    simpa using PaperLib.Int.mul_sub_diophantineDualRoot_eq_diophantineRegPoly
      (cast_sq_one hr) (cast_sq_one hs) (cast_sq_one ht) w

/-- Downward regular quadruple theorem: if $0 < a < b < c$ with $ab + 1 = r^2$, $ac + 1 = s^2$,
$bc + 1 = t^2$, $a + b + 2r < c$, and $(d : \mathbb{Z}) = d_-$, then $0 < d < c$,
$d \notin \{a, b, c\}$, $\{a, b, c, d\}$ is a regular classical $D(1)$-quadruple, and
$\{a, b, d\}$ is a classical $D(1)$-triple with $\max(a, b, d) < c$. -/
theorem downward_isRegularDiophantineQuadruple_of_lt {a b c r s t d : ℕ}
    (ha : 0 < a) (hab : a < b) (hlt : a + b + 2 * r < c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hd : (d : ℤ) = PaperLib.Int.diophantineDualRoot 1 a b c r s t (-1)) :
    0 < d ∧ d < c ∧ d ∉ ({a, b, c} : Finset ℕ) ∧
      IsRegularDiophantineQuadruple ({a, b, c, d} : Finset ℕ) 1 ∧
      IsDiophantineTuple ({a, b, d} : Finset ℕ) 1 3 ∧ max a (max b d) < c := by
  have hbc : b < c := by omega
  have hd_pos : 0 < d := by
    have := diophantineDualRoot_neg_one_pos_of_lt ha hab hlt hr hs ht; omega
  have hd_lt : d < c := by
    have := diophantineDualRoot_neg_one_lt_of_lt ha hab hlt hr hs ht; omega
  obtain ⟨had_eq, hbd_eq, hcd_eq⟩ := PaperLib.Int.mul_diophantineDualRoot_neg_one_add_sq
    (cast_sq_one hr) (cast_sq_one hs) (cast_sq_one ht)
  rw [← hd] at had_eq hbd_eq hcd_eq
  have had_sq : IsSquare ((a : ℤ) * d + 1) := ⟨a * t - r * s, by simpa [sq] using had_eq⟩
  have hbd_sq : IsSquare ((b : ℤ) * d + 1) := ⟨b * s - r * t, by simpa [sq] using hbd_eq⟩
  have hcd_sq : IsSquare ((c : ℤ) * d + 1) := ⟨c * r - s * t, by simpa [sq] using hcd_eq⟩
  have hd_notMem : d ∉ ({a, b, c} : Finset ℕ) := fun hmem ↦ by
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact not_isSquare_mul_self_add_one ha had_sq
    · rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact not_isSquare_mul_self_add_one (ha.trans hab) hbd_sq
      · exact not_isSquare_mul_self_add_one ((ha.trans hab).trans hbc)
          (Finset.mem_singleton.mp hmem ▸ hcd_sq)
  have had : a ≠ d := fun h ↦ hd_notMem (by simp [h])
  have hbd : b ≠ d := fun h ↦ hd_notMem (by simp [h])
  have hcd : c ≠ d := fun h ↦ hd_notMem (by simp [h])
  have hr_sq : IsSquare ((a : ℤ) * b + 1) := ⟨r, by simpa [sq] using cast_sq_one hr⟩
  have hs_sq : IsSquare ((a : ℤ) * c + 1) := ⟨s, by simpa [sq] using cast_sq_one hs⟩
  have ht_sq : IsSquare ((b : ℤ) * c + 1) := ⟨t, by simpa [sq] using cast_sq_one ht⟩
  have hQ : IsDiophantineTuple ({a, b, c, d} : Finset ℕ) 1 4 :=
    isDiophantineTuple_quadruple_iff.mpr ⟨ha, ha.trans hab, (ha.trans hab).trans hbc, hd_pos,
      hab.ne, (hab.trans hbc).ne, had, hbc.ne, hbd, hcd,
      hr_sq, hs_sq, had_sq, ht_sq, hbd_sq, hcd_sq⟩
  refine ⟨hd_pos, hd_lt, hd_notMem, isRegularDiophantineQuadruple_quadruple_iff.mpr
    ⟨one_ne_zero, hQ, by rw [← PaperLib.Int.mul_sub_diophantineDualRoot_eq_diophantineRegPoly
      (cast_sq_one hr) (cast_sq_one hs) (cast_sq_one ht), ← hd]; ring⟩,
    isDiophantineTuple_triple_iff.mpr ⟨ha, ha.trans hab, hd_pos, hab.ne, had, hbd,
      hr_sq, had_sq, hbd_sq⟩, by omega⟩

/-- Inverse operator identity: under the hypotheses of the downward regular quadruple theorem,
$c = d_+(a, b, d)$. -/
theorem eq_diophantineDPlus_of_downward_lt {a b c r s t d : ℕ}
    (ha : 0 < a) (hab : a < b) (hlt : a + b + 2 * r < c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hd : (d : ℤ) = PaperLib.Int.diophantineDualRoot 1 a b c r s t (-1)) :
    c = PaperLib.Nat.diophantineDPlus a b d := by
  obtain ⟨_, _, _, hReg, hT', hmax_lt⟩ :=
    downward_isRegularDiophantineQuadruple_of_lt ha hab hlt hr hs ht hd
  obtain ⟨hdminus_lt, hfac⟩ := triple_dminus_lt_max_and_factor hT'
  have hprod_zero : ((c : ℤ) - (PaperLib.Nat.diophantineDPlus a b d : ℤ)) *
      ((c : ℤ) - PaperLib.Int.diophantineDMinus a b d) = 0 := by
    rw [hfac, PaperLib.Int.diophantineRegPoly_swap_zw,
      (isRegularDiophantineQuadruple_quadruple_iff.mp hReg).2.2]
  have hlt_c : PaperLib.Int.diophantineDMinus a b d < (c : ℤ) :=
    hdminus_lt.trans (by exact_mod_cast hmax_lt)
  have := (mul_eq_zero.mp hprod_zero).resolve_right (by omega); omega

/-- Combined downward descent theorem: when $0 < a < b < c$ and $a + b + 2r < c$, there exists
$d < c$ realizing $d_-$ such that $d \notin \{a, b, c\}$, $\{a, b, c, d\}$ is a regular classical
$D(1)$-quadruple, $\{a, b, d\}$ is a classical $D(1)$-triple strictly below $c$, and
$c = d_+(a, b, d)$. -/
theorem exists_downward_regularQuadruple_of_lt {a b c r s t : ℕ}
    (ha : 0 < a) (hab : a < b) (hlt : a + b + 2 * r < c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    ∃ d : ℕ, (d : ℤ) = PaperLib.Int.diophantineDualRoot 1 a b c r s t (-1) ∧ 0 < d ∧ d < c ∧
      d ∉ ({a, b, c} : Finset ℕ) ∧ IsRegularDiophantineQuadruple ({a, b, c, d} : Finset ℕ) 1 ∧
      IsDiophantineTuple ({a, b, d} : Finset ℕ) 1 3 ∧ max a (max b d) < c ∧
      (∀ x ∈ ({a, b, d} : Finset ℕ), x < c) ∧ c = PaperLib.Nat.diophantineDPlus a b d := by
  have hd_pos := diophantineDualRoot_neg_one_pos_of_lt ha hab hlt hr hs ht
  let d : ℕ := (PaperLib.Int.diophantineDualRoot 1 a b c r s t (-1)).natAbs
  have hd : (d : ℤ) = PaperLib.Int.diophantineDualRoot 1 a b c r s t (-1) :=
    Int.natAbs_of_nonneg hd_pos.le
  obtain ⟨hd0, hdc, hnotMem, hReg, hT', hmax⟩ :=
    downward_isRegularDiophantineQuadruple_of_lt ha hab hlt hr hs ht hd
  refine ⟨d, hd, hd0, hdc, hnotMem, hReg, hT', hmax, fun x hx ↦ ?_,
    eq_diophantineDPlus_of_downward_lt ha hab hlt hr hs ht hd⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega

/-! ### Tree generation of classical $D(1)$-triples and infinite regular quadruple chains -/

/-- Inductive generation of classical $D(1)$-triples from Euler-regular classical $D(1)$-triples
by finitely many upward replacements $\{x, y, z\} \mapsto \{x, y, d_+(x, y, z)\}$. -/
inductive IsClassicalTripleTreeGenerated : Finset ℕ → Prop
  /-- Every Euler-regular classical $D(1)$-triple lies at the root level of the tree. -/
  | base {S : Finset ℕ} (hS : IsEulerRegularTriple S 1) : IsClassicalTripleTreeGenerated S
  /-- Upward Arkin--Hoggatt--Bergum replacement $\{x, y, z\} \mapsto \{x, y, d_+(x, y, z)\}$. -/
  | step {x y z : ℕ} (h : IsClassicalTripleTreeGenerated {x, y, z}) :
      IsClassicalTripleTreeGenerated {x, y, PaperLib.Nat.diophantineDPlus x y z}

private lemma triple_dplus_quadruple {x y z : ℕ}
    (hT : IsDiophantineTuple ({x, y, z} : Finset ℕ) 1 3) :
    IsRegularDiophantineQuadruple ({x, y, z, PaperLib.Nat.diophantineDPlus x y z} : Finset ℕ) 1 ∧
      IsDiophantineTuple ({x, y, PaperLib.Nat.diophantineDPlus x y z} : Finset ℕ) 1 3 := by
  have hS : IsDiophantineSet ({x, y, z} : Finset ℕ) (1 : ℕ) := hT.isDiophantineSet
  obtain ⟨hx, hy, hz, hxy, hxz, hyz, _, _, _⟩ := isDiophantineTuple_triple_iff.mp hT
  obtain ⟨r, hr⟩ := hS.exists_nat_sq_natCast_of_ne (by simp) (by simp) hxy
  obtain ⟨s, hs⟩ := hS.exists_nat_sq_natCast_of_ne (by simp) (by simp) hxz
  obtain ⟨t, ht⟩ := hS.exists_nat_sq_natCast_of_ne (by simp) (by simp) hyz
  have hReg := isRegularDiophantineQuadruple_arkin_hoggatt_bergum hx hy hz hxy hxz hyz hr hs ht
  rw [← PaperLib.Nat.diophantineDPlus_eq_of_sq hr hs ht] at hReg
  obtain ⟨_, _, _, hd, _, _, hxd, _, hyd, _, hxy_sq, _, hxd_sq, _, hyd_sq, _⟩ :=
    isDiophantineTuple_quadruple_iff.mp hReg.isDiophantineTuple
  exact ⟨hReg,
    isDiophantineTuple_triple_iff.mpr ⟨hx, hy, hd, hxy, hxd, hyd, hxy_sq, hxd_sq, hyd_sq⟩⟩

/-- Every tree-generated finite set is a classical $D(1)$-triple. -/
theorem IsClassicalTripleTreeGenerated.isDiophantineTuple {S : Finset ℕ}
    (h : IsClassicalTripleTreeGenerated S) : IsDiophantineTuple S 1 3 := by
  induction h with
  | base hS => exact hS.isDiophantineTuple
  | step _ ih => exact (triple_dplus_quadruple ih).2

/-- Every classical $D(1)$-triple is generated from an Euler-regular classical $D(1)$-triple by
finitely many upward replacements $\{x, y, z\} \mapsto \{x, y, d_+(x, y, z)\}$. -/
theorem IsDiophantineTuple.isClassicalTripleTreeGenerated {S : Finset ℕ}
    (hS : IsDiophantineTuple S 1 3) : IsClassicalTripleTreeGenerated S := by
  suffices ∀ M : ℕ, ∀ T : Finset ℕ, IsDiophantineTuple T 1 3 → (∀ x ∈ T, x ≤ M) →
      IsClassicalTripleTreeGenerated T from
    this (S.sup id) S hS (fun x hx ↦ Finset.le_sup (f := id) hx)
  intro M; induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro T hT hle
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hT.card_eq
    obtain ⟨a, b, c, hab, hbc, hEq, _⟩ := exists_lt_lt_of_ne_three hxy hxz hyz
    rw [hEq] at hT hle ⊢
    have hTset : IsDiophantineSet ({a, b, c} : Finset ℕ) (1 : ℕ) := hT.isDiophantineSet
    have ha : 0 < a := hTset.pos (by simp)
    obtain ⟨r, hr⟩ := hTset.exists_nat_sq_natCast_of_ne (by simp) (by simp) hab.ne
    obtain ⟨s, hs⟩ := hTset.exists_nat_sq_natCast_of_ne (by simp) (by simp) (hab.trans hbc).ne
    obtain ⟨t, ht⟩ := hTset.exists_nat_sq_natCast_of_ne (by simp) (by simp) hbc.ne
    rcases eq_or_lt_of_le (euler_le_of_sq_one ha hab hbc hr hs ht) with h0 | hlt
    · exact IsClassicalTripleTreeGenerated.base
        ((isEulerRegularTriple_triple_iff_of_lt ha hab hbc).mpr ⟨r, cast_sq_one hr, h0.symm⟩)
    · obtain ⟨d, _, _, _, _, _, hT', hmax_lt, _, hc_eq⟩ :=
        exists_downward_regularQuadruple_of_lt ha hab hlt hr hs ht
      exact hc_eq ▸ IsClassicalTripleTreeGenerated.step
        (ih (max a (max b d)) (hmax_lt.trans_le (hle c (by simp))) {a, b, d} hT' fun u hu ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu; omega)

/-- Exact equivalence between tree generation from Euler-regular $D(1)$-triples and being a
classical $D(1)$-triple. -/
theorem isClassicalTripleTreeGenerated_iff {S : Finset ℕ} :
    IsClassicalTripleTreeGenerated S ↔ IsDiophantineTuple S 1 3 :=
  ⟨IsClassicalTripleTreeGenerated.isDiophantineTuple,
    IsDiophantineTuple.isClassicalTripleTreeGenerated⟩

private lemma chain_step_props {a b r : ℕ}
    (hP : IsDiophantineTuple ({a, b} : Finset ℕ) 1 2) (hr : a * b + 1 = r ^ 2) (k : ℕ) :
    IsDiophantineTuple ({a, b, PaperLib.Nat.diophantineQuadrupleChain a b r k} : Finset ℕ) 1 3 ∧
      IsRegularDiophantineQuadruple ({a, b, PaperLib.Nat.diophantineQuadrupleChain a b r k,
        PaperLib.Nat.diophantineQuadrupleChain a b r (k + 1)} : Finset ℕ) 1 := by
  obtain ⟨ha, hb, hab, _⟩ := isDiophantineTuple_pair_iff.mp hP
  have hT (j : ℕ) :
      IsDiophantineTuple ({a, b, PaperLib.Nat.diophantineQuadrupleChain a b r j} : Finset ℕ) 1
        3 := by
    induction j with
    | zero => exact isDiophantineTuple_euler_triple ha hb hab (cast_sq_one hr)
    | succ _ ih => exact (triple_dplus_quadruple ih).2
  exact ⟨hT k, (triple_dplus_quadruple (hT k)).1⟩

/-- Every stage $\{a, b, c_k\}$ of `PaperLib.Nat.diophantineQuadrupleChain` is a classical
$D(1)$-triple. -/
theorem isDiophantineTuple_diophantineQuadrupleChain {a b r : ℕ}
    (hP : IsDiophantineTuple ({a, b} : Finset ℕ) 1 2) (hr : a * b + 1 = r ^ 2) (k : ℕ) :
    IsDiophantineTuple ({a, b, PaperLib.Nat.diophantineQuadrupleChain a b r k} : Finset ℕ) 1 3 :=
  (chain_step_props hP hr k).1

/-- For any classical $D(1)$-pair $\{a, b\}$ with $ab + 1 = r^2$,
`PaperLib.Nat.diophantineQuadrupleChain` is strictly increasing. -/
theorem strictMono_diophantineQuadrupleChain {a b r : ℕ}
    (hP : IsDiophantineTuple ({a, b} : Finset ℕ) 1 2) (hr : a * b + 1 = r ^ 2) :
    StrictMono (PaperLib.Nat.diophantineQuadrupleChain a b r) := by
  obtain ⟨ha, hb, _, _⟩ := isDiophantineTuple_pair_iff.mp hP
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hck_pos : 0 < PaperLib.Nat.diophantineQuadrupleChain a b r k :=
    (isDiophantineTuple_diophantineQuadrupleChain hP hr k).pos (by simp)
  have hlt := PaperLib.Nat.max_lt_diophantineDPlus ha hb hck_pos
  rw [PaperLib.Nat.diophantineQuadrupleChain_succ]; omega

/-- Every consecutive four-element set $\{a, b, c_k, c_{k+1}\}$ along
`PaperLib.Nat.diophantineQuadrupleChain` is a regular classical $D(1)$-quadruple. -/
theorem isRegularDiophantineQuadruple_diophantineQuadrupleChain {a b r : ℕ}
    (hP : IsDiophantineTuple ({a, b} : Finset ℕ) 1 2) (hr : a * b + 1 = r ^ 2) (k : ℕ) :
    IsRegularDiophantineQuadruple ({a, b, PaperLib.Nat.diophantineQuadrupleChain a b r k,
      PaperLib.Nat.diophantineQuadrupleChain a b r (k + 1)} : Finset ℕ) 1 :=
  (chain_step_props hP hr k).2

end PaperLib.Finset
