module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Gaussian Integer Coordinate Norms, Normalizing Units, and Dyadic Valuations

This module develops the coordinate geometry, normalizing unit alignment, and dyadic valuation
theory on the ring of Gaussian integers $\mathbb{Z}[i]$ (`GaussianInt`, implemented as
`Zsqrtd (-1)`):

- **Coordinate norms**: $\ell_1(z)$ (`GaussianInt.l1Norm`), $\ell_\infty(z)$
  (`GaussianInt.linfNorm`), and $m(z)$ (`GaussianInt.minAbsCoord`), scaling under $1 + i$ and
  integer casts, subadditivity, and sharp quadratic comparisons with $\mathrm{Nm}(z)$
  (`norm_eq_sq_add_sq`).
- **Normalizing unit alignment**: characterization of $\mathbb{Z}[i]^\times = \{\pm 1, \pm i\}$
  (`GaussianInt.isUnit_iff_eq`) and the unique normalizing unit $u_z$ (`GaussianInt.alignUnit`)
  and sign $s(z)$ (`GaussianInt.alignImSign`) with $\mathrm{Re}(u_z z) = \ell_\infty(z)$ and
  $\mathrm{Im}(u_z z) = s(z) m(z)$.
- **Dyadic valuations**: $v_2(z)$ (`GaussianInt.twoVal`) and $v_{1+i}(z)$
  (`GaussianInt.onePlusIVal`), divisibility by $2^k$ (`two_pow_dvd_iff`) and $(1 + i)^k$,
  ultrametric equality, additivity (`GaussianInt.onePlusIVal_mul`), and coordinate parity
  characterizations.

## Main declarations

- `GaussianInt.l1Norm`, `GaussianInt.linfNorm`, `GaussianInt.minAbsCoord`: coordinate norms
  $\ell_1(z)$, $\ell_\infty(z)$, and $m(z)$ on `GaussianInt`.
- `GaussianInt.isUnit_iff_eq`: unit characterization $\mathbb{Z}[i]^\times = \{\pm 1, \pm i\}$.
- `GaussianInt.alignUnit`, `GaussianInt.alignImSign`: normalizing unit $u_z \in \{\pm 1, \pm i\}$
  and aligned imaginary sign $s(z)$.
- `GaussianInt.twoVal`, `GaussianInt.onePlusIVal`, `GaussianInt.onePlusIVal_mul`: $2$-adic and
  $(1 + i)$-adic valuations on `GaussianInt` and additivity of $v_{1+i}$ on nonzero products.

## References

* Gerardo González Robert, *A Complex Borel-Bernstein Theorem*, arXiv:2104.05129 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace GaussianInt

open Zsqrtd

/-! ### Coordinate norms and quadratic norm comparisons -/

/-- The $\ell_1$-norm of a Gaussian integer $z = x + y i \in \mathbb{Z}[i]$, defined as
$\ell_1(z) = |x| + |y|$. -/
def l1Norm (z : GaussianInt) : ℤ := |z.re| + |z.im|

/-- The $\ell_\infty$-norm of a Gaussian integer $z = x + y i \in \mathbb{Z}[i]$, defined as
$\ell_\infty(z) = \max(|x|, |y|)$. -/
def linfNorm (z : GaussianInt) : ℤ := max |z.re| |z.im|

/-- The minimum absolute coordinate of a Gaussian integer $z = x + y i \in \mathbb{Z}[i]$,
defined as $m(z) = \min(|x|, |y|)$. -/
def minAbsCoord (z : GaussianInt) : ℤ := min |z.re| |z.im|

/-- Definitional formula for `GaussianInt.l1Norm`. -/
theorem l1Norm_def (z : GaussianInt) : z.l1Norm = |z.re| + |z.im| := rfl

/-- Definitional formula for `GaussianInt.linfNorm`. -/
theorem linfNorm_def (z : GaussianInt) : z.linfNorm = max |z.re| |z.im| := rfl

/-- Definitional formula for `GaussianInt.minAbsCoord`. -/
theorem minAbsCoord_def (z : GaussianInt) : z.minAbsCoord = min |z.re| |z.im| := rfl

/-- The $\ell_1$-norm of $0 \in \mathbb{Z}[i]$ is $0$. -/
@[simp, grind =] theorem l1Norm_zero : l1Norm 0 = 0 := by simp [l1Norm_def]

/-- The $\ell_\infty$-norm of $0 \in \mathbb{Z}[i]$ is $0$. -/
@[simp, grind =] theorem linfNorm_zero : linfNorm 0 = 0 := by simp [linfNorm_def]

/-- The minimum absolute coordinate of $0 \in \mathbb{Z}[i]$ is $0$. -/
@[simp, grind =] theorem minAbsCoord_zero : minAbsCoord 0 = 0 := by simp [minAbsCoord_def]

/-- The $\ell_1$-norm of $1 \in \mathbb{Z}[i]$ is $1$. -/
@[simp, grind =] theorem l1Norm_one : l1Norm 1 = 1 := by simp [l1Norm_def]

/-- The $\ell_\infty$-norm of $1 \in \mathbb{Z}[i]$ is $1$. -/
@[simp, grind =] theorem linfNorm_one : linfNorm 1 = 1 := by simp [linfNorm_def]

/-- The minimum absolute coordinate of $1 \in \mathbb{Z}[i]$ is $0$. -/
@[simp, grind =] theorem minAbsCoord_one : minAbsCoord 1 = 0 := by simp [minAbsCoord_def]

/-- Negation preserves the $\ell_1$-norm on $\mathbb{Z}[i]$. -/
@[simp, grind =]
theorem l1Norm_neg (z : GaussianInt) : l1Norm (-z) = z.l1Norm := by simp [l1Norm_def]

/-- Negation preserves the $\ell_\infty$-norm on $\mathbb{Z}[i]$. -/
@[simp, grind =]
theorem linfNorm_neg (z : GaussianInt) : linfNorm (-z) = z.linfNorm := by simp [linfNorm_def]

/-- Negation preserves the minimum absolute coordinate on $\mathbb{Z}[i]$. -/
@[simp, grind =]
theorem minAbsCoord_neg (z : GaussianInt) : minAbsCoord (-z) = z.minAbsCoord := by
  simp [minAbsCoord_def]

/-- Complex conjugation preserves the $\ell_1$-norm on $\mathbb{Z}[i]$. -/
@[simp, grind =]
theorem l1Norm_star (z : GaussianInt) : l1Norm (star z) = z.l1Norm := by simp [l1Norm_def]

/-- Complex conjugation preserves the $\ell_\infty$-norm on $\mathbb{Z}[i]$. -/
@[simp, grind =]
theorem linfNorm_star (z : GaussianInt) : linfNorm (star z) = z.linfNorm := by simp [linfNorm_def]

/-- Complex conjugation preserves the minimum absolute coordinate on $\mathbb{Z}[i]$. -/
@[simp, grind =]
theorem minAbsCoord_star (z : GaussianInt) : minAbsCoord (star z) = z.minAbsCoord := by
  simp [minAbsCoord_def]

/-- For every Gaussian integer $z$, $\ell_1(z) = \ell_\infty(z) + m(z)$. -/
theorem l1Norm_eq_linfNorm_add_minAbsCoord (z : GaussianInt) :
    z.l1Norm = z.linfNorm + z.minAbsCoord := by
  simp only [minAbsCoord_def, l1Norm_def, linfNorm_def]; omega

/-- For every Gaussian integer $z$, $m(z) = \ell_1(z) - \ell_\infty(z)$. -/
theorem minAbsCoord_eq_l1Norm_sub_linfNorm (z : GaussianInt) :
    z.minAbsCoord = z.l1Norm - z.linfNorm := by
  simp only [minAbsCoord_def, l1Norm_def, linfNorm_def]; omega

/-- For every Gaussian integer $z$,
$\ell_\infty(z) - m(z) = ||\mathrm{Re}(z)| - |\mathrm{Im}(z)||$. -/
theorem linfNorm_sub_minAbsCoord (z : GaussianInt) :
    z.linfNorm - z.minAbsCoord = |(|z.re| - |z.im|)| := by
  simp only [minAbsCoord_def, linfNorm_def, abs_eq_max_neg]; omega

/-- The $\ell_1$-norm of any Gaussian integer is nonnegative. -/
theorem l1Norm_nonneg (z : GaussianInt) : 0 ≤ z.l1Norm :=
  add_nonneg (abs_nonneg z.re) (abs_nonneg z.im)

/-- The $\ell_\infty$-norm of any Gaussian integer is nonnegative. -/
theorem linfNorm_nonneg (z : GaussianInt) : 0 ≤ z.linfNorm :=
  le_trans (abs_nonneg z.re) (le_max_left |z.re| |z.im|)

/-- The minimum absolute coordinate $m(z)$ of any Gaussian integer is nonnegative. -/
theorem minAbsCoord_nonneg (z : GaussianInt) : 0 ≤ z.minAbsCoord :=
  le_min (abs_nonneg z.re) (abs_nonneg z.im)

/-- For every Gaussian integer $z$, $|\mathrm{Re}(z)| \le \ell_\infty(z)$. -/
theorem abs_re_le_linfNorm (z : GaussianInt) : |z.re| ≤ z.linfNorm := le_max_left |z.re| |z.im|

/-- For every Gaussian integer $z$, $|\mathrm{Im}(z)| \le \ell_\infty(z)$. -/
theorem abs_im_le_linfNorm (z : GaussianInt) : |z.im| ≤ z.linfNorm := le_max_right |z.re| |z.im|

/-- For every Gaussian integer $z$, $m(z) \le \ell_\infty(z)$. -/
theorem minAbsCoord_le_linfNorm (z : GaussianInt) : z.minAbsCoord ≤ z.linfNorm :=
  le_trans (min_le_left |z.re| |z.im|) (abs_re_le_linfNorm z)

/-- For every Gaussian integer $z$, $\ell_\infty(z) \le \ell_1(z)$. -/
theorem linfNorm_le_l1Norm (z : GaussianInt) : z.linfNorm ≤ z.l1Norm := by
  have h1 := l1Norm_eq_linfNorm_add_minAbsCoord z
  have h2 := minAbsCoord_nonneg z; omega

/-- For every Gaussian integer $z$, $2 m(z) \le \ell_1(z)$. -/
theorem two_mul_minAbsCoord_le_l1Norm (z : GaussianInt) : 2 * z.minAbsCoord ≤ z.l1Norm := by
  have h1 := l1Norm_eq_linfNorm_add_minAbsCoord z
  have h2 := minAbsCoord_le_linfNorm z; omega

/-- For every Gaussian integer $z$, $\ell_1(z) \le 2 \ell_\infty(z)$. -/
theorem l1Norm_le_two_mul_linfNorm (z : GaussianInt) : z.l1Norm ≤ 2 * z.linfNorm := by
  have h1 := l1Norm_eq_linfNorm_add_minAbsCoord z
  have h2 := minAbsCoord_le_linfNorm z; omega

/-- The $\ell_\infty$-norm of a Gaussian integer vanishes if and only if the integer is $0$. -/
@[simp, grind =]
theorem linfNorm_eq_zero {z : GaussianInt} : z.linfNorm = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, linfNorm_zero]⟩
  have hre : z.re = 0 := abs_eq_zero.mp (le_antisymm (h ▸ abs_re_le_linfNorm z) (abs_nonneg z.re))
  have him : z.im = 0 := abs_eq_zero.mp (le_antisymm (h ▸ abs_im_le_linfNorm z) (abs_nonneg z.im))
  ext <;> simp [hre, him]

/-- The $\ell_1$-norm of a Gaussian integer vanishes if and only if the integer is $0$. -/
@[simp, grind =]
theorem l1Norm_eq_zero {z : GaussianInt} : z.l1Norm = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, l1Norm_zero]⟩
  have h1 := l1Norm_eq_linfNorm_add_minAbsCoord z
  have h2 := linfNorm_nonneg z; have h3 := minAbsCoord_nonneg z
  exact linfNorm_eq_zero.mp (by omega)

/-- The $\ell_\infty$-norm of $z \in \mathbb{Z}[i]$ is positive if and only if $z \ne 0$. -/
theorem linfNorm_pos {z : GaussianInt} : 0 < z.linfNorm ↔ z ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, linfNorm_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨linfNorm_nonneg z, h⟩⟩

/-- The $\ell_1$-norm of $z \in \mathbb{Z}[i]$ is positive if and only if $z \ne 0$. -/
theorem l1Norm_pos {z : GaussianInt} : 0 < z.l1Norm ↔ z ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, l1Norm_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨l1Norm_nonneg z, h⟩⟩

/-- Multiplying $z \in \mathbb{Z}[i]$ by $1 + i = \langle 1, 1 \rangle$ sends $\ell_\infty$ to
$\ell_1(z)$. -/
@[simp, grind =]
theorem linfNorm_one_add_i_mul (z : GaussianInt) :
    linfNorm ((⟨1, 1⟩ : GaussianInt) * z) = z.l1Norm := by
  simp only [linfNorm_def, l1Norm_def, re_mul, im_mul, one_mul, neg_one_mul, abs_eq_max_neg]; omega

/-- Multiplying $z \in \mathbb{Z}[i]$ by $1 + i = \langle 1, 1 \rangle$ sends $\ell_1$ to
$2 \ell_\infty(z)$. -/
@[simp, grind =]
theorem l1Norm_one_add_i_mul (z : GaussianInt) :
    l1Norm ((⟨1, 1⟩ : GaussianInt) * z) = 2 * z.linfNorm := by
  simp only [linfNorm_def, l1Norm_def, re_mul, im_mul, one_mul, neg_one_mul, abs_eq_max_neg]; omega

/-- Multiplying $z \in \mathbb{Z}[i]$ by $1 + i = \langle 1, 1 \rangle$ sends $m$ to
$\ell_\infty(z) - m(z)$. -/
@[simp, grind =]
theorem minAbsCoord_one_add_i_mul (z : GaussianInt) :
    minAbsCoord ((⟨1, 1⟩ : GaussianInt) * z) = z.linfNorm - z.minAbsCoord := by
  rw [minAbsCoord_eq_l1Norm_sub_linfNorm, l1Norm_one_add_i_mul, linfNorm_one_add_i_mul,
    l1Norm_eq_linfNorm_add_minAbsCoord]
  ring

/-- Multiplying $z \in \mathbb{Z}[i]$ by an integer cast $(c : \mathbb{Z}[i])$ scales $\ell_1(z)$
by $|c|$. -/
@[simp, grind =]
theorem l1Norm_intCast_mul (c : ℤ) (z : GaussianInt) :
    l1Norm ((c : GaussianInt) * z) = |c| * z.l1Norm := by
  simp [l1Norm_def, abs_mul, mul_add]

/-- Multiplying $z \in \mathbb{Z}[i]$ by an integer cast $(c : \mathbb{Z}[i])$ scales
$\ell_\infty(z)$ by $|c|$. -/
@[simp, grind =]
theorem linfNorm_intCast_mul (c : ℤ) (z : GaussianInt) :
    linfNorm ((c : GaussianInt) * z) = |c| * z.linfNorm := by
  simp [linfNorm_def, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg c)]

/-- Multiplying $z \in \mathbb{Z}[i]$ by an integer cast $(c : \mathbb{Z}[i])$ scales $m(z)$ by
$|c|$. -/
@[simp, grind =]
theorem minAbsCoord_intCast_mul (c : ℤ) (z : GaussianInt) :
    minAbsCoord ((c : GaussianInt) * z) = |c| * z.minAbsCoord := by
  simp [minAbsCoord_def, abs_mul, mul_min_of_nonneg _ _ (abs_nonneg c)]

/-- Subadditivity of the $\ell_1$-norm on $\mathbb{Z}[i]$. -/
theorem l1Norm_add_le (z w : GaussianInt) : l1Norm (z + w) ≤ z.l1Norm + w.l1Norm := by
  simp only [l1Norm_def, re_add, im_add]
  have hre := abs_add_le z.re w.re; have him := abs_add_le z.im w.im; omega

/-- Subadditivity of the $\ell_\infty$-norm on $\mathbb{Z}[i]$. -/
theorem linfNorm_add_le (z w : GaussianInt) : linfNorm (z + w) ≤ z.linfNorm + w.linfNorm := by
  simp only [linfNorm_def, re_add, im_add, max_le_iff]
  have hre := abs_add_le z.re w.re; have him := abs_add_le z.im w.im
  have hz1 := le_max_left |z.re| |z.im|; have hz2 := le_max_right |z.re| |z.im|
  have hw1 := le_max_left |w.re| |w.im|; have hw2 := le_max_right |w.re| |w.im|; omega

/-- For any Gaussian integer $z = x + y i \in \mathbb{Z}[i]$, $\mathrm{Nm}(z) = x^2 + y^2$. -/
theorem norm_eq_sq_add_sq (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

/-- For any Gaussian integer $z \in \mathbb{Z}[i]$, $\ell_\infty(z)^2 \le \mathrm{Nm}(z)$. -/
theorem linfNorm_sq_le_norm (z : GaussianInt) : z.linfNorm ^ 2 ≤ z.norm := by
  rw [norm_eq_sq_add_sq, linfNorm_def]
  rcases max_choice |z.re| |z.im| with h | h <;> rw [h, sq_abs]
  · have := sq_nonneg z.im; omega
  · have := sq_nonneg z.re; omega

/-- For any Gaussian integer $z \in \mathbb{Z}[i]$, $\mathrm{Nm}(z) \le 2 \ell_\infty(z)^2$. -/
theorem norm_le_two_mul_linfNorm_sq (z : GaussianInt) : z.norm ≤ 2 * z.linfNorm ^ 2 := by
  rw [norm_eq_sq_add_sq]
  have hre : z.re ^ 2 ≤ z.linfNorm ^ 2 := by
    rw [← sq_abs z.re]; exact pow_le_pow_left₀ (abs_nonneg z.re) (abs_re_le_linfNorm z) 2
  have him : z.im ^ 2 ≤ z.linfNorm ^ 2 := by
    rw [← sq_abs z.im]; exact pow_le_pow_left₀ (abs_nonneg z.im) (abs_im_le_linfNorm z) 2
  omega

/-- For any Gaussian integer $z \in \mathbb{Z}[i]$, $\mathrm{Nm}(z) \le \ell_1(z)^2$. -/
theorem norm_le_l1Norm_sq (z : GaussianInt) : z.norm ≤ z.l1Norm ^ 2 := by
  rw [norm_eq_sq_add_sq, l1Norm_def, ← sq_abs z.re, ← sq_abs z.im]
  nlinarith [abs_nonneg z.re, abs_nonneg z.im]

/-- For any Gaussian integer $z \in \mathbb{Z}[i]$, $\ell_1(z)^2 \le 2 \mathrm{Nm}(z)$. -/
theorem l1Norm_sq_le_two_mul_norm (z : GaussianInt) : z.l1Norm ^ 2 ≤ 2 * z.norm := by
  rw [norm_eq_sq_add_sq, l1Norm_def, ← sq_abs z.re, ← sq_abs z.im]
  nlinarith [sq_nonneg (|z.re| - |z.im|)]

/-! ### Units and normalizing unit alignment -/

/-- An element $u \in \mathbb{Z}[i]$ is a unit if and only if
$u \in \{1, -1, \langle 0, 1 \rangle, \langle 0, -1 \rangle\}$. -/
theorem isUnit_iff_eq {u : GaussianInt} :
    IsUnit u ↔ u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  rw [← Zsqrtd.norm_eq_one_iff' (by decide)]
  refine ⟨fun hn ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;> rfl⟩
  have hn' : u.re * u.re + u.im * u.im = 1 := by simpa [Zsqrtd.norm] using hn
  have hcoord : ∀ a b : ℤ, a * a + b * b = 1 → a = 0 ∨ a = 1 ∨ a = -1 := fun a b h ↦ by
    rcases lt_trichotomy a 0 with hlt | h0 | hgt
    · exact Or.inr (Or.inr (by nlinarith [mul_self_nonneg b]))
    · exact Or.inl h0
    · exact Or.inr (Or.inl (by nlinarith [mul_self_nonneg b]))
  rcases hcoord u.re u.im hn' with hre | hre | hre <;>
    rcases hcoord u.im u.re (by omega) with him | him | him <;>
    simp_all [Zsqrtd.ext_iff]

/-- Left multiplication by a unit preserves $\ell_1(z)$ on $\mathbb{Z}[i]$. -/
theorem l1Norm_mul_of_isUnit_left {u : GaussianInt} (hu : IsUnit u) (z : GaussianInt) :
    l1Norm (u * z) = z.l1Norm := by
  rcases isUnit_iff_eq.mp hu with rfl | rfl | rfl | rfl <;> simp [l1Norm_def, add_comm]

/-- Right multiplication by a unit preserves $\ell_1(z)$ on $\mathbb{Z}[i]$. -/
theorem l1Norm_mul_of_isUnit_right (z : GaussianInt) {u : GaussianInt} (hu : IsUnit u) :
    l1Norm (z * u) = z.l1Norm := by
  rw [mul_comm, l1Norm_mul_of_isUnit_left hu]

/-- Left multiplication by a unit preserves $\ell_\infty(z)$ on $\mathbb{Z}[i]$. -/
theorem linfNorm_mul_of_isUnit_left {u : GaussianInt} (hu : IsUnit u) (z : GaussianInt) :
    linfNorm (u * z) = z.linfNorm := by
  rcases isUnit_iff_eq.mp hu with rfl | rfl | rfl | rfl <;> simp [linfNorm_def, max_comm]

/-- Right multiplication by a unit preserves $\ell_\infty(z)$ on $\mathbb{Z}[i]$. -/
theorem linfNorm_mul_of_isUnit_right (z : GaussianInt) {u : GaussianInt} (hu : IsUnit u) :
    linfNorm (z * u) = z.linfNorm := by
  rw [mul_comm, linfNorm_mul_of_isUnit_left hu]

/-- Left multiplication by a unit preserves $m(z)$ on $\mathbb{Z}[i]$. -/
theorem minAbsCoord_mul_of_isUnit_left {u : GaussianInt} (hu : IsUnit u) (z : GaussianInt) :
    minAbsCoord (u * z) = z.minAbsCoord := by
  rcases isUnit_iff_eq.mp hu with rfl | rfl | rfl | rfl <;> simp [minAbsCoord_def, min_comm]

/-- Right multiplication by a unit preserves $m(z)$ on $\mathbb{Z}[i]$. -/
theorem minAbsCoord_mul_of_isUnit_right (z : GaussianInt) {u : GaussianInt} (hu : IsUnit u) :
    minAbsCoord (z * u) = z.minAbsCoord := by
  rw [mul_comm, minAbsCoord_mul_of_isUnit_left hu]

/-- The normalizing unit $u_z \in \{1, -1, i, -i\}$ of $z \in \mathbb{Z}[i]$ (with $u_0 = 1$),
aligning $u_z z$ to have $\mathrm{Re}(u_z z) = \ell_\infty(z)$ and, when $|x| = |y|$,
$u_z z = \ell_\infty(z)(1 + i)$. -/
def alignUnit (z : GaussianInt) : GaussianInt :=
  if z = 0 then 1
  else if |z.im| < |z.re| then if 0 < z.re then 1 else -1
  else if |z.re| < |z.im| then if 0 < z.im then ⟨0, -1⟩ else ⟨0, 1⟩
  else if 0 < z.re then if 0 < z.im then 1 else ⟨0, 1⟩
  else if 0 < z.im then ⟨0, -1⟩ else -1

/-- Definitional formula for `GaussianInt.alignUnit`. -/
theorem alignUnit_def (z : GaussianInt) :
    z.alignUnit =
      if z = 0 then 1
      else if |z.im| < |z.re| then if 0 < z.re then 1 else -1
      else if |z.re| < |z.im| then if 0 < z.im then ⟨0, -1⟩ else ⟨0, 1⟩
      else if 0 < z.re then if 0 < z.im then 1 else ⟨0, 1⟩
      else if 0 < z.im then ⟨0, -1⟩ else -1 := rfl

/-- By convention, the normalizing unit of $0 \in \mathbb{Z}[i]$ is $1$. -/
@[simp, grind =] theorem alignUnit_zero : alignUnit 0 = 1 := rfl

/-- The normalizing unit of $1 \in \mathbb{Z}[i]$ is $1$. -/
@[simp, grind =] theorem alignUnit_one : alignUnit 1 = 1 := rfl

/-- For every Gaussian integer $z$, `z.alignUnit` is a unit in $\mathbb{Z}[i]$. -/
theorem isUnit_alignUnit (z : GaussianInt) : IsUnit z.alignUnit := by
  rw [alignUnit_def]; split_ifs <;> rw [isUnit_iff_eq] <;> simp

/-- For every Gaussian integer $z$, $\mathrm{Re}(u_z z) = \ell_\infty(z)$. -/
@[grind =]
theorem re_alignUnit_mul (z : GaussianInt) : (z.alignUnit * z).re = z.linfNorm := by
  rw [alignUnit_def, linfNorm_def]
  have h1 : |z.re| = max z.re (-z.re) := abs_eq_max_neg
  have h2 : |z.im| = max z.im (-z.im) := abs_eq_max_neg
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · split_ifs <;>
      simp only [re_mul, re_one, im_one, re_neg, im_neg] <;>
      first | contradiction | omega

/-- For every Gaussian integer $z$, $|\mathrm{Im}(u_z z)| = m(z)$. -/
@[grind =]
theorem abs_im_alignUnit_mul (z : GaussianInt) : |(z.alignUnit * z).im| = z.minAbsCoord := by
  rw [alignUnit_def, minAbsCoord_def]
  have h1 : |z.re| = max z.re (-z.re) := abs_eq_max_neg
  have h2 : |z.im| = max z.im (-z.im) := abs_eq_max_neg
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · split_ifs <;>
      simp only [im_mul, re_one, im_one, re_neg, im_neg, abs_eq_max_neg] <;>
      first | contradiction | omega

/-- The sign $s(z) = \mathrm{sgn}(\mathrm{Im}(u_z z)) \in \{-1, 0, 1\}$ of the imaginary part of
the normalized Gaussian integer $u_z z$. -/
def alignImSign (z : GaussianInt) : ℤ := (z.alignUnit * z).im.sign

/-- Definitional formula for `GaussianInt.alignImSign`. -/
theorem alignImSign_def (z : GaussianInt) : z.alignImSign = (z.alignUnit * z).im.sign := rfl

/-- The aligned imaginary sign of $0 \in \mathbb{Z}[i]$ is $0$. -/
@[simp, grind =] theorem alignImSign_zero : alignImSign 0 = 0 := rfl

/-- The aligned imaginary sign of $1 \in \mathbb{Z}[i]$ is $0$. -/
@[simp, grind =] theorem alignImSign_one : alignImSign 1 = 0 := rfl

/-- For every Gaussian integer $z$, $\mathrm{Im}(u_z z) = s(z) m(z)$. -/
theorem im_alignUnit_mul_eq (z : GaussianInt) :
    (z.alignUnit * z).im = z.alignImSign * z.minAbsCoord := by
  rw [alignImSign_def, ← abs_im_alignUnit_mul, Int.sign_mul_abs]

/-- When $m(z) \ne 0$, the aligned imaginary sign $s(z)$ is either $1$ or $-1$. -/
theorem alignImSign_eq_one_or_neg_one_of_minAbsCoord_ne_zero {z : GaussianInt}
    (hm : z.minAbsCoord ≠ 0) : z.alignImSign = 1 ∨ z.alignImSign = -1 := by
  rw [alignImSign_def]
  rcases Int.sign_trichotomy (z.alignUnit * z).im with h | h | h
  · exact Or.inl h
  · exfalso
    exact hm (by rw [← abs_im_alignUnit_mul, Int.sign_eq_zero_iff_zero.mp h, abs_zero])
  · exact Or.inr h

/-- When $m(z) \ne 0$, $\langle 0, s(z) \rangle = s(z) i$ is a unit in $\mathbb{Z}[i]$. -/
theorem isUnit_i_mul_alignImSign_of_minAbsCoord_ne_zero {z : GaussianInt}
    (hm : z.minAbsCoord ≠ 0) : IsUnit (⟨0, z.alignImSign⟩ : GaussianInt) := by
  rcases alignImSign_eq_one_or_neg_one_of_minAbsCoord_ne_zero hm with h | h <;>
    rw [h, isUnit_iff_eq] <;> simp

/-- When $\ell_\infty(z) = m(z)$, the normalizing unit satisfies
$u_z z = \ell_\infty(z)(1 + i)$. -/
theorem alignUnit_mul_of_linfNorm_eq_minAbsCoord {z : GaussianInt}
    (h : z.linfNorm = z.minAbsCoord) :
    z.alignUnit * z = (z.linfNorm : GaussianInt) * ⟨1, 1⟩ := by
  have h1 : |z.re| = max z.re (-z.re) := abs_eq_max_neg
  have h2 : |z.im| = max z.im (-z.im) := abs_eq_max_neg
  have habs : |z.re| = |z.im| := by simp only [linfNorm_def, minAbsCoord_def] at h; omega
  have him : (z.alignUnit * z).im = z.linfNorm := by
    rw [alignUnit_def, linfNorm_def]
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · split_ifs <;>
        simp only [im_mul, re_one, im_one, re_neg, im_neg] <;>
        first | contradiction | omega
  ext
  · simpa using re_alignUnit_mul z
  · simpa using him

/-- When $m(z) < \ell_\infty(z)$, $u_z$ is the unique unit $u \in \mathbb{Z}[i]^\times$ satisfying
$\mathrm{Re}(u z) = \ell_\infty(z)$. -/
theorem eq_alignUnit_of_isUnit_of_re_eq {z u : GaussianInt} (hlt : z.minAbsCoord < z.linfNorm)
    (hu : IsUnit u) (hre : (u * z).re = z.linfNorm) : u = z.alignUnit := by
  have hz : z ≠ 0 := by rintro rfl; exact lt_irrefl 0 hlt
  have h1 : |z.re| = max z.re (-z.re) := abs_eq_max_neg
  have h2 : |z.im| = max z.im (-z.im) := abs_eq_max_neg
  rw [alignUnit_def]
  rw [linfNorm_def, minAbsCoord_def] at hlt
  rw [linfNorm_def] at hre
  rcases isUnit_iff_eq.mp hu with rfl | rfl | rfl | rfl <;>
    (simp only [re_mul, re_neg, one_mul, zero_mul, neg_mul, neg_neg, zero_add] at hre
     split_ifs <;> first | rfl | contradiction | omega)

/-- When $m(z) < \ell_\infty(z)$, there exists a unique unit $u \in \mathbb{Z}[i]^\times$ such
that $\mathrm{Re}(u z) = \ell_\infty(z)$. -/
theorem existsUnique_unit_re_eq_linfNorm {z : GaussianInt} (hlt : z.minAbsCoord < z.linfNorm) :
    ∃! u : GaussianInt, IsUnit u ∧ (u * z).re = z.linfNorm :=
  ⟨z.alignUnit, ⟨isUnit_alignUnit z, re_alignUnit_mul z⟩,
    fun _ ⟨hu, hre⟩ ↦ eq_alignUnit_of_isUnit_of_re_eq hlt hu hre⟩

/-- When $z \ne 0$ and $\ell_\infty(z) = m(z)$, $u_z$ is the unique Gaussian integer $u$
satisfying $u z = \ell_\infty(z)(1 + i)$. -/
theorem eq_alignUnit_of_mul_eq {z u : GaussianInt} (hz : z ≠ 0) (heq : z.linfNorm = z.minAbsCoord)
    (hmul : u * z = (z.linfNorm : GaussianInt) * ⟨1, 1⟩) : u = z.alignUnit :=
  mul_right_cancel₀ hz (hmul.trans (alignUnit_mul_of_linfNorm_eq_minAbsCoord heq).symm)

/-- When $z \ne 0$ and $\ell_\infty(z) = m(z)$, there exists a unique unit
$u \in \mathbb{Z}[i]^\times$ such that $u z = \ell_\infty(z)(1 + i)$. -/
theorem existsUnique_unit_mul_eq_linfNorm_mul_one_add_i {z : GaussianInt} (hz : z ≠ 0)
    (heq : z.linfNorm = z.minAbsCoord) :
    ∃! u : GaussianInt, IsUnit u ∧ u * z = (z.linfNorm : GaussianInt) * ⟨1, 1⟩ :=
  ⟨z.alignUnit, ⟨isUnit_alignUnit z, alignUnit_mul_of_linfNorm_eq_minAbsCoord heq⟩,
    fun _ ⟨_, hmul⟩ ↦ eq_alignUnit_of_mul_eq hz heq hmul⟩

/-- For $z = -1 + 2 i$, the normalizing unit is $u_{-1+2i} = -i = \langle 0, -1 \rangle$. -/
@[simp, grind =]
theorem alignUnit_neg_one_add_two_i : alignUnit ⟨-1, 2⟩ = ⟨0, -1⟩ := by decide

/-- For $z = 1 - i$, the normalizing unit is $u_{1-i} = i = \langle 0, 1 \rangle$. -/
@[simp, grind =]
theorem alignUnit_one_sub_i : alignUnit ⟨1, -1⟩ = ⟨0, 1⟩ := by decide

/-! ### Dyadic $2$-adic and $(1 + i)$-adic valuations -/

/-- In $\mathbb{Z}[i]$, $2^c \mid z$ if and only if $2^c \mid \mathrm{Re}(z)$ and
$2^c \mid \mathrm{Im}(z)$. -/
theorem two_pow_dvd_iff (c : ℕ) (z : GaussianInt) :
    (2 : GaussianInt) ^ c ∣ z ↔ (2 : ℤ) ^ c ∣ z.re ∧ (2 : ℤ) ^ c ∣ z.im := by
  simpa using Zsqrtd.intCast_dvd ((2 : ℤ) ^ c) z

/-- The $2$-adic valuation $v_2(z) = v_2(\gcd(\mathrm{Re}(z), \mathrm{Im}(z)))$ of a Gaussian
integer $z \in \mathbb{Z}[i]$ (taking the value $0$ at $z = 0$). -/
def twoVal (z : GaussianInt) : ℕ := (Int.gcd z.re z.im).factorization 2

/-- Definitional formula for `GaussianInt.twoVal`. -/
theorem twoVal_def (z : GaussianInt) : z.twoVal = (Int.gcd z.re z.im).factorization 2 := rfl

/-- By convention, the $2$-adic valuation of $0 \in \mathbb{Z}[i]$ is $0$. -/
@[simp, grind =] theorem twoVal_zero : twoVal 0 = 0 := by simp [twoVal_def]

/-- The $2$-adic valuation of $1 \in \mathbb{Z}[i]$ is $0$. -/
@[simp, grind =] theorem twoVal_one : twoVal 1 = 0 := by simp [twoVal_def]

/-- Negation preserves the $2$-adic valuation on $\mathbb{Z}[i]$. -/
@[simp, grind =]
theorem twoVal_neg (z : GaussianInt) : twoVal (-z) = z.twoVal := by simp [twoVal_def]

/-- Complex conjugation preserves the $2$-adic valuation on $\mathbb{Z}[i]$. -/
@[simp, grind =]
theorem twoVal_star (z : GaussianInt) : twoVal (star z) = z.twoVal := by simp [twoVal_def]

/-- For a nonzero Gaussian integer $z$ and $c \in \mathbb{N}$, $2^c \mid z$ in $\mathbb{Z}[i]$ if
and only if $c \le v_2(z)$. -/
theorem two_pow_dvd_iff_le_twoVal {z : GaussianInt} (hz : z ≠ 0) (c : ℕ) :
    (2 : GaussianInt) ^ c ∣ z ↔ c ≤ z.twoVal := by
  rw [two_pow_dvd_iff, twoVal_def]
  have hg : Int.gcd z.re z.im ≠ 0 := (Zsqrtd.gcd_eq_zero_iff z).not.mpr hz
  rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hg, Int.gcd_eq_natAbs_gcd_natAbs,
    Nat.dvd_gcd_iff]
  simp [← Int.natCast_dvd]

/-- For every Gaussian integer $z$, $2^{v_2(z)} \mid z$ in $\mathbb{Z}[i]$. -/
theorem two_pow_twoVal_dvd (z : GaussianInt) : (2 : GaussianInt) ^ z.twoVal ∣ z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact dvd_zero _
  · exact (two_pow_dvd_iff_le_twoVal hz _).mpr le_rfl

/-- For every nonzero Gaussian integer $z$, $2^{v_2(z) + 1} \nmid z$ in $\mathbb{Z}[i]$. -/
theorem not_two_pow_twoVal_add_one_dvd {z : GaussianInt} (hz : z ≠ 0) :
    ¬ (2 : GaussianInt) ^ (z.twoVal + 1) ∣ z := by
  rw [two_pow_dvd_iff_le_twoVal hz]; omega

/-- For a nonzero Gaussian integer $z$, $v_2(z) = c$ if and only if $2^c \mid z$ and
$2^{c+1} \nmid z$. -/
theorem twoVal_eq_iff {z : GaussianInt} (hz : z ≠ 0) (c : ℕ) :
    z.twoVal = c ↔ (2 : GaussianInt) ^ c ∣ z ∧ ¬ (2 : GaussianInt) ^ (c + 1) ∣ z := by
  rw [two_pow_dvd_iff_le_twoVal hz, two_pow_dvd_iff_le_twoVal hz]; omega

/-- For every Gaussian integer $z$, $2^{v_2(z)} \mid \mathrm{Re}(z)$. -/
theorem two_pow_twoVal_dvd_re (z : GaussianInt) : (2 : ℤ) ^ z.twoVal ∣ z.re :=
  ((two_pow_dvd_iff z.twoVal z).mp (two_pow_twoVal_dvd z)).1

/-- For every Gaussian integer $z$, $2^{v_2(z)} \mid \mathrm{Im}(z)$. -/
theorem two_pow_twoVal_dvd_im (z : GaussianInt) : (2 : ℤ) ^ z.twoVal ∣ z.im :=
  ((two_pow_dvd_iff z.twoVal z).mp (two_pow_twoVal_dvd z)).2

/-- For every Gaussian integer $z$, $2^{v_2(z)} \mid \ell_\infty(z)$. -/
theorem two_pow_twoVal_dvd_linfNorm (z : GaussianInt) : (2 : ℤ) ^ z.twoVal ∣ z.linfNorm := by
  rw [linfNorm_def]
  rcases max_choice |z.re| |z.im| with h | h <;> rw [h, dvd_abs]
  · exact two_pow_twoVal_dvd_re z
  · exact two_pow_twoVal_dvd_im z

/-- For every Gaussian integer $z$, $2^{v_2(z)} \mid m(z)$. -/
theorem two_pow_twoVal_dvd_minAbsCoord (z : GaussianInt) : (2 : ℤ) ^ z.twoVal ∣ z.minAbsCoord := by
  rw [minAbsCoord_def]
  rcases min_choice |z.re| |z.im| with h | h <;> rw [h, dvd_abs]
  · exact two_pow_twoVal_dvd_re z
  · exact two_pow_twoVal_dvd_im z

/-- For every Gaussian integer $z$, $2^{v_2(z)} \mid \ell_1(z)$. -/
theorem two_pow_twoVal_dvd_l1Norm (z : GaussianInt) : (2 : ℤ) ^ z.twoVal ∣ z.l1Norm :=
  dvd_add ((dvd_abs _ _).mpr (two_pow_twoVal_dvd_re z))
    ((dvd_abs _ _).mpr (two_pow_twoVal_dvd_im z))

/-- For every nonzero Gaussian integer $z$, $2^{v_2(z)} \le \ell_\infty(z)$. -/
theorem two_pow_twoVal_le_linfNorm {z : GaussianInt} (hz : z ≠ 0) :
    (2 : ℤ) ^ z.twoVal ≤ z.linfNorm :=
  Int.le_of_dvd (linfNorm_pos.mpr hz) (two_pow_twoVal_dvd_linfNorm z)

/-- Left multiplication by a unit preserves $v_2(z)$ on $\mathbb{Z}[i]$. -/
theorem twoVal_mul_of_isUnit_left {u : GaussianInt} (hu : IsUnit u) (z : GaussianInt) :
    twoVal (u * z) = z.twoVal := by
  rcases isUnit_iff_eq.mp hu with rfl | rfl | rfl | rfl <;>
    simp [twoVal_def, Int.gcd_eq_natAbs_gcd_natAbs, Nat.gcd_comm]

/-- Right multiplication by a unit preserves $v_2(z)$ on $\mathbb{Z}[i]$. -/
theorem twoVal_mul_of_isUnit_right (z : GaussianInt) {u : GaussianInt} (hu : IsUnit u) :
    twoVal (z * u) = z.twoVal := by
  rw [mul_comm, twoVal_mul_of_isUnit_left hu]

/-- Ultrametric equality for `GaussianInt.twoVal` under addition: if $z \ne 0$ and
$v_2(z) < v_2(w)$, then $v_2(z + w) = v_2(z)$. -/
theorem twoVal_add_of_lt {z w : GaussianInt} (hz : z ≠ 0) (hzw : z.twoVal < w.twoVal) :
    twoVal (z + w) = z.twoVal := by
  have hw : w ≠ 0 := by rintro rfl; simp at hzw
  have hzw_ne : z + w ≠ 0 := fun h ↦ by
    rw [eq_neg_of_add_eq_zero_right h, twoVal_neg] at hzw; exact lt_irrefl _ hzw
  rw [twoVal_eq_iff hzw_ne]
  have hdvd_z : (2 : GaussianInt) ^ z.twoVal ∣ z := two_pow_twoVal_dvd z
  have hdvd_w : (2 : GaussianInt) ^ (z.twoVal + 1) ∣ w :=
    (two_pow_dvd_iff_le_twoVal hw (z.twoVal + 1)).mpr hzw
  have hdvd_w' : (2 : GaussianInt) ^ z.twoVal ∣ w :=
    dvd_trans (pow_dvd_pow 2 (Nat.le_succ z.twoVal)) hdvd_w
  exact ⟨dvd_add hdvd_z hdvd_w',
    fun h ↦ not_two_pow_twoVal_add_one_dvd hz ((dvd_add_left hdvd_w).mp h)⟩

/-- Ultrametric equality for `GaussianInt.twoVal` under subtraction: if $z \ne 0$ and
$v_2(z) < v_2(w)$, then $v_2(z - w) = v_2(z)$. -/
theorem twoVal_sub_of_lt {z w : GaussianInt} (hz : z ≠ 0) (hzw : z.twoVal < w.twoVal) :
    twoVal (z - w) = z.twoVal := by
  rw [sub_eq_add_neg, twoVal_add_of_lt hz (by rw [twoVal_neg]; exact hzw)]

private lemma one_add_i_sq_eq_two_i : (⟨1, 1⟩ : GaussianInt) ^ 2 = ⟨0, 1⟩ * 2 := by decide

/-- For any $k \in \mathbb{N}$ and $z \in \mathbb{Z}[i]$, $(1 + i)^{2 k} \mid z$ if and only if
$2^k \mid z$. -/
theorem one_add_i_pow_two_mul_dvd_iff (k : ℕ) (z : GaussianInt) :
    (⟨1, 1⟩ : GaussianInt) ^ (2 * k) ∣ z ↔ (2 : GaussianInt) ^ k ∣ z := by
  rw [pow_mul, one_add_i_sq_eq_two_i, mul_pow]
  exact (IsUnit.pow k (isUnit_iff_eq.mpr (by simp))).mul_left_dvd

/-- For any $k \in \mathbb{N}$ and $z \in \mathbb{Z}[i]$, $(1 + i)^{2 k + 1} \mid z$ if and only
if $2^{k + 1} \mid (1 + i) z$. -/
theorem one_add_i_pow_two_mul_add_one_dvd_iff (k : ℕ) (z : GaussianInt) :
    (⟨1, 1⟩ : GaussianInt) ^ (2 * k + 1) ∣ z ↔
      (2 : GaussianInt) ^ (k + 1) ∣ (⟨1, 1⟩ : GaussianInt) * z := by
  have hne : (⟨1, 1⟩ : GaussianInt) ≠ 0 := by decide
  rw [← mul_dvd_mul_iff_left hne, ← pow_succ', (by omega : 2 * k + 1 + 1 = 2 * (k + 1)),
    one_add_i_pow_two_mul_dvd_iff]

/-- For a nonzero Gaussian integer $z$, $v_2((1 + i) z)$ equals $v_2(z) + 1$ when
$(\mathrm{Re}(z) / 2^{v_2(z)}) + (\mathrm{Im}(z) / 2^{v_2(z)})$ is even and $v_2(z)$ otherwise. -/
theorem twoVal_one_add_i_mul {z : GaussianInt} (hz : z ≠ 0) :
    twoVal ((⟨1, 1⟩ : GaussianInt) * z) =
      z.twoVal + if Even (z.re / 2 ^ z.twoVal + z.im / 2 ^ z.twoVal) then 1 else 0 := by
  have hz' : (⟨1, 1⟩ : GaussianInt) * z ≠ 0 := mul_ne_zero (by decide) hz
  set j := z.twoVal
  set x' := z.re / (2 : ℤ) ^ j
  set y' := z.im / (2 : ℤ) ^ j
  have hx : z.re = (2 : ℤ) ^ j * x' := (Int.mul_ediv_cancel' (two_pow_twoVal_dvd_re z)).symm
  have hy : z.im = (2 : ℤ) ^ j * y' := (Int.mul_ediv_cancel' (two_pow_twoVal_dvd_im z)).symm
  have hp : (2 : ℤ) ^ j ≠ 0 := pow_ne_zero j (by decide)
  have hnot_both : ¬ ((2 : ℤ) ∣ x' ∧ (2 : ℤ) ∣ y') := by
    have hndvd := not_two_pow_twoVal_add_one_dvd hz
    rwa [two_pow_dvd_iff, hx, hy, pow_succ, mul_dvd_mul_iff_left hp, mul_dvd_mul_iff_left hp]
      at hndvd
  have hre_mul : ((⟨1, 1⟩ : GaussianInt) * z).re = (2 : ℤ) ^ j * (x' - y') := by
    rw [show ((⟨1, 1⟩ : GaussianInt) * z).re = z.re - z.im by simp [sub_eq_add_neg], hx, hy]; ring
  have him_mul : ((⟨1, 1⟩ : GaussianInt) * z).im = (2 : ℤ) ^ j * (x' + y') := by
    rw [show ((⟨1, 1⟩ : GaussianInt) * z).im = z.re + z.im by simp [add_comm], hx, hy]; ring
  rw [twoVal_eq_iff hz']
  split_ifs with hev
  · obtain ⟨k, hk⟩ := hev
    refine ⟨?_, ?_⟩
    · rw [two_pow_dvd_iff, hre_mul, him_mul, pow_succ,
        mul_dvd_mul_iff_left hp, mul_dvd_mul_iff_left hp]
      exact ⟨⟨k - y', by omega⟩, ⟨k, by omega⟩⟩
    · rw [two_pow_dvd_iff, hre_mul, him_mul, (by omega : j + 1 + 1 = j + 2), pow_add,
        mul_dvd_mul_iff_left hp, mul_dvd_mul_iff_left hp]
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact hnot_both ⟨⟨a + b, by omega⟩, ⟨b - a, by omega⟩⟩
  · rw [add_zero]
    refine ⟨?_, ?_⟩
    · rw [two_pow_dvd_iff, hre_mul, him_mul]
      exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
    · rw [two_pow_dvd_iff, him_mul, pow_succ, mul_dvd_mul_iff_left hp]
      rintro ⟨_, ⟨b, hb⟩⟩
      exact hev ⟨b, by omega⟩

/-- The $(1 + i)$-adic valuation $v_{1+i}(z)$ of a Gaussian integer $z \in \mathbb{Z}[i]$
(taking the value $0$ at $z = 0$). -/
def onePlusIVal (z : GaussianInt) : ℕ :=
  if z = 0 then 0
  else 2 * z.twoVal + if Even (z.re / 2 ^ z.twoVal + z.im / 2 ^ z.twoVal) then 1 else 0

/-- Definitional formula for `GaussianInt.onePlusIVal`. -/
theorem onePlusIVal_def (z : GaussianInt) :
    z.onePlusIVal =
      if z = 0 then 0
      else 2 * z.twoVal + if Even (z.re / 2 ^ z.twoVal + z.im / 2 ^ z.twoVal) then 1 else 0 := rfl

/-- By convention, the $(1 + i)$-adic valuation of $0 \in \mathbb{Z}[i]$ is $0$. -/
@[simp, grind =] theorem onePlusIVal_zero : onePlusIVal 0 = 0 := rfl

/-- The $(1 + i)$-adic valuation of $1 \in \mathbb{Z}[i]$ is $0$. -/
@[simp, grind =]
theorem onePlusIVal_one : onePlusIVal 1 = 0 := by rw [onePlusIVal_def, twoVal_one]; decide

/-- For any nonzero Gaussian integer $z \in \mathbb{Z}[i]$,
$v_{1+i}(z) = v_2(z) + v_2((1 + i) z)$. -/
theorem onePlusIVal_eq_twoVal_add_twoVal_mul {z : GaussianInt} (hz : z ≠ 0) :
    z.onePlusIVal = z.twoVal + twoVal ((⟨1, 1⟩ : GaussianInt) * z) := by
  rw [onePlusIVal_def, twoVal_one_add_i_mul hz]
  split_ifs <;> first | contradiction | omega

/-- Left multiplication by a unit preserves $v_{1+i}(z)$ on $\mathbb{Z}[i]$. -/
theorem onePlusIVal_mul_of_isUnit_left {u : GaussianInt} (hu : IsUnit u) (z : GaussianInt) :
    onePlusIVal (u * z) = z.onePlusIVal := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have huz : u * z ≠ 0 := mul_ne_zero hu.ne_zero hz
    rw [onePlusIVal_eq_twoVal_add_twoVal_mul huz, onePlusIVal_eq_twoVal_add_twoVal_mul hz,
      twoVal_mul_of_isUnit_left hu,
      show (⟨1, 1⟩ : GaussianInt) * (u * z) = u * (⟨1, 1⟩ * z) by ring,
      twoVal_mul_of_isUnit_left hu]

/-- Right multiplication by a unit preserves $v_{1+i}(z)$ on $\mathbb{Z}[i]$. -/
theorem onePlusIVal_mul_of_isUnit_right (z : GaussianInt) {u : GaussianInt} (hu : IsUnit u) :
    onePlusIVal (z * u) = z.onePlusIVal := by
  rw [mul_comm, onePlusIVal_mul_of_isUnit_left hu]

/-- Negation preserves the $(1 + i)$-adic valuation on $\mathbb{Z}[i]$. -/
@[simp, grind =]
theorem onePlusIVal_neg (z : GaussianInt) : onePlusIVal (-z) = z.onePlusIVal := by
  simpa only [neg_one_mul] using onePlusIVal_mul_of_isUnit_left isUnit_one.neg z

/-- Complex conjugation preserves the $(1 + i)$-adic valuation on $\mathbb{Z}[i]$. -/
@[simp, grind =]
theorem onePlusIVal_star (z : GaussianInt) : onePlusIVal (star z) = z.onePlusIVal := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hsz : star z ≠ 0 := star_ne_zero.mpr hz
    rw [onePlusIVal_eq_twoVal_add_twoVal_mul hsz, onePlusIVal_eq_twoVal_add_twoVal_mul hz,
      twoVal_star]
    have hconj : (⟨1, 1⟩ : GaussianInt) * star z = ⟨0, 1⟩ * star ((⟨1, 1⟩ : GaussianInt) * z) := by
      ext <;> simp [add_comm]
    rw [hconj, twoVal_mul_of_isUnit_left (isUnit_iff_eq.mpr (by simp)), twoVal_star]

/-- For every Gaussian integer $z$, $v_2(z) = \lfloor v_{1+i}(z) / 2 \rfloor$. -/
theorem twoVal_eq_onePlusIVal_div_two (z : GaussianInt) :
    z.twoVal = z.onePlusIVal / 2 := by
  rw [onePlusIVal_def]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · split_ifs <;> first | contradiction | omega

/-- For a nonzero Gaussian integer $z$ and $k \in \mathbb{N}$, $(1 + i)^k \mid z$ in $\mathbb{Z}[i]$
if and only if $k \le v_{1+i}(z)$. -/
theorem one_add_i_pow_dvd_iff_le_onePlusIVal {z : GaussianInt} (hz : z ≠ 0) (k : ℕ) :
    (⟨1, 1⟩ : GaussianInt) ^ k ∣ z ↔ k ≤ z.onePlusIVal := by
  have hz' : (⟨1, 1⟩ : GaussianInt) * z ≠ 0 := mul_ne_zero (by decide) hz
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [one_add_i_pow_two_mul_dvd_iff, two_pow_dvd_iff_le_twoVal hz, onePlusIVal_def]
    split_ifs <;> first | contradiction | omega
  · rw [one_add_i_pow_two_mul_add_one_dvd_iff, two_pow_dvd_iff_le_twoVal hz',
      twoVal_one_add_i_mul hz, onePlusIVal_def]
    split_ifs <;> omega

/-- For every Gaussian integer $z$, $(1 + i)^{v_{1+i}(z)} \mid z$ in $\mathbb{Z}[i]$. -/
theorem one_add_i_pow_onePlusIVal_dvd (z : GaussianInt) :
    (⟨1, 1⟩ : GaussianInt) ^ z.onePlusIVal ∣ z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact dvd_zero _
  · exact (one_add_i_pow_dvd_iff_le_onePlusIVal hz _).mpr le_rfl

/-- For every nonzero Gaussian integer $z$, $(1 + i)^{v_{1+i}(z) + 1} \nmid z$. -/
theorem not_one_add_i_pow_onePlusIVal_add_one_dvd {z : GaussianInt} (hz : z ≠ 0) :
    ¬ (⟨1, 1⟩ : GaussianInt) ^ (z.onePlusIVal + 1) ∣ z := by
  rw [one_add_i_pow_dvd_iff_le_onePlusIVal hz]; omega

/-- Multiplying a nonzero Gaussian integer $z$ by $1 + i = \langle 1, 1 \rangle$ increments
$v_{1+i}(z)$ by $1$. -/
theorem onePlusIVal_one_add_i_mul {z : GaussianInt} (hz : z ≠ 0) :
    onePlusIVal ((⟨1, 1⟩ : GaussianInt) * z) = z.onePlusIVal + 1 := by
  have hne : (⟨1, 1⟩ : GaussianInt) ≠ 0 := by decide
  have hz' : (⟨1, 1⟩ : GaussianInt) * z ≠ 0 := mul_ne_zero hne hz
  have hle : z.onePlusIVal + 1 ≤ onePlusIVal ((⟨1, 1⟩ : GaussianInt) * z) := by
    rw [← one_add_i_pow_dvd_iff_le_onePlusIVal hz', pow_succ', mul_dvd_mul_iff_left hne]
    exact one_add_i_pow_onePlusIVal_dvd z
  have hlt : ¬ (z.onePlusIVal + 1 + 1 ≤ onePlusIVal ((⟨1, 1⟩ : GaussianInt) * z)) := by
    rw [← one_add_i_pow_dvd_iff_le_onePlusIVal hz', pow_succ', mul_dvd_mul_iff_left hne]
    exact not_one_add_i_pow_onePlusIVal_add_one_dvd hz
  omega

/-- In $\mathbb{Z}[i]$, $(1 + i) \mid z$ if and only if $\mathrm{Re}(z) + \mathrm{Im}(z)$ is
even. -/
theorem one_add_i_dvd_iff_even_add (z : GaussianInt) :
    (⟨1, 1⟩ : GaussianInt) ∣ z ↔ Even (z.re + z.im) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩; refine ⟨w.re, ?_⟩
    simp only [re_mul, im_mul, one_mul, neg_one_mul]; ring
  · rintro ⟨k, hk⟩; refine ⟨⟨k, z.im - k⟩, ?_⟩
    ext <;> simp; omega

/-- For any Gaussian integer $z$, $(1 + i) \nmid z$ if and only if $\mathrm{Nm}(z)$ is odd. -/
theorem not_one_add_i_dvd_iff_odd_norm (z : GaussianInt) :
    ¬ (⟨1, 1⟩ : GaussianInt) ∣ z ↔ Odd z.norm := by
  rw [one_add_i_dvd_iff_even_add, ← Int.not_even_iff_odd]
  have hnorm : z.norm = z.re * z.re + z.im * z.im := by simp [Zsqrtd.norm]
  rw [hnorm, Int.even_add, Int.even_add, Int.even_mul, Int.even_mul]; tauto

/-- Additivity of `GaussianInt.onePlusIVal` on nonzero products: for $z \ne 0$ and $w \ne 0$,
$v_{1+i}(z w) = v_{1+i}(z) + v_{1+i}(w)$. -/
theorem onePlusIVal_mul {z w : GaussianInt} (hz : z ≠ 0) (hw : w ≠ 0) :
    onePlusIVal (z * w) = z.onePlusIVal + w.onePlusIVal := by
  have hzw : z * w ≠ 0 := mul_ne_zero hz hw
  have hpi : (⟨1, 1⟩ : GaussianInt) ≠ 0 := by decide
  obtain ⟨z₀, hz₀⟩ := one_add_i_pow_onePlusIVal_dvd z
  obtain ⟨w₀, hw₀⟩ := one_add_i_pow_onePlusIVal_dvd w
  have hz₀_ndvd : ¬ (⟨1, 1⟩ : GaussianInt) ∣ z₀ := fun ⟨u, hu⟩ ↦
    not_one_add_i_pow_onePlusIVal_add_one_dvd hz ⟨u, by rw [pow_succ, mul_assoc, ← hu]; exact hz₀⟩
  have hw₀_ndvd : ¬ (⟨1, 1⟩ : GaussianInt) ∣ w₀ := fun ⟨v, hv⟩ ↦
    not_one_add_i_pow_onePlusIVal_add_one_dvd hw ⟨v, by rw [pow_succ, mul_assoc, ← hv]; exact hw₀⟩
  have hzw₀_ndvd : ¬ (⟨1, 1⟩ : GaussianInt) ∣ z₀ * w₀ := by
    rw [not_one_add_i_dvd_iff_odd_norm, Zsqrtd.norm_mul]
    exact ((not_one_add_i_dvd_iff_odd_norm z₀).mp hz₀_ndvd).mul
      ((not_one_add_i_dvd_iff_odd_norm w₀).mp hw₀_ndvd)
  have hprod : z * w = (⟨1, 1⟩ : GaussianInt) ^ (z.onePlusIVal + w.onePlusIVal) * (z₀ * w₀) := by
    conv_lhs => rw [hz₀, hw₀]
    rw [pow_add]; ring
  have hle : z.onePlusIVal + w.onePlusIVal ≤ onePlusIVal (z * w) :=
    (one_add_i_pow_dvd_iff_le_onePlusIVal hzw _).mp ⟨z₀ * w₀, hprod⟩
  have hlt : ¬ (z.onePlusIVal + w.onePlusIVal + 1 ≤ onePlusIVal (z * w)) := by
    rw [← one_add_i_pow_dvd_iff_le_onePlusIVal hzw, pow_succ, hprod,
      mul_dvd_mul_iff_left (pow_ne_zero _ hpi)]
    exact hzw₀_ndvd
  omega

/-- For a nonzero Gaussian integer $z$, $2 \le v_{1+i}(z)$ if and only if $2 \mid z$. -/
theorem two_le_onePlusIVal_iff_two_dvd {z : GaussianInt} (hz : z ≠ 0) :
    2 ≤ z.onePlusIVal ↔ (2 : GaussianInt) ∣ z := by
  simpa using (one_add_i_pow_dvd_iff_le_onePlusIVal hz 2).symm.trans
    (one_add_i_pow_two_mul_dvd_iff 1 z)

/-- For a nonzero Gaussian integer $z$, $2 \le v_{1+i}(z)$ if and only if $\mathrm{Re}(z)$ and
$\mathrm{Im}(z)$ are both even. -/
theorem two_le_onePlusIVal_iff_even_re_and_even_im {z : GaussianInt} (hz : z ≠ 0) :
    2 ≤ z.onePlusIVal ↔ Even z.re ∧ Even z.im := by
  simpa [even_iff_two_dvd] using
    (two_le_onePlusIVal_iff_two_dvd hz).trans (Zsqrtd.intCast_dvd 2 z)

/-- For a nonzero Gaussian integer $z$, $v_{1+i}(z) = 1$ if and only if $\mathrm{Re}(z)$ and
$\mathrm{Im}(z)$ are both odd. -/
theorem onePlusIVal_eq_one_iff_odd_re_and_odd_im {z : GaussianInt} (hz : z ≠ 0) :
    z.onePlusIVal = 1 ↔ Odd z.re ∧ Odd z.im := by
  have h1 : z.onePlusIVal = 1 ↔ 1 ≤ z.onePlusIVal ∧ ¬ (2 ≤ z.onePlusIVal) := by omega
  rw [h1, ← one_add_i_pow_dvd_iff_le_onePlusIVal hz 1, pow_one, one_add_i_dvd_iff_even_add,
    two_le_onePlusIVal_iff_even_re_and_even_im hz, Int.even_add, ← Int.not_even_iff_odd,
    ← Int.not_even_iff_odd]
  tauto

/-- For a nonzero Gaussian integer $z$, $v_{1+i}(z) = 1$ if and only if $2 \mid (z - (1 + i))$. -/
theorem onePlusIVal_eq_one_iff_two_dvd_sub_one_add_i {z : GaussianInt} (hz : z ≠ 0) :
    z.onePlusIVal = 1 ↔ (2 : GaussianInt) ∣ (z - ⟨1, 1⟩) := by
  rw [onePlusIVal_eq_one_iff_odd_re_and_odd_im hz, ← Int.cast_two, Zsqrtd.intCast_dvd,
    ← even_iff_two_dvd, ← even_iff_two_dvd]
  simp only [re_sub, im_sub, Int.even_sub, Int.not_even_one, iff_false, Int.not_even_iff_odd]

/-- For a Gaussian integer $z \notin \{0, 1 + i\}$, $v_{1+i}(z) = 1$ if and only if
$2 \le v_{1+i}(z - (1 + i))$. -/
theorem onePlusIVal_eq_one_iff_two_le_onePlusIVal_sub_one_add_i {z : GaussianInt} (hz : z ≠ 0)
    (hz1 : z ≠ ⟨1, 1⟩) : z.onePlusIVal = 1 ↔ 2 ≤ onePlusIVal (z - ⟨1, 1⟩) := by
  rw [onePlusIVal_eq_one_iff_two_dvd_sub_one_add_i hz,
    two_le_onePlusIVal_iff_two_dvd (sub_ne_zero.mpr hz1)]

/-- For a nonzero Gaussian integer $z$, $v_{1+i}(z) = 0$ if and only if $(1 + i) \nmid z$. -/
theorem onePlusIVal_eq_zero_iff_not_one_add_i_dvd {z : GaussianInt} (hz : z ≠ 0) :
    z.onePlusIVal = 0 ↔ ¬ (⟨1, 1⟩ : GaussianInt) ∣ z := by
  rw [← pow_one (⟨1, 1⟩ : GaussianInt), one_add_i_pow_dvd_iff_le_onePlusIVal hz 1]; omega

/-- For a nonzero Gaussian integer $z$, $v_{1+i}(z) = 0$ if and only if $\mathrm{Re}(z)$ and
$\mathrm{Im}(z)$ have opposite parities. -/
theorem onePlusIVal_eq_zero_iff_even_re_iff_odd_im {z : GaussianInt} (hz : z ≠ 0) :
    z.onePlusIVal = 0 ↔ (Even z.re ↔ Odd z.im) := by
  rw [onePlusIVal_eq_zero_iff_not_one_add_i_dvd hz, one_add_i_dvd_iff_even_add,
    Int.even_add, ← Int.not_odd_iff_even (n := z.im)]
  tauto

/-- For a nonzero Gaussian integer $z$, $v_{1+i}(z) = 0$ if and only if $\ell_1(z)$ is odd. -/
theorem onePlusIVal_eq_zero_iff_odd_l1Norm {z : GaussianInt} (hz : z ≠ 0) :
    z.onePlusIVal = 0 ↔ Odd z.l1Norm := by
  rw [onePlusIVal_eq_zero_iff_not_one_add_i_dvd hz, one_add_i_dvd_iff_even_add,
    ← Int.not_even_iff_odd, l1Norm_def, Int.even_add, Int.even_add, even_abs, even_abs]

/-- For a nonzero Gaussian integer $z$, $v_{1+i}(z) = 0$ if and only if $\ell_\infty(z) - m(z)$ is
odd. -/
theorem onePlusIVal_eq_zero_iff_odd_linfNorm_sub_minAbsCoord {z : GaussianInt} (hz : z ≠ 0) :
    z.onePlusIVal = 0 ↔ Odd (z.linfNorm - z.minAbsCoord) := by
  rw [onePlusIVal_eq_zero_iff_odd_l1Norm hz, ← Int.not_even_iff_odd, ← Int.not_even_iff_odd,
    l1Norm_eq_linfNorm_add_minAbsCoord, Int.even_add, Int.even_sub]

/-- For a nonzero Gaussian integer $z$, $v_{1+i}(z) = 0$ if and only if $\mathrm{Nm}(z)$ is odd. -/
theorem onePlusIVal_eq_zero_iff_odd_norm {z : GaussianInt} (hz : z ≠ 0) :
    z.onePlusIVal = 0 ↔ Odd z.norm := by
  rw [onePlusIVal_eq_zero_iff_not_one_add_i_dvd hz, not_one_add_i_dvd_iff_odd_norm]

end GaussianInt
