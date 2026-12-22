module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Pell
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Signed Pell Equations, Fundamental Units, and Archimedean Bounds

This module formalizes the signed Pell equation $x^2 - d y^2 = \pm 1$ for nonsquare integers
$d \ge 2$, its bridge to the unit group of $\mathbb{Z}[\sqrt{d}]$, the canonical minimal positive
signed Pell solution and real quadratic fundamental unit, the complete power parameterization of
positive integer solutions, and Binet-type closed forms with archimedean deviation and golden-ratio
comparison bounds.

## Main declarations

- `Pell.IsSignedPellSolution`, `Zsqrtd.isUnit_iff_isSignedPellSolution`: solutions
  $(x, y) \in \mathbb{Z}^2$ to $x^2 - d y^2 = \pm 1$ and characterization of units in
  $\mathbb{Z}[\sqrt{d}]$.
- `Pell.ExistsPosSignedPellNat`, `Pell.fundX`, `Pell.fundY`, `Pell.fundSign`, `Pell.fundZsqrtd`,
  `Pell.fundUnit`, `Pell.fundConj`: minimal positive signed Pell solution $(x_1, y_1)$, norm sign
  $\varepsilon$, element $z_1 \in \mathbb{Z}[\sqrt{d}]$, fundamental unit $\delta$, and $\eta$.
- `Pell.pellX`, `Pell.pellY`, `Pell.isSignedPellSolution_pos_iff_exists_pell`,
  `Pell.isFundamental_fund_of_fundSign_eq_one`,
  `Pell.isFundamental_pell_two_of_fundSign_eq_neg_one`: $k$-th nonnegative signed Pell solution
  $(x_k, y_k) = (\mathrm{re}(z_1^k), \mathrm{im}(z_1^k))$, complete parameterization of positive
  signed Pell solutions, and exact bridge to `Pell.IsFundamental`.
- `Pell.abs_two_mul_pellX_sub_fundUnit_pow`, `Pell.fundUnit_pow_pred_le_two_mul_pellX`,
  `Pell.one_add_sqrt_two_le_fundUnit`, `Pell.goldenRatio_rpow_three_halves_lt_fundUnit`,
  `Pell.fundUnit_pow_div_goldenRatio_sq_le_pellX`, `Pell.pellX_lt_fundUnit_pow_div_goldenRatio`:
  archimedean deviation identities, exponential bounds, and golden-ratio comparison bounds.

## References

* Daniel Gandolfo, Michel Rouleux, *Generalized Pell-Fermat equations and Pascal triangle*,
  arXiv:2202.03387 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Pell

/-- An integer pair $(x, y) \in \mathbb{Z}^2$ solves $x^2 - d y^2 = \pm 1$ for $d \in \mathbb{Z}$
if $x^2 - d y^2 = 1$ or $x^2 - d y^2 = -1$. -/
def IsSignedPellSolution (d x y : ℤ) : Prop := x ^ 2 - d * y ^ 2 = 1 ∨ x ^ 2 - d * y ^ 2 = -1

/-- Decidability of `Pell.IsSignedPellSolution` on $\mathbb{Z}$. -/
instance instDecidableIsSignedPellSolution (d x y : ℤ) : Decidable (IsSignedPellSolution d x y) :=
  inferInstanceAs (Decidable (x ^ 2 - d * y ^ 2 = 1 ∨ x ^ 2 - d * y ^ 2 = -1))

/-- Characterizing equivalence for `Pell.IsSignedPellSolution`. -/
@[simp, grind =]
lemma isSignedPellSolution_iff {d x y : ℤ} :
    IsSignedPellSolution d x y ↔ x ^ 2 - d * y ^ 2 = 1 ∨ x ^ 2 - d * y ^ 2 = -1 := Iff.rfl

/-- Positive witness for `Pell.IsSignedPellSolution`: $(3, 2)$ solves $x^2 - 2 y^2 = 1$. -/
lemma exists_isSignedPellSolution : ∃ d x y : ℤ, x ≠ y ∧ IsSignedPellSolution d x y :=
  ⟨2, 3, 2, by decide, by rw [isSignedPellSolution_iff]; decide⟩

/-- Negative witness for `Pell.IsSignedPellSolution`: $(2, 1)$ fails $x^2 - 2 y^2 = \pm 1$. -/
lemma exists_not_isSignedPellSolution : ∃ d x y : ℤ, ¬ IsSignedPellSolution d x y :=
  ⟨2, 2, 1, by rw [isSignedPellSolution_iff]; decide⟩

/-- For every integer $d$, $(1, 0)$ solves $x^2 - d y^2 = \pm 1$. -/
lemma isSignedPellSolution_zero_right (d : ℤ) : IsSignedPellSolution d 1 0 := by simp

/-- Negating the $x$-coordinate preserves `Pell.IsSignedPellSolution`. -/
lemma IsSignedPellSolution.neg_left {d x y : ℤ} (h : IsSignedPellSolution d x y) :
    IsSignedPellSolution d (-x) y := by simpa [isSignedPellSolution_iff] using h

/-- Negating the $y$-coordinate preserves `Pell.IsSignedPellSolution`. -/
lemma IsSignedPellSolution.neg_right {d x y : ℤ} (h : IsSignedPellSolution d x y) :
    IsSignedPellSolution d x (-y) := by simpa [isSignedPellSolution_iff] using h

/-- Taking absolute values of both coordinates preserves `Pell.IsSignedPellSolution`. -/
lemma IsSignedPellSolution.abs {d x y : ℤ} (h : IsSignedPellSolution d x y) :
    IsSignedPellSolution d |x| |y| := by simpa [isSignedPellSolution_iff, sq_abs] using h

/-- Every $a \in \mathrm{Pell.Solution₁}(d)$ satisfies `Pell.IsSignedPellSolution`. -/
lemma Solution₁.isSignedPellSolution {d : ℤ} (a : Solution₁ d) :
    IsSignedPellSolution d a.x a.y := Or.inl a.prop

/-- Squaring $(x, y)$ in $\mathbb{Z}[\sqrt{d}]$ yields a solution to $X^2 - d Y^2 = 1$. -/
lemma IsSignedPellSolution.sq_eq_one {d x y : ℤ} (h : IsSignedPellSolution d x y) :
    (x ^ 2 + d * y ^ 2) ^ 2 - d * (2 * x * y) ^ 2 = 1 := by
  have h1 : (x ^ 2 + d * y ^ 2) ^ 2 - d * (2 * x * y) ^ 2 = (x ^ 2 - d * y ^ 2) ^ 2 := by ring
  rcases h with h | h <;> rw [h1, h] <;> norm_num

/-- Multiplicative closure of `Pell.IsSignedPellSolution` under $\mathbb{Z}[\sqrt{d}]$-product. -/
lemma IsSignedPellSolution.mul {d x₁ y₁ x₂ y₂ : ℤ}
    (h₁ : IsSignedPellSolution d x₁ y₁) (h₂ : IsSignedPellSolution d x₂ y₂) :
    IsSignedPellSolution d (x₁ * x₂ + d * y₁ * y₂) (x₁ * y₂ + y₁ * x₂) := by
  rw [isSignedPellSolution_iff]
  have hid : (x₁ * x₂ + d * y₁ * y₂) ^ 2 - d * (x₁ * y₂ + y₁ * x₂) ^ 2 =
      (x₁ ^ 2 - d * y₁ ^ 2) * (x₂ ^ 2 - d * y₂ ^ 2) := by ring
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [hid, h₁, h₂] <;> simp

end Pell

namespace Zsqrtd

/-- An element $z \in \mathbb{Z}[\sqrt{d}]$ is a unit iff $(z_{\mathrm{re}}, z_{\mathrm{im}})$
solves the signed Pell equation $x^2 - d y^2 = \pm 1$. -/
@[simp, grind =]
theorem isUnit_iff_isSignedPellSolution {d : ℤ} {z : ℤ√d} :
    IsUnit z ↔ Pell.IsSignedPellSolution d z.re z.im := by
  rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff, Zsqrtd.norm_def, Pell.isSignedPellSolution_iff]
  rw [show z.re * z.re - d * z.im * z.im = z.re ^ 2 - d * z.im ^ 2 by ring]

end Zsqrtd

namespace Pell

/-- Signed Pell solutions for $d > 0$ with $x + y \sqrt{d} > 1$ satisfy $|x - y \sqrt{d}| < 1$. -/
lemma IsSignedPellSolution.abs_sub_mul_sqrt_lt_one {d x y : ℤ} (hd : 0 < d)
    (hsol : IsSignedPellSolution d x y) (hgt : 1 < (x : ℝ) + (y : ℝ) * Real.sqrt d) :
    |(x : ℝ) - (y : ℝ) * Real.sqrt d| < 1 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hnorm : ((x : ℝ) + (y : ℝ) * Real.sqrt d) * ((x : ℝ) - (y : ℝ) * Real.sqrt d) =
      (x ^ 2 - d * y ^ 2 : ℤ) := by push_cast; nlinarith [Real.sq_sqrt hd_pos.le]
  have hprod : |((x : ℝ) + (y : ℝ) * Real.sqrt d) * ((x : ℝ) - (y : ℝ) * Real.sqrt d)| = 1 := by
    rcases hsol with h1 | h1 <;> rw [hnorm, h1] <;> norm_num
  rw [abs_mul, abs_of_pos (by linarith)] at hprod
  nlinarith [abs_nonneg ((x : ℝ) - (y : ℝ) * Real.sqrt d)]

/-- Any signed Pell solution for $d > 0$ with $x + y \sqrt{d} > 1$ has $x \ge 1$. -/
lemma IsSignedPellSolution.x_pos_of_add_sqrt_gt_one {d x y : ℤ} (hd : 0 < d)
    (hsol : IsSignedPellSolution d x y) (hgt : 1 < (x : ℝ) + (y : ℝ) * Real.sqrt d) : 1 ≤ x := by
  have hx_int : 0 < x := by
    exact_mod_cast (by linarith [(abs_lt.mp (hsol.abs_sub_mul_sqrt_lt_one hd hgt)).1] : (0 : ℝ) < x)
  omega

/-- Any signed Pell solution for $d > 0$ with $x + y \sqrt{d} > 1$ has $y \ge 1$. -/
lemma IsSignedPellSolution.y_pos_of_add_sqrt_gt_one {d x y : ℤ} (hd : 0 < d)
    (hsol : IsSignedPellSolution d x y) (hgt : 1 < (x : ℝ) + (y : ℝ) * Real.sqrt d) : 1 ≤ y := by
  have hy_sqrt : 0 < (y : ℝ) * Real.sqrt d := by
    linarith [(abs_lt.mp (hsol.abs_sub_mul_sqrt_lt_one hd hgt)).2]
  have hy_int : 0 < y := by exact_mod_cast pos_of_mul_pos_left hy_sqrt (Real.sqrt_nonneg _)
  omega

/-- Order equivalence $x_1 \le x_2 \iff y_1 \le y_2$ for positive solutions ($d \ge 2$). -/
lemma IsSignedPellSolution.x_le_iff_y_le {d x₁ y₁ x₂ y₂ : ℤ} (hd : 2 ≤ d)
    (h₁ : IsSignedPellSolution d x₁ y₁) (h₂ : IsSignedPellSolution d x₂ y₂)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) : x₁ ≤ x₂ ↔ y₁ ≤ y₂ := by
  have hdiff : (x₂ ^ 2 - x₁ ^ 2) - d * (y₂ ^ 2 - y₁ ^ 2) =
      (x₂ ^ 2 - d * y₂ ^ 2) - (x₁ ^ 2 - d * y₁ ^ 2) := by ring
  have hbound : -2 ≤ (x₂ ^ 2 - d * y₂ ^ 2) - (x₁ ^ 2 - d * y₁ ^ 2) ∧
      (x₂ ^ 2 - d * y₂ ^ 2) - (x₁ ^ 2 - d * y₁ ^ 2) ≤ 2 := by
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁, h₂] <;> omega
  refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩ <;> by_contra! hlt
  · nlinarith [show 3 ≤ y₁ ^ 2 - y₂ ^ 2 by nlinarith, show 0 ≤ x₂ ^ 2 - x₁ ^ 2 by nlinarith]
  · nlinarith [show 3 ≤ x₁ ^ 2 - x₂ ^ 2 by nlinarith,
      mul_nonneg (by omega : 0 ≤ d) (show 0 ≤ y₂ ^ 2 - y₁ ^ 2 by nlinarith)]

/-- Positive signed Pell solutions for $d \ge 2$ with equal $x$-coordinates have equal $y$. -/
lemma IsSignedPellSolution.eq_of_x_eq {d x y₁ y₂ : ℤ} (hd : 2 ≤ d)
    (h₁ : IsSignedPellSolution d x y₁) (h₂ : IsSignedPellSolution d x y₂) (hx : 1 ≤ x)
    (hy₁ : 1 ≤ y₁) (hy₂ : 1 ≤ y₂) : y₁ = y₂ :=
  le_antisymm ((h₁.x_le_iff_y_le hd h₂ hx hy₁ hx hy₂).mp le_rfl)
    ((h₂.x_le_iff_y_le hd h₁ hx hy₂ hx hy₁).mp le_rfl)

/-- Positive signed Pell solutions for $d \ge 2$ with equal $y$-coordinates have equal $x$. -/
lemma IsSignedPellSolution.eq_of_y_eq {d x₁ x₂ y : ℤ} (hd : 2 ≤ d)
    (h₁ : IsSignedPellSolution d x₁ y) (h₂ : IsSignedPellSolution d x₂ y) (hx₁ : 1 ≤ x₁)
    (hx₂ : 1 ≤ x₂) (hy : 1 ≤ y) : x₁ = x₂ :=
  le_antisymm ((h₁.x_le_iff_y_le hd h₂ hx₁ hy hx₂ hy).mpr le_rfl)
    ((h₂.x_le_iff_y_le hd h₁ hx₂ hy hx₁ hy).mpr le_rfl)

/-- Order equivalence $x_1 \le x_2 \iff x_1 + y_1 \sqrt{d} \le x_2 + y_2 \sqrt{d}$ for positive
signed Pell solutions ($d \ge 2$). -/
lemma IsSignedPellSolution.x_le_iff_add_sqrt_le {d x₁ y₁ x₂ y₂ : ℤ} (hd : 2 ≤ d)
    (h₁ : IsSignedPellSolution d x₁ y₁) (h₂ : IsSignedPellSolution d x₂ y₂)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) :
    x₁ ≤ x₂ ↔ (x₁ : ℝ) + (y₁ : ℝ) * Real.sqrt d ≤ (x₂ : ℝ) + (y₂ : ℝ) * Real.sqrt d := by
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  refine ⟨fun hx ↦ ?_, fun hreal ↦ ?_⟩
  · have hy : y₁ ≤ y₂ := (h₁.x_le_iff_y_le hd h₂ hx₁ hy₁ hx₂ hy₂).mp hx
    nlinarith [show (x₁ : ℝ) ≤ x₂ by exact_mod_cast hx, show (y₁ : ℝ) ≤ y₂ by exact_mod_cast hy]
  · by_contra! hlt
    have hy_lt : y₂ < y₁ := by
      by_contra! hyle; exact hlt.not_ge ((h₁.x_le_iff_y_le hd h₂ hx₁ hy₁ hx₂ hy₂).mpr hyle)
    nlinarith [show (x₂ : ℝ) + 1 ≤ x₁ by exact_mod_cast (by omega : x₂ + 1 ≤ x₁),
      show (y₂ : ℝ) + 1 ≤ y₁ by exact_mod_cast (by omega : y₂ + 1 ≤ y₁)]

/-- For nonsquare $d \ge 2$, there exists a positive integer solution to $x^2 - d y^2 = \pm 1$. -/
theorem exists_pos_isSignedPellSolution {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    ∃ x y : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ IsSignedPellSolution d x y := by
  obtain ⟨a, ha₁, ha₂⟩ := Solution₁.exists_pos_of_not_isSquare (by omega) hsq
  exact ⟨a.x, a.y, by omega, by omega, a.isSignedPellSolution⟩

/-- Companion predicate for `Pell.fundX`: $x \ge 1$ and $\exists y \ge 1$, $x^2 - d y^2 = \pm 1$. -/
def ExistsPosSignedPellNat (d : ℤ) (x : ℕ) : Prop :=
  1 ≤ x ∧ ∃ y : ℕ, 1 ≤ y ∧ IsSignedPellSolution d x y

/-- Characterizing equivalence for `Pell.ExistsPosSignedPellNat`. -/
@[simp, grind =]
lemma existsPosSignedPellNat_iff {d : ℤ} {x : ℕ} :
    ExistsPosSignedPellNat d x ↔ 1 ≤ x ∧ ∃ y : ℕ, 1 ≤ y ∧ IsSignedPellSolution d x y := Iff.rfl

/-- Positive witness for `Pell.ExistsPosSignedPellNat`: $x = 1 \ne 0$ with $y = 1$ at $d = 2$. -/
lemma exists_existsPosSignedPellNat : ∃ (d : ℤ) (x : ℕ), x ≠ 0 ∧ ExistsPosSignedPellNat d x :=
  ⟨2, 1, by decide, by rw [existsPosSignedPellNat_iff]; exact ⟨le_rfl, 1, le_rfl, by decide⟩⟩

/-- Negative witness for `Pell.ExistsPosSignedPellNat`: $x = 0$ fails $x \ge 1$. -/
lemma exists_not_existsPosSignedPellNat : ∃ (d : ℤ) (x : ℕ), ¬ ExistsPosSignedPellNat d x :=
  ⟨2, 0, by simp⟩

private lemma exists_existsPosSignedPellNat_of_not_isSquare {d : ℤ} (hd : 2 ≤ d)
    (hsq : ¬ IsSquare d) : {x : ℕ | ExistsPosSignedPellNat d x}.Nonempty := by
  obtain ⟨x, y, hx, hy, hsol⟩ := exists_pos_isSignedPellSolution hd hsq
  lift x to ℕ using by omega
  lift y to ℕ using by omega
  exact ⟨x, by omega, y, by omega, hsol⟩

/-- Minimal positive signed Pell $x$-coordinate $x_1(d)$ (defaulting to $1$). -/
noncomputable def fundX (d : ℤ) : ℤ := (max 1 (sInf {x : ℕ | ExistsPosSignedPellNat d x}) : ℕ)

/-- Minimal positive signed Pell $y$-coordinate $y_1(d)$ (defaulting to $0$). -/
noncomputable def fundY (d : ℤ) : ℤ :=
  (sInf {y : ℕ | 1 ≤ y ∧ IsSignedPellSolution d (fundX d) y} : ℕ)

/-- Fundamental norm sign $\varepsilon(d) = x_1(d)^2 - d y_1(d)^2$. -/
noncomputable def fundSign (d : ℤ) : ℤ := fundX d ^ 2 - d * fundY d ^ 2

/-- Fundamental element $z_1(d) = x_1(d) + y_1(d)\sqrt{d} \in \mathbb{Z}[\sqrt{d}]$. -/
noncomputable def fundZsqrtd (d : ℤ) : ℤ√d := ⟨fundX d, fundY d⟩

/-- Fundamental signed Pell unit $\delta(d) = x_1(d) + y_1(d)\sqrt{d} \in \mathbb{R}$. -/
noncomputable def fundUnit (d : ℤ) : ℝ := (fundX d : ℝ) + (fundY d : ℝ) * Real.sqrt d

/-- Galois conjugate $\eta(d) = x_1(d) - y_1(d)\sqrt{d} \in \mathbb{R}$ of `Pell.fundUnit`. -/
noncomputable def fundConj (d : ℤ) : ℝ := (fundX d : ℝ) - (fundY d : ℝ) * Real.sqrt d

/-- Definitional formula for `Pell.fundX`. -/
lemma fundX_def (d : ℤ) : fundX d = (max 1 (sInf {x : ℕ | ExistsPosSignedPellNat d x}) : ℕ) := rfl

/-- Definitional formula for `Pell.fundY`. -/
lemma fundY_def (d : ℤ) :
    fundY d = (sInf {y : ℕ | 1 ≤ y ∧ IsSignedPellSolution d (fundX d) y} : ℕ) := rfl

/-- Definitional formula for `Pell.fundSign`. -/
lemma fundSign_def (d : ℤ) : fundSign d = fundX d ^ 2 - d * fundY d ^ 2 := rfl

/-- Definitional formula for `Pell.fundZsqrtd`. -/
lemma fundZsqrtd_def (d : ℤ) : fundZsqrtd d = ⟨fundX d, fundY d⟩ := rfl

/-- Definitional formula for `Pell.fundUnit`. -/
lemma fundUnit_def (d : ℤ) : fundUnit d = (fundX d : ℝ) + (fundY d : ℝ) * Real.sqrt d := rfl

/-- Definitional formula for `Pell.fundConj`. -/
lemma fundConj_def (d : ℤ) : fundConj d = (fundX d : ℝ) - (fundY d : ℝ) * Real.sqrt d := rfl

/-- Real coordinate of `Pell.fundZsqrtd d` equals `Pell.fundX d`. -/
@[simp, grind =] lemma re_fundZsqrtd (d : ℤ) : (fundZsqrtd d).re = fundX d := rfl

/-- Imaginary coordinate of `Pell.fundZsqrtd d` equals `Pell.fundY d`. -/
@[simp, grind =] lemma im_fundZsqrtd (d : ℤ) : (fundZsqrtd d).im = fundY d := rfl

/-- The $\mathbb{Z}[\sqrt{d}]$-norm of `Pell.fundZsqrtd` equals `Pell.fundSign`. -/
@[simp, grind =]
lemma norm_fundZsqrtd (d : ℤ) : (fundZsqrtd d).norm = fundSign d := by
  rw [Zsqrtd.norm_def, re_fundZsqrtd, im_fundZsqrtd, fundSign_def]; ring

/-- At $d = 0$, `Pell.fundX` equals $1$. -/
@[simp, grind =]
lemma fundX_zero : fundX 0 = 1 := by
  rw [fundX_def]
  have hle : sInf {x : ℕ | ExistsPosSignedPellNat 0 x} ≤ 1 :=
    Nat.sInf_le ⟨le_rfl, 1, le_rfl, by simp⟩
  omega

/-- At $d = 0$, `Pell.fundY` equals $1$. -/
@[simp, grind =]
lemma fundY_zero : fundY 0 = 1 := by
  rw [fundY_def, fundX_zero]
  have h1 : (1 : ℕ) ∈ {y : ℕ | 1 ≤ y ∧ IsSignedPellSolution 0 1 y} := ⟨le_rfl, by simp⟩
  exact_mod_cast le_antisymm (Nat.sInf_le h1) (Nat.sInf_mem ⟨1, h1⟩).1

/-- At $d = 1$, `Pell.fundX` defaults to $1$. -/
@[simp, grind =]
lemma fundX_one : fundX 1 = 1 := by
  rw [fundX_def]
  have hemp : {x : ℕ | ExistsPosSignedPellNat 1 x} = ∅ := by
    ext x; refine ⟨fun ⟨hx1, y, hy1, hsol⟩ ↦ ?_, False.elim⟩
    have hxZ : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx1
    have hyZ : (1 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy1
    rcases lt_trichotomy (x : ℤ) (y : ℤ) with hlt | heq | hgt <;>
      rcases hsol with h1 | h1 <;> nlinarith
  rw [hemp, Nat.sInf_empty]; rfl

/-- At $d = 1$, `Pell.fundY` defaults to $0$. -/
@[simp, grind =]
lemma fundY_one : fundY 1 = 0 := by
  rw [fundY_def, fundX_one]
  have hemp : {y : ℕ | 1 ≤ y ∧ IsSignedPellSolution 1 1 y} = ∅ := by
    ext y; refine ⟨fun ⟨hy1, hsol⟩ ↦ ?_, False.elim⟩
    have hyZ : (1 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy1
    rcases hsol with h1 | h1
    · nlinarith
    · rcases lt_trichotomy (y : ℤ) 1 with hlt | heq | hgt <;> nlinarith
  rw [hemp, Nat.sInf_empty, Nat.cast_zero]

/-- At $d = 0$, `Pell.fundSign` equals $1$. -/
@[simp, grind =] lemma fundSign_zero : fundSign 0 = 1 := by simp [fundSign_def]

/-- At $d = 1$, `Pell.fundSign` equals $1$. -/
@[simp, grind =] lemma fundSign_one : fundSign 1 = 1 := by simp [fundSign_def]

/-- At $d = 0$, `Pell.fundUnit` equals $1$. -/
@[simp, grind =] lemma fundUnit_zero : fundUnit 0 = 1 := by simp [fundUnit_def]

/-- At $d = 1$, `Pell.fundUnit` equals $1$. -/
@[simp, grind =] lemma fundUnit_one : fundUnit 1 = 1 := by simp [fundUnit_def]

/-- At $d = 0$, `Pell.fundConj` equals $1$. -/
@[simp, grind =] lemma fundConj_zero : fundConj 0 = 1 := by simp [fundConj_def]

/-- At $d = 1$, `Pell.fundConj` equals $1$. -/
@[simp, grind =] lemma fundConj_one : fundConj 1 = 1 := by simp [fundConj_def]

/-- For every integer $d$, `Pell.fundX` satisfies $x_1(d) \ge 1$. -/
theorem one_le_fundX (d : ℤ) : 1 ≤ fundX d := by rw [fundX_def]; exact_mod_cast le_max_left 1 _

/-- For every integer $d$, `Pell.fundY` is nonnegative. -/
theorem fundY_nonneg (d : ℤ) : 0 ≤ fundY d := by rw [fundY_def]; positivity

private lemma fundY_set_nonempty_of_not_isSquare {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    {y : ℕ | 1 ≤ y ∧ IsSignedPellSolution d (fundX d) y}.Nonempty := by
  have hmemX := Nat.sInf_mem (exists_existsPosSignedPellNat_of_not_isSquare hd hsq)
  have hfx : fundX d = (sInf {x : ℕ | ExistsPosSignedPellNat d x} : ℕ) := by
    rw [fundX_def, max_eq_right hmemX.1]
  rw [hfx]; exact hmemX.2

/-- For nonsquare $d \ge 2$, `(fundX d, fundY d)` satisfies `Pell.IsSignedPellSolution`. -/
theorem isSignedPellSolution_fund {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    IsSignedPellSolution d (fundX d) (fundY d) := by
  rw [fundY_def]; exact (Nat.sInf_mem (fundY_set_nonempty_of_not_isSquare hd hsq)).2

/-- For nonsquare $d \ge 2$, `Pell.fundY` satisfies $y_1(d) \ge 1$. -/
theorem one_le_fundY {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) : 1 ≤ fundY d := by
  rw [fundY_def]; exact_mod_cast (Nat.sInf_mem (fundY_set_nonempty_of_not_isSquare hd hsq)).1

/-- For nonsquare $d \ge 2$, `Pell.fundZsqrtd` is a unit in $\mathbb{Z}[\sqrt{d}]$. -/
theorem isUnit_fundZsqrtd {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) : IsUnit (fundZsqrtd d) :=
  Zsqrtd.isUnit_iff_isSignedPellSolution.mpr (isSignedPellSolution_fund hd hsq)

/-- For nonsquare $d \ge 2$, `Pell.fundSign` equals $+1$ or $-1$. -/
theorem fundSign_eq_one_or_neg_one {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    fundSign d = 1 ∨ fundSign d = -1 := isSignedPellSolution_fund hd hsq

/-- For nonsquare $d \ge 2$, $\varepsilon(d)^2 = 1$. -/
theorem fundSign_sq {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) : fundSign d ^ 2 = 1 := by
  rcases fundSign_eq_one_or_neg_one hd hsq with h | h <;> rw [h] <;> norm_num

/-- For nonsquare $d \ge 2$ and $k \in \mathbb{N}$, $\varepsilon(d)^k \in \{1, -1\}$. -/
theorem fundSign_pow_eq_one_or_neg_one {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) (k : ℕ) :
    fundSign d ^ k = 1 ∨ fundSign d ^ k = -1 :=
  sq_eq_one_iff.mp (by rw [← pow_mul, mul_comm, pow_mul, fundSign_sq hd hsq, one_pow])

/-- For nonsquare $d \ge 2$, `Pell.fundSign` is nonzero. -/
theorem fundSign_ne_zero {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) : fundSign d ≠ 0 := by
  rcases fundSign_eq_one_or_neg_one hd hsq with h | h <;> omega

/-- Minimality of `Pell.fundX` among all positive solutions to $x^2 - d y^2 = \pm 1$. -/
theorem fundX_le_of_isSignedPellSolution {d x y : ℤ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hsol : IsSignedPellSolution d x y) : fundX d ≤ x := by
  lift x to ℕ using by omega
  lift y to ℕ using by omega
  rw [fundX_def]
  have hle : sInf {x' : ℕ | ExistsPosSignedPellNat d x'} ≤ x :=
    Nat.sInf_le ⟨by omega, y, by omega, hsol⟩
  exact_mod_cast max_le (by omega) hle

/-- Minimality of `Pell.fundY` among all positive solutions to $x^2 - d y^2 = \pm 1$. -/
theorem fundY_le_of_isSignedPellSolution {d x y : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hsol : IsSignedPellSolution d x y) : fundY d ≤ y :=
  ((isSignedPellSolution_fund hd hsq).x_le_iff_y_le hd hsol
    (one_le_fundX d) (one_le_fundY hd hsq) hx hy).mp (fundX_le_of_isSignedPellSolution hx hy hsol)

/-- Minimality of `Pell.fundUnit` among all signed Pell units $x + y \sqrt{d} > 1$. -/
theorem fundUnit_le_of_add_sqrt_gt_one {d x y : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d)
    (hsol : IsSignedPellSolution d x y) (hgt : 1 < (x : ℝ) + (y : ℝ) * Real.sqrt d) :
    fundUnit d ≤ (x : ℝ) + (y : ℝ) * Real.sqrt d := by
  have hx := hsol.x_pos_of_add_sqrt_gt_one (by omega) hgt
  have hy := hsol.y_pos_of_add_sqrt_gt_one (by omega) hgt
  rw [fundUnit_def]
  exact ((isSignedPellSolution_fund hd hsq).x_le_iff_add_sqrt_le hd hsol
    (one_le_fundX d) (one_le_fundY hd hsq) hx hy).mp (fundX_le_of_isSignedPellSolution hx hy hsol)

/-- Unique minimal positive signed Pell solution $(x_1, y_1)$ for nonsquare $d \ge 2$. -/
theorem existsUnique_min_pos_isSignedPellSolution {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    ∃! p : ℤ × ℤ, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ IsSignedPellSolution d p.1 p.2 ∧
      ∀ x y : ℤ, 1 ≤ x → 1 ≤ y → IsSignedPellSolution d x y → p.1 ≤ x := by
  refine ⟨(fundX d, fundY d), ⟨one_le_fundX d, one_le_fundY hd hsq,
    isSignedPellSolution_fund hd hsq, fun x y hx hy hsol ↦
      fundX_le_of_isSignedPellSolution hx hy hsol⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy, hsol, hmin⟩
  have hx_eq : x = fundX d := le_antisymm
    (hmin (fundX d) (fundY d) (one_le_fundX d) (one_le_fundY hd hsq)
      (isSignedPellSolution_fund hd hsq)) (fundX_le_of_isSignedPellSolution hx hy hsol)
  subst hx_eq
  exact Prod.ext rfl (hsol.eq_of_x_eq hd (isSignedPellSolution_fund hd hsq)
    hx hy (one_le_fundY hd hsq))

/-- If $d \ge 2$ admits a signed Pell solution $(x, y)$ with $y \ge 1$, then $d$ is nonsquare. -/
theorem not_isSquare_of_pos_isSignedPellSolution {d x y : ℤ} (hd : 2 ≤ d) (hy : 1 ≤ y)
    (hsol : IsSignedPellSolution d x y) : ¬ IsSquare d := by
  have hx0 : x ≠ 0 := by rintro rfl; rcases hsol with h | h <;> nlinarith
  exact (exists_iff_not_isSquare (by omega)).mp
    ⟨_, _, hsol.sq_eq_one, mul_ne_zero (mul_ne_zero two_ne_zero hx0) (by omega)⟩

/-- Finite-search characterization of `Pell.fundY` on the box $1 \le x' < x$, $1 \le y' < y$. -/
theorem fundY_eq_of_forall_lt {d x y : ℤ} (hd : 2 ≤ d) (hsol : IsSignedPellSolution d x y)
    (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hmin : ∀ x' : ℤ, 1 ≤ x' → x' < x → ∀ y' : ℤ, 1 ≤ y' → y' < y →
      ¬ IsSignedPellSolution d x' y') : fundY d = y := by
  have hsq := not_isSquare_of_pos_isSignedPellSolution hd hy hsol
  have hfsol := isSignedPellSolution_fund hd hsq
  refine le_antisymm (fundY_le_of_isSignedPellSolution hd hsq hx hy hsol) ?_
  by_contra! hlt
  have hx_lt : fundX d < x := by
    by_contra! hx_ge
    exact hlt.not_ge ((hsol.x_le_iff_y_le hd hfsol hx hy (one_le_fundX d)
      (one_le_fundY hd hsq)).mp hx_ge)
  exact hmin (fundX d) (one_le_fundX d) hx_lt (fundY d) (one_le_fundY hd hsq) hlt hfsol

/-- Finite-search characterization of `Pell.fundX` on the box $1 \le x' < x$, $1 \le y' < y$. -/
theorem fundX_eq_of_forall_lt {d x y : ℤ} (hd : 2 ≤ d) (hsol : IsSignedPellSolution d x y)
    (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hmin : ∀ x' : ℤ, 1 ≤ x' → x' < x → ∀ y' : ℤ, 1 ≤ y' → y' < y →
      ¬ IsSignedPellSolution d x' y') : fundX d = x := by
  have hsq := not_isSquare_of_pos_isSignedPellSolution hd hy hsol
  have hy_eq := fundY_eq_of_forall_lt hd hsol hx hy hmin
  exact (hy_eq ▸ isSignedPellSolution_fund hd hsq).eq_of_y_eq hd hsol (one_le_fundX d) hx hy

/-- Combined finite-search characterization of `(Pell.fundX, Pell.fundY)`. -/
theorem fundX_and_fundY_eq_of_forall_lt {d x y : ℤ} (hd : 2 ≤ d)
    (hsol : IsSignedPellSolution d x y) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hmin : ∀ x' : ℤ, 1 ≤ x' → x' < x → ∀ y' : ℤ, 1 ≤ y' → y' < y →
      ¬ IsSignedPellSolution d x' y') : fundX d = x ∧ fundY d = y :=
  ⟨fundX_eq_of_forall_lt hd hsol hx hy hmin, fundY_eq_of_forall_lt hd hsol hx hy hmin⟩

/-- When $(x, 1)$ solves $x^2 - d = \pm 1$ with $d \ge 2$ and $x \ge 1$, `Pell.fundX` equals $x$. -/
theorem fundX_eq_of_isSignedPellSolution_one {d x : ℤ} (hd : 2 ≤ d)
    (hsol : IsSignedPellSolution d x 1) (hx : 1 ≤ x) : fundX d = x :=
  fundX_eq_of_forall_lt hd hsol hx le_rfl (fun _ _ _ _ hy1 hlt ↦ by omega)

/-- When $(x, 1)$ solves $x^2 - d = \pm 1$ with $d \ge 2$ and $x \ge 1$, `Pell.fundY` equals $1$. -/
theorem fundY_eq_one_of_isSignedPellSolution_one {d x : ℤ} (hd : 2 ≤ d)
    (hsol : IsSignedPellSolution d x 1) (hx : 1 ≤ x) : fundY d = 1 :=
  fundY_eq_of_forall_lt hd hsol hx le_rfl (fun _ _ _ _ hy1 hlt ↦ by omega)

/-- Combined $y = 1$ characterization of `(fundX d, fundY d)` when $x^2 - d = \pm 1$ ($d \ge 2$). -/
theorem fundX_and_fundY_eq_of_isSignedPellSolution_one {d x : ℤ} (hd : 2 ≤ d)
    (hsol : IsSignedPellSolution d x 1) (hx : 1 ≤ x) : fundX d = x ∧ fundY d = 1 :=
  ⟨fundX_eq_of_isSignedPellSolution_one hd hsol hx,
    fundY_eq_one_of_isSignedPellSolution_one hd hsol hx⟩

/-- Radical identity $\delta = x_1 + \sqrt{x_1^2 - \varepsilon}$ for every integer $d$. -/
theorem fundUnit_eq_add_sqrt_sq_sub_fundSign (d : ℤ) :
    fundUnit d = (fundX d : ℝ) + Real.sqrt ((fundX d : ℝ) ^ 2 - (fundSign d : ℝ)) := by
  rw [fundUnit_def, fundSign_def]; push_cast
  have hy0 : (0 : ℝ) ≤ fundY d := by exact_mod_cast fundY_nonneg d
  rw [show (fundX d : ℝ) ^ 2 - ((fundX d : ℝ) ^ 2 - (d : ℝ) * (fundY d : ℝ) ^ 2) =
    (fundY d : ℝ) ^ 2 * (d : ℝ) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hy0]

/-- Conjugate radical identity $\eta = x_1 - \sqrt{x_1^2 - \varepsilon}$ for every integer $d$. -/
theorem fundConj_eq_sub_sqrt_sq_sub_fundSign (d : ℤ) :
    fundConj d = (fundX d : ℝ) - Real.sqrt ((fundX d : ℝ) ^ 2 - (fundSign d : ℝ)) := by
  linarith [fundUnit_eq_add_sqrt_sq_sub_fundSign d, fundUnit_def d, fundConj_def d]

/-- Product identity $\delta \eta = \varepsilon$ for $d \ge 0$. -/
theorem fundUnit_mul_fundConj {d : ℤ} (hd : 0 ≤ d) :
    fundUnit d * fundConj d = (fundSign d : ℝ) := by
  rw [fundUnit_def, fundConj_def, fundSign_def]; push_cast
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ d by exact_mod_cast hd)]

/-- Monic quadratic equation $\delta^2 - 2 x_1 \delta + \varepsilon = 0$ for $d \ge 0$. -/
theorem fundUnit_sq_sub_two_mul_fundX_add_fundSign {d : ℤ} (hd : 0 ≤ d) :
    fundUnit d ^ 2 - 2 * (fundX d : ℝ) * fundUnit d + (fundSign d : ℝ) = 0 := by
  have hsum : fundUnit d + fundConj d = 2 * (fundX d : ℝ) := by
    rw [fundUnit_def, fundConj_def]; ring
  linear_combination fundUnit d * hsum - fundUnit_mul_fundConj hd

/-- Universal lower bound $\delta \ge 1 + \sqrt{2}$ on `Pell.fundUnit` for nonsquare $d \ge 2$. -/
theorem one_add_sqrt_two_le_fundUnit {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    1 + Real.sqrt 2 ≤ fundUnit d := by
  rw [fundUnit_def]
  nlinarith [show (1 : ℝ) ≤ fundX d by exact_mod_cast one_le_fundX d,
    show (1 : ℝ) ≤ fundY d by exact_mod_cast one_le_fundY hd hsq,
    Real.sqrt_le_sqrt (show (2 : ℝ) ≤ d by exact_mod_cast hd), Real.sqrt_nonneg 2]

/-- For nonsquare $d \ge 2$, $\delta(d) > 1$. -/
theorem one_lt_fundUnit {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) : 1 < fundUnit d := by
  linarith [one_add_sqrt_two_le_fundUnit hd hsq, Real.sqrt_pos.mpr two_pos]

/-- For nonsquare $d \ge 2$, $\delta(d) > 0$. -/
theorem fundUnit_pos {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) : 0 < fundUnit d :=
  zero_lt_one.trans (one_lt_fundUnit hd hsq)

/-- For nonsquare $d \ge 2$, $\delta(d) \ne 0$. -/
theorem fundUnit_ne_zero {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) : fundUnit d ≠ 0 :=
  (fundUnit_pos hd hsq).ne'

/-- Galois conjugate identity $\eta = \varepsilon \delta^{-1}$ for nonsquare $d \ge 2$. -/
theorem fundConj_eq_fundSign_mul_inv {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    fundConj d = (fundSign d : ℝ) * (fundUnit d)⁻¹ := by
  have hne := fundUnit_ne_zero hd hsq
  have hmul := fundUnit_mul_fundConj (by omega : 0 ≤ d)
  field_simp [hne]; linarith

/-- Magnitude identity $|\eta| = \delta^{-1}$ for `Pell.fundConj` when $d \ge 2$ is nonsquare. -/
theorem abs_fundConj_eq_inv_fundUnit {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    |fundConj d| = (fundUnit d)⁻¹ := by
  rw [fundConj_eq_fundSign_mul_inv hd hsq, abs_mul, abs_of_pos (inv_pos.mpr (fundUnit_pos hd hsq))]
  rcases fundSign_eq_one_or_neg_one hd hsq with h | h <;> rw [h] <;> norm_num

/-- The $k$-th nonnegative signed Pell $x$-coordinate $x_k = \mathrm{re}(z_1^k)$. -/
noncomputable def pellX (d : ℤ) (k : ℕ) : ℤ := (fundZsqrtd d ^ k).re

/-- The $k$-th nonnegative signed Pell $y$-coordinate $y_k = \mathrm{im}(z_1^k)$. -/
noncomputable def pellY (d : ℤ) (k : ℕ) : ℤ := (fundZsqrtd d ^ k).im

/-- Definitional formula for `Pell.pellX`. -/
lemma pellX_def (d : ℤ) (k : ℕ) : pellX d k = (fundZsqrtd d ^ k).re := rfl

/-- Definitional formula for `Pell.pellY`. -/
lemma pellY_def (d : ℤ) (k : ℕ) : pellY d k = (fundZsqrtd d ^ k).im := rfl

/-- The $0$-th signed Pell $x$-coordinate equals $1$. -/
@[simp, grind =] lemma pellX_zero (d : ℤ) : pellX d 0 = 1 := rfl

/-- The $0$-th signed Pell $y$-coordinate equals $0$. -/
@[simp, grind =] lemma pellY_zero (d : ℤ) : pellY d 0 = 0 := rfl

/-- The $1$-st signed Pell $x$-coordinate equals `Pell.fundX d`. -/
@[simp, grind =] lemma pellX_one (d : ℤ) : pellX d 1 = fundX d := by simp [pellX_def]

/-- The $1$-st signed Pell $y$-coordinate equals `Pell.fundY d`. -/
@[simp, grind =] lemma pellY_one (d : ℤ) : pellY d 1 = fundY d := by simp [pellY_def]

/-- Step recurrence $x_{k + 1} = x_k x_1 + d y_k y_1$ for `Pell.pellX`. -/
@[grind =]
lemma pellX_succ (d : ℤ) (k : ℕ) :
    pellX d (k + 1) = pellX d k * fundX d + d * pellY d k * fundY d := by
  simp only [pellX_def, pellY_def, pow_succ, Zsqrtd.re_mul, re_fundZsqrtd, im_fundZsqrtd]

/-- Step recurrence $y_{k + 1} = x_k y_1 + y_k x_1$ for `Pell.pellY`. -/
@[grind =]
lemma pellY_succ (d : ℤ) (k : ℕ) :
    pellY d (k + 1) = pellX d k * fundY d + pellY d k * fundX d := by
  simp only [pellX_def, pellY_def, pow_succ, Zsqrtd.im_mul, re_fundZsqrtd, im_fundZsqrtd]

/-- Addition law $x_{j + k} = x_j x_k + d y_j y_k$ for `Pell.pellX`. -/
@[grind =]
lemma pellX_add (d : ℤ) (j k : ℕ) :
    pellX d (j + k) = pellX d j * pellX d k + d * pellY d j * pellY d k := by
  simp only [pellX_def, pellY_def, pow_add, Zsqrtd.re_mul]

/-- Addition law $y_{j + k} = x_j y_k + y_j x_k$ for `Pell.pellY`. -/
@[grind =]
lemma pellY_add (d : ℤ) (j k : ℕ) :
    pellY d (j + k) = pellX d j * pellY d k + pellY d j * pellX d k := by
  simp only [pellX_def, pellY_def, pow_add, Zsqrtd.im_mul]

/-- Exact signed norm identity $x_k^2 - d y_k^2 = \varepsilon^k$ for all $k \in \mathbb{N}$. -/
theorem pellX_sq_sub_mul_pellY_sq (d : ℤ) (k : ℕ) :
    pellX d k ^ 2 - d * pellY d k ^ 2 = fundSign d ^ k := by
  have hnorm : (fundZsqrtd d ^ k).norm = fundSign d ^ k := by
    simpa [Zsqrtd.normMonoidHom] using map_pow (Zsqrtd.normMonoidHom (d := d)) (fundZsqrtd d) k
  rw [Zsqrtd.norm_def] at hnorm
  calc pellX d k ^ 2 - d * pellY d k ^ 2
      = (fundZsqrtd d ^ k).re * (fundZsqrtd d ^ k).re -
          d * (fundZsqrtd d ^ k).im * (fundZsqrtd d ^ k).im := by rw [pellX_def, pellY_def]; ring
    _ = fundSign d ^ k := hnorm

/-- Every pair $(x_k, y_k)$ solves $x^2 - d y^2 = \pm 1$ when $d \ge 2$ is nonsquare. -/
theorem isSignedPellSolution_pell {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) (k : ℕ) :
    IsSignedPellSolution d (pellX d k) (pellY d k) := by
  rw [isSignedPellSolution_iff, pellX_sq_sub_mul_pellY_sq]
  exact fundSign_pow_eq_one_or_neg_one hd hsq k

private lemma pellX_add_pellY_mul_of_sq_eq {d : ℤ} {s : ℝ} (hs : s ^ 2 = d) (k : ℕ) :
    (pellX d k : ℝ) + (pellY d k : ℝ) * s = ((fundX d : ℝ) + (fundY d : ℝ) * s) ^ k := by
  simpa [pellX_def, pellY_def] using map_pow (Zsqrtd.lift ⟨s, sq s ▸ hs⟩) (fundZsqrtd d) k

/-- Real power expansion $x_k + y_k \sqrt{d} = \delta^k$ for $d \ge 0$. -/
theorem pellX_add_pellY_mul_sqrt {d : ℤ} (hd : 0 ≤ d) (k : ℕ) :
    (pellX d k : ℝ) + (pellY d k : ℝ) * Real.sqrt d = fundUnit d ^ k := by
  rw [fundUnit_def]; exact pellX_add_pellY_mul_of_sq_eq (Real.sq_sqrt (by exact_mod_cast hd)) k

/-- Conjugate real power expansion $x_k - y_k \sqrt{d} = \eta^k$ for $d \ge 0$. -/
theorem pellX_sub_pellY_mul_sqrt {d : ℤ} (hd : 0 ≤ d) (k : ℕ) :
    (pellX d k : ℝ) - (pellY d k : ℝ) * Real.sqrt d = fundConj d ^ k := by
  have hs : (-Real.sqrt d) ^ 2 = (d : ℝ) := by
    rw [neg_sq]; exact Real.sq_sqrt (by exact_mod_cast hd)
  simpa [fundConj_def, sub_eq_add_neg, mul_neg] using pellX_add_pellY_mul_of_sq_eq hs k

/-- Closed-form Binet sum $2 x_k = \delta^k + \eta^k$ for $d \ge 0$. -/
theorem two_mul_pellX_eq_fundUnit_pow_add_fundConj_pow {d : ℤ} (hd : 0 ≤ d) (k : ℕ) :
    2 * (pellX d k : ℝ) = fundUnit d ^ k + fundConj d ^ k := by
  linarith [pellX_add_pellY_mul_sqrt hd k, pellX_sub_pellY_mul_sqrt hd k]

/-- Closed-form Binet formula $x_k = (\delta^k + \eta^k)/2$ for $d \ge 0$. -/
theorem pellX_eq_half_add_pow {d : ℤ} (hd : 0 ≤ d) (k : ℕ) :
    (pellX d k : ℝ) = (fundUnit d ^ k + fundConj d ^ k) / 2 := by
  linarith [two_mul_pellX_eq_fundUnit_pow_add_fundConj_pow hd k]

/-- Binet identity $2 x_k = \delta^k + (\varepsilon \delta^{-1})^k$ for nonsquare $d \ge 2$. -/
theorem two_mul_pellX_eq_pow_add {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) (k : ℕ) :
    2 * (pellX d k : ℝ) = fundUnit d ^ k + ((fundSign d : ℝ) * (fundUnit d)⁻¹) ^ k := by
  rw [← fundConj_eq_fundSign_mul_inv hd hsq]
  exact two_mul_pellX_eq_fundUnit_pow_add_fundConj_pow (by omega : 0 ≤ d) k

/-- Archimedean deviation $|2 x_k - \delta^k| = (\delta^{-1})^k$ for nonsquare $d \ge 2$. -/
theorem abs_two_mul_pellX_sub_fundUnit_pow {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) (k : ℕ) :
    |2 * (pellX d k : ℝ) - fundUnit d ^ k| = (fundUnit d)⁻¹ ^ k := by
  have hsub : 2 * (pellX d k : ℝ) - fundUnit d ^ k = fundConj d ^ k := by
    linarith [two_mul_pellX_eq_fundUnit_pow_add_fundConj_pow (by omega : 0 ≤ d) k]
  rw [hsub, abs_pow, abs_fundConj_eq_inv_fundUnit hd hsq]

/-- Lower bound $\delta^k - (\delta^{-1})^k \le 2 x_k$ for nonsquare $d \ge 2$. -/
theorem fundUnit_pow_sub_inv_le_two_mul_pellX {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) (k : ℕ) :
    fundUnit d ^ k - (fundUnit d)⁻¹ ^ k ≤ 2 * (pellX d k : ℝ) := by
  linarith [(abs_le.mp (abs_two_mul_pellX_sub_fundUnit_pow hd hsq k).le).1]

/-- Upper bound $2 x_k \le \delta^k + (\delta^{-1})^k$ for nonsquare $d \ge 2$. -/
theorem two_mul_pellX_le_fundUnit_pow_add_inv {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) (k : ℕ) :
    2 * (pellX d k : ℝ) ≤ fundUnit d ^ k + (fundUnit d)⁻¹ ^ k := by
  linarith [(abs_le.mp (abs_two_mul_pellX_sub_fundUnit_pow hd hsq k).le).2]

private lemma inv_fundUnit_pow_le_inv {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) {k : ℕ}
    (hk : 1 ≤ k) : (fundUnit d)⁻¹ ^ k ≤ (fundUnit d)⁻¹ := by
  have hδ_pos := fundUnit_pos hd hsq
  rw [inv_pow, inv_le_inv₀ (pow_pos hδ_pos _) hδ_pos]
  exact le_self_pow₀ (one_lt_fundUnit hd hsq).le (by omega)

private lemma three_add_two_sqrt_two_le_fundUnit_sq {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    3 + 2 * Real.sqrt 2 ≤ fundUnit d ^ 2 := by
  nlinarith [one_add_sqrt_two_le_fundUnit hd hsq, Real.sqrt_nonneg 2,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Exponential lower bound $\delta^{k - 1} \le 2 x_k$ for nonsquare $d \ge 2$ and $k \ge 1$. -/
theorem fundUnit_pow_pred_le_two_mul_pellX {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) {k : ℕ}
    (hk : 1 ≤ k) : fundUnit d ^ (k - 1) ≤ 2 * (pellX d k : ℝ) := by
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hδ_gt2 : 2 < fundUnit d := by linarith [one_add_sqrt_two_le_fundUnit hd hsq]
  have hδ_ge1 : 1 ≤ fundUnit d := (one_lt_fundUnit hd hsq).le
  have hinv_le := inv_fundUnit_pow_le_inv hd hsq hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  have hstep : fundUnit d ^ m + (fundUnit d)⁻¹ ≤ fundUnit d ^ (1 + m) := by
    rw [add_comm 1 m, pow_succ]
    nlinarith [inv_lt_one_of_one_lt₀ (one_lt_fundUnit hd hsq), one_le_pow₀ hδ_ge1 (n := m)]
  linarith [fundUnit_pow_sub_inv_le_two_mul_pellX hd hsq (1 + m)]

/-- Strict inequality $\varphi^{3/2} < 1 + \sqrt{2}$ for `Real.goldenRatio`. -/
theorem goldenRatio_rpow_three_halves_lt_one_add_sqrt_two :
    Real.goldenRatio ^ (3 / 2 : ℝ) < 1 + Real.sqrt 2 := by
  have hsq : (Real.goldenRatio ^ (3 / 2 : ℝ)) ^ 2 < (1 + Real.sqrt 2) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.goldenRatio_pos.le,
      show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.goldenRatio]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hlt_sq : (2 * Real.sqrt 5 - 1) ^ 2 < (3 * Real.sqrt 2) ^ 2 := by nlinarith
    have hlt : 2 * Real.sqrt 5 - 1 < 3 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    nlinarith
  nlinarith [Real.rpow_nonneg Real.goldenRatio_pos.le (3 / 2 : ℝ), Real.sqrt_nonneg 2]

/-- Strict inequality $\varphi^{3/2} < \delta(d)$ for nonsquare $d \ge 2$. -/
theorem goldenRatio_rpow_three_halves_lt_fundUnit {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    Real.goldenRatio ^ (3 / 2 : ℝ) < fundUnit d :=
  goldenRatio_rpow_three_halves_lt_one_add_sqrt_two.trans_le (one_add_sqrt_two_le_fundUnit hd hsq)

/-- Logarithmic lower bound $\frac{3}{2} \log \varphi < \log \delta(d)$ for nonsquare $d \ge 2$. -/
theorem three_halves_mul_log_goldenRatio_lt_log_fundUnit {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    (3 / 2 : ℝ) * Real.log Real.goldenRatio < Real.log (fundUnit d) := by
  simpa [Real.log_rpow Real.goldenRatio_pos] using Real.log_lt_log
    (Real.rpow_pos_of_pos Real.goldenRatio_pos _) (goldenRatio_rpow_three_halves_lt_fundUnit hd hsq)

/-- Lower bound $\delta(d)^k / \varphi^2 \le x_k(d)$ for nonsquare $d \ge 2$ and $k \ge 1$. -/
theorem fundUnit_pow_div_goldenRatio_sq_le_pellX {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) {k : ℕ}
    (hk : 1 ≤ k) : fundUnit d ^ k / Real.goldenRatio ^ 2 ≤ (pellX d k : ℝ) := by
  rw [div_le_iff₀ (sq_pos_of_pos Real.goldenRatio_pos), Real.goldenRatio_sq]
  have hpow_ge : fundUnit d ≤ fundUnit d ^ k :=
    le_self_pow₀ (one_lt_fundUnit hd hsq).le (by omega)
  have hinv_le := inv_fundUnit_pow_le_inv hd hsq hk
  have h1 : (Real.goldenRatio + 1) * (fundUnit d)⁻¹ ≤ (Real.goldenRatio - 1) * fundUnit d := by
    rw [inv_eq_one_div, mul_one_div, div_le_iff₀ (fundUnit_pos hd hsq), mul_assoc, ← sq]
    have h58 : (3 + 2 * Real.sqrt 2) * (Real.goldenRatio - 1) > Real.goldenRatio + 1 := by
      rw [Real.goldenRatio]
      nlinarith [show (7 / 5 : ℝ) < Real.sqrt 2 by rw [Real.lt_sqrt (by norm_num)]; norm_num,
        show (11 / 5 : ℝ) < Real.sqrt 5 by rw [Real.lt_sqrt (by norm_num)]; norm_num]
    nlinarith [three_add_two_sqrt_two_le_fundUnit_sq hd hsq, Real.one_lt_goldenRatio]
  nlinarith [Real.one_lt_goldenRatio, fundUnit_pow_sub_inv_le_two_mul_pellX hd hsq k]

/-- Strict upper bound $x_k(d) < \delta(d)^k / \varphi$ for nonsquare $d \ge 2$ and $k \ge 1$. -/
theorem pellX_lt_fundUnit_pow_div_goldenRatio {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) {k : ℕ}
    (hk : 1 ≤ k) : (pellX d k : ℝ) < fundUnit d ^ k / Real.goldenRatio := by
  rw [lt_div_iff₀ Real.goldenRatio_pos]
  have hpow_ge : fundUnit d ≤ fundUnit d ^ k :=
    le_self_pow₀ (one_lt_fundUnit hd hsq).le (by omega)
  have hinv_le := inv_fundUnit_pow_le_inv hd hsq hk
  have h1 : Real.goldenRatio * (fundUnit d)⁻¹ < (2 - Real.goldenRatio) * fundUnit d := by
    rw [inv_eq_one_div, mul_one_div, div_lt_iff₀ (fundUnit_pos hd hsq), mul_assoc, ← sq]
    have hcmp : (3 + 2 * Real.sqrt 2) * (2 - Real.goldenRatio) > Real.goldenRatio := by
      rw [Real.goldenRatio]
      nlinarith [show Real.sqrt 5 < 9 / 4 by rw [Real.sqrt_lt' (by norm_num)]; norm_num,
        show (7 / 5 : ℝ) < Real.sqrt 2 by rw [Real.lt_sqrt (by norm_num)]; norm_num]
    nlinarith [three_add_two_sqrt_two_le_fundUnit_sq hd hsq, Real.goldenRatio_lt_two]
  nlinarith [Real.goldenRatio_pos, Real.goldenRatio_lt_two,
    two_mul_pellX_le_fundUnit_pow_add_inv hd hsq k]

private lemma one_le_pellX_and_pellY_nonneg {d : ℤ} (hd : 0 ≤ d) :
    ∀ k : ℕ, 1 ≤ pellX d k ∧ 0 ≤ pellY d k
  | 0 => by simp
  | k + 1 => by
    obtain ⟨hxk, hyk⟩ := one_le_pellX_and_pellY_nonneg hd k
    rw [pellX_succ, pellY_succ]
    exact ⟨by nlinarith [mul_nonneg (mul_nonneg hd hyk) (fundY_nonneg d), one_le_fundX d],
      by nlinarith [one_le_fundX d, fundY_nonneg d]⟩

/-- For $d \ge 0$ and all $k \in \mathbb{N}$, $x_k \ge 1$. -/
theorem one_le_pellX {d : ℤ} (hd : 0 ≤ d) (k : ℕ) : 1 ≤ pellX d k :=
  (one_le_pellX_and_pellY_nonneg hd k).1

/-- For $d \ge 0$ and all $k \in \mathbb{N}$, $y_k \ge 0$. -/
theorem pellY_nonneg {d : ℤ} (hd : 0 ≤ d) (k : ℕ) : 0 ≤ pellY d k :=
  (one_le_pellX_and_pellY_nonneg hd k).2

/-- For nonsquare $d \ge 2$ and all $k \ge 1$, $y_k \ge 1$. -/
theorem one_le_pellY {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ pellY d k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, pellY_succ]
  nlinarith [one_le_pellX (by omega : 0 ≤ d) m, pellY_nonneg (by omega : 0 ≤ d) m,
    one_le_fundX d, one_le_fundY hd hsq]

private lemma pellX_lt_pellX_succ {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) {k : ℕ} (hk : 1 ≤ k) :
    pellX d k < pellX d (k + 1) := by
  rw [pellX_succ]
  have h1 : pellX d k ≤ pellX d k * fundX d :=
    le_mul_of_one_le_right (by linarith [one_le_pellX (by omega : 0 ≤ d) k]) (one_le_fundX d)
  have h2 : 2 ≤ d * pellY d k * fundY d := by
    have : 2 ≤ d * pellY d k := by nlinarith [one_le_pellY hd hsq hk]
    nlinarith [one_le_fundY hd hsq]
  omega

/-- Pointwise strict monotonicity of `Pell.pellX` on positive indices $1 \le j < k$. -/
theorem pellX_lt_pellX_of_lt {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j < k) : pellX d j < pellX d k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hjk)
  clear hjk
  induction m with
  | zero => rw [add_zero]; exact pellX_lt_pellX_succ hd hsq hj
  | succ m ih =>
    exact ih.trans (by rw [Nat.add_succ]; exact pellX_lt_pellX_succ hd hsq (by omega))

/-- Strict monotonicity of `Pell.pellX` on $\{k : \mathbb{N} \mid 1 \le k\}$. -/
theorem pellX_strictMonoOn {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    StrictMonoOn (pellX d) {k : ℕ | 1 ≤ k} :=
  fun _ hj _ _ hjk ↦ pellX_lt_pellX_of_lt hd hsq hj hjk

/-- Injectivity of `Pell.pellX` on positive indices $j, k \ge 1$. -/
theorem pellX_injective_of_one_le {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) {j k : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) (heq : pellX d j = pellX d k) : j = k :=
  (pellX_strictMonoOn hd hsq).injOn hj hk heq

/-- Strict monotonicity of `Pell.pellY` across all indices $j < k$. -/
theorem pellY_strictMono {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) : StrictMono (pellY d) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [pellY_succ]
    nlinarith [one_le_pellX (by omega : 0 ≤ d) k, pellY_nonneg (by omega : 0 ≤ d) k,
      one_le_fundX d, one_le_fundY hd hsq]

private lemma exists_pell_of_pos_aux {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    ∀ x : ℕ, ∀ y : ℤ, 1 ≤ (x : ℤ) → 1 ≤ y → IsSignedPellSolution d (x : ℤ) y →
      ∃ k : ℕ, 1 ≤ k ∧ (x : ℤ) = pellX d k ∧ y = pellY d k := by
  intro x; induction x using Nat.strong_induction_on with | ind x ih =>
  intro y hx hy hsol
  have hgt1 : 1 < ((x : ℤ) : ℝ) + (y : ℝ) * Real.sqrt d := by
    nlinarith [show (2 : ℝ) ≤ d by exact_mod_cast hd, show (1 : ℝ) ≤ (x : ℤ) by exact_mod_cast hx,
      show (1 : ℝ) ≤ y by exact_mod_cast hy,
      Real.sqrt_pos.mpr (show (0 : ℝ) < d by exact_mod_cast (by omega : 0 < d))]
  have hge_unit := fundUnit_le_of_add_sqrt_gt_one hd hsq hsol hgt1
  have hfsol := isSignedPellSolution_fund hd hsq
  have hfx := one_le_fundX d; have hfy := one_le_fundY hd hsq
  rcases hge_unit.eq_or_lt with heq_unit | hlt_unit
  · rw [fundUnit_def] at heq_unit
    have hx_eq : (x : ℤ) = fundX d := le_antisymm
      ((hsol.x_le_iff_add_sqrt_le hd hfsol hx hy hfx hfy).mpr heq_unit.symm.le)
      (fundX_le_of_isSignedPellSolution hx hy hsol)
    have hy_eq : y = fundY d := hsol.eq_of_x_eq hd (hx_eq.symm ▸ hfsol) hx hy hfy
    exact ⟨1, le_rfl, by simp [hx_eq], by simp [hy_eq]⟩
  · set ε := fundSign d
    set x' : ℤ := ε * ((x : ℤ) * fundX d - d * y * fundY d)
    set y' : ℤ := ε * (y * fundX d - (x : ℤ) * fundY d)
    have hε_sq : ε ^ 2 = 1 := fundSign_sq hd hsq
    have hsol' : IsSignedPellSolution d x' y' := by
      rw [isSignedPellSolution_iff]
      have hid : x' ^ 2 - d * y' ^ 2 =
          ε ^ 2 * (((x : ℤ) ^ 2 - d * y ^ 2) * (fundX d ^ 2 - d * fundY d ^ 2)) := by
        dsimp [x', y']; ring
      rw [hid, hε_sq, one_mul]
      rcases hsol with h1 | h1 <;> rcases hfsol with h2 | h2 <;> rw [h1, h2] <;> simp
    have hunit_pos := fundUnit_pos hd hsq
    have hreal' : (x' : ℝ) + (y' : ℝ) * Real.sqrt d =
        (((x : ℤ) : ℝ) + (y : ℝ) * Real.sqrt d) / fundUnit d := by
      have hsq_d : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ d))
      have hεR : (ε : ℝ) ^ 2 = 1 := by exact_mod_cast hε_sq
      have hfs : (fundX d : ℝ) ^ 2 - (d : ℝ) * (fundY d : ℝ) ^ 2 = (ε : ℝ) := by
        exact_mod_cast (fundSign_def d).symm
      rw [eq_div_iff hunit_pos.ne']; dsimp [x', y']; rw [fundUnit_def]; push_cast
      linear_combination
        -(ε : ℝ) * ((x : ℝ) * (fundY d : ℝ) ^ 2 - (fundX d : ℝ) * (y : ℝ) * (fundY d : ℝ)) *
          hsq_d + ((x : ℝ) + (y : ℝ) * Real.sqrt d) * (ε : ℝ) * hfs +
          ((x : ℝ) + (y : ℝ) * Real.sqrt d) * hεR
    have hgt1' : 1 < (x' : ℝ) + (y' : ℝ) * Real.sqrt d := by rwa [hreal', one_lt_div hunit_pos]
    have hx' : 1 ≤ x' := hsol'.x_pos_of_add_sqrt_gt_one (by omega) hgt1'
    have hy' : 1 ≤ y' := hsol'.y_pos_of_add_sqrt_gt_one (by omega) hgt1'
    have hx'_lt : x' < (x : ℤ) := by
      by_contra! hge
      have hle_real := (hsol.x_le_iff_add_sqrt_le hd hsol' hx hy hx' hy').mp hge
      rw [hreal', le_div_iff₀ hunit_pos] at hle_real
      nlinarith [one_lt_fundUnit hd hsq]
    lift x' to ℕ using by omega with x'n hx'n
    obtain ⟨k, hk, hxk, hyk⟩ := ih x'n (by exact_mod_cast hx'_lt) y' (by omega) hy' hsol'
    have hfs : fundX d ^ 2 - d * fundY d ^ 2 = ε := (fundSign_def d).symm
    refine ⟨k + 1, by omega, ?_, ?_⟩
    · rw [pellX_succ, ← hxk, ← hyk, hx'n]; dsimp [x', y']
      linear_combination (x : ℤ) * ε * hfs.symm + (x : ℤ) * hε_sq.symm
    · rw [pellY_succ, ← hxk, ← hyk, hx'n]; dsimp [x', y']
      linear_combination y * ε * hfs.symm + y * hε_sq.symm

/-- **Complete parameterization of positive signed Pell solutions**: for nonsquare $d \ge 2$,
$(x, y)$ is a positive solution ($x \ge 1$, $y \ge 1$) to $x^2 - d y^2 = \pm 1$ iff
$(x, y) = (x_k, y_k)$ for some $k \ge 1$. -/
theorem isSignedPellSolution_pos_iff_exists_pell {d x y : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    (1 ≤ x ∧ 1 ≤ y ∧ IsSignedPellSolution d x y) ↔
      ∃ k : ℕ, 1 ≤ k ∧ x = pellX d k ∧ y = pellY d k := by
  refine ⟨fun ⟨hx, hy, hsol⟩ ↦ ?_, ?_⟩
  · lift x to ℕ using by omega
    exact exists_pell_of_pos_aux hd hsq x y hx hy hsol
  · rintro ⟨k, hk, rfl, rfl⟩
    exact ⟨one_le_pellX (by omega) k, one_le_pellY hd hsq hk, isSignedPellSolution_pell hd hsq k⟩

/-- Infinitude of positive integer solutions to $x^2 - d y^2 = \pm 1$ for nonsquare $d \ge 2$. -/
theorem infinite_pos_isSignedPellSolution {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    {p : ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ IsSignedPellSolution d p.1 p.2}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (pellX d (k + 1), pellY d (k + 1)))
    (fun _ _ hjk ↦
      Nat.succ_injective ((pellY_strictMono hd hsq).injective (congr_arg Prod.snd hjk)))
    fun k ↦ (isSignedPellSolution_pos_iff_exists_pell hd hsq).mpr ⟨k + 1, by omega, rfl, rfl⟩

/-- When `Pell.fundSign` equals $+1$ for nonsquare $d \ge 2$, `(fundX d, fundY d)` is the
fundamental solution (`Pell.IsFundamental`) to $x^2 - d y^2 = 1$. -/
theorem isFundamental_fund_of_fundSign_eq_one {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d)
    (hpos : fundSign d = 1) :
    ∃ h : fundX d ^ 2 - d * fundY d ^ 2 = 1,
      IsFundamental (Solution₁.mk (fundX d) (fundY d) h) := by
  have hprop : fundX d ^ 2 - d * fundY d ^ 2 = 1 := by rwa [← fundSign_def]
  refine ⟨hprop, by simp only [Solution₁.x_mk]; nlinarith [one_le_fundX d, one_le_fundY hd hsq],
    by simp only [Solution₁.y_mk]; linarith [one_le_fundY hd hsq], fun {b} hb ↦ ?_⟩
  simp only [Solution₁.x_mk]
  have hby_pos : 0 < |b.y| := abs_pos.mpr (Solution₁.y_ne_zero_of_one_lt_x hb)
  exact fundX_le_of_isSignedPellSolution (y := |b.y|) (by omega) (by omega)
    (by rw [isSignedPellSolution_iff, sq_abs]; exact Or.inl b.prop)

/-- When `Pell.fundSign` equals $-1$ for nonsquare $d \ge 2$, `(pellX d 2, pellY d 2)` is the
fundamental solution (`Pell.IsFundamental`) to $x^2 - d y^2 = 1$. -/
theorem isFundamental_pell_two_of_fundSign_eq_neg_one {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d)
    (hneg : fundSign d = -1) :
    ∃ h : pellX d 2 ^ 2 - d * pellY d 2 ^ 2 = 1,
      IsFundamental (Solution₁.mk (pellX d 2) (pellY d 2) h) := by
  have hprop : pellX d 2 ^ 2 - d * pellY d 2 ^ 2 = 1 := by
    rw [pellX_sq_sub_mul_pellY_sq, hneg]; norm_num
  refine ⟨hprop, ?_,
    by simp only [Solution₁.y_mk]; linarith [one_le_pellY hd hsq (by decide : 1 ≤ 2)],
    fun {b} hb ↦ ?_⟩
  · simp only [Solution₁.x_mk]
    have hx2 := pellX_lt_pellX_of_lt hd hsq le_rfl (by decide : 1 < 2)
    rw [pellX_one] at hx2; linarith [one_le_fundX d]
  · simp only [Solution₁.x_mk]
    have hby_pos : 0 < |b.y| := abs_pos.mpr (Solution₁.y_ne_zero_of_one_lt_x hb)
    have hbsol : IsSignedPellSolution d b.x |b.y| := by
      rw [isSignedPellSolution_iff, sq_abs]; exact Or.inl b.prop
    obtain ⟨k, hk, hbx, hby⟩ :=
      (isSignedPellSolution_pos_iff_exists_pell hd hsq).mp ⟨by omega, by omega, hbsol⟩
    have hk_ne1 : k ≠ 1 := by
      rintro rfl; have hbprop := b.prop
      rw [← sq_abs b.y, hbx, hby, pellX_one, pellY_one, ← fundSign_def, hneg] at hbprop; omega
    rw [hbx]
    rcases (show 2 ≤ k by omega).eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (pellX_lt_pellX_of_lt hd hsq (by decide : 1 ≤ 2) hlt).le

end Pell
