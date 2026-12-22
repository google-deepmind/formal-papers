module

public import PaperLib.NumberTheory.Pell.GeneralizedPell.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Chebyshev Polynomial Representation and Minimality Criteria for Pell Equations

This module expresses integer and natural powers in `Pell.Solution₁ D` and orbits in
`PaperLib.NumberTheory.Pell.GenSolution D N` via the Chebyshev polynomials of the first and
second kinds (`Polynomial.Chebyshev.T` and `Polynomial.Chebyshev.U`), establishes strict
monotonicity of positive `Pell.Solution₁ D`-powers, and derives quantitative
`Pell.IsFundamental` minimality criteria alongside concrete certificates.

## Main declarations

- `PaperLib.NumberTheory.Pell.Solution₁.x_zpow_add_two`,
  `PaperLib.NumberTheory.Pell.Solution₁.y_zpow_add_two`: second-order linear recurrences for
  integer powers in `Pell.Solution₁ D`.
- `PaperLib.NumberTheory.Pell.Solution₁.x_zpow_eq_chebyshevT`,
  `PaperLib.NumberTheory.Pell.Solution₁.y_zpow_eq_mul_chebyshevU`,
  `PaperLib.NumberTheory.Pell.Solution₁.x_pow_eq_chebyshevT`,
  `PaperLib.NumberTheory.Pell.Solution₁.y_pow_eq_mul_chebyshevU`: $\mathbb{Z}$- and
  $\mathbb{N}$-indexed Chebyshev representations of `(a ^ n).x` and `(a ^ n).y`.
- `PaperLib.NumberTheory.Pell.GenSolution.x_zpow_smul_eq_chebyshev`,
  `PaperLib.NumberTheory.Pell.GenSolution.y_zpow_smul_eq_chebyshev`,
  `PaperLib.NumberTheory.Pell.GenSolution.x_pow_smul_eq_chebyshev`,
  `PaperLib.NumberTheory.Pell.GenSolution.y_pow_smul_eq_chebyshev`,
  `PaperLib.NumberTheory.Pell.GenSolution.x_pow_smul_parityStepSol_eq_chebyshev`,
  `PaperLib.NumberTheory.Pell.GenSolution.y_pow_smul_parityStepSol_eq_chebyshev`:
  $\mathbb{Z}$- and $\mathbb{N}$-indexed Chebyshev representations along `Pell.Solution₁ D`- and
  `PaperLib.NumberTheory.Pell.parityStepSol D`-orbits.
- `PaperLib.NumberTheory.Pell.Solution₁.x_pow_strictMono`,
  `PaperLib.NumberTheory.Pell.Solution₁.y_pow_strictMono`: strict monotonicity of
  $n \mapsto (a^n)_x$ and $n \mapsto (a^n)_y$ on $\mathbb{N}$ for $a_x > 1$, $a_y > 0$.
- `PaperLib.NumberTheory.Pell.isFundamental_of_x_lt_two_mul_d_add_one`,
  `PaperLib.NumberTheory.Pell.isFundamental_of_x_lt_two_mul_sq`,
  `PaperLib.NumberTheory.Pell.isFundamental_of_forall_y_lt`: quantitative `Pell.IsFundamental`
  minimality criteria.
- `PaperLib.NumberTheory.Pell.isFundamental_three_two_one`,
  `PaperLib.NumberTheory.Pell.chebyshev_eval_three_neg_two`: concrete domain certificates at
  $D = 3$.

## References

- M. J. Jacobson and H. C. Williams, *Solving the Pell Equation*, Springer, 2008
  (`doi:10.1007/978-0-387-84923-2`).
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, 2008 (`doi:10.1093/oso/9780199219858.001.0001`).
* Vladimir Pletser, *Triangular Numbers Multiple of Triangular Numbers and Solutions of Pell
  Equations*, arXiv:2102.13494 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumberTheory.Pell

open _root_.Pell

section SolutionChebyshev

namespace Solution₁

/-- Second-order linear recurrence for the $x$-coordinate of integer powers in `Pell.Solution₁ D`:
$(a^{n+2})_x = 2 a_x (a^{n+1})_x - (a^n)_x$. -/
theorem x_zpow_add_two {D : ℤ} (a : _root_.Pell.Solution₁ D) (n : ℤ) :
    (a ^ (n + 2)).x = 2 * a.x * (a ^ (n + 1)).x - (a ^ n).x := by
  have h2 : a ^ (n + 2) = a ^ n * a * a := by
    rw [show n + 2 = n + 1 + 1 by ring, zpow_add, zpow_add, zpow_one]
  have h1 : a ^ (n + 1) = a ^ n * a := by
    rw [zpow_add, zpow_one]
  rw [h2, h1]
  simp only [_root_.Pell.Solution₁.x_mul, _root_.Pell.Solution₁.y_mul]
  linear_combination -(a ^ n).x * a.prop

/-- Second-order linear recurrence for the $y$-coordinate of integer powers in `Pell.Solution₁ D`:
$(a^{n+2})_y = 2 a_x (a^{n+1})_y - (a^n)_y$. -/
theorem y_zpow_add_two {D : ℤ} (a : _root_.Pell.Solution₁ D) (n : ℤ) :
    (a ^ (n + 2)).y = 2 * a.x * (a ^ (n + 1)).y - (a ^ n).y := by
  have h2 : a ^ (n + 2) = a ^ n * a * a := by
    rw [show n + 2 = n + 1 + 1 by ring, zpow_add, zpow_add, zpow_one]
  have h1 : a ^ (n + 1) = a ^ n * a := by
    rw [zpow_add, zpow_one]
  rw [h2, h1]
  simp only [_root_.Pell.Solution₁.x_mul, _root_.Pell.Solution₁.y_mul]
  linear_combination -(a ^ n).y * a.prop

/-- Chebyshev representation of the $x$-coordinate for all integer powers in `Pell.Solution₁ D`:
$(a^n)_x = T_n(a_x)$ for all $n \in \mathbb{Z}$. -/
theorem x_zpow_eq_chebyshevT {D : ℤ} (a : _root_.Pell.Solution₁ D) (n : ℤ) :
    (a ^ n).x = (Polynomial.Chebyshev.T ℤ n).eval a.x := by
  induction n using Polynomial.Chebyshev.induct' with
  | zero => simp
  | one => simp
  | add_two m ih1 ih2 =>
    rw [x_zpow_add_two, Polynomial.Chebyshev.T_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      ih1, ih2]
  | neg m ih =>
    rw [zpow_neg, _root_.Pell.Solution₁.x_inv, Polynomial.Chebyshev.T_neg, ih]

/-- Chebyshev representation of the $y$-coordinate for all integer powers in `Pell.Solution₁ D`:
$(a^n)_y = a_y U_{n - 1}(a_x)$ for all $n \in \mathbb{Z}$. -/
theorem y_zpow_eq_mul_chebyshevU {D : ℤ} (a : _root_.Pell.Solution₁ D) (n : ℤ) :
    (a ^ n).y = a.y * (Polynomial.Chebyshev.U ℤ (n - 1)).eval a.x := by
  induction n using Polynomial.Chebyshev.induct' with
  | zero => simp
  | one => simp
  | add_two m ih1 ih2 =>
    rw [y_zpow_add_two, show (m : ℤ) + 2 - 1 = (m : ℤ) + 1 by ring,
      Polynomial.Chebyshev.U_add_one]
    simp only [add_sub_cancel_right] at ih1
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      ih1, ih2]
    ring
  | neg m ih =>
    rw [zpow_neg, _root_.Pell.Solution₁.y_inv, Polynomial.Chebyshev.U_neg_sub_one,
      Polynomial.eval_neg, ih, mul_neg]

/-- Chebyshev representation of the $x$-coordinate for natural powers in `Pell.Solution₁ D`:
$(a^n)_x = T_n(a_x)$ for all $n \in \mathbb{N}$. -/
theorem x_pow_eq_chebyshevT {D : ℤ} (a : _root_.Pell.Solution₁ D) (n : ℕ) :
    (a ^ n).x = (Polynomial.Chebyshev.T ℤ n).eval a.x := by
  rw [← zpow_natCast]
  exact x_zpow_eq_chebyshevT a n

/-- Chebyshev representation of the $y$-coordinate for natural powers in `Pell.Solution₁ D`:
$(a^n)_y = a_y U_{n - 1}(a_x)$ for all $n \in \mathbb{N}$ (with $U_{-1} = 0$ at $n = 0$). -/
theorem y_pow_eq_mul_chebyshevU {D : ℤ} (a : _root_.Pell.Solution₁ D) (n : ℕ) :
    (a ^ n).y = a.y * (Polynomial.Chebyshev.U ℤ ((n : ℤ) - 1)).eval a.x := by
  rw [← zpow_natCast]
  exact y_zpow_eq_mul_chebyshevU a n

end Solution₁

end SolutionChebyshev

section GenSolutionChebyshev

namespace GenSolution

/-- Chebyshev representation of the $X$-coordinate along a $\mathbb{Z}$-indexed
`Pell.Solution₁ D`-orbit in `PaperLib.NumberTheory.Pell.GenSolution D N`. -/
theorem x_zpow_smul_eq_chebyshev {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) (n : ℤ) :
    (a ^ n • s).x =
      s.x * (Polynomial.Chebyshev.T ℤ n).eval a.x +
        D * s.y * a.y * (Polynomial.Chebyshev.U ℤ (n - 1)).eval a.x := by
  rw [x_smul, Solution₁.x_zpow_eq_chebyshevT, Solution₁.y_zpow_eq_mul_chebyshevU]
  ring

/-- Chebyshev representation of the $Y$-coordinate along a $\mathbb{Z}$-indexed
`Pell.Solution₁ D`-orbit in `PaperLib.NumberTheory.Pell.GenSolution D N`. -/
theorem y_zpow_smul_eq_chebyshev {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) (n : ℤ) :
    (a ^ n • s).y =
      s.x * a.y * (Polynomial.Chebyshev.U ℤ (n - 1)).eval a.x +
        s.y * (Polynomial.Chebyshev.T ℤ n).eval a.x := by
  rw [y_smul, Solution₁.x_zpow_eq_chebyshevT, Solution₁.y_zpow_eq_mul_chebyshevU]
  ring

/-- Chebyshev representation of the $X$-coordinate along an $\mathbb{N}$-indexed
`Pell.Solution₁ D`-orbit in `PaperLib.NumberTheory.Pell.GenSolution D N`. -/
theorem x_pow_smul_eq_chebyshev {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) (n : ℕ) :
    (a ^ n • s).x =
      s.x * (Polynomial.Chebyshev.T ℤ n).eval a.x +
        D * s.y * a.y * (Polynomial.Chebyshev.U ℤ ((n : ℤ) - 1)).eval a.x := by
  rw [← zpow_natCast]
  exact x_zpow_smul_eq_chebyshev a s n

/-- Chebyshev representation of the $Y$-coordinate along an $\mathbb{N}$-indexed
`Pell.Solution₁ D`-orbit in `PaperLib.NumberTheory.Pell.GenSolution D N`. -/
theorem y_pow_smul_eq_chebyshev {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) (n : ℕ) :
    (a ^ n • s).y =
      s.x * a.y * (Polynomial.Chebyshev.U ℤ ((n : ℤ) - 1)).eval a.x +
        s.y * (Polynomial.Chebyshev.T ℤ n).eval a.x := by
  rw [← zpow_natCast]
  exact y_zpow_smul_eq_chebyshev a s n

/-- Chebyshev representation of the $X$-coordinate along an $\mathbb{N}$-indexed
`PaperLib.NumberTheory.Pell.parityStepSol D`-orbit in
`PaperLib.NumberTheory.Pell.GenSolution D N`. -/
theorem x_pow_smul_parityStepSol_eq_chebyshev {D N : ℤ} (s : GenSolution D N) (n : ℕ) :
    (parityStepSol D ^ n • s).x =
      s.x * (Polynomial.Chebyshev.T ℤ n).eval (parityStepX D) +
        D * s.y * parityStepY D *
          (Polynomial.Chebyshev.U ℤ ((n : ℤ) - 1)).eval (parityStepX D) := by
  rw [parityStepX_def, parityStepY_def]
  exact x_pow_smul_eq_chebyshev (parityStepSol D) s n

/-- Chebyshev representation of the $Y$-coordinate along an $\mathbb{N}$-indexed
`PaperLib.NumberTheory.Pell.parityStepSol D`-orbit in
`PaperLib.NumberTheory.Pell.GenSolution D N`. -/
theorem y_pow_smul_parityStepSol_eq_chebyshev {D N : ℤ} (s : GenSolution D N) (n : ℕ) :
    (parityStepSol D ^ n • s).y =
      s.x * parityStepY D * (Polynomial.Chebyshev.U ℤ ((n : ℤ) - 1)).eval (parityStepX D) +
        s.y * (Polynomial.Chebyshev.T ℤ n).eval (parityStepX D) := by
  rw [parityStepX_def, parityStepY_def]
  exact y_pow_smul_eq_chebyshev (parityStepSol D) s n

end GenSolution

end GenSolutionChebyshev

section MonotonicityAndMinimality

private lemma y_pow_nonneg {D : ℤ} {a : Solution₁ D} (hax : 0 < a.x) (hay : 0 < a.y) :
    ∀ n : ℕ, 0 ≤ (a ^ n).y
  | 0 => by simp
  | n + 1 => (Solution₁.y_pow_succ_pos hax hay n).le

namespace Solution₁

/-- For any $a \in \mathrm{Solution₁}(D)$ with $a_x > 1$ and $a_y > 0$, the sequence
$n \mapsto (a^n)_x$ on $\mathbb{N}$ is strictly increasing. -/
theorem x_pow_strictMono {D : ℤ} {a : _root_.Pell.Solution₁ D} (hax : 1 < a.x) (hay : 0 < a.y) :
    StrictMono fun n : ℕ ↦ (a ^ n).x := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hD : 0 < D := _root_.Pell.Solution₁.d_pos_of_one_lt_x hax
  have h1 : (a ^ n).x < (a ^ n).x * a.x :=
    lt_mul_of_one_lt_right (_root_.Pell.Solution₁.x_pow_pos (zero_lt_one.trans hax) n) hax
  have h2 : 0 ≤ D * ((a ^ n).y * a.y) :=
    mul_nonneg hD.le (mul_nonneg (y_pow_nonneg (zero_lt_one.trans hax) hay n) hay.le)
  rw [pow_succ, _root_.Pell.Solution₁.x_mul]
  linarith

/-- For any $a \in \mathrm{Solution₁}(D)$ with $a_x > 1$ and $a_y > 0$, the sequence
$n \mapsto (a^n)_y$ on $\mathbb{N}$ is strictly increasing. -/
theorem y_pow_strictMono {D : ℤ} {a : _root_.Pell.Solution₁ D} (hax : 1 < a.x) (hay : 0 < a.y) :
    StrictMono fun n : ℕ ↦ (a ^ n).y := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have h1 : 0 < (a ^ n).x * a.y :=
    mul_pos (_root_.Pell.Solution₁.x_pow_pos (zero_lt_one.trans hax) n) hay
  have h2 : (a ^ n).y ≤ (a ^ n).y * a.x :=
    le_mul_of_one_le_right (y_pow_nonneg (zero_lt_one.trans hax) hay n) hax.le
  rw [pow_succ, _root_.Pell.Solution₁.y_mul]
  linarith

end Solution₁

private lemma isFundamental_of_x_lt_two_mul_bound {D B : ℤ} (hD : 2 ≤ D) (hBD : B ≤ D)
    {a : Solution₁ D} (hax : 1 < a.x) (hay : 0 < a.y) (hlt : a.x < 2 * B + 1) :
    IsFundamental a := by
  have hsq : ¬ IsSquare D := Solution₁.d_nonsquare_of_one_lt_x hax
  have hf : IsFundamental (fundOneSol D) := isFundamental_fundOneSol hD hsq
  obtain ⟨k, hk⟩ := hf.eq_pow_of_nonneg (zero_lt_one.trans hax) hay.le
  rcases k with _ | _ | m
  · have hax1 : a.x = 1 := by rw [hk, pow_zero, Solution₁.x_one]
    omega
  · rwa [hk, pow_one]
  · exfalso
    have hf2x : (fundOneSol D ^ 2).x = 2 * (fundOneSol D).x ^ 2 - 1 := by
      rw [Solution₁.x_pow_eq_chebyshevT, Nat.cast_ofNat, Polynomial.Chebyshev.T_two]
      simp
    have hfy2 : 1 ≤ (fundOneSol D).y ^ 2 := one_le_pow₀ (by linarith [hf.2.1])
    have hfx2 : 1 + B ≤ (fundOneSol D).x ^ 2 := by
      have hprop := (fundOneSol D).prop_x
      nlinarith
    have hmono := (Solution₁.x_pow_strictMono hf.1 hf.2.1).monotone (show 2 ≤ m + 2 by omega)
    rw [← hk] at hmono
    omega

/-- Minimality criterion: for $D \ge 2$, any $a \in \mathrm{Solution₁}(D)$ with $a_x > 1$,
$a_y > 0$, and $a_x < 2 D + 1$ is fundamental. -/
theorem isFundamental_of_x_lt_two_mul_d_add_one {D : ℤ} (hD : 2 ≤ D) {a : Solution₁ D}
    (hax : 1 < a.x) (hay : 0 < a.y) (hlt : a.x < 2 * D + 1) : IsFundamental a :=
  isFundamental_of_x_lt_two_mul_bound hD le_rfl hax hay hlt

/-- Minimality criterion via an integer lower bound $s \ge 1$ with $s^2 \le D$: any
$a \in \mathrm{Solution₁}(D)$ with $a_x > 1$, $a_y > 0$, and $a_x < 2 s^2 + 1$ is fundamental. -/
theorem isFundamental_of_x_lt_two_mul_sq {D s : ℤ} (hs : 1 ≤ s) (hsD : s ^ 2 ≤ D)
    {a : Solution₁ D} (hax : 1 < a.x) (hay : 0 < a.y) (hlt : a.x < 2 * s ^ 2 + 1) :
    IsFundamental a := by
  have hsq : ¬ IsSquare D := Solution₁.d_nonsquare_of_one_lt_x hax
  have hne1 : (1 : ℤ) ≠ D := by
    rintro rfl
    exact hsq ⟨1, by ring⟩
  have hD : 2 ≤ D := lt_of_le_of_ne (le_trans (one_le_pow₀ hs) hsD) hne1
  exact isFundamental_of_x_lt_two_mul_bound hD hsD hax hay hlt

/-- Finite-$y$ minimality criterion: for $D \ge 2$, if $a \in \mathrm{Solution₁}(D)$ satisfies
$a_x > 1$, $a_y > 0$, and no integer $y$ with $1 \le y < a_y$ solves $x^2 - D y^2 = 1$, then $a$ is
fundamental. -/
theorem isFundamental_of_forall_y_lt {D : ℤ} (hD : 2 ≤ D) {a : Solution₁ D}
    (hax : 1 < a.x) (hay : 0 < a.y)
    (hmin : ∀ y : ℤ, 1 ≤ y → y < a.y → ¬ ∃ x : ℤ, x ^ 2 - D * y ^ 2 = 1) :
    IsFundamental a := by
  have hsq : ¬ IsSquare D := Solution₁.d_nonsquare_of_one_lt_x hax
  have hf : IsFundamental (fundOneSol D) := isFundamental_fundOneSol hD hsq
  have hy_le : (fundOneSol D).y ≤ a.y := hf.y_le_y hax hay
  have hy_eq : (fundOneSol D).y = a.y := by
    refine le_antisymm hy_le ?_
    by_contra! hlt
    exact hmin (fundOneSol D).y hf.2.1 hlt ⟨(fundOneSol D).x, (fundOneSol D).prop⟩
  have hx_eq : (fundOneSol D).x = a.x := by
    have hsq_eq : (fundOneSol D).x ^ 2 = a.x ^ 2 := by
      have hfp := (fundOneSol D).prop
      have hap := a.prop
      rw [hy_eq] at hfp
      linarith
    exact (sq_eq_sq₀ hf.x_pos.le (zero_lt_one.trans hax).le).mp hsq_eq
  have heq : a = fundOneSol D := Solution₁.ext hx_eq.symm hy_eq.symm
  rwa [heq]

/-- Concrete witness at $D = 3$: $(2, 1)$ is fundamental in `Pell.Solution₁ 3` via
`PaperLib.NumberTheory.Pell.isFundamental_of_x_lt_two_mul_d_add_one`. -/
theorem isFundamental_three_two_one :
    IsFundamental (Solution₁.mk (d := 3) 2 1 (by decide)) :=
  isFundamental_of_x_lt_two_mul_d_add_one (by decide)
    (by rw [Solution₁.x_mk]; decide) (by rw [Solution₁.y_mk]; decide)
    (by rw [Solution₁.x_mk]; decide)

/-- Concrete Chebyshev evaluation check at $D = 3$, $N = -2$, $a = (2, 1)$, $s = (1, 1)$,
and $n = 3$: $T_3(2) = 26$, $U_2(2) = 15$, and $(a^3 \cdot s) = (71, 41)$. -/
theorem chebyshev_eval_three_neg_two :
    (Polynomial.Chebyshev.T ℤ 3).eval (2 : ℤ) = 26 ∧
      (Polynomial.Chebyshev.U ℤ 2).eval (2 : ℤ) = 15 ∧
      (Solution₁.mk (d := 3) 2 1 (by decide) ^ 3 •
        GenSolution.mk (D := 3) (N := -2) 1 1 (by decide)).x = 71 ∧
      (Solution₁.mk (d := 3) 2 1 (by decide) ^ 3 •
        GenSolution.mk (D := 3) (N := -2) 1 1 (by decide)).y = 41 := by
  have hT2 : (Polynomial.Chebyshev.T ℤ 2).eval (2 : ℤ) = 7 := by
    rw [Polynomial.Chebyshev.T_two]
    norm_num
  have hT3 : (Polynomial.Chebyshev.T ℤ 3).eval (2 : ℤ) = 26 := by
    rw [show (3 : ℤ) = 1 + 2 by ring, Polynomial.Chebyshev.T_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      show (1 : ℤ) + 1 = 2 by ring, hT2, Polynomial.Chebyshev.T_one]
    norm_num
  have hU2 : (Polynomial.Chebyshev.U ℤ 2).eval (2 : ℤ) = 15 := by
    rw [Polynomial.Chebyshev.U_two]
    norm_num
  let a : Solution₁ 3 := Solution₁.mk 2 1 (by decide)
  let s : GenSolution 3 (-2) := GenSolution.mk 1 1 (by decide)
  have hx : (a ^ 3 • s).x = 71 := by
    rw [GenSolution.x_pow_smul_eq_chebyshev]
    simp only [a, s, Solution₁.x_mk, Solution₁.y_mk, GenSolution.x_mk, GenSolution.y_mk,
      Nat.cast_ofNat]
    rw [hT3, show (3 : ℤ) - 1 = 2 by ring, hU2]
    norm_num
  have hy : (a ^ 3 • s).y = 41 := by
    rw [GenSolution.y_pow_smul_eq_chebyshev]
    simp only [a, s, Solution₁.x_mk, Solution₁.y_mk, GenSolution.x_mk, GenSolution.y_mk,
      Nat.cast_ofNat]
    rw [hT3, show (3 : ℤ) - 1 = 2 by ring, hU2]
    norm_num
  exact ⟨hT3, hU2, hx, hy⟩

end MonotonicityAndMinimality

end PaperLib.NumberTheory.Pell
