module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Pell

import Mathlib.Tactic.IntervalCases
import PaperLib.NumberTheory.Zsqrtd.SignedPell

/-!
# Generalized Pell Equations, Square-Divisor Reduction, and Parity Theory

This module develops the foundational arithmetic of generalized Pell equations $X^2 - D Y^2 = N$
over $\mathbb{Z}$, the bundled solution carrier `PaperLib.NumberTheory.Pell.GenSolution D N` with
its `Pell.Solution₁ D`-action, real radical power propagation and second-order linear recurrences,
positive-orbit monotonicity and fundamental-domain descent, square-divisor reduction $k = c^2 k'$,
unit-norm parity laws, and the canonical fundamental solution
`PaperLib.NumberTheory.Pell.fundOneSol D` and parity-preserving step
`PaperLib.NumberTheory.Pell.parityStepSol D`.

## Main declarations

- `PaperLib.NumberTheory.Pell.IsGeneralizedSol`,
  `PaperLib.NumberTheory.Pell.isGeneralizedSol_def`,
  `PaperLib.NumberTheory.Pell.isGeneralizedSol_iff`,
  `PaperLib.NumberTheory.Pell.instDecidableIsGeneralizedSol`,
  `PaperLib.NumberTheory.Pell.IsGeneralizedSol.neg_left`,
  `PaperLib.NumberTheory.Pell.IsGeneralizedSol.neg_right`,
  `PaperLib.NumberTheory.Pell.IsGeneralizedSol.abs`,
  `PaperLib.NumberTheory.Pell.IsGeneralizedSol.mul`,
  `PaperLib.NumberTheory.Pell.IsGeneralizedSol.mul_solution₁`,
  `PaperLib.NumberTheory.Pell.isGeneralizedSol_iff_norm_eq`,
  `PaperLib.NumberTheory.Pell.exists_isGeneralizedSol`,
  `PaperLib.NumberTheory.Pell.exists_not_isGeneralizedSol`: integer solution predicate
  for $X^2 - D Y^2 = N$ with symmetries, multiplicative closure, norm bridge, action of
  `Pell.Solution₁ D`, and domain witnesses.
- `PaperLib.NumberTheory.Pell.GenSolution`, `PaperLib.NumberTheory.Pell.GenSolution.x`,
  `PaperLib.NumberTheory.Pell.GenSolution.y`, `PaperLib.NumberTheory.Pell.GenSolution.prop`,
  `PaperLib.NumberTheory.Pell.GenSolution.mk`, `PaperLib.NumberTheory.Pell.GenSolution.conj`,
  `PaperLib.NumberTheory.Pell.GenSolution.instMulActionSolution₁`:
  bundled carrier in $\mathbb{Z}[\sqrt{D}]$ of norm $N$ with conjugation, negation,
  `Pell.Solution₁ D`-action, and coordinate `@[simp, grind =]` API.
- `PaperLib.NumberTheory.Pell.GenSolution.re_add_im_sqrt_zpow_smul`,
  `PaperLib.NumberTheory.Pell.GenSolution.x_add_two_smul`,
  `PaperLib.NumberTheory.Pell.GenSolution.y_add_two_smul`,
  `PaperLib.NumberTheory.Pell.GenSolution.x_sq_smul`,
  `PaperLib.NumberTheory.Pell.GenSolution.y_sq_smul`,
  `PaperLib.NumberTheory.Pell.Solution₁.x_zpow_eq_radical`,
  `PaperLib.NumberTheory.Pell.Solution₁.y_zpow_eq_radical`: real radical power expansions and
  second-order linear recurrences along `Pell.Solution₁ D`-orbits.
- `PaperLib.NumberTheory.Pell.GenSolution.one_le_x_pow_smul`,
  `PaperLib.NumberTheory.Pell.GenSolution.one_le_y_pow_smul`,
  `PaperLib.NumberTheory.Pell.GenSolution.x_pow_smul_strictMono`,
  `PaperLib.NumberTheory.Pell.GenSolution.y_pow_smul_strictMono`,
  `PaperLib.NumberTheory.Pell.GenSolution.exists_minimal_pos_of_pos`,
  `PaperLib.NumberTheory.Pell.GenSolution.exists_minimal_pos_of_neg`,
  `PaperLib.NumberTheory.Pell.GenSolution.exists_minimal_pos`,
  `PaperLib.NumberTheory.Pell.GenSolution.isGeneralizedSol_pos_iff_exists_pow_smul`,
  `PaperLib.NumberTheory.Pell.GenSolution.pow_smul_modEq_add`,
  `PaperLib.NumberTheory.Pell.GenSolution.pow_smul_modEq_mod`:
  positive-orbit positivity, strict monotonicity, fundamental-domain descent, positive-solution
  parameterization, and modular periodicity along `Pell.Solution₁ D`-orbits.
- `PaperLib.NumberTheory.Pell.isGeneralizedSol_mul_sq_iff`,
  `PaperLib.NumberTheory.Pell.solution₁_mul_sq_iff`,
  `PaperLib.NumberTheory.Pell.exists_pos_pow_dvd_y_of_sq_mul`,
  `PaperLib.NumberTheory.Pell.exists_min_pos_pow_dvd_y_of_sq_mul`,
  `PaperLib.NumberTheory.Pell.isFundamental_of_sq_mul`,
  `PaperLib.NumberTheory.Pell.exists_isFundamental_of_sq_mul`: reduction of
  $X^2 - c^2 k' Y^2 = N$ to $X^2 - k' (c Y)^2 = N$ and construction of the fundamental
  solution of `Pell.Solution₁ (c ^ 2 * k')` from the least positive power $m \ge 1$ with
  $c \mid (a'^m)_y$.
- `PaperLib.NumberTheory.Pell.not_even_x_and_even_y`,
  `PaperLib.NumberTheory.Pell.odd_x_of_even_d`,
  `PaperLib.NumberTheory.Pell.odd_x_iff_even_y_of_odd_d`,
  `PaperLib.NumberTheory.Pell.eight_dvd_of_odd_x_odd_y`,
  `PaperLib.NumberTheory.Pell.not_odd_x_and_odd_y_of_smul`: parity constraints on
  `x ^ 2 - D * y ^ 2 = 1` and preservation of joint oddness under `Pell.Solution₁ D`-action.
- `PaperLib.NumberTheory.Pell.fundOneSol`, `PaperLib.NumberTheory.Pell.fundOneX`,
  `PaperLib.NumberTheory.Pell.fundOneY`, `PaperLib.NumberTheory.Pell.isFundamental_fundOneSol`,
  `PaperLib.NumberTheory.Pell.eq_fundOneSol_of_isFundamental`,
  `PaperLib.NumberTheory.Pell.parityStepSol`, `PaperLib.NumberTheory.Pell.parityStepX`,
  `PaperLib.NumberTheory.Pell.parityStepY`, `PaperLib.NumberTheory.Pell.one_lt_parityStepX`,
  `PaperLib.NumberTheory.Pell.parityStepY_pos`,
  `PaperLib.NumberTheory.Pell.not_odd_parityStepX_and_odd_parityStepY`,
  `PaperLib.NumberTheory.Pell.odd_smul_parityStepSol_iff`,
  `PaperLib.NumberTheory.Pell.exists_pow_of_not_odd_and_odd`: canonical fundamental solution of
  $x^2 - D y^2 = 1$ and minimal positive parity-preserving Pell step.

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

section GeneralizedSol

/-- An integer pair $(X, Y) \in \mathbb{Z}^2$ solves the generalized Pell equation
$X^2 - D Y^2 = N$ for integers $D, N \in \mathbb{Z}$. -/
@[expose] def IsGeneralizedSol (D N X Y : ℤ) : Prop := X ^ 2 - D * Y ^ 2 = N

/-- Definitional equality unfolding `PaperLib.NumberTheory.Pell.IsGeneralizedSol`. -/
lemma isGeneralizedSol_def (D N X Y : ℤ) :
    IsGeneralizedSol D N X Y = (X ^ 2 - D * Y ^ 2 = N) := rfl

/-- Characterizing equivalence for `PaperLib.NumberTheory.Pell.IsGeneralizedSol`. -/
@[simp, grind =]
lemma isGeneralizedSol_iff {D N X Y : ℤ} :
    IsGeneralizedSol D N X Y ↔ X ^ 2 - D * Y ^ 2 = N := Iff.rfl

/-- Decidability of `PaperLib.NumberTheory.Pell.IsGeneralizedSol` on $\mathbb{Z}$. -/
instance instDecidableIsGeneralizedSol (D N X Y : ℤ) :
    Decidable (IsGeneralizedSol D N X Y) :=
  inferInstanceAs (Decidable (X ^ 2 - D * Y ^ 2 = N))

/-- Positive witness for `PaperLib.NumberTheory.Pell.IsGeneralizedSol`:
$(5, 3)$ solves $X^2 - 2 Y^2 = 7$. -/
lemma exists_isGeneralizedSol :
    ∃ D N X Y : ℤ, 2 ≤ D ∧ 1 < N ∧ X ≠ Y ∧ Y ≠ 0 ∧ IsGeneralizedSol D N X Y :=
  ⟨2, 7, 5, 3, by decide, by decide, by decide, by decide, by rw [isGeneralizedSol_iff]; decide⟩

/-- Negative witness for `PaperLib.NumberTheory.Pell.IsGeneralizedSol`:
$(4, 3)$ fails $X^2 - 2 Y^2 = 7$. -/
lemma exists_not_isGeneralizedSol : ∃ D N X Y : ℤ, ¬ IsGeneralizedSol D N X Y :=
  ⟨2, 7, 4, 3, by rw [isGeneralizedSol_iff]; decide⟩

/-- Negating the $X$-coordinate preserves `PaperLib.NumberTheory.Pell.IsGeneralizedSol`. -/
lemma IsGeneralizedSol.neg_left {D N X Y : ℤ} (h : IsGeneralizedSol D N X Y) :
    IsGeneralizedSol D N (-X) Y := by
  simpa [isGeneralizedSol_iff] using h

/-- Negating the $Y$-coordinate preserves `PaperLib.NumberTheory.Pell.IsGeneralizedSol`. -/
lemma IsGeneralizedSol.neg_right {D N X Y : ℤ} (h : IsGeneralizedSol D N X Y) :
    IsGeneralizedSol D N X (-Y) := by
  simpa [isGeneralizedSol_iff] using h

/-- Multiplying a generalized Pell solution $(X, Y)$ by a unit Pell solution
$a \in \mathrm{Solution₁}(D)$ via $(X + Y\sqrt{D})(a_x + a_y\sqrt{D})$ preserves
$X^2 - D Y^2 = N$. -/
lemma IsGeneralizedSol.mul_solution₁ {D N X Y : ℤ} (h : IsGeneralizedSol D N X Y)
    (a : Solution₁ D) :
    IsGeneralizedSol D N (X * a.x + D * Y * a.y) (X * a.y + Y * a.x) := by
  rw [isGeneralizedSol_iff] at h ⊢
  have hid : (X * a.x + D * Y * a.y) ^ 2 - D * (X * a.y + Y * a.x) ^ 2 =
      (X ^ 2 - D * Y ^ 2) * (a.x ^ 2 - D * a.y ^ 2) := by ring
  rw [hid, h, a.prop, mul_one]

/-- Taking absolute values of both coordinates preserves
`PaperLib.NumberTheory.Pell.IsGeneralizedSol`. -/
lemma IsGeneralizedSol.abs {D N X Y : ℤ} (h : IsGeneralizedSol D N X Y) :
    IsGeneralizedSol D N |X| |Y| := by
  simpa [isGeneralizedSol_iff, sq_abs] using h

/-- Multiplicative closure of `PaperLib.NumberTheory.Pell.IsGeneralizedSol` under
$\mathbb{Z}[\sqrt{D}]$-product, multiplying norm constants $N_1$ and $N_2$. -/
lemma IsGeneralizedSol.mul {D N₁ N₂ X₁ Y₁ X₂ Y₂ : ℤ}
    (h₁ : IsGeneralizedSol D N₁ X₁ Y₁) (h₂ : IsGeneralizedSol D N₂ X₂ Y₂) :
    IsGeneralizedSol D (N₁ * N₂)
      (X₁ * X₂ + D * Y₁ * Y₂) (X₁ * Y₂ + Y₁ * X₂) := by
  rw [isGeneralizedSol_iff] at h₁ h₂ ⊢
  linear_combination (X₂ ^ 2 - D * Y₂ ^ 2) * h₁ + N₁ * h₂

/-- An element $z \in \mathbb{Z}[\sqrt{D}]$ has algebraic norm $N$ iff $(z_{\mathrm{re}},
z_{\mathrm{im}})$ solves `PaperLib.NumberTheory.Pell.IsGeneralizedSol D N`. -/
theorem isGeneralizedSol_iff_norm_eq {D N : ℤ} {z : ℤ√D} :
    IsGeneralizedSol D N z.re z.im ↔ z.norm = N := by
  rw [isGeneralizedSol_iff, Zsqrtd.norm_def]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

end GeneralizedSol

section GenSolution

/-- Bundled solution $(X, Y) \in \mathbb{Z}[\sqrt{D}]$ to the generalized Pell equation
$X^2 - D Y^2 = N$. -/
@[ext]
structure GenSolution (D N : ℤ) where
  ofVal ::
  /-- Underlying quadratic integer $X + Y\sqrt{D} \in \mathbb{Z}[\sqrt{D}]$. -/
  val : ℤ√D
  /-- Norm identity $\mathrm{norm}(\mathrm{val}) = N$. -/
  norm_eq : val.norm = N
  deriving DecidableEq

namespace GenSolution

/-- Canonical coercion from `PaperLib.NumberTheory.Pell.GenSolution D N` to the ambient
quadratic ring `ℤ√D`. -/
instance instCoeOutZsqrtd {D N : ℤ} : CoeOut (GenSolution D N) (ℤ√D) where
  coe := GenSolution.val

/-- The $X$-coordinate of a generalized Pell solution $X + Y\sqrt{D}$. -/
@[expose] protected def x {D N : ℤ} (s : GenSolution D N) : ℤ := (s : ℤ√D).re

/-- The $Y$-coordinate of a generalized Pell solution $X + Y\sqrt{D}$. -/
@[expose] protected def y {D N : ℤ} (s : GenSolution D N) : ℤ := (s : ℤ√D).im

/-- Proof that `(s.x, s.y)` satisfies $X^2 - D Y^2 = N$. -/
theorem prop {D N : ℤ} (s : GenSolution D N) : s.x ^ 2 - D * s.y ^ 2 = N := by
  have h := s.norm_eq
  rw [Zsqrtd.norm_def] at h
  calc s.x ^ 2 - D * s.y ^ 2
      = s.val.re * s.val.re - D * s.val.im * s.val.im := by
        dsimp [GenSolution.x, GenSolution.y]; ring
    _ = N := h

/-- Predicate form `IsGeneralizedSol D N s.x s.y` for a bundled `GenSolution D N`. -/
lemma isGeneralizedSol {D N : ℤ} (s : GenSolution D N) : IsGeneralizedSol D N s.x s.y :=
  s.prop

/-- Alternative form of `prop` expressing `s.x ^ 2 = N + D * s.y ^ 2`. -/
lemma prop_x {D N : ℤ} (s : GenSolution D N) : s.x ^ 2 = N + D * s.y ^ 2 := by
  linarith [s.prop]

/-- Alternative form of `prop` expressing `D * s.y ^ 2 = s.x ^ 2 - N`. -/
lemma prop_y {D N : ℤ} (s : GenSolution D N) : D * s.y ^ 2 = s.x ^ 2 - N := by
  linarith [s.prop]

/-- Extensionality for `PaperLib.NumberTheory.Pell.GenSolution D N` in terms of `.x` and `.y`
coordinates. -/
lemma ext_coords {D N : ℤ} {s t : GenSolution D N} (hx : s.x = t.x) (hy : s.y = t.y) :
    s = t :=
  GenSolution.ext (Zsqrtd.ext hx hy)

/-- Construct a `PaperLib.NumberTheory.Pell.GenSolution D N` from integers $X, Y$ satisfying
$X^2 - D Y^2 = N$. -/
@[expose] def mk {D N : ℤ} (X Y : ℤ) (h : X ^ 2 - D * Y ^ 2 = N) : GenSolution D N where
  val := ⟨X, Y⟩
  norm_eq := by
    rw [Zsqrtd.norm_def]
    linear_combination h

@[simp, grind =]
lemma x_mk {D N : ℤ} (X Y : ℤ) (h : X ^ 2 - D * Y ^ 2 = N) : (mk X Y h).x = X := rfl

@[simp, grind =]
lemma y_mk {D N : ℤ} (X Y : ℤ) (h : X ^ 2 - D * Y ^ 2 = N) : (mk X Y h).y = Y := rfl

@[simp, grind =]
lemma coe_mk {D N : ℤ} (X Y : ℤ) (h : X ^ 2 - D * Y ^ 2 = N) :
    ((mk X Y h : GenSolution D N) : ℤ√D) = ⟨X, Y⟩ := rfl

/-- Domain-authentic inhabitant witness for `PaperLib.NumberTheory.Pell.GenSolution`:
$(5, 3) \in \mathrm{GenSolution}(2, 7)$. -/
lemma exists_genSolution : ∃ s : GenSolution 2 7, s.x ≠ s.y ∧ s.y ≠ 0 :=
  ⟨mk 5 3 (by decide), by decide, by decide⟩

/-- Negation $(X, Y) \mapsto (-X, -Y)$ on `PaperLib.NumberTheory.Pell.GenSolution D N`. -/
instance instNeg {D N : ℤ} : Neg (GenSolution D N) where
  neg s := ⟨-s.val, by simp [s.norm_eq]⟩

@[simp, grind =]
lemma x_neg {D N : ℤ} (s : GenSolution D N) : (-s).x = -s.x := rfl

@[simp, grind =]
lemma y_neg {D N : ℤ} (s : GenSolution D N) : (-s).y = -s.y := rfl

@[simp, grind =]
lemma coe_neg {D N : ℤ} (s : GenSolution D N) :
    ((-s : GenSolution D N) : ℤ√D) = -(s : ℤ√D) := rfl

/-- Galois conjugation $(X, Y) \mapsto (X, -Y)$ on `PaperLib.NumberTheory.Pell.GenSolution D N`. -/
@[expose] def conj {D N : ℤ} (s : GenSolution D N) : GenSolution D N :=
  ⟨⟨s.x, -s.y⟩, by
    simpa [Zsqrtd.norm_def, GenSolution.x, GenSolution.y, mul_neg, neg_mul] using s.norm_eq⟩

@[simp, grind =]
lemma x_conj {D N : ℤ} (s : GenSolution D N) : s.conj.x = s.x := rfl

@[simp, grind =]
lemma y_conj {D N : ℤ} (s : GenSolution D N) : s.conj.y = -s.y := rfl

@[simp, grind =]
lemma coe_conj {D N : ℤ} (s : GenSolution D N) :
    ((s.conj : GenSolution D N) : ℤ√D) = star (s : ℤ√D) := rfl

@[simp, grind =]
lemma conj_conj {D N : ℤ} (s : GenSolution D N) : s.conj.conj = s := by
  ext <;> simp

@[simp, grind =]
lemma neg_conj {D N : ℤ} (s : GenSolution D N) : (-s).conj = -s.conj := by
  ext <;> simp

/-- Scalar action of `Pell.Solution₁ D` on `PaperLib.NumberTheory.Pell.GenSolution D N` via
multiplication in $\mathbb{Z}[\sqrt{D}]$. -/
instance instSMulSolution₁ {D N : ℤ} : SMul (Solution₁ D) (GenSolution D N) where
  smul a s := ⟨(a : ℤ√D) * (s : ℤ√D), by
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_eq_one_iff_mem_unitary.mpr a.property, one_mul, s.norm_eq]⟩

@[simp, grind =]
lemma x_smul {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) :
    (a • s).x = a.x * s.x + D * a.y * s.y := rfl

@[simp, grind =]
lemma y_smul {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) :
    (a • s).y = a.x * s.y + a.y * s.x := rfl

@[simp, grind =]
lemma coe_smul {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) :
    ((a • s : GenSolution D N) : ℤ√D) = (a : ℤ√D) * (s : ℤ√D) := rfl

/-- Multiplicative group action of `Pell.Solution₁ D` on
`PaperLib.NumberTheory.Pell.GenSolution D N`. -/
instance instMulActionSolution₁ {D N : ℤ} :
    MulAction (Solution₁ D) (GenSolution D N) where
  one_smul s := GenSolution.ext (by
    rw [coe_smul]
    change ((1 : Solution₁ D) : ℤ√D) * (s : ℤ√D) = (s : ℤ√D)
    have h1 : ((1 : Solution₁ D) : ℤ√D) = 1 := rfl
    rw [h1, one_mul])
  mul_smul a b s := GenSolution.ext (by
    rw [coe_smul, coe_smul, coe_smul]
    have hmul : ((a * b : Solution₁ D) : ℤ√D) = (a : ℤ√D) * (b : ℤ√D) := rfl
    rw [hmul, mul_assoc])

@[simp, grind =]
lemma neg_smul {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) :
    (-a) • s = -(a • s) :=
  GenSolution.ext (by
    have hneg : ((-a : Solution₁ D) : ℤ√D) = -(a : ℤ√D) := rfl
    rw [coe_smul, coe_neg, coe_smul, hneg, neg_mul])

@[simp, grind =]
lemma smul_neg {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) :
    a • (-s) = -(a • s) :=
  GenSolution.ext (by rw [coe_smul, coe_neg, coe_neg, coe_smul, mul_neg])

end GenSolution

end GenSolution

private lemma coe_mul_solution₁ {D : ℤ} (a b : Solution₁ D) :
    ((a * b : Solution₁ D) : ℤ√D) = (a : ℤ√D) * (b : ℤ√D) := rfl

private lemma coe_pow_solution₁ {D : ℤ} (a : Solution₁ D) :
    ∀ n : ℕ, ((a ^ n : Solution₁ D) : ℤ√D) = (a : ℤ√D) ^ n
  | 0 => rfl
  | n + 1 => by rw [pow_succ, coe_mul_solution₁, coe_pow_solution₁ a n, pow_succ]

section BranchAndRecurrence

namespace GenSolution

private lemma coe_zpow_solution₁ {D : ℤ} (a : Solution₁ D) :
    ∀ n : ℤ, ((a ^ n : Solution₁ D) : ℤ√D) =
      match n with
      | Int.ofNat k => (a : ℤ√D) ^ k
      | Int.negSucc k => ((a⁻¹ : Solution₁ D) : ℤ√D) ^ (k + 1)
  | Int.ofNat k => by rw [Int.ofNat_eq_natCast, zpow_natCast, coe_pow_solution₁]
  | Int.negSucc k => by rw [zpow_negSucc, ← inv_pow, coe_pow_solution₁]

/-- Real radical power propagation along a `Pell.Solution₁ D`-orbit for $D \ge 0$:
$(a^n \cdot s)_x + (a^n \cdot s)_y \sqrt{D} = (s_x + s_y \sqrt{D})(a_x + a_y \sqrt{D})^n$. -/
theorem re_add_im_sqrt_zpow_smul {D N : ℤ} (hD : 0 ≤ D) (a : Solution₁ D)
    (s : GenSolution D N) (n : ℤ) :
    ((a ^ n • s).x : ℝ) + ((a ^ n • s).y : ℝ) * Real.sqrt D =
      ((s.x : ℝ) + (s.y : ℝ) * Real.sqrt D) *
        ((a.x : ℝ) + (a.y : ℝ) * Real.sqrt D) ^ n := by
  let φ : ℤ√D →+* ℝ :=
    Zsqrtd.lift ⟨Real.sqrt D, by rw [← sq, Real.sq_sqrt (by exact_mod_cast hD)]⟩
  have hφ_def : ∀ z : ℤ√D, φ z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt D := fun z ↦ rfl
  have hφ_inv : φ ((a⁻¹ : Solution₁ D) : ℤ√D) = (φ (a : ℤ√D))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul]
    have hmul : (((a⁻¹ : Solution₁ D) : ℤ√D) * (a : ℤ√D)) = 1 := by
      change (((a⁻¹ * a : Solution₁ D) : ℤ√D)) = 1
      rw [inv_mul_cancel]; rfl
    rw [hmul, map_one]
  have hφ_pow : φ ((a ^ n : Solution₁ D) : ℤ√D) = (φ (a : ℤ√D)) ^ n := by
    rw [coe_zpow_solution₁]
    cases n with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, map_pow]
    | negSucc k =>
      rw [zpow_negSucc, map_pow, hφ_inv, inv_pow]
  calc ((a ^ n • s).x : ℝ) + ((a ^ n • s).y : ℝ) * Real.sqrt D
      = φ ((a ^ n • s : GenSolution D N) : ℤ√D) := (hφ_def _).symm
    _ = φ (((a ^ n : Solution₁ D) : ℤ√D) * (s : ℤ√D)) := by rw [coe_smul]
    _ = φ ((a ^ n : Solution₁ D) : ℤ√D) * φ (s : ℤ√D) := map_mul φ _ _
    _ = φ (s : ℤ√D) * (φ (a : ℤ√D)) ^ n := by rw [hφ_pow, mul_comm]
    _ = ((s.x : ℝ) + (s.y : ℝ) * Real.sqrt D) *
          ((a.x : ℝ) + (a.y : ℝ) * Real.sqrt D) ^ n := rfl

private lemma coe_sq_solution₁ {D : ℤ} (a : Solution₁ D) :
    (a : ℤ√D) ^ 2 = ((2 * a.x : ℤ) : ℤ√D) * (a : ℤ√D) - 1 := by
  have hprop := a.prop
  ext
  · simp only [sq, Zsqrtd.re_mul, Zsqrtd.re_sub, Zsqrtd.re_intCast, Zsqrtd.re_one,
      Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero]
    change a.x * a.x + D * a.y * a.y = 2 * a.x * a.x - 1
    linear_combination -hprop
  · simp only [sq, Zsqrtd.im_mul, Zsqrtd.im_sub, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
      Zsqrtd.im_one, zero_mul, add_zero, sub_zero]
    change a.x * a.y + a.y * a.x = 2 * a.x * a.y
    ring

private lemma coe_two_smul {D N : ℤ} (a : Solution₁ D) (t : GenSolution D N) :
    ((a ^ 2 • t : GenSolution D N) : ℤ√D) =
      ((2 * a.x : ℤ) : ℤ√D) * ((a • t : GenSolution D N) : ℤ√D) - (t : ℤ√D) := by
  rw [coe_smul, coe_smul, coe_pow_solution₁, coe_sq_solution₁, sub_mul, one_mul, mul_assoc]

/-- Second-order linear recurrence in the $X$-coordinate along a `Pell.Solution₁ D`-orbit:
$(a^{n+2} \cdot s)_x = 2 a_x (a^{n+1} \cdot s)_x - (a^n \cdot s)_x$. -/
theorem x_add_two_smul {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) (n : ℤ) :
    (a ^ (n + 2) • s).x = 2 * a.x * (a ^ (n + 1) • s).x - (a ^ n • s).x := by
  have h2 : a ^ (n + 2) = a ^ 2 * a ^ n := by
    rw [add_comm, zpow_add]; rfl
  have h1 : a ^ (n + 1) = a * a ^ n := by
    rw [add_comm, zpow_add, zpow_one]
  rw [h2, mul_smul, h1, mul_smul]
  have hcoe := congrArg Zsqrtd.re (coe_two_smul a (a ^ n • s))
  simpa [GenSolution.x, Zsqrtd.re_sub, Zsqrtd.re_smul] using hcoe

/-- Second-order linear recurrence in the $Y$-coordinate along a `Pell.Solution₁ D`-orbit:
$(a^{n+2} \cdot s)_y = 2 a_x (a^{n+1} \cdot s)_y - (a^n \cdot s)_y$. -/
theorem y_add_two_smul {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) (n : ℤ) :
    (a ^ (n + 2) • s).y = 2 * a.x * (a ^ (n + 1) • s).y - (a ^ n • s).y := by
  have h2 : a ^ (n + 2) = a ^ 2 * a ^ n := by
    rw [add_comm, zpow_add]; rfl
  have h1 : a ^ (n + 1) = a * a ^ n := by
    rw [add_comm, zpow_add, zpow_one]
  rw [h2, mul_smul, h1, mul_smul]
  have hcoe := congrArg Zsqrtd.im (coe_two_smul a (a ^ n • s))
  simpa [GenSolution.y, Zsqrtd.im_sub, Zsqrtd.im_smul] using hcoe

/-- Explicit $n = 2$ orbit step in the $X$-coordinate:
$(a^2 \cdot s)_x = s_x (a_x^2 + D a_y^2) + 2 D s_y a_x a_y$. -/
theorem x_sq_smul {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) :
    (a ^ 2 • s).x = s.x * (a.x ^ 2 + D * a.y ^ 2) + 2 * D * s.y * a.x * a.y := by
  rw [sq, mul_smul, x_smul, x_smul, y_smul]
  ring

/-- Explicit $n = 2$ orbit step in the $Y$-coordinate:
$(a^2 \cdot s)_y = s_y (a_x^2 + D a_y^2) + 2 s_x a_x a_y$. -/
theorem y_sq_smul {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) :
    (a ^ 2 • s).y = s.y * (a.x ^ 2 + D * a.y ^ 2) + 2 * s.x * a.x * a.y := by
  rw [sq, mul_smul, y_smul, x_smul, y_smul]
  ring

end GenSolution

namespace Solution₁

private lemma zpow_eval_sqrt {D : ℤ} (sgn : ℝ)
    (hsgn : sgn * sgn = (D : ℝ)) (a : _root_.Pell.Solution₁ D) (n : ℤ) :
    ((a ^ n).x : ℝ) + ((a ^ n).y : ℝ) * sgn =
      ((a.x : ℝ) + (a.y : ℝ) * sgn) ^ n := by
  let φ : ℤ√D →+* ℝ := Zsqrtd.lift ⟨sgn, hsgn⟩
  have hφ_def : ∀ z : ℤ√D, φ z = (z.re : ℝ) + (z.im : ℝ) * sgn := fun _ ↦ rfl
  have hφ_inv : φ ((a⁻¹ : _root_.Pell.Solution₁ D) : ℤ√D) = (φ (a : ℤ√D))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul]
    have hmul : (((a⁻¹ : _root_.Pell.Solution₁ D) : ℤ√D) * (a : ℤ√D)) = 1 := by
      change (((a⁻¹ * a : _root_.Pell.Solution₁ D) : ℤ√D)) = 1
      rw [inv_mul_cancel]; rfl
    rw [hmul, map_one]
  calc ((a ^ n).x : ℝ) + ((a ^ n).y : ℝ) * sgn
      = φ ((a ^ n : _root_.Pell.Solution₁ D) : ℤ√D) := (hφ_def _).symm
    _ = (φ (a : ℤ√D)) ^ n := by
      rw [GenSolution.coe_zpow_solution₁]
      cases n with
      | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, map_pow]
      | negSucc k => rw [zpow_negSucc, map_pow, hφ_inv, inv_pow]
    _ = ((a.x : ℝ) + (a.y : ℝ) * sgn) ^ n := rfl

/-- Real radical closed form for the $x$-coordinate of $a^n$ ($a \in \mathrm{Solution₁}(D)$,
$D \ge 0$, $n \in \mathbb{Z}$):
$(a^n)_x = \frac{(a_x + a_y\sqrt{D})^n + (a_x - a_y\sqrt{D})^n}{2}$. -/
theorem x_zpow_eq_radical {D : ℤ} (hD : 0 ≤ D) (a : _root_.Pell.Solution₁ D) (n : ℤ) :
    ((a ^ n).x : ℝ) =
      (((a.x : ℝ) + (a.y : ℝ) * Real.sqrt D) ^ n +
        ((a.x : ℝ) - (a.y : ℝ) * Real.sqrt D) ^ n) / 2 := by
  have h1 := zpow_eval_sqrt (Real.sqrt D)
    (by rw [← sq, Real.sq_sqrt (by exact_mod_cast hD)]) a n
  have h2 := zpow_eval_sqrt (-Real.sqrt D)
    (by rw [neg_mul_neg, ← sq, Real.sq_sqrt (by exact_mod_cast hD)]) a n
  simp only [mul_neg, ← sub_eq_add_neg] at h2
  linarith

/-- Real radical closed form for the $y$-coordinate of $a^n$ ($a \in \mathrm{Solution₁}(D)$,
$D > 0$, $n \in \mathbb{Z}$):
$(a^n)_y = \frac{(a_x + a_y\sqrt{D})^n - (a_x - a_y\sqrt{D})^n}{2\sqrt{D}}$. -/
theorem y_zpow_eq_radical {D : ℤ} (hD : 0 < D) (a : _root_.Pell.Solution₁ D) (n : ℤ) :
    ((a ^ n).y : ℝ) =
      (((a.x : ℝ) + (a.y : ℝ) * Real.sqrt D) ^ n -
        ((a.x : ℝ) - (a.y : ℝ) * Real.sqrt D) ^ n) / (2 * Real.sqrt D) := by
  have h1 := zpow_eval_sqrt (Real.sqrt D)
    (by rw [← sq, Real.sq_sqrt (by exact_mod_cast hD.le)]) a n
  have h2 := zpow_eval_sqrt (-Real.sqrt D)
    (by rw [neg_mul_neg, ← sq, Real.sq_sqrt (by exact_mod_cast hD.le)]) a n
  simp only [mul_neg, ← sub_eq_add_neg] at h2
  have hsq_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hD)).ne'
  field_simp [hsq_ne]
  linarith

end Solution₁

end BranchAndRecurrence

section PositiveOrbitDescent

namespace GenSolution

/-- Forward step recurrence for `(a ^ (n + 1) • s).x`. -/
lemma x_pow_smul_succ {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) (n : ℕ) :
    (a ^ (n + 1) • s).x = a.x * (a ^ n • s).x + D * a.y * (a ^ n • s).y := by
  rw [pow_succ', mul_smul, x_smul]

/-- Forward step recurrence for `(a ^ (n + 1) • s).y`. -/
lemma y_pow_smul_succ {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) (n : ℕ) :
    (a ^ (n + 1) • s).y = a.y * (a ^ n • s).x + a.x * (a ^ n • s).y := by
  rw [pow_succ', mul_smul, y_smul, add_comm]

/-- Addition law for `(a ^ (m + n) • s).x`. -/
lemma x_pow_smul_add {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) (m n : ℕ) :
    (a ^ (m + n) • s).x = (a ^ m).x * (a ^ n • s).x + D * (a ^ m).y * (a ^ n • s).y := by
  rw [pow_add, mul_smul, x_smul]

/-- Addition law for `(a ^ (m + n) • s).y`. -/
lemma y_pow_smul_add {D N : ℤ} (a : Solution₁ D) (s : GenSolution D N) (m n : ℕ) :
    (a ^ (m + n) • s).y = (a ^ m).y * (a ^ n • s).x + (a ^ m).x * (a ^ n • s).y := by
  rw [pow_add, mul_smul, y_smul, add_comm]

private lemma one_le_x_and_y_pow_smul {D N : ℤ} (hD : 0 ≤ D) {a : Solution₁ D}
    (hax : 1 ≤ a.x) (hay : 0 ≤ a.y) {s : GenSolution D N} (hsx : 1 ≤ s.x) (hsy : 1 ≤ s.y) :
    ∀ n : ℕ, 1 ≤ (a ^ n • s).x ∧ 1 ≤ (a ^ n • s).y
  | 0 => by simpa using ⟨hsx, hsy⟩
  | n + 1 => by
    obtain ⟨hx, hy⟩ := one_le_x_and_y_pow_smul hD hax hay hsx hsy n
    have hday : 0 ≤ D * a.y := mul_nonneg hD hay
    rw [x_pow_smul_succ, y_pow_smul_succ]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Positivity of `(a ^ n • s).x` for $D \ge 0$, $a_x \ge 1$, $a_y \ge 0$, $s_x \ge 1$, and
$s_y \ge 1$. -/
theorem one_le_x_pow_smul {D N : ℤ} (hD : 0 ≤ D) {a : Solution₁ D} (hax : 1 ≤ a.x)
    (hay : 0 ≤ a.y) {s : GenSolution D N} (hsx : 1 ≤ s.x) (hsy : 1 ≤ s.y) (n : ℕ) :
    1 ≤ (a ^ n • s).x :=
  (one_le_x_and_y_pow_smul hD hax hay hsx hsy n).1

/-- Positivity of `(a ^ n • s).y` for $D \ge 0$, $a_x \ge 1$, $a_y \ge 0$, $s_x \ge 1$, and
$s_y \ge 1$. -/
theorem one_le_y_pow_smul {D N : ℤ} (hD : 0 ≤ D) {a : Solution₁ D} (hax : 1 ≤ a.x)
    (hay : 0 ≤ a.y) {s : GenSolution D N} (hsx : 1 ≤ s.x) (hsy : 1 ≤ s.y) (n : ℕ) :
    1 ≤ (a ^ n • s).y :=
  (one_le_x_and_y_pow_smul hD hax hay hsx hsy n).2

/-- Strict monotonicity of $n \mapsto (a^n \cdot s)_x$ on $\mathbb{N}$ for $D \ge 2$ and
$a_x, a_y, s_x, s_y \ge 1$. -/
theorem x_pow_smul_strictMono {D N : ℤ} (hD : 2 ≤ D) {a : Solution₁ D} (hax : 1 ≤ a.x)
    (hay : 1 ≤ a.y) {s : GenSolution D N} (hsx : 1 ≤ s.x) (hsy : 1 ≤ s.y) :
    StrictMono fun n : ℕ ↦ (a ^ n • s).x :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have hx := one_le_x_pow_smul (by omega : 0 ≤ D) hax (by omega : 0 ≤ a.y) hsx hsy n
    have hy := one_le_y_pow_smul (by omega : 0 ≤ D) hax (by omega : 0 ≤ a.y) hsx hsy n
    have hday : 2 ≤ D * a.y := by nlinarith
    rw [x_pow_smul_succ]
    nlinarith

/-- Strict monotonicity of $n \mapsto (a^n \cdot s)_y$ on $\mathbb{N}$ for $D \ge 2$ and
$a_x, a_y, s_x, s_y \ge 1$. -/
theorem y_pow_smul_strictMono {D N : ℤ} (hD : 2 ≤ D) {a : Solution₁ D} (hax : 1 ≤ a.x)
    (hay : 1 ≤ a.y) {s : GenSolution D N} (hsx : 1 ≤ s.x) (hsy : 1 ≤ s.y) :
    StrictMono fun n : ℕ ↦ (a ^ n • s).y :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have hx := one_le_x_pow_smul (by omega : 0 ≤ D) hax (by omega : 0 ≤ a.y) hsx hsy n
    have hy := one_le_y_pow_smul (by omega : 0 ≤ D) hax (by omega : 0 ≤ a.y) hsx hsy n
    rw [y_pow_smul_succ]
    nlinarith

private lemma descent_pos_aux {D N : ℤ} {a : Solution₁ D} (hax : 2 ≤ a.x) (hay : 1 ≤ a.y) :
    ∀ m : ℕ, ∀ s : GenSolution D N, s.y.toNat = m → 1 ≤ s.x → 1 ≤ s.y →
      ∃ s₀ : GenSolution D N, ∃ n : ℕ, 1 ≤ s₀.x ∧ 1 ≤ s₀.y ∧
        (a.x * s₀.x - D * a.y * s₀.y ≤ 0 ∨ a.x * s₀.y - a.y * s₀.x ≤ 0) ∧
        a ^ n • s₀ = s := by
  intro m
  induction m using Nat.strong_induction_on with | ind m ih =>
  intro s hm hsx hsy
  let s' : GenSolution D N := a⁻¹ • s
  have hs'x : s'.x = a.x * s.x - D * a.y * s.y := by
    simp only [s', x_smul, Solution₁.x_inv, Solution₁.y_inv]; ring
  have hs'y : s'.y = a.x * s.y - a.y * s.x := by
    simp only [s', y_smul, Solution₁.x_inv, Solution₁.y_inv]; ring
  by_cases hpos : 1 ≤ s'.x ∧ 1 ≤ s'.y
  · obtain ⟨hx', hy'⟩ := hpos
    have hy'_lt : s'.y < s.y := by
      have hstep : s = a • s' := by simp [s']
      have hsy_eq : s.y = a.y * s'.x + a.x * s'.y := by
        have := congrArg GenSolution.y hstep
        rw [y_smul] at this
        linarith
      have h2y' : 2 * s'.y ≤ a.x * s'.y := by nlinarith
      have hayx' : 1 ≤ a.y * s'.x := by nlinarith
      linarith
    have hlt_nat : s'.y.toNat < m := by omega
    obtain ⟨s₀, n, hx₀, hy₀, hbd, heq⟩ := ih s'.y.toNat hlt_nat s' rfl hx' hy'
    refine ⟨s₀, n + 1, hx₀, hy₀, hbd, ?_⟩
    rw [pow_succ', mul_smul, heq]
    simp [s']
  · refine ⟨s, 0, hsx, hsy, ?_, by simp⟩
    rw [hs'x, hs'y] at hpos
    omega

/-- **Fundamental-domain descent for $N > 0$**: for $D \ge 2$ and $a \in \mathrm{Solution₁}(D)$
with $a_x \ge 2$ and $a_y \ge 1$, every positive $s \in \mathrm{GenSolution}(D, N)$ equals
$a^n \cdot s_0$ for some $n \in \mathbb{N}$ and positive $s_0 \in \mathrm{GenSolution}(D, N)$
satisfying $s_{0,y}^2 \le N a_y^2$. -/
theorem exists_minimal_pos_of_pos {D N : ℤ} (hD : 2 ≤ D) {a : Solution₁ D} (hax : 2 ≤ a.x)
    (hay : 1 ≤ a.y) {s : GenSolution D N} (hsx : 1 ≤ s.x) (hsy : 1 ≤ s.y) (hN : 0 < N) :
    ∃ s₀ : GenSolution D N, ∃ n : ℕ, 1 ≤ s₀.x ∧ 1 ≤ s₀.y ∧
      s₀.y ^ 2 ≤ N * a.y ^ 2 ∧ a ^ n • s₀ = s := by
  obtain ⟨s₀, n, hx₀, hy₀, hbd, heq⟩ := descent_pos_aux hax hay s.y.toNat s rfl hsx hsy
  have ha_prop := a.prop
  have hs₀_prop := s₀.prop
  refine ⟨s₀, n, hx₀, hy₀, ?_, heq⟩
  rcases hbd with hx'le | hy'le
  · exfalso
    have hux : a.x * s₀.x ≤ D * a.y * s₀.y := by omega
    have hsq : (a.x * s₀.x) ^ 2 ≤ (D * a.y * s₀.y) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) hux 2
    have hid : (a.x * s₀.x) ^ 2 - (D * a.y * s₀.y) ^ 2 =
        D * a.y ^ 2 * N + D * s₀.y ^ 2 + N := by
      linear_combination s₀.x ^ 2 * ha_prop + (D * a.y ^ 2 + 1) * hs₀_prop
    have hdvN : 0 ≤ D * a.y ^ 2 * N :=
      mul_nonneg (mul_nonneg (by omega) (sq_nonneg a.y)) hN.le
    have hpos : 0 < D * a.y ^ 2 * N + D * s₀.y ^ 2 + N := by nlinarith
    omega
  · have huy : a.x * s₀.y ≤ a.y * s₀.x := by omega
    have hsq : (a.x * s₀.y) ^ 2 ≤ (a.y * s₀.x) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) huy 2
    have hid : s₀.y ^ 2 - N * a.y ^ 2 = (a.x * s₀.y) ^ 2 - (a.y * s₀.x) ^ 2 := by
      linear_combination -s₀.y ^ 2 * ha_prop + a.y ^ 2 * hs₀_prop
    omega

/-- **Fundamental-domain descent for $N < 0$**: for $D \ge 2$ and $a \in \mathrm{Solution₁}(D)$
with $a_x \ge 2$ and $a_y \ge 1$, every positive $s \in \mathrm{GenSolution}(D, N)$ equals
$a^n \cdot s_0$ for some $n \in \mathbb{N}$ and positive $s_0 \in \mathrm{GenSolution}(D, N)$
satisfying $D s_{0,y}^2 \le (-N) a_x^2$. -/
theorem exists_minimal_pos_of_neg {D N : ℤ} (_hD : 2 ≤ D) {a : Solution₁ D} (hax : 2 ≤ a.x)
    (hay : 1 ≤ a.y) {s : GenSolution D N} (hsx : 1 ≤ s.x) (hsy : 1 ≤ s.y) (hN : N < 0) :
    ∃ s₀ : GenSolution D N, ∃ n : ℕ, 1 ≤ s₀.x ∧ 1 ≤ s₀.y ∧
      D * s₀.y ^ 2 ≤ (-N) * a.x ^ 2 ∧ a ^ n • s₀ = s := by
  obtain ⟨s₀, n, hx₀, hy₀, hbd, heq⟩ := descent_pos_aux hax hay s.y.toNat s rfl hsx hsy
  have ha_prop := a.prop
  have hs₀_prop := s₀.prop
  refine ⟨s₀, n, hx₀, hy₀, ?_, heq⟩
  rcases hbd with hx'le | hy'le
  · have hux : a.x * s₀.x ≤ D * a.y * s₀.y := by omega
    have hdv_nonneg : 0 ≤ D * a.y * s₀.y :=
      mul_nonneg (mul_nonneg (by omega : 0 ≤ D) (by omega : 0 ≤ a.y)) (by omega : 0 ≤ s₀.y)
    have hsq : (a.x * s₀.x) ^ 2 ≤ (D * a.y * s₀.y) ^ 2 := by
      simpa only [sq] using mul_le_mul hux hux (by nlinarith) hdv_nonneg
    have hid : D * s₀.y ^ 2 - (-N) * a.x ^ 2 = (a.x * s₀.x) ^ 2 - (D * a.y * s₀.y) ^ 2 := by
      linear_combination -D * s₀.y ^ 2 * ha_prop - a.x ^ 2 * hs₀_prop
    omega
  · exfalso
    have huy : a.x * s₀.y ≤ a.y * s₀.x := by omega
    have hsq : (a.x * s₀.y) ^ 2 ≤ (a.y * s₀.x) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) huy 2
    have hid : s₀.y ^ 2 - N * a.y ^ 2 = (a.x * s₀.y) ^ 2 - (a.y * s₀.x) ^ 2 := by
      linear_combination -s₀.y ^ 2 * ha_prop + a.y ^ 2 * hs₀_prop
    have hneg : N * a.y ^ 2 < 0 := by nlinarith [sq_pos_of_pos (by omega : 0 < a.y)]
    have hy0sq : 1 ≤ s₀.y ^ 2 := by nlinarith
    omega

/-- **Unified fundamental-domain descent for $N \ne 0$**: for $D \ge 2$ and
$a \in \mathrm{Solution₁}(D)$ with $a_x \ge 2$ and $a_y \ge 1$, every positive
$s \in \mathrm{GenSolution}(D, N)$ equals $a^n \cdot s_0$ for some $n \in \mathbb{N}$ and
positive $s_0 \in \mathrm{GenSolution}(D, N)$ satisfying $D s_{0,y}^2 \le |N| a_x^2$. -/
theorem exists_minimal_pos {D N : ℤ} (hD : 2 ≤ D) {a : Solution₁ D} (hax : 2 ≤ a.x)
    (hay : 1 ≤ a.y) {s : GenSolution D N} (hsx : 1 ≤ s.x) (hsy : 1 ≤ s.y) (hN : N ≠ 0) :
    ∃ s₀ : GenSolution D N, ∃ n : ℕ, 1 ≤ s₀.x ∧ 1 ≤ s₀.y ∧
      D * s₀.y ^ 2 ≤ |N| * a.x ^ 2 ∧ a ^ n • s₀ = s := by
  rcases lt_or_gt_of_ne hN with hN_neg | hN_pos
  · obtain ⟨s₀, n, hx₀, hy₀, hbound, rfl⟩ :=
      exists_minimal_pos_of_neg hD hax hay hsx hsy hN_neg
    refine ⟨s₀, n, hx₀, hy₀, ?_, rfl⟩
    rwa [abs_of_neg hN_neg]
  · obtain ⟨s₀, n, hx₀, hy₀, hbound, rfl⟩ :=
      exists_minimal_pos_of_pos hD hax hay hsx hsy hN_pos
    refine ⟨s₀, n, hx₀, hy₀, ?_, rfl⟩
    rw [abs_of_pos hN_pos]
    have hdv : D * a.y ^ 2 ≤ a.x ^ 2 := by nlinarith [a.prop]
    nlinarith

/-- **Complete positive-solution parameterization for $N \ne 0$**: for $D \ge 2$,
$a \in \mathrm{Solution₁}(D)$ with $a_x \ge 2$, $a_y \ge 1$, and $N \ne 0$, a pair $(X, Y)$ is a
positive generalized Pell solution iff $(X, Y) = ((a^n \cdot s_0)_x, (a^n \cdot s_0)_y)$ for some
$n \in \mathbb{N}$ and positive $s_0 \in \mathrm{GenSolution}(D, N)$ with
$D s_{0,y}^2 \le |N| a_x^2$. -/
theorem isGeneralizedSol_pos_iff_exists_pow_smul {D N X Y : ℤ} (hD : 2 ≤ D)
    {a : Solution₁ D} (hax : 2 ≤ a.x) (hay : 1 ≤ a.y) (hN : N ≠ 0) :
    (1 ≤ X ∧ 1 ≤ Y ∧ IsGeneralizedSol D N X Y) ↔
      ∃ s₀ : GenSolution D N, ∃ n : ℕ, 1 ≤ s₀.x ∧ 1 ≤ s₀.y ∧
        D * s₀.y ^ 2 ≤ |N| * a.x ^ 2 ∧ X = (a ^ n • s₀).x ∧ Y = (a ^ n • s₀).y := by
  refine ⟨fun ⟨hx, hy, hsol⟩ ↦ ?_, ?_⟩
  · obtain ⟨s₀, n, hx₀, hy₀, hbd, heq⟩ :=
      exists_minimal_pos hD hax hay (s := mk X Y hsol) hx hy hN
    exact ⟨s₀, n, hx₀, hy₀, hbd,
      congrArg GenSolution.x heq.symm, congrArg GenSolution.y heq.symm⟩
  · rintro ⟨s₀, n, hx₀, hy₀, -, rfl, rfl⟩
    exact ⟨one_le_x_pow_smul (by omega) (by omega) (by omega) hx₀ hy₀ n,
      one_le_y_pow_smul (by omega) (by omega) (by omega) hx₀ hy₀ n,
      (a ^ n • s₀).isGeneralizedSol⟩

/-- If $(a^P \cdot s)_x \equiv s_x \pmod m$ and $(a^P \cdot s)_y \equiv s_y \pmod m$, then
shifting any $n \in \mathbb{N}$ by $P$ preserves both coordinates modulo $m$. -/
theorem pow_smul_modEq_add {D N m : ℤ} {P : ℕ} (a : Solution₁ D) (s : GenSolution D N)
    (hX : (a ^ P • s).x ≡ s.x [ZMOD m]) (hY : (a ^ P • s).y ≡ s.y [ZMOD m]) :
    ∀ n : ℕ, (a ^ (n + P) • s).x ≡ (a ^ n • s).x [ZMOD m] ∧
      (a ^ (n + P) • s).y ≡ (a ^ n • s).y [ZMOD m] := by
  intro n
  have hx_add : ∀ t : GenSolution D N,
      (a ^ n • t).x = (a ^ n).x * t.x + D * (a ^ n).y * t.y := fun t ↦ by rw [x_smul]
  have hy_add : ∀ t : GenSolution D N,
      (a ^ n • t).y = (a ^ n).y * t.x + (a ^ n).x * t.y := fun t ↦ by
    rw [y_smul, add_comm]
  rw [pow_add, mul_smul, hx_add (a ^ P • s), hx_add s, hy_add (a ^ P • s), hy_add s]
  exact ⟨(Int.ModEq.rfl.mul hX).add (Int.ModEq.rfl.mul hY),
    (Int.ModEq.rfl.mul hX).add (Int.ModEq.rfl.mul hY)⟩

/-- If $P > 0$, $(a^P \cdot s)_x \equiv s_x \pmod m$, and $(a^P \cdot s)_y \equiv s_y \pmod m$,
then every $(a^n \cdot s)$ is congruent modulo $m$ to $(a^{n \bmod P} \cdot s)$. -/
theorem pow_smul_modEq_mod {D N m : ℤ} {P : ℕ} (hP : 0 < P) (a : Solution₁ D)
    (s : GenSolution D N) (hX : (a ^ P • s).x ≡ s.x [ZMOD m])
    (hY : (a ^ P • s).y ≡ s.y [ZMOD m]) :
    ∀ n : ℕ, (a ^ n • s).x ≡ (a ^ (n % P) • s).x [ZMOD m] ∧
      (a ^ n • s).y ≡ (a ^ (n % P) • s).y [ZMOD m] := by
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  by_cases hlt : n < P
  · rw [Nat.mod_eq_of_lt hlt]
    exact ⟨Int.ModEq.rfl, Int.ModEq.rfl⟩
  · have hle : P ≤ n := Nat.le_of_not_lt hlt
    have hn_pos : 0 < n := lt_of_lt_of_le hP hle
    have hsub_lt : n - P < n := Nat.sub_lt hn_pos hP
    obtain ⟨ihX, ihY⟩ := ih (n - P) hsub_lt
    obtain ⟨haddX, haddY⟩ := pow_smul_modEq_add a s hX hY (n - P)
    have hmod : (n - P) % P = n % P := (Nat.mod_eq_sub_mod hle).symm
    have hadd : n - P + P = n := Nat.sub_add_cancel hle
    rw [hadd] at haddX haddY
    rw [hmod] at ihX ihY
    exact ⟨haddX.trans ihX, haddY.trans ihY⟩

end GenSolution

end PositiveOrbitDescent

section SquareDivisorReduction

/-- Square-divisor reduction equivalence for `PaperLib.NumberTheory.Pell.IsGeneralizedSol`:
$(X, Y)$ solves $X^2 - c^2 D' Y^2 = N$ iff $(X, c Y)$ solves $X^2 - D' Y'^2 = N$. -/
theorem isGeneralizedSol_mul_sq_iff {c D' N X Y : ℤ} :
    IsGeneralizedSol (c ^ 2 * D') N X Y ↔ IsGeneralizedSol D' N X (c * Y) := by
  simp only [isGeneralizedSol_iff]
  rw [show (c ^ 2 * D') * Y ^ 2 = D' * (c * Y) ^ 2 by ring]

/-- Square-divisor reduction equivalence for the unit Pell equation $x^2 - c^2 D' y^2 = 1$. -/
theorem solution₁_mul_sq_iff {c D' x y : ℤ} :
    x ^ 2 - (c ^ 2 * D') * y ^ 2 = 1 ↔ x ^ 2 - D' * (c * y) ^ 2 = 1 := by
  rw [show (c ^ 2 * D') * y ^ 2 = D' * (c * y) ^ 2 by ring]

private lemma not_isSquare_sq_mul {c k' : ℤ} (hc : c ≠ 0) (hsq : ¬ IsSquare k') :
    ¬ IsSquare (c ^ 2 * k') := by
  rintro ⟨r, hr⟩
  have hdvd : c ^ 2 ∣ r ^ 2 := ⟨k', by rw [sq, ← hr]⟩
  obtain ⟨q, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hdvd
  have hmul : c ^ 2 * k' = c ^ 2 * (q * q) := by rw [hr]; ring
  exact hsq ⟨q, mul_left_cancel₀ (pow_ne_zero 2 hc) hmul⟩

/-- Existence of a positive exponent $m \ge 1$ such that $c \mid (a'^m)_y$ when $k = c^2 k'$
with $c \ge 1$, $k' \ge 2$ nonsquare, and $a' \in \mathrm{Solution₁}(k')$ fundamental. -/
theorem exists_pos_pow_dvd_y_of_sq_mul {k c k' : ℤ} (hk : k = c ^ 2 * k') (hc : 1 ≤ c)
    (hk' : 2 ≤ k') (hsq : ¬ IsSquare k') {a' : Solution₁ k'} (ha' : IsFundamental a') :
    ∃ m : ℕ, 1 ≤ m ∧ c ∣ (a' ^ m).y := by
  have hk_pos : 0 < k := by rw [hk]; nlinarith
  have hk_nonsq : ¬ IsSquare k := hk ▸ not_isSquare_sq_mul (by omega) hsq
  obtain ⟨b, hbx, hby⟩ := Solution₁.exists_pos_of_not_isSquare hk_pos hk_nonsq
  let b' : Solution₁ k' :=
    Solution₁.mk b.x (c * b.y) (solution₁_mul_sq_iff.mp (hk ▸ b.prop))
  have hb'x : 0 < b'.x := by simp only [b', Solution₁.x_mk]; omega
  have hb'y : 0 ≤ b'.y := by simp only [b', Solution₁.y_mk]; nlinarith
  obtain ⟨m, hm⟩ := ha'.eq_pow_of_nonneg hb'x hb'y
  have hm_ne : m ≠ 0 := by
    rintro rfl
    have hy0 : b'.y = 0 := by rw [hm]; simp
    simp only [b', Solution₁.y_mk] at hy0
    nlinarith
  refine ⟨m, Nat.one_le_iff_ne_zero.mpr hm_ne, ?_⟩
  rw [← hm]
  exact ⟨b.y, by simp [b']⟩

/-- Existence of the least positive exponent $m \ge 1$ such that $c \mid (a'^m)_y$ when
$k = c^2 k'$ with $c \ge 1$, $k' \ge 2$ nonsquare, and $a' \in \mathrm{Solution₁}(k')$
fundamental. -/
theorem exists_min_pos_pow_dvd_y_of_sq_mul {k c k' : ℤ} (hk : k = c ^ 2 * k') (hc : 1 ≤ c)
    (hk' : 2 ≤ k') (hsq : ¬ IsSquare k') {a' : Solution₁ k'} (ha' : IsFundamental a') :
    ∃ m : ℕ, 1 ≤ m ∧ c ∣ (a' ^ m).y ∧
      ∀ m' : ℕ, 1 ≤ m' → c ∣ (a' ^ m').y → m ≤ m' := by
  classical
  have hex := exists_pos_pow_dvd_y_of_sq_mul hk hc hk' hsq ha'
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun m' hm' hdvd' ↦ Nat.find_min' hex ⟨hm', hdvd'⟩⟩

/-- Given the least $m \ge 1$ with $c \mid (a'^m)_y$ for $k = c^2 k'$, $c \ge 1$, and fundamental
$a' \in \mathrm{Solution₁}(k')$, the scaled solution $((a'^m)_x, (a'^m)_y / c)$ is fundamental
in `Pell.Solution₁ k`. -/
theorem isFundamental_of_sq_mul {k c k' : ℤ} (hk : k = c ^ 2 * k') (hc : 1 ≤ c)
    {a' : Solution₁ k'} (ha' : IsFundamental a') {m : ℕ} (hm : 1 ≤ m)
    (hdvd : c ∣ (a' ^ m).y) (hmin : ∀ m' : ℕ, 1 ≤ m' → c ∣ (a' ^ m').y → m ≤ m') :
    ∃ h : (a' ^ m).x ^ 2 - k * ((a' ^ m).y / c) ^ 2 = 1,
      IsFundamental (Solution₁.mk (a' ^ m).x ((a' ^ m).y / c) h) := by
  have hk'_pos : 0 < k' := ha'.d_pos
  have hcmul : c * ((a' ^ m).y / c) = (a' ^ m).y := Int.mul_ediv_cancel' hdvd
  have hprop : (a' ^ m).x ^ 2 - k * ((a' ^ m).y / c) ^ 2 = 1 := by
    rw [hk, solution₁_mul_sq_iff, hcmul]
    exact (a' ^ m).prop
  have hay_pos : 0 < (a' ^ m).y := by
    simpa [zpow_natCast] using Solution₁.y_zpow_pos ha'.x_pos ha'.2.1 (by omega : 0 < (m : ℤ))
  have hax_pos : 0 < (a' ^ m).x := Solution₁.x_pow_pos ha'.x_pos m
  have hax_gt_one : 1 < (a' ^ m).x := by nlinarith [(a' ^ m).prop_x]
  have hydiv_pos : 0 < (a' ^ m).y / c := by nlinarith
  refine ⟨hprop, hax_gt_one, hydiv_pos, fun {b} hb ↦ ?_⟩
  simp only [Solution₁.x_mk]
  have hby_ne : b.y ≠ 0 := Solution₁.y_ne_zero_of_one_lt_x hb
  let b' : Solution₁ k' := Solution₁.mk b.x (c * |b.y|)
    (solution₁_mul_sq_iff.mp (by rw [← hk, sq_abs]; exact b.prop))
  have hb'x : 0 < b'.x := by simp only [b', Solution₁.x_mk]; omega
  have hb'y : 0 < b'.y := by
    simp only [b', Solution₁.y_mk]; exact mul_pos (by omega) (abs_pos.mpr hby_ne)
  obtain ⟨n, hn⟩ := ha'.eq_pow_of_nonneg hb'x hb'y.le
  have hn_ne : n ≠ 0 := by
    rintro rfl
    have hy0 : b'.y = 0 := by rw [hn]; simp
    omega
  have hdvd_n : c ∣ (a' ^ n).y := ⟨|b.y|, by rw [← hn]; simp [b']⟩
  have hmn : m ≤ n := hmin n (Nat.one_le_iff_ne_zero.mpr hn_ne) hdvd_n
  have hy_le : (a' ^ m).y ≤ (a' ^ n).y := by
    simpa [zpow_natCast] using ha'.y_strictMono.monotone (by exact_mod_cast hmn : (m : ℤ) ≤ n)
  have hnx_pos : 0 < (a' ^ n).x := Solution₁.x_pow_pos ha'.x_pos n
  have hysq : (a' ^ m).y ^ 2 ≤ (a' ^ n).y ^ 2 := sq_le_sq' (by linarith) hy_le
  have hky : k' * (a' ^ m).y ^ 2 ≤ k' * (a' ^ n).y ^ 2 :=
    mul_le_mul_of_nonneg_left hysq hk'_pos.le
  have hx_le : (a' ^ m).x ≤ (a' ^ n).x := by nlinarith [(a' ^ m).prop_x, (a' ^ n).prop_x]
  simpa [b', ← hn] using hx_le

/-- Combined existence and construction of a fundamental solution to `Pell.Solution₁ k` from
$k = c^2 k'$ ($c \ge 1$, $k' \ge 2$ nonsquare) and a fundamental
$a' \in \mathrm{Solution₁}(k')$. -/
theorem exists_isFundamental_of_sq_mul {k c k' : ℤ} (hk : k = c ^ 2 * k') (hc : 1 ≤ c)
    (hk' : 2 ≤ k') (hsq : ¬ IsSquare k') {a' : Solution₁ k'} (ha' : IsFundamental a') :
    ∃ m : ℕ, 1 ≤ m ∧ c ∣ (a' ^ m).y ∧
      (∀ m' : ℕ, 1 ≤ m' → c ∣ (a' ^ m').y → m ≤ m') ∧
      ∃ h : (a' ^ m).x ^ 2 - k * ((a' ^ m).y / c) ^ 2 = 1,
        IsFundamental (Solution₁.mk (a' ^ m).x ((a' ^ m).y / c) h) := by
  obtain ⟨m, hm, hdvd, hmin⟩ := exists_min_pos_pow_dvd_y_of_sq_mul hk hc hk' hsq ha'
  exact ⟨m, hm, hdvd, hmin, isFundamental_of_sq_mul hk hc ha' hm hdvd hmin⟩

end SquareDivisorReduction

section Parity

/-- No integer solution to $x^2 - D y^2 = 1$ has both $x$ and $y$ even (`C1`). -/
theorem not_even_x_and_even_y {D x y : ℤ} (h : x ^ 2 - D * y ^ 2 = 1) :
    ¬ (Even x ∧ Even y) := by
  rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
  have h1 : (a + a) ^ 2 - D * (b + b) ^ 2 = 2 * (2 * a ^ 2 - 2 * D * b ^ 2) := by ring
  omega

/-- If $D$ is even and $x^2 - D y^2 = 1$, then $x$ is odd (`C2`). -/
theorem odd_x_of_even_d {D x y : ℤ} (hD : Even D) (h : x ^ 2 - D * y ^ 2 = 1) : Odd x := by
  rcases Int.even_or_odd x with ⟨a, rfl⟩ | hx
  · obtain ⟨k, rfl⟩ := hD
    have h1 : (a + a) ^ 2 - (k + k) * y ^ 2 = 2 * (2 * a ^ 2 - k * y ^ 2) := by ring
    omega
  · exact hx

/-- If $D$ is odd and $x^2 - D y^2 = 1$, then $x$ is odd iff $y$ is even (`C3`). -/
theorem odd_x_iff_even_y_of_odd_d {D x y : ℤ} (hD : Odd D) (h : x ^ 2 - D * y ^ 2 = 1) :
    Odd x ↔ Even y := by
  have hmod : (x ^ 2 - D * y ^ 2) % 2 = 1 := by rw [h]; norm_num
  rw [Int.sub_emod, Int.mul_emod, Int.sq_emod_two, Int.sq_emod_two, Int.odd_iff.mp hD] at hmod
  rw [Int.odd_iff, Int.even_iff]
  omega

/-- If $x^2 - D y^2 = 1$ with both $x$ and $y$ odd, then $8 \mid D$. -/
theorem eight_dvd_of_odd_x_odd_y {D x y : ℤ} (h : x ^ 2 - D * y ^ 2 = 1)
    (hx : Odd x) (hy : Odd y) : 8 ∣ D := by
  have hx8 : 8 ∣ D * y ^ 2 := by
    rw [show D * y ^ 2 = x ^ 2 - 1 by linarith]
    exact Int.eight_dvd_sq_sub_one_of_odd hx
  have hy8 : 8 ∣ y ^ 2 - 1 := Int.eight_dvd_sq_sub_one_of_odd hy
  rw [show D = D * y ^ 2 - D * (y ^ 2 - 1) by ring]
  exact dvd_sub hx8 (dvd_mul_of_dvd_right hy8 D)

/-- Any unit Pell solution $a \in \mathrm{Solution₁}(D)$ satisfying $\neg(\mathrm{Odd}\,a_x \land
\mathrm{Odd}\,a_y)$ preserves joint oddness $(X, Y)$ under `Pell.Solution₁ D`-multiplication. -/
theorem not_odd_x_and_odd_y_of_smul {D N : ℤ} {a : Solution₁ D}
    (ha : ¬ (Odd a.x ∧ Odd a.y)) (s : GenSolution D N) :
    (Odd (a • s).x ∧ Odd (a • s).y) ↔ (Odd s.x ∧ Odd s.y) := by
  rcases Int.even_or_odd a.y with hay | hay
  · have hax : Odd a.x :=
      Int.not_even_iff_odd.mp fun hev ↦ not_even_x_and_even_y a.prop ⟨hev, hay⟩
    have hx_iff : Odd (a • s).x ↔ Odd s.x := by
      simp only [GenSolution.x_smul, Int.odd_iff]
      rw [Int.add_emod, Int.mul_emod a.x, Int.odd_iff.mp hax, one_mul,
        Int.mul_emod (D * a.y), Int.mul_emod D, Int.even_iff.mp hay, mul_zero,
        Int.zero_emod, zero_mul]
      omega
    have hy_iff : Odd (a • s).y ↔ Odd s.y := by
      simp only [GenSolution.y_smul, Int.odd_iff]
      rw [Int.add_emod, Int.mul_emod a.x, Int.odd_iff.mp hax, one_mul,
        Int.mul_emod a.y, Int.even_iff.mp hay, zero_mul]
      omega
    exact and_congr hx_iff hy_iff
  · have hax : Even a.x := Int.not_odd_iff_even.mp fun hodd ↦ ha ⟨hodd, hay⟩
    have hD : Odd D := Int.not_even_iff_odd.mp fun hev ↦
      Int.not_even_iff_odd.mpr (odd_x_of_even_d hev a.prop) hax
    have hx_iff : Odd (a • s).x ↔ Odd s.y := by
      simp only [GenSolution.x_smul, Int.odd_iff]
      rw [Int.add_emod, Int.mul_emod a.x, Int.even_iff.mp hax, zero_mul,
        Int.mul_emod (D * a.y), Int.mul_emod D, Int.odd_iff.mp hD, Int.odd_iff.mp hay]
      omega
    have hy_iff : Odd (a • s).y ↔ Odd s.x := by
      simp only [GenSolution.y_smul, Int.odd_iff]
      rw [Int.add_emod, Int.mul_emod a.x, Int.even_iff.mp hax, zero_mul,
        Int.mul_emod a.y, Int.odd_iff.mp hay, one_mul]
      omega
    rw [hx_iff, hy_iff, and_comm]

/-- Iterating a parity-preserving `Pell.Solution₁ D` element $m \in \mathbb{N}$ times preserves
joint oddness `(Odd s.x ∧ Odd s.y)`. -/
lemma odd_pow_smul_iff {D N : ℤ} {a : Solution₁ D} (ha : ¬ (Odd a.x ∧ Odd a.y))
    (s : GenSolution D N) :
    ∀ m : ℕ, (Odd (a ^ m • s).x ∧ Odd (a ^ m • s).y) ↔ (Odd s.x ∧ Odd s.y)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ', mul_smul, not_odd_x_and_odd_y_of_smul ha, odd_pow_smul_iff ha s m]

/-- Integer powers of a parity-preserving `Pell.Solution₁ D` element preserve joint oddness
`(Odd s.x ∧ Odd s.y)`. -/
lemma odd_zpow_smul_iff {D N : ℤ} {a : Solution₁ D} (ha : ¬ (Odd a.x ∧ Odd a.y))
    (s : GenSolution D N) (n : ℤ) :
    (Odd (a ^ n • s).x ∧ Odd (a ^ n • s).y) ↔ (Odd s.x ∧ Odd s.y) := by
  have hainv : ¬ (Odd a⁻¹.x ∧ Odd a⁻¹.y) := by
    simpa [Solution₁.x_inv, Solution₁.y_inv, odd_neg] using ha
  cases n with
  | ofNat m => simpa [Int.ofNat_eq_natCast, zpow_natCast] using odd_pow_smul_iff ha s m
  | negSucc m =>
    simpa [zpow_negSucc, ← inv_pow] using odd_pow_smul_iff hainv s (m + 1)

end Parity

section CanonicalStep

/-- Canonical fundamental solution to the $+1$ Pell equation $x^2 - D y^2 = 1$ (defaulting to $1$
outside nonsquare $D \ge 2$). -/
noncomputable def fundOneSol (D : ℤ) : Solution₁ D := by
  classical
  exact if h : 2 ≤ D ∧ ¬ IsSquare D then
    if hs : fundSign D = 1 then
      Solution₁.mk (fundX D) (fundY D) (by rw [← fundSign_def, hs])
    else
      Solution₁.mk (pellX D 2) (pellY D 2) (by
        rw [pellX_sq_sub_mul_pellY_sq, fundSign_sq h.1 h.2])
  else 1

/-- The $x$-coordinate of `PaperLib.NumberTheory.Pell.fundOneSol D`. -/
noncomputable def fundOneX (D : ℤ) : ℤ := (fundOneSol D).x

/-- The $y$-coordinate of `PaperLib.NumberTheory.Pell.fundOneSol D`. -/
noncomputable def fundOneY (D : ℤ) : ℤ := (fundOneSol D).y

/-- Definitional formula for `PaperLib.NumberTheory.Pell.fundOneX`. -/
lemma fundOneX_def (D : ℤ) : fundOneX D = (fundOneSol D).x := by
  unfold fundOneX; rfl

/-- Definitional formula for `PaperLib.NumberTheory.Pell.fundOneY`. -/
lemma fundOneY_def (D : ℤ) : fundOneY D = (fundOneSol D).y := by
  unfold fundOneY; rfl

/-- For nonsquare $D \ge 2$, `PaperLib.NumberTheory.Pell.fundOneSol D` is the fundamental solution
(`Pell.IsFundamental`) to $x^2 - D y^2 = 1$. -/
theorem isFundamental_fundOneSol {D : ℤ} (hD : 2 ≤ D) (hsq : ¬ IsSquare D) :
    IsFundamental (fundOneSol D) := by
  classical
  rw [fundOneSol, dite_eq_left ⟨hD, hsq⟩]
  by_cases hs : fundSign D = 1
  · rw [dite_eq_left hs]
    obtain ⟨_, hfund⟩ := isFundamental_fund_of_fundSign_eq_one hD hsq hs
    exact hfund
  · rw [dite_eq_right hs]
    have hneg : fundSign D = -1 :=
      (fundSign_eq_one_or_neg_one hD hsq).resolve_left hs
    obtain ⟨_, hfund⟩ := isFundamental_pell_two_of_fundSign_eq_neg_one hD hsq hneg
    exact hfund

/-- For nonsquare $D \ge 2$, `PaperLib.NumberTheory.Pell.fundOneX D > 1`. -/
theorem one_lt_fundOneX {D : ℤ} (hD : 2 ≤ D) (hsq : ¬ IsSquare D) : 1 < fundOneX D :=
  (isFundamental_fundOneSol hD hsq).1

/-- For nonsquare $D \ge 2$, `PaperLib.NumberTheory.Pell.fundOneY D > 0`. -/
theorem fundOneY_pos {D : ℤ} (hD : 2 ≤ D) (hsq : ¬ IsSquare D) : 0 < fundOneY D :=
  (isFundamental_fundOneSol hD hsq).2.1

/-- Uniqueness of `PaperLib.NumberTheory.Pell.fundOneSol D`: any fundamental solution
$a \in \mathrm{Solution₁}(D)$ equals `PaperLib.NumberTheory.Pell.fundOneSol D`. -/
theorem eq_fundOneSol_of_isFundamental {D : ℤ} {a : Solution₁ D} (ha : IsFundamental a) :
    a = fundOneSol D := by
  have hD_pos : 0 < D := ha.d_pos
  have hsq : ¬ IsSquare D := ha.d_nonsquare
  have hne1 : D ≠ 1 := by
    rintro rfl
    exact hsq ⟨1, by ring⟩
  exact ha.subsingleton (isFundamental_fundOneSol (by omega) hsq)

/-- Outside the nonsquare $D \ge 2$ regime, `PaperLib.NumberTheory.Pell.fundOneSol D` defaults
to $1$. -/
lemma fundOneSol_of_not {D : ℤ} (h : ¬ (2 ≤ D ∧ ¬ IsSquare D)) : fundOneSol D = 1 := by
  classical
  rw [fundOneSol, dite_eq_right h]

/-- Canonical parity-preserving positive Pell step: `fundOneSol D ^ 2` when both coordinates of
`fundOneSol D` are odd, and `fundOneSol D` otherwise. -/
noncomputable def parityStepSol (D : ℤ) : Solution₁ D :=
  if Odd (fundOneX D) ∧ Odd (fundOneY D) then fundOneSol D ^ 2 else fundOneSol D

/-- Definitional formula for `PaperLib.NumberTheory.Pell.parityStepSol`. -/
lemma parityStepSol_def (D : ℤ) :
    parityStepSol D =
      if Odd (fundOneX D) ∧ Odd (fundOneY D) then fundOneSol D ^ 2 else fundOneSol D := by
  unfold parityStepSol; rfl

/-- The $x$-coordinate of `PaperLib.NumberTheory.Pell.parityStepSol D`. -/
noncomputable def parityStepX (D : ℤ) : ℤ := (parityStepSol D).x

/-- The $y$-coordinate of `PaperLib.NumberTheory.Pell.parityStepSol D`. -/
noncomputable def parityStepY (D : ℤ) : ℤ := (parityStepSol D).y

/-- Definitional formula for `PaperLib.NumberTheory.Pell.parityStepX`. -/
lemma parityStepX_def (D : ℤ) : parityStepX D = (parityStepSol D).x := by
  unfold parityStepX; rfl

/-- Definitional formula for `PaperLib.NumberTheory.Pell.parityStepY`. -/
lemma parityStepY_def (D : ℤ) : parityStepY D = (parityStepSol D).y := by
  unfold parityStepY; rfl

/-- For nonsquare $D \ge 2$, `PaperLib.NumberTheory.Pell.parityStepX D > 1`. -/
theorem one_lt_parityStepX {D : ℤ} (hD : 2 ≤ D) (hsq : ¬ IsSquare D) : 1 < parityStepX D := by
  rw [parityStepX_def, parityStepSol_def]
  split_ifs
  · rw [sq, Solution₁.x_mul]
    have hx : 1 < fundOneX D := one_lt_fundOneX hD hsq
    have _hy : 0 < fundOneY D := fundOneY_pos hD hsq
    change 1 < fundOneX D * fundOneX D + D * (fundOneY D * fundOneY D)
    nlinarith
  · exact one_lt_fundOneX hD hsq

/-- For nonsquare $D \ge 2$, `PaperLib.NumberTheory.Pell.parityStepY D > 0`. -/
theorem parityStepY_pos {D : ℤ} (hD : 2 ≤ D) (hsq : ¬ IsSquare D) : 0 < parityStepY D := by
  rw [parityStepY_def, parityStepSol_def]
  split_ifs
  · rw [sq, Solution₁.y_mul]
    have hx : 1 < fundOneX D := one_lt_fundOneX hD hsq
    have hy : 0 < fundOneY D := fundOneY_pos hD hsq
    change 0 < fundOneX D * fundOneY D + fundOneY D * fundOneX D
    nlinarith
  · exact fundOneY_pos hD hsq

/-- `PaperLib.NumberTheory.Pell.parityStepSol D` never has both $x$- and $y$-coordinates odd. -/
theorem not_odd_parityStepX_and_odd_parityStepY (D : ℤ) :
    ¬ (Odd (parityStepX D) ∧ Odd (parityStepY D)) := by
  rw [parityStepX_def, parityStepY_def, parityStepSol_def]
  split_ifs with h
  · rintro ⟨_, hy⟩
    rw [sq, Solution₁.y_mul] at hy
    have hev : Even ((fundOneSol D).x * (fundOneSol D).y + (fundOneSol D).y * (fundOneSol D).x) :=
      ⟨(fundOneSol D).x * (fundOneSol D).y, by ring⟩
    exact Int.not_even_iff_odd.mpr hy hev
  · exact h

/-- Multiplication by `PaperLib.NumberTheory.Pell.parityStepSol D` preserves joint oddness
`(Odd s.x ∧ Odd s.y)` for every generalized Pell solution $s \in \mathrm{GenSolution}(D, N)$. -/
theorem odd_smul_parityStepSol_iff {D N : ℤ} (s : GenSolution D N) :
    (Odd (parityStepSol D • s).x ∧ Odd (parityStepSol D • s).y) ↔ (Odd s.x ∧ Odd s.y) :=
  not_odd_x_and_odd_y_of_smul (not_odd_parityStepX_and_odd_parityStepY D) s

/-- Integer powers of `PaperLib.NumberTheory.Pell.parityStepSol D` preserve joint oddness
`(Odd s.x ∧ Odd s.y)` for every generalized Pell solution $s \in \mathrm{GenSolution}(D, N)$. -/
theorem odd_zpow_smul_parityStepSol_iff {D N : ℤ} (s : GenSolution D N) (n : ℤ) :
    (Odd (parityStepSol D ^ n • s).x ∧ Odd (parityStepSol D ^ n • s).y) ↔
      (Odd s.x ∧ Odd s.y) :=
  odd_zpow_smul_iff (not_odd_parityStepX_and_odd_parityStepY D) s n

/-- Minimality of `PaperLib.NumberTheory.Pell.parityStepSol D`: every positive unit solution
$a \in \mathrm{Solution₁}(D)$ with $a_x > 1$, $a_y > 0$, and
$\neg(\mathrm{Odd}\,a_x \land \mathrm{Odd}\,a_y)$ is a positive natural power
`parityStepSol D ^ m` ($m \ge 1$). -/
theorem exists_pow_of_not_odd_and_odd {D : ℤ} {a : Solution₁ D} (hax : 1 < a.x) (hay : 0 < a.y)
    (hpar : ¬ (Odd a.x ∧ Odd a.y)) : ∃ m : ℕ, 1 ≤ m ∧ a = parityStepSol D ^ m := by
  have hD_pos : 0 < D := Solution₁.d_pos_of_one_lt_x hax
  have hsq : ¬ IsSquare D := Solution₁.d_nonsquare_of_one_lt_x hax
  have hne1 : D ≠ 1 := by rintro rfl; exact hsq ⟨1, by ring⟩
  have hD : 2 ≤ D := by omega
  have hf : IsFundamental (fundOneSol D) := isFundamental_fundOneSol hD hsq
  obtain ⟨k, hk⟩ := hf.eq_pow_of_nonneg (zero_lt_one.trans hax) hay.le
  have hk_ne : k ≠ 0 := by
    rintro rfl
    have hy0 := congrArg Solution₁.y hk
    rw [pow_zero, Solution₁.y_one] at hy0
    omega
  by_cases hodd : Odd (fundOneX D) ∧ Odd (fundOneY D)
  · have hf2 : ¬ (Odd (fundOneSol D ^ 2).x ∧ Odd (fundOneSol D ^ 2).y) := by
      rintro ⟨_, hy⟩
      rw [sq, Solution₁.y_mul] at hy
      exact Int.not_even_iff_odd.mpr hy ⟨(fundOneSol D).x * (fundOneSol D).y, by ring⟩
    have hkeven : Even k := by
      by_contra hkn
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hkn
      let s₀ : GenSolution D 1 := GenSolution.mk (fundOneX D) (fundOneY D) (fundOneSol D).prop
      have hsmul : ((fundOneSol D ^ 2) ^ m • s₀).x = a.x ∧
          ((fundOneSol D ^ 2) ^ m • s₀).y = a.y := by
        have hpow : (fundOneSol D ^ 2) ^ m * fundOneSol D = a := by
          rw [← pow_mul, ← pow_succ, hk]
        have hcoe :
            (((fundOneSol D ^ 2) ^ m • s₀ : GenSolution D 1) : ℤ√D) = (a : ℤ√D) := by
          rw [GenSolution.coe_smul, coe_pow_solution₁]
          have hpow' : ((fundOneSol D ^ 2 : Solution₁ D) : ℤ√D) ^ m *
              ((fundOneSol D : Solution₁ D) : ℤ√D) = (a : ℤ√D) := by
            rw [← coe_pow_solution₁, ← coe_mul_solution₁, hpow]
          exact hpow'
        exact ⟨congrArg Zsqrtd.re hcoe, congrArg Zsqrtd.im hcoe⟩
      have hodd_a : Odd a.x ∧ Odd a.y := by
        rw [← hsmul.1, ← hsmul.2, odd_pow_smul_iff hf2 s₀ m]
        change Odd (fundOneX D) ∧ Odd (fundOneY D)
        exact hodd
      exact hpar hodd_a
    obtain ⟨m, hm⟩ := hkeven
    have hk_eq : k = 2 * m := by omega
    have hm_pos : 1 ≤ m := by omega
    refine ⟨m, hm_pos, ?_⟩
    rw [parityStepSol_def, ite_eq_left hodd, hk, hk_eq, pow_mul]
  · refine ⟨k, Nat.one_le_iff_ne_zero.mpr hk_ne, ?_⟩
    rw [parityStepSol_def, ite_eq_right hodd, hk]

private lemma x_le_pow_and_y_le_pow {D : ℤ} {b : Solution₁ D} (hbx : 1 < b.x) (hby : 0 < b.y) :
    ∀ m : ℕ, 1 ≤ m → b.x ≤ (b ^ m).x ∧ b.y ≤ (b ^ m).y
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    obtain ⟨ihx, ihy⟩ := x_le_pow_and_y_le_pow hbx hby (m + 1) (by omega)
    have hD : 0 < D := Solution₁.d_pos_of_one_lt_x hbx
    rw [pow_succ, Solution₁.x_mul, Solution₁.y_mul]
    have hmul : 0 ≤ D * ((b ^ (m + 1)).y * b.y) :=
      mul_nonneg hD.le (mul_nonneg (by omega) hby.le)
    exact ⟨by nlinarith, by nlinarith⟩

/-- Lower bound `parityStepX D ≤ a.x` for any $a \in \mathrm{Solution₁}(D)$ with $a_x > 1$
and $\neg(\mathrm{Odd}\,a_x \land \mathrm{Odd}\,a_y)$. -/
theorem parityStepX_le_of_not_odd_and_odd {D : ℤ} {a : Solution₁ D} (hax : 1 < a.x)
    (hpar : ¬ (Odd a.x ∧ Odd a.y)) : parityStepX D ≤ a.x := by
  have hD_pos : 0 < D := Solution₁.d_pos_of_one_lt_x hax
  have hsq : ¬ IsSquare D := Solution₁.d_nonsquare_of_one_lt_x hax
  have hne1 : D ≠ 1 := by rintro rfl; exact hsq ⟨1, by ring⟩
  have hD : 2 ≤ D := by omega
  have hay_ne : a.y ≠ 0 := Solution₁.y_ne_zero_of_one_lt_x hax
  let a' : Solution₁ D := Solution₁.mk a.x |a.y| (by rw [sq_abs]; exact a.prop)
  have ha'x : 1 < a'.x := by simpa [a'] using hax
  have ha'y : 0 < a'.y := by simpa [a'] using abs_pos.mpr hay_ne
  have habs : Odd |a.y| ↔ Odd a.y := by
    rcases abs_cases a.y with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have ha'par : ¬ (Odd a'.x ∧ Odd a'.y) := by
    simpa [a', habs] using hpar
  obtain ⟨m, hm, hpow⟩ := exists_pow_of_not_odd_and_odd ha'x ha'y ha'par
  have hstep :=
    (x_le_pow_and_y_le_pow (one_lt_parityStepX hD hsq) (parityStepY_pos hD hsq) m hm).1
  rw [← parityStepX_def] at hstep
  simpa [a', ← hpow] using hstep

/-- Lower bound `parityStepY D ≤ a.y` for any $a \in \mathrm{Solution₁}(D)$ with $a_x > 1$,
$a_y > 0$, and $\neg(\mathrm{Odd}\,a_x \land \mathrm{Odd}\,a_y)$. -/
theorem parityStepY_le_of_not_odd_and_odd {D : ℤ} {a : Solution₁ D}
    (hax : 1 < a.x) (hay : 0 < a.y)
    (hpar : ¬ (Odd a.x ∧ Odd a.y)) : parityStepY D ≤ a.y := by
  have hD_pos : 0 < D := Solution₁.d_pos_of_one_lt_x hax
  have hsq : ¬ IsSquare D := Solution₁.d_nonsquare_of_one_lt_x hax
  have hne1 : D ≠ 1 := by rintro rfl; exact hsq ⟨1, by ring⟩
  have hD : 2 ≤ D := by omega
  obtain ⟨m, hm, hpow⟩ := exists_pow_of_not_odd_and_odd hax hay hpar
  have hstep :=
    (x_le_pow_and_y_le_pow (one_lt_parityStepX hD hsq) (parityStepY_pos hD hsq) m hm).2
  rw [← parityStepY_def] at hstep
  simpa [← hpow] using hstep

/-- Concrete certificate at $D = 2$ ($\varepsilon = -1$): `fundOneX 2 = 3`, `fundOneY 2 = 2`,
`parityStepX 2 = 3`, `parityStepY 2 = 2`. -/
theorem fundOne_and_parityStep_two :
    fundOneX 2 = 3 ∧ fundOneY 2 = 2 ∧ parityStepX 2 = 3 ∧ parityStepY 2 = 2 := by
  have h2 : ¬ IsSquare (2 : ℤ) := by
    rintro ⟨r, hr⟩
    have hr2 : r * r = 2 := hr.symm
    rcases le_or_gt r 1 with hle | hgt
    · rcases le_or_gt r (-2) with hle2 | hgt2
      · nlinarith
      · interval_cases r <;> omega
    · nlinarith
  have hf := fundX_and_fundY_eq_of_isSignedPellSolution_one (by decide : (2 : ℤ) ≤ 2)
    (x := 1) (by rw [isSignedPellSolution_iff]; decide) le_rfl
  have hfs : fundSign 2 = -1 := by rw [fundSign_def, hf.1, hf.2]; norm_num
  have hpx : pellX 2 2 = 3 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, pellX_succ, pellX_one, pellY_one, hf.1, hf.2]; norm_num
  have hpy : pellY 2 2 = 2 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, pellY_succ, pellX_one, pellY_one, hf.1, hf.2]; norm_num
  have h1 : fundOneSol 2 = Solution₁.mk 3 2 (by decide) := by
    classical
    rw [fundOneSol, dite_eq_left ⟨by decide, h2⟩, dite_eq_right (by rw [hfs]; decide)]
    exact Solution₁.ext (by simp [hpx]) (by simp [hpy])
  have h1x : fundOneX 2 = 3 := by rw [fundOneX_def, h1]; rfl
  have h1y : fundOneY 2 = 2 := by rw [fundOneY_def, h1]; rfl
  have hps : parityStepSol 2 = Solution₁.mk 3 2 (by decide) := by
    rw [parityStepSol_def, ite_eq_right (fun h ↦ absurd (h1y ▸ h.2) (by decide)), h1]
  exact ⟨h1x, h1y, by rw [parityStepX_def, hps]; rfl, by rw [parityStepY_def, hps]; rfl⟩

/-- Concrete certificate at $D = 8$ ($\varepsilon = +1$, joint odd fundamental coordinates):
`fundOneX 8 = 3`, `fundOneY 8 = 1`, `parityStepX 8 = 17`, `parityStepY 8 = 6`. -/
theorem fundOne_and_parityStep_eight :
    fundOneX 8 = 3 ∧ fundOneY 8 = 1 ∧ parityStepX 8 = 17 ∧ parityStepY 8 = 6 := by
  have h8 : ¬ IsSquare (8 : ℤ) := by
    rintro ⟨r, hr⟩
    have hr2 : r * r = 8 := hr.symm
    rcases le_or_gt r 2 with hle | hgt
    · rcases le_or_gt r (-3) with hle2 | hgt2
      · nlinarith
      · interval_cases r <;> omega
    · nlinarith
  have hf := fundX_and_fundY_eq_of_isSignedPellSolution_one (by decide : (2 : ℤ) ≤ 8)
    (x := 3) (by rw [isSignedPellSolution_iff]; decide) (by decide)
  have hfs : fundSign 8 = 1 := by rw [fundSign_def, hf.1, hf.2]; norm_num
  have h1 : fundOneSol 8 = Solution₁.mk 3 1 (by decide) := by
    classical
    rw [fundOneSol, dite_eq_left ⟨by decide, h8⟩, dite_eq_left hfs]
    exact Solution₁.ext (by simp [hf.1]) (by simp [hf.2])
  have h1x : fundOneX 8 = 3 := by rw [fundOneX_def, h1]; rfl
  have h1y : fundOneY 8 = 1 := by rw [fundOneY_def, h1]; rfl
  have hps : parityStepSol 8 = Solution₁.mk 17 6 (by decide) := by
    rw [parityStepSol_def,
      ite_eq_left ⟨by rw [h1x]; decide, by rw [h1y]; decide⟩, h1]
    ext <;> decide
  exact ⟨h1x, h1y, by rw [parityStepX_def, hps]; rfl, by rw [parityStepY_def, hps]; rfl⟩

end CanonicalStep

end PaperLib.NumberTheory.Pell
