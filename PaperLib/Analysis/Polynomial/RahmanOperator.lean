module

public import PaperLib.Analysis.Polynomial.BernsteinLax

import PaperLib.Analysis.Polynomial.PolarDerivative
import Mathlib.Analysis.Complex.Polynomial.GaussLucas

/-!
# Rahman's Class $\mathcal{B}_n$ of Polynomial Operators and Root-Preserving Inequalities

This module formalizes Q. I. Rahman's class $\mathcal{B}_n$ of second-order Euler-type polynomial
operators on $\mathbb{C}[X]$ (Rahman 1969; Rahman and Schmeisser 2002, §14.3), Marden's root
preservation theorem in closed disks (Marden 1966, Corollary 18.3), and Rahman's operator
generalizations of the Bernstein–Walsh, Visser–Jain, Lax, and Ankeny–Rivlin inequalities on the
exterior of the open unit disk.

## Main declarations

- `Polynomial.rahmanCharPoly`, `Polynomial.rahmanCharPoly_def`,
  `Polynomial.eval_rahmanCharPoly`, `Polynomial.rahmanLinearMap`,
  `Polynomial.rahmanLinearMap_def`, `Polynomial.rahmanLinearMap_apply`,
  `Polynomial.eval_rahmanLinearMap`.
- `Polynomial.RahmanOperator`, `Polynomial.norm_le_norm_sub_half_iff`,
  `Polynomial.RahmanOperator.eval_charPoly_half_ne_zero`,
  `Polynomial.RahmanOperator.charPoly_ne_zero`,
  `Polynomial.RahmanOperator.id`, `Polynomial.RahmanOperator.scaledDeriv`,
  `Polynomial.RahmanOperator.scaledSecondDeriv`,
  `Polynomial.RahmanOperator.ofHalfPlaneRoots`.
- `Polynomial.RahmanOperator.apply_C`, `Polynomial.RahmanOperator.apply_one`,
  `Polynomial.RahmanOperator.apply_X_pow_self`,
  `Polynomial.RahmanOperator.norm_eval_X_pow_self`,
  `Polynomial.RahmanOperator.norm_eval_X_pow_self_of_norm_eq_one`,
  `Polynomial.RahmanOperator.apply_comp_C_mul_X`,
  `Polynomial.RahmanOperator.eval_apply_comp_C_mul_X`,
  `Polynomial.RahmanOperator.degree_apply_le`,
  `Polynomial.RahmanOperator.natDegree_apply_le`,
  `Polynomial.RahmanOperator.degree_apply_eq`.
- `Polynomial.RahmanOperator.norm_le_of_eval_apply_eq_zero`,
  `Polynomial.eval_rahmanLinearMap_counterexample`.
- `Polynomial.RahmanOperator.norm_eval_apply_le`,
  `Polynomial.RahmanOperator.circleSupNorm_apply_le`,
  `Polynomial.RahmanOperator.norm_eval_apply_le_norm_eval_apply_conjReverse`,
  `Polynomial.RahmanOperator.norm_eval_apply_add_conjReverse_le`,
  `Polynomial.RahmanOperator.norm_eval_apply_le_of_ne_zero_ball`.

## References

* N. A. Rather, Suhail Gulzar, *On an Operator Preserving Inequalities between Polynomials*,
  arXiv:1304.0067 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace Polynomial

private lemma natCast_mul_sub_one_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    (n : ℂ) * ((n : ℂ) - 1) ≠ 0 := by
  refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ?_
  rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ n)]
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma coeff_comp_C_mul_X (f : ℂ[X]) (c : ℂ) (m : ℕ) :
    (f.comp (C c * X)).coeff m = f.coeff m * c ^ m := by
  induction f using Polynomial.induction_on' with
  | add g₁ g₂ hg₁ hg₂ => simp [add_comp, hg₁, hg₂, add_mul]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split_ifs with hmk
    · subst hmk; ring
    · simp

/-! ### Rahman Characteristic Polynomial and Underlying Linear Operator -/

section RahmanDefs

/-- The **Rahman characteristic polynomial** associated with degree parameter `n : ℕ` and complex
coefficients `c₀, c₁, c₂ : ℂ`:
$u(X) = c_0 + n c_1 X + \frac{n(n - 1)}{2} c_2 X^2 \in \mathbb{C}[X]$. -/
def rahmanCharPoly (n : ℕ) (c₀ c₁ c₂ : ℂ) : ℂ[X] :=
  C c₀ + C ((n : ℂ) * c₁) * X + C ((n * (n - 1) : ℂ) / 2 * c₂) * X ^ 2

/-- Unfolding equation for `Polynomial.rahmanCharPoly`. -/
theorem rahmanCharPoly_def (n : ℕ) (c₀ c₁ c₂ : ℂ) :
    rahmanCharPoly n c₀ c₁ c₂ =
      C c₀ + C ((n : ℂ) * c₁) * X + C ((n * (n - 1) : ℂ) / 2 * c₂) * X ^ 2 := rfl

/-- Evaluation formula for `Polynomial.rahmanCharPoly`. -/
@[simp, grind =]
theorem eval_rahmanCharPoly (n : ℕ) (c₀ c₁ c₂ z : ℂ) :
    (rahmanCharPoly n c₀ c₁ c₂).eval z =
      c₀ + (n : ℂ) * c₁ * z + (n * (n - 1) : ℂ) / 2 * c₂ * z ^ 2 := by
  simp [rahmanCharPoly_def]

/-- Constant coefficient of `Polynomial.rahmanCharPoly`. -/
@[simp, grind =]
theorem coeff_rahmanCharPoly_zero (n : ℕ) (c₀ c₁ c₂ : ℂ) :
    (rahmanCharPoly n c₀ c₁ c₂).coeff 0 = c₀ := by
  simp [rahmanCharPoly_def]

/-- Linear coefficient of `Polynomial.rahmanCharPoly`. -/
@[simp, grind =]
theorem coeff_rahmanCharPoly_one (n : ℕ) (c₀ c₁ c₂ : ℂ) :
    (rahmanCharPoly n c₀ c₁ c₂).coeff 1 = (n : ℂ) * c₁ := by
  simp [rahmanCharPoly_def, mul_assoc]

/-- Quadratic coefficient of `Polynomial.rahmanCharPoly`. -/
@[simp, grind =]
theorem coeff_rahmanCharPoly_two (n : ℕ) (c₀ c₁ c₂ : ℂ) :
    (rahmanCharPoly n c₀ c₁ c₂).coeff 2 = (n * (n - 1) : ℂ) / 2 * c₂ := by
  simp [rahmanCharPoly_def, mul_assoc]

/-- Every coefficient of `Polynomial.rahmanCharPoly` strictly above index `2` vanishes. -/
theorem coeff_rahmanCharPoly_of_gt {n k : ℕ} (hk : 2 < k) (c₀ c₁ c₂ : ℂ) :
    (rahmanCharPoly n c₀ c₁ c₂).coeff k = 0 := by
  rw [rahmanCharPoly_def, coeff_add, coeff_add, coeff_C, ite_eq_right (by omega), coeff_C_mul,
    coeff_X, ite_eq_right (by omega), mul_zero, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega),
    mul_zero, add_zero, add_zero]

/-- The degree of `Polynomial.rahmanCharPoly` is at most `2`. -/
theorem degree_rahmanCharPoly_le (n : ℕ) (c₀ c₁ c₂ : ℂ) :
    (rahmanCharPoly n c₀ c₁ c₂).degree ≤ 2 :=
  (degree_le_iff_coeff_zero _ _).mpr fun _ hk ↦
    coeff_rahmanCharPoly_of_gt (WithBot.coe_lt_coe.mp hk) c₀ c₁ c₂

@[simp, grind =]
theorem rahmanCharPoly_zero_left (c₀ c₁ c₂ : ℂ) :
    rahmanCharPoly 0 c₀ c₁ c₂ = C c₀ := by
  simp [rahmanCharPoly_def]

@[simp, grind =]
theorem rahmanCharPoly_one_left (c₀ c₁ c₂ : ℂ) :
    rahmanCharPoly 1 c₀ c₁ c₂ = C c₀ + C c₁ * X := by
  simp [rahmanCharPoly_def]

/-- The underlying `ℂ`-linear differential operator sending `p : ℂ[X]` to
$c_0 p(X) + \frac{c_1 n}{2} X p'(X) + \frac{c_2 (n / 2)^2}{2} X^2 p''(X)$. -/
def rahmanLinearMap (n : ℕ) (c₀ c₁ c₂ : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  LinearMap.mulLeft ℂ (C c₀) +
    LinearMap.mulLeft ℂ (C (c₁ * (n : ℂ) / 2) * X) ∘ₗ derivative +
    LinearMap.mulLeft ℂ (C (c₂ * ((n : ℂ) / 2) ^ 2 / 2) * X ^ 2) ∘ₗ (derivative ∘ₗ derivative)

/-- Unapplied unfolding equation for `Polynomial.rahmanLinearMap`. -/
theorem rahmanLinearMap_def (n : ℕ) (c₀ c₁ c₂ : ℂ) :
    rahmanLinearMap n c₀ c₁ c₂ =
      LinearMap.mulLeft ℂ (C c₀) +
        LinearMap.mulLeft ℂ (C (c₁ * (n : ℂ) / 2) * X) ∘ₗ derivative +
        LinearMap.mulLeft ℂ (C (c₂ * ((n : ℂ) / 2) ^ 2 / 2) * X ^ 2) ∘ₗ
          (derivative ∘ₗ derivative) := rfl

/-- Explicit polynomial formula for `rahmanLinearMap n c₀ c₁ c₂ p`. -/
theorem rahmanLinearMap_apply (n : ℕ) (c₀ c₁ c₂ : ℂ) (p : ℂ[X]) :
    rahmanLinearMap n c₀ c₁ c₂ p =
      C c₀ * p + C (c₁ * (n : ℂ) / 2) * X * p.derivative +
        C (c₂ * ((n : ℂ) / 2) ^ 2 / 2) * X ^ 2 * p.derivative.derivative := rfl

/-- Pointwise evaluation formula for `Polynomial.rahmanLinearMap`. -/
@[simp, grind =]
theorem eval_rahmanLinearMap (n : ℕ) (c₀ c₁ c₂ : ℂ) (p : ℂ[X]) (z : ℂ) :
    (rahmanLinearMap n c₀ c₁ c₂ p).eval z =
      c₀ * p.eval z + (c₁ * (n : ℂ) / 2) * z * p.derivative.eval z +
        (c₂ * ((n : ℂ) / 2) ^ 2 / 2) * z ^ 2 * p.derivative.derivative.eval z := by
  simp [rahmanLinearMap_apply]

private lemma X_mul_derivative_X_pow (k : ℕ) :
    (X : ℂ[X]) * (X ^ k : ℂ[X]).derivative = C (k : ℂ) * X ^ k := by
  rcases k with _ | k
  · simp
  · rw [derivative_X_pow, Nat.add_sub_cancel]; push_cast; ring

private lemma X_sq_mul_second_derivative_X_pow (k : ℕ) :
    (X ^ 2 : ℂ[X]) * (X ^ k : ℂ[X]).derivative.derivative =
      C (((k * (k - 1) : ℕ) : ℂ)) * X ^ k := by
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [derivative_X_pow, derivative_C_mul, derivative_X_pow]
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one, C_mul, C_add, C_1,
      C_eq_natCast]
    ring

private lemma coeff_rahmanLinearMap (n : ℕ) (c₀ c₁ c₂ : ℂ) (p : ℂ[X]) (k : ℕ) :
    (rahmanLinearMap n c₀ c₁ c₂ p).coeff k =
      (c₀ + (c₁ * (n : ℂ) / 2) * (k : ℂ) +
        (c₂ * ((n : ℂ) / 2) ^ 2 / 2) * (((k * (k - 1) : ℕ) : ℂ))) * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, coeff_add, hf, hg]; ring
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, smul_eq_C_mul,
      coeff_C_mul, coeff_C_mul]
    have hpow : rahmanLinearMap n c₀ c₁ c₂ (X ^ m) =
        C (c₀ + (c₁ * (n : ℂ) / 2) * (m : ℂ) +
          (c₂ * ((n : ℂ) / 2) ^ 2 / 2) * (((m * (m - 1) : ℕ) : ℂ))) * X ^ m := by
      rw [rahmanLinearMap_apply, mul_assoc (C (c₁ * (n : ℂ) / 2)) X, X_mul_derivative_X_pow,
        mul_assoc (C (c₂ * ((n : ℂ) / 2) ^ 2 / 2)) (X ^ 2), X_sq_mul_second_derivative_X_pow,
        ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul, ← add_mul, ← add_mul, ← C_add, ← C_add]
    rw [hpow, coeff_C_mul, coeff_X_pow]
    split_ifs with hkm
    · subst hkm; ring
    · ring

end RahmanDefs

/-! ### Bundled Class $\mathcal{B}_n$ (`Polynomial.RahmanOperator`) -/

/-- **Rahman's class $\mathcal{B}_n$ of polynomial operators** (Rahman 1969; Rahman and Schmeisser
2002, §14.3): a bundled `ℂ`-linear operator
$P \mapsto c_0 P + \frac{c_1 n}{2} X P' + \frac{c_2 (n / 2)^2}{2} X^2 P''$ on $\mathbb{C}[X]$ whose
characteristic polynomial $u(X) = c_0 + n c_1 X + \frac{n(n - 1)}{2} c_2 X^2$ has all complex roots
in the closed half-plane $\{z \in \mathbb{C} : |z| \le |z - n / 2|\}$ (normalized by
$c_1 = c_2 = 0$ in the degenerate case $n = 0$ so that the operator action uniquely determines its
parameters for every $n \in \mathbb{N}$). -/
@[ext]
structure RahmanOperator (n : ℕ) where
  /-- Constant-order coefficient $c_0 \in \mathbb{C}$. -/
  c₀ : ℂ
  /-- Scaled first-derivative coefficient $c_1 \in \mathbb{C}$. -/
  c₁ : ℂ
  /-- Scaled second-derivative coefficient $c_2 \in \mathbb{C}$. -/
  c₂ : ℂ
  /-- Normalization at degree zero: when `n = 0`, the unused first-derivative parameter `c₁`
  vanishes so that the operator action on `ℂ[X]` uniquely determines its parameters. -/
  c₁_eq_zero_of_zero : n = 0 → c₁ = 0 := by
    intro h; first | rfl | omega | exact absurd h (NeZero.ne n)
  /-- Normalization at degree zero: when `n = 0`, the unused second-derivative parameter `c₂`
  vanishes so that the operator action on `ℂ[X]` uniquely determines its parameters. -/
  c₂_eq_zero_of_zero : n = 0 → c₂ = 0 := by
    intro h; first | rfl | omega | exact absurd h (NeZero.ne n)
  /-- Half-plane root condition on `rahmanCharPoly n c₀ c₁ c₂`: every complex root `z` satisfies
  `‖z‖ ≤ ‖z - (n : ℂ) / 2‖`. -/
  norm_le_of_eval_charPoly_eq_zero :
    ∀ z : ℂ, (rahmanCharPoly n c₀ c₁ c₂).eval z = 0 → ‖z‖ ≤ ‖z - (n : ℂ) / 2‖

/-- For `1 ≤ n`, the locus `‖z‖ ≤ ‖z - (n : ℂ) / 2‖` coincides with the closed half-plane
`z.re ≤ (n : ℝ) / 4`. -/
theorem norm_le_norm_sub_half_iff {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ‖z‖ ≤ ‖z - (n : ℂ) / 2‖ ↔ z.re ≤ (n : ℝ) / 4 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  have hdiff : Complex.normSq (z - (n : ℂ) / 2) - Complex.normSq z =
      (n : ℝ) * ((n : ℝ) / 4 - z.re) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.natCast_re, Complex.natCast_im]
    ring
  refine ⟨fun hle ↦ ?_, fun hre ↦ ?_⟩
  · have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) / 4 - z.re) := by linarith
    linarith [(mul_nonneg_iff_of_pos_left hn_pos).mp hnn]
  · have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) / 4 - z.re) := mul_nonneg hn_pos.le (by linarith)
    linarith

namespace RahmanOperator

section BasicAPI

variable {n : ℕ}

/-- Function-like coercion sending `B : RahmanOperator n` and `p : ℂ[X]` to
`rahmanLinearMap n B.c₀ B.c₁ B.c₂ p`. -/
instance instFunLike : FunLike (RahmanOperator n) ℂ[X] ℂ[X] where
  coe B := rahmanLinearMap n B.c₀ B.c₁ B.c₂
  coe_injective B₁ B₂ h := by
    have h0 : B₁.c₀ = B₂.c₀ := by
      simpa [coeff_rahmanLinearMap] using
        congrArg (fun f : ℂ[X] → ℂ[X] ↦ (f 1).coeff 0) h
    rcases eq_or_ne n 0 with rfl | hn0
    · exact RahmanOperator.ext h0
        ((B₁.c₁_eq_zero_of_zero rfl).trans (B₂.c₁_eq_zero_of_zero rfl).symm)
        ((B₁.c₂_eq_zero_of_zero rfl).trans (B₂.c₂_eq_zero_of_zero rfl).symm)
    · have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have h1_raw := congrArg (fun f : ℂ[X] → ℂ[X] ↦ (f X).coeff 1) h
      simp only [coeff_rahmanLinearMap, coeff_X_one, mul_one, Nat.cast_one, Nat.sub_self,
        Nat.cast_zero, mul_zero, add_zero] at h1_raw
      have h1 : B₁.c₁ = B₂.c₁ := by
        have hlin : (B₁.c₁ - B₂.c₁) * ((n : ℂ) / 2) = 0 := by linear_combination h1_raw - h0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right (div_ne_zero hnc two_ne_zero))
      have h2_raw := congrArg (fun f : ℂ[X] → ℂ[X] ↦ (f (X ^ 2)).coeff 2) h
      simp only [coeff_rahmanLinearMap, coeff_X_pow_self, mul_one] at h2_raw
      norm_num at h2_raw
      have h2 : B₁.c₂ = B₂.c₂ := by
        have hquad : (B₁.c₂ - B₂.c₂) * ((n : ℂ) / 2) ^ 2 = 0 := by
          linear_combination h2_raw - h0 - (n : ℂ) * h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_right
          (pow_ne_zero 2 (div_ne_zero hnc two_ne_zero)))
      exact RahmanOperator.ext h0 h1 h2

/-- `ℂ`-linear map class instance for `Polynomial.RahmanOperator`. -/
instance instLinearMapClass : LinearMapClass (RahmanOperator n) ℂ ℂ[X] ℂ[X] where
  map_add B p q := (rahmanLinearMap n B.c₀ B.c₁ B.c₂).map_add p q
  map_smulₛₗ B c p := (rahmanLinearMap n B.c₀ B.c₁ B.c₂).map_smul c p

/-- Bundled `ℂ`-linear endomorphism underlying `B : RahmanOperator n`. -/
def toLinearMap (B : RahmanOperator n) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  rahmanLinearMap n B.c₀ B.c₁ B.c₂

/-- Unfolding equation for `Polynomial.RahmanOperator.toLinearMap`. -/
theorem toLinearMap_def (B : RahmanOperator n) :
    B.toLinearMap = rahmanLinearMap n B.c₀ B.c₁ B.c₂ := rfl

@[simp, grind =]
theorem toLinearMap_apply (B : RahmanOperator n) (p : ℂ[X]) :
    B.toLinearMap p = B p := rfl

@[simp]
theorem coe_toLinearMap (B : RahmanOperator n) :
    ⇑B.toLinearMap = ⇑B := rfl

/-- Explicit polynomial action of `B : RahmanOperator n` on `p : ℂ[X]`. -/
theorem apply_eq_rahmanLinearMap (B : RahmanOperator n) (p : ℂ[X]) :
    B p = rahmanLinearMap n B.c₀ B.c₁ B.c₂ p := rfl

/-- Explicit differential expansion of `B p` for `B : RahmanOperator n`. -/
theorem apply_def (B : RahmanOperator n) (p : ℂ[X]) :
    B p = C B.c₀ * p + C (B.c₁ * (n : ℂ) / 2) * X * p.derivative +
      C (B.c₂ * ((n : ℂ) / 2) ^ 2 / 2) * X ^ 2 * p.derivative.derivative := rfl

/-- Pointwise evaluation of `B p` at `z : ℂ`. -/
@[simp, grind =]
theorem eval_apply (B : RahmanOperator n) (p : ℂ[X]) (z : ℂ) :
    (B p).eval z =
      B.c₀ * p.eval z + (B.c₁ * (n : ℂ) / 2) * z * p.derivative.eval z +
        (B.c₂ * ((n : ℂ) / 2) ^ 2 / 2) * z ^ 2 * p.derivative.derivative.eval z :=
  eval_rahmanLinearMap n B.c₀ B.c₁ B.c₂ p z

/-- The characteristic polynomial $u_B(X) = c_0 + n c_1 X + \frac{n(n - 1)}{2} c_2 X^2$ of
`B : RahmanOperator n`. -/
def charPoly (B : RahmanOperator n) : ℂ[X] :=
  rahmanCharPoly n B.c₀ B.c₁ B.c₂

/-- Unfolding equation for `Polynomial.RahmanOperator.charPoly`. -/
theorem charPoly_def (B : RahmanOperator n) :
    B.charPoly = rahmanCharPoly n B.c₀ B.c₁ B.c₂ := rfl

@[simp, grind =]
theorem eval_charPoly (B : RahmanOperator n) (z : ℂ) :
    B.charPoly.eval z =
      B.c₀ + (n : ℂ) * B.c₁ * z + (n * (n - 1) : ℂ) / 2 * B.c₂ * z ^ 2 :=
  eval_rahmanCharPoly n B.c₀ B.c₁ B.c₂ z

/-- Every root `z` of `B.charPoly` satisfies `‖z‖ ≤ ‖z - (n : ℂ) / 2‖`. -/
theorem norm_le_of_isRoot_charPoly (B : RahmanOperator n) {z : ℂ} (hz : B.charPoly.eval z = 0) :
    ‖z‖ ≤ ‖z - (n : ℂ) / 2‖ :=
  B.norm_le_of_eval_charPoly_eq_zero z hz

/-- For `1 ≤ n`, every root `z` of `B.charPoly` lies in the half-plane `z.re ≤ (n : ℝ) / 4`. -/
theorem re_le_div_four_of_eval_charPoly_eq_zero (hn : 1 ≤ n) (B : RahmanOperator n) {z : ℂ}
    (hz : B.charPoly.eval z = 0) : z.re ≤ (n : ℝ) / 4 :=
  (norm_le_norm_sub_half_iff hn z).mp (B.norm_le_of_eval_charPoly_eq_zero z hz)

/-- For `1 ≤ n` and `B : RahmanOperator n`, `B.charPoly.eval ((n : ℂ) / 2) ≠ 0`. -/
theorem eval_charPoly_half_ne_zero (hn : 1 ≤ n) (B : RahmanOperator n) :
    B.charPoly.eval ((n : ℂ) / 2) ≠ 0 := fun h0 ↦ by
  have hle := B.norm_le_of_eval_charPoly_eq_zero ((n : ℂ) / 2) h0
  rw [sub_self, norm_zero, norm_le_zero_iff] at hle
  exact (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero) hle

/-- For `1 ≤ n` and `B : RahmanOperator n`, the characteristic polynomial `B.charPoly` is
nonzero. -/
theorem charPoly_ne_zero (hn : 1 ≤ n) (B : RahmanOperator n) : B.charPoly ≠ 0 := fun h0 ↦
  B.eval_charPoly_half_ne_zero hn (by simp [h0])

end BasicAPI

/-! ### Canonical Constructors in $\mathcal{B}_n$ -/

section Constructors

/-- The identity operator `P ↦ P` in `RahmanOperator n` (`c₀ = 1, c₁ = 0, c₂ = 0`). -/
def id (n : ℕ) : RahmanOperator n where
  c₀ := 1
  c₁ := 0
  c₂ := 0
  norm_le_of_eval_charPoly_eq_zero z hz := by simp at hz

@[simp, grind =] theorem id_c₀ (n : ℕ) : (RahmanOperator.id n).c₀ = 1 := rfl

@[simp, grind =] theorem id_c₁ (n : ℕ) : (RahmanOperator.id n).c₁ = 0 := rfl

@[simp, grind =] theorem id_c₂ (n : ℕ) : (RahmanOperator.id n).c₂ = 0 := rfl

@[simp, grind =]
theorem id_apply (n : ℕ) (p : ℂ[X]) : RahmanOperator.id n p = p := by
  simp [apply_def]

/-- The scaled first-order Euler derivative operator `P ↦ (n / 2) X P'` in `RahmanOperator n`
for `1 ≤ n` (`c₀ = 0, c₁ = 1, c₂ = 0`). -/
def scaledDeriv (n : ℕ) (hn : 1 ≤ n) : RahmanOperator n where
  c₀ := 0
  c₁ := 1
  c₂ := 0
  norm_le_of_eval_charPoly_eq_zero z hz := by
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hz0 : z = 0 := by simpa [eval_rahmanCharPoly, hnc] using hz
    subst hz0
    exact norm_zero.trans_le (norm_nonneg _)

@[simp, grind =] theorem scaledDeriv_c₀ (n : ℕ) (hn : 1 ≤ n) : (scaledDeriv n hn).c₀ = 0 := rfl

@[simp, grind =] theorem scaledDeriv_c₁ (n : ℕ) (hn : 1 ≤ n) : (scaledDeriv n hn).c₁ = 1 := rfl

@[simp, grind =] theorem scaledDeriv_c₂ (n : ℕ) (hn : 1 ≤ n) : (scaledDeriv n hn).c₂ = 0 := rfl

@[simp, grind =]
theorem scaledDeriv_apply (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X]) :
    scaledDeriv n hn p = C ((n : ℂ) / 2) * X * p.derivative := by
  simp [apply_def]

/-- The scaled second-order Euler operator `P ↦ ((n / 2) ^ 2 / 2) X ^ 2 P''` in
`RahmanOperator n` for `2 ≤ n` (`c₀ = 0, c₁ = 0, c₂ = 1`). -/
def scaledSecondDeriv (n : ℕ) (hn : 2 ≤ n) : RahmanOperator n where
  c₀ := 0
  c₁ := 0
  c₂ := 1
  norm_le_of_eval_charPoly_eq_zero z hz := by
    have hdiv : (n * (n - 1) : ℂ) / 2 ≠ 0 :=
      div_ne_zero (natCast_mul_sub_one_ne_zero hn) two_ne_zero
    have hz0 : z = 0 := by simpa [eval_rahmanCharPoly, hdiv] using hz
    subst hz0
    exact norm_zero.trans_le (norm_nonneg _)

@[simp, grind =]
theorem scaledSecondDeriv_c₀ (n : ℕ) (hn : 2 ≤ n) : (scaledSecondDeriv n hn).c₀ = 0 := rfl

@[simp, grind =]
theorem scaledSecondDeriv_c₁ (n : ℕ) (hn : 2 ≤ n) : (scaledSecondDeriv n hn).c₁ = 0 := rfl

@[simp, grind =]
theorem scaledSecondDeriv_c₂ (n : ℕ) (hn : 2 ≤ n) : (scaledSecondDeriv n hn).c₂ = 1 := rfl

@[simp, grind =]
theorem scaledSecondDeriv_apply (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) :
    scaledSecondDeriv n hn p = C (((n : ℂ) / 2) ^ 2 / 2) * X ^ 2 * p.derivative.derivative := by
  simp [apply_def]

/-- General second-order constructor for `RahmanOperator n` (`2 ≤ n`) prescribed by a nonzero
quadratic parameter `c₂ ≠ 0` and two roots `w₁, w₂ : ℂ` in the half-plane
`{w | w.re ≤ (n : ℝ) / 4}`. -/
def ofHalfPlaneRoots {n : ℕ} (hn : 2 ≤ n) (c₂ w₁ w₂ : ℂ) (hc₂ : c₂ ≠ 0)
    (hw₁ : w₁.re ≤ (n : ℝ) / 4) (hw₂ : w₂.re ≤ (n : ℝ) / 4) : RahmanOperator n where
  c₀ := (n * (n - 1) : ℂ) / 2 * c₂ * w₁ * w₂
  c₁ := -((n - 1 : ℂ) / 2) * c₂ * (w₁ + w₂)
  c₂ := c₂
  norm_le_of_eval_charPoly_eq_zero z hz := by
    have hn1 : 1 ≤ n := by omega
    have hlead : (n * (n - 1) : ℂ) / 2 * c₂ ≠ 0 :=
      mul_ne_zero (div_ne_zero (natCast_mul_sub_one_ne_zero hn) two_ne_zero) hc₂
    have hfac : (rahmanCharPoly n ((n * (n - 1) : ℂ) / 2 * c₂ * w₁ * w₂)
        (-((n - 1 : ℂ) / 2) * c₂ * (w₁ + w₂)) c₂).eval z =
        ((n * (n - 1) : ℂ) / 2 * c₂) * (z - w₁) * (z - w₂) := by
      rw [eval_rahmanCharPoly]; ring
    rw [hfac, mul_assoc, mul_eq_zero, or_iff_right hlead, mul_eq_zero, sub_eq_zero,
      sub_eq_zero] at hz
    rcases hz with rfl | rfl
    · exact (norm_le_norm_sub_half_iff hn1 z).mpr hw₁
    · exact (norm_le_norm_sub_half_iff hn1 z).mpr hw₂

@[simp, grind =]
theorem ofHalfPlaneRoots_c₀ {n : ℕ} (hn : 2 ≤ n) (c₂ w₁ w₂ : ℂ) (hc₂ : c₂ ≠ 0)
    (hw₁ : w₁.re ≤ (n : ℝ) / 4) (hw₂ : w₂.re ≤ (n : ℝ) / 4) :
    (ofHalfPlaneRoots hn c₂ w₁ w₂ hc₂ hw₁ hw₂).c₀ =
      (n * (n - 1) : ℂ) / 2 * c₂ * w₁ * w₂ := rfl

@[simp, grind =]
theorem ofHalfPlaneRoots_c₁ {n : ℕ} (hn : 2 ≤ n) (c₂ w₁ w₂ : ℂ) (hc₂ : c₂ ≠ 0)
    (hw₁ : w₁.re ≤ (n : ℝ) / 4) (hw₂ : w₂.re ≤ (n : ℝ) / 4) :
    (ofHalfPlaneRoots hn c₂ w₁ w₂ hc₂ hw₁ hw₂).c₁ =
      -((n - 1 : ℂ) / 2) * c₂ * (w₁ + w₂) := rfl

@[simp, grind =]
theorem ofHalfPlaneRoots_c₂ {n : ℕ} (hn : 2 ≤ n) (c₂ w₁ w₂ : ℂ) (hc₂ : c₂ ≠ 0)
    (hw₁ : w₁.re ≤ (n : ℝ) / 4) (hw₂ : w₂.re ≤ (n : ℝ) / 4) :
    (ofHalfPlaneRoots hn c₂ w₁ w₂ hc₂ hw₁ hw₂).c₂ = c₂ := rfl

/-- Factored characteristic polynomial of `RahmanOperator.ofHalfPlaneRoots`. -/
theorem charPoly_ofHalfPlaneRoots {n : ℕ} (hn : 2 ≤ n) (c₂ w₁ w₂ : ℂ) (hc₂ : c₂ ≠ 0)
    (hw₁ : w₁.re ≤ (n : ℝ) / 4) (hw₂ : w₂.re ≤ (n : ℝ) / 4) :
    (ofHalfPlaneRoots hn c₂ w₁ w₂ hc₂ hw₁ hw₂).charPoly =
      C ((n * (n - 1) : ℂ) / 2 * c₂) * (X - C w₁) * (X - C w₂) := by
  simp only [charPoly_def, rahmanCharPoly_def, ofHalfPlaneRoots_c₀, ofHalfPlaneRoots_c₁,
    ofHalfPlaneRoots_c₂, div_eq_mul_inv, C_mul, C_neg, C_sub, C_add, C_1]
  ring

/-- Non-degeneracy witness: for every `2 ≤ n`, `ofHalfPlaneRoots` with `c₂ = 1`, `w₁ = -1`,
`w₂ = -2` produces a genuine operator in `RahmanOperator n` with all three parameters
`c₀, c₁, c₂` nonzero. -/
theorem ofHalfPlaneRoots_coeffs_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    let B := ofHalfPlaneRoots hn 1 (-1) (-2) one_ne_zero
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
    B.c₀ ≠ 0 ∧ B.c₁ ≠ 0 ∧ B.c₂ ≠ 0 := by
  dsimp only
  have hn_sub : ((n : ℂ) - 1) ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ n)]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hnn : (n : ℂ) * ((n : ℂ) - 1) ≠ 0 := natCast_mul_sub_one_ne_zero hn
  refine ⟨?_, ?_, one_ne_zero⟩
  · simp only [ofHalfPlaneRoots_c₀]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hnn two_ne_zero) one_ne_zero)
      (by norm_num)) (by norm_num)
  · simp only [ofHalfPlaneRoots_c₁]
    have hsum : ((-1 : ℂ) + -2) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hn_sub two_ne_zero))
      one_ne_zero) hsum

/-- Every second-order operator `B : RahmanOperator n` (`2 ≤ n`, `B.c₂ ≠ 0`) has characteristic
polynomial splitting as `C ((n * (n - 1) : ℂ) / 2 * B.c₂) * (X - C w₁) * (X - C w₂)` with
`‖w₁‖ ≤ ‖w₁ - (n : ℂ) / 2‖` and `‖w₂‖ ≤ ‖w₂ - (n : ℂ) / 2‖`. -/
theorem exists_charPoly_roots_of_c₂_ne_zero {n : ℕ} (hn : 2 ≤ n) (B : RahmanOperator n)
    (hc₂ : B.c₂ ≠ 0) :
    ∃ w₁ w₂ : ℂ,
      ‖w₁‖ ≤ ‖w₁ - (n : ℂ) / 2‖ ∧
      ‖w₂‖ ≤ ‖w₂ - (n : ℂ) / 2‖ ∧
      B.c₀ = (n * (n - 1) : ℂ) / 2 * B.c₂ * w₁ * w₂ ∧
      B.c₁ = -((n - 1 : ℂ) / 2) * B.c₂ * (w₁ + w₂) ∧
      B.charPoly = C ((n * (n - 1) : ℂ) / 2 * B.c₂) * (X - C w₁) * (X - C w₂) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlead : (n * (n - 1) : ℂ) / 2 * B.c₂ ≠ 0 :=
    mul_ne_zero (div_ne_zero (natCast_mul_sub_one_ne_zero hn) two_ne_zero) hc₂
  have hdeg2 : B.charPoly.degree = 2 := by
    refine le_antisymm (degree_rahmanCharPoly_le n B.c₀ B.c₁ B.c₂) ?_
    exact le_degree_of_ne_zero (by simpa [charPoly_def] using hlead)
  have hnat2 : B.charPoly.natDegree = 2 := natDegree_eq_of_degree_eq_some hdeg2
  have hcard : B.charPoly.roots.card = 2 := by
    rw [← (IsAlgClosed.splits B.charPoly).natDegree_eq_card_roots, hnat2]
  obtain ⟨w₁, hw₁_mem⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < B.charPoly.roots.card)
  obtain ⟨t₁, hroots₁⟩ := Multiset.exists_cons_of_mem hw₁_mem
  have hcard₁ : t₁.card = 1 := by
    have h := congrArg Multiset.card hroots₁
    rw [hcard, Multiset.card_cons] at h
    omega
  obtain ⟨w₂, ht₁_eq⟩ := Multiset.card_eq_one.mp hcard₁
  rw [ht₁_eq] at hroots₁
  have hlcoeff : B.charPoly.leadingCoeff = (n * (n - 1) : ℂ) / 2 * B.c₂ := by
    rw [leadingCoeff, hnat2, charPoly_def, coeff_rahmanCharPoly_two]
  have hsplit := (IsAlgClosed.splits B.charPoly).eq_prod_roots
  rw [hlcoeff, hroots₁] at hsplit
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton] at hsplit
  have hpoly : B.charPoly = C ((n * (n - 1) : ℂ) / 2 * B.c₂) * (X - C w₁) * (X - C w₂) := by
    linear_combination hsplit
  have hexp : C ((n * (n - 1) : ℂ) / 2 * B.c₂) * (X - C w₁) * (X - C w₂) =
      rahmanCharPoly n ((n * (n - 1) : ℂ) / 2 * B.c₂ * w₁ * w₂)
        (-(((n - 1 : ℂ) / 2) * B.c₂ * (w₁ + w₂))) B.c₂ := by
    simp only [rahmanCharPoly_def, div_eq_mul_inv, C_mul, C_neg, C_sub, C_add, C_1]
    ring
  have hc0_eq : B.c₀ = (n * (n - 1) : ℂ) / 2 * B.c₂ * w₁ * w₂ := by
    simpa [charPoly_def] using congrArg (fun q : ℂ[X] ↦ q.coeff 0) (hpoly.trans hexp)
  have hc1_eq : B.c₁ = -((n - 1 : ℂ) / 2) * B.c₂ * (w₁ + w₂) := by
    have h1 := congrArg (fun q : ℂ[X] ↦ q.coeff 1) (hpoly.trans hexp)
    simp only [charPoly_def, coeff_rahmanCharPoly_one] at h1
    exact mul_left_cancel₀ hn0 (by linear_combination h1)
  have hw₁_root : B.charPoly.eval w₁ = 0 := by rw [hpoly]; simp
  have hw₂_root : B.charPoly.eval w₂ = 0 := by rw [hpoly]; simp
  exact ⟨w₁, w₂, B.norm_le_of_eval_charPoly_eq_zero w₁ hw₁_root,
    B.norm_le_of_eval_charPoly_eq_zero w₂ hw₂_root, hc0_eq, hc1_eq, hpoly⟩

end Constructors

/-! ### Monomial Eigenvalues, Degree Bounds, and Homogeneous Dilation Equivariance -/

section MonomialAndDilation

variable {n : ℕ}

/-- Coefficient multiplier formula for `B : RahmanOperator n`: `B` multiplies the `k`-th monomial
coefficient by $c_0 + \frac{c_1 n}{2} k + \frac{c_2 (n / 2)^2}{2} k(k - 1)$. -/
theorem coeff_apply (B : RahmanOperator n) (p : ℂ[X]) (k : ℕ) :
    (B p).coeff k =
      (B.c₀ + (B.c₁ * (n : ℂ) / 2) * (k : ℂ) +
        (B.c₂ * ((n : ℂ) / 2) ^ 2 / 2) * (((k * (k - 1) : ℕ) : ℂ))) * p.coeff k :=
  coeff_rahmanLinearMap n B.c₀ B.c₁ B.c₂ p k

/-- Action of `B : RahmanOperator n` on a monomial power `X ^ k`. -/
theorem apply_X_pow (B : RahmanOperator n) (k : ℕ) :
    B (X ^ k) =
      C (B.c₀ + (B.c₁ * (n : ℂ) / 2) * (k : ℂ) +
        (B.c₂ * ((n : ℂ) / 2) ^ 2 / 2) * (((k * (k - 1) : ℕ) : ℂ))) * X ^ k := by
  ext m
  rw [coeff_apply, coeff_C_mul, coeff_X_pow]
  split_ifs with hmk
  · subst hmk; ring
  · simp

/-- Action of `B : RahmanOperator n` on a constant polynomial `C a`. -/
@[simp, grind =]
theorem apply_C (B : RahmanOperator n) (a : ℂ) : B (C a) = C (B.c₀ * a) := by
  simp [apply_def, C_mul]

/-- Action of `B : RahmanOperator n` on the unit polynomial `1`. -/
@[simp, grind =]
theorem apply_one (B : RahmanOperator n) : B 1 = C B.c₀ := by
  simp [apply_def]

/-- Action of `B : RahmanOperator n` on the degree-matched monomial `X ^ n`:
`B (X ^ n) = C (B.charPoly.eval ((n : ℂ) / 2)) * X ^ n`. -/
@[simp, grind =]
theorem apply_X_pow_self (B : RahmanOperator n) :
    B (X ^ n) = C (B.charPoly.eval ((n : ℂ) / 2)) * X ^ n := by
  rw [apply_X_pow, eval_charPoly]
  congr 2
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- Radial homogeneity of `B (X ^ n)`:
`‖(B (X ^ n)).eval z‖ = ‖(B (X ^ n)).eval 1‖ * ‖z‖ ^ n`. -/
theorem norm_eval_X_pow_self (B : RahmanOperator n) (z : ℂ) :
    ‖(B (X ^ n)).eval z‖ = ‖(B (X ^ n)).eval 1‖ * ‖z‖ ^ n := by
  rw [apply_X_pow_self, eval_mul, eval_C, eval_pow, eval_X, eval_mul, eval_C, eval_pow, eval_X,
    one_pow, mul_one, norm_mul, norm_pow]

/-- On the unit circle `‖z‖ = 1`, `‖(B (X ^ n)).eval z‖ = ‖(B (X ^ n)).eval 1‖`. -/
theorem norm_eval_X_pow_self_of_norm_eq_one (B : RahmanOperator n) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(B (X ^ n)).eval z‖ = ‖(B (X ^ n)).eval 1‖ := by
  rw [norm_eval_X_pow_self, hz, one_pow, mul_one]

/-- Every `B : RahmanOperator n` commutes with homogeneous dilation `p ↦ p.comp (C c * X)`. -/
@[simp, grind =]
theorem apply_comp_C_mul_X (B : RahmanOperator n) (c : ℂ) (p : ℂ[X]) :
    B (p.comp (C c * X)) = (B p).comp (C c * X) := by
  ext m
  rw [coeff_apply, coeff_comp_C_mul_X, coeff_comp_C_mul_X, coeff_apply, mul_assoc]

/-- Pointwise dilation equivariance `(B (p.comp (C c * X))).eval z = (B p).eval (c * z)`. -/
@[grind =]
theorem eval_apply_comp_C_mul_X (B : RahmanOperator n) (c : ℂ) (p : ℂ[X]) (z : ℂ) :
    (B (p.comp (C c * X))).eval z = (B p).eval (c * z) := by
  rw [apply_comp_C_mul_X, eval_comp, eval_mul, eval_C, eval_X]

/-- Applying `B : RahmanOperator n` does not increase `Polynomial.degree`. -/
theorem degree_apply_le (B : RahmanOperator n) (p : ℂ[X]) : (B p).degree ≤ p.degree :=
  (degree_le_iff_coeff_zero _ _).mpr fun k hk ↦ by
    rw [coeff_apply, coeff_eq_zero_of_degree_lt hk, mul_zero]

/-- Applying `B : RahmanOperator n` does not increase `Polynomial.natDegree`. -/
theorem natDegree_apply_le (B : RahmanOperator n) (p : ℂ[X]) : (B p).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by
    rw [coeff_apply, coeff_eq_zero_of_natDegree_lt hk, mul_zero]

/-- Exact degree preservation: if `1 ≤ n` and `p.degree = n`, then `(B p).degree = n`. -/
theorem degree_apply_eq (hn : 1 ≤ n) (B : RahmanOperator n) {p : ℂ[X]}
    (hp : p.degree = (n : WithBot ℕ)) : (B p).degree = (n : WithBot ℕ) := by
  refine le_antisymm ((B.degree_apply_le p).trans_eq hp) (le_degree_of_ne_zero ?_)
  have hp0 : p ≠ 0 := ne_zero_of_degree_gt (by rw [hp]; exact WithBot.bot_lt_coe n)
  have hp_coeff : p.coeff n ≠ 0 := by
    rw [← natDegree_eq_of_degree_eq_some hp]
    exact leadingCoeff_ne_zero.mpr hp0
  have hB_coeff : (B p).coeff n = B.charPoly.eval ((n : ℂ) / 2) * p.coeff n := by
    have hcoeff_Xn := congrArg (fun q : ℂ[X] ↦ q.coeff n) B.apply_X_pow_self
    rw [coeff_apply, coeff_X_pow_self, mul_one, coeff_C_mul, coeff_X_pow_self, mul_one] at hcoeff_Xn
    rw [coeff_apply, hcoeff_Xn]
  rw [hB_coeff]
  exact mul_ne_zero (B.eval_charPoly_half_ne_zero hn) hp_coeff

end MonomialAndDilation

/-! ### Marden Corollary 18.3 / Rahman Disk Root-Preservation Theorem -/

section RootPreservation

private def rahmanStep (n d : ℕ) (w z₀ : ℂ) (q : ℂ[X]) : ℂ[X] :=
  C (2 * w * (d : ℂ)) * q + (C ((2 * w - (n : ℂ)) * z₀) - C (2 * w) * X) * q.derivative

private lemma prod_X_sub_C_coeff_card (s : Multiset ℂ) :
    ((s.map fun r ↦ (X : ℂ[X]) - C r).prod).coeff s.card = 1 ∧
      ∀ m > s.card, ((s.map fun r ↦ (X : ℂ[X]) - C r).prod).coeff m = 0 := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, fun m hm ↦ ?_⟩
    simp [coeff_one, show m ≠ 0 by omega]
  | cons a t ih =>
    rcases ih with ⟨hcard, hgt⟩
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hexpand : ((X : ℂ[X]) - C a) * (t.map fun r ↦ (X : ℂ[X]) - C r).prod =
        X * (t.map fun r ↦ (X : ℂ[X]) - C r).prod -
          C a * (t.map fun r ↦ (X : ℂ[X]) - C r).prod := sub_mul X (C a) _
    refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [hexpand, coeff_sub, mul_comm X, coeff_mul_X, coeff_C_mul, hcard, hgt _ (by omega),
        mul_zero, sub_zero]
    · obtain _ | m := m; · omega
      rw [hexpand, coeff_sub, mul_comm X, coeff_mul_X, coeff_C_mul, hgt m (by omega),
        hgt (m + 1) (by omega), mul_zero, sub_zero]

private lemma prod_X_sub_C_coeff_pred_card {s : Multiset ℂ} (hs : 1 ≤ s.card) :
    ((s.map fun r ↦ (X : ℂ[X]) - C r).prod).coeff (s.card - 1) = -s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_sub_cancel,
      Multiset.sum_cons]
    have hexpand : ((X : ℂ[X]) - C a) * (t.map fun r ↦ (X : ℂ[X]) - C r).prod =
        X * (t.map fun r ↦ (X : ℂ[X]) - C r).prod -
          C a * (t.map fun r ↦ (X : ℂ[X]) - C r).prod := sub_mul X (C a) _
    rcases eq_or_ne t.card 0 with ht0 | ht_ne
    · rw [Multiset.card_eq_zero.mp ht0]; simp
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ht_ne
      have iht : ((t.map fun r ↦ (X : ℂ[X]) - C r).prod).coeff m = -t.sum := by
        simpa [hm] using ih (by omega)
      have hct : ((t.map fun r ↦ (X : ℂ[X]) - C r).prod).coeff (m + 1) = 1 := by
        simpa [hm] using (prod_X_sub_C_coeff_card t).1
      rw [hexpand, coeff_sub, mul_comm X, hm, coeff_mul_X, coeff_C_mul, iht, hct]
      ring

private lemma coeff_pred_eq_neg_coeff_mul_sum_roots {d : ℕ} (hd : 1 ≤ d) {q : ℂ[X]}
    (hq : q.degree = (d : WithBot ℕ)) :
    q.coeff (d - 1) = -q.coeff d * q.roots.sum := by
  have hnat : q.natDegree = d := natDegree_eq_of_degree_eq_some hq
  have hcard : q.roots.card = d := by
    rw [← (IsAlgClosed.splits q).natDegree_eq_card_roots, hnat]
  have hsplit := congrArg (fun f : ℂ[X] ↦ f.coeff (d - 1)) (IsAlgClosed.splits q).eq_prod_roots
  rw [coeff_C_mul, leadingCoeff, hnat, ← hcard, prod_X_sub_C_coeff_pred_card (by omega)] at hsplit
  rw [hcard] at hsplit
  linear_combination hsplit

private lemma rahmanStep_degree_and_roots {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {k : ℝ}
    (hk0 : 0 ≤ k) {w z₀ : ℂ} (hz₀ : k < ‖z₀‖) (hw : ‖w‖ ≤ ‖w - (n : ℂ) / 2‖) {q : ℂ[X]}
    (hq_deg : q.degree = (d : WithBot ℕ)) (hq_roots : ∀ ζ : ℂ, q.eval ζ = 0 → ‖ζ‖ ≤ k) :
    (rahmanStep n d w z₀ q).degree = ((d - 1 : ℕ) : WithBot ℕ) ∧
      ∀ ζ : ℂ, (rahmanStep n d w z₀ q).eval ζ = 0 → ‖ζ‖ ≤ k := by
  have hq0 : q ≠ 0 := ne_zero_of_degree_gt (by rw [hq_deg]; exact WithBot.bot_lt_coe d)
  have hq_nat : q.natDegree = d := natDegree_eq_of_degree_eq_some hq_deg
  have hq_coeff_d : q.coeff d ≠ 0 := by rw [← hq_nat]; exact leadingCoeff_ne_zero.mpr hq0
  by_cases hw0 : w = 0
  · subst hw0
    have hstep_eq : rahmanStep n d 0 z₀ q = C (-(n : ℂ) * z₀) * q.derivative := by
      simp [rahmanStep]
    have hz0_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hc_ne : -(n : ℂ) * z₀ ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) hz0_ne
    have hderiv_deg : q.derivative.degree = ((d - 1 : ℕ) : WithBot ℕ) := by
      refine le_antisymm ?_ (le_degree_of_ne_zero ?_)
      · refine (degree_le_iff_coeff_zero _ _).mpr fun m hm ↦ ?_
        have hm' : d - 1 < m := WithBot.coe_lt_coe.mp hm
        have hlt : d < m + 1 := by omega
        have hdm : (d : WithBot ℕ) < ((m + 1 : ℕ) : WithBot ℕ) := Nat.cast_lt.mpr hlt
        rw [coeff_derivative, coeff_eq_zero_of_degree_lt (hq_deg ▸ hdm), zero_mul]
      · have hd1 : d - 1 + 1 = d := by omega
        have hd_ne : ((d - 1 : ℕ) : ℂ) + 1 ≠ 0 := by
          have : ((d - 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simpa using this
        rw [coeff_derivative, hd1]
        exact mul_ne_zero hq_coeff_d hd_ne
    rw [hstep_eq]
    refine ⟨(degree_C_mul hc_ne).trans hderiv_deg, fun ζ hζ ↦ ?_⟩
    rw [eval_mul, eval_C, mul_eq_zero, or_iff_right hc_ne] at hζ
    have hderiv_ne : q.derivative ≠ 0 :=
      ne_zero_of_degree_gt (by rw [hderiv_deg]; exact WithBot.bot_lt_coe _)
    have hq_pos : 0 < q.degree := by
      rw [hq_deg]; exact WithBot.coe_lt_coe.mpr (show 0 < d by omega)
    have hmem_conv := rootSet_derivative_subset_convexHull_rootSet hq_pos
      ((mem_rootSet_of_ne hderiv_ne).mpr (by simpa using hζ))
    have hsub_ball : q.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) k := fun r hr ↦ by
      rw [mem_rootSet_of_ne hq0, coe_aeval_eq_eval] at hr
      simpa [Metric.mem_closedBall, dist_zero_right] using hq_roots r hr
    have hζ_ball := (convex_closedBall (0 : ℂ) k).convexHull_subset_iff.mpr hsub_ball hmem_conv
    simpa [Metric.mem_closedBall, dist_zero_right] using hζ_ball
  · have h2w : 2 * w ≠ 0 := mul_ne_zero two_ne_zero hw0
    let ζ₀ : ℂ := ((2 * w - (n : ℂ)) / (2 * w)) * z₀
    have hstep_polar : rahmanStep n d w z₀ q = C (2 * w) * polarDeriv d ζ₀ q := by
      have hmul : 2 * w * ζ₀ = (2 * w - (n : ℂ)) * z₀ := by
        dsimp only [ζ₀]
        rw [← mul_assoc, mul_div_cancel₀ _ h2w]
      rw [rahmanStep, polarDeriv_apply, ← hmul]
      simp only [C_mul, C_eq_natCast]; ring
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hratio_eq : (2 * w - (n : ℂ)) / (2 * w) = (w - (n : ℂ) / 2) / w := by
      field_simp [hw0]
    have hratio_ge : 1 ≤ ‖(2 * w - (n : ℂ)) / (2 * w)‖ := by
      rw [hratio_eq, norm_div]
      exact (one_le_div hw_pos).mpr hw
    have hζ₀_gt : k < ‖ζ₀‖ := by
      dsimp only [ζ₀]
      rw [norm_mul]
      exact hz₀.trans_le (le_mul_of_one_le_left (norm_nonneg z₀) hratio_ge)
    have hpolar_deg : (polarDeriv d ζ₀ q).degree = ((d - 1 : ℕ) : WithBot ℕ) := by
      refine le_antisymm (degree_polarDeriv_le hd ζ₀ hq_deg.le) (le_degree_of_ne_zero ?_)
      have hsub_one : ((d : ℤ) - ((d - 1 : ℕ) : ℤ) : ℂ) = 1 := by
        have h1 : (d : ℤ) - ((d - 1 : ℕ) : ℤ) = 1 := by omega
        exact_mod_cast h1
      rw [coeff_polarDeriv, show d - 1 + 1 = d by omega, hsub_one, one_mul,
        coeff_pred_eq_neg_coeff_mul_sum_roots hd hq_deg]
      have hrewrite : -q.coeff d * q.roots.sum + (d : ℂ) * ζ₀ * q.coeff d =
          q.coeff d * ((d : ℂ) * ζ₀ - q.roots.sum) := by ring
      rw [hrewrite]
      refine mul_ne_zero hq_coeff_d (sub_ne_zero.mpr fun hsum_eq ↦ ?_)
      have hcard_d : q.roots.card = d := by
        rw [← (IsAlgClosed.splits q).natDegree_eq_card_roots, hq_nat]
      have hsum_le : ‖q.roots.sum‖ ≤ (d : ℝ) * k := by
        calc ‖q.roots.sum‖ ≤ (q.roots.map norm).sum := norm_multiset_sum_le _
          _ ≤ (q.roots.map fun _ : ℂ ↦ k).sum :=
              Multiset.sum_map_le_sum_map norm _ fun r hr ↦
                hq_roots r ((mem_roots hq0).mp hr)
          _ = (d : ℝ) * k := by
              rw [Multiset.map_const', Multiset.sum_replicate, hcard_d, nsmul_eq_mul]
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hdz_gt : (d : ℝ) * k < ‖(d : ℂ) * ζ₀‖ := by
        rw [norm_mul, Complex.norm_natCast]
        exact mul_lt_mul_of_pos_left hζ₀_gt hd_pos
      exact (hsum_le.trans_lt hdz_gt).ne' (congrArg norm hsum_eq)
    rw [hstep_polar]
    refine ⟨(degree_C_mul h2w).trans hpolar_deg, fun ζ hζ ↦ ?_⟩
    rw [eval_mul, eval_C, mul_eq_zero, or_iff_right h2w, ← hq_nat] at hζ
    have hhr : ∀ r ∈ q.rootSet ℂ, ‖r - 0‖ ≤ k := fun r hr ↦ by
      rw [mem_rootSet_of_ne hq0, coe_aeval_eq_eval] at hr
      simpa using hq_roots r hr
    simpa using
      norm_sub_le_of_isRoot_polarDeriv hq0 (hq_nat ▸ hd) hk0 hhr (by simpa using hζ₀_gt) hζ

/-- **Marden's Corollary 18.3 / Rahman's Disk Root-Preservation Theorem**: if `1 ≤ n`,
`B : RahmanOperator n`, `p : ℂ[X]` has exact degree `n`, and every complex root of `p` satisfies
`‖z‖ ≤ k`, then every complex root `z` of `B p` also satisfies `‖z‖ ≤ k`. -/
theorem norm_le_of_eval_apply_eq_zero {n : ℕ} (hn : 1 ≤ n) (B : RahmanOperator n) {p : ℂ[X]}
    (hp : p.degree = (n : WithBot ℕ)) {k : ℝ} (hroots : ∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ k)
    {z : ℂ} (hz : (B p).eval z = 0) : ‖z‖ ≤ k := by
  obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_root p
    (by rw [hp]; exact Nat.cast_ne_zero.mpr (by omega))
  have hk0 : 0 ≤ k := (norm_nonneg r₀).trans (hroots r₀ hr₀)
  by_contra! hz_gt
  have hpz : p.eval z ≠ 0 := fun hp0 ↦ (hroots z hp0).not_gt hz_gt
  by_cases hlin : B.c₂ = 0 ∨ n = 1
  · have hdd_zero :
        (B.c₂ * ((n : ℂ) / 2) ^ 2 / 2) * z ^ 2 * p.derivative.derivative.eval z = 0 := by
      rcases hlin with hc₂ | rfl
      · simp [hc₂]
      · have hp'_le : p.derivative.degree ≤ 0 := by
          refine (degree_le_iff_coeff_zero _ _).mpr fun m hm ↦ ?_
          have hm0 : 0 < m := WithBot.coe_lt_coe.mp hm
          have hlt : 1 < m + 1 := by omega
          have h1m : (1 : WithBot ℕ) < ((m + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast hlt
          rw [coeff_derivative, coeff_eq_zero_of_degree_lt (hp ▸ h1m), zero_mul]
        have hp''_zero : p.derivative.derivative = 0 := by
          rw [eq_C_of_degree_le_zero hp'_le, derivative_C]
        simp [hp''_zero]
    have hBp_eval :
        (B p).eval z = B.c₀ * p.eval z + (B.c₁ * (n : ℂ) / 2) * z * p.derivative.eval z := by
      rw [eval_apply, hdd_zero, add_zero]
    have hquad_zero : (n * (n - 1) : ℂ) / 2 * B.c₂ = 0 := by
      rcases hlin with hc₂ | rfl
      · simp [hc₂]
      · simp
    by_cases hc₁ : B.c₁ = 0
    · have hc₀_ne : B.c₀ ≠ 0 := by
        have hhalf := B.eval_charPoly_half_ne_zero hn
        simpa [eval_charPoly, hc₁, hquad_zero] using hhalf
      rw [hBp_eval, hc₁, zero_mul, zero_div, zero_mul, zero_mul, add_zero] at hz
      exact mul_ne_zero hc₀_ne hpz hz
    · have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      set w₁ : ℂ := -B.c₀ / ((n : ℂ) * B.c₁)
      have hw₁_mul : (n : ℂ) * B.c₁ * w₁ = -B.c₀ :=
        mul_div_cancel₀ (-B.c₀) (mul_ne_zero hnc hc₁)
      have hw₁_c₀ : B.c₀ = -((n : ℂ) * B.c₁ * w₁) := neg_eq_iff_eq_neg.mp hw₁_mul.symm
      have hw₁_root : B.charPoly.eval w₁ = 0 := by
        rw [eval_charPoly, hquad_zero, zero_mul, add_zero, hw₁_mul]; ring
      have hw₁_half : ‖w₁‖ ≤ ‖w₁ - (n : ℂ) / 2‖ :=
        B.norm_le_of_eval_charPoly_eq_zero w₁ hw₁_root
      obtain ⟨hq₁_deg, hq₁_roots⟩ :=
        rahmanStep_degree_and_roots hn hn hk0 hz_gt hw₁_half hp hroots
      have hq₁_eval_ne : (rahmanStep n n w₁ z p).eval z ≠ 0 := fun h0 ↦
        (hq₁_roots z h0).not_gt hz_gt
      have hrel : (B p).eval z = -(B.c₁ / 2) * (rahmanStep n n w₁ z p).eval z := by
        rw [hBp_eval, hw₁_c₀]
        simp only [rahmanStep, eval_add, eval_mul, eval_sub, eval_C, eval_X]
        ring
      rw [hz] at hrel
      exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hc₁ two_ne_zero)) hq₁_eval_ne hrel.symm
  · push Not at hlin
    rcases hlin with ⟨hc₂, hn_ne1⟩
    have hn2 : 2 ≤ n := by omega
    obtain ⟨w₁, w₂, hw₁, hw₂, hc₀_eq, hc₁_eq, _⟩ := B.exists_charPoly_roots_of_c₂_ne_zero hn2 hc₂
    let q₁ : ℂ[X] := rahmanStep n n w₁ z p
    obtain ⟨hq₁_deg, hq₁_roots⟩ := rahmanStep_degree_and_roots hn hn hk0 hz_gt hw₁ hp hroots
    let q₂ : ℂ[X] := rahmanStep n (n - 1) w₂ z q₁
    obtain ⟨_, hq₂_roots⟩ :=
      rahmanStep_degree_and_roots hn (by omega) hk0 hz_gt hw₂ hq₁_deg hq₁_roots
    have hq₂_eval_ne : q₂.eval z ≠ 0 := fun h0 ↦ (hq₂_roots z h0).not_gt hz_gt
    have hq₁_deriv : q₁.derivative =
        C (2 * w₁ * ((n : ℂ) - 1)) * p.derivative +
          (C ((2 * w₁ - (n : ℂ)) * z) - C (2 * w₁) * X) * p.derivative.derivative := by
      dsimp only [q₁, rahmanStep]
      rw [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_mul,
        derivative_sub, derivative_C, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_X, mul_one, zero_sub]
      simp only [C_mul, C_sub, C_1]; ring
    have hrel : (B p).eval z = (B.c₂ / 8) * q₂.eval z := by
      rw [eval_apply, hc₀_eq, hc₁_eq]
      dsimp only [q₂]
      rw [rahmanStep, hq₁_deriv]
      dsimp only [q₁]
      rw [rahmanStep]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, Nat.cast_sub hn, Nat.cast_one]
      ring
    rw [hz] at hrel
    exact mul_ne_zero (div_ne_zero hc₂ (by norm_num)) hq₂_eval_ne hrel.symm

end RootPreservation

end RahmanOperator

/-- **Sharpness of the half-plane condition in Marden–Rahman root preservation**: for `n = 1`,
`c₀ = -1`, `c₁ = 1`, `c₂ = 0`, the characteristic polynomial `rahmanCharPoly 1 (-1) 1 0 = X - 1`
vanishes at `1` outside `{z | ‖z‖ ≤ ‖z - 1 / 2‖}`, and `p = X - 1` has degree `1` with its sole
root inside the closed unit disk `{z | ‖z‖ ≤ 1}`, whereas `(rahmanLinearMap 1 (-1) 1 0 (X - 1))`
vanishes at `z = 2` with `‖(2 : ℂ)‖ > 1`. -/
theorem eval_rahmanLinearMap_counterexample :
    (X - 1 : ℂ[X]).degree = (1 : WithBot ℕ) ∧
      (∀ z : ℂ, (X - 1 : ℂ[X]).eval z = 0 → ‖z‖ ≤ 1) ∧
      (rahmanCharPoly 1 (-1) 1 0).eval 1 = 0 ∧
      ¬ (‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - (1 : ℂ) / 2‖) ∧
      (rahmanLinearMap 1 (-1) 1 0 (X - 1)).eval 2 = 0 ∧
      (1 : ℝ) < ‖(2 : ℂ)‖ := by
  refine ⟨degree_X_sub_C 1, fun z hz ↦ ?_, by simp, ?_, ?_, by norm_num⟩
  · have hz1 : z = 1 := sub_eq_zero.mp (by simpa using hz)
    subst hz1; norm_num
  · rw [show (1 : ℂ) - (1 : ℂ) / 2 = (1 / 2 : ℝ) by norm_num, norm_one,
      Complex.norm_of_nonneg (by positivity)]
    norm_num
  · simp [eval_rahmanLinearMap]; norm_num

namespace RahmanOperator

/-! ### Rahman's Bernstein–Walsh and Lax–Ankeny–Rivlin Operator Inequalities -/

section OperatorInequalities

private lemma exists_unit_phase_rahman {w u : ℂ} (hu : ‖u‖ = 1) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ w = (‖w‖ : ℂ) * ω * u := by
  by_cases hw : w = 0
  · exact ⟨1, norm_one, by simp [hw]⟩
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    refine ⟨w / ((‖w‖ : ℂ) * u), ?_, ?_⟩
    · rw [norm_div, norm_mul, Complex.norm_of_nonneg hw_pos.le, hu, mul_one, div_self hw_pos.ne']
    · field_simp [Complex.ofReal_ne_zero.mpr hw_pos.ne',
        norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)]

private lemma max_norm_roots_lt_one {n : ℕ} (hn : 1 ≤ n) {G : ℂ[X]}
    (hG_deg : G.degree = (n : WithBot ℕ)) (hroots_lt : ∀ w : ℂ, G.eval w = 0 → ‖w‖ < 1) :
    ∃ k₀ : ℝ, k₀ < 1 ∧ ∀ w : ℂ, G.eval w = 0 → ‖w‖ ≤ k₀ := by
  classical
  have hG0 : G ≠ 0 := ne_zero_of_degree_gt (by rw [hG_deg]; exact WithBot.bot_lt_coe n)
  have hcard : 0 < G.roots.card := by
    rw [← (IsAlgClosed.splits G).natDegree_eq_card_roots, natDegree_eq_of_degree_eq_some hG_deg]
    omega
  obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  let S : Finset ℝ := G.roots.toFinset.image norm
  have hS_ne : S.Nonempty := ⟨‖r₀‖, Finset.mem_image.mpr ⟨r₀, Multiset.mem_toFinset.mpr hr₀, rfl⟩⟩
  refine ⟨S.max' hS_ne, ?_, fun w hw ↦ ?_⟩
  · obtain ⟨w, hw_mem, hw_eq⟩ := Finset.mem_image.mp (S.max'_mem hS_ne)
    rw [← hw_eq]
    exact hroots_lt w ((mem_roots hG0).mp (Multiset.mem_toFinset.mp hw_mem))
  · exact Finset.le_max' S ‖w‖
      (Finset.mem_image.mpr ⟨w, Multiset.mem_toFinset.mpr ((mem_roots hG0).mpr hw), rfl⟩)

/-- **Rahman's Bernstein–Walsh Operator Growth Inequality** (Rahman 1969, eq. 5.2): for every
`B : RahmanOperator n`, every `p : ℂ[X]` with `p.degree ≤ n`, and every `z : ℂ` with `1 ≤ ‖z‖`,
`‖(B p).eval z‖ ≤ ‖(B (X ^ n)).eval z‖ * p.circleSupNorm`. -/
theorem norm_eval_apply_le {n : ℕ} (B : RahmanOperator n) {p : ℂ[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(B p).eval z‖ ≤ ‖(B (X ^ n)).eval z‖ * p.circleSupNorm := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [eq_C_of_degree_le_zero hp]
    simp
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    by_cases hp0 : p = 0
    · simp [hp0]
    set M : ℝ := p.circleSupNorm
    have hM_pos : 0 < M := circleSupNorm_pos_iff.mpr hp0
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hBXn_ne : (B (X ^ n)).eval z ≠ 0 := by
      rw [apply_X_pow_self, eval_mul, eval_C, eval_pow, eval_X]
      exact mul_ne_zero (B.eval_charPoly_half_ne_zero hn) (pow_ne_zero n hz0)
    have hBXn_pos : 0 < ‖(B (X ^ n)).eval z‖ := norm_pos_iff.mpr hBXn_ne
    by_contra! hgt
    set lam : ℂ := (B p).eval z / ((M : ℂ) * (B (X ^ n)).eval z)
    have hlam_gt : 1 < ‖lam‖ := by
      dsimp only [lam]
      rw [norm_div, norm_mul, Complex.norm_of_nonneg hM_pos.le, mul_comm M]
      exact (one_lt_div (mul_pos hBXn_pos hM_pos)).mpr hgt
    let G : ℂ[X] := p - C (lam * (M : ℂ)) * X ^ n
    have hp_coeff_zero : ∀ k > n, p.coeff k = 0 := fun k hk ↦
      coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hp (WithBot.coe_lt_coe.mpr hk))
    have hG_deg : G.degree = (n : WithBot ℕ) := by
      refine le_antisymm ((degree_le_iff_coeff_zero _ _).mpr fun k hk ↦ ?_)
        (le_degree_of_ne_zero ?_)
      · have hkn : n < k := WithBot.coe_lt_coe.mp hk
        dsimp only [G]
        rw [coeff_sub, hp_coeff_zero k hkn, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega),
          mul_zero, sub_zero]
      · simp only [G, coeff_sub, coeff_C_mul, coeff_X_pow_self, mul_one, sub_ne_zero]
        intro heq
        have hle : ‖p.coeff n‖ ≤ M := p.norm_coeff_le_circleSupNorm n
        have hlt : M < ‖lam * (M : ℂ)‖ := by
          rw [norm_mul, Complex.norm_of_nonneg hM_pos.le]
          exact lt_mul_of_one_lt_left hM_pos hlam_gt
        exact (hle.trans_lt hlt).ne (congrArg norm heq)
    have hG_roots : ∀ w : ℂ, G.eval w = 0 → ‖w‖ < 1 := fun w hw ↦ by
      by_contra! hw1
      have hpw_eq : p.eval w = lam * (M : ℂ) * w ^ n :=
        sub_eq_zero.mp (by simpa [G] using hw)
      have hbw : ‖p.eval w‖ ≤ ‖w‖ ^ n * M := by
        simpa [max_eq_right hw1] using
          norm_eval_le_max_one_norm_pow_mul_circleSupNorm hp_coeff_zero w
      have hstrict : ‖w‖ ^ n * M < ‖lam * (M : ℂ) * w ^ n‖ := by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg hM_pos.le, norm_pow, mul_comm (‖lam‖ * M)]
        exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left hM_pos hlam_gt)
          (pow_pos (by linarith) n)
      linarith [hpw_eq ▸ hbw]
    obtain ⟨k₀, hk₀_lt, hk₀_le⟩ := max_norm_roots_lt_one hn hG_deg hG_roots
    have hBG_eval : (B G).eval z = 0 := by
      have hmap : B G = B p - (lam * (M : ℂ)) • B (X ^ n) := by
        simp only [G, map_sub, ← smul_eq_C_mul, map_smul]
      rw [hmap, eval_sub, eval_smul, smul_eq_mul, mul_assoc]
      have hcancel : lam * ((M : ℂ) * (B (X ^ n)).eval z) = (B p).eval z :=
        div_mul_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hM_pos.ne') hBXn_ne)
      exact sub_eq_zero.mpr hcancel.symm
    have hz_le := B.norm_le_of_eval_apply_eq_zero hn hG_deg hk₀_le hBG_eval
    linarith

/-- Unit-circle uniform norm specialization of Rahman's Bernstein–Walsh operator inequality:
for `p.degree ≤ n`, `(B p).circleSupNorm ≤ ‖(B (X ^ n)).eval 1‖ * p.circleSupNorm`. -/
theorem circleSupNorm_apply_le {n : ℕ} (B : RahmanOperator n) {p : ℂ[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) :
    (B p).circleSupNorm ≤ ‖(B (X ^ n)).eval 1‖ * p.circleSupNorm :=
  circleSupNorm_le_iff.mpr fun z hz ↦ by
    rw [← B.norm_eval_X_pow_self_of_norm_eq_one hz]
    exact B.norm_eval_apply_le hp hz.ge

/-- Sharpness of `RahmanOperator.circleSupNorm_apply_le` on the monomial `X ^ n`. -/
theorem circleSupNorm_apply_X_pow_self {n : ℕ} (B : RahmanOperator n) :
    (B (X ^ n)).circleSupNorm = ‖(B (X ^ n)).eval 1‖ := by
  rw [apply_X_pow_self, circleSupNorm_C_mul, circleSupNorm_X_pow, mul_one, eval_mul, eval_C,
    eval_pow, eval_X, one_pow, mul_one]

/-- **Conjugate-reciprocal exterior comparison for $\mathcal{B}_n$ operators**: if `p.degree ≤ n`
and `p` has no roots in the open unit disk `{w | ‖w‖ < 1}`, then
`‖(B p).eval z‖ ≤ ‖(B (p.conjReverse n)).eval z‖` for every `z : ℂ` with `1 ≤ ‖z‖`. -/
theorem norm_eval_apply_le_norm_eval_apply_conjReverse {n : ℕ} (B : RahmanOperator n) {p : ℂ[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) (hzero : ∀ w : ℂ, ‖w‖ < 1 → p.eval w ≠ 0) {z : ℂ}
    (hz : 1 ≤ ‖z‖) :
    ‖(B p).eval z‖ ≤ ‖(B (p.conjReverse n)).eval z‖ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [eq_C_of_degree_le_zero hp]
    simp
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hp_coeff : ∀ j > n, p.coeff j = 0 := fun j hj ↦
      coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hp (WithBot.coe_lt_coe.mpr hj))
    let Q : ℂ[X] := p.conjReverse n
    have hstep_r : ∀ r : ℝ, 0 < r → r < 1 →
        ‖(B p).eval ((r : ℂ) * z)‖ ≤ ‖(r : ℂ) ^ n * (B Q).eval (((r⁻¹ : ℝ) : ℂ) * z)‖ := by
      intro r hr_pos hr_lt
      let pr : ℂ[X] := p.comp (C (r : ℂ) * X)
      let Qr : ℂ[X] := pr.conjReverse n
      have hpr_coeff : ∀ j > n, pr.coeff j = 0 := fun j hj ↦ by
        rw [coeff_comp_C_mul_X, hp_coeff j hj, zero_mul]
      have hpr_zero_inv : ∀ w : ℂ, ‖w‖ < r⁻¹ → pr.eval w ≠ 0 := fun w hw ↦ by
        dsimp only [pr]
        rw [eval_comp, eval_mul, eval_C, eval_X]
        refine hzero ((r : ℂ) * w) ?_
        rw [norm_mul, Complex.norm_of_nonneg hr_pos.le]
        calc r * ‖w‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hw hr_pos
          _ = 1 := mul_inv_cancel₀ hr_pos.ne'
      have hpr_zero_ball : ∀ w : ℂ, ‖w‖ < 1 → pr.eval w ≠ 0 := fun w hw ↦
        hpr_zero_inv w (hw.trans ((one_lt_inv₀ hr_pos).mpr hr_lt))
      have hp0_ne : p.eval 0 ≠ 0 := hzero 0 (by simp)
      have hQr_coeff_n : Qr.coeff n ≠ 0 := by
        dsimp only [Qr, pr]
        rw [coeff_conjReverse, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero,
          eval_comp, eval_mul, eval_C, eval_X, mul_zero]
        exact star_ne_zero.mpr hp0_ne
      have hQr_deg : Qr.degree = (n : WithBot ℕ) :=
        le_antisymm (degree_conjReverse_le n pr) (le_degree_of_ne_zero hQr_coeff_n)
      have hQr_roots : ∀ w : ℂ, Qr.eval w = 0 → ‖w‖ ≤ r := fun w hw ↦ by
        simpa [inv_inv] using
          norm_le_inv_of_isRoot_conjReverse hpr_coeff (inv_pos.mpr hr_pos) hpr_zero_inv hw
      have hBQr_ne : (B Qr).eval z ≠ 0 := fun h0 ↦
        (hr_lt.trans_le hz).not_ge (B.norm_le_of_eval_apply_eq_zero hn hQr_deg hQr_roots h0)
      have hQr0 : Qr ≠ 0 := ne_zero_of_degree_gt (by rw [hQr_deg]; exact WithBot.bot_lt_coe n)
      have hpr_n_le_Qr_n : ‖pr.coeff n‖ ≤ ‖Qr.coeff n‖ := by
        have hQr0_eq : ‖Qr.eval 0‖ = ‖pr.coeff n‖ := by
          rw [← coeff_zero_eq_eval_zero]
          dsimp only [Qr]
          simp [coeff_conjReverse]
        have hfac0 := congrArg (fun f : ℂ[X] ↦ ‖f.eval 0‖) (IsAlgClosed.splits Qr).eq_prod_roots
        rw [hQr0_eq, eval_mul, eval_C, norm_mul, leadingCoeff,
          natDegree_eq_of_degree_eq_some hQr_deg, eval_multiset_prod, Multiset.map_map] at hfac0
        have hmap_eq : Qr.roots.map (eval 0 ∘ fun x ↦ X - C x) =
            Qr.roots.map (fun α ↦ -α) :=
          Multiset.map_congr rfl fun α _ ↦ by simp
        rw [hmap_eq] at hfac0
        have hprod_le_aux : ∀ s : Multiset ℂ, (∀ α ∈ s, ‖α‖ ≤ 1) →
            ‖(s.map fun α ↦ -α).prod‖ ≤ 1 := by
          intro s hs
          induction s using Multiset.induction_on with
          | empty => simp
          | cons α t ih =>
            rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_neg]
            exact (mul_le_of_le_one_right (norm_nonneg _)
              (ih fun β hβ ↦ hs β (Multiset.mem_cons_of_mem hβ))).trans
              (hs α (Multiset.mem_cons_self α t))
        have hprod_le : ‖(Qr.roots.map fun α ↦ -α).prod‖ ≤ 1 :=
          hprod_le_aux Qr.roots fun α hα ↦
            (hQr_roots α ((mem_roots hQr0).mp hα)).trans hr_lt.le
        rw [hfac0]
        exact mul_le_of_le_one_right (norm_nonneg _) hprod_le
      have hineq_pr : ‖(B pr).eval z‖ ≤ ‖(B Qr).eval z‖ := by
        by_contra! hgt
        set lam : ℂ := (B pr).eval z / (B Qr).eval z
        have hlam_gt : 1 < ‖lam‖ := by
          dsimp only [lam]; rw [norm_div]
          exact (one_lt_div (norm_pos_iff.mpr hBQr_ne)).mpr hgt
        let H : ℂ[X] := pr - C lam * Qr
        have hH_deg : H.degree = (n : WithBot ℕ) := by
          refine le_antisymm ((degree_le_iff_coeff_zero _ _).mpr fun k hk ↦ ?_)
            (le_degree_of_ne_zero ?_)
          · have hkn : n < k := WithBot.coe_lt_coe.mp hk
            dsimp only [H, Qr]
            rw [coeff_sub, hpr_coeff k hkn, coeff_C_mul, coeff_conjReverse_eq_zero_of_gt hkn,
              mul_zero, sub_zero]
          · simp only [H, coeff_sub, coeff_C_mul, sub_ne_zero]
            intro heq
            have hlt : ‖Qr.coeff n‖ < ‖lam * Qr.coeff n‖ := by
              rw [norm_mul]
              exact lt_mul_of_one_lt_left (norm_pos_iff.mpr hQr_coeff_n) hlam_gt
            exact (hpr_n_le_Qr_n.trans_lt hlt).ne (congrArg norm heq)
        have hH_roots : ∀ w : ℂ, H.eval w = 0 → ‖w‖ < 1 := fun w hw ↦ by
          by_contra! hw1
          have hpr_eq : pr.eval w = lam * Qr.eval w :=
            sub_eq_zero.mp (by simpa [H] using hw)
          have hle_ext := norm_eval_le_norm_eval_conjReverse hpr_coeff hpr_zero_ball hw1
          have hQr_w_ne : Qr.eval w ≠ 0 := fun h0 ↦
            (hr_lt.trans_le hw1).not_ge (hQr_roots w h0)
          have hstrict : ‖Qr.eval w‖ < ‖lam * Qr.eval w‖ := by
            rw [norm_mul]
            exact lt_mul_of_one_lt_left (norm_pos_iff.mpr hQr_w_ne) hlam_gt
          dsimp only [Qr] at hstrict hpr_eq
          linarith [hpr_eq ▸ hle_ext]
        obtain ⟨k₀, hk₀_lt, hk₀_le⟩ := max_norm_roots_lt_one hn hH_deg hH_roots
        have hBH_eval : (B H).eval z = 0 := by
          have hmap : B H = B pr - lam • B Qr := by
            simp only [H, map_sub, ← smul_eq_C_mul, map_smul]
          rw [hmap, eval_sub, eval_smul, smul_eq_mul]
          exact sub_eq_zero.mpr (div_mul_cancel₀ _ hBQr_ne).symm
        linarith [B.norm_le_of_eval_apply_eq_zero hn hH_deg hk₀_le hBH_eval]
      have hQr_eq : Qr = (r : ℂ) ^ n • Q.comp (C ((r⁻¹ : ℝ) : ℂ) * X) := by
        ext j
        rw [smul_eq_C_mul, coeff_C_mul, coeff_comp_C_mul_X]
        dsimp only [Qr, Q, pr]
        rw [coeff_conjReverse, coeff_conjReverse]
        split_ifs with hj
        · rw [coeff_comp_C_mul_X, map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_inv]
          have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          have hpow : (r : ℂ) ^ (n - j) = (r : ℂ) ^ n * ((r : ℂ)⁻¹) ^ j := by
            rw [inv_pow]
            exact (mul_inv_cancel_right₀ (pow_ne_zero j hr_ne) ((r : ℂ) ^ (n - j))).symm.trans
              (by rw [← pow_add, Nat.sub_add_cancel hj])
          rw [hpow]; ring
        · simp
      have hBpr_eq : (B pr).eval z = (B p).eval ((r : ℂ) * z) :=
        B.eval_apply_comp_C_mul_X (r : ℂ) p z
      have hBQr_eq : (B Qr).eval z = (r : ℂ) ^ n * (B Q).eval (((r⁻¹ : ℝ) : ℂ) * z) := by
        rw [hQr_eq, map_smul, eval_smul, smul_eq_mul,
          B.eval_apply_comp_C_mul_X ((r⁻¹ : ℝ) : ℂ) Q z]
      rwa [hBpr_eq, hBQr_eq] at hineq_pr
    have hcont_lhs : ContinuousAt (fun r : ℝ ↦ ‖(B p).eval ((r : ℂ) * z)‖) 1 := by fun_prop
    have hcont_rhs : ContinuousAt
        (fun r : ℝ ↦ ‖(r : ℂ) ^ n * (B Q).eval (((r⁻¹ : ℝ) : ℂ) * z)‖) 1 := by
      refine ContinuousAt.norm (ContinuousAt.mul (by fun_prop) ?_)
      exact (B Q).continuous.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_inv₀ one_ne_zero)).mul
          continuousAt_const)
    have hnhds : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)) := by
      rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
      infer_instance
    have hev : ∀ᶠ (r : ℝ) in nhdsWithin 1 (Set.Ioo 0 1),
        ‖(B p).eval ((r : ℂ) * z)‖ ≤ ‖(r : ℂ) ^ n * (B Q).eval (((r⁻¹ : ℝ) : ℂ) * z)‖ :=
      eventually_nhdsWithin_of_forall fun r hr ↦ hstep_r r hr.1 hr.2
    have hle := le_of_tendsto_of_tendsto hcont_lhs.continuousWithinAt
      hcont_rhs.continuousWithinAt hev
    simpa [Q] using hle

/-- **Rahman's radial sum inequality** (Rahman 1969, eq. 5.4; Rahman and Schmeisser 2002,
Theorem 14.3.2): for `p.degree ≤ n` and `1 ≤ ‖z‖`,
`‖(B p).eval z‖ + ‖(B (p.conjReverse n)).eval z‖ ≤
  (‖(B (X ^ n)).eval z‖ + ‖B.c₀‖) * p.circleSupNorm`. -/
theorem norm_eval_apply_add_conjReverse_le {n : ℕ} (B : RahmanOperator n) {p : ℂ[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(B p).eval z‖ + ‖(B (p.conjReverse n)).eval z‖ ≤
      (‖(B (X ^ n)).eval z‖ + ‖B.c₀‖) * p.circleSupNorm := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [eq_C_of_degree_le_zero hp]
    simp only [apply_C, eval_C, conjReverse_C, monomial_zero_left, pow_zero, apply_one,
      circleSupNorm_C, norm_mul, Complex.norm_conj]
    linarith
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    by_cases hp0 : p = 0
    · simp [hp0]
    set M : ℝ := p.circleSupNorm
    have hM_pos : 0 < M := circleSupNorm_pos_iff.mpr hp0
    have hp_coeff : ∀ j > n, p.coeff j = 0 := fun j hj ↦
      coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hp (WithBot.coe_lt_coe.mpr hj))
    set Q : ℂ[X] := p.conjReverse n
    have hQ_norm : Q.circleSupNorm = M := circleSupNorm_conjReverse hp_coeff
    set u₀ : ℂ := (B (X ^ n)).eval z
    set A : ℝ := ‖(B Q).eval z‖
    have hA_le : A ≤ ‖u₀‖ * M := by
      rw [← hQ_norm]
      exact B.norm_eval_apply_le (degree_conjReverse_le n p) hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hu₀_ne : u₀ ≠ 0 := by
      dsimp only [u₀]
      rw [apply_X_pow_self, eval_mul, eval_C, eval_pow, eval_X]
      exact mul_ne_zero (B.eval_charPoly_half_ne_zero hn) (pow_ne_zero n hz0)
    have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
    let η : ℂ := u₀ / (‖u₀‖ : ℂ)
    have hη_norm : ‖η‖ = 1 := by simp [η, div_self hu₀_pos.ne']
    have hu₀_eq : u₀ = (‖u₀‖ : ℂ) * η := by
      dsimp only [η]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hu₀_pos.ne')]
    obtain ⟨ω, hω_norm, hω_eq⟩ := exists_unit_phase_rahman (w := (B Q).eval z) (u := η) hη_norm
    rw [← show A = ‖(B Q).eval z‖ from rfl] at hω_eq
    have hb_pos : 0 < (‖u₀‖ + ‖B.c₀‖) * M := mul_pos (by positivity) hM_pos
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set ρ : ℝ := 1 + ε / ((‖u₀‖ + ‖B.c₀‖) * M)
    have hρ_gt : 1 < ρ := by dsimp only [ρ]; linarith [div_pos hε hb_pos]
    let c : ℂ := (ρ : ℂ) * starRingEnd ℂ ω * (M : ℂ)
    let G : ℂ[X] := p - C c
    have hG_deg : G.degree ≤ (n : WithBot ℕ) :=
      (degree_sub_le p (C c)).trans
        (max_le hp (degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le n))))
    have hG_zero : ∀ w : ℂ, ‖w‖ < 1 → G.eval w ≠ 0 := fun w hw h0 ↦ by
      have hp_eq : p.eval w = c := sub_eq_zero.mp (by simpa [G] using h0)
      have hpw_le : ‖p.eval w‖ ≤ M := norm_eval_le_circleSupNorm_of_norm_le_one hw.le
      have hc_norm : ‖c‖ = ρ * M := by
        simp [c, hω_norm, abs_of_pos (lt_trans zero_lt_one hρ_gt), abs_of_pos hM_pos, mul_assoc]
      linarith [hp_eq ▸ hpw_le, lt_mul_of_one_lt_left hM_pos hρ_gt]
    have hext := B.norm_eval_apply_le_norm_eval_apply_conjReverse hG_deg hG_zero hz
    have hBG_lhs : ‖(B p).eval z‖ - ρ * ‖B.c₀‖ * M ≤ ‖(B G).eval z‖ := by
      have hmap : B G = B p - C (B.c₀ * c) := by simp [G]
      rw [hmap, eval_sub, eval_C]
      have htri := norm_sub_norm_le ((B p).eval z) (B.c₀ * c)
      have hbc_norm : ‖B.c₀ * c‖ = ρ * ‖B.c₀‖ * M := by
        simp only [c, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ρ),
          Complex.norm_conj, hω_norm, mul_one, Real.norm_of_nonneg hM_pos.le]
        ring
      linarith
    have hG_cr : G.conjReverse n = Q - C ((ρ : ℂ) * ω * (M : ℂ)) * X ^ n := by
      dsimp only [G, c]
      rw [conjReverse_sub, conjReverse_C, ← C_mul_X_pow_eq_monomial]
      congr 2; simp [mul_assoc]
    have hBG_cr_eval : (B (G.conjReverse n)).eval z =
        ((A - ρ * ‖u₀‖ * M : ℝ) : ℂ) * ω * η := by
      calc (B (G.conjReverse n)).eval z
          = (B Q).eval z - ((ρ : ℂ) * ω * (M : ℂ)) * u₀ := by
              rw [hG_cr, map_sub, ← smul_eq_C_mul, map_smul, eval_sub, eval_smul, smul_eq_mul]
        _ = (A : ℂ) * ω * η - ((ρ : ℂ) * ω * (M : ℂ)) * ((‖u₀‖ : ℂ) * η) := by
              rw [hω_eq]; congr 2
        _ = ((A - ρ * ‖u₀‖ * M : ℝ) : ℂ) * ω * η := by push_cast; ring
    have hBG_rhs : ‖(B (G.conjReverse n)).eval z‖ = ρ * ‖u₀‖ * M - A := by
      rw [hBG_cr_eval, norm_mul, norm_mul, hω_norm, mul_one, hη_norm, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      have h1_le : 1 * (‖u₀‖ * M) ≤ ρ * (‖u₀‖ * M) :=
        mul_le_mul_of_nonneg_right hρ_gt.le (by positivity)
      rw [abs_of_nonpos (by linarith)]; ring
    have hρ_expand : ρ * ((‖u₀‖ + ‖B.c₀‖) * M) = (‖u₀‖ + ‖B.c₀‖) * M + ε := by
      dsimp only [ρ]; field_simp [hb_pos.ne']
    linarith

/-- Degree-bounded form of **Rahman's Lax–Ankeny–Rivlin operator inequality**: if `p.degree ≤ n`
and `p` has no roots in `{w | ‖w‖ < 1}`, then
`‖(B p).eval z‖ ≤ ((‖(B (X ^ n)).eval z‖ + ‖B.c₀‖) / 2) * p.circleSupNorm` for `1 ≤ ‖z‖`. -/
theorem norm_eval_apply_le_of_degree_le_of_ne_zero_ball {n : ℕ} (B : RahmanOperator n) {p : ℂ[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) (hzero : ∀ w : ℂ, ‖w‖ < 1 → p.eval w ≠ 0) {z : ℂ}
    (hz : 1 ≤ ‖z‖) :
    ‖(B p).eval z‖ ≤ ((‖(B (X ^ n)).eval z‖ + ‖B.c₀‖) / 2) * p.circleSupNorm := by
  linarith [B.norm_eval_apply_le_norm_eval_apply_conjReverse hp hzero hz,
    B.norm_eval_apply_add_conjReverse_le hp hz]

/-- **Rahman's Lax–Ankeny–Rivlin Operator Inequality** (Rahman 1969, eq. 5.3; Rahman and
Schmeisser 2002, Theorem 14.3.3): if `p : ℂ[X]` has exact degree `n` and no roots in the open
unit disk `{w | ‖w‖ < 1}`, then for every `B : RahmanOperator n` and every `z : ℂ` with
`1 ≤ ‖z‖`,
`‖(B p).eval z‖ ≤ ((‖(B (X ^ n)).eval z‖ + ‖B.c₀‖) / 2) * p.circleSupNorm`. -/
theorem norm_eval_apply_le_of_ne_zero_ball {n : ℕ} (B : RahmanOperator n) {p : ℂ[X]}
    (hp : p.degree = (n : WithBot ℕ)) (hzero : ∀ w : ℂ, ‖w‖ < 1 → p.eval w ≠ 0) {z : ℂ}
    (hz : 1 ≤ ‖z‖) :
    ‖(B p).eval z‖ ≤ ((‖(B (X ^ n)).eval z‖ + ‖B.c₀‖) / 2) * p.circleSupNorm :=
  B.norm_eval_apply_le_of_degree_le_of_ne_zero_ball hp.le hzero hz

/-! ### Sharpness Witnesses on $X^n + 1$ -/

/-- **Sharpness of `norm_eval_apply_le_of_ne_zero_ball` for `RahmanOperator.id n`** on $X^n + 1$
($n \ge 1$) at any real $R \ge 1$. -/
theorem id_X_pow_add_one_eq {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 1 ≤ R) :
    ‖(RahmanOperator.id n (X ^ n + 1)).eval (R : ℂ)‖ =
      ((‖(RahmanOperator.id n (X ^ n)).eval (R : ℂ)‖ + ‖(RahmanOperator.id n).c₀‖) / 2) *
        (X ^ n + 1 : ℂ[X]).circleSupNorm := by
  simp only [id_apply, id_c₀, norm_one, eval_pow, eval_X, norm_pow]
  exact ankeny_rivlin_eq_X_pow_add_one hn hR

/-- **Sharpness of `norm_eval_apply_le_of_ne_zero_ball` for `RahmanOperator.scaledDeriv n hn`** on
$X^n + 1$ ($n \ge 1$) at every `z : ℂ`. -/
theorem scaledDeriv_X_pow_add_one_eq {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ‖(scaledDeriv n hn (X ^ n + 1)).eval z‖ =
      ((‖(scaledDeriv n hn (X ^ n)).eval z‖ + ‖(scaledDeriv n hn).c₀‖) / 2) *
        (X ^ n + 1 : ℂ[X]).circleSupNorm := by
  rw [map_add, apply_one, scaledDeriv_c₀, C_0, add_zero, norm_zero, add_zero,
    circleSupNorm_X_pow_add_one hn]
  ring

end OperatorInequalities

end RahmanOperator

end Polynomial

end
