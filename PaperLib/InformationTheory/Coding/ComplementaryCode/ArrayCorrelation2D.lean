module

public import PaperLib.InformationTheory.Coding.ComplementaryCode.Basic
public import PaperLib.InformationTheory.Coding.ComplementaryCode.CorrelationBound
import Mathlib.Tactic.Linarith

/-!
# Two-Dimensional Aperiodic Array Correlation, 2D-CCC, and 2D-ZCACS

Foundational theory of two-dimensional aperiodic correlation for $M \times N$ complex matrices
`Matrix (Fin M) (Fin N) ℂ`, extending one-dimensional aperiodic correlation in
`PaperLib.InformationTheory.Coding.ComplementaryCode`:

1. **Two-dimensional aperiodic array correlation** (`PaperLib.Matrix.aperiodicCrossCorr2D'`):
   shifted-window expansion for nonnegative lags, zero-lag Frobenius inner product, and reduction
   at $M = 1$ to `PaperLib.Matrix.aperiodicCrossCorrSum`, together with internal sesquilinearity,
   conjugate reflection symmetry, four-quadrant window, out-of-range vanishing, and
   autocorrelation helpers.
2. **Two-dimensional complementary array code sets**
   (`PaperLib.InformationTheory.codeCrossCorr2D`,
   `PaperLib.InformationTheory.IsCompleteComplementaryCode2D`,
   `PaperLib.InformationTheory.IsZCACS2D`, `PaperLib.InformationTheory.IsOptimalZCACS2D`):
   2D-CCC and 2D-ZCACS definitions, one-row reduction to `PaperLib.InformationTheory.IsTypeIZCCS`,
   the Das–Majhi set-size bound $\hat{s} z_1 z_2 \le s (l_1 + z_1 - 1)(l_2 + z_2 - 1)$, and the
   tight bound
   $\hat{s} \le s \lfloor (l_1 + z_1 - 1) / z_1 \rfloor \lfloor (l_2 + z_2 - 1) / z_2 \rfloor$.

## Main declarations

* `PaperLib.Matrix.aperiodicCrossCorr2D'`,
  `PaperLib.Matrix.aperiodicCrossCorr2D_of_nonneg_nonneg'`,
  `PaperLib.Matrix.aperiodicCrossCorr2D_zero'`,
  `PaperLib.Matrix.aperiodicCrossCorr2D_one_row_eq_aperiodicCrossCorrSum`: 2D aperiodic
  cross-correlation, nonnegative-lag window expansion, zero-lag formula, and 1D reduction.
* `PaperLib.InformationTheory.codeCrossCorr2D`, `PaperLib.InformationTheory.codeAutoCorr2D`,
  `PaperLib.InformationTheory.IsCompleteComplementaryCode2D`,
  `PaperLib.InformationTheory.IsZCACS2D`, `PaperLib.InformationTheory.IsOptimalZCACS2D`,
  `PaperLib.InformationTheory.rowArraysToMatrix`: code-family 2D correlation, 2D-CCC, 2D-ZCACS,
  and 1D flattening equivalence.
* `PaperLib.InformationTheory.card_le_of_isZCACS2D`,
  `PaperLib.InformationTheory.card_mul_zcz_le_of_isZCACS2D`,
  `PaperLib.InformationTheory.card_le_of_isZCACS2D_of_dvd`,
  `PaperLib.InformationTheory.isOptimalZCACS2D_of_dvd`: aperiodic 2D-ZCACS set-size bounds and
  divisible optimality criterion.

## References

* Gobinda Ghosh, Sudhan Majhi, Shubhabrata Paul, *A Direct Construction of Optimal 2D-ZCACS with
  Flexible Array Size and Large Set Size*, arXiv:2301.02400 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators

section PrivateHelpers

private lemma mul_star_self_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  change z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma star_mul_self_eq_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  rw [mul_comm, mul_star_self_eq_ofReal_norm_sq]

private lemma sum_norm_sq_le_of_orthogonal_rows {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B]
    (V : A → B → ℂ) {E : ℝ} (hE : 0 < E)
    (hOrtho : ∀ a₁ a₂ : A,
      (∑ b : B, V a₁ b * star (V a₂ b)) = if a₁ = a₂ then (E : ℂ) else 0)
    (b : B) :
    ∑ a : A, ‖V a b‖ ^ 2 ≤ E := by
  classical
  let S : B → ℂ := fun b' ↦ ∑ a : A, star (V a b) * V a b'
  have hS_star : ∀ b' : B, star (S b') = ∑ a : A, star (V a b') * V a b := by
    intro b'
    change starRingEnd ℂ (∑ a : A, star (V a b) * V a b') = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change star (star (V a b) * V a b') = star (V a b') * V a b
    rw [star_mul, star_star]
  have hSb : S b = ((∑ a : A, ‖V a b‖ ^ 2 : ℝ) : ℂ) := by
    simp only [S, star_mul_self_eq_ofReal_norm_sq]
    push_cast
    rfl
  have hSb_star : star (S b) = S b := by
    rw [hSb]
    exact Complex.conj_ofReal _
  let c : ℂ := ((E : ℂ)⁻¹)
  have hc_star : star c = c := by
    simp only [c]
    change starRingEnd ℂ ((E : ℝ)⁻¹ : ℂ) = _
    rw [← Complex.ofReal_inv]
    exact Complex.conj_ofReal _
  let r : B → ℂ := fun b' ↦ (if b = b' then (1 : ℂ) else 0) - c * S b'
  have hnonneg : 0 ≤ ∑ b' : B, ‖r b'‖ ^ 2 :=
    Finset.sum_nonneg fun b' _ ↦ sq_nonneg _
  have hsumC : (((∑ b' : B, ‖r b'‖ ^ 2 : ℝ) : ℂ)) = ∑ b' : B, r b' * star (r b') := by
    simp_rw [mul_star_self_eq_ofReal_norm_sq]
    push_cast
    rfl
  have hexpand : ∀ b' : B,
      r b' * star (r b') =
        (if b = b' then (1 : ℂ) else 0)
        - c * ((if b = b' then (1 : ℂ) else 0) * star (S b'))
        - c * ((if b = b' then (1 : ℂ) else 0) * S b')
        + (c * c) * (S b' * star (S b')) := by
    intro b'
    simp only [r, star_sub, star_mul, hc_star]
    have hdelta : (if b = b' then (1 : ℂ) else 0) * star (if b = b' then (1 : ℂ) else 0) =
        if b = b' then (1 : ℂ) else 0 := by
      split_ifs <;> simp
    have hst : star (if b = b' then (1 : ℂ) else 0) = if b = b' then (1 : ℂ) else 0 := by
      split_ifs <;> simp
    calc ((if b = b' then (1 : ℂ) else 0) - c * S b') *
          (star (if b = b' then (1 : ℂ) else 0) - star (S b') * c)
        = (if b = b' then (1 : ℂ) else 0) * star (if b = b' then (1 : ℂ) else 0)
          - c * ((if b = b' then (1 : ℂ) else 0) * star (S b'))
          - c * (star (if b = b' then (1 : ℂ) else 0) * S b')
          + (c * c) * (S b' * star (S b')) := by ring
      _ = _ := by rw [hdelta, hst]
  have h1 : (∑ b' : B, if b = b' then (1 : ℂ) else 0) = 1 := by simp
  have h2 : (∑ b' : B, (if b = b' then (1 : ℂ) else 0) * star (S b')) = S b := by
    have hite : ∀ b' : B, (if b = b' then (1 : ℂ) else 0) * star (S b') =
        if b' = b then star (S b') else 0 := fun b' ↦ by
      by_cases hbb' : b = b'
      · subst hbb'; simp
      · simp [hbb', Ne.symm hbb']
    simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hSb_star]
  have h3 : (∑ b' : B, (if b = b' then (1 : ℂ) else 0) * S b') = S b := by
    have hite : ∀ b' : B, (if b = b' then (1 : ℂ) else 0) * S b' =
        if b' = b then S b' else 0 := fun b' ↦ by
      by_cases hbb' : b = b'
      · subst hbb'; simp
      · simp [hbb', Ne.symm hbb']
    simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h4 : (∑ b' : B, S b' * star (S b')) = (E : ℂ) * S b := by
    simp_rw [hS_star]
    have hswap :
        (∑ b' : B, (∑ a₁ : A, star (V a₁ b) * V a₁ b') *
            (∑ a₂ : A, star (V a₂ b') * V a₂ b)) =
          ∑ a₁ : A, ∑ a₂ : A,
            (star (V a₁ b) * V a₂ b) * ∑ b' : B, V a₁ b' * star (V a₂ b') := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun b' _ ↦ by ring
    rw [hswap]
    have hinner : ∀ a₁ a₂ : A,
        (star (V a₁ b) * V a₂ b) * (∑ b' : B, V a₁ b' * star (V a₂ b')) =
          if a₂ = a₁ then (E : ℂ) * (star (V a₁ b) * V a₁ b) else 0 := by
      intro a₁ a₂
      rw [hOrtho a₁ a₂]
      split_ifs with ha1 ha2 ha2
      · subst ha1; ring
      · exact False.elim (ha2 ha1.symm)
      · exact False.elim (ha1 ha2.symm)
      · rw [mul_zero]
    simp_rw [hinner, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ← Finset.mul_sum]
    rfl
  have hEne : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hE)
  have htotal : (∑ b' : B, r b' * star (r b')) = 1 - c * S b := by
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      h1, h2, h3, h4]
    have hcE : (c * c) * ((E : ℂ) * S b) = c * S b := by
      simp only [c]
      field_simp
    rw [hcE]
    ring
  rw [htotal, hSb] at hsumC
  have hre := congrArg Complex.re hsumC
  have hre_rhs : (1 - c * ((∑ a : A, ‖V a b‖ ^ 2 : ℝ) : ℂ)).re =
      1 - E⁻¹ * ∑ a : A, ‖V a b‖ ^ 2 := by
    simp only [c, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have hinv : ((E : ℂ)⁻¹).re = E⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hinv]
  rw [Complex.ofReal_re, hre_rhs] at hre
  have hle1 : E⁻¹ * ∑ a : A, ‖V a b‖ ^ 2 ≤ 1 := by linarith
  exact ((inv_mul_le_iff₀ hE).mp hle1).trans_eq (mul_one E)

end PrivateHelpers

namespace PaperLib.Matrix

/-! ### 1. Two-Dimensional Aperiodic Array Correlation -/

section Aperiodic2D

/-- Two-dimensional aperiodic cross-correlation $\mathcal{C}(A, B)(\tau_1, \tau_2)$ between two
$M \times N$ complex matrices at integer shift $(\tau_1, \tau_2) \in \mathbb{Z} \times \mathbb{Z}$,
summing $A_{g_1, i_1} \overline{B_{g_2, i_2}}$ over all in-bounds pairs satisfying
$g_2 = g_1 + \tau_1$ and $i_2 = i_1 + \tau_2$. -/
def aperiodicCrossCorr2D' {M N : ℕ} (A B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) : ℂ :=
  ∑ g₁ : Fin M, ∑ g₂ : Fin M, ∑ i₁ : Fin N, ∑ i₂ : Fin N,
    if (g₂ : ℤ) = (g₁ : ℤ) + τ₁ ∧ (i₂ : ℤ) = (i₁ : ℤ) + τ₂ then
      A g₁ i₁ * star (B g₂ i₂)
    else 0

/-- Function-level definitional formula for `PaperLib.Matrix.aperiodicCrossCorr2D`. -/
private theorem aperiodicCrossCorr2D_def {M N : ℕ} (A B : Matrix (Fin M) (Fin N) ℂ) :
    aperiodicCrossCorr2D' A B = fun τ₁ τ₂ : ℤ ↦
      ∑ g₁ : Fin M, ∑ g₂ : Fin M, ∑ i₁ : Fin N, ∑ i₂ : Fin N,
        if (g₂ : ℤ) = (g₁ : ℤ) + τ₁ ∧ (i₂ : ℤ) = (i₁ : ℤ) + τ₂ then
          A g₁ i₁ * star (B g₂ i₂)
        else 0 := by rfl

/-- Pointwise evaluation formula for `PaperLib.Matrix.aperiodicCrossCorr2D`. -/
theorem aperiodicCrossCorr2D_apply' {M N : ℕ} (A B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D' A B τ₁ τ₂ =
      ∑ g₁ : Fin M, ∑ g₂ : Fin M, ∑ i₁ : Fin N, ∑ i₂ : Fin N,
        if (g₂ : ℤ) = (g₁ : ℤ) + τ₁ ∧ (i₂ : ℤ) = (i₁ : ℤ) + τ₂ then
          A g₁ i₁ * star (B g₂ i₂)
        else 0 := by rfl

/-- Two-dimensional aperiodic autocorrelation
$\mathcal{C}(A)(\tau_1, \tau_2) := \mathcal{C}(A, A)(\tau_1, \tau_2)$ of an $M \times N$ complex
matrix. -/
private def aperiodicAutoCorr2D {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) : ℂ :=
  aperiodicCrossCorr2D' A A τ₁ τ₂

/-- Function-level definitional formula for `PaperLib.Matrix.aperiodicAutoCorr2D`. -/
private theorem aperiodicAutoCorr2D_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    aperiodicAutoCorr2D A = aperiodicCrossCorr2D' A A := by rfl

/-- Pointwise evaluation of `PaperLib.Matrix.aperiodicAutoCorr2D` in terms of
`PaperLib.Matrix.aperiodicCrossCorr2D`. -/
@[local simp]
private theorem aperiodicAutoCorr2D_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicAutoCorr2D A τ₁ τ₂ = aperiodicCrossCorr2D' A A τ₁ τ₂ := by rfl

/-- Pointwise sum expansion of `PaperLib.Matrix.aperiodicAutoCorr2D`. -/
private theorem aperiodicAutoCorr2D_eq_sum {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicAutoCorr2D A τ₁ τ₂ =
      ∑ g₁ : Fin M, ∑ g₂ : Fin M, ∑ i₁ : Fin N, ∑ i₂ : Fin N,
        if (g₂ : ℤ) = (g₁ : ℤ) + τ₁ ∧ (i₂ : ℤ) = (i₁ : ℤ) + τ₂ then
          A g₁ i₁ * star (A g₂ i₂)
        else 0 := by rfl

/-- Two-dimensional aperiodic cross-correlation with `0` on the right vanishes identically. -/
@[local simp]
private theorem aperiodicCrossCorr2D_zero_right {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D' A 0 τ₁ τ₂ = 0 := by
  simp [aperiodicCrossCorr2D_apply']

/-- Two-dimensional aperiodic cross-correlation with `0` on the left vanishes identically. -/
@[local simp]
private theorem aperiodicCrossCorr2D_zero_left {M N : ℕ}
    (B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D' 0 B τ₁ τ₂ = 0 := by
  simp [aperiodicCrossCorr2D_apply']

/-- Additivity of `PaperLib.Matrix.aperiodicCrossCorr2D` in its first matrix argument. -/
private theorem aperiodicCrossCorr2D_add_left {M N : ℕ} (A₁ A₁' B : Matrix (Fin M) (Fin N) ℂ)
    (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D' (A₁ + A₁') B τ₁ τ₂ =
      aperiodicCrossCorr2D' A₁ B τ₁ τ₂ + aperiodicCrossCorr2D' A₁' B τ₁ τ₂ := by
  simp only [aperiodicCrossCorr2D_apply', _root_.Matrix.add_apply, add_mul]
  have hite : ∀ (p : Prop) [Decidable p] (a b : ℂ),
      (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
    intro p _ a b
    split_ifs <;> simp
  simp_rw [hite, Finset.sum_add_distrib]

/-- Additivity of `PaperLib.Matrix.aperiodicCrossCorr2D` in its second matrix argument. -/
private theorem aperiodicCrossCorr2D_add_right {M N : ℕ} (A B B' : Matrix (Fin M) (Fin N) ℂ)
    (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D' A (B + B') τ₁ τ₂ =
      aperiodicCrossCorr2D' A B τ₁ τ₂ + aperiodicCrossCorr2D' A B' τ₁ τ₂ := by
  simp only [aperiodicCrossCorr2D_apply', _root_.Matrix.add_apply, star_add, mul_add]
  have hite : ∀ (p : Prop) [Decidable p] (a b : ℂ),
      (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
    intro p _ a b
    split_ifs <;> simp
  simp_rw [hite, Finset.sum_add_distrib]

/-- Complex linearity of `PaperLib.Matrix.aperiodicCrossCorr2D` in its first matrix argument. -/
private theorem aperiodicCrossCorr2D_smul_left {M N : ℕ} (c : ℂ) (A B : Matrix (Fin M) (Fin N) ℂ)
    (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D' (c • A) B τ₁ τ₂ = c * aperiodicCrossCorr2D' A B τ₁ τ₂ := by
  simp only [aperiodicCrossCorr2D_apply', _root_.Matrix.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> simp

/-- Conjugate linearity of `PaperLib.Matrix.aperiodicCrossCorr2D` in its second matrix argument. -/
private theorem aperiodicCrossCorr2D_smul_right {M N : ℕ} (c : ℂ) (A B : Matrix (Fin M) (Fin N) ℂ)
    (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D' A (c • B) τ₁ τ₂ = star c * aperiodicCrossCorr2D' A B τ₁ τ₂ := by
  simp only [aperiodicCrossCorr2D_apply', _root_.Matrix.smul_apply, smul_eq_mul, star_mul',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> ring

/-- Conjugate reflection symmetry of 2D aperiodic cross-correlation:
$\mathcal{C}(A, B)(-\tau_1, -\tau_2) = \overline{\mathcal{C}(B, A)(\tau_1, \tau_2)}$. -/
private theorem aperiodicCrossCorr2D_neg {M N : ℕ} (A B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D' A B (-τ₁) (-τ₂) = star (aperiodicCrossCorr2D' B A τ₁ τ₂) := by
  simp only [aperiodicCrossCorr2D_apply', star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g₂ _ ↦ Finset.sum_congr rfl fun g₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ ?_
  have heq : ((g₂ : ℤ) = (g₁ : ℤ) + -τ₁ ∧ (i₂ : ℤ) = (i₁ : ℤ) + -τ₂) ↔
      ((g₁ : ℤ) = (g₂ : ℤ) + τ₁ ∧ (i₁ : ℤ) = (i₂ : ℤ) + τ₂) := by omega
  rw [apply_ite star, star_zero]
  split_ifs with h₁ h₂ h₂
  · rw [star_mul', star_star, mul_comm]
  · exact absurd (heq.mp h₁) h₂
  · exact absurd (heq.mpr h₂) h₁
  · rfl

/-- Conjugate reflection symmetry of 2D aperiodic autocorrelation:
$\mathcal{C}(A)(-\tau_1, -\tau_2) = \overline{\mathcal{C}(A)(\tau_1, \tau_2)}$. -/
private theorem aperiodicAutoCorr2D_neg {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicAutoCorr2D A (-τ₁) (-τ₂) = star (aperiodicAutoCorr2D A τ₁ τ₂) :=
  aperiodicCrossCorr2D_neg A A τ₁ τ₂

/-- Explicit shifted-window expansion of `PaperLib.Matrix.aperiodicCrossCorr2D` for
$0 \le \tau_1$ and $0 \le \tau_2$. -/
theorem aperiodicCrossCorr2D_of_nonneg_nonneg' {M N : ℕ} (A B : Matrix (Fin M) (Fin N) ℂ)
    {τ₁ τ₂ : ℤ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    aperiodicCrossCorr2D' A B τ₁ τ₂ =
      ∑ g : Fin (M - τ₁.toNat), ∑ i : Fin (N - τ₂.toNat),
        A ⟨g.val, by omega⟩ ⟨i.val, by omega⟩ *
          star (B ⟨g.val + τ₁.toNat, by omega⟩ ⟨i.val + τ₂.toNat, by omega⟩) := by
  rw [aperiodicCrossCorr2D_apply']
  let P := Fin M × Fin M × Fin N × Fin N
  have hprod :
      (∑ g₁ : Fin M, ∑ g₂ : Fin M, ∑ i₁ : Fin N, ∑ i₂ : Fin N,
        if (g₂ : ℤ) = (g₁ : ℤ) + τ₁ ∧ (i₂ : ℤ) = (i₁ : ℤ) + τ₂ then
          A g₁ i₁ * star (B g₂ i₂) else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : P ↦
          (p.2.1 : ℤ) = (p.1 : ℤ) + τ₁ ∧ (p.2.2.2 : ℤ) = (p.2.2.1 : ℤ) + τ₂),
        A p.1 p.2.2.1 * star (B p.2.1 p.2.2.2) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g₂ _ ↦ (Fintype.sum_prod_type (fun p : Fin N × Fin N ↦
      if (g₂ : ℤ) = (g₁ : ℤ) + τ₁ ∧ (p.2 : ℤ) = (p.1 : ℤ) + τ₂ then
        A g₁ p.1 * star (B g₂ p.2) else 0)).symm
  rw [hprod, ← Fintype.sum_prod_type']
  refine (Finset.sum_bij'
    (fun (gi : Fin (M - τ₁.toNat) × Fin (N - τ₂.toNat)) _ ↦
      ((⟨gi.1.val, by omega⟩ : Fin M), (⟨gi.1.val + τ₁.toNat, by omega⟩ : Fin M),
        (⟨gi.2.val, by omega⟩ : Fin N), (⟨gi.2.val + τ₂.toNat, by omega⟩ : Fin N)))
    (fun (p : P) hp ↦
      ((⟨p.1.val, by
          have hp' := (Finset.mem_filter.mp hp).2
          have hlt := p.2.1.isLt
          omega⟩ : Fin (M - τ₁.toNat)),
        (⟨p.2.2.1.val, by
          have hp' := (Finset.mem_filter.mp hp).2
          have hlt := p.2.2.2.isLt
          omega⟩ : Fin (N - τ₂.toNat))))
    (fun gi _ ↦ by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp only; constructor <;> omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ rfl)
    (fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      refine Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext rfl) (Fin.ext ?_)))
      · dsimp only; omega
      · dsimp only; omega)
    (fun _ _ ↦ rfl)).symm

/-- Explicit shifted-window expansion of `PaperLib.Matrix.aperiodicCrossCorr2D` for
$0 \le \tau_1$ and $\tau_2 < 0$. -/
private theorem aperiodicCrossCorr2D_of_nonneg_neg {M N : ℕ} (A B : Matrix (Fin M) (Fin N) ℂ)
    {τ₁ τ₂ : ℤ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : τ₂ < 0) :
    aperiodicCrossCorr2D' A B τ₁ τ₂ =
      ∑ g : Fin (M - τ₁.toNat), ∑ i : Fin (N - (-τ₂).toNat),
        A ⟨g.val, by omega⟩ ⟨i.val + (-τ₂).toNat, by omega⟩ *
          star (B ⟨g.val + τ₁.toNat, by omega⟩ ⟨i.val, by omega⟩) := by
  rw [aperiodicCrossCorr2D_apply']
  let P := Fin M × Fin M × Fin N × Fin N
  have hprod :
      (∑ g₁ : Fin M, ∑ g₂ : Fin M, ∑ i₁ : Fin N, ∑ i₂ : Fin N,
        if (g₂ : ℤ) = (g₁ : ℤ) + τ₁ ∧ (i₂ : ℤ) = (i₁ : ℤ) + τ₂ then
          A g₁ i₁ * star (B g₂ i₂) else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : P ↦
          (p.2.1 : ℤ) = (p.1 : ℤ) + τ₁ ∧ (p.2.2.2 : ℤ) = (p.2.2.1 : ℤ) + τ₂),
        A p.1 p.2.2.1 * star (B p.2.1 p.2.2.2) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g₂ _ ↦ (Fintype.sum_prod_type (fun p : Fin N × Fin N ↦
      if (g₂ : ℤ) = (g₁ : ℤ) + τ₁ ∧ (p.2 : ℤ) = (p.1 : ℤ) + τ₂ then
        A g₁ p.1 * star (B g₂ p.2) else 0)).symm
  rw [hprod, ← Fintype.sum_prod_type']
  refine (Finset.sum_bij'
    (fun (gi : Fin (M - τ₁.toNat) × Fin (N - (-τ₂).toNat)) _ ↦
      ((⟨gi.1.val, by omega⟩ : Fin M), (⟨gi.1.val + τ₁.toNat, by omega⟩ : Fin M),
        (⟨gi.2.val + (-τ₂).toNat, by omega⟩ : Fin N), (⟨gi.2.val, by omega⟩ : Fin N)))
    (fun (p : P) hp ↦
      ((⟨p.1.val, by
          have hp' := (Finset.mem_filter.mp hp).2
          have hlt := p.2.1.isLt
          omega⟩ : Fin (M - τ₁.toNat)),
        (⟨p.2.2.2.val, by
          have hp' := (Finset.mem_filter.mp hp).2
          have hlt := p.2.2.1.isLt
          omega⟩ : Fin (N - (-τ₂).toNat))))
    (fun gi _ ↦ by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp only; constructor <;> omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ rfl)
    (fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      refine Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext rfl)))
      · dsimp only; omega
      · dsimp only; omega)
    (fun _ _ ↦ rfl)).symm

/-- Explicit shifted-window expansion of `PaperLib.Matrix.aperiodicCrossCorr2D` for
$\tau_1 < 0$ and $0 \le \tau_2$. -/
private theorem aperiodicCrossCorr2D_of_neg_nonneg {M N : ℕ} (A B : Matrix (Fin M) (Fin N) ℂ)
    {τ₁ τ₂ : ℤ} (hτ₁ : τ₁ < 0) (hτ₂ : 0 ≤ τ₂) :
    aperiodicCrossCorr2D' A B τ₁ τ₂ =
      ∑ g : Fin (M - (-τ₁).toNat), ∑ i : Fin (N - τ₂.toNat),
        A ⟨g.val + (-τ₁).toNat, by omega⟩ ⟨i.val, by omega⟩ *
          star (B ⟨g.val, by omega⟩ ⟨i.val + τ₂.toNat, by omega⟩) := by
  have heq := aperiodicCrossCorr2D_neg B A τ₁ τ₂
  have hrev := congrArg star heq
  rw [star_star] at hrev
  rw [← hrev]
  by_cases h0 : τ₂ = 0
  · subst h0
    rw [neg_zero, aperiodicCrossCorr2D_of_nonneg_nonneg' B A (by omega) le_rfl, star_sum]
    simp only [Int.toNat_zero, add_zero]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul', star_star, mul_comm]
  · rw [aperiodicCrossCorr2D_of_nonneg_neg B A (by omega) (by omega), star_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [star_sum]
    refine (Fintype.sum_equiv (finCongr (by omega : N - τ₂.toNat = N - (-(-τ₂)).toNat))
      _ _ fun i ↦ ?_).symm
    rw [star_mul', star_star, mul_comm]
    congr 1
    exact congrArg star (congrArg (B _) (Fin.ext (by simp [neg_neg])))

/-- Explicit shifted-window expansion of `PaperLib.Matrix.aperiodicCrossCorr2D` for
$\tau_1 < 0$ and $\tau_2 < 0$. -/
private theorem aperiodicCrossCorr2D_of_neg_neg {M N : ℕ} (A B : Matrix (Fin M) (Fin N) ℂ)
    {τ₁ τ₂ : ℤ} (hτ₁ : τ₁ < 0) (hτ₂ : τ₂ < 0) :
    aperiodicCrossCorr2D' A B τ₁ τ₂ =
      ∑ g : Fin (M - (-τ₁).toNat), ∑ i : Fin (N - (-τ₂).toNat),
        A ⟨g.val + (-τ₁).toNat, by omega⟩ ⟨i.val + (-τ₂).toNat, by omega⟩ *
          star (B ⟨g.val, by omega⟩ ⟨i.val, by omega⟩) := by
  have heq := aperiodicCrossCorr2D_neg B A τ₁ τ₂
  have hrev := congrArg star heq
  rw [star_star] at hrev
  rw [← hrev, aperiodicCrossCorr2D_of_nonneg_nonneg' B A (by omega) (by omega), star_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_mul', star_star, mul_comm]

/-- Vanishing of `PaperLib.Matrix.aperiodicCrossCorr2D` whenever $M \le |\tau_1|$. -/
private theorem aperiodicCrossCorr2D_eq_zero_of_le_left {M N : ℕ} (A B : Matrix (Fin M) (Fin N) ℂ)
    {τ₁ τ₂ : ℤ} (hτ₁ : (M : ℤ) ≤ |τ₁|) : aperiodicCrossCorr2D' A B τ₁ τ₂ = 0 := by
  rw [aperiodicCrossCorr2D_apply']
  refine Finset.sum_eq_zero fun g₁ _ ↦ Finset.sum_eq_zero fun g₂ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
  have hg₁ : (g₁.val : ℤ) < M := Nat.cast_lt.mpr g₁.isLt
  have hg₂ : (g₂.val : ℤ) < M := Nat.cast_lt.mpr g₂.isLt
  rcases abs_choice τ₁ with h | h <;> split_ifs with heq <;> first | rfl | (exfalso; omega)

/-- Vanishing of `PaperLib.Matrix.aperiodicCrossCorr2D` whenever $N \le |\tau_2|$. -/
private theorem aperiodicCrossCorr2D_eq_zero_of_le_right {M N : ℕ} (A B : Matrix (Fin M) (Fin N) ℂ)
    {τ₁ τ₂ : ℤ} (hτ₂ : (N : ℤ) ≤ |τ₂|) : aperiodicCrossCorr2D' A B τ₁ τ₂ = 0 := by
  rw [aperiodicCrossCorr2D_apply']
  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
  have hi₁ : (i₁.val : ℤ) < N := Nat.cast_lt.mpr i₁.isLt
  have hi₂ : (i₂.val : ℤ) < N := Nat.cast_lt.mpr i₂.isLt
  rcases abs_choice τ₂ with h | h <;> split_ifs with heq <;> first | rfl | (exfalso; omega)

/-- Zero-lag 2D aperiodic cross-correlation is the Frobenius inner product of $A$ and $B$. -/
@[simp]
theorem aperiodicCrossCorr2D_zero' {M N : ℕ} (A B : Matrix (Fin M) (Fin N) ℂ) :
    aperiodicCrossCorr2D' A B 0 0 = ∑ g : Fin M, ∑ i : Fin N, A g i * star (B g i) := by
  rw [aperiodicCrossCorr2D_apply']
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  rw [Finset.sum_eq_single g₁]
  · refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro i₂ _ hi₂
      split_ifs with heq
      · exfalso; exact hi₂ (Fin.ext (by omega))
      · rfl
    · intro hmem; exact absurd (Finset.mem_univ i₁) hmem
  · intro g₂ _ hg₂
    refine Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
    split_ifs with heq
    · exfalso; exact hg₂ (Fin.ext (by omega))
    · rfl
  · intro hmem; exact absurd (Finset.mem_univ g₁) hmem

/-- Zero-lag 2D aperiodic autocorrelation equals the squared Frobenius norm. -/
private theorem aperiodicAutoCorr2D_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    aperiodicAutoCorr2D A 0 0 = ∑ g : Fin M, ∑ i : Fin N, ((‖A g i‖ : ℝ) : ℂ) ^ 2 := by
  rw [aperiodicAutoCorr2D_apply, aperiodicCrossCorr2D_zero']
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun i _ ↦
    mul_star_self_eq_ofReal_norm_sq (A g i)

/-- Zero-lag 2D aperiodic autocorrelation of a unit-modulus $M \times N$ array equals $M N$. -/
private theorem aperiodicAutoCorr2D_zero_of_norm_eq_one {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℂ}
    (hA : ∀ g i, ‖A g i‖ = 1) :
    aperiodicAutoCorr2D A 0 0 = (M * N : ℂ) := by
  rw [aperiodicAutoCorr2D_zero]
  have hterm : ∀ (g : Fin M) (i : Fin N), ((‖A g i‖ : ℝ) : ℂ) ^ 2 = 1 := fun g i ↦ by
    rw [hA g i]; simp
  simp [hterm]

/-- At row count $M = 1$ and $\tau_1 = 0$, 2D aperiodic cross-correlation coincides with the
1D matrix cross-correlation sum `PaperLib.Matrix.aperiodicCrossCorrSum`. -/
theorem aperiodicCrossCorr2D_one_row_eq_aperiodicCrossCorrSum {N : ℕ}
    (A B : Matrix (Fin 1) (Fin N) ℂ) (τ₂ : ℤ) :
    aperiodicCrossCorr2D' A B 0 τ₂ = aperiodicCrossCorrSum A B τ₂ := by
  rw [aperiodicCrossCorr2D_apply', aperiodicCrossCorrSum_apply]
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  rw [Fin.sum_univ_one]
  have hg1 : g₁ = 0 := Fin.ext (by omega)
  subst hg1
  simp only [Fin.val_zero, Int.ofNat_zero, zero_add, true_and]

end Aperiodic2D

end PaperLib.Matrix

namespace PaperLib.InformationTheory

/-! ### 2. Code-Family 2D Correlation, 2D-CCC, and 2D-ZCACS -/

section CodeSet2D

/-- Code-family 2D aperiodic cross-correlation sum
$\mathcal{C}(\mathbf{A}, \mathbf{B})(\tau_1, \tau_2) :=
\sum_{\theta = 0}^{S - 1} \mathcal{C}(A_\theta, B_\theta)(\tau_1, \tau_2)$
for two families of $S$ arrays of size $l_1 \times l_2$. -/
def codeCrossCorr2D {S l₁ l₂ : ℕ} (A B : Fin S → Matrix (Fin l₁) (Fin l₂) ℂ)
    (τ₁ τ₂ : ℤ) : ℂ :=
  ∑ θ : Fin S, Matrix.aperiodicCrossCorr2D' (A θ) (B θ) τ₁ τ₂

/-- Function-level definitional formula for `PaperLib.InformationTheory.codeCrossCorr2D`. -/
theorem codeCrossCorr2D_def {S l₁ l₂ : ℕ} (A B : Fin S → Matrix (Fin l₁) (Fin l₂) ℂ) :
    codeCrossCorr2D A B = fun τ₁ τ₂ : ℤ ↦
      ∑ θ : Fin S, Matrix.aperiodicCrossCorr2D' (A θ) (B θ) τ₁ τ₂ := by rfl

/-- Pointwise evaluation formula for `PaperLib.InformationTheory.codeCrossCorr2D`. -/
@[simp]
theorem codeCrossCorr2D_apply {S l₁ l₂ : ℕ} (A B : Fin S → Matrix (Fin l₁) (Fin l₂) ℂ)
    (τ₁ τ₂ : ℤ) :
    codeCrossCorr2D A B τ₁ τ₂ =
      ∑ θ : Fin S, Matrix.aperiodicCrossCorr2D' (A θ) (B θ) τ₁ τ₂ := by rfl

/-- Code-family 2D aperiodic autocorrelation sum
$\mathcal{C}(\mathbf{A})(\tau_1, \tau_2) := \mathcal{C}(\mathbf{A}, \mathbf{A})(\tau_1, \tau_2)$.
-/
def codeAutoCorr2D {S l₁ l₂ : ℕ} (A : Fin S → Matrix (Fin l₁) (Fin l₂) ℂ) (τ₁ τ₂ : ℤ) : ℂ :=
  codeCrossCorr2D A A τ₁ τ₂

/-- Function-level definitional formula for `PaperLib.InformationTheory.codeAutoCorr2D`. -/
theorem codeAutoCorr2D_def {S l₁ l₂ : ℕ} (A : Fin S → Matrix (Fin l₁) (Fin l₂) ℂ) :
    codeAutoCorr2D A = codeCrossCorr2D A A := by rfl

/-- Pointwise reduction of `PaperLib.InformationTheory.codeAutoCorr2D` to
`PaperLib.InformationTheory.codeCrossCorr2D`. -/
@[simp]
theorem codeAutoCorr2D_apply {S l₁ l₂ : ℕ} (A : Fin S → Matrix (Fin l₁) (Fin l₂) ℂ)
    (τ₁ τ₂ : ℤ) :
    codeAutoCorr2D A τ₁ τ₂ = codeCrossCorr2D A A τ₁ τ₂ := by rfl

/-- Conjugate reflection symmetry of code-family 2D aperiodic cross-correlation. -/
theorem codeCrossCorr2D_neg {S l₁ l₂ : ℕ} (A B : Fin S → Matrix (Fin l₁) (Fin l₂) ℂ)
    (τ₁ τ₂ : ℤ) :
    codeCrossCorr2D A B (-τ₁) (-τ₂) = star (codeCrossCorr2D B A τ₁ τ₂) := by
  simp only [codeCrossCorr2D_apply, Matrix.aperiodicCrossCorr2D_neg]
  change _ = starRingEnd ℂ _
  rw [map_sum]
  rfl

/-- Conjugate reflection symmetry of code-family 2D aperiodic autocorrelation. -/
theorem codeAutoCorr2D_neg {S l₁ l₂ : ℕ} (A : Fin S → Matrix (Fin l₁) (Fin l₂) ℂ)
    (τ₁ τ₂ : ℤ) :
    codeAutoCorr2D A (-τ₁) (-τ₂) = star (codeAutoCorr2D A τ₁ τ₂) :=
  codeCrossCorr2D_neg A A τ₁ τ₂

/-- Zero-lag code-family 2D aperiodic autocorrelation equals total Frobenius energy. -/
theorem codeAutoCorr2D_zero {S l₁ l₂ : ℕ} (A : Fin S → Matrix (Fin l₁) (Fin l₂) ℂ) :
    codeAutoCorr2D A 0 0 =
      ∑ θ : Fin S, ∑ g : Fin l₁, ∑ i : Fin l₂, ((‖A θ g i‖ : ℝ) : ℂ) ^ 2 := by
  rw [codeAutoCorr2D_apply, codeCrossCorr2D_apply]
  refine Finset.sum_congr rfl fun θ _ ↦ Matrix.aperiodicAutoCorr2D_zero (A θ)

/-- Zero-lag code-family 2D aperiodic autocorrelation of unit-modulus arrays equals
$S \cdot l_1 \cdot l_2$. -/
theorem codeAutoCorr2D_zero_of_norm_eq_one {S l₁ l₂ : ℕ}
    {A : Fin S → Matrix (Fin l₁) (Fin l₂) ℂ} (hA : ∀ θ g i, ‖A θ g i‖ = 1) :
    codeAutoCorr2D A 0 0 = (S : ℂ) * (l₁ : ℂ) * (l₂ : ℂ) := by
  rw [codeAutoCorr2D_apply, codeCrossCorr2D_apply]
  have hrow : ∀ θ : Fin S, Matrix.aperiodicCrossCorr2D' (A θ) (A θ) 0 0 = (l₁ * l₂ : ℂ) :=
    fun θ ↦ Matrix.aperiodicAutoCorr2D_zero_of_norm_eq_one (hA θ)
  simp [hrow, mul_assoc]

/-- Vanishing of `PaperLib.InformationTheory.codeCrossCorr2D` whenever $l_1 \le |\tau_1|$. -/
theorem codeCrossCorr2D_eq_zero_of_le_left {S l₁ l₂ : ℕ}
    (A B : Fin S → Matrix (Fin l₁) (Fin l₂) ℂ) {τ₁ τ₂ : ℤ} (hτ₁ : (l₁ : ℤ) ≤ |τ₁|) :
    codeCrossCorr2D A B τ₁ τ₂ = 0 := by
  rw [codeCrossCorr2D_apply]
  exact Finset.sum_eq_zero fun θ _ ↦ Matrix.aperiodicCrossCorr2D_eq_zero_of_le_left _ _ hτ₁

/-- Vanishing of `PaperLib.InformationTheory.codeCrossCorr2D` whenever $l_2 \le |\tau_2|$. -/
theorem codeCrossCorr2D_eq_zero_of_le_right {S l₁ l₂ : ℕ}
    (A B : Fin S → Matrix (Fin l₁) (Fin l₂) ℂ) {τ₁ τ₂ : ℤ} (hτ₂ : (l₂ : ℤ) ≤ |τ₂|) :
    codeCrossCorr2D A B τ₁ τ₂ = 0 := by
  rw [codeCrossCorr2D_apply]
  exact Finset.sum_eq_zero fun θ _ ↦ Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ hτ₂

/-- A collection $\mathbf{A} = \{\mathbf{A}^0, \dots, \mathbf{A}^{K - 1}\}$ of $K$ sets of $S$
arrays of size $l_1 \times l_2$ is a $(K, S, l_1, l_2)$ two-dimensional Complete Complementary Code
(2D-CCC) if $K = S$ and $\mathcal{C}(\mathbf{A}^k, \mathbf{A}^{k'})(\tau_1, \tau_2) =
S l_1 l_2 \cdot \delta_{k, k'} \delta_{(\tau_1, \tau_2), (0, 0)}$ for all
$\tau_1, \tau_2 \in \mathbb{Z}$. -/
def IsCompleteComplementaryCode2D (K S l₁ l₂ : ℕ)
    (A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ) : Prop :=
  K = S ∧ ∀ (k k' : Fin K) (τ₁ τ₂ : ℤ),
    codeCrossCorr2D (A k) (A k') τ₁ τ₂ =
      if k = k' ∧ τ₁ = 0 ∧ τ₂ = 0 then (S : ℂ) * (l₁ : ℂ) * (l₂ : ℂ) else 0

/-- Definitional characterization of `PaperLib.InformationTheory.IsCompleteComplementaryCode2D`. -/
theorem isCompleteComplementaryCode2D_def (K S l₁ l₂ : ℕ)
    (A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ) :
    IsCompleteComplementaryCode2D K S l₁ l₂ A ↔
      K = S ∧ ∀ (k k' : Fin K) (τ₁ τ₂ : ℤ),
        codeCrossCorr2D (A k) (A k') τ₁ τ₂ =
          if k = k' ∧ τ₁ = 0 ∧ τ₂ = 0 then (S : ℂ) * (l₁ : ℂ) * (l₂ : ℂ) else 0 := Iff.rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.IsCompleteComplementaryCode2D`. -/
theorem isCompleteComplementaryCode2D_iff {K S l₁ l₂ : ℕ}
    {A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ} :
    IsCompleteComplementaryCode2D K S l₁ l₂ A ↔
      K = S ∧ ∀ (k k' : Fin K) (τ₁ τ₂ : ℤ),
        codeCrossCorr2D (A k) (A k') τ₁ τ₂ =
          if k = k' ∧ τ₁ = 0 ∧ τ₂ = 0 then (S : ℂ) * (l₁ : ℂ) * (l₂ : ℂ) else 0 := Iff.rfl

/-- Congruence transfer of `PaperLib.InformationTheory.IsCompleteComplementaryCode2D` across equal
dimensions and entrywise-equal array code sets. -/
theorem isCompleteComplementaryCode2D_congr {K K' S S' l₁ l₁' l₂ l₂' : ℕ}
    (hK : K = K') (hS : S = S') (hl₁ : l₁ = l₁') (hl₂ : l₂ = l₂')
    {A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ}
    {A' : Fin K' → Fin S' → Matrix (Fin l₁') (Fin l₂') ℂ}
    (hA : ∀ (k : Fin K) (θ : Fin S) (g : Fin l₁) (i : Fin l₂),
      A k θ g i = A' ⟨k.val, hK ▸ k.isLt⟩ ⟨θ.val, hS ▸ θ.isLt⟩
        ⟨g.val, hl₁ ▸ g.isLt⟩ ⟨i.val, hl₂ ▸ i.isLt⟩) :
    IsCompleteComplementaryCode2D K S l₁ l₂ A ↔ IsCompleteComplementaryCode2D K' S' l₁' l₂' A' := by
  subst hK hS hl₁ hl₂
  have hmat : A = A' := by
    ext k θ g i
    exact hA k θ g i
  rw [hmat]

/-- A collection $\mathbf{A} = \{\mathbf{A}^0, \dots, \mathbf{A}^{\hat{s} - 1}\}$ of $\hat{s}$
sets of $S$ arrays of size $l_1 \times l_2$ is a $2\text{D}\text{-}(\hat{s}, z_1 \times z_2)\text{-}
\mathrm{ZCACS}_S^{l_1 \times l_2}$ if $\mathcal{C}(\mathbf{A}^k, \mathbf{A}^{k'})(0, 0) =
S l_1 l_2 \cdot \delta_{k, k'}$ and $\mathcal{C}(\mathbf{A}^k, \mathbf{A}^{k'})(\tau_1, \tau_2) =
0$ for all $(k, k')$ and all $(\tau_1, \tau_2) \neq (0, 0)$ with $|\tau_1| < z_1$ and
$|\tau_2| < z_2$. -/
def IsZCACS2D (K S z₁ z₂ l₁ l₂ : ℕ)
    (A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ) : Prop :=
  (∀ k k' : Fin K, codeCrossCorr2D (A k) (A k') 0 0 =
    if k = k' then (S : ℂ) * (l₁ : ℂ) * (l₂ : ℂ) else 0) ∧
    (∀ (k k' : Fin K) (τ₁ τ₂ : ℤ),
      |τ₁| < (z₁ : ℤ) → |τ₂| < (z₂ : ℤ) → ¬ (τ₁ = 0 ∧ τ₂ = 0) →
        codeCrossCorr2D (A k) (A k') τ₁ τ₂ = 0)

/-- Definitional characterization of `PaperLib.InformationTheory.IsZCACS2D`. -/
theorem isZCACS2D_def (K S z₁ z₂ l₁ l₂ : ℕ)
    (A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ) :
    IsZCACS2D K S z₁ z₂ l₁ l₂ A ↔
      (∀ k k' : Fin K, codeCrossCorr2D (A k) (A k') 0 0 =
        if k = k' then (S : ℂ) * (l₁ : ℂ) * (l₂ : ℂ) else 0) ∧
        (∀ (k k' : Fin K) (τ₁ τ₂ : ℤ),
          |τ₁| < (z₁ : ℤ) → |τ₂| < (z₂ : ℤ) → ¬ (τ₁ = 0 ∧ τ₂ = 0) →
            codeCrossCorr2D (A k) (A k') τ₁ τ₂ = 0) := Iff.rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.IsZCACS2D`. -/
theorem isZCACS2D_iff {K S z₁ z₂ l₁ l₂ : ℕ}
    {A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ} :
    IsZCACS2D K S z₁ z₂ l₁ l₂ A ↔
      (∀ k k' : Fin K, codeCrossCorr2D (A k) (A k') 0 0 =
        if k = k' then (S : ℂ) * (l₁ : ℂ) * (l₂ : ℂ) else 0) ∧
        (∀ (k k' : Fin K) (τ₁ τ₂ : ℤ),
          |τ₁| < (z₁ : ℤ) → |τ₂| < (z₂ : ℤ) → ¬ (τ₁ = 0 ∧ τ₂ = 0) →
            codeCrossCorr2D (A k) (A k') τ₁ τ₂ = 0) := Iff.rfl

/-- Reduction of `PaperLib.InformationTheory.IsZCACS2D` verification to $0 \le \tau_1 < z_1$ and
$|\tau_2| < z_2$ via conjugate reflection symmetry. -/
theorem isZCACS2D_of_nonneg_row {K S z₁ z₂ l₁ l₂ : ℕ}
    {A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ}
    (hzero : ∀ k k' : Fin K, codeCrossCorr2D (A k) (A k') 0 0 =
      if k = k' then (S : ℂ) * (l₁ : ℂ) * (l₂ : ℂ) else 0)
    (hnonneg : ∀ (k k' : Fin K) (τ₁ τ₂ : ℤ),
      0 ≤ τ₁ → τ₁ < (z₁ : ℤ) → |τ₂| < (z₂ : ℤ) → ¬ (τ₁ = 0 ∧ τ₂ = 0) →
        codeCrossCorr2D (A k) (A k') τ₁ τ₂ = 0) :
    IsZCACS2D K S z₁ z₂ l₁ l₂ A := by
  refine ⟨hzero, fun k k' τ₁ τ₂ hτ₁ hτ₂ hne ↦ ?_⟩
  by_cases hsign : 0 ≤ τ₁
  · exact hnonneg k k' τ₁ τ₂ hsign (by rwa [abs_of_nonneg hsign] at hτ₁) hτ₂ hne
  · have hneg : 0 ≤ -τ₁ := by omega
    have hlt1 : -τ₁ < (z₁ : ℤ) := by rwa [abs_of_neg (not_le.mp hsign)] at hτ₁
    have hlt2 : |-τ₂| < (z₂ : ℤ) := by simpa [abs_neg] using hτ₂
    have hne' : ¬ (-τ₁ = 0 ∧ -τ₂ = 0) := by
      rintro ⟨h1, h2⟩
      exact hne ⟨by omega, by omega⟩
    have h := hnonneg k' k (-τ₁) (-τ₂) hneg hlt1 hlt2 hne'
    have hsym : codeCrossCorr2D (A k) (A k') τ₁ τ₂ =
        star (codeCrossCorr2D (A k') (A k) (-τ₁) (-τ₂)) := by
      have h' := codeCrossCorr2D_neg (A k) (A k') (-τ₁) (-τ₂)
      rwa [neg_neg, neg_neg] at h'
    rw [hsym, h, star_zero]

/-- Congruence transfer of `PaperLib.InformationTheory.IsZCACS2D` across equal dimensions and
entrywise-equal array code sets. -/
theorem isZCACS2D_congr {K K' S S' z₁ z₁' z₂ z₂' l₁ l₁' l₂ l₂' : ℕ}
    (hK : K = K') (hS : S = S') (hz₁ : z₁ = z₁') (hz₂ : z₂ = z₂') (hl₁ : l₁ = l₁') (hl₂ : l₂ = l₂')
    {A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ}
    {A' : Fin K' → Fin S' → Matrix (Fin l₁') (Fin l₂') ℂ}
    (hA : ∀ (k : Fin K) (θ : Fin S) (g : Fin l₁) (i : Fin l₂),
      A k θ g i = A' ⟨k.val, hK ▸ k.isLt⟩ ⟨θ.val, hS ▸ θ.isLt⟩
        ⟨g.val, hl₁ ▸ g.isLt⟩ ⟨i.val, hl₂ ▸ i.isLt⟩) :
    IsZCACS2D K S z₁ z₂ l₁ l₂ A ↔ IsZCACS2D K' S' z₁' z₂' l₁' l₂' A' := by
  subst hK hS hz₁ hz₂ hl₁ hl₂
  have hmat : A = A' := by
    ext k θ g i
    exact hA k θ g i
  rw [hmat]

/-- Tight optimality of a 2D-ZCACS: $\hat{s} = S \lfloor (l_1 + z_1 - 1) / z_1 \rfloor
\lfloor (l_2 + z_2 - 1) / z_2 \rfloor$. -/
def IsOptimalZCACS2D (K S z₁ z₂ l₁ l₂ : ℕ)
    (A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ) : Prop :=
  IsZCACS2D K S z₁ z₂ l₁ l₂ A ∧
    K = S * ((l₁ + z₁ - 1) / z₁) * ((l₂ + z₂ - 1) / z₂)

/-- Definitional characterization of `PaperLib.InformationTheory.IsOptimalZCACS2D`. -/
theorem isOptimalZCACS2D_def (K S z₁ z₂ l₁ l₂ : ℕ)
    (A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ) :
    IsOptimalZCACS2D K S z₁ z₂ l₁ l₂ A ↔
      IsZCACS2D K S z₁ z₂ l₁ l₂ A ∧
        K = S * ((l₁ + z₁ - 1) / z₁) * ((l₂ + z₂ - 1) / z₂) := Iff.rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.IsOptimalZCACS2D`. -/
@[simp]
theorem isOptimalZCACS2D_iff {K S z₁ z₂ l₁ l₂ : ℕ}
    {A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ} :
    IsOptimalZCACS2D K S z₁ z₂ l₁ l₂ A ↔
      IsZCACS2D K S z₁ z₂ l₁ l₂ A ∧
        K = S * ((l₁ + z₁ - 1) / z₁) * ((l₂ + z₂ - 1) / z₂) := Iff.rfl

/-- Flatten a family of $S$ single-row $1 \times l_2$ arrays into an $S \times l_2$ matrix. -/
def rowArraysToMatrix {S l₂ : ℕ} (A : Fin S → Matrix (Fin 1) (Fin l₂) ℂ) :
    Matrix (Fin S) (Fin l₂) ℂ :=
  _root_.Matrix.of fun θ i ↦ A θ 0 i

/-- Definitional formula for `PaperLib.InformationTheory.rowArraysToMatrix`. -/
theorem rowArraysToMatrix_def {S l₂ : ℕ} (A : Fin S → Matrix (Fin 1) (Fin l₂) ℂ) :
    rowArraysToMatrix A = _root_.Matrix.of fun θ i ↦ A θ 0 i := by rfl

/-- Entrywise evaluation of `PaperLib.InformationTheory.rowArraysToMatrix`. -/
@[simp]
theorem rowArraysToMatrix_apply {S l₂ : ℕ} (A : Fin S → Matrix (Fin 1) (Fin l₂) ℂ)
    (θ : Fin S) (i : Fin l₂) :
    rowArraysToMatrix A θ i = A θ 0 i := by rfl

private lemma codeCrossCorr_rowArraysToMatrix_eq_codeCrossCorr2D {S l₂ : ℕ}
    (A B : Fin S → Matrix (Fin 1) (Fin l₂) ℂ) (τ : ℤ) :
    codeCrossCorr (rowArraysToMatrix A) (rowArraysToMatrix B) τ =
      codeCrossCorr2D A B 0 (-τ) := by
  rw [codeCrossCorr_apply, codeCrossCorr2D_apply]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [aperiodicCrossCorr_eq_sum_diffPairs, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Matrix.aperiodicCrossCorr2D_apply', Fin.sum_univ_one, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  have heq : ((j₁ : ℤ) - (j₂ : ℤ) = τ) ↔
      (((0 : Fin 1) : ℤ) = ((0 : Fin 1) : ℤ) + 0 ∧ (j₂ : ℤ) = (j₁ : ℤ) + -τ) := by
    simp only [Fin.val_zero, Int.ofNat_zero, add_zero, true_and]
    omega
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (heq.mp h₁) h₂
  · exact absurd (heq.mpr h₂) h₁
  · rfl

/-- Exact equivalence between one-row
$2\text{D}\text{-}(K, 1 \times z_2)\text{-ZCACS}_S^{1 \times l_2}$
and type-I $(K, S, z_2, l_2)$-ZCCS. -/
theorem isTypeIZCCS_iff_isZCACS2D_one (K S z₂ l₂ : ℕ)
    (A : Fin K → Fin S → Matrix (Fin 1) (Fin l₂) ℂ) :
    IsTypeIZCCS K S z₂ l₂ (fun k ↦ rowArraysToMatrix (A k)) ↔
      IsZCACS2D K S 1 z₂ 1 l₂ A := by
  rw [isTypeIZCCS_def, isZCACS2D_def]
  constructor
  · rintro ⟨hzero, hzcz⟩
    refine ⟨fun k k' ↦ ?_, fun k k' τ₁ τ₂ hτ₁ hτ₂ hne ↦ ?_⟩
    · have hz := hzero k k'
      rw [codeCrossCorr_rowArraysToMatrix_eq_codeCrossCorr2D, neg_zero] at hz
      simpa [mul_comm, mul_left_comm, mul_assoc] using hz
    · rw [abs_lt] at hτ₁
      have hτ10 : τ₁ = 0 := by omega
      subst hτ10
      have hτ2ne : τ₂ ≠ 0 := fun h ↦ hne ⟨rfl, h⟩
      have h1 : 1 ≤ |-τ₂| := Int.one_le_abs (neg_ne_zero.mpr hτ2ne)
      have h2 : |-τ₂| < (z₂ : ℤ) := by simpa [abs_neg] using hτ₂
      have hz := hzcz k k' (-τ₂) h1 h2
      rwa [codeCrossCorr_rowArraysToMatrix_eq_codeCrossCorr2D, neg_neg] at hz
  · rintro ⟨hzero, hzcz⟩
    refine ⟨fun k k' ↦ ?_, fun k k' τ h1 h2 ↦ ?_⟩
    · have hz := hzero k k'
      rw [codeCrossCorr_rowArraysToMatrix_eq_codeCrossCorr2D, neg_zero]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hz
    · have hne : ¬ ((0 : ℤ) = 0 ∧ -τ = 0) := by
        rintro ⟨_, h⟩
        have hτ0 : τ = 0 := by omega
        subst hτ0
        simp at h1
      have hz := hzcz k k' 0 (-τ) (by norm_num) (by simpa [abs_neg] using h2) hne
      rwa [codeCrossCorr_rowArraysToMatrix_eq_codeCrossCorr2D]

/-- Exact equivalence between optimal one-row 2D-ZCACS and optimal type-I 1D-ZCCS. -/
theorem isOptimalTypeIZCCS_iff_isOptimalZCACS2D_one (K S z₂ l₂ : ℕ)
    (A : Fin K → Fin S → Matrix (Fin 1) (Fin l₂) ℂ) :
    IsOptimalTypeIZCCS K S z₂ l₂ (fun k ↦ rowArraysToMatrix (A k)) ↔
      IsOptimalZCACS2D K S 1 z₂ 1 l₂ A := by
  rw [isOptimalTypeIZCCS_def, isOptimalZCACS2D_def, isTypeIZCCS_iff_isZCACS2D_one]
  simp only [Nat.add_sub_cancel, Nat.div_one, mul_one]

end CodeSet2D

/-! ### 3. Two-Dimensional ZCACS Set-Size Bound -/

section ZCACS2DBound

private def shiftedZCACS2DEntry {K S z₁ z₂ l₁ l₂ : ℕ}
    (A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ)
    (kjj : Fin K × Fin z₁ × Fin z₂)
    (θgi : Fin S × Fin (l₁ + z₁ - 1) × Fin (l₂ + z₂ - 1)) : ℂ :=
  if h : kjj.2.1.val ≤ θgi.2.1.val ∧ θgi.2.1.val - kjj.2.1.val < l₁ ∧
      kjj.2.2.val ≤ θgi.2.2.val ∧ θgi.2.2.val - kjj.2.2.val < l₂ then
    A kjj.1 θgi.1 ⟨θgi.2.1.val - kjj.2.1.val, h.2.1⟩ ⟨θgi.2.2.val - kjj.2.2.val, h.2.2.2⟩
  else 0

private lemma shiftedZCACS2DEntry_mat_inner {z₁ z₂ l₁ l₂ : ℕ}
    (hl₁ : 1 ≤ l₁) (hz₁ : 1 ≤ z₁) (hl₂ : 1 ≤ l₂) (hz₂ : 1 ≤ z₂)
    (M₁ M₂ : Matrix (Fin l₁) (Fin l₂) ℂ)
    (j₁ j'₁ : Fin z₁) (j₂ j'₂ : Fin z₂) :
    (∑ g : Fin (l₁ + z₁ - 1), ∑ i : Fin (l₂ + z₂ - 1),
      (if h : j₁.val ≤ g.val ∧ g.val - j₁.val < l₁ ∧ j₂.val ≤ i.val ∧ i.val - j₂.val < l₂ then
        M₁ ⟨g.val - j₁.val, h.2.1⟩ ⟨i.val - j₂.val, h.2.2.2⟩ else 0) *
      star (if h : j'₁.val ≤ g.val ∧ g.val - j'₁.val < l₁ ∧
          j'₂.val ≤ i.val ∧ i.val - j'₂.val < l₂ then
        M₂ ⟨g.val - j'₁.val, h.2.1⟩ ⟨i.val - j'₂.val, h.2.2.2⟩ else 0)) =
      Matrix.aperiodicCrossCorr2D' M₁ M₂
        ((j₁.val : ℤ) - (j'₁.val : ℤ)) ((j₂.val : ℤ) - (j'₂.val : ℤ)) := by
  let L₁ : ℕ := l₁ + z₁ - 1
  let L₂ : ℕ := l₂ + z₂ - 1
  let P₁ := Fin L₁ × Fin L₂
  let P₂ := Fin l₁ × Fin l₁ × Fin l₂ × Fin l₂
  have hLHS :
      (∑ g : Fin L₁, ∑ i : Fin L₂,
        (if h : j₁.val ≤ g.val ∧ g.val - j₁.val < l₁ ∧ j₂.val ≤ i.val ∧ i.val - j₂.val < l₂ then
          M₁ ⟨g.val - j₁.val, h.2.1⟩ ⟨i.val - j₂.val, h.2.2.2⟩ else 0) *
        star (if h : j'₁.val ≤ g.val ∧ g.val - j'₁.val < l₁ ∧
            j'₂.val ≤ i.val ∧ i.val - j'₂.val < l₂ then
          M₂ ⟨g.val - j'₁.val, h.2.1⟩ ⟨i.val - j'₂.val, h.2.2.2⟩ else 0)) =
      ∑ p ∈ Finset.univ.filter (fun p : P₁ ↦
          (j₁.val ≤ p.1.val ∧ p.1.val - j₁.val < l₁ ∧ j₂.val ≤ p.2.val ∧ p.2.val - j₂.val < l₂) ∧
          (j'₁.val ≤ p.1.val ∧ p.1.val - j'₁.val < l₁ ∧
            j'₂.val ≤ p.2.val ∧ p.2.val - j'₂.val < l₂)),
        M₁ ⟨(p.1.val - j₁.val) % l₁, Nat.mod_lt _ hl₁⟩
          ⟨(p.2.val - j₂.val) % l₂, Nat.mod_lt _ hl₂⟩ *
          star (M₂ ⟨(p.1.val - j'₁.val) % l₁, Nat.mod_lt _ hl₁⟩
            ⟨(p.2.val - j'₂.val) % l₂, Nat.mod_lt _ hl₂⟩) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h₁ h₂ h₃ <;> simp_all [Nat.mod_eq_of_lt]
  have hRHS :
      Matrix.aperiodicCrossCorr2D' M₁ M₂
        ((j₁.val : ℤ) - (j'₁.val : ℤ)) ((j₂.val : ℤ) - (j'₂.val : ℤ)) =
      ∑ p ∈ Finset.univ.filter (fun p : P₂ ↦
          (p.2.1 : ℤ) = (p.1 : ℤ) + ((j₁.val : ℤ) - (j'₁.val : ℤ)) ∧
          (p.2.2.2 : ℤ) = (p.2.2.1 : ℤ) + ((j₂.val : ℤ) - (j'₂.val : ℤ))),
        M₁ p.1 p.2.2.1 * star (M₂ p.2.1 p.2.2.2) := by
    rw [Matrix.aperiodicCrossCorr2D_apply', Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g₂ _ ↦ (Fintype.sum_prod_type (fun p : Fin l₂ × Fin l₂ ↦
      if (g₂ : ℤ) = (g₁ : ℤ) + ((j₁.val : ℤ) - (j'₁.val : ℤ)) ∧
          (p.2 : ℤ) = (p.1 : ℤ) + ((j₂.val : ℤ) - (j'₂.val : ℤ)) then
        M₁ g₁ p.1 * star (M₂ g₂ p.2) else 0)).symm
  rw [hLHS, hRHS]
  refine Finset.sum_bij'
    (fun (p : P₁) hp ↦
      have hp' := (Finset.mem_filter.mp hp).2
      ((⟨p.1.val - j₁.val, hp'.1.2.1⟩ : Fin l₁),
        (⟨p.1.val - j'₁.val, hp'.2.2.1⟩ : Fin l₁),
        (⟨p.2.val - j₂.val, hp'.1.2.2.2⟩ : Fin l₂),
        (⟨p.2.val - j'₂.val, hp'.2.2.2.2⟩ : Fin l₂)))
    (fun (p : P₂) _ ↦
      ((⟨p.1.val + j₁.val, by have ha := p.1.isLt; have hb := j₁.isLt; dsimp only [L₁]; omega⟩ :
          Fin L₁),
        (⟨p.2.2.1.val + j₂.val, by
          have ha := p.2.2.1.isLt; have hb := j₂.isLt; dsimp only [L₂]; omega⟩ : Fin L₂)))
    (fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp only; constructor <;> omega⟩)
    (fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      have h1 := p.1.isLt; have h2 := p.2.1.isLt; have h3 := p.2.2.1.isLt; have h4 := p.2.2.2.isLt
      rw [Finset.mem_filter]
      dsimp only
      refine ⟨Finset.mem_univ _, ⟨⟨by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega⟩⟩⟩)
    (fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
    (fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      refine Prod.ext (Fin.ext (by dsimp only; omega))
        (Prod.ext (Fin.ext (by dsimp only; omega))
          (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))))
    (fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      simp only [Nat.mod_eq_of_lt hp'.1.2.1, Nat.mod_eq_of_lt hp'.1.2.2.2,
        Nat.mod_eq_of_lt hp'.2.2.1, Nat.mod_eq_of_lt hp'.2.2.2.2])

private lemma shiftedZCACS2DEntry_ortho {K S z₁ z₂ l₁ l₂ : ℕ}
    (hl₁ : 1 ≤ l₁) (hz₁ : 1 ≤ z₁) (hl₂ : 1 ≤ l₂) (hz₂ : 1 ≤ z₂)
    {A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ}
    (hA : IsZCACS2D K S z₁ z₂ l₁ l₂ A) :
    ∀ a₁ a₂ : Fin K × Fin z₁ × Fin z₂,
      (∑ b : Fin S × Fin (l₁ + z₁ - 1) × Fin (l₂ + z₂ - 1),
        shiftedZCACS2DEntry A a₁ b * star (shiftedZCACS2DEntry A a₂ b)) =
        if a₁ = a₂ then (((S * l₁ * l₂ : ℕ) : ℝ) : ℂ) else 0 := by
  rintro ⟨k₁, j₁, j₂⟩ ⟨k₂, j'₁, j'₂⟩
  have hprod :
      (∑ b : Fin S × Fin (l₁ + z₁ - 1) × Fin (l₂ + z₂ - 1),
        shiftedZCACS2DEntry A (k₁, j₁, j₂) b * star (shiftedZCACS2DEntry A (k₂, j'₁, j'₂) b)) =
      ∑ θ : Fin S, ∑ g : Fin (l₁ + z₁ - 1), ∑ i : Fin (l₂ + z₂ - 1),
        shiftedZCACS2DEntry A (k₁, j₁, j₂) (θ, g, i) *
          star (shiftedZCACS2DEntry A (k₂, j'₁, j'₂) (θ, g, i)) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun θ _ ↦ Fintype.sum_prod_type _
  rw [hprod]
  have hrow : ∀ θ : Fin S,
      (∑ g : Fin (l₁ + z₁ - 1), ∑ i : Fin (l₂ + z₂ - 1),
        shiftedZCACS2DEntry A (k₁, j₁, j₂) (θ, g, i) *
          star (shiftedZCACS2DEntry A (k₂, j'₁, j'₂) (θ, g, i))) =
      Matrix.aperiodicCrossCorr2D' (A k₁ θ) (A k₂ θ)
        ((j₁.val : ℤ) - (j'₁.val : ℤ)) ((j₂.val : ℤ) - (j'₂.val : ℤ)) :=
    fun θ ↦ shiftedZCACS2DEntry_mat_inner hl₁ hz₁ hl₂ hz₂ (A k₁ θ) (A k₂ θ) j₁ j'₁ j₂ j'₂
  rw [Finset.sum_congr rfl (fun θ _ ↦ hrow θ), ← codeCrossCorr2D_apply]
  by_cases heq : (k₁, j₁, j₂) = (k₂, j'₁, j'₂)
  · rcases Prod.mk.inj heq with ⟨rfl, hj⟩
    rcases Prod.mk.inj hj with ⟨rfl, rfl⟩
    rw [ite_eq_left rfl, sub_self, sub_self, hA.1 k₁ k₁, ite_eq_left rfl]
    push_cast
    ring
  · rw [ite_eq_right heq]
    by_cases hjj : j₁ = j'₁ ∧ j₂ = j'₂
    · rcases hjj with ⟨rfl, rfl⟩
      have hk : k₁ ≠ k₂ := fun h ↦ heq (by subst h; rfl)
      rw [sub_self, sub_self, hA.1 k₁ k₂, ite_eq_right hk]
    · have hj1 := j₁.isLt; have hj1' := j'₁.isLt
      have hj2 := j₂.isLt; have hj2' := j'₂.isLt
      have habs1 : |(j₁.val : ℤ) - (j'₁.val : ℤ)| < (z₁ : ℤ) := by
        rcases abs_choice ((j₁.val : ℤ) - (j'₁.val : ℤ)) with h | h <;> rw [h] <;> omega
      have habs2 : |(j₂.val : ℤ) - (j'₂.val : ℤ)| < (z₂ : ℤ) := by
        rcases abs_choice ((j₂.val : ℤ) - (j'₂.val : ℤ)) with h | h <;> rw [h] <;> omega
      have hneZ : ¬ ((j₁.val : ℤ) - (j'₁.val : ℤ) = 0 ∧ (j₂.val : ℤ) - (j'₂.val : ℤ) = 0) := by
        rintro ⟨h1, h2⟩
        exact hjj ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      exact hA.2 k₁ k₂ _ _ habs1 habs2 hneZ

private lemma arrayEnergy_le_sum_shiftedBlock {K S z₁ z₂ l₁ l₂ : ℕ}
    (hz₁ : 1 ≤ z₁) (hz₂ : 1 ≤ z₂)
    (A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ)
    (tRow : Fin ((l₁ + z₁ - 1) / z₁) → Fin (l₁ + z₁ - 1))
    (tCol : Fin ((l₂ + z₂ - 1) / z₂) → Fin (l₂ + z₂ - 1))
    (htRow : ∀ q₁, (tRow q₁).val = (q₁.val + 1) * z₁ - 1)
    (htCol : ∀ q₂, (tCol q₂).val = (q₂.val + 1) * z₂ - 1)
    (k : Fin K) (θ : Fin S) :
    (∑ g : Fin l₁, ∑ i : Fin l₂, ‖A k θ g i‖ ^ 2) ≤
      ∑ q₁ : Fin ((l₁ + z₁ - 1) / z₁), ∑ q₂ : Fin ((l₂ + z₂ - 1) / z₂),
        ∑ j₁ : Fin z₁, ∑ j₂ : Fin z₂,
          ‖shiftedZCACS2DEntry A (k, j₁, j₂) (θ, tRow q₁, tCol q₂)‖ ^ 2 := by
  let Q₁ : ℕ := (l₁ + z₁ - 1) / z₁
  let Q₂ : ℕ := (l₂ + z₂ - 1) / z₂
  have hQ₁ : l₁ ≤ Q₁ * z₁ := by
    have hlt := Nat.lt_div_mul_add hz₁ (a := l₁ + z₁ - 1)
    change l₁ + z₁ - 1 < Q₁ * z₁ + z₁ at hlt
    omega
  have hQ₂ : l₂ ≤ Q₂ * z₂ := by
    have hlt := Nat.lt_div_mul_add hz₂ (a := l₂ + z₂ - 1)
    change l₂ + z₂ - 1 < Q₂ * z₂ + z₂ at hlt
    omega
  let emb : Fin l₁ × Fin l₂ → (Fin Q₁ × Fin Q₂) × (Fin z₁ × Fin z₂) := fun gi ↦
    ((⟨gi.1.val / z₁, (Nat.div_lt_iff_lt_mul hz₁).mpr (lt_of_lt_of_le gi.1.isLt hQ₁)⟩,
      ⟨gi.2.val / z₂, (Nat.div_lt_iff_lt_mul hz₂).mpr (lt_of_lt_of_le gi.2.isLt hQ₂)⟩),
     (⟨z₁ - 1 - gi.1.val % z₁, by have hm := Nat.mod_lt gi.1.val hz₁; omega⟩,
      ⟨z₂ - 1 - gi.2.val % z₂, by have hm := Nat.mod_lt gi.2.val hz₂; omega⟩))
  have hemb_inj : Function.Injective emb := by
    rintro ⟨g₁, i₁⟩ ⟨g₂, i₂⟩ heq
    have hq1 := congrArg (fun p ↦ p.1.1.val) heq
    have hq2 := congrArg (fun p ↦ p.1.2.val) heq
    have hj1 := congrArg (fun p ↦ p.2.1.val) heq
    have hj2 := congrArg (fun p ↦ p.2.2.val) heq
    dsimp only [emb] at hq1 hq2 hj1 hj2
    have hm11 := Nat.mod_lt g₁.val hz₁; have hm12 := Nat.mod_lt g₂.val hz₁
    have hm21 := Nat.mod_lt i₁.val hz₂; have hm22 := Nat.mod_lt i₂.val hz₂
    have hmg : g₁.val % z₁ = g₂.val % z₁ := by omega
    have hmi : i₁.val % z₂ = i₂.val % z₂ := by omega
    exact Prod.ext
      (Fin.ext (by rw [← Nat.div_add_mod g₁.val z₁, ← Nat.div_add_mod g₂.val z₁, hq1, hmg]))
      (Fin.ext (by rw [← Nat.div_add_mod i₁.val z₂, ← Nat.div_add_mod i₂.val z₂, hq2, hmi]))
  have hval : ∀ gi : Fin l₁ × Fin l₂,
      ‖A k θ gi.1 gi.2‖ ^ 2 =
        ‖shiftedZCACS2DEntry A (k, (emb gi).2.1, (emb gi).2.2)
          (θ, tRow (emb gi).1.1, tCol (emb gi).1.2)‖ ^ 2 := by
    rintro ⟨g, i⟩
    simp only [emb, shiftedZCACS2DEntry, htRow, htCol]
    have hm1 := Nat.mod_lt g.val hz₁
    have hm2 := Nat.mod_lt i.val hz₂
    have hdm1 : (g.val / z₁) * z₁ + g.val % z₁ = g.val := Nat.div_add_mod' g.val z₁
    have hdm2 : (i.val / z₂) * z₂ + i.val % z₂ = i.val := Nat.div_add_mod' i.val z₂
    have hmul1 : (g.val / z₁ + 1) * z₁ = (g.val / z₁) * z₁ + z₁ := by ring
    have hmul2 : (i.val / z₂ + 1) * z₂ = (i.val / z₂) * z₂ + z₂ := by ring
    have hg_sub : (g.val / z₁ + 1) * z₁ - 1 - (z₁ - 1 - g.val % z₁) = g.val := by omega
    have hi_sub : (i.val / z₂ + 1) * z₂ - 1 - (z₂ - 1 - i.val % z₂) = i.val := by omega
    have hcond : z₁ - 1 - g.val % z₁ ≤ (g.val / z₁ + 1) * z₁ - 1 ∧
        (g.val / z₁ + 1) * z₁ - 1 - (z₁ - 1 - g.val % z₁) < l₁ ∧
        z₂ - 1 - i.val % z₂ ≤ (i.val / z₂ + 1) * z₂ - 1 ∧
        (i.val / z₂ + 1) * z₂ - 1 - (z₂ - 1 - i.val % z₂) < l₂ :=
      ⟨by omega, by rw [hg_sub]; exact g.isLt, by omega, by rw [hi_sub]; exact i.isLt⟩
    rw [dite_eq_left hcond]
    have hg_eq : (⟨_, hcond.2.1⟩ : Fin l₁) = g := Fin.ext hg_sub
    have hi_eq : (⟨_, hcond.2.2.2⟩ : Fin l₂) = i := Fin.ext hi_sub
    rw [hg_eq, hi_eq]
  rw [← Fintype.sum_prod_type']
  have hfold :
      (∑ q₁ : Fin Q₁, ∑ q₂ : Fin Q₂, ∑ j₁ : Fin z₁, ∑ j₂ : Fin z₂,
        ‖shiftedZCACS2DEntry A (k, j₁, j₂) (θ, tRow q₁, tCol q₂)‖ ^ 2) =
      ∑ p : (Fin Q₁ × Fin Q₂) × (Fin z₁ × Fin z₂),
        ‖shiftedZCACS2DEntry A (k, p.2.1, p.2.2) (θ, tRow p.1.1, tCol p.1.2)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
  rw [hfold]
  have himg :
      (∑ p ∈ Finset.univ.image emb,
        ‖shiftedZCACS2DEntry A (k, p.2.1, p.2.2) (θ, tRow p.1.1, tCol p.1.2)‖ ^ 2) =
      ∑ gi : Fin l₁ × Fin l₂,
        ‖shiftedZCACS2DEntry A (k, (emb gi).2.1, (emb gi).2.2)
          (θ, tRow (emb gi).1.1, tCol (emb gi).1.2)‖ ^ 2 :=
    Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h
  calc ∑ gi : Fin l₁ × Fin l₂, ‖A k θ gi.1 gi.2‖ ^ 2
      = ∑ gi : Fin l₁ × Fin l₂,
          ‖shiftedZCACS2DEntry A (k, (emb gi).2.1, (emb gi).2.2)
            (θ, tRow (emb gi).1.1, tCol (emb gi).1.2)‖ ^ 2 :=
        Finset.sum_congr rfl fun gi _ ↦ hval gi
    _ = ∑ p ∈ Finset.univ.image emb,
          ‖shiftedZCACS2DEntry A (k, p.2.1, p.2.2) (θ, tRow p.1.1, tCol p.1.2)‖ ^ 2 :=
        himg.symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- Tight aperiodic 2D-ZCACS set-size bound: every $2\text{D}\text{-}(K, z_1 \times z_2)\text{-}
\mathrm{ZCACS}_S^{l_1 \times l_2}$ with $S, z_1, z_2, l_1, l_2 \ge 1$ satisfies
$$K \le S \left\lfloor \frac{l_1 + z_1 - 1}{z_1} \right\rfloor
\left\lfloor \frac{l_2 + z_2 - 1}{z_2} \right\rfloor.$$ -/
theorem card_le_of_isZCACS2D {K S z₁ z₂ l₁ l₂ : ℕ}
    (hS : 1 ≤ S) (hz₁ : 1 ≤ z₁) (hz₂ : 1 ≤ z₂) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    {A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ} (hA : IsZCACS2D K S z₁ z₂ l₁ l₂ A) :
    K ≤ S * ((l₁ + z₁ - 1) / z₁) * ((l₂ + z₂ - 1) / z₂) := by
  let L₁ : ℕ := l₁ + z₁ - 1
  let L₂ : ℕ := l₂ + z₂ - 1
  have hE : (0 : ℝ) < ((S * l₁ * l₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hS hl₁) hl₂
  have hbessel : ∀ b : Fin S × Fin L₁ × Fin L₂,
      (∑ kjj : Fin K × Fin z₁ × Fin z₂, ‖shiftedZCACS2DEntry A kjj b‖ ^ 2) ≤
        ((S * l₁ * l₂ : ℕ) : ℝ) :=
    sum_norm_sq_le_of_orthogonal_rows (shiftedZCACS2DEntry A) hE
      (shiftedZCACS2DEntry_ortho hl₁ hz₁ hl₂ hz₂ hA)
  let Q₁ : ℕ := (l₁ + z₁ - 1) / z₁
  let Q₂ : ℕ := (l₂ + z₂ - 1) / z₂
  have ht1_lt : ∀ q₁ : Fin Q₁, (q₁.val + 1) * z₁ - 1 < L₁ := by
    intro q₁
    have hmul : (q₁.val + 1) * z₁ ≤ Q₁ * z₁ := Nat.mul_le_mul_right z₁ q₁.isLt
    have hdiv : Q₁ * z₁ ≤ l₁ + z₁ - 1 := Nat.div_mul_le_self (l₁ + z₁ - 1) z₁
    have hpos : 1 ≤ (q₁.val + 1) * z₁ := Nat.mul_pos (Nat.succ_pos _) hz₁
    dsimp only [L₁]; omega
  have ht2_lt : ∀ q₂ : Fin Q₂, (q₂.val + 1) * z₂ - 1 < L₂ := by
    intro q₂
    have hmul : (q₂.val + 1) * z₂ ≤ Q₂ * z₂ := Nat.mul_le_mul_right z₂ q₂.isLt
    have hdiv : Q₂ * z₂ ≤ l₂ + z₂ - 1 := Nat.div_mul_le_self (l₂ + z₂ - 1) z₂
    have hpos : 1 ≤ (q₂.val + 1) * z₂ := Nat.mul_pos (Nat.succ_pos _) hz₂
    dsimp only [L₂]; omega
  let tRow : Fin Q₁ → Fin L₁ := fun q₁ ↦ ⟨(q₁.val + 1) * z₁ - 1, ht1_lt q₁⟩
  let tCol : Fin Q₂ → Fin L₂ := fun q₂ ↦ ⟨(q₂.val + 1) * z₂ - 1, ht2_lt q₂⟩
  have hLHS : ((K : ℝ)) * ((S * l₁ * l₂ : ℕ) : ℝ) ≤
      ∑ q₁ : Fin Q₁, ∑ q₂ : Fin Q₂, ∑ θ : Fin S,
        ∑ kjj : Fin K × Fin z₁ × Fin z₂,
          ‖shiftedZCACS2DEntry A kjj (θ, tRow q₁, tCol q₂)‖ ^ 2 := by
    have hKeq : ((K : ℝ)) * ((S * l₁ * l₂ : ℕ) : ℝ) =
        ∑ k : Fin K, ∑ θ : Fin S, ∑ g : Fin l₁, ∑ i : Fin l₂, ‖A k θ g i‖ ^ 2 := by
      have hk : ∀ k : Fin K,
          (∑ θ : Fin S, ∑ g : Fin l₁, ∑ i : Fin l₂, ‖A k θ g i‖ ^ 2) =
            ((S * l₁ * l₂ : ℕ) : ℝ) := by
        intro k
        have hc := congrArg Complex.re (hA.1 k k)
        rw [ite_eq_left rfl, ← codeAutoCorr2D_apply, codeAutoCorr2D_zero] at hc
        have hre1 : (∑ θ : Fin S, ∑ g : Fin l₁, ∑ i : Fin l₂, (((‖A k θ g i‖ : ℝ) : ℂ) ^ 2)).re =
            ∑ θ : Fin S, ∑ g : Fin l₁, ∑ i : Fin l₂, ‖A k θ g i‖ ^ 2 := by
          simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re]
        rw [hre1] at hc
        simpa [Nat.cast_mul, mul_assoc] using hc
      simp [hk]
    rw [hKeq]
    have hstep :
        (∑ k : Fin K, ∑ θ : Fin S, ∑ g : Fin l₁, ∑ i : Fin l₂, ‖A k θ g i‖ ^ 2) ≤
        ∑ k : Fin K, ∑ θ : Fin S, ∑ q₁ : Fin Q₁, ∑ q₂ : Fin Q₂,
          ∑ j₁ : Fin z₁, ∑ j₂ : Fin z₂,
            ‖shiftedZCACS2DEntry A (k, j₁, j₂) (θ, tRow q₁, tCol q₂)‖ ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun θ _ ↦
        arrayEnergy_le_sum_shiftedBlock hz₁ hz₂ A tRow tCol (fun _ ↦ rfl) (fun _ ↦ rfl) k θ
    refine hstep.trans_eq ?_
    have hprod1 :
        (∑ k : Fin K, ∑ θ : Fin S, ∑ q₁ : Fin Q₁, ∑ q₂ : Fin Q₂,
          ∑ j₁ : Fin z₁, ∑ j₂ : Fin z₂,
            ‖shiftedZCACS2DEntry A (k, j₁, j₂) (θ, tRow q₁, tCol q₂)‖ ^ 2) =
        ∑ q₁ : Fin Q₁, ∑ q₂ : Fin Q₂, ∑ θ : Fin S,
          ∑ k : Fin K, ∑ j₁ : Fin z₁, ∑ j₂ : Fin z₂,
            ‖shiftedZCACS2DEntry A (k, j₁, j₂) (θ, tRow q₁, tCol q₂)‖ ^ 2 := by
      calc (∑ k : Fin K, ∑ θ : Fin S, ∑ q₁ : Fin Q₁, ∑ q₂ : Fin Q₂,
              ∑ j₁ : Fin z₁, ∑ j₂ : Fin z₂,
                ‖shiftedZCACS2DEntry A (k, j₁, j₂) (θ, tRow q₁, tCol q₂)‖ ^ 2)
          = ∑ k : Fin K, ∑ q₁ : Fin Q₁, ∑ θ : Fin S, ∑ q₂ : Fin Q₂,
              ∑ j₁ : Fin z₁, ∑ j₂ : Fin z₂,
                ‖shiftedZCACS2DEntry A (k, j₁, j₂) (θ, tRow q₁, tCol q₂)‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ q₁ : Fin Q₁, ∑ k : Fin K, ∑ θ : Fin S, ∑ q₂ : Fin Q₂,
              ∑ j₁ : Fin z₁, ∑ j₂ : Fin z₂,
                ‖shiftedZCACS2DEntry A (k, j₁, j₂) (θ, tRow q₁, tCol q₂)‖ ^ 2 :=
            Finset.sum_comm
        _ = ∑ q₁ : Fin Q₁, ∑ q₂ : Fin Q₂, ∑ k : Fin K, ∑ θ : Fin S,
              ∑ j₁ : Fin z₁, ∑ j₂ : Fin z₂,
                ‖shiftedZCACS2DEntry A (k, j₁, j₂) (θ, tRow q₁, tCol q₂)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
            calc (∑ k : Fin K, ∑ θ : Fin S, ∑ q₂ : Fin Q₂,
                    ∑ j₁ : Fin z₁, ∑ j₂ : Fin z₂,
                      ‖shiftedZCACS2DEntry A (k, j₁, j₂) (θ, tRow q₁, tCol q₂)‖ ^ 2)
                = ∑ k : Fin K, ∑ q₂ : Fin Q₂, ∑ θ : Fin S,
                    ∑ j₁ : Fin z₁, ∑ j₂ : Fin z₂,
                      ‖shiftedZCACS2DEntry A (k, j₁, j₂) (θ, tRow q₁, tCol q₂)‖ ^ 2 :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = _ := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_comm
    rw [hprod1]
    refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦
      Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ (Fintype.sum_prod_type (fun j : Fin z₁ × Fin z₂ ↦
      ‖shiftedZCACS2DEntry A (k, j.1, j.2) (θ, tRow q₁, tCol q₂)‖ ^ 2)).symm
  have hRHS :
      (∑ q₁ : Fin Q₁, ∑ q₂ : Fin Q₂, ∑ θ : Fin S,
        ∑ kjj : Fin K × Fin z₁ × Fin z₂,
          ‖shiftedZCACS2DEntry A kjj (θ, tRow q₁, tCol q₂)‖ ^ 2) ≤
        ((S * Q₁ * Q₂ : ℕ) : ℝ) * ((S * l₁ * l₂ : ℕ) : ℝ) := by
    calc (∑ q₁ : Fin Q₁, ∑ q₂ : Fin Q₂, ∑ θ : Fin S,
            ∑ kjj : Fin K × Fin z₁ × Fin z₂,
              ‖shiftedZCACS2DEntry A kjj (θ, tRow q₁, tCol q₂)‖ ^ 2)
        ≤ ∑ _q₁ : Fin Q₁, ∑ _q₂ : Fin Q₂, ∑ _θ : Fin S, ((S * l₁ * l₂ : ℕ) : ℝ) :=
          Finset.sum_le_sum fun q₁ _ ↦ Finset.sum_le_sum fun q₂ _ ↦
            Finset.sum_le_sum fun θ _ ↦ hbessel (θ, tRow q₁, tCol q₂)
      _ = ((S * Q₁ * Q₂ : ℕ) : ℝ) * ((S * l₁ * l₂ : ℕ) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul]
          ring
  have hleNat : K * (S * l₁ * l₂) ≤ (S * Q₁ * Q₂) * (S * l₁ * l₂) := by
    exact_mod_cast (hLHS.trans hRHS)
  exact Nat.le_of_mul_le_mul_right hleNat (Nat.mul_pos (Nat.mul_pos hS hl₁) hl₂)

/-- Das–Majhi 2D-ZCACS set-size bound: every $2\text{D}\text{-}(K, z_1 \times z_2)\text{-}
\mathrm{ZCACS}_S^{l_1 \times l_2}$ with $S, z_1, z_2, l_1, l_2 \ge 1$ satisfies
$K z_1 z_2 \le S (l_1 + z_1 - 1)(l_2 + z_2 - 1)$. -/
theorem card_mul_zcz_le_of_isZCACS2D {K S z₁ z₂ l₁ l₂ : ℕ}
    (hS : 1 ≤ S) (hz₁ : 1 ≤ z₁) (hz₂ : 1 ≤ z₂) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    {A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ} (hA : IsZCACS2D K S z₁ z₂ l₁ l₂ A) :
    K * z₁ * z₂ ≤ S * (l₁ + z₁ - 1) * (l₂ + z₂ - 1) := by
  have hK := card_le_of_isZCACS2D hS hz₁ hz₂ hl₁ hl₂ hA
  have hdiv1 : ((l₁ + z₁ - 1) / z₁) * z₁ ≤ l₁ + z₁ - 1 := Nat.div_mul_le_self _ _
  have hdiv2 : ((l₂ + z₂ - 1) / z₂) * z₂ ≤ l₂ + z₂ - 1 := Nat.div_mul_le_self _ _
  calc K * z₁ * z₂
      ≤ (S * ((l₁ + z₁ - 1) / z₁) * ((l₂ + z₂ - 1) / z₂)) * z₁ * z₂ :=
        Nat.mul_le_mul_right z₂ (Nat.mul_le_mul_right z₁ hK)
    _ = S * (((l₁ + z₁ - 1) / z₁) * z₁) * (((l₂ + z₂ - 1) / z₂) * z₂) := by ring
    _ ≤ S * (l₁ + z₁ - 1) * (l₂ + z₂ - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left S hdiv1) hdiv2

/-- Divisible 2D-ZCACS set-size bound: when $z_1 \mid l_1$ and $z_2 \mid l_2$ with
$S, z_1, z_2, l_1, l_2 \ge 1$, every 2D-ZCACS satisfies $K \le S (l_1 / z_1) (l_2 / z_2)$. -/
theorem card_le_of_isZCACS2D_of_dvd {K S z₁ z₂ l₁ l₂ : ℕ}
    (hS : 1 ≤ S) (hz₁ : 1 ≤ z₁) (hz₂ : 1 ≤ z₂) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (hd₁ : z₁ ∣ l₁) (hd₂ : z₂ ∣ l₂)
    {A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ} (hA : IsZCACS2D K S z₁ z₂ l₁ l₂ A) :
    K ≤ S * (l₁ / z₁) * (l₂ / z₂) := by
  have hK := card_le_of_isZCACS2D hS hz₁ hz₂ hl₁ hl₂ hA
  rcases hd₁ with ⟨q₁, rfl⟩
  rcases hd₂ with ⟨q₂, rfl⟩
  have hq1 : 1 ≤ q₁ := Nat.pos_of_ne_zero fun h ↦ by simp_all
  have hq2 : 1 ≤ q₂ := Nat.pos_of_ne_zero fun h ↦ by simp_all
  have h1 : (z₁ * q₁ + z₁ - 1) / z₁ = q₁ := by
    have heq : z₁ * q₁ + z₁ - 1 = z₁ * q₁ + (z₁ - 1) := by omega
    rw [heq, Nat.mul_add_div hz₁, Nat.div_eq_of_lt (by omega), add_zero]
  have h2 : (z₂ * q₂ + z₂ - 1) / z₂ = q₂ := by
    have heq : z₂ * q₂ + z₂ - 1 = z₂ * q₂ + (z₂ - 1) := by omega
    rw [heq, Nat.mul_add_div hz₂, Nat.div_eq_of_lt (by omega), add_zero]
  rwa [h1, h2, ← Nat.mul_div_right q₁ hz₁, ← Nat.mul_div_right q₂ hz₂] at hK

/-- When $z_1 \mid l_1$ and $z_2 \mid l_2$ with $z_1, z_2, l_1, l_2 \ge 1$, achieving
$K = S (l_1 / z_1) (l_2 / z_2)$ establishes `PaperLib.InformationTheory.IsOptimalZCACS2D`. -/
theorem isOptimalZCACS2D_of_dvd {K S z₁ z₂ l₁ l₂ : ℕ}
    (hz₁ : 1 ≤ z₁) (hz₂ : 1 ≤ z₂) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (hd₁ : z₁ ∣ l₁) (hd₂ : z₂ ∣ l₂)
    {A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ} (hA : IsZCACS2D K S z₁ z₂ l₁ l₂ A)
    (hcard : K = S * (l₁ / z₁) * (l₂ / z₂)) :
    IsOptimalZCACS2D K S z₁ z₂ l₁ l₂ A := by
  refine ⟨hA, ?_⟩
  rcases hd₁ with ⟨q₁, rfl⟩
  rcases hd₂ with ⟨q₂, rfl⟩
  have hq1 : 1 ≤ q₁ := Nat.pos_of_ne_zero fun h ↦ by simp_all
  have hq2 : 1 ≤ q₂ := Nat.pos_of_ne_zero fun h ↦ by simp_all
  have h1 : (z₁ * q₁ + z₁ - 1) / z₁ = q₁ := by
    have heq : z₁ * q₁ + z₁ - 1 = z₁ * q₁ + (z₁ - 1) := by omega
    rw [heq, Nat.mul_add_div hz₁, Nat.div_eq_of_lt (by omega), add_zero]
  have h2 : (z₂ * q₂ + z₂ - 1) / z₂ = q₂ := by
    have heq : z₂ * q₂ + z₂ - 1 = z₂ * q₂ + (z₂ - 1) := by omega
    rw [heq, Nat.mul_add_div hz₂, Nat.div_eq_of_lt (by omega), add_zero]
  rwa [h1, h2, ← Nat.mul_div_right q₁ hz₁, ← Nat.mul_div_right q₂ hz₂]

end ZCACS2DBound

end PaperLib.InformationTheory

