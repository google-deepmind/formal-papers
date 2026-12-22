module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality

import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Wigner $3j$ Symbols, Schwinger Generating Polynomials, and $\mathfrak{su}(2)$ Symmetries

Defines the triangle selection predicate `SphericalHarmonic.IsTriangleTriple` and Racah's
closed-form Wigner $3j$ symbol `SphericalHarmonic.wigner3j`, establishes the stretched closed form,
highest-weight corner formula, and accidental-zero witness $(3, 3, 2; 2, -2, 0)$, proves all
$S_3$ column-permutation and magnetic sign-reversal symmetries via Schwinger's six-variable
generating polynomial, and derives the $\mathfrak{su}(2)$ raising/lowering three-term recurrences
and highest-weight corner uniqueness theorem.

## Main declarations

* `SphericalHarmonic.IsTriangleTriple`, `SphericalHarmonic.isTriangleTriple_iff`,
  `SphericalHarmonic.instDecidableIsTriangleTriple`,
  `SphericalHarmonic.isTriangleTriple_iff_le_add`.
* `SphericalHarmonic.wigner3j`, `SphericalHarmonic.wigner3j_def`,
  `SphericalHarmonic.wigner3j_stretched`, `SphericalHarmonic.wigner3j_stretched_ne_zero`,
  `SphericalHarmonic.wigner3j_corner`,
  `SphericalHarmonic.wigner3j_three_three_two_two_neg_two_zero`.
* `SphericalHarmonic.wigner3j_rotate`, `SphericalHarmonic.wigner3j_rotate_right`,
  `SphericalHarmonic.wigner3j_swap12`, `SphericalHarmonic.wigner3j_swap23`,
  `SphericalHarmonic.wigner3j_swap13`, `SphericalHarmonic.wigner3j_neg`,
  `SphericalHarmonic.wigner3j_zero_of_odd`.

## References

* Henrik Garde, Markus Hirvensalo, *Linearised Calderón problem: Reconstruction of unbounded
  perturbations in 3D*, arXiv:2403.16588 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Real

namespace SphericalHarmonic

-- ## Section 1: Triangle selection predicate

/-- Triangle selection rule $|\ell_1 - \ell_2| \le \ell_3 \le \ell_1 + \ell_2$ for three angular
momenta $\ell_1, \ell_2, \ell_3 \in \mathbb{N}$. -/
def IsTriangleTriple (ℓ₁ ℓ₂ ℓ₃ : ℕ) : Prop :=
  |(ℓ₁ : ℤ) - (ℓ₂ : ℤ)| ≤ (ℓ₃ : ℤ) ∧ (ℓ₃ : ℤ) ≤ (ℓ₁ : ℤ) + (ℓ₂ : ℤ)

lemma isTriangleTriple_def (ℓ₁ ℓ₂ ℓ₃ : ℕ) :
    IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ↔
      |(ℓ₁ : ℤ) - (ℓ₂ : ℤ)| ≤ (ℓ₃ : ℤ) ∧ (ℓ₃ : ℤ) ≤ (ℓ₁ : ℤ) + (ℓ₂ : ℤ) := Iff.rfl

/-- Unfolding characterization of `SphericalHarmonic.IsTriangleTriple`. -/
@[grind =] theorem isTriangleTriple_iff {ℓ₁ ℓ₂ ℓ₃ : ℕ} :
    IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ↔
      |(ℓ₁ : ℤ) - (ℓ₂ : ℤ)| ≤ (ℓ₃ : ℤ) ∧ (ℓ₃ : ℤ) ≤ (ℓ₁ : ℤ) + (ℓ₂ : ℤ) := Iff.rfl

/-- Decidability of `SphericalHarmonic.IsTriangleTriple`. -/
instance instDecidableIsTriangleTriple (ℓ₁ ℓ₂ ℓ₃ : ℕ) : Decidable (IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) :=
  inferInstanceAs (Decidable (|(ℓ₁ : ℤ) - (ℓ₂ : ℤ)| ≤ (ℓ₃ : ℤ) ∧ (ℓ₃ : ℤ) ≤ (ℓ₁ : ℤ) + (ℓ₂ : ℤ)))

/-- Symmetric natural-number characterization of `SphericalHarmonic.IsTriangleTriple`. -/
theorem isTriangleTriple_iff_le_add {ℓ₁ ℓ₂ ℓ₃ : ℕ} :
    IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ↔ ℓ₁ ≤ ℓ₂ + ℓ₃ ∧ ℓ₂ ≤ ℓ₁ + ℓ₃ ∧ ℓ₃ ≤ ℓ₁ + ℓ₂ := by
  rw [isTriangleTriple_iff, abs_le]; omega

/-- Swapping the first two entries preserves `IsTriangleTriple`. -/
theorem IsTriangleTriple.swap12 {ℓ₁ ℓ₂ ℓ₃ : ℕ} (h : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) :
    IsTriangleTriple ℓ₂ ℓ₁ ℓ₃ := by
  rw [isTriangleTriple_iff_le_add] at h ⊢; omega

/-- Swapping the last two entries preserves `IsTriangleTriple`. -/
theorem IsTriangleTriple.swap23 {ℓ₁ ℓ₂ ℓ₃ : ℕ} (h : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) :
    IsTriangleTriple ℓ₁ ℓ₃ ℓ₂ := by
  rw [isTriangleTriple_iff_le_add] at h ⊢; omega

/-- Swapping the outer two entries preserves `IsTriangleTriple`. -/
theorem IsTriangleTriple.swap13 {ℓ₁ ℓ₂ ℓ₃ : ℕ} (h : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) :
    IsTriangleTriple ℓ₃ ℓ₂ ℓ₁ := by
  rw [isTriangleTriple_iff_le_add] at h ⊢; omega

/-- Cyclic left rotation preserves `IsTriangleTriple`. -/
theorem IsTriangleTriple.rotate_left {ℓ₁ ℓ₂ ℓ₃ : ℕ} (h : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) :
    IsTriangleTriple ℓ₂ ℓ₃ ℓ₁ := by
  rw [isTriangleTriple_iff_le_add] at h ⊢; omega

/-- Cyclic right rotation preserves `IsTriangleTriple`. -/
theorem IsTriangleTriple.rotate_right {ℓ₁ ℓ₂ ℓ₃ : ℕ} (h : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) :
    IsTriangleTriple ℓ₃ ℓ₁ ℓ₂ := by
  rw [isTriangleTriple_iff_le_add] at h ⊢; omega

/-- Equivalence of `IsTriangleTriple` under swapping the first two arguments. -/
theorem isTriangleTriple_comm12 (ℓ₁ ℓ₂ ℓ₃ : ℕ) :
    IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ↔ IsTriangleTriple ℓ₂ ℓ₁ ℓ₃ :=
  ⟨IsTriangleTriple.swap12, IsTriangleTriple.swap12⟩

/-- Equivalence of `IsTriangleTriple` under swapping the last two arguments. -/
theorem isTriangleTriple_comm23 (ℓ₁ ℓ₂ ℓ₃ : ℕ) :
    IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ↔ IsTriangleTriple ℓ₁ ℓ₃ ℓ₂ :=
  ⟨IsTriangleTriple.swap23, IsTriangleTriple.swap23⟩

/-- Equivalence of `IsTriangleTriple` under swapping the first and third arguments. -/
theorem isTriangleTriple_comm13 (ℓ₁ ℓ₂ ℓ₃ : ℕ) :
    IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ↔ IsTriangleTriple ℓ₃ ℓ₂ ℓ₁ :=
  ⟨IsTriangleTriple.swap13, IsTriangleTriple.swap13⟩

/-- Equivalence of `IsTriangleTriple` under cyclic rotation. -/
theorem isTriangleTriple_rotate (ℓ₁ ℓ₂ ℓ₃ : ℕ) :
    IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ↔ IsTriangleTriple ℓ₂ ℓ₃ ℓ₁ :=
  ⟨IsTriangleTriple.rotate_left, IsTriangleTriple.rotate_right⟩

theorem isTriangleTriple_add_right (ℓ₁ ℓ₂ : ℕ) :
    IsTriangleTriple ℓ₁ ℓ₂ (ℓ₁ + ℓ₂) := by
  rw [isTriangleTriple_iff_le_add]; omega

@[simp, grind =] theorem isTriangleTriple_zero_left (ℓ₂ ℓ₃ : ℕ) :
    IsTriangleTriple 0 ℓ₂ ℓ₃ ↔ ℓ₂ = ℓ₃ := by
  rw [isTriangleTriple_iff_le_add]; omega

-- ## Section 2: Racah's closed-form Wigner 3j symbol

/-- Wigner $3j$ symbol $\begin{pmatrix} \ell_1 & \ell_2 & \ell_3 \\ m_1 & m_2 & m_3 \end{pmatrix}$
defined for integer angular momenta $\ell_i \in \mathbb{N}$ and magnetic quantum numbers
$m_i \in \mathbb{Z}$ via Racah's single-sum formula (NIST DLMF 34.2.4), and equal to $0$ outside
the triangle and magnetic selection rules. -/
def wigner3j (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) : ℝ :=
  if IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ∧ |m₁| ≤ (ℓ₁ : ℤ) ∧ |m₂| ≤ (ℓ₂ : ℤ) ∧
      |m₃| ≤ (ℓ₃ : ℤ) ∧ m₁ + m₂ + m₃ = 0 then
    let tMin : ℕ :=
      (max 0 (max ((ℓ₂ : ℤ) - (ℓ₃ : ℤ) - m₁) ((ℓ₁ : ℤ) - (ℓ₃ : ℤ) + m₂))).toNat
    let tMax : ℕ :=
      min (ℓ₁ + ℓ₂ - ℓ₃) (min ((ℓ₁ : ℤ) - m₁).toNat ((ℓ₂ : ℤ) + m₂).toNat)
    (-1 : ℝ) ^ ((ℓ₁ : ℤ) - (ℓ₂ : ℤ) - m₃) *
      Real.sqrt ((((ℓ₁ + ℓ₂ - ℓ₃).factorial * (ℓ₁ + ℓ₃ - ℓ₂).factorial *
        (ℓ₂ + ℓ₃ - ℓ₁).factorial * ((ℓ₁ : ℤ) + m₁).toNat.factorial *
        ((ℓ₁ : ℤ) - m₁).toNat.factorial * ((ℓ₂ : ℤ) + m₂).toNat.factorial *
        ((ℓ₂ : ℤ) - m₂).toNat.factorial * ((ℓ₃ : ℤ) + m₃).toNat.factorial *
        ((ℓ₃ : ℤ) - m₃).toNat.factorial : ℕ) : ℝ) /
        ((ℓ₁ + ℓ₂ + ℓ₃ + 1).factorial : ℝ)) *
      ∑ t ∈ Finset.Icc tMin tMax,
        (-1 : ℝ) ^ t /
          ((t.factorial * ((ℓ₃ : ℤ) - (ℓ₂ : ℤ) + m₁ + t).toNat.factorial *
            ((ℓ₃ : ℤ) - (ℓ₁ : ℤ) - m₂ + t).toNat.factorial *
            (ℓ₁ + ℓ₂ - ℓ₃ - t).factorial * (((ℓ₁ : ℤ) - m₁).toNat - t).factorial *
            (((ℓ₂ : ℤ) + m₂).toNat - t).factorial : ℕ) : ℝ)
  else 0

lemma wigner3j_def (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ =
      if IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ∧ |m₁| ≤ (ℓ₁ : ℤ) ∧ |m₂| ≤ (ℓ₂ : ℤ) ∧
          |m₃| ≤ (ℓ₃ : ℤ) ∧ m₁ + m₂ + m₃ = 0 then
        let tMin : ℕ :=
          (max 0 (max ((ℓ₂ : ℤ) - (ℓ₃ : ℤ) - m₁) ((ℓ₁ : ℤ) - (ℓ₃ : ℤ) + m₂))).toNat
        let tMax : ℕ :=
          min (ℓ₁ + ℓ₂ - ℓ₃) (min ((ℓ₁ : ℤ) - m₁).toNat ((ℓ₂ : ℤ) + m₂).toNat)
        (-1 : ℝ) ^ ((ℓ₁ : ℤ) - (ℓ₂ : ℤ) - m₃) *
          Real.sqrt ((((ℓ₁ + ℓ₂ - ℓ₃).factorial * (ℓ₁ + ℓ₃ - ℓ₂).factorial *
            (ℓ₂ + ℓ₃ - ℓ₁).factorial * ((ℓ₁ : ℤ) + m₁).toNat.factorial *
            ((ℓ₁ : ℤ) - m₁).toNat.factorial * ((ℓ₂ : ℤ) + m₂).toNat.factorial *
            ((ℓ₂ : ℤ) - m₂).toNat.factorial * ((ℓ₃ : ℤ) + m₃).toNat.factorial *
            ((ℓ₃ : ℤ) - m₃).toNat.factorial : ℕ) : ℝ) /
            ((ℓ₁ + ℓ₂ + ℓ₃ + 1).factorial : ℝ)) *
          ∑ t ∈ Finset.Icc tMin tMax,
            (-1 : ℝ) ^ t /
              ((t.factorial * ((ℓ₃ : ℤ) - (ℓ₂ : ℤ) + m₁ + t).toNat.factorial *
                ((ℓ₃ : ℤ) - (ℓ₁ : ℤ) - m₂ + t).toNat.factorial *
                (ℓ₁ + ℓ₂ - ℓ₃ - t).factorial * (((ℓ₁ : ℤ) - m₁).toNat - t).factorial *
                (((ℓ₂ : ℤ) + m₂).toNat - t).factorial : ℕ) : ℝ)
      else 0 := rfl

@[simp, grind =] theorem wigner3j_eq_zero_of_not_isTriangleTriple {ℓ₁ ℓ₂ ℓ₃ : ℕ}
    (h : ¬ IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) (m₁ m₂ m₃ : ℤ) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 := by simp [wigner3j_def, h]

@[simp, grind =] theorem wigner3j_eq_zero_of_add_ne_zero (ℓ₁ ℓ₂ ℓ₃ : ℕ) {m₁ m₂ m₃ : ℤ}
    (h : m₁ + m₂ + m₃ ≠ 0) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 := by simp [wigner3j_def, h]

@[simp, grind =] theorem wigner3j_eq_zero_of_abs_gt_first {ℓ₁ ℓ₂ ℓ₃ : ℕ} {m₁ : ℤ}
    (h : (ℓ₁ : ℤ) < |m₁|) (m₂ m₃ : ℤ) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 := by simp [wigner3j_def, not_le.mpr h]

@[simp, grind =] theorem wigner3j_eq_zero_of_abs_gt_second {ℓ₁ ℓ₂ ℓ₃ : ℕ} (m₁ : ℤ) {m₂ : ℤ}
    (h : (ℓ₂ : ℤ) < |m₂|) (m₃ : ℤ) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 := by simp [wigner3j_def, not_le.mpr h]

@[simp, grind =] theorem wigner3j_eq_zero_of_abs_gt_third {ℓ₁ ℓ₂ ℓ₃ : ℕ} (m₁ m₂ : ℤ) {m₃ : ℤ}
    (h : (ℓ₃ : ℤ) < |m₃|) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 := by simp [wigner3j_def, not_le.mpr h]

@[simp, grind =] theorem wigner3j_eq_zero_of_lt_first {ℓ₁ ℓ₂ ℓ₃ : ℕ} {m₁ : ℤ}
    (h : m₁ < -(ℓ₁ : ℤ)) (m₂ m₃ : ℤ) : wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 :=
  wigner3j_eq_zero_of_abs_gt_first (by rw [lt_abs]; omega) m₂ m₃

@[simp, grind =] theorem wigner3j_eq_zero_of_gt_first {ℓ₁ ℓ₂ ℓ₃ : ℕ} {m₁ : ℤ}
    (h : (ℓ₁ : ℤ) < m₁) (m₂ m₃ : ℤ) : wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 :=
  wigner3j_eq_zero_of_abs_gt_first (by rw [lt_abs]; omega) m₂ m₃

@[simp, grind =] theorem wigner3j_eq_zero_of_lt_second {ℓ₁ ℓ₂ ℓ₃ : ℕ} (m₁ : ℤ) {m₂ : ℤ}
    (h : m₂ < -(ℓ₂ : ℤ)) (m₃ : ℤ) : wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 :=
  wigner3j_eq_zero_of_abs_gt_second m₁ (by rw [lt_abs]; omega) m₃

@[simp, grind =] theorem wigner3j_eq_zero_of_gt_second {ℓ₁ ℓ₂ ℓ₃ : ℕ} (m₁ : ℤ) {m₂ : ℤ}
    (h : (ℓ₂ : ℤ) < m₂) (m₃ : ℤ) : wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 :=
  wigner3j_eq_zero_of_abs_gt_second m₁ (by rw [lt_abs]; omega) m₃

@[simp, grind =] theorem wigner3j_eq_zero_of_lt_third {ℓ₁ ℓ₂ ℓ₃ : ℕ} (m₁ m₂ : ℤ) {m₃ : ℤ}
    (h : m₃ < -(ℓ₃ : ℤ)) : wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 :=
  wigner3j_eq_zero_of_abs_gt_third m₁ m₂ (by rw [lt_abs]; omega)

@[simp, grind =] theorem wigner3j_eq_zero_of_gt_third {ℓ₁ ℓ₂ ℓ₃ : ℕ} (m₁ m₂ : ℤ) {m₃ : ℤ}
    (h : (ℓ₃ : ℤ) < m₃) : wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 :=
  wigner3j_eq_zero_of_abs_gt_third m₁ m₂ (by rw [lt_abs]; omega)

-- ## Section 3: Stretched closed form and accidental zero witness

/-- Stretched Wigner $3j$ closed form (NIST DLMF 34.3.6) at $\ell_3 = \ell_1 + \ell_2$ and
$m_3 = -(m_1 + m_2)$. -/
theorem wigner3j_stretched {ℓ₁ ℓ₂ : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) :
    wigner3j ℓ₁ ℓ₂ (ℓ₁ + ℓ₂) m₁ m₂ (-(m₁ + m₂)) =
      (-1 : ℝ) ^ ((ℓ₁ : ℤ) - (ℓ₂ : ℤ) + m₁ + m₂) *
        Real.sqrt ((((2 * ℓ₁).factorial * (2 * ℓ₂).factorial *
          ((ℓ₁ : ℤ) + (ℓ₂ : ℤ) + m₁ + m₂).toNat.factorial *
          ((ℓ₁ : ℤ) + (ℓ₂ : ℤ) - m₁ - m₂).toNat.factorial : ℕ) : ℝ) /
          (((2 * ℓ₁ + 2 * ℓ₂ + 1).factorial *
            ((ℓ₁ : ℤ) + m₁).toNat.factorial * ((ℓ₁ : ℤ) - m₁).toNat.factorial *
            ((ℓ₂ : ℤ) + m₂).toNat.factorial *
            ((ℓ₂ : ℤ) - m₂).toNat.factorial : ℕ) : ℝ)) := by
  have hm₁' := abs_le.mp hm₁
  have hm₂' := abs_le.mp hm₂
  have hm₃ : |-(m₁ + m₂)| ≤ ((ℓ₁ + ℓ₂ : ℕ) : ℤ) := by rw [abs_neg, abs_le]; omega
  have hsel : IsTriangleTriple ℓ₁ ℓ₂ (ℓ₁ + ℓ₂) ∧ |m₁| ≤ (ℓ₁ : ℤ) ∧ |m₂| ≤ (ℓ₂ : ℤ) ∧
      |-(m₁ + m₂)| ≤ ((ℓ₁ + ℓ₂ : ℕ) : ℤ) ∧ m₁ + m₂ + -(m₁ + m₂) = 0 :=
    ⟨isTriangleTriple_add_right ℓ₁ ℓ₂, hm₁, hm₂, hm₃, by ring⟩
  rw [wigner3j_def, ite_eq_left_iff.mpr fun h ↦ absurd hsel h]
  dsimp only
  have htMin : (max 0 (max ((ℓ₂ : ℤ) - ((ℓ₁ + ℓ₂ : ℕ) : ℤ) - m₁)
      ((ℓ₁ : ℤ) - ((ℓ₁ + ℓ₂ : ℕ) : ℤ) + m₂))).toNat = 0 := by omega
  have htMax : min (ℓ₁ + ℓ₂ - (ℓ₁ + ℓ₂))
      (min ((ℓ₁ : ℤ) - m₁).toNat ((ℓ₂ : ℤ) + m₂).toNat) = 0 := by omega
  rw [htMin, htMax, Finset.Icc_self, Finset.sum_singleton]
  simp only [pow_zero, Nat.factorial_zero, one_mul, Nat.cast_zero, add_zero, Nat.sub_self,
    Nat.sub_zero, show (ℓ₁ : ℤ) - (ℓ₂ : ℤ) - -(m₁ + m₂) = (ℓ₁ : ℤ) - (ℓ₂ : ℤ) + m₁ + m₂ by ring,
    show ℓ₁ + (ℓ₁ + ℓ₂) - ℓ₂ = 2 * ℓ₁ by omega,
    show ℓ₂ + (ℓ₁ + ℓ₂) - ℓ₁ = 2 * ℓ₂ by omega,
    show ℓ₁ + ℓ₂ + (ℓ₁ + ℓ₂) + 1 = 2 * ℓ₁ + 2 * ℓ₂ + 1 by omega,
    show (((ℓ₁ + ℓ₂ : ℕ) : ℤ) + -(m₁ + m₂)).toNat = ((ℓ₁ : ℤ) + (ℓ₂ : ℤ) - m₁ - m₂).toNat by omega,
    show (((ℓ₁ + ℓ₂ : ℕ) : ℤ) - -(m₁ + m₂)).toNat = ((ℓ₁ : ℤ) + (ℓ₂ : ℤ) + m₁ + m₂).toNat by omega,
    show (((ℓ₁ + ℓ₂ : ℕ) : ℤ) - (ℓ₂ : ℤ) + m₁).toNat = ((ℓ₁ : ℤ) + m₁).toNat by omega,
    show (((ℓ₁ + ℓ₂ : ℕ) : ℤ) - (ℓ₁ : ℤ) - m₂).toNat = ((ℓ₂ : ℤ) - m₂).toNat by omega]
  set D : ℝ := ((((ℓ₁ : ℤ) + m₁).toNat.factorial * ((ℓ₂ : ℤ) - m₂).toNat.factorial *
    ((ℓ₁ : ℤ) - m₁).toNat.factorial * ((ℓ₂ : ℤ) + m₂).toNat.factorial : ℕ) : ℝ)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  rw [mul_assoc]
  congr 1
  rw [show (1 : ℝ) / ((((ℓ₁ : ℤ) + m₁).toNat.factorial * ((ℓ₂ : ℤ) - m₂).toNat.factorial * 1 *
        ((ℓ₁ : ℤ) - m₁).toNat.factorial * ((ℓ₂ : ℤ) + m₂).toNat.factorial : ℕ) : ℝ) =
      Real.sqrt (1 / D ^ 2) by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hD_pos.le]
        dsimp [D]; push_cast; ring,
    ← Real.sqrt_mul (by positivity)]
  congr 1
  have hJ : ((2 * ℓ₁ + 2 * ℓ₂ + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp [D]; push_cast; field_simp [hD_pos.ne', hJ]

/-- Every stretched Wigner $3j$ symbol with $|m_1| \le \ell_1$ and $|m_2| \le \ell_2$ is
strictly nonzero. -/
theorem wigner3j_stretched_ne_zero {ℓ₁ ℓ₂ : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) :
    wigner3j ℓ₁ ℓ₂ (ℓ₁ + ℓ₂) m₁ m₂ (-(m₁ + m₂)) ≠ 0 := by
  rw [wigner3j_stretched hm₁ hm₂]
  refine mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Real.sqrt_pos.mpr ?_).ne'
  exact div_pos (Nat.cast_pos.mpr (by positivity)) (Nat.cast_pos.mpr (by positivity))

/-- Non-trivial accidental zero witness: $(3, 3, 2; 2, -2, 0)$ satisfies all triangle, parity, and
magnetic selection rules yet its Racah sum cancels to $0$. -/
theorem wigner3j_three_three_two_two_neg_two_zero : wigner3j 3 3 2 2 (-2) 0 = 0 := by
  have hsel : IsTriangleTriple 3 3 2 ∧ |(2 : ℤ)| ≤ ((3 : ℕ) : ℤ) ∧ |(-2 : ℤ)| ≤ ((3 : ℕ) : ℤ) ∧
      |(0 : ℤ)| ≤ ((2 : ℕ) : ℤ) ∧ (2 : ℤ) + (-2) + 0 = 0 := by
    refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [wigner3j_def, ite_eq_left_iff.mpr fun h ↦ absurd hsel h]
  dsimp only
  have ht0 : (max (0 : ℤ) (max (((3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) - 2)
      (((3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) + (-2)))).toNat = 0 := by omega
  have ht1 : min (3 + 3 - 2) (min (((3 : ℕ) : ℤ) - 2).toNat (((3 : ℕ) : ℤ) + (-2)).toNat) = 1 := by
    omega
  rw [ht0, ht1, show Finset.Icc (0 : ℕ) 1 = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  have hd0 : ((0 : ℕ).factorial * (((2 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) + 2 + (0 : ℕ)).toNat.factorial *
      (((2 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) - (-2) + (0 : ℕ)).toNat.factorial *
      (3 + 3 - 2 - 0).factorial * ((((3 : ℕ) : ℤ) - 2).toNat - 0).factorial *
      ((((3 : ℕ) : ℤ) + (-2)).toNat - 0).factorial) = 24 := by decide
  have hd1 : ((1 : ℕ).factorial * (((2 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) + 2 + (1 : ℕ)).toNat.factorial *
      (((2 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) - (-2) + (1 : ℕ)).toNat.factorial *
      (3 + 3 - 2 - 1).factorial * ((((3 : ℕ) : ℤ) - 2).toNat - 1).factorial *
      ((((3 : ℕ) : ℤ) + (-2)).toNat - 1).factorial) = 24 := by decide
  rw [hd0, hd1]; norm_num

-- ## Section 4: Schwinger's generating polynomial and S₃ / negation symmetries

private abbrev SchwingerVar := Fin 3 × Bool

private def schwingerMon (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) : SchwingerVar →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun
    | (0, true) => a₁ | (0, false) => b₁
    | (1, true) => a₂ | (1, false) => b₂
    | (2, true) => a₃ | (2, false) => b₃

private lemma schwingerMon_apply (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) (v : SchwingerVar) :
    schwingerMon a₁ b₁ a₂ b₂ a₃ b₃ v = match v with
      | (0, true) => a₁ | (0, false) => b₁
      | (1, true) => a₂ | (1, false) => b₂
      | (2, true) => a₃ | (2, false) => b₃ := rfl

private lemma schwingerMon_inj {a₁ b₁ a₂ b₂ a₃ b₃ a₁' b₁' a₂' b₂' a₃' b₃' : ℕ} :
    schwingerMon a₁ b₁ a₂ b₂ a₃ b₃ = schwingerMon a₁' b₁' a₂' b₂' a₃' b₃' ↔
      a₁ = a₁' ∧ b₁ = b₁' ∧ a₂ = a₂' ∧ b₂ = b₂' ∧ a₃ = a₃' ∧ b₃ = b₃' := by
  constructor
  · intro h
    exact ⟨congr_arg (fun f : SchwingerVar →₀ ℕ ↦ f (0, true)) h,
      congr_arg (fun f : SchwingerVar →₀ ℕ ↦ f (0, false)) h,
      congr_arg (fun f : SchwingerVar →₀ ℕ ↦ f (1, true)) h,
      congr_arg (fun f : SchwingerVar →₀ ℕ ↦ f (1, false)) h,
      congr_arg (fun f : SchwingerVar →₀ ℕ ↦ f (2, true)) h,
      congr_arg (fun f : SchwingerVar →₀ ℕ ↦ f (2, false)) h⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

private def schwingerPoly (ℓ₁ ℓ₂ ℓ₃ : ℕ) : MvPolynomial SchwingerVar ℝ :=
  (MvPolynomial.X (0, true) * MvPolynomial.X (1, false) -
      MvPolynomial.X (0, false) * MvPolynomial.X (1, true)) ^ (ℓ₁ + ℓ₂ - ℓ₃) *
    (MvPolynomial.X (1, true) * MvPolynomial.X (2, false) -
      MvPolynomial.X (1, false) * MvPolynomial.X (2, true)) ^ (ℓ₂ + ℓ₃ - ℓ₁) *
    (MvPolynomial.X (2, true) * MvPolynomial.X (0, false) -
      MvPolynomial.X (2, false) * MvPolynomial.X (0, true)) ^ (ℓ₃ + ℓ₁ - ℓ₂)

private lemma monomial_schwinger_pow {v₁ v₂ w₁ w₂ : SchwingerVar} (k : ℕ) :
    (MvPolynomial.X v₁ * MvPolynomial.X v₂ -
        MvPolynomial.X w₁ * MvPolynomial.X w₂ : MvPolynomial SchwingerVar ℝ) ^ k =
      ∑ t ∈ Finset.range (k + 1),
        MvPolynomial.monomial
          ((k - t) • (Finsupp.single v₁ 1 + Finsupp.single v₂ 1) +
            t • (Finsupp.single w₁ 1 + Finsupp.single w₂ 1))
          ((-1 : ℝ) ^ t * (k.choose t : ℝ)) := by
  rw [sub_eq_add_neg, add_comm (MvPolynomial.X v₁ * MvPolynomial.X v₂), add_pow]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show -(MvPolynomial.X w₁ * MvPolynomial.X w₂ : MvPolynomial SchwingerVar ℝ) =
      MvPolynomial.C (-1 : ℝ) * (MvPolynomial.X w₁ * MvPolynomial.X w₂) by simp,
    mul_pow (MvPolynomial.C (-1 : ℝ)) (MvPolynomial.X w₁ * MvPolynomial.X w₂),
    mul_pow (MvPolynomial.X w₁) (MvPolynomial.X w₂),
    mul_pow (MvPolynomial.X v₁) (MvPolynomial.X v₂), ← map_pow,
    show (k.choose t : MvPolynomial SchwingerVar ℝ) = MvPolynomial.C (k.choose t : ℝ) by simp,
    mul_comm _ (MvPolynomial.C (k.choose t : ℝ))]
  simp only [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one]
  refine congr_arg₂ (fun d a ↦ MvPolynomial.monomial d a) ?_ ?_
  · rw [smul_add, smul_add]; abel
  · ring

private lemma schwinger_exp_eq (k₁ k₂ k₃ t r s : ℕ) :
    (k₃ - t) • (Finsupp.single ((0 : Fin 3), true) 1 + Finsupp.single (1, false) 1) +
      t • (Finsupp.single (0, false) 1 + Finsupp.single (1, true) 1) +
      ((k₁ - r) • (Finsupp.single (1, true) 1 + Finsupp.single (2, false) 1) +
        r • (Finsupp.single (1, false) 1 + Finsupp.single (2, true) 1)) +
      ((k₂ - s) • (Finsupp.single (2, true) 1 + Finsupp.single (0, false) 1) +
        s • (Finsupp.single (2, false) 1 + Finsupp.single (0, true) 1)) =
    schwingerMon (k₃ - t + s) (t + (k₂ - s)) (t + (k₁ - r)) (k₃ - t + r)
      (r + (k₂ - s)) (k₁ - r + s) := by
  ext ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [schwingerMon_apply]

private lemma schwinger_index_bounds {ℓ₁ ℓ₂ ℓ₃ : ℕ}
    (htri : ℓ₁ ≤ ℓ₂ + ℓ₃ ∧ ℓ₂ ≤ ℓ₁ + ℓ₃ ∧ ℓ₃ ≤ ℓ₁ + ℓ₂)
    {m₁ m₂ m₃ : ℤ} (hm₁ : -(ℓ₁ : ℤ) ≤ m₁ ∧ m₁ ≤ (ℓ₁ : ℤ))
    (hm₂ : -(ℓ₂ : ℤ) ≤ m₂ ∧ m₂ ≤ (ℓ₂ : ℤ)) (hm₃ : -(ℓ₃ : ℤ) ≤ m₃ ∧ m₃ ≤ (ℓ₃ : ℤ))
    (hsum : m₁ + m₂ + m₃ = 0) {t : ℕ}
    (ht1 : (max 0 (max ((ℓ₂ : ℤ) - (ℓ₃ : ℤ) - m₁) ((ℓ₁ : ℤ) - (ℓ₃ : ℤ) + m₂))).toNat ≤ t)
    (ht2 : t ≤ min (ℓ₁ + ℓ₂ - ℓ₃) (min ((ℓ₁ : ℤ) - m₁).toNat ((ℓ₂ : ℤ) + m₂).toNat)) :
    let r₀ := ((ℓ₃ : ℤ) - (ℓ₁ : ℤ) - m₂ + t).toNat
    let s₀ := ((ℓ₃ : ℤ) - (ℓ₂ : ℤ) + m₁ + t).toNat
    0 ≤ (ℓ₃ : ℤ) - (ℓ₁ : ℤ) - m₂ + t ∧ 0 ≤ (ℓ₃ : ℤ) - (ℓ₂ : ℤ) + m₁ + t ∧
      r₀ ≤ ℓ₂ + ℓ₃ - ℓ₁ ∧ s₀ ≤ ℓ₃ + ℓ₁ - ℓ₂ ∧
      (ℓ₁ + ℓ₂ - ℓ₃) - t + s₀ = ((ℓ₁ : ℤ) + m₁).toNat ∧
      t + ((ℓ₃ + ℓ₁ - ℓ₂) - s₀) = ((ℓ₁ : ℤ) - m₁).toNat ∧
      t + ((ℓ₂ + ℓ₃ - ℓ₁) - r₀) = ((ℓ₂ : ℤ) + m₂).toNat ∧
      (ℓ₁ + ℓ₂ - ℓ₃) - t + r₀ = ((ℓ₂ : ℤ) - m₂).toNat ∧
      r₀ + ((ℓ₃ + ℓ₁ - ℓ₂) - s₀) = ((ℓ₃ : ℤ) + m₃).toNat ∧
      (ℓ₂ + ℓ₃ - ℓ₁) - r₀ + s₀ = ((ℓ₃ : ℤ) - m₃).toNat ∧
      (ℓ₂ + ℓ₃ - ℓ₁) - r₀ = ((ℓ₂ : ℤ) + m₂).toNat - t ∧
      (ℓ₃ + ℓ₁ - ℓ₂) - s₀ = ((ℓ₁ : ℤ) - m₁).toNat - t := by
  have ht1Z : max (0 : ℤ) (max ((ℓ₂ : ℤ) - (ℓ₃ : ℤ) - m₁) ((ℓ₁ : ℤ) - (ℓ₃ : ℤ) + m₂)) ≤ t :=
    (Int.toNat_le.mp ht1)
  have hL1 : (ℓ₂ : ℤ) - (ℓ₃ : ℤ) - m₁ ≤ t :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht1Z)
  have hL2 : (ℓ₁ : ℤ) - (ℓ₃ : ℤ) + m₂ ≤ t :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht1Z)
  have hU1 : t ≤ ℓ₁ + ℓ₂ - ℓ₃ := le_trans ht2 (min_le_left _ _)
  have hU2 : t ≤ ((ℓ₁ : ℤ) - m₁).toNat :=
    le_trans ht2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hU3 : t ≤ ((ℓ₂ : ℤ) + m₂).toNat :=
    le_trans ht2 (le_trans (min_le_right _ _) (min_le_right _ _))
  clear ht1 ht1Z ht2
  dsimp only
  omega

private lemma coeff_schwingerPoly_eq {ℓ₁ ℓ₂ ℓ₃ : ℕ} (hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃)
    {m₁ m₂ m₃ : ℤ} (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) (hm₃ : |m₃| ≤ (ℓ₃ : ℤ))
    (hsum : m₁ + m₂ + m₃ = 0) :
    let tMin : ℕ :=
      (max 0 (max ((ℓ₂ : ℤ) - (ℓ₃ : ℤ) - m₁) ((ℓ₁ : ℤ) - (ℓ₃ : ℤ) + m₂))).toNat
    let tMax : ℕ :=
      min (ℓ₁ + ℓ₂ - ℓ₃) (min ((ℓ₁ : ℤ) - m₁).toNat ((ℓ₂ : ℤ) + m₂).toNat)
    (schwingerPoly ℓ₁ ℓ₂ ℓ₃).coeff
        (schwingerMon ((ℓ₁ : ℤ) + m₁).toNat ((ℓ₁ : ℤ) - m₁).toNat
          ((ℓ₂ : ℤ) + m₂).toNat ((ℓ₂ : ℤ) - m₂).toNat
          ((ℓ₃ : ℤ) + m₃).toNat ((ℓ₃ : ℤ) - m₃).toNat) =
      (-1 : ℝ) ^ ((ℓ₁ : ℤ) - (ℓ₂ : ℤ) - m₃) *
        (((ℓ₁ + ℓ₂ - ℓ₃).factorial * (ℓ₁ + ℓ₃ - ℓ₂).factorial *
          (ℓ₂ + ℓ₃ - ℓ₁).factorial : ℕ) : ℝ) *
        ∑ t ∈ Finset.Icc tMin tMax,
          (-1 : ℝ) ^ t /
            ((t.factorial * ((ℓ₃ : ℤ) - (ℓ₂ : ℤ) + m₁ + t).toNat.factorial *
              ((ℓ₃ : ℤ) - (ℓ₁ : ℤ) - m₂ + t).toNat.factorial *
              (ℓ₁ + ℓ₂ - ℓ₃ - t).factorial * (((ℓ₁ : ℤ) - m₁).toNat - t).factorial *
              (((ℓ₂ : ℤ) + m₂).toNat - t).factorial : ℕ) : ℝ) := by
  have htri := isTriangleTriple_iff_le_add.mp hΔ
  have hm₁' := abs_le.mp hm₁; have hm₂' := abs_le.mp hm₂; have hm₃' := abs_le.mp hm₃
  intro tMin tMax
  set k₁ := ℓ₂ + ℓ₃ - ℓ₁; set k₂ := ℓ₃ + ℓ₁ - ℓ₂; set k₃ := ℓ₁ + ℓ₂ - ℓ₃
  set a₁ := ((ℓ₁ : ℤ) + m₁).toNat; set b₁ := ((ℓ₁ : ℤ) - m₁).toNat
  set a₂ := ((ℓ₂ : ℤ) + m₂).toNat; set b₂ := ((ℓ₂ : ℤ) - m₂).toNat
  set a₃ := ((ℓ₃ : ℤ) + m₃).toNat; set b₃ := ((ℓ₃ : ℤ) - m₃).toNat
  rw [schwingerPoly, monomial_schwinger_pow k₃, monomial_schwinger_pow k₁,
    monomial_schwinger_pow k₂, Finset.sum_mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.coeff_sum]
  have hcm (m n : SchwingerVar →₀ ℕ) (a : ℝ) : (MvPolynomial.monomial m a).coeff n =
      if m = n then a else 0 := by
    classical exact (MvPolynomial.coeff_monomial n m a).trans (if_congr eq_comm rfl rfl)
  simp_rw [hcm, schwinger_exp_eq, schwingerMon_inj]
  have hinner (t : ℕ) (ht : t ∈ Finset.range (k₃ + 1)) :
      ∑ r ∈ Finset.range (k₁ + 1), ∑ s ∈ Finset.range (k₂ + 1),
          (if k₃ - t + s = a₁ ∧ t + (k₂ - s) = b₁ ∧ t + (k₁ - r) = a₂ ∧ k₃ - t + r = b₂ ∧
              r + (k₂ - s) = a₃ ∧ k₁ - r + s = b₃ then
            ((-1 : ℝ) ^ t * (k₃.choose t : ℝ)) * ((-1 : ℝ) ^ r * (k₁.choose r : ℝ)) *
              ((-1 : ℝ) ^ s * (k₂.choose s : ℝ))
          else 0) =
        if t ∈ Finset.Icc tMin tMax then
          (-1 : ℝ) ^ ((ℓ₁ : ℤ) - (ℓ₂ : ℤ) - m₃) * (((k₃.factorial * k₂.factorial *
            k₁.factorial : ℕ) : ℝ) * ((-1 : ℝ) ^ t /
              ((t.factorial * ((ℓ₃ : ℤ) - (ℓ₂ : ℤ) + m₁ + t).toNat.factorial *
                ((ℓ₃ : ℤ) - (ℓ₁ : ℤ) - m₂ + t).toNat.factorial *
                (k₃ - t).factorial * (b₁ - t).factorial * (a₂ - t).factorial : ℕ) : ℝ)))
        else 0 := by
    have htk₃ : t ≤ k₃ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    by_cases htI : t ∈ Finset.Icc tMin tMax
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd htI h]
      obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp htI
      obtain ⟨hr_nn, hs_nn, hr₀_le, hs₀_le, hc1, hc2, hc3, hc4, hc5, hc6, hk₁sub, hk₂sub⟩ :=
        schwinger_index_bounds htri hm₁' hm₂' hm₃' hsum ht1 ht2
      set r₀ : ℕ := ((ℓ₃ : ℤ) - (ℓ₁ : ℤ) - m₂ + t).toNat
      set s₀ : ℕ := ((ℓ₃ : ℤ) - (ℓ₂ : ℤ) + m₁ + t).toNat
      have hr_ne (r s : ℕ) (hr : r ≠ r₀) :
          ¬(k₃ - t + s = a₁ ∧ t + (k₂ - s) = b₁ ∧ t + (k₁ - r) = a₂ ∧ k₃ - t + r = b₂ ∧
            r + (k₂ - s) = a₃ ∧ k₁ - r + s = b₃) := fun h ↦ hr (by
        have h4 := h.2.2.2.1; linarith [hc4, h4])
      have hs_ne (s : ℕ) (hs : s ≠ s₀) :
          ¬(k₃ - t + s = a₁ ∧ t + (k₂ - s) = b₁ ∧ t + (k₁ - r₀) = a₂ ∧ k₃ - t + r₀ = b₂ ∧
            r₀ + (k₂ - s) = a₃ ∧ k₁ - r₀ + s = b₃) := fun h ↦ hs (by
        have h1 := h.1; linarith [hc1, h1])
      have hcond : k₃ - t + s₀ = a₁ ∧ t + (k₂ - s₀) = b₁ ∧ t + (k₁ - r₀) = a₂ ∧
          k₃ - t + r₀ = b₂ ∧ r₀ + (k₂ - s₀) = a₃ ∧ k₁ - r₀ + s₀ = b₃ :=
        ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩
      rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (hr_ne r s hr))
          (fun hr ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr₀_le)) hr),
        Finset.sum_eq_single s₀ (fun s _ hs ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (hs_ne s hs))
          (fun hs ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs₀_le)) hs),
        ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      have hch₃ := Nat.choose_mul_factorial_mul_factorial htk₃
      have hch₁ := Nat.choose_mul_factorial_mul_factorial hr₀_le
      have hch₂ := Nat.choose_mul_factorial_mul_factorial hs₀_le
      rw [hk₁sub] at hch₁; rw [hk₂sub] at hch₂
      have hsign : (-1 : ℝ) ^ t * (-1 : ℝ) ^ r₀ * (-1 : ℝ) ^ s₀ =
          (-1 : ℝ) ^ ((ℓ₁ : ℤ) - (ℓ₂ : ℤ) - m₃) * (-1 : ℝ) ^ t := by
        obtain ⟨q, hq⟩ : ∃ q : ℤ, ((r₀ + s₀ : ℕ) : ℤ) =
            ((ℓ₁ : ℤ) - (ℓ₂ : ℤ) - m₃) + 2 * q := by
          refine ⟨(t : ℤ) + (ℓ₃ : ℤ) - (ℓ₁ : ℤ) - m₂, ?_⟩
          have hrZ : (r₀ : ℤ) = (ℓ₃ : ℤ) - (ℓ₁ : ℤ) - m₂ + t := Int.toNat_of_nonneg hr_nn
          have hsZ : (s₀ : ℤ) = (ℓ₃ : ℤ) - (ℓ₂ : ℤ) + m₁ + t := Int.toNat_of_nonneg hs_nn
          push_cast; linarith
        have hpow : (-1 : ℝ) ^ (r₀ + s₀) = (-1 : ℝ) ^ ((ℓ₁ : ℤ) - (ℓ₂ : ℤ) - m₃) := by
          rw [← zpow_natCast, hq, zpow_add₀ (by norm_num), zpow_mul]; norm_num
        rw [mul_assoc, ← pow_add, hpow, mul_comm]
      have hden_ne : ((t.factorial * s₀.factorial * r₀.factorial * (k₃ - t).factorial *
          (b₁ - t).factorial * (a₂ - t).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by positivity)
      apply mul_right_cancel₀ hden_ne
      have h1 := congr_arg (Nat.cast : ℕ → ℝ) hch₃
      have h2 := congr_arg (Nat.cast : ℕ → ℝ) hch₁
      have h3 := congr_arg (Nat.cast : ℕ → ℝ) hch₂
      push_cast at h1 h2 h3 hden_ne ⊢
      have hdiv : (-1 : ℝ) ^ t /
          ((t.factorial : ℝ) * (s₀.factorial : ℝ) * (r₀.factorial : ℝ) *
            ((k₃ - t).factorial : ℝ) * ((b₁ - t).factorial : ℝ) * ((a₂ - t).factorial : ℝ)) *
          ((t.factorial : ℝ) * (s₀.factorial : ℝ) * (r₀.factorial : ℝ) *
            ((k₃ - t).factorial : ℝ) * ((b₁ - t).factorial : ℝ) * ((a₂ - t).factorial : ℝ)) =
          (-1 : ℝ) ^ t := div_mul_cancel₀ _ hden_ne
      calc (((-1 : ℝ) ^ t * (k₃.choose t : ℝ)) * ((-1 : ℝ) ^ r₀ * (k₁.choose r₀ : ℝ)) *
              ((-1 : ℝ) ^ s₀ * (k₂.choose s₀ : ℝ))) *
            ((t.factorial : ℝ) * (s₀.factorial : ℝ) * (r₀.factorial : ℝ) *
              ((k₃ - t).factorial : ℝ) * ((b₁ - t).factorial : ℝ) * ((a₂ - t).factorial : ℝ))
          = ((-1 : ℝ) ^ t * (-1 : ℝ) ^ r₀ * (-1 : ℝ) ^ s₀) *
              (((k₃.choose t : ℝ) * (t.factorial : ℝ) * ((k₃ - t).factorial : ℝ)) *
                ((k₁.choose r₀ : ℝ) * (r₀.factorial : ℝ) * ((a₂ - t).factorial : ℝ)) *
                ((k₂.choose s₀ : ℝ) * (s₀.factorial : ℝ) * ((b₁ - t).factorial : ℝ))) := by ring
        _ = (-1 : ℝ) ^ ((ℓ₁ : ℤ) - (ℓ₂ : ℤ) - m₃) *
              ((k₃.factorial : ℝ) * (k₂.factorial : ℝ) * (k₁.factorial : ℝ) * (-1 : ℝ) ^ t) := by
            rw [hsign, h1, h2, h3]; ring
        _ = _ := by
            linear_combination -(-1 : ℝ) ^ ((ℓ₁ : ℤ) - (ℓ₂ : ℤ) - m₃) *
              ((k₃.factorial : ℝ) * (k₂.factorial : ℝ) * (k₁.factorial : ℝ)) * hdiv
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htI]
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ?_) htI
      rcases h with ⟨h1, h2, h3, h4, _, _⟩
      have ha₁ : (a₁ : ℤ) = (ℓ₁ : ℤ) + m₁ := Int.toNat_of_nonneg (by linarith)
      have hb₂ : (b₂ : ℤ) = (ℓ₂ : ℤ) - m₂ := Int.toNat_of_nonneg (by linarith)
      have hk₃Z : (k₃ : ℤ) = (ℓ₁ : ℤ) + (ℓ₂ : ℤ) - (ℓ₃ : ℤ) := Int.ofNat_sub htri.2.2
      have hk₃_sub : ((k₃ - t : ℕ) : ℤ) = (k₃ : ℤ) - t := Int.ofNat_sub htk₃
      have hmin : tMin ≤ t := by
        dsimp only [tMin]
        rw [Int.toNat_le]
        refine max_le (Nat.cast_nonneg t) (max_le ?_ ?_)
        · have h4Z : ((k₃ - t : ℕ) : ℤ) + r = b₂ := by exact_mod_cast h4
          have hr0 : (0 : ℤ) ≤ r := Nat.cast_nonneg r
          linarith
        · have h1Z : ((k₃ - t : ℕ) : ℤ) + s = a₁ := by exact_mod_cast h1
          have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
          linarith
      have hmax : t ≤ tMax :=
        le_min htk₃ (le_min (by linarith [Nat.zero_le (k₂ - s)])
          (by linarith [Nat.zero_le (k₁ - r)]))
      exact ⟨hmin, hmax⟩
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hfilt : (Finset.range (k₃ + 1)).filter (· ∈ Finset.Icc tMin tMax) =
      Finset.Icc tMin tMax := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.lt_succ_of_le (le_trans h.2 (min_le_left _ _)), h⟩⟩
  rw [hfilt, ← Finset.mul_sum, ← Finset.mul_sum,
    show k₂ = ℓ₁ + ℓ₃ - ℓ₂ by dsimp [k₂]; omega, ← mul_assoc, ← Finset.mul_sum]

private def wignerNorm (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) : ℝ :=
  Real.sqrt (((((ℓ₁ : ℤ) + m₁).toNat.factorial * ((ℓ₁ : ℤ) - m₁).toNat.factorial *
    ((ℓ₂ : ℤ) + m₂).toNat.factorial * ((ℓ₂ : ℤ) - m₂).toNat.factorial *
    ((ℓ₃ : ℤ) + m₃).toNat.factorial * ((ℓ₃ : ℤ) - m₃).toNat.factorial : ℕ) : ℝ) /
    (((ℓ₁ + ℓ₂ + ℓ₃ + 1).factorial * (ℓ₁ + ℓ₂ - ℓ₃).factorial *
      (ℓ₁ + ℓ₃ - ℓ₂).factorial * (ℓ₂ + ℓ₃ - ℓ₁).factorial : ℕ) : ℝ))

private lemma wigner3j_eq_wignerNorm_mul_coeff {ℓ₁ ℓ₂ ℓ₃ : ℕ} (hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃)
    {m₁ m₂ m₃ : ℤ} (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) (hm₃ : |m₃| ≤ (ℓ₃ : ℤ))
    (hsum : m₁ + m₂ + m₃ = 0) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = wignerNorm ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ *
      (schwingerPoly ℓ₁ ℓ₂ ℓ₃).coeff
        (schwingerMon ((ℓ₁ : ℤ) + m₁).toNat ((ℓ₁ : ℤ) - m₁).toNat
          ((ℓ₂ : ℤ) + m₂).toNat ((ℓ₂ : ℤ) - m₂).toNat
          ((ℓ₃ : ℤ) + m₃).toNat ((ℓ₃ : ℤ) - m₃).toNat) := by
  have hsel : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ∧ |m₁| ≤ (ℓ₁ : ℤ) ∧ |m₂| ≤ (ℓ₂ : ℤ) ∧
      |m₃| ≤ (ℓ₃ : ℤ) ∧ m₁ + m₂ + m₃ = 0 := ⟨hΔ, hm₁, hm₂, hm₃, hsum⟩
  rw [wigner3j_def, ite_eq_left_iff.mpr fun h ↦ absurd hsel h,
    coeff_schwingerPoly_eq hΔ hm₁ hm₂ hm₃ hsum]
  dsimp only [wignerNorm]
  set K : ℝ := (((ℓ₁ + ℓ₂ - ℓ₃).factorial * (ℓ₁ + ℓ₃ - ℓ₂).factorial *
    (ℓ₂ + ℓ₃ - ℓ₁).factorial : ℕ) : ℝ)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hJ_ne : ((ℓ₁ + ℓ₂ + ℓ₃ + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsqrt : Real.sqrt (((((ℓ₁ : ℤ) + m₁).toNat.factorial * ((ℓ₁ : ℤ) - m₁).toNat.factorial *
      ((ℓ₂ : ℤ) + m₂).toNat.factorial * ((ℓ₂ : ℤ) - m₂).toNat.factorial *
      ((ℓ₃ : ℤ) + m₃).toNat.factorial * ((ℓ₃ : ℤ) - m₃).toNat.factorial : ℕ) : ℝ) /
      (((ℓ₁ + ℓ₂ + ℓ₃ + 1).factorial * (ℓ₁ + ℓ₂ - ℓ₃).factorial *
        (ℓ₁ + ℓ₃ - ℓ₂).factorial * (ℓ₂ + ℓ₃ - ℓ₁).factorial : ℕ) : ℝ)) * K =
      Real.sqrt ((((ℓ₁ + ℓ₂ - ℓ₃).factorial * (ℓ₁ + ℓ₃ - ℓ₂).factorial *
        (ℓ₂ + ℓ₃ - ℓ₁).factorial * ((ℓ₁ : ℤ) + m₁).toNat.factorial *
        ((ℓ₁ : ℤ) - m₁).toNat.factorial * ((ℓ₂ : ℤ) + m₂).toNat.factorial *
        ((ℓ₂ : ℤ) - m₂).toNat.factorial * ((ℓ₃ : ℤ) + m₃).toNat.factorial *
        ((ℓ₃ : ℤ) - m₃).toNat.factorial : ℕ) : ℝ) /
        ((ℓ₁ + ℓ₂ + ℓ₃ + 1).factorial : ℝ)) := by
    rw [← Real.sqrt_sq hK_pos.le, ← Real.sqrt_mul (by positivity)]
    congr 1; dsimp [K]; push_cast; field_simp [hK_pos.ne', hJ_ne]
  calc _ = (-1 : ℝ) ^ ((ℓ₁ : ℤ) - (ℓ₂ : ℤ) - m₃) *
        (Real.sqrt _ * K) * ∑ t ∈ _, _ := by rw [hsqrt]
    _ = _ := by ring

/-- Cyclic column permutation invariance of Wigner $3j$ symbols (NIST DLMF 34.3.8). -/
theorem wigner3j_rotate (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = wigner3j ℓ₂ ℓ₃ ℓ₁ m₂ m₃ m₁ := by
  by_cases hsel : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ∧ |m₁| ≤ (ℓ₁ : ℤ) ∧ |m₂| ≤ (ℓ₂ : ℤ) ∧
      |m₃| ≤ (ℓ₃ : ℤ) ∧ m₁ + m₂ + m₃ = 0
  · rcases hsel with ⟨hΔ, hm₁, hm₂, hm₃, hsum⟩
    rw [wigner3j_eq_wignerNorm_mul_coeff hΔ hm₁ hm₂ hm₃ hsum,
      wigner3j_eq_wignerNorm_mul_coeff hΔ.rotate_left hm₂ hm₃ hm₁ (by linarith)]
    have hnorm : wignerNorm ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = wignerNorm ℓ₂ ℓ₃ ℓ₁ m₂ m₃ m₁ := by
      dsimp only [wignerNorm]
      congr 1; congr 1
      · push_cast; ring
      · simp only [show ℓ₂ + ℓ₃ + ℓ₁ = ℓ₁ + ℓ₂ + ℓ₃ by omega,
          show ℓ₃ + ℓ₁ - ℓ₂ = ℓ₁ + ℓ₃ - ℓ₂ by omega,
          show ℓ₁ + ℓ₂ - ℓ₃ = ℓ₂ + ℓ₁ - ℓ₃ by omega]
        push_cast; ring
    let rot : Fin 3 ≃ Fin 3 :=
      { toFun := fun | 0 => 2 | 1 => 0 | 2 => 1
        invFun := fun | 0 => 1 | 1 => 2 | 2 => 0
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    let e : SchwingerVar ≃ SchwingerVar := Equiv.prodCongr rot (Equiv.refl Bool)
    have hpoly : MvPolynomial.rename e (schwingerPoly ℓ₁ ℓ₂ ℓ₃) = schwingerPoly ℓ₂ ℓ₃ ℓ₁ := by
      simp only [schwingerPoly, map_mul, map_pow, map_sub, MvPolynomial.rename_X, e, rot,
        Equiv.prodCongr_apply, Equiv.coe_refl,
        show ℓ₃ + ℓ₁ - ℓ₂ = ℓ₁ + ℓ₃ - ℓ₂ by omega,
        show ℓ₁ + ℓ₂ - ℓ₃ = ℓ₂ + ℓ₁ - ℓ₃ by omega]
      dsimp only [Prod.map, Equiv.coe_fn_mk, id]
      ring
    have hmap : (schwingerMon ((ℓ₁ : ℤ) + m₁).toNat ((ℓ₁ : ℤ) - m₁).toNat
          ((ℓ₂ : ℤ) + m₂).toNat ((ℓ₂ : ℤ) - m₂).toNat
          ((ℓ₃ : ℤ) + m₃).toNat ((ℓ₃ : ℤ) - m₃).toNat).mapDomain e =
        schwingerMon ((ℓ₂ : ℤ) + m₂).toNat ((ℓ₂ : ℤ) - m₂).toNat
          ((ℓ₃ : ℤ) + m₃).toNat ((ℓ₃ : ℤ) - m₃).toNat
          ((ℓ₁ : ℤ) + m₁).toNat ((ℓ₁ : ℤ) - m₁).toNat := by
      ext ⟨i, b⟩
      rw [Finsupp.mapDomain_equiv_apply]
      fin_cases i <;> cases b <;> rfl
    rw [hnorm, ← hpoly, ← hmap, MvPolynomial.coeff_rename_mapDomain e e.injective]
  · have hsel' : ¬ (IsTriangleTriple ℓ₂ ℓ₃ ℓ₁ ∧ |m₂| ≤ (ℓ₂ : ℤ) ∧ |m₃| ≤ (ℓ₃ : ℤ) ∧
        |m₁| ≤ (ℓ₁ : ℤ) ∧ m₂ + m₃ + m₁ = 0) := fun ⟨h1, h2, h3, h4, h5⟩ ↦
      hsel ⟨h1.rotate_right, h4, h2, h3, by linarith⟩
    rw [wigner3j_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsel,
      wigner3j_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsel']

/-- Opposite cyclic column permutation invariance of Wigner $3j$ symbols (NIST DLMF 34.3.8). -/
theorem wigner3j_rotate_right (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = wigner3j ℓ₃ ℓ₁ ℓ₂ m₃ m₁ m₂ := by
  rw [wigner3j_rotate, wigner3j_rotate]

/-- Odd-permutation phase under swapping columns $1$ and $2$ of `wigner3j` (NIST DLMF 34.3.9). -/
theorem wigner3j_swap12 (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ =
      (-1 : ℝ) ^ (ℓ₁ + ℓ₂ + ℓ₃) * wigner3j ℓ₂ ℓ₁ ℓ₃ m₂ m₁ m₃ := by
  by_cases hsel : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ∧ |m₁| ≤ (ℓ₁ : ℤ) ∧ |m₂| ≤ (ℓ₂ : ℤ) ∧
      |m₃| ≤ (ℓ₃ : ℤ) ∧ m₁ + m₂ + m₃ = 0
  · rcases hsel with ⟨hΔ, hm₁, hm₂, hm₃, hsum⟩
    have htri := isTriangleTriple_iff_le_add.mp hΔ
    rw [wigner3j_eq_wignerNorm_mul_coeff hΔ hm₁ hm₂ hm₃ hsum,
      wigner3j_eq_wignerNorm_mul_coeff hΔ.swap12 hm₂ hm₁ hm₃ (by linarith)]
    have hnorm : wignerNorm ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = wignerNorm ℓ₂ ℓ₁ ℓ₃ m₂ m₁ m₃ := by
      dsimp only [wignerNorm]
      congr 1; congr 1
      · push_cast; ring
      · simp only [show ℓ₂ + ℓ₁ + ℓ₃ = ℓ₁ + ℓ₂ + ℓ₃ by omega,
          show ℓ₂ + ℓ₁ - ℓ₃ = ℓ₁ + ℓ₂ - ℓ₃ by omega]
        push_cast; ring
    let e : SchwingerVar ≃ SchwingerVar := Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl Bool)
    have hneg_pow (A B : MvPolynomial SchwingerVar ℝ) (k : ℕ) :
        (B - A) ^ k = MvPolynomial.C ((-1 : ℝ) ^ k) * (A - B) ^ k := by
      rw [show B - A = MvPolynomial.C (-1 : ℝ) * (A - B) by simp, mul_pow, ← map_pow]
    have hpoly : MvPolynomial.rename e (schwingerPoly ℓ₂ ℓ₁ ℓ₃) =
        MvPolynomial.C ((-1 : ℝ) ^ (ℓ₁ + ℓ₂ + ℓ₃)) * schwingerPoly ℓ₁ ℓ₂ ℓ₃ := by
      simp only [schwingerPoly, map_mul, map_pow, map_sub, MvPolynomial.rename_X, e,
        Equiv.prodCongr_apply, Equiv.coe_refl,
        show ℓ₂ + ℓ₁ - ℓ₃ = ℓ₁ + ℓ₂ - ℓ₃ by omega,
        show ℓ₃ + ℓ₂ - ℓ₁ = ℓ₂ + ℓ₃ - ℓ₁ by omega]
      change (MvPolynomial.X ((1 : Fin 3), true) * MvPolynomial.X (0, false) -
          MvPolynomial.X (1, false) * MvPolynomial.X (0, true)) ^ (ℓ₁ + ℓ₂ - ℓ₃) *
        (MvPolynomial.X (0, true) * MvPolynomial.X (2, false) -
          MvPolynomial.X (0, false) * MvPolynomial.X (2, true)) ^ (ℓ₁ + ℓ₃ - ℓ₂) *
        (MvPolynomial.X (2, true) * MvPolynomial.X (1, false) -
          MvPolynomial.X (2, false) * MvPolynomial.X (1, true)) ^ (ℓ₂ + ℓ₃ - ℓ₁) = _
      have h1 : (MvPolynomial.X ((1 : Fin 3), true) * MvPolynomial.X (0, false) -
            MvPolynomial.X (1, false) * MvPolynomial.X (0, true) : MvPolynomial SchwingerVar ℝ) =
          MvPolynomial.X (0, false) * MvPolynomial.X (1, true) -
            MvPolynomial.X (0, true) * MvPolynomial.X (1, false) := by ring
      have h2 : (MvPolynomial.X ((0 : Fin 3), true) * MvPolynomial.X (2, false) -
            MvPolynomial.X (0, false) * MvPolynomial.X (2, true) : MvPolynomial SchwingerVar ℝ) =
          MvPolynomial.X (2, false) * MvPolynomial.X (0, true) -
            MvPolynomial.X (2, true) * MvPolynomial.X (0, false) := by ring
      have h3 : (MvPolynomial.X ((2 : Fin 3), true) * MvPolynomial.X (1, false) -
            MvPolynomial.X (2, false) * MvPolynomial.X (1, true) : MvPolynomial SchwingerVar ℝ) =
          MvPolynomial.X (1, false) * MvPolynomial.X (2, true) -
            MvPolynomial.X (1, true) * MvPolynomial.X (2, false) := by ring
      rw [h1, h2, h3,
        hneg_pow (MvPolynomial.X (0, true) * MvPolynomial.X (1, false)),
        hneg_pow (MvPolynomial.X (2, true) * MvPolynomial.X (0, false)),
        hneg_pow (MvPolynomial.X (1, true) * MvPolynomial.X (2, false))]
      have hexp : (ℓ₁ + ℓ₂ - ℓ₃) + (ℓ₁ + ℓ₃ - ℓ₂) + (ℓ₂ + ℓ₃ - ℓ₁) = ℓ₁ + ℓ₂ + ℓ₃ := by omega
      have hmul : (MvPolynomial.C ((-1 : ℝ) ^ (ℓ₁ + ℓ₂ - ℓ₃)) *
            MvPolynomial.C ((-1 : ℝ) ^ (ℓ₁ + ℓ₃ - ℓ₂)) *
            MvPolynomial.C ((-1 : ℝ) ^ (ℓ₂ + ℓ₃ - ℓ₁)) : MvPolynomial SchwingerVar ℝ) =
          MvPolynomial.C ((-1 : ℝ) ^ (ℓ₁ + ℓ₂ + ℓ₃)) := by
        rw [← map_mul, ← map_mul, ← pow_add, ← pow_add, hexp]
      rw [← map_pow, ← hmul, show ℓ₃ + ℓ₁ - ℓ₂ = ℓ₁ + ℓ₃ - ℓ₂ by omega]; ring
    have hmap : (schwingerMon ((ℓ₂ : ℤ) + m₂).toNat ((ℓ₂ : ℤ) - m₂).toNat
          ((ℓ₁ : ℤ) + m₁).toNat ((ℓ₁ : ℤ) - m₁).toNat
          ((ℓ₃ : ℤ) + m₃).toNat ((ℓ₃ : ℤ) - m₃).toNat).mapDomain e =
        schwingerMon ((ℓ₁ : ℤ) + m₁).toNat ((ℓ₁ : ℤ) - m₁).toNat
          ((ℓ₂ : ℤ) + m₂).toNat ((ℓ₂ : ℤ) - m₂).toNat
          ((ℓ₃ : ℤ) + m₃).toNat ((ℓ₃ : ℤ) - m₃).toNat := by
      ext ⟨i, b⟩
      rw [Finsupp.mapDomain_equiv_apply]
      fin_cases i <;> cases b <;> rfl
    have hc := congr_arg (fun p : MvPolynomial SchwingerVar ℝ ↦
      p.coeff (schwingerMon ((ℓ₁ : ℤ) + m₁).toNat
        ((ℓ₁ : ℤ) - m₁).toNat ((ℓ₂ : ℤ) + m₂).toNat ((ℓ₂ : ℤ) - m₂).toNat
        ((ℓ₃ : ℤ) + m₃).toNat ((ℓ₃ : ℤ) - m₃).toNat)) hpoly
    rw [← hmap, MvPolynomial.coeff_rename_mapDomain e e.injective, hmap,
      MvPolynomial.coeff_C_mul] at hc
    have hsq : (-1 : ℝ) ^ (ℓ₁ + ℓ₂ + ℓ₃) * (-1 : ℝ) ^ (ℓ₁ + ℓ₂ + ℓ₃) = 1 := by
      rw [← mul_pow]; norm_num
    rw [hnorm, hc]
    linear_combination -wignerNorm ℓ₂ ℓ₁ ℓ₃ m₂ m₁ m₃ *
      (schwingerPoly ℓ₁ ℓ₂ ℓ₃).coeff (schwingerMon ((ℓ₁ : ℤ) + m₁).toNat
        ((ℓ₁ : ℤ) - m₁).toNat ((ℓ₂ : ℤ) + m₂).toNat ((ℓ₂ : ℤ) - m₂).toNat
        ((ℓ₃ : ℤ) + m₃).toNat ((ℓ₃ : ℤ) - m₃).toNat) * hsq
  · have hsel' : ¬ (IsTriangleTriple ℓ₂ ℓ₁ ℓ₃ ∧ |m₂| ≤ (ℓ₂ : ℤ) ∧ |m₁| ≤ (ℓ₁ : ℤ) ∧
        |m₃| ≤ (ℓ₃ : ℤ) ∧ m₂ + m₁ + m₃ = 0) := fun ⟨h1, h2, h3, h4, h5⟩ ↦
      hsel ⟨h1.swap12, h3, h2, h4, by linarith⟩
    rw [wigner3j_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsel,
      wigner3j_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsel', mul_zero]

/-- Odd-permutation phase under swapping columns $2$ and $3$ of `wigner3j` (NIST DLMF 34.3.9). -/
theorem wigner3j_swap23 (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ =
      (-1 : ℝ) ^ (ℓ₁ + ℓ₂ + ℓ₃) * wigner3j ℓ₁ ℓ₃ ℓ₂ m₁ m₃ m₂ := by
  rw [wigner3j_rotate, wigner3j_swap12, wigner3j_rotate_right ℓ₃ ℓ₂ ℓ₁,
    show ℓ₂ + ℓ₃ + ℓ₁ = ℓ₁ + ℓ₂ + ℓ₃ by omega]

/-- Odd-permutation phase under swapping columns $1$ and $3$ of `wigner3j` (NIST DLMF 34.3.9). -/
theorem wigner3j_swap13 (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ =
      (-1 : ℝ) ^ (ℓ₁ + ℓ₂ + ℓ₃) * wigner3j ℓ₃ ℓ₂ ℓ₁ m₃ m₂ m₁ := by
  rw [wigner3j_rotate_right, wigner3j_swap12, wigner3j_rotate ℓ₁ ℓ₃ ℓ₂,
    show ℓ₃ + ℓ₁ + ℓ₂ = ℓ₁ + ℓ₂ + ℓ₃ by omega]

/-- Magnetic sign-reversal symmetry of Wigner $3j$ symbols (NIST DLMF 34.3.10). -/
theorem wigner3j_neg (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ (-m₁) (-m₂) (-m₃) =
      (-1 : ℝ) ^ (ℓ₁ + ℓ₂ + ℓ₃) * wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ := by
  by_cases hsel : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ∧ |m₁| ≤ (ℓ₁ : ℤ) ∧ |m₂| ≤ (ℓ₂ : ℤ) ∧
      |m₃| ≤ (ℓ₃ : ℤ) ∧ m₁ + m₂ + m₃ = 0
  · rcases hsel with ⟨hΔ, hm₁, hm₂, hm₃, hsum⟩
    have htri := isTriangleTriple_iff_le_add.mp hΔ
    rw [wigner3j_eq_wignerNorm_mul_coeff hΔ (by rwa [abs_neg]) (by rwa [abs_neg])
        (by rwa [abs_neg]) (by linarith),
      wigner3j_eq_wignerNorm_mul_coeff hΔ hm₁ hm₂ hm₃ hsum]
    have hsub_eq (ℓ : ℕ) (m : ℤ) : ((ℓ : ℤ) + -m).toNat = ((ℓ : ℤ) - m).toNat ∧
        ((ℓ : ℤ) - -m).toNat = ((ℓ : ℤ) + m).toNat := ⟨by ring_nf, by ring_nf⟩
    have hnorm : wignerNorm ℓ₁ ℓ₂ ℓ₃ (-m₁) (-m₂) (-m₃) = wignerNorm ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ := by
      dsimp only [wignerNorm]
      rw [(hsub_eq ℓ₁ m₁).1, (hsub_eq ℓ₁ m₁).2, (hsub_eq ℓ₂ m₂).1, (hsub_eq ℓ₂ m₂).2,
        (hsub_eq ℓ₃ m₃).1, (hsub_eq ℓ₃ m₃).2]
      congr 1; congr 1; push_cast; ring
    let flipBool : Bool ≃ Bool :=
      { toFun := Bool.not, invFun := Bool.not,
        left_inv := Bool.not_not, right_inv := Bool.not_not }
    let e : SchwingerVar ≃ SchwingerVar := Equiv.prodCongr (Equiv.refl (Fin 3)) flipBool
    have hneg_pow (A B : MvPolynomial SchwingerVar ℝ) (k : ℕ) :
        (B - A) ^ k = MvPolynomial.C ((-1 : ℝ) ^ k) * (A - B) ^ k := by
      rw [show B - A = MvPolynomial.C (-1 : ℝ) * (A - B) by simp, mul_pow, ← map_pow]
    have hpoly : MvPolynomial.rename e (schwingerPoly ℓ₁ ℓ₂ ℓ₃) =
        MvPolynomial.C ((-1 : ℝ) ^ (ℓ₁ + ℓ₂ + ℓ₃)) * schwingerPoly ℓ₁ ℓ₂ ℓ₃ := by
      simp only [schwingerPoly, map_mul, map_pow, map_sub, MvPolynomial.rename_X, e, flipBool,
        Equiv.prodCongr_apply, Equiv.coe_refl]
      change (MvPolynomial.X (0, false) * MvPolynomial.X (1, true) -
          MvPolynomial.X (0, true) * MvPolynomial.X (1, false)) ^ (ℓ₁ + ℓ₂ - ℓ₃) *
        (MvPolynomial.X (1, false) * MvPolynomial.X (2, true) -
          MvPolynomial.X (1, true) * MvPolynomial.X (2, false)) ^ (ℓ₂ + ℓ₃ - ℓ₁) *
        (MvPolynomial.X (2, false) * MvPolynomial.X (0, true) -
          MvPolynomial.X (2, true) * MvPolynomial.X (0, false)) ^ (ℓ₃ + ℓ₁ - ℓ₂) = _
      rw [hneg_pow (MvPolynomial.X (0, true) * MvPolynomial.X (1, false)),
        hneg_pow (MvPolynomial.X (1, true) * MvPolynomial.X (2, false)),
        hneg_pow (MvPolynomial.X (2, true) * MvPolynomial.X (0, false))]
      have hexp : (ℓ₁ + ℓ₂ - ℓ₃) + (ℓ₂ + ℓ₃ - ℓ₁) + (ℓ₃ + ℓ₁ - ℓ₂) = ℓ₁ + ℓ₂ + ℓ₃ := by omega
      have hmul : (MvPolynomial.C ((-1 : ℝ) ^ (ℓ₁ + ℓ₂ - ℓ₃)) *
            MvPolynomial.C ((-1 : ℝ) ^ (ℓ₂ + ℓ₃ - ℓ₁)) *
            MvPolynomial.C ((-1 : ℝ) ^ (ℓ₃ + ℓ₁ - ℓ₂)) : MvPolynomial SchwingerVar ℝ) =
          MvPolynomial.C ((-1 : ℝ) ^ (ℓ₁ + ℓ₂ + ℓ₃)) := by
        rw [← map_mul, ← map_mul, ← pow_add, ← pow_add, hexp]
      rw [← map_pow, ← hmul]; ring
    have hmap : (schwingerMon ((ℓ₁ : ℤ) + m₁).toNat ((ℓ₁ : ℤ) - m₁).toNat
          ((ℓ₂ : ℤ) + m₂).toNat ((ℓ₂ : ℤ) - m₂).toNat
          ((ℓ₃ : ℤ) + m₃).toNat ((ℓ₃ : ℤ) - m₃).toNat).mapDomain e =
        schwingerMon ((ℓ₁ : ℤ) + -m₁).toNat ((ℓ₁ : ℤ) - -m₁).toNat
          ((ℓ₂ : ℤ) + -m₂).toNat ((ℓ₂ : ℤ) - -m₂).toNat
          ((ℓ₃ : ℤ) + -m₃).toNat ((ℓ₃ : ℤ) - -m₃).toNat := by
      rw [(hsub_eq ℓ₁ m₁).1, (hsub_eq ℓ₁ m₁).2, (hsub_eq ℓ₂ m₂).1, (hsub_eq ℓ₂ m₂).2,
        (hsub_eq ℓ₃ m₃).1, (hsub_eq ℓ₃ m₃).2]
      ext ⟨i, b⟩
      rw [Finsupp.mapDomain_equiv_apply]
      fin_cases i <;> cases b <;> rfl
    have hc := congr_arg (fun p : MvPolynomial SchwingerVar ℝ ↦
      p.coeff (schwingerMon ((ℓ₁ : ℤ) + -m₁).toNat
        ((ℓ₁ : ℤ) - -m₁).toNat ((ℓ₂ : ℤ) + -m₂).toNat ((ℓ₂ : ℤ) - -m₂).toNat
        ((ℓ₃ : ℤ) + -m₃).toNat ((ℓ₃ : ℤ) - -m₃).toNat)) hpoly
    rw [← hmap, MvPolynomial.coeff_rename_mapDomain e e.injective, hmap,
      MvPolynomial.coeff_C_mul] at hc
    have hsq : (-1 : ℝ) ^ (ℓ₁ + ℓ₂ + ℓ₃) * (-1 : ℝ) ^ (ℓ₁ + ℓ₂ + ℓ₃) = 1 := by
      rw [← mul_pow]; norm_num
    rw [hnorm, hc]
    linear_combination -wignerNorm ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ *
      (schwingerPoly ℓ₁ ℓ₂ ℓ₃).coeff (schwingerMon ((ℓ₁ : ℤ) + -m₁).toNat
        ((ℓ₁ : ℤ) - -m₁).toNat ((ℓ₂ : ℤ) + -m₂).toNat ((ℓ₂ : ℤ) - -m₂).toNat
        ((ℓ₃ : ℤ) + -m₃).toNat ((ℓ₃ : ℤ) - -m₃).toNat) * hsq
  · have hsel' : ¬ (IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ∧ |-m₁| ≤ (ℓ₁ : ℤ) ∧ |-m₂| ≤ (ℓ₂ : ℤ) ∧
        |-m₃| ≤ (ℓ₃ : ℤ) ∧ -m₁ + -m₂ + -m₃ = 0) := fun ⟨h1, h2, h3, h4, h5⟩ ↦
      hsel ⟨h1, by rwa [abs_neg] at h2, by rwa [abs_neg] at h3, by rwa [abs_neg] at h4,
        by linarith⟩
    rw [wigner3j_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsel',
      wigner3j_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsel, mul_zero]

/-- Parity selection rule: `wigner3j ℓ₁ ℓ₂ ℓ₃ 0 0 0 = 0` whenever `ℓ₁ + ℓ₂ + ℓ₃` is odd. -/
theorem wigner3j_zero_of_odd {ℓ₁ ℓ₂ ℓ₃ : ℕ} (hodd : Odd (ℓ₁ + ℓ₂ + ℓ₃)) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ 0 0 0 = 0 := by
  have h := wigner3j_neg ℓ₁ ℓ₂ ℓ₃ 0 0 0
  rw [neg_zero, hodd.neg_one_pow, neg_one_mul] at h
  linarith

-- ## Section 5: su(2) ladder recurrences, corner evaluation, and uniqueness

/-- Angular raising ladder coefficient $\sqrt{(\ell - m)(\ell + m + 1)}$. -/
def ladderRaiseCoeff (ℓ : ℕ) (m : ℤ) : ℝ :=
  Real.sqrt (((ℓ : ℝ) - (m : ℝ)) * ((ℓ : ℝ) + (m : ℝ) + 1))

/-- Angular lowering ladder coefficient $\sqrt{(\ell + m)(\ell - m + 1)}$. -/
def ladderLowerCoeff (ℓ : ℕ) (m : ℤ) : ℝ :=
  Real.sqrt (((ℓ : ℝ) + (m : ℝ)) * ((ℓ : ℝ) - (m : ℝ) + 1))

@[simp] lemma ladderRaiseCoeff_def (ℓ : ℕ) (m : ℤ) :
    ladderRaiseCoeff ℓ m = Real.sqrt (((ℓ : ℝ) - (m : ℝ)) * ((ℓ : ℝ) + (m : ℝ) + 1)) := rfl

@[simp] lemma ladderLowerCoeff_def (ℓ : ℕ) (m : ℤ) :
    ladderLowerCoeff ℓ m = Real.sqrt (((ℓ : ℝ) + (m : ℝ)) * ((ℓ : ℝ) - (m : ℝ) + 1)) := rfl

lemma ladderRaiseCoeff_neg (ℓ : ℕ) (m : ℤ) :
    ladderRaiseCoeff ℓ (-m) = ladderLowerCoeff ℓ m := by
  dsimp [ladderRaiseCoeff, ladderLowerCoeff]; push_cast; congr 1; ring

lemma ladderRaiseCoeff_self (ℓ : ℕ) : ladderRaiseCoeff ℓ (ℓ : ℤ) = 0 := by
  dsimp [ladderRaiseCoeff]; simp

lemma ladderRaiseCoeff_pos {ℓ : ℕ} {m : ℤ} (hm1 : -(ℓ : ℤ) ≤ m) (hm2 : m < (ℓ : ℤ)) :
    0 < ladderRaiseCoeff ℓ m := by
  dsimp [ladderRaiseCoeff]
  refine Real.sqrt_pos.mpr (mul_pos ?_ ?_)
  · have : (m : ℝ) < (ℓ : ℝ) := by exact_mod_cast hm2
    linarith
  · have : -(ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith

lemma ladderLowerCoeff_pos {ℓ : ℕ} {m : ℤ} (hm1 : -(ℓ : ℤ) < m) (hm2 : m ≤ (ℓ : ℤ)) :
    0 < ladderLowerCoeff ℓ m := by
  rw [← ladderRaiseCoeff_neg]
  exact ladderRaiseCoeff_pos (by omega) (by omega)

private noncomputable def schwingerRaiseDeriv :
    Derivation ℝ (MvPolynomial SchwingerVar ℝ) (MvPolynomial SchwingerVar ℝ) :=
  (MvPolynomial.X ((0 : Fin 3), false) : MvPolynomial SchwingerVar ℝ) •
      MvPolynomial.pderiv (0, true) +
    (MvPolynomial.X (1, false) : MvPolynomial SchwingerVar ℝ) • MvPolynomial.pderiv (1, true) +
    (MvPolynomial.X (2, false) : MvPolynomial SchwingerVar ℝ) • MvPolynomial.pderiv (2, true)

private lemma schwingerRaiseDeriv_apply (P : MvPolynomial SchwingerVar ℝ) :
    schwingerRaiseDeriv P =
      MvPolynomial.X ((0 : Fin 3), false) * MvPolynomial.pderiv (0, true) P +
        MvPolynomial.X (1, false) * MvPolynomial.pderiv (1, true) P +
        MvPolynomial.X (2, false) * MvPolynomial.pderiv (2, true) P := by
  simp [schwingerRaiseDeriv]

private lemma schwingerRaiseDeriv_det (i j : Fin 3) :
    schwingerRaiseDeriv (MvPolynomial.X (i, true) * MvPolynomial.X (j, false) -
      MvPolynomial.X (i, false) * MvPolynomial.X (j, true)) = 0 := by
  fin_cases i <;> fin_cases j <;> simp [schwingerRaiseDeriv_apply] <;> ring

private lemma schwingerRaiseDeriv_schwingerPoly (ℓ₁ ℓ₂ ℓ₃ : ℕ) :
    schwingerRaiseDeriv (schwingerPoly ℓ₁ ℓ₂ ℓ₃) = 0 := by
  dsimp only [schwingerPoly]
  rw [Derivation.leibniz, Derivation.leibniz,
    Derivation.leibniz_pow, schwingerRaiseDeriv_det,
    Derivation.leibniz_pow, schwingerRaiseDeriv_det,
    Derivation.leibniz_pow, schwingerRaiseDeriv_det]
  simp

private lemma coeff_X_false_mul_pderiv_true (i : Fin 3) (P : MvPolynomial SchwingerVar ℝ)
    (d : SchwingerVar →₀ ℕ) :
    (MvPolynomial.X (i, false) * MvPolynomial.pderiv (i, true) P).coeff d =
      if d (i, false) = 0 then 0
      else P.coeff (d - Finsupp.single (i, false) 1 + Finsupp.single (i, true) 1) *
        ((d (i, true) : ℝ) + 1) := by
  classical
  rw [MvPolynomial.coeff_X_mul']
  simp only [Finsupp.mem_support_iff, ne_eq]
  by_cases h0 : d (i, false) = 0
  · simp [h0]
  · simp only [h0, not_false_eq_true, ↓reduceIte, MvPolynomial.coeff_pderiv]
    have htrue : (d - Finsupp.single (i, false) 1 : SchwingerVar →₀ ℕ) (i, true) = d (i, true) := by
      simp
    rw [htrue]

private lemma wignerNorm_shift_step {a b : ℕ} (hb : 0 < b) (C : ℝ) :
    ((a : ℝ) + 1) * Real.sqrt (((a.factorial * b.factorial : ℕ) : ℝ) * C) =
      Real.sqrt (((a : ℝ) + 1) * (b : ℝ)) *
        Real.sqrt ((((a + 1).factorial * (b - 1).factorial : ℕ) : ℝ) * C) := by
  have ha1 : 0 ≤ (a : ℝ) + 1 := by positivity
  have hb_eq : (b.factorial : ℝ) = (b : ℝ) * ((b - 1).factorial : ℝ) := by
    cases b with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  have ha_eq : ((a + 1).factorial : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h1 : ((a : ℝ) + 1) * Real.sqrt (((a.factorial * b.factorial : ℕ) : ℝ) * C) =
      Real.sqrt (((a : ℝ) + 1) ^ 2 * (((a.factorial * b.factorial : ℕ) : ℝ) * C)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha1]
  rw [h1, ← Real.sqrt_mul (by positivity)]
  congr 1; push_cast; rw [hb_eq, ha_eq]; ring

private lemma schwinger_raise_term_first {ℓ₁ ℓ₂ ℓ₃ : ℕ} (hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃)
    {m₁ m₂ m₃ : ℤ} (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) (hm₃ : |m₃| ≤ (ℓ₃ : ℤ))
    (hsum : m₁ + m₂ + m₃ = -1) :
    let a₁ := ((ℓ₁ : ℤ) + m₁).toNat; let b₁ := ((ℓ₁ : ℤ) - m₁).toNat
    let a₂ := ((ℓ₂ : ℤ) + m₂).toNat; let b₂ := ((ℓ₂ : ℤ) - m₂).toNat
    let a₃ := ((ℓ₃ : ℤ) + m₃).toNat; let b₃ := ((ℓ₃ : ℤ) - m₃).toNat
    let d := schwingerMon a₁ b₁ a₂ b₂ a₃ b₃
    let D : ℝ := (((ℓ₁ + ℓ₂ + ℓ₃ + 1).factorial * (ℓ₁ + ℓ₂ - ℓ₃).factorial *
      (ℓ₁ + ℓ₃ - ℓ₂).factorial * (ℓ₂ + ℓ₃ - ℓ₁).factorial : ℕ) : ℝ)
    Real.sqrt (((a₁.factorial * b₁.factorial * a₂.factorial * b₂.factorial *
        a₃.factorial * b₃.factorial : ℕ) : ℝ) / D) *
      (if b₁ = 0 then 0
        else (schwingerPoly ℓ₁ ℓ₂ ℓ₃).coeff
          (d - Finsupp.single (0, false) 1 + Finsupp.single (0, true) 1) * ((a₁ : ℝ) + 1)) =
      ladderRaiseCoeff ℓ₁ m₁ * wigner3j ℓ₁ ℓ₂ ℓ₃ (m₁ + 1) m₂ m₃ := by
  have hm₁' := abs_le.mp hm₁
  intro a₁ b₁ a₂ b₂ a₃ b₃ d D
  rcases eq_or_lt_of_le hm₁'.2 with rfl | hlt
  · have hb0 : b₁ = 0 := by dsimp [b₁]; omega
    rw [hb0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_zero, ladderRaiseCoeff_self, zero_mul]
  · have hb_pos : 0 < b₁ := by dsimp [b₁]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb_pos.ne']
    have hmon : d - Finsupp.single (0, false) 1 + Finsupp.single (0, true) 1 =
        schwingerMon ((ℓ₁ : ℤ) + (m₁ + 1)).toNat ((ℓ₁ : ℤ) - (m₁ + 1)).toNat a₂ b₂ a₃ b₃ := by
      ext ⟨i, b⟩
      fin_cases i <;> cases b <;> simp [d, schwingerMon_apply, a₁, b₁] <;> omega
    rw [hmon, wigner3j_eq_wignerNorm_mul_coeff hΔ (abs_le.mpr ⟨by omega, by omega⟩)
      hm₂ hm₃ (by linarith)]
    have ha1_cast : (a₁ : ℝ) + 1 = (ℓ₁ : ℝ) + (m₁ : ℝ) + 1 := by
      have : (a₁ : ℤ) = (ℓ₁ : ℤ) + m₁ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast congr_arg (· + 1) this
    have hb1_cast : (b₁ : ℝ) = (ℓ₁ : ℝ) - (m₁ : ℝ) := by
      have : (b₁ : ℤ) = (ℓ₁ : ℤ) - m₁ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hstep := wignerNorm_shift_step (a := a₁) (b := b₁) hb_pos
      (((a₂.factorial * b₂.factorial * a₃.factorial * b₃.factorial : ℕ) : ℝ) / D)
    have hN₀_eq : Real.sqrt (((a₁.factorial * b₁.factorial * a₂.factorial * b₂.factorial *
          a₃.factorial * b₃.factorial : ℕ) : ℝ) / D) =
        Real.sqrt (((a₁.factorial * b₁.factorial : ℕ) : ℝ) *
          (((a₂.factorial * b₂.factorial * a₃.factorial * b₃.factorial : ℕ) : ℝ) / D)) := by
      congr 1; push_cast; ring
    have hWN_eq : wignerNorm ℓ₁ ℓ₂ ℓ₃ (m₁ + 1) m₂ m₃ =
        Real.sqrt ((((a₁ + 1).factorial * (b₁ - 1).factorial : ℕ) : ℝ) *
          (((a₂.factorial * b₂.factorial * a₃.factorial * b₃.factorial : ℕ) : ℝ) / D)) := by
      dsimp [wignerNorm, D]
      rw [show ((ℓ₁ : ℤ) + (m₁ + 1)).toNat = a₁ + 1 by dsimp [a₁]; omega,
        show ((ℓ₁ : ℤ) - (m₁ + 1)).toNat = b₁ - 1 by dsimp [b₁]; omega]
      congr 1; push_cast; ring
    have hLC_eq : Real.sqrt (((a₁ : ℝ) + 1) * (b₁ : ℝ)) = ladderRaiseCoeff ℓ₁ m₁ := by
      dsimp [ladderRaiseCoeff]; rw [ha1_cast, hb1_cast, mul_comm]
    rw [hN₀_eq, hWN_eq]
    linear_combination (schwingerPoly ℓ₁ ℓ₂ ℓ₃).coeff (schwingerMon ((ℓ₁ : ℤ) + (m₁ + 1)).toNat
      ((ℓ₁ : ℤ) - (m₁ + 1)).toNat a₂ b₂ a₃ b₃) * (hstep.trans (by rw [hLC_eq]))

/-- Raising $\mathfrak{su}(2)$ three-term recurrence for Wigner $3j$ symbols when
$m_1 + m_2 + m_3 = -1$. -/
theorem wigner3j_raising {ℓ₁ ℓ₂ ℓ₃ : ℕ} {m₁ m₂ m₃ : ℤ}
    (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) (hm₃ : |m₃| ≤ (ℓ₃ : ℤ))
    (hsum : m₁ + m₂ + m₃ = -1) :
    ladderRaiseCoeff ℓ₁ m₁ * wigner3j ℓ₁ ℓ₂ ℓ₃ (m₁ + 1) m₂ m₃ +
      ladderRaiseCoeff ℓ₂ m₂ * wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ (m₂ + 1) m₃ +
      ladderRaiseCoeff ℓ₃ m₃ * wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ (m₃ + 1) = 0 := by
  by_cases hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃
  · set a₁ := ((ℓ₁ : ℤ) + m₁).toNat; set b₁ := ((ℓ₁ : ℤ) - m₁).toNat
    set a₂ := ((ℓ₂ : ℤ) + m₂).toNat; set b₂ := ((ℓ₂ : ℤ) - m₂).toNat
    set a₃ := ((ℓ₃ : ℤ) + m₃).toNat; set b₃ := ((ℓ₃ : ℤ) - m₃).toNat
    set d := schwingerMon a₁ b₁ a₂ b₂ a₃ b₃
    set D : ℝ := (((ℓ₁ + ℓ₂ + ℓ₃ + 1).factorial * (ℓ₁ + ℓ₂ - ℓ₃).factorial *
      (ℓ₁ + ℓ₃ - ℓ₂).factorial * (ℓ₂ + ℓ₃ - ℓ₁).factorial : ℕ) : ℝ)
    set N₀ : ℝ := Real.sqrt (((a₁.factorial * b₁.factorial * a₂.factorial * b₂.factorial *
      a₃.factorial * b₃.factorial : ℕ) : ℝ) / D)
    have hder := congr_arg (fun q : MvPolynomial SchwingerVar ℝ ↦ q.coeff d)
      (schwingerRaiseDeriv_schwingerPoly ℓ₁ ℓ₂ ℓ₃)
    have hc_add (p q : MvPolynomial SchwingerVar ℝ) :
        (p + q).coeff d = p.coeff d + q.coeff d := by simp
    rw [schwingerRaiseDeriv_apply, hc_add, hc_add,
      coeff_X_false_mul_pderiv_true, coeff_X_false_mul_pderiv_true,
      coeff_X_false_mul_pderiv_true] at hder
    change _ = (0 : ℝ) at hder
    have hd0 : d (0, false) = b₁ ∧ d (0, true) = a₁ ∧
        d (1, false) = b₂ ∧ d (1, true) = a₂ ∧
        d (2, false) = b₃ ∧ d (2, true) = a₃ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hd0.1, hd0.2.1, hd0.2.2.1, hd0.2.2.2.1, hd0.2.2.2.2.1, hd0.2.2.2.2.2] at hder
    have hterm1 := schwinger_raise_term_first hΔ hm₁ hm₂ hm₃ hsum
    have hterm2 : N₀ * (if b₂ = 0 then 0
        else (schwingerPoly ℓ₁ ℓ₂ ℓ₃).coeff
          (d - Finsupp.single (1, false) 1 + Finsupp.single (1, true) 1) * ((a₂ : ℝ) + 1)) =
        ladderRaiseCoeff ℓ₂ m₂ * wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ (m₂ + 1) m₃ := by
      have ht := schwinger_raise_term_first hΔ.rotate_left hm₂ hm₃ hm₁ (by linarith)
      dsimp only at ht
      let rot : Fin 3 ≃ Fin 3 :=
        { toFun := fun | 0 => 2 | 1 => 0 | 2 => 1
          invFun := fun | 0 => 1 | 1 => 2 | 2 => 0
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun i ↦ by fin_cases i <;> rfl }
      let e : SchwingerVar ≃ SchwingerVar := Equiv.prodCongr rot (Equiv.refl Bool)
      have hpoly : MvPolynomial.rename e (schwingerPoly ℓ₁ ℓ₂ ℓ₃) = schwingerPoly ℓ₂ ℓ₃ ℓ₁ := by
        simp only [schwingerPoly, map_mul, map_pow, map_sub, MvPolynomial.rename_X, e, rot,
          Equiv.prodCongr_apply, Equiv.coe_refl,
          show ℓ₃ + ℓ₁ - ℓ₂ = ℓ₁ + ℓ₃ - ℓ₂ by omega,
          show ℓ₁ + ℓ₂ - ℓ₃ = ℓ₂ + ℓ₁ - ℓ₃ by omega]
        dsimp only [Prod.map, Equiv.coe_fn_mk, id]; ring
      have hN₀ : Real.sqrt (((a₂.factorial * b₂.factorial * a₃.factorial * b₃.factorial *
            a₁.factorial * b₁.factorial : ℕ) : ℝ) /
          (((ℓ₂ + ℓ₃ + ℓ₁ + 1).factorial * (ℓ₂ + ℓ₃ - ℓ₁).factorial *
            (ℓ₂ + ℓ₁ - ℓ₃).factorial * (ℓ₃ + ℓ₁ - ℓ₂).factorial : ℕ) : ℝ)) = N₀ := by
        dsimp [N₀, D]; congr 1; congr 1
        · push_cast; ring
        · simp only [show ℓ₂ + ℓ₃ + ℓ₁ = ℓ₁ + ℓ₂ + ℓ₃ by omega,
            show ℓ₂ + ℓ₁ - ℓ₃ = ℓ₁ + ℓ₂ - ℓ₃ by omega,
            show ℓ₃ + ℓ₁ - ℓ₂ = ℓ₁ + ℓ₃ - ℓ₂ by omega]
          push_cast; ring
      have hcoeff (hb : b₂ ≠ 0) : (schwingerPoly ℓ₂ ℓ₃ ℓ₁).coeff
            (schwingerMon a₂ b₂ a₃ b₃ a₁ b₁ - Finsupp.single (0, false) 1 +
              Finsupp.single (0, true) 1) =
          (schwingerPoly ℓ₁ ℓ₂ ℓ₃).coeff
            (d - Finsupp.single (1, false) 1 + Finsupp.single (1, true) 1) := by
        have hmap : (d - Finsupp.single (1, false) 1 + Finsupp.single (1, true) 1).mapDomain e =
            schwingerMon a₂ b₂ a₃ b₃ a₁ b₁ - Finsupp.single (0, false) 1 +
              Finsupp.single (0, true) 1 := by
          ext ⟨i, b⟩; rw [Finsupp.mapDomain_equiv_apply]
          fin_cases i <;> cases b <;> simp [e, rot, d, schwingerMon_apply]
        rw [← hpoly, ← hmap, MvPolynomial.coeff_rename_mapDomain e e.injective]
      rw [wigner3j_rotate ℓ₁ ℓ₂ ℓ₃ m₁ (m₂ + 1) m₃, ← ht, ← hN₀]
      change _ = _ * if b₂ = 0 then 0 else
        (schwingerPoly ℓ₂ ℓ₃ ℓ₁).coeff
          (schwingerMon a₂ b₂ a₃ b₃ a₁ b₁ - Finsupp.single (0, false) 1 +
            Finsupp.single (0, true) 1) * ((a₂ : ℝ) + 1)
      by_cases hb : b₂ = 0
      · simp [hb]
      · simp only [hb, ↓reduceIte]; rw [hcoeff hb]
    have hterm3 : N₀ * (if b₃ = 0 then 0
        else (schwingerPoly ℓ₁ ℓ₂ ℓ₃).coeff
          (d - Finsupp.single (2, false) 1 + Finsupp.single (2, true) 1) * ((a₃ : ℝ) + 1)) =
        ladderRaiseCoeff ℓ₃ m₃ * wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ (m₃ + 1) := by
      have ht := schwinger_raise_term_first hΔ.rotate_right hm₃ hm₁ hm₂ (by linarith)
      dsimp only at ht
      let rot : Fin 3 ≃ Fin 3 :=
        { toFun := fun | 0 => 1 | 1 => 2 | 2 => 0
          invFun := fun | 0 => 2 | 1 => 0 | 2 => 1
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun i ↦ by fin_cases i <;> rfl }
      let e : SchwingerVar ≃ SchwingerVar := Equiv.prodCongr rot (Equiv.refl Bool)
      have hpoly : MvPolynomial.rename e (schwingerPoly ℓ₁ ℓ₂ ℓ₃) = schwingerPoly ℓ₃ ℓ₁ ℓ₂ := by
        simp only [schwingerPoly, map_mul, map_pow, map_sub, MvPolynomial.rename_X, e, rot,
          Equiv.prodCongr_apply, Equiv.coe_refl,
          show ℓ₃ + ℓ₁ - ℓ₂ = ℓ₁ + ℓ₃ - ℓ₂ by omega,
          show ℓ₂ + ℓ₃ - ℓ₁ = ℓ₃ + ℓ₂ - ℓ₁ by omega]
        dsimp only [Prod.map, Equiv.coe_fn_mk, id]; ring
      have hN₀ : Real.sqrt (((a₃.factorial * b₃.factorial * a₁.factorial * b₁.factorial *
            a₂.factorial * b₂.factorial : ℕ) : ℝ) /
          (((ℓ₃ + ℓ₁ + ℓ₂ + 1).factorial * (ℓ₃ + ℓ₁ - ℓ₂).factorial *
            (ℓ₃ + ℓ₂ - ℓ₁).factorial * (ℓ₁ + ℓ₂ - ℓ₃).factorial : ℕ) : ℝ)) = N₀ := by
        dsimp [N₀, D]; congr 1; congr 1
        · push_cast; ring
        · simp only [show ℓ₃ + ℓ₁ + ℓ₂ = ℓ₁ + ℓ₂ + ℓ₃ by omega,
            show ℓ₃ + ℓ₁ - ℓ₂ = ℓ₁ + ℓ₃ - ℓ₂ by omega,
            show ℓ₃ + ℓ₂ - ℓ₁ = ℓ₂ + ℓ₃ - ℓ₁ by omega]
          push_cast; ring
      have hcoeff (hb : b₃ ≠ 0) : (schwingerPoly ℓ₃ ℓ₁ ℓ₂).coeff
            (schwingerMon a₃ b₃ a₁ b₁ a₂ b₂ - Finsupp.single (0, false) 1 +
              Finsupp.single (0, true) 1) =
          (schwingerPoly ℓ₁ ℓ₂ ℓ₃).coeff
            (d - Finsupp.single (2, false) 1 + Finsupp.single (2, true) 1) := by
        have hmap : (d - Finsupp.single (2, false) 1 + Finsupp.single (2, true) 1).mapDomain e =
            schwingerMon a₃ b₃ a₁ b₁ a₂ b₂ - Finsupp.single (0, false) 1 +
              Finsupp.single (0, true) 1 := by
          ext ⟨i, b⟩; rw [Finsupp.mapDomain_equiv_apply]
          fin_cases i <;> cases b <;> simp [e, rot, d, schwingerMon_apply]
        rw [← hpoly, ← hmap, MvPolynomial.coeff_rename_mapDomain e e.injective]
      rw [wigner3j_rotate_right ℓ₁ ℓ₂ ℓ₃ m₁ m₂ (m₃ + 1), ← ht, ← hN₀]
      change _ = _ * if b₃ = 0 then 0 else
        (schwingerPoly ℓ₃ ℓ₁ ℓ₂).coeff
          (schwingerMon a₃ b₃ a₁ b₁ a₂ b₂ - Finsupp.single (0, false) 1 +
            Finsupp.single (0, true) 1) * ((a₃ : ℝ) + 1)
      by_cases hb : b₃ = 0
      · simp [hb]
      · simp only [hb, ↓reduceIte]; rw [hcoeff hb]
    dsimp only at hterm1
    linear_combination N₀ * hder - hterm1 - hterm2 - hterm3
  · simp [hΔ]

/-- Lowering $\mathfrak{su}(2)$ three-term recurrence for Wigner $3j$ symbols when
$m_1 + m_2 + m_3 = 1$. -/
theorem wigner3j_lowering {ℓ₁ ℓ₂ ℓ₃ : ℕ} {m₁ m₂ m₃ : ℤ}
    (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) (hm₃ : |m₃| ≤ (ℓ₃ : ℤ))
    (hsum : m₁ + m₂ + m₃ = 1) :
    ladderLowerCoeff ℓ₁ m₁ * wigner3j ℓ₁ ℓ₂ ℓ₃ (m₁ - 1) m₂ m₃ +
      ladderLowerCoeff ℓ₂ m₂ * wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ (m₂ - 1) m₃ +
      ladderLowerCoeff ℓ₃ m₃ * wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ (m₃ - 1) = 0 := by
  have hr := wigner3j_raising (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃)
    (m₁ := -m₁) (m₂ := -m₂) (m₃ := -m₃)
    (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith)
  rw [ladderRaiseCoeff_neg, ladderRaiseCoeff_neg, ladderRaiseCoeff_neg,
    show -m₁ + 1 = -(m₁ - 1) by ring, show -m₂ + 1 = -(m₂ - 1) by ring,
    show -m₃ + 1 = -(m₃ - 1) by ring,
    wigner3j_neg, wigner3j_neg, wigner3j_neg] at hr
  have hs : (-1 : ℝ) ^ (ℓ₁ + ℓ₂ + ℓ₃) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ hs (by linear_combination hr)

/-- Uniqueness of solutions to the $\mathfrak{su}(2)$ raising/lowering recurrences from the
highest-weight corner $(\ell_1, \ell_3 - \ell_1, -\ell_3)$. -/
theorem eq_zero_of_ladder_and_corner {ℓ₁ ℓ₂ ℓ₃ : ℕ} {g : ℤ → ℤ → ℤ → ℝ}
    (hout : ∀ m₁ m₂ m₃, (ℓ₁ : ℤ) < |m₁| ∨ (ℓ₂ : ℤ) < |m₂| ∨ (ℓ₃ : ℤ) < |m₃| →
      g m₁ m₂ m₃ = 0)
    (hraise : ∀ m₁ m₂ m₃, |m₁| ≤ (ℓ₁ : ℤ) → |m₂| ≤ (ℓ₂ : ℤ) → |m₃| ≤ (ℓ₃ : ℤ) →
      m₁ + m₂ + m₃ = -1 →
      ladderRaiseCoeff ℓ₁ m₁ * g (m₁ + 1) m₂ m₃ +
        ladderRaiseCoeff ℓ₂ m₂ * g m₁ (m₂ + 1) m₃ +
        ladderRaiseCoeff ℓ₃ m₃ * g m₁ m₂ (m₃ + 1) = 0)
    (hlower : ∀ m₁ m₂ m₃, |m₁| ≤ (ℓ₁ : ℤ) → |m₂| ≤ (ℓ₂ : ℤ) → |m₃| ≤ (ℓ₃ : ℤ) →
      m₁ + m₂ + m₃ = 1 →
      ladderLowerCoeff ℓ₁ m₁ * g (m₁ - 1) m₂ m₃ +
        ladderLowerCoeff ℓ₂ m₂ * g m₁ (m₂ - 1) m₃ +
        ladderLowerCoeff ℓ₃ m₃ * g m₁ m₂ (m₃ - 1) = 0)
    (hcorner : g (ℓ₁ : ℤ) ((ℓ₃ : ℤ) - (ℓ₁ : ℤ)) (-(ℓ₃ : ℤ)) = 0) :
    ∀ m₁ m₂ m₃, m₁ + m₂ + m₃ = 0 → g m₁ m₂ m₃ = 0 := by
  have htop : ∀ k : ℕ, ∀ m₂ m₃ : ℤ, (m₃ + (ℓ₃ : ℤ)).toNat = k →
      (ℓ₁ : ℤ) + m₂ + m₃ = 0 → g (ℓ₁ : ℤ) m₂ m₃ = 0 := by
    intro k
    induction k with
    | zero =>
      intro m₂ m₃ hk hsum
      by_cases hm₃ : |m₃| ≤ (ℓ₃ : ℤ)
      · have hm₃_eq : m₃ = -(ℓ₃ : ℤ) := by rw [abs_le] at hm₃; omega
        have hm₂_eq : m₂ = (ℓ₃ : ℤ) - (ℓ₁ : ℤ) := by linarith
        rw [hm₂_eq, hm₃_eq]; exact hcorner
      · exact hout _ _ _ (Or.inr (Or.inr (not_le.mp hm₃)))
    | succ k ih =>
      intro m₂ m₃ hk hsum
      by_cases hb : |m₂| ≤ (ℓ₂ : ℤ) ∧ |m₃| ≤ (ℓ₃ : ℤ)
      · rcases hb with ⟨hm₂, hm₃⟩
        have hm₃' := abs_le.mp hm₃
        have hm₃_gt : -(ℓ₃ : ℤ) < m₃ := by omega
        have hr := hraise (ℓ₁ : ℤ) m₂ (m₃ - 1) (by simp) hm₂
          (abs_le.mpr ⟨by omega, by omega⟩) (by linarith)
        have hmid : g (ℓ₁ : ℤ) (m₂ + 1) (m₃ - 1) = 0 :=
          ih (m₂ + 1) (m₃ - 1) (by omega) (by linarith)
        rw [ladderRaiseCoeff_self, zero_mul, zero_add, hmid, mul_zero, zero_add,
          show m₃ - 1 + 1 = m₃ by ring] at hr
        exact (mul_eq_zero.mp hr).resolve_left
          (ladderRaiseCoeff_pos (by omega) (by omega)).ne'
      · rcases not_and_or.mp hb with h2 | h3
        · exact hout _ _ _ (Or.inr (Or.inl (not_le.mp h2)))
        · exact hout _ _ _ (Or.inr (Or.inr (not_le.mp h3)))
  have hdesc : ∀ d : ℕ, ∀ m₁ m₂ m₃ : ℤ, ((ℓ₁ : ℤ) - m₁).toNat = d →
      m₁ + m₂ + m₃ = 0 → g m₁ m₂ m₃ = 0 := by
    intro d
    induction d with
    | zero =>
      intro m₁ m₂ m₃ hd hsum
      by_cases hm₁ : |m₁| ≤ (ℓ₁ : ℤ)
      · have hm₁_eq : m₁ = (ℓ₁ : ℤ) := by rw [abs_le] at hm₁; omega
        subst hm₁_eq
        exact htop (m₃ + (ℓ₃ : ℤ)).toNat m₂ m₃ rfl hsum
      · exact hout _ _ _ (Or.inl (not_le.mp hm₁))
    | succ d ih =>
      intro m₁ m₂ m₃ hd hsum
      by_cases hb : |m₁| ≤ (ℓ₁ : ℤ) ∧ |m₂| ≤ (ℓ₂ : ℤ) ∧ |m₃| ≤ (ℓ₃ : ℤ)
      · rcases hb with ⟨hm₁, hm₂, hm₃⟩
        have hm₁' := abs_le.mp hm₁
        have hm₁_lt : m₁ < (ℓ₁ : ℤ) := by omega
        have hl := hlower (m₁ + 1) m₂ m₃ (abs_le.mpr ⟨by omega, by omega⟩) hm₂ hm₃ (by linarith)
        have ht2 : g (m₁ + 1) (m₂ - 1) m₃ = 0 :=
          ih (m₁ + 1) (m₂ - 1) m₃ (by omega) (by linarith)
        have ht3 : g (m₁ + 1) m₂ (m₃ - 1) = 0 :=
          ih (m₁ + 1) m₂ (m₃ - 1) (by omega) (by linarith)
        rw [show m₁ + 1 - 1 = m₁ by ring, ht2, ht3, mul_zero, mul_zero, add_zero, add_zero] at hl
        exact (mul_eq_zero.mp hl).resolve_left
          (ladderLowerCoeff_pos (by omega) (by omega)).ne'
      · push Not at hb
        by_cases h1 : (ℓ₁ : ℤ) < |m₁|
        · exact hout _ _ _ (Or.inl h1)
        · by_cases h2 : (ℓ₂ : ℤ) < |m₂|
          · exact hout _ _ _ (Or.inr (Or.inl h2))
          · exact hout _ _ _ (Or.inr (Or.inr (hb (not_lt.mp h1) (not_lt.mp h2))))
  intro m₁ m₂ m₃ hsum
  exact hdesc ((ℓ₁ : ℤ) - m₁).toNat m₁ m₂ m₃ rfl hsum

/-- Exact evaluation of `wigner3j` at the highest-weight corner `(ℓ₁, ℓ₃ - ℓ₁, -ℓ₃)` under
`IsTriangleTriple ℓ₁ ℓ₂ ℓ₃`. -/
theorem wigner3j_corner {ℓ₁ ℓ₂ ℓ₃ : ℕ} (hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ (ℓ₁ : ℤ) ((ℓ₃ : ℤ) - (ℓ₁ : ℤ)) (-(ℓ₃ : ℤ)) =
      (-1 : ℝ) ^ ((ℓ₁ : ℤ) - (ℓ₂ : ℤ) + (ℓ₃ : ℤ)) *
        Real.sqrt ((((2 * ℓ₁).factorial * (2 * ℓ₃).factorial : ℕ) : ℝ) /
          (((ℓ₁ + ℓ₂ + ℓ₃ + 1).factorial * (ℓ₁ + ℓ₃ - ℓ₂).factorial : ℕ) : ℝ)) := by
  have htri := isTriangleTriple_iff_le_add.mp hΔ
  have hm₁ : |(ℓ₁ : ℤ)| ≤ (ℓ₁ : ℤ) := by simp
  have hm₂ : |(ℓ₃ : ℤ) - (ℓ₁ : ℤ)| ≤ (ℓ₂ : ℤ) := by rw [abs_le]; omega
  have hm₃ : |-(ℓ₃ : ℤ)| ≤ (ℓ₃ : ℤ) := by simp
  have hsel : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ∧ |(ℓ₁ : ℤ)| ≤ (ℓ₁ : ℤ) ∧
      |(ℓ₃ : ℤ) - (ℓ₁ : ℤ)| ≤ (ℓ₂ : ℤ) ∧ |-(ℓ₃ : ℤ)| ≤ (ℓ₃ : ℤ) ∧
      (ℓ₁ : ℤ) + ((ℓ₃ : ℤ) - (ℓ₁ : ℤ)) + -(ℓ₃ : ℤ) = 0 :=
    ⟨hΔ, hm₁, hm₂, hm₃, by ring⟩
  rw [wigner3j_def, ite_eq_left_iff.mpr fun h ↦ absurd hsel h]
  dsimp only
  have htMin : (max 0 (max ((ℓ₂ : ℤ) - (ℓ₃ : ℤ) - (ℓ₁ : ℤ))
      ((ℓ₁ : ℤ) - (ℓ₃ : ℤ) + ((ℓ₃ : ℤ) - (ℓ₁ : ℤ))))).toNat = 0 := by omega
  have htMax : min (ℓ₁ + ℓ₂ - ℓ₃)
      (min ((ℓ₁ : ℤ) - (ℓ₁ : ℤ)).toNat ((ℓ₂ : ℤ) + ((ℓ₃ : ℤ) - (ℓ₁ : ℤ))).toNat) = 0 := by
    omega
  rw [htMin, htMax, Finset.Icc_self, Finset.sum_singleton]
  simp only [pow_zero, Nat.factorial_zero, one_mul, Nat.cast_zero, add_zero, sub_self,
    Int.toNat_zero, Nat.sub_zero,
    show (ℓ₁ : ℤ) - (ℓ₂ : ℤ) - -(ℓ₃ : ℤ) = (ℓ₁ : ℤ) - (ℓ₂ : ℤ) + (ℓ₃ : ℤ) by ring,
    show ((ℓ₁ : ℤ) + (ℓ₁ : ℤ)).toNat = 2 * ℓ₁ by omega,
    show ((ℓ₂ : ℤ) + ((ℓ₃ : ℤ) - (ℓ₁ : ℤ))).toNat = ℓ₂ + ℓ₃ - ℓ₁ by omega,
    show ((ℓ₂ : ℤ) - ((ℓ₃ : ℤ) - (ℓ₁ : ℤ))).toNat = ℓ₁ + ℓ₂ - ℓ₃ by omega,
    show ((ℓ₃ : ℤ) + -(ℓ₃ : ℤ)).toNat = 0 by omega,
    show ((ℓ₃ : ℤ) - -(ℓ₃ : ℤ)).toNat = 2 * ℓ₃ by omega,
    show ((ℓ₃ : ℤ) - (ℓ₂ : ℤ) + (ℓ₁ : ℤ)).toNat = ℓ₁ + ℓ₃ - ℓ₂ by omega]
  set D : ℝ := (((ℓ₁ + ℓ₃ - ℓ₂).factorial * (ℓ₁ + ℓ₂ - ℓ₃).factorial *
    (ℓ₂ + ℓ₃ - ℓ₁).factorial : ℕ) : ℝ)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  rw [mul_assoc]
  congr 1
  rw [show (1 : ℝ) / ((((ℓ₁ + ℓ₃ - ℓ₂).factorial * 1 * (ℓ₁ + ℓ₂ - ℓ₃).factorial * 1 *
        (ℓ₂ + ℓ₃ - ℓ₁).factorial : ℕ) : ℝ)) = Real.sqrt (1 / D ^ 2) by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hD_pos.le]
      dsimp [D]; push_cast; ring,
    ← Real.sqrt_mul (by positivity)]
  congr 1
  have hJ : ((ℓ₁ + ℓ₂ + ℓ₃ + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hB : ((ℓ₁ + ℓ₃ - ℓ₂).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp [D]; push_cast; field_simp [hD_pos.ne', hJ, hB]

end SphericalHarmonic
