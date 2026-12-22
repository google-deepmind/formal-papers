module

public import PaperLib.NumberTheory.ModularForms.AppellLerch.Basic

/-!
# Appell–Lerch and Kac–Wakimoto Mock Theta Series

Series-level theory of the Kac–Wakimoto Appell–Lerch mock theta series
$\Phi^{[m,s]}_1$, $\Phi^{[m,s]}_2$, $\Phi^{[m,s]}$ and their higher-order $\widehat{A}(1,1)$
double-pole counterparts $\Phi^{(A(1|1))[m,s]}_1$, $\Phi^{(A(1|1))[m,s]}_2$,
$\Phi^{(A(1|1))[m,s]}$ for real parameters $m, s \in \mathbb{R}$ and complex variables
$\tau, z_1, z_2, t \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$.

The rank-$1$ series $\Phi^{[m,s]}_1, \Phi^{[m,s]}_2, \Phi^{[m,s]}$ are unified directly onto the
canonical `PaperLib.UpperHalfPlane.appellPhi1Series`, `PaperLib.UpperHalfPlane.appellPhi2Series`,
and `PaperLib.UpperHalfPlane.appellPhiSeries` carriers from
`PaperLib.NumberTheory.ModularForms.AppellLerch.Basic`.

## Main declarations

- `ModularForm.appellPhiTerm1`, `ModularForm.appellPhiTerm2`, `ModularForm.appellPhi1`,
  `ModularForm.appellPhi2`, `ModularForm.appellPhi`: Kac–Wakimoto Appell–Lerch summands and
  series $\Phi^{[m,s]}_1, \Phi^{[m,s]}_2, \Phi^{[m,s]}$, with `_def` unfolding theorems,
  factored $q$-form identities, and $t$-factorization.
- `ModularForm.appellA11Term1`, `ModularForm.appellA11Term2`, `ModularForm.appellA11Phi1`,
  `ModularForm.appellA11Phi2`, `ModularForm.appellA11Phi`: $\widehat{A}(1,1)$ double-pole
  Appell–Lerch summands and series $\Phi^{(A(1|1))[m,s]}_1, \Phi^{(A(1|1))[m,s]}_2,
  \Phi^{(A(1|1))[m,s]}$.
- `ModularForm.forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice`,
  `ModularForm.forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice`: equivalence between
  nonvanishing of all denominators and non-membership in $\mathbb{Z}\tau + \mathbb{Z}$.
- `ModularForm.summable_appellPhiTerm1`, `ModularForm.summable_appellPhiTerm2`,
  `ModularForm.summable_appellA11Term1`, `ModularForm.summable_appellA11Term2`,
  `ModularForm.exists_nat_norm_appellPhiTerm1_le`,
  `ModularForm.exists_nat_norm_appellPhiTerm2_le`,
  `ModularForm.exists_nat_norm_appellA11Term1_le`,
  `ModularForm.exists_nat_norm_appellA11Term2_le`: unconditional absolute summability and
  uniform Gaussian tail estimates on horizontal strips for $m > 0$ and $\mathrm{Im}\,\tau > 0$.
- `ModularForm.appellA11Phi1_sub_add_one`, `ModularForm.appellA11Phi2_sub_add_one`,
  `ModularForm.appellA11Phi_sub_add_one`: difference identity
  $\Phi^{(A(1|1))[m,s]} - \Phi^{(A(1|1))[m,s+1]} = \Phi^{[m,s]}$.
- `ModularForm.appellPhi_one_add_one`, `ModularForm.appellPhi_one_int`: integer shift
  invariance $\Phi^{[1, n]} = \Phi^{[1, 0]}$ for $n \in \mathbb{Z}$ away from poles.
- `ModularForm.appellPhi_zero_swap`, `ModularForm.appellPhi_zero_neg_pair`,
  `ModularForm.appellPhi_one_zero_add_one_left`, `ModularForm.appellPhi_one_zero_add_tau_left`,
  `ModularForm.appellPhi_one_zero_add_one_right`, `ModularForm.appellPhi_one_zero_add_tau_right`:
  symmetry, oddness, periodicity, and elliptic quasi-periodicity of $\Phi^{[1,0]}$.

## References

- V. G. Kac, M. Wakimoto, *Representations of superconformal algebras and mock theta functions*,
  Transf. Groups 19 (2014), 383–455; *A remark on boundary level admissible representations*,
  C. R. Math. Acad. Sci. Paris 355 (2017), 128–132.
* Minoru Wakimoto, *On the characters of a certain series of N=4 superconformal modules*,
  arXiv:2301.04028 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Real

namespace ModularForm

/-! ### 1. Definitions and Algebraic Unfolding API -/

/-- The `j`-th summand of the first Kac–Wakimoto Appell–Lerch mock theta series
$\Phi^{[m,s]}_1(\tau, z_1, z_2, t)$. -/
@[expose] def appellPhiTerm1 (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) : ℂ :=
  PaperLib.UpperHalfPlane.appellPhi1Term 1 m s τ z₁ z₂ j

/-- The `j`-th summand of the second Kac–Wakimoto Appell–Lerch mock theta series
$\Phi^{[m,s]}_2(\tau, z_1, z_2, t)$. -/
@[expose] def appellPhiTerm2 (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) : ℂ :=
  PaperLib.UpperHalfPlane.appellPhi2Term 1 m s τ z₁ z₂ j

/-- The first Kac–Wakimoto Appell–Lerch mock theta series $\Phi^{[m,s]}_1(\tau, z_1, z_2, t)$. -/
@[expose] def appellPhi1 (m s : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  PaperLib.UpperHalfPlane.appellPhi1Series 1 m s τ z₁ z₂ t

/-- The second Kac–Wakimoto Appell–Lerch mock theta series $\Phi^{[m,s]}_2(\tau, z_1, z_2, t)$. -/
@[expose] def appellPhi2 (m s : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  PaperLib.UpperHalfPlane.appellPhi2Series 1 m s τ z₁ z₂ t

/-- The Kac–Wakimoto Appell–Lerch mock theta function
$\Phi^{[m,s]}(\tau, z_1, z_2, t) = \Phi^{[m,s]}_1 - \Phi^{[m,s]}_2$. -/
@[expose] def appellPhi (m s : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  PaperLib.UpperHalfPlane.appellPhiSeries 1 m s τ z₁ z₂ t

/-- The `j`-th summand of the first higher-order $\widehat{A}(1,1)$ double-pole mock theta series
$\Phi^{(A(1|1))[m,s]}_1(\tau, z_1, z_2, t)$. -/
@[expose] def appellA11Term1 (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) : ℂ :=
  cexp (2 * π * I * (m * j * (z₁ + z₂) + s * z₁) + 2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
    (1 - cexp (2 * π * I * (z₁ + j * τ))) ^ 2

/-- The `j`-th summand of the second higher-order $\widehat{A}(1,1)$ double-pole mock theta series
$\Phi^{(A(1|1))[m,s]}_2(\tau, z_1, z_2, t)$. -/
@[expose] def appellA11Term2 (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) : ℂ :=
  cexp (2 * π * I * (-m * j * (z₁ + z₂) - s * z₂) +
      2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
    (1 - cexp (2 * π * I * (-z₂ + j * τ))) ^ 2

/-- The first higher-order $\widehat{A}(1,1)$ double-pole mock theta series
$\Phi^{(A(1|1))[m,s]}_1(\tau, z_1, z_2, t)$. -/
@[expose] def appellA11Phi1 (m s : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  cexp (-2 * π * I * m * t) * ∑' j : ℤ, appellA11Term1 m s τ z₁ z₂ j

/-- The second higher-order $\widehat{A}(1,1)$ double-pole mock theta series
$\Phi^{(A(1|1))[m,s]}_2(\tau, z_1, z_2, t)$. -/
@[expose] def appellA11Phi2 (m s : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  cexp (-2 * π * I * m * t) * ∑' j : ℤ, appellA11Term2 m s τ z₁ z₂ j

/-- The higher-order $\widehat{A}(1,1)$ double-pole mock theta function
$\Phi^{(A(1|1))[m,s]}(\tau, z_1, z_2, t) = \Phi^{(A(1|1))[m,s]}_1 - \Phi^{(A(1|1))[m,s]}_2$. -/
@[expose] def appellA11Phi (m s : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  appellA11Phi1 m s τ z₁ z₂ t - appellA11Phi2 m s τ z₁ z₂ t

theorem appellPhiTerm1_def (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellPhiTerm1 m s τ z₁ z₂ j =
      cexp (2 * π * I * (m * j * (z₁ + z₂) + s * z₁) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * (z₁ + j * τ))) := by
  rw [appellPhiTerm1, PaperLib.UpperHalfPlane.appellPhi1Term_def, one_zpow, one_mul,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> [congr 1; congr 2] <;> ring

theorem appellPhiTerm2_def (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellPhiTerm2 m s τ z₁ z₂ j =
      cexp (2 * π * I * (-m * j * (z₁ + z₂) - s * z₂) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * (-z₂ + j * τ))) := by
  rw [appellPhiTerm2, PaperLib.UpperHalfPlane.appellPhi2Term_def, one_zpow, one_mul,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> [congr 1; congr 2] <;> ring

theorem appellPhi1_def (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi1 m s τ z₁ z₂ t = cexp (-2 * π * I * m * t) * ∑' j : ℤ, appellPhiTerm1 m s τ z₁ z₂ j :=
  rfl

theorem appellPhi2_def (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi2 m s τ z₁ z₂ t = cexp (-2 * π * I * m * t) * ∑' j : ℤ, appellPhiTerm2 m s τ z₁ z₂ j :=
  rfl

theorem appellPhi_def (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi m s τ z₁ z₂ t = appellPhi1 m s τ z₁ z₂ t - appellPhi2 m s τ z₁ z₂ t :=
  rfl

theorem appellA11Term1_def (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellA11Term1 m s τ z₁ z₂ j =
      cexp (2 * π * I * (m * j * (z₁ + z₂) + s * z₁) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * (z₁ + j * τ))) ^ 2 :=
  rfl

theorem appellA11Term2_def (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellA11Term2 m s τ z₁ z₂ j =
      cexp (2 * π * I * (-m * j * (z₁ + z₂) - s * z₂) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * (-z₂ + j * τ))) ^ 2 :=
  rfl

theorem appellA11Phi1_def (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellA11Phi1 m s τ z₁ z₂ t =
      cexp (-2 * π * I * m * t) * ∑' j : ℤ, appellA11Term1 m s τ z₁ z₂ j :=
  rfl

theorem appellA11Phi2_def (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellA11Phi2 m s τ z₁ z₂ t =
      cexp (-2 * π * I * m * t) * ∑' j : ℤ, appellA11Term2 m s τ z₁ z₂ j :=
  rfl

theorem appellA11Phi_def (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellA11Phi m s τ z₁ z₂ t = appellA11Phi1 m s τ z₁ z₂ t - appellA11Phi2 m s τ z₁ z₂ t :=
  rfl

private lemma exp_two_pi_I_add_int_mul (w τ : ℂ) (j : ℤ) :
    cexp (2 * π * I * (w + j * τ)) = cexp (2 * π * I * w) * cexp (2 * π * I * τ) ^ j := by
  rw [mul_add, Complex.exp_add, ← exp_intCast_mul]
  congr 2
  ring

/-- Factored $q$-notation form of `appellPhiTerm1`. -/
theorem appellPhiTerm1_eq (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellPhiTerm1 m s τ z₁ z₂ j =
      cexp (2 * π * I * (m * j * (z₁ + z₂) + s * z₁)) *
          cexp (2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * z₁) * cexp (2 * π * I * τ) ^ j) := by
  rw [appellPhiTerm1_def, Complex.exp_add, exp_two_pi_I_add_int_mul]

/-- Factored $q$-notation form of `appellPhiTerm2`. -/
theorem appellPhiTerm2_eq (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellPhiTerm2 m s τ z₁ z₂ j =
      cexp (2 * π * I * (-m * j * (z₁ + z₂) - s * z₂)) *
          cexp (2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * (-z₂)) * cexp (2 * π * I * τ) ^ j) := by
  rw [appellPhiTerm2_def, Complex.exp_add, exp_two_pi_I_add_int_mul]

/-- Factored $q$-notation form of `appellA11Term1`. -/
theorem appellA11Term1_eq (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellA11Term1 m s τ z₁ z₂ j =
      cexp (2 * π * I * (m * j * (z₁ + z₂) + s * z₁)) *
          cexp (2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * z₁) * cexp (2 * π * I * τ) ^ j) ^ 2 := by
  rw [appellA11Term1_def, Complex.exp_add, exp_two_pi_I_add_int_mul]

/-- Factored $q$-notation form of `appellA11Term2`. -/
theorem appellA11Term2_eq (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellA11Term2 m s τ z₁ z₂ j =
      cexp (2 * π * I * (-m * j * (z₁ + z₂) - s * z₂)) *
          cexp (2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * (-z₂)) * cexp (2 * π * I * τ) ^ j) ^ 2 := by
  rw [appellA11Term2_def, Complex.exp_add, exp_two_pi_I_add_int_mul]

@[simp]
theorem appellPhiTerm1_zero (m s : ℝ) (τ z₁ z₂ : ℂ) :
    appellPhiTerm1 m s τ z₁ z₂ 0 = cexp (2 * π * I * s * z₁) / (1 - cexp (2 * π * I * z₁)) := by
  simp [appellPhiTerm1_def, mul_assoc]

@[simp]
theorem appellPhiTerm2_zero (m s : ℝ) (τ z₁ z₂ : ℂ) :
    appellPhiTerm2 m s τ z₁ z₂ 0 = cexp (-2 * π * I * s * z₂) / (1 - cexp (-2 * π * I * z₂)) := by
  simp only [appellPhiTerm2_def, Int.cast_zero, mul_zero, zero_mul, zero_sub, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  ring_nf

/-- Factoring out the elliptic variable $t$ from `appellPhi1`. -/
theorem appellPhi1_eq_exp_mul_zero (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi1 m s τ z₁ z₂ t = cexp (-2 * π * I * m * t) * appellPhi1 m s τ z₁ z₂ 0 :=
  PaperLib.UpperHalfPlane.appellPhi1Series_t 1 m s τ z₁ z₂ t

/-- Factoring out the elliptic variable $t$ from `appellPhi2`. -/
theorem appellPhi2_eq_exp_mul_zero (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi2 m s τ z₁ z₂ t = cexp (-2 * π * I * m * t) * appellPhi2 m s τ z₁ z₂ 0 :=
  PaperLib.UpperHalfPlane.appellPhi2Series_t 1 m s τ z₁ z₂ t

/-- Factoring out the elliptic variable $t$ from `appellPhi`. -/
theorem appellPhi_eq_exp_mul_zero (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi m s τ z₁ z₂ t = cexp (-2 * π * I * m * t) * appellPhi m s τ z₁ z₂ 0 :=
  PaperLib.UpperHalfPlane.appellPhiSeries_t 1 m s τ z₁ z₂ t

/-- Factoring out the elliptic variable $t$ from `appellA11Phi1`. -/
theorem appellA11Phi1_eq_exp_mul_zero (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellA11Phi1 m s τ z₁ z₂ t = cexp (-2 * π * I * m * t) * appellA11Phi1 m s τ z₁ z₂ 0 := by
  simp [appellA11Phi1_def]

/-- Factoring out the elliptic variable $t$ from `appellA11Phi2`. -/
theorem appellA11Phi2_eq_exp_mul_zero (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellA11Phi2 m s τ z₁ z₂ t = cexp (-2 * π * I * m * t) * appellA11Phi2 m s τ z₁ z₂ 0 := by
  simp [appellA11Phi2_def]

/-- Factoring out the elliptic variable $t$ from `appellA11Phi`. -/
theorem appellA11Phi_eq_exp_mul_zero (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellA11Phi m s τ z₁ z₂ t = cexp (-2 * π * I * m * t) * appellA11Phi m s τ z₁ z₂ 0 := by
  rw [appellA11Phi_def, appellA11Phi1_eq_exp_mul_zero, appellA11Phi2_eq_exp_mul_zero, ← mul_sub,
    appellA11Phi_def]

/-! ### 2. Period-Lattice Non-Pole Equivalence -/

/-- Nonvanishing of all denominators $1 - e^{2\pi i (z + j \tau)}$ is equivalent to
$z \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∀ j : ℤ, cexp (2 * π * I * (z + j * τ)) ≠ 1) ↔
      z ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
  PaperLib.UpperHalfPlane.forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice hτ z

/-- Nonvanishing of all denominators $1 - e^{2\pi i (-z + j \tau)}$ is equivalent to
nonvanishing of all denominators $1 - e^{2\pi i (z + j \tau)}$. -/
theorem forall_exp_two_pi_I_neg_add_mul_ne_one_iff (τ z : ℂ) :
    (∀ j : ℤ, cexp (2 * π * I * (-z + j * τ)) ≠ 1) ↔
      (∀ j : ℤ, cexp (2 * π * I * (z + j * τ)) ≠ 1) :=
  PaperLib.UpperHalfPlane.forall_exp_two_pi_I_neg_add_mul_ne_one_iff τ z

/-- Nonvanishing of all denominators $1 - e^{2\pi i (-z + j \tau)}$ is equivalent to
$z \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∀ j : ℤ, cexp (2 * π * I * (-z + j * τ)) ≠ 1) ↔
      z ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
  PaperLib.UpperHalfPlane.forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice hτ z

/-! ### 3. Uniform Strip Bounds and Absolute Summability -/

/-- Summability of the Gaussian comparison majorant for Appell–Lerch series when $m > 0$ and
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_appellGaussianBound {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (C S : ℝ) :
    Summable fun j : ℤ ↦
      C * Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 - 2 * S * |j|)) :=
  PaperLib.UpperHalfPlane.summable_appellGaussianBound hm hτ C S

/-- Uniform Gaussian tail bound for `appellPhiTerm1` on horizontal strips
$|\mathrm{Im}\,z_1| \le R_1$, $|\mathrm{Im}\,z_2| \le R_2$. -/
theorem exists_nat_norm_appellPhiTerm1_le {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (R₁ R₂ : ℝ) :
    ∃ N : ℕ, ∀ j : ℤ, N < j.natAbs → ∀ z₁ z₂ : ℂ, |z₁.im| ≤ R₁ → |z₂.im| ≤ R₂ →
      ‖appellPhiTerm1 m s τ z₁ z₂ j‖ ≤
        2 * Real.exp (2 * π * |s| * R₁) *
          Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 -
            2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) := by
  simpa only [appellPhiTerm1_def, pow_one] using
    PaperLib.UpperHalfPlane.exists_nat_norm_div_pow_one_sub_exp1_le hm s hτ R₁ R₂ 1

/-- Uniform Gaussian tail bound for `appellPhiTerm2` on horizontal strips
$|\mathrm{Im}\,z_1| \le R_1$, $|\mathrm{Im}\,z_2| \le R_2$. -/
theorem exists_nat_norm_appellPhiTerm2_le {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (R₁ R₂ : ℝ) :
    ∃ N : ℕ, ∀ j : ℤ, N < j.natAbs → ∀ z₁ z₂ : ℂ, |z₁.im| ≤ R₁ → |z₂.im| ≤ R₂ →
      ‖appellPhiTerm2 m s τ z₁ z₂ j‖ ≤
        2 * Real.exp (2 * π * |s| * R₂) *
          Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 -
            2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) := by
  simpa only [appellPhiTerm2_def, pow_one] using
    PaperLib.UpperHalfPlane.exists_nat_norm_div_pow_one_sub_exp2_le hm s hτ R₁ R₂ 1

/-- Uniform Gaussian tail bound for `appellA11Term1` on horizontal strips
$|\mathrm{Im}\,z_1| \le R_1$, $|\mathrm{Im}\,z_2| \le R_2$. -/
theorem exists_nat_norm_appellA11Term1_le {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (R₁ R₂ : ℝ) :
    ∃ N : ℕ, ∀ j : ℤ, N < j.natAbs → ∀ z₁ z₂ : ℂ, |z₁.im| ≤ R₁ → |z₂.im| ≤ R₂ →
      ‖appellA11Term1 m s τ z₁ z₂ j‖ ≤
        4 * Real.exp (2 * π * |s| * R₁) *
          Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 -
            2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) := by
  simpa only [appellA11Term1_def, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    PaperLib.UpperHalfPlane.exists_nat_norm_div_pow_one_sub_exp1_le hm s hτ R₁ R₂ 2

/-- Uniform Gaussian tail bound for `appellA11Term2` on horizontal strips
$|\mathrm{Im}\,z_1| \le R_1$, $|\mathrm{Im}\,z_2| \le R_2$. -/
theorem exists_nat_norm_appellA11Term2_le {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (R₁ R₂ : ℝ) :
    ∃ N : ℕ, ∀ j : ℤ, N < j.natAbs → ∀ z₁ z₂ : ℂ, |z₁.im| ≤ R₁ → |z₂.im| ≤ R₂ →
      ‖appellA11Term2 m s τ z₁ z₂ j‖ ≤
        4 * Real.exp (2 * π * |s| * R₂) *
          Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 -
            2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) := by
  simpa only [appellA11Term2_def, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    PaperLib.UpperHalfPlane.exists_nat_norm_div_pow_one_sub_exp2_le hm s hτ R₁ R₂ 2

private lemma cofinite_natAbs_gt (N : ℕ) : ∀ᶠ j : ℤ in cofinite, N < j.natAbs := by
  have hfin : ({j : ℤ | j.natAbs ≤ N} : Set ℤ).Finite := by
    refine (Set.finite_Icc (-N : ℤ) N).subset fun j hj ↦ ?_
    simp only [Set.mem_ofPred_eq] at hj
    simp only [Set.mem_Icc]
    omega
  filter_upwards [hfin.compl_mem_cofinite] with j hj
  exact not_le.mp hj

private lemma summable_norm_of_tail_bound {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {C S : ℝ} {f : ℤ → ℂ}
    (hf : ∃ N : ℕ, ∀ j : ℤ, N < j.natAbs →
      ‖f j‖ ≤ C * Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 - 2 * S * |j|))) :
    Summable fun j : ℤ ↦ ‖f j‖ := by
  obtain ⟨N, hN⟩ := hf
  refine (summable_appellGaussianBound hm hτ C S).of_norm_bounded_eventually ?_
  filter_upwards [cofinite_natAbs_gt N] with j hj
  simpa only [norm_norm] using hN j hj

/-- Absolute summability of `appellPhiTerm1` for all $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \in \mathbb{C}$. -/
theorem summable_norm_appellPhiTerm1 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (s : ℝ) (z₁ z₂ : ℂ) : Summable fun j : ℤ ↦ ‖appellPhiTerm1 m s τ z₁ z₂ j‖ :=
  PaperLib.UpperHalfPlane.summable_norm_appellPhi1Series_term 1 hm s hτ z₁ z₂

/-- Summability of `appellPhiTerm1` for all $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \in \mathbb{C}$. -/
theorem summable_appellPhiTerm1 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (s : ℝ) (z₁ z₂ : ℂ) : Summable fun j : ℤ ↦ appellPhiTerm1 m s τ z₁ z₂ j :=
  PaperLib.UpperHalfPlane.summable_appellPhi1Series_term 1 hm s hτ z₁ z₂

/-- Absolute summability of `appellPhiTerm2` for all $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \in \mathbb{C}$. -/
theorem summable_norm_appellPhiTerm2 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (s : ℝ) (z₁ z₂ : ℂ) : Summable fun j : ℤ ↦ ‖appellPhiTerm2 m s τ z₁ z₂ j‖ :=
  PaperLib.UpperHalfPlane.summable_norm_appellPhi2Series_term 1 hm s hτ z₁ z₂

/-- Summability of `appellPhiTerm2` for all $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \in \mathbb{C}$. -/
theorem summable_appellPhiTerm2 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (s : ℝ) (z₁ z₂ : ℂ) : Summable fun j : ℤ ↦ appellPhiTerm2 m s τ z₁ z₂ j :=
  PaperLib.UpperHalfPlane.summable_appellPhi2Series_term 1 hm s hτ z₁ z₂

/-- Absolute summability of `appellA11Term1` for all $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \in \mathbb{C}$. -/
theorem summable_norm_appellA11Term1 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (s : ℝ) (z₁ z₂ : ℂ) : Summable fun j : ℤ ↦ ‖appellA11Term1 m s τ z₁ z₂ j‖ :=
  let ⟨N, hN⟩ := exists_nat_norm_appellA11Term1_le hm s hτ |z₁.im| |z₂.im|
  summable_norm_of_tail_bound hm hτ ⟨N, fun j hj ↦ hN j hj z₁ z₂ le_rfl le_rfl⟩

/-- Summability of `appellA11Term1` for all $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \in \mathbb{C}$. -/
theorem summable_appellA11Term1 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (s : ℝ) (z₁ z₂ : ℂ) : Summable fun j : ℤ ↦ appellA11Term1 m s τ z₁ z₂ j :=
  (summable_norm_appellA11Term1 hm hτ s z₁ z₂).of_norm

/-- Absolute summability of `appellA11Term2` for all $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \in \mathbb{C}$. -/
theorem summable_norm_appellA11Term2 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (s : ℝ) (z₁ z₂ : ℂ) : Summable fun j : ℤ ↦ ‖appellA11Term2 m s τ z₁ z₂ j‖ :=
  let ⟨N, hN⟩ := exists_nat_norm_appellA11Term2_le hm s hτ |z₁.im| |z₂.im|
  summable_norm_of_tail_bound hm hτ ⟨N, fun j hj ↦ hN j hj z₁ z₂ le_rfl le_rfl⟩

/-- Summability of `appellA11Term2` for all $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \in \mathbb{C}$. -/
theorem summable_appellA11Term2 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (s : ℝ) (z₁ z₂ : ℂ) : Summable fun j : ℤ ↦ appellA11Term2 m s τ z₁ z₂ j :=
  (summable_norm_appellA11Term2 hm hτ s z₁ z₂).of_norm

/-! ### 4. Wakimoto Difference Identity and Level-`1` Shift-Invariance -/

private lemma div_sq_sub_mul_div_sq (a w d : ℂ) (hd : d = 1 - w) :
    a / d ^ 2 - (w * a) / d ^ 2 = a / d := by
  rw [← sub_div, show a - w * a = (1 - w) * a by ring, ← hd]
  rcases eq_or_ne d 0 with rfl | h
  · simp
  · rw [sq, mul_div_mul_left _ _ h]

/-- Termwise difference identity: `appellA11Term1` at `s` minus `s + 1` equals `appellPhiTerm1`
at `s`, unconditionally for all arguments. -/
theorem appellA11Term1_sub_add_one (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellA11Term1 m s τ z₁ z₂ j - appellA11Term1 m (s + 1) τ z₁ z₂ j =
      appellPhiTerm1 m s τ z₁ z₂ j := by
  simp only [appellA11Term1_def, appellPhiTerm1_def]
  have ha : cexp (2 * π * I * (m * j * (z₁ + z₂) + ((s + 1 : ℝ) : ℂ) * z₁) +
      2 * π * I * (m * (j : ℂ) ^ 2 + ((s + 1 : ℝ) : ℂ) * j) * τ) =
      cexp (2 * π * I * (z₁ + j * τ)) *
        cexp (2 * π * I * (m * j * (z₁ + z₂) + s * z₁) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [ha]
  exact div_sq_sub_mul_div_sq _ _ _ rfl

/-- Termwise difference identity: `appellA11Term2` at `s` minus `s + 1` equals `appellPhiTerm2`
at `s`, unconditionally for all arguments. -/
theorem appellA11Term2_sub_add_one (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellA11Term2 m s τ z₁ z₂ j - appellA11Term2 m (s + 1) τ z₁ z₂ j =
      appellPhiTerm2 m s τ z₁ z₂ j := by
  simp only [appellA11Term2_def, appellPhiTerm2_def]
  have ha : cexp (2 * π * I * (-m * j * (z₁ + z₂) - ((s + 1 : ℝ) : ℂ) * z₂) +
      2 * π * I * (m * (j : ℂ) ^ 2 + ((s + 1 : ℝ) : ℂ) * j) * τ) =
      cexp (2 * π * I * (-z₂ + j * τ)) *
        cexp (2 * π * I * (-m * j * (z₁ + z₂) - s * z₂) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [ha]
  exact div_sq_sub_mul_div_sq _ _ _ rfl

/-- Difference identity for the first $\widehat{A}(1,1)$ mock theta series:
$\Phi^{(A(1|1))[m,s]}_1 - \Phi^{(A(1|1))[m,s+1]}_1 = \Phi^{[m,s]}_1$. -/
theorem appellA11Phi1_sub_add_one {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (z₁ z₂ t : ℂ) :
    appellA11Phi1 m s τ z₁ z₂ t - appellA11Phi1 m (s + 1) τ z₁ z₂ t =
      appellPhi1 m s τ z₁ z₂ t := by
  rw [appellA11Phi1_def, appellA11Phi1_def, appellPhi1_def, ← mul_sub,
    ← (summable_appellA11Term1 hm hτ s z₁ z₂).tsum_sub
      (summable_appellA11Term1 hm hτ (s + 1) z₁ z₂)]
  simp_rw [appellA11Term1_sub_add_one]

/-- Difference identity for the second $\widehat{A}(1,1)$ mock theta series:
$\Phi^{(A(1|1))[m,s]}_2 - \Phi^{(A(1|1))[m,s+1]}_2 = \Phi^{[m,s]}_2$. -/
theorem appellA11Phi2_sub_add_one {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (z₁ z₂ t : ℂ) :
    appellA11Phi2 m s τ z₁ z₂ t - appellA11Phi2 m (s + 1) τ z₁ z₂ t =
      appellPhi2 m s τ z₁ z₂ t := by
  rw [appellA11Phi2_def, appellA11Phi2_def, appellPhi2_def, ← mul_sub,
    ← (summable_appellA11Term2 hm hτ s z₁ z₂).tsum_sub
      (summable_appellA11Term2 hm hτ (s + 1) z₁ z₂)]
  simp_rw [appellA11Term2_sub_add_one]

/-- Difference identity for the $\widehat{A}(1,1)$ mock theta function:
$\Phi^{(A(1|1))[m,s]} - \Phi^{(A(1|1))[m,s+1]} = \Phi^{[m,s]}$. -/
theorem appellA11Phi_sub_add_one {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (z₁ z₂ t : ℂ) :
    appellA11Phi m s τ z₁ z₂ t - appellA11Phi m (s + 1) τ z₁ z₂ t =
      appellPhi m s τ z₁ z₂ t := by
  rw [appellA11Phi_def, appellA11Phi_def, appellPhi_def,
    ← appellA11Phi1_sub_add_one hm s hτ z₁ z₂ t, ← appellA11Phi2_sub_add_one hm s hτ z₁ z₂ t]
  ring

/-- Unit shift invariance in $s \in \mathbb{Z}$ for $\Phi^{[1, s]}$ away from poles:
$\Phi^{[1, n+1]}(\tau, z_1, z_2, t) = \Phi^{[1, n]}(\tau, z_1, z_2, t)$. -/
theorem appellPhi_one_add_one {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * I * (-z₂ + j * τ)) ≠ 1) :
    appellPhi 1 ((n : ℝ) + 1) τ z₁ z₂ t = appellPhi 1 n τ z₁ z₂ t :=
  PaperLib.UpperHalfPlane.appellPhiSeries_one_add_one hτ n z₁ z₂ t hz₁ hz₂

/-- Integer shift invariance in $s \in \mathbb{Z}$ for $\Phi^{[1, s]}$ away from poles:
$\Phi^{[1, n]}(\tau, z_1, z_2, t) = \Phi^{[1, 0]}(\tau, z_1, z_2, t)$ for all $n \in \mathbb{Z}$. -/
theorem appellPhi_one_int {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * I * (-z₂ + j * τ)) ≠ 1) :
    appellPhi 1 (n : ℝ) τ z₁ z₂ t = appellPhi 1 0 τ z₁ z₂ t :=
  PaperLib.UpperHalfPlane.appellPhiSeries_one_int hτ n z₁ z₂ t hz₁ hz₂

/-! ### 5. Symmetry, Periodicity, and Quasi-Periodicity -/

@[simp]
theorem appellPhi1_one_zero_add_one_left (τ z₁ z₂ t : ℂ) :
    appellPhi1 1 0 τ (z₁ + 1) z₂ t = appellPhi1 1 0 τ z₁ z₂ t :=
  PaperLib.UpperHalfPlane.appellPhi1Series_one_zero_add_one_left 1 τ z₁ z₂ t

@[simp]
theorem appellPhi2_one_zero_add_one_left (τ z₁ z₂ t : ℂ) :
    appellPhi2 1 0 τ (z₁ + 1) z₂ t = appellPhi2 1 0 τ z₁ z₂ t :=
  PaperLib.UpperHalfPlane.appellPhi2Series_one_zero_add_one_left 1 τ z₁ z₂ t

@[simp]
theorem appellPhi_one_zero_add_one_left (τ z₁ z₂ t : ℂ) :
    appellPhi 1 0 τ (z₁ + 1) z₂ t = appellPhi 1 0 τ z₁ z₂ t :=
  PaperLib.UpperHalfPlane.appellPhiSeries_one_zero_add_one_left 1 τ z₁ z₂ t

@[simp]
theorem appellPhi1_one_zero_add_one_right (τ z₁ z₂ t : ℂ) :
    appellPhi1 1 0 τ z₁ (z₂ + 1) t = appellPhi1 1 0 τ z₁ z₂ t :=
  PaperLib.UpperHalfPlane.appellPhi1Series_one_zero_add_one_right 1 τ z₁ z₂ t

@[simp]
theorem appellPhi2_one_zero_add_one_right (τ z₁ z₂ t : ℂ) :
    appellPhi2 1 0 τ z₁ (z₂ + 1) t = appellPhi2 1 0 τ z₁ z₂ t :=
  PaperLib.UpperHalfPlane.appellPhi2Series_one_zero_add_one_right 1 τ z₁ z₂ t

@[simp]
theorem appellPhi_one_zero_add_one_right (τ z₁ z₂ t : ℂ) :
    appellPhi 1 0 τ z₁ (z₂ + 1) t = appellPhi 1 0 τ z₁ z₂ t :=
  PaperLib.UpperHalfPlane.appellPhiSeries_one_zero_add_one_right 1 τ z₁ z₂ t

/-- Symmetry of $\Phi^{[m,0]}(\tau, z_1, z_2, t)$ in $(z_1, z_2)$ away from poles. -/
theorem appellPhi_zero_swap {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * I * (-z₂ + j * τ)) ≠ 1) :
    appellPhi m 0 τ z₂ z₁ t = appellPhi m 0 τ z₁ z₂ t :=
  PaperLib.UpperHalfPlane.appellPhiSeries_zero_swap hm hτ z₁ z₂ t hz₁ hz₂

/-- Negation identity for $\Phi^{[m,0]}_1$:
$\Phi^{[m,0]}_1(\tau, -z_1, -z_2, t) = \Phi^{[m,0]}_2(\tau, z_2, z_1, t)$. -/
theorem appellPhi1_zero_neg_pair (m : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi1 m 0 τ (-z₁) (-z₂) t = appellPhi2 m 0 τ z₂ z₁ t :=
  PaperLib.UpperHalfPlane.appellPhi1Series_zero_neg_pair 1 m τ z₁ z₂ t

/-- Negation identity for $\Phi^{[m,0]}_2$:
$\Phi^{[m,0]}_2(\tau, -z_1, -z_2, t) = \Phi^{[m,0]}_1(\tau, z_2, z_1, t)$. -/
theorem appellPhi2_zero_neg_pair (m : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi2 m 0 τ (-z₁) (-z₂) t = appellPhi1 m 0 τ z₂ z₁ t :=
  PaperLib.UpperHalfPlane.appellPhi2Series_zero_neg_pair 1 m τ z₁ z₂ t

/-- Negation oddness of $\Phi^{[m,0]}(\tau, z_1, z_2, t)$ away from poles:
$\Phi^{[m,0]}(\tau, -z_1, -z_2, t) = -\Phi^{[m,0]}(\tau, z_1, z_2, t)$. -/
theorem appellPhi_zero_neg_pair {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * I * (-z₂ + j * τ)) ≠ 1) :
    appellPhi m 0 τ (-z₁) (-z₂) t = -appellPhi m 0 τ z₁ z₂ t :=
  PaperLib.UpperHalfPlane.appellPhiSeries_zero_neg_pair hm hτ z₁ z₂ t hz₁ hz₂

/-- Elliptic quasi-periodicity of $\Phi^{[1,0]}(\tau, z_1, z_2, t)$ in $z_1$ under
$z_1 \mapsto z_1 + \tau$ away from poles. -/
theorem appellPhi_one_zero_add_tau_left {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * I * (-z₂ + j * τ)) ≠ 1) :
    appellPhi 1 0 τ (z₁ + τ) z₂ t = cexp (-2 * π * I * z₂) * appellPhi 1 0 τ z₁ z₂ t :=
  PaperLib.UpperHalfPlane.appellPhiSeries_one_zero_add_tau_left hτ z₁ z₂ t hz₁ hz₂

/-- Elliptic quasi-periodicity of $\Phi^{[1,0]}(\tau, z_1, z_2, t)$ in $z_2$ under
$z_2 \mapsto z_2 + \tau$ away from poles. -/
theorem appellPhi_one_zero_add_tau_right {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * I * (-z₂ + j * τ)) ≠ 1) :
    appellPhi 1 0 τ z₁ (z₂ + τ) t = cexp (-2 * π * I * z₁) * appellPhi 1 0 τ z₁ z₂ t :=
  PaperLib.UpperHalfPlane.appellPhiSeries_one_zero_add_tau_right hτ z₁ z₂ t hz₁ hz₂

end ModularForm
end
