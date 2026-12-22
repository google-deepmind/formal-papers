module

public import PaperLib.NumberTheory.ModularForms.AppellLerch.Basic
public import PaperLib.NumberTheory.ModularForms.MumfordTheta.Basic
public import PaperLib.NumberTheory.ModularForms.MumfordTheta.Duplication

import Mathlib.Analysis.Complex.Liouville
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Affine Lie Superalgebra Denominator Identities for Appell–Lerch Sums

This module establishes the dictionary bridges between Kac–Wakimoto level-$m$ theta series and
Mumford's Jacobi theta functions with characteristics, followed by complete elliptic-function and
duplication proofs of the Kac–Wakimoto denominator identities for the affine Lie superalgebras
$\widehat{\mathrm{sl}}(2|1)$ and $\widehat{\mathrm{osp}}(3|2)$.

## Main declarations

- **Kac–Wakimoto to Mumford theta bridges**:
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_eq_jacobiThetaChar`,
  `PaperLib.UpperHalfPlane.kacWakimotoAltTheta_eq_jacobiThetaChar`,
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_even_one`,
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_odd_one`,
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_zero_half`,
  `PaperLib.UpperHalfPlane.kacWakimotoAltTheta_half_half`,
  `PaperLib.UpperHalfPlane.kacWakimotoAltTheta_half_add_int`.
- **$\widehat{\mathrm{sl}}(2|1)$ denominator identity**:
  `PaperLib.UpperHalfPlane.appellPhi_one_zero_eq` expressing $\Phi^{[1,0]}(\tau, z_1, z_2, 0)$
  for $z_1, z_2 \notin \Lambda_\tau$ as
  $-i\,\eta(\tau)^3\,\theta_{11}(\tau, z_1 + z_2) /
  (\theta_{11}(\tau, z_1)\,\theta_{11}(\tau, z_2))$.
- **$\widehat{\mathrm{osp}}(3|2)$ denominator identity**:
  `PaperLib.UpperHalfPlane.appellPhiStar_neg_half_half_eq` expressing
  $\Phi^{(-)[1/2, 1/2]\ast}(\tau, z_1, z_2, 0)$ for
  $z_1, z_2, (z_1 + z_2)/2 \notin \Lambda_\tau$ as
  $i\,\eta(\tau)^3\,\theta_{11}(\tau, z_1 + z_2)\,\theta_{11}(\tau, (z_1 - z_2)/2) /
  (\theta_{11}(\tau, z_1)\,\theta_{11}(\tau, z_2)\,\theta_{11}(\tau, (z_1 + z_2)/2))$.

## References

* Minoru Wakimoto, *A note on Appell's functions related to the denominators of affine Lie
  superalgebras $\widehat{sl}(2|1)$ and $\widehat{osp}(3|2)$*, arXiv:2305.08618 (2023) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter PeriodPair Set Topology
open scoped ModularForm Real UpperHalfPlane

namespace PaperLib.UpperHalfPlane

open _root_.UpperHalfPlane

/-! ### 1. Bridges Between Kac–Wakimoto Theta Series and Mumford Theta Functions -/

/-- Bridge from the Kac–Wakimoto level-$m$ theta series ($m > 0$) to Mumford's
`PaperLib.UpperHalfPlane.jacobiThetaChar`:
$\theta_{k, m}(\tau, z) = \theta_{k/(2m), 0}(2m\tau, mz)$. -/
theorem kacWakimotoTheta_eq_jacobiThetaChar (k : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta k m τ z =
      jacobiThetaChar (k / (2 * m)) 0 (scalePos (2 * m) (mul_pos two_pos hm) τ) (m * z) := by
  refine (hasSum_kacWakimotoTheta k hm τ z).unique
    ((hasSum_jacobiThetaChar (k / (2 * m)) 0 (scalePos (2 * m) (mul_pos two_pos hm) τ)
      (m * z)).congr_fun fun j ↦ ?_)
  rw [coe_scalePos]
  congr 1; push_cast; ring

/-- Bridge from the alternating Kac–Wakimoto level-$m$ theta series ($m > 0$) to Mumford's
`PaperLib.UpperHalfPlane.jacobiThetaChar`:
$\theta_{k, m}^{(-)}(\tau, z) = e^{-\pi i k / (2m)}\,\theta_{k/(2m), 1/2}(2m\tau, mz)$. -/
theorem kacWakimotoAltTheta_eq_jacobiThetaChar (k : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta k m τ z =
      cexp (-π * Complex.I * (k : ℂ) / (2 * (m : ℂ))) *
        jacobiThetaChar (k / (2 * m)) (1 / 2)
          (scalePos (2 * m) (mul_pos two_pos hm) τ) (m * z) := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  refine (hasSum_kacWakimotoAltTheta k hm τ z).unique
    (((hasSum_jacobiThetaChar (k / (2 * m)) (1 / 2) (scalePos (2 * m) (mul_pos two_pos hm) τ)
      (m * z)).mul_left _).congr_fun fun j ↦ ?_)
  have hsign : (-1 : ℂ) ^ j = cexp ((j : ℂ) * (π * Complex.I)) := by
    rw [exp_intCast_mul, Complex.exp_pi_mul_I]
  rw [coe_scalePos, hsign, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; field_simp [hmC]; ring

/-- Even-index level-$1$ Kac–Wakimoto theta specialization:
$\theta_{2k, 1}(\tau, 2z) = \theta_{00}(2\tau, 2z)$. -/
theorem kacWakimotoTheta_even_one (k : ℤ) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta (2 * k) 1 τ (2 * z) = theta00 (scalePos 2 two_pos τ) (2 * z) := by
  rw [kacWakimotoTheta_eq_jacobiThetaChar (2 * k) one_pos τ (2 * z),
    show scalePos (2 * 1) (mul_pos two_pos one_pos) τ = scalePos 2 two_pos τ by ext; simp,
    show (((2 * (k : ℝ) : ℝ) : ℂ) / (2 * ((1 : ℝ) : ℂ))) = 0 + (k : ℂ) by push_cast; ring,
    show ((1 : ℝ) : ℂ) * (2 * z) = 2 * z by simp,
    jacobiThetaChar_add_int_left, theta00_def]

/-- Odd-index level-$1$ Kac–Wakimoto theta specialization:
$\theta_{2k + 1, 1}(\tau, 2z) = \theta_{10}(2\tau, 2z)$. -/
theorem kacWakimotoTheta_odd_one (k : ℤ) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta (2 * k + 1) 1 τ (2 * z) = theta10 (scalePos 2 two_pos τ) (2 * z) := by
  rw [kacWakimotoTheta_eq_jacobiThetaChar (2 * k + 1) one_pos τ (2 * z),
    show scalePos (2 * 1) (mul_pos two_pos one_pos) τ = scalePos 2 two_pos τ by ext; simp,
    show (((2 * (k : ℝ) + 1 : ℝ) : ℂ) / (2 * ((1 : ℝ) : ℂ))) = 1 / 2 + (k : ℂ) by push_cast; ring,
    show ((1 : ℝ) : ℂ) * (2 * z) = 2 * z by simp,
    jacobiThetaChar_add_int_left, theta10_def]

/-- Level-$1/2$, index-$0$ Kac–Wakimoto theta specialization:
$\theta_{0, 1/2}(\tau, 4z) = \theta_{00}(\tau, 2z)$. -/
theorem kacWakimotoTheta_zero_half (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta 0 (1 / 2) τ (4 * z) = theta00 τ (2 * z) := by
  have hm : (0 : ℝ) < 1 / 2 := by norm_num
  rw [kacWakimotoTheta_eq_jacobiThetaChar 0 hm τ (4 * z),
    show scalePos (2 * (1 / 2)) (mul_pos two_pos hm) τ = τ by ext; simp,
    show ((0 : ℝ) : ℂ) / (2 * ((1 / 2 : ℝ) : ℂ)) = 0 by simp,
    show ((1 / 2 : ℝ) : ℂ) * (4 * z) = 2 * z by push_cast; ring,
    theta00_def]

/-- Level-$1/2$, index-$1/2$ alternating Kac–Wakimoto theta specialization:
$\theta_{1/2, 1/2}^{(-)}(\tau, 2z) = -i\,\theta_{11}(\tau, z)$. -/
theorem kacWakimotoAltTheta_half_half (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta (1 / 2) (1 / 2) τ (2 * z) = -Complex.I * theta11 τ z := by
  have hm : (0 : ℝ) < 1 / 2 := by norm_num
  rw [kacWakimotoAltTheta_eq_jacobiThetaChar (1 / 2) hm τ (2 * z),
    show scalePos (2 * (1 / 2)) (mul_pos two_pos hm) τ = τ by ext; simp,
    show ((1 / 2 : ℝ) : ℂ) / (2 * ((1 / 2 : ℝ) : ℂ)) = 1 / 2 by push_cast; ring,
    show ((1 / 2 : ℝ) : ℂ) * (2 * z) = z by push_cast; ring,
    show -π * Complex.I * ((1 / 2 : ℝ) : ℂ) / (2 * ((1 / 2 : ℝ) : ℂ)) =
      -π / 2 * Complex.I by push_cast; ring,
    Complex.exp_neg_pi_div_two_mul_I, theta11_def]

private lemma kacWakimotoAltTheta_add_int_two_mul (x : ℝ) {m : ℝ} (hm : m ≠ 0) (k : ℤ)
    (τ : ℍ) (w : ℂ) :
    kacWakimotoAltTheta (x + (k : ℝ) * (2 * m)) m τ w =
      (-1 : ℂ) ^ k * kacWakimotoAltTheta x m τ w := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show x + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * m) =
        (x + ((n : ℤ) : ℝ) * (2 * m)) + 2 * m by push_cast; ring,
      kacWakimotoAltTheta_add_two_mul _ hm, ih, zpow_add₀ (by norm_num), zpow_one]
    ring
  | pred n ih =>
    set k' : ℤ := -(n : ℤ) - 1
    have hk1 : k' + 1 = -(n : ℤ) := by omega
    have hstep := kacWakimotoAltTheta_add_two_mul (x + (k' : ℝ) * (2 * m)) hm τ w
    rw [show (x + (k' : ℝ) * (2 * m)) + 2 * m =
        x + ((-(n : ℤ) : ℤ) : ℝ) * (2 * m) by rw [← hk1]; push_cast; ring,
      ih, show (-1 : ℂ) ^ (-(n : ℤ) : ℤ) = -((-1 : ℂ) ^ k') by
        rw [← hk1, zpow_add₀ (by norm_num), zpow_one]; ring] at hstep
    linear_combination hstep

/-- Half-integer index alternating Kac–Wakimoto theta specialization at level $1/2$:
$\theta_{k + 1/2, 1/2}^{(-)}(\tau, 2z) = -i\,(-1)^k\,\theta_{11}(\tau, z)$. -/
theorem kacWakimotoAltTheta_half_add_int (k : ℤ) (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta (k + 1 / 2) (1 / 2) τ (2 * z) =
      -Complex.I * (-1 : ℂ) ^ k * theta11 τ z := by
  rw [show (k : ℝ) + 1 / 2 = 1 / 2 + (k : ℝ) * (2 * (1 / 2)) by ring,
    kacWakimotoAltTheta_add_int_two_mul (1 / 2) (by norm_num) k τ (2 * z),
    kacWakimotoAltTheta_half_half]
  ring

/-! ### 2. The $\widehat{\mathrm{sl}}(2|1)$ Denominator Identity via Liouville's Theorem -/

private lemma differentiable_of_shift_laws {A : ℂ → ℂ} (τ : ℍ) (z₂ : ℂ)
    (h1 : ∀ z, A (z + 1) = -A z)
    (hτ : ∀ z, A (z + τ) = -cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * (z + z₂)) * A z)
    (h0 : DifferentiableAt ℂ A 0)
    (hoff : ∀ z ∉ τ.periodPair.lattice, DifferentiableAt ℂ A z) :
    Differentiable ℂ A := by
  have hshift1 : ∀ z, DifferentiableAt ℂ A z ↔ DifferentiableAt ℂ A (z + 1) := fun z ↦ by
    constructor
    · intro hz
      have heq : A = fun w ↦ -A (w - 1) := funext fun w ↦ by
        have := h1 (w - 1); rwa [sub_add_cancel] at this
      rw [heq]
      exact ((hz.hasDerivAt.comp_of_eq (z + 1) ((hasDerivAt_id (z + 1)).sub_const 1)
        (by dsimp only [id_eq]; ring)).differentiableAt).neg
    · intro hz1
      have heq : A = fun w ↦ -A (w + 1) := funext fun w ↦ by linear_combination h1 w
      rw [heq]
      exact (hz1.comp z (differentiableAt_id.add_const 1)).neg
  let E : ℂ → ℂ := fun w ↦ -cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * (w + z₂))
  have hE_diff : Differentiable ℂ E := by dsimp only [E]; fun_prop
  have hE_ne : ∀ w, E w ≠ 0 := fun w ↦ neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have hshiftτ : ∀ z, DifferentiableAt ℂ A z ↔ DifferentiableAt ℂ A (z + τ) := fun z ↦ by
    constructor
    · intro hz
      have heq : A = fun w ↦ E (w - τ) * A (w - τ) := funext fun w ↦ by
        simpa only [E, sub_add_cancel] using hτ (w - τ)
      rw [heq]
      exact (hE_diff.differentiableAt.comp (z + τ) (differentiableAt_id.sub_const _)).mul
        ((hz.hasDerivAt.comp_of_eq (z + τ) ((hasDerivAt_id (z + τ)).sub_const (τ : ℂ))
          (by dsimp only [id_eq]; ring)).differentiableAt)
    · intro hzτ
      have heq : A = fun w ↦ (E w)⁻¹ * A (w + τ) := funext fun w ↦ by
        rw [hτ w, inv_mul_cancel_left₀ (hE_ne w)]
      rw [heq]
      exact (hE_diff.differentiableAt.inv (hE_ne z)).mul
        (hzτ.comp z (differentiableAt_id.add_const _))
  have hm_diff : ∀ m : ℤ, DifferentiableAt ℂ A ((m : ℂ) * (τ : ℂ)) := fun m ↦ by
    induction m using Int.induction_on with
    | zero => simpa using h0
    | succ k ih =>
      rw [show (((k : ℤ) + 1 : ℤ) : ℂ) * (τ : ℂ) = ((k : ℤ) : ℂ) * (τ : ℂ) + (τ : ℂ) by
        push_cast; ring]
      exact (hshiftτ _).mp ih
    | pred k ih =>
      have hprev : ((-(k : ℤ) - 1 : ℤ) : ℂ) * (τ : ℂ) + (τ : ℂ) =
          ((-(k : ℤ) : ℤ) : ℂ) * (τ : ℂ) := by push_cast; ring
      exact (hshiftτ _).mpr (by rwa [hprev])
  have hmn_diff : ∀ (m n : ℤ), DifferentiableAt ℂ A ((m : ℂ) * (τ : ℂ) + (n : ℂ)) := fun m n ↦ by
    induction n using Int.induction_on with
    | zero => simpa using hm_diff m
    | succ k ih =>
      rw [show (m : ℂ) * (τ : ℂ) + (((k : ℤ) + 1 : ℤ) : ℂ) =
        ((m : ℂ) * (τ : ℂ) + ((k : ℤ) : ℂ)) + 1 by push_cast; ring]
      exact (hshift1 _).mp ih
    | pred k ih =>
      have hprev : ((m : ℂ) * (τ : ℂ) + ((-(k : ℤ) - 1 : ℤ) : ℂ)) + 1 =
          (m : ℂ) * (τ : ℂ) + ((-(k : ℤ) : ℤ) : ℂ) := by push_cast; ring
      exact (hshift1 _).mpr (by rwa [hprev])
  intro z
  by_cases hz : z ∈ τ.periodPair.lattice
  · obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hz
    simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hmn
    rw [← hmn]
    exact hmn_diff m n
  · exact hoff z hz

private lemma differentiableAt_appellPhi_zero_aux (τ : ℍ) {z₂ : ℂ}
    (hz₂ : z₂ ∉ τ.periodPair.lattice) {A : ℂ → ℂ} (hA0 : A 0 = 0)
    (hA_eq : ∀ w ∉ τ.periodPair.lattice, A w = theta11 τ w * appellPhi 1 1 0 τ w z₂ 0 +
      Complex.I * η (τ : ℂ) ^ 3 * theta11 τ (w + z₂) / theta11 τ z₂) :
    DifferentiableAt ℂ A 0 := by
  set L := τ.periodPair
  have hθz₂ : theta11 τ z₂ ≠ 0 := mt (theta11_eq_zero_iff τ z₂).mp hz₂
  let g : ℂ → ℂ := fun w ↦ 1 - cexp (2 * π * Complex.I * w)
  let R : ℂ → ℂ := fun w ↦ appellPhi1 1 1 0 τ w z₂ 0 - (g w)⁻¹
  have hg_an : AnalyticAt ℂ g 0 := by
    have hg_d : Differentiable ℂ g := by dsimp only [g]; fun_prop
    exact hg_d.analyticAt 0
  have hg_deriv : HasDerivAt g (-2 * π * Complex.I) 0 := by
    simpa [g] using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * π * Complex.I)).cexp.const_sub 1
  have hdg0 : dslope g 0 0 ≠ 0 := by
    rw [dslope_same, hg_deriv.deriv]
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let Q : ℂ → ℂ := fun w ↦
    dslope (theta11 τ) 0 w / dslope g 0 w +
      theta11 τ w * (R w - appellPhi2 1 1 0 τ w z₂ 0) +
      Complex.I * η (τ : ℂ) ^ 3 * theta11 τ (w + z₂) / theta11 τ z₂
  have hQ_diff : DifferentiableAt ℂ Q 0 :=
    ((((differentiable_theta11 τ).analyticAt 0).dslope 0).differentiableAt.div
      (hg_an.dslope 0).differentiableAt hdg0).add
      ((differentiable_theta11 τ 0).mul
        ((appellPhi1_sub_pole_differentiableAt_zero τ z₂).sub
          (differentiable_appellPhi2 1 one_pos 0 τ z₂ 0 0))) |>.add
      (((differentiable_theta11 τ).comp
        (differentiable_id.add_const z₂)).differentiableAt.const_mul
        (Complex.I * η (τ : ℂ) ^ 3) |>.div_const _)
  refine hQ_diff.congr_of_eventuallyEq ?_
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with w hw
  by_cases hw0 : w = 0
  · subst hw0
    simp only [hA0, Q, dslope_same, deriv_theta11_zero_eq,
      hg_deriv.deriv, theta11_zero, zero_mul, add_zero, zero_add]
    have h2pi : (2 * π : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [h2pi, Complex.I_ne_zero, hθz₂]
    rw [Complex.I_sq]; ring
  · have hwnot : w ∉ L.lattice := fun h ↦ hw ⟨h, hw0⟩
    have hgw : g w ≠ 0 := by
      simpa [g] using one_sub_exp_add_int_mul_ne_zero hwnot 0
    have hg0 : g 0 = 0 := by simp [g]
    simp only [hA_eq w hwnot, Q, R, dslope_of_ne _ hw0, slope_def_field,
      theta11_zero, hg0, sub_zero, div_div_div_cancel_right₀ hw0, appellPhi_def]
    field_simp [hgw, hθz₂]; ring

/-- **$\widehat{\mathrm{sl}}(2|1)$ denominator identity**: for $\tau \in \mathbb{H}$ and
$z_1, z_2 \notin \mathbb{Z}\tau + \mathbb{Z}$,
$\Phi^{[1,0]}(\tau, z_1, z_2, 0) =
-i\,\eta(\tau)^3\,\theta_{11}(\tau, z_1 + z_2) / (\theta_{11}(\tau, z_1)\,\theta_{11}(\tau, z_2))$.
-/
theorem appellPhi_one_zero_eq (τ : ℍ) {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ τ.periodPair.lattice)
    (hz₂ : z₂ ∉ τ.periodPair.lattice) :
    appellPhi 1 1 0 τ z₁ z₂ 0 =
      -Complex.I * η (τ : ℂ) ^ 3 * theta11 τ (z₁ + z₂) / (theta11 τ z₁ * theta11 τ z₂) := by
  classical
  set L := τ.periodPair
  have hθz₁ : theta11 τ z₁ ≠ 0 := mt (theta11_eq_zero_iff τ z₁).mp hz₁
  have hθz₂ : theta11 τ z₂ ≠ 0 := mt (theta11_eq_zero_iff τ z₂).mp hz₂
  let A : ℂ → ℂ := fun w ↦
    if w ∈ L.lattice then 0
    else theta11 τ w * appellPhi 1 1 0 τ w z₂ 0 +
      Complex.I * η (τ : ℂ) ^ 3 * theta11 τ (w + z₂) / theta11 τ z₂
  have hA_one : ∀ w, A (w + 1) = -A w := fun w ↦ by
    have h1mem : (1 : ℂ) ∈ L.lattice := τ.one_mem_lattice_periodPair
    by_cases hw : w ∈ L.lattice
    · simp [A, hw, L.lattice.add_mem hw h1mem]
    · have hw1 : w + 1 ∉ L.lattice := fun h ↦ hw ((L.lattice.add_mem_iff_left h1mem).mp h)
      simp only [A, hw, hw1, ↓reduceIte, theta11_add_one, appellPhi_one_zero_add_one,
        show w + 1 + z₂ = (w + z₂) + 1 by ring]
      ring
  have hA_tau : ∀ w, A (w + τ) =
      -cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * (w + z₂)) * A w := fun w ↦ by
    have hτmem : (τ : ℂ) ∈ L.lattice := τ.coe_mem_lattice_periodPair
    by_cases hw : w ∈ L.lattice
    · simp [A, hw, L.lattice.add_mem hw hτmem]
    · have hwτ : w + (τ : ℂ) ∉ L.lattice := fun h ↦ hw ((L.lattice.add_mem_iff_left hτmem).mp h)
      have hphiτ : appellPhi 1 1 0 τ (w + (τ : ℂ)) z₂ 0 =
          cexp (-2 * π * Complex.I * z₂) * appellPhi 1 1 0 τ w z₂ 0 := by
        have h := appellPhi_one_zero_add_tau τ hw hz₂
        apply mul_left_cancel₀ (Complex.exp_ne_zero (2 * π * Complex.I * z₂))
        rw [h, ← mul_assoc, ← Complex.exp_add,
          show 2 * π * Complex.I * z₂ + -2 * π * Complex.I * z₂ = 0 by ring,
          Complex.exp_zero, one_mul]
      have hexp : cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * w) *
          cexp (-2 * π * Complex.I * z₂) =
          cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * (w + z₂)) := by
        rw [← Complex.exp_add]; congr 1; ring
      simp only [A, hw, hwτ, ↓reduceIte, theta11_add_tau, hphiτ,
        show w + (τ : ℂ) + z₂ = (w + z₂) + (τ : ℂ) by ring]
      linear_combination -(theta11 τ w * appellPhi 1 1 0 τ w z₂ 0) * hexp
  have hA_off : ∀ w ∉ L.lattice, DifferentiableAt ℂ A w := fun w hw ↦ by
    have hd : DifferentiableAt ℂ
        (fun u ↦ theta11 τ u * appellPhi 1 1 0 τ u z₂ 0 +
          Complex.I * η (τ : ℂ) ^ 3 * theta11 τ (u + z₂) / theta11 τ z₂) w :=
      ((differentiable_theta11 τ w).mul
        ((differentiableOn_appellPhi 1 one_pos 0 τ z₂ 0).differentiableAt
          (L.isClosed_lattice.isOpen_compl.mem_nhds hw))).add
        (((differentiable_theta11 τ).comp
          (differentiable_id.add_const z₂)).differentiableAt.const_mul
          (Complex.I * η (τ : ℂ) ^ 3) |>.div_const _)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hw] with u hu
    simp [A, show u ∉ L.lattice from hu]
  have hA_zero : DifferentiableAt ℂ A 0 :=
    differentiableAt_appellPhi_zero_aux τ hz₂ (by simp [A, L.lattice.zero_mem])
      (fun w hw ↦ by simp [A, show w ∉ L.lattice from hw])
  have hA_diff : Differentiable ℂ A :=
    differentiable_of_shift_laws τ z₂ hA_one hA_tau hA_zero hA_off
  have hneg_z₂ : -z₂ ∉ L.lattice := fun h ↦ hz₂ (by simpa using L.lattice.neg_mem h)
  have hA_neg_z₂ : A (-z₂) = 0 := by simp [A, hneg_z₂]
  let B : ℂ → ℂ := fun w ↦ theta11 τ (w + z₂)
  have hB_diff : Differentiable ℂ B :=
    (differentiable_theta11 τ).comp (differentiable_id.add_const z₂)
  have hB_zero : B (-z₂) = 0 := by simp [B]
  have hdB : HasDerivAt B (deriv (theta11 τ) 0) (-z₂) := by
    have h1 := (differentiable_theta11 τ (-z₂ + z₂)).hasDerivAt.comp (-z₂)
      ((hasDerivAt_id (-z₂)).add_const z₂)
    simpa only [Function.comp_def, id_eq, neg_add_cancel, mul_one] using h1
  have hb_ne : deriv (theta11 τ) 0 ≠ 0 := deriv_theta11_zero_ne_zero τ
  let c₀ : ℂ := deriv A (-z₂) / deriv (theta11 τ) 0
  let H : ℂ → ℂ := fun w ↦ if w + z₂ ∈ L.lattice then c₀ else A w / B w
  have hH_per_one : Function.Periodic H 1 := fun w ↦ by
    have h1mem : (1 : ℂ) ∈ L.lattice := τ.one_mem_lattice_periodPair
    have hadd : w + 1 + z₂ = (w + z₂) + 1 := by ring
    by_cases hw : w + z₂ ∈ L.lattice
    · simp only [H, hw, ↓reduceIte, hadd, L.lattice.add_mem hw h1mem]
    · have hw1 : w + 1 + z₂ ∉ L.lattice := by
        rw [hadd]; exact fun h ↦ hw ((L.lattice.add_mem_iff_left h1mem).mp h)
      have hB1 : B (w + 1) = -B w := by
        simp only [B, hadd, theta11_add_one]
      simp only [H, hw, hw1, ↓reduceIte, hA_one, hB1, neg_div_neg_eq]
  have hH_per_tau : Function.Periodic H τ := fun w ↦ by
    have hτmem : (τ : ℂ) ∈ L.lattice := τ.coe_mem_lattice_periodPair
    have hadd : w + (τ : ℂ) + z₂ = (w + z₂) + (τ : ℂ) := by ring
    by_cases hw : w + z₂ ∈ L.lattice
    · simp only [H, hw, ↓reduceIte, hadd, L.lattice.add_mem hw hτmem]
    · have hwτ : w + (τ : ℂ) + z₂ ∉ L.lattice := by
        rw [hadd]; exact fun h ↦ hw ((L.lattice.add_mem_iff_left hτmem).mp h)
      have hE_ne : -cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * (w + z₂)) ≠ 0 :=
        neg_ne_zero.mpr (Complex.exp_ne_zero _)
      have hBτ : B (w + τ) =
          -cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * (w + z₂)) * B w := by
        simp only [B, hadd, theta11_add_tau]
      simp only [H, hw, hwτ, ↓reduceIte, hA_tau, hBτ, mul_div_mul_left _ _ hE_ne]
  have hH_per : ∀ u ∈ L.lattice, Function.Periodic H u := fun u hu ↦ by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
    simp only [L, periodPair_ω₁, periodPair_ω₂]
    exact hH_per_tau.int_mul_add_int_mul hH_per_one m n
  have hH_neg_z₂ : DifferentiableAt ℂ H (-z₂) := by
    have hdA : HasDerivAt A (c₀ * deriv (theta11 τ) 0) (-z₂) := by
      rw [show c₀ * deriv (theta11 τ) 0 = deriv A (-z₂) from div_mul_cancel₀ _ hb_ne]
      exact (hA_diff (-z₂)).hasDerivAt
    refine TauCeti.differentiableAt_of_eventuallyEq_div (hA_diff.analyticAt (-z₂))
      (hB_diff.analyticAt (-z₂)) hA_neg_z₂ hB_zero hdA hdB hb_ne
      (by simp [H, L.lattice.zero_mem]) ?_
    have hcont : ContinuousAt (fun x ↦ x + z₂) (-z₂) := continuousAt_id.add continuousAt_const
    have hmem0 : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (-z₂ + z₂) := by
      simpa only [neg_add_cancel] using L.compl_lattice_sdiff_singleton_mem_nhds 0
    filter_upwards [nhdsWithin_le_nhds (hcont.eventually hmem0), self_mem_nhdsWithin] with
      x hx hxne
    have hxne' : x ≠ -z₂ := hxne
    have hx0 : x + z₂ ≠ 0 := fun h ↦ hxne' (by linear_combination h)
    have hxnot : x + z₂ ∉ L.lattice := fun h ↦ hx ⟨h, hx0⟩
    simp [H, hxnot]
  have hH_diff : Differentiable ℂ H := fun x ↦ by
    by_cases hx : x + z₂ ∈ L.lattice
    · have heq : H = fun y ↦ H (y - (x + z₂)) := funext fun y ↦ by
        rw [← hH_per (x + z₂) hx (y - (x + z₂)), sub_add_cancel]
      rw [heq]
      exact (hH_neg_z₂.hasDerivAt.comp_of_eq x ((hasDerivAt_id x).sub_const (x + z₂))
        (by dsimp only [id_eq]; ring)).differentiableAt
    · have hBx : B x ≠ 0 := mt (theta11_eq_zero_iff τ (x + z₂)).mp hx
      refine ((hA_diff x).div (hB_diff x) hBx).congr_of_eventuallyEq ?_
      have hopen : IsOpen ((fun y ↦ y + z₂) ⁻¹' (L.lattice : Set ℂ)ᶜ) :=
        L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp [H, show y + z₂ ∉ L.lattice from hy]
  have hH_zero_val : H 0 = 0 := by
    simp [H, hz₂, A, L.lattice.zero_mem]
  have hH_eq_zero : ∀ w : ℂ, H w = 0 := fun w ↦ by
    have := hH_diff.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic L.lattice H hH_diff.continuous
        fun y u hu ↦ hH_per u hu y).isBounded w 0
    rwa [hH_zero_val] at this
  have hA_off_z₂ : ∀ w, w + z₂ ∉ L.lattice → A w = 0 := fun w hw ↦ by
    have hBw : B w ≠ 0 := mt (theta11_eq_zero_iff τ (w + z₂)).mp hw
    have hHw := hH_eq_zero w
    simp only [H, hw, ↓reduceIte] at hHw
    exact (div_eq_zero_iff.mp hHw).resolve_right hBw
  have hA_all_zero : ∀ w : ℂ, A w = 0 := fun w ↦ by
    by_cases hw : w + z₂ ∈ L.lattice
    · have hev : ∀ᶠ u in 𝓝[≠] w, A u = 0 := by
        have hnhds := (continuousAt_id.add continuousAt_const).eventually
          (L.compl_lattice_sdiff_singleton_mem_nhds (w + z₂))
        filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with u hu hune
        have hune' : u ≠ w := hune
        have hne' : u + z₂ ≠ w + z₂ := fun h ↦ hune' (add_right_cancel h)
        exact hA_off_z₂ u (fun h ↦ hu ⟨h, hne'⟩)
      exact tendsto_nhds_unique
        (hA_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    · exact hA_off_z₂ w hw
  have hAz₁ := hA_all_zero z₁
  simp only [A, hz₁, ↓reduceIte] at hAz₁
  apply mul_left_cancel₀ hθz₁
  field_simp [hθz₁, hθz₂] at hAz₁ ⊢
  linear_combination hAz₁

/-! ### 3. The $\widehat{\mathrm{osp}}(3|2)$ Denominator Identity -/

private lemma half_notMem_scalePos_half_lattice {τ : ℍ} {w : ℂ} (hw : w ∉ τ.periodPair.lattice) :
    w / 2 ∉ (scalePos (1 / 2) (by norm_num) τ).periodPair.lattice := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, coe_scalePos, mul_one] at hmn
  apply hw
  rw [show w = (m : ℂ) * (τ : ℂ) + ((2 * n : ℤ) : ℂ) by
    push_cast at hmn ⊢; linear_combination -2 * hmn]
  exact intCast_mul_add_intCast_mem_lattice_periodPair τ m (2 * n)

private lemma add_one_div_two_notMem_scalePos_half_lattice {τ : ℍ} {w : ℂ}
    (hw : w ∉ τ.periodPair.lattice) :
    (w + 1) / 2 ∉ (scalePos (1 / 2) (by norm_num) τ).periodPair.lattice := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, coe_scalePos, mul_one] at hmn
  apply hw
  rw [show w = (m : ℂ) * (τ : ℂ) + ((2 * n - 1 : ℤ) : ℂ) by
    push_cast at hmn ⊢; linear_combination -2 * hmn]
  exact intCast_mul_add_intCast_mem_lattice_periodPair τ m (2 * n - 1)

/-- **$\widehat{\mathrm{osp}}(3|2)$ denominator identity**: for $\tau \in \mathbb{H}$ and
$z_1, z_2, (z_1 + z_2)/2 \notin \mathbb{Z}\tau + \mathbb{Z}$,
$\Phi^{(-)[1/2, 1/2]\ast}(\tau, z_1, z_2, 0) =
i\,\eta(\tau)^3\,\theta_{11}(\tau, z_1 + z_2)\,\theta_{11}(\tau, (z_1 - z_2)/2) /
(\theta_{11}(\tau, z_1)\,\theta_{11}(\tau, z_2)\,\theta_{11}(\tau, (z_1 + z_2)/2))$. -/
theorem appellPhiStar_neg_half_half_eq (τ : ℍ) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∉ τ.periodPair.lattice) (hz₂ : z₂ ∉ τ.periodPair.lattice)
    (hz₁₂ : (z₁ + z₂) / 2 ∉ τ.periodPair.lattice) :
    appellPhiStar (-1) (1 / 2) (1 / 2) τ z₁ z₂ 0 =
      Complex.I * η (τ : ℂ) ^ 3 * theta11 τ (z₁ + z₂) * theta11 τ ((z₁ - z₂) / 2) /
        (theta11 τ z₁ * theta11 τ z₂ * theta11 τ ((z₁ + z₂) / 2)) := by
  let τ' : ℍ := scalePos (1 / 2) (by norm_num) τ
  have hτ'_eq : (⟨(τ : ℂ) / 2, by simpa using half_pos τ.im_pos⟩ : ℍ) = τ' := by
    ext; simp [τ', coe_scalePos]; ring
  have hτ'_coe : (τ' : ℂ) = (τ : ℂ) / 2 := by simp [τ', coe_scalePos]; ring
  have hτ'_two : scalePos 2 two_pos τ' = τ := by
    dsimp only [τ']; rw [scalePos_scalePos]; ext; simp
  set u := z₁ / 2
  set v := z₂ / 2
  set w := (z₁ + z₂) / 2
  have hu : u ∉ τ'.periodPair.lattice := half_notMem_scalePos_half_lattice hz₁
  have hv : v ∉ τ'.periodPair.lattice := half_notMem_scalePos_half_lattice hz₂
  have hu1 : (z₁ + 1) / 2 ∉ τ'.periodPair.lattice :=
    add_one_div_two_notMem_scalePos_half_lattice hz₁
  have hv1 : (z₂ + 1) / 2 ∉ τ'.periodPair.lattice :=
    add_one_div_two_notMem_scalePos_half_lattice hz₂
  have h11u : theta11 τ' u ≠ 0 := mt (theta11_eq_zero_iff τ' u).mp hu
  have h11v : theta11 τ' v ≠ 0 := mt (theta11_eq_zero_iff τ' v).mp hv
  have h10u : theta10 τ' u ≠ 0 := by
    have h : theta11 τ' (u + 1 / 2) ≠ 0 := by
      rw [show u + 1 / 2 = (z₁ + 1) / 2 by dsimp only [u]; ring]
      exact mt (theta11_eq_zero_iff τ' _).mp hu1
    rwa [theta11_add_half, neg_ne_zero] at h
  have h10v : theta10 τ' v ≠ 0 := by
    have h : theta11 τ' (v + 1 / 2) ≠ 0 := by
      rw [show v + 1 / 2 = (z₂ + 1) / 2 by dsimp only [v]; ring]
      exact mt (theta11_eq_zero_iff τ' _).mp hv1
    rwa [theta11_add_half, neg_ne_zero] at h
  have hθz₁ : theta11 τ z₁ ≠ 0 := mt (theta11_eq_zero_iff τ z₁).mp hz₁
  have hθz₂ : theta11 τ z₂ ≠ 0 := mt (theta11_eq_zero_iff τ z₂).mp hz₂
  have hθw : theta11 τ w ≠ 0 := mt (theta11_eq_zero_iff τ w).mp hz₁₂
  have hη : η (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
  have hηh : η ((τ : ℂ) / 2) ≠ 0 := ModularForm.eta_ne_zero (by simpa using τ.im_pos)
  have hred := two_mul_appellPhiStar_neg_half_half τ hz₁ hz₂
  rw [hτ'_eq, appellPhi_one_zero_eq τ' hu hv1, appellPhi_one_zero_eq τ' hu1 hv, hτ'_coe,
    show z₁ / 2 + (z₂ + 1) / 2 = w + 1 / 2 by dsimp only [w]; ring,
    show (z₁ + 1) / 2 + z₂ / 2 = w + 1 / 2 by dsimp only [w]; ring,
    show (z₂ + 1) / 2 = v + 1 / 2 by dsimp only [v]; ring,
    show (z₁ + 1) / 2 = u + 1 / 2 by dsimp only [u]; ring,
    theta11_add_half, theta11_add_half, theta11_add_half] at hred
  have hbil := theta11_half_mul_theta10_half_sub τ u v
  change theta11 τ' u * theta10 τ' v - theta10 τ' u * theta11 τ' v =
    2 * theta01 τ (u + v) * theta11 τ (u - v) at hbil
  rw [show u + v = w by dsimp only [u, v, w]; ring,
    show u - v = (z₁ - z₂) / 2 by dsimp only [u, v]; ring] at hbil
  have hdupu : theta11 τ' u * theta10 τ' u = theta01 τ 0 * theta11 τ z₁ := by
    have h := theta11_mul_theta10_eq τ' u
    rwa [hτ'_two, show 2 * u = z₁ by dsimp only [u]; ring] at h
  have hdupv : theta11 τ' v * theta10 τ' v = theta01 τ 0 * theta11 τ z₂ := by
    have h := theta11_mul_theta10_eq τ' v
    rwa [hτ'_two, show 2 * v = z₂ by dsimp only [v]; ring] at h
  have htriple : theta10 τ' w * theta01 τ w * theta11 τ w =
      η (τ : ℂ) * η ((τ : ℂ) / 2) * theta11 τ (z₁ + z₂) := by
    simpa only [show 2 * w = z₁ + z₂ by dsimp only [w]; ring] using
      theta10_half_mul_theta01_mul_theta11 τ w
  have h01 : theta01 τ 0 = η ((τ : ℂ) / 2) ^ 2 / η (τ : ℂ) := theta01_zero_eq_eta τ
  apply mul_left_cancel₀ two_ne_zero
  rw [hred]
  have hcomb : -Complex.I * η ((τ : ℂ) / 2) ^ 3 * -theta10 τ' w /
        (theta11 τ' u * -theta10 τ' v) -
      -Complex.I * η ((τ : ℂ) / 2) ^ 3 * -theta10 τ' w /
        (-theta10 τ' u * theta11 τ' v) =
      -Complex.I * η ((τ : ℂ) / 2) ^ 3 * theta10 τ' w *
        (theta10 τ' u * theta11 τ' v - theta11 τ' u * theta10 τ' v) /
        ((theta11 τ' u * theta10 τ' u) * (theta11 τ' v * theta10 τ' v)) := by
    field_simp [h11u, h10u, h11v, h10v]; ring
  rw [hcomb, show theta10 τ' u * theta11 τ' v - theta11 τ' u * theta10 τ' v =
      -(2 * theta01 τ w * theta11 τ ((z₁ - z₂) / 2)) by linear_combination -hbil,
    hdupu, hdupv, h01]
  have hnum : -Complex.I * η ((τ : ℂ) / 2) ^ 3 * theta10 τ' w *
        -(2 * theta01 τ w * theta11 τ ((z₁ - z₂) / 2)) * theta11 τ w =
      2 * Complex.I * η (τ : ℂ) * η ((τ : ℂ) / 2) ^ 4 * theta11 τ (z₁ + z₂) *
        theta11 τ ((z₁ - z₂) / 2) := by
    linear_combination
      (2 * Complex.I * η ((τ : ℂ) / 2) ^ 3 * theta11 τ ((z₁ - z₂) / 2)) * htriple
  have h01_ne : η ((τ : ℂ) / 2) ^ 2 / η (τ : ℂ) ≠ 0 := div_ne_zero (pow_ne_zero 2 hηh) hη
  rw [← mul_div_mul_right _ _ hθw, hnum]
  field_simp [h01_ne, hθz₁, hθz₂, hθw, hη, hηh]

/-! ### 4. Concrete Non-Vacuity Witness at $\tau = i, z_1 = 1/3, z_2 = 1/4$ -/

private lemma ofReal_notMem_I_lattice_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (x : ℂ) ∉ _root_.UpperHalfPlane.I.periodPair.lattice := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, coe_I, mul_one] at hmn
  have hm0 : m = 0 := by
    exact_mod_cast (by simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hmn)
  have hre : (n : ℝ) = x := by
    have := congrArg Complex.re hmn; simpa [hm0] using this
  have hn0 : 0 < n := by exact_mod_cast (hre.symm ▸ hx0 : (0 : ℝ) < n)
  have hn1 : n < 1 := by exact_mod_cast (hre.symm ▸ hx1 : (n : ℝ) < 1)
  omega

/-- Concrete non-vacuity witness at $\tau = i$, $z_1 = 1 / 3$, $z_2 = 1 / 4$ instantiating
both `PaperLib.UpperHalfPlane.appellPhi_one_zero_eq` and
`PaperLib.UpperHalfPlane.appellPhiStar_neg_half_half_eq`
with nonvanishing denominators and values. -/
private theorem appellPhi_denominator_I_witness :
    theta11 _root_.UpperHalfPlane.I (1 / 3) * theta11 _root_.UpperHalfPlane.I (1 / 4) ≠ 0 ∧
    theta11 _root_.UpperHalfPlane.I (1 / 3) * theta11 _root_.UpperHalfPlane.I (1 / 4) *
      theta11 _root_.UpperHalfPlane.I ((1 / 3 + 1 / 4) / 2) ≠ 0 ∧
    appellPhi 1 1 0 _root_.UpperHalfPlane.I (1 / 3) (1 / 4) 0 =
      -Complex.I * η Complex.I ^ 3 * theta11 _root_.UpperHalfPlane.I (1 / 3 + 1 / 4) /
        (theta11 _root_.UpperHalfPlane.I (1 / 3) * theta11 _root_.UpperHalfPlane.I (1 / 4)) ∧
    appellPhiStar (-1) (1 / 2) (1 / 2) _root_.UpperHalfPlane.I (1 / 3) (1 / 4) 0 =
      Complex.I * η Complex.I ^ 3 * theta11 _root_.UpperHalfPlane.I (1 / 3 + 1 / 4) *
        theta11 _root_.UpperHalfPlane.I ((1 / 3 - 1 / 4) / 2) /
        (theta11 _root_.UpperHalfPlane.I (1 / 3) * theta11 _root_.UpperHalfPlane.I (1 / 4) *
          theta11 _root_.UpperHalfPlane.I ((1 / 3 + 1 / 4) / 2)) ∧
    appellPhi 1 1 0 _root_.UpperHalfPlane.I (1 / 3) (1 / 4) 0 ≠ 0 ∧
    appellPhiStar (-1) (1 / 2) (1 / 2) _root_.UpperHalfPlane.I (1 / 3) (1 / 4) 0 ≠ 0 := by
  have hz₁ : (1 / 3 : ℂ) ∉ _root_.UpperHalfPlane.I.periodPair.lattice := by
    simpa using ofReal_notMem_I_lattice_of_mem_Ioo (x := 1 / 3) (by norm_num) (by norm_num)
  have hz₂ : (1 / 4 : ℂ) ∉ _root_.UpperHalfPlane.I.periodPair.lattice := by
    simpa using ofReal_notMem_I_lattice_of_mem_Ioo (x := 1 / 4) (by norm_num) (by norm_num)
  have hz₁₂ : ((1 / 3 : ℂ) + 1 / 4) / 2 ∉ _root_.UpperHalfPlane.I.periodPair.lattice := by
    rw [← show ((7 / 24 : ℝ) : ℂ) = ((1 / 3 : ℂ) + 1 / 4) / 2 by push_cast; ring]
    exact ofReal_notMem_I_lattice_of_mem_Ioo (x := 7 / 24) (by norm_num) (by norm_num)
  have hsum : (1 / 3 : ℂ) + 1 / 4 ∉ _root_.UpperHalfPlane.I.periodPair.lattice := by
    rw [← show ((7 / 12 : ℝ) : ℂ) = (1 / 3 : ℂ) + 1 / 4 by push_cast; ring]
    exact ofReal_notMem_I_lattice_of_mem_Ioo (x := 7 / 12) (by norm_num) (by norm_num)
  have hdiff : ((1 / 3 : ℂ) - 1 / 4) / 2 ∉ _root_.UpperHalfPlane.I.periodPair.lattice := by
    rw [← show ((1 / 24 : ℝ) : ℂ) = ((1 / 3 : ℂ) - 1 / 4) / 2 by push_cast; ring]
    exact ofReal_notMem_I_lattice_of_mem_Ioo (x := 1 / 24) (by norm_num) (by norm_num)
  have hθ₁ : theta11 _root_.UpperHalfPlane.I (1 / 3) ≠ 0 := mt (theta11_eq_zero_iff _ _).mp hz₁
  have hθ₂ : theta11 _root_.UpperHalfPlane.I (1 / 4) ≠ 0 := mt (theta11_eq_zero_iff _ _).mp hz₂
  have hθ₁₂ : theta11 _root_.UpperHalfPlane.I (((1 / 3 : ℂ) + 1 / 4) / 2) ≠ 0 :=
    mt (theta11_eq_zero_iff _ _).mp hz₁₂
  have hθs : theta11 _root_.UpperHalfPlane.I ((1 / 3 : ℂ) + 1 / 4) ≠ 0 :=
    mt (theta11_eq_zero_iff _ _).mp hsum
  have hθd : theta11 _root_.UpperHalfPlane.I (((1 / 3 : ℂ) - 1 / 4) / 2) ≠ 0 :=
    mt (theta11_eq_zero_iff _ _).mp hdiff
  have hηI : η Complex.I ≠ 0 := ModularForm.eta_ne_zero (by simp)
  have heq₁ : appellPhi 1 1 0 _root_.UpperHalfPlane.I (1 / 3) (1 / 4) 0 =
      -Complex.I * η Complex.I ^ 3 * theta11 _root_.UpperHalfPlane.I (1 / 3 + 1 / 4) /
        (theta11 _root_.UpperHalfPlane.I (1 / 3) * theta11 _root_.UpperHalfPlane.I (1 / 4)) := by
    simpa only [coe_I] using appellPhi_one_zero_eq _root_.UpperHalfPlane.I hz₁ hz₂
  have heq₂ : appellPhiStar (-1) (1 / 2) (1 / 2) _root_.UpperHalfPlane.I (1 / 3) (1 / 4) 0 =
      Complex.I * η Complex.I ^ 3 * theta11 _root_.UpperHalfPlane.I (1 / 3 + 1 / 4) *
        theta11 _root_.UpperHalfPlane.I ((1 / 3 - 1 / 4) / 2) /
        (theta11 _root_.UpperHalfPlane.I (1 / 3) * theta11 _root_.UpperHalfPlane.I (1 / 4) *
          theta11 _root_.UpperHalfPlane.I ((1 / 3 + 1 / 4) / 2)) := by
    simpa only [coe_I] using appellPhiStar_neg_half_half_eq _root_.UpperHalfPlane.I hz₁ hz₂ hz₁₂
  refine ⟨mul_ne_zero hθ₁ hθ₂, mul_ne_zero (mul_ne_zero hθ₁ hθ₂) hθ₁₂, heq₁, heq₂, ?_, ?_⟩
  · rw [heq₁]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (pow_ne_zero 3 hηI)) hθs) (mul_ne_zero hθ₁ hθ₂)
  · rw [heq₂]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (pow_ne_zero 3 hηI)) hθs) hθd) (mul_ne_zero (mul_ne_zero hθ₁ hθ₂) hθ₁₂)

end PaperLib.UpperHalfPlane

end
