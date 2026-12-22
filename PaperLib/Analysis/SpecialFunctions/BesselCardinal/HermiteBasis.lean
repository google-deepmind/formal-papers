module

public import PaperLib.Analysis.SpecialFunctions.BesselCardinal.ZeroBounds
public import PaperLib.Analysis.SpecialFunctions.BesselProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.Fourier.BesselHankel.Plancherel
import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import PaperLib.Analysis.SpecialFunctions.BesselNeumann.DerivativeZeros

/-!
# Even Entire Bessel–Hermite Basis Functions and Hankel–Plancherel Integrals

This module constructs the even entire Hermite cardinal basis functions
`Complex.besselHermiteKernel`, `Complex.besselHermiteA`, and `Complex.besselHermiteB` associated
with the nonnegative zeros `Real.besselJNatZero 1 r` ($j_{1,0} = 0 < j_{1,1} < j_{1,2} < \cdots$)
of $J_1$, proves their exact value and derivative interpolation laws at every node $j_{1,s}$, and
evaluates their weighted half-line integrals via Hankel–Plancherel unitarity on radial disk modes.

## Main declarations

* `Complex.besselJ_one_eq_half_mul_besselJNormalized`, `Complex.besselJ_one_eq_zero_iff`,
  `Complex.deriv_besselJ_one_besselJNatZero`: factorization
  $J_1(z) = \frac{z}{2} \mathcal{J}_1(z^2)$, complete characterization of the complex zeros of
  $J_1$ as $\pm j_{1,r}$, and derivative formula $J_1'(j_{1,r}) = J_0(j_{1,r})$ for $r \ge 1$.
* `Complex.besselHermiteKernel`, `Complex.besselHermiteA`, `Complex.besselHermiteB`: the even
  entire kernel $K_r(z) = z^2 \mathrm{dslope}(\mathcal{J}_1, j_{1,r}^2)(z^2)$ and Hermite cardinal
  basis functions $A_r(z)$, $B_r(z)$ satisfying $A_r(j_{1,s}) = \delta_{r,s}$, $A_r'(j_{1,s}) = 0$,
  $B_r(j_{1,s}) = 0$, and $B_r'(j_{1,s}) = \delta_{r,s}$ ($r \ge 1$).
* `Complex.integrableOn_besselHermiteA_re_mul`, `Complex.integral_Ioi_besselHermiteA_re_mul`,
  `Complex.integrableOn_besselHermiteB_re_mul`, `Complex.integral_Ioi_besselHermiteB_re_mul`:
  weighted integrability on $(0, \infty)$ and exact identities
  $\int_0^\infty (\mathrm{Re}\,A_r(u)) u\,\mathrm{d}u = 2 / J_0(j_{1,r})^2$ and
  $\int_0^\infty (\mathrm{Re}\,B_r(u)) u\,\mathrm{d}u = 0$.

## References

* Felipe Gonçalves, João Paulo Ferreira, *On a Sharp Fourier Extension Inequality on the Circle
  with Lacunary Spectrum*, arXiv:2510.20934 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real ComplexConjugate

namespace Complex

/-! ### 1. Complex Zeros and Derivative Values of `J_1` -/

/-- Factorization `besselJ 1 z = (z / 2) * besselJNormalized 1 (z ^ 2)` on all of `ℂ`. -/
theorem besselJ_one_eq_half_mul_besselJNormalized (z : ℂ) :
    besselJ 1 z = (z / 2) * besselJNormalized 1 (z ^ 2) := by
  rw [besselJ_def, besselJNormalized_def]; dsimp only; rw [cpow_one]
  have hG : Gamma ((1 : ℂ) + 1) = 1 := by
    rw [show (1 : ℂ) + 1 = ((1 : ℕ) : ℂ) + 1 by norm_num, Gamma_nat_eq_factorial]; simp
  rw [hG, one_mul]; congr 2; ring

/-- At every positive zero `Real.besselJNatZero 1 r` (`r ≥ 1`), `besselJNormalized 1` vanishes at
its square. -/
theorem besselJNormalized_one_zero_sq {r : ℕ} (hr : 1 ≤ r) :
    besselJNormalized 1 ((Real.besselJNatZero 1 r : ℂ) ^ 2) = 0 := by
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
    besselJNormalized_eq_zero_iff (ν := 1) (by norm_num)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hcast : Real.besselJOrderZero 1 (k + 1) = Real.besselJNatZero 1 (k + 1) := by
    simpa using Real.besselJOrderZero_natCast 1 (k + 1)
  exact ⟨k, by rw [hcast]⟩

/-- The complex zeros of `besselJ 1` are precisely `± Real.besselJNatZero 1 r` (`r : ℕ`). -/
theorem besselJ_one_eq_zero_iff (z : ℂ) :
    besselJ 1 z = 0 ↔ ∃ r : ℕ, z = (Real.besselJNatZero 1 r : ℂ) ∨
      z = -(Real.besselJNatZero 1 r : ℂ) := by
  rw [besselJ_one_eq_half_mul_besselJNormalized, mul_eq_zero, div_eq_zero_iff]
  constructor
  · rintro ((rfl | h2) | hnorm)
    · exact ⟨0, Or.inl (by simp)⟩
    · exact absurd h2 two_ne_zero
    · rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
        besselJNormalized_eq_zero_iff (ν := 1) (by norm_num)] at hnorm
      obtain ⟨k, hk⟩ := hnorm
      rw [show Real.besselJOrderZero 1 (k + 1) = Real.besselJNatZero 1 (k + 1) by
        simpa using Real.besselJOrderZero_natCast 1 (k + 1)] at hk
      exact ⟨k + 1, sq_eq_sq_iff_eq_or_eq_neg.mp hk⟩
  · rintro ⟨r, rfl | rfl⟩
    · cases r with
      | zero => left; left; simp
      | succ k => right; exact besselJNormalized_one_zero_sq (Nat.succ_pos k)
    · cases r with
      | zero => left; left; simp
      | succ k => right; rw [neg_sq]; exact besselJNormalized_one_zero_sq (Nat.succ_pos k)

/-- At every positive zero `Real.besselJNatZero 1 r` (`r ≥ 1`) of `J_1`, the complex derivative
`deriv (besselJ 1)` equals `Real.besselJ 0 (Real.besselJNatZero 1 r)`. -/
theorem deriv_besselJ_one_besselJNatZero {r : ℕ} (hr : 1 ≤ r) :
    deriv (besselJ 1) (Real.besselJNatZero 1 r : ℂ) =
      (Real.besselJ 0 (Real.besselJNatZero 1 r) : ℂ) := by
  set σ : ℝ := Real.besselJNatZero 1 r
  have hσC : (σ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.besselJNatZero_pos 1 hr).ne'
  have hJ1 : besselJ 1 (σ : ℂ) = 0 := by
    rw [show (1 : ℂ) = ((1 : ℤ) : ℂ) by norm_num, ← Real.ofReal_besselJ_intCast 1 σ]; simp [σ]
  have hd := deriv_besselJ_int_eq_sub_div 1 (σ : ℂ)
  have hrec := two_mul_self_mul_besselJ (1 : ℂ) (σ : ℂ)
  simp only [Int.cast_one] at hd; rw [hJ1, mul_zero] at hrec
  have hsum : besselJ ((1 : ℂ) - 1) (σ : ℂ) + besselJ ((1 : ℂ) + 1) (σ : ℂ) = 0 :=
    (mul_eq_zero.mp (show (σ : ℂ) * _ = 0 by linear_combination -hrec)).resolve_left hσC
  rw [hd, show besselJ ((1 : ℂ) + 1) (σ : ℂ) = -besselJ ((1 : ℂ) - 1) (σ : ℂ) by
      linear_combination hsum,
    sub_neg_eq_add, show (1 : ℂ) - 1 = 0 by ring, show (0 : ℂ) = ((0 : ℤ) : ℂ) by norm_num,
    ← Real.ofReal_besselJ_intCast 0 σ, Int.cast_zero]
  ring

/-! ### 2. Even Entire Bessel–Hermite Kernel and Basis Functions -/

/-- Even entire divided-difference Bessel kernel
`z ^ 2 * dslope (besselJNormalized 1) (j_{1,r}^2) (z ^ 2)`, equal away from `± j_{1,r}` (`r ≥ 1`)
to `2 * z * besselJ 1 z / (z ^ 2 - j_{1,r}^2)`. -/
def besselHermiteKernel (r : ℕ) (z : ℂ) : ℂ :=
  z ^ 2 * dslope (besselJNormalized 1) ((Real.besselJNatZero 1 r : ℂ) ^ 2) (z ^ 2)

theorem besselHermiteKernel_def (r : ℕ) (z : ℂ) :
    besselHermiteKernel r z =
      z ^ 2 * dslope (besselJNormalized 1) ((Real.besselJNatZero 1 r : ℂ) ^ 2) (z ^ 2) := by rfl

/-- `besselHermiteKernel r` is entire on `ℂ` for every `r : ℕ`. -/
theorem differentiable_besselHermiteKernel (r : ℕ) : Differentiable ℂ (besselHermiteKernel r) := by
  have hd : Differentiable ℂ (dslope (besselJNormalized 1) ((Real.besselJNatZero 1 r : ℂ) ^ 2)) :=
    fun _ ↦ ((differentiableOn_dslope (s := univ) univ_mem).mpr
      (differentiable_besselJNormalized 1).differentiableOn).differentiableAt univ_mem
  exact (differentiable_pow 2).mul (hd.comp (differentiable_pow 2))

@[simp, grind =]
theorem besselHermiteKernel_neg (r : ℕ) (z : ℂ) :
    besselHermiteKernel r (-z) = besselHermiteKernel r z := by
  simp [besselHermiteKernel]

/-- Explicit quotient formula `2 * z * besselJ 1 z / (z ^ 2 - j_{1,r}^2)` for
`besselHermiteKernel r z` when `r ≥ 1` and `z ^ 2 ≠ j_{1,r}^2`. -/
theorem besselHermiteKernel_eq_div_of_sq_ne {r : ℕ} (hr : 1 ≤ r) {z : ℂ}
    (hz : z ^ 2 ≠ (Real.besselJNatZero 1 r : ℂ) ^ 2) :
    besselHermiteKernel r z =
      2 * z * besselJ 1 z / (z ^ 2 - (Real.besselJNatZero 1 r : ℂ) ^ 2) := by
  rw [besselHermiteKernel, dslope_of_ne _ hz, slope_def_field, besselJNormalized_one_zero_sq hr,
    sub_zero, besselJ_one_eq_half_mul_besselJNormalized]
  ring

/-- At `z = j_{1,r}` (`r ≥ 1`), `besselHermiteKernel r` evaluates to `J_0(j_{1,r})`. -/
theorem besselHermiteKernel_besselJNatZero {r : ℕ} (hr : 1 ≤ r) :
    besselHermiteKernel r (Real.besselJNatZero 1 r : ℂ) =
      (Real.besselJ 0 (Real.besselJNatZero 1 r) : ℂ) := by
  set σ : ℝ := Real.besselJNatZero 1 r
  have hhalf : HasDerivAt (fun w : ℂ ↦ w / 2) (1 / 2) (σ : ℂ) := by
    simpa using (hasDerivAt_id (σ : ℂ)).div_const 2
  have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * (σ : ℂ)) (σ : ℂ) := by
    simpa using hasDerivAt_pow 2 (σ : ℂ)
  have h1 : HasDerivAt (fun w : ℂ ↦ (w / 2) * besselJNormalized 1 (w ^ 2))
      ((1 / 2) * besselJNormalized 1 ((σ : ℂ) ^ 2) +
        ((σ : ℂ) / 2) * (deriv (besselJNormalized 1) ((σ : ℂ) ^ 2) * (2 * (σ : ℂ)))) (σ : ℂ) :=
    hhalf.mul (((differentiable_besselJNormalized 1 _).hasDerivAt).comp (σ : ℂ) hsq)
  have hd_eq : deriv (besselJ 1) (σ : ℂ) =
      (σ : ℂ) ^ 2 * deriv (besselJNormalized 1) ((σ : ℂ) ^ 2) := by
    rw [show besselJ 1 = fun w : ℂ ↦ (w / 2) * besselJNormalized 1 (w ^ 2) from
      funext besselJ_one_eq_half_mul_besselJNormalized, h1.deriv,
      besselJNormalized_one_zero_sq hr, mul_zero, zero_add]
    ring
  rw [besselHermiteKernel, dslope_same, ← hd_eq, deriv_besselJ_one_besselJNatZero hr]

/-- At `z = j_{1,r}` (`r ≥ 1`), the derivative of `besselHermiteKernel r` vanishes as a consequence
of Bessel's differential equation. -/
theorem deriv_besselHermiteKernel_besselJNatZero {r : ℕ} (hr : 1 ≤ r) :
    deriv (besselHermiteKernel r) (Real.besselJNatZero 1 r : ℂ) = 0 := by
  set σ : ℝ := Real.besselJNatZero 1 r; set w₀ : ℂ := (σ : ℂ) ^ 2
  set F := besselJNormalized 1; set g := dslope F w₀
  have hF0 : F w₀ = 0 := besselJNormalized_one_zero_sq hr
  have hg_diff : Differentiable ℂ g := fun _ ↦
    ((differentiableOn_dslope (s := univ) univ_mem).mpr
      (differentiable_besselJNormalized 1).differentiableOn).differentiableAt univ_mem
  have hode := besselJNormalized_ode 1 w₀
  change w₀ * deriv (deriv F) w₀ + ((1 : ℂ) + 1) * deriv F w₀ + (1 / 4) * F w₀ = 0 at hode
  rw [hF0, mul_zero, add_zero] at hode
  have hd1 : ∀ w : ℂ, deriv F w = g w + (w - w₀) * deriv g w := fun w ↦ by
    have hident : F = fun t : ℂ ↦ (t - w₀) * g t := funext fun t ↦ by
      have h := sub_smul_dslope F w₀ t; rw [smul_eq_mul, hF0, sub_zero] at h; exact h.symm
    have hp : HasDerivAt (fun t : ℂ ↦ (t - w₀) * g t) (1 * g w + (w - w₀) * deriv g w) w :=
      (((hasDerivAt_id w).sub_const w₀).mul (hg_diff w).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hident, hp.deriv, one_mul]
  have hd_dslope : deriv g w₀ = deriv (deriv F) w₀ / 2 := by
    have h2 : HasDerivAt (deriv F) (deriv g w₀ + (1 * deriv g w₀ + (w₀ - w₀) * deriv (deriv g) w₀))
        w₀ := by
      rw [show deriv F = fun t : ℂ ↦ g t + (t - w₀) * deriv g t from funext hd1]
      exact (hg_diff w₀).hasDerivAt.add (((hasDerivAt_id w₀).sub_const w₀).mul
        (hg_diff.analyticAt w₀).deriv.differentiableAt.hasDerivAt)
    have h2' := h2.deriv; rw [sub_self, zero_mul, add_zero, one_mul] at h2'
    linear_combination -h2' / 2
  have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * (σ : ℂ)) (σ : ℂ) := by
    simpa using hasDerivAt_pow 2 (σ : ℂ)
  have hd_comp : HasDerivAt (fun w : ℂ ↦ g (w ^ 2)) (deriv g w₀ * (2 * (σ : ℂ))) (σ : ℂ) :=
    HasDerivAt.comp (σ : ℂ) (hg_diff w₀).hasDerivAt hsq
  have hd_K : HasDerivAt (besselHermiteKernel r)
      ((2 * (σ : ℂ)) * g w₀ + w₀ * (deriv g w₀ * (2 * (σ : ℂ)))) (σ : ℂ) :=
    (hsq.mul hd_comp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hd_K.deriv, show g w₀ = deriv F w₀ from dslope_same _ _, hd_dslope]
  linear_combination (σ : ℂ) * hode

/-- `besselHermiteKernel r` is real-valued along the real axis for every `r ≥ 1`. -/
@[simp, grind =]
theorem besselHermiteKernel_ofReal_im {r : ℕ} (hr : 1 ≤ r) (u : ℝ) :
    (besselHermiteKernel r (u : ℂ)).im = 0 := by
  set σ : ℝ := Real.besselJNatZero 1 r
  by_cases hu : u ^ 2 = σ ^ 2
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with rfl | rfl
    · rw [besselHermiteKernel_besselJNatZero hr, ofReal_im]
    · rw [ofReal_neg, besselHermiteKernel_neg, besselHermiteKernel_besselJNatZero hr, ofReal_im]
  · rw [besselHermiteKernel_eq_div_of_sq_ne hr (fun h ↦ hu (by exact_mod_cast h)),
      show (1 : ℂ) = ((1 : ℤ) : ℂ) by norm_num, ← Real.ofReal_besselJ_intCast 1 u, Int.cast_one,
      show 2 * (u : ℂ) * (Real.besselJ 1 u : ℂ) / ((u : ℂ) ^ 2 - (σ : ℂ) ^ 2) =
        (((2 * u * Real.besselJ 1 u / (u ^ 2 - σ ^ 2) : ℝ) : ℂ)) by push_cast; rfl, ofReal_im]

/-- First-kind Bessel–Hermite cardinal basis function `A_r(z)` (`r : ℕ`), interpolating function
values at `± j_{1,r}` with vanishing derivative at all nodes `± j_{1,s}`. -/
def besselHermiteA (r : ℕ) (z : ℂ) : ℂ :=
  match r with
  | 0 => besselJNormalized 1 (z ^ 2) ^ 2
  | k + 1 =>
    (besselHermiteKernel (k + 1) z / (Real.besselJ 0 (Real.besselJNatZero 1 (k + 1)) : ℂ)) ^ 2

theorem besselHermiteA_def (r : ℕ) (z : ℂ) :
    besselHermiteA r z = match r with
      | 0 => besselJNormalized 1 (z ^ 2) ^ 2
      | k + 1 =>
        (besselHermiteKernel (k + 1) z /
          (Real.besselJ 0 (Real.besselJNatZero 1 (k + 1)) : ℂ)) ^ 2 := by rfl

theorem besselHermiteA_zero (z : ℂ) :
    besselHermiteA 0 z = besselJNormalized 1 (z ^ 2) ^ 2 := by rfl

theorem besselHermiteA_succ (k : ℕ) (z : ℂ) :
    besselHermiteA (k + 1) z =
      (besselHermiteKernel (k + 1) z /
        (Real.besselJ 0 (Real.besselJNatZero 1 (k + 1)) : ℂ)) ^ 2 := by rfl

/-- Second-kind Bessel–Hermite cardinal basis function `B_r(z)` (`r : ℕ`), vanishing at all nodes
`± j_{1,s}` and interpolating first derivatives at `j_{1,r}` for `r ≥ 1` (with `B_0 = 0`). -/
def besselHermiteB (r : ℕ) (z : ℂ) : ℂ :=
  match r with
  | 0 => 0
  | k + 1 =>
    let σ : ℝ := Real.besselJNatZero 1 (k + 1)
    ((σ : ℂ) / (2 * (Real.besselJ 0 σ : ℂ) ^ 2)) *
      besselJNormalized 1 (z ^ 2) * besselHermiteKernel (k + 1) z

theorem besselHermiteB_def (r : ℕ) (z : ℂ) :
    besselHermiteB r z = match r with
      | 0 => 0
      | k + 1 =>
        let σ : ℝ := Real.besselJNatZero 1 (k + 1)
        ((σ : ℂ) / (2 * (Real.besselJ 0 σ : ℂ) ^ 2)) *
          besselJNormalized 1 (z ^ 2) * besselHermiteKernel (k + 1) z := by rfl

theorem besselHermiteB_zero (z : ℂ) : besselHermiteB 0 z = 0 := by rfl

theorem besselHermiteB_succ (k : ℕ) (z : ℂ) :
    besselHermiteB (k + 1) z =
      ((Real.besselJNatZero 1 (k + 1) : ℂ) /
        (2 * (Real.besselJ 0 (Real.besselJNatZero 1 (k + 1)) : ℂ) ^ 2)) *
        besselJNormalized 1 (z ^ 2) * besselHermiteKernel (k + 1) z := by rfl

/-- `besselHermiteA r` is entire on `ℂ` for every `r : ℕ`. -/
theorem differentiable_besselHermiteA (r : ℕ) : Differentiable ℂ (besselHermiteA r) := by
  cases r with
  | zero => exact ((differentiable_besselJNormalized 1).comp (differentiable_pow 2)).pow 2
  | succ k => exact ((differentiable_besselHermiteKernel (k + 1)).div_const _).pow 2

/-- `besselHermiteB r` is entire on `ℂ` for every `r : ℕ`. -/
theorem differentiable_besselHermiteB (r : ℕ) : Differentiable ℂ (besselHermiteB r) := by
  cases r with
  | zero => exact differentiable_const 0
  | succ k =>
    exact ((differentiable_const _).mul
      ((differentiable_besselJNormalized 1).comp (differentiable_pow 2))).mul
      (differentiable_besselHermiteKernel (k + 1))

@[simp, grind =]
theorem besselHermiteA_neg (r : ℕ) (z : ℂ) : besselHermiteA r (-z) = besselHermiteA r z := by
  cases r with | zero => simp [besselHermiteA] | succ _ => simp [besselHermiteA]

@[simp, grind =]
theorem besselHermiteB_neg (r : ℕ) (z : ℂ) : besselHermiteB r (-z) = besselHermiteB r z := by
  cases r with | zero => rfl | succ _ => simp [besselHermiteB]

/-- Explicit quotient formula `(2 j_{1,r} / J_0(j_{1,r})^2) * J_1(z)^2 / (z^2 - j_{1,r}^2)` for
`besselHermiteB r z` when `r ≥ 1` and `z ^ 2 ≠ j_{1,r}^2`. -/
theorem besselHermiteB_eq_div_of_sq_ne {r : ℕ} (hr : 1 ≤ r) {z : ℂ}
    (hz : z ^ 2 ≠ (Real.besselJNatZero 1 r : ℂ) ^ 2) :
    besselHermiteB r z = (2 * (Real.besselJNatZero 1 r : ℂ) /
      (Real.besselJ 0 (Real.besselJNatZero 1 r) : ℂ) ^ 2) *
      (besselJ 1 z ^ 2 / (z ^ 2 - (Real.besselJNatZero 1 r : ℂ) ^ 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  dsimp only [besselHermiteB]
  rw [besselHermiteKernel_eq_div_of_sq_ne hr hz, besselJ_one_eq_half_mul_besselJNormalized]
  ring

private lemma besselJNatZero_sq_ne {r s : ℕ} (hrs : r ≠ s) :
    (Real.besselJNatZero 1 r : ℂ) ^ 2 ≠ (Real.besselJNatZero 1 s : ℂ) ^ 2 := by
  intro heq
  have hre : Real.besselJNatZero 1 r ^ 2 = Real.besselJNatZero 1 s ^ 2 := by exact_mod_cast heq
  have h1 : 0 ≤ Real.besselJNatZero 1 r :=
    Real.besselJNatZero_zero 1 ▸ (Real.strictMono_besselJNatZero 1).monotone (Nat.zero_le r)
  have h2 : 0 ≤ Real.besselJNatZero 1 s :=
    Real.besselJNatZero_zero 1 ▸ (Real.strictMono_besselJNatZero 1).monotone (Nat.zero_le s)
  exact hrs ((Real.strictMono_besselJNatZero 1).injective (by nlinarith))

/-- Nodal Kronecker delta identity `besselHermiteA r j_{1,s} = δ_{r,s}` for all `r s : ℕ`. -/
@[simp, grind =]
theorem besselHermiteA_besselJNatZero (r s : ℕ) :
    besselHermiteA r (Real.besselJNatZero 1 s : ℂ) = if r = s then 1 else 0 := by
  cases r with
  | zero =>
    cases s with
    | zero =>
      simp only [besselHermiteA, Real.besselJNatZero_zero, ofReal_zero, zero_pow two_ne_zero,
        ↓reduceIte]
      rw [besselJNormalized_zero_of_neg_one_lt (by norm_num), one_pow]
    | succ m =>
      simp only [besselHermiteA, Nat.zero_ne_add_one, ↓reduceIte,
        besselJNormalized_one_zero_sq (Nat.succ_pos m), zero_pow two_ne_zero]
  | succ k =>
    by_cases hks : k + 1 = s
    · subst hks; simp only [besselHermiteA, ↓reduceIte]
      rw [besselHermiteKernel_besselJNatZero (Nat.succ_pos k),
        div_self (ofReal_ne_zero.mpr (Real.besselJ_zero_besselJNatZero_one_ne_zero (k + 1))),
        one_pow]
    · simp only [besselHermiteA, hks, ↓reduceIte]
      rw [besselHermiteKernel_eq_div_of_sq_ne (Nat.succ_pos k) (besselJNatZero_sq_ne (Ne.symm hks)),
        show (1 : ℂ) = ((1 : ℤ) : ℂ) by norm_num, ← Real.ofReal_besselJ_intCast 1]
      simp

/-- `besselHermiteB r` vanishes at every node `j_{1,s}` (`r s : ℕ`). -/
@[simp, grind =]
theorem besselHermiteB_besselJNatZero (r s : ℕ) :
    besselHermiteB r (Real.besselJNatZero 1 s : ℂ) = 0 := by
  cases r with
  | zero => rfl
  | succ k =>
    cases s with
    | zero => simp [besselHermiteB, besselHermiteKernel]
    | succ m =>
      dsimp only [besselHermiteB]
      rw [besselJNormalized_one_zero_sq (Nat.succ_pos m), mul_zero, zero_mul]

/-- The first derivative of `besselHermiteA r` vanishes at every node `j_{1,s}` (`r s : ℕ`). -/
@[simp, grind =]
theorem deriv_besselHermiteA_besselJNatZero (r s : ℕ) :
    deriv (besselHermiteA r) (Real.besselJNatZero 1 s : ℂ) = 0 := by
  cases r with
  | zero =>
    have h1 : HasDerivAt (fun w : ℂ ↦ besselJNormalized 1 (w ^ 2))
        (deriv (besselJNormalized 1) ((Real.besselJNatZero 1 s : ℂ) ^ 2) *
          (2 * (Real.besselJNatZero 1 s : ℂ))) (Real.besselJNatZero 1 s : ℂ) :=
      ((differentiable_besselJNormalized 1 _).hasDerivAt).comp _
        (by simpa using hasDerivAt_pow 2 (Real.besselJNatZero 1 s : ℂ))
    have hA : HasDerivAt (besselHermiteA 0)
        (2 * besselJNormalized 1 ((Real.besselJNatZero 1 s : ℂ) ^ 2) *
          (deriv (besselJNormalized 1) ((Real.besselJNatZero 1 s : ℂ) ^ 2) *
            (2 * (Real.besselJNatZero 1 s : ℂ)))) (Real.besselJNatZero 1 s : ℂ) :=
      (h1.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    rw [hA.deriv]
    cases s with
    | zero => simp
    | succ m => rw [besselJNormalized_one_zero_sq (Nat.succ_pos m), mul_zero, zero_mul]
  | succ k =>
    set c : ℂ := (Real.besselJ 0 (Real.besselJNatZero 1 (k + 1)) : ℂ)
    have h1 : HasDerivAt (fun w : ℂ ↦ besselHermiteKernel (k + 1) w / c)
        (deriv (besselHermiteKernel (k + 1)) (Real.besselJNatZero 1 s : ℂ) / c)
        (Real.besselJNatZero 1 s : ℂ) :=
      ((differentiable_besselHermiteKernel (k + 1) _).hasDerivAt).div_const c
    have hA : HasDerivAt (besselHermiteA (k + 1))
        (2 * (besselHermiteKernel (k + 1) (Real.besselJNatZero 1 s : ℂ) / c) *
          (deriv (besselHermiteKernel (k + 1)) (Real.besselJNatZero 1 s : ℂ) / c))
        (Real.besselJNatZero 1 s : ℂ) :=
      (h1.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    rw [hA.deriv]
    by_cases hks : k + 1 = s
    · subst hks; rw [deriv_besselHermiteKernel_besselJNatZero (Nat.succ_pos k), zero_div, mul_zero]
    · rw [besselHermiteKernel_eq_div_of_sq_ne (Nat.succ_pos k) (besselJNatZero_sq_ne (Ne.symm hks)),
        show (1 : ℂ) = ((1 : ℤ) : ℂ) by norm_num, ← Real.ofReal_besselJ_intCast 1]
      simp

/-- Derivative Kronecker delta identity `deriv (besselHermiteB r) j_{1,s} = δ_{r,s}` for `r ≥ 1`
and all `s : ℕ`. -/
theorem deriv_besselHermiteB_besselJNatZero {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    deriv (besselHermiteB r) (Real.besselJNatZero 1 s : ℂ) = if r = s then 1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  set σ : ℝ := Real.besselJNatZero 1 (k + 1); set J0 : ℂ := (Real.besselJ 0 σ : ℂ)
  have hJ0_ne : J0 ≠ 0 := ofReal_ne_zero.mpr (Real.besselJ_zero_besselJNatZero_one_ne_zero (k + 1))
  set x : ℂ := (Real.besselJNatZero 1 s : ℂ)
  have h1 : HasDerivAt (fun w : ℂ ↦ besselJNormalized 1 (w ^ 2))
      (deriv (besselJNormalized 1) (x ^ 2) * (2 * x)) x :=
    ((differentiable_besselJNormalized 1 _).hasDerivAt).comp x (by simpa using hasDerivAt_pow 2 x)
  have hB : HasDerivAt (besselHermiteB (k + 1))
      (((σ : ℂ) / (2 * J0 ^ 2)) *
        (deriv (besselJNormalized 1) (x ^ 2) * (2 * x) * besselHermiteKernel (k + 1) x +
          besselJNormalized 1 (x ^ 2) * deriv (besselHermiteKernel (k + 1)) x)) x :=
    ((h1.mul (differentiable_besselHermiteKernel (k + 1) x).hasDerivAt).const_mul _)
      |>.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by dsimp only [besselHermiteB, σ, J0, Pi.mul_apply]; ring)
  rw [hB.deriv]
  by_cases hks : k + 1 = s
  · subst hks; simp only [↓reduceIte]
    have hdF : (σ : ℂ) ^ 2 * deriv (besselJNormalized 1) ((σ : ℂ) ^ 2) = J0 := by
      have h := besselHermiteKernel_besselJNatZero (r := k + 1) (Nat.succ_pos k)
      rwa [besselHermiteKernel, dslope_same] at h
    rw [show x = (σ : ℂ) from rfl, besselJNormalized_one_zero_sq (Nat.succ_pos k), zero_mul,
      add_zero, besselHermiteKernel_besselJNatZero (Nat.succ_pos k)]
    change (σ : ℂ) / (2 * J0 ^ 2) *
      (deriv (besselJNormalized 1) ((σ : ℂ) ^ 2) * (2 * (σ : ℂ)) * J0) = 1
    field_simp [hJ0_ne]; linear_combination hdF
  · simp only [hks, ↓reduceIte]
    cases s with
    | zero =>
      have hdK0 : deriv (besselHermiteKernel (k + 1)) 0 = 0 := by
        have hds : Differentiable ℂ (dslope (besselJNormalized 1) ((σ : ℂ) ^ 2)) := fun _ ↦
          ((differentiableOn_dslope (s := univ) univ_mem).mpr
            (differentiable_besselJNormalized 1).differentiableOn).differentiableAt univ_mem
        have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * (0 : ℂ)) 0 := by
          simpa using hasDerivAt_pow 2 (0 : ℂ)
        have hK0' : HasDerivAt (besselHermiteKernel (k + 1))
            ((2 * (0 : ℂ)) * dslope (besselJNormalized 1) ((σ : ℂ) ^ 2) ((0 : ℂ) ^ 2) +
              (0 : ℂ) ^ 2 *
                deriv (fun w : ℂ ↦ dslope (besselJNormalized 1) ((σ : ℂ) ^ 2) (w ^ 2)) 0) 0 :=
          (hsq.mul (hds.comp (differentiable_pow 2) 0).hasDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
        rw [hK0'.deriv]; simp
      simp [x, hdK0]
    | succ m =>
      have hF0 : besselJNormalized 1 (x ^ 2) = 0 := besselJNormalized_one_zero_sq (Nat.succ_pos m)
      have hK0 : besselHermiteKernel (k + 1) x = 0 := by
        rw [besselHermiteKernel_eq_div_of_sq_ne (Nat.succ_pos k)
            (besselJNatZero_sq_ne (Ne.symm hks)),
          show (1 : ℂ) = ((1 : ℤ) : ℂ) by norm_num, ← Real.ofReal_besselJ_intCast 1]
        have hJ1 := Real.besselJ_one_besselJNatZero (m + 1)
        simp only [Int.cast_one]; rw [hJ1, ofReal_zero, mul_zero, zero_div]
      rw [hF0, hK0]; simp

/-- `besselHermiteA r` is real-valued along the real axis, with nonnegative real part. -/
@[simp, grind =]
theorem besselHermiteA_ofReal_im (r : ℕ) (u : ℝ) : (besselHermiteA r (u : ℂ)).im = 0 := by
  cases r with
  | zero =>
    have him : (besselJNormalized 1 ((u : ℂ) ^ 2)).im = 0 := by
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← ofReal_pow]
      exact besselJNormalized_ofReal_im 1 (u ^ 2)
    have hreal : besselJNormalized 1 ((u : ℂ) ^ 2) =
        ((besselJNormalized 1 ((u : ℂ) ^ 2)).re : ℂ) := Complex.ext rfl (by simp [him])
    rw [besselHermiteA_zero, hreal, ← ofReal_pow, ofReal_im]
  | succ k =>
    have hrealK : besselHermiteKernel (k + 1) (u : ℂ) =
        ((besselHermiteKernel (k + 1) (u : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simp [besselHermiteKernel_ofReal_im (Nat.succ_pos k) u])
    rw [besselHermiteA_succ, hrealK, ← ofReal_div, ← ofReal_pow, ofReal_im]

/-- Along the real axis, `0 ≤ (besselHermiteA r (u : ℂ)).re`. -/
theorem besselHermiteA_ofReal_re_nonneg (r : ℕ) (u : ℝ) : 0 ≤ (besselHermiteA r (u : ℂ)).re := by
  cases r with
  | zero =>
    have him : (besselJNormalized 1 ((u : ℂ) ^ 2)).im = 0 := by
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← ofReal_pow]
      exact besselJNormalized_ofReal_im 1 (u ^ 2)
    have hreal : besselJNormalized 1 ((u : ℂ) ^ 2) =
        ((besselJNormalized 1 ((u : ℂ) ^ 2)).re : ℂ) := Complex.ext rfl (by simp [him])
    rw [besselHermiteA_zero, hreal, ← ofReal_pow, ofReal_re]
    exact sq_nonneg _
  | succ k =>
    have hrealK : besselHermiteKernel (k + 1) (u : ℂ) =
        ((besselHermiteKernel (k + 1) (u : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simp [besselHermiteKernel_ofReal_im (Nat.succ_pos k) u])
    rw [besselHermiteA_succ, hrealK, ← ofReal_div, ← ofReal_pow, ofReal_re]
    exact sq_nonneg _

/-- Along the real axis, `‖besselHermiteA r (u : ℂ)‖ = (besselHermiteA r (u : ℂ)).re`. -/
theorem norm_besselHermiteA_ofReal (r : ℕ) (u : ℝ) :
    ‖besselHermiteA r (u : ℂ)‖ = (besselHermiteA r (u : ℂ)).re := by
  have hreal : besselHermiteA r (u : ℂ) = ((besselHermiteA r (u : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simp [besselHermiteA_ofReal_im])
  conv_lhs => rw [hreal]
  rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (besselHermiteA_ofReal_re_nonneg r u)]

/-- `besselHermiteB r` is real-valued along the real axis for every `r : ℕ`. -/
@[simp, grind =]
theorem besselHermiteB_ofReal_im (r : ℕ) (u : ℝ) : (besselHermiteB r (u : ℂ)).im = 0 := by
  cases r with
  | zero => simp [besselHermiteB_zero]
  | succ k =>
    have him0 : (besselJNormalized 1 ((u : ℂ) ^ 2)).im = 0 := by
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← ofReal_pow]
      exact besselJNormalized_ofReal_im 1 (u ^ 2)
    have hreal0 : besselJNormalized 1 ((u : ℂ) ^ 2) =
        ((besselJNormalized 1 ((u : ℂ) ^ 2)).re : ℂ) := Complex.ext rfl (by simp [him0])
    have hrealK : besselHermiteKernel (k + 1) (u : ℂ) =
        ((besselHermiteKernel (k + 1) (u : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simp [besselHermiteKernel_ofReal_im (Nat.succ_pos k) u])
    set σ : ℝ := Real.besselJNatZero 1 (k + 1)
    set c : ℝ := Real.besselJ 0 σ
    rw [besselHermiteB_succ, hreal0, hrealK,
      show ((σ : ℂ) / (2 * (c : ℂ) ^ 2)) *
          ((besselJNormalized 1 ((u : ℂ) ^ 2)).re : ℂ) *
          ((besselHermiteKernel (k + 1) (u : ℂ)).re : ℂ) =
        (((σ / (2 * c ^ 2) * (besselJNormalized 1 ((u : ℂ) ^ 2)).re *
          (besselHermiteKernel (k + 1) (u : ℂ)).re : ℝ) : ℂ)) by push_cast; rfl,
      ofReal_im]

/-! ### 3. Hankel–Plancherel Integrals of `besselHermiteA` and `besselHermiteB` -/

private lemma integral_zero_one_besselJ_zero_mul (r : ℕ) {u : ℝ}
    (hu : u ^ 2 ≠ Real.besselJNatZero 1 r ^ 2) :
    ∫ ρ in (0 : ℝ)..1,
        ρ * Real.besselJ 0 (Real.besselJNatZero 1 r * ρ) * Real.besselJ 0 (u * ρ) =
      u * Real.besselJ 1 u * Real.besselJ 0 (Real.besselJNatZero 1 r) /
        (u ^ 2 - Real.besselJNatZero 1 r ^ 2) := by
  set σ : ℝ := Real.besselJNatZero 1 r
  let F : ℝ → ℝ := fun ρ ↦
    ρ * (u * Real.besselJ 0 (σ * ρ) * Real.besselJ 1 (u * ρ) -
      σ * Real.besselJ 1 (σ * ρ) * Real.besselJ 0 (u * ρ))
  have hderiv : ∀ ρ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F
        ((u ^ 2 - σ ^ 2) * (ρ * Real.besselJ 0 (σ * ρ) * Real.besselJ 0 (u * ρ))) ρ := by
    intro ρ _
    have hdJ0 (a : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.besselJ 0 (a * t))
        (-a * Real.besselJ 1 (a * ρ)) ρ := by
      have h2 := (Real.hasDerivAt_besselJ_int 0 (a * ρ)).comp ρ
        (by simpa using (hasDerivAt_id' ρ).const_mul a)
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        simp only [Function.comp_apply, Int.cast_zero])).congr_deriv ?_
      have h0' := (Real.hasDerivAt_besselJ_int 0 (a * ρ)).deriv
      rw [Int.cast_zero, Real.deriv_besselJ_zero_eq_neg_besselJ_one] at h0'
      rw [Int.cast_zero, ← h0']; ring
    have hd_rJ1 (a : ℝ) : HasDerivAt (fun t : ℝ ↦ t * Real.besselJ 1 (a * t))
        (a * ρ * Real.besselJ 0 (a * ρ)) ρ := by
      have h2 := (Real.hasDerivAt_besselJ_int 1 (a * ρ)).comp ρ
        (by simpa using (hasDerivAt_id' ρ).const_mul a)
      refine (((hasDerivAt_id' ρ).mul h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, Int.cast_one])).congr_deriv ?_
      have hrec := Real.two_mul_self_mul_besselJ 1 (a * ρ)
      rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at hrec
      simp only [Function.comp_apply, Int.cast_one, show (1 : ℝ) - 1 = 0 by norm_num,
        show (1 : ℝ) + 1 = 2 by norm_num, one_mul]
      linear_combination (1 / 2) * hrec
    exact ((((hdJ0 σ).const_mul u).mul (hd_rJ1 u)).sub
      (((hd_rJ1 σ).const_mul σ).mul (hdJ0 u))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp only [F, Pi.sub_apply, Pi.mul_apply]; ring)
      |>.congr_deriv (by ring)
  have hcont : Continuous fun ρ : ℝ ↦
      (u ^ 2 - σ ^ 2) * (ρ * Real.besselJ 0 (σ * ρ) * Real.besselJ 0 (u * ρ)) := by
    have hc0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_int 0
    exact continuous_const.mul
      ((continuous_id.mul (hc0.comp (continuous_const.mul continuous_id))).mul
        (hc0.comp (continuous_const.mul continuous_id)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hF1 : F 1 = u * Real.besselJ 0 σ * Real.besselJ 1 u := by
    dsimp only [F]; rw [mul_one, mul_one, one_mul, show Real.besselJ 1 σ = 0 from
      Real.besselJ_one_besselJNatZero r, mul_zero, zero_mul, sub_zero]
  rw [hF1, show F 0 = 0 by simp [F], sub_zero] at hftc
  exact (eq_div_iff (sub_ne_zero.mpr hu)).mpr (by linear_combination hftc)

private def diskMode (r : ℕ) (x : PosHalfLine) : ℂ :=
  if x.val ≤ 1 then (Real.besselJ 0 (Real.besselJNatZero 1 r * x.val) : ℂ) else 0

private lemma lintegral_diskMode_le (r : ℕ) (p : ℝ) (hp : 0 < p) :
    ∫⁻ x : PosHalfLine, ‖diskMode r x‖ₑ ^ p ∂(besselMeasure1DSub 1) < ⊤ := by
  calc ∫⁻ x : PosHalfLine, ‖diskMode r x‖ₑ ^ p ∂(besselMeasure1DSub 1)
      ≤ ∫⁻ x : PosHalfLine, (if x.val ≤ 1 then (1 : ENNReal) else 0) ∂(besselMeasure1DSub 1) := by
        refine lintegral_mono fun x ↦ ?_; dsimp only [diskMode]; split_ifs
        · have hle : |Real.besselJ 0 (Real.besselJNatZero 1 r * x.val)| ≤ 1 := by
            simpa using Real.abs_besselJ_int_le_one 0 (Real.besselJNatZero 1 r * x.val)
          have h1 : ‖(Real.besselJ 0 (Real.besselJNatZero 1 r * x.val) : ℂ)‖ₑ ≤ 1 := by
            rw [eNorm_eq_nnNorm, nnNorm_real]; exact_mod_cast hle
          exact (ENNReal.rpow_le_rpow h1 hp.le).trans (by simp)
        · simp [ENNReal.zero_rpow_of_pos hp]
    _ = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (1 : ℝ)) *
          (if x ≤ 1 then (1 : ENNReal) else 0) :=
        lintegral_besselMeasure1DSub_eq_setLIntegral 1
          (Measurable.ite (measurableSet_le measurable_id measurable_const)
            measurable_const measurable_const)
    _ ≤ ∫⁻ x in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ENNReal)) x := by
        refine setLIntegral_mono' measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
        by_cases hx1 : x ≤ 1
        · simp only [hx1, ↓reduceIte, mul_one,
            Set.indicator_of_mem (show x ∈ Ioc 0 1 from ⟨hx, hx1⟩), Real.rpow_one]
          exact ENNReal.ofReal_le_one.mpr hx1
        · simp [hx1]
    _ < ⊤ := by
        rw [setLIntegral_indicator measurableSet_Ioc, Set.inter_eq_left.mpr Ioc_subset_Ioi_self,
          setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, one_mul]
        exact ENNReal.one_lt_top

private lemma memLp_diskMode (r : ℕ) : MemLp (diskMode r) 2 (besselMeasure1DSub 1) := by
  have hcont : Continuous (fun x : PosHalfLine ↦
      (Real.besselJ 0 (Real.besselJNatZero 1 r * x.val) : ℂ)) :=
    continuous_ofReal.comp ((by simpa using Real.continuous_besselJ_int 0 :
      Continuous (Real.besselJ 0)).comp (continuous_const.mul continuous_subtypeVal))
  have hmeas : AEStronglyMeasurable (diskMode r) (besselMeasure1DSub 1) :=
    (Measurable.ite (measurableSet_le continuous_subtypeVal.measurable measurable_const)
      hcont.measurable measurable_const).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ⟨hmeas.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hcongr : (fun x : PosHalfLine ↦ ‖‖diskMode r x‖ ^ 2‖ₑ) =
      fun x : PosHalfLine ↦ ‖diskMode r x‖ₑ ^ (2 : ℝ) := by
    ext x
    rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ← ofReal_norm, ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  rw [hcongr]; exact lintegral_diskMode_le r 2 zero_lt_two

private lemma inner_diskMode (r s : ℕ) :
    inner ℂ ((memLp_diskMode r).toLp (diskMode r)) ((memLp_diskMode s).toLp (diskMode s)) =
      if r = s then (((Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 2 / 2) : ℝ) : ℂ) else 0 := by
  rw [L2.inner_def]
  have hcongr : ∫ x : PosHalfLine,
      inner ℂ (((memLp_diskMode r).toLp (diskMode r)) x)
        (((memLp_diskMode s).toLp (diskMode s)) x) ∂(besselMeasure1DSub 1) =
      ∫ x : PosHalfLine,
        (if x.val ≤ 1 then ((Real.besselJ 0 (Real.besselJNatZero 1 r * x.val) *
          Real.besselJ 0 (Real.besselJNatZero 1 s * x.val) : ℝ) : ℂ) else 0)
        ∂(besselMeasure1DSub 1) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_diskMode r).coeFn_toLp, (memLp_diskMode s).coeFn_toLp] with x hr hs
    rw [hr, hs]; dsimp only [diskMode]; split_ifs
    · rw [RCLike.inner_apply, conj_ofReal, ← ofReal_mul, mul_comm]
    · simp
  rw [hcongr, integral_besselMeasure1DSub_eq_setIntegral 1
    (fun t : ℝ ↦ if t ≤ 1 then ((Real.besselJ 0 (Real.besselJNatZero 1 r * t) *
      Real.besselJ 0 (Real.besselJNatZero 1 s * t) : ℝ) : ℂ) else 0)]
  have hIoc : ∫ t in Ioi (0 : ℝ), (t ^ (1 : ℝ)) •
      (if t ≤ 1 then ((Real.besselJ 0 (Real.besselJNatZero 1 r * t) *
        Real.besselJ 0 (Real.besselJNatZero 1 s * t) : ℝ) : ℂ) else 0) =
      (((∫ t in (0 : ℝ)..1, t * Real.besselJ 0 (Real.besselJNatZero 1 r * t) *
        Real.besselJ 0 (Real.besselJNatZero 1 s * t) : ℝ)) : ℂ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_complex_ofReal,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht0 : 0 < t
    · by_cases ht1 : t ≤ 1
      · simp only [Set.indicator_of_mem (show t ∈ Ioi 0 from ht0),
          Set.indicator_of_mem (show t ∈ Ioc 0 1 from ⟨ht0, ht1⟩), ht1, ↓reduceIte,
          Real.rpow_one, real_smul]; push_cast; ring
      · simp [Set.indicator_of_mem (show t ∈ Ioi 0 from ht0), ht1]
    · simp [Set.indicator_of_notMem (show t ∉ Ioi 0 from ht0),
        Set.indicator_of_notMem (show t ∉ Ioc 0 1 from fun h ↦ ht0 h.1)]
  rw [hIoc]; split_ifs with hrs
  · subst hrs; congr 1
    cases r with
    | zero =>
      simp only [Real.besselJNatZero_zero, zero_mul]
      have hJ0 : Real.besselJ 0 0 = 1 := by
        rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num,
          Real.besselJ_natCast_eq_pow_mul_besselJReduced]; simp
      rw [hJ0]; simp [integral_id]
    | succ k =>
      have hd0 : deriv (Real.besselJ ((0 : ℕ) : ℝ)) (Real.besselJNatZero 1 (k + 1)) = 0 := by
        rw [Nat.cast_zero, Real.deriv_besselJ_zero_eq_neg_besselJ_one,
          Real.besselJ_one_besselJNatZero, neg_zero]
      have hlom := Real.integral_mul_besselJ_sq_of_deriv_eq_zero 0
        (Real.besselJNatZero_pos 1 (Nat.succ_pos k)) hd0
      simp only [Nat.cast_zero, zero_pow two_ne_zero, zero_div, sub_zero, mul_one] at hlom
      have hrew : (∫ t in (0 : ℝ)..1, t * Real.besselJ 0 (Real.besselJNatZero 1 (k + 1) * t) *
          Real.besselJ 0 (Real.besselJNatZero 1 (k + 1) * t)) =
          ∫ t in (0 : ℝ)..1, t * Real.besselJ 0 (Real.besselJNatZero 1 (k + 1) * t) ^ 2 :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hrew, hlom]; ring
  · have hsq_ne : Real.besselJNatZero 1 s ^ 2 ≠ Real.besselJNatZero 1 r ^ 2 := fun h ↦
      besselJNatZero_sq_ne (Ne.symm hrs) (by exact_mod_cast h)
    rw [integral_zero_one_besselJ_zero_mul r hsq_ne, Real.besselJ_one_besselJNatZero, mul_zero,
      zero_mul, zero_div, ofReal_zero]

private lemma hankelTransform1D_diskMode_ae (r : ℕ) :
    ⇑(hankelTransform1D 1 (by norm_num) ((memLp_diskMode r).toLp (diskMode r))) =ᵐ[
        besselMeasure1DSub 1]
      fun ξ : PosHalfLine ↦
        if r = 0 then (besselJNormalized 1 ((ξ.val : ℂ) ^ 2)) / 2
        else (Real.besselJ 0 (Real.besselJNatZero 1 r) : ℂ) / 2 *
          besselHermiteKernel r (ξ.val : ℂ) := by
  have hmem := memLp_diskMode r
  have hint : Integrable (diskMode r) (besselMeasure1DSub 1) :=
    ⟨hmem.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm]; simpa using lintegral_diskMode_le r 1 zero_lt_one⟩
  have htr := hankelTransform1D_eq_hankelIntegral1D_of_nonneg (α := 1) zero_le_one
    (hmem.toLp (diskMode r)) (hint.congr hmem.coeFn_toLp.symm)
  have hae_ne : ∀ᵐ ξ : PosHalfLine ∂(besselMeasure1DSub 1),
      ξ.val ^ 2 ≠ Real.besselJNatZero 1 r ^ 2 := by
    have hnull : besselMeasure1DSub 1 {ξ : PosHalfLine | ξ.val = Real.besselJNatZero 1 r} = 0 := by
      refine measure_mono_null (fun _ h ↦ h : _ ⊆ Subtype.val ⁻¹' {Real.besselJNatZero 1 r}) ?_
      rw [besselMeasure1DSub_apply 1 (measurableSet_preimage continuous_subtypeVal.measurable
        (measurableSet_singleton _))]
      refine measure_mono_null (Set.image_preimage_subset _ _) ?_
      rw [besselMeasure1D_def, withDensity_apply _ (measurableSet_singleton _)]
      exact setLIntegral_measure_zero _ _ (by simp)
    rw [ae_iff]; refine measure_mono_null (fun ξ (hξ : ¬ _) ↦ ?_) hnull
    push Not at hξ
    have hnn1 : 0 ≤ ξ.val := (Set.mem_Ioi.mp ξ.prop).le
    have hnn2 : 0 ≤ Real.besselJNatZero 1 r :=
      Real.besselJNatZero_zero 1 ▸ (Real.strictMono_besselJNatZero 1).monotone (Nat.zero_le r)
    change ξ.val = Real.besselJNatZero 1 r; nlinarith
  filter_upwards [htr, hae_ne] with ξ hξ hne
  rw [hξ, hankelIntegral1D_def]
  have hsmul (g : ℝ → ℂ) :
      (fun x : ℝ ↦ (x ^ (1 : ℝ)) • (g x * (hankelKernel1D 1 (x * ξ.val) : ℂ))) =
      fun x : ℝ ↦ g x * (hankelKernel1D 1 (x * ξ.val) : ℂ) * ((x ^ (1 : ℝ) : ℝ) : ℂ) := by
    ext x; rw [real_smul]; ring
  have hsub_eq : ∫ x : PosHalfLine,
      (if hx : 0 < x.val then (hmem.toLp (diskMode r)) ⟨x.val, hx⟩ else 0) *
        (hankelKernel1D 1 (x.val * ξ.val) : ℂ) ∂(besselMeasure1DSub 1) =
      ∫ x : PosHalfLine,
        (if hx : 0 < x.val then diskMode r ⟨x.val, hx⟩ else 0) *
          (hankelKernel1D 1 (x.val * ξ.val) : ℂ) ∂(besselMeasure1DSub 1) := by
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    have hx0 : 0 < x.val := Set.mem_Ioi.mp x.prop
    rw [dite_eq_left hx0, dite_eq_left hx0]
    change (hmem.toLp (diskMode r)) x * _ = diskMode r x * _; rw [hx]
  have hrew : ∫ x in Ioi (0 : ℝ),
      (if hx : 0 < x then (hmem.toLp (diskMode r)) ⟨x, hx⟩ else 0) *
        (hankelKernel1D 1 (x * ξ.val) : ℂ) * ((x ^ (1 : ℝ) : ℝ) : ℂ) =
      ∫ x in Ioi (0 : ℝ), (if x ≤ 1 then
        (((x * Real.besselJ 0 (Real.besselJNatZero 1 r * x) * Real.besselJ 0 (ξ.val * x)) : ℝ) : ℂ)
        else 0) := by
    have h1 := integral_besselMeasure1DSub_eq_setIntegral 1
      (fun x : ℝ ↦ (if hx : 0 < x then (hmem.toLp (diskMode r)) ⟨x, hx⟩ else 0) *
        (hankelKernel1D 1 (x * ξ.val) : ℂ))
    have h2 := integral_besselMeasure1DSub_eq_setIntegral 1
      (fun x : ℝ ↦ (if hx : 0 < x then diskMode r ⟨x, hx⟩ else 0) *
        (hankelKernel1D 1 (x * ξ.val) : ℂ))
    rw [← hsmul, ← h1, hsub_eq, h2, hsmul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx0 : 0 < x) ↦ ?_
    rw [dite_eq_left hx0]; dsimp only [diskMode]; split_ifs with hx1
    · have hk1 : hankelKernel1D 1 (x * ξ.val) = Real.besselJ 0 (x * ξ.val) := by
        rw [hankelKernel1D_of_ne_zero 1 (mul_pos hx0 (Set.mem_Ioi.mp ξ.prop)).ne',
          sub_self, neg_zero, zero_div, Real.rpow_zero, one_mul]
      rw [hk1, Real.rpow_one, mul_comm x ξ.val]; push_cast; ring
    · simp
  have hIoc : ∫ x in Ioi (0 : ℝ), (if x ≤ 1 then
      (((x * Real.besselJ 0 (Real.besselJNatZero 1 r * x) * Real.besselJ 0 (ξ.val * x)) : ℝ) : ℂ)
      else 0) =
      (((∫ x in (0 : ℝ)..1, x * Real.besselJ 0 (Real.besselJNatZero 1 r * x) *
        Real.besselJ 0 (ξ.val * x)) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_complex_ofReal,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht0 : 0 < t
    · by_cases ht1 : t ≤ 1
      · simp [Set.indicator_of_mem (show t ∈ Ioi 0 from ht0),
          Set.indicator_of_mem (show t ∈ Ioc 0 1 from ⟨ht0, ht1⟩), ht1]
      · simp [Set.indicator_of_mem (show t ∈ Ioi 0 from ht0), ht1]
    · simp [Set.indicator_of_notMem (show t ∉ Ioi 0 from ht0),
        Set.indicator_of_notMem (show t ∉ Ioc 0 1 from fun h ↦ ht0 h.1)]
  rw [hrew, hIoc, integral_zero_one_besselJ_zero_mul r hne]
  have hJ1 : (Real.besselJ 1 ξ.val : ℂ) = besselJ 1 (ξ.val : ℂ) := by
    simpa using Real.ofReal_besselJ_intCast 1 ξ.val
  cases r with
  | zero =>
    simp only [↓reduceIte, Real.besselJNatZero_zero, zero_pow two_ne_zero, sub_zero]
    have hJ0 : Real.besselJ 0 0 = 1 := by
      rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num,
        Real.besselJ_natCast_eq_pow_mul_besselJReduced]; simp
    have hξ0 : (ξ.val : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Set.mem_Ioi.mp ξ.prop).ne'
    rw [hJ0, mul_one, ofReal_div, ofReal_mul, ofReal_pow, hJ1,
      besselJ_one_eq_half_mul_besselJNormalized]; field_simp [hξ0]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [besselHermiteKernel_eq_div_of_sq_ne (Nat.succ_pos k) (fun h ↦ hne (by exact_mod_cast h)),
      ofReal_div, ofReal_mul, ofReal_mul, ofReal_sub, ofReal_pow, ofReal_pow, hJ1]
    ring

private lemma integrableOn_Ioi_mul_of_besselMeasure1DSub {f : ℝ → ℝ} (hf : Continuous f)
    (hint : Integrable (fun ξ : PosHalfLine ↦ f ξ.val) (besselMeasure1DSub 1)) :
    IntegrableOn (fun u : ℝ ↦ f u * u) (Ioi 0) := by
  refine ⟨(hf.mul continuous_id).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hlt := hint.hasFiniteIntegral; rw [hasFiniteIntegral_iff_eNorm] at hlt
  have hm : Measurable (fun u : ℝ ↦ ‖f u‖ₑ) := by
    have heq_f : (fun u : ℝ ↦ ‖f u‖ₑ) = fun u : ℝ ↦ ENNReal.ofReal |f u| :=
      funext fun _ ↦ Real.eNorm_eq_ofReal_abs _
    rw [heq_f]; exact ENNReal.measurable_ofReal.comp hf.abs.measurable
  have heq : ∫⁻ ξ : PosHalfLine, ‖f ξ.val‖ₑ ∂(besselMeasure1DSub 1) =
      ∫⁻ u in Ioi (0 : ℝ), ‖f u * u‖ₑ := by
    rw [lintegral_besselMeasure1DSub_eq_setLIntegral 1 hm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [Real.rpow_one, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos hu,
      ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
  rwa [← heq]

private lemma besselHermiteA_integrable_and_integral (r : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (besselHermiteA r (u : ℂ)).re * u) (Ioi 0) ∧
    ∫ u in Ioi (0 : ℝ), (besselHermiteA r (u : ℂ)).re * u =
      2 / Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 2 := by
  have hJ0_ne : Real.besselJ 0 (Real.besselJNatZero 1 r) ≠ 0 :=
    Real.besselJ_zero_besselJNatZero_one_ne_zero r
  have hae : (fun ξ : PosHalfLine ↦
      inner ℂ ((hankelTransform1D 1 (by norm_num) ((memLp_diskMode r).toLp (diskMode r))) ξ)
        ((hankelTransform1D 1 (by norm_num) ((memLp_diskMode r).toLp (diskMode r))) ξ)) =ᵐ[
        besselMeasure1DSub 1]
      fun ξ : PosHalfLine ↦
        (((Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 4 / 4 *
          (besselHermiteA r (ξ.val : ℂ)).re) : ℝ) : ℂ) := by
    filter_upwards [hankelTransform1D_diskMode_ae r] with ξ hξ; rw [hξ]
    cases r with
    | zero =>
      simp only [↓reduceIte, Real.besselJNatZero_zero]
      have hJ0 : Real.besselJ 0 0 = 1 := by
        rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num,
          Real.besselJ_natCast_eq_pow_mul_besselJReduced]; simp
      have him : (besselJNormalized 1 ((ξ.val : ℂ) ^ 2)).im = 0 := by
        rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← ofReal_pow]
        exact besselJNormalized_ofReal_im 1 (ξ.val ^ 2)
      set a : ℝ := (besselJNormalized 1 ((ξ.val : ℂ) ^ 2)).re
      have hreal : besselJNormalized 1 ((ξ.val : ℂ) ^ 2) = (a : ℂ) :=
        Complex.ext rfl (by simp [him])
      have hreA : (besselHermiteA 0 (ξ.val : ℂ)).re = a ^ 2 := by
        dsimp only [besselHermiteA]; rw [hreal, ← ofReal_pow, ofReal_re]
      rw [hJ0, one_pow, hreA, hreal, RCLike.inner_apply, map_div₀, conj_ofReal, map_ofNat]
      push_cast; ring
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      set c : ℝ := Real.besselJ 0 (Real.besselJNatZero 1 (k + 1))
      have hc : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hJ0_ne
      set b : ℝ := (besselHermiteKernel (k + 1) (ξ.val : ℂ)).re
      have hrealK : besselHermiteKernel (k + 1) (ξ.val : ℂ) = (b : ℂ) :=
        Complex.ext rfl (by simp [besselHermiteKernel_ofReal_im (Nat.succ_pos k) ξ.val])
      have hreA : (besselHermiteA (k + 1) (ξ.val : ℂ)).re = (b / c) ^ 2 := by
        dsimp only [besselHermiteA]; rw [hrealK, ← ofReal_div, ← ofReal_pow, ofReal_re]
      rw [RCLike.inner_apply, map_mul, map_div₀, conj_ofReal, map_ofNat, hrealK, conj_ofReal, hreA]
      push_cast; field_simp [hc]; ring
  constructor
  · have hcoef_ne : Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 4 / 4 ≠ 0 :=
      div_ne_zero (pow_ne_zero 4 hJ0_ne) four_ne_zero
    have hint_sub : Integrable (fun ξ : PosHalfLine ↦
        Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 4 / 4 * (besselHermiteA r (ξ.val : ℂ)).re)
        (besselMeasure1DSub 1) :=
      (reCLM.integrable_comp ((L2.integrable_inner _ _).congr hae)).congr
        (ae_of_all _ fun _ ↦ by dsimp only [Function.comp_apply, reCLM_apply, ofReal_re])
    exact integrableOn_Ioi_mul_of_besselMeasure1DSub
      (continuous_re.comp ((differentiable_besselHermiteA r).continuous.comp continuous_ofReal))
      ((hint_sub.const_mul (Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 4 / 4)⁻¹).congr
        (ae_of_all _ fun _ ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hcoef_ne, one_mul]))
  · have hunit := (hankelTransform1D 1 (by norm_num)).inner_map_map
      ((memLp_diskMode r).toLp (diskMode r)) ((memLp_diskMode r).toLp (diskMode r))
    rw [inner_diskMode, ite_eq_left rfl, L2.inner_def, integral_congr_ae hae,
      integral_besselMeasure1DSub_eq_setIntegral 1
        (fun u : ℝ ↦ (((Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 4 / 4 *
          (besselHermiteA r (u : ℂ)).re) : ℝ) : ℂ))] at hunit
    have hrew : ∫ u in Ioi (0 : ℝ), (u ^ (1 : ℝ)) •
        (((Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 4 / 4 *
          (besselHermiteA r (u : ℂ)).re) : ℝ) : ℂ) =
        (((Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 4 / 4 *
          ∫ u in Ioi (0 : ℝ), (besselHermiteA r (u : ℂ)).re * u) : ℝ) : ℂ) := by
      rw [← integral_const_mul, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
      rw [Real.rpow_one, real_smul]; push_cast; ring
    rw [hrew] at hunit
    set c : ℝ := Real.besselJ 0 (Real.besselJNatZero 1 r)
    set I0 : ℝ := ∫ u in Ioi (0 : ℝ), (besselHermiteA r (u : ℂ)).re * u
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hJ0_ne
    have hreal' : c ^ 4 / 4 * I0 = c ^ 2 / 2 := ofReal_injective hunit
    have hmul : c ^ 2 * (c ^ 2 * I0 - 2) = 0 := by linear_combination 4 * hreal'
    exact (eq_div_iff hc2).mpr
      (by rw [mul_comm, sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc2)])

/-- Weighted integrability of `(besselHermiteA r (u : ℂ)).re * u` on `(0, ∞)`. -/
theorem integrableOn_besselHermiteA_re_mul (r : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (besselHermiteA r (u : ℂ)).re * u) (Ioi 0) :=
  (besselHermiteA_integrable_and_integral r).1

/-- Exact Hankel–Plancherel half-line integral
`∫ u in Ioi 0, (besselHermiteA r u).re * u = 2 / J_0(j_{1,r})^2`. -/
theorem integral_Ioi_besselHermiteA_re_mul (r : ℕ) :
    ∫ u in Ioi (0 : ℝ), (besselHermiteA r (u : ℂ)).re * u =
      2 / Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 2 :=
  (besselHermiteA_integrable_and_integral r).2

private lemma besselHermiteB_integrable_and_integral (r : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (besselHermiteB r (u : ℂ)).re * u) (Ioi 0) ∧
    ∫ u in Ioi (0 : ℝ), (besselHermiteB r (u : ℂ)).re * u = 0 := by
  cases r with
  | zero => exact ⟨by simp [besselHermiteB], by simp [besselHermiteB]⟩
  | succ k =>
    set σ : ℝ := Real.besselJNatZero 1 (k + 1); set c : ℝ := Real.besselJ 0 σ
    have hσ_ne : σ ≠ 0 := (Real.besselJNatZero_pos 1 (Nat.succ_pos k)).ne'
    have hc_ne : c ≠ 0 := Real.besselJ_zero_besselJNatZero_one_ne_zero (k + 1)
    have hae : (fun ξ : PosHalfLine ↦
        inner ℂ ((hankelTransform1D 1 (by norm_num) ((memLp_diskMode 0).toLp (diskMode 0))) ξ)
          ((hankelTransform1D 1 (by norm_num)
            ((memLp_diskMode (k + 1)).toLp (diskMode (k + 1)))) ξ)) =ᵐ[besselMeasure1DSub 1]
        fun ξ : PosHalfLine ↦
          (((c ^ 3 / (2 * σ) * (besselHermiteB (k + 1) (ξ.val : ℂ)).re) : ℝ) : ℂ) := by
      filter_upwards [hankelTransform1D_diskMode_ae 0, hankelTransform1D_diskMode_ae (k + 1)]
        with ξ h0 hk
      rw [h0, hk]; simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      have him0 : (besselJNormalized 1 ((ξ.val : ℂ) ^ 2)).im = 0 := by
        rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← ofReal_pow]
        exact besselJNormalized_ofReal_im 1 (ξ.val ^ 2)
      set a : ℝ := (besselJNormalized 1 ((ξ.val : ℂ) ^ 2)).re
      set b : ℝ := (besselHermiteKernel (k + 1) (ξ.val : ℂ)).re
      have hreal0 : besselJNormalized 1 ((ξ.val : ℂ) ^ 2) = (a : ℂ) :=
        Complex.ext rfl (by simp [him0])
      have hrealK : besselHermiteKernel (k + 1) (ξ.val : ℂ) = (b : ℂ) :=
        Complex.ext rfl (by simp [besselHermiteKernel_ofReal_im (Nat.succ_pos k) ξ.val])
      have hreB : (besselHermiteB (k + 1) (ξ.val : ℂ)).re = (σ / (2 * c ^ 2)) * a * b := by
        dsimp only [besselHermiteB]; rw [hreal0, hrealK]
        rw [show ((σ : ℂ) / (2 * (c : ℂ) ^ 2)) * (a : ℂ) * (b : ℂ) =
          (((σ / (2 * c ^ 2) * a * b : ℝ) : ℂ)) by push_cast; rfl, ofReal_re]
      rw [RCLike.inner_apply, map_div₀, hreal0, conj_ofReal, map_ofNat, hrealK, hreB]
      push_cast; field_simp [ofReal_ne_zero.mpr hσ_ne, ofReal_ne_zero.mpr hc_ne]; ring
    have hcoef_ne : c ^ 3 / (2 * σ) ≠ 0 :=
      div_ne_zero (pow_ne_zero 3 hc_ne) (mul_ne_zero two_ne_zero hσ_ne)
    constructor
    · have hint_sub : Integrable (fun ξ : PosHalfLine ↦
          c ^ 3 / (2 * σ) * (besselHermiteB (k + 1) (ξ.val : ℂ)).re) (besselMeasure1DSub 1) :=
        (reCLM.integrable_comp ((L2.integrable_inner _ _).congr hae)).congr
          (ae_of_all _ fun _ ↦ by dsimp only [Function.comp_apply, reCLM_apply, ofReal_re])
      exact integrableOn_Ioi_mul_of_besselMeasure1DSub
        (continuous_re.comp ((differentiable_besselHermiteB (k + 1)).continuous.comp
          continuous_ofReal))
        ((hint_sub.const_mul (c ^ 3 / (2 * σ))⁻¹).congr
          (ae_of_all _ fun _ ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hcoef_ne, one_mul]))
    · have hunit := (hankelTransform1D 1 (by norm_num)).inner_map_map
        ((memLp_diskMode 0).toLp (diskMode 0)) ((memLp_diskMode (k + 1)).toLp (diskMode (k + 1)))
      rw [inner_diskMode, ite_eq_right (Nat.zero_ne_add_one k), L2.inner_def, integral_congr_ae hae,
        integral_besselMeasure1DSub_eq_setIntegral 1
          (fun u : ℝ ↦ (((c ^ 3 / (2 * σ) * (besselHermiteB (k + 1) (u : ℂ)).re) : ℝ) : ℂ))]
        at hunit
      have hrew : ∫ u in Ioi (0 : ℝ), (u ^ (1 : ℝ)) •
          (((c ^ 3 / (2 * σ) * (besselHermiteB (k + 1) (u : ℂ)).re) : ℝ) : ℂ) =
          (((c ^ 3 / (2 * σ) *
            ∫ u in Ioi (0 : ℝ), (besselHermiteB (k + 1) (u : ℂ)).re * u) : ℝ) : ℂ) := by
        rw [← integral_const_mul, ← integral_complex_ofReal]
        refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
        rw [Real.rpow_one, real_smul]; push_cast; ring
      rw [hrew, ← ofReal_zero] at hunit
      exact (mul_eq_zero.mp (ofReal_injective hunit)).resolve_left hcoef_ne

/-- Weighted integrability of `(besselHermiteB r (u : ℂ)).re * u` on `(0, ∞)`. -/
theorem integrableOn_besselHermiteB_re_mul (r : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (besselHermiteB r (u : ℂ)).re * u) (Ioi 0) :=
  (besselHermiteB_integrable_and_integral r).1

/-- Exact Hankel–Plancherel half-line vanishing identity
`∫ u in Ioi 0, (besselHermiteB r u).re * u = 0` for all `r : ℕ`. -/
theorem integral_Ioi_besselHermiteB_re_mul (r : ℕ) :
    ∫ u in Ioi (0 : ℝ), (besselHermiteB r (u : ℂ)).re * u = 0 :=
  (besselHermiteB_integrable_and_integral r).2

end Complex

end
