module

public import PaperLib.NumericalAnalysis.Interpolation.RadialKernel.Wendland
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel

import PaperLib.NumericalAnalysis.Approximation.WendlandC2Fourier
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Compactly Supported $C^2$ Wendland Radial Kernels

This module defines the family of compactly supported $C^2$ Wendland radial profiles
$\psi_\ell(r) = \max(1 - |r|, 0)^\ell (\ell |r| + 1)$ and the corresponding dimension-indexed
radial kernels $K_d(x, y) = \psi_{\lfloor d / 2 \rfloor + 3}(\|x - y\|)$ on seminormed and
inner-product spaces:

1. **Radial profile, kernel, and normalization (`PaperLib.RadialBasis.wendlandC2Profile`,
   `PaperLib.RadialBasis.wendlandC2Kernel`)**: evenness, origin evaluation, support cutoff on
   $|r| \ge 1$, unit-interval bounds $0 \le \psi_\ell(r) \le 1$, strict drop $\psi_\ell(r) < 1$ for
   $|r| > 0$ ($\ell \ge 1$), and exact identification $\psi_4(r) = 20\,\phi_{3,1}(|r|)$.
2. **Quadratic origin bound, Lipschitz bound, RKHS section continuity, and $C^2$ regularity**:
   $1 - \psi_\ell(r) \le \frac{\ell(\ell+1)}{2} r^2$, global Lipschitz bound
   $|K_d(x, y_1) - K_d(x, y_2)| \le \ell_d(\ell_d + 1) \|y_1 - y_2\|$, RKHS kernel section norm
   and Lipschitz estimate $\|k_x - k_y\|_{\mathcal{H}} \le \sqrt{\ell_d(\ell_d + 1)} \|x - y\|$,
   univariate regularity `ContDiff ℝ 2 (wendlandC2Profile ℓ)` for $\ell \ge 3$, and global
   multivariate regularity `ContDiff ℝ 2 (Function.uncurry (wendlandC2Kernel d))` on any real
   inner-product space.
3. **Unconditional base cases and sharpness counterexamples (standard Lean axioms)**: strict
   positive definiteness of every $2 \times 2$ collocation matrix at distinct points of a normed
   space (and whenever $\|x_0 - x_1\| > 0$), failure of positive definiteness at coincident
   nodes (and of `Matrix.IsStrictlyPosDefKernel` on non-separated seminormed spaces), and sharp
   failure of $C^3$ regularity via the jump $\pm 2(\ell - 1)\ell(\ell + 1)$ ($\pm 48$ at
   $\ell = 3$) in the third derivative at the origin.
4. **Wendland's strict positive definiteness theorem and corollaries (standard Lean axioms)**:
   unconditional strict positive definiteness of `wendlandC2Kernel d` on every finite-dimensional
   real inner-product space of dimension $\le d$ ($d \in \mathbb{N}$) via isometric embedding into
   $\mathbb{R}^{2\lfloor d/2 \rfloor + 1}$, the radial Bessel dimension-walk identity, and the
   Askey--Fields--Ismail ${}_1F_2$ Bessel-square expansion, together with positive
   semidefiniteness, strict positive definiteness of finite collocation matrices, and collocation
   matrix invertibility.

## Main declarations

* `PaperLib.RadialBasis.wendlandC2Profile`, `PaperLib.RadialBasis.wendlandC2Kernel`: radial $C^2$
  Wendland profile and dimension-indexed kernel.
* `PaperLib.RadialBasis.one_sub_wendlandC2Profile_le`,
  `PaperLib.RadialBasis.abs_wendlandC2Kernel_sub_le`,
  `PaperLib.RadialBasis.norm_kerFun_wendlandC2Kernel`,
  `PaperLib.RadialBasis.norm_kerFun_sub_wendlandC2Kernel_le`: quadratic origin bound, Lipschitz
  estimate, and RKHS feature-map bounds.
* `PaperLib.RadialBasis.contDiff_wendlandC2Profile`,
  `PaperLib.RadialBasis.contDiff_wendlandC2Kernel`: global $C^2$ regularity of the profile and
  bivariate kernel.
* `PaperLib.RadialBasis.posDef_wendlandC2Kernel_finTwo`,
  `PaperLib.RadialBasis.not_isStrictlyPosDefKernel_wendlandC2Kernel_coincident`,
  `PaperLib.RadialBasis.not_contDiff_three_wendlandC2Profile_three`,
  `PaperLib.RadialBasis.not_contDiff_three_wendlandC2Kernel`: unconditional $2$-point positivity
  and regularity/separation sharpness theorems under standard Lean axioms.
* `PaperLib.RadialBasis.isStrictlyPosDefKernel_wendlandC2Kernel`,
  `PaperLib.RadialBasis.posSemidef_wendlandC2Kernel`,
  `PaperLib.RadialBasis.posDef_kernelMatrix_wendlandC2Kernel`,
  `PaperLib.RadialBasis.isUnit_kernelMatrix_wendlandC2Kernel`: Wendland's strict positive
  definiteness theorem and collocation corollaries under standard Lean axioms.

## References

* H. Wendland, *Piecewise polynomial, positive definite and compactly supported radial functions of
  minimal degree*, Adv. Comput. Math. 4 (1995), 389–396.
* H. Wendland, *Scattered Data Approximation*, Cambridge Monographs on Applied and Computational
  Mathematics, Vol. 17, Cambridge University Press, 2004, Theorem 9.13 and Corollary 9.14.
* Santosh Mohan Rajkumar, Dibyasri Barman, Kumar Vikram Singh, Debdipta Goswami, *On Data-Driven
  Koopman Representations of Nonlinear Delay Differential Equations*, arXiv:2604.03086 (2026)
  (source licensed under CC BY 4.0).

## Formalization notes

None.
-/

public section

open MeasureTheory Set Filter Function ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace Topology ContDiff Matrix

namespace PaperLib.RadialBasis

/-! ### 1. Wendland $C^2$ radial profile and kernel -/

/-- The radial Wendland $C^2$ profile $\psi_\ell(r) = \max(1 - |r|, 0)^\ell (\ell |r| + 1)$
with parameter $\ell \in \mathbb{N}$. -/
noncomputable def wendlandC2Profile (ℓ : ℕ) (r : ℝ) : ℝ :=
  Wendland.wendlandTruncPow ℓ |r| * ((ℓ : ℝ) * |r| + 1)

/-- Definitional unfolding of `PaperLib.RadialBasis.wendlandC2Profile`. -/
theorem wendlandC2Profile_def (ℓ : ℕ) (r : ℝ) :
    wendlandC2Profile ℓ r = Wendland.wendlandTruncPow ℓ |r| * ((ℓ : ℝ) * |r| + 1) := by rfl

/-- Every Wendland $C^2$ radial profile evaluates to $1$ at $r = 0$. -/
@[simp, grind =]
theorem wendlandC2Profile_zero (ℓ : ℕ) : wendlandC2Profile ℓ 0 = 1 := by
  simp [wendlandC2Profile]

/-- Evenness of `wendlandC2Profile`. -/
@[simp, grind =]
theorem wendlandC2Profile_neg (ℓ : ℕ) (r : ℝ) :
    wendlandC2Profile ℓ (-r) = wendlandC2Profile ℓ r := by
  simp [wendlandC2Profile, abs_neg]

/-- Compact support cutoff: `wendlandC2Profile ℓ r = 0` for $\ell \ge 1$ and $|r| \ge 1$. -/
@[simp, grind =]
theorem wendlandC2Profile_of_one_le (ℓ : ℕ) [NeZero ℓ] {r : ℝ} (hr : 1 ≤ |r|) :
    wendlandC2Profile ℓ r = 0 := by
  rw [wendlandC2Profile, Wendland.wendlandTruncPow_def, max_eq_right (sub_nonpos.mpr hr),
    zero_pow (NeZero.ne ℓ), zero_mul]

/-- Nonnegativity of `wendlandC2Profile` everywhere on $\mathbb{R}$. -/
theorem wendlandC2Profile_nonneg (ℓ : ℕ) (r : ℝ) : 0 ≤ wendlandC2Profile ℓ r := by
  rw [wendlandC2Profile, Wendland.wendlandTruncPow_def]
  have h1 : 0 ≤ max (1 - |r|) 0 := le_max_right _ _
  have h2 : 0 ≤ (ℓ : ℝ) * |r| + 1 := by positivity
  positivity

private lemma hasDerivAt_wendlandC2Poly (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) ^ ℓ * ((ℓ : ℝ) * s + 1))
      (-((ℓ : ℝ) * ((ℓ : ℝ) + 1) * t * (1 - t) ^ (ℓ - 1))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ ℓ) (-(ℓ : ℝ) * (1 - t) ^ (ℓ - 1)) t := by
    convert ((hasDerivAt_id' t).const_sub 1).pow ℓ using 1
    simp [mul_comm]
  have h2 : HasDerivAt (fun s : ℝ ↦ (ℓ : ℝ) * s + 1) (ℓ : ℝ) t := by
    simpa using ((hasDerivAt_id' t).const_mul (ℓ : ℝ)).add_const 1
  convert h1.mul h2 using 1
  have hpow : (1 - t) ^ ℓ = (1 - t) ^ (ℓ - 1) * (1 - t) := by
    rw [← pow_succ, Nat.sub_add_cancel hℓ]
  rw [hpow]; ring

/-- Strict upper bound `wendlandC2Profile ℓ r < 1` whenever $\ell \ge 1$ and $0 < |r|$. -/
theorem wendlandC2Profile_lt_one_of_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {r : ℝ} (hr : 0 < |r|) :
    wendlandC2Profile ℓ r < 1 := by
  rcases le_or_gt 1 |r| with hge | hlt
  · have : NeZero ℓ := ⟨by omega⟩
    rw [wendlandC2Profile_of_one_le ℓ hge]; exact zero_lt_one
  · rw [wendlandC2Profile_def, Wendland.wendlandTruncPow_def, max_eq_left (sub_nonneg.mpr hlt.le)]
    let f : ℝ → ℝ := fun s ↦ (1 - s) ^ ℓ * ((ℓ : ℝ) * s + 1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hr
      (by fun_prop : Continuous f).continuousOn (fun c _ ↦ hasDerivAt_wendlandC2Poly ℓ hℓ c)
    have hc0 : 0 < c := hc.1
    have hc1 : 0 < 1 - c := by linarith [hc.2]
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos : 0 < (ℓ : ℝ) * ((ℓ : ℝ) + 1) * c * (1 - c) ^ (ℓ - 1) := by positivity
    have hsub : (f |r| - f 0) / (|r| - 0) < 0 := by rw [← hslope]; linarith
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf0, sub_zero, div_lt_iff₀ hr, zero_mul] at hsub
    linarith

/-- Upper bound `wendlandC2Profile ℓ r ≤ 1` for every $\ell \ge 1$ and $r \in \mathbb{R}$. -/
theorem wendlandC2Profile_le_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r : ℝ) :
    wendlandC2Profile ℓ r ≤ 1 := by
  rcases eq_or_lt_of_le (abs_nonneg r) with hr0 | hr0
  · rw [wendlandC2Profile_def, ← hr0]; simp
  · exact (wendlandC2Profile_lt_one_of_pos hℓ hr0).le

/-- Identification of `wendlandC2Profile 4` with $20\,\phi_{3,1}(|r|)$. -/
theorem wendlandC2Profile_eq_twenty_mul_wendlandPhi31 (r : ℝ) :
    wendlandC2Profile 4 r = 20 * Wendland.wendlandPhi31 |r| := by
  rw [wendlandC2Profile_def, Wendland.wendlandTruncPow_def, Wendland.wendlandPhi31_eq]
  norm_num; ring

/-- The dimension-indexed compactly supported $C^2$ Wendland radial kernel
$K_d(x, y) = \psi_{\lfloor d / 2 \rfloor + 3}(\|x - y\|)$ on any seminormed space $E$. -/
noncomputable def wendlandC2Kernel (d : ℕ) {E : Type*} [SeminormedAddCommGroup E] (x y : E) : ℝ :=
  wendlandC2Profile (d / 2 + 3) ‖x - y‖

/-- Definitional unfolding of `RadialBasis.wendlandC2Kernel`. -/
theorem wendlandC2Kernel_def (d : ℕ) {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    wendlandC2Kernel d x y = wendlandC2Profile (d / 2 + 3) ‖x - y‖ := by rfl

/-- Symmetry of `wendlandC2Kernel`. -/
theorem wendlandC2Kernel_symm (d : ℕ) {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    wendlandC2Kernel d x y = wendlandC2Kernel d y x := by
  rw [wendlandC2Kernel_def, wendlandC2Kernel_def, norm_sub_rev]

/-- Diagonal normalization `wendlandC2Kernel d x x = 1`. -/
@[simp, grind =]
theorem wendlandC2Kernel_self (d : ℕ) {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    wendlandC2Kernel d x x = 1 := by
  simp [wendlandC2Kernel_def]

/-- Nonnegativity of `wendlandC2Kernel`. -/
theorem wendlandC2Kernel_nonneg (d : ℕ) {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    0 ≤ wendlandC2Kernel d x y :=
  wendlandC2Profile_nonneg _ _

/-- Unit upper bound `wendlandC2Kernel d x y ≤ 1`. -/
theorem wendlandC2Kernel_le_one (d : ℕ) {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    wendlandC2Kernel d x y ≤ 1 :=
  wendlandC2Profile_le_one (by omega) _

/-- Compact support cutoff: `wendlandC2Kernel d x y = 0` whenever $\|x - y\| \ge 1$. -/
theorem wendlandC2Kernel_eq_zero_of_one_le (d : ℕ) {E : Type*} [SeminormedAddCommGroup E]
    {x y : E} (h : 1 ≤ ‖x - y‖) :
    wendlandC2Kernel d x y = 0 := by
  rw [wendlandC2Kernel_def]
  exact wendlandC2Profile_of_one_le (d / 2 + 3) (by simpa [abs_of_nonneg (norm_nonneg _)] using h)

/-! ### 2. Quadratic origin bound, Lipschitz estimate, RKHS bounds, and $C^2$ regularity -/

/-- Quadratic Taylor bound near the origin:
$1 - \psi_\ell(r) \le \frac{\ell(\ell + 1)}{2} r^2$ for all $\ell \ge 1$ and $r \in \mathbb{R}$. -/
theorem one_sub_wendlandC2Profile_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r : ℝ) :
    1 - wendlandC2Profile ℓ r ≤ ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * r ^ 2 := by
  rcases le_or_gt 1 |r| with hr | hr
  · have : NeZero ℓ := ⟨by omega⟩
    rw [wendlandC2Profile_of_one_le ℓ hr, sub_zero]
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hcoeff : 1 ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 := by nlinarith
    have hsq : 1 ≤ r ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hr
    nlinarith
  · rcases eq_or_lt_of_le (abs_nonneg r) with hr0 | hr0
    · rw [abs_eq_zero.mp hr0.symm, wendlandC2Profile_zero]; norm_num
    · rw [wendlandC2Profile_def, Wendland.wendlandTruncPow_def,
        max_eq_left (sub_nonneg.mpr hr.le), ← sq_abs r]
      let c0 : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + 1)
      let g : ℝ → ℝ := fun s ↦ 1 - (1 - s) ^ ℓ * ((ℓ : ℝ) * s + 1) - (c0 / 2) * s ^ 2
      have hgderiv : ∀ t ∈ Set.Ioo 0 |r|,
          HasDerivAt g (c0 * t * ((1 - t) ^ (ℓ - 1) - 1)) t := fun t _ ↦ by
        have hq : HasDerivAt (fun s : ℝ ↦ (c0 / 2) * s ^ 2) (c0 * t) t := by
          convert ((hasDerivAt_pow 2 t).const_mul (c0 / 2)) using 1; ring
        convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_wendlandC2Poly ℓ hℓ t)).sub hq
          using 1
        dsimp [c0]; ring
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hr0
        (by fun_prop : Continuous g).continuousOn hgderiv
      have hc0 : 0 ≤ c := hc.1.le
      have hc1 : 0 ≤ 1 - c := by linarith [hc.2]
      have hpow_le : (1 - c) ^ (ℓ - 1) ≤ 1 := pow_le_one₀ hc1 (by linarith [hc.1])
      have hc0nn : 0 ≤ c0 * c := by dsimp [c0]; positivity
      have hsub : (g |r| - g 0) / (|r| - 0) ≤ 0 := by
        rw [← hslope]; exact mul_nonpos_of_nonneg_of_nonpos hc0nn (sub_nonpos.mpr hpow_le)
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0, sub_zero, sub_zero, div_le_iff₀ hr0, zero_mul] at hsub
      dsimp [g, c0] at hsub; linarith

/-- Quadratic Taylor bound near the diagonal for `wendlandC2Kernel`. -/
theorem one_sub_wendlandC2Kernel_le {E : Type*} [SeminormedAddCommGroup E] (d : ℕ) (x y : E) :
    1 - wendlandC2Kernel d x y ≤
      (((d / 2 + 3 : ℕ) : ℝ) * (((d / 2 + 3 : ℕ) : ℝ) + 1) / 2) * ‖x - y‖ ^ 2 := by
  rw [wendlandC2Kernel_def]; exact one_sub_wendlandC2Profile_le (by omega) ‖x - y‖

private lemma wendlandC2Profile_eq_poly_min {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r : ℝ) :
    wendlandC2Profile ℓ r = (1 - min |r| 1) ^ ℓ * ((ℓ : ℝ) * min |r| 1 + 1) := by
  rcases le_or_gt |r| 1 with hr | hr
  · rw [min_eq_left hr, wendlandC2Profile_def, Wendland.wendlandTruncPow_def,
      max_eq_left (sub_nonneg.mpr hr)]
  · have : NeZero ℓ := ⟨by omega⟩
    rw [min_eq_right hr.le, wendlandC2Profile_of_one_le ℓ hr.le, sub_self,
      zero_pow (NeZero.ne ℓ), zero_mul]

private lemma abs_min_one_sub_min_one_le (a b : ℝ) : |min a 1 - min b 1| ≤ |a - b| := by
  rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (sub_nonpos.mpr ha),
      abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]; linarith
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (sub_nonneg.mpr hb),
      abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]; linarith
  · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _

/-- Global Lipschitz continuity of `wendlandC2Profile ℓ` for every $\ell \ge 1$. -/
theorem abs_wendlandC2Profile_sub_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r₁ r₂ : ℝ) :
    |wendlandC2Profile ℓ r₁ - wendlandC2Profile ℓ r₂| ≤
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) * |r₁ - r₂| := by
  let f : ℝ → ℝ := fun s ↦ (1 - s) ^ ℓ * ((ℓ : ℝ) * s + 1)
  have hlt : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      |f u - f v| ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * |u - v| := by
    intro u v hu0 huv hv1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ huv
      (by fun_prop : Continuous f).continuousOn (fun c _ ↦ hasDerivAt_wendlandC2Poly ℓ hℓ c)
    have hc0 : 0 ≤ c := hu0.trans hc.1.le
    have h1c0 : 0 ≤ 1 - c := sub_nonneg.mpr (hc.2.le.trans hv1)
    have hpow_le : (1 - c) ^ (ℓ - 1) ≤ 1 := pow_le_one₀ h1c0 (by linarith)
    have hbound : |-((ℓ : ℝ) * ((ℓ : ℝ) + 1) * c * (1 - c) ^ (ℓ - 1))| ≤
        (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      calc (ℓ : ℝ) * ((ℓ : ℝ) + 1) * c * (1 - c) ^ (ℓ - 1)
          ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * 1 * 1 := by gcongr; exact hc.2.le.trans hv1
        _ = (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by ring
    have hv_pos : 0 < v - u := sub_pos.mpr huv
    have hdiff : f u - f v =
        -(-((ℓ : ℝ) * ((ℓ : ℝ) + 1) * c * (1 - c) ^ (ℓ - 1)) * (v - u)) := by
      rw [hslope, div_mul_cancel₀ _ hv_pos.ne']; ring
    rw [hdiff, abs_neg, abs_mul, abs_of_pos hv_pos, abs_sub_comm u v, abs_of_pos hv_pos]
    exact mul_le_mul_of_nonneg_right hbound hv_pos.le
  have hf_lip : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      |f a - f b| ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * |a - b| := by
    intro a b ha0 ha1 hb0 hb1
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hlt ha0 hab hb1
    · simp
    · rw [abs_sub_comm (f a) (f b), abs_sub_comm a b]; exact hlt hb0 hba ha1
  rw [wendlandC2Profile_eq_poly_min hℓ r₁, wendlandC2Profile_eq_poly_min hℓ r₂]
  calc |f (min |r₁| 1) - f (min |r₂| 1)|
      ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * |min |r₁| 1 - min |r₂| 1| :=
        hf_lip (le_min (abs_nonneg _) zero_le_one) (min_le_right _ _)
          (le_min (abs_nonneg _) zero_le_one) (min_le_right _ _)
    _ ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * abs (|r₁| - |r₂|) :=
        mul_le_mul_of_nonneg_left (abs_min_one_sub_min_one_le |r₁| |r₂|) (by positivity)
    _ ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * |r₁ - r₂| :=
        mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub r₁ r₂) (by positivity)

/-- Global Lipschitz bound for `wendlandC2Kernel d` in each argument. -/
theorem abs_wendlandC2Kernel_sub_le {E : Type*} [SeminormedAddCommGroup E] (d : ℕ) (x y₁ y₂ : E) :
    |wendlandC2Kernel d x y₁ - wendlandC2Kernel d x y₂| ≤
      ((d / 2 + 3 : ℕ) : ℝ) * (((d / 2 + 3 : ℕ) : ℝ) + 1) * ‖y₁ - y₂‖ := by
  rw [wendlandC2Kernel_def, wendlandC2Kernel_def]
  calc |wendlandC2Profile (d / 2 + 3) ‖x - y₁‖ - wendlandC2Profile (d / 2 + 3) ‖x - y₂‖|
      ≤ ((d / 2 + 3 : ℕ) : ℝ) * (((d / 2 + 3 : ℕ) : ℝ) + 1) * |‖x - y₁‖ - ‖x - y₂‖| :=
        abs_wendlandC2Profile_sub_le (by omega) _ _
    _ ≤ ((d / 2 + 3 : ℕ) : ℝ) * (((d / 2 + 3 : ℕ) : ℝ) + 1) * ‖(x - y₁) - (x - y₂)‖ := by
        gcongr; exact abs_norm_sub_norm_le (x - y₁) (x - y₂)
    _ = ((d / 2 + 3 : ℕ) : ℝ) * (((d / 2 + 3 : ℕ) : ℝ) + 1) * ‖y₁ - y₂‖ := by
        rw [show (x - y₁) - (x - y₂) = y₂ - y₁ by abel, norm_sub_rev]

/-- Every RKHS kernel section of `wendlandC2Kernel d` has unit Hilbert norm. -/
theorem norm_kerFun_wendlandC2Kernel {E H : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ] {d : ℕ}
    (hK : ∀ x y : E, RKHS.kernel H x y 1 = wendlandC2Kernel d x y) (x : E) :
    ‖RKHS.kerFun H x 1‖ = 1 := by
  have hsq : ‖RKHS.kerFun H x 1‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, RKHS.kerFun_inner, RKHS.kerFun_apply, hK x x,
      wendlandC2Kernel_self]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Quantitative Lipschitz continuity of the RKHS feature map $x \mapsto k_x$ for
`wendlandC2Kernel d`. -/
theorem norm_kerFun_sub_wendlandC2Kernel_le {E H : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ] {d : ℕ}
    (hK : ∀ x y : E, RKHS.kernel H x y 1 = wendlandC2Kernel d x y) (x y : E) :
    ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ≤
      Real.sqrt (((d / 2 + 3 : ℕ) : ℝ) * (((d / 2 + 3 : ℕ) : ℝ) + 1)) * ‖x - y‖ := by
  let C : ℝ := ((d / 2 + 3 : ℕ) : ℝ) * (((d / 2 + 3 : ℕ) : ℝ) + 1)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hinner : ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ = wendlandC2Kernel d x y := by
    rw [RKHS.kerFun_inner, RKHS.kerFun_apply, hK x y]; simp
  have hsq : ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ^ 2 ≤ C * ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_kerFun_wendlandC2Kernel hK x, norm_kerFun_wendlandC2Kernel hK y,
      hinner]
    have h1 := one_sub_wendlandC2Kernel_le (E := E) d x y
    dsimp [C]; linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC_nn, Real.sqrt_sq (norm_nonneg _)] at hsqrt

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' x : ℝ}
    (hle : HasDerivWithinAt f f' (Set.Iic x) x)
    (hge : HasDerivWithinAt f f' (Set.Ici x) x) : HasDerivAt f f' x := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := x)]
  exact hle.union hge

private lemma hasDerivAt_cutoff_one {P P' F F' : ℝ → ℝ}
    (hP : ∀ u, HasDerivAt P (P' u) u) (hP1 : P 1 = 0) (hP'1 : P' 1 = 0)
    (hFle : ∀ u ≤ 1, F u = P u) (hFge : ∀ u ≥ 1, F u = 0)
    (hF'le : ∀ u ≤ 1, F' u = P' u) (hF'ge : ∀ u ≥ 1, F' u = 0) (u : ℝ) :
    HasDerivAt F (F' u) u := by
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · rw [hF'le u hlt.le]
    refine (hP u).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs; exact hFle s hs.le
  · refine hasDerivAt_of_Iic_Ici ?_ ?_
    · have hp : HasDerivWithinAt P (F' 1) (Set.Iic 1) 1 := by
        rw [hF'le 1 le_rfl]; exact (hP 1).hasDerivWithinAt
      exact hp.congr (fun s hs ↦ hFle s hs) (by rw [hFle 1 le_rfl])
    · have hz : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (F' 1) (Set.Ici 1) 1 := by
        rw [hF'le 1 le_rfl, hP'1]; exact (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt
      exact hz.congr (fun s hs ↦ hFge s hs) (by rw [hFle 1 le_rfl, hP1])
  · rw [hF'ge u hgt.le]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs; exact hFge s hs.le

private def wendlandC2HalfProfile (ℓ : ℕ) (u : ℝ) : ℝ :=
  max (1 - u) 0 ^ ℓ * ((ℓ : ℝ) * u + 1)

private def wendlandC2HalfDeriv1 (ℓ : ℕ) (u : ℝ) : ℝ :=
  -((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * u * max (1 - u) 0 ^ (ℓ - 1)

private def wendlandC2HalfDeriv2 (ℓ : ℕ) (u : ℝ) : ℝ :=
  (ℓ : ℝ) * ((ℓ : ℝ) + 1) * max (1 - u) 0 ^ (ℓ - 2) * ((ℓ : ℝ) * u - 1)

private def wendlandC2Deriv1 (ℓ : ℕ) (r : ℝ) : ℝ :=
  -((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * r * max (1 - |r|) 0 ^ (ℓ - 1)

private def wendlandC2Deriv2 (ℓ : ℕ) (r : ℝ) : ℝ :=
  (ℓ : ℝ) * ((ℓ : ℝ) + 1) * max (1 - |r|) 0 ^ (ℓ - 2) * ((ℓ : ℝ) * |r| - 1)

private lemma hasDerivAt_wendlandC2Poly1 (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * s * (1 - s) ^ (ℓ - 1))
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (1 - t) ^ (ℓ - 2) * ((ℓ : ℝ) * t - 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * s)
      (-((ℓ : ℝ) * ((ℓ : ℝ) + 1))) t := by
    simpa using (hasDerivAt_id' t).const_mul (-((ℓ : ℝ) * ((ℓ : ℝ) + 1)))
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (ℓ - 1))
      (-((ℓ - 1 : ℕ) : ℝ) * (1 - t) ^ (ℓ - 2)) t := by
    have h := ((hasDerivAt_id' t).const_sub 1).pow (ℓ - 1)
    convert h using 1
    simp [show ℓ - 1 - 1 = ℓ - 2 by omega, mul_comm]
  convert h1.mul h2 using 1
  have hpow : (1 - t) ^ (ℓ - 1) = (1 - t) ^ (ℓ - 2) * (1 - t) := by
    rw [← pow_succ]; congr 1; omega
  have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hpow, hcast]; ring

private lemma hasDerivAt_wendlandC2HalfProfile {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (u : ℝ) :
    HasDerivAt (wendlandC2HalfProfile ℓ) (wendlandC2HalfDeriv1 ℓ u) u := by
  refine hasDerivAt_cutoff_one
    (P := fun s ↦ (1 - s) ^ ℓ * ((ℓ : ℝ) * s + 1))
    (P' := fun s ↦ -((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * s * (1 - s) ^ (ℓ - 1))
    (F := wendlandC2HalfProfile ℓ) (F' := wendlandC2HalfDeriv1 ℓ)
    (fun s ↦ by convert hasDerivAt_wendlandC2Poly ℓ (by omega) s using 1; ring)
    (by rw [sub_self, zero_pow (by omega), zero_mul])
    (by rw [sub_self, zero_pow (by omega), mul_zero])
    (fun s hs ↦ by rw [wendlandC2HalfProfile, max_eq_left (sub_nonneg.mpr hs)])
    (fun s hs ↦ by
      rw [wendlandC2HalfProfile, max_eq_right (sub_nonpos.mpr hs), zero_pow (by omega), zero_mul])
    (fun s hs ↦ by rw [wendlandC2HalfDeriv1, max_eq_left (sub_nonneg.mpr hs)])
    (fun s hs ↦ by
      rw [wendlandC2HalfDeriv1, max_eq_right (sub_nonpos.mpr hs), zero_pow (by omega), mul_zero])
    u

private lemma hasDerivAt_wendlandC2HalfDeriv1 {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (u : ℝ) :
    HasDerivAt (wendlandC2HalfDeriv1 ℓ) (wendlandC2HalfDeriv2 ℓ u) u := by
  refine hasDerivAt_cutoff_one
    (P := fun s ↦ -((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * s * (1 - s) ^ (ℓ - 1))
    (P' := fun s ↦ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (1 - s) ^ (ℓ - 2) * ((ℓ : ℝ) * s - 1))
    (F := wendlandC2HalfDeriv1 ℓ) (F' := wendlandC2HalfDeriv2 ℓ)
    (hasDerivAt_wendlandC2Poly1 ℓ (by omega))
    (by rw [sub_self, zero_pow (by omega), mul_zero])
    (by rw [sub_self, zero_pow (by omega), mul_zero, zero_mul])
    (fun s hs ↦ by rw [wendlandC2HalfDeriv1, max_eq_left (sub_nonneg.mpr hs)])
    (fun s hs ↦ by
      rw [wendlandC2HalfDeriv1, max_eq_right (sub_nonpos.mpr hs), zero_pow (by omega), mul_zero])
    (fun s hs ↦ by rw [wendlandC2HalfDeriv2, max_eq_left (sub_nonneg.mpr hs)])
    (fun s hs ↦ by
      rw [wendlandC2HalfDeriv2, max_eq_right (sub_nonpos.mpr hs), zero_pow (by omega), mul_zero,
        zero_mul])
    u

private lemma wendlandC2Profile_eq_halfProfile (ℓ : ℕ) (r : ℝ) :
    wendlandC2Profile ℓ r = wendlandC2HalfProfile ℓ |r| := by
  rw [wendlandC2Profile_def, Wendland.wendlandTruncPow_def, wendlandC2HalfProfile]

private lemma hasDerivAt_wendlandC2Profile {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (r : ℝ) :
    HasDerivAt (wendlandC2Profile ℓ) (wendlandC2Deriv1 ℓ r) r := by
  rcases lt_trichotomy 0 r with hr | rfl | hr
  · refine ((hasDerivAt_wendlandC2HalfProfile hℓ r).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hr] with s hs
      rw [wendlandC2Profile_eq_halfProfile, abs_of_pos hs]
    · simp [wendlandC2HalfDeriv1, wendlandC2Deriv1, abs_of_pos hr]
  · have hright : HasDerivWithinAt (wendlandC2Profile ℓ) 0 (Set.Ici 0) 0 := by
      have hp : HasDerivWithinAt (wendlandC2HalfProfile ℓ) 0 (Set.Ici 0) 0 := by
        simpa [wendlandC2HalfDeriv1] using (hasDerivAt_wendlandC2HalfProfile hℓ 0).hasDerivWithinAt
      exact hp.congr (fun s hs ↦ by rw [wendlandC2Profile_eq_halfProfile, abs_of_nonneg hs])
        (by simp [wendlandC2Profile_eq_halfProfile])
    have hleft : HasDerivWithinAt (wendlandC2Profile ℓ) 0 (Set.Iic 0) 0 := by
      have hright' : HasDerivWithinAt (wendlandC2Profile ℓ) 0 (Set.Ici 0) (-(0 : ℝ)) := by
        simpa only [neg_zero] using hright
      have hcomp := hright'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
        (fun s hs ↦ Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp hs)))
      simpa [Function.comp_def, wendlandC2Profile_neg] using hcomp
    simpa [wendlandC2Deriv1] using hasDerivAt_of_Iic_Ici hleft hright
  · have hpos := (hasDerivAt_wendlandC2HalfProfile hℓ (-r)).comp r (hasDerivAt_neg r)
    refine (hpos.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hr] with s hs
      simp [wendlandC2Profile_eq_halfProfile, abs_of_neg hs]
    · simp [wendlandC2HalfDeriv1, wendlandC2Deriv1, abs_of_neg hr]

private lemma hasDerivAt_wendlandC2Deriv1 {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (r : ℝ) :
    HasDerivAt (wendlandC2Deriv1 ℓ) (wendlandC2Deriv2 ℓ r) r := by
  rcases lt_trichotomy 0 r with hr | rfl | hr
  · refine ((hasDerivAt_wendlandC2HalfDeriv1 hℓ r).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hr] with s hs
      simp [wendlandC2Deriv1, wendlandC2HalfDeriv1, abs_of_pos hs]
    · simp [wendlandC2HalfDeriv2, wendlandC2Deriv2, abs_of_pos hr]
  · have hright : HasDerivWithinAt (wendlandC2Deriv1 ℓ) (-((ℓ : ℝ) * ((ℓ : ℝ) + 1)))
        (Set.Ici 0) 0 := by
      have hp : HasDerivWithinAt (wendlandC2HalfDeriv1 ℓ) (-((ℓ : ℝ) * ((ℓ : ℝ) + 1)))
          (Set.Ici 0) 0 := by
        simpa [wendlandC2HalfDeriv2] using
          (hasDerivAt_wendlandC2HalfDeriv1 hℓ 0).hasDerivWithinAt
      exact hp.congr (fun s hs ↦ by simp [wendlandC2Deriv1, wendlandC2HalfDeriv1,
        abs_of_nonneg hs]) (by simp [wendlandC2Deriv1, wendlandC2HalfDeriv1])
    have hleft : HasDerivWithinAt (wendlandC2Deriv1 ℓ) (-((ℓ : ℝ) * ((ℓ : ℝ) + 1)))
        (Set.Iic 0) 0 := by
      have hright' : HasDerivWithinAt (wendlandC2Deriv1 ℓ) (-((ℓ : ℝ) * ((ℓ : ℝ) + 1)))
          (Set.Ici 0) (-(0 : ℝ)) := by
        simpa only [neg_zero] using hright
      have hcomp := (hright'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
        (fun s hs ↦ Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp hs)))).neg
      refine (hcomp.congr_deriv (by ring)).congr (fun s _ ↦ ?_) ?_
      · dsimp [Function.comp_def, Pi.neg_apply]
        simp [wendlandC2Deriv1, abs_neg]
      · dsimp [Function.comp_def, Pi.neg_apply]
        simp [wendlandC2Deriv1]
    simpa [wendlandC2Deriv2] using hasDerivAt_of_Iic_Ici hleft hright
  · have hpos := ((hasDerivAt_wendlandC2HalfDeriv1 hℓ (-r)).comp r (hasDerivAt_neg r)).neg
    refine (hpos.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hr] with s hs
      simp [Function.comp_def, wendlandC2Deriv1, wendlandC2HalfDeriv1, abs_of_neg hs]
    · simp [wendlandC2HalfDeriv2, wendlandC2Deriv2, abs_of_neg hr]

/-- Global $C^2(\mathbb{R})$ regularity of `wendlandC2Profile ℓ` for every $\ell \ge 3$. -/
theorem contDiff_wendlandC2Profile {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ContDiff ℝ 2 (wendlandC2Profile ℓ) := by
  have hd0 : Differentiable ℝ (wendlandC2Profile ℓ) :=
    fun r ↦ (hasDerivAt_wendlandC2Profile (by omega) r).differentiableAt
  have hderiv0 : deriv (wendlandC2Profile ℓ) = wendlandC2Deriv1 ℓ :=
    funext fun r ↦ (hasDerivAt_wendlandC2Profile (by omega) r).deriv
  have hd1 : Differentiable ℝ (wendlandC2Deriv1 ℓ) :=
    fun r ↦ (hasDerivAt_wendlandC2Deriv1 hℓ r).differentiableAt
  have hderiv1 : deriv (wendlandC2Deriv1 ℓ) = wendlandC2Deriv2 ℓ :=
    funext fun r ↦ (hasDerivAt_wendlandC2Deriv1 hℓ r).deriv
  have hc2 : Continuous (wendlandC2Deriv2 ℓ) := by unfold wendlandC2Deriv2; fun_prop
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hd0, by simp, ?_⟩
  rw [hderiv0, contDiff_one_iff_deriv, hderiv1]
  exact ⟨hd1, hc2⟩

section InnerProductRegularity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma hasFDerivAt_norm_of_ne_zero {w : V} (hw : w ≠ 0) :
    HasFDerivAt (fun v : V ↦ ‖v‖) (‖w‖⁻¹ • innerSL ℝ w) w := by
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm)).comp_hasFDerivAt w
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  change HasFDerivAt (fun v : V ↦ Real.sqrt (‖v‖ ^ 2)) _ w at hsqrt
  rw [show (fun v : V ↦ Real.sqrt (‖v‖ ^ 2)) = fun v : V ↦ ‖v‖ by
    ext v; exact Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (norm_nonneg w)] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext u
  simp only [smul_apply, two_smul, add_apply, smul_eq_mul]
  field_simp [hnorm]; ring

private lemma hasFDerivAt_wendlandC2_radial {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (w : V) :
    HasFDerivAt (fun v : V ↦ wendlandC2Profile ℓ ‖v‖)
      ((-((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * max (1 - ‖w‖) 0 ^ (ℓ - 1)) • innerSL ℝ w) w := by
  by_cases hw : w = 0
  · subst hw
    simp only [norm_zero, sub_zero, map_zero, smul_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    let C : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2
    have hC_pos : 0 < C := by
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp [C]; positivity
    filter_upwards [Metric.ball_mem_nhds (0 : V) (div_pos hε hC_pos)] with h hh
    simp only [zero_add, norm_zero, wendlandC2Profile_zero, zero_apply, sub_zero, Real.norm_eq_abs]
    have hle1 : wendlandC2Profile ℓ ‖h‖ ≤ 1 := wendlandC2Profile_le_one (by omega) ‖h‖
    have hbound : 1 - wendlandC2Profile ℓ ‖h‖ ≤ C * ‖h‖ ^ 2 :=
      one_sub_wendlandC2Profile_le (by omega) ‖h‖
    have hnorm_h : ‖h‖ < ε / C := by simpa [Metric.mem_ball, dist_zero_right] using hh
    rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
    calc 1 - wendlandC2Profile ℓ ‖h‖
        ≤ C * ‖h‖ ^ 2 := hbound
      _ = (C * ‖h‖) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := by gcongr; exact ((lt_div_iff₀' hC_pos).mp hnorm_h).le
  · have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    refine ((hasDerivAt_wendlandC2Profile hℓ ‖w‖).comp_hasFDerivAt w
      (hasFDerivAt_norm_of_ne_zero hw)).congr_fderiv ?_
    ext u
    simp only [wendlandC2Deriv1, abs_of_nonneg (norm_nonneg w), smul_apply, smul_eq_mul]
    field_simp [hnorm]

private lemma norm_smulRight_le_mul (A B : V →L[ℝ] ℝ) : ‖A.smulRight B‖ ≤ ‖A‖ * ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  simp only [smulRight_apply, norm_smul, Real.norm_eq_abs]
  calc |A u| * ‖B‖ ≤ (‖A‖ * ‖u‖) * ‖B‖ := by gcongr; exact A.le_opNorm u
    _ = ‖A‖ * ‖B‖ * ‖u‖ := by ring

private lemma hasDerivAt_max_sub_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max (1 - s) 0 ^ ℓ)
      (-((ℓ : ℝ) * max (1 - u) 0 ^ (ℓ - 1))) u := by
  refine hasDerivAt_cutoff_one
    (P := fun s ↦ (1 - s) ^ ℓ)
    (P' := fun s ↦ -((ℓ : ℝ) * (1 - s) ^ (ℓ - 1)))
    (F := fun s ↦ max (1 - s) 0 ^ ℓ)
    (F' := fun s ↦ -((ℓ : ℝ) * max (1 - s) 0 ^ (ℓ - 1)))
    (fun s ↦ by convert ((hasDerivAt_id' s).const_sub 1).pow ℓ using 1; simp [mul_comm])
    (by rw [sub_self, zero_pow (by omega)])
    (by rw [sub_self, zero_pow (by omega), mul_zero, neg_zero])
    (fun s hs ↦ by rw [max_eq_left (sub_nonneg.mpr hs)])
    (fun s hs ↦ by rw [max_eq_right (sub_nonpos.mpr hs), zero_pow (by omega)])
    (fun s hs ↦ by rw [max_eq_left (sub_nonneg.mpr hs)])
    (fun s hs ↦ by rw [max_eq_right (sub_nonpos.mpr hs), zero_pow (by omega), mul_zero, neg_zero])
    u

private lemma contDiff_one_truncPow_mul_innerSL {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ContDiff ℝ 1 (fun w : V ↦ max (1 - ‖w‖) 0 ^ (ℓ - 1) • innerSL ℝ w) := by
  let L₀ : V →L[ℝ] (V →L[ℝ] ℝ) := innerSL ℝ (E := V)
  let H : V → (V →L[ℝ] ℝ) := fun w ↦ max (1 - ‖w‖) 0 ^ (ℓ - 1) • L₀ w
  let DH : V → (V →L[ℝ] (V →L[ℝ] ℝ)) := fun w ↦
    max (1 - ‖w‖) 0 ^ (ℓ - 1) • L₀ -
      ((((ℓ - 1 : ℕ) : ℝ) * max (1 - ‖w‖) 0 ^ (ℓ - 2) * ‖w‖⁻¹) • L₀ w).smulRight (L₀ w)
  have hH_deriv : ∀ w : V, HasFDerivAt H (DH w) w := fun w ↦ by
    by_cases hw : w = 0
    · subst hw
      rw [show DH 0 = L₀ by simp [DH, L₀],
        hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro ε hε
      have hcont : Continuous (fun v : V ↦ max (1 - ‖v‖) 0 ^ (ℓ - 1) - 1) := by fun_prop
      have htend : Tendsto (fun v : V ↦ max (1 - ‖v‖) 0 ^ (ℓ - 1) - 1) (𝓝 0) (𝓝 0) := by
        simpa using hcont.tendsto 0
      filter_upwards [Metric.tendsto_nhds.mp htend ε hε] with h hh
      simp only [H, zero_add, norm_zero, sub_zero, map_zero, smul_zero]
      rw [show max (1 - ‖h‖) 0 ^ (ℓ - 1) • L₀ h - L₀ h =
          (max (1 - ‖h‖) 0 ^ (ℓ - 1) - 1) • L₀ h by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (by simpa [Real.dist_eq] using hh.le) (innerSL_apply_norm ℝ h).le
        (norm_nonneg _) hε.le
    · have h1d : HasDerivAt (fun r : ℝ ↦ max (1 - r) 0 ^ (ℓ - 1))
          (-(((ℓ - 1 : ℕ) : ℝ) * max (1 - ‖w‖) 0 ^ (ℓ - 2))) ‖w‖ := by
        simpa [show ℓ - 1 - 1 = ℓ - 2 by omega] using
          hasDerivAt_max_sub_pow (ℓ := ℓ - 1) (by omega) ‖w‖
      have hpow : HasFDerivAt (fun v : V ↦ max (1 - ‖v‖) 0 ^ (ℓ - 1))
          (-(((ℓ - 1 : ℕ) : ℝ) * max (1 - ‖w‖) 0 ^ (ℓ - 2) * ‖w‖⁻¹) • L₀ w) w := by
        refine (h1d.comp_hasFDerivAt w (hasFDerivAt_norm_of_ne_zero hw)).congr_fderiv ?_
        ext u; simp only [L₀, smul_apply, smul_eq_mul]; ring
      refine (hpow.smul (L₀.hasFDerivAt (x := w))).congr_fderiv ?_
      ext u v; simp only [DH, sub_apply, add_apply, smul_apply, smulRight_apply, smul_eq_mul]; ring
  have hDH_cont : Continuous DH := by
    let T : V → (V →L[ℝ] (V →L[ℝ] ℝ)) := fun v ↦
      ((((ℓ - 1 : ℕ) : ℝ) * max (1 - ‖v‖) 0 ^ (ℓ - 2) * ‖v‖⁻¹) • L₀ v).smulRight (L₀ v)
    refine ((by fun_prop : Continuous fun v : V ↦ max (1 - ‖v‖) 0 ^ (ℓ - 1)).smul
      continuous_const).sub (continuous_iff_continuousAt.mpr fun w ↦ ?_)
    change ContinuousAt T w
    by_cases hw : w = 0
    · subst hw
      rw [ContinuousAt, show T 0 = 0 by simp [T]]
      refine squeeze_zero_norm
          (a := fun v : V ↦ ((ℓ - 1 : ℕ) : ℝ) * max (1 - ‖v‖) 0 ^ (ℓ - 2) * ‖v‖)
          (fun v ↦ ?_) ?_
      · have hmax : 0 ≤ max (1 - ‖v‖) 0 := le_max_right _ _
        calc ‖T v‖
            ≤ ‖(((ℓ - 1 : ℕ) : ℝ) * max (1 - ‖v‖) 0 ^ (ℓ - 2) * ‖v‖⁻¹) • L₀ v‖ *
                ‖L₀ v‖ := norm_smulRight_le_mul _ _
          _ = ((ℓ - 1 : ℕ) : ℝ) * max (1 - ‖v‖) 0 ^ (ℓ - 2) * ‖v‖⁻¹ * ‖v‖ * ‖v‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
                show ‖L₀ v‖ = ‖v‖ from innerSL_apply_norm ℝ v, mul_assoc]
          _ ≤ ((ℓ - 1 : ℕ) : ℝ) * max (1 - ‖v‖) 0 ^ (ℓ - 2) * ‖v‖ := by
              by_cases hv : ‖v‖ = 0 <;> simp [hv, mul_assoc]
      · have hc0 : Continuous
            (fun v : V ↦ ((ℓ - 1 : ℕ) : ℝ) * max (1 - ‖v‖) 0 ^ (ℓ - 2) * ‖v‖) := by fun_prop
        simpa using hc0.tendsto 0
    · have hscalar : ContinuousAt
          (fun v : V ↦ ((ℓ - 1 : ℕ) : ℝ) * max (1 - ‖v‖) 0 ^ (ℓ - 2) * ‖v‖⁻¹) w :=
        ((by fun_prop : Continuous
          fun v : V ↦ ((ℓ - 1 : ℕ) : ℝ) * max (1 - ‖v‖) 0 ^ (ℓ - 2)).continuousAt).mul
          (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hw))
      exact (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := V) (F := V →L[ℝ] ℝ)).continuous
        |>.continuousAt.comp
          ((hscalar.smul L₀.continuous.continuousAt).prodMk L₀.continuous.continuousAt)
  exact contDiff_one_iff_fderiv.mpr
    ⟨fun w ↦ (hH_deriv w).differentiableAt, (funext fun w ↦ (hH_deriv w).fderiv) ▸ hDH_cont⟩

/-- **Global $C^2$ regularity of `wendlandC2Kernel d`** on any real inner-product space $V$. -/
theorem contDiff_wendlandC2Kernel (d : ℕ) :
    ContDiff ℝ 2 (Function.uncurry (wendlandC2Kernel d (E := V))) := by
  let ℓ : ℕ := d / 2 + 3
  let G : V → ℝ := fun w ↦ wendlandC2Profile ℓ ‖w‖
  have hG : ContDiff ℝ 2 G := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun w ↦ (hasFDerivAt_wendlandC2_radial (by omega) w).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ G = (-((ℓ : ℝ) * ((ℓ : ℝ) + 1))) •
        fun w : V ↦ max (1 - ‖w‖) 0 ^ (ℓ - 1) • innerSL ℝ w by
      ext w u; rw [(hasFDerivAt_wendlandC2_radial (by omega) w).fderiv]; simp [smul_smul]]
    exact (contDiff_one_truncPow_mul_innerSL (V := V) (by omega)).const_smul
      (-((ℓ : ℝ) * ((ℓ : ℝ) + 1)))
  exact hG.comp (contDiff_fst.sub contDiff_snd)

end InnerProductRegularity

/-! ### 3. Unconditional two-point positive definiteness and sharpness counterexamples -/

section BaseAndSharpness

/-- Unconditional $2 \times 2$ collocation positive definiteness on any seminormed space whenever
the two nodes satisfy $\|x_0 - x_1\| > 0$. -/
theorem posDef_wendlandC2Kernel_finTwo_of_norm_pos {E : Type*} [SeminormedAddCommGroup E] (d : ℕ)
    {x₀ x₁ : E} (hpos : 0 < ‖x₀ - x₁‖) :
    Matrix.PosDef (fun i j : Fin 2 ↦ wendlandC2Kernel d (![x₀, x₁] i) (![x₀, x₁] j)) := by
  let a : ℝ := wendlandC2Kernel d x₀ x₁
  have ha_nn : 0 ≤ a := wendlandC2Kernel_nonneg d x₀ x₁
  have ha_lt : a < 1 := by
    dsimp [a]
    rw [wendlandC2Kernel_def]
    exact wendlandC2Profile_lt_one_of_pos (by omega) (by simpa [abs_of_pos hpos] using hpos)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.IsHermitian.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [wendlandC2Kernel_symm],
     fun v hv ↦ ?_⟩
  have hq : star v ⬝ᵥ
      ((fun i j : Fin 2 ↦ wendlandC2Kernel d (![x₀, x₁] i) (![x₀, x₁] j)) *ᵥ v) =
      (1 - a) * (v 0 ^ 2 + v 1 ^ 2) + a * (v 0 + v 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, wendlandC2Kernel_self,
      wendlandC2Kernel_symm d x₁ x₀]
    dsimp [a]; ring
  rw [hq]
  have hv_sq : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra hle
    have h0 : v 0 ^ 2 + v 1 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    exact hv (funext fun i ↦ by fin_cases i <;> simp [hv0, hv1])
  have h1 : 0 < (1 - a) * (v 0 ^ 2 + v 1 ^ 2) := mul_pos (sub_pos.mpr ha_lt) hv_sq
  have h2 : 0 ≤ a * (v 0 + v 1) ^ 2 := mul_nonneg ha_nn (sq_nonneg _)
  linarith

/-- Unconditional $2 \times 2$ collocation positive definiteness on any normed space at any two
distinct points $x_0 \ne x_1$. -/
theorem posDef_wendlandC2Kernel_finTwo {E : Type*} [NormedAddCommGroup E] (d : ℕ)
    {x₀ x₁ : E} (hne : x₀ ≠ x₁) :
    Matrix.PosDef (fun i j : Fin 2 ↦ wendlandC2Kernel d (![x₀, x₁] i) (![x₀, x₁] j)) :=
  posDef_wendlandC2Kernel_finTwo_of_norm_pos d (norm_pos_iff.mpr (sub_ne_zero.mpr hne))

/-- Sharpness of injectivity: when $x_0 = x_1$, the $2 \times 2$ collocation matrix of
`wendlandC2Kernel d` is singular and fails `Matrix.PosDef`. -/
theorem not_isStrictlyPosDefKernel_wendlandC2Kernel_coincident
    {E : Type*} [SeminormedAddCommGroup E] (d : ℕ) {x₀ x₁ : E} (heq : x₀ = x₁) :
    ¬ Matrix.PosDef (fun i j : Fin 2 ↦ wendlandC2Kernel d (![x₀, x₁] i) (![x₀, x₁] j)) := by
  intro hpd
  let v : Fin 2 → ℝ := ![1, -1]
  have hv : v ≠ 0 := fun h0 ↦ by simpa [v] using congrFun h0 0
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv
  have hzero : star v ⬝ᵥ
      ((fun i j : Fin 2 ↦ wendlandC2Kernel d (![x₀, x₁] i) (![x₀, x₁] j)) *ᵥ v) = 0 := by
    subst heq; simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  linarith

/-- Sharpness of separation (`NormedAddCommGroup`): on any seminormed space admitting distinct
points with $\|x_0 - x_1\| = 0$, `wendlandC2Kernel d` is not strictly positive definite. -/
theorem not_isStrictlyPosDefKernel_wendlandC2Kernel_of_norm_sub_eq_zero
    {E : Type*} [SeminormedAddCommGroup E] (d : ℕ) {x₀ x₁ : E}
    (hne : x₀ ≠ x₁) (hnorm : ‖x₀ - x₁‖ = 0) :
    ¬ Matrix.IsStrictlyPosDefKernel (wendlandC2Kernel d (E := E)) := by
  intro hspd
  have hinj : Function.Injective ![x₀, x₁] := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hpd := hspd.posDef_of_injective hinj
  let v : Fin 2 → ℝ := ![1, -1]
  have hv : v ≠ 0 := fun h0 ↦ by simpa [v] using congrFun h0 0
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv
  have h10 : wendlandC2Kernel d x₁ x₀ = 1 := by
    rw [wendlandC2Kernel_symm, wendlandC2Kernel_def, hnorm, wendlandC2Profile_zero]
  have h01 : wendlandC2Kernel d x₀ x₁ = 1 := by
    rw [wendlandC2Kernel_def, hnorm, wendlandC2Profile_zero]
  have hzero : star v ⬝ᵥ
      ((Matrix.of fun i j : Fin 2 ↦ wendlandC2Kernel d (![x₀, x₁] i) (![x₀, x₁] j)) *ᵥ v) = 0 := by
    simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01, h10]
  linarith

private lemma eqOn_deriv_of_isOpen {U : Set ℝ} (hU : IsOpen U) {f₁ f₂ : ℝ → ℝ} (h : EqOn f₁ f₂ U) :
    EqOn (deriv f₁) (deriv f₂) U :=
  fun _ hx ↦ Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h)

private lemma deriv_wendlandC2Poly (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    deriv (fun r : ℝ ↦ (1 - r) ^ ℓ * ((ℓ : ℝ) * r + 1)) =
      fun r ↦ -((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * r * (1 - r) ^ (ℓ - 1) :=
  funext fun r ↦ by convert (hasDerivAt_wendlandC2Poly ℓ hℓ r).deriv using 1; ring

private lemma deriv_two_wendlandC2Poly (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    deriv (deriv fun r : ℝ ↦ (1 - r) ^ ℓ * ((ℓ : ℝ) * r + 1)) =
      fun r ↦ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (1 - r) ^ (ℓ - 2) * ((ℓ : ℝ) * r - 1) :=
  (deriv_wendlandC2Poly ℓ (by omega)) ▸
    funext fun r ↦ (hasDerivAt_wendlandC2Poly1 ℓ hℓ r).deriv

private lemma deriv_three_wendlandC2Poly (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    deriv (deriv (deriv fun r : ℝ ↦ (1 - r) ^ ℓ * ((ℓ : ℝ) * r + 1))) =
      fun r ↦ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (1 - r) ^ (ℓ - 3) *
        (((ℓ : ℝ) - 2) * (1 - (ℓ : ℝ) * r) + (ℓ : ℝ) * (1 - r)) := by
  rw [deriv_two_wendlandC2Poly ℓ (by omega)]
  ext r
  have h1 : HasDerivAt (fun s : ℝ ↦ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (1 - s) ^ (ℓ - 2))
      (-((ℓ : ℝ) * ((ℓ : ℝ) + 1) * ((ℓ - 2 : ℕ) : ℝ) * (1 - r) ^ (ℓ - 3))) r := by
    have h := (((hasDerivAt_id' r).const_sub 1).pow (ℓ - 2)).const_mul ((ℓ : ℝ) * ((ℓ : ℝ) + 1))
    convert h using 1
    simp [show ℓ - 2 - 1 = ℓ - 3 by omega]; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ (ℓ : ℝ) * s - 1) (ℓ : ℝ) r := by
    simpa using ((hasDerivAt_id' r).const_mul (ℓ : ℝ)).sub_const 1
  have hmul : deriv (fun s : ℝ ↦
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (1 - s) ^ (ℓ - 2)) * ((ℓ : ℝ) * s - 1)) r =
      (-((ℓ : ℝ) * ((ℓ : ℝ) + 1) * ((ℓ - 2 : ℕ) : ℝ) * (1 - r) ^ (ℓ - 3))) *
        ((ℓ : ℝ) * r - 1) +
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (1 - r) ^ (ℓ - 2)) * (ℓ : ℝ) := (h1.mul h2).deriv
  rw [hmul]
  have hpow : (1 - r) ^ (ℓ - 2) = (1 - r) ^ (ℓ - 3) * (1 - r) := by
    rw [← pow_succ]; congr 1; omega
  have hcast : ((ℓ - 2 : ℕ) : ℝ) = (ℓ : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_two]
  rw [hpow, hcast]; ring

private lemma deriv_three_comp_neg {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf1 : Differentiable ℝ (deriv f)) (hf2 : Differentiable ℝ (deriv (deriv f))) (r : ℝ) :
    deriv (deriv (deriv fun s : ℝ ↦ f (-s))) r = -deriv (deriv (deriv f)) (-r) := by
  have hd1 : (deriv fun s : ℝ ↦ f (-s)) = fun s ↦ -deriv f (-s) := by
    ext s; exact ((hf (-s)).hasDerivAt.comp s (hasDerivAt_neg s)).deriv.trans (by ring)
  have hd2 : (deriv (deriv fun s : ℝ ↦ f (-s))) = fun s ↦ deriv (deriv f) (-s) := by
    rw [hd1]; ext s
    exact (((hf1 (-s)).hasDerivAt.comp s (hasDerivAt_neg s)).neg).deriv.trans (by ring)
  rw [hd2]
  exact ((hf2 (-r)).hasDerivAt.comp r (hasDerivAt_neg r)).deriv.trans (by ring)

/-- **Sharpness of $C^2$ regularity for `wendlandC2Profile`**: for every $\ell \ge 3$,
`wendlandC2Profile ℓ` is not in $C^3(\mathbb{R})$ because its third derivative jumps by
$4(\ell - 1)\ell(\ell + 1) \ne 0$ across $0$. -/
theorem not_contDiff_three_wendlandC2Profile {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ¬ ContDiff ℝ 3 (wendlandC2Profile ℓ) := by
  intro hg
  have hg1 : ContDiff ℝ 2 (deriv (wendlandC2Profile ℓ)) :=
    (contDiff_succ_iff_deriv.mp (by simpa [show (3 : ℕ∞ω) = 2 + 1 from rfl] using hg)).2.2
  have hg2 : ContDiff ℝ 1 (deriv (deriv (wendlandC2Profile ℓ))) :=
    (contDiff_succ_iff_deriv.mp (by simpa [show (2 : ℕ∞ω) = 1 + 1 from rfl] using hg1)).2.2
  have hcont3 : Continuous (deriv (deriv (deriv (wendlandC2Profile ℓ)))) :=
    hg2.continuous_deriv le_rfl
  let P : ℝ → ℝ := fun r ↦ (1 - r) ^ ℓ * ((ℓ : ℝ) * r + 1)
  let P3 : ℝ → ℝ := fun r ↦ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (1 - r) ^ (ℓ - 3) *
    (((ℓ : ℝ) - 2) * (1 - (ℓ : ℝ) * r) + (ℓ : ℝ) * (1 - r))
  have hP_d3 : deriv (deriv (deriv P)) = P3 := deriv_three_wendlandC2Poly ℓ hℓ
  have heq_pos : EqOn (wendlandC2Profile ℓ) P (Set.Ioo 0 1) := fun r hr ↦ by
    rw [wendlandC2Profile_def, Wendland.wendlandTruncPow_def, abs_of_pos hr.1,
      max_eq_left (sub_nonneg.mpr hr.2.le)]
  have heq_neg : EqOn (wendlandC2Profile ℓ) (fun r ↦ P (-r)) (Set.Ioo (-1) 0) := fun r hr ↦ by
    rw [wendlandC2Profile_def, Wendland.wendlandTruncPow_def, abs_of_neg hr.2,
      max_eq_left (sub_nonneg.mpr (by linarith [hr.1]))]
  have hd3_pos := eqOn_deriv_of_isOpen isOpen_Ioo
    (eqOn_deriv_of_isOpen isOpen_Ioo (eqOn_deriv_of_isOpen isOpen_Ioo heq_pos))
  have hd3_neg := eqOn_deriv_of_isOpen isOpen_Ioo
    (eqOn_deriv_of_isOpen isOpen_Ioo (eqOn_deriv_of_isOpen isOpen_Ioo heq_neg))
  have hP_diff : Differentiable ℝ P := by dsimp [P]; fun_prop
  have hP1_diff : Differentiable ℝ (deriv P) := by
    dsimp [P]; rw [deriv_wendlandC2Poly ℓ (by omega)]; fun_prop
  have hP2_diff : Differentiable ℝ (deriv (deriv P)) := by
    dsimp [P]; rw [deriv_two_wendlandC2Poly ℓ (by omega)]; fun_prop
  let jump : ℝ := 2 * ((ℓ : ℝ) - 1) * (ℓ : ℝ) * ((ℓ : ℝ) + 1)
  have htend_R : Tendsto (deriv (deriv (deriv (wendlandC2Profile ℓ)))) (𝓝[>] 0) (𝓝 jump) := by
    have hP3_cont : Continuous P3 := by dsimp [P3]; fun_prop
    have hP3_zero : P3 0 = jump := by dsimp [P3, jump]; ring
    have hw : Tendsto P3 (𝓝[>] 0) (𝓝 jump) := by
      rw [← hP3_zero]; exact hP3_cont.continuousWithinAt
    refine hw.congr' ?_
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
      self_mem_nhdsWithin] with r hr
    exact (hP_d3 ▸ hd3_pos ⟨hr.2, hr.1⟩).symm
  have htend_L :
      Tendsto (deriv (deriv (deriv (wendlandC2Profile ℓ)))) (𝓝[<] 0) (𝓝 (-jump)) := by
    have hP3_cont : Continuous (fun r : ℝ ↦ -P3 (-r)) := by dsimp [P3]; fun_prop
    have hP3_zero : -P3 (-0) = -jump := by dsimp [P3, jump]; ring
    have hw : Tendsto (fun r : ℝ ↦ -P3 (-r)) (𝓝[<] 0) (𝓝 (-jump)) := by
      rw [← hP3_zero]; exact hP3_cont.continuousWithinAt
    refine hw.congr' ?_
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
      self_mem_nhdsWithin] with r hr
    have hneg_eq := deriv_three_comp_neg hP_diff hP1_diff hP2_diff r
    rw [hP_d3] at hneg_eq
    exact (hneg_eq ▸ hd3_neg ⟨hr.1, hr.2⟩).symm
  have h1 := tendsto_nhds_unique hcont3.continuousWithinAt htend_R
  have h2 := tendsto_nhds_unique hcont3.continuousWithinAt htend_L
  have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hjump_pos : 0 < jump :=
    mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)
  linarith

/-- Sharpness counterexample at $\ell = 3$: `wendlandC2Profile 3` is not $C^3(\mathbb{R})$
(its third derivative jumps from $-48$ on the left of $0$ to $+48$ on the right). -/
theorem not_contDiff_three_wendlandC2Profile_three :
    ¬ ContDiff ℝ 3 (wendlandC2Profile 3) :=
  not_contDiff_three_wendlandC2Profile le_rfl

/-- **Sharpness of $C^2$ regularity for `wendlandC2Kernel d`**: on any nontrivial real
inner-product space $V$, `(x, y) ↦ wendlandC2Kernel d x y` does not belong to $C^3(V \times V)$. -/
theorem not_contDiff_three_wendlandC2Kernel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Nontrivial V] (d : ℕ) :
    ¬ ContDiff ℝ 3 (Function.uncurry (wendlandC2Kernel d (E := V))) := by
  intro hc3
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let e : V := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let γ : ℝ → V × V := fun t ↦ (t • e, 0)
  have hγ : ContDiff ℝ 3 γ := (contDiff_id.smul contDiff_const).prodMk contDiff_const
  have hcomp : ContDiff ℝ 3 (Function.uncurry (wendlandC2Kernel d (E := V)) ∘ γ) := hc3.comp hγ
  have heq : Function.uncurry (wendlandC2Kernel d (E := V)) ∘ γ =
      wendlandC2Profile (d / 2 + 3) := by
    ext t
    simp [γ, wendlandC2Kernel_def, wendlandC2Profile_def, norm_smul, he, abs_abs]
  rw [heq] at hcomp
  exact not_contDiff_three_wendlandC2Profile (by omega) hcomp

end BaseAndSharpness

/-! ### 4. Wendland's strict positive definiteness theorem and collocation corollaries -/

section WendlandSpd

universe u

private lemma exists_isometricEmbedding_fin_le {k D : ℕ} (hk : k ≤ D)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hfin : Module.finrank ℝ E = k) :
    ∃ f : E → EuclideanSpace ℝ (Fin D),
      Function.Injective f ∧ ∀ x y : E, ‖f x - f y‖ = ‖x - y‖ := by
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hfin)
  let pad : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin D) :=
    fun v ↦ WithLp.toLp 2 fun i : Fin D ↦ if h : i.val < k then v ⟨i.val, h⟩ else 0
  have hpad_sub : ∀ u v : EuclideanSpace ℝ (Fin k), pad (u - v) = pad u - pad v := by
    intro u v
    ext i
    by_cases h : i.val < k <;> simp [pad, h]
  have hpad_norm : ∀ v : EuclideanSpace ℝ (Fin k), ‖pad v‖ = ‖v‖ := by
    intro v
    have hsq : ‖pad v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [pad, Real.norm_eq_abs, sq_abs]
      let e : Fin k → Fin D := Fin.castLE hk
      have he_inj : Function.Injective e := Fin.castLE_injective hk
      have he_zero : ∀ i ∈ Finset.univ, i ∉ Set.range e →
          (if h : i.val < k then v ⟨i.val, h⟩ else 0) ^ 2 = 0 := by
        intro i _ hi
        have hnot : ¬ i.val < k := by
          intro hlt
          exact hi ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩
        simp [hnot]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))
        (fun i hi hni ↦ he_zero i hi (by simpa [Finset.mem_image] using hni)),
        Finset.sum_image (fun a _ b _ hab ↦ he_inj hab)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [e]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let f : E → EuclideanSpace ℝ (Fin D) := fun x ↦ pad (b.repr x)
  have hf_norm : ∀ x y : E, ‖f x - f y‖ = ‖x - y‖ := by
    intro x y
    calc ‖pad (b.repr x) - pad (b.repr y)‖
        = ‖pad (b.repr x - b.repr y)‖ := by rw [hpad_sub]
      _ = ‖b.repr x - b.repr y‖ := hpad_norm _
      _ = ‖b.repr (x - y)‖ := by rw [map_sub]
      _ = ‖x - y‖ := b.repr.norm_map (x - y)
  refine ⟨f, fun x y hxy ↦ ?_, hf_norm⟩
  have h0 : ‖x - y‖ = 0 := by
    rw [← hf_norm x y, hxy, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- **Wendland's strict positive definiteness theorem for $\phi_{d, 1}$**: for every integer
$d \in \mathbb{N}$ and every finite-dimensional real inner-product space $E$ with
$\dim_{\mathbb{R}} E \le d$, the compactly supported $C^2$ Wendland kernel `wendlandC2Kernel d`
is strictly positive definite on $E$.

Published source: H. Wendland, *Scattered Data Approximation*, Cambridge Monographs on Applied
and Computational Mathematics, Vol. 17, Cambridge University Press, 2004, Theorem 9.13 &
Corollary 9.14. -/
theorem isStrictlyPosDefKernel_wendlandC2Kernel (d : ℕ)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ d) :
    Matrix.IsStrictlyPosDefKernel (wendlandC2Kernel d (E := E)) := by
  let m : ℕ := d / 2
  have hk_le : Module.finrank ℝ E ≤ 2 * m + 1 := by
    dsimp [m]
    omega
  obtain ⟨f, hf_inj, hf_norm⟩ := exists_isometricEmbedding_fin_le hk_le rfl
  have hodd := PaperLib.RadialBasis.isStrictlyPosDefKernel_wendlandC2_odd m
  have hcomp := hodd.comp_injective hf_inj
  have heq : (fun a b : E ↦
      Wendland.wendlandTruncPow (m + 3) ‖f a - f b‖ *
        (((m + 3 : ℕ) : ℝ) * ‖f a - f b‖ + 1)) =
      wendlandC2Kernel d (E := E) := by
    ext x y
    rw [hf_norm x y, wendlandC2Kernel_def, wendlandC2Profile_def,
      abs_of_nonneg (norm_nonneg _)]
  rwa [heq] at hcomp

/-- Positive semidefiniteness of `wendlandC2Kernel d` when $\dim_{\mathbb{R}} E \le d$. -/
theorem posSemidef_wendlandC2Kernel (d : ℕ)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ d) :
    Matrix.PosSemidef (wendlandC2Kernel d (E := E)) :=
  (isStrictlyPosDefKernel_wendlandC2Kernel d hdim).posSemidef

/-- Strict positive definiteness of every finite collocation Gram matrix of `wendlandC2Kernel d`
at pairwise distinct nodes in a real inner-product space of dimension $\le d$. -/
theorem posDef_kernelMatrix_wendlandC2Kernel (d : ℕ)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ d)
    {J : Type*} {x : J → E} (hx : Function.Injective x) :
    Matrix.PosDef (fun j k : J ↦ wendlandC2Kernel d (x j) (x k)) :=
  (isStrictlyPosDefKernel_wendlandC2Kernel d hdim).posDef_of_injective hx

/-- Invertibility of every finite collocation Gram matrix of `wendlandC2Kernel d` at pairwise
distinct nodes in a real inner-product space of dimension $\le d$. -/
theorem isUnit_kernelMatrix_wendlandC2Kernel (d : ℕ)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ d)
    {J : Type*} [Fintype J] [DecidableEq J] {x : J → E} (hx : Function.Injective x) :
    IsUnit (Matrix.of fun j k : J ↦ wendlandC2Kernel d (x j) (x k)) :=
  (posDef_kernelMatrix_wendlandC2Kernel d hdim hx).isUnit

end WendlandSpd

end PaperLib.RadialBasis
