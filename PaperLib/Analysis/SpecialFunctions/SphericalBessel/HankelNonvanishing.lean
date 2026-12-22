module

public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Zeros

/-!
# Real-Axis Nonvanishing and Radial Derivative Identities for Spherical Hankel Functions

Proves exact squared-modulus decompositions and unconditional nonvanishing on $\mathbb{R} \setminus
\{0\}$ for the spherical Hankel functions `Complex.sphericalHankel1` and `Complex.sphericalHankel2`
and the Riccati--Hankel function `Complex.riccatiHankel1`, together with scaled radial derivative
identities relating $\frac{\mathrm{d}}{\mathrm{d}r}[r\, h_n^{(1)}(\zeta r)]$ and
$\frac{\mathrm{d}}{\mathrm{d}r}[r\, j_n(\zeta r)]$ to `Complex.riccatiHankel1` and
`Complex.riccatiBesselJ`, and sharpness witnesses showing that `Complex.sphericalBesselJ` vanishes
at positive zeros while `Complex.sphericalHankel1` never vanishes on $\mathbb{R} \setminus \{0\}$.

## Main declarations

* `Complex.norm_sphericalHankel1_ofReal_sq`, `Complex.norm_sphericalHankel2_ofReal_sq`,
  `Complex.norm_riccatiHankel1_ofReal_sq`: exact Euclidean modulus decompositions on $\mathbb{R}$.
* `Complex.sphericalHankel1_ofReal_ne_zero`, `Complex.sphericalHankel2_ofReal_ne_zero`,
  `Complex.riccatiHankel1_ofReal_ne_zero`: unconditional nonvanishing on $\mathbb{R} \setminus
  \{0\}$ proved via Wronskian nondegeneracy.
* `Complex.hasDerivAt_mul_sphericalHankel1_scale`, `Complex.deriv_mul_sphericalHankel1_scale`,
  `Complex.hasDerivAt_mul_sphericalBesselJ_scale`, `Complex.deriv_mul_sphericalBesselJ_scale`:
  scaled real-radial derivative identities recovering Riccati--Hankel and Riccati--Bessel functions.
* `Complex.sphericalBesselJ_sphericalBesselJZero_eq_zero`,
  `Complex.sphericalHankel1_sphericalBesselJZero_ne_zero`: sharpness witnesses contrasting real
  interior standing-wave zeros with outgoing spherical Hankel nonvanishing.

## References

* Rajavardhan Talashila, *Uniqueness Theorem: With Normal Components Specified on External
  Spherical Surface*, arXiv:2512.18486 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Complex

private lemma norm_sq_add_I_mul_of_im_zero {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) :
    ‖a + I * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have ha_eq : a = (a.re : ℂ) := ext rfl (by simpa using ha)
  have hb_eq : b = (b.re : ℂ) := ext rfl (by simpa using hb)
  have hsq : ‖a + I * b‖ ^ 2 = a.re ^ 2 + b.re ^ 2 := by
    conv_lhs => rw [ha_eq, hb_eq, mul_comm I, norm_add_mul_I]
    exact Real.sq_sqrt (by positivity)
  have ha_sq : ‖a‖ ^ 2 = a.re ^ 2 := by
    conv_lhs => rw [ha_eq, norm_real, Real.norm_eq_abs]
    exact sq_abs a.re
  have hb_sq : ‖b‖ ^ 2 = b.re ^ 2 := by
    conv_lhs => rw [hb_eq, norm_real, Real.norm_eq_abs]
    exact sq_abs b.re
  linarith

private lemma norm_sq_sub_I_mul_of_im_zero {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) :
    ‖a - I * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hsub : a - I * b = a + I * (-b) := by ring
  rw [hsub, norm_sq_add_I_mul_of_im_zero ha (by simp [hb]), norm_neg]

/-- Exact squared-modulus identity $|h_n^{(1)}(t)|^2 = |j_n(t)|^2 + |y_n(t)|^2$ for real $t$. -/
theorem norm_sphericalHankel1_ofReal_sq (n : ℕ) (t : ℝ) :
    ‖sphericalHankel1 n (t : ℂ)‖ ^ 2 =
      ‖sphericalBesselJ n (t : ℂ)‖ ^ 2 + ‖sphericalBesselY n (t : ℂ)‖ ^ 2 := by
  rw [sphericalHankel1_def]
  exact norm_sq_add_I_mul_of_im_zero (sphericalBesselJ_ofReal_im_eq_zero n t)
    (sphericalBesselY_ofReal_im_eq_zero n t)

/-- Exact squared-modulus identity $|h_n^{(2)}(t)|^2 = |j_n(t)|^2 + |y_n(t)|^2$ for real $t$. -/
theorem norm_sphericalHankel2_ofReal_sq (n : ℕ) (t : ℝ) :
    ‖sphericalHankel2 n (t : ℂ)‖ ^ 2 =
      ‖sphericalBesselJ n (t : ℂ)‖ ^ 2 + ‖sphericalBesselY n (t : ℂ)‖ ^ 2 := by
  rw [sphericalHankel2_def]
  exact norm_sq_sub_I_mul_of_im_zero (sphericalBesselJ_ofReal_im_eq_zero n t)
    (sphericalBesselY_ofReal_im_eq_zero n t)

/-- Exact squared-modulus identity $|\mathcal{H}_n(t)|^2 = |\mathcal{J}_n(t)|^2 +
|\mathcal{Y}_n(t)|^2$ for nonzero real $t$. -/
theorem norm_riccatiHankel1_ofReal_sq (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    ‖riccatiHankel1 n (t : ℂ)‖ ^ 2 =
      ‖riccatiBesselJ n (t : ℂ)‖ ^ 2 + ‖riccatiBesselY n (t : ℂ)‖ ^ 2 := by
  rw [riccatiHankel1_eq_add_mul_I n (ofReal_ne_zero.mpr ht)]
  exact norm_sq_add_I_mul_of_im_zero (riccatiBesselJ_ofReal_im_eq_zero n t)
    (riccatiBesselY_ofReal_im_eq_zero n t)

/-- Unconditional nonvanishing of the first spherical Hankel function $h_n^{(1)}(t)$ at every
nonzero real argument $t \neq 0$. -/
theorem sphericalHankel1_ofReal_ne_zero (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    sphericalHankel1 n (t : ℂ) ≠ 0 := by
  intro hzero
  have hJ_le := norm_sphericalBesselJ_ofReal_le_norm_sphericalHankel1 n t
  rw [hzero, norm_zero] at hJ_le
  have hJ : sphericalBesselJ n (t : ℂ) = 0 :=
    norm_eq_zero.mp (le_antisymm hJ_le (norm_nonneg _))
  have hw := riccatiWronskian_ne_zero n (ofReal_ne_zero.mpr ht)
  apply hw
  rw [riccatiWronskian_def, hJ, hzero, zero_mul, zero_mul, sub_self]

/-- Unconditional nonvanishing of the second spherical Hankel function $h_n^{(2)}(t)$ at every
nonzero real argument $t \neq 0$. -/
theorem sphericalHankel2_ofReal_ne_zero (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    sphericalHankel2 n (t : ℂ) ≠ 0 := by
  intro hzero
  have hnorm : ‖sphericalHankel1 n (t : ℂ)‖ ^ 2 = 0 := by
    rw [norm_sphericalHankel1_ofReal_sq, ← norm_sphericalHankel2_ofReal_sq, hzero, norm_zero,
      zero_pow two_ne_zero]
  exact sphericalHankel1_ofReal_ne_zero n ht (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Unconditional nonvanishing of the Riccati--Hankel function $\mathcal{H}_n(t) =
\frac{\mathrm{d}}{\mathrm{d}t}[t\, h_n^{(1)}(t)]$ at every nonzero real argument $t \neq 0$. -/
theorem riccatiHankel1_ofReal_ne_zero (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    riccatiHankel1 n (t : ℂ) ≠ 0 := by
  intro hzero
  have hRJ_le := norm_riccatiBesselJ_ofReal_le_norm_riccatiHankel1 n ht
  rw [hzero, norm_zero] at hRJ_le
  have hRJ : riccatiBesselJ n (t : ℂ) = 0 :=
    norm_eq_zero.mp (le_antisymm hRJ_le (norm_nonneg _))
  have hw := riccatiWronskian_ne_zero n (ofReal_ne_zero.mpr ht)
  apply hw
  rw [riccatiWronskian_def, hzero, hRJ, mul_zero, mul_zero, sub_self]

/-- Strictly positive norm of `sphericalHankel1 n (t : ℂ)` for $t \neq 0$. -/
theorem norm_sphericalHankel1_ofReal_pos (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    0 < ‖sphericalHankel1 n (t : ℂ)‖ :=
  norm_pos_iff.mpr (sphericalHankel1_ofReal_ne_zero n ht)

/-- Strictly positive norm of `riccatiHankel1 n (t : ℂ)` for $t \neq 0$. -/
theorem norm_riccatiHankel1_ofReal_pos (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    0 < ‖riccatiHankel1 n (t : ℂ)‖ :=
  norm_pos_iff.mpr (riccatiHankel1_ofReal_ne_zero n ht)

private lemma hasDerivAt_comp_scale_ofReal {f : ℂ → ℂ} {f' ζ : ℂ} {r : ℝ}
    (hf : HasDerivAt f f' (ζ * (r : ℂ))) :
    HasDerivAt (fun s : ℝ ↦ f (ζ * (s : ℂ))) (ζ * f') r := by
  have hscale : HasDerivAt (fun s : ℝ ↦ ζ * (s : ℂ)) ζ r := by
    simpa only [ofReal_one, mul_one] using ((hasDerivAt_id' r).ofReal_comp).const_mul ζ
  have hcomp : HasDerivAt (f ∘ fun s : ℝ ↦ ζ * (s : ℂ)) (ζ * f') r :=
    ((hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r hscale).congr_deriv (by
      simp [mul_comm])
  exact hcomp

/-- Scaled real-radial derivative of $r \mapsto r\, h_n^{(1)}(\zeta r)$: for $\zeta \neq 0$ and
$r \neq 0$, its real derivative at $r$ equals $\mathcal{H}_n(\zeta r)$. -/
theorem hasDerivAt_mul_sphericalHankel1_scale (n : ℕ) {ζ : ℂ} {r : ℝ} (hζ : ζ ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) * sphericalHankel1 n (ζ * (s : ℂ)))
      (riccatiHankel1 n (ζ * (r : ℂ))) r := by
  have hz : ζ * (r : ℂ) ≠ 0 := mul_ne_zero hζ (ofReal_ne_zero.mpr hr)
  have hh_at : HasDerivAt (sphericalHankel1 n) (deriv (sphericalHankel1 n) (ζ * (r : ℂ)))
      (ζ * (r : ℂ)) :=
    (hasDerivAt_sphericalHankel1 n hz).deriv ▸ hasDerivAt_sphericalHankel1 n hz
  refine (((hasDerivAt_id' r).ofReal_comp).mul (hasDerivAt_comp_scale_ofReal hh_at)).congr_deriv ?_
  rw [riccatiHankel1_def]
  simp only [ofReal_one]
  ring

/-- `deriv` form of the scaled real-radial derivative
$\frac{\mathrm{d}}{\mathrm{d}r}[r\, h_n^{(1)}(\zeta r)] = \mathcal{H}_n(\zeta r)$. -/
theorem deriv_mul_sphericalHankel1_scale (n : ℕ) {ζ : ℂ} {r : ℝ} (hζ : ζ ≠ 0) (hr : r ≠ 0) :
    deriv (fun s : ℝ ↦ (s : ℂ) * sphericalHankel1 n (ζ * (s : ℂ))) r =
      riccatiHankel1 n (ζ * (r : ℂ)) :=
  (hasDerivAt_mul_sphericalHankel1_scale n hζ hr).deriv

/-- Scaled real-radial derivative of $r \mapsto r\, j_n(\zeta r)$: its real derivative at any $r$
equals $\mathcal{J}_n(\zeta r)$. -/
theorem hasDerivAt_mul_sphericalBesselJ_scale (n : ℕ) (ζ : ℂ) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) * sphericalBesselJ n (ζ * (s : ℂ)))
      (riccatiBesselJ n (ζ * (r : ℂ))) r := by
  have hj_at : HasDerivAt (sphericalBesselJ n) (deriv (sphericalBesselJ n) (ζ * (r : ℂ)))
      (ζ * (r : ℂ)) :=
    (differentiable_sphericalBesselJ n (ζ * (r : ℂ))).hasDerivAt
  refine (((hasDerivAt_id' r).ofReal_comp).mul (hasDerivAt_comp_scale_ofReal hj_at)).congr_deriv ?_
  rw [riccatiBesselJ_def]
  simp only [ofReal_one]
  ring

/-- `deriv` form of the scaled real-radial derivative
$\frac{\mathrm{d}}{\mathrm{d}r}[r\, j_n(\zeta r)] = \mathcal{J}_n(\zeta r)$. -/
theorem deriv_mul_sphericalBesselJ_scale (n : ℕ) (ζ : ℂ) (r : ℝ) :
    deriv (fun s : ℝ ↦ (s : ℂ) * sphericalBesselJ n (ζ * (s : ℂ))) r =
      riccatiBesselJ n (ζ * (r : ℂ)) :=
  (hasDerivAt_mul_sphericalBesselJ_scale n ζ r).deriv

/-- Complex spherical Bessel vanishing at positive zeros $\xi_{n,m} > 0$ ($m \ge 1$):
`sphericalBesselJ n (Real.sphericalBesselJZero n m : ℂ) = 0`. -/
theorem sphericalBesselJ_sphericalBesselJZero_eq_zero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sphericalBesselJ n (Real.sphericalBesselJZero n m : ℂ) = 0 := by
  apply ext
  · simpa [Real.sphericalBesselJ_def] using Real.sphericalBesselJ_sphericalBesselJZero n hm
  · simp

/-- Contrast with interior Bessel zeros: at every positive zero $\xi_{n,m} > 0$ ($m \ge 1$) where
$j_n(\xi_{n,m}) = 0$, the outgoing Hankel function $h_n^{(1)}(\xi_{n,m})$ remains nonzero. -/
theorem sphericalHankel1_sphericalBesselJZero_ne_zero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sphericalHankel1 n (Real.sphericalBesselJZero n m : ℂ) ≠ 0 :=
  sphericalHankel1_ofReal_ne_zero n (Real.sphericalBesselJZero_pos n hm).ne'

end Complex

end
