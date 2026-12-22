module

public import PaperLib.Analysis.ODE.PainleveI.DispersionRelation
public import PaperLib.Analysis.ODE.PainleveI.Isomonodromy
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Positive-Ray Stokes Multipliers and Wronskian Jump for the Tritronquée Solution

This module determines the exact Stokes multipliers of the tritronquée solution $y_0$ of
Painlevé I on its large-radius sector `tritronqueeSector R₀`, and deduces the exact Wronskian
jump between the two rotated solutions $y_1$ and $y_{-1}$ along the positive real axis:
$$\det(\psi_0[y_1](\lambda), \psi_2[y_1](\lambda))
  - \det(\psi_0[y_{-1}](\lambda), \psi_2[y_{-1}](\lambda)) = -i.$$

## Mathematical overview

1. **Connected polar subsector**:
   `polarSubsector r₀ θ₀ δ := {z : ℂ | r₀ < ‖z‖ ∧ |(z * e^{-iθ₀}).arg| < δ}`
   is open and preconnected for any $r_0 \ge 0$ and $\theta_0, \delta \in \mathbb{R}$. For
   $\theta_0 = 0$ and $\delta = 7\pi/15$, it is contained in `tritronqueeSector R₀` for $r_0$ large
   and contains both $\omega x$ and $\bar{\omega} x$ for real $x > r_0$.
2. **Positive-ray Volterra bound ($k = \pm 1$)**: when $y \approx s = \sqrt{x/6} \ge 40^4$,
   $\|y'\| \le 1$, $\|6 y^2 - x\| \le 1$, the ray $\gamma(r) = r e_k$ ($r \ge 0$) stays in the
   right half-plane after rotating by $e_k^{-1}$, satisfies
   $\mathrm{Re}(e_k \Phi_k'(r e_k)) \ge \frac{1}{4}(s + r)^{3/2}$ for all $r \ge 0$, and
   satisfies $\mathrm{Re}(\Phi_k(0)) \ge s^{5/2}$. A weighted Volterra contraction on
   $[0, \infty)$ identifies $\psi_k$ from $r = 0$ and yields
   $\|\psi_k(0)\| \le 8 (3s)^{1/4} e^{-s^{5/2}} \to 0$.
3. **Exact tritronquée Stokes data**: combining the decay of $\psi_{\pm 1}(0)$ with the
   rotation covariance `stokesMult_rot`, isomonodromic constancy on `polarSubsector r₀ 0 (7π/15)`,
   and the cyclic Plücker relations `stokesMult_plucker` gives $S_2 = S_3 = 0$ and
   $S_0 = S_1 = S_4 = -1$, hence $s_1(y_1) = -1$ and $s_1(y_{-1}) = 0$.

## References

- A. A. Kapaev, *Quasi-linear Stokes phenomenon for the Painlevé first equation*,
  J. Phys. A: Math. Gen. **37** (2004), no. 46, 11149–11167,
  doi:10.1088/0305-4470/37/46/005.
- A. S. Fokas, A. R. Its, A. A. Kapaev, and V. Yu. Novokshenov,
  *Painlevé Transcendents: The Riemann–Hilbert Approach*,
  Mathematical Surveys and Monographs **128**, AMS, Providence, RI, 2006, Chapter 5,
  ISBN 978-0-8218-3651-4.
-/

open Complex Filter MeasureTheory Set Topology PaperLib.Analysis.ODE.PainleveI
namespace PaperLib.Analysis.PainleveI
public section
/-! ### 1. Elementary Trigonometry and Connected Polar Subsector -/
section PolarSubsector

private lemma cos_two_pi_div_five_eq :
    Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h1 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h1, Real.cos_two_mul, Real.cos_pi_div_five]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma cos_two_pi_div_five_bounds :
    1 / 4 < Real.cos (2 * Real.pi / 5) ∧ Real.cos (2 * Real.pi / 5) < 1 / 3 := by
  rw [cos_two_pi_div_five_eq]
  have hlo : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 5 < 7 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- Open polar subsector
$\{z \in \mathbb{C} : r_0 < \|z\|,\; |\arg(z e^{-i\theta_0})| < \delta\}$. -/
def polarSubsector (r₀ θ₀ δ : ℝ) : Set ℂ :=
  {z : ℂ | r₀ < ‖z‖ ∧ |(z * Complex.exp (-(θ₀ : ℂ) * Complex.I)).arg| < δ}

/-- Unfolding characterization of membership in `polarSubsector`. -/
lemma mem_polarSubsector_iff {r₀ θ₀ δ : ℝ} {z : ℂ} :
    z ∈ polarSubsector r₀ θ₀ δ ↔
      r₀ < ‖z‖ ∧ |(z * Complex.exp (-(θ₀ : ℂ) * Complex.I)).arg| < δ :=
  Iff.rfl

private lemma mem_slitPlane_of_abs_arg_lt_pi {z : ℂ} (hne : z ≠ 0) (harg : |z.arg| < Real.pi) :
    z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff_not_le_zero.mpr fun h ↦ by
    rcases eq_or_lt_of_le h.1 with hre | hre
    · exact hne (Complex.ext hre h.2)
    · have hpi := Complex.arg_eq_pi_iff.mpr ⟨hre, h.2⟩
      rw [hpi, abs_of_pos Real.pi_pos] at harg
      exact lt_irrefl _ harg

/-- Every polar subsector with nonnegative inner radius `r₀ ≥ 0` is open in `ℂ`. -/
lemma isOpen_polarSubsector {r₀ θ₀ δ : ℝ} (hr₀ : 0 ≤ r₀) : IsOpen (polarSubsector r₀ θ₀ δ) := by
  by_cases hδ : δ ≤ Real.pi
  · rw [isOpen_iff_mem_nhds]
    intro z hz
    have hne : z ≠ 0 := fun h0 ↦ by simp [h0, polarSubsector] at hz; linarith
    have hsp : z * Complex.exp (-(θ₀ : ℂ) * Complex.I) ∈ Complex.slitPlane :=
      mem_slitPlane_of_abs_arg_lt_pi (mul_ne_zero hne (Complex.exp_ne_zero _))
        (lt_of_lt_of_le hz.2 hδ)
    have h1 : IsOpen {w : ℂ | r₀ < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have h2 : ContinuousAt (fun w : ℂ ↦ |(w * Complex.exp (-(θ₀ : ℂ) * Complex.I)).arg|) z :=
      continuous_abs.continuousAt.comp
        ((Complex.continuousAt_arg hsp).comp
          (f := fun w : ℂ ↦ w * Complex.exp (-(θ₀ : ℂ) * Complex.I))
          (continuousAt_id.mul continuousAt_const))
    filter_upwards [h1.mem_nhds hz.1, h2.preimage_mem_nhds (Iio_mem_nhds hz.2)] with w hw1 hw2
    exact ⟨hw1, hw2⟩
  · have heq : polarSubsector r₀ θ₀ δ = {z : ℂ | r₀ < ‖z‖} := by
      ext z
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_le_of_lt (Complex.abs_arg_le_pi _) (lt_of_not_ge hδ)⟩⟩
    rw [heq]; exact isOpen_lt continuous_const continuous_norm

/-- Every polar subsector with nonnegative inner radius `r₀ ≥ 0` is preconnected in `ℂ`. -/
lemma isPreconnected_polarSubsector {r₀ θ₀ δ : ℝ} (hr₀ : 0 ≤ r₀) :
    IsPreconnected (polarSubsector r₀ θ₀ δ) := by
  let f : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp (((p.2 + θ₀ : ℝ) : ℂ) * Complex.I)
  have hf_cont : Continuous f :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_snd.add continuous_const)).mul
          continuous_const))
  let J : Set ℝ := if δ ≤ Real.pi then Ioo (-δ) δ else univ
  have hJ : IsPreconnected J := by
    dsimp [J]; split_ifs
    · exact isPreconnected_Ioo
    · exact isPreconnected_univ
  have himg : f '' (Ioi r₀ ×ˢ J) = polarSubsector r₀ θ₀ δ := by
    ext z; constructor
    · rintro ⟨⟨r, φ⟩, ⟨hr, hφ⟩, rfl⟩
      have hr_pos : 0 < r := lt_of_le_of_lt hr₀ hr
      have hnorm : ‖f (r, φ)‖ = r := by
        dsimp [f]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨by rw [hnorm]; exact hr, ?_⟩
      dsimp [J] at hφ; split_ifs at hφ with hδ
      · have hrot : f (r, φ) * Complex.exp (-(θ₀ : ℂ) * Complex.I) =
            (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
          dsimp [f]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [hrot, Complex.arg_ofReal_mul hr_pos, Complex.arg_exp_mul_I,
          (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩]
        exact abs_lt.mpr hφ
      · exact lt_of_le_of_lt (Complex.abs_arg_le_pi _) (lt_of_not_ge hδ)
    · intro hz
      set w : ℂ := z * Complex.exp (-(θ₀ : ℂ) * Complex.I)
      have hw_norm : ‖w‖ = ‖z‖ := by
        rw [norm_mul, show -(θ₀ : ℂ) * Complex.I = ((-θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hw_mem : w.arg ∈ J := by
        dsimp [J]; split_ifs
        · exact abs_lt.mp hz.2
        · trivial
      refine ⟨(‖w‖, w.arg), ⟨by simpa [hw_norm] using hz.1, hw_mem⟩, ?_⟩
      dsimp [f]; push_cast
      rw [add_mul, Complex.exp_add, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I]
      dsimp [w]
      rw [mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [← himg]; exact (isPreconnected_Ioi.prod hJ).image f hf_cont.continuousOn

lemma polarSubsector_subset_tritronqueeSector {R δ : ℝ} (hR : 0 < R) (hδ : δ ≤ 7 * Real.pi / 15) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ polarSubsector r₀ 0 δ ⊆ tritronqueeSector R := by
  obtain ⟨r₀, hr₀, hsec⟩ := mem_tritronqueeSector_of_abs_arg_le hR
  refine ⟨r₀, hr₀, fun z hz ↦ hsec z hz.1.le ?_⟩
  have harg : |z.arg| < δ := by simpa [polarSubsector] using hz.2
  linarith

lemma rotOmega_mul_mem_polarSubsector {r₀ δ x : ℝ} (hr₀ : 0 ≤ r₀) (hδ : 2 * Real.pi / 5 < δ)
    (hx : r₀ < x) :
    rotOmega * (x : ℂ) ∈ polarSubsector r₀ 0 δ ∧
      starRingEnd ℂ rotOmega * (x : ℂ) ∈ polarSubsector r₀ 0 δ := by
  have hx_pos : 0 < x := lt_of_le_of_lt hr₀ hx
  have hmem : ∀ {ζ : ℂ} {θ : ℝ}, ‖ζ‖ = 1 → ζ = Complex.exp ((θ : ℂ) * Complex.I) →
      |θ| = 2 * Real.pi / 5 → ζ * (x : ℂ) ∈ polarSubsector r₀ 0 δ := by
    intro ζ θ hζn hζe hθ
    have hnorm : ‖ζ * (x : ℂ)‖ = x := by
      rw [norm_mul, hζn, one_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    have harg : (ζ * (x : ℂ)).arg = θ := by
      rw [mul_comm, Complex.arg_ofReal_mul hx_pos, hζe, Complex.arg_exp_mul_I]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr
        ⟨by linarith [(abs_le.mp hθ.le).1, Real.pi_pos],
          by linarith [(abs_le.mp hθ.le).2, Real.pi_pos]⟩
    refine ⟨by rwa [hnorm], ?_⟩
    simpa [polarSubsector, harg, hθ] using hδ
  exact ⟨hmem norm_rotOmega rotOmega_def (abs_of_pos (by positivity)),
    hmem norm_conj_rotOmega conj_rotOmega (by rw [abs_neg, abs_of_pos (by positivity)])⟩

end PolarSubsector

/-! ### 2. Positive-Ray Phase Lower Bounds and Volterra Decay for $k = \pm 1$ -/

section PosRayBounds

private lemma stokesDir_inv_re_pm_one {k : ℤ} (hk : k = 1 ∨ k = -1) :
    ((stokesDir k)⁻¹).re = Real.cos (2 * Real.pi / 5) := by
  have hinv : (stokesDir k)⁻¹ = Complex.exp (((-stokesAngle k : ℝ) : ℂ) * Complex.I) := by
    rw [stokesDir_def, ← Complex.exp_neg]; push_cast; congr 1; ring
  rw [hinv, Complex.exp_ofReal_mul_I_re, Real.cos_neg, stokesAngle_def]
  rcases hk with rfl | rfl
  · simp
  · push_cast; rw [show 2 * Real.pi * (-1) / 5 = -(2 * Real.pi / 5) by ring, Real.cos_neg]

private lemma stokesDir_mul_uPref_sq (k : ℤ) :
    stokesDir k * (stokesUPref k) ^ 2 = (stokesDir k)⁻¹ := by
  have h := stokesUPref_sq_mul_stokesDir_sq k
  have hne := stokesDir_ne_zero k
  calc stokesDir k * (stokesUPref k) ^ 2
    _ = ((stokesUPref k) ^ 2 * (stokesDir k) ^ 2) * (stokesDir k)⁻¹ := by field_simp
    _ = (stokesDir k)⁻¹ := by rw [h, one_mul]

private lemma cpow_half_sq {w : ℂ} (hw : w ≠ 0) :
    (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [sq, ← Complex.cpow_add _ _ hw]; norm_num

private lemma cpow_quarter_sq {w : ℂ} (hw : w ≠ 0) :
    (w ^ (1 / 4 : ℂ)) ^ 2 = w ^ (1 / 2 : ℂ) := by
  rw [sq, ← Complex.cpow_add _ _ hw]; congr 1; norm_num

private lemma cpow_half_re_pos {w : ℂ} (hre : 0 < w.re) :
    0 < (w ^ (1 / 2 : ℂ)).re := by
  have hw : w ≠ 0 := fun h ↦ by simp [h] at hre
  have harg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  rw [Complex.cpow_def_of_ne_zero hw]
  have hexp : Complex.log w * (1 / 2 : ℂ) =
      ((Real.log ‖w‖ / 2 : ℝ) : ℂ) + ((w.arg / 2 : ℝ) : ℂ) * Complex.I := by
    rw [Complex.log]; push_cast; ring
  rw [hexp, Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  have hcos : 0 < Real.cos (w.arg / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp harg).1, Real.pi_pos],
      by linarith [(abs_lt.mp harg).2, Real.pi_pos]⟩
  exact mul_pos (Real.exp_pos _) hcos

private lemma posRay_w_bounds {k : ℤ} (hk : k = 1 ∨ k = -1) {s : ℝ} (hs : 100 ≤ s)
    {y : ℂ} (hy : ‖y - (s : ℂ)‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    let e : ℂ := stokesDir k
    let w : ℂ := e⁻¹ * ((r : ℂ) * e + 2 * y)
    (1 / 3) * (s + r) ≤ w.re ∧
      2 * (s - 1) ≤ ‖w‖ ∧
      (y * e⁻¹).re ≤ s / 3 + 1 ∧
      w ∈ Complex.slitPlane := by
  intro e w
  have he_ne : e ≠ 0 := stokesDir_ne_zero k
  have he_norm : ‖e⁻¹‖ = 1 := by rw [norm_inv, norm_stokesDir, inv_one]
  have hw_eq : w = (r : ℂ) + 2 * (y * e⁻¹) := by
    dsimp [w]; rw [mul_add]; congr 1
    · rw [mul_comm (r : ℂ) e, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]
    · ring
  have hcos := cos_two_pi_div_five_bounds
  have hre_einv : (e⁻¹).re = Real.cos (2 * Real.pi / 5) := stokesDir_inv_re_pm_one hk
  have hre_err : |((y - (s : ℂ)) * e⁻¹).re| ≤ 1 := by
    calc |((y - (s : ℂ)) * e⁻¹).re|
      _ ≤ ‖(y - (s : ℂ)) * e⁻¹‖ := Complex.abs_re_le_norm _
      _ = ‖y - (s : ℂ)‖ * ‖e⁻¹‖ := norm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hy he_norm.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hu0_re : (y * e⁻¹).re = s * Real.cos (2 * Real.pi / 5) + ((y - (s : ℂ)) * e⁻¹).re := by
    rw [show y * e⁻¹ = (s : ℂ) * e⁻¹ + (y - (s : ℂ)) * e⁻¹ by ring, Complex.add_re,
      Complex.re_ofReal_mul, hre_einv]
  have hu0_lo : s / 4 - 1 ≤ (y * e⁻¹).re := by nlinarith [(abs_le.mp hre_err).1, hcos.1]
  have hu0_hi : (y * e⁻¹).re ≤ s / 3 + 1 := by nlinarith [(abs_le.mp hre_err).2, hcos.2]
  have hw_re : w.re = r + 2 * (y * e⁻¹).re := by
    rw [hw_eq]; simp [Complex.add_re, Complex.mul_re]
  have hw_re_lo : (1 / 3) * (s + r) ≤ w.re := by linarith
  have hw_slit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have hy_norm : s - 1 ≤ ‖y‖ := by
    have h1 := norm_sub_norm_le (s : ℂ) y
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1; linarith
  have hw_norm : 2 * (s - 1) ≤ ‖w‖ := by
    have hsq : (2 * (s - 1)) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hw_re]
      have him : w.im = 2 * (y * e⁻¹).im := by rw [hw_eq]; simp [Complex.add_im, Complex.mul_im]
      rw [him]
      have hy_sq : (y * e⁻¹).re * (y * e⁻¹).re + (y * e⁻¹).im * (y * e⁻¹).im = ‖y‖ ^ 2 := by
        rw [← Complex.normSq_apply, ← Complex.sq_norm, norm_mul, he_norm, mul_one]
      have hr_u : 0 ≤ 4 * r * (y * e⁻¹).re := by nlinarith
      have hy2 : (s - 1) ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith
      nlinarith
    nlinarith [norm_nonneg w]
  exact ⟨hw_re_lo, hw_norm, hu0_hi, hw_slit⟩

/-- For $k = \pm 1$ and $(x, y, y')$ near the positive branch $y \approx s \ge 100$, the phase
derivative along $\gamma(r) = r e_k$ satisfies $\mathrm{Re}(e_k \Phi_k'(r e_k)) \ge
\frac{1}{4}(s + r)^{3/2}$ for all $r \ge 0$. -/
lemma posRay_phaseDeriv_re_ge {k : ℤ} (hk : k = 1 ∨ k = -1) {s : ℝ} (hs : 100 ≤ s)
    {x y : ℂ} (hy : ‖y - (s : ℂ)‖ ≤ 1) (hypp : ‖6 * y ^ 2 - x‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    let e : ℂ := stokesDir k
    let ζ : ℂ := (r : ℂ) * e
    (1 / 4) * (s + r) ^ (3 / 2 : ℝ) ≤
      (e * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU k y ζ) ζ).re := by
  intro e ζ
  set w : ℂ := e⁻¹ * (ζ + 2 * y)
  have hwb := posRay_w_bounds hk hs hy hr
  have hw_re_pos : 0 < w.re := by linarith [hwb.1]
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re_pos
  set ξ : ℂ := w ^ (1 / 2 : ℂ)
  have hξ_sq : ξ ^ 2 = w := cpow_half_sq hw_ne
  have ha_pos : 0 < ξ.re := cpow_half_re_pos hw_re_pos
  have ha_sq_sub : ξ.re ^ 2 - ξ.im ^ 2 = w.re := by
    simpa [sq, Complex.mul_re] using congr_arg Complex.re hξ_sq
  have hab_im : 2 * ξ.re * ξ.im = w.im := by
    have h := congr_arg Complex.im hξ_sq; simp only [sq, Complex.mul_im] at h; linarith
  have ha_sq_add : ξ.re ^ 2 + ξ.im ^ 2 = ‖w‖ := by
    have h := congr_arg norm hξ_sq
    rw [norm_pow, Complex.sq_norm, Complex.normSq_apply] at h; nlinarith
  have hw_eq : w = (r : ℂ) + 2 * (y * e⁻¹) := by
    dsimp [w, ζ]; rw [mul_add]; congr 1
    · rw [mul_comm (r : ℂ) e, ← mul_assoc, inv_mul_cancel₀ (stokesDir_ne_zero k), one_mul]
    · ring
  have hw_re_eq : w.re = r + 2 * (y * e⁻¹).re := by
    rw [hw_eq]; simp [Complex.add_re, Complex.mul_re]
  have hw_im_eq : w.im = 2 * (y * e⁻¹).im := by rw [hw_eq]; simp [Complex.add_im, Complex.mul_im]
  have hv0_eq : (y * e⁻¹).im = ξ.re * ξ.im := by linarith
  have h2b2 : 2 * ξ.im ^ 2 = ‖w‖ - r - 2 * (y * e⁻¹).re := by linarith
  have hu_sq : (stokesU k y ζ) ^ 2 = (stokesUPref k) ^ 2 * ξ := by
    rw [stokesU_def, mul_pow]; congr 1; exact cpow_quarter_sq hw_ne
  have hmain_eq : e * (2 * (stokesU k y ζ) ^ 2 * (ζ - y)) = 2 * ξ * ((r : ℂ) - y * e⁻¹) := by
    rw [hu_sq, show e * (2 * ((stokesUPref k) ^ 2 * ξ) * (ζ - y)) =
      2 * ξ * ((e * (stokesUPref k) ^ 2) * (ζ - y)) by ring, stokesDir_mul_uPref_sq k]
    congr 1; dsimp [ζ]; rw [mul_sub, mul_comm (r : ℂ) e, ← mul_assoc,
      inv_mul_cancel₀ (stokesDir_ne_zero k), one_mul, mul_comm]
  have hmain_re : (2 * ξ * ((r : ℂ) - y * e⁻¹)).re = ξ.re * (‖w‖ + r - 4 * (y * e⁻¹).re) := by
    have h1 : (2 * ξ * ((r : ℂ) - y * e⁻¹)).re =
        2 * (ξ.re * (r - (y * e⁻¹).re) + ξ.im * (y * e⁻¹).im) := by
      simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]; ring
    rw [h1, hv0_eq]; nlinarith [h2b2]
  have hfactor_lo : (1 / 2) * (s + r) ≤ ‖w‖ + r - 4 * (y * e⁻¹).re := by
    linarith [hwb.2.1, hwb.2.2.1]
  have ha_sq_lo : (1 / 3) * (s + r) ≤ ξ.re ^ 2 := by
    have h1 : 2 * ξ.re ^ 2 = ‖w‖ + w.re := by linarith [ha_sq_sub, ha_sq_add]
    have h2 : w.re ≤ ‖w‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm w)
    linarith [hwb.1]
  have ha_lo : Real.sqrt ((1 / 3) * (s + r)) ≤ ξ.re :=
    (Real.sqrt_le_left ha_pos.le).mpr ha_sq_lo
  have hsr_pos : 0 < s + r := by linarith
  have hmain_lo : (5 / 18) * (s + r) ^ (3 / 2 : ℝ) ≤
      (e * (2 * (stokesU k y ζ) ^ 2 * (ζ - y))).re := by
    rw [hmain_eq, hmain_re]
    have hprod := mul_le_mul ha_lo hfactor_lo (by positivity) ha_pos.le
    have hsr32 : Real.sqrt ((1 / 3) * (s + r)) * ((1 / 2) * (s + r)) =
        (1 / (2 * Real.sqrt 3)) * (s + r) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (s + r),
        show Real.sqrt (1 / 3 : ℝ) = (Real.sqrt 3)⁻¹ by rw [one_div, Real.sqrt_inv]]
      have hpow : (s + r) ^ (1 / 2 : ℝ) * (s + r) = (s + r) ^ (3 / 2 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (s + r)]
        rw [← Real.rpow_add hsr_pos]; norm_num
      calc (Real.sqrt 3)⁻¹ * (s + r) ^ (1 / 2 : ℝ) * (1 / 2 * (s + r))
        _ = (1 / (2 * Real.sqrt 3)) * ((s + r) ^ (1 / 2 : ℝ) * (s + r)) := by ring
        _ = (1 / (2 * Real.sqrt 3)) * (s + r) ^ (3 / 2 : ℝ) := by rw [hpow]
    have hconst : (5 / 18 : ℝ) ≤ 1 / (2 * Real.sqrt 3) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hsq3 : Real.sqrt 3 < 9 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hmono := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ (s + r) ^ (3 / 2 : ℝ))
    linarith
  have herr_norm : ‖e * ((6 * y ^ 2 - x) / (2 * (stokesU k y ζ) ^ 2))‖ ≤ 1 := by
    rw [norm_mul, norm_stokesDir, one_mul, norm_div, norm_mul, Complex.norm_ofNat, norm_pow,
      norm_stokesU]
    have hζ2y : ‖ζ + 2 * y‖ = ‖w‖ := by
      dsimp [w]; rw [norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul]
    rw [hζ2y]
    have hu_ge1 : (1 : ℝ) ≤ ‖w‖ ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith [hwb.2.1]) (by norm_num)
    rw [div_le_one (by positivity)]
    exact le_trans hypp (by nlinarith)
  have herr_re : -1 ≤ (e * ((6 * y ^ 2 - x) / (2 * (stokesU k y ζ) ^ 2))).re := by
    linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) herr_norm)).1]
  have hsr32_ge : (36 : ℝ) ≤ (s + r) ^ (3 / 2 : ℝ) := by
    have h2 : (100 : ℝ) ^ (3 / 2 : ℝ) ≤ (s + r) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have h100 : (100 : ℝ) ^ (3 / 2 : ℝ) = 1000 := by
      rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hsplit : e * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU k y ζ) ζ =
      e * (2 * (stokesU k y ζ) ^ 2 * (ζ - y)) +
      e * ((6 * y ^ 2 - x) / (2 * (stokesU k y ζ) ^ 2)) := by
    rw [laxPhaseDeriv_def]; ring
  rw [hsplit, Complex.add_re]; linarith

/-- At $\zeta = 0$, the phase $\Phi_k(0)$ for $k = \pm 1$ has large positive real part:
$\mathrm{Re}(\Phi_k(0)) \ge s^{5/2}$. -/
lemma posRay_phase_zero_re_ge {k : ℤ} (hk : k = 1 ∨ k = -1) {s : ℝ} (hs : 1000 ≤ s)
    {x y : ℂ} (hy : ‖y - (s : ℂ)‖ ≤ 1) (hypp : ‖6 * y ^ 2 - x‖ ≤ 1) :
    s ^ (5 / 2 : ℝ) ≤ (laxPhase y (6 * y ^ 2 - x) (stokesU k y 0) 0).re := by
  set e : ℂ := stokesDir k
  set w : ℂ := e⁻¹ * (0 + 2 * y)
  have hwb := posRay_w_bounds hk (by linarith) hy le_rfl
  have hw_eq0 : w = 2 * (y * e⁻¹) := by dsimp [w]; ring
  have hw_re_pos : 0 < w.re := by
    have h := hwb.1; simp only [Complex.ofReal_zero, zero_mul, add_zero] at h; linarith
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re_pos
  set ξ : ℂ := w ^ (1 / 2 : ℂ)
  have hξ_sq : ξ ^ 2 = w := cpow_half_sq hw_ne
  have hξ_re_pos : 0 < ξ.re := cpow_half_re_pos hw_re_pos
  have hu_sq : (stokesU k y 0) ^ 2 = (stokesUPref k) ^ 2 * ξ := by
    rw [stokesU_def, mul_pow]; congr 1; exact cpow_quarter_sq hw_ne
  have hphase_eq : laxPhase y (6 * y ^ 2 - x) (stokesU k y 0) 0 =
      -(6 / 5 : ℂ) * ξ ^ 5 + (stokesU k y 0) ^ 2 * (6 * y ^ 2 - x) := by
    have hup : (stokesUPref k) ^ 2 = (e⁻¹) ^ 2 := by
      have h1 := stokesUPref_sq_mul_stokesDir_sq k
      have he_ne : e ≠ 0 := stokesDir_ne_zero k
      calc (stokesUPref k) ^ 2
        _ = (stokesUPref k) ^ 2 * (e * e⁻¹) ^ 2 := by rw [mul_inv_cancel₀ he_ne, one_pow, mul_one]
        _ = ((stokesUPref k) ^ 2 * e ^ 2) * (e⁻¹) ^ 2 := by ring
        _ = (e⁻¹) ^ 2 := by rw [h1, one_mul]
    have hy_einv : y * e⁻¹ = ξ ^ 2 / 2 := by rw [hξ_sq, hw_eq0]; ring
    rw [laxPhase_def, hu_sq]
    have hmain : (stokesUPref k) ^ 2 * ξ *
        ((4 / 5 : ℂ) * (0 + 2 * y) ^ 2 - 4 * y * (0 + 2 * y)) = -(6 / 5 : ℂ) * ξ ^ 5 := by
      rw [hup, show (e⁻¹) ^ 2 * ξ * ((4 / 5 : ℂ) * (0 + 2 * y) ^ 2 - 4 * y * (0 + 2 * y)) =
        -(24 / 5 : ℂ) * (y * e⁻¹) ^ 2 * ξ by ring, hy_einv]; ring
    calc (stokesUPref k) ^ 2 * ξ *
          ((4 / 5 : ℂ) * (0 + 2 * y) ^ 2 - 4 * y * (0 + 2 * y) + (6 * y ^ 2 - x))
      _ = (stokesUPref k) ^ 2 * ξ *
            ((4 / 5 : ℂ) * (0 + 2 * y) ^ 2 - 4 * y * (0 + 2 * y)) +
          (stokesUPref k) ^ 2 * ξ * (6 * y ^ 2 - x) := by ring
      _ = -(6 / 5 : ℂ) * ξ ^ 5 + (stokesUPref k) ^ 2 * ξ * (6 * y ^ 2 - x) := by rw [hmain]
  set θ : ℝ := -(Real.pi * (k : ℝ) / 5)
  set ξ₀ : ℂ := ((Real.sqrt (2 * s) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hξ₀_sq : ξ₀ ^ 2 = 2 * ((s : ℂ) * e⁻¹) := by
    dsimp [ξ₀, θ, e]
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith),
      ← exp_natCast_mul, stokesDir_def, ← Complex.exp_neg, stokesAngle_def]
    push_cast; rw [mul_assoc]; congr 3; ring
  have hξ₀_re_ge : (1 / 2) * Real.sqrt (2 * s) ≤ ξ₀.re := by
    dsimp [ξ₀, θ]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hcos_eq : Real.cos (Real.pi * (k : ℝ) / 5) = Real.cos (Real.pi / 5) := by
      rcases hk with rfl | rfl <;> simp [neg_div, Real.cos_neg]
    rw [hcos_eq, Real.cos_pi_div_five]
    have hsq5 : (2 : ℝ) ≤ Real.sqrt 5 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (2 * s)]
  have hξ₀_pow5 : ξ₀ ^ 5 = -(((2 * s) ^ (5 / 2 : ℝ) : ℝ) : ℂ) := by
    dsimp [ξ₀, θ]
    rw [mul_pow, ← Complex.ofReal_pow, ← exp_natCast_mul]
    have hpow : (Real.sqrt (2 * s)) ^ 5 = (2 * s) ^ (5 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hexp : (5 : ℕ) * (((-(Real.pi * (k : ℝ) / 5) : ℝ) : ℂ) * Complex.I) =
        (-(k : ℂ)) * ((Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [hpow, hexp]
    have hexp_val : Complex.exp ((-(k : ℂ)) * ((Real.pi : ℂ) * Complex.I)) = -1 := by
      rcases hk with rfl | rfl
      · simp [Complex.exp_neg, Complex.exp_pi_mul_I]
      · simp [Complex.exp_pi_mul_I]
    rw [hexp_val]; ring
  have hξ_norm : ‖ξ‖ ≤ Real.sqrt (3 * s) := by
    have h1 : ‖ξ‖ ^ 2 = ‖w‖ := by rw [← norm_pow, hξ_sq]
    have hw_le : ‖w‖ ≤ 3 * s := by
      rw [hw_eq0, norm_mul, norm_mul, Complex.norm_ofNat, norm_inv, norm_stokesDir, inv_one,
        mul_one]
      have hy_le : ‖y‖ ≤ s + 1 := by
        calc ‖y‖ = ‖(y - (s : ℂ)) + (s : ℂ)‖ := by ring_nf
          _ ≤ ‖y - (s : ℂ)‖ + ‖(s : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 + s := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
          _ = s + 1 := by ring
      linarith
    rw [← Real.sqrt_sq (norm_nonneg ξ), h1]; exact Real.sqrt_le_sqrt hw_le
  have hξ₀_norm_le : ‖ξ₀‖ ≤ Real.sqrt (3 * s) := by
    dsimp [ξ₀]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hdiff_le : ‖ξ - ξ₀‖ ≤ 4 / Real.sqrt (2 * s) := by
    have hdiff_sq : (ξ - ξ₀) * (ξ + ξ₀) = 2 * ((y - (s : ℂ)) * e⁻¹) := by
      rw [show (ξ - ξ₀) * (ξ + ξ₀) = ξ ^ 2 - ξ₀ ^ 2 by ring, hξ_sq, hξ₀_sq, hw_eq0]; ring
    have hsum_ge : (1 / 2) * Real.sqrt (2 * s) ≤ ‖ξ + ξ₀‖ := by
      calc (1 / 2) * Real.sqrt (2 * s)
        _ ≤ ξ.re + ξ₀.re := by linarith
        _ = (ξ + ξ₀).re := (Complex.add_re ξ ξ₀).symm
        _ ≤ |(ξ + ξ₀).re| := le_abs_self _
        _ ≤ ‖ξ + ξ₀‖ := Complex.abs_re_le_norm _
    have h1 : ‖ξ - ξ₀‖ * ‖ξ + ξ₀‖ ≤ 2 := by
      rw [← norm_mul, hdiff_sq, norm_mul, norm_mul, Complex.norm_ofNat, norm_inv,
        norm_stokesDir, inv_one, mul_one]; linarith
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    linarith [mul_le_mul_of_nonneg_left hsum_ge (norm_nonneg (ξ - ξ₀))]
  have hs_pos : (0 : ℝ) < s := by linarith
  have hpow5_le : ‖-(6 / 5 : ℂ) * (ξ ^ 5 - ξ₀ ^ 5)‖ ≤ 220 * s ^ (3 / 2 : ℝ) := by
    set M := Real.sqrt (3 * s)
    have hM : 0 ≤ M := Real.sqrt_nonneg _
    have hpow5_diff : ‖ξ ^ 5 - ξ₀ ^ 5‖ ≤ 5 * M ^ 4 * ‖ξ - ξ₀‖ := by
      rw [show ξ ^ 5 - ξ₀ ^ 5 =
        (ξ - ξ₀) * (ξ ^ 4 + ξ ^ 3 * ξ₀ + ξ ^ 2 * ξ₀ ^ 2 + ξ * ξ₀ ^ 3 + ξ₀ ^ 4) by ring, norm_mul]
      have hterm : ∀ j k : ℕ, j + k = 4 → ‖ξ ^ j * ξ₀ ^ k‖ ≤ M ^ 4 := fun j k hjk ↦ by
        rw [norm_mul, norm_pow, norm_pow, ← hjk, pow_add]; gcongr
      have hsum : ‖ξ ^ 4 + ξ ^ 3 * ξ₀ + ξ ^ 2 * ξ₀ ^ 2 + ξ * ξ₀ ^ 3 + ξ₀ ^ 4‖ ≤ 5 * M ^ 4 := by
        have h1 : ‖ξ ^ 4‖ ≤ M ^ 4 := by simpa using hterm 4 0 rfl
        have h2 : ‖ξ ^ 3 * ξ₀‖ ≤ M ^ 4 := by simpa using hterm 3 1 rfl
        have h3 : ‖ξ ^ 2 * ξ₀ ^ 2‖ ≤ M ^ 4 := hterm 2 2 rfl
        have h4 : ‖ξ * ξ₀ ^ 3‖ ≤ M ^ 4 := by simpa using hterm 1 3 rfl
        have h5 : ‖ξ₀ ^ 4‖ ≤ M ^ 4 := by simpa using hterm 0 4 rfl
        linarith [norm_add_le (ξ ^ 4 + ξ ^ 3 * ξ₀ + ξ ^ 2 * ξ₀ ^ 2 + ξ * ξ₀ ^ 3) (ξ₀ ^ 4),
          norm_add_le (ξ ^ 4 + ξ ^ 3 * ξ₀ + ξ ^ 2 * ξ₀ ^ 2) (ξ * ξ₀ ^ 3),
          norm_add_le (ξ ^ 4 + ξ ^ 3 * ξ₀) (ξ ^ 2 * ξ₀ ^ 2), norm_add_le (ξ ^ 4) (ξ ^ 3 * ξ₀)]
      nlinarith [norm_nonneg (ξ - ξ₀)]
    have hM4 : M ^ 4 = 9 * s ^ 2 := by
      have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 * s by linarith)
      nlinarith [show M ^ 4 = (M ^ 2) ^ 2 by ring]
    rw [norm_mul, norm_neg, show ‖(6 / 5 : ℂ)‖ = (6 / 5 : ℝ) by norm_num]
    have h1 : ‖ξ ^ 5 - ξ₀ ^ 5‖ ≤ 5 * (9 * s ^ 2) * (4 / Real.sqrt (2 * s)) := by
      rw [← hM4]; exact le_trans hpow5_diff (mul_le_mul_of_nonneg_left hdiff_le (by positivity))
    have hdiv : 4 / Real.sqrt (2 * s) ≤ 4 / Real.sqrt s :=
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hs_pos)
        (Real.sqrt_le_sqrt (by linarith))
    have hs32 : s ^ 2 / Real.sqrt s = s ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show s ^ 2 = s ^ (2 : ℝ) by exact (Real.rpow_two s).symm,
        ← Real.rpow_sub hs_pos]; norm_num
    have h2 : 5 * (9 * s ^ 2) * (4 / Real.sqrt (2 * s)) ≤ 180 * s ^ (3 / 2 : ℝ) := by
      calc 5 * (9 * s ^ 2) * (4 / Real.sqrt (2 * s))
        _ ≤ 5 * (9 * s ^ 2) * (4 / Real.sqrt s) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 180 * (s ^ 2 / Real.sqrt s) := by ring
        _ = 180 * s ^ (3 / 2 : ℝ) := by rw [hs32]
    have hsr_nn : 0 ≤ s ^ (3 / 2 : ℝ) := by positivity
    linarith [h1, h2]
  have hypp_term : ‖(stokesU k y 0) ^ 2 * (6 * y ^ 2 - x)‖ ≤ Real.sqrt (3 * s) := by
    rw [hu_sq, norm_mul, norm_mul, norm_pow, norm_stokesUPref, one_pow, one_mul]
    calc ‖ξ‖ * ‖6 * y ^ 2 - x‖ ≤ Real.sqrt (3 * s) * 1 :=
          mul_le_mul hξ_norm hypp (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (3 * s) := mul_one _
  have hmain_ge : 6 * s ^ (5 / 2 : ℝ) ≤ (-(6 / 5 : ℂ) * ξ₀ ^ 5).re := by
    rw [hξ₀_pow5]
    have h1 : -(6 / 5 : ℂ) * -(((2 * s) ^ (5 / 2 : ℝ) : ℝ) : ℂ) =
        (((6 / 5) * (2 * s) ^ (5 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.ofReal_re, Real.mul_rpow (by norm_num) hs_pos.le]
    have h252 : (5 : ℝ) ≤ (2 : ℝ) ^ (5 / 2 : ℝ) := by
      have hsq : (25 : ℝ) ≤ ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (5 / 2 : ℝ)]
    have hsr : 0 ≤ s ^ (5 / 2 : ℝ) := by positivity
    nlinarith
  have hdecomp : laxPhase y (6 * y ^ 2 - x) (stokesU k y 0) 0 =
      -(6 / 5 : ℂ) * ξ₀ ^ 5 + -(6 / 5 : ℂ) * (ξ ^ 5 - ξ₀ ^ 5) +
      (stokesU k y 0) ^ 2 * (6 * y ^ 2 - x) := by rw [hphase_eq]; ring
  rw [hdecomp, Complex.add_re, Complex.add_re]
  have hre1 : -220 * s ^ (3 / 2 : ℝ) ≤ (-(6 / 5 : ℂ) * (ξ ^ 5 - ξ₀ ^ 5)).re := by
    linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) hpow5_le)).1]
  have hre2 : -Real.sqrt (3 * s) ≤ ((stokesU k y 0) ^ 2 * (6 * y ^ 2 - x)).re := by
    linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) hypp_term)).1]
  have hpow52 : s ^ (5 / 2 : ℝ) = s * s ^ (3 / 2 : ℝ) := by
    conv_lhs => rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hs_pos, Real.rpow_one]
  have hs32_ge : (3 : ℝ) ≤ s ^ (3 / 2 : ℝ) := by
    calc (3 : ℝ) ≤ s := by linarith
      _ = s ^ (1 : ℝ) := (Real.rpow_one s).symm
      _ ≤ s ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hs_rel1 : 220 * s ^ (3 / 2 : ℝ) ≤ s ^ (5 / 2 : ℝ) := by
    rw [hpow52]; nlinarith [Real.rpow_nonneg hs_pos.le (3 / 2 : ℝ)]
  have hs_rel2 : Real.sqrt (3 * s) ≤ s ^ (5 / 2 : ℝ) := by
    have h1 : Real.sqrt (3 * s) ≤ 3 * s := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    rw [hpow52]; nlinarith
  linarith

/-- **Exponential decay of $\psi_{\pm 1}(0)$ on the positive branch**: when $y \approx s \ge 40^4$,
$\|y'\| \le 1$, and $\|6 y^2 - x\| \le 1$, the canonical Stokes solution $\psi_k$ ($k = \pm 1$)
satisfies $\|\psi_k(0)\| \le 8 (3 s)^{1/4} e^{-s^{5/2}}$. -/
theorem norm_stokesSolution_zero_posRay_le {k : ℤ} (hk : k = 1 ∨ k = -1)
    {s : ℝ} (hs : (40 : ℝ) ^ 4 ≤ s) {x y yp : ℂ}
    (hy : ‖y - (s : ℂ)‖ ≤ 1) (hyp : ‖yp‖ ≤ 1) (hypp : ‖6 * y ^ 2 - x‖ ≤ 1) :
    ‖stokesSolution k x y yp 0‖ ≤ 8 * (3 * s) ^ (1 / 4 : ℝ) * Real.exp (-(s ^ (5 / 2 : ℝ))) := by
  have hs100 : (100 : ℝ) ≤ s := by norm_num at hs; linarith
  have hs1000 : (1000 : ℝ) ≤ s := by norm_num at hs; linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  let e : ℂ := stokesDir k
  let ypp : ℂ := 6 * y ^ 2 - x
  let γ : ℝ → ℂ := fun r ↦ (r : ℂ) * e
  let u : ℝ → ℂ := fun r ↦ stokesU k y (γ r)
  let φ : ℝ → ℂ := fun r ↦ laxPhase y ypp (u r) (γ r)
  let q₁ : ℝ → ℂ := fun r ↦ e * laxQPlus y yp ypp (u r) (γ r)
  let q₂ : ℝ → ℂ := fun r ↦ e * laxQMinus y yp ypp (u r) (γ r)
  let w : ℝ → ℝ := fun r ↦ (s + r) ^ (5 / 4 : ℝ)
  have hslit : ∀ r ≥ 0, e⁻¹ * (γ r + 2 * y) ∈ Complex.slitPlane := fun r hr ↦
    (posRay_w_bounds hk hs100 hy hr).2.2.2
  have hγ2y_norm : ∀ r ≥ 0, 2 * (s - 1) ≤ ‖γ r + 2 * y‖ := fun r hr ↦ by
    have h := (posRay_w_bounds hk hs100 hy hr).2.1
    have hnorm : ‖e⁻¹ * (γ r + 2 * y)‖ = ‖γ r + 2 * y‖ := by
      rw [norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul]
    rwa [hnorm] at h
  have hγ2y_ne : ∀ r ≥ 0, γ r + 2 * y ≠ 0 := fun r hr h0 ↦ by
    have h := hγ2y_norm r hr; rw [h0, norm_zero] at h; linarith
  have hu_ne : ∀ r ≥ 0, u r ≠ 0 := fun r hr ↦ stokesU_ne_zero k (hγ2y_ne r hr)
  have hu4 : ∀ r ≥ 0, (u r) ^ 4 = γ r + 2 * y := fun r hr ↦ stokesU_pow_four k (hγ2y_ne r hr)
  have hγ_d : ∀ r : ℝ, HasDerivAt γ e r := fun r ↦ by
    simpa [γ] using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const e
  have hu_d : ∀ r ≥ 0, HasDerivAt u (e * u r / (4 * (γ r + 2 * y))) r := fun r hr ↦
    hasDerivAt_stokesU_comp k y (hγ_d r) (hslit r hr)
  have hφ_d : ∀ r ≥ 0, HasDerivAt φ (e * laxPhaseDeriv y ypp (u r) (γ r)) r := fun r hr ↦
    hasDerivAt_laxPhase_lambda (hu_ne r hr) (hu4 r hr) (hγ_d r) (hu_d r hr)
  have hφ_re_d : ∀ r ≥ 0, (1 / 4) * (s + r) ^ (3 / 2 : ℝ) ≤
      (e * laxPhaseDeriv y ypp (u r) (γ r)).re := fun r hr ↦
    posRay_phaseDeriv_re_ge hk hs100 hy hypp hr
  have hφ_sub : ∀ {r t : ℝ}, 0 ≤ r → r ≤ t →
      (φ r).re - (φ t).re ≤ -((1 / 4) * (s + r) ^ (3 / 2 : ℝ) * (t - r)) := by
    intro r t hr hrt
    let g : ℝ → ℝ := fun τ ↦ (φ τ).re - (1 / 4) * (s + r) ^ (3 / 2 : ℝ) * τ
    have hg_d : ∀ τ ∈ Icc r t, HasDerivAt g
        ((e * laxPhaseDeriv y ypp (u τ) (γ τ)).re - (1 / 4) * (s + r) ^ (3 / 2 : ℝ)) τ := by
      intro τ hτ
      have h1 : HasDerivAt (fun τ ↦ (φ τ).re)
          ((e * laxPhaseDeriv y ypp (u τ) (γ τ)).re) τ :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hφ_d τ (le_trans hr hτ.1))
      exact h1.sub (by simpa using (hasDerivAt_id τ).const_mul ((1 / 4) * (s + r) ^ (3 / 2 : ℝ)))
    have hg_mono : MonotoneOn g (Icc r t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc r t)
      · exact fun τ hτ ↦ (hg_d τ hτ).continuousAt.continuousWithinAt
      · exact fun τ hτ ↦ (hg_d τ (interior_subset hτ)).differentiableAt.differentiableWithinAt
      · intro τ hτ
        have hτIcc : τ ∈ Icc r t := interior_subset hτ
        rw [(hg_d τ hτIcc).deriv]
        have hmono_pow : (s + r) ^ (3 / 2 : ℝ) ≤ (s + τ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) (by linarith [hτIcc.1]) (by norm_num)
        linarith [hφ_re_d τ (le_trans hr hτIcc.1)]
    have hgrt : g r ≤ g t := hg_mono ⟨le_rfl, hrt⟩ ⟨hrt, le_rfl⟩ hrt
    dsimp [g] at hgrt; linarith
  have hq_bd : ∀ r ≥ 0, ‖q₁ r‖ ≤ 2 ∧ ‖q₂ r‖ ≤ 2 := fun r hr ↦ by
    have hnorm := hγ2y_norm r hr
    have hu2_ge1 : (1 : ℝ) ≤ ‖(u r) ^ 2‖ := by
      rw [norm_pow, norm_stokesU]
      have h1 : (1 : ℝ) ≤ ‖γ r + 2 * y‖ ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      nlinarith
    have hterm1 : ‖ypp / (2 * (u r) ^ 2)‖ ≤ 1 / 2 := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by positivity)]; linarith
    have hterm2 : ‖(1 : ℂ) / (4 * (γ r + 2 * y))‖ ≤ 1 / 4 := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat,
        div_le_iff₀ (show (0 : ℝ) < 4 * ‖γ r + 2 * y‖ by linarith)]; linarith
    constructor
    · dsimp [q₁]; rw [laxQPlus_def, norm_mul, norm_stokesDir, one_mul]
      calc ‖yp - ypp / (2 * (u r) ^ 2) - 1 / (4 * (γ r + 2 * y))‖
        _ ≤ ‖yp - ypp / (2 * (u r) ^ 2)‖ + ‖1 / (4 * (γ r + 2 * y))‖ := norm_sub_le _ _
        _ ≤ ‖yp‖ + ‖ypp / (2 * (u r) ^ 2)‖ + ‖1 / (4 * (γ r + 2 * y))‖ := by
            linarith [norm_sub_le yp (ypp / (2 * (u r) ^ 2))]
        _ ≤ 2 := by linarith
    · dsimp [q₂]; rw [laxQMinus_def, norm_mul, norm_stokesDir, one_mul]
      calc ‖yp + ypp / (2 * (u r) ^ 2) - 1 / (4 * (γ r + 2 * y))‖
        _ ≤ ‖yp + ypp / (2 * (u r) ^ 2)‖ + ‖1 / (4 * (γ r + 2 * y))‖ := norm_sub_le _ _
        _ ≤ ‖yp‖ + ‖ypp / (2 * (u r) ^ 2)‖ + ‖1 / (4 * (γ r + 2 * y))‖ := by
            linarith [norm_add_le yp (ypp / (2 * (u r) ^ 2))]
        _ ≤ 2 := by linarith
  have hw_cont : ContinuousOn w (Ici 0) := fun r hr ↦
    ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (show s + r ≠ 0 by linarith [mem_Ici.mp hr]))).continuousWithinAt
  have hw_pos : ∀ r ≥ 0, 0 < w r := fun r hr ↦ Real.rpow_pos_of_pos (by linarith) _
  have hφ_cont : ContinuousOn φ (Ici 0) := fun r hr ↦ (hφ_d r hr).continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn u (Ici 0) := fun r hr ↦ (hu_d r hr).continuousAt.continuousWithinAt
  have hγ_cont : ContinuousOn γ (Ici 0) := fun r _ ↦ (hγ_d r).continuousAt.continuousWithinAt
  have hq₁_cont : ContinuousOn q₁ (Ici 0) := by
    have heq : q₁ = fun r ↦ e * (yp - ypp / (2 * (u r) ^ 2) - 1 / (4 * (γ r + 2 * y))) := by
      funext r; exact congr_arg (e * ·) (laxQPlus_def _ _ _ _ _)
    rw [heq]
    exact continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.div
      (continuousOn_const.mul (hu_cont.pow 2)) fun r hr ↦
        mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu_ne r hr)))).sub
      (continuousOn_const.div (continuousOn_const.mul (hγ_cont.add continuousOn_const))
        fun r hr ↦ mul_ne_zero (by norm_num) (hγ2y_ne r hr)))
  have hq₂_cont : ContinuousOn q₂ (Ici 0) := by
    have heq : q₂ = fun r ↦ e * (yp + ypp / (2 * (u r) ^ 2) - 1 / (4 * (γ r + 2 * y))) := by
      funext r; exact congr_arg (e * ·) (laxQMinus_def _ _ _ _ _)
    rw [heq]
    exact continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.div
      (continuousOn_const.mul (hu_cont.pow 2)) fun r hr ↦
        mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu_ne r hr)))).sub
      (continuousOn_const.div (continuousOn_const.mul (hγ_cont.add continuousOn_const))
        fun r hr ↦ mul_ne_zero (by norm_num) (hγ2y_ne r hr)))
  have hs14 : (40 : ℝ) ≤ s ^ (1 / 4 : ℝ) := by
    calc (40 : ℝ) = ((40 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ s ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hs (by norm_num)
  have hC₁_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hC₂_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hK₁_int : IntegrableOn (fun t ↦ Complex.exp (-2 * φ t) * q₁ t) (Ioi 0) := by
    have hdom := (integral_Ioi_exp_neg_sub (c := (1 / 2) * s ^ (3 / 2 : ℝ)) (r := 0)
      (by positivity)).1.const_mul (2 * Real.exp (-2 * (φ 0).re))
    refine hdom.mono' ((((Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hφ_cont)).mul hq₁_cont).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (-2 * φ t).re = -2 * (φ 0).re + 2 * ((φ 0).re - (φ t).re) := by simp; ring
    rw [hre, Real.exp_add]
    have hexp_le : Real.exp (2 * ((φ 0).re - (φ t).re)) ≤
        Real.exp (-((1 / 2) * s ^ (3 / 2 : ℝ)) * (t - 0)) := by
      apply Real.exp_le_exp.mpr
      have h := hφ_sub le_rfl (mem_Ioi.mp ht).le; simp only [add_zero] at h; linarith
    calc Real.exp (-2 * (φ 0).re) * Real.exp (2 * ((φ 0).re - (φ t).re)) * ‖q₁ t‖
      _ ≤ Real.exp (-2 * (φ 0).re) * Real.exp (-((1 / 2) * s ^ (3 / 2 : ℝ)) * (t - 0)) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le)
            (hq_bd t (mem_Ioi.mp ht).le).1 (norm_nonneg _) (by positivity)
      _ = 2 * Real.exp (-2 * (φ 0).re) * Real.exp (-((1 / 2) * s ^ (3 / 2 : ℝ)) * (t - 0)) := by
          ring
  have hK₁_bd : ∀ r ≥ 0,
      w r * ∫ t in Ioi r, Real.exp (2 * ((φ r).re - (φ t).re)) * ‖q₁ t‖ ≤ 1 / 2 := by
    intro r hr
    set c : ℝ := (1 / 2) * (s + r) ^ (3 / 2 : ℝ)
    have hc_pos : 0 < c := by positivity
    have hint_c := integral_Ioi_exp_neg_sub (c := c) (r := r) hc_pos
    have hint_lhs : IntegrableOn
        (fun t ↦ Real.exp (2 * ((φ r).re - (φ t).re)) * ‖q₁ t‖) (Ioi r) := by
      have h := (hK₁_int.mono_set (Ioi_subset_Ioi hr)).const_mul (Complex.exp (2 * φ r))
      refine IntegrableOn.congr_fun h.norm (fun t _ ↦ ?_) measurableSet_Ioi
      rw [← mul_assoc, ← Complex.exp_add, norm_mul, Complex.norm_exp]
      congr 2; simp; ring
    have hint_le : ∫ t in Ioi r, Real.exp (2 * ((φ r).re - (φ t).re)) * ‖q₁ t‖ ≤
        ∫ t in Ioi r, 2 * Real.exp (-c * (t - r)) := by
      refine setIntegral_mono_on hint_lhs (hint_c.1.const_mul 2) measurableSet_Ioi fun t ht ↦ ?_
      have hre : 2 * ((φ r).re - (φ t).re) ≤ -c * (t - r) := by
        have h := hφ_sub hr (mem_Ioi.mp ht).le; dsimp [c]; linarith
      calc Real.exp (2 * ((φ r).re - (φ t).re)) * ‖q₁ t‖
        _ ≤ Real.exp (-c * (t - r)) * 2 :=
            mul_le_mul (Real.exp_le_exp.mpr hre) (hq_bd t (le_trans hr (mem_Ioi.mp ht).le)).1
              (norm_nonneg _) (Real.exp_pos _).le
        _ = 2 * Real.exp (-c * (t - r)) := mul_comm _ _
    rw [integral_const_mul, hint_c.2] at hint_le
    have hpow : w r * (2 * (1 / c)) = 4 * (s + r) ^ (-(1 / 4 : ℝ)) := by
      dsimp [w, c]
      have hsub : (s + r) ^ (5 / 4 : ℝ) / (s + r) ^ (3 / 2 : ℝ) = (s + r) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_sub (by linarith)]; norm_num
      calc (s + r) ^ (5 / 4 : ℝ) * (2 * (1 / (1 / 2 * (s + r) ^ (3 / 2 : ℝ))))
        _ = 4 * ((s + r) ^ (5 / 4 : ℝ) / (s + r) ^ (3 / 2 : ℝ)) := by ring
        _ = 4 * (s + r) ^ (-(1 / 4 : ℝ)) := by rw [hsub]
    have hsr_le : (s + r) ^ (-(1 / 4 : ℝ)) ≤ s ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hs_pos (by linarith) (by norm_num)
    have h4s : 4 * s ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg hs_pos.le, show 4 * (s ^ (1 / 4 : ℝ))⁻¹ = 4 / s ^ (1 / 4 : ℝ) by ring,
        div_le_iff₀ (by positivity)]; linarith
    calc w r * ∫ t in Ioi r, Real.exp (2 * ((φ r).re - (φ t).re)) * ‖q₁ t‖
      _ ≤ w r * (2 * (1 / c)) := mul_le_mul_of_nonneg_left hint_le (hw_pos r hr).le
      _ = 4 * (s + r) ^ (-(1 / 4 : ℝ)) := hpow
      _ ≤ 4 * s ^ (-(1 / 4 : ℝ)) := by linarith
      _ ≤ 1 / 2 := h4s
  have hpow54 := integral_Ioi_add_rpow_neg (a := s) (p := 5 / 4) hs_pos (by norm_num)
  have hK₂_int : IntegrableOn (fun t ↦ (w t : ℂ)⁻¹ * q₂ t) (Ioi 0) := by
    refine (hpow54.1.const_mul 2).mono'
      (((((Complex.continuous_ofReal.comp_continuousOn hw_cont).inv₀ fun t ht ↦
        Complex.ofReal_ne_zero.mpr (hw_pos t ht).ne').mul hq₂_cont).mono
          Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hw_pos t ht0).le]
    dsimp [w]; rw [← Real.rpow_neg (by linarith)]
    calc (s + t) ^ (-(5 / 4 : ℝ)) * ‖q₂ t‖
      _ ≤ (s + t) ^ (-(5 / 4 : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (hq_bd t ht0).2 (Real.rpow_nonneg (by linarith) _)
      _ = 2 * (s + t) ^ (-(5 / 4 : ℝ)) := mul_comm _ _
  have hK₂_bd : ∫ t in Ioi (0 : ℝ), (w t)⁻¹ * ‖q₂ t‖ ≤ 1 / 2 := by
    have hint_lhs : IntegrableOn (fun t ↦ (w t)⁻¹ * ‖q₂ t‖) (Ioi 0) :=
      IntegrableOn.congr_fun hK₂_int.norm (fun t ht ↦ by
        rw [norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (hw_pos t (mem_Ioi.mp ht).le).le]) measurableSet_Ioi
    have hle : ∫ t in Ioi (0 : ℝ), (w t)⁻¹ * ‖q₂ t‖ ≤
        ∫ t in Ioi (0 : ℝ), 2 * (s + t) ^ (-(5 / 4 : ℝ)) := by
      refine setIntegral_mono_on hint_lhs (hpow54.1.const_mul 2) measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      dsimp [w]; rw [← Real.rpow_neg (by linarith)]
      calc (s + t) ^ (-(5 / 4 : ℝ)) * ‖q₂ t‖
        _ ≤ (s + t) ^ (-(5 / 4 : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left (hq_bd t ht0).2 (Real.rpow_nonneg (by linarith) _)
        _ = 2 * (s + t) ^ (-(5 / 4 : ℝ)) := mul_comm _ _
    rw [integral_const_mul, hpow54.2] at hle
    have hval : 2 * (s ^ (1 - 5 / 4 : ℝ) / (5 / 4 - 1)) = 8 / s ^ (1 / 4 : ℝ) := by
      rw [show (1 - 5 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num,
        show (5 / 4 - 1 : ℝ) = 1 / 4 by norm_num, Real.rpow_neg hs_pos.le]; ring
    rw [hval] at hle
    exact le_trans hle ((div_le_iff₀ (by positivity)).mpr (by linarith))
  -- Volterra fixed point and identification ψ = stokesSolution k x y yp
  let K : RaySpace →L[ℂ] RaySpace :=
    rayVolterraOp w φ q₁ q₂ hw_cont hw_pos hφ_cont hq₁_cont hq₂_cont
      hK₁_int hK₂_int (1 / 2) (1 / 2) hC₁_nn hC₂_nn hK₁_bd hK₂_bd
  have hK : ‖K‖ ≤ 1 / 2 := by
    simpa only [max_self] using norm_rayVolterraOp_le (hw_cont := hw_cont) (hw_pos := hw_pos)
      (hφ_cont := hφ_cont) (hq₁_cont := hq₁_cont) (hq₂_cont := hq₂_cont)
      (hf₁ := hK₁_int) (hh := hK₂_int) (hC₁_nn := hC₁_nn) (hC₂_nn := hC₂_nn)
      (hC₁ := hK₁_bd) (hC₂ := hK₂_bd)
  let g : RaySpace := linResolvent K hK rayConstOne
  have hg_eq : g = rayConstOne + K g := linResolvent_eq K hK rayConstOne
  have hg_norm : ‖g‖ ≤ 2 := by
    calc ‖g‖ ≤ 2 * ‖rayConstOne‖ := norm_linResolvent_le K hK rayConstOne
      _ = 2 := by rw [norm_rayConstOne, mul_one]
  let m : ℝ → ℂ × ℂ := fun r ↦ ((w r : ℂ)⁻¹ * (g (clampNonneg r)).1, (g (clampNonneg r)).2)
  have hm_d1 : ∀ r > 0, HasDerivAt (fun t ↦ (m t).1)
      (2 * (e * laxPhaseDeriv y ypp (u r) (γ r)) * (m r).1 + q₁ r * (m r).2) r := fun r hr ↦
    rayVolterra_hasDerivAt_fst (hw_cont := hw_cont) (hw_pos := hw_pos) (hφ_cont := hφ_cont)
      (hq₁_cont := hq₁_cont) (hq₂_cont := hq₂_cont) (hf₁ := hK₁_int) (hh := hK₂_int)
      (hC₁_nn := hC₁_nn) (hC₂_nn := hC₂_nn) (hC₁ := hK₁_bd) (hC₂ := hK₂_bd)
      hg_eq hr (hφ_d r hr.le)
  have hm_d2 : ∀ r > 0, HasDerivAt (fun t ↦ (m t).2) (q₂ r * (m r).1) r := fun r hr ↦
    rayVolterra_hasDerivAt_snd (hw_cont := hw_cont) (hw_pos := hw_pos) (hφ_cont := hφ_cont)
      (hq₁_cont := hq₁_cont) (hq₂_cont := hq₂_cont) (hf₁ := hK₁_int) (hh := hK₂_int)
      (hC₁_nn := hC₁_nn) (hC₂_nn := hC₂_nn) (hC₁ := hK₁_bd) (hC₂ := hK₂_bd)
      hg_eq hr
  let Φ_vec : ℝ → ℂ × ℂ := fun r ↦ Complex.exp (-φ r) • laxGaugeT (u r) (m r)
  let ψ : ℂ → ℂ × ℂ := laxFlow x y yp (γ 1) (Φ_vec 1)
  have hψ_ode : ∀ ζ : ℂ, HasDerivAt ψ (laxA x y yp ζ (ψ ζ)) ζ := hasDerivAt_laxFlow x y yp (γ 1) _
  have hΦ_cont : ContinuousOn Φ_vec (Ici 0) := by
    have hm1_c : ContinuousOn (fun r ↦ (m r).1) (Ici 0) :=
      ((Complex.continuous_ofReal.comp_continuousOn hw_cont).inv₀ fun r hr ↦
        Complex.ofReal_ne_zero.mpr (hw_pos r hr).ne').mul
        (continuous_fst.comp (g.continuous.comp continuous_clampNonneg)).continuousOn
    have hm2_c : ContinuousOn (fun r ↦ (m r).2) (Ici 0) :=
      (continuous_snd.comp (g.continuous.comp continuous_clampNonneg)).continuousOn
    refine (Complex.continuous_exp.comp_continuousOn hφ_cont.neg).smul ?_
    have hT : (fun r ↦ laxGaugeT (u r) (m r)) = fun r ↦
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * u r * ((m r).1 + (m r).2),
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u r)⁻¹ * ((m r).1 - (m r).2)) := by
      funext r; exact laxGaugeT_def _ _
    rw [hT]
    exact ((continuousOn_const.mul hu_cont).mul (hm1_c.add hm2_c)).prodMk
      ((continuousOn_const.mul (hu_cont.inv₀ hu_ne)).mul (hm1_c.sub hm2_c))
  have hΦ_ode : ∀ r > 0, HasDerivAt Φ_vec (e • laxA x y yp (γ r) (Φ_vec r)) r := fun r hr ↦
    hasDerivAt_lax_gauge_ode (rfl : ypp = 6 * y ^ 2 - x) (hu_ne r hr.le) (hu4 r hr.le)
      (hu_d r hr.le) (hφ_d r hr.le)
      ((hm_d1 r hr).congr_deriv (by dsimp [q₁]; ring))
      ((hm_d2 r hr).congr_deriv (by dsimp [q₂]; ring))
  have hψ_eq_ray : ∀ r > 0, ψ (γ r) = Φ_vec r := by
    intro r hr_pos
    let seg : ℝ → ℝ := fun t ↦ 1 + t * (r - 1)
    have hseg_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < seg t := fun t ht ↦ by
      dsimp [seg]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · linarith
      · have : 0 < t * r := mul_pos ht_pos hr_pos; linarith [ht.2]
    have hseg_γ : ∀ t : ℝ, γ (seg t) = γ 1 + (t : ℂ) * (γ r - γ 1) := fun t ↦ by
      dsimp [γ, seg]; push_cast; ring
    have hseg_d : ∀ t : ℝ, HasDerivAt seg (r - 1) t := fun t ↦ by
      simpa [seg] using ((hasDerivAt_id t).mul_const (r - 1)).const_add 1
    have hγ_seg_d : ∀ t : ℝ, HasDerivAt (fun τ ↦ γ (seg τ)) (γ r - γ 1) t := fun t ↦ by
      have h1 : HasDerivAt (fun τ : ℝ ↦ γ 1 + (τ : ℂ) * (γ r - γ 1)) (γ r - γ 1) t := by
        simpa using
          ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (γ r - γ 1)).const_add (γ 1)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall hseg_γ)
    have hlhs_d : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun τ ↦ ψ (γ (seg τ))) ((γ r - γ 1) • laxA x y yp (γ (seg t)) (ψ (γ (seg t))))
          t := fun t _ ↦ by
      have h := ((hψ_ode (γ (seg t))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγ_seg_d t)
      simpa [Function.comp_def, smul_eq_mul] using h
    have hrhs_d : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun τ ↦ Φ_vec (seg τ)) ((γ r - γ 1) • laxA x y yp (γ (seg t)) (Φ_vec (seg t)))
          t := fun t ht ↦ by
      have h := (hΦ_ode (seg t) (hseg_pos t ht)).scomp t (hseg_d t)
      refine h.congr_deriv ?_
      dsimp [γ]; ext <;> simp [smul_eq_mul] <;> ring
    have huniq := lax_ode_unique_segment (x := x) (y := y) (yp := yp) (ζ₀ := γ 1) (ζ₁ := γ r)
      (fun t ht ↦ (hlhs_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hrhs_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by simpa [hseg_γ] using (hlhs_d t ht).hasDerivWithinAt)
      (fun t ht ↦ by simpa [hseg_γ] using (hrhs_d t ht).hasDerivWithinAt)
      (by dsimp [seg]; simp [ψ, laxFlow_eval_self])
    have h1 := huniq 1 (right_mem_Icc.mpr zero_le_one)
    simpa [seg] using h1
  have hψ_zero : ψ 0 = Φ_vec 0 := by
    have h1 : Tendsto (fun r : ℝ ↦ ψ (γ r)) (𝓝[>] 0) (𝓝 (ψ 0)) := by
      have hc : ContinuousAt (fun r : ℝ ↦ ψ (γ r)) 0 :=
        (hψ_ode (γ 0)).continuousAt.comp (hγ_d 0).continuousAt
      simpa [γ] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto Φ_vec (𝓝[>] 0) (𝓝 (Φ_vec 0)) :=
      (hΦ_cont 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    exact tendsto_nhds_unique h1 (h2.congr' (eventually_nhdsWithin_of_forall fun r hr ↦
      (hψ_eq_ray r hr).symm))
  have hψ_eq_stokes : ψ = stokesSolution k x y yp := by
    refine stokesSolution_eq_of_asymp k (R := 0) hψ_ode ?_
    have hw_top : Tendsto w atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 4)).comp
        (tendsto_atTop_add_const_left atTop s tendsto_id)
    have hlim_m : Tendsto m atTop (𝓝 (0, 1)) :=
      (rayVolterra_tendsto_fst hw_pos hw_top g).prodMk_nhds
        (rayVolterra_tendsto_snd (hw_cont := hw_cont) (hw_pos := hw_pos) (hφ_cont := hφ_cont)
          (hq₁_cont := hq₁_cont) (hq₂_cont := hq₂_cont) (hf₁ := hK₁_int) (hh := hK₂_int)
          (hC₁_nn := hC₁_nn) (hC₂_nn := hC₂_nn) (hC₁ := hK₁_bd) (hC₂ := hK₂_bd) hg_eq)
    refine hlim_m.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp only
    rw [show ((0 + r : ℝ) : ℂ) * stokesDir k = γ r by simp [γ, e], hψ_eq_ray r hr]
    dsimp [Φ_vec]
    rw [← laxGaugeT_smul, laxGaugeT_inv_left (hu_ne r hr.le), smul_smul, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, one_smul]
  rw [← hψ_eq_stokes, hψ_zero, norm_smul, Complex.norm_exp, Complex.neg_re]
  have hexp_bd : Real.exp (-(φ 0).re) ≤ Real.exp (-(s ^ (5 / 2 : ℝ))) :=
    Real.exp_le_exp.mpr (by
      have h := posRay_phase_zero_re_ge hk hs1000 hy hypp
      rw [show φ 0 = laxPhase y ypp (stokesU k y 0) 0 by simp [φ, u, γ]]; linarith)
  have hm0_le : ‖m 0‖ ≤ 2 := by
    have hg0 : ‖g (clampNonneg 0)‖ ≤ 2 := le_trans (g.norm_coe_le_norm _) hg_norm
    have hw0 : (1 : ℝ) ≤ w 0 := by
      dsimp [w]; rw [add_zero]; exact Real.one_le_rpow (by linarith) (by norm_num)
    rw [Prod.norm_def]
    refine max_le ?_ (le_trans (le_max_right _ _) hg0)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hw_pos 0 le_rfl).le]
    exact le_trans (mul_le_mul (inv_le_one_of_one_le₀ hw0)
      (le_trans (le_max_left _ _) hg0) (norm_nonneg _) zero_le_one) (by norm_num)
  have hu0_le : ‖u 0‖ ≤ (3 * s) ^ (1 / 4 : ℝ) := by
    dsimp [u, γ]; rw [zero_mul, norm_stokesU, zero_add]
    have h2y : ‖2 * y‖ ≤ 3 * s := by
      rw [norm_mul, Complex.norm_ofNat]
      have hy_le : ‖y‖ ≤ s + 1 := by
        have h := norm_add_le (y - (s : ℂ)) (s : ℂ)
        rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hs_pos.le] at h; linarith
      linarith
    exact Real.rpow_le_rpow (norm_nonneg _) h2y (by norm_num)
  have hu0_ge1 : (1 : ℝ) ≤ ‖u 0‖ := by
    dsimp [u, γ]; rw [zero_mul, norm_stokesU]
    have h1 := hγ2y_norm 0 le_rfl; simp only [γ, Complex.ofReal_zero, zero_mul] at h1
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hT_le : ‖laxGaugeT (u 0) (m 0)‖ ≤ 8 * (3 * s) ^ (1 / 4 : ℝ) := by
    have hsq2 : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact inv_le_one_of_one_le₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    have hm1 : ‖(m 0).1‖ ≤ 2 := le_trans (le_max_left _ _) hm0_le
    have hm2 : ‖(m 0).2‖ ≤ 2 := le_trans (le_max_right _ _) hm0_le
    have h3s14 : (1 : ℝ) ≤ (3 * s) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    rw [laxGaugeT_def, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [norm_mul, norm_mul]
      have h := mul_le_mul (mul_le_mul hsq2 hu0_le (norm_nonneg _) zero_le_one)
        (le_trans (norm_add_le (m 0).1 (m 0).2) (by linarith : ‖(m 0).1‖ + ‖(m 0).2‖ ≤ 4))
        (norm_nonneg _) (by positivity)
      linarith
    · rw [norm_mul, norm_mul, norm_inv (u 0)]
      have h := mul_le_mul (mul_le_mul hsq2 (inv_le_one_of_one_le₀ hu0_ge1)
        (inv_nonneg.mpr (norm_nonneg _)) zero_le_one)
        (le_trans (norm_sub_le (m 0).1 (m 0).2) (by linarith : ‖(m 0).1‖ + ‖(m 0).2‖ ≤ 4))
        (norm_nonneg _) (by positivity)
      linarith
  have := mul_le_mul hexp_bd hT_le (norm_nonneg _) (Real.exp_pos _).le; linarith
end PosRayBounds
/-! ### 3. Positive-Axis Asymptotics for $y_1$, $y_{-1}$ and Their Derivatives -/
section PosAxisAsymp
/-- Positive-axis asymptotics of the rotated tritronquée solutions $y_1(x)$ and $y_{-1}(x)$,
their first derivatives, and $6 y_\pm(x)^2 - x$ for large real $x$. -/
theorem rotTritronquee_posAxis_asymp {R₀ : ℝ} {y₀ : ℂ → ℂ} (hR₀ : 2 ≤ R₀)
    (hy₀_pi : IsComplexPainleveIOn y₀ (tritronqueeSector R₀))
    (hy₀_conj : ∀ z ∈ tritronqueeSector R₀, y₀ (starRingEnd ℂ z) = starRingEnd ℂ (y₀ z))
    (hy₀_rem : ∀ N : ℕ, ∃ (R_N C_N : ℝ), R₀ ≤ R_N ∧ 0 < C_N ∧
      ∀ z ∈ tritronqueeSector R_N,
        ‖y₀ z - complexFormalSum (-1) N z‖ ≤ C_N * ‖z‖ ^ (-((5 * (N : ℝ) + 4) / 2))) :
    ∃ (X₀ C : ℝ), 1 ≤ X₀ ∧ 0 < C ∧
      ∀ x : ℝ, X₀ ≤ x →
        let s : ℝ := Real.sqrt (x / 6)
        ‖rotTritronquee y₀ (x : ℂ) - (s : ℂ)‖ ≤ C * x ^ (-(2 : ℝ)) ∧
        ‖rotTritronqueeConj y₀ (x : ℂ) - (s : ℂ)‖ ≤ C * x ^ (-(2 : ℝ)) ∧
        ‖deriv (rotTritronquee y₀) (x : ℂ) - ((1 / (12 * s) : ℝ) : ℂ)‖ ≤ C * x ^ (-(3 : ℝ)) ∧
        ‖deriv (rotTritronqueeConj y₀) (x : ℂ) - ((1 / (12 * s) : ℝ) : ℂ)‖ ≤
          C * x ^ (-(3 : ℝ)) ∧
        ‖6 * (rotTritronquee y₀ (x : ℂ)) ^ 2 - (x : ℂ)‖ ≤ C * x ^ (-(3 / 2 : ℝ)) ∧
        ‖6 * (rotTritronqueeConj y₀ (x : ℂ)) ^ 2 - (x : ℂ)‖ ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨R₁, C₁, hR₁_ge, hC₁_pos, hrem0⟩ := hy₀_rem 0
  have hR₁_pos : 0 < R₁ := by linarith
  obtain ⟨r₁, hr₁, hsec₁⟩ := mem_tritronqueeSector_of_abs_arg_le hR₁_pos
  let X₀ : ℝ := max 20 (max (2 * r₁ + 2) (C₁ + 1))
  let C : ℝ := 80 * C₁
  refine ⟨X₀, C, le_trans (by norm_num) (le_max_left _ _), by positivity, ?_⟩
  intro x hx
  have hx_ge20 : (20 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hx_pos : (0 : ℝ) < x := by linarith
  have hx_r1 : 2 * r₁ + 2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx_C1 : C₁ + 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  let s : ℝ := Real.sqrt (x / 6)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_ge1 : (1 : ℝ) ≤ s := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hs_sq : s ^ 2 = x / 6 := Real.sq_sqrt (by linarith)
  have hsec_sub : tritronqueeSector R₁ ⊆ tritronqueeSector R₀ := tritronqueeSector_mono hR₁_ge
  have hball_mem : ∀ ζ : ℂ, (ζ = rotOmega ∨ ζ = starRingEnd ℂ rotOmega) →
      ∀ w ∈ Metric.closedBall (ζ * (x : ℂ)) (x / 20),
        w ∈ tritronqueeSector R₁ ∧ w ∈ Complex.slitPlane := by
    intro ζ hζ w hw
    have hζ_norm : ‖ζ‖ = 1 := by
      exact hζ.elim (fun h ↦ h ▸ norm_rotOmega) (fun h ↦ h ▸ norm_conj_rotOmega)
    have hdist : ‖w - ζ * (x : ℂ)‖ ≤ x / 20 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hζx_norm : ‖ζ * (x : ℂ)‖ = x := by
      rw [norm_mul, hζ_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    have hw_norm_lo : (19 / 20) * x ≤ ‖w‖ := by
      have h1 := norm_sub_norm_le (ζ * (x : ℂ)) w; rw [norm_sub_rev, hζx_norm] at h1; linarith
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_norm_lo; linarith
    set q : ℂ := w / (ζ * (x : ℂ))
    have hζx_ne : ζ * (x : ℂ) ≠ 0 := by
      intro h0; have := congr_arg norm h0; rw [hζx_norm, norm_zero] at this; linarith
    have hq_sub : ‖q - 1‖ ≤ 1 / 20 := by
      have h1 : q - 1 = (w - ζ * (x : ℂ)) / (ζ * (x : ℂ)) := by
        dsimp [q]; rw [sub_div, div_self hζx_ne]
      rw [h1, norm_div, hζx_norm]; exact (div_le_iff₀ hx_pos).mpr (by linarith)
    have hq_re : (19 / 20 : ℝ) ≤ q.re := by
      have h := (abs_le.mp (le_trans (Complex.abs_re_le_norm (q - 1)) hq_sub)).1
      rw [Complex.sub_re, Complex.one_re] at h; linarith
    have hq_im : |q.im| ≤ 1 / 20 := by
      have h := le_trans (Complex.abs_im_le_norm (q - 1)) hq_sub
      rwa [Complex.sub_im, Complex.one_im, sub_zero] at h
    have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_re; linarith
    have hq_arg : |q.arg| ≤ Real.pi / 15 := by
      have hsin : |Real.sin q.arg| ≤ 1 / 19 := by
        rw [Complex.sin_arg, abs_div, abs_of_pos (norm_pos_iff.mpr hq_ne)]
        have hq_norm : (19 / 20 : ℝ) ≤ ‖q‖ :=
          le_trans hq_re (le_trans (le_abs_self _) (Complex.abs_re_le_norm q))
        calc |q.im| / ‖q‖ ≤ (1 / 20) / (19 / 20) :=
              div_le_div₀ (by norm_num) hq_im (by norm_num) hq_norm
          _ = 1 / 19 := by norm_num
      have hq_abs : |q.arg| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
      have hsin_eq : |Real.sin q.arg| = Real.sin |q.arg| := by
        rcases le_total 0 q.arg with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
            (by linarith [(abs_lt.mp hq_abs).2, Real.pi_pos]))]
        · have hpos : 0 ≤ Real.sin (-q.arg) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h)
              (by linarith [(abs_lt.mp hq_abs).1, Real.pi_pos])
          have hneg : Real.sin q.arg ≤ 0 := by rw [Real.sin_neg] at hpos; linarith
          rw [abs_of_nonpos h, abs_of_nonpos hneg, Real.sin_neg]
      have hsin_ge : (2 / Real.pi) * |q.arg| ≤ |Real.sin q.arg| := by
        rw [hsin_eq]; exact Real.mul_le_sin (abs_nonneg q.arg) hq_abs.le
      have h3 := mul_le_mul_of_nonneg_left (le_trans hsin_ge hsin)
        (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      have h4 : Real.pi / 2 * (2 / Real.pi * |q.arg|) = |q.arg| := by field_simp [Real.pi_ne_zero]
      linarith [Real.pi_pos]
    have hζx_arg : |(ζ * (x : ℂ)).arg| = 2 * Real.pi / 5 := by
      rcases hζ with rfl | rfl
      · have h : (rotOmega * (x : ℂ)).arg = 2 * Real.pi / 5 := by
          rw [mul_comm, Complex.arg_ofReal_mul hx_pos, rotOmega_def, Complex.arg_exp_mul_I]
          exact (toIocMod_eq_self Real.two_pi_pos).mpr
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        rw [h, abs_of_pos (by positivity)]
      · have h : (starRingEnd ℂ rotOmega * (x : ℂ)).arg = -(2 * Real.pi / 5) := by
          rw [mul_comm, Complex.arg_ofReal_mul hx_pos, conj_rotOmega, Complex.arg_exp_mul_I]
          exact (toIocMod_eq_self Real.two_pi_pos).mpr
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        rw [h, abs_neg, abs_of_pos (by positivity)]
    have hw_eq : w = (ζ * (x : ℂ)) * q := by dsimp [q]; exact (mul_div_cancel₀ w hζx_ne).symm
    have hw_arg_eq : w.arg = (ζ * (x : ℂ)).arg + q.arg := by
      have hw_polar : w = ((‖ζ * (x : ℂ)‖ * ‖q‖ : ℝ) : ℂ) *
          Complex.exp ((((ζ * (x : ℂ)).arg + q.arg : ℝ) : ℂ) * Complex.I) := by
        calc w = (ζ * (x : ℂ)) * q := hw_eq
          _ = ((‖ζ * (x : ℂ)‖ : ℂ) * Complex.exp (((ζ * (x : ℂ)).arg : ℂ) * Complex.I)) *
              ((‖q‖ : ℂ) * Complex.exp ((q.arg : ℂ) * Complex.I)) := by
              rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
          _ = ((‖ζ * (x : ℂ)‖ * ‖q‖ : ℝ) : ℂ) *
              Complex.exp ((((ζ * (x : ℂ)).arg + q.arg : ℝ) : ℂ) * Complex.I) := by
              rw [mul_mul_mul_comm, ← Complex.exp_add, ← add_mul]; push_cast; rfl
      rw [hw_polar, Complex.arg_ofReal_mul
          (mul_pos (norm_pos_iff.mpr hζx_ne) (norm_pos_iff.mpr hq_ne)), Complex.arg_exp_mul_I]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr
        ⟨by linarith [(abs_le.mp hζx_arg.le).1, (abs_le.mp hq_arg).1, Real.pi_pos],
          by linarith [(abs_le.mp hζx_arg.le).2, (abs_le.mp hq_arg).2, Real.pi_pos]⟩
    have hw_arg_le : |w.arg| ≤ 7 * Real.pi / 15 := by
      rw [hw_arg_eq]; linarith [abs_add_le (ζ * (x : ℂ)).arg q.arg]
    exact ⟨hsec₁ w (by linarith) hw_arg_le,
      mem_slitPlane_of_abs_arg_lt_pi hw_ne (lt_of_le_of_lt hw_arg_le (by linarith [Real.pi_pos]))⟩
  have hωx_mem : rotOmega * (x : ℂ) ∈ tritronqueeSector R₁ :=
    (hball_mem rotOmega (Or.inl rfl) _ (Metric.mem_closedBall_self (by positivity))).1
  have hfs_s : complexFormalSum 1 0 (x : ℂ) = (s : ℂ) := by
    rw [complexFormalSum_def, Finset.range_one, Finset.sum_singleton, complexBranchTerm_zero,
      ← Complex.ofReal_cpow hx_pos.le]
    dsimp [s]
    have h : (1 / Real.sqrt 6) * x ^ (1 / 2 : ℝ) = Real.sqrt (x / 6) := by
      rw [Real.sqrt_div hx_pos.le, Real.sqrt_eq_rpow x]; ring
    exact_mod_cast h
  have hy1_sub : ‖rotTritronquee y₀ (x : ℂ) - (s : ℂ)‖ ≤ C₁ * x ^ (-(2 : ℝ)) := by
    rw [rotTritronquee_def, ← hfs_s, ← rotOmega_sq_mul_complexFormalSum_neg 0 hx_pos, ← mul_sub,
      norm_mul, norm_pow, norm_rotOmega, one_pow, one_mul]
    have h := hrem0 (rotOmega * (x : ℂ)) hωx_mem
    have hnorm : ‖rotOmega * (x : ℂ)‖ = x := by
      rw [norm_mul, norm_rotOmega, one_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    rw [hnorm, show -((5 * ((0 : ℕ) : ℝ) + 4) / 2) = -(2 : ℝ) by norm_num] at h
    exact h
  have hy_m1_sub : ‖rotTritronqueeConj y₀ (x : ℂ) - (s : ℂ)‖ ≤ C₁ * x ^ (-(2 : ℝ)) := by
    rw [conj_rotTritronquee hy₀_conj (hsec_sub hωx_mem), ← Complex.conj_ofReal s, ← map_sub,
      Complex.norm_conj]
    exact hy1_sub
  -- Cauchy derivative bound for y₀ - complexBranchTerm (-1) 0 on closedBall (ζ * x) (x / 20)
  have hg_deriv : ∀ ζ : ℂ, (ζ = rotOmega ∨ ζ = starRingEnd ℂ rotOmega) →
      ‖deriv (fun w ↦ y₀ w - complexBranchTerm (-1) 0 w) (ζ * (x : ℂ))‖ ≤
        80 * C₁ * x ^ (-(3 : ℝ)) := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = 1 := by
      exact hζ.elim (fun h ↦ h ▸ norm_rotOmega) (fun h ↦ h ▸ norm_conj_rotOmega)
    have hdiff_ball : DiffContOnCl ℂ (fun w ↦ y₀ w - complexBranchTerm (-1) 0 w)
        (Metric.ball (ζ * (x : ℂ)) (x / 20)) := by
      refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
      · have hmem := hball_mem ζ hζ w (Metric.ball_subset_closedBall hw)
        have hy_d := (hy₀_pi.differentiableOn w (hsec_sub hmem.1)).differentiableAt
          ((isOpen_tritronqueeSector R₀).mem_nhds (hsec_sub hmem.1))
        have hb_d := (hasDerivAt_complexBranchTerm (-1) 0 hmem.2).differentiableAt
        exact (hy_d.sub hb_d).differentiableWithinAt
      · have hmem := hball_mem ζ hζ w (Metric.closure_ball_subset_closedBall hw)
        have hy_c := ((hy₀_pi.differentiableOn w (hsec_sub hmem.1)).differentiableAt
          ((isOpen_tritronqueeSector R₀).mem_nhds (hsec_sub hmem.1))).continuousAt
        have hb_c := (hasDerivAt_complexBranchTerm (-1) 0 hmem.2).continuousAt
        exact (hy_c.sub hb_c).continuousWithinAt
    have hbd_sphere : ∀ w ∈ Metric.sphere (ζ * (x : ℂ)) (x / 20),
        ‖y₀ w - complexBranchTerm (-1) 0 w‖ ≤ 4 * C₁ * x ^ (-(2 : ℝ)) := by
      intro w hw
      have hw_cl : w ∈ Metric.closedBall (ζ * (x : ℂ)) (x / 20) :=
        Metric.sphere_subset_closedBall hw
      have h1 := hrem0 w (hball_mem ζ hζ w hw_cl).1
      rw [complexFormalSum_def, Finset.range_one, Finset.sum_singleton,
        show -((5 * ((0 : ℕ) : ℝ) + 4) / 2) = -(2 : ℝ) by norm_num] at h1
      have hdist : ‖w - ζ * (x : ℂ)‖ = x / 20 := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hw
      have hζx_norm : ‖ζ * (x : ℂ)‖ = x := by
        rw [norm_mul, hζ_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
      have hw_norm : x / 2 ≤ ‖w‖ := by
        have := norm_sub_norm_le (ζ * (x : ℂ)) w
        rw [norm_sub_rev, hζx_norm, hdist] at this; linarith
      have hx2 : (x / 2) ^ (-(2 : ℝ)) = 4 * x ^ (-(2 : ℝ)) := by
        rw [Real.div_rpow hx_pos.le (by norm_num),
          show (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 by
            rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num]
        ring
      calc ‖y₀ w - complexBranchTerm (-1) 0 w‖
        _ ≤ C₁ * ‖w‖ ^ (-(2 : ℝ)) := h1
        _ ≤ C₁ * (x / 2) ^ (-(2 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) hw_norm (by norm_num)) hC₁_pos.le
        _ = 4 * C₁ * x ^ (-(2 : ℝ)) := by rw [hx2]; ring
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by positivity : (0 : ℝ) < x / 20) hdiff_ball hbd_sphere
    have hpow3 : 4 * C₁ * x ^ (-(2 : ℝ)) / (x / 20) = 80 * C₁ * x ^ (-(3 : ℝ)) := by
      have hx3 : x ^ (-(2 : ℝ)) / x = x ^ (-(3 : ℝ)) := by
        conv_lhs => rhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_sub hx_pos]; norm_num
      calc 4 * C₁ * x ^ (-(2 : ℝ)) / (x / 20)
        _ = 80 * C₁ * (x ^ (-(2 : ℝ)) / x) := by ring
        _ = 80 * C₁ * x ^ (-(3 : ℝ)) := by rw [hx3]
    rwa [hpow3] at hcauchy
  have hderiv_lead : ∀ ζ : ℂ, (ζ = rotOmega ∨ ζ = starRingEnd ℂ rotOmega) →
      ζ ^ 3 * deriv (complexBranchTerm (-1) 0) (ζ * (x : ℂ)) = ((1 / (12 * s) : ℝ) : ℂ) := by
    intro ζ hζ
    have hsp := (hball_mem ζ hζ _ (Metric.mem_closedBall_self (by positivity))).2
    rw [(hasDerivAt_complexBranchTerm (-1) 0 hsp).deriv, complexBranchCoeff_def]
    have hζ_ne : ζ ≠ 0 := by
      exact hζ.elim (fun h ↦ h ▸ rotOmega_ne_zero) (fun h ↦ by simp [h, rotOmega_ne_zero])
    have hcpow : ζ ^ 3 * (ζ * (x : ℂ)) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) =
        -((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      have hθ : ∃ θ : ℝ, ζ = Complex.exp ((θ : ℂ) * Complex.I) ∧ |θ| = 2 * Real.pi / 5 ∧
          (3 * θ - θ / 2 = Real.pi ∨ 3 * θ - θ / 2 = -Real.pi) := by
        rcases hζ with rfl | rfl
        · exact ⟨2 * Real.pi / 5, rotOmega_def, abs_of_pos (by positivity), Or.inl (by ring)⟩
        · exact ⟨-(2 * Real.pi / 5), conj_rotOmega, by rw [abs_neg, abs_of_pos (by positivity)],
            Or.inr (by ring)⟩
      obtain ⟨θ, hζ_eq, hθ_abs, hθ_pi⟩ := hθ
      have hζx_exp : ζ * (x : ℂ) = Complex.exp (((Real.log x : ℝ) : ℂ) + (θ : ℂ) * Complex.I) := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx_pos, hζ_eq, mul_comm]
      have hlog : Complex.log (ζ * (x : ℂ)) = ((Real.log x : ℝ) : ℂ) + (θ : ℂ) * Complex.I := by
        rw [hζx_exp]; apply Complex.log_exp
        · simp; linarith [(abs_le.mp hθ_abs.le).1, Real.pi_pos]
        · simp; linarith [(abs_le.mp hθ_abs.le).2, Real.pi_pos]
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hζ_ne (Complex.ofReal_ne_zero.mpr hx_pos.ne')),
        hlog, hζ_eq, ← exp_natCast_mul, ← Complex.exp_add]
      have hexp_eq : (3 : ℕ) * ((θ : ℂ) * Complex.I) +
          (((Real.log x : ℝ) : ℂ) + (θ : ℂ) * Complex.I) * ((-(1 / 2 : ℝ) : ℝ) : ℂ) =
          (((Real.log x * (-(1 / 2 : ℝ)) : ℝ) : ℂ)) +
            (((3 * θ - θ / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hexp_eq, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hx_pos]
      have hpi : Complex.exp (((3 * θ - θ / 2 : ℝ) : ℂ) * Complex.I) = -1 := by
        rcases hθ_pi with h | h
        · rw [h, Complex.exp_pi_mul_I]
        · rw [h]; push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [hpi]; ring
    have hcoeff : complexBranchCoeff (-1) 0 * ((-((5 * ((0 : ℕ) : ℝ) - 1) / 2) : ℝ) : ℂ) =
        ((-(1 / (2 * Real.sqrt 6)) : ℝ) : ℂ) := by
      rw [complexBranchCoeff_def, ODE.painleveIAlpha_zero]
      push_cast; ring
    have hre_eq : (1 / (2 * Real.sqrt 6)) * x ^ (-(1 / 2 : ℝ)) = 1 / (12 * s) := by
      have hs_eq : Real.sqrt 6 * s = x ^ (1 / 2 : ℝ) := by
        dsimp [s]
        rw [Real.sqrt_div hx_pos.le,
          mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by norm_num)).ne', Real.sqrt_eq_rpow]
      rw [Real.rpow_neg hx_pos.le, ← hs_eq]
      have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']
      nlinarith
    have hexp_eq : ((-((5 * ((0 : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
      push_cast; norm_num
    rw [← complexBranchCoeff_def, hexp_eq]
    calc ζ ^ 3 * (complexBranchCoeff (-1) 0 * ((-((5 * ((0 : ℕ) : ℝ) - 1) / 2) : ℝ) : ℂ) *
          (ζ * (x : ℂ)) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ))
      _ = (complexBranchCoeff (-1) 0 * ((-((5 * ((0 : ℕ) : ℝ) - 1) / 2) : ℝ) : ℂ)) *
          (ζ ^ 3 * (ζ * (x : ℂ)) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ)) := by ring
      _ = ((-(1 / (2 * Real.sqrt 6)) : ℝ) : ℂ) * -((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
          rw [hcoeff, hcpow]
      _ = (((1 / (2 * Real.sqrt 6)) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by push_cast; ring
      _ = ((1 / (12 * s) : ℝ) : ℂ) := by rw [hre_eq]
  have hderiv_rot : ∀ ζ : ℂ, (ζ = rotOmega ∨ ζ = starRingEnd ℂ rotOmega) →
      ‖deriv (fun z ↦ ζ ^ 2 * y₀ (ζ * z)) (x : ℂ) - ((1 / (12 * s) : ℝ) : ℂ)‖ ≤
        80 * C₁ * x ^ (-(3 : ℝ)) := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = 1 := by
      exact hζ.elim (fun h ↦ h ▸ norm_rotOmega) (fun h ↦ h ▸ norm_conj_rotOmega)
    have hmem := hball_mem ζ hζ _ (Metric.mem_closedBall_self (by positivity))
    have hy₀_d : HasDerivAt y₀ (deriv y₀ (ζ * (x : ℂ))) (ζ * (x : ℂ)) :=
      ((hy₀_pi.differentiableOn _ (hsec_sub hmem.1)).differentiableAt
        ((isOpen_tritronqueeSector R₀).mem_nhds (hsec_sub hmem.1))).hasDerivAt
    have hrot_d : HasDerivAt (fun z ↦ ζ ^ 2 * y₀ (ζ * z))
        (ζ ^ 3 * deriv y₀ (ζ * (x : ℂ))) (x : ℂ) := by
      have hc := hy₀_d.comp (x : ℂ) (by simpa using (hasDerivAt_id (x : ℂ)).const_mul ζ)
      exact (hc.const_mul (ζ ^ 2)).congr_deriv (by ring)
    have hb_d : HasDerivAt (complexBranchTerm (-1) 0)
        (deriv (complexBranchTerm (-1) 0) (ζ * (x : ℂ))) (ζ * (x : ℂ)) :=
      (hasDerivAt_complexBranchTerm (-1) 0 hmem.2).differentiableAt.hasDerivAt
    rw [hrot_d.deriv, ← hderiv_lead ζ hζ, ← mul_sub, ← (hy₀_d.sub hb_d).deriv, norm_mul,
      norm_pow, hζ_norm, one_pow, one_mul]
    exact hg_deriv ζ hζ
  have hypp_bd : ∀ y : ℂ, ‖y - (s : ℂ)‖ ≤ C₁ * x ^ (-(2 : ℝ)) →
      ‖6 * y ^ 2 - (x : ℂ)‖ ≤ 10 * C₁ * x ^ (-(3 / 2 : ℝ)) := by
    intro y hy
    have h6s2 : (6 : ℂ) * (s : ℂ) ^ 2 - (x : ℂ) = 0 := by
      have : (6 : ℝ) * s ^ 2 - x = 0 := by rw [hs_sq]; ring
      exact_mod_cast this
    rw [show 6 * y ^ 2 - (x : ℂ) = 6 * (y - (s : ℂ)) * (y + (s : ℂ)) by linear_combination h6s2,
      norm_mul, norm_mul, Complex.norm_ofNat]
    have hC1_x2 : C₁ * x ^ (-(2 : ℝ)) ≤ s := by
      rw [Real.rpow_neg hx_pos.le, Real.rpow_two]
      have h2 : C₁ * (x ^ 2)⁻¹ ≤ 1 := (mul_inv_le_iff₀ (by positivity)).mpr (by nlinarith)
      linarith
    have hys : ‖y + (s : ℂ)‖ ≤ 3 * s := by
      calc ‖y + (s : ℂ)‖ = ‖(y - (s : ℂ)) + 2 * (s : ℂ)‖ := by ring_nf
        _ ≤ ‖y - (s : ℂ)‖ + ‖2 * (s : ℂ)‖ := norm_add_le _ _
        _ ≤ C₁ * x ^ (-(2 : ℝ)) + 2 * s := by
          rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          linarith
        _ ≤ 3 * s := by linarith
    have hs_le_x12 : s ≤ x ^ (1 / 2 : ℝ) / 2 := by
      dsimp [s]; rw [Real.sqrt_div hx_pos.le, Real.sqrt_eq_rpow]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    have hpow : x ^ (-(2 : ℝ)) * x ^ (1 / 2 : ℝ) = x ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    calc 6 * ‖y - (s : ℂ)‖ * ‖y + (s : ℂ)‖
      _ ≤ 6 * (C₁ * x ^ (-(2 : ℝ))) * (3 * (x ^ (1 / 2 : ℝ) / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hy (by norm_num)) (by linarith) (norm_nonneg _)
            (by positivity)
      _ = 9 * C₁ * (x ^ (-(2 : ℝ)) * x ^ (1 / 2 : ℝ)) := by ring
      _ = 9 * C₁ * x ^ (-(3 / 2 : ℝ)) := by rw [hpow]
      _ ≤ 10 * C₁ * x ^ (-(3 / 2 : ℝ)) := by
          have : 0 ≤ C₁ * x ^ (-(3 / 2 : ℝ)) := by positivity
          linarith
  have hd1 : ‖deriv (rotTritronquee y₀) (x : ℂ) - ((1 / (12 * s) : ℝ) : ℂ)‖ ≤
      C * x ^ (-(3 : ℝ)) := by
    have h := hderiv_rot rotOmega (Or.inl rfl)
    have heq : (fun z ↦ rotOmega ^ 2 * y₀ (rotOmega * z)) = rotTritronquee y₀ := by
      funext z; exact (rotTritronquee_def y₀ z).symm
    rwa [heq] at h
  have hd2 : ‖deriv (rotTritronqueeConj y₀) (x : ℂ) - ((1 / (12 * s) : ℝ) : ℂ)‖ ≤
      C * x ^ (-(3 : ℝ)) := by
    have h := hderiv_rot (starRingEnd ℂ rotOmega) (Or.inr rfl)
    have heq : (fun z ↦ (starRingEnd ℂ rotOmega) ^ 2 * y₀ (starRingEnd ℂ rotOmega * z)) =
        rotTritronqueeConj y₀ := by
      funext z; exact (rotTritronqueeConj_def y₀ z).symm
    rwa [heq] at h
  have hC_ge1 : C₁ ≤ C := by dsimp [C]; linarith
  have hC_ge10 : 10 * C₁ ≤ C := by dsimp [C]; linarith
  exact ⟨le_trans hy1_sub (mul_le_mul_of_nonneg_right hC_ge1 (by positivity)),
    le_trans hy_m1_sub (mul_le_mul_of_nonneg_right hC_ge1 (by positivity)),
    hd1, hd2,
    le_trans (hypp_bd _ hy1_sub) (mul_le_mul_of_nonneg_right hC_ge10 (by positivity)),
    le_trans (hypp_bd _ hy_m1_sub) (mul_le_mul_of_nonneg_right hC_ge10 (by positivity))⟩

end PosAxisAsymp

/-! ### 4. Exact Stokes Multipliers and Wronskian Jump for the Tritronquée Solution -/

section WronskianJump

/-- **Exact Stokes multipliers and Wronskian jump of the tritronquée solution**:
for a conjugation-symmetric tritronquée solution $y_0$ on `tritronqueeSector R₀`, the two rotated
positive-branch solutions $y_1$ and $y_{-1}$ have constant Stokes multipliers $s_1(y_1) = -1$ and
$s_1(y_{-1}) = 0$, hence for all sufficiently large real $x$ and all $\zeta \in \mathbb{C}$,
$$\det(\psi_0[y_1](\zeta), \psi_2[y_1](\zeta))
  - \det(\psi_0[y_{-1}](\zeta), \psi_2[y_{-1}](\zeta)) = -i.$$ -/
theorem tritronquee_wronskian_jump {R₀ : ℝ} {y₀ : ℂ → ℂ} (hR₀ : 2 ≤ R₀)
    (hy₀_pi : IsComplexPainleveIOn y₀ (tritronqueeSector R₀))
    (hy₀_conj : ∀ z ∈ tritronqueeSector R₀, y₀ (starRingEnd ℂ z) = starRingEnd ℂ (y₀ z))
    (hy₀_rem : ∀ N : ℕ, ∃ (R_N C_N : ℝ), R₀ ≤ R_N ∧ 0 < C_N ∧
      ∀ z ∈ tritronqueeSector R_N,
        ‖y₀ z - complexFormalSum (-1) N z‖ ≤ C_N * ‖z‖ ^ (-((5 * (N : ℝ) + 4) / 2))) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ x : ℝ, r₀ < x →
      stokesMult 1 (x : ℂ) (rotTritronquee y₀ (x : ℂ)) (deriv (rotTritronquee y₀) (x : ℂ)) = -1 ∧
      stokesMult 1 (x : ℂ) (rotTritronqueeConj y₀ (x : ℂ))
        (deriv (rotTritronqueeConj y₀) (x : ℂ)) = 0 ∧
      ∀ ζ : ℂ,
        laxDet (stokesSolution 0 (x : ℂ) (rotTritronquee y₀ (x : ℂ))
            (deriv (rotTritronquee y₀) (x : ℂ)) ζ)
          (stokesSolution 2 (x : ℂ) (rotTritronquee y₀ (x : ℂ))
            (deriv (rotTritronquee y₀) (x : ℂ)) ζ) -
        laxDet (stokesSolution 0 (x : ℂ) (rotTritronqueeConj y₀ (x : ℂ))
            (deriv (rotTritronqueeConj y₀) (x : ℂ)) ζ)
          (stokesSolution 2 (x : ℂ) (rotTritronqueeConj y₀ (x : ℂ))
            (deriv (rotTritronqueeConj y₀) (x : ℂ)) ζ) = -Complex.I := by
  obtain ⟨r₀, hr₀, hsub⟩ := polarSubsector_subset_tritronqueeSector (by linarith : 0 < R₀) le_rfl
  let U : Set ℂ := polarSubsector r₀ 0 (7 * Real.pi / 15)
  have hopen : IsOpen U := isOpen_polarSubsector (by linarith)
  have hconn : IsPreconnected U := isPreconnected_polarSubsector (by linarith)
  have hy₀_sub : IsComplexPainleveIOn y₀ U := isComplexPainleveIOn_mono hy₀_pi hsub
  let z₀ : ℂ := ((r₀ + 1 : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ U := by
    refine ⟨by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith, ?_⟩
    have harg : z₀.arg = 0 := Complex.arg_ofReal_of_nonneg (by linarith)
    simpa [U, polarSubsector, harg] using (by positivity : 0 < 7 * Real.pi / 15)
  let S : ℤ → ℂ := fun k ↦ stokesMult k z₀ (y₀ z₀) (deriv y₀ z₀)
  have hS_const : ∀ k : ℤ, ∀ z ∈ U,
      stokesMult k z (y₀ z) (deriv y₀ z) = S k := fun k z hz ↦
    stokesMult_const_of_isComplexPainleveIOn hopen hconn hy₀_sub k hz hz₀_mem
  have hS_add5 : ∀ k : ℤ, S (k + 5) = S k := fun k ↦ stokesMult_add_five k z₀ (y₀ z₀) (deriv y₀ z₀)
  have hS_plucker : ∀ k : ℤ, S (k + 3) = S k * S (k + 1) - 1 := fun k ↦
    stokesMult_plucker k z₀ (y₀ z₀) (deriv y₀ z₀)
  have hδ_gt : 2 * Real.pi / 5 < 7 * Real.pi / 15 := by linarith [Real.pi_pos]
  have hmult_y1 : ∀ (k : ℤ) {x : ℝ}, r₀ < x →
      stokesMult k (x : ℂ) (rotTritronquee y₀ (x : ℂ)) (deriv (rotTritronquee y₀) (x : ℂ)) =
        S (k - 2) := by
    intro k x hx
    have hωx := (rotOmega_mul_mem_polarSubsector (by linarith) hδ_gt hx).1
    have hy₀_d : HasDerivAt y₀ (deriv y₀ (rotOmega * (x : ℂ))) (rotOmega * (x : ℂ)) :=
      ((hy₀_sub.differentiableOn _ hωx).differentiableAt (hopen.mem_nhds hωx)).hasDerivAt
    have hy1_d : HasDerivAt (rotTritronquee y₀)
        (rotOmega ^ 3 * deriv y₀ (rotOmega * (x : ℂ))) (x : ℂ) := by
      have heq : rotTritronquee y₀ = fun z ↦ rotOmega ^ 2 * y₀ (rotOmega * z) := by
        funext z; exact rotTritronquee_def y₀ z
      rw [heq]
      have hc := hy₀_d.comp (x : ℂ) (by simpa using (hasDerivAt_id (x : ℂ)).const_mul rotOmega)
      exact (hc.const_mul (rotOmega ^ 2)).congr_deriv (by ring)
    rw [rotTritronquee_def, hy1_d.deriv, stokesMult_rot, hS_const (k - 2) _ hωx]
  have hmult_ym1 : ∀ (k : ℤ) {x : ℝ}, r₀ < x →
      stokesMult k (x : ℂ) (rotTritronqueeConj y₀ (x : ℂ))
        (deriv (rotTritronqueeConj y₀) (x : ℂ)) = S (k + 2) := by
    intro k x hx
    have hωcx := (rotOmega_mul_mem_polarSubsector (by linarith) hδ_gt hx).2
    have hy₀_d : HasDerivAt y₀ (deriv y₀ (starRingEnd ℂ rotOmega * (x : ℂ)))
        (starRingEnd ℂ rotOmega * (x : ℂ)) :=
      ((hy₀_sub.differentiableOn _ hωcx).differentiableAt (hopen.mem_nhds hωcx)).hasDerivAt
    have hym1_d : HasDerivAt (rotTritronqueeConj y₀)
        ((starRingEnd ℂ rotOmega) ^ 3 * deriv y₀ (starRingEnd ℂ rotOmega * (x : ℂ))) (x : ℂ) := by
      have heq : rotTritronqueeConj y₀ =
          fun z ↦ (starRingEnd ℂ rotOmega) ^ 2 * y₀ (starRingEnd ℂ rotOmega * z) := by
        funext z; exact rotTritronqueeConj_def y₀ z
      rw [heq]
      have hc := hy₀_d.comp (x : ℂ)
        (by simpa using (hasDerivAt_id (x : ℂ)).const_mul (starRingEnd ℂ rotOmega))
      exact (hc.const_mul ((starRingEnd ℂ rotOmega) ^ 2)).congr_deriv (by ring)
    have hmul1 : rotOmega * (starRingEnd ℂ rotOmega * (x : ℂ)) = (x : ℂ) := by
      rw [← mul_assoc, rotOmega_mul_conj_rotOmega, one_mul]
    have hmul2 : rotOmega ^ 2 * rotTritronqueeConj y₀ (x : ℂ) =
        y₀ (starRingEnd ℂ rotOmega * (x : ℂ)) := by
      rw [rotTritronqueeConj_def, ← mul_assoc, ← mul_pow, rotOmega_mul_conj_rotOmega, one_pow,
        one_mul]
    have hmul3 : rotOmega ^ 3 * deriv (rotTritronqueeConj y₀) (x : ℂ) =
        deriv y₀ (starRingEnd ℂ rotOmega * (x : ℂ)) := by
      rw [hym1_d.deriv, ← mul_assoc, ← mul_pow, rotOmega_mul_conj_rotOmega, one_pow, one_mul]
    have hrot := stokesMult_rot (k + 2) (starRingEnd ℂ rotOmega * (x : ℂ))
      (rotTritronqueeConj y₀ (x : ℂ)) (deriv (rotTritronqueeConj y₀) (x : ℂ))
    rw [hmul2, hmul3, hmul1, show (k + 2 : ℤ) - 2 = k by ring] at hrot
    rw [← hrot, hS_const (k + 2) _ hωcx]
  obtain ⟨X₀, C, hX₀, hC_pos, hasymp⟩ := rotTritronquee_posAxis_asymp hR₀ hy₀_pi hy₀_conj hy₀_rem
  have hS_zero_aux : ∀ (F : ℝ → ℂ) (Y Yp : ℝ → ℂ),
      (∀ x > r₀, F x = stokesMult 0 (x : ℂ) (Y x) (Yp x)) →
      (∀ x ≥ X₀,
        let s : ℝ := Real.sqrt (x / 6)
        ‖Y x - (s : ℂ)‖ ≤ C * x ^ (-(2 : ℝ)) ∧
        ‖Yp x - ((1 / (12 * s) : ℝ) : ℂ)‖ ≤ C * x ^ (-(3 : ℝ)) ∧
        ‖6 * (Y x) ^ 2 - (x : ℂ)‖ ≤ C * x ^ (-(3 / 2 : ℝ))) →
      Tendsto F atTop (𝓝 0) := by
    intro F Y Yp hF hbd
    let bound : ℝ → ℝ := fun x ↦
      let s : ℝ := Real.sqrt (x / 6)
      2 * (8 * (3 * s) ^ (1 / 4 : ℝ) * Real.exp (-(s ^ (5 / 2 : ℝ)))) ^ 2
    have hbound_lim : Tendsto bound atTop (𝓝 0) := by
      have hs_top : Tendsto (fun x : ℝ ↦ Real.sqrt (x / 6)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 6))
      have hcore : Tendsto (fun s : ℝ ↦
          2 * (8 * (3 * s) ^ (1 / 4 : ℝ) * Real.exp (-(s ^ (5 / 2 : ℝ)))) ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ ↦ 128 * (3 * s) ^ (1 / 2 : ℝ) *
            Real.exp (-2 * s ^ (5 / 2 : ℝ))) atTop (𝓝 0) := by
          have hexp : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
            simpa [Real.exp_neg, div_eq_mul_inv] using
              Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          refine squeeze_zero_norm' (a := fun s : ℝ ↦ 128 * (2 * s ^ (5 / 2 : ℝ)) *
              Real.exp (-(2 * s ^ (5 / 2 : ℝ)))) ?_ ?_
          · filter_upwards [eventually_ge_atTop (4 : ℝ)] with s hs
            have hs_pos : 0 < s := by linarith
            rw [Real.norm_of_nonneg (by positivity)]
            have hcmp : (3 * s) ^ (1 / 2 : ℝ) ≤ 2 * s ^ (5 / 2 : ℝ) := by
              have h3 : (3 * s) ^ (1 / 2 : ℝ) ≤ 3 * s := by
                rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by linarith)]; nlinarith
              have hpow : s ^ (5 / 2 : ℝ) = s * s ^ (3 / 2 : ℝ) := by
                conv_lhs => rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hs_pos,
                  Real.rpow_one]
              have hs32 : (2 : ℝ) ≤ s ^ (3 / 2 : ℝ) := by
                calc (2 : ℝ) ≤ s := by linarith
                  _ = s ^ (1 : ℝ) := (Real.rpow_one s).symm
                  _ ≤ s ^ (3 / 2 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              rw [hpow]; nlinarith
            rw [show -2 * s ^ (5 / 2 : ℝ) = -(2 * s ^ (5 / 2 : ℝ)) by ring]
            nlinarith [Real.exp_pos (-(2 * s ^ (5 / 2 : ℝ)))]
          · have h2 : Tendsto (fun s : ℝ ↦ 2 * s ^ (5 / 2 : ℝ)) atTop atTop :=
              (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 2)).const_mul_atTop (by norm_num)
            simpa [mul_assoc] using (hexp.comp h2).const_mul (128 : ℝ)
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        have hpow : ((3 * s) ^ (1 / 4 : ℝ)) ^ 2 = (3 * s) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        have hexp2 : (Real.exp (-(s ^ (5 / 2 : ℝ)))) ^ 2 = Real.exp (-2 * s ^ (5 / 2 : ℝ)) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc 128 * (3 * s) ^ (1 / 2 : ℝ) * Real.exp (-2 * s ^ (5 / 2 : ℝ))
          _ = 128 * ((3 * s) ^ (1 / 4 : ℝ)) ^ 2 * (Real.exp (-(s ^ (5 / 2 : ℝ)))) ^ 2 := by
              rw [hpow, hexp2]
          _ = 2 * (8 * (3 * s) ^ (1 / 4 : ℝ) * Real.exp (-(s ^ (5 / 2 : ℝ)))) ^ 2 := by ring
      exact hcore.comp hs_top
    refine squeeze_zero_norm' ?_ hbound_lim
    let X₁ : ℝ := max (max r₀ X₀) (max (6 * ((40 : ℝ) ^ 4) ^ 2 + 1) (4 * C + 2))
    filter_upwards [eventually_gt_atTop X₁] with x hx
    have hxr₀ : r₀ < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hxX₀ : X₀ ≤ x := (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hx).le
    have hx_s : 6 * ((40 : ℝ) ^ 4) ^ 2 + 1 < x :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    have hx_C : 4 * C + 2 < x :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    have hx_pos : 0 < x := by linarith
    let s : ℝ := Real.sqrt (x / 6)
    have hs40 : (40 : ℝ) ^ 4 ≤ s := by
      dsimp [s]; rw [Real.le_sqrt (by positivity) (by linarith)]; linarith
    have hs_ge1 : (1 : ℝ) ≤ s := by norm_num at hs40; linarith
    have hb := hbd x hxX₀
    have hy1 : ‖Y x - (s : ℂ)‖ ≤ 1 := by
      refine le_trans hb.1 ?_
      rw [Real.rpow_neg hx_pos.le, Real.rpow_two, mul_inv_le_iff₀ (by positivity)]; nlinarith
    have hyp1 : ‖Yp x‖ ≤ 1 := by
      have h1 : ‖((1 / (12 * s) : ℝ) : ℂ)‖ ≤ 1 / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        linarith
      have h2 : C * x ^ (-(3 : ℝ)) ≤ 1 / 2 := by
        rw [Real.rpow_neg hx_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          mul_inv_le_iff₀ (by positivity)]
        have hx2 : 2 ≤ x ^ 2 := by nlinarith
        nlinarith
      calc ‖Yp x‖ = ‖(Yp x - ((1 / (12 * s) : ℝ) : ℂ)) + ((1 / (12 * s) : ℝ) : ℂ)‖ := by ring_nf
        _ ≤ ‖Yp x - ((1 / (12 * s) : ℝ) : ℂ)‖ + ‖((1 / (12 * s) : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 := by linarith [hb.2.1]
    have hypp1 : ‖6 * (Y x) ^ 2 - (x : ℂ)‖ ≤ 1 := by
      refine le_trans hb.2.2 ?_
      rw [Real.rpow_neg hx_pos.le, mul_inv_le_iff₀ (by positivity)]
      have hx32 : x ≤ x ^ (3 / 2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one x]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have hψ1 := norm_stokesSolution_zero_posRay_le (Or.inl rfl) hs40 hy1 hyp1 hypp1
    have hψm1 := norm_stokesSolution_zero_posRay_le (Or.inr rfl) hs40 hy1 hyp1 hypp1
    rw [hF x hxr₀, stokesMult_def, norm_mul, norm_neg, Complex.norm_I, one_mul,
      show (0 - 1 : ℤ) = -1 by norm_num, show (0 + 1 : ℤ) = 1 by norm_num]
    set u := stokesSolution (-1) (x : ℂ) (Y x) (Yp x) 0
    set v := stokesSolution 1 (x : ℂ) (Y x) (Yp x) 0
    have hdet : ‖laxDet u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
      rw [laxDet_def]
      calc ‖u.1 * v.2 - u.2 * v.1‖
        _ ≤ ‖u.1 * v.2‖ + ‖u.2 * v.1‖ := norm_sub_le _ _
        _ = ‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add
            (mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) (norm_nonneg _))
        _ = 2 * ‖u‖ * ‖v‖ := by ring
    dsimp [bound]
    set B : ℝ := 8 * (3 * s) ^ (1 / 4 : ℝ) * Real.exp (-(s ^ (5 / 2 : ℝ)))
    calc ‖laxDet u v‖ ≤ 2 * ‖u‖ * ‖v‖ := hdet
      _ ≤ 2 * B * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left hψm1 (by norm_num)) hψ1 (norm_nonneg _)
            (by positivity)
      _ = 2 * B ^ 2 := by ring
  have hS_const_zero : ∀ (c : ℂ) (Y Yp : ℝ → ℂ),
      (∀ x > r₀, stokesMult 0 (x : ℂ) (Y x) (Yp x) = c) →
      (∀ x ≥ X₀, let s : ℝ := Real.sqrt (x / 6)
        ‖Y x - (s : ℂ)‖ ≤ C * x ^ (-(2 : ℝ)) ∧
        ‖Yp x - ((1 / (12 * s) : ℝ) : ℂ)‖ ≤ C * x ^ (-(3 : ℝ)) ∧
        ‖6 * (Y x) ^ 2 - (x : ℂ)‖ ≤ C * x ^ (-(3 / 2 : ℝ))) → c = 0 := fun c Y Yp hceq hbd ↦
    tendsto_nhds_unique
      (tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop r₀] with x hx; exact (hceq x hx).symm))
      (hS_zero_aux (fun x ↦ stokesMult 0 (x : ℂ) (Y x) (Yp x)) Y Yp (fun _ _ ↦ rfl) hbd)
  have hS_m2 : S (-2) = 0 := hS_const_zero _ (fun x ↦ rotTritronquee y₀ (x : ℂ))
    (fun x ↦ deriv (rotTritronquee y₀) (x : ℂ)) (fun x hx ↦ by simpa using hmult_y1 0 hx)
    (fun x hx ↦ let h := hasymp x hx; ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩)
  have hS_2 : S 2 = 0 := hS_const_zero _ (fun x ↦ rotTritronqueeConj y₀ (x : ℂ))
    (fun x ↦ deriv (rotTritronqueeConj y₀) (x : ℂ)) (fun x hx ↦ by simpa using hmult_ym1 0 hx)
    (fun x hx ↦ let h := hasymp x hx; ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩)
  have hS_3 : S 3 = 0 := by have h := hS_add5 (-2); norm_num at h; rw [h, hS_m2]
  have hS_0 : S 0 = -1 := by
    have h1 := hS_plucker 2; have h2 := hS_add5 0
    norm_num at h1 h2; rw [← h2, h1, hS_2, hS_3]; ring
  have hS_1 : S 1 = -1 := by
    have h1 := hS_plucker 3; have h2 := hS_add5 1; norm_num at h1 h2; rw [← h2, h1, hS_3]; ring
  have hS_4 : S 4 = -1 := by
    have h1 := hS_plucker 1; norm_num at h1; rw [h1, hS_1, hS_2]; ring
  have hS_m1 : S (-1) = -1 := by have h := hS_add5 (-1); norm_num at h; rw [← h, hS_4]
  refine ⟨r₀, hr₀, fun x hx ↦ ?_⟩
  have hm1 : stokesMult 1 (x : ℂ) (rotTritronquee y₀ (x : ℂ))
      (deriv (rotTritronquee y₀) (x : ℂ)) = -1 := by
    rw [hmult_y1 1 hx, show (1 - 2 : ℤ) = -1 by norm_num, hS_m1]
  have hmm1 : stokesMult 1 (x : ℂ) (rotTritronqueeConj y₀ (x : ℂ))
      (deriv (rotTritronqueeConj y₀) (x : ℂ)) = 0 := by
    rw [hmult_ym1 1 hx, show (1 + 2 : ℤ) = 3 by norm_num, hS_3]
  refine ⟨hm1, hmm1, fun ζ ↦ ?_⟩
  have hdet : ∀ y yp : ℂ, laxDet (stokesSolution 0 (x : ℂ) y yp ζ)
      (stokesSolution 2 (x : ℂ) y yp ζ) = Complex.I * stokesMult 1 (x : ℂ) y yp := fun y yp ↦ by
    rw [laxDet_const_of_lax_ode (hasDerivAt_stokesSolution 0 _ _ _)
      (hasDerivAt_stokesSolution 2 _ _ _) ζ 0]
    simpa using laxDet_stokesSolution_skip 1 (x : ℂ) y yp
  rw [hdet, hdet, hm1, hmm1]; ring
end WronskianJump
end
end PaperLib.Analysis.PainleveI
