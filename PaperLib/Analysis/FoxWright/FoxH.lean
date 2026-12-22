module

public import PaperLib.Analysis.FoxWright.Wright
public import PaperLib.Analysis.MellinTransform.Inversion

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Single-Channel Fox $H_{1,1}^{1,0}$ Mellin–Barnes Integrals, Analyticity, and Mellin Transform

Develops the single-channel Fox $H$-function
$$H_{1,1}^{1,0}\!\left(x \,\middle|\, \genfrac{}{}{0pt}{}{(a_1, A_1)}{(b_1, B_1)}\right)
  = \frac{1}{2\pi i} \int_{c - i\infty}^{c + i\infty}
    \frac{\Gamma(b_1 + B_1 s)}{\Gamma(a_1 + A_1 s)}\, x^{-s}\,\mathrm{d}s$$
for $a_1, b_1 \in \mathbb{R}$ and $0 < A_1 < B_1$ directly from genuine Mellin–Barnes vertical
line integrals (`mellinInv` and `MeasureTheory.holomorphicMellinInv`):

1. **Mellin–Barnes symbol and contour definitions**: `Complex.foxHKernel`, `Complex.foxH1110`, and
   `Real.foxH1110`, Schwarz reflection symmetry, and affine rescaling to the normalized
   $(b_1, B_1) = (0, 1)$ channel.
2. **Sectorial Stirling decay, abscissa invariance, analyticity, and forward Mellin transform**:
   vertical exponential decay $O(\mathrm{e}^{-\theta_0 |t|})$ for every
   $\theta_0 < \frac{\pi}{2}(B_1 - A_1)$, Cauchy contour invariance across $c > -b_1 / B_1$,
   principal-branch holomorphy on `Complex.slitPlane ∩ {|arg z| < π(B₁ - A₁)/2}`, real analyticity
   on $(0, \infty)$, and forward Mellin inversion $\mathcal{M}[H_{1,1}^{1,0}](z) =
   \Gamma(b_1 + B_1 z) / \Gamma(a_1 + A_1 z)$ on $\mathrm{Re}(z) > -b_1 / B_1$.

The simple-pole residue telescope reducing `Real.foxH1110` to `Real.wright` and its power-series
specializations are proved in `PaperLib.Analysis.FoxWright.Residue`.

## Main declarations

* `Complex.foxHKernel`, `Complex.foxH1110`, `Real.foxH1110`, `Complex.foxHKernel_conj`,
  `Complex.mellinInv_foxHKernel_eq_norm`, `Complex.ofReal_foxH1110`: Mellin–Barnes Gamma-ratio
  symbol, complex and real $H_{1,1}^{1,0}$ contour integrals, Schwarz symmetry, and channel
  normalization.
* `Complex.verticalIntegrable_foxHKernel`, `Real.foxH1110_eq_mellinInv`,
  `Complex.analyticOnNhd_foxH1110`, `Complex.analyticOnNhd_foxH1110_sector`,
  `Complex.analyticOnNhd_foxH1110_slitPlane`, `Real.analyticOnNhd_foxH1110`,
  `Real.continuousOn_foxH1110`, `Real.measurable_foxH1110`, `Real.hasMellin_foxH1110`,
  `Real.mellin_foxH1110`: vertical integrability, abscissa invariance on $c > -b_1 / B_1$,
  sectorial and real analyticity, Borel measurability, and forward Mellin transform.

## References

* José Luís da Silva, Mohamed Erraoui, *Identification of the residual term in multiplicative
  self-decomposition using Fox $H$-functions*, arXiv:2507.23467 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Nat Real Topology

namespace Complex

/-! ### 1. Mellin–Barnes Kernel and Single-Channel Fox $H_{1,1}^{1,0}$ Definitions -/

/-- Mellin–Barnes Gamma-ratio symbol
$\mathcal{H}_{1,1}^{1,0}(s) = \Gamma(b_1 + B_1 s) / \Gamma(a_1 + A_1 s)$ of the single-channel Fox
$H$-function $H_{1,1}^{1,0}$. -/
def foxHKernel (a₁ A₁ b₁ B₁ : ℝ) (s : ℂ) : ℂ :=
  Complex.Gamma ((b₁ : ℂ) + (B₁ : ℂ) * s) / Complex.Gamma ((a₁ : ℂ) + (A₁ : ℂ) * s)

/-- Function-level unfolding of `Complex.foxHKernel`. -/
lemma foxHKernel_def (a₁ A₁ b₁ B₁ : ℝ) : foxHKernel a₁ A₁ b₁ B₁ = fun s ↦
    Complex.Gamma ((b₁ : ℂ) + (B₁ : ℂ) * s) / Complex.Gamma ((a₁ : ℂ) + (A₁ : ℂ) * s) := rfl

/-- Pointwise evaluation of `Complex.foxHKernel`. -/
@[simp, grind =]
lemma foxHKernel_apply (a₁ A₁ b₁ B₁ : ℝ) (s : ℂ) : foxHKernel a₁ A₁ b₁ B₁ s =
    Complex.Gamma ((b₁ : ℂ) + (B₁ : ℂ) * s) / Complex.Gamma ((a₁ : ℂ) + (A₁ : ℂ) * s) := rfl

/-- Complex single-channel Fox $H$-function $H_{1,1}^{1,0}(z \mid (a_1, A_1); (b_1, B_1))$, defined
for $0 < A_1 < B_1$ by the principal-branch vertical Mellin–Barnes contour integral
`MeasureTheory.holomorphicMellinInv (1 - b₁ / B₁) (Complex.foxHKernel a₁ A₁ b₁ B₁) z`, and `0`
outside $0 < A_1 < B_1$. -/
def foxH1110 (a₁ A₁ b₁ B₁ : ℝ) (z : ℂ) : ℂ :=
  if 0 < A₁ ∧ A₁ < B₁ then
    MeasureTheory.holomorphicMellinInv (1 - b₁ / B₁) (foxHKernel a₁ A₁ b₁ B₁) z
  else 0

/-- Definitional unfolding of `Complex.foxH1110`. -/
lemma foxH1110_def (a₁ A₁ b₁ B₁ : ℝ) (z : ℂ) : foxH1110 a₁ A₁ b₁ B₁ z =
    if 0 < A₁ ∧ A₁ < B₁ then
      MeasureTheory.holomorphicMellinInv (1 - b₁ / B₁) (foxHKernel a₁ A₁ b₁ B₁) z
    else 0 := rfl

/-- Evaluation of `Complex.foxH1110` in the convergent regime $0 < A_1 < B_1$. -/
@[simp, grind =]
theorem foxH1110_of_valid {a₁ A₁ b₁ B₁ : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁) (z : ℂ) :
    foxH1110 a₁ A₁ b₁ B₁ z =
      MeasureTheory.holomorphicMellinInv (1 - b₁ / B₁) (foxHKernel a₁ A₁ b₁ B₁) z :=
  ite_eq_left_iff.mpr fun h ↦ (h ⟨hA₁, hAB⟩).elim

/-- Outside $0 < A_1 < B_1$, `Complex.foxH1110` takes the value `0`. -/
@[simp, grind =]
theorem foxH1110_of_not_valid {a₁ A₁ b₁ B₁ : ℝ} (h : ¬ (0 < A₁ ∧ A₁ < B₁)) (z : ℂ) :
    foxH1110 a₁ A₁ b₁ B₁ z = 0 :=
  ite_eq_right_iff.mpr fun hv ↦ (h hv).elim

end Complex

namespace Real

/-- Real single-channel Fox $H$-function $H_{1,1}^{1,0}(x \mid (a_1, A_1); (b_1, B_1))$, defined
for $0 < A_1 < B_1$ and $x > 0$ as the real part of the Mellin–Barnes vertical integral
`mellinInv (1 - b₁ / B₁) (Complex.foxHKernel a₁ A₁ b₁ B₁) x`, and `0` otherwise. -/
def foxH1110 (a₁ A₁ b₁ B₁ x : ℝ) : ℝ :=
  if 0 < A₁ ∧ A₁ < B₁ ∧ 0 < x then
    (mellinInv (1 - b₁ / B₁) (Complex.foxHKernel a₁ A₁ b₁ B₁) x).re
  else 0

/-- Definitional unfolding of `Real.foxH1110`. -/
lemma foxH1110_def (a₁ A₁ b₁ B₁ x : ℝ) : foxH1110 a₁ A₁ b₁ B₁ x =
    if 0 < A₁ ∧ A₁ < B₁ ∧ 0 < x then
      (mellinInv (1 - b₁ / B₁) (Complex.foxHKernel a₁ A₁ b₁ B₁) x).re
    else 0 := rfl

/-- Evaluation of `Real.foxH1110` for $0 < A_1 < B_1$ and $x > 0$. -/
@[simp, grind =]
theorem foxH1110_of_valid {a₁ A₁ b₁ B₁ x : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁) (hx : 0 < x) :
    foxH1110 a₁ A₁ b₁ B₁ x =
      (mellinInv (1 - b₁ / B₁) (Complex.foxHKernel a₁ A₁ b₁ B₁) x).re :=
  ite_eq_left_iff.mpr fun h ↦ (h ⟨hA₁, hAB, hx⟩).elim

/-- Support vanishing of `Real.foxH1110` on $(-\infty, 0]$. -/
@[simp, grind =]
theorem foxH1110_of_nonpos (a₁ A₁ b₁ B₁ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    foxH1110 a₁ A₁ b₁ B₁ x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hx h.2.2).elim

/-- Outside $0 < A_1 < B_1$, `Real.foxH1110` vanishes identically. -/
@[simp, grind =]
theorem foxH1110_of_not_valid {a₁ A₁ b₁ B₁ : ℝ} (h : ¬ (0 < A₁ ∧ A₁ < B₁)) (x : ℝ) :
    foxH1110 a₁ A₁ b₁ B₁ x = 0 :=
  ite_eq_right_iff.mpr fun ⟨h1, h2, _⟩ ↦ (h ⟨h1, h2⟩).elim

end Real

namespace Complex

/-! ### 2. Schwarz Reflection, Reality of `mellinInv`, and Normalized `(b₁ = 0, B₁ = 1)` Channel -/

/-- Schwarz reflection symmetry $\mathcal{H}_{1,1}^{1,0}(\overline{s}) =
\overline{\mathcal{H}_{1,1}^{1,0}(s)}$ for real parameters $a_1, A_1, b_1, B_1$. -/
theorem foxHKernel_conj (a₁ A₁ b₁ B₁ : ℝ) (s : ℂ) :
    foxHKernel a₁ A₁ b₁ B₁ (starRingEnd ℂ s) = starRingEnd ℂ (foxHKernel a₁ A₁ b₁ B₁ s) := by
  rw [foxHKernel_apply, foxHKernel_apply, map_div₀, ← Complex.Gamma_conj, ← Complex.Gamma_conj]
  simp

private lemma mellinInv_conj_eq_self_of_conj_symm {F : ℂ → ℂ}
    (hF : ∀ s : ℂ, F (starRingEnd ℂ s) = starRingEnd ℂ (F s)) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    starRingEnd ℂ (mellinInv c F x) = mellinInv c F x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  let g : ℝ → ℂ := fun t ↦ (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) • F ((c : ℂ) + (t : ℂ) * I)
  have hg_neg (t : ℝ) : starRingEnd ℂ (g t) = g (-t) := by
    dsimp only [g, smul_eq_mul]
    have hs : starRingEnd ℂ ((c : ℂ) + (t : ℂ) * I) = (c : ℂ) + ((-t : ℝ) : ℂ) * I := by
      simp [mul_neg]
    have hpow : starRingEnd ℂ ((x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I))) =
        (x : ℂ) ^ (-((c : ℂ) + ((-t : ℝ) : ℂ) * I)) := by
      rw [cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hx0, ← Complex.exp_conj, map_mul,
        map_neg, hs, ← ofReal_log hx.le, conj_ofReal]
    rw [map_mul, hpow, ← hF, hs]
  rw [mellinInv, Complex.real_smul, map_mul, conj_ofReal]
  congr 1
  rw [← integral_conj, funext hg_neg, MeasureTheory.integral_neg_eq_self]

private lemma ofReal_re_mellinInv_foxHKernel (a₁ A₁ b₁ B₁ c : ℝ) {x : ℝ} (hx : 0 < x) :
    ((mellinInv c (foxHKernel a₁ A₁ b₁ B₁) x).re : ℂ) =
      mellinInv c (foxHKernel a₁ A₁ b₁ B₁) x := by
  have h := mellinInv_conj_eq_self_of_conj_symm (foxHKernel_conj a₁ A₁ b₁ B₁) c hx
  exact Complex.ext (by simp) (by simpa using (Complex.conj_eq_iff_im.mp h).symm)

/-- Affine rescaling of the vertical Mellin–Barnes contour integral (`u = B₁ * t`): for $B_1 > 0$,
$x > 0$, and any vertical abscissa $c \in \mathbb{R}$, `mellinInv c (foxHKernel a₁ A₁ b₁ B₁) x`
reduces to the normalized $(0, 1)$ channel at abscissa $b_1 + B_1 c$ and argument $x^{1 / B_1}$. -/
theorem mellinInv_foxHKernel_eq_norm (a₁ A₁ b₁ : ℝ) {B₁ : ℝ} (hB₁ : 0 < B₁) (c : ℝ)
    {x : ℝ} (hx : 0 < x) :
    mellinInv c (foxHKernel a₁ A₁ b₁ B₁) x =
      ((B₁⁻¹ * x ^ (b₁ / B₁) : ℝ) : ℂ) *
        mellinInv (b₁ + B₁ * c) (foxHKernel (a₁ - A₁ * b₁ / B₁) (A₁ / B₁) 0 1) (x ^ B₁⁻¹) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hy_pos : 0 < x ^ B₁⁻¹ := Real.rpow_pos_of_pos hx B₁⁻¹
  have hy0 : ((x ^ B₁⁻¹ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy_pos.ne'
  have hB₁_ne : (B₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hB₁.ne'
  let c' : ℝ := b₁ + B₁ * c
  let G : ℝ → ℂ := fun u ↦ ((x ^ B₁⁻¹ : ℝ) : ℂ) ^ (-((c' : ℂ) + (u : ℂ) * I)) *
    foxHKernel (a₁ - A₁ * b₁ / B₁) (A₁ / B₁) 0 1 ((c' : ℂ) + (u : ℂ) * I)
  have hterm (t : ℝ) :
      (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) • foxHKernel a₁ A₁ b₁ B₁ ((c : ℂ) + (t : ℂ) * I) =
        ((x ^ (b₁ / B₁) : ℝ) : ℂ) * G (B₁ * t) := by
    dsimp only [G, c', smul_eq_mul]
    set s : ℂ := (c : ℂ) + (t : ℂ) * I
    set s' : ℂ := ((b₁ + B₁ * c : ℝ) : ℂ) + ((B₁ * t : ℝ) : ℂ) * I
    have hs' : (b₁ : ℂ) + (B₁ : ℂ) * s = s' := by dsimp [s, s']; push_cast; ring
    have ha' : (a₁ : ℂ) + (A₁ : ℂ) * s =
        ((a₁ - A₁ * b₁ / B₁ : ℝ) : ℂ) + ((A₁ / B₁ : ℝ) : ℂ) * s' := by
      rw [← hs']; push_cast; field_simp [hB₁_ne]; ring
    have hkern : foxHKernel a₁ A₁ b₁ B₁ s = foxHKernel (a₁ - A₁ * b₁ / B₁) (A₁ / B₁) 0 1 s' := by
      rw [foxHKernel_apply, foxHKernel_apply, hs', ha']; simp
    have hpow : (x : ℂ) ^ (-s) = ((x ^ (b₁ / B₁) : ℝ) : ℂ) * ((x ^ B₁⁻¹ : ℝ) : ℂ) ^ (-s') := by
      rw [cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hy0, ← ofReal_log hx.le,
        ← ofReal_log hy_pos.le, Real.log_rpow hx, Real.rpow_def_of_pos hx, ofReal_exp,
        ← Complex.exp_add]
      congr 1; rw [← hs']; push_cast; field_simp [hB₁_ne]; ring
    rw [hpow, hkern, mul_assoc]
  rw [mellinInv, mellinInv, Complex.real_smul, Complex.real_smul]
  have hint : (∫ t : ℝ, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) •
        foxHKernel a₁ A₁ b₁ B₁ ((c : ℂ) + (t : ℂ) * I)) =
      ((x ^ (b₁ / B₁) : ℝ) : ℂ) * (((B₁⁻¹ : ℝ) : ℂ) * ∫ u : ℝ, G u) := by
    rw [integral_congr_ae (.of_forall hterm), integral_const_mul,
      Measure.integral_comp_mul_left G B₁, abs_of_pos (inv_pos.mpr hB₁), Complex.real_smul]
  rw [hint]; dsimp only [G, c', smul_eq_mul]; push_cast; ring

/-- Coercion compatibility `(Real.foxH1110 a₁ A₁ b₁ B₁ x : ℂ) = Complex.foxH1110 a₁ A₁ b₁ B₁ x` on
$(0, \infty)$ for $0 < A_1 < B_1$. -/
theorem ofReal_foxH1110 {a₁ A₁ b₁ B₁ x : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁) (hx : 0 < x) :
    (Real.foxH1110 a₁ A₁ b₁ B₁ x : ℂ) = foxH1110 a₁ A₁ b₁ B₁ (x : ℂ) := by
  rw [Real.foxH1110_of_valid hA₁ hAB hx, foxH1110_of_valid hA₁ hAB,
    MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv _ _ hx,
    ofReal_re_mellinInv_foxHKernel _ _ _ _ _ hx]

end Complex

/-! ### 3. Sectorial Stirling Decay, Abscissa Invariance, Analyticity, and Mellin Transform -/

namespace Complex

/-- Normalized single-channel symbol $\varphi_{\alpha,\mu}(s) = \Gamma(s) / \Gamma(\mu + \alpha s)$
corresponding to `(b₁, B₁) = (0, 1)`. -/
def normFoxHKernel (α μ : ℝ) (s : ℂ) : ℂ := Complex.foxHKernel μ α 0 1 s

/-- Function-level unfolding of `Complex.normFoxHKernel` in terms of `Complex.foxHKernel`. -/
lemma normFoxHKernel_def (α μ : ℝ) : normFoxHKernel α μ = Complex.foxHKernel μ α 0 1 := rfl

/-- Pointwise evaluation `Complex.normFoxHKernel α μ s = Γ(s) / Γ(μ + α s)`. -/
@[simp, grind =]
lemma normFoxHKernel_apply (α μ : ℝ) (s : ℂ) :
    normFoxHKernel α μ s = Complex.Gamma s / Complex.Gamma ((μ : ℂ) + (α : ℂ) * s) := by
  simp [normFoxHKernel, Complex.foxHKernel_apply]

private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hz
  rw [← Real.arctan_tan harg.1 harg.2, Real.tan_eq_sin_div_cos,
    ← Complex.norm_mul_sin_arg, ← Complex.norm_mul_cos_arg, mul_div_mul_left _ _ hn.ne']

private lemma im_mul_arctan_div_eq_abs (a y : ℝ) :
    y * Real.arctan (y / a) = |y| * Real.arctan (|y| / a) := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_neg hy, neg_div, Real.arctan_neg, mul_neg, neg_mul, neg_neg]

private lemma log_norm_Gamma_le_of_one_le_re {z : ℂ} (hz : 1 ≤ z.re) :
    Real.log ‖Complex.Gamma z‖ ≤
      (z.re - 1 / 2) * Real.log ‖z‖ - (Real.pi / 2) * |z.im| +
        Real.log (2 * Real.pi) / 2 + 2 := by
  have hz_pos : 0 < z.re := lt_of_lt_of_le zero_lt_one hz
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_pos
  have hrem := (Complex.abs_re_le_norm _).trans_lt
    (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hz_pos.le hz_ne)
  rw [TauCeti.stirlingRemainder_re (Or.inl hz_pos)] at hrem
  have hst := (abs_lt.mp hrem).2
  have hnorm1 : 1 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have herr : 1 / (6 * ‖z‖) ≤ 2 := div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  have hang : -z.im * z.arg - z.re ≤ -(Real.pi / 2) * |z.im| := by
    rcases eq_or_ne z.im 0 with him0 | him0
    · simp [him0]; linarith
    · have hy : 0 < |z.im| := abs_pos.mpr him0
      rw [arg_eq_arctan_of_re_pos hz_pos, neg_mul, im_mul_arctan_div_eq_abs,
        ← inv_div z.re |z.im|, Real.arctan_inv_of_pos (by positivity)]
      have hle : |z.im| * Real.arctan (z.re / |z.im|) ≤ z.re :=
        (mul_le_mul_of_nonneg_left (Real.arctan_le_self (by positivity)) hy.le).trans_eq
          (mul_div_cancel₀ _ hy.ne')
      linarith
  linarith

private lemma log_norm_Gamma_ge_of_one_le_re {z : ℂ} (hz : 1 ≤ z.re) :
    -(Real.pi / 2) * |z.im| - z.re - 2 ≤ Real.log ‖Complex.Gamma z‖ := by
  have hz_pos : 0 < z.re := lt_of_lt_of_le zero_lt_one hz
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_pos
  have hnorm1 : 1 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have harg_le : |z.arg| ≤ Real.pi / 2 :=
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_pos)).le
  have hrem := (Complex.abs_re_le_norm _).trans_lt
    (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hz_pos.le hz_ne)
  rw [TauCeti.stirlingRemainder_re (Or.inl hz_pos)] at hrem
  have hst := (abs_lt.mp hrem).1
  have herr : 1 / (6 * ‖z‖) ≤ 2 := div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  have hlog_nn : 0 ≤ (z.re - 1 / 2) * Real.log ‖z‖ :=
    mul_nonneg (by linarith) (Real.log_nonneg hnorm1)
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) / 2 :=
    div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
  have hang : z.im * z.arg ≤ (Real.pi / 2) * |z.im| :=
    (le_abs_self _).trans <| (abs_mul z.im z.arg).trans_le <| by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right harg_le (abs_nonneg _)
  linarith

private lemma mul_log_le_mul_self_add {D η x : ℝ} (hD : 0 ≤ D) (hη : 0 < η) (hx : 1 ≤ x) :
    D * Real.log x ≤ η * x + (D + 1) * |Real.log (η / (D + 1))| := by
  have hD1 : 0 < D + 1 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (η / (D + 1)) * x)
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hD1.le
  have hcancel : (D + 1) * (η / (D + 1) * x) = η * x := by field_simp [hD1.ne']
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have habs := neg_le_abs (Real.log (η / (D + 1)))
  nlinarith

/-- Iterated Gamma shift identity `Γ(w + K) = (∏_{j < K} (w + j)) * Γ(w)` avoiding non-positive
integer poles. -/
lemma gamma_add_nat_eq_prod_mul (w : ℂ) (K : ℕ) (hw : ∀ j < K, w + (j : ℂ) ≠ 0) :
    Complex.Gamma (w + (K : ℂ)) = (∏ j ∈ Finset.range K, (w + (j : ℂ))) * Complex.Gamma w := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.cast_succ, ← add_assoc,
      Complex.Gamma_add_one (w + (K : ℂ)) (hw K (Nat.lt_succ_self K)),
      ih fun j hj ↦ hw j (Nat.lt_succ_of_lt hj), Finset.prod_range_succ]; ring

/-- Uniform vertical exponential decay of `Complex.normFoxHKernel α μ` for `|t| ≥ 1` on any
compact abscissa interval `[σ₁, σ₂]`. -/
lemma exists_norm_normFoxHKernel_le_exp_of_one_le_abs {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ σ₁ σ₂ θ₀ : ℝ) (hθ : θ₀ < Real.pi * (1 - α) / 2) :
    ∃ M > 0, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖normFoxHKernel α μ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * Real.exp (-θ₀ * |t|) := by
  let K₁ : ℕ := ⌈1 - σ₁⌉₊
  let K₂ : ℕ := ⌈1 - (μ + α * σ₁)⌉₊
  let S : ℝ := max |σ₁| |σ₂|
  let Amax : ℝ := S + K₁ + 1
  let Bmax : ℝ := |μ| + α * S + K₂ + 1
  let η : ℝ := Real.pi * (1 - α) / 2 - θ₀
  have hη : 0 < η := sub_pos.mpr hθ
  let D : ℝ := Amax + K₂
  have hD : 0 ≤ D := by dsimp [D, Amax, S]; positivity
  let C_const : ℝ := Amax * Real.log (Amax + 1) + K₂ * Real.log (Bmax + 1) +
    Real.log (2 * Real.pi) / 2 + Bmax + 4 + η + (D + 1) * |Real.log (η / (D + 1))|
  refine ⟨Real.exp C_const, Real.exp_pos _, fun σ hσ t ht1 ↦ ?_⟩
  have hσ_abs : |σ| ≤ S := abs_le.mpr
    ⟨by linarith [hσ.1, neg_abs_le σ₁, le_max_left |σ₁| |σ₂|],
     by linarith [hσ.2, le_abs_self σ₂, le_max_right |σ₁| |σ₂|]⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  set v₀ : ℂ := (μ : ℂ) + (α : ℂ) * s
  set u : ℂ := s + (K₁ : ℂ)
  set v : ℂ := v₀ + (K₂ : ℂ)
  have hu_re : 1 ≤ u.re := by
    have hceil : 1 - σ₁ ≤ (K₁ : ℝ) := Nat.le_ceil _
    have hre : u.re = σ + K₁ := by simp [u, s]
    linarith [hσ.1]
  have hv_re : 1 ≤ v.re := by
    have hceil : 1 - (μ + α * σ₁) ≤ (K₂ : ℝ) := Nat.le_ceil _
    have hre : v.re = μ + α * σ + K₂ := by simp [v, v₀, s]
    linarith [mul_le_mul_of_nonneg_left hσ.1 hα0.le]
  have hs_shift : Complex.Gamma u = (∏ j ∈ Finset.range K₁, (s + (j : ℂ))) * Complex.Gamma s := by
    refine gamma_add_nat_eq_prod_mul s K₁ fun j _ h0 ↦ ?_
    have him : (s + (j : ℂ)).im = t := by simp [s]
    rw [h0, Complex.zero_im] at him; rw [← him, abs_zero] at ht1; linarith
  have hv_shift : Complex.Gamma v =
      (∏ j ∈ Finset.range K₂, (v₀ + (j : ℂ))) * Complex.Gamma v₀ := by
    refine gamma_add_nat_eq_prod_mul v₀ K₂ fun j _ h0 ↦ ?_
    have him : (v₀ + (j : ℂ)).im = α * t := by simp [v₀, s]
    rw [h0, Complex.zero_im] at him
    have ht0 : t = 0 := (mul_eq_zero.mp him.symm).resolve_left hα0.ne'
    rw [ht0, abs_zero] at ht1; linarith
  have hprod_s_ge : (1 : ℝ) ≤ ∏ j ∈ Finset.range K₁, ‖s + (j : ℂ)‖ :=
    Finset.one_le_prod₀ fun j _ ↦ ht1.trans (by simpa [s] using Complex.abs_im_le_norm (s + j))
  have hGs_le : ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma u‖ :=
    (le_mul_of_one_le_left (norm_nonneg _) hprod_s_ge).trans_eq
      (by rw [hs_shift, norm_mul, Complex.norm_prod])
  have hA_nn : 0 ≤ Amax := by dsimp [Amax, S]; positivity
  have hB_nn : 0 ≤ Bmax := by dsimp [Bmax, S]; positivity
  have hprod_v_le : ∏ j ∈ Finset.range K₂, ‖v₀ + (j : ℂ)‖ ≤ ((Bmax + 1) * (1 + |t|)) ^ K₂ := by
    have hcard : ((Bmax + 1) * (1 + |t|)) ^ K₂ =
        ∏ _j ∈ Finset.range K₂, ((Bmax + 1) * (1 + |t|)) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hcard]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_
    have hj_le : (j : ℝ) ≤ K₂ := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hre_abs : |(v₀ + (j : ℂ)).re| ≤ Bmax := by
      have hre : (v₀ + (j : ℂ)).re = μ + α * σ + j := by simp [v₀, s]
      rw [hre]
      have h1 := abs_add_le (μ + α * σ) (j : ℝ)
      have h2 := abs_add_le μ (α * σ)
      rw [abs_mul α σ, abs_of_pos hα0] at h2
      rw [Nat.abs_cast] at h1
      have h3 : α * |σ| ≤ α * S := mul_le_mul_of_nonneg_left hσ_abs hα0.le
      dsimp [Bmax]; linarith
    have him_le : |(v₀ + (j : ℂ)).im| ≤ |t| := by
      have him : (v₀ + (j : ℂ)).im = α * t := by simp [v₀, s]
      rw [him, abs_mul, abs_of_pos hα0]; nlinarith [abs_nonneg t]
    calc ‖v₀ + (j : ℂ)‖ ≤ |(v₀ + (j : ℂ)).re| + |(v₀ + (j : ℂ)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ Bmax + |t| := add_le_add hre_abs him_le
      _ ≤ (Bmax + 1) * (1 + |t|) := by nlinarith [abs_nonneg t]
  have hGv_pos : 0 < ‖Complex.Gamma v‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (lt_of_lt_of_le zero_lt_one hv_re))
  have hGu_pos : 0 < ‖Complex.Gamma u‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (lt_of_lt_of_le zero_lt_one hu_re))
  have hkern_le : ‖normFoxHKernel α μ s‖ ≤
      ((Bmax + 1) * (1 + |t|)) ^ K₂ * ‖Complex.Gamma u‖ / ‖Complex.Gamma v‖ := by
    rw [normFoxHKernel_apply, norm_div]
    by_cases hGv0 : ‖Complex.Gamma v₀‖ = 0
    · rw [hGv0, div_zero]; positivity
    · have hGv0_pos : 0 < ‖Complex.Gamma v₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hGv0)
      have hv_eq : ‖Complex.Gamma v‖ =
          (∏ j ∈ Finset.range K₂, ‖v₀ + (j : ℂ)‖) * ‖Complex.Gamma v₀‖ := by
        rw [hv_shift, norm_mul, Complex.norm_prod]
      rw [div_le_div_iff₀ hGv0_pos hGv_pos, hv_eq]
      calc ‖Complex.Gamma s‖ * ((∏ j ∈ Finset.range K₂, ‖v₀ + (j : ℂ)‖) * ‖Complex.Gamma v₀‖)
          = (∏ j ∈ Finset.range K₂, ‖v₀ + (j : ℂ)‖) * ‖Complex.Gamma s‖ * ‖Complex.Gamma v₀‖ := by
            ring
        _ ≤ ((Bmax + 1) * (1 + |t|)) ^ K₂ * ‖Complex.Gamma u‖ * ‖Complex.Gamma v₀‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hprod_v_le hGs_le (norm_nonneg _) (by positivity)) hGv0_pos.le
  have hu_norm_le : ‖u‖ ≤ (Amax + 1) * (1 + |t|) := by
    have hre : |u.re| ≤ Amax := by
      have : u.re = σ + K₁ := by simp [u, s]
      rw [this]; have h1 := abs_add_le σ (K₁ : ℝ); rw [Nat.abs_cast] at h1
      dsimp [Amax]; linarith
    have him : |u.im| = |t| := by simp [u, s]
    calc ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
      _ ≤ Amax + |t| := by linarith
      _ ≤ (Amax + 1) * (1 + |t|) := by nlinarith [abs_nonneg t]
  have hu_re_le : u.re - 1 / 2 ≤ Amax := by
    have : u.re = σ + K₁ := by simp [u, s]
    dsimp [Amax]; linarith [le_abs_self σ]
  have hv_re_le : v.re ≤ Bmax := by
    have : v.re = μ + α * σ + K₂ := by simp [v, v₀, s]
    have h2 : α * σ ≤ α * S := mul_le_mul_of_nonneg_left ((le_abs_self σ).trans hσ_abs) hα0.le
    dsimp [Bmax]; linarith [le_abs_self μ]
  have hlog_u := log_norm_Gamma_le_of_one_le_re hu_re
  have hlog_v := log_norm_Gamma_ge_of_one_le_re hv_re
  have hu_im : |u.im| = |t| := by simp [u, s]
  have hv_im : |v.im| = α * |t| := by simp [v, v₀, s, abs_mul, abs_of_pos hα0]
  rw [hu_im] at hlog_u; rw [hv_im] at hlog_v
  have hA1_pos : 0 < Amax + 1 := by dsimp [Amax, S]; positivity
  have hB1_pos : 0 < Bmax + 1 := by dsimp [Bmax, S]; positivity
  have hlog_unorm : (u.re - 1 / 2) * Real.log ‖u‖ ≤
      Amax * Real.log (Amax + 1) + Amax * Real.log (1 + |t|) := by
    have h1 : Real.log ‖u‖ ≤ Real.log ((Amax + 1) * (1 + |t|)) :=
      Real.log_le_log (norm_pos_iff.mpr fun h ↦ by simp [h] at hu_re; linarith) hu_norm_le
    have h2 : 0 ≤ Real.log ((Amax + 1) * (1 + |t|)) := Real.log_nonneg (by nlinarith [abs_nonneg t])
    calc (u.re - 1 / 2) * Real.log ‖u‖
        ≤ (u.re - 1 / 2) * Real.log ((Amax + 1) * (1 + |t|)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ Amax * Real.log ((Amax + 1) * (1 + |t|)) := mul_le_mul_of_nonneg_right hu_re_le h2
      _ = Amax * Real.log (Amax + 1) + Amax * Real.log (1 + |t|) := by
          rw [Real.log_mul hA1_pos.ne' (by positivity)]; ring
  have hlog_pow : Real.log (((Bmax + 1) * (1 + |t|)) ^ K₂) =
      (K₂ : ℝ) * Real.log (Bmax + 1) + (K₂ : ℝ) * Real.log (1 + |t|) := by
    rw [Real.log_pow, Real.log_mul hB1_pos.ne' (by positivity)]; ring
  have hD_log := mul_log_le_mul_self_add hD hη (by linarith [abs_nonneg t] : 1 ≤ 1 + |t|)
  let numExpr : ℝ := ((Bmax + 1) * (1 + |t|)) ^ K₂ * ‖Complex.Gamma u‖ / ‖Complex.Gamma v‖
  have hnum_pos : 0 < numExpr := by positivity
  have htot_log : Real.log numExpr ≤ C_const - θ₀ * |t| := by
    dsimp only [numExpr]
    rw [Real.log_div (mul_ne_zero (pow_ne_zero _ (by positivity)) hGu_pos.ne') hGv_pos.ne',
      Real.log_mul (pow_ne_zero _ (by positivity)) hGu_pos.ne', hlog_pow]
    dsimp only [C_const, D, η] at hD_log ⊢; linarith
  refine hkern_le.trans ?_
  calc numExpr = Real.exp (Real.log numExpr) := (Real.exp_log hnum_pos).symm
    _ ≤ Real.exp (C_const - θ₀ * |t|) := Real.exp_le_exp.mpr htot_log
    _ = Real.exp C_const * Real.exp (-θ₀ * |t|) := by rw [← Real.exp_add]; congr 1; ring

/-- Integrability of the two-sided exponential `t ↦ exp (-η * |t|)` on `ℝ` for `η > 0`. -/
lemma integrable_exp_neg_mul_abs_foxH {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  exact integrableOn_univ.mp (Iic_union_Ioi (a := (0 : ℝ)) ▸ h2.union h1)

/-- Continuity of `Complex.normFoxHKernel α μ` along any vertical line avoiding `-ℕ`. -/
lemma continuous_normFoxHKernel_vertical (α μ c : ℝ) (hc : ∀ m : ℕ, c ≠ -(m : ℝ)) :
    Continuous (fun t : ℝ ↦ normFoxHKernel α μ ((c : ℂ) + (t : ℂ) * Complex.I)) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hG : ContinuousAt Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I) :=
    (Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
        Complex.I_re, mul_zero, Complex.I_im, sub_self, add_zero, Complex.neg_re,
        Complex.natCast_re] at hre
      exact hc m hre).continuousAt
  have hinv : ContinuousAt (fun s ↦ (Complex.Gamma ((μ : ℂ) + (α : ℂ) * s))⁻¹)
      ((c : ℂ) + (t : ℂ) * Complex.I) :=
    (Complex.differentiable_one_div_Gamma.continuous.continuousAt).comp
      (continuousAt_const.add (continuousAt_id.const_mul _))
  have hdiv : ContinuousAt (normFoxHKernel α μ) ((c : ℂ) + (t : ℂ) * Complex.I) := by
    have : normFoxHKernel α μ = fun s ↦
        Complex.Gamma s * (Complex.Gamma ((μ : ℂ) + (α : ℂ) * s))⁻¹ := by
      ext s; rw [normFoxHKernel_apply, div_eq_mul_inv]
    rw [this]; exact hG.mul hinv
  have harg : Continuous (fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  exact ContinuousAt.comp (g := normFoxHKernel α μ)
    (f := fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I) hdiv harg.continuousAt

/-- Vertical integrability of `Complex.normFoxHKernel α μ` along any vertical line avoiding `-ℕ`
when `0 < α < 1`. -/
lemma verticalIntegrable_normFoxHKernel_of_ne {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ c : ℝ) (hc : ∀ m : ℕ, c ≠ -(m : ℝ)) :
    Complex.VerticalIntegrable (normFoxHKernel α μ) c := by
  let η : ℝ := Real.pi * (1 - α) / 4
  have hη : 0 < η := by positivity [Real.pi_pos, sub_pos.mpr hα1]
  have hθ : η < Real.pi * (1 - α) / 2 := by
    dsimp [η]; linarith [mul_pos Real.pi_pos (sub_pos.mpr hα1)]
  obtain ⟨M, _, hbd⟩ := exists_norm_normFoxHKernel_le_exp_of_one_le_abs hα0 hα1 μ c c η hθ
  have hcont := continuous_normFoxHKernel_vertical α μ c hc
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (-1 : ℝ) 1))
  let Mtot : ℝ := max M (max M₂ 1 * Real.exp η)
  refine ((integrable_exp_neg_mul_abs_foxH hη).const_mul Mtot).mono' hcont.aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rcases le_or_gt 1 |t| with ht | ht
  · exact (hbd c ⟨le_rfl, le_rfl⟩ t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hexp_le : 1 ≤ Real.exp η * Real.exp (-η * |t|) := by
      rw [← Real.exp_add, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [ht.le, hη])
    calc ‖normFoxHKernel α μ ((c : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ max M₂ 1 := (hM₂ t (abs_le.mp ht.le)).trans (le_max_left _ _)
      _ ≤ max M₂ 1 * (Real.exp η * Real.exp (-η * |t|)) :=
          le_mul_of_one_le_right (by positivity) hexp_le
      _ = (max M₂ 1 * Real.exp η) * Real.exp (-η * |t|) := by ring
      _ ≤ Mtot * Real.exp (-η * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma exists_norm_normFoxHKernel_le_exp_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) {θ₀ : ℝ} (hθ : θ₀ < Real.pi * (1 - α) / 2) :
    ∃ M > 0, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ,
      ‖normFoxHKernel α μ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * Real.exp (-θ₀ * |t|) := by
  obtain ⟨M₁, hM₁, hbd⟩ := exists_norm_normFoxHKernel_le_exp_of_one_le_abs hα0 hα1 μ σ₁ σ₂ θ₀ hθ
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ normFoxHKernel α μ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Icc σ₁ σ₂ ×ˢ Icc (-1) 1) := by
    intro p hp
    have hG : ContinuousAt Complex.Gamma ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
      (Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have := congrArg Complex.re hm; simp at this
        linarith [hp.1.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt
    have hinv : ContinuousAt (fun s ↦ (Complex.Gamma ((μ : ℂ) + (α : ℂ) * s))⁻¹)
        ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
      (Complex.differentiable_one_div_Gamma.continuous.continuousAt).comp
        (continuousAt_const.add (continuousAt_id.const_mul _))
    have hdiv : ContinuousAt (normFoxHKernel α μ) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
      have : normFoxHKernel α μ = fun s ↦
          Complex.Gamma s * (Complex.Gamma ((μ : ℂ) + (α : ℂ) * s))⁻¹ := by
        ext s; rw [normFoxHKernel_apply, div_eq_mul_inv]
      rw [this]; exact hG.mul hinv
    have harg : Continuous (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) := by fun_prop
    exact (ContinuousAt.comp (g := normFoxHKernel α μ)
      (f := fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I)
      hdiv harg.continuousAt).continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  let M : ℝ := max M₁ (max M₂ 1 * Real.exp |θ₀|)
  refine ⟨M, lt_max_of_lt_left hM₁, fun σ hσ t ↦ ?_⟩
  rcases le_or_gt 1 |t| with ht | ht
  · exact (hbd σ hσ t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hθt : 0 ≤ |θ₀| + -θ₀ * |t| := by
      have h1 : θ₀ * |t| ≤ |θ₀| * |t| := mul_le_mul_of_nonneg_right (le_abs_self θ₀) (abs_nonneg t)
      have h2 : |θ₀| * |t| ≤ |θ₀| * 1 := mul_le_mul_of_nonneg_left ht.le (abs_nonneg θ₀)
      linarith
    have hexp_le : 1 ≤ Real.exp |θ₀| * Real.exp (-θ₀ * |t|) := by
      rw [← Real.exp_add, ← Real.exp_zero]; exact Real.exp_le_exp.mpr hθt
    calc ‖normFoxHKernel α μ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ max M₂ 1 := (hM₂ (σ, t) ⟨hσ, abs_le.mp ht.le⟩).trans (le_max_left _ _)
      _ ≤ max M₂ 1 * (Real.exp |θ₀| * Real.exp (-θ₀ * |t|)) :=
          le_mul_of_one_le_right (by positivity) hexp_le
      _ = (max M₂ 1 * Real.exp |θ₀|) * Real.exp (-θ₀ * |t|) := by ring
      _ ≤ M * Real.exp (-θ₀ * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma exists_norm_foxHKernel_le_exp {a₁ A₁ b₁ B₁ : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁)
    {c₁ c₂ : ℝ} (hc₁ : -b₁ / B₁ < c₁) (_hc₁₂ : c₁ ≤ c₂) {θ₀ : ℝ}
    (hθ : θ₀ < Real.pi * (B₁ - A₁) / 2) :
    ∃ M > 0, ∀ c ∈ Icc c₁ c₂, ∀ t : ℝ,
      ‖Complex.foxHKernel a₁ A₁ b₁ B₁ ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-θ₀ * |t|) := by
  let α : ℝ := A₁ / B₁
  let μ : ℝ := a₁ - A₁ * b₁ / B₁
  have hB₁ : 0 < B₁ := hA₁.trans hAB
  have hα0 : 0 < α := div_pos hA₁ hB₁
  have hα1 : α < 1 := (div_lt_one hB₁).mpr hAB
  have hσ₁ : 0 < b₁ + B₁ * c₁ := by have h1 := (div_lt_iff₀ hB₁).mp hc₁; linarith
  have hσ₁₂ : b₁ + B₁ * c₁ ≤ b₁ + B₁ * c₂ := by gcongr
  have hθ' : θ₀ / B₁ < Real.pi * (1 - α) / 2 := by
    have heq : Real.pi * (1 - α) / 2 = (Real.pi * (B₁ - A₁) / 2) / B₁ := by
      dsimp [α]; field_simp [hB₁.ne']
    rw [heq]; exact div_lt_div_of_pos_right hθ hB₁
  obtain ⟨M, hM, hbd⟩ := exists_norm_normFoxHKernel_le_exp_of_pos hα0 hα1 μ hσ₁ hθ'
  refine ⟨M, hM, fun c hc t ↦ ?_⟩
  have hkern : Complex.foxHKernel a₁ A₁ b₁ B₁ ((c : ℂ) + (t : ℂ) * Complex.I) =
      normFoxHKernel α μ (((b₁ + B₁ * c : ℝ) : ℂ) + ((B₁ * t : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.foxHKernel_apply, normFoxHKernel_apply]
    have h1 : (b₁ : ℂ) + (B₁ : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) =
        ((b₁ + B₁ * c : ℝ) : ℂ) + ((B₁ * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : (a₁ : ℂ) + (A₁ : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) =
        (μ : ℂ) + (α : ℂ) * (((b₁ + B₁ * c : ℝ) : ℂ) + ((B₁ * t : ℝ) : ℂ) * Complex.I) := by
      dsimp [α, μ]; push_cast; field_simp [hB₁.ne']; ring
    rw [h1, h2]
  rw [hkern]
  have hσ_mem : b₁ + B₁ * c ∈ Icc (b₁ + B₁ * c₁) (b₁ + B₁ * c₂) :=
    ⟨by gcongr; exact hc.1, by gcongr; exact hc.2⟩
  refine (hbd _ hσ_mem (B₁ * t)).trans_eq ?_
  rw [abs_mul, abs_of_pos hB₁]; congr 2; field_simp [hB₁.ne']

private lemma differentiableOn_foxHKernel {a₁ A₁ b₁ B₁ : ℝ} (hB₁ : 0 < B₁) :
    DifferentiableOn ℂ (Complex.foxHKernel a₁ A₁ b₁ B₁) {s : ℂ | -b₁ / B₁ < s.re} := by
  intro s hs
  have hre : 0 < ((b₁ : ℂ) + (B₁ : ℂ) * s).re := by
    have h1 : -b₁ / B₁ < s.re := by simpa using hs
    have h2 : -b₁ < s.re * B₁ := (div_lt_iff₀ hB₁).mp h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    linarith
  have hG : DifferentiableAt ℂ (fun w ↦ Complex.Gamma ((b₁ : ℂ) + (B₁ : ℂ) * w)) s :=
    (Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have hre_m := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at hre_m
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith).comp s (differentiableAt_const _ |>.add (differentiableAt_id.const_mul _))
  have hinv : DifferentiableAt ℂ (fun w ↦ (Complex.Gamma ((a₁ : ℂ) + (A₁ : ℂ) * w))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma _).comp s
      (differentiableAt_const _ |>.add (differentiableAt_id.const_mul _))
  have heq : Complex.foxHKernel a₁ A₁ b₁ B₁ = fun w ↦
      Complex.Gamma ((b₁ : ℂ) + (B₁ : ℂ) * w) * (Complex.Gamma ((a₁ : ℂ) + (A₁ : ℂ) * w))⁻¹ := by
    ext w; rw [Complex.foxHKernel_apply, div_eq_mul_inv]
  rw [heq]; exact (hG.mul hinv).differentiableWithinAt

/-- Vertical integrability of `Complex.foxHKernel a₁ A₁ b₁ B₁` along every abscissa $c > -b_1 / B_1$
for $0 < A_1 < B_1$. -/
theorem verticalIntegrable_foxHKernel {a₁ A₁ b₁ B₁ c : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁)
    (hc : -b₁ / B₁ < c) :
    Complex.VerticalIntegrable (foxHKernel a₁ A₁ b₁ B₁) c := by
  have hB₁ : 0 < B₁ := hA₁.trans hAB
  let η : ℝ := Real.pi * (B₁ - A₁) / 4
  have hη : 0 < η := div_pos (mul_pos Real.pi_pos (sub_pos.mpr hAB)) (by norm_num)
  have hθ : η < Real.pi * (B₁ - A₁) / 2 := by
    dsimp [η]; linarith [mul_pos Real.pi_pos (sub_pos.mpr hAB)]
  obtain ⟨M, _, hbd⟩ := exists_norm_foxHKernel_le_exp hA₁ hAB hc le_rfl hθ
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ foxHKernel a₁ A₁ b₁ B₁ ((c : ℂ) + (t : ℂ) * I)) volume :=
    ((differentiableOn_foxHKernel hB₁).continuousOn.comp_continuous (by fun_prop)
      fun t ↦ by simpa using hc).aestronglyMeasurable
  exact ((integrable_exp_neg_mul_abs_foxH hη).const_mul M).mono' hmeas
    (.of_forall fun t ↦ hbd c ⟨le_rfl, le_rfl⟩ t)

end Complex

namespace Real

/-- Abscissa invariance of `Real.foxH1110`: for $0 < A_1 < B_1$, every vertical abscissa
$c > -b_1 / B_1$, and $x > 0$, `(Real.foxH1110 a₁ A₁ b₁ B₁ x : ℂ) =
mellinInv c (Complex.foxHKernel a₁ A₁ b₁ B₁) x`. -/
theorem foxH1110_eq_mellinInv {a₁ A₁ b₁ B₁ c x : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁)
    (hc : -b₁ / B₁ < c) (hx : 0 < x) :
    (foxH1110 a₁ A₁ b₁ B₁ x : ℂ) = mellinInv c (Complex.foxHKernel a₁ A₁ b₁ B₁) x := by
  have hB₁ : 0 < B₁ := hA₁.trans hAB
  have hc0 : -b₁ / B₁ < 1 - b₁ / B₁ := by
    rw [neg_div]; linarith [zero_lt_one (α := ℝ)]
  have hη : 0 < Real.pi * (B₁ - A₁) / 4 := by positivity [Real.pi_pos, sub_pos.mpr hAB]
  have hθ : Real.pi * (B₁ - A₁) / 4 < Real.pi * (B₁ - A₁) / 2 := by
    linarith [mul_pos Real.pi_pos (sub_pos.mpr hAB)]
  have hstrip : mellinInv (1 - b₁ / B₁) (Complex.foxHKernel a₁ A₁ b₁ B₁) x =
      mellinInv c (Complex.foxHKernel a₁ A₁ b₁ B₁) x := by
    refine MeasureTheory.mellinInv_eq_of_differentiableOn_strip (a := -b₁ / B₁)
      (b := max (1 - b₁ / B₁) c + 1)
      ⟨hc0, by linarith [le_max_left (1 - b₁ / B₁) c]⟩
      ⟨hc, by linarith [le_max_right (1 - b₁ / B₁) c]⟩ hx
      ((Complex.differentiableOn_foxHKernel hB₁).mono fun s hs ↦ hs.1)
      (Complex.verticalIntegrable_foxHKernel hA₁ hAB hc0)
      (Complex.verticalIntegrable_foxHKernel hA₁ hAB hc) fun ε hε ↦ ?_
    obtain ⟨M, _, hbd⟩ := Complex.exists_norm_foxHKernel_le_exp hA₁ hAB (lt_min hc0 hc)
      (min_le_max : min (1 - b₁ / B₁) c ≤ max (1 - b₁ / B₁) c)
      (θ₀ := Real.pi * (B₁ - A₁) / 4) hθ
    have hlim : Tendsto (fun t : ℝ ↦ M * Real.exp (-(Real.pi * (B₁ - A₁) / 4) * t))
        atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))).const_mul M
      simpa using h
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨max T₀ 0, fun t ht σ hσ ↦ ?_⟩
    have hdist := hT₀ |t| ((le_max_left T₀ 0).trans ht)
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hdist
    exact (hbd σ hσ t).trans hdist.le
  rw [foxH1110_of_valid hA₁ hAB hx, Complex.ofReal_re_mellinInv_foxHKernel _ _ _ _ _ hx, hstrip]

end Real

namespace Complex

/-- Sectorial complex analyticity of `Complex.foxH1110 a₁ A₁ b₁ B₁` on
`{z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀}` for every
$0 < \theta_0 < \frac{\pi}{2}(B_1 - A_1)$ (when $0 < A_1 < B_1$). -/
theorem analyticOnNhd_foxH1110_sector {a₁ A₁ b₁ B₁ θ₀ : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁)
    (hθ : θ₀ < Real.pi * (B₁ - A₁) / 2) :
    AnalyticOnNhd ℂ (foxH1110 a₁ A₁ b₁ B₁)
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀} := by
  have hB₁ : 0 < B₁ := hA₁.trans hAB
  have hc0 : -b₁ / B₁ < 1 - b₁ / B₁ := by
    rw [neg_div]; linarith [zero_lt_one (α := ℝ)]
  obtain ⟨M, _, hbd⟩ := exists_norm_foxHKernel_le_exp hA₁ hAB hc0 le_rfl hθ
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ foxHKernel a₁ A₁ b₁ B₁ (((1 - b₁ / B₁ : ℝ) : ℂ) + (t : ℂ) * I)) volume :=
    ((differentiableOn_foxHKernel hB₁).continuousOn.comp_continuous (by fun_prop)
      fun t ↦ by simpa using hc0).aestronglyMeasurable
  have ha := MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay hmeas
    fun t ↦ hbd (1 - b₁ / B₁) ⟨le_rfl, le_rfl⟩ t
  exact fun z hz ↦ (ha z hz).congr
    (Filter.Eventually.of_forall fun w ↦ (foxH1110_of_valid hA₁ hAB w).symm)

/-- Maximal principal-branch sectorial analyticity of `Complex.foxH1110 a₁ A₁ b₁ B₁` on
`{z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < Real.pi * (B₁ - A₁) / 2}`. -/
theorem analyticOnNhd_foxH1110_slitPlane {a₁ A₁ b₁ B₁ : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁) :
    AnalyticOnNhd ℂ (foxH1110 a₁ A₁ b₁ B₁)
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < Real.pi * (B₁ - A₁) / 2} := by
  intro z ⟨hz_slit, harg⟩
  obtain ⟨θ₀, hθ₁, hθ₂⟩ := exists_between harg
  exact analyticOnNhd_foxH1110_sector hA₁ hAB hθ₂ z ⟨hz_slit, hθ₁⟩

/-- Sectorial complex analyticity of `Complex.foxH1110 a₁ A₁ b₁ B₁` on the punctured sector
`{z : ℂ | z ≠ 0 ∧ |z.arg| < min (Real.pi * (B₁ - A₁) / 2) Real.pi}`. -/
theorem analyticOnNhd_foxH1110 {a₁ A₁ b₁ B₁ : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁) :
    AnalyticOnNhd ℂ (foxH1110 a₁ A₁ b₁ B₁)
      {z : ℂ | z ≠ 0 ∧ |z.arg| < min (Real.pi * (B₁ - A₁) / 2) Real.pi} := by
  intro z ⟨hz0, harg⟩
  have hpi : |z.arg| < Real.pi := harg.trans_le (min_le_right _ _)
  have hz_slit : z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr ⟨((le_abs_self z.arg).trans_lt hpi).ne, hz0⟩
  exact analyticOnNhd_foxH1110_slitPlane hA₁ hAB z ⟨hz_slit, harg.trans_le (min_le_left _ _)⟩

end Complex

namespace Real

/-- Real analyticity of `Real.foxH1110 a₁ A₁ b₁ B₁` on $(0, \infty)$ for $0 < A_1 < B_1$. -/
theorem analyticOnNhd_foxH1110 {a₁ A₁ b₁ B₁ : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁) :
    AnalyticOnNhd ℝ (foxH1110 a₁ A₁ b₁ B₁) (Ioi 0) := by
  have hc : AnalyticOnNhd ℝ (fun x : ℝ ↦ (foxH1110 a₁ A₁ b₁ B₁ x : ℂ)) (Ioi 0) :=
    MeasureTheory.analyticOnNhd_real_of_analyticOnNhd_complex
      (Complex.analyticOnNhd_foxH1110 hA₁ hAB)
      (fun x hx ↦ ⟨Complex.ofReal_ne_zero.mpr hx.ne', by
        rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]
        exact lt_min (by positivity [Real.pi_pos, sub_pos.mpr hAB]) Real.pi_pos⟩)
      fun x hx ↦ Complex.ofReal_foxH1110 hA₁ hAB hx
  exact fun x hx ↦ (Complex.reCLM.analyticAt _).comp (hc x hx)

/-- Continuity of `Real.foxH1110 a₁ A₁ b₁ B₁` on $(0, \infty)$ for $0 < A_1 < B_1$. -/
theorem continuousOn_foxH1110 {a₁ A₁ b₁ B₁ : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁) :
    ContinuousOn (foxH1110 a₁ A₁ b₁ B₁) (Ioi 0) :=
  (analyticOnNhd_foxH1110 hA₁ hAB).continuousOn

/-- Borel measurability of `Real.foxH1110 a₁ A₁ b₁ B₁` on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_foxH1110 (a₁ A₁ b₁ B₁ : ℝ) : Measurable (foxH1110 a₁ A₁ b₁ B₁) := by
  by_cases hvalid : 0 < A₁ ∧ A₁ < B₁
  · have hcont : ContinuousOn (foxH1110 a₁ A₁ b₁ B₁) (Ioi 0) :=
      continuousOn_foxH1110 hvalid.1 hvalid.2
    have hpiece : foxH1110 a₁ A₁ b₁ B₁ = Set.piecewise (Ioi 0) (foxH1110 a₁ A₁ b₁ B₁) 0 := by
      ext x; by_cases hx : 0 < x
      · simp [Set.piecewise, hx]
      · simp [Set.piecewise, hx, foxH1110_of_nonpos a₁ A₁ b₁ B₁ (not_lt.mp hx)]
    rw [hpiece]
    exact ContinuousOn.measurable_piecewise hcont continuous_zero.continuousOn measurableSet_Ioi
  · have hfun : foxH1110 a₁ A₁ b₁ B₁ = 0 := funext (foxH1110_of_not_valid hvalid)
    rw [hfun]; exact measurable_zero

/-- Forward Mellin transform of `Real.foxH1110` on the right half-plane
$\mathrm{Re}(z) > -b_1 / B_1$: for $0 < A_1 < B_1$,
$\mathcal{M}[H_{1,1}^{1,0}](z) = \Gamma(b_1 + B_1 z) / \Gamma(a_1 + A_1 z)$ with convergent
Mellin integral. -/
theorem hasMellin_foxH1110 {a₁ A₁ b₁ B₁ : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁) {z : ℂ}
    (hz : -b₁ / B₁ < z.re) :
    HasMellin (fun x : ℝ ↦ (foxH1110 a₁ A₁ b₁ B₁ x : ℂ)) z
      (Complex.foxHKernel a₁ A₁ b₁ B₁ z) := by
  have hB₁ : 0 < B₁ := hA₁.trans hAB
  let a : ℝ := -b₁ / B₁
  let b : ℝ := max (1 - b₁ / B₁) z.re + 1
  have hc0 : 1 - b₁ / B₁ ∈ Ioo a b :=
    ⟨by dsimp [a]; rw [neg_div]; linarith [zero_lt_one (α := ℝ)],
     by dsimp [b]; linarith [le_max_left (1 - b₁ / B₁) z.re]⟩
  have hm := MeasureTheory.hasMellin_mellinInv_of_strip hc0 hz
    (by dsimp [b]; linarith [le_max_right (1 - b₁ / B₁) z.re])
    ((Complex.differentiableOn_foxHKernel (a₁ := a₁) (A₁ := A₁) (b₁ := b₁) hB₁).mono
      fun s hs ↦ hs.1)
    (fun σ hσ ↦ Complex.verticalIntegrable_foxHKernel hA₁ hAB hσ.1)
    fun σ₁ σ₂ hσ₁ hσ₂ ε hε ↦ by
      rcases le_or_gt σ₁ σ₂ with hle | hlt
      · have hη : 0 < Real.pi * (B₁ - A₁) / 4 := by positivity [Real.pi_pos, sub_pos.mpr hAB]
        have hθ : Real.pi * (B₁ - A₁) / 4 < Real.pi * (B₁ - A₁) / 2 := by
          linarith [mul_pos Real.pi_pos (sub_pos.mpr hAB)]
        obtain ⟨M, _, hbd⟩ := Complex.exists_norm_foxHKernel_le_exp hA₁ hAB hσ₁ hle
          (θ₀ := Real.pi * (B₁ - A₁) / 4) hθ
        have hlim : Tendsto (fun t : ℝ ↦ M * Real.exp (-(Real.pi * (B₁ - A₁) / 4) * t))
            atTop (𝓝 0) := by
          have h := (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))).const_mul M
          simpa using h
        obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
        refine ⟨max T₀ 0, fun t ht σ hσ ↦ ?_⟩
        have hdist := hT₀ |t| ((le_max_left T₀ 0).trans ht)
        rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hdist
        exact (hbd σ hσ t).trans hdist.le
      · exact ⟨0, fun _ _ σ hσ ↦ (hlt.not_ge (hσ.1.trans hσ.2)).elim⟩
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      mellinInv (1 - b₁ / B₁) (Complex.foxHKernel a₁ A₁ b₁ B₁) x =
        (foxH1110 a₁ A₁ b₁ B₁ x : ℂ) := fun x hx ↦ by
    rw [Complex.ofReal_foxH1110 hA₁ hAB hx, Complex.foxH1110_of_valid hA₁ hAB,
      MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv _ _ hx]
  refine ⟨hm.1.congr_fun (fun x hx ↦ congr_arg _ (hcongr x hx)) measurableSet_Ioi, ?_⟩
  rw [← hm.2, mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ congr_arg _ (hcongr x hx).symm

/-- Mellin transform identity $\mathcal{M}[H_{1,1}^{1,0}](z) =
\Gamma(b_1 + B_1 z) / \Gamma(a_1 + A_1 z)$ on $\mathrm{Re}(z) > -b_1 / B_1$. -/
theorem mellin_foxH1110 {a₁ A₁ b₁ B₁ : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁) {z : ℂ}
    (hz : -b₁ / B₁ < z.re) :
    mellin (fun x : ℝ ↦ (foxH1110 a₁ A₁ b₁ B₁ x : ℂ)) z =
      Complex.Gamma ((b₁ : ℂ) + (B₁ : ℂ) * z) / Complex.Gamma ((a₁ : ℂ) + (A₁ : ℂ) * z) :=
  (hasMellin_foxH1110 hA₁ hAB hz).2

end Real
