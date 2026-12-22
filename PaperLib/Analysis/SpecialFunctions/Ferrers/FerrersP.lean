module

public import PaperLib.Analysis.SpecialFunctions.Ferrers.CutHypergeometric

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Ferrers Functions of the First Kind on the Doubly-Slit Plane

This module develops the foundational complex and real analytic theory of the Ferrers function of
the first kind $\mathsf{P}_\nu^\mu(x)$ on the doubly-slit complex plane
$\mathbb{C} \setminus ((-\infty, -1] \cup [1, \infty))$ (`PaperLib.Complex.ferrersDomain`):

$$\mathsf{P}_\nu^\mu(x) = \left(\frac{1 + x}{1 - x}\right)^{\mu / 2}
  \mathbf{F}_{\mathrm{cut}}\!\left(\nu + 1, -\nu;\, 1 - \mu;\, \frac{1 - x}{2}\right),$$

where $\mathbf{F}_{\mathrm{cut}}$ is the cut-plane analytic continuation of Olver's regularized
Gaussian hypergeometric function (`PaperLib.Complex.regularizedGaussHGFunCut`).

## Main declarations

* `PaperLib.Complex.ferrersDomain`, `PaperLib.Complex.mem_ferrersDomain_iff`,
  `PaperLib.Complex.mem_ferrersDomain_iff_notMem`, `PaperLib.Complex.isOpen_ferrersDomain`,
  `PaperLib.Complex.starConvex_ferrersDomain`, `PaperLib.Complex.isConnected_ferrersDomain`,
  `PaperLib.Complex.one_sub_sq_mem_slitPlane`, `PaperLib.Complex.one_sub_div_two_mem_cutPlane`,
  `PaperLib.Complex.cos_mem_ferrersDomain`: geometry and topology of the doubly-slit complex plane
  $\mathbb{C} \setminus ((-\infty, -1] \cup [1, \infty))$.
* `PaperLib.Complex.ferrersU`, `PaperLib.Complex.ferrersV`,
  `PaperLib.Complex.ferrersU_mul_ferrersV`,
  `PaperLib.Complex.ferrersU_div_ferrersV_mem_cutPlane`,
  `PaperLib.Complex.ferrersV_div_ferrersU_mem_cutPlane`,
  `PaperLib.Complex.ferrersU_cos`, `PaperLib.Complex.ferrersV_cos`: auxiliary radicals
  $x \pm i(1 - x^2)^{1/2}$ on `PaperLib.Complex.ferrersDomain` and their trigonometric
  specializations $e^{\pm i\theta}$ at $x = \cos\theta$.
* `PaperLib.Complex.regularizedGaussHGFunCut_half_of_add_eq_one`,
  `PaperLib.Complex.regularizedGaussHGFunCut_neg_one_of_sub_eq_one_mul`,
  `PaperLib.Complex.regularizedGaussHGFunCut_neg_one_of_sub_eq_one`: Gauss's second summation
  theorem at $z = 1 / 2$ and Kummer's summation theorem at $z = -1$.
* `PaperLib.Complex.ferrersP`, `PaperLib.Real.ferrersP`, `PaperLib.Complex.ferrersP_def`,
  `PaperLib.Real.ferrersP_def`, `PaperLib.Complex.ferrersP_zero_zero`,
  `PaperLib.Complex.ferrersP_zero_left`, `PaperLib.Complex.ferrersP_zero_right`,
  `PaperLib.Complex.ferrersP_at_zero`: Ferrers function of the first kind and special values.
* `PaperLib.Complex.analyticOnNhd_ferrersP`, `PaperLib.Complex.analyticOnNhd_ferrersP_nu`,
  `PaperLib.Complex.analyticOnNhd_ferrersP_mu`, `PaperLib.Complex.ferrersP_ode`: complex analyticity
  in $x$ on `PaperLib.Complex.ferrersDomain`, parameter entirety in $\nu$ and $\mu$, and the
  associated Legendre differential equation.

## References

* F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark (eds.),
  *NIST Handbook of Mathematical Functions*, Cambridge University Press, 2010, §14.3, §15.4.
* F. W. J. Olver and J. M. Smith, "Associated Legendre functions on the cut",
  *J. Comput. Phys.* 51 (1983), no. 3, 502–518.
* Hans Volkmer, *Fourier series representation of Ferrers function P*, arXiv:2109.00156 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Nat Real Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### 1. The Doubly-Slit Complex Plane `ℂ \ ((-∞, -1] ∪ [1, ∞))` -/

/-- The doubly-slit complex plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`, consisting of all `x : ℂ` for which
both `1 + x` and `1 - x` lie in `Complex.slitPlane = ℂ \ (-∞, 0]`. -/
def ferrersDomain : Set ℂ := {x : ℂ | 1 + x ∈ slitPlane ∧ 1 - x ∈ slitPlane}

/-- Definitional unfolding of `PaperLib.Complex.ferrersDomain`. -/
lemma ferrersDomain_def :
    ferrersDomain = {x : ℂ | 1 + x ∈ slitPlane ∧ 1 - x ∈ slitPlane} := by rfl

/-- Membership in `PaperLib.Complex.ferrersDomain` holds iff both `1 + x` and `1 - x` lie in
`Complex.slitPlane`. -/
@[simp, grind =]
theorem mem_ferrersDomain_iff {x : ℂ} :
    x ∈ ferrersDomain ↔ 1 + x ∈ slitPlane ∧ 1 - x ∈ slitPlane := by rfl

/-- Characterization of `PaperLib.Complex.ferrersDomain` as the complement of
`(-∞, -1] ∪ [1, ∞)` in `ℂ`. -/
theorem mem_ferrersDomain_iff_notMem {x : ℂ} :
    x ∈ ferrersDomain ↔
      x ∉ _root_.Complex.ofReal '' Set.Iic (-1 : ℝ) ∧
        x ∉ _root_.Complex.ofReal '' Set.Ici (1 : ℝ) := by
  rw [mem_ferrersDomain_iff, mem_slitPlane_iff, mem_slitPlane_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨r, hr, rfl⟩
      simp only [ofReal_re, ofReal_im, add_re, one_re, add_im, one_im, zero_add] at h1
      rcases h1 with hre | him
      · linarith [Set.mem_Iic.mp hr]
      · exact him rfl
    · rintro ⟨r, hr, rfl⟩
      simp only [ofReal_re, ofReal_im, sub_re, one_re, sub_im, one_im, sub_zero] at h2
      rcases h2 with hre | him
      · linarith [Set.mem_Ici.mp hr]
      · exact him rfl
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_cases him : (1 + x).im = 0
      · left
        have hxim : x.im = 0 := by simpa using him
        by_contra hre
        simp only [add_re, one_re, not_lt] at hre
        exact h1 ⟨x.re, Set.mem_Iic.mpr (by linarith), _root_.Complex.ext rfl (by simp [hxim])⟩
      · exact Or.inr him
    · by_cases him : (1 - x).im = 0
      · left
        have hxim : x.im = 0 := by simpa using him
        by_contra hre
        simp only [sub_re, one_re, not_lt] at hre
        exact h2 ⟨x.re, Set.mem_Ici.mpr (by linarith), _root_.Complex.ext rfl (by simp [hxim])⟩
      · exact Or.inr him

/-- The doubly-slit complex plane `PaperLib.Complex.ferrersDomain` is open in `ℂ`. -/
theorem isOpen_ferrersDomain : IsOpen ferrersDomain :=
  (isOpen_slitPlane.preimage (continuous_const.add continuous_id)).inter
    (isOpen_slitPlane.preimage (continuous_const.sub continuous_id))

/-- The origin `0` lies in `PaperLib.Complex.ferrersDomain`. -/
theorem zero_mem_ferrersDomain : (0 : ℂ) ∈ ferrersDomain := by simp

/-- Every real number in the open interval `(-1, 1)` belongs to
`PaperLib.Complex.ferrersDomain`. -/
theorem ofReal_mem_ferrersDomain {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (x : ℂ) ∈ ferrersDomain := by
  rw [mem_ferrersDomain_iff]
  exact ⟨by rw [← ofReal_one, ← ofReal_add]; exact ofReal_mem_slitPlane.mpr (by linarith [hx.1]),
    by rw [← ofReal_one, ← ofReal_sub]; exact ofReal_mem_slitPlane.mpr (by linarith [hx.2])⟩

/-- The doubly-slit complex plane `PaperLib.Complex.ferrersDomain` is star-convex with respect to
`0`. -/
theorem starConvex_ferrersDomain : StarConvex ℝ 0 ferrersDomain := by
  intro x hx a b ha hb hab
  rw [smul_zero, zero_add, _root_.Complex.real_smul, mem_ferrersDomain_iff]
  have h1 : 1 + (b : ℂ) * x = (a : ℂ) * 1 + (b : ℂ) * (1 + x) := by
    have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination -hab'
  have h2 : 1 - (b : ℂ) * x = (a : ℂ) * 1 + (b : ℂ) * (1 - x) := by
    have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination -hab'
  rw [h1, h2]
  exact ⟨starConvex_one_slitPlane hx.1 ha hb hab, starConvex_one_slitPlane hx.2 ha hb hab⟩

/-- The doubly-slit complex plane `PaperLib.Complex.ferrersDomain` is connected. -/
theorem isConnected_ferrersDomain : IsConnected ferrersDomain :=
  (starConvex_ferrersDomain.isPathConnected zero_mem_ferrersDomain).isConnected

private lemma one_add_re_pos_of_im_zero {x : ℂ} (hx : x ∈ ferrersDomain) (him : x.im = 0) :
    0 < (1 + x).re := by
  rcases mem_slitPlane_iff.mp hx.1 with h | h
  · exact h
  · exfalso; apply h; simpa using him

private lemma one_sub_re_pos_of_im_zero {x : ℂ} (hx : x ∈ ferrersDomain) (him : x.im = 0) :
    0 < (1 - x).re := by
  rcases mem_slitPlane_iff.mp hx.2 with h | h
  · exact h
  · exfalso; apply h; simpa using him

/-- For `x ∈ PaperLib.Complex.ferrersDomain`, the point `1 - x ^ 2` lies in `Complex.slitPlane`. -/
theorem one_sub_sq_mem_slitPlane {x : ℂ} (hx : x ∈ ferrersDomain) : 1 - x ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : (1 - x ^ 2).im = 0
  · left
    have him0 : -(x.im * x.re) + -(x.re * x.im) = 0 := by
      simpa [sq, sub_im, mul_im] using him
    have him' : -2 * x.re * x.im = 0 := by linear_combination him0
    rcases mul_eq_zero.mp him' with h1 | hxim
    · have hxre : x.re = 0 := by linarith
      simp only [sq, sub_re, one_re, mul_re, hxre, mul_zero, zero_sub, sub_neg_eq_add]
      nlinarith
    · have h1re := one_add_re_pos_of_im_zero hx hxim
      have h2re := one_sub_re_pos_of_im_zero hx hxim
      simp only [add_re, one_re, sub_re] at h1re h2re
      simp only [sq, sub_re, one_re, mul_re, hxim, mul_zero, sub_zero]
      nlinarith
  · exact Or.inr him

/-- For `x ∈ PaperLib.Complex.ferrersDomain`, the point `(1 - x) / 2` lies in
`PaperLib.Complex.cutPlane`. -/
theorem one_sub_div_two_mem_cutPlane {x : ℂ} (hx : x ∈ ferrersDomain) : (1 - x) / 2 ∈ cutPlane := by
  rw [mem_cutPlane_iff]
  rintro ⟨him, hre⟩
  have hxim : x.im = 0 := by
    have : -x.im / 2 = 0 := by simpa using him
    linarith
  have h1re := one_add_re_pos_of_im_zero hx hxim
  simp only [add_re, one_re] at h1re
  have hre' : (1 - x.re) / 2 ≥ 1 := by simpa using hre
  linarith

/-- For `x ∈ PaperLib.Complex.ferrersDomain`, the quotient `(1 + x) / (1 - x)` lies in
`Complex.slitPlane`. -/
theorem one_add_div_one_sub_mem_slitPlane {x : ℂ} (hx : x ∈ ferrersDomain) :
    (1 + x) / (1 - x) ∈ slitPlane := by
  have h2ne : 1 - x ≠ 0 := slitPlane_ne_zero hx.2
  rw [mem_slitPlane_iff]
  by_cases him : ((1 + x) / (1 - x)).im = 0
  · left
    have hmul_im : ((1 + x) * star (1 - x)).im = 0 := by
      have heq : (1 + x) / (1 - x) =
          ((1 + x) * star (1 - x)) * (((_root_.Complex.normSq (1 - x))⁻¹ : ℝ) : ℂ) := by
        rw [div_eq_mul_inv, _root_.Complex.inv_def, ofReal_inv, mul_assoc]
        rfl
      rw [heq, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add] at him
      exact (mul_eq_zero.mp him).resolve_right
        (inv_ne_zero (_root_.Complex.normSq_pos.mpr h2ne).ne')
    have hxim : x.im = 0 := by
      simp only [star_def, conj_re, conj_im, add_re, one_re, add_im, one_im, sub_re, sub_im,
        mul_im] at hmul_im
      linarith
    have h1re := one_add_re_pos_of_im_zero hx hxim
    have h2re := one_sub_re_pos_of_im_zero hx hxim
    have h1x : 1 + x = (((1 + x).re : ℝ) : ℂ) := _root_.Complex.ext rfl (by simp [hxim])
    have h2x : 1 - x = (((1 - x).re : ℝ) : ℂ) := _root_.Complex.ext rfl (by simp [hxim])
    rw [h1x, h2x, ← ofReal_div, ofReal_re]
    exact div_pos h1re h2re
  · exact Or.inr him

/-! ### 2. Auxiliary Radicals `ferrersU`, `ferrersV`, and Trigonometric Parameterization -/

/-- The auxiliary radical $u(x) = x + i(1 - x^2)^{1/2}$ on the doubly-slit plane. -/
def ferrersU (x : ℂ) : ℂ := x + _root_.Complex.I * (1 - x ^ 2) ^ ((1 : ℂ) / 2)

/-- Definitional unfolding of `PaperLib.Complex.ferrersU`. -/
theorem ferrersU_def (x : ℂ) :
    ferrersU x = x + _root_.Complex.I * (1 - x ^ 2) ^ ((1 : ℂ) / 2) := by rfl

/-- The reciprocal auxiliary radical $v(x) = x - i(1 - x^2)^{1/2}$ on the doubly-slit plane. -/
def ferrersV (x : ℂ) : ℂ := x - _root_.Complex.I * (1 - x ^ 2) ^ ((1 : ℂ) / 2)

/-- Definitional unfolding of `PaperLib.Complex.ferrersV`. -/
theorem ferrersV_def (x : ℂ) :
    ferrersV x = x - _root_.Complex.I * (1 - x ^ 2) ^ ((1 : ℂ) / 2) := by rfl

private lemma one_sub_sq_cpow_half_sq (x : ℂ) :
    ((1 - x ^ 2) ^ ((1 : ℂ) / 2)) ^ 2 = 1 - x ^ 2 := by
  have h1 : ((1 - x ^ 2) ^ ((1 : ℂ) / 2)) ^ (2 : ℕ) =
      (1 - x ^ 2) ^ (((1 : ℂ) / 2) * (2 : ℕ)) :=
    (cpow_mul_nat (x := 1 - x ^ 2) ((1 : ℂ) / 2) 2).symm
  rw [h1]
  norm_num

/-- Product identity $u(x)\,v(x) = 1$. -/
theorem ferrersU_mul_ferrersV (x : ℂ) : ferrersU x * ferrersV x = 1 := by
  dsimp only [ferrersU, ferrersV]
  have hsq := one_sub_sq_cpow_half_sq x
  calc
    (x + _root_.Complex.I * (1 - x ^ 2) ^ ((1 : ℂ) / 2)) *
        (x - _root_.Complex.I * (1 - x ^ 2) ^ ((1 : ℂ) / 2))
      = x ^ 2 - _root_.Complex.I ^ 2 * ((1 - x ^ 2) ^ ((1 : ℂ) / 2)) ^ 2 := by ring
    _ = x ^ 2 - (-1) * (1 - x ^ 2) := by rw [I_sq, hsq]
    _ = 1 := by ring

/-- Nonvanishing of `ferrersU x` for all `x : ℂ`. -/
theorem ferrersU_ne_zero (x : ℂ) : ferrersU x ≠ 0 := by
  intro h0
  have h := ferrersU_mul_ferrersV x
  rw [h0, zero_mul] at h
  exact zero_ne_one h

/-- Nonvanishing of `ferrersV x` for all `x : ℂ`. -/
theorem ferrersV_ne_zero (x : ℂ) : ferrersV x ≠ 0 := by
  intro h0
  have h := ferrersU_mul_ferrersV x
  rw [h0, mul_zero] at h
  exact zero_ne_one h

/-- Reciprocal relation $v(x) = u(x)^{-1}$. -/
theorem ferrersV_eq_inv_ferrersU (x : ℂ) : ferrersV x = (ferrersU x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (ferrersU_mul_ferrersV x)

/-- Reciprocal relation $u(x) = v(x)^{-1}$. -/
theorem ferrersU_eq_inv_ferrersV (x : ℂ) : ferrersU x = (ferrersV x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (ferrersU_mul_ferrersV x)

/-- Quotient relation $u(x) / v(x) = u(x)^2$. -/
theorem ferrersU_div_ferrersV_eq_sq (x : ℂ) : ferrersU x / ferrersV x = ferrersU x ^ 2 := by
  rw [div_eq_mul_inv, ← ferrersU_eq_inv_ferrersV, sq]

/-- Quotient relation $v(x) / u(x) = v(x)^2$. -/
theorem ferrersV_div_ferrersU_eq_sq (x : ℂ) : ferrersV x / ferrersU x = ferrersV x ^ 2 := by
  rw [div_eq_mul_inv, ← ferrersV_eq_inv_ferrersU, sq]

private lemma sq_notMem_Ici_one_of_add_inv_mem_ferrersDomain {w x : ℂ} (_hw : w ≠ 0)
    (hx : x ∈ ferrersDomain) (hsum : w + w⁻¹ = 2 * x) : w ^ 2 ∈ cutPlane := by
  rw [mem_cutPlane_iff]
  rintro ⟨him, hre⟩
  have hw2 : w ^ 2 = (((w ^ 2).re : ℝ) : ℂ) := _root_.Complex.ext rfl (by simp [him])
  set r : ℝ := Real.sqrt (w ^ 2).re
  have hr_ge : 1 ≤ r := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hre
  have hr_sq : ((r : ℂ)) ^ 2 = w ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by linarith)]
    exact hw2.symm
  have hcases : w = (r : ℂ) ∨ w = -(r : ℂ) := by
    have hfac : (w - (r : ℂ)) * (w + (r : ℂ)) = 0 := by linear_combination -hr_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hr_pos : 0 < r := by linarith
  rcases hcases with hwr | hwr
  · have hx_eq : x = (((r + r⁻¹) / 2 : ℝ) : ℂ) := by
      have h2x : 2 * x = (((r + r⁻¹) : ℝ) : ℂ) := by
        rw [← hsum, hwr, ofReal_add, ofReal_inv]
      calc x = (2 * x) / 2 := by ring
        _ = (((r + r⁻¹) : ℝ) : ℂ) / 2 := by rw [h2x]
        _ = (((r + r⁻¹) / 2 : ℝ) : ℂ) := by push_cast; rfl
    have hge1 : 1 ≤ (r + r⁻¹) / 2 := by
      have hsub : 0 ≤ r + r⁻¹ - 2 := by
        have : r + r⁻¹ - 2 = (r - 1) ^ 2 / r := by field_simp [hr_pos.ne']; ring
        rw [this]
        positivity
      linarith
    exact (mem_ferrersDomain_iff_notMem.mp hx).2 ⟨(r + r⁻¹) / 2, hge1, hx_eq.symm⟩
  · have hx_eq : x = ((-((r + r⁻¹) / 2) : ℝ) : ℂ) := by
      have h2x : 2 * x = ((-((r + r⁻¹)) : ℝ) : ℂ) := by
        rw [← hsum, hwr, ofReal_neg, ofReal_add, ofReal_inv, inv_neg]; ring
      calc x = (2 * x) / 2 := by ring
        _ = ((-((r + r⁻¹)) : ℝ) : ℂ) / 2 := by rw [h2x]
        _ = ((-((r + r⁻¹) / 2) : ℝ) : ℂ) := by push_cast; ring
    have hle1 : -((r + r⁻¹) / 2) ≤ -1 := by
      have hsub : 0 ≤ r + r⁻¹ - 2 := by
        have : r + r⁻¹ - 2 = (r - 1) ^ 2 / r := by field_simp [hr_pos.ne']; ring
        rw [this]
        positivity
      linarith
    exact (mem_ferrersDomain_iff_notMem.mp hx).1 ⟨-((r + r⁻¹) / 2), hle1, hx_eq.symm⟩

/-- For `x ∈ PaperLib.Complex.ferrersDomain`, the ratio `ferrersU x / ferrersV x` lies in
`PaperLib.Complex.cutPlane`. -/
theorem ferrersU_div_ferrersV_mem_cutPlane {x : ℂ} (hx : x ∈ ferrersDomain) :
    ferrersU x / ferrersV x ∈ cutPlane := by
  rw [ferrersU_div_ferrersV_eq_sq]
  refine sq_notMem_Ici_one_of_add_inv_mem_ferrersDomain (ferrersU_ne_zero x) hx ?_
  rw [← ferrersV_eq_inv_ferrersU]
  dsimp only [ferrersU, ferrersV]
  ring

/-- For `x ∈ PaperLib.Complex.ferrersDomain`, the ratio `ferrersV x / ferrersU x` lies in
`PaperLib.Complex.cutPlane`. -/
theorem ferrersV_div_ferrersU_mem_cutPlane {x : ℂ} (hx : x ∈ ferrersDomain) :
    ferrersV x / ferrersU x ∈ cutPlane := by
  rw [ferrersV_div_ferrersU_eq_sq]
  refine sq_notMem_Ici_one_of_add_inv_mem_ferrersDomain (ferrersV_ne_zero x) hx ?_
  rw [← ferrersU_eq_inv_ferrersV]
  dsimp only [ferrersU, ferrersV]
  ring

private lemma cos_im_eq (θ : ℂ) :
    (_root_.Complex.cos θ).im = -(Real.sin θ.re * Real.sinh θ.im) := by
  conv_lhs => rw [← _root_.Complex.re_add_im θ, _root_.Complex.cos_add_mul_I]
  simp [← _root_.Complex.ofReal_cos, ← _root_.Complex.ofReal_sin,
    ← _root_.Complex.ofReal_cosh, ← _root_.Complex.ofReal_sinh]

private lemma cos_re_eq (θ : ℂ) :
    (_root_.Complex.cos θ).re = Real.cos θ.re * Real.cosh θ.im := by
  conv_lhs => rw [← _root_.Complex.re_add_im θ, _root_.Complex.cos_add_mul_I]
  simp [← _root_.Complex.ofReal_cos, ← _root_.Complex.ofReal_sin,
    ← _root_.Complex.ofReal_cosh, ← _root_.Complex.ofReal_sinh]

private lemma sin_re_eq (θ : ℂ) :
    (_root_.Complex.sin θ).re = Real.sin θ.re * Real.cosh θ.im := by
  conv_lhs => rw [← _root_.Complex.re_add_im θ, _root_.Complex.sin_add_mul_I]
  simp [← _root_.Complex.ofReal_cos, ← _root_.Complex.ofReal_sin,
    ← _root_.Complex.ofReal_cosh, ← _root_.Complex.ofReal_sinh]

private lemma real_sinh_eq_zero {y : ℝ} (hy : Real.sinh y = 0) : y = 0 := by
  rw [Real.sinh_eq] at hy
  have heq : Real.exp y = Real.exp (-y) := by linarith
  have hinj := Real.exp_injective heq
  linarith

/-- For `θ : ℂ` with `θ.re ∈ Set.Ioo 0 π`, `Complex.cos θ` lies in
`PaperLib.Complex.ferrersDomain`. -/
theorem cos_mem_ferrersDomain {θ : ℂ} (hθ : θ.re ∈ Set.Ioo 0 π) :
    _root_.Complex.cos θ ∈ ferrersDomain := by
  rw [mem_ferrersDomain_iff_notMem]
  have hsin_pos : 0 < Real.sin θ.re := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hcos_bounds : -1 < Real.cos θ.re ∧ Real.cos θ.re < 1 := by
    have hsq : Real.sin θ.re ^ 2 + Real.cos θ.re ^ 2 = 1 := Real.sin_sq_add_cos_sq θ.re
    have hs : 0 < Real.sin θ.re ^ 2 := sq_pos_of_pos hsin_pos
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, hcos⟩
    have him : (_root_.Complex.cos θ).im = 0 := by rw [← hcos, ofReal_im]
    rw [cos_im_eq] at him
    have hsinh : Real.sinh θ.im = 0 := by
      rcases mul_eq_zero.mp (neg_eq_zero.mp him) with h1 | h2
      · linarith
      · exact h2
    have hθim : θ.im = 0 := real_sinh_eq_zero hsinh
    have hre : (_root_.Complex.cos θ).re = Real.cos θ.re := by simp [cos_re_eq, hθim]
    have hreq : r = Real.cos θ.re := by
      have := congrArg _root_.Complex.re hcos
      simpa [hre] using this
    linarith [Set.mem_Iic.mp hr, hcos_bounds.1]
  · rintro ⟨r, hr, hcos⟩
    have him : (_root_.Complex.cos θ).im = 0 := by rw [← hcos, ofReal_im]
    rw [cos_im_eq] at him
    have hsinh : Real.sinh θ.im = 0 := by
      rcases mul_eq_zero.mp (neg_eq_zero.mp him) with h1 | h2
      · linarith
      · exact h2
    have hθim : θ.im = 0 := real_sinh_eq_zero hsinh
    have hre : (_root_.Complex.cos θ).re = Real.cos θ.re := by simp [cos_re_eq, hθim]
    have hreq : r = Real.cos θ.re := by
      have := congrArg _root_.Complex.re hcos
      simpa [hre] using this
    linarith [Set.mem_Ici.mp hr, hcos_bounds.2]

/-- For real `θ ∈ Set.Ioo 0 π`, `Complex.ofReal (Real.cos θ)` lies in
`PaperLib.Complex.ferrersDomain`. -/
theorem ofReal_cos_mem_ferrersDomain {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    (Real.cos θ : ℂ) ∈ ferrersDomain := by
  rw [_root_.Complex.ofReal_cos]
  exact cos_mem_ferrersDomain (by simpa using hθ)

/-- For `θ : ℂ` with `θ.re ∈ Set.Ioo 0 π`, `Complex.sin θ` has positive real part and lies in
`Complex.slitPlane`. -/
theorem sin_mem_slitPlane_of_re_mem_Ioo {θ : ℂ} (hθ : θ.re ∈ Set.Ioo 0 π) :
    _root_.Complex.sin θ ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  left
  rw [sin_re_eq]
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) (Real.cosh_pos θ.im)

private lemma sin_arg_mem_Ioo_pi_div_two {θ : ℂ} (hθ : θ.re ∈ Set.Ioo 0 π) :
    (_root_.Complex.sin θ).arg ∈ Set.Ioo (-(π / 2)) (π / 2) := by
  rw [Set.mem_Ioo, ← abs_lt, abs_arg_lt_pi_div_two_iff]
  exact Or.inl (by
    rw [sin_re_eq]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) (Real.cosh_pos θ.im))

private lemma cpow_two_cpow_of_arg_mem_Ioo {z : ℂ} (hz : z ≠ 0)
    (harg : z.arg ∈ Set.Ioo (-(π / 2)) (π / 2)) (w : ℂ) :
    (z ^ (2 : ℕ)) ^ w = z ^ (2 * w) := by
  have hz2 : z ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hz
  rw [cpow_def_of_ne_zero hz2, cpow_def_of_ne_zero hz, sq,
    _root_.Complex.log_mul hz hz (by constructor <;> linarith [harg.1, harg.2, Real.pi_pos])]
  congr 1
  ring

/-- Principal square root identity `(1 - cos θ ^ 2) ^ (1 / 2) = sin θ` for `θ.re ∈ (0, π)`. -/
theorem one_sub_cos_sq_cpow_half {θ : ℂ} (hθ : θ.re ∈ Set.Ioo 0 π) :
    (1 - _root_.Complex.cos θ ^ 2) ^ ((1 : ℂ) / 2) = _root_.Complex.sin θ := by
  have h1 : 1 - _root_.Complex.cos θ ^ 2 = _root_.Complex.sin θ ^ (2 : ℕ) := by
    linear_combination -_root_.Complex.sin_sq_add_cos_sq θ
  have hsin_ne : _root_.Complex.sin θ ≠ 0 :=
    slitPlane_ne_zero (sin_mem_slitPlane_of_re_mem_Ioo hθ)
  rw [h1, cpow_two_cpow_of_arg_mem_Ioo hsin_ne (sin_arg_mem_Ioo_pi_div_two hθ)]
  norm_num

/-- Principal power identity `(1 - cos θ ^ 2) ^ (μ / 2) = sin θ ^ μ` for `θ.re ∈ (0, π)`. -/
theorem one_sub_cos_sq_cpow {θ : ℂ} (hθ : θ.re ∈ Set.Ioo 0 π) (μ : ℂ) :
    (1 - _root_.Complex.cos θ ^ 2) ^ (μ / 2) = _root_.Complex.sin θ ^ μ := by
  have h1 : 1 - _root_.Complex.cos θ ^ 2 = _root_.Complex.sin θ ^ (2 : ℕ) := by
    linear_combination -_root_.Complex.sin_sq_add_cos_sq θ
  have hsin_ne : _root_.Complex.sin θ ≠ 0 :=
    slitPlane_ne_zero (sin_mem_slitPlane_of_re_mem_Ioo hθ)
  rw [h1, cpow_two_cpow_of_arg_mem_Ioo hsin_ne (sin_arg_mem_Ioo_pi_div_two hθ)]
  congr 1
  ring

/-- Trigonometric specialization `ferrersU (cos θ) = exp (I * θ)` for `θ.re ∈ (0, π)`. -/
theorem ferrersU_cos {θ : ℂ} (hθ : θ.re ∈ Set.Ioo 0 π) :
    ferrersU (_root_.Complex.cos θ) = _root_.Complex.exp (_root_.Complex.I * θ) := by
  rw [ferrersU, one_sub_cos_sq_cpow_half hθ, mul_comm _root_.Complex.I θ,
    _root_.Complex.exp_mul_I]
  ring

/-- Trigonometric specialization `ferrersV (cos θ) = exp (-I * θ)` for `θ.re ∈ (0, π)`. -/
theorem ferrersV_cos {θ : ℂ} (hθ : θ.re ∈ Set.Ioo 0 π) :
    ferrersV (_root_.Complex.cos θ) = _root_.Complex.exp (-_root_.Complex.I * θ) := by
  have hmul : ferrersU (_root_.Complex.cos θ) * _root_.Complex.exp (-_root_.Complex.I * θ) = 1 := by
    rw [ferrersU_cos hθ, ← _root_.Complex.exp_add]
    simp
  rw [ferrersV_eq_inv_ferrersU]
  exact (eq_inv_of_mul_eq_one_right hmul).symm

/-- Principal power `(ferrersU (cos θ)) ^ s = exp (I * s * θ)` for `θ.re ∈ (0, π)`. -/
theorem ferrersU_cos_cpow {θ : ℂ} (hθ : θ.re ∈ Set.Ioo 0 π) (s : ℂ) :
    (ferrersU (_root_.Complex.cos θ)) ^ s = _root_.Complex.exp (_root_.Complex.I * s * θ) := by
  have hlo : -π < (_root_.Complex.I * θ).im := by
    simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    linarith [hθ.1, Real.pi_pos]
  have hhi : (_root_.Complex.I * θ).im ≤ π := by
    simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    exact hθ.2.le
  rw [ferrersU_cos hθ, cpow_def_of_ne_zero (exp_ne_zero _), log_exp hlo hhi]
  congr 1
  ring

/-- Principal power `(ferrersV (cos θ)) ^ s = exp (-I * s * θ)` for `θ.re ∈ (0, π)`. -/
theorem ferrersV_cos_cpow {θ : ℂ} (hθ : θ.re ∈ Set.Ioo 0 π) (s : ℂ) :
    (ferrersV (_root_.Complex.cos θ)) ^ s = _root_.Complex.exp (-_root_.Complex.I * s * θ) := by
  have hlo : -π < (-_root_.Complex.I * θ).im := by
    simp only [neg_mul, neg_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, neg_lt_neg_iff]
    exact hθ.2
  have hhi : (-_root_.Complex.I * θ).im ≤ π := by
    simp only [neg_mul, neg_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    linarith [hθ.1, Real.pi_pos]
  rw [ferrersV_cos hθ, cpow_def_of_ne_zero (exp_ne_zero _), log_exp hlo hhi]
  congr 1
  ring

/-! ### 3. Gauss's Second Summation Theorem (`z = 1 / 2`) and Kummer's Theorem (`z = -1`) -/

private lemma hasDerivAt_one_sub_sqrt {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ 1 - Real.sqrt x) (-(1 / (2 * Real.sqrt u))) u := by
  simpa using ((Real.hasDerivAt_sqrt hu.ne').const_sub 1)

private lemma image_one_sub_sqrt_Ioo :
    (fun u : ℝ ↦ 1 - Real.sqrt u) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    have h1 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have h2 : Real.sqrt u < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hu1)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ht0, ht1⟩
    refine ⟨(1 - t) ^ 2, ⟨sq_pos_of_pos (by linarith), ?_⟩, ?_⟩
    · nlinarith
    · rw [Real.sqrt_sq (by linarith)]
      ring

private lemma injOn_one_sub_sqrt : Set.InjOn (fun u : ℝ ↦ 1 - Real.sqrt u) (Set.Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ h
  have hsq : Real.sqrt u₁ = Real.sqrt u₂ := by linarith
  have h1 : Real.sqrt u₁ ^ 2 = Real.sqrt u₂ ^ 2 := congrArg (· ^ 2) hsq
  rwa [Real.sq_sqrt hu₁.1.le, Real.sq_sqrt hu₂.1.le] at h1

private lemma ofReal_sqrt_cpow {u : ℝ} (hu : 0 < u) (s : ℂ) :
    ((Real.sqrt u : ℝ) : ℂ) ^ s = (u : ℂ) ^ (s / 2) := by
  have hr_ne : ((Real.sqrt u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu).ne'
  have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  rw [cpow_def_of_ne_zero hr_ne, cpow_def_of_ne_zero hu_ne,
    ← ofReal_log (Real.sqrt_nonneg u), Real.log_sqrt hu.le, ← ofReal_log hu.le, ofReal_div]
  congr 1
  push_cast
  ring

private lemma ofReal_inv_cpow_of_pos {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (((x⁻¹ : ℝ) : ℂ)) ^ s = (x : ℂ) ^ (-s) := by
  rw [ofReal_inv, inv_cpow_eq_ite]
  simp [_root_.Complex.arg_ofReal_of_nonneg hx.le, Real.pi_ne_zero.symm, ← cpow_neg]

private lemma ofReal_mul_cpow_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    (((x * y : ℝ) : ℂ)) ^ s = (x : ℂ) ^ s * (y : ℂ) ^ s := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (mul_pos hx hy).ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne'),
    ← ofReal_log (mul_pos hx hy).le, ← ofReal_log hx.le, ← ofReal_log hy.le,
    Real.log_mul hx.ne' hy.ne', ofReal_add, add_mul, _root_.Complex.exp_add]

private lemma regularizedGaussHGFunCut_half_of_re_pos {a c : ℂ}
    (ha : 0 < (1 - a).re) (hc : 0 < (c - (1 - a)).re) :
    regularizedGaussHGFunCut a (1 - a) c (1 / 2) =
      _root_.Complex.ofReal (Real.sqrt Real.pi) * (2 : ℂ) ^ (1 - c) *
        (Gamma ((c + a) / 2))⁻¹ * (Gamma ((c + 1 - a) / 2))⁻¹ := by
  have hhalf_cut : (1 / 2 : ℂ) ∈ cutPlane := by
    rw [mem_cutPlane_iff]; norm_num
  rw [regularizedGaussHGFunCut_eq_betaIntegral a ha hc hhalf_cut]
  have hsub :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (1 - a - 1) * (1 - (t : ℂ)) ^ (c - (1 - a) - 1) *
          (1 - (t : ℂ) * (1 / 2)) ^ (-a)) =
      (2 : ℂ) ^ (a - 1) * _root_.Complex.betaIntegral ((c + a - 1) / 2) (1 - a) := by
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (f := fun u : ℝ ↦ 1 - Real.sqrt u) (f' := fun u : ℝ ↦ -(1 / (2 * Real.sqrt u)))
      measurableSet_Ioo (fun u hu ↦ (hasDerivAt_one_sub_sqrt hu.1).hasDerivWithinAt)
      injOn_one_sub_sqrt
      (fun t : ℝ ↦
        (t : ℂ) ^ (1 - a - 1) * (1 - (t : ℂ)) ^ (c - (1 - a) - 1) *
          (1 - (t : ℂ) * (1 / 2)) ^ (-a))
    rw [image_one_sub_sqrt_Ioo] at hchg
    rw [hchg, _root_.Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    set r : ℝ := Real.sqrt u
    have hr0 : 0 < r := Real.sqrt_pos.mpr hu.1
    have hr1 : r < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hu.2)
    have hr_sq : r ^ 2 = u := Real.sq_sqrt hu.1.le
    have h1r_pos : 0 < 1 - r := by linarith
    have h1r2_pos : 0 < 1 - (1 - r) / 2 := by linarith
    have h1u_pos : 0 < 1 - u := by linarith [hu.2]
    have habs : |-(1 / (2 * r))| = (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ)) := by
      rw [abs_neg, abs_of_pos (by positivity), Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow]
      ring
    rw [real_smul, habs]
    have ht_prod :
        (((1 - r : ℝ) : ℂ) ^ (-a)) * (((1 - (1 - r) / 2 : ℝ) : ℂ) ^ (-a)) =
          (2 : ℂ) ^ a * (((1 - u : ℝ) : ℂ)) ^ (-a) := by
      rw [← ofReal_mul_cpow_of_pos h1r_pos h1r2_pos,
        show (1 - r) * (1 - (1 - r) / 2) = (1 - u) * (2 : ℝ)⁻¹ by
          linear_combination -(1 / 2 : ℝ) * hr_sq,
        ofReal_mul_cpow_of_pos h1u_pos (by norm_num), ofReal_inv_cpow_of_pos (by norm_num),
        neg_neg]
      push_cast; ring
    have hu_pow :
        (((1 - (1 - r : ℝ) : ℝ) : ℂ) ^ (c - (1 - a) - 1)) *
          ((((1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
        (1 / 2 : ℂ) * (u : ℂ) ^ ((c + a - 1) / 2 - 1) := by
      have h1 : (1 - (1 - r : ℝ)) = r := by ring
      rw [h1, ofReal_sqrt_cpow hu.1, ofReal_mul, ofReal_cpow hu.1.le,
        show (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) by norm_num]
      have hexp :
          (u : ℂ) ^ ((c - (1 - a) - 1) / 2) * (u : ℂ) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) =
            (u : ℂ) ^ ((c + a - 1) / 2 - 1) := by
        rw [← cpow_add _ _ (ofReal_ne_zero.mpr hu.1.ne')]
        congr 1; push_cast; ring
      calc
        (u : ℂ) ^ ((c - (1 - a) - 1) / 2) *
            ((1 / 2 : ℂ) * (u : ℂ) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ))
          = (1 / 2 : ℂ) * ((u : ℂ) ^ ((c - (1 - a) - 1) / 2) *
              (u : ℂ) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ)) := by ring
        _ = (1 / 2 : ℂ) * (u : ℂ) ^ ((c + a - 1) / 2 - 1) := by rw [hexp]
    have h2pow : (2 : ℂ) ^ (a - 1) = (2 : ℂ) ^ a * (1 / 2 : ℂ) := by
      rw [sub_eq_add_neg, cpow_add _ _ two_ne_zero, cpow_neg_one]
      ring
    have hsub1 : (1 : ℂ) - ((1 - r : ℝ) : ℂ) = (((1 - (1 - r : ℝ) : ℝ) : ℂ)) := by
      push_cast; ring
    have hsub2 : (1 : ℂ) - ((1 - r : ℝ) : ℂ) * (1 / 2) = (((1 - (1 - r) / 2 : ℝ) : ℂ)) := by
      push_cast; ring
    have h1u_eq : (1 : ℂ) - (u : ℂ) = (((1 - u : ℝ) : ℂ)) := by
      push_cast; ring
    have ha_exp : (1 : ℂ) - a - 1 = -a := by ring
    rw [hsub1, hsub2, h1u_eq, ha_exp]
    calc
      (((1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((1 - r : ℝ) : ℂ) ^ (-a) * (((1 - (1 - r : ℝ) : ℝ) : ℂ)) ^ (c - (1 - a) - 1) *
            (((1 - (1 - r) / 2 : ℝ) : ℂ)) ^ (-a))
        = ((((1 - r : ℝ) : ℂ) ^ (-a)) * (((1 - (1 - r) / 2 : ℝ) : ℂ) ^ (-a))) *
            ((((1 - (1 - r : ℝ) : ℝ) : ℂ) ^ (c - (1 - a) - 1)) *
              ((((1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) := by ring
      _ = ((2 : ℂ) ^ a * (((1 - u : ℝ) : ℂ)) ^ (-a)) *
            ((1 / 2 : ℂ) * (u : ℂ) ^ ((c + a - 1) / 2 - 1)) := by rw [ht_prod, hu_pow]
      _ = (2 : ℂ) ^ (a - 1) *
            ((u : ℂ) ^ ((c + a - 1) / 2 - 1) * (((1 - u : ℝ) : ℂ)) ^ (-a)) := by
          rw [h2pow]; ring
  have hca_pos : 0 < ((c + a - 1) / 2).re := by
    have : (c - (1 - a)).re = (c + a - 1).re := by congr 1; ring
    simp only [div_ofNat_re]
    linarith
  rw [hsub, _root_.Complex.betaIntegral_eq_Gamma_mul_div _ _ hca_pos ha]
  have hdup := _root_.Complex.Gamma_mul_Gamma_add_half ((c + a - 1) / 2)
  rw [show 2 * ((c + a - 1) / 2) = c + a - 1 by ring,
    show (c + a - 1) / 2 + 1 / 2 = (c + a) / 2 by ring,
    show 1 - (c + a - 1) = 2 - c - a by ring] at hdup
  have hGhalf_ne : Gamma ((c + a - 1) / 2) ≠ 0 := Gamma_ne_zero_of_re_pos hca_pos
  have hG1a_ne : Gamma (1 - a) ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hpi_ne : (_root_.Complex.ofReal (Real.sqrt Real.pi) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGca_eq : Gamma (c + a - 1) =
      Gamma ((c + a - 1) / 2) * Gamma ((c + a) / 2) * (2 : ℂ) ^ (c + a - 2) /
        _root_.Complex.ofReal (Real.sqrt Real.pi) := by
    rw [eq_div_iff hpi_ne]
    calc
      Gamma (c + a - 1) * _root_.Complex.ofReal (Real.sqrt Real.pi)
        = Gamma (c + a - 1) * ((2 : ℂ) ^ (2 - c - a) * (2 : ℂ) ^ (c + a - 2)) *
            _root_.Complex.ofReal (Real.sqrt Real.pi) := by
          rw [← cpow_add _ _ two_ne_zero, show 2 - c - a + (c + a - 2) = 0 by ring, cpow_zero,
            mul_one]
      _ = (Gamma (c + a - 1) * (2 : ℂ) ^ (2 - c - a) *
            _root_.Complex.ofReal (Real.sqrt Real.pi)) * (2 : ℂ) ^ (c + a - 2) := by ring
      _ = Gamma ((c + a - 1) / 2) * Gamma ((c + a) / 2) * (2 : ℂ) ^ (c + a - 2) := by
          rw [← hdup]
  have hca_simpl : c - (1 - a) = c + a - 1 := by ring
  have hca2_simpl : (c + a - 1) / 2 + (1 - a) = (c + 1 - a) / 2 := by ring
  rw [hca_simpl, hca2_simpl, hGca_eq, mul_inv, div_eq_mul_inv]
  have hpow_rel : (2 : ℂ) ^ (a - 1) * ((2 : ℂ) ^ (c + a - 2))⁻¹ = (2 : ℂ) ^ (1 - c) := by
    rw [← cpow_neg, ← cpow_add _ _ two_ne_zero]
    congr 1; ring
  have hinv_block :
      (Gamma ((c + a - 1) / 2) * Gamma ((c + a) / 2) * (2 : ℂ) ^ (c + a - 2) /
        _root_.Complex.ofReal (Real.sqrt Real.pi))⁻¹ =
      (Gamma ((c + a - 1) / 2))⁻¹ * (Gamma ((c + a) / 2))⁻¹ *
        ((2 : ℂ) ^ (c + a - 2))⁻¹ * _root_.Complex.ofReal (Real.sqrt Real.pi) := by
    rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv, inv_inv]
  calc
    (Gamma (1 - a))⁻¹ *
        ((Gamma ((c + a - 1) / 2) * Gamma ((c + a) / 2) * (2 : ℂ) ^ (c + a - 2) /
          _root_.Complex.ofReal (Real.sqrt Real.pi)))⁻¹ *
        ((2 : ℂ) ^ (a - 1) *
          (Gamma ((c + a - 1) / 2) * Gamma (1 - a) * (Gamma ((c + 1 - a) / 2))⁻¹))
      = (2 : ℂ) ^ (a - 1) * Gamma ((c + a - 1) / 2) *
          (Gamma (1 - a) * (Gamma (1 - a))⁻¹) *
          (Gamma ((c + 1 - a) / 2))⁻¹ *
          ((Gamma ((c + a - 1) / 2) * Gamma ((c + a) / 2) * (2 : ℂ) ^ (c + a - 2) /
            _root_.Complex.ofReal (Real.sqrt Real.pi)))⁻¹ := by ring
    _ = (2 : ℂ) ^ (a - 1) * Gamma ((c + a - 1) / 2) *
          (Gamma ((c + 1 - a) / 2))⁻¹ *
          ((Gamma ((c + a - 1) / 2))⁻¹ * (Gamma ((c + a) / 2))⁻¹ *
            ((2 : ℂ) ^ (c + a - 2))⁻¹ * _root_.Complex.ofReal (Real.sqrt Real.pi)) := by
        rw [mul_inv_cancel₀ hG1a_ne, mul_one, hinv_block]
    _ = _root_.Complex.ofReal (Real.sqrt Real.pi) *
          ((2 : ℂ) ^ (a - 1) * ((2 : ℂ) ^ (c + a - 2))⁻¹) *
          (Gamma ((c + a - 1) / 2) * (Gamma ((c + a - 1) / 2))⁻¹) *
          (Gamma ((c + a) / 2))⁻¹ * (Gamma ((c + 1 - a) / 2))⁻¹ := by ring
    _ = _root_.Complex.ofReal (Real.sqrt Real.pi) * (2 : ℂ) ^ (1 - c) *
          (Gamma ((c + a) / 2))⁻¹ * (Gamma ((c + 1 - a) / 2))⁻¹ := by
        rw [hpow_rel, mul_inv_cancel₀ hGhalf_ne, mul_one]

/-- **Gauss's second summation theorem** at `z = 1 / 2`: for all complex `a, c : ℂ`,
`PaperLib.Complex.regularizedGaussHGFunCut a (1 - a) c (1 / 2) =`
`√π * 2 ^ (1 - c) / (Γ((c + a) / 2) * Γ((c + 1 - a) / 2))`. -/
theorem regularizedGaussHGFunCut_half_of_add_eq_one (a c : ℂ) :
    regularizedGaussHGFunCut a (1 - a) c (1 / 2) =
      _root_.Complex.ofReal (Real.sqrt Real.pi) * (2 : ℂ) ^ (1 - c) *
        (Gamma ((c + a) / 2))⁻¹ * (Gamma ((c + 1 - a) / 2))⁻¹ := by
  have hhalf_cut : (1 / 2 : ℂ) ∈ cutPlane := by rw [mem_cutPlane_iff]; norm_num
  have h_for_re_pos : ∀ a₀ : ℂ, 0 < (1 - a₀).re → ∀ c₀ : ℂ,
      regularizedGaussHGFunCut a₀ (1 - a₀) c₀ (1 / 2) =
        _root_.Complex.ofReal (Real.sqrt Real.pi) * (2 : ℂ) ^ (1 - c₀) *
          (Gamma ((c₀ + a₀) / 2))⁻¹ * (Gamma ((c₀ + 1 - a₀) / 2))⁻¹ := by
    intro a₀ ha₀ c₀
    have hL : AnalyticOnNhd ℂ (fun z ↦ regularizedGaussHGFunCut a₀ (1 - a₀) z (1 / 2)) Set.univ :=
      analyticOnNhd_regularizedGaussHGFunCut_right a₀ (1 - a₀) hhalf_cut
    have hR : AnalyticOnNhd ℂ
        (fun z ↦ _root_.Complex.ofReal (Real.sqrt Real.pi) * (2 : ℂ) ^ (1 - z) *
          (Gamma ((z + a₀) / 2))⁻¹ * (Gamma ((z + 1 - a₀) / 2))⁻¹) Set.univ := by
      rw [analyticOnNhd_univ_iff_differentiable]
      refine (((differentiable_const _).mul
        (((differentiable_const (1 : ℂ)).sub differentiable_id).const_cpow
          (Or.inl two_ne_zero))).mul
        (differentiable_one_div_Gamma.comp
          ((differentiable_id.add (differentiable_const a₀)).div_const 2))).mul
        (differentiable_one_div_Gamma.comp
          (((differentiable_id.add (differentiable_const 1)).sub
            (differentiable_const a₀)).div_const 2))
    have hopen : IsOpen {z : ℂ | 0 < (z - (1 - a₀)).re} :=
      isOpen_lt continuous_const
        (continuous_re.comp ((differentiable_id (𝕜 := ℂ)).sub_const (1 - a₀)).continuous)
    refine hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_univ
      (Set.mem_univ ((1 - a₀) + 1)) ?_ (Set.mem_univ c₀)
    filter_upwards [hopen.mem_nhds (by simp : (1 - a₀) + 1 ∈ {z : ℂ | 0 < (z - (1 - a₀)).re})]
      with z hz
    exact regularizedGaussHGFunCut_half_of_re_pos ha₀ hz
  have hL : AnalyticOnNhd ℂ (fun w ↦ regularizedGaussHGFunCut w (1 - w) c (1 / 2)) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr
      (differentiable_regularizedGaussHGFunCut_comp differentiable_id
        ((differentiable_const (1 : ℂ)).sub differentiable_id) (differentiable_const c) hhalf_cut)
  have hR : AnalyticOnNhd ℂ
      (fun w ↦ _root_.Complex.ofReal (Real.sqrt Real.pi) * (2 : ℂ) ^ (1 - c) *
        (Gamma ((c + w) / 2))⁻¹ * (Gamma ((c + 1 - w) / 2))⁻¹) Set.univ := by
    rw [analyticOnNhd_univ_iff_differentiable]
    refine (((differentiable_const _).mul (differentiable_const _)).mul
      (differentiable_one_div_Gamma.comp
        (((differentiable_const c).add (differentiable_id (𝕜 := ℂ))).div_const 2))).mul
      (differentiable_one_div_Gamma.comp
        (((differentiable_const (c + 1)).sub (differentiable_id (𝕜 := ℂ))).div_const 2))
  have hopen : IsOpen {w : ℂ | 0 < (1 - w).re} :=
    isOpen_lt continuous_const
      (continuous_re.comp
        ((differentiable_const (1 : ℂ)).sub (differentiable_id (𝕜 := ℂ))).continuous)
  refine hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_univ
    (Set.mem_univ (0 : ℂ)) ?_ (Set.mem_univ a)
  filter_upwards [hopen.mem_nhds (by simp : (0 : ℂ) ∈ {w : ℂ | 0 < (1 - w).re})] with w hw
  exact h_for_re_pos w hw c

private lemma hasDerivAt_one_sub_sqrt_div_one_add_sqrt {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ (1 - Real.sqrt x) / (1 + Real.sqrt x))
      (-(1 / (Real.sqrt u * (1 + Real.sqrt u) ^ 2))) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.sqrt x) (-(1 / (2 * Real.sqrt u))) u :=
    hasDerivAt_one_sub_sqrt hu
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 + Real.sqrt x) (1 / (2 * Real.sqrt u)) u := by
    simpa using ((Real.hasDerivAt_sqrt hu.ne').const_add 1)
  have hden : 1 + Real.sqrt u ≠ 0 := by positivity
  have hsq : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  refine (h1.div h2 hden).congr_deriv ?_
  field_simp [hden, hsq]
  ring

private lemma image_one_sub_sqrt_div_Ioo :
    (fun u : ℝ ↦ (1 - Real.sqrt u) / (1 + Real.sqrt u)) '' Set.Ioo (0 : ℝ) 1 =
      Set.Ioo (0 : ℝ) 1 := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    have hr0 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have hr1 : Real.sqrt u < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hu1)
    have hden : 0 < 1 + Real.sqrt u := by linarith
    exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩
  · rintro ⟨ht0, ht1⟩
    have hden : 0 < 1 + t := by linarith
    set r : ℝ := (1 - t) / (1 + t)
    have hr0 : 0 < r := div_pos (by linarith) hden
    have hr1 : r < 1 := (div_lt_one hden).mpr (by linarith)
    refine ⟨r ^ 2, ⟨sq_pos_of_pos hr0, by nlinarith⟩, ?_⟩
    rw [Real.sqrt_sq hr0.le]
    dsimp only [r]
    field_simp [hden.ne']
    ring

private lemma injOn_one_sub_sqrt_div :
    Set.InjOn (fun u : ℝ ↦ (1 - Real.sqrt u) / (1 + Real.sqrt u)) (Set.Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ h
  have hd1 : 0 < 1 + Real.sqrt u₁ := by positivity
  have hd2 : 0 < 1 + Real.sqrt u₂ := by positivity
  rw [div_eq_div_iff hd1.ne' hd2.ne'] at h
  have hsq : Real.sqrt u₁ = Real.sqrt u₂ := by linarith
  have h1 : Real.sqrt u₁ ^ 2 = Real.sqrt u₂ ^ 2 := congrArg (· ^ 2) hsq
  rwa [Real.sq_sqrt hu₁.1.le, Real.sq_sqrt hu₂.1.le] at h1

private lemma regularizedGaussHGFunCut_neg_one_of_re_pos {a b : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (1 + a - 2 * b).re) :
    regularizedGaussHGFunCut a b (1 + a - b) (-1) =
      Gamma (1 + a / 2) * (Gamma (1 + a))⁻¹ * (Gamma (1 + a / 2 - b))⁻¹ := by
  have hcb' : 0 < (1 + a - b - b).re := by
    have : 1 + a - b - b = 1 + a - 2 * b := by ring
    rwa [this]
  rw [regularizedGaussHGFunCut_eq_betaIntegral a hb hcb' neg_one_mem_cutPlane]
  have hsub :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (1 + a - b - b - 1) *
          (1 - (t : ℂ) * (-1)) ^ (-a)) =
      (2 : ℂ) ^ (-2 * b) * _root_.Complex.betaIntegral ((a + 1) / 2 - b) b := by
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (f := fun u : ℝ ↦ (1 - Real.sqrt u) / (1 + Real.sqrt u))
      (f' := fun u : ℝ ↦ -(1 / (Real.sqrt u * (1 + Real.sqrt u) ^ 2)))
      measurableSet_Ioo
      (fun u hu ↦ (hasDerivAt_one_sub_sqrt_div_one_add_sqrt hu.1).hasDerivWithinAt)
      injOn_one_sub_sqrt_div
      (fun t : ℝ ↦
        (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (1 + a - b - b - 1) *
          (1 - (t : ℂ) * (-1)) ^ (-a))
    rw [image_one_sub_sqrt_div_Ioo] at hchg
    rw [hchg, _root_.Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    set r : ℝ := Real.sqrt u
    have hr0 : 0 < r := Real.sqrt_pos.mpr hu.1
    have hr1 : r < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hu.2)
    have hr_sq : r ^ 2 = u := Real.sq_sqrt hu.1.le
    have h1r_pos : 0 < 1 - r := by linarith
    have h1pr_pos : 0 < 1 + r := by linarith
    have habs : |-(1 / (r * (1 + r) ^ 2))| = (u ^ (-(1 / 2 : ℝ))) * ((1 + r) ^ (-2 : ℝ)) := by
      rw [abs_neg, abs_of_pos (by positivity), Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow,
        Real.rpow_neg h1pr_pos.le, Real.rpow_two, one_div, mul_inv]
    rw [real_smul, habs]
    have ht1 : (((1 - r) / (1 + r) : ℝ) : ℂ) ^ (b - 1) =
        ((1 - r : ℝ) : ℂ) ^ (b - 1) * ((1 + r : ℝ) : ℂ) ^ (1 - b) := by
      rw [div_eq_mul_inv, ofReal_mul_cpow_of_pos h1r_pos (inv_pos.mpr h1pr_pos),
        ofReal_inv_cpow_of_pos h1pr_pos]
      congr 2; ring
    have ht2 : (1 - (((1 - r) / (1 + r) : ℝ) : ℂ)) ^ (1 + a - b - b - 1) =
        (2 : ℂ) ^ (a - 2 * b) * (u : ℂ) ^ ((a - 2 * b) / 2) *
          ((1 + r : ℝ) : ℂ) ^ (2 * b - a) := by
      have h1 : 1 - (((1 - r) / (1 + r) : ℝ) : ℂ) = (((2 * r) * (1 + r)⁻¹ : ℝ) : ℂ) := by
        rw [← ofReal_one, ← ofReal_sub]
        congr 1; field_simp [h1pr_pos.ne']; ring
      have hexp1 : 1 + a - b - b - 1 = a - 2 * b := by ring
      have hexp2 : -(a - 2 * b) = 2 * b - a := by ring
      rw [h1, hexp1, ofReal_mul_cpow_of_pos (by positivity) (inv_pos.mpr h1pr_pos),
        ofReal_mul_cpow_of_pos (by norm_num) hr0, ofReal_inv_cpow_of_pos h1pr_pos,
        ofReal_sqrt_cpow hu.1 (a - 2 * b), hexp2]
      push_cast; rfl
    have ht3 : (1 - (((1 - r) / (1 + r) : ℝ) : ℂ) * (-1)) ^ (-a) =
        (2 : ℂ) ^ (-a) * ((1 + r : ℝ) : ℂ) ^ a := by
      have h1 : 1 - (((1 - r) / (1 + r) : ℝ) : ℂ) * (-1) = (((2 : ℝ) * (1 + r)⁻¹ : ℝ) : ℂ) := by
        rw [mul_neg_one, sub_neg_eq_add, ← ofReal_one, ← ofReal_add]
        congr 1; field_simp [h1pr_pos.ne']; ring
      rw [h1, ofReal_mul_cpow_of_pos (by norm_num) (inv_pos.mpr h1pr_pos),
        ofReal_inv_cpow_of_pos h1pr_pos, neg_neg]
      push_cast; rfl
    have h1pr_prod :
        ((1 + r : ℝ) : ℂ) ^ (1 - b) * ((1 + r : ℝ) : ℂ) ^ (2 * b - a) *
          ((1 + r : ℝ) : ℂ) ^ a * (((1 + r) ^ (-2 : ℝ) : ℝ) : ℂ) =
        ((1 + r : ℝ) : ℂ) ^ (b - 1) := by
      have hne : ((1 + r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1pr_pos.ne'
      rw [ofReal_cpow h1pr_pos.le, ← cpow_add _ _ hne, ← cpow_add _ _ hne, ← cpow_add _ _ hne]
      congr 1; push_cast; ring
    have h1u_prod :
        ((1 - r : ℝ) : ℂ) ^ (b - 1) * ((1 + r : ℝ) : ℂ) ^ (b - 1) = (1 - (u : ℂ)) ^ (b - 1) := by
      rw [← ofReal_mul_cpow h1r_pos.le, ← ofReal_mul,
        show (1 - r) * (1 + r) = 1 - u by linear_combination -hr_sq, ofReal_sub, ofReal_one]
    have hu_prod :
        (u : ℂ) ^ ((a - 2 * b) / 2) * (((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
          (u : ℂ) ^ ((a + 1) / 2 - b - 1) := by
      rw [ofReal_cpow hu.1.le, ← cpow_add _ _ (ofReal_ne_zero.mpr hu.1.ne')]
      congr 1; push_cast; ring
    have h2_prod : (2 : ℂ) ^ (a - 2 * b) * (2 : ℂ) ^ (-a) = (2 : ℂ) ^ (-2 * b) := by
      rw [← cpow_add _ _ two_ne_zero]
      congr 1; ring
    rw [ht1, ht2, ht3, ofReal_mul]
    calc
      ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((1 + r) ^ (-2 : ℝ) : ℝ) *
          (((1 - r : ℝ) : ℂ) ^ (b - 1) * ((1 + r : ℝ) : ℂ) ^ (1 - b) *
            ((2 : ℂ) ^ (a - 2 * b) * (u : ℂ) ^ ((a - 2 * b) / 2) *
              ((1 + r : ℝ) : ℂ) ^ (2 * b - a)) * ((2 : ℂ) ^ (-a) * ((1 + r : ℝ) : ℂ) ^ a))
        = ((2 : ℂ) ^ (a - 2 * b) * (2 : ℂ) ^ (-a)) *
            ((u : ℂ) ^ ((a - 2 * b) / 2) * (((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) *
            (((1 - r : ℝ) : ℂ) ^ (b - 1) *
              (((1 + r : ℝ) : ℂ) ^ (1 - b) * ((1 + r : ℝ) : ℂ) ^ (2 * b - a) *
                ((1 + r : ℝ) : ℂ) ^ a * (((1 + r) ^ (-2 : ℝ) : ℝ) : ℂ))) := by ring
      _ = (2 : ℂ) ^ (-2 * b) *
            ((u : ℂ) ^ ((a + 1) / 2 - b - 1) * (1 - (u : ℂ)) ^ (b - 1)) := by
          rw [h2_prod, hu_prod, h1pr_prod, h1u_prod]; ring
  have hab_pos : 0 < ((a + 1) / 2 - b).re := by
    have : ((a + 1) / 2 - b).re = (1 + a - 2 * b).re / 2 := by
      simp only [sub_re, div_ofNat_re, add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul,
        sub_zero]
      ring
    linarith
  have ha1_pos : 0 < (1 + a).re := by
    have : (1 + a).re = (1 + a - 2 * b).re + 2 * b.re := by
      simp only [sub_re, add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
      ring
    linarith
  have ha2_pos : 0 < (1 + a / 2).re := by
    simp only [add_re, one_re, div_ofNat_re] at ha1_pos ⊢
    linarith
  rw [hsub, _root_.Complex.betaIntegral_eq_Gamma_mul_div _ _ hab_pos hb]
  have hdup1 := _root_.Complex.Gamma_mul_Gamma_add_half ((a + 1) / 2)
  have hdup2 := _root_.Complex.Gamma_mul_Gamma_add_half ((1 + a - 2 * b) / 2)
  rw [show 2 * ((a + 1) / 2) = 1 + a by ring,
    show (a + 1) / 2 + 1 / 2 = 1 + a / 2 by ring,
    show 1 - (1 + a) = -a by ring] at hdup1
  rw [show 2 * ((1 + a - 2 * b) / 2) = 1 + a - 2 * b by ring,
    show (1 + a - 2 * b) / 2 + 1 / 2 = 1 + a / 2 - b by ring,
    show (1 + a - 2 * b) / 2 = (a + 1) / 2 - b by ring,
    show 1 - (1 + a - 2 * b) = 2 * b - a by ring] at hdup2
  have hGb_ne : Gamma b ≠ 0 := Gamma_ne_zero_of_re_pos hb
  have hGab_ne : Gamma ((a + 1) / 2 - b) ≠ 0 := Gamma_ne_zero_of_re_pos hab_pos
  have hGa2_ne : Gamma (1 + a / 2) ≠ 0 := Gamma_ne_zero_of_re_pos ha2_pos
  have hpi_ne : (_root_.Complex.ofReal (Real.sqrt Real.pi) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGhalf_eq : Gamma ((a + 1) / 2) =
      Gamma (1 + a) * (2 : ℂ) ^ (-a) * _root_.Complex.ofReal (Real.sqrt Real.pi) /
        Gamma (1 + a / 2) := by
    rw [eq_div_iff hGa2_ne, ← hdup1]
  have hG12b_eq : Gamma (1 + a - 2 * b) =
      Gamma ((a + 1) / 2 - b) * Gamma (1 + a / 2 - b) * (2 : ℂ) ^ (a - 2 * b) /
        _root_.Complex.ofReal (Real.sqrt Real.pi) := by
    rw [eq_div_iff hpi_ne]
    calc
      Gamma (1 + a - 2 * b) * _root_.Complex.ofReal (Real.sqrt Real.pi)
        = Gamma (1 + a - 2 * b) * ((2 : ℂ) ^ (2 * b - a) * (2 : ℂ) ^ (a - 2 * b)) *
            _root_.Complex.ofReal (Real.sqrt Real.pi) := by
          rw [← cpow_add _ _ two_ne_zero, show 2 * b - a + (a - 2 * b) = 0 by ring, cpow_zero,
            mul_one]
      _ = (Gamma (1 + a - 2 * b) * (2 : ℂ) ^ (2 * b - a) *
            _root_.Complex.ofReal (Real.sqrt Real.pi)) * (2 : ℂ) ^ (a - 2 * b) := by ring
      _ = Gamma ((a + 1) / 2 - b) * Gamma (1 + a / 2 - b) * (2 : ℂ) ^ (a - 2 * b) := by
          rw [← hdup2]
  have hsimpl1 : 1 + a - b - b = 1 + a - 2 * b := by ring
  have hsimpl2 : (a + 1) / 2 - b + b = (a + 1) / 2 := by ring
  rw [hsimpl1, hsimpl2, hGhalf_eq, hG12b_eq, mul_inv, div_eq_mul_inv]
  have hpow_rel : (2 : ℂ) ^ (-2 * b) = (2 : ℂ) ^ (-a) * (2 : ℂ) ^ (a - 2 * b) := by
    rw [← cpow_add _ _ two_ne_zero]; congr 1; ring
  have h2a_ne : (2 : ℂ) ^ (-a) ≠ 0 := by
    rw [cpow_def_of_ne_zero two_ne_zero]; exact exp_ne_zero _
  have h2ab_ne : (2 : ℂ) ^ (a - 2 * b) ≠ 0 := by
    rw [cpow_def_of_ne_zero two_ne_zero]; exact exp_ne_zero _
  have hinv_block1 :
      (Gamma (1 + a) * (2 : ℂ) ^ (-a) * _root_.Complex.ofReal (Real.sqrt Real.pi) /
        Gamma (1 + a / 2))⁻¹ =
      (Gamma (1 + a))⁻¹ * ((2 : ℂ) ^ (-a))⁻¹ *
        (_root_.Complex.ofReal (Real.sqrt Real.pi))⁻¹ * Gamma (1 + a / 2) := by
    rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv, inv_inv]
  have hinv_block2 :
      (Gamma ((a + 1) / 2 - b) * Gamma (1 + a / 2 - b) * (2 : ℂ) ^ (a - 2 * b) /
        _root_.Complex.ofReal (Real.sqrt Real.pi))⁻¹ =
      (Gamma ((a + 1) / 2 - b))⁻¹ * (Gamma (1 + a / 2 - b))⁻¹ *
        ((2 : ℂ) ^ (a - 2 * b))⁻¹ * _root_.Complex.ofReal (Real.sqrt Real.pi) := by
    rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv, inv_inv]
  calc
    (Gamma b)⁻¹ *
        ((Gamma ((a + 1) / 2 - b) * Gamma (1 + a / 2 - b) * (2 : ℂ) ^ (a - 2 * b) /
          _root_.Complex.ofReal (Real.sqrt Real.pi)))⁻¹ *
        ((2 : ℂ) ^ (-2 * b) *
          (Gamma ((a + 1) / 2 - b) * Gamma b *
            (Gamma (1 + a) * (2 : ℂ) ^ (-a) * _root_.Complex.ofReal (Real.sqrt Real.pi) /
              Gamma (1 + a / 2))⁻¹))
      = (2 : ℂ) ^ (-2 * b) * Gamma ((a + 1) / 2 - b) *
          (Gamma b * (Gamma b)⁻¹) *
          (Gamma (1 + a) * (2 : ℂ) ^ (-a) * _root_.Complex.ofReal (Real.sqrt Real.pi) /
            Gamma (1 + a / 2))⁻¹ *
          ((Gamma ((a + 1) / 2 - b) * Gamma (1 + a / 2 - b) * (2 : ℂ) ^ (a - 2 * b) /
            _root_.Complex.ofReal (Real.sqrt Real.pi)))⁻¹ := by ring
    _ = ((2 : ℂ) ^ (-a) * (2 : ℂ) ^ (a - 2 * b)) * Gamma ((a + 1) / 2 - b) *
          ((Gamma (1 + a))⁻¹ * ((2 : ℂ) ^ (-a))⁻¹ *
            (_root_.Complex.ofReal (Real.sqrt Real.pi))⁻¹ * Gamma (1 + a / 2)) *
          ((Gamma ((a + 1) / 2 - b))⁻¹ * (Gamma (1 + a / 2 - b))⁻¹ *
            ((2 : ℂ) ^ (a - 2 * b))⁻¹ * _root_.Complex.ofReal (Real.sqrt Real.pi)) := by
        rw [mul_inv_cancel₀ hGb_ne, mul_one, hpow_rel, hinv_block1, hinv_block2]
    _ = ((2 : ℂ) ^ (-a) * ((2 : ℂ) ^ (-a))⁻¹) *
          ((2 : ℂ) ^ (a - 2 * b) * ((2 : ℂ) ^ (a - 2 * b))⁻¹) *
          (Gamma ((a + 1) / 2 - b) * (Gamma ((a + 1) / 2 - b))⁻¹) *
          (_root_.Complex.ofReal (Real.sqrt Real.pi) *
            (_root_.Complex.ofReal (Real.sqrt Real.pi))⁻¹) *
          (Gamma (1 + a / 2) * (Gamma (1 + a))⁻¹ * (Gamma (1 + a / 2 - b))⁻¹) := by ring
    _ = Gamma (1 + a / 2) * (Gamma (1 + a))⁻¹ * (Gamma (1 + a / 2 - b))⁻¹ := by
        rw [mul_inv_cancel₀ h2a_ne, mul_inv_cancel₀ h2ab_ne,
          mul_inv_cancel₀ hGab_ne, mul_inv_cancel₀ hpi_ne]
        ring

/-- **Pole-free Kummer summation identity** at `z = -1`: for all complex `a, b : ℂ`,
`(Γ(1 + a / 2))⁻¹ * PaperLib.Complex.regularizedGaussHGFunCut a b (1 + a - b) (-1) =`
`(Γ(1 + a))⁻¹ * (Γ(1 + a / 2 - b))⁻¹`. -/
theorem regularizedGaussHGFunCut_neg_one_of_sub_eq_one_mul (a b : ℂ) :
    (Gamma (1 + a / 2))⁻¹ * regularizedGaussHGFunCut a b (1 + a - b) (-1) =
      (Gamma (1 + a))⁻¹ * (Gamma (1 + a / 2 - b))⁻¹ := by
  have h_for_re_pos : ∀ a₀ : ℂ, 0 < a₀.re → ∀ b₀ : ℂ,
      regularizedGaussHGFunCut a₀ b₀ (1 + a₀ - b₀) (-1) =
        Gamma (1 + a₀ / 2) * (Gamma (1 + a₀))⁻¹ * (Gamma (1 + a₀ / 2 - b₀))⁻¹ := by
    intro a₀ ha₀ b₀
    have hL : AnalyticOnNhd ℂ
        (fun w ↦ regularizedGaussHGFunCut a₀ w (1 + a₀ - w) (-1)) Set.univ :=
      analyticOnNhd_univ_iff_differentiable.mpr
        (differentiable_regularizedGaussHGFunCut_comp (differentiable_const a₀) differentiable_id
          ((differentiable_const (1 + a₀)).sub differentiable_id) neg_one_mem_cutPlane)
    have hR : AnalyticOnNhd ℂ
        (fun w ↦ Gamma (1 + a₀ / 2) * (Gamma (1 + a₀))⁻¹ * (Gamma (1 + a₀ / 2 - w))⁻¹)
        Set.univ := by
      rw [analyticOnNhd_univ_iff_differentiable]
      exact (differentiable_const _).mul
        (differentiable_one_div_Gamma.comp
          ((differentiable_const (1 + a₀ / 2)).sub differentiable_id))
    let w₀ : ℂ := (((min 1 (a₀.re / 2) / 2 : ℝ)) : ℂ)
    have hw₀_pos : 0 < w₀.re := by
      dsimp only [w₀]; simp only [ofReal_re]; positivity
    have hw₀_cb : 0 < (1 + a₀ - 2 * w₀).re := by
      dsimp only [w₀]
      simp only [sub_re, add_re, one_re, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
        zero_mul, sub_zero]
      have hmin : min 1 (a₀.re / 2) ≤ a₀.re / 2 := min_le_right _ _
      linarith
    have hopen : IsOpen {w : ℂ | 0 < w.re ∧ 0 < (1 + a₀ - 2 * w).re} :=
      (isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_const
          (continuous_re.comp ((differentiable_const (1 + a₀)).sub
            ((differentiable_id (𝕜 := ℂ)).const_mul (2 : ℂ))).continuous))
    refine hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_univ
      (Set.mem_univ w₀) ?_ (Set.mem_univ b₀)
    filter_upwards [hopen.mem_nhds ⟨hw₀_pos, hw₀_cb⟩] with w hw
    exact regularizedGaussHGFunCut_neg_one_of_re_pos hw.1 hw.2
  have hL : AnalyticOnNhd ℂ
      (fun z ↦ (Gamma (1 + z / 2))⁻¹ * regularizedGaussHGFunCut z b (1 + z - b) (-1))
      Set.univ := by
    rw [analyticOnNhd_univ_iff_differentiable]
    have hfc : Differentiable ℂ (fun z : ℂ ↦ 1 + z - b) :=
      ((differentiable_const (1 : ℂ)).add differentiable_id).sub (differentiable_const b)
    exact (differentiable_one_div_Gamma.comp
      ((differentiable_const (1 : ℂ)).add (differentiable_id.div_const 2))).mul
      (differentiable_regularizedGaussHGFunCut_comp differentiable_id (differentiable_const b)
        hfc neg_one_mem_cutPlane)
  have hR : AnalyticOnNhd ℂ
      (fun z ↦ (Gamma (1 + z))⁻¹ * (Gamma (1 + z / 2 - b))⁻¹) Set.univ := by
    rw [analyticOnNhd_univ_iff_differentiable]
    exact (differentiable_one_div_Gamma.comp
      ((differentiable_const (1 : ℂ)).add differentiable_id)).mul
      (differentiable_one_div_Gamma.comp
        (((differentiable_const (1 : ℂ)).add (differentiable_id.div_const 2)).sub
          (differentiable_const b)))
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  refine hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_univ
    (Set.mem_univ (1 : ℂ)) ?_ (Set.mem_univ a)
  filter_upwards [hopen.mem_nhds (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re})] with z hz
  rw [h_for_re_pos z hz b]
  have hG : Gamma (1 + z / 2) ≠ 0 := by
    refine Gamma_ne_zero_of_re_pos ?_
    simp only [add_re, one_re, div_ofNat_re]
    linarith
  calc
    (Gamma (1 + z / 2))⁻¹ * (Gamma (1 + z / 2) * (Gamma (1 + z))⁻¹ * (Gamma (1 + z / 2 - b))⁻¹)
      = ((Gamma (1 + z / 2))⁻¹ * Gamma (1 + z / 2)) *
          ((Gamma (1 + z))⁻¹ * (Gamma (1 + z / 2 - b))⁻¹) := by ring
    _ = (Gamma (1 + z))⁻¹ * (Gamma (1 + z / 2 - b))⁻¹ := by
        rw [inv_mul_cancel₀ hG, one_mul]

/-- **Kummer's summation theorem** at `z = -1`: whenever `1 + a / 2 ∉ -ℕ`,
`PaperLib.Complex.regularizedGaussHGFunCut a b (1 + a - b) (-1) =`
`Γ(1 + a / 2) / (Γ(1 + a) * Γ(1 + a / 2 - b))`. -/
theorem regularizedGaussHGFunCut_neg_one_of_sub_eq_one {a b : ℂ}
    (ha : ∀ m : ℕ, 1 + a / 2 ≠ -(m : ℂ)) :
    regularizedGaussHGFunCut a b (1 + a - b) (-1) =
      Gamma (1 + a / 2) * (Gamma (1 + a))⁻¹ * (Gamma (1 + a / 2 - b))⁻¹ := by
  have hG : Gamma (1 + a / 2) ≠ 0 := Gamma_ne_zero ha
  calc
    regularizedGaussHGFunCut a b (1 + a - b) (-1)
      = Gamma (1 + a / 2) *
          ((Gamma (1 + a / 2))⁻¹ * regularizedGaussHGFunCut a b (1 + a - b) (-1)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hG, one_mul]
    _ = Gamma (1 + a / 2) * ((Gamma (1 + a))⁻¹ * (Gamma (1 + a / 2 - b))⁻¹) := by
        rw [regularizedGaussHGFunCut_neg_one_of_sub_eq_one_mul]
    _ = Gamma (1 + a / 2) * (Gamma (1 + a))⁻¹ * (Gamma (1 + a / 2 - b))⁻¹ := by ring

/-! ### 4. Ferrers Function of the First Kind `ferrersP` and Associated Legendre ODE -/

/-- The **Ferrers function of the first kind** $\mathsf{P}_\nu^\mu(x)$ of complex degree $\nu$
and order $\mu$ on $\mathbb{C} \setminus ((-\infty, -1] \cup [1, \infty))$ (DLMF §14.3.1):
$$\mathsf{P}_\nu^\mu(x) = \left(\frac{1 + x}{1 - x}\right)^{\mu / 2}
  \mathbf{F}_{\mathrm{cut}}\!\left(\nu + 1, -\nu;\, 1 - \mu;\, \frac{1 - x}{2}\right).$$ -/
def ferrersP (ν μ x : ℂ) : ℂ :=
  ((1 + x) / (1 - x)) ^ (μ / 2) *
    regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ) ((1 - x) / 2)

/-- Definitional unfolding of `PaperLib.Complex.ferrersP`. -/
lemma ferrersP_def (ν μ x : ℂ) :
    ferrersP ν μ x =
      ((1 + x) / (1 - x)) ^ (μ / 2) *
        regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ) ((1 - x) / 2) := by rfl

/-- Evaluation at degree $\nu = 0$: $\mathsf{P}_0^\mu(x) = \frac{1}{\Gamma(1 - \mu)}
\left(\frac{1 + x}{1 - x}\right)^{\mu / 2}$ for all
$x \in \mathrm{PaperLib.Complex.ferrersDomain}$. -/
@[simp]
theorem ferrersP_zero_left (μ : ℂ) {x : ℂ} (hx : x ∈ ferrersDomain) :
    ferrersP 0 μ x = ((1 + x) / (1 - x)) ^ (μ / 2) * (Gamma (1 - μ))⁻¹ := by
  rw [ferrersP_def, zero_add, neg_zero]
  have h1 : regularizedGaussHGFunCut 1 0 (1 - μ) ((1 - x) / 2) = (Gamma (1 - μ))⁻¹ := by
    refine (eqOn_regularizedGaussHGFunCut_of_analyticOnNhd
      (analyticOnNhd_const (v := (Gamma (1 - μ))⁻¹)) (fun w hw ↦ ?_)
      (one_sub_div_two_mem_cutPlane hx)).symm
    have hs : HasSum (fun n : ℕ ↦ (regularizedGaussHGFunSeries 1 0 (1 - μ)).coeff n * w ^ n)
        (Gamma (1 - μ))⁻¹ := by
      convert hasSum_single 0 (fun n hn ↦ ?_) using 1
      · simp [coeff_regularizedGaussHGFunSeries]
      · simp [coeff_regularizedGaussHGFunSeries, Nat.pos_of_ne_zero hn]
    have hmem : w ∈ Metric.eball (0 : ℂ) (regularizedGaussHGFunSeries 1 0 (1 - μ)).radius :=
      Metric.eball_subset_eball (radius_regularizedGaussHGFunSeries_ge_one 1 0 (1 - μ))
        (by rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hw)
    have hsum := ((regularizedGaussHGFunSeries 1 0 (1 - μ)).hasSum hmem).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_fin,
        smul_eq_mul, mul_comm]
    change (Gamma (1 - μ))⁻¹ = (regularizedGaussHGFunSeries 1 0 (1 - μ)).sum w
    exact hs.unique hsum
  rw [h1]

/-- Normalization at $\nu = \mu = 0$: $\mathsf{P}_0^0(x) = 1$ on
`PaperLib.Complex.ferrersDomain`. -/
theorem ferrersP_zero_zero {x : ℂ} (hx : x ∈ ferrersDomain) :
    ferrersP 0 0 x = 1 := by
  simp [ferrersP_zero_left 0 hx]

/-- Specialization at order $\mu = 0$ (Legendre function):
$\mathsf{P}_\nu^0(x) = \mathbf{F}_{\mathrm{cut}}(\nu + 1, -\nu; 1; \frac{1 - x}{2})$. -/
@[simp]
theorem ferrersP_zero_right (ν x : ℂ) :
    ferrersP ν 0 x = regularizedGaussHGFunCut (ν + 1) (-ν) 1 ((1 - x) / 2) := by
  simp [ferrersP_def]

/-- Exact evaluation of $\mathsf{P}_\nu^\mu(0)$:
$$\mathsf{P}_\nu^\mu(0) = \frac{\sqrt{\pi}\,2^\mu}
  {\Gamma(\frac{1 - \nu - \mu}{2})\,\Gamma(\frac{2 + \nu - \mu}{2})}.$$ -/
theorem ferrersP_at_zero (ν μ : ℂ) :
    ferrersP ν μ 0 =
      _root_.Complex.ofReal (Real.sqrt Real.pi) * (2 : ℂ) ^ μ *
        (Gamma ((1 - ν - μ) / 2))⁻¹ * (Gamma ((2 + ν - μ) / 2))⁻¹ := by
  rw [ferrersP_def, add_zero, sub_zero, div_one, one_cpow, one_mul]
  have hneg : -ν = 1 - (ν + 1) := by ring
  rw [hneg, regularizedGaussHGFunCut_half_of_add_eq_one (ν + 1) (1 - μ)]
  have h1 : 1 - (1 - μ) = μ := by ring
  have h2 : (1 - μ + (ν + 1)) / 2 = (2 + ν - μ) / 2 := by ring
  have h3 : (1 - μ + 1 - (ν + 1)) / 2 = (1 - ν - μ) / 2 := by ring
  rw [h1, h2, h3]
  ring

/-- For fixed $\nu, \mu \in \mathbb{C}$, $x \mapsto \mathsf{P}_\nu^\mu(x)$ is complex-analytic on
`PaperLib.Complex.ferrersDomain`. -/
theorem analyticOnNhd_ferrersP (ν μ : ℂ) :
    AnalyticOnNhd ℂ (ferrersP ν μ) ferrersDomain := by
  refine DifferentiableOn.analyticOnNhd (fun x hx ↦ ?_) isOpen_ferrersDomain
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ ((1 + w) / (1 - w)) ^ (μ / 2)) x := by
    have hq : DifferentiableAt ℂ (fun w : ℂ ↦ (1 + w) / (1 - w)) x :=
      (differentiableAt_id.const_add 1).div
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) (slitPlane_ne_zero hx.2)
    exact hq.cpow_const (one_add_div_one_sub_mem_slitPlane hx)
  have h2 : DifferentiableAt ℂ
      (fun w : ℂ ↦ regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ) ((1 - w) / 2)) x :=
    ((analyticOnNhd_regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ) ((1 - x) / 2)
      (one_sub_div_two_mem_cutPlane hx)).differentiableAt).comp x
      (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).div_const 2)
  exact (h1.mul h2).differentiableWithinAt

/-- For fixed $\mu \in \mathbb{C}$ and $x \in \mathrm{PaperLib.Complex.ferrersDomain}$,
$\nu \mapsto \mathsf{P}_\nu^\mu(x)$ is entire. -/
theorem analyticOnNhd_ferrersP_nu (μ : ℂ) {x : ℂ} (hx : x ∈ ferrersDomain) :
    AnalyticOnNhd ℂ (fun ν ↦ ferrersP ν μ x) Set.univ := by
  rw [analyticOnNhd_univ_iff_differentiable]
  exact (differentiable_const _).mul
    (differentiable_regularizedGaussHGFunCut_comp
      (differentiable_id.add (differentiable_const 1)) differentiable_id.neg
      (differentiable_const (1 - μ)) (one_sub_div_two_mem_cutPlane hx))

/-- For fixed $\nu \in \mathbb{C}$ and $x \in \mathrm{PaperLib.Complex.ferrersDomain}$,
$\mu \mapsto \mathsf{P}_\nu^\mu(x)$ is entire. -/
theorem analyticOnNhd_ferrersP_mu (ν : ℂ) {x : ℂ} (hx : x ∈ ferrersDomain) :
    AnalyticOnNhd ℂ (fun μ ↦ ferrersP ν μ x) Set.univ := by
  rw [analyticOnNhd_univ_iff_differentiable]
  have hq_ne : (1 + x) / (1 - x) ≠ 0 := slitPlane_ne_zero (one_add_div_one_sub_mem_slitPlane hx)
  refine ((differentiable_id.div_const 2).const_cpow (Or.inl hq_ne)).mul ?_
  exact differentiable_regularizedGaussHGFunCut_comp
    (differentiable_const (ν + 1)) (differentiable_const (-ν))
    ((differentiable_const (1 : ℂ)).sub differentiable_id) (one_sub_div_two_mem_cutPlane hx)

/-- **Associated Legendre differential equation** for $\mathsf{P}_\nu^\mu(x)$ on
`PaperLib.Complex.ferrersDomain`:
$$(1 - x^2)\,\frac{d^2}{dx^2}\mathsf{P}_\nu^\mu(x) - 2x\,\frac{d}{dx}\mathsf{P}_\nu^\mu(x) +
  \left(\nu(\nu + 1) - \frac{\mu^2}{1 - x^2}\right)\mathsf{P}_\nu^\mu(x) = 0.$$ -/
theorem ferrersP_ode (ν μ : ℂ) {x : ℂ} (hx : x ∈ ferrersDomain) :
    (1 - x ^ 2) * deriv (deriv (ferrersP ν μ)) x - 2 * x * deriv (ferrersP ν μ) x +
      (ν * (ν + 1) - μ ^ 2 / (1 - x ^ 2)) * ferrersP ν μ x = 0 := by
  let P : ℂ → ℂ := fun w ↦ ((1 + w) / (1 - w)) ^ (μ / 2)
  let F : ℂ → ℂ := regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ)
  let G : ℂ → ℂ := fun w ↦ F ((1 - w) / 2)
  have hP_an : AnalyticOnNhd ℂ P ferrersDomain := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) isOpen_ferrersDomain
    exact (((differentiableAt_id.const_add 1).div
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
      (slitPlane_ne_zero hw.2)).cpow_const
      (one_add_div_one_sub_mem_slitPlane hw)).differentiableWithinAt
  have hG_an : AnalyticOnNhd ℂ G ferrersDomain := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) isOpen_ferrersDomain
    exact (((analyticOnNhd_regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ) ((1 - w) / 2)
      (one_sub_div_two_mem_cutPlane hw)).differentiableAt).comp w
      (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).div_const
        2)).differentiableWithinAt
  have hP_deriv : ∀ w ∈ ferrersDomain,
      HasDerivAt P ((μ / (1 - w ^ 2)) * P w) w := by
    intro w hw
    have h1w : 1 - w ≠ 0 := slitPlane_ne_zero hw.2
    have h1pw : 1 + w ≠ 0 := slitPlane_ne_zero hw.1
    have h1w2 : 1 - w ^ 2 ≠ 0 := slitPlane_ne_zero (one_sub_sq_mem_slitPlane hw)
    have hq : HasDerivAt (fun t : ℂ ↦ (1 + t) / (1 - t)) (2 / (1 - w) ^ 2) w := by
      have hd := ((hasDerivAt_id w).const_add 1).div ((hasDerivAt_id w).const_sub 1) h1w
      refine hd.congr_deriv ?_
      simp only [id_eq]
      field_simp [h1w]
      ring
    have hcp := hq.cpow_const (c := μ / 2) (one_add_div_one_sub_mem_slitPlane hw)
    refine hcp.congr_deriv ?_
    dsimp only [P]
    have hq_ne : (1 + w) / (1 - w) ≠ 0 := slitPlane_ne_zero (one_add_div_one_sub_mem_slitPlane hw)
    have hcp_rel : ((1 + w) / (1 - w)) ^ (μ / 2 - 1) =
        ((1 + w) / (1 - w)) ^ (μ / 2) * ((1 - w) / (1 + w)) := by
      have hsub : μ / 2 - 1 = μ / 2 + (-1 : ℂ) := by ring
      rw [hsub, cpow_add _ _ hq_ne, cpow_neg_one, inv_div]
    rw [hcp_rel]
    have h1w2_fac : 1 - w ^ 2 = (1 + w) * (1 - w) := by ring
    rw [h1w2_fac] at h1w2 ⊢
    field_simp [h1w, h1pw]
  have hP_deriv2 : ∀ w ∈ ferrersDomain,
      HasDerivAt (deriv P) ((μ * (μ + 2 * w) / (1 - w ^ 2) ^ 2) * P w) w := by
    intro w hw
    have h1w2 : 1 - w ^ 2 ≠ 0 := slitPlane_ne_zero (one_sub_sq_mem_slitPlane hw)
    have hev : deriv P =ᶠ[𝓝 w] fun t ↦ (μ / (1 - t ^ 2)) * P t := by
      filter_upwards [isOpen_ferrersDomain.mem_nhds hw] with t ht
      exact (hP_deriv t ht).deriv
    have hd_coeff : HasDerivAt (fun t : ℂ ↦ μ / (1 - t ^ 2))
        (2 * μ * w / (1 - w ^ 2) ^ 2) w := by
      have hden : HasDerivAt (fun t : ℂ ↦ 1 - t ^ 2) (-(2 * w)) w := by
        simpa using ((hasDerivAt_pow 2 w).const_sub 1)
      refine ((hasDerivAt_const w μ).div hden h1w2).congr_deriv ?_
      field_simp [h1w2]; ring
    refine ((hd_coeff.mul (hP_deriv w hw)).congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp [h1w2]; ring
  have hG_deriv : ∀ w ∈ ferrersDomain,
      HasDerivAt G (-(1 / 2 : ℂ) * deriv F ((1 - w) / 2)) w := by
    intro w hw
    have hF := ((analyticOnNhd_regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ) ((1 - w) / 2)
      (one_sub_div_two_mem_cutPlane hw)).differentiableAt).hasDerivAt
    have hz : HasDerivAt (fun t : ℂ ↦ (1 - t) / 2) (-(1 / 2 : ℂ)) w :=
      (((hasDerivAt_id w).const_sub 1).div_const (2 : ℂ)).congr_deriv (by ring)
    refine (hF.comp w hz).congr_deriv ?_
    ring
  have hG_deriv2 : ∀ w ∈ ferrersDomain,
      HasDerivAt (deriv G) ((1 / 4 : ℂ) * deriv (deriv F) ((1 - w) / 2)) w := by
    intro w hw
    have hev : deriv G =ᶠ[𝓝 w] fun t ↦ -(1 / 2 : ℂ) * deriv F ((1 - t) / 2) := by
      filter_upwards [isOpen_ferrersDomain.mem_nhds hw] with t ht
      exact (hG_deriv t ht).deriv
    have hF' := ((analyticOnNhd_regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ)).deriv
      ((1 - w) / 2) (one_sub_div_two_mem_cutPlane hw)).differentiableAt.hasDerivAt
    have hz : HasDerivAt (fun t : ℂ ↦ (1 - t) / 2) (-(1 / 2 : ℂ)) w :=
      (((hasDerivAt_id w).const_sub 1).div_const (2 : ℂ)).congr_deriv (by ring)
    refine (((hF'.comp w hz).const_mul (-(1 / 2 : ℂ))).congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  have h1 : ∀ w ∈ ferrersDomain,
      HasDerivAt (ferrersP ν μ)
        ((μ / (1 - w ^ 2)) * P w * G w + P w * (-(1 / 2 : ℂ) * deriv F ((1 - w) / 2))) w := by
    intro w hw
    change HasDerivAt (fun t ↦ P t * G t) _ w
    exact (hP_deriv w hw).mul (hG_deriv w hw)
  have hev1 : deriv (ferrersP ν μ) =ᶠ[𝓝 x]
      fun w ↦ deriv P w * G w + P w * deriv G w := by
    filter_upwards [isOpen_ferrersDomain.mem_nhds hx] with w hw
    have hprod : HasDerivAt (fun t ↦ P t * G t) (deriv P w * G w + P w * deriv G w) w :=
      ((hP_an w hw).differentiableAt.hasDerivAt).mul ((hG_an w hw).differentiableAt.hasDerivAt)
    exact hprod.deriv
  have h2 : HasDerivAt (deriv (ferrersP ν μ))
      ((μ * (μ + 2 * x) / (1 - x ^ 2) ^ 2) * P x * G x +
        2 * ((μ / (1 - x ^ 2)) * P x) * (-(1 / 2 : ℂ) * deriv F ((1 - x) / 2)) +
        P x * ((1 / 4 : ℂ) * deriv (deriv F) ((1 - x) / 2))) x := by
    have hd := (((hP_deriv2 x hx).mul ((hG_an x hx).differentiableAt.hasDerivAt)).add
      (((hP_an x hx).differentiableAt.hasDerivAt).mul (hG_deriv2 x hx))).congr_of_eventuallyEq hev1
    refine hd.congr_deriv ?_
    rw [(hP_deriv x hx).deriv, (hG_deriv x hx).deriv]
    ring
  have h1x2 : 1 - x ^ 2 ≠ 0 := slitPlane_ne_zero (one_sub_sq_mem_slitPlane hx)
  have hode_F := regularizedGaussHGFunCut_ode (ν + 1) (-ν) (1 - μ) (one_sub_div_two_mem_cutPlane hx)
  change ((1 - x) / 2) * (1 - (1 - x) / 2) * deriv (deriv F) ((1 - x) / 2) +
    (1 - μ - (ν + 1 + -ν + 1) * ((1 - x) / 2)) * deriv F ((1 - x) / 2) -
    (ν + 1) * (-ν) * F ((1 - x) / 2) = 0 at hode_F
  rw [(h1 x hx).deriv, h2.deriv]
  change (1 - x ^ 2) *
      ((μ * (μ + 2 * x) / (1 - x ^ 2) ^ 2) * P x * G x +
        2 * ((μ / (1 - x ^ 2)) * P x) * (-(1 / 2 : ℂ) * deriv F ((1 - x) / 2)) +
        P x * ((1 / 4 : ℂ) * deriv (deriv F) ((1 - x) / 2))) -
    2 * x * ((μ / (1 - x ^ 2)) * P x * G x + P x * (-(1 / 2 : ℂ) * deriv F ((1 - x) / 2))) +
    (ν * (ν + 1) - μ ^ 2 / (1 - x ^ 2)) * (P x * F ((1 - x) / 2)) = 0
  have hG_eq : G x = F ((1 - x) / 2) := rfl
  rw [hG_eq]
  have halg :
      (1 - x ^ 2) *
          ((μ * (μ + 2 * x) / (1 - x ^ 2) ^ 2) * P x * F ((1 - x) / 2) +
            2 * ((μ / (1 - x ^ 2)) * P x) * (-(1 / 2 : ℂ) * deriv F ((1 - x) / 2)) +
            P x * ((1 / 4 : ℂ) * deriv (deriv F) ((1 - x) / 2))) -
        2 * x * ((μ / (1 - x ^ 2)) * P x * F ((1 - x) / 2) +
          P x * (-(1 / 2 : ℂ) * deriv F ((1 - x) / 2))) +
        (ν * (ν + 1) - μ ^ 2 / (1 - x ^ 2)) * (P x * F ((1 - x) / 2)) =
      P x * (((1 - x) / 2) * (1 - (1 - x) / 2) * deriv (deriv F) ((1 - x) / 2) +
        (1 - μ - (ν + 1 + -ν + 1) * ((1 - x) / 2)) * deriv F ((1 - x) / 2) -
        (ν + 1) * (-ν) * F ((1 - x) / 2)) := by
    field_simp [h1x2]
    ring
  rw [halg, hode_F, mul_zero]

end PaperLib.Complex

namespace PaperLib.Real

/-- The real **Ferrers function of the first kind** $\mathsf{P}_\nu^\mu(x)$ on $(-1, 1)$,
defined as the real part of `PaperLib.Complex.ferrersP ν μ x`. -/
noncomputable def ferrersP (ν μ x : ℝ) : ℝ :=
  (PaperLib.Complex.ferrersP ν μ x).re

/-- Definitional unfolding of `PaperLib.Real.ferrersP`. -/
lemma ferrersP_def (ν μ x : ℝ) :
    PaperLib.Real.ferrersP ν μ x = (PaperLib.Complex.ferrersP ν μ x).re := by rfl

end PaperLib.Real

end
