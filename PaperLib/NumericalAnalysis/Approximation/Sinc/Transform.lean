module

public import PaperLib.NumericalAnalysis.Quadrature.SincQuadrature
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Single-Exponential Conformal Strip Transformation and Endpoint Weights

This module develops the single-exponential ($\mathrm{SE}$) conformal strip transformation pulling a
finite interval $(a, b) \subset \mathbb{R}$ ($a < b$) back to $\mathbb{R}$, together with real and
complex affine endpoint basis weights, planar lens-domain characterization, interior and boundary
star-shaped and vertical-midpoint segment geometry, strip decay bounds, and uniform quadrature
step-sum bounds on horizontal strips $\mathcal{D}_d$ (`Quadrature.openStrip`) and
$\overline{\mathcal{D}_d}$ (`Quadrature.closedStrip`).

## Main declarations

- `Sinc.endptWeightLeft`, `Sinc.endptWeightRight`, `Sinc.complexEndptWeightLeft`,
  `Sinc.complexEndptWeightRight`: real and complex affine endpoint weights on $[a, b]$.
- `Sinc.seReal`, `Sinc.seTransform`, `Sinc.seInv`, `Sinc.seComplexInv`, `Sinc.seDeriv`,
  `Sinc.seComplexDeriv`, `Sinc.seDomain`: the $\mathrm{SE}$ transformation, its real and complex
  inverses, derivatives, and planar lens domain $\psi^{\mathrm{SE}}(\mathcal{D}_d)$.
- `Sinc.mem_seDomain_iff`, `Sinc.seDomain_starShaped_left`, `Sinc.seDomain_starShaped_right`,
  `Sinc.seDomain_vertical_midpoint`, `Sinc.seDomain_closure_segment_left`,
  `Sinc.seDomain_closure_segment_right`, `Sinc.seDomain_closure_vertical_midpoint`: conformal
  sector characterization, both-endpoint star-shapedness, vertical-midpoint segment inclusion, and
  open-segment inclusions from boundary points of $\overline{\psi^{\mathrm{SE}}(\mathcal{D}_d)}$.
- `Sinc.norm_seTransform_sub_left_le`, `Sinc.norm_right_sub_seTransform_le`,
  `Sinc.norm_seComplexDeriv_le`, `Sinc.norm_mul_seComplexDeriv_le_of_endpoint_rpow`,
  `Sinc.seDeriv_step_sum_le`: single-exponential strip decay and uniform grid step-sum bounds.

## References

* Tomoaki Okayama, *Improvement of Sinc-collocation methods for Volterra-Fredholm integral
  equations of the second kind and their theoretical analysis*, arXiv:2503.11569 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Sinc

open Complex Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Endpoint Affine Weights -/

/-- Left affine endpoint weight $\omega_a(t) = (b - t) / (b - a)$ on $\mathbb{R}$. -/
def endptWeightLeft (a b t : ℝ) : ℝ := (b - t) / (b - a)

/-- Right affine endpoint weight $\omega_b(t) = (t - a) / (b - a)$ on $\mathbb{R}$. -/
def endptWeightRight (a b t : ℝ) : ℝ := (t - a) / (b - a)

/-- Complex left affine endpoint weight $\omega_a(z) = (b - z) / (b - a)$ on $\mathbb{C}$. -/
def complexEndptWeightLeft (a b : ℝ) (z : ℂ) : ℂ := ((b : ℂ) - z) / ((b : ℂ) - a)

/-- Complex right affine endpoint weight $\omega_b(z) = (z - a) / (b - a)$ on $\mathbb{C}$. -/
def complexEndptWeightRight (a b : ℝ) (z : ℂ) : ℂ := (z - a) / ((b : ℂ) - a)

theorem endptWeightLeft_def (a b t : ℝ) : endptWeightLeft a b t = (b - t) / (b - a) := by rfl

theorem endptWeightRight_def (a b t : ℝ) : endptWeightRight a b t = (t - a) / (b - a) := by rfl

theorem complexEndptWeightLeft_def (a b : ℝ) (z : ℂ) :
    complexEndptWeightLeft a b z = ((b : ℂ) - z) / ((b : ℂ) - a) := by rfl

theorem complexEndptWeightRight_def (a b : ℝ) (z : ℂ) :
    complexEndptWeightRight a b z = (z - a) / ((b : ℂ) - a) := by rfl

@[simp, grind =] theorem complexEndptWeightLeft_ofReal (a b t : ℝ) :
    complexEndptWeightLeft a b t = endptWeightLeft a b t := by
  simp [complexEndptWeightLeft, endptWeightLeft]

@[simp, grind =] theorem complexEndptWeightRight_ofReal (a b t : ℝ) :
    complexEndptWeightRight a b t = endptWeightRight a b t := by
  simp [complexEndptWeightRight, endptWeightRight]

/-- At the left endpoint $a < b$, $\omega_a(a) = 1$. -/
theorem endptWeightLeft_left {a b : ℝ} (hab : a < b) : endptWeightLeft a b a = 1 :=
  div_self (sub_ne_zero.mpr hab.ne')

@[simp, grind =] theorem endptWeightLeft_right (a b : ℝ) : endptWeightLeft a b b = 0 := by
  simp [endptWeightLeft]

@[simp, grind =] theorem endptWeightRight_left (a b : ℝ) : endptWeightRight a b a = 0 := by
  simp [endptWeightRight]

/-- At the right endpoint $a < b$, $\omega_b(b) = 1$. -/
theorem endptWeightRight_right {a b : ℝ} (hab : a < b) : endptWeightRight a b b = 1 :=
  div_self (sub_ne_zero.mpr hab.ne')

/-- Complex left weight at $z = a$ equals $1$ when $a < b$. -/
theorem complexEndptWeightLeft_left {a b : ℝ} (hab : a < b) :
    complexEndptWeightLeft a b a = 1 := by
  rw [complexEndptWeightLeft_ofReal, endptWeightLeft_left hab, ofReal_one]

/-- Complex left weight at $z = b$ equals $0$. -/
@[grind =] theorem complexEndptWeightLeft_right (a b : ℝ) :
    complexEndptWeightLeft a b b = 0 := by
  simp [complexEndptWeightLeft]

/-- Complex right weight at $z = a$ equals $0$. -/
@[grind =] theorem complexEndptWeightRight_left (a b : ℝ) :
    complexEndptWeightRight a b a = 0 := by
  simp [complexEndptWeightRight]

/-- Complex right weight at $z = b$ equals $1$ when $a < b$. -/
theorem complexEndptWeightRight_right {a b : ℝ} (hab : a < b) :
    complexEndptWeightRight a b b = 1 := by
  rw [complexEndptWeightRight_ofReal, endptWeightRight_right hab, ofReal_one]

/-- Partition of unity $\omega_a(t) + \omega_b(t) = 1$ on $\mathbb{R}$ for $a < b$. -/
theorem endptWeightLeft_add_right {a b : ℝ} (hab : a < b) (t : ℝ) :
    endptWeightLeft a b t + endptWeightRight a b t = 1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [endptWeightLeft_def, endptWeightRight_def]; field_simp [hba]; ring

/-- Partition of unity $\omega_a(z) + \omega_b(z) = 1$ on $\mathbb{C}$ for $a < b$. -/
theorem complexEndptWeightLeft_add_right {a b : ℝ} (hab : a < b) (z : ℂ) :
    complexEndptWeightLeft a b z + complexEndptWeightRight a b z = 1 := by
  have hba : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hab.ne')
  rw [complexEndptWeightLeft_def, complexEndptWeightRight_def]; field_simp [hba]; ring

/-- Affine barycentric reconstruction $a \omega_a(t) + b \omega_b(t) = t$ for $a < b$. -/
theorem mul_endptWeightLeft_add_mul_right {a b : ℝ} (hab : a < b) (t : ℝ) :
    a * endptWeightLeft a b t + b * endptWeightRight a b t = t := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [endptWeightLeft_def, endptWeightRight_def]; field_simp [hba]; ring

/-- Complex affine barycentric reconstruction $a \omega_a(z) + b \omega_b(z) = z$ for $a < b$. -/
theorem mul_complexEndptWeightLeft_add_mul_right {a b : ℝ} (hab : a < b) (z : ℂ) :
    (a : ℂ) * complexEndptWeightLeft a b z + (b : ℂ) * complexEndptWeightRight a b z = z := by
  have hba : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hab.ne')
  rw [complexEndptWeightLeft_def, complexEndptWeightRight_def]; field_simp [hba]; ring

/-- For $a < b$ and $t \in [a, b]$, $\omega_a(t) \in [0, 1]$. -/
theorem endptWeightLeft_mem_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    endptWeightLeft a b t ∈ Icc 0 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  exact ⟨div_nonneg (sub_nonneg.mpr ht.2) hba.le, (div_le_one hba).mpr (by linarith [ht.1])⟩

/-- For $a < b$ and $t \in [a, b]$, $\omega_b(t) \in [0, 1]$. -/
theorem endptWeightRight_mem_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    endptWeightRight a b t ∈ Icc 0 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hba.le, (div_le_one hba).mpr (by linarith [ht.2])⟩

/-- Continuity of the real left endpoint weight. -/
theorem continuous_endptWeightLeft (a b : ℝ) : Continuous (endptWeightLeft a b) := by
  unfold endptWeightLeft; fun_prop

/-- Continuity of the real right endpoint weight. -/
theorem continuous_endptWeightRight (a b : ℝ) : Continuous (endptWeightRight a b) := by
  unfold endptWeightRight; fun_prop

/-- Entire complex differentiability of `complexEndptWeightLeft`. -/
theorem differentiable_complexEndptWeightLeft (a b : ℝ) :
    Differentiable ℂ (complexEndptWeightLeft a b) := by
  unfold complexEndptWeightLeft; fun_prop

/-- Entire complex differentiability of `complexEndptWeightRight`. -/
theorem differentiable_complexEndptWeightRight (a b : ℝ) :
    Differentiable ℂ (complexEndptWeightRight a b) := by
  unfold complexEndptWeightRight; fun_prop

/-! ### Shared Private Strip, Sector, and Step-Sum Helpers -/

private lemma isConnected_openStrip {d : ℝ} (hd : 0 < d) :
    IsConnected (Quadrature.openStrip d) := by
  have hconv : Convex ℝ (Quadrature.openStrip d) := fun z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ hsum ↦ by
    rw [Quadrature.mem_openStrip_iff] at hz₁ hz₂ ⊢
    simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    have htri : |c₁ * z₁.im + c₂ * z₂.im| ≤ c₁ * |z₁.im| + c₂ * |z₂.im| := by
      simpa [abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂] using
        abs_add_le (c₁ * z₁.im) (c₂ * z₂.im)
    have hlt : c₁ * |z₁.im| + c₂ * |z₂.im| < c₁ * d + c₂ * d := by
      rcases hc₁.eq_or_lt with rfl | hc₁'
      · rw [zero_add] at hsum; subst hsum; simpa using hz₂
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz₁ hc₁')
          (mul_le_mul_of_nonneg_left hz₂.le hc₂)
    linarith [show c₁ * d + c₂ * d = d by rw [← add_mul, hsum, one_mul]]
  exact hconv.isConnected ⟨0, by simpa using hd⟩

private lemma mapsTo_closure_image_openStrip {f : ℂ → ℂ} {d : ℝ} (hd : 0 < d)
    (hcont : ContinuousOn f (Quadrature.closedStrip d)) :
    MapsTo f (Quadrature.closedStrip d) (closure (f '' Quadrature.openStrip d)) := by
  intro ζ hζ
  rw [Quadrature.mem_closedStrip_iff] at hζ
  let u : ℕ → ℂ := fun n ↦ (ζ.re : ℂ) + (((1 - 1 / ((n : ℝ) + 1)) * ζ.im : ℝ) : ℂ) * I
  have hu_mem : ∀ n : ℕ, u n ∈ Quadrature.openStrip d := fun n ↦ by
    have h0 : 0 ≤ 1 - 1 / ((n : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hlt : 1 - 1 / ((n : ℝ) + 1) < 1 := sub_lt_self _ (by positivity)
    rw [Quadrature.mem_openStrip_iff]
    have him : (u n).im = (1 - 1 / ((n : ℝ) + 1)) * ζ.im := by
      simp only [u, add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one,
        add_zero, zero_add]
    rw [him, abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_left hζ h0).trans_lt (by nlinarith)
  have hfac : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hu_lim : Tendsto u atTop (𝓝 ζ) := by
    have h : Tendsto u atTop (𝓝 ((ζ.re : ℂ) + (((1 - 0) * ζ.im : ℝ) : ℂ) * I)) :=
      tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto _).comp
        (hfac.mul_const ζ.im)).mul tendsto_const_nhds)
    simpa [Complex.re_add_im] using h
  rw [mem_closure_iff_seq_limit]
  exact ⟨fun n ↦ f (u n), fun n ↦ ⟨u n, hu_mem n, rfl⟩,
    (hcont ζ hζ).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hu_lim, Eventually.of_forall fun n ↦ Quadrature.openStrip_subset_closedStrip d (hu_mem n)⟩)⟩

private lemma isOpen_image_of_hasStrictDerivAt {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ∀ ζ ∈ U, ∃ f' : ℂ, f' ≠ 0 ∧ HasStrictDerivAt f f' ζ) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨ζ, hζ, rfl⟩
  obtain ⟨f', hf'0, hderiv⟩ := hf ζ hζ
  rw [← hderiv.map_nhds_eq hf'0]
  exact Filter.image_mem_map (hU.mem_nhds hζ)

private lemma even_integrable_of_hasDerivAt {F f : ℝ → ℝ} {l : ℝ}
    (hderiv : ∀ x, HasDerivAt F (f x) x) (hf_nonneg : ∀ x, 0 ≤ f x)
    (heven : ∀ x, f (-x) = f x) (htop : Tendsto F atTop (𝓝 l)) : Integrable f := by
  have hpos : IntegrableOn f (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hderiv x) (fun x _ ↦ hf_nonneg x) htop
  have hneg : IntegrableOn f (Iic 0) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext x; simp
    have hcomp : IntegrableOn (f ∘ fun x : ℝ ↦ -x) ((fun x : ℝ ↦ -x) ⁻¹' Iio 0) := by
      rw [hpre]; exact hpos.congr_fun (fun x _ ↦ (heven x).symm) measurableSet_Ioi
    have hio : IntegrableOn f (Iio 0) :=
      (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg volume)
        (Homeomorph.neg ℝ).measurableEmbedding).mp hcomp
    exact (integrableOn_Iic_iff_integrableOn_Iio' (by simp)).mpr hio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

private lemma even_antitone_step_sum_le {F f : ℝ → ℝ} {a b h : ℝ} (hh : 0 < h)
    (hderiv : ∀ x, HasDerivAt F (f x) x) (hcont : Continuous f)
    (heven : ∀ x, f (-x) = f x) (hanti : AntitoneOn f (Ici 0))
    (hF0 : F 0 = (a + b) / 2) (hFb : ∀ x, F x < b) (N : ℕ) :
    h * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (j * h) ≤ (b - a) + h * f 0 := by
  have hsplit : ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (j * h) =
      f 0 + 2 * ∑ m ∈ Finset.range N, f (((m + 1 : ℕ) : ℝ) * h) := by
    induction N with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
          insert (-((n + 1 : ℕ) : ℤ))
            (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmem1 : -((n + 1 : ℕ) : ℤ) ∉
          insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by simp; omega
      have hmem2 : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by simp
      rw [hIcc, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih, Finset.sum_range_succ]
      have h1 : (((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * h) = -(((n + 1 : ℕ) : ℝ) * h) := by
        push_cast; ring
      have h2 : ((((n + 1 : ℕ) : ℤ) : ℝ) * h) = ((n + 1 : ℕ) : ℝ) * h := by push_cast; rfl
      rw [h1, h2, heven]; ring
  have hstep : ∀ m : ℕ, h * f (((m + 1 : ℕ) : ℝ) * h) ≤
      F (((m + 1 : ℕ) : ℝ) * h) - F ((m : ℝ) * h) := fun m ↦ by
    have hle : (m : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h := by push_cast; linarith
    have hint := intervalIntegral.integral_mono_on (μ := volume) hle intervalIntegrable_const
      (hcont.intervalIntegrable _ _) fun x hx ↦
        hanti (mem_Ici.mpr (le_trans (by positivity) hx.1))
          (mem_Ici.mpr (by positivity)) hx.2
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show ((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h = h by push_cast; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
        (hcont.intervalIntegrable _ _)] at hint
    exact hint
  have hsum_le : h * ∑ m ∈ Finset.range N, f (((m + 1 : ℕ) : ℝ) * h) ≤
      F ((N : ℝ) * h) - (a + b) / 2 := by
    rw [Finset.mul_sum]
    have hle := Finset.sum_le_sum fun m (_ : m ∈ Finset.range N) ↦ hstep m
    rw [Finset.sum_range_sub (fun m : ℕ ↦ F ((m : ℝ) * h)) N] at hle
    simpa [hF0] using hle
  rw [hsplit, mul_add, ← mul_assoc, show h * 2 = 2 * h by ring, mul_assoc]
  linarith [hFb ((N : ℝ) * h)]

private lemma complex_cosh_parts (z : ℂ) :
    (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im ∧
      (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
  have h : Complex.cosh z = ((Real.cosh z.re * Real.cos z.im : ℝ) : ℂ) +
      ((Real.sinh z.re * Real.sin z.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im z, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    simp [Complex.ofReal_cosh, Complex.ofReal_sinh, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  rw [h]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, and_self]

private lemma complex_sinh_parts (z : ℂ) :
    (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im ∧
      (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
  have h : Complex.sinh z = ((Real.sinh z.re * Real.cos z.im : ℝ) : ℂ) +
      ((Real.cosh z.re * Real.sin z.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im z, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    simp [Complex.ofReal_cosh, Complex.ofReal_sinh, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  rw [h]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, and_self]

private lemma norm_sq_complex_cosh (z : ℂ) :
    ‖Complex.cosh z‖ ^ 2 = Real.sinh z.re ^ 2 + Real.cos z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    (complex_cosh_parts z).1, (complex_cosh_parts z).2]
  nlinarith [Real.cosh_sq' z.re, Real.sin_sq_add_cos_sq z.im]

private lemma norm_sq_complex_sinh (z : ℂ) :
    ‖Complex.sinh z‖ ^ 2 = Real.sinh z.re ^ 2 + Real.sin z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    (complex_sinh_parts z).1, (complex_sinh_parts z).2]
  nlinarith [Real.cosh_sq' z.re, Real.sin_sq_add_cos_sq z.im]

private lemma norm_complex_sinh_le_cosh_re (z : ℂ) : ‖Complex.sinh z‖ ≤ Real.cosh z.re :=
  (abs_le_of_sq_le_sq' (by
    rw [norm_sq_complex_sinh, Real.cosh_sq']; linarith [Real.sin_sq_le_one z.im])
    (Real.cosh_pos _).le).2

private lemma norm_complex_cosh_le_cosh_re (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh z.re :=
  (abs_le_of_sq_le_sq' (by
    rw [norm_sq_complex_cosh, Real.cosh_sq']; linarith [Real.cos_sq_le_one z.im])
    (Real.cosh_pos _).le).2

private lemma cos_ge_of_abs_le {x d : ℝ} (hxd : |x| ≤ d) (hdπ : d ≤ Real.pi) :
    Real.cos d ≤ Real.cos x := by
  rw [← Real.cos_abs x]
  exact Real.antitoneOn_cos (Icc_subset_Icc_right hdπ ⟨abs_nonneg x, hxd⟩)
    ⟨(abs_nonneg x).trans hxd, hdπ⟩ hxd

/-! ### 2. Single-Exponential (`SE`) Strip Transformation -/

/-- Real single-exponential ($\mathrm{SE}$) map
$\psi^{\mathrm{SE}}(x) = \frac{b - a}{2}\tanh(x / 2) + \frac{b + a}{2}$. -/
def seReal (a b x : ℝ) : ℝ := (b - a) / 2 * Real.tanh (x / 2) + (b + a) / 2

/-- Complex single-exponential ($\mathrm{SE}$) transformation
$\psi^{\mathrm{SE}}(\zeta) = \frac{b - a}{2}\tanh(\zeta / 2) + \frac{b + a}{2}$. -/
def seTransform (a b : ℝ) (ζ : ℂ) : ℂ :=
  ((b - a : ℝ) : ℂ) / 2 * Complex.tanh (ζ / 2) + ((b + a : ℝ) : ℂ) / 2

/-- Real inverse $(\psi^{\mathrm{SE}})^{-1}(t) = \log((t - a) / (b - t))$ on $(a, b)$. -/
def seInv (a b t : ℝ) : ℝ := Real.log ((t - a) / (b - t))

/-- Principal complex inverse
$(\psi^{\mathrm{SE}})_{\mathbb{C}}^{-1}(z) = \mathrm{Log}((z - a) / (b - z))$. -/
def seComplexInv (a b : ℝ) (z : ℂ) : ℂ := Complex.log ((z - a) / ((b : ℂ) - z))

/-- Real derivative $(\psi^{\mathrm{SE}})'(x) = (b - a) / (4 \cosh^2(x / 2))$. -/
def seDeriv (a b x : ℝ) : ℝ := (b - a) / (4 * Real.cosh (x / 2) ^ 2)

/-- Complex derivative $(\psi^{\mathrm{SE}})'(\zeta) = (b - a) / (4 \cosh^2(\zeta / 2))$. -/
def seComplexDeriv (a b : ℝ) (ζ : ℂ) : ℂ :=
  ((b - a : ℝ) : ℂ) / (4 * Complex.cosh (ζ / 2) ^ 2)

/-- Planar $\mathrm{SE}$ lens domain $\psi^{\mathrm{SE}}(\mathcal{D}_d)$. -/
def seDomain (a b d : ℝ) : Set ℂ := seTransform a b '' Quadrature.openStrip d

theorem seReal_def (a b x : ℝ) :
    seReal a b x = (b - a) / 2 * Real.tanh (x / 2) + (b + a) / 2 := by rfl

theorem seTransform_def (a b : ℝ) (ζ : ℂ) :
    seTransform a b ζ =
      ((b - a : ℝ) : ℂ) / 2 * Complex.tanh (ζ / 2) + ((b + a : ℝ) : ℂ) / 2 := by rfl

theorem seInv_def (a b t : ℝ) : seInv a b t = Real.log ((t - a) / (b - t)) := by rfl

theorem seComplexInv_def (a b : ℝ) (z : ℂ) :
    seComplexInv a b z = Complex.log ((z - a) / ((b : ℂ) - z)) := by rfl

theorem seDeriv_def (a b x : ℝ) :
    seDeriv a b x = (b - a) / (4 * Real.cosh (x / 2) ^ 2) := by rfl

theorem seComplexDeriv_def (a b : ℝ) (ζ : ℂ) :
    seComplexDeriv a b ζ = ((b - a : ℝ) : ℂ) / (4 * Complex.cosh (ζ / 2) ^ 2) := by rfl

theorem seDomain_def (a b d : ℝ) :
    seDomain a b d = seTransform a b '' Quadrature.openStrip d := by rfl

@[simp, grind =] theorem seTransform_ofReal (a b x : ℝ) :
    seTransform a b x = seReal a b x := by
  simp [seTransform, seReal, Complex.ofReal_tanh]

@[simp, grind =] theorem seComplexDeriv_ofReal (a b x : ℝ) :
    seComplexDeriv a b x = seDeriv a b x := by
  simp [seComplexDeriv, seDeriv, Complex.ofReal_cosh]

private lemma seTransform_reflect (a b : ℝ) (ζ : ℂ) :
    seTransform (-b) (-a) (-ζ) = -seTransform a b ζ := by
  rw [seTransform_def, seTransform_def, neg_div, Complex.tanh_neg]; push_cast; ring

private lemma neg_mem_seDomain_reflect {a b d : ℝ} {z : ℂ} :
    -z ∈ seDomain (-b) (-a) d ↔ z ∈ seDomain a b d := by
  constructor
  · rintro ⟨ζ, hζ, hEq⟩
    refine ⟨-ζ, by simpa [Quadrature.mem_openStrip_iff] using hζ, ?_⟩
    have := seTransform_reflect (-b) (-a) ζ
    simp only [neg_neg] at this
    rw [this, hEq, neg_neg]
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨-ζ, by simpa [Quadrature.mem_openStrip_iff] using hζ, seTransform_reflect a b ζ⟩

private lemma seReal_sub_left_eq (a b x : ℝ) :
    seReal a b x - a = (b - a) * Real.exp x / (1 + Real.exp x) := by
  have h1 : seReal a b x - a = (b - a) / 2 * (1 + Real.tanh (x / 2)) := by rw [seReal_def]; ring
  rw [h1, Real.one_add_tanh, Real.cosh_eq]
  have hden : Real.exp (x / 2) + Real.exp (-(x / 2)) ≠ 0 := by
    linarith [Real.exp_pos (x / 2), Real.exp_pos (-(x / 2))]
  have h2 : (b - a) / 2 * (Real.exp (x / 2) / ((Real.exp (x / 2) + Real.exp (-(x / 2))) / 2)) =
      (b - a) * Real.exp (x / 2) / (Real.exp (x / 2) + Real.exp (-(x / 2))) := by
    field_simp [hden]
  have hexp : Real.exp (x / 2) = Real.exp x * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2, div_eq_div_iff hden (by positivity)]
  linear_combination (b - a) * hexp

private lemma right_sub_seReal_eq (a b x : ℝ) :
    b - seReal a b x = (b - a) / (1 + Real.exp x) := by
  have hsub : b - seReal a b x = (b - a) - (seReal a b x - a) := by ring
  rw [hsub, seReal_sub_left_eq]
  field_simp [show 1 + Real.exp x ≠ 0 by positivity]; ring

/-- Left affine weight along `seReal`: $\omega_a(\psi^{\mathrm{SE}}(x)) = (1 + e^x)^{-1}$. -/
theorem endptWeightLeft_seReal {a b : ℝ} (hab : a < b) (x : ℝ) :
    endptWeightLeft a b (seReal a b x) = (1 + Real.exp x)⁻¹ := by
  rw [endptWeightLeft_def, right_sub_seReal_eq]
  field_simp [sub_ne_zero.mpr hab.ne', show 1 + Real.exp x ≠ 0 by positivity]

/-- Right affine weight along `seReal`: $\omega_b(\psi^{\mathrm{SE}}(x)) = e^x / (1 + e^x)$. -/
theorem endptWeightRight_seReal {a b : ℝ} (hab : a < b) (x : ℝ) :
    endptWeightRight a b (seReal a b x) = Real.exp x / (1 + Real.exp x) := by
  rw [endptWeightRight_def, seReal_sub_left_eq]
  field_simp [sub_ne_zero.mpr hab.ne', show 1 + Real.exp x ≠ 0 by positivity]

/-- Real derivative of `seReal`. -/
theorem hasDerivAt_seReal (a b x : ℝ) : HasDerivAt (seReal a b) (seDeriv a b x) x := by
  unfold seReal seDeriv
  exact ((((Real.hasDerivAt_tanh (x / 2)).comp x
    ((hasDerivAt_id x).div_const 2)).const_mul ((b - a) / 2)).add_const ((b + a) / 2)).congr_deriv
    (by ring)

/-- Continuity of `seReal`. -/
theorem continuous_seReal (a b : ℝ) : Continuous (seReal a b) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_seReal a b x).continuousAt

/-- Continuity of `seInv` on $(a, b)$. -/
theorem continuousOn_seInv (a b : ℝ) : ContinuousOn (seInv a b) (Ioo a b) :=
  ContinuousOn.log (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ ht ↦
    sub_ne_zero.mpr ht.2.ne') fun _ ht ↦ (div_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)).ne'

/-- For $a < b$, `seReal a b` maps $\mathbb{R}$ into $(a, b)$. -/
theorem seReal_mem_Ioo {a b : ℝ} (hab : a < b) (x : ℝ) : seReal a b x ∈ Ioo a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  exact ⟨by linarith [show 0 < seReal a b x - a by rw [seReal_sub_left_eq]; positivity],
    by linarith [show 0 < b - seReal a b x by rw [right_sub_seReal_eq]; positivity]⟩

/-- Right-inverse identity $\psi^{\mathrm{SE}}((\psi^{\mathrm{SE}})^{-1}(t)) = t$ on $(a, b)$. -/
theorem seReal_seInv {a b : ℝ} (_hab : a < b) {t : ℝ} (ht : t ∈ Ioo a b) :
    seReal a b (seInv a b t) = t := by
  have hr : 0 < (t - a) / (b - t) := div_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  have hsub := seReal_sub_left_eq a b (seInv a b t)
  rw [seInv_def, Real.exp_log hr] at hsub
  have hbt : b - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (ht.1.trans ht.2).ne'
  rw [show 1 + (t - a) / (b - t) = (b - a) / (b - t) by field_simp [hbt]; ring] at hsub
  have hsub' : seReal a b (seInv a b t) - a = t - a := by
    rw [seInv_def, hsub]; field_simp [hbt, hba]
  linarith

/-- Left-inverse identity $(\psi^{\mathrm{SE}})^{-1}(\psi^{\mathrm{SE}}(x)) = x$ on $\mathbb{R}$. -/
theorem seInv_seReal {a b : ℝ} (hab : a < b) (x : ℝ) : seInv a b (seReal a b x) = x := by
  rw [seInv_def, seReal_sub_left_eq, right_sub_seReal_eq]
  have hquot : (b - a) * Real.exp x / (1 + Real.exp x) / ((b - a) / (1 + Real.exp x)) =
      Real.exp x := by
    field_simp [sub_ne_zero.mpr hab.ne', show 1 + Real.exp x ≠ 0 by positivity]
  rw [hquot, Real.log_exp]

/-- Log-ratio algebraic form of `seReal`:
$\psi^{\mathrm{SE}}(x) = (a + b \mathrm{e}^x) / (1 + \mathrm{e}^x)$. -/
theorem seReal_eq_exp_ratio (a b x : ℝ) :
    seReal a b x = (a + b * Real.exp x) / (1 + Real.exp x) := by
  have hsub := seReal_sub_left_eq a b x
  have hden : 1 + Real.exp x ≠ 0 := by positivity
  calc seReal a b x
      = a + (seReal a b x - a) := by ring
    _ = a + (b - a) * Real.exp x / (1 + Real.exp x) := by rw [hsub]
    _ = (a + b * Real.exp x) / (1 + Real.exp x) := by field_simp [hden]; ring

/-- Midpoint value $\psi^{\mathrm{SE}}(0) = (a + b) / 2$. -/
@[simp]
theorem seReal_zero (a b : ℝ) : seReal a b 0 = (a + b) / 2 := by
  rw [seReal_def, zero_div, Real.tanh_zero, mul_zero, zero_add, add_comm]

/-- Inverse midpoint value $(\psi^{\mathrm{SE}})^{-1}((a + b) / 2) = 0$ for $a \ne b$. -/
@[simp]
theorem seInv_midpoint {a b : ℝ} (hab : a ≠ b) : seInv a b ((a + b) / 2) = 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hnum : (a + b) / 2 - a = (b - a) / 2 := by ring
  have hden : b - (a + b) / 2 = (b - a) / 2 := by ring
  rw [seInv_def, hnum, hden, div_self (div_ne_zero hba two_ne_zero), Real.log_one]

/-- Strict monotonicity of `seReal a b` for $a < b$. -/
theorem strictMono_seReal {a b : ℝ} (hab : a < b) : StrictMono (seReal a b) := fun _ _ hx ↦ by
  unfold seReal
  have ht := Real.tanh_strictMono (div_lt_div_of_pos_right hx two_pos)
  linarith [mul_lt_mul_of_pos_left ht (show 0 < (b - a) / 2 by linarith)]

/-- Left limit $\lim_{x \to -\infty} \psi^{\mathrm{SE}}(x) = a$. -/
theorem tendsto_seReal_atBot (a b : ℝ) : Tendsto (seReal a b) atBot (𝓝 a) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.tanh (x / 2)) atBot (𝓝 (-1)) :=
    Real.tendsto_tanh_atBot.comp (tendsto_id.atBot_div_const two_pos)
  have h2 := (h1.const_mul ((b - a) / 2)).add_const ((b + a) / 2)
  rwa [show (b - a) / 2 * (-1) + (b + a) / 2 = a by ring] at h2

/-- Right limit $\lim_{x \to +\infty} \psi^{\mathrm{SE}}(x) = b$. -/
theorem tendsto_seReal_atTop (a b : ℝ) : Tendsto (seReal a b) atTop (𝓝 b) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.tanh (x / 2)) atTop (𝓝 1) :=
    Real.tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const two_pos)
  have h2 := (h1.const_mul ((b - a) / 2)).add_const ((b + a) / 2)
  rwa [show (b - a) / 2 * 1 + (b + a) / 2 = b by ring] at h2

/-- Right-hand endpoint divergence $\lim_{t \to a^+} (\psi^{\mathrm{SE}})^{-1}(t) = -\infty$. -/
theorem tendsto_seInv_nhdsGT {a b : ℝ} (hab : a < b) : Tendsto (seInv a b) (𝓝[>] a) atBot := by
  unfold seInv
  refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have hcont : ContinuousAt (fun t : ℝ ↦ (t - a) / (b - t)) a :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.mpr hab.ne')
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    exact div_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)

/-- Left-hand endpoint divergence $\lim_{t \to b^-} (\psi^{\mathrm{SE}})^{-1}(t) = +\infty$. -/
theorem tendsto_seInv_nhdsLT {a b : ℝ} (hab : a < b) : Tendsto (seInv a b) (𝓝[<] b) atTop := by
  unfold seInv
  refine Real.tendsto_log_atTop.comp ?_
  have hnum : Tendsto (fun t : ℝ ↦ t - a) (𝓝[<] b) (𝓝 (b - a)) :=
    ((continuous_id.sub continuous_const).tendsto b).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun t : ℝ ↦ b - t) (𝓝[<] b) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun t : ℝ ↦ b - t) (𝓝[<] b) (𝓝 (b - b)) :=
        ((by fun_prop : Continuous fun t : ℝ ↦ b - t).tendsto b).mono_left nhdsWithin_le_nhds
      rwa [sub_self] at h
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < b) using sub_pos.mpr ht
  simpa [div_eq_mul_inv] using
    hnum.pos_mul_atTop (sub_pos.mpr hab) (tendsto_inv_nhdsGT_zero.comp hden)

/-- Strict positivity of `seDeriv a b x` for $a < b$. -/
theorem seDeriv_pos {a b : ℝ} (hab : a < b) (x : ℝ) : 0 < seDeriv a b x := by
  rw [seDeriv_def]; have := sub_pos.mpr hab; positivity

/-- Endpoint-product factorization of `seDeriv`:
$(\psi^{\mathrm{SE}})'(x) = (\psi^{\mathrm{SE}}(x) - a)(b - \psi^{\mathrm{SE}}(x)) / (b - a)$. -/
theorem seDeriv_eq_endpoint_prod {a b : ℝ} (hab : a < b) (x : ℝ) :
    seDeriv a b x = (seReal a b x - a) * (b - seReal a b x) / (b - a) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hsq := Real.one_sub_tanh_sq (x / 2)
  have hprod : (seReal a b x - a) * (b - seReal a b x) / (b - a) =
      (b - a) / 4 * (1 - Real.tanh (x / 2) ^ 2) := by
    rw [seReal_def]; field_simp [hba]; ring
  rw [hprod, hsq, seDeriv_def]; ring

/-- Integrability of `seDeriv a b` on $\mathbb{R}$ for $a < b$. -/
theorem integrable_seDeriv {a b : ℝ} (hab : a < b) : Integrable (seDeriv a b) :=
  even_integrable_of_hasDerivAt (hasDerivAt_seReal a b) (fun x ↦ (seDeriv_pos hab x).le)
    (fun x ↦ by simp [seDeriv, neg_div]) (tendsto_seReal_atTop a b)

/-- Total integral identity
$\int_{-\infty}^{\infty} (\psi^{\mathrm{SE}})'(x)\,\mathrm{d}x = b - a$. -/
theorem integral_seDeriv {a b : ℝ} (hab : a < b) : ∫ x : ℝ, seDeriv a b x = b - a :=
  integral_of_hasDerivAt_of_tendsto (hasDerivAt_seReal a b) (integrable_seDeriv hab)
    (tendsto_seReal_atBot a b) (tendsto_seReal_atTop a b)

/-- Uniform grid step-sum bound for `seDeriv`: for all $a < b$, $h > 0$, and $N \in \mathbb{N}$,
$h \sum_{j=-N}^N (\psi^{\mathrm{SE}})'(j h) \le (b - a) + h(b - a)/4$. -/
theorem seDeriv_step_sum_le {a b : ℝ} (hab : a < b) {h : ℝ} (hh : 0 < h) (N : ℕ) :
    h * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), seDeriv a b (j * h) ≤
      (b - a) + h * (b - a) / 4 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hanti : AntitoneOn (seDeriv a b) (Ici 0) := fun x₁ hx₁ x₂ hx₂ hxle ↦ by
    rw [seDeriv_def, seDeriv_def]
    refine div_le_div_of_nonneg_left hba.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.cosh_pos _).le ?_ 2) (by norm_num))
    rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith [mem_Ici.mp hx₁]),
      abs_of_nonneg (by linarith [mem_Ici.mp hx₂])]
    linarith
  have hmain := even_antitone_step_sum_le (a := a) (b := b) hh (hasDerivAt_seReal a b)
    (by unfold seDeriv; exact Continuous.div continuous_const (by fun_prop) fun _ ↦ by positivity)
    (fun x ↦ by simp [seDeriv, neg_div]) hanti
    (by rw [seReal_def]; simp only [zero_div, Real.tanh_zero, mul_zero, zero_add]; ring)
    (fun x ↦ (seReal_mem_Ioo hab x).2) N
  rw [show seDeriv a b 0 = (b - a) / 4 by simp [seDeriv]] at hmain; linarith

/-- Strip lower bound $|\cosh(\zeta / 2)| \ge \cos(d / 2)\cosh(\mathrm{Re}\,\zeta / 2)$ on
$\overline{\mathcal{D}_d}$ ($0 < d < \pi$). -/
theorem norm_cosh_half_ge {d : ℝ} (_hd0 : 0 < d) (hdπ : d < Real.pi) {ζ : ℂ}
    (hζ : ζ ∈ Quadrature.closedStrip d) :
    Real.cos (d / 2) * Real.cosh (ζ.re / 2) ≤ ‖Complex.cosh (ζ / 2)‖ := by
  rw [Quadrature.mem_closedStrip_iff] at hζ
  have hd2_pos : 0 < Real.cos (d / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have him : |(ζ / 2).im| ≤ d / 2 := by
    simpa [abs_div] using div_le_div_of_nonneg_right hζ zero_le_two
  have hcos : Real.cos (d / 2) ≤ Real.cos (ζ / 2).im :=
    cos_ge_of_abs_le him (by linarith [Real.pi_pos])
  have hcos_le1 : Real.cos (d / 2) ^ 2 ≤ 1 := by nlinarith [Real.cos_le_one (d / 2), hd2_pos]
  have hcos_sq : Real.cos (d / 2) ^ 2 ≤ Real.cos (ζ / 2).im ^ 2 :=
    pow_le_pow_left₀ hd2_pos.le hcos 2
  have hsq : (Real.cos (d / 2) * Real.cosh (ζ.re / 2)) ^ 2 ≤ ‖Complex.cosh (ζ / 2)‖ ^ 2 := by
    rw [norm_sq_complex_cosh, show (ζ / 2).re = ζ.re / 2 by simp, mul_pow, Real.cosh_sq']
    nlinarith [sq_nonneg (Real.sinh (ζ.re / 2))]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- Nonvanishing of $\cosh(\zeta / 2)$ on $\overline{\mathcal{D}_d}$ for $0 < d < \pi$. -/
theorem cosh_half_ne_zero {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi) {ζ : ℂ}
    (hζ : ζ ∈ Quadrature.closedStrip d) : Complex.cosh (ζ / 2) ≠ 0 := by
  intro h0
  have hge := norm_cosh_half_ge hd0 hdπ hζ
  rw [h0, norm_zero] at hge
  have hd2_pos : 0 < Real.cos (d / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  linarith [mul_pos hd2_pos (Real.cosh_pos (ζ.re / 2))]

private lemma hasStrictDerivAt_seTransform_of_cosh_ne_zero {a b : ℝ} {ζ : ℂ}
    (hcosh : Complex.cosh (ζ / 2) ≠ 0) :
    HasStrictDerivAt (seTransform a b) (seComplexDeriv a b ζ) ζ := by
  have hhalf : HasStrictDerivAt (fun w : ℂ ↦ w / 2) (1 / 2 : ℂ) ζ := by
    simpa using (hasStrictDerivAt_id ζ).div_const (2 : ℂ)
  have htanh : HasStrictDerivAt (fun w : ℂ ↦ Complex.tanh (w / 2))
      (1 / (2 * Complex.cosh (ζ / 2) ^ 2)) ζ := by
    have hdiv := (HasStrictDerivAt.csinh hhalf).div (HasStrictDerivAt.ccosh hhalf) hcosh
    have hcongr : ((fun w : ℂ ↦ Complex.sinh (w / 2)) / fun w : ℂ ↦ Complex.cosh (w / 2)) =
        fun w : ℂ ↦ Complex.tanh (w / 2) := by ext w; exact (Complex.tanh_eq_sinh_div_cosh _).symm
    rw [hcongr] at hdiv
    refine hdiv.congr_deriv ?_
    have hid := Complex.cosh_sq_sub_sinh_sq (ζ / 2)
    field_simp [hcosh]; linear_combination hid
  have hcomb := ((htanh.const_mul (((b - a : ℝ) : ℂ) / 2)).add_const (((b + a : ℝ) : ℂ) / 2))
  refine hcomb.congr_deriv ?_
  rw [seComplexDeriv_def]; field_simp [hcosh]; ring

/-- Complex derivative of `seTransform` on $\overline{\mathcal{D}_d}$ ($0 < d < \pi$). -/
theorem hasDerivAt_seTransform {a b d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi) {ζ : ℂ}
    (hζ : ζ ∈ Quadrature.closedStrip d) :
    HasDerivAt (seTransform a b) (seComplexDeriv a b ζ) ζ :=
  (hasStrictDerivAt_seTransform_of_cosh_ne_zero (cosh_half_ne_zero hd0 hdπ hζ)).hasDerivAt

/-- Holomorphicity of `seTransform` on $\mathcal{D}_d$ ($0 < d < \pi$). -/
theorem differentiableOn_seTransform (a b : ℝ) {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi) :
    DifferentiableOn ℂ (seTransform a b) (Quadrature.openStrip d) := fun _ hζ ↦
  (hasDerivAt_seTransform hd0 hdπ
    (Quadrature.openStrip_subset_closedStrip d hζ)).differentiableAt.differentiableWithinAt

/-- Continuity of `seTransform` on $\overline{\mathcal{D}_d}$ ($0 < d < \pi$). -/
theorem continuousOn_seTransform_closedStrip (a b : ℝ) {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi) :
    ContinuousOn (seTransform a b) (Quadrature.closedStrip d) := fun _ hζ ↦
  (hasDerivAt_seTransform hd0 hdπ hζ).continuousAt.continuousWithinAt

private lemma seTransform_sub_left_of_cosh_ne_zero (a b : ℝ) {ζ : ℂ}
    (hcosh : Complex.cosh (ζ / 2) ≠ 0) :
    seTransform a b ζ - a =
      ((b - a : ℝ) : ℂ) * Complex.exp (ζ / 2) / (2 * Complex.cosh (ζ / 2)) := by
  rw [seTransform_def, Complex.tanh_eq_sinh_div_cosh]
  have hexp : Complex.cosh (ζ / 2) + Complex.sinh (ζ / 2) = Complex.exp (ζ / 2) := by
    rw [Complex.cosh, Complex.sinh]; ring
  push_cast; field_simp [hcosh]; linear_combination ((b : ℂ) - a) * hexp

private lemma right_sub_seTransform_of_cosh_ne_zero (a b : ℝ) {ζ : ℂ}
    (hcosh : Complex.cosh (ζ / 2) ≠ 0) :
    (b : ℂ) - seTransform a b ζ =
      ((b - a : ℝ) : ℂ) * Complex.exp (-(ζ / 2)) / (2 * Complex.cosh (ζ / 2)) := by
  rw [seTransform_def, Complex.tanh_eq_sinh_div_cosh]
  have hexp : Complex.cosh (ζ / 2) - Complex.sinh (ζ / 2) = Complex.exp (-(ζ / 2)) := by
    rw [Complex.cosh, Complex.sinh]; ring
  push_cast; field_simp [hcosh]; linear_combination ((b : ℂ) - a) * hexp

private lemma ratio_seTransform_of_cosh_ne_zero {a b : ℝ} (hab : a < b) {ζ : ℂ}
    (hcosh : Complex.cosh (ζ / 2) ≠ 0) :
    seTransform a b ζ ≠ a ∧ seTransform a b ζ ≠ b ∧
      (seTransform a b ζ - a) / ((b : ℂ) - seTransform a b ζ) = Complex.exp ζ := by
  have hba : ((b - a : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_ne_zero.mpr hab.ne')
  have hleft := seTransform_sub_left_of_cosh_ne_zero a b hcosh
  have hright := right_sub_seTransform_of_cosh_ne_zero a b hcosh
  have hne_a : seTransform a b ζ ≠ a := sub_ne_zero.mp <| by
    rw [hleft]; exact div_ne_zero (mul_ne_zero hba (Complex.exp_ne_zero _)) (by simp [hcosh])
  have hne_b : seTransform a b ζ ≠ b := fun heq ↦ by
    have h0 : (b : ℂ) - seTransform a b ζ = 0 := by rw [heq, sub_self]
    rw [hright] at h0
    exact div_ne_zero (mul_ne_zero hba (Complex.exp_ne_zero _)) (by simp [hcosh]) h0
  refine ⟨hne_a, hne_b, ?_⟩
  rw [hleft, hright]
  have hexp : Complex.exp (ζ / 2) = Complex.exp ζ * Complex.exp (-(ζ / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  field_simp [hba, hcosh, Complex.exp_ne_zero (-(ζ / 2))]
  linear_combination hexp

private lemma eq_of_mobius_ratio_eq {a b : ℝ} (hab : a < b) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ≠ b) (hz₂ : z₂ ≠ b)
    (hratio : (z₁ - a) / ((b : ℂ) - z₁) = (z₂ - a) / ((b : ℂ) - z₂)) : z₁ = z₂ := by
  have hb₁ : (b : ℂ) - z₁ ≠ 0 := sub_ne_zero.mpr hz₁.symm
  have hb₂ : (b : ℂ) - z₂ ≠ 0 := sub_ne_zero.mpr hz₂.symm
  have hba : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hab.ne')
  rw [div_eq_div_iff hb₁ hb₂] at hratio
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show ((b : ℂ) - a) * (z₁ - z₂) = 0 by
    linear_combination hratio)).resolve_left hba)

/-- Left-inverse identity
$(\psi^{\mathrm{SE}})_{\mathbb{C}}^{-1}(\psi^{\mathrm{SE}}(\zeta)) = \zeta$
for $\zeta \in \mathcal{D}_d$ ($0 < d < \pi$). -/
theorem seComplexInv_seTransform {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi)
    {ζ : ℂ} (hζ : ζ ∈ Quadrature.openStrip d) :
    seComplexInv a b (seTransform a b ζ) = ζ := by
  have hcosh := cosh_half_ne_zero hd0 hdπ (Quadrature.openStrip_subset_closedStrip d hζ)
  rw [Quadrature.mem_openStrip_iff, abs_lt] at hζ
  rw [seComplexInv_def, (ratio_seTransform_of_cosh_ne_zero hab hcosh).2.2]
  exact Complex.log_exp (by linarith) (by linarith)

/-- Injectivity of `seTransform a b` on $\mathcal{D}_d$ ($a < b$, $0 < d < \pi$). -/
theorem injOn_seTransform {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi) :
    InjOn (seTransform a b) (Quadrature.openStrip d) := fun _ hζ₁ _ hζ₂ heq ↦ by
  rw [← seComplexInv_seTransform hab hd0 hdπ hζ₁, ← seComplexInv_seTransform hab hd0 hdπ hζ₂, heq]

/-- Explicit planar sector characterization of `seDomain a b d` ($a < b$, $0 < d < \pi$):
$z \in \psi^{\mathrm{SE}}(\mathcal{D}_d)$ iff $z \neq a$, $z \neq b$,
$(z - a)/(b - z) \in \mathrm{slitPlane}$, and $|\mathrm{Arg}((z - a)/(b - z))| < d$. -/
theorem mem_seDomain_iff {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi) {z : ℂ} :
    z ∈ seDomain a b d ↔
      z ≠ a ∧ z ≠ b ∧ (z - a) / ((b : ℂ) - z) ∈ Complex.slitPlane ∧
        |Complex.arg ((z - a) / ((b : ℂ) - z))| < d := by
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    have hcosh := cosh_half_ne_zero hd0 hdπ (Quadrature.openStrip_subset_closedStrip d hζ)
    obtain ⟨hne_a, hne_b, hrat⟩ := ratio_seTransform_of_cosh_ne_zero hab hcosh
    rw [Quadrature.mem_openStrip_iff] at hζ
    have him_lt := abs_lt.mp (hζ.trans hdπ)
    have harg_eq : Complex.arg (Complex.exp ζ) = ζ.im := by
      simpa [Complex.log_im] using congr_arg Complex.im (Complex.log_exp him_lt.1 him_lt.2.le)
    refine ⟨hne_a, hne_b, hrat ▸ Complex.mem_slitPlane_iff_arg.mpr
      ⟨by linarith [him_lt.2], Complex.exp_ne_zero ζ⟩, by rwa [hrat, harg_eq]⟩
  · rintro ⟨_, hzb, hslit, harg⟩
    set ζ := seComplexInv a b z
    have hζ_mem : ζ ∈ Quadrature.openStrip d := by
      simpa [Quadrature.mem_openStrip_iff, ζ, seComplexInv_def, Complex.log_im] using harg
    have hcosh := cosh_half_ne_zero hd0 hdπ (Quadrature.openStrip_subset_closedStrip d hζ_mem)
    obtain ⟨_, hne_b, hrat⟩ := ratio_seTransform_of_cosh_ne_zero hab hcosh
    refine ⟨ζ, hζ_mem, eq_of_mobius_ratio_eq hab hne_b hzb ?_⟩
    rw [hrat, show ζ = Complex.log ((z - a) / ((b : ℂ) - z)) from rfl,
      Complex.exp_log (Complex.slitPlane_ne_zero hslit)]

/-- Right-inverse identity $\psi^{\mathrm{SE}}((\psi^{\mathrm{SE}})_{\mathbb{C}}^{-1}(z)) = z$ on
$\psi^{\mathrm{SE}}(\mathcal{D}_d)$ ($a < b$, $0 < d < \pi$). -/
theorem seTransform_seComplexInv {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi)
    {z : ℂ} (hz : z ∈ seDomain a b d) :
    seComplexInv a b z ∈ Quadrature.openStrip d ∧ seTransform a b (seComplexInv a b z) = z := by
  rcases hz with ⟨ζ, hζ, rfl⟩
  rw [seComplexInv_seTransform hab hd0 hdπ hζ]; exact ⟨hζ, rfl⟩

/-- Uniform radius bound $|\psi^{\mathrm{SE}}(\zeta) - (a + b)/2| \le (b - a)/(2 \cos(d/2))$ on
$\overline{\mathcal{D}_d}$ ($a < b$, $0 < d < \pi$). -/
theorem norm_seTransform_sub_mid_le {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi)
    {ζ : ℂ} (hζ : ζ ∈ Quadrature.closedStrip d) :
    ‖seTransform a b ζ - ((a + b : ℝ) : ℂ) / 2‖ ≤ (b - a) / (2 * Real.cos (d / 2)) := by
  have hd2_pos : 0 < Real.cos (d / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsub : seTransform a b ζ - ((a + b : ℝ) : ℂ) / 2 =
      ((b - a : ℝ) : ℂ) / 2 * (Complex.sinh (ζ / 2) / Complex.cosh (ζ / 2)) := by
    rw [seTransform_def, Complex.tanh_eq_sinh_div_cosh]; push_cast; ring
  rw [hsub, norm_mul, norm_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (sub_pos.mpr hab).le, Complex.norm_ofNat]
  calc (b - a) / 2 * (‖Complex.sinh (ζ / 2)‖ / ‖Complex.cosh (ζ / 2)‖)
    _ ≤ (b - a) / 2 * (Real.cosh (ζ.re / 2) / (Real.cos (d / 2) * Real.cosh (ζ.re / 2))) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ (Real.cosh_pos _).le
          (by simpa using norm_complex_sinh_le_cosh_re (ζ / 2)) (by positivity)
          (norm_cosh_half_ge hd0 hdπ hζ)) (by linarith [sub_pos.mpr hab])
    _ = (b - a) / (2 * Real.cos (d / 2)) := by
        field_simp [hd2_pos.ne', (Real.cosh_pos (ζ.re / 2)).ne']

/-- Openness of `seDomain a b d` ($a < b$, $0 < d < \pi$). -/
theorem isOpen_seDomain {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi) :
    IsOpen (seDomain a b d) := by
  refine isOpen_image_of_hasStrictDerivAt (Quadrature.isOpen_openStrip d) fun ζ hζ ↦ ?_
  have hcosh := cosh_half_ne_zero hd0 hdπ (Quadrature.openStrip_subset_closedStrip d hζ)
  exact ⟨seComplexDeriv a b ζ, by
    rw [seComplexDeriv_def]
    exact div_ne_zero (ofReal_ne_zero.mpr (sub_ne_zero.mpr hab.ne')) (by simp [hcosh]),
    hasStrictDerivAt_seTransform_of_cosh_ne_zero hcosh⟩

/-- Connectedness of `seDomain a b d` ($0 < d < \pi$). -/
theorem isConnected_seDomain (a b : ℝ) {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi) :
    IsConnected (seDomain a b d) :=
  (isConnected_openStrip hd0).image _
    ((continuousOn_seTransform_closedStrip a b hd0 hdπ).mono
      (Quadrature.openStrip_subset_closedStrip d))

/-- Boundedness of `seDomain a b d` ($a < b$, $0 < d < \pi$). -/
theorem isBounded_seDomain {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi) :
    Bornology.IsBounded (seDomain a b d) := by
  refine (Metric.isBounded_closedBall (x := ((a + b : ℝ) : ℂ) / 2)
    (r := (b - a) / (2 * Real.cos (d / 2)))).subset ?_
  rintro _ ⟨ζ, hζ, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_seTransform_sub_mid_le hab hd0 hdπ (Quadrature.openStrip_subset_closedStrip d hζ)

/-- Inclusion of the open real interval $(a, b)$ inside `seDomain a b d` ($a < b$, $0 < d$). -/
theorem Ioo_subset_seDomain {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) :
    ((↑) : ℝ → ℂ) '' Ioo a b ⊆ seDomain a b d := by
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨(seInv a b t : ℂ), by simpa [Quadrature.mem_openStrip_iff] using hd0, by
    rw [seTransform_ofReal, seReal_seInv hab ht]⟩

/-- `seTransform a b` maps $\overline{\mathcal{D}_d}$ into
$\overline{\psi^{\mathrm{SE}}(\mathcal{D}_d)}$ ($0 < d < \pi$). -/
theorem seTransform_mapsTo_closure (a b : ℝ) {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi) :
    MapsTo (seTransform a b) (Quadrature.closedStrip d) (closure (seDomain a b d)) :=
  mapsTo_closure_image_openStrip hd0 (continuousOn_seTransform_closedStrip a b hd0 hdπ)

private lemma cos_le_re_div_norm_of_mem_closure_seDomain {a b d : ℝ} (hab : a < b)
    (hd0 : 0 < d) (hdπ : d < Real.pi) {z : ℂ} (hz : z ∈ closure (seDomain a b d))
    (hza : z ≠ a) (hzb : z ≠ b) :
    Real.cos d ≤ ((z - a) / ((b : ℂ) - z)).re / ‖(z - a) / ((b : ℂ) - z)‖ := by
  let w : ℂ → ℂ := fun u ↦ (u - a) / ((b : ℂ) - u)
  have hwz0 : w z ≠ 0 := div_ne_zero (sub_ne_zero.mpr hza) (sub_ne_zero.mpr hzb.symm)
  have hw_cont : ContinuousAt w z :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.mpr hzb.symm)
  have hg_cont : ContinuousAt (fun u : ℂ ↦ (w u).re / ‖w u‖) z :=
    ContinuousAt.div (Complex.continuous_re.continuousAt.comp hw_cont) hw_cont.norm
      (norm_ne_zero_iff.mpr hwz0)
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hz
  refine ge_of_tendsto' (hg_cont.tendsto.comp hu_lim) fun n ↦ ?_
  dsimp only [Function.comp_apply]
  obtain ⟨_, _, hslit, harg⟩ := (mem_seDomain_iff hab hd0 hdπ).mp (hu_mem n)
  have hwu0 : w (u n) ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hcos_eq : (w (u n)).re / ‖w (u n)‖ = Real.cos |Complex.arg (w (u n))| := by
    rw [Real.cos_abs, Complex.cos_arg hwu0]
  rw [hcos_eq]
  exact Real.antitoneOn_cos ⟨abs_nonneg _, harg.le.trans hdπ.le⟩ ⟨hd0.le, hdπ.le⟩ harg.le

private lemma mem_seDomain_of_cos_lt_re_div_norm {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi) {z : ℂ} (hza : z ≠ a) (hzb : z ≠ b)
    (hcos : Real.cos d < ((z - a) / ((b : ℂ) - z)).re / ‖(z - a) / ((b : ℂ) - z)‖) :
    z ∈ seDomain a b d := by
  set w : ℂ := (z - a) / ((b : ℂ) - z)
  have hw0 : w ≠ 0 := div_ne_zero (sub_ne_zero.mpr hza) (sub_ne_zero.mpr hzb.symm)
  have hcos_eq : w.re / ‖w‖ = Real.cos |Complex.arg w| := by rw [Real.cos_abs, Complex.cos_arg hw0]
  have harg : |Complex.arg w| < d := by
    by_contra! hge
    have hle := Real.antitoneOn_cos ⟨hd0.le, hdπ.le⟩ ⟨abs_nonneg _, Complex.abs_arg_le_pi w⟩ hge
    linarith
  have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr
    ⟨fun hπ ↦ by rw [hπ, abs_of_pos Real.pi_pos] at harg; linarith, hw0⟩
  exact (mem_seDomain_iff hab hd0 hdπ).mpr ⟨hza, hzb, hslit, harg⟩

private lemma re_div_norm_lt_add_ofReal_of_im_ne_zero {η : ℂ} (hη_im : η.im ≠ 0) {r : ℝ}
    (hr : 0 < r) : η.re / ‖η‖ < (η + (r : ℂ)).re / ‖η + (r : ℂ)‖ := by
  have hη0 : η ≠ 0 := fun h ↦ hη_im (by simp [h])
  have hηr0 : η + (r : ℂ) ≠ 0 := fun h ↦ hη_im (by simpa using congr_arg Complex.im h)
  have hR₁ : 0 < ‖η‖ := norm_pos_iff.mpr hη0
  have hR₂ : 0 < ‖η + (r : ℂ)‖ := norm_pos_iff.mpr hηr0
  rw [div_lt_div_iff₀ hR₁ hR₂]
  simp only [add_re, ofReal_re]
  have hsq1 : ‖η‖ ^ 2 = η.re ^ 2 + η.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsq2 : ‖η + (r : ℂ)‖ ^ 2 = (η.re + r) ^ 2 + η.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hv2 : 0 < η.im ^ 2 := sq_pos_of_ne_zero hη_im
  rcases lt_or_ge (η.re + r) 0 with hneg | hpos
  · have hu₁ : η.re < 0 := by linarith
    have h1 : (η.re + r) ^ 2 < η.re ^ 2 := by nlinarith
    have hineq : (-(η.re + r) * ‖η‖) ^ 2 < (-η.re * ‖η + (r : ℂ)‖) ^ 2 := by
      rw [mul_pow, mul_pow, hsq1, hsq2]; nlinarith
    linarith [lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (neg_nonneg.mpr hu₁.le) hR₂.le) hineq]
  · rcases lt_or_ge η.re 0 with hu₁ | hu₁
    · exact (mul_neg_of_neg_of_pos hu₁ hR₂).trans_le (mul_nonneg hpos hR₁.le)
    · have h1 : η.re ^ 2 < (η.re + r) ^ 2 := by nlinarith
      have hineq : (η.re * ‖η + (r : ℂ)‖) ^ 2 < ((η.re + r) * ‖η‖) ^ 2 := by
        rw [mul_pow, mul_pow, hsq1, hsq2]; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hineq

private lemma seDomain_closure_segment_right_of_ne {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi) {z : ℂ} (hz : z ∈ closure (seDomain a b d)) (hza : z ≠ a) (hzb : z ≠ b)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ((1 - s : ℝ) : ℂ) * b + (s : ℂ) * z ∈ seDomain a b d := by
  have hcos_ge := cos_le_re_div_norm_of_mem_closure_seDomain hab hd0 hdπ hz hza hzb
  set z' : ℂ := ((1 - s : ℝ) : ℂ) * b + (s : ℂ) * z
  set w : ℂ := (z - a) / ((b : ℂ) - z)
  set η : ℂ := ((s⁻¹ : ℝ) : ℂ) * w
  set r : ℝ := (1 - s) / s
  have hs_ne : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.1.ne'
  have hbz : (b : ℂ) - z ≠ 0 := sub_ne_zero.mpr hzb.symm
  have hbz' : (b : ℂ) - z' = (s : ℂ) * ((b : ℂ) - z) := by dsimp [z']; push_cast; ring
  have hrat : (z' - a) / ((b : ℂ) - z') = η + (r : ℂ) := by
    have hza' : z' - a = ((1 - s : ℝ) : ℂ) * ((b : ℂ) - z) + (z - a) := by
      dsimp [z']; push_cast; ring
    rw [hza', hbz']; dsimp [η, w, r]; push_cast; field_simp [hs_ne, hbz]; ring
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hs.2) hs.1
  have hsinv_pos : 0 < s⁻¹ := inv_pos.mpr hs.1
  have hw0 : w ≠ 0 := div_ne_zero (sub_ne_zero.mpr hza) hbz
  have hη_re_div : η.re / ‖η‖ = w.re / ‖w‖ := by
    have hre_η : η.re = s⁻¹ * w.re := by simp [η]
    have hnorm_η : ‖η‖ = s⁻¹ * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsinv_pos.le]
    rw [hre_η, hnorm_η, mul_div_mul_left _ _ hsinv_pos.ne']
  have hcos_gt_neg_one : -1 < Real.cos d := by
    rw [← Real.cos_pi]; exact Real.strictAntiOn_cos ⟨hd0.le, hdπ.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hdπ
  have hcos_lt_one : Real.cos d < 1 := by
    rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hd0.le, hdπ.le⟩ hd0
  rcases eq_or_ne η.im 0 with hη_im | hη_im
  · have hη0 : η ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hsinv_pos.ne') hw0
    have hη_norm : ‖η‖ = |η.re| := by
      conv_lhs => rw [show η = (η.re : ℂ) by apply Complex.ext <;> simp [hη_im]]
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hη_re_pos : 0 < η.re := by
      by_contra! hle
      have hneg : η.re < 0 := hle.lt_of_ne fun h0 ↦ hη0 (by apply Complex.ext <;> simp [h0, hη_im])
      have hdiv : η.re / ‖η‖ = -1 := by rw [hη_norm, abs_of_neg hneg, div_neg_self hneg.ne]
      linarith [hcos_ge, hη_re_div]
    have hpos' : 0 < η.re + r := add_pos hη_re_pos hr_pos
    have hsum_eq : η + (r : ℂ) = ((η.re + r : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hη_im]
    have hz'a : z' ≠ a := fun heq ↦ by
      have : (z' - a) / ((b : ℂ) - z') = 0 := by simp [heq]
      rw [hrat, hsum_eq, ofReal_eq_zero] at this; linarith
    have hz'b : z' ≠ b := fun heq ↦ mul_ne_zero hs_ne hbz (by rw [← hbz', heq, sub_self])
    refine mem_seDomain_of_cos_lt_re_div_norm hab hd0 hdπ hz'a hz'b ?_
    rw [hrat, hsum_eq, ofReal_re, Complex.norm_real, Real.norm_of_nonneg hpos'.le,
      div_self hpos'.ne']
    exact hcos_lt_one
  · have hsum_ne : η + (r : ℂ) ≠ 0 := fun h ↦ hη_im (by simpa using congr_arg Complex.im h)
    have hz'a : z' ≠ a := fun heq ↦ hsum_ne (by rw [← hrat, heq, sub_self, zero_div])
    have hz'b : z' ≠ b := fun heq ↦ mul_ne_zero hs_ne hbz (by rw [← hbz', heq, sub_self])
    refine mem_seDomain_of_cos_lt_re_div_norm hab hd0 hdπ hz'a hz'b ?_
    rw [hrat]
    exact (hcos_ge.trans_eq hη_re_div.symm).trans_lt
      (re_div_norm_lt_add_ofReal_of_im_ne_zero hη_im hr_pos)

/-- Open-segment inclusion toward the right endpoint from boundary points of
$\overline{\psi^{\mathrm{SE}}(\mathcal{D}_d)}$ ($a < b$, $0 < d < \pi$):
if $z \in \overline{\psi^{\mathrm{SE}}(\mathcal{D}_d)} \setminus \{b\}$ satisfies
$\mathrm{Re}\, z \ge (a + b)/2$, then $(1 - s) b + s z \in \psi^{\mathrm{SE}}(\mathcal{D}_d)$
for every $s \in (0, 1)$. -/
theorem seDomain_closure_segment_right {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi)
    {z : ℂ} (hz : z ∈ closure (seDomain a b d)) (hne : z ≠ b) (hre : (a + b) / 2 ≤ z.re)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ((1 - s : ℝ) : ℂ) * b + (s : ℂ) * z ∈ seDomain a b d :=
  seDomain_closure_segment_right_of_ne hab hd0 hdπ hz
    (fun heq ↦ by rw [heq, ofReal_re] at hre; linarith) hne hs

/-- Open-segment inclusion toward the left endpoint from boundary points of
$\overline{\psi^{\mathrm{SE}}(\mathcal{D}_d)}$ ($a < b$, $0 < d < \pi$):
if $z \in \overline{\psi^{\mathrm{SE}}(\mathcal{D}_d)} \setminus \{a\}$ satisfies
$\mathrm{Re}\, z \le (a + b)/2$, then $(1 - s) a + s z \in \psi^{\mathrm{SE}}(\mathcal{D}_d)$
for every $s \in (0, 1)$. -/
theorem seDomain_closure_segment_left {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi)
    {z : ℂ} (hz : z ∈ closure (seDomain a b d)) (hne : z ≠ a) (hre : z.re ≤ (a + b) / 2)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ((1 - s : ℝ) : ℂ) * a + (s : ℂ) * z ∈ seDomain a b d := by
  have hz_refl : -z ∈ closure (seDomain (-b) (-a) d) := by
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hz
    exact mem_closure_iff_seq_limit.mpr
      ⟨fun n ↦ -u n, fun n ↦ neg_mem_seDomain_reflect.mpr (hu_mem n), hu_lim.neg⟩
  have h := seDomain_closure_segment_right (neg_lt_neg hab) hd0 hdπ hz_refl
    (fun heq ↦ hne (neg_inj.mp (by simpa using heq))) (by simp; linarith) hs
  rw [← neg_mem_seDomain_reflect]
  convert h using 1; push_cast; ring

/-- Right-endpoint star-shapedness of `seDomain a b d` ($a < b$, $0 < d < \pi$):
for $z \in \psi^{\mathrm{SE}}(\mathcal{D}_d)$ and $s \in (0, 1]$,
$(1 - s) b + s z \in \psi^{\mathrm{SE}}(\mathcal{D}_d)$. -/
theorem seDomain_starShaped_right {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi)
    {z : ℂ} (hz : z ∈ seDomain a b d) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ((1 - s : ℝ) : ℂ) * b + (s : ℂ) * z ∈ seDomain a b d := by
  rcases hs.2.eq_or_lt with rfl | hs_lt
  · simpa using hz
  · obtain ⟨hza, hzb, _, _⟩ := (mem_seDomain_iff hab hd0 hdπ).mp hz
    exact seDomain_closure_segment_right_of_ne hab hd0 hdπ (subset_closure hz) hza hzb ⟨hs.1, hs_lt⟩

/-- Left-endpoint star-shapedness of `seDomain a b d` ($a < b$, $0 < d < \pi$):
for $z \in \psi^{\mathrm{SE}}(\mathcal{D}_d)$ and $s \in (0, 1]$,
$(1 - s) a + s z \in \psi^{\mathrm{SE}}(\mathcal{D}_d)$. -/
theorem seDomain_starShaped_left {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi)
    {z : ℂ} (hz : z ∈ seDomain a b d) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ((1 - s : ℝ) : ℂ) * a + (s : ℂ) * z ∈ seDomain a b d := by
  have h := seDomain_starShaped_right (neg_lt_neg hab) hd0 hdπ
    (neg_mem_seDomain_reflect.mpr hz) hs
  rw [← neg_mem_seDomain_reflect]
  convert h using 1; push_cast; ring

/-- Half-open vertical-midpoint segment inclusion from boundary points of
$\overline{\psi^{\mathrm{SE}}(\mathcal{D}_d)}$ ($a < b$, $0 < d < \pi$):
if $z \in \overline{\psi^{\mathrm{SE}}(\mathcal{D}_d)}$ satisfies $\mathrm{Re}\, z = (a + b)/2$,
then $(a + b)/2 + \mathrm{i} t\,\mathrm{Im}\, z \in \psi^{\mathrm{SE}}(\mathcal{D}_d)$ for every
$t \in [0, 1)$. -/
theorem seDomain_closure_vertical_midpoint {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi) {z : ℂ} (hz : z ∈ closure (seDomain a b d)) (hre : z.re = (a + b) / 2)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (((a + b) / 2 : ℝ) : ℂ) + ((t * z.im : ℝ) : ℂ) * I ∈ seDomain a b d := by
  rcases eq_or_ne z.im 0 with hy0 | hy0
  · simp only [hy0, mul_zero, ofReal_zero, zero_mul, add_zero]
    exact Ioo_subset_seDomain hab hd0 ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  · have hza : z ≠ a := fun heq ↦ by rw [heq, ofReal_re] at hre; linarith
    have hzb : z ≠ b := fun heq ↦ by rw [heq, ofReal_re] at hre; linarith
    have hcos_ge := cos_le_re_div_norm_of_mem_closure_seDomain hab hd0 hdπ hz hza hzb
    let h₀ : ℝ := (b - a) / 2
    have hh₀ : 0 < h₀ := by dsimp [h₀]; linarith
    have hsa : ∀ u : ℝ, (((a + b) / 2 : ℝ) : ℂ) + (u : ℂ) * I - a = (h₀ : ℂ) + (u : ℂ) * I :=
      fun u ↦ by dsimp [h₀]; push_cast; ring
    have hsb : ∀ u : ℝ, (b : ℂ) - ((((a + b) / 2 : ℝ) : ℂ) + (u : ℂ) * I) =
        (h₀ : ℂ) - (u : ℂ) * I := fun u ↦ by dsimp [h₀]; push_cast; ring
    have hne_p : ∀ u : ℝ, (h₀ : ℂ) + (u : ℂ) * I ≠ 0 := fun u heq ↦ by
      have := congr_arg Complex.re heq; simp at this; linarith
    have hne_n : ∀ u : ℝ, (h₀ : ℂ) - (u : ℂ) * I ≠ 0 := fun u heq ↦ by
      have := congr_arg Complex.re heq; simp at this; linarith
    have hnorm_u : ∀ u : ℝ,
        ‖((((a + b) / 2 : ℝ) : ℂ) + (u : ℂ) * I - a) /
          ((b : ℂ) - ((((a + b) / 2 : ℝ) : ℂ) + (u : ℂ) * I))‖ = 1 := fun u ↦ by
      rw [hsa, hsb, norm_div, show (h₀ : ℂ) - (u : ℂ) * I = starRingEnd ℂ ((h₀ : ℂ) + (u : ℂ) * I)
        by simp [sub_eq_add_neg], Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (hne_p u))]
    have hre_u : ∀ u : ℝ,
        (((((a + b) / 2 : ℝ) : ℂ) + (u : ℂ) * I - a) /
          ((b : ℂ) - ((((a + b) / 2 : ℝ) : ℂ) + (u : ℂ) * I))).re =
          (h₀ ^ 2 - u ^ 2) / (h₀ ^ 2 + u ^ 2) := fun u ↦ by
      rw [hsa, hsb, Complex.div_re, Complex.normSq_apply]
      simp only [add_re, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, sub_im, mul_im, zero_add, sub_zero]
      ring
    have hz_eq : (((a + b) / 2 : ℝ) : ℂ) + (z.im : ℂ) * I = z := by rw [← hre, Complex.re_add_im]
    have hzt_a : (((a + b) / 2 : ℝ) : ℂ) + ((t * z.im : ℝ) : ℂ) * I ≠ a :=
      sub_ne_zero.mp (by rw [hsa]; exact hne_p _)
    have hzt_b : (((a + b) / 2 : ℝ) : ℂ) + ((t * z.im : ℝ) : ℂ) * I ≠ b := fun heq ↦
      hne_n (t * z.im) (by rw [← hsb, heq, sub_self])
    refine mem_seDomain_of_cos_lt_re_div_norm hab hd0 hdπ hzt_a hzt_b ?_
    rw [hnorm_u (t * z.im), div_one, hre_u (t * z.im)]
    rw [← hz_eq, hnorm_u z.im, div_one, hre_u z.im] at hcos_ge
    refine hcos_ge.trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have ht_sq : (t * z.im) ^ 2 < z.im ^ 2 := by
      rw [mul_pow]
      exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero hy0) (by nlinarith [ht.1, ht.2])
    nlinarith [sq_pos_of_pos hh₀]

/-- Vertical-midpoint segment inclusion in `seDomain a b d` ($a < b$, $0 < d < \pi$). -/
theorem seDomain_vertical_midpoint {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi)
    {z : ℂ} (hz : z ∈ seDomain a b d) (hre : z.re = (a + b) / 2) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (((a + b) / 2 : ℝ) : ℂ) + ((t * z.im : ℝ) : ℂ) * I ∈ seDomain a b d := by
  rcases ht.2.eq_or_lt with rfl | ht_lt
  · simpa [← hre, Complex.re_add_im] using hz
  · exact seDomain_closure_vertical_midpoint hab hd0 hdπ (subset_closure hz) hre ⟨ht.1, ht_lt⟩

private lemma exp_half_div_two_cosh_le_min (u : ℝ) :
    Real.exp (u / 2) / (2 * Real.cosh (u / 2)) ≤ min 1 (Real.exp u) := by
  rw [Real.cosh_eq, show 2 * ((Real.exp (u / 2) + Real.exp (-(u / 2))) / 2) =
    Real.exp (u / 2) + Real.exp (-(u / 2)) by ring, le_min_iff]
  have h1 := Real.exp_pos (u / 2)
  have h2 := Real.exp_pos (-(u / 2))
  refine ⟨(div_le_one (by positivity)).mpr (by linarith), (div_le_iff₀ (by positivity)).mpr ?_⟩
  have hexp : Real.exp u * Real.exp (-(u / 2)) = Real.exp (u / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  nlinarith [Real.exp_pos u]

/-- Left-endpoint strip decay of `seTransform` on $\overline{\mathcal{D}_d}$
($a < b$, $0 < d < \pi$):
$|\psi^{\mathrm{SE}}(\zeta) - a| \le \frac{b - a}{\cos(d / 2)} \min(1, e^{\mathrm{Re}\,\zeta})$. -/
theorem norm_seTransform_sub_left_le {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi)
    {ζ : ℂ} (hζ : ζ ∈ Quadrature.closedStrip d) :
    ‖seTransform a b ζ - a‖ ≤ ((b - a) / Real.cos (d / 2)) * min 1 (Real.exp ζ.re) := by
  have hd2_pos : 0 < Real.cos (d / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [seTransform_sub_left_of_cosh_ne_zero a b (cosh_half_ne_zero hd0 hdπ hζ), norm_div, norm_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hab).le, Complex.norm_exp,
    Complex.norm_ofNat, show (ζ / 2).re = ζ.re / 2 by simp]
  calc (b - a) * Real.exp (ζ.re / 2) / (2 * ‖Complex.cosh (ζ / 2)‖)
    _ ≤ (b - a) * Real.exp (ζ.re / 2) / (2 * (Real.cos (d / 2) * Real.cosh (ζ.re / 2))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (norm_cosh_half_ge hd0 hdπ hζ) zero_le_two)
    _ = ((b - a) / Real.cos (d / 2)) * (Real.exp (ζ.re / 2) / (2 * Real.cosh (ζ.re / 2))) := by ring
    _ ≤ ((b - a) / Real.cos (d / 2)) * min 1 (Real.exp ζ.re) :=
        mul_le_mul_of_nonneg_left (exp_half_div_two_cosh_le_min ζ.re)
          (div_nonneg (sub_pos.mpr hab).le hd2_pos.le)

/-- Right-endpoint strip decay of `seTransform` on $\overline{\mathcal{D}_d}$
($a < b$, $0 < d < \pi$):
$|b - \psi^{\mathrm{SE}}(\zeta)| \le \frac{b - a}{\cos(d / 2)} \min(1, e^{-\mathrm{Re}\,\zeta})$. -/
theorem norm_right_sub_seTransform_le {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi)
    {ζ : ℂ} (hζ : ζ ∈ Quadrature.closedStrip d) :
    ‖(b : ℂ) - seTransform a b ζ‖ ≤ ((b - a) / Real.cos (d / 2)) * min 1 (Real.exp (-ζ.re)) := by
  have h := norm_seTransform_sub_left_le (neg_lt_neg hab) hd0 hdπ (ζ := -ζ)
    (by simpa [Quadrature.mem_closedStrip_iff] using hζ)
  rw [seTransform_reflect] at h
  have h1 : -seTransform a b ζ - ((-b : ℝ) : ℂ) = (b : ℂ) - seTransform a b ζ := by push_cast; ring
  have h2 : -a - -b = b - a := by ring
  rw [h1, h2, neg_re] at h
  exact h

/-- Complex endpoint-product identity for `seComplexDeriv` on $\overline{\mathcal{D}_d}$
($a < b$, $0 < d < \pi$). -/
theorem seComplexDeriv_eq_endpoint_prod {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi)
    {ζ : ℂ} (hζ : ζ ∈ Quadrature.closedStrip d) :
    seComplexDeriv a b ζ =
      (seTransform a b ζ - a) * ((b : ℂ) - seTransform a b ζ) / ((b : ℂ) - a) := by
  have hcosh := cosh_half_ne_zero hd0 hdπ hζ
  have hba : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hab.ne')
  have hprod : (seTransform a b ζ - a) * ((b : ℂ) - seTransform a b ζ) / ((b : ℂ) - a) =
      ((b : ℂ) - a) / 4 * (1 - Complex.tanh (ζ / 2) ^ 2) := by
    rw [seTransform_def]; push_cast; field_simp [hba]; ring
  rw [hprod, seComplexDeriv_def, Complex.tanh_eq_sinh_div_cosh]
  have hid := Complex.cosh_sq_sub_sinh_sq (ζ / 2)
  have h1 : 1 - (Complex.sinh (ζ / 2) / Complex.cosh (ζ / 2)) ^ 2 =
      1 / Complex.cosh (ζ / 2) ^ 2 := by
    field_simp [hcosh]; linear_combination hid
  rw [h1]; push_cast; ring

/-- Single-exponential strip decay of `seComplexDeriv` on $\overline{\mathcal{D}_d}$
($a < b$, $0 < d < \pi$):
$|(\psi^{\mathrm{SE}})'(\zeta)| \le \frac{b - a}{\cos^2(d / 2)} e^{-|\mathrm{Re}\,\zeta|}$. -/
theorem norm_seComplexDeriv_le {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi)
    {ζ : ℂ} (hζ : ζ ∈ Quadrature.closedStrip d) :
    ‖seComplexDeriv a b ζ‖ ≤ ((b - a) / Real.cos (d / 2) ^ 2) * Real.exp (-|ζ.re|) := by
  have hd2_pos : 0 < Real.cos (d / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcosh4 : Real.exp |ζ.re| ≤ 4 * Real.cosh (ζ.re / 2) ^ 2 := by
    have h2 : Real.exp (|ζ.re| / 2) ≤ 2 * Real.cosh (ζ.re / 2) := by
      rw [← Real.cosh_abs (ζ.re / 2), abs_div, abs_two, Real.cosh_eq]
      linarith [Real.exp_pos (-(|ζ.re| / 2))]
    calc Real.exp |ζ.re| = Real.exp (|ζ.re| / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
      _ ≤ (2 * Real.cosh (ζ.re / 2)) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h2 2
      _ = 4 * Real.cosh (ζ.re / 2) ^ 2 := by ring
  rw [seComplexDeriv_def, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (sub_pos.mpr hab).le, Complex.norm_ofNat, Real.exp_neg, ← div_eq_mul_inv,
    div_div]
  refine div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by positivity) ?_
  calc Real.cos (d / 2) ^ 2 * Real.exp |ζ.re|
    _ ≤ 4 * (Real.cos (d / 2) * Real.cosh (ζ.re / 2)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hcosh4 (sq_nonneg (Real.cos (d / 2))); linarith
    _ ≤ 4 * ‖Complex.cosh (ζ / 2)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (norm_cosh_half_ge hd0 hdπ hζ) 2) (by norm_num)

/-- Weighted pullback decay on $\mathcal{D}_d$ under endpoint algebraic singularities
$|f(z)| \le L |z - a|^{\alpha - 1}|b - z|^{\alpha - 1}$ ($\alpha > 0$, $L \ge 0$). -/
theorem norm_mul_seComplexDeriv_le_of_endpoint_rpow {a b d α L : ℝ} {f : ℂ → ℂ}
    (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi) (hα : 0 < α) (hL : 0 ≤ L)
    (hf : ∀ z ∈ seDomain a b d, ‖f z‖ ≤ L * ‖z - a‖ ^ (α - 1) * ‖(b : ℂ) - z‖ ^ (α - 1))
    {ζ : ℂ} (hζ : ζ ∈ Quadrature.openStrip d) :
    ‖f (seTransform a b ζ) * seComplexDeriv a b ζ‖ ≤
      L * (b - a) ^ (2 * α - 1) * Real.cos (d / 2) ^ (-2 * α) * Real.exp (-α * |ζ.re|) := by
  have hζ_cl := Quadrature.openStrip_subset_closedStrip d hζ
  obtain ⟨hne_a, hne_b, _⟩ :=
    ratio_seTransform_of_cosh_ne_zero hab (cosh_half_ne_zero hd0 hdπ hζ_cl)
  have hd2_pos : 0 < Real.cos (d / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  set z := seTransform a b ζ
  have hza_pos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_a)
  have hbz_pos : 0 < ‖(b : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_b.symm)
  rw [seComplexDeriv_eq_endpoint_prod hab hd0 hdπ hζ_cl, norm_mul, norm_div, norm_mul,
    show ‖(b : ℂ) - a‖ = b - a by
      rw [← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hba.le]]
  have hprod_le : ‖z - a‖ * ‖(b : ℂ) - z‖ ≤
      (b - a) ^ 2 / Real.cos (d / 2) ^ 2 * Real.exp (-|ζ.re|) := by
    have hmin : min 1 (Real.exp ζ.re) * min 1 (Real.exp (-ζ.re)) = Real.exp (-|ζ.re|) := by
      rcases le_total ζ.re 0 with hre | hre
      · rw [min_eq_right (Real.exp_le_one_iff.mpr hre),
          min_eq_left (Real.one_le_exp (by linarith)), mul_one, abs_of_nonpos hre, neg_neg]
      · rw [min_eq_left (Real.one_le_exp hre),
          min_eq_right (Real.exp_le_one_iff.mpr (by linarith)), one_mul, abs_of_nonneg hre]
    have hmul := mul_le_mul (norm_seTransform_sub_left_le hab hd0 hdπ hζ_cl)
      (norm_right_sub_seTransform_le hab hd0 hdπ hζ_cl) (norm_nonneg _) (by positivity)
    calc ‖z - a‖ * ‖(b : ℂ) - z‖ ≤ _ := hmul
      _ = (b - a) ^ 2 / Real.cos (d / 2) ^ 2 * Real.exp (-|ζ.re|) := by rw [← hmin]; ring
  have hrpow_id : ∀ x : ℝ, 0 < x → x ^ (α - 1) * x = x ^ α := fun x hx ↦ by
    rw [← Real.rpow_add_one hx.ne']; ring_nf
  calc ‖f z‖ * (‖z - a‖ * ‖(b : ℂ) - z‖ / (b - a))
    _ ≤ (L * ‖z - a‖ ^ (α - 1) * ‖(b : ℂ) - z‖ ^ (α - 1)) *
          (‖z - a‖ * ‖(b : ℂ) - z‖ / (b - a)) :=
        mul_le_mul_of_nonneg_right (hf z ⟨ζ, hζ, rfl⟩) (by positivity)
    _ = L / (b - a) * (‖z - a‖ * ‖(b : ℂ) - z‖) ^ α := by
        rw [Real.mul_rpow hza_pos.le hbz_pos.le, ← hrpow_id _ hza_pos, ← hrpow_id _ hbz_pos]; ring
    _ ≤ L / (b - a) * ((b - a) ^ 2 / Real.cos (d / 2) ^ 2 * Real.exp (-|ζ.re|)) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hprod_le hα.le) (by positivity)
    _ = L * (b - a) ^ (2 * α - 1) * Real.cos (d / 2) ^ (-2 * α) * Real.exp (-α * |ζ.re|) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.div_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (b - a) 2, ← Real.rpow_mul hba.le,
          ← Real.rpow_natCast (Real.cos (d / 2)) 2, ← Real.rpow_mul hd2_pos.le,
          show ((2 : ℕ) : ℝ) * α = 2 * α by norm_num,
          ← Real.exp_mul, show (-2 * α : ℝ) = -(2 * α) by ring, Real.rpow_neg hd2_pos.le,
          Real.rpow_sub hba, Real.rpow_one]
        ring_nf

end Sinc
