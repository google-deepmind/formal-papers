module

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic
import TauCeti.Analysis.Fourier.Inversion

/-!
# Vertical-Line Bromwich Inversion, Sequential Homeomorphism, and Dual Transpose Isomorphism

This module establishes vertical-line Bromwich Laplace inversion along arbitrary abscissae
$\mathrm{Re}\,z = \sigma$, the full fixed-interval and inductive Paley--Wiener equivalences between
`𝓓(posHalfLine, ℂ)` and `PaleyWiener.OneSidedPaleyWienerSpace`, the sequential homeomorphism, and
the canonical dual transpose isomorphism, following:
1. Vertical-line Bromwich Laplace inversion `PaleyWiener.bromwichInversion`, smoothness and compact
   support on $[a_0, a]$, right- and left-inverse identities with `PaleyWiener.oneSidedLaplace`,
   and abscissa independence `PaleyWiener.bromwichInversion_eq_zero_abscissa`.
2. Fixed-interval characterization
   `PaleyWiener.contDiff_and_tsupport_subset_Icc_iff_oneSidedPaleyWiener`
   and the canonical $\mathbb{C}$-linear isomorphism `PaleyWiener.oneSidedLaplaceEquiv` between
   `𝓓(posHalfLine, ℂ)` and `PaleyWiener.OneSidedPaleyWienerSpace`.
3. Sequential convergence `PaleyWiener.IsSeqTendstoOneSidedPW`, sequential homeomorphism
   `PaleyWiener.isSeqTendstoOneSidedPW_oneSidedLaplaceEquiv_iff`, the sequential dual
   `PaleyWiener.oneSidedPaleyWienerSeqDual`, and the transpose isomorphism
   `PaleyWiener.oneSidedLaplaceTransposeEquiv`.

## Main declarations

- `PaleyWiener.bromwichInversion`, `PaleyWiener.bromwichInversion_eq_zero_abscissa`,
  `PaleyWiener.oneSidedLaplace_bromwichInversion_zero`,
  `PaleyWiener.bromwichInversion_zero_oneSidedLaplace`
- `PaleyWiener.contDiff_and_tsupport_subset_Icc_iff_oneSidedPaleyWiener`,
  `PaleyWiener.oneSidedLaplaceEquiv`
- `PaleyWiener.IsSeqTendstoOneSidedPW`,
  `PaleyWiener.isSeqTendstoOneSidedPW_oneSidedLaplaceEquiv_iff`,
  `PaleyWiener.oneSidedPaleyWienerSeqDual`, `PaleyWiener.oneSidedLaplaceTransposeEquiv`
-/

@[expose] public section

section BromwichInversion

open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Topology FourierTransform SchwartzMap

namespace PaleyWiener

/-- Vertical-line Bromwich Laplace inversion formula
$(\mathcal{L}_\sigma^{-1} w)(t) =
\frac{1}{2\pi} \int_{\mathbb{R}} \mathrm{e}^{(\sigma + \mathrm{i}\xi)t}
w(\sigma + \mathrm{i}\xi)\,\mathrm{d}\xi$ along $\mathrm{Re}\,z = \sigma$. -/
noncomputable def bromwichInversion (σ : ℝ) (w : ℂ → ℂ) (t : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ))⁻¹ * ∫ ξ : ℝ, Complex.exp ((σ + ξ * Complex.I) * t) * w (σ + ξ * Complex.I)

/-- Definitional unfolding of `bromwichInversion`. -/
lemma bromwichInversion_def (σ : ℝ) (w : ℂ → ℂ) (t : ℝ) :
    bromwichInversion σ w t =
      ((2 * Real.pi : ℂ))⁻¹ *
        ∫ ξ : ℝ, Complex.exp ((σ + ξ * Complex.I) * t) * w (σ + ξ * Complex.I) := rfl

/-- `bromwichInversion σ` vanishes on the zero function. -/
@[simp, grind =]
lemma bromwichInversion_zero_right (σ : ℝ) (t : ℝ) :
    bromwichInversion σ 0 t = 0 := by
  simp [bromwichInversion_def]

/-- For $a_0 \le a$ and `IsOneSidedPaleyWienerOn w a₀ a`, `bromwichInversion 0 w` equals the
shifted inverse Fourier transform of the centered rapid Paley--Wiener Schwartz function. -/
lemma bromwichInversion_zero_eq_fourierInv_centered {w : ℂ → ℂ} {a₀ a : ℝ} (ha : a₀ ≤ a)
    (hw : IsOneSidedPaleyWienerOn w a₀ a) :
    bromwichInversion 0 w = fun t : ℝ ↦
      (𝓕⁻ (schwartzOfRapidPaleyWiener (by linarith : 0 ≤ (a - a₀) / 2)
        (isRapidPaleyWiener_centered_of_isOneSidedPaleyWienerOn hw)) : 𝓢(ℝ, ℂ))
        (t - (a₀ + a) / 2) := by
  let c : ℝ := (a₀ + a) / 2
  ext t
  rw [bromwichInversion_def, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  have hm := Measure.integral_comp_mul_left (fun ξ : ℝ ↦
    Complex.exp (((0 : ℝ) + (ξ : ℂ) * Complex.I) * (t : ℂ)) *
      w ((0 : ℝ) + (ξ : ℂ) * Complex.I)) (2 * Real.pi)
  have hm' : (∫ ξ : ℝ, Complex.exp (((0 : ℝ) + (ξ : ℂ) * Complex.I) * (t : ℂ)) *
      w ((0 : ℝ) + (ξ : ℂ) * Complex.I)) = (2 * (Real.pi : ℂ)) *
    ∫ η : ℝ, Complex.exp (((0 : ℝ) + ((2 * Real.pi * η : ℝ) : ℂ) * Complex.I) * (t : ℂ)) *
      w ((0 : ℝ) + ((2 * Real.pi * η : ℝ) : ℂ) * Complex.I) := by
    have hpos : |(2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ :=
      abs_of_pos (inv_pos.mpr Real.two_pi_pos)
    rw [hpos, Complex.real_smul, Complex.ofReal_inv] at hm
    have hne : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hcast : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
    rw [hcast] at hm
    exact (inv_mul_eq_iff_eq_mul₀ hne).mp hm.symm
  rw [hm', inv_mul_cancel_left₀ (by exact_mod_cast Real.two_pi_pos.ne')]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp only [schwartzOfRapidPaleyWiener_apply]
  have hexp : Complex.exp (↑(-2 * Real.pi * η * -(t - c)) * Complex.I) *
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * (η : ℂ)) *
        w (2 * (Real.pi : ℂ) * Complex.I * (η : ℂ))) =
      Complex.exp (((0 : ℝ) + ((2 * Real.pi * η : ℝ) : ℂ) * Complex.I) * (t : ℂ)) *
        w ((0 : ℝ) + ((2 * Real.pi * η : ℝ) : ℂ) * Complex.I) := by
    rw [← mul_assoc, ← Complex.exp_add]
    congr 1 <;> (congr 1; push_cast; ring)
  exact hexp.symm

/-- `bromwichInversion 0 w` is smooth (`ContDiff ℝ ∞`) whenever `IsOneSidedPaleyWienerOn w a₀ a`. -/
theorem contDiff_bromwichInversion_zero {w : ℂ → ℂ} {a₀ a : ℝ} (ha : a₀ ≤ a)
    (hw : IsOneSidedPaleyWienerOn w a₀ a) : ContDiff ℝ ∞ (bromwichInversion 0 w) := by
  rw [bromwichInversion_zero_eq_fourierInv_centered ha hw]
  exact (SchwartzMap.smooth' _).comp (contDiff_id.sub contDiff_const)

/-- `bromwichInversion 0 w` is supported on $[a_0, a]$ whenever `IsOneSidedPaleyWienerOn w a₀ a`. -/
theorem isSupportedOnIcc_bromwichInversion_zero {w : ℂ → ℂ} {a₀ a : ℝ} (ha : a₀ ≤ a)
    (hw : IsOneSidedPaleyWienerOn w a₀ a) : IsSupportedOnIcc (bromwichInversion 0 w) a₀ a := by
  rw [bromwichInversion_zero_eq_fourierInv_centered ha hw]
  intro t ht
  refine isSupportedInIcc_fourierInv_schwartz (by linarith)
    (isRapidPaleyWiener_centered_of_isOneSidedPaleyWienerOn hw) (t - (a₀ + a) / 2) ?_
  by_contra hle; rw [not_lt, abs_le] at hle
  exact ht ⟨by linarith [hle.1], by linarith [hle.2]⟩

/-- Right-inverse identity: `oneSidedLaplace (bromwichInversion 0 w) = w` for
`IsOneSidedPaleyWienerOn w a₀ a` with $0 < a_0 \le a$. -/
theorem oneSidedLaplace_bromwichInversion_zero {w : ℂ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (hw : IsOneSidedPaleyWienerOn w a₀ a) : oneSidedLaplace (bromwichInversion 0 w) = w := by
  let c : ℝ := (a₀ + a) / 2
  have hR : 0 ≤ (a - a₀) / 2 := by linarith
  let hF := isRapidPaleyWiener_centered_of_isOneSidedPaleyWienerOn hw
  ext z
  rw [oneSidedLaplace_eq_exp_mul_fourierLaplaceInterval ha₀
    (isSupportedOnIcc_bromwichInversion_zero ha hw) z]
  have hshift : (fun x : ℝ ↦ bromwichInversion 0 w (x + c)) =
      ⇑(𝓕⁻ (schwartzOfRapidPaleyWiener hR hF) : 𝓢(ℝ, ℂ)) := by
    ext x; rw [bromwichInversion_zero_eq_fourierInv_centered ha hw]
    dsimp only [c]; rw [add_sub_cancel_right]
  change Complex.exp (-(c : ℂ) * z) *
    fourierLaplaceInterval ((a - a₀) / 2) (fun x ↦ bromwichInversion 0 w (x + c))
      (z / (2 * Real.pi * Complex.I)) = w z
  rw [hshift, fourierLaplaceInterval_fourierInv_schwartz hR hF]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero
  have hz_cancel : 2 * (Real.pi : ℂ) * Complex.I * (z / (2 * Real.pi * Complex.I)) = z := by
    field_simp [hpi]
  have hexp_cancel : Complex.exp (-(c : ℂ) * z) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * (z / (2 * Real.pi * Complex.I))) =
      1 := by
    rw [← Complex.exp_add]
    have h0 : -(c : ℂ) * z +
        2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * (z / (2 * Real.pi * Complex.I)) = 0 := by
      field_simp [hpi]; ring
    rw [h0, Complex.exp_zero]
  dsimp only
  rw [hz_cancel, ← mul_assoc, hexp_cancel, one_mul]

/-- Uniqueness of the one-sided Laplace transform: two continuous functions supported on
$[b_0, b] \subset (0, \infty)$ ($0 < b_0$) with equal one-sided Laplace transforms are equal. -/
lemma eq_of_oneSidedLaplace_eq_of_continuous {f₁ f₂ : ℝ → ℂ} {b₀ b : ℝ} (hb₀ : 0 < b₀)
    (hf₁_cont : Continuous f₁) (hf₁_supp : IsSupportedOnIcc f₁ b₀ b)
    (hf₂_cont : Continuous f₂) (hf₂_supp : IsSupportedOnIcc f₂ b₀ b)
    (hlap : oneSidedLaplace f₁ = oneSidedLaplace f₂) : f₁ = f₂ := by
  let c : ℝ := (b₀ + b) / 2
  let R : ℝ := (b - b₀) / 2
  let d : ℝ → ℂ := f₁ - f₂
  have hd_supp : IsSupportedOnIcc d b₀ b := fun t ht ↦ by
    dsimp only [d, Pi.sub_apply]; rw [hf₁_supp t ht, hf₂_supp t ht, sub_zero]
  have hd_cont : Continuous d := hf₁_cont.sub hf₂_cont
  have hd_shift_supp : IsSupportedInIcc R (fun x ↦ d (x + c)) := fun x hx ↦
    hd_supp (x + c) fun hmem ↦ hx.not_ge <| abs_le.mpr
      ⟨by dsimp [c, R] at *; linarith [hmem.1], by dsimp [c, R] at *; linarith [hmem.2]⟩
  have hfour_zero : ∀ ξ : ℝ, 𝓕 (fun x ↦ d (x + c)) ξ = 0 := fun ξ ↦ by
    rw [← fourierLaplaceInterval_ofReal_eq_fourier hd_shift_supp]
    have hlap_d : oneSidedLaplace d (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) = 0 := by
      have hadd := oneSidedLaplace_add hd_supp hd_cont hf₂_supp hf₂_cont
        (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))
      rw [sub_add_cancel, hlap] at hadd
      linear_combination -hadd
    rw [oneSidedLaplace_eq_exp_mul_fourierLaplaceInterval hb₀ hd_supp] at hlap_d
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero
    have hxi : (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) / (2 * Real.pi * Complex.I) = (ξ : ℂ) := by
      field_simp [hpi]
    rw [hxi] at hlap_d
    exact (mul_eq_zero.mp hlap_d).resolve_left (Complex.exp_ne_zero _)
  have hcont_shift : Continuous (fun x ↦ d (x + c)) :=
    hd_cont.comp (continuous_id.add continuous_const)
  have hd_zero_fn : (fun x ↦ d (x + c)) = 0 :=
    hcont_shift.eq_zero_of_fourier_eq_zero
      (hcont_shift.integrable_of_hasCompactSupport hd_shift_supp.hasCompactSupport)
      (funext hfour_zero)
  ext t
  have ht : d ((t - c) + c) = 0 := congr_fun hd_zero_fn (t - c)
  rw [sub_add_cancel] at ht
  exact sub_eq_zero.mp ht

/-- Left-inverse identity: for any smooth $f$ supported on $[a_0, a]$ ($0 < a_0 \le a$),
`bromwichInversion 0 (oneSidedLaplace f) = f`. -/
theorem bromwichInversion_zero_oneSidedLaplace {f : ℝ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀)
    (ha : a₀ ≤ a) (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : IsSupportedOnIcc f a₀ a) :
    bromwichInversion 0 (oneSidedLaplace f) = f := by
  have hw := isOneSidedPaleyWienerOn_oneSidedLaplace ha₀ ha hf_smooth hf_supp
  exact eq_of_oneSidedLaplace_eq_of_continuous ha₀
    (contDiff_bromwichInversion_zero ha hw).continuous
    (isSupportedOnIcc_bromwichInversion_zero ha hw) hf_smooth.continuous hf_supp
    (oneSidedLaplace_bromwichInversion_zero ha₀ ha hw)

/-- Bromwich vertical-line independence: for any $\sigma \in \mathbb{R}$ and any $w$ satisfying
`IsOneSidedPaleyWienerOn w a₀ a` ($0 < a_0 \le a$),
`bromwichInversion σ w = bromwichInversion 0 w`. -/
theorem bromwichInversion_eq_zero_abscissa {w : ℂ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (hw : IsOneSidedPaleyWienerOn w a₀ a) (σ : ℝ) :
    bromwichInversion σ w = bromwichInversion 0 w := by
  let fσ : ℝ → ℂ := fun t ↦ Complex.exp (-(σ : ℂ) * (t : ℂ)) * bromwichInversion 0 w t
  have hfσ_smooth : ContDiff ℝ ∞ fσ :=
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).mul
      (contDiff_bromwichInversion_zero ha hw)
  have hfσ_supp : IsSupportedOnIcc fσ a₀ a := fun t ht ↦ by
    dsimp only [fσ]; rw [isSupportedOnIcc_bromwichInversion_zero ha hw t ht, mul_zero]
  have hlap_fσ : oneSidedLaplace fσ = fun z : ℂ ↦ w (z + σ) := by
    ext z
    rw [← oneSidedLaplace_bromwichInversion_zero ha₀ ha hw]
    simp only [oneSidedLaplace_def, fσ]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  ext t
  have ht := congr_fun (bromwichInversion_zero_oneSidedLaplace ha₀ ha hfσ_smooth hfσ_supp) t
  rw [hlap_fσ] at ht
  have hmul := congr_arg (Complex.exp ((σ : ℂ) * (t : ℂ)) * ·) ht
  have hrhs : Complex.exp ((σ : ℂ) * (t : ℂ)) * fσ t = bromwichInversion 0 w t := by
    dsimp only [fσ]
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : (σ : ℂ) * (t : ℂ) + -(σ : ℂ) * (t : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  rw [hrhs, bromwichInversion_def, ← mul_assoc,
    mul_comm (Complex.exp _) ((2 * (Real.pi : ℂ))⁻¹), mul_assoc, ← integral_const_mul] at hmul
  rw [← hmul, bromwichInversion_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [← mul_assoc, ← Complex.exp_add]
  congr 1 <;> (congr 1; push_cast; ring)

/-- Full one-sided Laplace Paley--Wiener equivalence on $[a_0, a] \subset (0, \infty)$. -/
theorem contDiff_and_tsupport_subset_Icc_iff_oneSidedPaleyWiener {f : ℝ → ℂ} {a₀ a : ℝ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) :
    (ContDiff ℝ ∞ f ∧ tsupport f ⊆ Icc a₀ a) ↔
      ∃ w : ℂ → ℂ, IsOneSidedPaleyWienerOn w a₀ a ∧ f = bromwichInversion 0 w := by
  rw [tsupport_subset_Icc_iff_isSupportedOnIcc]
  exact ⟨fun ⟨hf_smooth, hf_supp⟩ ↦ ⟨oneSidedLaplace f,
      isOneSidedPaleyWienerOn_oneSidedLaplace ha₀ ha hf_smooth hf_supp,
      (bromwichInversion_zero_oneSidedLaplace ha₀ ha hf_smooth hf_supp).symm⟩,
    fun ⟨w, hw, hfw⟩ ↦ hfw ▸ ⟨contDiff_bromwichInversion_zero ha hw,
      isSupportedOnIcc_bromwichInversion_zero ha hw⟩⟩

/-- Canonical $\mathbb{C}$-linear Paley--Wiener isomorphism
$\mathcal{L} : \mathcal{D}(\mathbb{R}_+, \mathbb{C}) \simeq_{\mathbb{C}} \mathcal{Y}$. -/
noncomputable def oneSidedLaplaceEquiv : 𝓓(posHalfLine, ℂ) ≃ₗ[ℂ] OneSidedPaleyWienerSpace where
  toFun φ := ⟨oneSidedLaplace φ, isOneSidedPaleyWiener_oneSidedLaplace φ⟩
  map_add' φ ψ := by
    ext z
    obtain ⟨a₀₁, _, a₁, _, h₁⟩ := exists_isSupportedOnIcc_of_posTest φ
    obtain ⟨a₀₂, _, a₂, _, h₂⟩ := exists_isSupportedOnIcc_of_posTest ψ
    exact oneSidedLaplace_add h₁ φ.continuous h₂ ψ.continuous z
  map_smul' c φ := by ext z; exact oneSidedLaplace_smul c φ z
  invFun w :=
    let h := isOneSidedPaleyWiener_iff_exists_on.mp w.property
    mkPosTest h.choose_spec.1
      (contDiff_bromwichInversion_zero h.choose_spec.2.choose_spec.1 h.choose_spec.2.choose_spec.2)
      (isSupportedOnIcc_bromwichInversion_zero h.choose_spec.2.choose_spec.1
        h.choose_spec.2.choose_spec.2)
  left_inv φ := by
    ext t
    obtain ⟨a₀, ha₀, a, ha, hsupp⟩ := exists_isSupportedOnIcc_of_posTest φ
    exact congr_fun (bromwichInversion_zero_oneSidedLaplace ha₀ ha φ.contDiff hsupp) t
  right_inv w := by
    ext z
    let h := isOneSidedPaleyWiener_iff_exists_on.mp w.property
    exact congr_fun (oneSidedLaplace_bromwichInversion_zero h.choose_spec.1
      h.choose_spec.2.choose_spec.1 h.choose_spec.2.choose_spec.2) z

/-- Evaluating `oneSidedLaplaceEquiv φ` at $z \in \mathbb{C}$ gives `oneSidedLaplace φ z`. -/
@[simp, grind =]
theorem oneSidedLaplaceEquiv_apply (φ : 𝓓(posHalfLine, ℂ)) (z : ℂ) :
    (oneSidedLaplaceEquiv φ : ℂ → ℂ) z = oneSidedLaplace φ z := rfl

/-- Evaluating `oneSidedLaplaceEquiv.symm w` at $t \in \mathbb{R}$ gives
`bromwichInversion 0 w t`. -/
@[simp, grind =]
theorem oneSidedLaplaceEquiv_symm_apply (w : OneSidedPaleyWienerSpace) (t : ℝ) :
    oneSidedLaplaceEquiv.symm w t = bromwichInversion 0 w t := rfl

/-- Sequential convergence in `OneSidedPaleyWienerSpace`. -/
def IsSeqTendstoOneSidedPW (w : ℕ → OneSidedPaleyWienerSpace)
    (w₀ : OneSidedPaleyWienerSpace) : Prop :=
  ∃ a₀ > 0, ∃ a ≥ a₀, (∀ k : ℕ, IsOneSidedPaleyWienerOn (w k) a₀ a) ∧
    IsOneSidedPaleyWienerOn w₀ a₀ a ∧
    ∀ N : ℕ, ∀ ε > 0, ∀ᶠ k in atTop,
      (∀ z : ℂ, z.re ≤ 0 →
        (1 + ‖z‖) ^ N * Real.exp (a * z.re) * ‖(w k : ℂ → ℂ) z - (w₀ : ℂ → ℂ) z‖ ≤ ε) ∧
      (∀ z : ℂ, 0 ≤ z.re →
        (1 + ‖z‖) ^ N * Real.exp (a₀ * z.re) * ‖(w k : ℂ → ℂ) z - (w₀ : ℂ → ℂ) z‖ ≤ ε)

/-- Unfolding characterization of sequential convergence `IsSeqTendstoOneSidedPW` in
`OneSidedPaleyWienerSpace`. -/
@[simp, grind =]
theorem isSeqTendstoOneSidedPW_iff {w : ℕ → OneSidedPaleyWienerSpace}
    {w₀ : OneSidedPaleyWienerSpace} :
    IsSeqTendstoOneSidedPW w w₀ ↔
      ∃ a₀ > 0, ∃ a ≥ a₀, (∀ k : ℕ, IsOneSidedPaleyWienerOn (w k) a₀ a) ∧
        IsOneSidedPaleyWienerOn w₀ a₀ a ∧
        ∀ N : ℕ, ∀ ε > 0, ∀ᶠ k in atTop,
          (∀ z : ℂ, z.re ≤ 0 →
            (1 + ‖z‖) ^ N * Real.exp (a * z.re) * ‖(w k : ℂ → ℂ) z - (w₀ : ℂ → ℂ) z‖ ≤ ε) ∧
          (∀ z : ℂ, 0 ≤ z.re →
            (1 + ‖z‖) ^ N * Real.exp (a₀ * z.re) * ‖(w k : ℂ → ℂ) z - (w₀ : ℂ → ℂ) z‖ ≤ ε) :=
  Iff.rfl

/-- Every constant sequence in `OneSidedPaleyWienerSpace` converges to its value in
`IsSeqTendstoOneSidedPW`. -/
theorem isSeqTendstoOneSidedPW_const (w₀ : OneSidedPaleyWienerSpace) :
    IsSeqTendstoOneSidedPW (fun _ ↦ w₀) w₀ := by
  obtain ⟨a₀, ha₀, a, ha, hon⟩ := isOneSidedPaleyWiener_iff_exists_on.mp w₀.property
  refine ⟨a₀, ha₀, a, ha, fun _ ↦ hon, hon, fun _ _ hε ↦ Eventually.of_forall fun _ ↦ ?_⟩
  simp [hε.le]

/-- The constant sequence at `oneSidedLaplaceEquiv posBump12Test` does not converge to `0` in
`IsSeqTendstoOneSidedPW`. -/
theorem not_isSeqTendstoOneSidedPW_const_posBump12_zero :
    ¬ IsSeqTendstoOneSidedPW (fun _ ↦ oneSidedLaplaceEquiv posBump12Test) 0 := by
  rintro ⟨a₀, _, a, _, _, _, hlim⟩
  have hne : 0 < ‖oneSidedLaplace posBump12 0‖ :=
    norm_pos_iff.mpr oneSidedLaplace_posBump12_zero_ne_zero
  obtain ⟨k, hl, _⟩ := (hlim 0 (‖oneSidedLaplace posBump12 0‖ / 2) (half_pos hne)).exists
  have h0 := hl 0 le_rfl
  simp only [pow_zero, Complex.zero_re, mul_zero, Real.exp_zero, one_mul, ZeroMemClass.coe_zero,
    Pi.zero_apply, sub_zero, oneSidedLaplaceEquiv_apply] at h0
  have hcoe : ⇑posBump12Test = posBump12 := funext posBump12Test_apply
  rw [hcoe] at h0
  linarith

private lemma integrable_inv_one_add_abs_sq :
    Integrable (fun ξ : ℝ ↦ ((1 + |ξ|) ^ 2)⁻¹) volume := by
  have hfin : (Module.finrank ℝ ℝ : ℝ) < 2 := by norm_num [Module.finrank_self]
  have h1 : Integrable (fun ξ : ℝ ↦ (1 + |ξ|) ^ (-2 : ℝ)) volume := by
    simpa only [Real.norm_eq_abs] using integrable_one_add_norm (μ := (volume : Measure ℝ)) hfin
  exact h1.congr (Eventually.of_forall fun ξ ↦ by
    dsimp only; rw [Real.rpow_neg (by positivity), Real.rpow_ofNat])

/-- Quantitative bound on `derivSupSeminorm n (bromwichInversion 0 v)` from an imaginary-axis
bound $(1 + |\xi|)^{n + 2} \|v(\mathrm{i}\xi)\| \le M$ for `IsOneSidedPaleyWienerOn v a₀ a`
($0 < a_0 \le a$). -/
lemma derivSupSeminorm_bromwichInversion_zero_le {v : ℂ → ℂ} {a₀ a M : ℝ} (ha₀ : 0 < a₀)
    (ha : a₀ ≤ a) (hv : IsOneSidedPaleyWienerOn v a₀ a) (n : ℕ)
    (hb : ∀ ξ : ℝ, (1 + |ξ|) ^ (n + 2) * ‖v ((ξ : ℂ) * Complex.I)‖ ≤ M) :
    derivSupSeminorm n (bromwichInversion 0 v) ≤
      (2 * Real.pi)⁻¹ * M * ∫ ξ : ℝ, ((1 + |ξ|) ^ 2)⁻¹ := by
  have hv_smooth := contDiff_bromwichInversion_zero ha hv
  have hv_supp := isSupportedOnIcc_bromwichInversion_zero ha hv
  have hiter_smooth : ContDiff ℝ ∞ (_root_.iteratedDeriv n (bromwichInversion 0 v)) :=
    contDiff_top_iteratedDeriv hv_smooth n
  have hiter_eq : _root_.iteratedDeriv n (bromwichInversion 0 v) =
      bromwichInversion 0 (fun z ↦ z ^ n * v z) := by
    have hlap_eq : oneSidedLaplace (_root_.iteratedDeriv n (bromwichInversion 0 v)) =
        fun z ↦ z ^ n * v z := by
      ext z
      rw [oneSidedLaplace_iteratedDeriv ha₀ hv_smooth hv_supp n z,
        oneSidedLaplace_bromwichInversion_zero ha₀ ha hv]
    exact (bromwichInversion_zero_oneSidedLaplace ha₀ ha hiter_smooth
      (hv_supp.iteratedDeriv n)).symm.trans (congr_arg (bromwichInversion 0) hlap_eq)
  refine (derivSupSeminorm_le_iff hv_smooth hv_supp.hasCompactSupport).mpr fun t ↦ ?_
  rw [hiter_eq, bromwichInversion_def, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc (2 * Real.pi)⁻¹ * ‖∫ ξ : ℝ, Complex.exp (((0 : ℝ) + (ξ : ℂ) * Complex.I) * (t : ℂ)) *
        (((0 : ℝ) + (ξ : ℂ) * Complex.I) ^ n * v ((0 : ℝ) + (ξ : ℂ) * Complex.I))‖
    _ ≤ (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, ‖Complex.exp (((0 : ℝ) + (ξ : ℂ) * Complex.I) * (t : ℂ)) *
          (((0 : ℝ) + (ξ : ℂ) * Complex.I) ^ n * v ((0 : ℝ) + (ξ : ℂ) * Complex.I))‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, M * ((1 + |ξ|) ^ 2)⁻¹ := by
      refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_inv_one_add_abs_sq.const_mul M)
        (Eventually.of_forall fun ξ ↦ ?_)) (by positivity)
      dsimp only
      simp only [Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_exp, norm_pow]
      have hre0 : ((ξ : ℂ) * Complex.I * (t : ℂ)).re = 0 := by simp
      rw [hre0, Real.exp_zero, one_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      refine (le_div_iff₀ (by positivity : 0 < (1 + |ξ|) ^ 2)).mpr ?_
      have hp : |ξ| ^ n ≤ (1 + |ξ|) ^ n := pow_le_pow_left₀ (abs_nonneg _) (by linarith) n
      calc |ξ| ^ n * ‖v ((ξ : ℂ) * Complex.I)‖ * (1 + |ξ|) ^ 2
        _ ≤ (1 + |ξ|) ^ n * ‖v ((ξ : ℂ) * Complex.I)‖ * (1 + |ξ|) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
            (by positivity)
        _ = (1 + |ξ|) ^ (n + 2) * ‖v ((ξ : ℂ) * Complex.I)‖ := by ring
        _ ≤ M := hb ξ
    _ = (2 * Real.pi)⁻¹ * M * ∫ ξ : ℝ, ((1 + |ξ|) ^ 2)⁻¹ := by rw [integral_const_mul]; ring

/-- `oneSidedLaplaceEquiv` is a sequential homeomorphism: $u_k \to f$ in `IsSeqTendstoPosTest` if
and only if $\mathcal{L} u_k \to \mathcal{L} f$ in `IsSeqTendstoOneSidedPW`. -/
theorem isSeqTendstoOneSidedPW_oneSidedLaplaceEquiv_iff {u : ℕ → 𝓓(posHalfLine, ℂ)}
    {f : 𝓓(posHalfLine, ℂ)} :
    IsSeqTendstoOneSidedPW (fun k ↦ oneSidedLaplaceEquiv (u k)) (oneSidedLaplaceEquiv f) ↔
      IsSeqTendstoPosTest u f := by
  constructor
  · rintro ⟨a₀, ha₀, a, ha, hw_k, hw_0, hlim⟩
    refine ⟨a₀, ha₀, a, ha, fun k ↦ ?_, fun n ↦ ?_⟩
    · have hk := isSupportedOnIcc_bromwichInversion_zero ha (hw_k k)
      have heq : ⇑(u k) = bromwichInversion 0 (oneSidedLaplaceEquiv (u k)) := by
        ext t
        exact (congr_fun (congr_arg DFunLike.coe
          (oneSidedLaplaceEquiv.symm_apply_apply (u k))) t).symm
      rwa [heq]
    · rw [Metric.tendsto_nhds]
      intro ε hε
      let I_val : ℝ := ∫ ξ : ℝ, ((1 + |ξ|) ^ 2)⁻¹
      have hI_nonneg : 0 ≤ I_val := integral_nonneg fun _ ↦ by positivity
      let δ : ℝ := (ε / 2) / ((2 * Real.pi)⁻¹ * (I_val + 1))
      have hδ_pos : 0 < δ := by positivity
      filter_upwards [hlim (n + 2) δ hδ_pos] with k ⟨hl, _⟩
      have hv_on : IsOneSidedPaleyWienerOn (oneSidedLaplaceEquiv (u k - f) : ℂ → ℂ) a₀ a := by
        rw [map_sub]; exact (hw_k k).sub hw_0
      have heq_sub : ⇑(u k - f) = bromwichInversion 0 (oneSidedLaplaceEquiv (u k - f) : ℂ → ℂ) := by
        ext t
        exact (congr_fun (congr_arg DFunLike.coe
          (oneSidedLaplaceEquiv.symm_apply_apply (u k - f))) t).symm
      rw [dist_zero_right, Real.norm_of_nonneg (derivSupSeminorm_nonneg (u k - f).contDiff
        (u k - f).hasCompactSupport n), heq_sub]
      have hle := derivSupSeminorm_bromwichInversion_zero_le ha₀ ha hv_on n fun ξ ↦ by
        have h := hl ((ξ : ℂ) * Complex.I) (by simp)
        have hnorm : ‖(ξ : ℂ) * Complex.I‖ = |ξ| := by simp
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.exp_zero, hnorm] at h ⊢
        have hsub : (oneSidedLaplaceEquiv (u k - f) : ℂ → ℂ) ((ξ : ℂ) * Complex.I) =
            (oneSidedLaplaceEquiv (u k) : ℂ → ℂ) ((ξ : ℂ) * Complex.I) -
              (oneSidedLaplaceEquiv f : ℂ → ℂ) ((ξ : ℂ) * Complex.I) := by
          rw [map_sub]; rfl
        rwa [hsub]
      calc derivSupSeminorm n (bromwichInversion 0 (oneSidedLaplaceEquiv (u k - f) : ℂ → ℂ))
        _ ≤ (2 * Real.pi)⁻¹ * δ * I_val := hle
        _ ≤ (2 * Real.pi)⁻¹ * δ * (I_val + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε / 2 := by
          dsimp [δ]
          have hne : (2 * Real.pi)⁻¹ * (I_val + 1) ≠ 0 := by positivity
          field_simp [hne]
        _ < ε := half_lt_self hε
  · rintro ⟨a₀, ha₀, a, ha, hsupp, hlim⟩
    have hf_supp : IsSupportedOnIcc f a₀ a := isSupportedOnIcc_limit_of_seq hsupp (hlim 0)
    refine ⟨a₀, ha₀, a, ha,
      fun k ↦ isOneSidedPaleyWienerOn_oneSidedLaplace ha₀ ha (u k).contDiff (hsupp k),
      isOneSidedPaleyWienerOn_oneSidedLaplace ha₀ ha f.contDiff hf_supp, fun N ε hε ↦ ?_⟩
    let K : ℝ := (4 * Real.pi) ^ N * (a - a₀ + 1)
    have hK_pos : 0 < K := by have : 0 ≤ a - a₀ := sub_nonneg.mpr ha; positivity
    have hlim_comb : Tendsto (fun k ↦ K *
        (derivSupSeminorm 0 ⇑(u k - f) + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N ⇑(u k - f)))
        atTop (𝓝 0) := by
      simpa using ((hlim 0).add ((hlim N).const_mul ((2 * Real.pi)⁻¹ ^ N))).const_mul K
    filter_upwards [(tendsto_order.mp hlim_comb).2 ε hε] with k hk
    have hdk_supp : IsSupportedOnIcc ⇑(u k - f) a₀ a :=
      fun t ht ↦ by simp [hsupp k t ht, hf_supp t ht]
    have hsub_eq : ∀ z : ℂ, ‖(oneSidedLaplaceEquiv (u k) : ℂ → ℂ) z -
        (oneSidedLaplaceEquiv f : ℂ → ℂ) z‖ = ‖oneSidedLaplace ⇑(u k - f) z‖ := fun z ↦ by
      have hm := congr_fun (congr_arg Subtype.val (map_sub oneSidedLaplaceEquiv (u k) f)) z
      exact congr_arg norm hm.symm
    have h0_nn := derivSupSeminorm_nonneg (u k - f).contDiff (u k - f).hasCompactSupport 0
    have hN_nn := derivSupSeminorm_nonneg (u k - f).contDiff (u k - f).hasCompactSupport N
    have hK_mono : (4 * Real.pi) ^ N * (a - a₀) *
        (derivSupSeminorm 0 ⇑(u k - f) + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N ⇑(u k - f)) ≤
        K * (derivSupSeminorm 0 ⇑(u k - f) +
          (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N ⇑(u k - f)) := by
      dsimp [K]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
    exact ⟨fun z hz ↦ by
        rw [hsub_eq]
        exact (norm_oneSidedLaplace_left_le ha₀ ha (u k - f).contDiff hdk_supp N hz).trans
          (hK_mono.trans hk.le),
      fun z hz ↦ by
        rw [hsub_eq]
        exact (norm_oneSidedLaplace_right_le ha₀ ha (u k - f).contDiff hdk_supp N hz).trans
          (hK_mono.trans hk.le)⟩

/-- Predicate that a $\mathbb{C}$-linear functional on `OneSidedPaleyWienerSpace` is sequentially
continuous with respect to `IsSeqTendstoOneSidedPW`. -/
def IsSeqContinuousOneSidedPWLinear (L : OneSidedPaleyWienerSpace →ₗ[ℂ] ℂ) : Prop :=
  ∀ ⦃w : ℕ → OneSidedPaleyWienerSpace⦄ ⦃w₀ : OneSidedPaleyWienerSpace⦄,
    IsSeqTendstoOneSidedPW w w₀ → Tendsto (fun k ↦ L (w k)) atTop (𝓝 (L w₀))

/-- Unfolding characterization of `IsSeqContinuousOneSidedPWLinear`. -/
@[grind =]
theorem isSeqContinuousOneSidedPWLinear_iff {L : OneSidedPaleyWienerSpace →ₗ[ℂ] ℂ} :
    IsSeqContinuousOneSidedPWLinear L ↔
      ∀ ⦃w : ℕ → OneSidedPaleyWienerSpace⦄ ⦃w₀ : OneSidedPaleyWienerSpace⦄,
        IsSeqTendstoOneSidedPW w w₀ → Tendsto (fun k ↦ L (w k)) atTop (𝓝 (L w₀)) := Iff.rfl

/-- The complex vector space $\mathcal{Y}'$ of sequentially continuous linear functionals on
`OneSidedPaleyWienerSpace`. -/
noncomputable def oneSidedPaleyWienerSeqDual :
    Submodule ℂ (OneSidedPaleyWienerSpace →ₗ[ℂ] ℂ) where
  carrier := {L | IsSeqContinuousOneSidedPWLinear L}
  zero_mem' := fun _ _ _ ↦ by simp
  add_mem' h₁ h₂ _ _ hw := by simpa using (h₁ hw).add (h₂ hw)
  smul_mem' c _ hL _ _ hw := by simpa using (hL hw).const_mul c

/-- Membership in `oneSidedPaleyWienerSeqDual` is equivalent to
`IsSeqContinuousOneSidedPWLinear`. -/
@[simp, grind =]
theorem mem_oneSidedPaleyWienerSeqDual_iff {L : OneSidedPaleyWienerSpace →ₗ[ℂ] ℂ} :
    L ∈ oneSidedPaleyWienerSeqDual ↔ IsSeqContinuousOneSidedPWLinear L := Iff.rfl

/-- Definitional unfolding of `oneSidedPaleyWienerSeqDual`. -/
lemma oneSidedPaleyWienerSeqDual_def :
    oneSidedPaleyWienerSeqDual =
      { carrier := {L | IsSeqContinuousOneSidedPWLinear L}
        zero_mem' := fun _ _ _ ↦ by simp
        add_mem' := fun h₁ h₂ _ _ hw ↦ by simpa using (h₁ hw).add (h₂ hw)
        smul_mem' := fun c _ hL _ _ hw ↦ by simpa using (hL hw).const_mul c } := rfl

/-- Transpose isomorphism $\mathcal{L}^* : \mathcal{Y}' \simeq_{\mathbb{C}}
\mathcal{D}(\mathbb{R}_+, \mathbb{C})'$ induced by `oneSidedLaplaceEquiv` on sequentially
continuous linear functionals. -/
noncomputable def oneSidedLaplaceTransposeEquiv :
    oneSidedPaleyWienerSeqDual ≃ₗ[ℂ] posTestSeqDual where
  toFun L := ⟨L.val.comp oneSidedLaplaceEquiv.toLinearMap, fun _ _ hu ↦
    L.property (isSeqTendstoOneSidedPW_oneSidedLaplaceEquiv_iff.mpr hu)⟩
  map_add' _ _ := by ext φ; rfl
  map_smul' _ _ := by ext φ; rfl
  invFun T := ⟨T.val.comp oneSidedLaplaceEquiv.symm.toLinearMap, fun w w₀ hw ↦ by
    have hu : IsSeqTendstoPosTest (fun k ↦ oneSidedLaplaceEquiv.symm (w k))
        (oneSidedLaplaceEquiv.symm w₀) := by
      rw [← isSeqTendstoOneSidedPW_oneSidedLaplaceEquiv_iff]
      simpa using hw
    exact T.property hu⟩
  left_inv L := by ext w; simp
  right_inv T := by ext φ; simp

/-- Evaluating `oneSidedLaplaceTransposeEquiv L` on `φ` pulls back `L` along
`oneSidedLaplaceEquiv`. -/
@[simp, grind =]
theorem oneSidedLaplaceTransposeEquiv_apply (L : oneSidedPaleyWienerSeqDual)
    (φ : 𝓓(posHalfLine, ℂ)) :
    (oneSidedLaplaceTransposeEquiv L : 𝓓(posHalfLine, ℂ) →ₗ[ℂ] ℂ) φ =
      (L : OneSidedPaleyWienerSpace →ₗ[ℂ] ℂ) (oneSidedLaplaceEquiv φ) := rfl

/-- Evaluating `oneSidedLaplaceTransposeEquiv.symm T` on `w` pulls back `T` along
`oneSidedLaplaceEquiv.symm`. -/
@[simp, grind =]
theorem oneSidedLaplaceTransposeEquiv_symm_apply (T : posTestSeqDual)
    (w : OneSidedPaleyWienerSpace) :
    (oneSidedLaplaceTransposeEquiv.symm T : OneSidedPaleyWienerSpace →ₗ[ℂ] ℂ) w =
      (T : 𝓓(posHalfLine, ℂ) →ₗ[ℂ] ℂ) (oneSidedLaplaceEquiv.symm w) := rfl

/-- Non-zero positive witness for `IsSeqContinuousOneSidedPWLinear` obtained by pulling back
point evaluation at $3/2$ along `oneSidedLaplaceEquiv.symm`. -/
theorem isSeqContinuousOneSidedPWLinear_bromwichThreeHalves :
    IsSeqContinuousOneSidedPWLinear
      ((posTestEvalLM (3 / 2)).comp oneSidedLaplaceEquiv.symm.toLinearMap) :=
  (oneSidedLaplaceTransposeEquiv.symm
    ⟨posTestEvalLM (3 / 2), posTestEvalLM_mem_posTestSeqDual (3 / 2)⟩).property

/-- Non-triviality of `oneSidedPaleyWienerSeqDual`. -/
instance instNontrivialOneSidedPaleyWienerSeqDual : Nontrivial oneSidedPaleyWienerSeqDual :=
  oneSidedLaplaceTransposeEquiv.toEquiv.nontrivial

/-- There exists a $\mathbb{C}$-linear functional on `OneSidedPaleyWienerSpace` that is not
sequentially continuous. -/
theorem exists_not_mem_oneSidedPaleyWienerSeqDual :
    ∃ L : OneSidedPaleyWienerSpace →ₗ[ℂ] ℂ, L ∉ oneSidedPaleyWienerSeqDual := by
  obtain ⟨T, hT⟩ := exists_not_mem_posTestSeqDual
  refine ⟨T.comp oneSidedLaplaceEquiv.symm.toLinearMap, fun hL ↦ hT ?_⟩
  intro u f hu
  have hw := isSeqTendstoOneSidedPW_oneSidedLaplaceEquiv_iff.mpr hu
  simpa using hL hw

end PaleyWiener

end BromwichInversion
