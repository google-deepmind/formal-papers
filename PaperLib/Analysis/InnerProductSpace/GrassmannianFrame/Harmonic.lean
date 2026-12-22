module

public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.Defs

/-!
# Harmonic Tight Frames, 1-Grassmannian Frames, and Naimark Duality

Real and complex harmonic finite unit-norm tight frames (FUNTFs) constructed from orthonormal real
discrete Fourier rows for all `1 ≤ d ≤ m`, `1`-Grassmannian frames and optimal tight-frame
coherence `oneGrassmannianCoherence`, compactness of `funtfSet` with attainment of
`1`-Grassmannian frames, and Naimark complementation with Casazza--Haas `1`-Grassmannian duality
over `𝕜` (`[RCLike 𝕜]`).

## Main declarations

* Harmonic unit-norm tight frames (`PaperLib.FiniteFrame`): `harmonicRealFrame`,
  `harmonicRealFrame_apply`, `isTight_harmonicRealFrame`, `isUnitNormTight_harmonicRealFrame`,
  `harmonicFrame`, `harmonicFrame_apply`, `isTight_harmonicFrame`, `isUnitNormTight_harmonicFrame`,
  `harmonicFrame_mem_funtfSet`, `nonempty_funtfSet_euclideanSpace`, `nonempty_funtfSet`,
  `exists_isUnitNormTight`.
* `1`-Grassmannian frames and optimal tight-frame coherence (`PaperLib.FiniteFrame`):
  `IsOneGrassmannian`, `isOneGrassmannian_def`, `isOneGrassmannian_iff`,
  `IsOneGrassmannian.isUnitNormTight`, `IsOneGrassmannian.coherence_le`,
  `isOneGrassmannian_comp_linearIsometryEquiv_iff`, `isOneGrassmannian_comp_equiv_iff`,
  `oneGrassmannianCoherence`, `oneGrassmannianCoherence_def`, `oneGrassmannianCoherence_nonneg`,
  `oneGrassmannianCoherence_le_coherence`, `le_oneGrassmannianCoherence`,
  `isOneGrassmannian_iff_coherence_eq_oneGrassmannianCoherence`.
* Compactness attainment and Naimark duality (`PaperLib.FiniteFrame`): `isCompact_funtfSet`,
  `exists_isOneGrassmannian_euclideanSpace`, `exists_isOneGrassmannian`,
  `oneGrassmannianCoherence_mem_image`, `IsNaimarkComplement`, `isNaimarkComplement_def`,
  `isNaimarkComplement_iff`, `IsNaimarkComplement.isUnitNormTight_left`,
  `IsNaimarkComplement.isUnitNormTight_right`, `IsNaimarkComplement.finrank_add`,
  `IsNaimarkComplement.symm`, `isNaimarkComplement_comp_linearIsometryEquiv_left_iff`,
  `isNaimarkComplement_comp_linearIsometryEquiv_right_iff`, `isNaimarkComplement_comp_equiv_iff`,
  `IsNaimarkComplement.inner_eq`, `IsNaimarkComplement.coherence_eq`, `naimarkComplement`,
  `isNaimarkComplement_naimarkComplement`, `exists_naimarkComplement`,
  `oneGrassmannianCoherence_sub`, `isOneGrassmannian_iff_of_isNaimarkComplement`,
  `funtfSet_fin_zero_eq_empty`.

## References

* O. Christensen, *An Introduction to Frames and Riesz Bases*, Applied and Numerical Harmonic
  Analysis, Birkhäuser, 2003, doi:10.1007/978-0-8176-8224-8.
* T. Strohmer, R. W. Heath Jr., *Grassmannian frames with applications to coding and communication*,
  Appl. Comput. Harmon. Anal. 14 (2003), no. 3, 257–275,
  doi:10.1016/s1063-5203(03)00023-x.
* P. Xia, S. Zhou, G. B. Giannakis, *Achieving the Welch Bound With Difference Sets*,
  IEEE Trans. Inform. Theory 51 (2005), no. 5, 1900–1907, doi:10.1109/tit.2005.846411.
* M. A. Sustik, J. A. Tropp, I. S. Dhillon, R. W. Heath Jr., *On the existence of equiangular tight
  frames*, Linear Algebra Appl. 426 (2007), no. 2–3, 619–635,
  doi:10.1016/j.laa.2007.05.043.
* S. F. D. Waldron, *An Introduction to Finite Tight Frames*, Applied and Numerical Harmonic
  Analysis, Birkhäuser/Springer, 2018, doi:10.1007/978-0-8176-4815-2.
* Peter G. Casazza, Ian Campbell, Tin T. Tran, *The core of a Grassmannian frame*,
  arXiv:2202.07062 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace

namespace PaperLib.FiniteFrame

open _root_.FiniteFrame

/-! ### Discrete Fourier Sums and Harmonic Unit-Norm Tight Frames -/

section DiscreteFourierSums

private lemma cexp_dft_eq_cos_add_sin (m : ℕ) (a : ℤ) (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * a * k / m) =
      (Real.cos (2 * Real.pi * a * k / m) : ℂ) +
        (Real.sin (2 * Real.pi * a * k / m) : ℂ) * Complex.I := by
  have harg : (2 * Real.pi * Complex.I * a * k / m : ℂ) =
      ((2 * Real.pi * a * k / m : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma sum_cexp_dft {m : ℕ} (hm : 0 < m) (a : ℤ) :
    ∑ k : Fin m, Complex.exp (2 * Real.pi * Complex.I * a * (k : ℕ) / m) =
      if (m : ℤ) ∣ a then (m : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * a / m)
  have hterm : ∀ k : Fin m,
      Complex.exp (2 * Real.pi * Complex.I * a * (k : ℕ) / m) = ζ ^ (k : ℕ) := fun k ↦ by
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  by_cases hdiv : (m : ℤ) ∣ a
  · rw [ite_eq_left hdiv]
    obtain ⟨q, rfl⟩ := hdiv
    have hζ : ζ = 1 := by
      dsimp [ζ]
      rw [show 2 * Real.pi * Complex.I * ((m * q : ℤ) : ℂ) / m =
          (q : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hm_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ]
  · rw [ite_eq_right hdiv]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have ha : (2 * Real.pi * Complex.I : ℂ) * ((a : ℂ) / m) =
          (2 * Real.pi * Complex.I : ℂ) * n := by
        calc (2 * Real.pi * Complex.I : ℂ) * ((a : ℂ) / m)
            = 2 * Real.pi * Complex.I * a / m := by ring
          _ = n * (2 * Real.pi * Complex.I) := hn
          _ = (2 * Real.pi * Complex.I : ℂ) * n := by ring
      have hdivc := mul_left_cancel₀ h2pi ha
      have hmulc : (a : ℂ) = ((m * n : ℤ) : ℂ) := by
        push_cast
        rw [div_eq_iff hm_ne] at hdivc
        rw [hdivc, mul_comm]
      exact hdiv ⟨n, Int.cast_injective hmulc⟩
    have hpow : ζ ^ m = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_natCast_mul, show (m : ℂ) * (2 * Real.pi * Complex.I * a / m) =
          (a : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hm_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I a
    rw [geom_sum_eq hζ_ne m, hpow, sub_self, zero_div]

private lemma sum_cos_dft {m : ℕ} (hm : 0 < m) (a : ℤ) :
    ∑ k : Fin m, Real.cos (2 * Real.pi * a * (k : ℕ) / m) =
      if (m : ℤ) ∣ a then (m : ℝ) else 0 := by
  have h := congrArg Complex.re (sum_cexp_dft hm a)
  rw [Complex.re_sum] at h
  simp_rw [cexp_dft_eq_cos_add_sin, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
    sub_zero, add_zero] at h
  rw [h]
  split_ifs <;> simp

private lemma sum_sin_dft {m : ℕ} (hm : 0 < m) (a : ℤ) :
    ∑ k : Fin m, Real.sin (2 * Real.pi * a * (k : ℕ) / m) = 0 := by
  have h := congrArg Complex.im (sum_cexp_dft hm a)
  rw [Complex.im_sum] at h
  simp_rw [cexp_dft_eq_cos_add_sin, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
    add_zero, zero_add] at h
  rw [h]
  split_ifs <;> simp

private lemma dft_angle_sub (m : ℕ) (a b : ℤ) (k : ℕ) :
    2 * Real.pi * a * k / m - 2 * Real.pi * b * k / m =
      2 * Real.pi * ((a - b : ℤ) : ℝ) * k / m := by push_cast; ring

private lemma dft_angle_add (m : ℕ) (a b : ℤ) (k : ℕ) :
    2 * Real.pi * a * k / m + 2 * Real.pi * b * k / m =
      2 * Real.pi * ((a + b : ℤ) : ℝ) * k / m := by push_cast; ring

private lemma sum_cos_mul_cos_dft {m : ℕ} (hm : 0 < m) (a b : ℤ) :
    ∑ k : Fin m, Real.cos (2 * Real.pi * a * (k : ℕ) / m) *
        Real.cos (2 * Real.pi * b * (k : ℕ) / m) =
      ((if (m : ℤ) ∣ a - b then (m : ℝ) else 0) +
        (if (m : ℤ) ∣ a + b then (m : ℝ) else 0)) / 2 := by
  have hterm : ∀ k : Fin m,
      Real.cos (2 * Real.pi * a * (k : ℕ) / m) * Real.cos (2 * Real.pi * b * (k : ℕ) / m) =
        (Real.cos (2 * Real.pi * ((a - b : ℤ) : ℝ) * (k : ℕ) / m) +
          Real.cos (2 * Real.pi * ((a + b : ℤ) : ℝ) * (k : ℕ) / m)) / 2 := fun k ↦ by
    have h2 := Real.two_mul_cos_mul_cos (2 * Real.pi * a * (k : ℕ) / m)
      (2 * Real.pi * b * (k : ℕ) / m)
    rw [dft_angle_sub, dft_angle_add] at h2
    linarith
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, sum_cos_dft hm]

private lemma sum_sin_mul_sin_dft {m : ℕ} (hm : 0 < m) (a b : ℤ) :
    ∑ k : Fin m, Real.sin (2 * Real.pi * a * (k : ℕ) / m) *
        Real.sin (2 * Real.pi * b * (k : ℕ) / m) =
      ((if (m : ℤ) ∣ a - b then (m : ℝ) else 0) -
        (if (m : ℤ) ∣ a + b then (m : ℝ) else 0)) / 2 := by
  have hterm : ∀ k : Fin m,
      Real.sin (2 * Real.pi * a * (k : ℕ) / m) * Real.sin (2 * Real.pi * b * (k : ℕ) / m) =
        (Real.cos (2 * Real.pi * ((a - b : ℤ) : ℝ) * (k : ℕ) / m) -
          Real.cos (2 * Real.pi * ((a + b : ℤ) : ℝ) * (k : ℕ) / m)) / 2 := fun k ↦ by
    have h2 := Real.two_mul_sin_mul_sin (2 * Real.pi * a * (k : ℕ) / m)
      (2 * Real.pi * b * (k : ℕ) / m)
    rw [dft_angle_sub, dft_angle_add] at h2
    linarith
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, sum_cos_dft hm]

private lemma sum_sin_mul_cos_dft {m : ℕ} (hm : 0 < m) (a b : ℤ) :
    ∑ k : Fin m, Real.sin (2 * Real.pi * a * (k : ℕ) / m) *
        Real.cos (2 * Real.pi * b * (k : ℕ) / m) = 0 := by
  have hterm : ∀ k : Fin m,
      Real.sin (2 * Real.pi * a * (k : ℕ) / m) * Real.cos (2 * Real.pi * b * (k : ℕ) / m) =
        (Real.sin (2 * Real.pi * ((a - b : ℤ) : ℝ) * (k : ℕ) / m) +
          Real.sin (2 * Real.pi * ((a + b : ℤ) : ℝ) * (k : ℕ) / m)) / 2 := fun k ↦ by
    have h2 := Real.two_mul_sin_mul_cos (2 * Real.pi * a * (k : ℕ) / m)
      (2 * Real.pi * b * (k : ℕ) / m)
    rw [dft_angle_sub, dft_angle_add] at h2
    linarith
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, sum_sin_dft hm]
  norm_num

private lemma int_dvd_sub_iff {m a b : ℕ} (hm : 0 < m) (ha : 2 * a ≤ m) (hb : 2 * b ≤ m) :
    (m : ℤ) ∣ (a : ℤ) - b ↔ a = b := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  have hm_z : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hq0 : q = 0 := by
    rcases lt_trichotomy q 0 with hqn | rfl | hqp
    · have : (m : ℤ) * q ≤ -m := by nlinarith
      omega
    · rfl
    · have : (m : ℤ) ≤ m * q := by nlinarith
      omega
  have hza : (a : ℤ) = b := by rw [hq0, mul_zero] at hq; exact sub_eq_zero.mp hq
  exact Int.ofNat.inj hza

private lemma dft_cos_ortho {m : ℕ} (hm : 0 < m) {a b : ℕ} (ha1 : 2 * a ≤ m)
    (hb1 : 2 * b ≤ m) :
    ∑ k : Fin m, Real.cos (2 * Real.pi * a * (k : ℕ) / m) *
        Real.cos (2 * Real.pi * b * (k : ℕ) / m) =
      if a = b then (if a = 0 ∨ 2 * a = m then (m : ℝ) else (m : ℝ) / 2) else 0 := by
  have h := sum_cos_mul_cos_dft hm (a : ℤ) (b : ℤ)
  simp only [Int.cast_natCast] at h
  rw [h]
  have hm_z : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hsub := int_dvd_sub_iff hm ha1 hb1
  have hadd : (m : ℤ) ∣ (a : ℤ) + b ↔ (a = 0 ∧ b = 0) ∨ (2 * a = m ∧ 2 * b = m) := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, ?_⟩
    · have ha0z : (0 : ℤ) ≤ a := Int.natCast_nonneg a
      have hb0z : (0 : ℤ) ≤ b := Int.natCast_nonneg b
      have ha1z : 2 * (a : ℤ) ≤ m := by exact_mod_cast ha1
      have hb1z : 2 * (b : ℤ) ≤ m := by exact_mod_cast hb1
      have hq0 : q = 0 ∨ q = 1 := by
        rcases lt_or_ge q 0 with hqn | hqnn
        · have : (m : ℤ) * q ≤ -m := by nlinarith
          linarith
        · rcases lt_or_ge q 2 with hq2 | hqge
          · omega
          · have : 2 * (m : ℤ) ≤ m * q := by nlinarith
            linarith
      rcases hq0 with rfl | rfl <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
      · simp
      · exact ⟨1, by omega⟩
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, ite_eq_left (hsub.mpr rfl)]
    by_cases h0 : a = 0 ∨ 2 * a = m
    · rw [ite_eq_left h0, ite_eq_left (hadd.mpr (by rcases h0 with h | h <;> [left; right] <;>
        exact ⟨h, h⟩))]
      ring
    · rw [ite_eq_right h0, ite_eq_right (fun h ↦ h0 ((hadd.mp h).imp And.left And.left))]
      ring
  · have hna : ¬ (m : ℤ) ∣ (a : ℤ) + b := by
      rw [hadd]
      rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩) <;> exact hab (by omega)
    rw [ite_eq_right hab, ite_eq_right (mt hsub.mp hab), ite_eq_right hna]
    ring

private lemma dft_sin_ortho {m : ℕ} (hm : 0 < m) {f g : ℕ} (hf1 : 1 ≤ f) (hf2 : 2 * f < m)
    (hg1 : 1 ≤ g) (hg2 : 2 * g < m) :
    ∑ k : Fin m, Real.sin (2 * Real.pi * f * (k : ℕ) / m) *
        Real.sin (2 * Real.pi * g * (k : ℕ) / m) =
      if f = g then (m : ℝ) / 2 else 0 := by
  have h := sum_sin_mul_sin_dft hm (f : ℤ) (g : ℤ)
  simp only [Int.cast_natCast] at h
  rw [h]
  have hm_z : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hfg_pos : (1 : ℤ) ≤ (f : ℤ) + g := by exact_mod_cast (by omega : 1 ≤ f + g)
  have hfg_lt : (f : ℤ) + g < m := by exact_mod_cast (by omega : f + g < m)
  have hnot : ¬ (m : ℤ) ∣ (f : ℤ) + (g : ℤ) := fun ⟨q, hq⟩ ↦ by
    rcases le_or_gt q 0 with hq0 | hqp
    · have : (m : ℤ) * q ≤ 0 := by nlinarith
      linarith
    · have : (m : ℤ) ≤ m * q := by nlinarith
      linarith
  have hsub := int_dvd_sub_iff hm (by omega : 2 * f ≤ m) (by omega : 2 * g ≤ m)
  rw [ite_eq_right hnot]
  by_cases hfg : f = g
  · subst hfg
    rw [ite_eq_left rfl, ite_eq_left (hsub.mpr rfl)]
    ring
  · rw [ite_eq_right hfg, ite_eq_right (mt hsub.mp hfg)]
    ring

end DiscreteFourierSums

section HarmonicConstruction

private inductive DftMode : Type
  | const : DftMode
  | cos (f : ℕ) : DftMode
  | sin (f : ℕ) : DftMode
  | nyquist : DftMode
  deriving DecidableEq

private def DftMode.eval (m : ℕ) : DftMode → Fin m → ℝ
  | .const, _ => 1 / Real.sqrt m
  | .cos f, k => Real.sqrt (2 / m) * Real.cos (2 * Real.pi * f * (k : ℕ) / m)
  | .sin f, k => Real.sqrt (2 / m) * Real.sin (2 * Real.pi * f * (k : ℕ) / m)
  | .nyquist, k => Real.cos (2 * Real.pi * (m / 2 : ℕ) * (k : ℕ) / m) / Real.sqrt m

private def DftMode.valid (m : ℕ) : DftMode → Prop
  | .const => 1 ≤ m
  | .cos f => 1 ≤ f ∧ 2 * f < m
  | .sin f => 1 ≤ f ∧ 2 * f < m
  | .nyquist => 2 ≤ m ∧ Even m

private def DftMode.freq (m : ℕ) : DftMode → ℕ
  | .const => 0
  | .cos f => f
  | .sin f => f
  | .nyquist => m / 2

private def DftMode.scale (m : ℕ) : DftMode → ℝ
  | .const => 1 / Real.sqrt m
  | .cos _ => Real.sqrt (2 / m)
  | .sin _ => Real.sqrt (2 / m)
  | .nyquist => 1 / Real.sqrt m

private lemma dftMode_eval_eq_cos {m : ℕ} {a : DftMode} (ha : ∀ f, a ≠ .sin f) (k : Fin m) :
    a.eval m k = a.scale m * Real.cos (2 * Real.pi * (a.freq m) * (k : ℕ) / m) := by
  cases a with
  | const => simp [DftMode.eval, DftMode.scale, DftMode.freq]
  | cos f => simp [DftMode.eval, DftMode.scale, DftMode.freq]
  | sin f => exact (ha f rfl).elim
  | nyquist => simp [DftMode.eval, DftMode.scale, DftMode.freq, div_eq_mul_inv, mul_comm]

private lemma dftMode_freq_le {m : ℕ} {a : DftMode} (ha : a.valid m) :
    2 * a.freq m ≤ m ∧ (a = .const ∨ a = .nyquist ↔ a.freq m = 0 ∨ 2 * a.freq m = m) := by
  cases a with
  | const =>
      change 1 ≤ m at ha
      refine ⟨by simp [DftMode.freq], by simp [DftMode.freq]⟩
  | cos f =>
      change 1 ≤ f ∧ 2 * f < m at ha
      refine ⟨by simp [DftMode.freq]; omega, ?_⟩
      simp only [DftMode.freq, reduceCtorEq, or_self, false_iff, not_or]
      constructor <;> omega
  | sin f =>
      change 1 ≤ f ∧ 2 * f < m at ha
      refine ⟨by simp [DftMode.freq]; omega, ?_⟩
      simp only [DftMode.freq, reduceCtorEq, or_self, false_iff, not_or]
      constructor <;> omega
  | nyquist =>
      change 2 ≤ m ∧ Even m at ha
      obtain ⟨hm, q, hq⟩ := ha
      refine ⟨by simp [DftMode.freq]; omega, ?_⟩
      simp only [DftMode.freq, reduceCtorEq, or_true, true_iff]
      right; omega

private lemma dftMode_cos_inj {m : ℕ} {a b : DftMode} (ha : a.valid m) (hb : b.valid m)
    (hnota : ∀ f, a ≠ .sin f) (hnotb : ∀ g, b ≠ .sin g) (h : a.freq m = b.freq m) : a = b := by
  cases a with
  | const => cases b with
    | const => rfl
    | cos g => change 1 ≤ g ∧ 2 * g < m at hb; simp only [DftMode.freq] at h; omega
    | sin g => exact (hnotb g rfl).elim
    | nyquist => change 2 ≤ m ∧ Even m at hb; simp only [DftMode.freq] at h; omega
  | cos f => cases b with
    | const => change 1 ≤ f ∧ 2 * f < m at ha; simp only [DftMode.freq] at h; omega
    | cos g => simp only [DftMode.freq] at h; exact congrArg DftMode.cos h
    | sin g => exact (hnotb g rfl).elim
    | nyquist =>
        change 1 ≤ f ∧ 2 * f < m at ha; change 2 ≤ m ∧ Even m at hb
        obtain ⟨_, q, hq⟩ := hb; simp only [DftMode.freq] at h; omega
  | sin f => exact (hnota f rfl).elim
  | nyquist => cases b with
    | const => change 2 ≤ m ∧ Even m at ha; simp only [DftMode.freq] at h; omega
    | cos g =>
        change 2 ≤ m ∧ Even m at ha; change 1 ≤ g ∧ 2 * g < m at hb
        obtain ⟨_, q, hq⟩ := ha; simp only [DftMode.freq] at h; omega
    | sin g => exact (hnotb g rfl).elim
    | nyquist => rfl

private lemma sum_dftMode_sin_mul_non_sin {m : ℕ} (hm : 0 < m) (f : ℕ) {b : DftMode}
    (hb : ∀ g, b ≠ .sin g) :
    ∑ k : Fin m, (DftMode.sin f).eval m k * b.eval m k = 0 := by
  have hsum : ∑ k : Fin m, DftMode.eval m (.sin f) k * DftMode.eval m b k =
      (Real.sqrt (2 / m) * b.scale m) *
        ∑ k : Fin m, Real.sin (2 * Real.pi * (f : ℤ) * (k : ℕ) / m) *
          Real.cos (2 * Real.pi * (b.freq m : ℤ) * (k : ℕ) / m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [dftMode_eval_eq_cos hb k]
      simp only [DftMode.eval, Int.cast_natCast]; ring
  rw [hsum, sum_sin_mul_cos_dft hm, mul_zero]

private lemma sum_dftMode_mul_dftMode {m : ℕ} (hm : 0 < m) {a b : DftMode}
    (ha : a.valid m) (hb : b.valid m) :
    ∑ k : Fin m, a.eval m k * b.eval m k = if a = b then 1 else 0 := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hsqrt_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
  have h2m_sq : Real.sqrt (2 / (m : ℝ)) * Real.sqrt (2 / (m : ℝ)) = 2 / m :=
    Real.mul_self_sqrt (by positivity)
  by_cases hsa : ∃ f, a = .sin f
  · obtain ⟨f, rfl⟩ := hsa
    by_cases hsb : ∃ g, b = .sin g
    · obtain ⟨g, rfl⟩ := hsb
      change 1 ≤ f ∧ 2 * f < m at ha; change 1 ≤ g ∧ 2 * g < m at hb
      have hsum : ∑ k : Fin m, DftMode.eval m (.sin f) k * DftMode.eval m (.sin g) k =
          (Real.sqrt (2 / m) * Real.sqrt (2 / m)) *
            ∑ k : Fin m, Real.sin (2 * Real.pi * f * (k : ℕ) / m) *
              Real.sin (2 * Real.pi * g * (k : ℕ) / m) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by simp [DftMode.eval]; ring
      rw [hsum, dft_sin_ortho hm ha.1 ha.2 hb.1 hb.2, h2m_sq]
      by_cases hfg : f = g
      · simp only [hfg, ↓reduceIte]; field_simp [hm_ne]
      · simp [hfg]
    · have hnot : ∀ g, b ≠ .sin g := fun g hg ↦ hsb ⟨g, hg⟩
      rw [sum_dftMode_sin_mul_non_sin hm f hnot]
      exact (ite_eq_right fun h ↦ hnot f h.symm).symm
  · have hnota : ∀ f, a ≠ .sin f := fun f hf ↦ hsa ⟨f, hf⟩
    by_cases hsb : ∃ g, b = .sin g
    · obtain ⟨g, rfl⟩ := hsb
      rw [Finset.sum_congr rfl fun k _ ↦ mul_comm (a.eval m k) _,
        sum_dftMode_sin_mul_non_sin hm g hnota]
      exact (ite_eq_right (hnota g)).symm
    · have hnotb : ∀ g, b ≠ .sin g := fun g hg ↦ hsb ⟨g, hg⟩
      have hsum : ∑ k : Fin m, a.eval m k * b.eval m k =
          (a.scale m * b.scale m) *
            ∑ k : Fin m, Real.cos (2 * Real.pi * a.freq m * (k : ℕ) / m) *
              Real.cos (2 * Real.pi * b.freq m * (k : ℕ) / m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by
          rw [dftMode_eval_eq_cos hnota k, dftMode_eval_eq_cos hnotb k]; ring
      obtain ⟨ha1, haconst⟩ := dftMode_freq_le ha; obtain ⟨hb1, _⟩ := dftMode_freq_le hb
      rw [hsum, dft_cos_ortho hm ha1 hb1]
      have hsqrt_ne : Real.sqrt m ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hm)
      by_cases hab : a = b
      · subst hab; rw [ite_eq_left rfl, ite_eq_left rfl]
        cases a with
        | const =>
            rw [ite_eq_left (haconst.mp (Or.inl rfl)), DftMode.scale]
            field_simp [hsqrt_ne]; rw [hsqrt_sq]
        | nyquist =>
            rw [ite_eq_left (haconst.mp (Or.inr rfl)), DftMode.scale]
            field_simp [hsqrt_ne]; rw [hsqrt_sq]
        | cos f =>
            rw [ite_eq_right (fun h ↦ by
              rcases haconst.mpr h with hc | hc <;> cases hc), DftMode.scale, h2m_sq]
            field_simp [hm_ne]
        | sin f => exact (hnota f rfl).elim
      · have hne : a.freq m ≠ b.freq m := fun hf ↦ hab (dftMode_cos_inj ha hb hnota hnotb hf)
        simp [hab, hne]

private def harmonicMode (d m : ℕ) (p : Fin d) : DftMode :=
  if d % 2 = 1 then
    if p.val = 0 then .const
    else if p.val % 2 = 1 then .cos ((p.val + 1) / 2)
    else .sin (p.val / 2)
  else if d < m then
    if p.val % 2 = 0 then .cos (p.val / 2 + 1)
    else .sin (p.val / 2 + 1)
  else
    if p.val = 0 then .const
    else if p.val + 1 = d then .nyquist
    else if p.val % 2 = 1 then .cos ((p.val + 1) / 2)
    else .sin (p.val / 2)

private lemma harmonicMode_injective (d m : ℕ) :
    Function.Injective (harmonicMode d m) := by
  intro p q hpq
  dsimp [harmonicMode] at hpq
  split_ifs at hpq <;>
    first | exact Fin.ext (by omega) | (injection hpq with h; exact Fin.ext (by omega))

private lemma harmonicMode_valid {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) (p : Fin d) :
    (harmonicMode d m p).valid m := by
  dsimp [harmonicMode]
  split_ifs <;> simp only [DftMode.valid]
  all_goals first | omega | exact ⟨by omega, Nat.even_iff.mpr (by omega)⟩

private lemma sum_fin_two_mul {n : ℕ} (f : Fin (2 * n) → ℝ) :
    ∑ p : Fin (2 * n), f p =
      ∑ t : Fin n, (f ⟨2 * t.val, by omega⟩ + f ⟨2 * t.val + 1, by omega⟩) := by
  let e : Fin n × Fin 2 ≃ Fin (2 * n) := finProdFinEquiv.trans (finCongr (mul_comm n 2))
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Fin.sum_univ_two]
  congr 1 <;> refine congrArg f (Fin.ext ?_) <;> simp [e, finProdFinEquiv]; omega

private lemma sum_eval_cos_sin_pairs {m r : ℕ} (g : Fin (2 * r) → DftMode)
    (hpair : ∀ t : Fin r,
      ∃ f : ℕ, g ⟨2 * t.val, by omega⟩ = .cos f ∧ g ⟨2 * t.val + 1, by omega⟩ = .sin f)
    (k : Fin m) :
    ∑ p : Fin (2 * r), (g p).eval m k ^ 2 = (2 * r : ℝ) / m := by
  rw [sum_fin_two_mul]
  have hterm : ∀ t : Fin r,
      (g ⟨2 * t.val, by omega⟩).eval m k ^ 2 +
        (g ⟨2 * t.val + 1, by omega⟩).eval m k ^ 2 = (2 : ℝ) / m := fun t ↦ by
    obtain ⟨f, h1, h2⟩ := hpair t
    rw [h1, h2]
    simp only [DftMode.eval, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / m)]
    rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma eval_nyquist_sq {m : ℕ} (hm : 2 ≤ m) (heven : m % 2 = 0) (k : Fin m) :
    DftMode.nyquist.eval m k ^ 2 = (1 : ℝ) / m := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2m : (2 * (m / 2) : ℕ) = m := by omega
  have hq_ne : ((m / 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m / 2 ≠ 0)
  have harg : 2 * Real.pi * (m / 2 : ℕ) * (k : ℕ) / m = (k : ℕ) * Real.pi := by
    have hcast : ((m : ℕ) : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast h2m.symm
    rw [hcast]
    field_simp [hq_ne]
  have hneg : ((-1 : ℝ) ^ (k : ℕ)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm (k : ℕ) 2, pow_mul, neg_one_sq, one_pow]
  simp only [DftMode.eval, harg, Real.cos_nat_mul_pi, div_pow, hneg, Real.sq_sqrt hm0.le]

private lemma harmonicMode_eq_of_val {d m : ℕ} (p q : Fin d) (h : p.val = q.val) :
    harmonicMode d m p = harmonicMode d m q := by rw [Fin.ext h]

private lemma sum_harmonicMode_eval_sq {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) (k : Fin m) :
    ∑ p : Fin d, (harmonicMode d m p).eval m k ^ 2 = (d : ℝ) / (m : ℝ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le hd hdm)
  have hconst_sq : (DftMode.const.eval m k) ^ 2 = (1 : ℝ) / m := by
    simp [DftMode.eval, Real.sq_sqrt hm0.le]
  by_cases hodd : d % 2 = 1
  · let r := d / 2
    have hdr : 2 * r + 1 = d := by omega
    rw [← (finCongr hdr).sum_comp fun p : Fin d ↦ (harmonicMode d m p).eval m k ^ 2,
      Fin.sum_univ_succ]
    have hp0 : harmonicMode d m (finCongr hdr 0) = .const := by
      rw [harmonicMode_eq_of_val (finCongr hdr 0) ⟨0, by omega⟩ rfl]
      simp [harmonicMode, hodd]
    have hgs := sum_eval_cos_sin_pairs
      (fun i : Fin (2 * r) ↦ harmonicMode d m (finCongr hdr i.succ))
      (fun t ↦ ⟨t.val + 1, by
        rw [harmonicMode_eq_of_val (finCongr hdr (Fin.succ ⟨2 * t.val, by omega⟩))
          ⟨2 * t.val + 1, by omega⟩ rfl]
        simp only [harmonicMode, hodd, ↓reduceIte]
        split_ifs <;> first | (congr 1; omega) | omega, by
        rw [harmonicMode_eq_of_val (finCongr hdr (Fin.succ ⟨2 * t.val + 1, by omega⟩))
          ⟨2 * t.val + 2, by omega⟩ rfl]
        simp only [harmonicMode, hodd, ↓reduceIte]
        split_ifs <;> first | (congr 1; omega) | omega⟩) k
    rw [hp0, hconst_sq, hgs]
    have hd_cast : (d : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hdr.symm
    rw [hd_cast]; ring
  · by_cases hlt : d < m
    · let r := d / 2
      have hdr : 2 * r = d := by omega
      rw [← (finCongr hdr).sum_comp fun p : Fin d ↦ (harmonicMode d m p).eval m k ^ 2]
      have hgs := sum_eval_cos_sin_pairs
        (fun i : Fin (2 * r) ↦ harmonicMode d m (finCongr hdr i))
        (fun t ↦ ⟨t.val + 1, by
          rw [harmonicMode_eq_of_val (finCongr hdr ⟨2 * t.val, by omega⟩)
            ⟨2 * t.val, by omega⟩ rfl]
          simp only [harmonicMode, hodd, ↓reduceIte, hlt]
          split_ifs
          · congr 1; omega
          · omega, by
          rw [harmonicMode_eq_of_val (finCongr hdr ⟨2 * t.val + 1, by omega⟩)
            ⟨2 * t.val + 1, by omega⟩ rfl]
          simp only [harmonicMode, hodd, ↓reduceIte, hlt]
          split_ifs
          · omega
          · congr 1; omega⟩) k
      rw [hgs]
      have hd_cast : (d : ℝ) = 2 * (r : ℝ) := by exact_mod_cast hdr.symm
      rw [hd_cast]
    · let q := d / 2
      have hdq : (2 * (q - 1) + 1) + 1 = d := by omega
      rw [← (finCongr hdq).sum_comp fun p : Fin d ↦ (harmonicMode d m p).eval m k ^ 2,
        Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      have hplast : harmonicMode d m (finCongr hdq (Fin.last (2 * (q - 1) + 1))) = .nyquist := by
        rw [harmonicMode_eq_of_val (finCongr hdq (Fin.last (2 * (q - 1) + 1)))
          ⟨2 * (q - 1) + 1, by omega⟩ rfl]
        simp only [harmonicMode, hodd, ↓reduceIte, hlt]
        split_ifs <;> first | rfl | omega
      have hp0 : harmonicMode d m (finCongr hdq (Fin.castSucc 0)) = .const := by
        rw [harmonicMode_eq_of_val (finCongr hdq (Fin.castSucc 0)) ⟨0, by omega⟩ rfl]
        simp [harmonicMode, hodd, hlt]
      have hmid := sum_eval_cos_sin_pairs
        (fun i : Fin (2 * (q - 1)) ↦ harmonicMode d m (finCongr hdq (Fin.castSucc i.succ)))
        (fun t ↦ ⟨t.val + 1, by
          rw [harmonicMode_eq_of_val
            (finCongr hdq (Fin.castSucc (Fin.succ ⟨2 * t.val, by omega⟩)))
            ⟨2 * t.val + 1, by omega⟩ rfl]
          simp only [harmonicMode, hodd, ↓reduceIte, hlt]
          split_ifs <;> first | (congr 1; omega) | omega, by
          rw [harmonicMode_eq_of_val
            (finCongr hdq (Fin.castSucc (Fin.succ ⟨2 * t.val + 1, by omega⟩)))
            ⟨2 * t.val + 2, by omega⟩ rfl]
          simp only [harmonicMode, hodd, ↓reduceIte, hlt]
          split_ifs <;> first | (congr 1; omega) | omega⟩) k
      rw [hp0, hconst_sq, hmid, hplast, eval_nyquist_sq (by omega) (by omega) k]
      have hd_cast : (d : ℝ) = (2 * (q - 1 : ℕ) : ℝ) + 2 := by
        exact_mod_cast (by omega : d = 2 * (q - 1) + 2)
      rw [hd_cast]; ring

/-- Real harmonic unit-norm tight frame of `m` vectors in `EuclideanSpace ℝ (Fin d)` for
`1 ≤ d ≤ m`, obtained by taking the columns of `d` orthonormal real discrete Fourier rows and
scaling by `√(m / d)`. -/
def harmonicRealFrame (d m : ℕ) (_hd : 1 ≤ d) (_hdm : d ≤ m) :
    Fin m → EuclideanSpace ℝ (Fin d) :=
  fun k ↦ WithLp.toLp 2 fun p : Fin d ↦
    Real.sqrt ((m : ℝ) / (d : ℝ)) *
      if d % 2 = 1 then
        if p.val = 0 then 1 / Real.sqrt m
        else if p.val % 2 = 1 then
          Real.sqrt (2 / m) * Real.cos (2 * Real.pi * ((p.val + 1) / 2 : ℕ) * (k : ℕ) / m)
        else Real.sqrt (2 / m) * Real.sin (2 * Real.pi * (p.val / 2 : ℕ) * (k : ℕ) / m)
      else if d < m then
        if p.val % 2 = 0 then
          Real.sqrt (2 / m) * Real.cos (2 * Real.pi * (p.val / 2 + 1 : ℕ) * (k : ℕ) / m)
        else Real.sqrt (2 / m) * Real.sin (2 * Real.pi * (p.val / 2 + 1 : ℕ) * (k : ℕ) / m)
      else
        if p.val = 0 then 1 / Real.sqrt m
        else if p.val + 1 = d then
          Real.cos (2 * Real.pi * (m / 2 : ℕ) * (k : ℕ) / m) / Real.sqrt m
        else if p.val % 2 = 1 then
          Real.sqrt (2 / m) * Real.cos (2 * Real.pi * ((p.val + 1) / 2 : ℕ) * (k : ℕ) / m)
        else Real.sqrt (2 / m) * Real.sin (2 * Real.pi * (p.val / 2 : ℕ) * (k : ℕ) / m)

/-- Coordinate evaluation of `PaperLib.FiniteFrame.harmonicRealFrame`. -/
theorem harmonicRealFrame_apply (d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) (k : Fin m) (p : Fin d) :
    harmonicRealFrame d m hd hdm k p =
      Real.sqrt ((m : ℝ) / (d : ℝ)) *
        if d % 2 = 1 then
          if p.val = 0 then 1 / Real.sqrt m
          else if p.val % 2 = 1 then
            Real.sqrt (2 / m) * Real.cos (2 * Real.pi * ((p.val + 1) / 2 : ℕ) * (k : ℕ) / m)
          else Real.sqrt (2 / m) * Real.sin (2 * Real.pi * (p.val / 2 : ℕ) * (k : ℕ) / m)
        else if d < m then
          if p.val % 2 = 0 then
            Real.sqrt (2 / m) * Real.cos (2 * Real.pi * (p.val / 2 + 1 : ℕ) * (k : ℕ) / m)
          else Real.sqrt (2 / m) * Real.sin (2 * Real.pi * (p.val / 2 + 1 : ℕ) * (k : ℕ) / m)
        else
          if p.val = 0 then 1 / Real.sqrt m
          else if p.val + 1 = d then
            Real.cos (2 * Real.pi * (m / 2 : ℕ) * (k : ℕ) / m) / Real.sqrt m
          else if p.val % 2 = 1 then
            Real.sqrt (2 / m) * Real.cos (2 * Real.pi * ((p.val + 1) / 2 : ℕ) * (k : ℕ) / m)
          else Real.sqrt (2 / m) * Real.sin (2 * Real.pi * (p.val / 2 : ℕ) * (k : ℕ) / m) := by rfl

private lemma harmonicRealFrame_apply_eq_dftMode (d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m)
    (k : Fin m) (p : Fin d) :
    harmonicRealFrame d m hd hdm k p =
      Real.sqrt ((m : ℝ) / (d : ℝ)) * (harmonicMode d m p).eval m k := by
  dsimp [harmonicRealFrame, harmonicMode]
  split_ifs <;> rfl

private lemma isUnitNorm_harmonicRealFrame {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    IsUnitNorm (harmonicRealFrame d m hd hdm) := by
  refine isUnitNorm_iff.mpr fun k ↦ ?_
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le hd hdm)
  have hsq : ‖harmonicRealFrame d m hd hdm k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [harmonicRealFrame_apply_eq_dftMode, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) / d), ← Finset.mul_sum,
      sum_harmonicMode_eval_sq hd hdm k]
    field_simp [hd_pos.ne', hm_pos.ne']
  nlinarith [norm_nonneg (harmonicRealFrame d m hd hdm k)]

/-- `harmonicRealFrame d m hd hdm` is an `(m / d)`-tight frame on `EuclideanSpace ℝ (Fin d)`. -/
theorem isTight_harmonicRealFrame {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    IsTight ℝ ((m : ℝ) / (d : ℝ)) (harmonicRealFrame d m hd hdm) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le hd hdm)
  refine isTight_iff.mpr ⟨div_pos hm_pos hd_pos, fun x ↦ ?_⟩
  have hinner : ∀ k : Fin m,
      ⟪harmonicRealFrame d m hd hdm k, x⟫_ℝ =
        Real.sqrt ((m : ℝ) / d) * ∑ p : Fin d, x p * (harmonicMode d m p).eval m k := fun k ↦ by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial,
      harmonicRealFrame_apply_eq_dftMode]
    ring
  have hsq_term : ∀ k : Fin m,
      ‖⟪harmonicRealFrame d m hd hdm k, x⟫_ℝ‖ ^ 2 =
        ((m : ℝ) / d) * ∑ p : Fin d, ∑ q : Fin d,
          x p * x q * ((harmonicMode d m p).eval m k * (harmonicMode d m q).eval m k) :=
    fun k ↦ by
      rw [hinner k, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) / d), sq, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hsq_term, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner_comm : ∑ p : Fin d, ∑ k : Fin m, ∑ q : Fin d,
      x p * x q * ((harmonicMode d m p).eval m k * (harmonicMode d m q).eval m k) =
      ∑ p : Fin d, ∑ q : Fin d,
        x p * x q * ∑ k : Fin m, (harmonicMode d m p).eval m k * (harmonicMode d m q).eval m k := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ by rw [Finset.mul_sum]
  rw [hinner_comm]
  have hrow : ∀ p q : Fin d,
      ∑ k : Fin m, (harmonicMode d m p).eval m k * (harmonicMode d m q).eval m k =
        if p = q then 1 else 0 := fun p q ↦ by
    rw [sum_dftMode_mul_dftMode (lt_of_lt_of_le hd hdm) (harmonicMode_valid hd hdm p)
      (harmonicMode_valid hd hdm q)]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : harmonicMode d m p ≠ harmonicMode d m q := (harmonicMode_injective d m).ne hpq
      simp [hpq, hne]
  have hdiag : ∀ p : Fin d,
      (∑ q : Fin d, x p * x q * (if p = q then (1 : ℝ) else 0)) = x p ^ 2 := fun p ↦ by
    simp [sq]
  simp_rw [hrow, hdiag]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- `harmonicRealFrame d m hd hdm` is a unit-norm tight frame (FUNTF) on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isUnitNormTight_harmonicRealFrame {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    IsUnitNormTight ℝ (harmonicRealFrame d m hd hdm) :=
  isUnitNormTight_iff.mpr
    ⟨⟨(m : ℝ) / d, isTight_harmonicRealFrame hd hdm⟩, isUnitNorm_harmonicRealFrame hd hdm⟩

/-- Harmonic unit-norm tight frame of `m` vectors in `EuclideanSpace 𝕜 (Fin d)` over `𝕜`
(`[RCLike 𝕜]`) for `1 ≤ d ≤ m`, defined by embedding the real coordinates of
`harmonicRealFrame d m hd hdm` into `𝕜`. -/
def harmonicFrame (𝕜 : Type*) [RCLike 𝕜] (d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :
    Fin m → EuclideanSpace 𝕜 (Fin d) :=
  fun k ↦ WithLp.toLp 2 fun p : Fin d ↦ (harmonicRealFrame d m hd hdm k p : 𝕜)

/-- Coordinate evaluation of `PaperLib.FiniteFrame.harmonicFrame`. -/
@[simp, grind =]
theorem harmonicFrame_apply (𝕜 : Type*) [RCLike 𝕜] (d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m)
    (k : Fin m) (p : Fin d) :
    harmonicFrame 𝕜 d m hd hdm k p = (harmonicRealFrame d m hd hdm k p : 𝕜) := by rfl

private lemma isUnitNorm_harmonicFrame (𝕜 : Type*) [RCLike 𝕜] {d m : ℕ} (hd : 1 ≤ d)
    (hdm : d ≤ m) : IsUnitNorm (harmonicFrame 𝕜 d m hd hdm) := by
  refine isUnitNorm_iff.mpr fun k ↦ ?_
  have hsq : ‖harmonicFrame 𝕜 d m hd hdm k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [harmonicFrame_apply, RCLike.norm_ofReal, sq_abs]
    have hr := (isUnitNorm_harmonicRealFrame hd hdm).norm_sq_eq_one k
    rw [EuclideanSpace.norm_sq_eq] at hr
    simpa [Real.norm_eq_abs, sq_abs] using hr
  nlinarith [norm_nonneg (harmonicFrame 𝕜 d m hd hdm k)]

/-- `harmonicFrame 𝕜 d m hd hdm` is an `(m / d)`-tight frame on `EuclideanSpace 𝕜 (Fin d)`. -/
theorem isTight_harmonicFrame (𝕜 : Type*) [RCLike 𝕜] {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    IsTight 𝕜 ((m : ℝ) / (d : ℝ)) (harmonicFrame 𝕜 d m hd hdm) := by
  have hreal := isTight_harmonicRealFrame hd hdm
  refine isTight_iff.mpr ⟨hreal.pos, fun z ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun p ↦ RCLike.re (z p)
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun p ↦ RCLike.im (z p)
  have hre : ∀ k : Fin m,
      RCLike.re ⟪harmonicFrame 𝕜 d m hd hdm k, z⟫_𝕜 =
        ⟪harmonicRealFrame d m hd hdm k, x⟫_ℝ := fun k ↦ by
    rw [PiLp.inner_apply, map_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [RCLike.inner_apply, starRingEnd_apply, RCLike.star_def, harmonicFrame_apply,
      RCLike.conj_ofReal, mul_comm (z p), RCLike.re_ofReal_mul, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, mul_comm (x p)]
  have him : ∀ k : Fin m,
      RCLike.im ⟪harmonicFrame 𝕜 d m hd hdm k, z⟫_𝕜 =
        ⟪harmonicRealFrame d m hd hdm k, y⟫_ℝ := fun k ↦ by
    rw [PiLp.inner_apply, map_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [RCLike.inner_apply, starRingEnd_apply, RCLike.star_def, harmonicFrame_apply,
      RCLike.conj_ofReal, mul_comm (z p), RCLike.im_ofReal_mul, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, mul_comm (y p)]
  have hsum : ∑ k : Fin m, ‖⟪harmonicFrame 𝕜 d m hd hdm k, z⟫_𝕜‖ ^ 2 =
      ∑ k : Fin m, ‖⟪harmonicRealFrame d m hd hdm k, x⟫_ℝ‖ ^ 2 +
        ∑ k : Fin m, ‖⟪harmonicRealFrame d m hd hdm k, y⟫_ℝ‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.norm_sq_eq_def, hre k, him k, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      sq, sq]
  have hnorm : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [RCLike.norm_sq_eq_def, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq, sq]
  rw [hsum, hreal.sum_norm_inner_sq x, hreal.sum_norm_inner_sq y, hnorm]
  ring

/-- `harmonicFrame 𝕜 d m hd hdm` is a unit-norm tight frame (FUNTF) on
`EuclideanSpace 𝕜 (Fin d)`. -/
theorem isUnitNormTight_harmonicFrame (𝕜 : Type*) [RCLike 𝕜] {d m : ℕ} (hd : 1 ≤ d)
    (hdm : d ≤ m) :
    IsUnitNormTight 𝕜 (harmonicFrame 𝕜 d m hd hdm) :=
  isUnitNormTight_iff.mpr
    ⟨⟨(m : ℝ) / d, isTight_harmonicFrame 𝕜 hd hdm⟩, isUnitNorm_harmonicFrame 𝕜 hd hdm⟩

/-- `harmonicFrame 𝕜 d m hd hdm` belongs to `funtfSet 𝕜 (Fin m) (EuclideanSpace 𝕜 (Fin d))`. -/
theorem harmonicFrame_mem_funtfSet (𝕜 : Type*) [RCLike 𝕜] {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    harmonicFrame 𝕜 d m hd hdm ∈ funtfSet 𝕜 (Fin m) (EuclideanSpace 𝕜 (Fin d)) :=
  mem_funtfSet_iff.mpr (isUnitNormTight_harmonicFrame 𝕜 hd hdm)

/-- Whenever `1 ≤ d ≤ m`, `funtfSet 𝕜 (Fin m) (EuclideanSpace 𝕜 (Fin d))` is nonempty. -/
theorem nonempty_funtfSet_euclideanSpace (𝕜 : Type*) [RCLike 𝕜] {d m : ℕ} (hd : 1 ≤ d)
    (hdm : d ≤ m) :
    (funtfSet 𝕜 (Fin m) (EuclideanSpace 𝕜 (Fin d))).Nonempty :=
  ⟨harmonicFrame 𝕜 d m hd hdm, harmonicFrame_mem_funtfSet 𝕜 hd hdm⟩

private lemma exists_funtf_eq_coherence {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    {Φ : Fin (Fintype.card ι) → EuclideanSpace 𝕜 (Fin (finrank 𝕜 E))}
    (hΦ : IsUnitNormTight 𝕜 Φ) :
    ∃ Ψ : ι → E, IsUnitNormTight 𝕜 Ψ ∧ coherence 𝕜 Ψ = coherence 𝕜 Φ := by
  let U : EuclideanSpace 𝕜 (Fin (finrank 𝕜 E)) ≃ₗᵢ[𝕜] E := (stdOrthonormalBasis 𝕜 E).repr.symm
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨(fun k ↦ U (Φ k)) ∘ e, ?_, ?_⟩
  · rwa [isUnitNormTight_comp_equiv_iff e, isUnitNormTight_comp_linearIsometryEquiv_iff U]
  · rw [coherence_comp_equiv e, coherence_comp_linearIsometryEquiv U]

private lemma exists_funtf_euclideanSpace_eq_coherence {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    {Φ : ι → E} (hΦ : IsUnitNormTight 𝕜 Φ) :
    ∃ Ψ : Fin (Fintype.card ι) → EuclideanSpace 𝕜 (Fin (finrank 𝕜 E)),
      IsUnitNormTight 𝕜 Ψ ∧ coherence 𝕜 Ψ = coherence 𝕜 Φ := by
  let U : E ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (finrank 𝕜 E)) := (stdOrthonormalBasis 𝕜 E).repr
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨(fun i ↦ U (Φ i)) ∘ e, ?_, ?_⟩
  · rwa [isUnitNormTight_comp_equiv_iff e, isUnitNormTight_comp_linearIsometryEquiv_iff U]
  · rw [coherence_comp_equiv e, coherence_comp_linearIsometryEquiv U]

/-- Whenever `1 ≤ finrank 𝕜 E ≤ Fintype.card ι`, `funtfSet 𝕜 ι E` is nonempty. -/
theorem nonempty_funtfSet {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    (hd : 1 ≤ finrank 𝕜 E) (hdm : finrank 𝕜 E ≤ Fintype.card ι) :
    (funtfSet 𝕜 ι E).Nonempty := by
  obtain ⟨Ψ, hΨ, _⟩ := exists_funtf_eq_coherence (E := E) (ι := ι)
    (isUnitNormTight_harmonicFrame 𝕜 hd hdm)
  exact ⟨Ψ, mem_funtfSet_iff.mpr hΨ⟩

/-- Whenever `1 ≤ finrank 𝕜 E ≤ Fintype.card ι`, there exists a unit-norm tight frame
`Φ : ι → E` over `𝕜`. -/
theorem exists_isUnitNormTight {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    (hd : 1 ≤ finrank 𝕜 E) (hdm : finrank 𝕜 E ≤ Fintype.card ι) :
    ∃ Φ : ι → E, IsUnitNormTight 𝕜 Φ := by
  obtain ⟨Φ, hΦ⟩ := nonempty_funtfSet hd hdm
  exact ⟨Φ, mem_funtfSet_iff.mp hΦ⟩

end HarmonicConstruction

/-! ### 1-Grassmannian Frames and Optimal Tight-Frame Coherence -/

section OneGrassmannian

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- A finite unit-norm tight frame `Φ : ι → E` over `𝕜` is `1`-Grassmannian if it minimizes
`coherence 𝕜` among all FUNTFs in `ι → E`. -/
def IsOneGrassmannian (Φ : ι → E) : Prop :=
  IsUnitNormTight 𝕜 Φ ∧ ∀ Ψ : ι → E, IsUnitNormTight 𝕜 Ψ → coherence 𝕜 Φ ≤ coherence 𝕜 Ψ

variable (𝕜) in
/-- Definitional equation for `PaperLib.FiniteFrame.IsOneGrassmannian`. -/
theorem isOneGrassmannian_def (Φ : ι → E) :
    IsOneGrassmannian 𝕜 Φ =
      (IsUnitNormTight 𝕜 Φ ∧ ∀ Ψ : ι → E, IsUnitNormTight 𝕜 Ψ → coherence 𝕜 Φ ≤ coherence 𝕜 Ψ) := by
  rfl

/-- Characterization of `PaperLib.FiniteFrame.IsOneGrassmannian`. -/
@[grind =]
theorem isOneGrassmannian_iff {Φ : ι → E} :
    IsOneGrassmannian 𝕜 Φ ↔
      IsUnitNormTight 𝕜 Φ ∧ ∀ Ψ : ι → E, IsUnitNormTight 𝕜 Ψ → coherence 𝕜 Φ ≤ coherence 𝕜 Ψ :=
  Iff.rfl

/-- Every `1`-Grassmannian frame is a unit-norm tight frame. -/
theorem IsOneGrassmannian.isUnitNormTight {Φ : ι → E} (h : IsOneGrassmannian 𝕜 Φ) :
    IsUnitNormTight 𝕜 Φ := h.1

/-- Every `1`-Grassmannian frame has coherence at most that of any FUNTF on the same carrier. -/
theorem IsOneGrassmannian.coherence_le {Φ : ι → E} (h : IsOneGrassmannian 𝕜 Φ)
    {Ψ : ι → E} (hΨ : IsUnitNormTight 𝕜 Ψ) :
    coherence 𝕜 Φ ≤ coherence 𝕜 Ψ := h.2 Ψ hΨ

/-- Being `1`-Grassmannian is invariant under composition with any `𝕜`-linear isometric
equivalence. -/
theorem isOneGrassmannian_comp_linearIsometryEquiv_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsOneGrassmannian 𝕜 (fun i ↦ U (Φ i)) ↔ IsOneGrassmannian 𝕜 Φ := by
  simp only [isOneGrassmannian_iff, isUnitNormTight_comp_linearIsometryEquiv_iff,
    coherence_comp_linearIsometryEquiv]
  refine and_congr_right fun _ ↦ ⟨fun h Ψ hΨ ↦ ?_, fun h Θ hΘ ↦ ?_⟩
  · have hU := h (fun i ↦ U (Ψ i)) ((isUnitNormTight_comp_linearIsometryEquiv_iff U Ψ).mpr hΨ)
    rwa [coherence_comp_linearIsometryEquiv] at hU
  · have hU := h (fun i ↦ U.symm (Θ i))
      ((isUnitNormTight_comp_linearIsometryEquiv_iff U.symm Θ).mpr hΘ)
    rwa [coherence_comp_linearIsometryEquiv] at hU

/-- Being `1`-Grassmannian is invariant under index reparametrization along `σ : ι' ≃ ι`. -/
theorem isOneGrassmannian_comp_equiv_iff {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι) (Φ : ι → E) :
    IsOneGrassmannian 𝕜 (Φ ∘ σ) ↔ IsOneGrassmannian 𝕜 Φ := by
  simp only [isOneGrassmannian_iff, isUnitNormTight_comp_equiv_iff, coherence_comp_equiv]
  refine and_congr_right fun _ ↦ ⟨fun h Ψ hΨ ↦ ?_, fun h Θ hΘ ↦ ?_⟩
  · have hσ := h (Ψ ∘ σ) ((isUnitNormTight_comp_equiv_iff σ Ψ).mpr hΨ)
    rwa [coherence_comp_equiv] at hσ
  · have hσ := h (Θ ∘ σ.symm) ((isUnitNormTight_comp_equiv_iff σ.symm Θ).mpr hΘ)
    rwa [coherence_comp_equiv] at hσ

end OneGrassmannian

section OneGrassmannianCoherence

/-- Optimal tight-frame coherence `μ_{m, d}(𝕜) = sInf (coherence 𝕜 '' funtfSet 𝕜 (Fin m)
(EuclideanSpace 𝕜 (Fin d)))`. -/
def oneGrassmannianCoherence (𝕜 : Type*) (m d : ℕ) [RCLike 𝕜] : ℝ :=
  sInf (coherence 𝕜 '' funtfSet 𝕜 (Fin m) (EuclideanSpace 𝕜 (Fin d)))

/-- Definitional equation for `PaperLib.FiniteFrame.oneGrassmannianCoherence`. -/
theorem oneGrassmannianCoherence_def (𝕜 : Type*) (m d : ℕ) [RCLike 𝕜] :
    oneGrassmannianCoherence 𝕜 m d =
      sInf (coherence 𝕜 '' funtfSet 𝕜 (Fin m) (EuclideanSpace 𝕜 (Fin d))) := by rfl

/-- Optimal tight-frame coherence is nonnegative. -/
theorem oneGrassmannianCoherence_nonneg (𝕜 : Type*) (m d : ℕ) [RCLike 𝕜] :
    0 ≤ oneGrassmannianCoherence 𝕜 m d :=
  Real.sInf_nonneg fun _ ⟨Φ, _, hΦ⟩ ↦ hΦ ▸ coherence_nonneg Φ

private lemma bddBelow_image_coherence_funtfSet (𝕜 : Type*) (m d : ℕ) [RCLike 𝕜] :
    BddBelow (coherence 𝕜 '' funtfSet 𝕜 (Fin m) (EuclideanSpace 𝕜 (Fin d))) :=
  ⟨0, fun _ ⟨Φ, _, hΦ⟩ ↦ hΦ ▸ coherence_nonneg Φ⟩

/-- Every FUNTF `Φ : ι → E` in a finite-dimensional space has coherence at least
`oneGrassmannianCoherence 𝕜 (Fintype.card ι) (finrank 𝕜 E)`. -/
theorem oneGrassmannianCoherence_le_coherence {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    {Φ : ι → E} (hΦ : IsUnitNormTight 𝕜 Φ) :
    oneGrassmannianCoherence 𝕜 (Fintype.card ι) (finrank 𝕜 E) ≤ coherence 𝕜 Φ := by
  obtain ⟨Ψ, hΨ, hcoh⟩ := exists_funtf_euclideanSpace_eq_coherence hΦ
  rw [oneGrassmannianCoherence_def]
  exact csInf_le (bddBelow_image_coherence_funtfSet 𝕜 _ _) ⟨Ψ, mem_funtfSet_iff.mpr hΨ, hcoh⟩

/-- When `1 ≤ d ≤ m`, any lower bound `c ≤ coherence 𝕜 Φ` valid for all FUNTFs
`Φ : Fin m → EuclideanSpace 𝕜 (Fin d)` passes to `c ≤ oneGrassmannianCoherence 𝕜 m d`. -/
theorem le_oneGrassmannianCoherence {𝕜 : Type*} [RCLike 𝕜] {m d : ℕ} (hd : 1 ≤ d)
    (hdm : d ≤ m) {c : ℝ}
    (hc : ∀ Φ : Fin m → EuclideanSpace 𝕜 (Fin d), IsUnitNormTight 𝕜 Φ → c ≤ coherence 𝕜 Φ) :
    c ≤ oneGrassmannianCoherence 𝕜 m d := by
  rw [oneGrassmannianCoherence_def]
  refine le_csInf ((nonempty_funtfSet_euclideanSpace 𝕜 hd hdm).image _) ?_
  rintro _ ⟨Φ, hΦ, rfl⟩
  exact hc Φ (mem_funtfSet_iff.mp hΦ)

/-- Whenever `1 ≤ finrank 𝕜 E ≤ Fintype.card ι`, a family `Φ : ι → E` is `1`-Grassmannian if
and only if it is a FUNTF attaining `oneGrassmannianCoherence 𝕜 (Fintype.card ι) (finrank 𝕜 E)`.
-/
theorem isOneGrassmannian_iff_coherence_eq_oneGrassmannianCoherence {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    (hd : 1 ≤ finrank 𝕜 E) (hdm : finrank 𝕜 E ≤ Fintype.card ι) (Φ : ι → E) :
    IsOneGrassmannian 𝕜 Φ ↔
      IsUnitNormTight 𝕜 Φ ∧
        coherence 𝕜 Φ = oneGrassmannianCoherence 𝕜 (Fintype.card ι) (finrank 𝕜 E) := by
  rw [isOneGrassmannian_iff]
  refine and_congr_right fun hΦ ↦ ⟨fun hmin ↦ ?_, fun heq Ψ hΨ ↦ ?_⟩
  · refine le_antisymm ?_ (oneGrassmannianCoherence_le_coherence hΦ)
    refine le_oneGrassmannianCoherence hd hdm fun Ψ hΨ ↦ ?_
    obtain ⟨Ψ', hΨ', hcoh⟩ := exists_funtf_eq_coherence (E := E) (ι := ι) hΨ
    exact (hmin Ψ' hΨ').trans_eq hcoh
  · exact heq.symm ▸ oneGrassmannianCoherence_le_coherence hΨ

end OneGrassmannianCoherence

/-! ### Compactness Attainment, Naimark Complementation, and Casazza--Haas Duality -/

section CompactnessAttainment

/-- In any finite-dimensional inner product space `E` over `𝕜`, the FUNTF locus
`funtfSet 𝕜 ι E` is compact. -/
theorem isCompact_funtfSet {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι] :
    IsCompact (funtfSet 𝕜 ι E) := by
  have : ProperSpace E := FiniteDimensional.proper 𝕜 E
  by_cases hd0 : finrank 𝕜 E = 0
  · have hsubE : Subsingleton E := Module.finrank_zero_iff.mp hd0
    rcases isEmpty_or_nonempty ι with hemp | ⟨⟨i₀⟩⟩
    · have hsubF : Set.Subsingleton (funtfSet 𝕜 ι E) := fun Φ _ Ψ _ ↦ funext hemp.elim
      exact hsubF.isCompact
    · have hempSet : funtfSet 𝕜 ι E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun Φ hΦ ↦
        (mem_funtfSet_iff.mp hΦ).isUnitNorm.ne_zero i₀ (Subsingleton.elim (Φ i₀) 0)
      rw [hempSet]
      exact isCompact_empty
  · have hd : 0 < finrank 𝕜 E := Nat.pos_of_ne_zero hd0
    by_cases hm0 : Fintype.card ι = 0
    · have hempSet : funtfSet 𝕜 ι E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun Φ hΦ ↦ by
        have hle := (mem_funtfSet_iff.mp hΦ).finrank_le_card
        omega
      rw [hempSet]
      exact isCompact_empty
    · have hm : 0 < Fintype.card ι := Nat.pos_of_ne_zero hm0
      let A : ℝ := (Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ)
      have hA_pos : 0 < A := div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hd)
      let S : Set (ι → E) := Set.univ.pi fun _ : ι ↦ Metric.sphere (0 : E) 1
      have hS_comp : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : E) 1
      let T : Set (ι → E) := ⋂ x : E, {Φ : ι → E | ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = A * ‖x‖ ^ 2}
      have hT_closed : IsClosed T := by
        refine isClosed_iInter fun x ↦ isClosed_eq ?_ continuous_const
        fun_prop
      have heq : funtfSet 𝕜 ι E = S ∩ T := by
        ext Φ
        simp only [mem_funtfSet_iff, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
          Metric.mem_sphere, dist_zero_right, forall_true_left, T, Set.mem_iInter,
          Set.mem_ofPred_eq, S]
        refine ⟨fun h ↦ ⟨h.isUnitNorm.norm_eq, (h.isTight_card_div_finrank hd).sum_norm_inner_sq⟩,
          ?_⟩
        rintro ⟨hu, ht⟩
        exact isUnitNormTight_iff.mpr ⟨⟨A, isTight_iff.mpr ⟨hA_pos, ht⟩⟩, isUnitNorm_iff.mpr hu⟩
      rw [heq]
      exact hS_comp.inter_right hT_closed

/-- For all `1 ≤ d ≤ m`, there exists a `1`-Grassmannian frame in `Fin m → EuclideanSpace 𝕜
(Fin d)`. -/
theorem exists_isOneGrassmannian_euclideanSpace (𝕜 : Type*) [RCLike 𝕜] {d m : ℕ} (hd : 1 ≤ d)
    (hdm : d ≤ m) :
    ∃ Φ : Fin m → EuclideanSpace 𝕜 (Fin d), IsOneGrassmannian 𝕜 Φ := by
  obtain ⟨Φ, hΦ, hmin⟩ := isCompact_funtfSet.exists_isMinOn
    (nonempty_funtfSet_euclideanSpace 𝕜 hd hdm) (continuous_coherence (𝕜 := 𝕜)).continuousOn
  exact ⟨Φ, mem_funtfSet_iff.mp hΦ, fun Ψ hΨ ↦ hmin (mem_funtfSet_iff.mpr hΨ)⟩

/-- For any finite-dimensional inner product space `E` over `𝕜` and finite index set `ι` with
`1 ≤ finrank 𝕜 E ≤ Fintype.card ι`, there exists a `1`-Grassmannian frame `Φ : ι → E`. -/
theorem exists_isOneGrassmannian {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    (hd : 1 ≤ finrank 𝕜 E) (hdm : finrank 𝕜 E ≤ Fintype.card ι) :
    ∃ Φ : ι → E, IsOneGrassmannian 𝕜 Φ := by
  obtain ⟨Φ, hΦ, hmin⟩ := isCompact_funtfSet.exists_isMinOn
    (nonempty_funtfSet hd hdm) (continuous_coherence (𝕜 := 𝕜)).continuousOn
  exact ⟨Φ, mem_funtfSet_iff.mp hΦ, fun Ψ hΨ ↦ hmin (mem_funtfSet_iff.mpr hΨ)⟩

/-- For all `1 ≤ d ≤ m`, `oneGrassmannianCoherence 𝕜 m d` is attained in
`coherence 𝕜 '' funtfSet 𝕜 (Fin m) (EuclideanSpace 𝕜 (Fin d))`. -/
theorem oneGrassmannianCoherence_mem_image (𝕜 : Type*) [RCLike 𝕜] {d m : ℕ} (hd : 1 ≤ d)
    (hdm : d ≤ m) :
    oneGrassmannianCoherence 𝕜 m d ∈
      coherence 𝕜 '' funtfSet 𝕜 (Fin m) (EuclideanSpace 𝕜 (Fin d)) := by
  obtain ⟨Φ, hΦ⟩ := exists_isOneGrassmannian_euclideanSpace 𝕜 hd hdm
  have hiff := (isOneGrassmannian_iff_coherence_eq_oneGrassmannianCoherence
    (𝕜 := 𝕜) (E := EuclideanSpace 𝕜 (Fin d)) (ι := Fin m)
    (by simpa using hd) (by simpa using hdm) Φ).mp hΦ
  refine ⟨Φ, mem_funtfSet_iff.mpr hiff.1, ?_⟩
  simpa using hiff.2

end CompactnessAttainment

section NaimarkComplementation

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [Fintype ι]

variable (𝕜) in
/-- Two finite unit-norm tight frames `Φ : ι → E` and `Ψ : ι → F` are Naimark complements if
`finrank 𝕜 E + finrank 𝕜 F = Fintype.card ι` and
`(finrank 𝕜 F : 𝕜) * ⟪Ψ i, Ψ j⟫_𝕜 = -((finrank 𝕜 E : 𝕜) * ⟪Φ i, Φ j⟫_𝕜)` for all `i ≠ j`. -/
def IsNaimarkComplement (Φ : ι → E) (Ψ : ι → F) : Prop :=
  IsUnitNormTight 𝕜 Φ ∧ IsUnitNormTight 𝕜 Ψ ∧
    finrank 𝕜 E + finrank 𝕜 F = Fintype.card ι ∧
    ∀ i j : ι, i ≠ j → (finrank 𝕜 F : 𝕜) * ⟪Ψ i, Ψ j⟫_𝕜 = -((finrank 𝕜 E : 𝕜) * ⟪Φ i, Φ j⟫_𝕜)

variable (𝕜) in
/-- Definitional equation for `PaperLib.FiniteFrame.IsNaimarkComplement`. -/
theorem isNaimarkComplement_def (Φ : ι → E) (Ψ : ι → F) :
    IsNaimarkComplement 𝕜 Φ Ψ =
      (IsUnitNormTight 𝕜 Φ ∧ IsUnitNormTight 𝕜 Ψ ∧
        finrank 𝕜 E + finrank 𝕜 F = Fintype.card ι ∧
        ∀ i j : ι, i ≠ j →
          (finrank 𝕜 F : 𝕜) * ⟪Ψ i, Ψ j⟫_𝕜 = -((finrank 𝕜 E : 𝕜) * ⟪Φ i, Φ j⟫_𝕜)) := by rfl

/-- Characterization of `PaperLib.FiniteFrame.IsNaimarkComplement`. -/
@[grind =]
theorem isNaimarkComplement_iff {Φ : ι → E} {Ψ : ι → F} :
    IsNaimarkComplement 𝕜 Φ Ψ ↔
      IsUnitNormTight 𝕜 Φ ∧ IsUnitNormTight 𝕜 Ψ ∧
        finrank 𝕜 E + finrank 𝕜 F = Fintype.card ι ∧
        ∀ i j : ι, i ≠ j →
          (finrank 𝕜 F : 𝕜) * ⟪Ψ i, Ψ j⟫_𝕜 = -((finrank 𝕜 E : 𝕜) * ⟪Φ i, Φ j⟫_𝕜) :=
  Iff.rfl

/-- The first family in a Naimark complement pair is a FUNTF. -/
theorem IsNaimarkComplement.isUnitNormTight_left {Φ : ι → E} {Ψ : ι → F}
    (h : IsNaimarkComplement 𝕜 Φ Ψ) : IsUnitNormTight 𝕜 Φ := h.1

/-- The second family in a Naimark complement pair is a FUNTF. -/
theorem IsNaimarkComplement.isUnitNormTight_right {Φ : ι → E} {Ψ : ι → F}
    (h : IsNaimarkComplement 𝕜 Φ Ψ) : IsUnitNormTight 𝕜 Ψ := h.2.1

/-- Dimension sum identity `finrank 𝕜 E + finrank 𝕜 F = Fintype.card ι` for Naimark complements.
-/
theorem IsNaimarkComplement.finrank_add {Φ : ι → E} {Ψ : ι → F}
    (h : IsNaimarkComplement 𝕜 Φ Ψ) : finrank 𝕜 E + finrank 𝕜 F = Fintype.card ι := h.2.2.1

/-- Naimark complementation is symmetric. -/
theorem IsNaimarkComplement.symm {Φ : ι → E} {Ψ : ι → F}
    (h : IsNaimarkComplement 𝕜 Φ Ψ) : IsNaimarkComplement 𝕜 Ψ Φ :=
  ⟨h.2.1, h.1, by rw [add_comm, h.2.2.1], fun i j hij ↦ by
    rw [h.2.2.2 i j hij, neg_neg]⟩

/-- Naimark complementation is invariant under a `𝕜`-linear isometric equivalence on the left. -/
theorem isNaimarkComplement_comp_linearIsometryEquiv_left_iff {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
    (U : E ≃ₗᵢ[𝕜] E') (Φ : ι → E) (Ψ : ι → F) :
    IsNaimarkComplement 𝕜 (fun i ↦ U (Φ i)) Ψ ↔ IsNaimarkComplement 𝕜 Φ Ψ := by
  have hfin : finrank 𝕜 E' = finrank 𝕜 E := U.symm.toLinearEquiv.finrank_eq
  simp only [isNaimarkComplement_iff, isUnitNormTight_comp_linearIsometryEquiv_iff, hfin,
    U.inner_map_map]

/-- Naimark complementation is invariant under a `𝕜`-linear isometric equivalence on the right.
-/
theorem isNaimarkComplement_comp_linearIsometryEquiv_right_iff {F' : Type*}
    [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']
    (V : F ≃ₗᵢ[𝕜] F') (Φ : ι → E) (Ψ : ι → F) :
    IsNaimarkComplement 𝕜 Φ (fun i ↦ V (Ψ i)) ↔ IsNaimarkComplement 𝕜 Φ Ψ := by
  have hfin : finrank 𝕜 F' = finrank 𝕜 F := V.symm.toLinearEquiv.finrank_eq
  simp only [isNaimarkComplement_iff, isUnitNormTight_comp_linearIsometryEquiv_iff, hfin,
    V.inner_map_map]

/-- Naimark complementation is invariant under index reparametrization along `σ : ι' ≃ ι`. -/
theorem isNaimarkComplement_comp_equiv_iff {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι)
    (Φ : ι → E) (Ψ : ι → F) :
    IsNaimarkComplement 𝕜 (Φ ∘ σ) (Ψ ∘ σ) ↔ IsNaimarkComplement 𝕜 Φ Ψ := by
  simp only [isNaimarkComplement_iff, isUnitNormTight_comp_equiv_iff, Fintype.card_congr σ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ h (σ i) (σ j) (σ.injective.ne hij)⟩
  simpa only [Function.comp_apply, σ.apply_symm_apply] using h (σ.symm i) (σ.symm j)
    (σ.symm.injective.ne hij)

/-- Off-diagonal inner-product transfer formula for Naimark complements:
`⟪Ψ i, Ψ j⟫_𝕜 = -(((finrank 𝕜 E : ℝ) / (finrank 𝕜 F : ℝ) : ℝ) : 𝕜) * ⟪Φ i, Φ j⟫_𝕜` for `i ≠ j`.
-/
theorem IsNaimarkComplement.inner_eq (hdF : 0 < finrank 𝕜 F) {Φ : ι → E} {Ψ : ι → F}
    (h : IsNaimarkComplement 𝕜 Φ Ψ) {i j : ι} (hij : i ≠ j) :
    ⟪Ψ i, Ψ j⟫_𝕜 = -(((finrank 𝕜 E : ℝ) / (finrank 𝕜 F : ℝ) : ℝ) : 𝕜) * ⟪Φ i, Φ j⟫_𝕜 := by
  have hF_ne : (finrank 𝕜 F : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hdF.ne'
  have heq := h.2.2.2 i j hij
  calc ⟪Ψ i, Ψ j⟫_𝕜
      = ((finrank 𝕜 F : 𝕜)⁻¹) * ((finrank 𝕜 F : 𝕜) * ⟪Ψ i, Ψ j⟫_𝕜) := by
          rw [← mul_assoc, inv_mul_cancel₀ hF_ne, one_mul]
    _ = ((finrank 𝕜 F : 𝕜)⁻¹) * (-((finrank 𝕜 E : 𝕜) * ⟪Φ i, Φ j⟫_𝕜)) := by rw [heq]
    _ = -(((finrank 𝕜 E : ℝ) / (finrank 𝕜 F : ℝ) : ℝ) : 𝕜) * ⟪Φ i, Φ j⟫_𝕜 := by
          rw [RCLike.ofReal_div, RCLike.ofReal_natCast, RCLike.ofReal_natCast]
          ring

/-- Coherence transfer formula for Naimark complements:
`coherence 𝕜 Ψ = (finrank 𝕜 E : ℝ) / (finrank 𝕜 F : ℝ) * coherence 𝕜 Φ`. -/
theorem IsNaimarkComplement.coherence_eq (hdE : 0 < finrank 𝕜 E) (hdF : 0 < finrank 𝕜 F)
    {Φ : ι → E} {Ψ : ι → F} (h : IsNaimarkComplement 𝕜 Φ Ψ) :
    coherence 𝕜 Ψ = (finrank 𝕜 E : ℝ) / (finrank 𝕜 F : ℝ) * coherence 𝕜 Φ := by
  have hc_pos : 0 < (finrank 𝕜 E : ℝ) / (finrank 𝕜 F : ℝ) :=
    div_pos (Nat.cast_pos.mpr hdE) (Nat.cast_pos.mpr hdF)
  have hc_inv : 0 < (finrank 𝕜 F : ℝ) / (finrank 𝕜 E : ℝ) :=
    div_pos (Nat.cast_pos.mpr hdF) (Nat.cast_pos.mpr hdE)
  have hle1 : coherence 𝕜 Ψ ≤ (finrank 𝕜 E : ℝ) / (finrank 𝕜 F : ℝ) * coherence 𝕜 Φ := by
    refine (coherence_le_iff (mul_nonneg hc_pos.le (coherence_nonneg Φ))).mpr fun i j hij ↦ ?_
    rw [h.inner_eq hdF hij, norm_mul, norm_neg, RCLike.norm_ofReal, abs_of_pos hc_pos]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_coherence Φ hij) hc_pos.le
  have hle2 : coherence 𝕜 Φ ≤ (finrank 𝕜 F : ℝ) / (finrank 𝕜 E : ℝ) * coherence 𝕜 Ψ := by
    refine (coherence_le_iff (mul_nonneg hc_inv.le (coherence_nonneg Ψ))).mpr fun i j hij ↦ ?_
    rw [h.symm.inner_eq hdE hij, norm_mul, norm_neg, RCLike.norm_ofReal, abs_of_pos hc_inv]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_coherence Ψ hij) hc_inv.le
  refine le_antisymm hle1 ?_
  have hdE_ne : (finrank 𝕜 E : ℝ) ≠ 0 := (Nat.cast_pos.mpr hdE).ne'
  have hdF_ne : (finrank 𝕜 F : ℝ) ≠ 0 := (Nat.cast_pos.mpr hdF).ne'
  calc (finrank 𝕜 E : ℝ) / (finrank 𝕜 F : ℝ) * coherence 𝕜 Φ
      ≤ (finrank 𝕜 E : ℝ) / (finrank 𝕜 F : ℝ) *
          ((finrank 𝕜 F : ℝ) / (finrank 𝕜 E : ℝ) * coherence 𝕜 Ψ) :=
        mul_le_mul_of_nonneg_left hle2 hc_pos.le
    _ = coherence 𝕜 Ψ := by field_simp [hdE_ne, hdF_ne]

end NaimarkComplementation

private lemma inner_projFrame_orthogonal {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) {i j : ι} (hij : i ≠ j) :
    ⟪(projFrame W i : EuclideanSpace 𝕜 ι), (projFrame W j : EuclideanSpace 𝕜 ι)⟫_𝕜 +
      ⟪(projFrame Wᗮ i : EuclideanSpace 𝕜 ι), (projFrame Wᗮ j : EuclideanSpace 𝕜 ι)⟫_𝕜 = 0 := by
  have horth2 : ⟪(projFrame Wᗮ i : EuclideanSpace 𝕜 ι),
      (projFrame W j : EuclideanSpace 𝕜 ι)⟫_𝕜 = 0 := by
    rw [← inner_conj_symm, (W.mem_orthogonal _).mp (projFrame Wᗮ i).property _
        (projFrame W j).property,
      map_zero]
  have horth3 : ⟪(projFrame W i : EuclideanSpace 𝕜 ι),
      (projFrame Wᗮ j : EuclideanSpace 𝕜 ι)⟫_𝕜 = 0 :=
    (W.mem_orthogonal _).mp (projFrame Wᗮ j).property _ (projFrame W i).property
  have hsum : ∀ k : ι,
      (projFrame W k : EuclideanSpace 𝕜 ι) + (projFrame Wᗮ k : EuclideanSpace 𝕜 ι) =
        EuclideanSpace.single k (1 : 𝕜) := fun k ↦ by
    simp only [coe_projFrame]
    exact W.starProjection_add_starProjection_orthogonal _
  calc ⟪(projFrame W i : EuclideanSpace 𝕜 ι), (projFrame W j : EuclideanSpace 𝕜 ι)⟫_𝕜 +
        ⟪(projFrame Wᗮ i : EuclideanSpace 𝕜 ι), (projFrame Wᗮ j : EuclideanSpace 𝕜 ι)⟫_𝕜
      = ⟪(projFrame W i : EuclideanSpace 𝕜 ι) + (projFrame Wᗮ i : EuclideanSpace 𝕜 ι),
          (projFrame W j : EuclideanSpace 𝕜 ι) + (projFrame Wᗮ j : EuclideanSpace 𝕜 ι)⟫_𝕜 := by
        rw [inner_add_left, inner_add_right, inner_add_right, horth2, horth3, add_zero, zero_add]
    _ = ⟪EuclideanSpace.single i (1 : 𝕜), EuclideanSpace.single j (1 : 𝕜)⟫_𝕜 := by
        rw [hsum i, hsum j]
    _ = 0 := EuclideanSpace.orthonormal_single.2 hij

section NaimarkConstruction

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [FiniteDimensional 𝕜 E]

private lemma starProjection_range_analysisIsometry {Φ : ι → E} (hΦ : IsParseval 𝕜 Φ)
    [DecidableEq ι] (i : ι) :
    (LinearMap.range hΦ.analysisIsometry.toLinearMap).starProjection
        (EuclideanSpace.single i (1 : 𝕜)) =
      hΦ.analysisIsometry (Φ i) := by
  let V := hΦ.analysisIsometry
  let W : Submodule 𝕜 (EuclideanSpace 𝕜 ι) := LinearMap.range V.toLinearMap
  have hmem : V (Φ i) ∈ W := ⟨Φ i, rfl⟩
  have horth : EuclideanSpace.single i (1 : 𝕜) - V (Φ i) ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro w ⟨x, rfl⟩
    rw [inner_sub_right, EuclideanSpace.inner_single_right, one_mul,
      show (V.toLinearMap x) i = V x i from rfl, analysisIsometry_apply,
      show starRingEnd 𝕜 ⟪Φ i, x⟫_𝕜 = ⟪x, Φ i⟫_𝕜 from inner_conj_symm _ _]
    have hv : ⟪V.toLinearMap x, V (Φ i)⟫_𝕜 = ⟪x, Φ i⟫_𝕜 := V.inner_map_map x (Φ i)
    rw [hv, sub_self]
  have hsplit : EuclideanSpace.single i (1 : 𝕜) =
      V (Φ i) + (EuclideanSpace.single i (1 : 𝕜) - V (Φ i)) := by abel
  conv_lhs => rw [hsplit]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem,
    ← W.coe_orthogonalProjectionOnto_apply,
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr horth, Submodule.coe_zero, add_zero]

/-- Constructive Naimark complement `naimarkComplement Φ hΦ hd hdm : ι → EuclideanSpace 𝕜
(Fin (Fintype.card ι - finrank 𝕜 E))` of a FUNTF `Φ : ι → E` with
`0 < finrank 𝕜 E < Fintype.card ι`. -/
def naimarkComplement (Φ : ι → E) (hΦ : IsUnitNormTight 𝕜 Φ) (hd : 0 < finrank 𝕜 E)
    (hdm : finrank 𝕜 E < Fintype.card ι) :
    ι → EuclideanSpace 𝕜 (Fin (Fintype.card ι - finrank 𝕜 E)) :=
  let _instDec : DecidableEq ι := Classical.decEq ι
  let Φtilde : ι → E :=
    fun i ↦ ((Real.sqrt ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) : ℝ) : 𝕜) • Φ i
  have hΦtilde : IsParseval 𝕜 Φtilde := by
    have hm : 0 < Fintype.card ι := lt_trans hd hdm
    have hd_pos : (0 : ℝ) < finrank 𝕜 E := Nat.cast_pos.mpr hd
    have hm_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hm
    have htight := hΦ.isTight_card_div_finrank hd
    intro x
    simp only [Φtilde, inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg hd_pos.le hm_pos.le), ← Finset.mul_sum,
      htight.sum_norm_inner_sq x]
    field_simp [hd_pos.ne', hm_pos.ne']
  let W : Submodule 𝕜 (EuclideanSpace 𝕜 ι) := LinearMap.range hΦtilde.analysisIsometry.toLinearMap
  have hdim : finrank 𝕜 ↥Wᗮ = Fintype.card ι - finrank 𝕜 E := by
    have hW : finrank 𝕜 ↥W = finrank 𝕜 E := by
      simpa [W] using LinearMap.finrank_range_of_inj hΦtilde.analysisIsometry.injective
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace, hW] at hadd
    omega
  let U : ↥Wᗮ ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (Fintype.card ι - finrank 𝕜 E)) :=
    (stdOrthonormalBasis 𝕜 ↥Wᗮ).equiv
      (EuclideanSpace.basisFun (Fin (Fintype.card ι - finrank 𝕜 E)) 𝕜) (finCongr hdim)
  let s : ℝ := Real.sqrt ((Fintype.card ι : ℝ) / ((Fintype.card ι - finrank 𝕜 E : ℕ) : ℝ))
  fun i ↦ (s : 𝕜) • U (projFrame Wᗮ i)

/-- The constructive family `naimarkComplement Φ hΦ hd hdm` is a Naimark complement of `Φ`. -/
theorem isNaimarkComplement_naimarkComplement {Φ : ι → E} (hΦ : IsUnitNormTight 𝕜 Φ)
    (hd : 0 < finrank 𝕜 E) (hdm : finrank 𝕜 E < Fintype.card ι) :
    IsNaimarkComplement 𝕜 Φ (naimarkComplement Φ hΦ hd hdm) := by
  let _instDec : DecidableEq ι := Classical.decEq ι
  let Φtilde : ι → E :=
    fun i ↦ ((Real.sqrt ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) : ℝ) : 𝕜) • Φ i
  have hm : 0 < Fintype.card ι := lt_trans hd hdm
  have hd_pos : (0 : ℝ) < finrank 𝕜 E := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hm
  have hsub_pos : (0 : ℝ) < ((Fintype.card ι - finrank 𝕜 E : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hdm)
  have hΦtilde : IsParseval 𝕜 Φtilde := by
    have htight := hΦ.isTight_card_div_finrank hd
    intro x
    simp only [Φtilde, inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg hd_pos.le hm_pos.le), ← Finset.mul_sum,
      htight.sum_norm_inner_sq x]
    field_simp [hd_pos.ne', hm_pos.ne']
  let V := hΦtilde.analysisIsometry
  let W : Submodule 𝕜 (EuclideanSpace 𝕜 ι) := LinearMap.range V.toLinearMap
  have hdim : finrank 𝕜 ↥Wᗮ = Fintype.card ι - finrank 𝕜 E := by
    have hW : finrank 𝕜 ↥W = finrank 𝕜 E := by
      simpa [W, V] using LinearMap.finrank_range_of_inj V.injective
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace, hW] at hadd
    omega
  let U : ↥Wᗮ ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (Fintype.card ι - finrank 𝕜 E)) :=
    (stdOrthonormalBasis 𝕜 ↥Wᗮ).equiv
      (EuclideanSpace.basisFun (Fin (Fintype.card ι - finrank 𝕜 E)) 𝕜) (finCongr hdim)
  let s : ℝ := Real.sqrt ((Fintype.card ι : ℝ) / ((Fintype.card ι - finrank 𝕜 E : ℕ) : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hm_pos hsub_pos)
  have hs_sq : s ^ 2 = (Fintype.card ι : ℝ) / ((Fintype.card ι - finrank 𝕜 E : ℕ) : ℝ) :=
    Real.sq_sqrt (div_nonneg hm_pos.le hsub_pos.le)
  have hΨ_def : naimarkComplement Φ hΦ hd hdm = fun i ↦ (s : 𝕜) • U (projFrame Wᗮ i) := rfl
  have htilde_inner : ∀ i j : ι,
      ⟪Φtilde i, Φtilde j⟫_𝕜 =
        (((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) : ℝ) : 𝕜) * ⟪Φ i, Φ j⟫_𝕜 := fun i j ↦ by
    simp only [Φtilde, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
    rw [← mul_assoc, ← RCLike.ofReal_mul, Real.mul_self_sqrt (div_nonneg hd_pos.le hm_pos.le)]
  have hproj_norm : ∀ i : ι, ‖projFrame W i‖ ^ 2 = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) :=
    fun i ↦ by
      rw [norm_projFrame_sq, ← W.coe_orthogonalProjectionOnto_apply,
        show (W.orthogonalProjectionOnto (EuclideanSpace.single i (1 : 𝕜)) :
          EuclideanSpace 𝕜 ι) = W.starProjection (EuclideanSpace.single i (1 : 𝕜)) from rfl,
        starProjection_range_analysisIsometry hΦtilde i, V.norm_map,
        ← inner_self_eq_norm_sq (𝕜 := 𝕜), htilde_inner i i, inner_self_eq_norm_sq_to_K,
        hΦ.isUnitNorm.norm_eq i, RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re]
  have hproj_orth_norm : ∀ i : ι,
      ‖projFrame Wᗮ i‖ ^ 2 = ((Fintype.card ι - finrank 𝕜 E : ℕ) : ℝ) / (Fintype.card ι : ℝ) :=
    fun i ↦ by
      rw [norm_projFrame_sq, norm_starProjection_orthogonal_single_sq W i,
        ← norm_projFrame_sq W i, hproj_norm i, Nat.cast_sub hdm.le]
      field_simp [hm_pos.ne']
  have hΨ_unit : IsUnitNorm (naimarkComplement Φ hΦ hd hdm) := isUnitNorm_iff.mpr fun i ↦ by
    have hsq : ‖naimarkComplement Φ hΦ hd hdm i‖ ^ 2 = 1 := by
      rw [hΨ_def, norm_smul, RCLike.norm_ofReal, abs_of_pos hs_pos, U.norm_map, mul_pow,
        hs_sq, hproj_orth_norm i]
      field_simp [hm_pos.ne', hsub_pos.ne']
    nlinarith [norm_nonneg (naimarkComplement Φ hΦ hd hdm i)]
  have hΨ_tight : IsTight 𝕜 ((Fintype.card ι : ℝ) / ((Fintype.card ι - finrank 𝕜 E : ℕ) : ℝ))
      (naimarkComplement Φ hΦ hd hdm) := by
    have hU_pars : IsParseval 𝕜 (fun i ↦ U (projFrame Wᗮ i)) :=
      (isParseval_comp_linearIsometryEquiv_iff U (projFrame Wᗮ)).mpr (isParseval_projFrame Wᗮ)
    refine isTight_iff.mpr ⟨div_pos hm_pos hsub_pos, fun y ↦ ?_⟩
    simp_rw [hΨ_def, inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal,
      abs_of_pos hs_pos, mul_pow, hs_sq, ← Finset.mul_sum, isParseval_iff.mp hU_pars y]
  have hinner : ∀ i j : ι, i ≠ j →
      ((finrank 𝕜 (EuclideanSpace 𝕜 (Fin (Fintype.card ι - finrank 𝕜 E))) : ℕ) : 𝕜) *
          ⟪naimarkComplement Φ hΦ hd hdm i, naimarkComplement Φ hΦ hd hdm j⟫_𝕜 =
        -((finrank 𝕜 E : 𝕜) * ⟪Φ i, Φ j⟫_𝕜) := fun i j hij ↦ by
    have hW_inner : ⟪(projFrame W i : EuclideanSpace 𝕜 ι),
        (projFrame W j : EuclideanSpace 𝕜 ι)⟫_𝕜 =
        (((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) : ℝ) : 𝕜) * ⟪Φ i, Φ j⟫_𝕜 := by
      rw [coe_projFrame, coe_projFrame, starProjection_range_analysisIsometry hΦtilde i,
        starProjection_range_analysisIsometry hΦtilde j, V.inner_map_map, htilde_inner i j]
    have hproj_orth_inner :
        ⟪projFrame Wᗮ i, projFrame Wᗮ j⟫_𝕜 =
          -(((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) : ℝ) : 𝕜) * ⟪Φ i, Φ j⟫_𝕜 := by
      change ⟪(projFrame Wᗮ i : EuclideanSpace 𝕜 ι), (projFrame Wᗮ j : EuclideanSpace 𝕜 ι)⟫_𝕜 = _
      have heq := eq_neg_of_add_eq_zero_right (inner_projFrame_orthogonal W hij)
      rw [hW_inner] at heq
      simpa [neg_mul] using heq
    rw [hΨ_def, finrank_euclideanSpace_fin, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
      U.inner_map_map, hproj_orth_inner, ← mul_assoc (s : 𝕜), ← RCLike.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg hm_pos.le hsub_pos.le)]
    have hm_ne_k : (Fintype.card ι : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hsub_ne_k : ((Fintype.card ι - finrank 𝕜 E : ℕ) : 𝕜) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hdm).ne'
    rw [RCLike.ofReal_div, RCLike.ofReal_div, RCLike.ofReal_natCast, RCLike.ofReal_natCast,
      RCLike.ofReal_natCast]
    field_simp [hm_ne_k, hsub_ne_k]
  refine ⟨hΦ, isUnitNormTight_iff.mpr ⟨⟨_, hΨ_tight⟩, hΨ_unit⟩, ?_, hinner⟩
  rw [finrank_euclideanSpace_fin]
  omega

/-- Every FUNTF `Φ : ι → E` admits a Naimark complement in any finite-dimensional inner product
space `F` over `𝕜` satisfying `0 < finrank 𝕜 F` and `finrank 𝕜 E + finrank 𝕜 F = Fintype.card ι`.
-/
theorem exists_naimarkComplement {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] {Φ : ι → E} (hΦ : IsUnitNormTight 𝕜 Φ) (hdF : 0 < finrank 𝕜 F)
    (hdim : finrank 𝕜 E + finrank 𝕜 F = Fintype.card ι) :
    ∃ Ψ : ι → F, IsNaimarkComplement 𝕜 Φ Ψ := by
  have hdE : 0 < finrank 𝕜 E := by
    by_contra hle
    have hd0 : finrank 𝕜 E = 0 := Nat.eq_zero_of_not_pos hle
    have hsubE : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hemp : IsEmpty ι := ⟨fun i ↦ hΦ.isUnitNorm.ne_zero i (Subsingleton.elim (Φ i) 0)⟩
    have hcard0 : Fintype.card ι = 0 := Fintype.card_eq_zero
    omega
  have hdm : finrank 𝕜 E < Fintype.card ι := by omega
  let Ψ₀ := naimarkComplement Φ hΦ hdE hdm
  have hΨ₀ := isNaimarkComplement_naimarkComplement hΦ hdE hdm
  have hsub : Fintype.card ι - finrank 𝕜 E = finrank 𝕜 F := by omega
  let U : EuclideanSpace 𝕜 (Fin (Fintype.card ι - finrank 𝕜 E)) ≃ₗᵢ[𝕜] F :=
    (EuclideanSpace.basisFun (Fin (Fintype.card ι - finrank 𝕜 E)) 𝕜).equiv
      (stdOrthonormalBasis 𝕜 F) (finCongr hsub)
  refine ⟨fun i ↦ U (Ψ₀ i), ?_⟩
  exact (isNaimarkComplement_comp_linearIsometryEquiv_right_iff U Φ Ψ₀).mpr hΨ₀

end NaimarkConstruction

section CasazzaHaasDuality

private lemma oneGrassmannianCoherence_sub_le (𝕜 : Type*) [RCLike 𝕜] {d m : ℕ} (hd : 1 ≤ d)
    (hdm : d < m) :
    oneGrassmannianCoherence 𝕜 m (m - d) ≤
      (d : ℝ) / (m - d : ℝ) * oneGrassmannianCoherence 𝕜 m d := by
  obtain ⟨Φ, hΦ⟩ := exists_isOneGrassmannian_euclideanSpace 𝕜 hd hdm.le
  have hcohΦ : coherence 𝕜 Φ = oneGrassmannianCoherence 𝕜 m d := by
    have hiff := (isOneGrassmannian_iff_coherence_eq_oneGrassmannianCoherence
      (𝕜 := 𝕜) (E := EuclideanSpace 𝕜 (Fin d)) (ι := Fin m)
      (by simpa using hd) (by simpa using hdm.le) Φ).mp hΦ
    simpa using hiff.2
  have hdE : 0 < finrank 𝕜 (EuclideanSpace 𝕜 (Fin d)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hdF : 0 < finrank 𝕜 (EuclideanSpace 𝕜 (Fin (m - d))) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hdim : finrank 𝕜 (EuclideanSpace 𝕜 (Fin d)) +
      finrank 𝕜 (EuclideanSpace 𝕜 (Fin (m - d))) = Fintype.card (Fin m) := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Fintype.card_fin]
    omega
  obtain ⟨Ψ, hNC⟩ := exists_naimarkComplement (F := EuclideanSpace 𝕜 (Fin (m - d)))
    hΦ.isUnitNormTight hdF hdim
  have hle : oneGrassmannianCoherence 𝕜 m (m - d) ≤ coherence 𝕜 Ψ := by
    simpa [finrank_euclideanSpace_fin, Fintype.card_fin] using
      oneGrassmannianCoherence_le_coherence hNC.isUnitNormTight_right
  have hcohΨ : coherence 𝕜 Ψ = (d : ℝ) / (m - d : ℝ) * coherence 𝕜 Φ := by
    have heq := hNC.coherence_eq hdE hdF
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Nat.cast_sub hdm.le] at heq
    exact heq
  rw [hcohΨ, hcohΦ] at hle
  exact hle

/-- **Casazza--Haas optimal tight-frame coherence duality.** For `1 ≤ d < m`,
`oneGrassmannianCoherence 𝕜 m (m - d) = (d : ℝ) / (m - d : ℝ) * oneGrassmannianCoherence 𝕜 m d`.
-/
theorem oneGrassmannianCoherence_sub (𝕜 : Type*) [RCLike 𝕜] {d m : ℕ} (hd : 1 ≤ d)
    (hdm : d < m) :
    oneGrassmannianCoherence 𝕜 m (m - d) =
      (d : ℝ) / (m - d : ℝ) * oneGrassmannianCoherence 𝕜 m d := by
  have h1 := oneGrassmannianCoherence_sub_le 𝕜 hd hdm
  have hd' : 1 ≤ m - d := by omega
  have hdm' : m - d < m := by omega
  have h2 := oneGrassmannianCoherence_sub_le 𝕜 hd' hdm'
  rw [Nat.sub_sub_self hdm.le, Nat.cast_sub hdm.le, sub_sub_cancel] at h2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsub_pos : (0 : ℝ) < (m : ℝ) - d := sub_pos.mpr (Nat.cast_lt.mpr hdm)
  have hratio : 0 < (d : ℝ) / ((m : ℝ) - d) := div_pos hd_pos hsub_pos
  refine le_antisymm h1 ?_
  calc (d : ℝ) / ((m : ℝ) - d) * oneGrassmannianCoherence 𝕜 m d
      ≤ (d : ℝ) / ((m : ℝ) - d) *
          (((m : ℝ) - d) / d * oneGrassmannianCoherence 𝕜 m (m - d)) :=
        mul_le_mul_of_nonneg_left h2 hratio.le
    _ = oneGrassmannianCoherence 𝕜 m (m - d) := by field_simp [hd_pos.ne', hsub_pos.ne']

/-- **Casazza--Haas `1`-Grassmannian duality.** If `Φ : ι → E` and `Ψ : ι → F` are Naimark
complements with `0 < finrank 𝕜 E` and `0 < finrank 𝕜 F`, then `Φ` is `1`-Grassmannian if and
only if `Ψ` is `1`-Grassmannian. -/
theorem isOneGrassmannian_iff_of_isNaimarkComplement {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [Fintype ι] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (hdE : 0 < finrank 𝕜 E) (hdF : 0 < finrank 𝕜 F)
    {Φ : ι → E} {Ψ : ι → F} (h : IsNaimarkComplement 𝕜 Φ Ψ) :
    IsOneGrassmannian 𝕜 Φ ↔ IsOneGrassmannian 𝕜 Ψ := by
  have hdim := h.finrank_add
  have hdE_le : finrank 𝕜 E ≤ Fintype.card ι := by omega
  have hdF_le : finrank 𝕜 F ≤ Fintype.card ι := by omega
  have hlt : finrank 𝕜 E < Fintype.card ι := by omega
  have hF_eq : finrank 𝕜 F = Fintype.card ι - finrank 𝕜 E := by omega
  rw [isOneGrassmannian_iff_coherence_eq_oneGrassmannianCoherence hdE hdE_le Φ,
    isOneGrassmannian_iff_coherence_eq_oneGrassmannianCoherence hdF hdF_le Ψ]
  have hΦ := h.isUnitNormTight_left
  have hΨ := h.isUnitNormTight_right
  have hcoh := h.coherence_eq hdE hdF
  have hsub := oneGrassmannianCoherence_sub 𝕜 hdE hlt
  rw [← hF_eq, ← Nat.cast_sub hlt.le, ← hF_eq] at hsub
  have hdE_pos : (0 : ℝ) < finrank 𝕜 E := Nat.cast_pos.mpr hdE
  have hdF_pos : (0 : ℝ) < finrank 𝕜 F := Nat.cast_pos.mpr hdF
  have hc_ne : (finrank 𝕜 E : ℝ) / (finrank 𝕜 F : ℝ) ≠ 0 :=
    (div_pos hdE_pos hdF_pos).ne'
  refine ⟨fun ⟨_, heq⟩ ↦ ⟨hΨ, ?_⟩, fun ⟨_, heq⟩ ↦ ⟨hΦ, ?_⟩⟩
  · rw [hcoh, hsub, heq]
  · rw [hcoh, hsub] at heq
    exact mul_left_cancel₀ hc_ne heq

/-- For `1 ≤ m`, the zero-dimensional space `EuclideanSpace 𝕜 (Fin 0)` admits no `m`-element
FUNTF. -/
theorem funtfSet_fin_zero_eq_empty (𝕜 : Type*) [RCLike 𝕜] {m : ℕ} (hm : 1 ≤ m) :
    funtfSet 𝕜 (Fin m) (EuclideanSpace 𝕜 (Fin 0)) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun Φ hΦ ↦ ?_
  have hsub : Subsingleton (EuclideanSpace 𝕜 (Fin 0)) :=
    Module.finrank_zero_iff.mp (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := 0))
  exact (mem_funtfSet_iff.mp hΦ).isUnitNorm.ne_zero ⟨0, hm⟩ (Subsingleton.elim _ 0)

end CasazzaHaasDuality

end PaperLib.FiniteFrame
