module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import PaperLib.Analysis.Fourier.LogPotentialEnergy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Planar Logarithmic Signed-Energy Dirichlet Pairing Inequality

Under standard Lean axioms, this module proves the $L^2$ Plancherel / Sobolev pairing inequality
comparing the difference of integrals of a compactly supported $C^1$ test function against two
atomless compactly supported probability measures on $\mathbb{R}^2$ to the Dirichlet energy of the
test function and the signed logarithmic energy `PaperLib.Fourier.logSignedEnergy`.

## Main results

* `PaperLib.Fourier.abs_integral_sub_sq_le_dirichlet_mul_logSignedEnergy`: for compactly supported
  atomless probability measures $\mu_1, \mu_2$ on $\mathrm{EuclideanSpace}\ \mathbb{R}\
  (\mathrm{Fin}\ 2)$ with finite logarithmic energies and any $\psi \in C_c^1(\mathbb{R}^2)$,
  $$
  \left(\int \psi\,d\mu_1 - \int \psi\,d\mu_2\right)^2 \le \frac{1}{2\pi}
  \left(\int_{\mathbb{R}^2} \|\nabla \psi\|^2\,dx\right) I_{\log}(\mu_1 - \mu_2).
  $$

## References

* C. Favre and J. Rivera-Letelier, *Équidistribution quantitative des points de petite hauteur sur
  la droite projective*, Math. Ann. **335** (2006), 311–361.
* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015.
* Piyush Kumar Jha, R. Thangadurai, *On Lehmer's Problem*, arXiv:2610.33631 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace PaperLib.Fourier

section LogPairing

private lemma integral_ibp_single_coord {g : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg_diff : ∀ t : ℝ, HasDerivAt g (deriv g t) t)
    (hg_cont : Continuous (deriv g))
    (hg_supp : ∀ t : ℝ, M ≤ |t| → g t = 0) (ξj : ℝ) :
    ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξj : ℂ)) * deriv g t =
      2 * Real.pi * Complex.I * (ξj : ℂ) *
        ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξj : ℂ)) * g t := by
  let a : ℝ := -(M + 1)
  let b : ℝ := M + 1
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  let u : ℝ → ℂ := fun t ↦ Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξj : ℂ))
  let u' : ℝ → ℂ := fun t ↦ (-2 * Real.pi * Complex.I * (ξj : ℂ)) * u t
  have hu_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t := by
    intro t _
    have hp : HasDerivAt (fun s : ℝ ↦ (-2 * Real.pi * Complex.I * (ξj : ℂ)) * (s : ℂ))
        ((-2 * Real.pi * Complex.I * (ξj : ℂ)) * 1) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul _
    have hp' : HasDerivAt (fun s : ℝ ↦ -2 * Real.pi * Complex.I * (s : ℂ) * (ξj : ℂ))
        (-2 * Real.pi * Complex.I * (ξj : ℂ)) t := by
      convert hp using 1
      · ext s; ring
      · ring
    have hce := hp'.cexp
    convert hce using 1
    dsimp only [u, u']; ring
  have hu'_cont : Continuous u' := by dsimp only [u', u]; fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv (fun t _ ↦ hg_diff t)
    (hu'_cont.intervalIntegrable a b) (hg_cont.intervalIntegrable a b)
  have hga : g a = 0 :=
    hg_supp a (by dsimp only [a]; rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  have hgb : g b = 0 := hg_supp b (by dsimp only [b]; rw [abs_of_pos (by linarith)]; linarith)
  rw [hgb, hga, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hint_L : ∫ t : ℝ, u t * deriv g t = ∫ t in a..b, u t * deriv g t := by
    rw [intervalIntegral.integral_of_le hab]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    have hgt : M < |t| := by
      rcases le_or_gt t a with hta | hta
      · rw [abs_of_nonpos (by dsimp only [a] at hta; linarith)]; dsimp only [a] at hta; linarith
      · have htb : b < t := by by_contra hle; exact ht ⟨hta, not_lt.mp hle⟩
        rw [abs_of_pos (by dsimp only [b] at htb; linarith)]; dsimp only [b] at htb; linarith
    have hnhds : {s : ℝ | M < |s|} ∈ 𝓝 t := (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    have hzero : deriv g t = 0 :=
      ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun s hs ↦ hg_supp s (le_of_lt hs))).deriv
    rw [hzero, mul_zero]
  have hint_R : ∫ t : ℝ, u t * g t = ∫ t in a..b, u t * g t := by
    rw [intervalIntegral.integral_of_le hab]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    have hgt : M ≤ |t| := by
      rcases le_or_gt t a with hta | hta
      · rw [abs_of_nonpos (by dsimp only [a] at hta; linarith)]; dsimp only [a] at hta; linarith
      · have htb : b < t := by by_contra hle; exact ht ⟨hta, not_lt.mp hle⟩
        rw [abs_of_pos (by dsimp only [b] at htb; linarith)]; dsimp only [b] at htb; linarith
    rw [hg_supp t hgt, mul_zero]
  rw [hint_L, hint_R, hibp]
  have hu'_pull : (∫ t in a..b, u' t * g t) =
      (-2 * Real.pi * Complex.I * (ξj : ℂ)) * ∫ t in a..b, u t * g t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [u']; ring
  rw [hu'_pull]
  ring

private lemma ofReal_partial_integrable_and_memLp
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ_c1 : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ)
    (j : Fin 2) :
    Continuous (fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ))) ∧
      HasCompactSupport (fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ))) ∧
      Integrable (fun x ↦ ((fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ)) ∧
      MemLp (fun x ↦ ((fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hc : Continuous (fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ))) :=
    (hψ_c1.continuous_fderiv (by decide)).clm_apply continuous_const
  have hs : HasCompactSupport (fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ))) :=
    (hψ_supp.fderiv ℝ).comp_left (g := fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
      f (EuclideanSpace.single j (1 : ℝ))) rfl
  refine ⟨hc, hs,
    (Complex.continuous_ofReal.comp hc).integrable_of_hasCompactSupport
      (hs.comp_left Complex.ofReal_zero),
    (Complex.continuous_ofReal.comp hc).memLp_of_hasCompactSupport
      (hs.comp_left Complex.ofReal_zero)⟩

private lemma fourier_partial_deriv_eq {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ_c1 : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ)
    (j : Fin 2) (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ)) ξ =
      2 * Real.pi * Complex.I * (ξ j : ℂ) * 𝓕 (fun x ↦ (ψ x : ℂ)) ξ := by
  have hψ_diff : Differentiable ℝ ψ := hψ_c1.differentiable (by decide)
  have hψ_cont : Continuous ψ := hψ_c1.continuous
  obtain ⟨hψ_deriv_cont, _, hder_int, _⟩ := ofReal_partial_integrable_and_memLp hψ_c1 hψ_supp j
  obtain ⟨M0, hM0⟩ := hψ_supp.isCompact.isBounded.subset_closedBall 0
  let M : ℝ := max M0 1
  have hM1_nonneg : 0 ≤ M + 1 := by dsimp only [M]; linarith [le_max_right M0 1]
  have hsupp_M : ∀ x : EuclideanSpace ℝ (Fin 2), M < ‖x‖ → ψ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hx0 := Metric.mem_closedBall.mp (hM0 hmem)
      rw [dist_zero_right] at hx0
      linarith [le_max_left M0 1]
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ))
  have he_symm_mp : MeasurePreserving e.symm volume volume :=
    ((volume_preserving_piFinTwo (fun _ ↦ ℝ)).comp (PiLp.volume_preserving_ofLp (Fin 2))).symm
  have he_symm_apply (a b : ℝ) :
      e.symm (a, b) = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b] := by
    ext i; fin_cases i <;> rfl
  have he_symm_cont : Continuous (fun p : ℝ × ℝ ↦ e.symm p) := by
    rw [show (fun p : ℝ × ℝ ↦ e.symm p) =
        fun p ↦ p.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          p.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by
      ext p i; rw [he_symm_apply]; fin_cases i <;> simp]
    fun_prop
  have he_symm_inner (a b : ℝ) : ⟪e.symm (a, b), ξ⟫_ℝ = a * ξ 0 + b * ξ 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, he_symm_apply]; simp [RCLike.inner_apply]; ring
  let Fψ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) * (ψ x : ℂ)
  let Fd : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) *
      ((fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ)
  have hFψ_int : Integrable Fψ := by
    have hint : Integrable (fun x ↦ (ψ x : ℂ)) :=
      (Complex.continuous_ofReal.comp hψ_cont).integrable_of_hasCompactSupport
        (hψ_supp.comp_left Complex.ofReal_zero)
    refine hint.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp hψ_cont).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, show Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) =
      Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hFd_int : Integrable Fd :=
    hder_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp hψ_deriv_cont).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, show Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) =
          Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul])
  have hfour_eq (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
      𝓕 f ξ = ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) * f x := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul]; congr 2; push_cast; ring
  rw [hfour_eq, hfour_eq]
  change ∫ x : EuclideanSpace ℝ (Fin 2), Fd x =
    2 * Real.pi * Complex.I * (ξ j : ℂ) * ∫ x : EuclideanSpace ℝ (Fin 2), Fψ x
  rw [← he_symm_mp.integral_comp' Fd, ← he_symm_mp.integral_comp' Fψ]
  have he_symm_prod_mp : MeasurePreserving e.symm (volume.prod volume) volume := by
    simpa only [Measure.volume_eq_prod] using he_symm_mp
  have hFd_prod : Integrable (fun p : ℝ × ℝ ↦ Fd (e.symm p)) (volume.prod volume) :=
    (he_symm_prod_mp.integrable_comp_emb e.symm.measurableEmbedding).mpr hFd_int
  have hFψ_prod : Integrable (fun p : ℝ × ℝ ↦ Fψ (e.symm p)) (volume.prod volume) :=
    (he_symm_prod_mp.integrable_comp_emb e.symm.measurableEmbedding).mpr hFψ_int
  fin_cases j
  · rw [Measure.volume_eq_prod, integral_prod_symm _ hFd_prod, integral_prod_symm _ hFψ_prod,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    let cphase : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (y : ℂ) * (ξ 1 : ℂ))
    let g : ℝ → ℂ := fun t ↦ cphase * (ψ (e.symm (t, y)) : ℂ)
    have hline_diff (t : ℝ) : HasDerivAt (fun s : ℝ ↦ e.symm (s, y))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
      have hlin : (fun s : ℝ ↦ e.symm (s, y)) =
          fun s ↦ e.symm (0, y) + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext s i; rw [he_symm_apply, he_symm_apply]; fin_cases i <;> simp
      rw [hlin]
      have hd := ((hasDerivAt_id t).smul_const
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add (e.symm (0, y))
      simpa using hd
    have hg_deriv (t : ℝ) : HasDerivAt g
        (cphase * ((fderiv ℝ ψ (e.symm (t, y)) (EuclideanSpace.single 0 (1 : ℝ)) : ℝ) : ℂ)) t := by
      have hψ_t := (hψ_diff (e.symm (t, y))).hasFDerivAt.comp_hasDerivAt t (hline_diff t)
      have hψ_tc := hψ_t.ofReal_comp
      exact hψ_tc.const_mul cphase
    have hg_deriv_eq (t : ℝ) : deriv g t =
        cphase * ((fderiv ℝ ψ (e.symm (t, y)) (EuclideanSpace.single 0 (1 : ℝ)) : ℝ) : ℂ) :=
      (hg_deriv t).deriv
    have hg_cont : Continuous (deriv g) := by
      rw [funext hg_deriv_eq]
      exact continuous_const.mul (Complex.continuous_ofReal.comp
        (hψ_deriv_cont.comp (he_symm_cont.comp (continuous_id.prodMk continuous_const))))
    have hg_supp (t : ℝ) (ht : M + 1 ≤ |t|) : g t = 0 := by
      have hge : |t| ≤ ‖e.symm (t, y)‖ := by
        simpa [he_symm_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (e.symm (t, y)) 0
      simp [g, hsupp_M _ (lt_of_lt_of_le (by linarith) hge)]
    have hibp := integral_ibp_single_coord hM1_nonneg (fun t ↦ (hg_deriv_eq t) ▸ hg_deriv t)
      hg_cont hg_supp (ξ 0)
    have hL_eq : (fun t : ℝ ↦ Fd (e.symm (t, y))) = fun t : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ 0 : ℂ)) * deriv g t := by
      funext t; dsimp only [Fd]; rw [hg_deriv_eq t, he_symm_inner]
      simp only [Fin.isValue]; dsimp only [cphase]
      push_cast; rw [mul_add, Complex.exp_add]; ring
    have hR_eq : (fun t : ℝ ↦ Fψ (e.symm (t, y))) = fun t : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ 0 : ℂ)) * g t := by
      funext t; dsimp only [Fψ, g, cphase]; rw [he_symm_inner]
      simp only [Fin.isValue]; push_cast; rw [mul_add, Complex.exp_add]; ring
    dsimp only
    rw [hL_eq, hR_eq, hibp]
    simp only [Fin.isValue]; rfl
  · rw [Measure.volume_eq_prod, integral_prod _ hFd_prod, integral_prod _ hFψ_prod,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    let cphase : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ 0 : ℂ))
    let g : ℝ → ℂ := fun t ↦ cphase * (ψ (e.symm (x, t)) : ℂ)
    have hline_diff (t : ℝ) : HasDerivAt (fun s : ℝ ↦ e.symm (x, s))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
      have hlin : (fun s : ℝ ↦ e.symm (x, s)) =
          fun s ↦ e.symm (x, 0) + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext s i; rw [he_symm_apply, he_symm_apply]; fin_cases i <;> simp
      rw [hlin]
      have hd := ((hasDerivAt_id t).smul_const
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add (e.symm (x, 0))
      simpa using hd
    have hg_deriv (t : ℝ) : HasDerivAt g
        (cphase * ((fderiv ℝ ψ (e.symm (x, t)) (EuclideanSpace.single 1 (1 : ℝ)) : ℝ) : ℂ)) t := by
      have hψ_t := (hψ_diff (e.symm (x, t))).hasFDerivAt.comp_hasDerivAt t (hline_diff t)
      have hψ_tc := hψ_t.ofReal_comp
      exact hψ_tc.const_mul cphase
    have hg_deriv_eq (t : ℝ) : deriv g t =
        cphase * ((fderiv ℝ ψ (e.symm (x, t)) (EuclideanSpace.single 1 (1 : ℝ)) : ℝ) : ℂ) :=
      (hg_deriv t).deriv
    have hg_cont : Continuous (deriv g) := by
      rw [funext hg_deriv_eq]
      exact continuous_const.mul (Complex.continuous_ofReal.comp
        (hψ_deriv_cont.comp (he_symm_cont.comp (continuous_const.prodMk continuous_id))))
    have hg_supp (t : ℝ) (ht : M + 1 ≤ |t|) : g t = 0 := by
      have hge : |t| ≤ ‖e.symm (x, t)‖ := by
        simpa [he_symm_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (e.symm (x, t)) 1
      simp [g, hsupp_M _ (lt_of_lt_of_le (by linarith) hge)]
    have hibp := integral_ibp_single_coord hM1_nonneg (fun t ↦ (hg_deriv_eq t) ▸ hg_deriv t)
      hg_cont hg_supp (ξ 1)
    have hL_eq : (fun t : ℝ ↦ Fd (e.symm (x, t))) = fun t : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ 1 : ℂ)) * deriv g t := by
      funext t; dsimp only [Fd]; rw [hg_deriv_eq t, he_symm_inner]
      simp only [Fin.isValue]; dsimp only [cphase]
      push_cast; rw [mul_add, Complex.exp_add]; ring
    have hR_eq : (fun t : ℝ ↦ Fψ (e.symm (x, t))) = fun t : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ 1 : ℂ)) * g t := by
      funext t; dsimp only [Fψ, g, cphase]; rw [he_symm_inner]
      simp only [Fin.isValue]; push_cast; rw [mul_add, Complex.exp_add]; ring
    dsimp only
    rw [hL_eq, hR_eq, hibp]
    simp only [Fin.isValue]; rfl

private def gaussianKernel2D' (h : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi * h ^ 2)⁻¹ * Real.exp (-‖u‖ ^ 2 / (2 * h ^ 2))

private lemma integrable_exp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-b * ‖v‖ ^ 2)) := by
  have hbc : 0 < (b : ℂ).re := by rw [Complex.ofReal_re]; exact hb
  have hint := Complex.reCLM.integrable_comp
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin 2)) hbc 0 0)
  convert hint using 1
  ext v
  simp only [Complex.reCLM_apply, zero_mul, add_zero, neg_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    Complex.ofReal_re]

private lemma integrable_gaussianKernel2D' {h : ℝ} (hh : 0 < h) :
    Integrable (gaussianKernel2D' h) (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hint := (integrable_exp_neg_mul_sq_norm (b := (2 * h ^ 2)⁻¹) (by positivity)).const_mul
    (2 * Real.pi * h ^ 2)⁻¹
  convert hint using 1
  ext v
  dsimp only [gaussianKernel2D']
  congr 2; ring

private lemma integral_gaussianKernel2D' {h : ℝ} (hh : 0 < h) :
    ∫ u : EuclideanSpace ℝ (Fin 2), gaussianKernel2D' h u = 1 := by
  have hint := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin 2))
    (b := (2 * h ^ 2)⁻¹) (by positivity)
  rw [finrank_euclideanSpace_fin] at hint
  rw [show (fun u : EuclideanSpace ℝ (Fin 2) ↦ gaussianKernel2D' h u) =
      fun u ↦ (2 * Real.pi * h ^ 2)⁻¹ * Real.exp (-(2 * h ^ 2)⁻¹ * ‖u‖ ^ 2) by
    ext u; dsimp only [gaussianKernel2D']; congr 2; ring, integral_const_mul, hint]
  norm_num; field_simp [Real.pi_ne_zero, hh.ne']

private lemma gaussianKernel2D'_nonneg (h : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ gaussianKernel2D' h u := by
  dsimp only [gaussianKernel2D']; positivity

private lemma gaussianKernel2D'_le {h : ℝ} (hh : 0 < h) (u : EuclideanSpace ℝ (Fin 2)) :
    gaussianKernel2D' h u ≤ (2 * Real.pi * h ^ 2)⁻¹ := by
  dsimp only [gaussianKernel2D']
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private lemma integrable_prod_gaussianKernel2D'
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 < h) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      gaussianKernel2D' h (p.1 - p.2)) (volume.prod ν) := by
  have hcont_k : Continuous (gaussianKernel2D' h) := by
    change Continuous fun u ↦ (2 * Real.pi * h ^ 2)⁻¹ * Real.exp (-‖u‖ ^ 2 / (2 * h ^ 2))
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        gaussianKernel2D' h (p.1 - p.2)) (volume.prod ν) :=
    (hcont_k.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  refine ⟨ae_of_all _ fun y ↦ (integrable_gaussianKernel2D' hh).comp_sub_right y, ?_⟩
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∫ x, ‖gaussianKernel2D' h (x - y)‖) =
      fun _ ↦ (1 : ℝ) by
    ext y
    rw [show (fun x ↦ ‖gaussianKernel2D' h (x - y)‖) = fun x ↦ gaussianKernel2D' h (x - y) by
      ext x; rw [Real.norm_of_nonneg (gaussianKernel2D'_nonneg h _)],
      integral_sub_right_eq_self (gaussianKernel2D' h) y, integral_gaussianKernel2D' hh]]
  exact integrable_const 1

private def smoothedDiff (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∫ y, gaussianKernel2D' h (x - y) ∂μ₁) - ∫ y, gaussianKernel2D' h (x - y) ∂μ₂

private lemma smoothedDiff_integrable_and_memLp
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {h : ℝ} (hh : 0 < h) :
    Integrable (smoothedDiff μ₁ μ₂ h) ∧
      MemLp (smoothedDiff μ₁ μ₂ h) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hw_int (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ν] :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∫ y, gaussianKernel2D' h (x - y) ∂ν) :=
    (integrable_prod_gaussianKernel2D' ν hh).integral_prod_left
  have hw_bound (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ν] (x) :
      |∫ y, gaussianKernel2D' h (x - y) ∂ν| ≤ (2 * Real.pi * h ^ 2)⁻¹ := by
    calc |∫ y, gaussianKernel2D' h (x - y) ∂ν|
        ≤ ∫ y, |gaussianKernel2D' h (x - y)| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _, (2 * Real.pi * h ^ 2)⁻¹ ∂ν :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
            (ae_of_all _ fun y ↦ by
              dsimp only
              rw [abs_of_nonneg (gaussianKernel2D'_nonneg h (x - y))]
              exact gaussianKernel2D'_le hh _)
      _ = (2 * Real.pi * h ^ 2)⁻¹ := by simp [integral_const, Measure.real_def]
  have hsm_int : Integrable (smoothedDiff μ₁ μ₂ h) := (hw_int μ₁).sub (hw_int μ₂)
  refine ⟨hsm_int, (memLp_two_iff_integrable_sq hsm_int.aestronglyMeasurable).mpr
    ((hsm_int.norm.const_mul (2 * (2 * Real.pi * h ^ 2)⁻¹)).mono'
      (hsm_int.aestronglyMeasurable.pow 2) (ae_of_all _ fun x ↦ ?_))⟩
  have hbd : |smoothedDiff μ₁ μ₂ h x| ≤ 2 * (2 * Real.pi * h ^ 2)⁻¹ := by
    dsimp only [smoothedDiff]
    linarith [abs_sub (∫ y, gaussianKernel2D' h (x - y) ∂μ₁)
      (∫ y, gaussianKernel2D' h (x - y) ∂μ₂), hw_bound μ₁ x, hw_bound μ₂ x]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, ← abs_mul_abs_self, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

private lemma fourier_smoothedDiff
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {h : ℝ} (hh : 0 < h) (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (smoothedDiff μ₁ μ₂ h x : ℂ)) ξ =
      Complex.exp (-2 * Real.pi ^ 2 * h ^ 2 * (‖ξ‖ ^ 2 : ℂ)) *
        (measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ) := by
  let b : ℂ := (((2 * h ^ 2)⁻¹ : ℝ) : ℂ)
  have hb : 0 < b.re := by dsimp only [b]; rw [Complex.ofReal_re]; positivity
  have hfg := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin 2)) hb ξ
  rw [finrank_euclideanSpace_fin, Real.fourier_eq'] at hfg
  have hfour_k : 𝓕 (fun u : EuclideanSpace ℝ (Fin 2) ↦ (gaussianKernel2D' h u : ℂ)) ξ =
      Complex.exp (-2 * Real.pi ^ 2 * h ^ 2 * (‖ξ‖ ^ 2 : ℂ)) := by
    rw [Real.fourier_eq', show (fun u : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (↑(-2 * Real.pi * ⟪u, ξ⟫_ℝ) * Complex.I) • (gaussianKernel2D' h u : ℂ)) =
        fun u ↦ ((2 * Real.pi * h ^ 2)⁻¹ : ℂ) *
          (Complex.exp (↑(-2 * Real.pi * ⟪u, ξ⟫_ℝ) * Complex.I) • Complex.exp (-b * ↑‖u‖ ^ 2)) by
      ext u; dsimp only [gaussianKernel2D', b]
      rw [smul_eq_mul, smul_eq_mul, Complex.ofReal_mul (2 * Real.pi * h ^ 2)⁻¹, Complex.ofReal_exp]
      push_cast; rw [mul_left_comm]; congr 2; field_simp [Complex.ofReal_ne_zero.mpr hh.ne'],
      integral_const_mul, hfg]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    dsimp only [b]; push_cast
    rw [show ((2 : ℂ) / 2 : ℂ) = 1 by norm_num, Complex.cpow_one, ← mul_assoc,
      show ((2 * (Real.pi : ℂ) * (h : ℂ) ^ 2)⁻¹) * ((Real.pi : ℂ) / (2 * (h : ℂ) ^ 2)⁻¹) = 1 by
        field_simp [hpi, hh_c], one_mul]
    congr 1; field_simp [hpi, hh_c]
  have hcont_k : Continuous (gaussianKernel2D' h) := by
    change Continuous fun u ↦ (2 * Real.pi * h ^ 2)⁻¹ * Real.exp (-‖u‖ ^ 2 / (2 * h ^ 2))
    fun_prop
  have hw_four (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ν] :
      𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ((∫ y, gaussianKernel2D' h (x - y) ∂ν : ℝ) : ℂ)) ξ =
        Complex.exp (-2 * Real.pi ^ 2 * h ^ 2 * (‖ξ‖ ^ 2 : ℂ)) *
          measureFourierTransform ν ξ := by
    have hint_y (x : EuclideanSpace ℝ (Fin 2)) :
        Integrable (fun y ↦ gaussianKernel2D' h (x - y)) ν :=
      (integrable_const (2 * Real.pi * h ^ 2)⁻¹).mono'
        (hcont_k.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (gaussianKernel2D'_nonneg h _)]; exact gaussianKernel2D'_le hh _)
    have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-2 * Real.pi * Complex.I * ⟪p.1, ξ⟫_ℝ) *
          (gaussianKernel2D' h (p.1 - p.2) : ℂ)) (volume.prod ν) := by
      refine (integrable_prod_gaussianKernel2D' ν hh).norm.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (Complex.continuous_ofReal.comp
            (hcont_k.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ by
          rw [norm_mul, show Complex.exp (-2 * Real.pi * Complex.I * ⟪p.1, ξ⟫_ℝ) =
            Complex.exp (((-2 * Real.pi * ⟪p.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
    rw [Real.fourier_eq']
    have hfx : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I) •
          ((∫ y, gaussianKernel2D' h (x - y) ∂ν : ℝ) : ℂ)) =
        fun x ↦ ∫ y, Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) *
          (gaussianKernel2D' h (x - y) : ℂ) ∂ν := by
      ext x
      rw [smul_eq_mul, ← Complex.ofRealCLM_apply (∫ y, gaussianKernel2D' h (x - y) ∂ν),
        ← Complex.ofRealCLM.integral_comp_comm (hint_y x), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [Complex.ofRealCLM_apply]; congr 2; push_cast; ring
    rw [hfx, integral_integral_swap hint_prod]
    have hinner_eq (y : EuclideanSpace ℝ (Fin 2)) :
        (∫ x : EuclideanSpace ℝ (Fin 2),
          Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) *
            (gaussianKernel2D' h (x - y) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * ⟪y, ξ⟫_ℝ) *
            Complex.exp (-2 * Real.pi ^ 2 * h ^ 2 * (‖ξ‖ ^ 2 : ℂ)) := by
      have hshift : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) *
            (gaussianKernel2D' h (x - y) : ℂ)) =
          fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * ⟪y, ξ⟫_ℝ) *
            (Complex.exp (-2 * Real.pi * Complex.I * ⟪x - y, ξ⟫_ℝ) *
              (gaussianKernel2D' h (x - y) : ℂ)) := by
        ext x
        have hadd : ⟪x, ξ⟫_ℝ = ⟪x - y, ξ⟫_ℝ + ⟪y, ξ⟫_ℝ := by rw [← inner_add_left, sub_add_cancel]
        rw [hadd]; push_cast; rw [mul_add, Complex.exp_add]; ring
      rw [hshift, integral_const_mul, integral_sub_right_eq_self
        (fun u : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (-2 * Real.pi * Complex.I * ⟪u, ξ⟫_ℝ) *
          (gaussianKernel2D' h u : ℂ)) y, ← hfour_k, Real.fourier_eq']
      congr 1
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only; rw [smul_eq_mul]; congr 2; push_cast; ring
    simp_rw [hinner_eq, integral_mul_const, measureFourierTransform_def, mul_comm]
  have hw_cint (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ν] :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((∫ y, gaussianKernel2D' h (x - y) ∂ν : ℝ) : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integrable_comp (integrable_prod_gaussianKernel2D' ν hh).integral_prod_left
  have hc1 := hw_cint μ₁
  have hc2 := hw_cint μ₂
  have hce : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I)) := by fun_prop
  have hsub : 𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (smoothedDiff μ₁ μ₂ h x : ℂ)) ξ =
      𝓕 (fun x ↦ ((∫ y, gaussianKernel2D' h (x - y) ∂μ₁ : ℝ) : ℂ)) ξ -
        𝓕 (fun x ↦ ((∫ y, gaussianKernel2D' h (x - y) ∂μ₂ : ℝ) : ℂ)) ξ := by
    simp only [Real.fourier_eq', smoothedDiff, Complex.ofReal_sub, smul_sub]
    exact integral_sub
      (hc1.norm.mono' (hce.aestronglyMeasurable.smul hc1.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]))
      (hc2.norm.mono' (hce.aestronglyMeasurable.smul hc2.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]))
  rw [hsub, hw_four μ₁, hw_four μ₂]
  ring

private lemma smoothed_pairing_sq_le
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [NoAtoms μ₁] [NoAtoms μ₂]
    {R : ℝ} (hR : 0 < R)
    (hsupp₁ : μ₁ (Metric.closedBall 0 R)ᶜ = 0) (hsupp₂ : μ₂ (Metric.closedBall 0 R)ᶜ = 0)
    (hint₁₁ : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) (μ₁.prod μ₁))
    (hint₁₂ : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) (μ₁.prod μ₂))
    (hint₂₂ : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) (μ₂.prod μ₂))
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ_c1 : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ)
    {h : ℝ} (hh : 0 < h) :
    (∫ x : EuclideanSpace ℝ (Fin 2), ψ x * smoothedDiff μ₁ μ₂ h x) ^ 2 ≤
      (2 * Real.pi)⁻¹ * (∫ x : EuclideanSpace ℝ (Fin 2),
        ∑ j : Fin 2, (fderiv ℝ ψ x (EuclideanSpace.single j 1)) ^ 2) *
        logSignedEnergy μ₁ μ₂ := by
  have hlog := logSignedEnergy_fourier_lintegral μ₁ μ₂ hR hsupp₁ hsupp₂ hint₁₁ hint₁₂ hint₂₂
  have hψ_cont : Continuous ψ := hψ_c1.continuous
  have hψ_mem2 : MemLp (fun x ↦ (ψ x : ℂ)) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    (Complex.continuous_ofReal.comp hψ_cont).memLp_of_hasCompactSupport
      (hψ_supp.comp_left Complex.ofReal_zero)
  have hψ_int : Integrable (fun x ↦ (ψ x : ℂ)) :=
    (Complex.continuous_ofReal.comp hψ_cont).integrable_of_hasCompactSupport
      (hψ_supp.comp_left Complex.ofReal_zero)
  obtain ⟨hw_int_r, hw_mem2_r⟩ := smoothedDiff_integrable_and_memLp μ₁ μ₂ hh
  have hw_mem2 : MemLp (fun x ↦ (smoothedDiff μ₁ μ₂ h x : ℂ)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.comp_memLp' hw_mem2_r
  have hw_int : Integrable (fun x ↦ (smoothedDiff μ₁ μ₂ h x : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integrable_comp hw_int_r
  have hinner_lp := Lp.inner_fourier_eq (hψ_mem2.toLp _) (hw_mem2.toLp _)
  have hinner_L : RCLike.re ⟪hψ_mem2.toLp _, hw_mem2.toLp _⟫_ℂ =
      ∫ x : EuclideanSpace ℝ (Fin 2), ψ x * smoothedDiff μ₁ μ₂ h x := by
    rw [L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hψ_mem2.coeFn_toLp, hw_mem2.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply]; simp; ring
  have hinner_R : ⟪𝓕 (hψ_mem2.toLp _), 𝓕 (hw_mem2.toLp _)⟫_ℂ =
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        ⟪𝓕 (fun x ↦ (ψ x : ℂ)) ξ,
          𝓕 (fun x ↦ (smoothedDiff μ₁ μ₂ h x : ℂ)) ξ⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ_int.coeFn_fourier_toLp hψ_mem2,
      hw_int.coeFn_fourier_toLp hw_mem2] with ξ hξ1 hξ2
    rw [hξ1, hξ2]
  have hnorm_pair : |∫ x : EuclideanSpace ℝ (Fin 2), ψ x * smoothedDiff μ₁ μ₂ h x| ≤
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        ‖𝓕 (fun x ↦ (ψ x : ℂ)) ξ‖ * ‖𝓕 (fun x ↦ (smoothedDiff μ₁ μ₂ h x : ℂ)) ξ‖ := by
    rw [← hinner_L, ← hinner_lp, hinner_R]
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, norm_mul, Complex.norm_conj, mul_comm]
  let gradSq : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
    ∑ j : Fin 2, ‖𝓕 (fun x ↦ ((fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ)) ξ‖ ^ 2
  have hj_pl (j : Fin 2) :
      Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          ‖𝓕 (fun x ↦ ((fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ)) ξ‖ ^ 2) ∧
        ∫ ξ : EuclideanSpace ℝ (Fin 2),
            ‖𝓕 (fun x ↦ ((fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ)) ξ‖ ^ 2 =
          ∫ x : EuclideanSpace ℝ (Fin 2), (fderiv ℝ ψ x (EuclideanSpace.single j 1)) ^ 2 := by
    obtain ⟨_, _, hint, h2⟩ := ofReal_partial_integrable_and_memLp hψ_c1 hψ_supp j
    have hf2 := (hint.memLp_fourier_two h2).norm
    have hpl : ‖𝓕 (h2.toLp _)‖ ^ 2 = ‖h2.toLp _‖ ^ 2 := by rw [Lp.norm_fourier_eq]
    have hnorm_sq_eq (u : Lp (α := EuclideanSpace ℝ (Fin 2)) ℂ 2 volume) :
        ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
      rw [(inner_self_eq_norm_sq (𝕜 := ℂ) u).symm, L2.inner_def,
        ← integral_re (L2.integrable_inner u u)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (u x))
    rw [hnorm_sq_eq, hnorm_sq_eq] at hpl
    have hL : ∫ ξ, ‖(𝓕 (h2.toLp _) : Lp ℂ 2 volume) ξ‖ ^ 2 = ∫ ξ,
        ‖𝓕 (fun x ↦ ((fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ)) ξ‖ ^ 2 :=
      integral_congr_ae ((hint.coeFn_fourier_toLp h2).mono fun _ hξ ↦ congrArg (‖·‖ ^ 2) hξ)
    have hR : ∫ x, ‖(h2.toLp _) x‖ ^ 2 =
        ∫ x, (fderiv ℝ ψ x (EuclideanSpace.single j 1)) ^ 2 :=
      integral_congr_ae (h2.coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    exact ⟨(memLp_two_iff_integrable_sq hf2.aestronglyMeasurable).mp hf2,
      hL.symm.trans (hpl.trans hR)⟩
  have hgrad_int : Integrable gradSq := by
    dsimp only [gradSq]; simp_rw [Fin.sum_univ_two]; exact (hj_pl 0).1.add (hj_pl 1).1
  have hgrad_pl : ∫ ξ : EuclideanSpace ℝ (Fin 2), gradSq ξ =
      ∫ x : EuclideanSpace ℝ (Fin 2),
        ∑ j : Fin 2, (fderiv ℝ ψ x (EuclideanSpace.single j 1)) ^ 2 := by
    have hxr (j : Fin 2) : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (fderiv ℝ ψ x (EuclideanSpace.single j 1)) ^ 2) := by
      obtain ⟨hc, hs, _, _⟩ := ofReal_partial_integrable_and_memLp hψ_c1 hψ_supp j
      have hs2 : HasCompactSupport (fun x ↦ (fderiv ℝ ψ x (EuclideanSpace.single j 1)) ^ 2) :=
        hs.comp_left (g := fun y : ℝ ↦ y ^ 2) (by norm_num)
      exact (hc.pow 2).integrable_of_hasCompactSupport hs2
    dsimp only [gradSq]; simp_rw [Fin.sum_univ_two]
    rw [integral_add (hj_pl 0).1 (hj_pl 1).1, integral_add (hxr 0) (hxr 1),
      (hj_pl 0).2, (hj_pl 1).2]
  let logSpec : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
    ‖ξ‖ ^ (-2 : ℝ) * ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖ ^ 2
  have hlogSpec_int : Integrable logSpec := by
    refine ⟨((continuous_norm.measurable.pow_const (-2 : ℝ)).mul
      (((continuous_measureFourierTransform μ₁).sub
        (continuous_measureFourierTransform μ₂)).norm.pow 2).measurable).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (∫⁻ ξ, ‖logSpec ξ‖ₑ) = ∫⁻ ξ, ENNReal.ofReal (logSpec ξ) from
      lintegral_congr_ae (ae_of_all _ fun ξ ↦ by
        dsimp only [logSpec]; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]),
      hlog.2]
    exact ENNReal.ofReal_lt_top
  have hlogSpec_val : ∫ ξ : EuclideanSpace ℝ (Fin 2), logSpec ξ =
      2 * Real.pi * logSignedEnergy μ₁ μ₂ := by
    have heq := ofReal_integral_eq_lintegral_ofReal hlogSpec_int
      (ae_of_all _ fun _ ↦ by dsimp only [logSpec]; positivity)
    rw [hlog.2] at heq
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ by dsimp only [logSpec]; positivity)
      (mul_nonneg (by positivity) hlog.1)).mp heq
  have hgrad_rel (ξ : EuclideanSpace ℝ (Fin 2)) :
      gradSq ξ = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (fun x ↦ (ψ x : ℂ)) ξ‖ ^ 2 := by
    dsimp only [gradSq]
    simp_rw [fourier_partial_deriv_eq hψ_c1 hψ_supp _ ξ, norm_mul, mul_pow]
    rw [← Finset.sum_mul, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hc4 : ‖(2 : ℂ)‖ ^ 2 * ‖(Real.pi : ℂ)‖ ^ 2 * ‖Complex.I‖ ^ 2 = 4 * Real.pi ^ 2 := by
      rw [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]; norm_num
    have hn0 : ‖((ξ 0 : ℝ) : ℂ)‖ ^ 2 = (ξ.ofLp 0) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hn1 : ‖((ξ 1 : ℝ) : ℂ)‖ ^ 2 = (ξ.ofLp 1) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h4 : ‖(2 : ℂ)‖ ^ 2 * ‖(Real.pi : ℂ)‖ ^ 2 * ‖Complex.I‖ ^ 2 *
          ‖((ξ 0 : ℝ) : ℂ)‖ ^ 2 +
        ‖(2 : ℂ)‖ ^ 2 * ‖(Real.pi : ℂ)‖ ^ 2 * ‖Complex.I‖ ^ 2 * ‖((ξ 1 : ℝ) : ℂ)‖ ^ 2 =
        4 * Real.pi ^ 2 * (ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2) := by
      rw [hn0, hn1, ← mul_add, hc4]
    have hnorm0 : ‖ξ.ofLp 0‖ ^ 2 = ξ.ofLp 0 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have hnorm1 : ‖ξ.ofLp 1‖ ^ 2 = ξ.ofLp 1 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    simp only [Fin.isValue] at *
    rw [hnorm0, hnorm1]
    have hlhs : ‖(2 : ℂ)‖ ^ 2 * ‖(Real.pi : ℂ)‖ ^ 2 * ‖Complex.I‖ ^ 2 * ‖(ξ 0 : ℂ)‖ ^ 2 +
        ‖(2 : ℂ)‖ ^ 2 * ‖(Real.pi : ℂ)‖ ^ 2 * ‖Complex.I‖ ^ 2 * ‖(ξ 1 : ℂ)‖ ^ 2 =
        4 * Real.pi ^ 2 * (ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2) := h4
    rw [hlhs]
  have hsm_four_le (ξ : EuclideanSpace ℝ (Fin 2)) :
      ‖𝓕 (fun x ↦ (smoothedDiff μ₁ μ₂ h x : ℂ)) ξ‖ ≤
        ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖ := by
    rw [fourier_smoothedDiff μ₁ μ₂ hh ξ, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [show (-2 * (Real.pi : ℂ) ^ 2 * (h : ℂ) ^ 2 * (‖ξ‖ ^ 2 : ℂ)) =
      ((-2 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) (sq_nonneg h)) (sq_nonneg ‖ξ‖))
  have hf1_aem : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖𝓕 (fun x ↦ (ψ x : ℂ)) ξ‖ * ‖ξ‖) :=
    ((hψ_int.memLp_fourier_two hψ_mem2).aestronglyMeasurable.norm).mul
      continuous_norm.aestronglyMeasurable
  have hf1 : MemLp (fun ξ ↦ ‖𝓕 (fun x ↦ (ψ x : ℂ)) ξ‖ * ‖ξ‖) 2 volume := by
    refine (memLp_two_iff_integrable_sq hf1_aem).mpr
      ((hgrad_int.const_mul (4 * Real.pi ^ 2)⁻¹).mono' (hf1_aem.pow 2) (ae_of_all _ fun ξ ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, hgrad_rel ξ]
    field_simp [Real.pi_ne_zero]; exact le_rfl
  have hf2_aem : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ‖ξ‖ ^ (-1 : ℝ) * ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖) :=
    ((continuous_norm.measurable.pow_const (-1 : ℝ)).mul
      ((continuous_measureFourierTransform μ₁).sub
        (continuous_measureFourierTransform μ₂)).norm.measurable).aestronglyMeasurable
  have hf2 : MemLp (fun ξ ↦ ‖ξ‖ ^ (-1 : ℝ) *
      ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖) 2 volume := by
    refine (memLp_two_iff_integrable_sq hf2_aem).mpr (hlogSpec_int.mono' (hf2_aem.pow 2)
      (ae_of_all _ fun ξ ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    dsimp only [logSpec]
    rw [← Real.rpow_two (‖ξ‖ ^ (-1 : ℝ)), ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hpoint_le : ∀ᵐ ξ : EuclideanSpace ℝ (Fin 2),
      ‖𝓕 (fun x ↦ (ψ x : ℂ)) ξ‖ * ‖𝓕 (fun x ↦ (smoothedDiff μ₁ μ₂ h x : ℂ)) ξ‖ ≤
        (‖𝓕 (fun x ↦ (ψ x : ℂ)) ξ‖ * ‖ξ‖) *
          (‖ξ‖ ^ (-1 : ℝ) * ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖) := by
    refine (by simp [ae_iff] : ∀ᵐ ξ : EuclideanSpace ℝ (Fin 2), ξ ≠ 0).mono fun ξ hξ ↦ ?_
    have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [show (‖𝓕 (fun x ↦ (ψ x : ℂ)) ξ‖ * ‖ξ‖) * (‖ξ‖ ^ (-1 : ℝ) *
          ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖) =
        ‖𝓕 (fun x ↦ (ψ x : ℂ)) ξ‖ *
          ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖ by
      rw [Real.rpow_neg_one, mul_assoc, ← mul_assoc ‖ξ‖, mul_inv_cancel₀ hnorm_pos.ne', one_mul]]
    exact mul_le_mul_of_nonneg_left (hsm_four_le ξ) (norm_nonneg _)
  have hint_prod_four := hf1.integrable_mul hf2
  have hf1' : MemLp (fun ξ ↦ ‖𝓕 (fun x ↦ (ψ x : ℂ)) ξ‖ * ‖ξ‖) (ENNReal.ofReal 2) volume := by
    simpa only [ENNReal.ofReal_ofNat] using hf1
  have hf2' : MemLp (fun ξ ↦ ‖ξ‖ ^ (-1 : ℝ) *
      ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖) (ENNReal.ofReal 2) volume := by
    simpa only [ENNReal.ofReal_ofNat] using hf2
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) Real.HolderConjugate.two_two
    (ae_of_all _ fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))
    hf1' hf2'
  have hsq1 : (∫ ξ : EuclideanSpace ℝ (Fin 2), (‖𝓕 (fun x ↦ (ψ x : ℂ)) ξ‖ * ‖ξ‖) ^ (2 : ℝ)) =
      (4 * Real.pi ^ 2)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin 2),
        ∑ j : Fin 2, (fderiv ℝ ψ x (EuclideanSpace.single j 1)) ^ 2 := by
    rw [← hgrad_pl, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [Real.rpow_two, mul_pow, hgrad_rel ξ]
    field_simp [Real.pi_ne_zero]
  have hsq2 : (∫ ξ : EuclideanSpace ℝ (Fin 2), (‖ξ‖ ^ (-1 : ℝ) *
        ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖) ^ (2 : ℝ)) =
      2 * Real.pi * logSignedEnergy μ₁ μ₂ := by
    rw [← hlogSpec_val]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [Real.rpow_two, mul_pow]
    dsimp only [logSpec]
    rw [← Real.rpow_two (‖ξ‖ ^ (-1 : ℝ)), ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hhint_lhs : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ‖𝓕 (fun x ↦ (ψ x : ℂ)) ξ‖ * ‖𝓕 (fun x ↦ (smoothedDiff μ₁ μ₂ h x : ℂ)) ξ‖) :=
    (hψ_int.memLp_fourier_two hψ_mem2).norm.integrable_mul
      (hw_int.memLp_fourier_two hw_mem2).norm
  have habs_le : |∫ x : EuclideanSpace ℝ (Fin 2), ψ x * smoothedDiff μ₁ μ₂ h x| ≤
      ((4 * Real.pi ^ 2)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin 2),
          ∑ j : Fin 2, (fderiv ℝ ψ x (EuclideanSpace.single j 1)) ^ 2) ^ (1 / 2 : ℝ) *
        (2 * Real.pi * logSignedEnergy μ₁ μ₂) ^ (1 / 2 : ℝ) := by
    refine hnorm_pair.trans ((integral_mono_ae hhint_lhs hint_prod_four hpoint_le).trans ?_)
    calc ∫ ξ : EuclideanSpace ℝ (Fin 2),
          (‖𝓕 (fun x ↦ (ψ x : ℂ)) ξ‖ * ‖ξ‖) *
            (‖ξ‖ ^ (-1 : ℝ) * ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖)
        ≤ (∫ ξ, (‖𝓕 (fun x ↦ (ψ x : ℂ)) ξ‖ * ‖ξ‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∫ ξ, (‖ξ‖ ^ (-1 : ℝ) *
              ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖) ^ (2 : ℝ)) ^
              (1 / 2 : ℝ) := by
          simpa only [Function.comp_def] using hcs
      _ = _ := by rw [hsq1, hsq2]
  have hsq_le := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  have hD0 : 0 ≤ (4 * Real.pi ^ 2)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin 2),
      ∑ j : Fin 2, (fderiv ℝ ψ x (EuclideanSpace.single j 1)) ^ 2 :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hL0 : 0 ≤ 2 * Real.pi * logSignedEnergy μ₁ μ₂ := mul_nonneg (by positivity) hlog.1
  rw [sq_abs, mul_pow, ← Real.rpow_two ((_ * _) ^ (1 / 2 : ℝ)),
    ← Real.rpow_two ((2 * Real.pi * logSignedEnergy μ₁ μ₂) ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul hD0, ← Real.rpow_mul hL0] at hsq_le
  norm_num at hsq_le
  refine hsq_le.trans_eq ?_
  rw [show ∫ x : EuclideanSpace ℝ (Fin 2), ∑ j : Fin 2,
    (fderiv ℝ ψ x (EuclideanSpace.single j 1)) ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 2), (fderiv ℝ ψ x (EuclideanSpace.single 0 1)) ^ 2 +
        (fderiv ℝ ψ x (EuclideanSpace.single 1 1)) ^ 2 by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [Fin.sum_univ_two]]
  field_simp [Real.pi_ne_zero]
  ring

private lemma tendsto_smoothed_pairing
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ_c1 : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun n : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin 2),
        ψ x * smoothedDiff μ₁ μ₂ (1 / ((n : ℝ) + 1)) x)
      atTop (𝓝 (∫ x, ψ x ∂μ₁ - ∫ x, ψ x ∂μ₂)) := by
  have hψ_cont : Continuous ψ := hψ_c1.continuous
  obtain ⟨K0, hK0⟩ := hψ_supp.isCompact.isBounded.subset_closedBall 0
  let K : ℝ := max K0 1
  have hsupp_K : ∀ x : EuclideanSpace ℝ (Fin 2), K < ‖x‖ → ψ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hx0 := Metric.mem_closedBall.mp (hK0 hmem)
      rw [dist_zero_right] at hx0
      linarith [le_max_left K0 1]
  have huc : UniformContinuousOn ψ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (K + 1)) :=
    (isCompact_closedBall 0 (K + 1)).uniformContinuousOn_of_continuous hψ_cont.continuousOn
  obtain ⟨M, hM_bd⟩ := hψ_supp.exists_bound_of_continuous hψ_cont
  have hM0 : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM_bd 0)
  have hs_tend (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ν] :
      Tendsto (fun n : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin 2),
          ψ x * ∫ y, gaussianKernel2D' (1 / ((n : ℝ) + 1)) (x - y) ∂ν)
        atTop (𝓝 (∫ y, ψ y ∂ν)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    obtain ⟨δ0, hδ0_pos, hδ0⟩ := (Metric.uniformContinuousOn_iff.mp huc) (ε / 2) hε2
    let δ : ℝ := min δ0 1
    have hδ_pos : 0 < δ := lt_min hδ0_pos zero_lt_one
    have hk_tail (h : ℝ) (hh : 0 < h) :
        ∫ u : EuclideanSpace ℝ (Fin 2) in {u | δ ≤ ‖u‖}, gaussianKernel2D' h u ≤
          Real.exp (-δ ^ 2 / (4 * h ^ 2)) * 2 := by
      let b : ℝ := (4 * h ^ 2)⁻¹
      have hb : 0 < b := by dsimp only [b]; positivity
      have hint_b := integrable_exp_neg_mul_sq_norm hb
      have hval_b := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin 2))
        (b := b) hb
      rw [finrank_euclideanSpace_fin] at hval_b
      have hdom (u : EuclideanSpace ℝ (Fin 2)) (hu : δ ≤ ‖u‖) :
          gaussianKernel2D' h u ≤
            ((2 * Real.pi * h ^ 2)⁻¹ * Real.exp (-δ ^ 2 / (4 * h ^ 2))) *
              Real.exp (-b * ‖u‖ ^ 2) := by
        dsimp only [gaussianKernel2D', b]
        rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hsq : δ ^ 2 ≤ ‖u‖ ^ 2 := sq_le_sq' (by linarith) hu
        have hsplit : -‖u‖ ^ 2 / (2 * h ^ 2) =
            -‖u‖ ^ 2 / (4 * h ^ 2) + -(4 * h ^ 2)⁻¹ * ‖u‖ ^ 2 := by
          field_simp [hh.ne']; ring
        rw [hsplit]
        linarith [div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity : 0 ≤ 4 * h ^ 2)]
      calc ∫ u : EuclideanSpace ℝ (Fin 2) in {u | δ ≤ ‖u‖}, gaussianKernel2D' h u
          ≤ ∫ u : EuclideanSpace ℝ (Fin 2) in {u | δ ≤ ‖u‖},
              ((2 * Real.pi * h ^ 2)⁻¹ * Real.exp (-δ ^ 2 / (4 * h ^ 2))) *
                Real.exp (-b * ‖u‖ ^ 2) :=
            setIntegral_mono_on (integrable_gaussianKernel2D' hh).integrableOn
              (hint_b.const_mul _).integrableOn
              (measurableSet_le measurable_const continuous_norm.measurable) hdom
        _ ≤ ∫ u : EuclideanSpace ℝ (Fin 2),
              ((2 * Real.pi * h ^ 2)⁻¹ * Real.exp (-δ ^ 2 / (4 * h ^ 2))) *
                Real.exp (-b * ‖u‖ ^ 2) :=
            setIntegral_le_integral (hint_b.const_mul _) (ae_of_all _ fun _ ↦ by positivity)
        _ = Real.exp (-δ ^ 2 / (4 * h ^ 2)) * 2 := by
            rw [integral_const_mul, hval_b]
            dsimp only [b]; norm_num; field_simp [Real.pi_ne_zero, hh.ne']; ring
    have htail_tend : Tendsto (fun n : ℕ ↦
        4 * M * Real.exp (-δ ^ 2 / (4 * (1 / ((n : ℝ) + 1)) ^ 2))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun n : ℕ ↦ -δ ^ 2 / (4 * (1 / ((n : ℝ) + 1)) ^ 2)) atTop atBot := by
        rw [show (fun n : ℕ ↦ -δ ^ 2 / (4 * (1 / ((n : ℝ) + 1)) ^ 2)) =
            fun n : ℕ ↦ -(δ ^ 2 / 4) * ((n : ℝ) + 1) ^ 2 by ext n; field_simp]
        exact (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity))
          ((tendsto_pow_atTop (by norm_num)).comp
            (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)))
      simpa using (Real.tendsto_exp_atBot.comp hexp).const_mul (4 * M)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_tend) (ε / 2) hε2
    refine ⟨N, fun n hn ↦ ?_⟩
    let h : ℝ := 1 / ((n : ℝ) + 1)
    have hh : 0 < h := by dsimp only [h]; positivity
    have hcont_k : Continuous (gaussianKernel2D' h) := by
      change Continuous fun u ↦ (2 * Real.pi * h ^ 2)⁻¹ * Real.exp (-‖u‖ ^ 2 / (2 * h ^ 2))
      fun_prop
    have hswap : ∫ x : EuclideanSpace ℝ (Fin 2),
        ψ x * ∫ y, gaussianKernel2D' h (x - y) ∂ν =
        ∫ y, (∫ x : EuclideanSpace ℝ (Fin 2), ψ x * gaussianKernel2D' h (x - y)) ∂ν := by
      have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ψ p.1 * gaussianKernel2D' h (p.1 - p.2)) (volume.prod ν) :=
        ((integrable_prod_gaussianKernel2D' ν hh).const_mul M).mono'
          ((hψ_cont.comp continuous_fst).mul
            (hcont_k.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel2D'_nonneg h (p.1 - p.2))]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM_bd p.1)
              (gaussianKernel2D'_nonneg h _))
      have hinner (x : EuclideanSpace ℝ (Fin 2)) :
          ψ x * ∫ y, gaussianKernel2D' h (x - y) ∂ν =
            ∫ y, ψ x * gaussianKernel2D' h (x - y) ∂ν := by
        rw [← integral_const_mul]
      simp_rw [hinner]
      exact integral_integral_swap hint_prod
    have hdiff_pt (y : EuclideanSpace ℝ (Fin 2)) :
        |(∫ x : EuclideanSpace ℝ (Fin 2), ψ x * gaussianKernel2D' h (x - y)) - ψ y| ≤
          ε / 2 + 4 * M * Real.exp (-δ ^ 2 / (4 * h ^ 2)) := by
      have hshift : ∫ x : EuclideanSpace ℝ (Fin 2), ψ x * gaussianKernel2D' h (x - y) =
          ∫ u : EuclideanSpace ℝ (Fin 2), ψ (y + u) * gaussianKernel2D' h u := by
        rw [← integral_add_right_eq_self (fun u ↦ ψ (y + u) * gaussianKernel2D' h u) (-y)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [show y + (x + -y) = x by module, show x + -y = x - y by module]
      have hψy_eq : ψ y = ∫ u : EuclideanSpace ℝ (Fin 2), ψ y * gaussianKernel2D' h u := by
        rw [integral_const_mul, integral_gaussianKernel2D' hh, mul_one]
      have hint1 : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦ ψ (y +
        u) * gaussianKernel2D' h u) :=
        ((integrable_gaussianKernel2D' hh).const_mul M).mono'
          ((hψ_cont.comp (continuous_const.add continuous_id)).mul hcont_k).aestronglyMeasurable
          (ae_of_all _ fun u ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel2D'_nonneg h _)]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using hM_bd (y + u)) (gaussianKernel2D'_nonneg h _))
      rw [hshift, hψy_eq, ← integral_sub hint1 ((integrable_gaussianKernel2D' hh).const_mul _),
        show (fun u : EuclideanSpace ℝ (Fin 2) ↦
          ψ (y + u) * gaussianKernel2D' h u - ψ y * gaussianKernel2D' h u) =
          fun u ↦ (ψ (y + u) - ψ y) * gaussianKernel2D' h u by ext u; ring]
      have hsplit_bd : |∫ u : EuclideanSpace ℝ (Fin 2), (ψ (y + u) - ψ y) * gaussianKernel2D' h u| ≤
          ∫ u : EuclideanSpace ℝ (Fin 2), |ψ (y + u) - ψ y| * gaussianKernel2D' h u := by
        refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun u ↦ ?_))
        dsimp only; rw [abs_mul, abs_of_nonneg (gaussianKernel2D'_nonneg h u)]
      refine hsplit_bd.trans ?_
      let S1 : Set (EuclideanSpace ℝ (Fin 2)) := {u | ‖u‖ < δ}
      let S2 : Set (EuclideanSpace ℝ (Fin 2)) := {u | δ ≤ ‖u‖}
      have hS2_meas : MeasurableSet S2 :=
        measurableSet_le measurable_const continuous_norm.measurable
      have hS1_meas : MeasurableSet S1 :=
        measurableSet_lt continuous_norm.measurable measurable_const
      have hint_abs : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
          |ψ (y + u) - ψ y| * gaussianKernel2D' h u) :=
        ((integrable_gaussianKernel2D' hh).const_mul (2 * M)).mono'
          (((hψ_cont.comp (continuous_const.add continuous_id)).sub continuous_const).abs.mul
            hcont_k).aestronglyMeasurable
          (ae_of_all _ fun u ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (gaussianKernel2D'_nonneg h _)]
            refine mul_le_mul_of_nonneg_right ?_ (gaussianKernel2D'_nonneg h _)
            have ha := hM_bd (y + u); have hb := hM_bd y
            rw [Real.norm_eq_abs] at ha hb
            linarith [abs_sub (ψ (y + u)) (ψ y)])
      rw [← setIntegral_univ, ← show S1 ∪ S2 = Set.univ from
          Set.ext fun u ↦ by simp [S1, S2, lt_or_ge],
        setIntegral_union (Set.disjoint_left.mpr fun u (h1 : ‖u‖ < δ) (h2 : δ ≤ ‖u‖) ↦
          not_le_of_gt h1 h2) hS2_meas hint_abs.integrableOn hint_abs.integrableOn]
      have hbd1 : ∫ u in S1, |ψ (y + u) - ψ y| * gaussianKernel2D' h u ≤ ε / 2 := by
        have hle1 : ∀ u ∈ S1, |ψ (y + u) - ψ y| * gaussianKernel2D' h u ≤
            (ε / 2) * gaussianKernel2D' h u := fun u hu ↦ by
          refine mul_le_mul_of_nonneg_right ?_ (gaussianKernel2D'_nonneg h _)
          have hu_lt : ‖u‖ < δ := hu
          have hu1 : ‖u‖ < 1 := hu_lt.trans_le (min_le_right _ _)
          by_cases hyK : K + 1 ≤ ‖y‖
          · have h1 : K < ‖y‖ := by linarith
            have h2 : K < ‖y + u‖ := by
              have htri := norm_sub_le (y + u) u
              simp only [add_sub_cancel_right] at htri
              linarith
            rw [hsupp_K _ h1, hsupp_K _ h2, sub_self, abs_zero]; exact hε2.le
          · have hy_mem : y ∈ Metric.closedBall 0 (K + 1) := by
              rw [Metric.mem_closedBall, dist_zero_right]; exact (not_le.mp hyK).le
            have hdist : dist (y + u) y < δ0 := by
              rw [dist_eq_norm, add_sub_cancel_left]; exact hu_lt.trans_le (min_le_left _ _)
            by_cases hyuK : K + 1 < ‖y + u‖
            · have hyu_sub : K < ‖y + u‖ := by linarith
              by_cases hyK0 : K < ‖y‖
              · rw [hsupp_K _ hyK0, hsupp_K _ hyu_sub, sub_self, abs_zero]; exact hε2.le
              · exfalso
                linarith [not_lt.mp hyK0, norm_add_le y u]
            · have hyu_mem : y + u ∈ Metric.closedBall 0 (K + 1) := by
                rw [Metric.mem_closedBall, dist_zero_right]; exact not_lt.mp hyuK
              exact (hδ0 (y + u) hyu_mem y hy_mem hdist).le
        calc ∫ u in S1, |ψ (y + u) - ψ y| * gaussianKernel2D' h u
            ≤ ∫ u in S1, (ε / 2) * gaussianKernel2D' h u :=
              setIntegral_mono_on hint_abs.integrableOn
                ((integrable_gaussianKernel2D' hh).const_mul (ε / 2)).integrableOn hS1_meas hle1
          _ ≤ ∫ u, (ε / 2) * gaussianKernel2D' h u :=
              setIntegral_le_integral ((integrable_gaussianKernel2D' hh).const_mul (ε / 2))
                (ae_of_all _ fun u ↦ mul_nonneg (by positivity) (gaussianKernel2D'_nonneg h u))
          _ = ε / 2 := by rw [integral_const_mul, integral_gaussianKernel2D' hh, mul_one]
      have hbd2 : ∫ u in S2, |ψ (y + u) - ψ y| * gaussianKernel2D' h u ≤
          4 * M * Real.exp (-δ ^ 2 / (4 * h ^ 2)) := by
        have hle2 : ∀ u ∈ S2, |ψ (y + u) - ψ y| * gaussianKernel2D' h u ≤
            (2 * M) * gaussianKernel2D' h u := fun u _ ↦ by
          refine mul_le_mul_of_nonneg_right ?_ (gaussianKernel2D'_nonneg h _)
          have ha := hM_bd (y + u); have hb := hM_bd y
          rw [Real.norm_eq_abs] at ha hb
          linarith [abs_sub (ψ (y + u)) (ψ y)]
        calc ∫ u in S2, |ψ (y + u) - ψ y| * gaussianKernel2D' h u
            ≤ ∫ u in S2, (2 * M) * gaussianKernel2D' h u :=
              setIntegral_mono_on hint_abs.integrableOn
                ((integrable_gaussianKernel2D' hh).const_mul (2 * M)).integrableOn hS2_meas hle2
          _ = (2 * M) * ∫ u in S2, gaussianKernel2D' h u := integral_const_mul (2 * M) _
          _ ≤ (2 * M) * (Real.exp (-δ ^ 2 / (4 * h ^ 2)) * 2) :=
              mul_le_mul_of_nonneg_left (hk_tail h hh) (by positivity)
          _ = 4 * M * Real.exp (-δ ^ 2 / (4 * h ^ 2)) := by ring
      linarith
    have hint_ψ : Integrable ψ ν :=
      (integrable_const M).mono' hψ_cont.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM_bd y)
    have hprod_sm : StronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ψ p.1 * gaussianKernel2D' h (p.1 - p.2)) :=
      ((hψ_cont.comp continuous_fst).mul
        (hcont_k.comp (continuous_fst.sub continuous_snd))).stronglyMeasurable
    have hint_L : Integrable
        (fun y ↦ ∫ x : EuclideanSpace ℝ (Fin 2), ψ x * gaussianKernel2D' h (x - y)) ν :=
      (integrable_const M).mono' hprod_sm.integral_prod_left.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]
          calc |∫ x, ψ x * gaussianKernel2D' h (x - y)|
              ≤ ∫ x, |ψ x * gaussianKernel2D' h (x - y)| := abs_integral_le_integral_abs
            _ ≤ ∫ x, M * gaussianKernel2D' h (x - y) :=
                integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                  (((integrable_gaussianKernel2D' hh).comp_sub_right y).const_mul M)
                  (ae_of_all _ fun x ↦ by
                    dsimp only
                    rw [abs_mul, abs_of_nonneg (gaussianKernel2D'_nonneg h (x - y))]
                    exact mul_le_mul_of_nonneg_right
                      (by simpa [Real.norm_eq_abs] using hM_bd x) (gaussianKernel2D'_nonneg h _))
            _ = M := by
                rw [integral_const_mul, integral_sub_right_eq_self (gaussianKernel2D' h) y,
                  integral_gaussianKernel2D' hh, mul_one])
    have htail_bd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hM0) (Real.exp_pos _).le)] at htail_bd
    rw [hswap, Real.dist_eq, ← integral_sub hint_L hint_ψ]
    calc |∫ y, ((∫ x : EuclideanSpace ℝ (Fin 2), ψ x * gaussianKernel2D' h (x - y)) - ψ y) ∂ν|
        ≤ ∫ y, |(∫ x : EuclideanSpace ℝ (Fin 2), ψ x * gaussianKernel2D' h (x - y)) - ψ y| ∂ν :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, (ε / 2 + 4 * M * Real.exp (-δ ^ 2 / (4 * h ^ 2))) ∂ν :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
            (ae_of_all _ hdiff_pt)
      _ = ε / 2 + 4 * M * Real.exp (-δ ^ 2 / (4 * h ^ 2)) := by
          simp [integral_const, Measure.real_def]
      _ < ε := by linarith
  have h1 := hs_tend μ₁
  have h2 := hs_tend μ₂
  have hdiff_eq : (fun n : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin 2),
      ψ x * smoothedDiff μ₁ μ₂ (1 / ((n : ℝ) + 1)) x) = fun n : ℕ ↦
      (∫ x : EuclideanSpace ℝ (Fin 2),
        ψ x * ∫ y, gaussianKernel2D' (1 / ((n : ℝ) + 1)) (x - y) ∂μ₁) -
      (∫ x : EuclideanSpace ℝ (Fin 2),
        ψ x * ∫ y, gaussianKernel2D' (1 / ((n : ℝ) + 1)) (x - y) ∂μ₂) := by
    funext n
    have hh : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hcont_k : Continuous (gaussianKernel2D' (1 / ((n : ℝ) + 1))) := by
      change Continuous fun u ↦ (2 * Real.pi * (1 / ((n : ℝ) + 1)) ^ 2)⁻¹ *
        Real.exp (-‖u‖ ^ 2 / (2 * (1 / ((n : ℝ) + 1)) ^ 2))
      fun_prop
    have hint_ν (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ν] :
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ψ x * ∫ y, gaussianKernel2D' (1 / ((n : ℝ) + 1)) (x - y) ∂ν) := by
      have hsm : StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ψ x * ∫ y, gaussianKernel2D' (1 / ((n : ℝ) + 1)) (x - y) ∂ν) := by
        have hku : StronglyMeasurable (Function.uncurry fun (x y : EuclideanSpace ℝ (Fin 2)) ↦
            gaussianKernel2D' (1 / ((n : ℝ) + 1)) (x - y)) :=
          (hcont_k.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
        exact hψ_cont.stronglyMeasurable.mul hku.integral_prod_right
      refine ((hψ_cont.integrable_of_hasCompactSupport hψ_supp).norm.const_mul
        (2 * Real.pi * (1 / ((n : ℝ) + 1)) ^ 2)⁻¹).mono' hsm.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |∫ y, gaussianKernel2D' (1 / ((n : ℝ) + 1)) (x - y) ∂ν|
          ≤ ∫ y, |gaussianKernel2D' (1 / ((n : ℝ) + 1)) (x - y)| ∂ν :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _, (2 * Real.pi * (1 / ((n : ℝ) + 1)) ^ 2)⁻¹ ∂ν :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
              (ae_of_all _ fun y ↦ by
                dsimp only
                rw [abs_of_nonneg (gaussianKernel2D'_nonneg _ _)]
                exact gaussianKernel2D'_le hh _)
        _ = (2 * Real.pi * (1 / ((n : ℝ) + 1)) ^ 2)⁻¹ := by
            simp [integral_const, Measure.real_def]
    rw [← integral_sub (hint_ν μ₁) (hint_ν μ₂)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [smoothedDiff]
    ring
  rw [hdiff_eq]
  exact h1.sub h2

/-- **Logarithmic Signed-Energy Dirichlet Pairing Inequality**: for compactly supported atomless
probability measures `μ₁, μ₂` on `EuclideanSpace ℝ (Fin 2)` with integrable logarithmic self- and
mutual-energies, and any compactly supported `C¹` test function `ψ`,
`(∫ ψ dμ₁ - ∫ ψ dμ₂) ^ 2 ≤ (2π)⁻¹ * (∫ ∑ j, (∂_j ψ) ^ 2) * logSignedEnergy μ₁ μ₂`. -/
theorem abs_integral_sub_sq_le_dirichlet_mul_logSignedEnergy
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [NoAtoms μ₁] [NoAtoms μ₂]
    {R : ℝ} (hR : 0 < R)
    (hsupp₁ : μ₁ (Metric.closedBall 0 R)ᶜ = 0) (hsupp₂ : μ₂ (Metric.closedBall 0 R)ᶜ = 0)
    (hint₁₁ : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) (μ₁.prod μ₁))
    (hint₁₂ : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) (μ₁.prod μ₂))
    (hint₂₂ : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) (μ₂.prod μ₂))
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ_c1 : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) :
    (∫ x, ψ x ∂μ₁ - ∫ x, ψ x ∂μ₂) ^ 2 ≤
      (2 * Real.pi)⁻¹ *
        (∫ x : EuclideanSpace ℝ (Fin 2),
          ∑ j : Fin 2, (fderiv ℝ ψ x (EuclideanSpace.single j 1)) ^ 2) *
        logSignedEnergy μ₁ μ₂ := by
  have htend := tendsto_smoothed_pairing μ₁ μ₂ hψ_c1 hψ_supp
  have hsq_tend : Tendsto (fun n : ℕ ↦
      (∫ x : EuclideanSpace ℝ (Fin 2), ψ x * smoothedDiff μ₁ μ₂ (1 / ((n : ℝ) + 1)) x) ^ 2)
      atTop (𝓝 ((∫ x, ψ x ∂μ₁ - ∫ x, ψ x ∂μ₂) ^ 2)) :=
    (continuous_pow 2).continuousAt.tendsto.comp htend
  refine le_of_tendsto hsq_tend (Filter.Eventually.of_forall fun n ↦ ?_)
  exact smoothed_pairing_sq_le μ₁ μ₂ hR hsupp₁ hsupp₂ hint₁₁ hint₁₂ hint₂₂ hψ_c1 hψ_supp
    (by positivity)

end LogPairing

end PaperLib.Fourier
