module

public import PaperLib.Analysis.PDE.IntervalLaplacian.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

import PaperLib.Analysis.Fourier.CosineSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Hilbert Eigenbases, Parseval Spectral Gaps, and Compact Resolvents for 1D Laplacians

Spectral theory of the self-adjoint Dirichlet Laplacian `dirichletLaplacian1D` and zero-mean
Neumann Laplacian `neumannZeroMeanLaplacian1D` on a bounded interval $(a, b)$ ($a < b$):

1. **Frequencies and eigenvalues**: $\sigma_n = (n + 1)\pi / (b - a)$ (`intervalFreq`) and
   $\lambda_n = \sigma_n^2$ (`intervalEigenvalue`), strictly increasing and tending to $+\infty$.
2. **Orthonormal Hilbert bases**:
   - `intervalSineBasis a b hab : HilbertBasis ℕ ℂ (intervalL2 a b)` of normalized Dirichlet
     sine modes $\sqrt{2/(b - a)}\sin(\sigma_n(x - a))$, complete by
     `TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero`.
   - `intervalCosineZeroMeanBasis a b hab : HilbertBasis ℕ ℂ (intervalZeroMeanL2 a b hab)` of
     normalized zero-mean Neumann cosine modes $\sqrt{2/(b - a)}\cos(\sigma_n(x - a))$, complete
     by `TauCeti.ae_eq_const_of_forall_pos_integral_mul_cos_eq_zero` together with zero mean.
3. **Exact eigenpairs and Parseval spectral gaps**:
   - Exact eigenfunction action $A e_n = \sigma_n^2 e_n$ and $A_* e_n^* = \sigma_n^2 e_n^*$.
   - Coordinate multiplier formulas and Parseval quadratic-form identities giving the sharp
     spectral gap $(\pi / (b - a))^2 \|u\|^2 \le \mathrm{Re} \langle u, A u\rangle$ and
     `HasLowerBound` for both operators.
4. **Compact resolvent**: explicit diagonalization of `resolvent 0` against `lp.diagonalCLM` with
   compactness via `lp.isCompactOperator_diagonalCLM`, propagating to every
   $z \in \mathrm{resolventSet}$ and yielding `HasCompactResolvent` for both operators.
5. **Concrete `(0, π)` witnesses**: exact ground-state eigenpairs at eigenvalue `1`, sharp Poincaré
   equality, and non-domain witness.

## Main declarations

* `IntervalLaplacian.intervalFreq`, `IntervalLaplacian.intervalEigenvalue`,
  `IntervalLaplacian.tendsto_intervalEigenvalue_atTop`.
* `IntervalLaplacian.intervalSineMode`, `IntervalLaplacian.intervalSineModeLp`,
  `IntervalLaplacian.intervalSineBasis`.
* `IntervalLaplacian.intervalCosineMode`, `IntervalLaplacian.intervalCosineZeroMeanModeLp`,
  `IntervalLaplacian.intervalCosineZeroMeanBasis`.
* `IntervalLaplacian.dirichletLaplacian1D_intervalSineBasis`,
  `IntervalLaplacian.neumannZeroMeanLaplacian1D_intervalCosineZeroMeanBasis`,
  `IntervalLaplacian.parseval_inner_dirichletLaplacian1D`,
  `IntervalLaplacian.spectralGap_dirichletLaplacian1D`,
  `IntervalLaplacian.hasLowerBound_dirichletLaplacian1D`,
  `IntervalLaplacian.parseval_inner_neumannZeroMeanLaplacian1D`,
  `IntervalLaplacian.spectralGap_neumannZeroMeanLaplacian1D`,
  `IntervalLaplacian.hasLowerBound_neumannZeroMeanLaplacian1D`.
* `IntervalLaplacian.dirichletLaplacian1D_resolvent_zero_eq`,
  `IntervalLaplacian.isCompactOperator_resolvent_dirichletLaplacian1D`,
  `IntervalLaplacian.hasCompactResolvent_dirichletLaplacian1D`,
  `IntervalLaplacian.neumannZeroMeanLaplacian1D_resolvent_zero_eq`,
  `IntervalLaplacian.isCompactOperator_resolvent_neumannZeroMeanLaplacian1D`,
  `IntervalLaplacian.hasCompactResolvent_neumannZeroMeanLaplacian1D`.

## References

* Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero,
  Santos Richard Wieller Sanguino Bejarano, *Analyticity for Double Wall Carbon Nanotubes
  Modeled as Timoshenko Beams with Kelvin-Voigt and Intermediate Damping*, arXiv:2510.09865
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace IntervalLaplacian

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace lp Topology

/-! ### 1. Frequencies and Eigenvalues on `(a, b)` -/

section Eigenvalues

/-- Modal spatial frequency $\sigma_n = (n + 1)\pi / (b - a)$ on `(a, b)`. -/
def intervalFreq (a b : ℝ) (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / (b - a)

theorem intervalFreq_def (a b : ℝ) :
    intervalFreq a b = fun n ↦ ((n + 1 : ℕ) : ℝ) * Real.pi / (b - a) := rfl

@[simp, grind =] theorem intervalFreq_apply (a b : ℝ) (n : ℕ) :
    intervalFreq a b n = ((n + 1 : ℕ) : ℝ) * Real.pi / (b - a) := rfl

/-- Modal Dirichlet and zero-mean Neumann Laplacian eigenvalue $\lambda_n = \sigma_n^2$ on
`(a, b)`. -/
def intervalEigenvalue (a b : ℝ) (n : ℕ) : ℝ := intervalFreq a b n ^ 2

theorem intervalEigenvalue_def (a b : ℝ) :
    intervalEigenvalue a b = fun n ↦ intervalFreq a b n ^ 2 := rfl

@[simp, grind =] theorem intervalEigenvalue_apply (a b : ℝ) (n : ℕ) :
    intervalEigenvalue a b n = intervalFreq a b n ^ 2 := rfl

theorem intervalFreq_pos {a b : ℝ} (hab : a < b) (n : ℕ) : 0 < intervalFreq a b n := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [intervalFreq_apply]; positivity

theorem intervalEigenvalue_pos {a b : ℝ} (hab : a < b) (n : ℕ) : 0 < intervalEigenvalue a b n :=
  sq_pos_of_pos (intervalFreq_pos hab n)

theorem strictMono_intervalFreq {a b : ℝ} (hab : a < b) : StrictMono (intervalFreq a b) := by
  intro m n hmn
  have hba : 0 < b - a := sub_pos.2 hab
  simp only [intervalFreq_apply]
  gcongr

theorem strictMono_intervalEigenvalue {a b : ℝ} (hab : a < b) :
    StrictMono (intervalEigenvalue a b) := fun _ _ hmn ↦
  pow_lt_pow_left₀ (strictMono_intervalFreq hab hmn) (intervalFreq_pos hab _).le two_ne_zero

theorem intervalEigenvalue_ge_first {a b : ℝ} (hab : a < b) (n : ℕ) :
    (Real.pi / (b - a)) ^ 2 ≤ intervalEigenvalue a b n := by
  have h0 := (strictMono_intervalEigenvalue hab).monotone (Nat.zero_le n)
  simpa only [intervalEigenvalue_apply, intervalFreq_apply, Nat.cast_one, one_mul,
    zero_add] using h0

theorem tendsto_intervalEigenvalue_atTop {a b : ℝ} (hab : a < b) :
    Tendsto (intervalEigenvalue a b) atTop atTop := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hfreq : Tendsto (intervalFreq a b) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (Real.pi / (b - a))) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
        (div_pos Real.pi_pos hba)
    refine h1.congr fun n ↦ ?_
    simp only [intervalFreq_apply, Nat.cast_add, Nat.cast_one, mul_div_assoc]
  exact (tendsto_pow_atTop two_ne_zero).comp hfreq

end Eigenvalues

/-! ### 2. Normalized Dirichlet Sine Basis `intervalSineBasis` on `intervalL2 a b` -/

section SineBasis

private lemma hasDerivAt_ofReal_sin_affine (c k a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((c * Real.sin (k * (t - a)) : ℝ) : ℂ))
      ((c * k * Real.cos (k * (x - a)) : ℝ) : ℂ) x := by
  have hsin : HasDerivAt (fun t : ℝ ↦ c * Real.sin (k * (t - a)))
      (c * k * Real.cos (k * (x - a))) x := by
    convert (((hasDerivAt_id' x).sub_const a).const_mul k).sin.const_mul c using 1; ring
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hsin

private lemma hasDerivAt_ofReal_cos_affine (c k a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((c * Real.cos (k * (t - a)) : ℝ) : ℂ))
      ((-(c * k * Real.sin (k * (x - a))) : ℝ) : ℂ) x := by
  have hcos : HasDerivAt (fun t : ℝ ↦ c * Real.cos (k * (t - a)))
      (-(c * k * Real.sin (k * (x - a)))) x := by
    convert (((hasDerivAt_id' x).sub_const a).const_mul k).cos.const_mul c using 1; ring
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hcos

/-- Normalized complex-valued Dirichlet sine eigenmode
$e_n(x) = \sqrt{2/(b - a)} \sin(\sigma_n(x - a))$ on `(a, b)`. -/
def intervalSineMode (a b : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.sqrt (2 / (b - a)) * Real.sin (intervalFreq a b n * (x - a)) : ℝ) : ℂ)

theorem intervalSineMode_def (a b : ℝ) (n : ℕ) : intervalSineMode a b n = fun x ↦
    ((Real.sqrt (2 / (b - a)) * Real.sin (intervalFreq a b n * (x - a)) : ℝ) : ℂ) := rfl

@[simp, grind =] theorem intervalSineMode_apply (a b : ℝ) (n : ℕ) (x : ℝ) :
    intervalSineMode a b n x =
      ((Real.sqrt (2 / (b - a)) * Real.sin (intervalFreq a b n * (x - a)) : ℝ) : ℂ) := rfl

theorem contDiff_intervalSineMode (a b : ℝ) (n : ℕ) : ContDiff ℝ ⊤ (intervalSineMode a b n) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_sin.comp (by fun_prop)))

theorem intervalSineMode_left (a b : ℝ) (n : ℕ) : intervalSineMode a b n a = 0 := by
  simp [intervalSineMode_apply]

theorem intervalSineMode_right {a b : ℝ} (hab : a < b) (n : ℕ) :
    intervalSineMode a b n b = 0 := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  simp only [intervalSineMode_apply, intervalFreq_apply, div_mul_cancel₀ _ hba,
    Real.sin_nat_mul_pi, mul_zero, Complex.ofReal_zero]

/-- Every Dirichlet sine mode belongs to `IsInH2DirichletOn a b`. -/
theorem isInH2DirichletOn_intervalSineMode {a b : ℝ} (hab : a < b) (n : ℕ) :
    IsInH2DirichletOn a b (intervalSineMode a b n) :=
  ⟨isInH2IntervalOn_of_contDiff hab ((contDiff_intervalSineMode a b n).of_le (by norm_num)),
    intervalSineMode_left a b n, intervalSineMode_right hab n⟩

/-- Pointwise second derivative of `intervalSineMode a b n`:
`(e_n)''(x) = -σ_n^2 * e_n(x)`. -/
theorem deriv_deriv_intervalSineMode (a b : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (intervalSineMode a b n)) x =
      -(intervalEigenvalue a b n : ℂ) * intervalSineMode a b n x := by
  let c := Real.sqrt (2 / (b - a))
  let k := intervalFreq a b n
  have hd1 : deriv (intervalSineMode a b n) =
      fun t : ℝ ↦ ((c * k * Real.cos (k * (t - a)) : ℝ) : ℂ) := funext fun t ↦
    (hasDerivAt_ofReal_sin_affine c k a t).deriv
  rw [hd1, (hasDerivAt_ofReal_cos_affine (c * k) k a x).deriv]
  simp only [intervalSineMode_apply, intervalEigenvalue_apply, c, k]; push_cast; ring

/-- The Dirichlet sine mode embedded in `intervalL2 a b`. -/
def intervalSineModeLp (a b : ℝ) (_hab : a < b) (n : ℕ) : intervalL2 a b :=
  toIntervalL2 (intervalSineMode a b n)
    (TauCeti.isInL2Interval_of_continuousOn
      (contDiff_intervalSineMode a b n).continuous.continuousOn)

theorem intervalSineModeLp_def (a b : ℝ) (hab : a < b) (n : ℕ) :
    intervalSineModeLp a b hab n = toIntervalL2 (intervalSineMode a b n)
      (TauCeti.isInL2Interval_of_continuousOn
        (contDiff_intervalSineMode a b n).continuous.continuousOn) := rfl

private lemma inner_intervalSineModeLp {a b : ℝ} (hab : a < b) (m n : ℕ) :
    ⟪intervalSineModeLp a b hab m, intervalSineModeLp a b hab n⟫_ℂ =
      if m = n then 1 else 0 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hpi : Real.pi / (b - a) ≠ 0 := (div_pos Real.pi_pos hba).ne'
  rw [intervalSineModeLp_def, intervalSineModeLp_def, toIntervalL2_inner hab.le]
  have hsq : Real.sqrt (2 / (b - a)) * Real.sqrt (2 / (b - a)) = 2 / (b - a) :=
    Real.mul_self_sqrt (div_nonneg zero_le_two hba.le)
  have hreal : (fun x : ℝ ↦ star (intervalSineMode a b m x) * intervalSineMode a b n x) =
      fun x : ℝ ↦ (((2 / (b - a)) * (Real.sin (((m : ℝ) + 1) * (Real.pi / (b - a) * x -
        Real.pi / (b - a) * a)) * Real.sin (((n : ℝ) + 1) * (Real.pi / (b - a) * x -
          Real.pi / (b - a) * a))) : ℝ) : ℂ) := by
    ext x
    simp only [intervalSineMode_apply, Complex.star_def, Complex.conj_ofReal, intervalFreq_apply]
    rw [← Complex.ofReal_mul]; congr 1
    calc Real.sqrt (2 / (b - a)) * Real.sin (↑(m + 1) * Real.pi / (b - a) * (x - a)) *
          (Real.sqrt (2 / (b - a)) * Real.sin (↑(n + 1) * Real.pi / (b - a) * (x - a)))
        = (Real.sqrt (2 / (b - a)) * Real.sqrt (2 / (b - a))) *
            (Real.sin (↑(m + 1) * Real.pi / (b - a) * (x - a)) *
              Real.sin (↑(n + 1) * Real.pi / (b - a) * (x - a))) := by ring
      _ = _ := by rw [hsq]; push_cast; ring_nf
  rw [hreal, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_sub
    (f := fun θ : ℝ ↦ Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ))
    (a := a) (b := b) (c := Real.pi / (b - a)) hpi (Real.pi / (b - a) * a)
  have hb_end : Real.pi / (b - a) * b - Real.pi / (b - a) * a = Real.pi := by
    rw [← mul_sub, div_mul_cancel₀ _ hba.ne']
  rw [sub_self, hb_end, inv_div] at hsub
  rw [hsub, smul_eq_mul, ← mul_assoc, div_mul_div_cancel₀ hba.ne',
    TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ m n]
  split_ifs <;> simp

/-- Orthonormality of the normalized Dirichlet sine modes in `intervalL2 a b`. -/
theorem orthonormal_intervalSineModeLp {a b : ℝ} (hab : a < b) :
    Orthonormal ℂ (intervalSineModeLp a b hab) :=
  orthonormal_iff_ite.2 fun m n ↦ inner_intervalSineModeLp hab m n

private lemma memLp_re_im_Ioc {a b : ℝ} (f : intervalL2 a b) :
    MemLp (fun x ↦ (f x).re) 2 (volume.restrict (Ioc a b)) ∧
      MemLp (fun x ↦ (f x).im) 2 (volume.restrict (Ioc a b)) := by
  have hre : MemLp (fun x ↦ (f x).re) 2 (volume.restrict (Ioo a b)) :=
    Complex.reCLM.comp_memLp f
  have him : MemLp (fun x ↦ (f x).im) 2 (volume.restrict (Ioo a b)) :=
    Complex.imCLM.comp_memLp f
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ⟨hre, him⟩

private lemma integral_re_im_mul_eq_zero {a b : ℝ} (hab : a ≤ b) (f : intervalL2 a b)
    (φ : ℝ → ℝ) (hφ : Continuous φ)
    (h0 : ∫ x in a..b, (f : ℝ → ℂ) x * ((φ x : ℝ) : ℂ) = 0) :
    ∫ x in a..b, (f x).re * φ x = 0 ∧ ∫ x in a..b, (f x).im * φ x = 0 := by
  have hint : IntervalIntegrable (fun x ↦ (f : ℝ → ℂ) x * ((φ x : ℝ) : ℂ)) volume a b :=
    (intervalL2_intervalIntegrable hab f).mul_continuousOn
      (Complex.continuous_ofReal.comp hφ).continuousOn
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint
  have him := Complex.imCLM.intervalIntegral_comp_comm hint
  rw [h0, map_zero] at hre him
  refine ⟨?_, ?_⟩
  · simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] using hre
  · simpa only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add] using him

private lemma eq_zero_of_re_im_ae_zero_Ioc {a b : ℝ} (f : intervalL2 a b)
    (hre : (fun x ↦ (f x).re) =ᵐ[volume.restrict (Ioc a b)] 0)
    (him : (fun x ↦ (f x).im) =ᵐ[volume.restrict (Ioc a b)] 0) : f = 0 := by
  have hle : volume.restrict (Ioo a b) ≤ volume.restrict (Ioc a b) :=
    (Measure.restrict_congr_set Ioo_ae_eq_Ioc).le
  have hre' : (fun x ↦ (f x).re) =ᵐ[volume.restrict (Ioo a b)] 0 := hre.filter_mono (ae_mono hle)
  have him' : (fun x ↦ (f x).im) =ᵐ[volume.restrict (Ioo a b)] 0 := him.filter_mono (ae_mono hle)
  refine Lp.ext (Filter.EventuallyEq.trans ?_
    (Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo a b))).symm)
  filter_upwards [hre', him'] with x hxre hxim
  exact Complex.ext hxre hxim

/-- Completeness of the Dirichlet sine system in `intervalL2 a b`. -/
theorem span_orthogonal_intervalSineModeLp_eq_bot {a b : ℝ} (hab : a < b) :
    (Submodule.span ℂ (Set.range (intervalSineModeLp a b hab)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  have hba : 0 < b - a := sub_pos.2 hab
  have hsqrt : Real.sqrt (2 / (b - a)) ≠ 0 := (Real.sqrt_pos.2 (div_pos zero_lt_two hba)).ne'
  have horth_c : ∀ k : ℕ, 0 < k →
      ∫ x in a..b, (f : ℝ → ℂ) x * ((Real.sin ((k : ℝ) * Real.pi * (x - a) / (b - a)) : ℝ) : ℂ) =
        0 := by
    intro k hk
    let m := k - 1
    have hmk : ((m + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Nat.succ_pred_eq_of_pos hk
    have h0 : ⟪intervalSineModeLp a b hab m, f⟫_ℂ = 0 :=
      hf _ (Submodule.subset_span ⟨m, rfl⟩)
    rw [intervalL2_inner_eq_intervalIntegral hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo] at h0
    have hae : (fun x ↦ star ((intervalSineModeLp a b hab m : ℝ → ℂ) x) * (f : ℝ → ℂ) x)
        =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ ((Real.sqrt (2 / (b - a)) : ℂ)) * ((f : ℝ → ℂ) x *
          ((Real.sin ((k : ℝ) * Real.pi * (x - a) / (b - a)) : ℝ) : ℂ)) := by
      rw [intervalSineModeLp_def]
      filter_upwards [coeFn_toIntervalL2_ae (TauCeti.isInL2Interval_of_continuousOn
        (contDiff_intervalSineMode a b m).continuous.continuousOn)] with x hx
      rw [hx, intervalSineMode_apply, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
        intervalFreq_apply, hmk]
      ring_nf
    rw [integral_congr_ae hae, MeasureTheory.integral_const_mul] at h0
    have hIoo0 := mul_eq_zero.mp h0 |>.resolve_left (Complex.ofReal_ne_zero.mpr hsqrt)
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact hIoo0
  obtain ⟨hmem_re, hmem_im⟩ := memLp_re_im_Ioc f
  have hre : (fun x ↦ (f x).re) =ᵐ[volume.restrict (Ioc a b)] 0 :=
    TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (hmem_re.integrable one_le_two) fun k hk ↦
      (integral_re_im_mul_eq_zero hab.le f
        (fun x ↦ Real.sin ((k : ℝ) * Real.pi * (x - a) / (b - a))) (by fun_prop) (horth_c k hk)).1
  have him : (fun x ↦ (f x).im) =ᵐ[volume.restrict (Ioc a b)] 0 :=
    TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (hmem_im.integrable one_le_two) fun k hk ↦
      (integral_re_im_mul_eq_zero hab.le f
        (fun x ↦ Real.sin ((k : ℝ) * Real.pi * (x - a) / (b - a))) (by fun_prop) (horth_c k hk)).2
  exact eq_zero_of_re_im_ae_zero_Ioc f hre him

/-- Orthonormal Hilbert basis of `intervalL2 a b` (`a < b`) consisting of the normalized Dirichlet
sine eigenmodes $\sqrt{2/(b - a)}\sin((n+1)\pi(x - a)/(b - a))$. -/
def intervalSineBasis (a b : ℝ) (hab : a < b) : HilbertBasis ℕ ℂ (intervalL2 a b) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_intervalSineModeLp hab)
    (span_orthogonal_intervalSineModeLp_eq_bot hab)

theorem intervalSineBasis_def (a b : ℝ) (hab : a < b) :
    intervalSineBasis a b hab = HilbertBasis.mkOfOrthogonalEqBot
      (orthonormal_intervalSineModeLp hab) (span_orthogonal_intervalSineModeLp_eq_bot hab) := rfl

@[simp, grind =] theorem intervalSineBasis_apply (a b : ℝ) (hab : a < b) (n : ℕ) :
    intervalSineBasis a b hab n = intervalSineModeLp a b hab n := by
  rw [intervalSineBasis_def, HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem coeFn_intervalSineBasis_ae (a b : ℝ) (hab : a < b) (n : ℕ) :
    (intervalSineBasis a b hab n : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] intervalSineMode a b n := by
  rw [intervalSineBasis_apply, intervalSineModeLp_def]; exact coeFn_toIntervalL2_ae _

theorem intervalSineBasis_repr_apply (a b : ℝ) (hab : a < b) (f : intervalL2 a b) (n : ℕ) :
    (intervalSineBasis a b hab).repr f n =
      ∫ x in a..b, intervalSineMode a b n x * (f : ℝ → ℂ) x := by
  rw [(intervalSineBasis a b hab).repr_apply_apply, intervalSineBasis_apply, intervalSineModeLp_def,
    intervalL2_inner_eq_intervalIntegral hab.le, intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toIntervalL2_ae (TauCeti.isInL2Interval_of_continuousOn
    (contDiff_intervalSineMode a b n).continuous.continuousOn)] with x hx
  rw [hx, intervalSineMode_apply, Complex.star_def, Complex.conj_ofReal]

end SineBasis

/-! ### 3. Normalized Zero-Mean Neumann Cosine Basis `intervalCosineZeroMeanBasis` -/

section CosineBasis

/-- Normalized complex-valued Neumann cosine eigenmode
$e_n^*(x) = \sqrt{2/(b - a)} \cos(\sigma_n(x - a))$ on `(a, b)`. -/
def intervalCosineMode (a b : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.sqrt (2 / (b - a)) * Real.cos (intervalFreq a b n * (x - a)) : ℝ) : ℂ)

theorem intervalCosineMode_def (a b : ℝ) (n : ℕ) : intervalCosineMode a b n = fun x ↦
    ((Real.sqrt (2 / (b - a)) * Real.cos (intervalFreq a b n * (x - a)) : ℝ) : ℂ) := rfl

@[simp, grind =] theorem intervalCosineMode_apply (a b : ℝ) (n : ℕ) (x : ℝ) :
    intervalCosineMode a b n x =
      ((Real.sqrt (2 / (b - a)) * Real.cos (intervalFreq a b n * (x - a)) : ℝ) : ℂ) := rfl

theorem contDiff_intervalCosineMode (a b : ℝ) (n : ℕ) : ContDiff ℝ ⊤ (intervalCosineMode a b n) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_cos.comp (by fun_prop)))

/-- Every positive-frequency cosine mode has zero mean on `[a, b]`. -/
theorem integral_intervalCosineMode (a b : ℝ) (n : ℕ) :
    ∫ x in a..b, intervalCosineMode a b n x = 0 := by
  have hreal : (fun x ↦ intervalCosineMode a b n x) =
      fun x ↦ ((Real.sqrt (2 / (b - a)) * (Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * (x - a) /
        (b - a)) * Real.cos (((0 : ℕ) : ℝ) * Real.pi * (x - a) / (b - a))) : ℝ) : ℂ) := by
    ext x
    simp only [intervalCosineMode_apply, intervalFreq_apply, Nat.cast_zero, zero_mul, zero_div,
      Real.cos_zero, mul_one]
    congr 3; ring
  rw [hreal, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    TauCeti.integral_cos_mul_cos_eq_zero (Nat.succ_ne_zero n), mul_zero, Complex.ofReal_zero]

theorem isInZeroMeanL2Interval_intervalCosineMode (a b : ℝ) (n : ℕ) :
    TauCeti.IsInZeroMeanL2Interval a b (intervalCosineMode a b n) :=
  TauCeti.isInZeroMeanL2Interval_iff.2
    ⟨TauCeti.isInL2Interval_of_continuousOn
      (contDiff_intervalCosineMode a b n).continuous.continuousOn,
      integral_intervalCosineMode a b n⟩

/-- Every positive-frequency cosine mode belongs to `IsInH2ZeroMeanNeumannOn a b`. -/
theorem isInH2ZeroMeanNeumannOn_intervalCosineMode {a b : ℝ} (hab : a < b) (n : ℕ) :
    IsInH2ZeroMeanNeumannOn a b (intervalCosineMode a b n) := by
  let c := Real.sqrt (2 / (b - a))
  let k := intervalFreq a b n
  have hd : ∀ x : ℝ, HasDerivAt (intervalCosineMode a b n)
      ((-(c * k * Real.sin (k * (x - a))) : ℝ) : ℂ) x := fun x ↦
    hasDerivAt_ofReal_cos_affine c k a x
  have hda : derivWithin (intervalCosineMode a b n) (Icc a b) a = 0 := by
    rw [(hd a).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab a ⟨le_rfl, hab.le⟩)]
    simp [c, k]
  have hdb : derivWithin (intervalCosineMode a b n) (Icc a b) b = 0 := by
    rw [(hd b).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab b ⟨hab.le, le_rfl⟩)]
    simp only [k, intervalFreq_apply, div_mul_cancel₀ _ (sub_pos.2 hab).ne',
      Real.sin_nat_mul_pi, mul_zero, neg_zero, Complex.ofReal_zero]
  exact ⟨isInH2IntervalOn_of_contDiff hab ((contDiff_intervalCosineMode a b n).of_le (by norm_num)),
    integral_intervalCosineMode a b n, hda, hdb⟩

/-- Pointwise second derivative of `intervalCosineMode a b n`:
`(e_n^*)''(x) = -σ_n^2 * e_n^*(x)`. -/
theorem deriv_deriv_intervalCosineMode (a b : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (intervalCosineMode a b n)) x =
      -(intervalEigenvalue a b n : ℂ) * intervalCosineMode a b n x := by
  let c := Real.sqrt (2 / (b - a))
  let k := intervalFreq a b n
  have hfun : intervalCosineMode a b n =
      fun t : ℝ ↦ ((c * Real.cos (k * (t - a)) : ℝ) : ℂ) := rfl
  have hd1 : deriv (intervalCosineMode a b n) =
      fun t : ℝ ↦ ((-(c * k) * Real.sin (k * (t - a)) : ℝ) : ℂ) := funext fun t ↦ by
    rw [hfun]; simpa only [neg_mul] using (hasDerivAt_ofReal_cos_affine c k a t).deriv
  rw [hd1, (hasDerivAt_ofReal_sin_affine (-(c * k)) k a x).deriv]
  simp only [intervalCosineMode_apply, intervalEigenvalue_apply, c, k]; push_cast; ring

/-- The zero-mean Neumann cosine mode embedded in `intervalZeroMeanL2 a b hab`. -/
def intervalCosineZeroMeanModeLp (a b : ℝ) (hab : a < b) (n : ℕ) : intervalZeroMeanL2 a b hab :=
  toIntervalZeroMeanL2 hab (intervalCosineMode a b n)
    (isInZeroMeanL2Interval_intervalCosineMode a b n)

theorem intervalCosineZeroMeanModeLp_def (a b : ℝ) (hab : a < b) (n : ℕ) :
    intervalCosineZeroMeanModeLp a b hab n =
      toIntervalZeroMeanL2 hab (intervalCosineMode a b n)
        (isInZeroMeanL2Interval_intervalCosineMode a b n) := rfl

private lemma inner_intervalCosineZeroMeanModeLp {a b : ℝ} (hab : a < b) (m n : ℕ) :
    ⟪intervalCosineZeroMeanModeLp a b hab m, intervalCosineZeroMeanModeLp a b hab n⟫_ℂ =
      if m = n then 1 else 0 := by
  have hba : 0 < b - a := sub_pos.2 hab
  rw [intervalCosineZeroMeanModeLp_def, intervalCosineZeroMeanModeLp_def,
    intervalZeroMeanL2_inner_eq_intervalIntegral hab, coe_toIntervalZeroMeanL2,
    coe_toIntervalZeroMeanL2, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have hae_Ioo : (fun x ↦ star ((toIntervalL2 (intervalCosineMode a b m)
      (isInZeroMeanL2Interval_intervalCosineMode a b m).isInL2Interval : ℝ → ℂ) x) *
      (toIntervalL2 (intervalCosineMode a b n)
        (isInZeroMeanL2Interval_intervalCosineMode a b n).isInL2Interval : ℝ → ℂ) x)
      =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ (((2 / (b - a)) * (Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * (x - a) / (b - a)) *
        Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * (x - a) / (b - a))) : ℝ) : ℂ) := by
    filter_upwards [coeFn_toIntervalL2_ae
        (isInZeroMeanL2Interval_intervalCosineMode a b m).isInL2Interval,
      coeFn_toIntervalL2_ae
        (isInZeroMeanL2Interval_intervalCosineMode a b n).isInL2Interval] with x hxm hxn
    rw [hxm, hxn, intervalCosineMode_apply, intervalCosineMode_apply, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    have hsq : Real.sqrt (2 / (b - a)) * Real.sqrt (2 / (b - a)) = 2 / (b - a) :=
      Real.mul_self_sqrt (div_nonneg zero_le_two hba.le)
    calc Real.sqrt (2 / (b - a)) * Real.cos (intervalFreq a b m * (x - a)) *
          (Real.sqrt (2 / (b - a)) * Real.cos (intervalFreq a b n * (x - a)))
        = (Real.sqrt (2 / (b - a)) * Real.sqrt (2 / (b - a))) *
            (Real.cos (intervalFreq a b m * (x - a)) *
              Real.cos (intervalFreq a b n * (x - a))) := by ring
      _ = _ := by rw [hsq]; simp only [intervalFreq_apply, div_mul_eq_mul_div]
  rw [integral_congr_ae hae_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul]
  by_cases hmn : m = n
  · subst hmn
    have hsq : (fun x : ℝ ↦ Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * (x - a) / (b - a)) *
        Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * (x - a) / (b - a))) =
        fun x : ℝ ↦ Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * (x - a) / (b - a)) ^ 2 :=
      funext fun _ ↦ (sq _).symm
    rw [hsq, TauCeti.integral_cos_sq_pos (Nat.succ_pos m),
      div_mul_div_cancel₀ hba.ne', div_self (by norm_num : (2 : ℝ) ≠ 0)]
    simp
  · have hne : m + 1 ≠ n + 1 := fun h ↦ hmn (Nat.succ.inj h)
    rw [TauCeti.integral_cos_mul_cos_eq_zero hne, mul_zero, Complex.ofReal_zero]
    simp [hmn]

/-- Orthonormality of the normalized zero-mean Neumann cosine modes in `intervalZeroMeanL2 a b hab`.
-/
theorem orthonormal_intervalCosineZeroMeanModeLp {a b : ℝ} (hab : a < b) :
    Orthonormal ℂ (intervalCosineZeroMeanModeLp a b hab) :=
  orthonormal_iff_ite.2 fun m n ↦ inner_intervalCosineZeroMeanModeLp hab m n

/-- Completeness of the zero-mean cosine system in `intervalZeroMeanL2 a b hab`. -/
theorem span_orthogonal_intervalCosineZeroMeanModeLp_eq_bot {a b : ℝ} (hab : a < b) :
    (Submodule.span ℂ (Set.range (intervalCosineZeroMeanModeLp a b hab)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  have hba : 0 < b - a := sub_pos.2 hab
  have hsqrt : Real.sqrt (2 / (b - a)) ≠ 0 := (Real.sqrt_pos.2 (div_pos zero_lt_two hba)).ne'
  have horth_c : ∀ k : ℕ, 0 < k → ∫ x in a..b, ((f : intervalL2 a b) : ℝ → ℂ) x *
      ((Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a)) : ℝ) : ℂ) = 0 := by
    intro k hk
    let m := k - 1
    have hmk : ((m + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Nat.succ_pred_eq_of_pos hk
    have h0 : ⟪intervalCosineZeroMeanModeLp a b hab m, f⟫_ℂ = 0 :=
      hf _ (Submodule.subset_span ⟨m, rfl⟩)
    rw [intervalCosineZeroMeanModeLp_def, intervalZeroMeanL2_inner_eq_intervalIntegral hab,
      coe_toIntervalZeroMeanL2, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo] at h0
    have hae : (fun x ↦ star ((toIntervalL2 (intervalCosineMode a b m)
        (isInZeroMeanL2Interval_intervalCosineMode a b m).isInL2Interval : ℝ → ℂ) x) *
          ((f : intervalL2 a b) : ℝ → ℂ) x) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ ((Real.sqrt (2 / (b - a)) : ℂ)) * (((f : intervalL2 a b) : ℝ → ℂ) x *
          ((Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a)) : ℝ) : ℂ)) := by
      filter_upwards [coeFn_toIntervalL2_ae
        (isInZeroMeanL2Interval_intervalCosineMode a b m).isInL2Interval] with x hx
      rw [hx, intervalCosineMode_apply, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
        intervalFreq_apply, hmk]
      ring_nf
    rw [integral_congr_ae hae, MeasureTheory.integral_const_mul] at h0
    have hIoo0 := mul_eq_zero.mp h0 |>.resolve_left (Complex.ofReal_ne_zero.mpr hsqrt)
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact hIoo0
  have hmean0 : ∫ x in a..b, ((f : intervalL2 a b) : ℝ → ℂ) x = 0 := f.property
  have hmean_re_im := integral_re_im_mul_eq_zero hab.le (f : intervalL2 a b) (fun _ ↦ 1)
    continuous_const (by simpa only [Complex.ofReal_one, mul_one] using hmean0)
  simp only [mul_one] at hmean_re_im
  obtain ⟨hmem_re, hmem_im⟩ := memLp_re_im_Ioc (f : intervalL2 a b)
  have hre : (fun x ↦ ((f : intervalL2 a b) x).re) =ᵐ[volume.restrict (Ioc a b)] 0 := by
    have hconst := TauCeti.ae_eq_const_of_forall_pos_integral_mul_cos_eq_zero hab hmem_re fun k hk ↦
      (integral_re_im_mul_eq_zero hab.le (f : intervalL2 a b)
        (fun x ↦ Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a))) (by fun_prop) (horth_c k hk)).1
    exact hconst.trans (EventuallyEq.of_eq (funext fun _ ↦ by simp [hmean_re_im.1]))
  have him : (fun x ↦ ((f : intervalL2 a b) x).im) =ᵐ[volume.restrict (Ioc a b)] 0 := by
    have hconst := TauCeti.ae_eq_const_of_forall_pos_integral_mul_cos_eq_zero hab hmem_im fun k hk ↦
      (integral_re_im_mul_eq_zero hab.le (f : intervalL2 a b)
        (fun x ↦ Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a))) (by fun_prop) (horth_c k hk)).2
    exact hconst.trans (EventuallyEq.of_eq (funext fun _ ↦ by simp [hmean_re_im.2]))
  exact Subtype.ext (eq_zero_of_re_im_ae_zero_Ioc (f : intervalL2 a b) hre him)

/-- Orthonormal Hilbert basis of `intervalZeroMeanL2 a b hab` (`a < b`) consisting of the normalized
zero-mean Neumann cosine eigenmodes $\sqrt{2/(b - a)}\cos((n+1)\pi(x - a)/(b - a))$. -/
def intervalCosineZeroMeanBasis (a b : ℝ) (hab : a < b) :
    HilbertBasis ℕ ℂ (intervalZeroMeanL2 a b hab) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_intervalCosineZeroMeanModeLp hab)
    (span_orthogonal_intervalCosineZeroMeanModeLp_eq_bot hab)

theorem intervalCosineZeroMeanBasis_def (a b : ℝ) (hab : a < b) :
    intervalCosineZeroMeanBasis a b hab = HilbertBasis.mkOfOrthogonalEqBot
      (orthonormal_intervalCosineZeroMeanModeLp hab)
      (span_orthogonal_intervalCosineZeroMeanModeLp_eq_bot hab) := rfl

@[simp, grind =] theorem intervalCosineZeroMeanBasis_apply (a b : ℝ) (hab : a < b) (n : ℕ) :
    intervalCosineZeroMeanBasis a b hab n = intervalCosineZeroMeanModeLp a b hab n := by
  rw [intervalCosineZeroMeanBasis_def, HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem coeFn_intervalCosineZeroMeanBasis_ae (a b : ℝ) (hab : a < b) (n : ℕ) :
    ((intervalCosineZeroMeanBasis a b hab n : intervalL2 a b) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioo a b)] intervalCosineMode a b n := by
  rw [intervalCosineZeroMeanBasis_apply, intervalCosineZeroMeanModeLp_def]
  exact coeFn_toIntervalZeroMeanL2_ae hab _

theorem intervalCosineZeroMeanBasis_repr_apply (a b : ℝ) (hab : a < b)
    (f : intervalZeroMeanL2 a b hab) (n : ℕ) :
    (intervalCosineZeroMeanBasis a b hab).repr f n =
      ∫ x in a..b, intervalCosineMode a b n x * ((f : intervalL2 a b) : ℝ → ℂ) x := by
  rw [(intervalCosineZeroMeanBasis a b hab).repr_apply_apply, intervalCosineZeroMeanBasis_apply,
    intervalCosineZeroMeanModeLp_def, intervalZeroMeanL2_inner_eq_intervalIntegral hab,
    coe_toIntervalZeroMeanL2, intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toIntervalL2_ae
    (isInZeroMeanL2Interval_intervalCosineMode a b n).isInL2Interval] with x hx
  rw [hx, intervalCosineMode_apply, Complex.star_def, Complex.conj_ofReal]

end CosineBasis

/-! ### 4. Exact Eigenpairs, Parseval Spectral Gaps, and Compact Resolvents -/

section SpectralTheory

/-- Every Dirichlet sine basis vector `intervalSineBasis a b hab n` lies in
`(dirichletLaplacian1D a b hab).domain`. -/
theorem intervalSineBasis_mem_dirichletLaplacian1D_domain (a b : ℝ) (hab : a < b) (n : ℕ) :
    intervalSineBasis a b hab n ∈ (dirichletLaplacian1D a b hab).domain := by
  rw [intervalSineBasis_apply, intervalSineModeLp_def]
  exact mem_dirichletLaplacian1D_domain_of_isInH2DirichletOn hab
    (isInH2DirichletOn_intervalSineMode hab n)

/-- **Dirichlet eigenpair**:
`dirichletLaplacian1D a b hab ⟨e_n, _⟩ = (intervalEigenvalue a b n : ℂ) • e_n`. -/
theorem dirichletLaplacian1D_intervalSineBasis (a b : ℝ) (hab : a < b) (n : ℕ) :
    dirichletLaplacian1D a b hab
        ⟨intervalSineBasis a b hab n,
          intervalSineBasis_mem_dirichletLaplacian1D_domain a b hab n⟩ =
      (intervalEigenvalue a b n : ℂ) • intervalSineBasis a b hab n := by
  have hmode := isInH2DirichletOn_intervalSineMode hab n
  rw [dirichletLaplacian1D_apply_eq hab _ hmode (coeFn_intervalSineBasis_ae a b hab n),
    intervalSineBasis_apply, intervalSineModeLp_def, ← toIntervalL2_const_smul]
  refine toIntervalL2_congr_ae _ _ ?_
  exact Eventually.of_forall fun x ↦ by
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, deriv_deriv_intervalSineMode, neg_mul,
      neg_neg]

/-- Every zero-mean Neumann cosine basis vector `intervalCosineZeroMeanBasis a b hab n` lies in
`(neumannZeroMeanLaplacian1D a b hab).domain`. -/
theorem intervalCosineZeroMeanBasis_mem_neumannZeroMeanLaplacian1D_domain (a b : ℝ) (hab : a < b)
    (n : ℕ) :
    intervalCosineZeroMeanBasis a b hab n ∈ (neumannZeroMeanLaplacian1D a b hab).domain := by
  rw [intervalCosineZeroMeanBasis_apply, intervalCosineZeroMeanModeLp_def]
  exact mem_neumannZeroMeanLaplacian1D_domain_of_isInH2ZeroMeanNeumannOn hab
    (isInH2ZeroMeanNeumannOn_intervalCosineMode hab n)

/-- **Zero-mean Neumann eigenpair**:
`neumannZeroMeanLaplacian1D a b hab ⟨e_n^*, _⟩ = (intervalEigenvalue a b n : ℂ) • e_n^*`. -/
theorem neumannZeroMeanLaplacian1D_intervalCosineZeroMeanBasis (a b : ℝ) (hab : a < b) (n : ℕ) :
    neumannZeroMeanLaplacian1D a b hab
        ⟨intervalCosineZeroMeanBasis a b hab n,
          intervalCosineZeroMeanBasis_mem_neumannZeroMeanLaplacian1D_domain a b hab n⟩ =
      (intervalEigenvalue a b n : ℂ) • intervalCosineZeroMeanBasis a b hab n := by
  have hmode := isInH2ZeroMeanNeumannOn_intervalCosineMode hab n
  rw [neumannZeroMeanLaplacian1D_apply_eq hab _ hmode
    (coeFn_intervalCosineZeroMeanBasis_ae a b hab n),
    intervalCosineZeroMeanBasis_apply, intervalCosineZeroMeanModeLp_def]
  apply Subtype.ext
  rw [coe_toIntervalZeroMeanL2, Submodule.coe_smul, coe_toIntervalZeroMeanL2,
    ← toIntervalL2_const_smul]
  refine toIntervalL2_congr_ae _ _ ?_
  exact Eventually.of_forall fun x ↦ by
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, deriv_deriv_intervalCosineMode, neg_mul,
      neg_neg]

/-- Coordinate multiplier law for `dirichletLaplacian1D` in `intervalSineBasis`. -/
theorem intervalSineBasis_repr_dirichletLaplacian1D (a b : ℝ) (hab : a < b)
    (u : (dirichletLaplacian1D a b hab).domain) (n : ℕ) :
    (intervalSineBasis a b hab).repr (dirichletLaplacian1D a b hab u) n =
      (intervalEigenvalue a b n : ℂ) *
        (intervalSineBasis a b hab).repr (u : intervalL2 a b) n := by
  rw [(intervalSineBasis a b hab).repr_apply_apply, (intervalSineBasis a b hab).repr_apply_apply]
  let e : (dirichletLaplacian1D a b hab).domain :=
    ⟨intervalSineBasis a b hab n, intervalSineBasis_mem_dirichletLaplacian1D_domain a b hab n⟩
  have hsym := isFormalAdjoint_dirichletLaplacian1D a b hab e u
  change ⟪dirichletLaplacian1D a b hab e, (u : intervalL2 a b)⟫_ℂ =
    ⟪intervalSineBasis a b hab n, dirichletLaplacian1D a b hab u⟫_ℂ at hsym
  rw [← hsym, show dirichletLaplacian1D a b hab e =
    (intervalEigenvalue a b n : ℂ) • intervalSineBasis a b hab n from
    dirichletLaplacian1D_intervalSineBasis a b hab n]
  simp only [inner_smul_left, Complex.conj_ofReal]

/-- Coordinate multiplier law for `neumannZeroMeanLaplacian1D` in `intervalCosineZeroMeanBasis`.
-/
theorem intervalCosineZeroMeanBasis_repr_neumannZeroMeanLaplacian1D (a b : ℝ) (hab : a < b)
    (v : (neumannZeroMeanLaplacian1D a b hab).domain) (n : ℕ) :
    (intervalCosineZeroMeanBasis a b hab).repr (neumannZeroMeanLaplacian1D a b hab v) n =
      (intervalEigenvalue a b n : ℂ) *
        (intervalCosineZeroMeanBasis a b hab).repr (v : intervalZeroMeanL2 a b hab) n := by
  rw [(intervalCosineZeroMeanBasis a b hab).repr_apply_apply,
    (intervalCosineZeroMeanBasis a b hab).repr_apply_apply]
  let e : (neumannZeroMeanLaplacian1D a b hab).domain :=
    ⟨intervalCosineZeroMeanBasis a b hab n,
      intervalCosineZeroMeanBasis_mem_neumannZeroMeanLaplacian1D_domain a b hab n⟩
  have hsym := isFormalAdjoint_neumannZeroMeanLaplacian1D a b hab e v
  change ⟪neumannZeroMeanLaplacian1D a b hab e, (v : intervalZeroMeanL2 a b hab)⟫_ℂ =
    ⟪intervalCosineZeroMeanBasis a b hab n, neumannZeroMeanLaplacian1D a b hab v⟫_ℂ at hsym
  rw [← hsym, show neumannZeroMeanLaplacian1D a b hab e =
    (intervalEigenvalue a b n : ℂ) • intervalCosineZeroMeanBasis a b hab n from
    neumannZeroMeanLaplacian1D_intervalCosineZeroMeanBasis a b hab n]
  change ⟪(intervalEigenvalue a b n : ℂ) •
      ((intervalCosineZeroMeanBasis a b hab n : intervalZeroMeanL2 a b hab) : intervalL2 a b),
      ((v : intervalZeroMeanL2 a b hab) : intervalL2 a b)⟫_ℂ =
    (intervalEigenvalue a b n : ℂ) *
      ⟪((intervalCosineZeroMeanBasis a b hab n : intervalZeroMeanL2 a b hab) : intervalL2 a b),
        ((v : intervalZeroMeanL2 a b hab) : intervalL2 a b)⟫_ℂ
  rw [inner_smul_left, Complex.conj_ofReal]

private lemma parseval_hasSum_norm_sq_repr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H) (x : H) :
    HasSum (fun n ↦ ‖b.repr x n‖ ^ 2) (‖x‖ ^ 2) := by
  have hc := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x x)
  have heq : (fun n : ℕ ↦ Complex.reCLM (⟪x, b n⟫_ℂ * ⟪b n, x⟫_ℂ)) =
      fun n : ℕ ↦ ‖b.repr x n‖ ^ 2 := funext fun n ↦ by
    rw [← inner_conj_symm x (b n), ← b.repr_apply_apply]
    simp only [Complex.reCLM_apply, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hsum : Complex.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
    simpa [Complex.reCLM_apply] using inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [heq, hsum] at hc
  exact hc

private lemma spectralGap_of_repr_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H)
    (lam : ℕ → ℝ) (γ : ℝ) (hγ : ∀ n, γ ≤ lam n) {x y : H}
    (hrepr : ∀ n, b.repr y n = (lam n : ℂ) * b.repr x n) :
    HasSum (fun n ↦ lam n * ‖b.repr x n‖ ^ 2) (RCLike.re ⟪x, y⟫_ℂ) ∧
      γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, y⟫_ℂ := by
  have hc := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x y)
  have heq : (fun n : ℕ ↦ Complex.reCLM (⟪x, b n⟫_ℂ * ⟪b n, y⟫_ℂ)) =
      fun n : ℕ ↦ lam n * ‖b.repr x n‖ ^ 2 := funext fun n ↦ by
    rw [← inner_conj_symm x (b n), ← b.repr_apply_apply, ← b.repr_apply_apply, hrepr n]
    have hmul : (starRingEnd ℂ) (b.repr x n) * ((lam n : ℂ) * b.repr x n) =
        ((lam n * ‖b.repr x n‖ ^ 2 : ℝ) : ℂ) := by
      calc (starRingEnd ℂ) (b.repr x n) * ((lam n : ℂ) * b.repr x n)
          = (lam n : ℂ) * ((starRingEnd ℂ) (b.repr x n) * b.repr x n) := by ring
        _ = (lam n : ℂ) * ((‖b.repr x n‖ ^ 2 : ℝ) : ℂ) := by
            rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        _ = _ := by push_cast; rfl
    rw [hmul, Complex.reCLM_apply, Complex.ofReal_re]
  rw [heq] at hc
  change HasSum (fun n ↦ lam n * ‖b.repr x n‖ ^ 2) (RCLike.re ⟪x, y⟫_ℂ) at hc
  have hnorm : HasSum (fun n ↦ γ * ‖b.repr x n‖ ^ 2) (γ * ‖x‖ ^ 2) :=
    (parseval_hasSum_norm_sq_repr b x).mul_left γ
  refine ⟨hc, ?_⟩
  rw [← hnorm.tsum_eq, ← hc.tsum_eq]
  exact Summable.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right (hγ n) (sq_nonneg _))
    hnorm.summable hc.summable

/-- **Parseval quadratic-form identity** for `dirichletLaplacian1D`. -/
theorem parseval_inner_dirichletLaplacian1D (a b : ℝ) (hab : a < b)
    (u : (dirichletLaplacian1D a b hab).domain) :
    HasSum (fun n ↦ intervalEigenvalue a b n *
        ‖(intervalSineBasis a b hab).repr (u : intervalL2 a b) n‖ ^ 2)
      (RCLike.re ⟪(u : intervalL2 a b), dirichletLaplacian1D a b hab u⟫_ℂ) ∧
      RCLike.re ⟪(u : intervalL2 a b), dirichletLaplacian1D a b hab u⟫_ℂ =
        ∑' n : ℕ, intervalEigenvalue a b n *
          ‖(intervalSineBasis a b hab).repr (u : intervalL2 a b) n‖ ^ 2 := by
  have h := (spectralGap_of_repr_mul (intervalSineBasis a b hab) (intervalEigenvalue a b)
    ((Real.pi / (b - a)) ^ 2) (intervalEigenvalue_ge_first hab)
    (intervalSineBasis_repr_dirichletLaplacian1D a b hab u)).1
  exact ⟨h, h.tsum_eq.symm⟩

/-- **Sharp Parseval spectral gap** for `dirichletLaplacian1D`:
$(\pi / (b - a))^2 \|u\|^2 \le \mathrm{Re}\langle u, A u\rangle$. -/
theorem spectralGap_dirichletLaplacian1D (a b : ℝ) (hab : a < b)
    (u : (dirichletLaplacian1D a b hab).domain) :
    (Real.pi / (b - a)) ^ 2 * ‖(u : intervalL2 a b)‖ ^ 2 ≤
      RCLike.re ⟪(u : intervalL2 a b), dirichletLaplacian1D a b hab u⟫_ℂ :=
  (spectralGap_of_repr_mul (intervalSineBasis a b hab) (intervalEigenvalue a b)
    ((Real.pi / (b - a)) ^ 2) (intervalEigenvalue_ge_first hab)
    (intervalSineBasis_repr_dirichletLaplacian1D a b hab u)).2

/-- `dirichletLaplacian1D a b hab` has sharp lower bound $(\pi / (b - a))^2$. -/
theorem hasLowerBound_dirichletLaplacian1D (a b : ℝ) (hab : a < b) :
    (dirichletLaplacian1D a b hab).HasLowerBound ((Real.pi / (b - a)) ^ 2) := by
  rw [LinearPMap.hasLowerBound_def]
  exact spectralGap_dirichletLaplacian1D a b hab

/-- **Parseval quadratic-form identity** for `neumannZeroMeanLaplacian1D`. -/
theorem parseval_inner_neumannZeroMeanLaplacian1D (a b : ℝ) (hab : a < b)
    (v : (neumannZeroMeanLaplacian1D a b hab).domain) :
    HasSum (fun n ↦ intervalEigenvalue a b n *
        ‖(intervalCosineZeroMeanBasis a b hab).repr (v : intervalZeroMeanL2 a b hab) n‖ ^ 2)
      (RCLike.re ⟪(v : intervalZeroMeanL2 a b hab), neumannZeroMeanLaplacian1D a b hab v⟫_ℂ) ∧
      RCLike.re ⟪(v : intervalZeroMeanL2 a b hab), neumannZeroMeanLaplacian1D a b hab v⟫_ℂ =
        ∑' n : ℕ, intervalEigenvalue a b n *
          ‖(intervalCosineZeroMeanBasis a b hab).repr (v : intervalZeroMeanL2 a b hab) n‖ ^ 2 := by
  have h := (spectralGap_of_repr_mul (intervalCosineZeroMeanBasis a b hab) (intervalEigenvalue a b)
    ((Real.pi / (b - a)) ^ 2) (intervalEigenvalue_ge_first hab)
    (intervalCosineZeroMeanBasis_repr_neumannZeroMeanLaplacian1D a b hab v)).1
  exact ⟨h, h.tsum_eq.symm⟩

/-- **Sharp Parseval spectral gap** for `neumannZeroMeanLaplacian1D`:
$(\pi / (b - a))^2 \|v\|^2 \le \mathrm{Re}\langle v, A_* v\rangle$. -/
theorem spectralGap_neumannZeroMeanLaplacian1D (a b : ℝ) (hab : a < b)
    (v : (neumannZeroMeanLaplacian1D a b hab).domain) :
    (Real.pi / (b - a)) ^ 2 * ‖(v : intervalZeroMeanL2 a b hab)‖ ^ 2 ≤
      RCLike.re ⟪(v : intervalZeroMeanL2 a b hab), neumannZeroMeanLaplacian1D a b hab v⟫_ℂ :=
  (spectralGap_of_repr_mul (intervalCosineZeroMeanBasis a b hab) (intervalEigenvalue a b)
    ((Real.pi / (b - a)) ^ 2) (intervalEigenvalue_ge_first hab)
    (intervalCosineZeroMeanBasis_repr_neumannZeroMeanLaplacian1D a b hab v)).2

/-- `neumannZeroMeanLaplacian1D a b hab` has sharp lower bound $(\pi / (b - a))^2$. -/
theorem hasLowerBound_neumannZeroMeanLaplacian1D (a b : ℝ) (hab : a < b) :
    (neumannZeroMeanLaplacian1D a b hab).HasLowerBound ((Real.pi / (b - a)) ^ 2) := by
  rw [LinearPMap.hasLowerBound_def]
  exact spectralGap_neumannZeroMeanLaplacian1D a b hab

/-- Sequence `n ↦ -(intervalEigenvalue a b n)⁻¹` in `ℓ^∞(ℕ, ℂ)` (`a < b`). -/
def invNegEigenvalueSeq (a b : ℝ) (hab : a < b) : ℓ^∞(ℕ, ℂ) :=
  ⟨fun n ↦ -((intervalEigenvalue a b n : ℂ)⁻¹), memℓp_infty ⟨((Real.pi / (b - a)) ^ 2)⁻¹, by
    rintro _ ⟨n, rfl⟩
    change ‖-((intervalEigenvalue a b n : ℂ)⁻¹)‖ ≤ ((Real.pi / (b - a)) ^ 2)⁻¹
    rw [norm_neg, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (intervalEigenvalue_pos hab n).le]
    exact inv_anti₀ (sq_pos_of_pos (div_pos Real.pi_pos (sub_pos.2 hab)))
      (intervalEigenvalue_ge_first hab n)⟩⟩

@[simp] theorem invNegEigenvalueSeq_apply (a b : ℝ) (hab : a < b) (n : ℕ) :
    invNegEigenvalueSeq a b hab n = -((intervalEigenvalue a b n : ℂ)⁻¹) := rfl

private lemma tendsto_norm_invNegEigenvalueSeq_cofinite {a b : ℝ} (hab : a < b) :
    Tendsto (fun n ↦ ‖invNegEigenvalueSeq a b hab n‖) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop]
  have heq : (fun n ↦ ‖invNegEigenvalueSeq a b hab n‖) = fun n ↦ (intervalEigenvalue a b n)⁻¹ := by
    ext n
    rw [invNegEigenvalueSeq_apply, norm_neg, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (intervalEigenvalue_pos hab n).le]
  rw [heq]
  exact tendsto_inv_atTop_zero.comp (tendsto_intervalEigenvalue_atTop hab)

private lemma resolvent_zero_eq_of_repr_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H} (b : HilbertBasis ℕ ℂ H)
    {a c : ℝ} (hac : a < c) (h0 : (0 : ℂ) ∈ A.continuousResolventSet)
    (hrepr : ∀ (x : A.domain) (n : ℕ),
      b.repr (A x) n = (intervalEigenvalue a c n : ℂ) * b.repr (x : H) n) :
    A.resolvent 0 =
      b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((lp.diagonalCLM (p := 2) (invNegEigenvalueSeq a c hac)).comp
          b.repr.toContinuousLinearEquiv.toContinuousLinearMap) := by
  have hres := LinearPMap.isResolventAt_resolvent h0
  ext1 y
  apply b.repr.injective
  ext n
  have hdom : A.resolvent 0 y ∈ A.domain := hres.mem_domain y
  have hsub := hres.smul_sub_apply y
  rw [zero_smul, zero_sub] at hsub
  have hAy : A ⟨A.resolvent 0 y, hdom⟩ = -y := neg_inj.mp (by simpa using hsub)
  have hm := hrepr ⟨A.resolvent 0 y, hdom⟩ n
  rw [hAy, map_neg] at hm
  have hne : (intervalEigenvalue a c n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (intervalEigenvalue_pos hac n).ne'
  have hcoord : b.repr (A.resolvent 0 y) n =
      -((intervalEigenvalue a c n : ℂ)⁻¹) * b.repr y n := by
    calc b.repr (A.resolvent 0 y) n
        = (intervalEigenvalue a c n : ℂ)⁻¹ *
            ((intervalEigenvalue a c n : ℂ) * b.repr (A.resolvent 0 y) n) := by
          rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = (intervalEigenvalue a c n : ℂ)⁻¹ * -(b.repr y n) := by
          change _ = _ * ((-b.repr y) n); rw [← hm]
      _ = _ := by ring
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply,
    lp.diagonalCLM_apply, invNegEigenvalueSeq_apply] using hcoord

/-- **Diagonalization of `(dirichletLaplacian1D a b hab).resolvent 0`** in `intervalSineBasis`. -/
theorem dirichletLaplacian1D_resolvent_zero_eq (a b : ℝ) (hab : a < b) :
    (dirichletLaplacian1D a b hab).resolvent 0 =
      (intervalSineBasis a b hab).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((lp.diagonalCLM (p := 2) (invNegEigenvalueSeq a b hab)).comp
          (intervalSineBasis a b hab).repr.toContinuousLinearEquiv.toContinuousLinearMap) :=
  resolvent_zero_eq_of_repr_mul (intervalSineBasis a b hab) hab
    (zero_mem_resolventSet_dirichletLaplacian1D a b hab)
    (intervalSineBasis_repr_dirichletLaplacian1D a b hab)

/-- `(dirichletLaplacian1D a b hab).resolvent 0` is a compact operator. -/
theorem isCompactOperator_resolvent_zero_dirichletLaplacian1D (a b : ℝ) (hab : a < b) :
    IsCompactOperator ((dirichletLaplacian1D a b hab).resolvent 0) := by
  rw [dirichletLaplacian1D_resolvent_zero_eq]
  have hdiag : IsCompactOperator (lp.diagonalCLM (p := 2) (invNegEigenvalueSeq a b hab)) :=
    lp.isCompactOperator_diagonalCLM (invNegEigenvalueSeq a b hab)
      (tendsto_norm_invNegEigenvalueSeq_cofinite hab)
  rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact (hdiag.comp_clm _).clm_comp _

/-- `dirichletLaplacian1D a b hab` has compact resolvent (`HasCompactResolvent`). -/
theorem hasCompactResolvent_dirichletLaplacian1D (a b : ℝ) (hab : a < b) :
    (dirichletLaplacian1D a b hab).HasCompactResolvent :=
  LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    (zero_mem_resolventSet_dirichletLaplacian1D a b hab)
    (isCompactOperator_resolvent_zero_dirichletLaplacian1D a b hab)

/-- Every resolvent `(dirichletLaplacian1D a b hab).resolvent z` (`z ∈ continuousResolventSet`) is
compact. -/
theorem isCompactOperator_resolvent_dirichletLaplacian1D (a b : ℝ) (hab : a < b) {z : ℂ}
    (hz : z ∈ (dirichletLaplacian1D a b hab).continuousResolventSet) :
    IsCompactOperator ((dirichletLaplacian1D a b hab).resolvent z) :=
  (hasCompactResolvent_dirichletLaplacian1D a b hab).isCompactOperator_resolvent hz

/-- **Diagonalization of `(neumannZeroMeanLaplacian1D a b hab).resolvent 0`** in
`intervalCosineZeroMeanBasis`. -/
theorem neumannZeroMeanLaplacian1D_resolvent_zero_eq (a b : ℝ) (hab : a < b) :
    (neumannZeroMeanLaplacian1D a b hab).resolvent 0 =
      ((intervalCosineZeroMeanBasis a b hab).repr.symm.toContinuousLinearEquiv :
          _ →L[ℂ] _).comp
        ((lp.diagonalCLM (p := 2) (invNegEigenvalueSeq a b hab)).comp
          ((intervalCosineZeroMeanBasis a b hab).repr.toContinuousLinearEquiv : _ →L[ℂ] _)) :=
  resolvent_zero_eq_of_repr_mul (intervalCosineZeroMeanBasis a b hab) hab
    (zero_mem_resolventSet_neumannZeroMeanLaplacian1D a b hab)
    (intervalCosineZeroMeanBasis_repr_neumannZeroMeanLaplacian1D a b hab)

/-- `(neumannZeroMeanLaplacian1D a b hab).resolvent 0` is a compact operator. -/
theorem isCompactOperator_resolvent_zero_neumannZeroMeanLaplacian1D (a b : ℝ) (hab : a < b) :
    IsCompactOperator ((neumannZeroMeanLaplacian1D a b hab).resolvent 0) := by
  rw [neumannZeroMeanLaplacian1D_resolvent_zero_eq]
  have hdiag : IsCompactOperator (lp.diagonalCLM (p := 2) (invNegEigenvalueSeq a b hab)) :=
    lp.isCompactOperator_diagonalCLM (invNegEigenvalueSeq a b hab)
      (tendsto_norm_invNegEigenvalueSeq_cofinite hab)
  rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact (hdiag.comp_clm _).clm_comp _

/-- `neumannZeroMeanLaplacian1D a b hab` has compact resolvent (`HasCompactResolvent`). -/
theorem hasCompactResolvent_neumannZeroMeanLaplacian1D (a b : ℝ) (hab : a < b) :
    (neumannZeroMeanLaplacian1D a b hab).HasCompactResolvent :=
  LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    (zero_mem_resolventSet_neumannZeroMeanLaplacian1D a b hab)
    (isCompactOperator_resolvent_zero_neumannZeroMeanLaplacian1D a b hab)

/-- Every resolvent `(neumannZeroMeanLaplacian1D a b hab).resolvent z`
(`z ∈ continuousResolventSet`) is compact. -/
theorem isCompactOperator_resolvent_neumannZeroMeanLaplacian1D (a b : ℝ) (hab : a < b) {z : ℂ}
    (hz : z ∈ (neumannZeroMeanLaplacian1D a b hab).continuousResolventSet) :
    IsCompactOperator ((neumannZeroMeanLaplacian1D a b hab).resolvent z) :=
  (hasCompactResolvent_neumannZeroMeanLaplacian1D a b hab).isCompactOperator_resolvent hz

end SpectralTheory

/-! ### 5. Concrete `(0, π)` Witnesses -/

section Witnesses

theorem intervalEigenvalue_zero_pi (n : ℕ) :
    intervalEigenvalue 0 Real.pi n = ((n + 1 : ℕ) : ℝ) ^ 2 := by
  simp [intervalEigenvalue_apply, intervalFreq_apply, Real.pi_pos.ne']

theorem intervalEigenvalue_zero_pi_zero : intervalEigenvalue 0 Real.pi 0 = 1 := by
  simp

/-- Concrete `(0, π)` witness for `dirichletLaplacian1D`: ground-state eigenmode
`e₀(x) = √(2/π) sin x` with eigenvalue `1`, unit norm, sharp Poincaré equality `1 = 1`, compact
resolvent, and non-membership of the constant function `1`. -/
theorem dirichletLaplacian1D_zero_pi_witness :
    let hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    let A := dirichletLaplacian1D 0 Real.pi hpi
    let e₀ := intervalSineBasis 0 Real.pi hpi 0
    ∃ he₀ : e₀ ∈ A.domain,
      ‖e₀‖ = 1 ∧
      A ⟨e₀, he₀⟩ = (1 : ℂ) • e₀ ∧
      (Real.pi / (Real.pi - 0)) ^ 2 * ‖e₀‖ ^ 2 = RCLike.re ⟪e₀, A ⟨e₀, he₀⟩⟫_ℂ ∧
      A.HasCompactResolvent ∧
      toIntervalL2 (fun _ ↦ (1 : ℂ))
        (TauCeti.isInL2Interval_of_continuousOn continuousOn_const) ∉ A.domain := by
  intro hpi A e₀
  have he₀ : e₀ ∈ A.domain := intervalSineBasis_mem_dirichletLaplacian1D_domain 0 Real.pi hpi 0
  have hnorm : ‖e₀‖ = 1 := (intervalSineBasis 0 Real.pi hpi).orthonormal.1 0
  have heig : A ⟨e₀, he₀⟩ = (1 : ℂ) • e₀ := by
    simpa only [intervalEigenvalue_zero_pi_zero, Complex.ofReal_one] using
      dirichletLaplacian1D_intervalSineBasis 0 Real.pi hpi 0
  refine ⟨he₀, hnorm, heig, ?_, hasCompactResolvent_dirichletLaplacian1D 0 Real.pi hpi,
    const_one_notMem_dirichletLaplacian1D_domain hpi⟩
  rw [heig, one_smul, inner_self_eq_norm_sq_to_K, hnorm]
  simp [sub_zero]

/-- Concrete `(0, π)` witness for `neumannZeroMeanLaplacian1D`: ground-state eigenmode
`e₀^*(x) = √(2/π) cos x` with eigenvalue `1`, unit norm, sharp Poincaré equality `1 = 1`, and
compact resolvent. -/
theorem neumannZeroMeanLaplacian1D_zero_pi_witness :
    let hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    let Astar := neumannZeroMeanLaplacian1D 0 Real.pi hpi
    let e₀ := intervalCosineZeroMeanBasis 0 Real.pi hpi 0
    ∃ he₀ : e₀ ∈ Astar.domain,
      ‖e₀‖ = 1 ∧
      Astar ⟨e₀, he₀⟩ = (1 : ℂ) • e₀ ∧
      (Real.pi / (Real.pi - 0)) ^ 2 * ‖e₀‖ ^ 2 = RCLike.re ⟪e₀, Astar ⟨e₀, he₀⟩⟫_ℂ ∧
      Astar.HasCompactResolvent := by
  intro hpi Astar e₀
  have he₀ : e₀ ∈ Astar.domain :=
    intervalCosineZeroMeanBasis_mem_neumannZeroMeanLaplacian1D_domain 0 Real.pi hpi 0
  have hnorm : ‖e₀‖ = 1 := (intervalCosineZeroMeanBasis 0 Real.pi hpi).orthonormal.1 0
  have heig : Astar ⟨e₀, he₀⟩ = (1 : ℂ) • e₀ := by
    simpa only [intervalEigenvalue_zero_pi_zero, Complex.ofReal_one] using
      neumannZeroMeanLaplacian1D_intervalCosineZeroMeanBasis 0 Real.pi hpi 0
  refine ⟨he₀, hnorm, heig, ?_, hasCompactResolvent_neumannZeroMeanLaplacian1D 0 Real.pi hpi⟩
  rw [heig, one_smul, inner_self_eq_norm_sq_to_K, hnorm]
  simp [sub_zero]

end Witnesses

end IntervalLaplacian
