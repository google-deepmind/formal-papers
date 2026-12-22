module

public import PaperLib.Analysis.FractionalCalculus.CaputoAutonomous
public import PaperLib.Analysis.FractionalCalculus.CaputoExistence

import PaperLib.Analysis.FractionalCalculus.Substantial
import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Linearization Instability for Autonomous Caputo Fractional Differential Systems

Establishes the nonlinear Matignon spectral instability theorem for autonomous Caputo fractional
differential systems $({}^C D_{0^+}^q y)(t) = f(y(t))$ of order $q \in (0, 1)$ around an
equilibrium $x_e$ on finite-dimensional real Euclidean space whenever the Jacobian matrix $M$ at
$x_e$ has a nonzero eigenvalue $\lambda_0$ in the unstable sector $|\arg \lambda_0| < \pi q / 2$.

## Main declarations

- `Complex.exists_cpow_eq_and_re_pos_of_abs_arg_lt`: right half-plane fractional root in the
  unstable sector $|\arg \lambda| < \pi q / 2$.
- `ODE.exists_smooth_radial_cutoff_field`: smooth radial cutoff preserving local $C^{1, 1}$
  regularity, global Lipschitz growth, and linear asymptotics.
- `ODE.not_isCaputoLyapunovStable_of_eigval_sector`,
  `ODE.not_isCaputoLocallyAsymptoticallyStable_of_eigval_sector`,
  `ODE.not_isCaputoLyapunovStable_of_contDiffAt`: sectorial linearization instability theorems
  (under $C^{1, 1}$ or $C^2$ regularity).
- `ODE.not_isCaputoLyapunovStable_of_pos_eigenvalue`,
  `ODE.not_isCaputoLyapunovStable_of_pos_eigenvalue_of_contDiffAt`: positive real eigenvalue
  instability criteria.
- `ODE.not_isCaputoLyapunovStable_pos_mul`, `ODE.not_isCaputoLyapunovStable_jordanBlock_pos`:
  scalar positive multiplication and non-diagonalizable positive Jordan-block witnesses.

## References

* Gheorghe Ivan, *A general method for stability controllability in the theory of
  fractional-order differential systems*, arXiv:2210.12751 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Matrix NNReal Real Topology

/-! ### 1. Right Half-Plane Fractional Roots in the Unstable Sector -/

namespace Complex

private noncomputable def sectorRoot (q : ℝ) (lam : ℂ) : ℂ :=
  ((‖lam‖ ^ (1 / q) : ℝ) : ℂ) * Complex.exp (((Complex.arg lam / q : ℝ) : ℂ) * Complex.I)

private lemma sectorRoot_ne_zero (q : ℝ) (lam : ℂ) (hlam : lam ≠ 0) : sectorRoot q lam ≠ 0 :=
  mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hlam) _).ne')
    (Complex.exp_ne_zero _)

private lemma sectorRoot_re_pos {q : ℝ} (hq0 : 0 < q) {lam : ℂ} (hlam : lam ≠ 0)
    (harg : |Complex.arg lam| < Real.pi * q / 2) : 0 < (sectorRoot q lam).re := by
  have hnorm : 0 < ‖lam‖ ^ (1 / q) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hlam) _
  have htheta : Complex.arg lam / q ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Ioo, ← abs_lt, abs_div, abs_of_pos hq0, div_lt_iff₀ hq0]
    exact harg.trans_eq (by ring)
  have hre : (sectorRoot q lam).re = ‖lam‖ ^ (1 / q) * Real.cos (Complex.arg lam / q) := by
    dsimp only [sectorRoot]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      zero_mul, sub_zero]
  rw [hre]
  exact mul_pos hnorm (Real.cos_pos_of_mem_Ioo htheta)

private lemma sectorRoot_cpow_eq {q : ℝ} (hq0 : 0 < q) {lam : ℂ} (hlam : lam ≠ 0)
    (harg : |Complex.arg lam| < Real.pi * q / 2) : sectorRoot q lam ^ (q : ℂ) = lam := by
  have hr : 0 < ‖lam‖ ^ (1 / q) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hlam) _
  have htheta : |Complex.arg lam / q| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos hq0, div_lt_iff₀ hq0]; exact harg.trans_eq (by ring)
  let z : ℂ :=
    ((Real.log (‖lam‖ ^ (1 / q)) : ℝ) : ℂ) + ((Complex.arg lam / q : ℝ) : ℂ) * Complex.I
  have hsr : sectorRoot q lam = Complex.exp z := by
    dsimp only [sectorRoot, z]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
  have hzim : z.im = Complex.arg lam / q := by simp [z]
  have h1 : -Real.pi < z.im := by rw [hzim]; linarith [(abs_lt.mp htheta).1, Real.pi_pos]
  have h2 : z.im ≤ Real.pi := by rw [hzim]; linarith [(abs_lt.mp htheta).2, Real.pi_pos]
  have hlog : Complex.log lam = (Real.log ‖lam‖ : ℂ) + (Complex.arg lam : ℂ) * Complex.I := by
    rw [← Complex.log_re lam, ← Complex.log_im lam, Complex.re_add_im]
  have hmul : z * (q : ℂ) = Complex.log lam := by
    dsimp only [z]; rw [Real.log_rpow (norm_pos_iff.mpr hlam), hlog]
    push_cast; field_simp [hq0.ne']
  rw [hsr, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp h1 h2, hmul,
    Complex.exp_log hlam]

/-- Any nonzero complex number `lam` in the sector `|arg lam| < π * q / 2` (`0 < q < 1`)
admits a complex `q`-th root `σ` in the open right half-plane `0 < σ.re`. -/
theorem exists_cpow_eq_and_re_pos_of_abs_arg_lt {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1)
    {lam : ℂ} (hlam : lam ≠ 0) (harg : |Complex.arg lam| < Real.pi * q / 2) :
    ∃ σ : ℂ, σ ≠ 0 ∧ 0 < σ.re ∧ σ ^ (q : ℂ) = lam :=
  ⟨sectorRoot q lam, sectorRoot_ne_zero q lam hlam, sectorRoot_re_pos hq0 hlam harg,
    sectorRoot_cpow_eq hq0 hlam harg⟩

private lemma sectorRoot_eq_of_re_pos {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) {s z : ℂ}
    (hs_re : 0 < s.re) (hpow : s ^ (q : ℂ) = z) :
    z ≠ 0 ∧ |Complex.arg z| < Real.pi * q / 2 ∧ s = sectorRoot q z := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs_re
  have hz_ne : z ≠ 0 := by
    rw [← hpow, Complex.cpow_def_of_ne_zero hs_ne]; exact Complex.exp_ne_zero _
  have hs_arg : |Complex.arg s| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_re)
  have hlog_s : Complex.log s * (q : ℂ) =
      ((q * Real.log ‖s‖ : ℝ) : ℂ) + ((q * Complex.arg s : ℝ) : ℂ) * Complex.I := by
    have hslog : Complex.log s = (Real.log ‖s‖ : ℂ) + (Complex.arg s : ℂ) * Complex.I := by
      rw [← Complex.log_re s, ← Complex.log_im s, Complex.re_add_im]
    rw [hslog]; push_cast; ring
  have him_lo : -Real.pi < (Complex.log s * (q : ℂ)).im := by
    rw [hlog_s]; simp; nlinarith [(abs_lt.mp hs_arg).1, Real.pi_pos]
  have him_hi : (Complex.log s * (q : ℂ)).im ≤ Real.pi := by
    rw [hlog_s]; simp; nlinarith [(abs_lt.mp hs_arg).2, Real.pi_pos]
  have hlog_z : Complex.log z = Complex.log s * (q : ℂ) := by
    rw [← hpow, Complex.cpow_def_of_ne_zero hs_ne, Complex.log_exp him_lo him_hi]
  have harg_z : Complex.arg z = q * Complex.arg s := by
    have := congrArg Complex.im hlog_z; rw [Complex.log_im, hlog_s] at this; simpa using this
  have habs_arg_z : |Complex.arg z| < Real.pi * q / 2 := by
    rw [harg_z, abs_mul, abs_of_pos hq0]; nlinarith [hs_arg]
  have hnorm_s : ‖z‖ ^ (1 / q) = ‖s‖ := by
    have hnz : ‖z‖ = ‖s‖ ^ q := by
      rw [← hpow, Complex.norm_cpow_of_ne_zero hs_ne]; simp
    rw [hnz, ← Real.rpow_mul (norm_nonneg s), mul_one_div_cancel hq0.ne', Real.rpow_one]
  refine ⟨hz_ne, habs_arg_z, ?_⟩
  dsimp only [sectorRoot]
  rw [hnorm_s, harg_z, mul_div_cancel_left₀ _ hq0.ne', Complex.norm_mul_exp_arg_mul_I]

end Complex

/-! ### 2. Smooth Radial Cutoff Extension on Real Hilbert Spaces -/

namespace ODE

private lemma norm_smul_sub_smul_le' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (u v : E) : ‖a • u - b • v‖ ≤ |a - b| * ‖u‖ + |b| * ‖u - v‖ := by
  rw [show a • u - b • v = (a - b) • u + b • (u - v) by rw [sub_smul, smul_sub]; abel]
  exact (norm_add_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs]; rfl)

private lemma norm_smulRight_sub_smulRight_le' {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (c d : H →L[ℝ] ℝ) (u v : H) :
    ‖c.smulRight u - d.smulRight v‖ ≤ ‖c - d‖ * ‖u‖ + ‖d‖ * ‖u - v‖ := by
  rw [show c.smulRight u - d.smulRight v = (c - d).smulRight u + d.smulRight (u - v) from by
    ext w; simp [sub_smul, smul_sub]]
  exact (norm_add_le _ _).trans (by simp only [ContinuousLinearMap.norm_smulRight_apply]; rfl)

private lemma smoothTransition_deriv_props :
    ∃ L₁ L₂ : ℝ≥0, (∀ u : ℝ, ‖deriv Real.smoothTransition u‖ ≤ L₁) ∧
      (∀ u : ℝ, u ≤ 0 → deriv Real.smoothTransition u = 0) ∧
      LipschitzWith L₁ Real.smoothTransition ∧
      LipschitzWith L₂ (deriv Real.smoothTransition) := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 1)
    ((@Real.smoothTransition.contDiff 2).continuous_deriv (by decide)).continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 1)
    (((@Real.smoothTransition.contDiff 2).deriv').continuous_deriv (le_refl 1)).continuousOn
  have hd_neg : ∀ u < 0, deriv Real.smoothTransition u = 0 := fun u hu ↦
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Iio 0, Iio_mem_nhds hu,
      fun _ x ↦ Real.smoothTransition.zero_of_nonpos x.le⟩).deriv_eq.trans (deriv_const u 0)
  have hd_nonpos : ∀ u ≤ 0, deriv Real.smoothTransition u = 0 := fun u hu ↦ hu.lt_or_eq.elim
    (hd_neg u) fun h ↦ by
      subst h
      have hc : ContinuousAt (deriv Real.smoothTransition) 0 :=
        ((@Real.smoothTransition.contDiff 2).continuous_deriv (by decide)).continuousAt
      have ht : Tendsto (deriv Real.smoothTransition) (𝓝[<] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun v hv ↦ (hd_neg v hv).symm)
      exact tendsto_nhds_unique hc.continuousWithinAt.tendsto ht
  have hd1 : ∀ u ∉ Icc (0 : ℝ) 1, deriv Real.smoothTransition u = 0 := fun u hu ↦ by
    rcases not_and_or.mp hu with h | h
    · exact hd_neg u (not_le.mp h)
    · exact (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 1, Ioi_mem_nhds (not_le.mp h),
        fun _ x ↦ Real.smoothTransition.one_of_one_le x.le⟩).deriv_eq.trans (deriv_const u 1)
  have hd2 : ∀ u ∉ Icc (0 : ℝ) 1, deriv (deriv Real.smoothTransition) u = 0 := fun u hu ↦ by
    rcases not_and_or.mp hu with h | h
    · exact (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Iio 0, Iio_mem_nhds (not_le.mp h),
        fun x hx ↦ hd1 x fun h' ↦ not_lt.mpr h'.1 hx⟩).deriv_eq.trans (deriv_const u 0)
    · exact (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 1, Ioi_mem_nhds (not_le.mp h),
        fun x hx ↦ hd1 x fun h' ↦ not_lt.mpr h'.2 hx⟩).deriv_eq.trans (deriv_const u 0)
  let L₁ : ℝ≥0 := ⟨max M₁ 0, le_max_right _ _⟩
  let L₂ : ℝ≥0 := ⟨max M₂ 0, le_max_right _ _⟩
  have hb1 : ∀ u, ‖deriv Real.smoothTransition u‖ ≤ L₁ := fun u ↦
    if hu : u ∈ Icc 0 1 then (hM₁ u hu).trans (le_max_left _ _) else by simp [hd1 u hu]
  have hb2 : ∀ u, ‖deriv (deriv Real.smoothTransition) u‖ ≤ L₂ := fun u ↦
    if hu : u ∈ Icc 0 1 then (hM₂ u hu).trans (le_max_left _ _) else by simp [hd2 u hu]
  exact ⟨L₁, L₂, hb1, hd_nonpos,
    lipschitzWith_of_nnNorm_deriv_le ((@Real.smoothTransition.contDiff 1).differentiable
      one_ne_zero) (fun u ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hb1 u),
    lipschitzWith_of_nnNorm_deriv_le (@Real.smoothTransition.contDiff 2).differentiable_deriv_two
      (fun u ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hb2 u)⟩

/-- Smooth radial cutoff extension of a $C^{1, 1}$ vector field `f` on a closed ball
`closedBall 0 r` around a continuous linear map `M`. -/
theorem exists_smooth_radial_cutoff_field {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (M : H →L[ℝ] H) (f : H → H) (f' : H → H →L[ℝ] H) {r : ℝ} (hr : 0 < r) (K L : ℝ≥0)
    (hf_deriv : ∀ x ∈ Metric.closedBall 0 r, HasFDerivAt f (f' x) x)
    (hf_lip : LipschitzOnWith K f (Metric.closedBall 0 r))
    (hf'_lip : LipschitzOnWith L f' (Metric.closedBall 0 r)) :
    ∃ (ftilde : H → H) (ftilde' : H → H →L[ℝ] H) (Ktilde : ℝ≥0),
      (∀ x, HasFDerivAt ftilde (ftilde' x) x) ∧ LipschitzWith Ktilde ftilde ∧
      (∀ R : ℝ, ∃ L' : ℝ≥0, LipschitzOnWith L' ftilde' (Metric.closedBall 0 R)) ∧
      (∀ x, ‖x‖ ≤ r / 2 → ftilde x = f x) ∧ (∀ x, r ≤ ‖x‖ → ftilde x = M x) ∧
      (∀ x, ∃ c ∈ Set.Icc (0 : ℝ) 1, ftilde x - M x = c • (f x - M x)) := by
  obtain ⟨C₁, L₂, hψ₁_bd, hψ₁_nonpos, hψ₁_lip, hψ₂_lip⟩ := smoothTransition_deriv_props
  have hinner_bd : ∀ z : H, ‖innerSL ℝ z‖ ≤ ‖z‖ := fun z ↦ ContinuousLinearMap.opNorm_le_bound _
    (norm_nonneg z) fun w ↦ by simpa [innerSL_apply_apply] using abs_real_inner_le_norm z w
  let d : ℝ := r ^ 2 - (r / 2) ^ 2
  have hd_pos : 0 < d := by dsimp [d]; nlinarith
  let u : H → ℝ := fun x ↦ (r ^ 2 - ‖x‖ ^ 2) / d
  let ψ : H → ℝ := fun x ↦ Real.smoothTransition (u x)
  let ftilde : H → H := fun x ↦ M x + ψ x • (f x - M x)
  let gψ : H → ℝ := fun x ↦ deriv Real.smoothTransition (u x) * (-2 / d)
  let ftilde' : H → H →L[ℝ] H := fun x ↦
    M + ψ x • (f' x - M) + (gψ x • innerSL ℝ x).smulRight (f x - M x)
  have hu_nonpos : ∀ x : H, r ≤ ‖x‖ → u x ≤ 0 := fun x hx ↦
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) hd_pos.le
  have hft_outer : ∀ x : H, r ≤ ‖x‖ → ftilde x = M x := fun x hx ↦ by
    simp [ftilde, ψ, Real.smoothTransition.zero_of_nonpos (hu_nonpos x hx)]
  have hft'_outer : ∀ x : H, r ≤ ‖x‖ → ftilde' x = M := fun x hx ↦ by
    have hu0 := hu_nonpos x hx
    simp [ftilde', ψ, gψ, Real.smoothTransition.zero_of_nonpos hu0, hψ₁_nonpos _ hu0]
  have hft_deriv : ∀ x, HasFDerivAt ftilde (ftilde' x) x := fun x ↦ by
    by_cases hx : ‖x‖ ≤ r
    · have hxcb : x ∈ Metric.closedBall (0 : H) r := by simpa [dist_zero_right] using hx
      have hu_d : HasFDerivAt u ((-2 / d) • innerSL ℝ x) x :=
        ((((hasFDerivAt_const (r ^ 2) x).sub (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul
          d⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
            simp only [u, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul, Pi.sub_apply])).congr_fderiv
          (by ext w; simp [div_eq_mul_inv]; ring)
      have hψd :=
        ((@Real.smoothTransition.contDiff 1).differentiable one_ne_zero (u x)).hasDerivAt
      refine (M.hasFDerivAt.add ((hψd.comp_hasFDerivAt x hu_d).smul
        ((hf_deriv x hxcb).sub M.hasFDerivAt))).congr_fderiv ?_
      ext w; simp [ftilde', gψ, ψ, mul_smul]; abel
    · rw [hft'_outer x (not_le.mp hx).le]
      exact M.hasFDerivAt.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{z : H | r < ‖z‖}, (isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hx),
          fun z hz ↦ hft_outer z hz.le⟩)
  have h0_mem : (0 : H) ∈ Metric.closedBall (0 : H) r := Metric.mem_closedBall_self hr.le
  let Mdiff : ℝ := ‖f 0‖ + ((K : ℝ) + ‖M‖) * r
  let Mdiff' : ℝ := ‖f' 0 - M‖ + (L : ℝ) * r
  have hf_sub_bd : ∀ x ∈ Metric.closedBall (0 : H) r, ‖f x - M x‖ ≤ Mdiff := fun x hx ↦ by
    have hxn : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hf0 := (hf_lip.norm_sub_le hx h0_mem).trans (by
      simpa [sub_zero] using mul_le_mul_of_nonneg_left hxn K.coe_nonneg)
    have hfx : ‖f x‖ ≤ ‖f 0‖ + (K : ℝ) * r := by
      have := norm_add_le (f x - f 0) (f 0); rw [sub_add_cancel] at this; linarith
    exact (norm_sub_le _ _).trans ((add_le_add hfx ((M.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hxn (norm_nonneg _)))).trans_eq (by dsimp [Mdiff]; ring))
  have hf'_sub_bd : ∀ x ∈ Metric.closedBall (0 : H) r, ‖f' x - M‖ ≤ Mdiff' := fun x hx ↦ by
    have hxn : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hfp := (hf'_lip.norm_sub_le hx h0_mem).trans (by
      simpa [sub_zero] using mul_le_mul_of_nonneg_left hxn L.coe_nonneg)
    have := norm_add_le (f' x - f' 0) (f' 0 - M)
    rw [show f' x - f' 0 + (f' 0 - M) = f' x - M by abel] at this; dsimp [Mdiff']; linarith
  have hg_abs : ∀ z : H, |gψ z| ≤ (C₁ : ℝ) * (2 / d) := fun z ↦ by
    dsimp [gψ]; rw [abs_mul, abs_div, abs_neg, abs_two, abs_of_pos hd_pos]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hψ₁_bd (u z))
      (by positivity)
  let C_bd : ℝ := ‖M‖ + Mdiff' + (C₁ : ℝ) * (2 / d) * r * Mdiff
  have hft'_bd : ∀ x, ‖ftilde' x‖ ≤ C_bd := fun x ↦ by
    by_cases hx : ‖x‖ ≤ r
    · have hxcb : x ∈ Metric.closedBall (0 : H) r := by simpa [dist_zero_right] using hx
      have h1 : ‖M + ψ x • (f' x - M)‖ ≤ ‖M‖ + Mdiff' := (norm_add_le _ _).trans
        (add_le_add le_rfl (by
          rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
          exact (mul_le_mul_of_nonneg_left (hf'_sub_bd x hxcb)
            (Real.smoothTransition.nonneg _)).trans
            (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _))))
      have h2 : ‖(gψ x • innerSL ℝ x).smulRight (f x - M x)‖ ≤
          (C₁ : ℝ) * (2 / d) * r * Mdiff := by
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (mul_le_mul (hg_abs x) ((hinner_bd x).trans hx) (norm_nonneg _)
          (by positivity)) (hf_sub_bd x hxcb) (norm_nonneg _) (by positivity)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    · rw [hft'_outer x (not_le.mp hx).le]
      have hnn : 0 ≤ Mdiff' + (C₁ : ℝ) * (2 / d) * r * Mdiff := by positivity
      dsimp [C_bd]; linarith
  have hft_lip : LipschitzWith ⟨C_bd, by positivity⟩ ftilde := LipschitzWith.of_dist_le_mul
    fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ ↦ (hft_deriv z).hasFDerivWithinAt) (fun z _ ↦ hft'_bd z) trivial trivial
  have hft'_loc : ∀ R : ℝ, ∃ L' : ℝ≥0, LipschitzOnWith L' ftilde' (Metric.closedBall 0 R) :=
    fun R ↦ by
      let S : ℝ := max R r
      have hS_pos : 0 < S := lt_of_lt_of_le hr (le_max_right R r)
      have hu_lip : ∀ x ∈ Metric.closedBall (0 : H) S, ∀ y ∈ Metric.closedBall (0 : H) S,
          |u x - u y| ≤ (2 * S / d) * ‖x - y‖ := fun x hx y hy ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hx hy
        have hsq : |‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ 2 * S * ‖x - y‖ := by
          rw [show ‖y‖ ^ 2 - ‖x‖ ^ 2 = (‖y‖ + ‖x‖) * (‖y‖ - ‖x‖) by ring, abs_mul,
            abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev y x))
            (abs_nonneg _) (by positivity)
        dsimp [u]; rw [← sub_div, abs_div, abs_of_pos hd_pos,
          show r ^ 2 - ‖x‖ ^ 2 - (r ^ 2 - ‖y‖ ^ 2) = ‖y‖ ^ 2 - ‖x‖ ^ 2 by ring]
        exact (div_le_div_of_nonneg_right hsq hd_pos.le).trans_eq (by ring)
      have hψ_lip : ∀ x ∈ Metric.closedBall (0 : H) S, ∀ y ∈ Metric.closedBall (0 : H) S,
          |ψ x - ψ y| ≤ (C₁ : ℝ) * (2 * S / d) * ‖x - y‖ := fun x hx y hy ↦ by
        have hd : |ψ x - ψ y| ≤ (C₁ : ℝ) * dist (u x) (u y) := hψ₁_lip.dist_le_mul (u x) (u y)
        rw [Real.dist_eq] at hd
        exact hd.trans ((mul_le_mul_of_nonneg_left (hu_lip x hx y hy) C₁.coe_nonneg).trans_eq
          (by ring))
      have hg_lip : ∀ x ∈ Metric.closedBall (0 : H) S, ∀ y ∈ Metric.closedBall (0 : H) S,
          |gψ x - gψ y| ≤ (L₂ : ℝ) * (2 / d) * (2 * S / d) * ‖x - y‖ := fun x hx y hy ↦ by
        dsimp [gψ]; rw [← sub_mul, abs_mul, abs_div, abs_neg, abs_two, abs_of_pos hd_pos]
        have hd := hψ₂_lip.dist_le_mul (u x) (u y); rw [Real.dist_eq] at hd
        exact (mul_le_mul_of_nonneg_right (hd.trans (mul_le_mul_of_nonneg_left
          (hu_lip x hx y hy) L₂.coe_nonneg)) (by positivity)).trans_eq (by ring)
      let A₁ : ℝ := (C₁ : ℝ) * (2 * S / d) * Mdiff' + (L : ℝ)
      let A₂ : ℝ := ((L₂ : ℝ) * (2 / d) * (2 * S / d) * r + (C₁ : ℝ) * (2 / d)) * Mdiff +
        (C₁ : ℝ) * (2 / d) * r * ((K : ℝ) + ‖M‖)
      let C' : ℝ := A₁ + A₂
      have hC'_nn : 0 ≤ C' := by positivity
      have hsub_le : ∀ x ∈ Metric.closedBall (0 : H) r, ∀ y ∈ Metric.closedBall (0 : H) S,
          ‖ftilde' x - ftilde' y‖ ≤ C' * ‖x - y‖ := fun x hx y hy ↦ by
        have hxS : x ∈ Metric.closedBall (0 : H) S :=
          Metric.closedBall_subset_closedBall (le_max_right R r) hx
        have hx_n : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
        by_cases hyr : y ∈ Metric.closedBall (0 : H) r
        · have h1 : ‖ψ x • (f' x - M) - ψ y • (f' y - M)‖ ≤ A₁ * ‖x - y‖ :=
            (norm_smul_sub_smul_le' _ _ _ _).trans ((add_le_add (mul_le_mul (hψ_lip x hxS y hy)
              (hf'_sub_bd x hx) (norm_nonneg _) (by positivity)) (mul_le_mul
              ((abs_of_nonneg (Real.smoothTransition.nonneg _)).symm ▸
                Real.smoothTransition.le_one _)
              (by simpa [sub_sub_sub_cancel_right] using hf'_lip.norm_sub_le hx hyr)
              (norm_nonneg _) zero_le_one)).trans_eq (by dsimp [A₁]; ring))
          have hinner_diff : ‖innerSL ℝ x - innerSL ℝ y‖ ≤ ‖x - y‖ := by
            rw [← map_sub]; exact hinner_bd (x - y)
          have hc_lip : ‖gψ x • innerSL ℝ x - gψ y • innerSL ℝ y‖ ≤
              ((L₂ : ℝ) * (2 / d) * (2 * S / d) * r + (C₁ : ℝ) * (2 / d)) * ‖x - y‖ :=
            (norm_smul_sub_smul_le' _ _ _ _).trans ((add_le_add (mul_le_mul (hg_lip x hxS y hy)
              ((hinner_bd x).trans hx_n) (norm_nonneg _) (by positivity)) (mul_le_mul (hg_abs y)
              hinner_diff (norm_nonneg _) (by positivity))).trans_eq (by ring))
          have hc_bd : ‖gψ y • innerSL ℝ y‖ ≤ (C₁ : ℝ) * (2 / d) * r := by
            have hy_n : ‖y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hyr
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hg_abs y) ((hinner_bd y).trans hy_n) (norm_nonneg _) (by positivity)
          have hfg_lip : ‖(f x - M x) - (f y - M y)‖ ≤ ((K : ℝ) + ‖M‖) * ‖x - y‖ := by
            rw [show (f x - M x) - (f y - M y) = (f x - f y) - M (x - y) by rw [map_sub]; abel]
            exact (norm_sub_le _ _).trans ((add_le_add (hf_lip.norm_sub_le hx hyr)
              (M.le_opNorm _)).trans_eq (by ring))
          have h2 : ‖(gψ x • innerSL ℝ x).smulRight (f x - M x) -
              (gψ y • innerSL ℝ y).smulRight (f y - M y)‖ ≤ A₂ * ‖x - y‖ :=
            (norm_smulRight_sub_smulRight_le' _ _ _ _).trans ((add_le_add
              (mul_le_mul hc_lip (hf_sub_bd x hx) (norm_nonneg _) (by positivity))
              (mul_le_mul hc_bd hfg_lip (norm_nonneg _) (by positivity))).trans_eq
                (by dsimp [A₂]; ring))
          rw [show ftilde' x - ftilde' y = (ψ x • (f' x - M) - ψ y • (f' y - M)) +
            ((gψ x • innerSL ℝ x).smulRight (f x - M x) -
              (gψ y • innerSL ℝ y).smulRight (f y - M y)) by dsimp [ftilde']; abel]
          exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [C']; ring))
        · have hyr' : r ≤ ‖y‖ := by
            rw [Metric.mem_closedBall, dist_zero_right] at hyr; exact (not_le.mp hyr).le
          rw [hft'_outer y hyr']
          have hψy : ψ y = 0 := by
            simp [ψ, Real.smoothTransition.zero_of_nonpos (hu_nonpos y hyr')]
          have hgy : gψ y = 0 := by simp [gψ, hψ₁_nonpos _ (hu_nonpos y hyr')]
          have h1 : ‖ψ x • (f' x - M)‖ ≤ A₁ * ‖x - y‖ := by
            rw [norm_smul, Real.norm_eq_abs, show |ψ x| = |ψ x - ψ y| by rw [hψy, sub_zero]]
            nlinarith [mul_le_mul (hψ_lip x hxS y hy) (hf'_sub_bd x hx) (norm_nonneg _)
              (by positivity), mul_nonneg L.coe_nonneg (norm_nonneg (x - y))]
          have h2 : ‖(gψ x • innerSL ℝ x).smulRight (f x - M x)‖ ≤ A₂ * ‖x - y‖ := by
            rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
              show |gψ x| = |gψ x - gψ y| by rw [hgy, sub_zero]]
            have hp := mul_le_mul (mul_le_mul (hg_lip x hxS y hy) ((hinner_bd x).trans hx_n)
              (norm_nonneg _) (by positivity)) (hf_sub_bd x hx) (norm_nonneg _) (by positivity)
            have hnn : 0 ≤ ((C₁ : ℝ) * (2 / d) * Mdiff +
                (C₁ : ℝ) * (2 / d) * r * ((K : ℝ) + ‖M‖)) * ‖x - y‖ := by positivity
            dsimp [A₂]; linarith
          rw [show ftilde' x - M = ψ x • (f' x - M) +
            (gψ x • innerSL ℝ x).smulRight (f x - M x) by dsimp [ftilde']; abel]
          exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [C']; ring))
      refine ⟨⟨C', hC'_nn⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
      have hxS := Metric.closedBall_subset_closedBall (le_max_left R r) hx
      have hyS := Metric.closedBall_subset_closedBall (le_max_left R r) hy
      rw [dist_eq_norm, dist_eq_norm]
      by_cases hxr : x ∈ Metric.closedBall (0 : H) r
      · exact hsub_le x hxr y hyS
      · by_cases hyr : y ∈ Metric.closedBall (0 : H) r
        · rw [norm_sub_rev, norm_sub_rev x y]; exact hsub_le y hyr x hxS
        · rw [Metric.mem_closedBall, dist_zero_right] at hxr hyr
          rw [hft'_outer x (not_le.mp hxr).le, hft'_outer y (not_le.mp hyr).le,
            sub_self, norm_zero]
          exact mul_nonneg hC'_nn (norm_nonneg _)
  refine ⟨ftilde, ftilde', ⟨C_bd, by positivity⟩, hft_deriv, hft_lip, hft'_loc, fun x hx ↦ ?_,
    hft_outer, fun x ↦ ⟨ψ x, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      by simp [ftilde]⟩⟩
  have hu1 : 1 ≤ u x := by dsimp [u]; rw [le_div_iff₀ hd_pos]; dsimp [d]; nlinarith [norm_nonneg x]
  simp [ftilde, ψ, Real.smoothTransition.one_of_one_le hu1]

/-! ### 3. Spectral Gap, Resolvent Bounds, and Laplace–Fourier Plancherel Contradiction -/

section InstabilityProof

private noncomputable def evalMat {ι : Type*} [DecidableEq ι]
    (M : Matrix ι ι ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  z • (1 : Matrix ι ι ℂ) - M.map (algebraMap ℝ ℂ)

private lemma evalMat_eq_diagonal_sub {ι : Type*} [DecidableEq ι]
    (M : Matrix ι ι ℝ) (z : ℂ) :
    evalMat M z = Matrix.diagonal (fun _ ↦ z) - M.map (algebraMap ℝ ℂ) := by
  ext i j; simp [evalMat, Matrix.diagonal_apply, Matrix.one_apply]

private lemma aeval_charpoly_eq_zero_of_det_evalMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {z : ℂ} (hdet : (evalMat M z).det = 0) :
    Polynomial.aeval z M.charpoly = 0 := by
  have hev : (M.map (algebraMap ℝ ℂ)).charpoly.eval z = 0 := by
    rw [Matrix.eval_charpoly]; simpa [evalMat_eq_diagonal_sub, Matrix.scalar_apply] using hdet
  rwa [Matrix.charpoly_map, Polynomial.eval_map_algebraMap] at hev

private lemma det_evalMat_eq_zero_of_aeval_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {z : ℂ} (hz : Polynomial.aeval z M.charpoly = 0) :
    (evalMat M z).det = 0 := by
  rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map M (algebraMap ℝ ℂ),
    Matrix.eval_charpoly] at hz
  simpa [evalMat_eq_diagonal_sub, Matrix.scalar_apply] using hz

private noncomputable def lineParam (α ξ : ℝ) : ℂ :=
  (α : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I

private lemma lineParam_re (α ξ : ℝ) : (lineParam α ξ).re = α := by simp [lineParam]

private lemma lineParam_im (α ξ : ℝ) : (lineParam α ξ).im = 2 * Real.pi * ξ := by simp [lineParam]

private lemma continuous_lineParam (α : ℝ) : Continuous (lineParam α) :=
  continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
    continuous_const)

private lemma norm_lineParam_ge_abs_im (α ξ : ℝ) : 2 * Real.pi * |ξ| ≤ ‖lineParam α ξ‖ := by
  have him : |(lineParam α ξ).im| = 2 * Real.pi * |ξ| := by
    rw [lineParam_im, abs_mul, abs_of_pos Real.two_pi_pos]
  exact him ▸ Complex.abs_im_le_norm (lineParam α ξ)

private lemma norm_lineParam_ge_re {α : ℝ} (hα : 0 ≤ α) (ξ : ℝ) : α ≤ ‖lineParam α ξ‖ := by
  calc α = |(lineParam α ξ).re| := by rw [lineParam_re, abs_of_nonneg hα]
    _ ≤ ‖lineParam α ξ‖ := Complex.abs_re_le_norm _

private lemma norm_lineParam_pos {α : ℝ} (hα : 0 < α) (ξ : ℝ) : 0 < ‖lineParam α ξ‖ :=
  lt_of_lt_of_le hα (norm_lineParam_ge_re hα.le ξ)

private lemma norm_lineParam_cpow_ofReal {α : ℝ} (hα : 0 < α) (ξ r : ℝ) :
    ‖lineParam α ξ ^ (r : ℂ)‖ = ‖lineParam α ξ‖ ^ r := by
  rw [Complex.norm_cpow_of_ne_zero (norm_pos_iff.mp (norm_lineParam_pos hα ξ))]; simp

private lemma exists_abscissa_of_eigval_sector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (M : Matrix ι ι ℝ) {lam₀ : ℂ}
    (hlam₀_rt : Polynomial.aeval lam₀ M.charpoly = 0) (hlam₀_ne : lam₀ ≠ 0)
    (hlam₀_arg : |Complex.arg lam₀| < Real.pi * q / 2) :
    ∃ α : ℝ, 0 < α ∧ α < (Complex.sectorRoot q lam₀).re ∧
      ∀ ξ : ℝ, (evalMat M (lineParam α ξ ^ (q : ℂ))).det ≠ 0 := by
  classical
  let M_C : Matrix ι ι ℂ := M.map (algebraMap ℝ ℂ)
  let rts : Finset ℂ := M_C.charpoly.roots.toFinset.filter fun z : ℂ ↦
    z ≠ 0 ∧ |Complex.arg z| < Real.pi * q / 2
  let S : Finset ℝ := rts.image fun z ↦ (Complex.sectorRoot q z).re
  have hmem : ∀ {z : ℂ}, Polynomial.aeval z M.charpoly = 0 → z ≠ 0 →
      |Complex.arg z| < Real.pi * q / 2 → z ∈ rts := fun hrt hne harg ↦ by
    refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ?_, hne, harg⟩
    rw [Polynomial.mem_roots (Matrix.charpoly_monic M_C).ne_zero, Polynomial.IsRoot.def,
      Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    exact hrt
  have hlam₀_mem : lam₀ ∈ rts := hmem hlam₀_rt hlam₀_ne hlam₀_arg
  have hS_ne : S.Nonempty := ⟨(Complex.sectorRoot q lam₀).re, Finset.mem_image_of_mem _ hlam₀_mem⟩
  let m : ℝ := S.min' hS_ne
  have hm_pos : 0 < m := by
    obtain ⟨z, hz, hzm⟩ := Finset.mem_image.mp (S.min'_mem hS_ne)
    rw [show m = (Complex.sectorRoot q z).re from hzm.symm]
    exact Complex.sectorRoot_re_pos hq0 (Finset.mem_filter.mp hz).2.1
      (Finset.mem_filter.mp hz).2.2
  have hm_le : m ≤ (Complex.sectorRoot q lam₀).re :=
    S.min'_le _ (Finset.mem_image_of_mem _ hlam₀_mem)
  refine ⟨m / 2, half_pos hm_pos, by linarith, fun ξ hdet ↦ ?_⟩
  obtain ⟨hz_ne, hz_arg, hs_eq⟩ := Complex.sectorRoot_eq_of_re_pos hq0 hq1
    (s := lineParam (m / 2) ξ) (by rw [lineParam_re]; exact half_pos hm_pos) rfl
  have hre_mem : m / 2 ∈ S := Finset.mem_image.mpr
    ⟨lineParam (m / 2) ξ ^ (q : ℂ),
      hmem (aeval_charpoly_eq_zero_of_det_evalMat hdet) hz_ne hz_arg,
      by have := congrArg Complex.re hs_eq.symm; rwa [lineParam_re] at this⟩
  linarith [S.min'_le _ hre_mem]

private lemma norm_toEuclideanLin_le_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :
    ‖A.toEuclideanLin u‖ ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖u‖ := by
  have hsq : ‖A.toEuclideanLin u‖ ^ 2 ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow : ‖(A.toEuclideanLin u).ofLp i‖ ≤ ∑ j, ‖A i j‖ * ‖u.ofLp j‖ := by
      rw [show (A.toEuclideanLin u).ofLp i = ∑ j, A i j * u.ofLp j from by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
    exact (pow_le_pow_left₀ (norm_nonneg _) hrow 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖u.ofLp j‖))
  have hrhs_nn : 0 ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖u‖ := by positivity
  have hsq2 : ‖A.toEuclideanLin u‖ ^ 2 ≤ (Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hsq
  nlinarith [norm_nonneg (A.toEuclideanLin u)]

private lemma continuous_det_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℂ} (hA : ∀ i j, Continuous fun ξ ↦ A ξ i j) :
    Continuous fun ξ ↦ (A ξ).det := by
  simp_rw [Matrix.det_apply']; fun_prop

private lemma continuous_adjugate_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℂ} (hA : ∀ i j, Continuous fun ξ ↦ A ξ i j) (i j : ι) :
    Continuous fun ξ ↦ (A ξ).adjugate i j := by
  simp_rw [Matrix.adjugate_apply]
  refine continuous_det_comp fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr; simpa [Matrix.updateRow_self] using continuous_const
  · simp [Matrix.updateRow_ne hr, hA r c]

private noncomputable def resMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (q α ξ : ℝ) : Matrix ι ι ℂ :=
  (evalMat M (lineParam α ξ ^ (q : ℂ))).det⁻¹ •
    (evalMat M (lineParam α ξ ^ (q : ℂ))).adjugate

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma resMat_toEuclideanLin_evalMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {q α ξ : ℝ} (hdet : (evalMat M (lineParam α ξ ^ (q : ℂ))).det ≠ 0)
    (v : EuclideanSpace ℂ ι) :
    (resMat M q α ξ).toEuclideanLin
      ((evalMat M (lineParam α ξ ^ (q : ℂ))).toEuclideanLin v) = v := by
  have hmul : resMat M q α ξ * evalMat M (lineParam α ξ ^ (q : ℂ)) = 1 := by
    dsimp [resMat]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  rw [← toEuclideanLin_mul_apply, hmul]; simp [Matrix.toEuclideanLin]

private lemma evalMat_toEuclideanLin_resMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {q α ξ : ℝ} (hdet : (evalMat M (lineParam α ξ ^ (q : ℂ))).det ≠ 0)
    (v : EuclideanSpace ℂ ι) :
    (evalMat M (lineParam α ξ ^ (q : ℂ))).toEuclideanLin
      ((resMat M q α ξ).toEuclideanLin v) = v := by
  have hmul : evalMat M (lineParam α ξ ^ (q : ℂ)) * resMat M q α ξ = 1 := by
    dsimp [resMat]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  rw [← toEuclideanLin_mul_apply, hmul]; simp [Matrix.toEuclideanLin]

private lemma exists_resolvent_bounds_on_line {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {q α : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) (hα : 0 < α)
    (hdet : ∀ ξ : ℝ, (evalMat M (lineParam α ξ ^ (q : ℂ))).det ≠ 0) :
    ∃ K_α C_res₀ : ℝ, 0 < K_α ∧ 0 < C_res₀ ∧
      (∀ ξ : ℝ, ∀ u : EuclideanSpace ℂ ι, ‖(resMat M q α ξ).toEuclideanLin u‖ ≤ K_α * ‖u‖) ∧
      (∀ ξ : ℝ, ∀ y₀ : EuclideanSpace ℂ ι,
        ‖(resMat M q α ξ).toEuclideanLin ((lineParam α ξ ^ ((q - 1 : ℝ) : ℂ)) • y₀)‖ ≤
          C_res₀ * ‖y₀‖ * ‖lineParam α ξ‖⁻¹) := by
  let M_C : Matrix ι ι ℂ := M.map (algebraMap ℝ ℂ)
  let M_op : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    M_C.toEuclideanLin.toContinuousLinearMap
  let B_M : ℝ := ‖M_op‖ + 1
  have hB_M : 1 ≤ B_M := by dsimp [B_M]; linarith [norm_nonneg M_op]
  let R₀ : ℝ := ((2 * B_M) ^ (1 / q) + 1) / (2 * Real.pi)
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  have hA_cont : ∀ i j, Continuous fun ξ ↦ evalMat M (lineParam α ξ ^ (q : ℂ)) i j := by
    have hcpow : Continuous fun ξ : ℝ ↦ lineParam α ξ ^ (q : ℂ) :=
      (continuous_lineParam α).cpow continuous_const fun ξ ↦
        Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [lineParam_re]; exact hα))
    intro i j
    by_cases hij : i = j
    · subst hij
      exact (hcpow.sub (continuous_const : Continuous fun _ : ℝ ↦ (M i i : ℂ))).congr
        fun ξ ↦ by simp [evalMat]
    · exact (continuous_const : Continuous fun _ : ℝ ↦ -(M i j : ℂ)).congr
        fun ξ ↦ by simp [evalMat, hij]
  have hdet_cont := continuous_det_comp hA_cont
  have hres_cont : Continuous fun ξ : ℝ ↦
      Real.sqrt (∑ i, ∑ j, ‖resMat M q α ξ i j‖ ^ 2) := by
    have hent : ∀ i j, Continuous fun ξ ↦ resMat M q α ξ i j := fun i j ↦
      (hdet_cont.inv₀ hdet).mul (continuous_adjugate_entry hA_cont i j)
    exact Continuous.sqrt (by fun_prop)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R₀) R₀) hres_cont.continuousOn
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0 ⟨by linarith, hR₀_pos.le⟩)
  let M_R₀ : ℝ := Real.sqrt (α ^ 2 + (2 * Real.pi * R₀) ^ 2)
  have hM_R₀_pos : 0 < M_R₀ := Real.sqrt_pos.mpr (by positivity)
  let K_α : ℝ := max C₀ 1
  let C_res₀ : ℝ := max 2 (C₀ * α ^ (q - 1) * M_R₀)
  have hfar : ∀ ξ : ℝ, ξ ∉ Icc (-R₀) R₀ → ∀ u : EuclideanSpace ℂ ι,
      2 * B_M ≤ ‖lineParam α ξ‖ ^ q ∧
        (‖lineParam α ξ‖ ^ q / 2) * ‖(resMat M q α ξ).toEuclideanLin u‖ ≤ ‖u‖ := fun ξ hξ u ↦ by
    have hξ_gt : R₀ < |ξ| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hξ
      rcases hξ with h | h
      · rw [abs_of_neg (lt_trans h (neg_lt_zero.mpr hR₀_pos))]; linarith
      · rw [abs_of_pos (lt_trans hR₀_pos h)]; linarith
    have hs_ge : (2 * B_M) ^ (1 / q) ≤ ‖lineParam α ξ‖ := by
      have h1 : (2 * B_M) ^ (1 / q) ≤ 2 * Real.pi * R₀ := by
        dsimp [R₀]; field_simp [Real.two_pi_pos.ne']; linarith
      exact h1.trans ((mul_le_mul_of_nonneg_left hξ_gt.le Real.two_pi_pos.le).trans
        (norm_lineParam_ge_abs_im α ξ))
    have hsq_ge : 2 * B_M ≤ ‖lineParam α ξ‖ ^ q := by
      have hpow := Real.rpow_le_rpow (by positivity) hs_ge hq0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
    let v := (resMat M q α ξ).toEuclideanLin u
    have hv_eq : (lineParam α ξ ^ (q : ℂ)) • v - M_C.toEuclideanLin v = u := by
      simpa [evalMat, M_C, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_add_neg, v] using
        evalMat_toEuclideanLin_resMat (hdet ξ) u
    have h1 : ‖lineParam α ξ‖ ^ q * ‖v‖ - ‖M_C.toEuclideanLin v‖ ≤ ‖u‖ := by
      rw [← norm_lineParam_cpow_ofReal hα ξ q, ← norm_smul, ← hv_eq]
      exact norm_sub_norm_le _ _
    have h2 : ‖M_C.toEuclideanLin v‖ ≤ B_M * ‖v‖ := (M_op.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by dsimp [B_M]; linarith) (norm_nonneg _))
    exact ⟨hsq_ge, by nlinarith [norm_nonneg v]⟩
  refine ⟨K_α, C_res₀, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    lt_of_lt_of_le zero_lt_two (le_max_left _ _), fun ξ u ↦ ?_, fun ξ y₀ ↦ ?_⟩
  · by_cases hξ : ξ ∈ Icc (-R₀) R₀
    · have hsq : Real.sqrt (∑ i, ∑ j, ‖resMat M q α ξ i j‖ ^ 2) ≤ C₀ := by
        simpa [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hC₀ ξ hξ
      exact (norm_toEuclideanLin_le_frobenius (resMat M q α ξ) u).trans
        (mul_le_mul_of_nonneg_right (hsq.trans (le_max_left C₀ 1)) (norm_nonneg _))
    · obtain ⟨hsq_ge, hmul⟩ := hfar ξ hξ u
      have hv_le : ‖(resMat M q α ξ).toEuclideanLin u‖ ≤ ‖u‖ := by
        nlinarith [norm_nonneg ((resMat M q α ξ).toEuclideanLin u)]
      exact hv_le.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_right C₀ 1))
  · have hs_pos : 0 < ‖lineParam α ξ‖ := norm_lineParam_pos hα ξ
    by_cases hξ : ξ ∈ Icc (-R₀) R₀
    · have hbd := norm_toEuclideanLin_le_frobenius (resMat M q α ξ)
        ((lineParam α ξ ^ ((q - 1 : ℝ) : ℂ)) • y₀)
      have hsq : Real.sqrt (∑ i, ∑ j, ‖resMat M q α ξ i j‖ ^ 2) ≤ C₀ := by
        simpa [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hC₀ ξ hξ
      have hs_le : ‖lineParam α ξ‖ ≤ M_R₀ := by
        have hsq_le : ‖lineParam α ξ‖ ^ 2 ≤ M_R₀ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, lineParam_re, lineParam_im,
            Real.sq_sqrt (by positivity)]
          nlinarith [show ξ ^ 2 ≤ R₀ ^ 2 by nlinarith [hξ.1, hξ.2], sq_nonneg (2 * Real.pi)]
        nlinarith [norm_nonneg (lineParam α ξ), hM_R₀_pos]
      have h1_le : 1 ≤ M_R₀ * ‖lineParam α ξ‖⁻¹ := by
        rw [← mul_inv_cancel₀ hs_pos.ne']
        exact mul_le_mul_of_nonneg_right hs_le (inv_nonneg.mpr hs_pos.le)
      have hpow_le : ‖lineParam α ξ ^ ((q - 1 : ℝ) : ℂ)‖ ≤ α ^ (q - 1) := by
        rw [norm_lineParam_cpow_ofReal hα ξ (q - 1)]
        exact Real.rpow_le_rpow_of_nonpos hα (norm_lineParam_ge_re hα.le ξ) (by linarith)
      have h1 : ‖(resMat M q α ξ).toEuclideanLin ((lineParam α ξ ^ ((q - 1 : ℝ) : ℂ)) • y₀)‖ ≤
          (C₀ * α ^ (q - 1) * ‖y₀‖) * 1 := by
        refine (hbd.trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))).trans ?_
        rw [norm_smul, mul_one, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg y₀)) hC₀_nn
      have h2 := h1.trans (mul_le_mul_of_nonneg_left h1_le
        (mul_nonneg (mul_nonneg hC₀_nn (Real.rpow_nonneg hα.le _)) (norm_nonneg y₀)))
      have h3 := mul_le_mul_of_nonneg_right (le_max_right 2 (C₀ * α ^ (q - 1) * M_R₀) :
        _ ≤ C_res₀) (mul_nonneg (norm_nonneg y₀) (inv_nonneg.mpr hs_pos.le))
      exact h2.trans ((le_of_eq (by ring)).trans (h3.trans_eq (by dsimp [C_res₀]; ring)))
    · obtain ⟨_, hmul⟩ := hfar ξ hξ ((lineParam α ξ ^ ((q - 1 : ℝ) : ℂ)) • y₀)
      have hrhs_eq : ‖(lineParam α ξ ^ ((q - 1 : ℝ) : ℂ)) • y₀‖ =
          ‖lineParam α ξ‖ ^ q * (‖y₀‖ * ‖lineParam α ξ‖⁻¹) := by
        rw [norm_smul, norm_lineParam_cpow_ofReal hα ξ (q - 1),
          Real.rpow_sub hs_pos, Real.rpow_one, div_eq_mul_inv]; ring
      rw [hrhs_eq] at hmul
      have hle2 : ‖(resMat M q α ξ).toEuclideanLin ((lineParam α ξ ^ ((q - 1 : ℝ) : ℂ)) • y₀)‖ ≤
          2 * (‖y₀‖ * ‖lineParam α ξ‖⁻¹) :=
        le_of_mul_le_mul_left (by linarith) (Real.rpow_pos_of_pos hs_pos q)
      have h2C : (2 : ℝ) ≤ C_res₀ := le_max_left _ _
      exact hle2.trans ((mul_le_mul_of_nonneg_right h2C
        (mul_nonneg (norm_nonneg y₀) (inv_nonneg.mpr hs_pos.le))).trans_eq
        (mul_assoc _ _ _).symm)

private lemma memLp_two_inv_norm_lineParam {α : ℝ} (hα : 0 < α) :
    MemLp (fun ξ : ℝ ↦ ‖lineParam α ξ‖⁻¹) 2 volume := by
  have hcont : Continuous fun ξ : ℝ ↦ ‖lineParam α ξ‖⁻¹ :=
    ((continuous_lineParam α).norm).inv₀ fun ξ ↦ (norm_lineParam_pos hα ξ).ne'
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hc : 2 * Real.pi * α⁻¹ ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' (inv_ne_zero hα.ne')
  refine ((integrable_inv_one_add_sq.comp_mul_left' hc).const_mul (α⁻¹ ^ 2)).congr
    (Eventually.of_forall fun ξ ↦ ?_)
  have hsq : ‖lineParam α ξ‖ ^ 2 = α ^ 2 * (1 + (2 * Real.pi * α⁻¹ * ξ) ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, lineParam_re, lineParam_im]
    field_simp [hα.ne']
  dsimp only
  simp only [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_pow, hsq, mul_inv]

private lemma exists_left_eigenvector_and_real_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {lam₀ : ℂ} (hlam₀ : Polynomial.aeval lam₀ M.charpoly = 0) :
    ∃ (w : ι → ℂ) (i₀ : ι), w i₀ ≠ 0 ∧ (∀ j, ∑ i, w i * (M i j : ℂ) = lam₀ * w j) ∧
      ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 ∧
      ∑ i, w i * ((EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ ι) i : ℂ) = w i₀ := by
  classical
  have hdet : (evalMat M lam₀)ᵀ.det = 0 := by
    rw [Matrix.det_transpose]; exact det_evalMat_eq_zero_of_aeval_charpoly hlam₀
  obtain ⟨w, hw_ne, hw_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
  refine ⟨w, i₀, hi₀, fun j ↦ ?_, by simp [EuclideanSpace.single],
    by simp [EuclideanSpace.single, PiLp.single_apply, apply_ite]⟩
  have hj := congrFun hw_eq j
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, evalMat, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Complex.coe_algebraMap, Pi.zero_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero] at hj
  have hsum : ∑ i, ((if i = j then lam₀ else 0) - (M i j : ℂ)) * w i =
      lam₀ * w j - ∑ i, w i * (M i j : ℂ) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  exact (sub_eq_zero.mp (hsum ▸ hj)).symm

private noncomputable def toComplexEuclidean {ι : Type*} [Fintype ι] :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℂ ι :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ (x i : ℂ)
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp [Complex.real_smul] }
    1
    fun x ↦ by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun i ↦ (x i : ℂ))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun i _ ↦ by simp
      change ‖WithLp.toLp 2 (fun i ↦ (x i : ℂ))‖ ≤ ‖x‖
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ (x i : ℂ))), norm_nonneg x]

private lemma toComplexEuclidean_apply {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι)
    (i : ι) : (toComplexEuclidean x).ofLp i = (x i : ℂ) := rfl

private lemma norm_toComplexEuclidean {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖toComplexEuclidean x‖ = ‖x‖ := by
  have hsq : ‖toComplexEuclidean x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [toComplexEuclidean_apply]
  nlinarith [norm_nonneg (toComplexEuclidean x), norm_nonneg x]

private noncomputable def expDamped {ι : Type*} [Fintype ι] (α : ℝ)
    (u : ℝ → EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℂ ι :=
  Set.indicator (Ioi 0) (fun s ↦ (Real.exp (-α * s) : ℂ) • toComplexEuclidean (u s)) t

private lemma expDamped_aestronglyMeasurable_on {ι : Type*} [Fintype ι] (α : ℝ)
    {u : ℝ → EuclideanSpace ℝ ι} (hu : ContinuousOn u (Ici 0)) :
    AEStronglyMeasurable (fun s ↦ (Real.exp (-α * s) : ℂ) • toComplexEuclidean (u s))
      (volume.restrict (Ioi 0)) :=
  ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))).continuousOn.smul
    (toComplexEuclidean.continuous.comp_continuousOn
      (hu.mono Ioi_subset_Ici_self))).aestronglyMeasurable measurableSet_Ioi

private lemma expDamped_aestronglyMeasurable {ι : Type*} [Fintype ι] (α : ℝ)
    {u : ℝ → EuclideanSpace ℝ ι} (hu : ContinuousOn u (Ici 0)) :
    AEStronglyMeasurable (expDamped α u) volume :=
  (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
    (expDamped_aestronglyMeasurable_on α hu)

private lemma expDamped_integrable {ι : Type*} [Fintype ι] {α B : ℝ} (hα : 0 < α)
    (_hB : 0 ≤ B) {u : ℝ → EuclideanSpace ℝ ι} (hu : ContinuousOn u (Ici 0))
    (hbd : ∀ t ≥ 0, ‖u t‖ ≤ B) : Integrable (expDamped α u) volume := by
  unfold expDamped; rw [integrable_indicator_iff measurableSet_Ioi]
  refine ((exp_neg_integrableOn_Ioi 0 hα).const_mul B).mono'
    (expDamped_aestronglyMeasurable_on α hu) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_toComplexEuclidean]
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hbd t (mem_Ioi.mp ht).le) (Real.exp_pos _).le

private lemma expDamped_memLp_two {ι : Type*} [Fintype ι] {α B : ℝ} (hα : 0 < α)
    (_hB : 0 ≤ B) {u : ℝ → EuclideanSpace ℝ ι} (hu : ContinuousOn u (Ici 0))
    (hbd : ∀ t ≥ 0, ‖u t‖ ≤ B) : MemLp (expDamped α u) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (expDamped_aestronglyMeasurable α hu)]
  have hexp2 : Integrable ((Ioi (0 : ℝ)).indicator fun t ↦ B ^ 2 * Real.exp (-(2 * α) * t))
      volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (exp_neg_integrableOn_Ioi 0 (by positivity)).const_mul (B ^ 2)
  refine hexp2.mono' ((expDamped_aestronglyMeasurable α hu).norm.pow 2) ?_
  filter_upwards with t
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · simp only [expDamped, indicator_of_mem ht, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_toComplexEuclidean, mul_pow]
    have hexp_sq : Real.exp (-α * t) ^ 2 = Real.exp (-(2 * α) * t) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [Real.norm_of_nonneg (by positivity), hexp_sq, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hbd t (mem_Ioi.mp ht).le) 2) (Real.exp_pos _).le
  · simp [expDamped, indicator_of_notMem ht]

private lemma eLpNorm_expDamped_le_mul {ι : Type*} [Fintype ι] {α B Bg η : ℝ} (hα : 0 < α)
    (hB : 0 ≤ B) (hBg : 0 ≤ Bg) (hη_nn : 0 ≤ η)
    {u v : ℝ → EuclideanSpace ℝ ι} (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0))
    (hbu : ∀ t ≥ 0, ‖u t‖ ≤ B) (hbv : ∀ t ≥ 0, ‖v t‖ ≤ Bg)
    (hle : ∀ t ≥ 0, ‖v t‖ ≤ η * ‖u t‖) :
    (eLpNorm (expDamped α v) 2 volume).toReal ≤
      η * (eLpNorm (expDamped α u) 2 volume).toReal := by
  have hu_mem := expDamped_memLp_two hα hB hu hbu
  have hv_mem := expDamped_memLp_two hα hBg hv hbv
  have hmono : eLpNorm (expDamped α v) 2 volume ≤ eLpNorm (η • expDamped α u) 2 volume := by
    refine eLpNorm_mono_ae (expDamped_aestronglyMeasurable α hv) (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [expDamped, indicator_of_mem ht, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hη_nn,
        norm_toComplexEuclidean]
      calc Real.exp (-α * t) * ‖v t‖
          ≤ Real.exp (-α * t) * (η * ‖u t‖) :=
            mul_le_mul_of_nonneg_left (hle t (mem_Ioi.mp ht).le) (Real.exp_pos _).le
        _ = η * (Real.exp (-α * t) * ‖u t‖) := by ring
    · simp [expDamped, indicator_of_notMem ht]
  have he :
      eLpNorm (expDamped α v) 2 volume ≤ ENNReal.ofReal η * eLpNorm (expDamped α u) 2 volume :=
    hmono.trans (eLpNorm_const_smul_le.trans (by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hη_nn]))
  have hto := (ENNReal.toReal_le_toReal hv_mem.eLpNorm_lt_top.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu_mem.eLpNorm_lt_top.ne)).mpr he
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη_nn] at hto

private lemma fourier_expDamped_apply {ι : Type*} [Fintype ι] {α B : ℝ} (hα : 0 < α)
    (hB : 0 ≤ B) {u : ℝ → EuclideanSpace ℝ ι} (hu : ContinuousOn u (Ici 0))
    (hbd : ∀ t ≥ 0, ‖u t‖ ≤ B) (ξ : ℝ) (i : ι) :
    (FourierTransform.fourier (expDamped α u) ξ).ofLp i =
      PaleyWiener.oneSidedLaplace (fun t ↦ (u t i : ℂ)) (lineParam α ξ) := by
  have hint := expDamped_integrable hα hB hu hbd
  have hfour := Real.fourier_real_eq_integral_exp_smul (expDamped α u) ξ
  have hint_prod : Integrable (fun t : ℝ ↦
      Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I) • expDamped α u t) volume :=
    hint.norm.mono' (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (by fun_prop : Continuous fun t : ℝ ↦ -2 * Real.pi * t * ξ)).mul
        continuous_const)).aestronglyMeasurable).smul (expDamped_aestronglyMeasurable α hu))
      (Eventually.of_forall fun t ↦ by
        rw [norm_smul, Complex.norm_exp]
        simp only [Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero, one_mul, le_rfl])
  let P : EuclideanSpace ℂ ι →L[ℂ] ℂ := PiLp.proj 2 (fun _ : ι ↦ ℂ) i
  change P (FourierTransform.fourier (expDamped α u) ξ) = _
  rw [hfour, ← P.integral_comp_comm hint_prod, PaleyWiener.oneSidedLaplace_def,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · simp only [P, PiLp.proj_apply, indicator_of_mem ht, expDamped, PiLp.smul_apply, smul_eq_mul,
      toComplexEuclidean_apply]
    have hexp : Complex.exp (-(lineParam α ξ) * (t : ℂ)) =
        Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I) *
          (Real.exp (-α * t) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; dsimp [lineParam]; push_cast; ring
    rw [hexp]; ring
  · simp [P, expDamped, indicator_of_notMem ht]

private lemma integrableOn_cexp_neg_mul_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {z : ℂ} (hz : 0 < z.re) {B : ℝ} (_hB : 0 ≤ B) {u : ℝ → E}
    (hu : ContinuousOn u (Ici 0)) (hbd : ∀ t ≥ 0, ‖u t‖ ≤ B) (coord : E →L[ℝ] ℝ) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (coord (u t) : ℂ)) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (coord (u t) : ℂ))
      (Ioi 0) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (coord.continuous.comp_continuousOn (hu.mono Ioi_subset_Ici_self)))
  refine ((exp_neg_integrableOn_Ioi 0 hz).const_mul (‖coord‖ * B)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    show (-z * (t : ℂ)).re = -z.re * t by simp, mul_comm (‖coord‖ * B)]
  exact mul_le_mul_of_nonneg_left ((coord.le_opNorm (u t)).trans
    (mul_le_mul_of_nonneg_left (hbd t (mem_Ioi.mp ht).le) (norm_nonneg _))) (Real.exp_pos _).le

private lemma laplace_volterra_global_sol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q B Bg : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hB : 0 ≤ B) (hBg : 0 ≤ Bg)
    {M : Matrix ι ι ℝ} {ftilde : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {y : ℝ → EuclideanSpace ℝ ι} (hy : IsCaputoGlobalSol q ftilde y)
    (hft_cont : Continuous ftilde) (hbd_y : ∀ t ≥ 0, ‖y t‖ ≤ B)
    (hbd_g : ∀ t ≥ 0, ‖ftilde (y t) - M.toEuclideanLin (y t)‖ ≤ Bg)
    {z : ℂ} (hz : 0 < z.re) (i : ι) :
    z ^ (q : ℂ) * PaleyWiener.oneSidedLaplace (fun t ↦ (y t i : ℂ)) z -
        ∑ j, (M i j : ℂ) * PaleyWiener.oneSidedLaplace (fun t ↦ (y t j : ℂ)) z =
      z ^ ((q - 1 : ℝ) : ℂ) * (y 0 i : ℂ) +
        PaleyWiener.oneSidedLaplace
          (fun t ↦ ((ftilde (y t) - M.toEuclideanLin (y t)) i : ℂ)) z := by
  let g : ℝ → EuclideanSpace ℝ ι := fun t ↦ ftilde (y t) - M.toEuclideanLin (y t)
  let h : ℝ → ℂ := fun t ↦ (ftilde (y t) i : ℂ)
  let P_i : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι ↦ ℝ) i
  have hP_i : ∀ x : EuclideanSpace ℝ ι, P_i x = x i := fun _ ↦ rfl
  have hcont_fy := hft_cont.comp_continuousOn hy.continuousOn
  have hcont_g : ContinuousOn g (Ici 0) := hcont_fy.sub
    (M.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn hy.continuousOn)
  have hcoord : ∀ t : ℝ, Complex.exp (-z * (t : ℂ)) * h t =
      (∑ j, (M i j : ℂ) * (Complex.exp (-z * (t : ℂ)) * (y t j : ℂ))) +
        Complex.exp (-z * (t : ℂ)) * (g t i : ℂ) := fun t ↦ by
    have hc : ftilde (y t) i = (∑ j, M i j * y t j) + g t i := by
      have hsum : M.toEuclideanLin (y t) i = ∑ j, M i j * y t j := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      dsimp [g]; rw [← hsum]; simp
    simp only [h, hc, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hvol_i : ∀ t ≥ 0, (y t i : ℂ) = (y 0 i : ℂ) + riemannLiouvilleIntegral q 0 h t :=
    fun t ht ↦ by
      have hrl : RiemannLiouvilleIntegrable q 0 (fun s ↦ ftilde (y s)) t :=
        (hcont_fy.mono Icc_subset_Ici_self).riemannLiouvilleIntegrable hq0
      have hpt := congrArg (fun v : EuclideanSpace ℝ ι ↦ (v i : ℂ))
        (hy.eq_add_riemannLiouvilleIntegral hq0 hq1 ht)
      simp only [PiLp.add_apply, Complex.ofReal_add] at hpt
      change (y t i : ℂ) = (y 0 i : ℂ) + Complex.ofRealCLM
        (P_i (riemannLiouvilleIntegral q 0 (fun s ↦ ftilde (y s)) t)) at hpt
      rw [P_i.comp_riemannLiouvilleIntegral hrl,
        Complex.ofRealCLM.comp_riemannLiouvilleIntegral
          (by simpa [hP_i] using P_i.riemannLiouvilleIntegrable_comp hrl)] at hpt
      exact hpt
  have hint_yj : ∀ j, IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (y t j : ℂ))
      (Ioi 0) := fun j ↦
    integrableOn_cexp_neg_mul_bounded hz hB hy.continuousOn hbd_y (PiLp.proj 2 (fun _ : ι ↦ ℝ) j)
  have hint_g : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (g t i : ℂ)) (Ioi 0) :=
    integrableOn_cexp_neg_mul_bounded hz hBg hcont_g hbd_g P_i
  have hint_c : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (y 0 i : ℂ)) (Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 hz).const_mul ‖(y 0 i : ℂ)‖).mono'
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        continuous_const).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by rw [norm_mul, Complex.norm_exp, mul_comm]; simp)
  have hint_sum : IntegrableOn
      (fun t : ℝ ↦ ∑ j, (M i j : ℂ) * (Complex.exp (-z * (t : ℂ)) * (y t j : ℂ))) (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ (hint_yj j).const_mul _
  have hint_h : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * h t) (Ioi 0) := by
    rw [show (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * h t) = _ from funext hcoord]
    exact hint_sum.add hint_g
  have hLh : PaleyWiener.oneSidedLaplace h z =
      (∑ j, (M i j : ℂ) * PaleyWiener.oneSidedLaplace (fun t ↦ (y t j : ℂ)) z) +
        PaleyWiener.oneSidedLaplace (fun t ↦ (g t i : ℂ)) z := by
    rw [PaleyWiener.oneSidedLaplace_def, setIntegral_congr_fun measurableSet_Ioi
        fun (t : ℝ) _ ↦ hcoord t, integral_add hint_sum hint_g,
      integral_finsetSum _ fun j _ ↦ (hint_yj j).const_mul _]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_const_mul, PaleyWiener.oneSidedLaplace_def]
  have hint_rl : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * riemannLiouvilleIntegral q 0 h t) (Ioi 0) := by
    refine ((hint_yj i).sub hint_c).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]; rw [hvol_i t (mem_Ioi.mp ht).le, mul_add, add_sub_cancel_left]
  have hLy : PaleyWiener.oneSidedLaplace (fun t ↦ (y t i : ℂ)) z =
      (y 0 i : ℂ) * z⁻¹ + z ^ (-(q : ℂ)) * PaleyWiener.oneSidedLaplace h z := by
    rw [PaleyWiener.oneSidedLaplace_def,
      setIntegral_congr_fun measurableSet_Ioi fun (t : ℝ) ht ↦
        congrArg (Complex.exp (-z * (t : ℂ)) * ·) (hvol_i t (mem_Ioi.mp ht).le),
      show (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
          ((y 0 i : ℂ) + riemannLiouvilleIntegral q 0 h t)) =
          fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (y 0 i : ℂ) +
            Complex.exp (-z * (t : ℂ)) * riemannLiouvilleIntegral q 0 h t
        from funext fun _ ↦ mul_add _ _ _,
      integral_add hint_c hint_rl]
    have h1 := oneSidedLaplace_const_one hz; rw [PaleyWiener.oneSidedLaplace_def] at h1
    have hLconst : (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (y 0 i : ℂ)) =
        (y 0 i : ℂ) * z⁻¹ := by
      rw [show (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (y 0 i : ℂ)) =
          fun t : ℝ ↦ (y 0 i : ℂ) * (Complex.exp (-z * (t : ℂ)) * 1) from funext fun _ ↦ by ring,
        integral_const_mul, h1]
    have hLrl : (∫ t in Ioi (0 : ℝ),
        Complex.exp (-z * (t : ℂ)) * riemannLiouvilleIntegral q 0 h t) =
        z ^ (-(q : ℂ)) * PaleyWiener.oneSidedLaplace h z := by
      simpa [PaleyWiener.oneSidedLaplace_def] using
        oneSidedLaplace_riemannLiouvilleSubstantialIntegral (lam := 0) (g := h)
          hq0 (by simpa using hz) hint_h
    rw [hLconst, hLrl]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hmul_y : z ^ (q : ℂ) * PaleyWiener.oneSidedLaplace (fun t ↦ (y t i : ℂ)) z =
      z ^ ((q - 1 : ℝ) : ℂ) * (y 0 i : ℂ) + PaleyWiener.oneSidedLaplace h z := by
    have hzq : z ^ (q : ℂ) * z⁻¹ = z ^ ((q - 1 : ℝ) : ℂ) := by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hz_ne]; congr 1; push_cast; ring
    have hzq2 : z ^ (q : ℂ) * z ^ (-(q : ℂ)) = 1 := by
      rw [← Complex.cpow_add _ _ hz_ne, add_neg_cancel, Complex.cpow_zero]
    rw [hLy, mul_add, show z ^ (q : ℂ) * ((y 0 i : ℂ) * z⁻¹) =
      (y 0 i : ℂ) * (z ^ (q : ℂ) * z⁻¹) from by ring, hzq,
      ← mul_assoc, hzq2, one_mul, mul_comm (y 0 i : ℂ)]
  rw [hmul_y, hLh]
  change _ = _ + PaleyWiener.oneSidedLaplace (fun t ↦ (g t i : ℂ)) z; abel

private lemma eLpNorm_expDamped_le_of_eta {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q α B K_α C_res₀ η : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < α) (hB : 0 ≤ B)
    (hK_pos : 0 < K_α) (hC_pos : 0 < C_res₀) (hη_nn : 0 ≤ η) (hKη : K_α * η ≤ 1 / 2)
    {M : Matrix ι ι ℝ} {ftilde : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {y : ℝ → EuclideanSpace ℝ ι} (hy : IsCaputoGlobalSol q ftilde y)
    (hft_cont : Continuous ftilde) (hbd_y : ∀ t ≥ 0, ‖y t‖ ≤ B)
    (hbd_g_eta : ∀ t ≥ 0, ‖ftilde (y t) - M.toEuclideanLin (y t)‖ ≤ η * ‖y t‖)
    (hdet : ∀ ξ : ℝ, (evalMat M (lineParam α ξ ^ (q : ℂ))).det ≠ 0)
    (hres_op : ∀ ξ u, ‖(resMat M q α ξ).toEuclideanLin u‖ ≤ K_α * ‖u‖)
    (hres_rhs : ∀ ξ y₀,
      ‖(resMat M q α ξ).toEuclideanLin ((lineParam α ξ ^ ((q - 1 : ℝ) : ℂ)) • y₀)‖ ≤
        C_res₀ * ‖y₀‖ * ‖lineParam α ξ‖⁻¹) :
    (eLpNorm (expDamped α y) 2 volume).toReal ≤
      2 * C_res₀ * (eLpNorm (fun ξ : ℝ ↦ ‖lineParam α ξ‖⁻¹) 2 volume).toReal * ‖y 0‖ := by
  let g : ℝ → EuclideanSpace ℝ ι := fun t ↦ ftilde (y t) - M.toEuclideanLin (y t)
  have hcont_g : ContinuousOn g (Ici 0) := (hft_cont.comp_continuousOn hy.continuousOn).sub
    (M.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn hy.continuousOn)
  have hbd_g : ∀ t ≥ 0, ‖g t‖ ≤ η * B := fun t ht ↦
    (hbd_g_eta t ht).trans (mul_le_mul_of_nonneg_left (hbd_y t ht) hη_nn)
  have hF_int := expDamped_integrable hα hB hy.continuousOn hbd_y
  have hF_mem := expDamped_memLp_two hα hB hy.continuousOn hbd_y
  have hG_int := expDamped_integrable hα (mul_nonneg hη_nn hB) hcont_g hbd_g
  have hG_mem := expDamped_memLp_two hα (mul_nonneg hη_nn hB) hcont_g hbd_g
  have hinv_mem := memLp_two_inv_norm_lineParam hα
  have hfour_pt : ∀ ξ : ℝ, ‖FourierTransform.fourier (expDamped α y) ξ‖ ≤
      (C_res₀ * ‖y 0‖) * ‖lineParam α ξ‖⁻¹ +
        K_α * ‖FourierTransform.fourier (expDamped α g) ξ‖ := fun ξ ↦ by
    have hev : (evalMat M (lineParam α ξ ^ (q : ℂ))).toEuclideanLin
          (FourierTransform.fourier (expDamped α y) ξ) =
        (lineParam α ξ ^ ((q - 1 : ℝ) : ℂ)) • toComplexEuclidean (y 0) +
          FourierTransform.fourier (expDamped α g) ξ := by
      ext i
      have hfy := fourier_expDamped_apply hα hB hy.continuousOn hbd_y ξ
      have hfg := fourier_expDamped_apply hα (mul_nonneg hη_nn hB) hcont_g hbd_g ξ i
      have hc := laplace_volterra_global_sol hq0 hq1 hB (mul_nonneg hη_nn hB) hy hft_cont
        hbd_y hbd_g (z := lineParam α ξ) (by rw [lineParam_re]; exact hα) i
      simp only [evalMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.map_apply, Complex.coe_algebraMap,
        WithLp.toLp_sub, WithLp.toLp_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, PiLp.add_apply]
      rw [hfy i, hfg, toComplexEuclidean_apply]; simp_rw [hfy]; exact hc
    have hres_id := congrArg ((resMat M q α ξ).toEuclideanLin) hev
    rw [resMat_toEuclideanLin_evalMat (hdet ξ), map_add] at hres_id
    rw [hres_id]; refine (norm_add_le _ _).trans (add_le_add ?_ (hres_op ξ _))
    simpa [norm_toComplexEuclidean] using hres_rhs ξ (toComplexEuclidean (y 0))
  have hR_le : eLpNorm (FourierTransform.fourier (expDamped α y)) 2 volume ≤
      ENNReal.ofReal (C_res₀ * ‖y 0‖) * eLpNorm (fun ξ : ℝ ↦ ‖lineParam α ξ‖⁻¹) 2 volume +
        ENNReal.ofReal K_α * eLpNorm (FourierTransform.fourier (expDamped α g)) 2 volume := by
    have h1 : eLpNorm (FourierTransform.fourier (expDamped α y)) 2 volume ≤
        eLpNorm (fun ξ : ℝ ↦ (C_res₀ * ‖y 0‖) • ‖lineParam α ξ‖⁻¹ +
          K_α • ‖FourierTransform.fourier (expDamped α g) ξ‖) 2 volume :=
      eLpNorm_mono_ae hF_int.continuous_fourier.aestronglyMeasurable (Eventually.of_forall fun ξ ↦
        by simpa [Real.norm_of_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC_pos.le
          (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _)))
          (mul_nonneg hK_pos.le (norm_nonneg _)))] using hfour_pt ξ)
    refine h1.trans ((eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_))
    · change eLpNorm ((C_res₀ * ‖y 0‖) • fun ξ : ℝ ↦ ‖lineParam α ξ‖⁻¹) 2 volume ≤ _
      exact eLpNorm_const_smul_le.trans (by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hC_pos.le (norm_nonneg _))])
    · change eLpNorm (K_α • fun ξ : ℝ ↦ ‖FourierTransform.fourier (expDamped α g) ξ‖) 2 volume ≤ _
      exact eLpNorm_const_smul_le.trans (by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hK_pos.le,
          eLpNorm_norm _ hG_int.continuous_fourier.aestronglyMeasurable])
  rw [hF_int.eLpNorm_fourier_two_eq hF_mem, hG_int.eLpNorm_fourier_two_eq hG_mem] at hR_le
  have htoR : (eLpNorm (expDamped α y) 2 volume).toReal ≤
      (C_res₀ * ‖y 0‖) * (eLpNorm (fun ξ : ℝ ↦ ‖lineParam α ξ‖⁻¹) 2 volume).toReal +
        K_α * (eLpNorm (expDamped α g) 2 volume).toReal := by
    have ht1 : ENNReal.ofReal (C_res₀ * ‖y 0‖) *
        eLpNorm (fun ξ : ℝ ↦ ‖lineParam α ξ‖⁻¹) 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hinv_mem.eLpNorm_lt_top.ne
    have ht2 : ENNReal.ofReal K_α * eLpNorm (expDamped α g) 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG_mem.eLpNorm_lt_top.ne
    have hle := (ENNReal.toReal_le_toReal hF_mem.eLpNorm_lt_top.ne
      (ENNReal.add_ne_top.mpr ⟨ht1, ht2⟩)).mpr hR_le
    rwa [ENNReal.toReal_add ht1 ht2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg hC_pos.le (norm_nonneg _)),
      ENNReal.toReal_ofReal hK_pos.le] at hle
  have hG_toR := eLpNorm_expDamped_le_mul hα hB (mul_nonneg hη_nn hB) hη_nn hy.continuousOn
    hcont_g hbd_y hbd_g fun t ht ↦ hbd_g_eta t ht
  nlinarith [mul_le_mul_of_nonneg_left hG_toR hK_pos.le,
    mul_le_mul_of_nonneg_right hKη (ENNReal.toReal_nonneg :
      0 ≤ (eLpNorm (expDamped α y) 2 volume).toReal)]

private lemma norm_oneSidedLaplace_le_cauchySchwarz {ι : Type*} [Fintype ι] {α B : ℝ}
    (hα : 0 < α) (hB : 0 ≤ B) {σ₀ : ℂ} (hσ₀ : α < σ₀.re) {g : ℝ → EuclideanSpace ℝ ι}
    (hg : ContinuousOn g (Ici 0)) (hbd : ∀ t ≥ 0, ‖g t‖ ≤ B) (i : ι) :
    ‖PaleyWiener.oneSidedLaplace (fun t ↦ (g t i : ℂ)) σ₀‖ ≤
      Real.sqrt ((2 * (σ₀.re - α))⁻¹) * (eLpNorm (expDamped α g) 2 volume).toReal := by
  let β : ℝ := σ₀.re - α
  have hβ : 0 < β := sub_pos.mpr hσ₀
  let ψ : ℝ → ℝ := Set.indicator (Ioi 0) (fun t ↦ Real.exp (-β * t))
  let φ : ℝ → ℝ := fun t ↦ ‖expDamped α g t‖
  have hψ_meas : AEStronglyMeasurable ψ volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.aestronglyMeasurable measurableSet_Ioi)
  have hφ_meas : AEStronglyMeasurable φ volume := (expDamped_aestronglyMeasurable α hg).norm
  have hψ_mem : MemLp ψ 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hψ_meas]
    have hsq : (fun t : ℝ ↦ ‖ψ t‖ ^ 2) =
        (Ioi (0 : ℝ)).indicator (fun t ↦ Real.exp (-(2 * β) * t)) := by
      ext t; by_cases ht : t ∈ Ioi (0 : ℝ)
      · simp only [ψ, indicator_of_mem ht, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [sq, ← Real.exp_add]; ring_nf
      · simp [ψ, indicator_of_notMem ht]
    rw [hsq, integrable_indicator_iff measurableSet_Ioi]
    exact exp_neg_integrableOn_Ioi 0 (by positivity)
  have hφ_mem : MemLp φ 2 volume := (expDamped_memLp_two hα hB hg hbd).norm
  have hψ_norm : (eLpNorm ψ 2 volume).toReal = Real.sqrt ((2 * β)⁻¹) := by
    rw [hψ_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    have hint_val : ∫ t : ℝ, ‖ψ t‖ ^ (2 : ℝ) = (2 * β)⁻¹ := by
      have heq : (fun t : ℝ ↦ ‖ψ t‖ ^ (2 : ℝ)) =
          (Ioi (0 : ℝ)).indicator (fun t ↦ t ^ ((1 : ℝ) - 1) * Real.exp (-(2 * β * t))) := by
        ext t; by_cases ht : t ∈ Ioi (0 : ℝ)
        · simp only [ψ, indicator_of_mem ht, Real.norm_of_nonneg (Real.exp_pos _).le, sub_self,
            Real.rpow_zero, one_mul, Real.rpow_two]
          rw [sq, ← Real.exp_add]; ring_nf
        · simp [ψ, indicator_of_notMem ht]
      rw [heq, integral_indicator measurableSet_Ioi,
        Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one (by positivity)]; simp
    rw [hint_val, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hprod_int : Integrable (fun t : ℝ ↦ ψ t * φ t) volume := by
    have hdom : Integrable ((Ioi (0 : ℝ)).indicator fun t ↦ B * Real.exp (-β * t)) volume := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      exact (exp_neg_integrableOn_Ioi 0 hβ).const_mul B
    refine hdom.mono' (hψ_meas.mul hφ_meas) (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem ht, ψ, φ, expDamped, norm_mul, norm_norm, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_toComplexEuclidean]
      have hexp1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (mem_Ioi.mp ht).le)
      have h1 := mul_le_mul hexp1 (hbd t (mem_Ioi.mp ht).le) (norm_nonneg _) zero_le_one
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (by ring)
    · simp [indicator_of_notMem ht, ψ]
  have hlap_le : ‖PaleyWiener.oneSidedLaplace (fun t ↦ (g t i : ℂ)) σ₀‖ ≤
      ∫ t : ℝ, ψ t * φ t := by
    rw [PaleyWiener.oneSidedLaplace_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
      hprod_int (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem ht, ψ, φ, expDamped, norm_mul, Complex.norm_exp,
        Complex.norm_real, Real.norm_eq_abs, norm_smul, norm_toComplexEuclidean]
      have hcoord : |g t i| ≤ ‖g t‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g t) i
      rw [show (-σ₀ * (t : ℂ)).re = -β * t + -α * t by simp [β]; ring, Real.exp_add,
        abs_of_nonneg (Real.exp_pos _).le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoord (Real.exp_pos _).le)
        (Real.exp_pos _).le
    · simp [indicator_of_notMem ht, ψ]
  have hprod_nn : 0 ≤ᵐ[volume] fun t : ℝ ↦ ψ t * φ t := Eventually.of_forall fun t ↦
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) t) (norm_nonneg _)
  have hprod_meas : AEStronglyMeasurable (fun t : ℝ ↦ ψ t * φ t) volume := hψ_meas.mul hφ_meas
  have h1_enorm : ENNReal.ofReal (∫ t : ℝ, ψ t * φ t) =
      eLpNorm (fun t : ℝ ↦ ψ t * φ t) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm hprod_meas,
      ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn]
    exact lintegral_congr fun t ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg
      (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) t) (norm_nonneg _))]
  have hholder := eLpNorm_le_eLpNorm_mul_eLpNorm (p := 2) (q := 2) (r := 1) (· * ·) (1 : ℝ≥0)
    continuous_mul hψ_meas hφ_meas (Eventually.of_forall fun t ↦ by simp [nnNorm_mul])
  have hle : ENNReal.ofReal (∫ t : ℝ, ψ t * φ t) ≤ eLpNorm ψ 2 volume * eLpNorm φ 2 volume := by
    simpa [h1_enorm] using hholder
  have htoR := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hψ_mem.eLpNorm_lt_top.ne hφ_mem.eLpNorm_lt_top.ne)).mpr hle
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hprod_nn), ENNReal.toReal_mul, hψ_norm,
    eLpNorm_norm (expDamped α g) (expDamped_aestronglyMeasurable α hg)] at htoR
  exact hlap_le.trans htoR

private lemma not_isCaputoLyapunovStable_of_eigval_sector_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {q r₀ : ℝ} {M : Matrix ι ι ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    {K L : ℝ≥0} (hq0 : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r₀) (hf0 : f 0 = 0)
    (hf_deriv : ∀ x ∈ Metric.closedBall 0 r₀, HasFDerivAt f (f' x) x)
    (hf'₀ : f' 0 = M.toEuclideanLin.toContinuousLinearMap)
    (hf_lip : LipschitzOnWith K f (Metric.closedBall 0 r₀))
    (hf'_lip : LipschitzOnWith L f' (Metric.closedBall 0 r₀))
    (heig : ∃ lam : ℂ, Polynomial.aeval lam M.charpoly = 0 ∧ lam ≠ 0 ∧
      |Complex.arg lam| < Real.pi * q / 2) :
    ¬ IsCaputoLyapunovStable q f 0 := by
  intro hstab
  obtain ⟨lam₀, hlam₀_rt, hlam₀_ne, hlam₀_arg⟩ := heig
  let σ₀ : ℂ := Complex.sectorRoot q lam₀
  have hσ₀_ne := Complex.sectorRoot_ne_zero q lam₀ hlam₀_ne
  have hσ₀_re := Complex.sectorRoot_re_pos hq0 hlam₀_ne hlam₀_arg
  have hσ₀_pow : σ₀ ^ (q : ℂ) = lam₀ := Complex.sectorRoot_cpow_eq hq0 hlam₀_ne hlam₀_arg
  obtain ⟨α, hα_pos, hα_lt, hdet⟩ :=
    exists_abscissa_of_eigval_sector hq0 hq1 M hlam₀_rt hlam₀_ne hlam₀_arg
  obtain ⟨K_α, C_res₀, hK_pos, hC_pos, hres_op, hres_rhs⟩ :=
    exists_resolvent_bounds_on_line hq0 hq1 hα_pos hdet
  let C_l2 : ℝ := (eLpNorm (fun ξ : ℝ ↦ ‖lineParam α ξ‖⁻¹) 2 volume).toReal
  obtain ⟨w, i₀, hw_i₀, hw_eig, hu₀_norm, hw_u₀⟩ :=
    exists_left_eigenvector_and_real_unit M hlam₀_rt
  let u₀ : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
  let M_op := M.toEuclideanLin.toContinuousLinearMap
  let W₁ : ℝ := ∑ i, ‖w i‖
  let C_cs : ℝ := Real.sqrt ((2 * (σ₀.re - α))⁻¹)
  let C_lhs : ℝ := 2 * C_res₀ * C_l2
  let c_low : ℝ := ‖σ₀ ^ ((q - 1 : ℝ) : ℂ)‖ * ‖w i₀‖
  have hW₁_nn : 0 ≤ W₁ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hC_cs_pos : 0 < C_cs := Real.sqrt_pos.mpr (inv_pos.mpr (by linarith))
  have hC_lhs_nn : 0 ≤ C_lhs := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hc_low_pos : 0 < c_low := mul_pos
    (norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hσ₀_ne))) (norm_pos_iff.mpr hw_i₀)
  let B_denom : ℝ := (W₁ + 1) * C_cs * (C_lhs + 1)
  have hB_denom_pos : 0 < B_denom := by dsimp [B_denom]; positivity
  let η : ℝ := min ((2 * K_α)⁻¹) (c_low / (2 * B_denom))
  have hη_pos : 0 < η := lt_min (inv_pos.mpr (by positivity)) (div_pos hc_low_pos (by positivity))
  have hKη : K_α * η ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
  have hf_M : HasFDerivAt f M_op 0 := by
    change HasFDerivAt f M.toEuclideanLin.toContinuousLinearMap 0
    rw [← hf'₀]; exact hf_deriv 0 (Metric.mem_closedBall_self hr₀.le)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_bd⟩ := Metric.mem_nhds_iff.mp
    (show ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ ι), ‖f x - M_op x‖ ≤ η * ‖x‖ by
      simpa [hf0] using hf_M.isLittleO.bound hη_pos)
  let ρ : ℝ := min r₀ (ρ₁ / 2)
  have hρ_pos : 0 < ρ := lt_min hr₀ (half_pos hρ₁_pos)
  have hρ_sub : Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ ⊆ Metric.closedBall 0 r₀ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  obtain ⟨ftilde, ftilde', Ktilde, hft_deriv, hft_lip, hft'_loc, hft_in, hft_out, hft_convex⟩ :=
    exists_smooth_radial_cutoff_field M_op f f' hρ_pos K L
      (fun x hx ↦ hf_deriv x (hρ_sub hx)) (hf_lip.mono hρ_sub) (hf'_lip.mono hρ_sub)
  have hft_eta : ∀ x : EuclideanSpace ℝ ι, ‖ftilde x - M_op x‖ ≤ η * ‖x‖ := fun x ↦ by
    by_cases hx : ‖x‖ ≤ ρ
    · obtain ⟨c, hc, hceq⟩ := hft_convex x
      rw [hceq, norm_smul, Real.norm_of_nonneg hc.1]
      refine (mul_le_mul_of_nonneg_right hc.2 (norm_nonneg _)).trans ((one_mul _).le.trans
        (hρ₁_bd ?_))
      rw [Metric.mem_ball, dist_zero_right]
      exact hx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ₁_pos))
    · rw [hft_out x (not_le.mp hx).le, sub_self, norm_zero]
      exact mul_nonneg hη_pos.le (norm_nonneg _)
  obtain ⟨δ_loc, hδ_loc_pos, hδ_loc_stab⟩ :=
    (isCaputoLyapunovStable_iff.mp hstab).2 (ρ / 2) (half_pos hρ_pos)
  let s₀ : ℝ := min (ρ / 4) (δ_loc / 2)
  have hs₀_pos : 0 < s₀ := lt_min (by positivity) (half_pos hδ_loc_pos)
  let y₀ : EuclideanSpace ℝ ι := s₀ • u₀
  have hy₀_norm : ‖y₀‖ = s₀ := by rw [norm_smul, Real.norm_of_nonneg hs₀_pos.le, hu₀_norm, mul_one]
  have hy₀_lt_δ : ‖y₀‖ < δ_loc :=
    hy₀_norm ▸ (min_le_right _ _).trans_lt (half_lt_self hδ_loc_pos)
  obtain ⟨y, hy_glob, hy0⟩ :=
    exists_isCaputoGlobalSol_of_hasFDerivAt_bounded hq0 hq1 hft_deriv hft_lip hft'_loc y₀
  have hy_bd_le : ∀ t ≥ 0, ‖y t‖ ≤ ρ / 2 := fun t ht ↦ by
    by_contra hlt
    let S : Set ℝ := {s ∈ Icc 0 t | ρ / 2 ≤ ‖y s‖}
    have hS_closed : IsClosed S := (hy_glob.continuousOn.mono
      Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_le continuous_const continuous_norm)
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t₁ := sInf S
    have ht₁ := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, (not_le.mp hlt).le⟩ hS_bdd
    have hy_loc_ft := hy_glob.restrict_Icc ht₁.1.1
    have hy_loc_f : IsCaputoLocalSol q f t₁ y := isCaputoLocalSol_iff.mpr
      ⟨hy_loc_ft.nonneg, hy_loc_ft.continuousOn, fun s hs ↦ hy_loc_ft.differentiableAt hs,
        hy_loc_ft.integrableOn_deriv, fun s hs ↦ hy_loc_ft.riemannLiouvilleIntegrable hs,
        fun s hs ↦ by
          have hlt' : ‖y s‖ < ρ / 2 := not_le.mp fun hle ↦ by
            linarith [csInf_le hS_bdd ⟨⟨hs.1.le, hs.2.le.trans ht₁.1.2⟩, hle⟩, hs.2]
          rw [hy_loc_ft.caputoDeriv_eq hs, hft_in _ hlt'.le]⟩
    have hlt_t₁ := hδ_loc_stab t₁ ht₁.1.1 y hy_loc_f (by simpa [hy0] using hy₀_lt_δ)
      t₁ ⟨ht₁.1.1, le_rfl⟩
    simp only [sub_zero] at hlt_t₁; linarith [ht₁.2]
  have hL2_y : (eLpNorm (expDamped α y) 2 volume).toReal ≤ C_lhs * ‖y₀‖ := by
    simpa [hy0, C_lhs, C_l2, M_op] using eLpNorm_expDamped_le_of_eta hq0 hq1 hα_pos
      (half_pos hρ_pos).le hK_pos hC_pos hη_pos.le hKη hy_glob hft_lip.continuous hy_bd_le
      (fun t _ ↦ hft_eta (y t)) hdet hres_op hres_rhs
  let g : ℝ → EuclideanSpace ℝ ι := fun t ↦ ftilde (y t) - M_op (y t)
  have hcont_g : ContinuousOn g (Ici 0) :=
    (hft_lip.continuous.comp_continuousOn hy_glob.continuousOn).sub
      (M_op.continuous.comp_continuousOn hy_glob.continuousOn)
  have hbd_g : ∀ t ≥ 0, ‖g t‖ ≤ η * (ρ / 2) := fun t ht ↦
    (hft_eta (y t)).trans (mul_le_mul_of_nonneg_left (hy_bd_le t ht) hη_pos.le)
  have hG_le_F := eLpNorm_expDamped_le_mul hα_pos (half_pos hρ_pos).le
    (mul_nonneg hη_pos.le (half_pos hρ_pos).le) hη_pos.le hy_glob.continuousOn hcont_g
    hy_bd_le hbd_g (fun t _ ↦ hft_eta (y t))
  have hσ₀_eq : σ₀ ^ ((q - 1 : ℝ) : ℂ) * (∑ i, w i * (y₀ i : ℂ)) =
      -∑ i, w i * PaleyWiener.oneSidedLaplace (fun t ↦ (g t i : ℂ)) σ₀ := by
    have hcoord : ∀ i, σ₀ ^ (q : ℂ) * PaleyWiener.oneSidedLaplace (fun t ↦ (y t i : ℂ)) σ₀ -
          ∑ j, (M i j : ℂ) * PaleyWiener.oneSidedLaplace (fun t ↦ (y t j : ℂ)) σ₀ =
        σ₀ ^ ((q - 1 : ℝ) : ℂ) * (y₀ i : ℂ) +
          PaleyWiener.oneSidedLaplace (fun t ↦ (g t i : ℂ)) σ₀ := fun i ↦ by
      simpa [hy0, g, M_op] using laplace_volterra_global_sol hq0 hq1 (half_pos hρ_pos).le
        (mul_nonneg hη_pos.le (half_pos hρ_pos).le) hy_glob hft_lip.continuous hy_bd_le hbd_g
        hσ₀_re i
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ congrArg (w i * ·) (hcoord i)
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
      ← mul_assoc] at hsum
    have hlhs : ∑ i, w i * σ₀ ^ (q : ℂ) *
          PaleyWiener.oneSidedLaplace (fun t ↦ (y t i : ℂ)) σ₀ -
        ∑ i, ∑ j, w i * (M i j : ℂ) *
          PaleyWiener.oneSidedLaplace (fun t ↦ (y t j : ℂ)) σ₀ = 0 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hw_eig, hσ₀_pow]
      rw [Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (w i) lam₀], sub_self]
    rw [hlhs, Finset.sum_congr rfl fun i _ ↦ show w i * σ₀ ^ ((q - 1 : ℝ) : ℂ) * (y₀ i : ℂ) =
      σ₀ ^ ((q - 1 : ℝ) : ℂ) * (w i * (y₀ i : ℂ)) from by ring, ← Finset.mul_sum] at hsum
    linear_combination -hsum
  have hnorm_lhs : ‖σ₀ ^ ((q - 1 : ℝ) : ℂ) * (∑ i, w i * (y₀ i : ℂ))‖ = c_low * ‖y₀‖ := by
    have hsum_y₀ : ∑ i, w i * (y₀ i : ℂ) = (s₀ : ℂ) * w i₀ := by
      have hterm : ∀ i, w i * (y₀ i : ℂ) = (s₀ : ℂ) * (w i * (u₀ i : ℂ)) := fun i ↦ by
        change w i * ((s₀ * u₀ i : ℝ) : ℂ) = _; push_cast; ring
      simp_rw [hterm, ← Finset.mul_sum]; exact congrArg ((s₀ : ℂ) * ·) hw_u₀
    rw [hsum_y₀, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₀_pos.le,
      hy₀_norm]; dsimp [c_low]; ring
  have hnorm_rhs : ‖-∑ i, w i * PaleyWiener.oneSidedLaplace (fun t ↦ (g t i : ℂ)) σ₀‖ ≤
      W₁ * C_cs * η * C_lhs * ‖y₀‖ := by
    rw [norm_neg]
    calc ‖∑ i, w i * PaleyWiener.oneSidedLaplace (fun t ↦ (g t i : ℂ)) σ₀‖
        ≤ ∑ i, ‖w i‖ * ‖PaleyWiener.oneSidedLaplace (fun t ↦ (g t i : ℂ)) σ₀‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_mul _ _).le)
      _ ≤ ∑ i, ‖w i‖ * (C_cs * (eLpNorm (expDamped α g) 2 volume).toReal) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (norm_oneSidedLaplace_le_cauchySchwarz hα_pos
              (mul_nonneg hη_pos.le (half_pos hρ_pos).le) hα_lt hcont_g hbd_g i) (norm_nonneg _)
      _ = W₁ * (C_cs * (eLpNorm (expDamped α g) 2 volume).toReal) := by rw [← Finset.sum_mul]
      _ ≤ W₁ * (C_cs * (η * (C_lhs * ‖y₀‖))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hG_le_F.trans (mul_le_mul_of_nonneg_left hL2_y hη_pos.le))
            hC_cs_pos.le) hW₁_nn
      _ = W₁ * C_cs * η * C_lhs * ‖y₀‖ := by ring
  have hstrict : W₁ * C_cs * η * C_lhs < c_low := by
    have h1 : W₁ * C_cs * C_lhs ≤ B_denom := by
      dsimp [B_denom]; exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hC_cs_pos.le)
        (by linarith) hC_lhs_nn (by positivity)
    have h2 : B_denom * η ≤ c_low / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
      hB_denom_pos.le).trans_eq (by field_simp [hB_denom_pos.ne'])
    nlinarith [half_lt_self hc_low_pos, hη_pos]
  have hy₀_pos : 0 < ‖y₀‖ := by rw [hy₀_norm]; exact hs₀_pos
  have hcontra : c_low * ‖y₀‖ ≤ W₁ * C_cs * η * C_lhs * ‖y₀‖ := by
    rw [← hnorm_lhs, hσ₀_eq]; exact hnorm_rhs
  nlinarith

end InstabilityProof

/-! ### 4. Nonlinear Sectorial and Positive-Eigenvalue Instability Theorems -/

/-- **Nonlinear Matignon linearization instability theorem** for autonomous Caputo systems of
order $q \in (0, 1)$ on finite-dimensional real Euclidean space: if $f(x_e) = 0$ is $C^{1, 1}$ on
a closed ball around $x_e$ with Jacobian matrix $M$ having an eigenvalue $\lambda_0 \ne 0$ in the
unstable sector $|\arg \lambda_0| < \pi q / 2$, then $x_e$ is not Lyapunov stable. -/
theorem not_isCaputoLyapunovStable_of_eigval_sector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q r₀ : ℝ} {M : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    {xₑ : EuclideanSpace ℝ ι} {K L : ℝ≥0} (hq0 : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r₀)
    (hxₑ : f xₑ = 0) (hf_deriv : ∀ x ∈ Metric.closedBall xₑ r₀, HasFDerivAt f (f' x) x)
    (hf'₀ : f' xₑ = M.toEuclideanLin.toContinuousLinearMap)
    (hf_lip : LipschitzOnWith K f (Metric.closedBall xₑ r₀))
    (hf'_lip : LipschitzOnWith L f' (Metric.closedBall xₑ r₀))
    (heig : ∃ lam : ℂ, Polynomial.aeval lam M.charpoly = 0 ∧ lam ≠ 0 ∧
      |Complex.arg lam| < Real.pi * q / 2) :
    ¬ IsCaputoLyapunovStable q f xₑ := by
  rw [← isCaputoLyapunovStable_sub_const_iff]
  let f₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ f (xₑ + z)
  let f₀' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun z ↦ f' (xₑ + z)
  have hshift : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r₀,
      xₑ + z ∈ Metric.closedBall xₑ r₀ := fun z hz ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm] using hz
  have hf₀_deriv : ∀ z ∈ Metric.closedBall 0 r₀, HasFDerivAt f₀ (f₀' z) z := fun z hz ↦
    ((hf_deriv (xₑ + z) (hshift z hz)).comp z ((hasFDerivAt_id z).const_add xₑ)).congr_fderiv
      (by ext w; simp [f₀'])
  have hf₀_lip : LipschitzOnWith K f₀ (Metric.closedBall 0 r₀) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simpa [f₀, dist_eq_norm, add_sub_add_left_eq_sub] using
        hf_lip.dist_le_mul _ (hshift x hx) _ (hshift y hy)
  have hf₀'_lip : LipschitzOnWith L f₀' (Metric.closedBall 0 r₀) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simpa [f₀', dist_eq_norm, add_sub_add_left_eq_sub] using
        hf'_lip.dist_le_mul _ (hshift x hx) _ (hshift y hy)
  exact not_isCaputoLyapunovStable_of_eigval_sector_zero (f := f₀) (f' := f₀') hq0 hq1 hr₀
    (by simpa [f₀] using hxₑ) hf₀_deriv (by simpa [f₀'] using hf'₀) hf₀_lip hf₀'_lip heig

/-- Under the hypotheses of `ODE.not_isCaputoLyapunovStable_of_eigval_sector`, the equilibrium
`xₑ` is not locally asymptotically stable. -/
theorem not_isCaputoLocallyAsymptoticallyStable_of_eigval_sector {ι : Type*} [Fintype ι]
    [DecidableEq ι] {q r₀ : ℝ} {M : Matrix ι ι ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    {xₑ : EuclideanSpace ℝ ι} {K L : ℝ≥0} (hq0 : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r₀)
    (hxₑ : f xₑ = 0) (hf_deriv : ∀ x ∈ Metric.closedBall xₑ r₀, HasFDerivAt f (f' x) x)
    (hf'₀ : f' xₑ = M.toEuclideanLin.toContinuousLinearMap)
    (hf_lip : LipschitzOnWith K f (Metric.closedBall xₑ r₀))
    (hf'_lip : LipschitzOnWith L f' (Metric.closedBall xₑ r₀))
    (heig : ∃ lam : ℂ, Polynomial.aeval lam M.charpoly = 0 ∧ lam ≠ 0 ∧
      |Complex.arg lam| < Real.pi * q / 2) :
    ¬ IsCaputoLocallyAsymptoticallyStable q f xₑ := fun h ↦
  not_isCaputoLyapunovStable_of_eigval_sector hq0 hq1 hr₀ hxₑ hf_deriv hf'₀ hf_lip hf'_lip heig
    h.isCaputoLyapunovStable

/-- $C^2$ specialization of `ODE.not_isCaputoLyapunovStable_of_eigval_sector`. -/
theorem not_isCaputoLyapunovStable_of_contDiffAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ} {M : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {xₑ : EuclideanSpace ℝ ι} (hq0 : 0 < q) (hq1 : q < 1) (hxₑ : f xₑ = 0)
    (hf_c2 : ContDiffAt ℝ 2 f xₑ)
    (hf_fderiv : HasFDerivAt f M.toEuclideanLin.toContinuousLinearMap xₑ)
    (heig : ∃ lam : ℂ, Polynomial.aeval lam M.charpoly = 0 ∧ lam ≠ 0 ∧
      |Complex.arg lam| < Real.pi * q / 2) :
    ¬ IsCaputoLyapunovStable q f xₑ := by
  obtain ⟨u, hu_nhds, hu_c2⟩ := hf_c2.contDiffOn (m := 2) (n := 2) le_rfl (by simp)
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  let U : Set (EuclideanSpace ℝ ι) := Metric.ball xₑ ε
  have hU_c2 : ContDiffOn ℝ 2 f U := hu_c2.mono hε_sub
  have hU_c1 : ContDiffOn ℝ 1 (fderivWithin ℝ f U) U :=
    hU_c2.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hU_c0 : ContDiffOn ℝ 0 (fderivWithin ℝ (fderivWithin ℝ f U) U) U :=
    hU_c1.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
  let r₀ : ℝ := ε / 2
  have hr₀_pos : 0 < r₀ := half_pos hε_pos
  have hr₀_sub : Metric.closedBall xₑ r₀ ⊆ U :=
    Metric.closedBall_subset_ball (half_lt_self hε_pos)
  let f' := fderiv ℝ f
  have hf_deriv : ∀ x ∈ Metric.closedBall xₑ r₀, HasFDerivAt f (f' x) x := fun x hx ↦
    ((hU_c2.differentiableOn (by decide) x (hr₀_sub hx)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hr₀_sub hx))).hasFDerivAt
  have hf'_eq : EqOn (fderivWithin ℝ f U) f' U := fun _ hx ↦
    fderivWithin_of_isOpen Metric.isOpen_ball hx
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall xₑ r₀).exists_bound_of_continuousOn
    ((hU_c1.continuousOn.mono hr₀_sub).congr fun x hx ↦ (hf'_eq (hr₀_sub hx)).symm)
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall xₑ r₀).exists_bound_of_continuousOn
    (hU_c0.continuousOn.mono hr₀_sub)
  have hf_lip : LipschitzOnWith ⟨max C₁ 0, le_max_right _ _⟩ f (Metric.closedBall xₑ r₀) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact (convex_closedBall xₑ r₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz ↦ (hf_deriv z hz).hasFDerivWithinAt)
        (fun z hz ↦ (hC₁ z hz).trans (le_max_left _ _)) hy hx
  have hf'_lip : LipschitzOnWith ⟨max C₂ 0, le_max_right _ _⟩ f' (Metric.closedBall xₑ r₀) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      refine (convex_closedBall xₑ r₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f' := fderivWithin ℝ (fderivWithin ℝ f U) U) (fun z hz ↦ ?_)
        (fun z hz ↦ (hC₂ z hz).trans (le_max_left _ _)) hy hx
      have hzU : z ∈ U := hr₀_sub hz
      have hdw := ((hU_c1.differentiableOn one_ne_zero z hzU).differentiableAt
        (Metric.isOpen_ball.mem_nhds hzU)).hasFDerivAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, Metric.isOpen_ball.mem_nhds hzU, hf'_eq⟩).symm
      rw [← fderivWithin_of_isOpen Metric.isOpen_ball hzU] at hdw
      exact hdw.hasFDerivWithinAt
  exact not_isCaputoLyapunovStable_of_eigval_sector hq0 hq1 hr₀_pos hxₑ hf_deriv hf_fderiv.fderiv
    hf_lip hf'_lip heig

/-- Positive-eigenvalue specialization of `ODE.not_isCaputoLyapunovStable_of_eigval_sector`. -/
theorem not_isCaputoLyapunovStable_of_pos_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q r₀ : ℝ} {M : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    {xₑ : EuclideanSpace ℝ ι} {K L : ℝ≥0} (hq0 : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r₀)
    (hxₑ : f xₑ = 0) (hf_deriv : ∀ x ∈ Metric.closedBall xₑ r₀, HasFDerivAt f (f' x) x)
    (hf'₀ : f' xₑ = M.toEuclideanLin.toContinuousLinearMap)
    (hf_lip : LipschitzOnWith K f (Metric.closedBall xₑ r₀))
    (hf'_lip : LipschitzOnWith L f' (Metric.closedBall xₑ r₀))
    (heig : ∃ lam : ℝ, 0 < lam ∧ Polynomial.aeval (lam : ℂ) M.charpoly = 0) :
    ¬ IsCaputoLyapunovStable q f xₑ := by
  obtain ⟨lam, hlam_pos, hlam_rt⟩ := heig
  refine not_isCaputoLyapunovStable_of_eigval_sector hq0 hq1 hr₀ hxₑ hf_deriv hf'₀ hf_lip
    hf'_lip ⟨(lam : ℂ), hlam_rt, Complex.ofReal_ne_zero.mpr hlam_pos.ne', ?_⟩
  rw [Complex.arg_ofReal_of_nonneg hlam_pos.le, abs_zero]; positivity

/-- Positive-eigenvalue $C^2$ specialization of `ODE.not_isCaputoLyapunovStable_of_contDiffAt`. -/
theorem not_isCaputoLyapunovStable_of_pos_eigenvalue_of_contDiffAt {ι : Type*} [Fintype ι]
    [DecidableEq ι] {q : ℝ} {M : Matrix ι ι ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {xₑ : EuclideanSpace ℝ ι}
    (hq0 : 0 < q) (hq1 : q < 1) (hxₑ : f xₑ = 0) (hf_c2 : ContDiffAt ℝ 2 f xₑ)
    (hf_fderiv : HasFDerivAt f M.toEuclideanLin.toContinuousLinearMap xₑ)
    (heig : ∃ lam : ℝ, 0 < lam ∧ Polynomial.aeval (lam : ℂ) M.charpoly = 0) :
    ¬ IsCaputoLyapunovStable q f xₑ := by
  obtain ⟨lam, hlam_pos, hlam_rt⟩ := heig
  refine not_isCaputoLyapunovStable_of_contDiffAt hq0 hq1 hxₑ hf_c2 hf_fderiv
    ⟨(lam : ℂ), hlam_rt, Complex.ofReal_ne_zero.mpr hlam_pos.ne', ?_⟩
  rw [Complex.arg_ofReal_of_nonneg hlam_pos.le, abs_zero]; positivity

/-! ### 5. Scalar and Non-Diagonalizable Jordan-Block Instability Witnesses -/

private lemma not_isCaputoLyapunovStable_linear_of_pos_eigenvalue {ι : Type*} [Fintype ι]
    [DecidableEq ι] {q : ℝ} {M : Matrix ι ι ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (heig : ∃ lam : ℝ, 0 < lam ∧ Polynomial.aeval (lam : ℂ) M.charpoly = 0) :
    ¬ IsCaputoLyapunovStable q M.toEuclideanLin 0 := by
  let M_op := M.toEuclideanLin.toContinuousLinearMap
  exact not_isCaputoLyapunovStable_of_pos_eigenvalue (f := M.toEuclideanLin)
    (f' := fun _ ↦ M_op) (K := ‖M_op‖₊) (L := 0) hq0 hq1 zero_lt_one (map_zero _)
    (fun _ _ ↦ M_op.hasFDerivAt) rfl (M_op.lipschitzWith.lipschitzOnWith)
    ((LipschitzWith.const M_op).lipschitzOnWith) heig

/-- **Scalar positive multiplication instability witness**: for $0 < q < 1$ and $a > 0$, the
origin is not Lyapunov stable for ${}^C D_{0^+}^q y(t) = a y(t)$. -/
theorem not_isCaputoLyapunovStable_pos_mul {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    ¬ IsCaputoLyapunovStable q (fun x : ℝ ↦ a * x) 0 := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![a]]
  have heq : (fun z : ℝ ↦ e (M.toEuclideanLin (e.symm z))) = fun z : ℝ ↦ a * z := by
    ext z; simp [e, M, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
  have hM_eig : Polynomial.aeval (a : ℂ) M.charpoly = 0 :=
    aeval_charpoly_eq_zero_of_det_evalMat (by simp [evalMat, M, Matrix.det_unique])
  intro hstab
  rw [← heq, show (0 : ℝ) = e 0 by simp, isCaputoLyapunovStable_conj_iff] at hstab
  exact not_isCaputoLyapunovStable_linear_of_pos_eigenvalue hq0 hq1 ⟨a, ha, hM_eig⟩ hstab

/-- **Non-diagonalizable Jordan-block instability witness**: for $0 < q < 1$ and $a > 0$, the
origin is not Lyapunov stable for the $2 \times 2$ upper-triangular Jordan block
$\begin{pmatrix} a & 1 \\ 0 & a \end{pmatrix}$. -/
theorem not_isCaputoLyapunovStable_jordanBlock_pos {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) :
    ¬ IsCaputoLyapunovStable q
      (Matrix.of ![![a, 1], ![0, a]] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, 1], ![0, a]]
  have hM_eig : Polynomial.aeval (a : ℂ) M.charpoly = 0 :=
    aeval_charpoly_eq_zero_of_det_evalMat (by simp [evalMat, M, Matrix.det_fin_two])
  exact not_isCaputoLyapunovStable_linear_of_pos_eigenvalue hq0 hq1 ⟨a, ha, hM_eig⟩

end ODE
