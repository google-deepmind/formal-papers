module

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import PaperLib.Analysis.SpecialFunctions.HankelLargeArg

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import PaperLib.Analysis.PlanarElasticScattering.RellichLemma.BesselODE
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integer-Order Watson Representation, Large-Argument Asymptotics, and Ratio Bounds

Exact Watson representation of `Complex.hankelH1Int` (`m : ℕ`, `0 < x`), all-integer-order
`O(x^{-(3/2)})` asymptotics on `[1, ∞)`, and uniform factorial-decay ratio bounds on `[x₀, ∞)`.

## Main declarations

* `Complex.hankelAmplitude_natCast_succ`
* `Complex.hankelH1Int_zero_eq_watson`, `Complex.hankelH1Int_natCast_eq_watson`
* `Complex.exists_norm_hankelH1Int_sub_le`, `Complex.exists_norm_hankelH2Int_sub_le`,
  `Complex.exists_norm_exp_neg_I_mul_hankelH1Int_sub_le`,
  `Complex.exists_norm_hankelH1_intCast_sub_le`
* `Complex.exists_norm_besselJ_mul_hankelH1Int_div_le`,
  `Complex.exists_norm_besselJ_mul_deriv_hankelH1Int_div_le`,
  `Complex.exists_norm_besselJ_mul_deriv_deriv_hankelH1Int_div_le`,
  `Complex.exists_sqrt_mul_norm_besselJ_mul_hankelH1Int_div_le`,
  `Complex.exists_sqrt_mul_norm_besselJ_mul_deriv_hankelH1Int_div_le`

## References

* Anıl Zenginoğlu, *A null infinity layer for wave scattering*, arXiv:2111.14217 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Nat Real

namespace Complex

/-! ### Section 1: Watson Kernel Integration by Parts and Amplitude Recurrence -/

private lemma one_add_ofReal_mul_I_re (r : ℝ) : (1 + (r : ℂ) * I).re = 1 := by
  simp only [add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, zero_mul,
    sub_zero, add_zero]

private lemma one_add_I_mul_div_eq {x u : ℝ} :
    1 + I * (u : ℂ) / (2 * (x : ℂ)) = 1 + ((u / (2 * x) : ℝ) : ℂ) * I := by push_cast; ring

private lemma one_add_I_mul_div_mem_slitPlane (x u : ℝ) :
    1 + I * (u : ℂ) / (2 * (x : ℂ)) ∈ slitPlane := by
  rw [one_add_I_mul_div_eq, mem_slitPlane_iff]; left
  rw [one_add_ofReal_mul_I_re]; exact zero_lt_one

private lemma one_add_I_mul_div_ne_zero (x u : ℝ) : 1 + I * (u : ℂ) / (2 * (x : ℂ)) ≠ 0 :=
  slitPlane_ne_zero (one_add_I_mul_div_mem_slitPlane x u)

private lemma norm_one_add_I_mul_div_cpow_le {x : ℝ} (hx : 0 < x) (γ u : ℝ) :
    ‖(1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (γ : ℂ)‖ ≤
      (1 + |u| / (2 * x)) ^ (Nat.ceil (max 0 γ)) := by
  have hne := one_add_I_mul_div_ne_zero x u; rw [one_add_I_mul_div_eq] at hne ⊢
  have h1 : 1 ≤ ‖1 + ((u / (2 * x) : ℝ) : ℂ) * I‖ := by
    have h := abs_re_le_norm (1 + ((u / (2 * x) : ℝ) : ℂ) * I)
    rwa [one_add_ofReal_mul_I_re, abs_one] at h
  have h2 : ‖1 + ((u / (2 * x) : ℝ) : ℂ) * I‖ ≤ 1 + |u| / (2 * x) :=
    (norm_add_le _ _).trans_eq <| by
      rw [norm_one, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity : 0 < 2 * x)]
  rw [norm_cpow_of_ne_zero hne]; simp only [ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]
  exact ((Real.rpow_le_rpow_of_exponent_le h1 (le_max_right 0 γ)).trans
    (Real.rpow_le_rpow (by linarith) h2 (le_max_left 0 γ))).trans
    ((Real.rpow_le_rpow_of_exponent_le
      (by linarith [div_nonneg (abs_nonneg u) (by positivity : 0 ≤ 2 * x)])
      (Nat.le_ceil _)).trans_eq (Real.rpow_natCast _ _))

private lemma integrableOn_exp_neg_mul_rpow_Ioi {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ s) (Ioi 0) :=
  (Real.GammaIntegral_convergent (s := s + 1) (by linarith)).congr_fun
    (fun _ _ ↦ by simp [add_sub_cancel_right]) measurableSet_Ioi

private lemma integrableOn_exp_neg_mul_rpow_poly {s : ℝ} (hs : -1 < s) (c : ℝ) (N : ℕ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ s * (1 + c * u) ^ N) (Ioi 0) := by
  have hsum : IntegrableOn (fun u : ℝ ↦ ∑ j ∈ Finset.range (N + 1),
      (N.choose j : ℝ) * c ^ j * (Real.exp (-u) * u ^ (s + (j : ℝ)))) (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦
      (integrableOn_exp_neg_mul_rpow_Ioi (by linarith [j.cast_nonneg (α := ℝ)])).const_mul _
  refine hsum.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  rw [add_comm 1 (c * u), add_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [one_pow, mul_one, mul_pow, Real.rpow_add hu, Real.rpow_natCast]; ring

private def hankelKernel (a γ x u : ℝ) : ℂ :=
  (Real.exp (-u) : ℂ) * (u : ℂ) ^ (a : ℂ) * (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (γ : ℂ)

private def hankelKernelInt (a γ x : ℝ) : ℂ := ∫ u in Ioi (0 : ℝ), hankelKernel a γ x u

private lemma norm_hankelKernel {a x u : ℝ} (hu : 0 < u) (γ : ℝ) : ‖hankelKernel a γ x u‖ =
    Real.exp (-u) * u ^ a * ‖(1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (γ : ℂ)‖ := by
  rw [hankelKernel, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← ofReal_cpow hu.le, norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu _)]

private lemma integrableOn_hankelKernel {a x : ℝ} (ha : -1 < a) (hx : 0 < x) (γ : ℝ) :
    IntegrableOn (hankelKernel a γ x) (Ioi 0) := by
  have h1 : Continuous (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) :=
    continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)
  have h2 : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (a : ℂ)) (Ioi 0) := fun u (hu : 0 < u) ↦
    ((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hu)).comp
      continuous_ofReal.continuousAt).continuousWithinAt
  have h3 : ContinuousOn (fun u : ℝ ↦ (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (γ : ℂ)) (Ioi 0) :=
    fun u _ ↦ (ContinuousAt.cpow (by fun_prop : Continuous fun t : ℝ ↦
      1 + I * (t : ℂ) / (2 * (x : ℂ))).continuousAt continuousAt_const
      (one_add_I_mul_div_mem_slitPlane x u)).continuousWithinAt
  refine (integrableOn_exp_neg_mul_rpow_poly ha (1 / (2 * x)) (Nat.ceil (max 0 γ))).mono'
    (((h1.continuousOn.mul h2).mul h3).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hle := norm_one_add_I_mul_div_cpow_le hx γ u; rw [abs_of_pos hu] at hle
  rw [norm_hankelKernel hu]
  exact mul_le_mul_of_nonneg_left
    (hle.trans_eq (by rw [show 1 / (2 * x) * u = u / (2 * x) by ring])) (by positivity)

private lemma hankelKernelInt_add_one {a x : ℝ} (ha : -1 < a) (hx : 0 < x) (γ : ℝ) :
    hankelKernelInt a (γ + 1) x =
      hankelKernelInt a γ x + (I / (2 * (x : ℂ))) * hankelKernelInt (a + 1) γ x := by
  have h1 := integrableOn_hankelKernel ha hx γ
  have h2 := (integrableOn_hankelKernel (by linarith : -1 < a + 1) hx γ).const_mul (I / (2 * ↑x))
  have hcongr : EqOn (hankelKernel a (γ + 1) x) (fun u ↦ hankelKernel a γ x u +
      (I / (2 * (x : ℂ))) * hankelKernel (a + 1) γ x u) (Ioi 0) := fun u (hu : 0 < u) ↦ by
    dsimp only [hankelKernel]; simp only [ofReal_add, ofReal_one]
    rw [cpow_add _ _ (one_add_I_mul_div_ne_zero x u), cpow_one,
      cpow_add _ _ (ofReal_ne_zero.mpr hu.ne'), cpow_one]; ring
  dsimp only [hankelKernelInt]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add h1 h2, integral_const_mul]

private lemma integral_Ioi_hankelKernel_ibp {s x : ℝ} (hs : 0 < s) (hx : 0 < x) (γ : ℝ) :
    -hankelKernelInt s γ x + (s : ℂ) * hankelKernelInt (s - 1) γ x +
      (γ : ℂ) * (I / (2 * (x : ℂ))) * hankelKernelInt s (γ - 1) x = 0 := by
  let g := hankelKernel s γ x
  let g1 : ℝ → ℂ := fun u ↦ -hankelKernel s γ x u + (s : ℂ) * hankelKernel (s - 1) γ x u
  let g2 : ℝ → ℂ := fun u ↦ (γ : ℂ) * (I / (2 * (x : ℂ))) * hankelKernel s (γ - 1) x u
  have hg0 : g 0 = 0 := by simp [g, hankelKernel, zero_cpow (ofReal_ne_zero.mpr hs.ne')]
  have hcont0 : ContinuousWithinAt g (Ici (0 : ℝ)) 0 := by
    have hw : Continuous (fun u : ℝ ↦ (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (γ : ℂ)) :=
      continuous_iff_continuousAt.mpr fun u ↦ ContinuousAt.cpow
        (by fun_prop : Continuous fun t : ℝ ↦ 1 + I * (t : ℂ) / (2 * (x : ℂ))).continuousAt
        continuousAt_const (one_add_I_mul_div_mem_slitPlane x u)
    exact (((continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt.mul
      (continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)))).mul
      hw.continuousAt).continuousWithinAt.congr
      (fun u (hu : 0 ≤ u) ↦ by simp [g, hankelKernel, ofReal_cpow hu])
      (by simp [g, hankelKernel, zero_cpow (ofReal_ne_zero.mpr hs.ne'), Real.zero_rpow hs.ne'])
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt g (g1 u + g2 u) u := fun u (hu : 0 < u) ↦ by
    have he : HasDerivAt (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (-(Real.exp (-u) : ℂ)) u := by
      simpa using ((hasDerivAt_id' u).neg.exp).ofReal_comp
    have huD : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (s : ℂ))
        ((s : ℂ) * (u : ℂ) ^ ((s - 1 : ℝ) : ℂ)) u :=
      ((hasStrictDerivAt_cpow_const (c := (s : ℂ)) (ofReal_mem_slitPlane.mpr hu)).hasDerivAt.scomp
        u (hasDerivAt_id' u).ofReal_comp).congr_deriv (by push_cast; ring)
    have hl : HasDerivAt (fun t : ℝ ↦ 1 + I * (t : ℂ) / (2 * (x : ℂ))) (I / (2 * (x : ℂ))) u :=
      ((((hasDerivAt_id' u).ofReal_comp.const_mul I).div_const (2 * ↑x)).const_add 1).congr_deriv
        (by simp only [ofReal_one]; ring)
    have hwD : HasDerivAt (fun t : ℝ ↦ (1 + I * (t : ℂ) / (2 * (x : ℂ))) ^ (γ : ℂ))
        ((γ : ℂ) * (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((γ - 1 : ℝ) : ℂ) * (I / (2 * ↑x))) u := by
      refine ((hasStrictDerivAt_cpow_const (c := (γ : ℂ))
        (one_add_I_mul_div_mem_slitPlane x u)).hasDerivAt.scomp u hl).congr_deriv ?_
      rw [smul_eq_mul]; push_cast; ring
    refine ((he.mul huD).mul hwD).congr_deriv ?_
    dsimp only [g1, g2, hankelKernel, Pi.mul_apply]; simp only [ofReal_sub, ofReal_one]; ring
  have hint1 := integrableOn_hankelKernel (by linarith : -1 < s) hx γ
  have hint2 := integrableOn_hankelKernel (by linarith : -1 < s - 1) hx γ
  have hint3 := integrableOn_hankelKernel (by linarith : -1 < s) hx (γ - 1)
  have htop : Tendsto g atTop (𝓝 0) := by
    let M : ℕ := Nat.ceil s; let N : ℕ := Nat.ceil (max 0 γ); let C : ℝ := (1 + 1 / (2 * x)) ^ N
    refine squeeze_zero_norm' ?_
      (by simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (M + N)).const_mul C)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u (hu : 1 ≤ u)
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
    rw [show g u = hankelKernel s γ x u from rfl, norm_hankelKernel hu0]
    have hu_pow : u ^ s ≤ u ^ M :=
      (Real.rpow_le_rpow_of_exponent_le hu (Nat.le_ceil s)).trans_eq (Real.rpow_natCast _ _)
    have h1 := norm_one_add_I_mul_div_cpow_le hx γ u; rw [abs_of_pos hu0] at h1
    have h2 : 1 + u / (2 * x) ≤ (1 + 1 / (2 * x)) * u := by
      rw [add_mul, one_mul, div_eq_mul_inv, one_div]
      nlinarith [inv_pos.mpr (by positivity : 0 < 2 * x)]
    have hw_pow : ‖(1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (γ : ℂ)‖ ≤ C * u ^ N :=
      h1.trans ((pow_le_pow_left₀ (by positivity) h2 N).trans_eq (mul_pow _ _ _))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hu_pow (by positivity)) hw_pow
      (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv
    ((hint1.neg.add (hint2.const_mul _)).add (hint3.const_mul _)) htop
  rw [hg0, sub_zero] at hftc
  have h1 : ∫ u in Ioi (0 : ℝ), g1 u =
      -hankelKernelInt s γ x + (s : ℂ) * hankelKernelInt (s - 1) γ x := by
    change ∫ u in Ioi (0 : ℝ), (-hankelKernel s γ x) u + (s : ℂ) * hankelKernel (s - 1) γ x u = _
    rw [integral_add (f := -hankelKernel s γ x)
      (g := fun u ↦ (s : ℂ) * hankelKernel (s - 1) γ x u) hint1.neg (hint2.const_mul _)]
    simp only [Pi.neg_apply, integral_neg, integral_const_mul]; rfl
  have hadd : ∫ u in Ioi (0 : ℝ), g1 u + g2 u = -hankelKernelInt s γ x +
      (s : ℂ) * hankelKernelInt (s - 1) γ x +
      (γ : ℂ) * (I / (2 * (x : ℂ))) * hankelKernelInt s (γ - 1) x := by
    rw [integral_add (f := g1) (g := g2) (hint1.neg.add (hint2.const_mul _)) (hint3.const_mul _),
      h1, show ∫ u in Ioi (0 : ℝ), g2 u = _ from integral_const_mul _ _]; rfl
  exact hadd.symm.trans hftc

private lemma hasDerivAt_hankelKernelInt {a : ℝ} (ha : -1 < a) (γ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hankelKernelInt a γ)
      ((γ : ℂ) * (-I / (2 * (x : ℂ) ^ 2)) * hankelKernelInt (a + 1) (γ - 1) x) x := by
  let N : ℕ := Nat.ceil (max 0 (γ - 1))
  let bound : ℝ → ℝ := fun u ↦
    |γ| * (2 / x ^ 2) * (Real.exp (-u) * u ^ (a + 1) * (1 + (1 / x) * u) ^ N)
  have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi (x / 2)) (F := fun w u ↦ hankelKernel a γ w u)
    (F' := fun w u ↦ (γ : ℂ) * (-I / (2 * (w : ℂ) ^ 2)) * hankelKernel (a + 1) (γ - 1) w u)
    (bound := bound) (isOpen_Ioi.mem_nhds (half_lt_self hx))
    (by filter_upwards [isOpen_Ioi.mem_nhds (half_lt_self hx)] with w hw
        exact (integrableOn_hankelKernel ha (by linarith [mem_Ioi.mp hw]) γ).aestronglyMeasurable)
    (integrableOn_hankelKernel ha hx γ)
    ((integrableOn_hankelKernel (by linarith : -1 < a + 1) hx (γ - 1)).const_mul _
      |>.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) w (hw : x / 2 < w)
      have hw0 : 0 < w := by linarith
      dsimp only [bound]
      rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, norm_div, norm_neg, norm_I, norm_mul,
        Complex.norm_ofNat, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hw0,
        norm_hankelKernel hu]
      have hwinv : 1 / (2 * w ^ 2) ≤ 2 / x ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hdiv : 1 + u / (2 * w) ≤ 1 + 1 / x * u := by
        have h : u / (2 * w) ≤ u / x := by rw [div_le_div_iff₀ (by positivity) hx]; nlinarith
        linarith [show 1 / x * u = u / x by ring]
      have hcp := norm_one_add_I_mul_div_cpow_le hw0 (γ - 1) u; rw [abs_of_pos hu] at hcp
      have hcp2 : ‖(1 + I * (u : ℂ) / (2 * (w : ℂ))) ^ ((γ - 1 : ℝ) : ℂ)‖ ≤
          (1 + 1 / x * u) ^ N := hcp.trans (pow_le_pow_left₀ (by positivity) hdiv N)
      gcongr)
    ((integrableOn_exp_neg_mul_rpow_poly (by linarith : -1 < a + 1) (1 / x) N).const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) w (hw : x / 2 < w)
      have hwC : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith : 0 < w).ne'
      have harg : HasDerivAt (fun t : ℝ ↦ 1 + I * (u : ℂ) / (2 * (t : ℂ)))
          (-I * (u : ℂ) / (2 * (w : ℂ) ^ 2)) w := by
        refine ((((hasDerivAt_inv hwC).comp_ofReal.const_mul
          (I * (u : ℂ) / 2)).const_add 1).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_; field_simp [hwC]
      refine ((hasStrictDerivAt_cpow_const (c := (γ : ℂ))
        (one_add_I_mul_div_mem_slitPlane w u)).hasDerivAt.scomp w harg
        |>.const_mul ((Real.exp (-u) : ℂ) * (u : ℂ) ^ (a : ℂ))).congr_deriv ?_
      dsimp only [hankelKernel]; simp only [ofReal_add, ofReal_one, ofReal_sub]
      rw [cpow_add _ _ (ofReal_ne_zero.mpr hu.ne'), cpow_one, smul_eq_mul]; field_simp [hwC])
  refine hd_int.2.congr_deriv ?_; dsimp only [hankelKernelInt]; rw [integral_const_mul]

private lemma hankelAmplitude_eq_hankelKernelInt (ν x : ℝ) : hankelAmplitude ν x =
    (Gamma ((ν : ℂ) + 1 / 2))⁻¹ * hankelKernelInt (ν - 1 / 2) (ν - 1 / 2) x := by
  rw [hankelAmplitude_def, hankelKernelInt]; congr 2; ext u; dsimp [hankelKernel]; push_cast; ring

private lemma hasDerivAt_hankelAmplitude {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hankelAmplitude ν) ((Gamma ((ν : ℂ) + 1 / 2))⁻¹ * ((ν - 1 / 2 : ℝ) : ℂ) *
      (-I / (2 * (x : ℂ) ^ 2)) * hankelKernelInt (ν + 1 / 2) (ν - 3 / 2) x) x := by
  have hd := (hasDerivAt_hankelKernelInt (a := ν - 1 / 2) (by linarith) (ν - 1 / 2) hx).const_mul
    (Gamma ((ν : ℂ) + 1 / 2))⁻¹
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    hankelAmplitude_eq_hankelKernelInt ν y)).congr_deriv ?_
  rw [show ν - 1 / 2 + 1 = ν + 1 / 2 by ring, show ν - 1 / 2 - 1 = ν - 3 / 2 by ring]; ring

/-- **Watson amplitude recurrence**: for every natural order `m : ℕ` and `0 < x`,
`A_{m + 1}(x) = (1 + i (m + 1/2) / x) A_m(x) - i A_m'(x)`. -/
theorem hankelAmplitude_natCast_succ (m : ℕ) {x : ℝ} (hx : 0 < x) :
    hankelAmplitude ((m + 1 : ℕ) : ℝ) x =
      (1 + I * ((m : ℂ) + 1 / 2) / (x : ℂ)) * hankelAmplitude (m : ℝ) x -
        I * deriv (hankelAmplitude (m : ℝ)) x := by
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  set ν : ℝ := (m : ℝ); have hν : -1 / 2 < ν := by linarith [m.cast_nonneg (α := ℝ)]
  set G1 : ℂ := (ν : ℂ) + 1 / 2; set G : ℂ := Gamma G1
  have hGne : G ≠ 0 := Gamma_ne_zero_of_re_pos (by simp [G1]; linarith)
  have hG1 : G1 ≠ 0 := fun h0 ↦ by have := congrArg re h0; simp [G1] at this; linarith
  have hG_succ : Gamma ((((m + 1 : ℕ) : ℝ) : ℂ) + 1 / 2) = G1 * G := by
    rw [show (((m + 1 : ℕ) : ℝ) : ℂ) + 1 / 2 = G1 + 1 by dsimp [G1, ν]; push_cast; ring,
      Gamma_add_one G1 hG1]
  have hd := (hasDerivAt_hankelAmplitude hν hx).deriv
  have hG_eq : Gamma ((ν : ℂ) + 1 / 2) = G := rfl; rw [hG_eq] at hd
  have hibp1 := integral_Ioi_hankelKernel_ibp (s := ν + 1 / 2) (by linarith) hx (ν - 1 / 2)
  have hibp2 := integral_Ioi_hankelKernel_ibp (s := ν + 3 / 2) (by linarith) hx (ν - 1 / 2)
  have hsh1 := hankelKernelInt_add_one (a := ν + 1 / 2) (by linarith) hx (ν - 1 / 2)
  have hsh2 := hankelKernelInt_add_one (a := ν + 1 / 2) (by linarith) hx (ν - 3 / 2)
  rw [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring, show ν - 1 / 2 - 1 = ν - 3 / 2 by ring] at hibp1
  rw [show ν + 3 / 2 - 1 = ν + 1 / 2 by ring, show ν - 1 / 2 - 1 = ν - 3 / 2 by ring] at hibp2
  rw [show ν - 1 / 2 + 1 = ν + 1 / 2 by ring, show ν + 1 / 2 + 1 = ν + 3 / 2 by ring] at hsh1
  rw [show ν - 3 / 2 + 1 = ν - 1 / 2 by ring, show ν + 1 / 2 + 1 = ν + 3 / 2 by ring] at hsh2
  rw [hd, hankelAmplitude_eq_hankelKernelInt ((m + 1 : ℕ) : ℝ) x,
    hankelAmplitude_eq_hankelKernelInt ν x,
    show ((m + 1 : ℕ) : ℝ) - 1 / 2 = ν + 1 / 2 by dsimp [ν]; push_cast; ring, hG_succ]
  set K0 := hankelKernelInt (ν - 1 / 2) (ν - 1 / 2) x
  set K1 := hankelKernelInt (ν + 1 / 2) (ν - 1 / 2) x
  set K2 := hankelKernelInt (ν + 3 / 2) (ν - 1 / 2) x
  set K3 := hankelKernelInt (ν + 1 / 2) (ν - 3 / 2) x
  have hstep1 : K1 = G1 * K0 + ((ν : ℂ) - 1 / 2) * (I / (2 * (x : ℂ))) * K3 := by
    dsimp [G1]; push_cast at hibp1; linear_combination -hibp1
  have hstep2 : K2 = 2 * G1 * K1 - ((ν : ℂ) - 1 / 2) * K3 := by
    dsimp [G1]; push_cast at hibp2 hsh2; linear_combination -hibp2 - ((ν : ℂ) - 1 / 2) * hsh2
  rw [hsh1, hstep2, hstep1]; change (G1 * G)⁻¹ * _ = (1 + I * G1 / (x : ℂ)) * (G⁻¹ * K0) - _
  push_cast; field_simp [hGne, hG1, hxC]; ring_nf

/-! ### Section 2: Exact Watson Representation of `Complex.hankelH1Int` -/

private def watsonHankel (m : ℕ) (x : ℝ) : ℂ := (Real.sqrt (2 / (Real.pi * x)) : ℂ) *
  exp (I * ((x - (m : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ)) * hankelAmplitude (m : ℝ) x

private lemma hasDerivAt_sqrt_two_div_pi_mul {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ (Real.sqrt (2 / (Real.pi * y)) : ℂ))
      (-(1 / (2 * (x : ℂ))) * (Real.sqrt (2 / (Real.pi * x)) : ℂ)) x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  refine (((((Real.hasDerivAt_sqrt hx.ne').inv hs.ne').const_mul
    (Real.sqrt (2 / Real.pi))).ofReal_comp).congr_of_eventuallyEq (by
    filter_upwards [eventually_gt_nhds hx] with y _
    dsimp only [Function.comp_apply, Pi.inv_apply]
    rw [show 2 / (Real.pi * y) = (2 / Real.pi) * y⁻¹ by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_inv, ofReal_mul])).congr_deriv ?_
  rw [show 2 / (Real.pi * x) = (2 / Real.pi) * x⁻¹ by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_inv]
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  push_cast; field_simp [ofReal_ne_zero.mpr hs.ne', ofReal_ne_zero.mpr hx.ne']
  rw [← ofReal_pow, hsq]

private lemma watsonHankel_zero_ode {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ 2 * deriv (deriv (watsonHankel 0)) x + (x : ℂ) * deriv (watsonHankel 0) x +
      ((1 ^ 2 * x ^ 2 - ((0 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * watsonHankel 0 x = 0 := by
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  let P : ℝ → ℂ := fun y ↦
    (Real.sqrt (2 / (Real.pi * y)) : ℂ) * exp (I * ((y - Real.pi / 4 : ℝ) : ℂ))
  have hP_deriv : ∀ {y : ℝ}, 0 < y → HasDerivAt P ((I - 1 / (2 * (y : ℂ))) * P y) y :=
    fun {y} hy ↦ by
      have h2 : HasDerivAt (fun t : ℝ ↦ exp (I * ((t - Real.pi / 4 : ℝ) : ℂ)))
          (I * exp (I * ((y - Real.pi / 4 : ℝ) : ℂ))) y :=
        (((((hasDerivAt_id' y).sub_const (Real.pi / 4)).ofReal_comp).const_mul I).cexp).congr_deriv
          (by push_cast; ring)
      exact ((hasDerivAt_sqrt_two_div_pi_mul hy).mul h2).congr_deriv (by dsimp only [P]; ring)
  have hP_deriv2 : HasDerivAt (fun y : ℝ ↦ (I - 1 / (2 * (y : ℂ))) * P y)
      ((-1 - I / (x : ℂ) + 3 / (4 * (x : ℂ) ^ 2)) * P x) x := by
    have hinv : HasDerivAt (fun y : ℝ ↦ I - 1 / (2 * (y : ℂ))) (1 / (2 * (x : ℂ) ^ 2)) x := by
      refine ((((hasDerivAt_id' x).ofReal_comp.const_mul (2 : ℂ)).inv
        (mul_ne_zero two_ne_zero hxC)).const_sub I).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [one_div]) |>.congr_deriv ?_
      simp only [ofReal_one]; field_simp [hxC]
    refine (hinv.mul (hP_deriv hx)).congr_deriv ?_
    rw [show 1 / (2 * (x : ℂ) ^ 2) * P x + (I - 1 / (2 * (x : ℂ))) *
        ((I - 1 / (2 * (x : ℂ))) * P x) =
      (1 / (2 * (x : ℂ) ^ 2) + (I - 1 / (2 * (x : ℂ))) ^ 2) * P x by ring, sub_sq, I_sq]
    field_simp [hxC]; ring
  let A₀ : ℝ → ℂ := hankelAmplitude 0; let c₀ : ℂ := (Gamma (1 / 2 : ℂ))⁻¹
  let A₀' : ℝ → ℂ := fun y ↦ c₀ * (I / (4 * (y : ℂ) ^ 2)) * hankelKernelInt (1 / 2) (-3 / 2) y
  have hA₀_deriv : ∀ {y : ℝ}, 0 < y → HasDerivAt A₀ (A₀' y) y := fun {y} hy ↦ by
    refine (hasDerivAt_hankelAmplitude (ν := 0) (by norm_num) hy).congr_deriv ?_
    dsimp only [A₀', c₀]
    rw [ofReal_zero, zero_add, show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num,
      show (0 : ℝ) + 1 / 2 = 1 / 2 by norm_num, show (0 : ℝ) - 3 / 2 = -3 / 2 by norm_num]
    push_cast; ring
  have hA₀_deriv2 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2 * A₀' y)
      (c₀ * (-(3 : ℂ) / (16 * (x : ℂ) ^ 2)) * hankelKernelInt (3 / 2) (-5 / 2) x) x := by
    refine ((hasDerivAt_hankelKernelInt (a := 1 / 2) (by norm_num) (-3 / 2) hx).const_mul
      (c₀ * (I / 4))).congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds hx] with y hy
      dsimp only [A₀']; field_simp [ofReal_ne_zero.mpr hy.ne']) |>.congr_deriv ?_
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, show (-3 / 2 : ℝ) - 1 = -5 / 2 by norm_num]
    push_cast; ring_nf; rw [I_sq]; ring
  have hA₀'_deriv : HasDerivAt A₀' (-2 / (x : ℂ) * A₀' x + c₀ * (-(3 : ℂ) / (16 * (x : ℂ) ^ 4)) *
      hankelKernelInt (3 / 2) (-5 / 2) x) x := by
    have hinv : HasDerivAt (fun y : ℝ ↦ ((y : ℂ) ^ 2)⁻¹) (-2 / (x : ℂ) ^ 3) x := by
      refine ((((hasDerivAt_id' x).ofReal_comp.pow 2).inv (pow_ne_zero 2 hxC))).congr_deriv ?_
      dsimp only [Pi.pow_apply]; simp only [ofReal_one]; field_simp [hxC]; ring
    refine ((hinv.mul hA₀_deriv2).congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds hx] with y hy
      dsimp only [Pi.mul_apply]; field_simp [ofReal_ne_zero.mpr hy.ne'])).congr_deriv ?_
    field_simp [hxC]
  have hevA : deriv A₀ =ᶠ[𝓝 x] A₀' := by
    filter_upwards [eventually_gt_nhds hx] with y hy using (hA₀_deriv hy).deriv
  have hA₀_ode : (x : ℂ) ^ 2 * deriv (deriv A₀) x + 2 * I * (x : ℂ) ^ 2 * deriv A₀ x +
      (1 / 4 : ℂ) * A₀ x = 0 := by
    rw [(hA₀'_deriv.congr_of_eventuallyEq hevA).deriv, (hA₀_deriv hx).deriv]
    have hibp := integral_Ioi_hankelKernel_ibp (s := 1 / 2) (by norm_num) hx (-3 / 2)
    have hsh1 := hankelKernelInt_add_one (a := -(1 / 2)) (by norm_num) hx (-3 / 2)
    have hsh2 := hankelKernelInt_add_one (a := 1 / 2) (by norm_num) hx (-5 / 2)
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
      show (-3 / 2 : ℝ) - 1 = -5 / 2 by norm_num] at hibp
    rw [show (-3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num,
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hsh1
    rw [show (-5 / 2 : ℝ) + 1 = -3 / 2 by norm_num,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hsh2
    set K00 := hankelKernelInt (-(1 / 2)) (-(1 / 2)) x
    set K13 := hankelKernelInt (1 / 2) (-3 / 2) x; set K35 := hankelKernelInt (3 / 2) (-5 / 2) x
    have hA₀'_x : A₀' x = c₀ * (I / (4 * (x : ℂ) ^ 2)) * K13 := rfl
    have hcomb : (1 / 4 : ℂ) * K00 + (-1 / 2 - I / (2 * (x : ℂ))) * K13 -
        (3 / (16 * (x : ℂ) ^ 2)) * K35 = 0 := by
      push_cast at hibp hsh1 hsh2; have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
      linear_combination (1 / 2 : ℂ) * hibp + (1 / 4 : ℂ) * hsh1 -
        (3 / 4 : ℂ) * (I / (2 * (x : ℂ))) * hsh2 - (3 / (16 * (x : ℂ) ^ 2)) * K35 * hI2
    have hA₀_eq : A₀ x = c₀ * K00 := by
      simpa [A₀, c₀, K00, show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num] using
        hankelAmplitude_eq_hankelKernelInt 0 x
    rw [hA₀_eq, hA₀'_x]
    have hval : (x : ℂ) ^ 2 * (-2 / (x : ℂ) * (c₀ * (I / (4 * (x : ℂ) ^ 2)) * K13) +
        c₀ * (-(3 : ℂ) / (16 * (x : ℂ) ^ 4)) * K35) +
        2 * I * (x : ℂ) ^ 2 * (c₀ * (I / (4 * (x : ℂ) ^ 2)) * K13) + (1 / 4 : ℂ) * (c₀ * K00) =
        c₀ * ((1 / 4 : ℂ) * K00 + (-1 / 2 - I / (2 * (x : ℂ))) * K13 -
          (3 / (16 * (x : ℂ) ^ 2)) * K35) := by field_simp [hxC]; ring_nf; rw [I_sq]; ring
    rw [hval, hcomb, mul_zero]
  have hW_eq : watsonHankel 0 = fun y ↦ P y * A₀ y := by ext y; simp [watsonHankel, P, A₀]
  have hW_deriv : ∀ {y : ℝ}, 0 < y →
      HasDerivAt (watsonHankel 0) (((I - 1 / (2 * (y : ℂ))) * P y) * A₀ y + P y * A₀' y) y :=
    fun {y} hy ↦ by rw [hW_eq]; exact (hP_deriv hy).mul (hA₀_deriv hy)
  have hevW : deriv (watsonHankel 0) =ᶠ[𝓝 x]
      fun y ↦ ((I - 1 / (2 * (y : ℂ))) * P y) * A₀ y + P y * A₀' y := by
    filter_upwards [eventually_gt_nhds hx] with y hy using (hW_deriv hy).deriv
  have hW_deriv2 : HasDerivAt (deriv (watsonHankel 0))
      (((-1 - I / (x : ℂ) + 3 / (4 * (x : ℂ) ^ 2)) * P x) * A₀ x +
        ((I - 1 / (2 * (x : ℂ))) * P x) * deriv A₀ x +
        (((I - 1 / (2 * (x : ℂ))) * P x) * deriv A₀ x + P x * deriv (deriv A₀) x)) x := by
    refine (((hP_deriv2.mul (hA₀_deriv hx)).add
      ((hP_deriv hx).mul hA₀'_deriv)).congr_of_eventuallyEq hevW).congr_deriv ?_
    rw [(hA₀_deriv hx).deriv, (hA₀'_deriv.congr_of_eventuallyEq hevA).deriv]
  rw [hW_deriv2.deriv, (hW_deriv hx).deriv, ← (hA₀_deriv hx).deriv, hW_eq]
  have hsplit : (x : ℂ) ^ 2 * (((-1 - I / (x : ℂ) + 3 / (4 * (x : ℂ) ^ 2)) * P x) * A₀ x +
      ((I - 1 / (2 * (x : ℂ))) * P x) * deriv A₀ x +
      (((I - 1 / (2 * (x : ℂ))) * P x) * deriv A₀ x + P x * deriv (deriv A₀) x)) +
      (x : ℂ) * (((I - 1 / (2 * (x : ℂ))) * P x) * A₀ x + P x * deriv A₀ x) +
      ((1 ^ 2 * x ^ 2 - ((0 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * (P x * A₀ x) = P x * ((x : ℂ) ^ 2 *
        deriv (deriv A₀) x + 2 * I * (x : ℂ) ^ 2 * deriv A₀ x + (1 / 4 : ℂ) * A₀ x) := by
    push_cast; field_simp [hxC]; ring
  rw [hsplit, hA₀_ode, mul_zero]

private lemma contDiffOn_watsonHankel_zero : ContDiffOn ℝ 2 (watsonHankel 0) (Ioi 0) := by
  have hle : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hsq : ContDiffOn ℝ 2 (fun y : ℝ ↦ (Real.sqrt (2 / (Real.pi * y)) : ℂ)) (Ioi 0) :=
    (ofRealCLM.contDiff.of_le hle).comp_contDiffOn <| ((contDiffOn_const.div
      (contDiffOn_const.mul contDiffOn_id) fun y (hy : 0 < y) ↦ mul_ne_zero Real.pi_ne_zero
      hy.ne').sqrt fun y (hy : 0 < y) ↦ (div_pos two_pos (mul_pos Real.pi_pos hy)).ne').of_le hle
  have hexp : ContDiff ℝ 2 (fun y : ℝ ↦ exp (I * ((y - Real.pi / 4 : ℝ) : ℂ))) :=
    ((contDiff_const.mul (ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const))).cexp).of_le hle
  exact ((hsq.mul hexp.contDiffOn).mul
    ((contDiffOn_hankelAmplitude (ν := 0) (by norm_num)).of_le hle)).congr fun y _ ↦ by
      simp [watsonHankel]

private lemma sqrt_two_div_pi_mul_eq {x : ℝ} (hx : 0 < x) :
    Real.sqrt (2 / (Real.pi * x)) = Real.sqrt (2 / Real.pi) * x ^ (-(1 / 2 : ℝ)) := by
  rw [show 2 / (Real.pi * x) = (2 / Real.pi) * x⁻¹ by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_inv, Real.sqrt_eq_rpow x, ← Real.rpow_neg hx.le]

private lemma norm_exp_I_real (r : ℝ) : ‖exp (I * (r : ℂ))‖ = 1 := by rw [norm_exp]; simp

private lemma norm_watson_sub_leading (m : ℕ) {x C : ℝ} (hx : 0 < x)
    (hA : ‖hankelAmplitude (m : ℝ) x - 1‖ ≤ C * x ^ (-(1 : ℝ))) :
    ‖(Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - (m : ℝ) * Real.pi / 2 -
        Real.pi / 4 : ℝ) : ℂ)) * hankelAmplitude (m : ℝ) x -
      (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - (m : ℝ) * Real.pi / 2 -
        Real.pi / 4 : ℝ) : ℂ))‖ ≤ Real.sqrt (2 / Real.pi) * C * x ^ (-(3 / 2 : ℝ)) := by
  rw [← mul_sub_one, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_exp_I_real, mul_one]
  calc Real.sqrt (2 / (Real.pi * x)) * ‖hankelAmplitude (m : ℝ) x - 1‖
      ≤ Real.sqrt (2 / (Real.pi * x)) * (C * x ^ (-(1 : ℝ))) := by gcongr
    _ = Real.sqrt (2 / Real.pi) * C * (x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 : ℝ))) := by
        rw [sqrt_two_div_pi_mul_eq hx]; ring
    _ = Real.sqrt (2 / Real.pi) * C * x ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hx]; congr 2; norm_num

/-- **Exact Watson representation of `Complex.hankelH1Int 0`** for `0 < x`. -/
theorem hankelH1Int_zero_eq_watson {x : ℝ} (hx : 0 < x) :
    hankelH1Int 0 x = (Real.sqrt (2 / (Real.pi * x)) : ℂ) *
      exp (I * ((x - Real.pi / 4 : ℝ) : ℂ)) * hankelAmplitude 0 x := by
  let D : ℝ → ℂ := fun y ↦ hankelH1Int 0 y - watsonHankel 0 y
  have hH_cd : ContDiffOn ℝ 2 (hankelH1Int 0) (Ioi 0) :=
    fun y (hy : 0 < y) ↦ ((contDiffAt_hankelH1Int 0 hy).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  have hD_cd : ContDiffOn ℝ 2 D (Ioi 0) := hH_cd.sub contDiffOn_watsonHankel_zero
  have hD_ode : ∀ r : ℝ, 0 < r → (r ^ 2 : ℂ) * deriv (deriv D) r + (r : ℂ) * deriv D r +
      ((1 ^ 2 * r ^ 2 - ((0 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * D r = 0 := fun r hr ↦ by
    have hW2 := contDiffOn_watsonHankel_zero.contDiffAt (isOpen_Ioi.mem_nhds hr)
    have hev_d : deriv D =ᶠ[𝓝 r] fun y ↦ deriv (hankelH1Int 0) y - deriv (watsonHankel 0) y := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with y hy
      exact deriv_fun_sub ((contDiffAt_hankelH1Int 0 hy).differentiableAt (by norm_num))
        ((contDiffOn_watsonHankel_zero.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt
          (by norm_num))
    have hdH2 : DifferentiableAt ℝ (deriv (hankelH1Int 0)) r := by
      have hev : deriv (hankelH1Int 0) =ᶠ[𝓝 r] fun y ↦ -hankelH1Int 1 y := by
        filter_upwards [eventually_gt_nhds hr] with y hy; simp [deriv_hankelH1Int 0 hy]
      exact ((contDiffAt_hankelH1Int 1 hr).differentiableAt (by norm_num)).neg.congr_of_eventuallyEq
        hev
    have hdW2 : DifferentiableAt ℝ (deriv (watsonHankel 0)) r :=
      ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.contDiffAt.comp r
        (hW2.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    rw [hev_d.deriv_eq, deriv_fun_sub hdH2 hdW2,
      deriv_fun_sub ((contDiffAt_hankelH1Int 0 hr).differentiableAt (by norm_num))
        (hW2.differentiableAt (by norm_num))]
    have hodeH := sq_mul_deriv_deriv_hankelH1Int_add 0 hr; have hodeW := watsonHankel_zero_ode hr
    dsimp only [D]; push_cast at hodeH hodeW ⊢; linear_combination hodeH - hodeW
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_norm_hankelH1Int_zero_sub_le
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_hankelAmplitude_sub_sum_le (ν := 0) (by norm_num) 1
  let C : ℝ := C₁ + Real.sqrt (2 / Real.pi) * C₂
  have hD_dec : Tendsto (fun r ↦ Real.sqrt r * ‖D r‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.const_mul C)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r (hr : 1 ≤ r)
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    have hW_sub : ‖watsonHankel 0 r -
        (Real.sqrt (2 / (Real.pi * r)) : ℂ) * exp (I * ((r - Real.pi / 4 : ℝ) : ℂ))‖ ≤
        Real.sqrt (2 / Real.pi) * C₂ * r ^ (-(3 / 2 : ℝ)) := by
      have hA : ‖hankelAmplitude ((0 : ℕ) : ℝ) r - 1‖ ≤ C₂ * r ^ (-(1 : ℝ)) := by
        simpa [Real.hankelCoeff_zero] using hbd₂ r hr
      simpa [watsonHankel] using norm_watson_sub_leading 0 hr0 hA
    have hD_le : ‖D r‖ ≤ C * r ^ (-(3 / 2 : ℝ)) :=
      (norm_sub_le_norm_sub_add_norm_sub _ ((Real.sqrt (2 / (Real.pi * r)) : ℂ) *
        exp (I * ((r - Real.pi / 4 : ℝ) : ℂ))) (watsonHankel 0 r)).trans
        (by rw [norm_sub_rev _ (watsonHankel 0 r)]; linarith [hbd₁ r hr])
    calc Real.sqrt r * ‖D r‖ ≤ Real.sqrt r * (C * r ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = C * r⁻¹ := by rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hr0,
          show (1 / 2 : ℝ) + -(3 / 2) = -1 by norm_num, Real.rpow_neg_one]
  simpa [watsonHankel, D] using sub_eq_zero.mp
    (Elasticity.besselODE_eq_zero_of_sqrt_tendsto_zero (k := 1) (R₀ := 0) (n := 0)
      (y := D) one_pos le_rfl hD_cd hD_ode hD_dec x hx)

private lemma deriv_watsonHankel (m : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (watsonHankel m) x =
      -watsonHankel (m + 1) x + ((m : ℂ) / (x : ℂ)) * watsonHankel m x := by
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h2 : HasDerivAt (fun y : ℝ ↦ exp (I * ((y - (m : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ)))
      (I * exp (I * ((x - (m : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ))) x :=
    (((((hasDerivAt_id' x).sub_const ((m : ℝ) * Real.pi / 2)).sub_const
      (Real.pi / 4)).ofReal_comp).const_mul I).cexp.congr_deriv (by push_cast; ring)
  have h3 : HasDerivAt (hankelAmplitude (m : ℝ)) (deriv (hankelAmplitude (m : ℝ)) x) x :=
    ((contDiffOn_hankelAmplitude (by linarith [m.cast_nonneg (α := ℝ)] : -1 / 2 < (m : ℝ))
      ).contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by norm_num) |>.hasDerivAt
  have hd : deriv (watsonHankel m) x = (Real.sqrt (2 / (Real.pi * x)) : ℂ) *
      exp (I * ((x - (m : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ)) *
      ((I - 1 / (2 * (x : ℂ))) * hankelAmplitude (m : ℝ) x +
        deriv (hankelAmplitude (m : ℝ)) x) := by
    have hd0 := (((hasDerivAt_sqrt_two_div_pi_mul hx).mul h2).mul h3).deriv
    change deriv (watsonHankel m) x = _ at hd0; rw [hd0]; dsimp only [Pi.mul_apply]; ring
  have hexp_succ : exp (I * ((x - ((m + 1 : ℕ) : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ)) =
      (-I) * exp (I * ((x - (m : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ)) := by
    rw [show I * ((x - ((m + 1 : ℕ) : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ) =
        -((Real.pi / 2 : ℂ) * I) + I * ((x - (m : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ) by
      push_cast; ring, exp_add, exp_neg, exp_pi_div_two_mul_I, inv_I]
  have halg : (I - 1 / (2 * (x : ℂ))) * hankelAmplitude (m : ℝ) x +
      deriv (hankelAmplitude (m : ℝ)) x = I * ((1 + I * ((m : ℂ) + 1 / 2) / (x : ℂ)) *
        hankelAmplitude (m : ℝ) x - I * deriv (hankelAmplitude (m : ℝ)) x) +
      ((m : ℂ) / (x : ℂ)) * hankelAmplitude (m : ℝ) x := by
    field_simp [hxC]; ring_nf; rw [I_sq]; ring
  rw [hd]; dsimp only [watsonHankel]; rw [hexp_succ, hankelAmplitude_natCast_succ m hx, halg]; ring

/-- **Exact Watson representation of `Complex.hankelH1Int m`** for every natural order `m : ℕ`
and `0 < x`. -/
theorem hankelH1Int_natCast_eq_watson (m : ℕ) {x : ℝ} (hx : 0 < x) :
    hankelH1Int (m : ℤ) x = (Real.sqrt (2 / (Real.pi * x)) : ℂ) *
      exp (I * ((x - (m : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ)) *
      hankelAmplitude (m : ℝ) x := by
  have hmain : ∀ k : ℕ, ∀ {y : ℝ}, 0 < y → hankelH1Int (k : ℤ) y = watsonHankel k y := by
    intro k; induction k with
    | zero => intro y hy; simpa [watsonHankel] using hankelH1Int_zero_eq_watson hy
    | succ k ih =>
      intro y hy
      have hev : hankelH1Int (k : ℤ) =ᶠ[𝓝 y] watsonHankel k := by
        filter_upwards [eventually_gt_nhds hy] with z hz using ih hz
      have hd_eq : deriv (hankelH1Int (k : ℤ)) y = deriv (watsonHankel k) y := hev.deriv_eq
      rw [deriv_hankelH1Int (k : ℤ) hy, deriv_watsonHankel k hy, ih hy,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, Int.cast_natCast] at hd_eq
      linear_combination -hd_eq
  exact hmain m hx

/-! ### Section 3: All-Integer-Order `O(x^{-(3/2)})` Large-Argument Asymptotics -/

/-- **All-integer-order `O(x^{-(3/2)})` asymptotic of `Complex.hankelH1Int`**: for every `n : ℤ`,
there exists `C ≥ 0` such that
`‖H_n^{(1)}(x) - √(2 / (π x)) exp (i (x - n π / 2 - π / 4))‖ ≤ C * x^{-(3/2)}` for `1 ≤ x`. -/
theorem exists_norm_hankelH1Int_sub_le (n : ℤ) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x → ‖hankelH1Int n x - (Real.sqrt (2 / (Real.pi * x)) : ℂ) *
        exp (I * ((x - (n : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ))‖ ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  have hnat : ∀ m : ℕ, ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x → ‖hankelH1Int (m : ℤ) x -
      (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - (m : ℝ) * Real.pi / 2 -
        Real.pi / 4 : ℝ) : ℂ))‖ ≤ C * x ^ (-(3 / 2 : ℝ)) := fun m ↦ by
    obtain ⟨C, hC, hbd⟩ := exists_hankelAmplitude_sub_sum_le (ν := (m : ℝ))
      (by linarith [m.cast_nonneg (α := ℝ)]) 1
    refine ⟨Real.sqrt (2 / Real.pi) * C, by positivity, fun x hx ↦ ?_⟩
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rw [hankelH1Int_natCast_eq_watson m hx0]
    exact norm_watson_sub_leading m hx0 (by simpa [Real.hankelCoeff_zero] using hbd x hx)
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact hnat m
  · obtain ⟨C, hC, hbd⟩ := hnat m; refine ⟨C, hC, fun x hx ↦ ?_⟩
    have hexp : exp (I * ((x - ((-(m : ℤ) : ℤ) : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ)) =
        (-1 : ℂ) ^ (m : ℤ) * exp (I * ((x - (m : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ)) := by
      rw [show I * ((x - ((-(m : ℤ) : ℤ) : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ) =
          (m : ℕ) * (Real.pi * I) + I * ((x - (m : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ) by
        push_cast; ring, exp_add, exp_natCast_mul, exp_pi_mul_I, zpow_natCast]
    rw [hankelH1Int_neg_int, hexp, show (Real.sqrt (2 / (Real.pi * x)) : ℂ) *
        ((-1 : ℂ) ^ (m : ℤ) * exp (I * ((x - (m : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ))) =
        (-1 : ℂ) ^ (m : ℤ) * ((Real.sqrt (2 / (Real.pi * x)) : ℂ) *
          exp (I * ((x - (m : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ))) by ring,
      ← mul_sub, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    exact hbd x hx

/-- **All-integer-order `O(x^{-(3/2)})` asymptotic of `Complex.hankelH2Int`**: for every `n : ℤ`,
there exists `C ≥ 0` such that
`‖H_n^{(2)}(x) - √(2 / (π x)) exp (-i (x - n π / 2 - π / 4))‖ ≤ C * x^{-(3/2)}` for `1 ≤ x`. -/
theorem exists_norm_hankelH2Int_sub_le (n : ℤ) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x → ‖hankelH2Int n x - (Real.sqrt (2 / (Real.pi * x)) : ℂ) *
        exp (-I * ((x - (n : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ))‖ ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_hankelH1Int_sub_le n; refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [show hankelH2Int n x - (Real.sqrt (2 / (Real.pi * x)) : ℂ) *
      exp (-I * ((x - (n : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ)) =
      star (hankelH1Int n x - (Real.sqrt (2 / (Real.pi * x)) : ℂ) *
        exp (I * ((x - (n : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ))) by
    rw [star_sub, star_mul, star_hankelH1Int, mul_comm (star (exp _)), Complex.star_def,
      Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      neg_mul], norm_star]
  exact hbd x hx

/-- **Exponentially scaled integer-order `O(x^{-(3/2)})` asymptotic**: for every `n : ℤ`,
there exists `C ≥ 0` such that
`‖exp (-i x) H_n^{(1)}(x) - √(2 / (π x)) exp (-i (n π / 2 + π / 4))‖ ≤ C * x^{-(3/2)}`
for all `1 ≤ x`. -/
theorem exists_norm_exp_neg_I_mul_hankelH1Int_sub_le (n : ℤ) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x → ‖exp (-I * (x : ℂ)) * hankelH1Int n x -
        (Real.sqrt (2 / (Real.pi * x)) : ℂ) *
          exp (-I * (((n : ℝ) * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ))‖ ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_hankelH1Int_sub_le n; refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hexp_split : exp (-I * (((n : ℝ) * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ)) =
      exp (-I * (x : ℂ)) * exp (I * ((x - (n : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ)) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have hexp_norm : ‖exp (-I * (x : ℂ))‖ = 1 := by rw [norm_exp]; simp
  rw [hexp_split, mul_left_comm (Real.sqrt _ : ℂ), ← mul_sub, norm_mul, hexp_norm, one_mul]
  exact hbd x hx

/-- **All-integer-order `O(x^{-(3/2)})` asymptotic of `Complex.hankelH1 (n : ℂ) (x : ℂ)`**:
for every `n : ℤ`, there exists `C ≥ 0` such that
`‖H_n^{(1)}(x) - √(2 / (π x)) exp (i (x - n π / 2 - π / 4))‖ ≤ C * x^{-(3/2)}` for `1 ≤ x`. -/
theorem exists_norm_hankelH1_intCast_sub_le (n : ℤ) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x → ‖hankelH1 (n : ℂ) (x : ℂ) - (Real.sqrt (2 / (Real.pi * x)) : ℂ) *
        exp (I * ((x - (n : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ))‖ ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_hankelH1Int_sub_le n; refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [hankelH1_intCast_ofReal n (lt_of_lt_of_le zero_lt_one hx)]; exact hbd x hx

/-! ### Section 4: Uniform-in-`(m, x)` Factorial-Decay Bounds for `x ≥ x₀ > 0` -/

private lemma gamma_nat_add_half_ge (m : ℕ) :
    (m.factorial : ℝ) / 2 ^ m ≤ Real.Gamma ((m : ℝ) + 1 / 2) := by
  induction m with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.cast_zero, zero_add,
      Real.Gamma_one_half_eq]
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  | succ m ih =>
    have hm : 0 < (m : ℝ) + 1 / 2 := by linarith [m.cast_nonneg (α := ℝ)]
    have hhalf : ((m : ℝ) + 1) / 2 ≤ (m : ℝ) + 1 / 2 := by linarith [m.cast_nonneg (α := ℝ)]
    rw [Nat.cast_succ, add_right_comm, Real.Gamma_add_one hm.ne', Nat.factorial_succ,
      Nat.cast_mul, pow_succ']
    calc (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) / (2 * 2 ^ m)
        = (((m : ℝ) + 1) / 2) * ((m.factorial : ℝ) / 2 ^ m) := by push_cast; ring
      _ ≤ ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) :=
          mul_le_mul hhalf ih (by positivity) hm.le

private lemma factorial_two_mul_le (m : ℕ) :
    ((2 * m).factorial : ℝ) ≤ 4 ^ m * (m.factorial : ℝ) ^ 2 := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m zero_lt_two)
  rw [show 2 * m - m = m by omega] at hfac
  have hch : (2 * m).choose m ≤ 2 ^ (2 * m) := by
    rw [← Nat.sum_range_choose (2 * m)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hchR : ((2 * m).choose m : ℝ) ≤ 4 ^ m := by
    simpa [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] using (Nat.cast_le (α := ℝ)).mpr hch
  rw [show ((2 * m).factorial : ℝ) = ((2 * m).choose m : ℝ) * (m.factorial : ℝ) ^ 2 from
    by exact_mod_cast hfac.symm.trans (by ring)]
  exact mul_le_mul_of_nonneg_right hchR (by positivity)

private lemma one_add_rpow_le_two_pow {y r : ℝ} {m : ℕ} (hy : 0 ≤ y) (hr0 : 0 ≤ r)
    (hrm : r ≤ m) : (1 + y) ^ r ≤ (2 : ℝ) ^ m * (1 + y ^ r) := by
  have h2m : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast (2 : ℝ) m]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hrm
  rcases le_or_gt y 1 with hy1 | hy1
  · exact (Real.rpow_le_rpow (by linarith) (by linarith) hr0).trans
      (h2m.trans (le_mul_of_one_le_right (by positivity) (by linarith [Real.rpow_nonneg hy r])))
  · refine (Real.rpow_le_rpow (by linarith) (by linarith : 1 + y ≤ 2 * y) hr0).trans ?_
    rw [Real.mul_rpow zero_le_two hy]
    exact (mul_le_mul_of_nonneg_right h2m (Real.rpow_nonneg hy r)).trans (by gcongr; linarith)

private lemma exists_norm_hankelAmplitude_le_factorial {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C ≥ 0, ∃ B ≥ 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, x₀ ≤ x →
      ‖hankelAmplitude (m : ℝ) x‖ ≤ C * B ^ m * (m.factorial : ℝ) := by
  let R : ℝ := max 1 (4 / x₀)
  refine ⟨1 + Real.sqrt (2 * x₀), by positivity, 2 * R, by positivity, fun m hm x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx; set r : ℝ := (m : ℝ) - 1 / 2
  have hrC : (((m : ℝ) : ℂ) - 1 / 2) = (r : ℂ) := by dsimp [r]; push_cast; ring
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm]
  have hrm : r ≤ m := by dsimp [r]; linarith
  have hr2 : r + r = ((2 * m - 1 : ℕ) : ℝ) := by
    dsimp [r]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hG_real : Gamma (((m : ℝ) : ℂ) + 1 / 2) = (Real.Gamma ((m : ℝ) + 1 / 2) : ℂ) := by
    rw [show ((m : ℝ) : ℂ) + 1 / 2 = (((m : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
  have hG_pos : 0 < Real.Gamma ((m : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hint_A := hankelAmplitudeIntegrable_of_pos (ν := (m : ℝ)) (by linarith) hx_pos
  rw [hankelAmplitudeIntegrable_def] at hint_A
  have hI1 := integrableOn_exp_neg_mul_rpow_Ioi (s := r) (by linarith)
  have hI2 := integrableOn_exp_neg_mul_rpow_Ioi (s := ((2 * m - 1 : ℕ) : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m - 1)])
  have hdom : IntegrableOn (fun u : ℝ ↦ (2 : ℝ) ^ m * (Real.exp (-u) * u ^ r +
      (2 * x₀) ^ (-r) * (Real.exp (-u) * u ^ (((2 * m - 1 : ℕ) : ℝ))))) (Ioi 0) :=
    (hI1.add (hI2.const_mul _)).const_mul _
  have hpt : ∀ u ∈ Ioi (0 : ℝ), ‖(Real.exp (-u) : ℂ) * ((u : ℂ) ^ (((m : ℝ) : ℂ) - 1 / 2)) *
      (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (((m : ℝ) : ℂ) - 1 / 2)‖ ≤ (2 : ℝ) ^ m *
      (Real.exp (-u) * u ^ r + (2 * x₀) ^ (-r) * (Real.exp (-u) * u ^ (((2 * m - 1 : ℕ) : ℝ)))) :=
    fun u (hu : 0 < u) ↦ by
      have hnorm_w : ‖1 + I * (u : ℂ) / (2 * (x : ℂ))‖ ≤ 1 + u / (2 * x₀) := by
        calc ‖1 + I * (u : ℂ) / (2 * (x : ℂ))‖ ≤ ‖(1 : ℂ)‖ + ‖I * (u : ℂ) / (2 * (x : ℂ))‖ :=
              norm_add_le _ _
          _ = 1 + u / (2 * x) := by rw [norm_one, norm_div, norm_mul, norm_I, one_mul, norm_mul,
              Complex.norm_ofNat, norm_real, norm_real, Real.norm_of_nonneg hu.le,
              Real.norm_of_nonneg hx_pos.le]
          _ ≤ 1 + u / (2 * x₀) := by gcongr
      have hcp : ‖(1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (r : ℂ)‖ ≤
          (2 : ℝ) ^ m * (1 + (u / (2 * x₀)) ^ r) := by
        rw [norm_cpow_of_ne_zero (one_add_I_mul_div_ne_zero x u)]
        simp only [ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]
        exact (Real.rpow_le_rpow (norm_nonneg _) hnorm_w hr0).trans
          (one_add_rpow_le_two_pow (by positivity) hr0 hrm)
      have hpow2 : u ^ r * (u / (2 * x₀)) ^ r =
          (2 * x₀) ^ (-r) * u ^ (((2 * m - 1 : ℕ) : ℝ)) := by
        rw [Real.div_rpow hu.le (by positivity), mul_div_assoc', ← Real.rpow_add hu, hr2,
          Real.rpow_neg (by positivity), div_eq_mul_inv]; ring
      rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hrC,
        ← ofReal_cpow hu.le, norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu _)]
      calc Real.exp (-u) * u ^ r * ‖(1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (r : ℂ)‖
          ≤ Real.exp (-u) * u ^ r * ((2 : ℝ) ^ m * (1 + (u / (2 * x₀)) ^ r)) := by gcongr
        _ = (2 : ℝ) ^ m * (Real.exp (-u) * u ^ r +
            Real.exp (-u) * (u ^ r * (u / (2 * x₀)) ^ r)) := by ring
        _ = _ := by rw [hpow2]; ring
  have hI1_val : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ r = Real.Gamma ((m : ℝ) + 1 / 2) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp [r]; congr 2; ring
  have hI2_val : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (((2 * m - 1 : ℕ) : ℝ)) =
      ((2 * m - 1).factorial : ℝ) := by
    simpa [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] using
      (Real.Gamma_eq_integral (s := ((2 * m - 1 : ℕ) : ℝ) + 1) (by positivity)).symm
  have hfac_mono : ((2 * m - 1).factorial : ℝ) ≤ ((2 * m).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.sub_le (2 * m) 1))
  have hint_le : ‖∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ (((m : ℝ) : ℂ) - 1 / 2)) *
        (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (((m : ℝ) : ℂ) - 1 / 2)‖ ≤
      (2 : ℝ) ^ m * (Real.Gamma ((m : ℝ) + 1 / 2) + (2 * x₀) ^ (-r) * ((2 * m).factorial : ℝ)) := by
    have h1 := (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hint_A.norm hdom measurableSet_Ioi hpt)
    rw [integral_const_mul, integral_add hI1 (hI2.const_mul _), integral_const_mul,
      hI1_val, hI2_val] at h1; exact h1.trans (by gcongr)
  have hfac_div : ((2 * m).factorial : ℝ) / Real.Gamma ((m : ℝ) + 1 / 2) ≤
      8 ^ m * (m.factorial : ℝ) := by
    rw [div_le_iff₀ hG_pos]
    calc ((2 * m).factorial : ℝ) ≤ 4 ^ m * (m.factorial : ℝ) ^ 2 := factorial_two_mul_le m
      _ = 8 ^ m * (m.factorial : ℝ) * ((m.factorial : ℝ) / 2 ^ m) := by
          rw [show (8 : ℝ) ^ m = 4 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
          field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]
      _ ≤ 8 ^ m * (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + 1 / 2) := by
          gcongr; exact gamma_nat_add_half_ge m
  have hx₀_pow : (2 * x₀) ^ (-r) = Real.sqrt (2 * x₀) * (1 / (2 * x₀)) ^ m := by
    rw [show -r = (1 / 2 : ℝ) + -((m : ℕ) : ℝ) by dsimp [r]; ring,
      Real.rpow_add (by positivity), ← Real.sqrt_eq_rpow, Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← inv_pow, one_div]
  have h1_le : (1 : ℝ) ≤ R ^ m * (m.factorial : ℝ) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_max_left _ _)) (Nat.one_le_cast.mpr m.factorial_pos)
  have h4_le : (4 / x₀) ^ m ≤ R ^ m := pow_le_pow_left₀ (by positivity) (le_max_right _ _) m
  rw [hankelAmplitude_def, norm_mul, norm_inv, hG_real, norm_real, Real.norm_of_nonneg hG_pos.le]
  calc (Real.Gamma ((m : ℝ) + 1 / 2))⁻¹ * ‖∫ u in Ioi (0 : ℝ), _‖
      ≤ (Real.Gamma ((m : ℝ) + 1 / 2))⁻¹ * ((2 : ℝ) ^ m * (Real.Gamma ((m : ℝ) + 1 / 2) +
          (2 * x₀) ^ (-r) * ((2 * m).factorial : ℝ))) := by gcongr
    _ = (2 : ℝ) ^ m * (1 + (2 * x₀) ^ (-r) *
          (((2 * m).factorial : ℝ) / Real.Gamma ((m : ℝ) + 1 / 2))) := by field_simp [hG_pos.ne']
    _ ≤ (2 : ℝ) ^ m * (1 + (Real.sqrt (2 * x₀) * (1 / (2 * x₀)) ^ m) *
          (8 ^ m * (m.factorial : ℝ))) := by rw [← hx₀_pow]; gcongr
    _ = (2 : ℝ) ^ m * (1 + Real.sqrt (2 * x₀) * ((4 / x₀) ^ m * (m.factorial : ℝ))) := by
        rw [mul_assoc (Real.sqrt (2 * x₀)), ← mul_assoc ((1 / (2 * x₀)) ^ m),
          show (1 / (2 * x₀)) ^ m * 8 ^ m = (4 / x₀) ^ m by
            rw [← mul_pow]; congr 1; field_simp [hx₀.ne']; norm_num]
    _ ≤ (2 : ℝ) ^ m * (R ^ m * (m.factorial : ℝ) +
          Real.sqrt (2 * x₀) * (R ^ m * (m.factorial : ℝ))) := by gcongr
    _ = (1 + Real.sqrt (2 * x₀)) * (2 * R) ^ m * (m.factorial : ℝ) := by rw [mul_pow]; ring

private lemma exists_norm_hankelH1Int_le_factorial {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C ≥ 0, ∃ B ≥ 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, x₀ ≤ x →
      ‖hankelH1Int (m : ℤ) x‖ ≤ C * B ^ m * (m.factorial : ℝ) := by
  obtain ⟨C₁, hC₁, B₁, hB₁, hbd⟩ := exists_norm_hankelAmplitude_le_factorial hx₀
  refine ⟨Real.sqrt (2 / (Real.pi * x₀)) * C₁, by positivity, B₁, hB₁, fun m hm x hx ↦ ?_⟩
  have hsq : Real.sqrt (2 / (Real.pi * x)) ≤ Real.sqrt (2 / (Real.pi * x₀)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_two (by positivity) (by gcongr))
  rw [hankelH1Int_natCast_eq_watson m (lt_of_lt_of_le hx₀ hx), norm_mul, norm_mul, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_exp_I_real, mul_one]
  exact (mul_le_mul hsq (hbd m hm x hx) (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)

private lemma exists_norm_deriv_hankelH1Int_le_factorial {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C ≥ 0, ∃ B ≥ 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, x₀ ≤ x →
      ‖deriv (hankelH1Int (m : ℤ)) x‖ ≤ C * B ^ m * (m.factorial : ℝ) := by
  obtain ⟨C₀, hC₀, B₀, hB₀, hbd⟩ := exists_norm_hankelH1Int_le_factorial hx₀
  refine ⟨C₀ * B₀ + C₀ / x₀, by positivity, 2 * B₀, by positivity, fun m hm x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hm_le : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
  have hm1_le : (m : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self : m < 2 ^ m)
  rw [deriv_hankelH1Int (m : ℤ) hx_pos, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl]
  have h1 : ‖-hankelH1Int ((m + 1 : ℕ) : ℤ) x‖ ≤ C₀ * B₀ * (2 * B₀) ^ m * (m.factorial : ℝ) := by
    rw [norm_neg]
    calc ‖hankelH1Int ((m + 1 : ℕ) : ℤ) x‖
        ≤ C₀ * B₀ ^ (m + 1) * ((m + 1).factorial : ℝ) := hbd (m + 1) (by omega) x hx
      _ = C₀ * B₀ * B₀ ^ m * (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
          rw [pow_succ, Nat.factorial_succ]; push_cast; ring
      _ ≤ C₀ * B₀ * B₀ ^ m * ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by gcongr
      _ = C₀ * B₀ * (2 * B₀) ^ m * (m.factorial : ℝ) := by rw [mul_pow]; ring
  have h2 : ‖((m : ℂ) / (x : ℂ)) * hankelH1Int (m : ℤ) x‖ ≤
      (C₀ / x₀) * (2 * B₀) ^ m * (m.factorial : ℝ) := by
    rw [norm_mul, norm_div, norm_natCast, norm_real, Real.norm_of_nonneg hx_pos.le]
    exact (mul_le_mul (div_le_div₀ (by positivity) hm_le hx₀ hx) (hbd m hm x hx)
      (norm_nonneg _) (by positivity)).trans_eq (by rw [mul_pow]; ring)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma exists_norm_deriv_deriv_hankelH1Int_le_factorial {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C ≥ 0, ∃ B ≥ 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, x₀ ≤ x →
      ‖deriv (deriv (hankelH1Int (m : ℤ))) x‖ ≤ C * B ^ m * (m.factorial : ℝ) := by
  obtain ⟨C₀, hC₀, B₀, hB₀, hbd₀⟩ := exists_norm_hankelH1Int_le_factorial hx₀
  obtain ⟨C₁, hC₁, B₁, hB₁, hbd₁⟩ := exists_norm_deriv_hankelH1Int_le_factorial hx₀
  let B : ℝ := max (4 * B₀) B₁
  refine ⟨C₁ / x₀ + (1 + 1 / x₀ ^ 2) * C₀, by positivity, B, by positivity, fun m hm x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx_pos.ne'
  have hode := sq_mul_deriv_deriv_hankelH1Int_add (m : ℤ) hx_pos
  have heq : deriv (deriv (hankelH1Int (m : ℤ))) x = -(x : ℂ)⁻¹ * deriv (hankelH1Int (m : ℤ)) x -
      (1 - (m : ℂ) ^ 2 / (x : ℂ) ^ 2) * hankelH1Int (m : ℤ) x := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hxC); field_simp [hxC]; linear_combination hode
  have hm_sq : (m : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
    calc (m : ℝ) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by gcongr
      _ = (4 : ℝ) ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h1 : ‖-(x : ℂ)⁻¹ * deriv (hankelH1Int (m : ℤ)) x‖ ≤
      (C₁ / x₀) * B ^ m * (m.factorial : ℝ) := by
    rw [norm_mul, norm_neg, norm_inv, norm_real, Real.norm_of_nonneg hx_pos.le]
    have hinv : x⁻¹ ≤ x₀⁻¹ := inv_anti₀ hx₀ hx
    have hpow : B₁ ^ m ≤ B ^ m := pow_le_pow_left₀ hB₁ (le_max_right _ _) m
    calc x⁻¹ * ‖deriv (hankelH1Int (m : ℤ)) x‖
        ≤ x₀⁻¹ * (C₁ * B₁ ^ m * (m.factorial : ℝ)) :=
          mul_le_mul hinv (hbd₁ m hm x hx) (norm_nonneg _) (by positivity)
      _ = (C₁ / x₀) * B₁ ^ m * (m.factorial : ℝ) := by ring
      _ ≤ (C₁ / x₀) * B ^ m * (m.factorial : ℝ) := by gcongr
  have h2 : ‖(1 - (m : ℂ) ^ 2 / (x : ℂ) ^ 2) * hankelH1Int (m : ℤ) x‖ ≤
      ((1 + 1 / x₀ ^ 2) * C₀) * B ^ m * (m.factorial : ℝ) := by
    have hcoeff : ‖(1 : ℂ) - (m : ℂ) ^ 2 / (x : ℂ) ^ 2‖ ≤ (1 + 1 / x₀ ^ 2) * (4 : ℝ) ^ m := by
      calc ‖(1 : ℂ) - (m : ℂ) ^ 2 / (x : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖(m : ℂ) ^ 2 / (x : ℂ) ^ 2‖ :=
            norm_sub_le _ _
        _ = 1 + (m : ℝ) ^ 2 / x ^ 2 := by rw [norm_one, norm_div, norm_pow, norm_pow,
            norm_natCast, norm_real, Real.norm_of_nonneg hx_pos.le]
        _ ≤ 1 + (4 : ℝ) ^ m / x₀ ^ 2 := by gcongr
        _ ≤ (4 : ℝ) ^ m + (4 : ℝ) ^ m / x₀ ^ 2 := by gcongr; exact one_le_pow₀ (by norm_num)
        _ = (1 + 1 / x₀ ^ 2) * (4 : ℝ) ^ m := by ring
    have hpow : (4 * B₀) ^ m ≤ B ^ m := pow_le_pow_left₀ (by positivity) (le_max_left _ _) m
    rw [norm_mul]
    calc ‖(1 : ℂ) - (m : ℂ) ^ 2 / (x : ℂ) ^ 2‖ * ‖hankelH1Int (m : ℤ) x‖
        ≤ ((1 + 1 / x₀ ^ 2) * (4 : ℝ) ^ m) * (C₀ * B₀ ^ m * (m.factorial : ℝ)) :=
          mul_le_mul hcoeff (hbd₀ m hm x hx) (norm_nonneg _) (by positivity)
      _ = ((1 + 1 / x₀ ^ 2) * C₀) * (4 * B₀) ^ m * (m.factorial : ℝ) := by rw [mul_pow]; ring
      _ ≤ ((1 + 1 / x₀ ^ 2) * C₀) * B ^ m * (m.factorial : ℝ) := by gcongr
  rw [heq]; exact (norm_sub_le _ _).trans (by linear_combination h1 + h2)

private lemma abs_besselYSeriesNat_le (m : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    |Real.besselYSeriesNat m (2 * L)| ≤ 2 * L ^ m * Real.exp (L ^ 2) := by
  have hsum := Real.hasSum_besselYSeriesNat m (2 * L)
  have hdom : HasSum (fun k : ℕ ↦ 2 * L ^ m * ((L ^ 2) ^ k / (k.factorial : ℝ)))
      (2 * L ^ m * Real.exp (L ^ 2)) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (L ^ 2)).mul_left (2 * L ^ m)
  have hharm : ∀ n : ℕ, (harmonic n : ℝ) ≤ n := fun n ↦ by
    exact_mod_cast (calc harmonic n = ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℚ)⁻¹ := rfl
      _ ≤ ∑ _ ∈ Finset.range n, (1 : ℚ) := Finset.sum_le_sum fun i _ ↦
          inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ i.zero_le)
      _ = n := by simp)
  have hle : ∀ k : ℕ, |(-1 : ℝ) ^ k * ((harmonic k : ℝ) + (harmonic (k + m) : ℝ)) /
      ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) * ((2 * L) / 2) ^ (2 * k + m)| ≤
      2 * L ^ m * ((L ^ 2) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    have hnn : 0 ≤ (harmonic k : ℝ) + (harmonic (k + m) : ℝ) := by
      exact_mod_cast (show (0 : ℚ) ≤ harmonic k + harmonic (k + m) from add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
    have hharm_le : (harmonic k : ℝ) + (harmonic (k + m) : ℝ) ≤ 2 * ((k + m).factorial : ℝ) := by
      have h1 := hharm k; have h2 := hharm (k + m)
      have h3 : ((k + m : ℕ) : ℝ) ≤ ((k + m).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.self_le_factorial (k + m))
      push_cast at h2 h3; linarith [m.cast_nonneg (α := ℝ)]
    rw [mul_div_cancel_left₀ _ two_ne_zero, abs_mul, abs_div, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_nonneg hnn, abs_of_pos (by positivity),
      abs_of_nonneg (pow_nonneg hL _), pow_add, pow_mul]
    calc ((harmonic k : ℝ) + (harmonic (k + m) : ℝ)) / ((k.factorial : ℝ) *
          ((k + m).factorial : ℝ)) * ((L ^ 2) ^ k * L ^ m) ≤ (2 * ((k + m).factorial : ℝ)) /
          ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) * ((L ^ 2) ^ k * L ^ m) := by gcongr
      _ = 2 * L ^ m * ((L ^ 2) ^ k / (k.factorial : ℝ)) := by
          field_simp [(by positivity : ((k + m).factorial : ℝ) ≠ 0),
            (by positivity : (k.factorial : ℝ) ≠ 0)]
  rw [← hsum.tsum_eq]
  have hsub := hdom.summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle
  exact (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsub).trans
    ((hsub.tsum_le_tsum hle hdom.summable).trans hdom.tsum_eq.le)

private lemma exists_c_mul_factorial_le_norm_hankelH1Int {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ c > 0, ∀ m : ℕ, 1 ≤ m →
      c * ((m - 1).factorial : ℝ) * (x₀ / 2) ^ (-(m : ℤ)) ≤ ‖hankelH1Int (m : ℤ) x₀‖ := by
  let L : ℝ := x₀ / 2; have hL : 0 < L := half_pos hx₀
  let K : ℝ := 2 * |Real.log L + Real.eulerMascheroniConstant| + 2 * Real.exp (L ^ 2)
  have hlim : Tendsto (fun k : ℕ ↦ K * L ^ 2 * ((L ^ 2) ^ k / (k.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.summable_pow_div_factorial (L ^ 2)).tendsto_atTop_zero.const_mul (K * L ^ 2)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 2) (by norm_num)
  let M₀ : ℕ := max 1 (M + 1)
  have htail : ∀ m : ℕ, M₀ ≤ m → (1 / (2 * Real.pi)) * ((m - 1).factorial : ℝ) * L ^ (-(m : ℤ)) ≤
      ‖hankelH1Int (m : ℤ) x₀‖ := fun m hm ↦ by
    have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
    have hsing : ((m - 1).factorial : ℝ) * L ^ (-(m : ℤ)) ≤ Real.besselYSingularNat m x₀ := by
      rw [Real.besselYSingularNat_def]
      simpa [L] using Finset.single_le_sum (f := fun k ↦
          (((m - 1 - k).factorial : ℝ) / (k.factorial : ℝ)) * (x₀ / 2) ^ (2 * (k : ℤ) - (m : ℤ)))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hm1)
    have hJ : |Real.besselJ (m : ℝ) x₀| ≤ L ^ m / (m.factorial : ℝ) := by
      have h := Real.abs_besselJ_int_le_pow_div_factorial (m : ℤ) hL.le
      simp only [Int.natAbs_natCast, Int.cast_natCast] at h
      rwa [show 2 * L = x₀ by dsimp [L]; ring] at h
    have hJ' : |Real.besselJ (m : ℝ) x₀| ≤ L ^ m :=
      hJ.trans (div_le_self (by positivity) (Nat.one_le_cast.mpr m.factorial_pos))
    have hS : |Real.besselYSeriesNat m x₀| ≤ 2 * L ^ m * Real.exp (L ^ 2) := by
      simpa [show 2 * L = x₀ by dsimp [L]; ring] using abs_besselYSeriesNat_le m hL.le
    have herr : |2 * (Real.log L + Real.eulerMascheroniConstant) * Real.besselJ (m : ℝ) x₀| +
        |Real.besselYSeriesNat m x₀| ≤ K * L ^ m := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      have h1 := mul_le_mul_of_nonneg_left hJ' (by positivity :
        0 ≤ 2 * |Real.log L + Real.eulerMascheroniConstant|); dsimp only [K]; linarith
    have hk_bd : K * L ^ 2 * ((L ^ 2) ^ (m - 1) / ((m - 1).factorial : ℝ)) ≤ 1 / 2 := by
      have hdist := hM (m - 1) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist; exact hdist.le
    have herr2 : K * L ^ m ≤ (1 / 2 : ℝ) * ((m - 1).factorial : ℝ) * L ^ (-(m : ℤ)) := by
      have h1 : K * L ^ 2 * (L ^ 2) ^ (m - 1) ≤ (1 / 2 : ℝ) * ((m - 1).factorial : ℝ) := by
        rwa [mul_div_assoc', div_le_iff₀ (by positivity)] at hk_bd
      have hk_mul : K * (L ^ m) ^ 2 ≤ (1 / 2 : ℝ) * ((m - 1).factorial : ℝ) := by
        rwa [mul_assoc K (L ^ 2), ← pow_succ', Nat.sub_add_cancel hm1, ← pow_mul, mul_comm 2 m,
          pow_mul] at h1
      have h2 := div_le_div_of_nonneg_right hk_mul (by positivity : 0 ≤ L ^ m)
      rw [sq, mul_div_assoc, mul_div_cancel_right₀ _ (by positivity : L ^ m ≠ 0),
        div_eq_mul_inv] at h2
      conv_rhs at h2 => rw [← zpow_natCast L m, ← zpow_neg]
      linarith
    have hpi_Y : Real.pi * Real.besselYInt (m : ℤ) x₀ =
        2 * (Real.log L + Real.eulerMascheroniConstant) * Real.besselJ (m : ℝ) x₀ -
          Real.besselYSingularNat m x₀ - Real.besselYSeriesNat m x₀ := by
      rw [Real.besselYInt_natCast_of_pos m hx₀]; field_simp [Real.pi_ne_zero]; ring
    have hneg : -(Real.pi * Real.besselYInt (m : ℤ) x₀) ≤ Real.pi * |Real.besselYInt (m : ℤ) x₀| :=
      (neg_le_abs _).trans_eq (by rw [abs_mul, abs_of_pos Real.pi_pos])
    have hpi_le : (1 / 2 : ℝ) * ((m - 1).factorial : ℝ) * L ^ (-(m : ℤ)) ≤
        Real.pi * |Real.besselYInt (m : ℤ) x₀| := by
      linarith [le_abs_self (2 * (Real.log L + Real.eulerMascheroniConstant) *
        Real.besselJ (m : ℝ) x₀), neg_le_abs (Real.besselYSeriesNat m x₀)]
    have hY_low : (1 / (2 * Real.pi)) * ((m - 1).factorial : ℝ) * L ^ (-(m : ℤ)) ≤
        |Real.besselYInt (m : ℤ) x₀| := by
      have hdiv := div_le_div_of_nonneg_right hpi_le Real.pi_pos.le
      rw [mul_div_cancel_left₀ _ Real.pi_ne_zero] at hdiv; exact hdiv.trans_eq' (by ring)
    exact hY_low.trans (by simpa using abs_im_le_norm (hankelH1Int (m : ℤ) x₀))
  let g : ℕ → ℝ := fun m ↦ ‖hankelH1Int (m : ℤ) x₀‖ / (((m - 1).factorial : ℝ) * L ^ (-(m : ℤ)))
  have hinit : ∃ c₀ > 0, ∀ m ∈ Finset.Ico 1 M₀, c₀ ≤ g m := by
    rcases (Finset.Ico 1 M₀).eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, zero_lt_one, by simp [hemp]⟩
    · obtain ⟨m₀, _, hmin⟩ := Finset.exists_min_image (Finset.Ico 1 M₀) g hne
      exact ⟨g m₀, div_pos (norm_hankelH1Int_pos (m₀ : ℤ) hx₀) (by positivity), hmin⟩
  obtain ⟨c₀, hc₀, hmin⟩ := hinit
  refine ⟨min (1 / (2 * Real.pi)) c₀, lt_min (by positivity) hc₀, fun m hm ↦ ?_⟩
  by_cases hlt : m < M₀
  · have hcm := (min_le_right (1 / (2 * Real.pi)) c₀).trans (hmin m (Finset.mem_Ico.mpr ⟨hm, hlt⟩))
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right hcm (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  · push Not at hlt
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (by positivity)) (by positivity)).trans (htail m hlt)

private lemma ratio_bound_of_upper {x₀ C₀ B₀ : ℝ} (hx₀ : 0 < x₀) (hC₀ : 0 ≤ C₀)
    (hB₀ : 0 ≤ B₀) {f : ℕ → ℝ → ℂ}
    (hf : ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, x₀ ≤ x → ‖f m x‖ ≤ C₀ * B₀ ^ m * (m.factorial : ℝ)) :
    ∃ C ≥ 0, ∃ A ≥ 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, x₀ ≤ x →
      ‖(Real.besselJ (m : ℝ) x₀ : ℂ) * f m x / hankelH1Int (m : ℤ) x₀‖ ≤
        C * A ^ m / ((m - 1).factorial : ℝ) := by
  obtain ⟨c, hc, hlow⟩ := exists_c_mul_factorial_le_norm_hankelH1Int hx₀
  refine ⟨C₀ / c, by positivity, (x₀ / 2) ^ 2 * B₀, by positivity, fun m hm x hx ↦ ?_⟩
  have hJ : ‖(Real.besselJ (m : ℝ) x₀ : ℂ)‖ ≤ (x₀ / 2) ^ m / (m.factorial : ℝ) := by
    rw [norm_real, Real.norm_eq_abs]
    have h := Real.abs_besselJ_int_le_pow_div_factorial (m : ℤ) (half_pos hx₀).le
    simp only [Int.natAbs_natCast, Int.cast_natCast] at h
    rwa [show 2 * (x₀ / 2) = x₀ by ring] at h
  have hnum : ‖(Real.besselJ (m : ℝ) x₀ : ℂ) * f m x‖ ≤ C₀ * ((x₀ / 2) * B₀) ^ m := by
    rw [norm_mul]
    calc ‖(Real.besselJ (m : ℝ) x₀ : ℂ)‖ * ‖f m x‖
        ≤ ((x₀ / 2) ^ m / (m.factorial : ℝ)) * (C₀ * B₀ ^ m * (m.factorial : ℝ)) :=
          mul_le_mul hJ (hf m hm x hx) (norm_nonneg _) (by positivity)
      _ = C₀ * ((x₀ / 2) * B₀) ^ m := by
          rw [mul_pow]; field_simp [(by positivity : (m.factorial : ℝ) ≠ 0)]
  rw [norm_div]
  calc ‖(Real.besselJ (m : ℝ) x₀ : ℂ) * f m x‖ / ‖hankelH1Int (m : ℤ) x₀‖
      ≤ (C₀ * ((x₀ / 2) * B₀) ^ m) / (c * ((m - 1).factorial : ℝ) * (x₀ / 2) ^ (-(m : ℤ))) :=
        div_le_div₀ (by positivity) hnum (by positivity) (hlow m hm)
    _ = (C₀ / c) * ((x₀ / 2) ^ 2 * B₀) ^ m / ((m - 1).factorial : ℝ) := by
        rw [zpow_neg, zpow_natCast, mul_pow, mul_pow, ← pow_mul]
        field_simp [hc.ne', (by positivity : (x₀ / 2) ^ m ≠ 0),
          (by positivity : ((m - 1).factorial : ℝ) ≠ 0)]; ring

/-- **Uniform factorial-decay ratio bound** for `J_m(x₀) H_m^{(1)}(x) / H_m^{(1)}(x₀)` on
`x₀ ≤ x` (`0 < x₀`, `1 ≤ m`). -/
theorem exists_norm_besselJ_mul_hankelH1Int_div_le {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C ≥ 0, ∃ A ≥ 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, x₀ ≤ x →
      ‖(Real.besselJ m x₀ : ℂ) * hankelH1Int m x / hankelH1Int m x₀‖ ≤
        C * A ^ m / ((m - 1).factorial : ℝ) := by
  obtain ⟨C₀, hC₀, B₀, hB₀, hf⟩ := exists_norm_hankelH1Int_le_factorial hx₀
  exact ratio_bound_of_upper hx₀ hC₀ hB₀ hf

/-- **Uniform factorial-decay ratio bound** for
`J_m(x₀) (H_m^{(1)})'(x) / H_m^{(1)}(x₀)` on `x₀ ≤ x` (`0 < x₀`, `1 ≤ m`). -/
theorem exists_norm_besselJ_mul_deriv_hankelH1Int_div_le {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C ≥ 0, ∃ A ≥ 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, x₀ ≤ x →
      ‖(Real.besselJ m x₀ : ℂ) * deriv (hankelH1Int m) x / hankelH1Int m x₀‖ ≤
        C * A ^ m / ((m - 1).factorial : ℝ) := by
  obtain ⟨C₀, hC₀, B₀, hB₀, hf⟩ := exists_norm_deriv_hankelH1Int_le_factorial hx₀
  exact ratio_bound_of_upper hx₀ hC₀ hB₀ hf

/-- **Uniform factorial-decay ratio bound** for
`J_m(x₀) (H_m^{(1)})''(x) / H_m^{(1)}(x₀)` on `x₀ ≤ x` (`0 < x₀`, `1 ≤ m`). -/
theorem exists_norm_besselJ_mul_deriv_deriv_hankelH1Int_div_le {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C ≥ 0, ∃ A ≥ 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, x₀ ≤ x →
      ‖(Real.besselJ m x₀ : ℂ) * deriv (deriv (hankelH1Int m)) x / hankelH1Int m x₀‖ ≤
        C * A ^ m / ((m - 1).factorial : ℝ) := by
  obtain ⟨C₀, hC₀, B₀, hB₀, hf⟩ := exists_norm_deriv_deriv_hankelH1Int_le_factorial hx₀
  exact ratio_bound_of_upper hx₀ hC₀ hB₀ hf

private lemma exists_sqrt_mul_norm_hankelH1Int_le_factorial {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C ≥ 0, ∃ B ≥ 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, x₀ ≤ x →
      ‖(Real.sqrt x : ℂ) * hankelH1Int (m : ℤ) x‖ ≤ C * B ^ m * (m.factorial : ℝ) := by
  obtain ⟨C₁, hC₁, B₁, hB₁, hbd⟩ := exists_norm_hankelAmplitude_le_factorial hx₀
  refine ⟨Real.sqrt (2 / Real.pi) * C₁, by positivity, B₁, hB₁, fun m hm x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hsq : Real.sqrt x * Real.sqrt (2 / (Real.pi * x)) = Real.sqrt (2 / Real.pi) := by
    rw [← Real.sqrt_mul hx_pos.le]; congr 1; field_simp [hx_pos.ne', Real.pi_ne_zero]
  rw [hankelH1Int_natCast_eq_watson m hx_pos, norm_mul, norm_mul, norm_mul, norm_real, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_exp_I_real, mul_one, ← mul_assoc, hsq]
  exact (mul_le_mul_of_nonneg_left (hbd m hm x hx) (Real.sqrt_nonneg _)).trans_eq (by ring)

private lemma exists_sqrt_mul_norm_deriv_hankelH1Int_le_factorial {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C ≥ 0, ∃ B ≥ 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, x₀ ≤ x →
      ‖(Real.sqrt x : ℂ) * deriv (hankelH1Int (m : ℤ)) x‖ ≤ C * B ^ m * (m.factorial : ℝ) := by
  obtain ⟨C₀, hC₀, B₀, hB₀, hbd⟩ := exists_sqrt_mul_norm_hankelH1Int_le_factorial hx₀
  refine ⟨C₀ * B₀ + C₀ / x₀, by positivity, 2 * B₀, by positivity, fun m hm x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hm_le : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
  have hm1_le : (m : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self : m < 2 ^ m)
  rw [deriv_hankelH1Int (m : ℤ) hx_pos, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
    mul_add, mul_neg]
  have h1 : ‖-((Real.sqrt x : ℂ) * hankelH1Int ((m + 1 : ℕ) : ℤ) x)‖ ≤
      C₀ * B₀ * (2 * B₀) ^ m * (m.factorial : ℝ) := by
    rw [norm_neg]
    calc ‖(Real.sqrt x : ℂ) * hankelH1Int ((m + 1 : ℕ) : ℤ) x‖
        ≤ C₀ * B₀ ^ (m + 1) * ((m + 1).factorial : ℝ) := hbd (m + 1) (by omega) x hx
      _ = C₀ * B₀ * B₀ ^ m * (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
          rw [pow_succ, Nat.factorial_succ]; push_cast; ring
      _ ≤ C₀ * B₀ * B₀ ^ m * ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by gcongr
      _ = C₀ * B₀ * (2 * B₀) ^ m * (m.factorial : ℝ) := by rw [mul_pow]; ring
  have h2 : ‖(Real.sqrt x : ℂ) * (((m : ℂ) / (x : ℂ)) * hankelH1Int (m : ℤ) x)‖ ≤
      (C₀ / x₀) * (2 * B₀) ^ m * (m.factorial : ℝ) := by
    rw [mul_left_comm, norm_mul, norm_div, norm_natCast, norm_real, Real.norm_of_nonneg hx_pos.le]
    exact (mul_le_mul (div_le_div₀ (by positivity) hm_le hx₀ hx) (hbd m hm x hx)
      (norm_nonneg _) (by positivity)).trans_eq (by rw [mul_pow]; ring)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Uniform `√x`-weighted factorial-decay ratio bound** for
`√x * |J_m(x₀) H_m^{(1)}(x) / H_m^{(1)}(x₀)|` on `x₀ ≤ x` (`0 < x₀`, `1 ≤ m`). -/
theorem exists_sqrt_mul_norm_besselJ_mul_hankelH1Int_div_le {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C ≥ 0, ∃ A ≥ 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, x₀ ≤ x →
      Real.sqrt x * ‖(Real.besselJ m x₀ : ℂ) * hankelH1Int m x / hankelH1Int m x₀‖ ≤
        C * A ^ m / ((m - 1).factorial : ℝ) := by
  obtain ⟨C₀, hC₀, B₀, hB₀, hf⟩ := exists_sqrt_mul_norm_hankelH1Int_le_factorial hx₀
  obtain ⟨C, hC, A, hA, hbd⟩ := ratio_bound_of_upper hx₀ hC₀ hB₀ hf
  refine ⟨C, hC, A, hA, fun m hm x hx ↦ ?_⟩
  simpa [mul_left_comm (Real.besselJ (m : ℝ) x₀ : ℂ) (Real.sqrt x : ℂ), mul_div_assoc, norm_mul,
    Real.norm_of_nonneg (Real.sqrt_nonneg x)] using hbd m hm x hx

/-- **Uniform `√x`-weighted factorial-decay ratio bound** for
`√x * |J_m(x₀) (H_m^{(1)})'(x) / H_m^{(1)}(x₀)|` on `x₀ ≤ x` (`0 < x₀`, `1 ≤ m`). -/
theorem exists_sqrt_mul_norm_besselJ_mul_deriv_hankelH1Int_div_le {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C ≥ 0, ∃ A ≥ 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, x₀ ≤ x →
      Real.sqrt x * ‖(Real.besselJ m x₀ : ℂ) * deriv (hankelH1Int m) x / hankelH1Int m x₀‖ ≤
        C * A ^ m / ((m - 1).factorial : ℝ) := by
  obtain ⟨C₀, hC₀, B₀, hB₀, hf⟩ := exists_sqrt_mul_norm_deriv_hankelH1Int_le_factorial hx₀
  obtain ⟨C, hC, A, hA, hbd⟩ := ratio_bound_of_upper hx₀ hC₀ hB₀ hf
  refine ⟨C, hC, A, hA, fun m hm x hx ↦ ?_⟩
  simpa [mul_left_comm (Real.besselJ (m : ℝ) x₀ : ℂ) (Real.sqrt x : ℂ), mul_div_assoc, norm_mul,
    Real.norm_of_nonneg (Real.sqrt_nonneg x)] using hbd m hm x hx

end Complex

end
