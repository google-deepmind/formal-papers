module
public import PaperLib.Analysis.PDE.FractionalHeat.AbelPoisson
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Compact Uniform Abel–Poisson Convergence and Schwarz Reflection Duality

This module proves compact uniform convergence of the Abel–Poisson boundary difference quotient via
even Schwarz reflection across `y = 0` and the planar Dirichlet problem, together with
distributional symmetry of the Cauchy principal-value half-Laplacian against `C_c²(ℝ)` test
functions:

1. **Compact uniform Abel–Poisson convergence**: when `f ∈ C(ℝ) ∩ MemCauchyTail1D` admits a
   continuous pointwise principal-value half-Laplacian `h`, `(f x - P_0[f](x, y)) / y → h x`
   uniformly on every compact subset `K ⊆ ℝ` as `y → 0⁺`.
2. **Distributional symmetry against `C_c²(ℝ)` test functions**:
   `∫ x, h x * η x = ∫ x, f x * pvHalfLaplacian1D η x` for every `η ∈ C_c²(ℝ)`.

## Main declarations

* `PaperLib.PDE.tendstoUniformlyOn_abelPoissonDiffQuot_of_isCompact`
* `PaperLib.PDE.integral_pvHalfLaplacian1D_mul_eq_of_hasCompactSupport`

## References

* Mateusz Dembny, Mikołaj Sierżęga, *A sharp Harnack bound for a nonlocal heat equation*,
  arXiv:2303.08186 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace Interval
namespace PaperLib.PDE
/-! ### Auxiliary kernel-tail and Abel weight bounds -/

section AuxiliaryBounds

private lemma inv_sq_sub_le_inv_one_add_sq {x y ε : ℝ} (hε : 0 < ε) (hy : y ∈ pvExterior1D x ε) :
    (|x - y| ^ 2)⁻¹ ≤ ((1 + 2 * x ^ 2 + 2 * ε ^ 2) / ε ^ 2) * (1 + y ^ 2)⁻¹ := by
  rw [mem_pvExterior1D] at hy
  have hsq : ε ^ 2 < (x - y) ^ 2 := by nlinarith [sq_abs (x - y)]
  have hident : ε ^ 2 * (1 + y ^ 2) ≤ (1 + 2 * x ^ 2 + 2 * ε ^ 2) * |x - y| ^ 2 := by
    rw [sq_abs]
    have hdiff : (1 + 2 * x ^ 2 + 2 * ε ^ 2) * (x - y) ^ 2 - ε ^ 2 * (1 + y ^ 2) =
        (1 + 2 * x ^ 2) * ((x - y) ^ 2 - ε ^ 2) + ε ^ 2 * (2 * x - y) ^ 2 := by ring
    have h1 : 0 ≤ (1 + 2 * x ^ 2) * ((x - y) ^ 2 - ε ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    linarith [hdiff, mul_nonneg (sq_nonneg ε) (sq_nonneg (2 * x - y))]
  rw [inv_eq_one_div, inv_eq_one_div, div_mul_div_comm, mul_one,
    div_le_div_iff₀ (sq_pos_of_pos (hε.trans hy)) (by positivity)]
  linarith

private lemma MemCauchyTail1D.integrableOn_div_sq_pvExterior1D {f : ℝ → ℝ}
    (htail : MemCauchyTail1D f) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y ↦ f y / |x - y| ^ 2) (pvExterior1D x ε) volume := by
  have hmeas : AEStronglyMeasurable (fun y ↦ f y / |x - y| ^ 2)
      (volume.restrict (pvExterior1D x ε)) :=
    ((htail.aestronglyMeasurable.mul
      (((continuous_const.sub continuous_id).abs.pow 2).measurable).inv.aestronglyMeasurable).congr
      (Eventually.of_forall fun y ↦ (div_eq_mul_inv (f y) (|x - y| ^ 2)).symm)).restrict
  refine ((htail.integrable.norm.const_mul ((1 + 2 * x ^ 2 + 2 * ε ^ 2) / ε ^ 2)
    ).integrableOn).mono' hmeas
    (ae_restrict_of_forall_mem (measurableSet_pvExterior1D x ε) fun y hy ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_sq, div_eq_mul_inv, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : 0 < 1 + y ^ 2)]
  exact (mul_le_mul_of_nonneg_left (inv_sq_sub_le_inv_one_add_sq hε hy)
    (abs_nonneg (f y))).trans_eq (by ring)

private lemma MemCauchyTail1D.integrableOn_pvExterior1D {f : ℝ → ℝ}
    (htail : MemCauchyTail1D f) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume := by
  have hconst : MemCauchyTail1D (fun _ : ℝ ↦ f x) :=
    MemCauchyTail1D.of_bounded (C := |f x|) continuous_const.aestronglyMeasurable fun _ ↦ le_rfl
  exact ((hconst.integrableOn_div_sq_pvExterior1D x hε).sub
    (htail.integrableOn_div_sq_pvExterior1D x hε)).congr_fun
    (fun y _ ↦ by dsimp only [Pi.sub_apply]; ring) (measurableSet_pvExterior1D x ε)

private lemma continuousOn_truncHalfLaplacian1D_Ioi {f : ℝ → ℝ} (hcont : Continuous f)
    (htail : MemCauchyTail1D f) (x : ℝ) :
    ContinuousOn (fun s : ℝ ↦ truncHalfLaplacian1D s f x) (Ioi 0) := by
  intro s₀ hs₀; have hs₀_pos : 0 < s₀ := mem_Ioi.mp hs₀
  let ε₀ : ℝ := s₀ / 2; have hε₀ : 0 < ε₀ := half_pos hs₀_pos
  let F : ℝ → ℝ → ℝ :=
    fun s z ↦ (pvExterior1D x s).indicator (fun z ↦ (f x - f z) / |x - z| ^ 2) z
  have hdom_tail : MemCauchyTail1D (fun z : ℝ ↦ |f x| + |f z|) :=
    (MemCauchyTail1D.of_bounded (C := |f x|) (continuous_const (y := |f x|)).aestronglyMeasurable
      fun _ ↦ abs_le.mpr ⟨by linarith [abs_nonneg (f x)], le_rfl⟩).add htail.abs
  have hF_cont : ContinuousAt (fun s : ℝ ↦ ∫ z, F s z) s₀ := by
    refine MeasureTheory.continuousAt_of_dominated ?_ ?_
      ((hdom_tail.integrableOn_div_sq_pvExterior1D x hε₀).integrable_indicator
        (measurableSet_pvExterior1D x ε₀)) ?_
    · refine Eventually.of_forall fun s ↦ ?_
      have hmeas_inv : Measurable (fun z : ℝ ↦ (|x - z| ^ 2)⁻¹) :=
        (((continuous_const.sub continuous_id).abs.pow 2).measurable).inv
      exact (((continuous_const.sub hcont).aestronglyMeasurable.mul
        hmeas_inv.aestronglyMeasurable).congr
        (Eventually.of_forall fun z ↦ (div_eq_mul_inv (f x - f z) (|x - z| ^ 2)).symm)).indicator
        (measurableSet_pvExterior1D x s)
    · filter_upwards [Ioi_mem_nhds (half_lt_self hs₀_pos)] with s hs
      refine Eventually.of_forall fun z ↦ ?_
      by_cases hz : z ∈ pvExterior1D x s
      · dsimp only [F]
        rw [indicator_of_mem hz, indicator_of_mem (mem_pvExterior1D.mpr (hs.trans
          (mem_pvExterior1D.mp hz))), Real.norm_eq_abs, abs_div, abs_sq]
        exact div_le_div_of_nonneg_right (abs_sub (f x) (f z)) (sq_nonneg _)
      · dsimp only [F]; rw [indicator_of_notMem hz, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ div_nonneg (by positivity) (sq_nonneg _)) z
    · have hnull : volume ({x - s₀, x + s₀} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hnull] with z hy
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
      have hne : |x - z| ≠ s₀ := fun heq ↦ by
        rcases eq_or_eq_neg_of_abs_eq heq with h1 | h2
        · exact hy.1 (by linarith)
        · exact hy.2 (by linarith)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hlt] with s hs
        exact indicator_of_notMem (by rw [mem_pvExterior1D, not_lt]; exact hs.out.le) _
      · refine (continuousAt_const (y := (f x - f z) / |x - z| ^ 2)).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hgt] with s hs
        exact indicator_of_mem (mem_pvExterior1D.mpr hs.out) _
  refine (((continuousAt_const (y := Real.pi⁻¹)).mul hF_cont).congr_of_eventuallyEq
    ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds hs₀_pos] with s _
  rw [truncHalfLaplacian1D_def, ← integral_indicator (measurableSet_pvExterior1D x s)]; rfl

private lemma cauchyHeatKernel1D_sub_le_inv_one_add_sq {r M x z : ℝ} (hr : 0 < r) (hx : |x| ≤ M) :
    cauchyHeatKernel1D (x - z) r ≤
      ((r * (2 + 2 * M ^ 2)) / (Real.pi * min (r ^ 2) 1)) * (1 + z ^ 2)⁻¹ := by
  have hm_pos : 0 < min (r ^ 2) 1 := lt_min (sq_pos_of_pos hr) zero_lt_one
  rw [cauchyHeatKernel1D_eq_div hr.ne', div_eq_mul_inv, mul_inv_rev,
    show ((r * (2 + 2 * M ^ 2)) / (Real.pi * min (r ^ 2) 1)) * (1 + z ^ 2)⁻¹ =
      r * Real.pi⁻¹ * ((2 + 2 * M ^ 2) * (min (r ^ 2) 1 * (1 + z ^ 2))⁻¹) by
        rw [div_eq_mul_inv, mul_inv_rev, mul_inv_rev]; ring,
    mul_comm _ Real.pi⁻¹, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hr.le (inv_nonneg.mpr Real.pi_pos.le))
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ (by positivity : 0 < r ^ 2 + (x - z) ^ 2) (by positivity)]
  have hm1 : min (r ^ 2) 1 ≤ r ^ 2 := min_le_left _ _
  have hm2 : min (r ^ 2) 1 ≤ 1 := min_le_right _ _
  have hx_sq : x ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  have hpoly : 1 + z ^ 2 ≤ (2 + 2 * M ^ 2) * (1 + (x - z) ^ 2) := by
    have hid : (2 + 2 * x ^ 2) * (1 + (x - z) ^ 2) - (1 + z ^ 2) =
        1 + 2 * x ^ 2 * (x - z) ^ 2 + (2 * x - z) ^ 2 := by ring
    have h1 : 1 + z ^ 2 ≤ (2 + 2 * x ^ 2) * (1 + (x - z) ^ 2) := by
      linarith [hid, show 0 ≤ 1 + 2 * x ^ 2 * (x - z) ^ 2 + (2 * x - z) ^ 2 by positivity]
    nlinarith [h1, sq_nonneg (x - z)]
  have hstep1 := mul_le_mul_of_nonneg_left hpoly hm_pos.le
  have hstep2 : min (r ^ 2) 1 * (1 + (x - z) ^ 2) ≤ r ^ 2 + (x - z) ^ 2 := by
    nlinarith [sq_nonneg (x - z)]
  have hstep3 := mul_le_mul_of_nonneg_left hstep2 (by positivity : 0 ≤ 2 + 2 * M ^ 2)
  linarith

private lemma integrable_cauchyHeatKernel1D_mul_of_memCauchyTail1D {f : ℝ → ℝ}
    (hcont : Continuous f) (htail : MemCauchyTail1D f) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Integrable (fun z : ℝ ↦ cauchyHeatKernel1D (x - z) r * f z) volume := by
  let C : ℝ := (r * (2 + 2 * |x| ^ 2)) / (Real.pi * min (r ^ 2) 1)
  have hk_cont : Continuous (fun z : ℝ ↦ cauchyHeatKernel1D (x - z) r) :=
    (Continuous.div₀ continuous_const (by fun_prop) fun _ ↦ by positivity).congr
      fun z ↦ (cauchyHeatKernel1D_eq_div hr.ne' (x - z)).symm
  refine (htail.integrable.norm.const_mul C).mono' (hk_cont.mul hcont).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyHeatKernel1D_pos hr _),
    Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + z ^ 2), div_eq_mul_inv,
    mul_comm (|f z|), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cauchyHeatKernel1D_sub_le_inv_one_add_sq hr le_rfl)
    (abs_nonneg _)

private lemma integrableOn_and_integral_Ioi_abelWeight {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun u : ℝ ↦ 2 * u * y ^ 2 / (y ^ 2 + u ^ 2) ^ 2) (Ioi 0) volume ∧
      ∫ u in Ioi (0 : ℝ), 2 * u * y ^ 2 / (y ^ 2 + u ^ 2) ^ 2 = 1 := by
  have hcont : Continuous (fun u : ℝ ↦ 2 * u * y ^ 2 / (y ^ 2 + u ^ 2) ^ 2) :=
    Continuous.div₀ (by fun_prop) (by fun_prop) fun _ ↦ by positivity
  have hderiv : ∀ u : ℝ, HasDerivAt (fun r : ℝ ↦ -(y ^ 2 / (y ^ 2 + r ^ 2)))
      (2 * u * y ^ 2 / (y ^ 2 + u ^ 2) ^ 2) u := fun u ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ y ^ 2 + r ^ 2) (2 * u) u :=
      (((hasDerivAt_id' u).pow 2).const_add (y ^ 2)).congr_deriv (by ring)
    refine (((hasDerivAt_const u (y ^ 2)).div hd (by positivity)).neg).congr_deriv ?_
    have hden : y ^ 2 + u ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hlim_top : Tendsto (fun r : ℝ ↦ -(y ^ 2 / (y ^ 2 + r ^ 2))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop (y ^ 2)
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).neg
  have h0 : -(y ^ 2 / (y ^ 2 + 0 ^ 2)) = -1 := by field_simp [hy.ne']; ring
  have hint_pos : IntegrableOn (fun u : ℝ ↦
      2 * u * y ^ 2 / (y ^ 2 + u ^ 2) ^ 2) (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded 1 0
      (fun b ↦ hcont.integrableOn_Ioc) tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    dsimp only [id_eq]; rw [intervalIntegral.integral_of_le hb]
    have hnn : ∀ u ∈ Ioc 0 b, ‖2 * u * y ^ 2 / (y ^ 2 + u ^ 2) ^ 2‖ =
        2 * u * y ^ 2 / (y ^ 2 + u ^ 2) ^ 2 := fun u hu ↦
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg two_pos.le hu.1.le) (sq_nonneg y))
        (sq_nonneg _))
    rw [setIntegral_congr_fun measurableSet_Ioc hnn, ← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
        (hcont.intervalIntegrable 0 b), h0]
    linarith [show 0 ≤ y ^ 2 / (y ^ 2 + b ^ 2) by positivity]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (Continuous.neg (Continuous.div₀ continuous_const (by fun_prop) fun _ ↦ by positivity)
      ).continuousWithinAt (fun u _ ↦ hderiv u) hint_pos hlim_top
  dsimp only [Pi.neg_apply] at hftc
  rw [h0] at hftc
  exact ⟨hint_pos, by linarith⟩

end AuxiliaryBounds

private abbrev PlanarEuc := WithLp 2 (ℝ × ℝ)

private def toPlanar (x y : ℝ) : PlanarEuc := WithLp.toLp 2 (x, y)

private def planarBasis (i : Fin 2) : PlanarEuc :=
  match i with
  | 0 => toPlanar 1 0
  | 1 => toPlanar 0 1

private lemma orthonormal_planarBasis : Orthonormal ℝ planarBasis := by
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j <;> simp [planarBasis, toPlanar]

private lemma finrank_planarEuc : Module.finrank ℝ PlanarEuc = Fintype.card (Fin 2) := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toLinearEquiv.finrank_eq,
    Module.finrank_prod, Module.finrank_self, Fintype.card_fin]

private def planarOrthonormalBasis : OrthonormalBasis (Fin 2) ℝ PlanarEuc :=
  (basisOfLinearIndependentOfCardEqFinrank orthonormal_planarBasis.linearIndependent
    finrank_planarEuc.symm).toOrthonormalBasis (by simpa using orthonormal_planarBasis)

private lemma abs_fst_le_norm_planar (p : PlanarEuc) : |p.ofLp.1| ≤ ‖p‖ := by
  rw [WithLp.prod_norm_eq_add (by norm_num), ENNReal.toReal_ofNat, Real.rpow_two,
    Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

private lemma abs_snd_le_norm_planar (p : PlanarEuc) : |p.ofLp.2| ≤ ‖p‖ := by
  rw [WithLp.prod_norm_eq_add (by norm_num), ENNReal.toReal_ofNat, Real.rpow_two,
    Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

private lemma iteratedDeriv_two_planar_dir {F : PlanarEuc → ℝ} {p₀ v : PlanarEuc}
    (hF : ContDiffAt ℝ 2 F p₀) :
    iteratedDeriv 2 (fun r : ℝ ↦ F (p₀ + r • v)) 0 =
      fderiv ℝ (fun w : PlanarEuc ↦ fderiv ℝ F w v) p₀ v := by
  have hline : ContDiff ℝ ⊤ (fun r : ℝ ↦ p₀ + r • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hderiv_line : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ p₀ + s • v) v r := fun r ↦ by
    simpa using ((hasDerivAt_id' r).smul_const v).const_add p₀
  have hd1_nhds : ∀ᶠ r in 𝓝 (0 : ℝ),
      deriv (fun s : ℝ ↦ F (p₀ + s • v)) r = fderiv ℝ F (p₀ + r • v) v := by
    have hnhds : ∀ᶠ w in 𝓝 p₀, ContDiffAt ℝ 2 F w := hF.eventually (by norm_num)
    filter_upwards [(hline.continuous.continuousAt (x := 0)).eventually
      (by simpa using hnhds)] with r hr
    exact ((hr.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
      (hderiv_line r)).deriv
  have hfd_diff : DifferentiableAt ℝ (fun w : PlanarEuc ↦ fderiv ℝ F w v) p₀ := by
    have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ F) p₀ :=
      hF.fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)
    exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp p₀ hfd_cd).differentiableAt
      (by norm_num)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    Filter.EventuallyEq.deriv_eq hd1_nhds]
  have hp0 : p₀ + (0 : ℝ) • v = p₀ := by simp
  have hcomp2 := (hp0 ▸ hfd_diff.hasFDerivAt).comp_hasDerivAt 0 (hderiv_line 0)
  simpa [Function.comp_def, hp0] using hcomp2.deriv

private lemma iteratedDeriv_two_sub_const (g : ℝ → ℝ) (c : ℝ) :
    iteratedDeriv 2 (fun x ↦ g (x - c)) c = iteratedDeriv 2 g 0 := by
  have hd1 : deriv (fun x ↦ g (x - c)) = fun x ↦ deriv g (x - c) := by
    ext x; exact deriv_comp_sub_const g c x
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_comp_sub_const, sub_self]

private lemma harmonicOnNhd_planar_of_contDiffOn {U : ℝ → ℝ → ℝ} {Ω : Set PlanarEuc}
    (hΩ : IsOpen Ω) (hcd : ContDiffOn ℝ 2 (fun p : PlanarEuc ↦ U p.ofLp.1 p.ofLp.2) Ω)
    (hlap : ∀ p ∈ Ω,
      iteratedDeriv 2 (fun x ↦ U x p.ofLp.2) p.ofLp.1 +
        iteratedDeriv 2 (fun y ↦ U p.ofLp.1 y) p.ofLp.2 = 0) :
    HarmonicOnNhd (fun p : PlanarEuc ↦ U p.ofLp.1 p.ofLp.2) Ω := by
  let F : PlanarEuc → ℝ := fun p ↦ U p.ofLp.1 p.ofLp.2
  have hlap_pt : ∀ p ∈ Ω, Δ F p = 0 := by
    intro p hp
    have hF_cd2 : ContDiffAt ℝ 2 F p := hcd.contDiffAt (hΩ.mem_nhds hp)
    have hfd_cd1 : ContDiffAt ℝ 1 (fderiv ℝ F) p :=
      hF_cd2.fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply planarOrthonormalBasis
      (hfd_cd1.differentiableAt (by norm_num)), Fin.sum_univ_two]
    have hb0 : planarOrthonormalBasis 0 = planarBasis 0 := by simp [planarOrthonormalBasis]
    have hb1 : planarOrthonormalBasis 1 = planarBasis 1 := by simp [planarOrthonormalBasis]
    rw [hb0, hb1]
    have hx_eq : iteratedDeriv 2 (fun x ↦ U x p.ofLp.2) p.ofLp.1 =
        fderiv ℝ (fun w : PlanarEuc ↦ fderiv ℝ F w (planarBasis 0)) p (planarBasis 0) := by
      rw [← iteratedDeriv_two_planar_dir hF_cd2]
      have hfun : (fun x ↦ U x p.ofLp.2) = fun x ↦ F (p + (x - p.ofLp.1) • planarBasis 0) := by
        ext x
        have hpt : p + (x - p.ofLp.1) • planarBasis 0 = toPlanar x p.ofLp.2 := by
          apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
          ext <;> simp [planarBasis, toPlanar]
        dsimp only [F]; rw [hpt]; rfl
      rw [hfun]; exact iteratedDeriv_two_sub_const (fun r ↦ F (p + r • planarBasis 0)) p.ofLp.1
    have hy_eq : iteratedDeriv 2 (fun y ↦ U p.ofLp.1 y) p.ofLp.2 =
        fderiv ℝ (fun w : PlanarEuc ↦ fderiv ℝ F w (planarBasis 1)) p (planarBasis 1) := by
      rw [← iteratedDeriv_two_planar_dir hF_cd2]
      have hfun : (fun y ↦ U p.ofLp.1 y) = fun y ↦ F (p + (y - p.ofLp.2) • planarBasis 1) := by
        ext y
        have hpt : p + (y - p.ofLp.2) • planarBasis 1 = toPlanar p.ofLp.1 y := by
          apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
          ext <;> simp [planarBasis, toPlanar]
        dsimp only [F]; rw [hpt]; rfl
      rw [hfun]; exact iteratedDeriv_two_sub_const (fun r ↦ F (p + r • planarBasis 1)) p.ofLp.2
    have hsum := hlap p hp
    linarith
  intro p hp
  refine ⟨hcd.contDiffAt (hΩ.mem_nhds hp), ?_⟩
  filter_upwards [hΩ.mem_nhds hp] with q hq using hlap_pt q hq

private def planarReflectY : PlanarEuc ≃ₗᵢ[ℝ] PlanarEuc where
  toLinearEquiv :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toLinearEquiv.trans
      (((LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.neg ℝ)).trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toLinearEquiv.symm)
  norm_map' p := by
    simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, LinearEquiv.neg_apply]
    rw [WithLp.prod_norm_eq_add (by norm_num), WithLp.prod_norm_eq_add (by norm_num)]
    simp

private lemma planarReflectY_apply (p : PlanarEuc) :
    planarReflectY p = toPlanar p.ofLp.1 (-p.ofLp.2) := rfl

private lemma deriv_planar_zero_of_even {H : PlanarEuc → ℝ} {R : ℝ}
    (hH : HarmonicOnNhd H (Metric.ball 0 R))
    (heven : ∀ p ∈ Metric.closedBall 0 R, H (planarReflectY p) = H p)
    {x : ℝ} (hx : x ∈ Ioo (-R) R) :
    deriv (fun y : ℝ ↦ H (toPlanar x y)) 0 = 0 := by
  have hp₀ : toPlanar x 0 ∈ Metric.ball (0 : PlanarEuc) R := by
    rw [mem_ball_zero_iff, WithLp.prod_norm_eq_add (by norm_num)]
    change (|x| ^ ENNReal.toReal 2 + |(0 : ℝ)| ^ ENNReal.toReal 2) ^ (1 / ENNReal.toReal 2) < R
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two, abs_zero,
      zero_pow (by norm_num : 2 ≠ 0), add_zero, ← Real.sqrt_eq_rpow, Real.sqrt_sq (abs_nonneg x)]
    exact abs_lt.mpr hx
  have hH_cd : ContDiffAt ℝ ∞ H (toPlanar x 0) :=
    (InnerProductSpace.HarmonicAt.analyticAt (hH (toPlanar x 0) hp₀)).contDiffAt
  have hline : ContDiff ℝ ⊤ (fun y : ℝ ↦ toPlanar x y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff.comp
      (contDiff_const.prodMk contDiff_id)
  have hdiff : DifferentiableAt ℝ (fun y : ℝ ↦ H (toPlanar x y)) 0 :=
    ((hH_cd.comp (0 : ℝ) (hline.contDiffAt.of_le le_top)).differentiableAt (by simp))
  have hev : (fun y : ℝ ↦ H (toPlanar x (-y))) =ᶠ[𝓝 (0 : ℝ)] fun y : ℝ ↦ H (toPlanar x y) := by
    have hnhds : ∀ᶠ y in 𝓝 (0 : ℝ), toPlanar x y ∈ Metric.ball (0 : PlanarEuc) R :=
      (hline.continuous.continuousAt (x := 0)).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hp₀)
    filter_upwards [hnhds] with y hy
    simpa [planarReflectY_apply,
      toPlanar] using heven (toPlanar x y) (Metric.ball_subset_closedBall hy)
  have hcomp_deriv : deriv (fun y : ℝ ↦ H (toPlanar x (-y))) 0 =
      -deriv (fun y : ℝ ↦ H (toPlanar x y)) 0 := by
    have hd0 : HasDerivAt (fun y : ℝ ↦ H (toPlanar x y))
        (deriv (fun y : ℝ ↦ H (toPlanar x y)) 0) (-0) := by
      simpa using hdiff.hasDerivAt
    have h1 := hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using h1.deriv
  rw [hev.deriv_eq] at hcomp_deriv; linarith

private def upperHalfClosedDisk (R : ℝ) : Set PlanarEuc :=
  Metric.closedBall (0 : PlanarEuc) R ∩ {p : PlanarEuc | 0 ≤ p.ofLp.2}

private lemma isCompact_upperHalfClosedDisk (R : ℝ) : IsCompact (upperHalfClosedDisk R) :=
  (isCompact_closedBall (0 : PlanarEuc) R).inter_right
    (isClosed_le continuous_const ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous.snd))

private lemma interior_upperHalfClosedDisk {R : ℝ} (hR : 0 < R) :
    interior (upperHalfClosedDisk R) = Metric.ball
      (0 : PlanarEuc) R ∩ {p : PlanarEuc | 0 < p.ofLp.2} := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have hp_mem : p ∈ upperHalfClosedDisk R := interior_subset hp
    refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
    · by_contra! hge
      have hp_eq : ‖p‖ = R := le_antisymm (mem_closedBall_zero_iff.mp hp_mem.1) hge
      let t : ℝ := δ / (2 * (R + 1)); have ht_pos : 0 < t := by positivity
      have hq_dist : dist ((1 + t) • p) p < δ := by
        rw [dist_eq_norm, show (1 + t) • p - p = t • p by module, norm_smul,
          Real.norm_of_nonneg ht_pos.le, hp_eq]
        dsimp only [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [hδ, hR]
      have hq_norm := mem_closedBall_zero_iff.mp (hδ_sub hq_dist).1
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hp_eq] at hq_norm; nlinarith [ht_pos, hR]
    · by_contra hle
      change ¬ 0 < p.ofLp.2 at hle
      push Not at hle
      have hp2 : p.ofLp.2 = 0 := le_antisymm hle hp_mem.2
      have hq_dist : dist (toPlanar p.ofLp.1 (-(δ / 2))) p < δ := by
        rw [dist_eq_norm, WithLp.prod_norm_eq_add (by norm_num)]
        change (|p.ofLp.1 - p.ofLp.1| ^ ENNReal.toReal 2 +
          |-(δ / 2) - p.ofLp.2| ^ ENNReal.toReal 2) ^ (1 / ENNReal.toReal 2) < δ
        rw [hp2, sub_self, sub_zero, abs_zero, ENNReal.toReal_ofNat, Real.rpow_two,
          Real.rpow_two, sq, mul_zero, zero_add, ← Real.sqrt_eq_rpow,
          Real.sqrt_sq (abs_nonneg _), abs_neg, abs_of_pos (half_pos hδ)]
        linarith
      have hq2 : 0 ≤ (toPlanar p.ofLp.1 (-(δ / 2))).ofLp.2 := (hδ_sub hq_dist).2
      dsimp only [toPlanar] at hq2; linarith [half_pos hδ]
  · refine interior_maximal
      (inter_subset_inter Metric.ball_subset_closedBall fun _ (h : _ < _) ↦ h.le) ?_
    exact Metric.isOpen_ball.inter
      (isOpen_lt continuous_const (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous.snd)

private lemma frontier_upperHalfClosedDisk_subset {R : ℝ} (hR : 0 < R) :
    frontier (upperHalfClosedDisk R) ⊆
      (Metric.sphere (0 : PlanarEuc) R ∩ {p : PlanarEuc | 0 ≤ p.ofLp.2}) ∪
        {p : PlanarEuc | ‖p‖ < R ∧ p.ofLp.2 = 0} := by
  intro p hp
  rw [frontier_eq_closure_inter_closure, closure_compl,
    (isCompact_upperHalfClosedDisk R).isClosed.closure_eq, interior_upperHalfClosedDisk hR] at hp
  rcases hp with ⟨⟨hp_ball, hp_y⟩, hp_not⟩
  rw [mem_closedBall_zero_iff] at hp_ball
  rcases eq_or_lt_of_le hp_ball with hR_eq | hR_lt
  · exact Or.inl ⟨Metric.mem_sphere.mpr (by rwa [dist_zero_right]), hp_y⟩
  · refine Or.inr ⟨hR_lt, ?_⟩
    by_contra! hy_ne
    exact hp_not ⟨mem_ball_zero_iff.mpr hR_lt, lt_of_le_of_ne hp_y (Ne.symm hy_ne)⟩

private lemma intervalIntegral_eq_mul_zero_one {g : ℝ → ℝ} (hg : Continuous g) (a y : ℝ) :
    ∫ r in a..y, g r = (y - a) * ∫ s in (0 : ℝ)..1, g (a + s * (y - a)) := by
  have h1 : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ ∫ r in a..(a + t * (y - a)), g r)
        ((y - a) * g (a + s * (y - a))) s := by
    intro s _
    have hd_aff : HasDerivAt (fun t : ℝ ↦ a + t * (y - a)) (y - a) s := by
      simpa using ((hasDerivAt_id' s).mul_const (y - a)).const_add a
    exact ((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).comp s
      hd_aff).congr_deriv (by simp [mul_comm])
  have hc_rhs : Continuous (fun s : ℝ ↦ (y - a) * g (a + s * (y - a))) :=
    continuous_const.mul (hg.comp (by fun_prop))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hc_rhs.intervalIntegrable 0 1)
  simp only [one_mul, zero_mul, add_zero, add_sub_cancel, intervalIntegral.integral_same,
    sub_zero] at hftc
  rw [← intervalIntegral.integral_const_mul, hftc]

private lemma contDiffOn_intervalIntegral_left {G : ℝ × ℝ → ℝ} (hG_cont : Continuous G) {a : ℝ}
    (ha : 0 < a) {n : ℕ∞} (hG_cd : ContDiffOn ℝ n G (univ ×ˢ Ioi 0)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ ∫ r in a..p.2, G (p.1, r)) (univ ×ˢ Ioi 0) := by
  rw [show (fun p : ℝ × ℝ ↦ ∫ r in a..p.2, G (p.1, r)) =
      fun p : ℝ × ℝ ↦ (p.2 - a) * ∫ s in (0 : ℝ)..1, G (p.1, a + s * (p.2 - a)) from
    funext fun p ↦ intervalIntegral_eq_mul_zero_one
      (hG_cont.comp ((continuous_const (y := p.1)).prodMk continuous_id)) a p.2]
  have haff_cd : ContDiff ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, a + q.2 * (q.1.2 - a))) :=
    (contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_const.add (contDiff_snd.mul ((contDiff_snd.comp contDiff_fst).sub contDiff_const)))
  refine ((contDiffOn_snd.sub contDiffOn_const).mul
    ((hG_cd.comp haff_cd.contDiffOn fun q hq ↦ ?_).parametric_intervalIntegral
      (isOpen_univ.prod isOpen_Ioi)))
  rw [uIcc_of_le zero_le_one] at hq; refine ⟨mem_univ _, ?_⟩
  rw [mem_Ioi, show a + q.2 * (q.1.2 - a) = (1 - q.2) * a + q.2 * q.1.2 by ring]
  rcases eq_or_lt_of_le hq.2.1 with h0 | hpos
  · rw [← h0]; linarith
  · linarith [mul_nonneg (sub_nonneg.mpr hq.2.2) ha.le, mul_pos hpos hq.1.2]

private lemma continuous_intervalIntegral_left {G : ℝ × ℝ → ℝ} (hG_cont : Continuous G) (a : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ r in a..p.2, G (p.1, r)) := by
  rw [show (fun p : ℝ × ℝ ↦ ∫ r in a..p.2, G (p.1, r)) =
      fun p : ℝ × ℝ ↦ (p.2 - a) * ∫ s in (0 : ℝ)..1, G (p.1, a + s * (p.2 - a)) from
    funext fun p ↦ intervalIntegral_eq_mul_zero_one
      (hG_cont.comp ((continuous_const (y := p.1)).prodMk continuous_id)) a p.2]
  have haff : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, a + q.2 * (q.1.2 - a))) :=
    (continuous_fst.comp continuous_fst).prodMk
      (continuous_const.add (continuous_snd.mul
        ((continuous_snd.comp continuous_fst).sub continuous_const)))
  have hparam : Continuous (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, G (p.1, a + s * (p.2 - a))) :=
    (contDiff_zero (𝕜 := ℝ)).mp
      ((contDiff_zero (𝕜 := ℝ)).mpr (hG_cont.comp haff)).parametric_intervalIntegral
  exact (continuous_snd.sub continuous_const).mul hparam

private lemma hasDerivAt_intervalIntegral_left {G : ℝ × ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hG : ContDiffOn ℝ 1 G (univ ×ˢ Ioi 0)) (x₀ : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x ↦ ∫ r in a..y, G (x, r))
      (∫ r in a..y, fderiv ℝ G (x₀, r) (1, 0)) x₀ := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hsub : (univ : Set ℝ) ×ˢ uIcc a y ⊆ univ ×ˢ Ioi 0 := fun _ hr ↦ ⟨mem_univ _, by
    rcases le_or_gt a y with hay | hya
    · rw [uIcc_of_le hay] at hr; exact ha.trans_le hr.2.1
    · rw [uIcc_of_ge hya.le] at hr; exact hy.trans_le hr.2.1⟩
  have hG_unc : ContDiffOn ℝ 1 (Function.uncurry fun x r ↦ G (x, r)) (univ ×ˢ uIcc a y) :=
    hG.mono hsub
  have hfderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (x₀ := x₀) (u := univ) Filter.univ_mem hG_unc
  have hfd_eq : ∀ r ∈ uIcc a y,
      fderiv ℝ (fun x ↦ G (x, r)) x₀ =
        (fderiv ℝ G (x₀, r)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
    intro r hr
    have hmem_open : (x₀, r) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := hsub ⟨mem_univ x₀, hr⟩
    have hdiff := (hG.contDiffAt (hopen.mem_nhds hmem_open)).differentiableAt (by norm_num)
    have hinl : HasFDerivAt (fun z : ℝ ↦ (z, r)) (ContinuousLinearMap.inl ℝ ℝ ℝ) x₀ :=
      (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const r x₀)
    exact (hdiff.hasFDerivAt.comp x₀ hinl).fderiv
  have hint_F : IntervalIntegrable (fun r : ℝ ↦ fderiv ℝ (fun x ↦ G (x, r)) x₀) volume a y := by
    refine ContinuousOn.intervalIntegrable ?_
    have hfd_cont : ContinuousOn (fderiv ℝ G) (univ ×ˢ Ioi 0) :=
      hG.continuousOn_fderiv_of_isOpen hopen le_rfl
    have hcomp_cont : ContinuousOn
        (fun r : ℝ ↦ (fderiv ℝ G (x₀, r)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) (uIcc a y) :=
      (((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
          (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous).comp_continuousOn
        (hfd_cont.comp ((continuous_const (y := x₀)).prodMk continuous_id).continuousOn
          fun r hr ↦ hsub ⟨mem_univ x₀, hr⟩)
    exact hcomp_cont.congr hfd_eq
  refine (hfderiv.comp_hasDerivAt x₀ (hasDerivAt_id' x₀)).congr_deriv ?_
  have happly : (∫ t in a..y, fderiv ℝ (fun x ↦ G (x, t)) x₀) 1 =
      ∫ r in a..y, (fderiv ℝ (fun x ↦ G (x, r)) x₀) 1 := by
    rcases le_or_gt a y with hay | hya
    · rw [intervalIntegral.integral_of_le hay, intervalIntegral.integral_of_le hay]
      exact ContinuousLinearMap.integral_apply hint_F.1 1
    · rw [intervalIntegral.integral_of_ge hya.le, intervalIntegral.integral_of_ge hya.le,
        neg_apply, ContinuousLinearMap.integral_apply hint_F.2 1]
  rw [happly]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [hfd_eq r hr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]

/-- Compact uniform Abel–Poisson convergence: if `f` is continuous with `MemCauchyTail1D f`,
`h` is continuous, and `HasPVHalfLaplacian1DAt f x (h x)` holds for all `x : ℝ`, then
`(f x - P_0[f](x, y)) / y → h x` uniformly on every compact set `K ⊆ ℝ` as `y → 0⁺`. -/
theorem tendstoUniformlyOn_abelPoissonDiffQuot_of_isCompact {f h : ℝ → ℝ}
    (hcont : Continuous f) (htail : MemCauchyTail1D f) (hh : Continuous h)
    (hf : ∀ x, HasPVHalfLaplacian1DAt f x (h x)) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun y x ↦ (f x - cauchyPoissonSemigroup1D 0 f x y) / y) h
      (nhdsWithin 0 (Set.Ioi 0)) K := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  let R : ℝ := 2 * max R₀ 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right R₀ 1]
  have hK_sub : K ⊆ Icc (-R / 2) (R / 2) := by
    intro x hx
    have hx_le : |x| ≤ max R₀ 1 := by
      have hb := hR₀ hx; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb
      exact hb.trans (le_max_left R₀ 1)
    have hR2 : R / 2 = max R₀ 1 := by dsimp only [R]; ring
    rw [mem_Icc, neg_div, hR2]; exact abs_le.mp hx_le
  let bump : ContDiffBump (0 : ℝ) := ⟨2 * R, 3 * R, by positivity, by linarith⟩
  let g₀ : ℝ → ℝ := fun x ↦ -h x * bump x
  have hg₀_cont : Continuous g₀ := hh.neg.mul bump.continuous
  let M_h : ℝ := sSup (Set.image (fun z ↦ |h z|) (Icc (-3 * R) (3 * R)))
  have hg₀_bdd : ∀ x, |g₀ x| ≤ max 0 M_h := by
    intro x
    rcases le_or_gt |x| (3 * R) with hx | hx
    · have hsup := le_csSup (isCompact_Icc.bddAbove_image hh.abs.continuousOn)
        ⟨x, abs_le.mp hx, rfl⟩
      have hneg : -(3 * R) = -3 * R := by ring
      rw [hneg] at hsup
      calc |g₀ x| = |h x| * bump x := by rw [abs_mul, abs_neg, abs_of_nonneg bump.nonneg]
        _ ≤ |h x| * 1 := mul_le_mul_of_nonneg_left bump.le_one (abs_nonneg _)
        _ ≤ max 0 M_h := (mul_one _).le.trans (hsup.trans (le_max_right 0 M_h))
    · simp [g₀, bump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx.le)]
  have hg₀_tail : MemCauchyTail1D g₀ :=
    MemCauchyTail1D.of_bounded hg₀_cont.aestronglyMeasurable hg₀_bdd
  let P : ℝ → ℝ → ℝ := cauchyPoissonSemigroup1D 0 g₀
  have hP_cont_Ici : ContinuousOn (Function.uncurry P) (univ ×ˢ Ici 0) :=
    continuousOn_cauchyPoissonSemigroup1D hg₀_cont hg₀_tail 0
  have hP_cont_all : Continuous (Function.uncurry P) := by
    have hP_cont_Iic : ContinuousOn (Function.uncurry P) (univ ×ˢ Iic 0) :=
      (hg₀_cont.comp continuous_fst).continuousOn.congr fun ⟨x, r⟩ hr ↦
        cauchyPoissonSemigroup1D_of_le hr.2 g₀ x
    have hunion : ((univ : Set ℝ) ×ˢ Iic 0) ∪ (univ ×ˢ Ici 0) = (univ : Set (ℝ × ℝ)) := by
      ext ⟨_, r⟩; simp [le_total r 0]
    rw [← continuousOn_univ, ← hunion]
    exact hP_cont_Iic.union_of_isClosed hP_cont_Ici
      (isClosed_univ.prod isClosed_Iic) (isClosed_univ.prod isClosed_Ici)
  have hP_cd : ContDiffOn ℝ ∞ (Function.uncurry P) (univ ×ˢ Ioi 0) :=
    contDiffOn_cauchyPoissonSemigroup1D hg₀_cont hg₀_tail 0
  let a : ℝ := 2 * R; have ha_pos : 0 < a := by positivity
  let Px : ℝ → ℝ → ℝ := fun x r ↦ fderiv ℝ (Function.uncurry P) (x, r) (1, 0)
  let Pt : ℝ → ℝ → ℝ := fun x r ↦ fderiv ℝ (Function.uncurry P) (x, r) (0, 1)
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hemb_x : ∀ x r : ℝ, HasDerivAt (fun z : ℝ ↦ (z, r)) (1, 0) x := fun x r ↦
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x r)
  have hemb_y : ∀ x r : ℝ, HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) r := fun x r ↦
    (hasDerivAt_const r x).prodMk (hasDerivAt_id' r)
  have hP_cd2 : ContDiffOn ℝ 2 (Function.uncurry P) (univ ×ˢ Ioi (0 : ℝ)) := hP_cd.of_le (by simp)
  have hPx_cd1 : ContDiffOn ℝ 1 (Function.uncurry Px) (univ ×ˢ Ioi (0 : ℝ)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp_contDiffOn
      (hP_cd2.fderiv_of_isOpen hopen (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2))
  have hPt_cd1 : ContDiffOn ℝ 1 (Function.uncurry Pt) (univ ×ˢ Ioi (0 : ℝ)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp_contDiffOn
      (hP_cd2.fderiv_of_isOpen hopen (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2))
  have hPt_eq_deriv : ∀ x : ℝ, ∀ r > 0, Pt x r = deriv (fun s ↦ P x s) r := fun x r hr ↦ by
    have hp_mem : (x, r) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ x, mem_Ioi.mpr hr⟩
    have hdiff := (hP_cd2.contDiffAt (hopen.mem_nhds hp_mem)).differentiableAt (by norm_num)
    exact (HasFDerivAt.comp_hasDerivAt r hdiff.hasFDerivAt (hemb_y x r)).deriv.symm
  have hPx_eq_deriv : ∀ x : ℝ, ∀ r > 0, Px x r = deriv (fun z ↦ P z r) x := fun x r hr ↦ by
    have hp_mem : (x, r) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ x, mem_Ioi.mpr hr⟩
    have hdiff := (hP_cd2.contDiffAt (hopen.mem_nhds hp_mem)).differentiableAt (by norm_num)
    exact (HasFDerivAt.comp_hasDerivAt x hdiff.hasFDerivAt (hemb_x x r)).deriv.symm
  let φ : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, ∫ v in (0 : ℝ)..u, Pt v a
  have hPt_a_cd1 : ContDiff ℝ 1 (fun v : ℝ ↦ Pt v a) :=
    contDiff_iff_contDiffAt.mpr fun v ↦ by
      have hp_mem : (v, a) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ v, mem_Ioi.mpr ha_pos⟩
      exact (hPt_cd1.contDiffAt (hopen.mem_nhds hp_mem)).comp v
        (contDiff_id.prodMk (contDiff_const (c := a))).contDiffAt
  have hd_inner : ∀ u : ℝ, HasDerivAt (fun w : ℝ ↦ ∫ v in (0 : ℝ)..w, Pt v a) (Pt u a) u :=
    fun u ↦ intervalIntegral.integral_hasDerivAt_right
      (hPt_a_cd1.continuous.intervalIntegrable 0 u)
      hPt_a_cd1.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hPt_a_cd1.continuous.continuousAt
  have hinner_cd1 : ContDiff ℝ 1 (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, Pt v a) :=
    contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hd_inner u).differentiableAt,
      by rw [show deriv (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, Pt v a) = fun u ↦ Pt u a from
        funext fun u ↦ (hd_inner u).deriv]; exact hPt_a_cd1.continuous⟩
  have hd_φ : ∀ x : ℝ, HasDerivAt φ (∫ v in (0 : ℝ)..x, Pt v a) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hinner_cd1.continuous.intervalIntegrable 0 x)
      hinner_cd1.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hinner_cd1.continuous.continuousAt
  have hφ_cd2 : ContDiff ℝ 2 φ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hd_φ x).differentiableAt, by simp, ?_⟩
    rw [show deriv φ = fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, Pt v a from funext fun u ↦ (hd_φ u).deriv]
    exact hinner_cd1
  have hφ_it2 : ∀ x : ℝ, iteratedDeriv 2 φ x = Pt x a := fun x ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv φ = fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, Pt v a from funext fun u ↦ (hd_φ u).deriv]
    exact (hd_inner x).deriv
  let N : ℝ → ℝ → ℝ := fun x y ↦ (∫ r in a..y, P x r) - φ x
  have hN_cont : Continuous (Function.uncurry N) :=
    (continuous_intervalIntegral_left hP_cont_all a).sub (hφ_cd2.continuous.comp continuous_fst)
  have hN_deriv_y : ∀ x y : ℝ, HasDerivAt (fun r ↦ N x r) (P x y) y := fun x y ↦ by
    have hc : Continuous (fun r : ℝ ↦ P x r) :=
      hP_cont_all.comp ((continuous_const (y := x)).prodMk continuous_id)
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a y)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).sub_const (φ x)
  have hN_cd2 : ContDiffOn ℝ 2 (Function.uncurry N) (univ ×ˢ Ioi 0) :=
    (contDiffOn_intervalIntegral_left hP_cont_all ha_pos hP_cd2).sub
      (hφ_cd2.comp_contDiffOn contDiffOn_fst)
  have hN_lap : ∀ x : ℝ, ∀ y > 0,
      iteratedDeriv 2 (fun z ↦ N z y) x + iteratedDeriv 2 (fun r ↦ N x r) y = 0 := by
    intro x y hy
    have huIcc_pos : ∀ r ∈ uIcc a y, 0 < r := fun r hr ↦ by
      rcases le_or_gt a y with hay | hya
      · rw [uIcc_of_le hay] at hr; exact ha_pos.trans_le hr.1
      · rw [uIcc_of_ge hya.le] at hr; exact hy.trans_le hr.1
    have hy_deriv : iteratedDeriv 2 (fun r ↦ N x r) y = Pt x y := by
      have hd1 : deriv (fun r ↦ N x r) = fun r ↦ P x r := funext fun r ↦ (hN_deriv_y x r).deriv
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1,
        ← hPt_eq_deriv x y hy]
    have hx_deriv : iteratedDeriv 2 (fun z ↦ N z y) x =
        (∫ r in a..y, iteratedDeriv 2 (fun z ↦ P z r) x) - Pt x a := by
      have hd1 : deriv (fun z ↦ N z y) = fun z ↦ (∫ r in a..y, Px z r) - deriv φ z := funext fun z ↦
        ((hasDerivAt_intervalIntegral_left ha_pos (hP_cd2.of_le (by norm_num)) z hy).sub
          ((hφ_cd2.differentiable (by norm_num)).differentiableAt (x := z)).hasDerivAt).deriv
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
      have hd2_φ : HasDerivAt (deriv φ) (iteratedDeriv 2 φ x) x := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
        have hφ_cd1 : ContDiff ℝ 1 (deriv φ) :=
          (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
            (hφ_cd2.fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2))
        exact (hφ_cd1.differentiable (by norm_num) x).hasDerivAt
      have hd_sub : HasDerivAt (fun z ↦ (∫ r in a..y, Px z r) - deriv φ z)
          ((∫ r in a..y, fderiv ℝ (Function.uncurry Px) (x, r) (1, 0)) - iteratedDeriv 2 φ x) x :=
        (hasDerivAt_intervalIntegral_left ha_pos hPx_cd1 x hy).sub hd2_φ
      rw [hd_sub.deriv, hφ_it2 x]
      congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hr_pos := huIcc_pos r hr
      have hp_mem : (x, r) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ x, mem_Ioi.mpr hr_pos⟩
      have hd_px : deriv (fun z ↦ Px z r) x = fderiv ℝ (Function.uncurry Px) (x, r) (1, 0) := by
        have hdiff := (hPx_cd1.contDiffAt (hopen.mem_nhds hp_mem)).differentiableAt (by norm_num)
        exact (HasFDerivAt.comp_hasDerivAt x hdiff.hasFDerivAt (hemb_x x r)).deriv
      rw [← hd_px, iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun z ↦ P z r) = fun z ↦ Px z r from
          funext fun z ↦ (hPx_eq_deriv z r hr_pos).symm]
    have hharm_int : ∫ r in a..y, iteratedDeriv 2 (fun z ↦ P z r) x = -(Pt x y - Pt x a) := by
      have hpt_eq : ∀ r ∈ uIcc a y,
          iteratedDeriv 2 (fun z ↦ P z r) x = -deriv (fun s ↦ Pt x s) r := by
        intro r hr; have hr_pos := huIcc_pos r hr
        have hharm := cauchyPoissonSemigroup1D_harmonic hg₀_cont hg₀_tail 0 x hr_pos
        have hd_pt : deriv (fun s ↦ Pt x s) r = iteratedDeriv 2 (fun s ↦ P x s) r := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
          have hev : deriv (fun s ↦ P x s) =ᶠ[𝓝 r] fun s ↦ Pt x s := by
            filter_upwards [Ioi_mem_nhds hr_pos] with s hs using (hPt_eq_deriv x s hs).symm
          exact hev.deriv_eq.symm
        linarith
      have hd_pt_line : ∀ r ∈ uIcc a y,
          HasDerivAt (fun s ↦ -Pt x s) (-deriv (fun s ↦ Pt x s) r) r := by
        intro r hr; have hr_pos := huIcc_pos r hr
        have hp_mem : (x, r) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ x, mem_Ioi.mpr hr_pos⟩
        have hdiff := (hPt_cd1.contDiffAt (hopen.mem_nhds hp_mem)).differentiableAt (by norm_num)
        have hd_pt : deriv (fun s ↦ Pt x s) r = fderiv ℝ (Function.uncurry Pt) (x, r) (0, 1) :=
          (hdiff.hasFDerivAt.comp_hasDerivAt r (hemb_y x r)).deriv
        rw [hd_pt]
        exact (hdiff.hasFDerivAt.comp_hasDerivAt r (hemb_y x r)).neg
      have hcont_line : ContinuousOn (fun r : ℝ ↦ -deriv (fun s ↦ Pt x s) r) (uIcc a y) := by
        have hcd_line : ContDiffOn ℝ 1 (fun s : ℝ ↦ Pt x s) (Ioi 0) :=
          hPt_cd1.comp ((contDiffOn_const (c := x)).prodMk contDiffOn_id) fun s hs ↦
            ⟨mem_univ x, hs⟩
        exact ((hcd_line.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).neg).mono huIcc_pos
      rw [intervalIntegral.integral_congr hpt_eq,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd_pt_line hcont_line.intervalIntegrable]
      ring
    rw [hx_deriv, hy_deriv, hharm_int]; ring
  let Wtilde : ℝ → ℝ → ℝ := fun x y ↦ cauchyPoissonSemigroup1D 0 f x y - N x y
  let W_pl : PlanarEuc → ℝ := fun p ↦ Wtilde p.ofLp.1 p.ofLp.2
  have hP0_cont : ContinuousOn (Function.uncurry (cauchyPoissonSemigroup1D 0 f)) (univ ×ˢ Ici 0) :=
    continuousOn_cauchyPoissonSemigroup1D hcont htail 0
  have hP0_cd : ContDiffOn ℝ ∞ (Function.uncurry (cauchyPoissonSemigroup1D 0 f)) (univ ×ˢ Ioi 0) :=
    contDiffOn_cauchyPoissonSemigroup1D hcont htail 0
  have hW_cont : ContinuousOn W_pl {p : PlanarEuc | 0 ≤ p.ofLp.2} := by
    have hmap : Continuous (fun p : PlanarEuc ↦ (p.ofLp.1, p.ofLp.2)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
    exact (hP0_cont.comp hmap.continuousOn fun _ hp ↦ ⟨mem_univ _, hp⟩).sub
      (hN_cont.comp hmap).continuousOn
  have hW_harm : HarmonicOnNhd W_pl {p : PlanarEuc | 0 < p.ofLp.2} := by
    have hopen_pl : IsOpen {p : PlanarEuc | 0 < p.ofLp.2} :=
      isOpen_lt continuous_const (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous.snd
    have hmap_cd : ContDiff ℝ ∞ (fun p : PlanarEuc ↦ (p.ofLp.1, p.ofLp.2)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff
    have hP0_cd2 : ContDiffOn ℝ 2 (Function.uncurry (cauchyPoissonSemigroup1D 0 f))
        (univ ×ˢ Ioi (0 : ℝ)) := hP0_cd.of_le (by simp)
    have hW_cd2 : ContDiffOn ℝ 2 W_pl {p : PlanarEuc | 0 < p.ofLp.2} :=
      ((hP0_cd2.sub hN_cd2).comp (hmap_cd.contDiffOn.of_le (by simp))
        fun _ hp ↦ ⟨mem_univ _, hp⟩)
    refine harmonicOnNhd_planar_of_contDiffOn hopen_pl hW_cd2 fun p hp ↦ ?_
    have hharm0 := cauchyPoissonSemigroup1D_harmonic hcont htail 0 p.ofLp.1 hp
    have hharmN := hN_lap p.ofLp.1 p.ofLp.2 hp
    have hp_mem : (p.ofLp.1, p.ofLp.2) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ _, hp⟩
    have hcd_x0 : ContDiff ℝ 2 (fun z ↦ cauchyPoissonSemigroup1D 0 f z p.ofLp.2) :=
      contDiff_iff_contDiffAt.mpr fun z ↦ by
        have hz_mem : (z, p.ofLp.2) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ z, hp⟩
        exact (hP0_cd2.contDiffAt (hopen.mem_nhds hz_mem)).comp z
          ((contDiff_id.prodMk (contDiff_const (c := p.ofLp.2))).contDiffAt (x := z))
    have hcd_xN : ContDiff ℝ 2 (fun z ↦ N z p.ofLp.2) :=
      contDiff_iff_contDiffAt.mpr fun z ↦ by
        have hz_mem : (z, p.ofLp.2) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ z, hp⟩
        exact (hN_cd2.contDiffAt (hopen.mem_nhds hz_mem)).comp z
          ((contDiff_id.prodMk (contDiff_const (c := p.ofLp.2))).contDiffAt (x := z))
    have hcd_y0 : ContDiffAt ℝ 2 (fun r ↦ cauchyPoissonSemigroup1D 0 f p.ofLp.1 r) p.ofLp.2 :=
      (hP0_cd2.contDiffAt (hopen.mem_nhds hp_mem)).comp p.ofLp.2
        (((contDiff_const (c := p.ofLp.1)).prodMk contDiff_id).contDiffAt (x := p.ofLp.2))
    have hcd_yN : ContDiffAt ℝ 2 (fun r ↦ N p.ofLp.1 r) p.ofLp.2 :=
      (hN_cd2.contDiffAt (hopen.mem_nhds hp_mem)).comp p.ofLp.2
        (((contDiff_const (c := p.ofLp.1)).prodMk contDiff_id).contDiffAt (x := p.ofLp.2))
    dsimp only [Wtilde]
    change iteratedDeriv 2 ((fun z ↦ cauchyPoissonSemigroup1D 0 f z p.ofLp.2) -
        fun z ↦ N z p.ofLp.2) p.ofLp.1 +
      iteratedDeriv 2 ((fun r ↦ cauchyPoissonSemigroup1D 0 f p.ofLp.1 r) -
        fun r ↦ N p.ofLp.1 r) p.ofLp.2 = 0
    rw [iteratedDeriv_sub hcd_x0.contDiffAt hcd_xN.contDiffAt,
      iteratedDeriv_sub hcd_y0 hcd_yN]; linarith
  have hW_bdry_deriv : ∀ x ∈ Ioo (-2 * R) (2 * R),
      Tendsto (fun y : ℝ ↦ (Wtilde x y - Wtilde x 0) / y) (𝓝[>] 0) (𝓝 0) := by
    intro x hx
    have hx' : -(2 * R) < x ∧ x < 2 * R := ⟨by linarith [hx.1], hx.2⟩
    have hbump_one : bump x = 1 := bump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; change |x| ≤ 2 * R
      exact (abs_lt.mpr hx').le)
    have h1 := (tendsto_abelPoissonDiffQuot hcont htail (hf x)).neg
    have h2 : Tendsto (fun y : ℝ ↦ (N x y - N x 0) / y) (𝓝[>] 0) (𝓝 (P x 0)) := by
      simpa [div_eq_inv_mul] using
        (hN_deriv_y x 0).tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ hz ↦ ne_of_gt hz)
    have hP0_x : P x 0 = -h x := by simp [P, cauchyPoissonSemigroup1D_self, g₀, hbump_one]
    rw [hP0_x] at h2
    refine ((h1.sub h2).congr' ?_).trans_eq (by ring_nf)
    filter_upwards [self_mem_nhdsWithin] with y _
    dsimp only [Wtilde]; rw [cauchyPoissonSemigroup1D_self]; ring
  let What : PlanarEuc → ℝ := fun p ↦ Wtilde p.ofLp.1 |p.ofLp.2|
  have hWhat_cont : Continuous What := by
    have hmap : Continuous (fun p : PlanarEuc ↦ (p.ofLp.1, |p.ofLp.2|)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous.fst.prodMk
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous.snd.abs
    exact (hP0_cont.sub hN_cont.continuousOn).comp_continuous hmap fun _ ↦
      ⟨mem_univ _, abs_nonneg _⟩
  obtain ⟨H, hH_harm, hH_cont, hH_sphere⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (c := (0 : PlanarEuc)) (r := R) hWhat_cont.continuousOn
  have hH_even : ∀ p ∈ Metric.closedBall (0 : PlanarEuc) R, H (planarReflectY p) = H p := by
    have hrefl_harm : HarmonicOnNhd (H ∘ planarReflectY) (Metric.ball (0 : PlanarEuc) R) := by
      have hpre : planarReflectY ⁻¹' Metric.ball (0 : PlanarEuc) R = Metric.ball
        (0 : PlanarEuc) R := by
        ext p; simp [Metric.mem_ball]
      rw [← hpre]
      exact (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff planarReflectY).mpr hH_harm
    have hrefl_cont : ContinuousOn (H ∘ planarReflectY) (Metric.closedBall (0 : PlanarEuc) R) :=
      hH_cont.comp planarReflectY.continuous.continuousOn fun p hp ↦ by
        simpa [Metric.mem_closedBall] using hp
    have hsph_eq : ∀ p ∈ Metric.sphere (0 : PlanarEuc) R, (H ∘ planarReflectY) p = H p := by
      intro p hp
      have hp_refl : planarReflectY p ∈ Metric.sphere (0 : PlanarEuc) R := by
        simpa [Metric.mem_sphere] using hp
      dsimp only [Function.comp_def]
      rw [hH_sphere hp_refl, hH_sphere hp]; simp [What, planarReflectY_apply, toPlanar]
    intro p hp
    exact le_antisymm
      (hrefl_harm.subharmonicOn.le_of_le_sphere hrefl_cont hH_harm hH_cont
        (fun q hq ↦ (hsph_eq q hq).le) p hp)
      (hH_harm.subharmonicOn.le_of_le_sphere hH_cont hrefl_harm hrefl_cont
        (fun q hq ↦ (hsph_eq q hq).ge) p hp)
  have hH_deriv_zero : ∀ x ∈ Ioo (-R) R, deriv (fun y : ℝ ↦ H (toPlanar x y)) 0 = 0 :=
    fun x hx ↦ deriv_planar_zero_of_even hH_harm hH_even hx
  let Kpos : Set PlanarEuc := upperHalfClosedDisk R
  have hKpos_comp : IsCompact Kpos := isCompact_upperHalfClosedDisk R
  have hKpos_closure : closure (interior Kpos) = Kpos := by
    apply Subset.antisymm (hKpos_comp.isClosed.closure_subset_iff.mpr interior_subset)
    intro p hp
    rw [mem_closure_iff_seq_limit]
    let u : ℕ → PlanarEuc := fun n ↦
      let t : ℝ := 1 / (n + 2 : ℝ)
      toPlanar ((1 - t) * p.ofLp.1) ((1 - t) * p.ofLp.2 + t * (R / 2))
    have ht_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    refine ⟨u, fun n ↦ ?_, ?_⟩
    · rw [interior_upperHalfClosedDisk hR_pos]
      have ht_pos : 0 < (1 : ℝ) / (n + 2 : ℝ) := by positivity
      have ht_lt1 : (1 : ℝ) / (n + 2 : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [show (0 : ℝ) ≤ n by positivity]
      have heq_vec : u n = (1 - (1 : ℝ) / (n + 2 : ℝ)) • p +
          ((1 : ℝ) / (n + 2 : ℝ)) • toPlanar 0 (R / 2) := by
        apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
        ext <;> simp [u, toPlanar]
      have htop_norm : ‖toPlanar 0 (R / 2)‖ = R / 2 := by
        rw [WithLp.prod_norm_eq_add (by norm_num)]
        change (|(0 : ℝ)| ^ ENNReal.toReal 2 + |(R / 2)| ^ ENNReal.toReal 2) ^
          (1 / ENNReal.toReal 2) = R / 2
        rw [abs_zero, ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two,
          zero_pow (by norm_num : 2 ≠ 0), zero_add, ← Real.sqrt_eq_rpow,
          Real.sqrt_sq (abs_nonneg _), abs_of_pos (half_pos hR_pos)]
      refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
      · calc ‖u n‖ ≤ ‖(1 - (1 : ℝ) / (n + 2 : ℝ)) • p‖ +
              ‖((1 : ℝ) / (n + 2 : ℝ)) • toPlanar 0 (R / 2)‖ := by {
            rw [heq_vec]; exact norm_add_le _ _ }
          _ = (1 - (1 : ℝ) / (n + 2 : ℝ)) * ‖p‖ + ((1 : ℝ) / (n + 2 : ℝ)) * (R / 2) := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg ht_pos.le, htop_norm]
          _ ≤ (1 - (1 : ℝ) / (n + 2 : ℝ)) * R + ((1 : ℝ) / (n + 2 : ℝ)) * (R / 2) := by
            gcongr; exact mem_closedBall_zero_iff.mp hp.1
          _ < R := by nlinarith [hR_pos, ht_pos]
      · rw [mem_ofPred_eq]; dsimp only [u, toPlanar]
        have h1 : 0 ≤ (1 - (1 : ℝ) / (n + 2 : ℝ)) * p.ofLp.2 := mul_nonneg (by linarith) hp.2
        have h2 : 0 < ((1 : ℝ) / (n + 2 : ℝ)) * (R / 2) := mul_pos ht_pos (half_pos hR_pos)
        linarith
    · have hcont_seg : Continuous (fun t : ℝ ↦ (1 - t) • p + t • toPlanar 0 (R / 2)) := by
        fun_prop
      have heq_u : u = fun n : ℕ ↦
          (1 - (1 : ℝ) / (n + 2 : ℝ)) • p + ((1 : ℝ) / (n + 2 : ℝ)) • toPlanar 0 (R / 2) := by
        ext n; apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
        ext <;> simp [u, toPlanar]
      rw [heq_u]
      simpa [Function.comp_def] using (hcont_seg.tendsto 0).comp ht_lim
  have hW_eq_H : ∀ p ∈ Kpos, W_pl p = H p := by
    suffices hle_both : ∀ ε > 0, ∀ p ∈ Kpos, W_pl p - H p ≤ ε * R ∧ H p - W_pl p ≤ ε * R by
      intro p hp
      have hlim : Tendsto (fun ε : ℝ ↦ ε * R) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ ↦ ε * R) := by fun_prop
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
      have h1 : W_pl p - H p ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (hle_both ε hε p hp).1)
      have h2 : H p - W_pl p ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (hle_both ε hε p hp).2)
      linarith
    intro ε hε
    have hy_harm : HarmonicOnNhd (fun p : PlanarEuc ↦ ε * p.ofLp.2) (interior Kpos) := by
      let L : PlanarEuc →L[ℝ] ℝ := ε • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap)
      have hlin : (fun p : PlanarEuc ↦ ε * p.ofLp.2) = L := by ext p; simp [L, smul_eq_mul]
      have hfd_const : fderiv ℝ L = fun _ ↦ L := funext fun _ ↦ L.fderiv
      rw [hlin]; intro p _
      refine ⟨L.contDiff.contDiffAt, ?_⟩
      filter_upwards with q
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply planarOrthonormalBasis
        (by rw [hfd_const]; exact differentiableAt_const L)]
      simp
    have hstep : ∀ (U : PlanarEuc → ℝ),
        ContinuousOn U Kpos → HarmonicOnNhd U (interior Kpos) →
        (∀ x ∈ Ioo (-R) R, Tendsto (fun y : ℝ ↦ (U (toPlanar x y) - U (toPlanar x 0)) / y)
          (𝓝[>] 0) (𝓝 0)) →
        (∀ p ∈ Metric.sphere (0 : PlanarEuc) R ∩ {p : PlanarEuc | 0 ≤ p.ofLp.2}, U p = 0) →
        ∀ p ∈ Kpos, U p ≤ ε * R := by
      intro U hU_cont hU_harm hU_bdry hU_sphere p hp
      let D : PlanarEuc → ℝ := fun q ↦ U q + ε * q.ofLp.2
      have hD_cont : ContinuousOn D Kpos :=
        hU_cont.add (continuous_const.mul
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous.snd).continuousOn
      have hD_harm : HarmonicOnNhd D (interior Kpos) := hU_harm.add hy_harm
      have hfr_comp : IsCompact (frontier Kpos) :=
        hKpos_comp.isClosed.frontier_eq ▸ hKpos_comp.diff isOpen_interior
      have hfr_ne : (frontier Kpos).Nonempty := by
        refine ⟨0, ?_⟩
        rw [hKpos_comp.isClosed.frontier_eq, interior_upperHalfClosedDisk hR_pos]
        exact ⟨⟨Metric.mem_closedBall_self hR_pos.le, by simp⟩, fun h ↦ by simp at h⟩
      obtain ⟨q₀, hq₀_fr, hq₀_max_fr⟩ := hfr_comp.exists_isMaxOn hfr_ne
        (hD_cont.mono (frontier_subset_closure.trans_eq hKpos_comp.isClosed.closure_eq))
      have hInt_b : Bornology.IsBounded (interior Kpos) :=
        (Metric.isBounded_closedBall (x := (0 : PlanarEuc)) (r := R)).subset
          (interior_subset.trans inter_subset_left)
      have hD_le_q₀ : ∀ q ∈ Kpos, D q ≤ D q₀ := by
        intro q hq; rw [← hKpos_closure] at hq
        refine hD_harm.subharmonicOn.le_of_le_frontier isOpen_interior hInt_b
          (by rwa [hKpos_closure]) (harmonicOnNhd_const (D q₀))
          continuousOn_const (fun z hz ↦ ?_) q hq
        rw [frontier_eq_closure_inter_closure, closure_compl, interior_interior,
          hKpos_closure] at hz
        exact show D z ≤ D q₀ from hq₀_max_fr (hKpos_comp.isClosed.frontier_eq.symm ▸ hz)
      rcases frontier_upperHalfClosedDisk_subset hR_pos hq₀_fr with hsph | ⟨hq₀_ball, hq₀_y⟩
      · have hq₀_le : q₀.ofLp.2 ≤ R := by
          have h1 := (le_abs_self q₀.ofLp.2).trans (abs_snd_le_norm_planar q₀)
          have hnorm_q₀ : ‖q₀‖ = R := by
            have hs := Metric.mem_sphere.mp hsph.1; rwa [dist_zero_right] at hs
          rwa [hnorm_q₀] at h1
        calc U p ≤ D p := le_add_of_nonneg_right (mul_nonneg hε.le hp.2)
          _ ≤ D q₀ := hD_le_q₀ p hp
          _ = 0 + ε * q₀.ofLp.2 := by dsimp only [D]; rw [hU_sphere q₀ hsph]
          _ ≤ ε * R := by nlinarith [hε]
      · exfalso
        have hx₀_lt : |q₀.ofLp.1| < R := (abs_fst_le_norm_planar q₀).trans_lt hq₀_ball
        have hq₀_eq : q₀ = toPlanar q₀.ofLp.1 0 :=
          congrArg (WithLp.toLp 2) (Prod.ext rfl hq₀_y)
        have hd_lim :
            Tendsto (fun y : ℝ ↦ (D (toPlanar q₀.ofLp.1 y) - D (toPlanar q₀.ofLp.1 0)) / y)
              (𝓝[>] 0) (𝓝 ε) := by
          refine (((hU_bdry q₀.ofLp.1 (abs_lt.mp hx₀_lt)).add_const ε).congr' ?_).trans_eq
            (by simp)
          filter_upwards [self_mem_nhdsWithin] with y hy
          have hy_ne : y ≠ 0 := (mem_Ioi.mp hy).ne'
          dsimp only [D, toPlanar]; field_simp [hy_ne]; ring
        have hsmall_ev : ∀ᶠ y : ℝ in 𝓝[>] 0, toPlanar q₀.ofLp.1 y ∈ Kpos := by
          have hcont_line : Continuous (fun y : ℝ ↦ toPlanar q₀.ofLp.1 y) :=
            (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.comp
              (continuous_const.prodMk continuous_id)
          have hp₀_ball : toPlanar q₀.ofLp.1 0 ∈ Metric.ball (0 : PlanarEuc) R := by
            rw [← hq₀_eq, mem_ball_zero_iff]; exact hq₀_ball
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds ((hcont_line.continuousAt (x := 0)).preimage_mem_nhds
              (Metric.isOpen_ball.mem_nhds hp₀_ball))] with y hy hy_ball
          exact ⟨Metric.ball_subset_closedBall hy_ball, (mem_Ioi.mp hy).le⟩
        obtain ⟨y, hy_pos, hy_mem, hy_gt⟩ := Filter.Eventually.exists
          (Filter.inter_mem self_mem_nhdsWithin
            (Filter.inter_mem hsmall_ev (hd_lim.eventually (lt_mem_nhds hε))))
        dsimp only [mem_ofPred_eq] at hy_mem hy_gt
        have hle0 : (D (toPlanar q₀.ofLp.1 y) - D (toPlanar q₀.ofLp.1 0)) / y ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (by rw [← hq₀_eq]; exact hD_le_q₀ _ hy_mem)) (mem_Ioi.mp hy_pos).le
        linarith
    have hWH_cont : ContinuousOn (fun q : PlanarEuc ↦ W_pl q - H q) Kpos :=
      (hW_cont.mono inter_subset_right).sub (hH_cont.mono inter_subset_left)
    have hWH_harm : HarmonicOnNhd (fun q : PlanarEuc ↦ W_pl q - H q) (interior Kpos) := by
      rw [interior_upperHalfClosedDisk hR_pos]
      exact (hW_harm.mono inter_subset_right).sub (hH_harm.mono inter_subset_left)
    have hWH_bdry : ∀ x ∈ Ioo (-R) R,
        Tendsto (fun y : ℝ ↦ ((W_pl (toPlanar x y) - H (toPlanar x y)) -
          (W_pl (toPlanar x 0) - H (toPlanar x 0))) / y) (𝓝[>] 0) (𝓝 0) := by
      intro x hx
      have h1 := hW_bdry_deriv x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h2 : Tendsto (fun y : ℝ ↦ (H (toPlanar x y) - H (toPlanar x 0)) / y)
          (𝓝[>] 0) (𝓝 0) := by
        have hp₀ : toPlanar x 0 ∈ Metric.ball (0 : PlanarEuc) R := by
          rw [mem_ball_zero_iff, WithLp.prod_norm_eq_add (by norm_num)]
          change (|x| ^ ENNReal.toReal 2 + |(0 : ℝ)| ^ ENNReal.toReal 2) ^
            (1 / ENNReal.toReal 2) < R
          rw [abs_zero, ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two,
            zero_pow (by norm_num : 2 ≠ 0), add_zero, ← Real.sqrt_eq_rpow,
            Real.sqrt_sq (abs_nonneg x)]
          exact abs_lt.mpr hx
        have hH_cd : ContDiffAt ℝ ∞ H (toPlanar x 0) :=
          (InnerProductSpace.HarmonicAt.analyticAt (hH_harm (toPlanar x 0) hp₀)).contDiffAt
        have hline : ContDiff ℝ ⊤ (fun y : ℝ ↦ toPlanar x y) :=
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff.comp
            (contDiff_const.prodMk contDiff_id)
        have hdiff := ((hH_cd.comp (0 : ℝ) (hline.contDiffAt.of_le le_top)).differentiableAt
          (by simp)).hasDerivAt
        change HasDerivAt (fun y ↦ H (toPlanar x y))
          (deriv (fun y ↦ H (toPlanar x y)) 0) 0 at hdiff
        rw [hH_deriv_zero x hx] at hdiff
        simpa [div_eq_inv_mul] using hdiff.tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 fun y (hy : y ∈ Ioi (0 : ℝ)) ↦
            mem_compl_singleton_iff.mpr (mem_Ioi.mp hy).ne')
      refine ((h1.sub h2).congr' ?_).trans_eq (by simp)
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy_ne : y ≠ 0 := (mem_Ioi.mp hy).ne'
      dsimp only [W_pl, toPlanar]; field_simp [hy_ne]; ring
    have hWH_sph : ∀ p ∈ Metric.sphere (0 : PlanarEuc) R ∩ {p : PlanarEuc | 0 ≤ p.ofLp.2},
        W_pl p - H p = 0 := by
      intro p hp; rw [hH_sphere hp.1]; dsimp only [W_pl, What]; rw [abs_of_nonneg hp.2, sub_self]
    have hHW_cont : ContinuousOn (fun q : PlanarEuc ↦ H q - W_pl q) Kpos :=
      (hH_cont.mono inter_subset_left).sub (hW_cont.mono inter_subset_right)
    have hHW_harm : HarmonicOnNhd (fun q : PlanarEuc ↦ H q - W_pl q) (interior Kpos) := by
      rw [interior_upperHalfClosedDisk hR_pos]
      exact (hH_harm.mono inter_subset_left).sub (hW_harm.mono inter_subset_right)
    intro p hp
    refine ⟨hstep _ hWH_cont hWH_harm hWH_bdry hWH_sph p hp,
      hstep _ hHW_cont hHW_harm
        (fun x hx ↦ ((hWH_bdry x hx).neg.congr' (Eventually.of_forall fun y ↦ by ring)).trans_eq
          (by simp))
        (fun q hq ↦ by have := hWH_sph q hq; linarith) p hp⟩
  have hunif_half : TendstoUniformlyOn
      (fun y x ↦ (f x - cauchyPoissonSemigroup1D 0 f x y) / y) h (𝓝[>] 0)
      (Icc (-R / 2) (R / 2)) := by
    have hbox_ball : ∀ x ∈ Icc (-R / 2) (R / 2), ∀ y ∈ Icc (0 : ℝ) (R / 2),
        toPlanar x y ∈ Metric.ball (0 : PlanarEuc) R := by
      intro x hx y hy
      rw [mem_ball_zero_iff, WithLp.prod_norm_eq_add (by norm_num)]
      change (|x| ^ ENNReal.toReal 2 + |y| ^ ENNReal.toReal 2) ^ (1 / ENNReal.toReal 2) < R
      have hx_abs : |x| ≤ R / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have hy_abs : |y| ≤ R / 2 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
      have hx_sq : |x| ^ 2 ≤ (R / 2) ^ 2 := by nlinarith [abs_nonneg x]
      have hy_sq : |y| ^ 2 ≤ (R / 2) ^ 2 := by nlinarith [abs_nonneg y]
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two, ← Real.sqrt_eq_rpow]
      refine (Real.sqrt_le_sqrt (x := |x| ^ 2 + |y| ^ 2)
        (y := (R / 2) ^ 2 + (R / 2) ^ 2) (by linarith)).trans_lt ?_
      calc Real.sqrt ((R / 2) ^ 2 + (R / 2) ^ 2)
          < Real.sqrt (R ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hR_pos])
        _ = R := Real.sqrt_sq hR_pos.le
    let Hy : ℝ × ℝ → ℝ := fun q ↦ deriv (fun s ↦ H (toPlanar q.1 s)) q.2
    have hHy_cont : ContinuousOn Hy (Icc (-R / 2) (R / 2) ×ˢ Icc 0 (R / 2)) := by
      have hH_cd2 : ContDiffOn ℝ 2 H (Metric.ball (0 : PlanarEuc) R) := hH_harm.contDiffOn
      have hmap_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ toPlanar q.1 q.2) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff.comp
          (contDiff_fst.prodMk contDiff_snd)
      have hcd_at : ∀ x ∈ Icc (-R / 2) (R / 2), ∀ y ∈ Icc (0 : ℝ) (R / 2),
          ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ H (toPlanar q.1 q.2)) (x, y) := fun x hx y hy ↦
        (hH_cd2.contDiffAt (Metric.isOpen_ball.mem_nhds
          (hbox_ball x hx y hy))).comp (x, y) hmap_cd.contDiffAt
      have hfd_cont : ContinuousOn
          (fun q : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ H (toPlanar q.1 q.2)) q (0, 1))
          (Icc (-R / 2) (R / 2) ×ˢ Icc 0 (R / 2)) := fun ⟨x₀, y₀⟩ hxy₀ ↦
        ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous.continuousAt.comp
          ((hcd_at x₀ hxy₀.1 y₀ hxy₀.2).fderiv_right
            (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).continuousAt).continuousWithinAt
      refine hfd_cont.congr fun ⟨x, y⟩ hxy ↦ ?_
      have hemb : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
      exact (HasFDerivAt.comp_hasDerivAt y
        ((hcd_at x hxy.1 y hxy.2).differentiableAt (by norm_num)).hasFDerivAt hemb).deriv
    have hunif_Hy := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hHy_cont)
    have hunif_P := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (hP_cont_all.continuousOn (s := Icc (-R / 2) (R / 2) ×ˢ Icc 0 (R / 2))))
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁_Hy⟩ := hunif_Hy (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hδ₂_P⟩ := hunif_P (ε / 2) (half_pos hε)
    filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hR_pos) (lt_min hδ₁ hδ₂))] with y hy x hx
    have hy_pos : 0 < y := hy.1
    have hy_le_half : y ≤ R / 2 := hy.2.le.trans (min_le_left _ _)
    have hx_mem_R : x ∈ Ioo (-R) R := ⟨by linarith [hx.1, hR_pos], by linarith [hx.2, hR_pos]⟩
    have hx_mem_2R : x ∈ Ioo (-2 * R) (2 * R) :=
      ⟨by linarith [hx.1, hR_pos], by linarith [hx.2, hR_pos]⟩
    have hH_diff_Icc : DifferentiableOn ℝ (fun s ↦ H (toPlanar x s)) (Icc 0 y) := by
      intro s hs
      have hH_cd_at : ContDiffAt ℝ ∞ H (toPlanar x s) := (InnerProductSpace.HarmonicAt.analyticAt
        (hH_harm (toPlanar x s) (hbox_ball x hx s ⟨hs.1, hs.2.trans hy_le_half⟩))).contDiffAt
      have hline : ContDiff ℝ ⊤ (fun r : ℝ ↦ toPlanar x r) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff.comp
          (contDiff_const.prodMk contDiff_id)
      exact ((hH_cd_at.comp s (hline.contDiffAt.of_le le_top)).differentiableAt
        (by simp)).differentiableWithinAt
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (fun s ↦ H (toPlanar x s)) hy_pos
      hH_diff_Icc.continuousOn (hH_diff_Icc.mono Ioo_subset_Icc_self)
    have hH_quot_lt : |(H (toPlanar x y) - H (toPlanar x 0)) / y| < ε / 2 := by
      rw [sub_zero] at hξ_eq
      rw [← hξ_eq, ← sub_zero (deriv (fun s ↦ H (toPlanar x s)) ξ),
        ← hH_deriv_zero x hx_mem_R, ← Real.dist_eq]
      have hdist_ξ : dist (x, ξ) (x, 0) < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero,
          abs_of_pos hξ_mem.1]
        exact max_lt hδ₁ (hξ_mem.2.trans (hy.2.trans_le ((min_le_right _ _).trans
          (min_le_left _ _))))
      exact hδ₁_Hy (x, ξ) ⟨hx, ⟨hξ_mem.1.le, hξ_mem.2.le.trans hy_le_half⟩⟩
        (x, 0) ⟨hx, ⟨le_rfl, (half_pos hR_pos).le⟩⟩ hdist_ξ
    have hbump_one : bump x = 1 := bump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (abs_lt.mpr ⟨by linarith [hx_mem_2R.1], hx_mem_2R.2⟩).le)
    have hPx0 : P x 0 = -h x := by simp [P, cauchyPoissonSemigroup1D_self, g₀, hbump_one]
    have hN_quot_lt : |(N x y - N x 0) / y - (-h x)| < ε / 2 := by
      have hc : Continuous (fun r : ℝ ↦ P x r) :=
        hP_cont_all.comp (continuous_const.prodMk continuous_id)
      have hN_diff : N x y - N x 0 = ∫ r in (0 : ℝ)..y, P x r := by
        dsimp only [N]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable a 0) (hc.intervalIntegrable 0 y)]; ring
      have hconst_int : ∫ _ in (0 : ℝ)..y, (-h x) = y * (-h x) := by simp
      rw [hN_diff, div_sub' hy_pos.ne', ← hconst_int,
        ← intervalIntegral.integral_sub (hc.intervalIntegrable 0 y)
          (continuous_const.intervalIntegrable 0 y),
        abs_div, abs_of_pos hy_pos, div_lt_iff₀ hy_pos]
      have hstrict : ∀ r ∈ Icc 0 y, |P x r - (-h x)| < ε / 2 := by
        intro r hr
        have hdist_r : dist (x, r) (x, 0) < δ₂ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero,
            abs_of_nonneg hr.1]
          exact max_lt hδ₂
            (hr.2.trans_lt (hy.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
        have hd := hδ₂_P (x, r) ⟨hx, ⟨hr.1, hr.2.trans hy_le_half⟩⟩
          (x, 0) ⟨hx, ⟨le_rfl, (half_pos hR_pos).le⟩⟩ hdist_r
        dsimp only [Function.uncurry] at hd
        rwa [Real.dist_eq, hPx0] at hd
      obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hy_pos.le⟩
        ((hc.sub continuous_const).abs.continuousOn (s := Icc 0 y))
      calc |∫ r in (0 : ℝ)..y, (P x r - (-h x))|
          = ‖∫ r in (0 : ℝ)..y, (P x r - (-h x))‖ := (Real.norm_eq_abs _).symm
        _ ≤ |P x r₀ - (-h x)| * |y - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
              rw [uIoc_of_le hy_pos.le] at hr; rw [Real.norm_eq_abs]; exact hr₀_max ⟨hr.1.le, hr.2⟩
        _ = |P x r₀ - (-h x)| * y := by rw [sub_zero, abs_of_pos hy_pos]
        _ < (ε / 2) * y := mul_lt_mul_of_pos_right (hstrict r₀ hr₀_mem) hy_pos
    have hxy_Kpos : toPlanar x y ∈ Kpos :=
      ⟨Metric.ball_subset_closedBall (hbox_ball x hx y ⟨hy_pos.le, hy_le_half⟩), hy_pos.le⟩
    have hx0_Kpos : toPlanar x 0 ∈ Kpos :=
      ⟨Metric.ball_subset_closedBall (hbox_ball x hx 0 ⟨le_rfl, (half_pos hR_pos).le⟩),
        show (0 : ℝ) ≤ (toPlanar x 0).ofLp.2 by simp [toPlanar]⟩
    have hdiff_id : h x - (f x - cauchyPoissonSemigroup1D 0 f x y) / y =
        ((H (toPlanar x y) - H (toPlanar x 0)) / y) + ((N x y - N x 0) / y - (-h x)) := by
      have h1 : Wtilde x y - Wtilde x 0 =
          (cauchyPoissonSemigroup1D 0 f x y - f x) - (N x y - N x 0) := by
        dsimp only [Wtilde]; rw [cauchyPoissonSemigroup1D_self]; ring
      rw [← hW_eq_H (toPlanar x y) hxy_Kpos, ← hW_eq_H (toPlanar x 0) hx0_Kpos]
      dsimp only [W_pl, toPlanar]
      rw [h1]; field_simp [hy_pos.ne']; ring
    rw [Real.dist_eq, hdiff_id]
    linarith [abs_add_le ((H (toPlanar x y) - H (toPlanar x 0)) / y)
      ((N x y - N x 0) / y - (-h x))]
  exact hunif_half.mono hK_sub

private lemma abs_secondDiff_le_of_iteratedDeriv_two_le {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {x h M : ℝ} (hh : 0 ≤ h) (hM : ∀ z ∈ Icc (x - h) (x + h), |iteratedDeriv 2 g z| ≤ M) :
    |g (x + h) + g (x - h) - 2 * g x| ≤ M * h ^ 2 := by
  have hstep : ∀ (u : ℝ → ℝ), ContDiff ℝ 2 u →
      (∀ z ∈ Icc (x - h) (x + h), iteratedDeriv 2 u z ≤ M) →
      u (x + h) + u (x - h) - 2 * u x ≤ M * h ^ 2 := by
    intro u hu huM
    have hu1 : ContDiff ℝ (1 + 1) u := by norm_num; exact hu
    have hdf : Differentiable ℝ u := (contDiff_succ_iff_deriv.mp hu1).1
    have hdd : Differentiable ℝ (deriv u) :=
      (contDiff_succ_iff_deriv.mp hu1).2.2.differentiable (by norm_num)
    have hit2 : iteratedDeriv 2 u = deriv (deriv u) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    let φ : ℝ → ℝ := fun s ↦ u (x + s) + u (x - s) - 2 * u x - M * s ^ 2
    let ψ : ℝ → ℝ := fun s ↦ deriv u (x + s) - deriv u (x - s) - 2 * M * s
    have hdφ : ∀ s, HasDerivAt φ (ψ s) s := fun s ↦ by
      have h1 : HasDerivAt (fun t ↦ u (x + t)) (deriv u (x + s)) s :=
        ((hdf (x + s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_add x)).congr_deriv (mul_one _)
      have h2 : HasDerivAt (fun t ↦ u (x - t)) (-deriv u (x - s)) s :=
        ((hdf (x - s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub x)).congr_deriv
          (mul_neg_one _)
      have h3 : HasDerivAt (fun t ↦ M * t ^ 2) (2 * M * s) s :=
        (((hasDerivAt_id' s).pow 2).const_mul M).congr_deriv (by simp; ring)
      exact (((h1.add h2).sub_const (2 * u x)).sub h3).congr_deriv (by ring)
    have hdψ : ∀ s, HasDerivAt ψ (deriv (deriv u) (x + s) + deriv (deriv u) (x - s) - 2 * M) s :=
      fun s ↦ by
        have h1 : HasDerivAt (fun t ↦ deriv u (x + t)) (deriv (deriv u) (x + s)) s :=
          ((hdd (x + s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_add x)).congr_deriv
            (mul_one _)
        have h2 : HasDerivAt (fun t ↦ deriv u (x - t)) (-deriv (deriv u) (x - s)) s :=
          ((hdd (x - s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub x)).congr_deriv
            (mul_neg_one _)
        have h3 : HasDerivAt (fun t ↦ 2 * M * t) (2 * M) s :=
          ((hasDerivAt_id' s).const_mul (2 * M)).congr_deriv (by ring)
        exact ((h1.sub h2).sub h3).congr_deriv (by ring)
    have hψ_anti : AntitoneOn ψ (Icc 0 h) := antitoneOn_of_deriv_nonpos (convex_Icc 0 h)
      (fun s _ ↦ (hdψ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hdψ s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        have hs' := interior_subset hs; rw [(hdψ s).deriv, ← hit2]
        linarith [huM (x + s) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩,
          huM (x - s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩]
    have hφ_anti : AntitoneOn φ (Icc 0 h) := antitoneOn_of_deriv_nonpos (convex_Icc 0 h)
      (fun s _ ↦ (hdφ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hdφ s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        have hs' := interior_subset hs; rw [(hdφ s).deriv]
        have hle := hψ_anti ⟨le_rfl, hh⟩ hs' hs'.1
        have hψ0 : ψ 0 = 0 := by simp [ψ]
        rwa [hψ0] at hle
    have hle := hφ_anti ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ hh
    rw [show φ 0 = 0 by simp [φ]; ring] at hle; dsimp only [φ] at hle; linarith
  refine abs_le.mpr ⟨?_, hstep g hg fun z hz ↦ le_of_abs_le (hM z hz)⟩
  have hneg := hstep (-g) hg.neg fun z hz ↦ by
    have hdn : deriv (-g) = -deriv g := funext fun _ ↦ deriv.neg
    have hit_eq : iteratedDeriv 2 g z = deriv (deriv g) z := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hdn, deriv.neg,
      ← hit_eq]
    exact neg_le.mpr (abs_le.mp (hM z hz)).1
  simp only [Pi.neg_apply] at hneg; linarith

private lemma exists_bound_and_tail_of_hasCompactSupport {η : ℝ → ℝ} (hη_cont : Continuous η)
    (hη_supp : HasCompactSupport η) :
    ∃ M B : ℝ, 1 ≤ M ∧ 0 ≤ B ∧ (∀ z : ℝ, M < |z| → η z = 0) ∧
      (∀ z : ℝ, |η z| ≤ B) ∧ MemCauchyTail1D η := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hη_supp.isBounded
  let M : ℝ := max R₀ 1
  have hη_zero : ∀ z : ℝ, M < |z| → η z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hb := hR₀ hmem; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb
      linarith [hb.trans (le_max_left R₀ 1)]
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hη_cont.continuousOn (s := Icc (-M) M))
  have hη_bdd : ∀ z : ℝ, |η z| ≤ max B₀ 0 := fun z ↦ by
    rcases le_or_gt |z| M with hz | hz
    · exact (hB₀ z (abs_le.mp hz)).trans (le_max_left _ _)
    · rw [hη_zero z hz, abs_zero]; exact le_max_right _ _
  exact ⟨M, max B₀ 0, le_max_right R₀ 1, le_max_right _ _, hη_zero, hη_bdd,
    MemCauchyTail1D.of_bounded hη_cont.aestronglyMeasurable hη_bdd⟩

private lemma exists_cauchyTail_bound_truncHalfLaplacian1D_of_hasCompactSupport {η : ℝ → ℝ}
    (hη_cd : ContDiff ℝ 2 η) (hη_supp : HasCompactSupport η) :
    ∃ C ≥ 0, ∀ s > 0, ∀ x : ℝ, |truncHalfLaplacian1D s η x| ≤ C / (1 + x ^ 2) := by
  obtain ⟨M, B, hM_ge1, hB_nn, hη_zero, hη_bdd, hη_tail⟩ :=
    exists_bound_and_tail_of_hasCompactSupport hη_cd.continuous hη_supp
  have hit2_cont : Continuous (iteratedDeriv 2 η) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hη1 : ContDiff ℝ (1 + 1) η := by norm_num; exact hη_cd
    exact (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hη1).2.2).2
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hit2_cont.continuousOn (s := Icc (-(2 * M + 1)) (2 * M + 1)))
  let C_near : ℝ := Real.pi⁻¹ * (max B₂ 0 + 4 * B) * (1 + 4 * M ^ 2)
  let C_far : ℝ := 5 * Real.pi⁻¹ * ((2 * M) * B)
  refine ⟨max C_near C_far, le_trans (by positivity) (le_max_right _ _), fun s hs x ↦ ?_⟩
  rcases le_or_gt |x| (2 * M) with hx_near | hx_far
  · rw [truncHalfLaplacian1D_eq_neg_pi_inv_mul_integral_Ioi hs
      (hη_tail.integrableOn_pvExterior1D x hs)]
    let D2 : ℝ → ℝ := fun h ↦ (η (x + h) + η (x - h) - 2 * η x) / h ^ 2
    have hsd_int : IntegrableOn D2 (Ioi 0) volume :=
      ContDiff.integrableOn_secondDiff_of_memCauchyTail1D hη_cd hη_tail x
    have hrpow : ∀ h ∈ Ioi (1 : ℝ), (h ^ 2)⁻¹ = h ^ (-2 : ℝ) := fun h hh ↦ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (zero_lt_one.trans hh).le,
        Real.rpow_natCast]
    have hinv1 : ∫ h in Ioi (1 : ℝ), (h ^ 2)⁻¹ = 1 := by
      rw [setIntegral_congr_fun measurableSet_Ioi hrpow,
        integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]; norm_num
    have hinv_int : IntegrableOn (fun h : ℝ ↦ (4 * B) * (h ^ 2)⁻¹) (Ioi 1) volume :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr_fun
        (fun h hh ↦ (hrpow h hh).symm) measurableSet_Ioi).const_mul _
    have hIoi1_norm : ∫ h in Ioi 1, ‖D2 h‖ ≤ 4 * B := by
      calc ∫ h in Ioi 1, ‖D2 h‖ ≤ ∫ h in Ioi 1, (4 * B) * (h ^ 2)⁻¹ := by
            refine setIntegral_mono_on (hsd_int.mono_set (Ioi_subset_Ioi zero_le_one)).norm
              hinv_int measurableSet_Ioi fun h _ ↦ ?_
            dsimp only [D2]; rw [Real.norm_eq_abs, abs_div, abs_sq, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (sq_nonneg h))
            have h1 := abs_sub (η (x + h) + η (x - h)) (2 * η x)
            have h2 := abs_add_le (η (x + h)) (η (x - h))
            rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1
            linarith [hη_bdd (x + h), hη_bdd (x - h), hη_bdd x]
        _ = 4 * B := by rw [integral_const_mul, hinv1, mul_one]
    have hsd_le : |∫ h in Ioi s, D2 h| ≤ max B₂ 0 + 4 * B := by
      rcases le_or_gt 1 s with hs1 | hs1
      · calc |∫ h in Ioi s, D2 h| ≤ ∫ h in Ioi s, ‖D2 h‖ := norm_integral_le_integral_norm D2
          _ ≤ ∫ h in Ioi 1, ‖D2 h‖ :=
              setIntegral_mono_set (hsd_int.mono_set (Ioi_subset_Ioi zero_le_one)).norm
                (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Eventually.of_forall fun _ hz ↦ Ioi_subset_Ioi hs1 hz)
          _ ≤ 4 * B := hIoi1_norm
          _ ≤ max B₂ 0 + 4 * B := le_add_of_nonneg_left (le_max_right _ _)
      · have hsplit : ∫ h in Ioi s, D2 h = (∫ h in Ioc s 1, D2 h) + ∫ h in Ioi 1, D2 h := by
          rw [← Ioc_union_Ioi_eq_Ioi hs1.le]
          exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
            (hsd_int.mono_set (Ioc_subset_Ioc_left hs.le |>.trans Ioc_subset_Ioi_self))
            (hsd_int.mono_set (Ioi_subset_Ioi zero_le_one))
        have hIoc_le : |∫ h in Ioc s 1, D2 h| ≤ max B₂ 0 := by
          have hbound : ∀ h ∈ Ioc s 1, ‖D2 h‖ ≤ max B₂ 0 := fun h hh ↦ by
            have hh_pos : 0 < h := hs.trans hh.1
            dsimp only [D2]; rw [Real.norm_eq_abs, abs_div, abs_sq,
              div_le_iff₀ (sq_pos_of_pos hh_pos)]
            refine abs_secondDiff_le_of_iteratedDeriv_two_le hη_cd hh_pos.le fun z hz ↦ ?_
            have hx_abs := abs_le.mp hx_near
            exact (hB₂ z ⟨by linarith [hx_abs.1, hz.1, hh.2],
              by linarith [hx_abs.2, hz.2, hh.2]⟩).trans (le_max_left _ _)
          have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hbound
          rw [Real.norm_eq_abs, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith [hs1])] at hnorm
          exact hnorm.trans (mul_le_of_le_one_right (le_max_right _ _) (by linarith [hs]))
        have hIoi1_le : |∫ h in Ioi 1, D2 h| ≤ 4 * B :=
          (norm_integral_le_integral_norm _).trans hIoi1_norm
        rw [hsplit]; linarith [abs_add_le (∫ h in Ioc s 1, D2 h) (∫ h in Ioi 1, D2 h)]
    have hx_sq : 1 + x ^ 2 ≤ 1 + 4 * M ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    calc Real.pi⁻¹ * |∫ h in Ioi s, D2 h|
        ≤ Real.pi⁻¹ * (max B₂ 0 + 4 * B) :=
          mul_le_mul_of_nonneg_left hsd_le (inv_nonneg.mpr Real.pi_pos.le)
      _ ≤ C_near / (1 + x ^ 2) := by
          dsimp only [C_near]; rw [le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left hx_sq (by positivity)
      _ ≤ max C_near C_far / (1 + x ^ 2) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hηx : η x = 0 := hη_zero x (by linarith)
    rw [truncHalfLaplacian1D_def, ← integral_indicator (measurableSet_pvExterior1D x s)]
    have hsupp_eq : (pvExterior1D x s).indicator (fun z ↦ (η x - η z) / |x - z| ^ 2) =
        (Icc (-M) M).indicator
          ((pvExterior1D x s).indicator (fun z ↦ (-η z) / |x - z| ^ 2)) := by
      ext z; by_cases hz : z ∈ Icc (-M) M
      · simp [indicator_of_mem hz, hηx]
      · simp [indicator_of_notMem hz, hηx, hη_zero z (lt_of_not_ge fun hle ↦ hz (abs_le.mp hle))]
    rw [hsupp_eq, integral_indicator measurableSet_Icc, abs_mul,
      abs_of_pos (inv_pos.mpr Real.pi_pos)]
    have hbound_Icc : ∀ z ∈ Icc (-M) M,
        ‖(pvExterior1D x s).indicator (fun z ↦ (-η z) / |x - z| ^ 2) z‖ ≤
          5 * B / (1 + x ^ 2) := by
      intro z hz; by_cases hzs : z ∈ pvExterior1D x s
      · rw [indicator_of_mem hzs, Real.norm_eq_abs, abs_div, abs_neg, abs_pow, abs_abs, sq_abs]
        have hz_abs : |z| ≤ M := abs_le.mpr hz
        have hdiff_ge : |x| / 2 ≤ |x - z| := by linarith [abs_sub_abs_le_abs_sub x z]
        have hsq_ge : (1 + x ^ 2) / 5 ≤ (x - z) ^ 2 := by
          have hx2 : 2 < |x| := by linarith
          have hx_sq : 4 ≤ x ^ 2 := by nlinarith [hx2, sq_abs x]
          have h1 : x ^ 2 / 4 ≤ (x - z) ^ 2 := by
            nlinarith [sq_abs x, sq_abs (x - z), abs_nonneg x]
          linarith
        have h15 : (1 + x ^ 2) / 5 ≠ 0 := by positivity
        calc |η z| / (x - z) ^ 2 ≤ B / ((1 + x ^ 2) / 5) :=
              div_le_div₀ hB_nn (hη_bdd z) (by positivity) hsq_ge
          _ = 5 * B / (1 + x ^ 2) := by field_simp [h15]
      · rw [indicator_of_notMem hzs, norm_zero]; positivity
    have hint_Icc :=
      norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Icc_lt_top hbound_Icc
    rw [Real.norm_eq_abs, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)] at hint_Icc
    calc Real.pi⁻¹ * |∫ z in Icc (-M) M,
          (pvExterior1D x s).indicator (fun z ↦ (-η z) / |x - z| ^ 2) z|
        ≤ Real.pi⁻¹ * (5 * B / (1 + x ^ 2) * (M - -M)) :=
          mul_le_mul_of_nonneg_left hint_Icc (inv_nonneg.mpr Real.pi_pos.le)
      _ = C_far / (1 + x ^ 2) := by dsimp only [C_far]; ring
      _ ≤ max C_near C_far / (1 + x ^ 2) :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Distributional symmetry of the principal-value half-Laplacian against `C_c²(ℝ)` test
functions: `∫ x, h x * η x = ∫ x, f x * pvHalfLaplacian1D η x`. -/
theorem integral_pvHalfLaplacian1D_mul_eq_of_hasCompactSupport {f h η : ℝ → ℝ}
    (hcont : Continuous f) (htail : MemCauchyTail1D f) (hh : Continuous h)
    (hf : ∀ x, HasPVHalfLaplacian1DAt f x (h x))
    (hη_cd : ContDiff ℝ 2 η) (hη_supp : HasCompactSupport η) :
    ∫ x, h x * η x = ∫ x, f x * pvHalfLaplacian1D η x := by
  obtain ⟨M, Bη, hM_ge1, hBη_nn, hη_zero, hη_bdd, hη_tail⟩ :=
    exists_bound_and_tail_of_hasCompactSupport hη_cd.continuous hη_supp
  have h_ind_eta : ∀ g : ℝ → ℝ, (fun x ↦ g x * η x) = (Icc (-M) M).indicator (fun x ↦
    g x * η x) := fun g ↦ funext fun x ↦ by
    by_cases hx : x ∈ Icc (-M) M
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, hη_zero x (lt_of_not_ge fun hle ↦ hx (abs_le.mp hle))]
  have hfubini : ∀ y > 0,
      ∫ x, ((f x - cauchyPoissonSemigroup1D 0 f x y) / y) * η x =
        ∫ x, f x * ((η x - cauchyPoissonSemigroup1D 0 η x y) / y) := fun y hy ↦ by
    let K : ℝ × ℝ → ℝ := fun p ↦ cauchyHeatKernel1D (p.1 - p.2) y * f p.2 * η p.1
    have hk_cont : Continuous (fun r : ℝ ↦ cauchyHeatKernel1D r y) :=
      (Continuous.div₀ continuous_const (by fun_prop) fun _ ↦ by positivity).congr
        fun r ↦ (cauchyHeatKernel1D_eq_div hy.ne' r).symm
    have hK_meas : AEStronglyMeasurable K (volume.prod volume) :=
      (((hk_cont.comp (continuous_fst.sub continuous_snd)).mul (hcont.comp continuous_snd)).mul
        (hη_cd.continuous.comp continuous_fst)).aestronglyMeasurable
    let C₁ : ℝ := (y * (2 + 2 * M ^ 2)) / (Real.pi * min (y ^ 2) 1)
    have hK_int : Integrable K (volume.prod volume) := by
      rw [integrable_prod_iff hK_meas]
      refine ⟨Eventually.of_forall fun x ↦
        (integrable_cauchyHeatKernel1D_mul_of_memCauchyTail1D hcont htail hy x).mul_const (η x), ?_⟩
      have hmaj : Integrable (fun x : ℝ ↦ (Icc (-M) M).indicator
            (fun _ ↦ C₁ * (∫ z, |f z / (1 + z ^ 2)|) * Bη) x) volume :=
        (integrableOn_const (C := C₁ * (∫ z, |f z / (1 + z ^ 2)|) * Bη)
          measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
      refine hmaj.mono' hK_meas.norm.integral_prod_right' (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      by_cases hx : x ∈ Icc (-M) M
      · rw [indicator_of_mem hx]
        have hslice_pt : ∀ z : ℝ, ‖K (x, z)‖ ≤ (C₁ * Bη) * ‖f z / (1 + z ^ 2)‖ := fun z ↦ by
          dsimp only [K]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (cauchyHeatKernel1D_pos hy _), abs_div,
            abs_of_pos (by positivity : 0 < 1 + z ^ 2)]
          exact (mul_le_mul (mul_le_mul_of_nonneg_right
            (cauchyHeatKernel1D_sub_le_inv_one_add_sq hy (abs_le.mpr hx)) (abs_nonneg _))
            (hη_bdd x) (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have hcont_s : Continuous (fun z : ℝ ↦ ‖K (x, z)‖) :=
          (((hk_cont.comp ((continuous_const (y := x)).sub continuous_id)).mul hcont).mul
            (continuous_const (y := η x))).norm
        have hslice_int : Integrable (fun z ↦ ‖K (x, z)‖) volume :=
          (htail.integrable.norm.const_mul (C₁ * Bη)).mono' hcont_s.aestronglyMeasurable
            (Eventually.of_forall fun z ↦ by rw [norm_norm]; exact hslice_pt z)
        calc ∫ z, ‖K (x, z)‖
            ≤ ∫ z, (C₁ * Bη) * |f z / (1 + z ^ 2)| :=
              integral_mono hslice_int (htail.integrable.norm.const_mul (C₁ * Bη))
                fun z ↦ (hslice_pt z).trans_eq (by rw [Real.norm_eq_abs])
          _ = C₁ * (∫ z, |f z / (1 + z ^ 2)|) * Bη := by rw [integral_const_mul]; ring
      · rw [indicator_of_notMem hx]
        simp [K, hη_zero x (lt_of_not_ge fun hle ↦ hx (abs_le.mp hle))]
    have hK_left : ∀ x, cauchyPoissonSemigroup1D 0 f x y * η x = ∫ z, K (x, z) := fun x ↦ by
      rw [cauchyPoissonSemigroup1D_of_lt hy, sub_zero, ← integral_mul_const]
    have hK_right : ∀ z, f z * cauchyPoissonSemigroup1D 0 η z y = ∫ x, K (x, z) := fun z ↦ by
      rw [cauchyPoissonSemigroup1D_of_lt hy, sub_zero, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [K]; rw [cauchyHeatKernel1D_sub_comm z x y]; ring
    have hfη_int : Integrable (fun x ↦ f x * η x) volume := by
      rw [h_ind_eta f, integrable_indicator_iff measurableSet_Icc]
      exact (hcont.mul hη_cd.continuous).continuousOn.integrableOn_Icc
    have hlhs_eq : ∫ x, ((f x - cauchyPoissonSemigroup1D 0 f x y) / y) * η x =
        y⁻¹ * ((∫ x, f x * η x) - ∫ x, cauchyPoissonSemigroup1D 0 f x y * η x) := by
      rw [← integral_sub hfη_int (by simp_rw [hK_left]; exact hK_int.integral_prod_left),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only [Pi.sub_apply]; ring
    have hrhs_eq : ∫ x, f x * ((η x - cauchyPoissonSemigroup1D 0 η x y) / y) =
        y⁻¹ * ((∫ x, f x * η x) - ∫ x, f x * cauchyPoissonSemigroup1D 0 η x y) := by
      rw [← integral_sub hfη_int (by simp_rw [hK_right]; exact hK_int.integral_prod_right),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only [Pi.sub_apply]; ring
    rw [hlhs_eq, hrhs_eq]; simp_rw [hK_left, hK_right]; rw [integral_integral_swap hK_int]
  have hlhs_lim : Tendsto (fun y : ℝ ↦ ∫ x, ((f x - cauchyPoissonSemigroup1D 0 f x y) / y) * η x)
      (𝓝[>] 0) (𝓝 (∫ x, h x * η x)) := by
    have hunif := tendstoUniformlyOn_abelPoissonDiffQuot_of_isCompact hcont htail hh hf
      (isCompact_Icc (a := -M) (b := M))
    rw [show (fun y : ℝ ↦ ∫ x, ((f x - cauchyPoissonSemigroup1D 0 f x y) / y) * η x) =
        fun y : ℝ ↦ ∫ x in Icc (-M) M, ((f x - cauchyPoissonSemigroup1D 0 f x y) / y) * η x from
        funext fun y ↦ by conv_lhs => rw [h_ind_eta]; rw [integral_indicator measurableSet_Icc],
      show ∫ x, h x * η x = ∫ x in Icc (-M) M, h x * η x from by
        conv_lhs => rw [h_ind_eta]; rw [integral_indicator measurableSet_Icc],
      Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformlyOn_iff.mp hunif
      (ε / ((2 * M) * Bη + 1)) (by positivity)] with y hy_pos hy_unif
    have hc1 : ContinuousOn (fun x ↦ ((f x - cauchyPoissonSemigroup1D 0 f x y) / y) * η x)
        (Icc (-M) M) := by
      have hP0 := (continuousOn_cauchyPoissonSemigroup1D hcont htail 0).comp
        ((continuous_id.prodMk continuous_const).continuousOn (s := Icc (-M) M)) fun x _ ↦
          ⟨mem_univ x, mem_Ici.mpr (mem_Ioi.mp hy_pos).le⟩
      exact (((hcont.continuousOn.sub hP0).div_const y).mul hη_cd.continuous.continuousOn)
    have hc2 : ContinuousOn (fun x ↦ h x * η x) (Icc (-M) M) :=
      (hh.mul hη_cd.continuous).continuousOn
    rw [Real.dist_eq, ← integral_sub hc1.integrableOn_Icc hc2.integrableOn_Icc,
      show ∫ x in Icc (-M) M, (((f x - cauchyPoissonSemigroup1D 0 f x y) / y) * η x - h x * η x) =
        ∫ x in Icc (-M) M, (((f x - cauchyPoissonSemigroup1D 0 f x y) / y - h x) * η x) from
        setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by ring]
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (C := (ε / ((2 * M) * Bη + 1)) * Bη) measure_Icc_lt_top fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hd := hy_unif x hx; rw [Real.dist_eq, abs_sub_comm] at hd
        exact mul_le_mul hd.le (hη_bdd x) (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)] at hnorm
    calc |∫ x in Icc (-M) M, ((f x - cauchyPoissonSemigroup1D 0 f x y) / y - h x) * η x|
        ≤ ε / ((2 * M) * Bη + 1) * Bη * (M - -M) := hnorm
      _ = ε * (((2 * M) * Bη) / ((2 * M) * Bη + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
      _ = ε := mul_one ε
  obtain ⟨Cη, _, hCη⟩ := exists_cauchyTail_bound_truncHalfLaplacian1D_of_hasCompactSupport
    hη_cd hη_supp
  have hrhs_lim : Tendsto (fun y : ℝ ↦ ∫ x, f x * ((η x - cauchyPoissonSemigroup1D 0 η x y) / y))
      (𝓝[>] 0) (𝓝 (∫ x, f x * pvHalfLaplacian1D η x)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ Cη * |f x / (1 + x ^ 2)|) ?_ ?_ (htail.integrable.norm.const_mul Cη) ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hP0 := (continuousOn_cauchyPoissonSemigroup1D hη_cd.continuous hη_tail 0).comp_continuous
        (continuous_id.prodMk continuous_const) fun x ↦
          ⟨mem_univ x, mem_Ici.mpr (mem_Ioi.mp hy).le⟩
      exact (hcont.mul ((hη_cd.continuous.sub hP0).div_const y)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy_pos : 0 < y := mem_Ioi.mp hy
      obtain ⟨hw_int, hw_one⟩ := integrableOn_and_integral_Ioi_abelWeight hy_pos
      let w : ℝ → ℝ := fun s ↦ 2 * s * y ^ 2 / (y ^ 2 + s ^ 2) ^ 2
      have hw_cont : Continuous w :=
        Continuous.div₀ (by fun_prop) (by fun_prop) fun _ ↦ by positivity
      have hw_nn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ w s := fun s hs ↦
        div_nonneg (mul_nonneg (mul_nonneg two_pos.le hs.le) (sq_nonneg y)) (sq_nonneg _)
      refine Eventually.of_forall fun x ↦ ?_
      have hquot_le : |(η x - cauchyPoissonSemigroup1D 0 η x y) / y| ≤ Cη / (1 + x ^ 2) := by
        rw [abelPoissonDiffQuot_eq_integral_Ioi hη_cd.continuous hη_tail hy_pos x]
        calc |∫ s in Ioi 0, truncHalfLaplacian1D s η x * w s|
            ≤ ∫ s in Ioi 0, ‖truncHalfLaplacian1D s η x * w s‖ :=
              (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
          _ ≤ ∫ s in Ioi 0, (Cη / (1 + x ^ 2)) * w s := by
              have hnorm_le : ∀ s ∈ Ioi (0 : ℝ),
                  ‖truncHalfLaplacian1D s η x * w s‖ ≤ (Cη / (1 + x ^ 2)) * w s := fun s hs ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn s hs)]
                exact mul_le_mul_of_nonneg_right (hCη s hs x) (hw_nn s hs)
              refine setIntegral_mono_on ?_ (hw_int.const_mul _) measurableSet_Ioi hnorm_le
              exact (hw_int.const_mul (Cη / (1 + x ^ 2))).mono'
                (((continuousOn_truncHalfLaplacian1D_Ioi hη_cd.continuous hη_tail x).mul
                  hw_cont.continuousOn).norm.aestronglyMeasurable measurableSet_Ioi)
                (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ by
                  rw [norm_norm]; exact hnorm_le s hs)
          _ = Cη / (1 + x ^ 2) := by rw [integral_const_mul, hw_one, mul_one]
      rw [Real.norm_eq_abs, abs_mul, abs_div (f x), abs_of_pos (by positivity : 0 < 1 + x ^ 2)]
      exact (mul_le_mul_of_nonneg_left hquot_le (abs_nonneg _)).trans_eq (by ring)
    · refine Eventually.of_forall fun x ↦ ?_
      exact (tendsto_abelPoissonDiffQuot hη_cd.continuous hη_tail
        (ContDiff.hasPVHalfLaplacian1DAt_of_memCauchyTail1D hη_cd hη_tail x)).const_mul (f x)
  exact tendsto_nhds_unique (hlhs_lim.congr' (by
    filter_upwards [self_mem_nhdsWithin] with y hy using hfubini y (mem_Ioi.mp hy))) hrhs_lim

end PaperLib.PDE
end
end
