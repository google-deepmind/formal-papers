module

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SquareRoots
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Extremality of Koebe Rotations, Odd Square-Root Lift, and Möbius Renormalization

This module develops the structural machinery on the normalized univalent class $\mathcal{S}$
(`Complex.IsSchlicht`): univalence, Taylor series, second derivative, and radial slit omission for
the Koebe function and its rotations; the unique odd square-root lift $h \in \mathcal{S}$ with
$h(z)^2 = f(z^2)$ and its exterior schlicht expansion with $b_1 = -f''(0) / 4$; and unit-disc
Möbius renormalization `Complex.moebiusRenorm` with its second-coefficient formula.

## Main declarations

* `Complex.hasDerivAt_rotatedKoebeFun`, `Complex.isSchlicht_rotatedKoebeFun`,
  `Complex.isSchlicht_koebeFun`, `Complex.hasSum_rotatedKoebeFun`,
  `Complex.iteratedDeriv_two_rotatedKoebeFun_zero`,
  `Complex.neg_one_fourth_mul_exp_mul_notMem_image_rotatedKoebeFun`,
  `Complex.neg_one_fourth_notMem_image_koebeFun`: derivative, univalence, Taylor series, second
  coefficient, and radial slit omission for Koebe rotations.
* `Complex.exists_odd_isSchlicht_sq_eq`: unique odd square-root lift in $\mathcal{S}$ and its
  exterior schlicht inversion with $b_1 = -f''(0) / 4$.
* `Complex.moebiusRenorm`, `Complex.moebiusRenorm_def`, `Complex.moebiusRenorm_apply`,
  `Complex.moebiusRenorm_zero_right`, `Complex.isSchlicht_moebiusRenorm`,
  `Complex.iteratedDeriv_two_moebiusRenorm_zero_div_two`: unit-disc Möbius renormalization in
  $\mathcal{S}$ and its second Taylor coefficient.

## References

* Rahim Kargar, Hesam Mahzoon, *Notes on the starlike log--harmonic mappings of order alpha*,
  arXiv:1711.00896 (2017) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology

namespace Complex

/-! ### Extremality of Koebe rotations, odd square-root lift, and Möbius renormalization -/

private lemma one_sub_exp_mul_ne_zero (θ : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - Complex.exp (θ * I) * z ≠ 0 :=
  (isUnit_one_sub_of_norm_lt_one (by
    simpa [Complex.norm_exp_ofReal_mul_I] using mem_ball_zero_iff.mp hz)).ne_zero

/-- Derivative of the rotated Koebe function $k_\theta(z) = z / (1 - e^{i\theta} z)^2$ wherever
$1 - e^{i\theta} z \ne 0$. -/
theorem hasDerivAt_rotatedKoebeFun (θ : ℝ) {z : ℂ}
    (hz : 1 - Complex.exp (θ * I) * z ≠ 0) :
    HasDerivAt (rotatedKoebeFun θ)
      ((1 + Complex.exp (θ * I) * z) / (1 - Complex.exp (θ * I) * z) ^ 3) z := by
  rw [rotatedKoebeFun_def]
  have d1 : HasDerivAt (fun w : ℂ ↦ w) 1 z := hasDerivAt_id z
  have dlin : HasDerivAt (fun w : ℂ ↦ 1 - Complex.exp (θ * I) * w)
      (-Complex.exp (θ * I)) z := by
    simpa using ((hasDerivAt_id z).const_mul (Complex.exp (θ * I))).const_sub 1
  have d2 : HasDerivAt (fun w : ℂ ↦ (1 - Complex.exp (θ * I) * w) ^ 2)
      (2 * (1 - Complex.exp (θ * I) * z) ^ 1 * (-Complex.exp (θ * I))) z := dlin.pow 2
  exact (d1.div d2 (pow_ne_zero 2 hz)).congr_deriv (by field_simp [hz]; ring)

/-- Every rotated Koebe function $k_\theta$ belongs to $\mathcal{S}$. -/
theorem isSchlicht_rotatedKoebeFun (θ : ℝ) : IsSchlicht (rotatedKoebeFun θ) := by
  refine isSchlicht_iff.mpr ⟨fun z hz ↦ (hasDerivAt_rotatedKoebeFun θ
      (one_sub_exp_mul_ne_zero θ hz)).differentiableAt.differentiableWithinAt, ?_,
    rotatedKoebeFun_zero_right θ, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    have hd1 := one_sub_exp_mul_ne_zero θ hz₁
    have hd2 := one_sub_exp_mul_ne_zero θ hz₂
    simp only [rotatedKoebeFun_apply] at heq
    rw [div_eq_div_iff (pow_ne_zero 2 hd1) (pow_ne_zero 2 hd2)] at heq
    have hfac : (z₁ - z₂) * (1 - Complex.exp (θ * I) ^ 2 * z₁ * z₂) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp hfac with hsub | hprod
    · exact sub_eq_zero.mp hsub
    · exfalso
      have hn : ‖Complex.exp (θ * I) ^ 2 * z₁ * z₂‖ = 1 := by
        rw [(sub_eq_zero.mp hprod).symm, norm_one]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul] at hn
      nlinarith [mem_ball_zero_iff.mp hz₁, mem_ball_zero_iff.mp hz₂, norm_nonneg z₁,
        norm_nonneg z₂]
  · simpa using (hasDerivAt_rotatedKoebeFun θ
      (one_sub_exp_mul_ne_zero θ (mem_ball_self one_pos))).deriv

/-- The Koebe function $k(z) = z / (1 - z)^2$ belongs to $\mathcal{S}$. -/
theorem isSchlicht_koebeFun : IsSchlicht koebeFun :=
  (isSchlicht_rotatedKoebeFun 0).congr fun z _ ↦ rotatedKoebeFun_zero z

/-- Taylor series of the rotated Koebe function on `Metric.ball (0 : ℂ) 1`:
$k_\theta(z) = \sum_{n=0}^\infty (n + 1) e^{i n \theta} z^{n + 1}$. -/
theorem hasSum_rotatedKoebeFun (θ : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * Complex.exp (((n : ℕ) : ℂ) * θ * I) * z ^ (n + 1))
      (rotatedKoebeFun θ z) := by
  let u : ℂ := Complex.exp (θ * I) * z
  have hu : ‖u‖ < 1 := by
    dsimp [u]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact mem_ball_zero_iff.mp hz
  have hgeom := hasSum_coe_mul_geometric_of_norm_lt_one hu
  have hshift : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * u ^ (n + 1)) (koebeFun u) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hgeom
    simpa [koebeFun_apply] using h1
  rw [rotatedKoebeFun_eq_exp_mul_koebeFun θ z]
  refine (hshift.mul_left (Complex.exp (-θ * I))).congr_fun fun n ↦ ?_
  dsimp only [u]
  rw [mul_pow, pow_succ (Complex.exp (θ * I)) n, ← exp_natCast_mul]
  have hexp : Complex.exp (-θ * I) * Complex.exp (↑n * (↑θ * I)) * Complex.exp (↑θ * I) =
      Complex.exp (↑n * ↑θ * I) := by rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [← hexp]; ring

/-- Second Taylor coefficient $k_\theta''(0) / 2 = 2 e^{i\theta}$ of `rotatedKoebeFun`. -/
theorem iteratedDeriv_two_rotatedKoebeFun_zero (θ : ℝ) :
    iteratedDeriv 2 (rotatedKoebeFun θ) 0 / 2 = 2 * Complex.exp (θ * I) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (rotatedKoebeFun θ) =ᶠ[𝓝 0]
      fun z ↦ (1 + Complex.exp (θ * I) * z) / (1 - Complex.exp (θ * I) * z) ^ 3 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact (hasDerivAt_rotatedKoebeFun θ (one_sub_exp_mul_ne_zero θ hz)).deriv
  have p1 : HasDerivAt (fun z : ℂ ↦ 1 + Complex.exp (θ * I) * z)
      (Complex.exp (θ * I)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Complex.exp (θ * I))).const_add 1
  have plin : HasDerivAt (fun z : ℂ ↦ 1 - Complex.exp (θ * I) * z)
      (-Complex.exp (θ * I)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Complex.exp (θ * I))).const_sub 1
  have p2 : HasDerivAt (fun z : ℂ ↦ (1 - Complex.exp (θ * I) * z) ^ 3)
      (3 * (1 - Complex.exp (θ * I) * 0) ^ 2 * (-Complex.exp (θ * I))) 0 := plin.pow 3
  have hdiv : HasDerivAt
      (fun z : ℂ ↦ (1 + Complex.exp (θ * I) * z) / (1 - Complex.exp (θ * I) * z) ^ 3)
      ((Complex.exp (θ * I) * (1 - Complex.exp (θ * I) * 0) ^ 3 -
          (1 + Complex.exp (θ * I) * 0) *
            (3 * (1 - Complex.exp (θ * I) * 0) ^ 2 * (-Complex.exp (θ * I)))) /
        ((1 - Complex.exp (θ * I) * 0) ^ 3) ^ 2) 0 := p1.div p2 (by norm_num)
  rw [hev.deriv_eq, hdiv.deriv]; ring

/-- Radial slit omission for the rotated Koebe function: for every $t \ge 1$,
$-\frac{1}{4} e^{-i\theta} t \notin k_\theta(B(0, 1))$. -/
theorem neg_one_fourth_mul_exp_mul_notMem_image_rotatedKoebeFun (θ : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    -((1 / 4 : ℝ) : ℂ) * Complex.exp (-θ * I) * (t : ℂ) ∉
      rotatedKoebeFun θ '' Metric.ball 0 1 := by
  rintro ⟨z, hz, heq⟩
  have hden := one_sub_exp_mul_ne_zero θ hz
  let u : ℂ := Complex.exp (θ * I) * z
  have hu : ‖u‖ < 1 := by
    dsimp [u]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact mem_ball_zero_iff.mp hz
  have hid : ((1 + u) / (1 - u)) ^ 2 = 1 - (t : ℂ) := by
    rw [rotatedKoebeFun_eq_exp_mul_koebeFun] at heq
    have hk : koebeFun u = -(t : ℂ) / 4 :=
      mul_left_cancel₀ (Complex.exp_ne_zero _) (by push_cast at heq; linear_combination heq)
    rw [koebeFun_apply] at hk
    dsimp only [u] at hk ⊢
    field_simp [hden] at hk ⊢; linear_combination hk
  let w : ℂ := (1 + u) / (1 - u)
  have hw_sq_im : (w ^ 2).im = 0 := by change (((1 + u) / (1 - u)) ^ 2).im = 0; rw [hid]; simp
  have hw_sq_re : (w ^ 2).re = 1 - t := by
    change (((1 + u) / (1 - u)) ^ 2).re = 1 - t; rw [hid]; simp
  have hw_re_pos : 0 < w.re := by
    have h := le_re_herglotzRieszKernel (c := (0 : ℂ)) (z := (1 : ℂ)) (R := 1)
      (by simp) (mem_ball_zero_iff.mpr hu)
    simp only [sub_zero] at h
    exact (div_pos (sub_pos.mpr hu) (by positivity)).trans_le h
  rw [sq, Complex.mul_im] at hw_sq_im
  rw [sq, Complex.mul_re] at hw_sq_re
  have hw_im : w.im = 0 := by nlinarith
  nlinarith [sq_pos_of_pos hw_re_pos]

/-- The Koebe function omits $-1/4$ on the open unit disc. -/
theorem neg_one_fourth_notMem_image_koebeFun :
    -(1 / 4 : ℂ) ∉ koebeFun '' Metric.ball 0 1 := by
  simpa using neg_one_fourth_mul_exp_mul_notMem_image_rotatedKoebeFun 0 (le_rfl : (1 : ℝ) ≤ 1)

private lemma hasHolomorphicSquareRoots_unitBall :
    TauCeti.HasHolomorphicSquareRoots (Metric.ball (0 : ℂ) 1) :=
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) := contractibleSpace_ball one_pos
  IsSimplyConnected.hasHolomorphicSquareRoots (SimplyConnectedSpace.ofContractible _) isOpen_ball

private lemma dslope_zero_ne_zero_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  intro hqz
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [dslope_same, hf.deriv_zero] at hqz; exact one_ne_zero hqz
  · rw [dslope_of_ne _ hz0, slope_def_field, hf.map_zero, sub_zero, div_eq_zero_iff] at hqz
    exact hz0 (hqz.elim (fun hfz ↦ hf.injOn hz (mem_ball_self one_pos)
      (hfz.trans hf.map_zero.symm)) sub_eq_zero.mp)

private lemma odd_lift_exterior_expansion {f h : ℂ → ℂ} (hf : IsSchlicht f) (hh : IsSchlicht h)
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, h (-z) = -h z)
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, h z ^ 2 = f (z ^ 2)) :
    ∃ b : ℕ → ℂ, HasExteriorSchlichtExpansion (fun ζ ↦ (h ζ⁻¹)⁻¹) 0 b ∧
      b 1 = -iteratedDeriv 2 f 0 / 4 := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_ne : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → z ≠ 0 → h z ≠ 0 := fun hz hz0 hhz ↦
    hz0 (hh.injOn hz h0_mem (hhz.trans hh.map_zero.symm))
  have hinv_mem : ∀ {ζ : ℂ}, 1 < ‖ζ‖ → ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := fun hζ ↦ by
    rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hζ
  let g : ℂ → ℂ := fun ζ ↦ (h ζ⁻¹)⁻¹
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖} := fun ζ hζ ↦ by
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
    exact ((hh.differentiableOn ζ⁻¹ (hinv_mem hζ)).comp ζ
      (differentiableWithinAt_inv hζ0 {z : ℂ | 1 < ‖z‖})
      fun _ hw ↦ hinv_mem hw).inv (h_ne (hinv_mem hζ) (inv_ne_zero hζ0))
  have hg_inj : InjOn g {z : ℂ | 1 < ‖z‖} := fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦
    inv_inj.mp (hh.injOn (hinv_mem hζ₁) (hinv_mem hζ₂) (inv_inj.mp heq))
  let q : ℂ → ℂ := fun z ↦ (dslope h 0 z)⁻¹
  have hq_hol : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    ((differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hh.differentiableOn).inv
      fun z hz ↦ dslope_zero_ne_zero_of_isSchlicht hh hz
  have hLq := (hq_hol.mono fun z (hz : z ∈ Metric.eball (0 : ℂ) 1 \ Metric.closedBall 0 0) ↦ by
    rw [mem_ball_zero_iff]; have he := hz.1; rw [mem_eball, edist_zero_right, eNorm_eq_nnNorm] at he
    exact_mod_cast he).hasLaurentSeriesOnAnnulus le_rfl (ρ := 1 / 2) (by norm_num) (by norm_num)
  have hq_an : AnalyticAt ℂ q 0 := (hq_hol.analyticOnNhd isOpen_ball) 0 h0_mem
  have hc0_eq := hLq.coeff_zero_eq_of_analyticAt hq_an Filter.EventuallyEq.rfl
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    TauCeti.laurentPosPowerSeries (TauCeti.circleLaurentCoeff q 0 (1 / 2))
  have hq_fp : HasFPowerSeriesOnBall q p 0 1 := by
    have h1 := hLq.hasFPowerSeriesOnBall_update_of_neg_eq_zero
      (hLq.coeff_neg_add_one_eq_zero_of_analyticAt hq_an Filter.EventuallyEq.rfl)
    rwa [hc0_eq, Function.update_eq_self] at h1
  let c : ℕ → ℂ := fun m ↦ p.coeff m
  have hq0_val : q 0 = 1 := by simp [q, hh.deriv_zero]
  have hc0 : c 0 = 1 := by
    change p.coeff 0 = 1; rw [TauCeti.coeff_laurentPosPowerSeries, Nat.cast_zero, hc0_eq, hq0_val]
  have hq_even : ∀ z ∈ Metric.ball (0 : ℂ) 1, q (-z) = q z := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · simp only [q, dslope_of_ne _ hz0, dslope_of_ne _ (neg_ne_zero.mpr hz0), slope_def_field,
        hh.map_zero, sub_zero, hodd z hz]
      congr 1; field_simp [hz0]
  have hq1_zero : deriv q 0 = 0 := by
    have hd : HasDerivAt (q ∘ Neg.neg) (-deriv q 0) 0 := by
      have h1 : HasDerivAt q (deriv q (-0)) (-0) := by simpa using hq_an.differentiableAt.hasDerivAt
      simpa using h1.comp (0 : ℂ) (hasDerivAt_neg 0)
    have hev : q =ᶠ[𝓝 0] (q ∘ Neg.neg) := by
      filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz using (hq_even z hz).symm
    linear_combination -((hd.congr_of_eventuallyEq hev).unique
      hq_an.differentiableAt.hasDerivAt) / 2
  have hc1 : c 1 = 0 := hq_fp.hasFPowerSeriesAt.deriv.symm.trans hq1_zero
  have hds2_fp := hq_fp.hasFPowerSeriesAt.dslope_fslope.dslope_fslope
  have hc2_eq_ds2 : c 2 = dslope (dslope q 0) 0 0 := by
    have hp0 := p.fslope.fslope.apply_eq_pow_smul_coeff (n := 0) (z := 1)
    rw [Subsingleton.elim (fun _ : Fin 0 ↦ (1 : ℂ)) 1, pow_zero, one_smul,
      FormalMultilinearSeries.coeff_fslope, FormalMultilinearSeries.coeff_fslope] at hp0
    exact hp0.symm.trans (hds2_fp.coeff_zero 1)
  have hf_an : AnalyticAt ℂ f 0 := (hf.differentiableOn.analyticOnNhd isOpen_ball) 0 h0_mem
  obtain ⟨Ff, hFf, hEf⟩ := hf_an.exists_eq_sum_add_pow_mul 3
  have hds_f_eq : ∀ w : ℂ, dslope f 0 w = 1 + (iteratedDeriv 2 f 0 / 2) * w + w ^ 2 * Ff w := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [hf.deriv_zero]
    · have he := hEf w
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
        iteratedDeriv_one, hf.map_zero, hf.deriv_zero, Nat.factorial_zero, Nat.factorial_one,
        Nat.factorial_two, pow_zero, Nat.cast_one, div_one, pow_one, smul_eq_mul,
        Nat.cast_ofNat] at he
      rw [dslope_of_ne _ hw0, slope_def_field, hf.map_zero, sub_zero, sub_zero, he]
      field_simp [hw0]; ring
  have hc2 : c 2 = -iteratedDeriv 2 f 0 / 4 := by
    have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        dslope (dslope q 0) 0 z * (q z + 1) * dslope f 0 (z ^ 2) +
          (iteratedDeriv 2 f 0 / 2 + z ^ 2 * Ff (z ^ 2)) = 0 := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0_mem), self_mem_nhdsWithin]
        with z hzb hz0
      have hz0' : z ≠ 0 := hz0
      have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0'
      have hds_q2 : dslope (dslope q 0) 0 z = (q z - 1) / z ^ 2 := by
        rw [dslope_of_ne _ hz0', slope_def_field, dslope_same, hq1_zero, sub_zero, sub_zero,
          dslope_of_ne _ hz0', slope_def_field, hq0_val, sub_zero, div_div, sq]
      have hprod1 : q z ^ 2 * dslope f 0 (z ^ 2) = 1 := by
        dsimp [q]
        rw [dslope_of_ne _ hz0', slope_def_field, hh.map_zero, sub_zero, sub_zero,
          dslope_of_ne _ hz2_ne, slope_def_field, hf.map_zero, sub_zero, sub_zero, ← hsq z hzb]
        have hhz_ne : h z ≠ 0 := h_ne hzb hz0'
        field_simp [hz0', hhz_ne]
      rw [hds_q2]
      apply mul_left_cancel₀ hz2_ne
      rw [mul_zero]
      have h1 : z ^ 2 * ((q z - 1) / z ^ 2 * (q z + 1) * dslope f 0 (z ^ 2) +
          (iteratedDeriv 2 f 0 / 2 + z ^ 2 * Ff (z ^ 2))) =
          (q z - 1) * (q z + 1) * dslope f 0 (z ^ 2) +
            (iteratedDeriv 2 f 0 / 2 * z ^ 2 + (z ^ 2) ^ 2 * Ff (z ^ 2)) := by field_simp [hz2_ne]
      rw [h1]; linear_combination hprod1 - hds_f_eq (z ^ 2)
    have hsq_cont : ContinuousAt (fun z : ℂ ↦ z ^ 2) 0 := (continuous_pow 2).continuousAt
    have hcont : ContinuousAt (fun z : ℂ ↦
        dslope (dslope q 0) 0 z * (q z + 1) * dslope f 0 (z ^ 2) +
          (iteratedDeriv 2 f 0 / 2 + z ^ 2 * Ff (z ^ 2))) 0 := by
      have h1 := ContinuousAt.comp (g := dslope f 0) (f := fun z : ℂ ↦ z ^ 2)
        (by rw [zero_pow two_ne_zero]; exact continuousAt_dslope_same.mpr hf_an.differentiableAt)
        hsq_cont
      have h2 := ContinuousAt.comp (g := Ff) (f := fun z : ℂ ↦ z ^ 2)
        (by rw [zero_pow two_ne_zero]; exact hFf.continuousAt) hsq_cont
      exact ((hds2_fp.analyticAt.continuousAt.mul
        (hq_an.continuousAt.add continuousAt_const)).mul h1).add
        (continuousAt_const.add (hsq_cont.mul h2))
    have hlim := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hev.mono fun _ hz ↦ hz.symm))
    simp only [← hc2_eq_ds2, hq0_val, zero_pow two_ne_zero, dslope_same, hf.deriv_zero, zero_mul,
      add_zero, mul_one] at hlim
    linear_combination hlim / 2
  refine ⟨fun n ↦ c (n + 1), hasExteriorSchlichtExpansion_iff.mpr ⟨hg_diff, hg_inj, fun ζ hζ ↦ ?_⟩,
    hc2⟩
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
  have hs := hq_fp.hasSum (y := ζ⁻¹) (by
    rw [mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact_mod_cast mem_ball_zero_iff.mp (hinv_mem hζ))
  rw [zero_add] at hs
  have hsum_q : HasSum (fun m : ℕ ↦ (ζ⁻¹) ^ m * c m) (q ζ⁻¹) :=
    hs.congr_fun fun m ↦ by rw [p.apply_eq_pow_smul_coeff, smul_eq_mul]
  have hshift : HasSum (fun n : ℕ ↦ (ζ⁻¹) ^ (n + 2) * c (n + 2)) (q ζ⁻¹ - 1) := by
    simpa [Finset.sum_range_succ, hc0, hc1] using (hasSum_nat_add_iff' 2).mpr hsum_q
  have hg_eq : g ζ - ζ - 0 = ζ * (q ζ⁻¹ - 1) := by
    have hinv_ne : ζ⁻¹ ≠ 0 := inv_ne_zero hζ0
    have hhz_ne : h ζ⁻¹ ≠ 0 := h_ne (hinv_mem hζ) hinv_ne
    dsimp [g, q]
    rw [dslope_of_ne _ hinv_ne, slope_def_field, hh.map_zero, sub_zero, sub_zero]
    field_simp [hζ0, hhz_ne]; ring
  rw [hg_eq]
  refine (hshift.mul_left ζ).congr_fun fun n ↦ ?_
  have hexp : ζ * (ζ⁻¹) ^ (n + 2) = ζ ^ (-((n + 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow, show n + 2 = (n + 1) + 1 by omega, pow_succ ζ (n + 1)]
    field_simp [hζ0]
  rw [show c (n + 1 + 1) = c (n + 2) by rfl, ← hexp]; ring

/-- **Odd square-root lifting in $\mathcal{S}$:** every $f \in \mathcal{S}$ admits a unique odd
lift $h \in \mathcal{S}$ with $h(z)^2 = f(z^2)$ on $B(0, 1)$, whose exterior inversion
$1 / h(1 / \zeta)$ has exterior schlicht coefficients $b_0 = 0$ and $b_1 = -f''(0) / 4$. -/
theorem exists_odd_isSchlicht_sq_eq {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ∃ h : ℂ → ℂ, IsSchlicht h ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, h (-z) = -h z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, h z ^ 2 = f (z ^ 2)) ∧
      (∀ h' : ℂ → ℂ, DifferentiableOn ℂ h' (Metric.ball 0 1) → deriv h' 0 = 1 →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, h' z ^ 2 = f (z ^ 2)) → Set.EqOn h' h (Metric.ball 0 1)) ∧
      ∃ b : ℕ → ℂ, HasExteriorSchlichtExpansion (fun ζ ↦ (h ζ⁻¹)⁻¹) 0 b ∧
        b 1 = -iteratedDeriv 2 f 0 / 4 := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨ψ₀, hψ₀d, hψ₀sq⟩ :=
    hasHolomorphicSquareRoots_unitBall.exists_differentiableOn_sq_eq
      ((differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hf.differentiableOn)
      (by rintro ⟨z, hz, hqz⟩; exact dslope_zero_ne_zero_of_isSchlicht hf hz hqz)
  have hψ₀_at_0 : ψ₀ 0 ^ 2 = 1 := by simpa [dslope_same, hf.deriv_zero] using hψ₀sq h0_mem
  have hψ₀_ne : ψ₀ 0 ≠ 0 := fun h0 ↦ by rw [h0] at hψ₀_at_0; norm_num at hψ₀_at_0
  let ψ : ℂ → ℂ := fun w ↦ ψ₀ w / ψ₀ 0
  have hψd : DifferentiableOn ℂ ψ (Metric.ball 0 1) := hψ₀d.div_const (ψ₀ 0)
  have hψ0 : ψ 0 = 1 := div_self hψ₀_ne
  have hψsq : ∀ w ∈ Metric.ball (0 : ℂ) 1, ψ w ^ 2 = dslope f 0 w := fun w hw ↦ by
    dsimp [ψ]; rw [div_pow, hψ₀_at_0, div_one]; exact hψ₀sq hw
  let h : ℂ → ℂ := fun z ↦ z * ψ (z ^ 2)
  have hsq_mem : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz; rw [mem_ball_zero_iff] at hz ⊢
    simpa [norm_pow] using pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
  have hhd : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    differentiableOn_id.mul (hψd.comp (differentiableOn_id.pow 2) fun _ hz ↦ hsq_mem hz)
  have hh0 : h 0 = 0 := by simp [h]
  have hdh0 : deriv h 0 = 1 := by
    have hdψ : DifferentiableAt ℂ (fun z : ℂ ↦ ψ (z ^ 2)) 0 :=
      DifferentiableAt.comp (g := ψ) (f := fun z : ℂ ↦ z ^ 2) 0
        (hψd.differentiableAt (isOpen_ball.mem_nhds (by simp))) (differentiableAt_id.pow 2)
    have hmul : HasDerivAt h (1 * ψ (0 ^ 2) + 0 * deriv (fun z : ℂ ↦ ψ (z ^ 2)) 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hdψ.hasDerivAt
    simpa [zero_pow two_ne_zero, hψ0] using hmul.deriv
  have hhodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, h (-z) = -h z := fun z _ ↦ by simp [h]
  have hhsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, h z ^ 2 = f (z ^ 2) := fun z hz ↦ by
    dsimp [h]; rw [mul_pow, hψsq (z ^ 2) (hsq_mem hz)]
    simpa [hf.map_zero, smul_eq_mul] using sub_smul_dslope f 0 (z ^ 2)
  have hhinj : InjOn h (Metric.ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hz_sq : z₁ ^ 2 = z₂ ^ 2 := hf.injOn (hsq_mem hz₁) (hsq_mem hz₂)
      (by rw [← hhsq z₁ hz₁, ← hhsq z₂ hz₂, heq])
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz_sq with rfl | rfl
    · rfl
    · rw [hhodd z₂ hz₂] at heq
      have hz₂0 : h z₂ = 0 := by linear_combination -heq / 2
      have hfz₂ : f (z₂ ^ 2) = 0 := by rw [← hhsq z₂ hz₂, hz₂0]; ring
      have hz₂_eq0 := sq_eq_zero_iff.mp
        (hf.injOn (hsq_mem hz₂) h0_mem (hfz₂.trans hf.map_zero.symm))
      simp [hz₂_eq0]
  have hh_sch : IsSchlicht h := isSchlicht_iff.mpr ⟨hhd, hhinj, hh0, hdh0⟩
  refine ⟨h, hh_sch, hhodd, hhsq, fun h' hh'd hdh'0 hh'sq ↦ ?_,
    odd_lift_exterior_expansion hf hh_sch hhodd hhsq⟩
  have hh'0 : h' 0 = 0 := by simpa [hf.map_zero] using hh'sq 0 h0_mem
  have hd_sum : HasDerivAt (fun z ↦ h' z + h z) 2 0 :=
    ((hdh'0 ▸ (hh'd.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt).add
      (hdh0 ▸ (hhd.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt)).congr_deriv
      one_add_one_eq_two
  have hsl_ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), h' z + h z ≠ 0 := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.mp hd_sum).eventually_ne
      (by norm_num : (2 : ℂ) ≠ 0)] with z hz hzero
    exact hz (by simp [slope_def_field, hh'0, hh0, hzero])
  have hev_eq : h' =ᶠ[𝓝 0] h := by
    filter_upwards [eventually_nhdsWithin_iff.mp hsl_ne, isOpen_ball.mem_nhds h0_mem]
      with z hz_imp hzb
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hh'0, hh0]
    · have hprod : (h' z - h z) * (h' z + h z) = 0 := by
        linear_combination hh'sq z hzb - hhsq z hzb
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (hz_imp hz0))
  exact (hh'd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hhd.analyticOnNhd isOpen_ball) (convex_ball 0 1).isPreconnected h0_mem hev_eq

/-- Unit-disc Möbius renormalization of $f : \mathbb{C} \to \mathbb{C}$ at $z_0 \in \mathbb{C}$:
$F_{z_0}(w) = \frac{f((w + z_0) / (1 + \overline{z_0} w)) - f(z_0)}{(1 - |z_0|^2) f'(z_0)}$. -/
noncomputable def moebiusRenorm (f : ℂ → ℂ) (z₀ w : ℂ) : ℂ :=
  (f ((w + z₀) / (1 + starRingEnd ℂ z₀ * w)) - f z₀) / ((1 - (‖z₀‖ : ℂ) ^ 2) * deriv f z₀)

/-- Definitional formula for `Complex.moebiusRenorm f z₀` as a function `ℂ → ℂ`. -/
theorem moebiusRenorm_def (f : ℂ → ℂ) (z₀ : ℂ) : moebiusRenorm f z₀ = fun w : ℂ ↦
    (f ((w + z₀) / (1 + starRingEnd ℂ z₀ * w)) - f z₀) / ((1 - (‖z₀‖ : ℂ) ^ 2) * deriv f z₀) := by
  rfl

/-- Pointwise evaluation formula for `Complex.moebiusRenorm f z₀ w`. -/
@[simp, grind =] theorem moebiusRenorm_apply (f : ℂ → ℂ) (z₀ w : ℂ) : moebiusRenorm f z₀ w =
    (f ((w + z₀) / (1 + starRingEnd ℂ z₀ * w)) - f z₀) / ((1 - (‖z₀‖ : ℂ) ^ 2) * deriv f z₀) := by
  rfl

/-- Every unit-disc Möbius renormalization vanishes at the origin. -/
theorem moebiusRenorm_zero_right (f : ℂ → ℂ) (z₀ : ℂ) : moebiusRenorm f z₀ 0 = 0 := by
  simp

private lemma moebiusRenorm_core {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    IsSchlicht (moebiusRenorm f z₀) ∧
      iteratedDeriv 2 (moebiusRenorm f z₀) 0 / 2 =
        (1 / 2 : ℂ) * (1 - (‖z₀‖ : ℂ) ^ 2) * (iteratedDeriv 2 f z₀ / deriv f z₀) -
          starRingEnd ℂ z₀ := by
  let φ : ℂ → ℂ := fun w ↦ (w + z₀) / (1 + starRingEnd ℂ z₀ * w)
  have hz_norm : ‖-z₀‖ < 1 := by simpa [mem_ball_zero_iff] using hz₀
  have hφ_eq : φ = fun w : ℂ ↦ (w - (-z₀)) / (1 - starRingEnd ℂ (-z₀) * w) := by
    ext w; simp [φ, sub_neg_eq_add]
  have hmaps : MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) := by
    rw [hφ_eq]; exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz_norm
  have hinj : InjOn φ (Metric.ball 0 1) := by
    rw [hφ_eq]; exact (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hz_norm).injOn
  have hφ0 : φ 0 = z₀ := by simp [φ]
  have hconj_mul : starRingEnd ℂ z₀ * z₀ = (‖z₀‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  have hd_φ : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt φ ((1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * w) ^ 2) w := by
    intro w hw
    have hd := TauCeti.hasDerivAt_unitDiscMoebiusFormula (-z₀) w
      (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hw).le hz_norm)
    rw [← hφ_eq] at hd; exact hd.congr_deriv (by simp [hconj_mul])
  have h1_sub_ne : (1 : ℂ) - (‖z₀‖ : ℂ) ^ 2 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast
      (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz₀) two_ne_zero).ne')
  have hdfz₀_ne : deriv f z₀ ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn hz₀
  let C : ℂ := (1 - (‖z₀‖ : ℂ) ^ 2) * deriv f z₀
  have hC_ne : C ≠ 0 := mul_ne_zero h1_sub_ne hdfz₀_ne
  have hd_F : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (moebiusRenorm f z₀)
        ((deriv f ∘ φ) w * ((1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * w) ^ 2) / C) w := by
    intro w hw
    have hdf := (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hw))).hasDerivAt
    exact ((hdf.comp w (hd_φ w hw)).sub_const (f z₀)).div_const C
  have hF_sch : IsSchlicht (moebiusRenorm f z₀) := by
    refine isSchlicht_iff.mpr ⟨fun w hw ↦ (hd_F w hw).differentiableAt.differentiableWithinAt, ?_,
      moebiusRenorm_zero_right f z₀, ?_⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := div_left_inj₀ hC_ne |>.mp (by simpa only [moebiusRenorm_apply] using heq)
      exact hinj hw₁ hw₂ (hf.injOn (hmaps hw₁) (hmaps hw₂) (by linear_combination h1))
    · rw [(hd_F 0 (mem_ball_self one_pos)).deriv]
      simp only [Function.comp_apply, hφ0, mul_zero, add_zero, one_pow, div_one]
      dsimp [C]; field_simp [h1_sub_ne, hdfz₀_ne]
  refine ⟨hF_sch, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (moebiusRenorm f z₀) =ᶠ[𝓝 0]
      fun w ↦ (deriv f ∘ φ) w *
        ((1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * w) ^ 2) / C := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw using (hd_F w hw).deriv
  have han_f : AnalyticAt ℂ f z₀ := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz₀)
  have hdf2 : HasDerivAt (deriv f ∘ φ)
      (deriv (deriv f) z₀ * (1 - (‖z₀‖ : ℂ) ^ 2)) 0 := by
    have h1 : HasDerivAt (deriv f) (deriv (deriv f) (φ 0)) (φ 0) := by
      rw [hφ0]; exact han_f.deriv.differentiableAt.hasDerivAt
    have h2 := h1.comp 0 (hd_φ 0 (mem_ball_self one_pos))
    rw [hφ0] at h2; exact h2.congr_deriv (by simp)
  have hd_phi2 : HasDerivAt (fun w : ℂ ↦ (1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * w) ^ 2)
      (-2 * starRingEnd ℂ z₀ * (1 - (‖z₀‖ : ℂ) ^ 2)) 0 := by
    have plin : HasDerivAt (fun w : ℂ ↦ 1 + starRingEnd ℂ z₀ * w) (starRingEnd ℂ z₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ z₀)).const_add 1
    have p2 : HasDerivAt (fun w : ℂ ↦ (1 + starRingEnd ℂ z₀ * w) ^ 2)
        (2 * (1 + starRingEnd ℂ z₀ * 0) ^ 1 * starRingEnd ℂ z₀) 0 := plin.pow 2
    exact ((hasDerivAt_const (0 : ℂ) ((1 : ℂ) - (‖z₀‖ : ℂ) ^ 2)).div p2
      (by norm_num)).congr_deriv (by ring)
  have hprod : HasDerivAt
      (fun w ↦ (deriv f ∘ φ) w * ((1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * w) ^ 2) / C)
      (((deriv (deriv f) z₀ * (1 - (‖z₀‖ : ℂ) ^ 2)) *
          ((1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * 0) ^ 2) +
        (deriv f ∘ φ) 0 * (-2 * starRingEnd ℂ z₀ * (1 - (‖z₀‖ : ℂ) ^ 2))) / C) 0 :=
    (hdf2.mul hd_phi2).div_const C
  rw [hev.deriv_eq, hprod.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  simp only [Function.comp_apply, hφ0, mul_zero, add_zero, one_pow, div_one]
  dsimp [C]; field_simp [h1_sub_ne, hdfz₀_ne]; ring

/-- **Möbius renormalization in $\mathcal{S}$:** `moebiusRenorm f z₀` belongs to $\mathcal{S}$
for $f \in \mathcal{S}$ and $z_0 \in B(0, 1)$. -/
theorem isSchlicht_moebiusRenorm {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) : IsSchlicht (moebiusRenorm f z₀) :=
  (moebiusRenorm_core hf hz₀).1

/-- Second Taylor coefficient of the Möbius renormalization `moebiusRenorm f z₀`:
$F_{z_0}''(0) / 2 = \frac{1}{2} (1 - |z_0|^2) \frac{f''(z_0)}{f'(z_0)} - \overline{z_0}$. -/
theorem iteratedDeriv_two_moebiusRenorm_zero_div_two {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv 2 (moebiusRenorm f z₀) 0 / 2 =
      (1 / 2 : ℂ) * (1 - (‖z₀‖ : ℂ) ^ 2) * (iteratedDeriv 2 f z₀ / deriv f z₀) -
        starRingEnd ℂ z₀ := (moebiusRenorm_core hf hz₀).2

end Complex
