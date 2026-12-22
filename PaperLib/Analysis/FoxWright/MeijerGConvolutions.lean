module

public import PaperLib.Analysis.FoxWright.MeijerGIdentities

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Prudnikov Convolution Identities for Univariate Meijer $G$-Functions

Establishes Prudnikov Vol. 3 Eq. (2.25.1.1) Mellin-convolution evaluations, positivity,
nonnegativity, monotonicity, small-argument limits, and global upper bounds for the Meijer
$G$-functions $G_{1,3}^{3,1}$ and $G_{2,4}^{3,2}$:

1. **$G_{1,3}^{3,1}$ Mellin convolution (Prudnikov Vol. 3 Eq. (2.25.1.1))**:
   `Complex.meijerGValid_one_three_three_one`, `Complex.inMeijerGStrip_one_three_three_one_iff`,
   `Real.sectorialMeijerG_one_three_three_one_eq_integral`,
   `Real.integral_one_add_rpow_mul_sectorialMeijerG_zero_two_two_zero`,
   `Real.sectorialMeijerG_one_three_three_one_pos`,
     `Real.sectorialMeijerG_one_three_three_one_nonneg`.
2. **$G_{2,4}^{3,2}$ Mellin convolution (Prudnikov Vol. 3 Eq. (2.25.1.1))**:
   `Complex.meijerGValid_two_four_three_two`, `Complex.inMeijerGStrip_two_four_three_two_iff`,
   `Real.sectorialMeijerG_two_four_three_two_eq_integral`,
   `Real.integral_one_add_rpow_mul_sectorialMeijerG_one_three_two_one`,
   `Real.sectorialMeijerG_two_four_three_two_pos`,
     `Real.sectorialMeijerG_two_four_three_two_nonneg`,
   `Real.antitoneOn_sectorialMeijerG_two_four_three_two`,
   `Real.tendsto_sectorialMeijerG_two_four_three_two_nhdsGT_zero`,
     `Real.sectorialMeijerG_two_four_three_two_le`.

## Main declarations

* `Complex.meijerGValid_one_three_three_one`, `Complex.inMeijerGStrip_one_three_three_one_iff`,
  `Real.sectorialMeijerG_one_three_three_one_eq_integral`,
  `Real.integral_one_add_rpow_mul_sectorialMeijerG_zero_two_two_zero`,
  `Real.sectorialMeijerG_one_three_three_one_pos`,
    `Real.sectorialMeijerG_one_three_three_one_nonneg`.
* `Complex.meijerGValid_two_four_three_two`, `Complex.inMeijerGStrip_two_four_three_two_iff`,
  `Real.sectorialMeijerG_two_four_three_two_eq_integral`,
  `Real.integral_one_add_rpow_mul_sectorialMeijerG_one_three_two_one`,
  `Real.sectorialMeijerG_two_four_three_two_pos`, `Real.sectorialMeijerG_two_four_three_two_nonneg`,
  `Real.antitoneOn_sectorialMeijerG_two_four_three_two`,
  `Real.tendsto_sectorialMeijerG_two_four_three_two_nhdsGT_zero`,
    `Real.sectorialMeijerG_two_four_three_two_le`.

## References

* Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, Melike Erol-Kantarci,
  *Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty*,
  arXiv:2112.08985 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

/-! ### Common Scaling and Convolution Helpers -/

section Helpers

private lemma mul_left_image_Ioi_conv {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ c * x) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext y; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ mul_pos hc hx,
    fun hy ↦ ⟨y / c, div_pos hy hc, mul_div_cancel₀ y hc.ne'⟩⟩

private lemma hasDerivWithinAt_mul_left_conv (c : ℝ) (S : Set ℝ) (x : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ c * t) c S x :=
  (((hasDerivAt_id x).const_mul c).congr_deriv (by ring)).hasDerivWithinAt

private lemma injOn_mul_left_conv {c : ℝ} (hc : 0 < c) (S : Set ℝ) :
    InjOn (fun t : ℝ ↦ c * t) S := fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h

private lemma abs_deriv_mul_left_smul_rpow_conv {c s : ℝ} (hc : 0 < c) (g : ℝ → ℝ) {x : ℝ}
    (hx : 0 < x) :
    |c| • ((c * x) ^ (s - 1) * g (c * x)) = c ^ s * (x ^ (s - 1) * g (c * x)) := by
  rw [smul_eq_mul, abs_of_pos hc, Real.mul_rpow hc.le hx.le]
  have hc_pow : c * c ^ (s - 1) = c ^ s := by
    have h1 := (Real.rpow_add hc 1 (s - 1)).symm
    rw [Real.rpow_one, add_sub_cancel] at h1; exact h1
  linear_combination x ^ (s - 1) * g (c * x) * hc_pow

private lemma integrableOn_Ioi_rpow_mul_comp_mul_left_conv {g : ℝ → ℝ} {s c : ℝ} (hc : 0 < c)
    (hg : IntegrableOn (fun w : ℝ ↦ w ^ (s - 1) * g w) (Ioi 0)) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * g (c * x)) (Ioi 0) := by
  have h1 : IntegrableOn (fun w : ℝ ↦ c ^ (-s) * (w ^ (s - 1) * g w))
      ((fun x : ℝ ↦ c * x) '' Ioi 0) := by
    rw [mul_left_image_Ioi_conv hc]; exact hg.const_mul (c ^ (-s))
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ hasDerivWithinAt_mul_left_conv c (Ioi 0) x) (injOn_mul_left_conv hc (Ioi 0))] at h1
  refine IntegrableOn.congr_fun h1 (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  have hscale := abs_deriv_mul_left_smul_rpow_conv (s := s) hc (fun w ↦ c ^ (-s) * g w) hx
  have hcancel : c ^ s * c ^ (-s) = 1 := by
    rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
  calc |c| • (c ^ (-s) * ((c * x) ^ (s - 1) * g (c * x)))
      = |c| • ((c * x) ^ (s - 1) * (c ^ (-s) * g (c * x))) := by simp only [smul_eq_mul]; ring
    _ = c ^ s * (x ^ (s - 1) * (c ^ (-s) * g (c * x))) := hscale
    _ = x ^ (s - 1) * g (c * x) := by linear_combination x ^ (s - 1) * g (c * x) * hcancel

private lemma mellin_comp_mul_left_conv (g : ℝ → ℝ) {s c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * g (c * x) =
      c ^ (-s) * ∫ w in Ioi (0 : ℝ), w ^ (s - 1) * g w := by
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ hasDerivWithinAt_mul_left_conv c (Ioi 0) x) (injOn_mul_left_conv hc (Ioi 0))
    (fun w : ℝ ↦ w ^ (s - 1) * g w)
  rw [mul_left_image_Ioi_conv hc,
    setIntegral_congr_fun measurableSet_Ioi
      (fun x hx ↦ abs_deriv_mul_left_smul_rpow_conv hc g hx),
    integral_const_mul] at hsub
  rw [hsub, ← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma setIntegral_swap_of_nonneg_conv {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ f x y)
    (hf_x : ∀ y ∈ T, IntegrableOn (fun x ↦ f x y) S)
    (hf_y : IntegrableOn (fun y ↦ ∫ x in S, f x y) T) :
    IntegrableOn (fun x ↦ ∫ y in T, f x y) S ∧
      (∫ x in S, ∫ y in T, f x y = ∫ y in T, ∫ x in S, f x y) := by
  have hprod : Integrable (Function.uncurry f) ((volume.restrict S).prod (volume.restrict T)) := by
    rw [integrable_prod_iff' hf_meas.aestronglyMeasurable]
    refine ⟨eventually_of_mem (self_mem_ae_restrict hT) fun y hy ↦ hf_x y hy, ?_⟩
    exact IntegrableOn.congr_fun hf_y
      (fun y hy ↦ setIntegral_congr_fun hS fun x hx ↦ (Real.norm_of_nonneg (hf_nn x hx y hy)).symm)
      hT
  have hint_left : IntegrableOn (fun x ↦ ∫ y in T, f x y) S :=
    IntegrableOn.congr_fun hprod.integral_norm_prod_left
      (fun x hx ↦ setIntegral_congr_fun hT fun y hy ↦ Real.norm_of_nonneg (hf_nn x hx y hy)) hS
  exact ⟨hint_left, integral_integral_swap hprod⟩

private lemma integrableOn_Ioc_zero_one_rpow_conv {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun u : ℝ ↦ u ^ (p - 1)) (Ioc (0 : ℝ) 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact intervalIntegral.intervalIntegrable_rpow' (by linarith)

private lemma rpow_le_max_Icc_conv {a b x α : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    x ^ α ≤ max (a ^ α) (b ^ α) := by
  rcases le_total 0 α with hα | hα
  · exact (Real.rpow_le_rpow (ha.trans_le hax).le hxb hα).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hax hα).trans (le_max_left _ _)

private lemma mellin_sectorialMeijerG_real_eq_conv {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (hvalid : Complex.MeijerGValid m n p q a b) {s : ℝ}
    (hs : Complex.InMeijerGStrip m n p q a b s) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * Real.sectorialMeijerG m n p q a b x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * Real.sectorialMeijerG m n p q a b x =
        (Complex.meijerGKernelReal m n p q a b (s : ℂ)).re := by
  have hm := Real.hasMellin_sectorialMeijerG hvalid (z := (s : ℂ)) (by simpa using hs)
  have hintR : IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * Real.sectorialMeijerG m n p q a b x) (Ioi 0)
    := by
    have hre : IntegrableOn (fun x : ℝ ↦
        ((x : ℂ) ^ ((s : ℂ) - 1) • (Real.sectorialMeijerG m n p q a b x : ℂ)).re) (Ioi 0) :=
      Complex.reCLM.integrable_comp hm.1
    refine IntegrableOn.congr_fun hre (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    have hp : (x : ℂ) ^ ((s : ℂ) - 1) = ((x ^ (s - 1) : ℝ) : ℂ) := by
      rw [show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hx.le]
    rw [smul_eq_mul, hp, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨hintR, ?_⟩
  have hre_int := Complex.reCLM.integral_comp_comm hm.1
  have h1 := congrArg Complex.re hm.2
  rw [mellin, ← Complex.reCLM_apply, ← hre_int] at h1
  rw [← h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  have hp : (x : ℂ) ^ ((s : ℂ) - 1) = ((x ^ (s - 1) : ℝ) : ℂ) := by
    rw [show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hx.le]
  rw [Complex.reCLM_apply, smul_eq_mul, hp, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integrableOn_one_add_rpow_mul_rpow_neg {A c₀ : ℝ} (hA : 0 < A) (hc₀ : c₀ < 1)
    (hAc₀ : 1 < A + c₀) :
    IntegrableOn (fun γ : ℝ ↦ (1 + γ) ^ (-A) * γ ^ (-c₀)) (Ioi 0) := by
  have h1 : IntegrableOn (fun γ : ℝ ↦ (1 + γ) ^ (-A) * γ ^ (-c₀)) (Ioc 0 1) := by
    refine (integrableOn_Ioc_zero_one_rpow_conv (sub_pos.mpr hc₀)).mono'
      (by fun_prop : Measurable fun γ : ℝ ↦ (1 + γ) ^ (-A) * γ ^ (-c₀)).aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with γ hγ
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hγ.1]) _)
      (Real.rpow_nonneg hγ.1.le _)), show (1 - c₀) - 1 = -c₀ by ring]
    have hle : (1 + γ) ^ (-A) ≤ 1 := by
      rw [Real.rpow_neg (by linarith [hγ.1])]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [hγ.1]) hA.le)
    exact mul_le_of_le_one_left (Real.rpow_nonneg hγ.1.le _) hle
  have h2 : IntegrableOn (fun γ : ℝ ↦ (1 + γ) ^ (-A) * γ ^ (-c₀)) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(A + c₀) < -1) zero_lt_one).mono'
      (by fun_prop : Measurable fun γ : ℝ ↦ (1 + γ) ^ (-A) * γ ^ (-c₀)).aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with γ (hγ : 1 < γ)
    have hγ0 : 0 < γ := zero_lt_one.trans hγ
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg hγ0.le _))]
    have hle : (1 + γ) ^ (-A) ≤ γ ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos hγ0 (by linarith) (neg_nonpos.mpr hA.le)
    calc (1 + γ) ^ (-A) * γ ^ (-c₀) ≤ γ ^ (-A) * γ ^ (-c₀) :=
          mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hγ0.le _)
      _ = γ ^ (-(A + c₀)) := by rw [← Real.rpow_add hγ0]; congr 1; ring
  rw [← Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
  exact h1.union h2

private lemma continuousOn_meijerG1111_conv {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_cont : ContinuousOn g (Ioi 0)) {A c₀ M : ℝ} (hA : 0 < A) (hc₀ : c₀ < 1)
    (hAc₀ : 1 < A + c₀) (hM : 0 < M) (hg_bd : ∀ x : ℝ, 0 < x → |g x| ≤ M * x ^ (-c₀)) :
    ContinuousOn (fun w : ℝ ↦ ∫ γ in Ioi (0 : ℝ), Real.sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ * g
      (w * γ))
      (Ioi 0) := by
  intro w₀ (hw₀ : 0 < w₀)
  let K : ℝ := Real.Gamma A * (M * max ((w₀ / 2) ^ (-c₀)) ((3 * w₀ / 2) ^ (-c₀)))
  have hball : Ioo (w₀ / 2) (3 * w₀ / 2) ∈ 𝓝 w₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hint_bd : IntegrableOn (fun γ : ℝ ↦ K * ((1 + γ) ^ (-A) * γ ^ (-c₀))) (Ioi 0) :=
    (integrableOn_one_add_rpow_mul_rpow_neg hA hc₀ hAc₀).const_mul K
  refine (continuousAt_of_dominated (μ := volume.restrict (Ioi 0))
    (bound := fun γ : ℝ ↦ K * ((1 + γ) ^ (-A) * γ ^ (-c₀))) ?_ ?_ hint_bd ?_).continuousWithinAt
  · filter_upwards [hball] with w _
    exact ((Real.measurable_sectorialMeijerG 1 1 1 1 ![1 - A] ![0]).mul
      (hg_meas.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  · filter_upwards [hball] with w hw
    refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun γ (hγ : 0 < γ) ↦ ?_
    have hw0 : 0 < w := (half_pos hw₀).trans hw.1
    rw [norm_mul, Real.norm_of_nonneg (by
      rw [Real.sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg hA hγ]
      exact mul_nonneg (Real.Gamma_pos_of_pos hA).le (Real.rpow_nonneg (by linarith) _)),
      Real.sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg hA hγ]
    have hbd1 : |g (w * γ)| ≤ M * (w * γ) ^ (-c₀) := hg_bd (w * γ) (mul_pos hw0 hγ)
    have hbd2 : w ^ (-c₀) ≤ max ((w₀ / 2) ^ (-c₀)) ((3 * w₀ / 2) ^ (-c₀)) :=
      rpow_le_max_Icc_conv (half_pos hw₀) hw.1.le hw.2.le
    calc Real.Gamma A * (1 + γ) ^ (-A) * |g (w * γ)|
        ≤ Real.Gamma A * (1 + γ) ^ (-A) * (M * (w * γ) ^ (-c₀)) :=
          mul_le_mul_of_nonneg_left hbd1
            (mul_nonneg (Real.Gamma_pos_of_pos hA).le (Real.rpow_nonneg (by linarith) _))
      _ = Real.Gamma A * (M * w ^ (-c₀)) * ((1 + γ) ^ (-A) * γ ^ (-c₀)) := by
          rw [Real.mul_rpow hw0.le hγ.le]; ring
      _ ≤ K * ((1 + γ) ^ (-A) * γ ^ (-c₀)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hbd2 hM.le) (Real.Gamma_pos_of_pos hA).le)
            (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hγ.le _))
  · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun γ (hγ : 0 < γ) ↦ ?_
    have hg_at : ContinuousAt g (w₀ * γ) := hg_cont.continuousAt (Ioi_mem_nhds (mul_pos hw₀ hγ))
    have hmul : ContinuousAt (fun w : ℝ ↦ w * γ) w₀ := continuousAt_id.mul continuousAt_const
    exact continuousAt_const.mul (hg_at.comp (x := w₀) hmul)

private lemma mellin_meijerG1111_conv_mg {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ z, 0 ≤ g z) {A s M : ℝ} (hA : -(A - 1) < s) (hs1 : s < 1)
    (hg_int : IntegrableOn (fun z : ℝ ↦ z ^ (s - 1) * g z) (Ioi 0))
    (hg_mellin : ∫ z in Ioi (0 : ℝ), z ^ (s - 1) * g z = M) :
    IntegrableOn (fun w : ℝ ↦ w ^ (s - 1) *
        (∫ γ in Ioi (0 : ℝ), Real.sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ * g (w * γ))) (Ioi 0) ∧
      ∫ w in Ioi (0 : ℝ), w ^ (s - 1) *
        (∫ γ in Ioi (0 : ℝ), Real.sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ * g (w * γ)) =
        M * (Real.Gamma (1 - s) * Real.Gamma (A - 1 + s)) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have h1sA : 1 - s < A := by linarith
  have hA0 : 0 < A := h1s.trans h1sA
  let k : ℝ → ℝ := Real.sectorialMeijerG 1 1 1 1 ![1 - A] ![0]
  have hk_nn : ∀ γ : ℝ, 0 ≤ k γ := fun γ ↦ by
    dsimp only [k]
    rcases le_or_gt γ 0 with hγ | hγ
    · rw [Real.sectorialMeijerG_of_nonpos _ _ _ _ _ _ hγ]
    · rw [Real.sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg hA0 hγ]
      exact mul_nonneg (Real.Gamma_pos_of_pos hA0).le (Real.rpow_nonneg (by linarith) _)
  have hk_mellin : IntegrableOn (fun γ : ℝ ↦ γ ^ ((1 - s) - 1) * k γ) (Ioi 0) ∧
      ∫ γ in Ioi (0 : ℝ), γ ^ ((1 - s) - 1) * k γ =
        Real.Gamma (1 - s) * Real.Gamma (A - 1 + s) := by
    have hm := mellin_sectorialMeijerG_real_eq_conv (Complex.meijerGValid_one_one_one_one hA0)
      ((Complex.inMeijerGStrip_one_one_one_one_iff A (1 - s)).mpr ⟨h1s, h1sA⟩)
    have hker : Complex.meijerGKernelReal 1 1 1 1 ![1 - A] ![0] ((1 - s : ℝ) : ℂ) =
        ((Real.Gamma (1 - s) * Real.Gamma (A - 1 + s) : ℝ) : ℂ) := by
      rw [Complex.meijerGKernelReal_apply, Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one,
        Fin.prod_univ_one]
      change (Complex.Gamma ((0 : ℂ) + ((1 - s : ℝ) : ℂ)) *
          Complex.Gamma (1 - ((1 - A : ℝ) : ℂ) - ((1 - s : ℝ) : ℂ))) / (1 * 1) = _
      rw [zero_add, mul_one, div_one,
        show (1 : ℂ) - ((1 - A : ℝ) : ℂ) - ((1 - s : ℝ) : ℂ) = ((A - 1 + s : ℝ) : ℂ) by
          push_cast; ring,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.ofReal_mul]
    rw [hker, Complex.ofReal_re] at hm
    exact hm
  let f : ℝ → ℝ → ℝ := fun w γ ↦ w ^ (s - 1) * (k γ * g (γ * w))
  have hf_meas : Measurable (Function.uncurry f) := by
    change Measurable (fun p : ℝ × ℝ ↦ p.1 ^ (s - 1) * (k p.2 * g (p.2 * p.1)))
    have hk_meas : Measurable k := Real.measurable_sectorialMeijerG 1 1 1 1 ![1 - A] ![0]
    fun_prop
  have hf_x : ∀ γ ∈ Ioi (0 : ℝ), IntegrableOn (fun w ↦ f w γ) (Ioi 0) := fun γ hγ ↦
    IntegrableOn.congr_fun
      ((integrableOn_Ioi_rpow_mul_comp_mul_left_conv hγ hg_int).const_mul (k γ))
      (fun w _ ↦ by dsimp only [f]; ring) measurableSet_Ioi
  have hf_eq : ∀ γ ∈ Ioi (0 : ℝ),
      (∫ w in Ioi (0 : ℝ), f w γ) = M * (γ ^ ((1 - s) - 1) * k γ) := fun γ hγ ↦ by
    have hcon : (∫ w in Ioi (0 : ℝ), f w γ) =
        k γ * ∫ w in Ioi (0 : ℝ), w ^ (s - 1) * g (γ * w) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by dsimp only [f]; ring
    rw [hcon, mellin_comp_mul_left_conv g hγ, hg_mellin, sub_sub_cancel_left]; ring
  have hf_y : IntegrableOn (fun γ ↦ ∫ w in Ioi (0 : ℝ), f w γ) (Ioi 0) :=
    IntegrableOn.congr_fun (hk_mellin.1.const_mul M)
      (fun γ hγ ↦ (hf_eq γ hγ).symm) measurableSet_Ioi
  have hswap := setIntegral_swap_of_nonneg_conv measurableSet_Ioi measurableSet_Ioi hf_meas
    (fun w (hw : 0 < w) γ _ ↦ mul_nonneg (Real.rpow_nonneg hw.le _)
      (mul_nonneg (hk_nn γ) (hg_nn (γ * w))))
    hf_x hf_y
  have hfun : ∀ w ∈ Ioi (0 : ℝ),
      (∫ γ in Ioi (0 : ℝ), f w γ) =
        w ^ (s - 1) * (∫ γ in Ioi (0 : ℝ), k γ * g (w * γ)) := fun w _ ↦ by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ by dsimp only [f]; rw [mul_comm γ w]
  refine ⟨IntegrableOn.congr_fun hswap.1 hfun measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hfun, hswap.2,
    setIntegral_congr_fun measurableSet_Ioi hf_eq, integral_const_mul, hk_mellin.2]

end Helpers

/-! ### 1. Prudnikov Vol. 3 Eq. (2.25.1.1) Convolution for $G_{1,3}^{3,1}$ -/

namespace Complex

/-- Validity of `Complex.sectorialMeijerG 3 1 1 3 ![0] ![b₁, b₂, A - 1]` for `A > 0`, `-b₁ < 1`, and
`-b₂ < 1`. -/
theorem meijerGValid_one_three_three_one {A b₁ b₂ : ℝ} (hA : 0 < A) (h₁ : -b₁ < 1)
    (h₂ : -b₂ < 1) :
    MeijerGValid 3 1 1 3 ![0] ![b₁, b₂, A - 1] := by
  rw [meijerGValid_iff]
  refine ⟨le_rfl, le_rfl, by norm_num, ?_⟩
  rw [separatesMeijerGPoles_iff]
  intro j _ i _
  fin_cases i; fin_cases j
  · simpa using h₁
  · simpa using h₂
  · simpa using sub_lt_self 1 hA

/-- Strip characterization for $G_{1,3}^{3,1}(w \mid 0 ; b_1, b_2, A - 1)$:
`InMeijerGStrip 3 1 1 3 ![0] ![b₁, b₂, A - 1] σ ↔ -b₁ < σ ∧ -b₂ < σ ∧ -(A - 1) < σ ∧ σ < 1`. -/
theorem inMeijerGStrip_one_three_three_one_iff (A b₁ b₂ σ : ℝ) :
    InMeijerGStrip 3 1 1 3 ![0] ![b₁, b₂, A - 1] σ ↔
      -b₁ < σ ∧ -b₂ < σ ∧ -(A - 1) < σ ∧ σ < 1 := by
  rw [inMeijerGStrip_iff]
  constructor
  · rintro ⟨hL, hR⟩
    exact ⟨by simpa using hL 0 (by decide), by simpa using hL 1 (by decide),
      by simpa using hL 2 (by decide), by simpa using hR 0 (by decide)⟩
  · rintro ⟨h₁, h₂, hA, h1⟩
    refine ⟨fun j _ ↦ ?_, fun i _ ↦ ?_⟩
    · fin_cases j
      · simpa using h₁
      · simpa using h₂
      · simpa using hA
    · fin_cases i; simpa using h1

end Complex

namespace Real

private lemma meijerGKernelReal_zero_two_two_zero_conv (b₁ b₂ s : ℝ) :
    Complex.meijerGKernelReal 2 0 0 2 Fin.elim0 ![b₁, b₂] (s : ℂ) =
      ((Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) : ℝ) : ℂ) := by
  rw [Complex.meijerGKernelReal_apply, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_zero,
    Fin.prod_univ_zero]
  change ((Complex.Gamma ((b₁ : ℂ) + s) * Complex.Gamma ((b₂ : ℂ) + s)) * 1) / ((1 * 1) * 1) = _
  simp only [mul_one, div_one]
  rw [← Complex.ofReal_add, ← Complex.ofReal_add, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, Complex.ofReal_mul]

private lemma meijerGKernelReal_one_three_three_one (A b₁ b₂ s : ℝ) :
    Complex.meijerGKernelReal 3 1 1 3 ![0] ![b₁, b₂, A - 1] (s : ℂ) =
      ((Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) * Real.Gamma (1 - s) *
        Real.Gamma (A - 1 + s) : ℝ) : ℂ) := by
  rw [Complex.meijerGKernelReal_apply, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_one,
    Fin.prod_univ_one]
  change ((Complex.Gamma ((b₁ : ℂ) + s) * Complex.Gamma ((b₂ : ℂ) + s) *
      Complex.Gamma (((A - 1 : ℝ) : ℂ) + s)) *
      Complex.Gamma (1 - (0 : ℂ) - s)) / ((1 * 1 * 1) * 1) = _
  simp only [mul_one, div_one, sub_zero]
  rw [← Complex.ofReal_add, ← Complex.ofReal_add,
    show ((A - 1 : ℝ) : ℂ) + (s : ℂ) = ((A - 1 + s : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  push_cast; ring

/-- **Prudnikov Vol. 3 Eq. (2.25.1.1) for $G_{1,3}^{3,1}$**: convolution representation of
$G_{1,3}^{3,1}(w \mid 0 ; b_1, b_2, A-1)$ on $(0, \infty)$ for $A > 0$, $-b_1 < 1$, $-b_2 < 1$:
$$G_{1,3}^{3,1}\!\left(w \,\middle|\,
    \begin{smallmatrix}0\\ b_1, b_2, A-1\end{smallmatrix}\right)
  = \int_0^\infty G_{1,1}^{1,1}\!\left(\gamma \,\middle|\,
    \begin{smallmatrix}1-A\\ 0\end{smallmatrix}\right)
    G_{0,2}^{2,0}\!\left(w \gamma \,\middle|\,
    \begin{smallmatrix}-\\ b_1, b_2\end{smallmatrix}\right)\mathrm{d}\gamma.$$ -/
theorem sectorialMeijerG_one_three_three_one_eq_integral {A b₁ b₂ w : ℝ} (hA : 0 < A) (h₁ : -b₁ < 1)
    (h₂ : -b₂ < 1) (hw : 0 < w) :
    sectorialMeijerG 3 1 1 3 ![0] ![b₁, b₂, A - 1] w =
      ∫ γ in Ioi (0 : ℝ), sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ *
        sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (w * γ) := by
  let g : ℝ → ℝ := sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂]
  let f : ℝ → ℝ := fun u ↦ ∫ γ in Ioi (0 : ℝ), sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ * g (u * γ)
  have hg_val : Complex.MeijerGValid 2 0 0 2 Fin.elim0 ![b₁, b₂] :=
    Complex.meijerGValid_zero_two_two_zero b₁ b₂
  let lo : ℝ := max (-b₁) (max (-b₂) (-(A - 1)))
  have hlo : lo < 1 := max_lt h₁ (max_lt h₂ (by linarith))
  have hlo_b1 : -b₁ ≤ lo := le_max_left _ _
  have hlo_b2 : -b₂ ≤ lo := (le_max_left _ _).trans (le_max_right _ _)
  have hlo_A : -(A - 1) ≤ lo := (le_max_right _ _).trans (le_max_right _ _)
  let c₀ : ℝ := (lo + 1) / 2
  have hc₀_lo : lo < c₀ := by dsimp [c₀]; linarith
  have hc₀_1 : c₀ < 1 := by dsimp [c₀]; linarith
  have hc₀_strip : Complex.InMeijerGStrip 2 0 0 2 Fin.elim0 ![b₁, b₂] c₀ :=
    (Complex.inMeijerGStrip_zero_two_two_zero_iff b₁ b₂ c₀).mpr
      ⟨hlo_b1.trans_lt hc₀_lo, hlo_b2.trans_lt hc₀_lo⟩
  obtain ⟨M, hM, hg_bd⟩ := norm_sectorialMeijerG_le_rpow hg_val hc₀_strip
  have hfc : ContinuousOn f (Ioi 0) :=
    continuousOn_meijerG1111_conv (measurable_sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂])
      (continuousOn_sectorialMeijerG hg_val) hA hc₀_1 (by linarith [hlo_A.trans_lt hc₀_lo]) hM hg_bd
  have hmellin_all : ∀ s : ℝ, -b₁ < s → -b₂ < s → -(A - 1) < s → s < 1 →
      IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * f u) (Ioi 0) ∧
        ∫ u in Ioi (0 : ℝ), u ^ (s - 1) * f u =
          Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) *
            Real.Gamma (1 - s) * Real.Gamma (A - 1 + s) := by
    intro s hsa hsb hsA hs1
    have hm_g := mellin_sectorialMeijerG_real_eq_conv hg_val
      ((Complex.inMeijerGStrip_zero_two_two_zero_iff b₁ b₂ s).mpr ⟨hsa, hsb⟩)
    have hg_mellin : ∫ z in Ioi (0 : ℝ), z ^ (s - 1) * g z =
        Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) := by
      rw [hm_g.2, meijerGKernelReal_zero_two_two_zero_conv, Complex.ofReal_re]
    have hconv := mellin_meijerG1111_conv_mg (measurable_sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁,
      b₂])
      (sectorialMeijerG_zero_two_two_zero_nonneg b₁ b₂) hsA hs1 hm_g.1 hg_mellin
    exact ⟨hconv.1, by rw [hconv.2]; ring⟩
  let σ₁ : ℝ := lo + (1 - lo) / 4
  let σ₂ : ℝ := lo + 3 * (1 - lo) / 4
  have hlo₁ : lo < σ₁ := by dsimp [σ₁]; linarith
  have hlo₂ : lo < σ₂ := by dsimp [σ₂]; linarith
  have h1a : -b₁ < σ₁ := hlo_b1.trans_lt hlo₁
  have h1b : -b₂ < σ₁ := hlo_b2.trans_lt hlo₁
  have h1A : -(A - 1) < σ₁ := hlo_A.trans_lt hlo₁
  have h11 : σ₁ < 1 := by dsimp [σ₁]; linarith
  have h2a : -b₁ < σ₂ := hlo_b1.trans_lt hlo₂
  have h2b : -b₂ < σ₂ := hlo_b2.trans_lt hlo₂
  have h2A : -(A - 1) < σ₂ := hlo_A.trans_lt hlo₂
  have h21 : σ₂ < 1 := by dsimp [σ₂]; linarith
  have heq := sectorialMeijerG_eqOn_Ioi_of_mellin_eqOn_Ioo
    (Complex.meijerGValid_one_three_three_one hA h₁ h₂) hfc
    ((Complex.inMeijerGStrip_one_three_three_one_iff A b₁ b₂ σ₁).mpr ⟨h1a, h1b, h1A, h11⟩)
    ((Complex.inMeijerGStrip_one_three_three_one_iff A b₁ b₂ σ₂).mpr ⟨h2a, h2b, h2A, h21⟩)
    (mellinConvergent_ofReal_of_integrableOn (hmellin_all σ₁ h1a h1b h1A h11).1)
    (mellinConvergent_ofReal_of_integrableOn (hmellin_all σ₂ h2a h2b h2A h21).1)
    (c := σ₁) (d := σ₂) (by dsimp [σ₁, σ₂]; linarith) le_rfl le_rfl
    fun s hs ↦ by
      rw [(hmellin_all s (h1a.trans hs.1) (h1b.trans hs.1) (h1A.trans hs.1) (hs.2.trans h21)).2,
        meijerGKernelReal_one_three_three_one, Complex.ofReal_re]
  exact (heq hw).symm

/-- **Prudnikov Vol. 3 Eq. (2.25.1.1)** integral evaluation for $(1 + \gamma)^{-A} G_{0,2}^{2,0}$:
$$\int_0^\infty (1 + \gamma)^{-A} G_{0,2}^{2,0}\!\left(w \gamma \,\middle|\,
    \begin{smallmatrix}-\\ b_1, b_2\end{smallmatrix}\right)\mathrm{d}\gamma
  = \frac{1}{\Gamma(A)} G_{1,3}^{3,1}\!\left(w \,\middle|\,
    \begin{smallmatrix}0\\ b_1, b_2, A-1\end{smallmatrix}\right).$$ -/
theorem integral_one_add_rpow_mul_sectorialMeijerG_zero_two_two_zero {A b₁ b₂ w : ℝ} (hA : 0 < A)
    (h₁ : -b₁ < 1) (h₂ : -b₂ < 1) (hw : 0 < w) :
    ∫ γ in Ioi (0 : ℝ), (1 + γ) ^ (-A) * sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (w * γ) =
      (1 / Real.Gamma A) * sectorialMeijerG 3 1 1 3 ![0] ![b₁, b₂, A - 1] w := by
  rw [sectorialMeijerG_one_three_three_one_eq_integral hA h₁ h₂ hw, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
  rw [one_add_rpow_neg_eq_sectorialMeijerG hA hγ, mul_assoc]

/-- Strict positivity of $G_{1,3}^{3,1}(w \mid 0 ; b_1, b_2, A-1)$ for $A > 0$, $-b_1 < 1$,
$-b_2 < 1$, and $w > 0$. -/
theorem sectorialMeijerG_one_three_three_one_pos {A b₁ b₂ w : ℝ} (hA : 0 < A) (h₁ : -b₁ < 1) (h₂ :
    -b₂ < 1)
    (hw : 0 < w) :
    0 < sectorialMeijerG 3 1 1 3 ![0] ![b₁, b₂, A - 1] w := by
  let lo : ℝ := max (-b₁) (max (-b₂) (-(A - 1)))
  have hlo : lo < 1 := max_lt h₁ (max_lt h₂ (by linarith))
  have hlo_b1 : -b₁ ≤ lo := le_max_left _ _
  have hlo_b2 : -b₂ ≤ lo := (le_max_left _ _).trans (le_max_right _ _)
  have hlo_A : -(A - 1) ≤ lo := (le_max_right _ _).trans (le_max_right _ _)
  let c₀ : ℝ := (lo + 1) / 2
  have hc₀_lo : lo < c₀ := by dsimp [c₀]; linarith
  have hc₀_1 : c₀ < 1 := by dsimp [c₀]; linarith
  have hc₀_0220 : Complex.InMeijerGStrip 2 0 0 2 Fin.elim0 ![b₁, b₂] c₀ :=
    (Complex.inMeijerGStrip_zero_two_two_zero_iff b₁ b₂ c₀).mpr
      ⟨hlo_b1.trans_lt hc₀_lo, hlo_b2.trans_lt hc₀_lo⟩
  obtain ⟨M, _, hg_bd⟩ := norm_sectorialMeijerG_le_rpow (Complex.meijerGValid_zero_two_two_zero b₁
    b₂)
    hc₀_0220
  have hint_prod : IntegrableOn (fun γ : ℝ ↦
      sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ * sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (w *
        γ)) (Ioi 0) := by
    let K : ℝ := Real.Gamma A * M * w ^ (-c₀)
    have hint_dom : IntegrableOn (fun γ : ℝ ↦ K * ((1 + γ) ^ (-A) * γ ^ (-c₀))) (Ioi 0) :=
      (integrableOn_one_add_rpow_mul_rpow_neg hA hc₀_1
        (by linarith [hlo_A.trans_lt hc₀_lo])).const_mul K
    refine hint_dom.mono'
      ((by fun_prop : Measurable fun γ : ℝ ↦ sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ *
        sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (w * γ)).aestronglyMeasurable) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with γ (hγ : 0 < γ)
    rw [norm_mul, Real.norm_of_nonneg (by
      rw [sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg hA hγ]
      exact mul_nonneg (Real.Gamma_pos_of_pos hA).le (Real.rpow_nonneg (by linarith) _)),
      sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg hA hγ]
    have hbd := hg_bd (w * γ) (mul_pos hw hγ)
    rw [Real.mul_rpow hw.le hγ.le] at hbd
    calc Real.Gamma A * (1 + γ) ^ (-A) * |sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (w * γ)|
        ≤ Real.Gamma A * (1 + γ) ^ (-A) * (M * (w ^ (-c₀) * γ ^ (-c₀))) :=
          mul_le_mul_of_nonneg_left hbd
            (mul_nonneg (Real.Gamma_pos_of_pos hA).le (Real.rpow_nonneg (by linarith) _))
      _ = K * ((1 + γ) ^ (-A) * γ ^ (-c₀)) := by dsimp [K]; ring
  rw [sectorialMeijerG_one_three_three_one_eq_integral hA h₁ h₂ hw,
    setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun γ : ℝ ↦
        sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ * sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (w *
          γ)) :=
      fun γ (hγ : 0 < γ) ↦ by
        rw [Function.mem_support, sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg hA
          hγ]
        exact (mul_pos (mul_pos (Real.Gamma_pos_of_pos hA)
          (Real.rpow_pos_of_pos (by linarith) _))
          (sectorialMeijerG_zero_two_two_zero_pos b₁ b₂ (mul_pos hw hγ))).ne'
    rw [inter_eq_self_of_subset_right hsub, Real.volume_Ioi]; exact ENNReal.coe_lt_top
  · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun γ (hγ : 0 < γ) ↦ ?_
    change 0 ≤ sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ * sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁,
      b₂] (w * γ)
    rw [sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg hA hγ]
    exact mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hA).le (Real.rpow_nonneg (by linarith) _))
      (sectorialMeijerG_zero_two_two_zero_nonneg b₁ b₂ (w * γ))
  · exact hint_prod

/-- Nonnegativity of $G_{1,3}^{3,1}(w \mid 0 ; b_1, b_2, A-1)$ for all $A, b_1, b_2, w$. -/
theorem sectorialMeijerG_one_three_three_one_nonneg (A b₁ b₂ w : ℝ) :
    0 ≤ sectorialMeijerG 3 1 1 3 ![0] ![b₁, b₂, A - 1] w := by
  by_cases h : 0 < A ∧ -b₁ < 1 ∧ -b₂ < 1
  · by_cases hw : 0 < w
    · exact (sectorialMeijerG_one_three_three_one_pos h.1 h.2.1 h.2.2 hw).le
    · rw [sectorialMeijerG_of_nonpos _ _ _ _ _ _ (not_lt.mp hw)]
  · rw [sectorialMeijerG_of_not_valid]
    intro hv
    have hS := (Complex.inMeijerGStrip_one_three_three_one_iff A b₁ b₂ _).mp
      (Complex.meijerGAbscissa_mem_inMeijerGStrip hv.2.2.2)
    exact h ⟨by linarith, hS.1.trans hS.2.2.2, hS.2.1.trans hS.2.2.2⟩

end Real

/-! ### 2. Prudnikov Vol. 3 Eq. (2.25.1.1) Convolution for $G_{2,4}^{3,2}$ -/

namespace Complex

/-- Validity of `Complex.sectorialMeijerG 3 2 2 4 ![1 - α, 0] ![b₁, b₂, A - 1, -α]` for `A > 0`,
`-b₁ < min α 1`, `-b₂ < min α 1`, and `1 - A < α`. -/
theorem meijerGValid_two_four_three_two {α A b₁ b₂ : ℝ} (hA : 0 < A) (h₁ : -b₁ < min α 1)
    (h₂ : -b₂ < min α 1) (hAα : 1 - A < α) :
    MeijerGValid 3 2 2 4 ![1 - α, 0] ![b₁, b₂, A - 1, -α] := by
  rw [meijerGValid_iff]
  refine ⟨by decide, le_rfl, by norm_num, ?_⟩
  rw [separatesMeijerGPoles_iff]
  intro j hj i _
  fin_cases i <;> fin_cases j
  · simpa using h₁.trans_le (min_le_left _ _)
  · simpa using h₂.trans_le (min_le_left _ _)
  · simpa using hAα
  · exact absurd hj (by decide)
  · simpa using h₁.trans_le (min_le_right _ _)
  · simpa using h₂.trans_le (min_le_right _ _)
  · simpa using sub_lt_self 1 hA
  · exact absurd hj (by decide)

/-- Strip characterization for $G_{2,4}^{3,2}(w \mid 1-\alpha, 0 ; b_1, b_2, A-1, -\alpha)$:
`InMeijerGStrip 3 2 2 4 ![1 - α, 0] ![b₁, b₂, A - 1, -α] σ ↔`
`-b₁ < σ ∧ -b₂ < σ ∧ -(A - 1) < σ ∧ σ < α ∧ σ < 1`. -/
theorem inMeijerGStrip_two_four_three_two_iff (α A b₁ b₂ σ : ℝ) :
    InMeijerGStrip 3 2 2 4 ![1 - α, 0] ![b₁, b₂, A - 1, -α] σ ↔
      -b₁ < σ ∧ -b₂ < σ ∧ -(A - 1) < σ ∧ σ < α ∧ σ < 1 := by
  rw [inMeijerGStrip_iff]
  constructor
  · rintro ⟨hL, hR⟩
    exact ⟨by simpa using hL 0 (by decide), by simpa using hL 1 (by decide),
      by simpa using hL 2 (by decide), by simpa [sub_sub_cancel] using hR 0 (by decide),
      by simpa using hR 1 (by decide)⟩
  · rintro ⟨h₁, h₂, hA, hα, h1⟩
    refine ⟨fun j hj ↦ ?_, fun i _ ↦ ?_⟩
    · fin_cases j
      · simpa using h₁
      · simpa using h₂
      · simpa using hA
      · exact absurd hj (by decide)
    · fin_cases i
      · simpa [sub_sub_cancel] using hα
      · simpa using h1

end Complex

namespace Real

private lemma meijerGKernelReal_one_three_two_one_conv {α b₁ b₂ s : ℝ} (hsα : s < α) :
    Complex.meijerGKernelReal 2 1 1 3 ![1 - α] ![b₁, b₂, -α] (s : ℂ) =
      ((Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) / (α - s) : ℝ) : ℂ) := by
  have hαs : 0 < α - s := sub_pos.mpr hsα
  have hGc : (Real.Gamma (α - s) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hαs).ne'
  have hαc : ((α - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαs.ne'
  rw [Complex.meijerGKernelReal_apply, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_one,
    Fin.prod_univ_one]
  change ((Complex.Gamma ((b₁ : ℂ) + s) * Complex.Gamma ((b₂ : ℂ) + s) * 1) *
      Complex.Gamma (1 - ((1 - α : ℝ) : ℂ) - s)) /
    ((1 * 1 * Complex.Gamma (1 - ((-α : ℝ) : ℂ) - s)) * 1) = _
  have hG : Complex.Gamma (1 - ((-α : ℝ) : ℂ) - (s : ℂ)) =
      (((α - s) * Real.Gamma (α - s) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - ((-α : ℝ) : ℂ) - (s : ℂ) = ((α - s + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Real.Gamma_add_one hαs.ne', Complex.ofReal_mul]
  have hG1 : (1 : ℂ) - ((1 - α : ℝ) : ℂ) - (s : ℂ) = ((α - s : ℝ) : ℂ) := by push_cast; ring
  rw [mul_one, mul_one, one_mul, one_mul, hG, hG1, ← Complex.ofReal_add, ← Complex.ofReal_add,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  push_cast; field_simp [hGc, hαc]

private lemma meijerGKernelReal_two_four_three_two {α A b₁ b₂ s : ℝ} (hsα : s < α) :
    Complex.meijerGKernelReal 3 2 2 4 ![1 - α, 0] ![b₁, b₂, A - 1, -α] (s : ℂ) =
      ((Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) * Real.Gamma (1 - s) *
        Real.Gamma (A - 1 + s) / (α - s) : ℝ) : ℂ) := by
  have hαs : 0 < α - s := sub_pos.mpr hsα
  have hGc : (Real.Gamma (α - s) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hαs).ne'
  have hαc : ((α - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαs.ne'
  rw [Complex.meijerGKernelReal_apply, Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_two,
    Fin.prod_univ_two]
  change ((Complex.Gamma ((b₁ : ℂ) + s) * Complex.Gamma ((b₂ : ℂ) + s) *
      Complex.Gamma (((A - 1 : ℝ) : ℂ) + s) * 1) *
      (Complex.Gamma (1 - ((1 - α : ℝ) : ℂ) - s) * Complex.Gamma (1 - (0 : ℂ) - s))) /
    ((1 * 1 * 1 * Complex.Gamma (1 - ((-α : ℝ) : ℂ) - s)) * (1 * 1)) = _
  have hG : Complex.Gamma (1 - ((-α : ℝ) : ℂ) - (s : ℂ)) =
      (((α - s) * Real.Gamma (α - s) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - ((-α : ℝ) : ℂ) - (s : ℂ) = ((α - s + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Real.Gamma_add_one hαs.ne', Complex.ofReal_mul]
  have hG1 : (1 : ℂ) - ((1 - α : ℝ) : ℂ) - (s : ℂ) = ((α - s : ℝ) : ℂ) := by push_cast; ring
  have hG0 : (1 : ℂ) - (0 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) := by push_cast; ring
  simp only [mul_one, one_mul]
  rw [hG, hG1, hG0, ← Complex.ofReal_add, ← Complex.ofReal_add,
    show ((A - 1 : ℝ) : ℂ) + (s : ℂ) = ((A - 1 + s : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal]
  push_cast; field_simp [hGc, hαc]

/-- **Prudnikov Vol. 3 Eq. (2.25.1.1) for $G_{2,4}^{3,2}$**: convolution representation of
$G_{2,4}^{3,2}(w \mid 1-\alpha, 0 ; b_1, b_2, A-1, -\alpha)$ on $(0, \infty)$:
$$G_{2,4}^{3,2}\!\left(w \,\middle|\,
    \begin{smallmatrix}1-\alpha, 0\\ b_1, b_2, A-1, -\alpha\end{smallmatrix}\right)
  = \int_0^\infty G_{1,1}^{1,1}\!\left(\gamma \,\middle|\,
    \begin{smallmatrix}1-A\\ 0\end{smallmatrix}\right)
    G_{1,3}^{2,1}\!\left(w \gamma \,\middle|\,
    \begin{smallmatrix}1-\alpha\\ b_1, b_2, -\alpha\end{smallmatrix}\right)\mathrm{d}\gamma.$$ -/
theorem sectorialMeijerG_two_four_three_two_eq_integral {α A b₁ b₂ w : ℝ} (hA : 0 < A)
    (h₁ : -b₁ < min α 1) (h₂ : -b₂ < min α 1) (hAα : 1 - A < α) (hw : 0 < w) :
    sectorialMeijerG 3 2 2 4 ![1 - α, 0] ![b₁, b₂, A - 1, -α] w =
      ∫ γ in Ioi (0 : ℝ), sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ *
        sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α] (w * γ) := by
  have h1α : -b₁ < α := h₁.trans_le (min_le_left _ _)
  have h2α : -b₂ < α := h₂.trans_le (min_le_left _ _)
  let g : ℝ → ℝ := sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α]
  let f : ℝ → ℝ := fun u ↦ ∫ γ in Ioi (0 : ℝ), sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ * g (u * γ)
  have hg_val : Complex.MeijerGValid 2 1 1 3 ![1 - α] ![b₁, b₂, -α] :=
    Complex.meijerGValid_one_three_two_one h1α h2α
  let lo : ℝ := max (-b₁) (max (-b₂) (-(A - 1)))
  let hi : ℝ := min α 1
  have hlo_hi : lo < hi := lt_min (max_lt h1α (max_lt h2α (by linarith)))
    (max_lt (h₁.trans_le (min_le_right _ _)) (max_lt (h₂.trans_le (min_le_right _ _))
      (by linarith)))
  have hlo_b1 : -b₁ ≤ lo := le_max_left _ _
  have hlo_b2 : -b₂ ≤ lo := (le_max_left _ _).trans (le_max_right _ _)
  have hlo_A : -(A - 1) ≤ lo := (le_max_right _ _).trans (le_max_right _ _)
  let c₀ : ℝ := (lo + hi) / 2
  have hc₀_lo : lo < c₀ := by dsimp [c₀]; linarith
  have hc₀_hi : c₀ < hi := by dsimp [c₀]; linarith
  have hc₀_1 : c₀ < 1 := hc₀_hi.trans_le (min_le_right _ _)
  have hc₀_α : c₀ < α := hc₀_hi.trans_le (min_le_left _ _)
  have hc₀_1321 : Complex.InMeijerGStrip 2 1 1 3 ![1 - α] ![b₁, b₂, -α] c₀ :=
    (Complex.inMeijerGStrip_one_three_two_one_iff α b₁ b₂ c₀).mpr
      ⟨hlo_b1.trans_lt hc₀_lo, hlo_b2.trans_lt hc₀_lo, hc₀_α⟩
  obtain ⟨M, hM, hg_bd⟩ := norm_sectorialMeijerG_le_rpow hg_val hc₀_1321
  have hfc : ContinuousOn f (Ioi 0) :=
    continuousOn_meijerG1111_conv (measurable_sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α])
      (continuousOn_sectorialMeijerG hg_val) hA hc₀_1 (by linarith [hlo_A.trans_lt hc₀_lo]) hM hg_bd
  have hmellin_all : ∀ s : ℝ, -b₁ < s → -b₂ < s → -(A - 1) < s → s < α → s < 1 →
      IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * f u) (Ioi 0) ∧
        ∫ u in Ioi (0 : ℝ), u ^ (s - 1) * f u =
          Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) *
            Real.Gamma (1 - s) * Real.Gamma (A - 1 + s) / (α - s) := by
    intro s hsa hsb hsA hsα hs1
    have hm_g := mellin_sectorialMeijerG_real_eq_conv hg_val
      ((Complex.inMeijerGStrip_one_three_two_one_iff α b₁ b₂ s).mpr ⟨hsa, hsb, hsα⟩)
    have hg_mellin : ∫ z in Ioi (0 : ℝ), z ^ (s - 1) * g z =
        Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) / (α - s) := by
      rw [hm_g.2, meijerGKernelReal_one_three_two_one_conv hsα, Complex.ofReal_re]
    have hconv := mellin_meijerG1111_conv_mg (measurable_sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂,
      -α])
      (sectorialMeijerG_one_three_two_one_nonneg α b₁ b₂) hsA hs1 hm_g.1 hg_mellin
    exact ⟨hconv.1, by rw [hconv.2]; ring⟩
  let σ₁ : ℝ := lo + (hi - lo) / 4
  let σ₂ : ℝ := lo + 3 * (hi - lo) / 4
  have hlo₁ : lo < σ₁ := by dsimp [σ₁]; linarith
  have hhi₁ : σ₁ < hi := by dsimp [σ₁]; linarith
  have hlo₂ : lo < σ₂ := by dsimp [σ₂]; linarith
  have hhi₂ : σ₂ < hi := by dsimp [σ₂]; linarith
  have h1a : -b₁ < σ₁ := hlo_b1.trans_lt hlo₁
  have h1b : -b₂ < σ₁ := hlo_b2.trans_lt hlo₁
  have h1A : -(A - 1) < σ₁ := hlo_A.trans_lt hlo₁
  have h1α : σ₁ < α := hhi₁.trans_le (min_le_left _ _)
  have h11 : σ₁ < 1 := hhi₁.trans_le (min_le_right _ _)
  have h2a : -b₁ < σ₂ := hlo_b1.trans_lt hlo₂
  have h2b : -b₂ < σ₂ := hlo_b2.trans_lt hlo₂
  have h2A : -(A - 1) < σ₂ := hlo_A.trans_lt hlo₂
  have h2α : σ₂ < α := hhi₂.trans_le (min_le_left _ _)
  have h21 : σ₂ < 1 := hhi₂.trans_le (min_le_right _ _)
  have heq := sectorialMeijerG_eqOn_Ioi_of_mellin_eqOn_Ioo
    (Complex.meijerGValid_two_four_three_two hA h₁ h₂ hAα) hfc
    ((Complex.inMeijerGStrip_two_four_three_two_iff α A b₁ b₂ σ₁).mpr ⟨h1a, h1b, h1A, h1α, h11⟩)
    ((Complex.inMeijerGStrip_two_four_three_two_iff α A b₁ b₂ σ₂).mpr ⟨h2a, h2b, h2A, h2α, h21⟩)
    (mellinConvergent_ofReal_of_integrableOn (hmellin_all σ₁ h1a h1b h1A h1α h11).1)
    (mellinConvergent_ofReal_of_integrableOn (hmellin_all σ₂ h2a h2b h2A h2α h21).1)
    (c := σ₁) (d := σ₂) (by dsimp [σ₁, σ₂]; linarith) le_rfl le_rfl
    fun s hs ↦ by
      have hsα : s < α := hs.2.trans h2α
      rw [(hmellin_all s (h1a.trans hs.1) (h1b.trans hs.1) (h1A.trans hs.1) hsα
        (hs.2.trans h21)).2, meijerGKernelReal_two_four_three_two hsα, Complex.ofReal_re]
  exact (heq hw).symm

/-- **Prudnikov Vol. 3 Eq. (2.25.1.1)** integral evaluation for $(1 + \gamma)^{-A} G_{1,3}^{2,1}$:
$$\int_0^\infty (1 + \gamma)^{-A} G_{1,3}^{2,1}\!\left(w \gamma \,\middle|\,
    \begin{smallmatrix}1-\alpha\\ b_1, b_2, -\alpha\end{smallmatrix}\right)\mathrm{d}\gamma
  = \frac{1}{\Gamma(A)} G_{2,4}^{3,2}\!\left(w \,\middle|\,
    \begin{smallmatrix}1-\alpha, 0\\ b_1, b_2, A-1, -\alpha\end{smallmatrix}\right).$$ -/
theorem integral_one_add_rpow_mul_sectorialMeijerG_one_three_two_one {α A b₁ b₂ w : ℝ} (hA : 0 < A)
    (h₁ : -b₁ < min α 1) (h₂ : -b₂ < min α 1) (hAα : 1 - A < α) (hw : 0 < w) :
    ∫ γ in Ioi (0 : ℝ), (1 + γ) ^ (-A) * sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α] (w * γ) =
      (1 / Real.Gamma A) * sectorialMeijerG 3 2 2 4 ![1 - α, 0] ![b₁, b₂, A - 1, -α] w := by
  rw [sectorialMeijerG_two_four_three_two_eq_integral hA h₁ h₂ hAα hw, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
  rw [one_add_rpow_neg_eq_sectorialMeijerG hA hγ, mul_assoc]

private lemma integrableOn_meijerG1111_mul_meijerG1321 {α A b₁ b₂ w : ℝ} (hA : 0 < A)
    (h₁ : -b₁ < min α 1) (h₂ : -b₂ < min α 1) (hAα : 1 - A < α) (hw : 0 < w) :
    IntegrableOn (fun γ : ℝ ↦ sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ *
      sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α] (w * γ)) (Ioi 0) := by
  have h1α : -b₁ < α := h₁.trans_le (min_le_left _ _)
  have h2α : -b₂ < α := h₂.trans_le (min_le_left _ _)
  let lo : ℝ := max (-b₁) (max (-b₂) (-(A - 1)))
  let hi : ℝ := min α 1
  have hlo_hi : lo < hi := lt_min (max_lt h1α (max_lt h2α (by linarith)))
    (max_lt (h₁.trans_le (min_le_right _ _)) (max_lt (h₂.trans_le (min_le_right _ _))
      (by linarith)))
  have hlo_b1 : -b₁ ≤ lo := le_max_left _ _
  have hlo_b2 : -b₂ ≤ lo := (le_max_left _ _).trans (le_max_right _ _)
  have hlo_A : -(A - 1) ≤ lo := (le_max_right _ _).trans (le_max_right _ _)
  let c₀ : ℝ := (lo + hi) / 2
  have hc₀_lo : lo < c₀ := by dsimp [c₀]; linarith
  have hc₀_hi : c₀ < hi := by dsimp [c₀]; linarith
  have hc₀_1 : c₀ < 1 := hc₀_hi.trans_le (min_le_right _ _)
  have hc₀_α : c₀ < α := hc₀_hi.trans_le (min_le_left _ _)
  have hc₀_1321 : Complex.InMeijerGStrip 2 1 1 3 ![1 - α] ![b₁, b₂, -α] c₀ :=
    (Complex.inMeijerGStrip_one_three_two_one_iff α b₁ b₂ c₀).mpr
      ⟨hlo_b1.trans_lt hc₀_lo, hlo_b2.trans_lt hc₀_lo, hc₀_α⟩
  obtain ⟨M, _, hg_bd⟩ := norm_sectorialMeijerG_le_rpow (Complex.meijerGValid_one_three_two_one h1α
    h2α)
    hc₀_1321
  let K : ℝ := Real.Gamma A * M * w ^ (-c₀)
  have hint_dom : IntegrableOn (fun γ : ℝ ↦ K * ((1 + γ) ^ (-A) * γ ^ (-c₀))) (Ioi 0) :=
    (integrableOn_one_add_rpow_mul_rpow_neg hA hc₀_1
      (by linarith [hlo_A.trans_lt hc₀_lo])).const_mul K
  refine hint_dom.mono'
    ((by fun_prop : Measurable fun γ : ℝ ↦ sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ *
      sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α] (w * γ)).aestronglyMeasurable) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with γ (hγ : 0 < γ)
  rw [norm_mul, Real.norm_of_nonneg (by
    rw [sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg hA hγ]
    exact mul_nonneg (Real.Gamma_pos_of_pos hA).le (Real.rpow_nonneg (by linarith) _)),
    sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg hA hγ]
  have hbd := hg_bd (w * γ) (mul_pos hw hγ)
  rw [Real.mul_rpow hw.le hγ.le] at hbd
  calc Real.Gamma A * (1 + γ) ^ (-A) * |sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α] (w * γ)|
      ≤ Real.Gamma A * (1 + γ) ^ (-A) * (M * (w ^ (-c₀) * γ ^ (-c₀))) :=
        mul_le_mul_of_nonneg_left hbd
          (mul_nonneg (Real.Gamma_pos_of_pos hA).le (Real.rpow_nonneg (by linarith) _))
    _ = K * ((1 + γ) ^ (-A) * γ ^ (-c₀)) := by dsimp [K]; ring

/-- Strict positivity of $G_{2,4}^{3,2}(w \mid 1-\alpha, 0 ; b_1, b_2, A-1, -\alpha)$ for
$w > 0$ under pole separation. -/
theorem sectorialMeijerG_two_four_three_two_pos {α A b₁ b₂ w : ℝ} (hA : 0 < A) (h₁ : -b₁ < min α 1)
    (h₂ : -b₂ < min α 1) (hAα : 1 - A < α) (hw : 0 < w) :
    0 < sectorialMeijerG 3 2 2 4 ![1 - α, 0] ![b₁, b₂, A - 1, -α] w := by
  have h1α : -b₁ < α := h₁.trans_le (min_le_left _ _)
  have h2α : -b₂ < α := h₂.trans_le (min_le_left _ _)
  rw [sectorialMeijerG_two_four_three_two_eq_integral hA h₁ h₂ hAα hw,
    setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun γ : ℝ ↦
        sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ * sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α]
          (w * γ)) :=
      fun γ (hγ : 0 < γ) ↦ by
        rw [Function.mem_support, sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg hA
          hγ]
        exact (mul_pos (mul_pos (Real.Gamma_pos_of_pos hA) (Real.rpow_pos_of_pos (by linarith) _))
          (sectorialMeijerG_one_three_two_one_pos h1α h2α (mul_pos hw hγ))).ne'
    rw [inter_eq_self_of_subset_right hsub, Real.volume_Ioi]; exact ENNReal.coe_lt_top
  · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun γ (hγ : 0 < γ) ↦ ?_
    change 0 ≤ sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ * sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁,
      b₂, -α] (w * γ)
    rw [sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg hA hγ]
    exact mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hA).le (Real.rpow_nonneg (by linarith) _))
      (sectorialMeijerG_one_three_two_one_nonneg α b₁ b₂ (w * γ))
  · exact integrableOn_meijerG1111_mul_meijerG1321 hA h₁ h₂ hAα hw

/-- Nonnegativity of $G_{2,4}^{3,2}(w \mid 1-\alpha, 0 ; b_1, b_2, A-1, -\alpha)$ for all
$\alpha, A, b_1, b_2, w \in \mathbb{R}$. -/
theorem sectorialMeijerG_two_four_three_two_nonneg (α A b₁ b₂ w : ℝ) :
    0 ≤ sectorialMeijerG 3 2 2 4 ![1 - α, 0] ![b₁, b₂, A - 1, -α] w := by
  by_cases h : 0 < A ∧ -b₁ < min α 1 ∧ -b₂ < min α 1 ∧ 1 - A < α
  · by_cases hw : 0 < w
    · exact (sectorialMeijerG_two_four_three_two_pos h.1 h.2.1 h.2.2.1 h.2.2.2 hw).le
    · rw [sectorialMeijerG_of_nonpos _ _ _ _ _ _ (not_lt.mp hw)]
  · rw [sectorialMeijerG_of_not_valid]
    intro hv
    have hS := (Complex.inMeijerGStrip_two_four_three_two_iff α A b₁ b₂ _).mp
      (Complex.meijerGAbscissa_mem_inMeijerGStrip hv.2.2.2)
    exact h ⟨by linarith,
      lt_min (hS.1.trans hS.2.2.2.1) (hS.1.trans hS.2.2.2.2),
      lt_min (hS.2.1.trans hS.2.2.2.1) (hS.2.1.trans hS.2.2.2.2), by linarith⟩

/-- Antitonicity of $w \mapsto G_{2,4}^{3,2}(w \mid 1-\alpha, 0 ; \nu, 0, A-1, -\alpha)$ on
$(0, \infty)$ for $A > 0$, $-\nu < 1$, and $1 < \alpha$. -/
theorem antitoneOn_sectorialMeijerG_two_four_three_two {α A ν : ℝ} (hA : 0 < A) (hν : -ν < 1)
    (hα : 1 < α) :
    AntitoneOn (fun w : ℝ ↦ sectorialMeijerG 3 2 2 4 ![1 - α, 0] ![ν, 0, A - 1, -α] w) (Ioi 0) := by
  have h1' : -ν < min α 1 := lt_min (hν.trans hα) hν
  have h2' : -(0 : ℝ) < min α 1 := lt_min (by linarith) (by norm_num)
  have hAα : 1 - A < α := (sub_lt_self 1 hA).trans hα
  have h1α : -ν < α := hν.trans hα
  have h0α : 0 < α := zero_lt_one.trans hα
  intro w₁ hw₁ w₂ hw₂ hw
  dsimp only
  rw [sectorialMeijerG_two_four_three_two_eq_integral hA h1' h2' hAα hw₁,
    sectorialMeijerG_two_four_three_two_eq_integral hA h1' h2' hAα hw₂]
  refine setIntegral_mono_on (integrableOn_meijerG1111_mul_meijerG1321 hA h1' h2' hAα hw₂)
    (integrableOn_meijerG1111_mul_meijerG1321 hA h1' h2' hAα hw₁) measurableSet_Ioi
    fun γ (hγ : 0 < γ) ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ ?_
  · exact antitoneOn_sectorialMeijerG_one_three_two_one h1α h0α (mul_pos hw₁ hγ) (mul_pos hw₂ hγ)
      (mul_le_mul_of_nonneg_right hw hγ.le)
  · rw [sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg hA hγ]
    exact mul_nonneg (Real.Gamma_pos_of_pos hA).le (Real.rpow_nonneg (by linarith) _)

private lemma integrableOn_meijerG1111_of_one_lt {A : ℝ} (hA : 1 < A) :
    IntegrableOn (sectorialMeijerG 1 1 1 1 ![1 - A] ![0]) (Ioi 0) := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hm := (mellin_sectorialMeijerG_real_eq_conv (Complex.meijerGValid_one_one_one_one hA0)
    ((Complex.inMeijerGStrip_one_one_one_one_iff A 1).mpr ⟨zero_lt_one, hA⟩)).1
  refine hm.congr_fun (fun γ _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [sub_self, Real.rpow_zero, one_mul]

private lemma integral_meijerG1111_of_one_lt {A : ℝ} (hA : 1 < A) :
    ∫ γ in Ioi (0 : ℝ), sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ = Real.Gamma (A - 1) := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hm := (mellin_sectorialMeijerG_real_eq_conv (Complex.meijerGValid_one_one_one_one hA0)
    ((Complex.inMeijerGStrip_one_one_one_one_iff A 1).mpr ⟨zero_lt_one, hA⟩)).2
  have hker : Complex.meijerGKernelReal 1 1 1 1 ![1 - A] ![0] ((1 : ℝ) : ℂ) =
      ((Real.Gamma (A - 1) : ℝ) : ℂ) := by
    rw [Complex.meijerGKernelReal_apply, Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one,
      Fin.prod_univ_one]
    change (Complex.Gamma ((0 : ℂ) + 1) * Complex.Gamma (1 - ((1 - A : ℝ) : ℂ) - 1)) / (1 * 1) = _
    rw [zero_add, Complex.Gamma_one, one_mul, mul_one, div_one,
      show (1 : ℂ) - ((1 - A : ℝ) : ℂ) - 1 = ((A - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal]
  rw [hker, Complex.ofReal_re] at hm
  rw [← hm]
  refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
  rw [sub_self, Real.rpow_zero, one_mul]

/-- Small-argument limit of $G_{2,4}^{3,2}(w \mid 1-\alpha, 0 ; \nu, 0, A-1, -\alpha)$ as
$w \to 0^+$ for $\alpha > 0$, $A > 1$, and $\nu > 0$:
$$\lim_{w \to 0^+} G_{2,4}^{3,2}\!\left(w \,\middle|\,
    \begin{smallmatrix}1-\alpha, 0\\ \nu, 0, A-1, -\alpha\end{smallmatrix}\right)
  = \frac{\Gamma(\nu) \Gamma(A - 1)}{\alpha}.$$ -/
theorem tendsto_sectorialMeijerG_two_four_three_two_nhdsGT_zero {α A ν : ℝ} (hα : 0 < α) (hA : 1 <
    A)
    (hν : 0 < ν) :
    Tendsto (fun w : ℝ ↦ sectorialMeijerG 3 2 2 4 ![1 - α, 0] ![ν, 0, A - 1, -α] w)
      (𝓝[>] 0) (𝓝 (Real.Gamma ν * Real.Gamma (A - 1) / α)) := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have h1' : -ν < min α 1 := lt_min ((neg_lt_zero.mpr hν).trans hα) (by linarith)
  have h2' : -(0 : ℝ) < min α 1 := lt_min (by simpa using hα) (by norm_num)
  have hAα : 1 - A < α := (sub_lt_zero.mpr hA).trans hα
  have hlim : Tendsto (fun w : ℝ ↦ ∫ γ in Ioi (0 : ℝ),
        sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ * sectorialMeijerG 2 1 1 3 ![1 - α] ![ν, 0, -α] (w
          * γ))
      (𝓝[>] 0) (𝓝 (∫ γ in Ioi (0 : ℝ), sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ * (Real.Gamma ν /
        α))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun γ : ℝ ↦ sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ * (Real.Gamma ν / α)) ?_ ?_
      ((integrableOn_meijerG1111_of_one_lt hA).mul_const (Real.Gamma ν / α)) ?_
    · filter_upwards [self_mem_nhdsWithin] with w _
      exact (by fun_prop : Measurable fun γ : ℝ ↦ sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ *
        sectorialMeijerG 2 1 1 3 ![1 - α] ![ν, 0, -α] (w * γ)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with w _
      refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun γ (hγ : 0 < γ) ↦ ?_
      have hk_nn : 0 ≤ sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ := by
        rw [sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg hA0 hγ]
        exact mul_nonneg (Real.Gamma_pos_of_pos hA0).le (Real.rpow_nonneg (by linarith) _)
      rw [Real.norm_of_nonneg (mul_nonneg hk_nn
        (sectorialMeijerG_one_three_two_one_nonneg α ν 0 (w * γ)))]
      exact mul_le_mul_of_nonneg_left (sectorialMeijerG_one_three_two_one_le hα hν (w * γ)) hk_nn
    · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun γ (hγ : 0 < γ) ↦ ?_
      have hwγ : Tendsto (fun w : ℝ ↦ w * γ) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : ContinuousAt (fun w : ℝ ↦ w * γ) 0 := continuousAt_id.mul continuousAt_const
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw; exact mul_pos hw hγ
      exact ((tendsto_sectorialMeijerG_one_three_two_one_nhdsGT_zero hα hν).comp hwγ).const_mul _
  have hval : (∫ γ in Ioi (0 : ℝ), sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ * (Real.Gamma ν / α)) =
      Real.Gamma ν * Real.Gamma (A - 1) / α := by
    rw [integral_mul_const, integral_meijerG1111_of_one_lt hA]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (sectorialMeijerG_two_four_three_two_eq_integral hA0 h1' h2' hAα hw).symm

/-- Global upper bound
$G_{2,4}^{3,2}(w \mid 1-\alpha, 0 ; \nu, 0, A-1, -\alpha) \le \Gamma(\nu)\Gamma(A-1)/\alpha$
for $\alpha > 0$, $A > 1$, $\nu > 0$, and all $w \in \mathbb{R}$. -/
theorem sectorialMeijerG_two_four_three_two_le {α A ν : ℝ} (hα : 0 < α) (hA : 1 < A) (hν : 0 < ν)
    (w : ℝ) :
    sectorialMeijerG 3 2 2 4 ![1 - α, 0] ![ν, 0, A - 1, -α] w ≤ Real.Gamma ν * Real.Gamma (A - 1) /
      α := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  rcases le_or_gt w 0 with hw | hw
  · rw [sectorialMeijerG_of_nonpos _ _ _ _ _ _ hw]
    exact div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hν).le
      (Real.Gamma_pos_of_pos (sub_pos.mpr hA)).le) hα.le
  · rw [sectorialMeijerG_two_four_three_two_eq_integral hA0
        (lt_min ((neg_lt_zero.mpr hν).trans hα) (by linarith))
        (lt_min (by simpa using hα) (by norm_num))
        ((sub_lt_zero.mpr hA).trans hα) hw,
      show Real.Gamma ν * Real.Gamma (A - 1) / α =
        ∫ γ in Ioi (0 : ℝ), sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ * (Real.Gamma ν / α) by
        rw [integral_mul_const, integral_meijerG1111_of_one_lt hA]; ring]
    refine setIntegral_mono_on
      (integrableOn_meijerG1111_mul_meijerG1321 hA0
        (lt_min ((neg_lt_zero.mpr hν).trans hα) (by linarith))
        (lt_min (by simpa using hα) (by norm_num))
        ((sub_lt_zero.mpr hA).trans hα) hw)
      ((integrableOn_meijerG1111_of_one_lt hA).mul_const (Real.Gamma ν / α))
      measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
    have hk_nn : 0 ≤ sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ := by
      rw [sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg hA0 hγ]
      exact mul_nonneg (Real.Gamma_pos_of_pos hA0).le (Real.rpow_nonneg (by linarith) _)
    exact mul_le_mul_of_nonneg_left (sectorialMeijerG_one_three_two_one_le hα hν (w * γ)) hk_nn

end Real

end
