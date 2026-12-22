module

public import PaperLib.Analysis.FoxWright.MeijerG
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Special-Function Identities for Univariate Meijer $G$-Functions

Establishes classical closed-form reductions and Prudnikov's incomplete Mellin–Barnes integral
identity for the univariate `Real.sectorialMeijerG` functions from
  `PaperLib.Analysis.FoxWright.MeijerG`:

1. **$G_{0,2}^{2,0}$ and modified Bessel $K$ (Gradshteyn–Ryzhik Eq. (9.34.3))**:
   `Real.sectorialMeijerG_zero_two_two_zero_eq_besselK`, positivity, nonnegativity, small-argument
     limit
   $\Gamma(\nu)$, antitonicity, and global upper bound $\le \Gamma(\nu)$.
2. **$G_{1,1}^{1,1}$, Fox $H_{1,1}^{1,1}$, and rational powers (Prudnikov Vol. 3 Ch. 8.4 &
   Eq. (8.3.2.21))**: `Real.sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg`,
   `Real.sectorialFoxH_one_one_one_one_eq_sectorialMeijerG`,
     `Real.one_add_rpow_neg_eq_sectorialMeijerG`, and
   `Real.one_add_rpow_neg_eq_sectorialFoxH`.
3. **$G_{1,3}^{2,1}$ incomplete Mellin–Barnes transform (Prudnikov Vol. 3 Eq. (1.16.4.1))**:
   `Real.sectorialMeijerG_one_three_two_one_eq_integral`,
   `Real.integral_Ioc_rpow_mul_sectorialMeijerG_zero_two_two_zero`,
   `Real.integral_Icc_rpow_mul_sectorialMeijerG_zero_two_two_zero`, positivity, nonnegativity,
     antitonicity,
   small-argument limit $\Gamma(\nu)/\alpha$, and global upper bound $\le \Gamma(\nu)/\alpha$.

## Main declarations

* `Complex.meijerGValid_zero_two_two_zero`, `Complex.inMeijerGStrip_zero_two_two_zero_iff`,
  `Real.sectorialMeijerG_zero_two_two_zero_eq_besselK`,
    `Real.sectorialMeijerG_zero_two_two_zero_pos`,
  `Real.sectorialMeijerG_zero_two_two_zero_nonneg`,
    `Real.tendsto_sectorialMeijerG_zero_two_two_zero_nhdsGT_zero`,
  `Real.antitoneOn_sectorialMeijerG_zero_two_two_zero`,
    `Real.sectorialMeijerG_zero_two_two_zero_le_Gamma`.
* `Complex.meijerGValid_one_one_one_one`, `Complex.inMeijerGStrip_one_one_one_one_iff`,
  `Real.sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg`,
  `Real.sectorialFoxH_one_one_one_one_eq_sectorialMeijerG`,
    `Real.one_add_rpow_neg_eq_sectorialMeijerG`,
  `Real.one_add_rpow_neg_eq_sectorialFoxH`.
* `Complex.meijerGValid_one_three_two_one`, `Complex.inMeijerGStrip_one_three_two_one_iff`,
  `Real.sectorialMeijerG_one_three_two_one_eq_integral`,
  `Real.integral_Ioc_rpow_mul_sectorialMeijerG_zero_two_two_zero`,
  `Real.integral_Icc_rpow_mul_sectorialMeijerG_zero_two_two_zero`,
    `Real.sectorialMeijerG_one_three_two_one_pos`,
  `Real.sectorialMeijerG_one_three_two_one_nonneg`,
    `Real.antitoneOn_sectorialMeijerG_one_three_two_one`,
  `Real.tendsto_sectorialMeijerG_one_three_two_one_nhdsGT_zero`,
    `Real.sectorialMeijerG_one_three_two_one_le`.

## References

* Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, Melike Erol-Kantarci,
  *Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty*,
  arXiv:2112.08985 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

/-! ### Common Scaling, Change-of-Variables, and Mellin Helpers -/

section Helpers

private lemma mul_left_image_Ioi_mg {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ c * x) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext y; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ mul_pos hc hx,
    fun hy ↦ ⟨y / c, div_pos hy hc, mul_div_cancel₀ y hc.ne'⟩⟩

private lemma mul_left_image_Ioc_mg {c B : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ c * x) '' Ioc (0 : ℝ) B = Ioc (0 : ℝ) (c * B) := by
  ext y; simp only [mem_image, mem_Ioc]
  refine ⟨fun ⟨_, ⟨hx1, hx2⟩, hxy⟩ ↦ hxy ▸ ⟨mul_pos hc hx1, mul_le_mul_of_nonneg_left hx2 hc.le⟩,
    fun ⟨hy1, hy2⟩ ↦ ⟨y / c, ⟨div_pos hy1 hc, (div_le_iff₀' hc).mpr hy2⟩,
      mul_div_cancel₀ y hc.ne'⟩⟩

private lemma hasDerivWithinAt_mul_left_mg (c : ℝ) (S : Set ℝ) (x : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ c * t) c S x :=
  (((hasDerivAt_id x).const_mul c).congr_deriv (by ring)).hasDerivWithinAt

private lemma injOn_mul_left_mg {c : ℝ} (hc : 0 < c) (S : Set ℝ) :
    InjOn (fun t : ℝ ↦ c * t) S := fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h

private lemma abs_deriv_mul_left_smul_rpow_mg {c s : ℝ} (hc : 0 < c) (g : ℝ → ℝ) {x : ℝ}
    (hx : 0 < x) :
    |c| • ((c * x) ^ (s - 1) * g (c * x)) = c ^ s * (x ^ (s - 1) * g (c * x)) := by
  rw [smul_eq_mul, abs_of_pos hc, Real.mul_rpow hc.le hx.le]
  have hc_pow : c * c ^ (s - 1) = c ^ s := by
    have h1 := (Real.rpow_add hc 1 (s - 1)).symm
    rw [Real.rpow_one, add_sub_cancel] at h1; exact h1
  linear_combination x ^ (s - 1) * g (c * x) * hc_pow

private lemma integrableOn_Ioi_rpow_mul_comp_mul_left_mg {g : ℝ → ℝ} {s c : ℝ} (hc : 0 < c)
    (hg : IntegrableOn (fun w : ℝ ↦ w ^ (s - 1) * g w) (Ioi 0)) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * g (c * x)) (Ioi 0) := by
  have h1 : IntegrableOn (fun w : ℝ ↦ c ^ (-s) * (w ^ (s - 1) * g w))
      ((fun x : ℝ ↦ c * x) '' Ioi 0) := by
    rw [mul_left_image_Ioi_mg hc]; exact hg.const_mul (c ^ (-s))
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ hasDerivWithinAt_mul_left_mg c (Ioi 0) x) (injOn_mul_left_mg hc (Ioi 0))] at h1
  refine IntegrableOn.congr_fun h1 (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  have hscale := abs_deriv_mul_left_smul_rpow_mg (s := s) hc (fun w ↦ c ^ (-s) * g w) hx
  have hcancel : c ^ s * c ^ (-s) = 1 := by
    rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
  calc |c| • (c ^ (-s) * ((c * x) ^ (s - 1) * g (c * x)))
      = |c| • ((c * x) ^ (s - 1) * (c ^ (-s) * g (c * x))) := by simp only [smul_eq_mul]; ring
    _ = c ^ s * (x ^ (s - 1) * (c ^ (-s) * g (c * x))) := hscale
    _ = x ^ (s - 1) * g (c * x) := by linear_combination x ^ (s - 1) * g (c * x) * hcancel

private lemma mellin_comp_mul_left_mg (g : ℝ → ℝ) {s c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * g (c * x) =
      c ^ (-s) * ∫ w in Ioi (0 : ℝ), w ^ (s - 1) * g w := by
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ hasDerivWithinAt_mul_left_mg c (Ioi 0) x) (injOn_mul_left_mg hc (Ioi 0))
    (fun w : ℝ ↦ w ^ (s - 1) * g w)
  rw [mul_left_image_Ioi_mg hc,
    setIntegral_congr_fun measurableSet_Ioi
      (fun x hx ↦ abs_deriv_mul_left_smul_rpow_mg hc g hx),
    integral_const_mul] at hsub
  rw [hsub, ← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma setIntegral_swap_of_nonneg_mg {S T : Set ℝ} (hS : MeasurableSet S)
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

private lemma integrableOn_Ioc_zero_one_rpow_mg {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun u : ℝ ↦ u ^ (p - 1)) (Ioc (0 : ℝ) 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact intervalIntegral.intervalIntegrable_rpow' (by linarith)

private lemma integral_Ioc_zero_one_rpow_mg {p : ℝ} (hp : 0 < p) :
    ∫ u in Ioc (0 : ℝ) 1, u ^ (p - 1) = 1 / p := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : -1 < p - 1)), sub_add_cancel,
    Real.one_rpow, Real.zero_rpow hp.ne', sub_zero]

private lemma rpow_le_max_Icc_mg {a b x α : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    x ^ α ≤ max (a ^ α) (b ^ α) := by
  rcases le_total 0 α with hα | hα
  · exact (Real.rpow_le_rpow (ha.trans_le hax).le hxb hα).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hax hα).trans (le_max_left _ _)

private lemma continuousOn_besselK_Ioi (ν : ℝ) : ContinuousOn (Real.besselK ν) (Ioi 0) :=
  continuousOn_of_forall_continuousAt fun _ hx ↦
    (Real.hasDerivAt_besselK ν hx).continuousAt

private lemma mellin_sectorialMeijerG_real_eq {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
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

end Helpers

/-! ### 1. $G_{0,2}^{2,0}(z \mid - ; b_1, b_2)$ and Modified Bessel $K$ -/

namespace Complex

/-- Validity of `Complex.sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂]` for all `b₁, b₂ : ℝ`. -/
theorem meijerGValid_zero_two_two_zero (b₁ b₂ : ℝ) :
    MeijerGValid 2 0 0 2 Fin.elim0 ![b₁, b₂] :=
  (meijerGValid_iff _ _ _ _ _ _).mpr
    ⟨le_rfl, Nat.zero_le 0, by norm_num, fun _ _ i hi ↦ (Nat.not_lt_zero _ hi).elim⟩

/-- Strip characterization for $G_{0,2}^{2,0}(z \mid - ; b_1, b_2)$:
`InMeijerGStrip 2 0 0 2 Fin.elim0 ![b₁, b₂] σ ↔ -b₁ < σ ∧ -b₂ < σ`. -/
theorem inMeijerGStrip_zero_two_two_zero_iff (b₁ b₂ σ : ℝ) :
    InMeijerGStrip 2 0 0 2 Fin.elim0 ![b₁, b₂] σ ↔ -b₁ < σ ∧ -b₂ < σ := by
  rw [inMeijerGStrip_iff]
  constructor
  · rintro ⟨hL, _⟩
    exact ⟨hL 0 (by decide), hL 1 (by decide)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun j _ ↦ by fin_cases j <;> simpa using ‹_›,
      fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩

end Complex

namespace Real

private lemma meijerGKernelReal_zero_two_two_zero (b₁ b₂ s : ℝ) :
    Complex.meijerGKernelReal 2 0 0 2 Fin.elim0 ![b₁, b₂] (s : ℂ) =
      ((Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) : ℝ) : ℂ) := by
  rw [Complex.meijerGKernelReal_apply, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_zero,
    Fin.prod_univ_zero]
  change ((Complex.Gamma ((b₁ : ℂ) + s) * Complex.Gamma ((b₂ : ℂ) + s)) * 1) / ((1 * 1) * 1) = _
  simp only [mul_one, div_one]
  rw [← Complex.ofReal_add, ← Complex.ofReal_add, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, Complex.ofReal_mul]

private lemma sq_div_four_image_Ioi_mg :
    (fun u : ℝ ↦ (u / 2) ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext z; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨_, _, hu⟩ ↦ hu ▸ by positivity,
    fun hz ↦ ⟨2 * Real.sqrt z, mul_pos two_pos (Real.sqrt_pos.mpr hz), by
      rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sq_sqrt hz.le]⟩⟩

private lemma hasDerivWithinAt_sq_div_four_mg (u : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ (t / 2) ^ 2) (u / 2) (Ioi 0) u := by
  have hd : HasDerivAt (fun t : ℝ ↦ (t / 2) ^ 2) (2 * (u / 2) ^ (2 - 1) * (1 / 2)) u :=
    ((hasDerivAt_id u).div_const 2).pow 2
  exact (hd.congr_deriv (by ring)).hasDerivWithinAt

private lemma injOn_sq_div_four_Ioi_mg :
    InjOn (fun u : ℝ ↦ (u / 2) ^ 2) (Ioi (0 : ℝ)) := by
  intro u hu v hv huv
  have hsq : Real.sqrt ((u / 2) ^ 2) = Real.sqrt ((v / 2) ^ 2) := congrArg Real.sqrt huv
  rw [Real.sqrt_sq (half_pos hu).le, Real.sqrt_sq (half_pos hv).le] at hsq
  linarith

private lemma abs_deriv_sq_div_four_smul_bessel (b₁ b₂ s : ℝ) {u : ℝ} (hu : u ∈ Ioi (0 : ℝ)) :
    |u / 2| • (((u / 2) ^ 2) ^ (s - 1) *
        (2 * ((u / 2) ^ 2) ^ ((b₁ + b₂) / 2) *
          Real.besselK (b₁ - b₂) (2 * Real.sqrt ((u / 2) ^ 2)))) =
      (2 : ℝ) ^ (2 - (2 * s + b₁ + b₂)) *
        (u ^ (2 * s + b₁ + b₂ - 1) * Real.besselK (b₁ - b₂) u) := by
  have hu0 : 0 < u := hu
  have hu2 : 0 < u / 2 := half_pos hu0
  rw [smul_eq_mul, abs_of_pos hu2, Real.sqrt_sq hu2.le, mul_div_cancel₀ _ two_ne_zero,
    ← Real.rpow_two (u / 2), ← Real.rpow_mul hu2.le, ← Real.rpow_mul hu2.le]
  have hpow : (u / 2) * ((u / 2) ^ (2 * (s - 1)) * (2 * (u / 2) ^ (2 * ((b₁ + b₂) / 2)))) =
      (2 : ℝ) ^ (2 - (2 * s + b₁ + b₂)) * u ^ (2 * s + b₁ + b₂ - 1) := by
    have h1 : (u / 2) * ((u / 2) ^ (2 * (s - 1)) * (2 * (u / 2) ^ (2 * ((b₁ + b₂) / 2)))) =
        2 * (u / 2) ^ (2 * s + b₁ + b₂ - 1) := by
      have ha := (Real.rpow_add hu2 1 (2 * (s - 1))).symm
      rw [Real.rpow_one] at ha
      calc (u / 2) * ((u / 2) ^ (2 * (s - 1)) * (2 * (u / 2) ^ (2 * ((b₁ + b₂) / 2))))
          = 2 * (((u / 2) * (u / 2) ^ (2 * (s - 1))) * (u / 2) ^ (2 * ((b₁ + b₂) / 2))) := by ring
        _ = 2 * ((u / 2) ^ (1 + 2 * (s - 1)) * (u / 2) ^ (2 * ((b₁ + b₂) / 2))) := by rw [ha]
        _ = 2 * (u / 2) ^ (2 * s + b₁ + b₂ - 1) := by rw [← Real.rpow_add hu2]; congr 2; ring
    rw [h1, Real.div_rpow hu0.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(2 * s + b₁ + b₂ - 1)) =
        (2 : ℝ) ^ (2 - (2 * s + b₁ + b₂)) := by
      have h2a := (Real.rpow_add two_pos 1 (-(2 * s + b₁ + b₂ - 1))).symm
      rw [Real.rpow_one] at h2a; rw [h2a]; congr 1; ring
    linear_combination u ^ (2 * s + b₁ + b₂ - 1) * h2
  linear_combination Real.besselK (b₁ - b₂) u * hpow

private lemma integrableOn_rpow_mul_besselG0220 {b₁ b₂ s : ℝ} (h₁ : -b₁ < s) (h₂ : -b₂ < s) :
    IntegrableOn (fun z : ℝ ↦ z ^ (s - 1) *
      (2 * z ^ ((b₁ + b₂) / 2) * Real.besselK (b₁ - b₂) (2 * Real.sqrt z))) (Ioi 0) := by
  have habs : |b₁ - b₂| < 2 * s + b₁ + b₂ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hint : IntegrableOn (fun u : ℝ ↦ (2 : ℝ) ^ (2 - (2 * s + b₁ + b₂)) *
      (u ^ (2 * s + b₁ + b₂ - 1) * Real.besselK (b₁ - b₂) u)) (Ioi 0) :=
    (Real.integrableOn_rpow_mul_besselK habs).const_mul _
  rw [← sq_div_four_image_Ioi_mg,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ hasDerivWithinAt_sq_div_four_mg u) injOn_sq_div_four_Ioi_mg]
  exact IntegrableOn.congr_fun hint
    (fun u hu ↦ (abs_deriv_sq_div_four_smul_bessel b₁ b₂ s hu).symm) measurableSet_Ioi

private lemma mellin_besselG0220 {b₁ b₂ s : ℝ} (h₁ : -b₁ < s) (h₂ : -b₂ < s) :
    ∫ z in Ioi (0 : ℝ), z ^ (s - 1) *
        (2 * z ^ ((b₁ + b₂) / 2) * Real.besselK (b₁ - b₂) (2 * Real.sqrt z)) =
      Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) := by
  have habs : |b₁ - b₂| < 2 * s + b₁ + b₂ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ hasDerivWithinAt_sq_div_four_mg u) injOn_sq_div_four_Ioi_mg
    (fun z : ℝ ↦ z ^ (s - 1) *
      (2 * z ^ ((b₁ + b₂) / 2) * Real.besselK (b₁ - b₂) (2 * Real.sqrt z)))
  rw [sq_div_four_image_Ioi_mg,
    setIntegral_congr_fun measurableSet_Ioi
      (fun u hu ↦ abs_deriv_sq_div_four_smul_bessel b₁ b₂ s hu),
    integral_const_mul, Real.integral_rpow_mul_besselK habs] at hsub
  rw [hsub]
  have hcancel : (2 : ℝ) ^ (2 - (2 * s + b₁ + b₂)) * (2 : ℝ) ^ (2 * s + b₁ + b₂ - 2) = 1 := by
    rw [← Real.rpow_add two_pos, show 2 - (2 * s + b₁ + b₂) + (2 * s + b₁ + b₂ - 2) = 0 by ring,
      Real.rpow_zero]
  have harg₁ : (2 * s + b₁ + b₂ - (b₁ - b₂)) / 2 = b₂ + s := by ring
  have harg₂ : (2 * s + b₁ + b₂ + (b₁ - b₂)) / 2 = b₁ + s := by ring
  rw [harg₁, harg₂]
  linear_combination Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) * hcancel

/-- **Gradshteyn–Ryzhik Eq. (9.34.3)**: closed-form Bessel-$K$ reduction of the Mellin–Barnes
Meijer $G$-function $G_{0,2}^{2,0}(z \mid - ; b_1, b_2)$ on $(0, \infty)$:
$$G_{0,2}^{2,0}\!\left(z \,\middle|\, \begin{smallmatrix}-\\ b_1, b_2\end{smallmatrix}\right)
  = 2 z^{(b_1 + b_2)/2} K_{b_1 - b_2}(2\sqrt{z}).$$ -/
theorem sectorialMeijerG_zero_two_two_zero_eq_besselK (b₁ b₂ : ℝ) {z : ℝ} (hz : 0 < z) :
    sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] z =
      2 * z ^ ((b₁ + b₂) / 2) * Real.besselK (b₁ - b₂) (2 * Real.sqrt z) := by
  let f : ℝ → ℝ := fun w ↦ 2 * w ^ ((b₁ + b₂) / 2) * Real.besselK (b₁ - b₂) (2 * Real.sqrt w)
  have hfc : ContinuousOn f (Ioi 0) := by
    intro w (hw : 0 < w)
    have hpow : ContinuousAt (fun x : ℝ ↦ 2 * x ^ ((b₁ + b₂) / 2)) w :=
      continuousAt_const.mul (Real.continuousAt_rpow_const w _ (Or.inl hw.ne'))
    have hK : ContinuousAt (fun x : ℝ ↦ Real.besselK (b₁ - b₂) (2 * Real.sqrt x)) w :=
      ((continuousOn_besselK_Ioi (b₁ - b₂)).continuousAt
        (Ioi_mem_nhds (mul_pos two_pos (Real.sqrt_pos.mpr hw)))).comp
        (x := w) (continuousAt_const.mul (Real.continuous_sqrt.continuousAt (x := w)))
    exact (hpow.mul hK).continuousWithinAt
  let σ₀ : ℝ := max (-b₁) (-b₂)
  let σ₁ : ℝ := σ₀ + 1
  let σ₂ : ℝ := σ₀ + 3
  have h1a : -b₁ < σ₁ := by dsimp [σ₁, σ₀]; linarith [le_max_left (-b₁) (-b₂)]
  have h1b : -b₂ < σ₁ := by dsimp [σ₁, σ₀]; linarith [le_max_right (-b₁) (-b₂)]
  have h2a : -b₁ < σ₂ := by linarith
  have h2b : -b₂ < σ₂ := by linarith
  have heq := sectorialMeijerG_eqOn_Ioi_of_mellin_eqOn_Ioo (Complex.meijerGValid_zero_two_two_zero
    b₁ b₂) hfc
    ((Complex.inMeijerGStrip_zero_two_two_zero_iff b₁ b₂ σ₁).mpr ⟨h1a, h1b⟩)
    ((Complex.inMeijerGStrip_zero_two_two_zero_iff b₁ b₂ σ₂).mpr ⟨h2a, h2b⟩)
    (mellinConvergent_ofReal_of_integrableOn (integrableOn_rpow_mul_besselG0220 h1a h1b))
    (mellinConvergent_ofReal_of_integrableOn (integrableOn_rpow_mul_besselG0220 h2a h2b))
    (c := σ₁) (d := σ₂) (by dsimp [σ₁, σ₂]; linarith) le_rfl le_rfl
    fun s hs ↦ by
      rw [mellin_besselG0220 (h1a.trans hs.1) (h1b.trans hs.1),
        meijerGKernelReal_zero_two_two_zero, Complex.ofReal_re]
  exact (heq hz).symm

/-- Strict positivity of $G_{0,2}^{2,0}(z \mid - ; b_1, b_2)$ for $z > 0$. -/
theorem sectorialMeijerG_zero_two_two_zero_pos (b₁ b₂ : ℝ) {z : ℝ} (hz : 0 < z) :
    0 < sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] z := by
  rw [sectorialMeijerG_zero_two_two_zero_eq_besselK b₁ b₂ hz]
  exact mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hz _))
    (Real.besselK_pos (b₁ - b₂) (mul_pos two_pos (Real.sqrt_pos.mpr hz)))

/-- Nonnegativity of $G_{0,2}^{2,0}(z \mid - ; b_1, b_2)$ for all $z \in \mathbb{R}$. -/
theorem sectorialMeijerG_zero_two_two_zero_nonneg (b₁ b₂ z : ℝ) :
    0 ≤ sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] z := by
  by_cases hz : 0 < z
  · exact (sectorialMeijerG_zero_two_two_zero_pos b₁ b₂ hz).le
  · rw [sectorialMeijerG_of_nonpos _ _ _ _ _ _ (not_lt.mp hz)]

private lemma sectorialMeijerG_zero_two_two_zero_eq_besselK_right (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    sectorialMeijerG 2 0 0 2 Fin.elim0 ![ν, 0] z =
      (2 : ℝ) ^ (1 - ν) * ((2 * Real.sqrt z) ^ ν * Real.besselK ν (2 * Real.sqrt z)) := by
  rw [sectorialMeijerG_zero_two_two_zero_eq_besselK ν 0 hz, add_zero, sub_zero,
    Real.mul_rpow zero_le_two (Real.sqrt_nonneg z)]
  have h1 : z ^ (ν / 2) = (Real.sqrt z) ^ ν := by
    conv_lhs => rw [← Real.sq_sqrt hz.le, ← Real.rpow_two (Real.sqrt z),
      ← Real.rpow_mul (Real.sqrt_nonneg z)]
    congr 1; ring
  have h2 : (2 : ℝ) ^ (1 - ν) * (2 : ℝ) ^ ν = 2 := by
    rw [← Real.rpow_add two_pos, sub_add_cancel, Real.rpow_one]
  rw [h1]
  linear_combination (Real.sqrt z) ^ ν * Real.besselK ν (2 * Real.sqrt z) * (-h2)

private lemma tendsto_two_mul_sqrt_nhdsGT_zero_mg :
    Tendsto (fun z : ℝ ↦ 2 * Real.sqrt z) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h := (Real.continuous_sqrt.tendsto 0).const_mul (2 : ℝ)
    rw [Real.sqrt_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact mul_pos two_pos (Real.sqrt_pos.mpr hz)

/-- Small-argument limit of $G_{0,2}^{2,0}(z \mid - ; \nu, 0)$ as $z \to 0^+$ for $\nu > 0$:
$$\lim_{z \to 0^+} G_{0,2}^{2,0}\!\left(z \,\middle|\,
  \begin{smallmatrix}-\\ \nu, 0\end{smallmatrix}\right) = \Gamma(\nu).$$ -/
theorem tendsto_sectorialMeijerG_zero_two_two_zero_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun z : ℝ ↦ sectorialMeijerG 2 0 0 2 Fin.elim0 ![ν, 0] z) (𝓝[>] 0) (𝓝 (Real.Gamma ν))
      := by
  have hK := (Real.tendsto_rpow_mul_besselK_nhdsGT_zero hν).comp
    tendsto_two_mul_sqrt_nhdsGT_zero_mg
  have h1 : Tendsto (fun z : ℝ ↦ (2 : ℝ) ^ (1 - ν) *
        ((2 * Real.sqrt z) ^ ν * Real.besselK ν (2 * Real.sqrt z)))
      (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ (1 - ν) * ((2 : ℝ) ^ (ν - 1) * Real.Gamma ν))) :=
    hK.const_mul ((2 : ℝ) ^ (1 - ν))
  have hcancel : (2 : ℝ) ^ (1 - ν) * ((2 : ℝ) ^ (ν - 1) * Real.Gamma ν) = Real.Gamma ν := by
    rw [← mul_assoc, ← Real.rpow_add two_pos, show 1 - ν + (ν - 1) = 0 by ring,
      Real.rpow_zero, one_mul]
  rw [hcancel] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (sectorialMeijerG_zero_two_two_zero_eq_besselK_right ν hz).symm

/-- Antitonicity of $z \mapsto G_{0,2}^{2,0}(z \mid - ; \nu, 0)$ on $(0, \infty)$ for all
$\nu \in \mathbb{R}$. -/
theorem antitoneOn_sectorialMeijerG_zero_two_two_zero (ν : ℝ) :
    AntitoneOn (fun z : ℝ ↦ sectorialMeijerG 2 0 0 2 Fin.elim0 ![ν, 0] z) (Ioi 0) := by
  have hanti_K : AntitoneOn (fun w : ℝ ↦ w ^ ν * Real.besselK ν w) (Ioi 0) := by
    have hderiv : ∀ w : ℝ, 0 < w → HasDerivAt (fun t : ℝ ↦ t ^ ν * Real.besselK ν t)
        (-w ^ ν * Real.besselK (ν - 1) w) w := by
      intro w hw
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ ν) (ν * w ^ (ν - 1)) w := by
        simpa using (Real.hasDerivAt_rpow_const (p := ν) (Or.inl hw.ne'))
      have hd2 := Real.hasDerivAt_besselK ν hw
      have hrec := Real.besselK_add_one_sub_besselK_sub_one ν hw
      have hpow : w ^ (ν - 1) = w ^ ν / w := by rw [Real.rpow_sub hw, Real.rpow_one]
      refine (hd1.mul hd2).congr_deriv ?_
      rw [hpow]; field_simp [hw.ne'] at hrec ⊢; linarith
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun w hw ↦ (hderiv w hw).continuousAt.continuousWithinAt)
      (fun w hw ↦ by
        rw [interior_Ioi] at hw; exact (hderiv w hw).differentiableAt.differentiableWithinAt)
      fun w hw ↦ by
        rw [interior_Ioi] at hw; rw [(hderiv w hw).deriv]
        have hpos := mul_pos (Real.rpow_pos_of_pos hw ν) (Real.besselK_pos (ν - 1) hw)
        linarith
  intro z₁ hz₁ z₂ hz₂ hz
  dsimp only
  rw [sectorialMeijerG_zero_two_two_zero_eq_besselK_right ν hz₁,
    sectorialMeijerG_zero_two_two_zero_eq_besselK_right ν hz₂]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact hanti_K (mul_pos two_pos (Real.sqrt_pos.mpr hz₁))
    (mul_pos two_pos (Real.sqrt_pos.mpr hz₂))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz) zero_le_two)

/-- Global upper bound $G_{0,2}^{2,0}(z \mid - ; \nu, 0) \le \Gamma(\nu)$ for $\nu > 0$ and all
$z \in \mathbb{R}$. -/
theorem sectorialMeijerG_zero_two_two_zero_le_Gamma {ν : ℝ} (hν : 0 < ν) (z : ℝ) :
    sectorialMeijerG 2 0 0 2 Fin.elim0 ![ν, 0] z ≤ Real.Gamma ν := by
  rcases le_or_gt z 0 with hz | hz
  · rw [sectorialMeijerG_of_nonpos _ _ _ _ _ _ hz]
    exact (Real.Gamma_pos_of_pos hν).le
  · refine ge_of_tendsto (tendsto_sectorialMeijerG_zero_two_two_zero_nhdsGT_zero hν) ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_le_nhds hz).filter_mono nhdsWithin_le_nhds] with y hy hyz
    exact antitoneOn_sectorialMeijerG_zero_two_two_zero ν hy hz hyz

end Real

/-! ### 2. $G_{1,1}^{1,1}(z \mid 1-A ; 0)$, $H_{1,1}^{1,1}$, and Rational Powers -/

namespace Complex

/-- Validity of `Complex.sectorialMeijerG 1 1 1 1 ![1 - A] ![0]` for `A > 0`. -/
theorem meijerGValid_one_one_one_one {A : ℝ} (hA : 0 < A) :
    MeijerGValid 1 1 1 1 ![1 - A] ![0] := by
  rw [meijerGValid_iff]
  refine ⟨le_rfl, le_rfl, by norm_num, ?_⟩
  rw [separatesMeijerGPoles_iff]
  intro j _ i _
  fin_cases j; fin_cases i
  simpa using hA

/-- Strip characterization for $G_{1,1}^{1,1}(z \mid 1-A ; 0)$:
`InMeijerGStrip 1 1 1 1 ![1 - A] ![0] σ ↔ 0 < σ ∧ σ < A`. -/
theorem inMeijerGStrip_one_one_one_one_iff (A σ : ℝ) :
    InMeijerGStrip 1 1 1 1 ![1 - A] ![0] σ ↔ 0 < σ ∧ σ < A := by
  rw [inMeijerGStrip_iff]
  constructor
  · rintro ⟨hL, hR⟩
    exact ⟨by simpa using hL 0 (by decide), by simpa [sub_sub_cancel] using hR 0 (by decide)⟩
  · rintro ⟨h0, hA⟩
    refine ⟨fun j _ ↦ by fin_cases j; simpa using h0, fun i _ ↦ ?_⟩
    fin_cases i; simpa [sub_sub_cancel] using hA

end Complex

namespace Real

private lemma meijerGKernelReal_one_one_one_one (A s : ℝ) :
    Complex.meijerGKernelReal 1 1 1 1 ![1 - A] ![0] (s : ℂ) =
      ((Real.Gamma s * Real.Gamma (A - s) : ℝ) : ℂ) := by
  rw [Complex.meijerGKernelReal_apply, Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one,
    Fin.prod_univ_one]
  change (Complex.Gamma ((0 : ℂ) + s) * Complex.Gamma (1 - ((1 - A : ℝ) : ℂ) - s)) / (1 * 1) = _
  rw [zero_add, mul_one, div_one,
    show (1 : ℂ) - ((1 - A : ℝ) : ℂ) - (s : ℂ) = ((A - s : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.ofReal_mul]

/-- **Prudnikov Vol. 3 Ch. 8.4**: evaluation of Meijer's
$G_{1,1}^{1,1}(z \mid 1-A ; 0) = \Gamma(A) (1 + z)^{-A}$ for $A > 0$ and $z > 0$. -/
theorem sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg {A z : ℝ} (hA : 0 < A)
    (hz : 0 < z) :
    sectorialMeijerG 1 1 1 1 ![1 - A] ![0] z = Real.Gamma A * (1 + z) ^ (-A) := by
  let f : ℝ → ℝ := fun w ↦ Real.Gamma A * (1 + w) ^ (-A)
  have hfc : ContinuousOn f (Ioi 0) := fun w (hw : 0 < w) ↦
    (continuousAt_const.mul ((Real.continuousAt_rpow_const (1 + w) (-A)
      (Or.inl (by linarith))).comp (continuousAt_const.add continuousAt_id))).continuousWithinAt
  have hbeta_int : ∀ s : ℝ, 0 < s → s < A →
      IntegrableOn (fun w : ℝ ↦ w ^ (s - 1) * f w) (Ioi 0) := fun s hs hsA ↦ by
    have h := (TauCeti.integrableOn_rpow_mul_one_add_rpow hs (sub_pos.mpr hsA)).const_mul
      (Real.Gamma A)
    refine IntegrableOn.congr_fun h (fun w _ ↦ ?_) measurableSet_Ioi
    dsimp only [f]; rw [show -(s + (A - s)) = -A by ring]; ring
  have hmellin : ∀ s : ℝ, 0 < s → s < A →
      ∫ w in Ioi (0 : ℝ), w ^ (s - 1) * f w = Real.Gamma s * Real.Gamma (A - s) :=
    fun s hs hsA ↦ by
      have hcongr : (∫ w in Ioi (0 : ℝ), w ^ (s - 1) * f w) =
          Real.Gamma A * ∫ w in Ioi (0 : ℝ), w ^ (s - 1) * (1 + w) ^ (-(s + (A - s))) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
        dsimp only [f]; rw [show -(s + (A - s)) = -A by ring]; ring
      have hbeta : ProbabilityTheory.beta s (A - s) =
          Real.Gamma s * Real.Gamma (A - s) / Real.Gamma A := by
        have hs0 : 0 < (s : ℂ).re := by simpa using hs
        have hAs0 : 0 < ((A - s : ℝ) : ℂ).re := by simpa using sub_pos.mpr hsA
        rw [ProbabilityTheory.beta_eq_betaIntegralReal s (A - s) hs (sub_pos.mpr hsA),
          Complex.betaIntegral_eq_Gamma_mul_div (s : ℂ) ((A - s : ℝ) : ℂ) hs0 hAs0,
          ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
          show s + (A - s) = A by ring, ← Complex.ofReal_mul, ← Complex.ofReal_div,
          Complex.ofReal_re]
      rw [hcongr, TauCeti.integral_rpow_mul_one_add_rpow hs (sub_pos.mpr hsA), hbeta,
        mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hA).ne']
  let σ₁ : ℝ := A / 4
  let σ₂ : ℝ := 3 * A / 4
  have h10 : 0 < σ₁ := by dsimp [σ₁]; linarith
  have h1A : σ₁ < A := by dsimp [σ₁]; linarith
  have h20 : 0 < σ₂ := by dsimp [σ₂]; linarith
  have h2A : σ₂ < A := by dsimp [σ₂]; linarith
  have heq := sectorialMeijerG_eqOn_Ioi_of_mellin_eqOn_Ioo (Complex.meijerGValid_one_one_one_one hA)
    hfc
    ((Complex.inMeijerGStrip_one_one_one_one_iff A σ₁).mpr ⟨h10, h1A⟩)
    ((Complex.inMeijerGStrip_one_one_one_one_iff A σ₂).mpr ⟨h20, h2A⟩)
    (mellinConvergent_ofReal_of_integrableOn (hbeta_int σ₁ h10 h1A))
    (mellinConvergent_ofReal_of_integrableOn (hbeta_int σ₂ h20 h2A))
    (c := σ₁) (d := σ₂) (by dsimp [σ₁, σ₂]; linarith) le_rfl le_rfl
    fun s hs ↦ by
      rw [hmellin s (h10.trans hs.1) (hs.2.trans h2A),
        meijerGKernelReal_one_one_one_one, Complex.ofReal_re]
  exact (heq hz).symm

/-- **Prudnikov Vol. 3 Eq. (8.3.2.21)**: identification of unit-weight Fox $H_{1,1}^{1,1}$ with
Meijer $G_{1,1}^{1,1}$. -/
theorem sectorialFoxH_one_one_one_one_eq_sectorialMeijerG (A z : ℝ) :
    sectorialFoxH 1 1 1 1 ![1 - A] ![1] ![0] ![1] z = sectorialMeijerG 1 1 1 1 ![1 - A] ![0] z := by
  have hone : ![(1 : ℝ)] = (fun _ : Fin 1 ↦ 1) := funext fun i ↦ by fin_cases i; rfl
  rw [sectorialMeijerG_eq_sectorialFoxH, hone]

/-- Meijer-$G_{1,1}^{1,1}$ representation of $(1 + \gamma)^{-A}$ for $A > 0$ and $\gamma > 0$. -/
theorem one_add_rpow_neg_eq_sectorialMeijerG {A γ : ℝ} (hA : 0 < A) (hγ : 0 < γ) :
    (1 + γ) ^ (-A) = (1 / Real.Gamma A) * sectorialMeijerG 1 1 1 1 ![1 - A] ![0] γ := by
  rw [sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg hA hγ, one_div,
    inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hA).ne']

/-- Fox-$H_{1,1}^{1,1}$ representation of $(1 + \gamma)^{-A}$ for $A > 0$ and $\gamma > 0$. -/
theorem one_add_rpow_neg_eq_sectorialFoxH {A γ : ℝ} (hA : 0 < A) (hγ : 0 < γ) :
    (1 + γ) ^ (-A) = (1 / Real.Gamma A) * sectorialFoxH 1 1 1 1 ![1 - A] ![1] ![0] ![1] γ := by
  rw [sectorialFoxH_one_one_one_one_eq_sectorialMeijerG]
  exact one_add_rpow_neg_eq_sectorialMeijerG hA hγ

end Real

/-! ### 3. Prudnikov Vol. 3 Eq. (1.16.4.1) for $G_{1,3}^{2,1}$ -/

namespace Complex

/-- Validity of `Complex.sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α]` for `-b₁ < α` and
`-b₂ < α`. -/
theorem meijerGValid_one_three_two_one {α b₁ b₂ : ℝ} (h₁ : -b₁ < α) (h₂ : -b₂ < α) :
    MeijerGValid 2 1 1 3 ![1 - α] ![b₁, b₂, -α] := by
  rw [meijerGValid_iff]
  refine ⟨by decide, le_rfl, by norm_num, ?_⟩
  rw [separatesMeijerGPoles_iff]
  intro j hj i _
  fin_cases i
  fin_cases j
  · simpa using h₁
  · simpa using h₂
  · exact absurd hj (by decide)

/-- Strip characterization for $G_{1,3}^{2,1}(z \mid 1-\alpha ; b_1, b_2, -\alpha)$:
`InMeijerGStrip 2 1 1 3 ![1 - α] ![b₁, b₂, -α] σ ↔ -b₁ < σ ∧ -b₂ < σ ∧ σ < α`. -/
theorem inMeijerGStrip_one_three_two_one_iff (α b₁ b₂ σ : ℝ) :
    InMeijerGStrip 2 1 1 3 ![1 - α] ![b₁, b₂, -α] σ ↔
      -b₁ < σ ∧ -b₂ < σ ∧ σ < α := by
  rw [inMeijerGStrip_iff]
  constructor
  · rintro ⟨hL, hR⟩
    exact ⟨by simpa using hL 0 (by decide), by simpa using hL 1 (by decide),
      by simpa [sub_sub_cancel] using hR 0 (by decide)⟩
  · rintro ⟨h₁, h₂, hα⟩
    refine ⟨fun j hj ↦ ?_, fun i _ ↦ ?_⟩
    · fin_cases j
      · simpa using h₁
      · simpa using h₂
      · exact absurd hj (by decide)
    · fin_cases i; simpa [sub_sub_cancel] using hα

end Complex

namespace Real

private lemma meijerGKernelReal_one_three_two_one {α b₁ b₂ s : ℝ} (hsα : s < α) :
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

/-- **Prudnikov Vol. 3 Eq. (1.16.4.1)**: integral representation of
$G_{1,3}^{2,1}(z \mid 1-\alpha ; b_1, b_2, -\alpha)$ on $(0, \infty)$ for $-b_1 < \alpha$ and
$-b_2 < \alpha$:
$$G_{1,3}^{2,1}\!\left(z \,\middle|\,
    \begin{smallmatrix}1-\alpha\\ b_1, b_2, -\alpha\end{smallmatrix}\right)
  = \int_0^1 u^{\alpha - 1} G_{0,2}^{2,0}\!\left(z u \,\middle|\,
    \begin{smallmatrix}-\\ b_1, b_2\end{smallmatrix}\right)\mathrm{d}u.$$ -/
theorem sectorialMeijerG_one_three_two_one_eq_integral {α b₁ b₂ z : ℝ} (h₁ : -b₁ < α) (h₂ : -b₂ < α)
    (hz : 0 < z) :
    sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α] z =
      ∫ u in Ioc (0 : ℝ) 1, u ^ (α - 1) * sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (z * u) := by
  let g : ℝ → ℝ := sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂]
  let f : ℝ → ℝ := fun w ↦ ∫ u in Ioc (0 : ℝ) 1, u ^ (α - 1) * g (w * u)
  have hg_val : Complex.MeijerGValid 2 0 0 2 Fin.elim0 ![b₁, b₂] :=
    Complex.meijerGValid_zero_two_two_zero b₁ b₂
  let lo : ℝ := max (-b₁) (-b₂)
  have hlo : lo < α := max_lt h₁ h₂
  let c₀ : ℝ := (lo + α) / 2
  have hc₀_lo : lo < c₀ := by dsimp [c₀]; linarith
  have hc₀_strip : Complex.InMeijerGStrip 2 0 0 2 Fin.elim0 ![b₁, b₂] c₀ :=
    (Complex.inMeijerGStrip_zero_two_two_zero_iff b₁ b₂ c₀).mpr
      ⟨(show -b₁ ≤ lo from le_max_left _ _).trans_lt hc₀_lo,
       (show -b₂ ≤ lo from le_max_right _ _).trans_lt hc₀_lo⟩
  obtain ⟨M, hM, hg_bd⟩ := norm_sectorialMeijerG_le_rpow hg_val hc₀_strip
  have hfc : ContinuousOn f (Ioi 0) := by
    intro z₀ (hz₀ : 0 < z₀)
    let K : ℝ := M * max ((z₀ / 2) ^ (-c₀)) ((3 * z₀ / 2) ^ (-c₀))
    have hball : Ioo (z₀ / 2) (3 * z₀ / 2) ∈ 𝓝 z₀ := Ioo_mem_nhds (by linarith) (by linarith)
    have hint_bd : IntegrableOn (fun u : ℝ ↦ K * u ^ ((α - c₀) - 1)) (Ioc 0 1) :=
      (integrableOn_Ioc_zero_one_rpow_mg (by dsimp [c₀]; linarith)).const_mul K
    refine (continuousAt_of_dominated (μ := volume.restrict (Ioc 0 1))
      (bound := fun u : ℝ ↦ K * u ^ ((α - c₀) - 1)) ?_ ?_ hint_bd ?_).continuousWithinAt
    · filter_upwards [hball] with w _
      exact ((by fun_prop : Measurable fun u : ℝ ↦
        u ^ (α - 1) * g (w * u)).aestronglyMeasurable)
    · filter_upwards [hball] with w hw
      refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun u hu ↦ ?_
      have hw0 : 0 < w := (half_pos hz₀).trans hw.1
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
        (sectorialMeijerG_zero_two_two_zero_nonneg b₁ b₂ (w * u)))]
      have hbd1 : g (w * u) ≤ M * (w * u) ^ (-c₀) :=
        (le_abs_self _).trans (hg_bd (w * u) (mul_pos hw0 hu.1))
      have hbd2 : w ^ (-c₀) ≤ max ((z₀ / 2) ^ (-c₀)) ((3 * z₀ / 2) ^ (-c₀)) :=
        rpow_le_max_Icc_mg (half_pos hz₀) hw.1.le hw.2.le
      calc u ^ (α - 1) * g (w * u)
          ≤ u ^ (α - 1) * (M * (w * u) ^ (-c₀)) :=
            mul_le_mul_of_nonneg_left hbd1 (Real.rpow_nonneg hu.1.le _)
        _ = M * w ^ (-c₀) * (u ^ (α - 1) * u ^ (-c₀)) := by
            rw [Real.mul_rpow hw0.le hu.1.le]; ring
        _ ≤ K * u ^ ((α - c₀) - 1) := by
            rw [← Real.rpow_add hu.1, show α - 1 + -c₀ = (α - c₀) - 1 by ring]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd2 hM.le)
              (Real.rpow_nonneg hu.1.le _)
    · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun u hu ↦ ?_
      have hg_cont : ContinuousAt g (z₀ * u) :=
        (continuousOn_sectorialMeijerG hg_val).continuousAt (Ioi_mem_nhds (mul_pos hz₀ hu.1))
      have hmul : ContinuousAt (fun w : ℝ ↦ w * u) z₀ := continuousAt_id.mul continuousAt_const
      exact continuousAt_const.mul (hg_cont.comp (x := z₀) hmul)
  have hmellin_all : ∀ s : ℝ, -b₁ < s → -b₂ < s → s < α →
      IntegrableOn (fun w : ℝ ↦ w ^ (s - 1) * f w) (Ioi 0) ∧
        ∫ w in Ioi (0 : ℝ), w ^ (s - 1) * f w =
          Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) / (α - s) := by
    intro s hsa hsb hsα
    have hm_g := mellin_sectorialMeijerG_real_eq hg_val
      ((Complex.inMeijerGStrip_zero_two_two_zero_iff b₁ b₂ s).mpr ⟨hsa, hsb⟩)
    have hg_mellin : ∫ w in Ioi (0 : ℝ), w ^ (s - 1) * g w =
        Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) := by
      rw [hm_g.2, meijerGKernelReal_zero_two_two_zero, Complex.ofReal_re]
    let F : ℝ → ℝ → ℝ := fun w u ↦ w ^ (s - 1) * (u ^ (α - 1) * g (u * w))
    have hF_meas : Measurable (Function.uncurry F) := by
      change Measurable (fun p : ℝ × ℝ ↦ p.1 ^ (s - 1) * (p.2 ^ (α - 1) * g (p.2 * p.1)))
      fun_prop
    have hF_x : ∀ u ∈ Ioc (0 : ℝ) 1, IntegrableOn (fun w ↦ F w u) (Ioi 0) := fun u hu ↦
      IntegrableOn.congr_fun
        ((integrableOn_Ioi_rpow_mul_comp_mul_left_mg hu.1 hm_g.1).const_mul (u ^ (α - 1)))
        (fun w _ ↦ by dsimp only [F]; ring) measurableSet_Ioi
    have hF_eq : ∀ u ∈ Ioc (0 : ℝ) 1,
        (∫ w in Ioi (0 : ℝ), F w u) =
          (Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s)) * u ^ (α - s - 1) := by
      intro u hu
      have hcon : (∫ w in Ioi (0 : ℝ), F w u) =
          u ^ (α - 1) * ∫ w in Ioi (0 : ℝ), w ^ (s - 1) * g (u * w) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by dsimp only [F]; ring
      rw [hcon, mellin_comp_mul_left_mg g hu.1, hg_mellin]
      have hpow : u ^ (α - 1) * u ^ (-s) = u ^ (α - s - 1) := by
        rw [← Real.rpow_add hu.1]; congr 1; ring
      linear_combination (Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s)) * hpow
    have hF_y : IntegrableOn (fun u ↦ ∫ w in Ioi (0 : ℝ), F w u) (Ioc 0 1) :=
      IntegrableOn.congr_fun
        ((integrableOn_Ioc_zero_one_rpow_mg (sub_pos.mpr hsα)).const_mul
          (Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s)))
        (fun u hu ↦ (hF_eq u hu).symm) measurableSet_Ioc
    have hswap := setIntegral_swap_of_nonneg_mg measurableSet_Ioi measurableSet_Ioc hF_meas
      (fun w (hw : 0 < w) u hu ↦ mul_nonneg (Real.rpow_nonneg hw.le _)
        (mul_nonneg (Real.rpow_nonneg hu.1.le _) (sectorialMeijerG_zero_two_two_zero_nonneg b₁ b₂ (u
          * w))))
      hF_x hF_y
    have hfun : ∀ w ∈ Ioi (0 : ℝ), (∫ u in Ioc (0 : ℝ) 1, F w u) = w ^ (s - 1) * f w := by
      intro w _
      dsimp only [f]
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by dsimp only [F]; rw [mul_comm u w]
    refine ⟨IntegrableOn.congr_fun hswap.1 hfun measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi hfun, hswap.2,
      setIntegral_congr_fun measurableSet_Ioc hF_eq, integral_const_mul,
      integral_Ioc_zero_one_rpow_mg (sub_pos.mpr hsα), mul_one_div]
  let σ₁ : ℝ := lo + (α - lo) / 4
  let σ₂ : ℝ := lo + 3 * (α - lo) / 4
  have hlo₁ : lo < σ₁ := by dsimp [σ₁]; linarith
  have hlo₂ : lo < σ₂ := by dsimp [σ₂]; linarith
  have h1a : -b₁ < σ₁ := (show -b₁ ≤ lo from le_max_left _ _).trans_lt hlo₁
  have h1b : -b₂ < σ₁ := (show -b₂ ≤ lo from le_max_right _ _).trans_lt hlo₁
  have h1α : σ₁ < α := by dsimp [σ₁]; linarith
  have h2a : -b₁ < σ₂ := (show -b₁ ≤ lo from le_max_left _ _).trans_lt hlo₂
  have h2b : -b₂ < σ₂ := (show -b₂ ≤ lo from le_max_right _ _).trans_lt hlo₂
  have h2α : σ₂ < α := by dsimp [σ₂]; linarith
  have heq := sectorialMeijerG_eqOn_Ioi_of_mellin_eqOn_Ioo
    (Complex.meijerGValid_one_three_two_one h₁ h₂) hfc
    ((Complex.inMeijerGStrip_one_three_two_one_iff α b₁ b₂ σ₁).mpr ⟨h1a, h1b, h1α⟩)
    ((Complex.inMeijerGStrip_one_three_two_one_iff α b₁ b₂ σ₂).mpr ⟨h2a, h2b, h2α⟩)
    (mellinConvergent_ofReal_of_integrableOn (hmellin_all σ₁ h1a h1b h1α).1)
    (mellinConvergent_ofReal_of_integrableOn (hmellin_all σ₂ h2a h2b h2α).1)
    (c := σ₁) (d := σ₂) (by dsimp [σ₁, σ₂]; linarith) le_rfl le_rfl
    fun s hs ↦ by
      have hsα : s < α := hs.2.trans h2α
      rw [(hmellin_all s (h1a.trans hs.1) (h1b.trans hs.1) hsα).2,
        meijerGKernelReal_one_three_two_one hsα, Complex.ofReal_re]
  exact (heq hz).symm

/-- Prudnikov Vol. 3 Eq. (1.16.4.1) on $(0, B]$: for $-b_1 < \alpha$, $-b_2 < \alpha$, $0 < c$,
and $0 < B$,
$$\int_0^B y^{\alpha - 1} G_{0,2}^{2,0}\!\left(c y \,\middle|\,
    \begin{smallmatrix}-\\ b_1, b_2\end{smallmatrix}\right)\mathrm{d}y
  = B^\alpha G_{1,3}^{2,1}\!\left(c B \,\middle|\,
    \begin{smallmatrix}1-\alpha\\ b_1, b_2, -\alpha\end{smallmatrix}\right).$$ -/
theorem integral_Ioc_rpow_mul_sectorialMeijerG_zero_two_two_zero {α b₁ b₂ c B : ℝ} (h₁ : -b₁ < α)
    (h₂ : -b₂ < α) (hc : 0 < c) (hB : 0 < B) :
    ∫ y in Ioc 0 B, y ^ (α - 1) * sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (c * y) =
      B ^ α * sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α] (c * B) := by
  have hcB : 0 < c * B := mul_pos hc hB
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun u _ ↦ hasDerivWithinAt_mul_left_mg B (Ioc 0 1) u) (injOn_mul_left_mg hB (Ioc 0 1))
    (fun y : ℝ ↦ y ^ (α - 1) * sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (c * y))
  rw [mul_left_image_Ioc_mg hB, mul_one] at hsub
  rw [hsub, sectorialMeijerG_one_three_two_one_eq_integral h₁ h₂ hcB, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  have hscale := abs_deriv_mul_left_smul_rpow_mg (s := α) hB
    (fun y ↦ sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (c * y)) hu.1
  simpa [mul_assoc] using hscale

/-- Prudnikov Vol. 3 Eq. (1.16.4.1) on $[B_1, B_2]$ for $-b_1 < \alpha$, $-b_2 < \alpha$,
$\alpha > 0$, $0 < c$, and $0 \le B_1 \le B_2$:
$$\int_{B_1}^{B_2} y^{\alpha - 1} G_{0,2}^{2,0}\!\left(c y \,\middle|\,
    \begin{smallmatrix}-\\ b_1, b_2\end{smallmatrix}\right)\mathrm{d}y
  = B_2^\alpha G_{1,3}^{2,1}\!\left(c B_2 \,\middle|\,
    \begin{smallmatrix}1-\alpha\\ b_1, b_2, -\alpha\end{smallmatrix}\right)
  - B_1^\alpha G_{1,3}^{2,1}\!\left(c B_1 \,\middle|\,
    \begin{smallmatrix}1-\alpha\\ b_1, b_2, -\alpha\end{smallmatrix}\right).$$ -/
theorem integral_Icc_rpow_mul_sectorialMeijerG_zero_two_two_zero {α b₁ b₂ c B₁ B₂ : ℝ} (h₁ : -b₁ <
    α)
    (h₂ : -b₂ < α) (hα : 0 < α) (hc : 0 < c) (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) :
    ∫ y in Icc B₁ B₂, y ^ (α - 1) * sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (c * y) =
      B₂ ^ α * sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α] (c * B₂) -
        B₁ ^ α * sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α] (c * B₁) := by
  have hint_full : IntegrableOn (fun y : ℝ ↦
      y ^ (α - 1) * sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (c * y)) (Ioi 0) :=
    integrableOn_Ioi_rpow_mul_comp_mul_left_mg hc
      (mellin_sectorialMeijerG_real_eq (Complex.meijerGValid_zero_two_two_zero b₁ b₂)
        ((Complex.inMeijerGStrip_zero_two_two_zero_iff b₁ b₂ α).mpr ⟨h₁, h₂⟩)).1
  rcases eq_or_lt_of_le hB₁ with rfl | hB₁_pos
  · rcases eq_or_lt_of_le hB with rfl | hB₂_pos
    · simp
    · rw [integral_Icc_eq_integral_Ioc, integral_Ioc_rpow_mul_sectorialMeijerG_zero_two_two_zero h₁
      h₂ hc
        hB₂_pos, Real.zero_rpow hα.ne', zero_mul, sub_zero]
  · have hB₂_pos : 0 < B₂ := hB₁_pos.trans_le hB
    have hint₂ : IntegrableOn (fun y : ℝ ↦
        y ^ (α - 1) * sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (c * y)) (Ioc 0 B₂) :=
      hint_full.mono_set (Ioc_subset_Ioi_self)
    have hint₁ := hint₂.mono_set (Ioc_subset_Ioc_right hB)
    have hint_diff := hint₂.mono_set (Ioc_subset_Ioc_left hB₁_pos.le)
    have hunion : Ioc 0 B₁ ∪ Ioc B₁ B₂ = Ioc 0 B₂ := Ioc_union_Ioc_eq_Ioc hB₁_pos.le hB
    have hdisj : Disjoint (Ioc 0 B₁) (Ioc B₁ B₂) :=
      disjoint_iff_inf_le.mpr fun _ hy ↦ (not_lt.mpr hy.1.2 hy.2.1).elim
    have hsplit : (∫ y in Ioc 0 B₂, y ^ (α - 1) * sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (c *
      y)) =
        (∫ y in Ioc 0 B₁, y ^ (α - 1) * sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (c * y)) +
          (∫ y in Ioc B₁ B₂, y ^ (α - 1) * sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (c * y)) :=
            by
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hint₁ hint_diff]
    rw [integral_Ioc_rpow_mul_sectorialMeijerG_zero_two_two_zero h₁ h₂ hc hB₂_pos,
      integral_Ioc_rpow_mul_sectorialMeijerG_zero_two_two_zero h₁ h₂ hc hB₁_pos] at hsplit
    rw [integral_Icc_eq_integral_Ioc]; linarith

/-- Strict positivity of $G_{1,3}^{2,1}(z \mid 1-\alpha ; b_1, b_2, -\alpha)$ for $-b_1 < \alpha$,
$-b_2 < \alpha$, and $z > 0$. -/
theorem sectorialMeijerG_one_three_two_one_pos {α b₁ b₂ z : ℝ} (h₁ : -b₁ < α) (h₂ : -b₂ < α)
    (hz : 0 < z) :
    0 < sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α] z := by
  rw [sectorialMeijerG_one_three_two_one_eq_integral h₁ h₂ hz,
    setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioc (0 : ℝ) 1 ⊆ Function.support (fun u : ℝ ↦
        u ^ (α - 1) * sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] (z * u)) :=
      fun u hu ↦ (mul_pos (Real.rpow_pos_of_pos hu.1 _)
        (sectorialMeijerG_zero_two_two_zero_pos b₁ b₂ (mul_pos hz hu.1))).ne'
    rw [inter_eq_self_of_subset_right hsub, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  · exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun u hu ↦
      mul_nonneg (Real.rpow_nonneg hu.1.le _) (sectorialMeijerG_zero_two_two_zero_nonneg b₁ b₂ (z *
        u))
  · exact (integrableOn_Ioi_rpow_mul_comp_mul_left_mg hz
      (mellin_sectorialMeijerG_real_eq (Complex.meijerGValid_zero_two_two_zero b₁ b₂)
        ((Complex.inMeijerGStrip_zero_two_two_zero_iff b₁ b₂ α).mpr ⟨h₁, h₂⟩)).1).mono_set
      Ioc_subset_Ioi_self

/-- Nonnegativity of $G_{1,3}^{2,1}(z \mid 1-\alpha ; b_1, b_2, -\alpha)$ for all
$z \in \mathbb{R}$. -/
theorem sectorialMeijerG_one_three_two_one_nonneg (α b₁ b₂ z : ℝ) :
    0 ≤ sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α] z := by
  by_cases h : -b₁ < α ∧ -b₂ < α
  · by_cases hz : 0 < z
    · exact (sectorialMeijerG_one_three_two_one_pos h.1 h.2 hz).le
    · rw [sectorialMeijerG_of_nonpos _ _ _ _ _ _ (not_lt.mp hz)]
  · rw [sectorialMeijerG_of_not_valid]
    intro hv
    have hS := (Complex.inMeijerGStrip_one_three_two_one_iff α b₁ b₂ _).mp
      (Complex.meijerGAbscissa_mem_inMeijerGStrip hv.2.2.2)
    exact h ⟨hS.1.trans hS.2.2, hS.2.1.trans hS.2.2⟩

/-- Antitonicity of $z \mapsto G_{1,3}^{2,1}(z \mid 1-\alpha ; \nu, 0, -\alpha)$ on $(0, \infty)$
for $-\nu < \alpha$ and $0 < \alpha$. -/
theorem antitoneOn_sectorialMeijerG_one_three_two_one {α ν : ℝ} (h₁ : -ν < α) (h₂ : 0 < α) :
    AntitoneOn (fun z : ℝ ↦ sectorialMeijerG 2 1 1 3 ![1 - α] ![ν, 0, -α] z) (Ioi 0) := by
  have h0' : -(0 : ℝ) < α := by simpa using h₂
  intro z₁ hz₁ z₂ hz₂ hz
  dsimp only
  rw [sectorialMeijerG_one_three_two_one_eq_integral h₁ h0' hz₁,
    sectorialMeijerG_one_three_two_one_eq_integral h₁ h0' hz₂]
  have hint : ∀ z > 0, IntegrableOn (fun u : ℝ ↦
      u ^ (α - 1) * sectorialMeijerG 2 0 0 2 Fin.elim0 ![ν, 0] (z * u)) (Ioc 0 1) := fun z hz' ↦
    (integrableOn_Ioi_rpow_mul_comp_mul_left_mg hz'
      (mellin_sectorialMeijerG_real_eq (Complex.meijerGValid_zero_two_two_zero ν 0)
        ((Complex.inMeijerGStrip_zero_two_two_zero_iff ν 0 α).mpr ⟨h₁, h0'⟩)).1).mono_set
      Ioc_subset_Ioi_self
  refine setIntegral_mono_on (hint z₂ hz₂) (hint z₁ hz₁) measurableSet_Ioc fun u hu ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu.1.le _)
  exact antitoneOn_sectorialMeijerG_zero_two_two_zero ν (mul_pos hz₁ hu.1) (mul_pos hz₂ hu.1)
    (mul_le_mul_of_nonneg_right hz hu.1.le)

/-- Small-argument limit of $G_{1,3}^{2,1}(z \mid 1-\alpha ; \nu, 0, -\alpha)$ as $z \to 0^+$ for
$\nu > 0$ and $\alpha > 0$:
$$\lim_{z \to 0^+} G_{1,3}^{2,1}\!\left(z \,\middle|\,
    \begin{smallmatrix}1-\alpha\\ \nu, 0, -\alpha\end{smallmatrix}\right)
  = \frac{\Gamma(\nu)}{\alpha}.$$ -/
theorem tendsto_sectorialMeijerG_one_three_two_one_nhdsGT_zero {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    Tendsto (fun z : ℝ ↦ sectorialMeijerG 2 1 1 3 ![1 - α] ![ν, 0, -α] z)
      (𝓝[>] 0) (𝓝 (Real.Gamma ν / α)) := by
  have h1 : -ν < α := (neg_lt_zero.mpr hν).trans hα
  have h2 : -(0 : ℝ) < α := by simpa using hα
  have hlim : Tendsto (fun z : ℝ ↦ ∫ u in Ioc (0 : ℝ) 1,
        u ^ (α - 1) * sectorialMeijerG 2 0 0 2 Fin.elim0 ![ν, 0] (z * u))
      (𝓝[>] 0) (𝓝 (∫ u in Ioc (0 : ℝ) 1, u ^ (α - 1) * Real.Gamma ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ u ^ (α - 1) * Real.Gamma ν) ?_ ?_
      ((integrableOn_Ioc_zero_one_rpow_mg hα).mul_const (Real.Gamma ν)) ?_
    · filter_upwards [self_mem_nhdsWithin] with z _
      exact (by fun_prop : Measurable fun u : ℝ ↦
        u ^ (α - 1) * sectorialMeijerG 2 0 0 2 Fin.elim0 ![ν, 0] (z * u)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with z _
      refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun u hu ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
        (sectorialMeijerG_zero_two_two_zero_nonneg ν 0 (z * u)))]
      exact mul_le_mul_of_nonneg_left (sectorialMeijerG_zero_two_two_zero_le_Gamma hν (z * u))
        (Real.rpow_nonneg hu.1.le _)
    · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun u hu ↦ ?_
      have hzu : Tendsto (fun z : ℝ ↦ z * u) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : ContinuousAt (fun z : ℝ ↦ z * u) 0 := continuousAt_id.mul continuousAt_const
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz; exact mul_pos hz hu.1
      exact ((tendsto_sectorialMeijerG_zero_two_two_zero_nhdsGT_zero hν).comp hzu).const_mul (u ^ (α
        - 1))
  have hval : (∫ u in Ioc (0 : ℝ) 1, u ^ (α - 1) * Real.Gamma ν) = Real.Gamma ν / α := by
    rw [integral_mul_const, integral_Ioc_zero_one_rpow_mg hα, one_div_mul_eq_div]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (sectorialMeijerG_one_three_two_one_eq_integral h1 h2 hz).symm

/-- Global upper bound $G_{1,3}^{2,1}(z \mid 1-\alpha ; \nu, 0, -\alpha) \le \Gamma(\nu)/\alpha$
for $\alpha > 0$, $\nu > 0$, and all $z \in \mathbb{R}$. -/
theorem sectorialMeijerG_one_three_two_one_le {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (z : ℝ) :
    sectorialMeijerG 2 1 1 3 ![1 - α] ![ν, 0, -α] z ≤ Real.Gamma ν / α := by
  rcases le_or_gt z 0 with hz | hz
  · rw [sectorialMeijerG_of_nonpos _ _ _ _ _ _ hz]
    exact div_nonneg (Real.Gamma_pos_of_pos hν).le hα.le
  · refine ge_of_tendsto (tendsto_sectorialMeijerG_one_three_two_one_nhdsGT_zero hα hν) ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_le_nhds hz).filter_mono nhdsWithin_le_nhds] with y hy hyz
    exact antitoneOn_sectorialMeijerG_one_three_two_one (by linarith) hα hy hz hyz

end Real

end
