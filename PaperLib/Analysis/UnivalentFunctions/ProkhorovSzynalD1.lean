module

public import PaperLib.Analysis.UnivalentFunctions.SchwarzCoeff

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Prokhorov–Szynal's $D_1$ Cubic Coefficient Regions for the Schwarz Class

Extends `PaperLib.Analysis.UnivalentFunctions.SchwarzCoeff` with **Prokhorov–Szynal's $D_1$
cubic coefficient regions** on the Schwarz class $\Omega$ (`Complex.IsSchwarzMap`), covering both
the upper-tail region `4 ≤ |μ|, (2 / 3) * (|μ| - 1) ≤ ν` and the negative-`ν` region
`1 / 2 ≤ |μ|, ν ≤ -(2 / 3) * (|μ| + 1)` (D. V. Prokhorov and J. Szynal, *Inverse coefficients for
$(\alpha, \beta)$-convex functions*, Ann. Univ. Mariae Curie-Sklodowska Sect. A 35 (1981),
125–143 (1984), Lemma 2, p. 128), together with strict interior bounds whenever `‖deriv ω 0‖ < 1`,
attainment on the identity map, and threshold-sharpness counterexamples outside $D_1$.

## Main declarations

- `Complex.ProkhorovSzynalD1`, `Complex.prokhorovSzynalD1_def`, `Complex.prokhorovSzynalD1_iff`:
  Prokhorov–Szynal's $D_1$ region
  `(1 / 2 ≤ |μ| ∧ ν ≤ -(2 / 3) * (|μ| + 1)) ∨ (4 ≤ |μ| ∧ (2 / 3) * (|μ| - 1) ≤ ν)`.
- `Complex.IsSchwarzMap.norm_prokhorovSzynal_le_of_four_le`,
  `Complex.IsSchwarzMap.norm_prokhorovSzynal_lt_of_four_le_of_norm_deriv_lt_one`,
  `Complex.IsSchwarzMap.norm_prokhorovSzynal_le_neg_of_half_le`,
  `Complex.IsSchwarzMap.norm_prokhorovSzynal_lt_neg_of_half_le_of_norm_deriv_lt_one`,
  `Complex.IsSchwarzMap.norm_prokhorovSzynal_le_abs`: $D_1$ bounds (`≤ ν`, `≤ -ν`, `≤ |ν|`) and
  strict interior bounds when `‖deriv ω 0‖ < 1`.
- `Complex.norm_prokhorovSzynal_id`, `Complex.not_prokhorovSzynalD1_one_neg_half`,
  `Complex.exists_isSchwarzMap_prokhorovSzynal_gt_abs_of_neg_gt_threshold`: equality witness
  (`ω = id`) and sharpness counterexample outside $D_1$.

## References

* Ming Li, Ao-Li Zhu, *Coefficient estimates for the class of q-starlike functions*,
  arXiv:2508.03223 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Auxiliary Schur reduction and negation invariance -/

section Helpers

private lemma dslope_zero_diff_and_val {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    DifferentiableOn ℂ (dslope ω 0) (Metric.ball 0 1) ∧ dslope ω 0 0 = deriv ω 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  exact ⟨(_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω.differentiableOn,
    dslope_same ω 0⟩

private lemma norm_prokhorovSzynal_le_of_schur_real {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    {μ ν B : ℝ} (hB : |ν| ≤ B)
    (hreal : ∀ r x y : ℝ, 0 ≤ r → r < 1 → x ^ 2 + y ^ 2 ≤ 1 →
      (1 - r ^ 2) * (1 - (x ^ 2 + y ^ 2)) +
        r * √(((1 - r ^ 2) * (μ * x - x ^ 2 + y ^ 2) + ν * r ^ 2) ^ 2 +
          (1 - r ^ 2) ^ 2 * (μ * y - 2 * x * y) ^ 2) ≤ B) :
    ‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
      (ν : ℂ) * deriv ω 0 ^ 3‖ ≤ B := by
  set c₁ : ℂ := deriv ω 0
  have hc₁_le : ‖c₁‖ ≤ 1 := by
    simpa [c₁, dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos)
  rcases hc₁_le.eq_or_lt with hc₁_eq | hc₁_lt
  · obtain ⟨hψ_diff, hψ0⟩ := dslope_zero_diff_and_val hω
    have hismax : IsMaxOn (norm ∘ dslope ω 0) (Metric.ball 0 1) 0 := fun z hz ↦ by
      change ‖dslope ω 0 z‖ ≤ ‖dslope ω 0 0‖; rw [hψ0, hc₁_eq]; exact hω.norm_dslope_le_one hz
    have hconst : EqOn (dslope ω 0) (Function.const ℂ (dslope ω 0 0)) (Metric.ball 0 1) :=
      eq_const_of_exists_max hψ_diff (mem_ball_self one_pos) hismax
    have hω_eq : EqOn ω (fun z ↦ c₁ * z) (Metric.ball 0 1) := fun z hz ↦ by
      have h := sub_smul_dslope ω 0 z
      rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
      rw [← h, hconst hz, Function.const_apply, hψ0, mul_comm]
    have hev : ω =ᶠ[𝓝 (0 : ℂ)] fun z ↦ c₁ * z :=
      hω_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hc₂ : iteratedDeriv 2 ω 0 = 0 := by
      rw [hev.iteratedDeriv_eq 2, iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]; simp
    have hc₃ : iteratedDeriv 3 ω 0 = 0 := by
      rw [hev.iteratedDeriv_eq 3, iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]; simp
    rw [hc₂, hc₃]; simpa [c₁, hc₁_eq] using hB
  · set r : ℝ := ‖c₁‖
    have hr0 : 0 ≤ r := norm_nonneg c₁
    let α : ℂ := if c₁ = 0 then 1 else (r : ℂ) / c₁
    have hα_norm : ‖α‖ = 1 := by
      by_cases hc0 : c₁ = 0
      · simp [α, hc0]
      · simp only [α, hc0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0]
        exact div_self (norm_ne_zero_iff.mpr hc0)
    have hα_mul : α * c₁ = (r : ℂ) := by
      by_cases hc0 : c₁ = 0 <;> simp [α, hc0, r]
    let ω₁ : ℂ → ℂ := fun z ↦ ω (α * z)
    have hω₁ : IsSchwarzMap ω₁ := hω.comp_mul hα_norm.le
    have hrew :
        iteratedDeriv 3 ω₁ 0 / 6 + (μ : ℂ) * deriv ω₁ 0 * (iteratedDeriv 2 ω₁ 0 / 2) +
            (ν : ℂ) * deriv ω₁ 0 ^ 3 =
          α ^ 3 * (iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
            (ν : ℂ) * deriv ω 0 ^ 3) := by
      rw [hω.deriv_comp_mul_zero α, hω.iteratedDeriv_two_comp_mul_zero_div_two α,
        hω.iteratedDeriv_three_comp_mul_zero_div_six α]; ring
    rw [← show ‖iteratedDeriv 3 ω₁ 0 / 6 + (μ : ℂ) * deriv ω₁ 0 * (iteratedDeriv 2 ω₁ 0 / 2) +
          (ν : ℂ) * deriv ω₁ 0 ^ 3‖ =
        ‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
          (ν : ℂ) * deriv ω 0 ^ 3‖ by rw [hrew, norm_mul, norm_pow, hα_norm, one_pow, one_mul]]
    have hω₁_d : deriv ω₁ 0 = (r : ℂ) := by rw [hω.deriv_comp_mul_zero α]; exact hα_mul
    have hω₁_lt : ‖deriv ω₁ 0‖ < 1 := by
      rw [hω₁_d, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hc₁_lt
    obtain ⟨g, _, hd₁_le, hd₂_le, h2_rep, h3_rep⟩ := hω₁.exists_schur_coeff_two_three_repr hω₁_lt
    set d₁ : ℂ := deriv g 0
    set d₂ : ℂ := iteratedDeriv 2 g 0 / 2
    rw [hω₁_d, Complex.norm_real, Real.norm_of_nonneg hr0] at h2_rep h3_rep
    simp only [conj_ofReal, ofReal_pow] at h2_rep h3_rep
    let Z : ℂ := (1 - (r : ℂ) ^ 2) * ((μ : ℂ) * d₁ - d₁ ^ 2) + (ν : ℂ) * (r : ℂ) ^ 2
    have hsplit :
        iteratedDeriv 3 ω₁ 0 / 6 + (μ : ℂ) * deriv ω₁ 0 * (iteratedDeriv 2 ω₁ 0 / 2) +
          (ν : ℂ) * deriv ω₁ 0 ^ 3 = (1 - (r : ℂ) ^ 2) * d₂ + (r : ℂ) * Z := by
      rw [hω₁_d, h2_rep, h3_rep]; dsimp only [Z]; ring
    have h1r_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
    have hZ_norm :
        ‖Z‖ = √(((1 - r ^ 2) * (μ * d₁.re - d₁.re ^ 2 + d₁.im ^ 2) + ν * r ^ 2) ^ 2 +
          (1 - r ^ 2) ^ 2 * (μ * d₁.im - 2 * d₁.re * d₁.im) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg Z), ← normSq_eq_norm_sq, normSq_apply]
      have hre : Z.re = (1 - r ^ 2) * (μ * d₁.re - d₁.re ^ 2 + d₁.im ^ 2) + ν * r ^ 2 := by
        dsimp only [Z]; simp only [add_re, mul_re, sub_re, one_re, one_im, sub_zero, ofReal_re,
          ofReal_im, sq, mul_im, zero_mul, add_zero, sub_im, zero_sub]; ring
      have him : Z.im = (1 - r ^ 2) * (μ * d₁.im - 2 * d₁.re * d₁.im) := by
        dsimp only [Z]; simp only [add_im, mul_im, sub_re, one_re, ofReal_re, ofReal_im, mul_re,
          zero_mul, sub_im, one_im, sub_zero, add_zero, sq]; ring
      rw [hre, him]; congr 1; ring
    have hd₁_sq : ‖d₁‖ ^ 2 = d₁.re ^ 2 + d₁.im ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; ring
    have hd₁_xy : d₁.re ^ 2 + d₁.im ^ 2 ≤ 1 := by rw [← hd₁_sq]; nlinarith [norm_nonneg d₁, hd₁_le]
    rw [hsplit]
    calc
      ‖(1 - (r : ℂ) ^ 2) * d₂ + (r : ℂ) * Z‖
          ≤ ‖(1 - (r : ℂ) ^ 2) * d₂‖ + ‖(r : ℂ) * Z‖ := norm_add_le _ _
      _ = (1 - r ^ 2) * ‖d₂‖ + r * ‖Z‖ := by
          rw [norm_mul, norm_mul, show (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) by
              push_cast; ring, Complex.norm_real, Real.norm_of_nonneg h1r_nn, Complex.norm_real,
            Real.norm_of_nonneg hr0]
      _ ≤ (1 - r ^ 2) * (1 - ‖d₁‖ ^ 2) + r * ‖Z‖ := by gcongr
      _ ≤ B := by rw [hd₁_sq, hZ_norm]; exact hreal r d₁.re d₁.im hr0 hc₁_lt hd₁_xy

private lemma norm_prokhorovSzynal_neg (ω : ℂ → ℂ) (μ ν : ℝ) :
    ‖iteratedDeriv 3 (fun z ↦ -ω z) 0 / 6 +
        ((-μ : ℝ) : ℂ) * deriv (fun z ↦ -ω z) 0 * (iteratedDeriv 2 (fun z ↦ -ω z) 0 / 2) +
        (ν : ℂ) * deriv (fun z ↦ -ω z) 0 ^ 3‖ =
      ‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
        (ν : ℂ) * deriv ω 0 ^ 3‖ := by
  have hd1 : deriv (fun z ↦ -ω z) 0 = -deriv ω 0 := deriv.neg
  have hd2 : iteratedDeriv 2 (fun z ↦ -ω z) 0 / 2 = -(iteratedDeriv 2 ω 0 / 2) := by
    rw [iteratedDeriv_fun_neg]; ring
  have hd3 : iteratedDeriv 3 (fun z ↦ -ω z) 0 / 6 = -(iteratedDeriv 3 ω 0 / 6) := by
    rw [iteratedDeriv_fun_neg]; ring
  rw [hd1, hd2, hd3, show -(iteratedDeriv 3 ω 0 / 6) +
      ((-μ : ℝ) : ℂ) * -deriv ω 0 * -(iteratedDeriv 2 ω 0 / 2) + (ν : ℂ) * (-deriv ω 0) ^ 3 =
    -(iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
      (ν : ℂ) * deriv ω 0 ^ 3) by push_cast; ring, norm_neg]

end Helpers

/-! ### Prokhorov–Szynal's $D_1$ regions -/

section ProkhorovSzynalD1

/-- The $D_1$ parameter region in Prokhorov–Szynal's cubic Schwarz coefficient inequality:
either `1 / 2 ≤ |μ|` and `ν ≤ -(2 / 3) * (|μ| + 1)`, or `4 ≤ |μ|` and `(2 / 3) * (|μ| - 1) ≤ ν`.
-/
def ProkhorovSzynalD1 (μ ν : ℝ) : Prop :=
  (1 / 2 ≤ |μ| ∧ ν ≤ -(2 / 3) * (|μ| + 1)) ∨ (4 ≤ |μ| ∧ (2 / 3) * (|μ| - 1) ≤ ν)

/-- Definitional characterization of `Complex.ProkhorovSzynalD1`. -/
theorem prokhorovSzynalD1_def (μ ν : ℝ) :
    ProkhorovSzynalD1 μ ν ↔
      (1 / 2 ≤ |μ| ∧ ν ≤ -(2 / 3) * (|μ| + 1)) ∨ (4 ≤ |μ| ∧ (2 / 3) * (|μ| - 1) ≤ ν) :=
  Iff.rfl

/-- Characterization of `Complex.ProkhorovSzynalD1`. -/
@[simp, grind =]
theorem prokhorovSzynalD1_iff {μ ν : ℝ} :
    ProkhorovSzynalD1 μ ν ↔
      (1 / 2 ≤ |μ| ∧ ν ≤ -(2 / 3) * (|μ| + 1)) ∨ (4 ≤ |μ| ∧ (2 / 3) * (|μ| - 1) ≤ ν) :=
  Iff.rfl

private lemma norm_coeff_one_mul_two_add_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    {ε : ℂ} (hε : ‖ε‖ = 2 / 3) :
    ‖deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) + ε * deriv ω 0 ^ 3‖ ≤ 2 / 3 := by
  set r : ℝ := ‖deriv ω 0‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have h2 : ‖iteratedDeriv 2 ω 0 / 2‖ ≤ 1 - r ^ 2 := hω.norm_coeff_two_le
  have hpoly : r * (1 - r ^ 2) + (2 / 3) * r ^ 3 = 2 / 3 - (1 - r) ^ 2 * (r + 2) / 3 := by ring
  calc
    ‖deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) + ε * deriv ω 0 ^ 3‖
        ≤ ‖deriv ω 0 * (iteratedDeriv 2 ω 0 / 2)‖ + ‖ε * deriv ω 0 ^ 3‖ := norm_add_le _ _
    _ = r * ‖iteratedDeriv 2 ω 0 / 2‖ + (2 / 3) * r ^ 3 := by rw [norm_mul, norm_mul, norm_pow, hε]
    _ ≤ r * (1 - r ^ 2) + (2 / 3) * r ^ 3 := by gcongr
    _ ≤ 2 / 3 := by
          rw [hpoly]
          linarith [show 0 ≤ (1 - r) ^ 2 * (r + 2) / 3 by positivity]

private lemma norm_prokhorovSzynal_linear_step {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    {μ₀ ν₀ B₀ ε μ ν : ℝ} (hε : |ε| = 2 / 3) (hμ : μ₀ ≤ |μ|)
    (hbase : ∀ {ω' : ℂ → ℂ}, IsSchwarzMap ω' →
      ‖iteratedDeriv 3 ω' 0 / 6 + (μ₀ : ℂ) * deriv ω' 0 * (iteratedDeriv 2 ω' 0 / 2) +
        (ν₀ : ℂ) * deriv ω' 0 ^ 3‖ ≤ B₀) :
    ‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
        (ν : ℂ) * deriv ω 0 ^ 3‖ ≤
      B₀ + (2 / 3) * (|μ| - μ₀) + |ν - (ν₀ + ε * (|μ| - μ₀))| * ‖deriv ω 0‖ ^ 3 := by
  wlog hμ0 : 0 ≤ μ generalizing ω μ
  · have hμ_neg : 0 ≤ -μ := neg_nonneg.mpr (not_le.mp hμ0).le
    have h := this hω.neg (by rwa [abs_neg]) hμ_neg
    rw [norm_prokhorovSzynal_neg, show deriv (fun z ↦ -ω z) 0 = -deriv ω 0 from deriv.neg,
      norm_neg, abs_neg] at h
    exact h
  rw [abs_of_nonneg hμ0] at hμ ⊢
  set t : ℝ := μ - μ₀
  set s : ℝ := ν - (ν₀ + ε * t)
  have ht0 : 0 ≤ t := sub_nonneg.mpr hμ
  have hmid : ‖deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) + (ε : ℂ) * deriv ω 0 ^ 3‖ ≤ 2 / 3 :=
    norm_coeff_one_mul_two_add_le hω (by simpa [Complex.norm_real, Real.norm_eq_abs] using hε)
  have hdecomp :
      iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
          (ν : ℂ) * deriv ω 0 ^ 3 =
        (iteratedDeriv 3 ω 0 / 6 + (μ₀ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
            (ν₀ : ℂ) * deriv ω 0 ^ 3) +
          (t : ℂ) * (deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) + (ε : ℂ) * deriv ω 0 ^ 3) +
          (s : ℂ) * deriv ω 0 ^ 3 := by
    dsimp [t, s]; push_cast; ring
  calc
    ‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
        (ν : ℂ) * deriv ω 0 ^ 3‖
        ≤ ‖iteratedDeriv 3 ω 0 / 6 + (μ₀ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
              (ν₀ : ℂ) * deriv ω 0 ^ 3‖ +
            ‖(t : ℂ) * (deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) + (ε : ℂ) * deriv ω 0 ^ 3)‖ +
            ‖(s : ℂ) * deriv ω 0 ^ 3‖ := by
          rw [hdecomp]; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ B₀ + t * (2 / 3) + |s| * ‖deriv ω 0‖ ^ 3 := by
          have hb := hbase hω
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ht0, Real.norm_eq_abs, norm_pow]
          gcongr
    _ = B₀ + (2 / 3) * (μ - μ₀) + |ν - (ν₀ + ε * (μ - μ₀))| * ‖deriv ω 0‖ ^ 3 := by
          dsimp [t, s]; ring

/-- **Prokhorov–Szynal upper-tail inequality on the Schwarz class $\Omega$.** For any `ω` in
`Complex.IsSchwarzMap` and `μ, ν : ℝ` satisfying `4 ≤ |μ|` and `(2 / 3) * (|μ| - 1) ≤ ν`,
`‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +`
`(ν : ℂ) * deriv ω 0 ^ 3‖ ≤ ν`. -/
theorem IsSchwarzMap.norm_prokhorovSzynal_le_of_four_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    {μ ν : ℝ} (hμ : 4 ≤ |μ|) (hν : (2 / 3) * (|μ| - 1) ≤ ν) :
    ‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
      (ν : ℂ) * deriv ω 0 ^ 3‖ ≤ ν := by
  have hc1 : ‖deriv ω 0‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _)
    (by simpa [dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos))
  have hbd := norm_prokhorovSzynal_linear_step hω (μ₀ := 4) (ν₀ := 2) (B₀ := 2) (ε := 2 / 3)
    (ν := ν) (by norm_num) hμ fun hω' ↦
    hω'.norm_prokhorovSzynal_le (μ := 4) (ν := 2) (by norm_num) (by norm_num) (by norm_num)
  have hs : 0 ≤ ν - (2 + (2 / 3) * (|μ| - 4)) := by linarith only [hν]
  rw [abs_of_nonneg hs] at hbd
  linarith [mul_le_of_le_one_right hs hc1]

/-- **Strict interior Prokhorov–Szynal upper-tail inequality on $\Omega$.** Whenever
`IsSchwarzMap ω` satisfies `‖deriv ω 0‖ < 1`, `4 ≤ |μ|`, and `(2 / 3) * (|μ| - 1) < ν`, the
cubic coefficient functional is strictly less than `ν`. -/
theorem IsSchwarzMap.norm_prokhorovSzynal_lt_of_four_le_of_norm_deriv_lt_one {ω : ℂ → ℂ}
    (hω : IsSchwarzMap ω) (hlt : ‖deriv ω 0‖ < 1) {μ ν : ℝ} (hμ : 4 ≤ |μ|)
    (hν : (2 / 3) * (|μ| - 1) < ν) :
    ‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
      (ν : ℂ) * deriv ω 0 ^ 3‖ < ν := by
  have hpow : ‖deriv ω 0‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg _) hlt (by norm_num)
  have hbd := norm_prokhorovSzynal_linear_step hω (μ₀ := 4) (ν₀ := 2) (B₀ := 2) (ε := 2 / 3)
    (ν := ν) (by norm_num) hμ fun hω' ↦
    hω'.norm_prokhorovSzynal_le (μ := 4) (ν := 2) (by norm_num) (by norm_num) (by norm_num)
  have hs : 0 < ν - (2 + (2 / 3) * (|μ| - 4)) := by linarith only [hν]
  rw [abs_of_pos hs] at hbd
  linarith [mul_lt_of_lt_one_right hs hpow]

private lemma prokhorovSzynal_neg_real_bound {r x y : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hxy : x ^ 2 + y ^ 2 ≤ 1) :
    (1 - r ^ 2) * (1 - (x ^ 2 + y ^ 2)) +
      r * √(((1 - r ^ 2) * (1 / 2 * x - x ^ 2 + y ^ 2) + (-1) * r ^ 2) ^ 2 +
        (1 - r ^ 2) ^ 2 * (1 / 2 * y - 2 * x * y) ^ 2) ≤ 1 := by
  set t : ℝ := r ^ 2
  set S : ℝ := t + (1 - t) * (x ^ 2 + y ^ 2)
  set R2 : ℝ :=
    t * (((1 - t) * (1 / 2 * x - x ^ 2 + y ^ 2) + (-1) * t) ^ 2 +
      (1 - t) ^ 2 * (1 / 2 * y - 2 * x * y) ^ 2)
  have ht0 : 0 ≤ t := sq_nonneg r
  have ht1 : t < 1 := by have : r ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith only [hr0]) hr1; linarith
  have hu0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
  have hS0 : 0 ≤ S := by positivity
  have hx1 : 0 ≤ 1 + x := by by_contra h; push Not at h; nlinarith [sq_nonneg y]
  have h1r : 0 ≤ 1 - r := (sub_pos.mpr hr1).le
  set A0 : ℝ := r ^ 2 + (1 - r ^ 2) * x ^ 2
  set B0 : ℝ := r * ((1 - r ^ 2) * (x / 2 - x ^ 2) - r ^ 2)
  have hA0_sub_nn : 0 ≤ A0 - B0 := by
    rw [show A0 - B0 = (1 + r) *
        ((r - (1 - r) * x / 4) ^ 2 + (1 - r) * x ^ 2 * (15 + 17 * r) / 16) by dsimp [A0, B0]; ring]
    positivity
  have hQ_nn : 0 ≤ r ^ 2 + r * (1 + r) * x / 2 + (1 - r ^ 2) * x ^ 2 := by
    rcases le_or_gt r (4 / 5) with hr45 | hr45
    · have hid : (1 - r ^ 2) * (r ^ 2 + r * (1 + r) * x / 2 + (1 - r ^ 2) * x ^ 2) =
          ((1 - r ^ 2) * x + (1 + r) * r / 4) ^ 2 + r ^ 2 * (1 + r) * (15 - 17 * r) / 16 := by
        ring
      have h15 : 0 ≤ 15 - 17 * r := by linarith only [hr45]
      exact nonneg_of_mul_nonneg_right (by rw [hid]; positivity) (sub_pos.mpr ht1)
    · have hid : r ^ 2 + r * (1 + r) * x / 2 + (1 - r ^ 2) * x ^ 2 =
          (1 - r) * (2 + r) / 2 + (1 - r) * (1 + r) * (1 + x) ^ 2 +
            (1 + r) * (1 + x) * (5 * r - 4) / 2 := by ring
      have h5r : 0 ≤ 5 * r - 4 := by linarith only [hr45]
      rw [hid]; positivity
  have hA0_add_nn : 0 ≤ A0 + B0 := by
    rw [show A0 + B0 = (1 - r) * (r ^ 2 + r * (1 + r) * x / 2 + (1 - r ^ 2) * x ^ 2) by
      dsimp [A0, B0]; ring]
    exact mul_nonneg h1r hQ_nn
  have hid_diff : S ^ 2 - R2 = (A0 - B0) * (A0 + B0) + (1 - t) * y ^ 2 *
      ((1 - t) ^ 2 * (2 * x ^ 2 + y ^ 2) + t * (3 / 4 + 13 / 4 * t + (1 - t) * (1 + x))) := by
    dsimp [S, R2, A0, B0, t]; ring
  have hR2_le : R2 ≤ S ^ 2 := by
    have hdiff : 0 ≤ S ^ 2 - R2 := by rw [hid_diff]; positivity
    linarith only [hdiff]
  have hsqrt_le : √R2 ≤ S := Real.sqrt_le_iff.mpr ⟨hS0, by simpa only [sq] using hR2_le⟩
  change (1 - t) * (1 - (x ^ 2 + y ^ 2)) + r * √(((1 - t) * (1 / 2 * x - x ^ 2 + y ^ 2) +
      (-1) * t) ^ 2 + (1 - t) ^ 2 * (1 / 2 * y - 2 * x * y) ^ 2) ≤ 1
  rw [← Real.sqrt_sq hr0, ← Real.sqrt_mul (sq_nonneg r)]
  dsimp [S, R2] at hsqrt_le ⊢
  linarith only [hsqrt_le]

private lemma norm_prokhorovSzynal_half_neg_one_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ‖iteratedDeriv 3 ω 0 / 6 + (1 / 2 : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) -
      deriv ω 0 ^ 3‖ ≤ 1 := by
  have h := norm_prokhorovSzynal_le_of_schur_real hω (μ := 1 / 2) (ν := -1) (B := 1)
    (by norm_num) fun _ _ _ hr0 hr1 hxy ↦ prokhorovSzynal_neg_real_bound hr0 hr1 hxy
  simpa [sub_eq_add_neg] using h

/-- **Prokhorov–Szynal negative-$\nu$ inequality on the Schwarz class $\Omega$.** For any `ω` in
`Complex.IsSchwarzMap` and `μ, ν : ℝ` satisfying `1 / 2 ≤ |μ|` and `ν ≤ -(2 / 3) * (|μ| + 1)`,
`‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +`
`(ν : ℂ) * deriv ω 0 ^ 3‖ ≤ -ν`. -/
theorem IsSchwarzMap.norm_prokhorovSzynal_le_neg_of_half_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    {μ ν : ℝ} (hμ : 1 / 2 ≤ |μ|) (hν : ν ≤ -(2 / 3) * (|μ| + 1)) :
    ‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
      (ν : ℂ) * deriv ω 0 ^ 3‖ ≤ -ν := by
  have hc1 : ‖deriv ω 0‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _)
    (by simpa [dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos))
  have hbd := norm_prokhorovSzynal_linear_step hω (μ₀ := 1 / 2) (ν₀ := -1) (B₀ := 1)
    (ε := -(2 / 3)) (ν := ν) (by norm_num) hμ fun hω' ↦ by
      simpa [sub_eq_add_neg] using norm_prokhorovSzynal_half_neg_one_le hω'
  have hs : ν - (-1 + (-(2 / 3)) * (|μ| - 1 / 2)) ≤ 0 := by linarith only [hν]
  rw [abs_of_nonpos hs] at hbd
  linarith [mul_le_of_le_one_right (neg_nonneg.mpr hs) hc1]

/-- **Strict interior Prokhorov–Szynal negative-$\nu$ inequality on $\Omega$.** Whenever
`IsSchwarzMap ω` satisfies `‖deriv ω 0‖ < 1`, `1 / 2 ≤ |μ|`, and `ν < -(2 / 3) * (|μ| + 1)`, the
cubic coefficient functional is strictly less than `-ν`. -/
theorem IsSchwarzMap.norm_prokhorovSzynal_lt_neg_of_half_le_of_norm_deriv_lt_one {ω : ℂ → ℂ}
    (hω : IsSchwarzMap ω) (hlt : ‖deriv ω 0‖ < 1) {μ ν : ℝ} (hμ : 1 / 2 ≤ |μ|)
    (hν : ν < -(2 / 3) * (|μ| + 1)) :
    ‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
      (ν : ℂ) * deriv ω 0 ^ 3‖ < -ν := by
  have hpow : ‖deriv ω 0‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg _) hlt (by norm_num)
  have hbd := norm_prokhorovSzynal_linear_step hω (μ₀ := 1 / 2) (ν₀ := -1) (B₀ := 1)
    (ε := -(2 / 3)) (ν := ν) (by norm_num) hμ fun hω' ↦ by
      simpa [sub_eq_add_neg] using norm_prokhorovSzynal_half_neg_one_le hω'
  have hs : ν - (-1 + (-(2 / 3)) * (|μ| - 1 / 2)) < 0 := by linarith only [hν]
  rw [abs_of_neg hs] at hbd
  linarith [mul_lt_of_lt_one_right (neg_pos.mpr hs) hpow]

/-- **Prokhorov–Szynal's cubic coefficient inequality on the $D_1$ region.** For any `ω` in
`Complex.IsSchwarzMap` and `(μ, ν) : ℝ × ℝ` satisfying `Complex.ProkhorovSzynalD1 μ ν`,
`‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +`
`(ν : ℂ) * deriv ω 0 ^ 3‖ ≤ |ν|`. -/
theorem IsSchwarzMap.norm_prokhorovSzynal_le_abs {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    {μ ν : ℝ} (h : ProkhorovSzynalD1 μ ν) :
    ‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
      (ν : ℂ) * deriv ω 0 ^ 3‖ ≤ |ν| := by
  rcases prokhorovSzynalD1_iff.mp h with ⟨hμ, hν⟩ | ⟨hμ, hν⟩
  · have hν_nonpos : ν ≤ 0 := hν.trans (by nlinarith [abs_nonneg μ])
    rw [abs_of_nonpos hν_nonpos]
    exact hω.norm_prokhorovSzynal_le_neg_of_half_le hμ hν
  · have hν_nonneg : 0 ≤ ν := le_trans (by linarith only [hμ]) hν
    rw [abs_of_nonneg hν_nonneg]
    exact hω.norm_prokhorovSzynal_le_of_four_le hμ hν

end ProkhorovSzynalD1

/-! ### Attainment and threshold sharpness witnesses -/

section Witnesses

private lemma pow_three_coeff_props :
    IsSchwarzMap (fun z : ℂ ↦ z ^ 3) ∧
      deriv (fun z : ℂ ↦ z ^ 3) 0 = 0 ∧
      iteratedDeriv 2 (fun z : ℂ ↦ z ^ 3) 0 = 0 ∧
      iteratedDeriv 3 (fun z : ℂ ↦ z ^ 3) 0 = 6 := by
  let ω : ℂ → ℂ := fun z ↦ z ^ 3
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr
    ⟨(differentiable_pow 3).differentiableOn, fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz (by decide), by simp [ω]⟩
  have hd1 : deriv ω = fun z ↦ 3 * z ^ 2 := funext fun z ↦ by
    rw [(hasDerivAt_pow 3 z).deriv]; norm_num
  have hd2 : deriv (deriv ω) = fun z ↦ 6 * z := funext fun z ↦ by
    rw [hd1]
    have h : HasDerivAt (fun w : ℂ ↦ 3 * w ^ 2) (3 * ((2 : ℕ) * z ^ (2 - 1))) z :=
      (hasDerivAt_pow 2 z).const_mul 3
    rw [h.deriv]; norm_num; ring
  exact ⟨hω, by rw [hd1]; norm_num, by rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]; norm_num,
    by rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2]; simp⟩

/-- Attainment witness for `Complex.IsSchwarzMap.norm_prokhorovSzynal_le_abs`: the identity map
`id` (a Schwarz map via `Complex.isSchwarzMap_id`) satisfies
`‖iteratedDeriv 3 id 0 / 6 + (μ : ℂ) * deriv id 0 * (iteratedDeriv 2 id 0 / 2) +`
`(ν : ℂ) * deriv id 0 ^ 3‖ = |ν|` for all `μ, ν : ℝ`. -/
theorem norm_prokhorovSzynal_id (μ ν : ℝ) :
    ‖iteratedDeriv 3 (id : ℂ → ℂ) 0 / 6 +
      (μ : ℂ) * deriv (id : ℂ → ℂ) 0 * (iteratedDeriv 2 (id : ℂ → ℂ) 0 / 2) +
      (ν : ℂ) * deriv (id : ℂ → ℂ) 0 ^ 3‖ = |ν| := by
  have h1 : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  have h2 : iteratedDeriv 2 (id : ℂ → ℂ) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_const]
  have h3 : iteratedDeriv 3 (id : ℂ → ℂ) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1]
    simp
  rw [h2, h3, deriv_id]
  simp

/-- Negative membership witness for `Complex.ProkhorovSzynalD1`: the point `(1, -1 / 2)` lies
outside the $D_1$ region. -/
theorem not_prokhorovSzynalD1_one_neg_half : ¬ ProkhorovSzynalD1 1 (-1 / 2) := by
  rw [prokhorovSzynalD1_iff]
  norm_num

/-- Threshold sharpness witness outside `Complex.ProkhorovSzynalD1`: at `μ = 1` and `ν = -1 / 2`
(where `1 / 2 ≤ |μ|` yet `-(2 / 3) * (|μ| + 1) < ν` and `|μ| < 4`), `ω(z) = z ^ 3` belongs to
`Complex.IsSchwarzMap` and violates the `|ν|` bound with value `1 > |(-1 / 2 : ℝ)|`. -/
theorem exists_isSchwarzMap_prokhorovSzynal_gt_abs_of_neg_gt_threshold :
    ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧
      |(-1 / 2 : ℝ)| <
        ‖iteratedDeriv 3 ω 0 / 6 + (1 : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
          ((-1 / 2 : ℝ) : ℂ) * deriv ω 0 ^ 3‖ := by
  obtain ⟨hω, hc1, hc2, hc3⟩ := pow_three_coeff_props
  refine ⟨fun z : ℂ ↦ z ^ 3, hω, ?_⟩
  rw [hc1, hc2, hc3]
  norm_num

end Witnesses

end Complex
