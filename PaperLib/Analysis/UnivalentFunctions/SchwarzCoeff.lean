module

public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Second- and Third-Order Taylor Coefficient Bounds for the Schwarz Class

Develops second- and third-order Taylor coefficient theory for the Schwarz class $\Omega$
(`Complex.IsSchwarzMap`) on `Metric.ball (0 : ℂ) 1`: closed-disc boundary upgrading via the maximum
modulus principle, rotational/radial scaling and negation invariances up to order three, the sharp
second-coefficient inequality `‖c₂‖ ≤ 1 - ‖c₁‖ ^ 2`, the third-order Schur reduction for
`‖c₁‖ < 1`, and **Prokhorov–Szynal's cubic coefficient inequality** (D. V. Prokhorov and
J. Szynal, *Inverse coefficients for $(\alpha, \beta)$-convex functions*, Ann. Univ. Mariae
Curie-Sklodowska Sect. A 35 (1981), 125–143 (1984), Lemma 2, p. 128) together with equality and
threshold-sharpness witnesses.

## Main declarations

- `Complex.isSchwarzMap_of_mapsTo_closedBall`: closed-disc maximum-modulus membership criterion for
  `Complex.IsSchwarzMap`.
- `Complex.IsSchwarzMap.comp_mul`, `Complex.IsSchwarzMap.deriv_comp_mul_zero`,
  `Complex.IsSchwarzMap.iteratedDeriv_two_comp_mul_zero_div_two`,
  `Complex.IsSchwarzMap.iteratedDeriv_three_comp_mul_zero_div_six`, `Complex.IsSchwarzMap.neg`:
  scaling, rotation, and negation invariances of $\Omega$ and their Taylor coefficients up to
  order three.
- `Complex.IsSchwarzMap.norm_coeff_two_le`: sharp second-coefficient inequality
  `‖iteratedDeriv 2 ω 0 / 2‖ ≤ 1 - ‖deriv ω 0‖ ^ 2`.
- `Complex.IsSchwarzMap.exists_schur_coeff_two_three_repr`: third-order Schur parameterization of
  `(c₂, c₃)` for Schwarz maps with `‖deriv ω 0‖ < 1`.
- `Complex.IsSchwarzMap.norm_prokhorovSzynal_le`, `Complex.norm_prokhorovSzynal_le_of_norm_le_one`:
  Prokhorov–Szynal's cubic coefficient inequality `‖c₃ + μ c₁ c₂ + ν c₁³‖ ≤ ν` for `2 ≤ |μ| ≤ 4`
  and `(μ ^ 2 + 8) / 12 ≤ ν`.
- `Complex.norm_prokhorovSzynal_pow_three`,
  `Complex.exists_isSchwarzMap_prokhorovSzynal_gt_of_lt_threshold`: equality witness `ω(z) = z ^ 3`
  and threshold-violation witness `ω(z) = z * (z + 1 / 2) / (1 + z / 2)`.

## References

* Milutin Obradović, Nikola Tuneski, *On a conjecture for the fifth coefficients for the class
  ${\mathcal U}(\lambda)$*, arXiv:2011.08700 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Closed-disc criterion, scaling invariance, and negation invariance -/

section Invariance

/-- Any function complex differentiable on `Metric.ball (0 : ℂ) 1`, vanishing at `0`, and bounded
in norm by `1` on `Metric.ball (0 : ℂ) 1` belongs to `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_of_mapsTo_closedBall {ω : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ ω (Metric.ball 0 1)) (h0 : ω 0 = 0)
    (hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ ≤ 1) : IsSchwarzMap ω := by
  refine isSchwarzMap_iff.mpr ⟨hdiff, fun z hz ↦ ?_, h0⟩
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_ne (hle z hz) fun heq ↦ ?_
  have hismax : IsMaxOn (norm ∘ ω) (Metric.ball 0 1) z := fun w hw ↦ by
    change ‖ω w‖ ≤ ‖ω z‖
    rw [heq]
    exact hle w hw
  have hconst : EqOn ω (Function.const ℂ (ω z)) (Metric.ball 0 1) :=
    eq_const_of_exists_max hdiff hz hismax
  have hωz0 : ω z = 0 := (hconst (mem_ball_self one_pos)).symm.trans h0
  rw [hωz0, norm_zero] at heq
  exact one_ne_zero heq.symm

/-- The Schwarz class $\Omega$ is closed under precomposition with multiplication by `u : ℂ`
whenever `‖u‖ ≤ 1`. -/
theorem IsSchwarzMap.comp_mul {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    IsSchwarzMap (fun z ↦ ω (u * z)) := by
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    calc
      ‖u‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg z)
      _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  exact isSchwarzMap_iff.mpr
    ⟨hω.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id) hmaps,
      hω.mapsTo.comp hmaps, by simpa only [mul_zero] using hω.map_zero⟩

private lemma contDiffAt_zero_of_isSchwarzMap {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (n : WithTop ℕ∞) : ContDiffAt ℂ n ω 0 :=
  (hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt

private lemma deriv_const_mul_id (u : ℂ) : deriv (fun z : ℂ ↦ u * z) = fun _ ↦ u :=
  funext fun z ↦ by simp

/-- First Taylor coefficient at `0` of the rotated or scaled Schwarz map `z ↦ ω (u * z)`. -/
theorem IsSchwarzMap.deriv_comp_mul_zero {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) (u : ℂ) :
    deriv (fun z ↦ ω (u * z)) 0 = u * deriv ω 0 := by
  have hω_d : HasDerivAt ω (deriv ω 0) (u * 0) := by
    simpa only [mul_zero] using
      (hω.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hlin : HasDerivAt (fun z : ℂ ↦ u * z) u 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
  have hcomp : HasDerivAt (fun z ↦ ω (u * z)) (deriv ω 0 * u) 0 := hω_d.comp 0 hlin
  rw [hcomp.deriv, mul_comm]

/-- Second Taylor coefficient at `0` of the rotated or scaled Schwarz map `z ↦ ω (u * z)`. -/
theorem IsSchwarzMap.iteratedDeriv_two_comp_mul_zero_div_two {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (u : ℂ) :
    iteratedDeriv 2 (fun z ↦ ω (u * z)) 0 / 2 = u ^ 2 * (iteratedDeriv 2 ω 0 / 2) := by
  have hω_cd : ContDiffAt ℂ 2 ω (u * 0) := by
    simpa only [mul_zero] using contDiffAt_zero_of_isSchwarzMap hω 2
  have hlin_cd : ContDiffAt ℂ 2 (fun z : ℂ ↦ u * z) 0 := contDiffAt_const.mul contDiffAt_id
  have hcomp := iteratedDeriv_comp_two hω_cd hlin_cd
  have hlin1 : deriv (fun z : ℂ ↦ u * z) 0 = u := by rw [deriv_const_mul_id]
  have hlin2 : iteratedDeriv 2 (fun z ↦ u * z) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const_mul_id, deriv_const]
  rw [Function.comp_def, mul_zero, hlin1, hlin2] at hcomp
  rw [hcomp]
  ring

/-- Third Taylor coefficient at `0` of the rotated or scaled Schwarz map `z ↦ ω (u * z)`. -/
theorem IsSchwarzMap.iteratedDeriv_three_comp_mul_zero_div_six {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (u : ℂ) :
    iteratedDeriv 3 (fun z ↦ ω (u * z)) 0 / 6 = u ^ 3 * (iteratedDeriv 3 ω 0 / 6) := by
  have hω_cd : ContDiffAt ℂ 3 ω (u * 0) := by
    simpa only [mul_zero] using contDiffAt_zero_of_isSchwarzMap hω 3
  have hlin_cd : ContDiffAt ℂ 3 (fun z : ℂ ↦ u * z) 0 := contDiffAt_const.mul contDiffAt_id
  have hcomp := iteratedDeriv_comp_three hω_cd hlin_cd
  have hlin1 : deriv (fun z : ℂ ↦ u * z) 0 = u := by rw [deriv_const_mul_id]
  have hlin2 : iteratedDeriv 2 (fun z ↦ u * z) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const_mul_id, deriv_const]
  have hlin3 : iteratedDeriv 3 (fun z ↦ u * z) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, deriv_const_mul_id]
    simp
  rw [Function.comp_def, mul_zero, hlin1, hlin2, hlin3] at hcomp
  rw [hcomp]
  ring

/-- The Schwarz class $\Omega$ is closed under negation: if `IsSchwarzMap ω`, then
`IsSchwarzMap (fun z ↦ -ω z)`. -/
theorem IsSchwarzMap.neg {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) : IsSchwarzMap (fun z ↦ -ω z) :=
  isSchwarzMap_iff.mpr
    ⟨hω.differentiableOn.neg, fun z hz ↦ by
      simpa only [mem_ball_zero_iff, norm_neg] using mem_ball_zero_iff.mp (hω.mapsTo hz),
      by simp [hω.map_zero]⟩

end Invariance

/-! ### Second-coefficient bound and third-order Schur reduction -/

section SecondAndSchur

private lemma dslope_zero_props {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    DifferentiableOn ℂ (dslope ω 0) (Metric.ball 0 1) ∧
      dslope ω 0 0 = deriv ω 0 ∧
      iteratedDeriv 2 ω 0 / 2 = deriv (dslope ω 0) 0 ∧
      iteratedDeriv 3 ω 0 / 6 = iteratedDeriv 2 (dslope ω 0) 0 / 2 := by
  let ψ : ℂ → ℂ := dslope ω 0
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω.differentiableOn
  have hψ0 : ψ 0 = deriv ω 0 := dslope_same ω 0
  have hω_eq : ω = (fun z : ℂ ↦ z) * ψ := funext fun z ↦ by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
    exact h.symm
  have hψ_an : AnalyticAt ℂ ψ 0 := hψ_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hψ_cd : ∀ n : ℕ, ContDiffAt ℂ n ψ 0 := fun n ↦ hψ_an.contDiffAt
  have hid_cd : ∀ n : ℕ, ContDiffAt ℂ n (fun z : ℂ ↦ z) 0 := fun n ↦ contDiffAt_id
  have h2 := iteratedDeriv_mul (hid_cd 2) (hψ_cd 2)
  have h3 := iteratedDeriv_mul (hid_cd 3) (hψ_cd 3)
  rw [← hω_eq] at h2 h3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_fun_id_zero] at h2 h3
  norm_num at h2 h3
  refine ⟨hψ_diff, hψ0, by linear_combination h2 / 2, by linear_combination h3 / 6⟩

/-- **Second-coefficient bound on the Schwarz class $\Omega$.** Every `ω` in `Complex.IsSchwarzMap`
satisfies `‖iteratedDeriv 2 ω 0 / 2‖ ≤ 1 - ‖deriv ω 0‖ ^ 2`. -/
theorem IsSchwarzMap.norm_coeff_two_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ‖iteratedDeriv 2 ω 0 / 2‖ ≤ 1 - ‖deriv ω 0‖ ^ 2 := by
  obtain ⟨hψ_diff, hψ0, h2_eq, _⟩ := dslope_zero_props hω
  let ψ : ℂ → ℂ := dslope ω 0
  rw [h2_eq, ← hψ0]
  by_cases hmax : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ‖ψ z₀‖ = 1
  · obtain ⟨z₀, hz₀, hnorm⟩ := hmax
    have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) z₀ := fun z hz ↦ by
      change ‖ψ z‖ ≤ ‖ψ z₀‖
      rw [hnorm]
      exact hω.norm_dslope_le_one hz
    have hconst : EqOn ψ (Function.const ℂ (ψ z₀)) (Metric.ball 0 1) :=
      eq_const_of_exists_max hψ_diff hz₀ hismax
    have hd0 : deriv ψ 0 = 0 := by
      rw [(hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
      exact deriv_const 0 (ψ z₀)
    have hψ0_le : ‖ψ 0‖ ≤ 1 := hω.norm_dslope_le_one (mem_ball_self one_pos)
    rw [hd0, norm_zero]
    nlinarith [norm_nonneg (ψ 0)]
  · push Not at hmax
    have hmaps : MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦
      mem_ball_zero_iff.mpr (lt_of_le_of_ne (hω.norm_dslope_le_one hz) (hmax z hz))
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hψ_diff hmaps (mem_ball_self one_pos)
    have hψ0_lt : ‖ψ 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))
    have hpos : 0 < 1 - ‖ψ 0‖ ^ 2 := by nlinarith [norm_nonneg (ψ 0)]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      div_one] at hsp
    exact (div_le_one hpos).mp hsp

/-- **Third-order Schur reduction for the Schwarz class $\Omega$.** Any Schwarz map `ω` with
`‖deriv ω 0‖ < 1` admits a Schwarz map `g` (`c₁ := deriv ω 0`, `d₁ := deriv g 0`,
`d₂ := iteratedDeriv 2 g 0 / 2`) satisfying `‖d₁‖ ≤ 1`, `‖d₂‖ ≤ 1 - ‖d₁‖ ^ 2`,
`iteratedDeriv 2 ω 0 / 2 = (1 - ((‖c₁‖ ^ 2 : ℝ) : ℂ)) * d₁`, and
`iteratedDeriv 3 ω 0 / 6 = (1 - ((‖c₁‖ ^ 2 : ℝ) : ℂ)) * d₂ -`
`starRingEnd ℂ c₁ * (1 - ((‖c₁‖ ^ 2 : ℝ) : ℂ)) * d₁ ^ 2`. -/
theorem IsSchwarzMap.exists_schur_coeff_two_three_repr {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (hlt : ‖deriv ω 0‖ < 1) :
    ∃ g : ℂ → ℂ, IsSchwarzMap g ∧ ‖deriv g 0‖ ≤ 1 ∧
      ‖iteratedDeriv 2 g 0 / 2‖ ≤ 1 - ‖deriv g 0‖ ^ 2 ∧
      iteratedDeriv 2 ω 0 / 2 = (1 - ((‖deriv ω 0‖ ^ 2 : ℝ) : ℂ)) * deriv g 0 ∧
      iteratedDeriv 3 ω 0 / 6 =
        (1 - ((‖deriv ω 0‖ ^ 2 : ℝ) : ℂ)) * (iteratedDeriv 2 g 0 / 2) -
          starRingEnd ℂ (deriv ω 0) * (1 - ((‖deriv ω 0‖ ^ 2 : ℝ) : ℂ)) * deriv g 0 ^ 2 := by
  obtain ⟨hψ_diff, hψ0, hc₂, hc₃⟩ := dslope_zero_props hω
  let ψ : ℂ → ℂ := dslope ω 0
  let c₁ : ℂ := deriv ω 0
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_maps : MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hω.norm_dslope_le_one hz) fun hmax ↦ ?_
    have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) z := fun w hw ↦ by
      change ‖ψ w‖ ≤ ‖ψ z‖
      rw [hmax]
      exact hω.norm_dslope_le_one hw
    have hconst : EqOn ψ (Function.const ℂ (ψ z)) (Metric.ball 0 1) :=
      eq_const_of_exists_max hψ_diff hz hismax
    have hnorm0 : ‖ψ 0‖ = 1 := by rw [hconst h0]; exact hmax
    rw [show ψ 0 = c₁ from hψ0] at hnorm0
    linarith
  let M : ℂ → ℂ := fun w ↦ (w - c₁) / (1 - starRingEnd ℂ c₁ * w)
  let g : ℂ → ℂ := M ∘ ψ
  have hg : IsSchwarzMap g := isSchwarzMap_iff.mpr
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hlt).comp hψ_diff hψ_maps,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hlt).comp hψ_maps, by
        simp [g, M, ψ, c₁]⟩
  have hd₁_le : ‖deriv g 0‖ ≤ 1 := by
    simpa [dslope_same] using hg.norm_dslope_le_one h0
  have hd₂_le : ‖iteratedDeriv 2 g 0 / 2‖ ≤ 1 - ‖deriv g 0‖ ^ 2 := hg.norm_coeff_two_le
  let D : ℂ → ℂ := fun z ↦ 1 - starRingEnd ℂ c₁ * ψ z
  have hev : D * g =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ψ z - c₁ := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hden : 1 - starRingEnd ℂ c₁ * ψ z ≠ 0 := by
      have hlt_prod : ‖starRingEnd ℂ c₁ * ψ z‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        have hψz : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
        nlinarith [norm_nonneg c₁, norm_nonneg (ψ z)]
      intro h0_den
      have h1 : starRingEnd ℂ c₁ * ψ z = 1 := by linear_combination -h0_den
      have hnorm : ‖starRingEnd ℂ c₁ * ψ z‖ = 1 := by rw [h1, norm_one]
      linarith
    dsimp only [Pi.mul_apply, D, g, M, Function.comp_apply]
    exact mul_div_cancel₀ _ hden
  have hψ_an : AnalyticAt ℂ ψ 0 := hψ_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hg_an : AnalyticAt ℂ g 0 := hg.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have hD_an : AnalyticAt ℂ D 0 :=
    analyticAt_const.sub (analyticAt_const.mul hψ_an)
  have hg_cd : ∀ n : ℕ, ContDiffAt ℂ n g 0 := fun n ↦ hg_an.contDiffAt
  have hD_cd : ∀ n : ℕ, ContDiffAt ℂ n D 0 := fun n ↦ hD_an.contDiffAt
  have hD0 : D 0 = 1 - ((‖c₁‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [D]
    rw [show ψ 0 = c₁ from hψ0, conj_mul', ofReal_pow]
  have hD1 : deriv D 0 = -(starRingEnd ℂ c₁ * deriv ψ 0) := by
    have hdψ : HasDerivAt ψ (deriv ψ 0) 0 := hψ_an.differentiableAt.hasDerivAt
    have hdD : HasDerivAt D (-(starRingEnd ℂ c₁ * deriv ψ 0)) 0 := by
      simpa using (hdψ.const_mul (starRingEnd ℂ c₁)).const_sub 1
    exact hdD.deriv
  have h1 := hev.deriv_eq
  have hm1 := iteratedDeriv_mul (hD_cd 1) (hg_cd 1)
  simp only [iteratedDeriv_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add] at hm1
  norm_num at hm1
  rw [h1, deriv_sub_const] at hm1
  have h_c2 : iteratedDeriv 2 ω 0 / 2 = (1 - ((‖c₁‖ ^ 2 : ℝ) : ℂ)) * deriv g 0 := by
    rw [hc₂, show deriv (dslope ω 0) 0 = deriv ψ 0 from rfl, hm1, hg.map_zero, hD0]
    ring
  have h2 := hev.iteratedDeriv_eq 2
  have hm2 := iteratedDeriv_mul (hD_cd 2) (hg_cd 2)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hm2
  norm_num at hm2
  rw [h2] at hm2
  have hR2 : iteratedDeriv 2 (fun z ↦ ψ z - c₁) 0 = iteratedDeriv 2 ψ 0 := by
    rw [iteratedDeriv_fun_sub hψ_an.contDiffAt contDiffAt_const]
    simp [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [hR2] at hm2
  have h_c3 : iteratedDeriv 3 ω 0 / 6 =
      (1 - ((‖c₁‖ ^ 2 : ℝ) : ℂ)) * (iteratedDeriv 2 g 0 / 2) -
        starRingEnd ℂ c₁ * (1 - ((‖c₁‖ ^ 2 : ℝ) : ℂ)) * deriv g 0 ^ 2 := by
    rw [hc₃, show iteratedDeriv 2 (dslope ω 0) 0 = iteratedDeriv 2 ψ 0 from rfl, hm2,
      hg.map_zero, hD0, hD1, ← hc₂, h_c2]
    ring
  exact ⟨g, hg, hd₁_le, hd₂_le, h_c2, h_c3⟩

end SecondAndSchur

/-! ### Prokhorov–Szynal's cubic coefficient inequality -/

section ProkhorovSzynal

private lemma prokhorovSzynal_poly_identity {x y t a w : ℝ} (ha : a ^ 2 = 4 + 12 * w) :
    4 * (1 + w) *
        ((1 + w - (1 - t) * (1 - (x ^ 2 + y ^ 2))) ^ 2 -
          t * (((1 - t) * (a * x - x ^ 2 + y ^ 2) + (1 + w) * t) ^ 2 +
            (1 - t) ^ 2 * (a * y - 2 * x * y) ^ 2)) =
      (1 - t) * (4 * (1 + w) * t * x + a * ((1 - t) * (x ^ 2 + y ^ 2) - (1 + w) * t)) ^ 2 +
        (1 - (x ^ 2 + y ^ 2)) *
          (8 * w * (1 - t) ^ 2 * t + 4 * w ^ 2 * (1 - t) ^ 2 * (5 - 4 * (1 - t)) +
            4 * w ^ 3 * (1 - t) ^ 2 * (3 - 2 * (1 - t))) +
        (x ^ 2 + y ^ 2) *
          (12 * w ^ 2 * (1 - t) ^ 2 + 4 * w ^ 3 * (1 - t) ^ 2 * (3 - 2 * (1 - t))) +
        8 * w * (1 - t) ^ 3 * (x ^ 2 + y ^ 2) * (1 - (x ^ 2 + y ^ 2)) := by
  linear_combination -(1 - t) * ((1 - t) * (x ^ 2 + y ^ 2) + (1 + w) * t) ^ 2 * ha

private lemma prokhorovSzynal_real_bound {r a x y : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha : 2 ≤ a) (ha4 : a ≤ 4) (hxy : x ^ 2 + y ^ 2 ≤ 1) :
    (1 - r ^ 2) * (1 - (x ^ 2 + y ^ 2)) +
      r * √(((1 - r ^ 2) * (a * x - x ^ 2 + y ^ 2) + (a ^ 2 + 8) / 12 * r ^ 2) ^ 2 +
        (1 - r ^ 2) ^ 2 * (a * y - 2 * x * y) ^ 2) ≤ (a ^ 2 + 8) / 12 := by
  set s : ℝ := x ^ 2 + y ^ 2
  set t : ℝ := r ^ 2
  set u : ℝ := 1 - t
  set w : ℝ := (a ^ 2 - 4) / 12
  have ha_eq : a ^ 2 = 4 + 12 * w := by dsimp [w]; ring
  have hν₀_eq : (a ^ 2 + 8) / 12 = 1 + w := by dsimp [w]; ring
  set S : ℝ := 1 + w - u * (1 - s)
  set R2 : ℝ :=
    t * (((1 - t) * (a * x - x ^ 2 + y ^ 2) + (1 + w) * t) ^ 2 +
      (1 - t) ^ 2 * (a * y - 2 * x * y) ^ 2)
  have hs0 : 0 ≤ s := add_nonneg (sq_nonneg x) (sq_nonneg y)
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hxy
  have ht0 : 0 ≤ t := sq_nonneg r
  have ht1 : t < 1 := by
    have : r ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith only [hr0]) hr1
    linarith only [this]
  have hu0 : 0 ≤ u := sub_nonneg.mpr ht1.le
  have hu1 : u ≤ 1 := by dsimp [u]; linarith only [ht0]
  have h5u : 0 ≤ 5 - 4 * u := by linarith only [hu1]
  have h3u : 0 ≤ 3 - 2 * u := by linarith only [hu1]
  have hw0 : 0 ≤ w := by
    have ha2 : 4 ≤ a ^ 2 := by nlinarith only [ha]
    dsimp [w]; linarith only [ha2]
  have hw1 : w ≤ 1 := by
    have ha4_sq : a ^ 2 ≤ 16 := by nlinarith only [ha, ha4]
    dsimp [w]; linarith only [ha4_sq]
  have hw32 : w ^ 3 ≤ w ^ 2 := by nlinarith only [hw0, hw1]
  have hν₀_pos : 0 < 4 * (1 + w) := by linarith only [hw0]
  have hS0 : 0 ≤ S := by
    have hprod : u * (1 - s) ≤ 1 * 1 := mul_le_mul hu1 (by linarith only [hs0]) hs1 zero_le_one
    dsimp [S]; linarith only [hw0, hprod]
  have hid := prokhorovSzynal_poly_identity (x := x) (y := y) (t := t) ha_eq
  have hrhs_nonneg : 0 ≤ 4 * (1 + w) * (S ^ 2 - R2) := by
    change 0 ≤ 4 * (1 + w) *
      ((1 + w - (1 - t) * (1 - (x ^ 2 + y ^ 2))) ^ 2 -
        t * (((1 - t) * (a * x - x ^ 2 + y ^ 2) + (1 + w) * t) ^ 2 +
          (1 - t) ^ 2 * (a * y - 2 * x * y) ^ 2))
    rw [hid]
    have h1 : 0 ≤ 1 - t := hu0
    have h2 : 0 ≤ 1 - (x ^ 2 + y ^ 2) := hs1
    have h3 : 0 ≤ x ^ 2 + y ^ 2 := hs0
    have h4 : 0 ≤ 5 - 4 * (1 - t) := h5u
    have h5 : 0 ≤ 3 - 2 * (1 - t) := h3u
    have hlo : 0 ≤
        (1 - t) * (4 * (1 + w) * t * x + a * ((1 - t) * (x ^ 2 + y ^ 2) - (1 + w) * t)) ^ 2 +
          (1 - (x ^ 2 + y ^ 2)) *
            (8 * w * (1 - t) ^ 2 * t + 4 * w ^ 2 * (1 - t) ^ 2 * (5 - 4 * (1 - t)) +
              4 * w ^ 3 * (1 - t) ^ 2 * (3 - 2 * (1 - t))) +
          (x ^ 2 + y ^ 2) *
            (12 * w ^ 3 * (1 - t) ^ 2 + 4 * w ^ 3 * (1 - t) ^ 2 * (3 - 2 * (1 - t))) +
          8 * w * (1 - t) ^ 3 * (x ^ 2 + y ^ 2) * (1 - (x ^ 2 + y ^ 2)) := by
      positivity
    have hstep : 12 * w ^ 3 * (1 - t) ^ 2 ≤ 12 * w ^ 2 * (1 - t) ^ 2 := by
      gcongr
    have hmono :
        (1 - t) * (4 * (1 + w) * t * x + a * ((1 - t) * (x ^ 2 + y ^ 2) - (1 + w) * t)) ^ 2 +
          (1 - (x ^ 2 + y ^ 2)) *
            (8 * w * (1 - t) ^ 2 * t + 4 * w ^ 2 * (1 - t) ^ 2 * (5 - 4 * (1 - t)) +
              4 * w ^ 3 * (1 - t) ^ 2 * (3 - 2 * (1 - t))) +
          (x ^ 2 + y ^ 2) *
            (12 * w ^ 3 * (1 - t) ^ 2 + 4 * w ^ 3 * (1 - t) ^ 2 * (3 - 2 * (1 - t))) +
          8 * w * (1 - t) ^ 3 * (x ^ 2 + y ^ 2) * (1 - (x ^ 2 + y ^ 2)) ≤
        (1 - t) * (4 * (1 + w) * t * x + a * ((1 - t) * (x ^ 2 + y ^ 2) - (1 + w) * t)) ^ 2 +
          (1 - (x ^ 2 + y ^ 2)) *
            (8 * w * (1 - t) ^ 2 * t + 4 * w ^ 2 * (1 - t) ^ 2 * (5 - 4 * (1 - t)) +
              4 * w ^ 3 * (1 - t) ^ 2 * (3 - 2 * (1 - t))) +
          (x ^ 2 + y ^ 2) *
            (12 * w ^ 2 * (1 - t) ^ 2 + 4 * w ^ 3 * (1 - t) ^ 2 * (3 - 2 * (1 - t))) +
          8 * w * (1 - t) ^ 3 * (x ^ 2 + y ^ 2) * (1 - (x ^ 2 + y ^ 2)) := by
      gcongr
    exact hlo.trans hmono
  have hR2_le : R2 ≤ S ^ 2 := by
    have hdiff : 0 ≤ S ^ 2 - R2 := nonneg_of_mul_nonneg_right hrhs_nonneg hν₀_pos
    linarith only [hdiff]
  have hsqrt_eq :
      r * √(((1 - t) * (a * x - x ^ 2 + y ^ 2) + (1 + w) * t) ^ 2 +
        (1 - t) ^ 2 * (a * y - 2 * x * y) ^ 2) = √R2 := by
    rw [← Real.sqrt_sq hr0, ← Real.sqrt_mul (sq_nonneg r)]
  have hsqrt_le : √R2 ≤ S := Real.sqrt_le_iff.mpr ⟨hS0, by simpa only [sq] using hR2_le⟩
  rw [hν₀_eq]
  change u * (1 - s) + r * √(((1 - t) * (a * x - x ^ 2 + y ^ 2) + (1 + w) * t) ^ 2 +
    (1 - t) ^ 2 * (a * y - 2 * x * y) ^ 2) ≤ 1 + w
  rw [hsqrt_eq]
  dsimp [S] at hsqrt_le
  linarith only [hsqrt_le]

private lemma norm_prokhorovSzynal_threshold_of_nonneg {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    {a : ℝ} (ha2 : 2 ≤ a) (ha4 : a ≤ 4) :
    ‖iteratedDeriv 3 ω 0 / 6 + (a : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
      (((a ^ 2 + 8) / 12 : ℝ) : ℂ) * deriv ω 0 ^ 3‖ ≤ (a ^ 2 + 8) / 12 := by
  set ν₀ : ℝ := (a ^ 2 + 8) / 12
  have hν₀_nonneg : 0 ≤ ν₀ := by dsimp [ν₀]; nlinarith only [sq_nonneg a]
  set c₁ : ℂ := deriv ω 0
  have hc₁_le : ‖c₁‖ ≤ 1 := by
    simpa [c₁, dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos)
  rcases hc₁_le.eq_or_lt with hc₁_eq | hc₁_lt
  · obtain ⟨hψ_diff, hψ0, _, _⟩ := dslope_zero_props hω
    have hismax : IsMaxOn (norm ∘ dslope ω 0) (Metric.ball 0 1) 0 := fun z hz ↦ by
      change ‖dslope ω 0 z‖ ≤ ‖dslope ω 0 0‖
      rw [hψ0, hc₁_eq]
      exact hω.norm_dslope_le_one hz
    have hconst : EqOn (dslope ω 0) (Function.const ℂ (dslope ω 0 0)) (Metric.ball 0 1) :=
      eq_const_of_exists_max hψ_diff (mem_ball_self one_pos) hismax
    have hω_eq : EqOn ω (fun z ↦ c₁ * z) (Metric.ball 0 1) := fun z hz ↦ by
      have h := sub_smul_dslope ω 0 z
      rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
      rw [← h, hconst hz, Function.const_apply, hψ0, mul_comm]
    have hev : ω =ᶠ[𝓝 (0 : ℂ)] fun z ↦ c₁ * z :=
      hω_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hc₂ : iteratedDeriv 2 ω 0 = 0 := by
      rw [hev.iteratedDeriv_eq 2, iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
      simp
    have hc₃ : iteratedDeriv 3 ω 0 = 0 := by
      rw [hev.iteratedDeriv_eq 3, iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
      simp
    rw [hc₂, hc₃]
    simp only [zero_div, mul_zero, add_zero, zero_add, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hν₀_nonneg, norm_pow, hc₁_eq, one_pow, mul_one, le_refl]
  · set r : ℝ := ‖c₁‖
    have hr0 : 0 ≤ r := norm_nonneg c₁
    let α : ℂ := if c₁ = 0 then 1 else (r : ℂ) / c₁
    have hα_norm : ‖α‖ = 1 := by
      by_cases hc0 : c₁ = 0
      · simp [α, hc0]
      · simp only [α, hc0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0]
        exact div_self (norm_ne_zero_iff.mpr hc0)
    have hα_mul : α * c₁ = (r : ℂ) := by
      by_cases hc0 : c₁ = 0
      · simp [α, hc0, r]
      · simp [α, hc0, div_mul_cancel₀ _ hc0]
    let ω₁ : ℂ → ℂ := fun z ↦ ω (α * z)
    have hω₁ : IsSchwarzMap ω₁ := hω.comp_mul hα_norm.le
    have hrew :
        iteratedDeriv 3 ω₁ 0 / 6 + (a : ℂ) * deriv ω₁ 0 * (iteratedDeriv 2 ω₁ 0 / 2) +
          (ν₀ : ℂ) * deriv ω₁ 0 ^ 3 =
        α ^ 3 * (iteratedDeriv 3 ω 0 / 6 + (a : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
          (ν₀ : ℂ) * deriv ω 0 ^ 3) := by
      rw [hω.deriv_comp_mul_zero α, hω.iteratedDeriv_two_comp_mul_zero_div_two α,
        hω.iteratedDeriv_three_comp_mul_zero_div_six α]
      ring
    have hnorm_eq :
        ‖iteratedDeriv 3 ω₁ 0 / 6 + (a : ℂ) * deriv ω₁ 0 * (iteratedDeriv 2 ω₁ 0 / 2) +
          (ν₀ : ℂ) * deriv ω₁ 0 ^ 3‖ =
        ‖iteratedDeriv 3 ω 0 / 6 + (a : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
          (ν₀ : ℂ) * deriv ω 0 ^ 3‖ := by
      rw [hrew, norm_mul, norm_pow, hα_norm, one_pow, one_mul]
    rw [← hnorm_eq]
    have hω₁_d : deriv ω₁ 0 = (r : ℂ) := by
      rw [hω.deriv_comp_mul_zero α]
      exact hα_mul
    have hω₁_lt : ‖deriv ω₁ 0‖ < 1 := by
      rw [hω₁_d, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact hc₁_lt
    obtain ⟨g, _, hd₁_le, hd₂_le, h2_rep, h3_rep⟩ := hω₁.exists_schur_coeff_two_three_repr hω₁_lt
    set d₁ : ℂ := deriv g 0
    set d₂ : ℂ := iteratedDeriv 2 g 0 / 2
    rw [hω₁_d, Complex.norm_real, Real.norm_of_nonneg hr0] at h2_rep h3_rep
    simp only [conj_ofReal, ofReal_pow] at h2_rep h3_rep
    let Z : ℂ := (1 - (r : ℂ) ^ 2) * ((a : ℂ) * d₁ - d₁ ^ 2) + (ν₀ : ℂ) * (r : ℂ) ^ 2
    have hsplit :
        iteratedDeriv 3 ω₁ 0 / 6 + (a : ℂ) * deriv ω₁ 0 * (iteratedDeriv 2 ω₁ 0 / 2) +
          (ν₀ : ℂ) * deriv ω₁ 0 ^ 3 =
        (1 - (r : ℂ) ^ 2) * d₂ + (r : ℂ) * Z := by
      rw [hω₁_d, h2_rep, h3_rep]
      dsimp only [Z]
      ring
    have h1r_nonneg : 0 ≤ 1 - r ^ 2 := by nlinarith
    have htri :
        ‖(1 - (r : ℂ) ^ 2) * d₂ + (r : ℂ) * Z‖ ≤ (1 - r ^ 2) * (1 - ‖d₁‖ ^ 2) + r * ‖Z‖ := by
      calc
        ‖(1 - (r : ℂ) ^ 2) * d₂ + (r : ℂ) * Z‖
            ≤ ‖(1 - (r : ℂ) ^ 2) * d₂‖ + ‖(r : ℂ) * Z‖ := norm_add_le _ _
        _ = (1 - r ^ 2) * ‖d₂‖ + r * ‖Z‖ := by
            rw [norm_mul, norm_mul, show (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) by
                push_cast; ring,
              Complex.norm_real, Real.norm_of_nonneg h1r_nonneg,
              Complex.norm_real, Real.norm_of_nonneg hr0]
        _ ≤ (1 - r ^ 2) * (1 - ‖d₁‖ ^ 2) + r * ‖Z‖ := by
            gcongr
    have hZ_norm :
        ‖Z‖ = √(((1 - r ^ 2) * (a * d₁.re - d₁.re ^ 2 + d₁.im ^ 2) + ν₀ * r ^ 2) ^ 2 +
          (1 - r ^ 2) ^ 2 * (a * d₁.im - 2 * d₁.re * d₁.im) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg Z), ← normSq_eq_norm_sq, normSq_apply]
      congr 1
      have hre : Z.re = (1 - r ^ 2) * (a * d₁.re - d₁.re ^ 2 + d₁.im ^ 2) + ν₀ * r ^ 2 := by
        dsimp only [Z]
        simp only [add_re, mul_re, sub_re, one_re, one_im, sub_zero, ofReal_re, ofReal_im,
          sq, mul_im, zero_mul, add_zero, sub_im, zero_sub]
        ring
      have him : Z.im = (1 - r ^ 2) * (a * d₁.im - 2 * d₁.re * d₁.im) := by
        dsimp only [Z]
        simp only [add_im, mul_im, sub_re, one_re, ofReal_re, ofReal_im, mul_re, zero_mul,
          sub_im, one_im, sub_zero, add_zero, sq]
        ring
      rw [hre, him]
      ring
    have hd₁_sq : ‖d₁‖ ^ 2 = d₁.re ^ 2 + d₁.im ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; ring
    have hd₁_xy : d₁.re ^ 2 + d₁.im ^ 2 ≤ 1 := by
      rw [← hd₁_sq]; nlinarith [norm_nonneg d₁]
    rw [hsplit]
    calc
      ‖(1 - (r : ℂ) ^ 2) * d₂ + (r : ℂ) * Z‖
          ≤ (1 - r ^ 2) * (1 - ‖d₁‖ ^ 2) + r * ‖Z‖ := htri
      _ = (1 - r ^ 2) * (1 - (d₁.re ^ 2 + d₁.im ^ 2)) +
            r * √(((1 - r ^ 2) * (a * d₁.re - d₁.re ^ 2 + d₁.im ^ 2) + ν₀ * r ^ 2) ^ 2 +
              (1 - r ^ 2) ^ 2 * (a * d₁.im - 2 * d₁.re * d₁.im) ^ 2) := by
            rw [hd₁_sq, hZ_norm]
      _ ≤ ν₀ := prokhorovSzynal_real_bound hr0 hc₁_lt ha2 ha4 hd₁_xy

/-- **Prokhorov–Szynal's cubic coefficient inequality on the Schwarz class $\Omega$.** For any
`ω` in `Complex.IsSchwarzMap` and `μ, ν : ℝ` satisfying `2 ≤ |μ|`, `|μ| ≤ 4`, and
`(μ ^ 2 + 8) / 12 ≤ ν`,
`‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +`
`(ν : ℂ) * deriv ω 0 ^ 3‖ ≤ ν`. -/
theorem IsSchwarzMap.norm_prokhorovSzynal_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {μ ν : ℝ}
    (hμ_ge : 2 ≤ |μ|) (hμ_le : |μ| ≤ 4) (hν : (μ ^ 2 + 8) / 12 ≤ ν) :
    ‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
      (ν : ℂ) * deriv ω 0 ^ 3‖ ≤ ν := by
  set ν₀ : ℝ := (μ ^ 2 + 8) / 12
  have hthreshold :
      ‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
        (ν₀ : ℂ) * deriv ω 0 ^ 3‖ ≤ ν₀ := by
    rcases le_or_gt 0 μ with hμ | hμ
    · exact norm_prokhorovSzynal_threshold_of_nonneg hω
        (by rwa [abs_of_nonneg hμ] at hμ_ge) (by rwa [abs_of_nonneg hμ] at hμ_le)
    · have hneg := norm_prokhorovSzynal_threshold_of_nonneg hω.neg
        (a := -μ) (by rwa [abs_of_neg hμ] at hμ_ge) (by rwa [abs_of_neg hμ] at hμ_le)
      have hν₀_eq : ((-μ) ^ 2 + 8) / 12 = ν₀ := by dsimp [ν₀]; ring
      have hd1 : deriv (fun z ↦ -ω z) 0 = -deriv ω 0 := deriv.neg
      have hd2 : iteratedDeriv 2 (fun z ↦ -ω z) 0 / 2 = -(iteratedDeriv 2 ω 0 / 2) := by
        rw [iteratedDeriv_fun_neg]; ring
      have hd3 : iteratedDeriv 3 (fun z ↦ -ω z) 0 / 6 = -(iteratedDeriv 3 ω 0 / 6) := by
        rw [iteratedDeriv_fun_neg]; ring
      rw [hd1, hd2, hd3, hν₀_eq] at hneg
      have hneg_eq :
          -(iteratedDeriv 3 ω 0 / 6) + ((-μ : ℝ) : ℂ) * -deriv ω 0 * -(iteratedDeriv 2 ω 0 / 2) +
            (ν₀ : ℂ) * (-deriv ω 0) ^ 3 =
          -(iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
            (ν₀ : ℂ) * deriv ω 0 ^ 3) := by
        push_cast; ring
      rwa [hneg_eq, norm_neg] at hneg
  have hc₁_le : ‖deriv ω 0‖ ≤ 1 := by
    simpa [dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos)
  have hc₁_pow : ‖deriv ω 0 ^ 3‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hc₁_le
  have hdiff_nn : 0 ≤ ν - ν₀ := sub_nonneg.mpr hν
  have hdecomp :
      iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
        (ν : ℂ) * deriv ω 0 ^ 3 =
      (iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
        (ν₀ : ℂ) * deriv ω 0 ^ 3) + ((ν - ν₀ : ℝ) : ℂ) * deriv ω 0 ^ 3 := by
    push_cast; ring
  calc
    ‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
        (ν : ℂ) * deriv ω 0 ^ 3‖
        ≤ ‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
            (ν₀ : ℂ) * deriv ω 0 ^ 3‖ + ‖((ν - ν₀ : ℝ) : ℂ) * deriv ω 0 ^ 3‖ := by
          rw [hdecomp]; exact norm_add_le _ _
    _ ≤ ν₀ + (ν - ν₀) * 1 := by
          gcongr
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_left hc₁_pow hdiff_nn
    _ = ν := by ring

/-- **Prokhorov–Szynal's cubic coefficient inequality (closed-disc hypothesis).** For any function
`ω` complex differentiable on `Metric.ball (0 : ℂ) 1` with `ω 0 = 0` and `‖ω z‖ ≤ 1` on
`Metric.ball (0 : ℂ) 1`, and `μ, ν : ℝ` satisfying `2 ≤ |μ|`, `|μ| ≤ 4`, and
`(μ ^ 2 + 8) / 12 ≤ ν`,
`‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +`
`(ν : ℂ) * deriv ω 0 ^ 3‖ ≤ ν`. -/
theorem norm_prokhorovSzynal_le_of_norm_le_one {ω : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ ω (Metric.ball 0 1)) (h0 : ω 0 = 0)
    (hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ ≤ 1) {μ ν : ℝ} (hμ_ge : 2 ≤ |μ|)
    (hμ_le : |μ| ≤ 4) (hν : (μ ^ 2 + 8) / 12 ≤ ν) :
    ‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
      (ν : ℂ) * deriv ω 0 ^ 3‖ ≤ ν :=
  (isSchwarzMap_of_mapsTo_closedBall hdiff h0 hle).norm_prokhorovSzynal_le hμ_ge hμ_le hν

end ProkhorovSzynal

/-! ### Domain-authentic witnesses and threshold sharpness -/

section Witnesses

/-- Equality witness for `Complex.IsSchwarzMap.norm_prokhorovSzynal_le`: `ω(z) = z ^ 3` belongs
to `Complex.IsSchwarzMap` and attains equality `= 1` at `μ = 2, ν = 1`. -/
theorem norm_prokhorovSzynal_pow_three :
    IsSchwarzMap (fun z : ℂ ↦ z ^ 3) ∧
      ‖iteratedDeriv 3 (fun z : ℂ ↦ z ^ 3) 0 / 6 +
        (2 : ℂ) * deriv (fun z : ℂ ↦ z ^ 3) 0 *
          (iteratedDeriv 2 (fun z : ℂ ↦ z ^ 3) 0 / 2) +
        (1 : ℂ) * deriv (fun z : ℂ ↦ z ^ 3) 0 ^ 3‖ = 1 := by
  let ω : ℂ → ℂ := fun z ↦ z ^ 3
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr
    ⟨(differentiable_pow 3).differentiableOn, fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz (by decide), by simp [ω]⟩
  have hd1 : deriv ω = fun z ↦ 3 * z ^ 2 := funext fun z ↦ by
    rw [(hasDerivAt_pow 3 z).deriv]
    norm_num
  have hd2 : deriv (deriv ω) = fun z ↦ 6 * z := funext fun z ↦ by
    rw [hd1]
    have h : HasDerivAt (fun w : ℂ ↦ 3 * w ^ 2) (3 * ((2 : ℕ) * z ^ (2 - 1))) z :=
      (hasDerivAt_pow 2 z).const_mul 3
    rw [h.deriv]
    norm_num
    ring
  have hd3 : deriv (deriv (deriv ω)) 0 = 6 := by
    rw [hd2]
    simp
  have hc1 : deriv ω 0 = 0 := by rw [hd1]; norm_num
  have hc2 : iteratedDeriv 2 ω 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]; norm_num
  have hc3 : iteratedDeriv 3 ω 0 = 6 := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hd3
  refine ⟨hω, ?_⟩
  rw [hc1, hc2, hc3]
  norm_num

/-- Threshold sharpness witness for `Complex.IsSchwarzMap.norm_prokhorovSzynal_le`: at `μ = 4` and
`ν = 1` (violating `(4 ^ 2 + 8) / 12 ≤ ν`), `ω(z) = z * (z + 1 / 2) / (1 + z / 2)` belongs to
`Complex.IsSchwarzMap` and violates the Prokhorov–Szynal bound with value `5 / 4 > 1`. -/
theorem exists_isSchwarzMap_prokhorovSzynal_gt_of_lt_threshold :
    ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧
      1 < ‖iteratedDeriv 3 ω 0 / 6 + (4 : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
        (1 : ℂ) * deriv ω 0 ^ 3‖ := by
  let a : ℂ := -(1 / 2 : ℂ)
  have ha : ‖a‖ < 1 := by
    rw [show a = ((-1 / 2 : ℝ) : ℂ) by norm_num [a], Complex.norm_real, Real.norm_eq_abs]
    norm_num
  let ψ : ℂ → ℂ := fun z ↦ (z + 1 / 2) / (1 + z / 2)
  have hψ_eq : ψ = fun z ↦ (z - a) / (1 - starRingEnd ℂ a * z) := by
    ext z
    simp only [ψ, a, map_neg, map_div₀, map_one, map_ofNat, sub_neg_eq_add, neg_mul]
    ring
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) := by
    rw [hψ_eq]
    exact TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha
  have hψ_maps : MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := by
    rw [hψ_eq]
    exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha
  let ω : ℂ → ℂ := fun z ↦ z * (z + 1 / 2) / (1 + z / 2)
  have hω_eq : ω = fun z ↦ z * ψ z := by
    ext z
    simp [ω, ψ, mul_div_assoc]
  have hω : IsSchwarzMap ω := by
    rw [hω_eq]
    refine isSchwarzMap_iff.mpr ⟨differentiableOn_id.mul hψ_diff, fun z hz ↦ ?_, by simp⟩
    rw [mem_ball_zero_iff, norm_mul]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hψ1 : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
    nlinarith [norm_nonneg z, norm_nonneg (ψ z)]
  let D : ℂ → ℂ := fun z ↦ 1 + z / 2
  let P : ℂ → ℂ := fun z ↦ z ^ 2 + z / 2
  have hev : D * ω =ᶠ[𝓝 (0 : ℂ)] P := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hden : 1 + z / 2 ≠ 0 := by
      intro h0
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have h1 : z / 2 = -1 := by linear_combination h0
      have hnorm : ‖z / 2‖ = 1 := by rw [h1, norm_neg, norm_one]
      rw [norm_div, Complex.norm_ofNat] at hnorm
      linarith
    dsimp only [Pi.mul_apply, D, ω, P]
    rw [mul_div_cancel₀ _ hden]
    ring
  have hω_an : AnalyticAt ℂ ω 0 :=
    hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hω_cd : ∀ n : ℕ, ContDiffAt ℂ n ω 0 := fun n ↦ hω_an.contDiffAt
  have hD_cd : ∀ n : ℕ, ContDiffAt ℂ n D 0 := fun n ↦ by
    dsimp only [D]
    fun_prop
  have hD_deriv : deriv D = fun _ ↦ (1 / 2 : ℂ) := funext fun z ↦ by
    have h : HasDerivAt (fun w : ℂ ↦ 1 + w / 2) ((1 : ℂ) / 2) z := by
      simpa using ((hasDerivAt_id z).div_const (2 : ℂ)).const_add 1
    exact h.deriv
  have hD1 : deriv D 0 = 1 / 2 := by rw [hD_deriv]
  have hD2 : iteratedDeriv 2 D 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hD_deriv, deriv_const]
  have hP_deriv : deriv P = fun z ↦ 2 * z + 1 / 2 := funext fun z ↦ by
    have h : HasDerivAt (fun w : ℂ ↦ w ^ 2 + w / 2) (((2 : ℕ) * z ^ (2 - 1)) + 1 / 2) z :=
      (hasDerivAt_pow 2 z).add ((hasDerivAt_id z).div_const 2)
    rw [h.deriv]
    norm_num
  have hP1 : deriv P 0 = 1 / 2 := by rw [hP_deriv]; norm_num
  have hP2 : iteratedDeriv 2 P 0 = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hP_deriv]
    have h : HasDerivAt (fun z : ℂ ↦ 2 * z + 1 / 2) (2 * 1) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_mul 2).add_const (1 / 2 : ℂ)
    rw [h.deriv]
    norm_num
  have hP3 : iteratedDeriv 3 P 0 = 0 := by
    have hdd : deriv (deriv P) = fun _ ↦ (2 : ℂ) := funext fun z ↦ by
      rw [hP_deriv]
      have h : HasDerivAt (fun w : ℂ ↦ 2 * w + 1 / 2) (2 * 1) z :=
        ((hasDerivAt_id z).const_mul 2).add_const (1 / 2 : ℂ)
      rw [h.deriv]
      norm_num
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hdd, deriv_const]
  have hc1 : deriv ω 0 = 1 / 2 := by
    have hm1 := iteratedDeriv_mul (hD_cd 1) (hω_cd 1)
    simp only [iteratedDeriv_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add] at hm1
    norm_num at hm1
    rw [hev.deriv_eq, hP1] at hm1
    exact hm1.symm
  have hc2 : iteratedDeriv 2 ω 0 / 2 = 3 / 4 := by
    have hm2 := iteratedDeriv_mul (hD_cd 2) (hω_cd 2)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hm2
    norm_num at hm2
    rw [hev.iteratedDeriv_eq 2, hP2, hD1, hc1] at hm2
    linear_combination -hm2 / 2
  have hc3 : iteratedDeriv 3 ω 0 / 6 = -(3 / 8) := by
    have hm3 := iteratedDeriv_mul (hD_cd 3) (hω_cd 3)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hm3
    norm_num at hm3
    rw [hev.iteratedDeriv_eq 3, hP3, hD1, hD2, hc1,
      show iteratedDeriv 2 ω 0 = 3 / 2 by linear_combination 2 * hc2] at hm3
    linear_combination -hm3 / 6
  refine ⟨ω, hω, ?_⟩
  rw [hc1, hc2, hc3]
  have hval : (-(3 / 8 : ℂ) + (4 : ℂ) * (1 / 2) * (3 / 4) + (1 : ℂ) * (1 / 2) ^ 3) =
      ((5 / 4 : ℝ) : ℂ) := by norm_num
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  norm_num

end Witnesses

end Complex
