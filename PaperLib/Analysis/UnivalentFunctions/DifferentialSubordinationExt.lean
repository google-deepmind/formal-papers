module

public import PaperLib.Analysis.UnivalentFunctions.Nunokawa
public import PaperLib.Analysis.Prestarlike.Basic

import PaperLib.Analysis.UnivalentFunctions.Dieudonne
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# First-Order Differential Subordination, Ponnusamy's Lemma, and the Bernardi Operator

First-order differential inequalities and integral operators in geometric function theory on open
discs centered at the origin, proved under standard Lean axioms:
- **Miller's (1975) differential inequality** (*Bull. Amer. Math. Soc.* 81, 79–81): positivity
  `0 < (p z).re` on `Metric.ball 0 R`, class-`𝒫` criterion, open-domain local radius, and sharpness.
- **Euler differential subordination inverse** (Hallenbeck & Ruscheweyh 1975, *Proc. Amer. Math.
  Soc.* 52, 191–195): power series and integral formulas for `Complex.eulerDifferentialInverse`.
- **Ponnusamy's (1995) differential subordination lemma** (*Proc. Indian Acad. Sci. Math. Sci.*
  105, 169–186): `Complex.ponnusamyIota` bounds and sharp lower bound on `(p z).re`.
- **Bernardi–Libera–Livingston operator** (Bernardi 1969, *Trans. Amer. Math. Soc.* 135, 429–446):
  `Complex.bernardiOp σ f` (`-1 < σ`), Taylor series, class-`𝒜` invariance, and path integrals.

## Main declarations

- `Complex.miller_differential_inequality`,
  `Complex.IsNormalizedCaratheodory.of_miller_differential_inequality`,
  `Complex.miller_differential_inequality_of_isOpen`,
  `Complex.exists_isNormalizedCaratheodory_re_add_mul_deriv_lt_zero`,
  `Complex.not_miller_differential_inequality_sub`.
- `Complex.eulerDifferentialInverse`, `Complex.hasSum_eulerDifferentialInverse`,
  `Complex.differentiableOn_eulerDifferentialInverse`,
  `Complex.taylorCoeffZero_eulerDifferentialInverse`,
  `Complex.eulerDifferentialInverse_add_mul_deriv`, `Complex.eqOn_eulerDifferentialInverse_of_eq`,
  `Complex.eulerDifferentialInverse_eq_integral`,
  `Complex.eulerDifferentialInverse_ofReal_eq_integral`.
- `Complex.ponnusamyIota`, `Complex.strictMonoOn_ponnusamyIota`,
  `Complex.ponnusamy_differential_subordination`,
  `Complex.IsNormalizedCaratheodory.re_gt_ponnusamy`,
  `Complex.tendsto_re_eulerDifferentialInverse_neg_ponnusamy`.
- `Complex.bernardiOp`, `Complex.hasSum_bernardiOp`, `Complex.differentiableOn_bernardiOp`,
  `Complex.IsNormalizedAnalytic.bernardiOp`, `Complex.mul_deriv_bernardiOp_eq`,
  `Complex.bernardiOp_eq_slitPlane_integral`, `Complex.bernardiOp_ofReal_eq_intervalIntegral`.

## References

* Om Ahuja, Asena Çetinkaya, Naveen Kumar Jain, *Mittag-Leffler Operator Connected with Certain
  Subclasses of Bazilevič functions*, arXiv:2109.13509 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### Miller's first-order differential inequality -/

private lemma exists_radius_one_add_ne_zero_of_lt {p : ℂ → ℂ} {r R : ℝ} (hrR : r < R)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 R))
    (hre : ∀ z ∈ Metric.closedBall (0 : ℂ) r, 0 ≤ (p z).re) :
    ∃ R₁ : ℝ, r < R₁ ∧ R₁ ≤ R ∧ ∀ z ∈ Metric.ball (0 : ℂ) R₁, 1 + p z ≠ 0 := by
  let R₀ : ℝ := (r + R) / 2
  have hrR₀ : r < R₀ := by dsimp [R₀]; linarith
  have hR₀R : R₀ < R := by dsimp [R₀]; linarith
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R₀ ∩ (fun z ↦ 1 + p z) ⁻¹' {0}
  by_cases hK : K.Nonempty
  · have hcomp : IsCompact K := (isCompact_closedBall (0 : ℂ) R₀).of_isClosed_subset
      ((continuousOn_const.add (hp.continuousOn.mono (closedBall_subset_ball hR₀R))
        ).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) inter_subset_left
    obtain ⟨z₁, hz₁K, hz₁_min⟩ := hcomp.exists_isMinOn hK continuous_norm.continuousOn
    have hrz₁ : r < ‖z₁‖ := lt_of_not_ge fun hle ↦ by
      have h0 := congrArg re (hz₁K.2 : 1 + p z₁ = 0); simp only [add_re, one_re, zero_re] at h0
      linarith [hre z₁ (mem_closedBall_zero_iff.mpr hle)]
    exact ⟨‖z₁‖, hrz₁, (mem_closedBall_zero_iff.mp hz₁K.1).trans hR₀R.le, fun z hz h0 ↦
      (mem_ball_zero_iff.mp hz).not_ge (hz₁_min ⟨mem_closedBall_zero_iff.mpr
        ((mem_ball_zero_iff.mp hz).le.trans (mem_closedBall_zero_iff.mp hz₁K.1)), h0⟩)⟩
  · rw [not_nonempty_iff_eq_empty] at hK; refine ⟨R₀, hrR₀, hR₀R.le, fun z hz h0 ↦ ?_⟩
    have hzK : z ∈ K := ⟨ball_subset_closedBall hz, h0⟩; rwa [hK] at hzK

private lemma exists_min_norm_re_eq_zero {p : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 R)) (hp0 : p 0 = 1)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) R) (hw_re : (p w).re ≤ 0) :
    ∃ z₀ : ℂ, 0 < ‖z₀‖ ∧ ‖z₀‖ < R ∧ (p z₀).re = 0 ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) ‖z₀‖, 0 ≤ (p z).re := by
  have h0_cont : ContinuousAt (fun z : ℂ ↦ (p z).re) 0 := continuous_re.continuousAt.comp
    (hp.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).continuousAt
  obtain ⟨δ, hδ_pos, hδ_re⟩ := Metric.continuousAt_iff.mp h0_cont (1 / 2) (by norm_num)
  have hw_lt : ‖w‖ < R := mem_ball_zero_iff.mp hw
  let K : Set ℂ := Metric.closedBall (0 : ℂ) ‖w‖ ∩ (fun z : ℂ ↦ (p z).re) ⁻¹' Set.Iic 0
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) ‖w‖).of_isClosed_subset
    ((continuous_re.comp_continuousOn (hp.continuousOn.mono (closedBall_subset_ball hw_lt))
      ).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic) inter_subset_left
  obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_comp.exists_isMinOn
    ⟨w, mem_closedBall_zero_iff.mpr le_rfl, hw_re⟩ continuous_norm.continuousOn
  have hr₀_pos : 0 < ‖z₀‖ := by
    by_contra hle; push Not at hle
    have hd := hδ_re (by rw [dist_zero_right]; exact hle.trans_lt hδ_pos)
    rw [Real.dist_eq, hp0, one_re] at hd; have hz₀_re : (p z₀).re ≤ 0 := hz₀K.2
    linarith [(abs_lt.mp hd).1]
  have hr₀_lt : ‖z₀‖ < R := (mem_closedBall_zero_iff.mp hz₀K.1).trans_lt hw_lt
  have hball_pos : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (p z).re := fun z hz ↦ by
    by_contra hle; push Not at hle
    exact (mem_ball_zero_iff.mp hz).not_ge (hz₀_min ⟨mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp hz).le.trans (mem_closedBall_zero_iff.mp hz₀K.1)), hle⟩)
  have hcb_nonneg : ∀ z ∈ Metric.closedBall (0 : ℂ) ‖z₀‖, 0 ≤ (p z).re := fun z hz ↦ by
    have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) ‖z₀‖) := by rwa [closure_ball (0 : ℂ) hr₀_pos.ne']
    have : (𝓝[Metric.ball (0 : ℂ) ‖z₀‖] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    exact ge_of_tendsto (continuous_re.continuousAt.comp (hp.differentiableAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball hr₀_lt hz))).continuousAt).continuousWithinAt
      (eventually_nhdsWithin_of_forall fun u hu ↦ (hball_pos u hu).le)
  exact ⟨z₀, hr₀_pos, hr₀_lt,
    le_antisymm hz₀K.2 (hcb_nonneg z₀ (mem_closedBall_zero_iff.mpr le_rfl)), hcb_nonneg⟩

/-- **Miller's first-order differential inequality** (Miller 1975): under the imaginary-axis
condition on `Ψ`, `0 < (Ψ (p z, z * deriv p z)).re` on `Metric.ball 0 R` implies `0 < (p z).re`. -/
theorem miller_differential_inequality {R : ℝ} (hR : 0 < R) {D : Set (ℂ × ℂ)} {Ψ : ℂ × ℂ → ℂ}
    (hΨ_im : ∀ u₂ v₁ : ℝ, ((u₂ : ℂ) * I, (v₁ : ℂ)) ∈ D → v₁ ≤ -(1 + u₂ ^ 2) / 2 →
      (Ψ ((u₂ : ℂ) * I, (v₁ : ℂ))).re ≤ 0)
    {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 R)) (hp0 : p 0 = 1)
    (hmem : ∀ z ∈ Metric.ball (0 : ℂ) R, (p z, z * deriv p z) ∈ D)
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) R, 0 < (Ψ (p z, z * deriv p z)).re) :
    ∀ z ∈ Metric.ball (0 : ℂ) R, 0 < (p z).re := by
  intro w hw; by_contra hw_le; push Not at hw_le
  obtain ⟨z₀, hr₀_pos, hr₀_lt, hpz₀_re, hcb_re⟩ := exists_min_norm_re_eq_zero hR hp hp0 hw hw_le
  obtain ⟨R₁, hr₀R₁, hR₁R, hne⟩ := exists_radius_one_add_ne_zero_of_lt hr₀_lt hp hcb_re
  let ω : ℂ → ℂ := fun z ↦ (p z - 1) / (1 + p z)
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 R₁) :=
    ((hp.mono (ball_subset_ball hR₁R)).sub (differentiableOn_const 1)).div
      ((differentiableOn_const 1).add (hp.mono (ball_subset_ball hR₁R))) hne
  have hω_zero : ∀ k < 1, iteratedDeriv k ω 0 = 0 := fun k hk ↦ by
    obtain rfl : k = 0 := by omega
    simp [ω, hp0]
  have hω_le_one : ∀ z ∈ Metric.closedBall (0 : ℂ) ‖z₀‖, ‖ω z‖ ≤ 1 := fun z hz ↦ by
    have hden_pos : 0 < ‖1 + p z‖ := norm_pos_iff.mpr (hne z (closedBall_subset_ball hr₀R₁ hz))
    dsimp only [ω]; rw [norm_div, div_le_one hden_pos, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, one_re, add_re, sub_im, one_im, sub_zero, add_im, zero_add]
    nlinarith [hcb_re z hz]
  have hz₀R : z₀ ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr hr₀_lt
  have hden_ne : 1 + p z₀ ≠ 0 := hne z₀ (mem_ball_zero_iff.mpr hr₀R₁)
  have hωz₀_norm : ‖ω z₀‖ = 1 := by
    dsimp only [ω]; rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden_ne)]
    have hsq : normSq (p z₀ - 1) = normSq (1 + p z₀) := by
      rw [normSq_apply, normSq_apply]
      simp only [sub_re, one_re, add_re, sub_im, one_im, sub_zero, add_im, zero_add, hpz₀_re]; ring
    nlinarith [normSq_eq_norm_sq (p z₀ - 1), normSq_eq_norm_sq (1 + p z₀),
      norm_nonneg (p z₀ - 1), norm_nonneg (1 + p z₀)]
  have hmax : IsMaxOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 ‖z₀‖) z₀ := fun z hz ↦ by
    change ‖ω z‖ ≤ ‖ω z₀‖; rw [hωz₀_norm]; exact hω_le_one z hz
  have hωz₀_ne : ω z₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hωz₀_norm]; exact one_ne_zero)
  obtain ⟨k, hk1, hk_eq⟩ :=
    jacks_lemma_of_order hr₀_pos hr₀R₁ le_rfl hω_diff hω_zero rfl hmax hωz₀_ne
  rw [Nat.cast_one] at hk1
  have hp_at : DifferentiableAt ℂ p z₀ := hp.differentiableAt (isOpen_ball.mem_nhds hz₀R)
  have hω_hd : HasDerivAt ω (2 * deriv p z₀ / (1 + p z₀) ^ 2) z₀ :=
    ((hp_at.hasDerivAt.sub_const 1).div (hp_at.hasDerivAt.const_add 1) hden_ne).congr_deriv
      (by ring)
  set u₂ : ℝ := (p z₀).im
  have hpz₀_eq : p z₀ = (u₂ : ℂ) * I := by apply Complex.ext <;> simp [u₂, hpz₀_re]
  set v₁ : ℝ := -k * (1 + u₂ ^ 2) / 2
  have hzp'_eq : z₀ * deriv p z₀ = (v₁ : ℂ) := by
    have h1 := congrArg (· * (1 + p z₀) ^ 2) (hω_hd.deriv ▸ (div_eq_iff hωz₀_ne).mp hk_eq)
    have hL : z₀ * (2 * deriv p z₀ / (1 + p z₀) ^ 2) * (1 + p z₀) ^ 2 = 2 * (z₀ * deriv p z₀) := by
      field_simp [hden_ne]
    have hR : (k : ℂ) * ω z₀ * (1 + p z₀) ^ 2 = -((k * (1 + u₂ ^ 2) : ℝ) : ℂ) := by
      dsimp [ω]; field_simp [hden_ne]; rw [hpz₀_eq]; push_cast
      linear_combination (k : ℂ) * (u₂ : ℂ) ^ 2 * I_sq
    have hcalc : 2 * (z₀ * deriv p z₀) = -((k * (1 + u₂ ^ 2) : ℝ) : ℂ) :=
      hL.symm.trans (h1.trans hR)
    dsimp only [v₁]; push_cast at hcalc ⊢; linear_combination (1 / 2 : ℂ) * hcalc
  have hv₁_le : v₁ ≤ -(1 + u₂ ^ 2) / 2 := by
    dsimp only [v₁]; nlinarith [show 0 < 1 + u₂ ^ 2 by positivity]
  have hle0 := hΨ_im u₂ v₁ (by rw [← hpz₀_eq, ← hzp'_eq]; exact hmem z₀ hz₀R) hv₁_le
  rw [← hpz₀_eq, ← hzp'_eq] at hle0; linarith [hpos z₀ hz₀R]

/-- Unit-disc specialization of `Complex.miller_differential_inequality` for class `𝒫`. -/
theorem IsNormalizedCaratheodory.of_miller_differential_inequality {D : Set (ℂ × ℂ)}
    {Ψ : ℂ × ℂ → ℂ} (hΨ_im : ∀ u₂ v₁ : ℝ, ((u₂ : ℂ) * I, (v₁ : ℂ)) ∈ D → v₁ ≤ -(1 + u₂ ^ 2) / 2 →
      (Ψ ((u₂ : ℂ) * I, (v₁ : ℂ))).re ≤ 0)
    {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hmem : ∀ z ∈ Metric.ball (0 : ℂ) 1, (p z, z * deriv p z) ∈ D)
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (Ψ (p z, z * deriv p z)).re) :
    IsNormalizedCaratheodory p :=
  isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨hp, fun z hz ↦ (miller_differential_inequality one_pos hΨ_im hp hp0 hmem hpos z hz).le⟩, hp0⟩

/-- Open-domain local admissibility radius for Miller's inequality on `Metric.ball 0 1`. -/
theorem miller_differential_inequality_of_isOpen {D : Set (ℂ × ℂ)} {Ψ : ℂ × ℂ → ℂ}
    (hD : IsOpen D) (hΨ_cont : ContinuousOn Ψ D)
    (h10 : ((1 : ℂ), (0 : ℂ)) ∈ D) (hΨ10 : 0 < (Ψ (1, 0)).re)
    (hΨ_im : ∀ u₂ v₁ : ℝ, ((u₂ : ℂ) * I, (v₁ : ℂ)) ∈ D → v₁ ≤ -(1 + u₂ ^ 2) / 2 →
      (Ψ ((u₂ : ℂ) * I, (v₁ : ℂ))).re ≤ 0)
    {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, (∀ z ∈ Metric.ball (0 : ℂ) r, (p z, z * deriv p z) ∈ D) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, 0 < (Ψ (p z, z * deriv p z)).re) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < (p z).re := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  let F : ℂ → ℂ × ℂ := fun z ↦ (p z, z * deriv p z)
  have hF_cont : ContinuousAt F 0 :=
    (hp.differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt.prodMk (continuousAt_id.mul
      ((hp.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt)
  have hV : (D ∩ {uv : ℂ × ℂ | 0 < (Ψ uv).re}) ∈ 𝓝 (F 0) := by
    rw [show F 0 = (1, 0) by simp [F, hp0]]; exact Filter.inter_mem (hD.mem_nhds h10)
      ((continuous_re.continuousAt.comp (hΨ_cont.continuousAt (hD.mem_nhds h10))
        ).preimage_mem_nhds (Ioi_mem_nhds hΨ10))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hF_cont.preimage_mem_nhds hV)
  let r : ℝ := min (1 / 2) δ
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) hδ_pos,
    (min_le_left _ _).trans_lt (by norm_num)⟩
  have hmem : ∀ z ∈ Metric.ball (0 : ℂ) r, F z ∈ D :=
    fun _ hz ↦ (hδ_ball (ball_subset_ball (min_le_right _ _) hz)).1
  have hpos : ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < (Ψ (F z)).re :=
    fun _ hz ↦ (hδ_ball (ball_subset_ball (min_le_right _ _) hz)).2
  exact ⟨r, hr, hmem, hpos,
    miller_differential_inequality hr.1 hΨ_im (hp.mono (ball_subset_ball hr.2.le)) hp0 hmem hpos⟩

/-- Non-reversibility of Miller's inequality: `cayleyCaratheodoryKernel ∈ 𝒫`, yet
`(p z + z * deriv p z).re < 0` at `z = (1 / 2) * I ∈ Metric.ball 0 1`. -/
theorem exists_isNormalizedCaratheodory_re_add_mul_deriv_lt_zero :
    IsNormalizedCaratheodory cayleyCaratheodoryKernel ∧ ∃ z ∈ Metric.ball (0 : ℂ) 1,
      (cayleyCaratheodoryKernel z + z * deriv cayleyCaratheodoryKernel z).re < 0 := by
  refine ⟨isNormalizedCaratheodory_cayleyCaratheodoryKernel, (1 / 2 : ℂ) * I,
    by rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one]; norm_num, ?_⟩
  let z₀ : ℂ := (1 / 2 : ℂ) * I
  have hne : 1 - z₀ ≠ 0 := fun h0 ↦ by have hre := congrArg re h0; simp [z₀] at hre
  have hd : HasDerivAt cayleyCaratheodoryKernel (2 / (1 - z₀) ^ 2) z₀ :=
    ((((hasDerivAt_id z₀).const_add 1).div ((hasDerivAt_id z₀).const_sub 1) hne
      ).congr_of_eventuallyEq (Eventually.of_forall cayleyCaratheodoryKernel_apply)).congr_deriv
      (by dsimp only [id]; ring)
  change (cayleyCaratheodoryKernel z₀ + z₀ * deriv cayleyCaratheodoryKernel z₀).re < 0
  rw [hd.deriv, cayleyCaratheodoryKernel_apply, show (1 + z₀) / (1 - z₀) + z₀ * (2 / (1 - z₀) ^ 2) =
    (-1 / 25 : ℂ) + (32 / 25 : ℂ) * I by
      field_simp [hne]; apply Complex.ext <;> simp [z₀, pow_two] <;> norm_num]; norm_num

/-- Sharpness of Miller's imaginary-axis hypothesis for `Ψ (u, v) = u - v` and `p z = 1 - 2 * z`. -/
theorem not_miller_differential_inequality_sub :
    let p : ℂ → ℂ := fun z ↦ 1 - 2 * z
    let Ψ : ℂ × ℂ → ℂ := fun uv ↦ uv.1 - uv.2
    DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (Ψ (p z, z * deriv p z)).re) ∧
      0 < (Ψ ((0 : ℂ) * I, (-(1 / 2 : ℝ) : ℂ))).re ∧ ∃ z ∈ Metric.ball (0 : ℂ) 1, (p z).re < 0 := by
  dsimp only
  have hderiv : ∀ z : ℂ, deriv (fun w : ℂ ↦ 1 - 2 * w) z = -2 := fun z ↦
    (((hasDerivAt_id z).const_mul (2 : ℂ)).const_sub 1).congr_deriv (by ring) |>.deriv
  exact ⟨(differentiableOn_const 1).sub (differentiableOn_id.const_mul 2), by simp,
    fun z _ ↦ by rw [hderiv z]; ring_nf; norm_num, by norm_num, (3 / 4 : ℂ),
    by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩

/-! ### Euler differential subordination inverse & Hallenbeck–Ruscheweyh formula -/

/-- Power-series solution operator for `q(z) + ζ * z * q'(z) = h(z)` on `Metric.ball 0 1`. -/
def eulerDifferentialInverse (ζ : ℂ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (taylorCoeffZero h n / (1 + (n : ℂ) * ζ)) * z ^ n

/-- Unapplied function-level formula for `Complex.eulerDifferentialInverse`. -/
theorem eulerDifferentialInverse_def (ζ : ℂ) (h : ℂ → ℂ) :
    eulerDifferentialInverse ζ h =
      fun z ↦ ∑' n : ℕ, (taylorCoeffZero h n / (1 + (n : ℂ) * ζ)) * z ^ n := by rfl

/-- Pointwise evaluation formula for `Complex.eulerDifferentialInverse`. -/
@[simp, grind =]
theorem eulerDifferentialInverse_apply (ζ : ℂ) (h : ℂ → ℂ) (z : ℂ) :
    eulerDifferentialInverse ζ h z =
      ∑' n : ℕ, (taylorCoeffZero h n / (1 + (n : ℂ) * ζ)) * z ^ n := by rfl

/-- Value of `Complex.eulerDifferentialInverse ζ h` at `0`. -/
theorem eulerDifferentialInverse_zero (ζ : ℂ) (h : ℂ → ℂ) :
    eulerDifferentialInverse ζ h 0 = h 0 := by
  rw [eulerDifferentialInverse_apply, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
  simp [taylorCoeffZero_zero]

private lemma one_le_norm_one_add_natCast_mul {ζ : ℂ} (hζ : 0 ≤ ζ.re) (n : ℕ) :
    1 ≤ ‖1 + (n : ℂ) * ζ‖ := by
  have hre : 1 ≤ (1 + (n : ℂ) * ζ).re := by
    simp only [add_re, one_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hζ)
  exact hre.trans ((le_abs_self _).trans (abs_re_le_norm _))

private lemma one_add_natCast_mul_ne_zero {ζ : ℂ} (hζ : 0 ≤ ζ.re) (n : ℕ) :
    1 + (n : ℂ) * ζ ≠ 0 :=
  norm_ne_zero_iff.mp (one_pos.trans_le (one_le_norm_one_add_natCast_mul hζ n)).ne'

/-- Convergent power series of `Complex.eulerDifferentialInverse ζ h` on `Metric.ball 0 1`. -/
theorem hasSum_eulerDifferentialInverse {ζ : ℂ} (hζ : 0 ≤ ζ.re) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (taylorCoeffZero h n / (1 + (n : ℂ) * ζ)) * z ^ n)
      (eulerDifferentialInverse ζ h z) :=
  (Summable.of_norm_bounded (hasSum_taylorCoeffZero_mul_pow hh hz).summable.norm fun n ↦ by
    rw [div_mul_eq_mul_div, norm_div]
    exact div_le_self (norm_nonneg _) (one_le_norm_one_add_natCast_mul hζ n)).hasSum

/-- Holomorphicity of `Complex.eulerDifferentialInverse ζ h` on `Metric.ball 0 1`. -/
theorem differentiableOn_eulerDifferentialInverse {ζ : ℂ} (hζ : 0 ≤ ζ.re) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) :
    DifferentiableOn ℂ (eulerDifferentialInverse ζ h) (Metric.ball 0 1) := by
  let a : ℕ → ℂ := fun n ↦ taylorCoeffZero h n / (1 + (n : ℂ) * ζ)
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    obtain ⟨C, -, hC⟩ := (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero h)
      ).norm_mul_pow_le_of_lt_radius (hρ.trans_le (hasFPowerSeriesOnBall_taylorCoeffZero hh).r_le)
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
    have hn := hC n; rw [FormalMultilinearSeries.ofScalars_norm] at hn ⊢
    have hna : ‖a n‖ ≤ ‖taylorCoeffZero h n‖ := by
      dsimp [a]; rw [norm_div]
      exact div_le_self (norm_nonneg _) (one_le_norm_one_add_natCast_mul hζ n)
    exact (mul_le_mul_of_nonneg_right hna (pow_nonneg ρ.coe_nonneg n)).trans hn
  have heball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))
  have hfp : HasFPowerSeriesOnBall (eulerDifferentialInverse ζ h)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 1 :=
    { r_le := hrad, r_pos := zero_lt_one, hasSum := fun {y} hy ↦ by
        rw [heball] at hy; rw [zero_add]
        exact (hasSum_eulerDifferentialInverse hζ hh hy).congr_fun fun n ↦ by
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  rw [← heball]; exact hfp.analyticOnNhd.differentiableOn

/-- Taylor coefficients of `Complex.eulerDifferentialInverse ζ h` at the origin. -/
theorem taylorCoeffZero_eulerDifferentialInverse {ζ : ℂ} (hζ : 0 ≤ ζ.re) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (eulerDifferentialInverse ζ h) n = taylorCoeffZero h n / (1 + (n : ℂ) * ζ) :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_eulerDifferentialInverse hζ hh hz) n

private lemma hasSum_mul_deriv_on_ball {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (n : ℂ) * taylorCoeffZero q n * z ^ n) (z * deriv q z) := by
  have hd : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * taylorCoeffZero q (n + 1) * z ^ n)
      (deriv q z) := (hasSum_taylorCoeffZero_mul_pow (hq.deriv isOpen_ball) hz).congr_fun fun n ↦ by
    rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
      Nat.cast_mul]
    field_simp [show ((n + 1 : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
  have hmul : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * taylorCoeffZero q (n + 1) * z ^ (n + 1))
      (z * deriv q z) := (hd.mul_left z).congr_fun fun _ ↦ by rw [pow_succ]; ring
  exact (hasSum_nat_add_iff' 1).mp (by simpa using hmul)

/-- `Complex.eulerDifferentialInverse ζ h` solves `q z + ζ * (z * deriv q z) = h z` on
`ball 0 1`. -/
theorem eulerDifferentialInverse_add_mul_deriv {ζ : ℂ} (hζ : 0 ≤ ζ.re) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eulerDifferentialInverse ζ h z + ζ * (z * deriv (eulerDifferentialInverse ζ h) z) = h z := by
  refine ((hasSum_eulerDifferentialInverse hζ hh hz).add ((hasSum_mul_deriv_on_ball
    (differentiableOn_eulerDifferentialInverse hζ hh) hz).mul_left ζ)).unique
    ((hasSum_taylorCoeffZero_mul_pow hh hz).congr_fun fun n ↦ ?_)
  rw [taylorCoeffZero_eulerDifferentialInverse hζ hh n]
  field_simp [one_add_natCast_mul_ne_zero hζ n]

/-- Uniqueness of the holomorphic solution to `q z + ζ * (z * deriv q z) = h z` on `ball 0 1`. -/
theorem eqOn_eulerDifferentialInverse_of_eq {ζ : ℂ} (hζ : 0 ≤ ζ.re) {q h : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1))
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z + ζ * (z * deriv q z) = h z) :
    Set.EqOn q (eulerDifferentialInverse ζ h) (Metric.ball 0 1) := by
  have hh : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (hq.add ((differentiableOn_id.mul (hq.deriv isOpen_ball)).const_mul ζ)).congr
      fun z hz ↦ (heq z hz).symm
  have hsum_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ ((1 + (n : ℂ) * ζ) * taylorCoeffZero q n) * z ^ n) (h z) := fun z hz ↦ by
    rw [← heq z hz]; exact ((hasSum_taylorCoeffZero_mul_pow hq hz).add
      ((hasSum_mul_deriv_on_ball hq hz).mul_left ζ)).congr_fun fun _ ↦ by ring
  have hcoeff : ∀ n : ℕ, taylorCoeffZero q n = taylorCoeffZero h n / (1 + (n : ℂ) * ζ) := fun n ↦
    (eq_div_iff (one_add_natCast_mul_ne_zero hζ n)).mpr
      (by rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum_eq n]; ring)
  exact fun z hz ↦ (hasSum_taylorCoeffZero_mul_pow hq hz).unique
    ((hasSum_eulerDifferentialInverse hζ hh hz).congr_fun fun n ↦ by rw [hcoeff n])

private lemma hasSum_integral_Ioc_mul_taylor {α : ℝ} (hα : -1 < α) {ψ : ℝ → ℂ}
    (hψ_norm : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ‖ψ u‖ ≤ 1) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {c : ℕ → ℂ} (hc : ∀ n : ℕ, Integrable (fun u : ℝ ↦ ((u ^ α : ℝ) : ℂ) * ψ u ^ n)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      ∫ u in (0 : ℝ)..1, ((u ^ α : ℝ) : ℂ) * ψ u ^ n = c n) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero g n * z ^ n * c n)
      (∫ u in (0 : ℝ)..1, ((u ^ α : ℝ) : ℂ) * g (ψ u * z)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℕ → ℝ → ℂ := fun n u ↦ (taylorCoeffZero g n * z ^ n) * (((u ^ α : ℝ) : ℂ) * ψ u ^ n)
  have hIoc_ae : ∀ᵐ u : ℝ ∂μ, u ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hint : ∀ n : ℕ, Integrable (F n) μ := fun n ↦ (hc n).1.const_mul _
  have hint_α : Integrable (fun u : ℝ ↦ u ^ α) μ :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hα).1
  have hsum_int : Summable (fun n : ℕ ↦ ∫ u : ℝ, ‖F n u‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (integral_mono_ae (hint n).norm (hint_α.const_mul _) (hIoc_ae.mono fun u hu ↦ by
        dsimp [F]; rw [norm_mul, norm_mul (a := ((u ^ α : ℝ) : ℂ)), norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _), norm_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le α)
          (pow_le_one₀ (norm_nonneg _) (hψ_norm u hu))) (norm_nonneg _))
        ).trans_eq (integral_const_mul _ _))
      ((hasSum_taylorCoeffZero_mul_pow hg hz).summable.norm.mul_right _)
  have hpoint : ∀ᵐ u : ℝ ∂μ, (∑' n : ℕ, F n u) = ((u ^ α : ℝ) : ℂ) * g (ψ u * z) :=
    hIoc_ae.mono fun u hu ↦ by
      have hw : ψ u * z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ((norm_mul _ _).trans_lt
        ((mul_le_of_le_one_left (norm_nonneg z) (hψ_norm u hu)).trans_lt (mem_ball_zero_iff.mp hz)))
      exact (((hasSum_taylorCoeffZero_mul_pow hg hw).mul_left ((u ^ α : ℝ) : ℂ)).congr_fun
        fun n ↦ by dsimp [F]; rw [mul_pow]; ring).tsum_eq
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_congr_ae hpoint]
  refine (hasSum_integral_of_summable_integral_norm hint hsum_int).congr_fun fun n ↦ ?_
  dsimp [F, μ]; rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, (hc n).2]

private lemma eulerDifferentialInverse_eq_integral_of_re_nonneg {ζ : ℂ} (hζ : 0 ≤ ζ.re)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eulerDifferentialInverse ζ h z = ∫ t in (0 : ℝ)..1, h ((t : ℂ) ^ ζ * z) := by
  have hs := hasSum_integral_Ioc_mul_taylor (α := 0) (by norm_num) (ψ := fun t ↦ (t : ℂ) ^ ζ)
    (fun t ht ↦ by rw [norm_cpow_eq_rpow_re_of_pos ht.1]; exact Real.rpow_le_one ht.1.le ht.2 hζ)
    hh hz (c := fun n ↦ (1 + (n : ℂ) * ζ)⁻¹) fun n ↦ by
      have hre_gt : -1 < ((n : ℂ) * ζ).re := by
        simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
        linarith [mul_nonneg (Nat.cast_nonneg n) hζ]
      have hae : (fun u : ℝ ↦ (((u ^ (0 : ℝ) : ℝ) : ℂ) * ((u : ℂ) ^ ζ) ^ n)) =ᵐ[
          volume.restrict (Set.Ioc (0 : ℝ) 1)] fun u : ℝ ↦ (u : ℂ) ^ ((n : ℂ) * ζ) :=
        (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ by
          have hne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
          simp only [Real.rpow_zero, ofReal_one, one_mul, cpow_def_of_ne_zero hne, ←
              exp_natCast_mul]
          congr 1; ring
      refine ⟨(intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) hre_gt).1.congr
        hae.symm, ?_⟩
      rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hae,
        ← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl hre_gt)]
      have hne1 : (n : ℂ) * ζ + 1 ≠ 0 := by rw [add_comm]; exact one_add_natCast_mul_ne_zero hζ n
      rw [ofReal_one, one_cpow, ofReal_zero, zero_cpow hne1, sub_zero, one_div, add_comm]
  simpa [Real.rpow_zero] using (hasSum_eulerDifferentialInverse hζ hh hz).unique
    (hs.congr_fun fun _ ↦ by ring)

/-- Integral representation of `Complex.eulerDifferentialInverse ζ h` for `0 < ζ.re`. -/
theorem eulerDifferentialInverse_eq_integral {ζ : ℂ} (hζ : 0 < ζ.re) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eulerDifferentialInverse ζ h z = ∫ t in (0 : ℝ)..1, h ((t : ℂ) ^ ζ * z) :=
  eulerDifferentialInverse_eq_integral_of_re_nonneg hζ.le hh hz

/-- **Hallenbeck–Ruscheweyh integral representation** of `Complex.eulerDifferentialInverse`. -/
theorem eulerDifferentialInverse_ofReal_eq_integral {c : ℝ} (hc : 0 < c) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eulerDifferentialInverse (c : ℂ) h z =
      ((c⁻¹ : ℝ) : ℂ) * ∫ u in (0 : ℝ)..1, ((u ^ (c⁻¹ - 1) : ℝ) : ℂ) * h ((u : ℂ) * z) := by
  have hs := (hasSum_integral_Ioc_mul_taylor (α := c⁻¹ - 1) (by linarith [inv_pos.mpr hc])
    (ψ := fun u ↦ (u : ℂ)) (fun u hu ↦ by rw [norm_real, Real.norm_of_nonneg hu.1.le]; exact hu.2)
    hh hz (c := fun n ↦ ((c⁻¹ + (n : ℝ) : ℝ) : ℂ)⁻¹) fun n ↦ by
      have hexp : -1 < c⁻¹ - 1 + (n : ℝ) := by
        linarith [inv_pos.mpr hc, Nat.cast_nonneg (α := ℝ) n]
      have hae : (fun u : ℝ ↦ ((u ^ (c⁻¹ - 1) : ℝ) : ℂ) * (u : ℂ) ^ n) =ᵐ[
          volume.restrict (Set.Ioc (0 : ℝ) 1)]
          fun u : ℝ ↦ ((u ^ (c⁻¹ - 1 + (n : ℝ)) : ℝ) : ℂ) :=
        (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ by
          dsimp only; rw [Real.rpow_add hu.1, Real.rpow_natCast, ofReal_mul, ofReal_pow]
      refine ⟨(intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hexp).1.ofReal.congr
        hae.symm, ?_⟩
      rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hae,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_ofReal,
        integral_rpow (Or.inl hexp), Real.one_rpow,
        Real.zero_rpow (by linarith : c⁻¹ - 1 + (n : ℝ) + 1 ≠ 0), sub_zero]
      have hsub : c⁻¹ - 1 + (n : ℝ) + 1 = c⁻¹ + (n : ℝ) := by ring
      rw [hsub, one_div, ofReal_inv]).mul_left ((c⁻¹ : ℝ) : ℂ)
  have hζ : 0 ≤ (c : ℂ).re := by simp [hc.le]
  refine (hasSum_eulerDifferentialInverse hζ hh hz).unique (hs.congr_fun fun n ↦ ?_)
  have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have h1 : (c : ℂ)⁻¹ + (n : ℂ) ≠ 0 := by
    exact_mod_cast (show c⁻¹ + (n : ℝ) ≠ 0 by linarith [inv_pos.mpr hc, Nat.cast_nonneg (α := ℝ) n])
  push_cast; field_simp [hc_ne, h1, one_add_natCast_mul_ne_zero hζ n]

/-! ### Ponnusamy's first-order differential subordination lemma -/

/-- Ponnusamy's integral constant `ι(x) = ∫ t in (0 : ℝ)..1, (1 + t ^ x)⁻¹`. -/
def ponnusamyIota (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, (1 + t ^ x)⁻¹

/-- Definitional formula for `Complex.ponnusamyIota`. -/
theorem ponnusamyIota_def (x : ℝ) : ponnusamyIota x = ∫ t in (0 : ℝ)..1, (1 + t ^ x)⁻¹ := by rfl

/-- Evaluation of `Complex.ponnusamyIota` at `0`. -/
@[simp]
theorem ponnusamyIota_zero : ponnusamyIota 0 = 1 / 2 := by rw [ponnusamyIota_def]; simp; norm_num

private lemma continuousOn_inv_one_add_mul_rpow {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    ContinuousOn (fun t : ℝ ↦ (1 + r * t ^ x)⁻¹) (Set.Icc 0 1) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [Real.rpow_zero, mul_one]; exact continuousOn_const
  · exact (continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hx_pos.le))).inv₀ fun t ht h0 ↦ by
      dsimp only [Pi.add_apply, Pi.mul_apply, id] at h0
      linarith [mul_nonneg hr (Real.rpow_nonneg ht.1 x)]

private lemma integral_two_mul_inv_one_add_rpow_sub_one {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..1, (2 * (1 + t ^ x)⁻¹ - 1) = 2 * ponnusamyIota x - 1 := by
  have hi : IntervalIntegrable (fun t : ℝ ↦ (1 + t ^ x)⁻¹) volume 0 1 :=
    (by simpa using continuousOn_inv_one_add_mul_rpow zero_le_one hx :
      ContinuousOn (fun t : ℝ ↦ (1 + t ^ x)⁻¹) (Set.Icc 0 1)).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_sub (hi.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, ← ponnusamyIota_def]; simp

/-- `Complex.ponnusamyIota` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_ponnusamyIota : StrictMonoOn ponnusamyIota (Set.Ici 0) := by
  intro x hx y hy hxy; rw [ponnusamyIota_def, ponnusamyIota_def]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (by simpa using continuousOn_inv_one_add_mul_rpow zero_le_one hx)
    (by simpa using continuousOn_inv_one_add_mul_rpow zero_le_one hy)
    (fun t ht ↦ inv_anti₀ (by linarith [Real.rpow_pos_of_pos ht.1 y])
      (by linarith [Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 hxy.le]))
    ⟨1 / 2, by norm_num, inv_strictAnti₀ (by positivity)
      (by linarith [Real.rpow_lt_rpow_of_exponent_gt (x := 1 / 2) (by norm_num) (by norm_num) hxy])⟩

/-- Lower bound `1 / 2 ≤ ponnusamyIota x` for `0 ≤ x`. -/
theorem one_half_le_ponnusamyIota {x : ℝ} (hx : 0 ≤ x) : 1 / 2 ≤ ponnusamyIota x := by
  rw [← ponnusamyIota_zero]; exact strictMonoOn_ponnusamyIota.monotoneOn le_rfl hx hx

/-- Strict lower bound `1 / 2 < ponnusamyIota x` for `0 < x`. -/
theorem one_half_lt_ponnusamyIota {x : ℝ} (hx : 0 < x) : 1 / 2 < ponnusamyIota x := by
  rw [← ponnusamyIota_zero]; exact strictMonoOn_ponnusamyIota le_rfl hx.le hx

/-- Upper bound `ponnusamyIota x < 1` for `0 ≤ x`. -/
theorem ponnusamyIota_lt_one {x : ℝ} (hx : 0 ≤ x) : ponnusamyIota x < 1 := by
  rw [ponnusamyIota_def]
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (by simpa using continuousOn_inv_one_add_mul_rpow zero_le_one hx) continuousOn_const
    (fun t ht ↦ inv_le_one_of_one_le₀ (by linarith [Real.rpow_nonneg ht.1.le x]))
    ⟨1, Set.right_mem_Icc.mpr zero_le_one, by simp; norm_num⟩

private lemma intervalIntegrable_of_isNormalizedCaratheodory {h : ℂ → ℂ}
    (hh : IsNormalizedCaratheodory h) {ζ z : ℂ} (hζ : 0 ≤ ζ.re) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    IntervalIntegrable (fun t : ℝ ↦ h ((t : ℂ) ^ ζ * z)) volume 0 1 := by
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hh).1).1
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hw_le : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖(t : ℂ) ^ ζ * z‖ ≤ ‖z‖ := fun t ht ↦ by
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1]
    exact mul_le_of_le_one_left (norm_nonneg z) (Real.rpow_le_one ht.1.le ht.2 hζ)
  have hcont : ContinuousOn (fun t : ℝ ↦ h ((t : ℂ) ^ ζ * z)) (Set.Ioc 0 1) :=
    hh_diff.continuousOn.comp (((continuous_ofReal.continuousOn (s := Set.Ioc 0 1)).cpow_const
      fun _ ht ↦ Or.inl (by simp [ht.1])).mul continuousOn_const)
      fun t ht ↦ mem_ball_zero_iff.mpr ((hw_le t ht).trans_lt hz_lt)
  exact Integrable.mono' (integrableOn_const (C := (1 + ‖z‖) / (1 - ‖z‖)) (by simp) (by simp))
    (hcont.aestronglyMeasurable measurableSet_Ioc) ((ae_restrict_mem measurableSet_Ioc).mono
      fun t ht ↦ (hh.norm_le_one_add_div_one_sub
        (mem_ball_zero_iff.mpr ((hw_le t ht).trans_lt hz_lt))).trans (by
          rw [div_le_div_iff₀ (sub_pos.mpr ((hw_le t ht).trans_lt hz_lt)) (sub_pos.mpr hz_lt)]
          nlinarith [hw_le t ht]))

/-- **Ponnusamy's first-order differential subordination lemma** (Ponnusamy 1995). -/
theorem ponnusamy_differential_subordination {ρ : ℝ} (hρ : ρ < 1) {ζ : ℂ} (hζ : 0 ≤ ζ.re)
    {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, ρ < (p z + ζ * (z * deriv p z)).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ρ + (1 - ρ) * (2 * ponnusamyIota ζ.re - 1) < (p z).re := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  let c : ℂ := ((1 - ρ : ℝ) : ℂ)
  have h1ρ_ne : c ≠ 0 := ofReal_ne_zero.mpr h1ρ.ne'
  let q : ℂ → ℂ := fun w ↦ (p w - (ρ : ℂ)) / c
  let h : ℂ → ℂ := fun w ↦ (p w + ζ * (w * deriv p w) - (ρ : ℂ)) / c
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (hp.sub (differentiableOn_const _)).div_const c
  have hq_ode : ∀ w ∈ Metric.ball (0 : ℂ) 1, q w + ζ * (w * deriv q w) = h w := fun w hw ↦ by
    have hq_hd : HasDerivAt q (deriv p w / c) w :=
      ((hp.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.sub_const (ρ : ℂ)).div_const c
    rw [hq_hd.deriv]; dsimp [q, h]; field_simp [h1ρ_ne]; ring
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (hp.add ((differentiableOn_id.mul (hp.deriv isOpen_ball)).const_mul ζ)
      |>.sub (differentiableOn_const _)).div_const c
  have hh_disc : IsCaratheodoryOnDisc h := isCaratheodoryOnDisc_iff.mpr ⟨hh_diff, fun w hw ↦ by
    dsimp [h, c]; rw [div_ofReal_re, sub_re, ofReal_re]
    exact div_nonneg (sub_nonneg.mpr (hre w hw).le) h1ρ.le⟩
  have hh0 : h 0 = 1 := by
    dsimp [h, c]; rw [hp0, zero_mul, mul_zero, add_zero, ← ofReal_one, ← ofReal_sub]
    exact div_self h1ρ_ne
  have hh_cara : IsNormalizedCaratheodory h := isNormalizedCaratheodory_iff.mpr ⟨hh_disc, hh0⟩
  have hint_h := intervalIntegrable_of_isNormalizedCaratheodory hh_cara hζ hz
  have hre_qz : (q z).re = ∫ t in (0 : ℝ)..1, (h ((t : ℂ) ^ ζ * z)).re := by
    rw [(eqOn_eulerDifferentialInverse_of_eq hζ hq_diff hq_ode hz).trans
      (eulerDifferentialInverse_eq_integral_of_re_nonneg hζ hh_diff hz)]
    exact (reCLM.intervalIntegral_comp_comm hint_h).symm
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let φ₂ : ℝ → ℝ := fun t ↦ 2 * (1 + ‖z‖ * t ^ ζ.re)⁻¹ - 1
  have hc₂ : ContinuousOn φ₂ (Set.Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_inv_one_add_mul_rpow (norm_nonneg z) hζ)).sub
      continuousOn_const
  have hlt_φ : 2 * ponnusamyIota ζ.re - 1 < ∫ t in (0 : ℝ)..1, φ₂ t := by
    rw [← integral_two_mul_inv_one_add_rpow_sub_one hζ]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      ((continuousOn_const.mul (by simpa using continuousOn_inv_one_add_mul_rpow zero_le_one hζ)
        ).sub continuousOn_const) hc₂
      (fun t ht ↦ by
        have hp_pos : 0 < t ^ ζ.re := Real.rpow_pos_of_pos ht.1 ζ.re
        have hle : 1 + ‖z‖ * t ^ ζ.re ≤ 1 + t ^ ζ.re := by nlinarith
        linarith [inv_anti₀ (by positivity : 0 < 1 + ‖z‖ * t ^ ζ.re) hle])
      ⟨1 / 2, by norm_num, by
        have hp_pos : 0 < (1 / 2 : ℝ) ^ ζ.re := Real.rpow_pos_of_pos (by norm_num) ζ.re
        have hlt : 1 + ‖z‖ * (1 / 2 : ℝ) ^ ζ.re < 1 + (1 / 2 : ℝ) ^ ζ.re := by nlinarith
        linarith [inv_strictAnti₀ (by positivity : 0 < 1 + ‖z‖ * (1 / 2 : ℝ) ^ ζ.re) hlt]⟩
  have hle_h : ∫ t in (0 : ℝ)..1, φ₂ t ≤ ∫ t in (0 : ℝ)..1, (h ((t : ℂ) ^ ζ * z)).re := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact integral_mono_ae (hc₂.intervalIntegrable_of_Icc zero_le_one).1
      (reCLM.integrable_comp hint_h.1) ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        have hw_norm : ‖(t : ℂ) ^ ζ * z‖ = ‖z‖ * t ^ ζ.re := by
          rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, mul_comm]
        have hw_ball : (t : ℂ) ^ ζ * z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
          (hw_norm.trans_lt ((mul_le_of_le_one_right (norm_nonneg z)
            (Real.rpow_le_one ht.1.le ht.2 hζ)).trans_lt hz_lt))
        have hharn := hh_disc.re_zero_mul_one_sub_div_one_add_le_re hw_ball
        rw [hh0, one_re, one_mul, hw_norm] at hharn
        have hden : 1 + ‖z‖ * t ^ ζ.re ≠ 0 := by
          linarith [mul_nonneg (norm_nonneg z) (Real.rpow_nonneg ht.1.le ζ.re)]
        exact (show φ₂ t = (1 - ‖z‖ * t ^ ζ.re) / (1 + ‖z‖ * t ^ ζ.re) by
          dsimp [φ₂]; field_simp [hden]; ring).trans_le hharn)
  have hqz_re : (q z).re = ((p z).re - ρ) / (1 - ρ) := by
    dsimp [q, c]; rw [div_ofReal_re, sub_re, ofReal_re]
  have hq_gt : 2 * ponnusamyIota ζ.re - 1 < ((p z).re - ρ) / (1 - ρ) := by linarith
  rw [lt_div_iff₀ h1ρ] at hq_gt; linarith

/-- Carathéodory-class specialization of `Complex.ponnusamy_differential_subordination`. -/
theorem IsNormalizedCaratheodory.re_gt_ponnusamy {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {ζ : ℂ} (hζ : 0 ≤ ζ.re) {ρ : ℝ} (hρ : ρ < 1)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, ρ < (p z + ζ * (z * deriv p z)).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ρ + (1 - ρ) * (2 * ponnusamyIota ζ.re - 1) < (p z).re :=
  let ⟨hp_disc, hp0⟩ := isNormalizedCaratheodory_iff.mp hp
  ponnusamy_differential_subordination hρ hζ (isCaratheodoryOnDisc_iff.mp hp_disc).1 hp0 hre hz

/-- Radial boundary sharpness of `Complex.ponnusamy_differential_subordination` along `-r → -1`. -/
theorem tendsto_re_eulerDifferentialInverse_neg_ponnusamy {ρ x : ℝ} (hρ : ρ < 1) (hx : 0 ≤ x) :
    let H : ℂ → ℂ := fun z ↦ (ρ : ℂ) + ((1 - ρ : ℝ) : ℂ) * cayleyCaratheodoryKernel z
    let q : ℂ → ℂ := eulerDifferentialInverse (x : ℂ) H
    DifferentiableOn ℂ q (Metric.ball 0 1) ∧ q 0 = 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ρ < (q z + (x : ℂ) * (z * deriv q z)).re) ∧
      Tendsto (fun r : ℝ ↦ (q (-(r : ℂ))).re) (𝓝[<] 1)
        (𝓝 (ρ + (1 - ρ) * (2 * ponnusamyIota x - 1))) := by
  intro H q
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hK_cara := isNormalizedCaratheodory_cayleyCaratheodoryKernel
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) := (differentiableOn_const _).add
    (((isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hK_cara).1).1).const_mul _)
  have hx_re : 0 ≤ (x : ℂ).re := by simp [hx]
  have hq0 : q 0 = 1 := by
    dsimp [q, H]; rw [eulerDifferentialInverse_zero, cayleyCaratheodoryKernel_zero, mul_one,
      ← ofReal_add]; simp
  refine ⟨differentiableOn_eulerDifferentialInverse hx_re hH_diff, hq0, fun z hz ↦ ?_, ?_⟩
  · rw [eulerDifferentialInverse_add_mul_deriv hx_re hH_diff hz]
    simp only [H, add_re, ofReal_re, re_ofReal_mul]; linarith [mul_pos h1ρ (hK_cara.re_pos hz)]
  · let g : ℝ → ℝ → ℝ := fun r t ↦ ρ + (1 - ρ) * (2 * (1 + r * t ^ x)⁻¹ - 1)
    have hq_eval : ∀ r ∈ Set.Ioo (0 : ℝ) 1, (q (-(r : ℂ))).re = ∫ t in (0 : ℝ)..1, g r t := by
      intro r hr
      have hr_ball : -(r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_neg, norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
      have hint_H : IntervalIntegrable (fun t : ℝ ↦ H ((t : ℂ) ^ (x : ℂ) * -(r : ℂ)))
          volume 0 1 := intervalIntegrable_const.add
        ((intervalIntegrable_of_isNormalizedCaratheodory hK_cara hx_re hr_ball).const_mul _)
      change reCLM (eulerDifferentialInverse (x : ℂ) H (-(r : ℂ))) = _
      rw [eulerDifferentialInverse_eq_integral_of_re_nonneg hx_re hH_diff hr_ball,
        ← reCLM.intervalIntegral_comp_comm hint_H,
        intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have harg : (t : ℂ) ^ (x : ℂ) * -(r : ℂ) = -(((r * t ^ x : ℝ)) : ℂ) := by
        rw [← ofReal_cpow ht.1.le x, ofReal_mul]; ring
      have hrt0 : 0 ≤ r * t ^ x := mul_nonneg hr.1.le (Real.rpow_nonneg ht.1.le x)
      have hrt1 : r * t ^ x < 1 :=
        (mul_le_of_le_one_right hr.1.le (Real.rpow_le_one ht.1.le ht.2 hx)).trans_lt hr.2
      have hden : 1 + r * t ^ x ≠ 0 := by linarith
      simp only [H, g, reCLM_apply, harg, add_re, ofReal_re, re_ofReal_mul,
        cayleyCaratheodoryKernel_apply, re_one_add_div_one_sub_neg_ofReal hrt0 hrt1]
      congr 2; field_simp [hden]; ring
    have htend : Tendsto (fun r : ℝ ↦ ∫ t in (0 : ℝ)..1, g r t) (𝓝[<] 1)
        (𝓝 (∫ t in (0 : ℝ)..1, g 1 t)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ |ρ| + (1 - ρ)) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; rw [uIoc_of_le zero_le_one]
        exact ((continuousOn_const.add (continuousOn_const.mul ((continuousOn_const.mul
          (continuousOn_inv_one_add_mul_rpow hr.1.le hx)).sub continuousOn_const))).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; filter_upwards with t ht
        rw [uIoc_of_le zero_le_one] at ht
        have hinv0 : 0 ≤ (1 + r * t ^ x)⁻¹ :=
          inv_nonneg.mpr (by linarith [mul_nonneg hr.1.le (Real.rpow_nonneg ht.1.le x)])
        have hinv1 : (1 + r * t ^ x)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [mul_nonneg hr.1.le (Real.rpow_nonneg ht.1.le x)])
        have hfrac : |2 * (1 + r * t ^ x)⁻¹ - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs]; dsimp only [g]
        calc |ρ + (1 - ρ) * (2 * (1 + r * t ^ x)⁻¹ - 1)|
            ≤ |ρ| + |(1 - ρ) * (2 * (1 + r * t ^ x)⁻¹ - 1)| := abs_add_le _ _
          _ = |ρ| + (1 - ρ) * |2 * (1 + r * t ^ x)⁻¹ - 1| := by rw [abs_mul, abs_of_pos h1ρ]
          _ ≤ |ρ| + (1 - ρ) * 1 := by gcongr
          _ = |ρ| + (1 - ρ) := by ring
      · filter_upwards with t ht; rw [uIoc_of_le zero_le_one] at ht
        have hpos_t : 0 < 1 + 1 * t ^ x := by linarith [Real.rpow_pos_of_pos ht.1 x]
        exact (continuousAt_const.add (continuousAt_const.mul ((continuousAt_const.mul
          ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀ hpos_t.ne')
          ).sub continuousAt_const))).continuousWithinAt.tendsto
    have hg₁_int : ∫ t in (0 : ℝ)..1, g 1 t = ρ + (1 - ρ) * (2 * ponnusamyIota x - 1) := by
      have hi : IntervalIntegrable (fun t : ℝ ↦ 2 * (1 + t ^ x)⁻¹ - 1) volume 0 1 :=
        (((by simpa using continuousOn_inv_one_add_mul_rpow zero_le_one hx :
          ContinuousOn (fun t : ℝ ↦ (1 + t ^ x)⁻¹) (Set.Icc 0 1)).intervalIntegrable_of_Icc
          zero_le_one).const_mul 2).sub intervalIntegrable_const
      dsimp [g]; simp only [one_mul]
      rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul (1 - ρ)),
        intervalIntegral.integral_const_mul, integral_two_mul_inv_one_add_rpow_sub_one hx]; simp
    rw [hg₁_int] at htend
    exact htend.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT zero_lt_one)
      fun r hr ↦ (hq_eval r hr).symm)

/-! ### Generalized Bernardi–Libera–Livingston integral operator -/

/-- The generalized Bernardi–Libera–Livingston integral operator on `ℂ`. -/
def bernardiOp (σ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((σ + 1 : ℝ) : ℂ) * ∫ u in (0 : ℝ)..1, ((u ^ (σ - 1) : ℝ) : ℂ) * f ((u : ℂ) * z)

/-- Unapplied function-level formula for `Complex.bernardiOp`. -/
theorem bernardiOp_def (σ : ℝ) (f : ℂ → ℂ) :
    bernardiOp σ f = fun z ↦
      ((σ + 1 : ℝ) : ℂ) * ∫ u in (0 : ℝ)..1, ((u ^ (σ - 1) : ℝ) : ℂ) * f ((u : ℂ) * z) := by rfl

/-- Pointwise evaluation formula for `Complex.bernardiOp`. -/
@[simp, grind =]
theorem bernardiOp_apply (σ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    bernardiOp σ f z =
      ((σ + 1 : ℝ) : ℂ) * ∫ u in (0 : ℝ)..1, ((u ^ (σ - 1) : ℝ) : ℂ) * f ((u : ℂ) * z) := by rfl

/-- If `f 0 = 0`, then `bernardiOp σ f 0 = 0`. -/
theorem bernardiOp_zero (σ : ℝ) {f : ℂ → ℂ} (hf0 : f 0 = 0) :
    bernardiOp σ f 0 = 0 := by simp [bernardiOp_apply, hf0]

private lemma differentiableOn_dslope_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
  (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf

private lemma mul_dslope_zero_eq {f : ℂ → ℂ} (hf0 : f 0 = 0) (w : ℂ) :
    w * dslope f 0 w = f w := by simpa [hf0] using sub_smul_dslope f 0 w

private lemma bernardiOp_eq_mul_eulerDifferentialInverse_dslope {σ : ℝ} (hσ : -1 < σ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bernardiOp σ f z = z * eulerDifferentialInverse (((σ + 1)⁻¹ : ℝ) : ℂ) (dslope f 0) z := by
  have heuler := eulerDifferentialInverse_ofReal_eq_integral
    (inv_pos.mpr (by linarith) : 0 < (σ + 1)⁻¹) (differentiableOn_dslope_ball hf) hz
  rw [inv_inv] at heuler; rw [bernardiOp_apply, heuler]
  have heq_Ioc : Set.EqOn (fun u : ℝ ↦ ((u ^ (σ - 1) : ℝ) : ℂ) * f ((u : ℂ) * z))
      (fun u : ℝ ↦ z * (((u ^ σ : ℝ) : ℂ) * dslope f 0 ((u : ℂ) * z))) (Set.Ioc 0 1) := by
    intro u hu; dsimp only
    have hpow : u ^ (σ - 1) * u = u ^ σ := by
      simpa [Real.rpow_one, sub_add_cancel] using (Real.rpow_add hu.1 (σ - 1) 1).symm
    rw [← mul_dslope_zero_eq hf0 ((u : ℂ) * z)]
    calc ((u ^ (σ - 1) : ℝ) : ℂ) * (((u : ℂ) * z) * dslope f 0 ((u : ℂ) * z))
        = z * ((((u ^ (σ - 1) * u : ℝ)) : ℂ) * dslope f 0 ((u : ℂ) * z)) := by push_cast; ring
      _ = z * (((u ^ σ : ℝ) : ℂ) * dslope f 0 ((u : ℂ) * z)) := by rw [hpow]
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc heq_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one, add_sub_cancel_right]; ring

private lemma taylorCoeffZero_dslope_eq_succ {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) (n : ℕ) :
    taylorCoeffZero (dslope f 0) n = taylorCoeffZero f (n + 1) := by
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | m + 1 => taylorCoeffZero (dslope f 0) m
  have hsum_f : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (f z) := fun z hz ↦ by
    rw [← mul_dslope_zero_eq hf0 z]
    have hm : HasSum (fun m : ℕ ↦ taylorCoeffZero (dslope f 0) m * z ^ (m + 1))
        (z * dslope f 0 z) := ((hasSum_taylorCoeffZero_mul_pow (differentiableOn_dslope_ball hf)
      hz).mul_left z).congr_fun fun _ ↦ by rw [pow_succ]; ring
    exact (hasSum_nat_add_iff' 1).mp (by simpa [a] using hm)
  exact (taylorCoeffZero_eq_of_hasSum_on_ball hsum_f (n + 1)).symm

/-- Convergent power series of `Complex.bernardiOp σ f` on `Metric.ball 0 1` (`-1 < σ`). -/
theorem hasSum_bernardiOp {σ : ℝ} (hσ : -1 < σ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
      (((σ + 1) / (σ + (n + 1 : ℝ)) : ℝ) : ℂ) * taylorCoeffZero f (n + 1) * z ^ (n + 1))
      (bernardiOp σ f z) := by
  have hσ1 : 0 < σ + 1 := by linarith
  have hζ : 0 ≤ (((σ + 1)⁻¹ : ℝ) : ℂ).re := by rw [ofReal_re]; positivity
  rw [bernardiOp_eq_mul_eulerDifferentialInverse_dslope hσ hf hf0 hz]
  refine ((hasSum_eulerDifferentialInverse hζ (differentiableOn_dslope_ball hf) hz).mul_left
    z).congr_fun fun n ↦ ?_
  rw [taylorCoeffZero_dslope_eq_succ hf hf0 n, pow_succ]
  have hcoeff : (((σ + 1) / (σ + (n + 1 : ℝ)) : ℝ) : ℂ) =
      (1 + (n : ℂ) * (((σ + 1)⁻¹ : ℝ) : ℂ))⁻¹ := by
    have hden : 1 + (σ : ℂ) + (n : ℂ) ≠ 0 := by
      exact_mod_cast (show 1 + σ + (n : ℝ) ≠ 0 by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hσc : (σ : ℂ) + 1 ≠ 0 := by exact_mod_cast hσ1.ne'
    push_cast; field_simp [hden, hσc]; ring
  rw [hcoeff, div_eq_mul_inv]; ring

/-- Holomorphicity of `Complex.bernardiOp σ f` on `Metric.ball 0 1` when `-1 < σ` and `f 0 = 0`. -/
theorem differentiableOn_bernardiOp {σ : ℝ} (hσ : -1 < σ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) :
    DifferentiableOn ℂ (bernardiOp σ f) (Metric.ball 0 1) := by
  have hζ : 0 ≤ (((σ + 1)⁻¹ : ℝ) : ℂ).re := by rw [ofReal_re]; exact inv_nonneg.mpr (by linarith)
  exact (differentiableOn_id.mul
    (differentiableOn_eulerDifferentialInverse hζ (differentiableOn_dslope_ball hf))).congr
    fun _ hz ↦ bernardiOp_eq_mul_eulerDifferentialInverse_dslope hσ hf hf0 hz

/-- Zeroth Taylor coefficient of `Complex.bernardiOp σ f` when `f 0 = 0`. -/
theorem taylorCoeffZero_bernardiOp_zero (σ : ℝ) {f : ℂ → ℂ} (hf0 : f 0 = 0) :
    taylorCoeffZero (bernardiOp σ f) 0 = 0 := by
  rw [taylorCoeffZero_zero, bernardiOp_zero σ hf0]

/-- `(n + 1)`-th Taylor coefficient of `Complex.bernardiOp σ f` for `-1 < σ`. -/
theorem taylorCoeffZero_bernardiOp_succ {σ : ℝ} (hσ : -1 < σ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) (n : ℕ) :
    taylorCoeffZero (bernardiOp σ f) (n + 1) =
      (((σ + 1) / (σ + (n + 1 : ℝ)) : ℝ) : ℂ) * taylorCoeffZero f (n + 1) := by
  let a : ℕ → ℂ := fun k ↦ match k with
    | 0 => 0
    | m + 1 => (((σ + 1) / (σ + (m + 1 : ℝ)) : ℝ) : ℂ) * taylorCoeffZero f (m + 1)
  exact taylorCoeffZero_eq_of_hasSum_on_ball (a := a)
    (fun z hz ↦ (hasSum_nat_add_iff' 1).mp (by simpa [a] using hasSum_bernardiOp hσ hf hf0 hz))
    (n + 1)

/-- `Complex.bernardiOp σ` preserves `Complex.IsNormalizedAnalytic` when `-1 < σ`. -/
theorem IsNormalizedAnalytic.bernardiOp {σ : ℝ} (hσ : -1 < σ) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) : IsNormalizedAnalytic (Complex.bernardiOp σ f) := by
  rw [isNormalizedAnalytic_iff]
  refine ⟨differentiableOn_bernardiOp hσ hf.differentiableOn hf.map_zero,
    bernardiOp_zero σ hf.map_zero, ?_⟩
  rw [← taylorCoeffZero_one, taylorCoeffZero_bernardiOp_succ hσ hf.differentiableOn hf.map_zero 0,
    Nat.cast_zero, zero_add, div_self (by linarith : σ + 1 ≠ 0), ofReal_one, one_mul,
    taylorCoeffZero_one, hf.deriv_zero]

/-- First-order differential recurrence for `Complex.bernardiOp` on `Metric.ball 0 1`. -/
theorem mul_deriv_bernardiOp_eq {σ : ℝ} (hσ : -1 < σ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv (bernardiOp σ f) z = ((σ + 1 : ℝ) : ℂ) * f z - (σ : ℂ) * bernardiOp σ f z := by
  have hσ1 : 0 < σ + 1 := by linarith
  let c : ℂ := (((σ + 1)⁻¹ : ℝ) : ℂ)
  have hζ : 0 ≤ c.re := by change 0 ≤ (((σ + 1)⁻¹ : ℝ) : ℂ).re; rw [ofReal_re]; positivity
  let Q : ℂ → ℂ := eulerDifferentialInverse c (dslope f 0)
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 1) :=
    differentiableOn_eulerDifferentialInverse hζ (differentiableOn_dslope_ball hf)
  have heq : Set.EqOn (bernardiOp σ f) (fun w ↦ w * Q w) (Metric.ball 0 1) :=
    fun _ hw ↦ bernardiOp_eq_mul_eulerDifferentialInverse_dslope hσ hf hf0 hw
  have hderiv_eq : deriv (bernardiOp σ f) z = Q z + z * deriv Q z := by
    rw [(heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    exact (((hasDerivAt_id z).mul
      (hQ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).congr_deriv
      (by dsimp only [id]; ring)).deriv
  have hc_mul : ((σ : ℂ) + 1) * c = 1 := by dsimp [c]; exact_mod_cast mul_inv_cancel₀ hσ1.ne'
  rw [hderiv_eq, heq hz, ← mul_dslope_zero_eq hf0 z,
    ← eulerDifferentialInverse_add_mul_deriv hζ (differentiableOn_dslope_ball hf) hz]
  push_cast; linear_combination -(z ^ 2 * deriv Q z) * hc_mul

/-- Slit-plane contour-integral representation of `Complex.bernardiOp σ f z`. -/
theorem bernardiOp_eq_slitPlane_integral (σ : ℝ) (f : ℂ → ℂ) {z : ℂ}
    (hz_slit : z ∈ Complex.slitPlane) :
    bernardiOp σ f z = (((σ + 1 : ℝ) : ℂ) / z ^ (σ : ℂ)) *
      ∫ u in (0 : ℝ)..1, ((u : ℂ) * z) ^ ((σ : ℂ) - 1) * f ((u : ℂ) * z) * z := by
  have hz_ne : z ≠ 0 := slitPlane_ne_zero hz_slit
  have hzpow_ne : z ^ (σ : ℂ) ≠ 0 := fun h0 ↦ hz_ne ((cpow_eq_zero_iff z (σ : ℂ)).mp h0).1
  have heq_Ioc : Set.EqOn (fun u : ℝ ↦ ((u : ℂ) * z) ^ ((σ : ℂ) - 1) * f ((u : ℂ) * z) * z)
      (fun u : ℝ ↦ z ^ (σ : ℂ) * (((u ^ (σ - 1) : ℝ) : ℂ) * f ((u : ℂ) * z))) (Set.Ioc 0 1) := by
    intro u hu; dsimp only; have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
    have hlog : Complex.log ((u : ℂ) * z) = Complex.log (u : ℂ) + Complex.log z := by
      refine Complex.ext ?_ ?_
      · rw [log_re, add_re, log_re, log_re, norm_mul]
        exact Real.log_mul (norm_ne_zero_iff.mpr hu_ne) (norm_ne_zero_iff.mpr hz_ne)
      · rw [log_im, add_im, log_im, log_im, arg_ofReal_mul hu.1 z,
          arg_ofReal_of_nonneg hu.1.le, zero_add]
    have hmul_cpow : ((u : ℂ) * z) ^ ((σ : ℂ) - 1) =
        ((u ^ (σ - 1) : ℝ) : ℂ) * z ^ ((σ : ℂ) - 1) := by
      rw [cpow_def_of_ne_zero (mul_ne_zero hu_ne hz_ne), hlog, add_mul, exp_add,
        ← cpow_def_of_ne_zero hu_ne, ← cpow_def_of_ne_zero hz_ne, ofReal_cpow hu.1.le (σ - 1),
        ofReal_sub, ofReal_one]
    have hz_cpow : z ^ ((σ : ℂ) - 1) * z = z ^ (σ : ℂ) := by
      simpa [cpow_one, sub_add_cancel] using (cpow_add (σ - 1 : ℂ) 1 hz_ne).symm
    rw [hmul_cpow]; linear_combination (((u ^ (σ - 1) : ℝ) : ℂ) * f ((u : ℂ) * z)) * hz_cpow
  rw [bernardiOp_apply, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc heq_Ioc, integral_const_mul,
    ← mul_assoc, div_mul_cancel₀ _ hzpow_ne]

/-- Positive-real interval-integral formula for `Complex.bernardiOp σ f x` (`x ∈ Ioo 0 1`). -/
theorem bernardiOp_ofReal_eq_intervalIntegral (σ : ℝ) (f : ℂ → ℂ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : bernardiOp σ f (x : ℂ) =
      (((σ + 1) / x ^ σ : ℝ) : ℂ) * ∫ t in (0 : ℝ)..x, ((t ^ (σ - 1) : ℝ) : ℂ) * f (t : ℂ) := by
  have hx_pos : 0 < x := hx.1
  let g : ℝ → ℂ := fun t ↦ ((t ^ (σ - 1) : ℝ) : ℂ) * f (t : ℂ)
  have hsub := intervalIntegral.integral_comp_mul_right g hx_pos.ne' (a := 0) (b := 1)
  rw [zero_mul, one_mul, real_smul, ofReal_inv] at hsub
  have heq_Ioc : Set.EqOn (fun u : ℝ ↦ g (u * x))
      (fun u : ℝ ↦ ((x ^ (σ - 1) : ℝ) : ℂ) * (((u ^ (σ - 1) : ℝ) : ℂ) * f ((u : ℂ) * (x : ℂ))))
      (Set.Ioc 0 1) := fun u hu ↦ by
    dsimp [g]; rw [Real.mul_rpow hu.1.le hx_pos.le, ofReal_mul, ofReal_mul]; ring
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc heq_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one] at hsub
  have hx_alg : (x : ℂ) * ((x ^ (σ - 1) : ℝ) : ℂ) = ((x ^ σ : ℝ) : ℂ) := by
    rw [← ofReal_mul]; congr 1
    simpa [Real.rpow_one, add_sub_cancel] using (Real.rpow_add hx_pos 1 (σ - 1)).symm
  have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx_pos.ne'
  have hxpow_ne : ((x ^ σ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx_pos σ).ne'
  have hmul : ((x ^ σ : ℝ) : ℂ) *
      ∫ u in (0 : ℝ)..1, ((u ^ (σ - 1) : ℝ) : ℂ) * f ((u : ℂ) * (x : ℂ)) = ∫ t in (0 : ℝ)..x, g t :=
    by rw [← hx_alg, mul_assoc, hsub, ← mul_assoc, mul_inv_cancel₀ hx_ne, one_mul]
  rw [bernardiOp_apply, show ∫ u in (0 : ℝ)..1, ((u ^ (σ - 1) : ℝ) : ℂ) * f ((u : ℂ) * (x : ℂ)) =
      (((x ^ σ : ℝ) : ℂ))⁻¹ * ∫ t in (0 : ℝ)..x, g t by rw [← hmul, inv_mul_cancel_left₀ hxpow_ne]]
  push_cast; ring

end Complex
