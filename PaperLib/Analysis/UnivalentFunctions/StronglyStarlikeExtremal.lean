module

public import PaperLib.Analysis.UnivalentFunctions.StronglyStarlike
public import Mathlib.Analysis.Complex.HasPrimitives

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit Extremal Functions, Thresholds, and Fifth Coefficients for Strongly Starlike Maps

Constructs the explicit integral representations of the standard asymmetric and symmetric strongly
starlike extremal mappings $f_{\mathrm{ext},1}, f_{\mathrm{ext},2} \in \mathcal{S}^*_\alpha$
associated with the Carathéodory kernels $(1 + z) / (1 - z)$ and $(1 + z^2) / (1 - z^2)$, extends
the Carathéodory-power Taylor expansion `Complex.taylorCoeffZero` to order five, evaluates the
first five Taylor coefficients of both extremals in closed form, and defines the exact polynomial
roots and piecewise bounds appearing in third-order Hankel determinant and fourth/fifth coefficient
theory for $\mathcal{S}^*_\alpha$.

## Main declarations

- `Complex.stronglyStarlikeSymKernel`, `Complex.isNormalizedCaratheodory_stronglyStarlikeSymKernel`:
  the even Carathéodory kernel `(1 + z ^ 2) / (1 - z ^ 2)` and its first four Taylor coefficients.
- `Complex.stronglyStarlikeIntegralKernel`: constructive wedge-integral realization
  $z \exp(\int_0^z (p(t)^\alpha - 1)\,dt / t)$ solving $z f'(z) / f(z) = p(z)^\alpha$ on the unit
  disc, proved equal to the radial line integral and belonging to
  `Complex.IsStronglyStarlikeOfOrder`.
- `Complex.stronglyStarlikeAsymExtremal`, `Complex.stronglyStarlikeSymExtremal`: the explicit
  asymmetric and symmetric extremal maps of $\mathcal{S}^*_\alpha$, with membership and
  closed-form Taylor coefficients $a_2, a_3, a_4, a_5$.
- `Complex.taylorCoeffZero_five_of_stronglyStarlike_cpow`: fifth-order Taylor coefficient formula
  for `logDerivNormalized f z = p(z) ^ α`.
- `Complex.choAlphaZero`, `Complex.stronglyStarlikeThirdHankelBound`,
  `Complex.stronglyStarlikeFourthCoeffBound`, `Complex.aliSinghAlphaOne`,
  `Complex.aliSinghAlphaTwo`: threshold constants and sharp piecewise bounds with uniqueness,
  interval enclosures, and continuity at the transition points.

## References

* Pradip Das, Nabadwip Sarkar, *Directional Coefficient Inequalities for Strongly Starlike
  Mappings in Complex Banach Spaces*, arXiv:2610.20849 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped Interval

namespace Complex

/-! ### Even and asymmetric Carathéodory kernels and explicit integral realization -/

section ExtremalKernels

/-- The even Carathéodory kernel $p_2(z) = (1 + z^2) / (1 - z^2)$ on the open unit disc. -/
noncomputable def stronglyStarlikeSymKernel (z : ℂ) : ℂ :=
  (1 + z ^ 2) / (1 - z ^ 2)

/-- Definitional unfolding of `Complex.stronglyStarlikeSymKernel`. -/
theorem stronglyStarlikeSymKernel_def :
    stronglyStarlikeSymKernel = fun z ↦ (1 + z ^ 2) / (1 - z ^ 2) := by
  ext z
  rw [stronglyStarlikeSymKernel]

@[simp, grind =]
theorem stronglyStarlikeSymKernel_apply (z : ℂ) :
    stronglyStarlikeSymKernel z = (1 + z ^ 2) / (1 - z ^ 2) := by
  rw [stronglyStarlikeSymKernel]

/-- The even kernel $p_2(z) = (1 + z^2) / (1 - z^2)$ belongs to
`Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_stronglyStarlikeSymKernel :
    IsNormalizedCaratheodory stronglyStarlikeSymKernel := by
  refine isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ cayleyCaratheodoryKernel (z ^ 2))
        (Metric.ball 0 1) := by
      have hK := (isCaratheodoryOnDisc_iff.mp
        (isNormalizedCaratheodory_iff.mp isNormalizedCaratheodory_cayleyCaratheodoryKernel).1).1
      refine hK.comp (differentiableOn_id.pow 2) fun z hz ↦ ?_
      rw [mem_ball_zero_iff, norm_pow]
      have hz' := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    refine hdiff.congr fun z _ ↦ ?_
    simp [stronglyStarlikeSymKernel, cayleyCaratheodoryKernel_apply]
  · intro z hz
    have hK := isNormalizedCaratheodory_cayleyCaratheodoryKernel
    have hz2 : z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]
      have hz' := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    simpa [stronglyStarlikeSymKernel, cayleyCaratheodoryKernel_apply] using (hK.re_pos hz2).le
  · simp [stronglyStarlikeSymKernel]

/-- The first four nonconstant Taylor coefficients of `Complex.cayleyCaratheodoryKernel`
at `0` are all `2`. -/
theorem taylorCoeffZero_cayleyCaratheodoryKernel_one_to_four :
    taylorCoeffZero cayleyCaratheodoryKernel 1 = 2 ∧
      taylorCoeffZero cayleyCaratheodoryKernel 2 = 2 ∧
      taylorCoeffZero cayleyCaratheodoryKernel 3 = 2 ∧
      taylorCoeffZero cayleyCaratheodoryKernel 4 = 2 := by
  have h : ∀ n : ℕ, 1 ≤ n → taylorCoeffZero cayleyCaratheodoryKernel n = 2 := fun n hn ↦ by
    rw [taylorCoeffZero_def]
    exact iteratedDeriv_cayleyCaratheodoryKernel_zero hn
  exact ⟨h 1 le_rfl, h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩

/-- The first four nonconstant Taylor coefficients of `Complex.stronglyStarlikeSymKernel`
at `0` are `(0, 2, 0, 2)`. -/
theorem taylorCoeffZero_stronglyStarlikeSymKernel_one_to_four :
    taylorCoeffZero stronglyStarlikeSymKernel 1 = 0 ∧
      taylorCoeffZero stronglyStarlikeSymKernel 2 = 2 ∧
      taylorCoeffZero stronglyStarlikeSymKernel 3 = 0 ∧
      taylorCoeffZero stronglyStarlikeSymKernel 4 = 2 := by
  have hsym := isNormalizedCaratheodory_stronglyStarlikeSymKernel
  have hsym_diff : DifferentiableOn ℂ stronglyStarlikeSymKernel (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hsym).1).1
  have hsym_an : AnalyticAt ℂ stronglyStarlikeSymKernel 0 :=
    hsym_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hD_an : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z ^ 2) 0 := by fun_prop
  have hev : (fun z : ℂ ↦ (1 - z ^ 2) * stronglyStarlikeSymKernel z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 1 + z ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hz_ne : 1 - z ^ 2 ≠ 0 := by
      intro h0
      have h1 : z ^ 2 = 1 := by linear_combination -h0
      have hn : ‖z ^ 2‖ = 1 := by rw [h1, norm_one]
      rw [norm_pow] at hn
      have hz' := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    simp [stronglyStarlikeSymKernel_apply, mul_div_cancel₀ _ hz_ne]
  have h0 : taylorCoeffZero stronglyStarlikeSymKernel 0 = 1 := by
    simp [taylorCoeffZero_zero, stronglyStarlikeSymKernel_apply]
  have hD0 : (1 - (0 : ℂ) ^ 2) = 1 := by norm_num
  have hD_coeff : ∀ k : ℕ, taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 2) k =
      if k = 0 then 1 else if k = 2 then -1 else 0 := fun k ↦ by
    refine taylorCoeffZero_eq_of_hasSum_on_ball (f := fun z : ℂ ↦ 1 - z ^ 2)
      (a := fun m : ℕ ↦ if m = 0 then (1 : ℂ) else if m = 2 then -1 else 0) (fun z _ ↦ ?_) k
    have hfin : ∑ m ∈ Finset.range 3,
        (if m = 0 then (1 : ℂ) else if m = 2 then -1 else 0) * z ^ m = 1 - z ^ 2 := by
      simp [Finset.sum_range_succ]; ring
    rw [← hfin]
    refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
    simp only [Finset.mem_range, not_lt] at hm
    have hm0 : m ≠ 0 := by omega
    have hm2 : m ≠ 2 := by omega
    simp [hm0, hm2]
  have hN : ∀ n : ℕ, taylorCoeffZero (fun z : ℂ ↦ 1 + z ^ 2) n =
      if n = 0 then 1 else if n = 2 then 1 else 0 := fun n ↦ by
    refine taylorCoeffZero_eq_of_hasSum_on_ball (f := fun z : ℂ ↦ 1 + z ^ 2)
      (a := fun m : ℕ ↦ if m = 0 then (1 : ℂ) else if m = 2 then 1 else 0) (fun z _ ↦ ?_) n
    have hfin : ∑ m ∈ Finset.range 3,
        (if m = 0 then (1 : ℂ) else if m = 2 then 1 else 0) * z ^ m = 1 + z ^ 2 := by
      simp [Finset.sum_range_succ]
    rw [← hfin]
    refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
    simp only [Finset.mem_range, not_lt] at hm
    have hm0 : m ≠ 0 := by omega
    have hm2 : m ≠ 2 := by omega
    simp [hm0, hm2]
  have hrec := fun n ↦ taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hsym_an hD0 hev n
  have hc1 : taylorCoeffZero stronglyStarlikeSymKernel 1 = 0 := by
    have hr := hrec 1
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton, hN 1, hD_coeff 1] at hr
    simpa using hr
  have hc2 : taylorCoeffZero stronglyStarlikeSymKernel 2 = 2 := by
    have hr := hrec 2
    rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide), hN 2] at hr
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, hD_coeff, h0, hc1] at hr
    norm_num at hr
    linear_combination hr
  have hc3 : taylorCoeffZero stronglyStarlikeSymKernel 3 = 0 := by
    have hr := hrec 3
    rw [show Finset.Ico 1 (3 + 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), hN 3] at hr
    simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self,
      hD_coeff, h0, hc1, hc2] at hr
    norm_num at hr
    exact hr
  have hc4 : taylorCoeffZero stronglyStarlikeSymKernel 4 = 2 := by
    have hr := hrec 4
    rw [show Finset.Ico 1 (4 + 1) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), hN 4] at hr
    simp only [show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
      show (4 - 3 : ℕ) = 1 by rfl, Nat.sub_self, hD_coeff, h0, hc1, hc2, hc3] at hr
    norm_num at hr
    linear_combination hr
  exact ⟨hc1, hc2, hc3, hc4⟩

/-- Explicit wedge-integral realization solving $z f'(z) / f(z) = p(z)^\alpha$ on the open unit
disc:
$$f(z) = z \exp\!\left(\int_0^z \frac{p(t)^\alpha - 1}{t}\,dt\right),$$
using `Complex.wedgeIntegral` and `dslope (fun t ↦ p t ^ (α : ℂ)) 0`. -/
noncomputable def stronglyStarlikeIntegralKernel (p : ℂ → ℂ) (α : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp (Complex.wedgeIntegral 0 z (dslope (fun t ↦ p t ^ (α : ℂ)) 0))

/-- Definitional unfolding of `Complex.stronglyStarlikeIntegralKernel`. -/
theorem stronglyStarlikeIntegralKernel_def (p : ℂ → ℂ) (α : ℝ) :
    stronglyStarlikeIntegralKernel p α =
      fun z ↦ z * Complex.exp (Complex.wedgeIntegral 0 z (dslope (fun t ↦ p t ^ (α : ℂ)) 0)) := by
  ext z
  rw [stronglyStarlikeIntegralKernel]

@[simp, grind =]
theorem stronglyStarlikeIntegralKernel_apply (p : ℂ → ℂ) (α : ℝ) (z : ℂ) :
    stronglyStarlikeIntegralKernel p α z =
      z * Complex.exp (Complex.wedgeIntegral 0 z (dslope (fun t ↦ p t ^ (α : ℂ)) 0)) := by
  rw [stronglyStarlikeIntegralKernel]

private lemma cpow_caratheodory_dslope_diff {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    (α : ℝ) :
    DifferentiableOn ℂ (dslope (fun t ↦ p t ^ (α : ℂ)) 0) (Metric.ball 0 1) := by
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hu_diff : DifferentiableOn ℂ (fun t ↦ p t ^ (α : ℂ)) (Metric.ball 0 1) :=
    hp_diff.cpow_const fun t ht ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hp.re_pos ht))
  exact (_root_.Complex.differentiableOn_dslope
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hu_diff

private lemma stronglyStarlikeIntegralKernel_logDeriv {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) (α : ℝ) :
    let f := stronglyStarlikeIntegralKernel p α
    IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = p z ^ (α : ℂ) := by
  intro f
  let ψ : ℂ → ℂ := dslope (fun t ↦ p t ^ (α : ℂ)) 0
  let L : ℂ → ℂ := fun z ↦ Complex.wedgeIntegral 0 z ψ
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) := cpow_caratheodory_dslope_diff hp α
  have hL_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (ψ z) z := fun z hz ↦
    hψ_diff.isConservativeOn.hasDerivAt_wedgeIntegral hψ_diff.continuousOn hz
  have hL0 : L 0 = 0 := by simp [L, Complex.wedgeIntegral]
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hu0 : (p 0 ^ (α : ℂ)) = 1 := by simp [hp0]
  have hmul_ψ : ∀ z : ℂ, 1 + z * ψ z = p z ^ (α : ℂ) := fun z ↦ by
    have h1 := sub_smul_dslope (fun t ↦ p t ^ (α : ℂ)) 0 z
    rw [sub_zero, smul_eq_mul, hu0] at h1
    change z * ψ z = p z ^ (α : ℂ) - 1 at h1
    linear_combination h1
  have hf_eq : f = fun z ↦ z * Complex.exp (L z) := rfl
  have hf_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt f (Complex.exp (L z) * (1 + z * ψ z)) z := fun z hz ↦ by
    have hd : HasDerivAt (fun w ↦ w * Complex.exp (L w))
        (1 * Complex.exp (L z) + z * (Complex.exp (L z) * ψ z)) z :=
      (hasDerivAt_id z).mul (hL_deriv z hz).cexp
    exact hd.congr_deriv (by ring)
  have hf_norm : IsNormalizedAnalytic f := isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦ (hf_deriv z hz).differentiableAt.differentiableWithinAt,
      by simp [f],
      by rw [(hf_deriv 0 (mem_ball_self one_pos)).deriv]; simp [hL0]⟩
  have hds : Set.EqOn (dslope f 0) (fun z ↦ Complex.exp (L z)) (Metric.ball 0 1) := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; dsimp only; rw [hf_norm.dslope_zero, hL0, Complex.exp_zero]
    · rw [hf_norm.dslope_eq_div hz0, hf_eq]; simp [mul_div_cancel_left₀ _ hz0]
  have hdne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ by
    rw [hds hz]; exact Complex.exp_ne_zero _
  have hlog : ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = p z ^ (α : ℂ) := fun z hz ↦ by
    have hev : dslope f 0 =ᶠ[𝓝 z] fun w ↦ Complex.exp (L w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hds
    rw [logDerivNormalized_def, hds hz, hev.deriv_eq, (hL_deriv z hz).cexp.deriv,
      mul_comm (Complex.exp (L z)) (ψ z), ← mul_assoc,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
    exact hmul_ψ z
  exact ⟨hf_norm, hdne, hlog⟩

/-- Equivalence between the wedge-integral realization and the radial segment integral
$\int_0^1 z\, dslope(p^\alpha, 0)(t z)\, dt$ on `Metric.ball (0 : ℂ) 1`. -/
theorem stronglyStarlikeIntegralKernel_eq_radial_integral {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) (α : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    stronglyStarlikeIntegralKernel p α z =
      z * Complex.exp
        (∫ t in (0 : ℝ)..1, z * dslope (fun w ↦ p w ^ (α : ℂ)) 0 ((t : ℂ) * z)) := by
  let ψ : ℂ → ℂ := dslope (fun w ↦ p w ^ (α : ℂ)) 0
  let L : ℂ → ℂ := fun w ↦ Complex.wedgeIntegral 0 w ψ
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) := cpow_caratheodory_dslope_diff hp α
  have hL_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (ψ w) w := fun w hw ↦
    hψ_diff.isConservativeOn.hasDerivAt_wedgeIntegral hψ_diff.continuousOn hw
  have hL0 : L 0 = 0 := by simp [L, Complex.wedgeIntegral]
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hz' := mem_ball_zero_iff.mp hz
    have hmul : t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
    linarith
  have h_radial_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ L ((s : ℂ) * z)) (z * ψ ((t : ℂ) * z)) t := fun t ht ↦ by
    have hd_s : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      have hid := (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const z
      simpa [smul_eq_mul] using hid
    have hcomp := (hL_deriv ((t : ℂ) * z) (hmem t ht)).scomp t hd_s
    simp only [smul_eq_mul] at hcomp
    exact hcomp.congr_deriv (by rw [mul_comm])
  have hcont : ContinuousOn (fun t : ℝ ↦ z * ψ ((t : ℂ) * z)) (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_const.mul (hψ_diff.continuousOn.comp ?_ hmem)
    exact Complex.continuous_ofReal.continuousOn.mul continuousOn_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ h_radial_deriv t (by simpa using ht))
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  have hL_eq : ∫ t in (0 : ℝ)..1, z * ψ ((t : ℂ) * z) = L z := by
    simpa [hL0] using hint
  simp [stronglyStarlikeIntegralKernel_apply, L, ψ, hL_eq]

/-- Membership of `Complex.stronglyStarlikeIntegralKernel p α` in
`Complex.IsStronglyStarlikeOfOrder α` for `0 < α ≤ 1`. -/
theorem isStronglyStarlikeOfOrder_stronglyStarlikeIntegralKernel {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    IsStronglyStarlikeOfOrder α (stronglyStarlikeIntegralKernel p α) := by
  obtain ⟨hf_norm, hdne, hlog⟩ := stronglyStarlikeIntegralKernel_logDeriv hp α
  exact (isStronglyStarlikeOfOrder_iff_exists_caratheodory_cpow hα₀ hα₁).mpr
    ⟨hf_norm, hdne, p, hp, hlog⟩

/-- Exact Carathéodory-power log-derivative identity for
`Complex.stronglyStarlikeIntegralKernel p α` on `Metric.ball (0 : ℂ) 1`. -/
theorem logDerivNormalized_stronglyStarlikeIntegralKernel {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) (α : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivNormalized (stronglyStarlikeIntegralKernel p α) z = p z ^ (α : ℂ) :=
  (stronglyStarlikeIntegralKernel_logDeriv hp α).2.2 z hz

/-- The standard asymmetric strongly starlike extremal function $f_{\mathrm{ext},1}$ solving
$z f'(z) / f(z) = ((1 + z) / (1 - z))^\alpha$. -/
noncomputable def stronglyStarlikeAsymExtremal (α : ℝ) (z : ℂ) : ℂ :=
  stronglyStarlikeIntegralKernel cayleyCaratheodoryKernel α z

/-- Definitional unfolding of `Complex.stronglyStarlikeAsymExtremal`. -/
theorem stronglyStarlikeAsymExtremal_def (α : ℝ) :
    stronglyStarlikeAsymExtremal α =
      stronglyStarlikeIntegralKernel cayleyCaratheodoryKernel α := by
  ext z
  rw [stronglyStarlikeAsymExtremal]

@[simp, grind =]
theorem stronglyStarlikeAsymExtremal_apply (α : ℝ) (z : ℂ) :
    stronglyStarlikeAsymExtremal α z =
      stronglyStarlikeIntegralKernel cayleyCaratheodoryKernel α z := by
  rw [stronglyStarlikeAsymExtremal]

/-- Membership of `Complex.stronglyStarlikeAsymExtremal α` in
`Complex.IsStronglyStarlikeOfOrder α` for `0 < α ≤ 1`. -/
theorem isStronglyStarlikeOfOrder_stronglyStarlikeAsymExtremal {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) : IsStronglyStarlikeOfOrder α (stronglyStarlikeAsymExtremal α) := by
  rw [stronglyStarlikeAsymExtremal_def]
  exact isStronglyStarlikeOfOrder_stronglyStarlikeIntegralKernel hα₀ hα₁
    isNormalizedCaratheodory_cayleyCaratheodoryKernel

/-- Exact log-derivative identity for `Complex.stronglyStarlikeAsymExtremal α`. -/
theorem logDerivNormalized_stronglyStarlikeAsymExtremal (α : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivNormalized (stronglyStarlikeAsymExtremal α) z =
      cayleyCaratheodoryKernel z ^ (α : ℂ) := by
  rw [stronglyStarlikeAsymExtremal_def]
  exact logDerivNormalized_stronglyStarlikeIntegralKernel
    isNormalizedCaratheodory_cayleyCaratheodoryKernel α hz

/-- The standard symmetric strongly starlike extremal function $f_{\mathrm{ext},2}$ solving
$z f'(z) / f(z) = ((1 + z^2) / (1 - z^2))^\alpha$. -/
noncomputable def stronglyStarlikeSymExtremal (α : ℝ) (z : ℂ) : ℂ :=
  stronglyStarlikeIntegralKernel stronglyStarlikeSymKernel α z

/-- Definitional unfolding of `Complex.stronglyStarlikeSymExtremal`. -/
theorem stronglyStarlikeSymExtremal_def (α : ℝ) :
    stronglyStarlikeSymExtremal α =
      stronglyStarlikeIntegralKernel stronglyStarlikeSymKernel α := by
  ext z
  rw [stronglyStarlikeSymExtremal]

@[simp, grind =]
theorem stronglyStarlikeSymExtremal_apply (α : ℝ) (z : ℂ) :
    stronglyStarlikeSymExtremal α z =
      stronglyStarlikeIntegralKernel stronglyStarlikeSymKernel α z := by
  rw [stronglyStarlikeSymExtremal]

/-- Membership of `Complex.stronglyStarlikeSymExtremal α` in
`Complex.IsStronglyStarlikeOfOrder α` for `0 < α ≤ 1`. -/
theorem isStronglyStarlikeOfOrder_stronglyStarlikeSymExtremal {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) : IsStronglyStarlikeOfOrder α (stronglyStarlikeSymExtremal α) := by
  rw [stronglyStarlikeSymExtremal_def]
  exact isStronglyStarlikeOfOrder_stronglyStarlikeIntegralKernel hα₀ hα₁
    isNormalizedCaratheodory_stronglyStarlikeSymKernel

/-- Exact log-derivative identity for `Complex.stronglyStarlikeSymExtremal α`. -/
theorem logDerivNormalized_stronglyStarlikeSymExtremal (α : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivNormalized (stronglyStarlikeSymExtremal α) z =
      stronglyStarlikeSymKernel z ^ (α : ℂ) := by
  rw [stronglyStarlikeSymExtremal_def]
  exact logDerivNormalized_stronglyStarlikeIntegralKernel
    isNormalizedCaratheodory_stronglyStarlikeSymKernel α hz

end ExtremalKernels

/-! ### Fifth-order Taylor coefficient formula under `logDerivNormalized f z = p(z) ^ α` -/

section FifthTaylorCoeff

private lemma taylorCoeffZero_deriv_eq (g : ℂ → ℂ) (k : ℕ) :
    taylorCoeffZero (deriv g) k = (k + 1 : ℂ) * taylorCoeffZero g (k + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have hk : (k + 1 : ℂ) ≠ 0 := by norm_cast
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  field_simp [hk, hfac]

/-- **Fifth Taylor coefficient $a_5$ under the strongly starlike Carathéodory power
representation.** Extends `Complex.taylorCoeffZero_two_three_four_of_stronglyStarlike_cpow` by
giving `taylorCoeffZero f 5` in closed form in terms of `α` and `taylorCoeffZero p 1..4`. -/
theorem taylorCoeffZero_five_of_stronglyStarlike_cpow {α : ℝ} {f p : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = p z ^ (α : ℂ)) :
    taylorCoeffZero f 5 =
      ((α : ℂ) / 144) *
        (36 * taylorCoeffZero p 4 +
          18 * (2 * (α : ℂ) - 1) * (taylorCoeffZero p 2) ^ 2 +
          12 * (7 * (α : ℂ) - 3) * taylorCoeffZero p 1 * taylorCoeffZero p 3 +
          12 * (10 * (α : ℂ) ^ 2 - 10 * (α : ℂ) + 3) *
            (taylorCoeffZero p 1) ^ 2 * taylorCoeffZero p 2 +
          (38 * (α : ℂ) ^ 3 - 60 * (α : ℂ) ^ 2 + 37 * (α : ℂ) - 9) *
            (taylorCoeffZero p 1) ^ 4) := by
  let u : ℂ → ℂ := fun z ↦ p z ^ (α : ℂ)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 1) :=
    hp_diff.cpow_const fun z hz ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hp.re_pos hz))
  have hp_an : AnalyticAt ℂ p 0 := hp_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hu_an : AnalyticAt ℂ u 0 := hu_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hdp_an : AnalyticAt ℂ (deriv p) 0 :=
    (hp_diff.deriv isOpen_ball).analyticAt (isOpen_ball.mem_nhds h0)
  have hdu_an : AnalyticAt ℂ (deriv u) 0 :=
    (hu_diff.deriv isOpen_ball).analyticAt (isOpen_ball.mem_nhds h0)
  have hf_an : AnalyticAt ℂ f 0 := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have hdf_an : AnalyticAt ℂ (deriv f) 0 :=
    (hf.differentiableOn.deriv isOpen_ball).analyticAt (isOpen_ball.mem_nhds h0)
  have hp0 : taylorCoeffZero p 0 = 1 := by
    rw [taylorCoeffZero_zero]; exact (isNormalizedCaratheodory_iff.mp hp).2
  have hu0 : taylorCoeffZero u 0 = 1 := by
    rw [taylorCoeffZero_zero]; simp [u, (isNormalizedCaratheodory_iff.mp hp).2]
  have hf0 : taylorCoeffZero f 0 = 0 := by rw [taylorCoeffZero_zero, hf.map_zero]
  have hf1 : taylorCoeffZero f 1 = 1 := by rw [taylorCoeffZero_one, hf.deriv_zero]
  have hpu : (fun z ↦ p z * deriv u z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (α : ℂ) * deriv p z * u z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hdu := ((hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cpow_const
      (c := (α : ℂ)) (Complex.mem_slitPlane_iff.mpr (Or.inl (hp.re_pos hz)))).deriv
    dsimp only [u] at hdu ⊢
    rw [hdu]
    have hpow : p z * p z ^ ((α : ℂ) - 1) = p z ^ (α : ℂ) := by
      calc p z * p z ^ ((α : ℂ) - 1)
          = p z ^ (1 : ℂ) * p z ^ ((α : ℂ) - 1) := by rw [Complex.cpow_one]
        _ = p z ^ ((1 : ℂ) + ((α : ℂ) - 1)) := (Complex.cpow_add _ _ (hp.ne_zero hz)).symm
        _ = p z ^ (α : ℂ) := by ring_nf
    linear_combination (α : ℂ) * deriv p z * hpow
  have hfu : (fun z ↦ z * deriv f z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ f z * u z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    by_cases hz0 : z = 0
    · subst hz0; simp [hf.map_zero]
    · have hfz : f z ≠ 0 := by rw [hf.eq_mul_dslope z]; exact mul_ne_zero hz0 (hd z hz)
      have hld := logDerivNormalized_eq_mul_deriv_div
        (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hf.map_zero hz0 hfz
      have hu_eq : z * deriv f z / f z = u z := by rw [← hld]; exact heq z hz
      exact ((div_eq_iff hfz).mp hu_eq).trans (mul_comm _ _)
  have hpu_k : ∀ k : ℕ, taylorCoeffZero (fun z ↦ p z * deriv u z) k =
      taylorCoeffZero (fun z ↦ ((α : ℂ) * deriv p z) * u z) k := fun k ↦ by
    simp only [taylorCoeffZero_def]
    rw [show (fun z ↦ (α : ℂ) * deriv p z * u z) = fun z ↦ ((α : ℂ) * deriv p z) * u z by
      ext z; ring] at hpu
    rw [hpu.iteratedDeriv_eq k]
  have hu_rec : ∀ k : ℕ,
      ∑ j ∈ Finset.range (k + 1),
        taylorCoeffZero p j * ((k - j + 1 : ℂ) * taylorCoeffZero u (k - j + 1)) =
      ∑ j ∈ Finset.range (k + 1),
        ((α : ℂ) * ((j + 1 : ℂ) * taylorCoeffZero p (j + 1))) * taylorCoeffZero u (k - j) := by
    intro k
    have hL := (taylorCoeffZero_mul_of_analyticAt hp_an hdu_an k).symm
    have hEq := hpu_k k
    rw [show (fun z ↦ ((α : ℂ) * deriv p z) * u z) =
        fun z ↦ (α : ℂ) * (deriv p z * u z) by ext z; ring] at hEq
    have hL' : taylorCoeffZero (fun z ↦ p z * deriv u z) k =
        ∑ j ∈ Finset.range (k + 1),
          taylorCoeffZero p j * ((k - j + 1 : ℂ) * taylorCoeffZero u (k - j + 1)) := by
      rw [← hL]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [taylorCoeffZero_deriv_eq, Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    have hR' : taylorCoeffZero (fun z ↦ ((α : ℂ) * deriv p z) * u z) k =
        ∑ j ∈ Finset.range (k + 1),
          ((α : ℂ) * ((j + 1 : ℂ) * taylorCoeffZero p (j + 1))) *
            taylorCoeffZero u (k - j) := by
      rw [show (fun z ↦ ((α : ℂ) * deriv p z) * u z) =
          fun z ↦ ((α : ℂ) * deriv p z) * u z from rfl]
      rw [taylorCoeffZero_mul_of_analyticAt (D := fun z ↦ (α : ℂ) * deriv p z)
        (analyticAt_const.mul hdp_an) hu_an k]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hconst : taylorCoeffZero (fun z ↦ (α : ℂ) * deriv p z) j =
          (α : ℂ) * taylorCoeffZero (deriv p) j := by
        simp only [taylorCoeffZero_def, iteratedDeriv_const_mul_field]
        ring
      rw [hconst, taylorCoeffZero_deriv_eq]
    rw [← hL', ← hR']
    simpa [mul_assoc] using hEq
  have hu1 : taylorCoeffZero u 1 = (α : ℂ) * taylorCoeffZero p 1 := by
    have h := hu_rec 0
    simp only [Finset.sum_range_one, Nat.sub_self, Nat.cast_zero, zero_add, mul_one, hp0,
      one_mul, hu0] at h
    linear_combination h
  have hu2 : taylorCoeffZero u 2 =
      ((α : ℂ) / 2) * (2 * taylorCoeffZero p 2 + ((α : ℂ) - 1) * (taylorCoeffZero p 1) ^ 2) := by
    have h := hu_rec 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
      Finset.sum_range_one] at h
    simp only [Nat.cast_zero, Nat.cast_one, Nat.sub_zero, Nat.sub_self, hp0, hu0, hu1] at h
    linear_combination h / 2
  have hu3 : taylorCoeffZero u 3 =
      ((α : ℂ) / 6) *
        (6 * taylorCoeffZero p 3 +
          6 * ((α : ℂ) - 1) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
          ((α : ℂ) - 1) * ((α : ℂ) - 2) * (taylorCoeffZero p 1) ^ 3) := by
    have h := hu_rec 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.sub_zero,
      show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, hp0, hu0, hu1, hu2] at h
    linear_combination h / 3
  have hu4 : taylorCoeffZero u 4 =
      ((α : ℂ) / 24) *
        (24 * taylorCoeffZero p 4 +
          24 * ((α : ℂ) - 1) * taylorCoeffZero p 1 * taylorCoeffZero p 3 +
          12 * ((α : ℂ) - 1) * (taylorCoeffZero p 2) ^ 2 +
          12 * ((α : ℂ) - 1) * ((α : ℂ) - 2) * (taylorCoeffZero p 1) ^ 2 * taylorCoeffZero p 2 +
          ((α : ℂ) - 1) * ((α : ℂ) - 2) * ((α : ℂ) - 3) * (taylorCoeffZero p 1) ^ 4) := by
    have h := hu_rec 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.sub_zero,
      show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self,
      hp0, hu0, hu1, hu2, hu3] at h
    linear_combination h / 4
  have hfu_rec : ∀ m : ℕ,
      ((m + 1 : ℂ) * taylorCoeffZero f (m + 1)) =
        ∑ j ∈ Finset.range (m + 2), taylorCoeffZero f j * taylorCoeffZero u (m + 1 - j) := by
    intro m
    have hL : taylorCoeffZero (fun z ↦ z * deriv f z) (m + 1) =
        (m + 1 : ℂ) * taylorCoeffZero f (m + 1) := by
      rw [taylorCoeffZero_id_mul hdf_an m, taylorCoeffZero_deriv_eq]
    have hR := taylorCoeffZero_mul_of_analyticAt hf_an hu_an (m + 1)
    have heq_m : taylorCoeffZero (fun z ↦ z * deriv f z) (m + 1) =
        taylorCoeffZero (fun z ↦ f z * u z) (m + 1) := by
      simp only [taylorCoeffZero_def, hfu.iteratedDeriv_eq (m + 1)]
    rw [← hL, heq_m, hR]
  have ha2 : taylorCoeffZero f 2 = (α : ℂ) * taylorCoeffZero p 1 := by
    have h := hfu_rec 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_zero, show (1 + 1 - 1 : ℕ) = 1 by rfl, Nat.sub_self,
      hf0, zero_mul, hf1, one_mul, hu0, mul_one, hu1] at h
    linear_combination h
  have ha3 : taylorCoeffZero f 3 =
      ((α : ℂ) / 4) *
        (2 * taylorCoeffZero p 2 + (3 * (α : ℂ) - 1) * (taylorCoeffZero p 1) ^ 2) := by
    have h := hfu_rec 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h
    simp only [Nat.sub_zero, show (2 + 1 - 1 : ℕ) = 2 by rfl,
      show (2 + 1 - 2 : ℕ) = 1 by rfl, Nat.sub_self,
      hf0, zero_mul, hf1, one_mul, hu0, mul_one, hu1, hu2, ha2] at h
    linear_combination h / 2
  have ha4 : taylorCoeffZero f 4 =
      ((α : ℂ) / 36) *
        (12 * taylorCoeffZero p 3 +
          6 * (5 * (α : ℂ) - 2) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
          (17 * (α : ℂ) ^ 2 - 15 * (α : ℂ) + 4) * (taylorCoeffZero p 1) ^ 3) := by
    have h := hfu_rec 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_zero, show (3 + 1 - 1 : ℕ) = 3 by rfl,
      show (3 + 1 - 2 : ℕ) = 2 by rfl, show (3 + 1 - 3 : ℕ) = 1 by rfl, Nat.sub_self,
      hf0, zero_mul, hf1, one_mul, hu0, mul_one, hu1, hu2, hu3, ha2, ha3] at h
    linear_combination h / 3
  have h5 := hfu_rec 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h5
  simp only [Nat.sub_zero, show (4 + 1 - 1 : ℕ) = 4 by rfl,
    show (4 + 1 - 2 : ℕ) = 3 by rfl, show (4 + 1 - 3 : ℕ) = 2 by rfl,
    show (4 + 1 - 4 : ℕ) = 1 by rfl, Nat.sub_self,
    hf0, zero_mul, hf1, one_mul, hu0, mul_one, hu1, hu2, hu3, hu4, ha2, ha3, ha4] at h5
  linear_combination h5 / 4

/-- Closed-form Taylor coefficients $a_2, a_3, a_4, a_5$ of the asymmetric extremal mapping
`Complex.stronglyStarlikeAsymExtremal α`. -/
theorem taylorCoeffZero_two_to_five_stronglyStarlikeAsymExtremal (α : ℝ) :
    let f := stronglyStarlikeAsymExtremal α
    taylorCoeffZero f 2 = 2 * (α : ℂ) ∧
      taylorCoeffZero f 3 = 3 * (α : ℂ) ^ 2 ∧
      taylorCoeffZero f 4 = 2 * (α : ℂ) * (1 + 17 * (α : ℂ) ^ 2) / 9 ∧
      taylorCoeffZero f 5 = (α : ℂ) ^ 2 * (7 + 38 * (α : ℂ) ^ 2) / 9 := by
  intro f
  obtain ⟨hf_norm, hdne, hlog⟩ :=
    stronglyStarlikeIntegralKernel_logDeriv isNormalizedCaratheodory_cayleyCaratheodoryKernel α
  obtain ⟨h2, h3, h4⟩ := taylorCoeffZero_two_three_four_of_stronglyStarlike_cpow hf_norm hdne
    isNormalizedCaratheodory_cayleyCaratheodoryKernel hlog
  have h5 := taylorCoeffZero_five_of_stronglyStarlike_cpow hf_norm hdne
    isNormalizedCaratheodory_cayleyCaratheodoryKernel hlog
  obtain ⟨c1, c2, c3, c4⟩ := taylorCoeffZero_cayleyCaratheodoryKernel_one_to_four
  have hf_eq : f = stronglyStarlikeIntegralKernel cayleyCaratheodoryKernel α :=
    stronglyStarlikeAsymExtremal_def α
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf_eq, h2, c1]; ring
  · rw [hf_eq, h3, c1, c2]; ring
  · rw [hf_eq, h4, c1, c2, c3]; ring
  · rw [hf_eq, h5, c1, c2, c3, c4]; ring

/-- Closed-form Taylor coefficients $a_2, a_3, a_4, a_5$ of the symmetric extremal mapping
`Complex.stronglyStarlikeSymExtremal α`. -/
theorem taylorCoeffZero_two_to_five_stronglyStarlikeSymExtremal (α : ℝ) :
    let f := stronglyStarlikeSymExtremal α
    taylorCoeffZero f 2 = 0 ∧
      taylorCoeffZero f 3 = (α : ℂ) ∧
      taylorCoeffZero f 4 = 0 ∧
      taylorCoeffZero f 5 = (α : ℂ) ^ 2 := by
  intro f
  obtain ⟨hf_norm, hdne, hlog⟩ :=
    stronglyStarlikeIntegralKernel_logDeriv isNormalizedCaratheodory_stronglyStarlikeSymKernel α
  obtain ⟨h2, h3, h4⟩ := taylorCoeffZero_two_three_four_of_stronglyStarlike_cpow hf_norm hdne
    isNormalizedCaratheodory_stronglyStarlikeSymKernel hlog
  have h5 := taylorCoeffZero_five_of_stronglyStarlike_cpow hf_norm hdne
    isNormalizedCaratheodory_stronglyStarlikeSymKernel hlog
  obtain ⟨c1, c2, c3, c4⟩ := taylorCoeffZero_stronglyStarlikeSymKernel_one_to_four
  have hf_eq : f = stronglyStarlikeIntegralKernel stronglyStarlikeSymKernel α :=
    stronglyStarlikeSymExtremal_def α
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf_eq, h2, c1]; ring
  · rw [hf_eq, h3, c1, c2]; ring
  · rw [hf_eq, h4, c1, c2, c3]; ring
  · rw [hf_eq, h5, c1, c2, c3, c4]; ring

end FifthTaylorCoeff

/-! ### Exact threshold polynomials, roots, and piecewise extremal bounds -/

section ThresholdsAndBounds

private def choPoly (α : ℝ) : ℝ :=
  16 * α ^ 3 + 69 * α ^ 2 - 15 * α - 16

private lemma choPoly_neg_of_le_one_fifth {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 5) :
    choPoly α < 0 := by
  dsimp only [choPoly]
  have hsq : α ^ 2 ≤ 1 / 25 := by nlinarith
  have hcb : α ^ 3 ≤ 1 / 125 := by nlinarith
  linarith

private lemma strictMonoOn_choPoly : StrictMonoOn choPoly (Set.Ici (1 / 5 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (1 / 5))
    (show ContinuousOn (fun α : ℝ ↦ 16 * α ^ 3 + 69 * α ^ 2 - 15 * α - 16) (Set.Ici (1 / 5)) by
      fun_prop)
    fun α hα ↦ ?_
  rw [interior_Ici] at hα
  have hα' : (1 / 5 : ℝ) < α := hα
  have hder : HasDerivAt choPoly (48 * α ^ 2 + 138 * α - 15) α := by
    have hp : choPoly = fun x : ℝ ↦ 16 * x ^ 3 + 69 * x ^ 2 - 15 * x - 16 := rfl
    rw [hp]
    exact (((((hasDerivAt_pow 3 α).const_mul 16).add
      ((hasDerivAt_pow 2 α).const_mul 69)).sub
      ((hasDerivAt_id α).const_mul 15)).sub_const 16).congr_deriv (by ring)
  rw [hder.deriv]
  nlinarith

private lemma exists_unique_choPoly_root :
    ∃! α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ choPoly α = 0 := by
  have hcont : ContinuousOn choPoly (Set.Icc (11 / 20 : ℝ) (14 / 25 : ℝ)) :=
    show ContinuousOn (fun α : ℝ ↦ 16 * α ^ 3 + 69 * α ^ 2 - 15 * α - 16)
      (Set.Icc (11 / 20) (14 / 25)) by fun_prop
  have hlo : choPoly (11 / 20 : ℝ) < 0 := by norm_num [choPoly]
  have hhi : 0 < choPoly (14 / 25 : ℝ) := by norm_num [choPoly]
  obtain ⟨α₀, hα₀_mem, hα₀_root⟩ :=
    intermediate_value_Icc (by norm_num : (11 / 20 : ℝ) ≤ 14 / 25) hcont ⟨hlo.le, hhi.le⟩
  refine ⟨α₀, ⟨⟨by linarith [hα₀_mem.1], by linarith [hα₀_mem.2]⟩, hα₀_root⟩, ?_⟩
  rintro α ⟨⟨hα0, _⟩, hroot⟩
  rcases le_or_gt α (1 / 5) with hle | hgt
  · exfalso; linarith [choPoly_neg_of_le_one_fifth hα0.le hle]
  · refine strictMonoOn_choPoly.injOn hgt.le
      (show (1 / 5 : ℝ) ≤ α₀ by linarith [hα₀_mem.1]) ?_
    rw [hroot, hα₀_root]

/-- The unique root $\alpha_0 \approx 0.559376$ in $(0, 1)$ of the cubic equation
$16 \alpha^3 + 69 \alpha^2 - 15 \alpha - 16 = 0$, marking the first regime transition in
Cho–Kowalczyk–Kwon–Lecko–Sim (2017, Theorem 2.1). -/
noncomputable def choAlphaZero : ℝ :=
  Classical.choose exists_unique_choPoly_root

/-- `Complex.choAlphaZero` lies strictly inside the open interval `(0, 1)`. -/
theorem choAlphaZero_mem_Ioo : choAlphaZero ∈ Set.Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec exists_unique_choPoly_root).1.1

/-- `Complex.choAlphaZero` satisfies `16 * α₀ ^ 3 + 69 * α₀ ^ 2 - 15 * α₀ - 16 = 0`. -/
theorem choAlphaZero_poly :
    16 * choAlphaZero ^ 3 + 69 * choAlphaZero ^ 2 - 15 * choAlphaZero - 16 = 0 :=
  (Classical.choose_spec exists_unique_choPoly_root).1.2

/-- Any `α ∈ Set.Ioo 0 1` solving `16 * α ^ 3 + 69 * α ^ 2 - 15 * α - 16 = 0` equals
`Complex.choAlphaZero`. -/
theorem choAlphaZero_unique {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hpoly : 16 * α ^ 3 + 69 * α ^ 2 - 15 * α - 16 = 0) :
    α = choAlphaZero :=
  (Classical.choose_spec exists_unique_choPoly_root).2 α ⟨hα, hpoly⟩

/-- Strict numerical enclosure `11 / 20 < choAlphaZero < 14 / 25` (i.e. `0.55 < α₀ < 0.56`). -/
theorem choAlphaZero_bounds : (11 / 20 : ℝ) < choAlphaZero ∧ choAlphaZero < 14 / 25 := by
  have hlo : choPoly (11 / 20 : ℝ) < choPoly choAlphaZero := by
    rw [show choPoly choAlphaZero = 0 from choAlphaZero_poly]
    norm_num [choPoly]
  have hhi : choPoly choAlphaZero < choPoly (14 / 25 : ℝ) := by
    rw [show choPoly choAlphaZero = 0 from choAlphaZero_poly]
    norm_num [choPoly]
  have hmem := choAlphaZero_mem_Ioo
  have hge : (1 / 5 : ℝ) ≤ choAlphaZero := by
    by_contra hlt
    exact (choPoly_neg_of_le_one_fifth hmem.1.le (not_le.mp hlt).le).ne choAlphaZero_poly
  refine ⟨?_, ?_⟩
  · by_contra hle
    exact hlo.not_ge (strictMonoOn_choPoly.monotoneOn hge (by norm_num) (not_lt.mp hle))
  · by_contra hle
    exact hhi.not_ge (strictMonoOn_choPoly.monotoneOn (by norm_num) hge (not_lt.mp hle))

/-- Strict ordering `0 < choAlphaZero < (2 + √34) / 10 < 1`. -/
theorem choAlphaZero_lt_break :
    (0 : ℝ) < choAlphaZero ∧ choAlphaZero < (2 + Real.sqrt 34) / 10 ∧
      (2 + Real.sqrt 34) / 10 < 1 := by
  have hsq : (5.8 : ℝ) < Real.sqrt 34 := by
    refine Real.lt_sqrt_of_sq_lt ?_
    norm_num
  have hsq2 : Real.sqrt 34 < 5.9 := by
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    norm_num
  refine ⟨choAlphaZero_mem_Ioo.1, ?_, ?_⟩ <;> linarith [choAlphaZero_bounds.2]

/-- The three-branch sharp bound on $|a_2 a_3 - a_4|$ over $\mathcal{S}^*_\alpha$ for
$0 < \alpha \le 1$ due to Cho et al. (2017, Theorem 2.1). -/
noncomputable def stronglyStarlikeThirdHankelBound (α : ℝ) : ℝ :=
  if α ≤ choAlphaZero then 2 * α / 3
  else if α < (2 + Real.sqrt 34) / 10 then
    (2 * α * (2 * α + 1) / 9) * Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2)))
  else 2 * α * (10 * α ^ 2 - 1) / 9

/-- Definitional unfolding of `Complex.stronglyStarlikeThirdHankelBound`. -/
theorem stronglyStarlikeThirdHankelBound_def (α : ℝ) :
    stronglyStarlikeThirdHankelBound α =
      if α ≤ choAlphaZero then 2 * α / 3
      else if α < (2 + Real.sqrt 34) / 10 then
        (2 * α * (2 * α + 1) / 9) * Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2)))
      else 2 * α * (10 * α ^ 2 - 1) / 9 := by
  rw [stronglyStarlikeThirdHankelBound]

/-- Continuity identity at the lower transition point $\alpha = \alpha_0$: the first and second
branches of `Complex.stronglyStarlikeThirdHankelBound` coincide. -/
theorem stronglyStarlikeThirdHankelBound_eq_at_choAlphaZero :
    2 * choAlphaZero / 3 =
      (2 * choAlphaZero * (2 * choAlphaZero + 1) / 9) *
        Real.sqrt (2 * (2 * choAlphaZero + 1) / ((1 - choAlphaZero) * (5 * choAlphaZero + 2))) := by
  set α := choAlphaZero
  have hmem := choAlphaZero_mem_Ioo
  have hpoly : 16 * α ^ 3 + 69 * α ^ 2 - 15 * α - 16 = 0 := choAlphaZero_poly
  have hden_pos : 0 < (1 - α) * (5 * α + 2) :=
    mul_pos (sub_pos.mpr hmem.2) (by linarith [hmem.1])
  have hpos : 0 < 2 * α + 1 := by linarith [hmem.1]
  have hsq : Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2))) = 3 / (2 * α + 1) := by
    refine (Real.sqrt_eq_iff_mul_self_eq (div_nonneg (by linarith) hden_pos.le)
      (div_nonneg (by norm_num) hpos.le)).mpr ?_
    rw [div_mul_div_comm, div_eq_div_iff hden_pos.ne' (mul_ne_zero hpos.ne' hpos.ne')]
    linear_combination hpoly
  rw [hsq]
  field_simp [hpos.ne']
  ring

/-- Continuity identity at the upper transition point $\alpha = (2 + \sqrt{34}) / 10$: the
second and third branches of `Complex.stronglyStarlikeThirdHankelBound` coincide. -/
theorem stronglyStarlikeThirdHankelBound_eq_at_break :
    let α := (2 + Real.sqrt 34) / 10
    (2 * α * (2 * α + 1) / 9) * Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2))) =
      2 * α * (10 * α ^ 2 - 1) / 9 := by
  intro α
  have hsq : Real.sqrt 34 ^ 2 = 34 := Real.sq_sqrt (by norm_num)
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 := choAlphaZero_lt_break.2.2
  have hpoly : 5 * α ^ 2 - 2 * α - 3 / 2 = 0 := by
    dsimp only [α]
    linear_combination (1 / 20 : ℝ) * hsq
  have hden_pos : 0 < (1 - α) * (5 * α + 2) :=
    mul_pos (sub_pos.mpr hα_lt) (by linarith)
  have h10_pos : 0 < 10 * α ^ 2 - 1 := by nlinarith
  have h2pos : 0 < 2 * α + 1 := by linarith
  have hrad :
      2 * (2 * α + 1) / ((1 - α) * (5 * α + 2)) = ((10 * α ^ 2 - 1) / (2 * α + 1)) ^ 2 := by
    rw [div_pow, div_eq_div_iff hden_pos.ne' (pow_ne_zero 2 h2pos.ne')]
    linear_combination (100 * α ^ 4 - 20 * α ^ 3 - 38 * α ^ 2 - 6 * α) * hpoly
  rw [hrad, Real.sqrt_sq (by positivity)]
  field_simp [h2pos.ne']

/-- The two-branch sharp bound on $|a_4|$ over $\mathcal{S}^*_\alpha$ for $0 < \alpha \le 1$ due
to Ma and Owa (1993). -/
noncomputable def stronglyStarlikeFourthCoeffBound (α : ℝ) : ℝ :=
  if α ≤ Real.sqrt (2 / 17) then 2 * α / 3 else 2 * α * (1 + 17 * α ^ 2) / 9

/-- Definitional unfolding of `Complex.stronglyStarlikeFourthCoeffBound`. -/
theorem stronglyStarlikeFourthCoeffBound_def (α : ℝ) :
    stronglyStarlikeFourthCoeffBound α =
      if α ≤ Real.sqrt (2 / 17) then 2 * α / 3 else 2 * α * (1 + 17 * α ^ 2) / 9 := by
  rw [stronglyStarlikeFourthCoeffBound]

private def aliSinghPolyOne (α : ℝ) : ℝ :=
  228 * α ^ 4 - 194 * α ^ 3 + 2 * α ^ 2 + 39 * α - 9

private def aliSinghPolyTwo (α : ℝ) : ℝ :=
  76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9

private lemma strictMonoOn_aliSinghPolyOne : StrictMonoOn aliSinghPolyOne (Set.Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (show ContinuousOn (fun α : ℝ ↦ 228 * α ^ 4 - 194 * α ^ 3 + 2 * α ^ 2 + 39 * α - 9)
      (Set.Icc 0 1) by fun_prop)
    fun α hα ↦ ?_
  rw [interior_Icc] at hα
  have hder : HasDerivAt aliSinghPolyOne (912 * α ^ 3 - 582 * α ^ 2 + 4 * α + 39) α := by
    have hp : aliSinghPolyOne =
        fun x : ℝ ↦ 228 * x ^ 4 - 194 * x ^ 3 + 2 * x ^ 2 + 39 * x - 9 := rfl
    rw [hp]
    exact ((((((hasDerivAt_pow 4 α).const_mul 228).sub
      ((hasDerivAt_pow 3 α).const_mul 194)).add
      ((hasDerivAt_pow 2 α).const_mul 2)).add
      ((hasDerivAt_id α).const_mul 39)).sub_const 9).congr_deriv (by ring)
  rw [hder.deriv]
  have hα0 : 0 < α := hα.1
  have hα1 : α < 1 := hα.2
  nlinarith [sq_nonneg (α - 5 / 12 : ℝ), sq_nonneg α]

private lemma exists_unique_aliSinghPolyOne_root :
    ∃! α : ℝ, α ∈ Set.Ioc (0 : ℝ) 1 ∧ aliSinghPolyOne α = 0 := by
  have hcont : ContinuousOn aliSinghPolyOne (Set.Icc (7 / 20 : ℝ) (35017 / 100000 : ℝ)) :=
    show ContinuousOn (fun α : ℝ ↦ 228 * α ^ 4 - 194 * α ^ 3 + 2 * α ^ 2 + 39 * α - 9)
      (Set.Icc (7 / 20) (35017 / 100000)) by fun_prop
  have hlo : aliSinghPolyOne (7 / 20 : ℝ) < 0 := by norm_num [aliSinghPolyOne]
  have hhi : 0 < aliSinghPolyOne (35017 / 100000 : ℝ) := by norm_num [aliSinghPolyOne]
  obtain ⟨α₁, hα₁_mem, hα₁_root⟩ :=
    intermediate_value_Icc (by norm_num : (7 / 20 : ℝ) ≤ 35017 / 100000) hcont
      ⟨hlo.le, hhi.le⟩
  refine ⟨α₁, ⟨⟨by linarith [hα₁_mem.1], by linarith [hα₁_mem.2]⟩, hα₁_root⟩, ?_⟩
  rintro α ⟨⟨hα0, hα1⟩, hroot⟩
  refine strictMonoOn_aliSinghPolyOne.injOn ⟨hα0.le, hα1⟩
    ⟨by linarith [hα₁_mem.1], by linarith [hα₁_mem.2]⟩ ?_
  rw [hroot, hα₁_root]

/-- The unique root $\alpha_1 \approx 0.35016$ in $(0, 1]$ of
$228 \alpha^4 - 194 \alpha^3 + 2 \alpha^2 + 39 \alpha - 9 = 0$ appearing in Ali and Singh (1996).
-/
noncomputable def aliSinghAlphaOne : ℝ :=
  Classical.choose exists_unique_aliSinghPolyOne_root

/-- `Complex.aliSinghAlphaOne` lies in `(0, 1]`. -/
theorem aliSinghAlphaOne_mem_Ioc : aliSinghAlphaOne ∈ Set.Ioc (0 : ℝ) 1 :=
  (Classical.choose_spec exists_unique_aliSinghPolyOne_root).1.1

/-- `Complex.aliSinghAlphaOne` satisfies `228 * α₁^4 - 194 * α₁^3 + 2 * α₁^2 + 39 * α₁ - 9 = 0`.
-/
theorem aliSinghAlphaOne_poly :
    228 * aliSinghAlphaOne ^ 4 - 194 * aliSinghAlphaOne ^ 3 +
      2 * aliSinghAlphaOne ^ 2 + 39 * aliSinghAlphaOne - 9 = 0 :=
  (Classical.choose_spec exists_unique_aliSinghPolyOne_root).1.2

/-- Strict numerical enclosure `7 / 20 < aliSinghAlphaOne < 35017 / 100000`
(`0.35 < α₁ < 0.35017`). -/
theorem aliSinghAlphaOne_bounds :
    (7 / 20 : ℝ) < aliSinghAlphaOne ∧ aliSinghAlphaOne < 35017 / 100000 := by
  have hmem := aliSinghAlphaOne_mem_Ioc
  have hlo : aliSinghPolyOne (7 / 20 : ℝ) < aliSinghPolyOne aliSinghAlphaOne := by
    rw [show aliSinghPolyOne aliSinghAlphaOne = 0 from aliSinghAlphaOne_poly]
    norm_num [aliSinghPolyOne]
  have hhi : aliSinghPolyOne aliSinghAlphaOne < aliSinghPolyOne (35017 / 100000 : ℝ) := by
    rw [show aliSinghPolyOne aliSinghAlphaOne = 0 from aliSinghAlphaOne_poly]
    norm_num [aliSinghPolyOne]
  refine ⟨?_, ?_⟩
  · by_contra hle
    exact hlo.not_ge (strictMonoOn_aliSinghPolyOne.monotoneOn ⟨hmem.1.le, hmem.2⟩
      ⟨by norm_num, by norm_num⟩ (not_lt.mp hle))
  · by_contra hle
    exact hhi.not_ge (strictMonoOn_aliSinghPolyOne.monotoneOn ⟨by norm_num, by norm_num⟩
      ⟨hmem.1.le, hmem.2⟩ (not_lt.mp hle))

/-- On `(0, 1]`, `228 * α^4 - 194 * α^3 + 2 * α^2 + 39 * α - 9 ≤ 0` iff
`α ≤ aliSinghAlphaOne`. -/
theorem aliSinghAlphaOne_le_iff {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    228 * α ^ 4 - 194 * α ^ 3 + 2 * α ^ 2 + 39 * α - 9 ≤ 0 ↔ α ≤ aliSinghAlphaOne := by
  have hmem := aliSinghAlphaOne_mem_Ioc
  change aliSinghPolyOne α ≤ 0 ↔ α ≤ aliSinghAlphaOne
  rw [← show aliSinghPolyOne aliSinghAlphaOne = 0 from aliSinghAlphaOne_poly]
  exact strictMonoOn_aliSinghPolyOne.le_iff_le ⟨hα.1.le, hα.2⟩ ⟨hmem.1.le, hmem.2⟩

private lemma strictMonoOn_aliSinghPolyTwo : StrictMonoOn aliSinghPolyTwo (Set.Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (show ContinuousOn (fun α : ℝ ↦ 76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9) (Set.Icc 0 1) by
      fun_prop)
    fun α _ ↦ ?_
  have hder : HasDerivAt aliSinghPolyTwo (228 * α ^ 2 - 120 * α + 32) α := by
    have hp : aliSinghPolyTwo = fun x : ℝ ↦ 76 * x ^ 3 - 60 * x ^ 2 + 32 * x - 9 := rfl
    rw [hp]
    exact (((((hasDerivAt_pow 3 α).const_mul 76).sub
      ((hasDerivAt_pow 2 α).const_mul 60)).add
      ((hasDerivAt_id α).const_mul 32)).sub_const 9).congr_deriv (by ring)
  rw [hder.deriv]
  nlinarith [sq_nonneg (19 * α - 5 : ℝ)]

private lemma exists_unique_aliSinghPolyTwo_root :
    ∃! α : ℝ, α ∈ Set.Ioc (0 : ℝ) 1 ∧ aliSinghPolyTwo α = 0 := by
  have hcont : ContinuousOn aliSinghPolyTwo (Set.Icc (442 / 1000 : ℝ) (443 / 1000 : ℝ)) :=
    show ContinuousOn (fun α : ℝ ↦ 76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9)
      (Set.Icc (442 / 1000) (443 / 1000)) by fun_prop
  have hlo : aliSinghPolyTwo (442 / 1000 : ℝ) < 0 := by norm_num [aliSinghPolyTwo]
  have hhi : 0 < aliSinghPolyTwo (443 / 1000 : ℝ) := by norm_num [aliSinghPolyTwo]
  obtain ⟨α₂, hα₂_mem, hα₂_root⟩ :=
    intermediate_value_Icc (by norm_num : (442 / 1000 : ℝ) ≤ 443 / 1000) hcont
      ⟨hlo.le, hhi.le⟩
  refine ⟨α₂, ⟨⟨by linarith [hα₂_mem.1], by linarith [hα₂_mem.2]⟩, hα₂_root⟩, ?_⟩
  rintro α ⟨⟨hα0, hα1⟩, hroot⟩
  refine strictMonoOn_aliSinghPolyTwo.injOn ⟨hα0.le, hα1⟩
    ⟨by linarith [hα₂_mem.1], by linarith [hα₂_mem.2]⟩ ?_
  rw [hroot, hα₂_root]

/-- The unique root $\alpha_2 \approx 0.44264$ in $(0, 1]$ of
$76 \alpha^3 - 60 \alpha^2 + 32 \alpha - 9 = 0$ appearing in Ali and Singh (1996). -/
noncomputable def aliSinghAlphaTwo : ℝ :=
  Classical.choose exists_unique_aliSinghPolyTwo_root

/-- `Complex.aliSinghAlphaTwo` lies in `(0, 1]`. -/
theorem aliSinghAlphaTwo_mem_Ioc : aliSinghAlphaTwo ∈ Set.Ioc (0 : ℝ) 1 :=
  (Classical.choose_spec exists_unique_aliSinghPolyTwo_root).1.1

/-- `Complex.aliSinghAlphaTwo` satisfies `76 * α₂^3 - 60 * α₂^2 + 32 * α₂ - 9 = 0`. -/
theorem aliSinghAlphaTwo_poly :
    76 * aliSinghAlphaTwo ^ 3 - 60 * aliSinghAlphaTwo ^ 2 +
      32 * aliSinghAlphaTwo - 9 = 0 :=
  (Classical.choose_spec exists_unique_aliSinghPolyTwo_root).1.2

/-- Strict numerical enclosure `442 / 1000 < aliSinghAlphaTwo < 443 / 1000`. -/
theorem aliSinghAlphaTwo_bounds :
    (442 / 1000 : ℝ) < aliSinghAlphaTwo ∧ aliSinghAlphaTwo < 443 / 1000 := by
  have hmem := aliSinghAlphaTwo_mem_Ioc
  have hlo : aliSinghPolyTwo (442 / 1000 : ℝ) < aliSinghPolyTwo aliSinghAlphaTwo := by
    rw [show aliSinghPolyTwo aliSinghAlphaTwo = 0 from aliSinghAlphaTwo_poly]
    norm_num [aliSinghPolyTwo]
  have hhi : aliSinghPolyTwo aliSinghAlphaTwo < aliSinghPolyTwo (443 / 1000 : ℝ) := by
    rw [show aliSinghPolyTwo aliSinghAlphaTwo = 0 from aliSinghAlphaTwo_poly]
    norm_num [aliSinghPolyTwo]
  refine ⟨?_, ?_⟩
  · by_contra hle
    exact hlo.not_ge (strictMonoOn_aliSinghPolyTwo.monotoneOn ⟨hmem.1.le, hmem.2⟩
      ⟨by norm_num, by norm_num⟩ (not_lt.mp hle))
  · by_contra hle
    exact hhi.not_ge (strictMonoOn_aliSinghPolyTwo.monotoneOn ⟨by norm_num, by norm_num⟩
      ⟨hmem.1.le, hmem.2⟩ (not_lt.mp hle))

/-- On `(0, 1]`, `76 * α^3 - 60 * α^2 + 32 * α - 9 ≥ 0` iff `aliSinghAlphaTwo ≤ α`. -/
theorem aliSinghAlphaTwo_ge_iff {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ 76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9 ↔ aliSinghAlphaTwo ≤ α := by
  have hmem := aliSinghAlphaTwo_mem_Ioc
  change 0 ≤ aliSinghPolyTwo α ↔ aliSinghAlphaTwo ≤ α
  rw [← show aliSinghPolyTwo aliSinghAlphaTwo = 0 from aliSinghAlphaTwo_poly]
  exact strictMonoOn_aliSinghPolyTwo.le_iff_le ⟨hmem.1.le, hmem.2⟩ ⟨hα.1.le, hα.2⟩

/-- Strict gap separating the two Ali–Singh fifth-coefficient thresholds:
`aliSinghAlphaOne < aliSinghAlphaTwo`. -/
theorem aliSinghAlphaOne_lt_aliSinghAlphaTwo : aliSinghAlphaOne < aliSinghAlphaTwo := by
  linarith [aliSinghAlphaOne_bounds.2, aliSinghAlphaTwo_bounds.1]

end ThresholdsAndBounds

end Complex
