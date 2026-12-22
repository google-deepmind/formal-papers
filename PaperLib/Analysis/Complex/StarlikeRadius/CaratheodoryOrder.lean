module

public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Carathéodory Functions of Order $\alpha$ and McCarty's Logarithmic Derivative Estimate

This module develops the Carathéodory class $\mathcal{P}(\alpha)$ of order $\alpha < 1$ on the
open unit disc `Metric.ball (0 : ℂ) 1` (`PaperLib.Complex.IsCaratheodoryOrder`), its affine
equivalence with the normalized Carathéodory class $\mathcal{P} = \mathcal{P}(0)$, its
Schwarz-map parameterization, McCarty's 1972 sharp logarithmic derivative bound for functions in
$\mathcal{P}(\alpha)$ with prescribed first derivative $p'(0) = 2 b (1 - \alpha)$, and the
rational extremal family `PaperLib.Complex.mccartyExtremal`.

## Main declarations

- `PaperLib.Complex.IsCaratheodoryOrder`: Carathéodory class $\mathcal{P}(\alpha)$ of order
  $\alpha < 1$, with definitional characterization, projection accessors, congruence, affine
  reduction to `Complex.IsNormalizedCaratheodory`, strict real-part positivity, nonvanishing for
  $0 \le \alpha$, first-derivative bound, and Cayley–Schwarz parameterization.
- `PaperLib.Complex.IsCaratheodoryOrder.norm_mul_deriv_div_le`,
  `PaperLib.Complex.IsNormalizedCaratheodory.norm_mul_deriv_div_le`: McCarty's 1972 sharp bound
  on `‖z * deriv p z / p z‖` for $0 \le \alpha < 1$ and its $\alpha = 0$ specialization.
- `PaperLib.Complex.mccartyExtremal`: the rational extremal family
  `p_{α, b}(z) = (1 + (conj b + (1 - 2α) b) z + (1 - 2α) z^2) / (1 + (conj b - b) z - z^2)`,
  with membership in `PaperLib.Complex.IsCaratheodoryOrder`, derivative at $0$, real-parameter
  formulas, sharpness theorems (`PaperLib.Complex.norm_mul_deriv_div_mccartyExtremal_eq`,
  `PaperLib.Complex.norm_mul_deriv_div_mccartyExtremal_neg_eq`,
  `PaperLib.Complex.exists_isCaratheodoryOrder_norm_mul_deriv_div_eq`), counterexample at
  $b = -1/2, z = 1/2$, and positive/negative witnesses.

## References

* Christian Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer, Berlin (1992),
  `doi:10.1007/978-3-662-02770-7`, ISBN 9783642081293.
* Marvin Rosenblum and James Rovnyak, *Topics in Hardy Classes and Univalent Functions*,
  Birkhäuser, Basel (1994), `doi:10.1007/978-3-0348-8520-1`, ISBN 9783034885201.
* W. K. Hayman, *On Functions with Positive Real Part*, Journal of the London Mathematical
  Society s1-36(1) (1961), 35–48, `doi:10.1112/jlms/s1-36.1.35`.
* M. S. Robertson, *Extremal Problems for Analytic Functions with Positive Real Part and
  Applications*, Transactions of the American Mathematical Society 106(2) (1963), 236–253,
  `doi:10.1090/s0002-9947-1963-0142756-3`.
* W. Janowski, *Extremal problems for a family of functions with positive real part and for
  some related families*, Annales Polonici Mathematici 23(2) (1970), 159–177,
  `doi:10.4064/ap-23-2-159-177`.
* Herb Silverman, *Univalent Functions with Negative Coefficients*, Proceedings of the American
  Mathematical Society 51(1) (1975), 109–116, `doi:10.1090/s0002-9939-1975-0369678-0`.
* Sanford S. Miller and Petru T. Mocanu, *Differential subordinations and univalent functions*,
  Michigan Mathematical Journal 28(2) (1981), 157–172, `doi:10.1307/mmj/1029002507`.
* Swati Anand, Naveen Kumar Jain, Sushil Kumar, *Generalized radius problems for quotient
  functions having fixed second coefficient*, arXiv:2203.08683 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open _root_.Complex Filter Metric Set Topology

namespace PaperLib.Complex

/-! ### Carathéodory class of order $\alpha$ -/

section CaratheodoryOrderClass

/-- The Carathéodory class $\mathcal{P}(\alpha)$ of order $\alpha < 1$ on
`Metric.ball (0 : ℂ) 1`: functions complex differentiable on `Metric.ball 0 1` with `p 0 = 1`
and `α ≤ (p z).re` for all `z ∈ Metric.ball 0 1`. -/
def IsCaratheodoryOrder (α : ℝ) (p : ℂ → ℂ) : Prop :=
  α < 1 ∧ DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, α ≤ (p z).re

/-- Definitional equality for `PaperLib.Complex.IsCaratheodoryOrder`. -/
theorem isCaratheodoryOrder_def (α : ℝ) (p : ℂ → ℂ) :
    IsCaratheodoryOrder α p =
      (α < 1 ∧ DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, α ≤ (p z).re) := by
  rfl

/-- Definitional characterization of `PaperLib.Complex.IsCaratheodoryOrder`. -/
@[grind =]
theorem isCaratheodoryOrder_iff {α : ℝ} {p : ℂ → ℂ} :
    IsCaratheodoryOrder α p ↔
      α < 1 ∧ DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, α ≤ (p z).re :=
  Iff.rfl

/-- Every function in `PaperLib.Complex.IsCaratheodoryOrder α` satisfies `α < 1`. -/
theorem IsCaratheodoryOrder.lt_one {α : ℝ} {p : ℂ → ℂ} (hp : IsCaratheodoryOrder α p) :
    α < 1 :=
  hp.1

/-- Every function in `PaperLib.Complex.IsCaratheodoryOrder α` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsCaratheodoryOrder.differentiableOn {α : ℝ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryOrder α p) : DifferentiableOn ℂ p (Metric.ball 0 1) :=
  hp.2.1

/-- Every function in `PaperLib.Complex.IsCaratheodoryOrder α` satisfies `p 0 = 1`. -/
theorem IsCaratheodoryOrder.map_zero {α : ℝ} {p : ℂ → ℂ} (hp : IsCaratheodoryOrder α p) :
    p 0 = 1 :=
  hp.2.2.1

/-- Every function in `PaperLib.Complex.IsCaratheodoryOrder α` satisfies `α ≤ (p z).re` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsCaratheodoryOrder.le_re {α : ℝ} {p : ℂ → ℂ} (hp : IsCaratheodoryOrder α p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : α ≤ (p z).re :=
  hp.2.2.2 z hz

/-- Membership in `PaperLib.Complex.IsCaratheodoryOrder α` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsCaratheodoryOrder.congr {α : ℝ} {p₁ p₂ : ℂ → ℂ} (hp : IsCaratheodoryOrder α p₁)
    (heq : Set.EqOn p₁ p₂ (Metric.ball 0 1)) : IsCaratheodoryOrder α p₂ :=
  ⟨hp.lt_one, hp.differentiableOn.congr heq.symm,
    (heq (mem_ball_self one_pos)).symm.trans hp.map_zero,
    fun z hz ↦ by rw [← heq hz]; exact hp.le_re hz⟩

/-- At order `0`, `PaperLib.Complex.IsCaratheodoryOrder 0` coincides with
`Complex.IsNormalizedCaratheodory`. -/
theorem isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory {p : ℂ → ℂ} :
    IsCaratheodoryOrder 0 p ↔ IsNormalizedCaratheodory p := by
  rw [isCaratheodoryOrder_iff, isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  constructor
  · rintro ⟨_, hd, h0, hre⟩
    exact ⟨⟨hd, hre⟩, h0⟩
  · rintro ⟨⟨hd, hre⟩, h0⟩
    exact ⟨zero_lt_one, hd, h0, hre⟩

/-- Affine reduction of `PaperLib.Complex.IsCaratheodoryOrder α` to
`Complex.IsNormalizedCaratheodory`. -/
theorem isCaratheodoryOrder_iff_isNormalizedCaratheodory {α : ℝ} {p : ℂ → ℂ} :
    IsCaratheodoryOrder α p ↔
      α < 1 ∧ IsNormalizedCaratheodory (fun z ↦ (p z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)) := by
  rw [isCaratheodoryOrder_iff, isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  constructor
  · rintro ⟨hα, hdiff, hp0, hre⟩
    have h1α : 0 < 1 - α := sub_pos.mpr hα
    refine ⟨hα, ⟨(hdiff.sub (differentiableOn_const (α : ℂ))).div_const _, fun z hz ↦ ?_⟩, ?_⟩
    · rw [div_ofReal_re, sub_re, ofReal_re]
      exact div_nonneg (sub_nonneg.mpr (hre z hz)) h1α.le
    · rw [hp0, show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; ring,
        div_self (ofReal_ne_zero.mpr h1α.ne')]
  · rintro ⟨hα, ⟨hq_diff, hq_re⟩, hq0⟩
    have h1α : 0 < 1 - α := sub_pos.mpr hα
    have h1αc : ((1 - α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1α.ne'
    have hp_eq : p = fun z ↦ (α : ℂ) + ((1 - α : ℝ) : ℂ) *
        ((p z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)) := by
      ext z
      rw [mul_div_cancel₀ _ h1αc]
      ring
    refine ⟨hα, ?_, ?_, fun z hz ↦ ?_⟩
    · rw [hp_eq]
      exact (differentiableOn_const (α : ℂ)).add ((differentiableOn_const _).mul hq_diff)
    · have h0 : p 0 = (α : ℂ) + ((1 - α : ℝ) : ℂ) * 1 := by
        rw [← hq0, mul_div_cancel₀ _ h1αc]
        ring
      rw [h0, mul_one]
      push_cast
      ring
    · have hqz : 0 ≤ ((p z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)).re := hq_re z hz
      rw [div_ofReal_re, sub_re, ofReal_re, le_div_iff₀' h1α] at hqz
      linarith

/-- Every function in `PaperLib.Complex.IsCaratheodoryOrder α` has strictly larger real part
than `α` throughout `Metric.ball (0 : ℂ) 1`. -/
theorem IsCaratheodoryOrder.lt_re {α : ℝ} {p : ℂ → ℂ} (hp : IsCaratheodoryOrder α p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : α < (p z).re := by
  obtain ⟨hα, hq⟩ := isCaratheodoryOrder_iff_isNormalizedCaratheodory.mp hp
  have hpos := hq.re_pos hz
  rw [div_ofReal_re, sub_re, ofReal_re, div_pos_iff_of_pos_right (sub_pos.mpr hα)] at hpos
  linarith

/-- For `0 ≤ α`, every function in `PaperLib.Complex.IsCaratheodoryOrder α` is nowhere
vanishing on `Metric.ball (0 : ℂ) 1`. -/
theorem IsCaratheodoryOrder.ne_zero {α : ℝ} {p : ℂ → ℂ} (hp : IsCaratheodoryOrder α p)
    (hα : 0 ≤ α) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : p z ≠ 0 := fun h0 ↦ by
  have hlt := hp.lt_re hz
  rw [h0, zero_re] at hlt
  linarith

/-- **Cayley–Schwarz parameterization of `PaperLib.Complex.IsCaratheodoryOrder α`.** Every `p`
in `IsCaratheodoryOrder α` admits a Schwarz map `ω` with `deriv ω 0 = deriv p 0 / (2 * (1 - α))`
such that `p z = (1 + (1 - 2α) ω(z)) / (1 - ω(z))` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsCaratheodoryOrder.exists_schwarzMap {α : ℝ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryOrder α p) :
    ∃ ω, IsSchwarzMap ω ∧ deriv ω 0 = deriv p 0 / (2 * ((1 - α : ℝ) : ℂ)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        p z = (1 + ((1 - 2 * α : ℝ) : ℂ) * ω z) / (1 - ω z) := by
  obtain ⟨hα, hq⟩ := isCaratheodoryOrder_iff_isNormalizedCaratheodory.mp hp
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have h1αc : ((1 - α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1α.ne'
  let q : ℂ → ℂ := fun z ↦ (p z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)
  have hq' : IsNormalizedCaratheodory q := hq
  obtain ⟨hω_diff, hω0, hω_norm, hq_eq⟩ := hq'.cayleySchwarzMap_spec
  let ω : ℂ → ℂ := cayleySchwarzMap q
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr
    ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)),
      hω0⟩
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hrel : (fun z ↦ q z * (1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    have h1ω : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    have hqz : q z = (1 + ω z) / (1 - ω z) := hq_eq z hz
    rw [hqz, div_mul_cancel₀ _ h1ω]
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hq').1).1
  have hq0 : q 0 = 1 := (isNormalizedCaratheodory_iff.mp hq').2
  have hqd : HasDerivAt q (deriv q 0) 0 :=
    (hq_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
  have hωd : HasDerivAt ω (deriv ω 0) 0 :=
    (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
  have hL : HasDerivAt (fun z ↦ q z * (1 - ω z)) (deriv q 0 * (1 - ω 0) + q 0 * -deriv ω 0) 0 :=
    hqd.fun_mul (hωd.const_sub 1)
  have hR : HasDerivAt (fun z ↦ 1 + ω z) (deriv ω 0) 0 := hωd.const_add 1
  have hq_deriv_eq : deriv q 0 = 2 * deriv ω 0 := by
    have hEq := hL.deriv.symm.trans (hrel.deriv_eq.trans hR.deriv)
    simp only [hq0, hω.map_zero, sub_zero, mul_one, one_mul] at hEq
    linear_combination hEq
  have hp_at : HasDerivAt p (deriv p 0) 0 :=
    (hp.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
  have hq_deriv_p : deriv q 0 = deriv p 0 / ((1 - α : ℝ) : ℂ) :=
    ((hp_at.sub_const (α : ℂ)).div_const ((1 - α : ℝ) : ℂ)).deriv
  have hω_deriv0 : deriv ω 0 = deriv p 0 / (2 * ((1 - α : ℝ) : ℂ)) := by
    rw [hq_deriv_p, div_eq_iff h1αc] at hq_deriv_eq
    rw [eq_div_iff (mul_ne_zero two_ne_zero h1αc)]
    linear_combination -hq_deriv_eq
  refine ⟨ω, hω, hω_deriv0, fun z hz ↦ ?_⟩
  have h1ω : 1 - ω z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
  have hqz : q z = (1 + ω z) / (1 - ω z) := hq_eq z hz
  have hp_from_q : p z = (α : ℂ) + ((1 - α : ℝ) : ℂ) * ((1 + ω z) / (1 - ω z)) := by
    rw [← hqz]
    change p z = (α : ℂ) + ((1 - α : ℝ) : ℂ) * ((p z - (α : ℂ)) / ((1 - α : ℝ) : ℂ))
    rw [mul_div_cancel₀ _ h1αc]
    ring
  rw [hp_from_q]
  field_simp [h1ω]
  push_cast
  ring

/-- Sharp first-derivative bound for `PaperLib.Complex.IsCaratheodoryOrder α`:
`‖deriv p 0‖ ≤ 2 * (1 - α)`. -/
theorem IsCaratheodoryOrder.norm_deriv_zero_le {α : ℝ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryOrder α p) : ‖deriv p 0‖ ≤ 2 * (1 - α) := by
  obtain ⟨ω, hω, hω_deriv0, _⟩ := hp.exists_schwarzMap
  have h1α : 0 < 1 - α := sub_pos.mpr hp.lt_one
  have hω1 : ‖deriv ω 0‖ ≤ 1 := by
    simpa [dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos)
  rw [hω_deriv0, norm_div, norm_mul, _root_.Complex.norm_ofNat, _root_.Complex.norm_real,
    Real.norm_of_nonneg h1α.le] at hω1
  rwa [div_le_one (by positivity)] at hω1

end CaratheodoryOrderClass

/-! ### McCarty's 1972 logarithmic derivative estimate -/

section McCartyBound

private lemma one_sub_mul_one_add_le_norm {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (1 - ‖w‖) * (1 + (1 - 2 * α) * ‖w‖) ≤
      ‖(1 - w) * (1 + ((1 - 2 * α : ℝ) : ℂ) * w)‖ := by
  by_cases hαhalf : α ≤ 1 / 2
  · have h2α : 0 ≤ 2 * α := by linarith
    have h12α : 0 ≤ 1 - 2 * α := by linarith
    have hid : (1 - w) * (1 + ((1 - 2 * α : ℝ) : ℂ) * w) =
        1 - (((2 * α : ℝ) : ℂ) * w + ((1 - 2 * α : ℝ) : ℂ) * w ^ 2) := by
      push_cast
      ring
    have htri : ‖((2 * α : ℝ) : ℂ) * w + ((1 - 2 * α : ℝ) : ℂ) * w ^ 2‖ ≤
        2 * α * ‖w‖ + (1 - 2 * α) * ‖w‖ ^ 2 := by
      calc ‖((2 * α : ℝ) : ℂ) * w + ((1 - 2 * α : ℝ) : ℂ) * w ^ 2‖
          ≤ ‖((2 * α : ℝ) : ℂ) * w‖ + ‖((1 - 2 * α : ℝ) : ℂ) * w ^ 2‖ := norm_add_le _ _
        _ = 2 * α * ‖w‖ + (1 - 2 * α) * ‖w‖ ^ 2 := by
            rw [norm_mul, norm_mul, norm_pow, _root_.Complex.norm_real, _root_.Complex.norm_real,
              Real.norm_of_nonneg h2α, Real.norm_of_nonneg h12α]
    have hsub := norm_sub_norm_le (1 : ℂ) (((2 * α : ℝ) : ℂ) * w + ((1 - 2 * α : ℝ) : ℂ) * w ^ 2)
    rw [norm_one, ← hid] at hsub
    nlinarith
  · push Not at hαhalf
    have h2α1 : 0 < 2 * α - 1 := by linarith
    have h1 : 1 - ‖w‖ ≤ ‖1 - w‖ := by simpa using norm_sub_norm_le (1 : ℂ) w
    have h2 : 1 + (1 - 2 * α) * ‖w‖ ≤ ‖1 + ((1 - 2 * α : ℝ) : ℂ) * w‖ := by
      have hid : (1 : ℂ) + ((1 - 2 * α : ℝ) : ℂ) * w = 1 - ((2 * α - 1 : ℝ) : ℂ) * w := by
        push_cast
        ring
      have hsub := norm_sub_norm_le (1 : ℂ) (((2 * α - 1 : ℝ) : ℂ) * w)
      rw [norm_one, norm_mul, _root_.Complex.norm_real, Real.norm_of_nonneg h2α1.le,
        ← hid] at hsub
      linarith
    have _h1_nn : 0 ≤ 1 - ‖w‖ := by linarith
    have h2_nn : 0 ≤ 1 + (1 - 2 * α) * ‖w‖ := by nlinarith
    rw [norm_mul]
    exact mul_le_mul h1 h2 h2_nn (norm_nonneg _)

private lemma norm_le_add_div_one_add_mul_of_pseudoHyperbolic {ψ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hψ_maps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1))
    {b z : ℂ} (hb0 : ψ 0 = b) (hb_lt : ‖b‖ < 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖ψ z‖ ≤ (‖z‖ + ‖b‖) / (1 + ‖b‖ * ‖z‖) := by
  have hsp := TauCeti.pseudoHyperbolicExpr_map_le hψ_diff hψ_maps hz (mem_ball_self one_pos)
  rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_zero_right, hb0, norm_div]
    at hsp
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hs1 : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
  have hden_pos : 0 < ‖1 - starRingEnd ℂ b * ψ z‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hs1.le hb_lt
  have hnum_le : ‖ψ z - b‖ ≤ ‖z‖ * ‖1 - starRingEnd ℂ b * ψ z‖ := (div_le_iff₀ hden_pos).mp hsp
  have hsq_le : ‖ψ z - b‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖1 - starRingEnd ℂ b * ψ z‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg (ψ z - b)) hnum_le
    simpa [sq, mul_assoc, mul_left_comm, mul_comm] using this
  have hdef := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (ψ z) b
  have h1r2_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1
  have hden_lower : 1 - ‖b‖ * ‖ψ z‖ ≤ ‖1 - starRingEnd ℂ b * ψ z‖ := by
    have hsub := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ b * ψ z)
    simpa [norm_one, norm_mul, _root_.Complex.norm_conj] using hsub
  have hbs_pos : 0 < 1 - ‖b‖ * ‖ψ z‖ := by nlinarith [norm_nonneg b, norm_nonneg (ψ z)]
  have hden_sq_lower : (1 - ‖b‖ * ‖ψ z‖) ^ 2 ≤ ‖1 - starRingEnd ℂ b * ψ z‖ ^ 2 :=
    sq_le_sq' (by linarith) hden_lower
  have hineq1 : (1 - ‖z‖ ^ 2) * (1 - ‖b‖ * ‖ψ z‖) ^ 2 ≤ (1 - ‖ψ z‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
    calc (1 - ‖z‖ ^ 2) * (1 - ‖b‖ * ‖ψ z‖) ^ 2
        ≤ (1 - ‖z‖ ^ 2) * ‖1 - starRingEnd ℂ b * ψ z‖ ^ 2 := by gcongr
      _ ≤ ‖1 - starRingEnd ℂ b * ψ z‖ ^ 2 - ‖ψ z - b‖ ^ 2 := by linarith
      _ = (1 - ‖ψ z‖ ^ 2) * (1 - ‖b‖ ^ 2) := hdef
  have hineq2 : (‖ψ z‖ - ‖b‖) ^ 2 ≤ (‖z‖ * (1 - ‖b‖ * ‖ψ z‖)) ^ 2 := by linarith
  have hlin : ‖ψ z‖ - ‖b‖ ≤ ‖z‖ * (1 - ‖b‖ * ‖ψ z‖) := by
    by_cases hs_ge : ‖b‖ ≤ ‖ψ z‖
    · exact (abs_of_nonneg (sub_nonneg.mpr hs_ge)) ▸
        (abs_le_of_sq_le_sq' hineq2 (by positivity)).2
    · linarith [show 0 ≤ ‖z‖ * (1 - ‖b‖ * ‖ψ z‖) by positivity]
  have hden2 : 0 < 1 + ‖b‖ * ‖z‖ := by positivity
  rw [le_div_iff₀ hden2]
  linarith

private lemma isSchwarzMap_dslope_diff_and_eq {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    DifferentiableOn ℂ (dslope ω 0) (Metric.ball 0 1) ∧
      (∀ z : ℂ, ω z = z * dslope ω 0 z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv ω z = dslope ω 0 z + z * deriv (dslope ω 0) z := by
  let ψ : ℂ → ℂ := dslope ω 0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
  have hω_eq : ∀ z : ℂ, ω z = z * ψ z := fun z ↦ by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
    exact h.symm
  refine ⟨hψ_diff, hω_eq, fun z hz ↦ ?_⟩
  have hψd : HasDerivAt ψ (deriv ψ z) z :=
    (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hωd : HasDerivAt ω (1 * ψ z + z * deriv ψ z) z := by
    rw [show ω = fun w ↦ w * ψ w from funext hω_eq]
    exact (hasDerivAt_id' z).fun_mul hψd
  simpa [one_mul] using hωd.deriv

private lemma mul_deriv_div_eq_of_schwarzMap {α : ℝ} {p ω : ℂ → ℂ}
    (hp_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z ≠ 0) (hω : IsSchwarzMap ω)
    (hp_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = (1 + ((1 - 2 * α : ℝ) : ℂ) * ω z) / (1 - ω z))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv p z / p z =
      ((2 * (1 - α) : ℝ) : ℂ) * z * (dslope ω 0 z + z * deriv (dslope ω 0) z) /
        ((1 - z * dslope ω 0 z) * (1 + ((1 - 2 * α : ℝ) : ℂ) * (z * dslope ω 0 z))) := by
  obtain ⟨_, hω_eq, hω_deriv⟩ := isSchwarzMap_dslope_diff_and_eq hω
  have h1ω : 1 - ω z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
  have hev : p =ᶠ[𝓝 z] fun w ↦ (1 + ((1 - 2 * α : ℝ) : ℂ) * ω w) / (1 - ω w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hp_eq
  have hωd : HasDerivAt ω (deriv ω z) z :=
    (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hnum : HasDerivAt (fun w ↦ 1 + ((1 - 2 * α : ℝ) : ℂ) * ω w)
      (((1 - 2 * α : ℝ) : ℂ) * deriv ω z) z :=
    (hωd.const_mul _).const_add 1
  have hden : HasDerivAt (fun w ↦ 1 - ω w) (-deriv ω z) z := hωd.const_sub 1
  have hdiv : HasDerivAt (fun w ↦ (1 + ((1 - 2 * α : ℝ) : ℂ) * ω w) / (1 - ω w))
      ((((1 - 2 * α : ℝ) : ℂ) * deriv ω z * (1 - ω z) -
          (1 + ((1 - 2 * α : ℝ) : ℂ) * ω z) * -deriv ω z) / (1 - ω z) ^ 2) z :=
    hnum.div hden h1ω
  have hpd : deriv p z =
      ((2 * (1 - α) : ℝ) : ℂ) * deriv ω z / (1 - ω z) ^ 2 := by
    rw [hev.deriv_eq, hdiv.deriv]
    congr 1
    push_cast
    ring
  have hnum_ne : 1 + ((1 - 2 * α : ℝ) : ℂ) * ω z ≠ 0 := by
    intro h0
    apply hp_ne z hz
    rw [hp_eq z hz, h0, zero_div]
  rw [hpd, hp_eq z hz, hω_deriv z hz, ← hω_eq z]
  field_simp [h1ω, hnum_ne]

/-- **McCarty's 1972 logarithmic derivative inequality for
`PaperLib.Complex.IsCaratheodoryOrder`.**
For `0 ≤ α < 1`, `p` in `PaperLib.Complex.IsCaratheodoryOrder α` with
`deriv p 0 = 2 * b * (1 - α)` and `‖b‖ ≤ 1`, and every `z ∈ Metric.ball (0 : ℂ) 1`,
`‖z * deriv p z / p z‖` is bounded above by
`(2 * (1 - α) * ‖z‖ / (1 - ‖z‖ ^ 2)) * (‖b‖ * ‖z‖ ^ 2 + 2 * ‖z‖ + ‖b‖) /`
`((1 - 2 * α) * ‖z‖ ^ 2 + 2 * (1 - α) * ‖b‖ * ‖z‖ + 1)`. -/
theorem IsCaratheodoryOrder.norm_mul_deriv_div_le {α : ℝ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryOrder α p) (hα : 0 ≤ α) {b : ℂ}
    (hb_eq : deriv p 0 = 2 * b * ((1 - α : ℝ) : ℂ)) (hb : ‖b‖ ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z * deriv p z / p z‖ ≤
      (2 * (1 - α) * ‖z‖ / (1 - ‖z‖ ^ 2)) * (‖b‖ * ‖z‖ ^ 2 + 2 * ‖z‖ + ‖b‖) /
        ((1 - 2 * α) * ‖z‖ ^ 2 + 2 * (1 - α) * ‖b‖ * ‖z‖ + 1) := by
  obtain ⟨ω, hω, hω_deriv0, hp_eq⟩ := hp.exists_schwarzMap
  have hα1 : α < 1 := hp.lt_one
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1αc : ((1 - α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1α.ne'
  have hω_d0 : deriv ω 0 = b := by
    rw [hω_deriv0, hb_eq]
    field_simp [h1αc]
  let ψ : ℂ → ℂ := dslope ω 0
  have hψ0 : ψ 0 = b := (dslope_same ω 0).trans hω_d0
  obtain ⟨hψ_diff, _, _⟩ := isSchwarzMap_dslope_diff_and_eq hω
  have hψ_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖ψ w‖ ≤ 1 := fun w hw ↦ hω.norm_dslope_le_one hw
  have hlog := mul_deriv_div_eq_of_schwarzMap (fun w hw ↦ hp.ne_zero hα hw) hω hp_eq hz
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have h1r2_pos : 0 < 1 - r ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hr1
  have hden_pos : 0 < (1 - 2 * α) * r ^ 2 + 2 * (1 - α) * ‖b‖ * r + 1 := by
    have _hsplit : (1 - 2 * α) * r ^ 2 + 1 = (1 - r ^ 2) + 2 * (1 - α) * r ^ 2 := by ring
    have hpos1 : 0 < (1 - r ^ 2) + 2 * (1 - α) * r ^ 2 := by nlinarith [sq_nonneg r]
    have hpos2 : 0 ≤ 2 * (1 - α) * ‖b‖ * r := by positivity
    linarith
  rcases hb.eq_or_lt with hb1 | hb_lt
  · have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) 0 := fun w hw ↦ by
      simp only [Function.comp_apply, hψ0, hb1]
      exact hψ_norm w hw
    have hconst : Set.EqOn ψ (Function.const ℂ (ψ 0)) (Metric.ball 0 1) :=
      eq_const_of_exists_max hψ_diff (mem_ball_self one_pos) hismax
    have hψz : dslope ω 0 z = b := (hconst hz).trans hψ0
    have hψ'z : deriv (dslope ω 0) z = 0 := by
      rw [(hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
      exact deriv_const z (ψ 0)
    rw [hlog, hψz, hψ'z, mul_zero, add_zero, norm_div, norm_mul, norm_mul,
      _root_.Complex.norm_real, Real.norm_of_nonneg (by positivity), hb1, mul_one]
    have hzb : ‖z * b‖ ≤ 1 := by rw [norm_mul, hb1, mul_one]; exact hr1.le
    have hden_lb := one_sub_mul_one_add_le_norm hα hα1 hzb
    have hzb_eq : ‖z * b‖ = r := by rw [norm_mul, hb1, mul_one]
    rw [hzb_eq] at hden_lb
    have hden_prod_pos : 0 < (1 - r) * (1 + (1 - 2 * α) * r) := by
      have : 0 < 1 + (1 - 2 * α) * r := by nlinarith
      exact mul_pos (sub_pos.mpr hr1) this
    calc 2 * (1 - α) * r / ‖(1 - z * b) * (1 + ((1 - 2 * α : ℝ) : ℂ) * (z * b))‖
        ≤ 2 * (1 - α) * r / ((1 - r) * (1 + (1 - 2 * α) * r)) :=
          div_le_div_of_nonneg_left (by positivity) hden_prod_pos hden_lb
      _ = (2 * (1 - α) * r / (1 - r ^ 2)) * (1 * r ^ 2 + 2 * r + 1) /
            ((1 - 2 * α) * r ^ 2 + 2 * (1 - α) * 1 * r + 1) := by
          have h1r_add : 1 + r ≠ 0 := by linarith
          have h1r_sub : 1 - r ≠ 0 := by linarith
          have h2 : 1 + (1 - 2 * α) * r ≠ 0 := by nlinarith
          have hden_fac : (1 - 2 * α) * r ^ 2 + 2 * (1 - α) * 1 * r + 1 =
              (1 + r) * (1 + (1 - 2 * α) * r) := by ring
          have h1r2_fac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
          have hnum_fac : 1 * r ^ 2 + 2 * r + 1 = (1 + r) ^ 2 := by ring
          rw [hden_fac, h1r2_fac, hnum_fac]
          field_simp [h1r_add, h1r_sub, h2]
  · have hψ_maps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (hψ_norm w hw) fun hmax ↦ ?_
      have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) w := fun u hu ↦ by
        simp only [Function.comp_apply, hmax]
        exact hψ_norm u hu
      have hconst : Set.EqOn ψ (Function.const ℂ (ψ w)) (Metric.ball 0 1) :=
        eq_const_of_exists_max hψ_diff hw hismax
      have h0 : ‖ψ 0‖ = 1 := by rw [hconst (mem_ball_self one_pos)]; exact hmax
      rw [hψ0] at h0
      linarith
    have hs_lt : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
    set s : ℝ := ‖ψ z‖
    have _hs0 : 0 ≤ s := norm_nonneg _
    have hs_max : s ≤ (r + ‖b‖) / (1 + ‖b‖ * r) :=
      norm_le_add_div_one_add_mul_of_pseudoHyperbolic hψ_diff hψ_maps hψ0 hb_lt hz
    have hderiv_le : ‖deriv ψ z‖ ≤ (1 - s ^ 2) / (1 - r ^ 2) := by
      have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hψ_diff hψ_maps hz
      have h1s2_pos : 0 < 1 - s ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hs_lt
      rw [div_le_div_iff₀ h1s2_pos h1r2_pos, one_mul] at hsp
      rwa [le_div_iff₀ h1r2_pos]
    have hnum_le : ‖ψ z + z * deriv ψ z‖ ≤ (r + s) * (1 - r * s) / (1 - r ^ 2) := by
      calc ‖ψ z + z * deriv ψ z‖
          ≤ ‖ψ z‖ + ‖z * deriv ψ z‖ := norm_add_le _ _
        _ = s + r * ‖deriv ψ z‖ := by rw [norm_mul]
        _ ≤ s + r * ((1 - s ^ 2) / (1 - r ^ 2)) := by gcongr
        _ = (r + s) * (1 - r * s) / (1 - r ^ 2) := by
            field_simp [h1r2_pos.ne']
            ring
    have hzψ_norm : ‖z * ψ z‖ = r * s := norm_mul z (ψ z)
    have hzψ_le : ‖z * ψ z‖ ≤ 1 := by rw [hzψ_norm]; nlinarith
    have hden_lb := one_sub_mul_one_add_le_norm hα hα1 hzψ_le
    rw [hzψ_norm] at hden_lb
    have h1rs_pos : 0 < 1 - r * s := by nlinarith
    have h1_2α_rs_pos : 0 < 1 + (1 - 2 * α) * (r * s) := by
      have _hsp : (1 - 2 * α) * (r * s) + 1 = (1 - r * s) + 2 * (1 - α) * (r * s) := by ring
      have hpos_rs : 0 ≤ 2 * (1 - α) * (r * s) := by positivity
      linarith
    have hprod_pos : 0 < (1 - r * s) * (1 + (1 - 2 * α) * (r * s)) :=
      mul_pos h1rs_pos h1_2α_rs_pos
    have hstep1 : ‖z * deriv p z / p z‖ ≤
        (2 * (1 - α) * r / (1 - r ^ 2)) * ((r + s) / (1 + (1 - 2 * α) * r * s)) := by
      rw [hlog, norm_div, norm_mul, norm_mul, _root_.Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      calc 2 * (1 - α) * r * ‖ψ z + z * deriv ψ z‖ /
            ‖(1 - z * ψ z) * (1 + ((1 - 2 * α : ℝ) : ℂ) * (z * ψ z))‖
          ≤ 2 * (1 - α) * r * ((r + s) * (1 - r * s) / (1 - r ^ 2)) /
              ((1 - r * s) * (1 + (1 - 2 * α) * (r * s))) := by
            exact div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hnum_le (by positivity)) hprod_pos hden_lb
        _ = (2 * (1 - α) * r / (1 - r ^ 2)) * ((r + s) / (1 + (1 - 2 * α) * r * s)) := by
            field_simp [h1r2_pos.ne', h1rs_pos.ne', h1_2α_rs_pos.ne']
    let smax : ℝ := (r + ‖b‖) / (1 + ‖b‖ * r)
    have h1br_pos : 0 < 1 + ‖b‖ * r := by positivity
    have hsmax_lt : smax < 1 := by
      rw [div_lt_one h1br_pos]
      nlinarith
    have h1_2α_rsmax_pos : 0 < 1 + (1 - 2 * α) * r * smax := by
      have _hsmax_nn : 0 ≤ smax := by positivity
      have _hsp : (1 - 2 * α) * r * smax + 1 = (1 - r * smax) + 2 * (1 - α) * (r * smax) := by
        ring
      have hpos_m : 0 ≤ 2 * (1 - α) * (r * smax) := by positivity
      have h1rm : 0 < 1 - r * smax := by nlinarith
      linarith
    have hmono : (r + s) / (1 + (1 - 2 * α) * r * s) ≤
        (r + smax) / (1 + (1 - 2 * α) * r * smax) := by
      rw [div_le_div_iff₀ (by linarith) h1_2α_rsmax_pos]
      have _hdiff : (r + smax) * (1 + (1 - 2 * α) * r * s) -
          (r + s) * (1 + (1 - 2 * α) * r * smax) =
          (smax - s) * ((1 - r ^ 2) + 2 * α * r ^ 2) := by ring
      have hpos_fac : 0 ≤ (smax - s) * ((1 - r ^ 2) + 2 * α * r ^ 2) :=
        mul_nonneg (sub_nonneg.mpr hs_max) (by nlinarith [sq_nonneg r])
      linarith
    have hsimplify : (r + smax) / (1 + (1 - 2 * α) * r * smax) =
        (‖b‖ * r ^ 2 + 2 * r + ‖b‖) / ((1 - 2 * α) * r ^ 2 + 2 * (1 - α) * ‖b‖ * r + 1) := by
      dsimp only [smax]
      field_simp [h1br_pos.ne', hden_pos.ne']
      ring
    calc ‖z * deriv p z / p z‖
        ≤ (2 * (1 - α) * r / (1 - r ^ 2)) * ((r + s) / (1 + (1 - 2 * α) * r * s)) := hstep1
      _ ≤ (2 * (1 - α) * r / (1 - r ^ 2)) * ((r + smax) / (1 + (1 - 2 * α) * r * smax)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = (2 * (1 - α) * r / (1 - r ^ 2)) * (‖b‖ * r ^ 2 + 2 * r + ‖b‖) /
            ((1 - 2 * α) * r ^ 2 + 2 * (1 - α) * ‖b‖ * r + 1) := by
          rw [hsimplify, mul_div_assoc']

/-- **McCarty's 1972 logarithmic derivative inequality for `Complex.IsNormalizedCaratheodory`.**
Specialization of `PaperLib.Complex.IsCaratheodoryOrder.norm_mul_deriv_div_le` at `α = 0`. -/
theorem IsNormalizedCaratheodory.norm_mul_deriv_div_le {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {b : ℂ} (hb_eq : deriv p 0 = 2 * b)
    (hb : ‖b‖ ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z * deriv p z / p z‖ ≤
      (2 * ‖z‖ / (1 - ‖z‖ ^ 2)) * (‖b‖ * ‖z‖ ^ 2 + 2 * ‖z‖ + ‖b‖) /
        (‖z‖ ^ 2 + 2 * ‖b‖ * ‖z‖ + 1) := by
  have hp0 : IsCaratheodoryOrder 0 p :=
    isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mpr hp
  have hb_eq0 : deriv p 0 = 2 * b * ((1 - (0 : ℝ) : ℝ) : ℂ) := by simpa using hb_eq
  simpa using hp0.norm_mul_deriv_div_le le_rfl hb_eq0 hb hz

end McCartyBound

/-! ### McCarty's rational extremal family, sharpness, and witnesses -/

section ExtremalAndWitnesses

/-- The rational McCarty extremal function
`p_{α, b}(z) = (1 + (conj b + (1 - 2α) b) z + (1 - 2α) z^2) / (1 + (conj b - b) z - z^2)`. -/
noncomputable def mccartyExtremal (α : ℝ) (b z : ℂ) : ℂ :=
  (1 + (starRingEnd ℂ b + ((1 - 2 * α : ℝ) : ℂ) * b) * z + ((1 - 2 * α : ℝ) : ℂ) * z ^ 2) /
    (1 + (starRingEnd ℂ b - b) * z - z ^ 2)

/-- Definitional formula for `PaperLib.Complex.mccartyExtremal α b` as a function `ℂ → ℂ`. -/
theorem mccartyExtremal_def (α : ℝ) (b : ℂ) :
    mccartyExtremal α b = fun z ↦
      (1 + (starRingEnd ℂ b + ((1 - 2 * α : ℝ) : ℂ) * b) * z + ((1 - 2 * α : ℝ) : ℂ) * z ^ 2) /
        (1 + (starRingEnd ℂ b - b) * z - z ^ 2) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Complex.mccartyExtremal`. -/
@[simp, grind =]
theorem mccartyExtremal_apply (α : ℝ) (b z : ℂ) :
    mccartyExtremal α b z =
      (1 + (starRingEnd ℂ b + ((1 - 2 * α : ℝ) : ℂ) * b) * z + ((1 - 2 * α : ℝ) : ℂ) * z ^ 2) /
        (1 + (starRingEnd ℂ b - b) * z - z ^ 2) := by
  rfl

/-- Every McCarty extremal function takes the value `1` at `0`. -/
theorem mccartyExtremal_zero (α : ℝ) (b : ℂ) : mccartyExtremal α b 0 = 1 := by
  simp

/-- For every `α < 1` and `‖b‖ ≤ 1`, `PaperLib.Complex.mccartyExtremal α b` belongs to
`PaperLib.Complex.IsCaratheodoryOrder α`. -/
theorem isCaratheodoryOrder_mccartyExtremal {α : ℝ} (hα : α < 1) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    IsCaratheodoryOrder α (mccartyExtremal α b) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have h1αc : ((1 - α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1α.ne'
  rcases hb.eq_or_lt with hb1 | hb_lt
  · let ω : ℂ → ℂ := fun z ↦ b * z
    refine isCaratheodoryOrder_iff_isNormalizedCaratheodory.mpr ⟨hα, ?_⟩
    refine isNormalizedCaratheodory_iff_exists_schwarz.mpr ⟨ω, ?_, by simp [ω], ?_, ?_⟩
    · exact (differentiableOn_const b).mul differentiableOn_id
    · intro z _
      rw [norm_mul, hb1, one_mul]
    · intro z hz
      have hconj : starRingEnd ℂ b * b = 1 := by
        rw [conj_mul', hb1]
        norm_num
      have h1cz : 1 + starRingEnd ℂ b * z ≠ 0 := by
        have hlt : ‖-(starRingEnd ℂ b * z)‖ < 1 := by
          rw [norm_neg, norm_mul, _root_.Complex.norm_conj, hb1, one_mul]
          exact mem_ball_zero_iff.mp hz
        simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
      have hden_fac : 1 + (starRingEnd ℂ b - b) * z - z ^ 2 =
          (1 + starRingEnd ℂ b * z) * (1 - b * z) := by
        linear_combination z ^ 2 * hconj
      have hnum_fac : 1 + (starRingEnd ℂ b + ((1 - 2 * α : ℝ) : ℂ) * b) * z +
          ((1 - 2 * α : ℝ) : ℂ) * z ^ 2 =
          (1 + starRingEnd ℂ b * z) * (1 + ((1 - 2 * α : ℝ) : ℂ) * (b * z)) := by
        linear_combination -((1 - 2 * α : ℝ) : ℂ) * z ^ 2 * hconj
      have h1bz : 1 - b * z ≠ 0 := by
        have hlt : ‖b * z‖ < 1 := by
          rw [norm_mul, hb1, one_mul]
          exact mem_ball_zero_iff.mp hz
        exact (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
      dsimp only [ω]
      rw [mccartyExtremal_apply, hden_fac, hnum_fac, mul_div_mul_left _ _ h1cz]
      field_simp [h1αc, h1bz]
      push_cast
      ring
  · let ψ : ℂ → ℂ := fun z ↦ (z - (-b)) / (1 - starRingEnd ℂ (-b) * z)
    let ω : ℂ → ℂ := fun z ↦ z * ψ z
    have hneg : ‖-b‖ < 1 := by simpa using hb_lt
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
      TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg
    have hψ_maps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) :=
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg
    refine isCaratheodoryOrder_iff_isNormalizedCaratheodory.mpr ⟨hα, ?_⟩
    refine isNormalizedCaratheodory_iff_exists_schwarz.mpr
      ⟨ω, differentiableOn_id.mul hψ_diff, by simp [ω], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg z) (mem_ball_zero_iff.mp (hψ_maps hz)).le
    · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hD : 1 + starRingEnd ℂ b * z ≠ 0 := by
        have hlt : ‖-(starRingEnd ℂ b * z)‖ < 1 := by
          rw [norm_neg, norm_mul, _root_.Complex.norm_conj]
          exact (mul_le_of_le_one_left (norm_nonneg z) hb_lt.le).trans_lt hz1
        simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
      have hω_le : ‖ω z‖ ≤ ‖z‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg z) (mem_ball_zero_iff.mp (hψ_maps hz)).le
      have h1ω : 1 - ω z ≠ 0 :=
        (isUnit_one_sub_of_norm_lt_one (hω_le.trans_lt hz1)).ne_zero
      have hψ_simp : ψ z = (z + b) / (1 + starRingEnd ℂ b * z) := by
        simp [ψ, sub_neg_eq_add]
      have hden_eq : 1 + (starRingEnd ℂ b - b) * z - z ^ 2 =
          (1 + starRingEnd ℂ b * z) * (1 - ω z) := by
        dsimp only [ω]
        rw [hψ_simp]
        field_simp [hD]
        ring
      have hnum_eq : (1 + (starRingEnd ℂ b + ((1 - 2 * α : ℝ) : ℂ) * b) * z +
          ((1 - 2 * α : ℝ) : ℂ) * z ^ 2) -
          (α : ℂ) * (1 + (starRingEnd ℂ b - b) * z - z ^ 2) =
          ((1 - α : ℝ) : ℂ) * ((1 + starRingEnd ℂ b * z) * (1 + ω z)) := by
        dsimp only [ω]
        rw [hψ_simp]
        have hmul_w : z * ((z + b) / (1 + starRingEnd ℂ b * z)) * (1 + starRingEnd ℂ b * z) =
            z * (z + b) := by
          rw [mul_assoc, div_mul_cancel₀ _ hD]
        have hexp : (1 + starRingEnd ℂ b * z) *
            (1 + z * ((z + b) / (1 + starRingEnd ℂ b * z))) =
            1 + (starRingEnd ℂ b + b) * z + z ^ 2 := by
          linear_combination hmul_w
        rw [hexp]
        push_cast
        ring
      have hden_ne : 1 + (starRingEnd ℂ b - b) * z - z ^ 2 ≠ 0 := by
        rw [hden_eq]
        exact mul_ne_zero hD h1ω
      have hsub : mccartyExtremal α b z - (α : ℂ) =
          ((1 - α : ℝ) : ℂ) * ((1 + starRingEnd ℂ b * z) * (1 + ω z)) /
            ((1 + starRingEnd ℂ b * z) * (1 - ω z)) := by
        rw [mccartyExtremal_apply, eq_div_iff (mul_ne_zero hD h1ω), sub_mul, ← hden_eq,
          div_mul_cancel₀ _ hden_ne, hnum_eq]
      rw [hsub, div_div, mul_comm ((1 + starRingEnd ℂ b * z) * (1 - ω z)) _,
        mul_div_mul_left _ _ h1αc, mul_div_mul_left _ _ hD]

private lemma hasDerivAt_mccartyExtremal {α : ℝ} {b z : ℂ}
    (hden : 1 + (starRingEnd ℂ b - b) * z - z ^ 2 ≠ 0) :
    HasDerivAt (mccartyExtremal α b)
      (((starRingEnd ℂ b + ((1 - 2 * α : ℝ) : ℂ) * b + 2 * ((1 - 2 * α : ℝ) : ℂ) * z) *
          (1 + (starRingEnd ℂ b - b) * z - z ^ 2) -
        (1 + (starRingEnd ℂ b + ((1 - 2 * α : ℝ) : ℂ) * b) * z +
          ((1 - 2 * α : ℝ) : ℂ) * z ^ 2) * (starRingEnd ℂ b - b - 2 * z)) /
        (1 + (starRingEnd ℂ b - b) * z - z ^ 2) ^ 2) z := by
  let A : ℂ := starRingEnd ℂ b + ((1 - 2 * α : ℝ) : ℂ) * b
  let B : ℂ := starRingEnd ℂ b - b
  let C : ℂ := ((1 - 2 * α : ℝ) : ℂ)
  have hN : HasDerivAt (fun w : ℂ ↦ 1 + A * w + C * w ^ 2) (A + 2 * C * z) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + A * w) A z := by
      simpa using ((hasDerivAt_id' z).const_mul A).const_add 1
    have h2 : HasDerivAt (fun w : ℂ ↦ C * w ^ 2) (2 * C * z) z := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 z).const_mul C
    exact h1.add h2
  have hD : HasDerivAt (fun w : ℂ ↦ 1 + B * w - w ^ 2) (B - 2 * z) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + B * w) B z := by
      simpa using ((hasDerivAt_id' z).const_mul B).const_add 1
    have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    exact h1.sub h2
  rw [mccartyExtremal_def]
  exact hN.div hD hden

/-- The first derivative of `PaperLib.Complex.mccartyExtremal α b` at `0` equals
`2 * b * ((1 - α : ℝ) : ℂ)` for all `α : ℝ` and `b : ℂ`. -/
theorem deriv_mccartyExtremal_zero (α : ℝ) (b : ℂ) :
    deriv (mccartyExtremal α b) 0 = 2 * b * ((1 - α : ℝ) : ℂ) := by
  have hd := hasDerivAt_mccartyExtremal (α := α) (b := b) (z := 0) (by norm_num)
  rw [hd.deriv]
  simp only [mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_one, one_mul, one_pow, div_one]
  push_cast
  ring

/-- Simplified formula for `PaperLib.Complex.mccartyExtremal α (b : ℂ) z` at a real parameter
`b : ℝ`. -/
theorem mccartyExtremal_ofReal_eq (α b : ℝ) (z : ℂ) :
    mccartyExtremal α (b : ℂ) z =
      (1 + 2 * ((1 - α : ℝ) : ℂ) * (b : ℂ) * z + ((1 - 2 * α : ℝ) : ℂ) * z ^ 2) /
        (1 - z ^ 2) := by
  rw [mccartyExtremal_apply, conj_ofReal]
  congr 1 <;> [push_cast; skip] <;> ring

/-- Simplified formula for `PaperLib.Complex.mccartyExtremal α (-(b : ℂ)) z` at a negated real
parameter. -/
theorem mccartyExtremal_neg_real_eq (α b : ℝ) (z : ℂ) :
    mccartyExtremal α (-(b : ℂ)) z =
      (1 - 2 * ((1 - α : ℝ) : ℂ) * (b : ℂ) * z + ((1 - 2 * α : ℝ) : ℂ) * z ^ 2) /
        (1 - z ^ 2) := by
  rw [show -(b : ℂ) = ((-b : ℝ) : ℂ) by push_cast; rfl, mccartyExtremal_ofReal_eq]
  push_cast
  ring

/-- Closed-form real evaluation of the normalized logarithmic derivative
`(x : ℂ) * deriv (mccartyExtremal α (b : ℂ)) (x : ℂ) / mccartyExtremal α (b : ℂ) (x : ℂ)` for
real `b` (`|b| ≤ 1`), `0 ≤ α < 1`, and `|x| < 1`. -/
theorem mul_deriv_div_mccartyExtremal_ofReal_eq {α b x : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hb : |b| ≤ 1) (hx : |x| < 1) :
    (x : ℂ) * deriv (mccartyExtremal α (b : ℂ)) (x : ℂ) / mccartyExtremal α (b : ℂ) (x : ℂ) =
      (((2 * (1 - α) * x / (1 - x ^ 2)) * (b * x ^ 2 + 2 * x + b) /
        ((1 - 2 * α) * x ^ 2 + 2 * (1 - α) * b * x + 1) : ℝ) : ℂ) := by
  have h1x2_pos : 0 < 1 - x ^ 2 := by
    have : x ^ 2 < 1 := by nlinarith [sq_abs x, abs_nonneg x]
    linarith
  have h1x2 : 1 - x ^ 2 ≠ 0 := h1x2_pos.ne'
  have h1x2c : 1 + (starRingEnd ℂ (b : ℂ) - (b : ℂ)) * (x : ℂ) - (x : ℂ) ^ 2 ≠ 0 := by
    simpa [conj_ofReal] using (by exact_mod_cast h1x2 : (1 : ℂ) - (x : ℂ) ^ 2 ≠ 0)
  have hd := (hasDerivAt_mccartyExtremal (α := α) (b := (b : ℂ)) (z := (x : ℂ)) h1x2c).deriv
  have hden_real : (1 - 2 * α) * x ^ 2 + 2 * (1 - α) * b * x + 1 ≠ 0 := by
    have _hsplit : (1 - 2 * α) * x ^ 2 + 2 * (1 - α) * b * x + 1 =
        (1 - x ^ 2) + 2 * (1 - α) * (x ^ 2 + b * x) := by ring
    have hxb : |b * x| ≤ |x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg x) hb
    have hx_le : x ^ 2 + b * x ≥ x ^ 2 - |x| := by
      have : -|b * x| ≤ b * x := neg_abs_le _
      linarith
    have _h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hquad : (1 - 2 * α) * x ^ 2 + 2 * (1 - α) * b * x + 1 ≥
        (1 - x ^ 2) + 2 * (1 - α) * (x ^ 2 - |x|) := by nlinarith
    have hpos2 : 0 < (1 - x ^ 2) + 2 * (1 - α) * (x ^ 2 - |x|) := by
      have h1x : 0 < 1 - |x| := sub_pos.mpr hx
      have hfac : (1 - x ^ 2) + 2 * (1 - α) * (x ^ 2 - |x|) =
          (1 - |x|) * (1 + |x| - 2 * (1 - α) * |x|) := by
        rw [show x ^ 2 = |x| ^ 2 from (sq_abs x).symm]
        ring
      have hfac2 : 1 + |x| - 2 * (1 - α) * |x| = (1 - |x|) + 2 * α * |x| := by ring
      rw [hfac, hfac2]
      exact mul_pos h1x (by nlinarith [abs_nonneg x])
    linarith
  have hden_c : (1 : ℂ) + (2 * ((1 - α : ℝ) : ℂ) * (b : ℂ)) * (x : ℂ) +
      ((1 - 2 * α : ℝ) : ℂ) * (x : ℂ) ^ 2 ≠ 0 := by
    have hrew : (1 : ℂ) + (2 * ((1 - α : ℝ) : ℂ) * (b : ℂ)) * (x : ℂ) +
        ((1 - 2 * α : ℝ) : ℂ) * (x : ℂ) ^ 2 =
        (((1 - 2 * α) * x ^ 2 + 2 * (1 - α) * b * x + 1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hrew]
    exact ofReal_ne_zero.mpr hden_real
  rw [hd, mccartyExtremal_ofReal_eq]
  simp only [conj_ofReal, sub_self, zero_mul, add_zero]
  have h1x2_c : (1 : ℂ) - (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1x2
  have hnum_c : (1 : ℂ) + 2 * ((1 - α : ℝ) : ℂ) * (b : ℂ) * (x : ℂ) +
      ((1 - 2 * α : ℝ) : ℂ) * (x : ℂ) ^ 2 ≠ 0 := by
    simpa [mul_assoc] using hden_c
  push_cast
  field_simp [h1x2_c, hnum_c]
  ring

/-- Sharpness of McCarty's inequality for `0 ≤ b ≤ 1`, `0 ≤ α < 1`, and `0 ≤ r < 1` at `z = r`:
`‖(r : ℂ) * deriv (mccartyExtremal α (b : ℂ)) (r : ℂ) / mccartyExtremal α (b : ℂ) (r : ℂ)‖`
equals McCarty's upper bound. -/
theorem norm_mul_deriv_div_mccartyExtremal_eq {α b r : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖(r : ℂ) * deriv (mccartyExtremal α (b : ℂ)) (r : ℂ) /
        mccartyExtremal α (b : ℂ) (r : ℂ)‖ =
      (2 * (1 - α) * ‖(r : ℂ)‖ / (1 - ‖(r : ℂ)‖ ^ 2)) *
        (‖(b : ℂ)‖ * ‖(r : ℂ)‖ ^ 2 + 2 * ‖(r : ℂ)‖ + ‖(b : ℂ)‖) /
        ((1 - 2 * α) * ‖(r : ℂ)‖ ^ 2 + 2 * (1 - α) * ‖(b : ℂ)‖ * ‖(r : ℂ)‖ + 1) := by
  have hb_abs : |b| ≤ 1 := abs_le.mpr ⟨by linarith, hb1⟩
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  rw [mul_deriv_div_mccartyExtremal_ofReal_eq hα0 hα1 hb_abs hr_abs]
  have hnonneg : 0 ≤ (2 * (1 - α) * r / (1 - r ^ 2)) * (b * r ^ 2 + 2 * r + b) /
      ((1 - 2 * α) * r ^ 2 + 2 * (1 - α) * b * r + 1) := by
    have _h1α : 0 < 1 - α := sub_pos.mpr hα1
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hden : 0 < (1 - 2 * α) * r ^ 2 + 2 * (1 - α) * b * r + 1 := by
      have _hsp : (1 - 2 * α) * r ^ 2 + 1 = (1 - r ^ 2) + 2 * (1 - α) * r ^ 2 := by ring
      have hpos1 : 0 < (1 - r ^ 2) + 2 * (1 - α) * r ^ 2 := by nlinarith
      have hpos2 : 0 ≤ 2 * (1 - α) * b * r := by positivity
      linarith
    positivity
  rw [_root_.Complex.norm_real, Real.norm_of_nonneg hnonneg,
    _root_.Complex.norm_real, _root_.Complex.norm_real,
    Real.norm_of_nonneg hr0, Real.norm_of_nonneg hb0]

/-- Sharpness of McCarty's inequality for `-1 ≤ b ≤ 0`, `0 ≤ α < 1`, and `0 ≤ r < 1` at
`z = -(r : ℂ)`:
`‖(-(r : ℂ)) * deriv (mccartyExtremal α (b : ℂ)) (-(r : ℂ)) / mccartyExtremal α (b : ℂ) (-(r : ℂ))‖`
equals McCarty's upper bound. -/
theorem norm_mul_deriv_div_mccartyExtremal_neg_eq {α b r : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hb0 : -1 ≤ b) (hb1 : b ≤ 0)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖(-(r : ℂ)) * deriv (mccartyExtremal α (b : ℂ)) (-(r : ℂ)) /
        mccartyExtremal α (b : ℂ) (-(r : ℂ))‖ =
      (2 * (1 - α) * ‖(-(r : ℂ))‖ / (1 - ‖(-(r : ℂ))‖ ^ 2)) *
        (‖(b : ℂ)‖ * ‖(-(r : ℂ))‖ ^ 2 + 2 * ‖(-(r : ℂ))‖ + ‖(b : ℂ)‖) /
        ((1 - 2 * α) * ‖(-(r : ℂ))‖ ^ 2 + 2 * (1 - α) * ‖(b : ℂ)‖ * ‖(-(r : ℂ))‖ + 1) := by
  have hb_abs : |b| ≤ 1 := abs_le.mpr ⟨hb0, by linarith⟩
  have hr_abs : |-r| < 1 := by rw [abs_neg]; exact abs_lt.mpr ⟨by linarith, hr1⟩
  have heq := mul_deriv_div_mccartyExtremal_ofReal_eq hα0 hα1 hb_abs hr_abs
  rw [show ((-r : ℝ) : ℂ) = -(r : ℂ) by push_cast; rfl] at heq
  rw [heq]
  have hb_norm : ‖(b : ℂ)‖ = -b := by
    rw [_root_.Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hb1]
  have hr_norm : ‖-(r : ℂ)‖ = r := by
    rw [norm_neg, _root_.Complex.norm_real, Real.norm_of_nonneg hr0]
  have hval : (2 * (1 - α) * (-r) / (1 - (-r) ^ 2)) * (b * (-r) ^ 2 + 2 * (-r) + b) /
      ((1 - 2 * α) * (-r) ^ 2 + 2 * (1 - α) * b * (-r) + 1) =
      (2 * (1 - α) * r / (1 - r ^ 2)) * ((-b) * r ^ 2 + 2 * r + (-b)) /
        ((1 - 2 * α) * r ^ 2 + 2 * (1 - α) * (-b) * r + 1) := by
    ring
  have hnonneg : 0 ≤ (2 * (1 - α) * r / (1 - r ^ 2)) * ((-b) * r ^ 2 + 2 * r + (-b)) /
      ((1 - 2 * α) * r ^ 2 + 2 * (1 - α) * (-b) * r + 1) := by
    have _h1α : 0 < 1 - α := sub_pos.mpr hα1
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hb_neg : 0 ≤ -b := neg_nonneg.mpr hb1
    have hden : 0 < (1 - 2 * α) * r ^ 2 + 2 * (1 - α) * (-b) * r + 1 := by
      have _hsp : (1 - 2 * α) * r ^ 2 + 1 = (1 - r ^ 2) + 2 * (1 - α) * r ^ 2 := by ring
      have hpos1 : 0 < (1 - r ^ 2) + 2 * (1 - α) * r ^ 2 := by nlinarith
      have hpos2 : 0 ≤ 2 * (1 - α) * (-b) * r := by positivity
      linarith
    positivity
  rw [hval, _root_.Complex.norm_real, Real.norm_of_nonneg hnonneg, hb_norm, hr_norm]

/-- Sharpness of McCarty's inequality for arbitrary complex `b` (`‖b‖ ≤ 1`), `0 ≤ α < 1`, and
`0 ≤ r < 1`: via rotational scaling of `PaperLib.Complex.mccartyExtremal`, there exist
`p ∈ IsCaratheodoryOrder α` with `deriv p 0 = 2 * b * (1 - α)` and `z ∈ Metric.ball 0 1` with
`‖z‖ = r` attaining equality. -/
theorem exists_isCaratheodoryOrder_norm_mul_deriv_div_eq {α r : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    ∃ p : ℂ → ℂ, ∃ z ∈ Metric.ball (0 : ℂ) 1,
      IsCaratheodoryOrder α p ∧ deriv p 0 = 2 * b * ((1 - α : ℝ) : ℂ) ∧ ‖z‖ = r ∧
      ‖z * deriv p z / p z‖ =
        (2 * (1 - α) * ‖z‖ / (1 - ‖z‖ ^ 2)) * (‖b‖ * ‖z‖ ^ 2 + 2 * ‖z‖ + ‖b‖) /
          ((1 - 2 * α) * ‖z‖ ^ 2 + 2 * (1 - α) * ‖b‖ * ‖z‖ + 1) := by
  let u : ℂ := if b = 0 then 1 else b / (‖b‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    by_cases hb0 : b = 0
    · simp [u, hb0]
    · simp only [u, hb0, ↓reduceIte, norm_div, _root_.Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg b)]
      exact div_self (norm_ne_zero_iff.mpr hb0)
  have hub : u * (‖b‖ : ℂ) = b := by
    by_cases hb0 : b = 0
    · simp [u, hb0]
    · simp only [u, hb0, ↓reduceIte]
      exact div_mul_cancel₀ b (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb0))
  let p₀ : ℂ → ℂ := mccartyExtremal α (‖b‖ : ℂ)
  let p : ℂ → ℂ := fun w ↦ p₀ (u * w)
  let z : ℂ := (r : ℂ) * u⁻¹
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hp₀ : IsCaratheodoryOrder α p₀ :=
    isCaratheodoryOrder_mccartyExtremal hα1 (by simpa using hb)
  have hmaps : Set.MapsTo (fun w : ℂ ↦ u * w) (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
    exact mem_ball_zero_iff.mp hw
  have hp : IsCaratheodoryOrder α p := by
    rw [isCaratheodoryOrder_iff]
    refine ⟨hp₀.lt_one, hp₀.differentiableOn.comp
      ((differentiableOn_const u).mul differentiableOn_id) hmaps,
      by simp [p, hp₀.map_zero], fun w hw ↦ hp₀.le_re (hmaps hw)⟩
  have hp_deriv0 : deriv p 0 = 2 * b * ((1 - α : ℝ) : ℂ) := by
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_mul u
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hp₀d : HasDerivAt p₀ (deriv p₀ 0) (u * 0) := by
      simpa only [mul_zero] using (hp₀.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hcomp : HasDerivAt p (deriv p₀ 0 * u) 0 := hp₀d.comp 0 hlin
    rw [hcomp.deriv, show p₀ = mccartyExtremal α (‖b‖ : ℂ) from rfl,
      deriv_mccartyExtremal_zero]
    linear_combination 2 * ((1 - α : ℝ) : ℂ) * hub
  have hz_norm : ‖z‖ = r := by
    rw [norm_mul, norm_inv, hu, inv_one, mul_one,
      _root_.Complex.norm_real, Real.norm_of_nonneg hr0]
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]
    exact hr1
  have huz : u * z = (r : ℂ) := by
    dsimp only [z]
    rw [mul_comm (r : ℂ) u⁻¹, ← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, _root_.Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  have hp_derivz : deriv p z = deriv p₀ (r : ℂ) * u := by
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id' z).const_mul u
    have hp₀d : HasDerivAt p₀ (deriv p₀ (r : ℂ)) (u * z) := by
      rw [huz]
      exact (hp₀.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hr_mem)).hasDerivAt
    have hcomp : HasDerivAt p (deriv p₀ (r : ℂ) * u) z := hp₀d.comp z hlin
    exact hcomp.deriv
  have hlog : z * deriv p z / p z = (r : ℂ) * deriv p₀ (r : ℂ) / p₀ (r : ℂ) := by
    dsimp only [p]
    rw [hp_derivz, huz]
    have : z * (deriv p₀ (r : ℂ) * u) = (r : ℂ) * deriv p₀ (r : ℂ) := by
      dsimp only [z]
      rw [mul_comm (deriv p₀ (r : ℂ)) u, ← mul_assoc, mul_assoc (r : ℂ) u⁻¹ u,
        inv_mul_cancel₀ hu_ne, mul_one]
    rw [this]
  have heq_real := norm_mul_deriv_div_mccartyExtremal_eq hα0 hα1 (norm_nonneg b) hb hr0 hr1
  refine ⟨p, z, hz_mem, hp, hp_deriv0, hz_norm, ?_⟩
  rw [hlog, show p₀ = mccartyExtremal α (‖b‖ : ℂ) from rfl, heq_real, hz_norm]
  simp [_root_.Complex.norm_real, Real.norm_of_nonneg hr0]

/-- Concrete sharpness counterexample for negative `b` at positive `z`: at `α = 0`,
`b = -1 / 2`, and `z = 1 / 2`, the logarithmic derivative of
`PaperLib.Complex.mccartyExtremal 0 (-1 / 2)` equals `2 / 3` (positive real, not negative real)
and is strictly smaller than McCarty's upper bound `26 / 21`. -/
theorem not_norm_mul_deriv_div_mccartyExtremal_neg_half :
    (1 / 2 : ℂ) * deriv (mccartyExtremal 0 (-1 / 2 : ℂ)) (1 / 2 : ℂ) /
        mccartyExtremal 0 (-1 / 2 : ℂ) (1 / 2 : ℂ) = (2 / 3 : ℂ) ∧
      ‖(1 / 2 : ℂ) * deriv (mccartyExtremal 0 (-1 / 2 : ℂ)) (1 / 2 : ℂ) /
          mccartyExtremal 0 (-1 / 2 : ℂ) (1 / 2 : ℂ)‖ <
        (2 * (1 - 0) * ‖(1 / 2 : ℂ)‖ / (1 - ‖(1 / 2 : ℂ)‖ ^ 2)) *
          (‖(-1 / 2 : ℂ)‖ * ‖(1 / 2 : ℂ)‖ ^ 2 + 2 * ‖(1 / 2 : ℂ)‖ + ‖(-1 / 2 : ℂ)‖) /
          ((1 - 2 * 0) * ‖(1 / 2 : ℂ)‖ ^ 2 +
            2 * (1 - 0) * ‖(-1 / 2 : ℂ)‖ * ‖(1 / 2 : ℂ)‖ + 1) := by
  have heq := mul_deriv_div_mccartyExtremal_ofReal_eq (α := 0) (b := -1 / 2) (x := 1 / 2)
    le_rfl zero_lt_one (by norm_num) (by norm_num)
  have hval : (1 / 2 : ℂ) * deriv (mccartyExtremal 0 (-1 / 2 : ℂ)) (1 / 2 : ℂ) /
      mccartyExtremal 0 (-1 / 2 : ℂ) (1 / 2 : ℂ) = (2 / 3 : ℂ) := by
    norm_num at heq ⊢
    exact heq
  refine ⟨hval, ?_⟩
  rw [hval]
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hn12 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by norm_num
  rw [h12, hn12, h23]
  norm_num

/-- Positive witness: the constant function `1` belongs to `PaperLib.Complex.IsCaratheodoryOrder α`
for every `α < 1`. -/
theorem isCaratheodoryOrder_const_one {α : ℝ} (hα : α < 1) :
    IsCaratheodoryOrder α (fun _ ↦ 1) :=
  ⟨hα, differentiableOn_const 1, rfl, fun _ _ ↦ by simpa using hα.le⟩

/-- Negative witness: the constant zero function does not belong to
`PaperLib.Complex.IsCaratheodoryOrder α` for any `α : ℝ`. -/
theorem not_isCaratheodoryOrder_const_zero (α : ℝ) :
    ¬ IsCaratheodoryOrder α (fun _ ↦ 0) := fun hp ↦
  zero_ne_one hp.map_zero

/-- Positive non-vacuity witness for `PaperLib.Complex.IsCaratheodoryOrder α` (`α < 1`). -/
theorem exists_isCaratheodoryOrder {α : ℝ} (hα : α < 1) :
    ∃ p : ℂ → ℂ, IsCaratheodoryOrder α p :=
  ⟨fun _ ↦ 1, isCaratheodoryOrder_const_one hα⟩

/-- Negative non-tautology witness for `PaperLib.Complex.IsCaratheodoryOrder α`. -/
theorem exists_not_isCaratheodoryOrder (α : ℝ) :
    ∃ p : ℂ → ℂ, ¬ IsCaratheodoryOrder α p :=
  ⟨fun _ ↦ 0, not_isCaratheodoryOrder_const_zero α⟩

end ExtremalAndWitnesses

end PaperLib.Complex
