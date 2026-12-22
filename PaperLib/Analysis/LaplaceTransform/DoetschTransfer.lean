module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import PaperLib.Analysis.LaplaceTransform.HankelInversion
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Doetsch's Complex Singularity-Transfer Theorem for the Laplace Transform

This module formalizes the obtuse Hankel sector geometry, elementary simple-pole and oscillatory
counterexample checks, and Doetsch's complex Laplace singularity-transfer theorem (G. Doetsch,
*Introduction to the Theory and Application of the Laplace Transformation*, Springer-Verlag, 1974,
Chapter 37, Theorem 37.1, pp. 254–259):

1. **Obtuse Hankel sectors (`LaplaceTransform.obtuseSector`,
   `LaplaceTransform.obtuseSector_properties`)**: punctured sector
   `{s : ℂ | s ≠ s₀ ∧ |(s - s₀).arg| < ψ}` around `s₀ ∈ ℝ`, containing `{s | s₀ < s.re}` and
   avoiding the branch cut `(-∞, s₀]` for `π / 2 < ψ ≤ π`, with equality to the translated slit
   plane `{s | s - s₀ ∈ Complex.slitPlane}` at `ψ = π`.
2. **Exact simple-pole witness and half-plane sharpness (`exp_mul_laplace_transfer_witness`,
   `one_add_cos_not_tendsto_despite_halfPlane_pole`)**: joint satisfiability of every hypothesis
   and conclusion on `f(t) = A e^{s₀ t}` under standard Lean axioms, and failure of convergence on
   `f(t) = 1 + cos t` when `ψ > π / 2` is weakened to the right half-plane `ψ = π / 2`.
3. **Doetsch's singularity-transfer theorem (`doetsch_laplace_singularity_transfer`,
   `doetsch_laplace_singularity_transfer_real`)**: proved unconditionally under standard Lean axioms
   via log-polar Hankel contour inversion and dominated convergence, transferring a local
   algebraic-branch expansion `(s - s₀)^β (F(s) - c₀) → A` (`β ∉ {0, -1, -2, …}`) of an
   algebraically decaying obtuse-sector analytic continuation `F` of the Laplace transform to the
   spatial tail asymptotic `t^{1 - β} e^{-s₀ t} f(t) → A / Γ(β)` as `t → +∞`.

## Main declarations

- `LaplaceTransform.obtuseSector`, `LaplaceTransform.obtuseSector_def`,
  `LaplaceTransform.obtuseSector_properties`.
- `LaplaceTransform.exp_mul_laplace_transfer_witness`,
  `LaplaceTransform.one_add_cos_not_tendsto_despite_halfPlane_pole`.
- `LaplaceTransform.doetsch_laplace_singularity_transfer`,
  `LaplaceTransform.doetsch_laplace_singularity_transfer_real`.

## Source correspondence

- G. Doetsch (1974), *Introduction to the Theory and Application of the Laplace Transformation*,
  Springer-Verlag, Chapter 37, Theorem 37.1, pp. 254–259.

## References

* Jules Flin, *Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided
  Reflections*, arXiv:2604.27951 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace LaplaceTransform

/-- Punctured sector `{s : ℂ | s ≠ s₀ ∧ |(s - s₀).arg| < ψ}` around a real singular point `s₀`.
For `π / 2 < ψ ≤ π`, this is the obtuse Hankel sector extending across `Re(s) = s₀` while avoiding
the branch cut `(-∞, s₀]`. -/
def obtuseSector (s₀ ψ : ℝ) : Set ℂ :=
  {s : ℂ | s ≠ (s₀ : ℂ) ∧ |(s - (s₀ : ℂ)).arg| < ψ}

lemma obtuseSector_def (s₀ ψ : ℝ) :
    obtuseSector s₀ ψ = {s : ℂ | s ≠ (s₀ : ℂ) ∧ |(s - (s₀ : ℂ)).arg| < ψ} := rfl

/-- Geometric properties of `obtuseSector s₀ ψ` for `π / 2 < ψ ≤ π`:
1. `{s : ℂ | s₀ < s.re} ⊆ obtuseSector s₀ ψ`;
2. `s - s₀ ∈ Complex.slitPlane` for every `s ∈ obtuseSector s₀ ψ`;
3. at full aperture `ψ = π`, `obtuseSector s₀ π = {s : ℂ | s - s₀ ∈ Complex.slitPlane}`. -/
theorem obtuseSector_properties (s₀ : ℝ) {ψ : ℝ} (hψ_gt : Real.pi / 2 < ψ)
    (hψ_le : ψ ≤ Real.pi) :
    ({s : ℂ | s₀ < s.re} ⊆ obtuseSector s₀ ψ) ∧
      (∀ s ∈ obtuseSector s₀ ψ, s - (s₀ : ℂ) ∈ Complex.slitPlane) ∧
      obtuseSector s₀ Real.pi = {s : ℂ | s - (s₀ : ℂ) ∈ Complex.slitPlane} := by
  refine ⟨fun s (hs : s₀ < s.re) ↦ ?_, fun s ⟨hs_ne, hs_arg⟩ ↦ ?_, ?_⟩
  · have hre : 0 < (s - (s₀ : ℂ)).re := by simp [hs]
    have hne : s ≠ (s₀ : ℂ) := fun h0 ↦ by simp [h0] at hre
    have harg : |(s - (s₀ : ℂ)).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    exact ⟨hne, harg.trans hψ_gt⟩
  · rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun hpi ↦ ?_, sub_ne_zero.mpr hs_ne⟩
    rw [hpi, abs_of_pos Real.pi_pos] at hs_arg
    linarith
  · ext s
    simp only [obtuseSector_def, Set.mem_ofPred_eq, Complex.mem_slitPlane_iff_arg, sub_ne_zero]
    refine ⟨fun ⟨hne, hlt⟩ ↦ ⟨fun hpi ↦ ?_, hne⟩, fun ⟨hne_pi, hne⟩ ↦ ⟨hne, ?_⟩⟩
    · rw [hpi, abs_of_pos Real.pi_pos] at hlt
      exact lt_irrefl _ hlt
    · rw [abs_lt]
      exact ⟨Complex.neg_pi_lt_arg (s - (s₀ : ℂ)),
        lt_of_le_of_ne (Complex.arg_le_pi (s - (s₀ : ℂ))) hne_pi⟩

/-- Exact simple-pole (`β = 1`) witness under standard Lean axioms: for `f(t) = A e^{s₀ t}`, all
hypotheses and the conclusion of Doetsch's singularity-transfer theorem hold simultaneously on
`obtuseSector s₀ π` with `F(s) = A / (s - s₀)`. -/
theorem exp_mul_laplace_transfer_witness (A : ℂ) (s₀ : ℝ) :
    let f : ℝ → ℂ := fun t ↦ A * Complex.exp ((s₀ : ℂ) * (t : ℂ))
    let F : ℂ → ℂ := fun s ↦ A / (s - (s₀ : ℂ))
    ContDiffOn ℝ 1 f (Ioi 0) ∧
      IntegrableOn (fun t : ℝ ↦ (Real.exp (-(s₀ + 1) * t) : ℂ) * f t) (Ioi 0) ∧
      DifferentiableOn ℂ F (obtuseSector s₀ Real.pi) ∧
      (∀ s : ℂ, s₀ < s.re →
        F s = ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t) ∧
      (∀ s ∈ obtuseSector s₀ Real.pi, ‖F s‖ ≤ ‖A‖ * ‖s - (s₀ : ℂ)‖ ^ (-1 : ℝ)) ∧
      Tendsto (fun s : ℂ ↦ (s - (s₀ : ℂ)) ^ ((1 : ℝ) : ℂ) * (F s - 0))
        (𝓝[obtuseSector s₀ Real.pi] (s₀ : ℂ)) (𝓝 A) ∧
      Tendsto (fun t : ℝ ↦
        ((t ^ (1 - (1 : ℝ)) * Real.exp (-s₀ * t) : ℝ) : ℂ) * f t)
        atTop (𝓝 (A / (Real.Gamma 1 : ℂ))) := by
  intro f F
  have hcd : ContDiff ℝ 1 f := by
    dsimp [f]
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have hint : IntegrableOn (fun t : ℝ ↦ (Real.exp (-(s₀ + 1) * t) : ℂ) * f t) (Ioi 0) := by
    have heq : (fun t : ℝ ↦ (Real.exp (-(s₀ + 1) * t) : ℂ) * f t) =
        fun t : ℝ ↦ A * Complex.exp ((-1 : ℂ) * (t : ℂ)) := by
      ext t; dsimp [f]
      rw [Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [heq]
    exact (integrableOn_exp_mul_complex_Ioi (a := (-1 : ℂ)) (by simp) 0).const_mul A
  have hdiff : DifferentiableOn ℂ F (obtuseSector s₀ Real.pi) := fun s hs ↦
    ((differentiableAt_const A).div
      (differentiableAt_id.sub (differentiableAt_const (s₀ : ℂ)))
      (sub_ne_zero.mpr hs.1)).differentiableWithinAt
  have hlap : ∀ s : ℂ, s₀ < s.re →
      F s = ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t := by
    intro s hs
    have heq : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) =
        fun t : ℝ ↦ A * Complex.exp (-(s - (s₀ : ℂ)) * (t : ℂ)) := by
      ext t; dsimp [f]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; ring
    rw [heq, integral_const_mul,
      integral_exp_mul_complex_Ioi (a := -(s - (s₀ : ℂ))) (by simp; linarith) 0]
    simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, mul_one_div]
  have hbnd : ∀ s ∈ obtuseSector s₀ Real.pi, ‖F s‖ ≤ ‖A‖ * ‖s - (s₀ : ℂ)‖ ^ (-1 : ℝ) := by
    intro s hs
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, ← norm_div]
  have hsing : Tendsto (fun s : ℂ ↦ (s - (s₀ : ℂ)) ^ ((1 : ℝ) : ℂ) * (F s - 0))
      (𝓝[obtuseSector s₀ Real.pi] (s₀ : ℂ)) (𝓝 A) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - (s₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hs.1
    simp [F, mul_div_cancel₀ _ hne]
  have htail : Tendsto (fun t : ℝ ↦
      ((t ^ (1 - (1 : ℝ)) * Real.exp (-s₀ * t) : ℝ) : ℂ) * f t)
      atTop (𝓝 (A / (Real.Gamma 1 : ℂ))) := by
    rw [Real.Gamma_one, Complex.ofReal_one, div_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    dsimp [f]
    rw [sub_self, Real.rpow_zero, one_mul, Complex.ofReal_exp, mul_left_comm,
      ← Complex.exp_add]
    have h0 : ((-s₀ * t : ℝ) : ℂ) + (s₀ : ℂ) * (t : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, mul_one]
  exact ⟨hcd.contDiffOn, hint, hdiff, hlap, hbnd, hsing, htail⟩

/-- Sharpness of the obtuse-sector hypothesis `π / 2 < ψ`: for `f(t) = 1 + cos t`, the Laplace
transform `F(s) = 1 / s + s / (s ^ 2 + 1)` is holomorphic on the entire open right half-plane
`obtuseSector 0 (π / 2) = {Re(s) > 0}`, satisfies `‖F(s)‖ ≤ 3 ‖s‖⁻¹` for `‖s‖ ≥ 2`, and has
`s F(s) → 1` as `s → 0`, yet `f(t)` has no limit as `t → +∞`. -/
theorem one_add_cos_not_tendsto_despite_halfPlane_pole :
    let f : ℝ → ℝ := fun t ↦ 1 + Real.cos t
    let F : ℂ → ℂ := fun s ↦ 1 / s + s / (s ^ 2 + 1)
    DifferentiableOn ℂ F (obtuseSector 0 (Real.pi / 2)) ∧
      (∀ s : ℂ, 0 < s.re →
        F s = ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) ∧
      (∀ s : ℂ, 2 ≤ ‖s‖ → ‖F s‖ ≤ 3 * ‖s‖⁻¹) ∧
      Tendsto (fun s : ℂ ↦ s * F s) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) ∧
      ¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  intro f F
  have hsec_re : ∀ s ∈ obtuseSector 0 (Real.pi / 2), 0 < s.re := by
    intro s ⟨hs_ne, hs_arg⟩
    simp only [Complex.ofReal_zero, sub_zero] at hs_ne hs_arg
    rcases Complex.abs_arg_lt_pi_div_two_iff.mp hs_arg with hpos | hz0
    · exact hpos
    · exact False.elim (hs_ne hz0)
  have hs2_ne : ∀ {s : ℂ}, 0 < s.re → s ^ 2 + 1 ≠ 0 := by
    intro s hs h0
    have h1 : s ^ 2 = -1 := eq_neg_of_add_eq_zero_left h0
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp only [sq, mul_re, mul_im, neg_re, one_re, neg_im, one_im] at hre him
    have hs_re0 : s.re = 0 := by nlinarith
    linarith
  have hdiff : DifferentiableOn ℂ F (obtuseSector 0 (Real.pi / 2)) := by
    intro s hs
    have hre := hsec_re s hs
    have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hre
    have hs2 : s ^ 2 + 1 ≠ 0 := hs2_ne hre
    have hda : DifferentiableAt ℂ F s := by
      dsimp [F]
      exact ((differentiableAt_const (1 : ℂ)).div differentiableAt_fun_id hs_ne).add
        (differentiableAt_fun_id.div
          ((differentiableAt_fun_id.pow 2).add (differentiableAt_const (1 : ℂ))) hs2)
    exact hda.differentiableWithinAt
  have hlap : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (f t : ℂ) := by
    intro s hs
    have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
    have h_m1 : (-s + Complex.I).re < 0 := by simp; linarith
    have h_m2 : (-s - Complex.I).re < 0 := by simp; linarith
    have hm1_ne : s - Complex.I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    have hm2_ne : s + Complex.I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    have hi0 := integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0
    have hi1 := integral_exp_mul_complex_Ioi (a := -s + Complex.I) h_m1 0
    have hi2 := integral_exp_mul_complex_Ioi (a := -s - Complex.I) h_m2 0
    have hint0 := integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0
    have hint1 := integrableOn_exp_mul_complex_Ioi (a := -s + Complex.I) h_m1 0
    have hint2 := integrableOn_exp_mul_complex_Ioi (a := -s - Complex.I) h_m2 0
    have heq : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) =
        fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) +
          (1 / 2 : ℂ) * (Complex.exp ((-s + Complex.I) * (t : ℂ)) +
            Complex.exp ((-s - Complex.I) * (t : ℂ))) := by
      ext t; dsimp [f]
      rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_cos, Complex.cos]
      have h1 : Complex.exp (-s * (t : ℂ)) * Complex.exp ((t : ℂ) * Complex.I) =
          Complex.exp ((-s + Complex.I) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have h2 : Complex.exp (-s * (t : ℂ)) * Complex.exp (-(t : ℂ) * Complex.I) =
          Complex.exp ((-s - Complex.I) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
    rw [heq]
    have hsum1 := integral_add hint1 hint2
    have hsum0 := integral_add hint0 ((hint1.add hint2).const_mul (1 / 2 : ℂ))
    dsimp only [Pi.add_apply] at hsum1 hsum0
    rw [hsum0, integral_const_mul, hsum1, hi0, hi1, hi2]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hd0 : (-1 : ℂ) / -s = 1 / s := neg_div_neg_eq 1 s
    have hd1 : (-1 : ℂ) / (-s + Complex.I) = 1 / (s - Complex.I) := by
      rw [show -s + Complex.I = -(s - Complex.I) by ring, neg_div_neg_eq]
    have hd2 : (-1 : ℂ) / (-s - Complex.I) = 1 / (s + Complex.I) := by
      rw [show -s - Complex.I = -(s + Complex.I) by ring, neg_div_neg_eq]
    have hprod_den : (s - Complex.I) * (s + Complex.I) = s ^ 2 + 1 := by
      calc (s - Complex.I) * (s + Complex.I) = s ^ 2 - Complex.I ^ 2 := by ring
        _ = s ^ 2 + 1 := by rw [Complex.I_sq]; ring
    rw [hd0, hd1, hd2]
    dsimp [F]
    rw [← hprod_den]
    field_simp [hs_ne, hm1_ne, hm2_ne]
    ring
  have hbnd : ∀ s : ℂ, 2 ≤ ‖s‖ → ‖F s‖ ≤ 3 * ‖s‖⁻¹ := by
    intro s hs
    have hs_pos : 0 < ‖s‖ := by linarith
    have hden_ge : (1 / 2 : ℝ) * ‖s‖ ^ 2 ≤ ‖s ^ 2 + 1‖ := by
      have htri := norm_sub_norm_le (s ^ 2) (-1 : ℂ)
      simp only [sub_neg_eq_add, norm_pow, norm_neg, norm_one] at htri
      nlinarith
    calc ‖F s‖ ≤ ‖1 / s‖ + ‖s / (s ^ 2 + 1)‖ := norm_add_le _ _
      _ = ‖s‖⁻¹ + ‖s‖ / ‖s ^ 2 + 1‖ := by simp only [one_div, norm_inv, norm_div]
      _ ≤ ‖s‖⁻¹ + ‖s‖ / ((1 / 2 : ℝ) * ‖s‖ ^ 2) := by gcongr
      _ = 3 * ‖s‖⁻¹ := by field_simp [hs_pos.ne']; ring
  have hsing : Tendsto (fun s : ℂ ↦ s * F s) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    have hcont : ContinuousAt (fun s : ℂ ↦ (1 : ℂ) + s ^ 2 / (s ^ 2 + 1)) 0 :=
      continuousAt_const.add ((continuousAt_id.pow 2).div
        ((continuousAt_id.pow 2).add continuousAt_const) (by norm_num))
    have htend : Tendsto (fun s : ℂ ↦ (1 : ℂ) + s ^ 2 / (s ^ 2 + 1)) (𝓝[≠] 0) (𝓝 1) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    dsimp [F]
    rw [mul_add, mul_one_div_cancel hs, mul_div_assoc', sq]
  have hosc : ¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hcos : ∀ n : ℕ, Real.cos (2 * (n : ℝ) * Real.pi) = 1 := fun n ↦ by
      rw [show 2 * (n : ℝ) * Real.pi = (n : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_nat_mul_two_pi n
    have heven : Tendsto (fun n : ℕ ↦ f (2 * (n : ℝ) * Real.pi)) atTop (𝓝 2) := by
      refine tendsto_const_nhds.congr fun n ↦ ?_
      dsimp [f]; rw [hcos n]; norm_num
    have hodd : Tendsto (fun n : ℕ ↦ f ((2 * (n : ℝ) + 1) * Real.pi)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun n ↦ ?_
      dsimp [f]; rw [add_mul, one_mul, Real.cos_add_pi, hcos n]; ring
    have ht1 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.pi) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_mul_const Real.pi_pos
    have ht2 : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * Real.pi) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add
        tendsto_const_nhds).atTop_mul_const Real.pi_pos
    have hL2 : L = 2 := tendsto_nhds_unique (hL.comp ht1) heven
    have hL0 : L = 0 := tendsto_nhds_unique (hL.comp ht2) hodd
    linarith
  exact ⟨hdiff, hlap, hbnd, hsing, hosc⟩

/-! ### Auxiliary lemmas for Doetsch's singularity-transfer theorem -/

private abbrev ray (u θ : ℝ) : ℂ := (u : ℂ) + (θ : ℂ) * Complex.I

private abbrev hankelK (β : ℝ) (v : ℂ) : ℂ := Complex.exp (Complex.exp v + (1 - (β : ℂ)) * v)

private abbrev singH (F : ℂ → ℂ) (β : ℝ) (c₀ s : ℂ) : ℂ := s ^ (β : ℂ) * (F s - c₀)

private lemma integral_Ioi_shift (c : ℝ) (g : ℝ → ℂ) :
    (∫ u in Ioi c, g u) = ∫ v in Ioi (0 : ℝ), g (v + c) := by
  have himg : (fun v : ℝ ↦ v + c) '' Ioi (0 : ℝ) = Ioi c := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨v, hv, h⟩ ↦ by linarith, fun hu ↦ ⟨u - c, by linarith, by ring⟩⟩
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun v _ ↦ ((hasDerivAt_id' v).add_const c).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ add_right_cancel h)]
  exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by simp

private lemma arg_exp_div_ofReal {u θ t : ℝ} (hθ : |θ| < Real.pi) (ht : 0 < t) :
    (Complex.exp (ray u θ) / (t : ℂ)).arg = θ := by
  rw [div_eq_inv_mul, ← Complex.ofReal_inv, Complex.arg_ofReal_mul (inv_pos.mpr ht),
    ray, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I (Real.exp_pos u) ⟨(abs_lt.mp hθ).1, (abs_lt.mp hθ).2.le⟩

private lemma rescaled_integrand_eq {F : ℂ → ℂ} {c₀ : ℂ} {u θ β t : ℝ}
    (hθ : |θ| < Real.pi) (ht : 0 < t) :
    let w : ℂ := ray u θ - (Real.log t : ℂ)
    ((t ^ (1 - β) : ℝ) : ℂ) *
      (Complex.exp ((t : ℂ) * Complex.exp w) * (F (Complex.exp w) - c₀) * Complex.exp w) =
      hankelK β (ray u θ) * singH F β c₀ (Complex.exp (ray u θ) / (t : ℂ)) := by
  intro w
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have htsplit : ((t ^ (1 - β) : ℝ) : ℂ) = (t : ℂ) * ((t ^ (-β) : ℝ) : ℂ) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one, Complex.ofReal_mul]
  have hw : Complex.exp w = Complex.exp (ray u θ) / (t : ℂ) := by
    rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log ht]
  have htw : (t : ℂ) * Complex.exp w = Complex.exp (ray u θ) := by rw [hw, mul_div_cancel₀ _ ht0]
  have hcpow : (Complex.exp (ray u θ) / (t : ℂ)) ^ (β : ℂ) =
      Complex.exp ((β : ℂ) * ray u θ) * ((t ^ (-β) : ℝ) : ℂ) := by
    have hlog : Complex.log (Complex.exp w) = w :=
      Complex.log_exp (by simp [w, ray, (abs_lt.mp hθ).1]) (by simp [w, ray, (abs_lt.mp hθ).2.le])
    rw [← hw, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero w), hlog,
      Real.rpow_def_of_pos ht (-β), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; simp only [w]; push_cast; ring
  have hexp_split : hankelK β (ray u θ) * Complex.exp ((β : ℂ) * ray u θ) =
      Complex.exp (Complex.exp (ray u θ)) * Complex.exp (ray u θ) := by
    rw [hankelK, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [htw, hw, singH, hcpow, htsplit]
  calc (t : ℂ) * ((t ^ (-β) : ℝ) : ℂ) * (Complex.exp (Complex.exp (ray u θ)) *
        (F (Complex.exp (ray u θ) / (t : ℂ)) - c₀) * (Complex.exp (ray u θ) / (t : ℂ)))
      = (Complex.exp (Complex.exp (ray u θ)) * Complex.exp (ray u θ)) *
          ((t ^ (-β) : ℝ) : ℂ) * (F (Complex.exp (ray u θ) / (t : ℂ)) - c₀) := by field_simp [ht0]
    _ = hankelK β (ray u θ) * (Complex.exp ((β : ℂ) * ray u θ) * ((t ^ (-β) : ℝ) : ℂ) *
          (F (Complex.exp (ray u θ) / (t : ℂ)) - c₀)) := by rw [← hexp_split]; ring

private lemma continuousOn_singH {F : ℂ → ℂ} {ψ β : ℝ} {c₀ : ℂ} (hψ_le : ψ ≤ Real.pi)
    (hF_holo : DifferentiableOn ℂ F {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ}) :
    ContinuousOn (singH F β c₀) {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ} :=
  (show ContinuousOn (fun s : ℂ ↦ s ^ (β : ℂ)) {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ} from fun s hs ↦
    (_root_.continuousAt_cpow_const (Complex.mem_slitPlane_iff_arg.mpr ⟨fun hpi ↦ by
      have h2 := hs.2; rw [hpi, abs_of_pos Real.pi_pos] at h2; linarith, hs.1⟩)).continuousWithinAt
  ).mul (hF_holo.continuousOn.sub continuousOn_const)

private lemma sector_h_poly_bound {F : ℂ → ℂ} {ψ φ β R M δ : ℝ} {A c₀ : ℂ}
    (hψ_le : ψ ≤ Real.pi) (hφ_lt : φ < ψ)
    (hF_holo : DifferentiableOn ℂ F {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ})
    (hR : 0 < R) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hdecay : ∀ s : ℂ, s ≠ 0 → |s.arg| < ψ → R ≤ ‖s‖ → ‖F s‖ ≤ M * ‖s‖ ^ (-δ))
    (hF_sing : Tendsto (singH F β c₀) (𝓝[{s : ℂ | s ≠ 0 ∧ |s.arg| < ψ}] 0) (𝓝 A)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ φ →
      ‖singH F β c₀ s‖ ≤ C * (1 + ‖s‖ ^ max β 0) := by
  set S : Set ℂ := {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ}
  have hφ_pi : φ < Real.pi := lt_of_lt_of_le hφ_lt hψ_le
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.mem_nhdsWithin_iff.mp
    ((Metric.tendsto_nhds.mp hF_sing) 1 zero_lt_one)
  set ρ : ℝ := ρ₀ / 2; have hρ_pos : 0 < ρ := half_pos hρ₀_pos
  set R₁ : ℝ := max R ρ; have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hR (le_max_left R ρ)
  set γ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hγ_mem : ∀ p ∈ Icc ρ R₁ ×ˢ Icc (-φ) φ, γ p ∈ S := fun p hp ↦ by
    have hp1 : 0 < p.1 := lt_of_lt_of_le hρ_pos hp.1.1
    have hp2 : |p.2| ≤ φ := abs_le.mpr hp.2
    have harg : (γ p).arg = p.2 := by
      dsimp only [γ]; rw [Complex.exp_mul_I]
      exact Complex.arg_mul_cos_add_sin_mul_I hp1
        ⟨by linarith [(abs_le.mp hp2).1], by linarith [(abs_le.mp hp2).2]⟩
    exact ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hp1.ne') (Complex.exp_ne_zero _),
      by rw [harg]; exact lt_of_le_of_lt hp2 hφ_lt⟩
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((continuousOn_singH hψ_le hF_holo).comp (by fun_prop : Continuous γ).continuousOn hγ_mem)
  set C₂ : ℝ := M * R₁ ^ (-δ) + ‖c₀‖; have hC₂_nn : 0 ≤ C₂ := by positivity
  set C : ℝ := max (max (‖A‖ + 1) (max C₁ 0)) (C₂ * max 1 (R₁ ^ β))
  have hC_nn : 0 ≤ C := le_trans (by positivity : (0 : ℝ) ≤ ‖A‖ + 1)
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C, hC_nn, fun s hs_ne hs_arg ↦ ?_⟩
  have hs_mem : s ∈ S := ⟨hs_ne, lt_of_le_of_lt hs_arg hφ_lt⟩
  have h1_le : (1 : ℝ) ≤ 1 + ‖s‖ ^ max β 0 := by
    linarith [Real.rpow_nonneg (norm_nonneg s) (max β 0)]
  rcases le_or_gt ‖s‖ ρ with hleρ | hgtρ
  · have hdist : dist (singH F β c₀ s) A < 1 :=
      hρ₀ ⟨by rw [Metric.mem_ball, dist_zero_right]; dsimp only [ρ] at hleρ; linarith, hs_mem⟩
    rw [dist_eq_norm] at hdist
    have hC1 : ‖A‖ + 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    exact (by linarith [norm_sub_norm_le (singH F β c₀ s) A] : ‖singH F β c₀ s‖ ≤ C * 1).trans
      (mul_le_mul_of_nonneg_left h1_le hC_nn)
  · rcases le_or_gt ‖s‖ R₁ with hleR₁ | hgtR₁
    · have h1 : ‖singH F β c₀ s‖ ≤ C₁ := by
        simpa only [Function.comp_apply, γ, Complex.norm_mul_exp_arg_mul_I s] using
          hC₁ (‖s‖, s.arg) ⟨⟨hgtρ.le, hleR₁⟩, abs_le.mp hs_arg⟩
      have hC1' : C₁ ≤ C := ((le_max_left C₁ 0).trans (le_max_right _ _)).trans (le_max_left _ _)
      exact (by linarith : ‖singH F β c₀ s‖ ≤ C * 1).trans (mul_le_mul_of_nonneg_left h1_le hC_nn)
    · have hF_bd : ‖F s‖ ≤ M * R₁ ^ (-δ) :=
        (hdecay s hs_ne hs_mem.2 ((le_max_left R ρ).trans hgtR₁.le)).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hR₁_pos hgtR₁.le (by linarith)) hM)
      have hFc_bd : ‖F s - c₀‖ ≤ C₂ := (norm_sub_le (F s) c₀).trans (add_le_add_left hF_bd ‖c₀‖)
      have hncpow : ‖s ^ (β : ℂ)‖ = ‖s‖ ^ β := by
        rw [Complex.cpow_def_of_ne_zero hs_ne, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
          Real.rpow_def_of_pos (norm_pos_iff.mpr hs_ne)]
      have hpow_bd : ‖s ^ (β : ℂ)‖ ≤ max 1 (R₁ ^ β) * (1 + ‖s‖ ^ max β 0) := by
        rw [hncpow]; rcases le_or_gt 0 β with hβ0 | hβ0
        · rw [max_eq_left hβ0]
          exact (by linarith : ‖s‖ ^ β ≤ 1 * (1 + ‖s‖ ^ β)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · calc ‖s‖ ^ β ≤ R₁ ^ β := Real.rpow_le_rpow_of_nonpos hR₁_pos hgtR₁.le hβ0.le
            _ ≤ max 1 (R₁ ^ β) * 1 := by linarith [le_max_right (1 : ℝ) (R₁ ^ β)]
            _ ≤ max 1 (R₁ ^ β) * (1 + ‖s‖ ^ max β 0) :=
                mul_le_mul_of_nonneg_left h1_le (le_trans zero_le_one (le_max_left _ _))
      calc ‖singH F β c₀ s‖ = ‖s ^ (β : ℂ)‖ * ‖F s - c₀‖ := norm_mul _ _
        _ ≤ (max 1 (R₁ ^ β) * (1 + ‖s‖ ^ max β 0)) * C₂ :=
            mul_le_mul hpow_bd hFc_bd (norm_nonneg _) (by positivity)
        _ = (C₂ * max 1 (R₁ ^ β)) * (1 + ‖s‖ ^ max β 0) := by ring
        _ ≤ C * (1 + ‖s‖ ^ max β 0) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma norm_hankelK_ray (β u θ : ℝ) :
    ‖hankelK β (ray u θ)‖ = Real.exp (Real.cos θ * Real.exp u + (1 - β) * u) := by
  rw [hankelK, Complex.norm_exp, Complex.add_re, Complex.exp_re, Complex.mul_re]
  simp only [ray, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  congr 1; ring

private lemma tendsto_singH_ray {F : ℂ → ℂ} {ψ φ β : ℝ} {A c₀ : ℂ}
    (hψ_le : ψ ≤ Real.pi) (hφ_lt : φ < ψ)
    (hF_sing : Tendsto (singH F β c₀) (𝓝[{s : ℂ | s ≠ 0 ∧ |s.arg| < ψ}] 0) (𝓝 A))
    {u θ : ℝ} (hθ : |θ| ≤ φ) :
    Tendsto (fun t : ℝ ↦ singH F β c₀ (Complex.exp (ray u θ) / (t : ℂ))) atTop (𝓝 A) := by
  have h0 : Tendsto (fun t : ℝ ↦ Complex.exp (ray u θ) / (t : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have hinv : Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹)) atTop (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (Complex.exp (ray u θ))
  have hmem : ∀ᶠ t : ℝ in atTop,
      Complex.exp (ray u θ) / (t : ℂ) ∈ {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ} := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    refine ⟨div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr ht.ne'), ?_⟩
    rw [arg_exp_div_ofReal (lt_of_le_of_lt hθ (lt_of_lt_of_le hφ_lt hψ_le)) ht]
    exact lt_of_le_of_lt hθ hφ_lt
  exact hF_sing.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hmem)

private lemma norm_K_mul_singH_ray_le {F : ℂ → ℂ} {c₀ : ℂ} {φ β C u θ t : ℝ}
    (hφ_pi : φ < Real.pi) (hθ : |θ| ≤ φ) (ht : 0 < t)
    (hbound : ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ φ → ‖singH F β c₀ s‖ ≤ C * (1 + ‖s‖ ^ max β 0)) :
    ‖hankelK β (ray u θ) * singH F β c₀ (Complex.exp (ray u θ) / (t : ℂ))‖ ≤
      C * (Real.exp (Real.cos θ * Real.exp u + (1 - β) * u) +
        (t ^ (-max β 0)) * Real.exp (Real.cos θ * Real.exp u + (1 - β + max β 0) * u)) := by
  have hb := hbound (Complex.exp (ray u θ) / (t : ℂ))
    (div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr ht.ne'))
    (by rw [arg_exp_div_ofReal (lt_of_le_of_lt hθ hφ_pi) ht]; exact hθ)
  have hns : ‖Complex.exp (ray u θ) / (t : ℂ)‖ = Real.exp u / t := by
    rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg ht.le]; simp [ray]
  have hpow : (Real.exp u / t) ^ max β 0 = t ^ (-max β 0) * Real.exp (max β 0 * u) := by
    rw [Real.div_rpow (Real.exp_nonneg u) ht.le, div_eq_inv_mul, ← Real.rpow_neg ht.le,
      ← Real.exp_mul, mul_comm u (max β 0)]
  rw [hns, hpow] at hb; rw [norm_mul, norm_hankelK_ray]
  calc Real.exp (Real.cos θ * Real.exp u + (1 - β) * u) *
        ‖singH F β c₀ (Complex.exp (ray u θ) / (t : ℂ))‖
      ≤ Real.exp (Real.cos θ * Real.exp u + (1 - β) * u) *
          (C * (1 + t ^ (-max β 0) * Real.exp (max β 0 * u))) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
    _ = C * (Real.exp (Real.cos θ * Real.exp u + (1 - β) * u) +
          t ^ (-max β 0) * (Real.exp (Real.cos θ * Real.exp u + (1 - β) * u) *
            Real.exp (max β 0 * u))) := by ring
    _ = C * (Real.exp (Real.cos θ * Real.exp u + (1 - β) * u) +
          t ^ (-max β 0) * Real.exp (Real.cos θ * Real.exp u + (1 - β + max β 0) * u)) := by
        rw [← Real.exp_add]; congr 3; ring_nf

private lemma continuous_singH_ray {F : ℂ → ℂ} {ψ β t : ℝ} {c₀ : ℂ}
    (hψ_le : ψ ≤ Real.pi) (ht : 0 < t)
    (hF_holo : DifferentiableOn ℂ F {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ}) {θ : ℝ} (hθ : |θ| < ψ) :
    Continuous (fun u : ℝ ↦ singH F β c₀ (Complex.exp (ray u θ) / (t : ℂ))) :=
  (continuousOn_singH hψ_le hF_holo).comp_continuous (by fun_prop) fun _ ↦
    ⟨div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr ht.ne'),
      by rw [arg_exp_div_ofReal (lt_of_lt_of_le hθ hψ_le) ht]; exact hθ⟩

private lemma continuousOn_singH_arc {F : ℂ → ℂ} {ψ φ β t : ℝ} {c₀ : ℂ}
    (hψ_le : ψ ≤ Real.pi) (hφ_lt : φ < ψ) (ht : 0 < t)
    (hF_holo : DifferentiableOn ℂ F {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ}) :
    ContinuousOn (fun θ : ℝ ↦ singH F β c₀ (Complex.exp ((θ : ℂ) * Complex.I) / (t : ℂ)))
      (Icc (-φ) φ) :=
  (continuousOn_singH hψ_le hF_holo).comp (by fun_prop : Continuous _).continuousOn fun θ hθ ↦ by
    have hθ_abs : |θ| ≤ φ := abs_le.mpr hθ
    refine ⟨div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr ht.ne'), ?_⟩
    rw [show Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (ray 0 θ) by simp [ray],
      arg_exp_div_ofReal (lt_of_le_of_lt hθ_abs (lt_of_lt_of_le hφ_lt hψ_le)) ht]
    exact lt_of_le_of_lt hθ_abs hφ_lt

private lemma rescaled_hankel_identity {f : ℝ → ℂ} {F : ℂ → ℂ} {a ψ φ β C : ℝ} {c₀ : ℂ}
    (ha : 0 < a) (hψ_le : ψ ≤ Real.pi) (hφ_gt : Real.pi / 2 < φ) (hφ_lt : φ < ψ)
    (hf_cont : ContinuousOn f (Ioi 0))
    (hf_int : IntegrableOn (fun t : ℝ ↦ (Real.exp (-a * t) : ℂ) * f t) (Ioi 0))
    (hF_holo : DifferentiableOn ℂ F {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ})
    (hF_lap : ∀ s : ℂ, a < s.re → F s = ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t)
    (hF_decay : ∃ R : ℝ, 0 < R ∧ ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℂ, s ≠ 0 → |s.arg| < ψ → R ≤ ‖s‖ → ‖F s‖ ≤ M * ‖s‖ ^ (-δ))
    (hbound : ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ φ → ‖singH F β c₀ s‖ ≤ C * (1 + ‖s‖ ^ max β 0))
    {t : ℝ} (ht : 0 < t) :
    ((t ^ (1 - β) : ℝ) : ℂ) * f t = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ((∫ u in Ioi (0 : ℝ), hankelK β (ray u φ) * singH F β c₀ (Complex.exp (ray u φ) / (t : ℂ))) -
       (∫ u in Ioi (0 : ℝ), hankelK β ((u : ℂ) - (φ : ℂ) * Complex.I) *
         singH F β c₀ (Complex.exp ((u : ℂ) - (φ : ℂ) * Complex.I) / (t : ℂ))) +
       Complex.I * ∫ θ in -φ..φ, hankelK β ((θ : ℂ) * Complex.I) *
         singH F β c₀ (Complex.exp ((θ : ℂ) * Complex.I) / (t : ℂ))) := by
  have hφ_pos : 0 < φ := by linarith [Real.pi_pos]
  have hφ_pi : φ < Real.pi := lt_of_lt_of_le hφ_lt hψ_le
  have hcosφ : Real.cos φ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hφ_gt (by linarith)
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  set α : ℂ := ((t ^ (1 - β) : ℝ) : ℂ)
  have hinv := eq_hankel_logPolar_of_laplace_sector ha hψ_le hφ_gt hφ_lt
    hf_cont hf_int hF_holo hF_lap hF_decay ht (-Real.log t)
  have hzero : (∫ u in Ioi (0 : ℝ), hankelK 0 (ray u φ)) -
      (∫ u in Ioi (0 : ℝ), hankelK 0 ((u : ℂ) - (φ : ℂ) * Complex.I)) +
      Complex.I * ∫ θ in -φ..φ, hankelK 0 ((θ : ℂ) * Complex.I) = 0 := by
    have hγ0 := inv_Gamma_eq_hankel_logPolar hφ_gt hφ_pi 0
    rw [Complex.Gamma_zero, inv_zero] at hγ0
    simpa only [hankelK, ray, Complex.ofReal_zero] using
      (mul_eq_zero.mp hγ0.symm).resolve_left
        (inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]))
  have hpt_eq : ∀ u θ : ℝ, |θ| < Real.pi → let w : ℂ := ray u θ - (Real.log t : ℂ)
      α * (Complex.exp ((t : ℂ) * Complex.exp w) * F (Complex.exp w) * Complex.exp w) =
        hankelK β (ray u θ) * singH F β c₀ (Complex.exp (ray u θ) / (t : ℂ)) +
          (α * (c₀ / (t : ℂ))) * hankelK 0 (ray u θ) := fun u θ hθ_pi ↦ by
    intro w
    have hres := rescaled_integrand_eq (F := F) (c₀ := c₀) (u := u) (θ := θ) (β := β) hθ_pi ht
    have hw : Complex.exp w = Complex.exp (ray u θ) / (t : ℂ) := by
      rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log ht]
    have htw : (t : ℂ) * Complex.exp w = Complex.exp (ray u θ) := by rw [hw, mul_div_cancel₀ _ ht0]
    have hK0 : hankelK 0 (ray u θ) =
        Complex.exp (Complex.exp (ray u θ)) * Complex.exp (ray u θ) := by
      simp only [hankelK, Complex.ofReal_zero, sub_zero, one_mul, Complex.exp_add]
    dsimp only [α]; rw [← hres, htw, hw, hK0]; ring
  have hray_split : ∀ θ : ℝ, |θ| ≤ φ → Real.cos θ < 0 →
      α * (∫ u in Ioi (-Real.log t), Complex.exp ((t : ℂ) * Complex.exp (ray u θ)) *
            F (Complex.exp (ray u θ)) * Complex.exp (ray u θ)) =
      (∫ u in Ioi (0 : ℝ), hankelK β (ray u θ) * singH F β c₀ (Complex.exp (ray u θ) / (t : ℂ))) +
      (α * (c₀ / (t : ℂ))) * (∫ u in Ioi (0 : ℝ), hankelK 0 (ray u θ)) := fun θ hθ hcos ↦ by
    rw [integral_Ioi_shift (-Real.log t), ← integral_const_mul]
    have hint1 : IntegrableOn (fun u : ℝ ↦
        hankelK β (ray u θ) * singH F β c₀ (Complex.exp (ray u θ) / (t : ℂ))) (Ioi 0) :=
      (((integrableOn_exp_superexp_Ioi hcos (1 - β) 0).add
        ((integrableOn_exp_superexp_Ioi hcos (1 - β + max β 0) 0).const_mul _)).const_mul C).mono'
        ((by fun_prop : Continuous _).mul
          (continuous_singH_ray hψ_le ht hF_holo (lt_of_le_of_lt hθ hφ_lt))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ norm_K_mul_singH_ray_le hφ_pi hθ ht hbound)
    have hint2 : IntegrableOn (fun u : ℝ ↦ (α * (c₀ / (t : ℂ))) * hankelK 0 (ray u θ)) (Ioi 0) :=
      ((integrableOn_exp_superexp_Ioi hcos 1 0).const_mul ‖α * (c₀ / (t : ℂ))‖).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ by
          rw [norm_mul, norm_hankelK_ray]; exact le_of_eq (by rw [sub_zero]))
    rw [← integral_const_mul, ← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show ray (u + -Real.log t) θ =
      ray u θ - (Real.log t : ℂ) by simp only [ray]; push_cast; ring,
      hpt_eq u θ (lt_of_le_of_lt hθ hφ_pi)]
  have hhi := hray_split φ (by rw [abs_of_pos hφ_pos]) hcosφ
  have hlo := hray_split (-φ) (by rw [abs_neg, abs_of_pos hφ_pos]) (by rwa [Real.cos_neg])
  simp only [show ∀ u : ℝ, ray u (-φ) = (u : ℂ) - (φ : ℂ) * Complex.I from
    fun u ↦ by simp only [ray]; push_cast; ring] at hlo
  have harc :
      α * (∫ θ in -φ..φ,
          Complex.exp ((t : ℂ) * Complex.exp (((-Real.log t : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) *
            F (Complex.exp (((-Real.log t : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) *
            Complex.exp (((-Real.log t : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) =
      (∫ θ in -φ..φ, hankelK β ((θ : ℂ) * Complex.I) *
            singH F β c₀ (Complex.exp ((θ : ℂ) * Complex.I) / (t : ℂ))) +
      (α * (c₀ / (t : ℂ))) * (∫ θ in -φ..φ, hankelK 0 ((θ : ℂ) * Complex.I)) := by
    have hcont1 : ContinuousOn (fun θ : ℝ ↦ hankelK β ((θ : ℂ) * Complex.I) *
          singH F β c₀ (Complex.exp ((θ : ℂ) * Complex.I) / (t : ℂ))) (uIcc (-φ) φ) := by
      rw [Set.uIcc_of_le (by linarith)]
      exact (by fun_prop : Continuous _).continuousOn.mul
        (continuousOn_singH_arc hψ_le hφ_lt ht hF_holo)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hcont1.intervalIntegrable
        ((by fun_prop : Continuous _).intervalIntegrable (-φ) φ)]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hθ
    rw [show ((-Real.log t : ℝ) : ℂ) + (θ : ℂ) * Complex.I = ray 0 θ - (Real.log t : ℂ) by
      simp only [ray]; push_cast; ring, hpt_eq 0 θ (lt_of_le_of_lt (abs_le.mpr hθ) hφ_pi)]
    simp only [ray, Complex.ofReal_zero, zero_add]
  rw [hinv, show ∀ x y z : ℂ, α * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (x - y + Complex.I * z)) =
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (α * x - α * y + Complex.I * (α * z)) from
    fun _ _ _ ↦ by ring]
  dsimp only [ray] at hhi ⊢; rw [hhi, hlo, harc]
  congr 1; linear_combination (α * (c₀ / (t : ℂ))) * hzero

private lemma tendsto_ray_integral_hankel {F : ℂ → ℂ} {ψ φ β C θ : ℝ} {A c₀ : ℂ}
    (hψ_le : ψ ≤ Real.pi) (hφ_lt : φ < ψ) (hθ : |θ| ≤ φ) (hcos : Real.cos θ < 0) (hC : 0 ≤ C)
    (hF_holo : DifferentiableOn ℂ F {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ})
    (hF_sing : Tendsto (singH F β c₀) (𝓝[{s : ℂ | s ≠ 0 ∧ |s.arg| < ψ}] 0) (𝓝 A))
    (hbound : ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ φ → ‖singH F β c₀ s‖ ≤ C * (1 + ‖s‖ ^ max β 0)) :
    Tendsto (fun t : ℝ ↦ ∫ u in Ioi (0 : ℝ),
      hankelK β (ray u θ) * singH F β c₀ (Complex.exp (ray u θ) / (t : ℂ)))
      atTop (𝓝 ((∫ u in Ioi (0 : ℝ), hankelK β (ray u θ)) * A)) := by
  rw [← integral_mul_const]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun u : ℝ ↦ C * (Real.exp (Real.cos θ * Real.exp u + (1 - β) * u) +
      Real.exp (Real.cos θ * Real.exp u + (1 - β + max β 0) * u))) ?_ ?_
    (((integrableOn_exp_superexp_Ioi hcos (1 - β) 0).add
      (integrableOn_exp_superexp_Ioi hcos (1 - β + max β 0) 0)).const_mul C)
    (Filter.Eventually.of_forall fun u ↦
      (tendsto_singH_ray hψ_le hφ_lt hF_sing hθ (u := u)).const_mul _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact ((by fun_prop : Continuous _).mul (continuous_singH_ray hψ_le (by linarith)
      hF_holo (lt_of_le_of_lt hθ hφ_lt))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    refine Filter.Eventually.of_forall fun u ↦ ?_
    have htpow : t ^ (-max β 0) ≤ 1 := by
      rw [← Real.one_rpow (-max β 0)]
      exact Real.rpow_le_rpow_of_nonpos zero_lt_one ht (by linarith [le_max_right β 0])
    have hstep := mul_le_mul_of_nonneg_right htpow
      (Real.exp_nonneg (Real.cos θ * Real.exp u + (1 - β + max β 0) * u))
    exact (norm_K_mul_singH_ray_le (lt_of_lt_of_le hφ_lt hψ_le) hθ (by linarith : 0 < t)
      hbound (u := u)).trans (mul_le_mul_of_nonneg_left (by linarith) hC)

private lemma tendsto_arc_integral_hankel {F : ℂ → ℂ} {ψ φ β C : ℝ} {A c₀ : ℂ}
    (hψ_le : ψ ≤ Real.pi) (hφ_pos : 0 < φ) (hφ_lt : φ < ψ) (hC : 0 ≤ C)
    (hF_holo : DifferentiableOn ℂ F {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ})
    (hF_sing : Tendsto (singH F β c₀) (𝓝[{s : ℂ | s ≠ 0 ∧ |s.arg| < ψ}] 0) (𝓝 A))
    (hbound : ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ φ → ‖singH F β c₀ s‖ ≤ C * (1 + ‖s‖ ^ max β 0)) :
    Tendsto (fun t : ℝ ↦ ∫ θ in -φ..φ, hankelK β ((θ : ℂ) * Complex.I) *
        singH F β c₀ (Complex.exp ((θ : ℂ) * Complex.I) / (t : ℂ)))
      atTop (𝓝 ((∫ θ in -φ..φ, hankelK β ((θ : ℂ) * Complex.I)) * A)) := by
  simp_rw [intervalIntegral.integral_of_le (by linarith : -φ ≤ φ)]
  rw [← integral_mul_const]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ : ℝ ↦ 2 * C * Real.exp 1) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact (((by fun_prop : Continuous _).continuousOn.mul
      (continuousOn_singH_arc hψ_le hφ_lt (by linarith) hF_holo)).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have h1 := norm_K_mul_singH_ray_le (lt_of_lt_of_le hφ_lt hψ_le)
      (abs_le.mpr (Ioc_subset_Icc_self hθ)) (by linarith : 0 < t) hbound (u := 0)
    simp only [ray, Complex.ofReal_zero, zero_add, Real.exp_zero, mul_one, mul_zero, add_zero] at h1
    have htpow : t ^ (-max β 0) ≤ 1 := by
      rw [← Real.one_rpow (-max β 0)]
      exact Real.rpow_le_rpow_of_nonpos zero_lt_one ht (by linarith [le_max_right β 0])
    have hexp_le : Real.exp (Real.cos θ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (Real.cos_le_one θ)
    calc _ ≤ C * (Real.exp (Real.cos θ) + t ^ (-max β 0) * Real.exp (Real.cos θ)) := h1
      _ ≤ C * (Real.exp 1 + 1 * Real.exp 1) := by gcongr
      _ = 2 * C * Real.exp 1 := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have h := tendsto_singH_ray hψ_le hφ_lt hF_sing (abs_le.mpr (Ioc_subset_Icc_self hθ)) (u := 0)
    simp only [ray, Complex.ofReal_zero, zero_add] at h
    exact h.const_mul _

private theorem doetsch_transfer_zero
    {f : ℝ → ℂ} {F : ℂ → ℂ} {a ψ β : ℝ} {A c₀ : ℂ}
    (ha : 0 < a) (hψ_gt : Real.pi / 2 < ψ) (hψ_le : ψ ≤ Real.pi)
    (hf_cont : ContinuousOn f (Ioi 0))
    (hf_int : IntegrableOn (fun t : ℝ ↦ (Real.exp (-a * t) : ℂ) * f t) (Ioi 0))
    (hF_holo : DifferentiableOn ℂ F {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ})
    (hF_lap : ∀ s : ℂ, a < s.re → F s = ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t)
    (hF_decay : ∃ R : ℝ, 0 < R ∧ ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℂ, s ≠ 0 → |s.arg| < ψ → R ≤ ‖s‖ → ‖F s‖ ≤ M * ‖s‖ ^ (-δ))
    (hF_sing : Tendsto (fun s : ℂ ↦ s ^ (β : ℂ) * (F s - c₀))
      (𝓝[{s : ℂ | s ≠ 0 ∧ |s.arg| < ψ}] 0) (𝓝 A)) :
    Tendsto (fun t : ℝ ↦ ((t ^ (1 - β) : ℝ) : ℂ) * f t) atTop (𝓝 (A / (Real.Gamma β : ℂ))) := by
  set φ : ℝ := (Real.pi / 2 + ψ) / 2
  have hφ_gt : Real.pi / 2 < φ := by dsimp only [φ]; linarith
  have hφ_lt : φ < ψ := by dsimp only [φ]; linarith
  have hφ_pos : 0 < φ := by linarith [Real.pi_pos]
  have hφ_pi : φ < Real.pi := lt_of_lt_of_le hφ_lt hψ_le
  have hcosφ : Real.cos φ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hφ_gt (by linarith)
  obtain ⟨R, hR, M, hM, δ, hδ, hdecay⟩ := hF_decay
  obtain ⟨C, hC, hbound⟩ := sector_h_poly_bound hψ_le hφ_lt hF_holo hR hM hδ hdecay hF_sing
  have h_hi := tendsto_ray_integral_hankel hψ_le hφ_lt (by rw [abs_of_pos hφ_pos])
    hcosφ hC hF_holo hF_sing hbound
  have h_lo := tendsto_ray_integral_hankel hψ_le hφ_lt (by rw [abs_neg, abs_of_pos hφ_pos])
    (by rwa [Real.cos_neg]) hC hF_holo hF_sing hbound
  simp only [show ∀ u : ℝ, ray u (-φ) = (u : ℂ) - (φ : ℂ) * Complex.I from
    fun u ↦ by simp only [ray]; push_cast; ring] at h_lo
  have hcomb := (((h_hi.sub h_lo).add ((tendsto_arc_integral_hankel hψ_le hφ_pos hφ_lt hC
    hF_holo hF_sing hbound).const_mul Complex.I)).const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹)
  rw [show (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (((∫ u in Ioi (0 : ℝ), hankelK β (ray u φ)) * A) -
      ((∫ u in Ioi (0 : ℝ), hankelK β ((u : ℂ) - (φ : ℂ) * Complex.I)) * A) +
      Complex.I * ((∫ θ in -φ..φ, hankelK β ((θ : ℂ) * Complex.I)) * A)) =
      A / (Real.Gamma β : ℂ) by
    rw [← Complex.Gamma_ofReal, div_eq_mul_inv, inv_Gamma_eq_hankel_logPolar hφ_gt hφ_pi (β : ℂ)]
    simp only [hankelK, ray]; ring] at hcomb
  exact hcomb.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact
    (rescaled_hankel_identity ha hψ_le hφ_gt hφ_lt hf_cont hf_int hF_holo hF_lap
      ⟨R, hR, M, hM, δ, hδ, hdecay⟩ hbound ht).symm)

/-- **Doetsch's Complex Laplace Singularity-Transfer Theorem** (G. Doetsch, *Introduction to the
Theory and Application of the Laplace Transformation*, Springer-Verlag, 1974, Chapter 37,
Theorem 37.1, pp. 254–259): if `f : ℝ → ℂ` is `C¹` on `(0, ∞)` with `t ↦ e^{-a t} f(t)` integrable
on `(0, ∞)` for some `a > s₀`, and its Laplace transform extends to a function `F : ℂ → ℂ`
holomorphic on `obtuseSector s₀ ψ` (`π / 2 < ψ ≤ π`) that decays algebraically as `|s| → ∞` in
`obtuseSector s₀ ψ` and satisfies `(s - s₀)^β (F(s) - c₀) → A` as `s → s₀` in `obtuseSector s₀ ψ`
with `β ∉ {0, -1, -2, …}`, then `t^{1 - β} e^{-s₀ t} f(t) → A / Γ(β)` as `t → +∞`. -/
theorem doetsch_laplace_singularity_transfer
    {f : ℝ → ℂ} {F : ℂ → ℂ} {s₀ a ψ β : ℝ} {A c₀ : ℂ}
    (ha : s₀ < a) (hψ_gt : Real.pi / 2 < ψ) (hψ_le : ψ ≤ Real.pi)
    (_hβ : ∀ n : ℕ, β ≠ -(n : ℝ))
    (hf_smooth : ContDiffOn ℝ 1 f (Ioi 0))
    (hf_int : IntegrableOn (fun t : ℝ ↦ (Real.exp (-a * t) : ℂ) * f t) (Ioi 0))
    (hF_holo : DifferentiableOn ℂ F (obtuseSector s₀ ψ))
    (hF_lap : ∀ s : ℂ, a < s.re →
      F s = ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t)
    (hF_decay : ∃ R : ℝ, 0 < R ∧ ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ obtuseSector s₀ ψ, R ≤ ‖s - (s₀ : ℂ)‖ → ‖F s‖ ≤ M * ‖s - (s₀ : ℂ)‖ ^ (-δ))
    (hF_sing : Tendsto (fun s : ℂ ↦ (s - (s₀ : ℂ)) ^ (β : ℂ) * (F s - c₀))
      (𝓝[obtuseSector s₀ ψ] (s₀ : ℂ)) (𝓝 A)) :
    Tendsto (fun t : ℝ ↦ ((t ^ (1 - β) * Real.exp (-s₀ * t) : ℝ) : ℂ) * f t)
      atTop (𝓝 (A / (Real.Gamma β : ℂ))) := by
  set f' : ℝ → ℂ := fun t ↦ (Real.exp (-s₀ * t) : ℂ) * f t
  set F' : ℂ → ℂ := fun s ↦ F (s + (s₀ : ℂ))
  have hshift_mem : ∀ s : ℂ, s ∈ {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ} →
      s + (s₀ : ℂ) ∈ obtuseSector s₀ ψ := fun s ⟨hne, harg⟩ ↦
    ⟨fun h0 ↦ hne (by linear_combination h0), by simpa [add_sub_cancel_right] using harg⟩
  have hf'_cont : ContinuousOn f' (Ioi 0) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (Real.exp (-s₀ * t) : ℂ)).continuousOn.mul
      hf_smooth.continuousOn
  have hf'_int : IntegrableOn (fun t : ℝ ↦ (Real.exp (-(a - s₀) * t) : ℂ) * f' t) (Ioi 0) :=
    hf_int.congr_fun (fun t _ ↦ by
      dsimp only [f']; rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring_nf)
      measurableSet_Ioi
  have hF'_lap : ∀ s : ℂ, a - s₀ < s.re →
      F' s = ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f' t := fun s hs ↦ by
    rw [show F' s = F (s + (s₀ : ℂ)) from rfl, hF_lap (s + (s₀ : ℂ)) (by simp; linarith)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp only [f']; rw [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
  have hF'_decay : ∃ R : ℝ, 0 < R ∧ ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℂ, s ≠ 0 → |s.arg| < ψ → R ≤ ‖s‖ → ‖F' s‖ ≤ M * ‖s‖ ^ (-δ) := by
    obtain ⟨R, hR, M, hM, δ, hδ, hdec⟩ := hF_decay
    exact ⟨R, hR, M, hM, δ, hδ, fun s hne harg hns ↦ by
      simpa [F', add_sub_cancel_right] using
        hdec (s + (s₀ : ℂ)) (hshift_mem s ⟨hne, harg⟩) (by simpa [add_sub_cancel_right] using hns)⟩
  have hF'_sing : Tendsto (fun s : ℂ ↦ s ^ (β : ℂ) * (F' s - c₀))
      (𝓝[{s : ℂ | s ≠ 0 ∧ |s.arg| < ψ}] 0) (𝓝 A) :=
    (hF_sing.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (l := 𝓝[{s : ℂ | s ≠ 0 ∧ |s.arg| < ψ}] 0) _
      (by simpa only [zero_add] using ((by fun_prop : Continuous fun s : ℂ ↦
        s + (s₀ : ℂ)).tendsto 0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hshift_mem s hs))).congr
      fun s ↦ by simp [F']
  refine (doetsch_transfer_zero (sub_pos.mpr ha) hψ_gt hψ_le hf'_cont hf'_int
    (hF_holo.comp (differentiable_id.add (differentiable_const (s₀ : ℂ))).differentiableOn
      hshift_mem) hF'_lap hF'_decay hF'_sing).congr fun t ↦ ?_
  dsimp only [f']; rw [Complex.ofReal_mul, mul_assoc]

/-- Real-valued specialization of `doetsch_laplace_singularity_transfer`: when `f : ℝ → ℝ` is real
and the singular coefficient `A : ℝ` and regular offset `c₀ : ℝ` are real,
`t^{1 - β} e^{-s₀ t} f(t) → A / Γ(β)` in `ℝ` as `t → +∞`. -/
theorem doetsch_laplace_singularity_transfer_real
    {f : ℝ → ℝ} {F : ℂ → ℂ} {s₀ a ψ β A c₀ : ℝ}
    (ha : s₀ < a) (hψ_gt : Real.pi / 2 < ψ) (hψ_le : ψ ≤ Real.pi)
    (hβ : ∀ n : ℕ, β ≠ -(n : ℝ))
    (hf_smooth : ContDiffOn ℝ 1 f (Ioi 0))
    (hf_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * f t) (Ioi 0))
    (hF_holo : DifferentiableOn ℂ F (obtuseSector s₀ ψ))
    (hF_lap : ∀ s : ℂ, a < s.re →
      F s = ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (f t : ℂ))
    (hF_decay : ∃ R : ℝ, 0 < R ∧ ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ obtuseSector s₀ ψ, R ≤ ‖s - (s₀ : ℂ)‖ → ‖F s‖ ≤ M * ‖s - (s₀ : ℂ)‖ ^ (-δ))
    (hF_sing : Tendsto (fun s : ℂ ↦ (s - (s₀ : ℂ)) ^ (β : ℂ) * (F s - (c₀ : ℂ)))
      (𝓝[obtuseSector s₀ ψ] (s₀ : ℂ)) (𝓝 (A : ℂ))) :
    Tendsto (fun t : ℝ ↦ t ^ (1 - β) * Real.exp (-s₀ * t) * f t)
      atTop (𝓝 (A / Real.Gamma β)) := by
  have hf_cd_c : ContDiffOn ℝ 1 (fun t : ℝ ↦ (f t : ℂ)) (Ioi 0) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hf_smooth
  have hf_int_c : IntegrableOn
      (fun t : ℝ ↦ (Real.exp (-a * t) : ℂ) * (f t : ℂ)) (Ioi 0) :=
    hf_int.ofReal.congr_fun (fun t _ ↦ Complex.ofReal_mul _ _) measurableSet_Ioi
  have hlim := doetsch_laplace_singularity_transfer ha hψ_gt hψ_le hβ
    hf_cd_c hf_int_c hF_holo hF_lap hF_decay hF_sing
  have hre := (Complex.continuous_re.tendsto ((A : ℂ) / (Real.Gamma β : ℂ))).comp hlim
  have hrhs : ((A : ℂ) / (Real.Gamma β : ℂ)).re = A / Real.Gamma β := by
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  rw [hrhs] at hre
  refine hre.congr fun t ↦ ?_
  simp only [Function.comp_apply, ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]

end LaplaceTransform
