module

public import PaperLib.NumberTheory.RiemannHypothesis.Lindelof
public import Mathlib.Analysis.Calculus.LogDeriv
public import TauCeti.NumberTheory.LSeries.DirichletEulerLog

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Conditional Analytic Bounds under the Riemann Hypothesis

This module establishes conditional analytic growth bounds under standard Lean axioms for
`riemannZeta` and `logDeriv riemannZeta` assuming `RiemannHypothesis`, together with the Hadamard
three-circles theorem on concentric annuli:

1. **Hadamard three-circles theorem**: modulus interpolation `M₁ ^ (1 - θ) * M₃ ^ θ` on concentric
   annuli `{w | r₁ ≤ ‖w - z₀‖ ≤ r₃}` (`θ = log (r₂ / r₁) / log (r₃ / r₁)`), proved from Mathlib's
   Hadamard three-lines theorem, with an exact sharpness witness on `z ↦ z ^ 2`.
2. **Canonical holomorphic branch of `log ζ`**: under `RiemannHypothesis`, a unique holomorphic
   logarithm `RiemannHypothesis.logZeta` on `{s | 1 / 2 < s.re ∧ 0 < s.im}` agreeing with the
   Euler-product Dirichlet series `LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff` on
   `{s | 1 < s.re ∧ 0 < s.im}`.
3. **Sub-logarithmic bounds via Borel–Carathéodory, three-circles, and Cauchy estimates**:
   `O((log s.im) ^ α)` bounds (`α ∈ (0, 1)`) on every half-plane `σ₀ ≤ s.re` (`1 / 2 < σ₀`),
   `4 ≤ s.im`, for `hRH.logZeta`, `iteratedDeriv n hRH.logZeta`, `logDeriv riemannZeta`, and
   `deriv (logDeriv riemannZeta)`.
4. **The Lindelöf hypothesis and vertical-strip bounds from `RiemannHypothesis`**: subpolynomial
   bounds `‖riemannZeta s‖ ≤ C * |s.im| ^ ε` for `1 / 2 ≤ s.re` (via Phragmén–Lindelöf and the
   functional equation), yielding `RiemannHypothesis.lindelofHypothesis` and convexity bounds for
   `σ₀ ≤ s.re ≤ 1 / 2`.

All results are proved unconditionally under standard Lean axioms following Mathlib's
`RiemannHypothesis` pattern.

## Main declarations

- `Complex.norm_le_interp_of_annulus`, `Complex.norm_le_interp_of_annulus_sq_witness`.
- `RiemannHypothesis.exists_differentiableOn_logZeta`, `RiemannHypothesis.logZeta`,
  `RiemannHypothesis.differentiableOn_logZeta`, `RiemannHypothesis.exp_logZeta`,
  `RiemannHypothesis.re_logZeta`, `RiemannHypothesis.deriv_logZeta`,
  `RiemannHypothesis.logZeta_eq_LSeries_eulerLogCoeff`,
  `RiemannHypothesis.norm_logZeta_le_inv_re_sub_one`,
  `RiemannHypothesis.logZeta_eq_of_eqOn_exp_comp`.
- `RiemannHypothesis.exists_norm_logZeta_le_log_rpow`,
  `RiemannHypothesis.exists_norm_iteratedDeriv_logZeta_le_log_rpow`,
  `RiemannHypothesis.exists_norm_logDeriv_riemannZeta_le_log_rpow`,
  `RiemannHypothesis.exists_norm_deriv_logDeriv_riemannZeta_le_log_rpow`.
- `RiemannHypothesis.exists_norm_riemannZeta_le_of_half_lt_re`,
  `RiemannHypothesis.exists_norm_riemannZeta_le_of_half_le_re`,
  `RiemannHypothesis.lindelofHypothesis`,
  `RiemannHypothesis.lindelofHypothesisOn_of_half_le`,
  `RiemannHypothesis.exists_norm_riemannZeta_le_of_le_half`.

## References

* Christopher Hughes, Solomon Lugmayer, Andrew Pearce-Crump, *The second moment of the Riemann
  zeta function at its local extrema*, arXiv:2411.05573 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Complex Filter Metric Real Set Topology
open scoped ComplexConjugate

/-! ### 1. Hadamard Three-Circles Theorem -/

namespace Complex

/-- **Hadamard three-circles theorem**: for `0 < r₁ < r₂ < r₃` and a function `f : ℂ → E`
holomorphic on the open annulus `{w | r₁ < ‖w - z₀‖ ∧ ‖w - z₀‖ < r₃}` and continuous on the closed
annulus `{w | r₁ ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ r₃}`, if `‖f w‖ ≤ M₁` on `sphere z₀ r₁` and
`‖f w‖ ≤ M₃` on `sphere z₀ r₃`, then for every `z ∈ sphere z₀ r₂`,
`‖f z‖ ≤ M₁ ^ (1 - θ) * M₃ ^ θ` where `θ = Real.log (r₂ / r₁) / Real.log (r₃ / r₁)`. -/
theorem norm_le_interp_of_annulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {z₀ z : ℂ} {r₁ r₂ r₃ M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (hdiff : DifferentiableOn ℂ f {w : ℂ | r₁ < ‖w - z₀‖ ∧ ‖w - z₀‖ < r₃})
    (hcont : ContinuousOn f {w : ℂ | r₁ ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ r₃})
    (hM₁ : ∀ w ∈ sphere z₀ r₁, ‖f w‖ ≤ M₁)
    (hM₃ : ∀ w ∈ sphere z₀ r₃, ‖f w‖ ≤ M₃)
    (hz : z ∈ sphere z₀ r₂) :
    ‖f z‖ ≤
      M₁ ^ (1 - Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) *
        M₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hr₃ : 0 < r₃ := hr₂.trans hr₂₃
  set l : ℝ := Real.log r₁
  set u : ℝ := Real.log r₃
  set g : ℂ → E := fun w ↦ f (z₀ + Complex.exp w)
  have hnorm_shift : ∀ w : ℂ, ‖(z₀ + Complex.exp w) - z₀‖ = Real.exp w.re := fun w ↦ by
    rw [add_sub_cancel_left, Complex.norm_exp]
  have hmaps_closed :
      MapsTo (fun w : ℂ ↦ z₀ + Complex.exp w) (HadamardThreeLines.verticalClosedStrip l u)
        {w : ℂ | r₁ ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ r₃} := fun w hw ↦ by
    simp only [HadamardThreeLines.verticalClosedStrip, mem_preimage, mem_Icc] at hw
    rw [mem_ofPred_eq, hnorm_shift]
    exact ⟨by simpa [l, Real.exp_log hr₁] using Real.exp_le_exp.mpr hw.1,
      by simpa [u, Real.exp_log hr₃] using Real.exp_le_exp.mpr hw.2⟩
  have hgd : DiffContOnCl ℂ g (HadamardThreeLines.verticalStrip l u) := by
    refine ⟨hdiff.comp (differentiable_const z₀ |>.add Complex.differentiable_exp).differentiableOn
      (fun w hw ↦ ?_),
      (hcont.comp (continuous_const.add Complex.continuous_exp).continuousOn hmaps_closed).mono
        (closure_minimal (preimage_mono Ioo_subset_Icc_self)
          (isClosed_Icc.preimage Complex.continuous_re))⟩
    simp only [HadamardThreeLines.verticalStrip, mem_preimage, mem_Ioo] at hw
    rw [mem_ofPred_eq, hnorm_shift]
    exact ⟨by simpa [l, Real.exp_log hr₁] using Real.exp_lt_exp.mpr hw.1,
      by simpa [u, Real.exp_log hr₃] using Real.exp_lt_exp.mpr hw.2⟩
  have hcompact : IsCompact {w : ℂ | r₁ ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ r₃} := by
    rw [show {w : ℂ | r₁ ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ r₃} = closedBall z₀ r₃ ∩ (ball z₀ r₁)ᶜ by
      ext w; simp [mem_closedBall, mem_ball, dist_eq_norm, and_comm]]
    exact (isCompact_closedBall z₀ r₃).inter_right isOpen_ball.isClosed_compl
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hcont
  have hz_norm : ‖z - z₀‖ = r₂ := by simpa [mem_sphere, dist_eq_norm] using hz
  have hz_ne : z - z₀ ≠ 0 := norm_ne_zero_iff.mp (hz_norm.symm ▸ hr₂.ne')
  set w₀ : ℂ := Complex.log (z - z₀)
  have hw₀_re : w₀.re = Real.log r₂ := by rw [Complex.log_re, hz_norm]
  have hbound := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (z := w₀)
    (Real.log_lt_log hr₁ (hr₁₂.trans hr₂₃))
    (by simp only [HadamardThreeLines.verticalClosedStrip, mem_preimage, mem_Icc, hw₀_re]
        exact ⟨(Real.log_lt_log hr₁ hr₁₂).le, (Real.log_lt_log hr₂ hr₂₃).le⟩)
    hgd ⟨B, by rintro _ ⟨w, hw, rfl⟩; exact hB _ (hmaps_closed hw)⟩
    (fun w hw ↦ hM₁ (z₀ + Complex.exp w) (by
      simp only [mem_preimage, mem_singleton_iff] at hw
      rw [mem_sphere, dist_eq_norm, hnorm_shift, hw, Real.exp_log hr₁]))
    (fun w hw ↦ hM₃ (z₀ + Complex.exp w) (by
      simp only [mem_preimage, mem_singleton_iff] at hw
      rw [mem_sphere, dist_eq_norm, hnorm_shift, hw, Real.exp_log hr₃]))
  have hθ : (w₀.re - l) / (u - l) = Real.log (r₂ / r₁) / Real.log (r₃ / r₁) := by
    rw [hw₀_re, Real.log_div hr₂.ne' hr₁.ne', Real.log_div hr₃.ne' hr₁.ne']
  rw [hθ] at hbound
  simpa only [g, w₀, Complex.exp_log hz_ne, add_sub_cancel] using hbound

/-- Sharpness witness for `Complex.norm_le_interp_of_annulus` on `z ↦ z ^ 2` with radii
`r₁ = 1`, `r₂ = 2`, `r₃ = 4`: the boundary bounds `M₁ = 1` and `M₃ = 16` hold and the three-circles
inequality is attained with equality `‖(2 : ℂ) ^ 2‖ = 4`. -/
theorem norm_le_interp_of_annulus_sq_witness :
    (∀ w ∈ sphere (0 : ℂ) 1, ‖w ^ 2‖ ≤ (1 : ℝ)) ∧
      (∀ w ∈ sphere (0 : ℂ) 4, ‖w ^ 2‖ ≤ (16 : ℝ)) ∧
      ‖(2 : ℂ) ^ 2‖ =
        (1 : ℝ) ^ (1 - Real.log (2 / 1) / Real.log (4 / 1)) *
          (16 : ℝ) ^ (Real.log (2 / 1) / Real.log (4 / 1)) := by
  have hM₁ : ∀ w ∈ sphere (0 : ℂ) 1, ‖w ^ 2‖ ≤ (1 : ℝ) := fun w hw ↦ by
    have h1 : ‖w‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hw
    rw [norm_pow, h1]; norm_num
  have hM₃ : ∀ w ∈ sphere (0 : ℂ) 4, ‖w ^ 2‖ ≤ (16 : ℝ) := fun w hw ↦ by
    have h4 : ‖w‖ = 4 := by simpa [mem_sphere, dist_eq_norm] using hw
    rw [norm_pow, h4]; norm_num
  have hle := norm_le_interp_of_annulus (f := fun z : ℂ ↦ z ^ 2) (z₀ := 0) (z := 2)
    zero_lt_one one_lt_two (by norm_num : (2 : ℝ) < 4)
    (differentiable_id.pow 2).differentiableOn (continuous_id.pow 2).continuousOn hM₁ hM₃ (by simp)
  have hθ : Real.log (2 / 1) / Real.log (4 / 1) = 1 / 2 := by
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [div_one, div_one, h4]
    field_simp [hlog2]
  refine ⟨hM₁, hM₃, le_antisymm hle ?_⟩
  rw [hθ, Real.one_rpow, one_mul, show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

end Complex

/-! ### 2. Canonical Holomorphic Branch of `log ζ` under `RiemannHypothesis` -/

private lemma norm_LSeries_eulerLogCoeff_one_le {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff s‖ ≤ 1 / (s.re - 1) := by
  set χ : DirichletCharacter ℂ 1 := 1
  have hsum_norm : Summable fun n : ℕ ↦ ‖LSeries.term χ.eulerLogCoeff s n‖ :=
    (χ.LSeriesSummable_eulerLogCoeff hs).norm
  have htsum_eq : ∑' n : ℕ, ‖LSeries.term χ.eulerLogCoeff s n‖ =
      ∑' n : ℕ, ‖LSeries.term χ.eulerLogCoeff s (n + 2)‖ := by
    rw [hsum_norm.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum_norm).tsum_eq_zero_add]
    simp only [LSeries.term_zero, norm_zero, zero_add, LSeries.term_of_ne_zero one_ne_zero,
      DirichletCharacter.eulerLogCoeff_one, zero_div]
  have hzeta_sum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term χ.eulerLogCoeff s (n + 2)‖ ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re) := fun n ↦ by
    rw [LSeries.norm_term_eq]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    rw [show (((n + 1 : ℕ) : ℝ) + 1) = (n + 2 : ℝ) by push_cast; ring,
      Real.rpow_neg (by positivity), ← one_div, show ((n + 2 : ℕ) : ℝ) = (n + 2 : ℝ) by
        push_cast; ring]
    exact div_le_div_of_nonneg_right (χ.norm_eulerLogCoeff_le_one (n + 2)) (by positivity)
  have htail_le : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re) ≤ 1 / (s.re - 1) := by
    have hsplit : (riemannZeta s.re).re =
        1 + ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re) := by
      rw [← hzeta_sum.tsum_eq, hzeta_sum.summable.tsum_eq_zero_add]; simp
    have hre_le : (riemannZeta s.re).re ≤ 1 + 1 / (s.re - 1) :=
      (Complex.re_le_norm _).trans (by
        simpa using RiemannZeta.norm_riemannZeta_le_one_add_inv (s := (s.re : ℂ)) (by simpa))
    linarith
  calc ‖LSeries χ.eulerLogCoeff s‖
      ≤ ∑' n : ℕ, ‖LSeries.term χ.eulerLogCoeff s n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ = ∑' n : ℕ, ‖LSeries.term χ.eulerLogCoeff s (n + 2)‖ := htsum_eq
    _ ≤ ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re) :=
        ((summable_nat_add_iff 2).mpr hsum_norm).tsum_le_tsum hterm_le
          ((summable_nat_add_iff 1).mpr hzeta_sum.summable)
    _ ≤ 1 / (s.re - 1) := htail_le

private lemma isOpen_re_gt_inter_im_gt (a : ℝ) : IsOpen {s : ℂ | a < s.re ∧ 0 < s.im} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)

/-- Under `RiemannHypothesis`, there exists a holomorphic logarithm `L` of `riemannZeta` on the
open quadrant `{s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}` that agrees with the Euler-product Dirichlet
series `LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff` on `{s : ℂ | 1 < s.re ∧ 0 < s.im}`. -/
theorem RiemannHypothesis.exists_differentiableOn_logZeta (hRH : RiemannHypothesis) :
    ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} ∧
      EqOn (Complex.exp ∘ L) riemannZeta {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} ∧
      EqOn L (LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff)
        {s : ℂ | 1 < s.re ∧ 0 < s.im} := by
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}
  have hUconv : Convex ℝ U := (convex_halfSpace_re_gt (1 / 2)).inter (convex_halfSpace_im_gt 0)
  have hp_mem : ((2 : ℂ) + I) ∈ U := by simp [U]; norm_num
  have hUsc : IsSimplyConnected U :=
    have : ContractibleSpace U := hUconv.contractibleSpace ⟨_, hp_mem⟩
    SimplyConnectedSpace.ofContractible _
  have hne1 : ∀ s ∈ U, s ≠ 1 := fun s hs h1 ↦ by have := hs.2; rw [h1] at this; simp at this
  have hnz : (0 : ℂ) ∉ riemannZeta '' U := by
    rintro ⟨s, hs, h0⟩; exact riemannZeta_ne_zero_of_half_lt_re hRH hs.1 (hne1 s hs) h0
  obtain ⟨L₀, hL₀d, hL₀exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hUsc
    (isOpen_re_gt_inter_im_gt (1 / 2))
    (fun s hs ↦ (differentiableAt_riemannZeta (hne1 s hs)).differentiableWithinAt) hnz
  set χ : DirichletCharacter ℂ 1 := 1
  set F : ℂ → ℂ := LSeries χ.eulerLogCoeff
  set p : ℂ := 2 + I
  have hp_gt1 : 1 < p.re := by simp [p]
  have hFexp : ∀ s : ℂ, 1 < s.re → Complex.exp (F s) = riemannZeta s := fun s hs ↦ by
    simpa [F, χ, DirichletCharacter.LFunction_modOne_eq] using χ.exp_LSeries_eulerLogCoeff hs
  set L : ℂ → ℂ := fun s ↦ L₀ s + (F p - L₀ p)
  have hLd : DifferentiableOn ℂ L U := hL₀d.add_const _
  have hLexp : EqOn (Complex.exp ∘ L) riemannZeta U := fun s hs ↦ by
    have hp_exp : Complex.exp (F p) = Complex.exp (L₀ p) :=
      (hFexp p hp_gt1).trans (hL₀exp hp_mem).symm
    simp only [Function.comp_apply, L, Complex.exp_add, Complex.exp_sub, hp_exp,
      div_self (Complex.exp_ne_zero _), mul_one]
    exact hL₀exp hs
  have hVU : {s : ℂ | 1 < s.re ∧ 0 < s.im} ⊆ U := fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
  have hFd : DifferentiableOn ℂ F {s : ℂ | 1 < s.re ∧ 0 < s.im} :=
    χ.differentiableOn_LSeries_eulerLogCoeff.mono fun _ hs ↦ hs.1
  have hLF : EqOn L F {s : ℂ | 1 < s.re ∧ 0 < s.im} :=
    ContinuousOn.eqOn_of_eqOn_exp_comp (hLd.mono hVU).continuousOn hFd.continuousOn
      ((convex_halfSpace_re_gt 1).inter (convex_halfSpace_im_gt 0)).isPreconnected
      ((hLexp.mono hVU).trans fun s hs ↦ (hFexp s hs.1).symm)
      ⟨hp_gt1, by simp [p]⟩ (by simp [L])
  exact ⟨L, hLd, hLexp, hLF⟩

/-- The canonical holomorphic branch of `log ζ` on `{s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}` under
`RiemannHypothesis`, normalized to agree with the Euler-product Dirichlet series
`LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff` on `{s : ℂ | 1 < s.re ∧ 0 < s.im}`. -/
noncomputable def RiemannHypothesis.logZeta (hRH : RiemannHypothesis) : ℂ → ℂ :=
  hRH.exists_differentiableOn_logZeta.choose

/-- Under `RiemannHypothesis`, `hRH.logZeta` is holomorphic on `{s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}`.
-/
theorem RiemannHypothesis.differentiableOn_logZeta (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ hRH.logZeta {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} :=
  hRH.exists_differentiableOn_logZeta.choose_spec.1

/-- Under `RiemannHypothesis`, `exp (hRH.logZeta s) = riemannZeta s` on
`{s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}`. -/
theorem RiemannHypothesis.exp_logZeta (hRH : RiemannHypothesis) {s : ℂ}
    (hre : 1 / 2 < s.re) (him : 0 < s.im) :
    Complex.exp (hRH.logZeta s) = riemannZeta s :=
  hRH.exists_differentiableOn_logZeta.choose_spec.2.1 ⟨hre, him⟩

/-- Under `RiemannHypothesis`, `(hRH.logZeta s).re = Real.log ‖riemannZeta s‖` on
`{s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}`. -/
theorem RiemannHypothesis.re_logZeta (hRH : RiemannHypothesis) {s : ℂ}
    (hre : 1 / 2 < s.re) (him : 0 < s.im) :
    (hRH.logZeta s).re = Real.log ‖riemannZeta s‖ := by
  rw [← hRH.exp_logZeta hre him, Complex.norm_exp, Real.log_exp]

/-- Under `RiemannHypothesis`, `deriv hRH.logZeta s = logDeriv riemannZeta s` on
`{s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}`. -/
theorem RiemannHypothesis.deriv_logZeta (hRH : RiemannHypothesis) {s : ℂ}
    (hre : 1 / 2 < s.re) (him : 0 < s.im) :
    deriv hRH.logZeta s = logDeriv riemannZeta s :=
  TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp (isOpen_re_gt_inter_im_gt (1 / 2))
    hRH.differentiableOn_logZeta hRH.exists_differentiableOn_logZeta.choose_spec.2.1 ⟨hre, him⟩

/-- Under `RiemannHypothesis`, `hRH.logZeta` agrees with the Euler-product Dirichlet series
`LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff` on `{s : ℂ | 1 < s.re ∧ 0 < s.im}`. -/
theorem RiemannHypothesis.logZeta_eq_LSeries_eulerLogCoeff (hRH : RiemannHypothesis) {s : ℂ}
    (hre : 1 < s.re) (him : 0 < s.im) :
    hRH.logZeta s = LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff s :=
  hRH.exists_differentiableOn_logZeta.choose_spec.2.2 ⟨hre, him⟩

/-- Under `RiemannHypothesis`, `‖hRH.logZeta s‖ ≤ 1 / (s.re - 1)` for all `1 < s.re` and
`0 < s.im`. -/
theorem RiemannHypothesis.norm_logZeta_le_inv_re_sub_one (hRH : RiemannHypothesis) {s : ℂ}
    (hre : 1 < s.re) (him : 0 < s.im) :
    ‖hRH.logZeta s‖ ≤ 1 / (s.re - 1) := by
  rw [hRH.logZeta_eq_LSeries_eulerLogCoeff hre him]
  exact norm_LSeries_eulerLogCoeff_one_le hre

/-- Uniqueness of `hRH.logZeta`: any holomorphic logarithm `L` of `riemannZeta` on
`{s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}` agreeing with `hRH.logZeta` at a single point of the quadrant
agrees with `hRH.logZeta` throughout the quadrant. -/
theorem RiemannHypothesis.logZeta_eq_of_eqOn_exp_comp (hRH : RiemannHypothesis) {L : ℂ → ℂ}
    (hLd : DifferentiableOn ℂ L {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im})
    (hLexp : EqOn (Complex.exp ∘ L) riemannZeta {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im})
    {z₀ : ℂ} (hz₀ : z₀ ∈ {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}) (heq : L z₀ = hRH.logZeta z₀) :
    EqOn L hRH.logZeta {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} :=
  ContinuousOn.eqOn_of_eqOn_exp_comp hLd.continuousOn hRH.differentiableOn_logZeta.continuousOn
    ((convex_halfSpace_re_gt (1 / 2)).inter (convex_halfSpace_im_gt 0)).isPreconnected
    (hLexp.trans hRH.exists_differentiableOn_logZeta.choose_spec.2.1.symm) hz₀ heq

/-! ### 3. Borel–Carathéodory, Three-Circles, and Cauchy Derivative Bounds under RH -/

private lemma norm_logZeta_le_two_of_three_halves_le (hRH : RiemannHypothesis) {s : ℂ}
    (hre : 3 / 2 ≤ s.re) (him : 0 < s.im) : ‖hRH.logZeta s‖ ≤ 2 := by
  refine (hRH.norm_logZeta_le_inv_re_sub_one (by linarith) him).trans ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

private lemma exists_norm_logZeta_le_mul_log (hRH : RiemannHypothesis) {σ₀ : ℝ}
    (hσ₀ : 1 / 2 < σ₀) :
    ∃ C > 0, ∀ s : ℂ, σ₀ ≤ s.re → 2 ≤ s.im → ‖hRH.logZeta s‖ ≤ C * Real.log s.im := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set σ₁ : ℝ := min σ₀ 1
  have hσ₁_gt : 1 / 2 < σ₁ := lt_min hσ₀ (by norm_num)
  have hσ₁_le : σ₁ ≤ 1 := min_le_right _ _
  set δ : ℝ := σ₁ - 1 / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  set R : ℝ := 1 - δ / 2
  have hR_pos : 0 < R := by dsimp only [R, δ]; linarith
  have hR_lt1 : R < 1 := by dsimp only [R]; linarith
  set K₁ : ℝ := Real.log 11 / Real.log 2 + 1
  have hK₁_pos : 0 < K₁ := by
    have : 0 < Real.log 11 := Real.log_pos (by norm_num); positivity
  set C : ℝ := max (2 / Real.log 2) ((4 / δ) * K₁ + (8 / δ) / Real.log 2)
  refine ⟨C, by positivity, fun s hre him ↦ ?_⟩
  have hre₁ : σ₁ ≤ s.re := (min_le_left σ₀ 1).trans hre
  have hlog_ge : Real.log 2 ≤ Real.log s.im := Real.log_le_log zero_lt_two him
  have hlog_pos : 0 < Real.log s.im := hlog2.trans_le hlog_ge
  by_cases hs32 : (3 / 2 : ℝ) ≤ s.re
  · calc ‖hRH.logZeta s‖ ≤ 2 :=
          norm_logZeta_le_two_of_three_halves_le hRH hs32 (by linarith)
      _ = (2 / Real.log 2) * Real.log 2 := (div_mul_cancel₀ 2 hlog2.ne').symm
      _ ≤ C * Real.log s.im := by gcongr; exact le_max_left _ _
  · push Not at hs32
    set c : ℂ := (3 / 2 : ℂ) + (s.im : ℂ) * I
    set f : ℂ → ℂ := fun w ↦ hRH.logZeta (c + w)
    set M : ℝ := K₁ * Real.log s.im
    have hc_re : ∀ w : ℂ, (c + w).re = 3 / 2 + w.re := fun w ↦ by simp [c]
    have hc_im : ∀ w : ℂ, (c + w).im = s.im + w.im := fun w ↦ by simp [c]
    have hmaps : MapsTo (fun w : ℂ ↦ c + w) (ball 0 R) {u : ℂ | 1 / 2 < u.re ∧ 0 < u.im} := by
      intro w hw
      have hwR : ‖w‖ < R := mem_ball_zero_iff.mp hw
      have hre1 : -R < w.re := (abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt hwR)).1
      have him1 : -R < w.im := (abs_lt.mp ((Complex.abs_im_le_norm w).trans_lt hwR)).1
      rw [mem_ofPred_eq, hc_re, hc_im]
      exact ⟨by dsimp only [R, δ] at hre1; linarith, by linarith⟩
    have hf_diff : DifferentiableOn ℂ f (ball 0 R) :=
      hRH.differentiableOn_logZeta.comp
        (differentiable_const c |>.add differentiable_id).differentiableOn hmaps
    have hf_re : MapsTo f (ball 0 R) {z : ℂ | z.re ≤ M} := fun w hw ↦ by
      have hcw := hmaps hw
      have hwR : ‖w‖ < R := mem_ball_zero_iff.mp hw
      have hw_re_le : w.re ≤ 1 :=
        ((le_abs_self _).trans (Complex.abs_re_le_norm w)).trans (hwR.le.trans hR_lt1.le)
      have hw_im_abs : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans (hwR.le.trans hR_lt1.le)
      have hcw_im_ge : (1 : ℝ) ≤ (c + w).im := by rw [hc_im]; linarith [(abs_le.mp hw_im_abs).1]
      have hzeta_le : ‖riemannZeta (c + w)‖ ≤ 11 * s.im := by
        have h1 := RiemannZeta.norm_riemannZeta_le_of_half_le_re (s := c + w) hcw.1.le
          (by rwa [abs_of_nonneg (by linarith)])
        rw [abs_of_nonneg (by linarith), hc_re, hc_im] at h1
        linarith [(abs_le.mp hw_im_abs).2]
      have hzeta_pos : 0 < ‖riemannZeta (c + w)‖ := by
        rw [← hRH.exp_logZeta hcw.1 hcw.2, Complex.norm_exp]; exact Real.exp_pos _
      simp only [mem_ofPred_eq, f]
      rw [hRH.re_logZeta hcw.1 hcw.2]
      calc Real.log ‖riemannZeta (c + w)‖
          ≤ Real.log (11 * s.im) := Real.log_le_log hzeta_pos hzeta_le
        _ = Real.log 11 + Real.log s.im := Real.log_mul (by norm_num) (by linarith)
        _ ≤ (Real.log 11 / Real.log 2) * Real.log s.im + Real.log s.im := by
            have h1 : Real.log 11 = (Real.log 11 / Real.log 2) * Real.log 2 :=
              (div_mul_cancel₀ _ hlog2.ne').symm
            have h2 : 0 ≤ Real.log 11 / Real.log 2 :=
              div_nonneg (Real.log_nonneg (by norm_num)) hlog2.le
            linarith [mul_le_mul_of_nonneg_left hlog_ge h2]
        _ = M := by dsimp only [M, K₁]; ring
    set z : ℂ := s - c
    have hz_norm : ‖z‖ = 3 / 2 - s.re := by
      have hz_eq : z = ((s.re - 3 / 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [z, c]
      rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
    have hz_lt : ‖z‖ < R := by rw [hz_norm]; dsimp only [R, δ]; linarith
    have hRz : δ / 2 ≤ R - ‖z‖ := by rw [hz_norm]; dsimp only [R, δ]; linarith
    have hf0 : ‖f 0‖ ≤ 2 := by
      simpa only [f, add_zero] using
        norm_logZeta_le_two_of_three_halves_le hRH (by simp [c]) (by simp [c]; linarith)
    have hbc := Complex.borelCaratheodory (mul_pos hK₁_pos hlog_pos) hf_diff hf_re hR_pos
      (mem_ball_zero_iff.mpr hz_lt)
    rw [show f z = hRH.logZeta s by simp [f, z]] at hbc
    have hM_pos : 0 < M := mul_pos hK₁_pos hlog_pos
    have hterm1 : 2 * M * ‖z‖ / (R - ‖z‖) ≤ (4 / δ) * M := by
      have hz1 : 2 * M * ‖z‖ ≤ 2 * M := by nlinarith [hz_lt.le.trans hR_lt1.le]
      calc 2 * M * ‖z‖ / (R - ‖z‖) ≤ (2 * M) / (δ / 2) :=
            div_le_div₀ (by positivity) hz1 (by positivity) hRz
        _ = (4 / δ) * M := by field_simp [hδ_pos.ne']; ring
    have hterm2 : ‖f 0‖ * (R + ‖z‖) / (R - ‖z‖) ≤ 8 / δ := by
      calc ‖f 0‖ * (R + ‖z‖) / (R - ‖z‖) ≤ 4 / (δ / 2) :=
            div_le_div₀ (by positivity) (by nlinarith [norm_nonneg (f 0)]) (by positivity) hRz
        _ = 8 / δ := by field_simp [hδ_pos.ne']; ring
    calc ‖hRH.logZeta s‖
        ≤ (4 / δ) * M + 8 / δ := by linarith
      _ = (4 / δ) * K₁ * Real.log s.im + ((8 / δ) / Real.log 2) * Real.log 2 := by
          rw [div_mul_cancel₀ _ hlog2.ne']; dsimp only [M]; ring
      _ ≤ (4 / δ) * K₁ * Real.log s.im + ((8 / δ) / Real.log 2) * Real.log s.im := by gcongr
      _ = ((4 / δ) * K₁ + (8 / δ) / Real.log 2) * Real.log s.im := by ring
      _ ≤ C * Real.log s.im := by gcongr; exact le_max_right _ _

private lemma exists_norm_logZeta_le_log_rpow_of_seven_halves (hRH : RiemannHypothesis) {σ₀ : ℝ}
    (hσ₀ : 1 / 2 < σ₀) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C > 0, ∀ s : ℂ, σ₀ ≤ s.re → 7 / 2 ≤ s.im →
      ‖hRH.logZeta s‖ ≤ C * (Real.log s.im) ^ α := by
  have hlog72 : 0 < Real.log (7 / 2) := Real.log_pos (by norm_num)
  set σ₁ : ℝ := min σ₀ 1
  have hσ₁_gt : 1 / 2 < σ₁ := lt_min hσ₀ (by norm_num)
  have hσ₁_le : σ₁ ≤ 1 := min_le_right _ _
  set σ' : ℝ := (1 / 2 + σ₁) / 2
  have hσ'_gt : 1 / 2 < σ' := by dsimp only [σ']; linarith
  have hσ'_lt : σ' < σ₁ := by dsimp only [σ']; linarith
  obtain ⟨C', hC', hBC⟩ := exists_norm_logZeta_le_mul_log hRH hσ'_gt
  set r₁ : ℝ := 1 / 4
  set r₀ : ℝ := 7 / 4 - σ₁
  set r₃ : ℝ := 7 / 4 - σ'
  have hr₁_pos : 0 < r₁ := by norm_num [r₁]
  have hr₁₀ : r₁ < r₀ := by dsimp only [r₁, r₀]; linarith
  have hr₀₃ : r₀ < r₃ := by dsimp only [r₀, r₃]; linarith
  have hr₃_lt : r₃ < 5 / 4 := by dsimp only [r₃]; linarith
  have hlog_r₀ : 0 < Real.log (r₀ / r₁) := Real.log_pos ((one_lt_div hr₁_pos).mpr hr₁₀)
  have hlog_r₃ : 0 < Real.log (r₃ / r₁) :=
    Real.log_pos ((one_lt_div hr₁_pos).mpr (hr₁₀.trans hr₀₃))
  have hlog_lt : Real.log (r₀ / r₁) < Real.log (r₃ / r₁) :=
    Real.log_lt_log (div_pos (hr₁_pos.trans hr₁₀) hr₁_pos) (div_lt_div_of_pos_right hr₀₃ hr₁_pos)
  set α : ℝ := Real.log (r₀ / r₁) / Real.log (r₃ / r₁)
  have hα_pos : 0 < α := div_pos hlog_r₀ hlog_r₃
  have hα_lt1 : α < 1 := (div_lt_one hlog_r₃).mpr hlog_lt
  set K : ℝ := max (2 * C') (2 / Real.log (7 / 2))
  have hK_pos : 0 < K := by positivity
  set C : ℝ := 2 ^ (1 - α) * K ^ α
  refine ⟨α, hα_pos, hα_lt1, C, by positivity, fun s hre him ↦ ?_⟩
  have hre₁ : σ₁ ≤ s.re := (min_le_left σ₀ 1).trans hre
  have hlog_ge : Real.log (7 / 2) ≤ Real.log s.im := Real.log_le_log (by norm_num) him
  have hlog_pos : 0 < Real.log s.im := hlog72.trans_le hlog_ge
  have h2_le_Klog : 2 ≤ K * Real.log s.im := by
    calc (2 : ℝ) = (2 / Real.log (7 / 2)) * Real.log (7 / 2) :=
          (div_mul_cancel₀ 2 hlog72.ne').symm
      _ ≤ K * Real.log s.im := by gcongr; exact le_max_right _ _
  have hCK_eq : (2 : ℝ) ^ (1 - α) * (K * Real.log s.im) ^ α = C * (Real.log s.im) ^ α := by
    rw [Real.mul_rpow hK_pos.le hlog_pos.le]; dsimp only [C]; ring
  by_cases hs32 : (3 / 2 : ℝ) ≤ s.re
  · calc ‖hRH.logZeta s‖ ≤ 2 :=
          norm_logZeta_le_two_of_three_halves_le hRH hs32 (by linarith)
      _ = (2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ α := by
          rw [← Real.rpow_add zero_lt_two, sub_add_cancel, Real.rpow_one]
      _ ≤ (2 : ℝ) ^ (1 - α) * (K * Real.log s.im) ^ α := by gcongr
      _ = C * (Real.log s.im) ^ α := hCK_eq
  · push Not at hs32
    set c : ℂ := (7 / 4 : ℂ) + (s.im : ℂ) * I
    set r₂ : ℝ := 7 / 4 - s.re
    have hr₁₂ : r₁ < r₂ := by dsimp only [r₁, r₂]; linarith
    have hr₂₀ : r₂ ≤ r₀ := by dsimp only [r₂, r₀]; linarith
    have hr₂₃ : r₂ < r₃ := hr₂₀.trans_lt hr₀₃
    have hre_dist : ∀ w : ℂ, |w.re - 7 / 4| ≤ ‖w - c‖ := fun w ↦ by
      simpa [c, sub_re] using Complex.abs_re_le_norm (w - c)
    have him_dist : ∀ w : ℂ, |w.im - s.im| ≤ ‖w - c‖ := fun w ↦ by
      simpa [c, sub_im] using Complex.abs_im_le_norm (w - c)
    have hsub_ann : {w : ℂ | r₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r₃} ⊆
        {w : ℂ | σ' ≤ w.re ∧ 2 ≤ w.im} := fun w hw ↦
      ⟨by have := (abs_le.mp ((hre_dist w).trans hw.2)).1; dsimp only [r₃] at this; linarith,
       by linarith [(abs_le.mp ((him_dist w).trans hw.2)).1]⟩
    have hsub_U : {w : ℂ | r₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r₃} ⊆
        {w : ℂ | 1 / 2 < w.re ∧ 0 < w.im} := fun w hw ↦
      ⟨hσ'_gt.trans_le (hsub_ann hw).1, by linarith [(hsub_ann hw).2]⟩
    have hM₁ : ∀ w ∈ sphere c r₁, ‖hRH.logZeta w‖ ≤ 2 := fun w hw ↦ by
      have hwn : ‖w - c‖ = r₁ := by simpa [mem_sphere, dist_eq_norm] using hw
      have h1 := (abs_le.mp ((hre_dist w).trans hwn.le)).1
      dsimp only [r₁] at h1
      exact norm_logZeta_le_two_of_three_halves_le hRH (by linarith)
        (hsub_U ⟨hwn.ge, hwn.le.trans (hr₁₂.trans hr₂₃).le⟩).2
    have hM₃ : ∀ w ∈ sphere c r₃, ‖hRH.logZeta w‖ ≤ K * Real.log s.im := fun w hw ↦ by
      have hwn : ‖w - c‖ = r₃ := by simpa [mem_sphere, dist_eq_norm] using hw
      have hw_ann := hsub_ann ⟨(hr₁₂.trans hr₂₃).le.trans hwn.ge, hwn.le⟩
      have hw_im_le : w.im ≤ s.im ^ 2 := by nlinarith [(abs_le.mp ((him_dist w).trans hwn.le)).2]
      calc ‖hRH.logZeta w‖
          ≤ C' * Real.log w.im := hBC w hw_ann.1 hw_ann.2
        _ ≤ C' * Real.log (s.im ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hw_ann.2]) hw_im_le) hC'.le
        _ = (2 * C') * Real.log s.im := by rw [Real.log_pow]; push_cast; ring
        _ ≤ K * Real.log s.im := by gcongr; exact le_max_left _ _
    have hs_sphere : s ∈ sphere c r₂ := by
      rw [mem_sphere, dist_eq_norm, show s - c = ((s.re - 7 / 4 : ℝ) : ℂ) by
        apply Complex.ext <;> simp [c], Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      dsimp only [r₂]; ring
    have h3c := Complex.norm_le_interp_of_annulus hr₁_pos hr₁₂ hr₂₃
      (hRH.differentiableOn_logZeta.mono fun w hw ↦ hsub_U ⟨hw.1.le, hw.2.le⟩)
      (hRH.differentiableOn_logZeta.mono hsub_U).continuousOn hM₁ hM₃ hs_sphere
    set θ : ℝ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
    have hθ_le : θ ≤ α := div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos (hr₁_pos.trans hr₁₂) hr₁_pos)
        (div_le_div_of_nonneg_right hr₂₀ hr₁_pos.le)) hlog_r₃.le
    have hratio_ge1 : (1 : ℝ) ≤ (K * Real.log s.im) / 2 := (one_le_div zero_lt_two).mpr h2_le_Klog
    have hrew : ∀ t : ℝ, (2 : ℝ) ^ (1 - t) * (K * Real.log s.im) ^ t =
        2 * ((K * Real.log s.im) / 2) ^ t := fun t ↦ by
      rw [Real.div_rpow (by linarith) zero_le_two, Real.rpow_sub zero_lt_two, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos zero_lt_two t).ne']
    calc ‖hRH.logZeta s‖
        ≤ (2 : ℝ) ^ (1 - θ) * (K * Real.log s.im) ^ θ := h3c
      _ = 2 * ((K * Real.log s.im) / 2) ^ θ := hrew θ
      _ ≤ 2 * ((K * Real.log s.im) / 2) ^ α := by gcongr
      _ = (2 : ℝ) ^ (1 - α) * (K * Real.log s.im) ^ α := (hrew α).symm
      _ = C * (Real.log s.im) ^ α := hCK_eq

/-- Under `RiemannHypothesis`, for every `σ₀ > 1 / 2` there exist `α ∈ (0, 1)` and `C > 0` such
that `‖hRH.logZeta s‖ ≤ C * (Real.log s.im) ^ α` for all `s` with `σ₀ ≤ s.re` and `4 ≤ s.im`. -/
theorem RiemannHypothesis.exists_norm_logZeta_le_log_rpow (hRH : RiemannHypothesis) {σ₀ : ℝ}
    (hσ₀ : 1 / 2 < σ₀) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C > 0, ∀ s : ℂ, σ₀ ≤ s.re → 4 ≤ s.im →
      ‖hRH.logZeta s‖ ≤ C * (Real.log s.im) ^ α := by
  obtain ⟨α, hα0, hα1, C, hC, hbd⟩ := exists_norm_logZeta_le_log_rpow_of_seven_halves hRH hσ₀
  exact ⟨α, hα0, hα1, C, hC, fun s hre him ↦ hbd s hre (by linarith)⟩

/-- Under `RiemannHypothesis`, for every `n : ℕ` and every `σ₀ > 1 / 2`, there exist `α ∈ (0, 1)`
and `C > 0` such that `‖iteratedDeriv n hRH.logZeta s‖ ≤ C * (Real.log s.im) ^ α` for all `s` with
`σ₀ ≤ s.re` and `4 ≤ s.im`. -/
theorem RiemannHypothesis.exists_norm_iteratedDeriv_logZeta_le_log_rpow (hRH : RiemannHypothesis)
    (n : ℕ) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C > 0, ∀ s : ℂ, σ₀ ≤ s.re → 4 ≤ s.im →
      ‖iteratedDeriv n hRH.logZeta s‖ ≤ C * (Real.log s.im) ^ α := by
  set σ₁ : ℝ := (1 / 2 + σ₀) / 2
  have hσ₁ : 1 / 2 < σ₁ := by dsimp only [σ₁]; linarith
  obtain ⟨α, hα0, hα1, C₁, hC₁, hbd⟩ := exists_norm_logZeta_le_log_rpow_of_seven_halves hRH hσ₁
  set ρ : ℝ := min ((σ₀ - 1 / 2) / 4) (1 / 4)
  have hρ_pos : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρ_re : ρ ≤ (σ₀ - 1 / 2) / 4 := min_le_left _ _
  have hρ_im : ρ ≤ 1 / 4 := min_le_right _ _
  set C : ℝ := (n.factorial : ℝ) * (C₁ * (2 : ℝ) ^ α) / ρ ^ n
  refine ⟨α, hα0, hα1, C, by positivity, fun s hre him ↦ ?_⟩
  have hcb_sub : closedBall s ρ ⊆ {z : ℂ | σ₁ ≤ z.re ∧ 7 / 2 ≤ z.im} := fun z hz ↦ by
    have hzn : ‖z - s‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hre_abs : |z.re - s.re| ≤ ρ := by
      simpa [sub_re] using (Complex.abs_re_le_norm (z - s)).trans hzn
    have him_abs : |z.im - s.im| ≤ ρ := by
      simpa [sub_im] using (Complex.abs_im_le_norm (z - s)).trans hzn
    exact ⟨by dsimp only [σ₁]; linarith [(abs_le.mp hre_abs).1],
      by linarith [(abs_le.mp him_abs).1]⟩
  have hdiff_cl : DiffContOnCl ℂ hRH.logZeta (ball s ρ) :=
    (hRH.differentiableOn_logZeta.mono fun z hz ↦
      ⟨hσ₁.trans_le (hcb_sub hz).1, by linarith [(hcb_sub hz).2]⟩).diffContOnCl_ball subset_rfl
  have hsphere : ∀ z ∈ sphere s ρ,
      ‖hRH.logZeta z‖ ≤ (C₁ * (2 : ℝ) ^ α) * (Real.log s.im) ^ α := fun z hz ↦ by
    have hcb := hcb_sub (sphere_subset_closedBall hz)
    have hzn : ‖z - s‖ ≤ ρ := le_of_eq (by simpa [mem_sphere, dist_eq_norm] using hz)
    have him_abs : |z.im - s.im| ≤ ρ := by
      simpa [sub_im] using (Complex.abs_im_le_norm (z - s)).trans hzn
    calc ‖hRH.logZeta z‖
        ≤ C₁ * (Real.log z.im) ^ α := hbd z hcb.1 hcb.2
      _ ≤ C₁ * (Real.log (s.im ^ 2)) ^ α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Real.log_nonneg (by linarith [hcb.2]))
            (Real.log_le_log (by linarith [hcb.2]) (by nlinarith [(abs_le.mp him_abs).2]))
            hα0.le) hC₁.le
      _ = (C₁ * (2 : ℝ) ^ α) * (Real.log s.im) ^ α := by
          rw [Real.log_pow, Nat.cast_ofNat, Real.mul_rpow zero_le_two
            (Real.log_pos (by linarith)).le]; ring
  calc ‖iteratedDeriv n hRH.logZeta s‖
      ≤ (n.factorial : ℝ) * ((C₁ * (2 : ℝ) ^ α) * (Real.log s.im) ^ α) / ρ ^ n :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ_pos hdiff_cl hsphere
    _ = C * (Real.log s.im) ^ α := by dsimp only [C]; ring

/-- Under `RiemannHypothesis`, for every `σ₀ > 1 / 2`, there exist `α ∈ (0, 1)` and `C > 0` such
that `‖logDeriv riemannZeta s‖ ≤ C * (Real.log s.im) ^ α` for all `s` with `σ₀ ≤ s.re` and
`4 ≤ s.im`. -/
theorem RiemannHypothesis.exists_norm_logDeriv_riemannZeta_le_log_rpow (hRH : RiemannHypothesis)
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C > 0, ∀ s : ℂ, σ₀ ≤ s.re → 4 ≤ s.im →
      ‖logDeriv riemannZeta s‖ ≤ C * (Real.log s.im) ^ α := by
  obtain ⟨α, hα0, hα1, C, hC, hbd⟩ := hRH.exists_norm_iteratedDeriv_logZeta_le_log_rpow 1 hσ₀
  refine ⟨α, hα0, hα1, C, hC, fun s hre him ↦ ?_⟩
  have heq : iteratedDeriv 1 hRH.logZeta s = logDeriv riemannZeta s := by
    rw [iteratedDeriv_one, hRH.deriv_logZeta (by linarith) (by linarith)]
  simpa only [heq] using hbd s hre him

/-- Under `RiemannHypothesis`, for every `σ₀ > 1 / 2`, there exist `α ∈ (0, 1)` and `C > 0` such
that `‖deriv (logDeriv riemannZeta) s‖ ≤ C * (Real.log s.im) ^ α` for all `s` with `σ₀ ≤ s.re`
and `4 ≤ s.im`. -/
theorem RiemannHypothesis.exists_norm_deriv_logDeriv_riemannZeta_le_log_rpow
    (hRH : RiemannHypothesis) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C > 0, ∀ s : ℂ, σ₀ ≤ s.re → 4 ≤ s.im →
      ‖deriv (logDeriv riemannZeta) s‖ ≤ C * (Real.log s.im) ^ α := by
  obtain ⟨α, hα0, hα1, C, hC, hbd⟩ := hRH.exists_norm_iteratedDeriv_logZeta_le_log_rpow 2 hσ₀
  refine ⟨α, hα0, hα1, C, hC, fun s hre him ↦ ?_⟩
  have hev : deriv hRH.logZeta =ᶠ[𝓝 s] logDeriv riemannZeta :=
    eventuallyEq_of_mem ((isOpen_re_gt_inter_im_gt (1 / 2)).mem_nhds ⟨by linarith, by linarith⟩)
      fun z hz ↦ hRH.deriv_logZeta hz.1 hz.2
  have heq : iteratedDeriv 2 hRH.logZeta s = deriv (logDeriv riemannZeta) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  simpa only [heq] using hbd s hre him

/-! ### 4. The Lindelöf Hypothesis and Vertical-Strip Bounds from `RiemannHypothesis` -/

/-- Under `RiemannHypothesis`, for every `σ₀ > 1 / 2` and `ε > 0`, there exists `C > 0` such that
`‖riemannZeta s‖ ≤ C * |s.im| ^ ε` for all `s` with `σ₀ ≤ s.re` and `2 ≤ |s.im|`. -/
theorem RiemannHypothesis.exists_norm_riemannZeta_le_of_half_lt_re (hRH : RiemannHypothesis)
    {σ₀ ε : ℝ} (hσ₀ : 1 / 2 < σ₀) (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℂ, σ₀ ≤ s.re → 2 ≤ |s.im| → ‖riemannZeta s‖ ≤ C * |s.im| ^ ε := by
  obtain ⟨α, hα0, hα1, C₁, hC₁, hlog_bd⟩ := hRH.exists_norm_logZeta_le_log_rpow hσ₀
  set U₀ : ℝ := (C₁ / ε) ^ (1 / (1 - α))
  have hU₀_pos : 0 < U₀ := Real.rpow_pos_of_pos (div_pos hC₁ hε) _
  set K : ℝ := C₁ * U₀ ^ α
  have hsublin : ∀ u : ℝ, 0 ≤ u → C₁ * u ^ α ≤ ε * u + K := fun u hu ↦ by
    rcases le_or_gt u U₀ with hle | hgt
    · have h1 : C₁ * u ^ α ≤ K :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu hle hα0.le) hC₁.le
      linarith [mul_nonneg hε.le hu]
    · have h1 : C₁ / ε ≤ u ^ (1 - α) := by
        have hU : U₀ ^ (1 - α) = C₁ / ε := by
          dsimp only [U₀]
          rw [← Real.rpow_mul (div_pos hC₁ hε).le, one_div_mul_cancel (by linarith), Real.rpow_one]
        rw [← hU]
        exact Real.rpow_le_rpow hU₀_pos.le hgt.le (by linarith)
      have h2 : C₁ * u ^ α ≤ ε * u := by
        have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg hε.le (Real.rpow_nonneg hu α))
        have hlhs : ε * u ^ α * (C₁ / ε) = C₁ * u ^ α := by field_simp [hε.ne']
        have hrhs : ε * u ^ α * u ^ (1 - α) = ε * u := by
          rw [mul_assoc, ← Real.rpow_add (hU₀_pos.trans hgt), add_sub_cancel, Real.rpow_one]
        rwa [hlhs, hrhs] at hmul
      linarith [show 0 ≤ K by positivity]
  set C : ℝ := max (Real.exp K) 24
  have hpos_im : ∀ s : ℂ, σ₀ ≤ s.re → 2 ≤ s.im → ‖riemannZeta s‖ ≤ C * s.im ^ ε := by
    intro s hre him
    by_cases h4 : 4 ≤ s.im
    · rw [← hRH.exp_logZeta (by linarith) (by linarith), Complex.norm_exp]
      calc Real.exp (hRH.logZeta s).re
          ≤ Real.exp (C₁ * (Real.log s.im) ^ α) :=
            Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hlog_bd s hre h4))
        _ ≤ Real.exp (ε * Real.log s.im + K) :=
            Real.exp_le_exp.mpr (hsublin _ (Real.log_nonneg (by linarith)))
        _ = Real.exp K * s.im ^ ε := by
            rw [Real.exp_add, mul_comm, Real.rpow_def_of_pos (by linarith), mul_comm ε]
        _ ≤ C * s.im ^ ε := by gcongr; exact le_max_left _ _
    · push Not at h4
      have hbd24 : ‖riemannZeta s‖ ≤ 24 := by
        by_cases hs2 : 2 ≤ s.re
        · refine (RiemannZeta.norm_riemannZeta_le_one_add_inv (by linarith)).trans ?_
          have : 1 / (s.re - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
        · push Not at hs2
          have h1 := RiemannZeta.norm_riemannZeta_le_of_half_le_re (s := s) (by linarith)
            (by rw [abs_of_nonneg (by linarith)]; linarith)
          rw [abs_of_nonneg (by linarith)] at h1; linarith
      calc ‖riemannZeta s‖ ≤ 24 := hbd24
        _ ≤ C * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ C * s.im ^ ε :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow (by linarith) hε.le) (by positivity)
  refine ⟨C, by positivity, fun s hre him ↦ ?_⟩
  rcases le_total 0 s.im with hnn | hnp
  · rw [abs_of_nonneg hnn] at him ⊢; exact hpos_im s hre him
  · rw [abs_of_nonpos hnp] at him ⊢
    rw [show ‖riemannZeta s‖ = ‖riemannZeta (conj s)‖ by rw [riemannZeta_conj, Complex.norm_conj]]
    exact hpos_im (conj s) (by simpa using hre) (by simpa using him)

private lemma norm_cpow_ofReal_eq {w : ℂ} (hw : w ≠ 0) (p : ℝ) :
    ‖w ^ (p : ℂ)‖ = ‖w‖ ^ p := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]
  simp [Complex.mul_re, Complex.log_re, mul_comm]

private lemma add_two_bounds_of_re_mem {w : ℂ} (hlo : 1 / 4 ≤ w.re) (hhi : w.re ≤ 3 / 4) :
    w + 2 ∈ Complex.slitPlane ∧ w + 2 ≠ 0 ∧ (1 : ℝ) ≤ ‖w + 2‖ ∧
      (1 + |w.im|) / 2 ≤ ‖w + 2‖ ∧ ‖w + 2‖ ≤ 3 * (1 + |w.im|) ∧ ‖w - 1‖ ≤ 1 + |w.im| := by
  have hre_pos : 0 < (w + 2).re := by simp; linarith
  have hne : w + 2 ≠ 0 := fun h ↦ by rw [h, zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  have hge1 : (1 : ℝ) ≤ ‖w + 2‖ := (by simp; linarith : (1 : ℝ) ≤ (w + 2).re).trans
    (Complex.re_le_norm _)
  have him_le : |w.im| ≤ ‖w + 2‖ := by simpa using Complex.abs_im_le_norm (w + 2)
  have hnorm_le : ‖w + 2‖ ≤ 3 * (1 + |w.im|) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (w + 2)
    simp only [add_re, re_ofNat, add_im, im_ofNat, add_zero] at h1
    rw [abs_of_pos (by linarith)] at h1
    nlinarith [abs_nonneg w.im]
  have hsub1 : ‖w - 1‖ ≤ 1 + |w.im| := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (w - 1)
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h1
    rw [abs_of_nonpos (by linarith)] at h1
    linarith
  exact ⟨Or.inl hre_pos, hne, hge1, by linarith, hnorm_le, hsub1⟩

private lemma riemannZeta₁_eq_sub_one_mul_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) :
    riemannZeta₁ w = (w - 1) * riemannZeta w := by
  have hw1 : w ≠ 1 := fun h0 ↦ hw (by simp [h0])
  rw [riemannZeta_eq_inv_sub_mul hw1]
  field_simp [sub_ne_zero.mpr hw1]

private lemma riemannZeta₁_div_cpow_isBigO_exp {a b p : ℝ} (ha : 1 / 4 ≤ a) (hb : b ≤ 3 / 4)
    (hp : 0 < p) :
    ∃ A B : ℝ,
      (fun z : ℂ ↦ riemannZeta₁ z / (z + 2) ^ (p : ℂ))
        =O[Bornology.cobounded ℂ ⊓ 𝓟 (re ⁻¹' Ioo a b)] (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
  obtain ⟨Cs, As, hCs, hAs, hstrip⟩ :=
    RiemannZeta.exists_norm_riemannZeta_le_on_strip (1 / 4) (3 / 4)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.reProdIm isCompact_Icc :
    IsCompact (Icc (1 / 4 : ℝ) (3 / 4) ×ℂ Icc (-2 : ℝ) 2)).exists_bound_of_continuousOn
      differentiable_riemannZeta₁.continuous.continuousOn
  set M₁ : ℝ := max 1 M₀
  refine ⟨1, As + 1, Asymptotics.IsBigO.of_bound (M₁ + Cs * 2 ^ (As + 1)) ?_⟩
  rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with w hwn hw_mem
  have hlo : (1 / 4 : ℝ) ≤ w.re := ha.trans hw_mem.1.le
  have hhi : w.re ≤ 3 / 4 := hw_mem.2.le.trans hb
  have hbnd := add_two_bounds_of_re_mem hlo hhi
  have hden_ge1 : (1 : ℝ) ≤ ‖(w + 2) ^ (p : ℂ)‖ := by
    rw [norm_cpow_ofReal_eq hbnd.2.1]; exact Real.one_le_rpow hbnd.2.2.1 hp.le
  have hzeta1_le : ‖riemannZeta₁ w‖ ≤ M₁ + Cs * (1 + |w.im|) ^ (As + 1) := by
    by_cases him1 : |w.im| ≤ 1
    · have : 0 ≤ Cs * (1 + |w.im|) ^ (As + 1) := by positivity
      linarith [hM₀ w ⟨⟨hlo, hhi⟩, by have := abs_le.mp him1; constructor <;> linarith⟩,
        le_max_right (1 : ℝ) M₀]
    · push Not at him1
      rw [riemannZeta₁_eq_sub_one_mul_of_im_ne_zero (abs_pos.mp (by linarith)), norm_mul]
      calc ‖w - 1‖ * ‖riemannZeta w‖
          ≤ (1 + |w.im|) * (Cs * (1 + |w.im|) ^ As) :=
            mul_le_mul hbnd.2.2.2.2.2 (hstrip w hlo hhi him1.le) (norm_nonneg _) (by positivity)
        _ = Cs * (1 + |w.im|) ^ (As + 1) := by
            rw [Real.rpow_add (by positivity), Real.rpow_one]; ring
        _ ≤ M₁ + Cs * (1 + |w.im|) ^ (As + 1) := by linarith [le_max_left (1 : ℝ) M₀]
  have hpow_exp : (1 + |w.im|) ^ (As + 1) ≤
      2 ^ (As + 1) * Real.exp ((As + 1) * ‖w‖ ^ (1 : ℝ)) := by
    have h2 : ‖w‖ ^ (As + 1) ≤ Real.exp ((As + 1) * ‖w‖) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < ‖w‖)]
      exact Real.exp_le_exp.mpr (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left
          ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)) (by linarith))
    calc (1 + |w.im|) ^ (As + 1)
        ≤ (2 * ‖w‖) ^ (As + 1) := Real.rpow_le_rpow (by positivity)
          (by linarith [Complex.abs_im_le_norm w]) (by linarith)
      _ = 2 ^ (As + 1) * ‖w‖ ^ (As + 1) := Real.mul_rpow zero_le_two (by linarith)
      _ ≤ 2 ^ (As + 1) * Real.exp ((As + 1) * ‖w‖ ^ (1 : ℝ)) := by rw [Real.rpow_one]; gcongr
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_div]
  calc ‖riemannZeta₁ w‖ / ‖(w + 2) ^ (p : ℂ)‖
      ≤ ‖riemannZeta₁ w‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden_ge1
    _ = ‖riemannZeta₁ w‖ := div_one _
    _ ≤ M₁ + Cs * (1 + |w.im|) ^ (As + 1) := hzeta1_le
    _ ≤ M₁ * Real.exp ((As + 1) * ‖w‖ ^ (1 : ℝ)) +
          Cs * (2 ^ (As + 1) * Real.exp ((As + 1) * ‖w‖ ^ (1 : ℝ))) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    _ = (M₁ + Cs * 2 ^ (As + 1)) * Real.exp ((As + 1) * ‖w‖ ^ (1 : ℝ)) := by ring

private lemma riemannZeta_functional_eq_bound {w : ℂ} {B Cχ : ℝ}
    (hlo : 1 / 2 ≤ (1 - w).re) (hhi : (1 - w).re ≤ B) (him : 2 ≤ |w.im|)
    (hχ : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ B →
      ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos (π * s / 2)‖ ≤
        Cχ * (1 + |s.im|) ^ (s.re - 1 / 2)) :
    ‖riemannZeta w‖ ≤ Cχ * (1 + |w.im|) ^ (1 / 2 - w.re) * ‖riemannZeta (1 - w)‖ := by
  set v : ℂ := 1 - w
  have hv_not_neg : ∀ n : ℕ, v ≠ -n := fun n h0 ↦ by
    have := congrArg Complex.re h0; simp only [neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hv_ne1 : v ≠ 1 := fun h0 ↦ by
    have := congrArg Complex.im h0
    simp only [v, sub_im, one_im, zero_sub, neg_eq_zero] at this
    rw [this, abs_zero] at him; linarith
  have hfe := riemannZeta_one_sub hv_not_neg hv_ne1
  rw [show 1 - v = w by simp [v]] at hfe
  have hχ_bd := hχ v hlo hhi
  rw [show |v.im| = |w.im| by simp [v], show v.re - 1 / 2 = 1 / 2 - w.re by simp [v]; ring] at hχ_bd
  rw [hfe, norm_mul]
  exact mul_le_mul_of_nonneg_right hχ_bd (norm_nonneg _)

private lemma diffContOnCl_riemannZeta₁_div_cpow {a b p : ℝ} (ha : 1 / 4 ≤ a) (hb : b ≤ 3 / 4) :
    DiffContOnCl ℂ (fun z : ℂ ↦ riemannZeta₁ z / (z + 2) ^ (p : ℂ)) (re ⁻¹' Ioo a b) := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ riemannZeta₁ z / (z + 2) ^ (p : ℂ))
      (re ⁻¹' Icc a b) := fun w hw ↦ by
    have hbnd := add_two_bounds_of_re_mem (ha.trans hw.1) (hw.2.trans hb)
    have hden_ne : (w + 2) ^ (p : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hbnd.2.1]; exact Complex.exp_ne_zero _
    exact ((differentiable_riemannZeta₁ w).div
      ((differentiableAt_id.add_const 2).cpow_const hbnd.1) hden_ne).differentiableWithinAt
  exact ⟨hdiff.mono (preimage_mono Ioo_subset_Icc_self),
    hdiff.continuousOn.mono
      (closure_minimal (preimage_mono Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re))⟩

private lemma norm_riemannZeta₁_div_cpow_le_of_mul_rpow {w : ℂ} {p B : ℝ}
    (hlo : 1 / 4 ≤ w.re) (hhi : w.re ≤ 3 / 4) (hp : 0 < p) (hB : 0 ≤ B)
    (hbd : ‖riemannZeta₁ w‖ ≤ B * (1 + |w.im|) ^ p) :
    ‖riemannZeta₁ w / (w + 2) ^ (p : ℂ)‖ ≤ B * 2 ^ p := by
  have hbnd := add_two_bounds_of_re_mem hlo hhi
  have hden_ge : ((1 + |w.im|) / 2) ^ p ≤ ‖(w + 2) ^ (p : ℂ)‖ := by
    rw [norm_cpow_ofReal_eq hbnd.2.1]
    exact Real.rpow_le_rpow (by positivity) hbnd.2.2.2.1 hp.le
  rw [norm_div]
  calc ‖riemannZeta₁ w‖ / ‖(w + 2) ^ (p : ℂ)‖
      ≤ (B * (1 + |w.im|) ^ p) / ((1 + |w.im|) / 2) ^ p :=
        div_le_div₀ (by positivity) hbd (by positivity) hden_ge
    _ = B * 2 ^ p := by
        rw [Real.div_rpow (by positivity) zero_le_two]
        field_simp [(Real.rpow_pos_of_pos (by positivity) p).ne']

/-- Under `RiemannHypothesis`, for every `ε > 0`, there exists `C > 0` such that
`‖riemannZeta s‖ ≤ C * |s.im| ^ ε` for all `s` with `1 / 2 ≤ s.re` and `2 ≤ |s.im|`. -/
theorem RiemannHypothesis.exists_norm_riemannZeta_le_of_half_le_re (hRH : RiemannHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ |s.im| → ‖riemannZeta s‖ ≤ C * |s.im| ^ ε := by
  set δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_qtr : δ ≤ 1 / 4 := min_le_right _ _
  set a : ℝ := 1 / 2 - δ
  set b : ℝ := 1 / 2 + δ
  have hab : a < b := by dsimp only [a, b]; linarith
  have ha_ge : (1 / 4 : ℝ) ≤ a := by dsimp only [a]; linarith
  have hb_le : b ≤ 3 / 4 := by dsimp only [b]; linarith
  obtain ⟨CR, hCR, hRight⟩ := hRH.exists_norm_riemannZeta_le_of_half_lt_re
    (σ₀ := b) (by dsimp only [b]; linarith) (half_pos hε)
  obtain ⟨Cχ, hCχ, hχ⟩ := RiemannZeta.exists_norm_chi_factor_le (B := 1) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.reProdIm isCompact_Icc :
    IsCompact (Icc (1 / 4 : ℝ) (3 / 4) ×ℂ Icc (-2 : ℝ) 2)).exists_bound_of_continuousOn
      differentiable_riemannZeta₁.continuous.continuousOn
  set M₁ : ℝ := max 1 M₀
  set p : ℝ := 1 + δ + ε / 2
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  set g : ℂ → ℂ := fun z ↦ riemannZeta₁ z / (z + 2) ^ (p : ℂ)
  set K : ℝ := max M₁ (max (CR * 2 ^ p) (Cχ * CR * 2 ^ p))
  have hK_pos : 0 < K := by positivity
  have h_small : ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 3 / 4 → |w.im| ≤ 2 → ‖g w‖ ≤ K :=
    fun w hlo hhi him2 ↦ by
      have hbnd := add_two_bounds_of_re_mem hlo hhi
      have hden_ge1 : (1 : ℝ) ≤ ‖(w + 2) ^ (p : ℂ)‖ := by
        rw [norm_cpow_ofReal_eq hbnd.2.1]; exact Real.one_le_rpow hbnd.2.2.1 hp_pos.le
      dsimp only [g]; rw [norm_div]
      calc ‖riemannZeta₁ w‖ / ‖(w + 2) ^ (p : ℂ)‖
          ≤ ‖riemannZeta₁ w‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden_ge1
        _ = ‖riemannZeta₁ w‖ := div_one _
        _ ≤ M₀ := hM₀ w ⟨⟨hlo, hhi⟩, abs_le.mp him2⟩
        _ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have h_right : ∀ w : ℂ, w.re = b → ‖g w‖ ≤ K := fun w hw ↦ by
    have hlo : (1 / 4 : ℝ) ≤ w.re := by rw [hw]; linarith
    have hhi : w.re ≤ 3 / 4 := by rw [hw]; linarith
    by_cases him2 : |w.im| ≤ 2
    · exact h_small w hlo hhi him2
    · push Not at him2
      have hz1 := riemannZeta₁_eq_sub_one_mul_of_im_ne_zero (abs_pos.mp (by linarith))
      have h1 : ‖riemannZeta w‖ ≤ CR * (1 + |w.im|) ^ (ε / 2) :=
        (hRight w hw.ge him2.le).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by positivity)) hCR.le)
      have hbd : ‖riemannZeta₁ w‖ ≤ CR * (1 + |w.im|) ^ p := by
        rw [hz1, norm_mul]
        calc ‖w - 1‖ * ‖riemannZeta w‖
            ≤ (1 + |w.im|) * (CR * (1 + |w.im|) ^ (ε / 2)) :=
              mul_le_mul (add_two_bounds_of_re_mem hlo hhi).2.2.2.2.2 h1 (norm_nonneg _)
                (by positivity)
          _ = CR * (1 + |w.im|) ^ (1 + ε / 2) := by
              rw [Real.rpow_add (by positivity), Real.rpow_one]; ring
          _ ≤ CR * (1 + |w.im|) ^ p :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w.im])
                  (by dsimp only [p]; linarith)) hCR.le
      exact (norm_riemannZeta₁_div_cpow_le_of_mul_rpow hlo hhi hp_pos hCR.le hbd).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  have h_left : ∀ w : ℂ, w.re = a → ‖g w‖ ≤ K := fun w hw ↦ by
    have hlo : (1 / 4 : ℝ) ≤ w.re := by rw [hw]; linarith
    have hhi : w.re ≤ 3 / 4 := by rw [hw]; linarith
    by_cases him2 : |w.im| ≤ 2
    · exact h_small w hlo hhi him2
    · push Not at him2
      have hz1 := riemannZeta₁_eq_sub_one_mul_of_im_ne_zero (abs_pos.mp (by linarith))
      have h1w_re : (1 - w).re = b := by simp [hw, a, b]; ring
      have hfe := riemannZeta_functional_eq_bound (by rw [h1w_re]; dsimp only [b]; linarith)
        (by rw [h1w_re]; linarith) him2.le hχ
      rw [hw, show 1 / 2 - a = δ by dsimp only [a]; ring] at hfe
      have hζ_v : ‖riemannZeta (1 - w)‖ ≤ CR * (1 + |w.im|) ^ (ε / 2) := by
        have hv_im : |(1 - w).im| = |w.im| := by simp
        refine (hRight (1 - w) h1w_re.ge (by rw [hv_im]; exact him2.le)).trans ?_
        rw [hv_im]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by positivity)) hCR.le
      have hbd : ‖riemannZeta₁ w‖ ≤ (Cχ * CR) * (1 + |w.im|) ^ p := by
        rw [hz1, norm_mul]
        calc ‖w - 1‖ * ‖riemannZeta w‖
            ≤ (1 + |w.im|) * (Cχ * (1 + |w.im|) ^ δ * (CR * (1 + |w.im|) ^ (ε / 2))) :=
              mul_le_mul (add_two_bounds_of_re_mem hlo hhi).2.2.2.2.2
                (hfe.trans (mul_le_mul_of_nonneg_left hζ_v (by positivity)))
                (norm_nonneg _) (by positivity)
          _ = (Cχ * CR) * (1 + |w.im|) ^ p := by
              have hexp : (1 + |w.im|) ^ p =
                  (1 + |w.im|) * (1 + |w.im|) ^ δ * (1 + |w.im|) ^ (ε / 2) := by
                dsimp only [p]
                rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity), Real.rpow_one]
              rw [hexp]; ring
      exact (norm_riemannZeta₁_div_cpow_le_of_mul_rpow hlo hhi hp_pos (by positivity) hbd).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨max (K * 6 ^ p) CR, by positivity, fun s hre him ↦ ?_⟩
  by_cases hsb : b ≤ s.re
  · calc ‖riemannZeta s‖
        ≤ CR * |s.im| ^ (ε / 2) := hRight s hsb him
      _ ≤ CR * |s.im| ^ ε :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hCR.le
      _ ≤ max (K * 6 ^ p) CR * |s.im| ^ ε := by gcongr; exact le_max_right _ _
  · push Not at hsb
    have hs_strip : s.re ∈ Icc a b := ⟨by dsimp only [a]; linarith, hsb.le⟩
    have hg_le := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow hab
      (diffContOnCl_riemannZeta₁_div_cpow ha_ge hb_le)
      (riemannZeta₁_div_cpow_isBigO_exp ha_ge hb_le hp_pos) h_left h_right hs_strip
    have hz1 := riemannZeta₁_eq_sub_one_mul_of_im_ne_zero (abs_pos.mp (by linarith))
    have hbnd := add_two_bounds_of_re_mem (ha_ge.trans hs_strip.1) (hs_strip.2.trans hb_le)
    have hz1_le : ‖riemannZeta₁ s‖ ≤ K * (6 * |s.im|) ^ p := by
      have hden_pos : 0 < ‖(s + 2) ^ (p : ℂ)‖ := by
        rw [norm_cpow_ofReal_eq hbnd.2.1]; exact Real.rpow_pos_of_pos (by linarith [hbnd.2.2.1]) p
      rw [norm_div, div_le_iff₀ hden_pos] at hg_le
      refine hg_le.trans (mul_le_mul_of_nonneg_left ?_ hK_pos.le)
      rw [norm_cpow_ofReal_eq hbnd.2.1]
      exact Real.rpow_le_rpow (norm_nonneg _) (hbnd.2.2.2.2.1.trans (by linarith)) hp_pos.le
    have hζ_le : ‖riemannZeta s‖ ≤ K * 6 ^ p * |s.im| ^ (p - 1) := by
      rw [hz1, norm_mul] at hz1_le
      have h1 := (mul_le_mul_of_nonneg_right (by simpa using Complex.abs_im_le_norm (s - 1))
        (norm_nonneg _)).trans hz1_le
      rw [Real.mul_rpow (by norm_num) (abs_nonneg _)] at h1
      rw [Real.rpow_sub (by linarith : 0 < |s.im|), Real.rpow_one, ← mul_div_assoc,
        le_div_iff₀ (by linarith)]
      linarith
    calc ‖riemannZeta s‖
        ≤ K * 6 ^ p * |s.im| ^ (p - 1) := hζ_le
      _ ≤ K * 6 ^ p * |s.im| ^ ε := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [p]; linarith))
          (by positivity)
      _ ≤ max (K * 6 ^ p) CR * |s.im| ^ ε := by gcongr; exact le_max_left _ _

/-- Under `RiemannHypothesis`, vertical-line Lindelöf growth `LindelofHypothesisOn σ` holds for
every abscissa `σ ≥ 1 / 2`. -/
theorem RiemannHypothesis.lindelofHypothesisOn_of_half_le (hRH : RiemannHypothesis) {σ : ℝ}
    (hσ : 1 / 2 ≤ σ) : LindelofHypothesisOn σ := by
  rw [lindelofHypothesisOn_iff_exists_bound]
  intro ε hε
  obtain ⟨C, hC, hbd⟩ := hRH.exists_norm_riemannZeta_le_of_half_le_re hε
  refine ⟨C, hC, 2, by norm_num, fun t ht ↦ ?_⟩
  simpa [abs_of_nonneg (by linarith : 0 ≤ t)] using
    hbd ((σ : ℂ) + (t : ℂ) * I) (by simpa using hσ)
      (by simp [abs_of_nonneg (by linarith : 0 ≤ t), ht])

/-- **The Riemann Hypothesis implies the Lindelöf Hypothesis.** -/
theorem RiemannHypothesis.lindelofHypothesis (hRH : RiemannHypothesis) : LindelofHypothesis :=
  lindelofHypothesisOn_half_iff.mp (hRH.lindelofHypothesisOn_of_half_le le_rfl)

/-- Under `RiemannHypothesis`, on every vertical strip `σ₀ ≤ s.re ≤ 1 / 2` (with `σ₀ ≤ 1 / 2`)
and every `ε > 0`, there exists `C > 0` such that
`‖riemannZeta s‖ ≤ C * |s.im| ^ (1 / 2 - s.re + ε)` for all `2 ≤ |s.im|`. -/
theorem RiemannHypothesis.exists_norm_riemannZeta_le_of_le_half (hRH : RiemannHypothesis)
    {σ₀ ε : ℝ} (hσ₀ : σ₀ ≤ 1 / 2) (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 1 / 2 → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ (1 / 2 - s.re + ε) := by
  obtain ⟨Cχ, hCχ, hχ⟩ := RiemannZeta.exists_norm_chi_factor_le (B := 1 - σ₀) (by linarith)
  obtain ⟨Cζ, hCζ, hζ⟩ := hRH.exists_norm_riemannZeta_le_of_half_le_re hε
  refine ⟨Cχ * 2 ^ (1 / 2 - σ₀) * Cζ, by positivity, fun s hlo hhi him ↦ ?_⟩
  have hfe := riemannZeta_functional_eq_bound (w := s)
    (by simp; linarith) (by simp; linarith) him hχ
  have hζ_bd : ‖riemannZeta (1 - s)‖ ≤ Cζ * |s.im| ^ ε := by
    simpa using hζ (1 - s) (by simp; linarith) (by simpa using him)
  have h1t : (1 + |s.im|) ^ (1 / 2 - s.re) ≤ 2 ^ (1 / 2 - σ₀) * |s.im| ^ (1 / 2 - s.re) :=
    (Real.rpow_le_rpow (y := 2 * |s.im|) (by positivity) (by linarith) (by linarith)).trans <| by
      rw [Real.mul_rpow zero_le_two (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
        (Real.rpow_nonneg (abs_nonneg _) _)
  calc ‖riemannZeta s‖
      ≤ Cχ * (1 + |s.im|) ^ (1 / 2 - s.re) * ‖riemannZeta (1 - s)‖ := hfe
    _ ≤ Cχ * (2 ^ (1 / 2 - σ₀) * |s.im| ^ (1 / 2 - s.re)) * (Cζ * |s.im| ^ ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1t hCχ.le) hζ_bd (norm_nonneg _) (by positivity)
    _ = Cχ * 2 ^ (1 / 2 - σ₀) * Cζ * (|s.im| ^ (1 / 2 - s.re) * |s.im| ^ ε) := by ring
    _ = Cχ * 2 ^ (1 / 2 - σ₀) * Cζ * |s.im| ^ (1 / 2 - s.re + ε) := by
        rw [← Real.rpow_add (by linarith : 0 < |s.im|)]
