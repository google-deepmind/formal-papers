module

public import PaperLib.Probability.Copula.Archimedean.Families
public import PaperLib.Probability.Copula.Archimedean.StrictLaplace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Frank Parametric Archimedean Copula Family

This module develops the Frank strict Laplace-type generator `frankGen θ` (`θ > 0`), its first
and second derivatives, strict Laplace generator verification, closed-form inverse
`strictLaplaceInv (frankGen θ)`, and the bundled Frank copula family `Copula.frank θ hθ`,
together with closed-form evaluation, symmetry, strict positive quadrant dependence relative to
`Copula.indep`, strict upper-bound separation from `Copula.frechetUpper`, strict parameter
monotonicity, and right-hand convergence to `Copula.indep` as `θ → 0⁺`.

## Main declarations

* `ProbabilityTheory.frankGen`, `ProbabilityTheory.frankGen_def`,
  `ProbabilityTheory.frankGen_apply`: the Frank Laplace generator
  `ψ_{Fr,θ}(s) = -(1 / θ) * log (1 - (1 - exp (-θ)) * exp (-s))`.
* `ProbabilityTheory.hasDerivAt_frankGen`, `ProbabilityTheory.deriv_frankGen`,
  `ProbabilityTheory.hasDerivAt_deriv_frankGen`, `ProbabilityTheory.deriv_deriv_frankGen`:
  first and second derivatives of `frankGen θ` on `[0, ∞)` and `(0, ∞)`.
* `ProbabilityTheory.isStrictLaplaceGenerator_frankGen`,
  `ProbabilityTheory.strictLaplaceInv_frankGen`: strict Laplace-type generator verification for
  `θ > 0` and closed-form inverse on `(0, 1]`.
* `ProbabilityTheory.Copula.frank`, `ProbabilityTheory.Copula.frank_def`,
  `ProbabilityTheory.Copula.frank_apply`, `ProbabilityTheory.Copula.swap_frank`: bundled Frank
  copulas on `unitInterval²`, closed-form evaluation on all of `[0, 1]²`, and symmetry.
* `ProbabilityTheory.Copula.indep_lt_frank`, `ProbabilityTheory.Copula.frank_lt_frechetUpper`,
  `ProbabilityTheory.Copula.frank_strictMono`,
  `ProbabilityTheory.Copula.tendsto_frank_nhdsGT_zero`: strict positive quadrant dependence,
  strict upper-bound separation, strict parameter monotonicity, and independence limit `θ → 0⁺`.

## References

* Zhaolei Cui, Yuebao Wang, *A Breiman's theorem for conditional dependent random vector and its
  applications to risk theory*, arXiv:2404.17404 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology

namespace ProbabilityTheory

/-! ### 1. Frank Generator, Derivatives, and Inverse -/

/-- The **Frank Laplace generator**
`ψ_{Fr,θ}(s) = -(1 / θ) * log (1 - (1 - exp (-θ)) * exp (-s))`. -/
def frankGen (θ s : ℝ) : ℝ :=
  -(1 / θ) * Real.log (1 - (1 - Real.exp (-θ)) * Real.exp (-s))

/-- Definitional unfolding of `frankGen`. -/
theorem frankGen_def (θ : ℝ) :
    frankGen θ = fun s ↦ -(1 / θ) * Real.log (1 - (1 - Real.exp (-θ)) * Real.exp (-s)) :=
  (rfl)

/-- Pointwise evaluation of `frankGen`. -/
@[simp, grind =] theorem frankGen_apply (θ s : ℝ) :
    frankGen θ s = -(1 / θ) * Real.log (1 - (1 - Real.exp (-θ)) * Real.exp (-s)) := (rfl)

private theorem frankGen_coeff_mem_Ioo {θ : ℝ} (hθ : 0 < θ) :
    1 - Real.exp (-θ) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ)), sub_lt_self 1 (Real.exp_pos _)⟩

private theorem frankGen_inner_pos {θ s : ℝ} (hθ : 0 < θ) (hs : 0 ≤ s) :
    0 < 1 - (1 - Real.exp (-θ)) * Real.exp (-s) := by
  have ha := frankGen_coeff_mem_Ioo hθ
  have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hle : (1 - Real.exp (-θ)) * Real.exp (-s) ≤ 1 - Real.exp (-θ) :=
    mul_le_of_le_one_right ha.1.le hexp_le
  linarith [ha.2]

private theorem frankGen_inner_lt_one {θ : ℝ} (hθ : 0 < θ) (s : ℝ) :
    1 - (1 - Real.exp (-θ)) * Real.exp (-s) < 1 :=
  sub_lt_self 1 (mul_pos (frankGen_coeff_mem_Ioo hθ).1 (Real.exp_pos _))

private theorem hasDerivAt_exp_neg (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
  convert (hasDerivAt_neg s).exp using 1
  ring

/-- First derivative of `frankGen θ` on `[0, ∞)` for `θ > 0`:
`ψ_{Fr,θ}'(s) = -(1 - exp (-θ)) * exp (-s) / (θ * (1 - (1 - exp (-θ)) * exp (-s)))`. -/
theorem hasDerivAt_frankGen {θ s : ℝ} (hθ : 0 < θ) (hs : 0 ≤ s) :
    HasDerivAt (frankGen θ)
      (-((1 - Real.exp (-θ)) * Real.exp (-s)) /
        (θ * (1 - (1 - Real.exp (-θ)) * Real.exp (-s)))) s := by
  have hinner_pos : 0 < 1 - (1 - Real.exp (-θ)) * Real.exp (-s) :=
    frankGen_inner_pos hθ hs
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 - (1 - Real.exp (-θ)) * Real.exp (-t))
      ((1 - Real.exp (-θ)) * Real.exp (-s)) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub
      ((hasDerivAt_exp_neg s).const_mul (1 - Real.exp (-θ))) using 1
    ring
  rw [frankGen_def]
  convert (hinner.log hinner_pos.ne').const_mul (-(1 / θ)) using 1
  field_simp [hθ.ne', hinner_pos.ne']

/-- Explicit `deriv` formula for `frankGen θ` on `[0, ∞)` (`θ > 0`). -/
theorem deriv_frankGen {θ s : ℝ} (hθ : 0 < θ) (hs : 0 ≤ s) :
    deriv (frankGen θ) s =
      -((1 - Real.exp (-θ)) * Real.exp (-s)) /
        (θ * (1 - (1 - Real.exp (-θ)) * Real.exp (-s))) :=
  (hasDerivAt_frankGen hθ hs).deriv

/-- Second derivative of `frankGen θ` on `(0, ∞)` for `θ > 0`:
`ψ_{Fr,θ}''(s) = (1 - exp (-θ)) * exp (-s) / (θ * (1 - (1 - exp (-θ)) * exp (-s))²)`. -/
theorem hasDerivAt_deriv_frankGen {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) :
    HasDerivAt (deriv (frankGen θ))
      ((1 - Real.exp (-θ)) * Real.exp (-s) /
        (θ * (1 - (1 - Real.exp (-θ)) * Real.exp (-s)) ^ 2)) s := by
  have hinner_pos : 0 < 1 - (1 - Real.exp (-θ)) * Real.exp (-s) :=
    frankGen_inner_pos hθ hs.le
  have hnum : HasDerivAt (fun t : ℝ ↦ -((1 - Real.exp (-θ)) * Real.exp (-t)))
      ((1 - Real.exp (-θ)) * Real.exp (-s)) s := by
    convert ((hasDerivAt_exp_neg s).const_mul (1 - Real.exp (-θ))).neg using 1
    ring
  have hden : HasDerivAt (fun t : ℝ ↦ θ * (1 - (1 - Real.exp (-θ)) * Real.exp (-t)))
      (θ * ((1 - Real.exp (-θ)) * Real.exp (-s))) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - (1 - Real.exp (-θ)) * Real.exp (-t))
        ((1 - Real.exp (-θ)) * Real.exp (-s)) s := by
      convert (hasDerivAt_const s (1 : ℝ)).sub
        ((hasDerivAt_exp_neg s).const_mul (1 - Real.exp (-θ))) using 1
      ring
    exact h1.const_mul θ
  have hden_ne : θ * (1 - (1 - Real.exp (-θ)) * Real.exp (-s)) ≠ 0 :=
    mul_ne_zero hθ.ne' hinner_pos.ne'
  have hq : HasDerivAt
      (fun t : ℝ ↦ -((1 - Real.exp (-θ)) * Real.exp (-t)) /
        (θ * (1 - (1 - Real.exp (-θ)) * Real.exp (-t))))
      ((1 - Real.exp (-θ)) * Real.exp (-s) /
        (θ * (1 - (1 - Real.exp (-θ)) * Real.exp (-s)) ^ 2)) s := by
    convert hnum.div hden hden_ne using 1
    field_simp [hθ.ne', hinner_pos.ne']
    ring
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact deriv_frankGen hθ (le_of_lt ht)

/-- Explicit second `deriv` formula for `frankGen θ` on `(0, ∞)` (`θ > 0`). -/
theorem deriv_deriv_frankGen {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) :
    deriv (deriv (frankGen θ)) s =
      (1 - Real.exp (-θ)) * Real.exp (-s) /
        (θ * (1 - (1 - Real.exp (-θ)) * Real.exp (-s)) ^ 2) :=
  (hasDerivAt_deriv_frankGen hθ hs).deriv

/-- For every `θ > 0`, `frankGen θ` is a strict Laplace-type generator on `[0, ∞)`. -/
theorem isStrictLaplaceGenerator_frankGen {θ : ℝ} (hθ : 0 < θ) :
    IsStrictLaplaceGenerator (frankGen θ) := by
  rw [isStrictLaplaceGenerator_iff]
  have hcont_inner : Continuous (fun s : ℝ ↦ 1 - (1 - Real.exp (-θ)) * Real.exp (-s)) :=
    continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
  have hcont : ContinuousOn (frankGen θ) (Set.Ici 0) := by
    rw [frankGen_def]
    refine continuousOn_const.mul (ContinuousOn.log hcont_inner.continuousOn fun s hs ↦ ?_)
    exact (frankGen_inner_pos hθ (mem_Ici.mp hs)).ne'
  refine ⟨?_, ?_, hcont, ?_, ?_⟩
  · simp [frankGen_apply, Real.log_exp, hθ.ne']
  · have hexp_lim : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hinner_lim :
        Tendsto (fun s : ℝ ↦ 1 - (1 - Real.exp (-θ)) * Real.exp (-s)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp_lim)
    have hlog_lim :
        Tendsto (fun s : ℝ ↦ Real.log (1 - (1 - Real.exp (-θ)) * Real.exp (-s))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hinner_lim
    rw [frankGen_def]
    simpa [neg_mul] using (tendsto_const_nhds (x := -(1 / θ))).mul hlog_lim
  · intro s₁ hs₁ s₂ _ hlt
    simp only [frankGen_apply]
    have ha := (frankGen_coeff_mem_Ioo hθ).1
    have hexp_lt : Real.exp (-s₂) < Real.exp (-s₁) := Real.exp_lt_exp.mpr (neg_lt_neg hlt)
    have harg_lt :
        1 - (1 - Real.exp (-θ)) * Real.exp (-s₁) <
          1 - (1 - Real.exp (-θ)) * Real.exp (-s₂) := by
      nlinarith
    have hlog_lt := Real.log_lt_log (frankGen_inner_pos hθ (mem_Ici.mp hs₁)) harg_lt
    exact mul_lt_mul_of_neg_left hlog_lt (neg_lt_zero.mpr (one_div_pos.mpr hθ))
  · refine convexOn_of_deriv2_nonneg (convex_Ici 0) hcont
      (fun s hs ↦ (hasDerivAt_frankGen hθ (interior_subset hs)).differentiableAt
        |>.differentiableWithinAt)
      (fun s hs ↦ ?_) ?_
    · rw [interior_Ici] at hs
      exact (hasDerivAt_deriv_frankGen hθ hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      change 0 ≤ deriv (deriv (frankGen θ)) s
      rw [deriv_deriv_frankGen hθ hs]
      exact div_nonneg
        (mul_nonneg (frankGen_coeff_mem_Ioo hθ).1.le (Real.exp_pos _).le)
        (mul_nonneg hθ.le (sq_nonneg _))

private theorem frankInvQuot_mem_Ioc {θ u : ℝ} (hθ : 0 < θ) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    (Real.exp (-θ * u) - 1) / (Real.exp (-θ) - 1) ∈ Set.Ioc (0 : ℝ) 1 := by
  have hnum_neg : Real.exp (-θ * u) - 1 < 0 :=
    sub_neg.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hu.1]))
  have hden_neg : Real.exp (-θ) - 1 < 0 :=
    sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ))
  have hle : Real.exp (-θ) - 1 ≤ Real.exp (-θ * u) - 1 := by
    have hle_exp : -θ ≤ -θ * u := by nlinarith [hu.2]
    linarith [Real.exp_le_exp.mpr hle_exp]
  exact ⟨div_pos_of_neg_of_neg hnum_neg hden_neg, (div_le_iff_of_neg hden_neg).mpr (by linarith)⟩

/-- Explicit closed-form inverse of `frankGen θ` on `(0, 1]` for `θ > 0`:
`ψ_{Fr,θ}^{-1}(u) = -log ((exp (-θ u) - 1) / (exp (-θ) - 1))`. -/
@[simp, grind =] theorem strictLaplaceInv_frankGen {θ : ℝ} (hθ : 0 < θ)
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    strictLaplaceInv (frankGen θ) u =
      -Real.log ((Real.exp (-θ * u) - 1) / (Real.exp (-θ) - 1)) := by
  have hq := frankInvQuot_mem_Ioc hθ hu
  have hden_ne : Real.exp (-θ) - 1 ≠ 0 :=
    (sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ))).ne
  have hs_nn : 0 ≤ -Real.log ((Real.exp (-θ * u) - 1) / (Real.exp (-θ) - 1)) :=
    neg_nonneg.mpr (Real.log_nonpos hq.1.le hq.2)
  have heval : frankGen θ (-Real.log ((Real.exp (-θ * u) - 1) / (Real.exp (-θ) - 1))) = u := by
    rw [frankGen_apply, neg_neg, Real.exp_log hq.1]
    have harg :
        1 - (1 - Real.exp (-θ)) * ((Real.exp (-θ * u) - 1) / (Real.exp (-θ) - 1)) =
          Real.exp (-θ * u) := by
      field_simp [hden_ne]
      ring
    rw [harg, Real.log_exp]
    field_simp [hθ.ne']
  conv_lhs => rw [← heval]
  exact strictLaplaceInv_apply_self (isStrictLaplaceGenerator_frankGen hθ) hs_nn

/-! ### 2. Frank Copula Family and Concordance Properties -/

namespace Copula

/-- The **Frank copula** `C_{Fr,θ}` with parameter `θ > 0`. -/
def frank (θ : ℝ) (hθ : 0 < θ) : Copula :=
  ofStrictLaplace (frankGen θ) (isStrictLaplaceGenerator_frankGen hθ)

/-- Definitional unfolding of `Copula.frank`. -/
theorem frank_def (θ : ℝ) (hθ : 0 < θ) :
    frank θ hθ = ofStrictLaplace (frankGen θ) (isStrictLaplaceGenerator_frankGen hθ) := (rfl)

/-- Explicit closed-form evaluation of `Copula.frank θ hθ` on all of `unitInterval²`:
`C_{Fr,θ}(u, v) = -(1 / θ) * log (1 + (exp (-θ u) - 1)(exp (-θ v) - 1) / (exp (-θ) - 1))`. -/
@[simp, grind =] theorem frank_apply {θ : ℝ} (hθ : 0 < θ) (u v : unitInterval) :
    frank θ hθ u v =
      -(1 / θ) *
        Real.log (1 + (Real.exp (-θ * u) - 1) * (Real.exp (-θ * v) - 1) / (Real.exp (-θ) - 1)) := by
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · rw [show u = 0 from Subtype.ext hu0.symm]
    simp
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · rw [show v = 0 from Subtype.ext hv0.symm]
    simp
  have hgen := isStrictLaplaceGenerator_frankGen hθ
  have hqu := (frankInvQuot_mem_Ioc hθ ⟨hu, u.property.2⟩).1
  have hqv := (frankInvQuot_mem_Ioc hθ ⟨hv, v.property.2⟩).1
  have hden_ne : Real.exp (-θ) - 1 ≠ 0 :=
    (sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ))).ne
  rw [frank_def, ofStrictLaplace_apply_of_pos hgen hu hv,
    strictLaplaceInv_frankGen hθ ⟨hu, u.property.2⟩, strictLaplaceInv_frankGen hθ ⟨hv,
        v.property.2⟩,
    frankGen_apply, neg_add, neg_neg, neg_neg, Real.exp_add, Real.exp_log hqu, Real.exp_log hqv]
  congr 2
  field_simp [hden_ne]
  ring

/-- Every Frank copula is symmetric under coordinate transposition. -/
@[simp] theorem swap_frank {θ : ℝ} (hθ : 0 < θ) : (frank θ hθ).swap = frank θ hθ :=
  swap_ofStrictLaplace _ _

/-- Strict positive quadrant dependence of the Frank copula: `indep < frank θ hθ` for all
`θ > 0`. -/
theorem indep_lt_frank {θ : ℝ} (hθ : 0 < θ) : indep < frank θ hθ := by
  have hgen := isStrictLaplaceGenerator_frankGen hθ
  have hle : indep ≤ frank θ hθ := by
    rw [← ofStrictLaplace_expLaplaceGen, frank]
    refine ofStrictLaplace_le_of_subadditive hgen isStrictLaplaceGenerator_expLaplaceGen
      fun s t hs ht ↦ ?_
    let ω : ℝ → ℝ := fun x ↦ -Real.log (frankGen θ x)
    have hω_eq : ∀ x ≥ 0, strictLaplaceInv expLaplaceGen (frankGen θ x) = ω x := fun x hx ↦ by
      have hx_mem := hgen.apply_mem_Ioc hx
      have hval : expLaplaceGen (ω x) = frankGen θ x := by
        dsimp [ω]
        rw [expLaplaceGen_apply, neg_neg, Real.exp_log hx_mem.1]
      rw [← hval]
      exact strictLaplaceInv_apply_self isStrictLaplaceGenerator_expLaplaceGen
        (neg_nonneg.mpr (Real.log_nonpos hx_mem.1.le hx_mem.2))
    have hω_cont : ContinuousOn ω (Set.Ici 0) :=
      (ContinuousOn.log hgen.continuousOn fun x hx ↦ (hgen.apply_pos (mem_Ici.mp hx)).ne').neg
    have hω_deriv : ∀ x > 0, HasDerivAt ω (-deriv (frankGen θ) x / frankGen θ x) x :=
      fun x hx ↦ by
        have hx_pos := hgen.apply_pos hx.le
        have hd : HasDerivAt (frankGen θ) (deriv (frankGen θ) x) x :=
          (hasDerivAt_frankGen hθ hx.le).congr_deriv (deriv_frankGen hθ hx.le).symm
        convert (hd.log hx_pos.ne').neg using 1
        ring
    have hω_deriv2 : ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (deriv ω)
          ((-(deriv (deriv (frankGen θ)) x) * frankGen θ x -
            (-deriv (frankGen θ) x) * deriv (frankGen θ) x) / (frankGen θ x) ^ 2) x := by
      intro x hx
      have hx_pos : 0 < frankGen θ x := hgen.apply_pos hx.le
      have hd1 : HasDerivAt (fun t : ℝ ↦ -deriv (frankGen θ) t)
          (-(deriv (deriv (frankGen θ)) x)) x :=
        ((hasDerivAt_deriv_frankGen hθ hx).congr_deriv (deriv_deriv_frankGen hθ hx).symm).neg
      have hd2 : HasDerivAt (frankGen θ) (deriv (frankGen θ) x) x :=
        (hasDerivAt_frankGen hθ hx.le).congr_deriv (deriv_frankGen hθ hx.le).symm
      refine (hd1.div hd2 hx_pos.ne').congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact (hω_deriv t ht).deriv
    have hω_conc : ConcaveOn ℝ (Set.Ici 0) ω := by
      refine concaveOn_of_deriv2_nonpos (convex_Ici 0) hω_cont ?_ ?_ ?_
      · intro x hx
        rw [interior_Ici] at hx
        exact (hω_deriv x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (hω_deriv2 x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        change deriv (deriv ω) x ≤ 0
        rw [(hω_deriv2 x hx).deriv]
        have hx_pos : 0 < frankGen θ x := hgen.apply_pos hx.le
        have hy_pos : 0 < 1 - (1 - Real.exp (-θ)) * Real.exp (-x) :=
          frankGen_inner_pos hθ hx.le
        have hax_pos : 0 < (1 - Real.exp (-θ)) * Real.exp (-x) :=
          mul_pos (frankGen_coeff_mem_Ioo hθ).1 (Real.exp_pos _)
        have hlog_le :
            (1 - Real.exp (-θ)) * Real.exp (-x) +
              Real.log (1 - (1 - Real.exp (-θ)) * Real.exp (-x)) ≤ 0 := by
          linarith [Real.log_le_sub_one_of_pos hy_pos]
        have hnum_eq :
            -(deriv (deriv (frankGen θ)) x) * frankGen θ x -
              (-deriv (frankGen θ) x) * deriv (frankGen θ) x =
            ((1 - Real.exp (-θ)) * Real.exp (-x)) *
              ((1 - Real.exp (-θ)) * Real.exp (-x) +
                Real.log (1 - (1 - Real.exp (-θ)) * Real.exp (-x))) /
              (θ ^ 2 * (1 - (1 - Real.exp (-θ)) * Real.exp (-x)) ^ 2) := by
          rw [deriv_deriv_frankGen hθ hx, deriv_frankGen hθ hx.le, frankGen_apply]
          field_simp [hθ.ne', hy_pos.ne']
          ring
        rw [hnum_eq]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hax_pos.le hlog_le)
          (mul_nonneg (sq_nonneg θ) (sq_nonneg _))
    have hω0 : ω 0 = 0 := by
      dsimp [ω]
      rw [hgen.map_zero, Real.log_one, neg_zero]
    rw [hω_eq (s + t) (add_nonneg hs ht), hω_eq s hs, hω_eq t ht]
    exact subadditive_Ici_of_concaveOn hω_conc hω0 hs ht
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hval := congrArg (fun C : Copula ↦ C half half) heq
  rw [indep_apply, frank_apply hθ] at hval
  have hhalf : (half : ℝ) = 1 / 2 := (rfl)
  rw [hhalf] at hval
  let r : ℝ := Real.exp (-θ / 4)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr2 : Real.exp (-θ * (1 / 2)) = r ^ 2 := by
    dsimp [r]
    rw [show -θ * (1 / 2 : ℝ) = (-θ / 4) + (-θ / 4) by ring, Real.exp_add, sq]
  have hr4 : Real.exp (-θ) = r ^ 4 := by
    rw [show -θ = -θ * (1 / 2) + -θ * (1 / 2) by ring, Real.exp_add, hr2]
    ring
  have hid : 1 + (r ^ 2 - 1) * (r ^ 2 - 1) / (r ^ 4 - 1) = 2 * r ^ 2 / (r ^ 2 + 1) := by
    have hr4_ne : r ^ 4 - 1 ≠ 0 := by
      have : r ^ 4 < 1 := pow_lt_one₀ hr_pos.le hr_lt (by norm_num)
      linarith
    have hr2p1 : r ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hr4_ne, hr2p1]
    ring
  have harg_pos : 0 < 1 + (r ^ 2 - 1) * (r ^ 2 - 1) / (r ^ 4 - 1) := by
    rw [hid]; positivity
  have hlog_eq : Real.log (1 + (r ^ 2 - 1) * (r ^ 2 - 1) / (r ^ 4 - 1)) = -θ / 4 := by
    rw [← hr2, ← hr4]
    have hmul : (1 / 2 : ℝ) * (1 / 2) = -(1 / θ) *
        Real.log (1 + (Real.exp (-θ * (1 / 2)) - 1) * (Real.exp (-θ * (1 / 2)) - 1) /
          (Real.exp (-θ) - 1)) := hval
    have hdiv := congrArg (fun x : ℝ ↦ -θ * x) hmul
    rw [show -θ * (-(1 / θ) * Real.log (1 + (Real.exp (-θ * (1 / 2)) - 1) *
        (Real.exp (-θ * (1 / 2)) - 1) / (Real.exp (-θ) - 1))) =
        Real.log (1 + (Real.exp (-θ * (1 / 2)) - 1) * (Real.exp (-θ * (1 / 2)) - 1) /
          (Real.exp (-θ) - 1)) by field_simp [hθ.ne']] at hdiv
    linarith
  have hexp_eq := congrArg Real.exp hlog_eq
  rw [Real.exp_log harg_pos, hid] at hexp_eq
  change 2 * r ^ 2 / (r ^ 2 + 1) = r at hexp_eq
  have hr2p1_pos : 0 < r ^ 2 + 1 := by positivity
  have hpoly : 2 * r ^ 2 = r * (r ^ 2 + 1) := (div_eq_iff hr2p1_pos.ne').mp hexp_eq
  have hzero : r * (r - 1) ^ 2 = 0 := by
    rw [show r * (r - 1) ^ 2 = r * (r ^ 2 + 1) - 2 * r ^ 2 by ring, hpoly, sub_self]
  have hpos : 0 < r * (r - 1) ^ 2 := mul_pos hr_pos (sq_pos_of_neg (sub_neg.mpr hr_lt))
  exact hpos.ne' hzero

/-- Strict upper-bound separation `frank θ hθ < frechetUpper` for all `θ > 0`. -/
theorem frank_lt_frechetUpper {θ : ℝ} (hθ : 0 < θ) : frank θ hθ < frechetUpper :=
  lt_of_le_of_ne le_top (ofStrictLaplace_ne_frechetUpper _ _)

private theorem rpow_sub_one_lt {x p : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - x) ^ p < 1 - p * x := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc (1 - x) 1) :=
    ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (by linarith [ht.1])
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ p) (Set.Ioo (1 - x) 1) := fun t ht ↦
    ((Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).differentiableAt)
      |>.differentiableWithinAt
  obtain ⟨c, hc, hc_deriv⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ p) (by linarith : 1 - x < 1)
    hcont hdiff
  have hc_pos : 0 < c := by linarith [hc.1]
  have hderiv_c : deriv (fun t : ℝ ↦ t ^ p) c = p * c ^ (p - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl hc_pos.ne')).deriv
  have hcpow : 1 < c ^ (p - 1) := by
    simpa using Real.rpow_lt_rpow_of_neg hc_pos hc.2 (sub_neg.mpr hp1)
  have hslope : p < ((1 : ℝ) ^ p - (1 - x) ^ p) / (1 - (1 - x)) := by
    rw [← hc_deriv, hderiv_c]
    nlinarith
  rw [Real.one_rpow, sub_sub_cancel] at hslope
  have hmul := (lt_div_iff₀ hx0).mp hslope
  linarith

/-- **Strict parameter monotonicity of the Frank copula family**:
`0 < θ₁ < θ₂ → frank θ₁ hθ₁ < frank θ₂ hθ₂`. -/
theorem frank_strictMono {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂) :
    frank θ₁ hθ₁ < frank θ₂ (hθ₁.trans hθ₁₂) := by
  have hθ₂ : 0 < θ₂ := hθ₁.trans hθ₁₂
  have hgen₁ := isStrictLaplaceGenerator_frankGen hθ₁
  have hgen₂ := isStrictLaplaceGenerator_frankGen hθ₂
  let p : ℝ := θ₁ / θ₂
  have hp0 : 0 < p := div_pos hθ₁ hθ₂
  have hp1 : p < 1 := (div_lt_one hθ₂).mpr hθ₁₂
  let x : ℝ → ℝ := fun s ↦ (1 - Real.exp (-θ₂)) * Real.exp (-s)
  let f : ℝ → ℝ := fun s ↦ 1 - x s
  let ω : ℝ → ℝ := fun s ↦ -Real.log (1 - (f s) ^ p) + Real.log (1 - Real.exp (-θ₁))
  have hx_pos : ∀ s : ℝ, 0 < x s := fun s ↦
    mul_pos (frankGen_coeff_mem_Ioo hθ₂).1 (Real.exp_pos _)
  have hf_pos : ∀ s : ℝ, 0 ≤ s → 0 < f s := fun _ hs ↦ frankGen_inner_pos hθ₂ hs
  have hf_lt : ∀ s : ℝ, f s < 1 := fun s ↦ frankGen_inner_lt_one hθ₂ s
  have hy_pos : ∀ s : ℝ, 0 ≤ s → 0 < (f s) ^ p := fun s hs ↦ Real.rpow_pos_of_pos (hf_pos s hs) _
  have hy_lt : ∀ s : ℝ, 0 ≤ s → (f s) ^ p < 1 := fun s hs ↦
    Real.rpow_lt_one (hf_pos s hs).le (hf_lt s) hp0
  have hω_eq : ∀ s ≥ 0, strictLaplaceInv (frankGen θ₁) (frankGen θ₂ s) = ω s := fun s hs ↦ by
    have hmem := hgen₂.apply_mem_Ioc hs
    have hfp := hf_pos s hs
    have hpow_eq : Real.exp (-θ₁ * frankGen θ₂ s) = (f s) ^ p := by
      rw [frankGen_apply]
      change Real.exp (-θ₁ * (-(1 / θ₂) * Real.log (f s))) = (f s) ^ p
      rw [show -θ₁ * (-(1 / θ₂) * Real.log (f s)) = Real.log (f s) * p by
        dsimp [p]; ring, Real.rpow_def_of_pos hfp]
    rw [strictLaplaceInv_frankGen hθ₁ hmem, hpow_eq]
    have h1y : 0 < 1 - (f s) ^ p := sub_pos.mpr (hy_lt s hs)
    have h1e : 0 < 1 - Real.exp (-θ₁) := (frankGen_coeff_mem_Ioo hθ₁).1
    have hquot : ((f s) ^ p - 1) / (Real.exp (-θ₁) - 1) =
        (1 - (f s) ^ p) / (1 - Real.exp (-θ₁)) := by
      have hden_ne : Real.exp (-θ₁) - 1 ≠ 0 :=
        (sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ₁))).ne
      field_simp [h1e.ne', hden_ne]
      ring
    rw [hquot, Real.log_div h1y.ne' h1e.ne']
    dsimp [ω]
    ring
  have hω0 : ω 0 = 0 := by
    have hf0 : f 0 = Real.exp (-θ₂) := by simp [f, x]
    have hp0_eq : (Real.exp (-θ₂)) ^ p = Real.exp (-θ₁) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      dsimp [p]
      field_simp [hθ₂.ne']
    dsimp [ω]
    rw [hf0, hp0_eq]
    ring
  have hx_deriv : ∀ s : ℝ, HasDerivAt x (-x s) s := fun s ↦ by
    dsimp [x]
    convert (hasDerivAt_exp_neg s).const_mul (1 - Real.exp (-θ₂)) using 1
    ring
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (x s) s := fun s ↦ by
    dsimp [f]
    convert (hasDerivAt_const s (1 : ℝ)).sub (hx_deriv s) using 1
    ring
  have hfp_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (fun t ↦ (f t) ^ p) (p * x s * (f s) ^ p / f s) s := fun s hs ↦ by
    have hfp := hf_pos s hs
    have hd := (hf_deriv s).rpow_const (p := p) (Or.inl hfp.ne')
    convert hd using 1
    have hsub : (f s) ^ (p - 1) = (f s) ^ p / f s := by
      rw [Real.rpow_sub hfp, Real.rpow_one]
    rw [hsub]
    ring
  have hω_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt ω (p * x s * (f s) ^ p / (f s * (1 - (f s) ^ p))) s := fun s hs ↦ by
    have h1y : 0 < 1 - (f s) ^ p := sub_pos.mpr (hy_lt s hs)
    have hsub : HasDerivAt (fun t ↦ 1 - (f t) ^ p) (-(p * x s * (f s) ^ p / f s)) s := by
      convert (hasDerivAt_const s (1 : ℝ)).sub (hfp_deriv s hs) using 1
      ring
    have hlog := (hsub.log h1y.ne').neg.add_const (Real.log (1 - Real.exp (-θ₁)))
    convert hlog using 1
    field_simp [(hf_pos s hs).ne', h1y.ne']
  have hω_cont : ContinuousOn ω (Set.Ici 0) := by
    have hfc : Continuous f :=
      continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
    refine (ContinuousOn.log (continuousOn_const.sub (hfc.continuousOn.rpow_const
      fun s hs ↦ Or.inl (hf_pos s (mem_Ici.mp hs)).ne')) fun s hs ↦
      (sub_pos.mpr (hy_lt s (mem_Ici.mp hs))).ne').neg.add continuousOn_const
  have hω_strictConc : StrictConcaveOn ℝ (Set.Ici 0) ω := by
    refine strictConcaveOn_of_deriv2_neg (convex_Ici 0) hω_cont fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hfp := hf_pos s hs.le
    have h1y : 0 < 1 - (f s) ^ p := sub_pos.mpr (hy_lt s hs.le)
    have hN : HasDerivAt (fun t ↦ p * x t * (f t) ^ p)
        (p * (-x s) * (f s) ^ p + p * x s * (p * x s * (f s) ^ p / f s)) s :=
      ((hx_deriv s).const_mul p).mul (hfp_deriv s hs.le)
    have hD : HasDerivAt (fun t ↦ f t * (1 - (f t) ^ p))
        (x s * (1 - (f s) ^ p) + f s * -(p * x s * (f s) ^ p / f s)) s :=
      (hf_deriv s).mul (by
        convert (hasDerivAt_const s (1 : ℝ)).sub (hfp_deriv s hs.le) using 1
        ring)
    have hD_ne : f s * (1 - (f s) ^ p) ≠ 0 := mul_ne_zero hfp.ne' h1y.ne'
    have hq : HasDerivAt (deriv ω)
        ((p * x s * (f s) ^ p * ((f s) ^ p - (1 - p * x s))) /
          (f s * (1 - (f s) ^ p)) ^ 2) s := by
      refine ((hN.div hD hD_ne).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioi_mem_nhds hs] with t ht
        exact (hω_deriv t (le_of_lt ht)).deriv
      · field_simp [hfp.ne', h1y.ne']
        ring
    change deriv (deriv ω) s < 0
    rw [hq.deriv]
    have hx_lt1 : x s < 1 := by
      have : 0 < 1 - x s := hfp
      linarith
    have hrpow_lt : (f s) ^ p < 1 - p * x s := by
      simpa [f] using rpow_sub_one_lt (hx_pos s) hx_lt1 hp0 hp1
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (mul_pos hp0 (hx_pos s)) (hy_pos s hs.le))
        (sub_neg.mpr hrpow_lt))
      (sq_pos_of_pos (mul_pos hfp h1y))
  have hle : frank θ₁ hθ₁ ≤ frank θ₂ hθ₂ :=
    ofStrictLaplace_le_of_subadditive hgen₂ hgen₁ fun s t hs ht ↦ by
      rw [hω_eq (s + t) (add_nonneg hs ht), hω_eq s hs, hω_eq t ht]
      exact subadditive_Ici_of_concaveOn hω_strictConc.concaveOn hω0 hs ht
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hu₀_mem := hgen₂.apply_mem_Ioc zero_le_one
  let u₀ : unitInterval := ⟨frankGen θ₂ 1, hu₀_mem.1.le, hu₀_mem.2⟩
  have hval := congrArg (fun C : Copula ↦ C u₀ u₀) heq
  rw [frank, frank, ofStrictLaplace_apply_of_pos hgen₁ hu₀_mem.1 hu₀_mem.1,
    ofStrictLaplace_apply_of_pos hgen₂ hu₀_mem.1 hu₀_mem.1,
    show strictLaplaceInv (frankGen θ₂) u₀ = 1 from strictLaplaceInv_apply_self hgen₂ zero_le_one,
    show strictLaplaceInv (frankGen θ₁) u₀ = ω 1 from hω_eq 1 zero_le_one,
    show (1 : ℝ) + 1 = 2 by norm_num] at hval
  have hstrict_mid := hω_strictConc.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (2 : ℝ) ∈ Set.Ici 0) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, hω0] at hstrict_mid
  have hω2_lt : ω 2 < ω 1 + ω 1 := by
    rw [show (1 / 2 : ℝ) * 0 + 1 / 2 * 2 = 1 by norm_num] at hstrict_mid
    linarith
  have hω2_nn : 0 ≤ ω 2 := by
    rw [← hω_eq 2 (by norm_num)]
    exact strictLaplaceInv_nonneg hgen₁ (hgen₂.apply_pos (by norm_num))
  have hlt_val : frankGen θ₁ (ω 1 + ω 1) < frankGen θ₂ 2 :=
    (hgen₁.strictAntiOn hω2_nn (hω2_nn.trans hω2_lt.le) hω2_lt).trans_eq
      (by rw [← hω_eq 2 (by norm_num)]
          exact apply_strictLaplaceInv hgen₁ (hgen₂.apply_mem_Ioc (by norm_num)))
  exact hlt_val.ne hval

/-- Pointwise convergence of the Frank copula to the independence copula as `θ → 0⁺`. -/
theorem tendsto_frank_nhdsGT_zero (u v : unitInterval) :
    Tendsto (fun θ : Set.Ioi (0 : ℝ) ↦ frank θ.val θ.property u v)
      (Filter.comap Subtype.val (𝓝[>] 0)) (𝓝 (indep u v)) := by
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · rw [show u = 0 from Subtype.ext hu0.symm]
    simpa using tendsto_const_nhds
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · rw [show v = 0 from Subtype.ext hv0.symm]
    simpa using tendsto_const_nhds
  have hexp_slope (c : ℝ) :
      Tendsto (fun t : ℝ ↦ (Real.exp (-t * c) - 1) / t) (𝓝[>] 0) (𝓝 (-c)) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * c)) (-c) 0 := by
      have haff : HasDerivAt (fun t : ℝ ↦ -t * c) (-c) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).neg.mul_const c
      simpa using haff.exp
    simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  let Q : ℝ → ℝ := fun t ↦
    ((Real.exp (-t * u) - 1) / t) * ((Real.exp (-t * v) - 1) / t) /
      ((Real.exp (-t) - 1) / t)
  have hQ : Tendsto Q (𝓝[>] 0) (𝓝 (-((u : ℝ) * v))) := by
    have h1 : Tendsto (fun t : ℝ ↦ (Real.exp (-t) - 1) / t) (𝓝[>] 0) (𝓝 (-1)) := by
      simpa using hexp_slope 1
    have hdiv := ((hexp_slope u).mul (hexp_slope v)).div h1 (by norm_num)
    convert hdiv using 2
    ring
  let g : ℝ → ℝ := fun t ↦
    (Real.exp (-t * u) - 1) * (Real.exp (-t * v) - 1) / (Real.exp (-t) - 1)
  have hg0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ t * Q t) (𝓝[>] 0) (𝓝 (0 * -((u : ℝ) * v))) :=
      (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds).mul hQ
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp [g, Q]
    field_simp [ht.ne']
  have hg_ne : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hnu : Real.exp (-t * u) - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hnv : Real.exp (-t * v) - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hnd : Real.exp (-t) - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    exact div_ne_zero (mul_ne_zero hnu.ne hnv.ne) hnd.ne
  have hg_nhdsNE : Tendsto g (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g hg0 hg_ne
  have hlog_slope : Tendsto (fun y : ℝ ↦ Real.log (1 + y) / y) (𝓝[≠] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) 1 0 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
      simpa using h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero
  have hprod : Tendsto (fun t : ℝ ↦ -(Real.log (1 + g t) / g t) * Q t)
      (𝓝[>] 0) (𝓝 (indep u v)) := by
    have hlim := (hlog_slope.comp hg_nhdsNE).neg.mul hQ
    simpa [indep_apply] using hlim
  refine (hprod.comp tendsto_comap).congr' ?_
  filter_upwards [eventually_mem_set.mpr
    (Filter.preimage_mem_comap self_mem_nhdsWithin)] with θ hθ_pos
  have hpos : 0 < θ.val := hθ_pos
  have hnu : Real.exp (-θ.val * u) - 1 ≠ 0 :=
    (sub_neg.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne
  have hnv : Real.exp (-θ.val * v) - 1 ≠ 0 :=
    (sub_neg.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne
  have hnd : Real.exp (-θ.val) - 1 ≠ 0 :=
    (sub_neg.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne
  rw [frank_apply θ.property]
  dsimp [g, Q]
  simp only [neg_mul] at hnu hnv ⊢
  field_simp [hpos.ne', hnu, hnv, hnd]

end Copula

end ProbabilityTheory
