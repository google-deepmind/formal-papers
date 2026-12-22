module

public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Variational Duality for Csiszár $f$-Divergences

This module develops half-line Fenchel–Legendre conjugation on $[0, \infty)$ and the
Broniatowski–Keziou variational duality theory for measure-theoretic Csiszár $f$-divergences
$D_f(P \Vert Q)$ under standard Lean axioms.

## Main declarations

* `InformationTheory.nonnegFenchelConjugate`, `InformationTheory.nonnegFenchelConjugateReal`,
  `InformationTheory.nonnegFenchelConjugate_eq_fenchelConjugate`: half-line Fenchel–Legendre
  conjugate $f_+^*(u) = \sup_{t \ge 0} (t u - f(t))$, real projection, and bridge to
  `TauCeti.fenchelConjugate`.
* `InformationTheory.lowerSemicontinuous_nonnegFenchelConjugate`,
  `InformationTheory.measurable_nonnegFenchelConjugateReal`,
  `InformationTheory.mul_sub_nonnegFenchelConjugateReal_le`,
  `InformationTheory.convexOn_nonnegFenchelConjugateReal`: lower semicontinuity, measurability,
  half-line Fenchel–Young inequality, and convexity on the effective domain.
* `InformationTheory.convexOn_mul_sub_le_of_hasDerivWithinAt`,
  `InformationTheory.nonnegFenchelConjugateReal_of_hasDerivWithinAt`,
  `InformationTheory.nonnegFenchelConjugateReal_deriv_eq`,
  `InformationTheory.sub_nonnegFenchelConjugateReal_deriv`: supporting-slope inequality and exact
  Legendre attainment for convex generators on $[0, \infty)$.
* `InformationTheory.nonnegFenchelConjugateReal_sub_one_sq_div_two`,
  `InformationTheory.nonnegFenchelConjugateReal_mul_log`: closed-form conjugates for
  $(t - 1)^2 / 2$ and $t \log t$.
* `InformationTheory.fDivDualDomain`,
  `InformationTheory.integral_sub_nonnegFenchelConjugateReal_le_integral_rnDeriv`,
  `InformationTheory.toReal_fDiv_eq_integral_rnDeriv`,
  `InformationTheory.integral_sub_nonnegFenchelConjugateReal_le_toReal_fDiv`,
  `InformationTheory.ofReal_integral_sub_nonnegFenchelConjugateReal_le_fDiv`: admissible dual
  domain, weak variational bound, and unshifted Bochner integral bridge.
* `InformationTheory.integral_deriv_rnDeriv_sub_nonnegFenchelConjugateReal`,
  `InformationTheory.isGreatest_fDivDualDomain_toReal_fDiv`,
  `InformationTheory.sSup_fDivDualDomain_eq_toReal_fDiv`,
  `InformationTheory.sSup_fDivDualDomain_eq_toReal_fDiv_of_differentiable`: exact attainment at
  $g^*(x) = f'((\mathrm{d}P / \mathrm{d}Q)(x))$ and variational supremum representation.
* `InformationTheory.fDiv_half_sub_one_sq_bernoulli_three_quarters_half`,
  `InformationTheory.fDiv_half_sub_one_sq_dirac_not_ac_sharpness`: Bernoulli attainment, strict
  suboptimality, and singular-measure sharpness witnesses on `Bool`.

## References

* Yang Hu, Tianyi Chen, Na Li, Kai Wang, Bo Dai, *Primal-Dual Spectral Representation for
  Off-policy Evaluation*, arXiv:2410.17538 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Half-line Fenchel–Legendre conjugate and Young's inequality -/

section Conjugate

/-- Half-line Fenchel–Legendre conjugate `f₊*(u) = sup_{t ≥ 0} (t * u - f t)` in `EReal`. -/
noncomputable def nonnegFenchelConjugate (f : ℝ → ℝ) (u : ℝ) : EReal :=
  ⨆ t : Set.Ici (0 : ℝ), (((t : ℝ) * u - f t : ℝ) : EReal)

/-- Unapplied definitional formula for `nonnegFenchelConjugate`. -/
theorem nonnegFenchelConjugate_def (f : ℝ → ℝ) :
    nonnegFenchelConjugate f = fun u ↦ ⨆ t : Set.Ici (0 : ℝ), (((t : ℝ) * u - f t : ℝ) : EReal) :=
  by rfl

/-- Pointwise definitional formula for `nonnegFenchelConjugate`. -/
theorem nonnegFenchelConjugate_apply (f : ℝ → ℝ) (u : ℝ) :
    nonnegFenchelConjugate f u = ⨆ t : Set.Ici (0 : ℝ), (((t : ℝ) * u - f t : ℝ) : EReal) :=
  by rfl

/-- Real-valued companion `(nonnegFenchelConjugate f u).toReal` of the half-line conjugate. -/
noncomputable def nonnegFenchelConjugateReal (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (nonnegFenchelConjugate f u).toReal

/-- Unapplied definitional formula for `nonnegFenchelConjugateReal`. -/
theorem nonnegFenchelConjugateReal_def (f : ℝ → ℝ) :
    nonnegFenchelConjugateReal f = fun u ↦ (nonnegFenchelConjugate f u).toReal := by rfl

/-- Pointwise definitional formula for `nonnegFenchelConjugateReal`. -/
theorem nonnegFenchelConjugateReal_apply (f : ℝ → ℝ) (u : ℝ) :
    nonnegFenchelConjugateReal f u = (nonnegFenchelConjugate f u).toReal := by rfl

/-- **Bridge to `TauCeti.fenchelConjugate`**: `nonnegFenchelConjugate f` coincides with the global
Fenchel–Legendre conjugate of the `[0, ∞)`-indicator extension assigning `⊤` on `(-∞, 0)`. -/
theorem nonnegFenchelConjugate_eq_fenchelConjugate (f : ℝ → ℝ) (u : ℝ) :
    nonnegFenchelConjugate f u = TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun t ↦ if 0 ≤ t then (f t : EReal) else ⊤) u := by
  rw [nonnegFenchelConjugate_apply, TauCeti.fenchelConjugate_apply]; apply le_antisymm
  · refine iSup_le fun t ↦ le_iSup_of_le (t : ℝ) ?_
    have ht0 : 0 ≤ (t : ℝ) := Set.mem_Ici.mp t.property
    rw [ite_eq_left_iff.mpr fun h ↦ (h ht0).elim, LinearMap.mul_apply', ← EReal.coe_sub]
  · refine iSup_le fun t ↦ ?_
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim, LinearMap.mul_apply', ← EReal.coe_sub]
      exact le_iSup (fun s : Set.Ici (0 : ℝ) ↦ (((s : ℝ) * u - f s : ℝ) : EReal)) ⟨t, ht⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim, EReal.sub_top]; exact bot_le

/-- Every point `t ≥ 0` bounds `nonnegFenchelConjugate f u` from below in `EReal`. -/
theorem le_nonnegFenchelConjugate (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    ((t * u - f t : ℝ) : EReal) ≤ nonnegFenchelConjugate f u :=
  le_iSup (fun s : Set.Ici (0 : ℝ) ↦ (((s : ℝ) * u - f s : ℝ) : EReal)) ⟨t, ht⟩

/-- Because `0 ∈ [0, ∞)` and `f 0` is finite, `nonnegFenchelConjugate f u` is never `⊥`. -/
@[simp]
theorem nonnegFenchelConjugate_ne_bot (f : ℝ → ℝ) (u : ℝ) : nonnegFenchelConjugate f u ≠ ⊥ :=
  ne_of_gt ((EReal.bot_lt_coe _).trans_le (le_nonnegFenchelConjugate f le_rfl u))

/-- Universal property characterizing upper bounds of `nonnegFenchelConjugate f u`. -/
theorem nonnegFenchelConjugate_le_iff {f : ℝ → ℝ} {u : ℝ} {a : EReal} :
    nonnegFenchelConjugate f u ≤ a ↔ ∀ t ≥ 0, ((t * u - f t : ℝ) : EReal) ≤ a := by
  rw [nonnegFenchelConjugate_apply, iSup_le_iff]
  exact ⟨fun h t ht ↦ h ⟨t, ht⟩, fun h ⟨t, ht⟩ ↦ h t ht⟩

/-- Order reversal of `nonnegFenchelConjugate` with respect to pointwise dominance on `[0, ∞)`. -/
theorem nonnegFenchelConjugate_anti_on {f₁ f₂ : ℝ → ℝ} (h : ∀ t ≥ 0, f₁ t ≤ f₂ t) (u : ℝ) :
    nonnegFenchelConjugate f₂ u ≤ nonnegFenchelConjugate f₁ u :=
  nonnegFenchelConjugate_le_iff.mpr fun t ht ↦
    (EReal.coe_le_coe_iff.mpr (sub_le_sub_left (h t ht) (t * u))).trans
      (le_nonnegFenchelConjugate f₁ ht u)

/-- Adding a real constant to `f` shifts `nonnegFenchelConjugate` downward by that constant. -/
@[simp]
theorem nonnegFenchelConjugate_add_const (f : ℝ → ℝ) (c u : ℝ) :
    nonnegFenchelConjugate (fun t ↦ f t + c) u = nonnegFenchelConjugate f u - (c : EReal) := by
  rw [nonnegFenchelConjugate_eq_fenchelConjugate, nonnegFenchelConjugate_eq_fenchelConjugate,
    ← TauCeti.fenchelConjugate_add_const]
  congr 1; ext t; by_cases ht : 0 ≤ t <;> simp [ht, EReal.coe_add]

/-- For every `f : ℝ → ℝ`, `nonnegFenchelConjugate f` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_nonnegFenchelConjugate (f : ℝ → ℝ) :
    LowerSemicontinuous (nonnegFenchelConjugate f) := by
  rw [funext (nonnegFenchelConjugate_eq_fenchelConjugate f)]
  refine TauCeti.lowerSemicontinuous_fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ ?_) _
  change Continuous fun u : ℝ ↦ t * u; fun_prop

/-- For every `f : ℝ → ℝ`, `nonnegFenchelConjugate f` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_nonnegFenchelConjugate (f : ℝ → ℝ) : Measurable (nonnegFenchelConjugate f) :=
  (lowerSemicontinuous_nonnegFenchelConjugate f).measurable

/-- For every `f : ℝ → ℝ`, `nonnegFenchelConjugateReal f` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_nonnegFenchelConjugateReal (f : ℝ → ℝ) :
    Measurable (nonnegFenchelConjugateReal f) :=
  (measurable_nonnegFenchelConjugate f).ereal_toReal

/-- Finiteness (`< ⊤`) of `nonnegFenchelConjugate f u` is equivalent to `BddAbove` of
`{t * u - f t | t ≥ 0}` in `ℝ`. -/
theorem nonnegFenchelConjugate_lt_top_iff_bddAbove {f : ℝ → ℝ} {u : ℝ} :
    nonnegFenchelConjugate f u < ⊤ ↔ BddAbove ((fun t : ℝ ↦ t * u - f t) '' Set.Ici 0) := by
  refine ⟨fun hlt ↦ ⟨nonnegFenchelConjugateReal f u, ?_⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have hcoe := EReal.coe_toReal hlt.ne (nonnegFenchelConjugate_ne_bot f u)
    exact EReal.coe_le_coe_iff.mp ((le_nonnegFenchelConjugate f ht u).trans_eq hcoe.symm)
  · exact (nonnegFenchelConjugate_le_iff.mpr fun t ht ↦
      EReal.coe_le_coe_iff.mpr (hM ⟨t, ht, rfl⟩)).trans_lt (EReal.coe_lt_top M)

/-- When `{t * u - f t | t ≥ 0}` is bounded above, `nonnegFenchelConjugate f u` is the coercion of
its real supremum `sSup`. -/
theorem nonnegFenchelConjugate_eq_coe_sSup {f : ℝ → ℝ} {u : ℝ}
    (hbdd : BddAbove ((fun t : ℝ ↦ t * u - f t) '' Set.Ici 0)) :
    nonnegFenchelConjugate f u =
      ((sSup ((fun t : ℝ ↦ t * u - f t) '' Set.Ici 0) : ℝ) : EReal) := by
  apply le_antisymm
  · exact nonnegFenchelConjugate_le_iff.mpr fun t ht ↦
      EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨t, ht, rfl⟩)
  · have hlt := nonnegFenchelConjugate_lt_top_iff_bddAbove.mpr hbdd
    rw [← EReal.coe_toReal hlt.ne (nonnegFenchelConjugate_ne_bot f u), EReal.coe_le_coe_iff]
    refine csSup_le ⟨0 * u - f 0, 0, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact EReal.coe_le_coe_iff.mp ((le_nonnegFenchelConjugate f ht u).trans_eq
      (EReal.coe_toReal hlt.ne (nonnegFenchelConjugate_ne_bot f u)).symm)

/-- `nonnegFenchelConjugateReal f u` agrees with `sSup ((fun t ↦ t * u - f t) '' Set.Ici 0)`. -/
theorem nonnegFenchelConjugateReal_eq_sSup (f : ℝ → ℝ) (u : ℝ) :
    nonnegFenchelConjugateReal f u = sSup ((fun t : ℝ ↦ t * u - f t) '' Set.Ici 0) := by
  by_cases hbdd : BddAbove ((fun t : ℝ ↦ t * u - f t) '' Set.Ici 0)
  · rw [nonnegFenchelConjugateReal_apply, nonnegFenchelConjugate_eq_coe_sSup hbdd,
      EReal.toReal_coe]
  · have htop : nonnegFenchelConjugate f u = ⊤ := by
      by_contra hne
      exact hbdd (nonnegFenchelConjugate_lt_top_iff_bddAbove.mp (lt_top_iff_ne_top.mpr hne))
    rw [nonnegFenchelConjugateReal_apply, htop, EReal.toReal_top, Real.sSup_of_not_bddAbove hbdd]

/-- **Half-line Fenchel–Young inequality (lower-bound form)**: whenever `t ≥ 0` and
`nonnegFenchelConjugate f u < ⊤`, `t * u - f t ≤ nonnegFenchelConjugateReal f u`. -/
theorem sub_le_nonnegFenchelConjugateReal {f : ℝ → ℝ} {t u : ℝ} (ht : 0 ≤ t)
    (hu : nonnegFenchelConjugate f u < ⊤) :
    t * u - f t ≤ nonnegFenchelConjugateReal f u :=
  EReal.coe_le_coe_iff.mp ((le_nonnegFenchelConjugate f ht u).trans_eq
    (EReal.coe_toReal hu.ne (nonnegFenchelConjugate_ne_bot f u)).symm)

/-- **Half-line Fenchel–Young inequality (difference form)**: whenever `t ≥ 0` and
`nonnegFenchelConjugate f u < ⊤`, `t * u - nonnegFenchelConjugateReal f u ≤ f t`. -/
theorem mul_sub_nonnegFenchelConjugateReal_le {f : ℝ → ℝ} {t u : ℝ} (ht : 0 ≤ t)
    (hu : nonnegFenchelConjugate f u < ⊤) :
    t * u - nonnegFenchelConjugateReal f u ≤ f t := by
  linarith [sub_le_nonnegFenchelConjugateReal ht hu]

/-- **Half-line Fenchel–Young inequality (additive form)**: whenever `t ≥ 0` and
`nonnegFenchelConjugate f u < ⊤`, `t * u ≤ f t + nonnegFenchelConjugateReal f u`. -/
theorem mul_le_add_nonnegFenchelConjugateReal {f : ℝ → ℝ} {t u : ℝ} (ht : 0 ≤ t)
    (hu : nonnegFenchelConjugate f u < ⊤) :
    t * u ≤ f t + nonnegFenchelConjugateReal f u := by
  linarith [sub_le_nonnegFenchelConjugateReal ht hu]

/-- `nonnegFenchelConjugateReal f` is convex on `{u : ℝ | nonnegFenchelConjugate f u < ⊤}`. -/
theorem convexOn_nonnegFenchelConjugateReal (f : ℝ → ℝ) :
    ConvexOn ℝ {u : ℝ | nonnegFenchelConjugate f u < ⊤} (nonnegFenchelConjugateReal f) := by
  have hbd {u₁ u₂ a b : ℝ} (hu₁ : nonnegFenchelConjugate f u₁ < ⊤)
      (hu₂ : nonnegFenchelConjugate f u₂ < ⊤) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      nonnegFenchelConjugate f (a • u₁ + b • u₂) ≤
        ((a * nonnegFenchelConjugateReal f u₁ +
          b * nonnegFenchelConjugateReal f u₂ : ℝ) : EReal) := by
    refine nonnegFenchelConjugate_le_iff.mpr fun t ht ↦ EReal.coe_le_coe_iff.mpr ?_
    have h1 := sub_le_nonnegFenchelConjugateReal ht hu₁
    have h2 := sub_le_nonnegFenchelConjugateReal ht hu₂
    rw [show t * (a • u₁ + b • u₂) - f t = a * (t * u₁ - f t) + b * (t * u₂ - f t) by
      simp only [smul_eq_mul]; linear_combination f t * hab]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hdom : Convex ℝ {u : ℝ | nonnegFenchelConjugate f u < ⊤} :=
    fun _ hu₁ _ hu₂ _ _ ha hb hab ↦
      Set.mem_ofPred_eq.mpr ((hbd hu₁ hu₂ ha hb hab).trans_lt (EReal.coe_lt_top _))
  refine ⟨hdom, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
  have hu_comb := hdom hu₁ hu₂ ha hb hab
  have hle := hbd hu₁ hu₂ ha hb hab
  rw [← EReal.coe_toReal hu_comb.ne (nonnegFenchelConjugate_ne_bot f _), EReal.coe_le_coe_iff]
    at hle
  simpa [smul_eq_mul, nonnegFenchelConjugateReal_apply] using hle

end Conjugate

/-! ### Differentiable convex attainment and closed-form half-line conjugates -/

section Attainment

/-- **Convex supporting-slope inequality on `[0, ∞)`**: if `f` is convex on `[0, ∞)` and admits
within-set derivative `f'r` on `[0, ∞)` at `r ≥ 0`, then `t * f'r - f t ≤ r * f'r - f r` for all
`t ≥ 0`. -/
theorem convexOn_mul_sub_le_of_hasDerivWithinAt {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {r f'r : ℝ} (hr : 0 ≤ r) (hd : HasDerivWithinAt f f'r (Set.Ici 0) r) {t : ℝ} (ht : 0 ≤ t) :
    t * f'r - f t ≤ r * f'r - f r := by
  let γ : ℝ → ℝ := fun θ ↦ (1 - θ) * r + θ * t
  have hγ0 : γ 0 = r := by simp [γ]
  have hmaps : Set.MapsTo γ (Set.Ioc 0 1) (Set.Ici 0) := fun θ hθ ↦ by
    have := sub_nonneg.mpr hθ.2; have := hθ.1.le; change 0 ≤ (1 - θ) * r + θ * t; positivity
  have hγ_deriv : HasDerivWithinAt γ (t - r) (Set.Ioc 0 1) 0 := by
    have h : HasDerivAt (fun θ : ℝ ↦ r + θ * (t - r)) (t - r) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (t - r) |>.const_add r
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ ?_)).hasDerivWithinAt
    dsimp [γ]; ring
  have hcomp : HasDerivWithinAt (f ∘ γ) (f'r * (t - r)) (Set.Ioi 0) 0 :=
    ((hγ0.symm ▸ hd).comp 0 hγ_deriv hmaps).mono_of_mem_nhdsWithin (Ioc_mem_nhdsGT zero_lt_one)
  have hslope : Tendsto (slope (f ∘ γ) 0) (𝓝[>] 0) (𝓝 (f'r * (t - r))) := by
    simpa [Set.sdiff_singleton_eq_self (show (0 : ℝ) ∉ Set.Ioi 0 by simp)] using
      hasDerivWithinAt_iff_tendsto_slope.mp hcomp
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), slope (f ∘ γ) 0 θ ≤ f t - f r := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with θ hθ
    have hcvx := hf.2 hr ht (sub_nonneg.mpr hθ.2) hθ.1.le (sub_add_cancel 1 θ)
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, hγ0, sub_zero]
    simp only [smul_eq_mul] at hcvx
    exact (div_le_iff₀ hθ.1).mpr (by dsimp [γ]; linarith)
  linarith [le_of_tendsto hslope hev]

/-- Under `ConvexOn ℝ (Set.Ici 0) f` and `HasDerivWithinAt f f'r (Set.Ici 0) r` (`r ≥ 0`),
`{t * f'r - f t | t ≥ 0}` is bounded above. -/
theorem bddAbove_mul_sub_of_hasDerivWithinAt {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {r f'r : ℝ} (hr : 0 ≤ r) (hd : HasDerivWithinAt f f'r (Set.Ici 0) r) :
    BddAbove ((fun t : ℝ ↦ t * f'r - f t) '' Set.Ici 0) :=
  ⟨r * f'r - f r, by
    rintro _ ⟨t, ht, rfl⟩; exact convexOn_mul_sub_le_of_hasDerivWithinAt hf hr hd ht⟩

/-- **Exact `EReal` conjugate evaluation at a within-set derivative** on `[0, ∞)`. -/
theorem nonnegFenchelConjugate_of_hasDerivWithinAt {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {r f'r : ℝ} (hr : 0 ≤ r) (hd : HasDerivWithinAt f f'r (Set.Ici 0) r) :
    nonnegFenchelConjugate f f'r = ((r * f'r - f r : ℝ) : EReal) :=
  le_antisymm (nonnegFenchelConjugate_le_iff.mpr fun _ ht ↦
    EReal.coe_le_coe_iff.mpr (convexOn_mul_sub_le_of_hasDerivWithinAt hf hr hd ht))
    (le_nonnegFenchelConjugate f hr f'r)

/-- Finiteness `nonnegFenchelConjugate f f'r < ⊤` at a within-set derivative on `[0, ∞)`. -/
theorem nonnegFenchelConjugate_lt_top_of_hasDerivWithinAt {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) {r f'r : ℝ} (hr : 0 ≤ r)
    (hd : HasDerivWithinAt f f'r (Set.Ici 0) r) :
    nonnegFenchelConjugate f f'r < ⊤ := by
  rw [nonnegFenchelConjugate_of_hasDerivWithinAt hf hr hd]; exact EReal.coe_lt_top _

/-- **Real half-line conjugate evaluation at a within-set derivative** on `[0, ∞)`. -/
theorem nonnegFenchelConjugateReal_of_hasDerivWithinAt {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) {r f'r : ℝ} (hr : 0 ≤ r)
    (hd : HasDerivWithinAt f f'r (Set.Ici 0) r) :
    nonnegFenchelConjugateReal f f'r = r * f'r - f r := by
  rw [nonnegFenchelConjugateReal_apply, nonnegFenchelConjugate_of_hasDerivWithinAt hf hr hd,
    EReal.toReal_coe]

/-- **Legendre inversion identity at a within-set derivative** on `[0, ∞)`. -/
theorem mul_sub_nonnegFenchelConjugateReal_of_hasDerivWithinAt {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) {r f'r : ℝ} (hr : 0 ≤ r)
    (hd : HasDerivWithinAt f f'r (Set.Ici 0) r) :
    r * f'r - nonnegFenchelConjugateReal f f'r = f r := by
  rw [nonnegFenchelConjugateReal_of_hasDerivWithinAt hf hr hd]; ring

/-- Exact real conjugate identity `nonnegFenchelConjugateReal f (deriv f r) = r * deriv f r - f r`
when `f` is convex on `[0, ∞)` and differentiable at `r ≥ 0`. -/
theorem nonnegFenchelConjugateReal_deriv_eq {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {r : ℝ} (hr : 0 ≤ r) (hd : DifferentiableAt ℝ f r) :
    nonnegFenchelConjugateReal f (deriv f r) = r * deriv f r - f r :=
  nonnegFenchelConjugateReal_of_hasDerivWithinAt hf hr hd.hasDerivAt.hasDerivWithinAt

/-- Exact Legendre inversion `r * deriv f r - nonnegFenchelConjugateReal f (deriv f r) = f r`
when `f` is convex on `[0, ∞)` and differentiable at `r ≥ 0`. -/
theorem sub_nonnegFenchelConjugateReal_deriv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {r : ℝ} (hr : 0 ≤ r) (hd : DifferentiableAt ℝ f r) :
    r * deriv f r - nonnegFenchelConjugateReal f (deriv f r) = f r :=
  mul_sub_nonnegFenchelConjugateReal_of_hasDerivWithinAt hf hr hd.hasDerivAt.hasDerivWithinAt

/-- Closed-form `EReal` half-line conjugate of `t ↦ (t - 1) ^ 2 / 2`. -/
theorem nonnegFenchelConjugate_sub_one_sq_div_two (u : ℝ) :
    nonnegFenchelConjugate (fun t : ℝ ↦ (t - 1) ^ 2 / 2) u =
      (((max (u + 1) 0) ^ 2 / 2 - 1 / 2 : ℝ) : EReal) := by
  apply le_antisymm
  · refine nonnegFenchelConjugate_le_iff.mpr fun t ht ↦ EReal.coe_le_coe_iff.mpr ?_
    rcases le_total (u + 1) 0 with hle | hge
    · rw [max_eq_right hle]
      nlinarith [mul_nonneg ht (neg_nonneg.mpr hle), sq_nonneg t]
    · rw [max_eq_left hge]; nlinarith [sq_nonneg (t - (u + 1))]
  · rcases le_total (u + 1) 0 with hle | hge
    · rw [max_eq_right hle]
      exact (EReal.coe_le_coe_iff.mpr (by ring_nf; exact le_rfl)).trans
        (le_nonnegFenchelConjugate (fun t : ℝ ↦ (t - 1) ^ 2 / 2) le_rfl u)
    · rw [max_eq_left hge]
      exact (EReal.coe_le_coe_iff.mpr (by ring_nf; exact le_rfl)).trans
        (le_nonnegFenchelConjugate (fun t : ℝ ↦ (t - 1) ^ 2 / 2) hge u)

/-- Closed-form real half-line conjugate of `t ↦ (t - 1) ^ 2 / 2`. -/
theorem nonnegFenchelConjugateReal_sub_one_sq_div_two (u : ℝ) :
    nonnegFenchelConjugateReal (fun t : ℝ ↦ (t - 1) ^ 2 / 2) u =
      (max (u + 1) 0) ^ 2 / 2 - 1 / 2 := by
  rw [nonnegFenchelConjugateReal_apply, nonnegFenchelConjugate_sub_one_sq_div_two,
    EReal.toReal_coe]

/-- On `u ≥ -1`, the conjugate of `t ↦ (t - 1) ^ 2 / 2` simplifies to `u ^ 2 / 2 + u`. -/
theorem nonnegFenchelConjugateReal_sub_one_sq_div_two_of_ge {u : ℝ} (hu : -1 ≤ u) :
    nonnegFenchelConjugateReal (fun t : ℝ ↦ (t - 1) ^ 2 / 2) u = u ^ 2 / 2 + u := by
  rw [nonnegFenchelConjugateReal_sub_one_sq_div_two, max_eq_left (by linarith)]; ring

/-- Closed-form `EReal` half-line conjugate of the KL generator `t ↦ t * Real.log t`. -/
theorem nonnegFenchelConjugate_mul_log (u : ℝ) :
    nonnegFenchelConjugate (fun t : ℝ ↦ t * Real.log t) u = ((Real.exp (u - 1) : ℝ) : EReal) := by
  apply le_antisymm
  · refine nonnegFenchelConjugate_le_iff.mpr fun t ht ↦ EReal.coe_le_coe_iff.mpr ?_
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp [(Real.exp_pos (u - 1)).le]
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (u - 1)) hpos)
      rw [Real.log_div (Real.exp_pos (u - 1)).ne' hpos.ne', Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hdiv : t * (Real.exp (u - 1) / t - 1) = Real.exp (u - 1) - t := by
        field_simp [hpos.ne']
      linarith
  · refine (EReal.coe_le_coe_iff.mpr (le_of_eq (by rw [Real.log_exp]; ring))).trans
      (le_nonnegFenchelConjugate (fun t : ℝ ↦ t * Real.log t) (Real.exp_pos (u - 1)).le u)

/-- Closed-form real half-line conjugate of the KL generator `t ↦ t * Real.log t`. -/
theorem nonnegFenchelConjugateReal_mul_log (u : ℝ) :
    nonnegFenchelConjugateReal (fun t : ℝ ↦ t * Real.log t) u = Real.exp (u - 1) := by
  rw [nonnegFenchelConjugateReal_apply, nonnegFenchelConjugate_mul_log, EReal.toReal_coe]

end Attainment

/-! ### Weak variational bound, unshifted integral bridge, and strong variational duality -/

section VariationalDuality

variable {α : Type*} [MeasurableSpace α]

/-- Admissible dual function class for the Broniatowski–Keziou variational representation of
`fDiv f P Q`. -/
def fDivDualDomain (f : ℝ → ℝ) (P Q : Measure α) : Set (α → ℝ) :=
  {g : α → ℝ | Integrable g P ∧ Integrable (fun x ↦ nonnegFenchelConjugateReal f (g x)) Q ∧
    ∀ᵐ x ∂Q, nonnegFenchelConjugate f (g x) < ⊤}

/-- Definitional formula for `fDivDualDomain`. -/
theorem fDivDualDomain_def (f : ℝ → ℝ) (P Q : Measure α) :
    fDivDualDomain f P Q = {g : α → ℝ | Integrable g P ∧
      Integrable (fun x ↦ nonnegFenchelConjugateReal f (g x)) Q ∧
      ∀ᵐ x ∂Q, nonnegFenchelConjugate f (g x) < ⊤} := by rfl

/-- Membership characterization for `fDivDualDomain`. -/
@[simp, grind =]
theorem mem_fDivDualDomain_iff {f : ℝ → ℝ} {P Q : Measure α} {g : α → ℝ} :
    g ∈ fDivDualDomain f P Q ↔ Integrable g P ∧
      Integrable (fun x ↦ nonnegFenchelConjugateReal f (g x)) Q ∧
      ∀ᵐ x ∂Q, nonnegFenchelConjugate f (g x) < ⊤ := by rfl

/-- For any `f` convex on `[0, ∞)` and finite measures `P, Q`, `fDivDualDomain f P Q` is
nonempty. -/
theorem nonempty_fDivDualDomain {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (fDivDualDomain f P Q).Nonempty := by
  let a : ℝ := derivWithin f (Set.Ioi 1) 1
  have h1_int : (1 : ℝ) ∈ interior (Set.Ici (0 : ℝ)) := by simp
  have hsup : ∀ t ≥ 0, t * a - f t ≤ a - f 1 := fun t ht ↦ by
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · have h1 := hf.slope_le_leftDeriv_of_mem_interior ht h1_int hlt
      rw [slope_def_field] at h1
      have hsl : (f 1 - f t) / (1 - t) ≤ a :=
        h1.trans (hf.leftDeriv_le_rightDeriv_of_mem_interior h1_int)
      have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hlt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul; linarith
    · linarith
    · have hsl := hf.rightDeriv_le_slope_of_mem_interior h1_int ht hgt
      rw [slope_def_field] at hsl
      have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul; linarith
  have hlt := nonnegFenchelConjugate_lt_top_iff_bddAbove.mpr
    ⟨a - f 1, by rintro _ ⟨t, ht, rfl⟩; exact hsup t ht⟩
  exact ⟨fun _ ↦ a, integrable_const a, integrable_const _, Eventually.of_forall fun _ ↦ hlt⟩

private lemma integrable_rnDeriv_mul_of_ac {P Q : Measure α} [SigmaFinite P] [SigmaFinite Q]
    (hPQ : P ≪ Q) {g : α → ℝ} (hg : Integrable g P) :
    Integrable (fun x ↦ (P.rnDeriv Q x).toReal * g x) Q := by
  have hg' : Integrable g (Q.withDensity (P.rnDeriv Q)) := by
    rwa [Measure.withDensity_rnDeriv_eq P Q hPQ]
  simpa [smul_eq_mul] using (integrable_withDensity_iff_integrable_smul'
    (P.measurable_rnDeriv Q) (P.rnDeriv_lt_top Q)).mp hg'

private lemma integral_rnDeriv_mul_eq {P Q : Measure α} [SigmaFinite P] [SigmaFinite Q]
    (hPQ : P ≪ Q) (g : α → ℝ) : ∫ x, (P.rnDeriv Q x).toReal * g x ∂Q = ∫ x, g x ∂P := by
  simpa [smul_eq_mul] using MeasureTheory.integral_rnDeriv_smul hPQ (f := g)

private lemma measurable_comp_rnDeriv_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (P Q : Measure α) : Measurable (fun x ↦ f ((P.rnDeriv Q x).toReal)) := by
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by simpa using hf.continuousOn_interior
  have hm := hf_cont.measurable_piecewise (g := fun _ ↦ f 0) continuousOn_const measurableSet_Ioi
  have hfun : (fun x ↦ f ((P.rnDeriv Q x).toReal)) =
      ((Set.Ioi (0 : ℝ)).piecewise f (fun _ ↦ f 0)) ∘ fun x ↦ (P.rnDeriv Q x).toReal := by
    ext x; rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P.rnDeriv Q x)) with hx0 | hpos
    · simp [Function.comp_apply, Set.piecewise, ← hx0]
    · simp [Function.comp_apply, Set.piecewise, hpos]
  rw [hfun]; exact hm.comp ((P.measurable_rnDeriv Q).ennreal_toReal)

private lemma fDivShifted_eq_ofReal_and_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {a : ℝ}
    (ha : ∀ t > 0, a * (t - 1) ≤ f t) {t : ℝ} (ht : 0 ≤ t) :
    fDivShifted f a t = ENNReal.ofReal (f t - a * (t - 1)) ∧ 0 ≤ f t - a * (t - 1) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have ht1 : Tendsto (fDivShifted f a) (𝓝[>] 0) (𝓝 (fDivShifted f a 0)) :=
      ((continuousOn_fDivShifted hf hf1 ha) 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hlin : Tendsto (fun s : ℝ ↦ a * (s - 1)) (𝓝[>] 0) (𝓝 (a * (0 - 1))) :=
      (((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
        (x := 0)).tendsto).mono_left nhdsWithin_le_nhds
    have hsub := hcont0.sub hlin
    have hev : fDivShifted f a =ᶠ[𝓝[>] 0] fun s : ℝ ↦ ENNReal.ofReal (f s - a * (s - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs using fDivShifted_of_pos f a hs
    exact ⟨tendsto_nhds_unique (ht1.congr' hev) ((ENNReal.continuous_ofReal.tendsto _).comp hsub),
      ge_of_tendsto hsub (eventually_nhdsWithin_of_forall fun s hs ↦ sub_nonneg.mpr (ha s hs))⟩
  · exact ⟨fDivShifted_of_pos f a hpos, sub_nonneg.mpr (ha t hpos)⟩

private lemma integrable_and_integral_subgrad_rnDeriv_eq_zero (a : ℝ)
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    Integrable (fun x ↦ a * ((P.rnDeriv Q x).toReal - 1)) Q ∧
      ∫ x, a * ((P.rnDeriv Q x).toReal - 1) ∂Q = 0 := by
  refine ⟨((Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q)).sub
    (integrable_const 1)).const_mul a, ?_⟩
  rw [integral_const_mul, integral_sub Measure.integrable_toReal_rnDeriv (integrable_const 1),
    Measure.integral_toReal_rnDeriv hPQ, probReal_univ, integral_const, probReal_univ,
    smul_eq_mul, mul_one, sub_self, mul_zero]

/-- **Weak variational inequality (Radon–Nikodym form)**: if `P ≪ Q` are `σ`-finite measures,
`g ∈ fDivDualDomain f P Q`, and `x ↦ f ((P.rnDeriv Q x).toReal)` is `Q`-integrable, then
`∫ x, g x ∂P - ∫ x, nonnegFenchelConjugateReal f (g x) ∂Q` is at most
`∫ x, f ((P.rnDeriv Q x).toReal) ∂Q`. -/
theorem integral_sub_nonnegFenchelConjugateReal_le_integral_rnDeriv {f : ℝ → ℝ}
    {P Q : Measure α} [SigmaFinite P] [SigmaFinite Q] (hPQ : P ≪ Q) {g : α → ℝ}
    (hg_P : Integrable g P) (hg_Q : Integrable (fun x ↦ nonnegFenchelConjugateReal f (g x)) Q)
    (hf_int : Integrable (fun x ↦ f ((P.rnDeriv Q x).toReal)) Q)
    (hfin : ∀ᵐ x ∂Q, nonnegFenchelConjugate f (g x) < ⊤) :
    ∫ x, g x ∂P - ∫ x, nonnegFenchelConjugateReal f (g x) ∂Q ≤
      ∫ x, f ((P.rnDeriv Q x).toReal) ∂Q := by
  have hrg_int := integrable_rnDeriv_mul_of_ac hPQ hg_P
  rw [← integral_rnDeriv_mul_eq hPQ g, ← integral_sub hrg_int hg_Q]
  refine integral_mono_ae (hrg_int.sub hg_Q) hf_int ?_
  filter_upwards [hfin] with x hx using
    mul_sub_nonnegFenchelConjugateReal_le ENNReal.toReal_nonneg hx

/-- For probability measures `P ≪ Q` and right-continuous convex `f` on `(0, ∞)` with `f 1 = 0`,
`x ↦ f ((P.rnDeriv Q x).toReal)` is `Q`-integrable iff `fDiv f P Q ≠ ⊤`. -/
theorem integrable_rnDeriv_iff_fDiv_ne_top {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    Integrable (fun x ↦ f ((P.rnDeriv Q x).toReal)) Q ↔ fDiv f P Q ≠ ⊤ := by
  set a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  have hpt := fun x ↦ fDivShifted_eq_ofReal_and_nonneg hf hf1 hcont0 ha
    (ENNReal.toReal_nonneg (a := P.rnDeriv Q x))
  have haff_int := (integrable_and_integral_subgrad_rnDeriv_eq_zero a hPQ).1
  have hm_sh : Measurable (fun x ↦ f ((P.rnDeriv Q x).toReal) -
      a * ((P.rnDeriv Q x).toReal - 1)) :=
    (measurable_comp_rnDeriv_of_convexOn hf P Q).sub
      (((P.measurable_rnDeriv Q).ennreal_toReal.sub measurable_const).const_mul a)
  rw [fDiv_eq_lintegral_of_subgrad hf hf1 ha hPQ, lintegral_congr fun x ↦ (hpt x).1,
    show (fun x ↦ ENNReal.ofReal (f ((P.rnDeriv Q x).toReal) -
        a * ((P.rnDeriv Q x).toReal - 1))) =
      fun x ↦ ‖f ((P.rnDeriv Q x).toReal) - a * ((P.rnDeriv Q x).toReal - 1)‖ₑ from by
      ext x; rw [← ofReal_norm, Real.norm_of_nonneg (hpt x).2]]
  refine ⟨fun hf_int ↦ ne_of_lt (hf_int.sub haff_int).2, fun hne_top ↦ ?_⟩
  have hsh_int : Integrable (fun x ↦ f ((P.rnDeriv Q x).toReal) -
      a * ((P.rnDeriv Q x).toReal - 1)) Q :=
    ⟨hm_sh.aestronglyMeasurable, lt_top_iff_ne_top.mpr hne_top⟩
  exact (hsh_int.add haff_int).congr (Eventually.of_forall fun _ ↦ by simp)

/-- **Unshifted Bochner integral formula for `fDiv`** under `Q`-integrability. -/
theorem fDiv_eq_ofReal_integral_rnDeriv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hf_int : Integrable (fun x ↦ f ((P.rnDeriv Q x).toReal)) Q) :
    fDiv f P Q = ENNReal.ofReal (∫ x, f ((P.rnDeriv Q x).toReal) ∂Q) := by
  set a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  have hpt := fun x ↦ fDivShifted_eq_ofReal_and_nonneg hf hf1 hcont0 ha
    (ENNReal.toReal_nonneg (a := P.rnDeriv Q x))
  obtain ⟨haff_int, haff_zero⟩ := integrable_and_integral_subgrad_rnDeriv_eq_zero a hPQ
  have hsub_int : Integrable (fun x ↦ f ((P.rnDeriv Q x).toReal) -
      a * ((P.rnDeriv Q x).toReal - 1)) Q := hf_int.sub haff_int
  rw [fDiv_eq_lintegral_of_subgrad hf hf1 ha hPQ, lintegral_congr fun x ↦ (hpt x).1,
    ← ofReal_integral_eq_lintegral_ofReal hsub_int (Eventually.of_forall fun x ↦ (hpt x).2),
    integral_sub hf_int haff_int, haff_zero, sub_zero]

/-- **Real `fDiv` integral bridge**: under `Q`-integrability,
`(fDiv f P Q).toReal = ∫ x, f ((P.rnDeriv Q x).toReal) ∂Q`. -/
theorem toReal_fDiv_eq_integral_rnDeriv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hf_int : Integrable (fun x ↦ f ((P.rnDeriv Q x).toReal)) Q) :
    (fDiv f P Q).toReal = ∫ x, f ((P.rnDeriv Q x).toReal) ∂Q := by
  set a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  have hnn : (0 : α → ℝ) ≤ fun x ↦ f ((P.rnDeriv Q x).toReal) -
      a * ((P.rnDeriv Q x).toReal - 1) := fun x ↦
    (fDivShifted_eq_ofReal_and_nonneg hf hf1 hcont0 ha ENNReal.toReal_nonneg).2
  obtain ⟨haff_int, haff_zero⟩ := integrable_and_integral_subgrad_rnDeriv_eq_zero a hPQ
  have hint_nn : 0 ≤ ∫ x, f ((P.rnDeriv Q x).toReal) ∂Q := by
    have hsub := integral_nonneg (μ := Q) hnn
    rwa [integral_sub hf_int haff_int, haff_zero, sub_zero] at hsub
  rw [fDiv_eq_ofReal_integral_rnDeriv hf hf1 hcont0 hPQ hf_int, ENNReal.toReal_ofReal hint_nn]

/-- Direct nonnegative generator specialization via `fDiv_eq_lintegral_of_nonneg`. -/
theorem toReal_fDiv_eq_integral_rnDeriv_of_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hnonneg : ∀ t > 0, 0 ≤ f t) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hf_int : Integrable (fun x ↦ f ((P.rnDeriv Q x).toReal)) Q) :
    (fDiv f P Q).toReal = ∫ x, f ((P.rnDeriv Q x).toReal) ∂Q := by
  have h0 : 0 ≤ f 0 := ge_of_tendsto hcont0 (eventually_nhdsWithin_of_forall hnonneg)
  have hnn : (0 : α → ℝ) ≤ fun x ↦ f ((P.rnDeriv Q x).toReal) := fun x ↦ by
    change 0 ≤ f ((P.rnDeriv Q x).toReal)
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P.rnDeriv Q x)) with hx0 | hpos
    · rwa [← hx0]
    · exact hnonneg _ hpos
  rw [fDiv_eq_lintegral_of_nonneg hf hf1 hnonneg hcont0 hPQ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hnn),
    ENNReal.toReal_ofReal (integral_nonneg (μ := Q) hnn)]

/-- **Weak variational bound for `(fDiv f P Q).toReal`** over `g ∈ fDivDualDomain f P Q`. -/
theorem integral_sub_nonnegFenchelConjugateReal_le_toReal_fDiv {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hfin_div : fDiv f P Q ≠ ⊤) {g : α → ℝ} (hg : g ∈ fDivDualDomain f P Q) :
    ∫ x, g x ∂P - ∫ x, nonnegFenchelConjugateReal f (g x) ∂Q ≤ (fDiv f P Q).toReal := by
  have hf_int := (integrable_rnDeriv_iff_fDiv_ne_top hf hf1 hcont0 hPQ).mpr hfin_div
  rw [toReal_fDiv_eq_integral_rnDeriv hf hf1 hcont0 hPQ hf_int]
  exact integral_sub_nonnegFenchelConjugateReal_le_integral_rnDeriv hPQ hg.1 hg.2.1 hf_int hg.2.2

/-- **Unconditional `ℝ≥0∞` variational bound** valid without `P ≪ Q` or finiteness of `fDiv`. -/
theorem ofReal_integral_sub_nonnegFenchelConjugateReal_le_fDiv {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : g ∈ fDivDualDomain f P Q) :
    ENNReal.ofReal (∫ x, g x ∂P - ∫ x, nonnegFenchelConjugateReal f (g x) ∂Q) ≤ fDiv f P Q := by
  by_cases hPQ : P ≪ Q; swap
  · rw [fDiv_of_not_ac f hPQ]; exact le_top
  by_cases hfin_div : fDiv f P Q = ⊤
  · rw [hfin_div]; exact le_top
  have hf_int := (integrable_rnDeriv_iff_fDiv_ne_top hf hf1 hcont0 hPQ).mpr hfin_div
  rw [fDiv_eq_ofReal_integral_rnDeriv hf hf1 hcont0 hPQ hf_int]
  exact ENNReal.ofReal_le_ofReal
    (integral_sub_nonnegFenchelConjugateReal_le_integral_rnDeriv hPQ hg.1 hg.2.1 hf_int hg.2.2)

/-- Membership `x ↦ deriv f ((P.rnDeriv Q x).toReal) ∈ fDivDualDomain f P Q` under `Q`-a.e.
within-set differentiability. -/
theorem deriv_rnDeriv_mem_fDivDualDomain {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {P Q : Measure α} (hd : ∀ᵐ x ∂Q, HasDerivWithinAt f
      (deriv f ((P.rnDeriv Q x).toReal)) (Set.Ici 0) ((P.rnDeriv Q x).toReal))
    (hg_P : Integrable (fun x ↦ deriv f ((P.rnDeriv Q x).toReal)) P)
    (hg_Q : Integrable (fun x ↦ nonnegFenchelConjugateReal f
      (deriv f ((P.rnDeriv Q x).toReal))) Q) :
    (fun x ↦ deriv f ((P.rnDeriv Q x).toReal)) ∈ fDivDualDomain f P Q := by
  refine ⟨hg_P, hg_Q, ?_⟩
  filter_upwards [hd] with x hx using
    nonnegFenchelConjugate_lt_top_of_hasDerivWithinAt hf ENNReal.toReal_nonneg hx

/-- **Exact variational attainment (Radon–Nikodym form)** at `g*(x) = deriv f (r(x))`. -/
theorem integral_deriv_rnDeriv_sub_nonnegFenchelConjugateReal {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) {P Q : Measure α} [SigmaFinite P] [SigmaFinite Q]
    (hPQ : P ≪ Q) (hd : ∀ᵐ x ∂Q, HasDerivWithinAt f
      (deriv f ((P.rnDeriv Q x).toReal)) (Set.Ici 0) ((P.rnDeriv Q x).toReal))
    (hg_P : Integrable (fun x ↦ deriv f ((P.rnDeriv Q x).toReal)) P)
    (hg_Q : Integrable (fun x ↦ nonnegFenchelConjugateReal f
      (deriv f ((P.rnDeriv Q x).toReal))) Q) :
    Integrable (fun x ↦ f ((P.rnDeriv Q x).toReal)) Q ∧
      ∫ x, deriv f ((P.rnDeriv Q x).toReal) ∂P -
          ∫ x, nonnegFenchelConjugateReal f (deriv f ((P.rnDeriv Q x).toReal)) ∂Q =
        ∫ x, f ((P.rnDeriv Q x).toReal) ∂Q := by
  have hrg_int := integrable_rnDeriv_mul_of_ac hPQ hg_P
  have hae_eq : (fun x ↦ (P.rnDeriv Q x).toReal * deriv f ((P.rnDeriv Q x).toReal) -
      nonnegFenchelConjugateReal f (deriv f ((P.rnDeriv Q x).toReal))) =ᵐ[Q]
      fun x ↦ f ((P.rnDeriv Q x).toReal) := by
    filter_upwards [hd] with x hx using
      mul_sub_nonnegFenchelConjugateReal_of_hasDerivWithinAt hf ENNReal.toReal_nonneg hx
  refine ⟨(hrg_int.sub hg_Q).congr hae_eq, ?_⟩
  rw [← integral_rnDeriv_mul_eq hPQ, ← integral_sub hrg_int hg_Q]
  exact integral_congr_ae hae_eq

/-- **Exact variational attainment for `(fDiv f P Q).toReal`** at `g*(x) = deriv f (r(x))`. -/
theorem integral_deriv_rnDeriv_sub_nonnegFenchelConjugateReal_eq_toReal_fDiv {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hd : ∀ᵐ x ∂Q, HasDerivWithinAt f
      (deriv f ((P.rnDeriv Q x).toReal)) (Set.Ici 0) ((P.rnDeriv Q x).toReal))
    (hg_P : Integrable (fun x ↦ deriv f ((P.rnDeriv Q x).toReal)) P)
    (hg_Q : Integrable (fun x ↦ nonnegFenchelConjugateReal f
      (deriv f ((P.rnDeriv Q x).toReal))) Q) :
    fDiv f P Q ≠ ⊤ ∧
      ∫ x, deriv f ((P.rnDeriv Q x).toReal) ∂P -
          ∫ x, nonnegFenchelConjugateReal f (deriv f ((P.rnDeriv Q x).toReal)) ∂Q =
        (fDiv f P Q).toReal := by
  have hf_Ioi := hf.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  obtain ⟨hf_int, heq⟩ :=
    integral_deriv_rnDeriv_sub_nonnegFenchelConjugateReal hf hPQ hd hg_P hg_Q
  exact ⟨(integrable_rnDeriv_iff_fDiv_ne_top hf_Ioi hf1 hcont0 hPQ).mp hf_int,
    heq.trans (toReal_fDiv_eq_integral_rnDeriv hf_Ioi hf1 hcont0 hPQ hf_int).symm⟩

/-- **`IsGreatest` variational characterization (Radon–Nikodym form)** over `fDivDualDomain`. -/
theorem isGreatest_fDivDualDomain_integral_rnDeriv {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) {P Q : Measure α} [SigmaFinite P] [SigmaFinite Q]
    (hPQ : P ≪ Q) (hd : ∀ᵐ x ∂Q, HasDerivWithinAt f
      (deriv f ((P.rnDeriv Q x).toReal)) (Set.Ici 0) ((P.rnDeriv Q x).toReal))
    (hg_P : Integrable (fun x ↦ deriv f ((P.rnDeriv Q x).toReal)) P)
    (hg_Q : Integrable (fun x ↦ nonnegFenchelConjugateReal f
      (deriv f ((P.rnDeriv Q x).toReal))) Q) :
    IsGreatest ((fun g : α → ℝ ↦ ∫ x, g x ∂P - ∫ x, nonnegFenchelConjugateReal f (g x) ∂Q) ''
      fDivDualDomain f P Q) (∫ x, f ((P.rnDeriv Q x).toReal) ∂Q) := by
  obtain ⟨hf_int, heq⟩ :=
    integral_deriv_rnDeriv_sub_nonnegFenchelConjugateReal hf hPQ hd hg_P hg_Q
  refine ⟨⟨_, deriv_rnDeriv_mem_fDivDualDomain hf hd hg_P hg_Q, heq⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact integral_sub_nonnegFenchelConjugateReal_le_integral_rnDeriv hPQ hg.1 hg.2.1 hf_int hg.2.2

/-- **`IsGreatest` variational characterization of `(fDiv f P Q).toReal`** over
`fDivDualDomain`. -/
theorem isGreatest_fDivDualDomain_toReal_fDiv {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hd : ∀ᵐ x ∂Q, HasDerivWithinAt f
      (deriv f ((P.rnDeriv Q x).toReal)) (Set.Ici 0) ((P.rnDeriv Q x).toReal))
    (hg_P : Integrable (fun x ↦ deriv f ((P.rnDeriv Q x).toReal)) P)
    (hg_Q : Integrable (fun x ↦ nonnegFenchelConjugateReal f
      (deriv f ((P.rnDeriv Q x).toReal))) Q) :
    IsGreatest ((fun g : α → ℝ ↦ ∫ x, g x ∂P - ∫ x, nonnegFenchelConjugateReal f (g x) ∂Q) ''
      fDivDualDomain f P Q) ((fDiv f P Q).toReal) := by
  have hf_Ioi := hf.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  obtain ⟨hf_int, _⟩ := integral_deriv_rnDeriv_sub_nonnegFenchelConjugateReal hf hPQ hd hg_P hg_Q
  rw [toReal_fDiv_eq_integral_rnDeriv hf_Ioi hf1 hcont0 hPQ hf_int]
  exact isGreatest_fDivDualDomain_integral_rnDeriv hf hPQ hd hg_P hg_Q

/-- **`sSup` variational representation of `(fDiv f P Q).toReal`** over `fDivDualDomain`. -/
theorem sSup_fDivDualDomain_eq_toReal_fDiv {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hd : ∀ᵐ x ∂Q, HasDerivWithinAt f
      (deriv f ((P.rnDeriv Q x).toReal)) (Set.Ici 0) ((P.rnDeriv Q x).toReal))
    (hg_P : Integrable (fun x ↦ deriv f ((P.rnDeriv Q x).toReal)) P)
    (hg_Q : Integrable (fun x ↦ nonnegFenchelConjugateReal f
      (deriv f ((P.rnDeriv Q x).toReal))) Q) :
    sSup ((fun g : α → ℝ ↦ ∫ x, g x ∂P - ∫ x, nonnegFenchelConjugateReal f (g x) ∂Q) ''
      fDivDualDomain f P Q) = (fDiv f P Q).toReal :=
  (isGreatest_fDivDualDomain_toReal_fDiv hf hf1 hcont0 hPQ hd hg_P hg_Q).csSup_eq

/-- Clean corollary of `sSup_fDivDualDomain_eq_toReal_fDiv` when `f` is differentiable at every
`t ≥ 0`. -/
theorem sSup_fDivDualDomain_eq_toReal_fDiv_of_differentiable {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hdiff : ∀ t ≥ 0, DifferentiableAt ℝ f t)
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hg_P : Integrable (fun x ↦ deriv f ((P.rnDeriv Q x).toReal)) P)
    (hg_Q : Integrable (fun x ↦ nonnegFenchelConjugateReal f
      (deriv f ((P.rnDeriv Q x).toReal))) Q) :
    sSup ((fun g : α → ℝ ↦ ∫ x, g x ∂P - ∫ x, nonnegFenchelConjugateReal f (g x) ∂Q) ''
      fDivDualDomain f P Q) = (fDiv f P Q).toReal :=
  sSup_fDivDualDomain_eq_toReal_fDiv hf hf1
    ((hdiff 0 le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hPQ
    (Eventually.of_forall fun _ ↦ (hdiff _ ENNReal.toReal_nonneg).hasDerivAt.hasDerivWithinAt)
    hg_P hg_Q

end VariationalDuality

/-! ### Explicit Bernoulli attainment, strict suboptimality, and sharpness witnesses -/

section Witnesses

private lemma bernoulliMeasure_half_singleton (b : Bool) :
    bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ {b} = 1 / 2 := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hreal : (bernoulliMeasure true false q).real {b} = 1 / 2 := by
    cases b
    · rw [bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false)
        (by simp) rfl]; norm_num [q]
    · exact bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true)
        rfl (by simp)
  rw [← ofReal_measureReal (μ := bernoulliMeasure true false q) (s := {b}), hreal,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private lemma convexOn_half_sub_one_sq :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2 / 2) := by
  have hsq : ConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ 2) := Even.convexOn_pow ⟨1, rfl⟩
  have hcomp : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) :=
    ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ by
      simpa [smul_eq_mul, show a * (x - 1) + b * (y - 1) = a * x + b * y - 1 by
        linear_combination -hab] using hsq.2 trivial trivial ha hb hab (x := x - 1) (y := y - 1)⟩
  simpa [div_eq_inv_mul] using hcomp.smul (by positivity : (0 : ℝ) ≤ 2⁻¹)

private lemma deriv_half_sub_one_sq (t : ℝ) : deriv (fun s : ℝ ↦ (s - 1) ^ 2 / 2) t = t - 1 := by
  have h := (((hasDerivAt_id' t).sub_const 1).pow 2).div_const 2
  exact h.deriv.trans (by ring)

/-- **Bernoulli quadratic variational attainment and strict suboptimality witness on `Bool`**: for
`P = Ber(true, false, 3 / 4)`, `Q = Ber(true, false, 1 / 2)`, and `f(t) = (t - 1) ^ 2 / 2`,
`P ≪ Q`, `0 < (fDiv f P Q).toReal = 1 / 8`, `g* = deriv f ∘ rnDeriv` attains the maximum, and
`0 ∈ fDivDualDomain f P Q` is strictly suboptimal. -/
theorem fDiv_half_sub_one_sq_bernoulli_three_quarters_half :
    let P : Measure Bool := bernoulliMeasure true false ⟨3 / 4, by norm_num, by norm_num⟩
    let Q : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2 / 2
    let gStar : Bool → ℝ := fun x ↦ deriv f ((P.rnDeriv Q x).toReal)
    P ≪ Q ∧ fDiv f P Q = 1 / 8 ∧ (fDiv f P Q).toReal = 1 / 8 ∧ 0 < (fDiv f P Q).toReal ∧
      gStar ∈ fDivDualDomain f P Q ∧
      ∫ x, gStar x ∂P - ∫ x, nonnegFenchelConjugateReal f (gStar x) ∂Q = (fDiv f P Q).toReal ∧
      sSup ((fun g : Bool → ℝ ↦ ∫ x, g x ∂P - ∫ x, nonnegFenchelConjugateReal f (g x) ∂Q) ''
        fDivDualDomain f P Q) = (fDiv f P Q).toReal ∧
      (fun _ : Bool ↦ (0 : ℝ)) ∈ fDivDualDomain f P Q ∧ (fun _ : Bool ↦ (0 : ℝ)) ≠ gStar ∧
      ∫ _, (0 : ℝ) ∂P - ∫ _, nonnegFenchelConjugateReal f 0 ∂Q < (fDiv f P Q).toReal := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure Bool := bernoulliMeasure true false p
  let Q : Measure Bool := bernoulliMeasure true false q
  let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2 / 2
  let gStar : Bool → ℝ := fun x ↦ deriv f ((P.rnDeriv Q x).toReal)
  have hQ_pos (b : Bool) : 0 < Q {b} := by
    rw [bernoulliMeasure_half_singleton b]; exact ENNReal.div_pos one_ne_zero (by norm_num)
  have hPQ : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦
    (hQ_pos b).ne'
  have hP_f : P.real {false} = 1 / 4 := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by simp) rfl]; norm_num [p]
  have hP_t : P.real {true} = 3 / 4 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
  have hQ_f : Q.real {false} = 1 / 2 := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false)
      (by simp) rfl]; norm_num [q]
  have hQ_t : Q.real {true} = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)
  have hrn (b : Bool) : (P.rnDeriv Q b).toReal = P.real {b} / Q.real {b} := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hQ_pos b).ne' (measure_ne_top Q {b}),
      ENNReal.toReal_div]; rfl
  have hf_cvx : ConvexOn ℝ (Set.Ici 0) f := convexOn_half_sub_one_sq
  have hdiff : ∀ t ≥ 0, DifferentiableAt ℝ f t := fun t _ ↦ by dsimp [f]; fun_prop
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hdiff 0 le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hfDiv_eq : fDiv f P Q = 1 / 8 := by
    rw [fDiv_eq_lintegral_of_nonneg (hf_cvx.subset Set.Ioi_subset_Ici_self (convex_Ioi 0))
      (by simp [f]) (fun t _ ↦ by dsimp [f]; positivity) hcont0 hPQ, lintegral_fintype,
      Fintype.sum_bool, hrn false, hrn true, hP_f, hQ_f, hP_t, hQ_t,
      bernoulliMeasure_half_singleton false, bernoulliMeasure_half_singleton true]
    dsimp [f]; norm_num [ENNReal.ofReal_div_of_pos]
    rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have htoReal : (fDiv f P Q).toReal = 1 / 8 := by
    rw [hfDiv_eq, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hd : ∀ᵐ x ∂Q, HasDerivWithinAt f
      (deriv f ((P.rnDeriv Q x).toReal)) (Set.Ici 0) ((P.rnDeriv Q x).toReal) :=
    Eventually.of_forall fun _ ↦ (hdiff _ ENNReal.toReal_nonneg).hasDerivAt.hasDerivWithinAt
  have h0_mem : (fun _ : Bool ↦ (0 : ℝ)) ∈ fDivDualDomain f P Q :=
    ⟨integrable_const 0, integrable_const _, Eventually.of_forall fun _ ↦ by
      dsimp [f]; rw [nonnegFenchelConjugate_sub_one_sq_div_two]; exact EReal.coe_lt_top _⟩
  have h0_ne : (fun _ : Bool ↦ (0 : ℝ)) ≠ gStar := fun h ↦ by
    have ht := congr_fun h true; dsimp [gStar, f] at ht
    rw [deriv_half_sub_one_sq, hrn true, hP_t, hQ_t] at ht; norm_num at ht
  have h0_sub :
      ∫ _, (0 : ℝ) ∂P - ∫ _, nonnegFenchelConjugateReal f 0 ∂Q < (fDiv f P Q).toReal := by
    have hconj0 : nonnegFenchelConjugateReal f 0 = 0 := by
      dsimp [f]; rw [nonnegFenchelConjugateReal_sub_one_sq_div_two]; norm_num
    rw [hconj0, integral_zero, integral_zero, sub_self, htoReal]; norm_num
  exact ⟨hPQ, hfDiv_eq, htoReal, by linarith,
    deriv_rnDeriv_mem_fDivDualDomain hf_cvx hd Integrable.of_finite Integrable.of_finite,
    (integral_deriv_rnDeriv_sub_nonnegFenchelConjugateReal_eq_toReal_fDiv hf_cvx (by simp [f])
      hcont0 hPQ hd Integrable.of_finite Integrable.of_finite).2,
    sSup_fDivDualDomain_eq_toReal_fDiv_of_differentiable hf_cvx (by simp [f]) hdiff hPQ
      Integrable.of_finite Integrable.of_finite,
    h0_mem, h0_ne, h0_sub⟩

/-- **Singular-measure sharpness witness on `Bool`**: without `P ≪ Q`, for
`P = Measure.dirac true`, `Q = Measure.dirac false`, and `f(t) = (t - 1) ^ 2 / 2`, one has
`fDiv f P Q = ⊤` while bounded dual functions achieve finite positive values exceeding
`(fDiv f P Q).toReal = 0` and unbounded dual objective values on `fDivDualDomain f P Q`. -/
theorem fDiv_half_sub_one_sq_dirac_not_ac_sharpness :
    let P : Measure Bool := Measure.dirac true
    let Q : Measure Bool := Measure.dirac false
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2 / 2
    let g : Bool → ℝ := fun b ↦ if b then 2 else 0
    ¬ (P ≪ Q) ∧ fDiv f P Q = ⊤ ∧ (fDiv f P Q).toReal = 0 ∧ g ∈ fDivDualDomain f P Q ∧
      ∫ x, g x ∂P - ∫ x, nonnegFenchelConjugateReal f (g x) ∂Q = 2 ∧
      (fDiv f P Q).toReal < ∫ x, g x ∂P - ∫ x, nonnegFenchelConjugateReal f (g x) ∂Q ∧
      ¬ BddAbove ((fun h : Bool → ℝ ↦ ∫ x, h x ∂P - ∫ x, nonnegFenchelConjugateReal f (h x) ∂Q) ''
        fDivDualDomain f P Q) := by
  let P : Measure Bool := Measure.dirac true
  let Q : Measure Bool := Measure.dirac false
  let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2 / 2
  have hnot_ac : ¬ (P ≪ Q) := fun hPQ ↦ by
    have hP0 : P {true} = 0 := hPQ (by
      rw [Measure.dirac_apply' _ (measurableSet_singleton true)]; simp)
    rw [Measure.dirac_apply' _ (measurableSet_singleton true)] at hP0; simp at hP0
  have hfDiv_top : fDiv f P Q = ⊤ := fDiv_of_not_ac f hnot_ac
  have htoReal : (fDiv f P Q).toReal = 0 := by rw [hfDiv_top, ENNReal.toReal_top]
  have hconj0 : nonnegFenchelConjugateReal f 0 = 0 := by
    dsimp [f]; rw [nonnegFenchelConjugateReal_sub_one_sq_div_two]; norm_num
  have heval (M : ℝ) : (fun b : Bool ↦ if b then M else 0) ∈ fDivDualDomain f P Q ∧
      ∫ x, (if x then M else 0) ∂P -
        ∫ x, nonnegFenchelConjugateReal f (if x then M else 0) ∂Q = M := by
    refine ⟨⟨Integrable.of_finite, Integrable.of_finite, Eventually.of_forall fun _ ↦ ?_⟩, ?_⟩
    · dsimp [f]; rw [nonnegFenchelConjugate_sub_one_sq_div_two]; exact EReal.coe_lt_top _
    · rw [integral_dirac, integral_dirac]; simp [hconj0]
  have hg := heval 2
  refine ⟨hnot_ac, hfDiv_top, htoReal, hg.1, hg.2, by linarith [hg.2, htoReal], ?_⟩
  rintro ⟨B, hB⟩
  linarith [hB ⟨fun b : Bool ↦ if b then B + 1 else 0, (heval (B + 1)).1, (heval (B + 1)).2⟩]

end Witnesses

end InformationTheory
