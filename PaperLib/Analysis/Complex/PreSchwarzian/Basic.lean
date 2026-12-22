module

public import PaperLib.Analysis.Prestarlike.Basic

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.HarmonicMapping.Colonna
import PaperLib.Dynamics.HolomorphicSemigroup.Generator
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Locally Univalent Functions, Pre-Schwarzian Norm, and Starlike Univalence

Develops foundational complex-analytic infrastructure on `Metric.ball (0 : ℂ) 1` for locally
univalent functions (`PaperLib.Complex.IsLocallyUnivalent`), the pre-Schwarzian derivative
`PaperLib.Complex.preSchwarzian`, its `ℝ≥0∞`-guarded norm
(`PaperLib.Complex.preSchwarzianNormENNReal`, `PaperLib.Complex.preSchwarzianNorm`,
`PaperLib.Complex.HasFinitePreSchwarzianNorm`, `PaperLib.Complex.IsPreSchwarzianBoundedBy`), the
Becker–Pommerenke `≤ 6` bound for schlicht maps, starlike univalence for order `α ≥ 0` via
`Complex.starlikeLinearizer`, strip Schwarz–Pick bounds for `deriv` and `dslope`, and
Bloch-contraction bounds for nonvanishing holomorphic maps.

## Main definitions

- `PaperLib.Complex.IsLocallyUnivalent`, `PaperLib.Complex.preSchwarzian`: locally univalent
  class $\mathcal{LU}$ and pre-Schwarzian derivative $f'' / f'$.
- `PaperLib.Complex.preSchwarzianNormENNReal`, `PaperLib.Complex.preSchwarzianNorm`,
  `PaperLib.Complex.HasFinitePreSchwarzianNorm`, `PaperLib.Complex.IsPreSchwarzianBoundedBy`:
  pre-Schwarzian norm, `ℝ≥0∞` finiteness guard, and boundedness predicate.

## Main results

- `PaperLib.Complex.IsSchlicht.isLocallyUnivalent`,
  `PaperLib.Complex.preSchwarzianNorm_inv_one_add`: univalent maps are locally univalent and the
  extremal evaluation on $z \mapsto z / (1 + z)$ has norm `4`.
- `PaperLib.Complex.IsSchlicht.isPreSchwarzianBoundedBy_six`,
  `PaperLib.Complex.IsSchlicht.preSchwarzianNorm_le_six`: Becker–Pommerenke pre-Schwarzian bound
  `‖P_f‖ ≤ 6` for normalized schlicht functions.
- `PaperLib.Complex.IsStarlikeOfOrder.isNormalizedAnalytic`,
  `PaperLib.Complex.IsStarlikeOfOrder.isNormalizedCaratheodory_logDerivNormalized`,
  `PaperLib.Complex.IsStarlikeOfOrder.isSchlicht`,
  `PaperLib.Complex.IsStarlikeOfOrder.isLocallyUnivalent`,
  `PaperLib.Complex.IsStarlikeOfOrder.preSchwarzianNorm_le_six`: starlike univalence for `0 ≤ α`
  via `Complex.injOn_starlikeLinearizer`.
- `PaperLib.Complex.one_sub_norm_sq_mul_norm_deriv_le_of_re_mem_Icc`,
  `PaperLib.Complex.one_sub_norm_sq_mul_norm_dslope_le_of_re_mem_Icc`,
  `PaperLib.Complex.norm_deriv_div_le_of_nonvanishing_of_preSchwarzian_le`,
  `PaperLib.Complex.radius_mul_norm_deriv_div_le_of_nonvanishing_of_preSchwarzian_le`: strip
  Schwarz–Pick bounds and Bloch contraction for nonvanishing derivatives.

## References

- James A. Jenkins, *Univalent Functions and Conformal Mapping*, Springer Berlin Heidelberg
  (1958), `doi:10.1007/978-3-642-88563-1`.
- Jochen Becker, *Löwnersche Differentialgleichung und quasikonform fortsetzbare schlichte
  Funktionen*, J. Reine Angew. Math. **255** (1972), 23–43, `doi:10.1515/crll.1972.255.23`.
- Glenn Schober, *Univalent Functions–Selected Topics*, Springer Berlin Heidelberg (1975),
  `doi:10.1007/bfb0077279`.
- Stephan Ruscheweyh, *New criteria for univalent functions*, Proc. Amer. Math. Soc. **49**
  (1975), 109–115, `doi:10.1090/s0002-9939-1975-0367176-1`.
- Marvin Rosenblum and James Rovnyak, *Topics in Hardy Classes and Univalent Functions*, Birkhäuser
  Basel (1994), `doi:10.1007/978-3-0348-8520-1`.
- Yong Chan Kim, S. Ponnusamy, and Toshiyuki Sugawa, *Mapping properties of nonlinear integral
  operators and pre-Schwarzian derivatives*, J. Math. Anal. Appl. **299** (2004), 433–447,
  `doi:10.1016/j.jmaa.2004.03.081`.
- Bappaditya Bhowmik, Saminathan Ponnusamy, and Karl-Joachim Wirths, *Characterization and the
  pre-Schwarzian norm estimate for concave univalent functions*, Monatsh. Math. **161** (2010),
  59–75, `doi:10.1007/s00605-009-0146-7`.
* Rahim Kargar, *Notes on the norm of pre-Schwarzian derivatives of certain analytic functions*,
  arXiv:1901.07619 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Complex

open _root_.Complex Filter Metric Set Topology
open scoped ENNReal

/-! ### Locally univalent class $\mathcal{LU}$ and pre-Schwarzian derivative -/

section LocallyUnivalent

/-- The locally univalent class $\mathcal{LU}$ on `Metric.ball (0 : ℂ) 1`: functions complex
differentiable on $B(0, 1)$ with nonvanishing derivative throughout $B(0, 1)$. -/
def IsLocallyUnivalent (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0

/-- Definitional characterization of `PaperLib.Complex.IsLocallyUnivalent`. -/
@[grind =]
theorem isLocallyUnivalent_iff {f : ℂ → ℂ} :
    IsLocallyUnivalent f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 :=
  Iff.rfl

/-- Every locally univalent function is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsLocallyUnivalent.differentiableOn {f : ℂ → ℂ} (hf : IsLocallyUnivalent f) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := hf.1

/-- Every locally univalent function has nonvanishing derivative on `Metric.ball (0 : ℂ) 1`. -/
theorem IsLocallyUnivalent.deriv_ne_zero {f : ℂ → ℂ} (hf : IsLocallyUnivalent f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 := hf.2 z hz

/-- Membership in `PaperLib.Complex.IsLocallyUnivalent` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsLocallyUnivalent.congr {f₁ f₂ : ℂ → ℂ} (hf : IsLocallyUnivalent f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsLocallyUnivalent f₂ := by
  refine ⟨hf.differentiableOn.congr heq.symm, fun z hz ↦ ?_⟩
  rw [← (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
  exact hf.deriv_ne_zero hz

/-- Every normalized schlicht function on `Metric.ball (0 : ℂ) 1` is locally univalent. -/
theorem IsSchlicht.isLocallyUnivalent {f : ℂ → ℂ} (hf : IsSchlicht f) :
    IsLocallyUnivalent f :=
  ⟨hf.differentiableOn, fun _ hz ↦
    TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn hz⟩

/-- Positive witness: the identity map is locally univalent on `Metric.ball (0 : ℂ) 1`. -/
theorem isLocallyUnivalent_id : IsLocallyUnivalent id :=
  ⟨differentiableOn_id, fun z _ ↦ by simp⟩

/-- Negative witness: `z ↦ z ^ 2` is not locally univalent on `Metric.ball (0 : ℂ) 1`. -/
theorem not_isLocallyUnivalent_sq : ¬ IsLocallyUnivalent (fun z : ℂ ↦ z ^ 2) := by
  intro hf
  have h0 := hf.deriv_ne_zero (mem_ball_self one_pos)
  simp at h0

/-- Positive non-vacuity witness for `PaperLib.Complex.IsLocallyUnivalent`. -/
theorem exists_isLocallyUnivalent : ∃ f : ℂ → ℂ, IsLocallyUnivalent f :=
  ⟨id, isLocallyUnivalent_id⟩

/-- Negative non-tautology witness for `PaperLib.Complex.IsLocallyUnivalent`. -/
theorem exists_not_isLocallyUnivalent : ∃ f : ℂ → ℂ, ¬ IsLocallyUnivalent f :=
  ⟨fun z ↦ z ^ 2, not_isLocallyUnivalent_sq⟩

/-- The pre-Schwarzian derivative $P_f(z) = f''(z) / f'(z)$ of `f : ℂ → ℂ` at `z`. -/
noncomputable def preSchwarzian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv f) z / deriv f z

/-- Function-level unfolding of `PaperLib.Complex.preSchwarzian`. -/
theorem preSchwarzian_def (f : ℂ → ℂ) :
    preSchwarzian f = fun z ↦ deriv (deriv f) z / deriv f z := by
  funext z
  rw [preSchwarzian]

/-- Pointwise evaluation of `PaperLib.Complex.preSchwarzian`. -/
@[grind =]
theorem preSchwarzian_apply (f : ℂ → ℂ) (z : ℂ) :
    preSchwarzian f z = deriv (deriv f) z / deriv f z := by
  rw [preSchwarzian]

/-- The pre-Schwarzian derivative of `id` vanishes identically. -/
theorem preSchwarzian_id (z : ℂ) : preSchwarzian id z = 0 := by
  simp [preSchwarzian_apply]

/-- For every locally univalent function `f`, `preSchwarzian f` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsLocallyUnivalent.differentiableOn_preSchwarzian {f : ℂ → ℂ}
    (hf : IsLocallyUnivalent f) :
    DifferentiableOn ℂ (preSchwarzian f) (Metric.ball 0 1) :=
  ((hf.differentiableOn.deriv isOpen_ball).deriv isOpen_ball).div
    (hf.differentiableOn.deriv isOpen_ball) fun _ hz ↦ hf.deriv_ne_zero hz

/-- Agreement on `Metric.ball (0 : ℂ) 1` implies agreement of pre-Schwarzian derivatives on
`Metric.ball (0 : ℂ) 1`. -/
theorem preSchwarzian_congr_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (preSchwarzian f₁) (preSchwarzian f₂) (Metric.ball 0 1) := by
  have hd : Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) :=
    fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  intro z hz
  rw [preSchwarzian_apply, preSchwarzian_apply, hd hz,
    (hd.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]

end LocallyUnivalent

/-! ### Pre-Schwarzian norm, ENNReal guard, and boundedness predicate -/

section PreSchwarzianNorm

/-- Extended nonnegative real pre-Schwarzian norm
`⨆ z : Metric.ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖)`. -/
noncomputable def preSchwarzianNormENNReal (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ z : Metric.ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖(z : ℂ)‖ ^ 2) * ‖preSchwarzian f z‖)

/-- Definitional formula for `PaperLib.Complex.preSchwarzianNormENNReal`. -/
theorem preSchwarzianNormENNReal_def (f : ℂ → ℂ) :
    preSchwarzianNormENNReal f =
      ⨆ z : Metric.ball (0 : ℂ) 1,
        ENNReal.ofReal ((1 - ‖(z : ℂ)‖ ^ 2) * ‖preSchwarzian f z‖) := by
  rw [preSchwarzianNormENNReal]

/-- The pre-Schwarzian norm `‖P_f‖ = sup_{z ∈ B(0, 1)} (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖`. -/
noncomputable def preSchwarzianNorm (f : ℂ → ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖) '' Metric.ball 0 1)

/-- Definitional formula for `PaperLib.Complex.preSchwarzianNorm`. -/
theorem preSchwarzianNorm_def (f : ℂ → ℂ) :
    preSchwarzianNorm f =
      sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖) '' Metric.ball 0 1) := by
  rw [preSchwarzianNorm]

/-- Finiteness guard for the real supremum in `PaperLib.Complex.preSchwarzianNorm`. -/
def HasFinitePreSchwarzianNorm (f : ℂ → ℂ) : Prop :=
  BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖) '' Metric.ball 0 1)

/-- Definitional characterization of `PaperLib.Complex.HasFinitePreSchwarzianNorm`. -/
theorem hasFinitePreSchwarzianNorm_def (f : ℂ → ℂ) :
    HasFinitePreSchwarzianNorm f ↔
      BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖) '' Metric.ball 0 1) :=
  Iff.rfl

/-- `f : ℂ → ℂ` has pre-Schwarzian norm bounded by `A : ℝ` on `Metric.ball (0 : ℂ) 1` if
`(1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖ ≤ A` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsPreSchwarzianBoundedBy (f : ℂ → ℂ) (A : ℝ) : Prop :=
  ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖ ≤ A

/-- Definitional characterization of `PaperLib.Complex.IsPreSchwarzianBoundedBy`. -/
@[grind =]
theorem isPreSchwarzianBoundedBy_iff {f : ℂ → ℂ} {A : ℝ} :
    IsPreSchwarzianBoundedBy f A ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖ ≤ A := Iff.rfl

/-- Any pre-Schwarzian norm bound `A` is nonnegative (evaluating at `0`). -/
theorem IsPreSchwarzianBoundedBy.nonneg {f : ℂ → ℂ} {A : ℝ} (hA : IsPreSchwarzianBoundedBy f A) :
    0 ≤ A := by
  have h0 := hA 0 (mem_ball_self one_pos)
  simpa using (norm_nonneg (preSchwarzian f 0)).trans (by simpa using h0)

/-- Pointwise pre-Schwarzian bound `‖preSchwarzian f z‖ ≤ A / (1 - ‖z‖ ^ 2)` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsPreSchwarzianBoundedBy.norm_preSchwarzian_le {f : ℂ → ℂ} {A : ℝ}
    (hA : IsPreSchwarzianBoundedBy f A) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖preSchwarzian f z‖ ≤ A / (1 - ‖z‖ ^ 2) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [le_div_iff₀ hden, mul_comm]
  exact hA z hz

/-- `IsPreSchwarzianBoundedBy f A` holds if and only if `HasFinitePreSchwarzianNorm f` and
`preSchwarzianNorm f ≤ A`. -/
theorem isPreSchwarzianBoundedBy_iff_hasFinitePreSchwarzianNorm_and_le {f : ℂ → ℂ} {A : ℝ} :
    IsPreSchwarzianBoundedBy f A ↔ HasFinitePreSchwarzianNorm f ∧ preSchwarzianNorm f ≤ A := by
  have hne : ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖) '' Metric.ball 0 1).Nonempty :=
    ⟨_, 0, mem_ball_self one_pos, rfl⟩
  rw [isPreSchwarzianBoundedBy_iff, hasFinitePreSchwarzianNorm_def, preSchwarzianNorm_def]
  exact ⟨fun hA ↦ let hb : BddAbove _ := ⟨A, by rintro _ ⟨z, hz, rfl⟩; exact hA z hz⟩;
    ⟨hb, csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact hA z hz)⟩,
    fun ⟨hb, hle⟩ z hz ↦ (le_csSup hb ⟨z, hz, rfl⟩).trans hle⟩

/-- `HasFinitePreSchwarzianNorm f` holds if and only if `f` admits some finite upper bound `A`. -/
theorem hasFinitePreSchwarzianNorm_iff_exists_isPreSchwarzianBoundedBy {f : ℂ → ℂ} :
    HasFinitePreSchwarzianNorm f ↔ ∃ A : ℝ, IsPreSchwarzianBoundedBy f A := by
  rw [hasFinitePreSchwarzianNorm_def, bddAbove_def]
  exact ⟨fun ⟨A, hA⟩ ↦ ⟨A, fun z hz ↦ hA _ ⟨z, hz, rfl⟩⟩,
    fun ⟨A, hA⟩ ↦ ⟨A, by rintro _ ⟨z, hz, rfl⟩; exact hA z hz⟩⟩

/-- `HasFinitePreSchwarzianNorm f` holds if and only if `preSchwarzianNormENNReal f < ⊤`. -/
theorem hasFinitePreSchwarzianNorm_iff_preSchwarzianNormENNReal_lt_top {f : ℂ → ℂ} :
    HasFinitePreSchwarzianNorm f ↔ preSchwarzianNormENNReal f < ⊤ := by
  rw [hasFinitePreSchwarzianNorm_iff_exists_isPreSchwarzianBoundedBy, preSchwarzianNormENNReal_def]
  refine ⟨fun ⟨A, hA⟩ ↦ lt_of_le_of_lt (iSup_le fun z ↦ ENNReal.ofReal_le_ofReal
      (hA z.val z.property))
    (ENNReal.ofReal_lt_top (r := A)), fun hlt ↦ ⟨_, fun z hz ↦ (ENNReal.ofReal_le_iff_le_toReal
      hlt.ne).mp (le_iSup (fun w : Metric.ball (0 : ℂ) 1 ↦
        ENNReal.ofReal ((1 - ‖(w : ℂ)‖ ^ 2) * ‖preSchwarzian f w‖)) ⟨z, hz⟩)⟩⟩

/-- The pre-Schwarzian norm is always nonnegative (including when the weight is unbounded). -/
theorem preSchwarzianNorm_nonneg (f : ℂ → ℂ) : 0 ≤ preSchwarzianNorm f := by
  rw [preSchwarzianNorm_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  exact mul_nonneg (by nlinarith [norm_nonneg z]) (norm_nonneg _)

/-- Any `IsPreSchwarzianBoundedBy f A` hypothesis guarantees `HasFinitePreSchwarzianNorm f`. -/
theorem IsPreSchwarzianBoundedBy.hasFinitePreSchwarzianNorm {f : ℂ → ℂ} {A : ℝ}
    (hA : IsPreSchwarzianBoundedBy f A) : HasFinitePreSchwarzianNorm f :=
  (isPreSchwarzianBoundedBy_iff_hasFinitePreSchwarzianNorm_and_le.mp hA).1

/-- Any `IsPreSchwarzianBoundedBy f A` hypothesis implies `preSchwarzianNorm f ≤ A`. -/
theorem IsPreSchwarzianBoundedBy.preSchwarzianNorm_le {f : ℂ → ℂ} {A : ℝ}
    (hA : IsPreSchwarzianBoundedBy f A) : preSchwarzianNorm f ≤ A :=
  (isPreSchwarzianBoundedBy_iff_hasFinitePreSchwarzianNorm_and_le.mp hA).2

/-- `PaperLib.Complex.preSchwarzianNorm` depends only on the values of `f` on
`Metric.ball (0 : ℂ) 1`. -/
theorem preSchwarzianNorm_congr_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    preSchwarzianNorm f₁ = preSchwarzianNorm f₂ := by
  rw [preSchwarzianNorm_def, preSchwarzianNorm_def]
  exact congrArg sSup (image_congr fun z hz ↦ by rw [preSchwarzian_congr_ball heq hz])

/-- The pre-Schwarzian norm of the identity map is `0`. -/
@[simp]
theorem preSchwarzianNorm_id : preSchwarzianNorm id = 0 := by
  refine le_antisymm ?_ (preSchwarzianNorm_nonneg id)
  exact IsPreSchwarzianBoundedBy.preSchwarzianNorm_le fun z _ ↦ by simp [preSchwarzian_id]

private lemma one_add_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 + w ≠ 0 := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  intro h0
  have heq : w = -1 := eq_neg_of_add_eq_zero_right h0
  rw [heq, norm_neg, norm_one] at hw1
  linarith

private lemma hasDerivAt_inv_one_add {z : ℂ} (hz : 1 + z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ w / (1 + w)) ((1 + z) ^ 2)⁻¹ z := by
  have hden : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by
    simpa using (hasDerivAt_id' z).const_add 1
  exact ((hasDerivAt_id' z).fun_div hden hz).congr_deriv (by field_simp [hz]; ring)

private lemma preSchwarzian_inv_one_add {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    preSchwarzian (fun w : ℂ ↦ w / (1 + w)) z = -2 / (1 + z) := by
  have hev : deriv (fun w : ℂ ↦ w / (1 + w)) =ᶠ[𝓝 z] fun w ↦ ((1 + w) ^ 2)⁻¹ := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hasDerivAt_inv_one_add (one_add_ne_zero_of_mem_ball hw)).deriv
  have hden : HasDerivAt (fun w : ℂ ↦ (1 + w) ^ 2) (2 * (1 + z) ^ 1 * 1) z :=
    (((hasDerivAt_id' z).const_add 1).congr_deriv (by simp)).pow 2
  have hd2 : HasDerivAt (fun w : ℂ ↦ ((1 + w) ^ 2)⁻¹)
      (-(2 * (1 + z) ^ 1 * 1) / ((1 + z) ^ 2) ^ 2) z :=
    hden.inv (pow_ne_zero 2 (one_add_ne_zero_of_mem_ball hz))
  rw [preSchwarzian_apply, hev.deriv_eq, hd2.deriv,
    (hasDerivAt_inv_one_add (one_add_ne_zero_of_mem_ball hz)).deriv]
  field_simp [one_add_ne_zero_of_mem_ball hz]

/-- Positive witness: `z ↦ z / (1 + z)` is locally univalent on `Metric.ball (0 : ℂ) 1`. -/
theorem isLocallyUnivalent_inv_one_add : IsLocallyUnivalent (fun z : ℂ ↦ z / (1 + z)) := by
  refine ⟨fun z hz ↦ (hasDerivAt_inv_one_add
    (one_add_ne_zero_of_mem_ball hz)).differentiableAt.differentiableWithinAt, fun z hz ↦ ?_⟩
  rw [(hasDerivAt_inv_one_add (one_add_ne_zero_of_mem_ball hz)).deriv]
  exact inv_ne_zero (pow_ne_zero 2 (one_add_ne_zero_of_mem_ball hz))

/-- Sharp upper bound: `z ↦ z / (1 + z)` has pre-Schwarzian norm bounded by `4`. -/
theorem isPreSchwarzianBoundedBy_inv_one_add :
    IsPreSchwarzianBoundedBy (fun z : ℂ ↦ z / (1 + z)) 4 := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hrev : 1 - ‖z‖ ≤ ‖1 + z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-z)
    simpa [sub_neg_eq_add] using h
  have hpos1 : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have hpos_den : 0 < ‖1 + z‖ := lt_of_lt_of_le hpos1 hrev
  rw [preSchwarzian_inv_one_add hz, norm_div, norm_neg, norm_ofNat]
  calc (1 - ‖z‖ ^ 2) * (2 / ‖1 + z‖)
      ≤ (1 - ‖z‖ ^ 2) * (2 / (1 - ‖z‖)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hpos1 hrev)
          (by nlinarith [norm_nonneg z])
    _ = 2 * (1 + ‖z‖) := by
        have hid : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
        rw [hid]
        field_simp [hpos1.ne']
    _ ≤ 4 := by linarith

/-- Exact pre-Schwarzian norm evaluation: `preSchwarzianNorm (fun z ↦ z / (1 + z)) = 4`. -/
theorem preSchwarzianNorm_inv_one_add :
    preSchwarzianNorm (fun z : ℂ ↦ z / (1 + z)) = 4 := by
  refine le_antisymm isPreSchwarzianBoundedBy_inv_one_add.preSchwarzianNorm_le ?_
  have hbdd := isPreSchwarzianBoundedBy_inv_one_add.hasFinitePreSchwarzianNorm
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) one_pos
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_leε : δ ≤ ε / 2 := min_le_left _ _
  set r : ℝ := 1 - δ
  have hr_nonneg : 0 ≤ r := by linarith
  have hr_lt1 : r < 1 := by linarith
  set z : ℂ := -(r : ℂ)
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, norm_real, Real.norm_of_nonneg hr_nonneg]
    exact hr_lt1
  have hz_mem : (1 - ‖z‖ ^ 2) * ‖preSchwarzian (fun w : ℂ ↦ w / (1 + w)) z‖ ≤
      preSchwarzianNorm (fun w : ℂ ↦ w / (1 + w)) := by
    rw [preSchwarzianNorm_def]
    exact le_csSup hbdd ⟨z, hz, rfl⟩
  have hval : (1 - ‖z‖ ^ 2) * ‖preSchwarzian (fun w : ℂ ↦ w / (1 + w)) z‖ = 2 * (1 + r) := by
    rw [preSchwarzian_inv_one_add hz]
    have hnormz : ‖z‖ = r := by
      dsimp only [z]
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_nonneg]
    have h1z : ‖1 + z‖ = 1 - r := by
      have heq : (1 : ℂ) + z = ((1 - r : ℝ) : ℂ) := by
        dsimp only [z]
        push_cast
        ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hr_lt1).le]
    rw [hnormz, norm_div, norm_neg, Complex.norm_ofNat, h1z]
    field_simp [(sub_pos.mpr hr_lt1).ne']
    ring
  rw [hval] at hz_mem
  linarith

/-- Contrapositive criterion for violating `PaperLib.Complex.IsPreSchwarzianBoundedBy`: if
`A / (1 - ‖z‖ ^ 2) < ‖preSchwarzian f z‖` at some `z ∈ Metric.ball (0 : ℂ) 1`, then
`¬ IsPreSchwarzianBoundedBy f A`. -/
theorem not_isPreSchwarzianBoundedBy_of_norm_preSchwarzian_gt {f : ℂ → ℂ} {A : ℝ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hgt : A / (1 - ‖z‖ ^ 2) < ‖preSchwarzian f z‖) :
    ¬ IsPreSchwarzianBoundedBy f A := fun hA ↦
  not_le_of_gt hgt (hA.norm_preSchwarzian_le hz)

/-- Negative witness: `z ↦ z / (1 + z)` does not have pre-Schwarzian norm bounded by `3`. -/
theorem not_isPreSchwarzianBoundedBy_inv_one_add_three :
    ¬ IsPreSchwarzianBoundedBy (fun z : ℂ ↦ z / (1 + z)) 3 := by
  have hz : (-(3 / 4 : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  refine not_isPreSchwarzianBoundedBy_of_norm_preSchwarzian_gt hz ?_
  rw [preSchwarzian_inv_one_add hz, show (1 : ℂ) + -(3 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
    show (-(3 / 4 : ℂ)) = ((-3 / 4 : ℝ) : ℂ) by norm_num, norm_div, norm_neg, Complex.norm_ofNat,
    Complex.norm_real, Complex.norm_real]
  norm_num

end PreSchwarzianNorm

/-! ### Becker–Pommerenke schlicht bound (`‖P_f‖ ≤ 6`) -/

section SchlichtBound

/-- **Becker–Pommerenke pre-Schwarzian bound:** every normalized schlicht function `f` satisfies
`(1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖ ≤ 6` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsSchlicht.isPreSchwarzianBoundedBy_six {f : ℂ → ℂ} (hf : IsSchlicht f) :
    IsPreSchwarzianBoundedBy f 6 := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [preSchwarzian_apply, show deriv (deriv f) z = iteratedDeriv 2 f z by
    rw [iteratedDeriv_succ, iteratedDeriv_one]]
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [norm_zero, sq, mul_zero, sub_zero, one_mul, hf.deriv_zero, div_one]
    exact (norm_iteratedDeriv_two_zero_le_four hf).trans (by norm_num)
  · have hnorm := norm_mul_iteratedDeriv_two_div_deriv_sub_le hf hz
    have htri : ‖z‖ * ‖iteratedDeriv 2 f z / deriv f z‖ ≤
        (2 * ‖z‖ ^ 2 + 4 * ‖z‖) / (1 - ‖z‖ ^ 2) := by
      have hsub := (norm_sub_norm_le (z * (iteratedDeriv 2 f z / deriv f z))
        ((2 * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ)).trans hnorm
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hsub
      linarith [show 4 * ‖z‖ / (1 - ‖z‖ ^ 2) + 2 * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) =
        (2 * ‖z‖ ^ 2 + 4 * ‖z‖) / (1 - ‖z‖ ^ 2) by ring]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hdiv : ‖iteratedDeriv 2 f z / deriv f z‖ ≤ (2 * ‖z‖ + 4) / (1 - ‖z‖ ^ 2) :=
      le_of_mul_le_mul_left (htri.trans_eq (by ring)) hz_pos
    have hmul := (mul_le_mul_of_nonneg_left hdiv h1z.le).trans_eq (mul_div_cancel₀ _ h1z.ne')
    linarith

/-- Every normalized schlicht function has finite pre-Schwarzian norm. -/
theorem IsSchlicht.hasFinitePreSchwarzianNorm {f : ℂ → ℂ} (hf : IsSchlicht f) :
    HasFinitePreSchwarzianNorm f :=
  (IsSchlicht.isPreSchwarzianBoundedBy_six hf).hasFinitePreSchwarzianNorm

/-- Every normalized schlicht function satisfies `preSchwarzianNorm f ≤ 6`. -/
theorem IsSchlicht.preSchwarzianNorm_le_six {f : ℂ → ℂ} (hf : IsSchlicht f) :
    preSchwarzianNorm f ≤ 6 :=
  (IsSchlicht.isPreSchwarzianBoundedBy_six hf).preSchwarzianNorm_le

end SchlichtBound

/-! ### Starlike univalence via the Koenigs linearizer -/

section StarlikeUnivalence

/-- Every starlike function of order `α` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsStarlikeOfOrder.isNormalizedAnalytic {α : ℝ} {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder α f) : IsNormalizedAnalytic f :=
  isNormalizedHolomorphicOn_ball_iff.mp (isStarlikeOfOrder_iff.mp hf).1

/-- For `0 ≤ α` and `IsStarlikeOfOrder α f`, `Complex.logDerivNormalized f` belongs to the
normalized Carathéodory class `Complex.IsNormalizedCaratheodory`. -/
theorem IsStarlikeOfOrder.isNormalizedCaratheodory_logDerivNormalized {α : ℝ} {f : ℂ → ℂ}
    (hα : 0 ≤ α) (hf : IsStarlikeOfOrder α f) :
    IsNormalizedCaratheodory (logDerivNormalized f) := by
  have hf_st := isStarlikeOfOrder_iff.mp hf
  have hdiff := differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
    (IsStarlikeOfOrder.isNormalizedAnalytic hf).differentiableOn hf_st.2.1
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  exact ⟨⟨hdiff, fun z hz ↦ (hα.trans_lt (hf_st.2.2 z hz)).le⟩, logDerivNormalized_zero f⟩

/-- **Starlike univalence theorem:** every starlike function of nonnegative order `0 ≤ α` on
`Metric.ball (0 : ℂ) 1` is normalized schlicht (`Complex.IsSchlicht`). -/
theorem IsStarlikeOfOrder.isSchlicht {α : ℝ} {f : ℂ → ℂ}
    (hα : 0 ≤ α) (hf : IsStarlikeOfOrder α f) : IsSchlicht f := by
  have hfA : IsNormalizedAnalytic f := IsStarlikeOfOrder.isNormalizedAnalytic hf
  have hf_st := isStarlikeOfOrder_iff.mp hf
  let p : ℂ → ℂ := logDerivNormalized f
  have hp : IsNormalizedCaratheodory p :=
    IsStarlikeOfOrder.isNormalizedCaratheodory_logDerivNormalized hα hf
  have hpinv : IsNormalizedCaratheodory (fun w ↦ (p w)⁻¹) := hp.inv
  let h : ℂ → ℂ := starlikeLinearizer (fun w ↦ (p w)⁻¹)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    differentiableOn_starlikeLinearizer hpinv
  have hh0 : h 0 = 0 := starlikeLinearizer_zero _
  have hdh0 : deriv h 0 = 1 := deriv_starlikeLinearizer_zero hpinv
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hh_ds_diff : DifferentiableOn ℂ (dslope h 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hh_diff
  let g : ℂ → ℂ := fun z ↦ dslope h 0 z / dslope f 0 z
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hh_ds_diff.div hfA.differentiableOn_dslope hf_st.2.1
  have hderiv_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → deriv g z = 0 := by
    intro z hz hz0
    have hfz_ne : f z ≠ 0 := by
      rw [hfA.eq_mul_dslope z]
      exact mul_ne_zero hz0 (hf_st.2.1 z hz)
    have hnhds : Metric.ball (0 : ℂ) 1 \ {0} ∈ 𝓝 z :=
      (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, hz0⟩
    have hev : g =ᶠ[𝓝 z] fun w ↦ h w / f w := by
      filter_upwards [hnhds] with w hw
      have hdw : dslope h 0 w = h w / w := by
        rw [dslope_of_ne _ hw.2, slope_def_field, hh0, sub_zero, sub_zero]
      rw [show g w = dslope h 0 w / dslope f 0 w from rfl, hdw, hfA.dslope_eq_div hw.2]
      exact div_div_div_cancel_right₀ hw.2 (h w) (f w)
    have hhd : HasDerivAt h (deriv h z) z :=
      (hh_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hfd : HasDerivAt f (deriv f z) z :=
      (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    rw [hev.deriv_eq, (hhd.fun_div hfd hfz_ne).deriv]
    have hlin' : deriv h z * z = h z * p z := by
      have hmul := congrArg (· * p z) (mul_deriv_starlikeLinearizer_eq hpinv hz)
      rwa [mul_assoc, mul_assoc, inv_mul_cancel₀ (hp.ne_zero hz), mul_one] at hmul
    have hp_eq : p z = z * deriv f z / f z :=
      logDerivNormalized_eq_mul_deriv_div hfd.differentiableAt hfA.map_zero hz0 hfz_ne
    have hcross : deriv h z * f z - h z * deriv f z = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left hz0
      have h1 : deriv h z * z * f z = h z * (z * deriv f z) := by
        calc deriv h z * z * f z = h z * p z * f z := by rw [hlin']
          _ = h z * (z * deriv f z) := by rw [hp_eq, mul_assoc, div_mul_cancel₀ _ hfz_ne]
      linear_combination h1
    rw [hcross, zero_div]
  have hderiv_all : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = 0 := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · have hcont : ContinuousAt (deriv g) 0 :=
        ((hg_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
      have hev0 : deriv g =ᶠ[𝓝[≠] (0 : ℂ)] 0 := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0_mem),
          self_mem_nhdsWithin] with w hw hw0 using hderiv_ne w hw hw0
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' hev0.symm)
    · exact hderiv_ne z hz hz0
  have hg0 : g 0 = 1 := by
    change dslope h 0 0 / dslope f 0 0 = 1
    rw [dslope_same, dslope_same, hdh0, hfA.deriv_zero, div_one]
  have hfeq : Set.EqOn h f (Metric.ball 0 1) := fun z hz ↦ by
    have hconst : g z = 1 :=
      (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected hg_diff
        hderiv_all hz h0_mem).trans hg0
    have hhz : h z = z * dslope h 0 z := by
      have hs := sub_smul_dslope h 0 z
      rwa [sub_zero, smul_eq_mul, hh0, sub_zero, eq_comm] at hs
    rw [hhz, eq_of_div_eq_one hconst, ← hfA.eq_mul_dslope z]
  exact isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr
    ⟨hfA, (injOn_starlikeLinearizer hpinv).congr hfeq⟩

/-- Every starlike function of order `α ≥ 0` is locally univalent on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStarlikeOfOrder.isLocallyUnivalent {α : ℝ} {f : ℂ → ℂ}
    (hα : 0 ≤ α) (hf : IsStarlikeOfOrder α f) : IsLocallyUnivalent f :=
  IsSchlicht.isLocallyUnivalent (IsStarlikeOfOrder.isSchlicht hα hf)

/-- Every starlike function of order `α ≥ 0` satisfies `preSchwarzianNorm f ≤ 6`. -/
theorem IsStarlikeOfOrder.preSchwarzianNorm_le_six {α : ℝ} {f : ℂ → ℂ}
    (hα : 0 ≤ α) (hf : IsStarlikeOfOrder α f) : preSchwarzianNorm f ≤ 6 :=
  IsSchlicht.preSchwarzianNorm_le_six (IsStarlikeOfOrder.isSchlicht hα hf)

end StarlikeUnivalence

/-! ### Strip Schwarz–Pick growth bound and Bloch contraction for nonvanishing derivatives -/

section StripAndBlochContraction

/-- **Strip Schwarz–Pick derivative bound:** if `p : ℂ → ℂ` is holomorphic on
`Metric.ball (0 : ℂ) 1` with `α ≤ (p w).re ≤ β` throughout `Metric.ball (0 : ℂ) 1`, then
`(1 - ‖z‖ ^ 2) * ‖deriv p z‖ ≤ 2 * (β - α) / Real.pi` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem one_sub_norm_sq_mul_norm_deriv_le_of_re_mem_Icc
    {p : ℂ → ℂ} {α β : ℝ} {z : ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hre : ∀ w ∈ Metric.ball (0 : ℂ) 1, α ≤ (p w).re ∧ (p w).re ≤ β)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv p z‖ ≤ 2 * (β - α) / Real.pi := by
  let Φ : ℂ → ℂ := fun w ↦ p w - (((α + β) / 2 : ℝ) : ℂ)
  have hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1) := hp.sub (differentiableOn_const _)
  have hΦ_re : ∀ w ∈ Metric.ball (0 : ℂ) 1, |(Φ w).re| ≤ (β - α) / 2 := by
    intro w hw
    have hw_re := hre w hw
    rw [abs_le]
    simp only [Φ, sub_re, ofReal_re]
    exact ⟨by linarith, by linarith⟩
  have hcol := one_sub_norm_sq_mul_norm_deriv_le_four_mul_div_pi_of_abs_re_le hΦ hΦ_re hz
  have hderiv : deriv Φ z = deriv p z := by
    have hz_at := hp.differentiableAt (isOpen_ball.mem_nhds hz)
    exact (hz_at.hasDerivAt.sub_const _).deriv
  rw [hderiv] at hcol
  have hconst : 4 * ((β - α) / 2) / Real.pi = 2 * (β - α) / Real.pi := by ring
  exact hcol.trans_eq hconst

/-- **Strip Schwarz–Pick difference-quotient bound:** if `p : ℂ → ℂ` is holomorphic on
`Metric.ball (0 : ℂ) 1` with `α ≤ (p w).re ≤ β` throughout `Metric.ball (0 : ℂ) 1`, then
`(1 - ‖z‖ ^ 2) * ‖dslope p 0 z‖ ≤ 2 * (β - α) / Real.pi` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem one_sub_norm_sq_mul_norm_dslope_le_of_re_mem_Icc
    {p : ℂ → ℂ} {α β : ℝ} {z : ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hre : ∀ w ∈ Metric.ball (0 : ℂ) 1, α ≤ (p w).re ∧ (p w).re ≤ β)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖dslope p 0 z‖ ≤ 2 * (β - α) / Real.pi := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simpa using one_sub_norm_sq_mul_norm_deriv_le_of_re_mem_Icc hp hre hz
  · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hsub_ball : Metric.closedBall (0 : ℂ) ‖z‖ ⊆ Metric.ball (0 : ℂ) 1 :=
      closedBall_subset_ball hz1
    have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) ‖z‖,
        ‖deriv p w‖ ≤ (2 * (β - α) / Real.pi) / (1 - ‖z‖ ^ 2) := by
      intro w hw
      have hw1 : ‖w‖ ≤ ‖z‖ := mem_closedBall_zero_iff.mp hw
      have h1w : 1 - ‖z‖ ^ 2 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, norm_nonneg z]
      have hsp := one_sub_norm_sq_mul_norm_deriv_le_of_re_mem_Icc hp hre (hsub_ball hw)
      have hmul : (1 - ‖z‖ ^ 2) * ‖deriv p w‖ ≤ 2 * (β - α) / Real.pi :=
        (mul_le_mul_of_nonneg_right h1w (norm_nonneg _)).trans hsp
      rwa [le_div_iff₀ h1z, mul_comm]
    have hmvt := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ hp.differentiableAt (isOpen_ball.mem_nhds (hsub_ball hw)))
      hbound (mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.mpr le_rfl)
    rw [sub_zero] at hmvt
    have hαβ : α ≤ β := by
      have h0 := hre 0 (mem_ball_self one_pos)
      linarith
    have hC_nn : 0 ≤ (2 * (β - α) / Real.pi) / (1 - ‖z‖ ^ 2) :=
      div_nonneg (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hαβ)) Real.pi_pos.le) h1z.le
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hdslope_norm : ‖dslope p 0 z‖ ≤ (2 * (β - α) / Real.pi) / (1 - ‖z‖ ^ 2) := by
      rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, norm_div]
      exact div_le_of_le_mul₀ hz_pos.le hC_nn hmvt
    rwa [le_div_iff₀ h1z, mul_comm] at hdslope_norm

private lemma deriv_and_preSchwarzian_comp_affine {G : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hG : DifferentiableOn ℂ G s) (hdG : ∀ w ∈ s, deriv G w ≠ 0) {z₀ c : ℂ} (hc : c ≠ 0)
    (hmaps : MapsTo (fun u : ℂ ↦ z₀ + c * u) (Metric.ball 0 1) s) :
    (∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      deriv (fun u ↦ G (z₀ + c * u)) ζ = c * deriv G (z₀ + c * ζ)) ∧
    (∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      preSchwarzian (fun u ↦ G (z₀ + c * u)) ζ = c * preSchwarzian G (z₀ + c * ζ)) := by
  have hlin : ∀ ζ : ℂ, HasDerivAt (fun u : ℂ ↦ z₀ + c * u) c ζ := fun ζ ↦ by
    simpa using ((hasDerivAt_id ζ).const_mul c).const_add z₀
  have hF_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      deriv (fun u ↦ G (z₀ + c * u)) ζ = c * deriv G (z₀ + c * ζ) := fun ζ hζ ↦ by
    have hGw : HasDerivAt G (deriv G (z₀ + c * ζ)) (z₀ + c * ζ) :=
      (hG.differentiableAt (hs.mem_nhds (hmaps hζ))).hasDerivAt
    have hcomp : HasDerivAt (fun u ↦ G (z₀ + c * u)) (deriv G (z₀ + c * ζ) * c) ζ :=
      hGw.comp ζ (hlin ζ)
    rw [hcomp.deriv, mul_comm]
  refine ⟨hF_eq, fun ζ hζ ↦ ?_⟩
  have hev : deriv (fun u ↦ G (z₀ + c * u)) =ᶠ[𝓝 ζ]
      fun u ↦ c * (deriv G ∘ fun v ↦ z₀ + c * v) u :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) hF_eq
  have hG'w : HasDerivAt (deriv G) (deriv (deriv G) (z₀ + c * ζ)) (z₀ + c * ζ) :=
    ((hG.deriv hs).differentiableAt (hs.mem_nhds (hmaps hζ))).hasDerivAt
  have hcomp : HasDerivAt (deriv G ∘ fun v ↦ z₀ + c * v) (deriv (deriv G) (z₀ + c * ζ) * c) ζ :=
    hG'w.comp ζ (hlin ζ)
  rw [preSchwarzian_apply, hev.deriv_eq, (hcomp.const_mul c).deriv, hF_eq ζ hζ, preSchwarzian_apply]
  field_simp [hc, hdG _ (hmaps hζ)]

/-- **Bloch-contraction logarithmic-derivative bound on the unit disc:** if `F : ℂ → ℂ` is
holomorphic on `Metric.ball (0 : ℂ) 1`, nowhere vanishing with nonvanishing derivative on
`Metric.ball (0 : ℂ) 1`, and `‖preSchwarzian F w‖ ≤ M` (`0 ≤ M`) throughout `Metric.ball (0 : ℂ) 1`,
then `‖deriv F 0 / F 0‖ ≤ 6 * (M + 1)`. -/
theorem norm_deriv_div_le_of_nonvanishing_of_preSchwarzian_le
    {F : ℂ → ℂ} {M : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hF0 : ∀ w ∈ Metric.ball (0 : ℂ) 1, F w ≠ 0)
    (hdF0 : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv F w ≠ 0)
    (hM : 0 ≤ M)
    (hpre : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖preSchwarzian F w‖ ≤ M) :
    ‖deriv F 0 / F 0‖ ≤ 6 * (M + 1) := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hM1 : 0 < M + 1 := by linarith
  set r : ℝ := (M + 1)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hM1
  have hr_le1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hr_mem : MapsTo (fun w : ℂ ↦ 0 + (r : ℂ) * w) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro w hw
    dsimp only
    rw [zero_add, mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr_pos.le]
    exact (mul_le_of_le_one_left (norm_nonneg w) hr_le1).trans_lt (mem_ball_zero_iff.mp hw)
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
  have hdF0_0 : deriv F 0 ≠ 0 := hdF0 0 h0_mem
  have hF0_0 : F 0 ≠ 0 := hF0 0 h0_mem
  let C : ℂ := (r : ℂ) * deriv F 0
  have hC_ne : C ≠ 0 := mul_ne_zero hrc hdF0_0
  let F₀ : ℂ → ℂ := fun w ↦ F (0 + (r : ℂ) * w)
  let g : ℂ → ℂ := fun w ↦ (F₀ w - F 0) / C
  obtain ⟨hF₀_d, hF₀_pre⟩ :=
    deriv_and_preSchwarzian_comp_affine isOpen_ball hF hdF0 hrc hr_mem
  have hF₀_diff : DifferentiableOn ℂ F₀ (Metric.ball 0 1) :=
    hF.comp ((differentiableOn_const 0).add ((differentiableOn_const (r : ℂ)).mul
      differentiableOn_id)) hr_mem
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (hF₀_diff.sub (differentiableOn_const (F 0))).div_const C
  have hg0 : g 0 = 0 := by simp [g, F₀]
  have hdg_F₀ : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv g w = deriv F₀ w / C := fun w hw ↦
    (((hF₀_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.sub_const
      (F 0)).div_const C).deriv
  have hdg_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      deriv g w = deriv F ((r : ℂ) * w) / deriv F 0 := fun w hw ↦ by
    rw [hdg_F₀ w hw, hF₀_d w hw, zero_add]
    dsimp only [C]
    field_simp [hrc, hdF0_0]
  have hdg0 : deriv g 0 = 1 := by
    rw [hdg_eq 0 h0_mem, mul_zero, div_self hdF0_0]
  have hdg_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv g w ≠ 0 := fun w hw ↦ by
    rw [hdg_eq w hw]
    exact div_ne_zero (hdF0 _ (by simpa using hr_mem hw)) hdF0_0
  have hpre_g_diff : DifferentiableOn ℂ (preSchwarzian g) (Metric.ball 0 1) :=
    ((hg_diff.deriv isOpen_ball).deriv isOpen_ball).div (hg_diff.deriv isOpen_ball) hdg_ne
  obtain ⟨H, hH⟩ := hpre_g_diff.isExactOn_ball
  let L : ℂ → ℂ := fun w ↦ H w - H 0
  have hL_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (preSchwarzian g w) w :=
    fun w hw ↦ (hH w hw).sub_const (H 0)
  have hL0 : L 0 = 0 := sub_self (H 0)
  have hdg_exp : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv g w = Complex.exp (L w) := by
    let k : ℂ → ℂ := fun w ↦ deriv g w * Complex.exp (-L w)
    have hk_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt k 0 w := fun w hw ↦ by
      have hdg_at : HasDerivAt (deriv g) (deriv (deriv g) w) w :=
        ((hg_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      refine (hdg_at.mul (hL_deriv w hw).neg.cexp).congr_deriv ?_
      rw [preSchwarzian_apply]
      field_simp [hdg_ne w hw]
      ring
    have hk0 : k 0 = 1 := by simp [k, hdg0, hL0]
    intro w hw
    have hkw : k w = 1 :=
      (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        (fun u hu ↦ (hk_deriv u hu).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ (hk_deriv u hu).deriv) hw h0_mem).trans hk0
    have h1 := congrArg (· * Complex.exp (L w)) hkw
    dsimp only [k] at h1
    rwa [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, one_mul] at h1
  have hpre_g_le : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖deriv L w‖ ≤ M / (M + 1) := by
    intro w hw
    have hev : deriv g =ᶠ[𝓝 w] fun u ↦ deriv F₀ u / C :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hdg_F₀
    have hF₀'_at : HasDerivAt (deriv F₀) (deriv (deriv F₀) w) w :=
      ((hF₀_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hpre_eq : preSchwarzian g w = (r : ℂ) * preSchwarzian F ((r : ℂ) * w) := by
      have hF₀_ne : deriv F₀ w ≠ 0 := by
        rw [hF₀_d w hw]
        exact mul_ne_zero hrc (hdF0 _ (by simpa using hr_mem hw))
      have hp1 : preSchwarzian g w = preSchwarzian F₀ w := by
        rw [preSchwarzian_apply, hev.deriv_eq, (hF₀'_at.div_const C).deriv, hdg_F₀ w hw,
          preSchwarzian_apply]
        field_simp [hC_ne, hF₀_ne]
      rw [hp1, hF₀_pre w hw, zero_add]
    rw [(hL_deriv w hw).deriv, hpre_eq, norm_mul, norm_real, Real.norm_of_nonneg hr_pos.le]
    calc r * ‖preSchwarzian F ((r : ℂ) * w)‖
        ≤ r * M := mul_le_mul_of_nonneg_left (hpre _ (by simpa using hr_mem hw)) hr_pos.le
      _ = M / (M + 1) := by simp [r, div_eq_inv_mul, mul_comm]
  have hdg_re_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv g w).re := by
    intro w hw
    have hsub_ball : Metric.closedBall (0 : ℂ) ‖w‖ ⊆ Metric.ball (0 : ℂ) 1 :=
      closedBall_subset_ball (mem_ball_zero_iff.mp hw)
    have hmvt := (convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_deriv_le
      (fun u hu ↦ (hL_deriv u (hsub_ball hu)).differentiableAt)
      (fun u hu ↦ hpre_g_le u (hsub_ball hu))
      (mem_closedBall_self (norm_nonneg w)) (mem_closedBall_zero_iff.mpr le_rfl)
    rw [hL0, sub_zero, sub_zero] at hmvt
    have hL_norm : ‖L w‖ < Real.pi / 2 := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have hfrac : M / (M + 1) < 1 := (div_lt_one hM1).mpr (by linarith)
      have h1 : M / (M + 1) * ‖w‖ ≤ M / (M + 1) :=
        mul_le_of_le_one_right (div_nonneg hM hM1.le) hw1.le
      have h2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
      linarith
    have hcos : 0 < Real.cos (L w).im :=
      Real.cos_pos_of_mem_Ioo (abs_lt.mp ((abs_im_le_norm (L w)).trans_lt hL_norm))
    rw [hdg_exp w hw, exp_re]
    exact mul_pos (Real.exp_pos _) hcos
  have hg_sch : IsSchlicht g :=
    isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr
      ⟨isNormalizedAnalytic_iff.mpr ⟨hg_diff, hg0, hdg0⟩,
        (convex_ball (0 : ℂ) 1).injOn_of_re_mul_deriv_pos (1 : ℂ) fun w hw ↦ by
          simpa using hdg_re_pos w hw⟩
  have hnot : -F 0 / C ∉ g '' Metric.ball 0 1 := by
    rintro ⟨w, hw, heq⟩
    have hmul := congrArg (· * C) heq
    dsimp only [g, F₀] at hmul
    rw [div_mul_cancel₀ _ hC_ne, div_mul_cancel₀ _ hC_ne, zero_add] at hmul
    have hw' : (r : ℂ) * w ∈ Metric.ball 0 1 := by simpa using hr_mem hw
    exact hF0 _ hw' (by linear_combination hmul)
  have hkoebe := one_fourth_le_norm_of_notMem_image_of_isSchlicht hg_sch hnot
  rw [norm_div, norm_neg, show ‖C‖ = r * ‖deriv F 0‖ by
    simp [C, Real.norm_of_nonneg hr_pos.le]] at hkoebe
  have hnorm_div : ‖deriv F 0 / F 0‖ ≤ 4 / r := by
    rw [norm_div, div_le_div_iff₀ (norm_pos_iff.mpr hF0_0) hr_pos]
    have hle := mul_le_mul_of_nonneg_right hkoebe (mul_nonneg hr_pos.le (norm_nonneg (deriv F 0)))
    rw [div_mul_cancel₀ _ (mul_pos hr_pos (norm_pos_iff.mpr hdF0_0)).ne'] at hle
    linarith
  have h4r : 4 / r = 4 * (M + 1) := by simp [r]
  linarith

/-- **Scaled Bloch-contraction logarithmic-derivative bound on `Metric.ball z₀ R`:** if `0 < R`,
`G : ℂ → ℂ` is holomorphic on `Metric.ball z₀ R`, nowhere vanishing with nonvanishing derivative on
`Metric.ball z₀ R`, and `R * ‖preSchwarzian G w‖ ≤ M` (`0 ≤ M`) throughout `Metric.ball z₀ R`, then
`R * ‖deriv G z₀ / G z₀‖ ≤ 6 * (M + 1)`. -/
theorem radius_mul_norm_deriv_div_le_of_nonvanishing_of_preSchwarzian_le
    {G : ℂ → ℂ} {z₀ : ℂ} {R M : ℝ} (hR : 0 < R)
    (hG : DifferentiableOn ℂ G (Metric.ball z₀ R))
    (hG0 : ∀ w ∈ Metric.ball z₀ R, G w ≠ 0)
    (hdG0 : ∀ w ∈ Metric.ball z₀ R, deriv G w ≠ 0)
    (hM : 0 ≤ M)
    (hpre : ∀ w ∈ Metric.ball z₀ R, R * ‖preSchwarzian G w‖ ≤ M) :
    R * ‖deriv G z₀ / G z₀‖ ≤ 6 * (M + 1) := by
  let F : ℂ → ℂ := fun ζ ↦ G (z₀ + (R : ℂ) * ζ)
  have hmaps : MapsTo (fun ζ : ℂ ↦ z₀ + (R : ℂ) * ζ) (Metric.ball 0 1) (Metric.ball z₀ R) := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    simpa using mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hζ)
  have hF : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    hG.comp ((differentiableOn_const z₀).add ((differentiableOn_const (R : ℂ)).mul
      differentiableOn_id)) hmaps
  have hF0 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, F ζ ≠ 0 := fun ζ hζ ↦ hG0 _ (hmaps hζ)
  have hRc : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  obtain ⟨hdF_eq, hpreF_eq⟩ := deriv_and_preSchwarzian_comp_affine isOpen_ball hG hdG0 hRc hmaps
  have hdF0 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, deriv F ζ ≠ 0 := fun ζ hζ ↦ by
    rw [hdF_eq ζ hζ]
    exact mul_ne_zero hRc (hdG0 _ (hmaps hζ))
  have hpreF : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖preSchwarzian F ζ‖ ≤ M := fun ζ hζ ↦ by
    rw [hpreF_eq ζ hζ, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    exact hpre _ (hmaps hζ)
  have hbound := norm_deriv_div_le_of_nonvanishing_of_preSchwarzian_le hF hF0 hdF0 hM hpreF
  have hdF_0 : deriv F 0 = (R : ℂ) * deriv G z₀ := by
    simpa using hdF_eq 0 (mem_ball_self one_pos)
  have hF_0 : F 0 = G z₀ := by simp [F]
  rw [hdF_0, hF_0, mul_div_assoc, norm_mul, norm_real, Real.norm_of_nonneg hR.le] at hbound
  exact hbound

end StripAndBlochContraction

end PaperLib.Complex
