module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Starlike, Close-to-Convex, and Aksentiev–Ozaki–Nunokawa Univalent Subclasses

This module connects the geometric starlike and convex univalent classes on `Metric.ball (0 : ℂ) 1`
to their differential characterizations, proves the Kaplan–Noshiro–Warschawski univalence theorem
for the close-to-convex class $\mathcal{K}_0$, establishes the Alexander–Robertson starlikeness
equivalence and the full Study convexity equivalence, and proves the Aksentiev–Ozaki–Nunokawa
univalence criterion for the differential-inequality class $\mathcal{U}$.

## Main definitions

- `PaperLib.Complex.IsStarlikeUnivalent`: the geometric starlike class $\mathcal{S}^*$ of
  normalized univalent maps whose image `f '' Metric.ball 0 1` is real star-convex with respect to
  `0`.
- `PaperLib.Complex.IsCloseToConvexAnalytic`: the close-to-convex class $\mathcal{K}_0$ of
  functions $f \in \mathcal{A}$ admitting $g \in \mathcal{C}$ with $\mathrm{Re}(f'(z)/g'(z)) > 0$
  on `Metric.ball (0 : ℂ) 1`.
- `PaperLib.Complex.IsAksentievClassU`: the Aksentiev–Ozaki–Nunokawa class $\mathcal{U}$ of
  functions $f \in \mathcal{A}$ with nonvanishing $\Delta_0 f(z)$ and
  $|f'(z) / (\Delta_0 f(z))^2 - 1| < 1$ on `Metric.ball (0 : ℂ) 1`.

## Main results

- `PaperLib.Complex.IsConvexAnalytic.isCloseToConvexAnalytic`,
  `PaperLib.Complex.IsNoshiroWarschawski.isCloseToConvexAnalytic`,
  `PaperLib.Complex.IsCloseToConvexAnalytic.isSchlicht`: inclusions $\mathcal{C} \subseteq
  \mathcal{K}_0$ and $\mathcal{R} \subseteq \mathcal{K}_0$, and Kaplan–Noshiro–Warschawski
  univalence $\mathcal{K}_0 \subseteq \mathcal{S}$.
- `PaperLib.Complex.IsStarlikeOfOrder.isCloseToConvexAnalytic`,
  `PaperLib.Complex.IsStarlikeOfOrder.isSchlicht_of_nonneg`,
  `PaperLib.Complex.IsStarlikeOfOrder.isStarlikeUnivalent`,
  `PaperLib.Complex.IsStarlikeUnivalent.isStarlikeOfOrder_zero`,
  `PaperLib.Complex.isStarlikeUnivalent_iff_isStarlikeOfOrder_zero`,
  `PaperLib.Complex.isStarlikeUnivalent_iff_re_mul_deriv_div_pos`,
  `PaperLib.Complex.IsConvexAnalytic.isStarlikeUnivalent`,
  `PaperLib.Complex.IsStarlikeUnivalent.isCloseToConvexAnalytic`,
  `PaperLib.Complex.isConvexAnalytic_iff_isSchlicht_convex_image_ball`: Alexander–Robertson
  starlikeness equivalence, hierarchy $\mathcal{C} \subseteq \mathcal{S}^* \subseteq \mathcal{K}_0
  \subseteq \mathcal{S}$, and the full Study analytic-geometric convexity equivalence.
- `PaperLib.Complex.isAksentievClassU_iff_punctured`,
  `PaperLib.Complex.IsAksentievClassU.isSchlicht`, `PaperLib.Complex.isAksentievClassU_id`,
  `PaperLib.Complex.isAksentievClassU_koebe`,
  `PaperLib.Complex.not_isAksentievClassU_add_two_mul_sq`: punctured-disc characterization of
  $\mathcal{U}$, univalence $\mathcal{U} \subseteq \mathcal{S}$, and Koebe and quadratic
  witnesses.

## References

- Derek K. Thomas, Nikola Tuneski, and Allu Vasudevarao, *Univalent Functions*, De Gruyter, 2018.
- Glenn Schober, *Univalent Functions-Selected Topics*, Springer, 1975.
- James A. Jenkins, *Univalent Functions and Conformal Mapping*, Springer, 1958.
- Wilfred Kaplan, *Close-to-convex schlicht functions*, Michigan Math. J. 1 (1952), 169–185.
- Kiyoshi Noshiro, *On the theory of schlicht functions*, Hokkaido Math. J. 2 (1934), 129–155.
- Stefan E. Warschawski, *On the higher derivatives at the boundary in conformal mapping*,
  Trans. Amer. Math. Soc. 38 (1935), 310–340.
- Shigeo Ozaki and Mamoru Nunokawa, *The Schwarzian derivative and univalent functions*,
  Proc. Amer. Math. Soc. 33 (1972), 392–394.
* Hesam Mahzoon, Rahim Kargar, *Further results for a subclass of univalent functions related
  with differential equation*, arXiv:1901.02408 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### Private calculus helpers -/

private lemma hasDerivAt_normSq_comp_real {u : ℝ → ℂ} {u'₀ : ℂ} {t : ℝ} (hu : HasDerivAt u u'₀ t) :
    HasDerivAt (fun s : ℝ ↦ normSq (u s)) (2 * (starRingEnd ℂ (u t) * u'₀).re) t := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t hu
  refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [normSq_apply, reCLM_apply, imCLM_apply])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
    sub_neg_eq_add]; ring

private lemma hasDerivAt_two_mul_re_conj_mul {u u' : ℝ → ℂ} {u''₀ : ℂ} {t : ℝ}
    (hu : HasDerivAt u (u' t) t) (hu' : HasDerivAt u' u''₀ t) :
    HasDerivAt (fun s : ℝ ↦ 2 * (starRingEnd ℂ (u s) * u' s).re)
      (2 * (normSq (u' t) + (starRingEnd ℂ (u t) * u''₀).re)) t := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hre' := reCLM.hasFDerivAt.comp_hasDerivAt t hu'
  have him' := imCLM.hasFDerivAt.comp_hasDerivAt t hu'
  refine ((((hre.fun_mul hre').fun_add (him.fun_mul him')).const_mul 2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by
      simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
        sub_neg_eq_add])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, normSq_apply, mul_re, conj_re, conj_im,
    neg_mul, sub_neg_eq_add]; ring

private lemma second_deriv_nonpos_of_forall_le {ψ ψ' : ℝ → ℝ} {c : ℝ}
    (hle : ∀ θ : ℝ, ψ θ ≤ ψ 0) (hψ : ∀ θ : ℝ, HasDerivAt ψ (ψ' θ) θ) (hψ'0 : ψ' 0 = 0)
    (hψ'' : HasDerivAt ψ' c 0) : c ≤ 0 := by
  by_contra hc; push Not at hc
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
    (hasDerivAt_iff_tendsto_slope.mp hψ'').eventually (Ioi_mem_nhds hc)
  obtain ⟨s, hs, hms⟩ := exists_hasDerivAt_eq_slope ψ ψ' (half_pos hδ)
    (fun t _ ↦ (hψ t).continuousAt.continuousWithinAt) (fun t _ ↦ hψ t)
  have hsl := hδ_spec (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2]) hs.1.ne'
  rw [slope_def_field, hψ'0, sub_zero, sub_zero, div_pos_iff_of_pos_right hs.1] at hsl
  have hnonpos : (ψ (δ / 2) - ψ 0) / (δ / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle (δ / 2))) (by linarith)
  linarith

/-! ### Geometric starlike class $\mathcal{S}^*$ -/

section Starlike

/-- The geometric starlike class $\mathcal{S}^*$ on `Metric.ball (0 : ℂ) 1`: normalized univalent
functions $f \in \mathcal{S}$ whose image $f(B(0, 1))$ is star-convex over $\mathbb{R}$ with respect
to $0$. -/
def IsStarlikeUnivalent (f : ℂ → ℂ) : Prop :=
  IsSchlicht f ∧ StarConvex ℝ (0 : ℂ) (f '' Metric.ball 0 1)

/-- Definitional formula for `PaperLib.Complex.IsStarlikeUnivalent`. -/
theorem isStarlikeUnivalent_def {f : ℂ → ℂ} :
    IsStarlikeUnivalent f ↔ IsSchlicht f ∧ StarConvex ℝ (0 : ℂ) (f '' Metric.ball 0 1) := Iff.rfl

/-- Definitional characterization of `PaperLib.Complex.IsStarlikeUnivalent`. -/
@[simp, grind =]
theorem isStarlikeUnivalent_iff {f : ℂ → ℂ} :
    IsStarlikeUnivalent f ↔ IsSchlicht f ∧ StarConvex ℝ (0 : ℂ) (f '' Metric.ball 0 1) := Iff.rfl

/-- Every function in `PaperLib.Complex.IsStarlikeUnivalent` belongs to `Complex.IsSchlicht`. -/
theorem IsStarlikeUnivalent.isSchlicht {f : ℂ → ℂ} (hf : IsStarlikeUnivalent f) : IsSchlicht f :=
  hf.1

/-- Every function in `PaperLib.Complex.IsStarlikeUnivalent` belongs to
`Complex.IsNormalizedAnalytic`. -/
theorem IsStarlikeUnivalent.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsStarlikeUnivalent f) :
    IsNormalizedAnalytic f := hf.isSchlicht.isNormalizedAnalytic

/-- Every function in `PaperLib.Complex.IsStarlikeUnivalent` maps `Metric.ball (0 : ℂ) 1` onto a
set star-convex over `ℝ` with respect to `0`. -/
theorem IsStarlikeUnivalent.starConvex_image_ball {f : ℂ → ℂ} (hf : IsStarlikeUnivalent f) :
    StarConvex ℝ (0 : ℂ) (f '' Metric.ball 0 1) := hf.2

/-- Membership in `PaperLib.Complex.IsStarlikeUnivalent` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsStarlikeUnivalent.congr {f₁ f₂ : ℂ → ℂ} (hf : IsStarlikeUnivalent f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsStarlikeUnivalent f₂ :=
  ⟨hf.isSchlicht.congr heq, heq.image_eq ▸ hf.starConvex_image_ball⟩

/-- The identity map belongs to `PaperLib.Complex.IsStarlikeUnivalent`. -/
theorem isStarlikeUnivalent_id : IsStarlikeUnivalent id :=
  ⟨isSchlicht_id, by
    rw [Set.image_id]; exact (convex_ball (0 : ℂ) 1).starConvex (mem_ball_self one_pos)⟩

/-- No constant function belongs to `PaperLib.Complex.IsStarlikeUnivalent`. -/
theorem not_isStarlikeUnivalent_const (c : ℂ) : ¬ IsStarlikeUnivalent (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Positive non-vacuity witness for `PaperLib.Complex.IsStarlikeUnivalent`. -/
theorem exists_isStarlikeUnivalent : ∃ f : ℂ → ℂ, IsStarlikeUnivalent f :=
  ⟨id, isStarlikeUnivalent_id⟩

/-- Negative non-tautology witness for `PaperLib.Complex.IsStarlikeUnivalent`. -/
theorem exists_not_isStarlikeUnivalent : ∃ f : ℂ → ℂ, ¬ IsStarlikeUnivalent f :=
  ⟨fun _ ↦ 0, not_isStarlikeUnivalent_const 0⟩
end Starlike

/-! ### Close-to-convex class $\mathcal{K}_0$ and Kaplan–Noshiro–Warschawski univalence -/

section CloseToConvex

/-- The close-to-convex class $\mathcal{K}_0$ on `Metric.ball (0 : ℂ) 1`: functions
$f \in \mathcal{A}$ admitting a convex univalent witness $g \in \mathcal{C}$ such that
$\mathrm{Re}(f'(z) / g'(z)) > 0$ for all $z \in B(0, 1)$. -/
def IsCloseToConvexAnalytic (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    ∃ g : ℂ → ℂ, IsConvexAnalytic g ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z / deriv g z).re

/-- Definitional formula for `PaperLib.Complex.IsCloseToConvexAnalytic`. -/
theorem isCloseToConvexAnalytic_def {f : ℂ → ℂ} :
    IsCloseToConvexAnalytic f ↔ IsNormalizedAnalytic f ∧
      ∃ g : ℂ → ℂ, IsConvexAnalytic g ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z / deriv g z).re := Iff.rfl

/-- Definitional characterization of `PaperLib.Complex.IsCloseToConvexAnalytic`. -/
@[grind =]
theorem isCloseToConvexAnalytic_iff {f : ℂ → ℂ} :
    IsCloseToConvexAnalytic f ↔ IsNormalizedAnalytic f ∧
      ∃ g : ℂ → ℂ, IsConvexAnalytic g ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z / deriv g z).re := Iff.rfl

/-- Every function in `PaperLib.Complex.IsCloseToConvexAnalytic` belongs to
`Complex.IsNormalizedAnalytic`. -/
theorem IsCloseToConvexAnalytic.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsCloseToConvexAnalytic f) :
    IsNormalizedAnalytic f := hf.1

/-- Membership in `PaperLib.Complex.IsCloseToConvexAnalytic` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsCloseToConvexAnalytic.congr {f₁ f₂ : ℂ → ℂ} (hf : IsCloseToConvexAnalytic f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsCloseToConvexAnalytic f₂ := by
  obtain ⟨hfA, g, hg, hre⟩ := hf
  refine ⟨hfA.congr heq, g, hg, fun z hz ↦ ?_⟩
  rw [← (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]; exact hre z hz

/-- Every analytic convex function belongs to the close-to-convex class
($\mathcal{C} \subseteq \mathcal{K}_0$). -/
theorem IsConvexAnalytic.isCloseToConvexAnalytic {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    IsCloseToConvexAnalytic f :=
  ⟨hf.isNormalizedAnalytic, f, hf, fun _ hz ↦ by
    rw [div_self (hf.deriv_ne_zero hz), one_re]; exact zero_lt_one⟩

/-- Every function in the Noshiro–Warschawski class $\mathcal{R}$ belongs to the close-to-convex
class ($\mathcal{R} \subseteq \mathcal{K}_0$). -/
theorem IsNoshiroWarschawski.isCloseToConvexAnalytic {f : ℂ → ℂ} (hf : IsNoshiroWarschawski f) :
    IsCloseToConvexAnalytic f := by
  obtain ⟨hfA, hre⟩ := isNoshiroWarschawski_iff_deriv_re_pos.mp hf
  exact ⟨hfA, id, isConvexAnalytic_id, fun z hz ↦ by rw [deriv_id, div_one]; exact hre z hz⟩

/-- **Kaplan–Noshiro–Warschawski univalence theorem.** Every close-to-convex function on
`Metric.ball (0 : ℂ) 1` is univalent ($\mathcal{K}_0 \subseteq \mathcal{S}$). -/
theorem IsCloseToConvexAnalytic.isSchlicht {f : ℂ → ℂ} (hf : IsCloseToConvexAnalytic f) :
    IsSchlicht f := by
  obtain ⟨hfA, g, hg, hre⟩ := hf
  have hgS : IsSchlicht g := hg.isSchlicht
  let U : Set ℂ := g '' Metric.ball 0 1
  let h : ℂ → ℂ := Function.invFunOn g (Metric.ball 0 1)
  let F : ℂ → ℂ := f ∘ h
  have hF_re : ∀ w ∈ U, 0 < (deriv F w).re := by
    rintro _ ⟨z, hz, rfl⟩
    have hh_d : HasDerivAt h (deriv g z)⁻¹ (g z) :=
      TauCeti.hasDerivAt_invFunOn hgS.differentiableOn isOpen_ball hgS.injOn hz
    have hleft : h (g z) = z := hgS.injOn.leftInvOn_invFunOn hz
    have hf_d : HasDerivAt f (deriv f z) (h (g z)) := by
      rw [hleft]
      exact (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    rw [((hf_d.comp (g z) hh_d).congr_deriv (div_eq_mul_inv _ _).symm).deriv]
    exact hre z hz
  refine isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr ⟨hfA, fun z₁ hz₁ z₂ hz₂ hfeq ↦ ?_⟩
  by_contra hne
  have hgne : g z₁ ≠ g z₂ := fun hgeq ↦ hne (hgS.injOn hz₁ hz₂ hgeq)
  have hFg : ∀ z ∈ Metric.ball (0 : ℂ) 1, F (g z) = f z := fun z hz ↦ by
    simp only [F, Function.comp_apply, h, hgS.injOn.leftInvOn_invFunOn hz]
  have hpos := re_div_sub_pos_of_convex_of_deriv_re_pos hg.convex_image_ball hF_re
    ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ hgne
  rw [hFg z₁ hz₁, hFg z₂ hz₂, hfeq, sub_self, zero_div, zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- The identity map belongs to `PaperLib.Complex.IsCloseToConvexAnalytic`. -/
theorem isCloseToConvexAnalytic_id : IsCloseToConvexAnalytic id :=
  IsConvexAnalytic.isCloseToConvexAnalytic isConvexAnalytic_id

/-- Negative witness: `z ↦ z + 2 * z ^ 2` does not belong to
`PaperLib.Complex.IsCloseToConvexAnalytic`. -/
theorem not_isCloseToConvexAnalytic_add_two_mul_sq :
    ¬ IsCloseToConvexAnalytic (fun z : ℂ ↦ z + 2 * z ^ 2) := fun hf ↦ by
  have heq : (0 : ℂ) = -1 / 2 := hf.isSchlicht.injOn (mem_ball_self one_pos)
    (by rw [mem_ball_zero_iff]; norm_num) (by norm_num)
  norm_num at heq

/-- Positive non-vacuity witness for `PaperLib.Complex.IsCloseToConvexAnalytic`. -/
theorem exists_isCloseToConvexAnalytic : ∃ f : ℂ → ℂ, IsCloseToConvexAnalytic f :=
  ⟨id, isCloseToConvexAnalytic_id⟩

/-- Negative non-tautology witness for `PaperLib.Complex.IsCloseToConvexAnalytic`. -/
theorem exists_not_isCloseToConvexAnalytic : ∃ f : ℂ → ℂ, ¬ IsCloseToConvexAnalytic f :=
  ⟨fun z ↦ z + 2 * z ^ 2, not_isCloseToConvexAnalytic_add_two_mul_sq⟩

end CloseToConvex

/-! ### Alexander–Robertson starlikeness equivalence and full Study convexity equivalence -/

section StarlikeAndStudyEquivalences

/-- **Alexander primitive bridge** ($\mathcal{S}_\alpha \subseteq \mathcal{K}_0$ for
$\alpha \ge 0$). Every function in `Complex.IsStarlikeOfOrder α` with `0 ≤ α` belongs to
`PaperLib.Complex.IsCloseToConvexAnalytic`. -/
theorem IsStarlikeOfOrder.isCloseToConvexAnalytic {α : ℝ} {f : ℂ → ℂ} (hα : 0 ≤ α)
    (hf : IsStarlikeOfOrder α f) : IsCloseToConvexAnalytic f := by
  obtain ⟨hfH, hdslope_ne, hlog⟩ := isStarlikeOfOrder_iff.mp hf
  have hfA : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hfH
  obtain ⟨G₀, hG₀⟩ := hfA.differentiableOn_dslope.isExactOn_ball
  let g : ℂ → ℂ := fun z ↦ G₀ z - G₀ 0
  have hg_d : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g (dslope f 0 z) z :=
    fun z hz ↦ (hG₀ z hz).sub_const (G₀ 0)
  have hdg_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = dslope f 0 z :=
    fun z hz ↦ (hg_d z hz).deriv
  have hgA : IsNormalizedAnalytic g := isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦ (hg_d z hz).differentiableAt.differentiableWithinAt, sub_self _,
      (hdg_eq 0 (mem_ball_self one_pos)).trans hfA.dslope_zero⟩
  have hg_conv : IsConvexAnalytic g := by
    refine isConvexAnalytic_iff.mpr ⟨hgA, fun z hz ↦ (hdg_eq z hz).symm ▸ hdslope_ne z hz,
      fun z hz ↦ ?_⟩
    have hev : deriv g =ᶠ[𝓝 z] dslope f 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hdg_eq
    rw [hdg_eq z hz, hev.deriv_eq, ← logDerivNormalized_def]
    exact hα.trans_lt (hlog z hz)
  refine ⟨hfA, g, hg_conv, fun z hz ↦ ?_⟩
  have hprod : HasDerivAt f (1 * dslope f 0 z + z * deriv (dslope f 0) z) z :=
    ((hasDerivAt_id' z).fun_mul
      (hfA.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    ).congr_of_eventuallyEq (Eventually.of_forall hfA.eq_mul_dslope)
  have hquot : deriv f z / deriv g z = logDerivNormalized f z := by
    rw [hprod.deriv, one_mul, hdg_eq z hz, logDerivNormalized_def]
    have hne := hdslope_ne z hz; field_simp [hne]
  rw [hquot]; exact hα.trans_lt (hlog z hz)

/-- Every function in `Complex.IsStarlikeOfOrder α` with `0 ≤ α` is univalent (belongs to
`Complex.IsSchlicht`). -/
theorem IsStarlikeOfOrder.isSchlicht_of_nonneg {α : ℝ} {f : ℂ → ℂ} (hα : 0 ≤ α)
    (hf : IsStarlikeOfOrder α f) : IsSchlicht f :=
  (IsStarlikeOfOrder.isCloseToConvexAnalytic hα hf).isSchlicht

private lemma radial_invFunOn_mem_closedBall {α : ℝ} {f : ℂ → ℂ} (hα : 0 ≤ α)
    (hf : IsStarlikeOfOrder α f) (hfS : IsSchlicht f) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (hw₀ : f z₀ ≠ 0) {t : ℝ} (ht_pos : 0 < t)
    (hseg : ∀ s ∈ Icc t 1, (s : ℂ) * f z₀ ∈ f '' Metric.ball 0 1) {s : ℝ} (hs : s ∈ Icc t 1) :
    Function.invFunOn f (Metric.ball 0 1) ((s : ℂ) * f z₀) ∈ closedBall (0 : ℂ) ‖z₀‖ := by
  have hfA : IsNormalizedAnalytic f := hfS.isNormalizedAnalytic
  obtain ⟨_, _, hlog⟩ := isStarlikeOfOrder_iff.mp hf
  let w₀ : ℂ := f z₀
  let h : ℂ → ℂ := Function.invFunOn f (Metric.ball 0 1)
  let u : ℝ → ℂ := fun τ ↦ h ((τ : ℂ) * w₀)
  let ψ : ℝ → ℝ := fun τ ↦ normSq (u τ)
  have hψ_d : ∀ τ ∈ Icc t 1,
      HasDerivAt ψ (2 * (starRingEnd ℂ (u τ) * (w₀ / deriv f (u τ))).re) τ := by
    intro τ hτ
    have hτW : (τ : ℂ) * w₀ ∈ f '' Metric.ball 0 1 := hseg τ hτ
    have hu_mem : u τ ∈ Metric.ball (0 : ℂ) 1 := Function.invFunOn_mem hτW
    have hh_d : HasDerivAt h (deriv f (u τ))⁻¹ ((τ : ℂ) * w₀) :=
      (Function.invFunOn_eq hτW) ▸
        TauCeti.hasDerivAt_invFunOn hfS.differentiableOn isOpen_ball hfS.injOn hu_mem
    have hlin_d : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * w₀) w₀ τ := by
      simpa using (hasDerivAt_id τ).ofReal_comp.mul_const w₀
    have hu_d : HasDerivAt u (w₀ / deriv f (u τ)) τ := by
      change HasDerivAt (h ∘ fun x : ℝ ↦ (x : ℂ) * w₀) (w₀ / deriv f (u τ)) τ
      exact (hh_d.scomp τ hlin_d).congr_deriv (by rw [smul_eq_mul, ← div_eq_mul_inv])
    exact hasDerivAt_normSq_comp_real hu_d
  have hψ'_pos : ∀ τ ∈ Icc t 1,
      0 < 2 * (starRingEnd ℂ (u τ) * (w₀ / deriv f (u τ))).re := by
    intro τ hτ
    have hτ_pos : 0 < τ := ht_pos.trans_le hτ.1
    have hτ_ne : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ_pos.ne'
    have hu_mem : u τ ∈ Metric.ball (0 : ℂ) 1 := Function.invFunOn_mem (hseg τ hτ)
    have hfu : f (u τ) = (τ : ℂ) * w₀ := Function.invFunOn_eq (hseg τ hτ)
    have hfu_ne : f (u τ) ≠ 0 := by rw [hfu]; exact mul_ne_zero hτ_ne hw₀
    have hu_ne : u τ ≠ 0 := fun h0 ↦ hfu_ne (by rw [h0, hfA.map_zero])
    have hdfu_ne : deriv f (u τ) ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hfS.differentiableOn isOpen_ball hfS.injOn hu_mem
    have hld_eq : logDerivNormalized f (u τ) = u τ * deriv f (u τ) / f (u τ) :=
      logDerivNormalized_eq_mul_deriv_div
        (hfS.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hu_mem))
        hfA.map_zero hu_ne hfu_ne
    have hld_re : 0 < (logDerivNormalized f (u τ)).re := hα.trans_lt (hlog (u τ) hu_mem)
    have hld_ne : logDerivNormalized f (u τ) ≠ 0 := fun h0 ↦ by simp [h0] at hld_re
    have hinv_re : 0 < ((logDerivNormalized f (u τ))⁻¹).re := by
      rw [inv_re]; exact div_pos hld_re (normSq_pos.mpr hld_ne)
    have hident : starRingEnd ℂ (u τ) * (w₀ / deriv f (u τ)) =
        ((normSq (u τ) / τ : ℝ) : ℂ) * (logDerivNormalized f (u τ))⁻¹ := by
      have hcz : ((normSq (u τ) : ℝ) : ℂ) = starRingEnd ℂ (u τ) * u τ := by
        rw [mul_comm, mul_conj]
      have hw₀_eq : w₀ = f (u τ) / (τ : ℂ) := by rw [hfu, mul_div_cancel_left₀ _ hτ_ne]
      rw [ofReal_div, hcz, hw₀_eq, hld_eq, inv_div]
      field_simp [hτ_ne, hu_ne, hdfu_ne]
    rw [hident, re_ofReal_mul]
    have hnsq : 0 < normSq (u τ) := normSq_pos.mpr hu_ne
    positivity
  have hψ_le : ψ s ≤ ψ 1 := by
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · exact le_rfl
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
        (fun τ ↦ 2 * (starRingEnd ℂ (u τ) * (w₀ / deriv f (u τ))).re) hs_lt
        (fun τ hτ ↦ (hψ_d τ ⟨hs.1.trans hτ.1, hτ.2⟩).continuousAt.continuousWithinAt)
        (fun τ hτ ↦ hψ_d τ ⟨hs.1.trans hτ.1.le, hτ.2.le⟩)
      have hc_pos := hψ'_pos c ⟨hs.1.trans hc.1.le, hc.2.le⟩
      rw [hslope, div_pos_iff_of_pos_right (sub_pos.mpr hs_lt)] at hc_pos
      linarith
  have hu1 : u 1 = z₀ := by
    simp only [u, ofReal_one, one_mul, h, w₀]
    exact hfS.injOn.leftInvOn_invFunOn hz₀
  rw [mem_closedBall_zero_iff]
  have hsq : ‖u s‖ ^ 2 ≤ ‖z₀‖ ^ 2 := by simpa only [ψ, hu1, normSq_eq_norm_sq] using hψ_le
  nlinarith [norm_nonneg (u s), norm_nonneg z₀]

/-- Every function in `Complex.IsStarlikeOfOrder α` with `0 ≤ α` belongs to the geometric starlike
class `PaperLib.Complex.IsStarlikeUnivalent`. -/
theorem IsStarlikeOfOrder.isStarlikeUnivalent {α : ℝ} {f : ℂ → ℂ} (hα : 0 ≤ α)
    (hf : IsStarlikeOfOrder α f) : IsStarlikeUnivalent f := by
  have hfS : IsSchlicht f := IsStarlikeOfOrder.isSchlicht_of_nonneg hα hf
  have hfA : IsNormalizedAnalytic f := hfS.isNormalizedAnalytic
  let W : Set ℂ := f '' Metric.ball 0 1
  have hW_open : IsOpen W :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hfS.differentiableOn hfS.injOn
  have h0W : (0 : ℂ) ∈ W := ⟨0, mem_ball_self one_pos, hfA.map_zero⟩
  refine ⟨hfS, ?_⟩
  rintro _ ⟨z₀, hz₀, rfl⟩ a b ha hb hab
  simp only [smul_zero, zero_add, Complex.real_smul]
  have hb_le : b ≤ 1 := by linarith
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [ofReal_zero, zero_mul]; exact h0W
  by_cases hw₀ : f z₀ = 0
  · rw [hw₀, mul_zero]; exact h0W
  set w₀ : ℂ := f z₀
  set r : ℝ := ‖z₀‖
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz₀
  let u : ℝ → ℂ := fun s ↦ Function.invFunOn f (Metric.ball 0 1) ((s : ℂ) * w₀)
  let S : Set (Ioc (0 : ℝ) 1) := {t | ∀ s ∈ Icc (t : ℝ) 1, (s : ℂ) * w₀ ∈ W}
  have h1_mem : (⟨1, zero_lt_one, le_rfl⟩ : Ioc (0 : ℝ) 1) ∈ S := fun s hs ↦ by
    obtain rfl : s = 1 := le_antisymm hs.2 hs.1
    rw [ofReal_one, one_mul]; exact mem_image_of_mem f hz₀
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ht ↦ by
    have hpre : IsOpen ((fun s : ℝ ↦ (s : ℂ) * w₀) ⁻¹' W) :=
      hW_open.preimage (continuous_ofReal.mul continuous_const)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpre t (ht t ⟨le_rfl, t.property.2⟩)
    filter_upwards [(continuous_subtypeVal.tendsto t).eventually
      (Metric.ball_mem_nhds (t : ℝ) hδ)] with t' ht' s hs
    by_cases hts : (t : ℝ) ≤ s
    · exact ht s ⟨hts, hs.2⟩
    · push Not at hts
      refine hball ?_
      have ht'_dist : dist (t' : ℝ) (t : ℝ) < δ := ht'
      rw [Metric.mem_ball]
      rw [Real.dist_eq] at ht'_dist ⊢
      rw [abs_of_neg (sub_neg.mpr hts)]
      linarith [le_abs_self ((t' : ℝ) - (t : ℝ)), neg_le_abs ((t' : ℝ) - (t : ℝ)), hs.1]
  have hS_closed : IsClosed S := isSeqClosed_iff_isClosed.mp fun seq t₀ hseq hlim s hs ↦ by
    let sn : ℕ → ℝ := fun n ↦ max s (seq n : ℝ)
    have hsn_mem : ∀ n, sn n ∈ Icc (seq n : ℝ) 1 := fun n ↦
      ⟨le_max_right _ _, max_le hs.2 (seq n).property.2⟩
    have hun_mem : ∀ n, u (sn n) ∈ closedBall (0 : ℂ) r := fun n ↦
      radial_invFunOn_mem_closedBall hα hf hfS hz₀ hw₀ (seq n).property.1 (hseq n) (hsn_mem n)
    obtain ⟨zstar, hzstar_mem, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) r).tendsto_subseq hun_mem
    have hzstar_B : zstar ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hr_lt hzstar_mem
    have hsn_lim : Tendsto sn atTop (𝓝 s) := by
      have hmax : Tendsto sn atTop (𝓝 (max s (t₀ : ℝ))) :=
        (tendsto_const_nhds (x := s)).max ((continuous_subtypeVal.tendsto t₀).comp hlim)
      rwa [max_eq_left hs.1] at hmax
    have hlim1 : Tendsto (fun k ↦ ((sn (φ k) : ℂ) * w₀)) atTop (𝓝 ((s : ℂ) * w₀)) :=
      ((continuous_ofReal.mul continuous_const).tendsto s).comp
        (hsn_lim.comp hφ_mono.tendsto_atTop)
    have hlim2 : Tendsto (fun k ↦ f (u (sn (φ k)))) atTop (𝓝 (f zstar)) :=
      ((hfS.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hzstar_B)).continuousAt.tendsto).comp hφ_lim
    have heq : (s : ℂ) * w₀ = f zstar := tendsto_nhds_unique hlim1
      (hlim2.congr fun k ↦ Function.invFunOn_eq (hseq (φ k) (sn (φ k)) (hsn_mem (φ k))))
    exact heq ▸ mem_image_of_mem f hzstar_B
  have hconn := Subtype.connectedSpace (isConnected_Ioc (a := (0 : ℝ)) (b := 1) zero_lt_one)
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨1, zero_lt_one, le_rfl⟩, h1_mem⟩
  exact (show (⟨b, hb_pos, hb_le⟩ : Ioc (0 : ℝ) 1) ∈ S from hS_univ ▸ mem_univ _) b ⟨le_rfl, hb_le⟩

/-- **Robertson geometric-to-analytic starlikeness implication.** Every function in
`PaperLib.Complex.IsStarlikeUnivalent` belongs to `Complex.IsStarlikeOfOrder 0`. -/
theorem IsStarlikeUnivalent.isStarlikeOfOrder_zero {f : ℂ → ℂ} (hf : IsStarlikeUnivalent f) :
    IsStarlikeOfOrder 0 f := by
  have hfS : IsSchlicht f := hf.isSchlicht
  have hfA : IsNormalizedAnalytic f := hf.isNormalizedAnalytic
  have hstar : StarConvex ℝ (0 : ℂ) (f '' Metric.ball 0 1) := hf.starConvex_image_ball
  have hdslope_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.dslope_zero]; exact one_ne_zero
    · rw [hfA.dslope_eq_div hz0]
      exact div_ne_zero (fun h0 ↦
        hz0 (hfS.injOn hz (mem_ball_self one_pos) (h0.trans hfA.map_zero.symm))) hz0
  let h : ℂ → ℂ := Function.invFunOn f (Metric.ball 0 1)
  have hre_nonneg : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (logDerivNormalized f z).re := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [logDerivNormalized_zero, one_re]; exact zero_le_one
    have hfz_ne : f z ≠ 0 := fun h0 ↦
      hz0 (hfS.injOn hz (mem_ball_self one_pos) (h0.trans hfA.map_zero.symm))
    let ω : ℝ → ℂ → ℂ := fun t w ↦ h ((t : ℂ) * f w)
    have hω_schwarz : ∀ t ∈ Icc (0 : ℝ) 1, IsSchwarzMap (ω t) := fun t ht ↦ by
      have hsub : ∀ w ∈ Metric.ball (0 : ℂ) 1, (t : ℂ) * f w ∈ f '' Metric.ball 0 1 := fun w hw ↦ by
        simpa [smul_zero, zero_add, Complex.real_smul] using
          hstar ⟨w, hw, rfl⟩ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      refine isSchwarzMap_iff.mpr ⟨(hfS.differentiableOn.invFunOn isOpen_ball hfS.injOn).comp
        (hfS.differentiableOn.const_mul (t : ℂ)) hsub,
        fun w hw ↦ Function.invFunOn_mem (hsub w hw), ?_⟩
      have h0 : h (f 0) = 0 := hfS.injOn.leftInvOn_invFunOn (mem_ball_self one_pos)
      simpa [ω, hfA.map_zero] using h0
    let u : ℝ → ℂ := fun t ↦ ω t z
    let η : ℝ → ℝ := fun t ↦ normSq (u t)
    have hu1 : u 1 = z := by
      simp only [u, ω, ofReal_one, one_mul, h]; exact hfS.injOn.leftInvOn_invFunOn hz
    have hη_le : ∀ t ∈ Icc (0 : ℝ) 1, η t ≤ η 1 := fun t ht ↦ by
      have hn : ‖u t‖ ≤ ‖z‖ := (hω_schwarz t ht).norm_le_norm hz
      simp only [η, hu1, normSq_eq_norm_sq]; nlinarith [norm_nonneg (u t)]
    have hh_d1 : HasDerivAt h (deriv f z)⁻¹ (((1 : ℝ) : ℂ) * f z) := by
      simpa only [ofReal_one, one_mul] using
        TauCeti.hasDerivAt_invFunOn hfS.differentiableOn isOpen_ball hfS.injOn hz
    have hlin_d1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * f z) (f z) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).ofReal_comp.mul_const (f z)
    have hu_d1 : HasDerivAt u (f z / deriv f z) 1 := by
      change HasDerivAt (h ∘ fun t : ℝ ↦ (t : ℂ) * f z) (f z / deriv f z) 1
      exact (hh_d1.scomp 1 hlin_d1).congr_deriv (by rw [smul_eq_mul, ← div_eq_mul_inv])
    have hη_d1 : HasDerivAt η (2 * (starRingEnd ℂ z * (f z / deriv f z)).re) 1 := by
      simpa only [hu1] using hasDerivAt_normSq_comp_real hu_d1
    have hderiv_nonneg : 0 ≤ 2 * (starRingEnd ℂ z * (f z / deriv f z)).re := by
      let tn : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
      have htn_mem : ∀ n : ℕ, tn n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
        have hge2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hpos : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
        have hlt1 : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [hge2])
        exact ⟨by linarith, by linarith⟩
      have htn_tend : Tendsto tn atTop (𝓝[≠] (1 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (htn_mem n).2.ne⟩
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hinv
      exact ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hη_d1).comp htn_tend)
        (Eventually.of_forall fun n ↦ by
          dsimp only [Function.comp_apply]; rw [slope_def_field]
          exact div_nonneg_of_nonpos
            (sub_nonpos.mpr (hη_le (tn n) (Ioo_subset_Icc_self (htn_mem n))))
            (sub_nonpos.mpr (htn_mem n).2.le))
    have hdfz_ne : deriv f z ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hfS.differentiableOn isOpen_ball hfS.injOn hz
    have hld_eq : logDerivNormalized f z = z * deriv f z / f z :=
      logDerivNormalized_eq_mul_deriv_div
        (hfS.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hfA.map_zero hz0 hfz_ne
    have hident : starRingEnd ℂ z * (f z / deriv f z) =
        (normSq z : ℂ) * (logDerivNormalized f z)⁻¹ := by
      have hcz : (normSq z : ℂ) = starRingEnd ℂ z * z := by rw [mul_comm, mul_conj]
      rw [hcz, hld_eq, inv_div]; field_simp [hz0, hdfz_ne]
    rw [hident, re_ofReal_mul, inv_re] at hderiv_nonneg
    have hnsq_z : 0 < normSq z := normSq_pos.mpr hz0
    have hld_ne : logDerivNormalized f z ≠ 0 := by
      rw [hld_eq]; exact div_ne_zero (mul_ne_zero hz0 hdfz_ne) hfz_ne
    have hnsq_ld : 0 < normSq (logDerivNormalized f z) := normSq_pos.mpr hld_ne
    have hdiv_nonneg : 0 ≤ (logDerivNormalized f z).re / normSq (logDerivNormalized f z) :=
      nonneg_of_mul_nonneg_right (by linarith) hnsq_z
    exact ((div_nonneg_iff.mp hdiv_nonneg).resolve_right
      fun h ↦ absurd h.2 (not_le.mpr hnsq_ld)).1
  have hcar : IsNormalizedCaratheodory (logDerivNormalized f) := by
    rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    exact ⟨⟨differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hfA.differentiableOn hdslope_ne, hre_nonneg⟩, logDerivNormalized_zero f⟩
  exact isStarlikeOfOrder_iff.mpr
    ⟨isNormalizedHolomorphicOn_ball_iff.mpr hfA, hdslope_ne, fun z hz ↦ hcar.re_pos hz⟩

/-- **Alexander–Robertson starlikeness equivalence.** A map belongs to the geometric starlike class
`PaperLib.Complex.IsStarlikeUnivalent` if and only if it belongs to `Complex.IsStarlikeOfOrder 0`.
-/
theorem isStarlikeUnivalent_iff_isStarlikeOfOrder_zero {f : ℂ → ℂ} :
    IsStarlikeUnivalent f ↔ IsStarlikeOfOrder 0 f :=
  ⟨IsStarlikeUnivalent.isStarlikeOfOrder_zero,
    fun hf ↦ IsStarlikeOfOrder.isStarlikeUnivalent le_rfl hf⟩

/-- **Punctured-disc analytic characterization of $\mathcal{S}^*$.** A function `f` belongs to
`PaperLib.Complex.IsStarlikeUnivalent` if and only if `IsNormalizedAnalytic f` and for every
nonzero `z ∈ Metric.ball (0 : ℂ) 1`, `f z ≠ 0` and `0 < (z * deriv f z / f z).re`. -/
theorem isStarlikeUnivalent_iff_re_mul_deriv_div_pos {f : ℂ → ℂ} :
    IsStarlikeUnivalent f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ 0 < (z * deriv f z / f z).re := by
  rw [isStarlikeUnivalent_iff_isStarlikeOfOrder_zero, isStarlikeOfOrder_iff,
    isNormalizedHolomorphicOn_ball_iff]
  refine ⟨fun ⟨hfA, hdslope_ne, hlog⟩ ↦ ⟨hfA, fun z hz hz0 ↦ ?_⟩,
    fun ⟨hfA, hpunc⟩ ↦ ⟨hfA, ?_, ?_⟩⟩
  · have hfz_ne : f z ≠ 0 := by
      have hd := hdslope_ne z hz; rw [hfA.dslope_eq_div hz0, div_eq_mul_inv] at hd
      exact left_ne_zero_of_mul hd
    refine ⟨hfz_ne, ?_⟩
    rw [← logDerivNormalized_eq_mul_deriv_div
      (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hfA.map_zero hz0 hfz_ne]
    exact hlog z hz
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.dslope_zero]; exact one_ne_zero
    · rw [hfA.dslope_eq_div hz0]; exact div_ne_zero (hpunc z hz hz0).1 hz0
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [logDerivNormalized_zero, one_re]; exact zero_lt_one
    · obtain ⟨hfz_ne, hpos⟩ := hpunc z hz hz0
      rwa [logDerivNormalized_eq_mul_deriv_div
        (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hfA.map_zero hz0 hfz_ne]

/-- Every analytic convex function belongs to the geometric starlike class
($\mathcal{C} \subseteq \mathcal{S}^*$). -/
theorem IsConvexAnalytic.isStarlikeUnivalent {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    IsStarlikeUnivalent f :=
  ⟨hf.isSchlicht, hf.convex_image_ball.starConvex
    ⟨0, mem_ball_self one_pos, hf.isNormalizedAnalytic.map_zero⟩⟩

/-- Every geometric starlike function belongs to the close-to-convex class
($\mathcal{S}^* \subseteq \mathcal{K}_0$). -/
theorem IsStarlikeUnivalent.isCloseToConvexAnalytic {f : ℂ → ℂ} (hf : IsStarlikeUnivalent f) :
    IsCloseToConvexAnalytic f :=
  IsStarlikeOfOrder.isCloseToConvexAnalytic le_rfl hf.isStarlikeOfOrder_zero

private lemma re_one_add_mul_deriv_div_nonneg_of_convex_image {f : ℂ → ℂ} (hfS : IsSchlicht f)
    (hconv : Convex ℝ (f '' Metric.ball 0 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    0 ≤ (1 + z₀ * deriv (deriv f) z₀ / deriv f z₀).re := by
  by_cases hz₀_ne : z₀ = 0
  · subst hz₀_ne; simp
  have hfA : IsNormalizedAnalytic f := hfS.isNormalizedAnalytic
  have hdf0 : deriv f z₀ ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hfS.differentiableOn isOpen_ball hfS.injOn hz₀
  let U : Set ℂ := f '' Metric.ball 0 1
  have hU_open : IsOpen U :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hfS.differentiableOn hfS.injOn
  let h : ℂ → ℂ := Function.invFunOn f (Metric.ball 0 1)
  have hh_diff : DifferentiableOn ℂ h U := hfS.differentiableOn.invFunOn isOpen_ball hfS.injOn
  have hrot_mem : ∀ θ : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Complex.exp ((θ : ℂ) * I) * z ∈ Metric.ball (0 : ℂ) 1 := fun θ z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hmid_mem : ∀ θ : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (f z + f (Complex.exp ((θ : ℂ) * I) * z)) / 2 ∈ U := fun θ z hz ↦ by
    convert hconv ⟨z, hz, rfl⟩ ⟨_, hrot_mem θ z hz, rfl⟩
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) using 1
    simp only [Complex.real_smul]; push_cast; ring
  have hg_schwarz : ∀ θ : ℝ,
      IsSchwarzMap (fun z ↦ h ((f z + f (Complex.exp ((θ : ℂ) * I) * z)) / 2)) := fun θ ↦ by
    have hrot_d : DifferentiableOn ℂ (fun z ↦ Complex.exp ((θ : ℂ) * I) * z) (Metric.ball 0 1) :=
      (differentiableOn_const _).mul differentiableOn_id
    have hmid_d : DifferentiableOn ℂ (fun z ↦ (f z + f (Complex.exp ((θ : ℂ) * I) * z)) / 2)
        (Metric.ball 0 1) :=
      (hfS.differentiableOn.add (hfS.differentiableOn.comp hrot_d (hrot_mem θ))).div_const 2
    refine isSchwarzMap_iff.mpr ⟨hh_diff.comp hmid_d (hmid_mem θ),
      fun z hz ↦ Function.invFunOn_mem (hmid_mem θ z hz), ?_⟩
    have h0 : h (f 0) = 0 := hfS.injOn.leftInvOn_invFunOn (mem_ball_self one_pos)
    simpa [hfA.map_zero] using h0
  let ζ : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * I) * z₀
  let w : ℝ → ℂ := fun θ ↦ (f z₀ + f (ζ θ)) / 2
  let w' : ℝ → ℂ := fun θ ↦ (I / 2) * (ζ θ * deriv f (ζ θ))
  let γ : ℝ → ℂ := fun θ ↦ h (w θ)
  let γ' : ℝ → ℂ := fun θ ↦ w' θ * deriv h (w θ)
  have hζ_mem : ∀ θ : ℝ, ζ θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ hrot_mem θ z₀ hz₀
  have hw_mem : ∀ θ : ℝ, w θ ∈ U := fun θ ↦ hmid_mem θ z₀ hz₀
  have hζ0 : ζ 0 = z₀ := by simp [ζ]
  have hw0 : w 0 = f z₀ := by simp [w, hζ0]
  have hγ0 : γ 0 = z₀ := by simp only [γ, hw0, h]; exact hfS.injOn.leftInvOn_invFunOn hz₀
  have hζ_d : ∀ θ : ℝ, HasDerivAt ζ (I * ζ θ) θ := fun θ ↦
    (((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp.mul_const z₀).congr_deriv
      (by dsimp [ζ]; ring)
  have hw_d : ∀ θ : ℝ, HasDerivAt w (w' θ) θ := fun θ ↦ by
    have hf_d :=
      (hfS.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hζ_mem θ))).hasDerivAt
    exact (((hf_d.scomp θ (hζ_d θ)).const_add (f z₀)).div_const 2).congr_deriv (by dsimp [w']; ring)
  have hγ_d : ∀ θ : ℝ, HasDerivAt γ (γ' θ) θ := fun θ ↦
    (((hh_diff.differentiableAt (hU_open.mem_nhds (hw_mem θ))).hasDerivAt).scomp θ
      (hw_d θ)).congr_deriv (by dsimp [γ'])
  have hw'_d0 : HasDerivAt w' ((-z₀ * deriv f z₀ - z₀ ^ 2 * deriv (deriv f) z₀) / 2) 0 := by
    have hdf_at : HasDerivAt (deriv f) (deriv (deriv f) z₀) (ζ 0) := by
      rw [hζ0]; exact ((hfS.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hz₀)).hasDerivAt
    refine (((hζ_d 0).fun_mul ((hdf_at.scomp 0 (hζ_d 0)).congr_deriv
      (by rw [hζ0, smul_eq_mul]))).const_mul (I / 2)).congr_deriv ?_
    dsimp only [Function.comp_apply]; rw [hζ0]
    linear_combination (z₀ * deriv f z₀ + z₀ ^ 2 * deriv (deriv f) z₀) * I_sq / 2
  have hdh0 : deriv h (w 0) = (deriv f z₀)⁻¹ := by
    rw [hw0]
    exact (TauCeti.hasDerivAt_invFunOn hfS.differentiableOn isOpen_ball hfS.injOn hz₀).deriv
  have hγ'0 : γ' 0 = I * z₀ / 2 := by simp only [γ', w', hζ0, hdh0]; field_simp [hdf0]
  have hdh_at0 : DifferentiableAt ℂ (deriv h) (w 0) :=
    (hh_diff.deriv hU_open).differentiableAt (hU_open.mem_nhds (hw_mem 0))
  have hγ'_diff0 : DifferentiableAt ℝ γ' 0 :=
    hw'_d0.differentiableAt.mul ((hdh_at0.hasDerivAt.scomp 0 (hw_d 0)).differentiableAt)
  set γ''₀ : ℂ := deriv γ' 0
  have hγ'_d0 : HasDerivAt γ' γ''₀ 0 := hγ'_diff0.hasDerivAt
  have hγ''0_eq : γ''₀ = -z₀ / 2 - z₀ ^ 2 * deriv (deriv f) z₀ / (4 * deriv f z₀) := by
    have hrel : ∀ θ : ℝ, γ' θ * deriv f (γ θ) = w' θ := fun θ ↦ by
      have hγ_mem : γ θ ∈ Metric.ball (0 : ℂ) 1 := Function.invFunOn_mem (hw_mem θ)
      have h1 : HasDerivAt (fun τ ↦ f (γ τ)) (γ' θ * deriv f (γ θ)) θ :=
        (((hfS.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds hγ_mem)).hasDerivAt).scomp θ (hγ_d θ)).congr_deriv (by dsimp)
      exact h1.unique ((hw_d θ).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ Function.invFunOn_eq (hw_mem τ)))
    have hdf_γ0 : HasDerivAt (fun θ : ℝ ↦ deriv f (γ θ)) (γ' 0 * deriv (deriv f) z₀) 0 := by
      have hdf_at : HasDerivAt (deriv f) (deriv (deriv f) z₀) (γ 0) := by
        rw [hγ0]; exact ((hfS.differentiableOn.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds hz₀)).hasDerivAt
      exact (hdf_at.scomp 0 (hγ_d 0)).congr_deriv (by dsimp)
    have hEq : γ''₀ * deriv f (γ 0) + γ' 0 * (γ' 0 * deriv (deriv f) z₀) =
        (-z₀ * deriv f z₀ - z₀ ^ 2 * deriv (deriv f) z₀) / 2 :=
      (hγ'_d0.fun_mul hdf_γ0).unique (hw'_d0.congr_of_eventuallyEq (Eventually.of_forall hrel))
    rw [hγ0, hγ'0, show I * z₀ / 2 * (I * z₀ / 2 * deriv (deriv f) z₀) =
      -(z₀ ^ 2 * deriv (deriv f) z₀) / 4 by
        linear_combination z₀ ^ 2 * deriv (deriv f) z₀ * I_sq / 4] at hEq
    apply mul_right_cancel₀ hdf0
    calc γ''₀ * deriv f z₀
        = -z₀ * deriv f z₀ / 2 - z₀ ^ 2 * deriv (deriv f) z₀ / 4 := by linear_combination hEq
      _ = (-z₀ / 2 - z₀ ^ 2 * deriv (deriv f) z₀ / (4 * deriv f z₀)) * deriv f z₀ := by
          field_simp [hdf0]
  let ψ : ℝ → ℝ := fun θ ↦ normSq (γ θ)
  let ψ' : ℝ → ℝ := fun θ ↦ 2 * (starRingEnd ℂ (γ θ) * γ' θ).re
  have hψ_le : ∀ θ : ℝ, ψ θ ≤ ψ 0 := fun θ ↦ by
    have hn : ‖γ θ‖ ≤ ‖z₀‖ := (hg_schwarz θ).norm_le_norm hz₀
    simp only [ψ, hγ0, normSq_eq_norm_sq]; nlinarith [norm_nonneg (γ θ)]
  have hψ'0 : ψ' 0 = 0 := by
    have hcz : starRingEnd ℂ z₀ * (I * z₀ / 2) = ((normSq z₀ / 2 : ℝ) : ℂ) * I := by
      have h1 : (normSq z₀ : ℂ) = starRingEnd ℂ z₀ * z₀ := by rw [mul_comm, mul_conj]
      rw [ofReal_div, ofReal_ofNat, h1]; ring
    dsimp only [ψ']; rw [hγ0, hγ'0, hcz]; simp
  have hnonpos := second_deriv_nonpos_of_forall_le hψ_le
    (fun θ ↦ hasDerivAt_normSq_comp_real (hγ_d θ)) hψ'0
    (hasDerivAt_two_mul_re_conj_mul (hγ_d 0) hγ'_d0)
  have hval : 2 * (normSq (γ' 0) + (starRingEnd ℂ (γ 0) * γ''₀).re) =
      -(normSq z₀ / 2) * (1 + z₀ * deriv (deriv f) z₀ / deriv f z₀).re := by
    have hnsq_γ'0 : normSq (γ' 0) = normSq z₀ / 4 := by
      rw [hγ'0, map_div₀, map_mul, normSq_I, one_mul, normSq_ofNat]; norm_num
    have hcz : starRingEnd ℂ z₀ * z₀ = (normSq z₀ : ℂ) := by rw [mul_comm, mul_conj]
    have hprod : starRingEnd ℂ z₀ * γ''₀ =
        -((normSq z₀ / 2 : ℝ) : ℂ) -
          ((normSq z₀ / 4 : ℝ) : ℂ) * (z₀ * deriv (deriv f) z₀ / deriv f z₀) := by
      calc starRingEnd ℂ z₀ * γ''₀
          = (starRingEnd ℂ z₀ * z₀) * (-1 / 2 - z₀ * deriv (deriv f) z₀ / (4 * deriv f z₀)) := by
              rw [hγ''0_eq]; field_simp [hdf0]
        _ = -((normSq z₀ / 2 : ℝ) : ℂ) -
              ((normSq z₀ / 4 : ℝ) : ℂ) * (z₀ * deriv (deriv f) z₀ / deriv f z₀) := by
              rw [hcz]; push_cast; field_simp [hdf0]
    rw [hnsq_γ'0, hγ0, hprod, sub_re, neg_re, ofReal_re, re_ofReal_mul, add_re, one_re]; ring
  rw [hval] at hnonpos
  have hnsq_pos : 0 < normSq z₀ / 2 := half_pos (normSq_pos.mpr hz₀_ne)
  nlinarith

/-- **Full Study convexity equivalence.** A function `f` belongs to `Complex.IsConvexAnalytic` if
and only if `IsSchlicht f` and `f '' Metric.ball 0 1` is convex over `ℝ`. -/
theorem isConvexAnalytic_iff_isSchlicht_convex_image_ball {f : ℂ → ℂ} :
    IsConvexAnalytic f ↔ IsSchlicht f ∧ Convex ℝ (f '' Metric.ball 0 1) := by
  refine ⟨fun hf ↦ ⟨hf.isSchlicht, hf.convex_image_ball⟩, fun ⟨hfS, hconv⟩ ↦ ?_⟩
  have hdf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 :=
    fun z hz ↦ TauCeti.deriv_ne_zero_of_injOn hfS.differentiableOn isOpen_ball hfS.injOn hz
  let q : ℂ → ℂ := fun z ↦ 1 + z * deriv (deriv f) z / deriv f z
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (differentiableOn_const 1).add
      ((differentiableOn_id.mul ((hfS.differentiableOn.deriv isOpen_ball).deriv isOpen_ball)).div
        (hfS.differentiableOn.deriv isOpen_ball) hdf_ne)
  have hcar : IsNormalizedCaratheodory q := isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr
      ⟨hq_diff, fun _ hz ↦ re_one_add_mul_deriv_div_nonneg_of_convex_image hfS hconv hz⟩,
      by simp [q]⟩
  exact isConvexAnalytic_iff.mpr ⟨hfS.isNormalizedAnalytic, hdf_ne, fun z hz ↦ hcar.re_pos hz⟩

end StarlikeAndStudyEquivalences

/-! ### Aksentiev–Ozaki–Nunokawa class $\mathcal{U}$ and univalence criterion -/

section ClassU

/-- The Aksentiev–Ozaki–Nunokawa class $\mathcal{U}$ on `Metric.ball (0 : ℂ) 1`: functions
$f \in \mathcal{A}$ with nonvanishing difference quotient $\Delta_0 f(z) \ne 0$ satisfying
$|f'(z) / (\Delta_0 f(z))^2 - 1| < 1$ for all $z \in B(0, 1)$. -/
def IsAksentievClassU (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv f z / (dslope f 0 z) ^ 2 - 1‖ < 1

/-- Definitional formula for `PaperLib.Complex.IsAksentievClassU`. -/
theorem isAksentievClassU_def {f : ℂ → ℂ} :
    IsAksentievClassU f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv f z / (dslope f 0 z) ^ 2 - 1‖ < 1 := Iff.rfl

/-- Definitional characterization of `PaperLib.Complex.IsAksentievClassU`. -/
@[grind =]
theorem isAksentievClassU_iff {f : ℂ → ℂ} :
    IsAksentievClassU f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv f z / (dslope f 0 z) ^ 2 - 1‖ < 1 := Iff.rfl

/-- Every function in `PaperLib.Complex.IsAksentievClassU` belongs to
`Complex.IsNormalizedAnalytic`. -/
theorem IsAksentievClassU.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsAksentievClassU f) :
    IsNormalizedAnalytic f := hf.1

/-- Every function in `PaperLib.Complex.IsAksentievClassU` has nonvanishing difference quotient
`dslope f 0` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsAksentievClassU.dslope_ne_zero {f : ℂ → ℂ} (hf : IsAksentievClassU f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := hf.2.1 z hz

/-- Every function in `PaperLib.Complex.IsAksentievClassU` satisfies
`‖deriv f z / (dslope f 0 z) ^ 2 - 1‖ < 1` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsAksentievClassU.norm_deriv_div_dslope_sq_sub_one_lt {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv f z / (dslope f 0 z) ^ 2 - 1‖ < 1 := hf.2.2 z hz

/-- Membership in `PaperLib.Complex.IsAksentievClassU` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsAksentievClassU.congr {f₁ f₂ : ℂ → ℂ} (hf : IsAksentievClassU f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsAksentievClassU f₂ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hdslope : Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq]
    · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz, heq h0]
  refine ⟨hf.isNormalizedAnalytic.congr heq, fun z hz ↦ hdslope hz ▸ hf.dslope_ne_zero hz,
    fun z hz ↦ ?_⟩
  rw [← (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, ← hdslope hz]
  exact hf.norm_deriv_div_dslope_sq_sub_one_lt hz

/-- **Punctured-disc characterization of $\mathcal{U}$.** A map `f` belongs to
`PaperLib.Complex.IsAksentievClassU` if and only if `IsNormalizedAnalytic f` and for every nonzero
`z ∈ Metric.ball (0 : ℂ) 1`, `f z ≠ 0` and `‖(z / f z) ^ 2 * deriv f z - 1‖ < 1`. -/
theorem isAksentievClassU_iff_punctured {f : ℂ → ℂ} :
    IsAksentievClassU f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
          f z ≠ 0 ∧ ‖(z / f z) ^ 2 * deriv f z - 1‖ < 1 := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, fun z hz hz0 ↦ ?_⟩, fun ⟨hfA, hpunc⟩ ↦ ⟨hfA, ?_, ?_⟩⟩
  · have hd := hf.dslope_ne_zero hz
    rw [hf.isNormalizedAnalytic.dslope_eq_div hz0, div_eq_mul_inv] at hd
    have hfz : f z ≠ 0 := left_ne_zero_of_mul hd
    refine ⟨hfz, ?_⟩
    have hbound := hf.norm_deriv_div_dslope_sq_sub_one_lt hz
    rw [hf.isNormalizedAnalytic.dslope_eq_div hz0] at hbound
    convert hbound using 2; field_simp [hz0, hfz]
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.dslope_zero]; exact one_ne_zero
    · rw [hfA.dslope_eq_div hz0]; exact div_ne_zero (hpunc z hz hz0).1 hz0
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.deriv_zero, hfA.dslope_zero]; norm_num
    · obtain ⟨hfz, hlt⟩ := hpunc z hz hz0
      rw [hfA.dslope_eq_div hz0]; convert hlt using 2; field_simp [hz0, hfz]

private lemma exists_inv_decomp_lipschitz_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) :
    ∃ (a₂ : ℂ) (H : ℂ → ℂ),
      (∀ w : ℂ, (dslope f 0 w)⁻¹ = 1 - a₂ * w + w * H w) ∧
      ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ∀ z₂ ∈ Metric.ball (0 : ℂ) 1,
        ‖H z₁ - H z₂‖ ≤ ‖z₁ - z₂‖ := by
  have hfA : IsNormalizedAnalytic f := hf.isNormalizedAnalytic
  let p : ℂ → ℂ := dslope f 0
  let q : ℂ → ℂ := fun z ↦ (p z)⁻¹
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) := hfA.differentiableOn_dslope
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    hp_diff.inv (fun _ hz ↦ hf.dslope_ne_zero hz)
  have hq0 : q 0 = 1 := by simp [q, p, hfA.deriv_zero]
  let a₂ : ℂ := -deriv q 0
  let ψ : ℂ → ℂ := fun z ↦ q z - 1 + a₂ * z
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (hq_diff.sub (differentiableOn_const 1)).add
      ((differentiableOn_const a₂).mul differentiableOn_id)
  have hψ0 : ψ 0 = 0 := by simp [ψ, hq0]
  have hdψ0 : deriv ψ 0 = 0 := by
    have hq_at0 :=
      (hq_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hψ_at0 : HasDerivAt ψ (deriv q 0 + a₂ * 1) 0 :=
      (hq_at0.sub_const 1).add ((hasDerivAt_id' (0 : ℂ)).const_mul a₂)
    rw [hψ_at0.deriv]; simp [a₂]
  let ψ₁ : ℂ → ℂ := dslope ψ 0
  let h : ℂ → ℂ := dslope ψ₁ 0
  have h0_nhds := isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)
  have hψ₁_diff : DifferentiableOn ℂ ψ₁ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope h0_nhds).mpr hψ_diff
  have hψ₁0 : ψ₁ 0 = 0 := by simp [ψ₁, hdψ0]
  let H : ℂ → ℂ := fun w ↦ w * h w
  have hH_eq_ψ₁ : H = ψ₁ := funext fun w ↦ by
    have hs := sub_smul_dslope ψ₁ 0 w; rwa [sub_zero, smul_eq_mul, hψ₁0, sub_zero] at hs
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) := hH_eq_ψ₁ ▸ hψ₁_diff
  have hq_decomp : ∀ w : ℂ, q w = 1 - a₂ * w + w * H w := fun w ↦ by
    have hs := sub_smul_dslope ψ 0 w
    rw [sub_zero, smul_eq_mul, hψ0, sub_zero] at hs
    change w * ψ₁ w = ψ w at hs; rw [← hH_eq_ψ₁] at hs; dsimp only [ψ] at hs
    linear_combination -hs
  have hident : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv f z / (p z) ^ 2 - 1 = -z ^ 2 * deriv H z := fun z hz ↦ by
    have hpz_ne : p z ≠ 0 := hf.dslope_ne_zero hz
    have hp_d := (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hf_d : HasDerivAt f (1 * p z + z * deriv p z) z :=
      ((hasDerivAt_id' z).fun_mul hp_d).congr_of_eventuallyEq
        (Eventually.of_forall hfA.eq_mul_dslope)
    have hH_d := (hH_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hq_d2 : HasDerivAt q (0 - a₂ * 1 + (1 * H z + z * deriv H z)) z :=
      (((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id' z).const_mul a₂)).add
        ((hasDerivAt_id' z).fun_mul hH_d)).congr_of_eventuallyEq
        (Eventually.of_forall hq_decomp)
    have hdq_eq : -deriv p z / (p z) ^ 2 = -a₂ + H z + z * deriv H z := by
      linear_combination (hp_d.inv hpz_ne).unique hq_d2
    have hstep1 : deriv f z / (p z) ^ 2 = q z - z * (-deriv p z / (p z) ^ 2) := by
      rw [hf_d.deriv, one_mul]; dsimp only [q]; field_simp [hpz_ne]; ring
    rw [hstep1, hdq_eq, hq_decomp z]; ring
  let Φ : ℂ → ℂ := fun z ↦ -z ^ 2 * deriv H z
  let Φ₁ : ℂ → ℂ := fun z ↦ -z * deriv H z
  have hH'_diff : DifferentiableOn ℂ (deriv H) (Metric.ball 0 1) := hH_diff.deriv isOpen_ball
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball 0 1) :=
    (differentiableOn_id.pow 2).neg.mul hH'_diff
  have hΦ₁_diff : DifferentiableOn ℂ Φ₁ (Metric.ball 0 1) := differentiableOn_id.neg.mul hH'_diff
  have hΦ_maps : MapsTo Φ (Metric.ball 0 1) (Metric.closedBall (Φ 0) 1) := fun z hz ↦ by
    have hΦ0 : Φ 0 = 0 := by simp [Φ]
    rw [hΦ0, mem_closedBall_zero_iff]; dsimp only [Φ]; rw [← hident z hz]
    exact (hf.norm_deriv_div_dslope_sq_sub_one_lt hz).le
  have hdΦ_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope Φ 0 z = Φ₁ z := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same]
      have hd0 : HasDerivAt Φ 0 0 :=
        (((hasDerivAt_id' (0 : ℂ)).pow 2).neg.mul
          (hH'_diff.differentiableAt h0_nhds).hasDerivAt).congr_deriv (by simp)
      rw [hd0.deriv]; simp [Φ₁]
    · rw [dslope_of_ne _ hz0, slope_def_field]
      simp only [Φ, Φ₁, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_mul, sub_zero]; field_simp [hz0]
  have hΦ₁_maps : MapsTo Φ₁ (Metric.ball 0 1) (Metric.closedBall (Φ₁ 0) 1) := fun z hz ↦ by
    have hΦ₁0 : Φ₁ 0 = 0 := by simp [Φ₁]
    rw [hΦ₁0, mem_closedBall_zero_iff, ← hdΦ_eq z hz]
    simpa using norm_dslope_le_div_of_mapsTo_ball hΦ_diff hΦ_maps hz
  have hdΦ₁_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope Φ₁ 0 z = -deriv H z := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same]
      exact (((hasDerivAt_id (0 : ℂ)).neg.mul
        (hH'_diff.differentiableAt h0_nhds).hasDerivAt).congr_deriv (by simp)).deriv
    · rw [dslope_of_ne _ hz0, slope_def_field]
      simp only [Φ₁, neg_zero, zero_mul, sub_zero]; field_simp [hz0]
  have hderivH_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv H z‖ ≤ 1 := fun z hz ↦ by
    rw [← norm_neg, ← hdΦ₁_eq z hz]
    simpa using norm_dslope_le_div_of_mapsTo_ball hΦ₁_diff hΦ₁_maps hz
  exact ⟨a₂, H, hq_decomp, fun z₁ hz₁ z₂ hz₂ ↦ by
    simpa only [one_mul] using (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ hH_diff.differentiableAt (isOpen_ball.mem_nhds hw)) hderivH_le hz₂ hz₁⟩

/-- **Aksentiev–Ozaki–Nunokawa univalence criterion.** Every function in
`PaperLib.Complex.IsAksentievClassU` is univalent ($\mathcal{U} \subseteq \mathcal{S}$). -/
theorem IsAksentievClassU.isSchlicht {f : ℂ → ℂ} (hf : IsAksentievClassU f) : IsSchlicht f := by
  have hfA : IsNormalizedAnalytic f := hf.isNormalizedAnalytic
  obtain ⟨a₂, H, hq_decomp, hH_lip⟩ := exists_inv_decomp_lipschitz_of_isAksentievClassU hf
  refine isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr ⟨hfA, fun z₁ hz₁ z₂ hz₂ hfeq ↦ ?_⟩
  have hf_zero_iff : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 ↔ z = 0 := fun z hz ↦ by
    rw [hfA.eq_mul_dslope z, mul_eq_zero]
    exact ⟨fun h0 ↦ h0.resolve_right (hf.dslope_ne_zero hz), fun h0 ↦ Or.inl h0⟩
  by_cases hz₁0 : z₁ = 0
  · have hz₂0 := (hf_zero_iff z₂ hz₂).mp (hfeq.symm.trans ((hf_zero_iff z₁ hz₁).mpr hz₁0))
    exact hz₁0.trans hz₂0.symm
  by_cases hz₂0 : z₂ = 0
  · have hz₁0' := (hf_zero_iff z₁ hz₁).mp (hfeq.trans ((hf_zero_iff z₂ hz₂).mpr hz₂0))
    exact hz₁0'.trans hz₂0.symm
  by_contra hne
  have hinv_f : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → (f z)⁻¹ = z⁻¹ - a₂ + H z := by
    intro z _ hz0
    have hqz : (dslope f 0 z)⁻¹ = z / f z := by rw [hfA.dslope_eq_div hz0, inv_div]
    have hdiv : (dslope f 0 z)⁻¹ / z = (f z)⁻¹ := by rw [hqz, div_div_cancel_left₀ hz0]
    rw [← hdiv, hq_decomp z]; field_simp [hz0]
  have hinv_eq : z₁⁻¹ - a₂ + H z₁ = z₂⁻¹ - a₂ + H z₂ := by
    rw [← hinv_f z₁ hz₁ hz₁0, ← hinv_f z₂ hz₂ hz₂0, hfeq]
  have hH_sub : H z₁ - H z₂ = (z₁ - z₂) / (z₁ * z₂) := by
    rw [show H z₁ - H z₂ = z₂⁻¹ - z₁⁻¹ by linear_combination hinv_eq]
    field_simp [hz₁0, hz₂0]
  have hlip := hH_lip z₁ hz₁ z₂ hz₂
  rw [hH_sub, norm_div, norm_mul] at hlip
  have hsub_pos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hprod_pos : 0 < ‖z₁‖ * ‖z₂‖ := mul_pos (norm_pos_iff.mpr hz₁0) (norm_pos_iff.mpr hz₂0)
  have hprod_lt : ‖z₁‖ * ‖z₂‖ < 1 := by
    nlinarith [norm_nonneg z₁, norm_nonneg z₂, mem_ball_zero_iff.mp hz₁, mem_ball_zero_iff.mp hz₂]
  rw [div_le_iff₀ hprod_pos] at hlip
  nlinarith

/-- The identity map belongs to `PaperLib.Complex.IsAksentievClassU`. -/
theorem isAksentievClassU_id : IsAksentievClassU id := by
  rw [isAksentievClassU_iff_punctured]
  refine ⟨isNormalizedAnalytic_id, fun z _ hz0 ↦ ⟨hz0, ?_⟩⟩
  rw [id_eq, deriv_id, div_self hz0]; norm_num

/-- The Koebe function `z ↦ z / (1 - z) ^ 2` belongs to `PaperLib.Complex.IsAksentievClassU`. -/
theorem isAksentievClassU_koebe : IsAksentievClassU (fun z : ℂ ↦ z / (1 - z) ^ 2) := by
  let k : ℂ → ℂ := fun z ↦ z / (1 - z) ^ 2
  have h1z_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 :=
    fun z hz ↦ (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hk_d : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt k ((1 + z) / (1 - z) ^ 3) z := fun z hz ↦ by
    have hne := h1z_ne z hz
    have hden : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (-2 * (1 - z)) z :=
      (((hasDerivAt_id' z).const_sub 1).pow 2).congr_deriv (by ring)
    refine ((hasDerivAt_id' z).fun_div hden (pow_ne_zero 2 hne)).congr_deriv ?_
    field_simp [hne]; ring
  rw [isAksentievClassU_iff_punctured]
  refine ⟨isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦ (hk_d z hz).differentiableAt.differentiableWithinAt, by simp,
      by simpa using (hk_d 0 (mem_ball_self one_pos)).deriv⟩, fun z hz hz0 ↦ ?_⟩
  have hne := h1z_ne z hz
  refine ⟨div_ne_zero hz0 (pow_ne_zero 2 hne), ?_⟩
  have halg : (z / k z) ^ 2 * deriv k z - 1 = -z ^ 2 := by
    rw [(hk_d z hz).deriv]; dsimp only [k]; field_simp [hz0, hne]; ring
  rw [halg, norm_neg, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero

/-- Negative witness: `z ↦ z + 2 * z ^ 2` does not belong to
`PaperLib.Complex.IsAksentievClassU`. -/
theorem not_isAksentievClassU_add_two_mul_sq :
    ¬ IsAksentievClassU (fun z : ℂ ↦ z + 2 * z ^ 2) := fun hf ↦ by
  have hne := hf.dslope_ne_zero (z := -1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
  rw [dslope_of_ne _ (by norm_num), slope_def_field] at hne
  exact hne (by ring)

/-- Positive non-vacuity witness for `PaperLib.Complex.IsAksentievClassU`. -/
theorem exists_isAksentievClassU : ∃ f : ℂ → ℂ, IsAksentievClassU f := ⟨id, isAksentievClassU_id⟩

/-- Negative non-tautology witness for `PaperLib.Complex.IsAksentievClassU`. -/
theorem exists_not_isAksentievClassU : ∃ f : ℂ → ℂ, ¬ IsAksentievClassU f :=
  ⟨fun z ↦ z + 2 * z ^ 2, not_isAksentievClassU_add_two_mul_sq⟩

end ClassU

end PaperLib.Complex
