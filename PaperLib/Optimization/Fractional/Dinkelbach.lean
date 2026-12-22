module

public import PaperLib.Optimization.Fractional.DinkelbachFractional
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import PaperLib.Optimization.NonlinearProgramming.Dinkelbach

/-!
# Dinkelbach Value-Function Analysis and Geometric Convergence

Extension of `PaperLib.Optimization.Dinkelbach`
(`PaperLib.Optimization.Fractional.DinkelbachFractional`) with supremum attainment, parametric
optimality-root characterizations, quantitative value-function convexity, Lipschitz continuity, and
strict-antitonicity theory, concave-convex subproblem preservation, and geometric convergence of the
exact Dinkelbach ratio iteration (`λ_{n+1} = f(x_n) / g(x_n)`). Underlying parametric objective
and value-function lemmas delegate to `Optimization.dinkelbachObj` and
`Optimization.dinkelbachVal` from `PaperLib.Optimization.NonlinearProgramming.Dinkelbach`.

## Main declarations

- **Supremum bounds and factorization**: `PaperLib.Optimization.Dinkelbach.le_dinkelbachValue`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue_le`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue_eq_of_isMaxOn`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachGap_eq_sub_mul`.
- **Parametric root equivalence and strict trichotomy**:
  `PaperLib.Optimization.Dinkelbach.isMaxOn_fractionalRatio_iff_dinkelbachGap_eq`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue_eq_zero_iff`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue_pos_iff`.
- **Analytic properties of `PaperLib.Optimization.Dinkelbach.dinkelbachValue`**:
  `PaperLib.Optimization.Dinkelbach.dinkelbachGap_antitone`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachGap_strictAnti`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue_antitoneOn`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue_antitone_univ`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue_le_sub_mul`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue_strictAntiOn`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue_strictAnti`,
  `PaperLib.Optimization.Dinkelbach.bddAbove_image_dinkelbachGap_of_bdd`,
  `PaperLib.Optimization.Dinkelbach.bddAbove_image_dinkelbachGap_of_isCompact`,
  `PaperLib.Optimization.Dinkelbach.convexOn_dinkelbachValue`,
  `PaperLib.Optimization.Dinkelbach.abs_dinkelbachValue_sub_le`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachRoot_unique`.
- **Concave-convex subproblem and exact iterative convergence**:
  `PaperLib.Optimization.Dinkelbach.concaveOn_dinkelbachGap`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachIter_residual_nonneg_zero`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachIter_residual_nonneg_succ`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachIter_residual_nonneg`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachIter_monotone_succ`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachIter_monotone`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachIter_succ_le_optimal`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachIter_le_optimal`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachIter_sub_mul_le`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachIter_sub_le_contraction`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachIter_sub_le_pow`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachIter_tendsto`.

## References

* Zhaohui Yang, Mingzhe Chen, Walid Saad, Wei Xu, Mohammad Shikh-Bahaei, et al.,
  *Energy-Efficient Wireless Communications with Distributed Reconfigurable Intelligent
  Surfaces*, arXiv:2005.00269 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization.Dinkelbach

/-! ### 1. Supremum bounds and exact gap factorization -/

section SupremumBounds

private lemma dinkelbachValue_eq_neg_dinkelbachVal {α : Type*} (f g : α → ℝ) (S : Set α)
    (lam : ℝ) :
    dinkelbachValue f g S lam = -_root_.Optimization.dinkelbachVal (-f) g S (-lam) := by
  rw [dinkelbachValue_def, _root_.Optimization.dinkelbachVal_def, ← Real.sSup_neg]
  congr 1; ext y
  simp only [Set.mem_neg, Set.mem_image, _root_.Optimization.dinkelbachObj_apply, Pi.neg_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by ring⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, by linarith⟩

private lemma bddAbove_fun_of_dinkelbachGap {α : Type*} {f g : α → ℝ} {S : Set α} {lam : ℝ}
    (hbdd : BddAbove (dinkelbachGap f g lam '' S)) :
    BddAbove ((fun x ↦ f x - lam * g x) '' S) := by
  rwa [← funext (dinkelbachGap_apply f g lam)]

private lemma bddBelow_neg_dinkelbachObj {α : Type*} {f g : α → ℝ} {S : Set α} {lam : ℝ}
    (hbdd : BddAbove (dinkelbachGap f g lam '' S)) :
    BddBelow (_root_.Optimization.dinkelbachObj (-f) g (-lam) '' S) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨-M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxM := hM ⟨x, hx, rfl⟩
  rw [dinkelbachGap_apply] at hxM
  rw [_root_.Optimization.dinkelbachObj_apply, Pi.neg_apply]
  linarith

/-- Every feasible point `x ∈ S` yields a lower bound on
`PaperLib.Optimization.Dinkelbach.dinkelbachValue` whenever `(fun x ↦ f x - lam * g x) '' S` is
bounded above. -/
theorem le_dinkelbachValue {α : Type*} {f g : α → ℝ} {S : Set α} {lam : ℝ}
    (hbdd : BddAbove (dinkelbachGap f g lam '' S)) {x : α} (hx : x ∈ S) :
    dinkelbachGap f g lam x ≤ dinkelbachValue f g S lam := by
  have hle := _root_.Optimization.dinkelbachVal_le_of_mem (bddBelow_neg_dinkelbachObj hbdd) hx
  rw [_root_.Optimization.dinkelbachObj_apply, Pi.neg_apply] at hle
  rw [dinkelbachValue_eq_neg_dinkelbachVal, dinkelbachGap_apply]
  linarith

/-- Any uniform upper bound `c` on `dinkelbachGap f g lam` over a nonempty set `S` bounds
`PaperLib.Optimization.Dinkelbach.dinkelbachValue f g S lam` above by `c`. -/
theorem dinkelbachValue_le {α : Type*} {f g : α → ℝ} {S : Set α} {lam c : ℝ}
    (hne : S.Nonempty) (h : ∀ x ∈ S, dinkelbachGap f g lam x ≤ c) :
    dinkelbachValue f g S lam ≤ c := by
  have hbdd_neg : BddBelow (_root_.Optimization.dinkelbachObj (-f) g (-lam) '' S) := by
    refine ⟨-c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxc := h x hx
    rw [dinkelbachGap_apply] at hxc
    rw [_root_.Optimization.dinkelbachObj_apply, Pi.neg_apply]
    linarith
  rw [dinkelbachValue_eq_neg_dinkelbachVal, neg_le,
    _root_.Optimization.le_dinkelbachVal_iff hne hbdd_neg]
  intro x hx
  have hxc := h x hx
  rw [dinkelbachGap_apply] at hxc
  rw [_root_.Optimization.dinkelbachObj_apply, Pi.neg_apply]
  linarith

/-- When `xStar ∈ S` maximizes `dinkelbachGap f g lam` on `S`,
`PaperLib.Optimization.Dinkelbach.dinkelbachValue` equals `dinkelbachGap f g lam xStar`. -/
theorem dinkelbachValue_eq_of_isMaxOn {α : Type*} {f g : α → ℝ} {S : Set α} {lam : ℝ}
    {xStar : α} (hx : xStar ∈ S) (hmax : IsMaxOn (dinkelbachGap f g lam) S xStar) :
    dinkelbachValue f g S lam = dinkelbachGap f g lam xStar := by
  have hmin : IsMinOn (_root_.Optimization.dinkelbachObj (-f) g (-lam)) S xStar :=
    isMinOn_iff.mpr fun x hxs ↦ by
      have hle : dinkelbachGap f g lam x ≤ dinkelbachGap f g lam xStar := hmax hxs
      rw [dinkelbachGap_apply, dinkelbachGap_apply] at hle
      rw [_root_.Optimization.dinkelbachObj_apply, _root_.Optimization.dinkelbachObj_apply,
        Pi.neg_apply, Pi.neg_apply]
      have he1 : -f xStar - -lam * g xStar = -(f xStar - lam * g xStar) := by ring
      have he2 : -f x - -lam * g x = -(f x - lam * g x) := by ring
      linarith
  rw [dinkelbachValue_eq_neg_dinkelbachVal, _root_.Optimization.IsMinOn.dinkelbachVal_eq hx hmin,
    dinkelbachGap_apply, _root_.Optimization.dinkelbachObj_apply, Pi.neg_apply]
  ring

/-- Exact factorization `dinkelbachGap f g lam x = (fractionalRatio f g x - lam) * g x` whenever
`g x ≠ 0`. -/
theorem dinkelbachGap_eq_sub_mul {α : Type*} (f g : α → ℝ) (lam : ℝ) {x : α}
    (hg : g x ≠ 0) :
    dinkelbachGap f g lam x = (fractionalRatio f g x - lam) * g x := by
  rw [dinkelbachGap_apply, ← _root_.Optimization.dinkelbachObj_apply f g lam x,
    _root_.Optimization.dinkelbachObj_eq_mul_div_sub f lam hg, mul_comm, fractionalRatio_apply]

end SupremumBounds

/-! ### 2. Parametric root equivalence and strict trichotomy -/

section OptimalityEquivalence

/-- **Dinkelbach's parametric optimality equivalence**: on a feasible set `S` where `0 < g x`, a
point `xStar ∈ S` maximizes `fractionalRatio f g` on `S` with optimal ratio `lamStar` if and only
if `xStar` maximizes `dinkelbachGap f g lamStar` on `S` with optimal residual `0`. -/
theorem isMaxOn_fractionalRatio_iff_dinkelbachGap_eq {α : Type*} {f g : α → ℝ} {S : Set α}
    (hg : ∀ x ∈ S, 0 < g x) {xStar : α} (hxStar : xStar ∈ S) (lamStar : ℝ) :
    (IsMaxOn (fractionalRatio f g) S xStar ∧ fractionalRatio f g xStar = lamStar) ↔
      (IsMaxOn (dinkelbachGap f g lamStar) S xStar ∧ dinkelbachGap f g lamStar xStar = 0) := by
  refine ⟨fun ⟨hmax, hlam⟩ ↦ ?_, fun ⟨hmax, hzero⟩ ↦ ?_⟩
  · subst hlam
    exact ⟨(isMaxOn_fractionalRatio_iff_dinkelbachGap hxStar hg).mp hmax,
      dinkelbachGap_self (hg xStar hxStar).ne'⟩
  · have hlam : fractionalRatio f g xStar = lamStar :=
      (dinkelbachGap_eq_zero_iff_ratio_eq (hg xStar hxStar)).mp hzero
    subst hlam
    exact ⟨(isMaxOn_fractionalRatio_iff_dinkelbachGap hxStar hg).mpr hmax, rfl⟩

/-- **Dinkelbach's value-function root equivalence**: when `xStar ∈ S` maximizes
`dinkelbachGap f g lamStar` on `S` and `0 < g x` on `S`, `dinkelbachValue f g S lamStar = 0` holds
if and only if `xStar` maximizes `fractionalRatio f g` on `S` with optimal value `lamStar`. -/
theorem dinkelbachValue_eq_zero_iff {α : Type*} {f g : α → ℝ} {S : Set α}
    (hg : ∀ x ∈ S, 0 < g x) {xStar : α} (hxStar : xStar ∈ S) {lamStar : ℝ}
    (hmax : IsMaxOn (dinkelbachGap f g lamStar) S xStar) :
    dinkelbachValue f g S lamStar = 0 ↔
      (IsMaxOn (fractionalRatio f g) S xStar ∧ fractionalRatio f g xStar = lamStar) := by
  rw [dinkelbachValue_eq_of_isMaxOn hxStar hmax,
    isMaxOn_fractionalRatio_iff_dinkelbachGap_eq hg hxStar lamStar]
  exact ⟨fun h ↦ ⟨hmax, h⟩, fun h ↦ h.2⟩

/-- **Sign trichotomy (strictly positive case)**: on a nonempty set `S` with `0 < g x` and bounded
auxiliary objective, `0 < dinkelbachValue f g S lam` holds iff some `x ∈ S` achieves
`lam < fractionalRatio f g x`. -/
theorem dinkelbachValue_pos_iff {α : Type*} {f g : α → ℝ} {S : Set α}
    (hne : S.Nonempty) (hg : ∀ x ∈ S, 0 < g x) {lam : ℝ}
    (hbdd : BddAbove (dinkelbachGap f g lam '' S)) :
    0 < dinkelbachValue f g S lam ↔ ∃ x ∈ S, lam < fractionalRatio f g x := by
  rw [← not_le, dinkelbachValue_nonpos_iff_ratio_le hne (bddAbove_fun_of_dinkelbachGap hbdd) hg]
  push Not
  rfl

end OptimalityEquivalence

/-! ### 3. Analytic properties of `dinkelbachValue` -/

section ValueFunctionProperties

/-- For `0 ≤ g x`, `lam ↦ dinkelbachGap f g lam x` is antitone on `ℝ`. -/
theorem dinkelbachGap_antitone {α : Type*} (f g : α → ℝ) {x : α} (hg : 0 ≤ g x) :
    Antitone (fun lam ↦ dinkelbachGap f g lam x) := by
  intro lam₁ lam₂ hle
  simp only [dinkelbachGap_apply]
  nlinarith

/-- For `0 < g x`, `lam ↦ dinkelbachGap f g lam x` is strictly antitone on `ℝ`. -/
theorem dinkelbachGap_strictAnti {α : Type*} (f g : α → ℝ) {x : α} (hg : 0 < g x) :
    StrictAnti (fun lam ↦ dinkelbachGap f g lam x) := by
  intro lam₁ lam₂ hlt
  simp only [dinkelbachGap_apply]
  nlinarith

/-- `PaperLib.Optimization.Dinkelbach.dinkelbachValue f g S` is `AntitoneOn` any set `I : Set ℝ`
where `dinkelbachGap` is bounded above on `S`, provided `S.Nonempty` and `∀ x ∈ S, 0 ≤ g x`. -/
theorem dinkelbachValue_antitoneOn {α : Type*} {f g : α → ℝ} {S : Set α} {I : Set ℝ}
    (hne : S.Nonempty) (hg : ∀ x ∈ S, 0 ≤ g x)
    (hbdd : ∀ lam ∈ I, BddAbove (dinkelbachGap f g lam '' S)) :
    AntitoneOn (dinkelbachValue f g S) I :=
  fun lam₁ h₁ _ _ hle ↦
    dinkelbachValue_antitone hne hg (bddAbove_fun_of_dinkelbachGap (hbdd lam₁ h₁)) hle

/-- `PaperLib.Optimization.Dinkelbach.dinkelbachValue f g S` is globally `Antitone` when
`S.Nonempty`, `∀ x ∈ S, 0 ≤ g x`, and `dinkelbachGap f g lam '' S` is bounded above for every
`lam : ℝ`. -/
theorem dinkelbachValue_antitone_univ {α : Type*} {f g : α → ℝ} {S : Set α}
    (hne : S.Nonempty) (hg : ∀ x ∈ S, 0 ≤ g x)
    (hbdd : ∀ lam, BddAbove (dinkelbachGap f g lam '' S)) :
    Antitone (dinkelbachValue f g S) :=
  fun _ _ hle ↦ dinkelbachValue_antitone hne hg (bddAbove_fun_of_dinkelbachGap (hbdd _)) hle

/-- **Quantitative linear decrease**: if `m ≤ g x` for all `x ∈ S` and `lam₁ ≤ lam₂`, then
`dinkelbachValue f g S lam₂ ≤ dinkelbachValue f g S lam₁ - (lam₂ - lam₁) * m`. -/
theorem dinkelbachValue_le_sub_mul {α : Type*} {f g : α → ℝ} {S : Set α}
    (hne : S.Nonempty) {m : ℝ} (hm : ∀ x ∈ S, m ≤ g x) {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂)
    (hbdd : BddAbove (dinkelbachGap f g lam₁ '' S)) :
    dinkelbachValue f g S lam₂ ≤ dinkelbachValue f g S lam₁ - (lam₂ - lam₁) * m := by
  have hbdd₁ := bddBelow_neg_dinkelbachObj hbdd
  obtain ⟨M₁, hM₁⟩ := hbdd
  have hbdd₂ : BddAbove (dinkelbachGap f g lam₂ '' S) := by
    refine ⟨M₁ - (lam₂ - lam₁) * m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxM := hM₁ ⟨x, hx, rfl⟩
    have hm_le := mul_le_mul_of_nonneg_left (hm x hx) (sub_nonneg.mpr hle)
    rw [dinkelbachGap_apply] at hxM ⊢
    linarith
  have hsub := _root_.Optimization.mul_le_dinkelbachVal_sub_of_bddBelow hne hm
    (bddBelow_neg_dinkelbachObj hbdd₂) hbdd₁ (neg_le_neg hle)
  rw [dinkelbachValue_eq_neg_dinkelbachVal, dinkelbachValue_eq_neg_dinkelbachVal]
  linarith

/-- If `g` is uniformly bounded below by `m > 0` on `S.Nonempty`, then `dinkelbachValue f g S` is
`StrictAntiOn` every domain `I : Set ℝ` where `dinkelbachGap` is bounded above. -/
theorem dinkelbachValue_strictAntiOn {α : Type*} {f g : α → ℝ} {S : Set α} {I : Set ℝ}
    (hne : S.Nonempty) {m : ℝ} (hm_pos : 0 < m) (hm : ∀ x ∈ S, m ≤ g x)
    (hbdd : ∀ lam ∈ I, BddAbove (dinkelbachGap f g lam '' S)) :
    StrictAntiOn (dinkelbachValue f g S) I := by
  intro lam₁ h₁ lam₂ _ hlt
  have hdec := dinkelbachValue_le_sub_mul hne hm hlt.le (hbdd lam₁ h₁)
  have hpos : 0 < (lam₂ - lam₁) * m := mul_pos (sub_pos.mpr hlt) hm_pos
  linarith

/-- If `g` is uniformly bounded below by `m > 0` on `S.Nonempty` and `dinkelbachGap` is bounded
above for all `lam : ℝ`, then `dinkelbachValue f g S` is globally `StrictAnti`. -/
theorem dinkelbachValue_strictAnti {α : Type*} {f g : α → ℝ} {S : Set α}
    (hne : S.Nonempty) {m : ℝ} (hm_pos : 0 < m) (hm : ∀ x ∈ S, m ≤ g x)
    (hbdd : ∀ lam, BddAbove (dinkelbachGap f g lam '' S)) :
    StrictAnti (dinkelbachValue f g S) := by
  rw [← strictAntiOn_univ]
  exact dinkelbachValue_strictAntiOn hne hm_pos hm fun lam _ ↦ hbdd lam

/-- Uniform upper-boundedness of `dinkelbachGap f g lam '' S` for all `lam : ℝ` whenever `f` is
bounded above and `|g|` is bounded above on `S`. -/
theorem bddAbove_image_dinkelbachGap_of_bdd {α : Type*} {f g : α → ℝ} {S : Set α}
    {Mf Mg : ℝ} (hf : ∀ x ∈ S, f x ≤ Mf) (hg : ∀ x ∈ S, |g x| ≤ Mg) (lam : ℝ) :
    BddAbove (dinkelbachGap f g lam '' S) := by
  refine ⟨Mf + |lam| * Mg, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : f x ≤ Mf := hf x hx
  have h2 : -lam * g x ≤ |lam| * Mg := by
    calc
      -lam * g x ≤ |-lam * g x| := le_abs_self _
      _ = |lam| * |g x| := by rw [abs_mul, abs_neg]
      _ ≤ |lam| * Mg := mul_le_mul_of_nonneg_left (hg x hx) (abs_nonneg lam)
  simp only [dinkelbachGap_apply]
  linarith

/-- Compactness criterion for `BddAbove (dinkelbachGap f g lam '' S)` when `f` and `g` are
continuous on a compact set `S`. -/
theorem bddAbove_image_dinkelbachGap_of_isCompact {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} {S : Set α} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) (lam : ℝ) :
    BddAbove (dinkelbachGap f g lam '' S) := by
  rw [funext (dinkelbachGap_apply f g lam)]
  exact hS.bddAbove_image (hf.sub (continuousOn_const.mul hg))

/-- **Convexity of Dinkelbach's value function**: as the pointwise supremum of affine functions
`lam ↦ f x - lam * g x`, `PaperLib.Optimization.Dinkelbach.dinkelbachValue f g S` is convex on
`Set.univ` whenever `S.Nonempty` and `dinkelbachGap f g lam '' S` is bounded above for every
`lam : ℝ`. -/
theorem convexOn_dinkelbachValue {α : Type*} {f g : α → ℝ} {S : Set α}
    (hne : S.Nonempty) (hbdd : ∀ lam, BddAbove (dinkelbachGap f g lam '' S)) :
    ConvexOn ℝ Set.univ (dinkelbachValue f g S) := by
  have hconc := _root_.Optimization.concaveOn_dinkelbachVal_of_bddBelow (f := -f) (g := g) hne
    fun r ↦ by simpa only [neg_neg] using bddBelow_neg_dinkelbachObj (hbdd (-r))
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
  have hc := hconc.2 (Set.mem_univ (-lam₁)) (Set.mem_univ (-lam₂)) ha hb hab
  simp only [smul_eq_mul, dinkelbachValue_eq_neg_dinkelbachVal] at hc ⊢
  rw [show a * (-lam₁) + b * (-lam₂) = -(a * lam₁ + b * lam₂) by ring] at hc
  linarith

/-- **Global Lipschitz continuity of `dinkelbachValue`**: if `S.Nonempty`, `|g x| ≤ M` on `S`, and
`dinkelbachGap f g lam '' S` is bounded above for every `lam`, then
`|dinkelbachValue f g S lam₁ - dinkelbachValue f g S lam₂| ≤ M * |lam₁ - lam₂|`. -/
theorem abs_dinkelbachValue_sub_le {α : Type*} {f g : α → ℝ} {S : Set α}
    (hne : S.Nonempty) {M : ℝ} (hg : ∀ x ∈ S, |g x| ≤ M)
    (hbdd : ∀ lam, BddAbove (dinkelbachGap f g lam '' S)) (lam₁ lam₂ : ℝ) :
    |dinkelbachValue f g S lam₁ - dinkelbachValue f g S lam₂| ≤ M * |lam₁ - lam₂| := by
  have hM0 : 0 ≤ M := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact (abs_nonneg _).trans (hg x₀ hx₀)
  have hlip := _root_.Optimization.lipschitzWith_abs_dinkelbachVal_of_bddBelow (f := -f) (g := g)
    hne hg fun r ↦ by simpa only [neg_neg] using bddBelow_neg_dinkelbachObj (hbdd (-r))
  have hd := hlip.dist_le_mul (-lam₁) (-lam₂)
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal M hM0] at hd
  rw [dinkelbachValue_eq_neg_dinkelbachVal, dinkelbachValue_eq_neg_dinkelbachVal]
  simpa only [neg_sub_neg, abs_sub_comm] using hd

/-- **Uniqueness of Dinkelbach root**: if `0 < g x` on `S` and both `(x₁, lam₁)` and `(x₂, lam₂)`
achieve zero auxiliary maximum on `S`, then `lam₁ = lam₂`. -/
theorem dinkelbachRoot_unique {α : Type*} {f g : α → ℝ} {S : Set α}
    (hg : ∀ x ∈ S, 0 < g x) {x₁ x₂ : α} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) {lam₁ lam₂ : ℝ}
    (hmax₁ : IsMaxOn (dinkelbachGap f g lam₁) S x₁) (hzero₁ : dinkelbachGap f g lam₁ x₁ = 0)
    (hmax₂ : IsMaxOn (dinkelbachGap f g lam₂) S x₂) (hzero₂ : dinkelbachGap f g lam₂ x₂ = 0) :
    lam₁ = lam₂ := by
  obtain ⟨hf₁, hr₁⟩ :=
    (isMaxOn_fractionalRatio_iff_dinkelbachGap_eq hg hx₁ lam₁).mpr ⟨hmax₁, hzero₁⟩
  obtain ⟨hf₂, hr₂⟩ :=
    (isMaxOn_fractionalRatio_iff_dinkelbachGap_eq hg hx₂ lam₂).mpr ⟨hmax₂, hzero₂⟩
  exact le_antisymm (hr₁ ▸ hr₂ ▸ hf₂ hx₁) (hr₂ ▸ hr₁ ▸ hf₁ hx₂)

end ValueFunctionProperties

/-! ### 4. Concave-convex structure of the parametric subproblem -/

section ConcaveConvexSubproblem

/-- **Concave-convex subproblem preservation**: if `f` is concave on `S`, `g` is convex on `S`,
and `0 ≤ lam`, then `dinkelbachGap f g lam` is concave on `S`. -/
theorem concaveOn_dinkelbachGap {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f g : E → ℝ} {S : Set E} (hf : ConcaveOn ℝ S f) (hg : ConvexOn ℝ S g)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ConcaveOn ℝ S (dinkelbachGap f g lam) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hf' := hf.2 hx hy ha hb hab
  have hg' := hg.2 hx hy ha hb hab
  simp only [dinkelbachGap_apply, smul_eq_mul] at hf' hg' ⊢
  nlinarith

end ConcaveConvexSubproblem

/-! ### 5. Exact Dinkelbach iterative algorithm and geometric convergence -/

section DinkelbachAlgorithm

/-- At iteration `0`, if `lam 0 ≤ fractionalRatio f g x₀` for some `x₀ ∈ S`, then the maximized
auxiliary residual `dinkelbachGap f g (lam 0) (x 0)` is nonnegative. -/
theorem dinkelbachIter_residual_nonneg_zero {α : Type*} {f g : α → ℝ} {S : Set α}
    (hg : ∀ x ∈ S, 0 < g x) {x : ℕ → α} {lam : ℕ → ℝ}
    (hmax : ∀ n, IsMaxOn (dinkelbachGap f g (lam n)) S (x n))
    {x₀ : α} (hx₀ : x₀ ∈ S) (hlam₀ : lam 0 ≤ fractionalRatio f g x₀) :
    0 ≤ dinkelbachGap f g (lam 0) (x 0) :=
  ((dinkelbachGap_nonneg_iff_ratio_ge (hg x₀ hx₀)).mpr hlam₀).trans (hmax 0 hx₀)

/-- For every `n : ℕ`, the updated parameter `lam (n + 1) = fractionalRatio f g (x n)` yields a
nonnegative maximized auxiliary residual `0 ≤ dinkelbachGap f g (lam (n + 1)) (x (n + 1))`. -/
theorem dinkelbachIter_residual_nonneg_succ {α : Type*} {f g : α → ℝ} {S : Set α}
    {x : ℕ → α} {lam : ℕ → ℝ} (hx : ∀ n, x n ∈ S) (hg : ∀ x ∈ S, 0 < g x)
    (hlam : ∀ n, lam (n + 1) = fractionalRatio f g (x n))
    (hmax : ∀ n, IsMaxOn (dinkelbachGap f g (lam n)) S (x n)) (n : ℕ) :
    0 ≤ dinkelbachGap f g (lam (n + 1)) (x (n + 1)) := by
  have hzero : dinkelbachGap f g (lam (n + 1)) (x n) = 0 := by
    rw [hlam n]
    exact dinkelbachGap_self (hg (x n) (hx n)).ne'
  rw [← hzero]
  exact hmax (n + 1) (hx n)

/-- Residual nonnegativity for all `n : ℕ` when `lam 0` is initialized below
`fractionalRatio f g x₀` for some feasible `x₀ ∈ S`. -/
theorem dinkelbachIter_residual_nonneg {α : Type*} {f g : α → ℝ} {S : Set α}
    {x : ℕ → α} {lam : ℕ → ℝ} (hx : ∀ n, x n ∈ S) (hg : ∀ x ∈ S, 0 < g x)
    (hlam : ∀ n, lam (n + 1) = fractionalRatio f g (x n))
    (hmax : ∀ n, IsMaxOn (dinkelbachGap f g (lam n)) S (x n))
    {x₀ : α} (hx₀ : x₀ ∈ S) (hlam₀ : lam 0 ≤ fractionalRatio f g x₀) (n : ℕ) :
    0 ≤ dinkelbachGap f g (lam n) (x n) := by
  cases n with
  | zero => exact dinkelbachIter_residual_nonneg_zero hg hmax hx₀ hlam₀
  | succ k => exact dinkelbachIter_residual_nonneg_succ hx hg hlam hmax k

/-- Unconditional monotonicity of the shifted parameter sequence `n ↦ lam (n + 1)`. -/
theorem dinkelbachIter_monotone_succ {α : Type*} {f g : α → ℝ} {S : Set α}
    {x : ℕ → α} {lam : ℕ → ℝ} (hx : ∀ n, x n ∈ S) (hg : ∀ x ∈ S, 0 < g x)
    (hlam : ∀ n, lam (n + 1) = fractionalRatio f g (x n))
    (hmax : ∀ n, IsMaxOn (dinkelbachGap f g (lam n)) S (x n)) :
    Monotone (fun n ↦ lam (n + 1)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hres := dinkelbachIter_residual_nonneg_succ hx hg hlam hmax n
  exact ((dinkelbachGap_nonneg_iff_ratio_ge (hg (x (n + 1)) (hx (n + 1)))).mp hres).trans_eq
    (hlam (n + 1)).symm

/-- Full monotonicity `Monotone lam` when `lam 0 ≤ fractionalRatio f g x₀` for some `x₀ ∈ S`. -/
theorem dinkelbachIter_monotone {α : Type*} {f g : α → ℝ} {S : Set α}
    {x : ℕ → α} {lam : ℕ → ℝ} (hx : ∀ n, x n ∈ S) (hg : ∀ x ∈ S, 0 < g x)
    (hlam : ∀ n, lam (n + 1) = fractionalRatio f g (x n))
    (hmax : ∀ n, IsMaxOn (dinkelbachGap f g (lam n)) S (x n))
    {x₀ : α} (hx₀ : x₀ ∈ S) (hlam₀ : lam 0 ≤ fractionalRatio f g x₀) :
    Monotone lam := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hres := dinkelbachIter_residual_nonneg hx hg hlam hmax hx₀ hlam₀ n
  exact ((dinkelbachGap_nonneg_iff_ratio_ge (hg (x n) (hx n))).mp hres).trans_eq (hlam n).symm

/-- Every updated parameter `lam (n + 1)` is bounded above by the optimal fractional value
`fractionalRatio f g xStar`. -/
theorem dinkelbachIter_succ_le_optimal {α : Type*} {f g : α → ℝ} {S : Set α}
    {x : ℕ → α} {lam : ℕ → ℝ} (hx : ∀ n, x n ∈ S)
    (hlam : ∀ n, lam (n + 1) = fractionalRatio f g (x n))
    {xStar : α} (hmaxStar : IsMaxOn (fractionalRatio f g) S xStar) (n : ℕ) :
    lam (n + 1) ≤ fractionalRatio f g xStar := by
  rw [hlam n]
  exact hmaxStar (hx n)

/-- Every parameter `lam n` (`n : ℕ`) is bounded above by `fractionalRatio f g xStar` when
`lam 0 ≤ fractionalRatio f g x₀` for some `x₀ ∈ S`. -/
theorem dinkelbachIter_le_optimal {α : Type*} {f g : α → ℝ} {S : Set α}
    {x : ℕ → α} {lam : ℕ → ℝ} (hx : ∀ n, x n ∈ S)
    (hlam : ∀ n, lam (n + 1) = fractionalRatio f g (x n))
    {xStar : α} (hmaxStar : IsMaxOn (fractionalRatio f g) S xStar)
    {x₀ : α} (hx₀ : x₀ ∈ S) (hlam₀ : lam 0 ≤ fractionalRatio f g x₀) (n : ℕ) :
    lam n ≤ fractionalRatio f g xStar := by
  cases n with
  | zero => exact hlam₀.trans (hmaxStar hx₀)
  | succ k => exact dinkelbachIter_succ_le_optimal hx hlam hmaxStar k

/-- **One-step weighted optimality gap bound**: for `lamStar = fractionalRatio f g xStar`,
`(lamStar - lam (n + 1)) * g (x n) ≤ (lamStar - lam n) * (g (x n) - g xStar)`. -/
theorem dinkelbachIter_sub_mul_le {α : Type*} {f g : α → ℝ} {S : Set α}
    {x : ℕ → α} {lam : ℕ → ℝ} (hx : ∀ n, x n ∈ S) (hg : ∀ x ∈ S, 0 < g x)
    (hlam : ∀ n, lam (n + 1) = fractionalRatio f g (x n))
    (hmax : ∀ n, IsMaxOn (dinkelbachGap f g (lam n)) S (x n))
    {xStar : α} (hxStar : xStar ∈ S) (n : ℕ) :
    (fractionalRatio f g xStar - lam (n + 1)) * g (x n) ≤
      (fractionalRatio f g xStar - lam n) * (g (x n) - g xStar) := by
  have hmin : IsMinOn (_root_.Optimization.dinkelbachObj (-f) g (-lam n)) S (x n) :=
    isMinOn_iff.mpr fun y hy ↦ by
      have hle : dinkelbachGap f g (lam n) y ≤ dinkelbachGap f g (lam n) (x n) := hmax n hy
      rw [dinkelbachGap_apply, dinkelbachGap_apply] at hle
      rw [_root_.Optimization.dinkelbachObj_apply, _root_.Optimization.dinkelbachObj_apply,
        Pi.neg_apply, Pi.neg_apply]
      have he1 : -f (x n) - -lam n * g (x n) = -(f (x n) - lam n * g (x n)) := by ring
      have he2 : -f y - -lam n * g y = -(f y - lam n * g y) := by ring
      linarith
  have hstep := _root_.Optimization.dinkelbachStep_sub_mul_le hxStar
    (hg (x n) (hx n)).ne' (hg xStar hxStar).ne' hmin
  rw [hlam n]
  simp only [fractionalRatio_apply, Pi.neg_apply] at hstep ⊢
  have h1 : (-f xStar / g xStar) = -(f xStar / g xStar) := by ring
  have h2 : (-f (x n) / g (x n)) = -(f (x n) / g (x n)) := by ring
  rw [h1, h2] at hstep
  linarith [show (f xStar / g xStar - f (x n) / g (x n)) * g (x n) =
    (-(f (x n) / g (x n)) - -(f xStar / g xStar)) * g (x n) by ring,
    show (f xStar / g xStar - lam n) * (g (x n) - g xStar) =
    (-lam n - -(f xStar / g xStar)) * (g (x n) - g xStar) by ring]

/-- **One-step relative error contraction**: for `lamStar = fractionalRatio f g xStar` and every
`n : ℕ`, `0 ≤ lamStar - lam (n + 1) ≤ (1 - g xStar / g (x n)) * (lamStar - lam n)`. -/
theorem dinkelbachIter_sub_le_contraction {α : Type*} {f g : α → ℝ} {S : Set α}
    {x : ℕ → α} {lam : ℕ → ℝ} (hx : ∀ n, x n ∈ S) (hg : ∀ x ∈ S, 0 < g x)
    (hlam : ∀ n, lam (n + 1) = fractionalRatio f g (x n))
    (hmax : ∀ n, IsMaxOn (dinkelbachGap f g (lam n)) S (x n))
    {xStar : α} (hxStar : xStar ∈ S) (hmaxStar : IsMaxOn (fractionalRatio f g) S xStar)
    (n : ℕ) :
    0 ≤ fractionalRatio f g xStar - lam (n + 1) ∧
      fractionalRatio f g xStar - lam (n + 1) ≤
        (1 - g xStar / g (x n)) * (fractionalRatio f g xStar - lam n) := by
  refine ⟨sub_nonneg.mpr (dinkelbachIter_succ_le_optimal hx hlam hmaxStar n), ?_⟩
  have hmul := dinkelbachIter_sub_mul_le hx hg hlam hmax hxStar n
  have hgn : 0 < g (x n) := hg (x n) (hx n)
  have hdiv : fractionalRatio f g xStar - lam (n + 1) ≤
      (fractionalRatio f g xStar - lam n) * (g (x n) - g xStar) / g (x n) :=
    (le_div_iff₀ hgn).mpr hmul
  have hrew : (fractionalRatio f g xStar - lam n) * (g (x n) - g xStar) / g (x n) =
      (1 - g xStar / g (x n)) * (fractionalRatio f g xStar - lam n) := by
    field_simp [hgn.ne']
  rwa [hrew] at hdiv

/-- **Geometric error decay**: when `lam 0 ≤ fractionalRatio f g x₀` (`x₀ ∈ S`) and `g x ≤ M` on
`S`, the optimality gap satisfies
`0 ≤ lamStar - lam n ≤ (1 - g xStar / M) ^ n * (lamStar - lam 0)` for all `n : ℕ`. -/
theorem dinkelbachIter_sub_le_pow {α : Type*} {f g : α → ℝ} {S : Set α}
    {x : ℕ → α} {lam : ℕ → ℝ} (hx : ∀ n, x n ∈ S) (hg : ∀ x ∈ S, 0 < g x)
    (hlam : ∀ n, lam (n + 1) = fractionalRatio f g (x n))
    (hmax : ∀ n, IsMaxOn (dinkelbachGap f g (lam n)) S (x n))
    {xStar : α} (hxStar : xStar ∈ S) (hmaxStar : IsMaxOn (fractionalRatio f g) S xStar)
    {x₀ : α} (hx₀ : x₀ ∈ S) (hlam₀ : lam 0 ≤ fractionalRatio f g x₀)
    {M : ℝ} (hM : ∀ x ∈ S, g x ≤ M) (n : ℕ) :
    0 ≤ fractionalRatio f g xStar - lam n ∧
      fractionalRatio f g xStar - lam n ≤
        (1 - g xStar / M) ^ n * (fractionalRatio f g xStar - lam 0) := by
  have hgStar : 0 < g xStar := hg xStar hxStar
  have hM_pos : 0 < M := hgStar.trans_le (hM xStar hxStar)
  have hq_nonneg : 0 ≤ 1 - g xStar / M :=
    sub_nonneg.mpr ((div_le_one hM_pos).mpr (hM xStar hxStar))
  induction n with
  | zero =>
    refine ⟨sub_nonneg.mpr (hlam₀.trans (hmaxStar hx₀)), by simp⟩
  | succ k ih =>
    obtain ⟨hnonneg_k, hbound_k⟩ := ih
    obtain ⟨hnonneg_succ, hcontr⟩ :=
      dinkelbachIter_sub_le_contraction hx hg hlam hmax hxStar hmaxStar k
    have hgn : 0 < g (x k) := hg (x k) (hx k)
    have hdiv_le : g xStar / M ≤ g xStar / g (x k) :=
      div_le_div_of_nonneg_left hgStar.le hgn (hM (x k) (hx k))
    have hfactor : 1 - g xStar / g (x k) ≤ 1 - g xStar / M := by linarith
    refine ⟨hnonneg_succ, ?_⟩
    calc
      fractionalRatio f g xStar - lam (k + 1)
        ≤ (1 - g xStar / g (x k)) * (fractionalRatio f g xStar - lam k) := hcontr
      _ ≤ (1 - g xStar / M) * (fractionalRatio f g xStar - lam k) :=
          mul_le_mul_of_nonneg_right hfactor hnonneg_k
      _ ≤ (1 - g xStar / M) * ((1 - g xStar / M) ^ k * (fractionalRatio f g xStar - lam 0)) :=
          mul_le_mul_of_nonneg_left hbound_k hq_nonneg
      _ = (1 - g xStar / M) ^ (k + 1) * (fractionalRatio f g xStar - lam 0) := by
          rw [pow_succ']; ring

/-- **Linear (geometric) convergence of Dinkelbach's algorithm**: under the hypotheses of
`PaperLib.Optimization.Dinkelbach.dinkelbachIter_sub_le_pow`, `lam n` converges to
`fractionalRatio f g xStar` as `n → ∞`. -/
theorem dinkelbachIter_tendsto {α : Type*} {f g : α → ℝ} {S : Set α}
    {x : ℕ → α} {lam : ℕ → ℝ} (hx : ∀ n, x n ∈ S) (hg : ∀ x ∈ S, 0 < g x)
    (hlam : ∀ n, lam (n + 1) = fractionalRatio f g (x n))
    (hmax : ∀ n, IsMaxOn (dinkelbachGap f g (lam n)) S (x n))
    {xStar : α} (hxStar : xStar ∈ S) (hmaxStar : IsMaxOn (fractionalRatio f g) S xStar)
    {x₀ : α} (hx₀ : x₀ ∈ S) (hlam₀ : lam 0 ≤ fractionalRatio f g x₀)
    {M : ℝ} (hM : ∀ x ∈ S, g x ≤ M) :
    Filter.Tendsto lam Filter.atTop (nhds (fractionalRatio f g xStar)) := by
  have hgStar : 0 < g xStar := hg xStar hxStar
  have hM_pos : 0 < M := hgStar.trans_le (hM xStar hxStar)
  have hq_nonneg : 0 ≤ 1 - g xStar / M :=
    sub_nonneg.mpr ((div_le_one hM_pos).mpr (hM xStar hxStar))
  have hq_lt_one : 1 - g xStar / M < 1 := by
    linarith [div_pos hgStar hM_pos]
  have hpow : Filter.Tendsto
      (fun n : ℕ ↦ (1 - g xStar / M) ^ n * (fractionalRatio f g xStar - lam 0))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const
      (fractionalRatio f g xStar - lam 0)
  have hgap : Filter.Tendsto (fun n ↦ fractionalRatio f g xStar - lam n) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun n ↦ (dinkelbachIter_sub_le_pow hx hg hlam hmax hxStar hmaxStar hx₀ hlam₀ hM n).1)
      (fun n ↦ (dinkelbachIter_sub_le_pow hx hg hlam hmax hxStar hmaxStar hx₀ hlam₀ hM n).2)
  have hsub := tendsto_const_nhds (x := fractionalRatio f g xStar) |>.sub hgap
  simpa using hsub

end DinkelbachAlgorithm

end PaperLib.Optimization.Dinkelbach
