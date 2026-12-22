module

public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extended-Real Dini Derivatives, Zygmund Monotonicity, and the Darboux Hierarchy

This module develops the calculus of the four extended-real Dini derivatives (`EReal`-valued
one-sided upper and lower limit slopes) of functions `f : ℝ → ℝ`, establishes the
Zygmund–Scheeffer–Dini monotonicity, Lipschitz, and constant-difference rigidity theorems allowing
countable exceptional sets, and formalizes the intermediate-value (`IsDarbouxOn`) hierarchy
separating continuous functions, exact derivatives, and Darboux functions on `ℝ`.

Because `EReal` is a `CompleteLinearOrder` and both punctured one-sided neighborhood filters
`𝓝[>] x` and `𝓝[<] x` satisfy `Filter.NeBot` at every `x : ℝ`, the four Dini derivatives require
no boundedness hypotheses and have zero totalized junk values.

## Main declarations

* `Real.upperRightDini`, `Real.lowerRightDini`, `Real.upperLeftDini`, `Real.lowerLeftDini`:
  the four `EReal`-valued Dini derivatives $D^+ f(x)$, $D_+ f(x)$, $D^- f(x)$, and $D_- f(x)$.
* `Real.IsDarbouxOn`: the intermediate-value (Darboux) property on a subset `s : Set ℝ`.
* `Real.lowerRightDini_le_upperRightDini`, `Real.lowerLeftDini_le_upperLeftDini`,
  `Real.upperRightDini_neg`, `Real.upperLeftDini_comp_neg`, `Real.upperRightDini_add_linear`:
  ordering, negation, reflection, and unconditional affine-shift laws for Dini derivatives.
* `IsLocalMax.upperRightDini_nonpos`, `IsLocalMax.lowerLeftDini_nonneg`,
  `IsLocalMin.lowerRightDini_nonneg`, `IsLocalMin.upperLeftDini_nonpos`: one-sided Fermat rules at
  local extrema.
* `Real.hasDerivWithinAt_Ioi_iff_dini`, `Real.hasDerivWithinAt_Iio_iff_dini`,
  `Real.hasDerivAt_iff_dini`: exact equivalences between classical one-sided/two-sided derivatives
  and matching finite Dini derivatives.
* `Real.monotoneOn_of_upperRightDini_nonneg_off_countable`,
  `Real.antitoneOn_of_lowerRightDini_nonpos_off_countable`,
  `Real.monotoneOn_of_upperLeftDini_nonneg_off_countable`,
  `Real.antitoneOn_of_lowerLeftDini_nonpos_off_countable`: the Zygmund–Scheeffer–Dini monotonicity
  and antitonicity criteria off a countable exceptional set.
* `Real.lipschitzOnWith_iff_dini_off_countable`: equivalence between `K`-Lipschitz continuity on a
  convex set and the two-sided Dini bound `-K ≤ D^+ f(x)` and `D_+ f(x) ≤ K` off a countable set.
* `Real.eq_sub_of_upperRightDini_eq_off_countable`: Scheeffer's 1884 theorem that two continuous
  functions on a convex set with equal finite upper right Dini derivatives off a countable set
  differ by a constant.
* `Real.isDarbouxOn_iff_image_Icc`, `Convex.isDarbouxOn_iff_forall_convex_image`,
  `ContinuousOn.isDarbouxOn`, `Real.isDarbouxOn_of_hasDerivWithinAt`,
  `MonotoneOn.continuousOn_iff_isDarbouxOn`, `AntitoneOn.continuousOn_iff_isDarbouxOn`:
  interval-image characterizations, continuity and derivative bridges, and monotone Darboux
  rigidity.
* `Real.neg_cantorFunction_zygmund_sharpness`: sharpness witness `-TauCeti.cantorFunction` showing
  that `E.Countable` in Zygmund's criterion cannot be weakened to Lebesgue nullity
  `MeasureTheory.volume E = 0`.
* `Real.not_isDarbouxOn_indicator_Ici`: negative witness showing that the step indicator
  `Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))` fails `Real.IsDarbouxOn _ Set.univ`.
* `Real.oscillatingCos`, `Real.isDarbouxOn_oscillatingCos`, `Real.not_continuousAt_oscillatingCos`,
  `Real.exists_hasDerivAt_oscillatingCos_zero`, `Real.exists_hasDerivAt_oscillatingCos_iff`:
  strict separation `Continuous ⊊ Derivative ⊊ IsDarboux` via `x ↦ cos (1 / x)` extended by `c` at
  `0`, which is a global derivative if and only if `c = 0` and Darboux on `ℝ` if and only if
  `c ∈ [-1, 1]`.

## References

* Ziliang Lyu, Xiangru Xu, Yiguang Hong, *Small-Gain Theorem for Safety Verification of
  Interconnected Systems*, arXiv:2011.09173 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace Real

/-! ### 1. Extended-Real Dini Derivatives and the Darboux Predicate -/

/-- The upper right Dini derivative $D^+ f(x) = \limsup_{y \to x^+} \frac{f(y) - f(x)}{y - x}$,
valued in the extended real line `EReal`. -/
noncomputable def upperRightDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  Filter.limsup (fun y ↦ ((slope f x y : ℝ) : EReal)) (𝓝[>] x)

/-- The lower right Dini derivative $D_+ f(x) = \liminf_{y \to x^+} \frac{f(y) - f(x)}{y - x}$,
valued in the extended real line `EReal`. -/
noncomputable def lowerRightDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  Filter.liminf (fun y ↦ ((slope f x y : ℝ) : EReal)) (𝓝[>] x)

/-- The upper left Dini derivative $D^- f(x) = \limsup_{y \to x^-} \frac{f(y) - f(x)}{y - x}$,
valued in the extended real line `EReal`. -/
noncomputable def upperLeftDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  Filter.limsup (fun y ↦ ((slope f x y : ℝ) : EReal)) (𝓝[<] x)

/-- The lower left Dini derivative $D_- f(x) = \liminf_{y \to x^-} \frac{f(y) - f(x)}{y - x}$,
valued in the extended real line `EReal`. -/
noncomputable def lowerLeftDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  Filter.liminf (fun y ↦ ((slope f x y : ℝ) : EReal)) (𝓝[<] x)

/-- Definitional expansion of `Real.upperRightDini`. -/
theorem upperRightDini_def (f : ℝ → ℝ) (x : ℝ) :
    upperRightDini f x = Filter.limsup (fun y ↦ ((slope f x y : ℝ) : EReal)) (𝓝[>] x) := rfl

/-- Definitional expansion of `Real.lowerRightDini`. -/
theorem lowerRightDini_def (f : ℝ → ℝ) (x : ℝ) :
    lowerRightDini f x = Filter.liminf (fun y ↦ ((slope f x y : ℝ) : EReal)) (𝓝[>] x) := rfl

/-- Definitional expansion of `Real.upperLeftDini`. -/
theorem upperLeftDini_def (f : ℝ → ℝ) (x : ℝ) :
    upperLeftDini f x = Filter.limsup (fun y ↦ ((slope f x y : ℝ) : EReal)) (𝓝[<] x) := rfl

/-- Definitional expansion of `Real.lowerLeftDini`. -/
theorem lowerLeftDini_def (f : ℝ → ℝ) (x : ℝ) :
    lowerLeftDini f x = Filter.liminf (fun y ↦ ((slope f x y : ℝ) : EReal)) (𝓝[<] x) := rfl

/-- Local congruence for `upperRightDini`: agreement on a punctured right neighborhood and at the
basepoint preserves the upper right Dini derivative. -/
theorem upperRightDini_congr {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝[>] x] g) (hx : f x = g x) :
    upperRightDini f x = upperRightDini g x :=
  Filter.limsup_congr <| h.mono fun y hy ↦ by simp [slope, hy, hx]

/-- Local congruence for `lowerRightDini`: agreement on a punctured right neighborhood and at the
basepoint preserves the lower right Dini derivative. -/
theorem lowerRightDini_congr {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝[>] x] g) (hx : f x = g x) :
    lowerRightDini f x = lowerRightDini g x :=
  Filter.liminf_congr <| h.mono fun y hy ↦ by simp [slope, hy, hx]

/-- Local congruence for `upperLeftDini`: agreement on a punctured left neighborhood and at the
basepoint preserves the upper left Dini derivative. -/
theorem upperLeftDini_congr {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝[<] x] g) (hx : f x = g x) :
    upperLeftDini f x = upperLeftDini g x :=
  Filter.limsup_congr <| h.mono fun y hy ↦ by simp [slope, hy, hx]

/-- Local congruence for `lowerLeftDini`: agreement on a punctured left neighborhood and at the
basepoint preserves the lower left Dini derivative. -/
theorem lowerLeftDini_congr {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝[<] x] g) (hx : f x = g x) :
    lowerLeftDini f x = lowerLeftDini g x :=
  Filter.liminf_congr <| h.mono fun y hy ↦ by simp [slope, hy, hx]

/-- A function `f : ℝ → ℝ` has the *Darboux (intermediate-value) property* on `s : Set ℝ` if for
every `a ∈ s` and `b ∈ s` with `a ≤ b`, every value between `f a` and `f b` is attained on the
closed interval `Set.Icc a b`. -/
def IsDarbouxOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a ≤ b → Set.uIcc (f a) (f b) ⊆ f '' Set.Icc a b

/-- Unfolding equivalence for `Real.IsDarbouxOn`. -/
@[simp, grind =]
theorem isDarbouxOn_iff {f : ℝ → ℝ} {s : Set ℝ} :
    IsDarbouxOn f s ↔
      ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a ≤ b → Set.uIcc (f a) (f b) ⊆ f '' Set.Icc a b :=
  Iff.rfl

/-- `IsDarbouxOn` is antitone in the domain subset. -/
theorem IsDarbouxOn.mono {f : ℝ → ℝ} {s t : Set ℝ} (hf : IsDarbouxOn f t) (hst : s ⊆ t) :
    IsDarbouxOn f s :=
  fun _ ha _ hb hab ↦ hf (hst ha) (hst hb) hab

/-- Every function vacuously satisfies `IsDarbouxOn` on the empty set. -/
theorem isDarbouxOn_empty (f : ℝ → ℝ) : IsDarbouxOn f ∅ := by simp

/-- Every function satisfies `IsDarbouxOn` on a singleton `{x}`. -/
theorem isDarbouxOn_singleton (f : ℝ → ℝ) (x : ℝ) : IsDarbouxOn f {x} := by
  intro a ha b hb _
  rcases mem_singleton_iff.mp ha with rfl
  rcases mem_singleton_iff.mp hb with rfl
  simp

/-- Every constant function satisfies `IsDarbouxOn` on any set `s`. -/
theorem isDarbouxOn_const (c : ℝ) (s : Set ℝ) : IsDarbouxOn (fun _ ↦ c) s := by
  intro a _ _ _ hab y hy
  rw [uIcc_self, mem_singleton_iff] at hy
  exact ⟨a, left_mem_Icc.mpr hab, hy.symm⟩

/-- Non-degenerate negative witness for `Real.IsDarbouxOn`: the indicator function of `[0, ∞)`
takes values `0` at `-1` and `1` at `1` while omitting `1 / 2`, hence fails `IsDarbouxOn` on
`Set.univ`. -/
theorem not_isDarbouxOn_indicator_Ici :
    ¬ IsDarbouxOn (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))) Set.univ := by
  intro h
  have hmem : (1 / 2 : ℝ) ∈ Set.uIcc
      (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (-1))
      (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) 1) := by
    rw [Set.indicator_of_notMem (by norm_num), Set.indicator_of_mem (by norm_num),
      uIcc_of_le zero_le_one]
    norm_num
  obtain ⟨x, -, hx⟩ := h (mem_univ (-1)) (mem_univ 1) (by norm_num) hmem
  by_cases hx0 : (0 : ℝ) ≤ x
  · rw [Set.indicator_of_mem hx0] at hx; norm_num at hx
  · rw [Set.indicator_of_notMem hx0] at hx; norm_num at hx

/-- Pointwise negation preserves `IsDarbouxOn`. -/
theorem IsDarbouxOn.neg {f : ℝ → ℝ} {s : Set ℝ} (hf : IsDarbouxOn f s) :
    IsDarbouxOn (fun x ↦ -f x) s := by
  intro a ha b hb hab y hy
  have hy' : -y ∈ Set.uIcc (f a) (f b) := by
    rw [mem_uIcc] at hy ⊢
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, hfx⟩ := hf ha hb hab hy'
  exact ⟨x, hx, by linarith⟩

/-- Pointwise negation preserves and reflects `IsDarbouxOn`. -/
theorem isDarbouxOn_neg_iff {f : ℝ → ℝ} {s : Set ℝ} :
    IsDarbouxOn (fun x ↦ -f x) s ↔ IsDarbouxOn f s :=
  ⟨fun h ↦ by simpa using h.neg, IsDarbouxOn.neg⟩

/-! ### 2. Duality, Affine Perturbations, Local Extrema, and Classical Derivatives -/

private lemma slope_neg_fun (f : ℝ → ℝ) (x y : ℝ) :
    slope (fun t ↦ -f t) x y = -slope f x y := by simp only [slope_def_field]; ring

private lemma slope_comp_neg (f : ℝ → ℝ) (x y : ℝ) :
    slope (fun t ↦ f (-t)) x y = -slope f (-x) (-y) := by
  simp only [slope_def_field, show -y - -x = -(y - x) by ring, div_neg, neg_neg]

private lemma slope_add_linear_of_ne (f : ℝ → ℝ) (c d x : ℝ) {y : ℝ} (hy : y ≠ x) :
    slope (fun t ↦ f t + (c * t + d)) x y = slope f x y + c := by
  have hsub : y - x ≠ 0 := sub_ne_zero.mpr hy
  simp only [slope_def_field]; field_simp [hsub]; ring

private lemma map_neg_nhdsLT_eq (x : ℝ) : Filter.map Neg.neg (𝓝[<] x) = 𝓝[>] (-x) := by
  simpa [image_neg_Iio] using (Homeomorph.neg ℝ).isEmbedding.map_nhdsWithin_eq (Set.Iio x) x

private lemma map_neg_nhdsGT_eq (x : ℝ) : Filter.map Neg.neg (𝓝[>] x) = 𝓝[<] (-x) := by
  simpa [image_neg_Ioi] using (Homeomorph.neg ℝ).isEmbedding.map_nhdsWithin_eq (Set.Ioi x) x

/-- At every point `x : ℝ`, the lower right Dini derivative is at most the upper right Dini
derivative. -/
theorem lowerRightDini_le_upperRightDini (f : ℝ → ℝ) (x : ℝ) :
    lowerRightDini f x ≤ upperRightDini f x :=
  Filter.liminf_le_limsup

/-- At every point `x : ℝ`, the lower left Dini derivative is at most the upper left Dini
derivative. -/
theorem lowerLeftDini_le_upperLeftDini (f : ℝ → ℝ) (x : ℝ) :
    lowerLeftDini f x ≤ upperLeftDini f x :=
  Filter.liminf_le_limsup

/-- The upper right Dini derivative of a constant function is `0`. -/
@[simp] theorem upperRightDini_const (c x : ℝ) : upperRightDini (fun _ ↦ c) x = 0 := by
  simp [upperRightDini, slope_def_field]

/-- The lower right Dini derivative of a constant function is `0`. -/
@[simp] theorem lowerRightDini_const (c x : ℝ) : lowerRightDini (fun _ ↦ c) x = 0 := by
  simp [lowerRightDini, slope_def_field]

/-- The upper left Dini derivative of a constant function is `0`. -/
@[simp] theorem upperLeftDini_const (c x : ℝ) : upperLeftDini (fun _ ↦ c) x = 0 := by
  simp [upperLeftDini, slope_def_field]

/-- The lower left Dini derivative of a constant function is `0`. -/
@[simp] theorem lowerLeftDini_const (c x : ℝ) : lowerLeftDini (fun _ ↦ c) x = 0 := by
  simp [lowerLeftDini, slope_def_field]

private lemma slope_id_eventuallyEq_Ioi (x : ℝ) :
    (fun y ↦ ((slope id x y : ℝ) : EReal)) =ᶠ[𝓝[>] x] fun _ ↦ (1 : EReal) := by
  filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
  simp [slope_def_field, div_self (sub_ne_zero.mpr hy.ne')]

private lemma slope_id_eventuallyEq_Iio (x : ℝ) :
    (fun y ↦ ((slope id x y : ℝ) : EReal)) =ᶠ[𝓝[<] x] fun _ ↦ (1 : EReal) := by
  filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
  simp [slope_def_field, div_self (sub_ne_zero.mpr hy.ne)]

/-- The upper right Dini derivative of `id` at any `x : ℝ` is `1`. -/
@[simp, grind =] theorem upperRightDini_id (x : ℝ) : upperRightDini id x = 1 := by
  rw [upperRightDini, Filter.limsup_congr (slope_id_eventuallyEq_Ioi x), Filter.limsup_const]

/-- The lower right Dini derivative of `id` at any `x : ℝ` is `1`. -/
@[simp, grind =] theorem lowerRightDini_id (x : ℝ) : lowerRightDini id x = 1 := by
  rw [lowerRightDini, Filter.liminf_congr (slope_id_eventuallyEq_Ioi x), Filter.liminf_const]

/-- The upper left Dini derivative of `id` at any `x : ℝ` is `1`. -/
@[simp, grind =] theorem upperLeftDini_id (x : ℝ) : upperLeftDini id x = 1 := by
  rw [upperLeftDini, Filter.limsup_congr (slope_id_eventuallyEq_Iio x), Filter.limsup_const]

/-- The lower left Dini derivative of `id` at any `x : ℝ` is `1`. -/
@[simp, grind =] theorem lowerLeftDini_id (x : ℝ) : lowerLeftDini id x = 1 := by
  rw [lowerLeftDini, Filter.liminf_congr (slope_id_eventuallyEq_Iio x), Filter.liminf_const]

/-- Negation exchanges upper and lower right Dini derivatives with a sign flip. -/
@[simp] theorem upperRightDini_neg (f : ℝ → ℝ) (x : ℝ) :
    upperRightDini (fun t ↦ -f t) x = -lowerRightDini f x := by
  simp_rw [upperRightDini, lowerRightDini, slope_neg_fun, EReal.coe_neg]; exact EReal.limsup_neg

/-- Negation exchanges lower and upper right Dini derivatives with a sign flip. -/
@[simp] theorem lowerRightDini_neg (f : ℝ → ℝ) (x : ℝ) :
    lowerRightDini (fun t ↦ -f t) x = -upperRightDini f x := by
  simp_rw [lowerRightDini, upperRightDini, slope_neg_fun, EReal.coe_neg]; exact EReal.liminf_neg

/-- Negation exchanges upper and lower left Dini derivatives with a sign flip. -/
@[simp] theorem upperLeftDini_neg (f : ℝ → ℝ) (x : ℝ) :
    upperLeftDini (fun t ↦ -f t) x = -lowerLeftDini f x := by
  simp_rw [upperLeftDini, lowerLeftDini, slope_neg_fun, EReal.coe_neg]; exact EReal.limsup_neg

/-- Negation exchanges lower and upper left Dini derivatives with a sign flip. -/
@[simp] theorem lowerLeftDini_neg (f : ℝ → ℝ) (x : ℝ) :
    lowerLeftDini (fun t ↦ -f t) x = -upperLeftDini f x := by
  simp_rw [lowerLeftDini, upperLeftDini, slope_neg_fun, EReal.coe_neg]; exact EReal.liminf_neg

private lemma limsup_slope_comp_neg (f : ℝ → ℝ) (x : ℝ) (l : Filter ℝ) :
    Filter.limsup (fun y ↦ ((slope (fun t ↦ f (-t)) x y : ℝ) : EReal)) l =
      -Filter.liminf (fun z ↦ ((slope f (-x) z : ℝ) : EReal)) (Filter.map Neg.neg l) := by
  simp_rw [slope_comp_neg, EReal.coe_neg]
  change Filter.limsup (-fun y ↦ ((slope f (-x) (-y) : ℝ) : EReal)) l =
    -Filter.limsInf (Filter.map (fun z ↦ ((slope f (-x) z : ℝ) : EReal)) (Filter.map Neg.neg l))
  rw [EReal.limsup_neg, Filter.map_map]; rfl

private lemma liminf_slope_comp_neg (f : ℝ → ℝ) (x : ℝ) (l : Filter ℝ) :
    Filter.liminf (fun y ↦ ((slope (fun t ↦ f (-t)) x y : ℝ) : EReal)) l =
      -Filter.limsup (fun z ↦ ((slope f (-x) z : ℝ) : EReal)) (Filter.map Neg.neg l) := by
  simp_rw [slope_comp_neg, EReal.coe_neg]
  change Filter.liminf (-fun y ↦ ((slope f (-x) (-y) : ℝ) : EReal)) l =
    -Filter.limsSup (Filter.map (fun z ↦ ((slope f (-x) z : ℝ) : EReal)) (Filter.map Neg.neg l))
  rw [EReal.liminf_neg, Filter.map_map]; rfl

/-- Domain reflection transforms the upper left Dini derivative at `x` into the negated lower right
Dini derivative at `-x`. -/
@[simp]
theorem upperLeftDini_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    upperLeftDini (fun t ↦ f (-t)) x = -lowerRightDini f (-x) := by
  rw [upperLeftDini, lowerRightDini, limsup_slope_comp_neg, map_neg_nhdsLT_eq]

/-- Domain reflection transforms the lower left Dini derivative at `x` into the negated upper right
Dini derivative at `-x`. -/
@[simp]
theorem lowerLeftDini_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    lowerLeftDini (fun t ↦ f (-t)) x = -upperRightDini f (-x) := by
  rw [lowerLeftDini, upperRightDini, liminf_slope_comp_neg, map_neg_nhdsLT_eq]

/-- Domain reflection transforms the upper right Dini derivative at `x` into the negated lower left
Dini derivative at `-x`. -/
@[simp]
theorem upperRightDini_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    upperRightDini (fun t ↦ f (-t)) x = -lowerLeftDini f (-x) := by
  rw [upperRightDini, lowerLeftDini, limsup_slope_comp_neg, map_neg_nhdsGT_eq]

/-- Domain reflection transforms the lower right Dini derivative at `x` into the negated upper left
Dini derivative at `-x`. -/
@[simp]
theorem lowerRightDini_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    lowerRightDini (fun t ↦ f (-t)) x = -upperLeftDini f (-x) := by
  rw [lowerRightDini, upperLeftDini, liminf_slope_comp_neg, map_neg_nhdsGT_eq]

private lemma slope_add_linear_eventuallyEq (f : ℝ → ℝ) (c d x : ℝ) {s : Set ℝ} (hx : x ∉ s) :
    (fun y ↦ ((slope (fun t ↦ f t + (c * t + d)) x y : ℝ) : EReal)) =ᶠ[𝓝[s] x]
      fun y ↦ ((slope f x y : ℝ) : EReal) + c := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_add_linear_of_ne f c d x (fun h ↦ hx (h ▸ hy)), EReal.coe_add]

/-- Adding an affine function `t ↦ c * t + d` shifts `upperRightDini` unconditionally by
`(c : EReal)` (including when `upperRightDini f x` is `⊤` or `⊥`). -/
@[simp] theorem upperRightDini_add_linear (f : ℝ → ℝ) (c d x : ℝ) :
    upperRightDini (fun t ↦ f t + (c * t + d)) x = upperRightDini f x + (c : EReal) := by
  rw [upperRightDini, Filter.limsup_congr (slope_add_linear_eventuallyEq f c d x (lt_irrefl x))]
  exact ((EReal.addRightCoeOrderIso c).limsup_apply
    (u := fun y ↦ ((slope f x y : ℝ) : EReal)) (f := 𝓝[>] x)).symm

/-- Adding an affine function `t ↦ c * t + d` shifts `lowerRightDini` unconditionally by
`(c : EReal)` (including when `lowerRightDini f x` is `⊤` or `⊥`). -/
@[simp] theorem lowerRightDini_add_linear (f : ℝ → ℝ) (c d x : ℝ) :
    lowerRightDini (fun t ↦ f t + (c * t + d)) x = lowerRightDini f x + (c : EReal) := by
  rw [lowerRightDini, Filter.liminf_congr (slope_add_linear_eventuallyEq f c d x (lt_irrefl x))]
  exact ((EReal.addRightCoeOrderIso c).liminf_apply
    (u := fun y ↦ ((slope f x y : ℝ) : EReal)) (f := 𝓝[>] x)).symm

/-- Adding an affine function `t ↦ c * t + d` shifts `upperLeftDini` unconditionally by
`(c : EReal)` (including when `upperLeftDini f x` is `⊤` or `⊥`). -/
@[simp] theorem upperLeftDini_add_linear (f : ℝ → ℝ) (c d x : ℝ) :
    upperLeftDini (fun t ↦ f t + (c * t + d)) x = upperLeftDini f x + (c : EReal) := by
  rw [upperLeftDini, Filter.limsup_congr (slope_add_linear_eventuallyEq f c d x (lt_irrefl x))]
  exact ((EReal.addRightCoeOrderIso c).limsup_apply
    (u := fun y ↦ ((slope f x y : ℝ) : EReal)) (f := 𝓝[<] x)).symm

/-- Adding an affine function `t ↦ c * t + d` shifts `lowerLeftDini` unconditionally by
`(c : EReal)` (including when `lowerLeftDini f x` is `⊤` or `⊥`). -/
@[simp] theorem lowerLeftDini_add_linear (f : ℝ → ℝ) (c d x : ℝ) :
    lowerLeftDini (fun t ↦ f t + (c * t + d)) x = lowerLeftDini f x + (c : EReal) := by
  rw [lowerLeftDini, Filter.liminf_congr (slope_add_linear_eventuallyEq f c d x (lt_irrefl x))]
  exact ((EReal.addRightCoeOrderIso c).liminf_apply
    (u := fun y ↦ ((slope f x y : ℝ) : EReal)) (f := 𝓝[<] x)).symm

/-- At a local maximum `x`, the upper right Dini derivative is nonpositive. -/
theorem _root_.IsLocalMax.upperRightDini_nonpos {f : ℝ → ℝ} {x : ℝ} (h : IsLocalMax f x) :
    upperRightDini f x ≤ 0 := by
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with y hy (hxy : x < y)
  exact EReal.coe_nonpos.mpr <| by
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_nonneg.mpr hxy.le)

/-- At a local maximum `x`, the lower left Dini derivative is nonnegative. -/
theorem _root_.IsLocalMax.lowerLeftDini_nonneg {f : ℝ → ℝ} {x : ℝ} (h : IsLocalMax f x) :
    0 ≤ lowerLeftDini f x := by
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with y hy (hyx : y < x)
  exact EReal.coe_nonneg.mpr <| by
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hy) (sub_nonpos.mpr hyx.le)

/-- At a local minimum `x`, the lower right Dini derivative is nonnegative. -/
theorem _root_.IsLocalMin.lowerRightDini_nonneg {f : ℝ → ℝ} {x : ℝ} (h : IsLocalMin f x) :
    0 ≤ lowerRightDini f x := by
  simpa using h.neg.upperRightDini_nonpos

/-- At a local minimum `x`, the upper left Dini derivative is nonpositive. -/
theorem _root_.IsLocalMin.upperLeftDini_nonpos {f : ℝ → ℝ} {x : ℝ} (h : IsLocalMin f x) :
    upperLeftDini f x ≤ 0 := by
  simpa using h.neg.lowerLeftDini_nonneg

/-- `f` has classical right derivative `f'` at `x` if and only if both right Dini derivatives equal
`(f' : EReal)`. -/
theorem hasDerivWithinAt_Ioi_iff_dini {f : ℝ → ℝ} {f' x : ℝ} :
    HasDerivWithinAt f f' (Set.Ioi x) x ↔
      upperRightDini f x = f' ∧ lowerRightDini f x = f' := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (fun h : x ∈ Set.Ioi x ↦ lt_irrefl x h),
    ← EReal.tendsto_coe]
  exact ⟨fun h ↦ ⟨h.limsup_eq, h.liminf_eq⟩,
    fun ⟨hsup, hinf⟩ ↦ tendsto_of_liminf_eq_limsup hinf hsup⟩

/-- `f` has classical left derivative `f'` at `x` if and only if both left Dini derivatives equal
`(f' : EReal)`. -/
theorem hasDerivWithinAt_Iio_iff_dini {f : ℝ → ℝ} {f' x : ℝ} :
    HasDerivWithinAt f f' (Set.Iio x) x ↔
      upperLeftDini f x = f' ∧ lowerLeftDini f x = f' := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (fun h : x ∈ Set.Iio x ↦ lt_irrefl x h),
    ← EReal.tendsto_coe]
  exact ⟨fun h ↦ ⟨h.limsup_eq, h.liminf_eq⟩,
    fun ⟨hsup, hinf⟩ ↦ tendsto_of_liminf_eq_limsup hinf hsup⟩

/-- `f` has classical two-sided derivative `f'` at `x` if and only if all four Dini derivatives at
`x` equal `(f' : EReal)`. -/
theorem hasDerivAt_iff_dini {f : ℝ → ℝ} {f' x : ℝ} :
    HasDerivAt f f' x ↔
      upperRightDini f x = f' ∧ lowerRightDini f x = f' ∧
        upperLeftDini f x = f' ∧ lowerLeftDini f x = f' := by
  have hnhds : 𝓝[≠] x = 𝓝[<] x ⊔ 𝓝[>] x := by
    rw [← Iio_union_Ioi, nhdsWithin_union]
  rw [hasDerivAt_iff_tendsto_slope, hnhds, tendsto_sup,
    ← hasDerivWithinAt_iff_tendsto_slope' (fun h : x ∈ Set.Iio x ↦ lt_irrefl x h),
    ← hasDerivWithinAt_iff_tendsto_slope' (fun h : x ∈ Set.Ioi x ↦ lt_irrefl x h),
    hasDerivWithinAt_Iio_iff_dini, hasDerivWithinAt_Ioi_iff_dini]
  tauto

/-! ### 3. Zygmund–Scheeffer–Dini Monotonicity Criterion with Countable Exceptions -/

/-- **Zygmund–Scheeffer–Dini Monotonicity Criterion**: if `f : ℝ → ℝ` is continuous on a convex set
`s` and satisfies `0 ≤ upperRightDini f x` at every point `x ∈ s` outside a countable exceptional
set `E`, then `f` is monotone on `s`. -/
theorem monotoneOn_of_upperRightDini_nonneg_off_countable {f : ℝ → ℝ} {s E : Set ℝ}
    (hs : Convex ℝ s) (hf : ContinuousOn f s) (hE : E.Countable)
    (hd : ∀ x ∈ s \ E, 0 ≤ upperRightDini f x) : MonotoneOn f s := by
  intro x₀ hx₀ y₀ hy₀ hxy
  rcases hxy.eq_or_lt with rfl | hxy'
  · exact le_rfl
  by_contra! hfxy
  have hIcc : Set.Icc x₀ y₀ ⊆ s := hs.ordConnected.out hx₀ hy₀
  let ε : ℝ := (f x₀ - f y₀) / (2 * (y₀ - x₀))
  have hε : 0 < ε := div_pos (sub_pos.mpr hfxy) (mul_pos zero_lt_two (sub_pos.mpr hxy'))
  have hε_mul : ε * (y₀ - x₀) = (f x₀ - f y₀) / 2 := by
    have hsub : y₀ - x₀ ≠ 0 := sub_ne_zero.mpr hxy'.ne'
    dsimp [ε]
    field_simp [hsub]
  let g : ℝ → ℝ := fun t ↦ f t + (ε * t + 0)
  have hg_cont : ContinuousOn g (Set.Icc x₀ y₀) :=
    (hf.mono hIcc).add ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
  have hg_lt : g y₀ < g x₀ := by dsimp [g]; linarith
  have hg_dini : ∀ x ∈ s \ E, (0 : EReal) < upperRightDini g x := by
    intro x hx
    rw [upperRightDini_add_linear]
    calc
      (0 : EReal) < (ε : EReal) := EReal.coe_pos.mpr hε
      _ = 0 + (ε : EReal) := (zero_add _).symm
      _ ≤ upperRightDini f x + (ε : EReal) := add_le_add_left (hd x hx) _
  have h_uncount : ¬ Set.Ioo (g y₀) (g x₀) ⊆ g '' E := by
    intro hsub
    have hcnt : (Set.Ioo (g y₀) (g x₀)).Countable := (hE.image g).mono hsub
    rw [Cardinal.Real.Ioo_countable_iff] at hcnt
    exact not_le_of_gt hg_lt hcnt
  obtain ⟨η, hηIoo, hηE⟩ := Set.sdiff_nonempty.mpr h_uncount
  let S : Set ℝ := Set.Icc x₀ y₀ ∩ g ⁻¹' Set.Ici η
  have hx₀S : x₀ ∈ S := ⟨left_mem_Icc.mpr hxy'.le, hηIoo.2.le⟩
  have hbdd : BddAbove S := ⟨y₀, fun _ ht ↦ ht.1.2⟩
  have hclosed : IsClosed S := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let c : ℝ := sSup S
  have hcS : c ∈ S := hclosed.csSup_mem ⟨x₀, hx₀S⟩ hbdd
  have hcy₀ : c < y₀ := lt_of_le_of_ne hcS.1.2 fun heq ↦ not_le_of_gt hηIoo.1 (heq ▸ hcS.2)
  have hgt : ∀ t ∈ Set.Ioc c y₀, g t < η := by
    intro t ⟨hct, hty₀⟩
    by_contra! hgt'
    exact not_le_of_gt hct (le_csSup hbdd ⟨⟨le_trans hcS.1.1 hct.le, hty₀⟩, hgt'⟩)
  have hgc_le : g c ≤ η := by
    have htend : Tendsto g (𝓝[>] c) (𝓝 (g c)) :=
      ((hg_cont c hcS.1).mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hcS.1.1))).mono_left
        (nhdsWithin_le_iff.mpr (Ioc_mem_nhdsGT hcy₀))
    exact le_of_tendsto htend
      (by filter_upwards [Ioc_mem_nhdsGT hcy₀] with t ht using (hgt t ht).le)
  have hgc : g c = η := le_antisymm hgc_le hcS.2
  have hc_not_E : c ∉ E := fun hcE ↦ hηE ⟨c, hcE, hgc⟩
  have hc_dini_le : upperRightDini g c ≤ 0 := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioc_mem_nhdsGT hcy₀] with t ht
    have hlt : g t < g c := hgc ▸ hgt t ht
    exact EReal.coe_nonpos.mpr <| by
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) (sub_nonneg.mpr ht.1.le)
  exact not_lt_of_ge hc_dini_le (hg_dini c ⟨hIcc hcS.1, hc_not_E⟩)

/-- **Zygmund–Scheeffer–Dini Antitonicity Criterion (right Dini)**: if `f : ℝ → ℝ` is continuous on
a convex set `s` and satisfies `lowerRightDini f x ≤ 0` off a countable set `E`, then `f` is
antitone on `s`. -/
theorem antitoneOn_of_lowerRightDini_nonpos_off_countable {f : ℝ → ℝ} {s E : Set ℝ}
    (hs : Convex ℝ s) (hf : ContinuousOn f s) (hE : E.Countable)
    (hd : ∀ x ∈ s \ E, lowerRightDini f x ≤ 0) : AntitoneOn f s := by
  have hmono : MonotoneOn (fun t ↦ -f t) s := by
    refine monotoneOn_of_upperRightDini_nonneg_off_countable hs hf.neg hE fun x hx ↦ ?_
    rw [upperRightDini_neg, EReal.neg_nonneg]
    exact hd x hx
  exact fun _ hx _ hy hxy ↦ neg_le_neg_iff.mp (hmono hx hy hxy)

/-- **Zygmund–Scheeffer–Dini Monotonicity Criterion (left Dini)**: if `f : ℝ → ℝ` is continuous on
a convex set `s` and satisfies `0 ≤ upperLeftDini f x` off a countable set `E`, then `f` is
monotone on `s`. -/
theorem monotoneOn_of_upperLeftDini_nonneg_off_countable {f : ℝ → ℝ} {s E : Set ℝ}
    (hs : Convex ℝ s) (hf : ContinuousOn f s) (hE : E.Countable)
    (hd : ∀ x ∈ s \ E, 0 ≤ upperLeftDini f x) : MonotoneOn f s := by
  let s' : Set ℝ := Neg.neg ⁻¹' s
  let E' : Set ℝ := Neg.neg ⁻¹' E
  have hs' : Convex ℝ s' := hs.is_linear_preimage IsLinearMap.isLinearMap_neg
  have hf' : ContinuousOn (fun t ↦ f (-t)) s' := hf.comp continuous_neg.continuousOn fun _ hx ↦ hx
  have hsub : E' ⊆ Neg.neg '' E := fun x hx ↦ ⟨-x, hx, neg_neg x⟩
  have hE' : E'.Countable := (hE.image Neg.neg).mono hsub
  have hanti : AntitoneOn (fun t ↦ f (-t)) s' := by
    refine antitoneOn_of_lowerRightDini_nonpos_off_countable hs' hf' hE' fun x hx ↦ ?_
    have hd' : 0 ≤ upperLeftDini f (-x) := hd (-x) hx
    have hrefl : upperLeftDini (fun t ↦ (fun u ↦ f (-u)) (-t)) (-x) =
        -lowerRightDini (fun u ↦ f (-u)) x := by simp
    simp only [neg_neg] at hrefl
    rwa [hrefl, EReal.neg_nonneg] at hd'
  intro x hx y hy hxy
  simpa using hanti (show -y ∈ s' by simpa [s'] using hy) (show -x ∈ s' by simpa [s'] using hx)
    (neg_le_neg hxy)

/-- **Zygmund–Scheeffer–Dini Antitonicity Criterion (left Dini)**: if `f : ℝ → ℝ` is continuous on
a convex set `s` and satisfies `lowerLeftDini f x ≤ 0` off a countable set `E`, then `f` is
antitone on `s`. -/
theorem antitoneOn_of_lowerLeftDini_nonpos_off_countable {f : ℝ → ℝ} {s E : Set ℝ}
    (hs : Convex ℝ s) (hf : ContinuousOn f s) (hE : E.Countable)
    (hd : ∀ x ∈ s \ E, lowerLeftDini f x ≤ 0) : AntitoneOn f s := by
  have hmono : MonotoneOn (fun t ↦ -f t) s := by
    refine monotoneOn_of_upperLeftDini_nonneg_off_countable hs hf.neg hE fun x hx ↦ ?_
    rw [upperLeftDini_neg, EReal.neg_nonneg]
    exact hd x hx
  exact fun _ hx _ hy hxy ↦ neg_le_neg_iff.mp (hmono hx hy hxy)

/-! ### 4. Dini Lipschitz Equivalence and Scheeffer's Constant-Difference Theorem -/

/-- **Dini Lipschitz Equivalence**: on a convex set `s`, a continuous function `f : ℝ → ℝ` is
`K`-Lipschitz on `s` if and only if there exists a countable set `E` outside which
`-(K : EReal) ≤ upperRightDini f x` and `lowerRightDini f x ≤ (K : EReal)`. -/
theorem lipschitzOnWith_iff_dini_off_countable {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hf : ContinuousOn f s) {K : NNReal} :
    LipschitzOnWith K f s ↔
      ∃ E : Set ℝ, E.Countable ∧
        ∀ x ∈ s \ E, -(K : EReal) ≤ upperRightDini f x ∧ lowerRightDini f x ≤ (K : EReal) := by
  constructor
  · intro hLip
    let E : Set ℝ := {x ∈ s | ∀ y ∈ s, y ≤ x}
    have hE_sub : E.Subsingleton := fun x hx y hy ↦ le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
    refine ⟨E, hE_sub.countable, fun x ⟨hxs, hxE⟩ ↦ ?_⟩
    have hex : ∃ b ∈ s, x < b := by
      by_contra! hle
      exact hxE ⟨hxs, hle⟩
    obtain ⟨b, hbs, hxb⟩ := hex
    have hIoc : Set.Ioc x b ⊆ s := Ioc_subset_Icc_self.trans (hs.ordConnected.out hxs hbs)
    have hev : ∀ᶠ y in 𝓝[>] x,
        -(K : EReal) ≤ ((slope f x y : ℝ) : EReal) ∧ ((slope f x y : ℝ) : EReal) ≤ (K : EReal) := by
      filter_upwards [Ioc_mem_nhdsGT hxb] with y hy
      have hdist := lipschitzOnWith_iff_dist_le_mul.mp hLip y (hIoc hy) x hxs
      rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)] at hdist
      obtain ⟨hlow, hhigh⟩ := abs_le.mp hdist
      have hsub_pos : 0 < y - x := sub_pos.mpr hy.1
      have h1 : -(K : ℝ) ≤ slope f x y := by rw [slope_def_field, le_div_iff₀ hsub_pos]; linarith
      have h2 : slope f x y ≤ (K : ℝ) := by rw [slope_def_field, div_le_iff₀ hsub_pos]; exact hhigh
      rw [EReal.coe_nnreal_eq_coe_real]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hliminf : -(K : EReal) ≤ lowerRightDini f x :=
      Filter.le_liminf_of_le (by isBoundedDefault) (hev.mono fun _ h ↦ h.1)
    have hlimsup : upperRightDini f x ≤ (K : EReal) :=
      Filter.limsup_le_of_le (by isBoundedDefault) (hev.mono fun _ h ↦ h.2)
    exact ⟨hliminf.trans (lowerRightDini_le_upperRightDini f x),
      (lowerRightDini_le_upperRightDini f x).trans hlimsup⟩
  · rintro ⟨E, hE, hd⟩
    have hmono : MonotoneOn (fun t ↦ f t + ((K : ℝ) * t + 0)) s := by
      refine monotoneOn_of_upperRightDini_nonneg_off_countable hs
        (hf.add ((continuousOn_const.mul continuousOn_id).add continuousOn_const)) hE fun x hx ↦ ?_
      rw [upperRightDini_add_linear]
      have hzero : (0 : EReal) = -(K : EReal) + ((K : ℝ) : EReal) := by
        rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel,
          EReal.coe_zero]
      rw [hzero]
      exact add_le_add_left (hd x hx).1 _
    have hanti : AntitoneOn (fun t ↦ f t + (-(K : ℝ) * t + 0)) s := by
      refine antitoneOn_of_lowerRightDini_nonpos_off_countable hs
        (hf.add ((continuousOn_const.mul continuousOn_id).add continuousOn_const)) hE fun x hx ↦ ?_
      rw [lowerRightDini_add_linear]
      have hzero : (0 : EReal) = (K : EReal) + (-(K : ℝ) : EReal) := by
        rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_zero, ← add_neg_cancel (K : ℝ),
          EReal.coe_add, EReal.coe_neg]
      rw [hzero]
      exact add_le_add_left (hd x hx).2 _
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm (f x), dist_comm x]
      exact this y hy x hx (le_of_not_ge hxy)
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_le]
    have hm := hmono hx hy hxy
    have ha := hanti hx hy hxy
    dsimp at hm ha
    constructor <;> linarith

private lemma upperRightDini_sub_nonneg_of_eq_of_finite {f g : ℝ → ℝ} {x : ℝ}
    (heq : upperRightDini f x = upperRightDini g x)
    (htop : upperRightDini f x ≠ ⊤) (hbot : upperRightDini f x ≠ ⊥) :
    0 ≤ upperRightDini (fun t ↦ f t - g t) x := by
  have hfg : (fun y ↦ ((slope f x y : ℝ) : EReal)) =
      (fun y ↦ ((slope (fun t ↦ f t - g t) x y : ℝ) : EReal)) +
        fun y ↦ ((slope g x y : ℝ) : EReal) := by
    ext y
    change ((slope f x y : ℝ) : EReal) =
      ((slope (fun t ↦ f t - g t) x y : ℝ) : EReal) + ((slope g x y : ℝ) : EReal)
    rw [← EReal.coe_add]
    congr 1
    simp only [slope_def_field]
    ring
  rcases h : upperRightDini f x with _ | _ | r
  · exact (hbot h).elim
  · exact (htop h).elim
  · have hg_eq : upperRightDini g x = (r : EReal) := heq.symm.trans h
    have hle : upperRightDini f x ≤
        upperRightDini (fun t ↦ f t - g t) x + upperRightDini g x := by
      rw [upperRightDini_def, hfg]
      refine EReal.limsup_add_le (Or.inr ?_) (Or.inr ?_)
      · rw [← upperRightDini_def, hg_eq]; exact EReal.coe_ne_top r
      · rw [← upperRightDini_def, hg_eq]; exact EReal.coe_ne_bot r
    have hr' : (0 : EReal) + (r : EReal) ≤
        upperRightDini (fun t ↦ f t - g t) x + (r : EReal) := by
      rw [zero_add]
      calc
        (r : EReal) = upperRightDini f x := (heq.trans hg_eq).symm
        _ ≤ upperRightDini (fun t ↦ f t - g t) x + upperRightDini g x := hle
        _ = upperRightDini (fun t ↦ f t - g t) x + (r : EReal) := by rw [hg_eq]
    exact (EReal.addLECancellable_coe r).add_le_add_iff_right.mp hr'

/-- **Scheeffer's Constant-Difference Theorem (1884)**: if two continuous functions `f, g : ℝ → ℝ`
on a convex set `s` have equal and finite upper right Dini derivatives off a countable exceptional
set `E`, then `f - g` is constant on `s`. -/
theorem eq_sub_of_upperRightDini_eq_off_countable {f g : ℝ → ℝ} {s E : Set ℝ}
    (hs : Convex ℝ s) (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hE : E.Countable)
    (heq : ∀ x ∈ s \ E, upperRightDini f x = upperRightDini g x)
    (hfin : ∀ x ∈ s \ E, upperRightDini f x ≠ ⊤ ∧ upperRightDini f x ≠ ⊥) :
    ∀ x ∈ s, ∀ y ∈ s, f x - g x = f y - g y := by
  have hmono₁ : MonotoneOn (fun t ↦ f t - g t) s :=
    monotoneOn_of_upperRightDini_nonneg_off_countable hs (hf.sub hg) hE fun x hx ↦
      upperRightDini_sub_nonneg_of_eq_of_finite (heq x hx) (hfin x hx).1 (hfin x hx).2
  have hmono₂ : MonotoneOn (fun t ↦ g t - f t) s :=
    monotoneOn_of_upperRightDini_nonneg_off_countable hs (hg.sub hf) hE fun x hx ↦
      have hgf := (heq x hx).symm
      upperRightDini_sub_nonneg_of_eq_of_finite hgf (hgf ▸ (hfin x hx).1) (hgf ▸ (hfin x hx).2)
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · have h1 := hmono₁ hx hy hxy; have h2 := hmono₂ hx hy hxy; dsimp at h1 h2; linarith
  · have h1 := hmono₁ hy hx hyx; have h2 := hmono₂ hy hx hyx; dsimp at h1 h2; linarith

/-! ### 5. Darboux Intermediate-Value Properties and Monotone Continuity Rigidity -/

/-- `IsDarbouxOn f s` holds if and only if for all `a, b ∈ s` with `a ≤ b`, both ordered closed
intervals `Set.Icc (f a) (f b)` and `Set.Icc (f b) (f a)` are contained in `f '' Set.Icc a b`. -/
theorem isDarbouxOn_iff_image_Icc {f : ℝ → ℝ} {s : Set ℝ} :
    IsDarbouxOn f s ↔
      ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a ≤ b →
        Set.Icc (f a) (f b) ⊆ f '' Set.Icc a b ∧ Set.Icc (f b) (f a) ⊆ f '' Set.Icc a b := by
  refine ⟨fun h a ha b hb hab ↦ ?_, fun h a ha b hb hab ↦ ?_⟩
  · exact ⟨Icc_subset_uIcc.trans (h ha hb hab), Icc_subset_uIcc'.trans (h ha hb hab)⟩
  · rcases le_total (f a) (f b) with hfab | hfba
    · rw [uIcc_of_le hfab]; exact (h ha hb hab).1
    · rw [uIcc_of_ge hfba]; exact (h ha hb hab).2

/-- On a convex set `s : Set ℝ`, `f` satisfies `IsDarbouxOn f s` if and only if `f` maps every
convex subset `I ⊆ s` onto a convex set `f '' I`. -/
theorem _root_.Convex.isDarbouxOn_iff_forall_convex_image {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) :
    IsDarbouxOn f s ↔ ∀ I ⊆ s, Convex ℝ I → Convex ℝ (f '' I) := by
  refine ⟨fun hf I hIs hI ↦ ?_, fun h a ha b hb hab ↦ ?_⟩
  · rw [convex_iff_ordConnected]
    refine ⟨?_⟩
    rintro _ ⟨a, haI, rfl⟩ _ ⟨b, hbI, rfl⟩ z hz
    have hz_u : z ∈ Set.uIcc (f a) (f b) := Icc_subset_uIcc hz
    rcases le_total a b with hab | hba
    · obtain ⟨c, hc, rfl⟩ := hf (hIs haI) (hIs hbI) hab hz_u
      exact ⟨c, hI.ordConnected.out haI hbI hc, rfl⟩
    · rw [uIcc_comm] at hz_u
      obtain ⟨c, hc, rfl⟩ := hf (hIs hbI) (hIs haI) hba hz_u
      exact ⟨c, hI.ordConnected.out hbI haI hc, rfl⟩
  · have hconv : Convex ℝ (f '' Set.Icc a b) :=
      h (Set.Icc a b) (hs.ordConnected.out ha hb) (convex_Icc a b)
    exact hconv.ordConnected.uIcc_subset
      (mem_image_of_mem f (left_mem_Icc.mpr hab))
      (mem_image_of_mem f (right_mem_Icc.mpr hab))

/-- Every continuous function on a convex set `s : Set ℝ` satisfies `IsDarbouxOn f s`. -/
theorem _root_.ContinuousOn.isDarbouxOn {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hs : Convex ℝ s) : IsDarbouxOn f s := by
  intro a ha b hb hab
  rw [← uIcc_of_le hab]
  exact intermediate_value_uIcc (hf.mono (hs.ordConnected.uIcc_subset ha hb))

/-- Every globally continuous function `f : ℝ → ℝ` satisfies `IsDarbouxOn f s` on any set `s`. -/
theorem _root_.Continuous.isDarbouxOn {f : ℝ → ℝ} (hf : Continuous f) (s : Set ℝ) :
    IsDarbouxOn f s := by
  intro a _ b _ hab
  rw [← uIcc_of_le hab]
  exact intermediate_value_uIcc hf.continuousOn

/-- **Darboux's Theorem (`IsDarbouxOn` bridge)**: if `f` has derivative `f' x` within a convex set
`s` at every `x ∈ s`, then `f'` satisfies `IsDarbouxOn f' s`. -/
theorem isDarbouxOn_of_hasDerivWithinAt {f f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x) : IsDarbouxOn f' s := by
  intro a ha b hb hab y hy
  have hIcc : Set.Icc a b ⊆ s := hs.ordConnected.out ha hb
  have hf' : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x :=
    fun x hx ↦ (hf x (hIcc hx)).mono hIcc
  rcases le_total (f' a) (f' b) with hle | hge
  · rw [uIcc_of_le hle] at hy
    exact exists_hasDerivWithinAt_eq_of_ge_of_le hab hf' hy.1 hy.2
  · rw [uIcc_of_ge hge] at hy
    exact exists_hasDerivWithinAt_eq_of_le_of_ge hab hf' hy.2 hy.1

/-- If `f` has two-sided derivative `f' x` everywhere on `ℝ`, then `f'` satisfies `IsDarbouxOn f' s`
on any subset `s : Set ℝ`. -/
theorem isDarbouxOn_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (s : Set ℝ) :
    IsDarbouxOn f' s :=
  (isDarbouxOn_of_hasDerivWithinAt convex_univ fun x _ ↦ (hf x).hasDerivWithinAt).mono
    (subset_univ s)

/-- **Monotone Darboux Rigidity**: a monotone function on a convex set `s : Set ℝ` is continuous on
`s` if and only if it satisfies `IsDarbouxOn f s`. -/
theorem _root_.MonotoneOn.continuousOn_iff_isDarbouxOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hmono : MonotoneOn f s) :
    ContinuousOn f s ↔ IsDarbouxOn f s := by
  refine ⟨fun hf ↦ hf.isDarbouxOn hs,
    fun hDarb x hx ↦ tendsto_order.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩⟩
  · by_cases hleft : ∃ a ∈ s, a < x
    · obtain ⟨a, has, hax⟩ := hleft
      rcases (hmono has hx hax.le).eq_or_lt with hfa_eq | hfa_lt
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hax)]
          with z hzs haz
        exact hy.trans_le (hfa_eq ▸ hmono has hzs haz.le)
      · let m : ℝ := (max y (f a) + f x) / 2
        have hmax_lt : max y (f a) < f x := max_lt hy hfa_lt
        have hmy : y < m := by have := le_max_left y (f a); dsimp [m]; linarith
        have hm_fx : m < f x := by dsimp [m]; linarith
        have hm_mem : m ∈ Set.uIcc (f a) (f x) := by
          rw [uIcc_of_le hfa_lt.le]
          have := le_max_right y (f a)
          exact ⟨by dsimp [m]; linarith, hm_fx.le⟩
        obtain ⟨c, hcIcc, hfc⟩ := hDarb has hx hax.le hm_mem
        have hcs : c ∈ s := hs.ordConnected.out has hx hcIcc
        have hcx : c < x := lt_of_le_of_ne hcIcc.2 fun hce ↦ by linarith [hce ▸ hfc]
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hcx)]
          with z hzs hcz
        exact hmy.trans_le (hfc ▸ hmono hcs hzs hcz.le)
    · push Not at hleft
      filter_upwards [self_mem_nhdsWithin] with z hzs
      exact hy.trans_le (hmono hx hzs (hleft z hzs))
  · by_cases hright : ∃ b ∈ s, x < b
    · obtain ⟨b, hbs, hxb⟩ := hright
      rcases (hmono hx hbs hxb.le).eq_or_lt with hfb_eq | hfb_gt
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxb)]
          with z hzs hzb
        exact (hmono hzs hbs hzb.le).trans_lt (hfb_eq ▸ hy)
      · let m : ℝ := (f x + min y (f b)) / 2
        have hmin_gt : f x < min y (f b) := lt_min hy hfb_gt
        have hmy : m < y := by have := min_le_left y (f b); dsimp [m]; linarith
        have hfx_m : f x < m := by dsimp [m]; linarith
        have hm_mem : m ∈ Set.uIcc (f x) (f b) := by
          rw [uIcc_of_le hfb_gt.le]
          have := min_le_right y (f b)
          exact ⟨hfx_m.le, by dsimp [m]; linarith⟩
        obtain ⟨c, hcIcc, hfc⟩ := hDarb hx hbs hxb.le hm_mem
        have hcs : c ∈ s := hs.ordConnected.out hx hbs hcIcc
        have hxc : x < c := lt_of_le_of_ne hcIcc.1 fun hce ↦ by linarith [hce ▸ hfc]
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxc)]
          with z hzs hzc
        exact (hmono hzs hcs hzc.le).trans_lt (hfc.symm ▸ hmy)
    · push Not at hright
      filter_upwards [self_mem_nhdsWithin] with z hzs
      exact (hmono hzs hx (hright z hzs)).trans_lt hy

/-- **Antitone Darboux Rigidity**: an antitone function on a convex set `s : Set ℝ` is continuous on
`s` if and only if it satisfies `IsDarbouxOn f s`. -/
theorem _root_.AntitoneOn.continuousOn_iff_isDarbouxOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hanti : AntitoneOn f s) :
    ContinuousOn f s ↔ IsDarbouxOn f s := by
  have hneg_cont : ContinuousOn (fun x ↦ -f x) s ↔ ContinuousOn f s :=
    ⟨fun h ↦ by simpa using h.neg, ContinuousOn.neg⟩
  rw [← hneg_cont, hanti.neg.continuousOn_iff_isDarbouxOn hs, isDarbouxOn_neg_iff]

/-! ### 6. Strict Darboux Hierarchy Separation and Cantor Sharpness Witness -/

/-- Off the ternary Cantor set `cantorSet`, the negated Cantor–Lebesgue function
`-TauCeti.cantorFunction` has vanishing upper right Dini derivative. -/
theorem upperRightDini_neg_cantorFunction_of_notMem {x : ℝ} (hx : x ∉ cantorSet) :
    upperRightDini (fun t ↦ -TauCeti.cantorFunction t) x = 0 := by
  have hd : HasDerivAt (fun t ↦ -TauCeti.cantorFunction t) 0 x := by
    simpa [Pi.neg_def] using (TauCeti.hasDerivAt_cantorFunction_of_notMem hx).neg
  simpa using (hasDerivAt_iff_dini.mp hd).1

/-- The negated Cantor–Lebesgue function `-TauCeti.cantorFunction` is not monotone on `[0, 1]`. -/
theorem not_monotoneOn_neg_cantorFunction_Icc :
    ¬ MonotoneOn (fun x ↦ -TauCeti.cantorFunction x) (Set.Icc 0 1) := by
  intro hmono
  have hle := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp at hle
  rw [TauCeti.cantorFunction_zero, TauCeti.cantorFunction_one] at hle
  linarith

/-- **Cantor Sharpness of Zygmund's Countability Hypothesis**: `-TauCeti.cantorFunction` is
continuous on `[0, 1]`, `cantorSet` has Lebesgue measure `0`, and `upperRightDini` of
`-TauCeti.cantorFunction` vanishes identically on `Set.Icc 0 1 \ cantorSet`, yet
`-TauCeti.cantorFunction` is not monotone on `[0, 1]`. Thus `E.Countable` in
`monotoneOn_of_upperRightDini_nonneg_off_countable` cannot be weakened to
`MeasureTheory.volume E = 0`. -/
theorem neg_cantorFunction_zygmund_sharpness :
    ContinuousOn (fun x ↦ -TauCeti.cantorFunction x) (Set.Icc 0 1) ∧
      MeasureTheory.volume cantorSet = 0 ∧
      (∀ x ∈ Set.Icc 0 1 \ cantorSet,
        upperRightDini (fun t ↦ -TauCeti.cantorFunction t) x = 0) ∧
      ¬ MonotoneOn (fun x ↦ -TauCeti.cantorFunction x) (Set.Icc 0 1) :=
  ⟨TauCeti.continuous_cantorFunction.neg.continuousOn, TauCeti.volume_cantorSet,
    fun _ hx ↦ upperRightDini_neg_cantorFunction_of_notMem hx.2,
    not_monotoneOn_neg_cantorFunction_Icc⟩

/-- The oscillating cosine test family `x ↦ cos (1 / x)` for `x ≠ 0` with prescribed value `c` at
`x = 0`. -/
noncomputable def oscillatingCos (c x : ℝ) : ℝ :=
  if x = 0 then c else Real.cos (1 / x)

/-- Definitional expansion of `Real.oscillatingCos`. -/
theorem oscillatingCos_def (c x : ℝ) :
    oscillatingCos c x = if x = 0 then c else Real.cos (1 / x) :=
  rfl

/-- At `x = 0`, `Real.oscillatingCos c` evaluates to `c`. -/
@[simp, grind =]
theorem oscillatingCos_zero (c : ℝ) : oscillatingCos c 0 = c :=
  ite_eq_left rfl

/-- Away from `0`, `Real.oscillatingCos c` evaluates to `Real.cos (1 / x)`. -/
@[simp, grind =]
theorem oscillatingCos_of_ne_zero (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    oscillatingCos c x = Real.cos (1 / x) :=
  ite_eq_right hx

/-- `oscillatingCos c` is an even function of `x`. -/
theorem oscillatingCos_neg (c x : ℝ) : oscillatingCos c (-x) = oscillatingCos c x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx, one_div, Real.cos_neg]

/-- For every parameter `c : ℝ`, `oscillatingCos c` is discontinuous at `0`. -/
theorem not_continuousAt_oscillatingCos (c : ℝ) : ¬ ContinuousAt (oscillatingCos c) 0 := by
  intro hcont
  let u : ℕ → ℝ := fun n ↦ ((2 * (n : ℝ) + 2) * Real.pi)⁻¹
  let v : ℕ → ℝ := fun n ↦ ((2 * (n : ℝ) + 1) * Real.pi)⁻¹
  have hu_pos : ∀ n : ℕ, 0 < (2 * (n : ℝ) + 2) * Real.pi := fun _ ↦
    mul_pos (by positivity) Real.pi_pos
  have hv_pos : ∀ n : ℕ, 0 < (2 * (n : ℝ) + 1) * Real.pi := fun _ ↦
    mul_pos (by positivity) Real.pi_pos
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <|
      ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
        |>.atTop_mul_const Real.pi_pos
  have hv_tendsto : Tendsto v atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <|
      ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
        |>.atTop_mul_const Real.pi_pos
  have hu_val : (fun n ↦ oscillatingCos c (u n)) = fun _ ↦ (1 : ℝ) := by
    ext n
    rw [oscillatingCos_of_ne_zero c (inv_ne_zero (hu_pos n).ne')]
    have harg : 1 / u n = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [u]; push_cast; rw [one_div, inv_inv]; ring
    rw [harg, Real.cos_nat_mul_two_pi]
  have hv_val : (fun n ↦ oscillatingCos c (v n)) = fun _ ↦ (-1 : ℝ) := by
    ext n
    rw [oscillatingCos_of_ne_zero c (inv_ne_zero (hv_pos n).ne')]
    have harg : 1 / v n = Real.pi + (n : ℕ) * (2 * Real.pi) := by
      dsimp [v]; rw [one_div, inv_inv]; ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  have hc1 : (1 : ℝ) = c := by
    have ht := hcont.tendsto.comp hu_tendsto
    rw [Function.comp_def, oscillatingCos_zero, hu_val] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  have hc2 : (-1 : ℝ) = c := by
    have ht := hcont.tendsto.comp hv_tendsto
    rw [Function.comp_def, oscillatingCos_zero, hv_val] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  linarith

private lemma subset_image_oscillatingCos_Icc_right (c : ℝ) {b : ℝ} (hb : 0 < b) :
    Set.Icc (-1 : ℝ) 1 ⊆ oscillatingCos c '' Set.Icc 0 b := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / b) / Real.pi)
  have hden1 : 0 < (2 * (n : ℝ) + 2) * Real.pi := mul_pos (by positivity) Real.pi_pos
  have hden2 : 0 < (2 * (n : ℝ) + 1) * Real.pi := mul_pos (by positivity) Real.pi_pos
  let x₁ : ℝ := ((2 * (n : ℝ) + 2) * Real.pi)⁻¹
  let x₂ : ℝ := ((2 * (n : ℝ) + 1) * Real.pi)⁻¹
  have hx₁_pos : 0 < x₁ := inv_pos.mpr hden1
  have hx₁x₂ : x₁ ≤ x₂ := (inv_le_inv₀ hden1 hden2).mpr (by nlinarith [Real.pi_pos])
  have hx₂b : x₂ ≤ b := by
    have hpi : 1 / b < (n : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hn
    have h1 : b⁻¹ < (2 * (n : ℝ) + 1) * Real.pi := by
      rw [← one_div]
      nlinarith [Real.pi_pos]
    exact ((inv_lt_comm₀ hb hden2).mp h1).le
  have hsub : Set.Icc x₁ x₂ ⊆ Set.Icc 0 b := fun t ht ↦ ⟨hx₁_pos.le.trans ht.1, ht.2.trans hx₂b⟩
  have hne : ∀ t ∈ Set.Icc x₁ x₂, t ≠ 0 := fun _ ht ↦ (hx₁_pos.trans_le ht.1).ne'
  have hcont : ContinuousOn (oscillatingCos c) (Set.Icc x₁ x₂) :=
    (Real.continuous_cos.comp_continuousOn
      (continuousOn_const.div continuousOn_id hne)).congr
      fun t ht ↦ oscillatingCos_of_ne_zero c (hne t ht)
  have hfx₁ : oscillatingCos c x₁ = 1 := by
    rw [oscillatingCos_of_ne_zero c hx₁_pos.ne']
    have harg : 1 / x₁ = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [x₁]; push_cast; rw [one_div, inv_inv]; ring
    rw [harg, Real.cos_nat_mul_two_pi]
  have hfx₂ : oscillatingCos c x₂ = -1 := by
    rw [oscillatingCos_of_ne_zero c (hx₁_pos.trans_le hx₁x₂).ne']
    have harg : 1 / x₂ = Real.pi + (n : ℕ) * (2 * Real.pi) := by
      dsimp [x₂]; rw [one_div, inv_inv]; ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  have hivt := intermediate_value_Icc' hx₁x₂ hcont
  rw [hfx₁, hfx₂] at hivt
  exact hivt.trans (image_mono hsub)

/-- Whenever `c ∈ Set.Icc (-1) 1`, `oscillatingCos c` satisfies `IsDarbouxOn` on the entire real
line `Set.univ`. -/
theorem isDarbouxOn_oscillatingCos {c : ℝ} (hc : c ∈ Set.Icc (-1) 1) :
    IsDarbouxOn (oscillatingCos c) Set.univ := by
  intro a _ b _ hab
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hmem_Icc : ∀ x : ℝ, oscillatingCos c x ∈ Set.Icc (-1) 1 := by
    intro x
    by_cases hx : x = 0
    · simpa [hx] using hc
    · rw [oscillatingCos_of_ne_zero c hx]
      exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  by_cases h0 : (0 : ℝ) ∈ Set.Icc a b
  · have huIcc : Set.uIcc (oscillatingCos c a) (oscillatingCos c b) ⊆ Set.Icc (-1) 1 :=
      ordConnected_Icc.uIcc_subset (hmem_Icc a) (hmem_Icc b)
    refine huIcc.trans ?_
    rcases lt_or_eq_of_le h0.2 with hb_pos | rfl
    · exact (subset_image_oscillatingCos_Icc_right c hb_pos).trans
        (image_mono (Icc_subset_Icc h0.1 le_rfl))
    · intro y hy
      obtain ⟨t, ht, hft⟩ := subset_image_oscillatingCos_Icc_right c (neg_pos.mpr hab') hy
      exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [oscillatingCos_neg, hft]⟩
  · have hne : ∀ x ∈ Set.Icc a b, x ≠ 0 := fun x hx hxz ↦ h0 (hxz ▸ hx)
    have hcont : ContinuousOn (oscillatingCos c) (Set.uIcc a b) := by
      rw [uIcc_of_le hab]
      exact (Real.continuous_cos.comp_continuousOn
        (continuousOn_const.div continuousOn_id hne)).congr
        fun x hx ↦ oscillatingCos_of_ne_zero c (hne x hx)
    simpa [uIcc_of_le hab] using intermediate_value_uIcc hcont

/-- `oscillatingCos c` satisfies `IsDarbouxOn` on `Set.univ` if and only if `c ∈ Set.Icc (-1) 1`. -/
theorem isDarbouxOn_oscillatingCos_iff {c : ℝ} :
    IsDarbouxOn (oscillatingCos c) Set.univ ↔ c ∈ Set.Icc (-1) 1 := by
  refine ⟨fun h ↦ ?_, isDarbouxOn_oscillatingCos⟩
  by_contra hc
  rw [mem_Icc, not_and_or, not_le, not_le] at hc
  rcases hc with hc_lt | hc_gt
  · let b : ℝ := (2 * Real.pi)⁻¹
    have hb_pos : 0 < b := inv_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
    have hfb : oscillatingCos c b = 1 := by
      rw [oscillatingCos_of_ne_zero c hb_pos.ne']
      have harg : 1 / b = ((1 : ℕ) : ℝ) * (2 * Real.pi) := by
        dsimp [b]; rw [one_div, inv_inv]; ring
      rw [harg, Real.cos_nat_mul_two_pi]
    let m : ℝ := (c - 1) / 2
    have hm_mem : m ∈ Set.uIcc (oscillatingCos c 0) (oscillatingCos c b) := by
      rw [oscillatingCos_zero, hfb, uIcc_of_le (by linarith)]
      exact ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    obtain ⟨x, -, hfx⟩ := h (mem_univ 0) (mem_univ b) hb_pos.le hm_mem
    by_cases hx : x = 0
    · rw [hx, oscillatingCos_zero] at hfx; dsimp [m] at hfx; linarith
    · rw [oscillatingCos_of_ne_zero c hx] at hfx
      linarith [Real.neg_one_le_cos (1 / x), show m < -1 by dsimp [m]; linarith]
  · let b : ℝ := Real.pi⁻¹
    have hb_pos : 0 < b := inv_pos.mpr Real.pi_pos
    have hfb : oscillatingCos c b = -1 := by
      rw [oscillatingCos_of_ne_zero c hb_pos.ne']
      dsimp [b]
      rw [one_div, inv_inv, Real.cos_pi]
    let m : ℝ := (c + 1) / 2
    have hm_mem : m ∈ Set.uIcc (oscillatingCos c 0) (oscillatingCos c b) := by
      rw [oscillatingCos_zero, hfb, uIcc_of_ge (by linarith)]
      exact ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    obtain ⟨x, -, hfx⟩ := h (mem_univ 0) (mem_univ b) hb_pos.le hm_mem
    by_cases hx : x = 0
    · rw [hx, oscillatingCos_zero] at hfx; dsimp [m] at hfx; linarith
    · rw [oscillatingCos_of_ne_zero c hx] at hfx
      linarith [Real.cos_le_one (1 / x), show 1 < m by dsimp [m]; linarith]

private noncomputable def oscIntegrand (t : ℝ) : ℝ :=
  if t = 0 then 0 else 2 * t * Real.sin (1 / t)

private noncomputable def oscAux (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)

private lemma continuous_oscIntegrand : Continuous oscIntegrand := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, show oscIntegrand 0 = 0 from ite_eq_left rfl]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ 2 * |t|) (fun t ↦ ?_) ?_
    · by_cases ht : t = 0
      · simp [oscIntegrand, ht]
      · simp only [oscIntegrand, ite_eq_right ht, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    · simpa [Pi.mul_def] using
        ((continuous_const : Continuous fun _ : ℝ ↦ (2 : ℝ)).mul continuous_abs).tendsto 0
  · have hcont : ContinuousAt (fun t : ℝ ↦ 2 * t * Real.sin (1 / t)) x :=
      (continuousAt_const.mul continuousAt_id).mul
        (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id hx))
    exact hcont.congr (Filter.eventuallyEq_of_mem (compl_singleton_mem_nhds hx) fun t ht ↦
      (ite_eq_right ht).symm)

private lemma hasDerivAt_oscAux_zero : HasDerivAt oscAux 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have htend : Tendsto (fun y : ℝ ↦ y * Real.sin (1 / y)) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm (a := abs) (fun y ↦ ?_) (by simpa using continuous_abs.tendsto (0 : ℝ))
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg y) (Real.abs_sin_le_one _)
  refine (htend.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
  have h0 : oscAux 0 = 0 := ite_eq_left rfl
  have hy' : oscAux y = y ^ 2 * Real.sin (1 / y) := ite_eq_right hy
  rw [slope_def_field, hy', h0, sub_zero, sub_zero]
  field_simp [hy]

private lemma hasDerivAt_oscAux_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt oscAux (oscIntegrand x - Real.cos (1 / x)) x := by
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hd_sin : HasDerivAt (fun t : ℝ ↦ Real.sin (1 / t))
      (Real.cos (1 / x) * -(x ^ 2)⁻¹) x := by
    simpa [Function.comp_def, one_div] using (Real.hasDerivAt_sin x⁻¹).comp x (hasDerivAt_inv hx)
  have hd_mul := hd_pow.mul hd_sin
  have hval : 2 * x * Real.sin (1 / x) + x ^ 2 * (Real.cos (1 / x) * -(x ^ 2)⁻¹) =
      oscIntegrand x - Real.cos (1 / x) := by
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    simp only [oscIntegrand, ite_eq_right hx]
    field_simp [hx2]
    ring
  rw [hval] at hd_mul
  refine hd_mul.congr_of_eventuallyEq ?_
  filter_upwards [compl_singleton_mem_nhds hx] with t ht
  exact ite_eq_right ht

/-- `oscillatingCos 0` is the exact everywhere derivative of an explicit primitive on `ℝ`
(namely `x ↦ (∫ t in 0..x, 2 * t * sin (1 / t)) - x ^ 2 * sin (1 / x)`), despite being
discontinuous at `0`. -/
theorem exists_hasDerivAt_oscillatingCos_zero :
    ∃ F : ℝ → ℝ, ∀ x : ℝ, HasDerivAt F (oscillatingCos 0 x) x := by
  refine ⟨fun x ↦ (∫ t in (0 : ℝ)..x, oscIntegrand t) - oscAux x, fun x ↦ ?_⟩
  have hG : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, oscIntegrand t) (oscIntegrand x) x :=
    (continuous_oscIntegrand.integral_hasStrictDerivAt 0 x).hasDerivAt
  by_cases hx : x = 0
  · subst hx
    simpa [Pi.sub_def, oscIntegrand] using hG.sub hasDerivAt_oscAux_zero
  · have hsub := hG.sub (hasDerivAt_oscAux_of_ne_zero hx)
    simpa [Pi.sub_def, hx, sub_sub_cancel] using hsub

/-- **Classification of Global Primitives for `oscillatingCos`**: `oscillatingCos c` is the exact
everywhere derivative of a function `H : ℝ → ℝ` if and only if `c = 0`. In particular, for any
`c ∈ Set.Icc (-1) 1 \ {0}` (such as `c = 1`), `oscillatingCos c` satisfies `IsDarbouxOn` on `ℝ`
yet admits no global primitive on `ℝ`. -/
theorem exists_hasDerivAt_oscillatingCos_iff (c : ℝ) :
    (∃ H : ℝ → ℝ, ∀ x : ℝ, HasDerivAt H (oscillatingCos c x) x) ↔ c = 0 := by
  refine ⟨fun ⟨H, hH⟩ ↦ ?_, fun hc ↦ hc ▸ exists_hasDerivAt_oscillatingCos_zero⟩
  obtain ⟨F, hF⟩ := exists_hasDerivAt_oscillatingCos_zero
  have hDarb : IsDarbouxOn (fun x ↦ oscillatingCos c x - oscillatingCos 0 x) Set.univ :=
    isDarbouxOn_of_hasDerivAt (fun x ↦ (hH x).sub (hF x)) Set.univ
  by_contra hc
  let m : ℝ := c / 2
  have hm_mem : m ∈ Set.uIcc
      (oscillatingCos c 0 - oscillatingCos 0 0)
      (oscillatingCos c 1 - oscillatingCos 0 1) := by
    simp only [oscillatingCos_zero, sub_zero, oscillatingCos_of_ne_zero _ one_ne_zero, sub_self]
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · rw [uIcc_of_le hneg.le]; exact ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    · rw [uIcc_of_ge hpos.le]; exact ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  obtain ⟨x, -, hfx⟩ := hDarb (mem_univ 0) (mem_univ 1) zero_le_one hm_mem
  dsimp [m] at hfx
  by_cases hx : x = 0
  · simp only [hx, oscillatingCos_zero, sub_zero] at hfx; exact hc (by linarith)
  · simp only [oscillatingCos_of_ne_zero _ hx, sub_self] at hfx; exact hc (by linarith)

/-- Concrete strict separation witness `Derivative ⊊ IsDarboux`: `oscillatingCos 1` satisfies
`IsDarbouxOn` on `Set.univ` yet is not the global derivative of any function on `ℝ`. -/
theorem isDarbouxOn_and_not_exists_hasDerivAt_oscillatingCos_one :
    IsDarbouxOn (oscillatingCos 1) Set.univ ∧
      ¬ ∃ H : ℝ → ℝ, ∀ x : ℝ, HasDerivAt H (oscillatingCos 1 x) x :=
  ⟨isDarbouxOn_oscillatingCos ⟨by norm_num, le_rfl⟩,
    by rw [exists_hasDerivAt_oscillatingCos_iff]; exact one_ne_zero⟩

end Real
