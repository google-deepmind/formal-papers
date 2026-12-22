module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Multivariate Meromorphic Functions on Complex Normed Spaces

Reusable multivariate meromorphicity infrastructure on open subsets of complex normed spaces `V`:

* `Complex.IsMeromorphicAtOn`, `Complex.IsMeromorphicExtOn` (`_def`, `_iff`, `isOpen`,
  `analyticOnNhd`, `mono_singular`, `mono_domain`, `congr`, `iUnion`,
  `isMeromorphicExtOn_of_analyticOnNhd`).
* Algebraic closure (`neg`, `const_smul`, `add_union`/`add`, `sub_union`/`sub`, `mul_union`/`mul`,
  `pow`), division (`div_of_analyticOnNhd`, `div_of_analyticOnNhd_of_isPreconnected`,
  `inv_of_analyticOnNhd`), finite-dimensional bridges
  (`isMeromorphicExtOn_of_differentiableOn_of_finiteDimensional`,
  `isMeromorphicExtOn_of_tendstoUniformlyOn_balls_of_finiteDimensional`), and affine pullbacks
  (`comp_affine_of_isOpenMap`, `comp_affine`, `comp_add`).
* Hyperplane connectedness and identity principles (`isPathConnected_compl_countable`,
  `isPathConnected_convex_diff_countable`, `isPreconnected_convex_diff_countable_hyperplanes`,
  `nonempty_convex_diff_countable_hyperplanes`, `isPathConnected_convex_diff_countable_hyperplanes`,
  `isOpen_diff_iUnion_hyperplanes_of_locallyFinite`,
  `eqOn_of_analyticOnNhd_of_convex_diff_countable_hyperplanes`,
  `eqOn_of_isMeromorphicExtOn_of_convex_diff_countable_hyperplanes`).
* Bridges & witnesses: `isMeromorphicExtOn_riemannZeta_complex`, `isMeromorphicExtOn_riemannZeta`,
  `isMeromorphicExtOn_inv_coord_zero_sub_one`, `not_analyticOnNhd_inv_coord_zero_sub_one`,
  `not_isMeromorphicAtOn_exp_inv`, `not_isMeromorphicExtOn_exp_inv`.

Note: `Complex.IsMeromorphicAtOn` and `Complex.IsMeromorphicExtOn` place no intrinsic size
restriction on the singular locus `S` (so `S = U` satisfies the predicate vacuously on open `U`).
Applications should externally certify that `S` is thin or nowhere dense, such as a countable union
of affine hyperplanes.

## References

* Pawan Singh Mehta, Biswajyoti Saha, *Multiple polylogarithms, a regularisation process and an
  admissible open domain of convergence*, arXiv:2511.00889 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter Function Metric Set Topology

namespace Complex

/-! ### Local Quotients and Global Meromorphic Extension Predicates -/

section DefsAndBasic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Local meromorphicity of `f : V → ℂ` at `p` within `U` off `S`: `p ∈ U` and on some open ball
`Metric.ball p r ⊆ U` (`0 < r`), there exist analytic `g, h : V → ℂ` with `h` nonvanishing
somewhere on `Metric.ball p r` and `h z * f z = g z` for all `z ∈ Metric.ball p r \ S`.

Note that this predicate places no topological restriction on the singular locus `S` (for instance,
if `Metric.ball p r ⊆ S`, the equation holds vacuously); meaningful applications should externally
certify that `S` is thin or nowhere dense (e.g., a countable union of affine hyperplanes). -/
@[expose] def IsMeromorphicAtOn (f : V → ℂ) (S U : Set V) (p : V) : Prop :=
  p ∈ U ∧ ∃ r > 0, Metric.ball p r ⊆ U ∧ ∃ g h : V → ℂ,
    AnalyticOnNhd ℂ g (Metric.ball p r) ∧ AnalyticOnNhd ℂ h (Metric.ball p r) ∧
    (∃ q ∈ Metric.ball p r, h q ≠ 0) ∧ ∀ z ∈ Metric.ball p r \ S, h z * f z = g z

/-- Definitional unfolding of `Complex.IsMeromorphicAtOn`. -/
theorem isMeromorphicAtOn_def (f : V → ℂ) (S U : Set V) (p : V) :
    IsMeromorphicAtOn f S U p = (p ∈ U ∧ ∃ r > 0, Metric.ball p r ⊆ U ∧ ∃ g h : V → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball p r) ∧ AnalyticOnNhd ℂ h (Metric.ball p r) ∧
      (∃ q ∈ Metric.ball p r, h q ≠ 0) ∧ ∀ z ∈ Metric.ball p r \ S, h z * f z = g z) := rfl

/-- Characterization of `Complex.IsMeromorphicAtOn` in terms of local analytic quotients. -/
theorem isMeromorphicAtOn_iff {f : V → ℂ} {S U : Set V} {p : V} :
    IsMeromorphicAtOn f S U p ↔ p ∈ U ∧ ∃ r > 0, Metric.ball p r ⊆ U ∧ ∃ g h : V → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball p r) ∧ AnalyticOnNhd ℂ h (Metric.ball p r) ∧
      (∃ q ∈ Metric.ball p r, h q ≠ 0) ∧ ∀ z ∈ Metric.ball p r \ S, h z * f z = g z := Iff.rfl

/-- Global meromorphic extension of `f : V → ℂ` on `U` with singular locus `S`.

Note that `S` is left unconstrained by this definition (so `IsMeromorphicExtOn f U U` holds
vacuously on any open set `U`); callers should externally certify that `S` is thin or nowhere dense
(for example, contained in a countable union of affine hyperplanes). -/
@[expose] def IsMeromorphicExtOn (f : V → ℂ) (S U : Set V) : Prop :=
  AnalyticOnNhd ℂ f (U \ S) ∧ ∀ p ∈ U, IsMeromorphicAtOn f S U p

/-- Definitional unfolding of `Complex.IsMeromorphicExtOn`. -/
theorem isMeromorphicExtOn_def (f : V → ℂ) (S U : Set V) :
    IsMeromorphicExtOn f S U =
      (AnalyticOnNhd ℂ f (U \ S) ∧ ∀ p ∈ U, IsMeromorphicAtOn f S U p) := rfl

/-- Characterization of `Complex.IsMeromorphicExtOn` in terms of analyticity off `S` and local
meromorphicity on `U`. -/
theorem isMeromorphicExtOn_iff {f : V → ℂ} {S U : Set V} :
    IsMeromorphicExtOn f S U ↔
      AnalyticOnNhd ℂ f (U \ S) ∧ ∀ p ∈ U, IsMeromorphicAtOn f S U p := Iff.rfl

private lemma exists_ne_zero_of_analyticOnNhd_open_subset_ball {h : V → ℂ} {p : V} {R : ℝ}
    {W : Set V} (hh : AnalyticOnNhd ℂ h (Metric.ball p R))
    (hq : ∃ q ∈ Metric.ball p R, h q ≠ 0) (hW_open : IsOpen W) (hW_ne : W.Nonempty)
    (hW_sub : W ⊆ Metric.ball p R) : ∃ q' ∈ W, h q' ≠ 0 := by
  by_contra hzero; push Not at hzero
  obtain ⟨w, hw⟩ := hW_ne; obtain ⟨q, hq_mem, hq_ne⟩ := hq
  exact hq_ne (hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball p R).isPreconnected (hW_sub hw)
    (Filter.eventually_of_mem (hW_open.mem_nhds hw) fun z hz ↦ hzero z hz) hq_mem)

private lemma exists_min_ball_mul_ne_zero {h₁ h₂ : V → ℂ} {p : V} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hh₁ : AnalyticOnNhd ℂ h₁ (Metric.ball p r₁)) (hh₂ : AnalyticOnNhd ℂ h₂ (Metric.ball p r₂))
    (hq₁ : ∃ q ∈ Metric.ball p r₁, h₁ q ≠ 0) (hq₂ : ∃ q ∈ Metric.ball p r₂, h₂ q ≠ 0) :
    ∃ q ∈ Metric.ball p (min r₁ r₂), h₁ q * h₂ q ≠ 0 := by
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hb₁ : Metric.ball p (min r₁ r₂) ⊆ Metric.ball p r₁ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hb₂ : Metric.ball p (min r₁ r₂) ⊆ Metric.ball p r₂ :=
    Metric.ball_subset_ball (min_le_right _ _)
  obtain ⟨q₁, hq₁_mem, hq₁_ne⟩ := exists_ne_zero_of_analyticOnNhd_open_subset_ball hh₁ hq₁
    isOpen_ball ⟨p, Metric.mem_ball_self hr⟩ hb₁
  obtain ⟨q, ⟨hq_mem, hq_h₁⟩, hq_h₂⟩ := exists_ne_zero_of_analyticOnNhd_open_subset_ball hh₂ hq₂
    ((hh₁.mono hb₁).continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne)
    ⟨q₁, hq₁_mem, hq₁_ne⟩ (inter_subset_left.trans hb₂)
  exact ⟨q, hq_mem, mul_ne_zero hq_h₁ hq_h₂⟩

/-- If `f` is locally meromorphic at `p` within `U`, then `p ∈ U`. -/
theorem IsMeromorphicAtOn.mem {f : V → ℂ} {S U : Set V} {p : V}
    (hf : IsMeromorphicAtOn f S U p) : p ∈ U := hf.1

/-- Enlarging the singular set preserves local meromorphicity. -/
theorem IsMeromorphicAtOn.mono_singular {f : V → ℂ} {S₁ S₂ U : Set V} {p : V}
    (hf : IsMeromorphicAtOn f S₁ U p) (hS : S₁ ⊆ S₂) : IsMeromorphicAtOn f S₂ U p := by
  rcases hf with ⟨hp, r, hr, hU, g, h, hg, hh, hq, hEq⟩
  exact ⟨hp, r, hr, hU, g, h, hg, hh, hq, fun z hz ↦ hEq z ⟨hz.1, fun h1 ↦ hz.2 (hS h1)⟩⟩

/-- Restricting a local meromorphicity witness to an open neighborhood `U₂` of `p`. -/
theorem IsMeromorphicAtOn.mono_open {f : V → ℂ} {S U₁ U₂ : Set V} {p : V}
    (hf : IsMeromorphicAtOn f S U₁ p) (hU₂ : IsOpen U₂) (hp : p ∈ U₂) :
    IsMeromorphicAtOn f S U₂ p := by
  rcases hf with ⟨_, r₁, hr₁, _, g, h, hg, hh, hq, hEq⟩
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hU₂ p hp
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hb₁ : Metric.ball p (min r₁ r₂) ⊆ Metric.ball p r₁ :=
    Metric.ball_subset_ball (min_le_left _ _)
  obtain ⟨q', hq', hq'_ne⟩ := exists_ne_zero_of_analyticOnNhd_open_subset_ball hh hq
    isOpen_ball ⟨p, Metric.mem_ball_self hr⟩ hb₁
  exact ⟨hp, min r₁ r₂, hr, (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂,
    g, h, hg.mono hb₁, hh.mono hb₁, ⟨q', hq', hq'_ne⟩, fun z hz ↦ hEq z ⟨hb₁ hz.1, hz.2⟩⟩

/-- Congruence of `Complex.IsMeromorphicAtOn` along `EqOn` on `U \ S`. -/
theorem IsMeromorphicAtOn.congr {f₁ f₂ : V → ℂ} {S U : Set V} {p : V}
    (hf : IsMeromorphicAtOn f₁ S U p) (heq : EqOn f₁ f₂ (U \ S)) :
    IsMeromorphicAtOn f₂ S U p := by
  rcases hf with ⟨hp, r, hr, hU, g, h, hg, hh, hq, hEq⟩
  exact ⟨hp, r, hr, hU, g, h, hg, hh, hq, fun z hz ↦ by rw [← heq ⟨hU hz.1, hz.2⟩, hEq z hz]⟩

/-- Every domain carrying a `Complex.IsMeromorphicExtOn` function is open. -/
theorem IsMeromorphicExtOn.isOpen {f : V → ℂ} {S U : Set V}
    (hf : IsMeromorphicExtOn f S U) : IsOpen U :=
  Metric.isOpen_iff.mpr fun p hp ↦ let ⟨_, r, hr, hU, _⟩ := hf.2 p hp; ⟨r, hr, hU⟩

/-- Extraction of analyticity on `U \ S` from `Complex.IsMeromorphicExtOn`. -/
theorem IsMeromorphicExtOn.analyticOnNhd {f : V → ℂ} {S U : Set V}
    (hf : IsMeromorphicExtOn f S U) : AnalyticOnNhd ℂ f (U \ S) := hf.1

/-- Any function analytic on an open set `U` is meromorphic on `U` with empty singular locus. -/
theorem isMeromorphicExtOn_of_analyticOnNhd {f : V → ℂ} {U : Set V}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) : IsMeromorphicExtOn f ∅ U := by
  refine ⟨by simpa only [sdiff_empty] using hf, fun p hp ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
  exact ⟨hp, r, hr, hball, f, fun _ ↦ 1, hf.mono hball, analyticOnNhd_const,
    ⟨p, Metric.mem_ball_self hr, one_ne_zero⟩, fun _ _ ↦ one_mul _⟩

/-- Constant functions are meromorphic with empty singular locus on every open set. -/
theorem isMeromorphicExtOn_const (c : ℂ) {U : Set V} (hU : IsOpen U) :
    IsMeromorphicExtOn (fun _ ↦ c) ∅ U :=
  isMeromorphicExtOn_of_analyticOnNhd analyticOnNhd_const hU

/-- Enlarging the singular set preserves `Complex.IsMeromorphicExtOn`. -/
theorem IsMeromorphicExtOn.mono_singular {f : V → ℂ} {S₁ S₂ U : Set V}
    (hf : IsMeromorphicExtOn f S₁ U) (hS : S₁ ⊆ S₂) : IsMeromorphicExtOn f S₂ U :=
  ⟨hf.1.mono (sdiff_subset_sdiff_right hS), fun p hp ↦ (hf.2 p hp).mono_singular hS⟩

/-- Shrinking the domain to an open subset preserves `Complex.IsMeromorphicExtOn`. -/
theorem IsMeromorphicExtOn.mono_domain {f : V → ℂ} {S U₁ U₂ : Set V}
    (hf : IsMeromorphicExtOn f S U₁) (hU₂ : IsOpen U₂) (hsub : U₂ ⊆ U₁) :
    IsMeromorphicExtOn f S U₂ :=
  ⟨hf.1.mono (sdiff_subset_sdiff_left hsub), fun p hp ↦ (hf.2 p (hsub hp)).mono_open hU₂ hp⟩

/-- Congruence of `Complex.IsMeromorphicExtOn` along `EqOn` on the open domain `U`. -/
theorem IsMeromorphicExtOn.congr {f₁ f₂ : V → ℂ} {S U : Set V}
    (hf : IsMeromorphicExtOn f₁ S U) (heq : EqOn f₁ f₂ U) : IsMeromorphicExtOn f₂ S U :=
  ⟨fun z hz ↦ (hf.1 z hz).congr (Filter.eventually_of_mem (hf.isOpen.mem_nhds hz.1)
    fun _ hw ↦ heq hw), fun p hp ↦ (hf.2 p hp).congr (heq.mono sdiff_subset)⟩

/-- Congruence of `Complex.IsMeromorphicExtOn` along `EqOn` on `U \ S` when `U \ S` is open. -/
theorem IsMeromorphicExtOn.congr_of_isOpen {f₁ f₂ : V → ℂ} {S U : Set V}
    (hf : IsMeromorphicExtOn f₁ S U) (hopen : IsOpen (U \ S)) (heq : EqOn f₁ f₂ (U \ S)) :
    IsMeromorphicExtOn f₂ S U :=
  ⟨hf.1.congr hopen heq, fun p hp ↦ (hf.2 p hp).congr heq⟩

/-- Gluing `Complex.IsMeromorphicExtOn` over an indexed family of open domains. -/
theorem IsMeromorphicExtOn.iUnion {ι : Type*} {f : V → ℂ} {S : Set V} {U : ι → Set V}
    (hf : ∀ i, IsMeromorphicExtOn f S (U i)) : IsMeromorphicExtOn f S (⋃ i, U i) := by
  refine ⟨fun z hz ↦ ?_, fun p hp ↦ ?_⟩
  · rcases mem_iUnion.mp hz.1 with ⟨i, hi⟩; exact (hf i).1 z ⟨hi, hz.2⟩
  · rcases mem_iUnion.mp hp with ⟨i, hi⟩
    rcases (hf i).2 p hi with ⟨_, r, hr, hUi, g, h, hg, hh, hq, hEq⟩
    exact ⟨hp, r, hr, hUi.trans (subset_iUnion U i), g, h, hg, hh, hq, hEq⟩

end DefsAndBasic

/-! ### Algebraic Closure, Analytic Division, and Finite-Dimensional Bridges -/

section AlgebraAndDivision

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Negation preserves `Complex.IsMeromorphicExtOn`. -/
theorem IsMeromorphicExtOn.neg {f : V → ℂ} {S U : Set V}
    (hf : IsMeromorphicExtOn f S U) : IsMeromorphicExtOn (fun z ↦ -f z) S U := by
  refine ⟨hf.1.neg, fun p hp ↦ ?_⟩
  rcases hf.2 p hp with ⟨_, r, hr, hU, g, h, hg, hh, hq, hEq⟩
  exact ⟨hp, r, hr, hU, -g, h, hg.neg, hh, hq,
    fun z hz ↦ by simp only [Pi.neg_apply, mul_neg, hEq z hz]⟩

/-- Scalar multiplication by a complex constant preserves `Complex.IsMeromorphicExtOn`. -/
theorem IsMeromorphicExtOn.const_smul {f : V → ℂ} {S U : Set V}
    (hf : IsMeromorphicExtOn f S U) (c : ℂ) : IsMeromorphicExtOn (fun z ↦ c * f z) S U := by
  refine ⟨analyticOnNhd_const.mul hf.1, fun p hp ↦ ?_⟩
  rcases hf.2 p hp with ⟨_, r, hr, hU, g, h, hg, hh, hq, hEq⟩
  exact ⟨hp, r, hr, hU, fun z ↦ c * g z, h, analyticOnNhd_const.mul hg, hh, hq,
    fun z hz ↦ by dsimp only; rw [mul_left_comm, hEq z hz]⟩

/-- Sum of two `Complex.IsMeromorphicExtOn` functions on the union of their singular loci. -/
theorem IsMeromorphicExtOn.add_union {f₁ f₂ : V → ℂ} {S₁ S₂ U : Set V}
    (hf₁ : IsMeromorphicExtOn f₁ S₁ U) (hf₂ : IsMeromorphicExtOn f₂ S₂ U) :
    IsMeromorphicExtOn (fun z ↦ f₁ z + f₂ z) (S₁ ∪ S₂) U := by
  refine ⟨fun z hz ↦ (hf₁.1 z ⟨hz.1, fun h1 ↦ hz.2 (Or.inl h1)⟩).add
      (hf₂.1 z ⟨hz.1, fun h2 ↦ hz.2 (Or.inr h2)⟩), fun p hp ↦ ?_⟩
  rcases hf₁.2 p hp with ⟨_, r₁, hr₁, hU₁, g₁, h₁, hg₁, hh₁, hq₁, hEq₁⟩
  rcases hf₂.2 p hp with ⟨_, r₂, hr₂, _, g₂, h₂, hg₂, hh₂, hq₂, hEq₂⟩
  have hb₁ := Metric.ball_subset_ball (x := p) (min_le_left r₁ r₂)
  have hb₂ := Metric.ball_subset_ball (x := p) (min_le_right r₁ r₂)
  refine ⟨hp, min r₁ r₂, lt_min hr₁ hr₂, hb₁.trans hU₁,
    fun z ↦ h₂ z * g₁ z + h₁ z * g₂ z, fun z ↦ h₁ z * h₂ z,
    ((hh₂.mono hb₂).mul (hg₁.mono hb₁)).add ((hh₁.mono hb₁).mul (hg₂.mono hb₂)),
    (hh₁.mono hb₁).mul (hh₂.mono hb₂),
    exists_min_ball_mul_ne_zero hr₁ hr₂ hh₁ hh₂ hq₁ hq₂, fun z hz ↦ ?_⟩
  have h1 := hEq₁ z ⟨hb₁ hz.1, fun h ↦ hz.2 (Or.inl h)⟩
  have h2 := hEq₂ z ⟨hb₂ hz.1, fun h ↦ hz.2 (Or.inr h)⟩
  dsimp only; linear_combination h₂ z * h1 + h₁ z * h2

/-- Sum of two `Complex.IsMeromorphicExtOn` functions with common singular locus. -/
theorem IsMeromorphicExtOn.add {f₁ f₂ : V → ℂ} {S U : Set V} (hf₁ : IsMeromorphicExtOn f₁ S U)
    (hf₂ : IsMeromorphicExtOn f₂ S U) : IsMeromorphicExtOn (fun z ↦ f₁ z + f₂ z) S U := by
  simpa only [union_self] using hf₁.add_union hf₂

/-- Difference of two `Complex.IsMeromorphicExtOn` functions on the union of their singular loci. -/
theorem IsMeromorphicExtOn.sub_union {f₁ f₂ : V → ℂ} {S₁ S₂ U : Set V}
    (hf₁ : IsMeromorphicExtOn f₁ S₁ U) (hf₂ : IsMeromorphicExtOn f₂ S₂ U) :
    IsMeromorphicExtOn (fun z ↦ f₁ z - f₂ z) (S₁ ∪ S₂) U := by
  simpa only [sub_eq_add_neg] using hf₁.add_union hf₂.neg

/-- Difference of two `Complex.IsMeromorphicExtOn` functions with common singular locus. -/
theorem IsMeromorphicExtOn.sub {f₁ f₂ : V → ℂ} {S U : Set V} (hf₁ : IsMeromorphicExtOn f₁ S U)
    (hf₂ : IsMeromorphicExtOn f₂ S U) : IsMeromorphicExtOn (fun z ↦ f₁ z - f₂ z) S U := by
  simpa only [union_self] using hf₁.sub_union hf₂

/-- Product of two `Complex.IsMeromorphicExtOn` functions on the union of their singular loci. -/
theorem IsMeromorphicExtOn.mul_union {f₁ f₂ : V → ℂ} {S₁ S₂ U : Set V}
    (hf₁ : IsMeromorphicExtOn f₁ S₁ U) (hf₂ : IsMeromorphicExtOn f₂ S₂ U) :
    IsMeromorphicExtOn (fun z ↦ f₁ z * f₂ z) (S₁ ∪ S₂) U := by
  refine ⟨fun z hz ↦ (hf₁.1 z ⟨hz.1, fun h1 ↦ hz.2 (Or.inl h1)⟩).mul
      (hf₂.1 z ⟨hz.1, fun h2 ↦ hz.2 (Or.inr h2)⟩), fun p hp ↦ ?_⟩
  rcases hf₁.2 p hp with ⟨_, r₁, hr₁, hU₁, g₁, h₁, hg₁, hh₁, hq₁, hEq₁⟩
  rcases hf₂.2 p hp with ⟨_, r₂, hr₂, _, g₂, h₂, hg₂, hh₂, hq₂, hEq₂⟩
  have hb₁ := Metric.ball_subset_ball (x := p) (min_le_left r₁ r₂)
  have hb₂ := Metric.ball_subset_ball (x := p) (min_le_right r₁ r₂)
  refine ⟨hp, min r₁ r₂, lt_min hr₁ hr₂, hb₁.trans hU₁, fun z ↦ g₁ z * g₂ z, fun z ↦ h₁ z * h₂ z,
    (hg₁.mono hb₁).mul (hg₂.mono hb₂), (hh₁.mono hb₁).mul (hh₂.mono hb₂),
    exists_min_ball_mul_ne_zero hr₁ hr₂ hh₁ hh₂ hq₁ hq₂, fun z hz ↦ ?_⟩
  have h1 := hEq₁ z ⟨hb₁ hz.1, fun h ↦ hz.2 (Or.inl h)⟩
  have h2 := hEq₂ z ⟨hb₂ hz.1, fun h ↦ hz.2 (Or.inr h)⟩
  dsimp only; rw [← h1, ← h2]; ring

/-- Product of two `Complex.IsMeromorphicExtOn` functions with common singular locus. -/
theorem IsMeromorphicExtOn.mul {f₁ f₂ : V → ℂ} {S U : Set V} (hf₁ : IsMeromorphicExtOn f₁ S U)
    (hf₂ : IsMeromorphicExtOn f₂ S U) : IsMeromorphicExtOn (fun z ↦ f₁ z * f₂ z) S U := by
  simpa only [union_self] using hf₁.mul_union hf₂

/-- Natural-number powers preserve `Complex.IsMeromorphicExtOn`. -/
theorem IsMeromorphicExtOn.pow {f : V → ℂ} {S U : Set V}
    (hf : IsMeromorphicExtOn f S U) : ∀ n : ℕ, IsMeromorphicExtOn (fun z ↦ f z ^ n) S U
  | 0 => ((isMeromorphicExtOn_const 1 hf.isOpen).mono_singular (empty_subset S)).congr
      fun _ _ ↦ by simp
  | n + 1 => ((hf.pow n).mul hf).congr fun _ _ ↦ by simp [pow_succ]

/-- Dividing a `Complex.IsMeromorphicExtOn` function `f` by an analytic function `φ` that does
not vanish identically on any ball in `U` yields `Complex.IsMeromorphicExtOn` on
`S ∪ {z ∈ U | φ z = 0}`. -/
theorem IsMeromorphicExtOn.div_of_analyticOnNhd {f φ : V → ℂ} {S U : Set V}
    (hf : IsMeromorphicExtOn f S U) (hφ : AnalyticOnNhd ℂ φ U)
    (hφ_nz : ∀ p ∈ U, ∃ r > 0, Metric.ball p r ⊆ U ∧ ∃ q ∈ Metric.ball p r, φ q ≠ 0) :
    IsMeromorphicExtOn (fun z ↦ f z / φ z) (S ∪ {z ∈ U | φ z = 0}) U := by
  refine ⟨fun z hz ↦ (hf.1 z ⟨hz.1, fun hS ↦ hz.2 (Or.inl hS)⟩).div (hφ z hz.1)
      fun h0 ↦ hz.2 (Or.inr ⟨hz.1, h0⟩), fun p hp ↦ ?_⟩
  rcases hf.2 p hp with ⟨_, r₁, hr₁, hU₁, g, h, hg, hh, hq₁, hEq⟩
  rcases hφ_nz p hp with ⟨r₂, hr₂, hU₂, q₂, hq₂_mem, hq₂_ne⟩
  have hb₁ := Metric.ball_subset_ball (x := p) (min_le_left r₁ r₂)
  have hb₂ := Metric.ball_subset_ball (x := p) (min_le_right r₁ r₂)
  refine ⟨hp, min r₁ r₂, lt_min hr₁ hr₂, hb₁.trans hU₁, g, fun z ↦ h z * φ z, hg.mono hb₁,
    (hh.mono hb₁).mul (hφ.mono (hb₂.trans hU₂)),
    exists_min_ball_mul_ne_zero hr₁ hr₂ hh (hφ.mono hU₂) hq₁ ⟨q₂, hq₂_mem, hq₂_ne⟩, fun z hz ↦ ?_⟩
  have hφz : φ z ≠ 0 := fun h0 ↦ hz.2 (Or.inr ⟨hb₁.trans hU₁ <| hz.1, h0⟩)
  dsimp only; rw [mul_assoc, mul_div_cancel₀ _ hφz, hEq z ⟨hb₁ hz.1, fun hS ↦ hz.2 (Or.inl hS)⟩]

/-- Division by a nontrivial analytic function `φ` on a preconnected domain `U`. -/
theorem IsMeromorphicExtOn.div_of_analyticOnNhd_of_isPreconnected {f φ : V → ℂ} {S U : Set V}
    (hf : IsMeromorphicExtOn f S U) (hU : IsPreconnected U) (hφ : AnalyticOnNhd ℂ φ U)
    (hq : ∃ q ∈ U, φ q ≠ 0) :
    IsMeromorphicExtOn (fun z ↦ f z / φ z) (S ∪ {z ∈ U | φ z = 0}) U := by
  refine hf.div_of_analyticOnNhd hφ fun p hp ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hf.isOpen p hp
  refine ⟨r, hr, hball, ?_⟩
  by_contra hzero; push Not at hzero
  obtain ⟨q, hqU, hq_ne⟩ := hq
  exact hq_ne (hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hp
    (Filter.eventually_of_mem (Metric.ball_mem_nhds p hr) hzero) hqU)

/-- Reciprocal of an analytic function nonvanishing on every ball in an open set `U`. -/
theorem IsMeromorphicExtOn.inv_of_analyticOnNhd {φ : V → ℂ} {U : Set V}
    (hU : IsOpen U) (hφ : AnalyticOnNhd ℂ φ U)
    (hφ_nz : ∀ p ∈ U, ∃ r > 0, Metric.ball p r ⊆ U ∧ ∃ q ∈ Metric.ball p r, φ q ≠ 0) :
    IsMeromorphicExtOn (fun z ↦ (φ z)⁻¹) {z ∈ U | φ z = 0} U := by
  simpa only [one_div, empty_union] using
    (isMeromorphicExtOn_const 1 hU).div_of_analyticOnNhd hφ hφ_nz

/-- On a finite-dimensional complex normed space, complex differentiability on an open set `U`
gives `Complex.IsMeromorphicExtOn f ∅ U`. -/
theorem isMeromorphicExtOn_of_differentiableOn_of_finiteDimensional
    [FiniteDimensional ℂ V] {f : V → ℂ} {U : Set V}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) : IsMeromorphicExtOn f ∅ U :=
  isMeromorphicExtOn_of_analyticOnNhd (hf.analyticOnNhd_of_finiteDimensional hU) hU

/-- A locally uniform limit on balls of complex-differentiable functions on a finite-dimensional
complex normed space is meromorphic with empty singular locus. -/
theorem isMeromorphicExtOn_of_tendstoUniformlyOn_balls_of_finiteDimensional
    [FiniteDimensional ℂ V] {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → V → ℂ} {f : V → ℂ} {U : Set V} (hU : IsOpen U)
    (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) U)
    (hf : ∀ p ∈ U, ∃ r > 0, Metric.ball p r ⊆ U ∧ TendstoUniformlyOn F f l (Metric.ball p r)) :
    IsMeromorphicExtOn f ∅ U := by
  refine isMeromorphicExtOn_of_analyticOnNhd (fun p hp ↦ ?_) hU
  obtain ⟨r, hr, hball, hunif⟩ := hf p hp
  exact (hunif.differentiableOn (hF.mono fun _ hFn ↦ hFn.mono hball)
    isOpen_ball).analyticAt_of_finiteDimensional (Metric.ball_mem_nhds p hr)

/-- A uniform limit of complex-differentiable functions on an open subset of a finite-dimensional
complex normed space is meromorphic with empty singular locus. -/
theorem isMeromorphicExtOn_of_tendstoUniformlyOn_of_finiteDimensional
    [FiniteDimensional ℂ V] {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → V → ℂ} {f : V → ℂ} {U : Set V} (hU : IsOpen U)
    (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) U) (hf : TendstoUniformlyOn F f l U) :
    IsMeromorphicExtOn f ∅ U :=
  isMeromorphicExtOn_of_differentiableOn_of_finiteDimensional (hf.differentiableOn hF hU) hU

end AlgebraAndDivision

/-! ### Affine Linear Pullback Permanence -/

section AffinePullback

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Affine linear pullback of `Complex.IsMeromorphicExtOn` along an open continuous linear map
`T : V →L[ℂ] W`. -/
theorem IsMeromorphicExtOn.comp_affine_of_isOpenMap {f : W → ℂ} {S' U' : Set W}
    {S U : Set V} (hf : IsMeromorphicExtOn f S' U') (hU : IsOpen U)
    (T : V →L[ℂ] W) (c : W) (hT : IsOpenMap T)
    (hmaps : MapsTo (fun z ↦ T z + c) U U') (hmapsS : MapsTo (fun z ↦ T z + c) (U \ S) (U' \ S')) :
    IsMeromorphicExtOn (fun z ↦ f (T z + c)) S U := by
  let A : V → W := fun z ↦ T z + c
  have hA_an : ∀ z : V, AnalyticAt ℂ A z := fun z ↦ (T.analyticAt z).add analyticAt_const
  have hA_open : IsOpenMap A := (Homeomorph.addRight c).isOpenMap.comp hT
  refine ⟨fun z hz ↦ (hf.1 (A z) (hmapsS hz)).comp (hA_an z), fun p hp ↦ ?_⟩
  rcases hf.2 (A p) (hmaps hp) with ⟨_, r', hr', _, g', h', hg', hh', hq', hEq'⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (hU.inter (Metric.isOpen_ball.preimage (T.continuous.add continuous_const))) p
    ⟨hp, Metric.mem_ball_self hr'⟩
  have hball_U : Metric.ball p r ⊆ U := hball.trans inter_subset_left
  have hball_A : MapsTo A (Metric.ball p r) (Metric.ball (A p) r') := fun z hz ↦ (hball hz).2
  obtain ⟨_, ⟨q, hq_ball, rfl⟩, hq_ne⟩ := exists_ne_zero_of_analyticOnNhd_open_subset_ball hh' hq'
    (hA_open _ isOpen_ball) ⟨A p, p, Metric.mem_ball_self hr, rfl⟩ (image_subset_iff.mpr hball_A)
  exact ⟨hp, r, hr, hball_U, fun z ↦ g' (A z), fun z ↦ h' (A z),
    fun z hz ↦ (hg' (A z) (hball_A hz)).comp (hA_an z),
    fun z hz ↦ (hh' (A z) (hball_A hz)).comp (hA_an z), ⟨q, hq_ball, hq_ne⟩,
    fun z hz ↦ hEq' (A z) ⟨hball_A hz.1, (hmapsS ⟨hball_U hz.1, hz.2⟩).2⟩⟩

/-- Affine linear pullback of `Complex.IsMeromorphicExtOn` along a surjective continuous linear
map `T : V →L[ℂ] W` between Banach spaces. -/
theorem IsMeromorphicExtOn.comp_affine [CompleteSpace V] [CompleteSpace W]
    {f : W → ℂ} {S' U' : Set W} {S U : Set V} (hf : IsMeromorphicExtOn f S' U')
    (hU : IsOpen U) (T : V →L[ℂ] W) (c : W) (hT : Function.Surjective T)
    (hmaps : MapsTo (fun z ↦ T z + c) U U') (hmapsS : MapsTo (fun z ↦ T z + c) (U \ S) (U' \ S')) :
    IsMeromorphicExtOn (fun z ↦ f (T z + c)) S U :=
  hf.comp_affine_of_isOpenMap hU T c (T.isOpenMap hT) hmaps hmapsS

/-- Translation pullback of `Complex.IsMeromorphicExtOn` on an arbitrary complex normed space. -/
theorem IsMeromorphicExtOn.comp_add {f : V → ℂ} {S' U' : Set V} {S U : Set V}
    (hf : IsMeromorphicExtOn f S' U') (hU : IsOpen U) (c : V)
    (hmaps : MapsTo (fun z ↦ z + c) U U') (hmapsS : MapsTo (fun z ↦ z + c) (U \ S) (U' \ S')) :
    IsMeromorphicExtOn (fun z ↦ f (z + c)) S U :=
  hf.comp_affine_of_isOpenMap hU (ContinuousLinearMap.id ℂ V) c IsOpenMap.id hmaps hmapsS

end AffinePullback

/-! ### Path-Connectedness and Identity Principle off Countable Hyperplanes -/

section HyperplaneIdentity

/-- In `ℂ`, the complement `Set.univ \ C` of any countable set `C` is path-connected. -/
theorem isPathConnected_compl_countable {C : Set ℂ} (hC : C.Countable) :
    IsPathConnected (Set.univ \ C) := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  simpa only [compl_eq_univ_sdiff] using hC.isPathConnected_compl_of_one_lt_rank hrank

/-- In `ℂ`, the complement `Set.univ \ C` of any countable set `C` is preconnected. -/
theorem isPreconnected_univ_diff_countable {C : Set ℂ} (hC : C.Countable) :
    IsPreconnected (Set.univ \ C) :=
  (isPathConnected_compl_countable hC).isConnected.isPreconnected

private lemma linearIndependent_complex_pair {x : ℂ} (hx : x ≠ 0) :
    LinearIndependent ℝ ![x, Complex.I * x] := by
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  have hsum : ((g 0 : ℂ) + (g 1 : ℂ) * Complex.I) * x = 0 := by
    simpa [Fin.sum_univ_two, Complex.real_smul, add_mul, mul_assoc] using hg
  have hzero : (g 0 : ℂ) + (g 1 : ℂ) * Complex.I = 0 := (mul_eq_zero.mp hsum).resolve_right hx
  intro i; fin_cases i
  · simpa [Complex.ext_iff] using congrArg Complex.re hzero
  · simpa [Complex.ext_iff] using congrArg Complex.im hzero

private lemma countable_segment_inter {m u v : ℂ} {C : Set ℂ} (hC : C.Countable)
    (hli : LinearIndependent ℝ ![u, v]) (hmu : m + u ∉ C) :
    Set.Countable {t : ℝ | (segment ℝ (m + u) (m + t • v) ∩ C).Nonempty} := by
  refine countable_ofPred_nonempty_of_disjoint (fun t₁ t₂ hne ↦ ?_)
    (fun _ ↦ inter_subset_right) hC
  dsimp only [Function.onFun]; rw [disjoint_iff_inter_eq_empty]
  have hN : {m + u} ∩ C = ∅ := by simpa only [singleton_inter_eq_empty] using hmu
  rw [inter_assoc, inter_comm C, inter_assoc, inter_self, ← inter_assoc, ← subset_empty_iff, ← hN]
  exact inter_subset_inter_left _
    (segment_inter_eq_endpoint_of_linearIndependent_of_ne hli hne.symm m).subset

private lemma joinedIn_convex_diff_countable {Ω C : Set ℂ} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hC : C.Countable) {a b : ℂ} (ha : a ∈ Ω \ C) (hb : b ∈ Ω \ C) : JoinedIn (Ω \ C) a b := by
  rcases eq_or_ne a b with rfl | hab
  · exact JoinedIn.refl ha
  let m : ℂ := (2 : ℝ)⁻¹ • (a + b); let x : ℂ := (2 : ℝ)⁻¹ • (b - a); let y : ℂ := Complex.I * x
  have hm_mem : m ∈ Ω := (show (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = m by simp [m, smul_add]) ▸
    hΩc ha.1 hb.1 (by norm_num) (by norm_num) (by norm_num)
  have Ia : m - x = a := by simp only [m, x]; module
  have Ib : m + x = b := by simp only [m, x]; module
  have hx_ne : x ≠ 0 := by simpa [x] using sub_ne_zero.mpr hab.symm
  have hy_pos : 0 < ‖y‖ := by simp only [y, norm_mul, norm_I, one_mul]; exact norm_pos_iff.mpr hx_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩo m hm_mem
  have hli : LinearIndependent ℝ ![x, y] := linearIndependent_complex_pair hx_ne
  have hli' : LinearIndependent ℝ ![-x, y] := by
    convert hli.units_smul ![-1, 1]; simp [← List.ofFn_inj]
  have hA := countable_segment_inter hC hli (Ib.symm ▸ hb.2)
  have hB : Set.Countable {t : ℝ | (segment ℝ (m - x) (m + t • y) ∩ C).Nonempty} := by
    simpa only [sub_eq_add_neg] using
      countable_segment_inter hC hli' (by rw [← sub_eq_add_neg, Ia]; exact ha.2)
  set δ := r / ‖y‖
  have hdiff : (Ioo (-δ) δ \ ({t : ℝ | (segment ℝ (m + x) (m + t • y) ∩ C).Nonempty} ∪
      {t : ℝ | (segment ℝ (m - x) (m + t • y) ∩ C).Nonempty})).Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
    have hc := (hA.union hB).mono hempty
    rw [Cardinal.Real.Ioo_countable_iff] at hc; linarith [div_pos hr hy_pos]
  obtain ⟨t, ht_Ioo, ht_avoid⟩ := hdiff
  simp only [mem_union, mem_ofPred_eq, not_or, not_nonempty_iff_eq_empty] at ht_avoid
  have hz_Ω : m + t • y ∈ Ω := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖y‖ < δ * ‖y‖ := mul_lt_mul_of_pos_right (abs_lt.mpr ht_Ioo) hy_pos
      _ = r := div_mul_cancel₀ r hy_pos.ne'
  exact (JoinedIn.of_segment_subset (subset_sdiff.mpr ⟨hΩc.segment_subset ha.1 hz_Ω,
    by rw [disjoint_iff_inter_eq_empty, ← Ia]; exact ht_avoid.2⟩)).trans
    (JoinedIn.of_segment_subset (subset_sdiff.mpr ⟨hΩc.segment_subset hb.1 hz_Ω,
      by rw [disjoint_iff_inter_eq_empty, ← Ib]; exact ht_avoid.1⟩)).symm

/-- Every nonempty convex open subset of `ℂ` minus a countable set is path-connected. -/
theorem isPathConnected_convex_diff_countable {Ω C : Set ℂ} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hC : C.Countable) : IsPathConnected (Ω \ C) := by
  obtain ⟨x₀, hx₀⟩ := hΩne; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩo x₀ hx₀
  have hne : (Ω \ C).Nonempty := by
    let φ : ℝ → ℂ := fun t ↦ x₀ + (t : ℂ)
    have hpre : ¬ (Ioo (-r) r ⊆ φ ⁻¹' C) := fun hsub ↦ by
      have hc := (hC.preimage fun t₁ t₂ h ↦ by simpa [φ] using congrArg Complex.re h).mono hsub
      rw [Cardinal.Real.Ioo_countable_iff] at hc; linarith
    obtain ⟨t, ht_Ioo, ht_C⟩ := not_subset.mp hpre
    refine ⟨φ t, hball ?_, ht_C⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ht_Ioo
  exact isPathConnected_iff.mpr
    ⟨hne, fun _ ha _ hb ↦ joinedIn_convex_diff_countable hΩo hΩc hC ha hb⟩

/-- Every convex open subset of `ℂ` minus a countable set is preconnected. -/
theorem isPreconnected_convex_diff_countable {Ω C : Set ℂ} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hC : C.Countable) : IsPreconnected (Ω \ C) := by
  by_cases hΩne : Ω.Nonempty
  · exact (isPathConnected_convex_diff_countable hΩo hΩc hΩne hC).isConnected.isPreconnected
  · rw [not_nonempty_iff_eq_empty.mp hΩne, empty_sdiff]; exact isPreconnected_empty

section NormedSpaceHyperplanes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma joinedIn_convex_diff_countable_hyperplanes {ι : Type*} [Countable ι]
    {D : Set V} (hDo : IsOpen D) (hDc : Convex ℝ D) (L : ι → V →L[ℂ] ℂ) (c : ι → ℂ)
    {x y : V} (hx : x ∈ D \ ⋃ i, {z : V | L i z = c i})
    (hy : y ∈ D \ ⋃ i, {z : V | L i z = c i}) :
    JoinedIn (D \ ⋃ i, {z : V | L i z = c i}) x y := by
  let S : Set V := ⋃ i, {z : V | L i z = c i}
  let γ : ℂ → V := fun t ↦ x + t • (y - x)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hΩc : Convex ℝ (γ ⁻¹' D) := fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
    have hlin : γ (a • t₁ + b • t₂) = a • γ t₁ + b • γ t₂ := by
      calc γ (a • t₁ + b • t₂) = x + (a • t₁ + b • t₂) • (y - x) := rfl
        _ = (a • x + b • x) + (a • (t₁ • (y - x)) + b • (t₂ • (y - x))) := by
            rw [← add_smul, hab, one_smul, add_smul, smul_assoc, smul_assoc]
        _ = a • γ t₁ + b • γ t₂ := by simp only [γ, smul_add]; abel
    change γ (a • t₁ + b • t₂) ∈ D; rw [hlin]; exact hDc ht₁ ht₂ ha hb hab
  have hC : (γ ⁻¹' S).Countable := by
    rw [show γ ⁻¹' S = ⋃ i : ι, {t : ℂ | L i (γ t) = c i} by ext t; simp [S]]
    refine Set.countable_iUnion fun i ↦ ?_
    have hxi : L i x ≠ c i := fun h ↦ hx.2 (mem_iUnion.mpr ⟨i, h⟩)
    by_cases hslope : L i (y - x) = 0
    · rw [show {t : ℂ | L i (γ t) = c i} = ∅ by
        ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, γ, map_add, map_smul,
          smul_eq_mul, hslope, mul_zero, add_zero]; exact hxi]
      exact countable_empty
    · refine (countable_singleton ((c i - L i x) / L i (y - x))).mono fun t ht ↦ ?_
      simp only [mem_ofPred_eq, mem_singleton_iff] at ht ⊢
      have hlin : L i x + t * L i (y - x) = c i := by
        simpa [γ, map_add, map_smul, smul_eq_mul] using ht
      exact eq_div_of_mul_eq hslope (by linear_combination hlin)
  have him : γ '' ((γ ⁻¹' D) \ (γ ⁻¹' S)) ⊆ D \ S := by rintro _ ⟨t, ht, rfl⟩; exact ht
  simpa [γ] using ((joinedIn_convex_diff_countable (a := (0 : ℂ)) (b := (1 : ℂ))
    (hDo.preimage hγ_cont) hΩc hC
    ⟨by simpa [γ] using hx.1, by simpa [S, γ] using hx.2⟩
    ⟨by simpa [γ] using hy.1, by simpa [S, γ] using hy.2⟩).map hγ_cont.continuousOn).mono him

/-- A convex open subset `D` of a complex normed space minus a countable union of affine
hyperplanes `{z | L i z = c i}` is preconnected. -/
theorem isPreconnected_convex_diff_countable_hyperplanes {ι : Type*} [Countable ι]
    {D : Set V} (hDo : IsOpen D) (hDc : Convex ℝ D) (L : ι → V →L[ℂ] ℂ) (c : ι → ℂ) :
    IsPreconnected (D \ ⋃ i, {z : V | L i z = c i}) := by
  by_cases hne : (D \ ⋃ i, {z : V | L i z = c i}).Nonempty
  · exact (isPathConnected_iff.mpr ⟨hne, fun _ hx _ hy ↦
      joinedIn_convex_diff_countable_hyperplanes hDo hDc L c hx hy⟩).isConnected.isPreconnected
  · rw [not_nonempty_iff_eq_empty.mp hne]; exact isPreconnected_empty

private lemma exists_ball_map_ne {L : V →L[ℂ] ℂ} {c : ℂ} {w v : V} {r : ℝ}
    (hr : 0 < r) (hw : L w = c) (hv : L v ≠ 0) : ∃ z ∈ Metric.ball w r, L z ≠ c := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦ hv (by rw [h0, map_zero])
  let t : ℂ := ((r / (2 * ‖v‖)) : ℝ)
  refine ⟨w + t • v, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hv_pos.ne']
      _ < r := half_lt_self hr
  · simp only [map_add, map_smul, smul_eq_mul, hw, ne_eq, add_eq_left, mul_eq_zero]
    exact not_or.mpr ⟨Complex.ofReal_ne_zero.mpr (by positivity), hv⟩

/-- In a Baire complex normed space, a nonempty open set `D` minus a countable union of affine
hyperplanes each missing at least one point of `D` is nonempty. -/
theorem nonempty_convex_diff_countable_hyperplanes [BaireSpace V] {ι : Type*} [Countable ι]
    {D : Set V} (hDo : IsOpen D) (hDne : D.Nonempty) (L : ι → V →L[ℂ] ℂ) (c : ι → ℂ)
    (hL : ∀ i, ∃ z ∈ D, L i z ≠ c i) : (D \ ⋃ i, {z : V | L i z = c i}).Nonempty := by
  have hdense : ∀ i, Dense {z : V | L i z ≠ c i} := fun i ↦ by
    obtain ⟨z₀, _, hz₀⟩ := hL i; rw [Metric.dense_iff]; intro w r hr
    by_cases hw : L i w ≠ c i
    · exact ⟨w, mem_ball_self hr, hw⟩
    · push Not at hw
      have hzw : L i (z₀ - w) ≠ 0 := by rw [map_sub, hw]; exact sub_ne_zero.mpr hz₀
      exact exists_ball_map_ne hr hw hzw
  obtain ⟨z, hzD, hz_inter⟩ := (dense_iInter_of_isOpen
    (fun i ↦ isOpen_ne.preimage (L i).continuous) hdense).inter_open_nonempty D hDo hDne
  exact ⟨z, hzD, by simpa only [mem_iUnion, mem_ofPred_eq, mem_preimage, not_exists]
    using mem_iInter.mp hz_inter⟩

/-- In a Baire complex normed space, a nonempty convex open set minus a countable union of affine
hyperplanes each missing at least one point of `D` is path-connected. -/
theorem isPathConnected_convex_diff_countable_hyperplanes [BaireSpace V] {ι : Type*} [Countable ι]
    {D : Set V} (hDo : IsOpen D) (hDc : Convex ℝ D) (hDne : D.Nonempty)
    (L : ι → V →L[ℂ] ℂ) (c : ι → ℂ) (hL : ∀ i, ∃ z ∈ D, L i z ≠ c i) :
    IsPathConnected (D \ ⋃ i, {z : V | L i z = c i}) :=
  isPathConnected_iff.mpr ⟨nonempty_convex_diff_countable_hyperplanes hDo hDne L c hL,
    fun _ hx _ hy ↦ joinedIn_convex_diff_countable_hyperplanes hDo hDc L c hx hy⟩

/-- Variant of `Complex.isPathConnected_convex_diff_countable_hyperplanes` assuming each `L i ≠ 0`.
-/
theorem isPathConnected_convex_diff_countable_hyperplanes_of_ne_zero [BaireSpace V]
    {ι : Type*} [Countable ι] {D : Set V} (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hDne : D.Nonempty) (L : ι → V →L[ℂ] ℂ) (c : ι → ℂ) (hL : ∀ i, L i ≠ 0) :
    IsPathConnected (D \ ⋃ i, {z : V | L i z = c i}) := by
  refine isPathConnected_convex_diff_countable_hyperplanes hDo hDc hDne L c fun i ↦ ?_
  obtain ⟨x, hx⟩ := hDne
  by_cases hix : L i x ≠ c i
  · exact ⟨x, hx, hix⟩
  · push Not at hix
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hDo x hx
    obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero (hL i)
    obtain ⟨z, hz, hzc⟩ := exists_ball_map_ne hr hix hv
    exact ⟨z, hball hz, hzc⟩

/-- Removing a locally finite family of affine hyperplanes from an open set `D` yields an open
set. -/
theorem isOpen_diff_iUnion_hyperplanes_of_locallyFinite {ι : Type*}
    {D : Set V} (hDo : IsOpen D) (L : ι → V →L[ℂ] ℂ) (c : ι → ℂ)
    (hLF : LocallyFinite (fun i ↦ {z : V | L i z = c i})) :
    IsOpen (D \ ⋃ i, {z : V | L i z = c i}) :=
  hDo.sdiff (hLF.isClosed_iUnion fun i ↦ isClosed_singleton.preimage (L i).continuous)

/-- Removing finitely many affine hyperplanes from an open set `D` leaves an open set. -/
theorem isOpen_diff_iUnion_hyperplanes_of_finite {ι : Type*} [Finite ι]
    {D : Set V} (hDo : IsOpen D) (L : ι → V →L[ℂ] ℂ) (c : ι → ℂ) :
    IsOpen (D \ ⋃ i, {z : V | L i z = c i}) :=
  isOpen_diff_iUnion_hyperplanes_of_locallyFinite hDo L c (locallyFinite_of_finite _)

/-- **Identity theorem on a convex open set minus countably many affine hyperplanes**
(neighborhood-equality form). -/
theorem eqOn_of_analyticOnNhd_of_convex_diff_countable_hyperplanes {ι : Type*} [Countable ι]
    {D : Set V} (hDo : IsOpen D) (hDc : Convex ℝ D) {L : ι → V →L[ℂ] ℂ} {c : ι → ℂ}
    {f g : V → ℂ}
    (hf : AnalyticOnNhd ℂ f (D \ ⋃ i, {z : V | L i z = c i}))
    (hg : AnalyticOnNhd ℂ g (D \ ⋃ i, {z : V | L i z = c i}))
    {z₀ : V} (hz₀ : z₀ ∈ D \ ⋃ i, {z : V | L i z = c i}) (hfg : f =ᶠ[𝓝 z₀] g) :
    EqOn f g (D \ ⋃ i, {z : V | L i z = c i}) :=
  hf.eqOn_of_preconnected_of_eventuallyEq hg
    (isPreconnected_convex_diff_countable_hyperplanes hDo hDc L c) hz₀ hfg

/-- **Identity theorem on a convex open set minus countably many affine hyperplanes** (nonempty
open subset form). -/
theorem eqOn_of_analyticOnNhd_of_convex_diff_countable_hyperplanes_of_open {ι : Type*} [Countable ι]
    {D W : Set V} (hDo : IsOpen D) (hDc : Convex ℝ D) {L : ι → V →L[ℂ] ℂ} {c : ι → ℂ}
    {f g : V → ℂ}
    (hf : AnalyticOnNhd ℂ f (D \ ⋃ i, {z : V | L i z = c i}))
    (hg : AnalyticOnNhd ℂ g (D \ ⋃ i, {z : V | L i z = c i}))
    (hWo : IsOpen W) (hWne : W.Nonempty) (hWD : W ⊆ D \ ⋃ i, {z : V | L i z = c i})
    (hfg : EqOn f g W) : EqOn f g (D \ ⋃ i, {z : V | L i z = c i}) := by
  obtain ⟨z₀, hz₀⟩ := hWne
  exact eqOn_of_analyticOnNhd_of_convex_diff_countable_hyperplanes hDo hDc hf hg (hWD hz₀)
    (Filter.eventually_of_mem (hWo.mem_nhds hz₀) hfg)

/-- Identity theorem for `Complex.IsMeromorphicExtOn` functions whose singular sets lie inside a
countable union of affine hyperplanes in a convex open set `D`. -/
theorem eqOn_of_isMeromorphicExtOn_of_convex_diff_countable_hyperplanes {ι : Type*} [Countable ι]
    {D W S₁ S₂ : Set V} (hDc : Convex ℝ D) {L : ι → V →L[ℂ] ℂ} {c : ι → ℂ} {f g : V → ℂ}
    (hf : IsMeromorphicExtOn f S₁ D) (hg : IsMeromorphicExtOn g S₂ D)
    (hS₁ : S₁ ⊆ ⋃ i, {z : V | L i z = c i}) (hS₂ : S₂ ⊆ ⋃ i, {z : V | L i z = c i})
    (hWo : IsOpen W) (hWne : W.Nonempty) (hWD : W ⊆ D \ ⋃ i, {z : V | L i z = c i})
    (hfg : EqOn f g W) : EqOn f g (D \ ⋃ i, {z : V | L i z = c i}) :=
  eqOn_of_analyticOnNhd_of_convex_diff_countable_hyperplanes_of_open hf.isOpen hDc
    (hf.analyticOnNhd.mono (sdiff_subset_sdiff_right hS₁))
    (hg.analyticOnNhd.mono (sdiff_subset_sdiff_right hS₂)) hWo hWne hWD hfg

end NormedSpaceHyperplanes

end HyperplaneIdentity

/-! ### Riemann Zeta Bridge and Positive / Essential-Singularity Witnesses -/

section BridgesAndWitnesses

/-- The Riemann zeta function `riemannZeta` is `Complex.IsMeromorphicExtOn` on `Set.univ` in `ℂ`
with singular locus `{1}`. -/
theorem isMeromorphicExtOn_riemannZeta_complex : IsMeromorphicExtOn riemannZeta {1} Set.univ := by
  refine ⟨by simpa only [compl_eq_univ_sdiff] using analyticOn_riemannZeta, fun p _ ↦ ?_⟩
  by_cases hp : p = 1
  · subst hp
    let g : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1
    have hg_diff : DifferentiableOn ℂ g Set.univ := by
      rw [← differentiableOn_compl_singleton_and_continuousAt_iff (c := (1 : ℂ)) Filter.univ_mem]
      refine ⟨fun s hs ↦ ?_, continuousAt_update_same.mpr riemannZeta_residue_one⟩
      have hs' : s ≠ 1 := by simpa using hs
      refine (((differentiableAt_id.sub_const 1).mul
        (differentiableAt_riemannZeta hs')).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hs')
          fun w hw ↦ Function.update_of_ne hw _ _)).differentiableWithinAt
    refine ⟨trivial, 1, one_pos, subset_univ _, g, fun s ↦ s - 1,
      (hg_diff.analyticOnNhd isOpen_univ).mono (subset_univ _),
      analyticOnNhd_id.sub analyticOnNhd_const,
      ⟨(3 / 2 : ℂ), by rw [Metric.mem_ball, dist_eq_norm]; norm_num, by norm_num⟩,
      fun z hz ↦ by dsimp only [g]; rw [Function.update_of_ne hz.2]⟩
  · have hr : 0 < dist p 1 := dist_pos.mpr hp
    exact ⟨trivial, dist p 1, hr, subset_univ _, riemannZeta, fun _ ↦ 1,
      analyticOn_riemannZeta.mono fun z hz h1 ↦ by
        rw [h1, Metric.mem_ball, dist_comm] at hz; exact lt_irrefl _ hz,
      analyticOnNhd_const, ⟨p, Metric.mem_ball_self hr, one_ne_zero⟩, fun _ _ ↦ one_mul _⟩

/-- One-dimensional coordinate bridge: `fun s : Fin 1 → ℂ ↦ riemannZeta (s 0)` is
`Complex.IsMeromorphicExtOn` on `Set.univ` with singular locus `{s : Fin 1 → ℂ | s 0 = 1}`. -/
theorem isMeromorphicExtOn_riemannZeta :
    IsMeromorphicExtOn (fun s : Fin 1 → ℂ ↦ riemannZeta (s 0))
      {s : Fin 1 → ℂ | s 0 = 1} Set.univ := by
  let T : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0
  simpa only [T, ContinuousLinearMap.proj_apply, add_zero] using
    isMeromorphicExtOn_riemannZeta_complex.comp_affine isOpen_univ T 0 (fun w ↦ ⟨fun _ ↦ w, rfl⟩)
      (mapsTo_univ _ _) (fun z hz ↦ ⟨trivial, by simpa [T] using hz.2⟩)

/-- Positive non-analytic witness on `Fin 2 → ℂ`: `z ↦ (z 0 - 1)⁻¹` is `Complex.IsMeromorphicExtOn`
on `Set.univ` with singular locus `{z | z 0 = 1}`. -/
theorem isMeromorphicExtOn_inv_coord_zero_sub_one :
    IsMeromorphicExtOn (fun z : Fin 2 → ℂ ↦ (z 0 - 1)⁻¹)
      {z : Fin 2 → ℂ | z 0 = 1} Set.univ := by
  let φ : (Fin 2 → ℂ) → ℂ := fun z ↦ z 0 - 1
  have hφ : AnalyticOnNhd ℂ φ Set.univ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticOnNhd
      Set.univ).sub analyticOnNhd_const
  have hdiv := (isMeromorphicExtOn_const (V := Fin 2 → ℂ) 1
    isOpen_univ).div_of_analyticOnNhd_of_isPreconnected convex_univ.isPreconnected hφ
    ⟨0, trivial, by simp [φ]⟩
  rw [show ∅ ∪ {z ∈ (Set.univ : Set (Fin 2 → ℂ)) | φ z = 0} = {z : Fin 2 → ℂ | z 0 = 1} by
    ext z; simp [φ, sub_eq_zero]] at hdiv
  exact hdiv.congr fun _ _ ↦ one_div _

/-- Sharpness of the singular locus: `z ↦ (z 0 - 1)⁻¹` is not analytic on `Set.univ` in
`Fin 2 → ℂ`. -/
theorem not_analyticOnNhd_inv_coord_zero_sub_one :
    ¬ AnalyticOnNhd ℂ (fun z : Fin 2 → ℂ ↦ (z 0 - 1)⁻¹) Set.univ := by
  intro han
  let γ : ℝ → Fin 2 → ℂ := fun t _ ↦ 1 + (t : ℂ)
  have hmul : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * ((γ t) 0 - 1)⁻¹) 0 :=
    Complex.continuous_ofReal.continuousAt.mul ((han (fun _ ↦ 1) trivial).continuousAt.comp_of_eq
      (continuous_pi fun _ ↦ continuous_const.add Complex.continuous_ofReal).continuousAt
      (by ext i; simp [γ]))
  have hlim0 : Tendsto (fun t : ℝ ↦ (t : ℂ) * ((γ t) 0 - 1)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using hmul.tendsto.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun t : ℝ ↦ (t : ℂ) * ((γ t) 0 - 1)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [γ, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne')]
  exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)

/-- Essential-singularity sharpness witness: `z ↦ Complex.exp ((z 0)⁻¹)` is not locally
meromorphic at `0` on `Fin 1 → ℂ` with singular locus `{0}`. -/
theorem not_isMeromorphicAtOn_exp_inv :
    ¬ IsMeromorphicAtOn (fun z : Fin 1 → ℂ ↦ Complex.exp ((z 0)⁻¹)) {0} Set.univ 0 := by
  rintro ⟨_, r, hr, -, g, h, hg, hh, ⟨q, hq_mem, hq_ne⟩, hEq⟩
  let ι : ℂ → Fin 1 → ℂ := fun w _ ↦ w
  have hι_an : ∀ w : ℂ, AnalyticAt ℂ ι w := fun w ↦
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℂ ℂ).analyticAt w
  have hι_ball : MapsTo ι (Metric.ball (0 : ℂ) r) (Metric.ball (0 : Fin 1 → ℂ) r) :=
    fun w hw ↦ by rw [mem_ball_zero_iff] at hw ⊢; rw [pi_norm_lt_iff hr]; exact fun _ ↦ hw
  let g₁ := fun w ↦ g (ι w); let h₁ := fun w ↦ h (ι w)
  have hg₁ : AnalyticAt ℂ g₁ 0 := (hg (ι 0) (hι_ball (Metric.mem_ball_self hr))).comp (hι_an 0)
  have hh₁ : AnalyticOnNhd ℂ h₁ (Metric.ball (0 : ℂ) r) :=
    fun w hw ↦ (hh (ι w) (hι_ball hw)).comp (hι_an w)
  have hq0_mem : q 0 ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff] at hq_mem ⊢; exact (norm_le_pi_norm q 0).trans_lt hq_mem
  have hnot_ev : ¬ ∀ᶠ w in 𝓝 (0 : ℂ), h₁ w = 0 := fun hev ↦ hq_ne (by
    have hιq : ι (q 0) = q := funext fun j ↦ by simp [ι, Subsingleton.elim j 0]
    simpa [h₁, hιq] using hh₁.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr) hev hq0_mem)
  obtain ⟨n, k, hk_an, hk_ne, hk_eq⟩ :=
    (hh₁ 0 (Metric.mem_ball_self hr)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot_ev
  have hofReal : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hM : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖g₁ t‖ ≤ ‖g₁ 0‖ + 1 :=
    ((hg₁.continuousAt.norm.tendsto.comp hofReal).eventually
      (gt_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  have hk_large : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖k 0‖ / 2 ≤ ‖k t‖ :=
    (hk_an.continuousAt.norm.tendsto.comp hofReal).eventually
      (le_mem_nhds (half_lt_self (norm_pos_iff.mpr hk_ne)))
  have htop : Tendsto (fun t : ℝ ↦ ‖g₁ t‖) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_
      (((Real.tendsto_exp_div_pow_atTop n).comp tendsto_inv_nhdsGT_zero).const_mul_atTop
        (half_pos (norm_pos_iff.mpr hk_ne)))
    filter_upwards [self_mem_nhdsWithin, hofReal.eventually (Metric.ball_mem_nhds 0 hr),
      hofReal.eventually (by simpa only [sub_zero, smul_eq_mul] using hk_eq), hk_large] with
      t (ht_pos : 0 < t) ht_ball ht_hk ht_k
    have hι_ne : ι (t : ℂ) ≠ 0 := fun h0 ↦ Complex.ofReal_ne_zero.mpr ht_pos.ne' (congr_fun h0 0)
    have hEq_t : h₁ t * Complex.exp ((t : ℂ)⁻¹) = g₁ t := hEq (ι t) ⟨hι_ball ht_ball, hι_ne⟩
    have hnorm_exp : ‖Complex.exp ((t : ℂ)⁻¹)‖ = Real.exp t⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.norm_exp_ofReal]
    have hnorm_pow : ‖(t : ℂ) ^ n‖ = ((t⁻¹) ^ n)⁻¹ := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos, inv_pow, inv_inv]
    rw [← hEq_t, norm_mul, ht_hk, norm_mul, hnorm_exp, hnorm_pow, div_eq_mul_inv]
    calc (‖k 0‖ / 2) * (Real.exp t⁻¹ * ((t⁻¹) ^ n)⁻¹)
        ≤ ‖k t‖ * (Real.exp t⁻¹ * ((t⁻¹) ^ n)⁻¹) := mul_le_mul_of_nonneg_right ht_k (by positivity)
      _ = ((t⁻¹) ^ n)⁻¹ * ‖k t‖ * Real.exp t⁻¹ := by ring
  obtain ⟨t, ht_gt, ht_le⟩ := ((htop.eventually_gt_atTop (‖g₁ 0‖ + 1)).and hM).exists
  linarith

/-- Essential-singularity sharpness witness: `z ↦ Complex.exp ((z 0)⁻¹)` is not
`Complex.IsMeromorphicExtOn` on `Set.univ` with singular locus `{0}`. -/
theorem not_isMeromorphicExtOn_exp_inv :
    ¬ IsMeromorphicExtOn (fun z : Fin 1 → ℂ ↦ Complex.exp ((z 0)⁻¹)) {0} Set.univ :=
  fun hf ↦ not_isMeromorphicAtOn_exp_inv (hf.2 0 trivial)

end BridgesAndWitnesses

end Complex
