module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Clarke's Directional Contraction Fixed-Point Theorem

This module formalizes Clarke's (1976) directional contraction fixed-point theorem as a direct
consequence of Ekeland's variational principle, together with subset and Banach-space convex
specializations, a bridge from Banach contractions (`ContractingWith`), and separating and
sharpness witnesses.

## Main declarations

- `Metric.IsDirectionalContraction`, `Metric.isDirectionalContraction_def`,
  `Metric.isDirectionalContraction_iff`, `Metric.IsDirectionalContractionOn`,
  `Metric.isDirectionalContractionOn_def`, `Metric.isDirectionalContractionOn_iff`,
  `Metric.isDirectionalContractionOn_univ`, `Metric.IsDirectionalContractionOn.restrict`,
  `Metric.isDirectionalContraction_restrict_iff`: Clarke directional contraction predicates on
  pseudometric spaces and subsets with basic monotonicity and restriction API.
- `Metric.IsDirectionalContraction.exists_isFixedPt_and_mul_dist_le_of_lt`,
  `Metric.IsDirectionalContraction.exists_isFixedPt_and_mul_dist_le`,
  `Metric.IsDirectionalContraction.exists_isFixedPt`,
  `Metric.IsDirectionalContractionOn.exists_isFixedPt_of_isComplete`,
  `Metric.IsDirectionalContractionOn.exists_isFixedPt`: Clarke's directional contraction
  fixed-point theorem on complete metric spaces, complete subsets, and closed subsets.
- `Metric.lipschitzWith_to_isDirectionalContraction`,
  `Metric.contractingWith_to_isDirectionalContraction`,
  `Metric.contractingWith_to_isDirectionalContractionOn`,
  `Metric.contractingWith_restrict_to_isDirectionalContractionOn`: bridges from `LipschitzWith`
  and `ContractingWith` to Clarke directional contractions.
- `Metric.one_sub_smul_add_smul_eq_add_smul_sub`, `Metric.dist_self_lineMap_add_dist_lineMap_eq`,
  `Metric.one_sub_smul_add_smul_ne_left`,
  `Metric.isDirectionalContractionOn_of_convex_directional`,
  `Metric.exists_isFixedPt_of_convex_directional`,
  `Metric.exists_isFixedPt_subtype_of_convex_directional`,
  `Metric.exists_isFixedPt_of_normed_directionalContraction`: Banach-space and closed convex
  subset specializations of Clarke's theorem.
- `Metric.nonContractiveDirectionalMap`, `Metric.exists_nontrivial_nonContractive_directional`,
  `Metric.exists_nontrivial_Icc_nonContractive_directional`,
  `Metric.exists_normed_directional_one_no_fixedPt`,
  `Metric.exists_incomplete_Ioo_directionalContraction_no_fixedPt`: positive non-Lipschitz
  witness and sharpness counterexamples for `k = 1` and without completeness.

## References

* Rémi Lassalle, *Contraction criteria for Brownian filtrations samplings*, arXiv:2103.12093
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped NNReal

namespace Metric

/-! ### Directional Contraction Predicates -/

section Predicates

/-- A self-map `f : X → X` on a pseudometric space is a *Clarke directional contraction* with
constant `k` if `0 ≤ k < 1` and for every `x` with `f x ≠ x`, there exists `y ≠ x` lying on the
metric segment `[x, f x]` (i.e., `dist x y + dist y (f x) = dist x (f x)`) such that
`dist (f x) (f y) ≤ k * dist x y`. -/
@[expose]
def IsDirectionalContraction {X : Type*} [PseudoMetricSpace X] (k : ℝ) (f : X → X) : Prop :=
  0 ≤ k ∧ k < 1 ∧ ∀ x : X, f x ≠ x → ∃ y : X, y ≠ x ∧
    dist x y + dist y (f x) = dist x (f x) ∧ dist (f x) (f y) ≤ k * dist x y

/-- Definitional unfolding of `Metric.IsDirectionalContraction`. -/
theorem isDirectionalContraction_def {X : Type*} [PseudoMetricSpace X]
    (k : ℝ) (f : X → X) :
    IsDirectionalContraction k f = (0 ≤ k ∧ k < 1 ∧ ∀ x : X, f x ≠ x → ∃ y : X, y ≠ x ∧
      dist x y + dist y (f x) = dist x (f x) ∧ dist (f x) (f y) ≤ k * dist x y) :=
  rfl

/-- Characterization of `Metric.IsDirectionalContraction`. -/
theorem isDirectionalContraction_iff {X : Type*} [PseudoMetricSpace X]
    {k : ℝ} {f : X → X} :
    IsDirectionalContraction k f ↔ 0 ≤ k ∧ k < 1 ∧ ∀ x : X, f x ≠ x → ∃ y : X, y ≠ x ∧
      dist x y + dist y (f x) = dist x (f x) ∧ dist (f x) (f y) ≤ k * dist x y :=
  Iff.rfl

/-- Nonnegativity of the contraction constant of `Metric.IsDirectionalContraction`. -/
theorem IsDirectionalContraction.nonneg {X : Type*} [PseudoMetricSpace X]
    {k : ℝ} {f : X → X} (hk : IsDirectionalContraction k f) : 0 ≤ k :=
  hk.1

/-- Strict sub-unit bound on the contraction constant of `Metric.IsDirectionalContraction`. -/
theorem IsDirectionalContraction.lt_one {X : Type*} [PseudoMetricSpace X]
    {k : ℝ} {f : X → X} (hk : IsDirectionalContraction k f) : k < 1 :=
  hk.2.1

/-- Monotonicity of `Metric.IsDirectionalContraction` in the contraction constant `k < 1`. -/
theorem IsDirectionalContraction.mono {X : Type*} [PseudoMetricSpace X]
    {k k' : ℝ} {f : X → X} (hk : IsDirectionalContraction k f) (hkk' : k ≤ k')
    (hk' : k' < 1) : IsDirectionalContraction k' f := by
  refine ⟨hk.1.trans hkk', hk', fun x hx ↦ ?_⟩
  obtain ⟨y, hyx, hseg, hdist⟩ := hk.2.2 x hx
  exact ⟨y, hyx, hseg, hdist.trans (mul_le_mul_of_nonneg_right hkk' dist_nonneg)⟩

/-- A self-map `f : X → X` on a pseudometric space is a *Clarke directional contraction on `s`*
with constant `k` if `0 ≤ k < 1` and for every `x ∈ s` with `f x ≠ x`, there exists `y ∈ s`
with `y ≠ x` lying on the metric segment `[x, f x]` such that
`dist (f x) (f y) ≤ k * dist x y`. -/
@[expose]
def IsDirectionalContractionOn {X : Type*} [PseudoMetricSpace X]
    (s : Set X) (k : ℝ) (f : X → X) : Prop :=
  0 ≤ k ∧ k < 1 ∧ ∀ x ∈ s, f x ≠ x → ∃ y ∈ s, y ≠ x ∧
    dist x y + dist y (f x) = dist x (f x) ∧ dist (f x) (f y) ≤ k * dist x y

/-- Definitional unfolding of `Metric.IsDirectionalContractionOn`. -/
theorem isDirectionalContractionOn_def {X : Type*} [PseudoMetricSpace X]
    (s : Set X) (k : ℝ) (f : X → X) :
    IsDirectionalContractionOn s k f = (0 ≤ k ∧ k < 1 ∧ ∀ x ∈ s, f x ≠ x → ∃ y ∈ s, y ≠ x ∧
      dist x y + dist y (f x) = dist x (f x) ∧ dist (f x) (f y) ≤ k * dist x y) :=
  rfl

/-- Characterization of `Metric.IsDirectionalContractionOn`. -/
theorem isDirectionalContractionOn_iff {X : Type*} [PseudoMetricSpace X]
    {s : Set X} {k : ℝ} {f : X → X} :
    IsDirectionalContractionOn s k f ↔ 0 ≤ k ∧ k < 1 ∧ ∀ x ∈ s, f x ≠ x → ∃ y ∈ s, y ≠ x ∧
      dist x y + dist y (f x) = dist x (f x) ∧ dist (f x) (f y) ≤ k * dist x y :=
  Iff.rfl

/-- Nonnegativity of the contraction constant of `Metric.IsDirectionalContractionOn`. -/
theorem IsDirectionalContractionOn.nonneg {X : Type*} [PseudoMetricSpace X]
    {s : Set X} {k : ℝ} {f : X → X} (hk : IsDirectionalContractionOn s k f) : 0 ≤ k :=
  hk.1

/-- Strict sub-unit bound on the contraction constant of `Metric.IsDirectionalContractionOn`. -/
theorem IsDirectionalContractionOn.lt_one {X : Type*} [PseudoMetricSpace X]
    {s : Set X} {k : ℝ} {f : X → X} (hk : IsDirectionalContractionOn s k f) : k < 1 :=
  hk.2.1

/-- Monotonicity of `Metric.IsDirectionalContractionOn` in the contraction constant `k < 1`. -/
theorem IsDirectionalContractionOn.mono {X : Type*} [PseudoMetricSpace X]
    {s : Set X} {k k' : ℝ} {f : X → X} (hk : IsDirectionalContractionOn s k f) (hkk' : k ≤ k')
    (hk' : k' < 1) : IsDirectionalContractionOn s k' f := by
  refine ⟨hk.1.trans hkk', hk', fun x hx hfx ↦ ?_⟩
  obtain ⟨y, hys, hyx, hseg, hdist⟩ := hk.2.2 x hx hfx
  exact ⟨y, hys, hyx, hseg, hdist.trans (mul_le_mul_of_nonneg_right hkk' dist_nonneg)⟩

/-- On `Set.univ`, `Metric.IsDirectionalContractionOn` coincides with
`Metric.IsDirectionalContraction`. -/
theorem isDirectionalContractionOn_univ {X : Type*} [PseudoMetricSpace X]
    {k : ℝ} {f : X → X} :
    IsDirectionalContractionOn Set.univ k f ↔ IsDirectionalContraction k f := by
  simp only [isDirectionalContractionOn_iff, isDirectionalContraction_iff, Set.mem_univ,
    true_and, forall_true_left]

/-- Restricting a map satisfying `Metric.IsDirectionalContractionOn` along an invariant subset
yields `Metric.IsDirectionalContraction` on the subtype. -/
theorem IsDirectionalContractionOn.restrict {X : Type*} [PseudoMetricSpace X]
    {s : Set X} {k : ℝ} {f : X → X} (hk : IsDirectionalContractionOn s k f)
    (hf : Set.MapsTo f s s) :
    IsDirectionalContraction k (hf.restrict f s s) := by
  have hcoe (z : s) : (hf.restrict f s s z : X) = f z.val :=
    congrFun (hf.restrict_commutes f s s) z
  refine isDirectionalContraction_iff.mpr ⟨hk.nonneg, hk.lt_one, fun x hx ↦ ?_⟩
  have hfx_ne : f x.val ≠ x.val := fun heq ↦ hx (Subtype.ext ((hcoe x).trans heq))
  obtain ⟨y, hys, hyx, hseg, hdist⟩ := hk.2.2 x.val x.property hfx_ne
  refine ⟨⟨y, hys⟩, Subtype.coe_ne_coe.mp hyx, ?_, ?_⟩
  · simpa only [Subtype.dist_eq, hcoe] using hseg
  · simpa only [Subtype.dist_eq, hcoe] using hdist

/-- A self-map restricted to an invariant subset is a Clarke directional contraction on the
subtype if and only if the ambient map is a Clarke directional contraction on the subset. -/
theorem isDirectionalContraction_restrict_iff {X : Type*} [PseudoMetricSpace X]
    {s : Set X} {k : ℝ} {f : X → X} (hf : Set.MapsTo f s s) :
    IsDirectionalContraction k (hf.restrict f s s) ↔ IsDirectionalContractionOn s k f := by
  have hcoe (z : s) : (hf.restrict f s s z : X) = f z.val :=
    congrFun (hf.restrict_commutes f s s) z
  refine ⟨fun hk ↦ isDirectionalContractionOn_iff.mpr ⟨hk.nonneg, hk.lt_one, ?_⟩,
    fun hk ↦ hk.restrict hf⟩
  intro x hx hfx
  have hsub_ne : hf.restrict f s s ⟨x, hx⟩ ≠ ⟨x, hx⟩ :=
    fun heq ↦ hfx ((hcoe ⟨x, hx⟩).symm.trans (congrArg Subtype.val heq))
  obtain ⟨⟨y, hys⟩, hyx, hseg, hdist⟩ := hk.2.2 ⟨x, hx⟩ hsub_ne
  refine ⟨y, hys, Subtype.coe_ne_coe.mpr hyx, ?_, ?_⟩
  · simpa only [Subtype.dist_eq, hcoe] using hseg
  · simpa only [Subtype.dist_eq, hcoe] using hdist

end Predicates

/-! ### Clarke's Directional Contraction Fixed-Point Theorem -/

section ClarkeMetric

/-- **Clarke's Directional Contraction Fixed-Point Theorem** (quantitative localized form): on a
complete metric space, if `f` is a continuous Clarke directional contraction with constant `k < 1`,
then for any starting point `x₀` and any slope `c ∈ (0, 1 - k)` there exists a fixed point `x`
of `f` satisfying `c * dist x x₀ ≤ dist x₀ (f x₀)`. -/
theorem IsDirectionalContraction.exists_isFixedPt_and_mul_dist_le_of_lt {X : Type*}
    [MetricSpace X] [CompleteSpace X] {k : ℝ} {f : X → X}
    (hk : IsDirectionalContraction k f) (hf : Continuous f) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 - k) (x₀ : X) :
    ∃ x : X, Function.IsFixedPt f x ∧ c * dist x x₀ ≤ dist x₀ (f x₀) := by
  let φ : X → ℝ := fun z ↦ dist z (f z)
  have hφ_cont : Continuous φ := continuous_id.dist hf
  have hφ_lsc : LowerSemicontinuous φ := hφ_cont.lowerSemicontinuous
  have hφ_bdd : BddBelow (Set.range φ) := ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩
  obtain ⟨x, hle, hmin⟩ := hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hc0 x₀
  have hfix : f x = x := by
    by_contra hfx
    obtain ⟨y, hyx, hseg, hdist⟩ := hk.2.2 x hfx
    have hpos : 0 < dist x y := dist_pos.mpr hyx.symm
    have hstrict : dist x (f x) < dist y (f y) + c * dist y x := hmin y hyx
    have htri : dist y (f y) ≤ dist y (f x) + dist (f x) (f y) := dist_triangle y (f x) (f y)
    have hmul : c * dist x y < (1 - k) * dist x y := mul_lt_mul_of_pos_right hc1 hpos
    rw [dist_comm y x] at hstrict
    linarith
  refine ⟨x, hfix, ?_⟩
  simpa [φ, hfix, dist_self, zero_add] using hle

/-- **Clarke's Directional Contraction Fixed-Point Theorem** (localized half-gap form): from any
starting point `x₀` in a complete metric space, a continuous Clarke directional contraction `f`
with constant `k < 1` admits a fixed point `x` satisfying
`((1 - k) / 2) * dist x x₀ ≤ dist x₀ (f x₀)`. -/
theorem IsDirectionalContraction.exists_isFixedPt_and_mul_dist_le {X : Type*}
    [MetricSpace X] [CompleteSpace X] {k : ℝ} {f : X → X}
    (hk : IsDirectionalContraction k f) (hf : Continuous f) (x₀ : X) :
    ∃ x : X, Function.IsFixedPt f x ∧ ((1 - k) / 2) * dist x x₀ ≤ dist x₀ (f x₀) :=
  have hpos : 0 < 1 - k := sub_pos.mpr hk.lt_one
  hk.exists_isFixedPt_and_mul_dist_le_of_lt hf (half_pos hpos) (half_lt_self hpos) x₀

/-- **Clarke's Directional Contraction Fixed-Point Theorem**: every continuous Clarke directional
contraction on a nonempty complete metric space admits at least one fixed point. -/
theorem IsDirectionalContraction.exists_isFixedPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℝ} {f : X → X} (hk : IsDirectionalContraction k f)
    (hf : Continuous f) :
    ∃ x : X, Function.IsFixedPt f x := by
  let ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x, hx, -⟩ := hk.exists_isFixedPt_and_mul_dist_le hf x₀
  exact ⟨x, hx⟩

/-- **Clarke's Directional Contraction Fixed-Point Theorem on Complete Subsets**: if `s` is a
nonempty complete subset of a metric space invariant under `f` on which `f` is continuous and a
Clarke directional contraction, then `f` has a fixed point in `s`. -/
theorem IsDirectionalContractionOn.exists_isFixedPt_of_isComplete {X : Type*} [MetricSpace X]
    {s : Set X} {k : ℝ} {f : X → X} (hk : IsDirectionalContractionOn s k f)
    (hs_comp : IsComplete s) (hs_ne : s.Nonempty) (hf_maps : Set.MapsTo f s s)
    (hf_cont : ContinuousOn f s) :
    ∃ x ∈ s, Function.IsFixedPt f x := by
  have : CompleteSpace s := hs_comp.completeSpace_coe
  have : Nonempty s := hs_ne.to_subtype
  have hf_sub : Continuous (hf_maps.restrict f s s) := hf_cont.mapsToRestrict hf_maps
  obtain ⟨⟨x, hxs⟩, hx⟩ := (hk.restrict hf_maps).exists_isFixedPt hf_sub
  exact ⟨x, hxs, congrArg Subtype.val hx.eq⟩

/-- **Clarke's Directional Contraction Fixed-Point Theorem on Closed Subsets**: if `s` is a
nonempty closed subset of a complete metric space invariant under `f` on which `f` is continuous
and a Clarke directional contraction, then `f` has a fixed point in `s`. -/
theorem IsDirectionalContractionOn.exists_isFixedPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    {s : Set X} {k : ℝ} {f : X → X} (hk : IsDirectionalContractionOn s k f)
    (hs_closed : IsClosed s) (hs_ne : s.Nonempty) (hf_maps : Set.MapsTo f s s)
    (hf_cont : ContinuousOn f s) :
    ∃ x ∈ s, Function.IsFixedPt f x :=
  hk.exists_isFixedPt_of_isComplete hs_closed.isComplete hs_ne hf_maps hf_cont

end ClarkeMetric

/-! ### Bridge from Banach Contractions -/

section ContractingBridge

/-- Every Lipschitz self-map on a pseudometric space with constant `K < 1` is a Clarke
directional contraction with constant `(K : ℝ)`. -/
theorem lipschitzWith_to_isDirectionalContraction {X : Type*} [PseudoMetricSpace X]
    {K : ℝ≥0} {f : X → X} (hf : LipschitzWith K f) (hK : K < 1) :
    IsDirectionalContraction (K : ℝ) f := by
  refine isDirectionalContraction_iff.mpr ⟨K.coe_nonneg, NNReal.coe_lt_one.mpr hK, fun x hx ↦ ?_⟩
  refine ⟨f x, hx, ?_, hf.dist_le_mul x (f x)⟩
  simp

/-- Every Banach contraction `ContractingWith K f` on a metric space is a Clarke directional
contraction with constant `(K : ℝ)`. -/
theorem contractingWith_to_isDirectionalContraction {X : Type*} [MetricSpace X]
    {K : ℝ≥0} {f : X → X} (hf : ContractingWith K f) :
    IsDirectionalContraction (K : ℝ) f :=
  lipschitzWith_to_isDirectionalContraction hf.2 hf.1

/-- Every Banach contraction `ContractingWith K f` leaving a subset `s` invariant is a Clarke
directional contraction on `s` with constant `(K : ℝ)`. -/
theorem contractingWith_to_isDirectionalContractionOn {X : Type*} [MetricSpace X]
    {s : Set X} {K : ℝ≥0} {f : X → X} (hf : ContractingWith K f) (hs : Set.MapsTo f s s) :
    IsDirectionalContractionOn s (K : ℝ) f := by
  refine isDirectionalContractionOn_iff.mpr
    ⟨K.coe_nonneg, NNReal.coe_lt_one.mpr hf.1, fun x hx hfx ↦ ?_⟩
  refine ⟨f x, hs hx, hfx, ?_, hf.2.dist_le_mul x (f x)⟩
  simp

/-- If the restriction of `f` to an invariant subset `s` satisfies `ContractingWith K`, then `f`
is a Clarke directional contraction on `s` with constant `(K : ℝ)`. -/
theorem contractingWith_restrict_to_isDirectionalContractionOn {X : Type*} [MetricSpace X]
    {s : Set X} {K : ℝ≥0} {f : X → X} (hs : Set.MapsTo f s s)
    (hf : ContractingWith K (hs.restrict f s s)) :
    IsDirectionalContractionOn s (K : ℝ) f :=
  (isDirectionalContraction_restrict_iff hs).mp (contractingWith_to_isDirectionalContraction hf)

end ContractingBridge

/-! ### Normed and Convex Banach-Space Specializations -/

section BanachConvex

/-- Algebraic identity relating convex combinations `(1 - ε) • x + ε • y` and increments
`x + ε • (y - x)` in a real vector space. -/
theorem one_sub_smul_add_smul_eq_add_smul_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y : E) (ε : ℝ) :
    (1 - ε) • x + ε • y = x + ε • (y - x) := by
  rw [sub_smul, one_smul, smul_sub]
  abel

/-- In a real seminormed space, every convex combination `(1 - ε) • x + ε • y` with
`ε ∈ [0, 1]` lies on the metric segment `[x, y]`. -/
theorem dist_self_lineMap_add_dist_lineMap_eq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {x y : E} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    dist x ((1 - ε) • x + ε • y) + dist ((1 - ε) • x + ε • y) y = dist x y := by
  rw [one_sub_smul_add_smul_eq_add_smul_sub]
  have h1 : dist x (x + ε • (y - x)) = ε * ‖y - x‖ := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε0]
  have h2 : dist (x + ε • (y - x)) y = (1 - ε) * ‖y - x‖ := by
    have hvec : x + ε • (y - x) - y = (ε - 1) • (y - x) := by
      rw [sub_smul, one_smul]
      abel
    rw [dist_eq_norm, hvec, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr hε1), neg_sub]
  have h3 : dist x y = ‖y - x‖ := by
    rw [dist_eq_norm, norm_sub_rev]
  rw [h1, h2, h3]
  ring

/-- A convex combination `(1 - ε) • x + ε • y` with `y ≠ x` and `ε ≠ 0` differs from `x`. -/
theorem one_sub_smul_add_smul_ne_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x y : E} {ε : ℝ} (hxy : y ≠ x) (hε : ε ≠ 0) :
    (1 - ε) • x + ε • y ≠ x := by
  rw [one_sub_smul_add_smul_eq_add_smul_sub]
  intro h
  have hsmul : ε • (y - x) = 0 := by simpa using congrArg (· - x) h
  rcases smul_eq_zero.mp hsmul with h0 | hsub
  · exact hε h0
  · exact hxy (sub_eq_zero.mp hsub)

private lemma convex_combination_mem_of_Ioc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC_conv : Convex ℝ C) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    (1 - ε) • x + ε • y ∈ C :=
  hC_conv hx hy (sub_nonneg.mpr hε.2) hε.1.le (by ring)

/-- A self-map on a convex subset `C` of a real seminormed space satisfying Clarke's convex
directional contraction condition is a `Metric.IsDirectionalContractionOn C k f`. -/
theorem isDirectionalContractionOn_of_convex_directional {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC_conv : Convex ℝ C) {f : E → E} (hf_maps : Set.MapsTo f C C)
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hdir : ∀ x ∈ C, f x ≠ x → ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
      dist (f ((1 - ε) • x + ε • f x)) (f x) ≤ k * dist ((1 - ε) • x + ε • f x) x) :
    IsDirectionalContractionOn C k f := by
  refine isDirectionalContractionOn_iff.mpr ⟨hk0, hk1, fun x hx hfx ↦ ?_⟩
  obtain ⟨ε, hε, hle⟩ := hdir x hx hfx
  refine ⟨(1 - ε) • x + ε • f x, convex_combination_mem_of_Ioc hC_conv hx (hf_maps hx) hε,
    one_sub_smul_add_smul_ne_left hfx hε.1.ne',
    dist_self_lineMap_add_dist_lineMap_eq hε.1.le hε.2, ?_⟩
  simpa only [dist_comm (f x), dist_comm x] using hle

/-- **Banach-Space Convex Clarke Directional Fixed-Point Theorem**: let `C` be a nonempty closed
convex subset of a real Banach space and let `f : E → E` be continuous on `C` with `f(C) ⊆ C`.
If there exists `k ∈ [0, 1)` such that every `x ∈ C` admits `ε ∈ (0, 1]` with
`dist (f ((1 - ε) • x + ε • f x)) (f x) ≤ k * dist ((1 - ε) • x + ε • f x) x`, then `f` has a
fixed point in `C`. -/
theorem exists_isFixedPt_of_convex_directional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {C : Set E} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f : E → E} (hf_maps : Set.MapsTo f C C) (hf_cont : ContinuousOn f C)
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hdir : ∀ x ∈ C, ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
      dist (f ((1 - ε) • x + ε • f x)) (f x) ≤ k * dist ((1 - ε) • x + ε • f x) x) :
    ∃ x ∈ C, Function.IsFixedPt f x :=
  (isDirectionalContractionOn_of_convex_directional hC_conv hf_maps hk0 hk1
    fun x hx _ ↦ hdir x hx).exists_isFixedPt hC_closed hC_ne hf_maps hf_cont

/-- **Banach-Space Convex Clarke Fixed-Point Theorem (Subtype Map)**: if `C` is a nonempty closed
convex subset of a real Banach space and `f : C → C` is continuous with `k ∈ [0, 1)` such that
every `x : C` admits `ε ∈ (0, 1]` satisfying the directional contraction inequality at
`(1 - ε) • x + ε • f x`, then `f` has a fixed point in `C`. -/
theorem exists_isFixedPt_subtype_of_convex_directional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {C : Set E} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f : C → C} (hf_cont : Continuous f) {k : ℝ} (hk0 : 0 ≤ k)
    (hk1 : k < 1)
    (hdir : ∀ x : C, ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
      ∀ hmem : (1 - ε) • (x : E) + ε • (f x : E) ∈ C,
        dist (f ⟨(1 - ε) • (x : E) + ε • (f x : E), hmem⟩) (f x) ≤
          k * dist ((1 - ε) • (x : E) + ε • (f x : E)) (x : E)) :
    ∃ x : C, Function.IsFixedPt f x := by
  have : CompleteSpace C := hC_closed.isComplete.completeSpace_coe
  have : Nonempty C := hC_ne.to_subtype
  refine IsDirectionalContraction.exists_isFixedPt (k := k) ?_ hf_cont
  refine isDirectionalContraction_iff.mpr ⟨hk0, hk1, fun x hx ↦ ?_⟩
  obtain ⟨ε, hε, hle⟩ := hdir x
  have hmem : (1 - ε) • (x : E) + ε • (f x : E) ∈ C :=
    convex_combination_mem_of_Ioc hC_conv x.property (f x).property hε
  have hfx_ne : (f x : E) ≠ (x : E) := fun heq ↦ hx (Subtype.ext heq)
  refine ⟨⟨_, hmem⟩, Subtype.coe_ne_coe.mp (one_sub_smul_add_smul_ne_left hfx_ne hε.1.ne'), ?_, ?_⟩
  · simpa only [Subtype.dist_eq] using
      dist_self_lineMap_add_dist_lineMap_eq hε.1.le hε.2
  · simpa only [Subtype.dist_eq, dist_comm (f x : E), dist_comm (x : E)] using hle hmem

/-- **Banach-Space Clarke Directional Fixed-Point Theorem**: every continuous self-map `f : E → E`
on a real Banach space admitting `k ∈ [0, 1)` such that for every `x : E` there exists
`ε ∈ (0, 1]` with `‖f (x + ε • (f x - x)) - f x‖ ≤ k * ‖ε • (f x - x)‖` has a fixed point. -/
theorem exists_isFixedPt_of_normed_directionalContraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} (hf_cont : Continuous f) {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hdir : ∀ x : E, ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
      ‖f (x + ε • (f x - x)) - f x‖ ≤ k * ‖ε • (f x - x)‖) :
    ∃ x : E, Function.IsFixedPt f x := by
  have hdir' : ∀ x ∈ (Set.univ : Set E), ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
      dist (f ((1 - ε) • x + ε • f x)) (f x) ≤ k * dist ((1 - ε) • x + ε • f x) x := by
    intro x _
    obtain ⟨ε, hε, hle⟩ := hdir x
    refine ⟨ε, hε, ?_⟩
    rw [one_sub_smul_add_smul_eq_add_smul_sub, dist_eq_norm, dist_eq_norm, add_sub_cancel_left]
    exact hle
  obtain ⟨x, -, hx⟩ := exists_isFixedPt_of_convex_directional Set.univ_nonempty isClosed_univ
    convex_univ (Set.mapsTo_univ f Set.univ) hf_cont.continuousOn hk0 hk1 hdir'
  exact ⟨x, hx⟩

end BanachConvex

/-! ### Positive Separating Witness and Sharpness Counterexamples -/

section Witnesses

/-- Continuous piecewise-linear map `x ↦ max 0 (min (1 / 4) (2 * (x - 1 / 2)))` on `ℝ`,
providing a Clarke directional contraction with constant `2 / 3` that fails to be `1`-Lipschitz
(and hence fails to be a Banach contraction) on both `ℝ` and `[0, 1]`. -/
@[expose]
noncomputable def nonContractiveDirectionalMap (x : ℝ) : ℝ :=
  max 0 (min (1 / 4) (2 * (x - 1 / 2)))

/-- Definitional unfolding of `Metric.nonContractiveDirectionalMap`. -/
theorem nonContractiveDirectionalMap_def (x : ℝ) :
    nonContractiveDirectionalMap x = max 0 (min (1 / 4) (2 * (x - 1 / 2))) :=
  rfl

/-- Evaluation lemma for `Metric.nonContractiveDirectionalMap`. -/
@[simp, grind =]
theorem nonContractiveDirectionalMap_apply (x : ℝ) :
    nonContractiveDirectionalMap x = max 0 (min (1 / 4) (2 * (x - 1 / 2))) :=
  rfl

/-- `Metric.nonContractiveDirectionalMap` is continuous on `ℝ`. -/
theorem continuous_nonContractiveDirectionalMap : Continuous nonContractiveDirectionalMap := by
  change Continuous (fun x : ℝ ↦ max 0 (min (1 / 4) (2 * (x - 1 / 2))))
  exact continuous_const.max (continuous_const.min
    (continuous_const.mul (continuous_id.sub continuous_const)))

private lemma nonContractiveDirectionalMap_nonneg (x : ℝ) :
    0 ≤ nonContractiveDirectionalMap x := by
  rw [nonContractiveDirectionalMap_apply]
  exact le_max_left _ _

private lemma nonContractiveDirectionalMap_le_quarter (x : ℝ) :
    nonContractiveDirectionalMap x ≤ 1 / 4 := by
  rw [nonContractiveDirectionalMap_apply]
  exact max_le (by norm_num) (min_le_left _ _)

private lemma nonContractiveDirectionalMap_comp_self (x : ℝ) :
    nonContractiveDirectionalMap (nonContractiveDirectionalMap x) = 0 := by
  have hle : nonContractiveDirectionalMap x ≤ 1 / 4 := nonContractiveDirectionalMap_le_quarter x
  rw [nonContractiveDirectionalMap_apply, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- `Metric.nonContractiveDirectionalMap` maps `[0, 1]` into `[0, 1]`. -/
theorem mapsTo_nonContractiveDirectionalMap_Icc :
    Set.MapsTo nonContractiveDirectionalMap (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro x _
  exact ⟨nonContractiveDirectionalMap_nonneg x,
    (nonContractiveDirectionalMap_le_quarter x).trans (by norm_num)⟩

/-- `0` is a fixed point of `Metric.nonContractiveDirectionalMap`. -/
theorem isFixedPt_nonContractiveDirectionalMap_zero :
    Function.IsFixedPt nonContractiveDirectionalMap 0 := by
  rw [Function.IsFixedPt, nonContractiveDirectionalMap_apply]
  norm_num

private lemma nonContractiveDirectionalMap_dir_bound (x : ℝ) :
    dist (nonContractiveDirectionalMap x)
        (nonContractiveDirectionalMap (nonContractiveDirectionalMap x)) ≤
      (2 / 3 : ℝ) * dist x (nonContractiveDirectionalMap x) := by
  rw [nonContractiveDirectionalMap_comp_self, Real.dist_eq, sub_zero,
    abs_of_nonneg (nonContractiveDirectionalMap_nonneg x), Real.dist_eq]
  have hnonneg : 0 ≤ nonContractiveDirectionalMap x := nonContractiveDirectionalMap_nonneg x
  have hquarter : nonContractiveDirectionalMap x ≤ 1 / 4 :=
    nonContractiveDirectionalMap_le_quarter x
  rcases le_or_gt x (1 / 2) with hx1 | hx1
  · have hfx0 : nonContractiveDirectionalMap x = 0 := by
      rw [nonContractiveDirectionalMap_apply, min_eq_right (by linarith),
        max_eq_left (by linarith)]
    rw [hfx0]
    positivity
  · rcases le_or_gt x (5 / 8) with hx2 | hx2
    · have hfx_eq : nonContractiveDirectionalMap x = 2 * (x - 1 / 2) := by
        rw [nonContractiveDirectionalMap_apply, min_eq_right (by linarith),
          max_eq_right (by linarith)]
      have hsub : 0 ≤ x - nonContractiveDirectionalMap x := by linarith
      rw [abs_of_nonneg hsub, hfx_eq]
      linarith
    · have hfx_eq : nonContractiveDirectionalMap x = 1 / 4 := by
        rw [nonContractiveDirectionalMap_apply, min_eq_left (by linarith),
          max_eq_right (by norm_num)]
      have hsub : 0 ≤ x - nonContractiveDirectionalMap x := by linarith
      rw [abs_of_nonneg hsub, hfx_eq]
      linarith

/-- `Metric.nonContractiveDirectionalMap` is a Clarke directional contraction on `ℝ` with constant
`2 / 3`. -/
theorem isDirectionalContraction_nonContractiveDirectionalMap :
    IsDirectionalContraction (2 / 3) nonContractiveDirectionalMap := by
  refine isDirectionalContraction_iff.mpr ⟨by norm_num, by norm_num, fun x hx ↦ ?_⟩
  refine ⟨nonContractiveDirectionalMap x, hx, ?_, nonContractiveDirectionalMap_dir_bound x⟩
  simp

/-- `Metric.nonContractiveDirectionalMap` is a Clarke directional contraction on `[0, 1]` with
constant `2 / 3`. -/
theorem isDirectionalContractionOn_nonContractiveDirectionalMap_Icc :
    IsDirectionalContractionOn (Set.Icc (0 : ℝ) 1) (2 / 3) nonContractiveDirectionalMap := by
  refine isDirectionalContractionOn_iff.mpr ⟨by norm_num, by norm_num, fun x hx hfx ↦ ?_⟩
  refine ⟨nonContractiveDirectionalMap x, mapsTo_nonContractiveDirectionalMap_Icc hx, hfx,
    ?_, nonContractiveDirectionalMap_dir_bound x⟩
  simp

/-- `Metric.nonContractiveDirectionalMap` is not `1`-Lipschitz on `ℝ` (its slope on `[1/2, 5/8]`
equals `2`). -/
theorem not_lipschitzWith_one_nonContractiveDirectionalMap :
    ¬ LipschitzWith 1 nonContractiveDirectionalMap := by
  intro hLip
  have h := hLip.dist_le_mul (5 / 8 : ℝ) (1 / 2 : ℝ)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    nonContractiveDirectionalMap_apply, nonContractiveDirectionalMap_apply] at h
  norm_num at h

/-- `Metric.nonContractiveDirectionalMap` is not `ContractingWith K` for any `K : ℝ≥0`. -/
theorem not_contractingWith_nonContractiveDirectionalMap (K : ℝ≥0) :
    ¬ ContractingWith K nonContractiveDirectionalMap := by
  intro hC
  exact not_lipschitzWith_one_nonContractiveDirectionalMap (hC.2.weaken hC.1.le)

/-- Nontrivial separating witness on `ℝ`: there exists a continuous map on the nontrivial Banach
space `ℝ` that is a Clarke directional contraction with constant `2 / 3`, has a fixed point, and
fails `ContractingWith K` for every `K : ℝ≥0`. -/
theorem exists_nontrivial_nonContractive_directional :
    Nontrivial ℝ ∧
    ∃ f : ℝ → ℝ, Continuous f ∧ IsDirectionalContraction (2 / 3) f ∧
      (∀ K : ℝ≥0, ¬ ContractingWith K f) ∧ ∃ x : ℝ, Function.IsFixedPt f x :=
  ⟨inferInstance, nonContractiveDirectionalMap, continuous_nonContractiveDirectionalMap,
    isDirectionalContraction_nonContractiveDirectionalMap,
    not_contractingWith_nonContractiveDirectionalMap, 0,
    isFixedPt_nonContractiveDirectionalMap_zero⟩

/-- Nontrivial compact-convex separating witness on `[0, 1] ⊂ ℝ`: `nonContractiveDirectionalMap`
preserves `[0, 1]`, is continuous and a Clarke directional contraction on `[0, 1]` with constant
`2 / 3`, attains a fixed point in `[0, 1]`, and fails `ContractingWith K` for every `K`. -/
theorem exists_nontrivial_Icc_nonContractive_directional :
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧ Convex ℝ (Set.Icc (0 : ℝ) 1) ∧
    IsClosed (Set.Icc (0 : ℝ) 1) ∧
    ∃ f : ℝ → ℝ, Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) ∧
      ContinuousOn f (Set.Icc 0 1) ∧
      IsDirectionalContractionOn (Set.Icc 0 1) (2 / 3) f ∧
      (∀ K : ℝ≥0, ¬ ContractingWith K f) ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, Function.IsFixedPt f x := by
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩,
      fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  refine ⟨hnt, convex_Icc 0 1, isClosed_Icc, nonContractiveDirectionalMap,
    mapsTo_nonContractiveDirectionalMap_Icc, continuous_nonContractiveDirectionalMap.continuousOn,
    isDirectionalContractionOn_nonContractiveDirectionalMap_Icc,
    not_contractingWith_nonContractiveDirectionalMap, 0, left_mem_Icc.mpr zero_le_one,
    isFixedPt_nonContractiveDirectionalMap_zero⟩

/-- Sharpness of `k < 1`: the continuous translation `x ↦ x + 1` on `ℝ` satisfies both the
normed and metric directional contraction inequalities with constant `k = 1`, yet admits no fixed
point. -/
theorem exists_normed_directional_one_no_fixedPt :
    Nontrivial ℝ ∧
    ∃ f : ℝ → ℝ, Continuous f ∧
      (∀ x : ℝ, ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
        ‖f (x + ε • (f x - x)) - f x‖ ≤ (1 : ℝ) * ‖ε • (f x - x)‖) ∧
      (∀ x : ℝ, f x ≠ x → ∃ y : ℝ, y ≠ x ∧
        dist x y + dist y (f x) = dist x (f x) ∧ dist (f x) (f y) ≤ (1 : ℝ) * dist x y) ∧
      (∀ x : ℝ, ¬ Function.IsFixedPt f x) := by
  refine ⟨inferInstance, fun x : ℝ ↦ x + 1, continuous_id.add continuous_const, ?_, ?_, ?_⟩
  · intro x
    refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
    simp
  · intro x _
    refine ⟨x + 1, by linarith, ?_, ?_⟩
    · simp
    · simp
  · intro x hx
    have : x + 1 = x := hx
    linarith

/-- Sharpness of completeness / closedness: on the nontrivial convex incomplete subset `(0, 1)`,
`x ↦ x / 2` is continuous, maps `(0, 1)` into `(0, 1)`, and satisfies both
`Metric.IsDirectionalContractionOn (Set.Ioo 0 1) (1 / 2)` and the convex directional inequality
with constant `1 / 2`, yet admits no fixed point in `(0, 1)`; consequently `(0, 1)` is neither
closed nor complete. -/
theorem exists_incomplete_Ioo_directionalContraction_no_fixedPt :
    Nontrivial (Set.Ioo (0 : ℝ) 1) ∧ (Set.Ioo (0 : ℝ) 1).Nonempty ∧
    Convex ℝ (Set.Ioo (0 : ℝ) 1) ∧ ¬ IsClosed (Set.Ioo (0 : ℝ) 1) ∧
    ¬ CompleteSpace (Set.Ioo (0 : ℝ) 1) ∧
    ∃ f : ℝ → ℝ, Set.MapsTo f (Set.Ioo 0 1) (Set.Ioo 0 1) ∧
      ContinuousOn f (Set.Ioo 0 1) ∧
      IsDirectionalContractionOn (Set.Ioo 0 1) (1 / 2) f ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
        dist (f ((1 - ε) • x + ε • f x)) (f x) ≤
          (1 / 2 : ℝ) * dist ((1 - ε) • x + ε • f x) x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, ¬ Function.IsFixedPt f x) := by
  let f : ℝ → ℝ := fun x ↦ x / 2
  have hnt : Nontrivial (Set.Ioo (0 : ℝ) 1) :=
    ⟨⟨1 / 3, by norm_num, by norm_num⟩, ⟨2 / 3, by norm_num, by norm_num⟩,
      fun h ↦ by norm_num [Subtype.ext_iff] at h⟩
  have hne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmaps : Set.MapsTo f (Set.Ioo 0 1) (Set.Ioo 0 1) := by
    intro x hx
    exact ⟨half_pos hx.1, show x / 2 < 1 by linarith [hx.2]⟩
  have hcont : ContinuousOn f (Set.Ioo 0 1) := (continuous_id.div_const 2).continuousOn
  have hdir_on : IsDirectionalContractionOn (Set.Ioo (0 : ℝ) 1) (1 / 2) f := by
    refine isDirectionalContractionOn_iff.mpr ⟨by norm_num, by norm_num, fun x hx hfx ↦ ?_⟩
    refine ⟨x / 2, hmaps hx, hfx, by simp [f], ?_⟩
    simp only [f, Real.dist_eq]
    rw [abs_of_pos (show 0 < x / 2 - x / 2 / 2 by linarith [hx.1]),
      abs_of_pos (show 0 < x - x / 2 by linarith [hx.1])]
    linarith
  have hconv_dir : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
      dist (f ((1 - ε) • x + ε • f x)) (f x) ≤
        (1 / 2 : ℝ) * dist ((1 - ε) • x + ε • f x) x := by
    intro x hx
    refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
    simp only [sub_self, zero_smul, one_smul, zero_add, f, Real.dist_eq]
    rw [abs_of_neg (show x / 2 / 2 - x / 2 < 0 by linarith [hx.1]),
      abs_of_neg (show x / 2 - x < 0 by linarith [hx.1])]
    linarith
  have hnofix : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ¬ Function.IsFixedPt f x := by
    intro x hx hfix
    have : x / 2 = x := hfix
    linarith [hx.1]
  have hnot_comp_set : ¬ IsComplete (Set.Ioo (0 : ℝ) 1) := by
    intro hcomp
    obtain ⟨x, hx, hfix⟩ := hdir_on.exists_isFixedPt_of_isComplete hcomp hne hmaps hcont
    exact hnofix x hx hfix
  have hnot_closed : ¬ IsClosed (Set.Ioo (0 : ℝ) 1) :=
    fun hcl ↦ hnot_comp_set hcl.isComplete
  have hnot_comp_space : ¬ CompleteSpace (Set.Ioo (0 : ℝ) 1) :=
    fun hcs ↦ hnot_comp_set (completeSpace_coe_iff_isComplete.mp hcs)
  exact ⟨hnt, hne, convex_Ioo 0 1, hnot_closed, hnot_comp_space, f, hmaps, hcont, hdir_on,
    hconv_dir, hnofix⟩

end Witnesses

end Metric
