module

public import PaperLib.Analysis.AnalyticOMinimality.LojasiewiczExponent
public import PaperLib.Geometry.RealAlgebraic.Subanalytic.DefinableBridge

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PowerValuation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Subanalytic Map Calculus, Metric Distance, and the Łojasiewicz Inequality

Develops the algebraic and continuous-domain map calculus for subanalytic functions on real normed
spaces, proves subanalyticity of inner-product norms and metric distance functions
`Metric.infDist · W` to nonempty subanalytic subsets in finite dimensions, and establishes the
Łojasiewicz comparison inequality and fractional-power distance error bounds on compact
subanalytic sets under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Also
constructs smooth non-subanalytic and unbounded real-analytic counterexamples demonstrating the
sharpness of both the subanalyticity and compactness hypotheses.

## Main declarations

* `PaperLib.Subanalytic.isSubanalyticOn_image_cle_iff`,
  `PaperLib.Subanalytic.isSubanalyticOn_comp_cle_iff`,
  `PaperLib.Subanalytic.isDefinable_restrictedAnalytic_image_iff_isSubanalytic_of_isBounded`,
  `PaperLib.Subanalytic.isDefinableFun_restrictedAnalytic_image_iff_isSubanalyticOn_of_isBounded`:
  continuous linear equivalence invariance and bounded $\mathbb{R}_{\mathrm{an}}$-definability
  transfer on finite-dimensional real normed spaces.
* `PaperLib.Subanalytic.IsSubanalyticOn.preimage_singleton`,
  `PaperLib.Subanalytic.IsSubanalyticOn.preimage_of_continuousOn`,
  `PaperLib.Subanalytic.IsSubanalyticOn.comp_of_continuousOn`,
  `PaperLib.Subanalytic.IsSubanalyticOn.neg`, `PaperLib.Subanalytic.IsSubanalyticOn.const_smul`,
  `PaperLib.Subanalytic.IsSubanalyticOn.smul_const`, `PaperLib.Subanalytic.isSubanalyticMap_abs`,
  `PaperLib.Subanalytic.isSubanalyticMap_posPart`, `PaperLib.Subanalytic.isSubanalyticMap_max`,
  `PaperLib.Subanalytic.isSubanalyticMap_min`, `PaperLib.Subanalytic.isSubanalyticOn_rpow_inv_nat`,
  and `*_of_isBounded_image` / `*_of_continuousOn` combinators (`add`, `sub`, `sum`, `mul`, `pow`,
  `abs`, `posPart`, `max`, `min`, `rpow_inv_nat`): subanalytic map calculus.
* `PaperLib.Subanalytic.isSubanalyticMap_norm`, `PaperLib.Subanalytic.isSubanalyticOn_norm`,
  `PaperLib.Subanalytic.IsSubanalyticOn.norm_of_isBounded_image`,
  `PaperLib.Subanalytic.IsSubanalyticOn.norm_of_continuousOn`,
  `PaperLib.Subanalytic.isSubanalyticMap_infDist`, `PaperLib.Subanalytic.isSubanalyticOn_infDist`:
  subanalyticity of inner-product norms and metric distance to nonempty subanalytic sets.
* `PaperLib.Subanalytic.exists_lojasiewicz_comparison`,
  `PaperLib.Subanalytic.exists_lojasiewicz_infDist_pow_le`,
  `PaperLib.Subanalytic.exists_lojasiewicz_infDist_le_rpow`:
  Łojasiewicz comparison inequality on compact subanalytic sets and metric distance error bounds.
* `PaperLib.Subanalytic.not_exists_lojasiewicz_comparison_cauchyFlatExp_Icc`,
  `PaperLib.Subanalytic.not_isSubanalyticOn_cauchyFlatExp_Icc`,
  `PaperLib.Subanalytic.not_isSubanalyticMap_cauchyFlatExp`,
  `PaperLib.Subanalytic.not_exists_lojasiewicz_comparison_unbounded_ratFun`:
  sharpness of subanalyticity and compactness hypotheses.

## References

* Louis Shuo Wang, *Introduction to Exact Penalization for Mathematical Programming with
  Equilibrium Constraints*, arXiv:2605.00387 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology TauCeti

namespace PaperLib

namespace Subanalytic

/-! ### 1. Continuous linear equivalence transfer and subanalytic map calculus -/

section CLEAndUnconditionalCalculus

variable {E E' F F' G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Continuous linear equivalences on the domain preserve and reflect `IsSubanalyticOn`. -/
theorem isSubanalyticOn_image_cle_iff (e : E ≃L[ℝ] E') {f : E → F} {s : Set E} :
    IsSubanalyticOn (f ∘ e.symm) (e '' s) ↔ IsSubanalyticOn f s := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hs : (e : E →L[ℝ] E') ⁻¹' (e '' s) = s := by ext x; simp
    have hcomp := h.comp_analyticOnNhd (e.toContinuousLinearMap.analyticOnNhd Set.univ)
    rw [hs] at hcomp
    exact hcomp.congr fun x _ ↦ by simp
  · have hs : (e.symm : E' →L[ℝ] E) ⁻¹' s = e '' s := (e.image_eq_preimage_symm s).symm
    have hcomp := h.comp_analyticOnNhd (e.symm.toContinuousLinearMap.analyticOnNhd Set.univ)
    rwa [hs] at hcomp

/-- Continuous linear equivalences on the codomain preserve and reflect `IsSubanalyticOn`. -/
theorem isSubanalyticOn_comp_cle_iff (e : F ≃L[ℝ] F') {f : E → F} {s : Set E} :
    IsSubanalyticOn (e ∘ f) s ↔ IsSubanalyticOn f s := by
  let Φ : (E × F) ≃L[ℝ] E × F' := (ContinuousLinearEquiv.refl ℝ E).prodCongr e
  have hgraph : Φ '' s.graphOn f = s.graphOn (e ∘ f) := by
    ext ⟨x, y'⟩
    constructor
    · rintro ⟨⟨x₀, y⟩, hmem, heq⟩
      rw [mem_graphOn] at hmem ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hmem.1, congrArg e hmem.2⟩
    · intro hmem
      rw [mem_graphOn] at hmem
      exact ⟨(x, f x), mem_graphOn.2 ⟨hmem.1, rfl⟩, Prod.ext rfl hmem.2⟩
  rw [isSubanalyticOn_def, isSubanalyticOn_def, ← hgraph,
    ContinuousLinearEquiv.isSubanalytic_image_iff Φ]

/-- Along any continuous linear equivalence `e : E ≃L[ℝ] (Fin n → ℝ)`, a bounded subset `s ⊆ E` is
subanalytic iff `e '' s` is definable in `Real.restrictedAnalyticOMinimalStructure`. -/
theorem isDefinable_restrictedAnalytic_image_iff_isSubanalytic_of_isBounded {n : ℕ}
    (e : E ≃L[ℝ] Fin n → ℝ) {s : Set E} (hb : Bornology.IsBounded s) :
    Real.restrictedAnalyticOMinimalStructure.IsDefinable (e '' s) ↔ IsSubanalytic s := by
  have hb' : Bornology.IsBounded (e '' s) :=
    e.toContinuousLinearMap.lipschitzWith.isBounded_image hb
  rw [isDefinable_restrictedAnalytic_iff_isSubanalytic_of_isBounded hb',
    ContinuousLinearEquiv.isSubanalytic_image_iff e]

/-- Along any continuous linear equivalence `e : E ≃L[ℝ] (Fin n → ℝ)`, a bounded scalar function
`f : E → ℝ` on a bounded domain `s ⊆ E` is subanalytic on `s` iff `f ∘ e.symm` is definable on
`e '' s` in `Real.restrictedAnalyticOMinimalStructure`. -/
theorem isDefinableFun_restrictedAnalytic_image_iff_isSubanalyticOn_of_isBounded {n : ℕ}
    (e : E ≃L[ℝ] Fin n → ℝ) {f : E → ℝ} {s : Set E}
    (hb : Bornology.IsBounded s) (hbf : Bornology.IsBounded (f '' s)) :
    Real.restrictedAnalyticOMinimalStructure.IsDefinableFun (e '' s) (f ∘ e.symm) ↔
      IsSubanalyticOn f s := by
  have hb' : Bornology.IsBounded (e '' s) :=
    e.toContinuousLinearMap.lipschitzWith.isBounded_image hb
  have hbf' : Bornology.IsBounded ((f ∘ e.symm) '' (e '' s)) := by
    refine hbf.subset ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by simp⟩
  rw [isDefinableFun_restrictedAnalytic_iff_isSubanalyticOn_of_isBounded hb' hbf',
    isSubanalyticOn_image_cle_iff]

/-- Every fiber `{x ∈ s | f x = y₀}` of a map subanalytic on `s` is subanalytic. -/
theorem IsSubanalyticOn.preimage_singleton {f : E → F} {s : Set E}
    (hf : IsSubanalyticOn f s) (y₀ : F) : IsSubanalytic {x ∈ s | f x = y₀} := by
  have heq : {x ∈ s | f x = y₀} = (fun x ↦ (x, y₀)) ⁻¹' s.graphOn f := by
    ext x; simp [mem_graphOn]
  exact heq ▸ hf.isSubanalytic_graphOn.preimage_prodMk_right y₀

/-- Pointwise negation preserves `IsSubanalyticOn` unconditionally. -/
theorem IsSubanalyticOn.neg {f : E → F} {s : Set E} (hf : IsSubanalyticOn f s) :
    IsSubanalyticOn (-f) s := by
  rw [isSubanalyticOn_def]
  refine ⟨hf.isSubanalytic_domain, ?_⟩
  let L : E × F →L[ℝ] E × F :=
    (ContinuousLinearMap.fst ℝ E F).prod (-(ContinuousLinearMap.snd ℝ E F))
  have hgraph : s.graphOn (-f) = L ⁻¹' s.graphOn f := by
    ext ⟨x, y⟩; simp [L, mem_graphOn, neg_eq_iff_eq_neg]
  exact hgraph ▸ ContinuousLinearMap.isSubanalytic_preimage L hf.isSubanalytic_graphOn

/-- Pointwise negation preserves `IsSubanalyticMap` unconditionally. -/
theorem IsSubanalyticMap.neg {f : E → F} (hf : IsSubanalyticMap f) : IsSubanalyticMap (-f) :=
  isSubanalyticOn_univ.1 (isSubanalyticOn_univ.2 hf).neg

/-- Pointwise negation preserves and reflects `IsSubanalyticOn`. -/
@[simp]
theorem isSubanalyticOn_neg_iff {f : E → F} {s : Set E} :
    IsSubanalyticOn (-f) s ↔ IsSubanalyticOn f s :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, IsSubanalyticOn.neg⟩

/-- Pointwise negation preserves and reflects `IsSubanalyticMap`. -/
@[simp]
theorem isSubanalyticMap_neg_iff {f : E → F} :
    IsSubanalyticMap (-f) ↔ IsSubanalyticMap f := by
  rw [← isSubanalyticOn_univ, ← isSubanalyticOn_univ, isSubanalyticOn_neg_iff]

/-- Nonzero scalar multiplication preserves `IsSubanalyticOn` unconditionally. -/
theorem IsSubanalyticOn.const_smul_of_ne_zero {f : E → F} {s : Set E}
    (hf : IsSubanalyticOn f s) {c : ℝ} (hc : c ≠ 0) : IsSubanalyticOn (c • f) s := by
  rw [isSubanalyticOn_def]
  refine ⟨hf.isSubanalytic_domain, ?_⟩
  let L : E × F →L[ℝ] E × F :=
    (ContinuousLinearMap.fst ℝ E F).prod (c⁻¹ • ContinuousLinearMap.snd ℝ E F)
  have hgraph : s.graphOn (c • f) = L ⁻¹' s.graphOn f := by
    ext ⟨x, y⟩
    simp only [L, mem_graphOn, Pi.smul_apply, mem_preimage, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', smul_apply, ContinuousLinearMap.coe_snd']
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ by rw [← h, inv_smul_smul₀ hc], fun h ↦ by rw [h, smul_inv_smul₀ hc]⟩
  exact hgraph ▸ ContinuousLinearMap.isSubanalytic_preimage L hf.isSubanalytic_graphOn

/-- Scalar multiplication by any real constant preserves `IsSubanalyticOn` into a
finite-dimensional target space. -/
theorem IsSubanalyticOn.const_smul [FiniteDimensional ℝ F] {f : E → F} {s : Set E}
    (hf : IsSubanalyticOn f s) (c : ℝ) : IsSubanalyticOn (c • f) s := by
  by_cases hc : c = 0
  · subst hc
    exact (IsSubanalyticOn.const hf.isSubanalytic_domain (0 : F)).congr fun _ _ ↦ by simp
  · exact hf.const_smul_of_ne_zero hc

/-- Scalar multiplication by any real constant preserves `IsSubanalyticMap` into a
finite-dimensional target space. -/
theorem IsSubanalyticMap.const_smul [FiniteDimensional ℝ F] {f : E → F}
    (hf : IsSubanalyticMap f) (c : ℝ) : IsSubanalyticMap (c • f) :=
  isSubanalyticOn_univ.1 ((isSubanalyticOn_univ.2 hf).const_smul c)

/-- Scaling a fixed vector `v : F` in a finite-dimensional space by a subanalytic scalar function
`f : E → ℝ` on `s` produces a map subanalytic on `s`. -/
theorem IsSubanalyticOn.smul_const [FiniteDimensional ℝ F] {f : E → ℝ} {s : Set E}
    (hf : IsSubanalyticOn f s) (v : F) : IsSubanalyticOn (fun x ↦ f x • v) s := by
  by_cases hv : v = 0
  · subst hv
    exact (IsSubanalyticOn.const hf.isSubanalytic_domain (0 : F)).congr fun _ _ ↦ by simp
  · let e : F ≃L[ℝ] Fin (Module.finrank ℝ F) → ℝ :=
      (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
    have hev : e v ≠ 0 := by simpa using hv
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hev
    let φ : F →L[ℝ] ℝ :=
      (e v i)⁻¹ • ((ContinuousLinearMap.proj i).comp
        (e : F →L[ℝ] Fin (Module.finrank ℝ F) → ℝ))
    have hφv : φ v = 1 := by simp [φ, inv_mul_cancel₀ hi]
    rw [isSubanalyticOn_def]
    refine ⟨hf.isSubanalytic_domain, ?_⟩
    let L₁ : E × F →L[ℝ] E × ℝ :=
      (ContinuousLinearMap.fst ℝ E F).prod (φ.comp (ContinuousLinearMap.snd ℝ E F))
    let L₂ : E × F →L[ℝ] F :=
      ContinuousLinearMap.snd ℝ E F -
        (φ.comp (ContinuousLinearMap.snd ℝ E F)).smulRight v
    have hgraph : s.graphOn (fun x ↦ f x • v) =
        L₁ ⁻¹' s.graphOn f ∩ L₂ ⁻¹' {(0 : F)} := by
      ext ⟨x, y⟩
      simp only [L₁, L₂, mem_graphOn, mem_inter_iff, mem_preimage, mem_singleton_iff,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        sub_apply, ContinuousLinearMap.smulRight_apply, sub_eq_zero]
      constructor
      · rintro ⟨hxs, rfl⟩
        simp [hxs, map_smul, hφv]
      · rintro ⟨⟨hxs, hfx⟩, hy⟩
        exact ⟨hxs, by rw [hfx, ← hy]⟩
    exact hgraph ▸ (ContinuousLinearMap.isSubanalytic_preimage L₁ hf.isSubanalytic_graphOn).inter
      (ContinuousLinearMap.isSubanalytic_preimage L₂ (isSubanalytic_singleton (0 : F)))

/-- Scaling a fixed vector `v : F` in a finite-dimensional space by a global subanalytic scalar
function `f : E → ℝ` produces a global subanalytic map. -/
theorem IsSubanalyticMap.smul_const [FiniteDimensional ℝ F] {f : E → ℝ}
    (hf : IsSubanalyticMap f) (v : F) : IsSubanalyticMap (fun x ↦ f x • v) :=
  isSubanalyticOn_univ.1 ((isSubanalyticOn_univ.2 hf).smul_const v)

end CLEAndUnconditionalCalculus

section ElementaryAndCalculus

private lemma isBounded_image_prodMk {E F G : Type*} [Bornology F] [Bornology G]
    {f : E → F} {g : E → G} {s : Set E}
    (hbf : Bornology.IsBounded (f '' s)) (hbg : Bornology.IsBounded (g '' s)) :
    Bornology.IsBounded ((fun x ↦ (f x, g x)) '' s) := by
  refine (hbf.prod hbg).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩

private lemma exists_nhds_isBounded_image_of_isClosed_continuousOn {E F : Type*}
    [TopologicalSpace E] [SeminormedAddCommGroup F]
    {s : Set E} (hs : IsClosed s) {f : E → F} (hfc : ContinuousOn f s) (x₀ : E) :
    ∃ V ∈ 𝓝 x₀, Bornology.IsBounded (f '' (s ∩ V)) := by
  by_cases hx₀ : x₀ ∈ s
  · have hmem : f ⁻¹' Metric.ball (f x₀) 1 ∈ 𝓝[s] x₀ :=
      (hfc x₀ hx₀).preimage_mem_nhdsWithin (Metric.ball_mem_nhds (f x₀) one_pos)
    obtain ⟨V, hV_nhds, hV_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hmem
    refine ⟨V, hV_nhds, (Metric.isBounded_ball (x := f x₀) (r := 1)).subset ?_⟩
    rintro _ ⟨x, ⟨hxs, hxV⟩, rfl⟩
    exact hV_sub ⟨hxV, hxs⟩
  · refine ⟨sᶜ, hs.isOpen_compl.mem_nhds hx₀, Bornology.isBounded_empty.subset ?_⟩
    rintro _ ⟨x, ⟨hxs, hxsc⟩, rfl⟩
    exact (hxsc hxs).elim

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Absolute value `abs : ℝ → ℝ` is a global subanalytic map. -/
theorem isSubanalyticMap_abs : IsSubanalyticMap (abs : ℝ → ℝ) :=
  IsSubanalyticMap.of_isSemianalyticMap isSemianalyticMap_abs

/-- Pointwise maximum `(u, v) ↦ max u v` on `ℝ × ℝ` is a global subanalytic map. -/
theorem isSubanalyticMap_max : IsSubanalyticMap (fun p : ℝ × ℝ ↦ max p.1 p.2) :=
  IsSubanalyticMap.of_isSemianalyticMap isSemianalyticMap_max

/-- Pointwise minimum `(u, v) ↦ min u v` on `ℝ × ℝ` is a global subanalytic map. -/
theorem isSubanalyticMap_min : IsSubanalyticMap (fun p : ℝ × ℝ ↦ min p.1 p.2) :=
  IsSubanalyticMap.of_isSemianalyticMap isSemianalyticMap_min

/-- Positive part `t ↦ max t 0` on `ℝ` is a global subanalytic map. -/
theorem isSubanalyticMap_posPart : IsSubanalyticMap (fun t : ℝ ↦ max t 0) :=
  isSubanalyticMap_max.comp_analyticOnNhd (analyticOnNhd_id.prod analyticOnNhd_const)

/-- For every nonzero natural number `N`, the root `t ↦ t ^ (1 / (N : ℝ))` is subanalytic on
`Set.Ici (0 : ℝ)`. -/
theorem isSubanalyticOn_rpow_inv_nat {N : ℕ} (hN : N ≠ 0) :
    IsSubanalyticOn (fun t : ℝ ↦ t ^ (1 / (N : ℝ))) (Ici 0) := by
  rw [isSubanalyticOn_def]
  refine ⟨isSubanalytic_Ici, ?_⟩
  have hN_cast : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hg₁ : AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ -p.1) Set.univ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd Set.univ).neg
  have hg₂ : AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ -p.2) Set.univ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd Set.univ).neg
  have hg₃ : AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ p.2 ^ N - p.1) Set.univ :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd Set.univ).pow N).sub
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd Set.univ)
  have hgraph : (Ici (0 : ℝ)).graphOn (fun t : ℝ ↦ t ^ (1 / (N : ℝ))) =
      {p : ℝ × ℝ | 0 < -p.1}ᶜ ∩ {p : ℝ × ℝ | 0 < -p.2}ᶜ ∩
        {p : ℝ × ℝ | p.2 ^ N - p.1 = 0} := by
    ext ⟨t, u⟩
    simp only [mem_graphOn, mem_Ici, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, neg_pos, not_lt,
      sub_eq_zero]
    constructor
    · rintro ⟨ht, rfl⟩
      refine ⟨⟨ht, Real.rpow_nonneg ht _⟩, ?_⟩
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht, one_div_mul_cancel hN_cast, Real.rpow_one]
    · rintro ⟨⟨ht, hu⟩, hpow⟩
      refine ⟨ht, ?_⟩
      rw [← hpow, ← Real.rpow_natCast u N, ← Real.rpow_mul hu, mul_one_div_cancel hN_cast,
        Real.rpow_one]
  rw [hgraph]
  exact IsSubanalytic.of_isSemianalytic
    ((hg₁.isSemianalytic_setOf_pos.compl.inter hg₂.isSemianalytic_setOf_pos.compl).inter
      hg₃.isSemianalytic_setOf_eq_zero)

/-- Addition of two bounded-image subanalytic maps into a finite-dimensional space is subanalytic
on `s`. -/
theorem IsSubanalyticOn.add_of_isBounded_image [FiniteDimensional ℝ F] {f g : E → F} {s : Set E}
    (hf : IsSubanalyticOn f s) (hg : IsSubanalyticOn g s)
    (hbf : Bornology.IsBounded (f '' s)) (hbg : Bornology.IsBounded (g '' s)) :
    IsSubanalyticOn (fun x ↦ f x + g x) s := by
  let L : F × F →L[ℝ] F := ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F
  exact ((hf.prodMk hg).comp_of_isBounded_image
    (ContinuousLinearMap.isSubanalyticOn L isSubanalytic_univ)
    (mapsTo_univ _ _) (isBounded_image_prodMk hbf hbg)).congr fun _ _ ↦ rfl

/-- Subtraction of two bounded-image subanalytic maps into a finite-dimensional space is
subanalytic on `s`. -/
theorem IsSubanalyticOn.sub_of_isBounded_image [FiniteDimensional ℝ F] {f g : E → F} {s : Set E}
    (hf : IsSubanalyticOn f s) (hg : IsSubanalyticOn g s)
    (hbf : Bornology.IsBounded (f '' s)) (hbg : Bornology.IsBounded (g '' s)) :
    IsSubanalyticOn (fun x ↦ f x - g x) s := by
  let L : F × F →L[ℝ] F := ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F
  exact ((hf.prodMk hg).comp_of_isBounded_image
    (ContinuousLinearMap.isSubanalyticOn L isSubanalytic_univ)
    (mapsTo_univ _ _) (isBounded_image_prodMk hbf hbg)).congr fun _ _ ↦ rfl

/-- Finite sums of bounded-image subanalytic maps into a finite-dimensional space are subanalytic
on `s`. -/
theorem IsSubanalyticOn.sum_of_isBounded_image [FiniteDimensional ℝ F] {ι : Type*} (I : Finset ι)
    {f : ι → E → F} {s : Set E} (hs : IsSubanalytic s)
    (hf : ∀ i ∈ I, IsSubanalyticOn (f i) s)
    (hb : ∀ i ∈ I, Bornology.IsBounded (f i '' s)) :
    IsSubanalyticOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  have hmain : ∀ J : Finset ι, (∀ i ∈ J, IsSubanalyticOn (f i) s) →
      (∀ i ∈ J, Bornology.IsBounded (f i '' s)) →
      IsSubanalyticOn (fun x ↦ ∑ i ∈ J, f i x) s ∧
        Bornology.IsBounded ((fun x ↦ ∑ i ∈ J, f i x) '' s) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _ _
      refine ⟨by simpa using IsSubanalyticOn.const hs (0 : F), ?_⟩
      refine (Bornology.isBounded_singleton (x := (0 : F))).subset ?_
      rintro _ ⟨x, _, rfl⟩
      simp
    | insert a J ha ih =>
      intro hfJ hbJ
      obtain ⟨hsubJ, hbddJ⟩ := ih (fun i hi ↦ hfJ i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hbJ i (Finset.mem_insert_of_mem hi))
      have hfa := hfJ a (Finset.mem_insert_self a J)
      have hba := hbJ a (Finset.mem_insert_self a J)
      have hsum_sub : IsSubanalyticOn (fun x ↦ ∑ i ∈ insert a J, f i x) s :=
        (hfa.add_of_isBounded_image hsubJ hba hbddJ).congr
          fun x _ ↦ by simp [Finset.sum_insert ha]
      have hsum_bdd : Bornology.IsBounded ((fun x ↦ ∑ i ∈ insert a J, f i x) '' s) := by
        let Ladd : F × F →L[ℝ] F := ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F
        refine (Ladd.lipschitzWith.isBounded_image (hba.prod hbddJ)).subset ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨(f a x, ∑ i ∈ J, f i x), ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩, by
          simp [Ladd, Finset.sum_insert ha]⟩
      exact ⟨hsum_sub, hsum_bdd⟩
  exact (hmain I hf hb).1

/-- Multiplication of two bounded-image subanalytic scalar functions is subanalytic on `s`. -/
theorem IsSubanalyticOn.mul_of_isBounded_image {f g : E → ℝ} {s : Set E}
    (hf : IsSubanalyticOn f s) (hg : IsSubanalyticOn g s)
    (hbf : Bornology.IsBounded (f '' s)) (hbg : Bornology.IsBounded (g '' s)) :
    IsSubanalyticOn (fun x ↦ f x * g x) s := by
  have hmul : IsSubanalyticOn (fun p : ℝ × ℝ ↦ p.1 * p.2) Set.univ :=
    (AnalyticOnNhd.isSubanalyticMap
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd Set.univ).mul
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd Set.univ))).isSubanalyticOn
      isSubanalytic_univ
  exact ((hf.prodMk hg).comp_of_isBounded_image hmul (mapsTo_univ _ _)
    (isBounded_image_prodMk hbf hbg)).congr fun _ _ ↦ rfl

/-- Natural-number powers of a bounded-image subanalytic scalar function are subanalytic on
`s`. -/
theorem IsSubanalyticOn.pow_of_isBounded_image {f : E → ℝ} {s : Set E}
    (hf : IsSubanalyticOn f s) (hbf : Bornology.IsBounded (f '' s)) (n : ℕ) :
    IsSubanalyticOn (fun x ↦ f x ^ n) s := by
  have hpow : IsSubanalyticOn (fun t : ℝ ↦ t ^ n) Set.univ :=
    (AnalyticOnNhd.isSubanalyticMap (analyticOnNhd_id.pow n)).isSubanalyticOn isSubanalytic_univ
  exact (hf.comp_of_isBounded_image hpow (mapsTo_univ _ _) hbf).congr fun _ _ ↦ rfl

/-- Absolute value of a bounded-image subanalytic scalar function is subanalytic on `s`. -/
theorem IsSubanalyticOn.abs_of_isBounded_image {f : E → ℝ} {s : Set E}
    (hf : IsSubanalyticOn f s) (hbf : Bornology.IsBounded (f '' s)) :
    IsSubanalyticOn (fun x ↦ |f x|) s :=
  (hf.comp_of_isBounded_image (isSubanalyticMap_abs.isSubanalyticOn isSubanalytic_univ)
    (mapsTo_univ _ _) hbf).congr fun _ _ ↦ rfl

/-- Positive part of a bounded-image subanalytic scalar function is subanalytic on `s`. -/
theorem IsSubanalyticOn.posPart_of_isBounded_image {f : E → ℝ} {s : Set E}
    (hf : IsSubanalyticOn f s) (hbf : Bornology.IsBounded (f '' s)) :
    IsSubanalyticOn (fun x ↦ max (f x) 0) s :=
  (hf.comp_of_isBounded_image (isSubanalyticMap_posPart.isSubanalyticOn isSubanalytic_univ)
    (mapsTo_univ _ _) hbf).congr fun _ _ ↦ rfl

/-- Pointwise maximum of two bounded-image subanalytic scalar functions is subanalytic on `s`. -/
theorem IsSubanalyticOn.max_of_isBounded_image {f g : E → ℝ} {s : Set E}
    (hf : IsSubanalyticOn f s) (hg : IsSubanalyticOn g s)
    (hbf : Bornology.IsBounded (f '' s)) (hbg : Bornology.IsBounded (g '' s)) :
    IsSubanalyticOn (fun x ↦ max (f x) (g x)) s :=
  ((hf.prodMk hg).comp_of_isBounded_image
    (isSubanalyticMap_max.isSubanalyticOn isSubanalytic_univ)
    (mapsTo_univ _ _) (isBounded_image_prodMk hbf hbg)).congr fun _ _ ↦ rfl

/-- Pointwise minimum of two bounded-image subanalytic scalar functions is subanalytic on `s`. -/
theorem IsSubanalyticOn.min_of_isBounded_image {f g : E → ℝ} {s : Set E}
    (hf : IsSubanalyticOn f s) (hg : IsSubanalyticOn g s)
    (hbf : Bornology.IsBounded (f '' s)) (hbg : Bornology.IsBounded (g '' s)) :
    IsSubanalyticOn (fun x ↦ min (f x) (g x)) s :=
  ((hf.prodMk hg).comp_of_isBounded_image
    (isSubanalyticMap_min.isSubanalyticOn isSubanalytic_univ)
    (mapsTo_univ _ _) (isBounded_image_prodMk hbf hbg)).congr fun _ _ ↦ rfl

/-- For `N ≠ 0`, raising a nonnegative bounded-image subanalytic scalar function on `s` to the
exponent `1 / (N : ℝ)` preserves `IsSubanalyticOn`. -/
theorem IsSubanalyticOn.rpow_inv_nat_of_isBounded_image {f : E → ℝ} {s : Set E}
    (hf : IsSubanalyticOn f s) (hbf : Bornology.IsBounded (f '' s))
    (hnn : ∀ x ∈ s, 0 ≤ f x) {N : ℕ} (hN : N ≠ 0) :
    IsSubanalyticOn (fun x ↦ f x ^ (1 / (N : ℝ))) s :=
  (hf.comp_of_isBounded_image (isSubanalyticOn_rpow_inv_nat hN)
    (fun x hx ↦ hnn x hx) hbf).congr fun _ _ ↦ rfl

/-- If `F` is finite-dimensional, `s ⊆ E` is closed, `f : E → F` is continuous and subanalytic on
`s`, and `t ⊆ F` is subanalytic, then `s ∩ f ⁻¹' t` is subanalytic in `E`. -/
theorem IsSubanalyticOn.preimage_of_continuousOn [FiniteDimensional ℝ F]
    {f : E → F} {s : Set E} {t : Set F} (hs : IsClosed s)
    (hf : IsSubanalyticOn f s) (hfc : ContinuousOn f s) (ht : IsSubanalytic t) :
    IsSubanalytic (s ∩ f ⁻¹' t) := by
  let Γ : Set (E × F) := s.graphOn f ∩ (Set.univ ×ˢ t)
  have hfst : s ∩ f ⁻¹' t = Prod.fst '' Γ := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      exact ⟨(x, f x), ⟨mem_graphOn.2 ⟨hx, rfl⟩, mem_univ _, hfx⟩, rfl⟩
    · rintro ⟨⟨x', y⟩, ⟨hmem, _, hy⟩, rfl⟩
      rw [mem_graphOn] at hmem
      exact ⟨hmem.1, by simpa [hmem.2] using hy⟩
  rw [hfst]
  refine (hf.isSubanalytic_graphOn.inter (isSubanalytic_univ.prod ht)).fst_image_of_locallyBounded
    fun x₀ ↦ ?_
  obtain ⟨V, hV, hbV⟩ := exists_nhds_isBounded_image_of_isClosed_continuousOn hs hfc x₀
  refine ⟨V, hV, hbV.subset ?_⟩
  rintro y ⟨⟨x, _⟩, ⟨⟨hmem, _⟩, hxV, _⟩, rfl⟩
  rw [mem_graphOn] at hmem
  exact ⟨x, ⟨hmem.1, hxV⟩, hmem.2⟩

/-- If `F` is finite-dimensional, `s ⊆ E` is closed, `f : E → F` is continuous and subanalytic on
`s` mapping `s` into `t`, and `g : F → G` is subanalytic on `t`, then `g ∘ f` is subanalytic on
`s`. -/
theorem IsSubanalyticOn.comp_of_continuousOn [FiniteDimensional ℝ F]
    {f : E → F} {g : F → G} {s : Set E} {t : Set F} (hs : IsClosed s)
    (hf : IsSubanalyticOn f s) (hfc : ContinuousOn f s)
    (hg : IsSubanalyticOn g t) (hst : MapsTo f s t) :
    IsSubanalyticOn (g ∘ f) s := by
  rw [isSubanalyticOn_def]
  refine ⟨hf.isSubanalytic_domain, ?_⟩
  let L₁ : (E × G) × F →L[ℝ] E × F :=
    ((ContinuousLinearMap.fst ℝ E G).comp (ContinuousLinearMap.fst ℝ (E × G) F)).prod
      (ContinuousLinearMap.snd ℝ (E × G) F)
  let L₂ : (E × G) × F →L[ℝ] F × G :=
    (ContinuousLinearMap.snd ℝ (E × G) F).prod
      ((ContinuousLinearMap.snd ℝ E G).comp (ContinuousLinearMap.fst ℝ (E × G) F))
  let Γ : Set ((E × G) × F) := L₁ ⁻¹' s.graphOn f ∩ L₂ ⁻¹' t.graphOn g
  have hfst : s.graphOn (g ∘ f) = Prod.fst '' Γ := by
    ext ⟨x, z⟩
    simp only [Γ, L₁, L₂, mem_graphOn, mem_image, mem_inter_iff, mem_preimage,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply]
    constructor
    · rintro ⟨hx, hgfx⟩
      exact ⟨((x, z), f x), ⟨⟨hx, rfl⟩, ⟨hst hx, hgfx⟩⟩, rfl⟩
    · rintro ⟨⟨⟨x', z'⟩, y⟩, ⟨⟨hx, hfx⟩, ⟨_, hgy⟩⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hx, hfx.symm ▸ hgy⟩
  rw [hfst]
  refine ((ContinuousLinearMap.isSubanalytic_preimage L₁ hf.isSubanalytic_graphOn).inter
    (ContinuousLinearMap.isSubanalytic_preimage L₂
      hg.isSubanalytic_graphOn)).fst_image_of_locallyBounded fun ⟨x₀, z₀⟩ ↦ ?_
  obtain ⟨V, hV, hbV⟩ := exists_nhds_isBounded_image_of_isClosed_continuousOn hs hfc x₀
  refine ⟨V ×ˢ Set.univ, prod_mem_nhds hV univ_mem, hbV.subset ?_⟩
  rintro y ⟨⟨⟨x, _⟩, _⟩, ⟨⟨hmem, _⟩, ⟨hxV, _⟩, _⟩, rfl⟩
  simp only [L₁, mem_preimage, mem_graphOn, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at hmem
  exact ⟨x, ⟨hmem.1, hxV⟩, hmem.2⟩

/-- Addition of two continuous subanalytic maps on a closed domain `s` into a finite-dimensional
space is subanalytic on `s`. -/
theorem IsSubanalyticOn.add_of_continuousOn [FiniteDimensional ℝ F] {f g : E → F} {s : Set E}
    (hs : IsClosed s) (hf : IsSubanalyticOn f s) (hg : IsSubanalyticOn g s)
    (hfc : ContinuousOn f s) (hgc : ContinuousOn g s) :
    IsSubanalyticOn (fun x ↦ f x + g x) s := by
  let L : F × F →L[ℝ] F := ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F
  exact ((hf.prodMk hg).comp_of_continuousOn hs (hfc.prodMk hgc)
    (ContinuousLinearMap.isSubanalyticOn L isSubanalytic_univ)
    (mapsTo_univ _ _)).congr fun _ _ ↦ rfl

/-- Subtraction of two continuous subanalytic maps on a closed domain `s` into a
finite-dimensional space is subanalytic on `s`. -/
theorem IsSubanalyticOn.sub_of_continuousOn [FiniteDimensional ℝ F] {f g : E → F} {s : Set E}
    (hs : IsClosed s) (hf : IsSubanalyticOn f s) (hg : IsSubanalyticOn g s)
    (hfc : ContinuousOn f s) (hgc : ContinuousOn g s) :
    IsSubanalyticOn (fun x ↦ f x - g x) s := by
  let L : F × F →L[ℝ] F := ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F
  exact ((hf.prodMk hg).comp_of_continuousOn hs (hfc.prodMk hgc)
    (ContinuousLinearMap.isSubanalyticOn L isSubanalytic_univ)
    (mapsTo_univ _ _)).congr fun _ _ ↦ rfl

/-- Finite sums of continuous subanalytic maps on a closed domain `s` into a finite-dimensional
space are subanalytic on `s`. -/
theorem IsSubanalyticOn.sum_of_continuousOn [FiniteDimensional ℝ F] {ι : Type*} (I : Finset ι)
    {f : ι → E → F} {s : Set E} (hs_closed : IsClosed s) (hs_sub : IsSubanalytic s)
    (hf : ∀ i ∈ I, IsSubanalyticOn (f i) s) (hfc : ∀ i ∈ I, ContinuousOn (f i) s) :
    IsSubanalyticOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  have hmain : ∀ J : Finset ι, (∀ i ∈ J, IsSubanalyticOn (f i) s) →
      (∀ i ∈ J, ContinuousOn (f i) s) →
      IsSubanalyticOn (fun x ↦ ∑ i ∈ J, f i x) s ∧
        ContinuousOn (fun x ↦ ∑ i ∈ J, f i x) s := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _ _
      exact ⟨by simpa using IsSubanalyticOn.const hs_sub (0 : F),
        by simpa using continuousOn_const⟩
    | insert a J ha ih =>
      intro hfJ hfcJ
      obtain ⟨hsubJ, hcontJ⟩ := ih (fun i hi ↦ hfJ i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfcJ i (Finset.mem_insert_of_mem hi))
      have hfa := hfJ a (Finset.mem_insert_self a J)
      have hfca := hfcJ a (Finset.mem_insert_self a J)
      refine ⟨(hfa.add_of_continuousOn hs_closed hsubJ hfca hcontJ).congr
        fun x _ ↦ by simp [Finset.sum_insert ha], ?_⟩
      exact (hfca.add hcontJ).congr fun x _ ↦ by simp [Finset.sum_insert ha]
  exact (hmain I hf hfc).1

/-- Multiplication of two continuous subanalytic scalar functions on a closed domain `s` is
subanalytic on `s`. -/
theorem IsSubanalyticOn.mul_of_continuousOn {f g : E → ℝ} {s : Set E} (hs : IsClosed s)
    (hf : IsSubanalyticOn f s) (hg : IsSubanalyticOn g s)
    (hfc : ContinuousOn f s) (hgc : ContinuousOn g s) :
    IsSubanalyticOn (fun x ↦ f x * g x) s := by
  have hmul : IsSubanalyticOn (fun p : ℝ × ℝ ↦ p.1 * p.2) Set.univ :=
    (AnalyticOnNhd.isSubanalyticMap
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd Set.univ).mul
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd Set.univ))).isSubanalyticOn
      isSubanalytic_univ
  exact ((hf.prodMk hg).comp_of_continuousOn hs (hfc.prodMk hgc) hmul (mapsTo_univ _ _)).congr
    fun _ _ ↦ rfl

/-- Natural-number powers of a continuous subanalytic scalar function on a closed domain `s` are
subanalytic on `s`. -/
theorem IsSubanalyticOn.pow_of_continuousOn {f : E → ℝ} {s : Set E} (hs : IsClosed s)
    (hf : IsSubanalyticOn f s) (hfc : ContinuousOn f s) (n : ℕ) :
    IsSubanalyticOn (fun x ↦ f x ^ n) s := by
  have hpow : IsSubanalyticOn (fun t : ℝ ↦ t ^ n) Set.univ :=
    (AnalyticOnNhd.isSubanalyticMap (analyticOnNhd_id.pow n)).isSubanalyticOn isSubanalytic_univ
  exact (hf.comp_of_continuousOn hs hfc hpow (mapsTo_univ _ _)).congr fun _ _ ↦ rfl

/-- Absolute value of a continuous subanalytic scalar function on a closed domain `s` is
subanalytic on `s`. -/
theorem IsSubanalyticOn.abs_of_continuousOn {f : E → ℝ} {s : Set E} (hs : IsClosed s)
    (hf : IsSubanalyticOn f s) (hfc : ContinuousOn f s) :
    IsSubanalyticOn (fun x ↦ |f x|) s :=
  (hf.comp_of_continuousOn hs hfc (isSubanalyticMap_abs.isSubanalyticOn isSubanalytic_univ)
    (mapsTo_univ _ _)).congr fun _ _ ↦ rfl

/-- Positive part of a continuous subanalytic scalar function on a closed domain `s` is
subanalytic on `s`. -/
theorem IsSubanalyticOn.posPart_of_continuousOn {f : E → ℝ} {s : Set E} (hs : IsClosed s)
    (hf : IsSubanalyticOn f s) (hfc : ContinuousOn f s) :
    IsSubanalyticOn (fun x ↦ max (f x) 0) s :=
  (hf.comp_of_continuousOn hs hfc (isSubanalyticMap_posPart.isSubanalyticOn isSubanalytic_univ)
    (mapsTo_univ _ _)).congr fun _ _ ↦ rfl

/-- Pointwise maximum of two continuous subanalytic scalar functions on a closed domain `s` is
subanalytic on `s`. -/
theorem IsSubanalyticOn.max_of_continuousOn {f g : E → ℝ} {s : Set E} (hs : IsClosed s)
    (hf : IsSubanalyticOn f s) (hg : IsSubanalyticOn g s)
    (hfc : ContinuousOn f s) (hgc : ContinuousOn g s) :
    IsSubanalyticOn (fun x ↦ max (f x) (g x)) s :=
  ((hf.prodMk hg).comp_of_continuousOn hs (hfc.prodMk hgc)
    (isSubanalyticMap_max.isSubanalyticOn isSubanalytic_univ) (mapsTo_univ _ _)).congr
    fun _ _ ↦ rfl

/-- Pointwise minimum of two continuous subanalytic scalar functions on a closed domain `s` is
subanalytic on `s`. -/
theorem IsSubanalyticOn.min_of_continuousOn {f g : E → ℝ} {s : Set E} (hs : IsClosed s)
    (hf : IsSubanalyticOn f s) (hg : IsSubanalyticOn g s)
    (hfc : ContinuousOn f s) (hgc : ContinuousOn g s) :
    IsSubanalyticOn (fun x ↦ min (f x) (g x)) s :=
  ((hf.prodMk hg).comp_of_continuousOn hs (hfc.prodMk hgc)
    (isSubanalyticMap_min.isSubanalyticOn isSubanalytic_univ) (mapsTo_univ _ _)).congr
    fun _ _ ↦ rfl

/-- For `N ≠ 0`, raising a nonnegative continuous subanalytic scalar function on a closed domain
`s` to the exponent `1 / (N : ℝ)` preserves `IsSubanalyticOn`. -/
theorem IsSubanalyticOn.rpow_inv_nat_of_continuousOn {f : E → ℝ} {s : Set E} (hs : IsClosed s)
    (hf : IsSubanalyticOn f s) (hfc : ContinuousOn f s)
    (hnn : ∀ x ∈ s, 0 ≤ f x) {N : ℕ} (hN : N ≠ 0) :
    IsSubanalyticOn (fun x ↦ f x ^ (1 / (N : ℝ))) s :=
  (hf.comp_of_continuousOn hs hfc (isSubanalyticOn_rpow_inv_nat hN)
    fun x hx ↦ hnn x hx).congr fun _ _ ↦ rfl

end ElementaryAndCalculus

/-! ### 2. Subanalyticity of inner-product norms and metric distance -/

section NormAndDistance

/-- In any real inner product space `F`, the norm `y ↦ ‖y‖` is a global subanalytic map. -/
theorem isSubanalyticMap_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    IsSubanalyticMap (fun y : F ↦ ‖y‖) := by
  have hg₁ : AnalyticOnNhd ℝ (fun p : F × ℝ ↦ -p.2) Set.univ :=
    ((ContinuousLinearMap.snd ℝ F ℝ).analyticOnNhd Set.univ).neg
  have hinner : AnalyticOnNhd ℝ (fun p : F × ℝ ↦ inner ℝ p.1 p.1) Set.univ := fun p _ ↦
    AnalyticAt.comp₂ (h := fun q : F × F ↦ inner ℝ q.1 q.2)
      ((innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).analyticAt_bilinear (p.1, p.1))
      analyticAt_fst analyticAt_fst
  have hg₂ : AnalyticOnNhd ℝ (fun p : F × ℝ ↦ p.2 ^ 2 - inner ℝ p.1 p.1) Set.univ :=
    (((ContinuousLinearMap.snd ℝ F ℝ).analyticOnNhd Set.univ).pow 2).sub hinner
  have hgraph : Set.univ.graphOn (fun y : F ↦ ‖y‖) =
      {p : F × ℝ | 0 < -p.2}ᶜ ∩ {p : F × ℝ | p.2 ^ 2 - inner ℝ p.1 p.1 = 0} := by
    ext ⟨y, t⟩
    simp only [mem_graphOn, mem_univ, true_and, mem_inter_iff, mem_compl_iff, mem_ofPred_eq,
      neg_pos, not_lt, sub_eq_zero, real_inner_self_eq_norm_sq]
    constructor
    · rintro rfl
      exact ⟨norm_nonneg y, rfl⟩
    · rintro ⟨ht, hsq⟩
      exact ((sq_eq_sq₀ ht (norm_nonneg y)).1 hsq).symm
  rw [isSubanalyticMap_def, hgraph]
  exact IsSubanalytic.of_isSemianalytic
    (hg₁.isSemianalytic_setOf_pos.compl.inter hg₂.isSemianalytic_setOf_eq_zero)

/-- In any real inner product space `F`, the norm `y ↦ ‖y‖` is subanalytic on every subanalytic
subset `s ⊆ F`. -/
theorem isSubanalyticOn_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {s : Set F} (hs : IsSubanalytic s) : IsSubanalyticOn (fun y : F ↦ ‖y‖) s :=
  isSubanalyticMap_norm.isSubanalyticOn hs

/-- Composing a bounded-image subanalytic map into a finite-dimensional real inner product space
with the norm produces a subanalytic scalar function on `s`. -/
theorem IsSubanalyticOn.norm_of_isBounded_image {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {s : Set E} (hf : IsSubanalyticOn f s) (hbf : Bornology.IsBounded (f '' s)) :
    IsSubanalyticOn (fun x ↦ ‖f x‖) s :=
  (hf.comp_of_isBounded_image (isSubanalyticOn_norm isSubanalytic_univ)
    (mapsTo_univ _ _) hbf).congr fun _ _ ↦ rfl

/-- Composing a continuous subanalytic map on a closed domain `s` into a finite-dimensional real
inner product space with the norm produces a subanalytic scalar function on `s`. -/
theorem IsSubanalyticOn.norm_of_continuousOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {s : Set E} (hs : IsClosed s) (hf : IsSubanalyticOn f s)
    (hfc : ContinuousOn f s) : IsSubanalyticOn (fun x ↦ ‖f x‖) s :=
  (hf.comp_of_continuousOn hs hfc (isSubanalyticOn_norm isSubanalytic_univ)
    (mapsTo_univ _ _)).congr fun _ _ ↦ rfl

private lemma isDefinableFun_sum_fin (D : Real.OMinimalStructure) {n d : ℕ}
    {U : Set (Fin n → ℝ)} (hU : D.IsDefinable U)
    {g : Fin d → (Fin n → ℝ) → ℝ} (hg : ∀ i, D.IsDefinableFun U (g i)) :
    D.IsDefinableFun U (fun x ↦ ∑ i : Fin d, g i x) := by
  classical
  have hfin : ∀ J : Finset (Fin d), D.IsDefinableFun U (fun x ↦ ∑ i ∈ J, g i x) := by
    intro J
    induction J using Finset.induction_on with
    | empty => simpa using Real.OMinimalStructure.IsDefinableFun.const hU 0
    | insert a J ha ih =>
      exact ((hg a).add ih).congr fun x _ ↦ by simp [Finset.sum_insert ha]
  exact hfin Finset.univ

/-- In a finite-dimensional real inner product space `E`, the metric distance function
`x ↦ Metric.infDist x W` to any nonempty subanalytic subset `W ⊆ E` is a global subanalytic
map. -/
theorem isSubanalyticMap_infDist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W : Set E} (hW_ne : W.Nonempty) (hW : IsSubanalytic W) :
    IsSubanalyticMap (fun x : E ↦ Metric.infDist x W) := by
  rw [isSubanalyticMap_def, isSubanalytic_iff]
  rintro ⟨x₀, t₀⟩
  have ⟨w₀, hw₀⟩ := hW_ne
  let R : ℝ := ‖x₀‖ + 1
  have hR_pos : 0 < R := by positivity
  let B : Set E := Metric.ball (0 : E) R
  have hx₀B : x₀ ∈ B := by simp only [B, R, Metric.mem_ball, dist_zero_right]; linarith
  let R' : ℝ := 2 * R + ‖w₀‖ + 1
  let W₀ : Set E := W ∩ Metric.ball (0 : E) R'
  let K : Set E := closure W₀
  have hw₀_W₀ : w₀ ∈ W₀ := ⟨hw₀, by
    simp only [R', Metric.mem_ball, dist_zero_right]; linarith⟩
  have hW₀_ne : W₀.Nonempty := ⟨w₀, hw₀_W₀⟩
  have hK_ne : K.Nonempty := ⟨w₀, subset_closure hw₀_W₀⟩
  have hK_sub_cb : K ⊆ Metric.closedBall (0 : E) R' :=
    closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : E) R').of_isClosed_subset isClosed_closure hK_sub_cb
  have hK_bdd : Bornology.IsBounded K := Metric.isBounded_closedBall.subset hK_sub_cb
  have hK_sub : IsSubanalytic K := (hW.inter (isSubanalytic_ball (0 : E) R')).closure
  have hdist_eq : ∀ x ∈ B, Metric.infDist x W = Metric.infDist x K := by
    intro x hxB
    rw [Metric.infDist_closure]
    refine le_antisymm (Metric.infDist_le_infDist_of_subset inter_subset_left hW₀_ne) ?_
    rw [Metric.le_infDist hW_ne]
    intro w hw
    by_cases hw_ball : w ∈ Metric.ball (0 : E) R'
    · exact Metric.infDist_le_dist_of_mem ⟨hw, hw_ball⟩
    · have hw_norm : R' ≤ ‖w‖ := by
        simpa [Metric.mem_ball, dist_zero_right, not_lt] using hw_ball
      have hx_norm : ‖x‖ < R := by simpa [B, Metric.mem_ball, dist_zero_right] using hxB
      have h1 : Metric.infDist x W₀ ≤ dist x w₀ := Metric.infDist_le_dist_of_mem hw₀_W₀
      have h2 : dist x w₀ ≤ ‖x‖ + ‖w₀‖ := dist_le_norm_add_norm x w₀
      have h3 : ‖w‖ - ‖x‖ ≤ dist x w := by
        rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le w x
      linarith
  let d := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let e : E ≃L[ℝ] Fin d → ℝ :=
    b.repr.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin d) ℝ)
  have hdist_sq (x y : E) : dist x y ^ 2 = ∑ i : Fin d, (e x i - e y i) ^ 2 := by
    have hiso : dist x y = ‖b.repr (x - y)‖ := by rw [dist_eq_norm, ← b.repr.norm_map]
    rw [hiso, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [e, map_sub, Real.norm_eq_abs, sq_abs]
  let D := Real.restrictedAnalyticOMinimalStructure
  let U_e : Set (Fin d → ℝ) := e '' B
  let K_e : Set (Fin d → ℝ) := e '' K
  have hUe_def : D.IsDefinable U_e :=
    (isDefinable_restrictedAnalytic_image_iff_isSubanalytic_of_isBounded e
      Metric.isBounded_ball).2 (isSubanalytic_ball (0 : E) R)
  have hKe_def : D.IsDefinable K_e :=
    (isDefinable_restrictedAnalytic_image_iff_isSubanalytic_of_isBounded e hK_bdd).2 hK_sub
  let W_all : Set (Fin ((d + 1) + d) → ℝ) :=
    {q | Real.OMinimalStructure.splitRight q ∈ K_e}
  have hWall_def : D.IsDefinable W_all := hKe_def.preimage_splitRight
  have hsum_def : D.IsDefinableFun W_all (fun q ↦
      ∑ i : Fin d, (q (Fin.castAdd d i.castSucc) - q (Fin.natAdd (d + 1) i)) ^ 2) := by
    refine isDefinableFun_sum_fin D hWall_def fun i ↦ ?_
    have hdiff : D.IsDefinableFun W_all
        (fun q ↦ q (Fin.castAdd d i.castSucc) - q (Fin.natAdd (d + 1) i)) :=
      (Real.OMinimalStructure.IsDefinableFun.proj hWall_def (Fin.castAdd d i.castSucc)).sub
        (Real.OMinimalStructure.IsDefinableFun.proj hWall_def (Fin.natAdd (d + 1) i))
    exact (hdiff.mul hdiff).congr fun _ _ ↦ (sq _).symm
  have htsq_def : D.IsDefinableFun W_all
      (fun q ↦ q (Fin.castAdd d (Fin.last d)) ^ 2) := by
    have ht : D.IsDefinableFun W_all (fun q ↦ q (Fin.castAdd d (Fin.last d))) :=
      Real.OMinimalStructure.IsDefinableFun.proj hWall_def (Fin.castAdd d (Fin.last d))
    exact (ht.mul ht).congr fun _ _ ↦ (sq _).symm
  have hex_eq : D.IsDefinable
      {z : Fin (d + 1) → ℝ | ∃ v ∈ K_e, ∑ i : Fin d, (z i.castSucc - v i) ^ 2 =
        z (Fin.last d) ^ 2} := by
    refine (Real.OMinimalStructure.IsDefinable.eq_fun hsum_def htsq_def).exists_append.of_eq ?_
    ext z
    simp [W_all, Real.OMinimalStructure.splitRight_append, Fin.append_left, Fin.append_right]
  have hex_lt : D.IsDefinable
      {z : Fin (d + 1) → ℝ | ∃ v ∈ K_e, ∑ i : Fin d, (z i.castSucc - v i) ^ 2 <
        z (Fin.last d) ^ 2} := by
    refine (Real.OMinimalStructure.IsDefinable.lt_fun hsum_def htsq_def).exists_append.of_eq ?_
    ext z
    simp [W_all, Real.OMinimalStructure.splitRight_append, Fin.append_left, Fin.append_right]
  have hg_def : D.IsDefinableFun U_e (fun u ↦ Metric.infDist (e.symm u) K) := by
    rw [Real.OMinimalStructure.isDefinableFun_iff]
    have hdom : D.IsDefinable {z : Fin (d + 1) → ℝ | Fin.init z ∈ U_e} :=
      hUe_def.preimage_coord Fin.castSucc
    have hnn : D.IsDefinable {z : Fin (d + 1) → ℝ | 0 ≤ z (Fin.last d)} :=
      Real.OMinimalStructure.IsDefinable.const_le_coord D 0 (Fin.last d)
    refine ((hdom.inter hnn).inter (hex_eq.inter hex_lt.compl)).of_eq ?_
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, Fin.init_def]
    constructor
    · rintro ⟨⟨hzU, hzt⟩, ⟨v₀, ⟨y₀, hy₀K, rfl⟩, hv₀_eq⟩, hnot_lt⟩
      refine ⟨hzU, ?_⟩
      have he_symm : e (e.symm (fun i ↦ z i.castSucc)) = fun i ↦ z i.castSucc :=
        e.apply_symm_apply _
      have hy₀_dist : dist (e.symm (fun i ↦ z i.castSucc)) y₀ = z (Fin.last d) := by
        have hsq := hdist_sq (e.symm (fun i ↦ z i.castSucc)) y₀
        rw [he_symm, hv₀_eq] at hsq
        exact (sq_eq_sq₀ dist_nonneg hzt).1 hsq
      refine le_antisymm ?_ (hy₀_dist ▸ Metric.infDist_le_dist_of_mem hy₀K)
      rw [Metric.le_infDist hK_ne]
      intro y hyK
      have hge : z (Fin.last d) ^ 2 ≤ dist (e.symm (fun i ↦ z i.castSucc)) y ^ 2 := by
        rw [hdist_sq, he_symm]
        by_contra hlt
        exact hnot_lt ⟨e y, ⟨y, hyK, rfl⟩, lt_of_not_ge hlt⟩
      exact (sq_le_sq₀ hzt dist_nonneg).1 hge
    · rintro ⟨hzU, hzf⟩
      have he_symm : e (e.symm (fun i ↦ z i.castSucc)) = fun i ↦ z i.castSucc :=
        e.apply_symm_apply _
      have hzt : 0 ≤ z (Fin.last d) := hzf ▸ Metric.infDist_nonneg
      obtain ⟨y₀, hy₀K, hy₀_eq⟩ :=
        hK_comp.exists_infDist_eq_dist hK_ne (e.symm (fun i ↦ z i.castSucc))
      refine ⟨⟨hzU, hzt⟩, ⟨e y₀, ⟨y₀, hy₀K, rfl⟩, ?_⟩, ?_⟩
      · have hsq := hdist_sq (e.symm (fun i ↦ z i.castSucc)) y₀
        rw [he_symm, ← hy₀_eq, ← hzf] at hsq
        exact hsq.symm
      · rintro ⟨v, ⟨y, hyK, rfl⟩, hlt⟩
        have hsq := hdist_sq (e.symm (fun i ↦ z i.castSucc)) y
        rw [he_symm] at hsq
        rw [← hsq, hzf, sq_lt_sq₀ dist_nonneg Metric.infDist_nonneg] at hlt
        exact not_lt_of_ge (Metric.infDist_le_dist_of_mem hyK) hlt
  have hB_K : IsSubanalyticOn (fun x ↦ Metric.infDist x K) B :=
    (isSubanalyticOn_image_cle_iff e).1
      (IsSubanalyticOn.of_isDefinableFun_restrictedAnalytic hg_def)
  have hB_W : IsSubanalyticOn (fun x ↦ Metric.infDist x W) B :=
    hB_K.congr fun x hxB ↦ (hdist_eq x hxB).symm
  refine (hB_W.isSubanalytic_graphOn.subanalyticAt (x₀, t₀)).congr_nhds ?_
  filter_upwards [prod_mem_nhds (Metric.isOpen_ball.mem_nhds hx₀B) univ_mem] with p hp
  rcases p with ⟨x, t⟩
  exact ⟨fun h ↦ mem_graphOn.2 ⟨mem_univ x, (mem_graphOn.1 h).2⟩,
    fun h ↦ mem_graphOn.2 ⟨hp.1, (mem_graphOn.1 h).2⟩⟩

/-- In a finite-dimensional real inner product space `E`, `x ↦ Metric.infDist x W` is subanalytic
on every subanalytic domain `X ⊆ E` whenever `W ⊆ E` is nonempty and subanalytic. -/
theorem isSubanalyticOn_infDist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W X : Set E} (hW_ne : W.Nonempty) (hW : IsSubanalytic W)
    (hX : IsSubanalytic X) : IsSubanalyticOn (fun x : E ↦ Metric.infDist x W) X :=
  (isSubanalyticMap_infDist hW_ne hW).isSubanalyticOn hX

end NormAndDistance

/-! ### 3. Łojasiewicz comparison inequality on compact subanalytic sets -/

section LojasiewiczComparison

/-- **Łojasiewicz Comparison Inequality on Compact Subanalytic Sets.**
Let `S` be a compact subanalytic subset of a finite-dimensional real normed space `E`, and let
`φ, ψ : E → ℝ` be continuous subanalytic scalar functions on `S` such that every zero of `φ` in
`S` is also a zero of `ψ`. Then there exist `ρ > 0` and `N_star : ℕ` with `1 ≤ N_star` such that
`ρ * |ψ x| ^ N_star ≤ |φ x|` for all `x ∈ S`. -/
theorem exists_lojasiewicz_comparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS_comp : IsCompact S) (hS_sub : IsSubanalytic S)
    {φ ψ : E → ℝ} (hφ_cont : ContinuousOn φ S) (hψ_cont : ContinuousOn ψ S)
    (hφ_sub : IsSubanalyticOn φ S) (hψ_sub : IsSubanalyticOn ψ S)
    (hzero : ∀ x ∈ S, φ x = 0 → ψ x = 0) :
    ∃ ρ > 0, ∃ N_star : ℕ, 1 ≤ N_star ∧ ∀ x ∈ S, ρ * |ψ x| ^ N_star ≤ |φ x| := by
  let d := Module.finrank ℝ E
  let e : E ≃L[ℝ] Fin d → ℝ := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let D := Real.restrictedAnalyticOMinimalStructure
  let S' : Set (Fin d → ℝ) := e '' S
  have hS'_comp : IsCompact S' := hS_comp.image e.continuous
  have hS_bdd : Bornology.IsBounded S := hS_comp.isBounded
  have hφ_bdd : Bornology.IsBounded (φ '' S) := (hS_comp.image_of_continuousOn hφ_cont).isBounded
  have hψ_bdd : Bornology.IsBounded (ψ '' S) := (hS_comp.image_of_continuousOn hψ_cont).isBounded
  have hS'_def : D.IsDefinable S' :=
    (isDefinable_restrictedAnalytic_image_iff_isSubanalytic_of_isBounded e hS_bdd).2 hS_sub
  let φ₁ : (Fin d → ℝ) → ℝ := fun u ↦ |φ (e.symm u)|
  let ψ₁ : (Fin d → ℝ) → ℝ := fun u ↦ |ψ (e.symm u)|
  have hφ₁_def : D.IsDefinableFun S' φ₁ :=
    ((isDefinableFun_restrictedAnalytic_image_iff_isSubanalyticOn_of_isBounded e
      hS_bdd hφ_bdd).2 hφ_sub).abs
  have hψ₁_def : D.IsDefinableFun S' ψ₁ :=
    ((isDefinableFun_restrictedAnalytic_image_iff_isSubanalyticOn_of_isBounded e
      hS_bdd hψ_bdd).2 hψ_sub).abs
  have hmaps_symm : MapsTo e.symm S' S := by rintro _ ⟨x, hx, rfl⟩; simpa using hx
  have hφ₁_cont : ContinuousOn φ₁ S' :=
    continuous_abs.comp_continuousOn (hφ_cont.comp e.symm.continuous.continuousOn hmaps_symm)
  have hψ₁_cont : ContinuousOn ψ₁ S' :=
    continuous_abs.comp_continuousOn (hψ_cont.comp e.symm.continuous.continuousOn hmaps_symm)
  have hpos_imp : ∀ u ∈ S', 0 < ψ₁ u → 0 < φ₁ u := by
    intro u hu hψu
    refine lt_of_le_of_ne (abs_nonneg _) fun hzero_φ ↦ ?_
    have hψ0 : ψ (e.symm u) = 0 :=
      hzero (e.symm u) (hmaps_symm hu) (abs_eq_zero.1 hzero_φ.symm)
    simp [ψ₁, hψ0] at hψu
  by_cases hex : ∃ u₀ ∈ S', 0 < ψ₁ u₀
  · obtain ⟨u₀, hu₀S', hu₀_pos⟩ := hex
    let s₀ : ℝ := (ψ₁ u₀)⁻¹
    have hs₀_pos : 0 < s₀ := inv_pos.2 hu₀_pos
    have hs₀_mul : s₀ * ψ₁ u₀ = 1 := inv_mul_cancel₀ hu₀_pos.ne'
    let Ks (s : ℝ) : Set (Fin d → ℝ) := {u ∈ S' | 1 ≤ s * ψ₁ u}
    have hKs_min : ∀ s : ℝ, s₀ ≤ s →
        ∃ m > 0, (∃ u ∈ Ks s, φ₁ u = m) ∧ ∀ u ∈ Ks s, m ≤ φ₁ u := by
      intro s hs
      have hu₀K : u₀ ∈ Ks s := ⟨hu₀S', by
        calc (1 : ℝ) = s₀ * ψ₁ u₀ := hs₀_mul.symm
          _ ≤ s * ψ₁ u₀ := mul_le_mul_of_nonneg_right hs hu₀_pos.le⟩
      have hKs_closed : IsClosed (Ks s) := by
        have heq : Ks s = S' ∩ (fun u ↦ s * ψ₁ u) ⁻¹' Ici 1 := rfl
        rw [heq]
        exact (continuousOn_const.mul hψ₁_cont).preimage_isClosed_of_isClosed
          hS'_comp.isClosed isClosed_Ici
      have hKs_sub : Ks s ⊆ S' := fun _ hu ↦ hu.1
      have hKs_comp : IsCompact (Ks s) := hS'_comp.of_isClosed_subset hKs_closed hKs_sub
      obtain ⟨u_min, hu_minK, hu_min⟩ :=
        hKs_comp.exists_isMinOn ⟨u₀, hu₀K⟩ (hφ₁_cont.mono hKs_sub)
      have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs
      have hψ_min_pos : 0 < ψ₁ u_min := by
        by_contra hle
        push Not at hle
        have : s * ψ₁ u_min ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_pos.le hle
        linarith [hu_minK.2]
      exact ⟨φ₁ u_min, hpos_imp u_min hu_minK.1 hψ_min_pos, ⟨u_min, hu_minK, rfl⟩,
        fun u hu ↦ hu_min hu⟩
    let Ω : Set (Fin (2 + d) → ℝ) := {q | Real.OMinimalStructure.splitRight q ∈ S'}
    have hΩ_def : D.IsDefinable Ω := hS'_def.preimage_splitRight
    have hsplitR_map : D.IsDefinableMap Ω Real.OMinimalStructure.splitRight :=
      ⟨hΩ_def, fun j ↦ Real.OMinimalStructure.IsDefinableFun.proj hΩ_def (Fin.natAdd 2 j)⟩
    have hmaps_Ω : MapsTo Real.OMinimalStructure.splitRight Ω S' := fun _ hq ↦ hq
    have hφ_lift : D.IsDefinableFun Ω (fun q ↦ φ₁ (Real.OMinimalStructure.splitRight q)) :=
      hφ₁_def.comp_map hsplitR_map hmaps_Ω
    have hψ_lift : D.IsDefinableFun Ω (fun q ↦ ψ₁ (Real.OMinimalStructure.splitRight q)) :=
      hψ₁_def.comp_map hsplitR_map hmaps_Ω
    have hz0 : D.IsDefinableFun Ω (fun q ↦ q (Fin.castAdd d 0)) :=
      Real.OMinimalStructure.IsDefinableFun.proj hΩ_def (Fin.castAdd d 0)
    have hz1 : D.IsDefinableFun Ω (fun q ↦ q (Fin.castAdd d 1)) :=
      Real.OMinimalStructure.IsDefinableFun.proj hΩ_def (Fin.castAdd d 1)
    have hone : D.IsDefinableFun Ω (fun _ ↦ (1 : ℝ)) :=
      Real.OMinimalStructure.IsDefinableFun.const hΩ_def 1
    let Ω₁ : Set (Fin (2 + d) → ℝ) :=
      {q ∈ Ω | 1 ≤ q (Fin.castAdd d 0) * ψ₁ (Real.OMinimalStructure.splitRight q)}
    have hΩ₁_def : D.IsDefinable Ω₁ :=
      Real.OMinimalStructure.IsDefinable.le_fun hone (hz0.mul hψ_lift)
    have hΩ_eq_def : D.IsDefinable
        {q ∈ Ω | q (Fin.castAdd d 1) * φ₁ (Real.OMinimalStructure.splitRight q) = 1} :=
      Real.OMinimalStructure.IsDefinable.eq_fun (hz1.mul hφ_lift) hone
    have hΩ_lt_def : D.IsDefinable
        {q ∈ Ω | q (Fin.castAdd d 1) * φ₁ (Real.OMinimalStructure.splitRight q) < 1} :=
      Real.OMinimalStructure.IsDefinable.lt_fun (hz1.mul hφ_lift) hone
    let R_rel : Set (Fin 2 → ℝ) :=
      {z | s₀ < z 0 ∧ 0 < z 1 ∧
        (∃ u ∈ S', 1 ≤ z 0 * ψ₁ u ∧ z 1 * φ₁ u = 1) ∧
        ¬ (∃ u ∈ S', 1 ≤ z 0 * ψ₁ u ∧ z 1 * φ₁ u < 1)}
    have hR_def : D.IsDefinable R_rel := by
      have hex1 : D.IsDefinable
          {z : Fin 2 → ℝ | ∃ u ∈ S', 1 ≤ z 0 * ψ₁ u ∧ z 1 * φ₁ u = 1} := by
        refine (hΩ₁_def.inter hΩ_eq_def).exists_append.of_eq ?_
        ext z
        simp only [Ω₁, Ω, mem_inter_iff, mem_ofPred_eq,
          Real.OMinimalStructure.splitRight_append, Fin.append_left]
        exact exists_congr fun u ↦ ⟨fun ⟨⟨hu, h1⟩, _, h2⟩ ↦ ⟨hu, h1, h2⟩,
          fun ⟨hu, h1, h2⟩ ↦ ⟨⟨hu, h1⟩, hu, h2⟩⟩
      have hex2 : D.IsDefinable
          {z : Fin 2 → ℝ | ∃ u ∈ S', 1 ≤ z 0 * ψ₁ u ∧ z 1 * φ₁ u < 1} := by
        refine (hΩ₁_def.inter hΩ_lt_def).exists_append.of_eq ?_
        ext z
        simp only [Ω₁, Ω, mem_inter_iff, mem_ofPred_eq,
          Real.OMinimalStructure.splitRight_append, Fin.append_left]
        exact exists_congr fun u ↦ ⟨fun ⟨⟨hu, h1⟩, _, h2⟩ ↦ ⟨hu, h1, h2⟩,
          fun ⟨hu, h1, h2⟩ ↦ ⟨⟨hu, h1⟩, hu, h2⟩⟩
      refine (((Real.OMinimalStructure.IsDefinable.const_lt_coord D s₀ 0).inter
        (Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 1)).inter
        (hex1.inter hex2.compl)).of_eq ?_
      ext z; simp [R_rel, and_assoc]
    obtain ⟨g, hg_def, hg_sk⟩ :=
      Real.OMinimalStructure.exists_definableFun_skolem (p := 1) hR_def
    let f_sk : ℝ → ℝ := fun s ↦ g ![s]
    have hf_ev : D.IsEventuallyDefinableFun f_sk := by
      rw [Real.OMinimalStructure.isEventuallyDefinableFun_iff]
      refine ⟨s₀, (hg_def.mono
        (Real.OMinimalStructure.IsDefinable.const_lt_coord D s₀ 0) (subset_univ _)).congr ?_⟩
      intro x _
      have hx : ![x 0] = x := by ext i; fin_cases i; rfl
      simp [f_sk, hx]
    obtain ⟨N, hN_ev⟩ := (Real.OMinimalStructure.isPolynomiallyBounded_iff.1
      Real.isPolynomiallyBounded_restrictedAnalyticOMinimalStructure) f_sk hf_ev
    obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.1 hN_ev
    let s₁ : ℝ := max (max s₀ 1) B₀ + 1
    have hs₀_lt_s₁ : s₀ < s₁ := by
      have : s₀ ≤ max (max s₀ 1) B₀ := (le_max_left s₀ 1).trans (le_max_left _ B₀)
      linarith
    have hone_le_s₁ : 1 ≤ s₁ := by
      have : (1 : ℝ) ≤ max (max s₀ 1) B₀ := (le_max_right s₀ 1).trans (le_max_left _ B₀)
      linarith
    have hB₀_le_s₁ : B₀ ≤ s₁ := by
      have : B₀ ≤ max (max s₀ 1) B₀ := le_max_right _ B₀
      linarith
    let N_star : ℕ := max N 1
    have hN_one : 1 ≤ N_star := le_max_right N 1
    have hN_le : N ≤ N_star := le_max_left N 1
    have hsk_bound : ∀ s : ℝ, s₁ ≤ s → ∀ u ∈ Ks s, 1 ≤ s ^ N_star * φ₁ u := by
      intro s hs u huK
      have hs₀_lt : s₀ < s := lt_of_lt_of_le hs₀_lt_s₁ hs
      obtain ⟨m, hm_pos, ⟨u_min, hu_minK, hu_min_eq⟩, hm_le⟩ := hKs_min s hs₀_lt.le
      have hex_t : ∃ t : ℝ, Fin.snoc ![s] t ∈ R_rel := by
        refine ⟨m⁻¹, ?_⟩
        have hsnoc0 : (Fin.snoc ![s] m⁻¹ : Fin 2 → ℝ) 0 = s := by simp
        have hsnoc1 : (Fin.snoc ![s] m⁻¹ : Fin 2 → ℝ) 1 = m⁻¹ := by simp
        refine ⟨hsnoc0.symm ▸ hs₀_lt, hsnoc1.symm ▸ inv_pos.2 hm_pos, ?_, ?_⟩
        · rw [hsnoc0, hsnoc1]
          exact ⟨u_min, hu_minK.1, hu_minK.2, by rw [hu_min_eq, inv_mul_cancel₀ hm_pos.ne']⟩
        · rw [hsnoc0, hsnoc1]
          rintro ⟨v, hvS', hv1, hv_lt⟩
          have hmv : m ≤ φ₁ v := hm_le v ⟨hvS', hv1⟩
          have : 1 ≤ m⁻¹ * φ₁ v := by
            calc (1 : ℝ) = m⁻¹ * m := (inv_mul_cancel₀ hm_pos.ne').symm
              _ ≤ m⁻¹ * φ₁ v := mul_le_mul_of_nonneg_left hmv (inv_nonneg.2 hm_pos.le)
          linarith
      have hmemR : Fin.snoc ![s] (f_sk s) ∈ R_rel := hg_sk ![s] hex_t
      have hsnoc0 : (Fin.snoc ![s] (f_sk s) : Fin 2 → ℝ) 0 = s := by simp
      have hsnoc1 : (Fin.snoc ![s] (f_sk s) : Fin 2 → ℝ) 1 = f_sk s := by simp
      have hf_pos : 0 < f_sk s := hsnoc1 ▸ hmemR.2.1
      have hf_ge : 1 ≤ f_sk s * φ₁ u := by
        by_contra hlt; push Not at hlt
        exact hmemR.2.2.2 ⟨u, huK.1, hsnoc0.symm ▸ huK.2, hsnoc1.symm ▸ hlt⟩
      have hf_le_pow : f_sk s ≤ s ^ N_star := by
        calc f_sk s = |f_sk s| := (abs_of_pos hf_pos).symm
          _ ≤ s ^ N := hB₀ s (hB₀_le_s₁.trans hs)
          _ ≤ s ^ N_star := pow_le_pow_right₀ (hone_le_s₁.trans hs) hN_le
      exact hf_ge.trans (mul_le_mul_of_nonneg_right hf_le_pow (abs_nonneg _))
    obtain ⟨m₁, hm₁_pos, -, hm₁_le⟩ := hKs_min s₁ hs₀_lt_s₁.le
    obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.1
      (hS'_comp.image_of_continuousOn hψ₁_cont).isBounded
    let M : ℝ := max M₀ 0 + 1
    have hM_pos : 0 < M := by positivity
    have hψ₁_le_M : ∀ u ∈ S', ψ₁ u ≤ M := by
      intro u hu
      have hnorm : ‖ψ₁ u‖ ≤ M₀ := hM₀ (ψ₁ u) ⟨u, hu, rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] at hnorm
      have : M₀ ≤ max M₀ 0 := le_max_left M₀ 0
      linarith
    let ρ : ℝ := min 1 (m₁ / M ^ N_star)
    have hM_pow_pos : 0 < M ^ N_star := pow_pos hM_pos N_star
    have hρ_pos : 0 < ρ := lt_min one_pos (div_pos hm₁_pos hM_pow_pos)
    refine ⟨ρ, hρ_pos, N_star, hN_one, fun x hxS ↦ ?_⟩
    let u : Fin d → ℝ := e x
    have huS' : u ∈ S' := ⟨x, hxS, rfl⟩
    have hφ_eq : φ₁ u = |φ x| := by simp [φ₁, u]
    have hψ_eq : ψ₁ u = |ψ x| := by simp [ψ₁, u]
    rw [← hφ_eq, ← hψ_eq]
    by_cases hψu0 : ψ₁ u = 0
    · rw [hψu0, zero_pow (by omega), mul_zero]
      exact abs_nonneg _
    · have hψu_pos : 0 < ψ₁ u := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hψu0)
      by_cases hs₁_inv : s₁ ≤ (ψ₁ u)⁻¹
      · have huK : u ∈ Ks (ψ₁ u)⁻¹ := ⟨huS', (inv_mul_cancel₀ hψu0).ge⟩
        have h1 := hsk_bound (ψ₁ u)⁻¹ hs₁_inv u huK
        rw [inv_pow] at h1
        have hpow_pos : 0 < ψ₁ u ^ N_star := pow_pos hψu_pos N_star
        have hpow_le : ψ₁ u ^ N_star ≤ φ₁ u := by
          calc ψ₁ u ^ N_star = ψ₁ u ^ N_star * 1 := (mul_one _).symm
            _ ≤ ψ₁ u ^ N_star * ((ψ₁ u ^ N_star)⁻¹ * φ₁ u) :=
              mul_le_mul_of_nonneg_left h1 hpow_pos.le
            _ = φ₁ u := by rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul]
        calc ρ * ψ₁ u ^ N_star ≤ 1 * ψ₁ u ^ N_star :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hpow_pos.le
          _ = ψ₁ u ^ N_star := one_mul _
          _ ≤ φ₁ u := hpow_le
      · push Not at hs₁_inv
        have huK₁ : u ∈ Ks s₁ := ⟨huS', by
          have := mul_lt_mul_of_pos_right hs₁_inv hψu_pos
          rw [inv_mul_cancel₀ hψu0] at this
          exact this.le⟩
        have hm₁_u : m₁ ≤ φ₁ u := hm₁_le u huK₁
        have hpow_M : ψ₁ u ^ N_star ≤ M ^ N_star :=
          pow_le_pow_left₀ (abs_nonneg _) (hψ₁_le_M u huS') N_star
        calc ρ * ψ₁ u ^ N_star ≤ (m₁ / M ^ N_star) * M ^ N_star :=
            mul_le_mul (min_le_right _ _) hpow_M (pow_nonneg (abs_nonneg _) _)
              (div_pos hm₁_pos hM_pow_pos).le
          _ = m₁ := div_mul_cancel₀ m₁ hM_pow_pos.ne'
          _ ≤ φ₁ u := hm₁_u
  · push Not at hex
    refine ⟨1, one_pos, 1, le_rfl, fun x hxS ↦ ?_⟩
    have hle : ψ₁ (e x) ≤ 0 := hex (e x) ⟨x, hxS, rfl⟩
    have hψ0 : |ψ x| = 0 := le_antisymm (by simpa [ψ₁] using hle) (abs_nonneg _)
    rw [hψ0]
    simp [abs_nonneg]

end LojasiewiczComparison

/-! ### 4. Metric distance error bounds and hypothesis sharpness -/

section DistanceBoundsAndSharpness

/-- **Subanalytic Łojasiewicz Distance Bound (Integer-Power Form).**
On a compact subanalytic subset `X` of a finite-dimensional real inner product space `E`, if
`W ⊆ E` is nonempty and subanalytic and `r : E → ℝ` is a nonnegative continuous subanalytic
residual on `X` whose zeros in `X` lie in `closure W`, then there exist `ρ > 0` and `N_star ≥ 1`
such that `ρ * Metric.infDist x W ^ N_star ≤ r x` for all `x ∈ X`. -/
theorem exists_lojasiewicz_infDist_pow_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X W : Set E}
    (hX_comp : IsCompact X) (hX_sub : IsSubanalytic X)
    (hW_ne : W.Nonempty) (hW_sub : IsSubanalytic W)
    {r : E → ℝ} (hr_cont : ContinuousOn r X) (hr_sub : IsSubanalyticOn r X)
    (hr_nonneg : ∀ x ∈ X, 0 ≤ r x) (hzero : ∀ x ∈ X, r x = 0 → x ∈ closure W) :
    ∃ ρ > 0, ∃ N_star : ℕ, 1 ≤ N_star ∧
      ∀ x ∈ X, ρ * Metric.infDist x W ^ N_star ≤ r x := by
  obtain ⟨ρ, hρ_pos, N_star, hN, hbound⟩ :=
    exists_lojasiewicz_comparison hX_comp hX_sub hr_cont
      (Metric.continuous_infDist_pt W).continuousOn hr_sub
      (isSubanalyticOn_infDist hW_ne hW_sub hX_sub)
      fun x hx hr0 ↦ (Metric.mem_closure_iff_infDist_zero hW_ne).1 (hzero x hx hr0)
  refine ⟨ρ, hρ_pos, N_star, hN, fun x hx ↦ ?_⟩
  have h := hbound x hx
  rwa [abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg (hr_nonneg x hx)] at h

/-- **Subanalytic Łojasiewicz Fractional-Power Error Bound.**
Under the same hypotheses as `exists_lojasiewicz_infDist_pow_le`, there exist `ρ > 0` and
`N_star ≥ 1` such that `ρ * Metric.infDist x W ≤ r x ^ (1 / (N_star : ℝ))` for all `x ∈ X`. -/
theorem exists_lojasiewicz_infDist_le_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X W : Set E}
    (hX_comp : IsCompact X) (hX_sub : IsSubanalytic X)
    (hW_ne : W.Nonempty) (hW_sub : IsSubanalytic W)
    {r : E → ℝ} (hr_cont : ContinuousOn r X) (hr_sub : IsSubanalyticOn r X)
    (hr_nonneg : ∀ x ∈ X, 0 ≤ r x) (hzero : ∀ x ∈ X, r x = 0 → x ∈ closure W) :
    ∃ ρ > 0, ∃ N_star : ℕ, 1 ≤ N_star ∧
      ∀ x ∈ X, ρ * Metric.infDist x W ≤ r x ^ (1 / (N_star : ℝ)) := by
  obtain ⟨ρ₀, hρ₀_pos, N_star, hN, hbound⟩ :=
    exists_lojasiewicz_infDist_pow_le hX_comp hX_sub hW_ne hW_sub hr_cont hr_sub hr_nonneg hzero
  let γ : ℝ := 1 / (N_star : ℝ)
  have hN_ne : (N_star : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hγ_nonneg : 0 ≤ γ := by positivity
  refine ⟨ρ₀ ^ γ, Real.rpow_pos_of_pos hρ₀_pos γ, N_star, hN, fun x hx ↦ ?_⟩
  have hd : 0 ≤ Metric.infDist x W := Metric.infDist_nonneg
  have hrpow := Real.rpow_le_rpow (mul_nonneg hρ₀_pos.le (pow_nonneg hd N_star))
    (hbound x hx) hγ_nonneg
  rw [Real.mul_rpow hρ₀_pos.le (pow_nonneg hd N_star), ← Real.rpow_natCast,
    ← Real.rpow_mul hd, mul_one_div_cancel hN_ne, Real.rpow_one] at hrpow
  exact hrpow

/-- **Sharpness of subanalyticity:** on the compact subanalytic interval `Icc (-1 : ℝ) 1`,
Cauchy's smooth flat function `Real.cauchyFlatExp` and `id` have the same zero set `{0}`, yet no
positive constant `ρ > 0` and exponent `N_star ≥ 1` satisfy
`ρ * |x| ^ N_star ≤ |Real.cauchyFlatExp x|` on `Icc (-1 : ℝ) 1`. -/
theorem not_exists_lojasiewicz_comparison_cauchyFlatExp_Icc :
    ¬ ∃ ρ > 0, ∃ N_star : ℕ, 1 ≤ N_star ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, ρ * |x| ^ N_star ≤ |Real.cauchyFlatExp x| := by
  rintro ⟨ρ, hρ_pos, N_star, -, hbound⟩
  obtain ⟨x, hxIcc, -, hlt⟩ :=
    Real.exists_mem_Icc_cauchyFlatExp_lt_mul_infDist_pow hρ_pos N_star
  rw [Real.setOf_mem_Icc_and_cauchyFlatExp_eq_zero, Metric.infDist_singleton,
    Real.dist_eq, sub_zero] at hlt
  exact not_lt_of_ge (hbound x hxIcc) hlt

/-- Cauchy's smooth flat function `Real.cauchyFlatExp` is not subanalytic on `Icc (-1 : ℝ) 1`. -/
theorem not_isSubanalyticOn_cauchyFlatExp_Icc :
    ¬ IsSubanalyticOn Real.cauchyFlatExp (Icc (-1 : ℝ) 1) := by
  intro hsub
  exact not_exists_lojasiewicz_comparison_cauchyFlatExp_Icc <|
    exists_lojasiewicz_comparison isCompact_Icc isSubanalytic_Icc
      Real.differentiable_cauchyFlatExp.continuous.continuousOn continuousOn_id
      hsub (ContinuousLinearMap.isSubanalyticOn (ContinuousLinearMap.id ℝ ℝ) isSubanalytic_Icc)
      fun _ _ hx ↦ Real.cauchyFlatExp_eq_zero_iff.1 hx

/-- Cauchy's smooth flat function `Real.cauchyFlatExp` is not a global subanalytic map on `ℝ`. -/
theorem not_isSubanalyticMap_cauchyFlatExp : ¬ IsSubanalyticMap Real.cauchyFlatExp :=
  fun h ↦ not_isSubanalyticOn_cauchyFlatExp_Icc (h.isSubanalyticOn isSubanalytic_Icc)

/-- **Sharpness of compactness:** the bounded globally real-analytic (hence continuous and
globally subanalytic) rational functions `φ(x) = x ^ 2 / (1 + x ^ 4)` and
`ψ(x) = x ^ 2 / (1 + x ^ 2)` on the closed subanalytic set `Set.univ : Set ℝ` share the nonempty
zero set `{0}`, yet fail every global Łojasiewicz comparison bound `ρ * |ψ x| ^ N_star ≤ |φ x|`
on `ℝ`. -/
theorem not_exists_lojasiewicz_comparison_unbounded_ratFun :
    (IsSubanalyticMap fun x : ℝ ↦ x ^ 2 / (1 + x ^ 4)) ∧
      (IsSubanalyticMap fun x : ℝ ↦ x ^ 2 / (1 + x ^ 2)) ∧
      (∀ x : ℝ, x ^ 2 / (1 + x ^ 4) = 0 ↔ x = 0) ∧
      (∀ x : ℝ, x ^ 2 / (1 + x ^ 2) = 0 ↔ x = 0) ∧
      ¬ ∃ ρ > 0, ∃ N_star : ℕ, 1 ≤ N_star ∧
        ∀ x : ℝ, ρ * |x ^ 2 / (1 + x ^ 2)| ^ N_star ≤ |x ^ 2 / (1 + x ^ 4)| := by
  have hφ_an : AnalyticOnNhd ℝ (fun x : ℝ ↦ x ^ 2 / (1 + x ^ 4)) Set.univ :=
    (analyticOnNhd_id.pow 2).div (analyticOnNhd_const.add (analyticOnNhd_id.pow 4))
      fun x _ ↦ by positivity
  have hψ_an : AnalyticOnNhd ℝ (fun x : ℝ ↦ x ^ 2 / (1 + x ^ 2)) Set.univ :=
    (analyticOnNhd_id.pow 2).div (analyticOnNhd_const.add (analyticOnNhd_id.pow 2))
      fun x _ ↦ by positivity
  refine ⟨AnalyticOnNhd.isSubanalyticMap hφ_an, AnalyticOnNhd.isSubanalyticMap hψ_an,
    ?_, ?_, ?_⟩
  · intro x
    have hd : 1 + x ^ 4 ≠ 0 := by positivity
    simp [div_eq_zero_iff, hd]
  · intro x
    have hd : 1 + x ^ 2 ≠ 0 := by positivity
    simp [div_eq_zero_iff, hd]
  · rintro ⟨ρ, hρ_pos, N_star, _, hbound⟩
    let x : ℝ := max 1 ((2 : ℝ) ^ N_star / ρ + 1)
    have hx_one : 1 ≤ x := le_max_left _ _
    have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx_one
    have hx_gt : (2 : ℝ) ^ N_star / ρ < x := by
      have : (2 : ℝ) ^ N_star / ρ + 1 ≤ x := le_max_right _ _
      linarith
    have hx_sq_gt : (2 : ℝ) ^ N_star / ρ < x ^ 2 := by nlinarith [hx_pos]
    have hψ_ge : (1 : ℝ) / 2 ≤ |x ^ 2 / (1 + x ^ 2)| := by
      rw [abs_of_nonneg (by positivity), div_le_div_iff₀ two_pos (by positivity)]
      nlinarith
    have hpow_ge : ρ / (2 : ℝ) ^ N_star ≤ ρ * |x ^ 2 / (1 + x ^ 2)| ^ N_star := by
      have hp : ((1 : ℝ) / 2) ^ N_star ≤ |x ^ 2 / (1 + x ^ 2)| ^ N_star :=
        pow_le_pow_left₀ (by positivity) hψ_ge N_star
      calc ρ / (2 : ℝ) ^ N_star = ρ * ((1 : ℝ) / 2) ^ N_star := by
            rw [one_div, inv_pow, div_eq_mul_inv]
        _ ≤ ρ * |x ^ 2 / (1 + x ^ 2)| ^ N_star := mul_le_mul_of_nonneg_left hp hρ_pos.le
    have hφ_lt : |x ^ 2 / (1 + x ^ 4)| < ρ / (2 : ℝ) ^ N_star := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : x ^ 2 / (1 + x ^ 4) < 1 / x ^ 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h2 : 1 / x ^ 2 < ρ / (2 : ℝ) ^ N_star := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have := (div_lt_iff₀ hρ_pos).1 hx_sq_gt
        linarith
      exact h1.trans h2
    exact not_lt_of_ge (hpow_ge.trans (hbound x)) hφ_lt

end DistanceBoundsAndSharpness

end Subanalytic

end PaperLib
