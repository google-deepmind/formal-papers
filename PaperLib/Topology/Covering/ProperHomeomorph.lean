/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Topology.Covering.Proper
public import TauCeti.Topology.FilledHull

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.AlgebraicTopology.Singular.CubeComplement
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.AlgebraicTopology.Singular.JordanBrouwer
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.Compactification.OnePoint.Sphere
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier
import TauCeti.Topology.Homotopy.Covering

/-!
# Proper Local Homeomorphisms, Munkres' Criterion, and Invariance-of-Domain Gluing

This module develops local-to-global homeomorphism criteria and invariance-of-domain gluing
principles on top of `Mathlib`, `TauCeti.Topology.Covering.Proper`,
`TauCeti.Topology.Homotopy.Covering`, `TauCeti.AlgebraicTopology.Singular.JordanBrouwer`, and
`TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain`:

1. **Ho's Local-to-Global Homeomorphism Theorem**:
   Every proper local homeomorphism `f : E → X` out of a Hausdorff space is a covering map
   (`IsLocalHomeomorph.isCoveringMap_of_isProperMap`). When `E` is path-connected and `X` is
   simply connected, properness of a local homeomorphism is equivalent to bijectivity and to being
   a global homeomorphism (`IsLocalHomeomorph.toHomeomorphOfIsProperMap`,
   `IsLocalHomeomorph.isProperMap_iff_bijective`, `IsLocalHomeomorph.isHomeomorph_iff_isProperMap`),
   with direct Euclidean specializations and `[Nontrivial]` positive (`2 • ·`) and negative
   (`Real.exp`) witnesses.
2. **Euclidean Jordan–Brouwer Separation and Munkres' Ball/Sphere Criterion**:
   Via one-point compactification `OnePoint (EuclideanSpace ℝ (Fin n)) ≃ₜ Sⁿ` and
   `TauCeti.natCard_connectedComponents_sphere_compl_range_eq_two`, the complement of an embedded
   sphere `h : Metric.sphere c r → EuclideanSpace ℝ (Fin n)` (`0 < r`) has a unique bounded
   connected component, namely `TauCeti.filledHull (Set.range h) \ Set.range h`, which is open,
   nonempty, path-connected, and has frontier `Set.range h`. Combining this with Ho's theorem
   proves Munkres' criterion: if `f` is continuous on `Metric.closedBall c r`, injective on
   `Metric.sphere c r`, a local homeomorphism on `Metric.ball c r`, and the bounded complementary
   component `D` of `f '' Metric.sphere c r` is simply connected, then `f '' Metric.ball c r = D`
   and `f` restricts to homeomorphisms `Metric.ball c r ≃ₜ D` and
   `Metric.closedBall c r ≃ₜ f '' Metric.closedBall c r`.
3. **Invariance-of-Domain Homeomorphism Gluing**:
   If `F, G : E → F'` are continuous and injective on a connected open subset `Ω` of a
   finite-dimensional real normed space (with `Module.finrank ℝ E = Module.finrank ℝ F'`) and agree
   outside a compact subset `K ⊆ Ω`, then `F '' Ω = G '' Ω`
   (`IsOpen.image_eq_of_eqOn_sdiff_isCompact`). Consequently, for nested open sets `Ω₂ ⊆ Ω₁` with
   `Ω₂` connected, gluing `G` on `Ω₂` with `F` on `Ω₁ \ Ω₂` along `Ω₂ \ K` produces a continuous,
   injective map on `Ω₁`, an open embedding onto `F '' Ω₁`, and a homeomorphism
   `Ω₁ ≃ₜ (F '' Ω₁)`.

## Main declarations

* `IsLocalHomeomorph.isCoveringMap_of_isProperMap`,
  `IsLocalHomeomorph.bijective_of_isProperMap`,
  `IsLocalHomeomorph.toHomeomorphOfIsProperMap`,
  `IsLocalHomeomorph.toHomeomorphOfIsProperMap_apply`,
  `IsLocalHomeomorph.isHomeomorph_iff_isProperMap`,
  `IsLocalHomeomorph.isProperMap_iff_bijective`,
  `IsLocalHomeomorph.isHomeomorph_iff_bijective`: Ho's local-to-global homeomorphism theorem.
* `EuclideanSpace.isLocalHomeomorphToHomeomorphOfIsProperMap`,
  `EuclideanSpace.isLocalHomeomorph_isProperMap_iff_bijective`,
  `EuclideanSpace.isLocalHomeomorph_isHomeomorph_iff_isProperMap`,
  `isLocalHomeomorph_exp`, `not_isProperMap_exp`,
  `exists_isLocalHomeomorph_isProperMap_nontrivial`,
  `exists_isLocalHomeomorph_not_isProperMap_nontrivial`: Euclidean specializations and
  `[Nontrivial]` witnesses for Ho's theorem.
* `EuclideanSpace.isOpen_filledHull_sdiff_range_sphere`,
  `EuclideanSpace.isBounded_filledHull_sdiff_range_sphere`,
  `EuclideanSpace.isConnected_filledHull_sdiff_range_sphere`,
  `EuclideanSpace.isPathConnected_filledHull_sdiff_range_sphere`,
  `EuclideanSpace.frontier_filledHull_sdiff_range_sphere`,
  `EuclideanSpace.connectedComponentIn_compl_range_sphere_eq_filledHull_sdiff`,
  `EuclideanSpace.existsUnique_bounded_connectedComponentIn_compl_range_sphere`: Euclidean
  Jordan–Brouwer bounded-component characterization via `TauCeti.filledHull`.
* `EuclideanSpace.image_ball_eq_filledHull_sdiff_of_isLocalHomeomorph_of_injOn_sphere`,
  `EuclideanSpace.image_ball_eq_of_isLocalHomeomorph_of_injOn_sphere`,
  `EuclideanSpace.injOn_closedBall_of_isLocalHomeomorph_of_injOn_sphere`,
  `EuclideanSpace.image_closedBall_eq_filledHull_sphere`,
  `EuclideanSpace.ballHomeomorphOfSphereInjOn`,
  `EuclideanSpace.closedBallHomeomorphOfSphereInjOn`: Munkres' ball/sphere homeomorphism
  criterion.
* `IsOpen.image_eq_of_eqOn_sdiff_isCompact`, `EuclideanSpace.image_eq_of_eqOn_sdiff_isCompact`,
  `IsOpen.continuousOn_of_eqOn_sdiff_isCompact`, `IsOpen.injOn_of_eqOn_sdiff_isCompact`,
  `IsOpen.image_eq_of_nested_eqOn_sdiff_isCompact`,
  `IsOpen.isOpenEmbedding_domRestrict_of_eqOn_sdiff_isCompact`,
  `IsOpen.piecewiseHomeomorphOfEqOn`,
  `IsOpen.continuousOn_piecewise_of_eqOn_sdiff_isCompact`,
  `IsOpen.injOn_piecewise_of_eqOn_sdiff_isCompact`,
  `IsOpen.image_piecewise_eq_of_eqOn_sdiff_isCompact`,
  `IsOpen.isOpenEmbedding_domRestrict_piecewise_of_eqOn_sdiff_isCompact`: invariance-of-domain
  homeomorphism gluing.

## References

* Amedeo Altavilla, Samuele Mongodi, *Slice regular functions as covering maps and global
  $\star$-roots*, arXiv:2109.06920 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Metric Set Topology

/-! ### 1. Ho's Local-to-Global Homeomorphism Theorem -/

namespace IsLocalHomeomorph

section General

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {f : E → X}

/-- A proper local homeomorphism from a Hausdorff path-connected space to a simply connected space
is bijective. -/
theorem bijective_of_isProperMap [T2Space E] [PathConnectedSpace E] [SimplyConnectedSpace X]
    (hf : IsLocalHomeomorph f) (hp : IsProperMap f) : Bijective f := by
  refine ⟨(hf.isCoveringMap_of_isProperMap hp).injective, ?_⟩
  exact range_eq_univ.mp <|
    IsClopen.eq_univ ⟨hp.isClosed_range, hf.isOpenMap.isOpen_range⟩ (range_nonempty f)

/-- **Ho's local-to-global homeomorphism theorem**: a proper local homeomorphism from a Hausdorff
path-connected space to a simply connected space upgrades to a global homeomorphism `E ≃ₜ X`. -/
@[expose] def toHomeomorphOfIsProperMap [T2Space E] [PathConnectedSpace E]
    [SimplyConnectedSpace X] (hf : IsLocalHomeomorph f) (hp : IsProperMap f) : E ≃ₜ X :=
  hf.toHomeomorphOfBijective (hf.bijective_of_isProperMap hp)

/-- Pointwise evaluation of `IsLocalHomeomorph.toHomeomorphOfIsProperMap`. -/
@[simp, grind =]
theorem toHomeomorphOfIsProperMap_apply [T2Space E] [PathConnectedSpace E]
    [SimplyConnectedSpace X] (hf : IsLocalHomeomorph f) (hp : IsProperMap f) (x : E) :
    hf.toHomeomorphOfIsProperMap hp x = f x :=
  rfl

/-- Right inverse identity for `IsLocalHomeomorph.toHomeomorphOfIsProperMap`. -/
theorem toHomeomorphOfIsProperMap_apply_symm [T2Space E] [PathConnectedSpace E]
    [SimplyConnectedSpace X] (hf : IsLocalHomeomorph f) (hp : IsProperMap f) (y : X) :
    f ((hf.toHomeomorphOfIsProperMap hp).symm y) = y :=
  (hf.toHomeomorphOfIsProperMap hp).apply_symm_apply y

/-- Left inverse identity for `IsLocalHomeomorph.toHomeomorphOfIsProperMap`. -/
@[simp]
theorem toHomeomorphOfIsProperMap_symm_apply [T2Space E] [PathConnectedSpace E]
    [SimplyConnectedSpace X] (hf : IsLocalHomeomorph f) (hp : IsProperMap f) (x : E) :
    (hf.toHomeomorphOfIsProperMap hp).symm (f x) = x :=
  (hf.toHomeomorphOfIsProperMap hp).symm_apply_apply x

/-- A local homeomorphism between topological spaces is a global homeomorphism if and only if it is
bijective. -/
theorem isHomeomorph_iff_bijective (hf : IsLocalHomeomorph f) :
    IsHomeomorph f ↔ Bijective f :=
  ⟨IsHomeomorph.bijective, fun hb ↦ (hf.toHomeomorphOfBijective hb).isHomeomorph⟩

/-- **Ho's theorem (homeomorphism equivalence)**: a local homeomorphism from a Hausdorff
path-connected space to a simply connected space is a global homeomorphism if and only if it is
proper. -/
theorem isHomeomorph_iff_isProperMap [T2Space E] [PathConnectedSpace E] [SimplyConnectedSpace X]
    (hf : IsLocalHomeomorph f) : IsHomeomorph f ↔ IsProperMap f :=
  ⟨IsHomeomorph.isProperMap, fun hp ↦ (hf.toHomeomorphOfIsProperMap hp).isHomeomorph⟩

/-- **Ho's theorem (bijectivity equivalence)**: a local homeomorphism from a Hausdorff
path-connected space to a simply connected space is proper if and only if it is bijective. -/
theorem isProperMap_iff_bijective [T2Space E] [PathConnectedSpace E] [SimplyConnectedSpace X]
    (hf : IsLocalHomeomorph f) : IsProperMap f ↔ Bijective f :=
  hf.isHomeomorph_iff_isProperMap.symm.trans hf.isHomeomorph_iff_bijective

end General

end IsLocalHomeomorph

section EuclideanHo

/-- Euclidean specialization of Ho's theorem: a proper local homeomorphism from a Hausdorff
path-connected space into `EuclideanSpace ℝ (Fin n)` is a global homeomorphism. -/
@[expose] def EuclideanSpace.isLocalHomeomorphToHomeomorphOfIsProperMap
    {E : Type*} [TopologicalSpace E] [T2Space E] [PathConnectedSpace E] {n : ℕ}
    {f : E → EuclideanSpace ℝ (Fin n)} (hf : IsLocalHomeomorph f) (hp : IsProperMap f) :
    E ≃ₜ EuclideanSpace ℝ (Fin n) :=
  hf.toHomeomorphOfIsProperMap hp

/-- Pointwise evaluation of `EuclideanSpace.isLocalHomeomorphToHomeomorphOfIsProperMap`. -/
@[simp, grind =]
theorem EuclideanSpace.isLocalHomeomorphToHomeomorphOfIsProperMap_apply
    {E : Type*} [TopologicalSpace E] [T2Space E] [PathConnectedSpace E] {n : ℕ}
    {f : E → EuclideanSpace ℝ (Fin n)} (hf : IsLocalHomeomorph f) (hp : IsProperMap f) (x : E) :
    EuclideanSpace.isLocalHomeomorphToHomeomorphOfIsProperMap hf hp x = f x :=
  rfl

/-- On `EuclideanSpace ℝ (Fin n)`, a local homeomorphism is proper if and only if it is
bijective. -/
theorem EuclideanSpace.isLocalHomeomorph_isProperMap_iff_bijective {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : IsLocalHomeomorph f) :
    IsProperMap f ↔ Bijective f :=
  hf.isProperMap_iff_bijective

/-- On `EuclideanSpace ℝ (Fin n)`, a local homeomorphism is a global homeomorphism if and only if
it is proper. -/
theorem EuclideanSpace.isLocalHomeomorph_isHomeomorph_iff_isProperMap {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : IsLocalHomeomorph f) :
    IsHomeomorph f ↔ IsProperMap f :=
  hf.isHomeomorph_iff_isProperMap

/-- The real exponential map `Real.exp : ℝ → ℝ` is a local homeomorphism (in fact an open
embedding). -/
theorem isLocalHomeomorph_exp : IsLocalHomeomorph Real.exp :=
  Real.isOpenEmbedding_exp.isLocalHomeomorph

/-- The real exponential map `Real.exp : ℝ → ℝ` is not proper, witnessing that properness cannot
be dropped in Ho's theorem. -/
theorem not_isProperMap_exp : ¬ IsProperMap Real.exp := by
  intro hp
  have hbij := isLocalHomeomorph_exp.isProperMap_iff_bijective.mp hp
  obtain ⟨x, hx⟩ := hbij.2 0
  exact (Real.exp_pos x).ne' hx

/-- Nontrivial positive witness for Ho's theorem on `EuclideanSpace ℝ (Fin (n + 1))`: scalar
multiplication by `2` is a proper local homeomorphism and hence a global homeomorphism. -/
theorem exists_isLocalHomeomorph_isProperMap_nontrivial (n : ℕ) :
    ∃ f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      IsLocalHomeomorph f ∧ IsProperMap f ∧ IsHomeomorph f := by
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
    Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero
  exact ⟨e, e.isLocalHomeomorph, e.isProperMap, e.isHomeomorph⟩

/-- Nontrivial negative witness for Ho's theorem on `ℝ`: `Real.exp : ℝ → ℝ` is a local
homeomorphism that is neither proper nor bijective. -/
theorem exists_isLocalHomeomorph_not_isProperMap_nontrivial :
    ∃ f : ℝ → ℝ, IsLocalHomeomorph f ∧ ¬ IsProperMap f ∧ ¬ Bijective f :=
  ⟨Real.exp, isLocalHomeomorph_exp, not_isProperMap_exp,
    fun h ↦ not_isProperMap_exp (isLocalHomeomorph_exp.isProperMap_iff_bijective.mpr h)⟩

end EuclideanHo

/-! ### 2. Euclidean Jordan–Brouwer Separation and Munkres' Criterion -/

namespace EuclideanSpace

section JordanBrouwer

private def onePointSphereEquiv (n : ℕ) :
    OnePoint (EuclideanSpace ℝ (Fin n)) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  onePointEquivSphereOfFinrankEq (by simp)

private def onePointSphereEmb (n : ℕ) :
    EuclideanSpace ℝ (Fin n) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  onePointSphereEquiv n ∘ (↑)

private lemma isOpenEmbedding_onePointSphereEmb (n : ℕ) :
    IsOpenEmbedding (onePointSphereEmb n) :=
  (onePointSphereEquiv n).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

private def sphereScaleHomeomorph {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere c r where
  toFun x := ⟨c + r • (x : EuclideanSpace ℝ (Fin n)), by
    simp only [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mem_sphere_zero_iff_norm.mp x.property, mul_one]⟩
  invFun y := ⟨r⁻¹ • ((y : EuclideanSpace ℝ (Fin n)) - c), by
    simp only [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
      ← dist_eq_norm, mem_sphere.mp y.property, inv_mul_cancel₀ hr.ne']⟩
  left_inv x := Subtype.ext <| by simp [smul_smul, hr.ne']
  right_inv y := Subtype.ext <| by simp [smul_smul, hr.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma exists_closedBall_compl_open_sphere {n : ℕ} (hn : 1 ≤ n)
    {x₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {O : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hO : IsOpen O) (hx₀ : x₀ ∈ O) :
    ∃ (k : closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      Continuous k ∧ Injective k ∧ x₀ ∉ range k ∧ Oᶜ ⊆ range k := by
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  let es : sphere (0 : EuclideanSpace ℝ (Fin (n - 1 + 1))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    TauCeti.sphereHomeomorphOfFinrankEq (by simp [hn1])
  let x₀' : sphere (0 : EuclideanSpace ℝ (Fin (n - 1 + 1))) 1 := es.symm x₀
  let ψ : OnePoint (Fin (n - 1) → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n - 1 + 1))) 1 :=
    TauCeti.onePointHomeomorphSphere (n - 1) x₀'
  let χ : OnePoint (Fin (n - 1) → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ψ.trans es
  have hχ_infty : χ OnePoint.infty = x₀ := by
    simp [χ, ψ, x₀']
  have hO_nhd : χ ⁻¹' O ∈ 𝓝 (OnePoint.infty : OnePoint (Fin (n - 1) → ℝ)) :=
    (hO.preimage χ.continuous).mem_nhds (by simpa [hχ_infty] using hx₀)
  obtain ⟨K, ⟨_, hKc⟩, hKO⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hO_nhd
  let lp : EuclideanSpace ℝ (Fin (n - 1)) ≃ₜ (Fin (n - 1) → ℝ) :=
    PiLp.homeomorph 2 (fun _ : Fin (n - 1) ↦ ℝ)
  obtain ⟨R, hR⟩ := (hKc.image lp.symm.continuous).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin (n - 1)))
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := zero_lt_one.trans_le (le_max_right R 1)
  have hKR' : lp.symm '' K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) R' :=
    hR.trans (closedBall_subset_closedBall (le_max_left R 1))
  let k : closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun u ↦ χ ((lp (R' • (u : EuclideanSpace ℝ (Fin (n - 1)))) : Fin (n - 1) → ℝ) :
      OnePoint (Fin (n - 1) → ℝ))
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · have hsm : Continuous (fun u : closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
        R' • (u : EuclideanSpace ℝ (Fin (n - 1)))) :=
      (continuous_const_smul R').comp continuous_subtypeVal
    exact χ.continuous.comp (OnePoint.continuous_coe.comp (lp.continuous.comp hsm))
  · intro u v huv
    have h1 := OnePoint.coe_injective (χ.injective huv)
    have h2 := lp.injective h1
    exact Subtype.ext (smul_right_injective (EuclideanSpace ℝ (Fin (n - 1))) hR'_pos.ne' h2)
  · rintro ⟨u, hu⟩
    rw [← hχ_infty] at hu
    exact OnePoint.coe_ne_infty _ (χ.injective hu)
  · intro z hz
    have hz_ne : z ≠ x₀ := fun h ↦ hz (h ▸ hx₀)
    obtain ⟨w, hw⟩ := χ.surjective z
    cases w with
    | infty => exact (hz_ne (by rw [← hw, hχ_infty])).elim
    | coe v =>
      have hvK : v ∈ K := by
        by_contra hv
        have : χ (v : OnePoint (Fin (n - 1) → ℝ)) ∈ O := hKO (Or.inl ⟨v, hv, rfl⟩)
        exact hz (hw ▸ this)
      have hvR' : lp.symm v ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) R' :=
        hKR' ⟨v, hvK, rfl⟩
      let u₀ : EuclideanSpace ℝ (Fin (n - 1)) := R'⁻¹ • lp.symm v
      have hu₀ : u₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR'_pos]
        calc R'⁻¹ * ‖lp.symm v‖ ≤ R'⁻¹ * R' :=
              mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hvR')
                (inv_nonneg.mpr hR'_pos.le)
          _ = 1 := inv_mul_cancel₀ hR'_pos.ne'
      refine ⟨⟨u₀, hu₀⟩, ?_⟩
      change χ ((lp (R' • (R'⁻¹ • lp.symm v)) : Fin (n - 1) → ℝ) : OnePoint _) = z
      rw [smul_smul, mul_inv_cancel₀ hR'_pos.ne', one_smul, lp.apply_symm_apply, hw]

private lemma range_sphere_subset_closure_component {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) {h : sphere c r → EuclideanSpace ℝ (Fin n)} (hc : Continuous h) (hi : Injective h)
    {q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hqA : q ∈ (onePointSphereEmb n '' range h)ᶜ) :
    onePointSphereEmb n '' range h ⊆
      closure (connectedComponentIn (onePointSphereEmb n '' range h)ᶜ q) := by
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty (sphere c r) := ⟨fun x ↦ by
      have hx := mem_sphere.mp x.property
      rw [Subsingleton.elim x.val c, dist_self] at hx
      exact hr.ne hx⟩
    simp [range_eq_empty]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    let j := onePointSphereEmb n
    let Φ := onePointSphereEquiv n
    have hj_open : IsOpenEmbedding j := isOpenEmbedding_onePointSphereEmb n
    let e_scale := sphereScaleHomeomorph c hr
    let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
      j ∘ h ∘ e_scale
    have hg_cont : Continuous g := hj_open.continuous.comp (hc.comp e_scale.continuous)
    have hg_inj : Injective g := hj_open.injective.comp (hi.comp e_scale.injective)
    have hg_range : range g = j '' range h := by
      rw [range_comp, range_comp, e_scale.range_coe, image_univ]
    have hjS_closed : IsClosed (j '' range h) :=
      (isCompact_range hc).image hj_open.continuous |>.isClosed
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [_root_.mem_closure_iff]
    intro W hW hxW
    let x₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := e_scale.symm x
    have hx₀_eq : g x₀ = j (h x) := by simp [g, x₀]
    let O : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := g ⁻¹' W
    have hO : IsOpen O := hW.preimage hg_cont
    have hx₀O : x₀ ∈ O := by simpa [O, hx₀_eq] using hxW
    obtain ⟨k, hk_cont, hk_inj, hxk, hOk⟩ := exists_closedBall_compl_open_sphere hn1 hO hx₀O
    have hgk_pc : IsPathConnected (range (g ∘ k))ᶜ := by
      refine TauCeti.isPathConnected_sphere_compl_range_closedBall
        (hg_cont.comp hk_cont) (hg_inj.comp hk_inj) ⟨Φ OnePoint.infty, ?_⟩
      rintro ⟨u, hu⟩
      exact OnePoint.coe_ne_infty _ (Φ.injective hu)
    have hxj_mem : j (h x) ∈ (range (g ∘ k))ᶜ := by
      rintro ⟨u, hu⟩
      rw [← hx₀_eq] at hu
      exact hxk ⟨u, hg_inj hu⟩
    have hq_mem : q ∈ (range (g ∘ k))ᶜ := fun hqgk ↦
      hqA (by rw [← hg_range]; exact range_comp_subset_range k g hqgk)
    obtain ⟨γ, hγ⟩ := hgk_pc.joinedIn _ hxj_mem _ hq_mem
    let T : Set unitInterval := {t | γ t ∈ j '' range h}
    have hT_closed : IsClosed T := hjS_closed.preimage γ.continuous
    have h0T : (0 : unitInterval) ∈ T := by
      change γ 0 ∈ j '' range h
      rw [γ.source]
      exact ⟨h x, mem_range_self x, rfl⟩
    have h1T : (1 : unitInterval) ∉ T := by
      change γ 1 ∉ j '' range h
      rw [γ.target]
      exact hqA
    let t₀ : unitInterval := sSup T
    have ht₀_mem : t₀ ∈ T := hT_closed.csSup_mem ⟨0, h0T⟩ (OrderTop.bddAbove T)
    have ht₀_ne : t₀ ≠ 1 := fun h_eq ↦ h1T (h_eq ▸ ht₀_mem)
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne unitInterval.le_one' ht₀_ne
    have hIoc_sub : (γ '' Ioc t₀ 1) ⊆ connectedComponentIn (j '' range h)ᶜ q := by
      have hIoc_A : (γ '' Ioc t₀ 1) ⊆ (j '' range h)ᶜ := by
        rintro _ ⟨t, ht, rfl⟩ htS
        exact ht.1.not_ge (le_csSup (OrderTop.bddAbove T) htS)
      have hIoc_pc : IsPreconnected (γ '' Ioc t₀ 1) :=
        isPreconnected_Ioc.image γ γ.continuous.continuousOn
      have h1_mem : q ∈ γ '' Ioc t₀ 1 := ⟨1, ⟨ht₀_lt, le_rfl⟩, γ.target⟩
      exact hIoc_pc.subset_connectedComponentIn h1_mem hIoc_A
    have ht₀_W : γ t₀ ∈ W := by
      have hy_g : γ t₀ ∈ range g := hg_range ▸ ht₀_mem
      obtain ⟨u, hu⟩ := hy_g
      have huO : u ∈ O := by
        by_contra huO
        obtain ⟨v, hv⟩ := hOk huO
        exact (hγ t₀) ⟨v, by simpa [Function.comp_apply, hv] using hu⟩
      exact hu ▸ huO
    have ht₀_sub_lt : (0 : ℝ) < 1 - (t₀ : ℝ) := sub_pos.mpr ht₀_lt
    let s : ℕ → unitInterval := fun m ↦ ⟨(t₀ : ℝ) + (1 - (t₀ : ℝ)) / ((m : ℝ) + 2), by
      have hm : (1 : ℝ) ≤ (m : ℝ) + 2 := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      constructor
      · exact add_nonneg unitInterval.nonneg' (div_nonneg ht₀_sub_lt.le (by positivity))
      · have hd : (1 - (t₀ : ℝ)) / ((m : ℝ) + 2) ≤ 1 - (t₀ : ℝ) :=
          div_le_self ht₀_sub_lt.le hm
        exact add_le_of_le_sub_left hd⟩
    have hs_tendsto : Tendsto s atTop (𝓝 t₀) := by
      rw [tendsto_subtype_rng]
      have h0 : Tendsto (fun m : ℕ ↦ (1 - (t₀ : ℝ)) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    have h_ev : ∀ᶠ m in atTop, γ (s m) ∈ W :=
      (γ.continuous.continuousAt.tendsto.comp hs_tendsto).eventually (hW.mem_nhds ht₀_W)
    obtain ⟨m, hmW⟩ := h_ev.exists
    refine ⟨γ (s m), hmW, hIoc_sub ⟨s m, ?_, rfl⟩⟩
    refine ⟨?_, unitInterval.le_one'⟩
    change (t₀ : ℝ) < (t₀ : ℝ) + (1 - (t₀ : ℝ)) / ((m : ℝ) + 2)
    exact lt_add_of_pos_right _ (div_pos ht₀_sub_lt (by positivity))

/-- One-point compactification `ℝⁿ ↪ Sⁿ` and the two complementary components of `j '' range h`
in `Sⁿ`, together with the identification of `j ⁻¹' D_S` as
`TauCeti.filledHull (range h) \ range h`. -/
private lemma onePoint_sphere_compl_decomposition {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) {h : sphere c r → EuclideanSpace ℝ (Fin n)}
    (hc : Continuous h) (hi : Injective h) :
    let Φ := onePointSphereEquiv n
    let j := onePointSphereEmb n
    let A : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := (j '' range h)ᶜ
    let U : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      connectedComponentIn A (Φ OnePoint.infty)
    ∃ D : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      D.Nonempty ∧ IsOpen A ∧ IsOpen U ∧ IsOpen D ∧
      IsPathConnected U ∧ IsPathConnected D ∧
      Disjoint D U ∧ D ∪ U = A ∧
      Φ OnePoint.infty ∈ U ∧ D ⊆ range j ∧
      j ⁻¹' D = TauCeti.filledHull (range h) \ range h ∧
      (∀ C : Set (EuclideanSpace ℝ (Fin n)),
        (∃ y ∈ (range h)ᶜ, C = connectedComponentIn (range h)ᶜ y) →
        Bornology.IsBounded C → C = TauCeti.filledHull (range h) \ range h) ∧
      j '' range h ⊆ closure U ∧ j '' range h ⊆ closure D := by
  intro Φ j A U
  have hj_open : IsOpenEmbedding j := isOpenEmbedding_onePointSphereEmb n
  have hS_comp : IsCompact (range h) := isCompact_range hc
  have hjS_comp : IsCompact (j '' range h) := hS_comp.image hj_open.continuous
  have hA_open : IsOpen A := hjS_comp.isClosed.isOpen_compl
  have hinfty_A : Φ OnePoint.infty ∈ A := by
    rintro ⟨y, _, hy⟩
    exact OnePoint.coe_ne_infty y (Φ.injective hy)
  let e_scale := sphereScaleHomeomorph c hr
  let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    j ∘ h ∘ e_scale
  have hg_cont : Continuous g := hj_open.continuous.comp (hc.comp e_scale.continuous)
  have hg_inj : Injective g := hj_open.injective.comp (hi.comp e_scale.injective)
  have hg_range : range g = j '' range h := by
    rw [range_comp, range_comp, e_scale.range_coe, image_univ]
  have hcard : Nat.card (ConnectedComponents ↥A) = 2 := by
    have hcard_g := TauCeti.natCard_connectedComponents_sphere_compl_range_eq_two
      (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin (n + 1)))
      (by simp) hg_cont hg_inj
    rwa [hg_range] at hcard_g
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n))
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hU_open : IsOpen U := hA_open.connectedComponentIn
  have hU_pc : IsPathConnected U :=
    (hU_open.isConnected_iff_isPathConnected).mp (isConnected_connectedComponentIn_iff.mpr hinfty_A)
  have hinfty_U : Φ OnePoint.infty ∈ U := mem_connectedComponentIn hinfty_A
  let cU : ConnectedComponents ↥A := ConnectedComponents.mk ⟨Φ OnePoint.infty, hinfty_A⟩
  obtain ⟨cD, hcD_ne, hcD_uniq⟩ := (Nat.card_eq_two_iff' cU).mp hcard
  obtain ⟨⟨d₀, hd₀A⟩, hd₀_eq⟩ := ConnectedComponents.surjective_coe cD
  let D : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := connectedComponentIn A d₀
  have hD_open : IsOpen D := hA_open.connectedComponentIn
  have hD_ne : D.Nonempty := ⟨d₀, mem_connectedComponentIn hd₀A⟩
  have hD_pc : IsPathConnected D :=
    (hD_open.isConnected_iff_isPathConnected).mp (isConnected_connectedComponentIn_iff.mpr hd₀A)
  have hDU_disj : Disjoint D U := by
    rw [disjoint_left]
    intro z hzD hzU
    have hzU' : z ∈ connectedComponentIn A (Φ OnePoint.infty) := hzU
    apply hcD_ne
    rw [← hd₀_eq, ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hd₀A hinfty_A]
    exact (connectedComponentIn_eq hzD).trans (connectedComponentIn_eq hzU').symm
  have hDU_eq : D ∪ U = A := by
    refine Subset.antisymm (union_subset (connectedComponentIn_subset A d₀)
      (connectedComponentIn_subset A _)) fun z hzA ↦ ?_
    let cz : ConnectedComponents ↥A := ConnectedComponents.mk ⟨z, hzA⟩
    by_cases hcz : cz = cU
    · right
      have hcc := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hzA hinfty_A).mp hcz
      simpa [U, hcc] using mem_connectedComponentIn hzA
    · left
      have hcc := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hzA hd₀A).mp
        ((hcD_uniq cz hcz).trans hd₀_eq.symm)
      simpa [D, hcc] using mem_connectedComponentIn hzA
  have hD_sub_range : D ⊆ range j := by
    intro z hzD
    have hz_ne : z ≠ Φ OnePoint.infty := fun h_eq ↦
      hDU_disj.notMem_of_mem_left (h_eq ▸ hzD) hinfty_U
    obtain ⟨w, rfl⟩ := Φ.surjective z
    cases w with
    | infty => exact (hz_ne rfl).elim
    | coe x => exact ⟨x, rfl⟩
  have huniq_comp : ∀ C K_cl : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      C.Nonempty → IsPreconnected C → IsOpen C → IsClosed K_cl → K_cl ∩ A = C →
      C ⊆ A → Φ OnePoint.infty ∉ C → C = D := by
    intro C K_cl hC_ne hC_pc hC_open hK_closed hKA hCA hC_infty
    have h_cover : A ⊆ C ∪ K_clᶜ := fun a ha ↦ by
      by_cases haK : a ∈ K_cl
      · exact Or.inl (hKA ▸ ⟨haK, ha⟩)
      · exact Or.inr haK
    have hCK_disj : Disjoint C K_clᶜ := by
      rw [disjoint_compl_right_iff_subset, ← hKA]
      exact inter_subset_left
    have hU_not_C : ¬ U ⊆ C := fun hUC ↦ hC_infty (hUC hinfty_U)
    have hU_compl : U ⊆ K_clᶜ :=
      (hU_pc.isConnected.isPreconnected.subset_or_subset hC_open hK_closed.isOpen_compl hCK_disj
        ((connectedComponentIn_subset A _).trans h_cover)).resolve_left hU_not_C
    obtain ⟨z, hzC⟩ := hC_ne
    have hzA : z ∈ A := hCA hzC
    have hzD : z ∈ D := (hDU_eq ▸ hzA).resolve_right fun hzU ↦
      (hCK_disj.notMem_of_mem_left hzC) (hU_compl hzU)
    have hCD : C ⊆ D := by
      have hsub := hC_pc.subset_connectedComponentIn hzC hCA
      exact hsub.trans (connectedComponentIn_eq hzD).symm.le
    have hDC : D ⊆ C := by
      rcases hD_pc.isConnected.isPreconnected.subset_or_subset hC_open hK_closed.isOpen_compl
        hCK_disj ((connectedComponentIn_subset A d₀).trans h_cover) with h_sub | h_sub
      · exact h_sub
      · exact False.elim ((hCK_disj.notMem_of_mem_left hzC) (h_sub (hCD hzC)))
    exact Subset.antisymm hCD hDC
  let D₀ : Set (EuclideanSpace ℝ (Fin n)) := j ⁻¹' D
  have hjD₀ : j '' D₀ = D := image_preimage_eq_iff.mpr hD_sub_range
  have hD₀_pc : IsPathConnected D₀ :=
    (hj_open.isInducing.isPathConnected_iff (F := D₀)).mpr (by rw [hjD₀]; exact hD_pc)
  have hD₀_disj : Disjoint D₀ (range h) := by
    rw [disjoint_left]
    intro x hxD hxS
    exact ((hDU_eq ▸ Or.inl hxD : j x ∈ A)) ⟨x, hxS, rfl⟩
  have hD₀_bdd : Bornology.IsBounded D₀ := by
    have hK : IsCompact (closure D) := isClosed_closure.isCompact
    have hK_sub : closure D ⊆ range j := by
      intro z hz
      have hz_ne : z ≠ Φ OnePoint.infty := by
        intro h_eq
        subst h_eq
        obtain ⟨w, hwW, hwD⟩ := _root_.mem_closure_iff.mp hz _ hU_open hinfty_U
        exact hDU_disj.notMem_of_mem_left hwD hwW
      obtain ⟨w, rfl⟩ := Φ.surjective z
      cases w with
      | infty => exact (hz_ne rfl).elim
      | coe x => exact ⟨x, rfl⟩
    have hK_pre : IsCompact (j ⁻¹' closure D) :=
      (hj_open.isEmbedding.isCompact_iff (s := j ⁻¹' closure D)).mpr
        (by rw [image_preimage_eq_iff.mpr hK_sub]; exact hK)
    exact hK_pre.isBounded.subset (preimage_mono subset_closure)
  have hC_eq_D₀ : ∀ C : Set (EuclideanSpace ℝ (Fin n)),
      (∃ y ∈ (range h)ᶜ, C = connectedComponentIn (range h)ᶜ y) →
      Bornology.IsBounded C → C = D₀ := by
    intro C ⟨y, hyS, hCy⟩ hCbdd
    subst hCy
    have hC_ne : (connectedComponentIn (range h)ᶜ y).Nonempty := ⟨y, mem_connectedComponentIn hyS⟩
    have hC_pc : IsPreconnected (connectedComponentIn (range h)ᶜ y) :=
      isPreconnected_connectedComponentIn
    have hS_closed : IsClosed (range h) := hS_comp.isClosed
    have hC_open : IsOpen (connectedComponentIn (range h)ᶜ y) :=
      hS_closed.isOpen_compl.connectedComponentIn
    have hC_closed_compl : closure (connectedComponentIn (range h)ᶜ y) ∩ (range h)ᶜ =
        connectedComponentIn (range h)ᶜ y := by
      refine Subset.antisymm (fun x hx ↦ ?_)
        (subset_inter subset_closure (connectedComponentIn_subset _ _))
      by_contra hxC
      have hfr : x ∈ frontier (connectedComponentIn (range h)ᶜ y) :=
        ⟨hx.1, by rwa [hC_open.interior_eq]⟩
      exact TauCeti.frontier_connectedComponentIn_subset_compl hS_closed.isOpen_compl y hfr hx.2
    have hjC_eq : j '' connectedComponentIn (range h)ᶜ y = D := by
      refine huniq_comp (j '' connectedComponentIn (range h)ᶜ y)
        (j '' closure (connectedComponentIn (range h)ᶜ y)) (hC_ne.image j)
        (hC_pc.image j hj_open.continuous.continuousOn) (hj_open.isOpenMap _ hC_open)
        ((hCbdd.isCompact_closure.image hj_open.continuous).isClosed) ?_ ?_ ?_
      · ext z
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hzA⟩
          refine ⟨x, ?_, rfl⟩
          rw [← hC_closed_compl]
          exact ⟨hx, fun hxS ↦ hzA ⟨x, hxS, rfl⟩⟩
        · rintro ⟨x, hx, rfl⟩
          refine ⟨⟨x, subset_closure hx, rfl⟩, fun ⟨x', hx', hxx'⟩ ↦ ?_⟩
          rw [hj_open.injective hxx'] at hx'
          exact connectedComponentIn_subset (range h)ᶜ y hx hx'
      · rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
        rw [hj_open.injective hxx'] at hx'
        exact connectedComponentIn_subset (range h)ᶜ y hx hx'
      · rintro ⟨x, _, hx⟩
        exact OnePoint.coe_ne_infty x (Φ.injective hx)
    rw [← preimage_image_eq (connectedComponentIn (range h)ᶜ y) hj_open.injective, hjC_eq]
  have hD₀_eq_hull : D₀ = TauCeti.filledHull (range h) \ range h := by
    refine Subset.antisymm (fun x hxD₀ ↦ ⟨?_, fun hxS ↦ hD₀_disj.notMem_of_mem_left hxD₀ hxS⟩)
      fun x ⟨hx_hull, hxS⟩ ↦ ?_
    · rw [TauCeti.mem_filledHull_iff]
      have hcomp_sub_A : j '' connectedComponentIn (range h)ᶜ x ⊆ A := by
        rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz'⟩
        rw [hj_open.injective hzz'] at hz'
        exact connectedComponentIn_subset (range h)ᶜ x hz hz'
      have hx_mem : x ∈ (range h)ᶜ := disjoint_left.mp hD₀_disj hxD₀
      have hj_sub_D : j '' connectedComponentIn (range h)ᶜ x ⊆ D := by
        have hsub := (isPreconnected_connectedComponentIn.image j
          hj_open.continuous.continuousOn).subset_connectedComponentIn
          ⟨x, mem_connectedComponentIn hx_mem, rfl⟩ hcomp_sub_A
        exact hsub.trans (connectedComponentIn_eq hxD₀).symm.le
      have hcomp_sub_D₀ : connectedComponentIn (range h)ᶜ x ⊆ D₀ := fun z hz ↦
        hj_sub_D ⟨z, hz, rfl⟩
      exact hD₀_bdd.subset hcomp_sub_D₀
    · have hCx := hC_eq_D₀ (connectedComponentIn (range h)ᶜ x) ⟨x, hxS, rfl⟩
        (TauCeti.mem_filledHull_iff.mp hx_hull)
      exact hCx ▸ mem_connectedComponentIn hxS
  exact ⟨D, hD_ne, hA_open, hU_open, hD_open, hU_pc, hD_pc, hDU_disj, hDU_eq,
    hinfty_U, hD_sub_range, hD₀_eq_hull, fun C hC hCbdd ↦ (hC_eq_D₀ C hC hCbdd).trans hD₀_eq_hull,
    range_sphere_subset_closure_component hr hc hi hinfty_A,
    range_sphere_subset_closure_component hr hc hi hd₀A⟩

/-- The bounded complementary region `TauCeti.filledHull (Set.range h) \ Set.range h` of an
embedded sphere `h : Metric.sphere c r → EuclideanSpace ℝ (Fin n)` (`0 < r`) is open. -/
theorem isOpen_filledHull_sdiff_range_sphere {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {h : sphere c r → EuclideanSpace ℝ (Fin n)} (hc : Continuous h) :
    IsOpen (TauCeti.filledHull (range h) \ range h) :=
  (isCompact_range hc).isClosed.isOpen_filledHull_sdiff

/-- The bounded complementary region `TauCeti.filledHull (Set.range h) \ Set.range h` of an
embedded sphere `h : Metric.sphere c r → EuclideanSpace ℝ (Fin n)` (`0 < r`) is bounded. -/
theorem isBounded_filledHull_sdiff_range_sphere {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {h : sphere c r → EuclideanSpace ℝ (Fin n)} (hc : Continuous h) :
    Bornology.IsBounded (TauCeti.filledHull (range h) \ range h) :=
  (TauCeti.isBounded_filledHull.mpr (isCompact_range hc).isBounded).subset sdiff_subset

/-- **Euclidean Jordan–Brouwer bounded component (connectedness)**: the bounded complementary
region `TauCeti.filledHull (Set.range h) \ Set.range h` of an embedded sphere
`h : Metric.sphere c r → EuclideanSpace ℝ (Fin n)` (`0 < r`) is path-connected and nonempty. -/
theorem isPathConnected_filledHull_sdiff_range_sphere {n : ℕ} {c : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (hr : 0 < r) {h : sphere c r → EuclideanSpace ℝ (Fin n)} (hc : Continuous h)
    (hi : Injective h) : IsPathConnected (TauCeti.filledHull (range h) \ range h) := by
  obtain ⟨D_S, -, -, -, -, -, hD_pc, -, -, -, hD_sub, hD_eq, -, -, -⟩ :=
    onePoint_sphere_compl_decomposition hr hc hi
  have hj_open : IsOpenEmbedding (onePointSphereEmb n) := isOpenEmbedding_onePointSphereEmb n
  exact (hj_open.isInducing.isPathConnected_iff
    (F := TauCeti.filledHull (range h) \ range h)).mpr <| by
    rw [← hD_eq, image_preimage_eq_iff.mpr hD_sub]; exact hD_pc

/-- **Euclidean Jordan–Brouwer bounded component (connected form)**: `TauCeti.filledHull
(Set.range h) \ Set.range h` is connected. -/
theorem isConnected_filledHull_sdiff_range_sphere {n : ℕ} {c : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (hr : 0 < r) {h : sphere c r → EuclideanSpace ℝ (Fin n)} (hc : Continuous h)
    (hi : Injective h) : IsConnected (TauCeti.filledHull (range h) \ range h) :=
  (isPathConnected_filledHull_sdiff_range_sphere hr hc hi).isConnected

/-- **Euclidean Jordan–Brouwer uniqueness of the bounded component**: every bounded connected
component of `(Set.range h)ᶜ` coincides with `TauCeti.filledHull (Set.range h) \ Set.range h`. -/
theorem connectedComponentIn_compl_range_sphere_eq_filledHull_sdiff {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {h : sphere c r → EuclideanSpace ℝ (Fin n)} (hc : Continuous h) (hi : Injective h)
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : ∃ y ∈ (range h)ᶜ, D = connectedComponentIn (range h)ᶜ y)
    (hDbdd : Bornology.IsBounded D) :
    D = TauCeti.filledHull (range h) \ range h :=
  (onePoint_sphere_compl_decomposition hr hc hi).choose_spec.2.2.2.2.2.2.2.2.2.2.2.1 D hD hDbdd

/-- **Euclidean Jordan–Brouwer separation**: the complement of an embedded sphere
`h : Metric.sphere c r → EuclideanSpace ℝ (Fin n)` (`0 < r`) has a unique bounded connected
component. -/
theorem existsUnique_bounded_connectedComponentIn_compl_range_sphere {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {h : sphere c r → EuclideanSpace ℝ (Fin n)} (hc : Continuous h) (hi : Injective h) :
    ∃! D : Set (EuclideanSpace ℝ (Fin n)),
      (∃ y ∈ (range h)ᶜ, D = connectedComponentIn (range h)ᶜ y) ∧ Bornology.IsBounded D := by
  have hconn := isConnected_filledHull_sdiff_range_sphere hr hc hi
  obtain ⟨y, hy⟩ := hconn.nonempty
  refine ⟨TauCeti.filledHull (range h) \ range h, ⟨⟨y, hy.2, ?_⟩,
    isBounded_filledHull_sdiff_range_sphere hc⟩, fun D ⟨hD, hDbdd⟩ ↦
      connectedComponentIn_compl_range_sphere_eq_filledHull_sdiff hr hc hi hD hDbdd⟩
  refine Subset.antisymm (hconn.isPreconnected.subset_connectedComponentIn hy
    (fun z hz ↦ hz.2)) (fun z hz ↦ ?_)
  exact ⟨(TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hz).mpr hy.1,
    connectedComponentIn_subset (range h)ᶜ y hz⟩

/-- **Euclidean Jordan–Brouwer frontier**: the frontier of the unique bounded complementary
component of an embedded sphere `h : Metric.sphere c r → EuclideanSpace ℝ (Fin n)` (`0 < r`) is
`Set.range h`. -/
theorem frontier_filledHull_sdiff_range_sphere {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) {h : sphere c r → EuclideanSpace ℝ (Fin n)} (hc : Continuous h)
    (hi : Injective h) :
    frontier (TauCeti.filledHull (range h) \ range h) = range h := by
  refine Subset.antisymm ((isCompact_range hc).isClosed.frontier_filledHull_sdiff_subset) ?_
  obtain ⟨D_S, -, -, -, -, -, -, -, -, -, -, hD_eq, -, -, hjS_closureD⟩ :=
    onePoint_sphere_compl_decomposition hr hc hi
  have hj_open : IsOpenEmbedding (onePointSphereEmb n) := isOpenEmbedding_onePointSphereEmb n
  intro p hp
  refine ⟨?_, fun hp_int ↦ ?_⟩
  · rw [_root_.mem_closure_iff]
    intro W hW hpW
    have hp_cl : onePointSphereEmb n p ∈ closure D_S := hjS_closureD ⟨p, hp, rfl⟩
    obtain ⟨z, hzW, hzD⟩ :=
      _root_.mem_closure_iff.mp hp_cl _ (hj_open.isOpenMap W hW) ⟨p, hpW, rfl⟩
    obtain ⟨x, hxW, rfl⟩ := hzW
    exact ⟨x, hxW, hD_eq ▸ hzD⟩
  · exact (interior_subset hp_int).2 hp

end JordanBrouwer

section Munkres

private lemma continuous_inj_sphere_restrict {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f (closedBall c r)) (hf_sphere : InjOn f (sphere c r)) :
    Continuous (fun x : sphere c r ↦ f x) ∧ Injective (fun x : sphere c r ↦ f x) ∧
      range (fun x : sphere c r ↦ f x) = f '' sphere c r :=
  ⟨hf_cont.comp_continuous continuous_subtypeVal (fun x ↦ sphere_subset_closedBall x.property),
   fun x y hxy ↦ Subtype.ext (hf_sphere x.property y.property hxy),
   (image_eq_range f (sphere c r)).symm⟩

private lemma isOpen_of_compl_sphere_component {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f (closedBall c r)) (hf_sphere : InjOn f (sphere c r))
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : ∃ y ∈ (f '' sphere c r)ᶜ, D = connectedComponentIn (f '' sphere c r)ᶜ y)
    (hDbdd : Bornology.IsBounded D) : IsOpen D := by
  obtain ⟨hc, hi, hrange⟩ := continuous_inj_sphere_restrict hf_cont hf_sphere
  have hD_eq := connectedComponentIn_compl_range_sphere_eq_filledHull_sdiff hr hc hi
    (hrange ▸ hD) hDbdd
  rw [hD_eq, hrange]
  have ho := isOpen_filledHull_sdiff_range_sphere hc
  rwa [hrange] at ho

private lemma image_ball_subset_filledHull_sdiff {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f (closedBall c r)) (hf_sphere : InjOn f (sphere c r))
    (hf_loc : IsLocalHomeomorph ((ball c r).domRestrict f)) :
    f '' ball c r ⊆ TauCeti.filledHull (f '' sphere c r) \ f '' sphere c r := by
  let h : sphere c r → EuclideanSpace ℝ (Fin n) := fun x ↦ f x
  obtain ⟨hc, hi, hrange⟩ := continuous_inj_sphere_restrict hf_cont hf_sphere
  rw [← hrange]
  let Φ := onePointSphereEquiv n
  let j := onePointSphereEmb n
  let U_S := connectedComponentIn (j '' range h)ᶜ (Φ OnePoint.infty)
  obtain ⟨D_S, -, -, -, -, hU_pc, -, -, hDU_eq, hinfty_U, -, hD_eq, -, hjS_closureU, -⟩ :=
    onePoint_sphere_compl_decomposition hr hc hi
  have hj_open : IsOpenEmbedding j := isOpenEmbedding_onePointSphereEmb n
  have hball_open : IsOpen (f '' ball c r) := by
    have heq : f '' ball c r = range ((ball c r).domRestrict f) := by
      ext y; simp
    rw [heq]
    exact hf_loc.isOpenMap.isOpen_range
  have hj_ball_open : IsOpen (j '' (f '' ball c r)) := hj_open.isOpenMap _ hball_open
  have hj_closedBall_comp : IsCompact (j '' (f '' closedBall c r)) :=
    ((isCompact_closedBall c r).image_of_continuousOn hf_cont).image hj_open.continuous
  have h_frontier : frontier (j '' (f '' closedBall c r)) ⊆ j '' range h := by
    rintro z ⟨hz_cl, hz_nint⟩
    have hz_mem : z ∈ j '' (f '' closedBall c r) := hj_closedBall_comp.isClosed.closure_subset hz_cl
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hz_mem
    by_cases hxb : x ∈ ball c r
    · have hz_mem_ball : j (f x) ∈ interior (j '' (f '' ball c r)) := by
        rw [hj_ball_open.interior_eq]
        exact ⟨f x, ⟨x, hxb, rfl⟩, rfl⟩
      exact (hz_nint (interior_mono (image_mono (image_mono ball_subset_closedBall))
        hz_mem_ball)).elim
    · have hxs : x ∈ sphere c r := by
        rw [← closedBall_sdiff_ball]
        exact ⟨hx, hxb⟩
      exact ⟨f x, ⟨⟨x, hxs⟩, rfl⟩, rfl⟩
  have h_disj_U : Disjoint (j '' (f '' closedBall c r)) U_S := by
    rw [disjoint_left]
    intro z hz_cb hzU
    have hinfty_not : Φ OnePoint.infty ∉ j '' (f '' closedBall c r) := by
      rintro ⟨y, _, hy⟩
      exact OnePoint.coe_ne_infty y (Φ.injective hy)
    obtain ⟨w, hwU, hwfr⟩ := hU_pc.isConnected.isPreconnected.inter_frontier_nonempty
      ⟨z, hzU, hz_cb⟩ ⟨Φ OnePoint.infty, hinfty_U, hinfty_not⟩
    have hwA : w ∈ (j '' range h)ᶜ := connectedComponentIn_subset _ _ hwU
    exact hwA (h_frontier hwfr)
  intro y hy
  have hy_nU : j y ∉ U_S :=
    disjoint_left.mp h_disj_U (mem_image_of_mem j (image_mono ball_subset_closedBall hy))
  by_contra hyD
  rw [← hD_eq] at hyD
  have hy_nD : j y ∉ D_S := hyD
  have hy_nA : j y ∉ (j '' range h)ᶜ := fun hyA ↦
    (hDU_eq ▸ hyA).elim hy_nD hy_nU
  rw [Set.notMem_compl_iff] at hy_nA
  obtain ⟨z, hz_ball, hzU⟩ := _root_.mem_closure_iff.mp (hjS_closureU hy_nA) _
    hj_ball_open (mem_image_of_mem j hy)
  exact disjoint_left.mp h_disj_U (image_mono (image_mono ball_subset_closedBall) hz_ball) hzU

private lemma isProperMap_ball_restrict_of_disjoint_sphere {n : ℕ} {c : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_open : IsOpen D)
    (hD_disj : Disjoint D (f '' sphere c r))
    (hf_cont : ContinuousOn f (closedBall c r))
    (hsub : f '' ball c r ⊆ D)
    (hg_cont : Continuous (fun x : ball c r ↦ (⟨f x, hsub ⟨x.val, x.property, rfl⟩⟩ : D))) :
    IsProperMap (fun x : ball c r ↦ (⟨f x, hsub ⟨x.val, x.property, rfl⟩⟩ : D)) := by
  let g : ball c r → D := fun x ↦ ⟨f x, hsub ⟨x.val, x.property, rfl⟩⟩
  have : LocallyCompactSpace D := hD_open.locallyCompactSpace
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hg_cont, fun K hK ↦ ?_⟩
  let K' : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' K
  have hK'_closed : IsClosed K' := (hK.image continuous_subtypeVal).isClosed
  let C : Set (EuclideanSpace ℝ (Fin n)) := closedBall c r ∩ f ⁻¹' K'
  have hC_comp : IsCompact C := (isCompact_closedBall c r).of_isClosed_subset
    (hf_cont.preimage_isClosed_of_isClosed isClosed_closedBall hK'_closed) inter_subset_left
  have hC_sub : C ⊆ ball c r := by
    rintro x ⟨hx_cb, y, -, hy⟩
    by_contra hx_nb
    have hx_s : x ∈ sphere c r := by
      rw [← closedBall_sdiff_ball]
      exact ⟨hx_cb, hx_nb⟩
    exact hD_disj.notMem_of_mem_left y.property ⟨x, hx_s, hy.symm⟩
  have himg : Subtype.val '' (g ⁻¹' K) = C := by
    ext x
    constructor
    · rintro ⟨⟨x, hx_b⟩, hx_gK, rfl⟩
      exact ⟨ball_subset_closedBall hx_b, ⟨g ⟨x, hx_b⟩, hx_gK, rfl⟩⟩
    · rintro ⟨hx_cb, y, hyK, hy⟩
      have hx_b : x ∈ ball c r := hC_sub ⟨hx_cb, ⟨y, hyK, hy⟩⟩
      refine ⟨⟨x, hx_b⟩, ?_, rfl⟩
      have hgy : g ⟨x, hx_b⟩ = y := Subtype.ext hy.symm
      rw [mem_preimage, hgy]
      exact hyK
  exact (IsEmbedding.subtypeVal.isCompact_iff (s := g ⁻¹' K)).mpr (by rw [himg]; exact hC_comp)

private lemma bijective_ball_to_comp {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f (closedBall c r))
    (hf_loc : IsLocalHomeomorph ((ball c r).domRestrict f))
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_open : IsOpen D)
    (hD_disj : Disjoint D (f '' sphere c r)) (hsub : f '' ball c r ⊆ D)
    [SimplyConnectedSpace D] :
    IsLocalHomeomorph (fun x : ball c r ↦ (⟨f x, hsub ⟨x.val, x.property, rfl⟩⟩ : D)) ∧
      Bijective (fun x : ball c r ↦ (⟨f x, hsub ⟨x.val, x.property, rfl⟩⟩ : D)) := by
  let g : ball c r → D := fun x ↦ ⟨f x, hsub ⟨x.val, x.property, rfl⟩⟩
  have hg_cont : Continuous g :=
    (hf_loc.continuous).subtype_mk (fun x ↦ hsub ⟨x.val, x.property, rfl⟩)
  have hg_loc : IsLocalHomeomorph g :=
    IsLocalHomeomorph.of_comp (g := Subtype.val) hf_loc
      hD_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph hg_cont
  have hg_proper : IsProperMap g :=
    isProperMap_ball_restrict_of_disjoint_sphere hD_open hD_disj hf_cont hsub hg_cont
  have : PathConnectedSpace (ball c r) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_ball c r).isPathConnected (nonempty_ball.2 hr))
  exact ⟨hg_loc, hg_loc.bijective_of_isProperMap hg_proper⟩

/-- **Munkres' ball/sphere homeomorphism criterion (filled-hull image identity)**: if
`f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is continuous on `Metric.closedBall c r`
(`0 < r`), injective on `Metric.sphere c r`, a local homeomorphism on `Metric.ball c r`, and the
bounded complementary component
`TauCeti.filledHull (f '' Metric.sphere c r) \ f '' Metric.sphere c r` is simply connected, then
`f '' Metric.ball c r` equals that bounded component. -/
theorem image_ball_eq_filledHull_sdiff_of_isLocalHomeomorph_of_injOn_sphere {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f (closedBall c r)) (hf_sphere : InjOn f (sphere c r))
    (hf_loc : IsLocalHomeomorph ((ball c r).domRestrict f))
    [SimplyConnectedSpace
      ↥(TauCeti.filledHull (f '' sphere c r) \ f '' sphere c r)] :
    f '' ball c r = TauCeti.filledHull (f '' sphere c r) \ f '' sphere c r := by
  let D := TauCeti.filledHull (f '' sphere c r) \ f '' sphere c r
  obtain ⟨hc, -, hrange⟩ := continuous_inj_sphere_restrict hf_cont hf_sphere
  have hD_open : IsOpen D := by
    have ho := isOpen_filledHull_sdiff_range_sphere hc
    rwa [hrange] at ho
  have hsub : f '' ball c r ⊆ D :=
    image_ball_subset_filledHull_sdiff hr hf_cont hf_sphere hf_loc
  have hg_bij := (bijective_ball_to_comp hr hf_cont hf_loc hD_open disjoint_sdiff_self_left hsub).2
  refine Subset.antisymm hsub fun y hyD ↦ ?_
  obtain ⟨⟨x, hx_b⟩, hgx⟩ := hg_bij.2 ⟨y, hyD⟩
  exact ⟨x, hx_b, congrArg Subtype.val hgx⟩

/-- **Munkres' ball/sphere homeomorphism criterion (image of the open ball)**: if `f` is continuous
on `Metric.closedBall c r` (`0 < r`), injective on `Metric.sphere c r`, a local homeomorphism on
`Metric.ball c r`, and a bounded connected component `D` of `(f '' Metric.sphere c r)ᶜ` is simply
connected, then `f '' Metric.ball c r = D`. -/
theorem image_ball_eq_of_isLocalHomeomorph_of_injOn_sphere {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f (closedBall c r)) (hf_sphere : InjOn f (sphere c r))
    (hf_loc : IsLocalHomeomorph ((ball c r).domRestrict f))
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : ∃ y ∈ (f '' sphere c r)ᶜ, D = connectedComponentIn (f '' sphere c r)ᶜ y)
    (hDbdd : Bornology.IsBounded D) [SimplyConnectedSpace D] :
    f '' ball c r = D := by
  obtain ⟨hc, hi, hrange⟩ := continuous_inj_sphere_restrict hf_cont hf_sphere
  have hD_eq : D = TauCeti.filledHull (f '' sphere c r) \ f '' sphere c r := by
    rw [← hrange]
    exact connectedComponentIn_compl_range_sphere_eq_filledHull_sdiff hr hc hi (hrange ▸ hD) hDbdd
  have : SimplyConnectedSpace ↥(TauCeti.filledHull (f '' sphere c r) \ f '' sphere c r) :=
    hD_eq ▸ ‹SimplyConnectedSpace D›
  rw [hD_eq]
  exact image_ball_eq_filledHull_sdiff_of_isLocalHomeomorph_of_injOn_sphere hr hf_cont hf_sphere
    hf_loc

/-- **Munkres' ball/sphere homeomorphism criterion (injectivity on the closed ball)**: under the
hypotheses of Munkres' criterion, `f` is injective on `Metric.closedBall c r`. -/
theorem injOn_closedBall_of_isLocalHomeomorph_of_injOn_sphere {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f (closedBall c r)) (hf_sphere : InjOn f (sphere c r))
    (hf_loc : IsLocalHomeomorph ((ball c r).domRestrict f))
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : ∃ y ∈ (f '' sphere c r)ᶜ, D = connectedComponentIn (f '' sphere c r)ᶜ y)
    (hDbdd : Bornology.IsBounded D) [SimplyConnectedSpace D] :
    InjOn f (closedBall c r) := by
  have himg_ball : f '' ball c r = D :=
    image_ball_eq_of_isLocalHomeomorph_of_injOn_sphere hr hf_cont hf_sphere hf_loc hD hDbdd
  have hD_open : IsOpen D := isOpen_of_compl_sphere_component hr hf_cont hf_sphere hD hDbdd
  have hD_disj : Disjoint D (f '' sphere c r) := by
    obtain ⟨y, _, rfl⟩ := hD
    exact disjoint_left.mpr fun z hz ↦ connectedComponentIn_subset _ _ hz
  have hg_inj := (bijective_ball_to_comp hr hf_cont hf_loc hD_open hD_disj himg_ball.subset).2.1
  have h_ball_inj : InjOn f (ball c r) := fun x hx y hy hxy ↦
    congrArg Subtype.val (hg_inj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext hxy))
  have hdisj : ∀ x ∈ ball c r, ∀ y ∈ sphere c r, f x ≠ f y := fun x hx y hy hxy ↦
    hD_disj.notMem_of_mem_left (himg_ball ▸ ⟨x, hx, rfl⟩) ⟨y, hy, hxy.symm⟩
  rw [← ball_union_sphere, injOn_union sphere_disjoint_ball.symm]
  exact ⟨h_ball_inj, hf_sphere, hdisj⟩

/-- **Munkres' ball/sphere homeomorphism criterion (filled-hull closed-ball image)**: under the
hypotheses of Munkres' criterion,
`f '' Metric.closedBall c r = TauCeti.filledHull (f '' Metric.sphere c r)`. -/
theorem image_closedBall_eq_filledHull_sphere {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f (closedBall c r)) (hf_sphere : InjOn f (sphere c r))
    (hf_loc : IsLocalHomeomorph ((ball c r).domRestrict f))
    [SimplyConnectedSpace
      ↥(TauCeti.filledHull (f '' sphere c r) \ f '' sphere c r)] :
    f '' closedBall c r = TauCeti.filledHull (f '' sphere c r) := by
  rw [← ball_union_sphere, image_union,
    image_ball_eq_filledHull_sdiff_of_isLocalHomeomorph_of_injOn_sphere hr hf_cont hf_sphere hf_loc,
    sdiff_union_of_subset TauCeti.subset_filledHull]

/-- **Munkres' ball/sphere homeomorphism criterion (open ball homeomorphism)**: under the
hypotheses of Munkres' criterion, `f` restricts to a homeomorphism `Metric.ball c r ≃ₜ D`. -/
@[expose] def ballHomeomorphOfSphereInjOn {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f (closedBall c r)) (hf_sphere : InjOn f (sphere c r))
    (hf_loc : IsLocalHomeomorph ((ball c r).domRestrict f))
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : ∃ y ∈ (f '' sphere c r)ᶜ, D = connectedComponentIn (f '' sphere c r)ᶜ y)
    (hDbdd : Bornology.IsBounded D) [SimplyConnectedSpace D] :
    ball c r ≃ₜ D :=
  let himg :=
    image_ball_eq_of_isLocalHomeomorph_of_injOn_sphere hr hf_cont hf_sphere hf_loc hD hDbdd
  let hinj := injOn_closedBall_of_isLocalHomeomorph_of_injOn_sphere hr hf_cont hf_sphere hf_loc hD
    hDbdd
  let e : ball c r ≃ D :=
    Equiv.ofBijective (fun x ↦ ⟨f x, himg ▸ ⟨x.val, x.property, rfl⟩⟩)
      ⟨fun x y h ↦
        Subtype.ext (hinj (ball_subset_closedBall x.property) (ball_subset_closedBall y.property)
        (congrArg Subtype.val h)),
      fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, hx, rfl⟩ := himg ▸ hy
        exact ⟨⟨x, hx⟩, rfl⟩⟩
  have hD_open : IsOpen D := by
    let h : sphere c r → EuclideanSpace ℝ (Fin n) := fun x ↦ f x
    have hc : Continuous h := hf_cont.comp_continuous continuous_subtypeVal
      (fun x ↦ sphere_subset_closedBall x.property)
    have hi : Injective h := fun x y hxy ↦ Subtype.ext (hf_sphere x.property y.property hxy)
    have hrange : range h = f '' sphere c r := (image_eq_range f (sphere c r)).symm
    have hD_eq := connectedComponentIn_compl_range_sphere_eq_filledHull_sdiff hr hc hi
      (hrange ▸ hD) hDbdd
    rw [hD_eq, hrange]
    have ho := isOpen_filledHull_sdiff_range_sphere hc
    rwa [hrange] at ho
  let g : ball c r → D := fun x ↦ ⟨f x, himg ▸ ⟨x.val, x.property, rfl⟩⟩
  have hg_cont : Continuous g :=
    (hf_loc.continuous).subtype_mk (fun x ↦ himg ▸ ⟨x.val, x.property, rfl⟩)
  have hg_loc : IsLocalHomeomorph g :=
    IsLocalHomeomorph.of_comp (g := Subtype.val) hf_loc
      hD_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph hg_cont
  e.toHomeomorphOfContinuousOpen hg_cont hg_loc.isOpenMap

/-- Pointwise evaluation of `EuclideanSpace.ballHomeomorphOfSphereInjOn`. -/
@[simp, grind =]
theorem ballHomeomorphOfSphereInjOn_apply {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f (closedBall c r)) (hf_sphere : InjOn f (sphere c r))
    (hf_loc : IsLocalHomeomorph ((ball c r).domRestrict f))
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : ∃ y ∈ (f '' sphere c r)ᶜ, D = connectedComponentIn (f '' sphere c r)ᶜ y)
    (hDbdd : Bornology.IsBounded D) [SimplyConnectedSpace D] (x : ball c r) :
    (ballHomeomorphOfSphereInjOn hr hf_cont hf_sphere hf_loc hD hDbdd x :
      EuclideanSpace ℝ (Fin n)) = f x :=
  rfl

/-- **Munkres' ball/sphere homeomorphism criterion (closed ball homeomorphism)**: under the
hypotheses of Munkres' criterion, `f` restricts to a homeomorphism
`Metric.closedBall c r ≃ₜ f '' Metric.closedBall c r`. -/
@[expose] def closedBallHomeomorphOfSphereInjOn {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f (closedBall c r)) (hf_sphere : InjOn f (sphere c r))
    (hf_loc : IsLocalHomeomorph ((ball c r).domRestrict f))
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : ∃ y ∈ (f '' sphere c r)ᶜ, D = connectedComponentIn (f '' sphere c r)ᶜ y)
    (hDbdd : Bornology.IsBounded D) [SimplyConnectedSpace D] :
    closedBall c r ≃ₜ f '' closedBall c r :=
  have hinj := injOn_closedBall_of_isLocalHomeomorph_of_injOn_sphere hr hf_cont hf_sphere hf_loc hD
    hDbdd
  have : CompactSpace (closedBall c r) := isCompact_iff_compactSpace.mp (isCompact_closedBall c r)
  let g : closedBall c r → f '' closedBall c r := fun x ↦ ⟨f x, ⟨x.val, x.property, rfl⟩⟩
  have hg_cont : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp hf_cont).subtype_mk (fun x ↦ ⟨x.val, x.property,
      rfl⟩)
  have hg_bij : Bijective g :=
    ⟨fun x y h ↦ Subtype.ext (hinj x.property y.property (congrArg Subtype.val h)),
     fun ⟨y, hy⟩ ↦ by obtain ⟨x, hx, rfl⟩ := hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
  (isHomeomorph_iff_continuous_bijective.mpr ⟨hg_cont, hg_bij⟩).homeomorph g

/-- Pointwise evaluation of `EuclideanSpace.closedBallHomeomorphOfSphereInjOn`. -/
@[simp, grind =]
theorem closedBallHomeomorphOfSphereInjOn_apply {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f (closedBall c r)) (hf_sphere : InjOn f (sphere c r))
    (hf_loc : IsLocalHomeomorph ((ball c r).domRestrict f))
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : ∃ y ∈ (f '' sphere c r)ᶜ, D = connectedComponentIn (f '' sphere c r)ᶜ y)
    (hDbdd : Bornology.IsBounded D) [SimplyConnectedSpace D] (x : closedBall c r) :
    (closedBallHomeomorphOfSphereInjOn hr hf_cont hf_sphere hf_loc hD hDbdd x :
      EuclideanSpace ℝ (Fin n)) = f x :=
  rfl

end Munkres

end EuclideanSpace

/-! ### 3. Invariance-of-Domain Homeomorphism Gluing -/

section InvarianceGluing

section NormedSpace

variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']

private lemma image_subset_of_eqOn_sdiff_isCompact (hEF : Module.finrank ℝ E = Module.finrank ℝ F')
    {Ω K : Set E} {F G : E → F'} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω)
    (hFc : ContinuousOn F Ω) (hFinj : InjOn F Ω)
    (hGc : ContinuousOn G Ω) (hGinj : InjOn G Ω)
    (hEq : EqOn F G (Ω \ K)) :
    G '' Ω ⊆ F '' Ω := by
  rintro _ ⟨y, hyΩ, rfl⟩
  by_contra hyF
  by_cases hE : Subsingleton E
  · have hFs : Subsingleton F' := Module.finrank_zero_iff.mp
      (hEF ▸ Module.finrank_zero_of_subsingleton)
    exact hyF ⟨y, hyΩ, Subsingleton.elim _ _⟩
  · rw [not_subsingleton_iff_nontrivial] at hE
    have h_diff_ne : (Ω \ K).Nonempty := by
      by_contra h_empty
      have hΩ_sub_K : Ω ⊆ K := fun z hz ↦ by_contra fun hzK ↦ h_empty ⟨z, hz, hzK⟩
      have hΩ_eq_K : Ω = K := Subset.antisymm hΩ_sub_K hK_sub
      have hΩ_closed : IsClosed Ω := hΩ_eq_K ▸ hK_comp.isClosed
      have hΩ_univ : Ω = univ := IsClopen.eq_univ ⟨hΩ_closed, hΩ_open⟩ ⟨y, hyΩ⟩
      exact NoncompactSpace.noncompact_univ (hΩ_univ ▸ hΩ_eq_K ▸ hK_comp)
    obtain ⟨x, hxΩ, hxK⟩ := h_diff_ne
    have hΩ_pc : IsPathConnected Ω :=
      (hΩ_open.isConnected_iff_isPathConnected).mp ⟨⟨y, hyΩ⟩, hΩ_conn⟩
    obtain ⟨γ, hγ⟩ := hΩ_pc.joinedIn x hxΩ y hyΩ
    let C : Set E := K ∪ range γ
    have hC_comp : IsCompact C := hK_comp.union (isCompact_range γ.continuous)
    have hC_sub : C ⊆ Ω := union_subset hK_sub (range_subset_iff.mpr hγ)
    obtain ⟨V, hVo, hCV, hVcl_sub, hVcl_comp⟩ :=
      exists_open_between_and_isCompact_closure hC_comp hΩ_open hC_sub
    have hxV : x ∈ V := hCV (Or.inr ⟨0, γ.source⟩)
    have hV_sub : V ⊆ Ω := subset_closure.trans hVcl_sub
    have hFV_open : IsOpen (F '' V) :=
      hVo.image_of_continuousOn_of_injOn (hFc.mono hV_sub) (hFinj.mono hV_sub) hEF
    have hGγ_pc : IsPreconnected (G '' range γ) :=
      (isPreconnected_range γ.continuous).image G (hGc.mono (range_subset_iff.mpr hγ))
    have hGx_mem : (G '' range γ ∩ (F '' V)).Nonempty :=
      ⟨G x, ⟨x, ⟨0, γ.source⟩, rfl⟩, ⟨x, hxV, hEq ⟨hxΩ, hxK⟩⟩⟩
    have hGy_nmem : (G '' range γ \ (F '' V)).Nonempty :=
      ⟨G y, ⟨y, ⟨1, γ.target⟩, rfl⟩, fun hyFV ↦ hyF (image_mono hV_sub hyFV)⟩
    obtain ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, hfr⟩ := hGγ_pc.inter_frontier_nonempty hGx_mem hGy_nmem
    have hFcl_comp : IsCompact (F '' closure V) :=
      hVcl_comp.image_of_continuousOn (hFc.mono hVcl_sub)
    have hfr_sub : frontier (F '' V) ⊆ F '' frontier V := by
      intro w hw
      have hw_cl : w ∈ F '' closure V :=
        (closure_minimal (image_mono subset_closure) hFcl_comp.isClosed) hw.1
      obtain ⟨z, hz_cl, rfl⟩ := hw_cl
      refine ⟨z, ⟨hz_cl, fun hz_int ↦ ?_⟩, rfl⟩
      have hzV : z ∈ V := hVo.interior_eq ▸ hz_int
      have hw_int : F z ∈ interior (F '' V) := by
        rw [hFV_open.interior_eq]
        exact ⟨z, hzV, rfl⟩
      exact hw.2 hw_int
    obtain ⟨z, hz_fr, hz_eq⟩ := hfr_sub hfr
    have hz_nV : z ∉ V := by
      have hz_fr2 := hz_fr.2
      rwa [hVo.interior_eq] at hz_fr2
    have hz_Ω : z ∈ Ω := hVcl_sub hz_fr.1
    have hz_nK : z ∉ K := fun hzK ↦ hz_nV (hCV (Or.inl hzK))
    have hG_eq : G (γ t) = G z := hz_eq.symm.trans (hEq ⟨hz_Ω, hz_nK⟩)
    have hγt_eq_z : γ t = z := hGinj (hγ t) hz_Ω hG_eq
    exact hz_nV (hγt_eq_z ▸ hCV (Or.inr (mem_range_self t)))

/-- **Invariance-of-domain equal-images gluing lemma**: if `F, G : E → F'` are continuous and
injective on a connected open subset `Ω` of a finite-dimensional real normed space (with
`Module.finrank ℝ E = Module.finrank ℝ F'`) and agree on `Ω \ K` for a compact set `K ⊆ Ω`, then
`F '' Ω = G '' Ω`. -/
theorem _root_.IsOpen.image_eq_of_eqOn_sdiff_isCompact
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F')
    {Ω K : Set E} {F G : E → F'} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω)
    (hFc : ContinuousOn F Ω) (hFinj : InjOn F Ω)
    (hGc : ContinuousOn G Ω) (hGinj : InjOn G Ω)
    (hEq : EqOn F G (Ω \ K)) :
    F '' Ω = G '' Ω :=
  Subset.antisymm
    (image_subset_of_eqOn_sdiff_isCompact hEF hΩ_open hΩ_conn hK_comp hK_sub hGc hGinj hFc hFinj
      hEq.symm)
    (image_subset_of_eqOn_sdiff_isCompact hEF hΩ_open hΩ_conn hK_comp hK_sub hFc hFinj hGc hGinj
      hEq)

/-- **Invariance-of-domain equal-images gluing lemma (Euclidean specialization)**: if
`F, G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` are continuous and injective on a
connected open set `Ω` and agree outside a compact subset `K ⊆ Ω`, then `F '' Ω = G '' Ω`. -/
theorem _root_.EuclideanSpace.image_eq_of_eqOn_sdiff_isCompact {n : ℕ}
    {Ω K : Set (EuclideanSpace ℝ (Fin n))}
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω)
    (hFc : ContinuousOn F Ω) (hFinj : InjOn F Ω)
    (hGc : ContinuousOn G Ω) (hGinj : InjOn G Ω)
    (hEq : EqOn F G (Ω \ K)) :
    F '' Ω = G '' Ω :=
  hΩ_open.image_eq_of_eqOn_sdiff_isCompact rfl hΩ_conn hK_comp hK_sub hFc hFinj hGc hGinj hEq

section NestedGluing

variable {Ω₁ Ω₂ K : Set E} {F G H : E → F'}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] in
/-- **Piecewise gluing continuity**: if `H` agrees with `G` on `Ω₂` and with `F` on `Ω₁ \ Ω₂`,
where `Ω₂ ⊆ Ω₁` are open and `F = G` on `Ω₂ \ K` for a compact `K ⊆ Ω₂`, then `H` is continuous
on `Ω₁`. -/
theorem _root_.IsOpen.continuousOn_of_eqOn_sdiff_isCompact
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hsub : Ω₂ ⊆ Ω₁)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω₂)
    (hFc : ContinuousOn F Ω₁) (hGc : ContinuousOn G Ω₂)
    (hEq : EqOn F G (Ω₂ \ K))
    (hHG : EqOn H G Ω₂) (hHF : EqOn H F (Ω₁ \ Ω₂)) :
    ContinuousOn H Ω₁ := by
  have h_cover : Ω₁ = Ω₂ ∪ (Ω₁ \ K) := by
    refine Subset.antisymm (fun x hx ↦ ?_) (union_subset hsub sdiff_subset)
    by_cases hxK : x ∈ K
    · exact Or.inl (hK_sub hxK)
    · exact Or.inr ⟨hx, hxK⟩
  have h_open_sdiff : IsOpen (Ω₁ \ K) := hΩ₁.sdiff hK_comp.isClosed
  have hHF_sdiff : EqOn H F (Ω₁ \ K) := fun x hx ↦ by
    by_cases hx₂ : x ∈ Ω₂
    · exact (hHG hx₂).trans (hEq ⟨hx₂, hx.2⟩).symm
    · exact hHF ⟨hx.1, hx₂⟩
  rw [h_cover]
  exact (hGc.congr hHG).union_of_isOpen ((hFc.mono sdiff_subset).congr hHF_sdiff) hΩ₂ h_open_sdiff

/-- **Piecewise gluing injectivity**: under the nested invariance-of-domain gluing hypotheses, `H`
is injective on `Ω₁`. -/
theorem _root_.IsOpen.injOn_of_eqOn_sdiff_isCompact
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F')
    (hΩ₂ : IsOpen Ω₂) (hΩ₂_conn : IsPreconnected Ω₂) (hsub : Ω₂ ⊆ Ω₁)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω₂)
    (hFc : ContinuousOn F Ω₁) (hFinj : InjOn F Ω₁)
    (hGc : ContinuousOn G Ω₂) (hGinj : InjOn G Ω₂)
    (hEq : EqOn F G (Ω₂ \ K))
    (hHG : EqOn H G Ω₂) (hHF : EqOn H F (Ω₁ \ Ω₂)) :
    InjOn H Ω₁ := by
  have himg : F '' Ω₂ = G '' Ω₂ :=
    hΩ₂.image_eq_of_eqOn_sdiff_isCompact hEF hΩ₂_conn hK_comp hK_sub
      (hFc.mono hsub) (hFinj.mono hsub) hGc hGinj hEq
  intro x hx y hy hxy
  by_cases hx₂ : x ∈ Ω₂ <;> by_cases hy₂ : y ∈ Ω₂
  · rw [hHG hx₂, hHG hy₂] at hxy
    exact hGinj hx₂ hy₂ hxy
  · rw [hHG hx₂, hHF ⟨hy, hy₂⟩] at hxy
    have hGx_mem : G x ∈ F '' Ω₂ := himg ▸ ⟨x, hx₂, rfl⟩
    obtain ⟨z, hz₂, hz⟩ := hGx_mem
    have hzy : z = y := hFinj (hsub hz₂) hy (hz.trans hxy)
    exact (hy₂ (hzy ▸ hz₂)).elim
  · rw [hHF ⟨hx, hx₂⟩, hHG hy₂] at hxy
    have hGy_mem : G y ∈ F '' Ω₂ := himg ▸ ⟨y, hy₂, rfl⟩
    obtain ⟨z, hz₂, hz⟩ := hGy_mem
    have hzx : z = x := hFinj (hsub hz₂) hx (hz.trans hxy.symm)
    exact (hx₂ (hzx ▸ hz₂)).elim
  · rw [hHF ⟨hx, hx₂⟩, hHF ⟨hy, hy₂⟩] at hxy
    exact hFinj hx hy hxy

/-- **Piecewise gluing image preservation**: under the nested invariance-of-domain gluing
hypotheses, `H '' Ω₁ = F '' Ω₁`. -/
theorem _root_.IsOpen.image_eq_of_nested_eqOn_sdiff_isCompact
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F')
    (hΩ₂ : IsOpen Ω₂) (hΩ₂_conn : IsPreconnected Ω₂) (hsub : Ω₂ ⊆ Ω₁)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω₂)
    (hFc : ContinuousOn F Ω₁) (hFinj : InjOn F Ω₁)
    (hGc : ContinuousOn G Ω₂) (hGinj : InjOn G Ω₂)
    (hEq : EqOn F G (Ω₂ \ K))
    (hHG : EqOn H G Ω₂) (hHF : EqOn H F (Ω₁ \ Ω₂)) :
    H '' Ω₁ = F '' Ω₁ := by
  have himg : F '' Ω₂ = G '' Ω₂ :=
    hΩ₂.image_eq_of_eqOn_sdiff_isCompact hEF hΩ₂_conn hK_comp hK_sub
      (hFc.mono hsub) (hFinj.mono hsub) hGc hGinj hEq
  have hsplit : Ω₁ = Ω₂ ∪ (Ω₁ \ Ω₂) := (union_sdiff_cancel hsub).symm
  calc H '' Ω₁ = H '' Ω₂ ∪ H '' (Ω₁ \ Ω₂) := by rw [← image_union, ← hsplit]
    _ = G '' Ω₂ ∪ F '' (Ω₁ \ Ω₂) := by rw [hHG.image_eq, hHF.image_eq]
    _ = F '' Ω₂ ∪ F '' (Ω₁ \ Ω₂) := by rw [himg]
    _ = F '' Ω₁ := by rw [← image_union, ← hsplit]

/-- **Piecewise gluing open embedding**: under the nested invariance-of-domain gluing hypotheses,
the restriction of `H` to `Ω₁` is an open embedding onto `F '' Ω₁`. -/
theorem _root_.IsOpen.isOpenEmbedding_domRestrict_of_eqOn_sdiff_isCompact
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F')
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hΩ₂_conn : IsPreconnected Ω₂) (hsub : Ω₂ ⊆ Ω₁)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω₂)
    (hFc : ContinuousOn F Ω₁) (hFinj : InjOn F Ω₁)
    (hGc : ContinuousOn G Ω₂) (hGinj : InjOn G Ω₂)
    (hEq : EqOn F G (Ω₂ \ K))
    (hHG : EqOn H G Ω₂) (hHF : EqOn H F (Ω₁ \ Ω₂)) :
    IsOpenEmbedding (Ω₁.domRestrict H) :=
  hΩ₁.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
    (hΩ₁.continuousOn_of_eqOn_sdiff_isCompact hΩ₂ hsub hK_comp hK_sub hFc hGc hEq hHG hHF)
    (hΩ₂.injOn_of_eqOn_sdiff_isCompact hEF hΩ₂_conn hsub hK_comp hK_sub hFc hFinj hGc hGinj hEq
      hHG hHF)
    hEF

/-- **Piecewise gluing homeomorphism**: under the nested invariance-of-domain gluing hypotheses, `H`
induces a homeomorphism `Ω₁ ≃ₜ F '' Ω₁`. -/
@[expose] def _root_.IsOpen.piecewiseHomeomorphOfEqOn
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F')
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hΩ₂_conn : IsPreconnected Ω₂) (hsub : Ω₂ ⊆ Ω₁)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω₂)
    (hFc : ContinuousOn F Ω₁) (hFinj : InjOn F Ω₁)
    (hGc : ContinuousOn G Ω₂) (hGinj : InjOn G Ω₂)
    (hEq : EqOn F G (Ω₂ \ K))
    (hHG : EqOn H G Ω₂) (hHF : EqOn H F (Ω₁ \ Ω₂)) :
    Ω₁ ≃ₜ (F '' Ω₁) :=
  let hopen := hΩ₁.isOpenEmbedding_domRestrict_of_eqOn_sdiff_isCompact hEF hΩ₂ hΩ₂_conn hsub
    hK_comp hK_sub hFc hFinj hGc hGinj hEq hHG hHF
  let himg := hΩ₂.image_eq_of_nested_eqOn_sdiff_isCompact hEF hΩ₂_conn hsub hK_comp hK_sub hFc
    hFinj hGc hGinj hEq hHG hHF
  hopen.toHomeomorph.trans (Homeomorph.setCongr (by rw [range_domRestrict, himg]))

/-- Pointwise evaluation of `IsOpen.piecewiseHomeomorphOfEqOn`. -/
@[simp, grind =]
theorem _root_.IsOpen.piecewiseHomeomorphOfEqOn_apply
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F')
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hΩ₂_conn : IsPreconnected Ω₂) (hsub : Ω₂ ⊆ Ω₁)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω₂)
    (hFc : ContinuousOn F Ω₁) (hFinj : InjOn F Ω₁)
    (hGc : ContinuousOn G Ω₂) (hGinj : InjOn G Ω₂)
    (hEq : EqOn F G (Ω₂ \ K))
    (hHG : EqOn H G Ω₂) (hHF : EqOn H F (Ω₁ \ Ω₂)) (x : Ω₁) :
    (hΩ₁.piecewiseHomeomorphOfEqOn hEF hΩ₂ hΩ₂_conn hsub hK_comp hK_sub hFc hFinj hGc hGinj hEq
      hHG hHF x : F') = H x :=
  rfl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] in
/-- **Piecewise continuity (`Set.piecewise`)**: `Ω₂.piecewise G F` is continuous on `Ω₁`. -/
theorem _root_.IsOpen.continuousOn_piecewise_of_eqOn_sdiff_isCompact [DecidablePred (· ∈ Ω₂)]
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hsub : Ω₂ ⊆ Ω₁)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω₂)
    (hFc : ContinuousOn F Ω₁) (hGc : ContinuousOn G Ω₂)
    (hEq : EqOn F G (Ω₂ \ K)) :
    ContinuousOn (Ω₂.piecewise G F) Ω₁ :=
  hΩ₁.continuousOn_of_eqOn_sdiff_isCompact hΩ₂ hsub hK_comp hK_sub hFc hGc hEq
    (Ω₂.piecewise_eqOn G F) (Ω₂.piecewise_eqOn_compl G F |>.mono fun _ h ↦ h.2)

/-- **Piecewise injectivity (`Set.piecewise`)**: `Ω₂.piecewise G F` is injective on `Ω₁`. -/
theorem _root_.IsOpen.injOn_piecewise_of_eqOn_sdiff_isCompact [DecidablePred (· ∈ Ω₂)]
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F')
    (hΩ₂ : IsOpen Ω₂) (hΩ₂_conn : IsPreconnected Ω₂) (hsub : Ω₂ ⊆ Ω₁)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω₂)
    (hFc : ContinuousOn F Ω₁) (hFinj : InjOn F Ω₁)
    (hGc : ContinuousOn G Ω₂) (hGinj : InjOn G Ω₂)
    (hEq : EqOn F G (Ω₂ \ K)) :
    InjOn (Ω₂.piecewise G F) Ω₁ :=
  hΩ₂.injOn_of_eqOn_sdiff_isCompact hEF hΩ₂_conn hsub hK_comp hK_sub hFc hFinj hGc hGinj hEq
    (Ω₂.piecewise_eqOn G F) (Ω₂.piecewise_eqOn_compl G F |>.mono fun _ h ↦ h.2)

/-- **Piecewise image preservation (`Set.piecewise`)**: `(Ω₂.piecewise G F) '' Ω₁ = F '' Ω₁`. -/
theorem _root_.IsOpen.image_piecewise_eq_of_eqOn_sdiff_isCompact [DecidablePred (· ∈ Ω₂)]
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F')
    (hΩ₂ : IsOpen Ω₂) (hΩ₂_conn : IsPreconnected Ω₂) (hsub : Ω₂ ⊆ Ω₁)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω₂)
    (hFc : ContinuousOn F Ω₁) (hFinj : InjOn F Ω₁)
    (hGc : ContinuousOn G Ω₂) (hGinj : InjOn G Ω₂)
    (hEq : EqOn F G (Ω₂ \ K)) :
    (Ω₂.piecewise G F) '' Ω₁ = F '' Ω₁ :=
  hΩ₂.image_eq_of_nested_eqOn_sdiff_isCompact hEF hΩ₂_conn hsub hK_comp hK_sub hFc hFinj hGc
    hGinj hEq (Ω₂.piecewise_eqOn G F) (Ω₂.piecewise_eqOn_compl G F |>.mono fun _ h ↦ h.2)

/-- **Piecewise open embedding (`Set.piecewise`)**: `Ω₁.domRestrict (Ω₂.piecewise G F)` is an
open embedding onto `F '' Ω₁`. -/
theorem _root_.IsOpen.isOpenEmbedding_domRestrict_piecewise_of_eqOn_sdiff_isCompact
    [DecidablePred (· ∈ Ω₂)]
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F')
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hΩ₂_conn : IsPreconnected Ω₂) (hsub : Ω₂ ⊆ Ω₁)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω₂)
    (hFc : ContinuousOn F Ω₁) (hFinj : InjOn F Ω₁)
    (hGc : ContinuousOn G Ω₂) (hGinj : InjOn G Ω₂)
    (hEq : EqOn F G (Ω₂ \ K)) :
    IsOpenEmbedding (Ω₁.domRestrict (Ω₂.piecewise G F)) :=
  hΩ₁.isOpenEmbedding_domRestrict_of_eqOn_sdiff_isCompact hEF hΩ₂ hΩ₂_conn hsub hK_comp hK_sub
    hFc hFinj hGc hGinj hEq (Ω₂.piecewise_eqOn G F)
    (Ω₂.piecewise_eqOn_compl G F |>.mono fun _ h ↦ h.2)

end NestedGluing

end NormedSpace

end InvarianceGluing

end
