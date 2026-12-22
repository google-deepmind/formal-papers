/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.ComplexGroup.LinearizerMorimoto
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Geometry.Lie.Exponential.Classification
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Homotopy.Path

/-!
# Maximal Compact Subgroups, Complex-Span Integral Subgroups, and Homotopy Lifting

This module develops structural tools for maximal compact subgroups and abelian-by-vector
splitting in finite-dimensional complex Lie groups `[LieGroup 𝓘(ℂ, E) ω G]` under standard Lean
axioms:

1. **Maximal Compact Subgroups & Kernel-`ℂ` Rigidity**:
   `LieGroup.maximal_isCompact_map_continuousMulEquiv` (preserving
   `Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G))`), triviality of compact subgroups of
   `Multiplicative E`, and `K ≃ₜ* K.map (QuotientGroup.mk' H)` when `H ≃ ℂ`.
2. **Smallest Complex Integral Subgroup & Stein Torus Rigidity**:
   `LieGroup.complexSpanLieSubalgebra`, `LieGroup.complexSpanIntegralSubgroup`, commutativity
   inheritance, naturality under holomorphic homomorphisms restricting to `K ≃ₜ* K'`, torus
   complexification dimension forcing `b = 0` and `(S¹)^a` coverage, and global bijectivity on
   `(ℂˣ)^n` from preservation of the compact torus.
3. **Connectedness & Simple Connectedness Lifting**: lifting `ConnectedSpace` and
   `SimplyConnectedSpace` from `B₁ ≤ G ⧸ N` to `B₁.comap (QuotientGroup.mk' N)` across a normal
   complex Lie subgroup `N ≃ₜ* Multiplicative ℂ`.

## References

* Oleg Aristov, *The structure of the linearizer of a connected complex Lie group*,
  arXiv:2203.04145 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Manifold Set Topology TauCeti.Lie
open scoped ContDiff LieGroup Manifold Pointwise Topology

noncomputable section

namespace LieGroup

/-! ### 1. Maximal compact subgroups and kernel-ℂ rigidity -/

section MaximalCompactSubgroups

/-- Maximal compact subgroups are preserved by topological group isomorphisms. -/
theorem maximal_isCompact_map_continuousMulEquiv {G G' : Type*}
    [TopologicalSpace G] [Group G] [TopologicalSpace G'] [Group G']
    (e : G ≃ₜ* G') {K : Subgroup G}
    (hK : Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) K) :
    Maximal (fun L : Subgroup G' ↦ IsCompact (L : Set G'))
      (K.map e.toMulEquiv.toMonoidHom) := by
  refine ⟨by simpa [Subgroup.coe_map] using hK.1.image e.continuous, fun L hL hKL y hy ↦ ?_⟩
  let L₀ : Subgroup G := L.comap e.toMulEquiv.toMonoidHom
  have himg : (L₀ : Set G) = e.symm '' (L : Set G') := Set.ext fun x ↦
    ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
     fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (show e (e.symm y) ∈ L by rwa [e.apply_symm_apply])⟩
  have hle : L₀ ≤ K := hK.2
    (by dsimp only; rw [himg]; exact hL.image e.continuous_invFun)
    fun x hx ↦ hKL (Subgroup.mem_map_of_mem _ hx)
  exact ⟨e.symm y, hle (show e (e.symm y) ∈ L by rwa [e.apply_symm_apply]), e.apply_symm_apply y⟩

/-- Every compact subgroup of `Multiplicative E` over a real normed space `E` is trivial. -/
theorem eq_bot_of_isCompact_multiplicative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Subgroup (Multiplicative E)} (hK : IsCompact (K : Set (Multiplicative E))) :
    K = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Subgroup.mem_bot]; by_contra hx1
  let v : E := Multiplicative.toAdd x
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr fun h ↦ hx1 (Multiplicative.toAdd.injective h)
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : E) |>.mp
    (hK.image continuous_toAdd).isBounded
  obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖v‖)
  have hle : ‖(n : ℝ) • v‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right, v, Nat.cast_smul_eq_nsmul] using
      hR ⟨x ^ n, K.pow_mem hx n, rfl⟩
  linarith [show R < ‖(n : ℝ) • v‖ by
    rw [norm_smul, Real.norm_natCast]; exact (div_lt_iff₀ hpos).mp hn]

/-- If a closed subgroup `H` of a topological group `G` is topologically isomorphic to
`Multiplicative E`, then `H` is disjoint from every compact subgroup `K ≤ G`. -/
theorem disjoint_of_continuousMulEquiv_multiplicative {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] [Group G]
    {H K : Subgroup G} (hH : IsClosed (H : Set G)) (hK : IsCompact (K : Set G))
    (e : H ≃ₜ* Multiplicative E) : K ⊓ H = ⊥ := by
  let L : Subgroup (Multiplicative E) := ((K ⊓ H).subgroupOf H).map e.toMulEquiv.toMonoidHom
  have hL_bot : L = ⊥ := eq_bot_of_isCompact_multiplicative <| by
    rw [Subgroup.coe_map]
    exact ((Topology.IsClosedEmbedding.subtypeVal hH).isCompact_preimage
      (hK.inter_right hH)).image e.continuous
  rw [eq_bot_iff]; intro x hx
  have hxL : e ⟨x, hx.2⟩ ∈ L := Subgroup.mem_map_of_mem _ hx
  rw [hL_bot, Subgroup.mem_bot] at hxL
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val (e.injective (hxL.trans (map_one e).symm)))

/-- A compact subgroup of a complex Lie group is disjoint from any closed complex Lie subgroup
biholomorphically isomorphic to `Multiplicative ℂ`. -/
theorem disjoint_ker_of_complexLieEquiv_multiplicative {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {H K : Subgroup G} (hH : IsComplexLieSubgroup E H) (hK : IsCompact (K : Set G))
    (e : let _ := hH.chartedSpace; ComplexLieEquiv hH.modelSubmodule H ℂ (Multiplicative ℂ)) :
    K ⊓ H = ⊥ :=
  let _ := hH.chartedSpace
  disjoint_of_continuousMulEquiv_multiplicative (isComplexLieSubgroup_iff.mp hH).1 hK
    e.toContinuousMulEquiv

/-- If `H ◁ G` is a normal closed complex Lie subgroup biholomorphic to `Multiplicative ℂ`, then
the quotient projection restricts on any compact subgroup `K ≤ G` to a topological group
isomorphism `K ≃ₜ* K.map (QuotientGroup.mk' H)`. -/
def continuousMulEquivMapOfKerMultiplicativeComplex {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {H : Subgroup G} [H.Normal] (hH : IsComplexLieSubgroup E H)
    (e : let _ := hH.chartedSpace; ComplexLieEquiv hH.modelSubmodule H ℂ (Multiplicative ℂ))
    {K : Subgroup G} (hK : IsCompact (K : Set G)) :
    K ≃ₜ* K.map (QuotientGroup.mk' H) :=
  let _ := hH.quotientChartedSpace; let _ := hH.quotientLieGroup
  let _ : T2Space (G ⧸ H) :=
    t2Space_of_complexLieGroup (E := E ⧸ hH.modelSubmodule) (n := ω) (G := G ⧸ H)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let φ : K →* K.map (QuotientGroup.mk' H) :=
    { toFun := fun x ↦ ⟨QuotientGroup.mk' H x.val, Subgroup.mem_map_of_mem _ x.property⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  have hbij : Function.Bijective φ := ⟨fun x y hxy ↦ Subtype.ext <| by
    have hmk : QuotientGroup.mk' H x.val = QuotientGroup.mk' H y.val :=
      congrArg (fun z : K.map (QuotientGroup.mk' H) ↦ (z : G ⧸ H)) hxy
    have hbot : x.val⁻¹ * y.val ∈ K ⊓ H := ⟨K.mul_mem (K.inv_mem x.property) y.property,
      (QuotientGroup.eq_one_iff _).mp <| by
        rw [← QuotientGroup.mk'_apply, map_mul, map_inv, hmk, inv_mul_cancel]⟩
    rw [disjoint_ker_of_complexLieEquiv_multiplicative hH hK e, Subgroup.mem_bot] at hbot
    exact eq_of_inv_mul_eq_one hbot, fun ⟨_, hq⟩ ↦ let ⟨x, hx, hx'⟩ := Subgroup.mem_map.mp hq
      ⟨⟨x, hx⟩, Subtype.ext hx'⟩⟩
  let hcont : Continuous (Equiv.ofBijective φ hbij) :=
    (QuotientGroup.continuous_mk.comp continuous_subtypeVal).subtype_mk _
  { toEquiv := Equiv.ofBijective φ hbij, map_mul' := φ.map_mul
    continuous_toFun := hcont, continuous_invFun := hcont.continuous_symm_of_equiv_compact_to_t2 }

/-- Underlying quotient image of `continuousMulEquivMapOfKerMultiplicativeComplex`. -/
@[simp]
theorem continuousMulEquivMapOfKerMultiplicativeComplex_apply {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {H : Subgroup G} [H.Normal] (hH : IsComplexLieSubgroup E H)
    (e : let _ := hH.chartedSpace; ComplexLieEquiv hH.modelSubmodule H ℂ (Multiplicative ℂ))
    {K : Subgroup G} (hK : IsCompact (K : Set G)) (x : K) :
    ((continuousMulEquivMapOfKerMultiplicativeComplex hH e hK x :
        K.map (QuotientGroup.mk' H)) : G ⧸ H) = QuotientGroup.mk' H x.val := by rfl

end MaximalCompactSubgroups

/-! ### 2. Smallest complex integral subgroup and Stein torus rigidity -/

section ComplexSpanSubalgebra

/-- The complex Lie subalgebra `complexSpanLieSubalgebra E G K` generated over `ℂ` by the real
Lie algebra of `K ≤ G` inside `GroupLieAlgebra 𝓘(ℂ, E) G`. -/
def complexSpanLieSubalgebra (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ω G] (K : Subgroup G) :
    let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
    LieSubalgebra ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) :=
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
  let r := realificationDerivationEquiv (E := E) (G := G)
  let S₀ : Set (GroupLieAlgebra 𝓘(ℂ, E) G) :=
    r.symm '' (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K : Set _)
  let M : Submodule ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) := Submodule.span ℂ S₀
  { carrier := (M : Set _)
    zero_mem' := M.zero_mem, add_mem' := M.add_mem, smul_mem' := fun c _ h ↦ M.smul_mem c h
    lie_mem' := fun {X Y} hX hY ↦ by
      have hS₀ : ∀ a ∈ S₀, ∀ b ∈ S₀, ⁅a, b⁆ ∈ M := by
        rintro _ ⟨D₁, hD₁, rfl⟩ _ ⟨D₂, hD₂, rfl⟩
        refine Submodule.subset_span ⟨⁅D₁, D₂⁆,
          (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K).lie_mem hD₁ hD₂, r.injective ?_⟩
        rw [r.apply_symm_apply, realificationDerivationEquiv_lie, r.apply_symm_apply,
          r.apply_symm_apply]
      have hleft : ∀ a ∈ S₀, ⁅X, a⁆ ∈ M := fun a ha ↦ by
        induction hX using Submodule.span_induction with
        | mem z hz => exact hS₀ z hz a ha
        | zero => simp
        | add _ _ _ _ hz hw => rw [add_lie]; exact M.add_mem hz hw
        | smul c _ _ hz => rw [smul_lie]; exact M.smul_mem c hz
      induction hY using Submodule.span_induction with
      | mem b hb => exact hleft b hb
      | zero => simp
      | add _ _ _ _ hz hw => rw [lie_add]; exact M.add_mem hz hw
      | smul c _ _ hz => rw [lie_smul]; exact M.smul_mem c hz }

/-- Definitional unfolding of `LieGroup.complexSpanLieSubalgebra`. -/
theorem complexSpanLieSubalgebra_def {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ω G] (K : Subgroup G) :
    let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
    ((complexSpanLieSubalgebra E G K :
        LieSubalgebra ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) : Set (GroupLieAlgebra 𝓘(ℂ, E) G)) =
      let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
      let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
      let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
      let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
      (Submodule.span ℂ ((realificationDerivationEquiv (E := E) (G := G)).symm ''
        (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K : Set _)) : Set _) := by rfl

/-- Underlying `ℂ`-submodule of `LieGroup.complexSpanLieSubalgebra`. -/
theorem complexSpanLieSubalgebra_toSubmodule {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G] (K : Subgroup G) :
    let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
    (complexSpanLieSubalgebra E G K).toSubmodule =
      let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
      let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
      let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
      let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
      Submodule.span ℂ ((realificationDerivationEquiv (E := E) (G := G)).symm ''
        (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K : Set _)) := by rfl

/-- Every element of `lieSubalgebraOfSubgroup K` embeds into `complexSpanLieSubalgebra E G K`. -/
theorem mem_complexSpanLieSubalgebra_of_mem_real {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ω G] {K : Subgroup G}
    {D : let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
      LeftInvariantDerivation 𝓘(ℝ, E) G}
    (hD : let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
      let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
      let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
      let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
      D ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K) :
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
    let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
    (realificationDerivationEquiv (E := E) (G := G)).symm D ∈
      complexSpanLieSubalgebra E G K := by
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  exact Submodule.subset_span ⟨D, hD, rfl⟩

/-- The smallest complex integral subgroup `K*` associated to `K ≤ G`, defined as the subgroup
generated by `complexLieExp '' complexSpanLieSubalgebra E G K`. -/
def complexSpanIntegralSubgroup (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ω G] (K : Subgroup G) : Subgroup G :=
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
  Subgroup.closure
    (complexLieExp (E := E) (G := G) '' (complexSpanLieSubalgebra E G K : Set _))

/-- Definitional unfolding of `LieGroup.complexSpanIntegralSubgroup`. -/
theorem complexSpanIntegralSubgroup_def {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ω G] (K : Subgroup G) :
    let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
    complexSpanIntegralSubgroup E G K = Subgroup.closure
      (complexLieExp (E := E) (G := G) '' (complexSpanLieSubalgebra E G K : Set _)) := by rfl

/-- `complexLieExp X` lies in `complexSpanIntegralSubgroup E G K` whenever `X` lies in
`complexSpanLieSubalgebra E G K`. -/
theorem complexLieExp_mem_complexSpanIntegralSubgroup {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ω G] {K : Subgroup G} {X : GroupLieAlgebra 𝓘(ℂ, E) G}
    (hX : let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
      X ∈ complexSpanLieSubalgebra E G K) :
    complexLieExp (E := E) (G := G) X ∈ complexSpanIntegralSubgroup E G K := by
  exact Subgroup.subset_closure ⟨X, hX, rfl⟩

/-- `complexSpanIntegralSubgroup E G K` is topologically connected (`ConnectedSpace`). -/
theorem connectedSpace_complexSpanIntegralSubgroup {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ω G] (K : Subgroup G) :
    ConnectedSpace (complexSpanIntegralSubgroup E G K) := by
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
  let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G)
  let L := complexSpanLieSubalgebra E G K; let H := complexSpanIntegralSubgroup E G K
  let C := Subgroup.connectedComponentOfOne H; let e := tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)
  have hgen (X : GroupLieAlgebra 𝓘(ℂ, E) G) (hX : X ∈ L) :
      (⟨complexLieExp (E := E) (G := G) X,
        complexLieExp_mem_complexSpanIntegralSubgroup hX⟩ : H) ∈ C := by
    let γ : ℝ → H := fun t ↦ ⟨complexLieExp (E := E) (G := G) (e.symm ((t : ℂ) • e X)),
      complexLieExp_mem_complexSpanIntegralSubgroup
        (by rw [← map_smul, e.symm_apply_apply]; exact L.smul_mem (t : ℂ) hX)⟩
    have hγ : Continuous γ := ((mdifferentiable_complexLieExp (E := E) (G := G)).continuous.comp
      (Complex.continuous_ofReal.smul continuous_const)).subtype_mk _
    have hγ1 : γ 1 = ⟨complexLieExp (E := E) (G := G) X,
        complexLieExp_mem_complexSpanIntegralSubgroup hX⟩ := Subtype.ext (by simp [γ])
    rw [← hγ1]
    exact (isPreconnected_range hγ).subset_connectedComponent
      ⟨0, Subtype.ext (by simp [γ, complexLieExp_zero])⟩ ⟨1, rfl⟩
  have hH_le : H ≤ C.map H.subtype := by
    change complexSpanIntegralSubgroup E G K ≤ C.map H.subtype
    rw [complexSpanIntegralSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨X, hX, rfl⟩; exact ⟨_, hgen X hX, rfl⟩
  have huniv : connectedComponent (1 : H) = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦
    let ⟨y, hy, hyx⟩ := hH_le x.property; (Subtype.ext hyx).symm ▸ hy
  exact { toPreconnectedSpace := ⟨huniv ▸ isPreconnected_connectedComponent⟩, toNonempty := ⟨1⟩ }

/-- The complex dimension of `complexSpanLieSubalgebra E G K` is at most the real dimension of
`TauCeti.Lie.lieSubalgebraOfSubgroup K`. -/
theorem finrank_complexSpanLieSubalgebra_le {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ω G] (K : Subgroup G) :
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
    let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
    let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
    Module.finrank ℂ (complexSpanLieSubalgebra E G K) ≤
      Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K) := by
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let S_R := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K).toSubmodule
  let d := Module.finrank ℝ S_R; let b := Module.finBasis ℝ S_R
  let r := realificationDerivationEquiv (E := E) (G := G)
  let Φ : (Fin d → ℂ) →ₗ[ℂ] GroupLieAlgebra 𝓘(ℂ, E) G :=
    Fintype.linearCombination ℂ fun i ↦ r.symm (b i).val
  have hle : (complexSpanLieSubalgebra E G K).toSubmodule ≤ LinearMap.range Φ := by
    rw [complexSpanLieSubalgebra_toSubmodule, Submodule.span_le]
    rintro _ ⟨D, hD, rfl⟩
    have hDval : D = ∑ i : Fin d, b.repr ⟨D, hD⟩ i • (b i).val := by
      have hs := congrArg Subtype.val (b.sum_repr ⟨D, hD⟩).symm
      rw [Submodule.coe_sum] at hs; simpa only [SetLike.val_smul] using hs
    refine ⟨fun i ↦ (b.repr ⟨D, hD⟩ i : ℂ), ?_⟩
    rw [Fintype.linearCombination_apply]; conv_rhs => rw [hDval, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul]; exact algebraMap_smul ℂ ((b.repr ⟨D, hD⟩) i) (r.symm (b i).val)
  exact (Submodule.finrank_mono hle).trans
    ((LinearMap.finrank_range_le Φ).trans_eq (Module.finrank_fin_fun ℂ))

/-- If `K ≤ G` is commutative (`[IsMulCommutative K]`), then `complexSpanIntegralSubgroup E G K`
is also commutative. -/
theorem isMulCommutative_complexSpanIntegralSubgroup_of_isMulCommutative {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace G]
    [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G] (K : Subgroup G)
    [IsMulCommutative K] : IsMulCommutative (complexSpanIntegralSubgroup E G K) := by
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let r := realificationDerivationEquiv (E := E) (G := G)
  let S₀ : Set (GroupLieAlgebra 𝓘(ℂ, E) G) :=
    r.symm '' (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K : Set _)
  let M : Submodule ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) := Submodule.span ℂ S₀
  have hS₀ : ∀ a ∈ S₀, ∀ b ∈ S₀, ⁅a, b⁆ = 0 := by
    rintro _ ⟨D₁, hD₁, rfl⟩ _ ⟨D₂, hD₂, rfl⟩; apply r.injective
    rw [realificationDerivationEquiv_lie, r.apply_symm_apply, r.apply_symm_apply, map_zero]
    exact TauCeti.Lie.lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hD₁ hD₂
  have hM : ∀ X ∈ M, ∀ Y ∈ M, ⁅X, Y⁆ = 0 := fun X hX Y hY ↦ by
    have hleft : ∀ b ∈ S₀, ⁅X, b⁆ = 0 := fun b hb ↦ by
      induction hX using Submodule.span_induction with
      | mem z hz => exact hS₀ z hz b hb
      | zero => simp
      | add _ _ _ _ hz hw => rw [add_lie, hz, hw, add_zero]
      | smul _ _ _ hz => rw [smul_lie, hz, smul_zero]
    induction hY using Submodule.span_induction with
    | mem b hb => exact hleft b hb
    | zero => simp
    | add _ _ _ _ hz hw => rw [lie_add, hz, hw, add_zero]
    | smul _ _ _ hz => rw [lie_smul, hz, smul_zero]
  have hcomm : (complexLieExp (E := E) (G := G) ''
      (complexSpanLieSubalgebra E G K : Set _)).Pairwise Commute := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ _
    rw [complexSpanLieSubalgebra_def] at hX hY
    have hXY : ⁅X, Y⁆ = 0 := hM X hX Y hY
    change complexLieExp X * complexLieExp Y = complexLieExp Y * complexLieExp X
    rw [← complexLieExp_add_of_lie_eq_zero hXY,
      ← complexLieExp_add_of_lie_eq_zero (by rw [← lie_skew Y X, hXY, neg_zero]), add_comm]
  rw [complexSpanIntegralSubgroup_def]; exact Subgroup.isMulCommutative_closure hcomm

private lemma lieExp_real_map_complex {E G E' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    [TopologicalSpace G'] [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℂ, E') ω G']
    [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E') ∞ G'] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [T2Space G] [T2Space G']
    [BoundarylessManifold 𝓘(ℝ, E) G] [BoundarylessManifold 𝓘(ℝ, E') G']
    (f : G →* G') (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f)
    (D : LeftInvariantDerivation 𝓘(ℝ, E) G) (t : ℝ) :
    lieExp (I := 𝓘(ℝ, E')) (t • realificationDerivationEquiv (E := E') (G := G')
      (complexLieHomOfHolomorphic f hf ((realificationDerivationEquiv (E := E) (G := G)).symm D)))
      = f (lieExp (I := 𝓘(ℝ, E)) (t • D)) := by
  let r := realificationDerivationEquiv (E := E) (G := G)
  let r' := realificationDerivationEquiv (E := E') (G := G')
  let df := complexLieHomOfHolomorphic f hf
  have h1 : complexLieExp (E := E') (G := G') (t • df (r.symm D)) =
      lieExp (I := 𝓘(ℝ, E')) (t • r' (df (r.symm D))) := by rw [complexLieExp_def, map_smul]
  have h2 : complexLieExp (E := E) (G := G) ((t : ℂ) • r.symm D) =
      lieExp (I := 𝓘(ℝ, E)) (t • D) := by
    rw [complexLieExp_def, show (t : ℂ) • r.symm D = t • r.symm D from
      (algebraMap_smul ℂ t _).symm, map_smul, r.apply_symm_apply]
  have hlin : df ((t : ℂ) • r.symm D) = t • df (r.symm D) := by
    rw [map_smul]; exact algebraMap_smul ℂ t _
  rw [← h1, ← hlin, ← map_complexLieExp_hom f hf, h2]

/-- If a holomorphic homomorphism `f : G →* G'` restricts to a topological group isomorphism
`e : K ≃ₜ* K'` onto a subgroup `K' ≤ G'` (with `K` closed), then `f` maps
`complexSpanIntegralSubgroup E G K` onto `complexSpanIntegralSubgroup E' G' K'`. -/
theorem map_complexSpanIntegralSubgroup_eq {E G E' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    [TopologicalSpace G'] [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℂ, E') ω G']
    (f : G →* G') (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) {K' : Subgroup G'}
    (e : K ≃ₜ* K') (he : ∀ x : K, (e x : G') = f x.val) :
    (complexSpanIntegralSubgroup E G K).map f = complexSpanIntegralSubgroup E' G' K' := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : LieGroup 𝓘(ℝ, E') ∞ G' := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : FiniteDimensional ℝ E' := Module.Finite.trans ℂ E'
  let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ := t2Space_of_complexLieGroup (E := E') (n := ω) (G := G')
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : BoundarylessManifold 𝓘(ℝ, E') G' := ContMDiffMul.boundarylessManifold
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
  let _ : LieGroup 𝓘(ℂ, E') (minSmoothness ℂ 3) G' := LieGroup.of_le le_top
  let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E') ω (G := G')
  let _ : LocallyCompactSpace G := locallyCompactSpace_of_complexLieGroup (E := E) (G := G)
  let _ : LocallyCompactSpace K := hK.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : LocallyCompactSpace K' := e.symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  have hK' : IsClosed (K' : Set G') := K'.isClosed_of_weaklyLocallyCompactSpace
  let r := realificationDerivationEquiv (E := E) (G := G)
  let r' := realificationDerivationEquiv (E := E') (G := G')
  let df := complexLieHomOfHolomorphic f hf
  have himg_alg : Submodule.map df.toLinearMap (complexSpanLieSubalgebra E G K).toSubmodule =
      (complexSpanLieSubalgebra E' G' K').toSubmodule := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, complexSpanLieSubalgebra_toSubmodule, Submodule.span_le]
      rintro _ ⟨D, hD, rfl⟩
      refine Submodule.subset_span ⟨r' (df (r.symm D)), ?_, r'.symm_apply_apply _⟩
      rw [SetLike.mem_coe, mem_lieSubalgebraOfSubgroup hK']; intro t
      have htK := lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hK hD t
      rw [lieExp_real_map_complex f hf D t, ← he ⟨lieExp (I := 𝓘(ℝ, E)) (t • D), htK⟩]
      exact (e ⟨lieExp (I := 𝓘(ℝ, E)) (t • D), htK⟩).property
    · rw [complexSpanLieSubalgebra_toSubmodule, Submodule.span_le]
      rintro _ ⟨D', hD', rfl⟩
      have hK'_mem (t : ℝ) := lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hK' hD' t
      have h1p (t : Multiplicative ℝ) : oneParameterSubgroup (I := 𝓘(ℝ, E')) D' t ∈ K' :=
        Multiplicative.ofAdd.surjective t |>.elim fun u hu ↦ hu ▸
          (oneParameterSubgroup_apply D' (Multiplicative.ofAdd u) ▸ hK'_mem u)
      let γ : ContinuousMonoidHom (Multiplicative ℝ) G :=
        { toFun := fun t ↦ (e.symm ⟨oneParameterSubgroup (I := 𝓘(ℝ, E')) D' t, h1p t⟩ : G)
          map_one' := by simp
          map_mul' := fun s t ↦ by
            rw [show (⟨oneParameterSubgroup (I := 𝓘(ℝ, E')) D' (s * t), h1p _⟩ : K') =
                ⟨_, h1p s⟩ * ⟨_, h1p t⟩ from Subtype.ext (map_mul _ s t),
              map_mul, Subgroup.coe_mul]
          continuous_toFun := continuous_subtypeVal.comp (e.symm.continuous.comp
            ((oneParameterSubgroup (I := 𝓘(ℝ, E')) D').continuous.subtype_mk _)) }
      obtain ⟨D, hD_eq⟩ := oneParameterSubgroup_surjective (I := 𝓘(ℝ, E)) (G := G) γ
      have hD_val (t : ℝ) : lieExp (I := 𝓘(ℝ, E)) (t • D) =
          (e.symm ⟨lieExp (I := 𝓘(ℝ, E')) (t • D'), hK'_mem t⟩ : G) :=
        (oneParameterSubgroup_apply D (Multiplicative.ofAdd t) ▸ congrArg (fun φ :
          ContinuousMonoidHom (Multiplicative ℝ) G ↦ φ (Multiplicative.ofAdd t)) hD_eq).trans
          (congrArg (fun k : K ↦ (k : G)) <| congrArg e.symm <|
            Subtype.ext (oneParameterSubgroup_apply D' (Multiplicative.ofAdd t)))
      have hD : D ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K :=
        (mem_lieSubalgebraOfSubgroup hK).mpr fun t ↦ (hD_val t).symm ▸ (e.symm _).property
      refine ⟨r.symm D, Submodule.subset_span ⟨D, hD, rfl⟩, r'.injective ?_⟩
      rw [r'.apply_symm_apply]; apply oneParameterSubgroup_injective (I := 𝓘(ℝ, E')) (G := G')
      ext t; obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective t
      rw [oneParameterSubgroup_apply, oneParameterSubgroup_apply]
      change lieExp (I := 𝓘(ℝ, E')) (t • r' (df (r.symm D))) = lieExp (I := 𝓘(ℝ, E')) (t • D')
      rw [lieExp_real_map_complex f hf D t, hD_val t, ← he (e.symm _), e.apply_symm_apply]
  rw [complexSpanIntegralSubgroup_def, complexSpanIntegralSubgroup_def, MonoidHom.map_closure]
  congr 1; ext y; simp only [Set.mem_image, SetLike.mem_coe]; constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨df X, show df X ∈ (complexSpanLieSubalgebra E' G' K').toSubmodule from
      himg_alg ▸ ⟨X, hX, rfl⟩, (map_complexLieExp_hom f hf X).symm⟩
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨X, hX, rfl⟩ := show Y ∈ Submodule.map df.toLinearMap
      (complexSpanLieSubalgebra E G K).toSubmodule from himg_alg.symm ▸ hY
    exact ⟨complexLieExp X, ⟨X, hX, rfl⟩, map_complexLieExp_hom f hf X⟩

end ComplexSpanSubalgebra

/-! ### 3. Torus complexification dimension and global bijection rigidity -/

section TorusRigidity

private lemma mfderiv_apply_piFin_one {ι : Type*} [Fintype ι] {E : ι → Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (E i) (G i)]
    (x : ∀ k, G k) (i : ι) (u : TangentSpace 𝓘(ℂ, ∀ k, E k) x) :
    tangentSpaceCastModel 𝓘(ℂ, E i) (x i)
      (mfderiv 𝓘(ℂ, ∀ k, E k) 𝓘(ℂ, E i) (fun y : ∀ k, G k ↦ y i) x u) =
      (tangentSpaceCastModel 𝓘(ℂ, ∀ k, E k) x u) i := by
  let L_i : TangentSpace 𝓘(ℂ, ∀ k, E k) x →L[ℂ] TangentSpace 𝓘(ℂ, E i) (x i) :=
    (tangentSpaceCastModel 𝓘(ℂ, E i) (x i)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.proj (R := ℂ) (φ := E) i ∘L
      (tangentSpaceCastModel 𝓘(ℂ, ∀ k, E k) x).toContinuousLinearMap
  have hev : writtenInExtChartAt 𝓘(ℂ, ∀ k, E k) 𝓘(ℂ, E i) x (fun y : ∀ k, G k ↦ y i) =ᶠ[
      𝓝 (extChartAt 𝓘(ℂ, ∀ k, E k) x x)] (fun z : ∀ k, E k ↦ z i) := by
    filter_upwards [(isOpen_set_pi Set.finite_univ fun k _ ↦
        (chartAt (E k) (x k)).open_target).mem_nhds fun k _ ↦
        (chartAt (E k) (x k)).map_source (mem_chart_source (E k) (x k))] with z hz
    simp [writtenInExtChartAt, extChartAt, (chartAt (E i) (x i)).right_inv (hz i trivial)]
  have hL_eq : (tangentSpaceCastModel 𝓘(ℂ, E i) (x i)).toContinuousLinearMap ∘L L_i ∘L
      (tangentSpaceCastModel 𝓘(ℂ, ∀ k, E k) x).symm.toContinuousLinearMap =
      ContinuousLinearMap.proj (R := ℂ) (φ := E) i := by ext; simp [L_i]
  rw [HasMFDerivAt.mfderiv ⟨(continuous_apply i).continuousAt, hL_eq ▸
    ((ContinuousLinearMap.proj (R := ℂ) (φ := E) i).hasFDerivAt.congr_of_eventuallyEq
      hev).hasFDerivWithinAt⟩]; simp [L_i]

private lemma complexLieExp_units_coe (z : GroupLieAlgebra 𝓘(ℂ, ℂ) ℂˣ) :
    (complexLieExp (E := ℂ) (G := ℂˣ) z : ℂ) =
      Complex.exp (tangentSpaceCastModel 𝓘(ℂ, ℂ) (1 : ℂˣ) z) := by
  let _ : LieGroup 𝓘(ℝ, ℂ) ω ℂˣ := lieGroup_real_omega
  let _ : LieGroup 𝓘(ℝ, ℂ) ∞ ℂˣ := lieGroup_real_infty
  let _ : LieGroup 𝓘(ℝ, ℂ) (minSmoothness ℝ 3) ℂˣ := LieGroup.of_le le_top
  let _ : FiniteDimensional ℝ ℂ := Module.Finite.trans ℂ ℂ
  let X := realificationDerivationEquiv (E := ℂ) (G := ℂˣ) z
  have h2 := congrArg (fun φ : ContinuousMonoidHom (Multiplicative ℝ) ℂˣ ↦
    (φ (Multiplicative.ofAdd (1 : ℝ)) : ℂ)) (oneParameterSubgroup_eq_expUnitHom X)
  rw [oneParameterSubgroup_apply, one_smul, ← complexLieExp_def] at h2
  rw [h2, TauCeti.coe_expUnitHom_complex, Complex.ofReal_one, one_mul, unitsLieAlgebraEquiv_apply]
  have he := leftInvariantDerivationLieEquivGroupLieAlgebra_apply (I := 𝓘(ℝ, ℂ)) (G := ℂˣ)
    BoundarylessManifold.isInteriorPoint X
  refine congrArg Complex.exp ((congrArg (fun u : GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ ↦ (u : ℂ))
    (leftInvariantDerivationLieEquivGroupLieAlgebra_apply (I := 𝓘(ℝ, ℂ)) (G := ℂˣ)
      BoundarylessManifold.isInteriorPoint X)).symm.trans ?_)
  rw [show X = realificationDerivationEquiv (E := ℂ) (G := ℂˣ) z from rfl,
    realificationDerivationEquiv_apply, realificationDerivationLieEquiv_apply,
    ← leftInvariantDerivationLieEquivGroupLieAlgebra_symm_apply
      BoundarylessManifold.isInteriorPoint, LieEquiv.apply_symm_apply,
    restrictScalarsLieEquiv_apply, TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv_apply,
    AddEquiv.apply_symm_apply]; rfl

private lemma complexLieExp_pi_units_apply {n : ℕ} (v : Fin n → ℂ) (i : Fin n) :
    ((complexLieExp (E := Fin n → ℂ) (G := Fin n → ℂˣ)
        ((tangentSpaceCastModel 𝓘(ℂ, Fin n → ℂ) (1 : Fin n → ℂˣ)).symm v) i : ℂˣ) : ℂ) =
      Complex.exp (v i) := by
  let eLie := tangentSpaceCastModel 𝓘(ℂ, Fin n → ℂ) (1 : Fin n → ℂˣ)
  let proj : (Fin n → ℂˣ) →* ℂˣ := Pi.evalMonoidHom (fun _ : Fin n ↦ ℂˣ) i
  have hcast : ∀ {y : ℂˣ} (_ : y = 1) (u : TangentSpace 𝓘(ℂ, ℂ) y), tangentSpaceCastModel
      𝓘(ℂ, ℂ) 1 (tangentSpaceCast 𝓘(ℂ, ℂ) y 1 u) = tangentSpaceCastModel 𝓘(ℂ, ℂ) y u := by
    rintro y rfl u; exact congrArg _ (eq_of_heq (TauCeti.heq_tangentSpaceCast rfl u))
  have hv : tangentSpaceCastModel 𝓘(ℂ, ℂ) (1 : ℂˣ) ((tangentSpaceCast 𝓘(ℂ, ℂ) (proj 1) 1)
      (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) proj 1 (eLie.symm v))) = v i := by
    rw [hcast (map_one proj), show (proj : (Fin n → ℂˣ) → ℂˣ) = fun y ↦ y i from rfl]
    simpa [eLie] using (mfderiv_apply_piFin_one (1 : Fin n → ℂˣ) i (eLie.symm v)).trans
      (congrFun (eLie.apply_symm_apply v) i)
  change ((proj (complexLieExp (eLie.symm v)) : ℂˣ) : ℂ) = Complex.exp (v i)
  rw [map_complexLieExp proj (mdifferentiable_apply_piFin i) (eLie.symm v),
    complexLieExp_units_coe, hv]

/-- For a compact subgroup `K` contained in a closed complex Lie subgroup `A ≤ G` biholomorphic
to `(Fin a → ℂˣ) × Multiplicative (Fin b → ℂ)`, the projection of `K` into the vector factor
`Multiplicative (Fin b → ℂ)` is trivial. -/
theorem isCompact_snd_eq_bot_of_pi_units_prod_multiplicative
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {A : Subgroup G} (hA : IsComplexLieSubgroup E A) {a b : ℕ}
    (e : let _ := hA.chartedSpace
      ComplexLieEquiv hA.modelSubmodule A ((Fin a → ℂ) × (Fin b → ℂ))
        ((Fin a → ℂˣ) × Multiplicative (Fin b → ℂ)))
    {K : Subgroup G} (_hKA : K ≤ A) (hK : IsCompact (K : Set G)) :
    let _ := hA.chartedSpace
    let π₂ : A →* Multiplicative (Fin b → ℂ) :=
      (MonoidHom.snd (Fin a → ℂˣ) (Multiplicative (Fin b → ℂ))).comp e.toMulEquiv.toMonoidHom
    (K.comap A.subtype).map π₂ = ⊥ := by
  let _ := hA.chartedSpace; let _ := hA.lieGroup
  let π₂ : A →* Multiplicative (Fin b → ℂ) :=
    (MonoidHom.snd (Fin a → ℂˣ) (Multiplicative (Fin b → ℂ))).comp e.toMulEquiv.toMonoidHom
  have himg := (hA.isClosedEmbedding_subtypeVal.isCompact_preimage hK).image
    (continuous_snd.comp (e.coe_toHomeomorph ▸ e.toHomeomorph.continuous))
  change IsCompact (π₂ '' ((K.comap A.subtype : Subgroup A) : Set A)) at himg
  rw [← Subgroup.coe_map] at himg; exact eq_bot_of_isCompact_multiplicative himg

private lemma finrank_lieSubalgebra_comap_eq {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [FiniteDimensional ℝ E] [T2Space G]
    [BoundarylessManifold 𝓘(ℝ, E) G] {A : Subgroup G} (hA : IsComplexLieSubgroup E A)
    {K : Subgroup G} (hKA : K ≤ A) (hK : IsCompact (K : Set G)) :
    let _ := hA.chartedSpace; let _ := hA.lieGroup
    let _ : LieGroup 𝓘(ℝ, hA.modelSubmodule) ∞ A := lieGroup_real_infty
    let _ : FiniteDimensional ℝ hA.modelSubmodule := Module.Finite.trans ℂ hA.modelSubmodule
    let _ := t2Space_of_complexLieGroup (E := hA.modelSubmodule) (n := ω) (G := A)
    let _ : BoundarylessManifold 𝓘(ℝ, hA.modelSubmodule) A := ContMDiffMul.boundarylessManifold
    Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K) =
      Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, hA.modelSubmodule))
        (K.comap A.subtype)) := by
  let _ := hA.chartedSpace; let _ := hA.lieGroup
  let _ : FiniteDimensional ℝ hA.modelSubmodule := Module.Finite.trans ℂ hA.modelSubmodule
  let _ : LieGroup 𝓘(ℝ, hA.modelSubmodule) ∞ A := lieGroup_real_infty
  let _ := t2Space_of_complexLieGroup (E := hA.modelSubmodule) (n := ω) (G := A)
  let _ : BoundarylessManifold 𝓘(ℝ, hA.modelSubmodule) A := ContMDiffMul.boundarylessManifold
  let K_A : Subgroup A := K.comap A.subtype
  have hKA_closed : IsClosed (K_A : Set A) :=
    (hA.isClosedEmbedding_subtypeVal.isCompact_preimage hK).isClosed
  have hK_closed : IsClosed (K : Set G) := hK.isClosed
  let ιA : ContMDiffMonoidMorphism 𝓘(ℝ, hA.modelSubmodule) 𝓘(ℝ, E) ∞ A G :=
    ({ toMonoidHom := A.subtype, continuous_toFun := continuous_subtypeVal } :
      A →ₜ* G).toContMDiffMonoidMorphism 𝓘(ℝ, hA.modelSubmodule) 𝓘(ℝ, E)
  have hιA_exp (Y : LeftInvariantDerivation 𝓘(ℝ, hA.modelSubmodule) A) (t : ℝ) :
      lieExp (I := 𝓘(ℝ, E)) (t • lieMap ιA Y) =
        ((lieExp (I := 𝓘(ℝ, hA.modelSubmodule)) (t • Y) : A) : G) := by
    rw [← map_smul, ← map_lieExp ιA (t • Y),
      ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]; rfl
  let ψ : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, hA.modelSubmodule)) K_A →ₗ[ℝ]
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K :=
    { toFun := fun Y ↦ ⟨lieMap ιA Y.val, (mem_lieSubalgebraOfSubgroup hK_closed).mpr fun t ↦
        hιA_exp Y.val t ▸ lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hKA_closed Y.property t⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hψ_inj : Function.Injective ψ := fun _ _ hY ↦ Subtype.ext <|
    ContMDiffMonoidMorphism.lieMap_injective_of_mfderiv_injective ιA (by
      have hιA_coe : (ιA : A → G) = Subtype.val := by ext; simp [ιA]; rfl
      have h := TauCeti.injective_mfderiv_restrictScalars ℝ (hA.injective_mfderiv_subtypeVal 1)
      rw [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at h
      rwa [mfderiv_congr hιA_coe])
      (congrArg Subtype.val hY)
  have hψ_surj : Function.Surjective ψ := fun D ↦ by
    have hD_mem (t : Multiplicative ℝ) : oneParameterSubgroup (I := 𝓘(ℝ, E)) D.val t ∈ A :=
      Multiplicative.ofAdd.surjective t |>.elim fun u hu ↦ hu ▸ (oneParameterSubgroup_apply D.val
        (Multiplicative.ofAdd u) ▸ hKA (lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hK_closed
          D.property u))
    let γ : ContinuousMonoidHom (Multiplicative ℝ) A :=
      { toFun := fun t ↦ ⟨oneParameterSubgroup (I := 𝓘(ℝ, E)) D.val t, hD_mem t⟩
        map_one' := Subtype.ext (map_one _), map_mul' := fun s t ↦ Subtype.ext (map_mul _ s t)
        continuous_toFun := (oneParameterSubgroup (I := 𝓘(ℝ, E)) D.val).continuous.subtype_mk _ }
    obtain ⟨Y, hY_spec⟩ :=
      oneParameterSubgroup_surjective (I := 𝓘(ℝ, hA.modelSubmodule)) (G := A) γ
    have hY_val (t : ℝ) : ((lieExp (I := 𝓘(ℝ, hA.modelSubmodule)) (t • Y) : A) : G) =
        lieExp (I := 𝓘(ℝ, E)) (t • D.val) :=
      (oneParameterSubgroup_apply Y (Multiplicative.ofAdd t) ▸ congrArg (fun φ :
          ContinuousMonoidHom (Multiplicative ℝ) A ↦
          (φ (Multiplicative.ofAdd t) : G)) hY_spec).trans
        (oneParameterSubgroup_apply D.val (Multiplicative.ofAdd t))
    refine ⟨⟨Y, (mem_lieSubalgebraOfSubgroup hKA_closed).mpr fun t ↦
        show ((lieExp (I := 𝓘(ℝ, hA.modelSubmodule)) (t • Y) : A) : G) ∈ K from
          hY_val t ▸ lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hK_closed D.property t⟩,
      Subtype.ext <| oneParameterSubgroup_injective (I := 𝓘(ℝ, E)) (G := G) <|
        DFunLike.ext _ _ fun t ↦ ?_⟩
    obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective t
    rw [oneParameterSubgroup_apply, oneParameterSubgroup_apply,
      show (ψ ⟨Y, _⟩).val = lieMap ιA Y from rfl, hιA_exp, hY_val t]
  exact (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).finrank_eq.symm

private lemma torus_coord_data {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [FiniteDimensional ℝ E] [T2Space G]
    [BoundarylessManifold 𝓘(ℝ, E) G] {A : Subgroup G} (hA : IsComplexLieSubgroup E A) {a b : ℕ}
    (e : let _ := hA.chartedSpace
      ComplexLieEquiv hA.modelSubmodule A ((Fin a → ℂ) × (Fin b → ℂ))
        ((Fin a → ℂˣ) × Multiplicative (Fin b → ℂ)))
    {K : Subgroup G} (hKA : K ≤ A) (hK : IsCompact (K : Set G)) :
    let _ := hA.chartedSpace; let _ := hA.lieGroup
    let _ : LieGroup 𝓘(ℝ, hA.modelSubmodule) ∞ A := lieGroup_real_infty
    let _ : FiniteDimensional ℝ hA.modelSubmodule := Module.Finite.trans ℂ hA.modelSubmodule
    let _ := t2Space_of_complexLieGroup (E := hA.modelSubmodule) (n := ω) (G := A)
    let _ : BoundarylessManifold 𝓘(ℝ, hA.modelSubmodule) A := ContMDiffMul.boundarylessManifold
    ∃ (coord : Fin a → LeftInvariantDerivation 𝓘(ℝ, hA.modelSubmodule) A →ₗ[ℝ] ℂ)
      (Φ_A : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, hA.modelSubmodule)) (K.comap A.subtype) →ₗ[ℝ]
        (Fin a → ℝ)),
      (∀ (i : Fin a) (Y : LeftInvariantDerivation 𝓘(ℝ, hA.modelSubmodule) A) (t : ℝ),
        ((e (lieExp (I := 𝓘(ℝ, hA.modelSubmodule)) (t • Y))).1 i : ℂ) =
          Complex.exp (t * coord i Y)) ∧
      (∀ Y ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, hA.modelSubmodule)) (K.comap A.subtype),
        ∀ i : Fin a, (coord i Y).re = 0) ∧
      (∀ (Y : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, hA.modelSubmodule)) (K.comap A.subtype)) i,
        Φ_A Y i = (coord i Y.val).im) ∧
      Function.Injective Φ_A ∧
      Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K) =
        Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, hA.modelSubmodule))
          (K.comap A.subtype)) := by
  let _ := hA.chartedSpace; let _ := hA.lieGroup
  let _ : LieGroup 𝓘(ℝ, hA.modelSubmodule) ∞ A := lieGroup_real_infty
  let _ : FiniteDimensional ℝ hA.modelSubmodule := Module.Finite.trans ℂ hA.modelSubmodule
  let _ := t2Space_of_complexLieGroup (E := hA.modelSubmodule) (n := ω) (G := A)
  let _ : BoundarylessManifold 𝓘(ℝ, hA.modelSubmodule) A := ContMDiffMul.boundarylessManifold
  let _ : LieGroup 𝓘(ℝ, ℂ) ω ℂˣ := lieGroup_real_omega
  let _ : LieGroup 𝓘(ℝ, ℂ) ∞ ℂˣ := lieGroup_real_infty
  let _ : BoundarylessManifold 𝓘(ℝ, ℂ) ℂˣ := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ ℂ := Module.Finite.trans ℂ ℂ
  let fstHom : A →ₜ* (Fin a → ℂˣ) :=
    { toMonoidHom := (MonoidHom.fst _ (Multiplicative (Fin b → ℂ))).comp e.toMulEquiv.toMonoidHom
      continuous_toFun := continuous_fst.comp (e.coe_toHomeomorph ▸ e.toHomeomorph.continuous) }
  let proj : Fin a → ContMDiffMonoidMorphism 𝓘(ℝ, hA.modelSubmodule) 𝓘(ℝ, ℂ) ∞ A ℂˣ :=
    fun i ↦ ({ toMonoidHom := (Pi.evalMonoidHom _ i).comp fstHom.toMonoidHom
               continuous_toFun := (continuous_apply i).comp fstHom.continuous } :
      A →ₜ* ℂˣ).toContMDiffMonoidMorphism 𝓘(ℝ, hA.modelSubmodule) 𝓘(ℝ, ℂ)
  let coord : Fin a → LeftInvariantDerivation 𝓘(ℝ, hA.modelSubmodule) A →ₗ[ℝ] ℂ :=
    fun i ↦ unitsLieAlgebraEquiv.toLinearMap.comp (lieMap (proj i)).toLinearMap
  have hcoord_exp (i : Fin a) (Y : LeftInvariantDerivation 𝓘(ℝ, hA.modelSubmodule) A) (t : ℝ) :
      ((e (lieExp (I := 𝓘(ℝ, hA.modelSubmodule)) (t • Y))).1 i : ℂ) =
        Complex.exp (t * coord i Y) := by
    have h2 := congrArg (fun φ : ContinuousMonoidHom (Multiplicative ℝ) ℂˣ ↦
      (φ (Multiplicative.ofAdd t) : ℂ)) (oneParameterSubgroup_eq_expUnitHom (lieMap (proj i) Y))
    rw [oneParameterSubgroup_apply] at h2
    rw [← show ((proj i) _ : ℂ) = ((e _).1 i : ℂ) from by
        rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]; rfl,
      map_lieExp (proj i) (t • Y), map_smul, h2, TauCeti.coe_expUnitHom_complex]; rfl
  let K_A : Subgroup A := K.comap A.subtype
  have hKA_comp := hA.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hbot := isCompact_snd_eq_bot_of_pi_units_prod_multiplicative hA e hKA hK
  have hre_zero : ∀ Y ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, hA.modelSubmodule)) K_A,
      ∀ i : Fin a, (coord i Y).re = 0 := fun Y hY i ↦ by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mp
      (hKA_comp.image (Units.continuous_val.comp
        ((continuous_apply i).comp fstHom.continuous))).isBounded
    have hle (t : ℝ) : Real.exp (t * (coord i Y).re) ≤ R := by
      have hball : ‖((e (lieExp (I := 𝓘(ℝ, hA.modelSubmodule)) (t • Y))).1 i : ℂ)‖ ≤ R := by
        have hm :=
          hR ⟨_, lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hKA_comp.isClosed hY t, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hm; exact hm
      rwa [hcoord_exp, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hball
    by_contra hne
    have hcontra := hle (Real.log (max R 0 + 1) / (coord i Y).re)
    rw [div_mul_cancel₀ _ hne, Real.exp_log (by positivity)] at hcontra
    linarith [le_max_left R 0]
  let Φ_A : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, hA.modelSubmodule)) K_A →ₗ[ℝ] (Fin a → ℝ) :=
    { toFun := fun Y i ↦ (coord i Y.val).im
      map_add' := fun _ _ ↦ funext fun i ↦ by rw [Submodule.coe_add, map_add]; rfl
      map_smul' := fun r Y ↦ funext fun i ↦ by
        rw [SetLike.val_smul, map_smul, Complex.real_smul]; simp }
  have hΦ_A_inj : Function.Injective Φ_A := fun Y₁ Y₂ hY ↦ Subtype.ext <| by
    rw [← sub_eq_zero]; let Y := Y₁.val - Y₂.val
    have hY_mem := (lieSubalgebraOfSubgroup K_A).sub_mem Y₁.property Y₂.property
    have hcoord0 (i : Fin a) : coord i Y = 0 := Complex.ext (hre_zero Y hY_mem i)
      (by have h12 := congrFun hY i; dsimp [Φ_A] at h12; simp [Y, map_sub, h12])
    refine oneParameterSubgroup_injective (I := 𝓘(ℝ, hA.modelSubmodule)) (G := A)
      (DFunLike.ext _ _ fun t ↦ ?_)
    obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective t
    rw [oneParameterSubgroup_apply, oneParameterSubgroup_apply, smul_zero, lieExp_zero]
    apply e.toMulEquiv.injective; rw [map_one]; ext1
    · ext i; change ((e (lieExp (I := 𝓘(ℝ, hA.modelSubmodule)) (t • Y))).1 i : ℂ) = 1
      rw [hcoord_exp, hcoord0, mul_zero, Complex.exp_zero]
    · have hmem : (e (lieExp (I := 𝓘(ℝ, hA.modelSubmodule)) (t • Y))).2 ∈ K_A.map
          ((MonoidHom.snd _ _).comp e.toMulEquiv.toMonoidHom) := Subgroup.mem_map_of_mem _
        (lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hKA_comp.isClosed hY_mem t)
      rwa [hbot, Subgroup.mem_bot] at hmem
  exact ⟨coord, Φ_A, hcoord_exp, hre_zero, fun _ _ ↦ rfl, hΦ_A_inj,
    finrank_lieSubalgebra_comap_eq hA hKA hK⟩

/-- If `K ≤ A` is compact and `A` is biholomorphic to `(Fin a → ℂˣ) × Multiplicative (Fin b → ℂ)`,
then `Module.finrank ℝ (lieSubalgebraOfSubgroup K) ≤ a`. -/
theorem finrank_lieSubalgebra_le_of_isCompact_pi_units_prod_multiplicative
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {A : Subgroup G} (hA : IsComplexLieSubgroup E A) {a b : ℕ}
    (e : let _ := hA.chartedSpace
      ComplexLieEquiv hA.modelSubmodule A ((Fin a → ℂ) × (Fin b → ℂ))
        ((Fin a → ℂˣ) × Multiplicative (Fin b → ℂ)))
    {K : Subgroup G} (hKA : K ≤ A) (hK : IsCompact (K : Set G)) :
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
    let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
    Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K) ≤ a := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  obtain ⟨_, Φ_A, _, _, _, hΦ_inj, hfin_eq⟩ := torus_coord_data hA e hKA hK
  dsimp only; rw [hfin_eq]
  exact (LinearMap.finrank_le_finrank_of_injective hΦ_inj).trans_eq (Module.finrank_fin_fun ℝ)

/-- If `K ≤ A` is compact with `a + b ≤ finrank ℝ (lieSubalgebraOfSubgroup K)`, where `A` is
biholomorphic to `(Fin a → ℂˣ) × Multiplicative (Fin b → ℂ)`, then `b = 0` and
`a = finrank ℝ (lieSubalgebraOfSubgroup K)`. -/
theorem eq_zero_and_eq_finrank_of_isCompact_pi_units_prod_multiplicative
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {A : Subgroup G} (hA : IsComplexLieSubgroup E A) {a b : ℕ}
    (e : let _ := hA.chartedSpace
      ComplexLieEquiv hA.modelSubmodule A ((Fin a → ℂ) × (Fin b → ℂ))
        ((Fin a → ℂˣ) × Multiplicative (Fin b → ℂ)))
    {K : Subgroup G} (hKA : K ≤ A) (hK : IsCompact (K : Set G))
    (hdim : let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
      let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
      let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
      let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
      a + b ≤ Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K)) :
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
    let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
    b = 0 ∧ a = Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K) := by
  have hle := finrank_lieSubalgebra_le_of_isCompact_pi_units_prod_multiplicative hA e hKA hK
  omega

/-- Under the hypotheses of `eq_zero_and_eq_finrank_of_isCompact_pi_units_prod_multiplicative`,
every unit-circle point `(exp (I * y i))` lies in the first-coordinate image of `K`. -/
theorem exp_I_smul_mem_image_of_isCompact_pi_units_prod_multiplicative
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {A : Subgroup G} (hA : IsComplexLieSubgroup E A) {a b : ℕ}
    (e : let _ := hA.chartedSpace
      ComplexLieEquiv hA.modelSubmodule A ((Fin a → ℂ) × (Fin b → ℂ))
        ((Fin a → ℂˣ) × Multiplicative (Fin b → ℂ)))
    {K : Subgroup G} (hKA : K ≤ A) (hK : IsCompact (K : Set G))
    (hdim : let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
      let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
      let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
      let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
      a + b ≤ Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K))
    (y : Fin a → ℝ) :
    ∃ k : A, k.val ∈ K ∧ ∀ i : Fin a,
      ((e k).1 i : ℂ) = Complex.exp (Complex.I * (y i : ℂ)) := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ := hA.chartedSpace; let _ := hA.lieGroup
  let _ : LieGroup 𝓘(ℝ, hA.modelSubmodule) ∞ A := lieGroup_real_infty
  let _ : FiniteDimensional ℝ hA.modelSubmodule := Module.Finite.trans ℂ hA.modelSubmodule
  let _ := t2Space_of_complexLieGroup (E := hA.modelSubmodule) (n := ω) (G := A)
  let _ : BoundarylessManifold 𝓘(ℝ, hA.modelSubmodule) A := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, hA.modelSubmodule) A) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨_, ha_eq⟩ :=
    eq_zero_and_eq_finrank_of_isCompact_pi_units_prod_multiplicative hA e hKA hK hdim
  obtain ⟨coord, Φ_A, hcoord_exp, hre_zero, hΦ_eq, hΦ_inj, hfin_eq⟩ :=
    torus_coord_data hA e hKA hK
  have hKA_closed := (hA.isClosedEmbedding_subtypeVal.isCompact_preimage hK).isClosed
  have hfin_eq' : Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, hA.modelSubmodule))
        (K.comap A.subtype)) = Module.finrank ℝ (Fin a → ℝ) :=
    (hfin_eq.symm.trans ha_eq.symm).trans (Module.finrank_fin_fun ℝ).symm
  obtain ⟨Y, hY_eq⟩ :=
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq').mp hΦ_inj) y
  refine ⟨lieExp (I := 𝓘(ℝ, hA.modelSubmodule)) Y.val,
    lieExp_mem_of_mem_lieSubalgebraOfSubgroup hKA_closed Y.property, fun i ↦ ?_⟩
  have hexp1 := hcoord_exp i Y.val 1; rw [one_smul, Complex.ofReal_one, one_mul] at hexp1
  exact hexp1.trans (congrArg Complex.exp (Complex.ext (by simp [hre_zero Y.val Y.property i])
    (by simp [(hΦ_eq Y i).symm.trans (congrFun hY_eq i)])))

/-- Under the hypotheses of `eq_zero_and_eq_finrank_of_isCompact_pi_units_prod_multiplicative`,
the first-coordinate image of `K` in `Fin a → ℂˣ` is precisely the compact torus `(S¹)^a`. -/
theorem image_fst_eq_unitCircle_of_isCompact_pi_units_prod_multiplicative
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {A : Subgroup G} (hA : IsComplexLieSubgroup E A) {a b : ℕ}
    (e : let _ := hA.chartedSpace
      ComplexLieEquiv hA.modelSubmodule A ((Fin a → ℂ) × (Fin b → ℂ))
        ((Fin a → ℂˣ) × Multiplicative (Fin b → ℂ)))
    {K : Subgroup G} (hKA : K ≤ A) (hK : IsCompact (K : Set G))
    (hdim : let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
      let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
      let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
      let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
      a + b ≤ Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K)) :
    let _ := hA.chartedSpace
    let π₁ : A →* (Fin a → ℂˣ) :=
      (MonoidHom.fst (Fin a → ℂˣ) (Multiplicative (Fin b → ℂ))).comp e.toMulEquiv.toMonoidHom
    ((K.comap A.subtype).map π₁ : Set (Fin a → ℂˣ)) =
      { u : Fin a → ℂˣ | ∀ i : Fin a, ‖(u i : ℂ)‖ = 1 } := by
  let _ := hA.chartedSpace; let _ := hA.lieGroup
  let π₁ : A →* (Fin a → ℂˣ) :=
    (MonoidHom.fst (Fin a → ℂˣ) (Multiplicative (Fin b → ℂ))).comp e.toMulEquiv.toMonoidHom
  have hπ₁_cont : Continuous π₁ :=
    continuous_fst.comp (e.coe_toHomeomorph ▸ e.toHomeomorph.continuous)
  ext u; simp only [SetLike.mem_coe, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype,
    Set.mem_ofPred_eq]; constructor
  · rintro ⟨k, hk, rfl⟩ i
    have himg : IsCompact (((K.comap A.subtype).map π₁ : Subgroup (Fin a → ℂˣ)) :
        Set (Fin a → ℂˣ)) := by
      rw [Subgroup.coe_map]
      exact (hA.isClosedEmbedding_subtypeVal.isCompact_preimage hK).image hπ₁_cont
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mp
      (himg.image (Units.continuous_val.comp (continuous_apply i))).isBounded
    have hpow_le (x : A) (hx : x ∈ K.comap A.subtype) (m : ℕ) : ‖(π₁ x i : ℂ)‖ ^ m ≤ R := by
      simpa [map_pow, Metric.mem_closedBall, dist_zero_right] using hR ⟨π₁ (x ^ m),
        Subgroup.mem_map_of_mem _ ((K.comap A.subtype).pow_mem hx m), rfl⟩
    rcases lt_trichotomy ‖(π₁ k i : ℂ)‖ 1 with hlt | heq | hgt
    · obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt R
        (one_lt_inv₀ (norm_pos_iff.mpr (Units.ne_zero _)) |>.mpr hlt)
      have hinv := hpow_le k⁻¹ ((K.comap A.subtype).inv_mem hk) m
      simp only [map_inv, Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv] at hinv
      exact absurd hinv (not_le_of_gt hm)
    · exact heq
    · obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt R hgt
      exact absurd (hpow_le k hk m) (not_le_of_gt hm)
  · intro hu
    obtain ⟨k, hk, hkeq⟩ :=
      exp_I_smul_mem_image_of_isCompact_pi_units_prod_multiplicative hA e hKA hK hdim
        (fun i ↦ Complex.arg (u i : ℂ))
    refine ⟨k, hk, funext fun i ↦ Units.ext ?_⟩
    have harg := Complex.norm_mul_exp_arg_mul_I (u i : ℂ)
    rw [hu i, Complex.ofReal_one, one_mul, mul_comm (Complex.arg _ : ℂ) Complex.I] at harg
    exact (hkeq i).trans harg

/-- A holomorphic endomorphism `ψ : (Fin n → ℂˣ) →* (Fin n → ℂˣ)` whose differential at `1` is
surjective and which maps the compact torus `(S¹)^n` bijectively onto itself is globally
bijective. -/
theorem bijective_of_holomorphic_pi_units_bij_circle {n : ℕ}
    (ψ : (Fin n → ℂˣ) →* (Fin n → ℂˣ))
    (hψ : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ψ)
    (hdiff : Function.Surjective (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ψ 1))
    (hBij : Set.BijOn ψ { u : Fin n → ℂˣ | ∀ i : Fin n, ‖(u i : ℂ)‖ = 1 }
      { u : Fin n → ℂˣ | ∀ i : Fin n, ‖(u i : ℂ)‖ = 1 }) :
    Function.Bijective ψ := by
  let S : Set (Fin n → ℂˣ) := { u | ∀ i : Fin n, ‖(u i : ℂ)‖ = 1 }
  let eLie := tangentSpaceCastModel 𝓘(ℂ, Fin n → ℂ) (1 : Fin n → ℂˣ)
  let dψ := complexLieHomOfHolomorphic ψ hψ
  let L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    eLie.toLinearMap.comp (dψ.toLinearMap.comp eLie.symm.toLinearMap)
  let expVec (v : Fin n → ℂ) : Fin n → ℂˣ :=
    complexLieExp (E := Fin n → ℂ) (G := Fin n → ℂˣ) (eLie.symm v)
  have hexp_map (v : Fin n → ℂ) : ψ (expVec v) = expVec (L v) := by
    dsimp only [expVec]; rw [show L v = eLie (dψ (eLie.symm v)) from rfl, eLie.symm_apply_apply]
    exact map_complexLieExp_hom ψ hψ (eLie.symm v)
  have hL_surj : Function.Surjective L := fun w ↦ by
    obtain ⟨v, hv⟩ := hdiff (eLie.symm w); refine ⟨eLie v, ?_⟩
    have hcongr : ∀ {y : Fin n → ℂˣ} (_ : y = 1) (u : TangentSpace 𝓘(ℂ, Fin n → ℂ) y),
        eLie (tangentSpaceCast 𝓘(ℂ, Fin n → ℂ) y 1 u) =
          tangentSpaceCastModel 𝓘(ℂ, Fin n → ℂ) y u := by
      rintro y rfl u; exact congrArg eLie (eq_of_heq (TauCeti.heq_tangentSpaceCast rfl u))
    change eLie (dψ (eLie.symm (eLie v))) = w
    rw [ContinuousLinearEquiv.symm_apply_apply, complexLieHomOfHolomorphic_apply,
      hcongr (map_one ψ), (congrArg (tangentSpaceCastModel 𝓘(ℂ, Fin n → ℂ) (ψ 1)) hv),
      map_one ψ, eLie.apply_symm_apply]
  have hL_bij : Function.Bijective L := ⟨LinearMap.injective_iff_surjective.mpr hL_surj, hL_surj⟩
  have hreal : ∀ x : Fin n → ℝ, ∀ i : Fin n, (L (fun j ↦ (x j : ℂ)) i).im = 0 := fun x i ↦ by
    let w : Fin n → ℂ := fun j ↦ (x j : ℂ) * Complex.I
    have hw_S : expVec w ∈ S := fun j ↦ by
      change ‖((complexLieExp (eLie.symm w) j : ℂˣ) : ℂ)‖ = 1
      rw [complexLieExp_pi_units_apply]; simp [w, mul_comm]
    have h1 := (hexp_map w ▸ hBij.mapsTo hw_S) i; simp only [expVec] at h1
    rw [complexLieExp_pi_units_apply, Complex.norm_exp, Real.exp_eq_one_iff] at h1
    have hd := congrArg (fun v : Fin n → ℂ ↦ (v i).im) (map_smul L (-Complex.I) w)
    rw [← show (fun j ↦ (x j : ℂ)) = (-Complex.I) • w from funext fun j ↦
      by simp [w, mul_left_comm]] at hd; simpa [h1] using hd
  have hreal_surj (r : Fin n → ℝ) : ∃ x : Fin n → ℝ, L (fun i ↦ (x i : ℂ)) =
      fun i ↦ (r i : ℂ) := by
    obtain ⟨z, hz⟩ := hL_bij.2 (fun i ↦ (r i : ℂ))
    let x : Fin n → ℝ := fun i ↦ (z i).re; let y : Fin n → ℝ := fun i ↦ (z i).im
    rw [show z = (fun i ↦ (x i : ℂ)) + Complex.I • (fun i ↦ (y i : ℂ)) from
      funext fun i ↦ Complex.ext (by simp [x]) (by simp [y]), map_add, map_smul] at hz
    have hy0 (i : Fin n) : (L (fun j ↦ (y j : ℂ)) i).re = 0 := by
      have him := congrArg Complex.im (congrFun hz i)
      simp only [Pi.add_apply, Complex.add_im, Complex.ofReal_im, Pi.smul_apply, smul_eq_mul,
        Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at him
      linarith [hreal x i]
    exact ⟨x, by rwa [show L (fun j ↦ (y j : ℂ)) = 0 from
      funext fun i ↦ Complex.ext (hy0 i) (hreal y i), smul_zero, add_zero] at hz⟩
  have hfactor (u : Fin n → ℂˣ) : ∃ (x : Fin n → ℝ) (uS : Fin n → ℂˣ), uS ∈ S ∧
      u = expVec (fun i ↦ (x i : ℂ)) * uS := by
    let u₀ : Fin n → ℂˣ := expVec (fun i ↦ (Real.log ‖(u i : ℂ)‖ : ℂ))
    have hu₀ (i : Fin n) : (u₀ i : ℂ) = (‖(u i : ℂ)‖ : ℂ) := by
      simp only [u₀, expVec]; rw [complexLieExp_pi_units_apply, ← Complex.ofReal_exp,
        Real.exp_log (norm_pos_iff.mpr (Units.ne_zero _))]
    refine ⟨fun i ↦ Real.log ‖(u i : ℂ)‖, u₀⁻¹ * u, fun i ↦ ?_, by simp [u₀]⟩
    simp only [Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, hu₀,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Units.ne_zero _))
  refine ⟨fun u₁ u₂ h₁₂ ↦ ?_, fun v ↦ ?_⟩
  · suffices hker : ∀ u : Fin n → ℂˣ, ψ u = 1 → u = 1 from
      eq_of_inv_mul_eq_one (hker _ (by simp [map_mul, map_inv, h₁₂]))
    intro u hu; obtain ⟨x, uS, huS, rfl⟩ := hfactor u; rw [map_mul, mul_eq_one_iff_eq_inv] at hu
    have hre0 (i : Fin n) : (L (fun j ↦ (x j : ℂ)) i).re = 0 := by
      have hinvS : (ψ uS)⁻¹ ∈ S := fun j ↦ by simpa using hBij.mapsTo huS j
      have hi := (hexp_map (fun i ↦ (x i : ℂ)) ▸ hu ▸ hinvS) i
      simp only [expVec] at hi
      rwa [complexLieExp_pi_units_apply, Complex.norm_exp, Real.exp_eq_one_iff] at hi
    have hx0 : (fun i ↦ (x i : ℂ)) = 0 :=
      hL_bij.1 ((funext fun i ↦ Complex.ext (hre0 i) (hreal x i)).trans (map_zero L).symm)
    rw [show expVec (fun i ↦ (x i : ℂ)) = 1 from by simp [expVec, hx0], map_one] at hu
    rw [show expVec (fun i ↦ (x i : ℂ)) = 1 from by simp [expVec, hx0], one_mul]
    exact hBij.injOn huS (fun _ ↦ by simp) ((inv_eq_one.mp hu.symm).trans (map_one ψ).symm)
  · obtain ⟨r, vS, hvS, rfl⟩ := hfactor v; obtain ⟨x, hx⟩ := hreal_surj r
    obtain ⟨uS, _, hψuS⟩ := hBij.surjOn hvS
    exact ⟨expVec (fun i ↦ (x i : ℂ)) * uS, by rw [map_mul, hexp_map, hx, hψuS]⟩

end TorusRigidity

/-! ### 4. Connectedness and simple connectedness lifting across 1 → ℂ → B → B₁ → 1 -/

section HomotopyLift

/-- If `N ◁ G` is a connected normal subgroup of a topological group `G`, and `B₁ ≤ G ⧸ N` is
connected, then `B₁.comap (QuotientGroup.mk' N)` is connected. -/
theorem connectedSpace_comap_of_connected {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {N : Subgroup G} [N.Normal] [ConnectedSpace N]
    (B₁ : Subgroup (G ⧸ N)) [ConnectedSpace B₁] :
    ConnectedSpace (B₁.comap (QuotientGroup.mk' N)) := by
  let π := QuotientGroup.mk' N; let B := B₁.comap π; let p : B → B₁ := fun b ↦ ⟨π b.val, b.property⟩
  have hmem_B (b : B) (n : N) : b.val * n.val ∈ B := by
    change π (b.val * n.val) ∈ B₁; rw [map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff n.val).mpr n.property, mul_one]; exact b.property
  have hp_surj : Function.Surjective p := fun ⟨q, hq⟩ ↦
    let ⟨g, hg⟩ := QuotientGroup.mk'_surjective N q
    ⟨⟨g, show π g ∈ B₁ from hg.symm ▸ hq⟩, Subtype.ext hg⟩
  rw [connectedSpace_iff_clopen]; refine ⟨⟨1⟩, fun U hU ↦ ?_⟩
  by_cases hUne : U = ∅
  · exact Or.inl hUne
  right
  have hU_sat : ∀ b ∈ U, ∀ n : N, (⟨b.val * n.val, hmem_B b n⟩ : B) ∈ U := fun b hbU n ↦
    (isConnected_range ((continuous_const.mul continuous_subtypeVal).subtype_mk _ :
      Continuous fun m : N ↦ (⟨b.val * m.val, hmem_B b m⟩ : B))).isPreconnected.subset_isClopen
      hU ⟨b, ⟨1, Subtype.ext (by simp)⟩, hbU⟩ ⟨n, rfl⟩
  have himg_open (V : Set B) (hV : IsOpen V) : IsOpen (p '' V) := by
    obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp hV
    let O' : Set G := ⋃ n : N, (fun x ↦ x * n.val) '' O
    have hπO'_open : IsOpen (π '' O') := QuotientGroup.isOpenMap_coe _
      (isOpen_iUnion fun n ↦ (Homeomorph.mulRight n.val).isOpenMap O hO_open)
    have himg_eq : p '' V = Subtype.val ⁻¹' (π '' O') := by
      ext ⟨q, hq⟩; refine ⟨fun ⟨b, hbV, hbp⟩ ↦ ⟨b.val, Set.mem_iUnion.mpr
        ⟨1, b.val, (by rw [← hO_eq] at hbV; exact hbV), by simp⟩, congrArg Subtype.val hbp⟩,
        fun ⟨_, hx, hxq⟩ ↦ ?_⟩
      rcases Set.mem_iUnion.mp hx with ⟨n, x, hxO, rfl⟩
      have hπx : π (x * n.val) = π x := by simp [π, QuotientGroup.mk'_apply]
      exact ⟨⟨x, show π x ∈ B₁ by rw [← hπx, hxq]; exact hq⟩,
        by rw [← hO_eq]; exact hxO, Subtype.ext (by dsimp [p]; rw [← hπx, hxq])⟩
    exact himg_eq ▸ hπO'_open.preimage continuous_subtypeVal
  have hdisj : Disjoint (p '' U) (p '' Uᶜ) :=
    Set.disjoint_left.mpr fun _ ⟨b₁, hb₁, h1⟩ ⟨b₂, hb₂, h2⟩ ↦ by
      have hker : b₁.val⁻¹ * b₂.val ∈ N := by
        rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv,
          show QuotientGroup.mk' N b₁.val = (p b₁ : G ⧸ N) from rfl,
          show QuotientGroup.mk' N b₂.val = (p b₂ : G ⧸ N) from rfl,
          congrArg Subtype.val (h1.trans h2.symm), inv_mul_cancel]
      exact hb₂ ((Subtype.ext (by simp) :
        (⟨b₁.val * (b₁.val⁻¹ * b₂.val), _⟩ : B) = b₂) ▸ hU_sat b₁ hb₁ ⟨_, hker⟩)
  have hc : (p '' U)ᶜ = p '' Uᶜ := Set.ext fun q ↦
    ⟨fun hq ↦ let ⟨b, hbq⟩ := hp_surj q; ⟨b, fun hbU ↦ hq ⟨b, hbU, hbq⟩, hbq⟩,
      fun hq h1 ↦ Set.disjoint_left.mp hdisj h1 hq⟩
  obtain ⟨b, hbU⟩ := Set.ne_empty_iff_nonempty.mp hUne
  have hpU_univ := (isClopen_iff.mp ⟨isOpen_compl_iff.mp (hc ▸ himg_open Uᶜ
    hU.isClosed.isOpen_compl), himg_open U hU.isOpen⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨p b, b, hbU, rfl⟩)
  exact Set.eq_univ_iff_forall.mpr fun x ↦ Classical.byContradiction fun hx ↦
    Set.disjoint_left.mp hdisj (hpU_univ.symm ▸ Set.mem_univ (p x)) ⟨x, hx, rfl⟩

/-- If `N ◁ G` is a closed complex Lie subgroup biholomorphic to `Multiplicative ℂ`, and
`B₁ ≤ G ⧸ N` is connected, then `B₁.comap (QuotientGroup.mk' N)` is connected. -/
theorem connectedSpace_comap_of_ker_multiplicative {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {N : Subgroup G} [N.Normal] (eN : N ≃ₜ* Multiplicative ℂ)
    (B₁ : Subgroup (G ⧸ N)) [ConnectedSpace B₁] :
    ConnectedSpace (B₁.comap (QuotientGroup.mk' N)) := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G)
  let eMC : N ≃ₜ ℂ :=
    eN.toHomeomorph.trans ⟨Multiplicative.toAdd, continuous_toAdd, continuous_ofAdd⟩
  let _ : ConnectedSpace N := eMC.symm.connectedSpace_iff.mp inferInstance
  exact connectedSpace_comap_of_connected B₁

private def divPt (M : ℕ) (hM : 0 < M) (k : ℕ) (hk : k ≤ M) : unitInterval :=
  ⟨(k : ℝ) / M, div_nonneg (Nat.cast_nonneg k) (Nat.cast_pos.mpr hM).le,
    div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_pos.mpr hM).le⟩

private lemma exists_localSection_cover {E G X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {N : Subgroup G} [N.Normal] (hN : IsComplexLieSubgroup E N) (B₁ : Subgroup (G ⧸ N))
    [PseudoMetricSpace X] [CompactSpace X] (f : C(X, B₁)) :
    let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G); let _ := hN.quotientChartedSpace
    ∃ (U : X → Set (G ⧸ N)) (s : X → G ⧸ N → G) (M : ℕ) (δ : ℝ),
      0 < M ∧ (1 : ℝ) / M < δ ∧
      (∀ x, IsOpen (U x) ∧ (f x : G ⧸ N) ∈ U x ∧ ContinuousOn (s x) (U x) ∧
        ∀ y ∈ U x, QuotientGroup.mk (s x y) = y) ∧
      (∀ x : X, ∃ x₀ : X, ∀ y ∈ Metric.ball x δ, (f y : G ⧸ N) ∈ U x₀) := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G); let _ := hN.quotientChartedSpace
  choose U s hU_open hU_mem hs_diff hs_sec using fun x : X ↦
    hN.exists_holomorphic_localSection (f x : G ⧸ N)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x ↦ (hU_open x).preimage (continuous_subtypeVal.comp f.continuous))
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hU_mem x⟩)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  exact ⟨U, s, m + 1, δ, Nat.succ_pos m, by simpa using hm,
    fun x ↦ ⟨hU_open x, hU_mem x, (hs_diff x).continuousOn, hs_sec x⟩,
    fun x ↦ hleb x (Set.mem_univ x)⟩

private lemma exists_path_lift_of_ker_multiplicative {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {N : Subgroup G} [N.Normal] (hN : IsComplexLieSubgroup E N)
    (B₁ : Subgroup (G ⧸ N)) (p : C(unitInterval, B₁)) (b₀ : B₁.comap (QuotientGroup.mk' N))
    (hb₀ : QuotientGroup.mk' N b₀.val = (p 0 : G ⧸ N)) :
    ∃ q : C(unitInterval, B₁.comap (QuotientGroup.mk' N)),
      q 0 = b₀ ∧ ∀ t : unitInterval, QuotientGroup.mk' N (q t).val = (p t : G ⧸ N) := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G); let _ := hN.quotientChartedSpace
  let π := QuotientGroup.mk' N; let B := B₁.comap π
  obtain ⟨U, s, M, δ, hM, hM_lt, hUs, hleb⟩ := exists_localSection_cover hN B₁ p
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  choose idx hidx using fun (i : ℕ) (hi : i < M) ↦
    let ⟨x₀, hx₀⟩ := hleb (divPt M hM i hi.le)
    (⟨x₀, fun t hlo hhi ↦ hx₀ t <| by
      have h1 : ((i + 1 : ℕ) : ℝ) / M - (i : ℝ) / M = (1 : ℝ) / M := by push_cast; ring
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      exact lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨by dsimp [divPt]; linarith,
        by dsimp [divPt]; linarith⟩) hM_lt⟩ : ∃ x₀ : unitInterval, ∀ t : unitInterval,
        (i : ℝ) / M ≤ (t : ℝ) → (t : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / M → (p t : G ⧸ N) ∈ U x₀)
  have hstep (i : ℕ) (hi : i < M) (bStart : B)
      (hbStart : π bStart.val = (p (divPt M hM i hi.le) : G ⧸ N)) : ∃ f : C(unitInterval, B),
        f (divPt M hM i hi.le) = bStart ∧ ∀ t : unitInterval, (i : ℝ) / M ≤ (t : ℝ) →
          (t : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / M → π (f t).val = (p t : G ⧸ N) := by
    let lo : ℝ := (i : ℝ) / M; let hiR : ℝ := ((i + 1 : ℕ) : ℝ) / M
    have hlohi : lo ≤ hiR := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hMpos.le
    have hhi1 : hiR ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hi) hMpos.le
    let clamp : unitInterval → unitInterval :=
      fun t ↦ Set.projIcc 0 1 zero_le_one (max lo (min hiR (t : ℝ)))
    have hclamp_coe (t : unitInterval) : (clamp t : ℝ) = max lo (min hiR (t : ℝ)) :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨le_trans (div_nonneg
        (Nat.cast_nonneg _) hMpos.le) (le_max_left _ _),
        max_le (hlohi.trans hhi1) ((min_le_left _ _).trans hhi1)⟩)
    have hclamp_in (t : unitInterval) : (p (clamp t) : G ⧸ N) ∈ U (idx i hi) := hidx i hi
      (clamp t) (hclamp_coe t ▸ le_max_left _ _) (hclamp_coe t ▸ max_le hlohi (min_le_left _ _))
    let sec : unitInterval → G := fun t ↦ s (idx i hi) (p (clamp t) : G ⧸ N)
    have hsec_mk (t : unitInterval) : π (sec t) = (p (clamp t) : G ⧸ N) :=
      (hUs (idx i hi)).2.2.2 _ (hclamp_in t)
    let n₀ : G := (sec (divPt M hM i hi.le))⁻¹ * bStart.val
    have hπ_n₀ : π n₀ = 1 := by
      have hc : clamp (divPt M hM i hi.le) = divPt M hM i hi.le :=
        Subtype.ext (by rw [hclamp_coe]; simp [divPt, lo, min_eq_right hlohi])
      rw [show n₀ = (sec (divPt M hM i hi.le))⁻¹ * bStart.val from rfl, map_mul, map_inv, hsec_mk,
        hc, hbStart, inv_mul_cancel]
    have hsec_cont : Continuous sec := (hUs (idx i hi)).2.2.1.comp_continuous
      (continuous_subtypeVal.comp (p.continuous.comp (continuous_projIcc.comp
        (continuous_const.max (continuous_const.min continuous_subtypeVal))))) hclamp_in
    have hmem (t : unitInterval) : sec t * n₀ ∈ B := by
      change π (sec t * n₀) ∈ B₁; rw [map_mul, hπ_n₀, mul_one, hsec_mk]; exact (p
          (clamp t)).property
    refine ⟨⟨fun t ↦ ⟨sec t * n₀, hmem t⟩, (hsec_cont.mul continuous_const).subtype_mk hmem⟩,
      Subtype.ext (by simp [n₀]), fun t hlo hhi ↦ ?_⟩
    have hct : clamp t = t := Subtype.ext (by rw [hclamp_coe, min_eq_right hhi, max_eq_right hlo])
    change π (sec t * n₀) = (p t : G ⧸ N); rw [map_mul, hπ_n₀, mul_one, hsec_mk, hct]
  have hchain : ∀ (k : ℕ) (hk : k ≤ M), ∃ q : C(unitInterval, B),
      q 0 = b₀ ∧ ∀ t : unitInterval, (t : ℝ) ≤ (k : ℝ) / M → π (q t).val = (p t : G ⧸ N) := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨ContinuousMap.const unitInterval b₀, rfl, fun t ht ↦ ?_⟩
      rw [show t = 0 from Subtype.ext (le_antisymm (by simpa using ht) t.property.1)]; exact hb₀
    | succ k ih =>
      intro hk; obtain ⟨q_k, hqk0, hqk_mk⟩ := ih (Nat.le_of_succ_le hk)
      let t₀ := divPt M hM k (Nat.le_of_succ_le hk)
      obtain ⟨f, hf_start, hf_mk⟩ := hstep k hk (q_k t₀) (hqk_mk t₀ (le_rfl))
      refine ⟨⟨_, Continuous.if_le q_k.continuous f.continuous continuous_subtypeVal
          continuous_const (fun t ht ↦ by rw [show t = t₀ from Subtype.ext ht, hf_start])⟩,
        by simpa [div_nonneg (Nat.cast_nonneg k) hMpos.le] using hqk0, fun t ht ↦ ?_⟩
      dsimp only [ContinuousMap.coe_mk]; split_ifs with hle
      exacts [hqk_mk t hle, hf_mk t (le_of_not_ge hle) ht]
  obtain ⟨q, hq0, hq_mk⟩ := hchain M le_rfl
  exact ⟨q, hq0, fun t ↦ hq_mk t (le_trans t.property.2 (by rw [div_self hMpos.ne']))⟩

private lemma exists_path_lift_with_endpoints {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {N : Subgroup G} [N.Normal] (hN : IsComplexLieSubgroup E N)
    (eN : N ≃ₜ* Multiplicative ℂ) (B₁ : Subgroup (G ⧸ N))
    (p : C(unitInterval, B₁)) (b₀ b₁ : B₁.comap (QuotientGroup.mk' N))
    (hb₀ : QuotientGroup.mk' N b₀.val = (p 0 : G ⧸ N))
    (hb₁ : QuotientGroup.mk' N b₁.val = (p 1 : G ⧸ N)) :
    ∃ q : Path b₀ b₁, ∀ t : unitInterval, QuotientGroup.mk' N (q t).val = (p t : G ⧸ N) := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G)
  let π := QuotientGroup.mk' N; let B := B₁.comap π
  have hN_sub_B (n : N) : (n : G) ∈ B := by
    change π n.val ∈ B₁; rw [QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff n.val).mpr n.property]; simp
  obtain ⟨q₀, hq₀, hq₀_mk⟩ := exists_path_lift_of_ker_multiplicative hN B₁ p b₀ hb₀
  have hn_mem : (q₀ 1).val⁻¹ * b₁.val ∈ N := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv, hq₀_mk 1, hb₁,
      inv_mul_cancel]
  let z : ℂ := Multiplicative.toAdd (eN ⟨(q₀ 1).val⁻¹ * b₁.val, hn_mem⟩)
  let nCorr : unitInterval → N := fun t ↦ eN.symm (Multiplicative.ofAdd ((t : ℝ) • z))
  refine ⟨⟨⟨fun t ↦ q₀ t * ⟨(nCorr t).val, hN_sub_B (nCorr t)⟩,
      ((continuous_subtypeVal.comp q₀.continuous).mul (continuous_subtypeVal.comp
        (eN.symm.continuous.comp (continuous_ofAdd.comp
          (continuous_subtypeVal.smul continuous_const))))).subtype_mk _⟩,
    Subtype.ext (by simp [nCorr, hq₀]),
    Subtype.ext (by change (q₀ 1).val * (nCorr 1).val = b₁.val; simp [nCorr, z])⟩, fun t ↦ ?_⟩
  change π ((q₀ t).val * (nCorr t).val) = (p t : G ⧸ N)
  rw [map_mul, hq₀_mk t, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr
      (nCorr t).property,
    mul_one]

private lemma homotopy_of_subsquare_lift {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {N : Subgroup G} [N.Normal] (eN : N ≃ₜ* Multiplicative ℂ)
    (B₁ : Subgroup (G ⧸ N)) (U : Set (G ⧸ N)) (s : G ⧸ N → G)
    (hs_cont : ContinuousOn s U) (hs_sec : ∀ y ∈ U, QuotientGroup.mk (s y) = y)
    (F_sq : C(unitInterval × unitInterval, B₁))
    (hF_in : ∀ p : unitInterval × unitInterval, (F_sq p : G ⧸ N) ∈ U)
    {a₀₀ a₀₁ a₁₀ a₁₁ : B₁.comap (QuotientGroup.mk' N)}
    (p₀ : Path a₀₀ a₀₁) (p₁ : Path a₁₀ a₁₁) (α₀ : Path a₀₀ a₁₀) (α₁ : Path a₀₁ a₁₁)
    (hp₀ : ∀ t, QuotientGroup.mk' N (p₀ t).val = (F_sq (0, t) : G ⧸ N))
    (hp₁ : ∀ t, QuotientGroup.mk' N (p₁ t).val = (F_sq (1, t) : G ⧸ N))
    (hα₀ : ∀ u, QuotientGroup.mk' N (α₀ u).val = (F_sq (u, 0) : G ⧸ N))
    (hα₁ : ∀ u, QuotientGroup.mk' N (α₁ u).val = (F_sq (u, 1) : G ⧸ N)) :
    (p₀.trans α₁).Homotopic (α₀.trans p₁) := by
  let π := QuotientGroup.mk' N; let B := B₁.comap π
  let γ₁ : Path a₀₀ a₁₁ := p₀.trans α₁; let γ₂ : Path a₀₀ a₁₁ := α₀.trans p₁
  let proj2 (v : unitInterval) : unitInterval := Set.projIcc 0 1 zero_le_one (2 * (v : ℝ))
  let proj2s (v : unitInterval) : unitInterval := Set.projIcc 0 1 zero_le_one (2 * (v : ℝ) - 1)
  let c₁Fun : unitInterval → unitInterval × unitInterval :=
    fun v ↦ if (v : ℝ) ≤ 1 / 2 then (0, proj2 v) else (proj2s v, 1)
  let c₂Fun : unitInterval → unitInterval × unitInterval :=
    fun v ↦ if (v : ℝ) ≤ 1 / 2 then (proj2 v, 0) else (1, proj2s v)
  have hp2 : Continuous proj2 :=
    continuous_projIcc.comp (continuous_const.mul continuous_subtypeVal)
  have hp2s : Continuous proj2s :=
    continuous_projIcc.comp ((continuous_const.mul continuous_subtypeVal).sub continuous_const)
  have hc₁_cont : Continuous c₁Fun := Continuous.if_le (continuous_const.prodMk hp2)
    (hp2s.prodMk continuous_const) continuous_subtypeVal continuous_const
    (fun v hv ↦ by ext <;> simp [proj2, proj2s, hv])
  have hc₂_cont : Continuous c₂Fun := Continuous.if_le (hp2.prodMk continuous_const)
    (continuous_const.prodMk hp2s) continuous_subtypeVal continuous_const
    (fun v hv ↦ by ext <;> simp [proj2, proj2s, hv])
  have htrans_mk {x y z : B} (q₁ : Path x y) (q₂ : Path y z)
      (c g₁ g₂ : unitInterval → unitInterval × unitInterval)
      (hc_def : ∀ v, c v = if (v : ℝ) ≤ 1 / 2 then g₁ (proj2 v) else g₂ (proj2s v))
      (hq₁ : ∀ t, π (q₁ t).val = (F_sq (g₁ t) : G ⧸ N))
      (hq₂ : ∀ t, π (q₂ t).val = (F_sq (g₂ t) : G ⧸ N)) (v : unitInterval) :
      π ((q₁.trans q₂) v).val = (F_sq (c v) : G ⧸ N) := by
    by_cases hv : (v : ℝ) ≤ 1 / 2
    · let t₀ : unitInterval := ⟨2 * (v : ℝ), by linarith [v.property.1], by linarith⟩
      rw [Path.trans_apply_of_eq_two_mul q₁ q₂ t₀ rfl, hq₁ t₀, hc_def,
        ite_eq_left_iff.mpr fun h ↦ absurd hv h,
        show proj2 v = t₀ from Set.projIcc_of_mem zero_le_one t₀.property]
    · let u₀ : unitInterval := ⟨2 * (v : ℝ) - 1, by linarith, by linarith [v.property.2]⟩
      rw [Path.trans_apply_of_eq_two_mul_sub_one q₁ q₂ u₀ rfl, hq₂ u₀, hc_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hv,
        show proj2s v = u₀ from Set.projIcc_of_mem zero_le_one u₀.property]
  have hc₁_mk := htrans_mk p₀ α₁ c₁Fun (fun t ↦ (0, t)) (fun u ↦ (u, 1)) (fun _ ↦ rfl) hp₀ hα₁
  have hc₂_mk := htrans_mk α₀ p₁ c₂Fun (fun u ↦ (u, 0)) (fun t ↦ (1, t)) (fun _ ↦ rfl) hα₀ hp₁
  let H_sq : unitInterval × unitInterval → unitInterval × unitInterval := fun ⟨u, v⟩ ↦
    (Set.Icc.convexComb (c₁Fun v).1 (c₂Fun v).1 u, Set.Icc.convexComb (c₁Fun v).2 (c₂Fun v).2 u)
  have hcc_cont (f g : unitInterval → unitInterval) (hf : Continuous f) (hg : Continuous g) :
      Continuous fun p : unitInterval × unitInterval ↦ Set.Icc.convexComb (f p.2) (g p.2) p.1 :=
    (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
      (continuous_subtypeVal.comp (hf.comp continuous_snd))).add
      ((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp (hg.comp continuous_snd)))).subtype_mk _
  have hH_cont : Continuous H_sq := Continuous.prodMk
    (hcc_cont _ _ (continuous_fst.comp hc₁_cont) (continuous_fst.comp hc₂_cont))
    (hcc_cont _ _ (continuous_snd.comp hc₁_cont) (continuous_snd.comp hc₂_cont))
  have hn_mem (c : unitInterval → unitInterval × unitInterval) (γ : Path a₀₀ a₁₁)
      (hc_mk : ∀ v, π (γ v).val = (F_sq (c v) : G ⧸ N)) (v : unitInterval) :
      (s (F_sq (c v) : G ⧸ N))⁻¹ * (γ v).val ∈ N := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv, hc_mk v,
      QuotientGroup.mk'_apply, hs_sec _ (hF_in _), inv_mul_cancel]
  have hn_cont (c : unitInterval → unitInterval × unitInterval) (hc : Continuous c)
      (γ : Path a₀₀ a₁₁) (hmk : ∀ v, π (γ v).val = (F_sq (c v) : G ⧸ N)) : Continuous fun v ↦
      Multiplicative.toAdd (eN ⟨(s (F_sq (c v) : G ⧸ N))⁻¹ * (γ v).val, hn_mem c γ hmk v⟩) :=
    continuous_toAdd.comp (eN.continuous.comp (((hs_cont.comp_continuous
      (continuous_subtypeVal.comp (F_sq.continuous.comp hc))
      (fun v ↦ hF_in _)).inv.mul (continuous_subtypeVal.comp γ.continuous)).subtype_mk _))
  let n₁ : unitInterval → N := fun v ↦ ⟨_, hn_mem c₁Fun γ₁ hc₁_mk v⟩
  let n₂ : unitInterval → N := fun v ↦ ⟨_, hn_mem c₂Fun γ₂ hc₂_mk v⟩
  let zFun : unitInterval × unitInterval → ℂ := fun ⟨u, v⟩ ↦
    (1 - (u : ℝ)) • Multiplicative.toAdd (eN (n₁ v)) + (u : ℝ) • Multiplicative.toAdd (eN (n₂ v))
  have hz_cont : Continuous zFun := ((continuous_const.sub (continuous_subtypeVal.comp
      continuous_fst)).smul ((hn_cont c₁Fun hc₁_cont γ₁ hc₁_mk).comp continuous_snd)).add
    ((continuous_subtypeVal.comp continuous_fst).smul
      ((hn_cont c₂Fun hc₂_cont γ₂ hc₂_mk).comp continuous_snd))
  let K : unitInterval × unitInterval → B := fun p ↦
    ⟨s (F_sq (H_sq p) : G ⧸ N) * (eN.symm (Multiplicative.ofAdd (zFun p))).val, by
      change π (s (F_sq (H_sq p) : G ⧸ N) * _) ∈ B₁
      rw [map_mul, QuotientGroup.mk'_apply, hs_sec _ (hF_in _), QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff _).mpr (eN.symm _).property, mul_one]; exact (F_sq
            (H_sq p)).property⟩
  have hK_cont : Continuous K := ((hs_cont.comp_continuous (continuous_subtypeVal.comp
      (F_sq.continuous.comp hH_cont)) (fun p ↦ hF_in _)).mul (continuous_subtypeVal.comp
        (eN.symm.continuous.comp (continuous_ofAdd.comp hz_cont)))).subtype_mk _
  have hp2s1 : proj2s 1 = 1 := Subtype.ext (by simp only [proj2s, Set.Icc.coe_one]; norm_num)
  have hc₁_1 : c₁Fun 1 = (1, 1) := by
    dsimp only [c₁Fun]; rw [ite_eq_right_iff.mpr (by simp; norm_num), hp2s1]
  have hc₂_1 : c₂Fun 1 = (1, 1) := by
    dsimp only [c₂Fun]; rw [ite_eq_right_iff.mpr (by simp; norm_num), hp2s1]
  have h_end (u v₀ : unitInterval) (pt : unitInterval × unitInterval) (hc1 : c₁Fun v₀ = pt)
      (hc2 : c₂Fun v₀ = pt) (hγ : γ₁ v₀ = γ₂ v₀) : (K (u, v₀) : G) = (γ₁ v₀).val := by
    have hn12 : n₂ v₀ = n₁ v₀ := Subtype.ext (by simp [n₁, n₂, hc1, hc2, hγ])
    have hz : zFun (u, v₀) = Multiplicative.toAdd (eN (n₁ v₀)) := by
      dsimp only [zFun]; rw [hn12, ← add_smul, sub_add_cancel, one_smul]
    change s (F_sq (H_sq (u, v₀)) : G ⧸ N) * (eN.symm (Multiplicative.ofAdd (zFun (u, v₀)))).val =
      (γ₁ v₀).val
    rw [show H_sq (u, v₀) = pt by ext <;> simp [H_sq, hc1, hc2], hz, ofAdd_toAdd,
      eN.symm_apply_apply]; simp [n₁, hc1]
  have hH0 (v : unitInterval) : H_sq (0, v) = c₁Fun v := by ext <;> simp [H_sq]
  have hH1 (v : unitInterval) : H_sq (1, v) = c₂Fun v := by ext <;> simp [H_sq]
  refine Path.homotopic_of_continuous_square K hK_cont
    (fun v ↦ Subtype.ext <| by dsimp only [K]; rw [hH0]; simp [zFun, n₁, γ₁])
    (fun v ↦ Subtype.ext <| by dsimp only [K]; rw [hH1]; simp [zFun, n₂, γ₂])
    (fun u ↦ Subtype.ext <| (h_end u 0 (0, 0) (by ext <;> simp [c₁Fun, proj2])
      (by ext <;> simp [c₂Fun, proj2]) (by simp [γ₁, γ₂])).trans (congrArg Subtype.val γ₁.source))
    (fun u ↦ Subtype.ext <| (h_end u 1 (1, 1) hc₁_1 hc₂_1 (by simp [γ₁, γ₂])).trans
      (congrArg Subtype.val γ₁.target))

/-- If `N ◁ G` is a normal closed complex Lie subgroup biholomorphic to `Multiplicative ℂ`, and
`B₁ ≤ G ⧸ N` is simply connected, then `B₁.comap (QuotientGroup.mk' N)` is simply connected. -/
theorem simplyConnectedSpace_comap_of_ker_multiplicative {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {N : Subgroup G} [N.Normal] (hN : IsComplexLieSubgroup E N)
    (eN : N ≃ₜ* Multiplicative ℂ) (B₁ : Subgroup (G ⧸ N)) [SimplyConnectedSpace B₁] :
    SimplyConnectedSpace (B₁.comap (QuotientGroup.mk' N)) := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G); let _ := hN.quotientChartedSpace
  let π := QuotientGroup.mk' N; let B := B₁.comap π; have hπ1 : π (1 : B).val = 1 := by simp
  let π_B : C(B, B₁) := ⟨fun b ↦ ⟨π b.val, b.property⟩,
    (QuotientGroup.continuous_mk.comp continuous_subtypeVal).subtype_mk _⟩
  have hN_sub_B (n : N) : (n : G) ∈ B := by
    change π n.val ∈ B₁; rw [QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff n.val).mpr n.property]; simp
  have hpath_conn : PathConnectedSpace B := ⟨⟨1⟩, fun a b ↦
    let ⟨p₁⟩ := PathConnectedSpace.joined (π_B a) (π_B b)
    ⟨(exists_path_lift_with_endpoints hN eN B₁ p₁.toContinuousMap a b
      (congrArg Subtype.val p₁.source).symm (congrArg Subtype.val p₁.target).symm).choose⟩⟩
  rw [simply_connected_iff_loops_nullhomotopic]; refine ⟨hpath_conn, fun x₀ γ ↦ ?_⟩
  suffices h1 : ∀ δ : Path (1 : B) 1, Path.Homotopic δ (Path.refl 1) by
    obtain ⟨p⟩ := PathConnectedSpace.joined (1 : B) x₀
    exact Path.Homotopic.of_conj_nullhomotopic (h1 ((p.trans γ).trans p.symm))
  intro δ
  obtain ⟨F⟩ := (simply_connected_iff_loops_nullhomotopic.mp inferInstance).2 1
    ((δ.map π_B.continuous).cast (Subtype.ext (map_one π).symm) (Subtype.ext (map_one π).symm))
  obtain ⟨U, s, M, δ₀, hM, hM_lt, hUs, hleb⟩ := exists_localSection_cover hN B₁ F.toContinuousMap
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let part : unitInterval.Partition M :=
    { t := fun k ↦ divPt M hM k.val (Nat.lt_succ_iff.mp k.isLt)
      mono := fun _ _ hkl ↦ div_le_div_of_nonneg_right (by exact_mod_cast hkl) hMpos.le
      t_zero := Subtype.ext (by simp [divPt])
      t_last := Subtype.ext (by simp [divPt, hMpos.ne']) }
  have hcell (i j : Fin M) : ∃ x₀ : unitInterval × unitInterval, ∀ u v : unitInterval,
      (F (Set.Icc.convexComb (part.t i.castSucc) (part.t i.succ) u,
        Set.Icc.convexComb (part.t j.castSucc) (part.t j.succ) v) : G ⧸ N) ∈ U x₀ := by
    obtain ⟨x₀, hx₀⟩ := hleb (part.t i.castSucc, part.t j.castSucc)
    have hbd (k : Fin M) (w : unitInterval) : |(Set.Icc.convexComb (part.t k.castSucc)
        (part.t k.succ) w : ℝ) - (part.t k.castSucc : ℝ)| ≤ (1 : ℝ) / M := by
      have h1 : (part.t k.succ : ℝ) - (part.t k.castSucc : ℝ) = (1 : ℝ) / M := by
        simp only [part, divPt, Fin.val_castSucc, Fin.val_succ]; push_cast; ring
      rw [abs_of_nonneg (sub_nonneg.mpr
        (Subtype.coe_le_coe.mpr (Set.Icc.le_convexComb (part.t_castSucc_le_succ k) w)))]
      linarith [Subtype.coe_le_coe.mpr (Set.Icc.convexComb_le (part.t_castSucc_le_succ k) w)]
    exact ⟨x₀, fun u v ↦ hx₀ _ <| by
      rw [Metric.mem_ball, Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq,
        Real.dist_eq]; exact lt_of_le_of_lt (max_le (hbd i u) (hbd j v)) hM_lt⟩
  have hcol : ∀ (k : ℕ) (hk : k ≤ M), ∃ p_k : Path (1 : B) 1,
      (∀ t : unitInterval, π (p_k t).val = (F (divPt M hM k hk, t) : G ⧸ N)) ∧ δ.Homotopic p_k := by
    intro k; induction k with
    | zero =>
      intro hk; refine ⟨δ, fun t ↦ ?_, Path.Homotopic.refl δ⟩
      rw [show divPt M hM 0 hk = 0 from Subtype.ext (by simp [divPt])]
      exact (congrArg Subtype.val (F.apply_zero t)).symm
    | succ k ih =>
      intro hk; obtain ⟨p_k, hp_k_mk, hδ_pk⟩ := ih (Nat.le_of_succ_le hk)
      let p_next_B₁ : C(unitInterval, B₁) := ⟨fun t ↦ F (divPt M hM (k + 1) hk, t),
        F.continuous.comp (continuous_const.prodMk continuous_id)⟩
      obtain ⟨p_next, hp_next_mk⟩ := exists_path_lift_with_endpoints hN eN B₁ p_next_B₁ 1 1
        (hπ1.trans (congrArg Subtype.val (F.eval (divPt M hM (k + 1) hk)).source).symm)
        (hπ1.trans (congrArg Subtype.val (F.eval (divPt M hM (k + 1) hk)).target).symm)
      let i_fin : Fin M := ⟨k, hk⟩
      choose α₀ hα₀_mk using fun (j : Fin (M + 1)) ↦
        exists_path_lift_with_endpoints hN eN B₁ ⟨fun s ↦ F (Set.Icc.convexComb
            (part.t i_fin.castSucc) (part.t i_fin.succ) s, part.t j),
          F.continuous.comp ((Set.Icc.continuous_convexComb _ _).prodMk continuous_const)⟩
          (p_k (part.t j)) (p_next (part.t j))
          (by rw [hp_k_mk]; simp; rfl) (by rw [hp_next_mk]; simp [p_next_B₁]; rfl)
      let α : ∀ j : Fin (M + 1), Path (p_k (part.t j)) (p_next (part.t j)) := fun j ↦
        if hj0 : j = 0 then (Path.refl (1 : B)).cast (by simp [hj0]) (by simp [hj0])
        else if hjM : j = Fin.last M then (Path.refl (1 : B)).cast (by simp [hjM]) (by simp [hjM])
        else α₀ j
      have hα_mk (j : Fin (M + 1)) (s : unitInterval) : π (α j s).val = (F (Set.Icc.convexComb
          (part.t i_fin.castSucc) (part.t i_fin.succ) s, part.t j) : G ⧸ N) := by
        dsimp only [α]; split_ifs with hj0 hjM
        · rw [Path.cast_coe, Path.refl_apply, hπ1, hj0, part.t_zero]
          exact (congrArg Subtype.val (F.eval _).source).symm
        · rw [Path.cast_coe, Path.refl_apply, hπ1, hjM, part.t_last]
          exact (congrArg Subtype.val (F.eval _).target).symm
        · exact hα₀_mk j s
      have h_rect (j : Fin M) :
          ((p_k.subpath (part.t j.castSucc) (part.t j.succ)).trans (α j.succ)).Homotopic
            ((α j.castSucc).trans (p_next.subpath (part.t j.castSucc) (part.t j.succ))) := by
        obtain ⟨x₀, hx₀⟩ := hcell i_fin j
        let F_sq : C(unitInterval × unitInterval, B₁) :=
          ⟨fun p ↦ F (Set.Icc.convexComb (part.t i_fin.castSucc) (part.t i_fin.succ) p.1,
            Set.Icc.convexComb (part.t j.castSucc) (part.t j.succ) p.2),
            F.continuous.comp (((Set.Icc.continuous_convexComb _ _).comp continuous_fst).prodMk
              ((Set.Icc.continuous_convexComb _ _).comp continuous_snd))⟩
        refine homotopy_of_subsquare_lift eN B₁ (U x₀) (s x₀) (hUs x₀).2.2.1 (hUs x₀).2.2.2 F_sq
          (fun p ↦ hx₀ p.1 p.2) _ _ _ _ ?_ ?_ ?_ ?_
        · intro t; rw [Path.coe_subpath, Function.comp_apply, hp_k_mk]; simp [F_sq]; rfl
        · intro t; rw [Path.coe_subpath, Function.comp_apply, hp_next_mk]
          simp [F_sq, p_next_B₁]; rfl
        · intro u; rw [hα_mk j.castSucc u]; simp [F_sq]
        · intro u; rw [hα_mk j.succ u]; simp [F_sq]
      have htrans := Path.Homotopic.trans_of_subpath_trans p_k p_next part α h_rect
      have hM0 : (Fin.last M : Fin (M + 1)) ≠ 0 := fun h ↦ hM.ne' (congrArg Fin.val h)
      rw [show (α 0).cast (by simp) (by simp) = Path.refl (1 : B) by ext t; simp [α],
        show (α (Fin.last M)).cast (by simp) (by simp) = Path.refl (1 : B) by
          ext t; simp [α, hM0]] at htrans
      exact ⟨p_next, hp_next_mk, hδ_pk.trans ((Path.Homotopic.trans_refl p_k).symm.trans
        (htrans.trans (Path.Homotopic.refl_trans p_next)))⟩
  obtain ⟨p_M, hp_M_mk, hδ_pM⟩ := hcol M le_rfl
  have hp_M_N (t : unitInterval) : (p_M t).val ∈ N :=
      (QuotientGroup.eq_one_iff (p_M t).val).mp <| by
    have hmk := hp_M_mk t
    rwa [show divPt M hM M le_rfl = 1 from Subtype.ext (by simp [divPt, hMpos.ne']),
      congrArg Subtype.val (F.apply_one t)] at hmk
  let K_M : unitInterval × unitInterval → B := fun ⟨u, t⟩ ↦ ⟨(eN.symm (Multiplicative.ofAdd
    ((1 - (u : ℝ)) • Multiplicative.toAdd (eN ⟨(p_M t).val, hp_M_N t⟩)))).val, hN_sub_B _⟩
  have hK_M_cont : Continuous K_M := (continuous_subtypeVal.comp (eN.symm.continuous.comp
    (continuous_ofAdd.comp ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)
      ).smul (continuous_toAdd.comp (eN.continuous.comp ((continuous_subtypeVal.comp
        (p_M.continuous.comp continuous_snd)).subtype_mk _))))))).subtype_mk _
  exact hδ_pM.trans (Path.homotopic_of_continuous_square K_M hK_M_cont
    (fun t ↦ Subtype.ext (by simp [K_M])) (fun t ↦ Subtype.ext (by simp [K_M]))
    (fun u ↦ Subtype.ext (by simp [K_M, p_M.source]))
    (fun u ↦ Subtype.ext (by simp [K_M, p_M.target])))

end HomotopyLift

end LieGroup
