module

public import PaperLib.Geometry.Lie.EquivariantTangent
public import PaperLib.Geometry.Lie.MovingFrame.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Geometry.Lie.Tangent.LeftInvariantDerivation
import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
import TauCeti.Geometry.Manifold.Distribution.Transverse
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# The Fels–Olver Existence Criterion for Smooth Moving Frames

This module establishes the converse direction and full equivalence of the Fels–Olver moving-frame
existence theorem, together with concrete witnesses:

1. **Involutivity of free orbit distributions**: `orbitInfinitesimalLinearMap` is injective at
   points with trivial stabilizer, so a basis of `GroupLieAlgebra I G` pushes forward to a smooth
   involutive distribution frame on any open freeness domain `U₁`.
2. **Converse Fels–Olver theorem**: `MovingFrame.existsSmoothMovingFrameNear_of_free_of_regularAt`,
   `MovingFrame.existsSmoothMovingFrameNear_iff_free_and_regularAt`, and
   `MovingFrame.existsSmoothMovingFrameNear_iff_free_and_regularNear` (via Frobenius in product
   coordinates, countable connected-component constancy, and the smooth implicit function theorem).
3. **Concrete non-vacuity and sharpness witnesses**: global translation of `Multiplicative ℝ` on
   `ℝ`, local scaling of `ℝˣ` on `(0, ∞)` near `1`, and non-existence at the fixed point `0`.

## Main declarations

* `MovingFrame.existsSmoothMovingFrameNear_of_free_of_regularAt`
* `MovingFrame.existsSmoothMovingFrameNear_iff_free_and_regularAt`
* `MovingFrame.existsSmoothMovingFrameNear_iff_free_and_regularNear`
* `MovingFrame.isSmoothRightMovingFrameOn_multiplicative_real`
* `MovingFrame.isSmoothRightMovingFrameOn_units_real_Ioi`
* `MovingFrame.not_existsSmoothMovingFrameNear_units_real_zero`

## References

* M. Fels and P. J. Olver, *Moving coframes. II. Regularization and theoretical foundations*,
  Acta Appl. Math. 55 (1999), 127–208, Theorem 4.4. DOI: `10.1023/a:1006195823000`.
* M. Fels and P. J. Olver, *Moving coframes. I. A Practical Algorithm*,
  Acta Appl. Math. 51 (1998), 161–213. DOI: `10.1023/a:1005878210297`.
* P. J. Olver, *Equivalence, Invariants, and Symmetry*, Cambridge Univ. Press (1995).
  DOI: `10.1017/cbo9780511609565`.
* Leonid Bedratyuk, *Relative Invariants from Moving Frames on an Extended Manifold*,
  arXiv:2601.06660 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace MovingFrame

section ConverseFelsOlver

open TauCeti

/-- On a boundaryless real manifold, `(extChartAt I x).target` is a neighborhood of
`extChartAt I x x`. -/
private lemma extChartAt_target_mem_nhds_of_boundaryless
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [BoundarylessManifold I X]
    (x : X) :
    (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
  mem_interior_iff_mem_nhds.mp
    (I.isInteriorPoint_iff.mp (BoundarylessManifold.isInteriorPoint (I := I) (x := x)))

/-- In a boundaryless real manifold, every neighborhood of a point contains an open connected
neighborhood. -/
private lemma exists_open_isConnected_subset_of_boundaryless
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [BoundarylessManifold I X]
    {x₀ : X} {N : Set X} (hN : N ∈ 𝓝 x₀) :
    ∃ B : Set X, IsOpen B ∧ x₀ ∈ B ∧ B ⊆ N ∧ IsConnected B := by
  let c := extChartAt I x₀
  have htarget : c.target ∈ 𝓝 (c x₀) := extChartAt_target_mem_nhds_of_boundaryless I x₀
  have hpre : c.symm ⁻¹' N ∈ 𝓝 (c x₀) :=
    (continuousAt_extChartAt_symm x₀).preimage_mem_nhds
      (by simpa [c.left_inv (mem_extChartAt_source x₀)] using hN)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem htarget hpre)
  have hball_target : Metric.ball (c x₀) r ⊆ c.target := hr_sub.trans Set.inter_subset_left
  have hball_N : Metric.ball (c x₀) r ⊆ c.symm ⁻¹' N := hr_sub.trans Set.inter_subset_right
  refine ⟨c.source ∩ c ⁻¹' Metric.ball (c x₀) r,
    isOpen_extChartAt_preimage' x₀ Metric.isOpen_ball,
    ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hr_pos⟩, ?_, ?_⟩
  · intro y ⟨hy_src, hy_ball⟩
    have hyN : c.symm (c y) ∈ N := hball_N hy_ball
    rwa [c.left_inv hy_src] at hyN
  · have himg : c.source ∩ c ⁻¹' Metric.ball (c x₀) r = c.symm '' Metric.ball (c x₀) r := by
      ext y
      constructor
      · intro ⟨hy_src, hy_ball⟩
        exact ⟨c y, hy_ball, c.left_inv hy_src⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨c.map_target (hball_target hw), ?_⟩
        simp only [Set.mem_preimage]
        rwa [c.right_inv (hball_target hw)]
    rw [himg]
    exact ((convex_ball (c x₀) r).isConnected (Metric.nonempty_ball.mpr hr_pos)).image
      c.symm ((continuousOn_extChartAt_symm x₀).mono hball_target)

/-- On a connected countable subset of a normed space over `ℝ`, every two points agree. -/
private lemma subsingleton_of_isPreconnected_countable
    {T : Type*} [NormedAddCommGroup T]
    {s : Set T} (hconn : IsPreconnected s) (hcnt : s.Countable) :
    s.Subsingleton := by
  intro a ha b hb
  by_contra hab
  have hpos : 0 < dist b a := dist_pos.mpr (Ne.symm hab)
  have himg_conn : IsPreconnected ((fun y : T ↦ dist y a) '' s) :=
    hconn.image _ (continuous_id.dist continuous_const).continuousOn
  have himg_cnt : ((fun y : T ↦ dist y a) '' s).Countable := hcnt.image _
  have h0 : (0 : ℝ) ∈ (fun y : T ↦ dist y a) '' s := ⟨a, ha, dist_self a⟩
  have hd : dist b a ∈ (fun y : T ↦ dist y a) '' s := ⟨b, hb, rfl⟩
  have hicc : Set.Icc (0 : ℝ) (dist b a) ⊆ (fun y : T ↦ dist y a) '' s :=
    (isPreconnected_iff_ordConnected.mp himg_conn).out h0 hd
  exact absurd (Cardinal.Real.Icc_countable_iff.mp (himg_cnt.mono hicc)) (not_le_of_gt hpos)

/-- Every point of a boundaryless real manifold has locally connected neighborhoods; hence
every connected component in an open subset `S` is open in `X`. -/
private lemma isOpen_connectedComponentIn_of_boundaryless
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [BoundarylessManifold I X]
    {S : Set X} (hS : IsOpen S) (g : X) :
    IsOpen (connectedComponentIn S g) := by
  rw [isOpen_iff_forall_mem_open]
  intro h hh
  have hhS : h ∈ S := connectedComponentIn_subset S g hh
  obtain ⟨B, hB_open, hhB, hBS, hB_conn⟩ :=
    exists_open_isConnected_subset_of_boundaryless I (hS.mem_nhds hhS)
  refine ⟨B, ?_, hB_open, hhB⟩
  rw [connectedComponentIn_eq hh]
  exact hB_conn.isPreconnected.subset_connectedComponentIn hhB hBS

/-- In a second-countable boundaryless real manifold, any locally constant function on an open
subset `S` takes at most countably many values on `S`. -/
private lemma countable_image_of_locally_constant_on_open
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [BoundarylessManifold I X]
    [SecondCountableTopology X]
    {α : Type*} {f : X → α} {S : Set X} (hS : IsOpen S)
    (hconst : ∀ x ∈ S, f =ᶠ[𝓝 x] fun _ ↦ f x) :
    (f '' S).Countable := by
  classical
  have hcpt_const : ∀ x ∈ S, ∀ y ∈ connectedComponentIn S x, f y = f x := by
    intro x hx y hy
    let U := {z ∈ connectedComponentIn S x | f z = f x}
    have hU_open : IsOpen U := by
      rw [isOpen_iff_forall_mem_open]
      intro z ⟨hzC, hfz⟩
      have hzS : z ∈ S := connectedComponentIn_subset S x hzC
      obtain ⟨N, hNeq, hN_open, hzN⟩ := eventually_nhds_iff.mp (hconst z hzS)
      refine ⟨N ∩ connectedComponentIn S x, fun w ⟨hwN, hwC⟩ ↦ ⟨hwC, ?_⟩,
        hN_open.inter (isOpen_connectedComponentIn_of_boundaryless I hS x), ⟨hzN, hzC⟩⟩
      rw [hNeq w hwN, hfz]
    have hV_open : IsOpen {z ∈ connectedComponentIn S x | f z ≠ f x} := by
      rw [isOpen_iff_forall_mem_open]
      intro z ⟨hzC, hfz⟩
      have hzS : z ∈ S := connectedComponentIn_subset S x hzC
      obtain ⟨t, ht, hto, hzt⟩ := eventually_nhds_iff.mp (hconst z hzS)
      refine ⟨t ∩ connectedComponentIn S x, fun w ⟨hwt, hwC⟩ ↦ ⟨hwC, ?_⟩,
        hto.inter (isOpen_connectedComponentIn_of_boundaryless I hS x), ⟨hzt, hzC⟩⟩
      rwa [ht w hwt]
    have hC_conn : IsPreconnected (connectedComponentIn S x) :=
      isPreconnected_connectedComponentIn
    have hsub : connectedComponentIn S x ⊆ U ∨
        connectedComponentIn S x ⊆ {z ∈ connectedComponentIn S x | f z ≠ f x} := by
      refine hC_conn.subset_or_subset hU_open hV_open ?_ ?_
      · refine Set.disjoint_left.mpr fun z ⟨_, hz1⟩ ⟨_, hz2⟩ ↦ hz2 hz1
      · intro z hz
        by_cases hfz : f z = f x
        · exact Or.inl ⟨hz, hfz⟩
        · exact Or.inr ⟨hz, hfz⟩
    rcases hsub with hsub | hsub
    · exact (hsub hy).2
    · exact absurd rfl (hsub (mem_connectedComponentIn hx)).2
  let ι := {C : Set X // ∃ x ∈ S, C = connectedComponentIn S x}
  have hdisj : Pairwise (Disjoint on fun c : ι ↦ c.val) := by
    rintro ⟨C₁, x₁, hx₁, rfl⟩ ⟨C₂, x₂, hx₂, rfl⟩ hne
    change Disjoint (connectedComponentIn S x₁) (connectedComponentIn S x₂)
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have heq : connectedComponentIn S x₁ = connectedComponentIn S x₂ := by
      have h1 := connectedComponentIn_eq hz₁
      have h2 := connectedComponentIn_eq hz₂
      exact h1.trans h2.symm
    exact hne (Subtype.ext heq)
  have hopen : ∀ c : ι, IsOpen c.val := by
    rintro ⟨_, x, _, rfl⟩
    exact isOpen_connectedComponentIn_of_boundaryless I hS x
  have hne : ∀ c : ι, c.val.Nonempty := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hcnt_ι : Countable ι := hdisj.countable_of_isOpen_disjoint hopen hne
  let val : ι → α := fun c ↦ f c.property.choose
  have himg_sub : f '' S ⊆ Set.range val := by
    rintro _ ⟨x, hx, rfl⟩
    let c : ι := ⟨connectedComponentIn S x, x, hx, rfl⟩
    refine ⟨c, ?_⟩
    have hc_eq : connectedComponentIn S x = connectedComponentIn S c.property.choose :=
      c.property.choose_spec.2
    have hx_mem : x ∈ connectedComponentIn S c.property.choose := by
      rw [← hc_eq]
      exact mem_connectedComponentIn hx
    exact (hcpt_const c.property.choose c.property.choose_spec.1 x hx_mem).symm
  exact (Set.countable_range val).mono himg_sub

/-- When the stabilizer at `x` is trivial, the infinitesimal orbit map
`ξ ↦ fundamentalVectorField J ξ x` is injective. -/
private lemma orbitInfinitesimalLinearMap_injective_of_stabilizer_eq_bot
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J 1 M]
    [T2Space M] [BoundarylessManifold J M] [MulAction G M] [ContMDiffSMul I J 2 G M]
    {x : M} (hstab : MulAction.stabilizer G x = ⊥) :
    Function.Injective (orbitInfinitesimalLinearMap I J (G := G) (M := M) x) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  rw [orbitInfinitesimalLinearMap_apply] at hξ
  have hexp : ∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) • x = x :=
    (mulInvariantExp_smul_smul_eq_iff (I := I) (I' := J) (G := G) (M := M)).mpr hξ
  have hexp1 : ∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) = 1 := fun t ↦ by
    have ht : mulInvariantExp (I := I) (t • ξ) ∈ MulAction.stabilizer G x := hexp t
    rwa [hstab, Subgroup.mem_bot] at ht
  have hderiv := (hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) ξ).mfderiv
  have hfun : (fun t : ℝ ↦ mulInvariantExp (I := I) (t • ξ)) = fun _ ↦ (1 : G) :=
    funext hexp1
  rw [hfun, mfderiv_const] at hderiv
  have h1 := DFunLike.congr_fun hderiv (1 : ℝ)
  change (0 : GroupLieAlgebra I G) = (1 : ℝ) • ξ at h1
  rw [one_smul] at h1
  exact h1.symm

/-- On an open set `U₁` where `G` acts freely, the fundamental vector fields of a basis of
`Lie(G)` form a `C^∞` local frame of the orbit distribution `D_M x = range (orbitInfinitesimal)`. -/
private lemma isDistributionFrameOn_orbitDistribution
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [T2Space M] [BoundarylessManifold J M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    (bE : Module.Basis (Fin (finrank ℝ E)) ℝ (GroupLieAlgebra I G))
    {U₁ : Set M} (hfree : IsFreeActionOn G U₁) :
    let D_M : Π x : M, Submodule ℝ (TangentSpace J x) :=
      fun x ↦ LinearMap.range (orbitInfinitesimalLinearMap I J (G := G) (M := M) x)
    let V : Fin (finrank ℝ E) → Π x : M, TangentSpace J x :=
      fun i x ↦ fundamentalVectorField (I := I) J (bE i) x
    IsDistributionFrameOn J ∞ D_M V U₁ := by
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by simp
  have h2 : (2 : ℕ∞ω) ≤ ∞ := by simp
  have h3 : minSmoothness ℝ 3 ≤ ∞ := by rw [minSmoothness_of_isRCLikeNormedField]; simp
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) h3
  have : LieGroup I 1 G := LieGroup.of_le (n := ∞) h1
  have : IsManifold J 1 M := IsManifold.of_le (n := ∞) h1
  have : ContMDiffSMul I J 2 G M := ContMDiffSMul.of_le (m := ∞) h2
  have : ContMDiffSMul I J 1 G M := ContMDiffSMul.of_le (m := ∞) h1
  intro D_M V
  refine ⟨fun i ↦ (contMDiff_fundamentalVectorField (I := I) (I' := J) (m := ∞) (n := ∞)
      (le_of_eq (by simp)) (bE i)).contMDiffOn, fun {x} hx ↦ ?_, fun {x} hx ↦ ?_⟩
  · have hinj : Function.Injective (orbitInfinitesimalLinearMap I J (G := G) (M := M) x) :=
      orbitInfinitesimalLinearMap_injective_of_stabilizer_eq_bot
        ((isFreeActionOn_iff.mp hfree) x hx)
    have hV_eq : (fun i ↦ V i x) =
        (orbitInfinitesimalLinearMap I J (G := G) (M := M) x) ∘ bE := rfl
    rw [hV_eq]
    exact bE.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hinj)
  · have hrange : Set.range (fun i ↦ V i x) =
        (orbitInfinitesimalLinearMap I J (G := G) (M := M) x) '' Set.range bE := by
      rw [← Set.range_comp]
      rfl
    rw [hrange, Submodule.span_image, bE.span_eq, Submodule.map_top]

/-- The orbit distribution `D_M x = range (orbitInfinitesimalLinearMap I J x)` is involutive
on any open set `U₁` where the action is free. -/
private lemma isInvolutiveDistributionOn_orbitDistribution
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [T2Space M] [BoundarylessManifold J M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    (bE : Module.Basis (Fin (finrank ℝ E)) ℝ (GroupLieAlgebra I G))
    {U₁ : Set M} (hfree : IsFreeActionOn G U₁) :
    let D_M : Π x : M, Submodule ℝ (TangentSpace J x) :=
      fun x ↦ LinearMap.range (orbitInfinitesimalLinearMap I J (G := G) (M := M) x)
    IsInvolutiveDistributionOn J D_M U₁ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by simp
  have h2m : minSmoothness ℝ 2 ≤ ∞ := by rw [minSmoothness_of_isRCLikeNormedField]; simp
  have h3 : minSmoothness ℝ 3 ≤ ∞ := by rw [minSmoothness_of_isRCLikeNormedField]; simp
  have : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) h3
  have : IsManifold J (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) h2m
  have : IsManifold J 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 M := IsManifold.of_le (n := ∞) h1
  have : ContMDiffSMul I J (minSmoothness ℝ 2) G M := ContMDiffSMul.of_le (m := ∞) h2m
  have : ContMDiffSMul I J 1 G M := ContMDiffSMul.of_le (m := ∞) h1
  let D_M : Π x : M, Submodule ℝ (TangentSpace J x) :=
    fun x ↦ LinearMap.range (orbitInfinitesimalLinearMap I J (G := G) (M := M) x)
  let V : Fin (finrank ℝ E) → Π x : M, TangentSpace J x :=
    fun i x ↦ fundamentalVectorField (I := I) J (bE i) x
  have hframe : IsDistributionFrameOn J ∞ D_M V U₁ :=
    isDistributionFrameOn_orbitDistribution bE hfree
  rw [isInvolutiveDistributionOn_iff]
  intro U hU hUU₁ Y Z hY hZ hYD hZD x hx
  have hxU₁ : x ∈ U₁ := hUU₁ hx
  let e := trivializationAt F (TangentSpace J) x
  have he_src : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let T : M → ((Fin (finrank ℝ E) → ℝ) →L[ℝ] F) :=
    IsSubbundleFrameOn.trivOperator ℝ F V x
  have hT_inj : Function.Injective (T x) :=
    hframe.isSubbundleFrameOn.injective_trivOperator hxU₁
  obtain ⟨P₀, hP₀⟩ := LinearMap.exists_leftInverse_of_injective (T x : _ →ₗ[ℝ] F)
    (LinearMap.ker_eq_bot.mpr fun _ _ h ↦ hT_inj h)
  let P : F →L[ℝ] (Fin (finrank ℝ E) → ℝ) := P₀.toContinuousLinearMap
  have hPT : P.comp (T x) = ContinuousLinearMap.id ℝ (Fin (finrank ℝ E) → ℝ) :=
    ContinuousLinearMap.ext fun c ↦ by simpa [P] using DFunLike.congr_fun hP₀ c
  have hinf1 : (∞ : ℕ∞ω) + 1 = ∞ := by simp
  have : IsManifold J (∞ + 1) M := by rw [hinf1]; infer_instance
  let S : M → ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ)) := fun y ↦ P.comp (T y)
  have hT_cont : ContMDiffAt J 𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] F) ∞ T x :=
    (hframe.contMDiffOn_trivOperator x).contMDiffAt
      (Filter.mem_of_superset ((hU.inter e.open_baseSet).mem_nhds ⟨hx, he_src⟩)
        (Set.inter_subset_inter_left _ hUU₁))
  have hS_cont : ContMDiffAt J 𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
      ∞ S x :=
    contMDiffAt_const.clm_comp hT_cont
  have hS_inv : (S x).IsInvertible := by
    change (P.comp (T x)).IsInvertible
    rw [hPT]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hS_inv_cont :
      ContMDiffAt J 𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
        ∞ (fun y ↦ (S y).inverse) x := by
    have hci : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (S x) := hS_inv.contDiffAt_map_inverse
    exact hci.contMDiffAt.comp x hS_cont
  have hS_ev_inv : ∀ᶠ y in 𝓝 x, (S y).IsInvertible :=
    hS_cont.continuousAt.preimage_mem_nhds
      (ContinuousLinearEquiv.isOpen.mem_nhds hS_inv)
  have h11 : (1 : ℕ∞ω) + 1 = 2 := by norm_num
  have : IsManifold J ((1 : ℕ∞ω) + 1) M := by rw [h11]; infer_instance
  have : ContMDiffVectorBundle 1 F (TangentSpace J : M → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have expand {W : Π y : M, TangentSpace J y} (hW : MDiff[U] (T% W))
      (hWD : ∀ y ∈ U, W y ∈ D_M y) :
      ∃ f : Fin (finrank ℝ E) → M → ℝ, (∀ i, MDiffAt (f i) x) ∧
        W =ᶠ[𝓝 x] ∑ i, f i • V i := by
    let f : Fin (finrank ℝ E) → M → ℝ :=
      fun i y ↦ ((S y).inverse (P (e ⟨y, W y⟩).2)) i
    refine ⟨f, fun i ↦ ?_, ?_⟩
    · have hW_at : MDiffAt (T% W) x := (hW x hx).mdifferentiableAt (hU.mem_nhds hx)
      have he_at : MDiffAt e ⟨x, W x⟩ :=
        (e.contMDiffOn.mdifferentiableOn one_ne_zero).mdifferentiableAt
          (e.open_source.mem_nhds (e.mem_source.mpr he_src))
      have hcoord : MDifferentiableAt J 𝓘(ℝ, F) (fun y ↦ (e ⟨y, W y⟩).2) x :=
        mdifferentiableAt_snd.comp _ (he_at.comp x hW_at)
      have hP_coord : MDifferentiableAt J 𝓘(ℝ, Fin (finrank ℝ E) → ℝ)
          (fun y ↦ P (e ⟨y, W y⟩).2) x :=
        P.differentiableAt.mdifferentiableAt.comp x hcoord
      have hvec : MDifferentiableAt J 𝓘(ℝ, Fin (finrank ℝ E) → ℝ)
          (fun y ↦ (S y).inverse (P (e ⟨y, W y⟩).2)) x :=
        (hS_inv_cont.mdifferentiableAt (by simp)).clm_apply hP_coord
      have hproj : DifferentiableAt ℝ
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (finrank ℝ E) ↦ ℝ) i)
          ((S x).inverse (P (e ⟨x, W x⟩).2)) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (finrank ℝ E) ↦ ℝ) i).differentiableAt
      exact hproj.mdifferentiableAt.comp x hvec
    · filter_upwards [hU.mem_nhds hx, e.open_baseSet.mem_nhds he_src, hS_ev_inv]
        with y hyU hyb hy_inv
      have hyU₁ : y ∈ U₁ := hUU₁ hyU
      let c : Fin (finrank ℝ E) → ℝ :=
        (hframe.isSubbundleFrameOn.basis hyU₁).equivFun ⟨W y, hWD y hyU⟩
      have hW_sum : W y = ∑ i, c i • V i y := by
        have hs := congrArg Subtype.val
          ((hframe.isSubbundleFrameOn.basis hyU₁).sum_repr ⟨W y, hWD y hyU⟩)
        simpa only [c, IsSubbundleFrameOn.coe_basis, Module.Basis.equivFun_apply,
          Submodule.coe_sum, SetLike.val_smul] using hs.symm
      have hTeq : (e ⟨y, W y⟩).2 = T y c := by
        rw [hW_sum]
        exact (IsSubbundleFrameOn.trivOperator_apply hyb c).symm
      have hfc : (fun i ↦ f i y) = c := by
        ext i
        dsimp only [f]
        rw [hTeq]
        change ((S y).inverse (S y c)) i = c i
        rw [hy_inv.inverse_apply_self]
      have hfy : (∑ i, f i • V i) y = ∑ i, c i • V i y := by
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change f i y • V i y = c i • V i y
        rw [congrFun hfc i]
      exact hW_sum.trans hfy.symm
  obtain ⟨fY, hfY, hYeq⟩ := expand hY hYD
  obtain ⟨fZ, hfZ, hZeq⟩ := expand hZ hZD
  have hV_diff : ∀ i : Fin (finrank ℝ E), MDiffAt (T% (V i)) x := fun i ↦
    ((hframe.contMDiffOn i).contMDiffAt
      (Filter.mem_of_superset (hU.mem_nhds hx) hUU₁)).mdifferentiableAt (by simp)
  have hV_mem : ∀ i : Fin (finrank ℝ E), V i x ∈ D_M x := fun i ↦
    hframe.isSubbundleFrameOn.apply_mem i hxU₁
  have hV_br : ∀ i j : Fin (finrank ℝ E),
      VectorField.mlieBracket J (V i) (V j) x ∈ D_M x := by
    intro i j
    rw [mlieBracket_fundamentalVectorField]
    refine ⟨-⁅bE i, bE j⁆, ?_⟩
    rw [map_neg, orbitInfinitesimalLinearMap_apply]
    rfl
  rw [hYeq.mlieBracket_vectorField_eq hZeq]
  exact mlieBracket_sum_smul_mem (fun i _ ↦ hV_diff i) (fun i _ ↦ hV_mem i)
    (fun i _ j _ ↦ hV_br i j) (fun i _ ↦ hfY i) (fun i _ ↦ hfZ i)

/-- Along a connected intersection `V ∩ G·x`, if `φ ∘ Φ` maps orbit tangents into `W × 0` on
`S₀ ⊇ V`, then its `T`-component `(φ (Φ y)).2` is constant on `V ∩ G·x`. -/
private lemma orbit_snd_const_of_isPreconnected
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [BoundarylessManifold I G] [SecondCountableTopology G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {W T : Submodule ℝ F} [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [MulAction G M] [ContMDiffSMul I J ∞ G M]
    (Φ : PartialDiffeomorph J 𝓘(ℝ, ↥W × ↥T) M (↥W × ↥T) ∞)
    (φ : OpenPartialHomeomorph (↥W × ↥T) (↥W × ↥T))
    {S₀ V : Set M} (hV_open : IsOpen V) (hVS₀ : V ⊆ S₀)
    (hS₀_sub : S₀ ⊆ Φ.source ∩ Φ ⁻¹' φ.source)
    (hφ_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) φ φ.source)
    (hψ_smooth : ContMDiffOn J 𝓘(ℝ, ↥W × ↥T) ∞ (fun y ↦ φ (Φ y)) S₀)
    (hΦ_ker : ∀ y ∈ S₀, ∀ ξ : GroupLieAlgebra I G,
      fderiv ℝ φ (Φ y) (mfderiv J 𝓘(ℝ, ↥W × ↥T) Φ y (fundamentalVectorField (I := I) J ξ y)) ∈
        LinearMap.ker (LinearMap.snd ℝ ↥W ↥T))
    (hV_reg : ∀ z : M, IsPreconnected (V ∩ MulAction.orbit G z)) :
    ∀ x ∈ V, ∀ y ∈ V ∩ MulAction.orbit G x, (φ (Φ y)).2 = (φ (Φ x)).2 := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := J) ∞
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by simp
  have : LieGroup I 1 G := LieGroup.of_le (n := ∞) h1
  have : IsManifold J 1 M := IsManifold.of_le (n := ∞) h1
  have : ContMDiffSMul I J 1 G M := ContMDiffSMul.of_le (m := ∞) h1
  let ψ : M → ↥W × ↥T := fun y ↦ φ (Φ y)
  intro x hxV
  let Orb : Set G := {g : G | g • x ∈ V}
  have hOrb_open : IsOpen Orb :=
    hV_open.preimage (continuous_smul.comp (continuous_id.prodMk continuous_const))
  let f_orb : G → ↥T := fun g ↦ (ψ (g • x)).2
  have hf_orb_smooth : ContMDiffOn I 𝓘(ℝ, ↥T) ∞ f_orb Orb := by
    have horb_m : ContMDiff I J ∞ (fun g : G ↦ g • x) :=
      ContMDiffSMul.contMDiff_smul_const (I := I) (I' := J) (n := ∞) x
    exact (ContinuousLinearMap.snd ℝ ↥W ↥T).contDiff.contMDiff.comp_contMDiffOn
      ((hψ_smooth.mono hVS₀).comp horb_m.contMDiffOn fun _ hg ↦ hg)
  have hf_orb_deriv0 : ∀ g ∈ Orb, mfderiv I 𝓘(ℝ, ↥T) f_orb g = 0 := by
    intro g hg
    ext v
    let w0 : TangentSpace I (g * g⁻¹) := mfderiv I I (fun h : G ↦ h * g⁻¹) g v
    let ξ : GroupLieAlgebra I G := tangentSpaceCast I (g * g⁻¹) 1 w0
    have hv_eq : mulRightInvariantVectorField (I := I) ξ g = v := by
      rw [mulRightInvariantVectorField_apply]
      have hcomp : ((fun h : G ↦ h * g) ∘ (fun h : G ↦ h * g⁻¹)) = id := by
        ext h; simp
      have hd1 : MDifferentiableAt I I (fun h : G ↦ h * g) (g * g⁻¹) :=
        mdifferentiableAt_mul_right
      have hd2 : MDifferentiableAt I I (fun h : G ↦ h * g⁻¹) g := mdifferentiableAt_mul_right
      have hid := mfderiv_comp g hd1 hd2
      rw [hcomp, mfderiv_id] at hid
      have hcast : ∀ (a : G) (ha : a = 1) (u : TangentSpace I a),
          (mfderiv I I (fun h : G ↦ h * g) a) u =
            (mfderiv I I (fun h : G ↦ h * g) 1) (tangentSpaceCast I a 1 u) := by
        rintro _ rfl u; rfl
      rw [← hcast (g * g⁻¹) (mul_inv_cancel g) w0]
      exact (DFunLike.congr_fun hid v).symm
    have hsmul_d : mfderiv I J (fun h : G ↦ h • x) g v =
        fundamentalVectorField (I := I) J ξ (g • x) := by
      rw [← hv_eq, mfderiv_smul_mulRightInvariantVectorField ξ g x]
    have hgx_S₀ : g • x ∈ S₀ := hVS₀ hg
    have hgx_dom : g • x ∈ Φ.source ∩ Φ ⁻¹' φ.source := hS₀_sub hgx_S₀
    have hΦ_at : MDifferentiableAt J 𝓘(ℝ, ↥W × ↥T) Φ (g • x) :=
      (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hgx_dom.1)).mdifferentiableAt (by simp)
    have hφ_at : DifferentiableAt ℝ φ (Φ (g • x)) :=
      (hφ_smooth.contDiffAt (φ.open_source.mem_nhds hgx_dom.2)).differentiableAt (by simp)
    have horb_at : MDifferentiableAt I J (fun h : G ↦ h • x) g :=
      (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := J) (n := ∞) x).mdifferentiableAt
        (by simp)
    have hsnd_at : MDifferentiableAt 𝓘(ℝ, ↥W × ↥T) 𝓘(ℝ, ↥T)
        (ContinuousLinearMap.snd ℝ ↥W ↥T) (φ (Φ (g • x))) :=
      (ContinuousLinearMap.snd ℝ ↥W ↥T).differentiableAt.mdifferentiableAt
    have hφ_md : MDifferentiableAt 𝓘(ℝ, ↥W × ↥T) 𝓘(ℝ, ↥W × ↥T) φ (Φ (g • x)) :=
      hφ_at.mdifferentiableAt
    have hsndφ_md : MDifferentiableAt 𝓘(ℝ, ↥W × ↥T) 𝓘(ℝ, ↥T)
        (fun p ↦ ContinuousLinearMap.snd ℝ ↥W ↥T (φ p)) (Φ (g • x)) :=
      hsnd_at.comp (Φ (g • x)) hφ_md
    have hsndφΦ_md : MDifferentiableAt J 𝓘(ℝ, ↥T)
        (fun y ↦ ContinuousLinearMap.snd ℝ ↥W ↥T (φ (Φ y))) (g • x) :=
      hsndφ_md.comp (g • x) hΦ_at
    have hcomp1 : mfderiv I 𝓘(ℝ, ↥T) f_orb g v =
        ContinuousLinearMap.snd ℝ ↥W ↥T
          (fderiv ℝ φ (Φ (g • x))
            (mfderiv J 𝓘(ℝ, ↥W × ↥T) Φ (g • x)
              (mfderiv I J (fun h : G ↦ h • x) g v))) := by
      change mfderiv I 𝓘(ℝ, ↥T)
        ((fun y ↦ ContinuousLinearMap.snd ℝ ↥W ↥T (φ (Φ y))) ∘
          (fun h : G ↦ h • x)) g v = _
      rw [mfderiv_comp g hsndφΦ_md horb_at, ContinuousLinearMap.comp_apply]
      change mfderiv J 𝓘(ℝ, ↥T)
          ((fun p ↦ ContinuousLinearMap.snd ℝ ↥W ↥T (φ p)) ∘ Φ) (g • x) _ = _
      rw [mfderiv_comp (g • x) hsndφ_md hΦ_at, ContinuousLinearMap.comp_apply]
      change mfderiv 𝓘(ℝ, ↥W × ↥T) 𝓘(ℝ, ↥T)
          ((ContinuousLinearMap.snd ℝ ↥W ↥T) ∘ φ) (Φ (g • x)) _ = _
      rw [mfderiv_comp (Φ (g • x)) hsnd_at hφ_md, ContinuousLinearMap.comp_apply]
      have hsnd_f : mfderiv 𝓘(ℝ, ↥W × ↥T) 𝓘(ℝ, ↥T)
          (ContinuousLinearMap.snd ℝ ↥W ↥T) (φ (Φ (g • x))) =
          ContinuousLinearMap.snd ℝ ↥W ↥T := by
        rw [mfderiv_eq_fderiv]
        exact ContinuousLinearMap.fderiv _
      have hφ_f : mfderiv 𝓘(ℝ, ↥W × ↥T) 𝓘(ℝ, ↥W × ↥T) φ (Φ (g • x)) =
          fderiv ℝ φ (Φ (g • x)) := mfderiv_eq_fderiv
      rw [hsnd_f, hφ_f]
      rfl
    rw [hcomp1, hsmul_d]
    have hmemKer : fderiv ℝ φ (Φ (g • x)) (mfderiv J 𝓘(ℝ, ↥W × ↥T) Φ (g • x)
        (fundamentalVectorField (I := I) J ξ (g • x))) ∈
        LinearMap.ker (LinearMap.snd ℝ ↥W ↥T) :=
      hΦ_ker (g • x) hgx_S₀ ξ
    change _ = (0 : ↥T)
    exact LinearMap.mem_ker.mp hmemKer
  have hf_loc : ∀ g ∈ Orb, f_orb =ᶠ[𝓝 g] fun _ ↦ f_orb g := fun g hg ↦
    (hf_orb_smooth.mdifferentiableOn (by simp)).eventuallyEq_const_of_mfderiv_eq_zero
      hOrb_open hf_orb_deriv0 hg
  have hcnt : (f_orb '' Orb).Countable :=
    countable_image_of_locally_constant_on_open I hOrb_open hf_loc
  have himg_eq : (Prod.snd ∘ ψ) '' (V ∩ MulAction.orbit G x) = f_orb '' Orb := by
    ext t
    simp only [Set.mem_image, Set.mem_inter_iff, MulAction.mem_orbit_iff, Function.comp_apply,
      Orb, Set.mem_ofPred_eq, f_orb]
    constructor
    · rintro ⟨_, ⟨hyV, ⟨g, rfl⟩⟩, rfl⟩
      exact ⟨g, hyV, rfl⟩
    · rintro ⟨g, hgV, rfl⟩
      exact ⟨g • x, ⟨hgV, g, rfl⟩, rfl⟩
  have hconn : IsPreconnected ((Prod.snd ∘ ψ) '' (V ∩ MulAction.orbit G x)) :=
    (hV_reg x).image _ (continuous_snd.comp_continuousOn
      (hψ_smooth.continuousOn.mono (Set.inter_subset_left.trans hVS₀)))
  rw [himg_eq] at hconn
  have hsub := subsingleton_of_isPreconnected_countable hconn hcnt
  intro y hy
  have h1 : f_orb 1 ∈ f_orb '' Orb := ⟨1, by simpa [Orb] using hxV, rfl⟩
  have hy' : (ψ y).2 ∈ f_orb '' Orb := by
    rw [← himg_eq]
    exact ⟨y, hy, rfl⟩
  simpa [f_orb] using hsub hy' h1

/-- From a flattened Frobenius chart `(Φ, φ)` and connected-orbit constancy of its `T`-component,
the smooth implicit function theorem constructs a smooth local right moving frame near `x₀`. -/
private lemma implicit_frame_of_flattened
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [BoundarylessManifold I G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [BoundarylessManifold J M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    {x₀ : M} {U₁ S₀ V : Set M} (hfreeU₁ : IsFreeActionOn G U₁)
    (W T : Submodule ℝ F) (hdimW : finrank ℝ E = finrank ℝ ↥W)
    (hinf₀_inj : Function.Injective (orbitInfinitesimalLinearMap I J (G := G) (M := M) x₀))
    (Φ : PartialDiffeomorph J 𝓘(ℝ, ↥W × ↥T) M (↥W × ↥T) ∞) (hx₀Φ : x₀ ∈ Φ.source)
    (hΦ_inj : Function.Injective (mfderiv J 𝓘(ℝ, ↥W × ↥T) Φ x₀))
    (φ : OpenPartialHomeomorph (↥W × ↥T) (↥W × ↥T)) (hp₀φ : Φ x₀ ∈ φ.source)
    (hφ_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) φ φ.source)
    (hφ_symm : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) φ.symm φ.target)
    (hker_x₀ : ∀ ξ : GroupLieAlgebra I G,
      fderiv ℝ φ (Φ x₀) (mfderiv J 𝓘(ℝ, ↥W × ↥T) Φ x₀ (fundamentalVectorField (I := I) J ξ x₀)) ∈
        LinearMap.ker (LinearMap.snd ℝ ↥W ↥T))
    (hS₀_open : IsOpen S₀) (hx₀S₀ : x₀ ∈ S₀)
    (hV_open : IsOpen V) (hx₀V : x₀ ∈ V) (hVS₀ : V ⊆ S₀) (hVU₁ : V ⊆ U₁)
    (hS₀_sub : S₀ ⊆ Φ.source ∩ Φ ⁻¹' φ.source)
    (hψ_smooth : ContMDiffOn J 𝓘(ℝ, ↥W × ↥T) ∞ (fun y ↦ φ (Φ y)) S₀)
    (hψ_snd_orb : ∀ x ∈ V, ∀ y ∈ V ∩ MulAction.orbit G x, (φ (Φ y)).2 = (φ (Φ x)).2) :
    ExistsSmoothMovingFrameNear I J G M x₀ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := J) ∞
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by simp
  have : LieGroup I 1 G := LieGroup.of_le (n := ∞) h1
  have : IsManifold J 1 M := IsManifold.of_le (n := ∞) h1
  have : ContMDiffSMul I J 1 G M := ContMDiffSMul.of_le (m := ∞) h1
  let ψ : M → ↥W × ↥T := fun y ↦ φ (Φ y)
  let p₀ : ↥W × ↥T := Φ x₀
  let cM := extChartAt J x₀
  let cG := extChartAt I (1 : G)
  let u₀ : F := cM x₀
  let v₀ : E := cG (1 : G)
  let f_coord : F × E → ↥W := fun p ↦ (ψ (cG.symm p.2 • cM.symm p.1)).1
  let Ω : Set (F × E) :=
    {p : F × E |
      p.1 ∈ interior cM.target ∧ p.2 ∈ interior cG.target ∧ cG.symm p.2 • cM.symm p.1 ∈ S₀}
  have hΩ_open : IsOpen Ω := by
    have hbase_open : IsOpen (interior cM.target ×ˢ interior cG.target) :=
      isOpen_interior.prod isOpen_interior
    have hsmul_cont : ContinuousOn (fun p : F × E ↦ cG.symm p.2 • cM.symm p.1)
        (interior cM.target ×ˢ interior cG.target) :=
      ((continuousOn_extChartAt_symm (1 : G)).comp
        (continuousOn_snd (s := interior cM.target ×ˢ interior cG.target))
        fun (_ : F × E) hp ↦ interior_subset (s := cG.target) hp.2).smul
        ((continuousOn_extChartAt_symm x₀).comp
          (continuousOn_fst (s := interior cM.target ×ˢ interior cG.target))
          fun (_ : F × E) hp ↦ interior_subset (s := cM.target) hp.1)
    have hΩ_eq : Ω = (interior cM.target ×ˢ interior cG.target) ∩
        (fun p : F × E ↦ cG.symm p.2 • cM.symm p.1) ⁻¹' S₀ := by
      ext p
      simp [Ω, Set.mem_prod, and_assoc]
    rw [hΩ_eq]
    exact hsmul_cont.isOpen_inter_preimage hbase_open hS₀_open
  have h0_Ω : (u₀, v₀) ∈ Ω := by
    refine ⟨mem_interior_iff_mem_nhds.mpr (extChartAt_target_mem_nhds_of_boundaryless J x₀),
      mem_interior_iff_mem_nhds.mpr (extChartAt_target_mem_nhds_of_boundaryless I (1 : G)), ?_⟩
    simpa [u₀, v₀, cM.left_inv (mem_extChartAt_source x₀),
      cG.left_inv (mem_extChartAt_source (1 : G)), one_smul] using hx₀S₀
  have hcoord_on : ContDiffOn ℝ ∞ f_coord Ω := by
    have hM_on : ContMDiffOn 𝓘(ℝ, F × E) J ∞ (fun p : F × E ↦ cM.symm p.1) Ω :=
      (contMDiffOn_extChartAt_symm x₀).comp
        (ContinuousLinearMap.fst ℝ F E).contDiff.contMDiff.contMDiffOn
        fun (_ : F × E) hp ↦ interior_subset (s := cM.target) hp.1
    have hG_on : ContMDiffOn 𝓘(ℝ, F × E) I ∞ (fun p : F × E ↦ cG.symm p.2) Ω :=
      (contMDiffOn_extChartAt_symm (1 : G)).comp
        (ContinuousLinearMap.snd ℝ F E).contDiff.contMDiff.contMDiffOn
        fun (_ : F × E) hp ↦ interior_subset (s := cG.target) hp.2.1
    have hsmul_on : ContMDiffOn 𝓘(ℝ, F × E) J ∞
        (fun p : F × E ↦ cG.symm p.2 • cM.symm p.1) Ω :=
      ((contMDiff_smul (I := I) (I' := J) (n := ∞)).comp
        (contMDiff_snd.prodMk contMDiff_fst)).comp_contMDiffOn (hM_on.prodMk hG_on)
    have hψ_on : ContMDiffOn 𝓘(ℝ, F × E) 𝓘(ℝ, ↥W × ↥T) ∞
        (fun p : F × E ↦ ψ (cG.symm p.2 • cM.symm p.1)) Ω :=
      hψ_smooth.comp hsmul_on fun _ hp ↦ hp.2.2
    exact contMDiffOn_iff_contDiffOn.mp
      ((ContinuousLinearMap.fst ℝ ↥W ↥T).contDiff.contMDiff.comp_contMDiffOn hψ_on)
  have hcoord_smooth : ContDiffAt ℝ ∞ f_coord (u₀, v₀) :=
    hcoord_on.contDiffAt (hΩ_open.mem_nhds h0_Ω)
  have hif2 : (fderiv ℝ f_coord (u₀, v₀) ∘L ContinuousLinearMap.inr ℝ F E).IsInvertible := by
    rw [ContinuousLinearMap.isInvertible_iff_bijective]
    have hslice : (f_coord ∘ fun v : E ↦ (u₀, v)) =
        (fun v : E ↦ (ψ (cG.symm v • x₀)).1) := by
      ext v
      simp [f_coord, u₀, cM.left_inv (mem_extChartAt_source x₀)]
    have hG_at : MDifferentiableAt 𝓘(ℝ, E) I cG.symm v₀ :=
      ((contMDiffOn_extChartAt_symm (1 : G) (n := ∞)).contMDiffAt
        (extChartAt_target_mem_nhds_of_boundaryless I (1 : G))).mdifferentiableAt (by simp)
    have hrange_nhds : Set.range I ∈ 𝓝 v₀ :=
      range_mem_nhds_isInteriorPoint
        (BoundarylessManifold.isInteriorPoint (I := I) (x := (1 : G)))
    have hG_inv : (mfderiv 𝓘(ℝ, E) I cG.symm v₀).IsInvertible := by
      rw [← mfderivWithin_of_mem_nhds hrange_nhds]
      exact isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := (1 : G))
        (mem_extChartAt_target (1 : G))
    have horb_at : MDifferentiableAt I J (fun g : G ↦ g • x₀) 1 :=
      (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := J) (n := ∞) x₀).mdifferentiableAt
        (by simp)
    have hΦ_at : MDifferentiableAt J 𝓘(ℝ, ↥W × ↥T) Φ x₀ :=
      (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hx₀Φ)).mdifferentiableAt (by simp)
    have hφ_at : DifferentiableAt ℝ φ p₀ :=
      (hφ_smooth.contDiffAt (φ.open_source.mem_nhds hp₀φ)).differentiableAt (by simp)
    have hfc_at : DifferentiableAt ℝ f_coord (u₀, v₀) :=
      hcoord_smooth.differentiableAt (by simp)
    have hlin : ∀ w : TangentSpace 𝓘(ℝ, E) v₀,
        (fderiv ℝ f_coord (u₀, v₀) ∘L ContinuousLinearMap.inr ℝ F E)
            (NormedSpace.fromTangentSpace v₀ w) =
          ContinuousLinearMap.fst ℝ ↥W ↥T
            (fderiv ℝ φ p₀
              (mfderiv J 𝓘(ℝ, ↥W × ↥T) Φ x₀
                (fundamentalVectorField (I := I) J
                  (tangentSpaceCast I (cG.symm v₀) 1 (mfderiv 𝓘(ℝ, E) I cG.symm v₀ w)) x₀))) := by
      intro w
      let ξ : GroupLieAlgebra I G :=
        tangentSpaceCast I (cG.symm v₀) 1 (mfderiv 𝓘(ℝ, E) I cG.symm v₀ w)
      have h1 : fderiv ℝ (f_coord ∘ fun z : E ↦ (u₀, z)) v₀ =
          fderiv ℝ f_coord (u₀, v₀) ∘L ContinuousLinearMap.inr ℝ F E := by
        have hpair : HasFDerivAt (fun z : E ↦ (u₀, z))
            (ContinuousLinearMap.inr ℝ F E) v₀ :=
          (hasFDerivAt_const u₀ v₀).prodMk (hasFDerivAt_id v₀)
        rw [fderiv_comp v₀ hfc_at hpair.differentiableAt, hpair.fderiv]
      rw [← h1]
      have hmf : (fderiv ℝ (f_coord ∘ fun z : E ↦ (u₀, z)) v₀)
            (NormedSpace.fromTangentSpace v₀ w) =
          NormedSpace.fromTangentSpace (f_coord (u₀, v₀))
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ↥W) (f_coord ∘ fun z : E ↦ (u₀, z)) v₀) w) := by
        rw [mfderiv_eq_fderiv]
        rfl
      rw [hmf, hslice]
      have hfst_at : MDifferentiableAt 𝓘(ℝ, ↥W × ↥T) 𝓘(ℝ, ↥W)
          (ContinuousLinearMap.fst ℝ ↥W ↥T) (φ p₀) :=
        (ContinuousLinearMap.fst ℝ ↥W ↥T).differentiableAt.mdifferentiableAt
      have hφ_md : MDifferentiableAt 𝓘(ℝ, ↥W × ↥T) 𝓘(ℝ, ↥W × ↥T) φ p₀ :=
        hφ_at.mdifferentiableAt
      have hfstφ_md : MDifferentiableAt 𝓘(ℝ, ↥W × ↥T) 𝓘(ℝ, ↥W)
          (fun p ↦ ContinuousLinearMap.fst ℝ ↥W ↥T (φ p)) p₀ :=
        hfst_at.comp p₀ hφ_md
      have hfstφΦ_md : MDifferentiableAt J 𝓘(ℝ, ↥W)
          (fun y ↦ ContinuousLinearMap.fst ℝ ↥W ↥T (φ (Φ y))) x₀ :=
        hfstφ_md.comp x₀ hΦ_at
      have hcastG : ∀ (g₀ : G) (hg₀ : g₀ = 1) (u : TangentSpace I g₀),
          (mfderiv I 𝓘(ℝ, ↥W)
            ((fun y ↦ ContinuousLinearMap.fst ℝ ↥W ↥T (φ (Φ y))) ∘
              (fun g : G ↦ g • x₀)) g₀) u =
          (mfderiv I 𝓘(ℝ, ↥W)
            ((fun y ↦ ContinuousLinearMap.fst ℝ ↥W ↥T (φ (Φ y))) ∘
              (fun g : G ↦ g • x₀)) 1) (tangentSpaceCast I g₀ 1 u) := by
        rintro _ rfl u; rfl
      have hcastM : ∀ (y₀ : M) (hy₀ : y₀ = x₀) (u : TangentSpace J y₀),
          (mfderiv J 𝓘(ℝ, ↥W) (fun y ↦ ContinuousLinearMap.fst ℝ ↥W ↥T (φ (Φ y))) y₀) u =
          (mfderiv J 𝓘(ℝ, ↥W) (fun y ↦ ContinuousLinearMap.fst ℝ ↥W ↥T (φ (Φ y))) x₀)
            (tangentSpaceCast J y₀ x₀ u) := by
        rintro _ rfl u; rfl
      have hfun_eq : tangentSpaceCast J (1 • x₀) x₀ ((mfderiv I J (fun g : G ↦ g • x₀) 1) ξ) =
          fundamentalVectorField (I := I) J ξ x₀ := by
        rw [fundamentalVectorField_apply]
        rfl
      have hcomp1 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ↥W)
          (fun z : E ↦ (ψ (cG.symm z • x₀)).1) v₀) w =
          (mfderiv J 𝓘(ℝ, ↥W) (fun y ↦ ContinuousLinearMap.fst ℝ ↥W ↥T (φ (Φ y))) x₀)
            (fundamentalVectorField (I := I) J ξ x₀) := by
        change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ↥W)
          (((fun y ↦ ContinuousLinearMap.fst ℝ ↥W ↥T (φ (Φ y))) ∘
            (fun g : G ↦ g • x₀)) ∘ cG.symm) v₀) w = _
        rw [mfderiv_comp_of_eq (hfstφΦ_md.comp_of_eq 1 horb_at (one_smul G x₀)) hG_at
          (cG.left_inv (mem_extChartAt_source (1 : G))), ContinuousLinearMap.comp_apply,
          hcastG (cG.symm v₀) (cG.left_inv (mem_extChartAt_source (1 : G))),
          mfderiv_comp_of_eq hfstφΦ_md horb_at (one_smul G x₀), ContinuousLinearMap.comp_apply,
          hcastM (1 • x₀) (one_smul G x₀)]
        exact congrArg _ hfun_eq
      rw [hcomp1]
      change NormedSpace.fromTangentSpace (ContinuousLinearMap.fst ℝ ↥W ↥T (φ p₀))
        ((mfderiv J 𝓘(ℝ, ↥W) (fun y ↦ ContinuousLinearMap.fst ℝ ↥W ↥T (φ (Φ y))) x₀)
          (fundamentalVectorField (I := I) J ξ x₀)) = _
      have hderiv :
          mfderiv J 𝓘(ℝ, ↥W) (fun y ↦ ContinuousLinearMap.fst ℝ ↥W ↥T (φ (Φ y))) x₀ =
          (mfderiv 𝓘(ℝ, ↥W × ↥T) 𝓘(ℝ, ↥W) (ContinuousLinearMap.fst ℝ ↥W ↥T) (φ p₀)).comp
            ((mfderiv 𝓘(ℝ, ↥W × ↥T) 𝓘(ℝ, ↥W × ↥T) φ p₀).comp
              (mfderiv J 𝓘(ℝ, ↥W × ↥T) Φ x₀)) := by
        rw [show (fun y ↦ ContinuousLinearMap.fst ℝ ↥W ↥T (φ (Φ y))) =
            (fun p ↦ ContinuousLinearMap.fst ℝ ↥W ↥T (φ p)) ∘ Φ from rfl,
          mfderiv_comp x₀ hfstφ_md hΦ_at,
          show (fun p ↦ ContinuousLinearMap.fst ℝ ↥W ↥T (φ p)) =
            ContinuousLinearMap.fst ℝ ↥W ↥T ∘ φ from rfl,
          mfderiv_comp p₀ hfst_at hφ_md, ContinuousLinearMap.comp_assoc]
      rw [hderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      have hfst_f : mfderiv 𝓘(ℝ, ↥W × ↥T) 𝓘(ℝ, ↥W)
          (ContinuousLinearMap.fst ℝ ↥W ↥T) (φ p₀) =
          (NormedSpace.fromTangentSpace (ContinuousLinearMap.fst ℝ ↥W ↥T (φ p₀)) :
            TangentSpace 𝓘(ℝ, ↥W) _ ≃L[ℝ] ↥W).symm.toContinuousLinearMap ∘SL
            ContinuousLinearMap.fst ℝ ↥W ↥T ∘SL
              (NormedSpace.fromTangentSpace (φ p₀) :
                TangentSpace 𝓘(ℝ, ↥W × ↥T) (φ p₀) ≃L[ℝ] ↥W × ↥T).toContinuousLinearMap := by
        rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      have hφ_f : mfderiv 𝓘(ℝ, ↥W × ↥T) 𝓘(ℝ, ↥W × ↥T) φ p₀ =
          (NormedSpace.fromTangentSpace (φ p₀) :
            TangentSpace 𝓘(ℝ, ↥W × ↥T) (φ p₀) ≃L[ℝ] ↥W × ↥T).symm.toContinuousLinearMap ∘SL
            fderiv ℝ φ p₀ ∘SL
              (NormedSpace.fromTangentSpace p₀ :
                TangentSpace 𝓘(ℝ, ↥W × ↥T) p₀ ≃L[ℝ] ↥W × ↥T).toContinuousLinearMap :=
        mfderiv_eq_fderiv
      rw [hfst_f, hφ_f]
      rfl
    have hinj_comp :
        Function.Injective (fderiv ℝ f_coord (u₀, v₀) ∘L ContinuousLinearMap.inr ℝ F E) := by
      intro v₁ v₂ hv
      let w₁ : TangentSpace 𝓘(ℝ, E) v₀ := (NormedSpace.fromTangentSpace v₀).symm v₁
      let w₂ : TangentSpace 𝓘(ℝ, E) v₀ := (NormedSpace.fromTangentSpace v₀).symm v₂
      let ξ₁ : GroupLieAlgebra I G :=
        tangentSpaceCast I (cG.symm v₀) 1 (mfderiv 𝓘(ℝ, E) I cG.symm v₀ w₁)
      let ξ₂ : GroupLieAlgebra I G :=
        tangentSpaceCast I (cG.symm v₀) 1 (mfderiv 𝓘(ℝ, E) I cG.symm v₀ w₂)
      have hv_w : (fderiv ℝ f_coord (u₀, v₀) ∘L ContinuousLinearMap.inr ℝ F E)
            (NormedSpace.fromTangentSpace v₀ w₁) =
          (fderiv ℝ f_coord (u₀, v₀) ∘L ContinuousLinearMap.inr ℝ F E)
            (NormedSpace.fromTangentSpace v₀ w₂) := by
        simpa [w₁, w₂] using hv
      rw [hlin w₁, hlin w₂] at hv_w
      have hξ_eq : ξ₁ = ξ₂ := by
        apply hinf₀_inj
        rw [orbitInfinitesimalLinearMap_apply, orbitInfinitesimalLinearMap_apply]
        have hφ_inj : Function.Injective (fderiv ℝ φ p₀) := by
          have hφ_symm_at : DifferentiableAt ℝ φ.symm (φ p₀) :=
            (hφ_symm.contDiffAt (φ.open_target.mem_nhds (φ.map_source hp₀φ))).differentiableAt
              (by simp)
          have hid_eq : (φ.symm ∘ φ) =ᶠ[𝓝 p₀] id :=
            Filter.eventually_of_mem (φ.open_source.mem_nhds hp₀φ) fun q hq ↦ φ.left_inv hq
          have hid : (fderiv ℝ φ.symm (φ p₀)).comp (fderiv ℝ φ p₀) =
              ContinuousLinearMap.id ℝ _ := by
            have hcomp := (hφ_symm_at.hasFDerivAt.comp p₀ hφ_at.hasFDerivAt).fderiv
            rw [hid_eq.fderiv_eq, fderiv_id] at hcomp
            exact hcomp.symm
          exact fun a b hab ↦ by
            have := congrArg (fderiv ℝ φ.symm (φ p₀)) hab
            simpa [ContinuousLinearMap.comp_apply] using
              (DFunLike.congr_fun hid a).symm.trans (this.trans (DFunLike.congr_fun hid b))
        have hker₁ : (fderiv ℝ φ p₀)
            ((mfderiv J 𝓘(ℝ, ↥W × ↥T) Φ x₀) (fundamentalVectorField (I := I) J ξ₁ x₀)) ∈
            LinearMap.ker (LinearMap.snd ℝ ↥W ↥T) :=
          hker_x₀ ξ₁
        have hker₂ : (fderiv ℝ φ p₀)
            ((mfderiv J 𝓘(ℝ, ↥W × ↥T) Φ x₀) (fundamentalVectorField (I := I) J ξ₂ x₀)) ∈
            LinearMap.ker (LinearMap.snd ℝ ↥W ↥T) :=
          hker_x₀ ξ₂
        have hprod_eq : (fderiv ℝ φ p₀)
            ((mfderiv J 𝓘(ℝ, ↥W × ↥T) Φ x₀) (fundamentalVectorField (I := I) J ξ₁ x₀)) =
            (fderiv ℝ φ p₀)
            ((mfderiv J 𝓘(ℝ, ↥W × ↥T) Φ x₀) (fundamentalVectorField (I := I) J ξ₂ x₀)) := by
          apply Prod.ext
          · exact hv_w
          · exact (LinearMap.mem_ker.mp hker₁).trans (LinearMap.mem_ker.mp hker₂).symm
        exact hΦ_inj (hφ_inj hprod_eq)
      have hw_eq : w₁ = w₂ :=
        hG_inv.injective ((tangentSpaceCast I (cG.symm v₀) 1).injective hξ_eq)
      exact (NormedSpace.fromTangentSpace v₀).symm.injective hw_eq
    have hbij : Function.Bijective
        ((fderiv ℝ f_coord (u₀, v₀) ∘L ContinuousLinearMap.inr ℝ F E : E →L[ℝ] ↥W) :
          E →ₗ[ℝ] ↥W) :=
      ⟨hinj_comp, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimW).mp hinj_comp⟩
    exact hbij
  let w₀ : ↥W := (ψ x₀).1
  let G_map : F × E → F × ↥W := fun p ↦ (p.1, f_coord p)
  have hG_on : ContDiffOn ℝ ∞ G_map Ω :=
    (ContinuousLinearMap.fst ℝ F E).contDiff.contDiffOn.prodMk hcoord_on
  let B : (F × E) →L[ℝ] ↥W := fderiv ℝ f_coord (u₀, v₀)
  let B₁ : F →L[ℝ] ↥W := B.comp (ContinuousLinearMap.inl ℝ F E)
  let B₂ : E →L[ℝ] ↥W := B.comp (ContinuousLinearMap.inr ℝ F E)
  obtain ⟨e₂, he₂⟩ := hif2
  let D : (F × E) →L[ℝ] (F × ↥W) := (ContinuousLinearMap.fst ℝ F E).prod B
  let D_inv : (F × ↥W) →L[ℝ] (F × E) :=
    (ContinuousLinearMap.fst ℝ F ↥W).prod
      ((e₂.symm : ↥W →L[ℝ] E).comp
        (ContinuousLinearMap.snd ℝ F ↥W - B₁.comp (ContinuousLinearMap.fst ℝ F ↥W)))
  have hB_split (du : F) (dv : E) : B (du, dv) = B₁ du + B₂ dv := by
    have hsum : (du, dv) =
        ContinuousLinearMap.inl ℝ F E du + ContinuousLinearMap.inr ℝ F E dv :=
      Prod.ext (add_zero du).symm (zero_add dv).symm
    rw [hsum, map_add]
    rfl
  have he₂' : (e₂ : E →L[ℝ] ↥W) = B₂ := he₂
  let eG : (F × E) ≃L[ℝ] (F × ↥W) :=
    ContinuousLinearEquiv.ofContinuousLinearMap D D_inv
      (ContinuousLinearMap.ext fun ⟨du, dw⟩ ↦ by
        apply Prod.ext
        · rfl
        · change B (du, e₂.symm (dw - B₁ du)) = dw
          rw [hB_split, ← he₂', ContinuousLinearEquiv.coe_coe, e₂.apply_symm_apply, add_sub_cancel])
      (ContinuousLinearMap.ext fun ⟨du, dv⟩ ↦ by
        apply Prod.ext
        · rfl
        · change e₂.symm (B (du, dv) - B₁ du) = dv
          rw [hB_split, add_sub_cancel_left, ← he₂']
          exact e₂.symm_apply_apply dv)
  have hfc_at : DifferentiableAt ℝ f_coord (u₀, v₀) :=
    hcoord_smooth.differentiableAt (by simp)
  have heG : (eG : (F × E) →L[ℝ] (F × ↥W)) = fderiv ℝ G_map (u₀, v₀) := by
    change D = fderiv ℝ G_map (u₀, v₀)
    exact ((ContinuousLinearMap.fst ℝ F E).hasFDerivAt.prodMk
      hfc_at.hasFDerivAt).fderiv.symm
  obtain ⟨Θ, hΘ_coe, h0_Θ, _, hΘ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hG_on hΩ_open h0_Ω (by simp) heG
  let σ : F → E := fun u ↦ (Θ.symm (u, w₀)).2
  let U_u : Set F := (fun u : F ↦ (u, w₀)) ⁻¹' Θ.target
  have hU_u_open : IsOpen U_u :=
    Θ.open_target.preimage (continuous_id.prodMk continuous_const)
  have hΘ_base : Θ (u₀, v₀) = (u₀, w₀) := by
    rw [hΘ_coe]
    exact Prod.ext rfl (by
      simp [G_map, f_coord, u₀, v₀, cM.left_inv (mem_extChartAt_source x₀),
        cG.left_inv (mem_extChartAt_source (1 : G)), one_smul, w₀])
  have hu₀_Uu : u₀ ∈ U_u := by
    change (u₀, w₀) ∈ Θ.target
    rw [← hΘ_base]
    exact Θ.map_source h0_Θ
  have hσ_self : σ u₀ = v₀ := by
    change (Θ.symm (u₀, w₀)).2 = v₀
    rw [← hΘ_base, Θ.left_inv h0_Θ]
  have hσ_smooth : ContDiffOn ℝ ∞ σ U_u := by
    have hinc : ContDiffOn ℝ ∞ (fun u : F ↦ (u, w₀)) U_u :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    exact (ContinuousLinearMap.snd ℝ F E).contDiff.comp_contDiffOn
      (hΘ_symm.comp hinc fun _ hu ↦ hu)
  have hσ_eq : ∀ u ∈ U_u, f_coord (u, σ u) = w₀ := by
    intro u hu
    have hright : Θ (Θ.symm (u, w₀)) = (u, w₀) := Θ.right_inv hu
    rw [hΘ_coe] at hright
    have hfst_u : (Θ.symm (u, w₀)).1 = u := congrArg Prod.fst hright
    have hsnd_eq : f_coord (Θ.symm (u, w₀)) = w₀ := congrArg Prod.snd hright
    have hpt : Θ.symm (u, w₀) = (u, σ u) := Prod.ext hfst_u rfl
    rwa [← hpt]
  let ρ : M → G := fun x ↦ cG.symm (σ (cM x))
  have hρ_x₀ : ρ x₀ = 1 := by
    simp only [ρ, u₀, hσ_self, v₀]
    exact cG.left_inv (mem_extChartAt_source (1 : G))
  let U_s : Set M := {x ∈ cM.source | cM x ∈ U_u ∧ σ (cM x) ∈ interior cG.target}
  have hU_s_open : IsOpen U_s := by
    let U_chart : Set M := cM.source ∩ cM ⁻¹' U_u
    have hU_chart_open : IsOpen U_chart :=
      isOpen_extChartAt_preimage' x₀ hU_u_open
    have hc_cont : ContinuousOn (fun x ↦ σ (cM x)) U_chart :=
      hσ_smooth.continuousOn.comp ((continuousOn_extChartAt x₀).mono Set.inter_subset_left)
        fun _ hx ↦ hx.2
    rw [show U_s = U_chart ∩ (fun x ↦ σ (cM x)) ⁻¹' interior cG.target from by
      ext x
      simp only [U_s, U_chart, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      tauto]
    exact hc_cont.isOpen_inter_preimage hU_chart_open isOpen_interior
  have hx₀Us : x₀ ∈ U_s := by
    refine ⟨mem_extChartAt_source x₀, hu₀_Uu, ?_⟩
    rw [show cM x₀ = u₀ from rfl, hσ_self]
    exact mem_interior_iff_mem_nhds.mpr (extChartAt_target_mem_nhds_of_boundaryless I (1 : G))
  have hUs_smooth : ContMDiffOn J I ∞ ρ U_s := by
    have hcM_on : ContMDiffOn J 𝓘(ℝ, F) ∞ cM U_s :=
      (contMDiffOn_extChartAt (x := x₀)).mono fun _ hx ↦ by
        rw [← extChartAt_source J x₀]
        exact hx.1
    have hσ_on : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ σ U_u :=
      contMDiffOn_iff_contDiffOn.mpr hσ_smooth
    exact (contMDiffOn_extChartAt_symm (1 : G)).comp
      (hσ_on.comp hcM_on fun _ hx ↦ hx.2.1) fun _ hx ↦ interior_subset (s := cG.target) hx.2.2
  have hnorm_at : ContinuousAt (fun x ↦ ρ x • x) x₀ :=
    continuous_smul.continuousAt.comp
      ((hUs_smooth.continuousOn.continuousAt (hU_s_open.mem_nhds hx₀Us)).prodMk continuousAt_id)
  have hev_V : ∀ᶠ x in 𝓝 x₀, ρ x • x ∈ V :=
    hnorm_at.preimage_mem_nhds (by simpa [hρ_x₀, one_smul] using hV_open.mem_nhds hx₀V)
  have hev_eq : ∀ᶠ x in 𝓝 x₀, (ψ (ρ x • x)).1 = (ψ x₀).1 := by
    filter_upwards [hU_s_open.mem_nhds hx₀Us] with x hx
    have h1 := hσ_eq (cM x) hx.2.1
    simpa only [f_coord, cM.left_inv hx.1, ρ, w₀] using h1
  have hev_V0 : ∀ᶠ x in 𝓝 x₀, x ∈ V := hV_open.mem_nhds hx₀V
  have hev_Us0 : ∀ᶠ x in 𝓝 x₀, x ∈ U_s := hU_s_open.mem_nhds hx₀Us
  have hev_all : ∀ᶠ x in 𝓝 x₀,
      x ∈ V ∧ x ∈ U_s ∧ ρ x • x ∈ V ∧ (ψ (ρ x • x)).1 = (ψ x₀).1 :=
    hev_V0.and (hev_Us0.and (hev_V.and hev_eq))
  obtain ⟨W₀, hW₀_sub, hW₀_open, hx₀W₀⟩ := mem_nhds_iff.mp hev_all
  refine existsSmoothMovingFrameNear_iff.mpr ⟨W₀, hW₀_open, hx₀W₀, ρ,
    isSmoothRightMovingFrameOn_iff.mpr
      ⟨hW₀_open, hUs_smooth.mono fun x hx ↦ (hW₀_sub hx).2.1,
        isRightMovingFrameOn_iff.mpr fun g x hx hgx ↦ ?_⟩⟩
  let p₁ : M := ρ x • x
  let p₂ : M := ρ (g • x) • (g • x)
  have hp₁_orb : p₁ ∈ V ∩ MulAction.orbit G x := ⟨(hW₀_sub hx).2.2.1, ⟨ρ x, rfl⟩⟩
  have hp₂_orb : p₂ ∈ V ∩ MulAction.orbit G x :=
    ⟨(hW₀_sub hgx).2.2.1, ⟨ρ (g • x) * g, by simp [p₂, mul_smul]⟩⟩
  have hsnd : (ψ p₁).2 = (ψ p₂).2 :=
    (hψ_snd_orb x (hW₀_sub hx).1 p₁ hp₁_orb).trans (hψ_snd_orb x (hW₀_sub hx).1 p₂ hp₂_orb).symm
  have hfst : (ψ p₁).1 = (ψ p₂).1 :=
    (hW₀_sub hx).2.2.2.trans (hW₀_sub hgx).2.2.2.symm
  have hψ_eq : ψ p₁ = ψ p₂ := Prod.ext hfst hsnd
  have hp₁_dom := hS₀_sub (hVS₀ hp₁_orb.1)
  have hp₂_dom := hS₀_sub (hVS₀ hp₂_orb.1)
  have hp₁₂ : p₁ = p₂ :=
    Φ.toPartialEquiv.injOn hp₁_dom.1 hp₂_dom.1 (φ.injOn hp₁_dom.2 hp₂_dom.2 hψ_eq)
  have hstab : ((ρ x)⁻¹ * (ρ (g • x) * g)) ∈ MulAction.stabilizer G x := by
    change ((ρ x)⁻¹ * (ρ (g • x) * g)) • x = x
    calc
      ((ρ x)⁻¹ * (ρ (g • x) * g)) • x = (ρ x)⁻¹ • p₂ := by simp [p₂, mul_smul]
      _ = (ρ x)⁻¹ • p₁ := by rw [hp₁₂]
      _ = x := inv_smul_smul (ρ x) x
  have hbot : (ρ x)⁻¹ * (ρ (g • x) * g) = 1 := by
    have hxU₁ : x ∈ U₁ := hVU₁ (hW₀_sub hx).1
    have hfree_x : MulAction.stabilizer G x = ⊥ := (isFreeActionOn_iff.mp hfreeU₁) x hxU₁
    simpa [hfree_x, Subgroup.mem_bot] using hstab
  exact eq_mul_inv_of_mul_eq (eq_of_inv_mul_eq_one hbot).symm

/-- **Converse of the Fels–Olver theorem**: if `G` acts freely on an open neighborhood of `x₀`
and regularly at `x₀`, then there exists a smooth local right moving frame near `x₀`. -/
theorem existsSmoothMovingFrameNear_of_free_of_regularAt
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G] [SecondCountableTopology G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [T2Space M] [BoundarylessManifold J M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    {x₀ : M} (hfree : IsFreeActionNear G x₀) (hreg : IsRegularActionAt G x₀) :
    ExistsSmoothMovingFrameNear I J G M x₀ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by simp
  have h2m : minSmoothness ℝ 2 ≤ ∞ := by rw [minSmoothness_of_isRCLikeNormedField]; simp
  have h3 : minSmoothness ℝ 3 ≤ ∞ := by rw [minSmoothness_of_isRCLikeNormedField]; simp
  have : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) h3
  have : LieGroup I 1 G := LieGroup.of_le (n := ∞) h1
  have : IsManifold J (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) h2m
  have : IsManifold J 1 M := IsManifold.of_le (n := ∞) h1
  have : ContMDiffSMul I J (minSmoothness ℝ 2) G M := ContMDiffSMul.of_le (m := ∞) h2m
  have : ContMDiffSMul I J 2 G M := ContMDiffSMul.of_le (m := ∞) (by simp)
  have : ContMDiffSMul I J 1 G M := ContMDiffSMul.of_le (m := ∞) h1
  rcases isFreeActionNear_iff.mp hfree with ⟨U₁, hU₁_open, hx₀U₁, hfreeU₁⟩
  -- Infinitesimal orbit basis and splitting of `F` at `x₀`.
  let bE : Module.Basis (Fin (finrank ℝ E)) ℝ (GroupLieAlgebra I G) :=
    Module.finBasis ℝ (GroupLieAlgebra I G)
  let infMap₀ : GroupLieAlgebra I G →ₗ[ℝ] F :=
    orbitInfinitesimalLinearMap I J (G := G) (M := M) x₀
  have hinf₀_inj : Function.Injective infMap₀ :=
    orbitInfinitesimalLinearMap_injective_of_stabilizer_eq_bot
      (I := I) (J := J) (G := G) (M := M) ((isFreeActionOn_iff.mp hfreeU₁) x₀ hx₀U₁)
  let W : Submodule ℝ F := LinearMap.range infMap₀
  obtain ⟨T, hWT⟩ := W.exists_isCompl
  let L₀ : (↥W × ↥T) ≃L[ℝ] F :=
    (Submodule.prodEquivOfIsCompl W T hWT).toContinuousLinearEquiv
  let L : F ≃L[ℝ] (↥W × ↥T) := L₀.symm
  have hL_left (w : ↥W) : L (w : F) = (w, (0 : ↥T)) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left W T hWT w
  have hdimW : finrank ℝ E = finrank ℝ ↥W := by
    calc
      finrank ℝ E = finrank ℝ (GroupLieAlgebra I G) :=
        (groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).finrank_eq.symm
      _ = finrank ℝ ↥W := (LinearMap.finrank_range_of_inj hinf₀_inj).symm
  let eW : Fin (finrank ℝ ↥W) ≃ Fin (finrank ℝ E) := Fin.castOrderIso hdimW.symm |>.toEquiv
  -- Partial diffeomorphism from `M` (around `x₀` inside `U₁`) to `W × T`.
  let chart₀ := (extChartPartialDiffeomorph J ∞ x₀).restrOpen U₁ hU₁_open
  let Φ : PartialDiffeomorph J 𝓘(ℝ, ↥W × ↥T) M (↥W × ↥T) ∞ :=
    chart₀.trans (L.toPartialDiffeomorph (n := ∞))
  have hx₀_chart₀ : x₀ ∈ chart₀.source := by
    rw [PartialDiffeomorph.restrOpen_source]
    exact ⟨(mem_extChartPartialDiffeomorph_source (I := J) (n := ∞) x₀).mpr
      (BoundarylessManifold.isInteriorPoint (I := J) (x := x₀)), hx₀U₁⟩
  have hx₀Φ : x₀ ∈ Φ.source := by
    dsimp only [Φ]
    rw [PartialDiffeomorph.trans_source]
    refine ⟨hx₀_chart₀, ?_⟩
    change chart₀ x₀ ∈ (L.toPartialDiffeomorph (n := ∞)).toPartialEquiv.source
    rw [L.toPartialDiffeomorph_toPartialEquiv]
    trivial
  have hΦ_sub_U₁ : Φ.source ⊆ U₁ := fun y hy ↦ by
    dsimp only [Φ] at hy
    rw [PartialDiffeomorph.trans_source] at hy
    have hyc := hy.1
    rw [PartialDiffeomorph.restrOpen_source] at hyc
    exact hyc.2
  let D_M : Π x : M, Submodule ℝ (TangentSpace J x) :=
    fun x ↦ LinearMap.range (orbitInfinitesimalLinearMap I J (G := G) (M := M) x)
  let V_M : Fin (finrank ℝ E) → Π x : M, TangentSpace J x :=
    fun i x ↦ fundamentalVectorField (I := I) J (bE i) x
  have hframe_M : IsDistributionFrameOn J ∞ D_M V_M U₁ :=
    isDistributionFrameOn_orbitDistribution bE hfreeU₁
  have hinv_M : IsInvolutiveDistributionOn J D_M U₁ :=
    isInvolutiveDistributionOn_orbitDistribution bE hfreeU₁
  -- Transport `D_M` and `V_M` along `Φ.symm` to `Φ.target ⊆ W × T`.
  let D_WT : Π p : ↥W × ↥T, Submodule ℝ (TangentSpace 𝓘(ℝ, ↥W × ↥T) p) :=
    fun p ↦ (D_M (Φ.symm p)).comap
      (mfderivWithin 𝓘(ℝ, ↥W × ↥T) J Φ.symm Φ.symm.source p).toLinearMap
  have hframe_WT0 :
      IsDistributionFrameOn 𝓘(ℝ, ↥W × ↥T) ∞ D_WT
        (fun i ↦ VectorField.mpullbackWithin 𝓘(ℝ, ↥W × ↥T) J Φ.symm (V_M i) Φ.symm.source)
        (Φ.symm.source ∩ Φ.symm ⁻¹' U₁) :=
    hframe_M.comap_mfderivWithin Φ.symm (le_of_eq (by simp))
  have htarget_sub : Φ.target ⊆ Φ.symm.source ∩ Φ.symm ⁻¹' U₁ := fun p hp ↦
    ⟨hp, hΦ_sub_U₁ (Φ.map_target hp)⟩
  let X_WT : Fin (finrank ℝ ↥W) → Π p : ↥W × ↥T, TangentSpace 𝓘(ℝ, ↥W × ↥T) p :=
    fun i ↦ VectorField.mpullbackWithin 𝓘(ℝ, ↥W × ↥T) J Φ.symm (V_M (eW i)) Φ.symm.source
  have hframe_WT : IsDistributionFrameOn 𝓘(ℝ, ↥W × ↥T) ∞ D_WT X_WT Φ.target := by
    have h0 := hframe_WT0.mono htarget_sub
    refine ⟨fun i ↦ h0.contMDiffOn (eW i), fun {p} hp ↦ ?_, fun {p} hp ↦ ?_⟩
    · exact (h0.linearIndependent hp).comp eW eW.injective
    · have hrg : Set.range (fun i ↦ X_WT i p) =
          Set.range (fun i ↦ VectorField.mpullbackWithin 𝓘(ℝ, ↥W × ↥T) J Φ.symm (V_M i)
            Φ.symm.source p) :=
        eW.surjective.range_comp
          (fun i ↦ VectorField.mpullbackWithin 𝓘(ℝ, ↥W × ↥T) J Φ.symm (V_M i)
            Φ.symm.source p)
      rw [hrg]
      exact h0.span_eq hp
  have hinv_WT : IsInvolutiveDistributionOn 𝓘(ℝ, ↥W × ↥T) D_WT Φ.target := by
    have hinv_src : IsInvolutiveDistributionOn J D_M Φ.source := hinv_M.mono hΦ_sub_U₁
    refine Φ.isInvolutiveDistributionOn hinv_src h2m fun x hx v ↦ ?_
    have hinv := Φ.mfderiv_symm_apply_mfderiv_apply (by simp) hx v
    have hinv_pt : Φ.symm (Φ x) = x := Φ.left_inv hx
    have hder : mfderivWithin 𝓘(ℝ, ↥W × ↥T) J Φ.symm Φ.symm.source (Φ x) =
        mfderiv 𝓘(ℝ, ↥W × ↥T) J Φ.symm (Φ x) :=
      Φ.symm.mfderivWithin_source (Φ.map_source hx)
    dsimp only [D_WT]
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hder]
    constructor
    · intro hv
      rwa [hinv, hinv_pt]
    · intro hv
      rwa [hinv, hinv_pt] at hv
  -- Compute `D_WT (Φ x₀) = W × 0`, transverse to `0 × T`.
  let p₀ : ↥W × ↥T := Φ x₀
  have hp₀_tgt : p₀ ∈ Φ.target := Φ.map_source hx₀Φ
  have hΦ_mfderiv_x₀ : mfderiv J 𝓘(ℝ, ↥W × ↥T) Φ x₀ = L.toContinuousLinearMap := by
    have hL_coe : ⇑(L.toPartialDiffeomorph (n := ∞)) = ⇑L := by
      funext z
      exact congrArg (fun p : PartialEquiv F (↥W × ↥T) ↦ p z)
        (L.toPartialDiffeomorph_toPartialEquiv (n := ∞))
    have hcomp : (⇑Φ : M → ↥W × ↥T) = ⇑L ∘ ⇑(extChartAt J x₀) := by
      funext y
      dsimp only [Φ, chart₀]
      rw [PartialDiffeomorph.coe_trans, Function.comp_apply, hL_coe,
        PartialDiffeomorph.coe_restrOpen, TauCeti.coe_extChartPartialDiffeomorph]
      rfl
    have hL_at : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ↥W × ↥T) L (extChartAt J x₀ x₀) :=
      (L.contDiff.contMDiff (n := ∞)).mdifferentiableAt (by simp)
    have hderiv := mfderiv_comp x₀ hL_at (mdifferentiableAt_extChartAt (mem_chart_source H' x₀))
    rw [← hcomp] at hderiv
    apply ContinuousLinearMap.ext
    intro v
    have hv := DFunLike.congr_fun hderiv v
    have hid :
        NormedSpace.fromTangentSpace (extChartAt J x₀ x₀)
          ((mfderiv J 𝓘(ℝ, F) (extChartAt J x₀) x₀) v) = (v : F) := by
      change (mfderiv J 𝓘(ℝ, F) (extChartAt J x₀) x₀) v = (v : F)
      rw [TauCeti.mfderiv_extChartAt_eq_id x₀]
      rfl
    rw [hv, mfderiv_eq_fderiv, L.fderiv]
    change L (NormedSpace.fromTangentSpace (extChartAt J x₀ x₀)
      ((mfderiv J 𝓘(ℝ, F) (extChartAt J x₀) x₀) v)) = L (v : F)
    exact congrArg L hid
  have hΦ_inj : Function.Injective (mfderiv J 𝓘(ℝ, ↥W × ↥T) Φ x₀) := by
    rw [hΦ_mfderiv_x₀]
    exact L.injective
  have hD_p₀ : D_WT p₀ = LinearMap.range (LinearMap.inl ℝ ↥W ↥T) := by
    have hmap : (D_M x₀).map (mfderiv J 𝓘(ℝ, ↥W × ↥T) Φ x₀).toLinearMap = D_WT p₀ :=
      Φ.map_mfderiv_eq_comap_mfderivWithin_symm (by simp) D_M hx₀Φ
    rw [← hmap, hΦ_mfderiv_x₀]
    ext ⟨w, t⟩
    change (∃ y ∈ D_M x₀, L y = (w, t)) ↔ ∃ w' : ↥W, (w', (0 : ↥T)) = (w, t)
    constructor
    · rintro ⟨_, ⟨ξ, rfl⟩, hwt⟩
      let w0 : ↥W := ⟨infMap₀ ξ, ξ, rfl⟩
      exact ⟨w0, (hL_left w0).symm.trans hwt⟩
    · rintro ⟨w', hw'⟩
      rcases w'.property with ⟨ξ, hξ⟩
      refine ⟨infMap₀ ξ, ⟨ξ, rfl⟩, ?_⟩
      rw [show (infMap₀ ξ : F) = (w' : F) from hξ]
      exact (hL_left w').trans hw'
  have htrans₀ : Disjoint (D_WT p₀) (LinearMap.ker (LinearMap.fst ℝ ↥W ↥T)) := by
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    change v ∈ D_WT p₀ at hv1
    rw [hD_p₀] at hv1
    rcases hv1 with ⟨w, rfl⟩
    have h2 : w = 0 := LinearMap.mem_ker.mp hv2
    exact Prod.ext h2 rfl
  -- Apply Frobenius in product coordinates to flatten `D_WT` on `φ.source`.
  have hframe_top : IsDistributionFrameOn 𝓘(ℝ, ↥W × ↥T) ((⊤ : ℕ∞) + 1) D_WT X_WT Φ.target := by
    rwa [show ((⊤ : ℕ∞) + 1 : ℕ∞ω) = ∞ from by
      rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]]
  obtain ⟨φ, hp₀φ, _, hφ_smooth, hφ_symm, hφ_ker⟩ :=
    hframe_top.exists_openPartialHomeomorph_map_fderiv_eq_ker_snd Φ.open_target hinv_WT
      hp₀_tgt htrans₀
  let S₀ : Set M := Φ.source ∩ Φ ⁻¹' φ.source
  have hS₀_open : IsOpen S₀ :=
    Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source φ.open_source
  have hx₀S₀ : x₀ ∈ S₀ := ⟨hx₀Φ, hp₀φ⟩
  -- Shrink via regularity at `x₀` to an open regular neighborhood `V ⊆ S₀`.
  obtain ⟨V, hV_open, hx₀V, hVS₀, hV_reg⟩ :=
    (isRegularActionAt_iff.mp hreg) S₀ (hS₀_open.mem_nhds hx₀S₀)
  have hVU₁ : V ⊆ U₁ := hVS₀.trans (Set.inter_subset_left.trans hΦ_sub_U₁)
  have hψ_smooth : ContMDiffOn J 𝓘(ℝ, ↥W × ↥T) ∞ (fun y ↦ φ (Φ y)) S₀ := by
    have hφ' : ContMDiffOn 𝓘(ℝ, ↥W × ↥T) 𝓘(ℝ, ↥W × ↥T) ∞ φ φ.source :=
      contMDiffOn_iff_contDiffOn.2 (by simpa using hφ_smooth)
    exact hφ'.comp (Φ.contMDiffOn.mono Set.inter_subset_left) Set.inter_subset_right
  have hΦ_ker : ∀ y ∈ S₀, ∀ ξ : GroupLieAlgebra I G,
      fderiv ℝ φ (Φ y) (mfderiv J 𝓘(ℝ, ↥W × ↥T) Φ y (fundamentalVectorField (I := I) J ξ y)) ∈
        LinearMap.ker (LinearMap.snd ℝ ↥W ↥T) := by
    intro y hy ξ
    rw [← hφ_ker (Φ y) hy.2]
    refine ⟨_, ?_, rfl⟩
    have hmap := Φ.map_mfderiv_eq_comap_mfderivWithin_symm (by simp) D_M hy.1
    dsimp only [D_WT]
    rw [← hmap]
    exact ⟨_, ⟨ξ, rfl⟩, rfl⟩
  have hψ_snd_orb := orbit_snd_const_of_isPreconnected Φ φ hV_open hVS₀ Subset.rfl
    hφ_smooth hψ_smooth hΦ_ker hV_reg
  exact implicit_frame_of_flattened hfreeU₁ W T hdimW hinf₀_inj Φ hx₀Φ hΦ_inj φ hp₀φ
    hφ_smooth hφ_symm (hΦ_ker x₀ hx₀S₀) hS₀_open hx₀S₀ hV_open hx₀V hVS₀ hVU₁ Subset.rfl
    hψ_smooth hψ_snd_orb

/-- **Fels–Olver theorem (pointwise regularity form)**: a smooth local right moving frame
exists near `x₀` if and only if `G` acts freely near `x₀` and regularly at `x₀`. -/
theorem existsSmoothMovingFrameNear_iff_free_and_regularAt
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G] [SecondCountableTopology G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [T2Space M] [BoundarylessManifold J M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    {x₀ : M} :
    ExistsSmoothMovingFrameNear I J G M x₀ ↔
      IsFreeActionNear G x₀ ∧ IsRegularActionAt G x₀ :=
  ⟨fun h ↦ let ⟨_, _, hx₀, _, hρ⟩ := existsSmoothMovingFrameNear_iff.mp h
      ⟨hρ.isFreeActionNear hx₀, hρ.isRegularActionAt hx₀⟩,
    fun ⟨hfree, hreg⟩ ↦ existsSmoothMovingFrameNear_of_free_of_regularAt hfree hreg⟩

/-- **Fels–Olver theorem (neighborhood regularity form)**: a smooth local right moving frame
exists near `x₀` if and only if `G` acts freely and regularly in a neighborhood of `x₀`. -/
theorem existsSmoothMovingFrameNear_iff_free_and_regularNear
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G] [SecondCountableTopology G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [T2Space M] [BoundarylessManifold J M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    {x₀ : M} :
    ExistsSmoothMovingFrameNear I J G M x₀ ↔
      IsFreeActionNear G x₀ ∧ IsRegularActionNear G x₀ :=
  ⟨fun h ↦ let ⟨_, _, hx₀, _, hρ⟩ := existsSmoothMovingFrameNear_iff.mp h
      ⟨hρ.isFreeActionNear hx₀, hρ.isRegularActionNear hx₀⟩,
    fun ⟨hfree, hreg⟩ ↦
      existsSmoothMovingFrameNear_of_free_of_regularAt hfree hreg.isRegularActionAt⟩

end ConverseFelsOlver

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

local instance instContMDiffSMulMultiplicativeReal {n : ℕ∞ω} :
    ContMDiffSMul 𝓘(ℝ) 𝓘(ℝ) n (Multiplicative ℝ) ℝ where
  contMDiff_smul := contMDiff_add (I := 𝓘(ℝ)) (n := n) (G := ℝ)

/-- **Positive global witness (`Multiplicative ℝ` acting by translation on `ℝ`)**: the map
`ρ(x) = -x` (multiplicatively) is a global smooth right moving frame, verifying freeness,
regularity, and constant invariantization `ι(f)(x) = f(0)`. -/
theorem isSmoothRightMovingFrameOn_multiplicative_real (x₀ : ℝ) :
    let ρ : ℝ → Multiplicative ℝ := fun x ↦ Multiplicative.ofAdd (-x)
    IsSmoothRightMovingFrameOn 𝓘(ℝ) 𝓘(ℝ) Set.univ ρ ∧
      IsRightMovingFrame (Multiplicative ℝ) ρ ∧
      IsFreeActionNear (Multiplicative ℝ) x₀ ∧
      IsRegularActionNear (Multiplicative ℝ) x₀ ∧
      ∀ (f : ℝ → ℝ) (x : ℝ), invariantization ρ f x = f 0 := by
  intro ρ
  have hsmooth : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ ρ Set.univ := by
    change ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : ℝ ↦ -x) Set.univ
    exact (contDiff_neg (𝕜 := ℝ) (F := ℝ) (n := ∞)).contMDiff.contMDiffOn
  have hrf : IsRightMovingFrame (Multiplicative ℝ) ρ := by
    rw [isRightMovingFrame_iff]
    intro g x
    change Multiplicative.ofAdd (-(g.toAdd + x)) =
      Multiplicative.ofAdd (-x) * (Multiplicative.ofAdd g.toAdd)⁻¹
    rw [← ofAdd_neg, ← ofAdd_add]
    congr 1
    ring
  have hs : IsSmoothRightMovingFrameOn 𝓘(ℝ) 𝓘(ℝ) Set.univ ρ :=
    isSmoothRightMovingFrameOn_iff.mpr ⟨isOpen_univ, hsmooth, hrf.isRightMovingFrameOn Set.univ⟩
  refine ⟨hs, hrf, hs.isFreeActionNear (Set.mem_univ x₀),
    hs.isRegularActionNear (Set.mem_univ x₀), fun f x ↦ ?_⟩
  rw [invariantization_apply]
  change f (-(x : ℝ) + x) = f 0
  simp

/-- **Positive local witness (`ℝˣ` acting by scaling on `(0, ∞)`)**: the map `x ↦ x⁻¹` is a
smooth right moving frame on `Set.Ioi 0`, implying freeness and regularity near `1`. -/
theorem isSmoothRightMovingFrameOn_units_real_Ioi :
    let ρ : ℝ → ℝˣ := fun x ↦ if hx : x ≠ 0 then (Units.mk0 x hx)⁻¹ else 1
    IsSmoothRightMovingFrameOn 𝓘(ℝ) 𝓘(ℝ) (Set.Ioi (0 : ℝ)) ρ ∧
      IsFreeActionNear ℝˣ (1 : ℝ) ∧
      IsRegularActionNear ℝˣ (1 : ℝ) ∧
      ExistsSmoothMovingFrameNear 𝓘(ℝ) 𝓘(ℝ) ℝˣ ℝ (1 : ℝ) := by
  intro ρ
  have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hsmooth : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ ρ (Set.Ioi (0 : ℝ)) := by
    let e := Units.isOpenEmbedding_val (R := ℝ)
    let φ := e.toOpenPartialHomeomorph Units.val
    have hinv_cont : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ φ.symm (Set.range (Units.val : ℝˣ → ℝ)) :=
      contMDiffOn_isOpenEmbedding_symm e
    have hrec_cont : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : ℝ ↦ x⁻¹) (Set.Ioi (0 : ℝ)) :=
      contMDiffOn_iff_contDiffOn.mpr
        ((contDiffOn_inv (𝕜 := ℝ) (n := ∞)).mono fun _ hx ↦ ne_of_gt hx)
    refine (hinv_cont.comp hrec_cont
      (fun x hx ↦ ⟨Units.mk0 x⁻¹ (inv_ne_zero (ne_of_gt hx)), rfl⟩)).congr ?_
    intro x hx
    have hxn : x ≠ 0 := ne_of_gt hx
    apply Units.ext
    have hmem : x⁻¹ ∈ Set.range (Units.val : ℝˣ → ℝ) :=
      ⟨Units.mk0 x⁻¹ (inv_ne_zero hxn), rfl⟩
    have hleft : (φ.symm x⁻¹ : ℝ) = x⁻¹ := e.toOpenPartialHomeomorph_right_inv _ hmem
    have hr : ρ x = (Units.mk0 x hxn)⁻¹ := by simp [ρ, hxn]
    dsimp only [Function.comp_apply]
    rw [hr]
    simpa only [Units.val_inv_eq_inv_val, Units.val_mk0] using hleft.symm
  have hrf : IsRightMovingFrameOn ℝˣ (Set.Ioi (0 : ℝ)) ρ := by
    rw [isRightMovingFrameOn_iff]
    intro g x hx hgx
    have hxn : x ≠ 0 := ne_of_gt hx
    have hgxn : (g • x) ≠ 0 := ne_of_gt hgx
    have hr1 : ρ x = (Units.mk0 x hxn)⁻¹ := by simp [ρ, hxn]
    have hr2 : ρ (g • x) = (Units.mk0 (g • x) hgxn)⁻¹ := by simp [ρ, hgxn]
    rw [hr2, hr1]
    apply Units.ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.smul_def, smul_eq_mul]
    field_simp [hxn, g.ne_zero]
  have hs : IsSmoothRightMovingFrameOn 𝓘(ℝ) 𝓘(ℝ) (Set.Ioi (0 : ℝ)) ρ :=
    isSmoothRightMovingFrameOn_iff.mpr ⟨hopen, hsmooth, hrf⟩
  refine ⟨hs, hs.isFreeActionNear (Set.mem_Ioi.mpr zero_lt_one),
    hs.isRegularActionNear (Set.mem_Ioi.mpr zero_lt_one),
    existsSmoothMovingFrameNear_iff.mpr
      ⟨Set.Ioi (0 : ℝ), hopen, Set.mem_Ioi.mpr zero_lt_one, ρ, hs⟩⟩

/-- **Negative sharpness witness (`ℝˣ` acting on `ℝ` at `0`)**: since `0` is fixed by the
entire group `ℝˣ`, the action is not free near `0` and admits no smooth moving frame near `0`. -/
theorem not_existsSmoothMovingFrameNear_units_real_zero :
    ¬ IsFreeActionNear ℝˣ (0 : ℝ) ∧ ¬ ExistsSmoothMovingFrameNear 𝓘(ℝ) 𝓘(ℝ) ℝˣ ℝ (0 : ℝ) := by
  have : SecondCountableTopology ℝˣ :=
    (Units.isOpenEmbedding_val (R := ℝ)).isEmbedding.secondCountableTopology
  have hnfree : ¬ IsFreeActionNear ℝˣ (0 : ℝ) := by
    intro h
    rcases isFreeActionNear_iff.mp h with ⟨U, _, h0, hfree⟩
    have hbot : MulAction.stabilizer ℝˣ (0 : ℝ) = ⊥ := (isFreeActionOn_iff.mp hfree) 0 h0
    have hmem : (-1 : ℝˣ) ∈ MulAction.stabilizer ℝˣ (0 : ℝ) := by
      change ((-1 : ℝˣ) : ℝ) * 0 = 0
      simp
    rw [hbot, Subgroup.mem_bot] at hmem
    have hval := congrArg Units.val hmem
    norm_num at hval
  exact ⟨hnfree, fun h ↦
    hnfree (existsSmoothMovingFrameNear_iff_free_and_regularNear.mp h).1⟩

end Witnesses

end MovingFrame
