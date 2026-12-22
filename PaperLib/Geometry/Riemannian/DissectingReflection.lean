module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.PathConnected
public import PaperLib.Geometry.Riemannian.IsometryFixedPoints

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Int
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.FiberBundle.GroupCocycle

/-!
# Reflections and Dissecting Reflections on Riemannian Manifolds

This module develops the local and global geometry of isometric reflections and dissecting
reflections on connected and simply connected smooth Riemannian manifolds:

1. **Reflections and dissecting reflections**: `Riemannian.IsReflection` and
   `Riemannian.IsDissectingReflection`, together with `Riemannian.IsReflection.ne_one_and_mul_self`
   proving that every reflection under a faithful Riemannian isometry action on a connected
   manifold is a non-identity involution admitting a codimension-one fixed tangent space.
2. **Local normal-ball dichotomy**: `Riemannian.codim_dichotomy_of_mem_fixedBy`,
   `Riemannian.dense_compl_fixedBy_of_ne_one`, `Riemannian.riemannianLog_smul_of_mem_normalBall`,
   `Riemannian.isPathConnected_normalBall_sdiff_fixedBy_of_codim_ge_two`, and
   `Riemannian.exists_normalBall_halfSpaces_of_codim_one`.
3. **Global decomposition of dissecting reflections**: `Riemannian.dissecting_two_components`,
   `Riemannian.dissecting_natCard_connectedComponents`, and `Riemannian.dissecting_pure_codim_one`
   show that every dissecting reflection divides `(MulAction.fixedBy M r)ᶜ` into two swapped open
   connected components and has a pure codimension-one smooth embedded fixed-point submanifold.
4. **Simply connected manifolds**: `Riemannian.isDissecting_of_simplyConnectedSpace` proves that
   every reflection on a simply connected Riemannian manifold is dissecting via a `ℤˣ` covering
   bundle glued with `TauCeti.fiberBundleCoreOfGroupCocycle`.
5. **Euclidean witnesses**: `Riemannian.reflectAxis_dissecting_witness` and
   `Riemannian.pointInversion_not_isReflection_witness` on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Riemannian.IsReflection`, `Riemannian.isReflection_def`, `Riemannian.isReflection_iff`,
  `Riemannian.IsDissectingReflection`, `Riemannian.isDissectingReflection_def`,
  `Riemannian.isDissectingReflection_iff`.
- `Riemannian.isReflection_of_codim_one`, `Riemannian.IsReflection.exists_codim_one`,
  `Riemannian.IsReflection.ne_one_and_mul_self`, `Riemannian.isReflection_iff_exists_codim_one`.
- `Riemannian.codim_dichotomy_of_mem_fixedBy`, `Riemannian.dense_compl_fixedBy_of_ne_one`,
  `Riemannian.riemannianLog_smul_of_mem_normalBall`,
  `Riemannian.isPathConnected_normalBall_sdiff_fixedBy_of_codim_ge_two`,
  `Riemannian.exists_normalBall_halfSpaces_of_codim_one`.
- `Riemannian.dissecting_two_components`, `Riemannian.dissecting_natCard_connectedComponents`,
  `Riemannian.dissecting_pure_codim_one`, `Riemannian.isDissecting_of_simplyConnectedSpace`.
- `Riemannian.reflectAxis_dissecting_witness`,
  `Riemannian.pointInversion_not_isReflection_witness`.

## References

- K.-H. Neeb and G. Ólafsson, *Wedge domains in compactly causal symmetric spaces*, Int. Math.
  Res. Not. IMRN (2022), Theorem 3.
- D. V. Alekseevsky, A. Kriegl, M. Losik, and P. W. Michor, *Reflection groups on Riemannian
  manifolds*, Ann. Mat. Pura Appl. 186 (2007), 25–58, Theorem 2.8.
* Suyoung Choi, Tao Gong, *On Sections of Quotient maps by Isometries*, arXiv:2609.26452 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle Function Manifold Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Riemannian

/-! ### 1. Reflections, dissecting reflections, and involutive rigidity -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- An element `r : G` acting on a charted manifold `M` modeled on `(E, I)` is a **reflection** if
`1 ≤ Module.finrank ℝ E` and `MulAction.fixedBy M r` possesses a connected component that is a
smooth embedded submanifold of codimension `1` (`Module.finrank ℝ E - 1`). -/
def IsReflection (I : ModelWithCorners ℝ E H) (G M : Type*) [Group G] [MulAction G M]
    [TopologicalSpace M] [ChartedSpace H M] (r : G) : Prop :=
  1 ≤ Module.finrank ℝ E ∧
    ∃ x ∈ MulAction.fixedBy M r,
      Manifold.IsEmbeddedSubmanifold I ∞ (Module.finrank ℝ E - 1)
        (connectedComponentIn (MulAction.fixedBy M r) x)

/-- Defining formula for `Riemannian.IsReflection`. -/
theorem isReflection_def (I : ModelWithCorners ℝ E H) (G M : Type*) [Group G] [MulAction G M]
    [TopologicalSpace M] [ChartedSpace H M] (r : G) :
    IsReflection I G M r ↔
      1 ≤ Module.finrank ℝ E ∧
        ∃ x ∈ MulAction.fixedBy M r,
          Manifold.IsEmbeddedSubmanifold I ∞ (Module.finrank ℝ E - 1)
            (connectedComponentIn (MulAction.fixedBy M r) x) :=
  Iff.rfl

@[simp, grind =]
theorem isReflection_iff {I : ModelWithCorners ℝ E H} {G M : Type*} [Group G] [MulAction G M]
    [TopologicalSpace M] [ChartedSpace H M] {r : G} :
    IsReflection I G M r ↔
      1 ≤ Module.finrank ℝ E ∧
        ∃ x ∈ MulAction.fixedBy M r,
          Manifold.IsEmbeddedSubmanifold I ∞ (Module.finrank ℝ E - 1)
            (connectedComponentIn (MulAction.fixedBy M r) x) :=
  Iff.rfl

/-- An element `r : G` acting on `M` is a **dissecting reflection** if it is a reflection and the
complement `(MulAction.fixedBy M r)ᶜ` of its fixed-point set is disconnected. -/
def IsDissectingReflection (I : ModelWithCorners ℝ E H) (G M : Type*) [Group G] [MulAction G M]
    [TopologicalSpace M] [ChartedSpace H M] (r : G) : Prop :=
  IsReflection I G M r ∧ ¬ ConnectedSpace ((MulAction.fixedBy M r)ᶜ : Set M)

/-- Defining formula for `Riemannian.IsDissectingReflection`. -/
theorem isDissectingReflection_def (I : ModelWithCorners ℝ E H) (G M : Type*) [Group G]
    [MulAction G M] [TopologicalSpace M] [ChartedSpace H M] (r : G) :
    IsDissectingReflection I G M r ↔
      IsReflection I G M r ∧ ¬ ConnectedSpace ((MulAction.fixedBy M r)ᶜ : Set M) :=
  Iff.rfl

@[simp, grind =]
theorem isDissectingReflection_iff {I : ModelWithCorners ℝ E H} {G M : Type*} [Group G]
    [MulAction G M] [TopologicalSpace M] [ChartedSpace H M] {r : G} :
    IsDissectingReflection I G M r ↔
      IsReflection I G M r ∧ ¬ ConnectedSpace ((MulAction.fixedBy M r)ᶜ : Set M) :=
  Iff.rfl

/-- Every dissecting reflection is in particular a reflection. -/
theorem IsDissectingReflection.isReflection {I : ModelWithCorners ℝ E H} {G M : Type*} [Group G]
    [MulAction G M] [TopologicalSpace M] [ChartedSpace H M] {r : G}
    (hr : IsDissectingReflection I G M r) : IsReflection I G M r :=
  hr.1

/-- For a dissecting reflection `r`, the complement `(MulAction.fixedBy M r)ᶜ` is not connected. -/
theorem IsDissectingReflection.not_connectedSpace_compl_fixedBy {I : ModelWithCorners ℝ E H}
    {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M] [ChartedSpace H M] {r : G}
    (hr : IsDissectingReflection I G M r) :
    ¬ ConnectedSpace ((MulAction.fixedBy M r)ᶜ : Set M) :=
  hr.2

end Defs

private lemma subset_or_subset_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {S u v : Set X} (hS : IsPreconnected S) (hne : S.Nonempty)
    (hu : IsOpen u) (hv : IsOpen v) (hdisj : Disjoint u v) (hsub : S ⊆ u ∪ v) :
    S ⊆ u ∨ S ⊆ v := by
  obtain ⟨x, hx⟩ := hne
  rcases hsub hx with hxu | hxv
  · exact Or.inl (hS.subset_left_of_subset_union hu hv hdisj hsub ⟨x, hx, hxu⟩)
  · exact Or.inr (hS.subset_right_of_subset_union hu hv hdisj hsub ⟨x, hx, hxv⟩)

section Involution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {G : Type*} [Group G] [MulAction G M]

/-- If `r : G` acts by smooth Riemannian isometries and fixes `x : M` with codimension-one fixed
tangent subspace, then `r` satisfies `Riemannian.IsReflection`. -/
theorem isReflection_of_codim_one
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {r : G} {x : M} (hx : x ∈ MulAction.fixedBy M r)
    (hcodim : Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) x) + 1 =
      Module.finrank ℝ E) :
    IsReflection I G M r := by
  refine ⟨by omega, x, hx, ?_⟩
  have hxS : x ∈ ⋂ g ∈ ({r} : Set G), MulAction.fixedBy M g := by simpa using hx
  have hS : ∀ g ∈ ({r} : Set G),
      ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y :=
    fun g hg ↦ mem_singleton_iff.1 hg ▸ hiso r
  have hemb := isEmbeddedSubmanifold_connectedComponentIn_fixedBy hS hxS
  have hdim : Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) x) =
      Module.finrank ℝ E - 1 := by omega
  rwa [Set.biInter_singleton, hdim] at hemb

/-- Any reflection under a smooth Riemannian isometry action admits a fixed point `x` whose fixed
tangent subspace `fixedTangentSubspace I {r} x` has codimension `1`. -/
theorem IsReflection.exists_codim_one
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {r : G} (hr : IsReflection I G M r) :
    ∃ x ∈ MulAction.fixedBy M r,
      Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) x) + 1 = Module.finrank ℝ E := by
  obtain ⟨hpos, x, hx, hemb⟩ := hr
  refine ⟨x, hx, ?_⟩
  have h1 := hemb.finrank_submanifoldTangentSubspace (by simp : (1 : ℕ∞ω) ≤ ∞)
    (mem_connectedComponentIn hx)
  have hmem_ccS : x ∈ connectedComponentIn (⋂ g ∈ ({r} : Set G), MulAction.fixedBy M g) x := by
    rw [Set.biInter_singleton]; exact mem_connectedComponentIn hx
  have hS : ∀ g ∈ ({r} : Set G),
      ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y :=
    fun g hg ↦ mem_singleton_iff.1 hg ▸ hiso r
  have h2 := finrank_submanifoldTangentSubspace_fixedBy hS hmem_ccS
  rw [Set.biInter_singleton] at h2
  have heq := h2.symm.trans h1
  omega

/-- Smooth Riemannian isometry reflection characterization via codimension-one fixed tangent
spaces. -/
theorem isReflection_iff_exists_codim_one
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y) {r : G} :
    IsReflection I G M r ↔
      ∃ x ∈ MulAction.fixedBy M r,
        Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) x) + 1 = Module.finrank ℝ E :=
  ⟨fun hr ↦ hr.exists_codim_one hiso,
    fun ⟨_, hx, hcodim⟩ ↦ isReflection_of_codim_one hiso hx hcodim⟩

/-- On a connected Riemannian manifold with a faithful isometric `G`-action, every reflection `r`
satisfies `r ≠ 1`, `r * r = 1`, and admits a fixed point of codimension `1`. -/
theorem IsReflection.ne_one_and_mul_self [ConnectedSpace M] [FaithfulSMul G M]
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {r : G} (hr : IsReflection I G M r) :
    r ≠ 1 ∧ r * r = 1 ∧
      ∃ x ∈ MulAction.fixedBy M r,
        Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) x) + 1 = Module.finrank ℝ E := by
  obtain ⟨x, hx, hcodim⟩ := hr.exists_codim_one hiso
  obtain ⟨hr1, hrr, -, -⟩ := codim_one_fixedBy_singleton_zmod2 I M hiso hx hcodim
  exact ⟨hr1, hrr, x, hx, hcodim⟩

end Involution

/-! ### 2. Local normal-ball geometry at codimension-`1` and codimension-`≥ 2` fixed points -/

section LocalIsometryContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {G : Type*} [Monoid G] [MulAction G M]

private lemma continuousConstSMul_of_isometry
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y) :
    ContinuousConstSMul G M where
  continuous_const_smul g := by
    obtain ⟨Φ, hΦ⟩ := hiso g
    rw [show (fun y : M ↦ g • y) = Φ from funext fun y ↦ (hΦ y).symm]
    exact Φ.toDiffeomorph.continuous

private lemma isClosed_fixedBy_of_isometry [T2Space M]
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y) (g : G) :
    IsClosed (MulAction.fixedBy M g) :=
  isClosed_eq ((continuousConstSMul_of_isometry hiso).continuous_const_smul g) continuous_id

end LocalIsometryContinuity

section LocalNormalBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {G : Type*} [Group G] [MulAction G M]

/-- **Codimension dichotomy at fixed points of non-identity isometries.** Under a faithful
isometric action on a connected Riemannian manifold, at every fixed point `x` of `r ≠ 1`, the
fixed tangent subspace `fixedTangentSubspace I {r} x` has either codimension `1` or codimension at
least `2`. -/
theorem codim_dichotomy_of_mem_fixedBy [ConnectedSpace M] [FaithfulSMul G M]
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {r : G} (hr1 : r ≠ 1) {x : M} (hx : x ∈ MulAction.fixedBy M r) :
    Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) x) + 1 = Module.finrank ℝ E ∨
      Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) x) + 2 ≤ Module.finrank ℝ E := by
  have : FiniteDimensional ℝ (TangentSpace I x) := VectorBundle.finiteDimensional ℝ E _ x
  have hdim_ts : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
    VectorBundle.finrank_eq ℝ E _ x
  have hle : Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) x) ≤ Module.finrank ℝ E :=
    hdim_ts ▸ Submodule.finrank_le (fixedTangentSubspace I ({r} : Set G) x)
  have hne : Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) x) ≠ Module.finrank ℝ E := by
    intro heq
    have htop : fixedTangentSubspace I ({r} : Set G) x = ⊤ :=
      Submodule.eq_top_of_finrank_eq (heq.trans hdim_ts.symm)
    let r' : MulAction.stabilizer G x := ⟨r, MulAction.mem_stabilizer_iff.2 hx⟩
    have hrep1 : isotropyRep I M hiso x r' = 1 := by
      ext v
      have hvW : v ∈ fixedTangentSubspace I ({r} : Set G) x := htop ▸ Submodule.mem_top
      exact (isotropyRep_apply I M hiso x r' v).trans
        (mem_fixedTangentSubspace_singleton_iff.1 hvW)
    exact hr1 (congrArg Subtype.val
      (injective_isotropyRep I M hiso x (hrep1.trans (map_one _).symm)))
  omega

private lemma exists_mem_normalBall_notMem_fixedBy [ConnectedSpace M] [FaithfulSMul G M]
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {r : G} (hr1 : r ≠ 1) {x : M} (hx : x ∈ MulAction.fixedBy M r)
    {ε : ℝ} (hε : 0 < ε) (hU : TauCeti.Manifold.IsNormalDomain I M x (Metric.ball 0 ε)) :
    ∃ y ∈ TauCeti.Manifold.riemannianExp I M x '' Metric.ball 0 ε,
      y ∉ MulAction.fixedBy M r := by
  let W : Submodule ℝ (TangentSpace I x) := fixedTangentSubspace I ({r} : Set G) x
  have : FiniteDimensional ℝ (TangentSpace I x) := VectorBundle.finiteDimensional ℝ E _ x
  have hW_ne_top : W ≠ ⊤ := fun htop ↦ by
    have hdim := codim_dichotomy_of_mem_fixedBy hiso hr1 hx
    rw [show fixedTangentSubspace I ({r} : Set G) x = ⊤ from htop, finrank_top,
      VectorBundle.finrank_eq ℝ E _ x] at hdim
    omega
  obtain ⟨v₀, hv₀W⟩ : ∃ v₀ : TangentSpace I x, v₀ ∉ W := by
    by_contra hall; push Not at hall; exact hW_ne_top (eq_top_iff.2 fun v _ ↦ hall v)
  have hv₀_norm : 0 < ‖v₀‖ := norm_pos_iff.2 fun h0 ↦ hv₀W (h0 ▸ W.zero_mem)
  let c : ℝ := ε / (2 * ‖v₀‖)
  have hc_pos : 0 < c := div_pos hε (mul_pos zero_lt_two hv₀_norm)
  have hv_ball : c • v₀ ∈ Metric.ball (0 : TangentSpace I x) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    calc ε / (2 * ‖v₀‖) * ‖v₀‖ = ε / 2 := by field_simp [hv₀_norm.ne']
      _ < ε := half_lt_self hε
  have hv_notW : c • v₀ ∉ W := fun hvW ↦ hv₀W (by
    rw [← inv_smul_smul₀ hc_pos.ne' v₀]; exact W.smul_mem c⁻¹ hvW)
  refine ⟨TauCeti.Manifold.riemannianExp I M x (c • v₀), ⟨c • v₀, hv_ball, rfl⟩,
    fun hfix ↦ hv_notW ?_⟩
  have hxS : x ∈ ⋂ g ∈ ({r} : Set G), MulAction.fixedBy M g := by simpa using hx
  have hS : ∀ g ∈ ({r} : Set G),
      ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y :=
    fun g hg ↦ mem_singleton_iff.1 hg ▸ hiso r
  exact (riemannianExp_inter_fixedBy hS hxS hU hv_ball).1 (by simpa using hfix)

/-- On a connected Riemannian manifold with a faithful isometric action, the complement
`(MulAction.fixedBy M r)ᶜ` of the fixed-point set of any non-identity element `r ≠ 1` is dense. -/
theorem dense_compl_fixedBy_of_ne_one [ConnectedSpace M] [FaithfulSMul G M]
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {r : G} (hr1 : r ≠ 1) :
    Dense ((MulAction.fixedBy M r)ᶜ : Set M) := by
  rw [dense_iff_inter_open]
  intro O hO_open ⟨p, hpO⟩
  by_cases hpF : p ∈ MulAction.fixedBy M r
  · obtain ⟨R, hR, hRnorm⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) p
    have hc := TauCeti.Manifold.continuousAt_riemannianExp
      (TauCeti.Manifold.zero_mem_expDomain (I := I) p)
    rw [ContinuousAt, TauCeti.Manifold.riemannianExp_zero] at hc
    obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 (hc (hO_open.mem_nhds hpO))
    have hε : 0 < min R r₀ := lt_min hR hr₀
    have hU := hRnorm.ball (Metric.ball_subset_ball (min_le_left R r₀)) hε
    obtain ⟨_, ⟨v, hv, rfl⟩, hyF⟩ := exists_mem_normalBall_notMem_fixedBy hiso hr1 hpF hε hU
    exact ⟨_, hball (Metric.ball_subset_ball (min_le_right R r₀) hv), hyF⟩
  · exact ⟨p, hpO, hpF⟩

/-- **Equivariance of the Riemannian logarithm on a normal ball.** At a fixed point `x` of an
isometry `g`, any normal ball `U_x = exp_x '' Metric.ball 0 ε` is `g`-invariant and
`riemannianLog` intertwines `g • ·` with `isotropyRep I M hiso x ⟨g, _⟩`. -/
theorem riemannianLog_smul_of_mem_normalBall
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {g : G} {x : M} (hx : x ∈ MulAction.fixedBy M g) {ε : ℝ}
    (hU : TauCeti.Manifold.IsNormalDomain I M x (Metric.ball 0 ε))
    {y : M} (hy : y ∈ TauCeti.Manifold.riemannianExp I M x '' Metric.ball 0 ε) :
    g • y ∈ TauCeti.Manifold.riemannianExp I M x '' Metric.ball 0 ε ∧
      TauCeti.Manifold.riemannianLog I M x (Metric.ball 0 ε) (g • y) =
        isotropyRep I M hiso x ⟨g, MulAction.mem_stabilizer_iff.2 hx⟩
          (TauCeti.Manifold.riemannianLog I M x (Metric.ball 0 ε) y) := by
  let v : TangentSpace I x := TauCeti.Manifold.riemannianLog I M x (Metric.ball 0 ε) y
  have hv_ball : v ∈ Metric.ball (0 : TangentSpace I x) ε := TauCeti.Manifold.riemannianLog_mem hy
  let g' : MulAction.stabilizer G x := ⟨g, MulAction.mem_stabilizer_iff.2 hx⟩
  have hw_ball : isotropyRep I M hiso x g' v ∈ Metric.ball (0 : TangentSpace I x) ε := by
    rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa only [Metric.mem_ball, dist_zero_right] using hv_ball
  obtain ⟨Φ, hΦ⟩ := hiso g
  have hΦx : Φ x = x := (hΦ x).trans hx
  have hw_eq_cast : isotropyRep I M hiso x g' v =
      tangentSpaceCast I (Φ x) x (mfderiv I I Φ x v) := by
    have h1 : (isotropyRep I M hiso x g' v : E) = (mfderiv I I Φ x v : E) := by
      rw [← show (fun z : M ↦ g • z) = Φ from funext fun z ↦ (hΦ z).symm]
      exact isotropyRep_apply I M hiso x g' v
    have h2 : (tangentSpaceCast I (Φ x) x (mfderiv I I Φ x v) : E) = (mfderiv I I Φ x v : E) := by
      revert h1; generalize Φ x = z at hΦx; subst hΦx; intro _; rfl
    exact h1.trans h2.symm
  have hexp_w : TauCeti.Manifold.riemannianExp I M x (isotropyRep I M hiso x g' v) = g • y := by
    rw [hw_eq_cast]
    have hcast : TauCeti.Manifold.riemannianExp I M x
        (tangentSpaceCast I (Φ x) x (mfderiv I I Φ x v)) =
        TauCeti.Manifold.riemannianExp I M (Φ x) (mfderiv I I Φ x v) := by
      generalize Φ x = z at hΦx; subst hΦx; rfl
    rw [hcast, Φ.riemannianExp_mfderiv x v, TauCeti.Manifold.riemannianExp_riemannianLog hy, hΦ y]
  exact ⟨⟨_, hw_ball, hexp_w⟩, by rw [← hexp_w, hU.riemannianLog_riemannianExp hw_ball]⟩

/-- **Punctured normal ball at a codimension-`≥ 2` fixed point.** If `x ∈ MulAction.fixedBy M r`
has `Module.finrank ℝ (fixedTangentSubspace I {r} x) + 2 ≤ Module.finrank ℝ E`, then for every
normal ball `U_x = exp_x '' Metric.ball 0 ε`, the punctured ball `U_x \ MulAction.fixedBy M r` is
open, `r`-invariant, and path-connected (hence nonempty and preconnected). -/
theorem isPathConnected_normalBall_sdiff_fixedBy_of_codim_ge_two
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {r : G} {x : M} (hx : x ∈ MulAction.fixedBy M r)
    (hcodim : Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) x) + 2 ≤ Module.finrank ℝ E)
    {ε : ℝ} (hε : 0 < ε) (hU : TauCeti.Manifold.IsNormalDomain I M x (Metric.ball 0 ε)) :
    let U_x := TauCeti.Manifold.riemannianExp I M x '' Metric.ball 0 ε
    IsOpen (U_x \ MulAction.fixedBy M r) ∧
      (∀ y ∈ U_x \ MulAction.fixedBy M r, r • y ∈ U_x \ MulAction.fixedBy M r) ∧
      IsPathConnected (U_x \ MulAction.fixedBy M r) := by
  intro U_x
  let W : Submodule ℝ (TangentSpace I x) := fixedTangentSubspace I ({r} : Set G) x
  have : FiniteDimensional ℝ (TangentSpace I x) := VectorBundle.finiteDimensional ℝ E _ x
  have hcodim_ts : Module.finrank ℝ W + 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
    rw [VectorBundle.finrank_eq ℝ E _ x]; exact hcodim
  have hopen : IsOpen (U_x \ MulAction.fixedBy M r) :=
    hU.isOpen_image.sdiff (isClosed_fixedBy_of_isometry hiso r)
  have hinv : ∀ y ∈ U_x \ MulAction.fixedBy M r, r • y ∈ U_x \ MulAction.fixedBy M r := by
    rintro y ⟨hyU, hyF⟩
    refine ⟨(riemannianLog_smul_of_mem_normalBall hiso hx hU hyU).1, fun hryF ↦ hyF ?_⟩
    have hfix : r • (r • y) = r • y := hryF
    have hcan2 : r • y = r⁻¹ • (r • (r • y)) := (inv_smul_smul r (r • y)).symm
    rw [hfix, inv_smul_smul] at hcan2
    exact MulAction.mem_fixedBy.2 hcan2
  have HPC_src : IsPathConnected (Metric.ball (0 : TangentSpace I x) ε \ (W : Set _)) := by
    have hS : ∀ L ∈ ({W} : Finset (Submodule ℝ (TangentSpace I x))),
        Module.finrank ℝ L + 2 ≤ Module.finrank ℝ (TangentSpace I x) :=
      fun L hL ↦ Finset.mem_singleton.1 hL ▸ hcodim_ts
    simpa using isPathConnected_sdiff_finset_codim_ge_two Metric.isOpen_ball
      (convex_ball (0 : TangentSpace I x) ε).isPreconnected (Metric.nonempty_ball.2 hε) {W} hS
  have himg_eq : U_x \ MulAction.fixedBy M r =
      TauCeti.Manifold.riemannianExp I M x ''
        (Metric.ball (0 : TangentSpace I x) ε \ (W : Set _)) := by
    have hxS : x ∈ ⋂ g ∈ ({r} : Set G), MulAction.fixedBy M g := by simpa using hx
    have hS : ∀ g ∈ ({r} : Set G),
        ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y :=
      fun g hg ↦ mem_singleton_iff.1 hg ▸ hiso r
    ext y; simp only [U_x, mem_sdiff, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨v, hvB, rfl⟩, hyF⟩
      exact ⟨v, ⟨hvB, fun hvW ↦ hyF (by
        simpa using (riemannianExp_inter_fixedBy hS hxS hU hvB).2 hvW)⟩, rfl⟩
    · rintro ⟨v, ⟨hvB, hvW⟩, rfl⟩
      exact ⟨⟨v, hvB, rfl⟩, fun hyF ↦ hvW
        ((riemannianExp_inter_fixedBy hS hxS hU hvB).1 (by simpa using hyF))⟩
  refine ⟨hopen, hinv, himg_eq ▸ HPC_src.image' ?_⟩
  exact (TauCeti.Manifold.continuousOn_riemannianExp x).mono
    (sdiff_subset.trans hU.subset_expDomain)

private lemma isPathConnected_and_mem_closure_expHalfBall
    {x : M} {ε : ℝ} (hε : 0 < ε) (hU : TauCeti.Manifold.IsNormalDomain I M x (Metric.ball 0 ε))
    {u : TangentSpace I x} (hu_norm : ‖u‖ = 1) :
    let U_x := TauCeti.Manifold.riemannianExp I M x '' Metric.ball 0 ε
    let H_u := {y ∈ U_x |
      0 < inner ℝ u (TauCeti.Manifold.riemannianLog I M x (Metric.ball 0 ε) y)}
    IsPathConnected H_u ∧ x ∈ closure H_u := by
  intro U_x H_u
  let B_u : Set (TangentSpace I x) :=
    {v ∈ Metric.ball (0 : TangentSpace I x) ε | 0 < inner ℝ u v}
  have hHu_eq : H_u = TauCeti.Manifold.riemannianExp I M x '' B_u := by
    ext y; simp only [H_u, U_x, B_u, mem_sep_iff, mem_image]
    constructor
    · rintro ⟨⟨v, hvB, rfl⟩, hpos⟩
      exact ⟨v, ⟨hvB, by rwa [hU.riemannianLog_riemannianExp hvB] at hpos⟩, rfl⟩
    · rintro ⟨v, ⟨hvB, hpos⟩, rfl⟩
      exact ⟨⟨v, hvB, rfl⟩, by rwa [hU.riemannianLog_riemannianExp hvB]⟩
  have hinner_one : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hBu_ne : B_u.Nonempty := ⟨(ε / 2) • u,
    by rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
         abs_of_pos (half_pos hε), hu_norm, mul_one]; exact half_lt_self hε,
    by rw [inner_smul_right, hinner_one, mul_one]; exact half_pos hε⟩
  have hBu_conv : Convex ℝ B_u :=
    (convex_ball (0 : TangentSpace I x) ε).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage (innerSL ℝ u).toLinearMap)
  refine ⟨hHu_eq ▸ (hBu_conv.isPathConnected hBu_ne).image'
    ((TauCeti.Manifold.continuousOn_riemannianExp x).mono
      ((sep_subset _ _).trans hU.subset_expDomain)), mem_closure_iff_nhds.2 fun O hO ↦ ?_⟩
  have hexp_cont0 :=
    TauCeti.Manifold.continuousAt_riemannianExp (TauCeti.Manifold.zero_mem_expDomain (I := I) x)
  rw [ContinuousAt, TauCeti.Manifold.riemannianExp_zero] at hexp_cont0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hexp_cont0 hO)
  let t : ℝ := min (ε / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos hδ)
  have ht_δ : t • u ∈ Metric.ball (0 : TangentSpace I x) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      hu_norm, mul_one]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  refine ⟨TauCeti.Manifold.riemannianExp I M x (t • u), hball ht_δ,
    hHu_eq.symm.subset ⟨t • u, ⟨?_, ?_⟩, rfl⟩⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      hu_norm, mul_one]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · rw [inner_smul_right, hinner_one, mul_one]; exact ht_pos

/-- **Half-ball decomposition at a codimension-`1` fixed point.** At a fixed point `x` of `r` whose
fixed tangent subspace `W = fixedTangentSubspace I {r} x` has codimension `1` on a connected
Riemannian manifold with a faithful isometric action, every normal ball
`U_x = exp_x '' Metric.ball 0 ε` admits a unit normal `n_x ∈ Wᗮ` such that
`f_x y := inner ℝ n_x (riemannianLog I M x (Metric.ball 0 ε) y)` is smooth on `U_x`, cuts out
`MulAction.fixedBy M r` inside `U_x`, satisfies `f_x (r • y) = - f_x y` on `U_x`, and splits
`U_x \ MulAction.fixedBy M r` into two open, path-connected, disjoint half-balls `U_x⁺` and `U_x⁻`
swapped by `r` whose closures both contain `x`. -/
theorem exists_normalBall_halfSpaces_of_codim_one [ConnectedSpace M] [FaithfulSMul G M]
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {r : G} {x : M} (hx : x ∈ MulAction.fixedBy M r)
    (hcodim : Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) x) + 1 = Module.finrank ℝ E)
    {ε : ℝ} (hε : 0 < ε) (hU : TauCeti.Manifold.IsNormalDomain I M x (Metric.ball 0 ε)) :
    let U_x := TauCeti.Manifold.riemannianExp I M x '' Metric.ball 0 ε
    ∃ n_x : TangentSpace I x,
      n_x ∈ (fixedTangentSubspace I ({r} : Set G) x)ᗮ ∧
      ‖n_x‖ = 1 ∧
      let f_x : M → ℝ := fun y ↦
        inner ℝ n_x (TauCeti.Manifold.riemannianLog I M x (Metric.ball 0 ε) y)
      let U_pos : Set M := {y ∈ U_x | 0 < f_x y}
      let U_neg : Set M := {y ∈ U_x | f_x y < 0}
      ContMDiffOn I 𝓘(ℝ) ∞ f_x U_x ∧
      (∀ y ∈ U_x, y ∈ MulAction.fixedBy M r ↔ f_x y = 0) ∧
      (∀ y ∈ U_x, r • y ∈ U_x ∧ f_x (r • y) = - f_x y) ∧
      IsOpen U_pos ∧ IsOpen U_neg ∧
      IsPathConnected U_pos ∧ IsPathConnected U_neg ∧
      Disjoint U_pos U_neg ∧
      U_x \ MulAction.fixedBy M r = U_pos ∪ U_neg ∧
      (fun y ↦ r • y) '' U_pos = U_neg ∧
      (fun y ↦ r • y) '' U_neg = U_pos ∧
      x ∈ closure U_pos ∧ x ∈ closure U_neg := by
  intro U_x
  let W : Submodule ℝ (TangentSpace I x) := fixedTangentSubspace I ({r} : Set G) x
  have : FiniteDimensional ℝ (TangentSpace I x) := VectorBundle.finiteDimensional ℝ E _ x
  have hcodim_ts : Module.finrank ℝ W + 1 = Module.finrank ℝ (TangentSpace I x) := by
    rw [VectorBundle.finrank_eq ℝ E _ x]; exact hcodim
  have horth_dim : Module.finrank ℝ Wᗮ = 1 := Submodule.finrank_add_finrank_orthogonal' hcodim_ts
  have : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ Wᗮ)
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : Wᗮ)
  let n_x : TangentSpace I x := ‖(u₀ : TangentSpace I x)‖⁻¹ • (u₀ : TangentSpace I x)
  have hn_orth : n_x ∈ Wᗮ := Wᗮ.smul_mem _ u₀.property
  have hn_norm : ‖n_x‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (Subtype.coe_ne_coe.mpr hu₀))]
  have hn_ne : n_x ≠ 0 := fun h0 ↦ by simp [h0] at hn_norm
  have hspan_orth : (ℝ ∙ n_x) = Wᗮ :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hn_orth)
      (by rw [finrank_span_singleton hn_ne, horth_dim])
  obtain ⟨_, hrr, hrep_refl, _⟩ := codim_one_fixedBy_singleton_zmod2 I M hiso hx hcodim
  let f_x : M → ℝ := fun y ↦
    inner ℝ n_x (TauCeti.Manifold.riemannianLog I M x (Metric.ball 0 ε) y)
  have hf_smooth : ContMDiffOn I 𝓘(ℝ) ∞ f_x U_x :=
    (innerSL ℝ n_x).contDiff.contMDiff.comp_contMDiffOn hU.contMDiffOn_riemannianLog
  have hf_zero_iff : ∀ y ∈ U_x, y ∈ MulAction.fixedBy M r ↔ f_x y = 0 := by
    intro y hy
    have hv_ball := TauCeti.Manifold.riemannianLog_mem hy
    have hexp := TauCeti.Manifold.riemannianExp_riemannianLog hy
    have hxS : x ∈ ⋂ g ∈ ({r} : Set G), MulAction.fixedBy M g := by simpa using hx
    have hS : ∀ g ∈ ({r} : Set G),
        ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ z : M, Φ z = g • z :=
      fun g hg ↦ mem_singleton_iff.1 hg ▸ hiso r
    have hmem := riemannianExp_inter_fixedBy hS hxS hU hv_ball
    rw [Set.biInter_singleton, hexp] at hmem
    change y ∈ MulAction.fixedBy M r ↔
      TauCeti.Manifold.riemannianLog I M x (Metric.ball 0 ε) y ∈ W at hmem
    rw [hmem, ← W.orthogonal_orthogonal, ← hspan_orth,
      Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
  have hf_smul : ∀ y ∈ U_x, r • y ∈ U_x ∧ f_x (r • y) = - f_x y := by
    intro y hy
    obtain ⟨hryU, hlog⟩ := riemannianLog_smul_of_mem_normalBall hiso hx hU hy
    refine ⟨hryU, ?_⟩
    change inner ℝ n_x (TauCeti.Manifold.riemannianLog I M x (Metric.ball 0 ε) (r • y)) = _
    rw [hlog, hrep_refl]
    let v := TauCeti.Manifold.riemannianLog I M x (Metric.ball 0 ε) y
    have hself : W.reflection (W.reflection n_x) = n_x :=
      DFunLike.congr_fun W.reflection_mul_reflection n_x
    calc inner ℝ n_x (W.reflection v)
        = inner ℝ (W.reflection (W.reflection n_x)) (W.reflection v) := by rw [hself]
      _ = inner ℝ (W.reflection n_x) v := LinearIsometryEquiv.inner_map_map W.reflection _ _
      _ = inner ℝ (-n_x) v := by
          rw [Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hn_orth]
      _ = - f_x y := inner_neg_left n_x v
  let U_pos : Set M := {y ∈ U_x | 0 < f_x y}
  let U_neg : Set M := {y ∈ U_x | f_x y < 0}
  obtain ⟨hU_pos_pc, hx_cl_pos⟩ := isPathConnected_and_mem_closure_expHalfBall hε hU hn_norm
  obtain ⟨hneg_pc_raw, hx_cl_neg_raw⟩ :=
    isPathConnected_and_mem_closure_expHalfBall hε hU (u := -n_x) (by rw [norm_neg, hn_norm])
  have hneg_set_eq : {y ∈ U_x |
      0 < inner ℝ (-n_x) (TauCeti.Manifold.riemannianLog I M x (Metric.ball 0 ε) y)} = U_neg := by
    ext y; simp only [U_neg, f_x, inner_neg_left, Left.neg_pos_iff]
  have hsdiff_eq : U_x \ MulAction.fixedBy M r = U_pos ∪ U_neg := by
    ext y; simp only [mem_sdiff, U_pos, U_neg, mem_union, mem_sep_iff]
    refine ⟨fun ⟨hyU, hyF⟩ ↦ ?_, ?_⟩
    · rcases lt_or_gt_of_ne (fun h0 ↦ hyF ((hf_zero_iff y hyU).2 h0)) with hlt | hgt
      · exact Or.inr ⟨hyU, hlt⟩
      · exact Or.inl ⟨hyU, hgt⟩
    · rintro (⟨hyU, hgt⟩ | ⟨hyU, hlt⟩)
      · exact ⟨hyU, fun hyF ↦ hgt.ne' ((hf_zero_iff y hyU).1 hyF)⟩
      · exact ⟨hyU, fun hyF ↦ hlt.ne ((hf_zero_iff y hyU).1 hyF)⟩
  have himg_pos : (fun y ↦ r • y) '' U_pos = U_neg := by
    ext y; simp only [mem_image, U_pos, U_neg, mem_sep_iff]
    refine ⟨?_, fun ⟨hyU, hyneg⟩ ↦ ?_⟩
    · rintro ⟨z, ⟨hzU, hzpos⟩, rfl⟩
      obtain ⟨hrzU, hrz_eq⟩ := hf_smul z hzU; exact ⟨hrzU, by linarith⟩
    · obtain ⟨hryU, hry_eq⟩ := hf_smul y hyU
      exact ⟨r • y, ⟨hryU, by linarith⟩, by rw [← mul_smul, hrr, one_smul]⟩
  have himg_neg : (fun y ↦ r • y) '' U_neg = U_pos := by
    rw [← himg_pos, image_image]
    ext y; simp only [mem_image]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ by rw [← mul_smul, hrr, one_smul] at hzy; exact hzy ▸ hz,
      fun hy ↦ ⟨y, hy, by rw [← mul_smul, hrr, one_smul]⟩⟩
  have hU_neg_pc : IsPathConnected U_neg := by rwa [← hneg_set_eq]
  have hx_cl_neg : x ∈ closure U_neg := by rwa [← hneg_set_eq]
  exact ⟨n_x, hn_orth, hn_norm, hf_smooth, hf_zero_iff, hf_smul,
    hf_smooth.continuousOn.isOpen_inter_preimage hU.isOpen_image isOpen_Ioi,
    hf_smooth.continuousOn.isOpen_inter_preimage hU.isOpen_image isOpen_Iio,
    hU_pos_pc, hU_neg_pc, disjoint_left.2 fun _ hy1 hy2 ↦ lt_asymm hy1.2 hy2.2,
    hsdiff_eq, himg_pos, himg_neg, hx_cl_pos, hx_cl_neg⟩

end LocalNormalBall

/-! ### 3. Global structure of dissecting reflections (Neeb–Ólafsson) -/

section DissectingDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [ConnectedSpace M]
  {G : Type*} [Group G] [MulAction G M] [FaithfulSMul G M]

private lemma eq_empty_or_eq_empty_of_invariant_open_partition
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {r : G} (hr1 : r ≠ 1) (hrr : r * r = 1)
    {B₁ B₂ : Set M} (hB₁_open : IsOpen B₁) (hB₂_open : IsOpen B₂)
    (hdisj : Disjoint B₁ B₂) (hunion : B₁ ∪ B₂ = (MulAction.fixedBy M r)ᶜ)
    (hB₁_inv : ∀ y ∈ B₁, r • y ∈ B₁) :
    B₁ = ∅ ∨ B₂ = ∅ := by
  have hnotF₁ : ∀ w ∈ B₁, w ∉ MulAction.fixedBy M r := fun _ hw ↦ hunion.subset (Or.inl hw)
  have hnotF₂ : ∀ w ∈ B₂, w ∉ MulAction.fixedBy M r := fun _ hw ↦ hunion.subset (Or.inr hw)
  have hU_inv : ∀ y ∈ (MulAction.fixedBy M r)ᶜ, r • y ∈ (MulAction.fixedBy M r)ᶜ :=
    fun y hy hry ↦ hy (MulAction.mem_fixedBy.2 (hry.symm.trans (by rw [← mul_smul, hrr, one_smul])))
  have hB₂_inv : ∀ y ∈ B₂, r • y ∈ B₂ := fun y hy ↦
    (hunion.symm ▸ hU_inv y (hunion ▸ Or.inr hy)).resolve_left fun hryB₁ ↦
      hdisj.notMem_of_mem_left (by
        have := hB₁_inv (r • y) hryB₁; rwa [← mul_smul, hrr, one_smul] at this) hy
  have hcl_disj : Disjoint (closure B₁) (closure B₂) := by
    refine disjoint_left.2 fun z hz₁ hz₂ ↦ ?_
    by_cases hzF : z ∈ MulAction.fixedBy M r
    · obtain ⟨ε, hε, hUz⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) z
      let U_z := TauCeti.Manifold.riemannianExp I M z '' Metric.ball 0 ε
      rcases codim_dichotomy_of_mem_fixedBy hiso hr1 hzF with hcodim1 | hcodim2
      · obtain ⟨n_z, _, _, _, _, _, _, _, hpos_pc, _, _, hsdiff, himg_pos, _, _, _⟩ :=
          exists_normalBall_halfSpaces_of_codim_one hiso hzF hcodim1 hε hUz
        let f_z : M → ℝ := fun y ↦
          inner ℝ n_z (TauCeti.Manifold.riemannianLog I M z (Metric.ball 0 ε) y)
        let P_pos : Set M := {y ∈ U_z | 0 < f_z y}
        let P_neg : Set M := {y ∈ U_z | f_z y < 0}
        have hpos_sub : P_pos ⊆ B₁ ∪ B₂ := fun _ hy ↦
          hunion.symm.subset (hsdiff.symm.subset (Or.inl hy)).2
        rcases subset_or_subset_of_isPreconnected hpos_pc.isConnected.isPreconnected
            hpos_pc.nonempty hB₁_open hB₂_open hdisj hpos_sub with hsub₁ | hsub₂
        · have hneg_sub₁ : P_neg ⊆ B₁ := by
            rw [show P_neg = (fun y ↦ r • y) '' P_pos from himg_pos.symm]
            rintro _ ⟨u, hu, rfl⟩; exact hB₁_inv u (hsub₁ hu)
          have hsdiff_sub₁ : U_z \ MulAction.fixedBy M r ⊆ B₁ :=
            hsdiff ▸ union_subset hsub₁ hneg_sub₁
          obtain ⟨w, hwUz, hwB₂⟩ := mem_closure_iff.1 hz₂ U_z hUz.isOpen_image hUz.self_mem_image
          exact hdisj.notMem_of_mem_left (hsdiff_sub₁ ⟨hwUz, hnotF₂ w hwB₂⟩) hwB₂
        · have hneg_sub₂ : P_neg ⊆ B₂ := by
            rw [show P_neg = (fun y ↦ r • y) '' P_pos from himg_pos.symm]
            rintro _ ⟨u, hu, rfl⟩; exact hB₂_inv u (hsub₂ hu)
          have hsdiff_sub₂ : U_z \ MulAction.fixedBy M r ⊆ B₂ :=
            hsdiff ▸ union_subset hsub₂ hneg_sub₂
          obtain ⟨w, hwUz, hwB₁⟩ := mem_closure_iff.1 hz₁ U_z hUz.isOpen_image hUz.self_mem_image
          exact hdisj.notMem_of_mem_left hwB₁ (hsdiff_sub₂ ⟨hwUz, hnotF₁ w hwB₁⟩)
      · obtain ⟨_, _, hpc⟩ :=
          isPathConnected_normalBall_sdiff_fixedBy_of_codim_ge_two hiso hzF hcodim2 hε hUz
        have hsdiff_sub : U_z \ MulAction.fixedBy M r ⊆ B₁ ∪ B₂ := by
          rw [hunion]; exact fun _ hy ↦ hy.2
        rcases subset_or_subset_of_isPreconnected hpc.isConnected.isPreconnected hpc.nonempty
            hB₁_open hB₂_open hdisj hsdiff_sub with hsub₁ | hsub₂
        · obtain ⟨w, hwUz, hwB₂⟩ := mem_closure_iff.1 hz₂ U_z hUz.isOpen_image hUz.self_mem_image
          exact hdisj.notMem_of_mem_left (hsub₁ ⟨hwUz, hnotF₂ w hwB₂⟩) hwB₂
        · obtain ⟨w, hwUz, hwB₁⟩ := mem_closure_iff.1 hz₁ U_z hUz.isOpen_image hUz.self_mem_image
          exact hdisj.notMem_of_mem_left hwB₁ (hsub₂ ⟨hwUz, hnotF₁ w hwB₁⟩)
    · rcases (hunion.symm ▸ hzF : z ∈ B₁ ∪ B₂) with hzB₁ | hzB₂
      · obtain ⟨w, hwB₁, hwB₂⟩ := mem_closure_iff.1 hz₂ B₁ hB₁_open hzB₁
        exact hdisj.notMem_of_mem_left hwB₁ hwB₂
      · obtain ⟨w, hwB₂, hwB₁⟩ := mem_closure_iff.1 hz₁ B₂ hB₂_open hzB₂
        exact hdisj.notMem_of_mem_left hwB₁ hwB₂
  have hcl_union : closure B₁ ∪ closure B₂ = univ := by
    rw [← closure_union, hunion, (dense_compl_fixedBy_of_ne_one hiso hr1).closure_eq]
  have hcl₁_compl : (closure B₁)ᶜ = closure B₂ := Set.ext fun z ↦
    ⟨fun hz₁ ↦ (hcl_union ▸ mem_univ z).resolve_left hz₁,
      fun hz₂ hz₁ ↦ hcl_disj.notMem_of_mem_left hz₁ hz₂⟩
  rcases isClopen_iff.1 ⟨isClosed_closure,
      isClosed_compl_iff.1 (hcl₁_compl.symm ▸ isClosed_closure)⟩ with hempty | huniv
  · exact Or.inl (subset_empty_iff.1 (subset_closure.trans hempty.subset))
  · refine Or.inr (subset_empty_iff.1 (subset_closure.trans ?_))
    rw [← hcl₁_compl, huniv, compl_univ]

private def involutionHomeomorph
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {r : G} (hrr : r * r = 1) : M ≃ₜ M where
  toFun y := r • y
  invFun y := r • y
  left_inv y := by dsimp only; rw [← mul_smul, hrr, one_smul]
  right_inv y := by dsimp only; rw [← mul_smul, hrr, one_smul]
  continuous_toFun := (continuousConstSMul_of_isometry hiso).continuous_const_smul r
  continuous_invFun := (continuousConstSMul_of_isometry hiso).continuous_const_smul r

private lemma pure_codim_one_of_two_swapped_open_sets
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {r : G} (hr1 : r ≠ 1) {A A' : Set M} (hA_open : IsOpen A) (hA'_open : IsOpen A')
    (hdisj : Disjoint A A') (hunion : A ∪ A' = (MulAction.fixedBy M r)ᶜ)
    (himgA : (fun y ↦ r • y) '' A = A') (himgA' : (fun y ↦ r • y) '' A' = A)
    {x : M} (hxF : x ∈ MulAction.fixedBy M r) :
    Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) x) + 1 = Module.finrank ℝ E := by
  rcases codim_dichotomy_of_mem_fixedBy hiso hr1 hxF with h1 | h2
  · exact h1
  · exfalso
    obtain ⟨ε, hε, hUx⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) x
    obtain ⟨_, hinv_Ux, hpc_Ux⟩ :=
      isPathConnected_normalBall_sdiff_fixedBy_of_codim_ge_two hiso hxF h2 hε hUx
    have hsub : (TauCeti.Manifold.riemannianExp I M x '' Metric.ball 0 ε) \
        MulAction.fixedBy M r ⊆ A ∪ A' := hunion.symm ▸ fun _ hy ↦ hy.2
    obtain ⟨p, hp⟩ := hpc_Ux.nonempty
    have hrp := hinv_Ux p hp
    rcases subset_or_subset_of_isPreconnected hpc_Ux.isConnected.isPreconnected hpc_Ux.nonempty
        hA_open hA'_open hdisj hsub with hsubA | hsubA'
    · exact hdisj.notMem_of_mem_left (hsubA hrp) (himgA ▸ ⟨p, hsubA hp, rfl⟩)
    · exact hdisj.notMem_of_mem_left (himgA' ▸ ⟨p, hsubA' hp, rfl⟩) (hsubA' hrp)

private lemma isOpen_sdiff_of_union_components {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {U S : Set X} (hU : IsOpen U)
    (hS : ∀ z ∈ U \ S, Disjoint (connectedComponentIn U z) S) :
    IsOpen (U \ S) := by
  have heq : U \ S = ⋃ z ∈ U \ S, connectedComponentIn U z :=
    Subset.antisymm (fun z hz ↦ mem_biUnion hz (mem_connectedComponentIn hz.1))
      (iUnion₂_subset fun z hz w hw ↦
        ⟨connectedComponentIn_subset U z hw, (hS z hz).notMem_of_mem_left hw⟩)
  exact heq ▸ isOpen_biUnion fun _ _ ↦ hU.connectedComponentIn

/-- **Two-component decomposition for dissecting reflections.** On a connected smooth Riemannian
manifold with a faithful isometric `G`-action, every dissecting reflection `r : G` partitions
`(MulAction.fixedBy M r)ᶜ` into two open, preconnected, nonempty, disjoint subsets `U⁺` and `U⁻`
swapped by `r`, each containing `MulAction.fixedBy M r` in its frontier, and every connected
component of `(MulAction.fixedBy M r)ᶜ` equals `U⁺` or `U⁻`. -/
theorem dissecting_two_components
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {r : G} (hr : IsDissectingReflection I G M r) :
    ∃ U_pos U_neg : Set M,
      IsOpen U_pos ∧ IsOpen U_neg ∧
      IsPreconnected U_pos ∧ IsPreconnected U_neg ∧
      U_pos.Nonempty ∧ U_neg.Nonempty ∧
      Disjoint U_pos U_neg ∧
      U_pos ∪ U_neg = (MulAction.fixedBy M r)ᶜ ∧
      (fun y ↦ r • y) '' U_pos = U_neg ∧
      (fun y ↦ r • y) '' U_neg = U_pos ∧
      MulAction.fixedBy M r ⊆ frontier U_pos ∧
      MulAction.fixedBy M r ⊆ frontier U_neg ∧
      (∀ y ∈ (MulAction.fixedBy M r)ᶜ,
        connectedComponentIn (MulAction.fixedBy M r)ᶜ y = U_pos ∨
          connectedComponentIn (MulAction.fixedBy M r)ᶜ y = U_neg) := by
  have _ : LocallyPathConnectedSpace M :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace I M
  obtain ⟨hr1, hrr, _⟩ := hr.isReflection.ne_one_and_mul_self hiso
  let F : Set M := MulAction.fixedBy M r
  let U : Set M := Fᶜ
  have hU_open : IsOpen U := (isClosed_fixedBy_of_isometry hiso r).isOpen_compl
  obtain ⟨y₀, hy₀U⟩ : U.Nonempty := (dense_compl_fixedBy_of_ne_one hiso hr1).nonempty
  let A : Set M := connectedComponentIn U y₀
  have hy₀A : y₀ ∈ A := mem_connectedComponentIn hy₀U
  have hA_sub : A ⊆ U := connectedComponentIn_subset U y₀
  have hA_open : IsOpen A := hU_open.connectedComponentIn
  have hA_conn : IsConnected A := isConnected_connectedComponentIn_iff.2 hy₀U
  have hUA_ne : (U \ A).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    have hAU : A = U := Subset.antisymm hA_sub h
    rw [hAU] at hA_conn
    exact hr.not_connectedSpace_compl_fixedBy (isConnected_iff_connectedSpace.1 hA_conn)
  have hUA_open : IsOpen (U \ A) := isOpen_sdiff_of_union_components hU_open fun z hz ↦
    disjoint_left.2 fun w hw hwA ↦ hz.2 <| by
      have hcc : connectedComponentIn U z = A :=
        (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwA).symm
      exact hcc ▸ mem_connectedComponentIn hz.1
  let e_r : M ≃ₜ M := involutionHomeomorph hiso hrr
  have he_r_coe : (e_r : M → M) = fun y ↦ r • y := rfl
  have he_r_U : e_r '' U = U := by
    ext z; simp only [he_r_coe, mem_image, U, mem_compl_iff, F, MulAction.mem_fixedBy]
    refine ⟨?_, fun hz ↦ ⟨r • z, fun hrz ↦ hz ?_, by rw [← mul_smul, hrr, one_smul]⟩⟩
    · rintro ⟨w, hw, rfl⟩ hrw; apply hw
      exact hrw.symm.trans (by rw [← mul_smul, hrr, one_smul])
    · exact hrz.symm.trans (by rw [← mul_smul, hrr, one_smul])
  let A' : Set M := (fun y ↦ r • y) '' A
  have hA'_cc : A' = connectedComponentIn U (r • y₀) := by
    change e_r '' connectedComponentIn U y₀ = connectedComponentIn U (e_r y₀)
    rw [e_r.image_connectedComponentIn hy₀U, he_r_U]
  have hry₀U : r • y₀ ∈ U := he_r_U ▸ ⟨y₀, hy₀U, rfl⟩
  have hA'_open : IsOpen A' := hA'_cc ▸ hU_open.connectedComponentIn
  have hA'_conn : IsConnected A' := hA'_cc ▸ isConnected_connectedComponentIn_iff.2 hry₀U
  have hA'_sub : A' ⊆ U := hA'_cc ▸ connectedComponentIn_subset U (r • y₀)
  have hdisj_AA' : Disjoint A A' := by
    refine disjoint_left.2 fun z hzA hzA' ↦ ?_
    have hzA'_cc : z ∈ connectedComponentIn U (r • y₀) := hA'_cc ▸ hzA'
    have hAA' : A = A' := by
      rw [hA'_cc]
      exact (connectedComponentIn_eq hzA).trans (connectedComponentIn_eq hzA'_cc).symm
    have hA_inv : ∀ y ∈ A, r • y ∈ A := fun y hy ↦ hAA'.symm ▸ ⟨y, hy, rfl⟩
    rcases eq_empty_or_eq_empty_of_invariant_open_partition hiso hr1 hrr hA_open hUA_open
        disjoint_sdiff_self_right (union_sdiff_cancel hA_sub) hA_inv with hA0 | hUA0
    · exact hA_conn.nonempty.ne_empty hA0
    · exact hUA_ne.ne_empty hUA0
  have hU_sdiff_open : IsOpen (U \ (A ∪ A')) :=
    isOpen_sdiff_of_union_components hU_open fun z hz ↦ disjoint_left.2 fun w hw hwAA' ↦ hz.2 <| by
      rcases hwAA' with hwA | hwA'
      · have hcc : connectedComponentIn U z = A :=
          (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwA).symm
        exact Or.inl (hcc ▸ mem_connectedComponentIn hz.1)
      · rw [hA'_cc] at hwA'
        have hcc : connectedComponentIn U z = A' := by
          rw [hA'_cc]; exact (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwA').symm
        exact Or.inr (hcc ▸ mem_connectedComponentIn hz.1)
  have hAA'_inv : ∀ y ∈ A ∪ A', r • y ∈ A ∪ A' := by
    rintro y (hyA | ⟨w, hwA, rfl⟩)
    · exact Or.inr ⟨y, hyA, rfl⟩
    · exact Or.inl (by rwa [← mul_smul, hrr, one_smul])
  have hU_eq : A ∪ A' = U := by
    rcases eq_empty_or_eq_empty_of_invariant_open_partition hiso hr1 hrr
        (hA_open.union hA'_open) hU_sdiff_open disjoint_sdiff_self_right
        (union_sdiff_cancel (union_subset hA_sub hA'_sub)) hAA'_inv with h0 | hsdiff0
    · exact ((Set.ne_empty_iff_nonempty.2 ⟨y₀, Or.inl hy₀A⟩) h0).elim
    · rw [sdiff_eq_empty] at hsdiff0
      exact Subset.antisymm (union_subset hA_sub hA'_sub) hsdiff0
  have himg_A' : (fun y ↦ r • y) '' A' = A := by
    ext z; simp only [A', mem_image]
    constructor
    · rintro ⟨_, ⟨w, hwA, rfl⟩, rfl⟩; rwa [← mul_smul, hrr, one_smul]
    · intro hzA; exact ⟨r • z, ⟨z, hzA, rfl⟩, by rw [← mul_smul, hrr, one_smul]⟩
  have hF_sub_frA : F ⊆ frontier A := by
    intro x hxF
    refine ⟨?_, fun hx_int ↦ hA_sub (interior_subset hx_int) hxF⟩
    have hcodim_x := pure_codim_one_of_two_swapped_open_sets hiso hr1 hA_open hA'_open
      hdisj_AA' hU_eq rfl himg_A' hxF
    obtain ⟨ε, hε, hUx⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) x
    obtain ⟨n_x, _, _, _, _, _, _, _, hpos_pc, _, _, hsdiff, himg_pos, _, hx_cl_pos, hx_cl_neg⟩ :=
      exists_normalBall_halfSpaces_of_codim_one hiso hxF hcodim_x hε hUx
    let f_x : M → ℝ := fun y ↦
      inner ℝ n_x (TauCeti.Manifold.riemannianLog I M x (Metric.ball 0 ε) y)
    let P_pos : Set M := {y ∈ TauCeti.Manifold.riemannianExp I M x '' Metric.ball 0 ε | 0 < f_x y}
    let P_neg : Set M := {y ∈ TauCeti.Manifold.riemannianExp I M x '' Metric.ball 0 ε | f_x y < 0}
    have hpos_sub : P_pos ⊆ A ∪ A' := fun _ hy ↦
      hU_eq.symm.subset (hsdiff.symm.subset (Or.inl hy)).2
    rcases subset_or_subset_of_isPreconnected hpos_pc.isConnected.isPreconnected hpos_pc.nonempty
        hA_open hA'_open hdisj_AA' hpos_sub with hsubA | hsubA'
    · exact closure_mono hsubA hx_cl_pos
    · have hneg_subA : P_neg ⊆ A := by
        rw [show P_neg = (fun y ↦ r • y) '' P_pos from himg_pos.symm, ← himg_A']
        exact image_mono hsubA'
      exact closure_mono hneg_subA hx_cl_neg
  have hF_sub_frA' : F ⊆ frontier A' := by
    intro x hxF
    refine ⟨?_, fun hx_int ↦ hA'_sub (interior_subset hx_int) hxF⟩
    have hrxF : r • x ∈ F := by rw [MulAction.mem_fixedBy.1 hxF]; exact hxF
    have hx_mem_img : x ∈ e_r '' closure A :=
      ⟨r • x, (hF_sub_frA hrxF).1, by change r • (r • x) = x; rw [← mul_smul, hrr, one_smul]⟩
    rwa [e_r.image_closure A] at hx_mem_img
  refine ⟨A, A', hA_open, hA'_open, hA_conn.isPreconnected, hA'_conn.isPreconnected,
    hA_conn.nonempty, hA'_conn.nonempty, hdisj_AA', hU_eq, rfl, himg_A',
    hF_sub_frA, hF_sub_frA', fun y hyU ↦ ?_⟩
  rcases hU_eq.symm.subset hyU with hyA | hyA'
  · exact Or.inl (connectedComponentIn_eq hyA).symm
  · rw [hA'_cc] at hyA' ⊢
    exact Or.inr (connectedComponentIn_eq hyA').symm

/-- For a dissecting reflection `r` on a connected smooth Riemannian manifold under a faithful
isometric action, the complement `(MulAction.fixedBy M r)ᶜ` has exactly `2` connected
components. -/
theorem dissecting_natCard_connectedComponents
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {r : G} (hr : IsDissectingReflection I G M r) :
    Nat.card (ConnectedComponents ((MulAction.fixedBy M r)ᶜ : Set M)) = 2 := by
  obtain ⟨U_pos, U_neg, hpos_open, hneg_open, hpos_pre, hneg_pre, hpos_ne, hneg_ne,
    hdisj, hunion, _, _, _, _, _⟩ := dissecting_two_components hiso hr
  let U : Set M := (MulAction.fixedBy M r)ᶜ
  have hU_open : IsOpen U := (isClosed_fixedBy_of_isometry hiso r).isOpen_compl
  let W : Bool → Set U := fun b ↦ Subtype.val ⁻¹' (if b then U_pos else U_neg)
  have hW_open : ∀ b : Bool, IsOpen (W b) := fun b ↦ by
    cases b <;> exact isOpen_induced (by simp [hpos_open, hneg_open])
  have hW_disj : Pairwise (Disjoint on W) := by
    intro b₁ b₂ hb
    cases b₁ <;> cases b₂
    · exact (hb rfl).elim
    · exact hdisj.symm.preimage Subtype.val
    · exact hdisj.preimage Subtype.val
    · exact (hb rfl).elim
  have hW_union : ⋃ b : Bool, W b = univ := by
    ext ⟨y, hyU⟩; simp only [W, mem_iUnion, mem_preimage, mem_univ, iff_true]
    rcases hunion.symm.subset hyU with hypos | hyneg
    · exact ⟨true, hypos⟩
    · exact ⟨false, hyneg⟩
  have hW_closed : ∀ b : Bool, IsClosed (W b) := fun b ↦ by
    have hcompl : (W b)ᶜ = W (!b) := Set.ext fun z ↦
      ⟨fun hzb ↦ by
        obtain ⟨b', hb'⟩ := mem_iUnion.1 (hW_union ▸ mem_univ z)
        have hne : b' ≠ b := fun heq ↦ hzb (heq ▸ hb')
        exact (by cases b <;> cases b' <;> simp_all : b' = !b) ▸ hb',
       fun hznb hzb ↦ (hW_disj (by cases b <;> decide : (!b) ≠ b)).notMem_of_mem_left hznb hzb⟩
    exact isOpen_compl_iff.1 (hcompl.symm ▸ hW_open (!b))
  have hpre_pullback : ∀ {S : Set M}, S ⊆ U → IsPreconnected S →
      IsPreconnected (Subtype.val ⁻¹' S : Set U) := by
    intro S hSU hS_pre O₁ O₂ hO₁ hO₂ hcov ⟨z₁, hz₁S, hz₁O₁⟩ ⟨z₂, hz₂S, hz₂O₂⟩
    have hcovM : S ⊆ (Subtype.val '' O₁) ∪ (Subtype.val '' O₂) := fun x hxS ↦ by
      rcases hcov (a := ⟨x, hSU hxS⟩) hxS with hx₁ | hx₂
      · exact Or.inl ⟨⟨x, hSU hxS⟩, hx₁, rfl⟩
      · exact Or.inr ⟨⟨x, hSU hxS⟩, hx₂, rfl⟩
    obtain ⟨_, hxS, ⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, heq⟩⟩ :=
      hS_pre _ _ (hU_open.isOpenMap_subtypeVal O₁ hO₁) (hU_open.isOpenMap_subtypeVal O₂ hO₂)
        hcovM ⟨z₁.val, hz₁S, z₁, hz₁O₁, rfl⟩ ⟨z₂.val, hz₂S, z₂, hz₂O₂, rfl⟩
    exact ⟨u₁, hxS, hu₁, Subtype.ext heq ▸ hu₂⟩
  have hsub_pos : U_pos ⊆ U := fun _ hz ↦ hunion.subset (Or.inl hz)
  have hsub_neg : U_neg ⊆ U := fun _ hz ↦ hunion.subset (Or.inr hz)
  have hW_conn : ∀ b : Bool, IsConnected (W b) := fun b ↦ by
    cases b
    · obtain ⟨y, hy⟩ := hneg_ne; exact ⟨⟨⟨y, hsub_neg hy⟩, hy⟩, hpre_pullback hsub_neg hneg_pre⟩
    · obtain ⟨y, hy⟩ := hpos_ne; exact ⟨⟨⟨y, hsub_pos hy⟩, hy⟩, hpre_pullback hsub_pos hpos_pre⟩
  simpa using TauCeti.natCard_connectedComponents_eq_of_iUnion_eq_univ
    hW_closed hW_disj hW_union hW_conn

/-- **Pure codimension-one submanifold theorem for dissecting reflections.** On a connected smooth
Riemannian manifold with a faithful isometric `G`-action, the fixed-point set
`MulAction.fixedBy M r` of any dissecting reflection `r` is closed, has codimension-one fixed
tangent subspace at every point, and is globally a smooth embedded submanifold of dimension
`Module.finrank ℝ E - 1`. -/
theorem dissecting_pure_codim_one
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {r : G} (hr : IsDissectingReflection I G M r) :
    IsClosed (MulAction.fixedBy M r) ∧
      (∀ x ∈ MulAction.fixedBy M r,
        Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) x) + 1 = Module.finrank ℝ E) ∧
      Manifold.IsEmbeddedSubmanifold I ∞ (Module.finrank ℝ E - 1) (MulAction.fixedBy M r) := by
  obtain ⟨hr1, _, _⟩ := hr.isReflection.ne_one_and_mul_self hiso
  obtain ⟨U_pos, U_neg, hpos_open, hneg_open, _, _, _, _, hdisj, hunion,
    himg_pos, himg_neg, _, _, _⟩ := dissecting_two_components hiso hr
  let F : Set M := MulAction.fixedBy M r
  have hpure : ∀ x ∈ F,
      Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) x) + 1 = Module.finrank ℝ E :=
    fun _ hxF ↦ pure_codim_one_of_two_swapped_open_sets hiso hr1 hpos_open hneg_open hdisj hunion
      himg_pos himg_neg hxF
  refine ⟨isClosed_fixedBy_of_isometry hiso r, hpure, ?_⟩
  rw [Manifold.isEmbeddedSubmanifold_def]
  refine ⟨Nat.sub_le _ _, fun y hyF ↦ ?_⟩
  have hyS : y ∈ ⋂ g ∈ ({r} : Set G), MulAction.fixedBy M g := by simpa using hyF
  have hS : ∀ g ∈ ({r} : Set G),
      ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ z : M, Φ z = g • z :=
    fun g hg ↦ mem_singleton_iff.1 hg ▸ hiso r
  have hdim_y : Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) y) =
      Module.finrank ℝ E - 1 := by have := hpure y hyF; omega
  have hemb_cc : Manifold.IsEmbeddedSubmanifold I ∞ (Module.finrank ℝ E - 1)
      (connectedComponentIn F y) := by
    have h := isEmbeddedSubmanifold_connectedComponentIn_fixedBy hS hyS
    rwa [Set.biInter_singleton, hdim_y] at h
  obtain ⟨ε, _, hUy⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) y
  let U_y : Set M := TauCeti.Manifold.riemannianExp I M y '' Metric.ball 0 ε
  have hlocal_eq : connectedComponentIn F y ∩ U_y = F ∩ U_y := by
    have h1 := connectedComponentIn_fixedBy_inter_normalBall hS hyS hUy
    have h2 := fixedBy_inter_normalBall hS hyS hUy
    rw [Set.biInter_singleton] at h1 h2; exact h1.trans h2.symm
  obtain ⟨e, hysrc, hslice, he, hesymm⟩ :=
    ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).1 hemb_cc).2 y (mem_connectedComponentIn hyF)
  let e' := e.restrOpen U_y hUy.isOpen_image
  refine ⟨e', ⟨hysrc, hUy.self_mem_image⟩, TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_,
    he.mono (by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_left),
    hesymm.mono fun w hw ↦ ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source] at hz
    have hz_iff : z ∈ F ↔ z ∈ connectedComponentIn F y := by
      simpa only [mem_inter_iff, hz.2, and_true] using (Set.ext_iff.1 hlocal_eq z).symm
    rw [hz_iff]; exact hslice.mem_iff hz.1
  · change w ∈ e'.toPartialEquiv.target at hw
    rw [OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target] at hw
    exact hw.1

end DissectingDecomposition

/-! ### 4. Reflections on simply connected Riemannian manifolds are dissecting -/

section SimplyConnectedDissecting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {G : Type*} [Group G] [MulAction G M]

private lemma isClosed_fixedBy_finrank_pred
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    (r : G) (P : ℕ → Prop) :
    IsClosed {x ∈ MulAction.fixedBy M r |
      P (Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) x))} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  simp only [mem_compl_iff, mem_sep_iff, not_and] at hp
  by_cases hpF : p ∈ MulAction.fixedBy M r
  · obtain ⟨ε, _, hUp⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) p
    refine Filter.mem_of_superset hUp.image_mem_nhds fun z hzU hzS ↦ (hp hpF) ?_
    have hpS : p ∈ ⋂ g ∈ ({r} : Set G), MulAction.fixedBy M g := by simpa using hpF
    have hS : ∀ g ∈ ({r} : Set G),
        ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y :=
      fun g hg ↦ mem_singleton_iff.1 hg ▸ hiso r
    have h1 := connectedComponentIn_fixedBy_inter_normalBall hS hpS hUp
    have h2 := fixedBy_inter_normalBall hS hpS hUp
    have hz_cc : z ∈ connectedComponentIn (⋂ g ∈ ({r} : Set G), MulAction.fixedBy M g) p := by
      have hz_inter : z ∈ (⋂ g ∈ ({r} : Set G), MulAction.fixedBy M g) ∩
          (TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 ε) :=
        ⟨by simpa using hzS.1, hzU⟩
      rw [h2, ← h1] at hz_inter; exact hz_inter.1
    rw [← finrank_fixedTangentSubspace_eq_of_mem_connectedComponentIn hS hz_cc]
    exact hzS.2
  · exact Filter.mem_of_superset
      ((isClosed_fixedBy_of_isometry hiso r).isOpen_compl.mem_nhds hpF)
      fun _ hzF hzS ↦ hzF hzS.1

private structure CodimOneHalfBallData (r : G) (H₁ : Set M) (x : M) where
  (W W_pos W_neg : Set M)
  (isOpen_W : IsOpen W) (mem_W : x ∈ W)
  (isOpen_pos : IsOpen W_pos) (isOpen_neg : IsOpen W_neg)
  (isPreconnected_pos : IsPreconnected W_pos) (nonempty_pos : W_pos.Nonempty)
  (disjoint_pos_neg : Disjoint W_pos W_neg) (sdiff_eq : W \ H₁ = W_pos ∪ W_neg)
  (sdiff_sub_compl_fixedBy : W \ H₁ ⊆ (MulAction.fixedBy M r)ᶜ)
  (image_pos : (fun y ↦ r • y) '' W_pos = W_neg) (image_neg : (fun y ↦ r • y) '' W_neg = W_pos)
  (mem_closure_pos : x ∈ closure W_pos) (mem_closure_neg : x ∈ closure W_neg)

private lemma exists_codimOneHalfBallData [ConnectedSpace M] [FaithfulSMul G M]
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {r : G} (hr1 : r ≠ 1)
    {x : M} (hx : x ∈ {z ∈ MulAction.fixedBy M r |
      Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) z) + 1 = Module.finrank ℝ E})
    {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ D : CodimOneHalfBallData r
      {z ∈ MulAction.fixedBy M r |
        Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) z) + 1 = Module.finrank ℝ E} x,
      D.W ⊆ N := by
  let H₁ : Set M := {z ∈ MulAction.fixedBy M r |
    Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) z) + 1 = Module.finrank ℝ E}
  let H₂ : Set M := {z ∈ MulAction.fixedBy M r |
    Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) z) + 2 ≤ Module.finrank ℝ E}
  have hH₂_closed : IsClosed H₂ := isClosed_fixedBy_finrank_pred hiso r (fun d ↦ d + 2 ≤ _)
  have hx_not_H₂ : x ∉ H₂ := fun ⟨_, h2⟩ ↦ by have h1 := hx.2; omega
  have hNH₂ : N ∩ H₂ᶜ ∈ 𝓝 x := Filter.inter_mem hN (hH₂_closed.isOpen_compl.mem_nhds hx_not_H₂)
  obtain ⟨R, hR, hRnorm⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) x
  have hc := TauCeti.Manifold.continuousAt_riemannianExp
    (TauCeti.Manifold.zero_mem_expDomain (I := I) x)
  rw [ContinuousAt, TauCeti.Manifold.riemannianExp_zero] at hc
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 (hc hNH₂)
  let ε : ℝ := min R r₀
  have hε : 0 < ε := lt_min hR hr₀
  have hU := hRnorm.ball (Metric.ball_subset_ball (min_le_left R r₀)) hε
  let W_x : Set M := TauCeti.Manifold.riemannianExp I M x '' Metric.ball 0 ε
  have hWx_sub : W_x ⊆ N ∩ H₂ᶜ := by
    rintro _ ⟨v, hv, rfl⟩; exact hball (Metric.ball_subset_ball (min_le_right R r₀) hv)
  have hsdiff_H₁_eq : W_x \ H₁ = W_x \ MulAction.fixedBy M r := by
    ext y; simp only [mem_sdiff, H₁, mem_sep_iff, not_and]
    refine ⟨fun ⟨hyW, hyH₁⟩ ↦ ⟨hyW, fun hyF ↦ ?_⟩, fun ⟨hyW, hyF⟩ ↦ ⟨hyW, fun hyF' _ ↦ hyF hyF'⟩⟩
    rcases codim_dichotomy_of_mem_fixedBy hiso hr1 hyF with h1 | h2
    · exact hyH₁ hyF h1
    · exact (hWx_sub hyW).2 ⟨hyF, h2⟩
  obtain ⟨_, _, _, _, _, _, hpos_open, hneg_open, hpos_pc, _, hdisj, hsdiff,
    himg_pos, himg_neg, hx_cl_pos, hx_cl_neg⟩ :=
    exists_normalBall_halfSpaces_of_codim_one hiso hx.1 hx.2 hε hU
  exact ⟨⟨W_x, _, _, hU.isOpen_image, hU.self_mem_image, hpos_open, hneg_open,
    hpos_pc.isConnected.isPreconnected, hpos_pc.nonempty, hdisj, hsdiff_H₁_eq.trans hsdiff,
    fun _ hy ↦ (hsdiff_H₁_eq.subset hy).2, himg_pos, himg_neg, hx_cl_pos, hx_cl_neg⟩,
    hWx_sub.trans inter_subset_left⟩

/-- **Reflections on simply connected Riemannian manifolds are dissecting.** Let `M` be a simply
connected, finite-dimensional, boundaryless, Hausdorff smooth Riemannian manifold and let `G` act
faithfully on `M` by smooth Riemannian isometries. Then every reflection `r : G` is a dissecting
reflection. -/
theorem isDissecting_of_simplyConnectedSpace [SimplyConnectedSpace M] [FaithfulSMul G M]
    (hiso : ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y)
    {r : G} (hr : IsReflection I G M r) :
    IsDissectingReflection I G M r := by
  classical
  have _ : LocallyPathConnectedSpace M :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace I M
  obtain ⟨hr1, _, x₀_val, hx₀_fix, hx₀_codim⟩ := hr.ne_one_and_mul_self hiso
  refine ⟨hr, fun hconn_compl ↦ ?_⟩
  let H₁ : Set M := {z ∈ MulAction.fixedBy M r |
    Module.finrank ℝ (fixedTangentSubspace I ({r} : Set G) z) + 1 = Module.finrank ℝ E}
  have hH₁_closed : IsClosed H₁ :=
    isClosed_fixedBy_finrank_pred hiso r (fun d ↦ d + 1 = Module.finrank ℝ E)
  have hcompl_sub_H₁c : (MulAction.fixedBy M r)ᶜ ⊆ H₁ᶜ := compl_subset_compl.2 (sep_subset _ _)
  have hH₁c_dense : Dense (H₁ᶜ : Set M) :=
    (dense_compl_fixedBy_of_ne_one hiso hr1).mono hcompl_sub_H₁c
  let x₀ : H₁ := ⟨x₀_val, hx₀_fix, hx₀_codim⟩
  let D : ∀ x : H₁, CodimOneHalfBallData r H₁ x.val := fun x ↦
    (exists_codimOneHalfBallData hiso hr1 x.property Filter.univ_mem).choose
  let U : Option H₁ → Set M
    | none => H₁ᶜ
    | some x => (D x).W
  have hU : ∀ i : Option H₁, IsOpen (U i)
    | none => hH₁_closed.isOpen_compl
    | some x => (D x).isOpen_W
  let indexAt : M → Option H₁ := fun b ↦ if hb : b ∈ H₁ then some ⟨b, hb⟩ else none
  have hindex : ∀ b : M, b ∈ U (indexAt b) := fun b ↦ by
    dsimp only [indexAt]; split_ifs with hb
    · exact (D ⟨b, hb⟩).mem_W
    · exact hb
  let σ : Option H₁ → M → ℤˣ
    | none, _ => 1
    | some x, z => if z ∈ (D x).W_pos then 1 else -1
  have hσ_local_off : ∀ (i : Option H₁) {z : M}, z ∈ U i → z ∉ H₁ →
      ∃ O : Set M, IsOpen O ∧ z ∈ O ∧ O ⊆ U i \ H₁ ∧ ∀ w ∈ O, σ i w = σ i z := by
    intro i z hzU hzH₁
    cases i with
    | none => exact ⟨H₁ᶜ, hH₁_closed.isOpen_compl, hzH₁, fun _ hw ↦ ⟨hw, hw⟩, fun _ _ ↦ rfl⟩
    | some x =>
      rcases (D x).sdiff_eq.subset ⟨hzU, hzH₁⟩ with hz_pos | hz_neg
      · exact ⟨(D x).W_pos, (D x).isOpen_pos, hz_pos,
          fun _ hw ↦ (D x).sdiff_eq.symm.subset (Or.inl hw), fun _ hw ↦ by simp [σ, hw, hz_pos]⟩
      · refine ⟨(D x).W_neg, (D x).isOpen_neg, hz_neg,
          fun _ hw ↦ (D x).sdiff_eq.symm.subset (Or.inr hw), fun _ hw ↦ ?_⟩
        simp [σ, (D x).disjoint_pos_neg.notMem_of_mem_right hw,
          (D x).disjoint_pos_neg.notMem_of_mem_right hz_neg]
  have hσ_smul : ∀ (x : H₁) {z : M}, z ∈ (D x).W \ H₁ →
      σ (some x) (r • z) = (-1 : ℤˣ) * σ (some x) z := by
    intro x z hz
    rcases (D x).sdiff_eq.subset hz with hz_pos | hz_neg
    · have hrz_neg : r • z ∈ (D x).W_neg := (D x).image_pos.subset ⟨z, hz_pos, rfl⟩
      simp [σ, hz_pos, (D x).disjoint_pos_neg.notMem_of_mem_right hrz_neg]
    · have hrz_pos : r • z ∈ (D x).W_pos := (D x).image_neg.subset ⟨z, hz_neg, rfl⟩
      simp [σ, hrz_pos, (D x).disjoint_pos_neg.notMem_of_mem_right hz_neg]
  have hexists_ratio : ∀ (i j : Option H₁) {b : M}, b ∈ U i ∩ U j →
      ∃ O : Set M, IsOpen O ∧ b ∈ O ∧ O ⊆ U i ∩ U j ∧
        ∃ u : ℤˣ, ∀ z ∈ O, z ∉ H₁ → σ j z * (σ i z)⁻¹ = u := by
    intro i j b ⟨hbi, hbj⟩
    by_cases hbH₁ : b ∈ H₁
    · cases i with
      | none => exact (hbi hbH₁).elim
      | some x =>
        cases j with
        | none => exact (hbj hbH₁).elim
        | some y =>
          obtain ⟨Db, hDb_sub⟩ := exists_codimOneHalfBallData hiso hr1 hbH₁
            (((D x).isOpen_W.inter (D y).isOpen_W).mem_nhds ⟨hbi, hbj⟩)
          have hconst_on_pos : ∀ q : H₁, Db.W ⊆ (D q).W →
              ∃ ε_q : ℤˣ, (∀ z ∈ Db.W_pos, σ (some q) z = ε_q) ∧
                (∀ z ∈ Db.W_neg, σ (some q) z = (-1 : ℤˣ) * ε_q) := by
            intro q hsub
            have hpos_sub : Db.W_pos ⊆ (D q).W_pos ∪ (D q).W_neg := fun z hz ↦ by
              have hz_s := Db.sdiff_eq.symm.subset (Or.inl hz)
              exact (D q).sdiff_eq.subset ⟨hsub hz_s.1, hz_s.2⟩
            rcases subset_or_subset_of_isPreconnected Db.isPreconnected_pos Db.nonempty_pos
                (D q).isOpen_pos (D q).isOpen_neg (D q).disjoint_pos_neg hpos_sub with
                hsub_pos | hsub_neg
            · refine ⟨1, fun z hz ↦ by simp [σ, hsub_pos hz], fun z hz ↦ ?_⟩
              obtain ⟨w, hw, rfl⟩ := Db.image_pos.symm.subset hz
              have hw_s := Db.sdiff_eq.symm.subset (Or.inl hw)
              rw [hσ_smul q ⟨hsub hw_s.1, hw_s.2⟩, show σ (some q) w = 1 by simp [σ, hsub_pos hw]]
            · refine ⟨-1, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
              · simp [σ, (D q).disjoint_pos_neg.notMem_of_mem_right (hsub_neg hz)]
              · obtain ⟨w, hw, rfl⟩ := Db.image_pos.symm.subset hz
                have hw_s := Db.sdiff_eq.symm.subset (Or.inl hw)
                rw [hσ_smul q ⟨hsub hw_s.1, hw_s.2⟩, show σ (some q) w = -1 by
                  simp [σ, (D q).disjoint_pos_neg.notMem_of_mem_right (hsub_neg hw)]]
          obtain ⟨ε_x, hx_pos, hx_neg⟩ := hconst_on_pos x (hDb_sub.trans inter_subset_left)
          obtain ⟨ε_y, hy_pos, hy_neg⟩ := hconst_on_pos y (hDb_sub.trans inter_subset_right)
          refine ⟨Db.W, Db.isOpen_W, Db.mem_W, hDb_sub, ε_y * ε_x⁻¹, fun z hzW hzH₁ ↦ ?_⟩
          rcases Db.sdiff_eq.subset ⟨hzW, hzH₁⟩ with hz_pos | hz_neg
          · rw [hy_pos z hz_pos, hx_pos z hz_pos]
          · rw [hy_neg z hz_neg, hx_neg z hz_neg, mul_inv, mul_comm (-1 : ℤˣ) ε_y,
              mul_assoc, mul_inv_cancel_left]
    · obtain ⟨O₁, hO₁_open, hbO₁, hO₁_sub, hO₁_eq⟩ := hσ_local_off i hbi hbH₁
      obtain ⟨O₂, hO₂_open, hbO₂, hO₂_sub, hO₂_eq⟩ := hσ_local_off j hbj hbH₁
      refine ⟨O₁ ∩ O₂, hO₁_open.inter hO₂_open, ⟨hbO₁, hbO₂⟩,
        fun z hz ↦ ⟨(hO₁_sub hz.1).1, (hO₂_sub hz.2).1⟩,
        σ j b * (σ i b)⁻¹, fun z hz _ ↦ ?_⟩
      rw [hO₂_eq z hz.2, hO₁_eq z hz.1]
  let c : Option H₁ → Option H₁ → M → ℤˣ := fun i j b ↦
    if hb : b ∈ U i ∩ U j then (hexists_ratio i j hb).choose_spec.2.2.2.choose else 1
  have hc_local : ∀ (i j : Option H₁) {b : M} (hb : b ∈ U i ∩ U j),
      ∃ O : Set M, IsOpen O ∧ b ∈ O ∧ O ⊆ U i ∩ U j ∧
        ∀ z ∈ O, z ∉ H₁ → σ j z * (σ i z)⁻¹ = c i j b := by
    intro i j b hb
    let hO := (hexists_ratio i j hb).choose_spec
    refine ⟨(hexists_ratio i j hb).choose, hO.1, hO.2.1, hO.2.2.1, ?_⟩
    have hcb : c i j b = hO.2.2.2.choose := by simp only [c, hb, ↓reduceDIte]
    rw [hcb]; exact hO.2.2.2.choose_spec
  have hc_eq_of_off : ∀ (i j : Option H₁) {b : M}, b ∈ U i ∩ U j → b ∉ H₁ →
      c i j b = σ j b * (σ i b)⁻¹ := by
    intro i j b hb hbH₁
    obtain ⟨O, _, hbO, _, hOeq⟩ := hc_local i j hb; exact (hOeq _ hbO hbH₁).symm
  have hc_locally_const : ∀ (i j : Option H₁) {b : M}, b ∈ U i ∩ U j →
      ∃ O : Set M, IsOpen O ∧ b ∈ O ∧ O ⊆ U i ∩ U j ∧ ∀ b' ∈ O, c i j b' = c i j b := by
    intro i j b hb
    obtain ⟨O, hO_open, hbO, hO_sub, hO_eq⟩ := hc_local i j hb
    refine ⟨O, hO_open, hbO, hO_sub, fun b' hb'O ↦ ?_⟩
    obtain ⟨O', hO'_open, hb'O', _, hO'_eq⟩ := hc_local i j (hO_sub hb'O)
    obtain ⟨z, ⟨hzO, hzO'⟩, hzH₁⟩ :=
      hH₁c_dense.inter_open_nonempty (O ∩ O') (hO_open.inter hO'_open) ⟨b', hb'O, hb'O'⟩
    exact (hO'_eq z hzO' hzH₁).symm.trans (hO_eq z hzO hzH₁)
  have hcontinuous : ∀ i j : Option H₁, ContinuousOn (c i j) (U i ∩ U j) := fun i j b hb ↦ by
    obtain ⟨O, hO_open, hbO, _, hO_const⟩ := hc_locally_const i j hb
    exact (continuousAt_const.congr (Filter.eventuallyEq_of_mem (hO_open.mem_nhds hbO)
      fun b' hb'O ↦ (hO_const b' hb'O).symm)).continuousWithinAt
  have hc : ∀ (i j k : Option H₁) (b : M),
      b ∈ U i ∩ U j ∩ U k → c j k b * c i j b = c i k b := by
    intro i j k b ⟨⟨hbi, hbj⟩, hbk⟩
    obtain ⟨O₁, hO₁_open, hbO₁, _, hO₁_eq⟩ := hc_local j k ⟨hbj, hbk⟩
    obtain ⟨O₂, hO₂_open, hbO₂, _, hO₂_eq⟩ := hc_local i j ⟨hbi, hbj⟩
    obtain ⟨O₃, hO₃_open, hbO₃, _, hO₃_eq⟩ := hc_local i k ⟨hbi, hbk⟩
    obtain ⟨z, ⟨⟨hz₁, hz₂⟩, hz₃⟩, hzH₁⟩ :=
      hH₁c_dense.inter_open_nonempty (O₁ ∩ O₂ ∩ O₃)
        ((hO₁_open.inter hO₂_open).inter hO₃_open) ⟨b, ⟨hbO₁, hbO₂⟩, hbO₃⟩
    rw [← hO₁_eq z hz₁ hzH₁, ← hO₂_eq z hz₂ hzH₁, ← hO₃_eq z hz₃ hzH₁]; group
  let Z := TauCeti.fiberBundleCoreOfGroupCocycle U c hc ℤˣ hU indexAt hindex hcontinuous
  have hcov : IsCoveringMap (π ℤˣ Z.Fiber) := FiberBundle.isCoveringMap
  obtain ⟨s, ⟨_, hs_proj⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id M) x₀.val ⟨x₀.val, (1 : ℤˣ)⟩ rfl
  have hs_fst : ∀ y : M, (s y).proj = y := fun y ↦ congrFun hs_proj y
  let τ : ↥(H₁ᶜ) → ℤˣ := fun y ↦ (Z.localTriv none (s y.val)).2
  have hτ_cont : Continuous τ :=
    continuous_snd.comp ((Z.localTriv none).continuousOn.comp_continuous
      (s.continuous.comp continuous_subtypeVal) fun y ↦ by
        rw [Z.mem_localTriv_source, TauCeti.fiberBundleCoreOfGroupCocycle_localTriv_baseSet,
          hs_fst y.val]; exact y.property)
  let v₀ : ℤˣ := (Z.localTriv (some x₀) (s x₀.val)).2
  have hsx₀_src : s x₀.val ∈ (Z.localTriv (some x₀)).source := by
    rw [Z.mem_localTriv_source, TauCeti.fiberBundleCoreOfGroupCocycle_localTriv_baseSet,
      hs_fst x₀.val]; exact (D x₀).mem_W
  have hg_contAt : ContinuousAt (fun y : M ↦ (Z.localTriv (some x₀) (s y)).2) x₀.val :=
    continuous_snd.continuousAt.comp
      (((Z.localTriv (some x₀)).continuousOn.continuousAt
        ((Z.localTriv (some x₀)).open_source.mem_nhds hsx₀_src)).comp s.continuous.continuousAt)
  have hB₀_nhds : ((D x₀).W ∩ {y : M | (Z.localTriv (some x₀) (s y)).2 = v₀}) ∈ 𝓝 x₀.val :=
    Filter.inter_mem ((D x₀).isOpen_W.mem_nhds (D x₀).mem_W)
      (hg_contAt ((isOpen_discrete ({v₀} : Set ℤˣ)).mem_nhds rfl))
  obtain ⟨y_pos, ⟨hy_pos_W, hy_pos_v₀⟩, hy_pos_mem⟩ :=
    mem_closure_iff_nhds.1 (D x₀).mem_closure_pos _ hB₀_nhds
  obtain ⟨y_neg, ⟨hy_neg_W, hy_neg_v₀⟩, hy_neg_mem⟩ :=
    mem_closure_iff_nhds.1 (D x₀).mem_closure_neg _ hB₀_nhds
  have hy_pos_sdiff : y_pos ∈ (D x₀).W \ H₁ := (D x₀).sdiff_eq.symm.subset (Or.inl hy_pos_mem)
  have hy_neg_sdiff : y_neg ∈ (D x₀).W \ H₁ := (D x₀).sdiff_eq.symm.subset (Or.inr hy_neg_mem)
  have hcoord_rel : ∀ {y : M} (hyW : y ∈ (D x₀).W) (hyH₁ : y ∉ H₁),
      τ ⟨y, hyH₁⟩ = c (some x₀) none y * (Z.localTriv (some x₀) (s y)).2 := by
    intro y hyW hyH₁
    have hbase₁ : (s y).proj ∈ (Z.localTriv (some x₀)).baseSet := by
      rw [TauCeti.fiberBundleCoreOfGroupCocycle_localTriv_baseSet, hs_fst y]; exact hyW
    have happ := (Z.localTriv (some x₀)).coordChange_apply_snd (Z.localTriv none) hbase₁
    change τ ⟨y, hyH₁⟩ = _
    dsimp only [τ]
    rw [← happ, show Z.proj (s y) = y from hs_fst y,
      TauCeti.fiberBundleCoreOfGroupCocycle_localTriv_coordChange U c hc ℤˣ hU indexAt hindex
        hcontinuous (some x₀) none ⟨hyW, hyH₁⟩, smul_eq_mul]
  have hτ_pos : τ ⟨y_pos, hy_pos_sdiff.2⟩ = v₀ := by
    rw [hcoord_rel hy_pos_W hy_pos_sdiff.2, hy_pos_v₀,
      hc_eq_of_off (some x₀) none ⟨hy_pos_W, hy_pos_sdiff.2⟩ hy_pos_sdiff.2]
    simp [σ, hy_pos_mem]
  have hτ_neg : τ ⟨y_neg, hy_neg_sdiff.2⟩ = (-1 : ℤˣ) * v₀ := by
    have hy_neg_not_pos : y_neg ∉ (D x₀).W_pos :=
      (D x₀).disjoint_pos_neg.notMem_of_mem_right hy_neg_mem
    rw [hcoord_rel hy_neg_W hy_neg_sdiff.2, hy_neg_v₀,
      hc_eq_of_off (some x₀) none ⟨hy_neg_W, hy_neg_sdiff.2⟩ hy_neg_sdiff.2]
    have hinv : (-1 : ℤˣ)⁻¹ = (-1 : ℤˣ) := by decide
    simp [σ, hy_neg_not_pos, hinv]
  let _ : ConnectedSpace ((MulAction.fixedBy M r)ᶜ : Set M) := hconn_compl
  let τ_compl : ↥((MulAction.fixedBy M r)ᶜ) → ℤˣ := τ ∘ Set.inclusion hcompl_sub_H₁c
  have hy_pos_compl : y_pos ∈ (MulAction.fixedBy M r)ᶜ :=
    (D x₀).sdiff_sub_compl_fixedBy hy_pos_sdiff
  have hy_neg_compl : y_neg ∈ (MulAction.fixedBy M r)ᶜ :=
    (D x₀).sdiff_sub_compl_fixedBy hy_neg_sdiff
  rcases isClopen_iff.1 ((isClopen_discrete {v₀}).preimage
      (hτ_cont.comp (continuous_inclusion hcompl_sub_H₁c))) with hempty | huniv
  · have hmem_pos : (⟨y_pos, hy_pos_compl⟩ : ↥((MulAction.fixedBy M r)ᶜ)) ∈
        τ_compl ⁻¹' ({v₀} : Set ℤˣ) := hτ_pos
    rw [hempty] at hmem_pos; exact hmem_pos
  · have hmem_neg : (⟨y_neg, hy_neg_compl⟩ : ↥((MulAction.fixedBy M r)ᶜ)) ∈
        τ_compl ⁻¹' ({v₀} : Set ℤˣ) := huniv.symm.subset (mem_univ _)
    have heq_v₀ : (-1 : ℤˣ) * v₀ = 1 * v₀ := by
      simpa only [one_mul, mem_preimage, mem_singleton_iff, τ_compl, Function.comp_apply,
        Set.inclusion, hτ_neg] using hmem_neg
    exact (by decide : (-1 : ℤˣ) ≠ 1) (mul_right_cancel heq_v₀)

end SimplyConnectedDissecting

/-! ### 5. Concrete Euclidean intended-domain witnesses -/

section Witness

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

@[instance_reducible]
private def linearInvolutionAction (L : Plane2 ≃ₗᵢ[ℝ] Plane2) (hL : ∀ v, L (L v) = v) :
    MulAction (Multiplicative (ZMod 2)) Plane2 where
  smul g v := if Multiplicative.toAdd g = 0 then v else L v
  one_smul v := by
    change (if Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 then v else L v) = v; simp
  mul_smul g₁ g₂ v := by
    change (if Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ = 0 then v else L v) =
      if Multiplicative.toAdd g₁ = 0 then (if Multiplicative.toAdd g₂ = 0 then v else L v)
      else L (if Multiplicative.toAdd g₂ = 0 then v else L v)
    have hab : ∀ a b : ZMod 2, (a + b = 0) ↔ a = b := by decide
    have hZ2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    by_cases ha : Multiplicative.toAdd g₁ = 0 <;> by_cases hb : Multiplicative.toAdd g₂ = 0
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb, hL v, (hab _ _).2 ((hZ2 _ ha).trans (hZ2 _ hb).symm)]

private lemma linearInvolutionAction_isometry (L : Plane2 ≃ₗᵢ[ℝ] Plane2) (hL : ∀ v, L (L v) = v)
    (g : Multiplicative (ZMod 2)) :
    ∃ Φ : TauCeti.RiemannianIsometry 𝓘(ℝ, Plane2) 𝓘(ℝ, Plane2) Plane2 Plane2,
      ∀ y : Plane2, Φ y = (linearInvolutionAction L hL).smul g y := by
  by_cases hg : Multiplicative.toAdd g = 0
  · refine ⟨(LinearIsometryEquiv.refl ℝ Plane2).toAffineIsometryEquiv.toRiemannianIsometry,
      fun y ↦ ?_⟩
    change (LinearIsometryEquiv.refl ℝ Plane2).toAffineIsometryEquiv.toRiemannianIsometry y =
      if Multiplicative.toAdd g = 0 then y else L y; simp [hg]
  · refine ⟨L.toAffineIsometryEquiv.toRiemannianIsometry, fun y ↦ ?_⟩
    change L.toAffineIsometryEquiv.toRiemannianIsometry y =
      if Multiplicative.toAdd g = 0 then y else L y; simp [hg]

private lemma linearInvolutionAction_mem_fixedTangent_zero (L : Plane2 ≃ₗᵢ[ℝ] Plane2)
    (hL : ∀ v, L (L v) = v) (v : TangentSpace 𝓘(ℝ, Plane2) (0 : Plane2)) :
    (let _ : MulAction (Multiplicative (ZMod 2)) Plane2 := linearInvolutionAction L hL
     v ∈ fixedTangentSubspace 𝓘(ℝ, Plane2)
       ({Multiplicative.ofAdd (1 : ZMod 2)} : Set _) (0 : Plane2)) ↔
      L (show Plane2 from v) = (show Plane2 from v) := by
  let _ : MulAction (Multiplicative (ZMod 2)) Plane2 := linearInvolutionAction L hL
  let r : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hr_ne : Multiplicative.toAdd r ≠ 0 := by decide
  have hr_smul : (fun y : Plane2 ↦ r • y) = L := funext fun y ↦ by
    change (if Multiplicative.toAdd r = 0 then y else L y) = L y; simp [hr_ne]
  rw [mem_fixedTangentSubspace_singleton_iff]
  have hmfd : mfderiv 𝓘(ℝ, Plane2) 𝓘(ℝ, Plane2) L (0 : Plane2) =
      (L.toContinuousLinearEquiv : Plane2 →L[ℝ] Plane2) :=
    L.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt.mfderiv
  have hderiv : (show Plane2 from
      mfderiv 𝓘(ℝ, Plane2) 𝓘(ℝ, Plane2) (fun y : Plane2 ↦ r • y) (0 : Plane2) v) =
      L (show Plane2 from v) :=
    (congrArg (fun f : Plane2 → Plane2 ↦
      (show Plane2 from mfderiv 𝓘(ℝ, Plane2) 𝓘(ℝ, Plane2) f (0 : Plane2) v)) hr_smul).trans
      (DFunLike.congr_fun hmfd (show Plane2 from v))
  exact Iff.of_eq (congrArg (· = (show Plane2 from v)) hderiv)

private def plane2Axis2 : Submodule ℝ Plane2 :=
  (ℝ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))ᗮ

/-- **Concrete Euclidean dissecting reflection witness.** Reflection across the second coordinate
axis `{x ∈ ℝ² | x₀ = 0}` in `EuclideanSpace ℝ (Fin 2)` satisfies `Riemannian.IsReflection`, is a
dissecting reflection by `Riemannian.isDissecting_of_simplyConnectedSpace`, partitions the
complement of the axis into two open connected half-planes swapped by `r`, and has a global
codimension-`1` embedded fixed-point submanifold. -/
theorem reflectAxis_dissecting_witness :
    ∃ inst : MulAction (Multiplicative (ZMod 2)) (EuclideanSpace ℝ (Fin 2)),
      let _ := inst
      let r : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
      IsReflection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Multiplicative (ZMod 2))
          (EuclideanSpace ℝ (Fin 2)) r ∧
        IsDissectingReflection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Multiplicative (ZMod 2))
          (EuclideanSpace ℝ (Fin 2)) r ∧
        Nat.card (ConnectedComponents
          ((MulAction.fixedBy (EuclideanSpace ℝ (Fin 2)) r)ᶜ :
            Set (EuclideanSpace ℝ (Fin 2)))) = 2 ∧
        Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1
          (MulAction.fixedBy (EuclideanSpace ℝ (Fin 2)) r) ∧
        ∃ U_pos U_neg : Set (EuclideanSpace ℝ (Fin 2)),
          IsOpen U_pos ∧ IsOpen U_neg ∧ U_pos.Nonempty ∧ U_neg.Nonempty ∧
            Disjoint U_pos U_neg ∧
            U_pos ∪ U_neg = (MulAction.fixedBy (EuclideanSpace ℝ (Fin 2)) r)ᶜ ∧
            (fun y ↦ r • y) '' U_pos = U_neg := by
  have _ : plane2Axis2.HasOrthogonalProjection := inferInstance
  let L : Plane2 ≃ₗᵢ[ℝ] Plane2 := plane2Axis2.reflection
  have hL : ∀ v, L (L v) = v := fun v ↦ DFunLike.congr_fun plane2Axis2.reflection_mul_reflection v
  refine ⟨linearInvolutionAction L hL, ?_⟩
  let _ : MulAction (Multiplicative (ZMod 2)) Plane2 := linearInvolutionAction L hL
  let r : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let e₀ : Plane2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_orth : e₀ ∈ plane2Axis2ᗮ := by
    rw [plane2Axis2, Submodule.orthogonal_orthogonal]; exact Submodule.mem_span_singleton_self e₀
  have _ : FaithfulSMul (Multiplicative (ZMod 2)) Plane2 := ⟨fun {g₁ g₂} h ↦ by
    have hrefl_e₀ : L e₀ = -e₀ :=
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg he₀_orth
    have hsmul : ∀ g : Multiplicative (ZMod 2), (g • e₀) 0 =
        if Multiplicative.toAdd g = 0 then 1 else -1 := fun g ↦ by
      change (if Multiplicative.toAdd g = 0 then e₀ else L e₀) 0 = _
      split_ifs <;> simp [e₀, hrefl_e₀]
    have h0 := congrArg (fun u : Plane2 ↦ u 0) (h e₀)
    rw [hsmul, hsmul] at h0
    have hZ2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    apply Multiplicative.toAdd.injective
    by_cases ha : Multiplicative.toAdd g₁ = 0 <;> by_cases hb : Multiplicative.toAdd g₂ = 0
    · exact ha.trans hb.symm
    · simp [ha, hb] at h0; norm_num at h0
    · simp [ha, hb] at h0; norm_num at h0
    · exact (hZ2 _ ha).trans (hZ2 _ hb).symm⟩
  have hr_ne : Multiplicative.toAdd r ≠ 0 := by decide
  have hx0 : (0 : Plane2) ∈ MulAction.fixedBy Plane2 r := by
    change (if Multiplicative.toAdd r = 0 then (0 : Plane2) else L 0) = 0; simp [hr_ne]
  have hmem_ax : ∀ w : Plane2, L w = w ↔ w ∈ plane2Axis2 :=
    fun w ↦ plane2Axis2.reflection_eq_self_iff w
  let lequiv : fixedTangentSubspace 𝓘(ℝ, Plane2) ({r} : Set (Multiplicative (ZMod 2))) (0 : Plane2)
      ≃ₗ[ℝ] plane2Axis2 :=
    { toFun := fun v ↦ ⟨show Plane2 from v.val,
        (hmem_ax _).1 ((linearInvolutionAction_mem_fixedTangent_zero L hL v.val).1 v.property)⟩
      invFun := fun w ↦ ⟨show TangentSpace 𝓘(ℝ, Plane2) 0 from w.val,
        (linearInvolutionAction_mem_fixedTangent_zero L hL _).2 ((hmem_ax _).2 w.property)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcodim : Module.finrank ℝ
      (fixedTangentSubspace 𝓘(ℝ, Plane2) ({r} : Set (Multiplicative (ZMod 2))) (0 : Plane2)) + 1 =
      Module.finrank ℝ Plane2 := by
    rw [lequiv.finrank_eq, plane2Axis2]
    have hsum := (ℝ ∙ e₀).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (by simp [e₀] : e₀ ≠ 0), add_comm] at hsum; exact hsum
  have hiso := linearInvolutionAction_isometry L hL
  have hrefl := isReflection_of_codim_one hiso hx0 hcodim
  have hdissect := isDissecting_of_simplyConnectedSpace hiso hrefl
  have hcard := dissecting_natCard_connectedComponents hiso hdissect
  have hpure := (dissecting_pure_codim_one hiso hdissect).2.2
  rw [show Module.finrank ℝ Plane2 - 1 = 1 by simp] at hpure
  obtain ⟨U_pos, U_neg, hpos_open, hneg_open, _, _, hpos_ne, hneg_ne, hdisj, hunion,
    himg, _, _, _, _⟩ := dissecting_two_components hiso hdissect
  exact ⟨hrefl, hdissect, hcard, hpure, U_pos, U_neg, hpos_open, hneg_open, hpos_ne, hneg_ne,
    hdisj, hunion, himg⟩

/-- **Codimension sharpness witness.** Point inversion `v ↦ -v` on `EuclideanSpace ℝ (Fin 2)` is a
non-identity isometric involution fixing the origin with codimension `2`, hence is *not* a
reflection (`¬ Riemannian.IsReflection`) and leaves a connected complement. -/
theorem pointInversion_not_isReflection_witness :
    ∃ inst : MulAction (Multiplicative (ZMod 2)) (EuclideanSpace ℝ (Fin 2)),
      let _ := inst
      let r : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
      r ≠ 1 ∧ r * r = 1 ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ MulAction.fixedBy (EuclideanSpace ℝ (Fin 2)) r ∧
        ¬ IsReflection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Multiplicative (ZMod 2))
          (EuclideanSpace ℝ (Fin 2)) r ∧
        ConnectedSpace ((MulAction.fixedBy (EuclideanSpace ℝ (Fin 2)) r)ᶜ :
          Set (EuclideanSpace ℝ (Fin 2))) := by
  let L : Plane2 ≃ₗᵢ[ℝ] Plane2 := LinearIsometryEquiv.neg ℝ
  have hL : ∀ v, L (L v) = v := neg_neg
  refine ⟨linearInvolutionAction L hL, ?_⟩
  let _ : MulAction (Multiplicative (ZMod 2)) Plane2 := linearInvolutionAction L hL
  let r : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hr_ne : Multiplicative.toAdd r ≠ 0 := by decide
  have hneg_eq_self : ∀ y : Plane2, -y = y ↔ y = 0 := fun y ↦
    ⟨fun h ↦ (smul_eq_zero.1 ((two_smul ℝ y).trans (eq_neg_iff_add_eq_zero.1 h.symm))).resolve_left
      two_ne_zero, fun h ↦ by simp [h]⟩
  have hfix_eq : MulAction.fixedBy Plane2 r = {(0 : Plane2)} := by
    ext y; simp only [MulAction.mem_fixedBy, mem_singleton_iff]
    change (if Multiplicative.toAdd r = 0 then y else -y) = y ↔ y = 0
    simp [hr_ne, hneg_eq_self]
  have hx0 : (0 : Plane2) ∈ MulAction.fixedBy Plane2 r := by rw [hfix_eq]; exact rfl
  have hnot_refl : ¬ IsReflection 𝓘(ℝ, Plane2) (Multiplicative (ZMod 2)) Plane2 r := by
    intro hrefl
    obtain ⟨x, hx, hcodim⟩ := hrefl.exists_codim_one (linearInvolutionAction_isometry L hL)
    have hx0_eq : x = 0 := by rwa [hfix_eq, mem_singleton_iff] at hx
    subst hx0_eq
    have hbot : fixedTangentSubspace 𝓘(ℝ, Plane2) ({r} : Set (Multiplicative (ZMod 2)))
        (0 : Plane2) = ⊥ := eq_bot_iff.2 fun v hv ↦
      (hneg_eq_self (show Plane2 from v)).1
        ((linearInvolutionAction_mem_fixedTangent_zero L hL v).1 hv)
    rw [hbot, finrank_bot] at hcodim; simp at hcodim
  have hconn : ConnectedSpace ((MulAction.fixedBy Plane2 r)ᶜ : Set Plane2) := by
    have hS : ∀ K ∈ ({(⊥ : Submodule ℝ Plane2)} : Finset (Submodule ℝ Plane2)),
        Module.finrank ℝ K + 2 ≤ Module.finrank ℝ Plane2 :=
      fun K hK ↦ by rw [Finset.mem_singleton.1 hK]; simp
    have hpc := isPathConnected_sdiff_finset_codim_ge_two isOpen_univ isPreconnected_univ
      univ_nonempty {(⊥ : Submodule ℝ Plane2)} hS
    have hset : (univ \ ⋃ K ∈ ({(⊥ : Submodule ℝ Plane2)} : Finset _), (K : Set Plane2)) =
        (MulAction.fixedBy Plane2 r)ᶜ := by rw [hfix_eq]; ext y; simp
    rw [hset] at hpc; exact isConnected_iff_connectedSpace.1 hpc.isConnected
  exact ⟨by decide, by decide, hx0, hnot_refl, hconn⟩

end Witness

end Riemannian

end
