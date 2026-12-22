module

public import PaperLib.Geometry.Euclidean.ReachEstimates
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Euclidean

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.TubularNeighborhood.LocalInverse
import TauCeti.Geometry.Manifold.TubularNeighborhood.SmoothMap
import TauCeti.Geometry.Manifold.TubularNeighborhood.VectorBundle

/-!
# Positive Reach, Foote Regularity, and Second-Order Projection Bounds for Submanifolds

This module connects the metric geometry of reach and nearest-point projections (`Metric`
namespace) with the smooth tubular-neighborhood theory of compact $C^k$ embedded submanifolds in
finite-dimensional real inner product spaces (`TauCeti.normalSubspace` and
`TauCeti.normalFiberBundle`). All results are proved under standard Lean axioms.

## Main declarations

- `Metric.immersionTangentSubspace`, `Metric.orthogonal_immersionTangentSubspace`,
  `Metric.orthogonal_normalSubspace`: tangent subspace $\mathrm{im}(df_x) \subseteq V$ of a map
  from a manifold into a normed space and its orthogonal duality with `TauCeti.normalSubspace`.
- `Metric.isBilateralTangentSubspace_range`, `Metric.federerNormalCone_range`: bilateral tangency
  and equality of Federer's normal cone with `TauCeti.normalSubspace` for $C^2$ embedded
  immersed submanifolds.
- `Metric.exists_pos_le_federerReachEdist_range`: every compact $C^2$ injective immersion into a
  Euclidean space has strictly positive Federer reach.
- `Metric.contDiffOn_nearestPointProj_of_le_federerReachEdist`: Foote's regularity theorem,
  showing that `nearestPointProj (Set.range f)` is $C^n$ on $\{z \mid d(z, f(M)) < R\}$ whenever
  $f$ is a compact $C^{n+1}$ injective immersion ($n \ge 1$) with
  $R \le \mathrm{reach}_{\mathrm{e}}(f(M))$.
- `Metric.hasFDerivAt_nearestPointProj_of_le_federerReachEdist`,
  `Metric.fderiv_nearestPointProj_of_mem_range`: Absil--Malick derivative formula showing that at
  every point $f(x)$ of the submanifold, the Fréchet derivative of the nearest-point projection
  is the orthogonal projection onto `immersionTangentSubspace I f x`.
- `Metric.isCompact_infDist_le`, `Metric.exists_secondDeriv_bound_nearestPointProj`,
  `Metric.norm_fderiv_nearestPointProj_sub_le_of_norm_le`,
  `Metric.exists_lipschitz_fderiv_nearestPointProj_on_range`,
  `Metric.norm_nearestPointProj_taylor_le`, `Metric.exists_quad_nearestPointProj_bound`,
  `Metric.norm_nearestPointProj_mean_sub_le`: compactness of closed distance tubes, boundedness
  of $D^2 \pi_S$, Lipschitz bounds on tangent projections, quadratic Taylor remainders,
  and second-order extrinsic-mean projection estimates for $C^3$ compact submanifolds.

## References

* Kangkang Deng, Jiang Hu, *Decentralized projected Riemannian gradient method for smooth
  optimization on compact submanifolds*, arXiv:2304.08241 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Asymptotics Filter Set
open scoped Bundle ContDiff ENNReal Manifold RealInnerProductSpace Topology

namespace Metric

section TangentAndNormal

section General

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent subspace $\mathrm{im}(df_x) \subseteq V$ of a map $f \colon M \to V$ from a
manifold into a real normed space at a point $x \in M$. -/
noncomputable def immersionTangentSubspace (I : ModelWithCorners ℝ E H) (f : M → V) (x : M) :
    Submodule ℝ V :=
  (mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V).range

/-- Definitional range unfolding of `Metric.immersionTangentSubspace`. -/
lemma immersionTangentSubspace_def (I : ModelWithCorners ℝ E H) (f : M → V) (x : M) :
    immersionTangentSubspace I f x = (mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V).range := by
  rfl

/-- Membership characterization of `Metric.immersionTangentSubspace`. -/
lemma mem_immersionTangentSubspace_iff {f : M → V} {x : M} {w : V} :
    w ∈ immersionTangentSubspace I f x ↔ ∃ u : E, (mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V) u = w :=
  Iff.rfl

end General

section InnerProduct

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

/-- The orthogonal complement of `Metric.immersionTangentSubspace I f x` equals
`TauCeti.normalSubspace I f x`. -/
theorem orthogonal_immersionTangentSubspace (I : ModelWithCorners ℝ E H) (f : M → V) (x : M) :
    (immersionTangentSubspace I f x)ᗮ = TauCeti.normalSubspace I f x := by
  rfl

/-- The orthogonal complement of `TauCeti.normalSubspace I f x` equals
`Metric.immersionTangentSubspace I f x`. -/
theorem orthogonal_normalSubspace [FiniteDimensional ℝ V] (I : ModelWithCorners ℝ E H)
    (f : M → V) (x : M) :
    (TauCeti.normalSubspace I f x)ᗮ = immersionTangentSubspace I f x := by
  rw [← orthogonal_immersionTangentSubspace I f x, Submodule.orthogonal_orthogonal]

end InnerProduct

end TangentAndNormal

section BilateralAndPositiveReach

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- For a $C^2$ topological embedding $f \colon M \to V$ that is an immersion at $x_0 \in M$,
`Metric.immersionTangentSubspace I f x₀` is a bilateral tangent subspace to $\mathrm{range}(f)$
at $f(x_0)$. -/
theorem isBilateralTangentSubspace_range {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 2 f) {x₀ : M}
    (himm : Function.Injective (mfderiv I 𝓘(ℝ, V) f x₀)) (hemb : Topology.IsEmbedding f) :
    IsBilateralTangentSubspace (Set.range f) (f x₀) (immersionTangentSubspace I f x₀) := by
  have h2_eq : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
  have hf' : ContMDiff I 𝓘(ℝ, V) ((1 : WithTop ℕ∞) + 1) f := h2_eq.symm ▸ hf
  have : IsManifold I ((1 : WithTop ℕ∞) + 1) M := h2_eq.symm ▸ ‹IsManifold I 2 M›
  obtain ⟨U, hU, hx₀U, t, ht, hfx₀t, _, r, hr, hrf, _⟩ :=
    TauCeti.exists_contMDiffOn_normalRetraction hf' x₀ himm le_rfl
  let e := extChartAt I x₀
  let U' : Set M := U ∩ e.source
  have hU' : IsOpen U' := hU.inter (isOpen_extChartAt_source x₀)
  have hx₀U' : x₀ ∈ U' := ⟨hx₀U, mem_extChartAt_source x₀⟩
  obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := hemb.isInducing.isOpen_iff.mp hU'
  have hx₀W₀ : f x₀ ∈ W₀ := by
    have : x₀ ∈ f ⁻¹' W₀ := hW₀_eq.symm ▸ hx₀U'
    exact this
  let V₁ : Set V := t ∩ W₀
  have hV₁_nhds : V₁ ∈ 𝓝 (f x₀) := (ht.inter hW₀_open).mem_nhds ⟨hfx₀t, hx₀W₀⟩
  let g : E → V := f ∘ e.symm
  let ψ : V → E := e ∘ r
  have hg_diff : DifferentiableAt ℝ g (e x₀) :=
    ((hf x₀).of_le (by norm_num)).mdifferentiableAt one_ne_zero
      |>.differentiableAt_comp_extChartAt_symm
  have hr_at : MDifferentiableAt 𝓘(ℝ, V) I r (f x₀) :=
    (hr.contMDiffAt (ht.mem_nhds hfx₀t)).mdifferentiableAt one_ne_zero
  have he_at : MDifferentiableAt I 𝓘(ℝ, E) e (r (f x₀)) := by
    rw [hrf x₀ hx₀U]
    exact mdifferentiableAt_extChartAt (by simp)
  have hψ_diff : DifferentiableAt ℝ ψ (f x₀) :=
    mdifferentiableAt_iff_differentiableAt.mp (he_at.comp (f x₀) hr_at)
  have hret : ∀ y ∈ Set.range f ∩ V₁, g (ψ y) = y := by
    rintro y ⟨⟨x, rfl⟩, -, hyW₀⟩
    have hxU' : x ∈ U' := by
      have : x ∈ f ⁻¹' W₀ := hyW₀
      rwa [hW₀_eq] at this
    simp only [g, ψ, Function.comp_apply, hrf x hxU'.1, e.left_inv hxU'.2]
  have hrange : LinearMap.range (fderiv ℝ g (e x₀)).toLinearMap =
      immersionTangentSubspace I f x₀ := by
    have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt
      (f := f) (x := x₀) (mem_extChartAt_source x₀) hg_diff
    rw [immersionTangentSubspace_def, hmf, TauCeti.mfderiv_extChartAt_eq_id]
    rfl
  rw [← hrange]
  exact isBilateralTangentSubspace_of_hasFDerivAt_retraction hg_diff.hasFDerivAt
    (by simp [g, e.left_inv (mem_extChartAt_source x₀)])
    (Eventually.of_forall fun u ↦ ⟨e.symm u, rfl⟩)
    hψ_diff.hasFDerivAt (by simp [ψ, hrf x₀ hx₀U]) hV₁_nhds hret

/-- At an immersion point $x_0$ of a $C^2$ embedding $f \colon M \to V$, Federer's normal cone to
$\mathrm{range}(f)$ at $f(x_0)$ equals `TauCeti.normalSubspace I f x₀`. -/
theorem federerNormalCone_range {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 2 f) {x₀ : M}
    (himm : Function.Injective (mfderiv I 𝓘(ℝ, V) f x₀)) (hemb : Topology.IsEmbedding f) :
    federerNormalCone (Set.range f) (f x₀) = (TauCeti.normalSubspace I f x₀ : Set V) := by
  rw [(isBilateralTangentSubspace_range hf himm hemb).federerNormalCone_eq,
    orthogonal_immersionTangentSubspace]

/-- Every compact nonempty $C^2$ embedded submanifold $f(M) \subseteq V$ has strictly positive
Federer reach. -/
theorem exists_pos_le_federerReachEdist_range [CompactSpace M] [Nonempty M] {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) 2 f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x)) (hinj : Function.Injective f) :
    ∃ R : ℝ, 0 < R ∧ ENNReal.ofReal R ≤ federerReachEdist (Set.range f) := by
  have hemb : Topology.IsEmbedding f := (hf.continuous.isClosedEmbedding hinj).isEmbedding
  have hclosed : IsClosed (Set.range f) := (isCompact_range hf.continuous).isClosed
  have hne : (Set.range f).Nonempty := Set.range_nonempty f
  obtain ⟨ε, hε_pos, hopen_emb⟩ := TauCeti.exists_isOpenEmbedding_normalTube hf himm hinj
  have hunp : {y : V | infDist y (Set.range f) < ε} ⊆ unpSet (Set.range f) := by
    intro y hy
    obtain ⟨p, hp⟩ := metricProjSet_nonempty hne hclosed y
    refine mem_unpSet_iff.mpr (hasUniqueNearestPoint_iff.mpr ⟨p, hp, fun q hq ↦ ?_⟩)
    obtain ⟨x₁, rfl⟩ := metricProjSet_subset _ _ hp
    obtain ⟨x₂, rfl⟩ := metricProjSet_subset _ _ hq
    have h1_norm : ‖y - f x₁‖ < ε := by
      rw [← dist_eq_norm, (mem_metricProjSet_iff_dist_eq_infDist.mp hp).2]
      exact hy
    have h2_norm : ‖y - f x₂‖ < ε := by
      rw [← dist_eq_norm, (mem_metricProjSet_iff_dist_eq_infDist.mp hq).2]
      exact hy
    have h1_sub : y - f x₁ ∈ TauCeti.normalSubspace I f x₁ := by
      rw [← SetLike.mem_coe, ← federerNormalCone_range hf (himm x₁) hemb]
      exact sub_mem_federerNormalCone_of_mem_metricProjSet hp
    have h2_sub : y - f x₂ ∈ TauCeti.normalSubspace I f x₂ := by
      rw [← SetLike.mem_coe, ← federerNormalCone_range hf (himm x₂) hemb]
      exact sub_mem_federerNormalCone_of_mem_metricProjSet hq
    have hinj_eq : (⟨(x₁, y - f x₁), TauCeti.mem_normalTube.mpr ⟨h1_sub, h1_norm⟩⟩ :
        TauCeti.normalTube I f ε) =
        ⟨(x₂, y - f x₂), TauCeti.mem_normalTube.mpr ⟨h2_sub, h2_norm⟩⟩ :=
      hopen_emb.injective (by simp)
    have hfst : x₁ = x₂ := congrArg (fun z ↦ z.val.1) hinj_eq
    rw [hfst]
  refine ⟨ε, hε_pos, ?_⟩
  rw [← medialReachEdist_eq_federerReachEdist hclosed]
  exact (infDist_lt_subset_unpSet_iff hne hclosed ε).mp hunp

end BilateralAndPositiveReach

section FooteAndAbsilMalick

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- **Foote's regularity theorem**: for a compact $C^{n+1}$ ($n \ge 1$) embedded submanifold
$f(M) \subseteq V$ of Federer reach at least $R > 0$, the nearest-point projection
$\pi_{f(M)}$ is $C^n$ on the open $R$-tubular neighborhood $\{z \in V \mid d(z, f(M)) < R\}$. -/
theorem contDiffOn_nearestPointProj_of_le_federerReachEdist {n : WithTop ℕ∞} (hn : 1 ≤ n)
    [IsManifold I (n + 1) M] [CompactSpace M] [Nonempty M] {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) (n + 1) f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x))
    (hinj : Function.Injective f) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist (Set.range f)) :
    ContDiffOn ℝ n (nearestPointProj (Set.range f)) {z : V | infDist z (Set.range f) < R} := by
  have h2_le : (2 : WithTop ℕ∞) ≤ n + 1 := by
    calc (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
      _ ≤ n + 1 := add_le_add hn le_rfl
  have hn_le : n ≤ n + 1 := le_add_of_nonneg_right (by simp)
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have : IsManifold I 2 M := IsManifold.of_le h2_le
  have : IsManifold I 1 M := IsManifold.of_le (n := n + 1) le_add_self
  have : IsManifold I n M := IsManifold.of_le hn_le
  have hf₂ : ContMDiff I 𝓘(ℝ, V) 2 f := hf.of_le h2_le
  have hfn : ContMDiff I 𝓘(ℝ, V) n f := hf.of_le hn_le
  have hemb : Topology.IsEmbedding f := (hf₂.continuous.isClosedEmbedding hinj).isEmbedding
  have hclosed : IsClosed (Set.range f) := (isCompact_range hf₂.continuous).isClosed
  have hne : (Set.range f).Nonempty := Set.range_nonempty f
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ V - Module.finrank ℝ E))
  have hdim : Module.finrank ℝ F = Module.finrank ℝ V - Module.finrank ℝ E :=
    finrank_euclideanSpace_fin
  let := TauCeti.normalFiberBundle (hf.of_le le_add_self) himm hdim
  let := TauCeti.normalVectorBundle (hf.of_le le_add_self) himm hdim
  let := TauCeti.normalContMDiffVectorBundle hf himm hdim
  let NTotal := Bundle.TotalSpace F (fun x ↦ TauCeti.normalSubspace I f x)
  let A : NTotal → V := fun p ↦ f p.proj + (p.snd : V)
  have hA : ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, V) n A :=
    TauCeti.contMDiff_normalBundle_add hf himm hdim
  let U_tube : Set NTotal := {p | ‖(p.snd : V)‖ < R}
  have hU_open : IsOpen U_tube :=
    isOpen_lt (continuous_norm.comp
      (TauCeti.isEmbedding_totalSpace_normalSubspace (F := F) f).continuous.snd)
      continuous_const
  have hproj_tube : ∀ p ∈ U_tube, nearestPointProj (Set.range f) (A p) = f p.proj := by
    intro p hp
    have hnorm_cone : (p.snd : V) ∈ federerNormalCone (Set.range f) (f p.proj) := by
      rw [federerNormalCone_range hf₂ (himm p.proj) hemb]
      exact p.snd.property
    have hsing := metricProjSet_add_eq_singleton_of_le_federerReachEdist hR hreach
      (mem_range_self p.proj) hnorm_cone hp
    have hmem : nearestPointProj (Set.range f) (A p) ∈ metricProjSet (Set.range f) (A p) :=
      nearestPointProj_mem_metricProjSet (by rw [hsing]; exact singleton_nonempty _)
    simpa [A, hsing] using hmem
  have hinf_tube : ∀ p ∈ U_tube, infDist (A p) (Set.range f) ≤ ‖(p.snd : V)‖ := by
    intro p _
    have hle := infDist_le_dist_of_mem (x := A p) (y := f p.proj) (Set.mem_range_self p.proj)
    simpa [A, dist_eq_norm] using hle
  intro y₀ hy₀
  have hy₀_unp : y₀ ∈ unpSet (Set.range f) :=
    infDist_lt_subset_unpSet_of_le_federerReachEdist hne hclosed hreach hy₀
  have hq₀_proj := nearestPointProj_mem_metricProjSet_of_mem_unpSet hy₀_unp
  obtain ⟨x₀, hx₀_eq⟩ := metricProjSet_subset _ _ hq₀_proj
  let v₀ : V := y₀ - f x₀
  have hv₀_mem : v₀ ∈ TauCeti.normalSubspace I f x₀ := by
    rw [← SetLike.mem_coe, ← federerNormalCone_range hf₂ (himm x₀) hemb]
    have hsub := sub_mem_federerNormalCone_of_mem_metricProjSet hq₀_proj
    rwa [← hx₀_eq] at hsub
  have hv₀_norm : ‖v₀‖ < R := by
    dsimp [v₀]
    rw [hx₀_eq, ← dist_eq_norm, (mem_metricProjSet_iff_dist_eq_infDist.mp hq₀_proj).2]
    exact hy₀
  let p₀ : NTotal := ⟨x₀, ⟨v₀, hv₀_mem⟩⟩
  have hAp₀ : A p₀ = y₀ := by simp [A, p₀, v₀]
  have hp₀U : p₀ ∈ U_tube := hv₀_norm
  have : IsManifold (I.prod 𝓘(ℝ, F)) 1 NTotal := IsManifold.of_le (n := n) hn
  let φ := extChartAt (I.prod 𝓘(ℝ, F)) p₀
  let G : E × F → V := A ∘ φ.symm
  have hG_diff : DifferentiableAt ℝ G (φ p₀) :=
    ((hA p₀).mdifferentiableAt hn0).differentiableAt_comp_extChartAt_symm
  have hinj_G : Function.Injective (fderiv ℝ G (φ p₀)) := by
    intro v₁ v₂ hv_eq
    suffices hker : ∀ v : E × F, fderiv ℝ G (φ p₀) v = 0 → v = 0 by
      exact sub_eq_zero.mp (hker (v₁ - v₂) (by rw [map_sub, hv_eq, sub_self]))
    intro v hv0
    let ψ : ℝ → E × F := fun t ↦ φ p₀ + t • v
    let γ : ℝ → NTotal := fun t ↦ φ.symm (ψ t)
    have hψ_deriv : HasDerivAt ψ v 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (φ p₀)
    have hγ0 : γ 0 = p₀ := by
      simp only [γ, ψ, zero_smul, add_zero]
      exact φ.left_inv (mem_extChartAt_source p₀)
    have hGψ_deriv : HasDerivAt (fun t : ℝ ↦ A (γ t)) 0 0 := by
      have hderiv_pt : HasFDerivAt G (fderiv ℝ G (φ p₀)) (φ p₀ + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hG_diff.hasFDerivAt
      have hcomp := hderiv_pt.comp_hasDerivAt 0 hψ_deriv
      rw [hv0] at hcomp
      exact hcomp
    have hAγ_littleO : (fun t : ℝ ↦ A (γ t) - A p₀) =o[𝓝 0] fun t : ℝ ↦ t := by
      simpa [hγ0] using hGψ_deriv.isLittleO
    let r : ℝ := (‖v₀‖ + R) / 2
    have hr_lt : r < R := by dsimp [r]; linarith
    have hv₀_lt_r : ‖v₀‖ < r := by dsimp [r]; linarith
    have hγ_cont : ContinuousAt γ 0 := by
      have hφs_cont : ContinuousAt φ.symm (φ p₀) :=
        (contMDiffOn_extChartAt_symm (I := I.prod 𝓘(ℝ, F)) (n := n) p₀).continuousOn.continuousAt
          ((isOpen_extChartAt_target p₀).mem_nhds (mem_extChartAt_target p₀))
      exact hφs_cont.comp_of_eq hψ_deriv.continuousAt (by simp [ψ])
    have hγ_tube : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U_tube ∧ ‖((γ t).snd : V)‖ < r := by
      have hnorm_cont : ContinuousAt (fun p : NTotal ↦ ‖(p.snd : V)‖) p₀ :=
        continuous_norm.continuousAt.comp
          ((TauCeti.isEmbedding_totalSpace_normalSubspace (F := F) f).continuous.snd.continuousAt)
      have hγ0_norm : ‖((γ 0).snd : V)‖ < r := by rw [hγ0]; exact hv₀_lt_r
      exact Filter.Eventually.and
        (hγ_cont.preimage_mem_nhds (by rw [hγ0]; exact hU_open.mem_nhds hp₀U))
        ((hnorm_cont.comp_of_eq hγ_cont hγ0).eventually (gt_mem_nhds hγ0_norm))
    have hfγ_littleO : (fun t : ℝ ↦ f ((γ t).proj) - f x₀) =o[𝓝 0] fun t : ℝ ↦ t := by
      have hbound : ∀ᶠ t in 𝓝 (0 : ℝ),
          ‖f ((γ t).proj) - f x₀‖ ≤ (R / (R - r)) * ‖A (γ t) - A p₀‖ := by
        filter_upwards [hγ_tube] with t ⟨htU, htr⟩
        rw [← hproj_tube (γ t) htU, ← hproj_tube p₀ hp₀U]
        exact norm_nearestPointProj_sub_le_of_le_federerReachEdist hne hclosed hR hreach hr_lt
          (A (γ t)) ((hinf_tube (γ t) htU).trans htr.le)
          (A p₀) ((hinf_tube p₀ hp₀U).trans hv₀_lt_r.le)
      exact (Asymptotics.IsBigO.of_bound (R / (R - r)) (hbound.mono fun t ht ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using ht)).trans_isLittleO
        hAγ_littleO
    have hfγ_deriv : HasDerivAt (fun t : ℝ ↦ f ((γ t).proj)) 0 0 := by
      rw [hasDerivAt_iff_isLittleO]
      simpa [hγ0, p₀] using hfγ_littleO
    have hψ_target : ∀ᶠ t in 𝓝 (0 : ℝ), ψ t ∈ φ.target := by
      refine hψ_deriv.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_target p₀).mem_nhds ?_)
      rw [show ψ 0 = φ p₀ by simp [ψ]]
      exact mem_extChartAt_target p₀
    let e₀ := TauCeti.normalBundleTrivialization (hf.of_le le_add_self) himm hdim x₀
    have hφ_ext : φ = e₀.toPartialEquiv ≫ ((extChartAt I x₀).prod (PartialEquiv.refl F)) := by
      simpa [φ, e₀, p₀] using FiberBundle.extChartAt p₀
    have hγ_coords : ∀ᶠ t in 𝓝 (0 : ℝ),
        (γ t).proj ∈ (extChartAt I x₀).source ∧
        extChartAt I x₀ ((γ t).proj) = extChartAt I x₀ x₀ + t • v.1 ∧
        (e₀ (γ t)).2 = (φ p₀).2 + t • v.2 := by
      filter_upwards [hψ_target] with t ht
      have hγ_src : γ t ∈ φ.source := φ.map_target ht
      have hφγ : φ (γ t) = ψ t := φ.right_inv ht
      have hsrc' := hγ_src
      rw [hφ_ext] at hsrc'
      have he₀_fst : (e₀ (γ t)).1 = (γ t).proj := by simp [e₀]
      have hprod_src : e₀ (γ t) ∈ ((extChartAt I x₀).prod (PartialEquiv.refl F)).source :=
        hsrc'.2
      have hM_src : (γ t).proj ∈ (extChartAt I x₀).source := by
        simpa [he₀_fst] using hprod_src.1
      have hφ_apply : φ (γ t) = (extChartAt I x₀ ((γ t).proj), (e₀ (γ t)).2) := by
        rw [hφ_ext]
        simp [PartialEquiv.trans_apply, he₀_fst]
      have hp₀_fst : (e₀ p₀).1 = x₀ := by simp [e₀, p₀]
      have hφp₀_apply : φ p₀ = (extChartAt I x₀ x₀, (e₀ p₀).2) := by
        rw [hφ_ext]
        change (extChartAt I x₀ (e₀ p₀).1, (e₀ p₀).2) = _
        rw [hp₀_fst]
      refine ⟨hM_src, ?_, ?_⟩
      · have h1 := congrArg Prod.fst hφγ
        rw [hφ_apply] at h1
        simpa [ψ, hφp₀_apply] using h1
      · have h2 := congrArg Prod.snd hφγ
        rw [hφ_apply] at h2
        simpa [ψ, hφp₀_apply] using h2
    have hv1 : v.1 = 0 := by
      let gM : E → V := f ∘ (extChartAt I x₀).symm
      have hgM_diff : DifferentiableAt ℝ gM (extChartAt I x₀ x₀) :=
        ((hf₂ x₀).mdifferentiableAt (by norm_num)).differentiableAt_comp_extChartAt_symm
      have hlin_deriv : HasDerivAt (fun t : ℝ ↦ gM (extChartAt I x₀ x₀ + t • v.1))
          (fderiv ℝ gM (extChartAt I x₀ x₀) v.1) 0 := by
        have ht_deriv : HasDerivAt (fun t : ℝ ↦ extChartAt I x₀ x₀ + t • v.1) v.1 0 := by
          simpa only [id_eq, one_smul] using
            ((hasDerivAt_id (0 : ℝ)).smul_const v.1).const_add (extChartAt I x₀ x₀)
        have hderiv_pt : HasFDerivAt gM (fderiv ℝ gM (extChartAt I x₀ x₀))
            (extChartAt I x₀ x₀ + (0 : ℝ) • v.1) := by
          simpa only [zero_smul, add_zero] using hgM_diff.hasFDerivAt
        exact hderiv_pt.comp_hasDerivAt 0 ht_deriv
      have heq_f : (fun t : ℝ ↦ f ((γ t).proj)) =ᶠ[𝓝 (0 : ℝ)]
          fun t ↦ gM (extChartAt I x₀ x₀ + t • v.1) := by
        filter_upwards [hγ_coords] with t ⟨htM, htx, _⟩
        simp only [gM, Function.comp_apply, ← htx, (extChartAt I x₀).left_inv htM]
      have h0_eq : fderiv ℝ gM (extChartAt I x₀ x₀) v.1 = 0 :=
        hlin_deriv.unique (hfγ_deriv.congr_of_eventuallyEq heq_f.symm)
      have hinj_gM := TauCeti.fderiv_comp_extChartAt_symm_injective (I := I) (f := f) (x := x₀)
        (y := x₀) (mem_extChartAt_source x₀) hgM_diff (himm x₀)
      exact hinj_gM (by simpa [gM] using h0_eq)
    have hγ_proj_const : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).proj = x₀ := by
      filter_upwards [hγ_coords] with t ⟨htM, htx, _⟩
      rw [hv1, smul_zero, add_zero] at htx
      have hsymm := congrArg (extChartAt I x₀).symm htx
      rwa [(extChartAt I x₀).left_inv htM, (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
        at hsymm
    have hv_deriv : HasDerivAt (fun t : ℝ ↦ ((γ t).snd : V)) 0 0 := by
      have heq_v : (fun t : ℝ ↦ ((γ t).snd : V)) = fun t ↦ A (γ t) - f ((γ t).proj) := by
        ext t; simp [A]
      rw [heq_v]
      simpa using hGψ_deriv.fun_sub hfγ_deriv
    have hv2 : v.2 = 0 := by
      let eF := TauCeti.normalFiberEquiv hdim x₀ (himm x₀)
      let j : F →L[ℝ] V := (TauCeti.normalSubspace I f x₀).subtypeL ∘L eF.symm.toContinuousLinearMap
      let L₂ : V →L[ℝ] V := j ∘L eF.toContinuousLinearMap ∘L
        TauCeti.normalCoordinateMap I f x₀ x₀
      have heq_e₀ : (fun t : ℝ ↦ j (e₀ (γ t)).2) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ L₂ ((γ t).snd : V) := by
        filter_upwards [hγ_proj_const] with t ht
        simp only [e₀, L₂, eF, TauCeti.normalBundleTrivialization_apply, ht,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      have hL₂ : HasDerivAt (fun t : ℝ ↦ L₂ ((γ t).snd : V)) 0 0 := by
        simpa only [Function.comp_def, ContinuousLinearMap.map_zero] using
          L₂.hasFDerivAt.comp_hasDerivAt 0 hv_deriv
      have h1 : HasDerivAt (fun t : ℝ ↦ j (e₀ (γ t)).2) 0 0 :=
        hL₂.congr_of_eventuallyEq heq_e₀
      have h2 : HasDerivAt (fun t : ℝ ↦ j (e₀ (γ t)).2) (j v.2) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ j ((φ p₀).2 + t • v.2)) (j v.2) 0 := by
          have hlin' : HasDerivAt (fun t : ℝ ↦ j (φ p₀).2 + t • j v.2) (j v.2) 0 := by
            simpa only [id_eq, one_smul] using
              ((hasDerivAt_id (0 : ℝ)).smul_const (j v.2)).const_add (j (φ p₀).2)
          simpa only [map_add, map_smul] using hlin'
        exact hlin.congr_of_eventuallyEq (hγ_coords.mono fun t ht ↦ congrArg j ht.2.2)
      have hj_inj : Function.Injective j :=
        Subtype.val_injective.comp eF.symm.injective
      exact hj_inj (by simpa using h2.unique h1)
    exact Prod.ext hv1 hv2
  have hinj_mfderiv : Function.Injective (mfderiv (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, V) A p₀) := by
    rw [TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I.prod 𝓘(ℝ, F))
      (f := A) (x := p₀) (mem_extChartAt_source p₀) hG_diff]
    obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := I.prod 𝓘(ℝ, F))
      (mem_extChartAt_source p₀)
    rw [← hL]
    exact hinj_G.comp L.injective
  have hEV : Module.finrank ℝ E ≤ Module.finrank ℝ V :=
    LinearMap.finrank_le_finrank_of_injective (himm x₀)
  have hEF : Module.finrank ℝ (E × F) = Module.finrank ℝ V := by
    rw [Module.finrank_prod, hdim]
    omega
  have hloc : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, V) n A p₀ :=
    TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hA.contMDiffOn isOpen_univ (mem_univ p₀)
      (BoundarylessManifold.isInteriorPoint (I := I.prod 𝓘(ℝ, F))) hn hinj_mfderiv hEF
  let B := hloc.localInverse
  have hB_y₀ : B y₀ = p₀ := by
    rw [← hAp₀]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hB_tube : ∀ᶠ y in 𝓝 y₀, B y ∈ U_tube := by
    have hcont : ContinuousAt B y₀ := by
      simpa only [hAp₀] using hloc.continuousAt_localInverse
    exact hcont.preimage_mem_nhds (by rw [hB_y₀]; exact hU_open.mem_nhds hp₀U)
  have hB_right : A ∘ B =ᶠ[𝓝 y₀] id := by
    simpa only [hAp₀] using hloc.localInverse_eventuallyEq_right
  have hP_eq : nearestPointProj (Set.range f) =ᶠ[𝓝 y₀] fun y ↦ f ((B y).proj) := by
    filter_upwards [hB_tube, hB_right] with y hy_tube hy_right
    have hy_eq : y = A (B y) := hy_right.symm
    conv_lhs => rw [hy_eq]
    exact hproj_tube (B y) hy_tube
  have hB_cont : ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) n B y₀ := by
    simpa only [hAp₀] using hloc.contMDiffAt_localInverse
  have hsmooth : ContDiffAt ℝ n (fun y ↦ f ((B y).proj)) y₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (hfn (B y₀).proj).comp y₀ ((Bundle.contMDiffAt_proj _).comp y₀ hB_cont)
  exact (hsmooth.congr_of_eventuallyEq hP_eq).contDiffWithinAt

/-- **Absil--Malick derivative formula**: for a compact $C^2$ embedded submanifold
$f(M) \subseteq V$ of Federer reach at least $R > 0$, the Fréchet derivative of
`nearestPointProj (Set.range f)` at $f(x)$ is the orthogonal projection onto the tangent subspace
`immersionTangentSubspace I f x`. -/
theorem hasFDerivAt_nearestPointProj_of_le_federerReachEdist [IsManifold I 2 M]
    [CompactSpace M] [Nonempty M] {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 2 f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x))
    (hinj : Function.Injective f) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist (Set.range f)) (x : M) :
    HasFDerivAt (nearestPointProj (Set.range f))
      (immersionTangentSubspace I f x).starProjection (f x) := by
  have h2_eq : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
  have hf' : ContMDiff I 𝓘(ℝ, V) ((1 : WithTop ℕ∞) + 1) f := h2_eq.symm ▸ hf
  have hM' : IsManifold I ((1 : WithTop ℕ∞) + 1) M := h2_eq.symm ▸ ‹IsManifold I 2 M›
  let P := nearestPointProj (Set.range f)
  have hP_on : ContDiffOn ℝ 1 P {z : V | infDist z (Set.range f) < R} :=
    @contDiffOn_nearestPointProj_of_le_federerReachEdist _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (1 : ℕ∞ω)
      le_rfl hM' _ _ f hf' himm hinj R hR hreach
  have hΩ_open : IsOpen {z : V | infDist z (Set.range f) < R} :=
    isOpen_lt (continuous_infDist_pt _) continuous_const
  have hfx_mem : f x ∈ {z : V | infDist z (Set.range f) < R} := by
    change infDist (f x) (Set.range f) < R
    rwa [infDist_zero_of_mem (mem_range_self x)]
  have hP_at : ContDiffAt ℝ 1 P (f x) := hP_on.contDiffAt (hΩ_open.mem_nhds hfx_mem)
  have hP_diff : DifferentiableAt ℝ P (f x) := hP_at.differentiableAt one_ne_zero
  have hemb : Topology.IsEmbedding f := (hf.continuous.isClosedEmbedding hinj).isEmbedding
  let T := immersionTangentSubspace I f x
  have hL_eq : fderiv ℝ P (f x) = T.starProjection := by
    ext z
    have htan : fderiv ℝ P (f x) (T.starProjection z) = T.starProjection z := by
      obtain ⟨v, hv⟩ := mem_immersionTangentSubspace_iff.mp (T.starProjection_apply_mem z)
      let e := extChartAt I x
      let g : E → V := f ∘ e.symm
      have hg_diff : DifferentiableAt ℝ g (e x) :=
        ((hf x).of_le (by norm_num)).mdifferentiableAt one_ne_zero
          |>.differentiableAt_comp_extChartAt_symm
      have hgv : fderiv ℝ g (e x) v = T.starProjection z := by
        have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt
          (f := f) (x := x) (mem_extChartAt_source x) hg_diff
        rw [TauCeti.mfderiv_extChartAt_eq_id] at hmf
        have hv' : (mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V) v = T.starProjection z := hv
        rw [hmf] at hv'
        change (fderiv ℝ g (e x)) v = T.starProjection z at hv'
        exact hv'
      let c : ℝ → V := fun t ↦ g (e x + t • v)
      have hc0 : c 0 = f x := by simp [c, g, e.left_inv (mem_extChartAt_source x)]
      have hc_deriv : HasDerivAt c (T.starProjection z) 0 := by
        have ht_deriv : HasDerivAt (fun t : ℝ ↦ e x + t • v) v 0 := by
          simpa only [id_eq, one_smul] using
            ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (e x)
        have hderiv_pt : HasFDerivAt g (fderiv ℝ g (e x)) (e x + (0 : ℝ) • v) := by
          simpa only [zero_smul, add_zero] using hg_diff.hasFDerivAt
        rw [← hgv]
        exact hderiv_pt.comp_hasDerivAt 0 ht_deriv
      have hPc_deriv : HasDerivAt (P ∘ c) (fderiv ℝ P (f x) (T.starProjection z)) 0 := by
        have hP_pt : HasFDerivAt P (fderiv ℝ P (f x)) (c 0) := by
          rw [hc0]; exact hP_diff.hasFDerivAt
        exact hP_pt.comp_hasDerivAt 0 hc_deriv
      have hPc_eq : P ∘ c = c := funext fun t ↦ nearestPointProj_of_mem (mem_range_self _)
      rw [hPc_eq] at hPc_deriv
      exact hPc_deriv.unique hc_deriv
    have hnorm : fderiv ℝ P (f x) (Tᗮ.starProjection z) = 0 := by
      let w := Tᗮ.starProjection z
      have hw_mem : w ∈ TauCeti.normalSubspace I f x := by
        rw [← orthogonal_immersionTangentSubspace]
        exact Tᗮ.starProjection_apply_mem z
      have hev_eq : (fun t : ℝ ↦ P (f x + t • w)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ f x := by
        have hδ : 0 < R / (‖w‖ + 1) := div_pos hR (by positivity)
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
        have ht_norm : ‖t • w‖ < R := by
          rw [norm_smul, Real.norm_eq_abs]
          have hlt : |t| < R / (‖w‖ + 1) := by simpa [Real.dist_eq] using ht
          have hmul := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg w)
          calc |t| * ‖w‖ ≤ R / (‖w‖ + 1) * ‖w‖ := hmul
            _ < R := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
              nlinarith
        have htw_cone : t • w ∈ federerNormalCone (Set.range f) (f x) := by
          rw [federerNormalCone_range hf (himm x) hemb]
          exact (TauCeti.normalSubspace I f x).smul_mem t hw_mem
        have hsing := metricProjSet_add_eq_singleton_of_le_federerReachEdist hR hreach
          (mem_range_self x) htw_cone ht_norm
        have hmem : P (f x + t • w) ∈ metricProjSet (Set.range f) (f x + t • w) :=
          nearestPointProj_mem_metricProjSet (by rw [hsing]; exact singleton_nonempty _)
        simpa [hsing] using hmem
      have h1 : HasDerivAt (fun t : ℝ ↦ P (f x + t • w)) (fderiv ℝ P (f x) w) 0 := by
        have ht_deriv : HasDerivAt (fun t : ℝ ↦ f x + t • w) w 0 := by
          simpa only [id_eq, one_smul] using
            ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (f x)
        have hderiv_pt : HasFDerivAt P (fderiv ℝ P (f x)) (f x + (0 : ℝ) • w) := by
          simpa only [zero_smul, add_zero] using hP_diff.hasFDerivAt
        exact hderiv_pt.comp_hasDerivAt 0 ht_deriv
      have h2 : HasDerivAt (fun _ : ℝ ↦ f x) 0 0 := hasDerivAt_const 0 (f x)
      exact (h1.congr_of_eventuallyEq hev_eq.symm).unique h2
    have hz : z = T.starProjection z + Tᗮ.starProjection z :=
      (T.starProjection_add_starProjection_orthogonal z).symm
    conv_lhs => rw [hz]
    rw [map_add, htan, hnorm, add_zero]
  exact hL_eq ▸ hP_diff.hasFDerivAt

/-- Equality form of the Absil--Malick derivative formula at $f(x)$:
`fderiv ℝ (nearestPointProj (Set.range f)) (f x)` equals the orthogonal projection onto
`immersionTangentSubspace I f x`. -/
theorem fderiv_nearestPointProj_of_mem_range [IsManifold I 2 M]
    [CompactSpace M] [Nonempty M] {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 2 f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x))
    (hinj : Function.Injective f) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist (Set.range f)) (x : M) :
    fderiv ℝ (nearestPointProj (Set.range f)) (f x) =
      (immersionTangentSubspace I f x).starProjection :=
  (hasFDerivAt_nearestPointProj_of_le_federerReachEdist hf himm hinj hR hreach x).fderiv

end FooteAndAbsilMalick

section SecondOrderBounds

/-- For a nonempty compact subset $S \subseteq V$ of a proper pseudo-metric space and any
$\gamma \in \mathbb{R}$, $\{z \in V \mid d(z, S) \le \gamma\}$ is compact. -/
theorem isCompact_infDist_le {V : Type*} [PseudoMetricSpace V] [ProperSpace V] {S : Set V}
    (hS_ne : S.Nonempty) (hS : IsCompact S) (γ : ℝ) :
    IsCompact {z : V | infDist z S ≤ γ} := by
  rcases lt_or_ge γ 0 with hγ | hγ
  · have hemp : {z : V | infDist z S ≤ γ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦ not_le_of_gt hγ (infDist_nonneg.trans hz)
    rw [hemp]
    exact isCompact_empty
  · have heq : {z : V | infDist z S ≤ γ} = cthickening γ S := by
      ext z
      rw [Set.mem_ofPred_eq, mem_cthickening_iff,
        ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hS_ne) hγ, infDist]
    rw [heq]
    exact hS.cthickening

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

private lemma contDiffOn_two_nearestPointProj [IsManifold I 3 M] [CompactSpace M] [Nonempty M]
    {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 3 f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x))
    (hinj : Function.Injective f) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist (Set.range f)) :
    ContDiffOn ℝ 2 (nearestPointProj (Set.range f)) {z : V | infDist z (Set.range f) < R} := by
  have h3_eq : ((2 : WithTop ℕ∞) + 1) = 3 := by norm_num
  have hf' : ContMDiff I 𝓘(ℝ, V) ((2 : WithTop ℕ∞) + 1) f := h3_eq.symm ▸ hf
  have hM' : IsManifold I ((2 : WithTop ℕ∞) + 1) M := h3_eq.symm ▸ ‹IsManifold I 3 M›
  exact @contDiffOn_nearestPointProj_of_le_federerReachEdist _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (2 : ℕ∞ω) (by norm_num) hM' _ _ f hf' himm hinj R hR hreach

/-- For a compact $C^3$ embedded submanifold $f(M) \subseteq V$ of reach at least $R > 0$ and any
$\gamma < R$, the operator norm of the second derivative $D^2 \pi_{f(M)}$ is uniformly bounded on
the compact closed tube $\{z \in V \mid d(z, f(M)) \le \gamma\}$. -/
theorem exists_secondDeriv_bound_nearestPointProj [IsManifold I 3 M] [CompactSpace M] [Nonempty M]
    {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 3 f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x))
    (hinj : Function.Injective f) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist (Set.range f))
    {γ : ℝ} (hγR : γ < R) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ z ∈ {z : V | infDist z (Set.range f) ≤ γ},
      ‖fderiv ℝ (fderiv ℝ (nearestPointProj (Set.range f))) z‖ ≤ M₂ := by
  let S := Set.range f
  let P := nearestPointProj S
  let K : Set V := {z : V | infDist z S ≤ γ}
  by_cases hK_ne : K.Nonempty
  · have hK_comp : IsCompact K :=
      isCompact_infDist_le (Set.range_nonempty f) (isCompact_range hf.continuous) γ
    have hP_on := contDiffOn_two_nearestPointProj hf himm hinj hR hreach
    have hΩ_open : IsOpen {z : V | infDist z S < R} :=
      isOpen_lt (continuous_infDist_pt _) continuous_const
    have hcont : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ P) z‖) K := by
      intro z hz
      have hzΩ : z ∈ {z : V | infDist z S < R} := lt_of_le_of_lt hz hγR
      have hP_at : ContDiffAt ℝ 2 P z := hP_on.contDiffAt (hΩ_open.mem_nhds hzΩ)
      have hP1 : ContDiffAt ℝ 1 (fderiv ℝ P) z := hP_at.fderiv_right (m := 1) (by norm_num)
      exact (hP1.continuousAt_fderiv one_ne_zero).norm.continuousWithinAt
    obtain ⟨z₀, _, hz₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont
    exact ⟨‖fderiv ℝ (fderiv ℝ P) z₀‖, norm_nonneg _, fun z hz ↦ hz₀_max hz⟩
  · refine ⟨0, le_rfl, fun z hz ↦ False.elim (hK_ne ⟨z, hz⟩)⟩

/-- Local Lipschitz bound for the Fréchet derivative $D \pi_{f(M)}$ between points $p, q \in f(M)$
with $\|p - q\| \le \gamma < R$. -/
theorem norm_fderiv_nearestPointProj_sub_le_of_norm_le [IsManifold I 3 M] [CompactSpace M]
    [Nonempty M] {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 3 f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x))
    (hinj : Function.Injective f) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist (Set.range f))
    {γ M₂ : ℝ} (hγR : γ < R)
    (hM₂ : ∀ z ∈ {z : V | infDist z (Set.range f) ≤ γ},
      ‖fderiv ℝ (fderiv ℝ (nearestPointProj (Set.range f))) z‖ ≤ M₂)
    {p q : V} (hp : p ∈ Set.range f) (hq : q ∈ Set.range f) (hpq : ‖p - q‖ ≤ γ) :
    ‖fderiv ℝ (nearestPointProj (Set.range f)) p -
      fderiv ℝ (nearestPointProj (Set.range f)) q‖ ≤ M₂ * ‖p - q‖ := by
  let S := Set.range f
  let P := nearestPointProj S
  have hP_on := contDiffOn_two_nearestPointProj hf himm hinj hR hreach
  have hΩ_open : IsOpen {z : V | infDist z S < R} :=
    isOpen_lt (continuous_infDist_pt _) continuous_const
  have hseg : ∀ z ∈ segment ℝ p q, infDist z S ≤ γ := by
    intro z hz
    rw [segment_eq_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rcases le_total t (1 / 2) with ht_le | ht_ge
    · have hdist : dist ((1 - t) • p + t • q) p = t * ‖q - p‖ := by
        rw [dist_eq_norm, show (1 - t) • p + t • q - p = t • (q - p) by module,
          norm_smul, Real.norm_of_nonneg ht.1]
      calc infDist ((1 - t) • p + t • q) S
          ≤ dist ((1 - t) • p + t • q) p := infDist_le_dist_of_mem hp
        _ = t * ‖q - p‖ := hdist
        _ ≤ 1 * ‖q - p‖ := mul_le_mul_of_nonneg_right (ht_le.trans (by norm_num)) (norm_nonneg _)
        _ = ‖p - q‖ := by rw [one_mul, norm_sub_rev]
        _ ≤ γ := hpq
    · have hdist : dist ((1 - t) • p + t • q) q = (1 - t) * ‖p - q‖ := by
        rw [dist_eq_norm, show (1 - t) • p + t • q - q = (1 - t) • (p - q) by module,
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      calc infDist ((1 - t) • p + t • q) S
          ≤ dist ((1 - t) • p + t • q) q := infDist_le_dist_of_mem hq
        _ = (1 - t) * ‖p - q‖ := hdist
        _ ≤ 1 * ‖p - q‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          linarith [ht_ge]
        _ = ‖p - q‖ := one_mul _
        _ ≤ γ := hpq
  have hdiff : ∀ z ∈ segment ℝ p q, DifferentiableAt ℝ (fderiv ℝ P) z := by
    intro z hz
    have hzΩ : z ∈ {z : V | infDist z S < R} := (hseg z hz).trans_lt hγR
    exact ((hP_on.contDiffAt (hΩ_open.mem_nhds hzΩ)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hbound := (convex_segment p q).norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun z hz ↦ hM₂ z (hseg z hz)) (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  simpa only [norm_sub_rev] using hbound

/-- Global Lipschitz bound on $p \mapsto D \pi_{f(M)}(p)$ (equivalently on the tangent-space
orthogonal projections along $f(M)$) for a compact $C^3$ embedded submanifold. -/
theorem exists_lipschitz_fderiv_nearestPointProj_on_range [IsManifold I 3 M] [CompactSpace M]
    [Nonempty M] {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 3 f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x))
    (hinj : Function.Injective f) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist (Set.range f)) :
    ∃ L_P : ℝ, 0 ≤ L_P ∧ ∀ p ∈ Set.range f, ∀ q ∈ Set.range f,
      ‖fderiv ℝ (nearestPointProj (Set.range f)) p -
        fderiv ℝ (nearestPointProj (Set.range f)) q‖ ≤ L_P * ‖p - q‖ := by
  let γ : ℝ := R / 2
  have hγ_pos : 0 < γ := half_pos hR
  have hγR : γ < R := half_lt_self hR
  obtain ⟨M₂, hM₂_nonneg, hM₂⟩ :=
    exists_secondDeriv_bound_nearestPointProj hf himm hinj hR hreach hγR
  refine ⟨max M₂ (2 / γ), le_max_of_le_left hM₂_nonneg, fun p hp q hq ↦ ?_⟩
  by_cases hpq : ‖p - q‖ ≤ γ
  · exact (norm_fderiv_nearestPointProj_sub_le_of_norm_le hf himm hinj hR hreach hγR hM₂
      hp hq hpq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · push Not at hpq
    have hf₂ : ContMDiff I 𝓘(ℝ, V) 2 f := hf.of_le (by norm_num)
    have : IsManifold I 2 M := IsManifold.of_le (n := (3 : ℕ∞ω)) (by norm_num)
    obtain ⟨x₁, rfl⟩ := hp
    obtain ⟨x₂, rfl⟩ := hq
    have h1 : ‖fderiv ℝ (nearestPointProj (Set.range f)) (f x₁)‖ ≤ 1 := by
      rw [fderiv_nearestPointProj_of_mem_range hf₂ himm hinj hR hreach x₁]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa using (immersionTangentSubspace I f x₁).norm_starProjection_apply_le v
    have h2 : ‖fderiv ℝ (nearestPointProj (Set.range f)) (f x₂)‖ ≤ 1 := by
      rw [fderiv_nearestPointProj_of_mem_range hf₂ himm hinj hR hreach x₂]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa using (immersionTangentSubspace I f x₂).norm_starProjection_apply_le v
    have htri : ‖fderiv ℝ (nearestPointProj (Set.range f)) (f x₁) -
        fderiv ℝ (nearestPointProj (Set.range f)) (f x₂)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    have h2_le : 2 ≤ (2 / γ) * ‖f x₁ - f x₂‖ := by
      conv_lhs => rw [show (2 : ℝ) = (2 / γ) * γ by field_simp [hγ_pos.ne']]
      exact mul_le_mul_of_nonneg_left hpq.le (by positivity)
    exact htri.trans (h2_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-- Second-order Taylor remainder bound for $\pi_{f(M)}$ around $p \in f(M)$:
for $\|u\| \le \gamma < R$,
$\|\pi_{f(M)}(p + u) - p - D\pi_{f(M)}(p)(u)\| \le M_2 \|u\|^2$. -/
theorem norm_nearestPointProj_taylor_le [IsManifold I 3 M] [CompactSpace M] [Nonempty M]
    {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 3 f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x))
    (hinj : Function.Injective f) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist (Set.range f))
    {γ M₂ : ℝ} (hγR : γ < R)
    (hM₂ : ∀ z ∈ {z : V | infDist z (Set.range f) ≤ γ},
      ‖fderiv ℝ (fderiv ℝ (nearestPointProj (Set.range f))) z‖ ≤ M₂)
    {p : V} (hp : p ∈ Set.range f) {u : V} (hu : ‖u‖ ≤ γ) :
    ‖nearestPointProj (Set.range f) (p + u) - p -
      fderiv ℝ (nearestPointProj (Set.range f)) p u‖ ≤ M₂ * ‖u‖ ^ 2 := by
  let S := Set.range f
  let P := nearestPointProj S
  have hP_on := contDiffOn_two_nearestPointProj hf himm hinj hR hreach
  have hΩ_open : IsOpen {z : V | infDist z S < R} :=
    isOpen_lt (continuous_infDist_pt _) continuous_const
  let φ : ℝ → V := fun t ↦ P (p + t • u) - p - t • (fderiv ℝ P p u)
  have hφ0 : φ 0 = 0 := by
    have h0 : φ 0 = P p - p := by simp [φ]
    dsimp only [P, S] at h0
    rw [h0, nearestPointProj_of_mem hp, sub_self]
  have hφ1 : φ 1 = P (p + u) - p - fderiv ℝ P p u := by simp [φ]
  have hseg_sub : ∀ s ∈ Icc (0 : ℝ) 1, infDist (p + s • u) S ≤ γ := fun s hs ↦ by
    have hdist : dist (p + s • u) p = s * ‖u‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    calc infDist (p + s • u) S ≤ dist (p + s • u) p := infDist_le_dist_of_mem hp
      _ = s * ‖u‖ := hdist
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ = ‖u‖ := one_mul _
      _ ≤ γ := hu
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ ((fderiv ℝ P (p + t • u) - fderiv ℝ P p) u) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hmemΩ : p + t • u ∈ {z : V | infDist z S < R} := (hseg_sub t ht).trans_lt hγR
    have hP_at : DifferentiableAt ℝ P (p + t • u) :=
      (hP_on.contDiffAt (hΩ_open.mem_nhds hmemΩ)).differentiableAt (by norm_num)
    have hpt : HasDerivAt (fun s : ℝ ↦ p + s • u) u t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const u).const_add p
    have h1 : HasDerivAt (fun s : ℝ ↦ P (p + s • u)) (fderiv ℝ P (p + t • u) u) t :=
      hP_at.hasFDerivAt.comp_hasDerivAt t hpt
    have h2 : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ P p u) (fderiv ℝ P p u) t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (fderiv ℝ P p u)
    have hsub := ((h1.sub_const p).fun_sub h2).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    simpa [φ] using hsub
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖(fderiv ℝ P (p + t • u) - fderiv ℝ P p) u‖ ≤ M₂ * ‖u‖ ^ 2 := by
    intro t ht
    have hseg_pt : ∀ z ∈ segment ℝ p (p + t • u), infDist z S ≤ γ := by
      intro z hz
      rw [segment_eq_image] at hz
      obtain ⟨s, hs, hz_eq⟩ := hz
      have hz' : z = p + (s * t) • u := by
        rw [← hz_eq]
        dsimp only
        module
      rw [hz']
      have hst_le : s * t ≤ 1 :=
        (mul_le_mul hs.2 ht.2.le ht.1 zero_le_one).trans_eq (one_mul 1)
      exact hseg_sub (s * t) ⟨mul_nonneg hs.1 ht.1, hst_le⟩
    have hdiff_seg : ∀ z ∈ segment ℝ p (p + t • u), DifferentiableAt ℝ (fderiv ℝ P) z := by
      intro z hz
      have hzΩ : z ∈ {z : V | infDist z S < R} := (hseg_pt z hz).trans_lt hγR
      exact ((hP_on.contDiffAt (hΩ_open.mem_nhds hzΩ)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    have hp_mem : p ∈ {z : V | infDist z S ≤ γ} := by
      simpa using hseg_sub 0 ⟨le_rfl, zero_le_one⟩
    have hM₂_nonneg : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ p hp_mem)
    have hfderiv_diff : ‖fderiv ℝ P (p + t • u) - fderiv ℝ P p‖ ≤ M₂ * ‖u‖ := by
      have hmv := (convex_segment p (p + t • u)).norm_image_sub_le_of_norm_fderiv_le hdiff_seg
        (fun z hz ↦ hM₂ z (hseg_pt z hz)) (left_mem_segment ℝ p _) (right_mem_segment ℝ p _)
      have hnorm_tu : ‖p + t • u - p‖ ≤ ‖u‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
      exact hmv.trans (mul_le_mul_of_nonneg_left hnorm_tu hM₂_nonneg)
    calc ‖(fderiv ℝ P (p + t • u) - fderiv ℝ P p) u‖
        ≤ ‖fderiv ℝ P (p + t • u) - fderiv ℝ P p‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₂ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right hfderiv_diff (norm_nonneg _)
      _ = M₂ * ‖u‖ ^ 2 := by ring
  simpa only [hφ1, hφ0, sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound

/-- Global quadratic remainder bound for $\pi_{f(M)}$ around arbitrary $p \in f(M)$ and arbitrary
ambient perturbations $u \in V$:
$\|\pi_{f(M)}(p + u) - p - D\pi_{f(M)}(p)(u)\| \le Q \|u\|^2$. -/
theorem exists_quad_nearestPointProj_bound [IsManifold I 3 M] [CompactSpace M] [Nonempty M]
    {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 3 f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x))
    (hinj : Function.Injective f) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist (Set.range f)) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ p ∈ Set.range f, ∀ u : V,
      ‖nearestPointProj (Set.range f) (p + u) - p -
        fderiv ℝ (nearestPointProj (Set.range f)) p u‖ ≤ Q * ‖u‖ ^ 2 := by
  let γ : ℝ := R / 2
  have hγ_pos : 0 < γ := half_pos hR
  have hγR : γ < R := half_lt_self hR
  obtain ⟨M₂, hM₂_nonneg, hM₂⟩ :=
    exists_secondDeriv_bound_nearestPointProj hf himm hinj hR hreach hγR
  refine ⟨max M₂ (3 / γ), le_max_of_le_left hM₂_nonneg, fun p hp u ↦ ?_⟩
  by_cases hu : ‖u‖ ≤ γ
  · exact (norm_nearestPointProj_taylor_le hf himm hinj hR hreach hγR hM₂ hp hu).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · push Not at hu
    have hf₂ : ContMDiff I 𝓘(ℝ, V) 2 f := hf.of_le (by norm_num)
    have : IsManifold I 2 M := IsManifold.of_le (n := (3 : ℕ∞ω)) (by norm_num)
    have hclosed : IsClosed (Set.range f) := (isCompact_range hf.continuous).isClosed
    have hne : (Set.range f).Nonempty := Set.range_nonempty f
    have hproj_ne := metricProjSet_nonempty hne hclosed (p + u)
    have hdist_Pu : ‖nearestPointProj (Set.range f) (p + u) - (p + u)‖ ≤ ‖u‖ := by
      rw [norm_sub_rev, ← dist_eq_norm, dist_nearestPointProj hproj_ne]
      simpa [dist_eq_norm] using infDist_le_dist_of_mem (x := p + u) hp
    have hdist_p : ‖nearestPointProj (Set.range f) (p + u) - p‖ ≤ 2 * ‖u‖ := by
      calc ‖nearestPointProj (Set.range f) (p + u) - p‖
          = ‖(nearestPointProj (Set.range f) (p + u) - (p + u)) + u‖ := by congr 1; abel
        _ ≤ ‖nearestPointProj (Set.range f) (p + u) - (p + u)‖ + ‖u‖ := norm_add_le _ _
        _ ≤ ‖u‖ + ‖u‖ := add_le_add_left hdist_Pu _
        _ = 2 * ‖u‖ := by ring
    obtain ⟨x, rfl⟩ := hp
    have hderiv_le : ‖fderiv ℝ (nearestPointProj (Set.range f)) (f x) u‖ ≤ ‖u‖ := by
      rw [fderiv_nearestPointProj_of_mem_range hf₂ himm hinj hR hreach x]
      exact (immersionTangentSubspace I f x).norm_starProjection_apply_le u
    have htri : ‖nearestPointProj (Set.range f) (f x + u) - f x -
        fderiv ℝ (nearestPointProj (Set.range f)) (f x) u‖ ≤ 3 * ‖u‖ := by
      calc ‖nearestPointProj (Set.range f) (f x + u) - f x -
            fderiv ℝ (nearestPointProj (Set.range f)) (f x) u‖
          ≤ ‖nearestPointProj (Set.range f) (f x + u) - f x‖ +
              ‖fderiv ℝ (nearestPointProj (Set.range f)) (f x) u‖ := norm_sub_le _ _
        _ ≤ 2 * ‖u‖ + ‖u‖ := add_le_add hdist_p hderiv_le
        _ = 3 * ‖u‖ := by ring
    have h3_le : 3 * ‖u‖ ≤ (3 / γ) * ‖u‖ ^ 2 := by
      rw [show (3 / γ) * ‖u‖ ^ 2 = (3 * (‖u‖ / γ)) * ‖u‖ by ring]
      have h1_le : 1 ≤ ‖u‖ / γ := (one_le_div hγ_pos).mpr hu.le
      nlinarith [norm_nonneg u]
    exact htri.trans (h3_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

/-- Second-order extrinsic-mean stability bound: if $x_1, \dots, x_n \in f(M)$ ($n \ge 1$),
$\hat{x} = \frac{1}{n}\sum_i x_i$, and $\bar{x} = \pi_{f(M)}(\hat{x})$ satisfy
$d(\hat{x}, f(M)) \le \gamma < R$ and $\|x_i - \bar{x}\| \le \gamma$ for all $i$, then
$\|\bar{x} - \hat{x}\| \le \frac{M_2}{n} \sum_{i=1}^n \|x_i - \bar{x}\|^2$. -/
theorem norm_nearestPointProj_mean_sub_le [IsManifold I 3 M] [CompactSpace M] [Nonempty M]
    {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 3 f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x))
    (hinj : Function.Injective f) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist (Set.range f))
    {γ M₂ : ℝ} (hγR : γ < R)
    (hM₂ : ∀ z ∈ {z : V | infDist z (Set.range f) ≤ γ},
      ‖fderiv ℝ (fderiv ℝ (nearestPointProj (Set.range f))) z‖ ≤ M₂)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → V) (hx : ∀ i, x i ∈ Set.range f)
    (hinf : infDist ((n : ℝ)⁻¹ • ∑ i, x i) (Set.range f) ≤ γ)
    (hxi : ∀ i, ‖x i - nearestPointProj (Set.range f) ((n : ℝ)⁻¹ • ∑ i, x i)‖ ≤ γ) :
    ‖nearestPointProj (Set.range f) ((n : ℝ)⁻¹ • ∑ i, x i) - (n : ℝ)⁻¹ • ∑ i, x i‖ ≤
      M₂ * (∑ i, ‖x i - nearestPointProj (Set.range f) ((n : ℝ)⁻¹ • ∑ i, x i)‖ ^ 2) / n := by
  let S := Set.range f
  let P := nearestPointProj S
  let xHat : V := (n : ℝ)⁻¹ • ∑ i, x i
  let xBar : V := P xHat
  have hf₂ : ContMDiff I 𝓘(ℝ, V) 2 f := hf.of_le (by norm_num)
  have : IsManifold I 2 M := IsManifold.of_le (n := (3 : ℕ∞ω)) (by norm_num)
  have hemb : Topology.IsEmbedding f := (hf₂.continuous.isClosedEmbedding hinj).isEmbedding
  have hclosed : IsClosed S := (isCompact_range hf₂.continuous).isClosed
  have hne : S.Nonempty := Set.range_nonempty f
  have hxHat_unp : xHat ∈ unpSet S :=
    infDist_lt_subset_unpSet_of_le_federerReachEdist hne hclosed hreach (hinf.trans_lt hγR)
  have hxBar_proj : xBar ∈ metricProjSet S xHat :=
    nearestPointProj_mem_metricProjSet_of_mem_unpSet hxHat_unp
  obtain ⟨x₀, hx₀_eq⟩ := metricProjSet_subset _ _ hxBar_proj
  have hxBar_mem : xBar ∈ S := by rw [← hx₀_eq]; exact mem_range_self x₀
  have hcone : xHat - xBar ∈ TauCeti.normalSubspace I f x₀ := by
    rw [← SetLike.mem_coe, ← federerNormalCone_range hf₂ (himm x₀) hemb, hx₀_eq]
    exact sub_mem_federerNormalCone_of_mem_metricProjSet hxBar_proj
  have hfderiv_zero : fderiv ℝ P xBar (xHat - xBar) = 0 := by
    rw [← hx₀_eq] at hcone ⊢
    rw [fderiv_nearestPointProj_of_mem_range hf₂ himm hinj hR hreach x₀]
    rw [← orthogonal_immersionTangentSubspace] at hcone
    exact (Submodule.starProjection_apply_eq_zero_iff _).mpr hcone
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiff_sum : (n : ℝ)⁻¹ • ∑ i : Fin n, (x i - xBar) = xHat - xBar := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ n xBar, smul_sub, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  have hid : xHat - xBar = (n : ℝ)⁻¹ •
      ∑ i : Fin n, (P (xBar + (x i - xBar)) - xBar - fderiv ℝ P xBar (x i - xBar)) := by
    have hrew : ∀ i : Fin n, P (xBar + (x i - xBar)) - xBar - fderiv ℝ P xBar (x i - xBar) =
        (x i - xBar) - fderiv ℝ P xBar (x i - xBar) := fun i ↦ by
      dsimp only [P, S]
      rw [add_sub_cancel, nearestPointProj_of_mem (hx i)]
    simp_rw [hrew]
    rw [Finset.sum_sub_distrib, smul_sub, hdiff_sum, ← map_sum (fderiv ℝ P xBar),
      ← map_smul (fderiv ℝ P xBar), hdiff_sum, hfderiv_zero, sub_zero]
  rw [norm_sub_rev, hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hsum_le : ‖∑ i : Fin n, (P (xBar + (x i - xBar)) - xBar - fderiv ℝ P xBar (x i - xBar))‖ ≤
      M₂ * ∑ i : Fin n, ‖x i - xBar‖ ^ 2 := by
    calc ‖∑ i : Fin n, (P (xBar + (x i - xBar)) - xBar - fderiv ℝ P xBar (x i - xBar))‖
        ≤ ∑ i : Fin n, ‖P (xBar + (x i - xBar)) - xBar - fderiv ℝ P xBar (x i - xBar)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin n, M₂ * ‖x i - xBar‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            norm_nearestPointProj_taylor_le hf himm hinj hR hreach hγR hM₂ hxBar_mem (hxi i)
      _ = M₂ * ∑ i : Fin n, ‖x i - xBar‖ ^ 2 := (Finset.mul_sum _ _ _).symm
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (P (xBar + (x i - xBar)) - xBar - fderiv ℝ P xBar (x i - xBar))‖
      ≤ (n : ℝ)⁻¹ * (M₂ * ∑ i : Fin n, ‖x i - xBar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
    _ = M₂ * (∑ i : Fin n, ‖x i - xBar‖ ^ 2) / n := by ring

end SecondOrderBounds

end Metric
