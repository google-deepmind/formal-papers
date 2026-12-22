module

public import PaperLib.Dynamics.Complex.ClassK.Basic
public import PaperLib.Dynamics.Complex.SphereFatou
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Analysis.Complex.RiemannSurface.PowerMap

/-!
# Spherical Normality, Fatou/Julia Sets, and Fatou Components for Class $\mathbb{K}$ Maps

Foundational holomorphic dynamics for maps of class $\mathbb{K}$ on the Riemann sphere
`OnePoint ℂ` (building on `PaperLib.Dynamics.Complex.ClassK.Basic`):
1. Spherical equicontinuity (`Dynamics.IsNormalIterateOn`), Arzelà–Ascoli equivalence,
   `Dynamics.sphereFatouSet`, `Dynamics.sphereJuliaSet`, complete invariance on $E^c$, and repelling
   periodic points in $\mathcal{J}(f)$;
2. Fatou components, invariant Fatou component classification, relevant singular/postsingular sets,
   and concrete dynamical witnesses for $z \mapsto z^2$ and $z \mapsto \exp(z)$.

## Main declarations

* `Dynamics.riemannSphereEquiv`, `Dynamics.IsNormalIterateOn`,
  `Dynamics.IsNormalIterateOn.exists_tendstoLocallyUniformlyOn`,
  `Dynamics.isNormalIterateOn_of_subseq_tendstoLocallyUniformlyOn`,
  `Dynamics.sphereFatouSet`, `Dynamics.sphereJuliaSet`, `Dynamics.isOpen_sphereFatouSet`,
  `Dynamics.isClosed_sphereJuliaSet`, `Dynamics.isNormalIterateOn_sphereFatouSet`,
  `Dynamics.IsClassK.mem_sphereFatouSet_iff_apply_mem`,
  `Dynamics.IsClassK.mem_sphereJuliaSet_of_isPeriodicPt_of_one_lt_norm_mfderiv`
* `Dynamics.IsFatouComponent`, `Dynamics.IsInvariantFatouComponent`,
  `Dynamics.IsPeriodicFatouComponent`, `Dynamics.IsClassK.mapsTo_frontier_inter_compl`,
  `Dynamics.IsAttractingBasin`, `Dynamics.IsParabolicBasin`, `Dynamics.IsSiegelDisk`,
  `Dynamics.IsBakerDomain`, `Dynamics.relevantCriticalValues`,
  `Dynamics.relevantAsymptoticValues`, `Dynamics.relevantSingularValues`,
  `Dynamics.relevantPostsingularSet`
* `Dynamics.powSphere`, `Dynamics.sqSphere`, `Dynamics.expSphere`, `Dynamics.isClassK_sqSphere`,
  `Dynamics.isClassK_expSphere`, `Dynamics.isAttractingBasin_sqSphere_unitBall`,
  `Dynamics.sphere_unit_subset_sphereJuliaSet_sqSphere`

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric OnePoint Set Topology
open scoped Manifold OnePoint

private lemma isOpen_connectedComponentIn_onePoint {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    (x : OnePoint ℂ) : IsOpen (connectedComponentIn U x) := by
  have : LocallyConnectedSpace (OnePoint ℂ) := ChartedSpace.locallyConnectedSpace ℂ (OnePoint ℂ)
  exact hU.connectedComponentIn

/-! ### Spherical Normality, Fatou Set, and Julia Set -/

section SphereFatouJulia

namespace IsClassK

variable {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}

/-- **Backward invariance of `sphereFatouSet` on $E^c$**. -/
theorem mem_sphereFatouSet_of_apply_mem (hf : IsClassK E f) {z : OnePoint ℂ}
    (hz : z ∈ Eᶜ) (hfz : f z ∈ sphereFatouSet E f) : z ∈ sphereFatouSet E f := by
  let V : Set (OnePoint ℂ) := Eᶜ ∩ f ⁻¹' sphereFatouSet E f
  have hV_open : IsOpen V :=
    hf.continuousOn.isOpen_inter_preimage hf.isOpen_compl (isOpen_sphereFatouSet E f)
  have hN_F := isNormalIterateOn_sphereFatouSet E f
  refine subset_sphereFatouSet_of_isNormalIterateOn hV_open ⟨inter_subset_left, ?_, ?_⟩ ⟨hz, hfz⟩
  · intro n x hx
    cases n with
    | zero => exact hx.1
    | succ m => rw [Function.iterate_succ_apply]; exact hN_F.mapsTo_iterate m hx.2
  · intro x₀ hx₀ W hW
    have hf_cont : Tendsto f (𝓝[V] x₀) (𝓝[sphereFatouSet E f] (f x₀)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(hf.continuousAt hx₀.1).continuousWithinAt.mono inter_subset_left,
          mem_of_superset self_mem_nhdsWithin fun _ hx ↦ hx.2⟩
    have htail : ∀ᶠ x in 𝓝[V] x₀, ∀ m : ℕ,
        (riemannSphereEquiv (f^[m] (f x₀)), riemannSphereEquiv (f^[m] (f x))) ∈ W :=
      hf_cont.eventually (hN_F.equicontinuousOn (f x₀) hx₀.2 W hW)
    have hzero : ∀ᶠ x in 𝓝[V] x₀,
        (riemannSphereEquiv (f^[0] x₀), riemannSphereEquiv (f^[0] x)) ∈ W := by
      obtain ⟨ε, hε, hεW⟩ := Metric.mem_uniformity_dist.mp hW
      have hcont : ∀ᶠ x in 𝓝 x₀, dist (riemannSphereEquiv x) (riemannSphereEquiv x₀) < ε :=
        Metric.tendsto_nhds.mp riemannSphereEquiv.continuous.continuousAt.tendsto ε hε
      filter_upwards [mem_nhdsWithin_of_mem_nhds hcont] with x hx
      exact hεW (by simpa [dist_comm] using hx)
    filter_upwards [htail, hzero] with x hx_tail hx_zero n
    cases n with
    | zero => exact hx_zero
    | succ m => simpa [Function.iterate_succ_apply] using hx_tail m

/-- **Forward invariance of `sphereFatouSet`**: $f(\mathcal{F}(f)) \subseteq \mathcal{F}(f)$. -/
theorem mapsTo_sphereFatouSet (hf : IsClassK E f) :
    MapsTo f (sphereFatouSet E f) (sphereFatouSet E f) := by
  intro z hz
  let U : Set (OnePoint ℂ) := sphereFatouSet E f
  have hU_open : IsOpen U := isOpen_sphereFatouSet E f
  have hN := isNormalIterateOn_sphereFatouSet E f
  refine subset_sphereFatouSet_of_isNormalIterateOn (hf.isOpen_image hU_open hN.subset_compl)
    ⟨?_, ?_, ?_⟩ ⟨z, hz, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩; simpa using hN.mapsTo_iterate 1 hu
  · rintro n _ ⟨u, hu, rfl⟩; rw [← Function.iterate_succ_apply]; exact hN.mapsTo_iterate (n + 1) hu
  · rintro _ ⟨u₀, hu₀, rfl⟩ W₀ hW₀
    have heq_u₀ : ∀ᶠ u in 𝓝[U] u₀, ∀ n : ℕ,
        (riemannSphereEquiv (f^[n] u₀), riemannSphereEquiv (f^[n] u)) ∈ W₀ :=
      hN.equicontinuousOn u₀ hu₀ W₀ hW₀
    obtain ⟨V₀, hV₀_sub, hV₀_open, hu₀_V₀⟩ := _root_.mem_nhds_iff.mp
      (by rwa [hU_open.nhdsWithin_eq hu₀] at heq_u₀)
    have hfV₀_open : IsOpen (f '' (V₀ ∩ U)) :=
      hf.isOpen_image (hV₀_open.inter hU_open) (inter_subset_right.trans hN.subset_compl)
    refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
      (hfV₀_open.mem_nhds ⟨u₀, ⟨hu₀_V₀, hu₀⟩, rfl⟩) ?_)
    rintro _ ⟨u, hu, rfl⟩ n
    simpa [Function.iterate_succ_apply] using hV₀_sub hu.1 (n + 1)

/-- **Complete invariance of `sphereFatouSet` on $E^c$**. -/
theorem mem_sphereFatouSet_iff_apply_mem (hf : IsClassK E f) {z : OnePoint ℂ} (hz : z ∈ Eᶜ) :
    z ∈ sphereFatouSet E f ↔ f z ∈ sphereFatouSet E f :=
  ⟨fun h ↦ hf.mapsTo_sphereFatouSet h, fun h ↦ hf.mem_sphereFatouSet_of_apply_mem hz h⟩

/-- **Forward invariance of `sphereJuliaSet` on $E^c$**. -/
theorem mapsTo_sphereJuliaSet_inter_compl (hf : IsClassK E f) :
    MapsTo f (sphereJuliaSet E f ∩ Eᶜ) (sphereJuliaSet E f) :=
  fun _ ⟨hzJ, hzE⟩ hfzF ↦ hzJ (hf.mem_sphereFatouSet_of_apply_mem hzE hfzF)

/-- **Complete invariance of `sphereJuliaSet` on $E^c$**. -/
theorem mem_sphereJuliaSet_iff_apply_mem (hf : IsClassK E f) {z : OnePoint ℂ} (hz : z ∈ Eᶜ) :
    z ∈ sphereJuliaSet E f ↔ f z ∈ sphereJuliaSet E f := by
  simp [mem_sphereJuliaSet_iff, hf.mem_sphereFatouSet_iff_apply_mem hz]

/-- **Repelling periodic points lie in `sphereJuliaSet`**. -/
theorem mem_sphereJuliaSet_of_isPeriodicPt_of_one_lt_norm_mfderiv (hf : IsClassK E f) {p : ℕ}
    {z₀ : OnePoint ℂ} (hz₀ : z₀ ∈ iterateDom E f p) (hper : IsPeriodicPt f p z₀)
    (hrep : 1 < @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[p]) z₀ (1 : ℂ))) :
    z₀ ∈ sphereJuliaSet E f := by
  intro hz₀F
  let c := chartAt ℂ z₀; have hzc : z₀ ∈ c.source := mem_chart_source ℂ z₀
  have hN := isNormalIterateOn_sphereFatouSet E f
  have hcU_open : IsOpen (c '' (sphereFatouSet E f ∩ c.source)) :=
    c.isOpen_image_of_subset_source ((isOpen_sphereFatouSet E f).inter c.open_source)
      inter_subset_right
  obtain ⟨r, hr, hball_r⟩ := Metric.isOpen_iff.mp hcU_open (c z₀) ⟨z₀, ⟨hz₀F, hzc⟩, rfl⟩
  have hball_t : Metric.ball (c z₀) r ⊆ c.target := fun w hw ↦ by
    obtain ⟨u, ⟨_, huc⟩, rfl⟩ := hball_r hw; exact c.map_source huc
  have hsph_open : IsOpen (riemannSphereEquiv '' (c.symm '' Metric.ball (c z₀) r)) :=
    riemannSphereEquiv.isOpenMap _
      (c.symm.isOpen_image_of_subset_source Metric.isOpen_ball hball_t)
  obtain ⟨ε, hε, hball_ε⟩ := Metric.isOpen_iff.mp hsph_open (riemannSphereEquiv z₀)
    ⟨z₀, ⟨c z₀, Metric.mem_ball_self hr, c.left_inv hzc⟩, rfl⟩
  have heq : ∀ᶠ z in 𝓝 z₀, ∀ n : ℕ,
      dist (riemannSphereEquiv (f^[n] z₀)) (riemannSphereEquiv (f^[n] z)) < ε := by
    have h := hN.equicontinuousOn z₀ hz₀F _ (Metric.dist_mem_uniformity hε)
    rwa [(isOpen_sphereFatouSet E f).nhdsWithin_eq hz₀F] at h
  have hcs_tend : Tendsto c.symm (𝓝 (c z₀)) (𝓝 z₀) := by
    simpa [c.left_inv hzc] using (c.continuousAt_symm (c.map_source hzc)).tendsto
  have hδ_nhds : ∀ᶠ w in 𝓝 (c z₀), w ∈ c.target ∧ c.symm w ∈ sphereFatouSet E f ∩ c.source ∧
      (∀ n : ℕ,
        dist (riemannSphereEquiv (f^[n] z₀)) (riemannSphereEquiv (f^[n] (c.symm w))) < ε) :=
    inter_mem (c.open_target.mem_nhds (c.map_source hzc))
      (hcs_tend.eventually (inter_mem (inter_mem ((isOpen_sphereFatouSet E f).mem_nhds hz₀F)
        (c.open_source.mem_nhds hzc)) heq))
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.nhds_basis_ball.mem_iff.mp hδ_nhds
  have hpm : ∀ m : ℕ, f^[p * m] z₀ = z₀ := fun m ↦ by
    rw [Function.iterate_mul]; exact (Function.IsFixedPt.iterate hper m).eq
  have hret : ∀ (m : ℕ) {w : ℂ}, w ∈ Metric.ball (c z₀) δ →
      ∃ v ∈ sphereFatouSet E f ∩ c.source,
        c v ∈ Metric.ball (c z₀) r ∧ f^[p * m] (c.symm w) = v := fun m w hw ↦ by
    have hdist : dist (riemannSphereEquiv (f^[p * m] (c.symm w))) (riemannSphereEquiv z₀) < ε := by
      rw [dist_comm, ← hpm m]; exact (hδ_spec hw).2.2 (p * m)
    obtain ⟨_, ⟨u, hu, rfl⟩, hy_eq⟩ := hball_ε hdist
    obtain ⟨v, hv, rfl⟩ := hball_r hu
    exact ⟨v, hv, hu, (riemannSphereEquiv.injective hy_eq.symm).trans (c.left_inv hv.2)⟩
  let G : ℕ → ℂ → ℂ := fun m w ↦ c (f^[p * m] (c.symm w))
  have hG_maps : ∀ m : ℕ,
      MapsTo (G m) (Metric.ball (c z₀) δ) (Metric.closedBall (c z₀) r) := fun m w hw ↦ by
    obtain ⟨v, _, huv, hv_eq⟩ := hret m hw; simpa [G, hv_eq] using huv.le
  have hG_diff : ∀ m : ℕ, DifferentiableOn ℂ (G m) (Metric.ball (c z₀) δ) := fun m w hw ↦ by
    have hw_dom : c.symm w ∈ iterateDom E f (p * m) := fun j _ ↦
      hN.mapsTo_iterate j (hδ_spec hw).2.1.1
    have hfn_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[p * m]) (c.symm w) :=
      ((hf.mdifferentiableOn_iterate_iterateDom (p * m)) _ hw_dom).mdifferentiableAt
        ((hf.isOpen_iterateDom (p * m)).mem_nhds hw_dom)
    have hcs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm w :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ z₀) (hδ_spec hw).1
    obtain ⟨v, hv, _, hv_eq⟩ := hret m hw
    have hfv_src : f^[p * m] (c.symm w) ∈ c.source := hv_eq ▸ hv.2
    exact (mdifferentiableAt_iff_differentiableAt.mp ((mdifferentiableAt_atlas
      (chart_mem_atlas ℂ z₀) hfv_src).comp w (hfn_md.comp w hcs))).differentiableWithinAt
  have hG_schwarz : ∀ m : ℕ, ‖deriv (G m) (c z₀)‖ ≤ r / δ := fun m ↦ by
    have hG0 : G m (c z₀) = c z₀ := by simp [G, c.left_inv hzc, hpm m]
    have hG_maps' : MapsTo (G m) (Metric.ball (c z₀) δ) (Metric.closedBall (G m (c z₀)) r) := by
      rw [hG0]; exact hG_maps m
    simpa [hG0] using Complex.norm_deriv_le_div_of_mapsTo_ball (hG_diff m) hG_maps' hδ
  have hG1_deriv : deriv (G 1) (c z₀) = (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[p]) z₀ (1 : ℂ) : ℂ) := by
    have hmf := (((hf.mdifferentiableOn_iterate_iterateDom p) z₀ hz₀).mdifferentiableAt
      ((hf.isOpen_iterateDom p).mem_nhds hz₀)).mfderiv_abuse
    have hcp : chartAt ℂ (f^[p] z₀) = c := by rw [hper.eq]
    change deriv (fun w ↦ c (f^[p * 1] (c.symm w))) (c z₀) = _
    simp only [mul_one, hmf, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
      writtenInExtChartAt, extChartAt_coe, hcp]; rfl
  have hG_iter : ∀ m : ℕ, G m =ᶠ[𝓝 (c z₀)] (G 1)^[m] := fun m ↦ by
    induction m with
    | zero =>
      filter_upwards [c.open_target.mem_nhds (c.map_source hzc)] with w hw; simp [G, c.right_inv hw]
    | succ m ih =>
      have hG1_cont : ContinuousAt (G 1) (c z₀) :=
        ((hG_diff 1).differentiableAt (Metric.ball_mem_nhds (c z₀) hδ)).continuousAt
      have hG1_0 : G 1 (c z₀) = c z₀ := by simp [G, c.left_inv hzc, hper.eq]
      filter_upwards [hG1_cont.tendsto.eventually (by rw [hG1_0]; exact ih),
        Metric.ball_mem_nhds (c z₀) hδ] with w hw_ih hw_δ
      obtain ⟨v, hv, _, hv_eq⟩ := hret 1 hw_δ
      rw [Function.iterate_succ_apply, ← hw_ih]
      dsimp only [G]
      rw [hv_eq, c.left_inv hv.2, ← hv_eq, mul_one, Nat.mul_succ, Function.iterate_add_apply]
  have hG_deriv_pow : ∀ m : ℕ, deriv (G m) (c z₀) = (deriv (G 1) (c z₀)) ^ m := fun m ↦ by
    induction m with
    | zero => simpa using (hG_iter 0).deriv_eq
    | succ m ih =>
      have hm_eq : G (m + 1) =ᶠ[𝓝 (c z₀)] (G 1)^[m] ∘ G 1 :=
        (hG_iter (m + 1)).mono fun w hw ↦ by simpa [Function.iterate_succ] using hw
      have hG1_0 : G 1 (c z₀) = c z₀ := by simp [G, c.left_inv hzc, hper.eq]
      have hGm_diff : DifferentiableAt ℂ ((G 1)^[m]) (G 1 (c z₀)) := by
        rw [hG1_0, (hG_iter m).symm.differentiableAt_iff]
        exact (hG_diff m).differentiableAt (Metric.ball_mem_nhds (c z₀) hδ)
      rw [hm_eq.deriv_eq, deriv_comp _ hGm_diff
        ((hG_diff 1).differentiableAt (Metric.ball_mem_nhds (c z₀) hδ)),
        hG1_0, (hG_iter m).symm.deriv_eq, ih, pow_succ]
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (r / δ) (hG1_deriv ▸ hrep)
  exact hm.not_ge (by simpa [hG_deriv_pow m, norm_pow] using hG_schwarz m)

end IsClassK

end SphereFatouJulia

/-! ### Fatou Components, Classification, Relevant Singular Values, and Witnesses -/

section FatouComponents

/-- A **Fatou component** of $(E, f)$ is a connected component of `sphereFatouSet E f`. -/
def IsFatouComponent (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) : Prop :=
  ∃ z ∈ sphereFatouSet E f, U = connectedComponentIn (sphereFatouSet E f) z

theorem isFatouComponent_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) :
    IsFatouComponent E f U =
      (∃ z ∈ sphereFatouSet E f, U = connectedComponentIn (sphereFatouSet E f) z) := rfl

@[simp, grind =]
theorem isFatouComponent_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} :
    IsFatouComponent E f U ↔
      ∃ z ∈ sphereFatouSet E f, U = connectedComponentIn (sphereFatouSet E f) z := Iff.rfl

/-- An **invariant Fatou component** is a Fatou component $U$ satisfying $f(U) \subseteq U$. -/
def IsInvariantFatouComponent (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) : Prop :=
  IsFatouComponent E f U ∧ MapsTo f U U

theorem isInvariantFatouComponent_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) :
    IsInvariantFatouComponent E f U = (IsFatouComponent E f U ∧ MapsTo f U U) := rfl

@[simp, grind =]
theorem isInvariantFatouComponent_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} :
    IsInvariantFatouComponent E f U ↔ IsFatouComponent E f U ∧ MapsTo f U U := Iff.rfl

/-- A **$p$-periodic Fatou component** is a Fatou component $U$ with $p \ge 1$ and
$f^{[p]}(U) \subseteq U$. -/
def IsPeriodicFatouComponent (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) (p : ℕ) : Prop :=
  0 < p ∧ IsFatouComponent E f U ∧ MapsTo (f^[p]) U U

theorem isPeriodicFatouComponent_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) (p : ℕ) :
    IsPeriodicFatouComponent E f U p =
      (0 < p ∧ IsFatouComponent E f U ∧ MapsTo (f^[p]) U U) := rfl

@[simp, grind =]
theorem isPeriodicFatouComponent_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} {p : ℕ} :
    IsPeriodicFatouComponent E f U p ↔
      0 < p ∧ IsFatouComponent E f U ∧ MapsTo (f^[p]) U U := Iff.rfl

namespace IsFatouComponent

variable {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)}

theorem isOpen (hU : IsFatouComponent E f U) : IsOpen U := by
  obtain ⟨z, -, rfl⟩ := hU; exact isOpen_connectedComponentIn_onePoint (isOpen_sphereFatouSet E f) z

theorem nonempty (hU : IsFatouComponent E f U) : U.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := hU; exact ⟨z, mem_connectedComponentIn hz⟩

theorem isConnected (hU : IsFatouComponent E f U) : IsConnected U := by
  obtain ⟨z, hz, rfl⟩ := hU
  exact ⟨⟨z, mem_connectedComponentIn hz⟩, isPreconnected_connectedComponentIn⟩

theorem subset_sphereFatouSet (hU : IsFatouComponent E f U) : U ⊆ sphereFatouSet E f := by
  obtain ⟨z, -, rfl⟩ := hU; exact connectedComponentIn_subset _ _

theorem subset_compl (hU : IsFatouComponent E f U) : U ⊆ Eᶜ :=
  hU.subset_sphereFatouSet.trans (sphereFatouSet_subset_compl E f)

/-- The frontier of any Fatou component lies in `sphereJuliaSet E f`. -/
theorem frontier_subset_sphereJuliaSet (hU : IsFatouComponent E f U) :
    frontier U ⊆ sphereJuliaSet E f := by
  intro x hx hxF
  obtain ⟨z, _, rfl⟩ := hU
  have hU_open : IsOpen (connectedComponentIn (sphereFatouSet E f) z) :=
    isOpen_connectedComponentIn_onePoint (isOpen_sphereFatouSet E f) z
  obtain ⟨y, hyU, hyx⟩ := mem_closure_iff.mp hx.1 _
    (isOpen_connectedComponentIn_onePoint (isOpen_sphereFatouSet E f) x)
    (mem_connectedComponentIn hxF)
  have hxeq : connectedComponentIn (sphereFatouSet E f) x =
      connectedComponentIn (sphereFatouSet E f) z := by
    rw [connectedComponentIn_eq hyx, connectedComponentIn_eq hyU]
  exact hx.2 (hU_open.interior_eq.symm ▸ (hxeq ▸ mem_connectedComponentIn hxF))

end IsFatouComponent

theorem IsInvariantFatouComponent.isPeriodicFatouComponent_one {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)}
    (hU : IsInvariantFatouComponent E f U) : IsPeriodicFatouComponent E f U 1 :=
  ⟨Nat.one_pos, hU.1, by simpa using hU.2⟩

/-- **Boundary invariance for invariant Fatou components**: $f(\partial U \cap E^c) \subseteq
\partial U$. -/
theorem IsClassK.mapsTo_frontier_inter_compl {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} (hf : IsClassK E f) (hU : IsInvariantFatouComponent E f U) :
    MapsTo f (frontier U ∩ Eᶜ) (frontier U) := by
  intro x ⟨hx_fr, hxE⟩
  refine ⟨?_, fun hfx_int ↦ ?_⟩
  · rw [mem_closure_iff_nhds]; intro V hV
    obtain ⟨y, hy_pre, hyU⟩ := mem_closure_iff_nhds.mp hx_fr.1 (f ⁻¹' V)
      ((hf.continuousAt hxE).preimage_mem_nhds hV)
    exact ⟨f y, hy_pre, hU.2 hyU⟩
  · exact hU.1.frontier_subset_sphereJuliaSet hx_fr (hf.mem_sphereFatouSet_of_apply_mem hxE
      (hU.1.subset_sphereFatouSet (interior_subset hfx_int)))

/-! #### Classification of Invariant Fatou Components -/

/-- An invariant Fatou component $U$ is an **attracting basin** if it contains an attracting fixed
point $z_0 \in U$ ($\lVert Df(z_0)(1) \rVert < 1$) attracting all orbits in $U$. -/
def IsAttractingBasin (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) : Prop :=
  IsInvariantFatouComponent E f U ∧
    ∃ z₀ ∈ U, f z₀ = z₀ ∧ @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) f z₀ (1 : ℂ)) < 1 ∧
      ∀ z ∈ U, Tendsto (fun n ↦ f^[n] z) atTop (𝓝 z₀)

/-- An invariant Fatou component $U$ is a **parabolic basin** if a boundary fixed point
$z_0 \in \partial U \cap E^c$ attracts all orbits in $U$. -/
def IsParabolicBasin (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) : Prop :=
  IsInvariantFatouComponent E f U ∧
    ∃ z₀ ∈ frontier U ∩ Eᶜ, f z₀ = z₀ ∧ ∀ z ∈ U, Tendsto (fun n ↦ f^[n] z) atTop (𝓝 z₀)

/-- An invariant Fatou component $U$ is a **Siegel disk** if $f|_U$ is holomorphically conjugate
on $\mathbb{D}$ to an irrational rotation $w \mapsto \mathrm{e}^{2\pi\mathrm{i}\theta} w$. -/
def IsSiegelDisk (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) : Prop :=
  IsInvariantFatouComponent E f U ∧
    ∃ (φ : ℂ → OnePoint ℂ) (θ : ℝ), Irrational θ ∧ BijOn φ (Metric.ball 0 1) U ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1) ∧
      ∀ w ∈ Metric.ball 0 1, f (φ w) = φ (Complex.exp (2 * Real.pi * θ * Complex.I) * w)

/-- An invariant Fatou component $U$ is a **Baker domain** if a singularity boundary point
$z_0 \in \partial U \cap E$ attracts all orbits in $U$. -/
def IsBakerDomain (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) : Prop :=
  IsInvariantFatouComponent E f U ∧
    ∃ z₀ ∈ frontier U ∩ E, ∀ z ∈ U, Tendsto (fun n ↦ f^[n] z) atTop (𝓝 z₀)

theorem isAttractingBasin_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) :
    IsAttractingBasin E f U = (IsInvariantFatouComponent E f U ∧
      ∃ z₀ ∈ U, f z₀ = z₀ ∧ @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) f z₀ (1 : ℂ)) < 1 ∧
        ∀ z ∈ U, Tendsto (fun n ↦ f^[n] z) atTop (𝓝 z₀)) := rfl

theorem isParabolicBasin_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) :
    IsParabolicBasin E f U = (IsInvariantFatouComponent E f U ∧
      ∃ z₀ ∈ frontier U ∩ Eᶜ, f z₀ = z₀ ∧
        ∀ z ∈ U, Tendsto (fun n ↦ f^[n] z) atTop (𝓝 z₀)) := rfl

theorem isSiegelDisk_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) :
    IsSiegelDisk E f U = (IsInvariantFatouComponent E f U ∧
      ∃ (φ : ℂ → OnePoint ℂ) (θ : ℝ), Irrational θ ∧ BijOn φ (Metric.ball 0 1) U ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1) ∧ ∀ w ∈ Metric.ball 0 1,
          f (φ w) = φ (Complex.exp (2 * Real.pi * θ * Complex.I) * w)) := rfl

theorem isBakerDomain_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) :
    IsBakerDomain E f U = (IsInvariantFatouComponent E f U ∧
      ∃ z₀ ∈ frontier U ∩ E, ∀ z ∈ U, Tendsto (fun n ↦ f^[n] z) atTop (𝓝 z₀)) := rfl

@[simp, grind =]
theorem isAttractingBasin_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} :
    IsAttractingBasin E f U ↔ IsInvariantFatouComponent E f U ∧
      ∃ z₀ ∈ U, f z₀ = z₀ ∧ @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) f z₀ (1 : ℂ)) < 1 ∧
        ∀ z ∈ U, Tendsto (fun n ↦ f^[n] z) atTop (𝓝 z₀) := Iff.rfl

@[simp, grind =]
theorem isParabolicBasin_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} :
    IsParabolicBasin E f U ↔ IsInvariantFatouComponent E f U ∧
      ∃ z₀ ∈ frontier U ∩ Eᶜ, f z₀ = z₀ ∧
        ∀ z ∈ U, Tendsto (fun n ↦ f^[n] z) atTop (𝓝 z₀) := Iff.rfl

@[simp, grind =]
theorem isSiegelDisk_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} :
    IsSiegelDisk E f U ↔ IsInvariantFatouComponent E f U ∧
      ∃ (φ : ℂ → OnePoint ℂ) (θ : ℝ), Irrational θ ∧ BijOn φ (Metric.ball 0 1) U ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1) ∧ ∀ w ∈ Metric.ball 0 1,
          f (φ w) = φ (Complex.exp (2 * Real.pi * θ * Complex.I) * w) := Iff.rfl

@[simp, grind =]
theorem isBakerDomain_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} :
    IsBakerDomain E f U ↔ IsInvariantFatouComponent E f U ∧
      ∃ z₀ ∈ frontier U ∩ E, ∀ z ∈ U, Tendsto (fun n ↦ f^[n] z) atTop (𝓝 z₀) := Iff.rfl

private lemma not_mem_frontier_of_mem_open {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    {z : OnePoint ℂ} (hz : z ∈ U) : z ∉ frontier U :=
  fun h ↦ h.2 (hU.interior_eq.symm ▸ hz)

private lemma siegel_center_fixed {f : OnePoint ℂ → OnePoint ℂ} {φ : ℂ → OnePoint ℂ} {θ : ℝ}
    (hconj : ∀ w ∈ Metric.ball 0 1, f (φ w) = φ (Complex.exp (2 * Real.pi * θ * Complex.I) * w))
    (n : ℕ) : f^[n] (φ 0) = φ 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hconj 0 (Metric.mem_ball_self zero_lt_one),
      mul_zero]

/-- An attracting basin cannot be a parabolic basin. -/
theorem IsAttractingBasin.not_isParabolicBasin {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} (hA : IsAttractingBasin E f U) :
    ¬ IsParabolicBasin E f U := by
  rintro ⟨-, z₁, hz₁_fr, -, hlim₁⟩; obtain ⟨z₀, hz₀U, -, -, hlim₀⟩ := hA.2
  exact not_mem_frontier_of_mem_open hA.1.1.isOpen hz₀U
    ((tendsto_nhds_unique (hlim₀ z₀ hz₀U) (hlim₁ z₀ hz₀U)) ▸ hz₁_fr.1)

/-- An attracting basin cannot be a Baker domain. -/
theorem IsAttractingBasin.not_isBakerDomain {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} (hA : IsAttractingBasin E f U) :
    ¬ IsBakerDomain E f U := by
  rintro ⟨-, z₁, hz₁_fr, hlim₁⟩; obtain ⟨z₀, hz₀U, -, -, hlim₀⟩ := hA.2
  exact not_mem_frontier_of_mem_open hA.1.1.isOpen hz₀U
    ((tendsto_nhds_unique (hlim₀ z₀ hz₀U) (hlim₁ z₀ hz₀U)) ▸ hz₁_fr.1)

/-- A parabolic basin cannot be a Baker domain. -/
theorem IsParabolicBasin.not_isBakerDomain {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} (hP : IsParabolicBasin E f U) :
    ¬ IsBakerDomain E f U := by
  rintro ⟨-, z₁, hz₁_E, hlim₁⟩; obtain ⟨z₀, hz₀_Ec, -, hlim₀⟩ := hP.2
  obtain ⟨u, hu⟩ := hP.1.1.nonempty
  exact hz₀_Ec.2 ((tendsto_nhds_unique (hlim₀ u hu) (hlim₁ u hu)) ▸ hz₁_E.2)

private lemma siegel_no_boundary_limit {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} (hS : IsSiegelDisk E f U) {z₀ : OnePoint ℂ}
    (hz₀_fr : z₀ ∈ frontier U) (hlim : ∀ z ∈ U, Tendsto (fun n ↦ f^[n] z) atTop (𝓝 z₀)) :
    False := by
  obtain ⟨φ, θ, _, hbij, _, hconj⟩ := hS.2
  have h0U : φ 0 ∈ U := hbij.mapsTo (Metric.mem_ball_self zero_lt_one)
  have hconst : Tendsto (fun n ↦ f^[n] (φ 0)) atTop (𝓝 (φ 0)) := by
    simp [siegel_center_fixed hconj]
  exact not_mem_frontier_of_mem_open hS.1.1.isOpen h0U
    ((tendsto_nhds_unique hconst (hlim (φ 0) h0U)) ▸ hz₀_fr)

/-- A Siegel disk cannot be an attracting basin. -/
theorem IsSiegelDisk.not_isAttractingBasin {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} (hS : IsSiegelDisk E f U) :
    ¬ IsAttractingBasin E f U := by
  rintro ⟨-, z₀, -, -, -, hlim⟩
  obtain ⟨φ, θ, -, hbij, hmd, hconj⟩ := hS.2
  have hconst : Tendsto (fun n ↦ f^[n] (φ 0)) atTop (𝓝 (φ 0)) := by
    simp [siegel_center_fixed hconj]
  have hz₀_eq : z₀ = φ 0 := tendsto_nhds_unique
    (hlim (φ 0) (hbij.mapsTo (Metric.mem_ball_self zero_lt_one))) hconst
  let lam : ℂ := Complex.exp (2 * Real.pi * θ * Complex.I)
  have hlam : ‖lam‖ = 1 := by
    simpa [lam, mul_assoc] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ)
  let w₀ : ℂ := (1 / 2 : ℝ)
  have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) 1 := by norm_num [w₀]
  have hrot : ∀ n : ℕ, f^[n] (φ w₀) = φ (lam ^ n * w₀) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hwn : lam ^ n * w₀ ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [Metric.mem_ball, dist_zero_right, hlam, w₀] using (by norm_num : (1 / 2 : ℝ) < 1)
      rw [Function.iterate_succ_apply', ih, hconj _ hwn]
      congr 1; simp only [lam, pow_succ]; ring
  let K : Set (OnePoint ℂ) := φ '' Metric.sphere (0 : ℂ) (1 / 2)
  have hK_cl : IsClosed K := ((isCompact_sphere (0 : ℂ) (1 / 2)).image_of_continuousOn
    (hmd.continuousOn.mono fun w hw ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right, hw]; norm_num)).isClosed
  obtain ⟨u, hu_sph, hu_eq⟩ := hK_cl.mem_of_tendsto
    (hz₀_eq ▸ hlim (φ w₀) (hbij.mapsTo hw₀_ball)) (Eventually.of_forall fun n ↦ by
      rw [hrot n]; refine ⟨lam ^ n * w₀, ?_, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_mul, norm_pow, hlam, one_pow, one_mul]
      norm_num [w₀])
  have hu0 : u = 0 := hbij.injOn (by
    rw [Metric.mem_sphere, dist_zero_right] at hu_sph
    rw [Metric.mem_ball, dist_zero_right, hu_sph]; norm_num)
    (Metric.mem_ball_self zero_lt_one) hu_eq
  rw [hu0, Metric.mem_sphere, dist_self] at hu_sph; norm_num at hu_sph

/-- A Siegel disk cannot be a parabolic basin. -/
theorem IsSiegelDisk.not_isParabolicBasin {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} (hS : IsSiegelDisk E f U) :
    ¬ IsParabolicBasin E f U :=
  fun ⟨_, _, hz₀, _, hlim⟩ ↦ siegel_no_boundary_limit hS hz₀.1 hlim

/-- A Siegel disk cannot be a Baker domain. -/
theorem IsSiegelDisk.not_isBakerDomain {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} (hS : IsSiegelDisk E f U) :
    ¬ IsBakerDomain E f U :=
  fun ⟨_, _, hz₀, hlim⟩ ↦ siegel_no_boundary_limit hS hz₀.1 hlim

/-! #### Relevant Singular Values and Postsingular Set -/

/-- **Relevant critical values** $CV(f, U)$ for $f|_U$. -/
noncomputable def relevantCriticalValues (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) : Set (OnePoint ℂ) :=
  {v | v ∈ U ∧ ∃ z ∈ U ∩ Eᶜ, mfderiv 𝓘(ℂ) 𝓘(ℂ) f z = 0 ∧ f z = v}

/-- **Relevant asymptotic values** $AV(f, U)$ for $f|_U$. -/
noncomputable def relevantAsymptoticValues (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) : Set (OnePoint ℂ) :=
  {v | v ∈ U ∧ ∃ (γ : ℝ → OnePoint ℂ), ContinuousOn γ (Set.Ici 0) ∧
    (∀ t ≥ 0, γ t ∈ U ∩ Eᶜ) ∧ (∃ e ∈ E, Tendsto γ atTop (𝓝 e)) ∧
    Tendsto (f ∘ γ) atTop (𝓝 v)}

/-- **Relevant singular values** $SV(f, U) := \overline{CV(f, U) \cup AV(f, U)} \cap U$. -/
noncomputable def relevantSingularValues (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) : Set (OnePoint ℂ) :=
  closure (relevantCriticalValues E f U ∪ relevantAsymptoticValues E f U) ∩ U

/-- **Relevant postsingular set** $P(f, U)$. -/
noncomputable def relevantPostsingularSet (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) : Set (OnePoint ℂ) :=
  closure (⋃ v ∈ relevantSingularValues E f U, ⋃ n : ℕ, {f^[n] v}) ∩ U

theorem relevantCriticalValues_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) :
    relevantCriticalValues E f U =
      {v | v ∈ U ∧ ∃ z ∈ U ∩ Eᶜ, mfderiv 𝓘(ℂ) 𝓘(ℂ) f z = 0 ∧ f z = v} := rfl

theorem relevantAsymptoticValues_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) :
    relevantAsymptoticValues E f U =
      {v | v ∈ U ∧ ∃ (γ : ℝ → OnePoint ℂ), ContinuousOn γ (Set.Ici 0) ∧
        (∀ t ≥ 0, γ t ∈ U ∩ Eᶜ) ∧ (∃ e ∈ E, Tendsto γ atTop (𝓝 e)) ∧
        Tendsto (f ∘ γ) atTop (𝓝 v)} := rfl

theorem relevantSingularValues_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) :
    relevantSingularValues E f U =
      closure (relevantCriticalValues E f U ∪ relevantAsymptoticValues E f U) ∩ U := rfl

theorem relevantPostsingularSet_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) :
    relevantPostsingularSet E f U =
      closure (⋃ v ∈ relevantSingularValues E f U, ⋃ n : ℕ, {f^[n] v}) ∩ U := rfl

@[simp, grind =]
theorem mem_relevantCriticalValues_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} {v : OnePoint ℂ} :
    v ∈ relevantCriticalValues E f U ↔
      v ∈ U ∧ ∃ z ∈ U ∩ Eᶜ, mfderiv 𝓘(ℂ) 𝓘(ℂ) f z = 0 ∧ f z = v := Iff.rfl

@[simp, grind =]
theorem mem_relevantAsymptoticValues_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} {v : OnePoint ℂ} :
    v ∈ relevantAsymptoticValues E f U ↔
      v ∈ U ∧ ∃ (γ : ℝ → OnePoint ℂ), ContinuousOn γ (Set.Ici 0) ∧
        (∀ t ≥ 0, γ t ∈ U ∩ Eᶜ) ∧ (∃ e ∈ E, Tendsto γ atTop (𝓝 e)) ∧
        Tendsto (f ∘ γ) atTop (𝓝 v) := Iff.rfl

@[simp, grind =]
theorem mem_relevantSingularValues_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} {v : OnePoint ℂ} :
    v ∈ relevantSingularValues E f U ↔
      v ∈ closure (relevantCriticalValues E f U ∪ relevantAsymptoticValues E f U) ∧
        v ∈ U := Iff.rfl

@[simp, grind =]
theorem mem_relevantPostsingularSet_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} {v : OnePoint ℂ} :
    v ∈ relevantPostsingularSet E f U ↔
      v ∈ closure (⋃ w ∈ relevantSingularValues E f U, ⋃ n : ℕ, {f^[n] w}) ∧
        v ∈ U := Iff.rfl

@[simp]
theorem relevantAsymptoticValues_empty (f : OnePoint ℂ → OnePoint ℂ) (U : Set (OnePoint ℂ)) :
    relevantAsymptoticValues ∅ f U = ∅ := by
  ext; simp

theorem relevantSingularValues_subset_relevantPostsingularSet (E : Set (OnePoint ℂ))
    (f : OnePoint ℂ → OnePoint ℂ) (U : Set (OnePoint ℂ)) :
    relevantSingularValues E f U ⊆ relevantPostsingularSet E f U := fun _ hv ↦
  ⟨subset_closure (mem_biUnion hv (mem_iUnion.mpr ⟨0, rfl⟩)), hv.2⟩

end FatouComponents

/-! ### Concrete Dynamical Witnesses -/

section DynamicalWitnesses

/-- The power map $z \mapsto z^d$ extended to `OnePoint ℂ` by $\infty \mapsto \infty$. -/
def powSphere (d : ℕ) : OnePoint ℂ → OnePoint ℂ := onePointExtend (· ^ d)

/-- The squaring map $z \mapsto z^2$ on `OnePoint ℂ`. -/
def sqSphere : OnePoint ℂ → OnePoint ℂ := powSphere 2

/-- The exponential map $z \mapsto \exp(z)$ extended to `OnePoint ℂ` by $\infty \mapsto \infty$. -/
noncomputable def expSphere : OnePoint ℂ → OnePoint ℂ := onePointExtend Complex.exp

@[simp]
theorem powSphere_coe (d : ℕ) (z : ℂ) :
    powSphere d (z : OnePoint ℂ) = ((z ^ d : ℂ) : OnePoint ℂ) := rfl

@[simp] theorem powSphere_infty (d : ℕ) : powSphere d ∞ = ∞ := rfl

@[simp]
theorem sqSphere_coe (z : ℂ) : sqSphere (z : OnePoint ℂ) = ((z ^ 2 : ℂ) : OnePoint ℂ) := rfl

@[simp] theorem sqSphere_infty : sqSphere ∞ = ∞ := rfl

@[simp]
theorem expSphere_coe (z : ℂ) : expSphere (z : OnePoint ℂ) = (Complex.exp z : OnePoint ℂ) := rfl

@[simp] theorem expSphere_infty : expSphere ∞ = ∞ := rfl

/-- For $d \ge 1$, `Dynamics.powSphere d` is holomorphic on all of `OnePoint ℂ`. -/
theorem mdifferentiable_powSphere {d : ℕ} (hd : 1 ≤ d) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (powSphere d) := by
  have heq : powSphere d = OnePoint.map (fun z : ℂ ↦ z ^ d) := by
    funext x; cases x <;> rfl
  rw [heq]
  exact TauCeti.RiemannSurface.mdifferentiable_onePointMap_pow (by omega)

/-- For $d \ge 1$, `Dynamics.powSphere d` belongs to class $\mathbb{K}$ with $E = \emptyset$. -/
theorem isClassK_powSphere {d : ℕ} (hd : 1 ≤ d) : IsClassK ∅ (powSphere d) :=
  isClassK_empty_of_mdifferentiable_of_ne (mdifferentiable_powSphere hd)
    (x₁ := ((0 : ℂ) : OnePoint ℂ)) (x₂ := ∞) (by simp [OnePoint.coe_ne_infty])

/-- `Dynamics.sqSphere` ($z \mapsto z^2$) belongs to class $\mathbb{K}$ with $E = \emptyset$. -/
theorem isClassK_sqSphere : IsClassK ∅ sqSphere := isClassK_powSphere (by omega)

/-- `Dynamics.expSphere` belongs to class $\mathbb{K}$ with singularity set $\{\infty\}$. -/
theorem isClassK_expSphere : IsClassK {(∞ : OnePoint ℂ)} expSphere :=
  isClassK_onePointExtend_of_isTranscendentalEntire Complex.isTranscendentalEntire_exp

/-- $\infty$ lies in the spherical Julia set of `Dynamics.expSphere`. -/
theorem infty_mem_sphereJuliaSet_expSphere : ∞ ∈ sphereJuliaSet {(∞ : OnePoint ℂ)} expSphere :=
  singularitySet_subset_sphereJuliaSet _ _ (mem_singleton ∞)

private lemma sqSphere_iterate_coe (n : ℕ) (z : ℂ) :
    sqSphere^[n] (z : OnePoint ℂ) = ((z ^ (2 ^ n) : ℂ) : OnePoint ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, sqSphere_coe, ← pow_mul, pow_succ]

private lemma tendsto_pow_two_atTop : Tendsto (fun n : ℕ ↦ 2 ^ n) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ (Nat.lt_pow_self Nat.one_lt_two).le) tendsto_id

private lemma isNormalIterateOn_ball_sqSphere {r : ℝ} (hr : r < 1) :
    IsNormalIterateOn ∅ sqSphere (OnePoint.some '' Metric.ball (0 : ℂ) r) := by
  refine ⟨compl_empty.symm ▸ subset_univ _, fun _ ↦ compl_empty.symm ▸ mapsTo_univ _ _,
    fun x₀ hx₀ W hW ↦ ?_⟩
  rcases hx₀ with ⟨z₀, hz₀, rfl⟩
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_uniformity_dist.mp hW
  by_cases hr0 : r ≤ 0
  · exact absurd (hz₀.trans_le hr0) (by simp [dist_zero_right])
  have hrpos : 0 < r := not_le.mp hr0
  have hcont0 : ContinuousAt (fun z : ℂ ↦ riemannSphereEquiv (z : OnePoint ℂ)) 0 :=
    riemannSphereEquiv.continuous.continuousAt.comp OnePoint.continuous_coe.continuousAt
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hcont0 (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hrpos.le hr).comp tendsto_pow_two_atTop) η hη
  have hfin : ∀ᶠ x in 𝓝[OnePoint.some '' Metric.ball (0 : ℂ) r] (z₀ : OnePoint ℂ),
      ∀ m ∈ Finset.range N,
        dist (riemannSphereEquiv (sqSphere^[m] (z₀ : OnePoint ℂ)))
          (riemannSphereEquiv (sqSphere^[m] x)) < ε := by
    have hcont_m : ∀ m : ℕ, ContinuousAt (fun x : OnePoint ℂ ↦
        dist (riemannSphereEquiv (sqSphere^[m] (z₀ : OnePoint ℂ)))
          (riemannSphereEquiv (sqSphere^[m] x))) z₀ := fun m ↦
      continuousAt_const.dist (riemannSphereEquiv.continuous.continuousAt.comp
        ((mdifferentiable_powSphere (d := 2) (by omega)).continuous.iterate m).continuousAt)
    exact mem_nhdsWithin_of_mem_nhds ((Filter.eventually_all_finset (Finset.range N)).mpr
      fun m _ ↦ by
        have hcont_m_tend : Tendsto (fun x : OnePoint ℂ ↦
            dist (riemannSphereEquiv (sqSphere^[m] (z₀ : OnePoint ℂ)))
              (riemannSphereEquiv (sqSphere^[m] x))) (𝓝 (z₀ : OnePoint ℂ)) (𝓝 0) := by
          simpa using (hcont_m m).tendsto
        simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using
          Metric.tendsto_nhds.mp hcont_m_tend ε hε)
  filter_upwards [hfin, self_mem_nhdsWithin] with x hx_fin hx_mem n
  refine hεW ?_
  by_cases hn : n < N
  · exact hx_fin n (Finset.mem_range.mpr hn)
  · obtain ⟨z, hz, rfl⟩ := hx_mem
    have hN_n : r ^ (2 ^ n) < η := by
      simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg hrpos.le _), abs_of_nonneg hrpos.le] using
        hN n (not_lt.mp hn)
    have hpt : ∀ w ∈ Metric.ball (0 : ℂ) r,
        dist (riemannSphereEquiv (sqSphere^[n] (w : OnePoint ℂ)))
          (riemannSphereEquiv ((0 : ℂ) : OnePoint ℂ)) < ε / 2 := fun w hw ↦ by
      rw [sqSphere_iterate_coe]
      refine hη_ball ?_
      rw [Metric.mem_ball, dist_zero_right] at hw
      simpa [dist_zero_right, norm_pow] using
        lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg w) hw.le (2 ^ n)) hN_n
    calc dist (riemannSphereEquiv (sqSphere^[n] (z₀ : OnePoint ℂ)))
          (riemannSphereEquiv (sqSphere^[n] (z : OnePoint ℂ)))
        ≤ dist (riemannSphereEquiv (sqSphere^[n] (z₀ : OnePoint ℂ)))
            (riemannSphereEquiv ((0 : ℂ) : OnePoint ℂ)) +
          dist (riemannSphereEquiv ((0 : ℂ) : OnePoint ℂ))
            (riemannSphereEquiv (sqSphere^[n] (z : OnePoint ℂ))) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          rw [dist_comm (riemannSphereEquiv ((0 : ℂ) : OnePoint ℂ))]
          exact add_lt_add (hpt z₀ hz₀) (hpt z hz)
      _ = ε := add_halves ε

/-- The open unit disc lies in `Dynamics.sphereFatouSet ∅ sqSphere`. -/
theorem ball_unit_subset_sphereFatouSet_sqSphere :
    OnePoint.some '' Metric.ball (0 : ℂ) 1 ⊆ sphereFatouSet ∅ sqSphere := by
  rintro _ ⟨z, hz, rfl⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  let r : ℝ := (‖z‖ + 1) / 2
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  exact subset_sphereFatouSet_of_isNormalIterateOn
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)
    (isNormalIterateOn_ball_sqSphere hr1) ⟨z, by rwa [Metric.mem_ball, dist_zero_right], rfl⟩

/-- The unit circle lies in `Dynamics.sphereJuliaSet ∅ sqSphere`. -/
theorem sphere_unit_subset_sphereJuliaSet_sqSphere :
    OnePoint.some '' Metric.sphere (0 : ℂ) 1 ⊆ sphereJuliaSet ∅ sqSphere := by
  rintro _ ⟨z, hz, rfl⟩ hzF
  rw [Metric.mem_sphere, dist_zero_right] at hz
  let K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    riemannSphereEquiv '' (OnePoint.some '' Metric.closedBall (0 : ℂ) 1)
  have hK_cl : IsClosed K :=
    (((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).image
      riemannSphereEquiv.continuous).isClosed
  have hinf_notK : riemannSphereEquiv ∞ ∉ K := by
    rintro ⟨_, ⟨u, -, rfl⟩, h⟩; exact OnePoint.coe_ne_infty u (riemannSphereEquiv.injective h)
  obtain ⟨ε, hε, hball_ε⟩ := Metric.isOpen_iff.mp hK_cl.isOpen_compl _ hinf_notK
  have heq : ∀ᶠ x in 𝓝 (z : OnePoint ℂ), ∀ n : ℕ,
      dist (riemannSphereEquiv (sqSphere^[n] (z : OnePoint ℂ)))
        (riemannSphereEquiv (sqSphere^[n] x)) < ε / 2 := by
    have h := (isNormalIterateOn_sphereFatouSet ∅ sqSphere).equicontinuousOn (z : OnePoint ℂ) hzF _
      (Metric.dist_mem_uniformity (by positivity : 0 < ε / 2))
    rwa [(isOpen_sphereFatouSet ∅ sqSphere).nhdsWithin_eq hzF] at h
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (OnePoint.continuous_coe.continuousAt.tendsto.eventually heq)
  let u : ℂ := ((1 + δ / 2 : ℝ) : ℂ) * z
  have hu_ball : u ∈ Metric.ball z δ := by
    rw [Metric.mem_ball, dist_eq_norm, show u - z = ((δ / 2 : ℝ) : ℂ) * z by simp [u]; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ), hz, mul_one]
    exact half_lt_self hδ
  have hu_norm : 1 < ‖u‖ := by
    have h : ‖u‖ = 1 + δ / 2 := by
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 + δ / 2), hz, mul_one]
    linarith
  have hu_inf : Tendsto (fun n : ℕ ↦ sqSphere^[n] (u : OnePoint ℂ)) atTop (𝓝 ∞) := by
    have h1 : Tendsto (fun n : ℕ ↦ ‖u ^ (2 ^ n)‖) atTop atTop := by
      simpa [Function.comp_def, norm_pow] using
        (tendsto_pow_atTop_atTop_of_one_lt hu_norm).comp tendsto_pow_two_atTop
    have h2 : Tendsto (fun n : ℕ ↦ u ^ (2 ^ n)) atTop (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_norm_atTop_iff_cobounded.mp h1
    have h3 : Tendsto (fun n : ℕ ↦ ((u ^ (2 ^ n) : ℂ) : OnePoint ℂ)) atTop (𝓝 ∞) :=
      OnePoint.tendsto_coe_infty.comp h2
    simpa [sqSphere_iterate_coe] using h3
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (riemannSphereEquiv.continuous.continuousAt.tendsto.comp hu_inf) (ε / 2) (by positivity)
  have hlt : dist (riemannSphereEquiv (sqSphere^[N] (z : OnePoint ℂ))) (riemannSphereEquiv ∞) < ε :=
    calc dist (riemannSphereEquiv (sqSphere^[N] (z : OnePoint ℂ))) (riemannSphereEquiv ∞)
        ≤ dist (riemannSphereEquiv (sqSphere^[N] (z : OnePoint ℂ)))
            (riemannSphereEquiv (sqSphere^[N] (u : OnePoint ℂ))) +
          dist (riemannSphereEquiv (sqSphere^[N] (u : OnePoint ℂ))) (riemannSphereEquiv ∞) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hδ_ball hu_ball N) (hN N le_rfl)
      _ = ε := add_halves ε
  have hmemK : riemannSphereEquiv (sqSphere^[N] (z : OnePoint ℂ)) ∈ K :=
    ⟨sqSphere^[N] (z : OnePoint ℂ), ⟨z ^ (2 ^ N), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_pow, hz, one_pow],
      (sqSphere_iterate_coe N z).symm⟩, rfl⟩
  exact hball_ε (by simpa [Metric.mem_ball, dist_comm] using hlt) hmemK

/-- The connected component of `0` in `sphereFatouSet ∅ sqSphere` is the open unit disc. -/
theorem connectedComponentIn_sqSphere_zero :
    connectedComponentIn (sphereFatouSet ∅ sqSphere) ((0 : ℂ) : OnePoint ℂ) =
      OnePoint.some '' Metric.ball (0 : ℂ) 1 := by
  let B : Set (OnePoint ℂ) := OnePoint.some '' Metric.ball (0 : ℂ) 1
  have h0B : ((0 : ℂ) : OnePoint ℂ) ∈ B := ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩
  have hB_conn : IsPreconnected B :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image OnePoint.some OnePoint.continuous_coe.continuousOn
  refine Subset.antisymm ?_ (hB_conn.subset_connectedComponentIn h0B
    ball_unit_subset_sphereFatouSet_sqSphere)
  let U₂ : Set (OnePoint ℂ) := (OnePoint.some '' Metric.closedBall (0 : ℂ) 1)ᶜ
  have hU₁_open : IsOpen B := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hU₂_open : IsOpen U₂ :=
    ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hdisj : Disjoint B U₂ := Set.disjoint_left.mpr fun _ hx h2 ↦ by
    obtain ⟨w, hw, rfl⟩ := hx; exact h2 ⟨w, Metric.ball_subset_closedBall hw, rfl⟩
  have hsub : connectedComponentIn (sphereFatouSet ∅ sqSphere) ((0 : ℂ) : OnePoint ℂ) ⊆
      B ∪ U₂ := by
    intro x hx
    have hxF : x ∈ sphereFatouSet ∅ sqSphere := connectedComponentIn_subset _ _ hx
    induction x using OnePoint.rec with
    | infty => exact Or.inr (by rintro ⟨u, -, h⟩; exact OnePoint.coe_ne_infty u h)
    | coe w =>
      by_cases hw : ‖w‖ < 1
      · exact Or.inl ⟨w, by simpa [Metric.mem_ball, dist_zero_right] using hw, rfl⟩
      · refine Or.inr fun ⟨u, hu, huw⟩ ↦ ?_
        obtain rfl : u = w := OnePoint.coe_injective huw
        rw [Metric.mem_closedBall, dist_zero_right] at hu
        have hsph : ‖u‖ = 1 := le_antisymm hu (not_lt.mp hw)
        exact sphere_unit_subset_sphereJuliaSet_sqSphere
          ⟨u, by simpa [Metric.mem_sphere, dist_zero_right] using hsph, rfl⟩ hxF
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU₁_open hU₂_open hdisj
    hsub ⟨((0 : ℂ) : OnePoint ℂ),
      mem_connectedComponentIn (ball_unit_subset_sphereFatouSet_sqSphere h0B), h0B⟩

/-- The open unit disc is a Fatou component of `sqSphere`. -/
theorem isFatouComponent_sqSphere_unitBall :
    IsFatouComponent ∅ sqSphere (OnePoint.some '' Metric.ball (0 : ℂ) 1) :=
  ⟨((0 : ℂ) : OnePoint ℂ),
    ball_unit_subset_sphereFatouSet_sqSphere ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩,
    connectedComponentIn_sqSphere_zero.symm⟩

/-- The open unit disc is an attracting basin of `sqSphere` centered at `0`. -/
theorem isAttractingBasin_sqSphere_unitBall :
    IsAttractingBasin ∅ sqSphere (OnePoint.some '' Metric.ball (0 : ℂ) 1) := by
  refine ⟨⟨isFatouComponent_sqSphere_unitBall, ?_⟩, ((0 : ℂ) : OnePoint ℂ),
    ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩, by simp, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    refine ⟨z ^ 2, ?_, (sqSphere_coe z).symm⟩
    rw [Metric.mem_ball, dist_zero_right, norm_pow]; nlinarith [norm_nonneg z]
  · have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) sqSphere ((0 : ℂ) : OnePoint ℂ) :=
      mdifferentiable_powSphere (d := 2) (by omega) _
    have hφ : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) ((0 : ℂ) : OnePoint ℂ) sqSphere =
        fun z : ℂ ↦ z ^ 2 := by
      funext z; simp [writtenInExtChartAt]
    have h0 : (mfderiv 𝓘(ℂ) 𝓘(ℂ) sqSphere ((0 : ℂ) : OnePoint ℂ) (1 : ℂ) : ℂ) = 0 := by
      have hfd : fderiv ℂ (fun z : ℂ ↦ z ^ 2) 0 = 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℂ)).hasFDerivAt.fderiv
      have h0' : extChartAt 𝓘(ℂ) ((0 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) = 0 := by simp
      rw [hmd.mfderiv_abuse, hφ, modelWithCornersSelf_coe, range_id, fderivWithin_univ, h0', hfd]
      rfl
    rw [h0]
    change ‖(0 : ℂ)‖ < 1
    rw [norm_zero]
    exact zero_lt_one
  · rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hlim_c : Tendsto (fun n : ℕ ↦ w ^ (2 ^ n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa [Function.comp_def, norm_pow] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg w) hw).comp tendsto_pow_two_atTop)
    have hlim : Tendsto (fun n : ℕ ↦ ((w ^ (2 ^ n) : ℂ) : OnePoint ℂ)) atTop
        (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
      OnePoint.continuous_coe.continuousAt.tendsto.comp hlim_c
    simpa [sqSphere_iterate_coe] using hlim

/-- The frontier of the open unit disc lies in `sphereJuliaSet ∅ sqSphere`. -/
theorem frontier_unitBall_sqSphere_subset_sphereJuliaSet :
    frontier (OnePoint.some '' Metric.ball (0 : ℂ) 1) ⊆ sphereJuliaSet ∅ sqSphere :=
  isFatouComponent_sqSphere_unitBall.frontier_subset_sphereJuliaSet

/-- `sqSphere` is not spherically normal on all of `Set.univ`. -/
theorem not_isNormalIterateOn_univ_sqSphere : ¬ IsNormalIterateOn ∅ sqSphere Set.univ := fun hN ↦
  sphere_unit_subset_sphereJuliaSet_sqSphere ⟨1, by simp, rfl⟩
    (subset_sphereFatouSet_of_isNormalIterateOn isOpen_univ hN (mem_univ _))

/-- `Set.univ` is not a Fatou component of `sqSphere`. -/
theorem not_isFatouComponent_univ_sqSphere : ¬ IsFatouComponent ∅ sqSphere Set.univ := fun hF ↦
  sphere_unit_subset_sphereJuliaSet_sqSphere ⟨1, by simp, rfl⟩
    (hF.subset_sphereFatouSet (mem_univ _))

end DynamicalWitnesses

end Dynamics
