module

public import PaperLib.Analysis.Complex.MeromorphicCluster
public import PaperLib.Dynamics.Complex.ClassK
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.SetTheory.Cardinal.ENat
public import Mathlib.Topology.Perfect
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
import TauCeti.Topology.ConnectedComponents

/-!
# Classification, Connectivity, and Accessibility Foundations for Class $\mathbb{K}$ Maps

Under standard Lean axioms, classification, topological connectivity, and boundary accessibility
theory for maps of
class $\mathbb{K}$ on the Riemann sphere `OnePoint ℂ` (building on
`PaperLib.Dynamics.Complex.ClassK` and `PaperLib.Analysis.Complex.MeromorphicCluster`):

1. **Möbius maps, Herman rings, accessibility, and connectivity**: Möbius transformations
   (`Dynamics.IsMobiusSphere`) and their characterization as injective globally holomorphic
   class-$\mathbb{K}$ maps, non-Möbius persistence under positive iterates
   (`Dynamics.IsClassK.not_isMobiusSphere_iterate`), Herman rings (`Dynamics.IsHermanRing`) and
   non-simple-connectivity, boundary accessibility (`Dynamics.IsAccessibleFrom`) with a proof of
   accessibility for invariant Baker domains and parabolic basins, spherical domain connectivity
   (`Dynamics.sphereConnectivity`) with its equivalence to `IsSimplyConnected` at connectivity $1$,
   and rational Fatou/Julia iterate invariance
   (`Dynamics.IsClassK.sphereFatouSet_iterate_eq_of_empty`).
2. **Base-case and sharpness witnesses**: concrete verifications for `Dynamics.sqSphere` and
   sharpness counterexamples `id` and `Dynamics.transSphere 1` illustrating the necessity of the
   non-Möbius hypothesis.

## Main declarations

* `Dynamics.IsMobiusSphere`, `Dynamics.IsClassK.isMobiusSphere_iff_empty_and_injective`,
  `Dynamics.IsClassK.not_isMobiusSphere_iterate`
* `Dynamics.IsHermanRing`, `Dynamics.IsHermanRing.not_isSimplyConnected`,
  `Dynamics.IsSiegelDisk.isSimplyConnected`
* `Dynamics.IsAccessibleFrom`, `Dynamics.IsInvariantFatouComponent.isAccessibleFrom_of_tendsto`,
  `Dynamics.IsBakerDomain.exists_accessible_singularity`,
  `Dynamics.IsParabolicBasin.exists_accessible_fixedPt`
* `Dynamics.sphereConnectivity`, `Dynamics.isSimplyConnected_iff_sphereConnectivity_eq_one`,
  `Dynamics.IsClassK.sphereFatouSet_iterate_eq_of_empty`
* `Dynamics.transSphere`, `Dynamics.sphereFatouSet_id`, `Dynamics.sphereJuliaSet_transSphere_one`,
  `Dynamics.not_perfect_sphereJuliaSet_transSphere_one`,
  `Dynamics.no_repelling_periodicPt_transSphere_one`

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric OnePoint Set Topology
open scoped ContDiff Manifold OnePoint

/-! ### Private Topological & Analytic Helpers -/

section PrivateHelpers

private lemma isOpen_annulus_complex (r : ℝ) : IsOpen {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma not_irrational_of_exp_two_pi_mul_eq {θ : ℝ} {w : ℂ} (hw : w ≠ 0)
    (heq : Complex.exp (2 * Real.pi * θ * Complex.I) * w = w) : ¬ Irrational θ := by
  intro hirr
  have hlam1 : Complex.exp (2 * Real.pi * θ * Complex.I) = 1 :=
    mul_right_cancel₀ hw (by simpa using heq)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hlam1
  have hreal : (θ : ℂ) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    calc (θ : ℂ) * (2 * Real.pi * Complex.I) = 2 * Real.pi * θ * Complex.I := by ring
      _ = k * (2 * Real.pi * Complex.I) := hk
  have hθk : (θ : ℂ) = k := mul_right_cancel₀
    (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) hreal
  exact hirr ⟨k, by exact_mod_cast hθk.symm⟩

private lemma not_isSimplyConnected_annulus {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ¬ IsSimplyConnected {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} := by
  intro hsc
  have hsub := hsc.filledHull_subset (isOpen_annulus_complex r)
  have h0_mem : (0 : ℂ) ∈ TauCeti.filledHull {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} := by
    rw [TauCeti.mem_filledHull_iff]
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r)).subset ?_
    have h0c : (0 : ℂ) ∈ ({w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1})ᶜ := by simp [not_lt.mpr hr0.le]
    have hdisj : Disjoint (Metric.ball (0 : ℂ) ((r + 1) / 2))
        (Metric.closedBall (0 : ℂ) ((r + 1) / 2))ᶜ :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 (Metric.ball_subset_closedBall h1)
    have hcov : connectedComponentIn ({w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1})ᶜ 0 ⊆
        Metric.ball (0 : ℂ) ((r + 1) / 2) ∪ (Metric.closedBall (0 : ℂ) ((r + 1) / 2))ᶜ := by
      intro w hw
      have hwc : ¬ (r < ‖w‖ ∧ ‖w‖ < 1) := connectedComponentIn_subset _ _ hw
      by_cases hlt : ‖w‖ < (r + 1) / 2
      · exact Or.inl (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
      · refine Or.inr fun hle ↦ hwc ?_
        rw [Metric.mem_closedBall, dist_zero_right] at hle
        exact ⟨by linarith, by linarith⟩
    have hleft := isPreconnected_connectedComponentIn.subset_left_of_subset_union
      Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl hdisj hcov
      ⟨0, mem_connectedComponentIn h0c, Metric.mem_ball_self (by linarith)⟩
    intro w hw
    have hw_lt : ‖w‖ < (r + 1) / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hleft hw
    have hwc : ¬ (r < ‖w‖ ∧ ‖w‖ < 1) := connectedComponentIn_subset _ _ hw
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact hwc ⟨not_le.mp hgt, by linarith⟩
  have h0_in := hsub h0_mem
  simp only [mem_ofPred_eq, norm_zero] at h0_in
  linarith

private noncomputable def homeomorph_of_bijOn_mdifferentiableOn {U : Set ℂ} {V : Set (OnePoint ℂ)}
    {φ : ℂ → OnePoint ℂ} (hU : IsOpen U) (hbij : BijOn φ U V)
    (hmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ U) : U ≃ₜ V := by
  have hcont : Continuous (hbij.mapsTo.restrict φ U V) :=
    (continuousOn_iff_continuous_domRestrict.mp hmd.continuousOn).codRestrict _
  have hopen : IsOpenMap (hbij.mapsTo.restrict φ U V) := by
    intro W hW
    rw [isOpen_induced_iff] at hW ⊢
    obtain ⟨W₀, hW₀_open, rfl⟩ := hW
    let S : Set ℂ := W₀ ∩ U
    have hS_open : IsOpen S := hW₀_open.inter hU
    have hS_im_open : IsOpen (φ '' S) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨w, hwS, rfl⟩
      have hmd_nhds : ∀ᶠ z in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z :=
        Filter.mem_of_superset (hU.mem_nhds hwS.2) fun z hz ↦
          (hmd z hz).mdifferentiableAt (hU.mem_nhds hz)
      have hnc : ¬ EventuallyConst φ (𝓝 w) := by
        intro hconst
        obtain ⟨c, hc⟩ := hconst.eventuallyEq_const
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
          (inter_mem hc (hU.mem_nhds hwS.2))
        let w' : ℂ := w + (δ / 2 : ℝ)
        have hw'_ball : w' ∈ Metric.ball w δ := by
          rw [Metric.mem_ball, dist_eq_norm, show w' - w = ((δ / 2 : ℝ) : ℂ) by simp [w'],
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
          exact half_lt_self hδ
        have heq := hbij.injOn (hδ_sub hw'_ball).2 hwS.2
          ((hδ_sub hw'_ball).1.trans (hδ_sub (Metric.mem_ball_self hδ)).1.symm)
        have h0 : ((δ / 2 : ℝ) : ℂ) = 0 := by simpa [w'] using congrArg (· - w) heq
        exact (half_pos hδ).ne' (Complex.ofReal_eq_zero.mp h0)
      exact (TauCeti.RiemannSurface.nhds_le_map_nhds_of_not_eventuallyConst hmd_nhds hnc)
        (mem_map.mpr (mem_of_superset (hS_open.mem_nhds hwS) (subset_preimage_image φ S)))
    refine ⟨φ '' S, hS_im_open, ?_⟩
    ext ⟨y, hyV⟩
    simp only [mem_preimage, mem_image, Subtype.exists]
    constructor
    · rintro ⟨w, ⟨hwW₀, hwU⟩, rfl⟩
      exact ⟨w, hwU, hwW₀, rfl⟩
    · rintro ⟨w, hwU, hwW₀, hy⟩
      exact ⟨w, ⟨hwW₀, hwU⟩, congrArg Subtype.val hy⟩
  exact (hbij.equiv φ).toHomeomorphOfContinuousOpen hcont hopen

private lemma exists_isOpen_isPathConnected_nhds_onePoint {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    {x : OnePoint ℂ} (hx : x ∈ U) :
    ∃ B : Set (OnePoint ℂ), IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧ IsPathConnected B := by
  let c := chartAt ℂ x
  have hxc : x ∈ c.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (c.isOpen_image_of_subset_source (hU.inter c.open_source) inter_subset_right)
    (c x) ⟨x, ⟨hx, hxc⟩, rfl⟩
  have hball_t : Metric.ball (c x) r ⊆ c.target := fun w hw ↦ by
    obtain ⟨u, ⟨_, huc⟩, rfl⟩ := hball hw; exact c.map_source huc
  let B : Set (OnePoint ℂ) := c.symm '' Metric.ball (c x) r
  refine ⟨B, c.symm.isOpen_image_of_subset_source Metric.isOpen_ball hball_t,
    ⟨c x, Metric.mem_ball_self hr, c.left_inv hxc⟩, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, ⟨huU, huc⟩, rfl⟩ := hball hw
    rwa [c.left_inv huc]
  · exact ((convex_ball (c x) r).isPathConnected (Metric.nonempty_ball.mpr hr)).image'
      (c.continuousOn_symm.mono hball_t)

private lemma isPathConnected_of_isOpen_isConnected_onePoint {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    (hUc : IsConnected U) : IsPathConnected U := by
  obtain ⟨u₀, hu₀⟩ := hUc.nonempty
  let P : Set (OnePoint ℂ) := {x ∈ U | JoinedIn U u₀ x}
  let Q : Set (OnePoint ℂ) := {x ∈ U | ¬ JoinedIn U u₀ x}
  have hP_open : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxU, hxJ⟩
    obtain ⟨B, hB_open, hxB, hBU, hB_pc⟩ := exists_isOpen_isPathConnected_nhds_onePoint hU hxU
    refine Filter.mem_of_superset (hB_open.mem_nhds hxB) fun y hyB ↦
      ⟨hBU hyB, hxJ.trans ((hB_pc.joinedIn x hxB y hyB).mono hBU)⟩
  have hQ_open : IsOpen Q := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxU, hxNJ⟩
    obtain ⟨B, hB_open, hxB, hBU, hB_pc⟩ := exists_isOpen_isPathConnected_nhds_onePoint hU hxU
    refine Filter.mem_of_superset (hB_open.mem_nhds hxB) fun y hyB ↦
      ⟨hBU hyB, fun hyJ ↦ hxNJ (hyJ.trans ((hB_pc.joinedIn y hyB x hxB).mono hBU))⟩
  have hdisj : Disjoint P Q := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hcov : U ⊆ P ∪ Q := fun x hxU ↦
    (Classical.em (JoinedIn U u₀ x)).elim (fun h ↦ Or.inl ⟨hxU, h⟩) (fun h ↦ Or.inr ⟨hxU, h⟩)
  have hUP : U ⊆ P := hUc.isPreconnected.subset_left_of_subset_union hP_open hQ_open hdisj hcov
    ⟨u₀, hu₀, ⟨hu₀, JoinedIn.refl hu₀⟩⟩
  exact ⟨u₀, hu₀, fun y hyU ↦ (hUP hyU).2⟩

private lemma dense_image_of_isClassK_local {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) {z₀ : OnePoint ℂ} (hz₀ : z₀ ∈ E) {V : Set (OnePoint ℂ)} (hV : IsOpen V)
    (hz₀V : z₀ ∈ V) : Dense (f '' (V ∩ Eᶜ)) := by
  have : CompactSpace E := isCompact_iff_compactSpace.mp hf.isClosed.isCompact
  have : Countable E := hf.countable.to_subtype
  let S : Set E := Subtype.val ⁻¹' V
  have hS_open : IsOpen S := hV.preimage continuous_subtypeVal
  have hS_ne : S.Nonempty := ⟨⟨z₀, hz₀⟩, hz₀V⟩
  have hiso : ∃ x ∈ S, IsOpen ({x} : Set E) := by
    by_contra hno_iso
    push Not at hno_iso
    have hdense : ∀ x ∈ S, Dense (({x} : Set E)ᶜ) := fun x hx ↦ by
      rw [dense_iff_closure_eq, closure_compl, eq_univ_iff_forall]
      intro y hy_int
      have hsub_eq : interior ({x} : Set E) = {x} :=
        Subset.antisymm interior_subset (singleton_subset_iff.mpr (by
          have hyx : y = x := interior_subset hy_int; exact hyx ▸ hy_int))
      exact hno_iso x hx (hsub_eq ▸ isOpen_interior)
    have hbi : Dense (⋂ x ∈ S, ({x} : Set E)ᶜ) :=
      dense_biInter_of_isOpen (fun _ _ ↦ isClosed_singleton.isOpen_compl)
        (Set.to_countable S) hdense
    obtain ⟨y, hyS, hy_inter⟩ := hbi.inter_open_nonempty S hS_open hS_ne
    have hy_spec : ∀ x ∈ S, y ∈ ({x} : Set E)ᶜ := Set.mem_iInter₂.mp hy_inter
    exact hy_spec y hyS rfl
  obtain ⟨c, hcS, hc_iso⟩ := hiso
  rw [isOpen_induced_iff] at hc_iso
  obtain ⟨V₁, hV₁_open, hV₁_eq⟩ := hc_iso
  have hV₁_iso : V₁ ∩ E = {c.val} := by
    ext x; constructor
    · rintro ⟨hxV₁, hxE⟩
      have hmem : (⟨x, hxE⟩ : E) ∈ Subtype.val ⁻¹' V₁ := hxV₁
      rw [hV₁_eq, mem_singleton_iff] at hmem
      exact congrArg Subtype.val hmem
    · rintro rfl
      have hmem : c ∈ ({c} : Set E) := rfl
      rw [← hV₁_eq] at hmem
      exact ⟨hmem, c.property⟩
  have hcV : c.val ∈ V := hcS
  exact hf.dense_image_of_isolated c.property hV₁_open hV₁_iso hV hcV

end PrivateHelpers

/-! ### Möbius Transformations, Herman Rings, Accessibility, and Connectivity -/

section MobiusHermanAccessibleConnectivity

/-- A map $f : \widehat{\mathbb{C}} \to \widehat{\mathbb{C}}$ is a **Möbius transformation** if
it coincides with the canonical `GL (Fin 2) ℂ` action $x \mapsto g \cdot x$ for some
$g \in \mathrm{GL}_2(\mathbb{C})$. -/
def IsMobiusSphere (f : OnePoint ℂ → OnePoint ℂ) : Prop :=
  ∃ g : GL (Fin 2) ℂ, f = fun x ↦ g • x

theorem isMobiusSphere_def (f : OnePoint ℂ → OnePoint ℂ) :
    IsMobiusSphere f = (∃ g : GL (Fin 2) ℂ, f = fun x ↦ g • x) := rfl

@[simp, grind =]
theorem isMobiusSphere_iff {f : OnePoint ℂ → OnePoint ℂ} :
    IsMobiusSphere f ↔ ∃ g : GL (Fin 2) ℂ, f = fun x ↦ g • x := Iff.rfl

theorem IsMobiusSphere.bijective {f : OnePoint ℂ → OnePoint ℂ} (h : IsMobiusSphere f) :
    Bijective f := by
  obtain ⟨g, rfl⟩ := h
  exact (MulAction.toPerm g).bijective

theorem IsMobiusSphere.injective {f : OnePoint ℂ → OnePoint ℂ} (h : IsMobiusSphere f) :
    Injective f := h.bijective.injective

theorem IsMobiusSphere.mdifferentiable {f : OnePoint ℂ → OnePoint ℂ} (h : IsMobiusSphere f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  obtain ⟨g, rfl⟩ := h
  exact (contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) g).mdifferentiable (by simp)

/-- Every Möbius transformation belongs to class $\mathbb{K}$ with $E = \emptyset$. -/
theorem IsMobiusSphere.isClassK_empty {f : OnePoint ℂ → OnePoint ℂ} (h : IsMobiusSphere f) :
    IsClassK ∅ f :=
  isClassK_empty_of_mdifferentiable_of_ne h.mdifferentiable
    (x₁ := ((0 : ℂ) : OnePoint ℂ)) (x₂ := ∞)
    (h.injective.ne (OnePoint.coe_ne_infty (0 : ℂ)))

/-- The identity map on `OnePoint ℂ` is a Möbius transformation. -/
theorem isMobiusSphere_id : IsMobiusSphere (id : OnePoint ℂ → OnePoint ℂ) :=
  ⟨1, by funext x; simp⟩

/-- `Dynamics.sqSphere` ($z \mapsto z^2$) is not a Möbius transformation. -/
theorem not_isMobiusSphere_sqSphere : ¬ IsMobiusSphere sqSphere := fun h ↦ by
  have heq : ((-1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) :=
    h.injective (by simp)
  have h1 : (-1 : ℂ) = 1 := OnePoint.coe_injective heq
  norm_num at h1

/-- `Dynamics.expSphere` is not a Möbius transformation. -/
theorem not_isMobiusSphere_expSphere : ¬ IsMobiusSphere expSphere := fun h ↦ by
  have heq : ((0 : ℂ) : OnePoint ℂ) = ((2 * Real.pi * Complex.I : ℂ) : OnePoint ℂ) :=
    h.injective (by simp [Complex.exp_two_pi_mul_I])
  have h1 : (0 : ℂ) = 2 * Real.pi * Complex.I := OnePoint.coe_injective heq
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact hne h1.symm

/-- **standard Lean axioms Möbius characterization for class $\mathbb{K}$**: a
class-$\mathbb{K}$ map is a
Möbius transformation if and only if its singularity set is empty and it is injective on
`OnePoint ℂ`. -/
theorem IsClassK.isMobiusSphere_iff_empty_and_injective {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) :
    IsMobiusSphere f ↔ E = ∅ ∧ Injective f := by
  constructor
  · intro hm
    refine ⟨eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_, hm.injective⟩
    exact hf.maximal hz isOpen_univ (mem_univ z) hm.mdifferentiable.mdifferentiableOn
      fun _ _ ↦ rfl
  · rintro ⟨rfl, hinj⟩
    have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun z ↦ hf.mdifferentiableAt (by simp)
    have hsurj : Surjective f :=
      TauCeti.RiemannSurface.surjective_of_forall_not_eventuallyConst hmd
        (fun z ↦ hf.not_eventuallyConst (by simp))
    have hbij : Bijective f := ⟨hinj, hsurj⟩
    let e : OnePoint ℂ ≃ OnePoint ℂ := Equiv.ofBijective f hbij
    have hcont : Continuous e := hmd.continuous
    have hopen : IsOpenMap e := fun U hU ↦ hf.isOpen_image hU (by simp)
    let eh : OnePoint ℂ ≃ₜ OnePoint ℂ := e.toHomeomorphOfContinuousOpen hcont hopen
    have hfM : Complex.IsClassMeromorphic ∅ f :=
      ⟨isClosed_empty, hf.mdifferentiableOn, fun _ h ↦ False.elim h,
        fun z hz hev ↦ hf.not_eventuallyConst hz
          (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨f z, hev⟩)⟩
    have hinv_br : Complex.IsConformalInverseBranchOn ∅ f Set.univ Set.univ eh.symm :=
      hfM.isConformalInverseBranchOn_of_invOn (by simp) isOpen_univ (mapsTo_univ _ _)
        (mapsTo_univ _ _) (fun w _ ↦ eh.apply_symm_apply w) (fun z _ ↦ eh.symm_apply_apply z)
    have hinv_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) eh.symm := fun z ↦
      (hinv_br.2.2.1 z (mem_univ z)).mdifferentiableAt univ_mem
    let Φ : OnePoint ℂ ≃ₘ^1⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
      { toEquiv := eh.toEquiv
        contMDiff_toFun := hmd.contMDiff (n := 1)
        contMDiff_invFun := hinv_md.contMDiff (n := 1) }
    obtain ⟨g, hg⟩ := Diffeomorph.exists_coe_eq_smul Φ one_ne_zero
    exact ⟨g, hg⟩

theorem IsClassK.not_isMobiusSphere_of_nonempty {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) (hE : E.Nonempty) :
    ¬ IsMobiusSphere f := fun hm ↦
  hE.ne_empty (hf.isMobiusSphere_iff_empty_and_injective.mp hm).1

theorem IsClassK.not_isMobiusSphere_of_not_injective {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) (hninj : ¬ Injective f) :
    ¬ IsMobiusSphere f := fun hm ↦
  hninj (hf.isMobiusSphere_iff_empty_and_injective.mp hm).2

/-- Non-Möbiusness of a class-$\mathbb{K}$ map is preserved under every positive iterate
(under standard Lean axioms). -/
theorem IsClassK.not_isMobiusSphere_iterate {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsMobiusSphere (f^[k]) := by
  intro hmk
  have hinj_k : Injective (f^[k]) := hmk.injective
  have hinj : Injective f := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact Function.Injective.of_comp (f := f^[m]) (by simpa [Function.iterate_succ] using hinj_k)
  rcases E.eq_empty_or_nonempty with rfl | ⟨c, hcE⟩
  · exact hnm (hf.isMobiusSphere_iff_empty_and_injective.mpr ⟨rfl, hinj⟩)
  · obtain ⟨x₀, hx₀Ec⟩ := hf.nonempty_compl
    have hcx : c ≠ x₀ := fun h ↦ hx₀Ec (h ▸ hcE)
    obtain ⟨U, V, hU_open, hV_open, hcU, hx₀V, hUV_disj⟩ := t2_separation hcx
    let V' : Set (OnePoint ℂ) := V ∩ Eᶜ
    have hV'_open : IsOpen V' := hV_open.inter hf.isOpen_compl
    have hfx₀_open : IsOpen (f '' V') := hf.isOpen_image hV'_open inter_subset_right
    obtain ⟨_, ⟨v, hvV', hfv_eq⟩, u, ⟨huU, _⟩, hfu_eq⟩ :=
      (dense_image_of_isClassK_local hf hcE hU_open hcU).inter_open_nonempty
        (f '' V') hfx₀_open ⟨f x₀, ⟨x₀, ⟨hx₀V, hx₀Ec⟩, rfl⟩⟩
    exact hUV_disj.notMem_of_mem_left huU (hinj (hfu_eq.trans hfv_eq.symm) ▸ hvV'.1)

/-- An invariant Fatou component $U$ is a **Herman ring** if $f|_U$ is holomorphically conjugate on
a standard annulus $\{w \in \mathbb{C} \mid r < \lVert w \rVert < 1\}$ ($0 < r < 1$) to an
irrational rotation $w \mapsto \mathrm{e}^{2\pi\mathrm{i}\theta} w$. -/
def IsHermanRing (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) : Prop :=
  IsInvariantFatouComponent E f U ∧
    ∃ (r : ℝ) (φ : ℂ → OnePoint ℂ) (θ : ℝ), 0 < r ∧ r < 1 ∧ Irrational θ ∧
      BijOn φ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} U ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} ∧
      ∀ w ∈ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1},
        f (φ w) = φ (Complex.exp (2 * Real.pi * θ * Complex.I) * w)

theorem isHermanRing_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) :
    IsHermanRing E f U = (IsInvariantFatouComponent E f U ∧
      ∃ (r : ℝ) (φ : ℂ → OnePoint ℂ) (θ : ℝ), 0 < r ∧ r < 1 ∧ Irrational θ ∧
        BijOn φ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} U ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} ∧
        ∀ w ∈ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1},
          f (φ w) = φ (Complex.exp (2 * Real.pi * θ * Complex.I) * w)) := rfl

@[simp, grind =]
theorem isHermanRing_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} :
    IsHermanRing E f U ↔ IsInvariantFatouComponent E f U ∧
      ∃ (r : ℝ) (φ : ℂ → OnePoint ℂ) (θ : ℝ), 0 < r ∧ r < 1 ∧ Irrational θ ∧
        BijOn φ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} U ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} ∧
        ∀ w ∈ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1},
          f (φ w) = φ (Complex.exp (2 * Real.pi * θ * Complex.I) * w) := Iff.rfl

/-- Every Siegel disk is simply connected. -/
theorem IsSiegelDisk.isSimplyConnected {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} (hS : IsSiegelDisk E f U) : IsSimplyConnected U := by
  obtain ⟨φ, _, _, hbij, hmd, _⟩ := hS.2
  have hD : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have : SimplyConnectedSpace (Metric.ball (0 : ℂ) 1) := hD
  exact (homeomorph_of_bijOn_mdifferentiableOn Metric.isOpen_ball hbij hmd).symm
    |>.toHomotopyEquiv.simplyConnectedSpace

/-- No Herman ring is simply connected. -/
theorem IsHermanRing.not_isSimplyConnected {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} (hH : IsHermanRing E f U) : ¬ IsSimplyConnected U := by
  intro hsc
  obtain ⟨r, φ, _, hr0, hr1, _, hbij, hmd, _⟩ := hH.2
  have : SimplyConnectedSpace U := hsc
  have hA : IsSimplyConnected {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} :=
    (homeomorph_of_bijOn_mdifferentiableOn (isOpen_annulus_complex r) hbij hmd)
      |>.toHomotopyEquiv.simplyConnectedSpace
  exact not_isSimplyConnected_annulus hr0 hr1 hA

/-- A Herman ring cannot be a Siegel disk. -/
theorem IsHermanRing.not_isSiegelDisk {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} (hH : IsHermanRing E f U) : ¬ IsSiegelDisk E f U :=
  fun hS ↦ hH.not_isSimplyConnected hS.isSimplyConnected

/-- A Herman ring contains no fixed point of `f`, and hence cannot be an attracting basin. -/
theorem IsHermanRing.not_isAttractingBasin {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} (hH : IsHermanRing E f U) : ¬ IsAttractingBasin E f U := by
  rintro ⟨-, z₀, hz₀U, hfix, -, -⟩
  obtain ⟨r, φ, θ, hr0, hr1, hirr, hbij, -, hconj⟩ := hH.2
  obtain ⟨w, hwA, rfl⟩ := hbij.surjOn hz₀U
  let lam : ℂ := Complex.exp (2 * Real.pi * θ * Complex.I)
  have hlam : ‖lam‖ = 1 := by
    simpa [lam, mul_assoc] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ)
  have hlwA : lam * w ∈ {u : ℂ | r < ‖u‖ ∧ ‖u‖ < 1} := by
    simp only [mem_ofPred_eq, norm_mul, hlam, one_mul]; exact hwA
  exact not_irrational_of_exp_two_pi_mul_eq (norm_ne_zero_iff.mp (by linarith [hwA.1]))
    (hbij.injOn hlwA hwA ((hconj w hwA).symm.trans hfix)) hirr

private lemma herman_no_boundary_limit {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} (hH : IsHermanRing E f U) {z₀ : OnePoint ℂ}
    (hz₀_fr : z₀ ∈ frontier U) (hlim : ∀ z ∈ U, Tendsto (fun n ↦ f^[n] z) atTop (𝓝 z₀)) :
    False := by
  obtain ⟨r, φ, θ, hr0, hr1, -, hbij, hmd, hconj⟩ := hH.2
  let ρ : ℝ := (r + 1) / 2
  have hρ_lo : r < ρ := by dsimp [ρ]; linarith
  have hρ_hi : ρ < 1 := by dsimp [ρ]; linarith
  let lam : ℂ := Complex.exp (2 * Real.pi * θ * Complex.I)
  have hlam : ‖lam‖ = 1 := by
    simpa [lam, mul_assoc] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ)
  let w₀ : ℂ := (ρ : ℂ)
  have hw₀_norm : ‖w₀‖ = ρ := by
    simp [w₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ρ)]
  have hw₀A : w₀ ∈ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} := by simp [hw₀_norm, hρ_lo, hρ_hi]
  have hrot : ∀ n : ℕ, f^[n] (φ w₀) = φ (lam ^ n * w₀) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hwn : lam ^ n * w₀ ∈ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} := by
        simp [norm_pow, hlam, hw₀_norm, hρ_lo, hρ_hi]
      rw [Function.iterate_succ_apply', ih, hconj _ hwn]
      congr 1; simp only [lam, pow_succ]; ring
  let K : Set (OnePoint ℂ) := φ '' Metric.sphere (0 : ℂ) ρ
  have hK_sub : K ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hw
    exact hbij.mapsTo ⟨by linarith, by linarith⟩
  have hK_cl : IsClosed K := ((isCompact_sphere (0 : ℂ) ρ).image_of_continuousOn
    (hmd.continuousOn.mono fun w hw ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hw; exact ⟨by linarith, by linarith⟩)).isClosed
  have hz₀K : z₀ ∈ K := hK_cl.mem_of_tendsto (hlim (φ w₀) (hbij.mapsTo hw₀A))
    (Eventually.of_forall fun n ↦ by
      rw [hrot n]; refine ⟨lam ^ n * w₀, ?_, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_mul, norm_pow, hlam, one_pow, one_mul, hw₀_norm])
  exact hz₀_fr.2 (hH.1.1.isOpen.interior_eq.symm ▸ hK_sub hz₀K)

/-- A Herman ring cannot be a parabolic basin. -/
theorem IsHermanRing.not_isParabolicBasin {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} (hH : IsHermanRing E f U) : ¬ IsParabolicBasin E f U :=
  fun ⟨_, _, hz₀, _, hlim⟩ ↦ herman_no_boundary_limit hH hz₀.1 hlim

/-- A Herman ring cannot be a Baker domain. -/
theorem IsHermanRing.not_isBakerDomain {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} (hH : IsHermanRing E f U) : ¬ IsBakerDomain E f U :=
  fun ⟨_, _, hz₀, hlim⟩ ↦ herman_no_boundary_limit hH hz₀.1 hlim

/-- A point $z_0 \in X$ is **accessible from** $U \subseteq X$ if there exists a continuous curve
$\gamma : [0, 1) \to U$ tending to $z_0$ as $t \to 1^-$. -/
def IsAccessibleFrom {X : Type*} [TopologicalSpace X] (U : Set X) (z₀ : X) : Prop :=
  ∃ γ : ℝ → X, ContinuousOn γ (Set.Ico 0 1) ∧ MapsTo γ (Set.Ico 0 1) U ∧
    Tendsto γ (𝓝[<] 1) (𝓝 z₀)

theorem isAccessibleFrom_def {X : Type*} [TopologicalSpace X] (U : Set X) (z₀ : X) :
    IsAccessibleFrom U z₀ = (∃ γ : ℝ → X, ContinuousOn γ (Set.Ico 0 1) ∧ MapsTo γ (Set.Ico 0 1) U ∧
      Tendsto γ (𝓝[<] 1) (𝓝 z₀)) := rfl

@[simp, grind =]
theorem isAccessibleFrom_iff {X : Type*} [TopologicalSpace X] {U : Set X} {z₀ : X} :
    IsAccessibleFrom U z₀ ↔ ∃ γ : ℝ → X, ContinuousOn γ (Set.Ico 0 1) ∧ MapsTo γ (Set.Ico 0 1) U ∧
      Tendsto γ (𝓝[<] 1) (𝓝 z₀) := Iff.rfl

theorem IsAccessibleFrom.mem_closure {X : Type*} [TopologicalSpace X] {U : Set X} {z₀ : X}
    (h : IsAccessibleFrom U z₀) : z₀ ∈ closure U := by
  obtain ⟨γ, -, hmaps, htend⟩ := h
  refine mem_closure_iff_clusterPt.mpr ?_
  have hle : Filter.map γ (𝓝[<] 1) ≤ 𝓝 z₀ ⊓ 𝓟 U := le_inf htend
    (le_principal_iff.mpr (mem_map.mpr (Filter.mem_of_superset
      (Ico_mem_nhdsLT zero_lt_one) hmaps)))
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot 1
  exact Filter.neBot_of_le hle

theorem IsAccessibleFrom.mono {X : Type*} [TopologicalSpace X] {U V : Set X} {z₀ : X}
    (h : IsAccessibleFrom U z₀) (hUV : U ⊆ V) : IsAccessibleFrom V z₀ := by
  obtain ⟨γ, hcont, hmaps, htend⟩ := h
  exact ⟨γ, hcont, hmaps.mono_right hUV, htend⟩

theorem isAccessibleFrom_of_mem {X : Type*} [TopologicalSpace X] {U : Set X} {z₀ : X}
    (hz₀ : z₀ ∈ U) : IsAccessibleFrom U z₀ :=
  ⟨fun _ ↦ z₀, continuousOn_const, fun _ _ ↦ hz₀, tendsto_const_nhds⟩

theorem not_isAccessibleFrom_empty {X : Type*} [TopologicalSpace X] (z₀ : X) :
    ¬ IsAccessibleFrom (∅ : Set X) z₀ := fun h ↦ by
  have := h.mem_closure; simp at this

/-- Positive boundary witness: `((1 : ℂ) : OnePoint ℂ)` is accessible from the open unit disc. -/
theorem isAccessibleFrom_unitBall_one :
    IsAccessibleFrom (OnePoint.some '' Metric.ball (0 : ℂ) 1) ((1 : ℂ) : OnePoint ℂ) := by
  refine ⟨fun t ↦ ((t : ℂ) : OnePoint ℂ),
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn, ?_, ?_⟩
  · intro t ht
    refine ⟨(t : ℂ), ?_, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  · have h : Tendsto (fun t : ℝ ↦ ((t : ℂ) : OnePoint ℂ)) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℂ) : OnePoint ℂ)) :=
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.tendsto
    exact h.mono_left nhdsWithin_le_nhds

/-- Negative witness: `∞` is not accessible from the open unit disc. -/
theorem not_isAccessibleFrom_unitBall_infty :
    ¬ IsAccessibleFrom (OnePoint.some '' Metric.ball (0 : ℂ) 1) (∞ : OnePoint ℂ) := fun h ↦ by
  have hcl := h.mem_closure
  have hK : IsClosed (OnePoint.some '' Metric.closedBall (0 : ℂ) 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed
  have hsub : closure (OnePoint.some '' Metric.ball (0 : ℂ) 1) ⊆
      OnePoint.some '' Metric.closedBall (0 : ℂ) 1 :=
    closure_minimal (image_mono Metric.ball_subset_closedBall) hK
  obtain ⟨z, -, hz⟩ := hsub hcl
  exact OnePoint.coe_ne_infty z hz

/-- **Under standard Lean axioms, boundary accessibility for invariant Fatou components with a
common limit**
(Baker–Domínguez–Herring, p. 658): if `U` is an invariant Fatou component and $f^{[n]}(z) \to z_0$
for all $z \in U$, then $z_0$ is accessible from `U`. -/
theorem IsInvariantFatouComponent.isAccessibleFrom_of_tendsto {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} (hU : IsInvariantFatouComponent E f U)
    {z₀ : OnePoint ℂ} (hlim : ∀ z ∈ U, Tendsto (fun n ↦ f^[n] z) atTop (𝓝 z₀)) :
    IsAccessibleFrom U z₀ := by
  have hU_pc : IsPathConnected U :=
    isPathConnected_of_isOpen_isConnected_onePoint hU.1.isOpen hU.1.isConnected
  obtain ⟨u₀, hu₀⟩ := hU.1.nonempty
  obtain ⟨p, hp_mem⟩ := hU_pc.joinedIn u₀ hu₀ (f u₀) (hU.2 hu₀)
  let K : Set (OnePoint ℂ) := Set.range p
  have hKU : K ⊆ U := by rintro _ ⟨t, rfl⟩; exact hp_mem t
  have hK_cpt : IsCompact K := isCompact_range p.continuous
  have hN := isNormalIterateOn_sphereFatouSet E f
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  have heqK : Equicontinuous (fun n (x : K) ↦ riemannSphereEquiv (f^[n] x.val)) :=
    (equicontinuous_restrict_iff (fun n ↦ riemannSphereEquiv ∘ f^[n])).mpr
      (hN.equicontinuousOn.mono (hKU.trans hU.1.subset_sphereFatouSet))
  have hpt : Tendsto (fun n (x : K) ↦ riemannSphereEquiv (f^[n] x.val)) atTop
      (𝓝 fun _ : K ↦ riemannSphereEquiv z₀) :=
    tendsto_pi_nhds.mpr fun x ↦
      riemannSphereEquiv.continuous.continuousAt.tendsto.comp (hlim x.val (hKU x.property))
  have hunif : TendstoUniformlyOn (fun n x ↦ riemannSphereEquiv (f^[n] x))
      (fun _ ↦ riemannSphereEquiv z₀) atTop K :=
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
      (UniformFun.tendsto_iff_tendstoUniformly.mp
        ((Equicontinuous.tendsto_uniformFun_iff_pi heqK atTop _).mpr hpt))
  let clampI : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  let Γ : ℝ → OnePoint ℂ := fun s ↦ f^[Nat.floor s] (p (clampI (s - (Nat.floor s : ℝ))))
  have hfn_cont : ∀ n : ℕ, ContinuousOn (f^[n]) U := fun n ↦ by
    have heq : ContinuousOn (riemannSphereEquiv ∘ f^[n]) U := fun x hx ↦
      (hN.equicontinuousOn x (hU.1.subset_sphereFatouSet hx)).continuousWithinAt n
        |>.mono hU.1.subset_sphereFatouSet
    exact (riemannSphereEquiv.symm.continuous.comp_continuousOn heq).congr
      fun _ _ ↦ (riemannSphereEquiv.left_inv _).symm
  have hΓ_piece : ∀ n : ℕ, EqOn Γ (fun s ↦ f^[n] (p (clampI (s - (n : ℝ)))))
      (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := fun n s hs ↦ by
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · have hfl : Nat.floor s = n :=
        (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hs.1)).mpr ⟨hs.1, hlt⟩
      simp [Γ, hfl]
    · have hfl : Nat.floor ((n : ℝ) + 1) = n + 1 := by
        rw [← Nat.cast_succ, Nat.floor_natCast]
      have h0 : clampI (((n : ℝ) + 1) - ((n + 1 : ℕ) : ℝ)) = 0 := by
        ext; simp [clampI]
      have h1 : clampI (((n : ℝ) + 1) - (n : ℝ)) = 1 := by
        ext; simp [clampI]
      simp only [Γ, hfl, h0, h1, Path.source, Path.target, Function.iterate_succ_apply]
  have hΓ_cont_piece : ∀ n : ℕ, ContinuousOn Γ (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := fun n ↦ by
    refine ContinuousOn.congr ?_ (hΓ_piece n)
    refine (hfn_cont n).comp ?_ (fun s _ ↦ hp_mem _)
    exact (p.continuous.comp (continuous_projIcc.comp (continuous_id.sub continuous_const)))
      |>.continuousOn
  have hΓ_cont : ContinuousOn Γ (Set.Ici 0) := by
    intro s hs
    let n : ℕ := Nat.floor s
    have hs_ge : (n : ℝ) ≤ s := Nat.floor_le hs
    have hs_lt : s < (n : ℝ) + 1 := Nat.lt_floor_add_one s
    by_cases h0 : n = 0
    · have hs_lt1 : s < 1 := by simpa [h0] using hs_lt
      have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ici 0] s := by
        refine Metric.mem_nhdsWithin_iff.mpr ?_
        refine ⟨(1 - s) / 2, by linarith, fun y ⟨hy_ball, hy_ge⟩ ↦ ⟨hy_ge, ?_⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy_ball
        linarith
      have hsub_icc : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc ((0 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 1) := by
        intro x hx; simp only [Nat.cast_zero, zero_add]; exact hx
      exact ((hΓ_cont_piece 0).mono hsub_icc).continuousWithinAt ⟨hs, hs_lt1.le⟩
        |>.mono_of_mem_nhdsWithin hmem
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hs_ge' : ((m : ℝ) + 1) ≤ s := by
        have : (n : ℝ) = ((m + 1 : ℕ) : ℝ) := by rw [hm]
        push_cast at this; linarith
      have hs_lt' : s < (m : ℝ) + 2 := by
        have : (n : ℝ) = ((m + 1 : ℕ) : ℝ) := by rw [hm]
        push_cast at this; linarith
      have hcomb : ContinuousOn Γ (Set.Icc (m : ℝ) ((m : ℝ) + 1) ∪
          Set.Icc ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1)) :=
        (hΓ_cont_piece m).union_of_isClosed (hΓ_cont_piece (m + 1)) isClosed_Icc isClosed_Icc
      have hunion_eq : Set.Icc (m : ℝ) ((m : ℝ) + 1) ∪
          Set.Icc ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1) =
          Set.Icc (m : ℝ) ((m : ℝ) + 2) := by
        ext x; push_cast; constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          rcases le_total x ((m : ℝ) + 1) with hle | hge
          · exact Or.inl ⟨h1, hle⟩
          · exact Or.inr ⟨hge, by linarith⟩
      rw [hunion_eq] at hcomb
      have hs_in : s ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 2) := ⟨by linarith, hs_lt'⟩
      exact (hcomb.continuousAt (Icc_mem_nhds hs_in.1 hs_in.2)).continuousWithinAt
  have hΓ_maps : MapsTo Γ (Set.Ici 0) U := fun s _ ↦ hU.2.iterate (Nat.floor s) (hp_mem _)
  let φ : ℝ → ℝ := fun t ↦ t / (1 - t)
  have hφ_cont : ContinuousOn φ (Set.Ico 0 1) := fun t ht ↦
    (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
      (sub_ne_zero.mpr ht.2.ne')).continuousWithinAt
  have hφ_maps : MapsTo φ (Set.Ico 0 1) (Set.Ici 0) := fun t ht ↦
    div_nonneg ht.1 (sub_nonneg.mpr ht.2.le)
  have hφ_top : Tendsto φ (𝓝[<] 1) atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    let δ : ℝ := 1 / (max b 0 + 2)
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : 1 - δ < 1 := by linarith
    refine Filter.mem_of_superset (Ioo_mem_nhdsLT hδ_lt) fun t ht ↦ ?_
    change b ≤ t / (1 - t)
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1t_lt : 1 - t < δ := by linarith [ht.1]
    rw [le_div_iff₀ h1t]
    have hmb : b ≤ max b 0 := le_max_left b 0
    have hmb0 : 0 ≤ max b 0 := le_max_right b 0
    have hmul : (max b 0 + 2) * (1 - t) < 1 := by
      have h1 : (max b 0 + 2) * δ = 1 := by dsimp [δ]; field_simp
      nlinarith
    nlinarith
  refine ⟨Γ ∘ φ, hΓ_cont.comp hφ_cont hφ_maps, hΓ_maps.comp hφ_maps, ?_⟩
  have htend_eq : Tendsto (fun t ↦ riemannSphereEquiv (Γ (φ t))) (𝓝[<] 1)
      (𝓝 (riemannSphereEquiv z₀)) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif ε hε)
    have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), (N : ℝ) ≤ φ t := hφ_top (eventually_ge_atTop (N : ℝ))
    filter_upwards [hev, Ico_mem_nhdsLT zero_lt_one] with t htN _
    have hflN : N ≤ Nat.floor (φ t) := Nat.le_floor htN
    have hdist := hN (Nat.floor (φ t)) hflN (p (clampI (φ t - (Nat.floor (φ t) : ℝ)))) ⟨_, rfl⟩
    simpa [Γ, dist_comm] using hdist
  have hret := riemannSphereEquiv.symm.continuous.continuousAt.tendsto.comp htend_eq
  simpa [Function.comp_def] using hret

/-- In every Baker domain, the attracting boundary singularity is accessible from the domain. -/
theorem IsBakerDomain.exists_accessible_singularity {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} (hB : IsBakerDomain E f U) :
    ∃ z₀ ∈ frontier U ∩ E, (∀ z ∈ U, Tendsto (fun n ↦ f^[n] z) atTop (𝓝 z₀)) ∧
      IsAccessibleFrom U z₀ := by
  obtain ⟨z₀, hz₀, hlim⟩ := hB.2
  exact ⟨z₀, hz₀, hlim, hB.1.isAccessibleFrom_of_tendsto hlim⟩

/-- In every parabolic basin, the attracting parabolic boundary fixed point is accessible from the
basin. -/
theorem IsParabolicBasin.exists_accessible_fixedPt {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} (hP : IsParabolicBasin E f U) :
    ∃ z₀ ∈ frontier U ∩ Eᶜ, f z₀ = z₀ ∧ (∀ z ∈ U, Tendsto (fun n ↦ f^[n] z) atTop (𝓝 z₀)) ∧
      IsAccessibleFrom U z₀ := by
  obtain ⟨z₀, hz₀, hfix, hlim⟩ := hP.2
  exact ⟨z₀, hz₀, hfix, hlim, hP.1.isAccessibleFrom_of_tendsto hlim⟩

/-- The **connectivity** of a subset $U \subseteq \widehat{\mathbb{C}}$, defined as the cardinality
(in $\mathbb{N}_\infty$) of the connected components of its complement $U^c$ in
$\widehat{\mathbb{C}}$. -/
noncomputable def sphereConnectivity (U : Set (OnePoint ℂ)) : ℕ∞ :=
  ENat.card (ConnectedComponents (Uᶜ : Set (OnePoint ℂ)))

theorem sphereConnectivity_def (U : Set (OnePoint ℂ)) :
    sphereConnectivity U = ENat.card (ConnectedComponents (Uᶜ : Set (OnePoint ℂ))) := rfl

@[simp]
theorem sphereConnectivity_univ : sphereConnectivity Set.univ = 0 := by
  rw [sphereConnectivity_def, compl_univ]
  have : IsEmpty (ConnectedComponents (∅ : Set (OnePoint ℂ))) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
  exact (ENat.card_eq_zero_iff_empty (ConnectedComponents (∅ : Set (OnePoint ℂ)))).mpr this

theorem sphereConnectivity_eq_one_iff_isConnected_compl {U : Set (OnePoint ℂ)} :
    sphereConnectivity U = 1 ↔ IsConnected Uᶜ := by
  rw [sphereConnectivity_def]
  constructor
  · intro hcard
    have hfin : Finite (ConnectedComponents (Uᶜ : Set (OnePoint ℂ))) := by
      by_contra hinf
      have : Infinite (ConnectedComponents (Uᶜ : Set (OnePoint ℂ))) :=
        not_finite_iff_infinite.mp hinf
      have htop := ENat.card_eq_top_of_infinite (α := ConnectedComponents (Uᶜ : Set (OnePoint ℂ)))
      rw [htop] at hcard; norm_num at hcard
    have hnat : Nat.card (ConnectedComponents (Uᶜ : Set (OnePoint ℂ))) = 1 := by
      have : (Nat.card (ConnectedComponents (Uᶜ : Set (OnePoint ℂ))) : ℕ∞) = 1 := by
        simpa [ENat.card_eq_coe_natCard] using hcard
      exact_mod_cast this
    obtain ⟨x, hx⟩ := (Nat.card_eq_one_iff_exists.mp hnat)
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe x
    have hne : Uᶜ.Nonempty := ⟨a.val, a.property⟩
    have : Nonempty (Uᶜ : Set (OnePoint ℂ)) := hne.to_subtype
    have : PreconnectedSpace (Uᶜ : Set (OnePoint ℂ)) := by
      refine ⟨fun u v hu hv hcov ⟨y, hy⟩ ⟨z, hz⟩ ↦ ?_⟩
      have hy_eq : ConnectedComponents.mk y = ConnectedComponents.mk a := hx _
      have hz_eq : ConnectedComponents.mk z = ConnectedComponents.mk a := hx _
      have hyz : connectedComponent y = connectedComponent z :=
        ConnectedComponents.coe_eq_coe.mp (hy_eq.trans hz_eq.symm)
      have hzin : z ∈ connectedComponent y := hyz ▸ mem_connectedComponent
      obtain ⟨w, hwC, hwu, hwv⟩ := isPreconnected_connectedComponent u v hu hv
        (fun w _ ↦ hcov (mem_univ w)) ⟨y, mem_connectedComponent, hy.2⟩ ⟨z, hzin, hz.2⟩
      exact ⟨w, ⟨mem_univ w, hwu, hwv⟩⟩
    exact ⟨hne, isPreconnected_iff_preconnectedSpace.mpr inferInstance⟩
  · intro hconn
    have : ConnectedSpace (Uᶜ : Set (OnePoint ℂ)) := isConnected_iff_connectedSpace.mp hconn
    have : Unique (ConnectedComponents (Uᶜ : Set (OnePoint ℂ))) :=
      ⟨⟨ConnectedComponents.mk (Classical.arbitrary (Uᶜ : Set (OnePoint ℂ)))⟩,
        fun y ↦ Subsingleton.elim _ _⟩
    exact ENat.card_eq_one_iff_unique.mpr ⟨‹_›⟩

/-- **Characterization (under standard Lean axioms) of simple connectivity on `OnePoint ℂ`**: a
proper open connected
subset $U \subsetneq \widehat{\mathbb{C}}$ is simply connected if and only if its spherical
connectivity equals $1$ (equivalently, $U^c$ is connected in $\widehat{\mathbb{C}}$). -/
theorem isSimplyConnected_iff_sphereConnectivity_eq_one {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    (hUc : IsConnected U) (hproper : U ≠ Set.univ) :
    IsSimplyConnected U ↔ sphereConnectivity U = 1 := by
  rw [sphereConnectivity_eq_one_iff_isConnected_compl]
  have ha : ∃ a : OnePoint ℂ, a ∉ U := by
    by_contra hall; push Not at hall; exact hproper (eq_univ_iff_forall.mpr hall)
  obtain ⟨a, haU⟩ := ha
  have hex : ∃ g : GL (Fin 2) ℂ, g • a = (∞ : OnePoint ℂ) := by
    by_cases ha_inf : a = (∞ : OnePoint ℂ)
    · exact ⟨1, by simp [ha_inf]⟩
    · obtain ⟨ca, rfl⟩ := OnePoint.ne_infty_iff_exists.mp ha_inf
      let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
        match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -ca
      have hdet : M.det ≠ 0 := by simp [M, Matrix.det_fin_two]
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, M]
  obtain ⟨g, hg⟩ := hex
  let h : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul g
  let U' : Set (OnePoint ℂ) := h '' U
  have hinf_notU' : (∞ : OnePoint ℂ) ∉ U' := by
    rintro ⟨x, hxU, hxg⟩
    have hx_eq : x = a := h.injective (hxg.trans hg.symm)
    exact haU (hx_eq ▸ hxU)
  have hU'_open : IsOpen U' := h.isOpenMap _ hU
  have hU'_conn : IsConnected U' := hUc.image h h.continuous.continuousOn
  let V : Set ℂ := OnePoint.some ⁻¹' U'
  have hU'_eq : U' = OnePoint.some '' V := by
    ext x; induction x using OnePoint.rec with
    | infty =>
      simp only [mem_image, OnePoint.coe_ne_infty, and_false, exists_false, iff_false]
      exact hinf_notU'
    | coe z => simp [V]
  have hV_open : IsOpen V := hU'_open.preimage OnePoint.continuous_coe
  have hV_conn : IsConnected V := by
    have hV_im : IsConnected (OnePoint.some '' V) := hU'_eq ▸ hU'_conn
    exact ⟨by obtain ⟨_, ⟨z, hz, rfl⟩⟩ := hV_im.nonempty; exact ⟨z, hz⟩,
      fun u v hu hv hcov ⟨z₁, hz₁, hzu⟩ ⟨z₂, hz₂, hzv⟩ ↦ by
        obtain ⟨_, ⟨w, hwV, rfl⟩, ⟨w₁, hw₁, hw₁e⟩, ⟨w₂, hw₂, hw₂e⟩⟩ := hV_im.isPreconnected
          (OnePoint.some '' u) (OnePoint.some '' v)
          (OnePoint.isOpenEmbedding_coe.isOpenMap _ hu)
          (OnePoint.isOpenEmbedding_coe.isOpenMap _ hv)
          (by rintro _ ⟨w, hw, rfl⟩; rcases hcov hw with h1 | h2
              · exact Or.inl ⟨w, h1, rfl⟩
              · exact Or.inr ⟨w, h2, rfl⟩)
          ⟨(z₁ : OnePoint ℂ), ⟨z₁, hz₁, rfl⟩, ⟨z₁, hzu, rfl⟩⟩
          ⟨(z₂ : OnePoint ℂ), ⟨z₂, hz₂, rfl⟩, ⟨z₂, hzv, rfl⟩⟩
        exact ⟨w, hwV, OnePoint.coe_injective hw₁e ▸ hw₁, OnePoint.coe_injective hw₂e ▸ hw₂⟩⟩
  have hsc_equiv : IsSimplyConnected U ↔ IsSimplyConnected V := by
    rw [← h.isSimplyConnected_image, show h '' U = OnePoint.some '' V from hU'_eq,
      OnePoint.isOpenEmbedding_coe.isEmbedding.isSimplyConnected_image]
  have hconn_equiv : IsConnected Uᶜ ↔ IsConnected U'ᶜ := by
    have hcompl : U'ᶜ = h '' Uᶜ := by
      ext x
      simp only [mem_compl_iff, mem_image, U']
      constructor
      · intro hx; refine ⟨h.symm x, fun hxU ↦ hx ⟨h.symm x, hxU, h.apply_symm_apply x⟩,
          h.apply_symm_apply x⟩
      · rintro ⟨y, hyc, rfl⟩ ⟨z, hzU, hzy⟩; exact hyc (h.injective hzy ▸ hzU)
    rw [hcompl]
    exact ⟨fun hc ↦ hc.image h h.continuous.continuousOn,
      fun hc ↦ by simpa [← image_comp] using hc.image h.symm h.symm.continuous.continuousOn⟩
  rw [hsc_equiv, hconn_equiv, TauCeti.isSimplyConnected_iff_filledHull_subset hV_open hV_conn]
  constructor
  · intro hfill
    refine ⟨⟨∞, hinf_notU'⟩, ?_⟩
    have hinf_in : (∞ : OnePoint ℂ) ∈ U'ᶜ := hinf_notU'
    have hsub_comp : ∀ x ∈ U'ᶜ, x ∈ connectedComponentIn U'ᶜ ∞ := by
      intro x hx
      induction x using OnePoint.rec with
      | infty => exact mem_connectedComponentIn hinf_in
      | coe z =>
        have hzVc : z ∈ Vᶜ := fun hzV ↦ hx (hU'_eq ▸ ⟨z, hzV, rfl⟩)
        let C : Set ℂ := connectedComponentIn Vᶜ z
        have hC_unbdd : ¬ Bornology.IsBounded C := fun hbdd ↦
          hzVc (hfill (TauCeti.mem_filledHull_iff.mpr hbdd))
        have hinf_cl : (∞ : OnePoint ℂ) ∈ closure (OnePoint.some '' C) := by
          rw [mem_closure_iff_nhds]
          intro W hW
          rw [OnePoint.hasBasis_nhds_infty.mem_iff] at hW
          obtain ⟨K, ⟨_, hK_cpt⟩, hK_sub⟩ := hW
          have hnot_sub : ¬ C ⊆ K := fun hsub ↦ hC_unbdd (hK_cpt.isBounded.subset hsub)
          obtain ⟨w, hwC, hwK⟩ := Set.not_subset.mp hnot_sub
          exact ⟨(w : OnePoint ℂ), hK_sub (Or.inl ⟨w, hwK, rfl⟩), ⟨w, hwC, rfl⟩⟩
        have hC_sub : OnePoint.some '' C ⊆ U'ᶜ := by
          rintro _ ⟨w, hwC, rfl⟩ hwU'
          obtain ⟨u, huV, huw⟩ := hU'_eq ▸ hwU'
          exact connectedComponentIn_subset Vᶜ z hwC (OnePoint.coe_injective huw ▸ huV)
        have hC_pre : IsPreconnected (insert (∞ : OnePoint ℂ) (OnePoint.some '' C)) :=
          ((isPreconnected_connectedComponentIn.image OnePoint.some
            OnePoint.continuous_coe.continuousOn).subset_closure
            (subset_insert (∞ : OnePoint ℂ) _) (insert_subset hinf_cl subset_closure))
        have hsub := hC_pre.subset_connectedComponentIn (mem_insert (∞ : OnePoint ℂ) _)
          (insert_subset hinf_in hC_sub)
        exact hsub (Or.inr ⟨z, mem_connectedComponentIn hzVc, rfl⟩)
    rw [show U'ᶜ = connectedComponentIn U'ᶜ ∞ from
      Subset.antisymm hsub_comp (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  · intro hU'c_conn z hz_fill
    by_contra hzV
    obtain ⟨W, hW_open, hCW, hW_cpt, hfr_disj⟩ :=
      hV_open.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier
        (Metric.isCompact_of_isClosed_isBounded hV_open.isClosed_compl.connectedComponentIn
          (TauCeti.mem_filledHull_iff.mp hz_fill))
    let A₁ : Set (OnePoint ℂ) := OnePoint.some '' W
    let A₂ : Set (OnePoint ℂ) := (OnePoint.some '' closure W)ᶜ
    have hA₁_open : IsOpen A₁ := OnePoint.isOpenEmbedding_coe.isOpenMap _ hW_open
    have hA₂_open : IsOpen A₂ := (hW_cpt.image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hcov : U'ᶜ ⊆ A₁ ∪ A₂ := by
      intro x hx
      induction x using OnePoint.rec with
      | infty => exact Or.inr (by rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw)
      | coe w =>
        by_cases hwW : w ∈ W
        · exact Or.inl ⟨w, hwW, rfl⟩
        · refine Or.inr fun ⟨u, hu_cl, huw⟩ ↦ ?_
          have hu_eq : u = w := OnePoint.coe_injective huw
          have hw_fr : w ∈ frontier W := ⟨hu_eq ▸ hu_cl, fun hw_int ↦ hwW (interior_subset hw_int)⟩
          have hwV : w ∈ V := by
            by_contra hwVc; exact disjoint_left.mp hfr_disj hw_fr hwVc
          exact hx (hU'_eq ▸ ⟨w, hwV, rfl⟩)
    obtain ⟨y, hyU'c, hy1, hy2⟩ := hU'c_conn.isPreconnected A₁ A₂ hA₁_open hA₂_open hcov
      ⟨(z : OnePoint ℂ), fun hzU' ↦ by
          obtain ⟨u, huV, huz⟩ := hU'_eq ▸ hzU'; exact hzV (OnePoint.coe_injective huz ▸ huV),
        ⟨z, hCW (mem_connectedComponentIn hzV), rfl⟩⟩
      ⟨∞, hinf_notU', by rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw⟩
    obtain ⟨w, hwW, rfl⟩ := hy1
    exact hy2 ⟨w, subset_closure hwW, rfl⟩

/-- The open unit disc inside `OnePoint ℂ` is simply connected. -/
theorem isSimplyConnected_unitBall_onePoint :
    IsSimplyConnected (OnePoint.some '' Metric.ball (0 : ℂ) 1) := by
  rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isSimplyConnected_image]
  exact (convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, Metric.mem_ball_self zero_lt_one⟩

/-- The spherical connectivity of the open unit disc is `1`. -/
theorem sphereConnectivity_unitBall_onePoint :
    sphereConnectivity (OnePoint.some '' Metric.ball (0 : ℂ) 1) = 1 := by
  have hopen : IsOpen (OnePoint.some '' Metric.ball (0 : ℂ) 1) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hconn : IsConnected (OnePoint.some '' Metric.ball (0 : ℂ) 1) :=
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, Metric.mem_ball_self zero_lt_one⟩).image _
      OnePoint.continuous_coe.continuousOn
  have hproper : OnePoint.some '' Metric.ball (0 : ℂ) 1 ≠ Set.univ := fun h ↦ by
    have hmem : (∞ : OnePoint ℂ) ∈ OnePoint.some '' Metric.ball (0 : ℂ) 1 :=
      h ▸ mem_univ (∞ : OnePoint ℂ)
    obtain ⟨w, -, hw⟩ := hmem; exact OnePoint.coe_ne_infty w hw
  exact (isSimplyConnected_iff_sphereConnectivity_eq_one hopen hconn hproper).mp
    isSimplyConnected_unitBall_onePoint

/-- **Base Case (under standard Lean axioms) (Rational Maps, $E = \emptyset$)**: for every globally
holomorphic
class-$\mathbb{K}$ map (`IsClassK ∅ f`) and $k \ge 1$, the spherical Fatou set of $f^{[k]}$ equals
the spherical Fatou set of $f$. -/
theorem IsClassK.sphereFatouSet_iterate_eq_of_empty {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK ∅ f) {k : ℕ} (hk : 1 ≤ k) :
    sphereFatouSet ∅ (f^[k]) = sphereFatouSet ∅ f := by
  refine Subset.antisymm ?_ ?_
  · let W : Set (OnePoint ℂ) := sphereFatouSet ∅ (f^[k])
    have hW_open : IsOpen W := isOpen_sphereFatouSet ∅ (f^[k])
    have hNW := isNormalIterateOn_sphereFatouSet ∅ (f^[k])
    refine subset_sphereFatouSet_of_isNormalIterateOn hW_open ⟨by simp, fun _ ↦ by simp, ?_⟩
    let M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    have : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_sphere _ 1)
    have hfr_ucont : ∀ r : ℕ, UniformContinuous (fun p : M ↦
        riemannSphereEquiv (f^[r] (riemannSphereEquiv.symm p))) := fun r ↦
      CompactSpace.uniformContinuous_of_continuous
        (riemannSphereEquiv.continuous.comp
          ((((hf.mdifferentiableOn_iterate_iterateDom r).continuousOn.mono
            (fun _ _ ↦ by simp [iterateDom_def])).comp
            riemannSphereEquiv.symm.continuous.continuousOn
            (mapsTo_univ _ _) |> continuousOn_univ.mp)))
    intro x₀ hx₀ U hU
    have hfin : ∀ r ∈ Finset.range k, ∃ V ∈ uniformity M,
        ∀ p q : M, (p, q) ∈ V →
          (riemannSphereEquiv (f^[r] (riemannSphereEquiv.symm p)),
           riemannSphereEquiv (f^[r] (riemannSphereEquiv.symm q))) ∈ U := fun r _ ↦
      ⟨_, (hfr_ucont r) hU, fun _ _ hpq ↦ hpq⟩
    choose V hV_mem hV_spec using hfin
    let V₀ : Set (M × M) := ⋂ r : Finset.range k, V r.val r.property
    have hV₀_mem : V₀ ∈ uniformity M := Filter.iInter_mem.mpr fun r ↦ hV_mem r.val r.property
    filter_upwards [hNW.equicontinuousOn x₀ hx₀ V₀ hV₀_mem] with y hy n
    have hdiv : n = n % k + k * (n / k) := by rw [add_comm, Nat.div_add_mod]
    have hrem : n % k ∈ Finset.range k := Finset.mem_range.mpr (Nat.mod_lt n (by omega))
    have hyr : (riemannSphereEquiv ((f^[k])^[n / k] x₀),
        riemannSphereEquiv ((f^[k])^[n / k] y)) ∈ V (n % k) hrem :=
      mem_iInter.mp (hy (n / k)) ⟨n % k, hrem⟩
    have hstep := hV_spec (n % k) hrem _ _ hyr
    rw [riemannSphereEquiv.symm_apply_apply, riemannSphereEquiv.symm_apply_apply,
      ← Function.iterate_mul, ← Function.iterate_add_apply, ← hdiv,
      ← Function.iterate_add_apply, ← hdiv] at hstep
    exact hstep
  · have hN := isNormalIterateOn_sphereFatouSet ∅ f
    refine subset_sphereFatouSet_of_isNormalIterateOn (isOpen_sphereFatouSet ∅ f)
      ⟨by simp, fun _ ↦ by simp, fun x hx W hW ↦ ?_⟩
    filter_upwards [hN.equicontinuousOn x hx W hW] with y hy n
    rw [← Function.iterate_mul]
    exact hy (k * n)

/-- **Base Case (under standard Lean axioms) (Rational Maps, $E = \emptyset$)**: Julia-set iterate
invariance for
globally holomorphic class-$\mathbb{K}$ maps. -/
theorem IsClassK.sphereJuliaSet_iterate_eq_of_empty {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK ∅ f) {k : ℕ} (hk : 1 ≤ k) :
    sphereJuliaSet ∅ (f^[k]) = sphereJuliaSet ∅ f := by
  simp only [sphereJuliaSet_def, hf.sphereFatouSet_iterate_eq_of_empty hk]

end MobiusHermanAccessibleConnectivity

/-! ### Base-Case (under standard Lean axioms) and Hypothesis-Sharpness Witnesses -/

section BaseCaseAndSharpnessWitnesses

/-- Base case (`sqSphere`): every iterate of `sqSphere` is class $\mathbb{K}$ with
$E = \emptyset$. -/
theorem isClassK_sqSphere_iterate (k : ℕ) : IsClassK ∅ (sqSphere^[k]) := by
  have heq : sqSphere^[k] = powSphere (2 ^ k) := by
    induction k with
    | zero =>
      funext x; induction x using OnePoint.rec <;> simp
    | succ k ih =>
      funext x
      rw [Function.iterate_succ_apply', ih]
      induction x using OnePoint.rec with
      | infty => simp
      | coe z => simp [powSphere_coe, sqSphere_coe, ← pow_mul, ← pow_succ]
  rw [heq]
  exact isClassK_powSphere (Nat.one_le_two_pow)

/-- Base case (`sqSphere`): Fatou-set iterate invariance holds under standard Lean axioms. -/
theorem sphereFatouSet_sqSphere_iterate {k : ℕ} (hk : 1 ≤ k) :
    sphereFatouSet ∅ (sqSphere^[k]) = sphereFatouSet ∅ sqSphere :=
  isClassK_sqSphere.sphereFatouSet_iterate_eq_of_empty hk

/-- Base case (`sqSphere`): Julia-set iterate invariance holds under standard Lean axioms. -/
theorem sphereJuliaSet_sqSphere_iterate {k : ℕ} (hk : 1 ≤ k) :
    sphereJuliaSet ∅ (sqSphere^[k]) = sphereJuliaSet ∅ sqSphere :=
  isClassK_sqSphere.sphereJuliaSet_iterate_eq_of_empty hk

/-- Base case (`sqSphere`): `1` is a repelling fixed point with multiplier norm $2 > 1$. -/
theorem repelling_fixedPt_one_sqSphere :
    IsPeriodicPt sqSphere 1 ((1 : ℂ) : OnePoint ℂ) ∧
      1 < @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) (sqSphere^[1]) ((1 : ℂ) : OnePoint ℂ) (1 : ℂ)) := by
  refine ⟨by simp [IsPeriodicPt, IsFixedPt], ?_⟩
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) sqSphere ((1 : ℂ) : OnePoint ℂ) :=
    mdifferentiable_powSphere (d := 2) (by omega) _
  have hφ : chartAt ℂ (sqSphere ((1 : ℂ) : OnePoint ℂ)) ∘ sqSphere ∘
      (chartAt ℂ ((1 : ℂ) : OnePoint ℂ)).symm =ᶠ[𝓝 (chartAt ℂ ((1 : ℂ) : OnePoint ℂ)
        ((1 : ℂ) : OnePoint ℂ))] (fun z : ℂ ↦ z ^ 2) := by
    filter_upwards with z; simp
  have hderiv : HasDerivAt (fun z : ℂ ↦ z ^ 2) 2
      (chartAt ℂ ((1 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)) := by
    simpa using (hasDerivAt_pow 2 (1 : ℂ))
  have hmf : @Eq ℂ (mfderiv 𝓘(ℂ) 𝓘(ℂ) sqSphere ((1 : ℂ) : OnePoint ℂ) (1 : ℂ)) (2 : ℂ) := by
    rw [hmd.mfderiv_eq_fderiv_extChartAt_conj rfl]
    change fderiv ℂ (chartAt ℂ (sqSphere ((1 : ℂ) : OnePoint ℂ)) ∘ sqSphere ∘
        (chartAt ℂ ((1 : ℂ) : OnePoint ℂ)).symm)
        (chartAt ℂ ((1 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)) (1 : ℂ) = (2 : ℂ)
    rw [(hderiv.hasFDerivAt.congr_of_eventuallyEq hφ).fderiv]
    simp
  rw [Function.iterate_one, show @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) sqSphere
    ((1 : ℂ) : OnePoint ℂ) (1 : ℂ)) = ‖(2 : ℂ)‖ from congrArg (@norm ℂ _) hmf]
  norm_num

/-- Sharpness witness 1 (`id`): `id` belongs to class $\mathbb{K}$ with $E = \emptyset$. -/
theorem isClassK_id : IsClassK ∅ (id : OnePoint ℂ → OnePoint ℂ) :=
  isMobiusSphere_id.isClassK_empty

/-- Sharpness witness 1 (`id`): $\mathcal{F}(\emptyset, \mathrm{id}) = \widehat{\mathbb{C}}$. -/
theorem sphereFatouSet_id : sphereFatouSet ∅ (id : OnePoint ℂ → OnePoint ℂ) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun z ↦
    subset_sphereFatouSet_of_isNormalIterateOn isOpen_univ ⟨by simp, fun _ ↦ by simp, ?_⟩
      (mem_univ z)
  intro x _ W hW
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_uniformity_dist.mp hW
  have hcont : ∀ᶠ y in 𝓝 x, dist (riemannSphereEquiv x) (riemannSphereEquiv y) < ε :=
    Metric.tendsto_nhds.mp riemannSphereEquiv.continuous.continuousAt.tendsto ε hε |>.mono
      fun _ hy ↦ by simpa only [dist_comm] using hy
  filter_upwards [mem_nhdsWithin_of_mem_nhds hcont] with y hy n
  refine hεW ?_
  simpa only [Function.iterate_id, id_eq, Function.comp_apply] using hy

/-- Sharpness witness 1 (`id`): $\mathcal{J}(\emptyset, \mathrm{id}) = \emptyset$, refuting
nonemptiness of the Julia set when the non-Möbius hypothesis is dropped. -/
theorem sphereJuliaSet_id : sphereJuliaSet ∅ (id : OnePoint ℂ → OnePoint ℂ) = ∅ := by
  simp [sphereJuliaSet_def, sphereFatouSet_id]

/-- Sharpness witness 1 (`id`): `Set.univ` is an invariant Fatou component of `id`. -/
theorem isInvariantFatouComponent_id_univ :
    IsInvariantFatouComponent ∅ (id : OnePoint ℂ → OnePoint ℂ) Set.univ := by
  refine ⟨⟨(∞ : OnePoint ℂ), by simp [sphereFatouSet_id], ?_⟩, mapsTo_univ _ _⟩
  rw [sphereFatouSet_id, connectedComponentIn_univ]
  have hfin : (1 : Cardinal) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : Cardinal) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hrk : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank]; exact hfin
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hrk 0 zero_le_one)
  have hpre : IsPreconnected (Set.univ : Set (OnePoint ℂ)) := by
    have him : IsPreconnected
        ((riemannSphereEquiv.symm :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → OnePoint ℂ) '' Set.univ) :=
      isPreconnected_univ.image _ riemannSphereEquiv.symm.continuous.continuousOn
    simpa [Set.image_univ, riemannSphereEquiv.symm.surjective.range_eq] using him
  exact (eq_univ_of_univ_subset (hpre.subset_connectedComponent (mem_univ (∞ : OnePoint ℂ)))).symm

/-- Sharpness witness 1 (`id`): `Set.univ` is a 1-periodic Fatou component of `id` with
connectivity $0 \notin \{1, 2, \infty\}$ and outside all five BDH Theorem C classes, demonstrating
sharpness of the non-Möbius hypothesis in both BDH Theorem C and Bolsch's Connectivity Theorem. -/
theorem sharpness_id_classification_and_connectivity :
    (¬ IsAttractingBasin ∅ id Set.univ ∧ ¬ IsParabolicBasin ∅ id Set.univ ∧
      ¬ IsSiegelDisk ∅ id Set.univ ∧ ¬ IsHermanRing ∅ id Set.univ ∧
      ¬ IsBakerDomain ∅ id Set.univ) ∧
    (sphereConnectivity (Set.univ : Set (OnePoint ℂ)) ≠ 1 ∧
      sphereConnectivity (Set.univ : Set (OnePoint ℂ)) ≠ 2 ∧
      sphereConnectivity (Set.univ : Set (OnePoint ℂ)) ≠ ⊤) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by simp [sphereConnectivity_univ]⟩
  · rintro ⟨-, z₀, -, -, hlt, -⟩
    have hid : ((mfderiv 𝓘(ℂ) 𝓘(ℂ) (id : OnePoint ℂ → OnePoint ℂ) z₀ :
        TangentSpace 𝓘(ℂ) z₀ →L[ℂ] TangentSpace 𝓘(ℂ) z₀) (1 : ℂ) : ℂ) = (1 : ℂ) := by
      rw [mfderiv_id]; rfl
    rw [hid, norm_one] at hlt; exact lt_irrefl 1 hlt
  · rintro ⟨-, z₀, hz₀, -, -⟩; simp at hz₀
  · rintro ⟨-, φ, θ, hirr, hbij, -, hconj⟩
    let w : ℂ := ((1 / 2 : ℝ) : ℂ)
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by norm_num [w]
    let lam : ℂ := Complex.exp (2 * Real.pi * θ * Complex.I)
    have hlam : ‖lam‖ = 1 := by
      simpa [lam, mul_assoc] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ)
    have hlw_ball : lam * w ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right, norm_mul, hlam, w] using
        (by norm_num : (1 / 2 : ℝ) < 1)
    exact not_irrational_of_exp_two_pi_mul_eq (by norm_num [w])
      (hbij.injOn hlw_ball hw_ball (hconj w hw_ball).symm) hirr
  · rintro ⟨-, r, φ, θ, hr0, hr1, hirr, hbij, -, hconj⟩
    let w : ℂ := ((r + 1) / 2 : ℝ)
    have hw_norm : ‖w‖ = (r + 1) / 2 := by
      dsimp [w]
      rw [Complex.norm_of_nonneg (by linarith : 0 ≤ (r + 1) / 2)]
    have hwA : w ∈ {u : ℂ | r < ‖u‖ ∧ ‖u‖ < 1} := by simp [hw_norm]; constructor <;> linarith
    let lam : ℂ := Complex.exp (2 * Real.pi * θ * Complex.I)
    have hlam : ‖lam‖ = 1 := by
      simpa [lam, mul_assoc] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ)
    have hlwA : lam * w ∈ {u : ℂ | r < ‖u‖ ∧ ‖u‖ < 1} := by
      simp only [mem_ofPred_eq, norm_mul, hlam, one_mul]; exact hwA
    exact not_irrational_of_exp_two_pi_mul_eq (norm_ne_zero_iff.mp (by linarith [hwA.1]))
      (hbij.injOn hlwA hwA (hconj w hwA).symm) hirr
  · rintro ⟨-, z₀, hz₀, -⟩; simp at hz₀

/-- Translation $z \mapsto z + a$ extended to `OnePoint ℂ` by $\infty \mapsto \infty$. -/
def transSphere (a : ℂ) : OnePoint ℂ → OnePoint ℂ := onePointExtend (· + a)

theorem transSphere_def (a : ℂ) : transSphere a = onePointExtend (· + a) := rfl

@[simp, grind =]
theorem transSphere_coe (a z : ℂ) :
    transSphere a (z : OnePoint ℂ) = ((z + a : ℂ) : OnePoint ℂ) := rfl

@[simp, grind =]
theorem transSphere_infty (a : ℂ) : transSphere a (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := rfl

/-- Every translation `Dynamics.transSphere a` is a Möbius transformation. -/
theorem isMobiusSphere_transSphere (a : ℂ) : IsMobiusSphere (transSphere a) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => a
    | 1, 0 => 0
    | 1, 1 => 1
  have hdet : M.det ≠ 0 := by simp [M, Matrix.det_fin_two]
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, ?_⟩
  funext x
  induction x using OnePoint.rec with
  | infty =>
    rw [transSphere_infty, OnePoint.smul_infty_eq_ite]
    have h10 : (Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet :
        Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by simp [M]
    simp [h10]
  | coe z =>
    rw [transSphere_coe, OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, M]

/-- Every translation `Dynamics.transSphere a` belongs to class $\mathbb{K}$ with
$E = \emptyset$. -/
theorem isClassK_transSphere (a : ℂ) : IsClassK ∅ (transSphere a) :=
  (isMobiusSphere_transSphere a).isClassK_empty

private lemma transSphere_iterate_coe (a : ℂ) (n : ℕ) (z : ℂ) :
    (transSphere a)^[n] (z : OnePoint ℂ) = ((z + (n : ℂ) * a : ℂ) : OnePoint ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, transSphere_coe]
    congr 1; push_cast; ring

private lemma transSphere_iterate_infty (a : ℂ) (n : ℕ) :
    (transSphere a)^[n] (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, transSphere_infty]

/-- Sharpness witness 2 (`transSphere 1`):
$\mathcal{F}(\emptyset, z \mapsto z + 1) = \mathbb{C}$. -/
theorem sphereFatouSet_transSphere_one :
    sphereFatouSet ∅ (transSphere 1) = {(∞ : OnePoint ℂ)}ᶜ := by
  refine Subset.antisymm ?_ ?_
  · intro x hxF hx_inf
    obtain rfl : x = (∞ : OnePoint ℂ) := hx_inf
    have hne : riemannSphereEquiv ((0 : ℂ) : OnePoint ℂ) ≠ riemannSphereEquiv (∞ : OnePoint ℂ) :=
      fun h ↦ OnePoint.coe_ne_infty (0 : ℂ) (riemannSphereEquiv.injective h)
    let ε : ℝ := dist (riemannSphereEquiv ((0 : ℂ) : OnePoint ℂ))
      (riemannSphereEquiv (∞ : OnePoint ℂ))
    have hε : 0 < ε := dist_pos.mpr hne
    have heq := (isNormalIterateOn_sphereFatouSet ∅ (transSphere 1)).equicontinuousOn
      (∞ : OnePoint ℂ) hxF _ (Metric.dist_mem_uniformity hε)
    rw [(isOpen_sphereFatouSet ∅ (transSphere 1)).nhdsWithin_eq hxF] at heq
    have htend : Tendsto (fun m : ℕ ↦ ((-(m : ℂ) : ℂ) : OnePoint ℂ)) atTop
        (𝓝 (∞ : OnePoint ℂ)) := by
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      simpa using tendsto_natCast_atTop_atTop (R := ℝ)
    obtain ⟨m, hm⟩ := (htend.eventually heq).exists
    have hlt : dist (riemannSphereEquiv ((transSphere 1)^[m] (∞ : OnePoint ℂ)))
        (riemannSphereEquiv ((transSphere 1)^[m] ((-(m : ℂ) : ℂ) : OnePoint ℂ))) < ε := hm m
    rw [transSphere_iterate_infty, transSphere_iterate_coe, mul_one, neg_add_cancel] at hlt
    rw [dist_comm] at hlt
    exact lt_irrefl ε hlt
  · intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z₀ =>
      let B : Set (OnePoint ℂ) := OnePoint.some '' Metric.ball z₀ 1
      have hB_open : IsOpen B := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
      refine subset_sphereFatouSet_of_isNormalIterateOn hB_open
        ⟨by simp, fun _ ↦ by simp, ?_⟩ ⟨z₀, Metric.mem_ball_self zero_lt_one, rfl⟩
      rintro _ ⟨w₀, hw₀, rfl⟩ W hW
      obtain ⟨ε, hε, hεW⟩ := Metric.mem_uniformity_dist.mp hW
      have hcont_inf : ContinuousAt riemannSphereEquiv (∞ : OnePoint ℂ) :=
        riemannSphereEquiv.continuous.continuousAt
      obtain ⟨V_inf, hV_inf_nhds, hV_inf_ball⟩ : ∃ V ∈ 𝓝 (∞ : OnePoint ℂ),
          ∀ u ∈ V, dist (riemannSphereEquiv u) (riemannSphereEquiv (∞ : OnePoint ℂ)) < ε / 2 :=
        ⟨_, Metric.tendsto_nhds.mp hcont_inf.tendsto (ε / 2) (by positivity), fun _ h ↦ h⟩
      rw [OnePoint.hasBasis_nhds_infty.mem_iff] at hV_inf_nhds
      obtain ⟨K, ⟨_, hK_cpt⟩, hK_sub⟩ := hV_inf_nhds
      obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℂ)
      let N : ℕ := Nat.floor (max R 0 + ‖z₀‖ + 2) + 1
      have hfin : ∀ᶠ y in 𝓝[B] (w₀ : OnePoint ℂ), ∀ m ∈ Finset.range N,
          dist (riemannSphereEquiv ((transSphere 1)^[m] (w₀ : OnePoint ℂ)))
            (riemannSphereEquiv ((transSphere 1)^[m] y)) < ε := by
        have hcont_m : ∀ m : ℕ, ContinuousAt (fun y : OnePoint ℂ ↦
            dist (riemannSphereEquiv ((transSphere 1)^[m] (w₀ : OnePoint ℂ)))
              (riemannSphereEquiv ((transSphere 1)^[m] y))) (w₀ : OnePoint ℂ) := fun m ↦
          continuousAt_const.dist (riemannSphereEquiv.continuous.continuousAt.comp
            (((isMobiusSphere_transSphere 1).mdifferentiable.continuous.iterate m).continuousAt))
        exact mem_nhdsWithin_of_mem_nhds ((Filter.eventually_all_finset (Finset.range N)).mpr
          fun m _ ↦ by
            have ht : Tendsto (fun y : OnePoint ℂ ↦
                dist (riemannSphereEquiv ((transSphere 1)^[m] (w₀ : OnePoint ℂ)))
                  (riemannSphereEquiv ((transSphere 1)^[m] y))) (𝓝 (w₀ : OnePoint ℂ)) (𝓝 0) := by
              simpa using (hcont_m m).tendsto
            simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using Metric.tendsto_nhds.mp ht ε hε)
      filter_upwards [hfin, self_mem_nhdsWithin] with y hy_fin hyB n
      refine hεW ?_
      by_cases hn : n < N
      · exact hy_fin n (Finset.mem_range.mpr hn)
      · obtain ⟨w, hwB, rfl⟩ := hyB
        have htail : ∀ u ∈ Metric.ball z₀ 1,
            dist (riemannSphereEquiv ((transSphere 1)^[n] (u : OnePoint ℂ)))
              (riemannSphereEquiv (∞ : OnePoint ℂ)) < ε / 2 := fun u hu ↦ by
          rw [transSphere_iterate_coe, mul_one]
          refine hV_inf_ball _ (hK_sub (Or.inl ⟨u + (n : ℂ), fun hmem ↦ ?_, rfl⟩))
          have huK : ‖u + (n : ℂ)‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
          have hu_le : ‖u‖ < ‖z₀‖ + 1 := by
            rw [Metric.mem_ball, dist_eq_norm] at hu
            calc ‖u‖ = ‖(u - z₀) + z₀‖ := by ring_nf
              _ ≤ ‖u - z₀‖ + ‖z₀‖ := norm_add_le _ _
              _ < 1 + ‖z₀‖ := by linarith
              _ = ‖z₀‖ + 1 := by ring
          have hn_ge : max R 0 + ‖z₀‖ + 2 < (n : ℝ) := by
            have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast not_lt.mp hn
            have h2 : max R 0 + ‖z₀‖ + 2 < (N : ℝ) := by
              dsimp [N]; exact_mod_cast Nat.lt_floor_add_one (max R 0 + ‖z₀‖ + 2)
            linarith
          have htri : (n : ℝ) ≤ ‖u + (n : ℂ)‖ + ‖u‖ := by
            calc (n : ℝ) = ‖(n : ℂ)‖ := by simp
              _ = ‖(u + (n : ℂ)) - u‖ := by ring_nf
              _ ≤ ‖u + (n : ℂ)‖ + ‖u‖ := norm_sub_le _ _
          linarith [le_max_left R 0]
        calc dist (riemannSphereEquiv ((transSphere 1)^[n] (w₀ : OnePoint ℂ)))
              (riemannSphereEquiv ((transSphere 1)^[n] (w : OnePoint ℂ)))
            ≤ dist (riemannSphereEquiv ((transSphere 1)^[n] (w₀ : OnePoint ℂ)))
                (riemannSphereEquiv (∞ : OnePoint ℂ)) +
              dist (riemannSphereEquiv (∞ : OnePoint ℂ))
                (riemannSphereEquiv ((transSphere 1)^[n] (w : OnePoint ℂ))) := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := by
              rw [dist_comm (riemannSphereEquiv (∞ : OnePoint ℂ))]
              exact add_lt_add (htail w₀ hw₀) (htail w hwB)
          _ = ε := add_halves ε

/-- Sharpness witness 2 (`transSphere 1`):
$\mathcal{J}(\emptyset, z \mapsto z + 1) = \{\infty\}$. -/
theorem sphereJuliaSet_transSphere_one :
    sphereJuliaSet ∅ (transSphere 1) = {(∞ : OnePoint ℂ)} := by
  simp [sphereJuliaSet_def, sphereFatouSet_transSphere_one]

/-- Sharpness witness 2 (`transSphere 1`): the Julia set $\{\infty\}$ is a singleton and hence not
perfect, refuting perfection of $\mathcal{J}(f)$ in BDH Theorem A when the non-Möbius hypothesis
is dropped. -/
theorem not_perfect_sphereJuliaSet_transSphere_one :
    ¬ Perfect (sphereJuliaSet ∅ (transSphere 1)) := by
  rw [sphereJuliaSet_transSphere_one]
  intro hP
  obtain ⟨y, ⟨_, hy⟩, hne⟩ := preperfect_iff_nhds.mp hP.preperfect (∞ : OnePoint ℂ)
    (mem_singleton (∞ : OnePoint ℂ)) Set.univ univ_mem
  exact hne hy

/-- Sharpness witness 2 (`transSphere 1`): `transSphere 1` has no repelling periodic points (its
only periodic point is $\infty$ with multiplier norm $1$), refuting density of repelling periodic
points in $\mathcal{J}(f)$ in BDH Theorem A when the non-Möbius hypothesis is dropped. -/
theorem no_repelling_periodicPt_transSphere_one {p : ℕ} (hp : 0 < p) {z : OnePoint ℂ}
    (hper : IsPeriodicPt (transSphere 1) p z) :
    z = (∞ : OnePoint ℂ) ∧
      @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) ((transSphere 1)^[p]) z (1 : ℂ)) = 1 := by
  have hz_inf : z = (∞ : OnePoint ℂ) := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe w =>
      have heq : (transSphere 1)^[p] (w : OnePoint ℂ) = (w : OnePoint ℂ) := hper.eq
      rw [transSphere_iterate_coe, mul_one] at heq
      have h0 : (p : ℂ) = 0 := by simpa using congrArg (· - w) (OnePoint.coe_injective heq)
      exact absurd (Nat.cast_eq_zero.mp h0) hp.ne'
  subst hz_inf
  refine ⟨rfl, ?_⟩
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((transSphere 1)^[p]) (∞ : OnePoint ℂ) :=
    ((isClassK_transSphere 1).mdifferentiableOn_iterate_iterateDom p (∞ : OnePoint ℂ)
      (by simp [iterateDom_def]))
      |>.mdifferentiableAt ((isClassK_transSphere 1).isOpen_iterateDom p |>.mem_nhds
        (by simp [iterateDom_def]))
  have hφ : chartAt ℂ (((transSphere 1)^[p]) (∞ : OnePoint ℂ)) ∘ (transSphere 1)^[p] ∘
      (chartAt ℂ (∞ : OnePoint ℂ)).symm =ᶠ[𝓝 (chartAt ℂ (∞ : OnePoint ℂ) (∞ : OnePoint ℂ))]
      (fun w : ℂ ↦ w / (1 + (p : ℂ) * w)) := by
    have hopen : IsOpen {w : ℂ | 1 + (p : ℂ) * w ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
    have h0_mem : (chartAt ℂ (∞ : OnePoint ℂ) (∞ : OnePoint ℂ)) ∈
        {w : ℂ | 1 + (p : ℂ) * w ≠ 0} := by
      change (1 : ℂ) + (p : ℂ) * OnePoint.invChart (∞ : OnePoint ℂ) ≠ 0
      simp
    filter_upwards [hopen.mem_nhds h0_mem] with w hw
    simp only [transSphere_iterate_infty, Function.comp_apply]
    change OnePoint.invChart ((transSphere 1)^[p] (OnePoint.invChart.symm w)) =
      w / (1 + (p : ℂ) * w)
    by_cases hw0 : w = 0
    · simp [hw0, transSphere_iterate_infty]
    · rw [OnePoint.invChart_symm_of_ne_zero hw0, transSphere_iterate_coe, mul_one,
        OnePoint.invChart_coe]
      field_simp [hw0, hw]
  have hderiv : HasDerivAt (fun w : ℂ ↦ w / (1 + (p : ℂ) * w)) 1
      (chartAt ℂ (∞ : OnePoint ℂ) (∞ : OnePoint ℂ)) := by
    change HasDerivAt (fun w : ℂ ↦ w / (1 + (p : ℂ) * w)) 1 (OnePoint.invChart (∞ : OnePoint ℂ))
    rw [OnePoint.invChart_infty]
    have hden : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + (p : ℂ) * w) (p : ℂ) (0 : ℂ) := by
      have h1 : HasDerivAt (fun _ : ℂ ↦ (1 : ℂ)) 0 (0 : ℂ) := hasDerivAt_const (0 : ℂ) (1 : ℂ)
      have h2 : HasDerivAt (fun w : ℂ ↦ (p : ℂ) * w) ((p : ℂ) * 1) (0 : ℂ) :=
        (hasDerivAt_id (0 : ℂ)).const_mul (p : ℂ)
      have h12 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + (p : ℂ) * w) (0 + (p : ℂ) * 1) (0 : ℂ) :=
        h1.add h2
      simpa using h12
    have hdiv : HasDerivAt (fun w : ℂ ↦ w / ((1 : ℂ) + (p : ℂ) * w))
        ((1 * (1 + (p : ℂ) * 0) - 0 * (p : ℂ)) / (1 + (p : ℂ) * 0) ^ 2) (0 : ℂ) :=
      (hasDerivAt_id (0 : ℂ)).div hden (by simp)
    have hval : (1 * ((1 : ℂ) + (p : ℂ) * 0) - 0 * (p : ℂ)) / ((1 : ℂ) + (p : ℂ) * 0) ^ 2 = 1 := by
      simp
    rwa [hval] at hdiv
  have hmf : @Eq ℂ (mfderiv 𝓘(ℂ) 𝓘(ℂ) ((transSphere 1)^[p]) (∞ : OnePoint ℂ) (1 : ℂ))
      (1 : ℂ) := by
    rw [hmd.mfderiv_eq_fderiv_extChartAt_conj rfl]
    change fderiv ℂ (chartAt ℂ (((transSphere 1)^[p]) (∞ : OnePoint ℂ)) ∘ (transSphere 1)^[p] ∘
        (chartAt ℂ (∞ : OnePoint ℂ)).symm)
        (chartAt ℂ (∞ : OnePoint ℂ) (∞ : OnePoint ℂ)) (1 : ℂ) = (1 : ℂ)
    rw [(hderiv.hasFDerivAt.congr_of_eventuallyEq hφ).fderiv]
    simp
  rw [show @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) ((transSphere 1)^[p]) (∞ : OnePoint ℂ) (1 : ℂ)) =
    ‖(1 : ℂ)‖ from congrArg (@norm ℂ _) hmf]
  norm_num

end BaseCaseAndSharpnessWitnesses

end Dynamics
