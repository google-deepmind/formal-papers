module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

import PaperLib.Analysis.Complex.CasoratiWeierstrass
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping

/-!
# Cluster Sets, Class $\mathbb{M}$ Meromorphic Maps, and Singular Values

Topological and complex-analytic theory of class $\mathbb{M}$ meromorphic maps on open subsets of
the Riemann sphere `OnePoint ℂ`:

1. **Sphere cluster sets & class $\mathbb{M}$** (`Complex.sphereClusterSet`,
   `Complex.IsClassMeromorphic`): holomorphic on `Eᶜ`, full cluster set `Set.univ` on `E`, nowhere
   locally constant on `Eᶜ`; `interior E = ∅`, `frontier Eᶜ = E`, open mapping, dense image.
2. **Regular & singular values** (`Complex.IsConformalInverseBranchOn`, `Complex.IsRegularValue`,
   `Complex.regularValues`, `Complex.singularValues`): equivalence with evenly covered points and
   covering map minimality (`Complex.IsClassMeromorphic.isRegularValue_iff_isEvenlyCovered`,
   `Complex.IsClassMeromorphic.isCoveringMapOn_compl_iff_singularValues_subset`).
3. **Critical & asymptotic values, postsingular set, Iversen's theorem** (`Complex.IsCriticalPoint`,
   `Complex.criticalValues`, `Complex.IsAsymptoticPath`, `Complex.asymptoticValues`,
   `Complex.postsingularSet`,
   `Complex.IsClassMeromorphic.singularValues_eq_closure_criticalValues_union_asymptoticValues`).
4. **Concrete witnesses & counterexamples** (`Complex.squareSphere`, `Complex.expSphere`,
   `Complex.not_isClassMeromorphic_const`, `Complex.not_isClassMeromorphic_id_singleton_infty`).

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric OnePoint Set Topology
open scoped Manifold OnePoint unitInterval

namespace Complex

/-! ### Auxiliary topological properties of the Riemann sphere -/

private lemma firstCountableTopology_onePointComplex : FirstCountableTopology (OnePoint ℂ) := by
  refine ⟨fun x ↦ ?_⟩
  let e := chartAt ℂ x; have hx : x ∈ e.source := mem_chart_source ℂ x
  have heq : 𝓝 x = Filter.map e.symm (𝓝 (e x)) := le_antisymm ((Filter.map_id.symm.trans
    (Filter.map_congr (Filter.eventually_of_mem (e.open_source.mem_nhds hx) fun _ hy ↦
      (e.left_inv hy).symm)) |>.trans Filter.map_map.symm).trans_le
    (Filter.map_mono (e.continuousAt hx))) (e.tendsto_symm hx)
  rw [heq]; exact Filter.map.isCountablyGenerated _ _

private lemma exists_chartBall_subset {v : OnePoint ℂ} {W : Set (OnePoint ℂ)} (hW : W ∈ 𝓝 v) :
    ∃ r > 0, (chartAt ℂ v).symm '' Metric.ball (chartAt ℂ v v) r ⊆ W :=
  let ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (((chartAt ℂ v).tendsto_symm (mem_chart_source ℂ v)) hW); ⟨r, hr, image_subset_iff.mpr hsub⟩

private lemma chartAt_onePoint_target (v : OnePoint ℂ) : (chartAt ℂ v).target = Set.univ := by
  induction v using OnePoint.rec <;>
    first | exact OnePoint.invChart_target | exact OnePoint.affineChart_target

private lemma chartBall_subset_source (v : OnePoint ℂ) (r : ℝ) :
    (chartAt ℂ v).symm '' Metric.ball (chartAt ℂ v v) r ⊆ (chartAt ℂ v).source := by
  rintro _ ⟨u, -, rfl⟩; exact (chartAt ℂ v).map_target (by rw [chartAt_onePoint_target]; trivial)

private lemma chartBall_mem_ball {v : OnePoint ℂ} {r : ℝ} {w : OnePoint ℂ}
    (hw : w ∈ (chartAt ℂ v).symm '' Metric.ball (chartAt ℂ v v) r) :
    chartAt ℂ v w ∈ Metric.ball (chartAt ℂ v v) r := by
  obtain ⟨u, hu, rfl⟩ := hw
  simpa only [(chartAt ℂ v).right_inv (by rw [chartAt_onePoint_target]; trivial)] using hu

private lemma isOpen_chartBall (v : OnePoint ℂ) (r : ℝ) :
    IsOpen ((chartAt ℂ v).symm '' Metric.ball (chartAt ℂ v v) r) :=
  (chartAt ℂ v).symm.isOpen_image_of_subset_source Metric.isOpen_ball
    (by change _ ⊆ (chartAt ℂ v).target; rw [chartAt_onePoint_target]; exact subset_univ _)

private lemma isConnected_chartBall (v : OnePoint ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected ((chartAt ℂ v).symm '' Metric.ball (chartAt ℂ v v) r) :=
  ((convex_ball (chartAt ℂ v v) r).isConnected (Metric.nonempty_ball.mpr hr)).image _
    ((chartAt ℂ v).continuousOn_invFun.mono (by rw [chartAt_onePoint_target]; exact subset_univ _))

private lemma mem_chartBall_self (v : OnePoint ℂ) {r : ℝ} (hr : 0 < r) :
    v ∈ (chartAt ℂ v).symm '' Metric.ball (chartAt ℂ v v) r :=
  ⟨chartAt ℂ v v, Metric.mem_ball_self hr, (chartAt ℂ v).left_inv (mem_chart_source ℂ v)⟩

private lemma eq_connectedComponentIn_of_clopen {X : Type*} [TopologicalSpace X]
    {S U : Set X} {z : X} (hzU : z ∈ U) (hU_sub : U ⊆ S) (hU_conn : IsPreconnected U)
    (hU_open : IsOpen U) (hcompl_open : IsOpen (S \ U)) : U = connectedComponentIn S z :=
  Subset.antisymm (hU_conn.subset_connectedComponentIn hzU hU_sub) fun x hx ↦ by_contra fun hxU ↦ by
    obtain ⟨_, -, hy1, hy2⟩ := isPreconnected_connectedComponentIn U (S \ U) hU_open hcompl_open
      (fun y hy ↦ (Classical.em (y ∈ U)).elim Or.inl fun hyU ↦
        Or.inr ⟨connectedComponentIn_subset _ _ hy, hyU⟩)
      ⟨z, mem_connectedComponentIn (hU_sub hzU), hzU⟩
      ⟨x, hx, connectedComponentIn_subset _ _ hx, hxU⟩
    exact hy2.2 hy1

/-! ### Section 1: Sphere Cluster Set and Class $\mathbb{M}$ -/

section SphereClusterSet

/-- The sequential cluster set of `f : OnePoint ℂ → OnePoint ℂ` along `Ω` at `z`: the set of all
limits `w : OnePoint ℂ` of sequences `f (u n)` with `u n ∈ Ω` and `u n → z`. -/
def sphereClusterSet (f : OnePoint ℂ → OnePoint ℂ) (Ω : Set (OnePoint ℂ)) (z : OnePoint ℂ) :
    Set (OnePoint ℂ) :=
  {w | ∃ u : ℕ → OnePoint ℂ, (∀ n, u n ∈ Ω) ∧ Tendsto u atTop (𝓝 z) ∧ Tendsto (f ∘ u) atTop (𝓝 w)}

theorem sphereClusterSet_def (f : OnePoint ℂ → OnePoint ℂ) (Ω : Set (OnePoint ℂ))
    (z : OnePoint ℂ) : sphereClusterSet f Ω z = {w | ∃ u : ℕ → OnePoint ℂ,
      (∀ n, u n ∈ Ω) ∧ Tendsto u atTop (𝓝 z) ∧ Tendsto (f ∘ u) atTop (𝓝 w)} := rfl

@[simp, grind =]
theorem mem_sphereClusterSet_iff {f : OnePoint ℂ → OnePoint ℂ} {Ω : Set (OnePoint ℂ)}
    {z w : OnePoint ℂ} : w ∈ sphereClusterSet f Ω z ↔ ∃ u : ℕ → OnePoint ℂ,
      (∀ n, u n ∈ Ω) ∧ Tendsto u atTop (𝓝 z) ∧ Tendsto (f ∘ u) atTop (𝓝 w) := Iff.rfl

/-- The sphere cluster set depends only on the values of `f` on `Ω`. -/
theorem sphereClusterSet_congr {f g : OnePoint ℂ → OnePoint ℂ} {Ω : Set (OnePoint ℂ)}
    (hfg : EqOn f g Ω) (z : OnePoint ℂ) : sphereClusterSet f Ω z = sphereClusterSet g Ω z := by
  ext w; exact ⟨fun ⟨u, h1, h2, h3⟩ ↦ ⟨u, h1, h2, h3.congr fun n ↦ hfg (h1 n)⟩,
    fun ⟨u, h1, h2, h3⟩ ↦ ⟨u, h1, h2, h3.congr fun n ↦ (hfg (h1 n)).symm⟩⟩

/-- On the Riemann sphere `OnePoint ℂ`, sequential cluster points coincide with topological cluster
points of the pushforward filter `Filter.map f (𝓝[Ω] z)`. -/
theorem mem_sphereClusterSet_iff_clusterPt {f : OnePoint ℂ → OnePoint ℂ} {Ω : Set (OnePoint ℂ)}
    {z w : OnePoint ℂ} :
    w ∈ sphereClusterSet f Ω z ↔ ClusterPt w (Filter.map f (𝓝[Ω] z)) := by
  have : FirstCountableTopology (OnePoint ℂ) := firstCountableTopology_onePointComplex
  constructor
  · rintro ⟨u, huΩ, huz, hfu⟩
    exact Filter.neBot_of_le (le_inf hfu (tendsto_map.comp
      (tendsto_nhdsWithin_iff.mpr ⟨huz, Eventually.of_forall huΩ⟩)))
  · intro hcl
    obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 z)
    obtain ⟨W, hW⟩ := Filter.exists_antitone_basis (𝓝 w)
    have hnex : ∀ n : ℕ, ∃ x ∈ Ω, x ∈ U n ∧ f x ∈ W n := fun n ↦ by
      obtain ⟨_, hwW, x, ⟨hxΩ, hxU⟩, rfl⟩ := (clusterPt_iff_nonempty.mp hcl) (hW.mem n)
        (Filter.mem_map.mpr (Filter.mem_of_superset (inter_mem_nhdsWithin Ω (hU.mem n))
          (subset_preimage_image f _))); exact ⟨x, hxΩ, hxU, hwW⟩
    choose u huΩ huU hfuW using hnex
    exact ⟨u, huΩ, hU.tendsto_right_iff.mpr fun n _ ↦ eventually_atTop.mpr
      ⟨n, fun _ hm ↦ hU.antitone hm (huU _)⟩, hW.tendsto_right_iff.mpr fun n _ ↦
      eventually_atTop.mpr ⟨n, fun _ hm ↦ hW.antitone hm (hfuW _)⟩⟩

/-- At any interior point of `Ωᶜ`, the sphere cluster set along `Ω` is empty. -/
theorem sphereClusterSet_eq_empty_of_mem_interior_compl {f : OnePoint ℂ → OnePoint ℂ}
    {Ω : Set (OnePoint ℂ)} {z : OnePoint ℂ} (hz : z ∈ interior Ωᶜ) :
    sphereClusterSet f Ω z = ∅ := by
  ext w; simp only [mem_sphereClusterSet_iff, mem_empty_iff_false, iff_false]
  rintro ⟨u, huΩ, huz, -⟩
  obtain ⟨n, hn⟩ := (huz.eventually (mem_interior_iff_mem_nhds.mp hz)).exists; exact hn (huΩ n)

/-- A map `f : OnePoint ℂ → OnePoint ℂ` belongs to **class $\mathbb{M}$** with singularity set
`E : Set (OnePoint ℂ)` if `E` is closed, `f` is holomorphic (meromorphic into the Riemann sphere)
on `Eᶜ`, the cluster set of `f` along `Eᶜ` at every `z ∈ E` is the entire sphere `Set.univ`, and
`f` is not locally constant at any point of `Eᶜ`. -/
def IsClassMeromorphic (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) : Prop :=
  IsClosed E ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f Eᶜ ∧
  (∀ z ∈ E, sphereClusterSet f Eᶜ z = Set.univ) ∧ (∀ z ∈ Eᶜ, ¬ (∀ᶠ w in 𝓝 z, f w = f z))

theorem isClassMeromorphic_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    IsClassMeromorphic E f ↔ IsClosed E ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f Eᶜ ∧ (∀ z ∈ E,
      sphereClusterSet f Eᶜ z = univ) ∧ (∀ z ∈ Eᶜ, ¬ (∀ᶠ w in 𝓝 z, f w = f z)) := Iff.rfl

@[simp, grind =]
theorem isClassMeromorphic_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ} :
    IsClassMeromorphic E f ↔ IsClosed E ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f Eᶜ ∧ (∀ z ∈ E,
      sphereClusterSet f Eᶜ z = Set.univ) ∧ (∀ z ∈ Eᶜ, ¬ (∀ᶠ w in 𝓝 z, f w = f z)) := Iff.rfl

/-- Membership in class $\mathbb{M}$ depends only on the values of `f` on `Eᶜ`. -/
theorem isClassMeromorphic_congr {E : Set (OnePoint ℂ)} {f g : OnePoint ℂ → OnePoint ℂ}
    (hfg : EqOn f g Eᶜ) : IsClassMeromorphic E f ↔ IsClassMeromorphic E g := by
  have hstep : ∀ {f₁ f₂ : OnePoint ℂ → OnePoint ℂ}, EqOn f₁ f₂ Eᶜ →
      IsClassMeromorphic E f₁ → IsClassMeromorphic E f₂ := fun h₁₂ hf₁ ↦
    ⟨hf₁.1, hf₁.2.1.congr h₁₂.symm, fun z hz ↦ (sphereClusterSet_congr h₁₂ z) ▸ hf₁.2.2.1 z hz,
      fun z hz hconst ↦ hf₁.2.2.2 z hz <|
        (Filter.eventually_of_mem (hf₁.1.isOpen_compl.mem_nhds hz) fun _ hw ↦ hw).mp
          (hconst.mono fun _ hgw hwE ↦ by rw [h₁₂ hwE, hgw, ← h₁₂ hz])⟩
  exact ⟨hstep hfg, hstep hfg.symm⟩

namespace IsClassMeromorphic

variable {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}

/-- The singularity set of a class $\mathbb{M}$ map is closed. -/
theorem isClosed (hf : IsClassMeromorphic E f) : IsClosed E := hf.1

/-- The meromorphicity domain `Eᶜ` of a class $\mathbb{M}$ map is open. -/
theorem isOpen_compl (hf : IsClassMeromorphic E f) : IsOpen Eᶜ := hf.1.isOpen_compl

/-- A class $\mathbb{M}$ map is holomorphic as a map of Riemann surfaces on `Eᶜ`. -/
theorem mdifferentiableOn (hf : IsClassMeromorphic E f) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f Eᶜ := hf.2.1

/-- A class $\mathbb{M}$ map is differentiable at every point of `Eᶜ`. -/
theorem mdifferentiableAt (hf : IsClassMeromorphic E f) {z : OnePoint ℂ} (hz : z ∈ Eᶜ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z :=
  (hf.mdifferentiableOn z hz).mdifferentiableAt (hf.isOpen_compl.mem_nhds hz)

/-- A class $\mathbb{M}$ map is continuous on `Eᶜ`. -/
theorem continuousOn (hf : IsClassMeromorphic E f) : ContinuousOn f Eᶜ :=
  hf.mdifferentiableOn.continuousOn

/-- At every `z ∈ E`, the sphere cluster set of a class $\mathbb{M}$ map is `Set.univ`. -/
theorem sphereClusterSet_eq_univ (hf : IsClassMeromorphic E f) {z : OnePoint ℂ} (hz : z ∈ E) :
    sphereClusterSet f Eᶜ z = Set.univ := hf.2.2.1 z hz

/-- A class $\mathbb{M}$ map is not locally constant at any point of `Eᶜ`. -/
theorem not_eventually_eq (hf : IsClassMeromorphic E f) {z : OnePoint ℂ} (hz : z ∈ Eᶜ) :
    ¬ (∀ᶠ w in 𝓝 z, f w = f z) := hf.2.2.2 z hz

/-- A class $\mathbb{M}$ map is not `EventuallyConst` at any point of `Eᶜ`. -/
theorem not_eventuallyConst (hf : IsClassMeromorphic E f) {z : OnePoint ℂ} (hz : z ∈ Eᶜ) :
    ¬ EventuallyConst f (𝓝 z) := fun hconst ↦
  let ⟨_, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.mp hconst
  hf.not_eventually_eq hz (hc.mono fun _ hw ↦ hw.trans hc.self_of_nhds.symm)

/-- The singularity set of a class $\mathbb{M}$ map has empty interior. -/
theorem interior_eq_empty (hf : IsClassMeromorphic E f) : interior E = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun z hz ↦ Set.notMem_empty (∞ : OnePoint ℂ) <|
    (sphereClusterSet_eq_empty_of_mem_interior_compl (f := f) (Ω := Eᶜ) (by simpa using hz)) ▸
      (hf.sphereClusterSet_eq_univ (interior_subset hz)).symm ▸ mem_univ _

/-- The topological boundary of the meromorphicity domain `Eᶜ` equals `E`. -/
theorem frontier_compl_eq (hf : IsClassMeromorphic E f) : frontier Eᶜ = E := by
  change closure Eᶜ \ interior Eᶜ = E
  rw [hf.isOpen_compl.interior_eq, closure_compl, hf.interior_eq_empty, compl_empty]; ext x; simp

/-- Open mapping theorem for class $\mathbb{M}$ maps on open subsets of `Eᶜ`. -/
theorem isOpen_image (hf : IsClassMeromorphic E f) {U : Set (OnePoint ℂ)}
    (hU_sub : U ⊆ Eᶜ) (hU : IsOpen U) : IsOpen (f '' U) :=
  isOpen_iff_mem_nhds.mpr <| by
    rintro _ ⟨z, hzU, rfl⟩; exact (TauCeti.RiemannSurface.nhds_le_map_nhds_of_not_eventuallyConst
      (Filter.eventually_of_mem (hf.isOpen_compl.mem_nhds (hU_sub hzU))
        fun _ hy ↦ hf.mdifferentiableAt hy) (hf.not_eventuallyConst (hU_sub hzU)))
      (Filter.mem_map.mpr (Filter.mem_of_superset (hU.mem_nhds hzU) (subset_preimage_image f U)))

/-- A class $\mathbb{M}$ map with empty singularity set (a non-constant rational map) is
surjective onto the Riemann sphere. -/
theorem surjective_of_eq_empty (hf : IsClassMeromorphic E f) (hE : E = ∅) : Surjective f := by
  subst hE; exact TauCeti.RiemannSurface.surjective_of_forall_not_eventuallyConst
    (fun z ↦ hf.mdifferentiableAt (by simp)) (fun z ↦ hf.not_eventuallyConst (by simp))

/-- Every neighborhood of any value on the Riemann sphere contains the image of some point in `Eᶜ`
under a class $\mathbb{M}$ map. -/
theorem preimage_nhds_nonempty (hf : IsClassMeromorphic E f) {v : OnePoint ℂ}
    {V : Set (OnePoint ℂ)} (hV : V ∈ 𝓝 v) : (Eᶜ ∩ f ⁻¹' V).Nonempty := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · obtain ⟨z, hfz⟩ := hf.surjective_of_eq_empty rfl v
    exact ⟨z, by simp, mem_preimage.mpr (hfz ▸ mem_of_mem_nhds hV)⟩
  · obtain ⟨u, huΩ, -, hfu⟩ := (hf.sphereClusterSet_eq_univ hz₀).symm ▸ mem_univ v
    exact let ⟨n, hn⟩ := (hfu.eventually hV).exists; ⟨u n, huΩ n, hn⟩

/-- The image of `Eᶜ` under a class $\mathbb{M}$ map is dense in the Riemann sphere. -/
theorem dense_image_compl (hf : IsClassMeromorphic E f) : Dense (f '' Eᶜ) :=
  dense_iff_inter_open.mpr fun _ hV ⟨_, hv⟩ ↦
    let ⟨z, hzE, hfz⟩ := hf.preimage_nhds_nonempty (hV.mem_nhds hv)
    ⟨f z, hfz, mem_image_of_mem f hzE⟩

end IsClassMeromorphic

end SphereClusterSet

/-! ### Section 2: Regular, Singular, Critical, Asymptotic Values, and Postsingular Set -/

section RegularSingularValues

/-- `F` is a **conformal inverse branch** of `f` (with singularity set `E`) from `V` onto `U` if
`U` is an open subset of `Eᶜ`, `F` is holomorphic on `V`, `F` maps `V` bijectively onto `U`, and
`F` is a two-sided inverse to `f` between `V` and `U`. -/
def IsConformalInverseBranchOn (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (V U : Set (OnePoint ℂ)) (F : OnePoint ℂ → OnePoint ℂ) : Prop :=
  U ⊆ Eᶜ ∧ IsOpen U ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V ∧
  BijOn F V U ∧ LeftInvOn f F V ∧ RightInvOn f F U

theorem isConformalInverseBranchOn_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (V U : Set (OnePoint ℂ)) (F : OnePoint ℂ → OnePoint ℂ) :
    IsConformalInverseBranchOn E f V U F ↔ U ⊆ Eᶜ ∧ IsOpen U ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V ∧
      BijOn F V U ∧ LeftInvOn f F V ∧ RightInvOn f F U := Iff.rfl

@[simp, grind =]
theorem isConformalInverseBranchOn_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {V U : Set (OnePoint ℂ)} {F : OnePoint ℂ → OnePoint ℂ} :
    IsConformalInverseBranchOn E f V U F ↔ U ⊆ Eᶜ ∧ IsOpen U ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V ∧
      BijOn F V U ∧ LeftInvOn f F V ∧ RightInvOn f F U := Iff.rfl

/-- `IsConformalInverseBranchOn` depends only on the values of `f` on `Eᶜ`. -/
theorem isConformalInverseBranchOn_congr {E : Set (OnePoint ℂ)} {f g : OnePoint ℂ → OnePoint ℂ}
    (hfg : EqOn f g Eᶜ) {V U : Set (OnePoint ℂ)} {F : OnePoint ℂ → OnePoint ℂ} :
    IsConformalInverseBranchOn E f V U F ↔ IsConformalInverseBranchOn E g V U F := by
  have hstep : ∀ {f₁ f₂ : OnePoint ℂ → OnePoint ℂ}, EqOn f₁ f₂ Eᶜ →
      IsConformalInverseBranchOn E f₁ V U F → IsConformalInverseBranchOn E f₂ V U F :=
    fun h₁₂ ⟨hUE, hU, hF, hbij, hleft, hright⟩ ↦
      ⟨hUE, hU, hF, hbij, fun _ hw ↦ (h₁₂ (hUE (hbij.mapsTo hw))) ▸ hleft hw,
        fun _ hz ↦ (h₁₂ (hUE hz)) ▸ hright hz⟩
  exact ⟨hstep hfg, hstep hfg.symm⟩

/-- If `F` is a conformal inverse branch of `f` from `V` onto `U`, then `f` maps `U` into `V`. -/
theorem IsConformalInverseBranchOn.mapsTo_map {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {V U : Set (OnePoint ℂ)} {F : OnePoint ℂ → OnePoint ℂ}
    (h : IsConformalInverseBranchOn E f V U F) : MapsTo f U V := fun _ hz ↦ by
  obtain ⟨w, hw, rfl⟩ := h.2.2.2.1.surjOn hz; simpa only [h.2.2.2.2.1 hw] using hw

/-- If `F` is a conformal inverse branch of `f` from `V` onto `U`, then `f` maps `U` bijectively
onto `V`. -/
theorem IsConformalInverseBranchOn.bijOn_map {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {V U : Set (OnePoint ℂ)} {F : OnePoint ℂ → OnePoint ℂ}
    (h : IsConformalInverseBranchOn E f V U F) : BijOn f U V :=
  ⟨h.mapsTo_map, h.2.2.2.2.2.injOn, fun w hw ↦ ⟨F w, h.2.2.2.1.mapsTo hw, h.2.2.2.2.1 hw⟩⟩

/-- Any two-sided inverse `F : V → U` of a class $\mathbb{M}$ map `f` on an open set `U ⊆ Eᶜ`
onto `V` is automatically holomorphic on `V`, hence a conformal inverse branch. -/
theorem IsClassMeromorphic.isConformalInverseBranchOn_of_invOn {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassMeromorphic E f) {V U : Set (OnePoint ℂ)}
    {F : OnePoint ℂ → OnePoint ℂ} (hUE : U ⊆ Eᶜ) (hU : IsOpen U)
    (hf_maps : MapsTo f U V) (hF_maps : MapsTo F V U)
    (hleft : LeftInvOn f F V) (hright : RightInvOn f F U) :
    IsConformalInverseBranchOn E f V U F := by
  refine ⟨hUE, hU, fun w hw ↦ ?_, ⟨hF_maps, hleft.injOn, fun z hz ↦ ⟨f z, hf_maps hz, hright hz⟩⟩,
    hleft, hright⟩
  have hcont : ContinuousAt F w := continuousAt_def.mpr fun N hN ↦ by
    obtain ⟨N', hN'sub, hN'open, hFwN'⟩ := mem_nhds_iff.mp hN
    refine Filter.mem_of_superset ((hf.isOpen_image (inter_subset_right.trans hUE)
      (hN'open.inter hU)).mem_nhds ⟨F w, ⟨hFwN', hF_maps hw⟩, hleft hw⟩) ?_
    rintro _ ⟨z, ⟨hzN', hzU⟩, rfl⟩; change F (f z) ∈ N; rw [hright hzU]; exact hN'sub hzN'
  refine MDifferentiableAt.mdifferentiableWithinAt (mdifferentiableAt_iff_target.mpr ⟨hcont, ?_⟩)
  set z := F w; have hzU : z ∈ U := hF_maps hw; have hfz : f z = w := hleft hw
  set c := chartAt ℂ z; set c' := chartAt ℂ w
  have hcz := mem_chart_source ℂ z; have hc'w := mem_chart_source ℂ w
  set S : Set (OnePoint ℂ) := U ∩ c.source ∩ f ⁻¹' c'.source
  have hS_open : IsOpen S := (show S = (U ∩ c.source) ∩ (Eᶜ ∩ f ⁻¹' c'.source) by
    ext x; exact ⟨fun ⟨⟨a, b⟩, d⟩ ↦ ⟨⟨a, b⟩, hUE a, d⟩, fun ⟨⟨a, b⟩, _, d⟩ ↦ ⟨⟨a, b⟩, d⟩⟩) ▸
    (hU.inter c.open_source).inter
      (hf.continuousOn.isOpen_inter_preimage hf.isOpen_compl c'.open_source)
  set W₀ : Set ℂ := c.target ∩ c.symm ⁻¹' S; set φ : ℂ → ℂ := fun u ↦ c' (f (c.symm u))
  have hφ_diff : DifferentiableOn ℂ φ W₀ := fun u hu ↦
    (((mdifferentiableAt_atlas (chart_mem_atlas ℂ w) hu.2.2).comp _
      (hf.mdifferentiableAt (hUE hu.2.1.1))).comp u (mdifferentiableAt_atlas_symm
      (chart_mem_atlas ℂ z) hu.1)).differentiableAt.differentiableWithinAt
  have hφ_inj : InjOn φ W₀ := fun _ hu₁ _ hu₂ hEq ↦ c.symm.injOn hu₁.1 hu₂.1
    (hright.injOn hu₁.2.1.1 hu₂.2.1.1 (c'.injOn hu₁.2.2 hu₂.2.2 hEq))
  have hfS_open : IsOpen (f '' S) := hf.isOpen_image (fun _ hx ↦ hUE hx.1.1) hS_open
  have hφW₀_open : IsOpen (φ '' W₀) := (show φ '' W₀ = c' '' (f '' S) by
    ext y; exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨f (c.symm u), ⟨c.symm u, hu.2, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩; exact ⟨c x, ⟨c.map_source hxS.1.2,
        by simpa [c.left_inv hxS.1.2] using hxS⟩, by simp [φ, c.left_inv hxS.1.2]⟩⟩) ▸
    c'.isOpen_image_of_subset_source hfS_open (by rintro _ ⟨_, hxS, rfl⟩; exact hxS.2)
  have hzS : z ∈ S := ⟨⟨hzU, hcz⟩, by rw [mem_preimage, hfz]; exact hc'w⟩
  have hinv_at : DifferentiableAt ℂ (Function.invFunOn φ W₀) (c' w) :=
    (DifferentiableOn.invFunOn hφ_diff (c.continuousOn_invFun.isOpen_inter_preimage
      c.open_target hS_open) hφ_inj).differentiableAt (hφW₀_open.mem_nhds ⟨c z,
      ⟨c.map_source hcz, by simpa [c.left_inv hcz] using hzS⟩, by simp [φ, c.left_inv hcz, hfz]⟩)
  refine (hinv_at.mdifferentiableAt.comp w (mdifferentiableAt_atlas (chart_mem_atlas ℂ w)
    hc'w)).congr_of_eventuallyEq (Filter.eventually_of_mem
      (hfS_open.mem_nhds ⟨z, hzS, hfz⟩) fun _ ⟨x, hxS, hfx⟩ ↦ ?_)
  subst hfx; change c (F (f x)) = Function.invFunOn φ W₀ (c' (f x))
  rw [hright hxS.1.1, show c' (f x) = φ (c x) by simp [φ, c.left_inv hxS.1.2],
    hφ_inj.leftInvOn_invFunOn ⟨c.map_source hxS.1.2, by simpa [c.left_inv hxS.1.2] using hxS⟩]

/-- A value `v : OnePoint ℂ` is a **regular value** of `f` (with singularity set `E`) if there
exists a connected open neighborhood `V` of `v` such that every connected component of
`Eᶜ ∩ f ⁻¹' V` admits a conformal inverse branch of `f` defined on `V`. -/
def IsRegularValue (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (v : OnePoint ℂ) : Prop :=
  ∃ V : Set (OnePoint ℂ), IsOpen V ∧ v ∈ V ∧ IsConnected V ∧ ∀ z ∈ Eᶜ ∩ f ⁻¹' V,
    ∃ F : OnePoint ℂ → OnePoint ℂ,
      IsConformalInverseBranchOn E f V (connectedComponentIn (Eᶜ ∩ f ⁻¹' V) z) F

theorem isRegularValue_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (v : OnePoint ℂ) : IsRegularValue E f v ↔ ∃ V : Set (OnePoint ℂ), IsOpen V ∧ v ∈ V ∧
      IsConnected V ∧ ∀ z ∈ Eᶜ ∩ f ⁻¹' V, ∃ F, IsConformalInverseBranchOn E f V
        (connectedComponentIn (Eᶜ ∩ f ⁻¹' V) z) F := Iff.rfl

@[simp, grind =]
theorem isRegularValue_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {v : OnePoint ℂ} : IsRegularValue E f v ↔ ∃ V : Set (OnePoint ℂ), IsOpen V ∧ v ∈ V ∧
      IsConnected V ∧ ∀ z ∈ Eᶜ ∩ f ⁻¹' V, ∃ F, IsConformalInverseBranchOn E f V
        (connectedComponentIn (Eᶜ ∩ f ⁻¹' V) z) F := Iff.rfl

/-- `IsRegularValue` depends only on the values of `f` on `Eᶜ`. -/
theorem isRegularValue_congr {E : Set (OnePoint ℂ)} {f g : OnePoint ℂ → OnePoint ℂ}
    (hfg : EqOn f g Eᶜ) (v : OnePoint ℂ) : IsRegularValue E f v ↔ IsRegularValue E g v := by
  have hpre : ∀ V : Set (OnePoint ℂ), Eᶜ ∩ f ⁻¹' V = Eᶜ ∩ g ⁻¹' V := fun V ↦
    Set.ext fun z ↦ and_congr_right fun hz ↦ by simp only [mem_preimage, hfg hz]
  simp only [isRegularValue_iff, hpre, isConformalInverseBranchOn_congr hfg]

/-- The set of regular values of `f` (with singularity set `E`). -/
def regularValues (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) : Set (OnePoint ℂ) :=
  {v | IsRegularValue E f v}

theorem regularValues_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    regularValues E f = {v | IsRegularValue E f v} := rfl

@[simp, grind =]
theorem mem_regularValues_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {v : OnePoint ℂ} : v ∈ regularValues E f ↔ IsRegularValue E f v := Iff.rfl

/-- The set of singular values of `f` (with singularity set `E`), defined as the complement of the
regular values. -/
def singularValues (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) : Set (OnePoint ℂ) :=
  (regularValues E f)ᶜ

theorem singularValues_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    singularValues E f = (regularValues E f)ᶜ := rfl

@[simp, grind =]
theorem mem_singularValues_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {v : OnePoint ℂ} : v ∈ singularValues E f ↔ ¬ IsRegularValue E f v := Iff.rfl

@[simp] theorem compl_singularValues (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    (singularValues E f)ᶜ = regularValues E f := compl_compl _

/-- The set of regular values is always open. -/
theorem isOpen_regularValues (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    IsOpen (regularValues E f) := isOpen_iff_mem_nhds.mpr fun _ ⟨V, hV, hvV, hVc, hbr⟩ ↦
  Filter.mem_of_superset (hV.mem_nhds hvV) fun _ hw ↦ ⟨V, hV, hw, hVc, hbr⟩

/-- The set of singular values is always closed. -/
theorem isClosed_singularValues (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    IsClosed (singularValues E f) := (isOpen_regularValues E f).isClosed_compl

section CoveringCharacterization

variable {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}

private lemma isEvenlyCovered_of_isRegularValue (hf : IsClassMeromorphic E f) {v : OnePoint ℂ}
    (hv : IsRegularValue E f v) :
    IsEvenlyCovered (Eᶜ.domRestrict f) v ((Eᶜ.domRestrict f) ⁻¹' {v}) := by
  obtain ⟨V, hV_open, hvV, -, hV_br⟩ := hv
  have hcf := continuousOn_iff_continuous_domRestrict.mp hf.continuousOn; choose F hF using hV_br
  have fib_mem : ∀ x : (Eᶜ.domRestrict f) ⁻¹' {v}, x.val.val ∈ Eᶜ ∩ f ⁻¹' V :=
    fun x ↦ ⟨x.val.property, by
      change f x.val.val ∈ V
      rw [show f x.val.val = v from x.property]
      exact hvV⟩
  have hdisc : DiscreteTopology ((Eᶜ.domRestrict f) ⁻¹' {v}) :=
    discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
      rw [show ({x} : Set ((Eᶜ.domRestrict f) ⁻¹' {v})) = (fun y : (Eᶜ.domRestrict f) ⁻¹' {v} ↦
          y.val.val) ⁻¹' connectedComponentIn (Eᶜ ∩ f ⁻¹' V) x.val.val by
        ext y; simp only [mem_preimage, mem_singleton_iff]
        refine ⟨by rintro rfl; exact mem_connectedComponentIn (fib_mem _), fun hyU ↦ ?_⟩
        have h1 := (hF x.val.val (fib_mem x)).2.2.2.2.2 hyU
        have h2 := (hF x.val.val (fib_mem x)).2.2.2.2.2 (mem_connectedComponentIn (fib_mem x))
        rw [show f y.val.val = v from y.property] at h1; rw [show f x.val.val =
            v from x.property] at h2
        exact Subtype.ext (Subtype.ext (h1.symm.trans h2))]
      exact (hF x.val.val (fib_mem x)).2.1.preimage
          (continuous_subtypeVal.comp continuous_subtypeVal)
  let toFun : (Eᶜ.domRestrict f) ⁻¹' V → V × ((Eᶜ.domRestrict f) ⁻¹' {v}) := fun y ↦
    have hFy := hF y.val.val ⟨y.val.property, y.property⟩
    (⟨f y.val.val, y.property⟩, ⟨⟨F y.val.val ⟨y.val.property, y.property⟩ v, hFy.1
        (hFy.2.2.2.1.mapsTo hvV)⟩, hFy.2.2.2.2.1 hvV⟩)
  let invFun : V × ((Eᶜ.domRestrict f) ⁻¹' {v}) → (Eᶜ.domRestrict f) ⁻¹' V := fun wx ↦
    have hFx := hF wx.2.val.val (fib_mem wx.2)
    ⟨⟨F wx.2.val.val (fib_mem wx.2) wx.1.val, hFx.1 (hFx.2.2.2.1.mapsTo wx.1.property)⟩, by
      change f (F wx.2.val.val
          (fib_mem wx.2) wx.1.val) ∈ V; rw [hFx.2.2.2.2.1 wx.1.property]; exact wx.1.property⟩
  refine ⟨hdisc, V, hvV, hV_open, hV_open.preimage hcf, ⟨⟨toFun, invFun, fun y ↦ ?_,
    fun ⟨⟨w, hw⟩, x⟩ ↦ ?_⟩, continuous_iff_continuousAt.mpr fun y₀ ↦ ?_,
    continuous_iff_continuousAt.mpr fun ⟨⟨w₀, hw₀⟩, x₀⟩ ↦ ?_⟩, fun _ ↦ rfl⟩
  · have hy : y.val.val ∈ Eᶜ ∩ f ⁻¹' V := ⟨y.val.property, y.property⟩; have hc :=
      (hF y.val.val hy).2.2.2.1.mapsTo hvV
    refine Subtype.ext (Subtype.ext ((hF _ (connectedComponentIn_subset _ _ hc)).2.2.2.2.2 ?_))
    rw [← connectedComponentIn_eq hc]; exact mem_connectedComponentIn hy
  · have hFx := hF x.val.val (fib_mem x); have hyc := hFx.2.2.2.1.mapsTo hw
    refine Prod.ext (Subtype.ext (hFx.2.2.2.2.1 hw)) (Subtype.ext (Subtype.ext ?_))
    dsimp only [toFun, invFun]
    have hinv := (hF _ (connectedComponentIn_subset _ _ hyc)).2.2.2.2.2
      (by rw [← connectedComponentIn_eq hyc]; exact mem_connectedComponentIn (fib_mem x))
    rwa [show f x.val.val = v from x.property] at hinv
  · have hy₀ : y₀.val.val ∈ Eᶜ ∩ f ⁻¹' V := ⟨y₀.val.property, y₀.property⟩
    refine ((hcf.comp continuous_subtypeVal).subtype_mk _).continuousAt.prodMk ((continuousAt_const
      (y := (toFun y₀).2)).congr (Filter.eventually_of_mem (((hF y₀.val.val hy₀).2.1.preimage
        (continuous_subtypeVal.comp continuous_subtypeVal)).mem_nhds
        (mem_connectedComponentIn hy₀)) fun y hy ↦ Subtype.ext (Subtype.ext (by
          have hv_in : F y₀.val.val hy₀ v ∈ connectedComponentIn (Eᶜ ∩ f ⁻¹' V) y.val.val := by
            rw [← connectedComponentIn_eq
                (show y.val.val ∈ connectedComponentIn _ y₀.val.val from hy)]
            exact (hF y₀.val.val hy₀).2.2.2.1.mapsTo hvV
          simpa [(hF y₀.val.val hy₀).2.2.2.2.1 hvV] using
            ((hF y.val.val ⟨y.val.property, y.property⟩).2.2.2.2.2 hv_in).symm))))
  · have heq_nhds : (fun wx : V × ((Eᶜ.domRestrict f) ⁻¹' {v}) ↦ (invFun wx).val.val) =ᶠ[
        𝓝 (⟨w₀, hw₀⟩, x₀)] fun wx ↦ F x₀.val.val (fib_mem x₀) wx.1.val :=
      Filter.eventually_of_mem (prod_mem_nhds Filter.univ_mem ((isOpen_discrete _).mem_nhds
        (mem_singleton x₀))) fun wx hwx ↦ by simp only [invFun, mem_singleton_iff.mp hwx.2]
    exact IsInducing.subtypeVal.continuousAt_iff.mpr (IsInducing.subtypeVal.continuousAt_iff.mpr
      ((((hF x₀.val.val (fib_mem x₀)).2.2.1.continuousOn.continuousAt (hV_open.mem_nhds hw₀)).comp
        ((continuous_subtypeVal.comp continuous_fst).continuousAt (x := (⟨w₀, hw₀⟩, x₀)))).congr
        heq_nhds.symm))

private lemma isRegularValue_of_isEvenlyCovered (hf : IsClassMeromorphic E f) {v : OnePoint ℂ}
    (heven : IsEvenlyCovered (Eᶜ.domRestrict f) v ((Eᶜ.domRestrict f) ⁻¹' {v})) :
    IsRegularValue E f v := by
  classical
  obtain ⟨hdisc, W₀, hvW₀, hW₀_open, -, H, hH⟩ := heven
  obtain ⟨r, hr, hV_sub⟩ := exists_chartBall_subset (hW₀_open.mem_nhds hvW₀)
  set V := (chartAt ℂ v).symm '' Metric.ball (chartAt ℂ v v) r
  refine ⟨V, isOpen_chartBall v r, mem_chartBall_self v hr, isConnected_chartBall v hr, ?_⟩
  intro z hz; set i := (H ⟨⟨z, hz.1⟩, hV_sub hz.2⟩).2
  let F : OnePoint ℂ → OnePoint ℂ :=
      fun w ↦ if hw : w ∈ W₀ then (H.symm (⟨w, hw⟩, i)).val.val else z
  have hF_apply : ∀ w (hw : w ∈ V), F w = (H.symm (⟨w, hV_sub hw⟩, i)).val.val :=
    fun _ hw ↦ dite_eq_left (hV_sub hw)
  have hFH : ∀ w (hw : w ∈ V), f (F w) = w := fun w hw ↦ by
    rw [hF_apply w hw]
    simpa only [Homeomorph.apply_symm_apply, Set.domRestrict_apply] using
      (hH (H.symm (⟨w, hV_sub hw⟩, i))).symm
  set U := F '' V
  have hF_cont : ContinuousOn F V := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtypeVal.comp (continuous_subtypeVal.comp (H.symm.continuous.comp
      ((continuous_subtypeVal.subtype_mk _).prodMk continuous_const)))).congr
      fun w ↦ (hF_apply w.val w.property).symm)
  have hU_sub_pre : U ⊆ Eᶜ ∩ f ⁻¹' V := by rintro _ ⟨w, hw, rfl⟩; exact
    ⟨(hF_apply w hw).symm ▸ (H.symm (⟨w, hV_sub hw⟩, i)).val.property,
      by rw [mem_preimage, hFH w hw]; exact hw⟩
  have hzU : z ∈ U := ⟨f z, hz.2, by
    rw [hF_apply (f z) hz.2, show (⟨f z, hV_sub hz.2⟩, i) = H ⟨⟨z, hz.1⟩, hV_sub hz.2⟩ from
      Prod.ext (Subtype.ext (hH ⟨⟨z, hz.1⟩, hV_sub hz.2⟩).symm) rfl, Homeomorph.symm_apply_apply]⟩
  have hpre_open := hf.continuousOn.isOpen_inter_preimage hf.isOpen_compl (isOpen_chartBall v r)
  let φ : ↥(Eᶜ ∩ f ⁻¹' V) → (Eᶜ.domRestrict f) ⁻¹' {v} := fun x ↦
    (H ⟨⟨x.val, x.property.1⟩, hV_sub x.property.2⟩).2
  have hφ_cont : Continuous φ := continuous_snd.comp
    (H.continuous.comp ((continuous_subtypeVal.subtype_mk _).subtype_mk _))
  have hU_eq : U = Subtype.val '' (φ ⁻¹' {i}) := by
    ext x; refine ⟨?_, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨f y.val, y.property.2, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩; have hx := hU_sub_pre (mem_image_of_mem F hw)
      refine ⟨⟨F w, hx⟩, ?_, rfl⟩; change (H ⟨⟨F w, hx.1⟩, hV_sub hx.2⟩).2 = i
      rw [show (⟨⟨F w, hx.1⟩, hV_sub hx.2⟩ : (Eᶜ.domRestrict f) ⁻¹' W₀) =
        H.symm (⟨w, hV_sub hw⟩, i) from Subtype.ext (Subtype.ext (hF_apply w hw)),
        H.apply_symm_apply]
    · rw [hF_apply (f y.val) y.property.2, show (⟨f y.val, hV_sub y.property.2⟩, i) =
          H ⟨⟨y.val, y.property.1⟩, hV_sub y.property.2⟩ from
        Prod.ext (Subtype.ext (hH ⟨⟨y.val, y.property.1⟩, hV_sub y.property.2⟩).symm) hy.symm,
        Homeomorph.symm_apply_apply]
  have hU_open : IsOpen U :=
    hU_eq ▸ hpre_open.isOpenMap_subtypeVal _ ((isOpen_discrete _).preimage hφ_cont)
  have hcompl_open : IsOpen ((Eᶜ ∩ f ⁻¹' V) \ U) :=
    (show (Eᶜ ∩ f ⁻¹' V) \ U = Subtype.val '' (φ ⁻¹' {i}ᶜ) by
      rw [hU_eq]; ext x; exact ⟨fun ⟨hx, hxU⟩ ↦ ⟨⟨x, hx⟩, fun h ↦ hxU ⟨⟨x, hx⟩, h, rfl⟩, rfl⟩,
        fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.property, fun ⟨z, hz, hzx⟩ ↦ hy (Subtype.ext hzx ▸ hz)⟩⟩) ▸
      hpre_open.isOpenMap_subtypeVal _ ((isOpen_discrete _).preimage hφ_cont)
  rw [← eq_connectedComponentIn_of_clopen hzU hU_sub_pre
    ((isConnected_chartBall v hr).isPreconnected.image F hF_cont) hU_open hcompl_open]
  exact ⟨F, hf.isConformalInverseBranchOn_of_invOn (hU_sub_pre.trans inter_subset_left) hU_open
    (fun _ hx ↦ (hU_sub_pre hx).2) (fun _ hw ↦ mem_image_of_mem F hw) hFH
    (by rintro _ ⟨w, hw, rfl⟩; rw [hFH w hw])⟩

/-- A value `v` is regular for a class $\mathbb{M}$ map `f` if and only if `v` is evenly covered
by `Eᶜ.domRestrict f`. -/
theorem IsClassMeromorphic.isRegularValue_iff_isEvenlyCovered (hf : IsClassMeromorphic E f)
    {v : OnePoint ℂ} :
    IsRegularValue E f v ↔ IsEvenlyCovered (Eᶜ.domRestrict f) v ((Eᶜ.domRestrict f) ⁻¹' {v}) :=
  ⟨isEvenlyCovered_of_isRegularValue hf, isRegularValue_of_isEvenlyCovered hf⟩

/-- A value `v` is regular for a class $\mathbb{M}$ map `f` if and only if it has an open
neighborhood on which `Eᶜ.domRestrict f` is a covering map. -/
theorem IsClassMeromorphic.isRegularValue_iff_exists_isCoveringMapOn (hf : IsClassMeromorphic E f)
    {v : OnePoint ℂ} : IsRegularValue E f v ↔
      ∃ V : Set (OnePoint ℂ), IsOpen V ∧ v ∈ V ∧ IsCoveringMapOn (Eᶜ.domRestrict f) V :=
  ⟨fun hv ↦ ⟨regularValues E f, isOpen_regularValues E f, hv,
      fun _ hw ↦ hf.isRegularValue_iff_isEvenlyCovered.mp hw⟩,
   fun ⟨_, _, hvV, hcov⟩ ↦ hf.isRegularValue_iff_isEvenlyCovered.mpr (hcov v hvV)⟩

/-- A class $\mathbb{M}$ map `Eᶜ.domRestrict f` is a covering map over a set `s` if and only if
`s ⊆ regularValues E f`. -/
theorem IsClassMeromorphic.isCoveringMapOn_iff_subset_regularValues (hf : IsClassMeromorphic E f)
    (s : Set (OnePoint ℂ)) : IsCoveringMapOn (Eᶜ.domRestrict f) s ↔ s ⊆ regularValues E f :=
  ⟨fun hcov _ hv ↦ hf.isRegularValue_iff_isEvenlyCovered.mpr (hcov _ hv),
   fun hsub _ hv ↦ hf.isRegularValue_iff_isEvenlyCovered.mp (hsub hv)⟩

/-- For a class $\mathbb{M}$ map, `Eᶜ.domRestrict f` is a covering map over `regularValues E f`. -/
theorem IsClassMeromorphic.isCoveringMapOn_regularValues (hf : IsClassMeromorphic E f) :
    IsCoveringMapOn (Eᶜ.domRestrict f) (regularValues E f) :=
  (hf.isCoveringMapOn_iff_subset_regularValues _).mpr Subset.rfl

/-- For a class $\mathbb{M}$ map, the restriction of `f` to `Eᶜ ∩ f ⁻¹' (regularValues E f)` is a
covering map onto `regularValues E f`. -/
theorem IsClassMeromorphic.isCoveringMap_restrictPreimage_regularValues
    (hf : IsClassMeromorphic E f) :
    IsCoveringMap ((regularValues E f).restrictPreimage (Eᶜ.domRestrict f)) :=
  hf.isCoveringMapOn_regularValues.isCoveringMap_restrictPreimage

/-- **Minimality of `singularValues`**: for a class $\mathbb{M}$ map `f`, `Eᶜ.domRestrict f`
is a covering map on `Sᶜ` if and only if `singularValues E f ⊆ S`. -/
theorem IsClassMeromorphic.isCoveringMapOn_compl_iff_singularValues_subset
    (hf : IsClassMeromorphic E f) (S : Set (OnePoint ℂ)) :
    IsCoveringMapOn (Eᶜ.domRestrict f) Sᶜ ↔ singularValues E f ⊆ S := by
  rw [hf.isCoveringMapOn_iff_subset_regularValues, ← compl_singularValues, compl_subset_compl]

end CoveringCharacterization

end RegularSingularValues

/-! ### Critical Values, Asymptotic Values, and Postsingular Set -/

section CriticalAsymptoticPostsingular

variable {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}

/-- A point `z : OnePoint ℂ` is a **critical point** of `f` (with singularity set `E`) if
`z ∈ Eᶜ` and the manifold derivative `mfderiv 𝓘(ℂ) 𝓘(ℂ) f z` vanishes. -/
def IsCriticalPoint (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) (z : OnePoint ℂ) : Prop :=
  z ∈ Eᶜ ∧ mfderiv 𝓘(ℂ) 𝓘(ℂ) f z = 0

theorem isCriticalPoint_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (z : OnePoint ℂ) : IsCriticalPoint E f z ↔ z ∈ Eᶜ ∧ mfderiv 𝓘(ℂ) 𝓘(ℂ) f z = 0 := Iff.rfl

@[simp, grind =]
theorem isCriticalPoint_iff {z : OnePoint ℂ} :
    IsCriticalPoint E f z ↔ z ∈ Eᶜ ∧ mfderiv 𝓘(ℂ) 𝓘(ℂ) f z = 0 := Iff.rfl

/-- The set of critical values of `f` (with singularity set `E`). -/
def criticalValues (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) : Set (OnePoint ℂ) :=
  f '' {z | IsCriticalPoint E f z}

theorem criticalValues_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    criticalValues E f = f '' {z | IsCriticalPoint E f z} := rfl

@[simp, grind =]
theorem mem_criticalValues_iff {v : OnePoint ℂ} :
    v ∈ criticalValues E f ↔ ∃ z, IsCriticalPoint E f z ∧ f z = v := Iff.rfl

/-- For a class $\mathbb{M}$ map, a point `z ∈ Eᶜ` is a critical point if and only if its local
multiplicity exceeds `1`. -/
theorem IsClassMeromorphic.isCriticalPoint_iff_localMultiplicity_gt_one
    (hf : IsClassMeromorphic E f) {z : OnePoint ℂ} (hz : z ∈ Eᶜ) :
    IsCriticalPoint E f z ↔ 1 < TauCeti.RiemannSurface.localMultiplicity f z := by
  have hmdiff : ∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y :=
    Filter.eventually_of_mem (hf.isOpen_compl.mem_nhds hz) fun _ hy ↦ hf.mdifferentiableAt hy
  set c := chartAt ℂ z; set φ : ℂ → ℂ := fun u ↦ chartAt ℂ (f z) (f (c.symm u))
  have hφa : AnalyticAt ℂ φ (c z) := TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm hmdiff
  have hmf_zero : mfderiv 𝓘(ℂ) 𝓘(ℂ) f z = 0 ↔ deriv φ (c z) = 0 :=
    TauCeti.mfderiv_eq_zero_iff_deriv_chartAt_comp_comp_chartAt_symm_eq_zero
      (hf.mdifferentiableAt hz)
  have hpos := (TauCeti.RiemannSurface.localMultiplicity_pos_iff hmdiff).mpr
    (hf.not_eventuallyConst hz)
  have hone : TauCeti.RiemannSurface.localMultiplicity f z = 1 ↔ deriv φ (c z) ≠ 0 := by
    rw [TauCeti.RiemannSurface.localMultiplicity_def, analyticOrderNatAt,
      ENat.toNat_eq_iff one_ne_zero, Nat.cast_one]
    simpa only [φ, c.left_inv (mem_chart_source ℂ z)] using
      hφa.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero
  rw [isCriticalPoint_iff, and_iff_right hz, hmf_zero]
  exact ⟨fun hd0 ↦ Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hpos.ne', fun h1 ↦ hone.mp h1 hd0⟩,
    fun hgt ↦ by_contra fun hd0 ↦ hgt.ne' (hone.mpr hd0)⟩

/-- For a class $\mathbb{M}$ map, a point `z ∈ Eᶜ` is non-critical if and only if `f` is injective
on a neighborhood of `z`. -/
theorem IsClassMeromorphic.not_isCriticalPoint_iff_exists_injOn
    (hf : IsClassMeromorphic E f) {z : OnePoint ℂ} (hz : z ∈ Eᶜ) :
    ¬ IsCriticalPoint E f z ↔ ∃ U ∈ 𝓝 z, InjOn f U := by
  have hmdiff : ∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y :=
    Filter.eventually_of_mem (hf.isOpen_compl.mem_nhds hz) fun _ hy ↦ hf.mdifferentiableAt hy
  have hpos :=
    (TauCeti.RiemannSurface.localMultiplicity_pos_iff hmdiff).mpr (hf.not_eventuallyConst hz)
  rw [hf.isCriticalPoint_iff_localMultiplicity_gt_one hz,
    ← TauCeti.RiemannSurface.localMultiplicity_eq_one_iff hmdiff]; omega

/-- Every critical value of a class $\mathbb{M}$ map is a singular value. -/
theorem IsClassMeromorphic.criticalValues_subset_singularValues (hf : IsClassMeromorphic E f) :
    criticalValues E f ⊆ singularValues E f := by
  rintro v ⟨z, hz_crit, rfl⟩
  rw [mem_singularValues_iff]; rintro ⟨V, _, hfzV, -, hV_br⟩
  obtain ⟨F, hF⟩ := hV_br z ⟨hz_crit.1, hfzV⟩
  exact ((hf.not_isCriticalPoint_iff_exists_injOn hz_crit.1).mpr
    ⟨connectedComponentIn (Eᶜ ∩ f ⁻¹' V) z,
      hF.2.1.mem_nhds (mem_connectedComponentIn ⟨hz_crit.1, hfzV⟩), hF.bijOn_map.injOn⟩) hz_crit

/-- A continuous curve `γ : ℝ → OnePoint ℂ` on `[0, 1)` is an **asymptotic path** for `f` (with
singularity set `E`) with asymptotic value `v` if `γ` maps `[0, 1)` into `Eᶜ`, eventually leaves
every compact subset of `Eᶜ` as `t → 1⁻`, and `f (γ t) → v` as `t → 1⁻`. -/
def IsAsymptoticPath (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (γ : ℝ → OnePoint ℂ) (v : OnePoint ℂ) : Prop :=
  ContinuousOn γ (Ico 0 1) ∧ MapsTo γ (Ico 0 1) Eᶜ ∧
  (∀ K ⊆ Eᶜ, IsCompact K → ∀ᶠ t in 𝓝[<] 1, γ t ∉ K) ∧ Tendsto (f ∘ γ) (𝓝[<] 1) (𝓝 v)

theorem isAsymptoticPath_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (γ : ℝ → OnePoint ℂ) (v : OnePoint ℂ) : IsAsymptoticPath E f γ v ↔ ContinuousOn γ (Ico 0 1) ∧
      MapsTo γ (Ico 0 1) Eᶜ ∧ (∀ K ⊆ Eᶜ, IsCompact K → ∀ᶠ t in 𝓝[<] 1, γ t ∉ K) ∧
      Tendsto (f ∘ γ) (𝓝[<] 1) (𝓝 v) := Iff.rfl

@[simp, grind =]
theorem isAsymptoticPath_iff {γ : ℝ → OnePoint ℂ} {v : OnePoint ℂ} : IsAsymptoticPath E f γ v ↔
    ContinuousOn γ (Ico 0 1) ∧ MapsTo γ (Ico 0 1) Eᶜ ∧
    (∀ K ⊆ Eᶜ, IsCompact K → ∀ᶠ t in 𝓝[<] 1, γ t ∉ K) ∧ Tendsto (f ∘ γ) (𝓝[<] 1) (𝓝 v) := Iff.rfl

/-- Escaping every compact subset of `Eᶜ` as `t → 1⁻` is equivalent to tending to the neighborhood
filter `𝓝ˢ E` of `E`. -/
theorem isAsymptoticPath_iff_tendsto_nhdsSet {γ : ℝ → OnePoint ℂ} {v : OnePoint ℂ} :
    IsAsymptoticPath E f γ v ↔ ContinuousOn γ (Ico 0 1) ∧ MapsTo γ (Ico 0 1) Eᶜ ∧
      Tendsto γ (𝓝[<] 1) (𝓝ˢ E) ∧ Tendsto (f ∘ γ) (𝓝[<] 1) (𝓝 v) := by
  simp only [isAsymptoticPath_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [(hasBasis_nhdsSet E).tendsto_right_iff]
  refine ⟨fun hesc U ⟨hU, hEU⟩ ↦ ?_, fun htend K hKE hKcpt ↦
    htend Kᶜ ⟨hKcpt.isClosed.isOpen_compl, subset_compl_comm.mp hKE⟩⟩
  filter_upwards [hesc Uᶜ (compl_subset_compl.mpr hEU) hU.isClosed_compl.isCompact] with t ht
  simpa only [mem_compl_iff, not_not] using ht

/-- The set of asymptotic values of `f` (with singularity set `E`). -/
def asymptoticValues (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) : Set (OnePoint ℂ) :=
  {v | ∃ γ : ℝ → OnePoint ℂ, IsAsymptoticPath E f γ v}

theorem asymptoticValues_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    asymptoticValues E f = {v | ∃ γ : ℝ → OnePoint ℂ, IsAsymptoticPath E f γ v} := rfl

@[simp, grind =]
theorem mem_asymptoticValues_iff {v : OnePoint ℂ} :
    v ∈ asymptoticValues E f ↔ ∃ γ : ℝ → OnePoint ℂ, IsAsymptoticPath E f γ v := Iff.rfl

@[simp]
theorem asymptoticValues_empty (f : OnePoint ℂ → OnePoint ℂ) : asymptoticValues ∅ f = ∅ := by
  ext v; simp only [mem_asymptoticValues_iff, mem_empty_iff_false, iff_false]
  rintro ⟨γ, -, -, hesc, -⟩
  exact (hesc Set.univ (by simp) isCompact_univ).exists.elim fun _ ht ↦ ht (mem_univ _)

/-- Every asymptotic value of a class $\mathbb{M}$ map is a singular value. -/
theorem IsClassMeromorphic.asymptoticValues_subset_singularValues (hf : IsClassMeromorphic E f) :
    asymptoticValues E f ⊆ singularValues E f := by
  rintro v ⟨γ, hγ_cont, hγ_maps, hγ_esc, hγ_lim⟩
  rw [mem_singularValues_iff]; rintro ⟨V, hV_open, hvV, -, hV_br⟩
  obtain ⟨ε, hε, hε_spec⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hγ_lim.eventually (hV_open.mem_nhds hvV)))
  set t₀ : ℝ := max 0 (1 - ε / 2); have ht₀_nonneg : 0 ≤ t₀ := le_max_left _ _
  have ht₀_lt : t₀ < 1 := max_lt zero_lt_one (by linarith)
  have htail : ∀ t ∈ Ico t₀ 1, γ t ∈ Eᶜ ∩ f ⁻¹' V := fun t ht ↦
    ⟨hγ_maps ⟨ht₀_nonneg.trans ht.1, ht.2⟩, hε_spec (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]; linarith [(le_max_right _ _).trans ht.1])
      ht.2⟩
  obtain ⟨F, hF⟩ := hV_br (γ t₀) (htail t₀ ⟨le_rfl, ht₀_lt⟩)
  have hγ_tend : Tendsto γ (𝓝[<] 1) (𝓝 (F v)) := ((hF.2.2.1.continuousOn.continuousAt
    (hV_open.mem_nhds hvV)).tendsto.comp hγ_lim).congr' (Filter.eventually_of_mem
      (Ioo_mem_nhdsLT ht₀_lt) fun _ ht ↦ hF.2.2.2.2.2 ((isPreconnected_Ico.image γ (hγ_cont.mono
        (Ico_subset_Ico_left ht₀_nonneg))).subset_connectedComponentIn (mem_image_of_mem γ
        ⟨le_rfl, ht₀_lt⟩) (Set.image_subset_iff.mpr fun t ht ↦ htail t ht :
        γ '' Ico t₀ 1 ⊆ Eᶜ ∩ f ⁻¹' V) ⟨_, ⟨ht.1.le, ht.2⟩, rfl⟩))
  obtain ⟨K, hK_cpt, hK_nhds, hK_sub⟩ :=
    exists_compact_subset hf.isOpen_compl (hF.1 (hF.2.2.2.1.mapsTo hvV))
  obtain ⟨_, ht_in, ht_out⟩ := ((hγ_tend.eventually (mem_interior_iff_mem_nhds.mp hK_nhds)).and
    (hγ_esc K hK_sub hK_cpt)).exists; exact ht_out ht_in

/-- The **postsingular set** of `f` (with singularity set `E`): the closure of all well-defined
forward iterates `f^[n] v` of singular values `v ∈ singularValues E f` whose preceding orbit
points `f^[k] v` (`k < n`) stay in `Eᶜ`. -/
noncomputable def postsingularSet (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    Set (OnePoint ℂ) :=
  closure {w | ∃ v ∈ singularValues E f, ∃ n : ℕ, (∀ k < n, f^[k] v ∈ Eᶜ) ∧ f^[n] v = w}

theorem postsingularSet_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    postsingularSet E f =
      closure {w | ∃ v ∈ singularValues E f, ∃ n : ℕ, (∀ k < n, f^[k] v ∈ Eᶜ) ∧ f^[n] v = w} :=
  rfl

/-- The postsingular set is closed. -/
theorem isClosed_postsingularSet (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    IsClosed (postsingularSet E f) := isClosed_closure

/-- Every well-defined forward iterate of a singular value lies in `postsingularSet E f`. -/
theorem mem_postsingularSet_of_iterate {v : OnePoint ℂ} (hv : v ∈ singularValues E f) {n : ℕ}
    (hdom : ∀ k < n, f^[k] v ∈ Eᶜ) : f^[n] v ∈ postsingularSet E f :=
  subset_closure ⟨v, hv, n, hdom, rfl⟩

/-- The singular values are contained in the postsingular set. -/
theorem singularValues_subset_postsingularSet (E : Set (OnePoint ℂ))
    (f : OnePoint ℂ → OnePoint ℂ) : singularValues E f ⊆ postsingularSet E f := fun _ hv ↦
  mem_postsingularSet_of_iterate hv (n := 0) (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))

/-- For a map with empty singularity set, the postsingular set is the closure of all forward
orbits of singular values. -/
theorem postsingularSet_empty_eq (f : OnePoint ℂ → OnePoint ℂ) :
    postsingularSet ∅ f = closure (⋃ v ∈ singularValues ∅ f, ⋃ n : ℕ, {f^[n] v}) := by
  rw [postsingularSet_def]; congr 1; ext w; simp [eq_comm]

/-- For a class $\mathbb{M}$ map, `postsingularSet E f ∩ Eᶜ` is mapped into `postsingularSet E f`
by `f`. -/
theorem IsClassMeromorphic.mapsTo_postsingularSet_inter_compl (hf : IsClassMeromorphic E f) :
    MapsTo f (postsingularSet E f ∩ Eᶜ) (postsingularSet E f) := by
  set S : Set (OnePoint ℂ) :=
    {w | ∃ v ∈ singularValues E f, ∃ n : ℕ, (∀ k < n, f^[k] v ∈ Eᶜ) ∧ f^[n] v = w}
  have hS_maps : MapsTo f (S ∩ Eᶜ) S := by
    rintro _ ⟨⟨v, hv, n, hdom, rfl⟩, hxE⟩
    exact ⟨v, hv, n + 1, fun k hk ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (hdom k) fun h ↦ h ▸ hxE,
      Function.iterate_succ_apply' f n v⟩
  rintro w ⟨hwP, hwE⟩
  refine closure_mono (Set.image_subset_iff.mpr hS_maps)
    (mem_closure_image (hf.continuousOn.continuousAt (hf.isOpen_compl.mem_nhds hwE))
      (_root_.mem_closure_iff.mpr fun U hU hwU ↦ ?_))
  obtain ⟨x, ⟨hxU, hxE⟩, hxS⟩ :=
    (_root_.mem_closure_iff.mp hwP) (U ∩ Eᶜ) (hU.inter hf.isOpen_compl) ⟨hwU, hwE⟩
  exact ⟨x, hxU, hxS, hxE⟩

end CriticalAsymptoticPostsingular

/-! ### Section 3: Iversen's Characterization of Singular Values -/

section IversenCharacterization

variable {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}

private lemma isLocalHomeomorph_chart_comp_domRestrict (hf : IsClassMeromorphic E f)
    {v : OnePoint ℂ} {r : ℝ}
    (hV_disj : ∀ w ∈ (chartAt ℂ v).symm '' Metric.ball (chartAt ℂ v v) r,
      w ∉ criticalValues E f) :
    let e := chartAt ℂ v; let B := Metric.ball (e v) r; let V := e.symm '' B
    IsLocalHomeomorph (fun z : ↥(Eᶜ ∩ f ⁻¹' V) ↦ (⟨e
        (f z.val), chartBall_mem_ball z.property.2⟩ : ↥B)) := by
  intro e B V; set p : ↥(Eᶜ ∩ f ⁻¹' V) → ↥B :=
      fun z ↦ ⟨e (f z.val), chartBall_mem_ball z.property.2⟩
  have hV_sub := chartBall_subset_source v r
  have hpre_open := hf.continuousOn.isOpen_inter_preimage hf.isOpen_compl (isOpen_chartBall v r)
  have hp_cont : Continuous p := Continuous.subtype_mk (e.continuousOn.comp_continuous
    (hf.continuousOn.comp_continuous continuous_subtypeVal fun z ↦ z.property.1) fun z ↦ hV_sub
        z.property.2) _
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]; intro z
  obtain ⟨U₀, hU₀, hinj⟩ := (hf.not_isCriticalPoint_iff_exists_injOn z.property.1).mp
    fun hc ↦ hV_disj (f z.val) z.property.2 ⟨z.val, hc, rfl⟩
  obtain ⟨U₁, hU₁_sub, hU₁_open, hzU₁⟩ := mem_nhds_iff.mp hU₀
  have hN_open : IsOpen (Subtype.val ⁻¹' (U₁ ∩ (Eᶜ ∩ f ⁻¹' V)) : Set ↥(Eᶜ ∩ f ⁻¹' V)) :=
    (hU₁_open.inter hpre_open).preimage continuous_subtypeVal
  refine ⟨_, hN_open.mem_nhds ⟨hzU₁, z.property⟩,
    IsOpenEmbedding.of_continuous_injective_isOpenMap (hp_cont.comp continuous_subtypeVal)
      (fun x₁ x₂ hEq ↦ Subtype.ext (Subtype.ext (hinj (hU₁_sub x₁.property.1)
          (hU₁_sub x₂.property.1)
        (e.injOn (hV_sub x₁.val.property.2) (hV_sub x₂.val.property.2)
            (congrArg Subtype.val hEq))))) fun M hM ↦ ?_⟩
  rw [show (Subtype.val ⁻¹' (U₁ ∩ (Eᶜ ∩ f ⁻¹' V))).domRestrict p '' M =
      Subtype.val ⁻¹' (e '' (f '' (Subtype.val '' (Subtype.val '' M)))) by
    ext b; exact ⟨fun ⟨x, hxM, h⟩ ↦ ⟨f x.val.val, ⟨x.val.val, ⟨x.val, ⟨x, hxM, rfl⟩, rfl⟩, rfl⟩,
      congrArg Subtype.val h⟩, fun ⟨_, ⟨_, ⟨_, ⟨x, hxM, rfl⟩, rfl⟩, rfl⟩, hb⟩ ↦
      ⟨x, hxM, Subtype.ext hb⟩⟩]
  exact (e.isOpen_image_of_subset_source
    (hf.isOpen_image (by rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩; exact x.val.property.1)
      (hpre_open.isOpenMap_subtypeVal _ (hN_open.isOpenMap_subtypeVal M hM)))
    (by rintro _ ⟨_, ⟨_, ⟨x, -, rfl⟩, rfl⟩, rfl⟩; exact hV_sub x.val.property.2)).preimage
    continuous_subtypeVal

private lemma continuousOn_ite_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} {γ : ℝ → Y} {q : OpenPartialHomeomorph X Y} {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) {Γ : ℝ → X} (hΓ_cont : ContinuousOn Γ (Icc 0 a))
    (hΓ_lift : ∀ t ∈ Icc 0 a, p (Γ t) = γ t) (hγ_cont : Continuous γ)
    (ht_mem : ∀ t ∈ Icc a b, γ t ∈ q.target) (hpq : ∀ x ∈ q.source, p x = q x)
    (hΓa : q.symm (γ a) = Γ a) :
    let Γ' : ℝ → X := fun t ↦ if t ≤ a then Γ t else q.symm (γ t)
    ContinuousOn Γ' (Icc 0 b) ∧ Γ' 0 = Γ 0 ∧ ∀ t ∈ Icc 0 b, p (Γ' t) = γ t := by
  intro Γ'
  have h2 : ContinuousOn Γ' (Icc a b) :=
    (q.continuousOn_invFun.comp hγ_cont.continuousOn ht_mem).congr fun t ht ↦ by
      by_cases hta : t ≤ a
      · obtain rfl := le_antisymm hta ht.1; simpa [Γ', le_rfl] using hΓa.symm
      · simp [Γ', hta]
  refine ⟨(Icc_union_Icc_eq_Icc ha0 hab) ▸ (hΓ_cont.congr fun _ ht ↦ ite_eq_left
    ht.2).union_of_isClosed h2 isClosed_Icc isClosed_Icc, by simp [Γ', ha0], fun t ht ↦ ?_⟩
  by_cases hta : t ≤ a
  · simp [Γ', hta, hΓ_lift t ⟨ht.1, hta⟩]
  · simp only [Γ', ite_eq_right hta]
    rw [hpq _ (q.map_target (ht_mem t ⟨(not_le.mp hta).le, ht.2⟩)),
      q.right_inv (ht_mem t ⟨(not_le.mp hta).le, ht.2⟩)]

private lemma exists_limit_of_not_escape (hf : IsClassMeromorphic E f) {v : OnePoint ℂ} {r : ℝ}
    (hV_disj_asym : ∀ w ∈ (chartAt ℂ v).symm '' Metric.ball (chartAt ℂ v v) r,
      w ∉ asymptoticValues E f)
    {B : Set ℂ} {V : Set (OnePoint ℂ)} (hB : B = Metric.ball (chartAt ℂ v v) r)
    (hV : V = (chartAt ℂ v).symm '' B) {p : ↥(Eᶜ ∩ f ⁻¹' V) → ↥B}
    (hp_def : ∀ z, (p z).val = chartAt ℂ v (f z.val)) {γR : ℝ → ↥B} (hγR_cont : Continuous γR)
    {T : ℝ} (hT_pos : 0 < T) {Γall : ℝ → ↥(Eᶜ ∩ f ⁻¹' V)}
    (hΓall_cont : ContinuousOn Γall (Ico 0 T)) (hΓall_lift : ∀ t ∈ Ico 0 T, p (Γall t) = γR t) :
    ∃ zstar : ↥(Eᶜ ∩ f ⁻¹' V), p zstar = γR T ∧ ∃ s : ℕ → ℝ, (∀ n, 0 ≤ s n ∧ s n < T) ∧
      Tendsto s atTop (𝓝 T) ∧ Tendsto (Γall ∘ s) atTop (𝓝 zstar) := by classical
  set e := chartAt ℂ v; have hV_sub : V ⊆ e.source := hV ▸ hB ▸ chartBall_subset_source v r
  let η : ℝ → OnePoint ℂ := fun s ↦ (Γall (T * s)).val
  have hmul_maps : MapsTo (fun s : ℝ ↦ T * s) (Ico 0 1) (Ico 0 T) := fun _ hs ↦
    ⟨mul_nonneg hT_pos.le hs.1, by nlinarith [hs.2]⟩
  set w : OnePoint ℂ := e.symm (γR T).val; have hwV : w ∈ V :=
      hV ▸ ⟨(γR T).val, hB ▸ (γR T).property, rfl⟩
  have hmul_tend : Tendsto (fun s : ℝ ↦ T * s) (𝓝[<] 1) (𝓝 T) := by simpa only [mul_one] using
    ((continuous_const_mul T).continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hη_lim : Tendsto (f ∘ η) (𝓝[<] 1) (𝓝 w) := ((e.continuousOn_invFun.continuousAt
    (chartAt_onePoint_target v ▸ Filter.univ_mem)).tendsto.comp ((continuous_subtypeVal.comp
      hγR_cont).continuousAt.tendsto.comp hmul_tend)).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦ by
        have hlift : e (f (Γall (T * s)).val) = (γR (T * s)).val := (hp_def _).symm.trans
          (congrArg Subtype.val (hΓall_lift (T * s) (hmul_maps ⟨hs.1.le, hs.2⟩)))
        change e.symm (γR (T * s)).val = f (Γall (T * s)).val
        rw [← hlift, e.left_inv (hV_sub (Γall (T * s)).property.2)])
  have hnot_esc : ¬ ∀ K ⊆ Eᶜ, IsCompact K → ∀ᶠ s in 𝓝[<] 1, η s ∉ K := fun hesc ↦
    hV_disj_asym w (hB ▸ hV ▸ hwV) ⟨η, (continuous_subtypeVal.comp_continuousOn hΓall_cont).comp
      (continuous_const_mul T).continuousOn hmul_maps, fun s _ ↦ (Γall
          (T * s)).property.1, hesc, hη_lim⟩
  push Not at hnot_esc; obtain ⟨K, hKE, hKcpt, hfreq⟩ := hnot_esc
  have : NeBot (𝓝[<] (1 : ℝ) ⊓ 𝓟 {s | s ∈ Ico (0 : ℝ) 1 ∧ η s ∈ K}) :=
    Filter.frequently_iff_neBot.mp ((hfreq.and_eventually (Filter.eventually_of_mem
      (Ioo_mem_nhdsLT zero_lt_one) fun _ hs ↦ ⟨hs.1.le, hs.2⟩)).mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)
  obtain ⟨u, hu⟩ := Filter.exists_seq_tendsto (𝓝[<] (1 : ℝ) ⊓ 𝓟 {s | s ∈ Ico (0 : ℝ) 1 ∧ η s ∈ K})
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_principal.mp (hu.mono_right inf_le_right))
  let s₀ : ℕ → ℝ := fun n ↦ u (n + N)
  have hs_lt : Tendsto s₀ atTop (𝓝[<] 1) :=
    (hu.mono_right inf_le_left).comp (tendsto_add_atTop_nat N)
  have hs_mem : ∀ n, s₀ n ∈ Ico (0 : ℝ) 1 ∧ η (s₀ n) ∈ K := fun n ↦ hN (n + N) (Nat.le_add_left N n)
  have : FirstCountableTopology (OnePoint ℂ) := firstCountableTopology_onePointComplex
  obtain ⟨zstar, hzstarK, φ, hφ_mono, hφ_tend⟩ := hKcpt.isSeqCompact (fun n ↦ (hs_mem n).2)
  have hfzstar : f zstar = w := tendsto_nhds_unique
    ((hf.continuousOn.continuousAt (hf.isOpen_compl.mem_nhds (hKE hzstarK))).tendsto.comp hφ_tend)
    (hη_lim.comp (hs_lt.comp hφ_mono.tendsto_atTop))
  refine ⟨⟨zstar, hKE hzstarK, by rw [mem_preimage, hfzstar]; exact hwV⟩,
    Subtype.ext ((hp_def _).trans ?_), fun n ↦ T * s₀ (φ n),
    fun n ↦ ⟨mul_nonneg hT_pos.le (hs_mem (φ n)).1.1, by nlinarith [(hs_mem (φ n)).1.2]⟩,
    by simpa only [Function.comp_def, mul_one] using ((continuous_const_mul T).continuousAt
      (x := (1 : ℝ))).tendsto.comp
        ((hs_lt.mono_right nhdsWithin_le_nhds).comp hφ_mono.tendsto_atTop),
    IsInducing.subtypeVal.tendsto_nhds_iff.mpr hφ_tend⟩
  change e (f zstar) = (γR T).val; rw [hfzstar]
  exact e.right_inv (by rw [chartAt_onePoint_target]; trivial)

private lemma exists_path_lift_on_chartBall (hf : IsClassMeromorphic E f) {v : OnePoint ℂ} {r : ℝ}
    (hV_disj_crit : ∀ w ∈ (chartAt ℂ v).symm '' Metric.ball (chartAt ℂ v v) r,
      w ∉ criticalValues E f)
    (hV_disj_asym : ∀ w ∈ (chartAt ℂ v).symm '' Metric.ball (chartAt ℂ v v) r,
      w ∉ asymptoticValues E f) :
    let e := chartAt ℂ v; let B := Metric.ball (e v) r; let V := e.symm '' B
    let p : ↥(Eᶜ ∩ f ⁻¹' V) → ↥B := fun z ↦ ⟨e (f z.val), chartBall_mem_ball z.property.2⟩
    ∀ (γ : C(I, ↥B)) (z₀ : ↥(Eᶜ ∩ f ⁻¹' V)), p z₀ = γ 0 →
      ∃ Γ : C(I, ↥(Eᶜ ∩ f ⁻¹' V)), Γ 0 = z₀ ∧ p ∘ Γ = γ := by classical
  intro e B V p γ z₀ hz₀
  have hp : IsLocalHomeomorph p := isLocalHomeomorph_chart_comp_domRestrict hf hV_disj_crit
  have hsep : IsSeparatedMap p := T2Space.isSeparatedMap p
  let γR : ℝ → ↥B := fun t ↦ γ (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have hγR_cont : Continuous γR := γ.continuous.comp continuous_projIcc
  let S : Set ℝ := {a | a ∈ Icc (0 : ℝ) 1 ∧ ∃ Γ : ℝ → ↥(Eᶜ ∩ f ⁻¹' V),
    ContinuousOn Γ (Icc 0 a) ∧ Γ 0 = z₀ ∧ ∀ t ∈ Icc 0 a, p (Γ t) = γR t}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ z₀, continuousOn_const, rfl,
    fun t ht ↦ by rw [le_antisymm ht.2 ht.1, hz₀]; congr 1; exact Subtype.ext (by simp)⟩
  have hSbdd : BddAbove S := ⟨1, fun _ ha ↦ ha.1.2⟩
  have hstep : ∀ {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
      {Γ : ℝ → ↥(Eᶜ ∩ f ⁻¹' V)} (hΓc : ContinuousOn Γ (Icc 0 a)) (hΓ0 : Γ 0 = z₀)
      (hΓl : ∀ t ∈ Icc 0 a, p (Γ t) = γR t) {q : OpenPartialHomeomorph _ _}
      (hqa : Γ a ∈ q.source) (hpq : ∀ x ∈ q.source, p x = q x)
      (hball : ∀ t ∈ Icc a b, γR t ∈ q.target), b ∈ S :=
    fun {a b} ha0 hab hb1 {Γ} hΓc hΓ0 hΓl {q} hqa hpq hball ↦
      let ⟨hc, h0, hl⟩ := continuousOn_ite_lift ha0 hab hΓc hΓl hγR_cont hball hpq
        (by rw [← hΓl _ ⟨ha0, le_rfl⟩, hpq _ hqa, q.left_inv hqa])
      ⟨⟨ha0.trans hab, hb1⟩, _, hc, h0.trans hΓ0, hl⟩
  have hball_of : ∀ (a : ℝ) (z : ↥(Eᶜ ∩ f ⁻¹' V)), p z = γR a →
      ∃ q : OpenPartialHomeomorph _ _, z ∈ q.source ∧ (∀ x ∈ q.source, p x = q x) ∧
        ∃ δ > 0, ∀ t, dist t a < δ → γR t ∈ q.target := fun a z hza ↦ by
    obtain ⟨q, hz, hpq⟩ := hp z
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (hγR_cont.continuousAt.preimage_mem_nhds
        (q.open_target.mem_nhds (by rw [← hza, hpq]; exact q.map_source hz)))
    exact ⟨q, hz, fun _ _ ↦ by rw [hpq], δ, hδ, fun _ ht ↦ hsub ht⟩
  have hextend : ∀ a ∈ S, a < 1 → ∃ b ∈ S, a < b := by
    rintro a ⟨⟨ha0, _⟩, Γ, hΓc, hΓ0, hΓl⟩ ha1
    obtain ⟨q, hqa, hpq, δ, hδ, hδ_sub⟩ := hball_of a (Γ a) (hΓl a ⟨ha0, le_rfl⟩)
    set b : ℝ := min 1 (a + δ / 2); have hab : a < b := lt_min ha1 (by linarith)
    exact ⟨b, hstep ha0 hab.le (min_le_left _ _) hΓc hΓ0 hΓl hqa hpq fun t ht ↦ hδ_sub t (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [min_le_right (1 : ℝ) (a + δ / 2), ht.2]), hab⟩
  set T : ℝ := sSup S
  have hT_pos : 0 < T :=
    let ⟨b, hbS, hb0⟩ := hextend 0 h0S zero_lt_one; hb0.trans_le (le_csSup hSbdd hbS)
  have hT_le : T ≤ 1 := csSup_le ⟨0, h0S⟩ fun _ ha ↦ ha.1.2
  choose ΓS hΓS_cont hΓS0 hΓS_lift using fun (a : S) ↦ a.property.2
  let Γall : ℝ → ↥(Eᶜ ∩ f ⁻¹' V) := fun t ↦ if ht : ∃ a : S, t ≤ a.val then ΓS ht.choose t else z₀
  have hΓall_eq : ∀ a : S, EqOn Γall (ΓS a) (Icc 0 a.val) := fun a t ht ↦ by
    have hex : ∃ b : S, t ≤ b.val := ⟨a, ht.2⟩; simp only [Γall, dite_eq_left hex]
    exact (hsep.eqOn_of_comp_eqOn hp.isLocallyInjective isPreconnected_Icc
      ((hΓS_cont hex.choose).mono (Icc_subset_Icc_right (min_le_right _ _)))
      ((hΓS_cont a).mono (Icc_subset_Icc_right (min_le_left _ _)))
      (fun s hs ↦ (hΓS_lift hex.choose s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).trans
        (hΓS_lift a s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).symm)
      ⟨le_rfl, le_min a.property.1.1 hex.choose.property.1.1⟩ ((hΓS0 hex.choose).trans
          (hΓS0 a).symm))
      ⟨ht.1, le_min ht.2 hex.choose_spec⟩
  have hΓall_cont : ContinuousOn Γall (Ico 0 T) := fun t ht ↦ by
    obtain ⟨a, haS, hta⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ ht.2
    have hmem : Icc 0 a ∈ 𝓝[Ico 0 T] t := Filter.mem_of_superset (inter_mem
      (nhdsWithin_le_nhds (Iio_mem_nhds hta)) self_mem_nhdsWithin) fun _ h ↦ ⟨h.2.1, h.1.le⟩
    exact ((hΓS_cont ⟨a, haS⟩ t ⟨ht.1, hta.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun _ hs ↦ hΓall_eq ⟨a, haS⟩ hs) (hΓall_eq _ ⟨ht.1, hta.le⟩)
  have hΓall0 : Γall 0 = z₀ := (hΓall_eq ⟨0, h0S⟩ ⟨le_rfl, le_rfl⟩).trans (hΓS0 ⟨0, h0S⟩)
  have hΓall_lift : ∀ t ∈ Ico 0 T, p (Γall t) = γR t := fun t ht ↦
    let ⟨a, haS, hta⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ ht.2
    (hΓall_eq ⟨a, haS⟩ ⟨ht.1, hta.le⟩) ▸ hΓS_lift ⟨a, haS⟩ t ⟨ht.1, hta.le⟩
  have hTS : T ∈ S := by
    obtain ⟨zstar, hpzX, s, hs_mem, hs_tend, hΓ_tend⟩ := exists_limit_of_not_escape hf hV_disj_asym
      rfl rfl (fun _ ↦ rfl) hγR_cont hT_pos hΓall_cont hΓall_lift
    obtain ⟨q, hq_src, hpq, δ, hδ, hδ_sub⟩ := hball_of T zstar hpzX
    obtain ⟨n, hn_gt, hΓt₀_src⟩ := ((hs_tend.eventually
      (Ioi_mem_nhds (by linarith : T - δ / 2 < T))).and
      (hΓ_tend.eventually (q.open_source.mem_nhds hq_src))).exists
    exact hstep (hs_mem n).1 (hs_mem n).2.le hT_le
      (hΓall_cont.mono (Icc_subset_Ico_right (hs_mem n).2)) hΓall0
      (fun t ht ↦ hΓall_lift t ⟨ht.1, ht.2.trans_lt (hs_mem n).2⟩) hΓt₀_src hpq fun t ht ↦
      hδ_sub t (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith [ht.1, hn_gt])
  have hT1 : T = 1 := by_contra fun hne ↦
    let ⟨b, hbS, hTb⟩ := hextend T hTS (lt_of_le_of_ne hT_le hne); hTb.not_ge (le_csSup hSbdd hbS)
  rw [hT1] at hTS; obtain ⟨Γ, hΓ_cont, hΓ0, hΓ_lift⟩ := hTS.2
  refine ⟨⟨fun t ↦ Γ t.val, hΓ_cont.comp_continuous continuous_subtypeVal fun t ↦ t.property⟩,
      hΓ0, ?_⟩
  ext t; change (p (Γ t.val)).val = (γ t).val
  rw [hΓ_lift t.val t.property]; simp only [γR, Set.projIcc_of_mem zero_le_one t.property]

private lemma existsUnique_section_chartBall {X : Type*} [TopologicalSpace X] [T2Space X]
    {c : ℂ} {r : ℝ} (hr : 0 < r) {p : X → ↥(Metric.ball c r)}
    (hp : IsLocalHomeomorph p) (hlifts : ∀ (γ : C(I, ↥(Metric.ball c r))) (z₀ : X),
      p z₀ = γ 0 → ∃ Γ : C(I, X), Γ 0 = z₀ ∧ p ∘ Γ = γ) :
    ∀ z₀ : X, ∃! G : C(↥(Metric.ball c r), X),
      G (p z₀) = z₀ ∧ p ∘ G = ContinuousMap.id ↥(Metric.ball c r) := fun z₀ ↦ by
  have hsep := T2Space.isSeparatedMap p
  have := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_ball c r).isPathConnected (Metric.nonempty_ball.mpr hr))
  have : LocallyPathConnectedSpace ↥(Metric.ball c r) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  refine hp.existsUnique_continuousMap_lifts (ContinuousMap.id _) (p z₀) z₀ rfl
    (fun γ hγ0 ↦ hlifts γ z₀ hγ0.symm) fun γ γ' Γ Γ' hγ0 hγ'0 hΓ0 hΓ'0 hΓl hΓ'l h1 ↦ ?_
  let H : γ.HomotopyRel γ' {0, 1} :=
    { toFun := fun ts ↦ ⟨(1 - (ts.1 : ℝ)) • (γ ts.2).val + (ts.1 : ℝ) • (γ' ts.2).val,
        convex_ball c r (γ ts.2).property (γ' ts.2).property
          (sub_nonneg.mpr ts.1.property.2) ts.1.property.1 (sub_add_cancel _ _)⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      map_zero_left := fun _ ↦ Subtype.ext (by simp)
      map_one_left := fun _ ↦ Subtype.ext (by simp)
      prop' := fun t s hs ↦ Subtype.ext <| by
        change (1 - (t : ℝ)) • (γ s).val + (t : ℝ) • (γ' s).val = (γ s).val
        rcases hs with rfl | rfl
        · rw [congrArg Subtype.val (hγ'0.trans hγ0.symm), ← add_smul, sub_add_cancel, one_smul]
        · rw [congrArg Subtype.val h1.symm, ← add_smul, sub_add_cancel, one_smul] }
  choose L hL0 hLl using fun t : I ↦ hlifts ⟨fun s ↦ H (t, s), H.continuous.comp
    (continuous_const.prodMk continuous_id)⟩ z₀
      (by change p z₀ = H (t, 0); rw [H.eq_fst t (Or.inl rfl), hγ0])
  have huniq : ∀ (G₀ : C(I, X)) (k : I), G₀ 0 = z₀ → p ∘ G₀ = (fun s ↦ H (k, s)) → G₀ = L k :=
    fun G₀ k hG0 hGl ↦ DFunLike.ext' <| hsep.eq_of_comp_eq hp.isLocallyInjective G₀.continuous
      (L k).continuous (hGl.trans (hLl k).symm) 0 (hG0.trans (hL0 k).symm)
  rw [huniq Γ 0 hΓ0 (funext fun s ↦ by rw [congrFun hΓl s]; simp [H]), huniq Γ' 1 hΓ'0
      (funext fun s ↦ by rw [congrFun hΓ'l s]; simp [H]), hp.monodromy_theorem hsep H L
      (fun t s ↦ congrFun (hLl t) s) (fun t ↦ (hL0 t).trans (hL0 0).symm) 1]

/-- **Iversen's characterization of singular values**: for every class $\mathbb{M}$ map `f` with
singularity set `E`, the set of singular values equals the closure of the union of the critical
values and the asymptotic values. -/
theorem IsClassMeromorphic.singularValues_eq_closure_criticalValues_union_asymptoticValues
    (hf : IsClassMeromorphic E f) :
    singularValues E f = closure (criticalValues E f ∪ asymptoticValues E f) := by classical
  refine Subset.antisymm ?_ (closure_minimal
    (union_subset hf.criticalValues_subset_singularValues hf.asymptoticValues_subset_singularValues)
    (isClosed_singularValues E f))
  intro v hv_sing; by_contra hv_not_cl
  rw [mem_singularValues_iff] at hv_sing; apply hv_sing
  obtain ⟨r, hr, hV_sub_W⟩ :=
    exists_chartBall_subset (isClosed_closure.isOpen_compl.mem_nhds hv_not_cl)
  set e := chartAt ℂ v; set B := Metric.ball (e v) r; set V := e.symm '' B
  have hV_open := isOpen_chartBall v r; have hV_sub_src := chartBall_subset_source v r
  let p : ↥(Eᶜ ∩ f ⁻¹' V) → ↥B := fun z ↦ ⟨e (f z.val), chartBall_mem_ball z.property.2⟩
  have hp : IsLocalHomeomorph p := isLocalHomeomorph_chart_comp_domRestrict hf
    (fun _ hw hc ↦ hV_sub_W hw (subset_closure (Or.inl hc)))
  choose G hG_spec hG_uniq using existsUnique_section_chartBall hr hp
    (exists_path_lift_on_chartBall hf (fun _ hw hc ↦ hV_sub_W hw (subset_closure (Or.inl hc)))
      (fun _ hw ha ↦ hV_sub_W hw (subset_closure (Or.inr ha))))
  have hrange_open : ∀ z : ↥(Eᶜ ∩ f ⁻¹' V), IsOpen (Set.range (G z)) := fun z ↦
    isOpen_iff_mem_nhds.mpr <| by
      rintro _ ⟨b, rfl⟩
      obtain ⟨q, hq_src, hpq⟩ := hp (G z b); have hpb := congrFun (hG_spec z).2 b
      dsimp only [Function.comp_apply, ContinuousMap.id_apply] at hpb
      refine Filter.mem_of_superset ((q.open_source.inter ((q.open_target.inter
        (q.open_source.preimage (G z).continuous)).preimage hp.continuous)).mem_nhds
        ⟨hq_src, by rw [hpq]; exact q.map_source hq_src,
          by rw [mem_preimage, hpb]; exact hq_src⟩) ?_
      rintro x ⟨hx_src, -, hx_G⟩
      exact ⟨p x, q.injOn hx_G hx_src (by rw [← hpq]; exact congrFun (hG_spec z).2 (p x))⟩
  have hpre_open := hf.continuousOn.isOpen_inter_preimage hf.isOpen_compl hV_open
  refine ⟨V, hV_open, mem_chartBall_self v hr, isConnected_chartBall v hr, fun z hz ↦ ?_⟩
  let zX : ↥(Eᶜ ∩ f ⁻¹' V) := ⟨z, hz⟩; let F : OnePoint ℂ → OnePoint ℂ :=
    fun w ↦ if hw : w ∈ V then (G zX ⟨e w, chartBall_mem_ball hw⟩).val else z
  have hF_apply : ∀ u : ↥B, F (e.symm u.val) = (G zX u).val := fun u ↦ by
    dsimp only [F]; rw [dite_eq_left ⟨u.val, u.property, rfl⟩]
    exact congrArg (fun a : ↥B ↦ (G zX a).val)
      (Subtype.ext (e.right_inv (by rw [chartAt_onePoint_target]; trivial)))
  set U : Set (OnePoint ℂ) := Subtype.val '' Set.range (G zX)
  have hU_eq_img : U = F '' V := by
    ext x
    exact ⟨by rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨e.symm u.val, ⟨u.val, u.property, rfl⟩, hF_apply u⟩,
      by rintro ⟨_, ⟨u, huB, rfl⟩, rfl⟩; exact ⟨G zX ⟨u, huB⟩, mem_range_self _, (hF_apply _).symm⟩⟩
  have hU_open := hpre_open.isOpenMap_subtypeVal _ (hrange_open zX)
  have hU_sub_pre : U ⊆ Eᶜ ∩ f ⁻¹' V := by rintro _ ⟨y, -, rfl⟩; exact y.property
  have hcompl_open : IsOpen ((Eᶜ ∩ f ⁻¹' V) \ U) := isOpen_iff_mem_nhds.mpr fun y ⟨hy_pre, hyU⟩ ↦ by
    let yX : ↥(Eᶜ ∩ f ⁻¹' V) := ⟨y, hy_pre⟩
    refine Filter.mem_of_superset ((hpre_open.isOpenMap_subtypeVal _ (hrange_open yX)).mem_nhds
      ⟨yX, ⟨p yX, (hG_spec yX).1⟩, rfl⟩) ?_
    rintro x ⟨xX, ⟨bx, hbx⟩, rfl⟩; refine ⟨xX.property, ?_⟩; rintro ⟨_, ⟨bz, rfl⟩, hxEq⟩
    have hsec : ∀ {yX bx}, G yX bx = xX → G yX (p xX) = xX := fun {yX bx} h ↦ by
      have : bx = p xX := by rw [← h]; exact (congrFun (hG_spec yX).2 bx).symm
      rwa [← this]
    have hG_eq := (hG_uniq xX (G zX) ⟨hsec (Subtype.ext hxEq), (hG_spec zX).2⟩).trans
      (hG_uniq xX (G yX) ⟨hsec hbx, (hG_spec yX).2⟩).symm
    exact hyU ⟨yX, ⟨p yX, by rw [hG_eq]; exact (hG_spec yX).1⟩, rfl⟩
  have : PreconnectedSpace ↥B := isPreconnected_iff_preconnectedSpace.mp
    (convex_ball (e v) r).isPreconnected; have hzU : z ∈ U := ⟨zX, ⟨p zX, (hG_spec zX).1⟩, rfl⟩
  rw [← eq_connectedComponentIn_of_clopen hzU hU_sub_pre
    ((show U = (Subtype.val ∘ G zX) '' Set.univ by rw [Set.image_univ, Set.range_comp]) ▸
      isPreconnected_univ.image _ (continuous_subtypeVal.comp (G zX).continuous).continuousOn)
    hU_open hcompl_open]
  have hfG : ∀ u : ↥B, f (G zX u).val = e.symm u.val := fun u ↦ ((e.left_inv (hV_sub_src
    (G zX u).property.2)).symm).trans (congrArg e.symm (congrArg Subtype.val (congrFun
        (hG_spec zX).2 u)))
  exact ⟨F, hf.isConformalInverseBranchOn_of_invOn (hU_sub_pre.trans inter_subset_left) hU_open
    (fun _ hx ↦ (hU_sub_pre hx).2) (fun _ hw ↦ hU_eq_img ▸ mem_image_of_mem F hw) (by
      rintro _ ⟨u, huB, rfl⟩; rw [hF_apply ⟨u, huB⟩, hfG]) (by
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩; rw [hfG, hF_apply])⟩

/-- For a class $\mathbb{M}$ map with empty singularity set (a non-constant rational map), the
singular values equal the closure of the critical values. -/
theorem IsClassMeromorphic.singularValues_eq_closure_criticalValues_of_eq_empty
    (hf : IsClassMeromorphic E f) (hE : E = ∅) :
    singularValues E f = closure (criticalValues E f) := by
  subst hE
  rw [hf.singularValues_eq_closure_criticalValues_union_asymptoticValues, asymptoticValues_empty,
    union_empty]

end IversenCharacterization

/-! ### Section 4: Concrete Witnesses and Non-Class-$\mathbb{M}$ Counterexamples -/

section ConcreteWitnesses

private lemma mdifferentiableWithinAt_coe_of_differentiable {f : OnePoint ℂ → OnePoint ℂ}
    {g : ℂ → ℂ} {S : Set (OnePoint ℂ)} (hg : Differentiable ℂ g)
    (hfg : ∀ x : ℂ, f x = (g x : OnePoint ℂ)) (c : ℂ) :
    MDifferentiableWithinAt 𝓘(ℂ) 𝓘(ℂ) f S c := by
  have hsrc : (c : OnePoint ℂ) ∈ affineChart.source := by
    rw [affineChart_source]; exact coe_ne_infty c
  refine ((OnePoint.mdifferentiableAt_coe_comp_iff.mpr ((hg _).mdifferentiableAt.comp
    (c : OnePoint ℂ) (mdifferentiableAt_atlas (Or.inl rfl) hsrc))).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isClosed_infty.isOpen_compl.mem_nhds (coe_ne_infty c)) fun _ hw ↦ by
      obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hw; simp [hfg x])).mdifferentiableWithinAt

/-- The squaring map `z ↦ z ^ 2` extended to the Riemann sphere `OnePoint ℂ` by sending `∞ ↦ ∞`. -/
def squareSphere (z : OnePoint ℂ) : OnePoint ℂ := z.elim ∞ fun c ↦ ((c ^ 2 : ℂ) : OnePoint ℂ)

@[simp] theorem squareSphere_coe (c : ℂ) :
    squareSphere (c : OnePoint ℂ) = ((c ^ 2 : ℂ) : OnePoint ℂ) := rfl

@[simp] theorem squareSphere_infty : squareSphere ∞ = ∞ := rfl

private lemma invChart_squareSphere (w : OnePoint ℂ) :
    invChart (squareSphere w) = (invChart w) ^ 2 := by
  induction w using OnePoint.rec <;> simp [inv_pow]

/-- The squaring map `Complex.squareSphere` belongs to class $\mathbb{M}$ with empty singularity
set. -/
theorem isClassMeromorphic_squareSphere : IsClassMeromorphic ∅ squareSphere := by
  refine ⟨isClosed_empty, fun z _ ↦ ?_, fun _ h ↦ absurd h (notMem_empty _), fun z _ hconst ↦ ?_⟩
  · induction z using OnePoint.rec with
    | infty =>
      have hsrc : (∞ : OnePoint ℂ) ∈ invChart.source := by
        rw [invChart_source]; exact infty_ne_coe 0
      have hEq : squareSphere =ᶠ[𝓝 (∞ : OnePoint ℂ)] fun w ↦ invChart.symm ((invChart w) ^ 2) :=
        Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds (infty_ne_coe (0 : ℂ))) fun w hw ↦
          OnePoint.rec (by simp)
            (fun x hw' ↦ by simp [inv_pow, show x ≠ 0 from fun h ↦ hw' (congrArg _ h)]) w hw
      refine MDifferentiableAt.mdifferentiableWithinAt ((OnePoint.mdifferentiableAt_iff_of_eq_infty
        squareSphere_infty).mpr ⟨((OnePoint.contMDiff_invChart_symm
          (𝕜 := ℂ)).continuous.continuousAt.comp ((continuous_pow 2).continuousAt.comp
          (invChart.continuousAt hsrc))).congr hEq.symm, ?_⟩)
      rw [show invChart ∘ squareSphere = fun w ↦ (invChart w) ^ 2 from funext invChart_squareSphere]
      exact (differentiable_pow (𝕜 := ℂ) 2 (invChart ∞)).mdifferentiableAt.comp ∞
        (mdifferentiableAt_atlas (Or.inr rfl) hsrc)
    | coe c =>
      exact mdifferentiableWithinAt_coe_of_differentiable (differentiable_pow 2) squareSphere_coe c
  · induction z using OnePoint.rec with
    | infty =>
      obtain ⟨K, ⟨-, hKcpt⟩, hKsub⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hconst
      obtain ⟨R, hR⟩ := hKcpt.isBounded.subset_closedBall (0 : ℂ)
      exact coe_ne_infty (((max R 0 + 1 : ℝ) : ℂ) ^ 2) (hKsub (Or.inl ⟨_, fun hx ↦ by
        have h1 : ‖((max R 0 + 1 : ℝ) : ℂ)‖ ≤ R := mem_closedBall_zero_iff.mp (hR hx)
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [le_max_right R 0])] at h1
        linarith [le_max_left R 0], rfl⟩))
    | coe c =>
      obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (show ∀ᶠ u in 𝓝 c, u ^ 2 = c ^ 2
        from Filter.eventually_of_mem (OnePoint.continuous_coe.continuousAt.tendsto hconst)
          fun _ hu ↦ OnePoint.coe_injective hu)
      have hb : ∀ t : ℝ, |t| < δ → (c + (t : ℂ)) ^ 2 = c ^ 2 := fun t ht ↦ hball <|
        Metric.mem_ball.mpr <| by simpa [dist_eq_norm, Complex.norm_real, Real.norm_eq_abs] using ht
      have h1 := hb (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
      have h2 := hb (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
      push_cast at h1 h2
      have hsq : ((δ : ℂ) / 2) ^ 2 = 0 := by linear_combination (h1 + h2) / 2
      have hhalf : (δ : ℂ) / 2 = 0 := mul_self_eq_zero.mp (by simpa [sq] using hsq)
      exact Complex.ofReal_ne_zero.mpr hδ.ne' (by linear_combination 2 * hhalf)

private lemma isCriticalPoint_squareSphere_iff (z : OnePoint ℂ) :
    IsCriticalPoint ∅ squareSphere z ↔ z = ((0 : ℂ) : OnePoint ℂ) ∨ z = ∞ := by
  induction z using OnePoint.rec with
  | infty =>
    have hφ : chartAt ℂ (squareSphere ∞) ∘ squareSphere ∘ (chartAt ℂ ∞).symm = fun u : ℂ ↦ u ^ 2 :=
      funext fun u ↦ by
        simp only [Function.comp_apply, squareSphere_infty, chartAt_infty, invChart_squareSphere]
        rw [invChart.right_inv (by rw [invChart_target]; trivial)]
    have hmf0 : mfderiv 𝓘(ℂ) 𝓘(ℂ) squareSphere ∞ = 0 := by
      rw [TauCeti.mfderiv_eq_zero_iff_deriv_chartAt_comp_comp_chartAt_symm_eq_zero
        (isClassMeromorphic_squareSphere.mdifferentiableAt (by simp))]
      have hφ' : (fun u ↦ chartAt ℂ (squareSphere ∞) (squareSphere ((chartAt ℂ ∞).symm u))) =
          fun u : ℂ ↦ u ^ 2 := hφ
      rw [hφ', chartAt_infty, invChart_infty]
      simp
    exact iff_of_true ⟨by simp, hmf0⟩ (Or.inr rfl)
  | coe c =>
    have hmf0 : mfderiv 𝓘(ℂ) 𝓘(ℂ) squareSphere (c : OnePoint ℂ) = 0 ↔ (2 : ℂ) * c = 0 := by
      rw [TauCeti.mfderiv_eq_zero_iff_deriv_chartAt_comp_comp_chartAt_symm_eq_zero
        (isClassMeromorphic_squareSphere.mdifferentiableAt (by simp))]
      have hφ : (fun u ↦ chartAt ℂ (squareSphere (c : OnePoint ℂ))
          (squareSphere ((chartAt ℂ (c : OnePoint ℂ)).symm u))) = fun u : ℂ ↦ u ^ 2 :=
        funext fun u ↦ by simp
      rw [hφ, chartAt_coe, affineChart_coe, (hasDerivAt_pow 2 c).deriv]
      norm_num
    rw [isCriticalPoint_iff, and_iff_right (by simp), hmf0, mul_eq_zero,
      or_iff_right (two_ne_zero' ℂ)]
    exact ⟨fun hc0 ↦ Or.inl (congrArg _ hc0),
      fun h ↦ h.elim (fun hc0 ↦ OnePoint.coe_injective hc0)
        fun hinf ↦ absurd hinf (coe_ne_infty c)⟩

/-- The critical values of `Complex.squareSphere` are `{0, ∞}`. -/
theorem criticalValues_squareSphere :
    criticalValues ∅ squareSphere = {((0 : ℂ) : OnePoint ℂ), ∞} := by
  ext v; simp only [mem_criticalValues_iff, isCriticalPoint_squareSphere_iff, mem_insert_iff,
    mem_singleton_iff]
  exact ⟨fun ⟨_, h, hv⟩ ↦ h.elim (fun h0 ↦ Or.inl (by rw [← hv, h0]; simp))
    (fun hinf ↦ Or.inr (by rw [← hv, hinf]; rfl)),
    fun h ↦ h.elim (fun h0 ↦ ⟨_, Or.inl rfl, by simp [h0]⟩) (fun hinf ↦ ⟨∞, Or.inr rfl, hinf.symm⟩)⟩

/-- `Complex.squareSphere` has no asymptotic values. -/
theorem asymptoticValues_squareSphere :
    asymptoticValues ∅ squareSphere = ∅ := asymptoticValues_empty _

/-- The singular values of `Complex.squareSphere` are `{0, ∞}`. -/
theorem singularValues_squareSphere :
    singularValues ∅ squareSphere = {((0 : ℂ) : OnePoint ℂ), ∞} := by
  rw [isClassMeromorphic_squareSphere.singularValues_eq_closure_criticalValues_of_eq_empty rfl,
    criticalValues_squareSphere]
  exact (isClosed_singleton.union isClosed_singleton).closure_eq

/-- The postsingular set of `Complex.squareSphere` is `{0, ∞}`. -/
theorem postsingularSet_squareSphere :
    postsingularSet ∅ squareSphere = {((0 : ℂ) : OnePoint ℂ), ∞} := by
  have h0 : ∀ n : ℕ, squareSphere^[n] ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) :=
    Nat.rec rfl fun _ ih ↦ by rw [Function.iterate_succ_apply', ih]; simp
  have hinf : ∀ n : ℕ, squareSphere^[n] (∞ : OnePoint ℂ) = ∞ :=
    Nat.rec rfl fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, squareSphere_infty]
  rw [postsingularSet_empty_eq, singularValues_squareSphere, show (⋃ v ∈ ({((0 : ℂ) : OnePoint ℂ),
      ∞} : Set (OnePoint ℂ)), ⋃ n : ℕ, {squareSphere^[n] v}) = {((0 : ℂ) : OnePoint ℂ), ∞} by
    ext w; simp only [mem_iUnion, mem_insert_iff, mem_singleton_iff, exists_prop]
    exact ⟨fun ⟨_, h, n, hw⟩ ↦ h.elim (fun h ↦ Or.inl (by rw [hw, h, h0 n])) (fun h ↦
      Or.inr (by rw [hw, h, hinf n])), fun h ↦ h.elim (fun h ↦ ⟨_, Or.inl rfl, 0, h⟩)
      (fun h ↦ ⟨∞, Or.inr rfl, 0, h⟩)⟩]
  exact (isClosed_singleton.union isClosed_singleton).closure_eq

/-- The complex exponential `Complex.exp` extended to `OnePoint ℂ` by sending `∞ ↦ ∞`, viewed as
a class $\mathbb{M}$ map with singularity set `{∞}`. -/
noncomputable def expSphere (z : OnePoint ℂ) : OnePoint ℂ :=
  z.elim ∞ fun c ↦ ((Complex.exp c : ℂ) : OnePoint ℂ)

@[simp] theorem expSphere_coe (c : ℂ) :
    expSphere (c : OnePoint ℂ) = ((Complex.exp c : ℂ) : OnePoint ℂ) := rfl

@[simp] theorem expSphere_infty : expSphere ∞ = ∞ := rfl

private lemma tendsto_coe_infty_of_tendsto_norm {α : Type*} {l : Filter α} {u : α → ℂ}
    (hu : Tendsto (fun a ↦ ‖u a‖) l atTop) : Tendsto (fun a ↦ (u a : OnePoint ℂ)) l (𝓝 ∞) := by
  refine OnePoint.tendsto_coe_infty.comp ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  exact tendsto_norm_atTop_iff_cobounded.mp hu

/-- The exponential map `Complex.expSphere` belongs to class $\mathbb{M}$ with singularity set
`{∞}`. -/
theorem isClassMeromorphic_expSphere : IsClassMeromorphic {∞} expSphere := by
  refine ⟨isClosed_singleton, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz hconst ↦ ?_⟩
  · induction z using OnePoint.rec with
    | infty => exact absurd rfl hz
    | coe c =>
      exact mdifferentiableWithinAt_coe_of_differentiable Complex.differentiable_exp expSphere_coe c
  · obtain rfl : z = ∞ := hz; ext w; rw [mem_sphereClusterSet_iff_clusterPt, clusterPt_iff_nonempty]
    refine iff_of_true (fun W hW U hU ↦ ?_) trivial
    obtain ⟨W₀, hW₀_sub, hW₀_open, hwW₀⟩ := mem_nhds_iff.mp hW; obtain ⟨V, hV_open, hinfV, hVU⟩ :=
      mem_nhdsWithin.mp (Filter.mem_map.mp hU); obtain ⟨y, hyW₀, c, hcV, rfl⟩ :=
      (isTranscendentalEntire_exp.dense_onePoint_image_nhds_infty
        (hV_open.mem_nhds hinfV)).inter_open_nonempty W₀ hW₀_open ⟨w, hwW₀⟩
    exact ⟨_, hW₀_sub hyW₀, hVU ⟨hcV, coe_ne_infty c⟩⟩
  · induction z using OnePoint.rec with
    | infty => exact absurd rfl hz
    | coe c =>
      have heq : Complex.exp =ᶠ[𝓝 c] fun _ ↦ Complex.exp c :=
        Filter.eventually_of_mem (OnePoint.continuous_coe.continuousAt.tendsto hconst)
          fun _ hu ↦ OnePoint.coe_injective hu
      exact Complex.exp_ne_zero c
        (((hasDerivAt_const c (Complex.exp c)).congr_of_eventuallyEq heq).unique
          (Complex.hasDerivAt_exp c)).symm

/-- `Complex.expSphere` has no critical values. -/
theorem criticalValues_expSphere : criticalValues {∞} expSphere = ∅ := by
  ext v; simp only [mem_criticalValues_iff, mem_empty_iff_false, iff_false]
  rintro ⟨z, ⟨hz, hmf⟩, -⟩
  induction z using OnePoint.rec with
  | infty => exact hz rfl
  | coe c =>
    rw [TauCeti.mfderiv_eq_zero_iff_deriv_chartAt_comp_comp_chartAt_symm_eq_zero
      (isClassMeromorphic_expSphere.mdifferentiableAt hz)] at hmf
    have hφ : (fun u ↦ chartAt ℂ (expSphere (c : OnePoint ℂ))
        (expSphere ((chartAt ℂ (c : OnePoint ℂ)).symm u))) = Complex.exp :=
      funext fun u ↦ by simp
    rw [hφ, chartAt_coe, affineChart_coe, (Complex.hasDerivAt_exp c).deriv] at hmf
    exact Complex.exp_ne_zero c hmf

private lemma not_mem_asymptoticValues_expSphere_coe {w : ℂ} (hw0 : w ≠ 0) :
    (w : OnePoint ℂ) ∉ asymptoticValues {∞} expSphere := by
  rintro ⟨γ, hγ⟩; rw [isAsymptoticPath_iff_tendsto_nhdsSet, nhdsSet_singleton] at hγ
  rcases hγ with ⟨hγ_cont, hγ_maps, hγ_esc, hγ_lim⟩
  let z : ℝ → ℂ := fun t ↦ affineChart (γ t)
  have hz_cont : ContinuousOn z (Ico 0 1) :=
    affineChart.continuousOn.comp hγ_cont fun t ht ↦ by rw [affineChart_source]; exact hγ_maps ht
  have hz_eq : ∀ t ∈ Ico 0 1, γ t = (z t : OnePoint ℂ) := fun t ht ↦ by
    obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.mp (hγ_maps ht); simp [z, ← hc]
  have hdiv_tend : Tendsto (fun t ↦ Complex.exp (z t) / w) (𝓝[<] 1) (𝓝 1) := by
    simpa [div_self hw0] using ((((affineChart.continuousAt (by
      rw [affineChart_source]; exact coe_ne_infty w)).tendsto.comp hγ_lim).congr'
      (Filter.eventually_of_mem (Ico_mem_nhdsLT zero_lt_one) fun t ht ↦ by
        simp [hz_eq t ht, expSphere_coe])).div_const w)
  obtain ⟨ε, hε, hε_spec⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hdiv_tend.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))))
  set t₀ : ℝ := max 0 (1 - ε / 2); have ht₀_nonneg : 0 ≤ t₀ := le_max_left _ _
  have ht₀_lt : t₀ < 1 := max_lt zero_lt_one (by linarith)
  have ht₀_ball : ∀ t ∈ Ico t₀ 1, Complex.exp (z t) / w ∈ Metric.ball (1 : ℂ) (1 / 2) := fun t ht ↦
    hε_spec (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
                linarith [(le_max_right _ _).trans ht.1]) ht.2
  let g : ℝ → ℂ := fun t ↦
    (z t - (Complex.log (Complex.exp (z t) / w) + Complex.log w)) / (2 * Real.pi * Complex.I)
  have hg_cont : ContinuousOn g (Ico t₀ 1) := by
    have hz' := hz_cont.mono (Ico_subset_Ico_left ht₀_nonneg)
    exact (hz'.sub (ContinuousOn.add (fun t ht ↦ ((Complex.continuous_exp.comp_continuousOn hz'
      t ht).div_const w).clog (Or.inl <| by
        have hre := (Complex.abs_re_le_norm (_ - 1)).trans_lt (mem_ball_iff_norm.mp (ht₀_ball t ht))
        rw [Complex.sub_re, Complex.one_re, abs_lt] at hre
        dsimp only [Function.comp_apply]; linarith)) continuousOn_const)).div_const _
  have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hg_int : ∀ t ∈ Ico t₀ 1, ∃ k : ℤ, g t = k := fun t ht ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (show Complex.exp (z t) =
      Complex.exp (Complex.log (Complex.exp (z t) / w) + Complex.log w) by
        rw [Complex.exp_add, Complex.exp_log (div_ne_zero (Complex.exp_ne_zero _) hw0),
          Complex.exp_log hw0, div_mul_cancel₀ _ hw0])
    exact ⟨k, by dsimp only [g]; rw [sub_eq_iff_eq_add'.mpr hk, mul_div_cancel_right₀ _ h2pi]⟩
  have hg_const : ∀ t ∈ Ico t₀ 1, g t = g t₀ := fun t ht ↦ by_contra fun hne ↦ by
    obtain ⟨k₀, hk₀⟩ := hg_int t₀ ⟨le_rfl, ht₀_lt⟩
    have hdiff : ∀ {a b : ℤ}, a ≠ b → 1 / 2 < ‖(a : ℂ) - b‖ := fun {a b} hne' ↦ by
      rw [← Int.cast_sub, Complex.norm_intCast]
      have h1 : (1 : ℝ) ≤ |((a - b : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne')
      linarith
    have hsub : g '' Ico t₀ 1 ⊆ Metric.ball (g t₀) (1 / 2) ∪
        (Metric.closedBall (g t₀) (1 / 2))ᶜ := by
      rintro _ ⟨s, hs, rfl⟩; obtain ⟨k, hk⟩ := hg_int s hs
      refine (eq_or_ne k k₀).imp
        (fun h ↦ by rw [hk, hk₀, h]; exact Metric.mem_ball_self (by norm_num))
        fun h ↦ by
          rw [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, hk, hk₀, not_le]; exact hdiff h
    obtain ⟨_, -, hy1, hy2⟩ := (isPreconnected_Ico.image g hg_cont) _ _ Metric.isOpen_ball
      Metric.isClosed_closedBall.isOpen_compl hsub ⟨g t₀, mem_image_of_mem g ⟨le_rfl, ht₀_lt⟩,
        Metric.mem_ball_self (by norm_num)⟩ ⟨g t, mem_image_of_mem g ht,
        (hsub (mem_image_of_mem g ht)).resolve_left fun hb ↦ hne <| by
        obtain ⟨k, hk⟩ := hg_int t ht; rw [hk, hk₀]; congr 1
        rw [Metric.mem_ball, dist_eq_norm, hk, hk₀] at hb
        exact by_contra fun hkk₀ ↦ (hdiff hkk₀).not_gt hb⟩
    exact hy2 (Metric.ball_subset_closedBall hy1)
  have hz_tend : Tendsto z (𝓝[<] 1)
      (𝓝 (g t₀ * (2 * Real.pi * Complex.I) + Complex.log 1 + Complex.log w)) :=
    (((tendsto_const_nhds.add ((_root_.continuousAt_clog (by simp)).tendsto.comp
      hdiv_tend)).add tendsto_const_nhds)).congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₀_lt)
      fun t ht ↦ by
        have h1 := congrArg (· * (2 * Real.pi * Complex.I)) (hg_const t ⟨ht.1.le, ht.2⟩)
        dsimp only [Function.comp_apply, g] at h1 ⊢; simp_rw [div_mul_cancel₀ _ h2pi] at h1 ⊢
        linear_combination -h1)
  exact coe_ne_infty _ (tendsto_nhds_unique ((OnePoint.continuous_coe.continuousAt.tendsto.comp
    hz_tend).congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₀_lt) fun t ht ↦
      (hz_eq t ⟨ht₀_nonneg.trans ht.1.le, ht.2⟩).symm)) hγ_esc)

/-- The asymptotic values of `Complex.expSphere` are `{0, ∞}`. -/
theorem asymptoticValues_expSphere :
    asymptoticValues {∞} expSphere = {((0 : ℂ) : OnePoint ℂ), ∞} := by
  have hinv_tend : Tendsto (fun t : ℝ ↦ (1 - t)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [sub_self, id_eq] using
          ((continuousAt_id (x := (1 : ℝ))).const_sub 1).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ ht ↦ sub_pos.mpr ht⟩)
  have hnorm : Tendsto (fun t : ℝ ↦ ‖(((1 - t)⁻¹ : ℝ) : ℂ)‖) (𝓝[<] 1) atTop := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, Function.comp_def] using
      tendsto_abs_atTop_atTop.comp hinv_tend
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (1 - t)⁻¹) (Ico 0 1) :=
    (continuous_const.sub continuous_id).continuousOn.inv₀ fun _ ht ↦ sub_ne_zero.mpr ht.2.ne'
  ext v; simp only [mem_asymptoticValues_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hγ ↦ by_contra fun hv_ne ↦ ?_, ?_⟩
  · push Not at hv_ne; obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hv_ne.2
    exact not_mem_asymptoticValues_expSphere_coe (fun h ↦ hv_ne.1 (congrArg _ h)) hγ
  · rintro (rfl | rfl)
    · refine ⟨fun t ↦ (((-(1 - t)⁻¹ : ℝ) : ℂ) : OnePoint ℂ),
        isAsymptoticPath_iff_tendsto_nhdsSet.mpr ⟨OnePoint.continuous_coe.comp_continuousOn
          (Complex.continuous_ofReal.comp_continuousOn hcont_inv.neg), fun _ _ ↦ coe_ne_infty _,
          (nhdsSet_singleton (x := (∞ : OnePoint ℂ))).symm ▸
            tendsto_coe_infty_of_tendsto_norm (by simpa using hnorm),
          (OnePoint.continuous_coe.continuousAt.tendsto.comp
            (Complex.continuous_ofReal.continuousAt.tendsto.comp
              (Real.tendsto_exp_neg_atTop_nhds_zero.comp hinv_tend))).congr
            fun t ↦ by simp [expSphere_coe, Complex.ofReal_exp]⟩⟩
    · refine ⟨fun t ↦ ((((1 - t)⁻¹ : ℝ) : ℂ) : OnePoint ℂ),
        isAsymptoticPath_iff_tendsto_nhdsSet.mpr ⟨OnePoint.continuous_coe.comp_continuousOn
          (Complex.continuous_ofReal.comp_continuousOn hcont_inv), fun _ _ ↦ coe_ne_infty _,
          (nhdsSet_singleton (x := (∞ : OnePoint ℂ))).symm ▸
            tendsto_coe_infty_of_tendsto_norm hnorm,
          tendsto_coe_infty_of_tendsto_norm (u := fun t : ℝ ↦ Complex.exp (((1 - t)⁻¹ : ℝ) : ℂ))
            (by simpa only [Complex.norm_exp, Complex.ofReal_re, Function.comp_def] using
              Real.tendsto_exp_atTop.comp hinv_tend)⟩⟩

/-- The singular values of `Complex.expSphere` are `{0, ∞}`. -/
theorem singularValues_expSphere :
    singularValues {∞} expSphere = {((0 : ℂ) : OnePoint ℂ), ∞} := by
  rw [isClassMeromorphic_expSphere.singularValues_eq_closure_criticalValues_union_asymptoticValues,
    criticalValues_expSphere, asymptoticValues_expSphere, empty_union]
  exact (isClosed_singleton.union isClosed_singleton).closure_eq

/-- No constant map on `OnePoint ℂ` belongs to class $\mathbb{M}$ with empty singularity set. -/
theorem not_isClassMeromorphic_const (c : OnePoint ℂ) :
    ¬ IsClassMeromorphic ∅ (fun _ ↦ c) := fun h ↦
  h.not_eventually_eq (by simp : ((0 : ℂ) : OnePoint ℂ) ∈ ∅ᶜ) (Eventually.of_forall fun _ ↦ rfl)

/-- The identity map on `OnePoint ℂ` does not belong to class $\mathbb{M}$ with singularity set
`{∞}`. -/
theorem not_isClassMeromorphic_id_singleton_infty : ¬ IsClassMeromorphic {∞} id := fun h ↦ by
  obtain ⟨u, -, hu_tend, hid_tend⟩ :=
    (h.sphereClusterSet_eq_univ (mem_singleton ∞)).symm ▸ mem_univ ((0 : ℂ) : OnePoint ℂ)
  exact (coe_ne_infty 0) (tendsto_nhds_unique hid_tend hu_tend)

end ConcreteWitnesses

end Complex
