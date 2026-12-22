module

public import PaperLib.Analysis.Complex.MeromorphicCluster
public import PaperLib.Analysis.Complex.WolffDenjoy
public import PaperLib.Dynamics.Complex.ClassK
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
import TauCeti.Topology.OmegaLimit

/-!
# Cluster Sets, Iterates, Asymptotic Paths, and Disk Conjugation for Class $\mathbb{K}$

Structural and dynamical properties of class $\mathbb{K}$ maps on the Riemann sphere `OnePoint ℂ`
(building on `ClassK`, `MeromorphicCluster`, and `WolffDenjoy`):

1. **Full Casorati–Weierstrass density, class $\mathbb{M}$ embedding, and iterates**:
   * `Dynamics.IsClassK.exists_isolated_mem_inter`, `Dynamics.IsClassK.dense_image`,
     `Dynamics.IsClassK.sphereClusterSet_eq_univ`, `Dynamics.IsClassK.isClassMeromorphic`,
     `Dynamics.isClassK_iff_isClassMeromorphic_and_countable`;
   * `Dynamics.IsClassK.dense_iterateDom`, `Dynamics.IsClassK.iterate`,
     `Dynamics.IsClassK.isClassMeromorphic_iterate`,
     `Dynamics.sphereFatouSet_subset_sphereFatouSet_iterate`.
2. **Asymptotic path landing and singular-value bridges**:
   * `Dynamics.IsClassK.isTotallyDisconnected_singularitySet`,
     `Dynamics.IsClassK.exists_tendsto_atTop_of_escape`,
     `Dynamics.IsClassK.exists_tendsto_of_isAsymptoticPath`,
     `Dynamics.IsClassK.mem_relevantAsymptoticValues_iff_exists_isAsymptoticPath`;
   * `Dynamics.relevantCriticalValues_subset_criticalValues`,
     `Dynamics.relevantAsymptoticValues_subset_asymptoticValues`,
     `Dynamics.IsClassK.relevantSingularValues_subset_singularValues`,
     `Dynamics.IsClassK.relevantPostsingularSet_subset_postsingularSet`.
3. **Riemann mapping, disk conjugation, and Denjoy–Wolff classification**:
   * `Dynamics.exists_riemannMap_onePoint`, `Dynamics.associatedDiskMap`,
     `Dynamics.mapsTo_associatedDiskMap`, `Dynamics.differentiableOn_associatedDiskMap`,
     `Dynamics.conj_associatedDiskMap`, `Dynamics.iterate_conj_associatedDiskMap`;
   * `Dynamics.IsAttractingBasin.associatedDiskMap_exists_fixedPt`,
     `Dynamics.IsParabolicBasin.associatedDiskMap_denjoyWolff`,
     `Dynamics.IsBakerDomain.associatedDiskMap_denjoyWolff`,
     `Dynamics.IsSiegelDisk.associatedDiskMap_isEllipticAut`.
4. **Disk singular values, conjugation invariance, compact containment, and witnesses**:
   * `Dynamics.diskCriticalValues`, `Dynamics.diskAsymptoticValues`,
     `Dynamics.diskSingularValues`, `Dynamics.diskPostsingularSet`;
   * `Dynamics.IsClassK.image_diskCriticalValues_associatedDiskMap`,
     `Dynamics.IsClassK.image_diskAsymptoticValues_associatedDiskMap`,
     `Dynamics.IsClassK.image_diskSingularValues_associatedDiskMap`,
     `Dynamics.IsClassK.image_diskPostsingularSet_associatedDiskMap`,
     `Dynamics.IsClassK.preimage_relevantSingularValues`,
     `Dynamics.IsClassK.preimage_relevantPostsingularSet`;
   * `Dynamics.IsClassK.exists_ball_superset_diskSingularValues_of_isCompact`,
     `Dynamics.IsAttractingBasin.diskPostsingularSet_subset_closedBall`,
     `Dynamics.diskPostsingularSet_subset_closure_horocycleRegion_of_denjoyWolff`,
     `Dynamics.exists_disjoint_ball_diskPostsingularSet_of_denjoyWolff`.

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric OnePoint Set Topology
open scoped Manifold OnePoint

/-! ### Section 1: Casorati–Weierstrass Density, Class $\mathbb{M}$, and Iterates -/

section MeromorphicAndIterates

private lemma exists_isolated_of_countable_baire {X : Type*} [TopologicalSpace X] [T1Space X]
    [BaireSpace X] [Countable X] [Nonempty X] : ∃ c : X, IsOpen ({c} : Set X) := by
  by_contra hno
  push Not at hno
  have hdense : ∀ x : X, Dense ({x}ᶜ : Set X) := fun x ↦ by
    rw [dense_iff_closure_eq, closure_compl, ← compl_empty]
    congr 1
    by_contra hne
    obtain ⟨y, hy⟩ := ne_empty_iff_nonempty.mp hne
    have hyx : y = x := interior_subset hy
    have hsub : ({x} : Set X) ⊆ interior ({x} : Set X) := singleton_subset_iff.mpr (hyx ▸ hy)
    exact hno x (interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset hsub))
  have hempty : (⋂ x : X, ({x}ᶜ : Set X)) = ∅ := by
    ext y; simp
  have hbaire : Dense (⋂ x : X, ({x}ᶜ : Set X)) :=
    dense_iInter_of_isOpen (fun x ↦ isClosed_singleton.isOpen_compl) hdense
  rw [hempty] at hbaire
  exact (ne_empty_iff_nonempty.mpr hbaire.nonempty) rfl

namespace IsClassK

variable {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}

/-- Every open neighborhood meeting the singularity set $E$ of a class-$\mathbb{K}$ map contains
an isolated point of $E$. -/
theorem exists_isolated_mem_inter (hf : IsClassK E f) {V : Set (OnePoint ℂ)} (hV : IsOpen V)
    (hne : (V ∩ E).Nonempty) :
    ∃ c ∈ V ∩ E, ∃ V₀ : Set (OnePoint ℂ), IsOpen V₀ ∧ V₀ ∩ E = {c} := by
  let S : Set ↥E := {x : ↥E | x.val ∈ V}
  have hS_open : IsOpen S := hV.preimage continuous_subtypeVal
  have : CompactSpace ↥E := isCompact_iff_compactSpace.mp hf.isClosed.isCompact
  have : LocallyCompactSpace ↥S := hS_open.locallyCompactSpace
  have : BaireSpace ↥S := BaireSpace.of_t2Space_locallyCompactSpace
  have : Countable ↥E := hf.countable.to_subtype
  have : Countable ↥S := Subtype.countable
  obtain ⟨z₀, hz₀V, hz₀E⟩ := hne
  have : Nonempty ↥S := ⟨⟨⟨z₀, hz₀E⟩, hz₀V⟩⟩
  obtain ⟨c, hc_open⟩ := exists_isolated_of_countable_baire (X := ↥S)
  rw [isOpen_induced_iff] at hc_open
  obtain ⟨U, hU_open, hU_eq⟩ := hc_open
  rw [isOpen_induced_iff] at hU_open
  obtain ⟨W, hW_open, hW_eq⟩ := hU_open
  refine ⟨c.val.val, ⟨c.property, c.val.property⟩, V ∩ W, hV.inter hW_open, ?_⟩
  ext x; simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hxV, hxW⟩, hxE⟩
    have hxU : (⟨x, hxE⟩ : ↥E) ∈ U := by rw [← hW_eq]; exact hxW
    have hxc : (⟨⟨x, hxE⟩, hxV⟩ : ↥S) ∈ ({c} : Set ↥S) := by rw [← hU_eq]; exact hxU
    exact congrArg (fun y : ↥S ↦ y.val.val) (mem_singleton_iff.mp hxc)
  · rintro rfl
    have hcU : c.val ∈ U := by
      have : c ∈ (Subtype.val : ↥S → ↥E) ⁻¹' U := hU_eq ▸ mem_singleton c
      exact this
    have hcW : c.val.val ∈ W := by rwa [← hW_eq] at hcU
    exact ⟨⟨c.property, hcW⟩, c.val.property⟩

/-- **Full Casorati–Weierstrass density for class $\mathbb{K}$**: for every singularity $z \in E$
and every open neighborhood $V \ni z$, the image $f(V \cap E^c)$ is dense in `OnePoint ℂ`. -/
theorem dense_image (hf : IsClassK E f) {z : OnePoint ℂ} (hz : z ∈ E)
    {V : Set (OnePoint ℂ)} (hV : IsOpen V) (hzV : z ∈ V) : Dense (f '' (V ∩ Eᶜ)) := by
  obtain ⟨c, ⟨hcV, hcE⟩, V₀, hV₀, hiso⟩ := hf.exists_isolated_mem_inter hV ⟨z, hzV, hz⟩
  exact hf.dense_image_of_isolated hcE hV₀ hiso hV hcV

/-- At every singularity $z \in E$ of a class-$\mathbb{K}$ map, the sphere cluster set
`Complex.sphereClusterSet f Eᶜ z` is the entire Riemann sphere `Set.univ`. -/
theorem sphereClusterSet_eq_univ (hf : IsClassK E f) {z : OnePoint ℂ} (hz : z ∈ E) :
    Complex.sphereClusterSet f Eᶜ z = Set.univ := by
  ext w; simp only [Complex.mem_sphereClusterSet_iff_clusterPt, clusterPt_iff_nonempty,
    mem_univ, iff_true]
  intro W hW U hU
  obtain ⟨W₀, hW₀_sub, hW₀_open, hwW₀⟩ := _root_.mem_nhds_iff.mp hW
  obtain ⟨V, hV_open, hzV, hVU⟩ := mem_nhdsWithin.mp (Filter.mem_map.mp hU)
  obtain ⟨y, hyW₀, x, hxVE, rfl⟩ :=
    (hf.dense_image hz hV_open hzV).inter_open_nonempty W₀ hW₀_open ⟨w, hwW₀⟩
  exact ⟨f x, hW₀_sub hyW₀, hVU hxVE⟩

/-- Every class-$\mathbb{K}$ map belongs to class $\mathbb{M}$ (`Complex.IsClassMeromorphic`). -/
theorem isClassMeromorphic (hf : IsClassK E f) : Complex.IsClassMeromorphic E f :=
  ⟨hf.isClosed, hf.mdifferentiableOn, fun _ hz ↦ hf.sphereClusterSet_eq_univ hz,
    fun z hz hconst ↦ hf.not_eventuallyConst hz
      (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨f z, hconst⟩)⟩

private lemma dense_image_of_dense (hf : IsClassK E f) {U : Set (OnePoint ℂ)}
    (hU_dense : Dense U) : Dense (f '' U) := by
  rw [dense_iff_inter_open]; intro W hW ⟨w, hwW⟩
  obtain ⟨z, hzE, hfzW⟩ := hf.isClassMeromorphic.preimage_nhds_nonempty (hW.mem_nhds hwW)
  have hpre_open : IsOpen (Eᶜ ∩ f ⁻¹' W) :=
    hf.continuousOn.isOpen_inter_preimage hf.isOpen_compl hW
  obtain ⟨x, ⟨_, hfxW⟩, hxU⟩ := hU_dense.inter_open_nonempty _ hpre_open ⟨z, hzE, hfzW⟩
  exact ⟨f x, hfxW, mem_image_of_mem f hxU⟩

private lemma dense_iterate_image_of_dense_open (hf : IsClassK E f) :
    ∀ (m : ℕ) {U : Set (OnePoint ℂ)}, IsOpen U → U ⊆ iterateDom E f m → Dense U →
      Dense (f^[m] '' U)
  | 0, _, _, _, hUd => by simpa using hUd
  | m + 1, U, hU, hU_sub, hUd => by
    have hU_Ec : U ⊆ Eᶜ := fun x hx ↦ by
      have := hU_sub hx; rw [iterateDom_succ] at this; exact this.1
    have hfU_open : IsOpen (f '' U) := hf.isOpen_image hU hU_Ec
    have hfU_sub : f '' U ⊆ iterateDom E f m := by
      rintro _ ⟨x, hxU, rfl⟩
      have := hU_sub hxU; rw [iterateDom_succ] at this; exact this.2
    have hfU_dense : Dense (f '' U) := hf.dense_image_of_dense hUd
    simpa [Function.iterate_succ, Set.image_comp] using
      hf.dense_iterate_image_of_dense_open m hfU_open hfU_sub hfU_dense

/-- Every iterate domain `iterateDom E f m` of a class-$\mathbb{K}$ map is dense in
`OnePoint ℂ`. -/
theorem dense_iterateDom (hf : IsClassK E f) (m : ℕ) : Dense (iterateDom E f m) := by
  induction m with
  | zero => rw [iterateDom_zero]; exact dense_univ
  | succ m ih =>
    rw [iterateDom_succ, dense_iff_inter_open]
    intro W hW hWne
    obtain ⟨x₀, hx₀W, hx₀E⟩ := hf.dense_compl.inter_open_nonempty W hW hWne
    have hopen : IsOpen (f '' (W ∩ Eᶜ)) :=
      hf.isOpen_image (hW.inter hf.isOpen_compl) inter_subset_right
    obtain ⟨_, ⟨x, ⟨hxW, hxE⟩, rfl⟩, hfxm⟩ :=
      ih.inter_open_nonempty _ hopen ⟨f x₀, ⟨x₀, ⟨hx₀W, hx₀E⟩, rfl⟩⟩
    exact ⟨x, hxW, hxE, hfxm⟩

/-- Every iterate $f^{[k]}$ ($k \in \mathbb{N}$) of a class-$\mathbb{K}$ map belongs to class
$\mathbb{K}$ with singularity set `(iterateDom E f k)ᶜ`. -/
theorem iterate (hf : IsClassK E f) (k : ℕ) :
    IsClassK (iterateDom E f k)ᶜ (f^[k]) := by
  have hcompl : ((iterateDom E f k)ᶜ)ᶜ = iterateDom E f k := compl_compl _
  refine isClassK_of_dense_image (hf.isOpen_iterateDom k).isClosed_compl
    (hf.countable_compl_iterateDom k) (hcompl.symm ▸ hf.mdifferentiableOn_iterate_iterateDom k)
    (fun z hz ↦ hf.not_eventuallyConst_iterateDom k (hcompl ▸ hz)) ?_
  intro z hz V hV hzV
  rw [hcompl]
  have hex : ∃ j < k, f^[j] z ∈ E := by
    by_contra hno; push Not at hno; exact hz hno
  classical
  let j : ℕ := Nat.find hex
  have hj_spec : j < k ∧ f^[j] z ∈ E := Nat.find_spec hex
  have hz_dom_j : z ∈ iterateDom E f j := fun i hi ↦ by
    by_contra hiE
    have hlt : j ≤ i := Nat.find_min' hex ⟨hi.trans hj_spec.1, not_not.mp hiE⟩
    omega
  let V' : Set (OnePoint ℂ) := V ∩ iterateDom E f j
  have hV'_open : IsOpen V' := hV.inter (hf.isOpen_iterateDom j)
  have hW₀_open : IsOpen (f^[j] '' V') := hf.isOpen_image_iterateDom hV'_open inter_subset_right
  have hW₀_mem : f^[j] z ∈ f^[j] '' V' := ⟨z, ⟨hzV, hz_dom_j⟩, rfl⟩
  let m : ℕ := k - (j + 1)
  have hkm : m + (j + 1) = k := by omega
  have hW₁_open : IsOpen (f '' ((f^[j] '' V') ∩ Eᶜ)) :=
    hf.isOpen_image (hW₀_open.inter hf.isOpen_compl) inter_subset_right
  have hW₁_dense : Dense (f '' ((f^[j] '' V') ∩ Eᶜ)) :=
    hf.dense_image hj_spec.2 hW₀_open hW₀_mem
  let U : Set (OnePoint ℂ) := f '' ((f^[j] '' V') ∩ Eᶜ) ∩ iterateDom E f m
  have hU_open : IsOpen U := hW₁_open.inter (hf.isOpen_iterateDom m)
  have hU_dense : Dense U := hW₁_dense.inter_of_isOpen_left (hf.dense_iterateDom m) hW₁_open
  have hsub : f^[m] '' U ⊆ f^[k] '' (V ∩ iterateDom E f k) := by
    rintro _ ⟨_, ⟨⟨_, ⟨⟨x, ⟨hxV, hxdom⟩, rfl⟩, hxjE⟩, rfl⟩, hfm⟩, rfl⟩
    refine ⟨x, ⟨hxV, fun i hi ↦ ?_⟩, ?_⟩
    · by_cases hij : i < j
      · exact hxdom i hij
      · by_cases heq : i = j
        · exact heq ▸ hxjE
        · have hlt : i - (j + 1) < m := by omega
          have hi_eq : i - (j + 1) + (j + 1) = i := by omega
          have hstep := hfm (i - (j + 1)) hlt
          rw [← Function.iterate_succ_apply' f j x, ← Function.iterate_add_apply, hi_eq] at hstep
          exact hstep
    · rw [← Function.iterate_succ_apply' f j x, ← Function.iterate_add_apply, hkm]
  exact (hf.dense_iterate_image_of_dense_open m hU_open inter_subset_right hU_dense).mono hsub

/-- Every iterate $f^{[k]}$ ($k \in \mathbb{N}$) of a class-$\mathbb{K}$ map belongs to class
$\mathbb{M}$ with singularity set `(iterateDom E f k)ᶜ`. -/
theorem isClassMeromorphic_iterate (hf : IsClassK E f) (k : ℕ) :
    Complex.IsClassMeromorphic (iterateDom E f k)ᶜ (f^[k]) :=
  (hf.iterate k).isClassMeromorphic

end IsClassK

/-- The spherical Fatou set of any map is contained in that of every iterate $f^{[k]}$. -/
theorem sphereFatouSet_subset_sphereFatouSet_iterate (E : Set (OnePoint ℂ))
    (f : OnePoint ℂ → OnePoint ℂ) (k : ℕ) :
    sphereFatouSet E f ⊆ sphereFatouSet (iterateDom E f k)ᶜ (f^[k]) := by
  intro z hz
  obtain ⟨U, hU_open, hN, hzU⟩ := mem_sphereFatouSet_iff.mp hz
  refine subset_sphereFatouSet_of_isNormalIterateOn hU_open ⟨?_, ?_, ?_⟩ hzU
  · intro x hx
    rw [compl_compl]
    exact fun j _ ↦ hN.mapsTo_iterate j hx
  · intro m x hx
    rw [compl_compl, ← Function.iterate_mul]
    intro j _
    rw [← Function.iterate_add_apply]
    exact hN.mapsTo_iterate (j + k * m) hx
  · intro x₀ hx₀ W hW
    filter_upwards [hN.equicontinuousOn x₀ hx₀ W hW] with x hx m
    simpa [Function.iterate_mul] using hx (k * m)

/-- Class $\mathbb{K}$ coincides with class $\mathbb{M}$ maps having a countable singularity set. -/
theorem isClassK_iff_isClassMeromorphic_and_countable {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} :
    IsClassK E f ↔ Complex.IsClassMeromorphic E f ∧ E.Countable := by
  refine ⟨fun hf ↦ ⟨hf.isClassMeromorphic, hf.countable⟩, fun ⟨hm, hcnt⟩ ↦ ?_⟩
  refine isClassK_of_dense_image hm.isClosed hcnt hm.mdifferentiableOn
    (fun _ hz ↦ hm.not_eventuallyConst hz) fun z hz V hV hzV ↦ ?_
  rw [dense_iff_inter_open]; intro W hW ⟨w, hwW⟩
  obtain ⟨u, huEc, huz, hfuw⟩ := (hm.sphereClusterSet_eq_univ hz).symm ▸ mem_univ w
  obtain ⟨n, hnu, hnfu⟩ := ((huz.eventually (hV.mem_nhds hzV)).and
    (hfuw.eventually (hW.mem_nhds hwW))).exists
  exact ⟨f (u n), hnfu, u n, ⟨hnu, huEc n⟩, rfl⟩

end MeromorphicAndIterates

/-! ### Section 2: Asymptotic Path Landing and Singular Value Bridges -/

section AsymptoticLanding

private noncomputable def reparamToUnit (s : ℝ) : ℝ := 1 - (s + 1)⁻¹

private noncomputable def reparamFromUnit (t : ℝ) : ℝ := (1 - t)⁻¹ - 1

private lemma mapsTo_reparamToUnit : MapsTo reparamToUnit (Ici (0 : ℝ)) (Ico 0 1) := fun s hs ↦ by
  have h1 : (1 : ℝ) ≤ s + 1 := by linarith [mem_Ici.mp hs]
  have hpos : 0 < s + 1 := by linarith
  refine ⟨?_, ?_⟩
  · have hle : (s + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    dsimp [reparamToUnit]; linarith
  · have hinv : 0 < (s + 1)⁻¹ := inv_pos.mpr hpos
    dsimp [reparamToUnit]; linarith

private lemma continuousOn_reparamToUnit : ContinuousOn reparamToUnit (Ici (0 : ℝ)) := by
  refine continuousOn_const.sub (ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) ?_)
  intro s hs; linarith [mem_Ici.mp hs]

private lemma tendsto_reparamToUnit : Tendsto reparamToUnit atTop (𝓝[<] (1 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto (fun s : ℝ ↦ (s + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun s : ℝ ↦ (1 : ℝ) - (s + 1)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h1
    change Tendsto (fun s : ℝ ↦ (1 : ℝ) - (s + 1)⁻¹) atTop (𝓝 1)
    simpa only [sub_zero] using h2
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact (mapsTo_reparamToUnit hs).2

private lemma mapsTo_reparamFromUnit : MapsTo reparamFromUnit (Ico (0 : ℝ) 1) (Ici 0) :=
  fun t ht ↦ by
    have hpos : 0 < 1 - t := sub_pos.mpr ht.2
    have hle : 1 - t ≤ 1 := by linarith [ht.1]
    have hge : 1 ≤ (1 - t)⁻¹ := one_le_inv₀ hpos |>.mpr hle
    exact mem_Ici.mpr (by dsimp [reparamFromUnit]; linarith)

private lemma continuousOn_reparamFromUnit : ContinuousOn reparamFromUnit (Ico (0 : ℝ) 1) := by
  refine (ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) ?_).sub continuousOn_const
  intro t ht; exact (sub_pos.mpr ht.2).ne'

private lemma tendsto_reparamFromUnit : Tendsto reparamFromUnit (𝓝[<] (1 : ℝ)) atTop := by
  have hsub : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ sub_pos.mpr ht⟩
    have h1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) - t) (𝓝[<] (1 : ℝ)) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa only [sub_self] using h1
  exact (tendsto_inv_nhdsGT_zero.comp hsub).atTop_add tendsto_const_nhds

private lemma reparamToUnit_reparamFromUnit {t : ℝ} (ht : t < 1) :
    reparamToUnit (reparamFromUnit t) = t := by
  have hne : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'
  simp [reparamToUnit, reparamFromUnit, inv_inv]

private lemma reparamFromUnit_reparamToUnit {s : ℝ} (hs : 0 ≤ s) :
    reparamFromUnit (reparamToUnit s) = s := by
  have hne : s + 1 ≠ 0 := by linarith
  simp [reparamToUnit, reparamFromUnit, inv_inv]

namespace IsClassK

variable {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}

/-- The singularity set $E$ of a class-$\mathbb{K}$ map is totally disconnected. -/
theorem isTotallyDisconnected_singularitySet (hf : IsClassK E f) : IsTotallyDisconnected E :=
  hf.countable.isTotallyDisconnected

/-- Any continuous half-line curve in `OnePoint ℂ` escaping every compact subset of $E^c$ lands at
a unique singularity $e \in E$. -/
theorem exists_tendsto_atTop_of_escape (hf : IsClassK E f) {γ : ℝ → OnePoint ℂ}
    (hγ_cont : ContinuousOn γ (Ici 0))
    (hesc : ∀ K ⊆ Eᶜ, IsCompact K → ∀ᶠ t in atTop, γ t ∉ K) :
    ∃ e ∈ E, Tendsto γ atTop (𝓝 e) := by
  refine TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected
    isCompact_univ hγ_cont (mapsTo_univ _ _) hf.isTotallyDisconnected_singularitySet ?_
  intro x hx
  by_contra hxE
  obtain ⟨K, hKcpt, hKnhds, hKsub⟩ := exists_compact_subset hf.isOpen_compl hxE
  have hfreq : ∃ᶠ t in atTop, γ t ∈ K :=
    mapClusterPt_iff_frequently.mp hx K (mem_interior_iff_mem_nhds.mp hKnhds)
  exact (hfreq.and_eventually (hesc K hKsub hKcpt)).exists.elim fun _ h ↦ h.2 h.1

/-- **Asymptotic paths land for class $\mathbb{K}$**: every asymptotic path
`Complex.IsAsymptoticPath E f γ v` converges as $t \to 1^-$ to a singularity $e \in E$. -/
theorem exists_tendsto_of_isAsymptoticPath (hf : IsClassK E f) {γ : ℝ → OnePoint ℂ}
    {v : OnePoint ℂ} (hγ : Complex.IsAsymptoticPath E f γ v) :
    ∃ e ∈ E, Tendsto γ (𝓝[<] 1) (𝓝 e) := by
  rcases hγ with ⟨hγ_cont, -, hγ_esc, -⟩
  have hcomp_cont : ContinuousOn (γ ∘ reparamToUnit) (Ici 0) :=
    hγ_cont.comp continuousOn_reparamToUnit mapsTo_reparamToUnit
  have hcomp_esc : ∀ K ⊆ Eᶜ, IsCompact K → ∀ᶠ s in atTop, (γ ∘ reparamToUnit) s ∉ K :=
    fun K hKE hKcpt ↦ tendsto_reparamToUnit.eventually (hγ_esc K hKE hKcpt)
  obtain ⟨e, heE, he_tend⟩ := hf.exists_tendsto_atTop_of_escape hcomp_cont hcomp_esc
  refine ⟨e, heE, (he_tend.comp tendsto_reparamFromUnit).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, reparamToUnit_reparamFromUnit ht]

/-- For a class-$\mathbb{K}$ map, a value $v$ belongs to `relevantAsymptoticValues E f U` if and
only if $v \in U$ and $v$ admits a `Complex.IsAsymptoticPath E f γ v` contained in $U$. -/
theorem mem_relevantAsymptoticValues_iff_exists_isAsymptoticPath (hf : IsClassK E f)
    {U : Set (OnePoint ℂ)} {v : OnePoint ℂ} :
    v ∈ relevantAsymptoticValues E f U ↔
      v ∈ U ∧ ∃ γ : ℝ → OnePoint ℂ, Complex.IsAsymptoticPath E f γ v ∧ MapsTo γ (Ico 0 1) U := by
  constructor
  · rintro ⟨hvU, γ, hγ_cont, hγ_mem, ⟨e, heE, hγ_e⟩, hγ_lim⟩
    refine ⟨hvU, γ ∘ reparamFromUnit, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact hγ_cont.comp continuousOn_reparamFromUnit mapsTo_reparamFromUnit
    · intro t ht; exact (hγ_mem _ (mapsTo_reparamFromUnit ht)).2
    · intro K hKE hKcpt
      have he_notK : e ∉ K := fun h ↦ (hKE h) heE
      exact (hγ_e.comp tendsto_reparamFromUnit).eventually
        (hKcpt.isClosed.isOpen_compl.mem_nhds he_notK)
    · simpa [Function.comp_def] using hγ_lim.comp tendsto_reparamFromUnit
    · intro t ht; exact (hγ_mem _ (mapsTo_reparamFromUnit ht)).1
  · rintro ⟨hvU, γ, hγ_path, hγ_U⟩
    obtain ⟨e, heE, hγ_e⟩ := hf.exists_tendsto_of_isAsymptoticPath hγ_path
    rcases hγ_path with ⟨hγ_cont, hγ_Ec, -, hγ_lim⟩
    refine ⟨hvU, γ ∘ reparamToUnit, hγ_cont.comp continuousOn_reparamToUnit mapsTo_reparamToUnit,
      fun s hs ↦ ⟨hγ_U (mapsTo_reparamToUnit hs), hγ_Ec (mapsTo_reparamToUnit hs)⟩,
      ⟨e, heE, hγ_e.comp tendsto_reparamToUnit⟩, ?_⟩
    simpa [Function.comp_def] using hγ_lim.comp tendsto_reparamToUnit

end IsClassK

/-- Every relevant critical value on $U$ is a critical value of $(E, f)$. -/
theorem relevantCriticalValues_subset_criticalValues (E : Set (OnePoint ℂ))
    (f : OnePoint ℂ → OnePoint ℂ) (U : Set (OnePoint ℂ)) :
    relevantCriticalValues E f U ⊆ Complex.criticalValues E f := by
  rintro v ⟨-, z, hz, hmf, rfl⟩
  exact ⟨z, ⟨hz.2, hmf⟩, rfl⟩

/-- Every relevant asymptotic value on $U$ is an asymptotic value of $(E, f)$. -/
theorem relevantAsymptoticValues_subset_asymptoticValues (E : Set (OnePoint ℂ))
    (f : OnePoint ℂ → OnePoint ℂ) (U : Set (OnePoint ℂ)) :
    relevantAsymptoticValues E f U ⊆ Complex.asymptoticValues E f := by
  rintro v ⟨-, γ, hγ_cont, hγ_mem, ⟨e, heE, hγ_e⟩, hγ_lim⟩
  refine ⟨γ ∘ reparamFromUnit,
    hγ_cont.comp continuousOn_reparamFromUnit mapsTo_reparamFromUnit,
    fun t ht ↦ (hγ_mem _ (mapsTo_reparamFromUnit ht)).2,
    fun K hKE hKcpt ↦ (hγ_e.comp tendsto_reparamFromUnit).eventually
      (hKcpt.isClosed.isOpen_compl.mem_nhds fun heK ↦ hKE heK heE),
    by simpa [Function.comp_def] using hγ_lim.comp tendsto_reparamFromUnit⟩

/-- For a class-$\mathbb{K}$ map, every relevant singular value on $U$ is a singular value of
$(E, f)$. -/
theorem IsClassK.relevantSingularValues_subset_singularValues {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) (U : Set (OnePoint ℂ)) :
    relevantSingularValues E f U ⊆ Complex.singularValues E f := by
  refine inter_subset_left.trans (closure_minimal ?_ (Complex.isClosed_singularValues E f))
  exact union_subset
    ((relevantCriticalValues_subset_criticalValues E f U).trans
      hf.isClassMeromorphic.criticalValues_subset_singularValues)
    ((relevantAsymptoticValues_subset_asymptoticValues E f U).trans
      hf.isClassMeromorphic.asymptoticValues_subset_singularValues)

/-- For a class-$\mathbb{K}$ map and a forward-invariant set $U \subseteq E^c$, the relevant
postsingular set $P(f, U)$ is contained in `Complex.postsingularSet E f`. -/
theorem IsClassK.relevantPostsingularSet_subset_postsingularSet {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) {U : Set (OnePoint ℂ)}
    (hUE : U ⊆ Eᶜ) (hmaps : MapsTo f U U) :
    relevantPostsingularSet E f U ⊆ Complex.postsingularSet E f := by
  refine inter_subset_left.trans (closure_minimal ?_ (Complex.isClosed_postsingularSet E f))
  rintro w hw
  simp only [mem_iUnion, mem_singleton_iff, exists_prop] at hw
  obtain ⟨v, hv, n, rfl⟩ := hw
  exact Complex.mem_postsingularSet_of_iterate
    (hf.relevantSingularValues_subset_singularValues U hv)
    fun k _ ↦ hUE (hmaps.iterate k hv.2)

end AsymptoticLanding

/-! ### Section 3: Riemann Mapping, Disk Conjugation, and Denjoy–Wolff Classification -/

section DiskConjugation

private lemma exists_riemannMap_onePoint_of_subset_range {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    (hUsc : IsSimplyConnected U) (hsub : U ⊆ Set.range (OnePoint.some : ℂ → OnePoint ℂ))
    (hUne : U ≠ Set.range (OnePoint.some : ℂ → OnePoint ℂ)) {z₀ : OnePoint ℂ} (hz₀ : z₀ ∈ U) :
    ∃ φ : ℂ → OnePoint ℂ, BijOn φ (Metric.ball 0 1) U ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1) ∧ φ 0 = z₀ := by
  let Ω : Set ℂ := OnePoint.some ⁻¹' U
  have hΩ_open : IsOpen Ω := hU.preimage OnePoint.continuous_coe
  have hU_src : U ⊆ OnePoint.affineChart.source := fun x hx ↦ by obtain ⟨c, rfl⟩ := hsub hx; simp
  have hmem_Ω : ∀ y : ↥U, OnePoint.affineChart y.val ∈ Ω := fun y ↦ by
    obtain ⟨c, hc⟩ := hsub y.property
    change OnePoint.some (OnePoint.affineChart y.val) ∈ U
    simpa [← hc] using y.property
  let e : ↥Ω ≃ₜ ↥U :=
    { toFun := fun x ↦ ⟨OnePoint.some x.val, x.property⟩
      invFun := fun y ↦ ⟨OnePoint.affineChart y.val, hmem_Ω y⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by obtain ⟨c, hc⟩ := hsub y.property; simp [← hc])
      continuous_toFun := (OnePoint.continuous_coe.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (OnePoint.affineChart.continuousOn.comp_continuous
        continuous_subtypeVal fun y ↦ hU_src y.property).subtype_mk _ }
  have : SimplyConnectedSpace ↥U := hUsc
  have hΩ_sc : IsSimplyConnected Ω := e.toHomotopyEquiv.simplyConnectedSpace
  have hΩ_ne : Ω ≠ Set.univ := fun huniv ↦ hUne (Subset.antisymm hsub fun _ ⟨c, hc⟩ ↦
    hc ▸ (huniv.symm ▸ mem_univ c : c ∈ Ω))
  obtain ⟨c₀, hc₀⟩ := hsub hz₀
  have hc₀_Ω : c₀ ∈ Ω := by simpa [Ω, hc₀] using hz₀
  obtain ⟨ψ, hψ⟩ := TauCeti.exists_isNormalizedRiemannMapOn hΩ_open hΩ_sc hΩ_ne hc₀_Ω
  let φc : ℂ → ℂ := Function.invFunOn ψ Ω
  have hφc_bij : BijOn φc (Metric.ball 0 1) Ω :=
    ⟨hψ.surjOn.mapsTo_invFunOn, hψ.surjOn.rightInvOn_invFunOn.injOn,
      fun c hc ↦ ⟨ψ c, hψ.mapsTo hc, hψ.injOn.leftInvOn_invFunOn hc⟩⟩
  have hφc_diff : DifferentiableOn ℂ φc (Metric.ball 0 1) := by
    rw [← hψ.image_eq]; exact DifferentiableOn.invFunOn hψ.differentiableOn hΩ_open hψ.injOn
  refine ⟨fun w ↦ OnePoint.some (φc w), ⟨fun w hw ↦ hφc_bij.mapsTo hw,
    fun w₁ hw₁ w₂ hw₂ h ↦ hφc_bij.injOn hw₁ hw₂ (OnePoint.coe_injective h),
    fun z hz ↦ ?_⟩, fun w hw ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := hsub hz
    obtain ⟨w, hw, hwc⟩ := hφc_bij.surjOn hz
    exact ⟨w, hw, congrArg OnePoint.some hwc⟩
  · exact (OnePoint.mdifferentiableAt_coe_comp_iff.mpr
      (mdifferentiableAt_iff_differentiableAt.mpr
        (hφc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)))).mdifferentiableWithinAt
  · change OnePoint.some (Function.invFunOn ψ Ω (0 : ℂ)) = z₀
    rw [← hψ.map_base, hψ.injOn.leftInvOn_invFunOn hc₀_Ω, hc₀]

/-- **Riemann mapping theorem on `OnePoint ℂ`**: every open simply connected subset $U$ of the
Riemann sphere omitting at least two distinct points admits a holomorphic bijection
$\varphi \colon \mathbb{D} \to U$ sending $0$ to any chosen basepoint $z_0 \in U$. -/
theorem exists_riemannMap_onePoint {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    (hUsc : IsSimplyConnected U) {a b z₀ : OnePoint ℂ} (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz₀ : z₀ ∈ U) :
    ∃ φ : ℂ → OnePoint ℂ, BijOn φ (Metric.ball 0 1) U ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1) ∧ φ 0 = z₀ := by
  classical
  have hz₀b : z₀ ≠ b := fun h ↦ hb (h ▸ hz₀)
  have hz₀a : z₀ ≠ a := fun h ↦ ha (h ▸ hz₀)
  obtain ⟨g₀, -, -, hga⟩ := OnePoint.exists_smul_zero_one_infty_eq hz₀b hz₀a hab.symm
  let g : GL (Fin 2) ℂ := g₀⁻¹
  have hg : g • a = (∞ : OnePoint ℂ) := by dsimp [g]; rw [← hga, inv_smul_smul]
  let h : Homeomorph (OnePoint ℂ) (OnePoint ℂ) := Homeomorph.smul g
  let U' : Set (OnePoint ℂ) := h '' U
  let e : ↥U ≃ₜ ↥U' :=
    { toFun := fun x ↦ ⟨h x.val, mem_image_of_mem h x.property⟩
      invFun := fun y ↦ ⟨h.symm y.val, by
        obtain ⟨x, hxU, hxy⟩ := y.property
        simpa [← hxy] using hxU⟩
      left_inv := fun x ↦ Subtype.ext (h.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (h.apply_symm_apply y.val)
      continuous_toFun := (h.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (h.symm.continuous.comp continuous_subtypeVal).subtype_mk
        fun y ↦ by obtain ⟨x, hxU, hxy⟩ := y.property; simpa [← hxy] using hxU }
  have : SimplyConnectedSpace ↥U := hUsc
  have hU'_sc : IsSimplyConnected U' := e.symm.toHomotopyEquiv.simplyConnectedSpace
  have hinf_notU' : (∞ : OnePoint ℂ) ∉ U' := fun ⟨x, hxU, hx⟩ ↦
    ha ((h.injective (hx.trans hg.symm)) ▸ hxU)
  have hU'_sub : U' ⊆ Set.range (OnePoint.some : ℂ → OnePoint ℂ) := fun y hy ↦ by
    induction y using OnePoint.rec with
    | infty => exact absurd hy hinf_notU'
    | coe c => exact ⟨c, rfl⟩
  obtain ⟨cb, hcb⟩ := OnePoint.ne_infty_iff_exists.mp
    (fun hbi : h b = ∞ ↦ hab (h.injective (hbi.trans hg.symm)).symm)
  have hU'_ne : U' ≠ Set.range (OnePoint.some : ℂ → OnePoint ℂ) := fun heq ↦ by
    obtain ⟨x, hxU, hxb⟩ := (heq.symm ▸ ⟨cb, hcb⟩ : h b ∈ U')
    exact hb ((h.injective hxb) ▸ hxU)
  obtain ⟨φ₀, hφ₀_bij, hφ₀_md, hφ₀_0⟩ :=
    exists_riemannMap_onePoint_of_subset_range (h.isOpenMap _ hU) hU'_sc hU'_sub hU'_ne
      (mem_image_of_mem h hz₀)
  have hginv_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : OnePoint ℂ ↦ g⁻¹ • x) :=
    (contMDiff_const_smul (I := 𝓘(ℂ)) (n := (1 : WithTop ℕ∞)) g⁻¹).mdifferentiable (by simp)
  refine ⟨fun w ↦ g⁻¹ • φ₀ w, ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun z hz ↦ ?_⟩,
    fun w hw ↦ ((hginv_md (φ₀ w)).comp w ((hφ₀_md w hw).mdifferentiableAt
      (Metric.isOpen_ball.mem_nhds hw))).mdifferentiableWithinAt,
    by dsimp only; rw [hφ₀_0]; exact inv_smul_smul g z₀⟩
  · obtain ⟨x, hxU, hxe⟩ := hφ₀_bij.mapsTo hw
    dsimp only; rw [← hxe]; change g⁻¹ • g • x ∈ U; rwa [inv_smul_smul]
  · exact hφ₀_bij.injOn hw₁ hw₂ (by simpa using congrArg (g • ·) heq)
  · obtain ⟨w, hw, hwe⟩ := hφ₀_bij.surjOn (mem_image_of_mem h hz)
    exact ⟨w, hw, by dsimp only; rw [hwe]; exact inv_smul_smul g z⟩

/-- An injective holomorphic map `φ : ℂ → OnePoint ℂ` on `Metric.ball (0 : ℂ) 1` is locally
nonconstant and hence sends every open subset of `Metric.ball 0 1` to an open set. -/
theorem isOpen_image_of_mdifferentiableOn_injOn_ball {φ : ℂ → OnePoint ℂ}
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1))
    (hφ_inj : InjOn φ (Metric.ball 0 1)) {S : Set ℂ} (hS : IsOpen S)
    (hS_sub : S ⊆ Metric.ball (0 : ℂ) 1) : IsOpen (φ '' S) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨w, hwS, rfl⟩
  have hmd_ev : ∀ᶠ u in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ u :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hS_sub hwS)) fun u hu ↦
      (hφ_md u hu).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hu)
  have hnc : ¬ EventuallyConst φ (𝓝 w) := by
    intro hconst
    obtain ⟨c, hc⟩ := hconst.eventuallyEq_const
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (hc.and (Metric.isOpen_ball.mem_nhds (hS_sub hwS)))
    let w' : ℂ := w + ((r / 2 : ℝ) : ℂ)
    have hw'_ball : w' ∈ Metric.ball w r := by
      rw [Metric.mem_ball, dist_eq_norm, show w' - w = ((r / 2 : ℝ) : ℂ) by simp [w'],
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have heq : φ w' = φ w :=
      (hball hw'_ball).1.trans (hball (Metric.mem_ball_self hr)).1.symm
    have hww' : w' = w := hφ_inj (hball hw'_ball).2 (hS_sub hwS) heq
    have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by simpa [w'] using congrArg (· - w) hww'
    have hr0 : r / 2 = 0 := by exact_mod_cast h0
    linarith
  exact (TauCeti.RiemannSurface.nhds_le_map_nhds_of_not_eventuallyConst hmd_ev hnc)
    (Filter.mem_map.mpr (Filter.mem_of_superset (hS.mem_nhds hwS) (subset_preimage_image φ S)))

/-- The inverse `Function.invFunOn φ (Metric.ball 0 1)` of a holomorphic bijection
`φ : ball 0 1 → U` into `OnePoint ℂ` is holomorphic on `U`. -/
theorem mdifferentiableOn_invFunOn_ball {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ}
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1)) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (Function.invFunOn φ (Metric.ball 0 1)) U := by
  classical
  let ψ : OnePoint ℂ → ℂ := Function.invFunOn φ (Metric.ball 0 1)
  have hleft : LeftInvOn ψ φ (Metric.ball 0 1) := hφ_bij.injOn.leftInvOn_invFunOn
  have hright : RightInvOn ψ φ U := hφ_bij.surjOn.rightInvOn_invFunOn
  have hψ_maps : MapsTo ψ U (Metric.ball 0 1) := hφ_bij.surjOn.mapsTo_invFunOn
  intro z hzU
  let w := ψ z
  have hwB : w ∈ Metric.ball (0 : ℂ) 1 := hψ_maps hzU
  have hφw : φ w = z := hright hzU
  let c := chartAt ℂ z
  have hcz : z ∈ c.source := mem_chart_source ℂ z
  let W₀ : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ φ ⁻¹' c.source
  have hW₀_open : IsOpen W₀ :=
    hφ_md.continuousOn.isOpen_inter_preimage Metric.isOpen_ball c.open_source
  have hwW₀ : w ∈ W₀ := ⟨hwB, by change φ w ∈ c.source; rwa [hφw]⟩
  let F : ℂ → ℂ := fun u ↦ c (φ u)
  have hF_diff : DifferentiableOn ℂ F W₀ := fun u hu ↦
    (mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ z) hu.2).comp u
        ((hφ_md u hu.1).mdifferentiableAt
          (Metric.isOpen_ball.mem_nhds hu.1)))).differentiableWithinAt
  have hF_inj : InjOn F W₀ := fun u₁ hu₁ u₂ hu₂ hEq ↦
    hφ_bij.injOn hu₁.1 hu₂.1 (c.injOn hu₁.2 hu₂.2 hEq)
  have hφW₀_open : IsOpen (φ '' W₀) :=
    isOpen_image_of_mdifferentiableOn_injOn_ball hφ_md hφ_bij.injOn hW₀_open inter_subset_left
  have hFW₀_open : IsOpen (F '' W₀) := by
    have heq : F '' W₀ = c '' (φ '' W₀) := by ext y; simp [F]
    rw [heq]
    refine c.isOpen_image_of_subset_source hφW₀_open ?_
    rintro _ ⟨u, hu, rfl⟩; exact hu.2
  have hinv_at : DifferentiableAt ℂ (Function.invFunOn F W₀) (c z) :=
    (DifferentiableOn.invFunOn hF_diff hW₀_open hF_inj).differentiableAt
      (hFW₀_open.mem_nhds ⟨w, hwW₀, by simp [F, hφw]⟩)
  refine (MDifferentiableAt.congr_of_eventuallyEq
    ((mdifferentiableAt_iff_differentiableAt.mpr hinv_at).comp z
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ z) hcz)) ?_).mdifferentiableWithinAt
  refine Filter.eventually_of_mem (hφW₀_open.mem_nhds ⟨w, hwW₀, hφw⟩) ?_
  rintro _ ⟨u, huW₀, rfl⟩
  change ψ (φ u) = Function.invFunOn F W₀ (c (φ u))
  rw [hleft huW₀.1, hF_inj.leftInvOn_invFunOn huW₀]

/-- Package a holomorphic bijection `φ : ball 0 1 → U` as a homeomorphism `↥(ball 0 1) ≃ₜ ↥U`. -/
noncomputable def homeomorphOfBijOnBall {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ}
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1)) :
    ↥(Metric.ball (0 : ℂ) 1) ≃ₜ ↥U := by
  classical
  exact
    { toFun := fun w ↦ ⟨φ w.val, hφ_bij.mapsTo w.property⟩
      invFun := fun z ↦ ⟨Function.invFunOn φ (Metric.ball 0 1) z.val,
        hφ_bij.surjOn.mapsTo_invFunOn z.property⟩
      left_inv := fun w ↦ Subtype.ext (hφ_bij.injOn.leftInvOn_invFunOn w.property)
      right_inv := fun z ↦ Subtype.ext (hφ_bij.surjOn.rightInvOn_invFunOn z.property)
      continuous_toFun :=
        (hφ_md.continuousOn.comp_continuous continuous_subtypeVal fun w ↦ w.property).subtype_mk _
      continuous_invFun := ((mdifferentiableOn_invFunOn_ball hφ_bij hφ_md).continuousOn
        |>.comp_continuous continuous_subtypeVal fun z ↦ z.property).subtype_mk _ }

/-- The **associated disk self-map** $g := \varphi^{-1} \circ f \circ \varphi$ conjugating $f|_U$
to a self-map of `Metric.ball (0 : ℂ) 1` via a bijection $\varphi \colon \mathbb{D} \to U$. -/
noncomputable def associatedDiskMap (φ : ℂ → OnePoint ℂ) (f : OnePoint ℂ → OnePoint ℂ) : ℂ → ℂ :=
  Function.invFunOn φ (Metric.ball 0 1) ∘ f ∘ φ

theorem associatedDiskMap_def (φ : ℂ → OnePoint ℂ) (f : OnePoint ℂ → OnePoint ℂ) :
    associatedDiskMap φ f = Function.invFunOn φ (Metric.ball 0 1) ∘ f ∘ φ := rfl

@[simp, grind =]
theorem associatedDiskMap_apply (φ : ℂ → OnePoint ℂ) (f : OnePoint ℂ → OnePoint ℂ) (w : ℂ) :
    associatedDiskMap φ f w = Function.invFunOn φ (Metric.ball 0 1) (f (φ w)) := rfl

/-- Forward invariance of `Metric.ball 0 1` under `associatedDiskMap φ f`. -/
theorem mapsTo_associatedDiskMap {U : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {φ : ℂ → OnePoint ℂ} (hmaps : MapsTo f U U) (hφ_bij : BijOn φ (Metric.ball 0 1) U) :
    MapsTo (associatedDiskMap φ f) (Metric.ball 0 1) (Metric.ball 0 1) := fun _ hw ↦
  hφ_bij.surjOn.mapsTo_invFunOn (hmaps (hφ_bij.mapsTo hw))

/-- Conjugacy identity `φ (associatedDiskMap φ f w) = f (φ w)` for `w ∈ Metric.ball 0 1`. -/
theorem conj_associatedDiskMap {U : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {φ : ℂ → OnePoint ℂ} (hmaps : MapsTo f U U) (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    φ (associatedDiskMap φ f w) = f (φ w) :=
  hφ_bij.surjOn.rightInvOn_invFunOn (hmaps (hφ_bij.mapsTo hw))

/-- Iterated conjugacy `φ ((associatedDiskMap φ f)^[n] w) = f^[n] (φ w)` for `w ∈ ball 0 1`. -/
theorem iterate_conj_associatedDiskMap {U : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {φ : ℂ → OnePoint ℂ} (hmaps : MapsTo f U U) (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (n : ℕ) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    φ ((associatedDiskMap φ f)^[n] w) = f^[n] (φ w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hwn := (mapsTo_associatedDiskMap hmaps hφ_bij).iterate n hw
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      conj_associatedDiskMap hmaps hφ_bij hwn, ih]

/-- Holomorphicity of `associatedDiskMap φ f` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_associatedDiskMap {U : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {φ : ℂ → OnePoint ℂ} (hU_open : IsOpen U) (hmaps : MapsTo f U U)
    (hf_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1)) :
    DifferentiableOn ℂ (associatedDiskMap φ f) (Metric.ball 0 1) := by
  have hψ_md := mdifferentiableOn_invFunOn_ball hφ_bij hφ_md
  intro w hw
  have hφwU : φ w ∈ U := hφ_bij.mapsTo hw
  have hfφwU : f (φ w) ∈ U := hmaps hφwU
  have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (associatedDiskMap φ f) w :=
    ((hψ_md _ hfφwU).mdifferentiableAt (hU_open.mem_nhds hfφwU)).comp w
      (((hf_md _ hφwU).mdifferentiableAt (hU_open.mem_nhds hφwU)).comp w
        ((hφ_md w hw).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hw)))
  exact (mdifferentiableAt_iff_differentiableAt.mp hcomp).differentiableWithinAt

private abbrev clmVal (L : ℂ →L[ℂ] ℂ) : ℂ := L (1 : ℂ)

private lemma clm_comp_one (A B : ℂ →L[ℂ] ℂ) : clmVal (A.comp B) = clmVal B * clmVal A := by
  change A (B 1) = B 1 * A 1
  simpa [smul_eq_mul] using A.map_smul (B 1) (1 : ℂ)

private lemma mfderiv_invFunOn_mul_self {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ}
    (hU_open : IsOpen U) (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    clmVal (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ w) *
      clmVal (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Function.invFunOn φ (Metric.ball 0 1)) (φ w)) = 1 := by
  let ψ := Function.invFunOn φ (Metric.ball 0 1)
  have hψ_md := mdifferentiableOn_invFunOn_ball hφ_bij hφ_md
  have hcomp := mfderiv_comp (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (I'' := 𝓘(ℂ)) w
    ((hψ_md (φ w) (hφ_bij.mapsTo hw)).mdifferentiableAt (hU_open.mem_nhds (hφ_bij.mapsTo hw)))
    ((hφ_md w hw).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hw))
  have hev : ψ ∘ φ =ᶠ[𝓝 w] id :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun u hu ↦
      hφ_bij.injOn.leftInvOn_invFunOn hu
  have hd1 : clmVal (mfderiv 𝓘(ℂ) 𝓘(ℂ) (ψ ∘ φ) w) = 1 := by
    dsimp only [clmVal]
    rw [show mfderiv 𝓘(ℂ) 𝓘(ℂ) (ψ ∘ φ) w = fderiv ℂ (ψ ∘ φ) w from mfderiv_eq_fderiv]
    change deriv (ψ ∘ φ) w = 1; rw [hev.deriv_eq, deriv_id']
  let A : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ (φ w)
  let B : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) φ w
  have hAB : A.comp B = mfderiv 𝓘(ℂ) 𝓘(ℂ) (ψ ∘ φ) w := hcomp.symm
  rw [show clmVal (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ w) * clmVal (mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ (φ w)) =
    clmVal (A.comp B) from (clm_comp_one A B).symm, hAB, hd1]

private lemma deriv_associatedDiskMap_eq_mul {U : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {φ : ℂ → OnePoint ℂ}
    (hU_open : IsOpen U) (hmaps : MapsTo f U U) (hf_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    deriv (associatedDiskMap φ f) w =
      clmVal (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ w) * clmVal (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (φ w)) *
        clmVal (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Function.invFunOn φ (Metric.ball 0 1)) (f (φ w))) := by
  let ψ := Function.invFunOn φ (Metric.ball 0 1)
  have hψ_md := mdifferentiableOn_invFunOn_ball hφ_bij hφ_md
  have hφwU : φ w ∈ U := hφ_bij.mapsTo hw
  have hfφwU : f (φ w) ∈ U := hmaps hφwU
  have hφ_at := (hφ_md w hw).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hw)
  have hf_at := (hf_md _ hφwU).mdifferentiableAt (hU_open.mem_nhds hφwU)
  have hψ_at := (hψ_md _ hfφwU).mdifferentiableAt (hU_open.mem_nhds hfφwU)
  let A : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ (f (φ w))
  let B : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f (φ w)
  let C : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) φ w
  have hchain : mfderiv 𝓘(ℂ) 𝓘(ℂ) (ψ ∘ (f ∘ φ)) w = A.comp (B.comp C) := by
    rw [mfderiv_comp w hψ_at (hf_at.comp w hφ_at), mfderiv_comp w hf_at hφ_at]; rfl
  have hd : deriv (associatedDiskMap φ f) w = clmVal (A.comp (B.comp C)) := by
    change deriv (ψ ∘ (f ∘ φ)) w = _
    have h1 : deriv (ψ ∘ (f ∘ φ)) w = clmVal (mfderiv 𝓘(ℂ) 𝓘(ℂ) (ψ ∘ (f ∘ φ)) w) := by
      dsimp only [clmVal]
      rw [show mfderiv 𝓘(ℂ) 𝓘(ℂ) (ψ ∘ (f ∘ φ)) w = fderiv ℂ (ψ ∘ (f ∘ φ)) w from mfderiv_eq_fderiv]
      rfl
    rw [h1, hchain]
  rw [hd, clm_comp_one, clm_comp_one]

private lemma deriv_associatedDiskMap_eq_zero_iff {U : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {φ : ℂ → OnePoint ℂ}
    (hU_open : IsOpen U) (hmaps : MapsTo f U U) (hf_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    deriv (associatedDiskMap φ f) w = 0 ↔ mfderiv 𝓘(ℂ) 𝓘(ℂ) f (φ w) = 0 := by
  have hφ_ne : clmVal (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ w) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (mfderiv_invFunOn_mul_self hU_open hφ_bij hφ_md hw)
  have hψ_ne :
      clmVal (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Function.invFunOn φ (Metric.ball 0 1)) (f (φ w))) ≠ 0 := by
    have h := mfderiv_invFunOn_mul_self hU_open hφ_bij hφ_md
      (mapsTo_associatedDiskMap hmaps hφ_bij hw)
    rw [conj_associatedDiskMap hmaps hφ_bij hw] at h
    exact right_ne_zero_of_mul_eq_one h
  have hclm : ∀ L : ℂ →L[ℂ] ℂ, L = 0 ↔ clmVal L = 0 := fun L ↦
    ⟨fun h ↦ by rw [h]; rfl, fun h ↦ ContinuousLinearMap.ext fun v ↦ by
      rw [← mul_one v, ← smul_eq_mul, L.map_smul, show L 1 = 0 from h, smul_zero, zero_apply]⟩
  let B : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f (φ w)
  have hB : mfderiv 𝓘(ℂ) 𝓘(ℂ) f (φ w) = 0 ↔ clmVal B = 0 := hclm B
  rw [deriv_associatedDiskMap_eq_mul hU_open hmaps hf_md hφ_bij hφ_md hw, hB]
  simp [B, hφ_ne, hψ_ne]

/-- At an interior fixed point $z_0 = \varphi(w_0)$ of $f|_U$, the derivative of
`associatedDiskMap φ f` at $w_0$ equals the multiplier `mfderiv 𝓘(ℂ) 𝓘(ℂ) f z₀ 1`. -/
theorem deriv_associatedDiskMap_of_fixedPt {U : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {φ : ℂ → OnePoint ℂ}
    (hU_open : IsOpen U) (hmaps : MapsTo f U U) (hf_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1))
    {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1) (hfix : f (φ w₀) = φ w₀) :
    deriv (associatedDiskMap φ f) w₀ = mfderiv 𝓘(ℂ) 𝓘(ℂ) f (φ w₀) (1 : ℂ) := by
  rw [deriv_associatedDiskMap_eq_mul hU_open hmaps hf_md hφ_bij hφ_md hw₀, hfix]
  have hinv := mfderiv_invFunOn_mul_self hU_open hφ_bij hφ_md hw₀
  change clmVal (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ w₀) * clmVal (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (φ w₀)) *
    clmVal (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Function.invFunOn φ (Metric.ball 0 1)) (φ w₀)) =
    clmVal (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (φ w₀))
  linear_combination clmVal (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (φ w₀)) * hinv

/-! #### Denjoy–Wolff Classification of Associated Disk Self-Maps -/

/-- For an attracting basin $U$ of a class-$\mathbb{K}$ map conjugated to `Metric.ball 0 1` by
$\varphi$, `associatedDiskMap φ f` has a unique attracting interior fixed point in `ball 0 1` and
is not an elliptic automorphism. -/
theorem IsAttractingBasin.associatedDiskMap_exists_fixedPt {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hA : IsAttractingBasin E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1)) :
    let g := associatedDiskMap φ f
    ∃ w₀ ∈ Metric.ball (0 : ℂ) 1, g w₀ = w₀ ∧ ‖deriv g w₀‖ < 1 ∧
      ¬ Complex.IsEllipticAut g ∧
      TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ w₀) atTop (Metric.ball 0 1) := by
  intro g
  have hg_maps : MapsTo g (Metric.ball 0 1) (Metric.ball 0 1) :=
    mapsTo_associatedDiskMap hA.1.2 hφ_bij
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    differentiableOn_associatedDiskMap hA.1.1.isOpen hA.1.2
      (hf.mdifferentiableOn.mono hA.1.1.subset_compl) hφ_bij hφ_md
  obtain ⟨z₀, hz₀U, hf_fix, hnorm_lt, hlim⟩ := hA.2
  obtain ⟨w₀, hw₀B, hφw₀⟩ := hφ_bij.surjOn hz₀U
  have hg_fix : g w₀ = w₀ := by
    dsimp only [g, associatedDiskMap_apply]
    rw [hφw₀, hf_fix, ← hφw₀, hφ_bij.injOn.leftInvOn_invFunOn hw₀B]
  have hg_deriv : ‖deriv g w₀‖ < 1 := by
    rw [deriv_associatedDiskMap_of_fixedPt hA.1.1.isOpen hA.1.2
      (hf.mdifferentiableOn.mono hA.1.1.subset_compl) hφ_bij hφ_md hw₀B (hφw₀.symm ▸ hf_fix),
      hφw₀]
    exact hnorm_lt
  have hnot_ell : ¬ Complex.IsEllipticAut g := fun hell ↦ by
    obtain ⟨w₁, hw₁B, hgw₁, hnorm1⟩ :=
      (Complex.isEllipticAut_iff_exists_fixedPt_norm_deriv_eq_one hg_diff hg_maps).mp hell
    have hf_fix₁ : f (φ w₁) = φ w₁ := by
      rw [← conj_associatedDiskMap hA.1.2 hφ_bij hw₁B]; exact congrArg φ hgw₁
    have hconst : Tendsto (fun n ↦ f^[n] (φ w₁)) atTop (𝓝 (φ w₁)) :=
      tendsto_const_nhds.congr fun n ↦ (Function.IsFixedPt.iterate hf_fix₁ n).symm
    have heq_φ : φ w₁ = φ w₀ :=
      (tendsto_nhds_unique hconst (hlim (φ w₁) (hφ_bij.mapsTo hw₁B))).trans hφw₀.symm
    have hw_eq : w₁ = w₀ := hφ_bij.injOn hw₁B hw₀B heq_φ
    linarith [hw_eq ▸ hnorm1]
  rcases Complex.exists_fixedPt_or_denjoy_wolff_sphere hg_diff hg_maps hnot_ell with
    ⟨w₁, hw₁B, -, -, hconv⟩ | ⟨hnofix, -⟩
  · have hw_eq : w₁ = w₀ :=
      tendsto_nhds_unique (hconv.tendsto_at hw₀B)
        (tendsto_const_nhds.congr fun n ↦ (Function.IsFixedPt.iterate hg_fix n).symm)
    subst hw_eq
    exact ⟨w₁, hw₁B, hg_fix, hg_deriv, hnot_ell, hconv⟩
  · exact absurd hg_fix (hnofix w₀ hw₀B)

private lemma associatedDiskMap_denjoyWolff_of_boundary_limit {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hU : IsInvariantFatouComponent E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1))
    {z₀ : OnePoint ℂ} (hz₀_fr : z₀ ∈ frontier U)
    (hlim : ∀ z ∈ U, Tendsto (fun n ↦ f^[n] z) atTop (𝓝 z₀)) :
    (∀ w ∈ Metric.ball (0 : ℂ) 1, associatedDiskMap φ f w ≠ w) ∧
      ¬ Complex.IsEllipticAut (associatedDiskMap φ f) ∧
      ∃! p ∈ Metric.sphere (0 : ℂ) 1,
        TendstoLocallyUniformlyOn (fun n z ↦ (associatedDiskMap φ f)^[n] z) (fun _ ↦ p)
          atTop (Metric.ball 0 1) ∧ Complex.HasNontangentialLimit (associatedDiskMap φ f) p p ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
          Complex.HasAngularDerivAt (associatedDiskMap φ f) p p (δ : ℂ) := by
  let g := associatedDiskMap φ f
  have hg_maps : MapsTo g (Metric.ball 0 1) (Metric.ball 0 1) :=
    mapsTo_associatedDiskMap hU.2 hφ_bij
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    differentiableOn_associatedDiskMap hU.1.isOpen hU.2
      (hf.mdifferentiableOn.mono hU.1.subset_compl) hφ_bij hφ_md
  have hnofix : ∀ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ w := fun w hwB hgw ↦ by
    have hfix : f (φ w) = φ w := by
      rw [← conj_associatedDiskMap hU.2 hφ_bij hwB]; exact congrArg φ hgw
    have hconst : Tendsto (fun n ↦ f^[n] (φ w)) atTop (𝓝 (φ w)) :=
      tendsto_const_nhds.congr fun n ↦ (Function.IsFixedPt.iterate hfix n).symm
    have heq : φ w = z₀ := tendsto_nhds_unique hconst (hlim (φ w) (hφ_bij.mapsTo hwB))
    exact hz₀_fr.2 (hU.1.isOpen.interior_eq.symm ▸ (heq ▸ hφ_bij.mapsTo hwB))
  have hnot_ell : ¬ Complex.IsEllipticAut g := fun hell ↦ by
    obtain ⟨_, _, w₀, hw₀B, hgw₀⟩ := Complex.isEllipticAut_iff.mp hell
    exact hnofix w₀ hw₀B hgw₀
  rcases Complex.exists_fixedPt_or_denjoy_wolff_sphere hg_diff hg_maps hnot_ell with
    ⟨w₀, hw₀B, hgw₀, -, -⟩ | ⟨-, hdw⟩
  · exact absurd hgw₀ (hnofix w₀ hw₀B)
  · exact ⟨hnofix, hnot_ell, hdw⟩

/-- For a parabolic basin $U$ of a class-$\mathbb{K}$ map conjugated to `Metric.ball 0 1` by
$\varphi$, `associatedDiskMap φ f` has no interior fixed point and admits a unique Denjoy–Wolff
point on `Metric.sphere 0 1`. -/
theorem IsParabolicBasin.associatedDiskMap_denjoyWolff {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hP : IsParabolicBasin E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1)) :
    let g := associatedDiskMap φ f
    (∀ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ w) ∧ ¬ Complex.IsEllipticAut g ∧
      ∃! p ∈ Metric.sphere (0 : ℂ) 1,
        TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ p) atTop (Metric.ball 0 1) ∧
        Complex.HasNontangentialLimit g p p ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Complex.HasAngularDerivAt g p p (δ : ℂ) :=
  let ⟨_, hz₀, _, hlim⟩ := hP.2
  associatedDiskMap_denjoyWolff_of_boundary_limit hf hP.1 hφ_bij hφ_md hz₀.1 hlim

/-- For a Baker domain $U$ of a class-$\mathbb{K}$ map conjugated to `Metric.ball 0 1` by
$\varphi$, `associatedDiskMap φ f` has no interior fixed point and admits a unique Denjoy–Wolff
point on `Metric.sphere 0 1`. -/
theorem IsBakerDomain.associatedDiskMap_denjoyWolff {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hB : IsBakerDomain E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1)) :
    let g := associatedDiskMap φ f
    (∀ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ w) ∧ ¬ Complex.IsEllipticAut g ∧
      ∃! p ∈ Metric.sphere (0 : ℂ) 1,
        TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ p) atTop (Metric.ball 0 1) ∧
        Complex.HasNontangentialLimit g p p ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Complex.HasAngularDerivAt g p p (δ : ℂ) :=
  let ⟨_, hz₀, hlim⟩ := hB.2
  associatedDiskMap_denjoyWolff_of_boundary_limit hf hB.1 hφ_bij hφ_md hz₀.1 hlim

/-- For a Siegel disk $U$ of a class-$\mathbb{K}$ map conjugated to `Metric.ball 0 1` by $\varphi$,
`associatedDiskMap φ f` is an elliptic automorphism (`Complex.IsEllipticAut`). -/
theorem IsSiegelDisk.associatedDiskMap_isEllipticAut {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hS : IsSiegelDisk E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1)) :
    Complex.IsEllipticAut (associatedDiskMap φ f) := by
  let g := associatedDiskMap φ f
  have hg_maps : MapsTo g (Metric.ball 0 1) (Metric.ball 0 1) :=
    mapsTo_associatedDiskMap hS.1.2 hφ_bij
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    differentiableOn_associatedDiskMap hS.1.1.isOpen hS.1.2
      (hf.mdifferentiableOn.mono hS.1.1.subset_compl) hφ_bij hφ_md
  obtain ⟨φ₀, θ, -, hφ₀_bij, hφ₀_md, hconj⟩ := hS.2
  let ψ := Function.invFunOn φ (Metric.ball 0 1)
  let ψ₀ := Function.invFunOn φ₀ (Metric.ball 0 1)
  let h : ℂ → ℂ := ψ ∘ φ₀
  let hinv : ℂ → ℂ := ψ₀ ∘ φ
  have hψ_md := mdifferentiableOn_invFunOn_ball hφ_bij hφ_md
  have hψ₀_md := mdifferentiableOn_invFunOn_ball hφ₀_bij hφ₀_md
  have hh_maps : MapsTo h (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦
    hφ_bij.surjOn.mapsTo_invFunOn (hφ₀_bij.mapsTo hw)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := fun w hw ↦
    (mdifferentiableAt_iff_differentiableAt.mp
      (((hψ_md _ (hφ₀_bij.mapsTo hw)).mdifferentiableAt
        (hS.1.1.isOpen.mem_nhds (hφ₀_bij.mapsTo hw))).comp w
        ((hφ₀_md w hw).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hw)))).differentiableWithinAt
  have hhinv_diff : DifferentiableOn ℂ hinv (Metric.ball 0 1) := fun w hw ↦
    (mdifferentiableAt_iff_differentiableAt.mp
      (((hψ₀_md _ (hφ_bij.mapsTo hw)).mdifferentiableAt
        (hS.1.1.isOpen.mem_nhds (hφ_bij.mapsTo hw))).comp w
        ((hφ_md w hw).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hw)))).differentiableWithinAt
  have h0B : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hh0B : h 0 ∈ Metric.ball (0 : ℂ) 1 := hh_maps h0B
  have hleft_h : hinv ∘ h =ᶠ[𝓝 (0 : ℂ)] id :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h0B) fun w hw ↦ by
      change Function.invFunOn φ₀ (Metric.ball 0 1) (φ (ψ (φ₀ w))) = w
      rw [hφ_bij.surjOn.rightInvOn_invFunOn (hφ₀_bij.mapsTo hw),
        hφ₀_bij.injOn.leftInvOn_invFunOn hw]
  have hh_deriv_ne : deriv h 0 ≠ 0 := by
    have hcomp := deriv_comp (0 : ℂ)
      (hhinv_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hh0B))
      (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds h0B))
    rw [hleft_h.deriv_eq, deriv_id'] at hcomp
    exact right_ne_zero_of_mul_eq_one hcomp.symm
  let lam : ℂ := Complex.exp (2 * Real.pi * θ * Complex.I)
  have hlam : ‖lam‖ = 1 := by
    simpa [lam, mul_assoc] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ)
  have hgh : g ∘ h =ᶠ[𝓝 (0 : ℂ)] fun w ↦ h (lam * w) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h0B) fun w hw ↦ by
      change ψ (f (φ (ψ (φ₀ w)))) = ψ (φ₀ (lam * w))
      rw [hφ_bij.surjOn.rightInvOn_invFunOn (hφ₀_bij.mapsTo hw), hconj w hw]
  have hg_fix : g (h 0) = h 0 := by simpa using hgh.self_of_nhds
  have hd_eq : deriv g (h 0) * deriv h 0 = deriv h 0 * lam := by
    have hL := deriv_comp (0 : ℂ)
      (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hh0B))
      (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds h0B))
    have hR : deriv (fun w ↦ h (lam * w)) 0 = deriv h 0 * lam := by
      have hmul : HasDerivAt (fun w : ℂ ↦ lam * w) lam 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul lam
      have hhd : HasDerivAt h (deriv h 0) (lam * (0 : ℂ)) := by
        simpa using (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds h0B)).hasDerivAt
      exact (hhd.comp (0 : ℂ) hmul).deriv
    rw [hgh.deriv_eq, hR] at hL; exact hL.symm
  have hdg : deriv g (h 0) = lam :=
    mul_right_cancel₀ hh_deriv_ne (hd_eq.trans (mul_comm _ _))
  exact (Complex.isEllipticAut_iff_exists_fixedPt_norm_deriv_eq_one hg_diff hg_maps).mpr
    ⟨h 0, hh0B, hg_fix, by rw [hdg, hlam]⟩

end DiskConjugation

/-! ### Section 4: Disk Singular Values, Conjugation Invariance, and Compact Containment -/

section DiskSingularValues

/-- **Disk critical values** $CV(g, \mathbb{D})$ of a planar map $g \colon \mathbb{C} \to
\mathbb{C}$ on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
noncomputable def diskCriticalValues (g : ℂ → ℂ) : Set ℂ :=
  {v | v ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ w ∈ Metric.ball (0 : ℂ) 1, deriv g w = 0 ∧ g w = v}

/-- **Disk asymptotic values** $AV(g, \mathbb{D})$ of $g \colon \mathbb{C} \to \mathbb{C}$ on
`Metric.ball (0 : ℂ) 1`, via continuous paths $\gamma \colon [0, \infty) \to \mathbb{D}$ escaping
to $\partial \mathbb{D}$ ($\lVert \gamma(t) \rVert \to 1$). -/
def diskAsymptoticValues (g : ℂ → ℂ) : Set ℂ :=
  {v | v ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ γ : ℝ → ℂ, ContinuousOn γ (Ici 0) ∧
    (∀ t ≥ 0, γ t ∈ Metric.ball (0 : ℂ) 1) ∧
    Tendsto (fun t ↦ ‖γ t‖) atTop (𝓝 1) ∧ Tendsto (g ∘ γ) atTop (𝓝 v)}

/-- **Disk singular values** $SV(g, \mathbb{D}) := \overline{CV(g, \mathbb{D}) \cup
AV(g, \mathbb{D})} \cap \mathbb{D}$. -/
noncomputable def diskSingularValues (g : ℂ → ℂ) : Set ℂ :=
  closure (diskCriticalValues g ∪ diskAsymptoticValues g) ∩ Metric.ball (0 : ℂ) 1

/-- **Disk postsingular set** $P(g, \mathbb{D}) := \overline{\bigcup_{v \in SV(g, \mathbb{D})}
\bigcup_{n \in \mathbb{N}} \{g^{[n]}(v)\}} \cap \mathbb{D}$. -/
noncomputable def diskPostsingularSet (g : ℂ → ℂ) : Set ℂ :=
  closure (⋃ v ∈ diskSingularValues g, ⋃ n : ℕ, {g^[n] v}) ∩ Metric.ball (0 : ℂ) 1

theorem diskCriticalValues_def (g : ℂ → ℂ) :
    diskCriticalValues g =
      {v | v ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ w ∈ Metric.ball (0 : ℂ) 1, deriv g w = 0 ∧ g w = v} := rfl

theorem diskAsymptoticValues_def (g : ℂ → ℂ) :
    diskAsymptoticValues g =
      {v | v ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ γ : ℝ → ℂ, ContinuousOn γ (Ici 0) ∧
        (∀ t ≥ 0, γ t ∈ Metric.ball (0 : ℂ) 1) ∧
        Tendsto (fun t ↦ ‖γ t‖) atTop (𝓝 1) ∧ Tendsto (g ∘ γ) atTop (𝓝 v)} := rfl

theorem diskSingularValues_def (g : ℂ → ℂ) :
    diskSingularValues g =
      closure (diskCriticalValues g ∪ diskAsymptoticValues g) ∩ Metric.ball (0 : ℂ) 1 := rfl

theorem diskPostsingularSet_def (g : ℂ → ℂ) :
    diskPostsingularSet g =
      closure (⋃ v ∈ diskSingularValues g, ⋃ n : ℕ, {g^[n] v}) ∩ Metric.ball (0 : ℂ) 1 := rfl

@[simp, grind =]
theorem mem_diskCriticalValues_iff {g : ℂ → ℂ} {v : ℂ} :
    v ∈ diskCriticalValues g ↔
      v ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ w ∈ Metric.ball (0 : ℂ) 1, deriv g w = 0 ∧ g w = v := Iff.rfl

@[simp, grind =]
theorem mem_diskAsymptoticValues_iff {g : ℂ → ℂ} {v : ℂ} :
    v ∈ diskAsymptoticValues g ↔
      v ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ γ : ℝ → ℂ, ContinuousOn γ (Ici 0) ∧
        (∀ t ≥ 0, γ t ∈ Metric.ball (0 : ℂ) 1) ∧
        Tendsto (fun t ↦ ‖γ t‖) atTop (𝓝 1) ∧ Tendsto (g ∘ γ) atTop (𝓝 v) := Iff.rfl

@[simp, grind =]
theorem mem_diskSingularValues_iff {g : ℂ → ℂ} {v : ℂ} :
    v ∈ diskSingularValues g ↔
      v ∈ closure (diskCriticalValues g ∪ diskAsymptoticValues g) ∧ v ∈ Metric.ball (0 : ℂ) 1 :=
  Iff.rfl

@[simp, grind =]
theorem mem_diskPostsingularSet_iff {g : ℂ → ℂ} {v : ℂ} :
    v ∈ diskPostsingularSet g ↔
      v ∈ closure (⋃ w ∈ diskSingularValues g, ⋃ n : ℕ, {g^[n] w}) ∧ v ∈ Metric.ball (0 : ℂ) 1 :=
  Iff.rfl

theorem diskCriticalValues_subset_ball (g : ℂ → ℂ) :
    diskCriticalValues g ⊆ Metric.ball (0 : ℂ) 1 := fun _ hv ↦ hv.1

theorem diskAsymptoticValues_subset_ball (g : ℂ → ℂ) :
    diskAsymptoticValues g ⊆ Metric.ball (0 : ℂ) 1 := fun _ hv ↦ hv.1

theorem diskSingularValues_subset_ball (g : ℂ → ℂ) :
    diskSingularValues g ⊆ Metric.ball (0 : ℂ) 1 := inter_subset_right

theorem diskPostsingularSet_subset_ball (g : ℂ → ℂ) :
    diskPostsingularSet g ⊆ Metric.ball (0 : ℂ) 1 := inter_subset_right

theorem diskSingularValues_subset_diskPostsingularSet (g : ℂ → ℂ) :
    diskSingularValues g ⊆ diskPostsingularSet g := fun _ hv ↦
  ⟨subset_closure (mem_biUnion hv (mem_iUnion.mpr ⟨0, rfl⟩)), hv.2⟩

private lemma image_closure_inter_ball_eq {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ}
    (hU_open : IsOpen U) (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1))
    {S : Set ℂ} (hS : S ⊆ Metric.ball (0 : ℂ) 1) :
    φ '' (closure S ∩ Metric.ball (0 : ℂ) 1) = closure (φ '' S) ∩ U := by
  let ψ := Function.invFunOn φ (Metric.ball 0 1)
  have hψ_cont : ContinuousOn ψ U := (mdifferentiableOn_invFunOn_ball hφ_bij hφ_md).continuousOn
  ext z; constructor
  · rintro ⟨w, ⟨hw_cl, hwB⟩, rfl⟩
    refine ⟨_root_.mem_closure_iff.mpr fun W hW hφwW ↦ ?_, hφ_bij.mapsTo hwB⟩
    obtain ⟨u, ⟨-, hφuW⟩, huS⟩ := _root_.mem_closure_iff.mp hw_cl _
      (hφ_md.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hW) ⟨hwB, hφwW⟩
    exact ⟨φ u, hφuW, mem_image_of_mem φ huS⟩
  · rintro ⟨hz_cl, hzU⟩
    refine ⟨ψ z, ⟨_root_.mem_closure_iff.mpr fun W hW hψzW ↦ ?_,
      hφ_bij.surjOn.mapsTo_invFunOn hzU⟩, hφ_bij.surjOn.rightInvOn_invFunOn hzU⟩
    obtain ⟨y, ⟨-, hψyW⟩, u, huS, rfl⟩ := _root_.mem_closure_iff.mp hz_cl _
      (hψ_cont.isOpen_inter_preimage hU_open hW) ⟨hzU, hψzW⟩
    change Function.invFunOn φ (Metric.ball 0 1) (φ u) ∈ W at hψyW
    exact ⟨u, by rwa [hφ_bij.injOn.leftInvOn_invFunOn (hS huS)] at hψyW, huS⟩

namespace IsClassK

variable {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}

/-- Conjugation invariance of relevant critical values: $\varphi(CV(g, \mathbb{D})) = CV(f, U)$. -/
theorem image_diskCriticalValues_associatedDiskMap (hf : IsClassK E f)
    {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ} (hU : IsInvariantFatouComponent E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1)) :
    φ '' diskCriticalValues (associatedDiskMap φ f) = relevantCriticalValues E f U := by
  have hfU : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U := hf.mdifferentiableOn.mono hU.1.subset_compl
  ext v; constructor
  · rintro ⟨w, ⟨hwB, u, huB, hdu, hgu⟩, rfl⟩
    refine ⟨hφ_bij.mapsTo hwB, φ u, ⟨hφ_bij.mapsTo huB, hU.1.subset_compl (hφ_bij.mapsTo huB)⟩,
      (deriv_associatedDiskMap_eq_zero_iff hU.1.isOpen hU.2 hfU hφ_bij hφ_md huB).mp hdu, ?_⟩
    rw [← conj_associatedDiskMap hU.2 hφ_bij huB, hgu]
  · rintro ⟨hvU, z, ⟨hzU, -⟩, hmf, hfz⟩
    obtain ⟨w, hwB, rfl⟩ := hφ_bij.surjOn hvU
    obtain ⟨u, huB, rfl⟩ := hφ_bij.surjOn hzU
    refine ⟨w, ⟨hwB, u, huB,
      (deriv_associatedDiskMap_eq_zero_iff hU.1.isOpen hU.2 hfU hφ_bij hφ_md huB).mpr hmf, ?_⟩, rfl⟩
    dsimp only [associatedDiskMap_apply]; rw [hfz, hφ_bij.injOn.leftInvOn_invFunOn hwB]

/-- Conjugation invariance of relevant asymptotic values:
$\varphi(AV(g, \mathbb{D})) = AV(f, U)$. -/
theorem image_diskAsymptoticValues_associatedDiskMap (hf : IsClassK E f)
    {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ} (hU : IsInvariantFatouComponent E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1)) :
    φ '' diskAsymptoticValues (associatedDiskMap φ f) = relevantAsymptoticValues E f U := by
  let g := associatedDiskMap φ f
  let ψ := Function.invFunOn φ (Metric.ball 0 1)
  have hψ_cont : ContinuousOn ψ U := (mdifferentiableOn_invFunOn_ball hφ_bij hφ_md).continuousOn
  ext v; constructor
  · rintro ⟨w, ⟨hwB, γ, hγ_cont, hγ_ball, hγ_norm, hγ_lim⟩, rfl⟩
    let η : ℝ → OnePoint ℂ := φ ∘ γ
    have hη_cont : ContinuousOn η (Ici 0) :=
      hφ_md.continuousOn.comp hγ_cont fun t ht ↦ hγ_ball t (mem_Ici.mp ht)
    have hη_mem : ∀ t ≥ 0, η t ∈ U ∩ Eᶜ := fun t ht ↦
      ⟨hφ_bij.mapsTo (hγ_ball t ht), hU.1.subset_compl (hφ_bij.mapsTo (hγ_ball t ht))⟩
    have hfη_lim : Tendsto (f ∘ η) atTop (𝓝 (φ w)) :=
      ((hφ_md.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hwB)).tendsto.comp
        hγ_lim).congr' (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact conj_associatedDiskMap hU.2 hφ_bij (hγ_ball t ht))
    have hland : ∃ e ∈ E, Tendsto η atTop (𝓝 e) := by
      refine TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected
        isCompact_univ hη_cont (mapsTo_univ _ _) hf.isTotallyDisconnected_singularitySet ?_
      intro x hx
      have hx_notU : x ∉ U := fun hxU ↦ by
        let u := ψ x
        have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp (hφ_bij.surjOn.mapsTo_invFunOn hxU)
        let r : ℝ := (‖u‖ + 1) / 2
        have hur : ‖u‖ < r := by dsimp [r]; linarith
        have hr1 : r < 1 := by dsimp [r]; linarith
        have hopen : IsOpen (φ '' Metric.ball (0 : ℂ) r) :=
          isOpen_image_of_mdifferentiableOn_injOn_ball hφ_md hφ_bij.injOn Metric.isOpen_ball
            (Metric.ball_subset_ball hr1.le)
        have hfreq : ∃ᶠ t in atTop, η t ∈ φ '' Metric.ball (0 : ℂ) r :=
          mapClusterPt_iff_frequently.mp hx _ (hopen.mem_nhds
            ⟨u, mem_ball_zero_iff.mpr hur, hφ_bij.surjOn.rightInvOn_invFunOn hxU⟩)
        obtain ⟨t, ⟨y, hyr, hy_eq⟩, ht_r, ht0⟩ :=
          (hfreq.and_eventually ((hγ_norm.eventually (Ioi_mem_nhds hr1)).and
            (eventually_ge_atTop (0 : ℝ)))).exists
        have hy_eq_γ : y = γ t :=
          hφ_bij.injOn (Metric.ball_subset_ball hr1.le hyr) (hγ_ball t ht0) hy_eq
        rw [hy_eq_γ, mem_ball_zero_iff] at hyr; linarith
      have hx_cl : x ∈ closure U := _root_.mem_closure_iff.mpr fun W hW hxW ↦ by
        obtain ⟨t, htW, ht0⟩ := ((mapClusterPt_iff_frequently.mp hx W
          (hW.mem_nhds hxW)).and_eventually (eventually_ge_atTop (0 : ℝ))).exists
        exact ⟨η t, htW, (hη_mem t ht0).1⟩
      have hx_fr : x ∈ frontier U := ⟨hx_cl, fun h ↦ hx_notU (interior_subset h)⟩
      by_contra hxE
      have hfx_cl : ClusterPt (f x) (Filter.map (f ∘ η) atTop) := by
        simpa [Filter.map_map] using hx.map (hf.continuousAt hxE) tendsto_map
      have hfx_eq : f x = φ w := by
        have : (𝓝 (f x) ⊓ Filter.map (f ∘ η) atTop).NeBot := hfx_cl
        exact tendsto_nhds_unique (f := id)
          (tendsto_id.mono_left inf_le_left) (tendsto_id.mono_left (inf_le_right.trans hfη_lim))
      exact hU.1.frontier_subset_sphereJuliaSet hx_fr
        (hf.mem_sphereFatouSet_of_apply_mem hxE
          (hfx_eq ▸ hU.1.subset_sphereFatouSet (hφ_bij.mapsTo hwB)))
    exact ⟨hφ_bij.mapsTo hwB, η, hη_cont, hη_mem, hland, hfη_lim⟩
  · rintro ⟨hvU, η, hη_cont, hη_mem, ⟨e, heE, hη_e⟩, hfη_lim⟩
    obtain ⟨w, hwB, rfl⟩ := hφ_bij.surjOn hvU
    let γ : ℝ → ℂ := ψ ∘ η
    have hγ_cont : ContinuousOn γ (Ici 0) :=
      hψ_cont.comp hη_cont fun t ht ↦ (hη_mem t (mem_Ici.mp ht)).1
    have hγ_ball : ∀ t ≥ 0, γ t ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦
      hφ_bij.surjOn.mapsTo_invFunOn (hη_mem t ht).1
    have hgγ_lim : Tendsto (g ∘ γ) atTop (𝓝 w) := by
      have h1 : Tendsto (ψ ∘ (f ∘ η)) atTop (𝓝 w) := by
        simpa [ψ, hφ_bij.injOn.leftInvOn_invFunOn hwB] using
          (hψ_cont.continuousAt (hU.1.isOpen.mem_nhds hvU)).tendsto.comp hfη_lim
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      change ψ (f (η t)) = ψ (f (φ (ψ (η t))))
      rw [hφ_bij.surjOn.rightInvOn_invFunOn (hη_mem t ht).1]
    have hγ_norm : Tendsto (fun t ↦ ‖γ t‖) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let r : ℝ := max 0 (1 - ε / 2)
      have hr1 : r < 1 := max_lt zero_lt_one (by linarith)
      have hK_cpt : IsCompact (φ '' Metric.closedBall (0 : ℂ) r) :=
        (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
          (hφ_md.continuousOn.mono (Metric.closedBall_subset_ball hr1))
      have he_notK : e ∉ φ '' Metric.closedBall (0 : ℂ) r := fun ⟨u, hu, hue⟩ ↦
        hU.1.subset_compl (hφ_bij.mapsTo (Metric.closedBall_subset_ball hr1 hu)) (hue ▸ heE)
      obtain ⟨T, hT⟩ := eventually_atTop.mp
        ((hη_e.eventually (hK_cpt.isClosed.isOpen_compl.mem_nhds he_notK)).and
          (eventually_ge_atTop (0 : ℝ)))
      refine ⟨T, fun t ht ↦ ?_⟩
      obtain ⟨ht_notK, ht0⟩ := hT t ht
      have hlt1 : ‖γ t‖ < 1 := mem_ball_zero_iff.mp (hγ_ball t ht0)
      have hgt_r : r < ‖γ t‖ := by
        by_contra hle
        exact ht_notK ⟨γ t, mem_closedBall_zero_iff.mpr (not_lt.mp hle),
          hφ_bij.surjOn.rightInvOn_invFunOn (hη_mem t ht0).1⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt1)]
      linarith [le_max_right (0 : ℝ) (1 - ε / 2)]
    exact ⟨w, ⟨hwB, γ, hγ_cont, hγ_ball, hγ_norm, hgγ_lim⟩, rfl⟩

/-- Conjugation invariance of relevant singular values:
$\varphi(SV(g, \mathbb{D})) = SV(f, U)$. -/
theorem image_diskSingularValues_associatedDiskMap (hf : IsClassK E f)
    {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ} (hU : IsInvariantFatouComponent E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1)) :
    φ '' diskSingularValues (associatedDiskMap φ f) = relevantSingularValues E f U := by
  rw [diskSingularValues_def,
    image_closure_inter_ball_eq hU.1.isOpen hφ_bij hφ_md
      (union_subset (diskCriticalValues_subset_ball _) (diskAsymptoticValues_subset_ball _)),
    Set.image_union, hf.image_diskCriticalValues_associatedDiskMap hU hφ_bij hφ_md,
    hf.image_diskAsymptoticValues_associatedDiskMap hU hφ_bij hφ_md, relevantSingularValues_def]

/-- Conjugation invariance of the relevant postsingular set:
$\varphi(P(g, \mathbb{D})) = P(f, U)$. -/
theorem image_diskPostsingularSet_associatedDiskMap (hf : IsClassK E f)
    {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ} (hU : IsInvariantFatouComponent E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1)) :
    φ '' diskPostsingularSet (associatedDiskMap φ f) = relevantPostsingularSet E f U := by
  let g := associatedDiskMap φ f
  have hS_sub : (⋃ v ∈ diskSingularValues g, ⋃ n : ℕ, {g^[n] v}) ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro w hw; simp only [mem_iUnion, mem_singleton_iff, exists_prop] at hw
    obtain ⟨v, hv, n, rfl⟩ := hw
    exact (mapsTo_associatedDiskMap hU.2 hφ_bij).iterate n hv.2
  have himg_orb : φ '' (⋃ v ∈ diskSingularValues g, ⋃ n : ℕ, {g^[n] v}) =
      ⋃ v ∈ relevantSingularValues E f U, ⋃ n : ℕ, {f^[n] v} := by
    rw [← hf.image_diskSingularValues_associatedDiskMap hU hφ_bij hφ_md]
    ext z; simp only [mem_image, mem_iUnion, mem_singleton_iff, exists_prop]
    exact ⟨fun ⟨_, ⟨w, hw, n, h1⟩, h2⟩ ↦
        ⟨φ w, ⟨w, hw, rfl⟩, n,
          h2.symm.trans (h1 ▸ iterate_conj_associatedDiskMap hU.2 hφ_bij n hw.2)⟩,
      fun ⟨_, ⟨w, hw, h1⟩, n, h2⟩ ↦
        ⟨g^[n] w, ⟨w, hw, n, rfl⟩,
          (iterate_conj_associatedDiskMap hU.2 hφ_bij n hw.2).trans (h1 ▸ h2.symm)⟩⟩
  rw [diskPostsingularSet_def, image_closure_inter_ball_eq hU.1.isOpen hφ_bij hφ_md hS_sub,
    himg_orb, relevantPostsingularSet_def]

/-- Preimage form of conjugation invariance for relevant singular values:
$\mathbb{D} \cap \varphi^{-1}(SV(f, U)) = SV(g, \mathbb{D})$. -/
theorem preimage_relevantSingularValues (hf : IsClassK E f)
    {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ} (hU : IsInvariantFatouComponent E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1)) :
    Metric.ball (0 : ℂ) 1 ∩ φ ⁻¹' relevantSingularValues E f U =
      diskSingularValues (associatedDiskMap φ f) := by
  rw [← hf.image_diskSingularValues_associatedDiskMap hU hφ_bij hφ_md]
  ext w; simp only [mem_inter_iff, mem_preimage, mem_image]
  exact ⟨fun ⟨hwB, u, hu, huw⟩ ↦ (hφ_bij.injOn hu.2 hwB huw) ▸ hu, fun hw ↦ ⟨hw.2, w, hw, rfl⟩⟩

/-- Preimage form of conjugation invariance for the relevant postsingular set:
$\mathbb{D} \cap \varphi^{-1}(P(f, U)) = P(g, \mathbb{D})$. -/
theorem preimage_relevantPostsingularSet (hf : IsClassK E f)
    {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ} (hU : IsInvariantFatouComponent E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1)) :
    Metric.ball (0 : ℂ) 1 ∩ φ ⁻¹' relevantPostsingularSet E f U =
      diskPostsingularSet (associatedDiskMap φ f) := by
  rw [← hf.image_diskPostsingularSet_associatedDiskMap hU hφ_bij hφ_md]
  ext w; simp only [mem_inter_iff, mem_preimage, mem_image]
  exact ⟨fun ⟨hwB, u, hu, huw⟩ ↦ (hφ_bij.injOn hu.2 hwB huw) ▸ hu, fun hw ↦ ⟨hw.2, w, hw, rfl⟩⟩

/-- If `relevantSingularValues E f U` is contained in a compact subset $K \subseteq U$, then
`diskSingularValues (associatedDiskMap φ f)` is contained in `Metric.ball 0 r` for some
$r \in (0, 1)$. -/
theorem exists_ball_superset_diskSingularValues_of_isCompact (hf : IsClassK E f)
    {U K : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ} (hU : IsInvariantFatouComponent E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1))
    (hKU : K ⊆ U) (hKcpt : IsCompact K) (hSVK : relevantSingularValues E f U ⊆ K) :
    ∃ r ∈ Ioo (0 : ℝ) 1, diskSingularValues (associatedDiskMap φ f) ⊆ Metric.ball (0 : ℂ) r := by
  let ψ := Function.invFunOn φ (Metric.ball 0 1)
  have hψK_cpt : IsCompact (ψ '' K) := hKcpt.image_of_continuousOn
    ((mdifferentiableOn_invFunOn_ball hφ_bij hφ_md).continuousOn.mono hKU)
  have hψK_sub : ψ '' K ⊆ Metric.ball (0 : ℂ) 1 := fun _ ⟨z, hzK, h⟩ ↦
    h ▸ hφ_bij.surjOn.mapsTo_invFunOn (hKU hzK)
  have hSV_sub : diskSingularValues (associatedDiskMap φ f) ⊆ ψ '' K := fun w hw ↦
    ⟨φ w, hSVK (hf.image_diskSingularValues_associatedDiskMap hU hφ_bij hφ_md ▸
      mem_image_of_mem φ hw), hφ_bij.injOn.leftInvOn_invFunOn hw.2⟩
  rcases (ψ '' K).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hemp ▸ hSV_sub |>.trans (empty_subset _)⟩
  · obtain ⟨w₀, hw₀, hmax⟩ := hψK_cpt.exists_isMaxOn hne continuous_norm.continuousOn
    have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hψK_sub hw₀)
    refine ⟨(‖w₀‖ + 1) / 2, ⟨by linarith [norm_nonneg w₀], by linarith⟩, fun w hw ↦ ?_⟩
    have hle : ‖w‖ ≤ ‖w₀‖ := hmax (hSV_sub hw)
    rw [mem_ball_zero_iff]; linarith

end IsClassK

/-- For an attracting basin $U$ normalized by $\varphi(0) = z_0$ (the attracting fixed point), if
`diskSingularValues g ⊆ Metric.ball 0 r` with $r < 1$, then
`diskPostsingularSet g ⊆ Metric.closedBall 0 r`. -/
theorem IsAttractingBasin.diskPostsingularSet_subset_closedBall {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hA : IsAttractingBasin E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1))
    (hφ0 : f (φ 0) = φ 0) {r : ℝ} (hr1 : r < 1)
    (hSV : diskSingularValues (associatedDiskMap φ f) ⊆ Metric.ball (0 : ℂ) r) :
    diskPostsingularSet (associatedDiskMap φ f) ⊆ Metric.closedBall (0 : ℂ) r := by
  let g := associatedDiskMap φ f
  have hg0 : g 0 = 0 := by
    dsimp only [g, associatedDiskMap_apply]
    rw [hφ0, hφ_bij.injOn.leftInvOn_invFunOn (Metric.mem_ball_self zero_lt_one)]
  have hball_inv : MapsTo g (Metric.ball 0 r) (Metric.ball 0 r) :=
    Complex.mapsTo_ball_of_map_zero
      (differentiableOn_associatedDiskMap hA.1.1.isOpen hA.1.2
        (hf.mdifferentiableOn.mono hA.1.1.subset_compl) hφ_bij hφ_md)
      (mapsTo_associatedDiskMap hA.1.2 hφ_bij) hg0 hr1.le
  refine inter_subset_left.trans (closure_minimal ?_ Metric.isClosed_closedBall)
  rintro w hw; simp only [mem_iUnion, mem_singleton_iff, exists_prop] at hw
  obtain ⟨v, hv, n, rfl⟩ := hw
  exact Metric.ball_subset_closedBall (hball_inv.iterate n (hSV hv))

/-- For a holomorphic self-map $g$ of `Metric.ball 0 1` with boundary Denjoy–Wolff point
$p \in \partial \mathbb{D}$ and `diskSingularValues g ⊆ Metric.ball 0 r` ($r < 1$), there exists
$R > 0$ such that `diskPostsingularSet g ⊆ closure (Complex.horocycleRegion p R) ∩ ball 0 1`. -/
theorem diskPostsingularSet_subset_closure_horocycleRegion_of_denjoyWolff {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hmaps : MapsTo g (Metric.ball 0 1) (Metric.ball 0 1))
    {p : ℂ} (hp : p ∈ Metric.sphere (0 : ℂ) 1)
    (hconv : TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ p) atTop (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hSV : diskSingularValues g ⊆ Metric.ball (0 : ℂ) r) :
    ∃ R > 0, diskPostsingularSet g ⊆ closure (Complex.horocycleRegion p R) ∩ Metric.ball 0 1 := by
  let R : ℝ := (1 + r) / (1 - r) + 1
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hball_sub : Metric.ball (0 : ℂ) r ⊆ Complex.horocycleRegion p R := by
    intro z hz
    have hz_lt : ‖z‖ < r := mem_ball_zero_iff.mp hz
    rw [Complex.mem_horocycleRegion_iff]
    refine ⟨mem_ball_zero_iff.mpr (hz_lt.trans hr1), ?_⟩
    have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
    have hnum : ‖p - z‖ ≤ 1 + r := (norm_sub_le p z).trans (by linarith)
    have hden_le : 1 - r ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := lt_of_lt_of_le (by nlinarith) hden_le
    have hquot : ‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2) ≤ (1 + r) / (1 - r) := by
      rw [div_le_div_iff₀ h1z_pos h1r]
      have hsq : ‖p - z‖ ^ 2 ≤ (1 + r) ^ 2 := by nlinarith [norm_nonneg (p - z)]
      have hprod : (1 + r) * (1 - r ^ 2) = (1 + r) ^ 2 * (1 - r) := by ring
      nlinarith
    dsimp [R]; linarith
  have hhoro_inv : MapsTo g (Complex.horocycleRegion p R) (Complex.horocycleRegion p R) :=
    (Complex.wolff_lemma hg hmaps hp hconv).2.1 R
  refine ⟨R, by dsimp [R]; positivity, fun w ⟨hw_cl, hwB⟩ ↦ ⟨?_, hwB⟩⟩
  refine closure_minimal ?_ isClosed_closure hw_cl
  rintro u hu; simp only [mem_iUnion, mem_singleton_iff, exists_prop] at hu
  obtain ⟨v, hv, n, rfl⟩ := hu
  exact subset_closure (hhoro_inv.iterate n (hball_sub (hSV hv)))

/-- Under the hypotheses of `diskPostsingularSet_subset_closure_horocycleRegion_of_denjoyWolff`,
every boundary point $\xi \in \partial \mathbb{D} \setminus \{p\}$ admits a Euclidean ball disjoint
from `diskPostsingularSet g`. -/
theorem exists_disjoint_ball_diskPostsingularSet_of_denjoyWolff {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hmaps : MapsTo g (Metric.ball 0 1) (Metric.ball 0 1))
    {p : ℂ} (hp : p ∈ Metric.sphere (0 : ℂ) 1)
    (hconv : TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ p) atTop (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hSV : diskSingularValues g ⊆ Metric.ball (0 : ℂ) r)
    {ξ : ℂ} (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) (hξp : ξ ≠ p) :
    ∃ ρ > 0, Disjoint (Metric.ball ξ ρ) (diskPostsingularSet g) := by
  obtain ⟨R, hR_pos, hP_sub⟩ :=
    diskPostsingularSet_subset_closure_horocycleRegion_of_denjoyWolff hg hmaps hp hconv hr0 hr1 hSV
  let t : ℝ := R / (1 + R)
  have ht0 : 0 < t := div_pos hR_pos (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have htr : t / (1 - t) = R := by
    have h1 : 1 - t = 1 / (1 + R) := by
      dsimp [t]; field_simp [show (1 : ℝ) + R ≠ 0 by linarith]; ring
    rw [h1]; dsimp [t]; field_simp [show (1 : ℝ) + R ≠ 0 by linarith]
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hhoro_eq : Complex.horocycleRegion p R = Metric.ball (((1 - t : ℝ) : ℂ) * p) t := by
    rw [← htr, Complex.ball_tangent_eq_horocycleRegion hp1 ht0 ht1]
  have hξ_not_cl : ξ ∉ Metric.closedBall (((1 - t : ℝ) : ℂ) * p) t := by
    intro hmem; rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have hsq : ‖ξ - ((1 - t : ℝ) : ℂ) * p‖ ^ 2 ≤ t ^ 2 := by
      nlinarith [norm_nonneg (ξ - ((1 - t : ℝ) : ℂ) * p)]
    have hp2 : p.re ^ 2 + p.im ^ 2 = 1 := by
      have := Complex.normSq_apply p; rw [Complex.normSq_eq_norm_sq, hp1, one_pow] at this
      nlinarith
    have hξ2 : ξ.re ^ 2 + ξ.im ^ 2 = 1 := by
      have := Complex.normSq_apply ξ; rw [Complex.normSq_eq_norm_sq, hξ1, one_pow] at this
      nlinarith
    have hid : ‖ξ - ((1 - t : ℝ) : ℂ) * p‖ ^ 2 - t ^ 2 = (1 - t) * ‖p - ξ‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        add_zero]
      linear_combination (t ^ 2 - t) * hp2 + t * hξ2
    have hpos : 0 < (1 - t) * ‖p - ξ‖ ^ 2 :=
      mul_pos (sub_pos.mpr ht1) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hξp.symm)))
    linarith
  obtain ⟨ρ, hρ, hball_sub⟩ :=
    Metric.isOpen_iff.mp Metric.isClosed_closedBall.isOpen_compl ξ hξ_not_cl
  exact ⟨ρ, hρ, Set.disjoint_left.mpr fun w hwB hwP ↦
    hball_sub hwB (closure_ball_subset_closedBall (hhoro_eq ▸ (hP_sub hwP).1))⟩

/-- Concrete witness: $z \mapsto z^2$ on `Metric.ball 0 1` has critical value set $\{0\}$ and no
disk asymptotic values. -/
theorem diskSingularValues_sq : diskSingularValues (fun z : ℂ ↦ z ^ 2) = {0} := by
  have hcv : diskCriticalValues (fun z : ℂ ↦ z ^ 2) = {0} := by
    ext v; simp only [mem_diskCriticalValues_iff, mem_singleton_iff]
    constructor
    · rintro ⟨-, w, -, hdw, rfl⟩
      have h2w : 2 * w = 0 := by simpa using (hasDerivAt_pow 2 w).deriv.symm.trans hdw
      have hw0 : w = 0 := (mul_eq_zero.mp h2w).resolve_left (two_ne_zero' ℂ)
      simp [hw0]
    · rintro rfl
      exact ⟨mem_ball_self zero_lt_one, 0, mem_ball_self zero_lt_one, by simp, by simp⟩
  have hav : diskAsymptoticValues (fun z : ℂ ↦ z ^ 2) = ∅ := by
    ext v; simp only [mem_diskAsymptoticValues_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hvB, γ, -, -, hγ_norm, hγ_lim⟩
    have hv1 : ‖v‖ = 1 := tendsto_nhds_unique hγ_lim.norm (by simpa [norm_pow] using hγ_norm.pow 2)
    exact (mem_ball_zero_iff.mp hvB).ne hv1
  rw [diskSingularValues_def, hcv, hav, union_empty, isClosed_singleton.closure_eq]
  ext z; simp [Metric.mem_ball_self zero_lt_one]

end DiskSingularValues

end Dynamics
