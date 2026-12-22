module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Convex.PathConnected
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Connected Components and Jordan–Brouwer Separation of Regular Level Sets

This module extends `PaperLib.Geometry.Manifold.EmbeddedSubmanifold` with the component theory
of embedded submanifolds and the global separation, uniform co-orientation, and support-hyperplane
tangency theory of compact regular scalar level sets on open subsets of finite-dimensional real
normed spaces:

1. **Connected components of embedded submanifolds and compact sets**:
   every connected component `connectedComponentIn Z p₀` of a `d`-dimensional `C^r` embedded
   submanifold `Z ⊆ M` is cut out inside `Z` by an ambient open set
   (`Manifold.IsEmbeddedSubmanifold.exists_isOpen_inter_eq_connectedComponentIn`), hence is itself
   a `d`-dimensional `C^r` embedded submanifold
   (`Manifold.IsEmbeddedSubmanifold.connectedComponentIn`) with the same intrinsic tangent subspace
   at each of its points
   (`Manifold.IsEmbeddedSubmanifold.submanifoldTangentSubspace_connectedComponentIn`). Connected
   components of compact subsets are compact
   (`Manifold.isCompact_connectedComponentIn_of_isCompact`).
2. **Regular scalar level sets on open subsets of normed spaces**:
   for `f : E → ℝ` of class `C^r` (`1 ≤ r`) on an open subset `O ⊆ E` with nonvanishing Fréchet
   derivative along `{y ∈ O | f y = c}`, the level set `{y ∈ O | f y = c}` is a
   `(finrank ℝ E - 1)`-dimensional `C^r` embedded submanifold when `1 ≤ finrank ℝ E`
   (`Manifold.isEmbeddedSubmanifold_setOf_mem_and_eq_of_fderiv_ne_zero`), with intrinsic tangent
   subspace `ker (fderiv ℝ f y)` at each of its points
   (`Manifold.submanifoldTangentSubspace_setOf_mem_and_eq_of_fderiv_ne_zero`).
3. **Component Jordan–Brouwer separation and uniform co-orientation (`2 ≤ finrank ℝ E`)**:
   when `{y ∈ O | f y = c}` is compact and regular in dimension at least `2`, each connected
   component `S = connectedComponentIn {y ∈ O | f y = c} p₀` (`p₀ ∈ {y ∈ O | f y = c}`) is the
   frontier of a nonempty bounded open domain `Ω ⊆ E` satisfying `closure Ω = Ω ∪ S`,
   `IsOpen (closure Ω)ᶜ`, `Ω ∪ (closure Ω)ᶜ = Sᶜ`, and uniform local strict sublevel or superlevel
   co-orientation in an isolating open neighborhood `V ⊆ O` of `S`
   (`Manifold.exists_bounded_open_frontier_eq_connectedComponentIn`), proved directly via a
   glued two-sheeted covering space over `E` without Sard's theorem or singular homology.
4. **Support-hyperplane tangency and opposite directional derivatives**:
   at points `p_min, p_max ∈ S` minimizing and maximizing a nonzero continuous linear functional
   `ℓ : E →L[ℝ] ℝ` on `S`, both `ker (fderiv ℝ f p_min)` and `ker (fderiv ℝ f p_max)` equal
   `ker ℓ`, and `(fderiv ℝ f p_min v) * (fderiv ℝ f p_max v) < 0` along any direction `v` with
   `ℓ v ≠ 0` (`Manifold.fderiv_ker_eq_and_mul_lt_zero_of_isMinOn_isMaxOn_connectedComponentIn`).
5. **Concrete benchmarks and dimension-`1` sharpness**:
   the unit sphere `{x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ^ 2 - 1 = 0}` in Euclidean `3`-space as a
   positive witness (`Manifold.isEmbeddedSubmanifold_and_frontier_sphere_three`), and the compact
   regular level set `{x : ℝ | x ^ 2 - 1 = 0} = {-1, 1}` in dimension `1` whose component `{1}`
   bounds no bounded open subset of `ℝ`
   (`Manifold.not_exists_bounded_open_frontier_connectedComponentIn_sq_sub_one`).

## Main declarations

- `Manifold.IsEmbeddedSubmanifold.exists_isOpen_inter_eq_connectedComponentIn`,
  `Manifold.IsEmbeddedSubmanifold.connectedComponentIn`,
  `Manifold.IsEmbeddedSubmanifold.submanifoldTangentSubspace_connectedComponentIn`,
  `Manifold.isCompact_connectedComponentIn_of_isCompact`.
- `Manifold.isEmbeddedSubmanifold_setOf_mem_and_eq_of_fderiv_ne_zero`,
  `Manifold.submanifoldTangentSubspace_setOf_mem_and_eq_of_fderiv_ne_zero`.
- `Manifold.exists_bounded_open_frontier_eq_connectedComponentIn`,
  `Manifold.fderiv_ker_eq_and_mul_lt_zero_of_isMinOn_isMaxOn_connectedComponentIn`.
- `Manifold.isEmbeddedSubmanifold_and_frontier_sphere_three`,
  `Manifold.not_exists_bounded_open_frontier_connectedComponentIn_sq_sub_one`.

## References

* Paul Zhang, *Validating Hexahedra through their Boundaries*, arXiv:2609.19926 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Manifold

/-! ### 1. Connected components of embedded submanifolds and compact sets -/

section ConnectedComponents

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Every connected component `connectedComponentIn Z p₀` of a `d`-dimensional `C^r` embedded
submanifold `Z ⊆ M` is of the form `Z ∩ W` for an open subset `W ⊆ M`. -/
theorem IsEmbeddedSubmanifold.exists_isOpen_inter_eq_connectedComponentIn
    {r : ℕ∞ω} {d : ℕ} {Z : Set M} (hZ : IsEmbeddedSubmanifold I r d Z) (p₀ : M) :
    ∃ W : Set M, IsOpen W ∧ Z ∩ W = connectedComponentIn Z p₀ := by
  classical
  have hlocal : ∀ y : connectedComponentIn Z p₀,
      ∃ U : Set M, IsOpen U ∧ (y : M) ∈ U ∧ Z ∩ U ⊆ connectedComponentIn Z p₀ := by
    intro ⟨y, hy⟩
    have hyZ : y ∈ Z := connectedComponentIn_subset Z p₀ hy
    obtain ⟨e, hysrc, hslice, -, -⟩ := ((isEmbeddedSubmanifold_def I r d Z).1 hZ).2 y hyZ
    have hey2 : (e y).2 = 0 := by
      simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
        (hslice.mem_iff hysrc).1 hyZ
    have heyt : ((e y).1, (0 : Fin (Module.finrank ℝ E - d) → ℝ)) ∈ e.target := by
      rw [← hey2, Prod.mk.eta]
      exact e.map_source hysrc
    obtain ⟨u, v, hu, hv, hyu, h0v, huv⟩ := isOpen_prod_iff.1 e.open_target _ _ heyt
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu (e y).1 hyu
    let B : Set ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) :=
      Metric.ball (e y).1 δ ×ˢ v
    have hB_open : IsOpen B := Metric.isOpen_ball.prod hv
    have hB_sub : B ⊆ e.target := (Set.prod_mono hball subset_rfl).trans huv
    let U : Set M := e.source ∩ e ⁻¹' B
    have hU_open : IsOpen U := e.isOpen_inter_preimage hB_open
    have hyU : y ∈ U := ⟨hysrc, Metric.mem_ball_self hδ, by simpa only [hey2] using h0v⟩
    have hZU_eq : Z ∩ U = (fun x : Fin d → ℝ ↦ e.symm (x, 0)) '' Metric.ball (e y).1 δ := by
      ext z
      constructor
      · rintro ⟨hzZ, hzsrc, hezB⟩
        have hez2 : (e z).2 = 0 := by
          simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
            (hslice.mem_iff hzsrc).1 hzZ
        refine ⟨(e z).1, hezB.1, ?_⟩
        calc e.symm ((e z).1, 0) = e.symm (e z) := by rw [← hez2, Prod.mk.eta]
          _ = z := e.left_inv hzsrc
      · rintro ⟨x, hx, rfl⟩
        have hxt : (x, (0 : Fin (Module.finrank ℝ E - d) → ℝ)) ∈ e.target :=
          hB_sub ⟨hx, h0v⟩
        have hzsrc : e.symm (x, 0) ∈ e.source := e.map_target hxt
        have hez : e (e.symm (x, 0)) = (x, 0) := e.right_inv hxt
        refine ⟨(hslice.mem_iff hzsrc).2 ⟨mem_univ _, by simp [hez]⟩, hzsrc, ?_⟩
        rw [mem_preimage, hez]
        exact ⟨hx, h0v⟩
    have hcont : ContinuousOn (fun x : Fin d → ℝ ↦ e.symm (x, 0)) (Metric.ball (e y).1 δ) :=
      e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ hB_sub ⟨hx, h0v⟩
    have hprec : IsPreconnected (Z ∩ U) := by
      rw [hZU_eq]
      exact (convex_ball (e y).1 δ).isPreconnected.image _ hcont
    exact ⟨U, hU_open, hyU,
      (hprec.subset_connectedComponentIn ⟨hyZ, hyU⟩ inter_subset_left).trans_eq
        (connectedComponentIn_eq hy).symm⟩
  choose U hU_open hyU hZU using hlocal
  refine ⟨⋃ y : connectedComponentIn Z p₀, U y, isOpen_iUnion hU_open, ?_⟩
  ext z
  simp only [mem_inter_iff, mem_iUnion]
  exact ⟨fun ⟨hzZ, y, hzU⟩ ↦ hZU y ⟨hzZ, hzU⟩,
    fun hz ↦ ⟨connectedComponentIn_subset Z p₀ hz, ⟨z, hz⟩, hyU ⟨z, hz⟩⟩⟩

/-- Every connected component `connectedComponentIn Z p₀` of a `d`-dimensional `C^r` embedded
submanifold `Z ⊆ M` is a `d`-dimensional `C^r` embedded submanifold. -/
theorem IsEmbeddedSubmanifold.connectedComponentIn
    {r : ℕ∞ω} {d : ℕ} {Z : Set M} (hZ : IsEmbeddedSubmanifold I r d Z) (p₀ : M) :
    IsEmbeddedSubmanifold I r d (_root_.connectedComponentIn Z p₀) := by
  obtain ⟨W, hW, hZW⟩ := hZ.exists_isOpen_inter_eq_connectedComponentIn p₀
  exact hZW ▸ isEmbeddedSubmanifold_inter_isOpen hZ hW

/-- On a boundaryless charted manifold, the intrinsic tangent subspace of a connected component
`connectedComponentIn Z p₀` of an embedded submanifold `Z` agrees with that of `Z` at every point
`y ∈ connectedComponentIn Z p₀`. -/
theorem IsEmbeddedSubmanifold.submanifoldTangentSubspace_connectedComponentIn [I.Boundaryless]
    {r : ℕ∞ω} {d : ℕ} {Z : Set M} (hZ : IsEmbeddedSubmanifold I r d Z) {p₀ y : M}
    (hy : y ∈ _root_.connectedComponentIn Z p₀) :
    submanifoldTangentSubspace I (_root_.connectedComponentIn Z p₀) y =
      submanifoldTangentSubspace I Z y := by
  obtain ⟨W, hW, hZW⟩ := hZ.exists_isOpen_inter_eq_connectedComponentIn p₀
  have hyW : y ∈ W := (hZW.symm ▸ hy).2
  rw [← hZW, submanifoldTangentSubspace_inter_isOpen hW hyW]

end ConnectedComponents

section CompactComponent

variable {M : Type*} [TopologicalSpace M]

/-- Every connected component `connectedComponentIn Z p₀` of a compact subset `Z` of a topological
space is compact. -/
theorem isCompact_connectedComponentIn_of_isCompact {Z : Set M} (hZ : IsCompact Z) (p₀ : M) :
    IsCompact (connectedComponentIn Z p₀) := by
  by_cases hp₀ : p₀ ∈ Z
  · have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ
    rw [connectedComponentIn_eq_image hp₀]
    exact isClosed_connectedComponent.isCompact.image continuous_subtypeVal
  · rw [connectedComponentIn_eq_empty hp₀]
    exact isCompact_empty

end CompactComponent

/-! ### 2. Regular scalar level sets on open subsets of normed spaces -/

section RegularScalarLevelSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On an open subset `O` of a finite-dimensional real normed space `E` with `1 ≤ finrank ℝ E`,
a scalar level set `{y ∈ O | f y = c}` of a `C^r` function `f : E → ℝ` (`1 ≤ r`) whose Fréchet
derivative never vanishes along `{y ∈ O | f y = c}` is a `(finrank ℝ E - 1)`-dimensional `C^r`
embedded submanifold of `E`. -/
theorem isEmbeddedSubmanifold_setOf_mem_and_eq_of_fderiv_ne_zero
    (hdim : 1 ≤ Module.finrank ℝ E) {O : Set E} (hO : IsOpen O) {r : ℕ∞ω} (hr : 1 ≤ r)
    {f : E → ℝ} {c : ℝ} (hf : ContDiffOn ℝ r f O)
    (hreg : ∀ y ∈ O, f y = c → fderiv ℝ f y ≠ 0) :
    IsEmbeddedSubmanifold 𝓘(ℝ, E) r (Module.finrank ℝ E - 1) {y ∈ O | f y = c} := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  let d : ℕ := Module.finrank ℝ E - 1
  have hcod : Module.finrank ℝ E - d = 1 := Nat.sub_sub_self hdim
  let i₀ : Fin (Module.finrank ℝ E - d) := ⟨0, by omega⟩
  let L : ℝ →L[ℝ] (Fin (Module.finrank ℝ E - d) → ℝ) :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let g : E → (Fin (Module.finrank ℝ E - d) → ℝ) := fun z ↦ L (f z - c)
  have hg_smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin (Module.finrank ℝ E - d) → ℝ) r g O :=
    contMDiffOn_iff_contDiffOn.2 (L.contDiff.comp_contDiffOn (hf.sub contDiffOn_const))
  have hZO : {y ∈ O | f y = c} ∩ O = {z ∈ O | g z = 0} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨⟨hzO, hfz⟩, _⟩ ↦ ⟨hzO, ?_⟩, fun ⟨hzO, hgz⟩ ↦ ⟨⟨hzO, ?_⟩, hzO⟩⟩
    · funext i
      simp [g, L, hfz]
    · have h0 : f z - c = 0 := by simpa [g, L] using congr_fun hgz i₀
      exact sub_eq_zero.1 h0
  refine isEmbeddedSubmanifold_of_local_submersion hr (Nat.sub_le _ _) fun y hy ↦ ?_
  refine ⟨O, g, hO, hy.1, hg_smooth, hZO, ?_⟩
  have hdiff : DifferentiableAt ℝ f y :=
    (hf.contDiffAt (hO.mem_nhds hy.1)).differentiableAt hr0
  have hg_fderiv : HasFDerivAt g (L.comp (fderiv ℝ f y)) y :=
    L.hasFDerivAt.comp y (hdiff.hasFDerivAt.sub_const c)
  rw [hg_fderiv.hasMFDerivAt.mfderiv]
  have hne : fderiv ℝ f y ≠ 0 := hreg y hy.1 hy.2
  have hex : ∃ v₀ : E, fderiv ℝ f y v₀ ≠ 0 := by
    contrapose! hne
    ext v
    exact hne v
  obtain ⟨v₀, hv₀⟩ := hex
  intro (w : Fin (Module.finrank ℝ E - d) → ℝ)
  have happ : (L.comp (fderiv ℝ f y)) ((w i₀ / fderiv ℝ f y v₀) • v₀) = w := by
    ext i
    have hi : i = i₀ := Fin.ext (by omega)
    rw [hi, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, div_mul_cancel₀ (w i₀) hv₀]
  exact ⟨(w i₀ / fderiv ℝ f y v₀) • v₀, happ⟩

/-- At every point `y` of a regular scalar level set `{z ∈ O | f z = c}` of a `C^r` function
`f : E → ℝ` (`1 ≤ r`) on an open subset `O ⊆ E`, the intrinsic tangent subspace equals
`ker (fderiv ℝ f y)`. -/
theorem submanifoldTangentSubspace_setOf_mem_and_eq_of_fderiv_ne_zero
    {O : Set E} (hO : IsOpen O) {r : ℕ∞ω} (hr : 1 ≤ r) {f : E → ℝ} {c : ℝ}
    (hf : ContDiffOn ℝ r f O) (hreg : ∀ z ∈ O, f z = c → fderiv ℝ f z ≠ 0)
    {y : E} (hy : y ∈ {z ∈ O | f z = c}) :
    submanifoldTangentSubspace 𝓘(ℝ, E) {z ∈ O | f z = c} y =
      LinearMap.ker (fderiv ℝ f y).toLinearMap := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  let g : E → ℝ := fun z ↦ f z - c
  have hg_smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r g O :=
    contMDiffOn_iff_contDiffOn.2 (hf.sub contDiffOn_const)
  have hZO : {z ∈ O | f z = c} ∩ O = {z ∈ O | g z = 0} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, g, sub_eq_zero]
    tauto
  have hdiff : DifferentiableAt ℝ f y :=
    (hf.contDiffAt (hO.mem_nhds hy.1)).differentiableAt hr0
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g y = fderiv ℝ f y := by
    rw [mfderiv_eq_fderiv]
    exact (hdiff.hasFDerivAt.sub_const c).fderiv
  have hsurj : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g y) := by
    rw [hmf]
    have hne : fderiv ℝ f y ≠ 0 := hreg y hy.1 hy.2
    have hex : ∃ v₀ : E, fderiv ℝ f y v₀ ≠ 0 := by
      contrapose! hne
      ext v
      exact hne v
    obtain ⟨v₀, hv₀⟩ := hex
    intro (t : ℝ)
    refine ⟨(t / fderiv ℝ f y v₀) • v₀, ?_⟩
    change fderiv ℝ f y ((t / fderiv ℝ f y v₀) • v₀) = t
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ t hv₀]
  rw [submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion hr hO hy.1 hy hg_smooth hZO
    hsurj, hmf]
  rfl

end RegularScalarLevelSet

/-! ### 3. Two-sheeted covering construction and Jordan–Brouwer separation -/

section DoubleCover

variable {X : Type*} [TopologicalSpace X]

private structure DoubleCover (S V₀ : Set X) (f : X → ℝ) (c : ℝ) where
  proj : X
  sheet : Bool

private def doubleCoverChartCompl (S V₀ : Set X) (f : X → ℝ) (c : ℝ)
    (q : ↥(Sᶜ) × Bool) : DoubleCover S V₀ f c :=
  ⟨q.1.val, q.2⟩

private noncomputable def doubleCoverChartTube (S V₀ : Set X) (f : X → ℝ) (c : ℝ)
    (q : ↥V₀ × Bool) : DoubleCover S V₀ f c :=
  ⟨q.1.val, if f q.1.val < c then !q.2 else q.2⟩

private instance instTopologicalSpaceDoubleCover (S V₀ : Set X) (f : X → ℝ) (c : ℝ) :
    TopologicalSpace (DoubleCover S V₀ f c) where
  IsOpen A :=
    IsOpen (doubleCoverChartCompl S V₀ f c ⁻¹' A) ∧
      IsOpen (doubleCoverChartTube S V₀ f c ⁻¹' A)
  isOpen_univ := ⟨isOpen_univ, isOpen_univ⟩
  isOpen_inter _ _ hA hB := ⟨hA.1.inter hB.1, hA.2.inter hB.2⟩
  isOpen_sUnion 𝒜 h𝒜 := by
    refine ⟨?_, ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun A hA ↦ (h𝒜 A hA).1
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun A hA ↦ (h𝒜 A hA).2

private theorem isOpen_doubleCover_iff {S V₀ : Set X} {f : X → ℝ} {c : ℝ}
    {A : Set (DoubleCover S V₀ f c)} :
    IsOpen A ↔
      IsOpen (doubleCoverChartCompl S V₀ f c ⁻¹' A) ∧
        IsOpen (doubleCoverChartTube S V₀ f c ⁻¹' A) :=
  Iff.rfl

private theorem continuous_doubleCover_proj {S V₀ : Set X} {f : X → ℝ} {c : ℝ} :
    Continuous (DoubleCover.proj : DoubleCover S V₀ f c → X) := by
  refine continuous_def.2 fun U hU ↦ ⟨?_, ?_⟩
  · exact hU.preimage (continuous_subtypeVal.comp continuous_fst)
  · exact hU.preimage (continuous_subtypeVal.comp continuous_fst)

private theorem isOpen_doubleCover_compl_sheet {S V₀ : Set X} {f : X → ℝ} {c : ℝ}
    (hV₀_open : IsOpen V₀) (hf_cont : ContinuousOn f V₀) (hV₀_eq : {x ∈ V₀ | f x = c} = S)
    (b : Bool) :
    IsOpen {w : DoubleCover S V₀ f c | w.proj ∈ Sᶜ ∧ w.sheet = b} := by
  have hlt_open : IsOpen {x ∈ V₀ | f x < c} := hf_cont.isOpen_inter_preimage hV₀_open isOpen_Iio
  have hgt_open : IsOpen {x ∈ V₀ | c < f x} := hf_cont.isOpen_inter_preimage hV₀_open isOpen_Ioi
  refine ⟨?_, ?_⟩
  · have hpre : doubleCoverChartCompl S V₀ f c ⁻¹'
        {w : DoubleCover S V₀ f c | w.proj ∈ Sᶜ ∧ w.sheet = b} =
        Set.univ ×ˢ ({b} : Set Bool) := by
      ext ⟨⟨x, hx⟩, b'⟩
      simp only [mem_preimage, mem_ofPred_eq, doubleCoverChartCompl, mem_prod, mem_univ,
        mem_singleton_iff, true_and]
      exact ⟨And.right, fun hb' ↦ ⟨hx, hb'⟩⟩
    rw [hpre]
    exact isOpen_univ.prod (isOpen_discrete _)
  · have hpre : doubleCoverChartTube S V₀ f c ⁻¹'
        {w : DoubleCover S V₀ f c | w.proj ∈ Sᶜ ∧ w.sheet = b} =
        ((Subtype.val ⁻¹' {x ∈ V₀ | f x < c}) ×ˢ ({!b} : Set Bool)) ∪
          ((Subtype.val ⁻¹' {x ∈ V₀ | c < f x}) ×ˢ ({b} : Set Bool)) := by
      ext ⟨⟨x, hxV₀⟩, b'⟩
      have hxS : x ∈ Sᶜ ↔ f x ≠ c := by
        rw [mem_compl_iff, ← hV₀_eq]
        simp [hxV₀]
      simp only [mem_preimage, mem_ofPred_eq, doubleCoverChartTube, hxS, ne_iff_lt_or_gt,
        mem_union, mem_prod, mem_singleton_iff, hxV₀, true_and]
      by_cases hlt : f x < c
      · have hnotgt : ¬ c < f x := not_lt_of_gt hlt
        cases b <;> cases b' <;> simp [hlt, hnotgt]
      · simp only [hlt, false_or, ite_false, false_and]
    rw [hpre]
    exact ((hlt_open.preimage continuous_subtypeVal).prod (isOpen_discrete _)).union
      ((hgt_open.preimage continuous_subtypeVal).prod (isOpen_discrete _))

private theorem isOpen_doubleCover_tube_sheet {S V₀ : Set X} {f : X → ℝ} {c : ℝ}
    (hV₀_open : IsOpen V₀) (hf_cont : ContinuousOn f V₀) (hV₀_eq : {x ∈ V₀ | f x = c} = S)
    (b : Bool) :
    IsOpen {w : DoubleCover S V₀ f c |
      w.proj ∈ V₀ ∧ (if f w.proj < c then !w.sheet else w.sheet) = b} := by
  have hlt_open : IsOpen {x ∈ V₀ | f x < c} := hf_cont.isOpen_inter_preimage hV₀_open isOpen_Iio
  have hgt_open : IsOpen {x ∈ V₀ | c < f x} := hf_cont.isOpen_inter_preimage hV₀_open isOpen_Ioi
  refine ⟨?_, ?_⟩
  · have hpre : doubleCoverChartCompl S V₀ f c ⁻¹'
        {w : DoubleCover S V₀ f c |
          w.proj ∈ V₀ ∧ (if f w.proj < c then !w.sheet else w.sheet) = b} =
        ((Subtype.val ⁻¹' {x ∈ V₀ | f x < c}) ×ˢ ({!b} : Set Bool)) ∪
          ((Subtype.val ⁻¹' {x ∈ V₀ | c < f x}) ×ˢ ({b} : Set Bool)) := by
      ext ⟨⟨x, hxSc⟩, b'⟩
      have hxne : x ∈ V₀ → f x ≠ c := fun hxV₀ hfc ↦ hxSc (hV₀_eq ▸ ⟨hxV₀, hfc⟩)
      simp only [mem_preimage, mem_ofPred_eq, doubleCoverChartCompl, mem_union, mem_prod,
        mem_singleton_iff]
      constructor
      · rintro ⟨hxV₀, hb'⟩
        rcases lt_or_gt_of_ne (hxne hxV₀) with hlt | hgt
        · left
          rw [ite_eq_left hlt] at hb'
          exact ⟨⟨hxV₀, hlt⟩, by rw [← hb', Bool.not_not]⟩
        · right
          rw [ite_eq_right (not_lt_of_gt hgt)] at hb'
          exact ⟨⟨hxV₀, hgt⟩, hb'⟩
      · rintro (⟨⟨hxV₀, hlt⟩, rfl⟩ | ⟨⟨hxV₀, hgt⟩, rfl⟩)
        · exact ⟨hxV₀, by simp [hlt]⟩
        · exact ⟨hxV₀, by simp [not_lt_of_gt hgt]⟩
    rw [hpre]
    exact ((hlt_open.preimage continuous_subtypeVal).prod (isOpen_discrete _)).union
      ((hgt_open.preimage continuous_subtypeVal).prod (isOpen_discrete _))
  · have hpre : doubleCoverChartTube S V₀ f c ⁻¹'
        {w : DoubleCover S V₀ f c |
          w.proj ∈ V₀ ∧ (if f w.proj < c then !w.sheet else w.sheet) = b} =
        Set.univ ×ˢ ({b} : Set Bool) := by
      ext ⟨⟨x, hxV₀⟩, b'⟩
      simp only [mem_preimage, mem_ofPred_eq, doubleCoverChartTube, hxV₀, true_and, mem_prod,
        mem_univ, mem_singleton_iff]
      split_ifs <;> simp
    rw [hpre]
    exact isOpen_univ.prod (isOpen_discrete _)

private def doubleCoverHomeomorphCompl {S V₀ : Set X} {f : X → ℝ} {c : ℝ}
    (hV₀_open : IsOpen V₀) (hf_cont : ContinuousOn f V₀) (hV₀_eq : {x ∈ V₀ | f x = c} = S) :
    (DoubleCover.proj : DoubleCover S V₀ f c → X) ⁻¹' Sᶜ ≃ₜ ↥(Sᶜ) × Bool where
  toFun e := (⟨e.val.proj, e.property⟩, e.val.sheet)
  invFun q := ⟨doubleCoverChartCompl S V₀ f c q, q.1.property⟩
  left_inv e := by
    rcases e with ⟨⟨x, b⟩, hx⟩
    rfl
  right_inv q := by
    rcases q with ⟨⟨x, hx⟩, b⟩
    rfl
  continuous_toFun := by
    refine Continuous.prodMk ((continuous_doubleCover_proj.comp continuous_subtypeVal).subtype_mk
      fun e ↦ e.property) ?_
    refine continuous_discrete_rng.2 fun b ↦ ?_
    have hpre : (fun e : (DoubleCover.proj : DoubleCover S V₀ f c → X) ⁻¹' Sᶜ ↦ e.val.sheet) ⁻¹'
        {b} = Subtype.val ⁻¹' {w : DoubleCover S V₀ f c | w.proj ∈ Sᶜ ∧ w.sheet = b} := by
      ext e
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      exact ⟨fun hb ↦ ⟨e.property, hb⟩, And.right⟩
    rw [hpre]
    exact (isOpen_doubleCover_compl_sheet hV₀_open hf_cont hV₀_eq b).preimage
      continuous_subtypeVal
  continuous_invFun :=
    (continuous_def.2 fun _ hA ↦ (isOpen_doubleCover_iff.1 hA).1).subtype_mk fun q ↦ q.1.property

private noncomputable def doubleCoverHomeomorphTube {S V₀ : Set X} {f : X → ℝ} {c : ℝ}
    (hV₀_open : IsOpen V₀) (hf_cont : ContinuousOn f V₀) (hV₀_eq : {x ∈ V₀ | f x = c} = S) :
    (DoubleCover.proj : DoubleCover S V₀ f c → X) ⁻¹' V₀ ≃ₜ ↥V₀ × Bool where
  toFun e := (⟨e.val.proj, e.property⟩, if f e.val.proj < c then !e.val.sheet else e.val.sheet)
  invFun q := ⟨doubleCoverChartTube S V₀ f c q, q.1.property⟩
  left_inv e := by
    ext1
    rcases e with ⟨⟨x, b⟩, hx⟩
    change (⟨x, if f x < c then !(if f x < c then !b else b) else
      (if f x < c then !b else b)⟩ : DoubleCover S V₀ f c) = ⟨x, b⟩
    split_ifs <;> simp
  right_inv q := by
    rcases q with ⟨⟨x, hx⟩, b⟩
    ext1
    · rfl
    · change (if f x < c then !(if f x < c then !b else b) else
        (if f x < c then !b else b)) = b
      split_ifs <;> simp
  continuous_toFun := by
    refine Continuous.prodMk ((continuous_doubleCover_proj.comp continuous_subtypeVal).subtype_mk
      fun e ↦ e.property) ?_
    refine continuous_discrete_rng.2 fun b ↦ ?_
    have hpre : (fun e : (DoubleCover.proj : DoubleCover S V₀ f c → X) ⁻¹' V₀ ↦
        if f e.val.proj < c then !e.val.sheet else e.val.sheet) ⁻¹' {b} =
        Subtype.val ⁻¹' {w : DoubleCover S V₀ f c |
          w.proj ∈ V₀ ∧ (if f w.proj < c then !w.sheet else w.sheet) = b} := by
      ext e
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      exact ⟨fun hb ↦ ⟨e.property, hb⟩, And.right⟩
    rw [hpre]
    exact (isOpen_doubleCover_tube_sheet hV₀_open hf_cont hV₀_eq b).preimage
      continuous_subtypeVal
  continuous_invFun :=
    (continuous_def.2 fun _ hA ↦ (isOpen_doubleCover_iff.1 hA).2).subtype_mk fun q ↦ q.1.property

private theorem isCoveringMap_doubleCover_proj {S V₀ : Set X} {f : X → ℝ} {c : ℝ}
    (hS_closed : IsClosed S) (hV₀_open : IsOpen V₀) (hSV₀ : S ⊆ V₀)
    (hf_cont : ContinuousOn f V₀) (hV₀_eq : {x ∈ V₀ | f x = c} = S) :
    IsCoveringMap (DoubleCover.proj : DoubleCover S V₀ f c → X) := by
  intro x
  by_cases hx : x ∈ Sᶜ
  · have hev : IsEvenlyCovered (DoubleCover.proj : DoubleCover S V₀ f c → X) x Bool :=
      ⟨inferInstance, Sᶜ, hx, hS_closed.isOpen_compl,
        hS_closed.isOpen_compl.preimage continuous_doubleCover_proj,
        doubleCoverHomeomorphCompl hV₀_open hf_cont hV₀_eq, fun _ ↦ rfl⟩
    exact hev.to_isEvenlyCovered_preimage
  · have hxV₀ : x ∈ V₀ := hSV₀ (notMem_compl_iff.1 hx)
    have hev : IsEvenlyCovered (DoubleCover.proj : DoubleCover S V₀ f c → X) x Bool :=
      ⟨inferInstance, V₀, hxV₀, hV₀_open,
        hV₀_open.preimage continuous_doubleCover_proj,
        doubleCoverHomeomorphTube hV₀_open hf_cont hV₀_eq, fun _ ↦ rfl⟩
    exact hev.to_isEvenlyCovered_preimage

private theorem eq_on_of_isPreconnected_of_isOpen_fiber {U T : Set X} {g : X → Bool}
    (hTU : T ⊆ U) (hT : IsPreconnected T) (hopen : ∀ b : Bool, IsOpen {x ∈ U | g x = b})
    {x₀ x : X} (hx₀ : x₀ ∈ T) (hx : x ∈ T) :
    g x = g x₀ := by
  by_contra hne
  have hgx : g x = !(g x₀) := by
    cases h1 : g x <;> cases h2 : g x₀ <;> simp_all
  have hcover : T ⊆ {z ∈ U | g z = g x₀} ∪ {z ∈ U | g z = !(g x₀)} := by
    intro z hz
    have hzU : z ∈ U := hTU hz
    cases hgz : g z <;> cases hgx₀ : g x₀
    all_goals simp only [mem_union, mem_ofPred_eq, hzU, hgz, true_and]; decide
  obtain ⟨z, -, ⟨-, h1⟩, ⟨-, h2⟩⟩ := hT _ _ (hopen (g x₀)) (hopen !(g x₀)) hcover
    ⟨x₀, hx₀, hTU hx₀, rfl⟩ ⟨x, hx, hTU hx, hgx⟩
  exact Bool.not_ne_self (g x₀) (h2.symm.trans h1)

end DoubleCover

section Separation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_pos_mem_and_lt_of_fderiv_pos
    {O U : Set E} (hO : IsOpen O) (hU : IsOpen U) {r : ℕ∞ω} (hr : 1 ≤ r)
    {f : E → ℝ} (hf : ContDiffOn ℝ r f O) {y u : E} (hyO : y ∈ O) (hyU : y ∈ U)
    (hpos : 0 < fderiv ℝ f y u) :
    ∃ t : ℝ, 0 < t ∧ y + t • u ∈ U ∧ f y < f (y + t • u) := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hdiff : DifferentiableAt ℝ f y :=
    (hf.contDiffAt (hO.mem_nhds hyO)).differentiableAt hr0
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • u) u 0 := by
    simpa only [zero_smul, add_zero, one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add y
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (y + t • u)) (fderiv ℝ f y u) 0 := by
    have hdiff' : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • u) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    simpa only [Function.comp_def] using hdiff'.comp_hasDerivAt (0 : ℝ) hγ
  have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (f (y + t • u) - f y) := by
    have hne_slope := (hasDerivAt_iff_tendsto_slope_zero.1 hcomp).eventually (Ioi_mem_nhds hpos)
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hne_slope
    have hsub_ioi : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_gt ht
    exact hne_slope.filter_mono (nhdsWithin_mono 0 hsub_ioi)
  have hcont_line : Continuous (fun t : ℝ ↦ y + t • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmemU : ∀ᶠ t in 𝓝[>] (0 : ℝ), y + t • u ∈ U :=
    nhdsWithin_le_nhds (hcont_line.continuousAt.preimage_mem_nhds
      (by simpa only [zero_smul, add_zero] using hU.mem_nhds hyU))
  have hpos_t : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht_pos, htU, htslope⟩ := (hpos_t.and (hmemU.and hslope)).exists
  refine ⟨t, ht_pos, htU, ?_⟩
  have hmul : 0 < t * (t⁻¹ * (f (y + t • u) - f y)) := mul_pos ht_pos htslope
  rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, sub_pos] at hmul
  exact hmul

private theorem exists_pos_mem_and_lt_of_fderiv_neg
    {O U : Set E} (hO : IsOpen O) (hU : IsOpen U) {r : ℕ∞ω} (hr : 1 ≤ r)
    {f : E → ℝ} (hf : ContDiffOn ℝ r f O) {y u : E} (hyO : y ∈ O) (hyU : y ∈ U)
    (hneg : fderiv ℝ f y u < 0) :
    ∃ t : ℝ, 0 < t ∧ y + t • u ∈ U ∧ f (y + t • u) < f y := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hdiff : DifferentiableAt ℝ f y :=
    (hf.contDiffAt (hO.mem_nhds hyO)).differentiableAt hr0
  have hpos_neg : 0 < fderiv ℝ (-f) y u := by
    rw [hdiff.hasFDerivAt.neg.fderiv, neg_apply]
    linarith
  obtain ⟨t, ht_pos, htU, hlt⟩ :=
    exists_pos_mem_and_lt_of_fderiv_pos hO hU hr hf.neg hyO hyU hpos_neg
  exact ⟨t, ht_pos, htU, neg_lt_neg_iff.1 hlt⟩

private theorem subset_closure_of_uniform_side
    {O V Ω Ω' S : Set E} (hO : IsOpen O) (hV_open : IsOpen V) {r : ℕ∞ω} (hr : 1 ≤ r)
    {f : E → ℝ} {c : ℝ} (hf : ContDiffOn ℝ r f O)
    (hreg : ∀ y ∈ O, f y = c → fderiv ℝ f y ≠ 0) (hSV : S ⊆ V) (hSO : S ⊆ O)
    (hSf : ∀ y ∈ S, f y = c) (hV_eq : {x ∈ V | f x = c} = S) (hΩ_union : Ω ∪ Ω' = Sᶜ)
    (hsign : (∀ x ∈ V, x ∈ Ω ↔ f x < c) ∨ (∀ x ∈ V, x ∈ Ω ↔ c < f x))
    {y : E} (hyS : y ∈ S) :
    y ∈ closure Ω ∧ y ∈ closure Ω' := by
  have hyO : y ∈ O := hSO hyS
  have hyf : f y = c := hSf y hyS
  have hfy_ne : fderiv ℝ f y ≠ 0 := hreg y hyO hyf
  have hex_nz : ∃ u₀ : E, fderiv ℝ f y u₀ ≠ 0 := by
    contrapose! hfy_ne; ext v; exact hfy_ne v
  obtain ⟨u₀, hu₀⟩ := hex_nz
  obtain ⟨u, hu_pos⟩ : ∃ u : E, 0 < fderiv ℝ f y u :=
    (lt_or_gt_of_ne hu₀).elim (fun h ↦ ⟨-u₀, by rw [map_neg]; linarith⟩) fun h ↦ ⟨u₀, h⟩
  have hu_neg : fderiv ℝ f y (-u) < 0 := by rw [map_neg]; linarith
  have hlt_mem_compl : ∀ z ∈ V, f z ≠ c → z ∈ Ω ∨ z ∈ Ω' := fun z _ hne ↦
    (Set.ext_iff.1 hΩ_union z).2 fun hzS ↦ hne ((hV_eq ▸ hzS).2)
  refine ⟨mem_closure_iff.2 fun U hU hyU ↦ ?_, mem_closure_iff.2 fun U hU hyU ↦ ?_⟩
  · obtain ⟨t₁, -, ⟨h₁U, h₁V⟩, h₁gt⟩ := exists_pos_mem_and_lt_of_fderiv_pos
      hO (hU.inter hV_open) hr hf hyO ⟨hyU, hSV hyS⟩ hu_pos
    obtain ⟨t₂, -, ⟨h₂U, h₂V⟩, h₂lt⟩ := exists_pos_mem_and_lt_of_fderiv_neg
      hO (hU.inter hV_open) hr hf hyO ⟨hyU, hSV hyS⟩ hu_neg
    rw [hyf] at h₁gt h₂lt
    rcases hsign with hsub | hsup
    · exact ⟨y + t₂ • -u, h₂U, (hsub _ h₂V).2 h₂lt⟩
    · exact ⟨y + t₁ • u, h₁U, (hsup _ h₁V).2 h₁gt⟩
  · obtain ⟨t₁, -, ⟨h₁U, h₁V⟩, h₁gt⟩ := exists_pos_mem_and_lt_of_fderiv_pos
      hO (hU.inter hV_open) hr hf hyO ⟨hyU, hSV hyS⟩ hu_pos
    obtain ⟨t₂, -, ⟨h₂U, h₂V⟩, h₂lt⟩ := exists_pos_mem_and_lt_of_fderiv_neg
      hO (hU.inter hV_open) hr hf hyO ⟨hyU, hSV hyS⟩ hu_neg
    rw [hyf] at h₁gt h₂lt
    rcases hsign with hsub | hsup
    · have hnotΩ : y + t₁ • u ∉ Ω := fun hmem ↦ (not_lt_of_gt h₁gt) ((hsub _ h₁V).1 hmem)
      exact ⟨y + t₁ • u, h₁U, (hlt_mem_compl _ h₁V h₁gt.ne').resolve_left hnotΩ⟩
    · have hnotΩ : y + t₂ • -u ∉ Ω := fun hmem ↦ (not_lt_of_gt h₂lt) ((hsup _ h₂V).1 hmem)
      exact ⟨y + t₂ • -u, h₂U, (hlt_mem_compl _ h₂V h₂lt.ne).resolve_left hnotΩ⟩

/-- **Component Jordan–Brouwer separation and uniform co-orientation.** In a finite-dimensional
real normed space `E` of dimension at least `2`, let `f : E → ℝ` be of class `C^r` (`1 ≤ r`) on an
open subset `O ⊆ E`, and suppose `{y ∈ O | f y = c}` is compact with `fderiv ℝ f y ≠ 0` along
`{y ∈ O | f y = c}`. For every `p₀ ∈ {y ∈ O | f y = c}`, the connected component
`S = connectedComponentIn {y ∈ O | f y = c} p₀` bounds a nonempty bounded open domain `Ω ⊆ E` with
open exterior `(closure Ω)ᶜ` and admits an open isolating neighborhood `V ⊆ O` on which `Ω`
coincides uniformly either with `{x ∈ V | f x < c}` or with `{x ∈ V | c < f x}`. -/
theorem exists_bounded_open_frontier_eq_connectedComponentIn [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) {O : Set E} (hO : IsOpen O) {r : ℕ∞ω} (hr : 1 ≤ r)
    {f : E → ℝ} {c : ℝ} (hf : ContDiffOn ℝ r f O) (hZc : IsCompact {y ∈ O | f y = c})
    (hreg : ∀ y ∈ O, f y = c → fderiv ℝ f y ≠ 0) {p₀ : E} (hp₀ : p₀ ∈ {y ∈ O | f y = c}) :
    ∃ Ω V : Set E,
      IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
      frontier Ω = connectedComponentIn {y ∈ O | f y = c} p₀ ∧
      closure Ω = Ω ∪ connectedComponentIn {y ∈ O | f y = c} p₀ ∧
      IsOpen (closure Ω)ᶜ ∧ Disjoint Ω (closure Ω)ᶜ ∧
      Ω ∪ (closure Ω)ᶜ = (connectedComponentIn {y ∈ O | f y = c} p₀)ᶜ ∧
      IsOpen V ∧ connectedComponentIn {y ∈ O | f y = c} p₀ ⊆ V ∧ V ⊆ O ∧
      {x ∈ V | f x = c} = connectedComponentIn {y ∈ O | f y = c} p₀ ∧
      ((∀ x ∈ V, x ∈ Ω ↔ f x < c) ∨ (∀ x ∈ V, x ∈ Ω ↔ c < f x)) := by
  set Z : Set E := {y ∈ O | f y = c}
  set S : Set E := connectedComponentIn Z p₀
  have hZ_emb : IsEmbeddedSubmanifold 𝓘(ℝ, E) r (Module.finrank ℝ E - 1) Z :=
    isEmbeddedSubmanifold_setOf_mem_and_eq_of_fderiv_ne_zero (by omega) hO hr hf hreg
  have hS_comp : IsCompact S := isCompact_connectedComponentIn_of_isCompact hZc p₀
  have hp₀S : p₀ ∈ S := mem_connectedComponentIn hp₀
  have hS_conn : IsConnected S := isConnected_connectedComponentIn_iff.2 hp₀
  obtain ⟨W, hW_open, hZW⟩ := hZ_emb.exists_isOpen_inter_eq_connectedComponentIn p₀
  let V₀ : Set E := O ∩ W
  have hV₀_open : IsOpen V₀ := hO.inter hW_open
  have hSV₀ : S ⊆ V₀ := fun x hx ↦
    let ⟨hxZ, hxW⟩ := (hZW.symm ▸ hx : x ∈ Z ∩ W); ⟨hxZ.1, hxW⟩
  have hV₀_eq : {x ∈ V₀ | f x = c} = S := by
    change {x ∈ V₀ | f x = c} = connectedComponentIn Z p₀
    rw [← hZW]; ext x; simp only [mem_ofPred_eq, V₀, Z, mem_inter_iff]; tauto
  have hf_cont : ContinuousOn f V₀ := hf.continuousOn.mono inter_subset_left
  have hcov : IsCoveringMap (DoubleCover.proj : DoubleCover S V₀ f c → E) :=
    isCoveringMap_doubleCover_proj hS_comp.isClosed hV₀_open hSV₀ hf_cont hV₀_eq
  have _ : LocallyPathConnectedSpace (Set.univ : Set E) :=
    (convex_univ (𝕜 := ℝ) (E := E)).locallyPathConnectedSpace'
  have _ : LocallyPathConnectedSpace E := (Homeomorph.Set.univ E).locallyPathConnectedSpace
  obtain ⟨F_lift, ⟨-, hF_proj⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id E) (0 : E) ⟨0, false⟩ rfl
  have hproj_eq : ∀ x : E, (F_lift x).proj = x := fun x ↦ congr_fun hF_proj x
  let σ : E → Bool := fun x ↦ (F_lift x).sheet
  let τ : E → Bool := fun x ↦ if f x < c then !(σ x) else σ x
  have hσ_open : ∀ b : Bool, IsOpen {x ∈ Sᶜ | σ x = b} := fun b ↦ by
    have hpre : F_lift ⁻¹' {w : DoubleCover S V₀ f c | w.proj ∈ Sᶜ ∧ w.sheet = b} =
        {x ∈ Sᶜ | σ x = b} := by ext x; simp [σ, hproj_eq]
    rw [← hpre]
    exact (isOpen_doubleCover_compl_sheet hV₀_open hf_cont hV₀_eq b).preimage F_lift.continuous
  have hτ_open : ∀ b : Bool, IsOpen {x ∈ V₀ | τ x = b} := fun b ↦ by
    have hpre : F_lift ⁻¹' {w : DoubleCover S V₀ f c |
        w.proj ∈ V₀ ∧ (if f w.proj < c then !w.sheet else w.sheet) = b} =
        {x ∈ V₀ | τ x = b} := by ext x; simp [τ, σ, hproj_eq]
    rw [← hpre]
    exact (isOpen_doubleCover_tube_sheet hV₀_open hf_cont hV₀_eq b).preimage F_lift.continuous
  obtain ⟨R, hSR⟩ := hS_comp.isBounded.subset_closedBall (0 : E)
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank ℝ E]; exact Nat.one_lt_cast.2 hdim
  have hExt_pc : IsPathConnected (Metric.closedBall (0 : E) R)ᶜ :=
    TauCeti.isPathConnected_compl_closedBall hrank 0 R
  obtain ⟨x_inf, hx_inf⟩ := hExt_pc.nonempty
  let b_inf : Bool := σ x_inf
  have hσ_ext : ∀ x ∈ (Metric.closedBall (0 : E) R)ᶜ, σ x = b_inf := fun x hx ↦
    eq_on_of_isPreconnected_of_isOpen_fiber (compl_subset_compl.2 hSR)
      hExt_pc.isConnected.isPreconnected hσ_open hx_inf hx
  let Ω : Set E := {x ∈ Sᶜ | σ x = !b_inf}
  let Ω' : Set E := {x ∈ Sᶜ | σ x = b_inf}
  have hΩ_open : IsOpen Ω := hσ_open (!b_inf)
  have hΩ'_open : IsOpen Ω' := hσ_open b_inf
  have hΩ_disj : Disjoint Ω Ω' :=
    disjoint_left.2 fun _ hx1 hx2 ↦ Bool.not_ne_self b_inf (hx1.2.symm.trans hx2.2)
  have hΩ_union : Ω ∪ Ω' = Sᶜ := by
    ext x; simp only [mem_union, Ω, Ω', mem_ofPred_eq]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
    cases σ x <;> cases b_inf <;> simp [hx]
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (Metric.isBounded_closedBall (x := (0 : E)) (r := R)).subset fun x hx ↦
      by_contra fun hxR ↦ Bool.not_ne_self b_inf (hx.2.symm.trans (hσ_ext x hxR))
  let b₀ : Bool := τ p₀
  have hτ_S : ∀ y ∈ S, τ y = b₀ := fun y hy ↦
    eq_on_of_isPreconnected_of_isOpen_fiber hSV₀ hS_conn.isPreconnected hτ_open hp₀S hy
  let V : Set E := {x ∈ V₀ | τ x = b₀}
  have hV_open : IsOpen V := hτ_open b₀
  have hSV : S ⊆ V := fun y hy ↦ ⟨hSV₀ hy, hτ_S y hy⟩
  have hVO : V ⊆ O := fun _ hx ↦ hx.1.1
  have hV_eq : {x ∈ V | f x = c} = S :=
    Subset.antisymm (fun x ⟨hxV, hfx⟩ ↦ hV₀_eq ▸ ⟨hxV.1, hfx⟩) fun y hy ↦
      ⟨hSV hy, (connectedComponentIn_subset Z p₀ hy).2⟩
  have hsign : (∀ x ∈ V, x ∈ Ω ↔ f x < c) ∨ (∀ x ∈ V, x ∈ Ω ↔ c < f x) := by
    rcases Bool.eq_or_eq_not b₀ b_inf with hb0 | hb0
    · left; intro x ⟨_, hxτ⟩
      have hτx : (if f x < c then !(σ x) else σ x) = b_inf := hxτ.trans hb0
      refine ⟨fun ⟨_, hxσ⟩ ↦ by_contra fun hnl ↦ ?_, fun hlt ↦ ?_⟩
      · rw [ite_eq_right hnl] at hτx; exact Bool.not_ne_self b_inf (hxσ.symm.trans hτx)
      · rw [ite_eq_left hlt] at hτx
        exact ⟨fun hxS ↦ hlt.ne ((hV₀_eq ▸ hxS).2), by rw [← hτx, Bool.not_not]⟩
    · right; intro x ⟨hxV₀, hxτ⟩
      have hτx : (if f x < c then !(σ x) else σ x) = !b_inf := hxτ.trans hb0
      refine ⟨fun ⟨hxSc, hxσ⟩ ↦ ?_, fun hgt ↦ ?_⟩
      · rcases lt_or_gt_of_ne (fun hfc ↦ hxSc (hV₀_eq ▸ ⟨hxV₀, hfc⟩)) with hlt | hgt
        · rw [ite_eq_left hlt, hxσ, Bool.not_not] at hτx
          exact (Bool.not_ne_self b_inf hτx.symm).elim
        · exact hgt
      · rw [ite_eq_right (not_lt_of_gt hgt)] at hτx
        exact ⟨fun hxS ↦ hgt.ne' ((hV₀_eq ▸ hxS).2), hτx⟩
  have hS_cl : ∀ y ∈ S, y ∈ closure Ω ∧ y ∈ closure Ω' := fun y hyS ↦
    subset_closure_of_uniform_side hO hV_open hr hf hreg hSV
      (fun z hz ↦ (connectedComponentIn_subset Z p₀ hz).1)
      (fun z hz ↦ (connectedComponentIn_subset Z p₀ hz).2) hV_eq hΩ_union hsign hyS
  have hΩ_ne : Ω.Nonempty := closure_nonempty_iff.1 ⟨p₀, (hS_cl p₀ hp₀S).1⟩
  have hΩ'_compl : Ω'ᶜ = Ω ∪ S := by
    ext x
    by_cases hxS : x ∈ S
    · exact iff_of_true (fun hx' ↦ hx'.1 hxS) (Or.inr hxS)
    · have hor : x ∈ Ω ∨ x ∈ Ω' := (Set.ext_iff.1 hΩ_union x).2 hxS
      exact ⟨fun hxnot ↦ Or.inl (hor.resolve_right hxnot),
        fun h ↦ h.elim (fun hxΩ ↦ disjoint_left.1 hΩ_disj hxΩ) fun hxS' ↦ (hxS hxS').elim⟩
  have hclΩ : closure Ω = Ω ∪ S := by
    refine Subset.antisymm ?_ (union_subset subset_closure fun y hy ↦ (hS_cl y hy).1)
    rw [← hΩ'_compl]
    exact hΩ'_open.isClosed_compl.closure_subset_iff.2 (hΩ'_compl ▸ subset_union_left)
  have hclΩ_compl : (closure Ω)ᶜ = Ω' := by rw [hclΩ, ← hΩ'_compl, compl_compl]
  have hfrΩ : frontier Ω = S := by
    rw [frontier, hclΩ, hΩ_open.interior_eq]
    ext x; simp only [Set.mem_sdiff, mem_union]
    exact ⟨fun ⟨h, hxnot⟩ ↦ h.resolve_left hxnot, fun hxS ↦ ⟨Or.inr hxS, fun hxΩ ↦ hxΩ.1 hxS⟩⟩
  refine ⟨Ω, V, hΩ_open, hΩ_ne, hΩ_bdd, hfrΩ, hclΩ, ?_, ?_, ?_,
    hV_open, hSV, hVO, hV_eq, hsign⟩
  · rw [hclΩ_compl]; exact hΩ'_open
  · rw [hclΩ_compl]; exact hΩ_disj
  · rw [hclΩ_compl]; exact hΩ_union

/-! ### 4. Support-hyperplane tangency and opposite directional derivatives -/

private theorem ker_eq_and_mul_lt_zero_of_neg_imp_nonneg
    {α β : E →ₗ[ℝ] ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hsign : ∀ u : E, α u < 0 → 0 ≤ β u) :
    LinearMap.ker α = LinearMap.ker β ∧ ∀ v : E, β v ≠ 0 → α v * β v < 0 := by
  have hex_α : ∃ u : E, α u ≠ 0 := by contrapose! hα; ext v; exact hα v
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : E, α u₀ < 0 := by
    obtain ⟨u, hu⟩ := hex_α
    exact (lt_or_gt_of_ne hu).elim (fun h ↦ ⟨u, h⟩) fun h ↦ ⟨-u, by rw [map_neg]; linarith⟩
  have hker_le : LinearMap.ker α ≤ LinearMap.ker β := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    by_contra hβw
    let s : ℝ := -(β u₀ + 1) / β w
    have hα_comb : α (u₀ + s • w) < 0 := by
      rw [map_add, map_smul, smul_eq_mul, hw, mul_zero, add_zero]; exact hu₀
    have hβ_comb : 0 ≤ β (u₀ + s • w) := hsign _ hα_comb
    rw [map_add, map_smul, smul_eq_mul] at hβ_comb
    have hs : s * β w = -(β u₀ + 1) := div_mul_cancel₀ _ hβw
    linarith
  have hex_β : ∃ y : E, β y ≠ 0 := by contrapose! hβ; ext v; exact hβ v
  obtain ⟨y, hyβ⟩ := hex_β
  have hyα : α y ≠ 0 := fun h0 ↦ hyβ (hker_le h0)
  have hprop : ∀ x : E, β x = (β y / α y) * α x := fun x ↦ by
    have hz : x - (α x / α y) • y ∈ LinearMap.ker α := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hyα, sub_self]
    have hβz : β (x - (α x / α y) • y) = 0 := hker_le hz
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hβz
    rw [hβz]; ring
  have hratio_neg : β y / α y < 0 := by
    have hβu₀_ne : β u₀ ≠ 0 := by
      rw [hprop u₀]; exact mul_ne_zero (div_ne_zero hyβ hyα) hu₀.ne
    have hβu₀_pos : 0 < β u₀ := lt_of_le_of_ne (hsign u₀ hu₀) hβu₀_ne.symm
    rw [hprop u₀] at hβu₀_pos
    exact neg_of_mul_pos_left hβu₀_pos hu₀.le
  refine ⟨le_antisymm hker_le fun x hx ↦ ?_, fun v hv ↦ ?_⟩
  · rw [LinearMap.mem_ker] at hx ⊢
    exact (mul_eq_zero.1 ((hprop x).symm.trans hx)).resolve_left hratio_neg.ne
  · have hαv_ne : α v ≠ 0 := fun h0 ↦ hv (by rw [hprop v, h0, mul_zero])
    calc α v * β v = (β y / α y) * (α v) ^ 2 := by rw [hprop v]; ring
      _ < 0 := mul_neg_of_neg_of_pos hratio_neg (sq_pos_of_ne_zero hαv_ne)

private theorem not_isExtrOn_closure_of_mem_isOpen
    {Ω : Set E} (hΩ_open : IsOpen Ω) {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {q : E} (hqΩ : q ∈ Ω) :
    ¬ IsMinOn ℓ (closure Ω) q ∧ ¬ IsMaxOn ℓ (closure Ω) q := by
  have hex_w₀ : ∃ w₀ : E, ℓ w₀ ≠ 0 := by contrapose! hℓ; ext u; exact hℓ u
  obtain ⟨w₀, hw₀⟩ := hex_w₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hΩ_open q hqΩ
  let t : ℝ := δ / (2 * (‖w₀‖ + 1))
  have ht_pos : 0 < t := div_pos hδ (by positivity)
  have htw_lt : ‖t • w₀‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have h1 : ‖w₀‖ < 2 * (‖w₀‖ + 1) := by linarith [norm_nonneg w₀]
    calc δ / (2 * (‖w₀‖ + 1)) * ‖w₀‖ < δ / (2 * (‖w₀‖ + 1)) * (2 * (‖w₀‖ + 1)) :=
          mul_lt_mul_of_pos_left h1 ht_pos
      _ = δ := div_mul_cancel₀ δ (by positivity)
  have hplus_cl : q + t • w₀ ∈ closure Ω := subset_closure <| hball <| by
    simpa only [Metric.mem_ball, dist_self_add_left] using htw_lt
  have hminus_cl : q - t • w₀ ∈ closure Ω := subset_closure <| hball <| by
    simpa only [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg] using htw_lt
  refine ⟨fun hqmin ↦ ?_, fun hqmax ↦ ?_⟩
  · have h1 : ℓ q ≤ ℓ (q + t • w₀) := hqmin hplus_cl
    have h2 : ℓ q ≤ ℓ (q - t • w₀) := hqmin hminus_cl
    rw [map_add, map_smul, smul_eq_mul] at h1
    rw [map_sub, map_smul, smul_eq_mul] at h2
    exact (mul_ne_zero ht_pos.ne' hw₀) (by linarith)
  · have h1 : ℓ (q + t • w₀) ≤ ℓ q := hqmax hplus_cl
    have h2 : ℓ (q - t • w₀) ≤ ℓ q := hqmax hminus_cl
    rw [map_add, map_smul, smul_eq_mul] at h1
    rw [map_sub, map_smul, smul_eq_mul] at h2
    exact (mul_ne_zero ht_pos.ne' hw₀) (by linarith)

/-- **Support-hyperplane tangency and opposite directional derivatives.** Under the hypotheses of
`Manifold.exists_bounded_open_frontier_eq_connectedComponentIn`, let `ℓ : E →L[ℝ] ℝ` be a nonzero
continuous linear functional, let `p_min, p_max ∈ S` minimize and maximize `ℓ` on
`S = connectedComponentIn {y ∈ O | f y = c} p₀`, and let `v : E` satisfy `ℓ v ≠ 0`. Then the
tangent hyperplanes `ker (fderiv ℝ f p_min)` and `ker (fderiv ℝ f p_max)` both coincide with
`ker ℓ`, and the directional derivatives `fderiv ℝ f p_min v` and `fderiv ℝ f p_max v` have
strictly opposite signs. -/
theorem fderiv_ker_eq_and_mul_lt_zero_of_isMinOn_isMaxOn_connectedComponentIn
    [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E) {O : Set E} (hO : IsOpen O)
    {r : ℕ∞ω} (hr : 1 ≤ r) {f : E → ℝ} {c : ℝ} (hf : ContDiffOn ℝ r f O)
    (hZc : IsCompact {y ∈ O | f y = c}) (hreg : ∀ y ∈ O, f y = c → fderiv ℝ f y ≠ 0)
    {p₀ : E} (hp₀ : p₀ ∈ {y ∈ O | f y = c}) {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p_min p_max : E}
    (hp_min : p_min ∈ connectedComponentIn {y ∈ O | f y = c} p₀)
    (hmin : IsMinOn ℓ (connectedComponentIn {y ∈ O | f y = c} p₀) p_min)
    (hp_max : p_max ∈ connectedComponentIn {y ∈ O | f y = c} p₀)
    (hmax : IsMaxOn ℓ (connectedComponentIn {y ∈ O | f y = c} p₀) p_max)
    {v : E} (hv : ℓ v ≠ 0) :
    LinearMap.ker (fderiv ℝ f p_min).toLinearMap = LinearMap.ker ℓ.toLinearMap ∧
      LinearMap.ker (fderiv ℝ f p_max).toLinearMap = LinearMap.ker ℓ.toLinearMap ∧
      (fderiv ℝ f p_min v) * (fderiv ℝ f p_max v) < 0 := by
  set Z : Set E := {y ∈ O | f y = c}
  set S : Set E := connectedComponentIn Z p₀
  obtain ⟨Ω, V, hΩ_open, -, hΩ_bdd, -, hclΩ, -, -, -, hV_open, hSV, -, -, hsign⟩ :=
    exists_bounded_open_frontier_eq_connectedComponentIn hdim hO hr hf hZc hreg hp₀
  have hcl_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hcl_ne : (closure Ω).Nonempty := ⟨p_min, hclΩ ▸ Or.inr hp_min⟩
  have hℓ_lin_ne : ℓ.toLinearMap ≠ 0 :=
    fun h0 ↦ hℓ (ContinuousLinearMap.ext fun u ↦ LinearMap.congr_fun h0 u)
  obtain ⟨q_min, hq_min_cl, hq_min⟩ := hcl_comp.exists_isMinOn hcl_ne ℓ.continuous.continuousOn
  obtain ⟨q_max, hq_max_cl, hq_max⟩ := hcl_comp.exists_isMaxOn hcl_ne ℓ.continuous.continuousOn
  have hq_min_S : q_min ∈ S :=
    (hclΩ ▸ hq_min_cl).resolve_left fun hqΩ ↦ (not_isExtrOn_closure_of_mem_isOpen hΩ_open hℓ hqΩ).1
      hq_min
  have hq_max_S : q_max ∈ S :=
    (hclΩ ▸ hq_max_cl).resolve_left fun hqΩ ↦ (not_isExtrOn_closure_of_mem_isOpen hΩ_open hℓ hqΩ).2
      hq_max
  have hΩ_bounds : ∀ x ∈ Ω, ℓ p_min ≤ ℓ x ∧ ℓ x ≤ ℓ p_max := fun x hxΩ ↦
    ⟨(hmin hq_min_S).trans (hq_min (subset_closure hxΩ)),
      (hq_max (subset_closure hxΩ)).trans (hmax hq_max_S)⟩
  have hp_min_Z : p_min ∈ Z := connectedComponentIn_subset Z p₀ hp_min
  have hp_max_Z : p_max ∈ Z := connectedComponentIn_subset Z p₀ hp_max
  have hf_min_ne : (fderiv ℝ f p_min).toLinearMap ≠ 0 :=
    fun h0 ↦ hreg p_min hp_min_Z.1 hp_min_Z.2
      (ContinuousLinearMap.ext fun u ↦ LinearMap.congr_fun h0 u)
  have hf_max_ne : (fderiv ℝ f p_max).toLinearMap ≠ 0 :=
    fun h0 ↦ hreg p_max hp_max_Z.1 hp_max_Z.2
      (ContinuousLinearMap.ext fun u ↦ LinearMap.congr_fun h0 u)
  rcases hsign with hsub | hsup
  · have hmin_imp : ∀ u : E, (fderiv ℝ f p_min).toLinearMap u < 0 → 0 ≤ ℓ.toLinearMap u := by
      intro u hu
      obtain ⟨t, ht_pos, htV, hflt⟩ :=
        exists_pos_mem_and_lt_of_fderiv_neg hO hV_open hr hf hp_min_Z.1 (hSV hp_min) hu
      have hle := (hΩ_bounds _ ((hsub _ htV).2 (hp_min_Z.2 ▸ hflt))).1
      rw [map_add, map_smul, smul_eq_mul] at hle
      have hprod : 0 ≤ t * ℓ u := by linarith
      exact nonneg_of_mul_nonneg_right hprod ht_pos
    have hmax_imp : ∀ u : E, (fderiv ℝ f p_max).toLinearMap u < 0 → 0 ≤ (-ℓ.toLinearMap) u := by
      intro u hu
      obtain ⟨t, ht_pos, htV, hflt⟩ :=
        exists_pos_mem_and_lt_of_fderiv_neg hO hV_open hr hf hp_max_Z.1 (hSV hp_max) hu
      have hle := (hΩ_bounds _ ((hsub _ htV).2 (hp_max_Z.2 ▸ hflt))).2
      rw [map_add, map_smul, smul_eq_mul] at hle
      have hlu : ℓ u ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) ht_pos
      simpa only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, Left.nonneg_neg_iff] using hlu
    obtain ⟨hker_min, hprod_min⟩ :=
      ker_eq_and_mul_lt_zero_of_neg_imp_nonneg hf_min_ne hℓ_lin_ne hmin_imp
    obtain ⟨hker_max, hprod_max⟩ :=
      ker_eq_and_mul_lt_zero_of_neg_imp_nonneg hf_max_ne (neg_ne_zero.2 hℓ_lin_ne) hmax_imp
    rw [LinearMap.ker_neg] at hker_max
    have hm1 : fderiv ℝ f p_min v * ℓ v < 0 := hprod_min v hv
    have hm2 : fderiv ℝ f p_max v * (-ℓ v) < 0 := hprod_max v (neg_ne_zero.2 hv)
    have hsq : (fderiv ℝ f p_min v * fderiv ℝ f p_max v) * (ℓ v) ^ 2 < 0 := by
      calc (fderiv ℝ f p_min v * fderiv ℝ f p_max v) * (ℓ v) ^ 2
          = (fderiv ℝ f p_min v * ℓ v) * (-(fderiv ℝ f p_max v * (-ℓ v))) := by ring
        _ < 0 := mul_neg_of_neg_of_pos hm1 (neg_pos.2 hm2)
    exact ⟨hker_min, hker_max, neg_of_mul_neg_left hsq (sq_nonneg (ℓ v))⟩
  · have hmin_imp : ∀ u : E, (-(fderiv ℝ f p_min).toLinearMap) u < 0 → 0 ≤ ℓ.toLinearMap u := by
      intro u hu
      have hu' : 0 < fderiv ℝ f p_min u := by
        simpa only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, Left.neg_neg_iff] using hu
      obtain ⟨t, ht_pos, htV, hfgt⟩ :=
        exists_pos_mem_and_lt_of_fderiv_pos hO hV_open hr hf hp_min_Z.1 (hSV hp_min) hu'
      have hle := (hΩ_bounds _ ((hsup _ htV).2 (hp_min_Z.2 ▸ hfgt))).1
      rw [map_add, map_smul, smul_eq_mul] at hle
      have hprod : 0 ≤ t * ℓ u := by linarith
      exact nonneg_of_mul_nonneg_right hprod ht_pos
    have hmax_imp :
        ∀ u : E, (-(fderiv ℝ f p_max).toLinearMap) u < 0 → 0 ≤ (-ℓ.toLinearMap) u := by
      intro u hu
      have hu' : 0 < fderiv ℝ f p_max u := by
        simpa only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, Left.neg_neg_iff] using hu
      obtain ⟨t, ht_pos, htV, hfgt⟩ :=
        exists_pos_mem_and_lt_of_fderiv_pos hO hV_open hr hf hp_max_Z.1 (hSV hp_max) hu'
      have hle := (hΩ_bounds _ ((hsup _ htV).2 (hp_max_Z.2 ▸ hfgt))).2
      rw [map_add, map_smul, smul_eq_mul] at hle
      have hlu : ℓ u ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) ht_pos
      simpa only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, Left.nonneg_neg_iff] using hlu
    obtain ⟨hker_min, hprod_min⟩ :=
      ker_eq_and_mul_lt_zero_of_neg_imp_nonneg (neg_ne_zero.2 hf_min_ne) hℓ_lin_ne hmin_imp
    obtain ⟨hker_max, hprod_max⟩ :=
      ker_eq_and_mul_lt_zero_of_neg_imp_nonneg (neg_ne_zero.2 hf_max_ne) (neg_ne_zero.2 hℓ_lin_ne)
        hmax_imp
    rw [LinearMap.ker_neg] at hker_min hker_max
    rw [LinearMap.ker_neg] at hker_max
    have hm1 : (-fderiv ℝ f p_min v) * ℓ v < 0 := hprod_min v hv
    have hm2 : (-fderiv ℝ f p_max v) * (-ℓ v) < 0 := hprod_max v (neg_ne_zero.2 hv)
    have hsq : (fderiv ℝ f p_min v * fderiv ℝ f p_max v) * (ℓ v) ^ 2 < 0 := by
      calc (fderiv ℝ f p_min v * fderiv ℝ f p_max v) * (ℓ v) ^ 2
          = (-( (-fderiv ℝ f p_min v) * ℓ v )) * ((-fderiv ℝ f p_max v) * (-ℓ v)) := by ring
        _ < 0 := mul_neg_of_pos_of_neg (neg_pos.2 hm1) hm2
    exact ⟨hker_min, hker_max, neg_of_mul_neg_left hsq (sq_nonneg (ℓ v))⟩

end Separation

/-! ### 5. Concrete benchmarks and dimension-`1` sharpness -/

section Witnesses

/-- **Positive benchmark in `ℝ³`.** The unit sphere
`S² = {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ^ 2 - 1 = 0}` is a nonempty, connected, compact,
`2`-dimensional `C^∞` embedded submanifold of `EuclideanSpace ℝ (Fin 3)` bounding a nonempty
bounded open region `Ω`, and at the antipodal `e₀`-support points `-e₀` and `e₀` the defining
function `x ↦ ‖x‖ ^ 2 - 1` has `e₀`-directional derivatives of strictly opposite sign. -/
theorem isEmbeddedSubmanifold_and_frontier_sphere_three :
    let E₃ := EuclideanSpace ℝ (Fin 3)
    let f : E₃ → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
    let S : Set E₃ := {x : E₃ | f x = 0}
    let e₀ : E₃ := EuclideanSpace.single 0 1
    S.Nonempty ∧ IsConnected S ∧ IsCompact S ∧
      IsEmbeddedSubmanifold 𝓘(ℝ, E₃) ∞ 2 S ∧
      (∃ Ω : Set E₃, IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ frontier Ω = S) ∧
      (fderiv ℝ f (-e₀) e₀) * (fderiv ℝ f e₀ e₀) < 0 := by
  intro E₃ f S e₀
  have hS_eq : S = Metric.sphere (0 : E₃) 1 := by
    ext x
    simp only [S, f, mem_ofPred_eq, sub_eq_zero, sq_eq_one_iff, Metric.mem_sphere, dist_zero_right]
    exact ⟨fun h ↦ h.resolve_right (by linarith [norm_nonneg x]), fun h ↦ Or.inl h⟩
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have he₀_S : e₀ ∈ S := by rw [hS_eq, Metric.mem_sphere, dist_zero_right, he₀_norm]
  have hne_e₀ : -e₀ ∈ S := by rw [hS_eq, Metric.mem_sphere, dist_zero_right, norm_neg, he₀_norm]
  have hdim3 : Module.finrank ℝ E₃ = 3 := finrank_euclideanSpace_fin
  have hrank : 1 < Module.rank ℝ E₃ := by
    rw [← Module.finrank_eq_rank ℝ E₃, hdim3]
    norm_num
  have hS_conn : IsConnected S := by
    rw [hS_eq]
    exact isConnected_sphere hrank 0 zero_le_one
  have hS_comp : IsCompact S := by
    rw [hS_eq]
    exact isCompact_sphere 0 1
  have hf_smooth : ContDiffOn ℝ ∞ f Set.univ :=
    ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn
  have hf_fderiv : ∀ x : E₃, fderiv ℝ f x = 2 • innerSL ℝ x := fun x ↦
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1).fderiv
  have hreg : ∀ y ∈ (Set.univ : Set E₃), f y = 0 → fderiv ℝ f y ≠ 0 := by
    intro y _ hfy h0
    have hy_norm : ‖y‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using (hS_eq ▸ hfy : y ∈ Metric.sphere 0 1)
    have happ := DFunLike.congr_fun h0 y
    rw [hf_fderiv y, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, hy_norm] at happ
    norm_num at happ
  have hS_univ : {y ∈ (Set.univ : Set E₃) | f y = 0} = S := by ext x; simp [S]
  have he₀_univ : e₀ ∈ {y ∈ (Set.univ : Set E₃) | f y = 0} := hS_univ.symm ▸ he₀_S
  have hS_comp_in : connectedComponentIn {y ∈ (Set.univ : Set E₃) | f y = 0} e₀ = S := by
    rw [hS_univ]
    exact hS_conn.isPreconnected.connectedComponentIn he₀_S
  have h1_inf : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hS_emb : IsEmbeddedSubmanifold 𝓘(ℝ, E₃) ∞ 2 S := by
    have h := isEmbeddedSubmanifold_setOf_mem_and_eq_of_fderiv_ne_zero
      (by omega : 1 ≤ Module.finrank ℝ E₃) isOpen_univ h1_inf hf_smooth hreg
    simpa only [hdim3, hS_univ] using h
  obtain ⟨Ω, -, hΩ_open, hΩ_ne, hΩ_bdd, hfrΩ, -⟩ :=
    exists_bounded_open_frontier_eq_connectedComponentIn
      (by omega : 2 ≤ Module.finrank ℝ E₃) isOpen_univ h1_inf hf_smooth
      (hS_univ.symm ▸ hS_comp) hreg he₀_univ
  rw [hS_comp_in] at hfrΩ
  let ℓ : E₃ →L[ℝ] ℝ := innerSL ℝ e₀
  have hℓe₀ : ℓ e₀ = 1 := by
    simp [ℓ, innerSL_apply_apply, he₀_norm]
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ one_ne_zero (hℓe₀.symm.trans (DFunLike.congr_fun h0 e₀))
  have hmin : IsMinOn ℓ S (-e₀) := by
    intro x hx
    have hx_norm : ‖x‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using (hS_eq ▸ hx : x ∈ Metric.sphere 0 1)
    have hcs : |⟪e₀, x⟫| ≤ 1 := by
      calc |⟪e₀, x⟫| ≤ ‖e₀‖ * ‖x‖ := abs_real_inner_le_norm e₀ x
        _ = 1 := by rw [he₀_norm, hx_norm, mul_one]
    change ℓ (-e₀) ≤ ℓ x
    rw [map_neg, hℓe₀]
    exact neg_le_of_abs_le hcs
  have hmax : IsMaxOn ℓ S e₀ := by
    intro x hx
    have hx_norm : ‖x‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using (hS_eq ▸ hx : x ∈ Metric.sphere 0 1)
    have hcs : |⟪e₀, x⟫| ≤ 1 := by
      calc |⟪e₀, x⟫| ≤ ‖e₀‖ * ‖x‖ := abs_real_inner_le_norm e₀ x
        _ = 1 := by rw [he₀_norm, hx_norm, mul_one]
    change ℓ x ≤ ℓ e₀
    rw [hℓe₀]
    exact le_of_abs_le hcs
  obtain ⟨-, -, hmul⟩ :=
    fderiv_ker_eq_and_mul_lt_zero_of_isMinOn_isMaxOn_connectedComponentIn
      (by omega : 2 ≤ Module.finrank ℝ E₃) isOpen_univ h1_inf hf_smooth
      (hS_univ.symm ▸ hS_comp) hreg he₀_univ hℓ_ne
      (hS_comp_in.symm ▸ hne_e₀) (hS_comp_in.symm ▸ hmin)
      (hS_comp_in.symm ▸ he₀_S) (hS_comp_in.symm ▸ hmax)
      (by rw [hℓe₀]; exact one_ne_zero)
  exact ⟨⟨e₀, he₀_S⟩, hS_conn, hS_comp, hS_emb, ⟨Ω, hΩ_open, hΩ_ne, hΩ_bdd, hfrΩ⟩, hmul⟩

/-- **Dimension-sharpness counterexample in `ℝ` (`finrank ℝ ℝ = 1 < 2`).** For the smooth function
`f : ℝ → ℝ := fun x ↦ x ^ 2 - 1` on `Set.univ`, the level set `{x | f x = 0} = {-1, 1}` is compact
and everywhere regular with `connectedComponentIn {x | f x = 0} 1 = {1}`, yet no bounded open set
`Ω : Set ℝ` satisfies `frontier Ω = {1}`. -/
theorem not_exists_bounded_open_frontier_connectedComponentIn_sq_sub_one :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 - 1
    let Z : Set ℝ := {x : ℝ | f x = 0}
    ContDiffOn ℝ ∞ f Set.univ ∧
      Z = {-1, 1} ∧
      IsCompact Z ∧
      (∀ x : ℝ, f x = 0 → fderiv ℝ f x ≠ 0) ∧
      connectedComponentIn Z 1 = {1} ∧
      ¬ ∃ Ω : Set ℝ, IsOpen Ω ∧ Bornology.IsBounded Ω ∧
        frontier Ω = connectedComponentIn Z 1 := by
  intro f Z
  have hZ_eq : Z = {-1, 1} := by
    ext x
    simp only [Z, f, mem_ofPred_eq, sub_eq_zero, sq_eq_one_iff, mem_insert_iff, mem_singleton_iff]
    tauto
  have hZ_comp : IsCompact Z := by
    rw [hZ_eq]
    exact (Set.finite_singleton (1 : ℝ) |>.insert (-1)).isCompact
  have hf_smooth : ContDiffOn ℝ ∞ f Set.univ :=
    ((contDiff_id.pow 2).sub contDiff_const).contDiffOn
  have hreg : ∀ x : ℝ, f x = 0 → fderiv ℝ f x ≠ 0 := by
    intro x hfx h0
    have hx : x = -1 ∨ x = 1 := by
      simpa only [mem_insert_iff, mem_singleton_iff] using (Set.ext_iff.1 hZ_eq x).1 hfx
    have hderiv : HasDerivAt f (2 * x) x := by
      simpa [f, pow_one] using ((hasDerivAt_id x).pow 2).sub_const (1 : ℝ)
    have happ : (fderiv ℝ f x) 1 = 0 := by rw [h0]; simp
    rw [hderiv.hasFDerivAt.fderiv] at happ
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at happ
    rcases hx with rfl | rfl <;> norm_num at happ
  have h1Z : (1 : ℝ) ∈ Z := by rw [hZ_eq]; simp
  have hcomp_eq : connectedComponentIn Z 1 = {1} := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (singleton_subset_iff.2 (mem_connectedComponentIn h1Z))
    have hxZ : x = -1 ∨ x = 1 := by
      simpa only [hZ_eq, mem_insert_iff, mem_singleton_iff] using connectedComponentIn_subset Z 1 hx
    rcases hxZ with rfl | rfl
    · have hord : OrdConnected (connectedComponentIn Z 1) :=
        isPreconnected_iff_ordConnected.1 isPreconnected_connectedComponentIn
      have h0mem : (0 : ℝ) ∈ connectedComponentIn Z 1 :=
        hord.out hx (mem_connectedComponentIn h1Z) ⟨by norm_num, by norm_num⟩
      have h0Z : (0 : ℝ) = -1 ∨ (0 : ℝ) = 1 := by
        simpa only [hZ_eq, mem_insert_iff, mem_singleton_iff] using
          connectedComponentIn_subset Z 1 h0mem
      rcases h0Z with h | h <;> norm_num at h
    · exact mem_singleton 1
  refine ⟨hf_smooth, hZ_eq, hZ_comp, hreg, hcomp_eq, ?_⟩
  rw [hcomp_eq]
  rintro ⟨Ω, hΩ_open, hΩ_bdd, hfr⟩
  have h1_fr : (1 : ℝ) ∈ frontier Ω := hfr ▸ mem_singleton 1
  have h1_cl : (1 : ℝ) ∈ closure Ω := h1_fr.1
  have h1_notΩ : (1 : ℝ) ∉ Ω := by
    rw [← hΩ_open.interior_eq]
    exact h1_fr.2
  obtain ⟨x₀, hx₀⟩ := closure_nonempty_iff.1 ⟨1, h1_cl⟩
  have hΩ_ne : Ω.Nonempty := ⟨x₀, hx₀⟩
  have hinf_cl : sInf Ω ∈ closure Ω := csInf_mem_closure hΩ_ne hΩ_bdd.bddBelow
  have hinf_notΩ : sInf Ω ∉ Ω := by
    intro hmem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ_open (sInf Ω) hmem
    have hsub_mem : sInf Ω - ε / 2 ∈ Ω := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hε)]
      linarith
    linarith [csInf_le hΩ_bdd.bddBelow hsub_mem]
  have hinf_eq : sInf Ω = 1 := by
    have hmem_fr : sInf Ω ∈ frontier Ω := ⟨hinf_cl, by rwa [hΩ_open.interior_eq]⟩
    rwa [hfr, mem_singleton_iff] at hmem_fr
  have hsup_cl : sSup Ω ∈ closure Ω := csSup_mem_closure hΩ_ne hΩ_bdd.bddAbove
  have hsup_notΩ : sSup Ω ∉ Ω := by
    intro hmem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ_open (sSup Ω) hmem
    have hadd_mem : sSup Ω + ε / 2 ∈ Ω := hball <| by
      rw [Metric.mem_ball, dist_self_add_left, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    linarith [le_csSup hΩ_bdd.bddAbove hadd_mem]
  have hsup_eq : sSup Ω = 1 := by
    have hmem_fr : sSup Ω ∈ frontier Ω := ⟨hsup_cl, by rwa [hΩ_open.interior_eq]⟩
    rwa [hfr, mem_singleton_iff] at hmem_fr
  have hx₀_eq : x₀ = 1 :=
    le_antisymm (hsup_eq ▸ le_csSup hΩ_bdd.bddAbove hx₀) (hinf_eq ▸ csInf_le hΩ_bdd.bddBelow hx₀)
  exact h1_notΩ (hx₀_eq ▸ hx₀)

end Witnesses

end Manifold
