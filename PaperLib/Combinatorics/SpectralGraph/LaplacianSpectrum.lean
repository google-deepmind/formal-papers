/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import PaperLib.Combinatorics.SpectralGraph.HypercubeLaplacian
public import PaperLib.Combinatorics.SpectralGraph.ProductMatrix

import PaperLib.Combinatorics.SpectralGraph.LaplacianMoments

/-!
# Laplacian Eigenspaces, Multiplicity, Vertex Gluing, and Path Simplicity

This module develops the real eigenspace, characteristic-root spectrum multiset, and eigenvalue
multiplicity API for combinatorial graph Laplacians `SimpleGraph.lapMatrix`, together with
dimension-counting coordinate-vanishing lemmas, leaf-deletion eigenspace restriction, zero-anchored
eigenvector extension across vertex coalescence (`SimpleGraph.vertexGlue`) and cut vertices, and
the simplicity of the Laplacian spectrum on path graphs (`SimpleGraph.pathGraph` and
`SimpleGraph.IsFinitePathGraph`).

## Main declarations

- **Laplacian eigenspaces, spectrum multiset, and multiplicity**:
  `SimpleGraph.laplacianEigenspace`, `SimpleGraph.laplacianEigenspace_def`,
  `SimpleGraph.mem_laplacianEigenspace_iff`, `SimpleGraph.mem_laplacianEigenspace_iff_forall`,
  `SimpleGraph.Iso.mem_laplacianEigenspace_comp_iff`,
  `SimpleGraph.Iso.laplacianEigenspaceLinearEquiv`,
  `SimpleGraph.Iso.laplacianEigenspaceLinearEquiv_def`,
  `SimpleGraph.Iso.laplacianEigenspaceLinearEquiv_apply`,
  `SimpleGraph.Iso.laplacianEigenspaceLinearEquiv_symm_apply`, `SimpleGraph.laplacianSpectrum`,
  `SimpleGraph.laplacianSpectrum_def`, `SimpleGraph.card_laplacianSpectrum`,
  `SimpleGraph.Iso.laplacianSpectrum_eq`, `SimpleGraph.laplacianMultiplicity`,
  `SimpleGraph.laplacianMultiplicity_def`,
  `SimpleGraph.count_laplacianSpectrum_eq_laplacianMultiplicity`,
  `SimpleGraph.Iso.laplacianMultiplicity_eq`, `SimpleGraph.nonneg_of_mem_laplacianSpectrum`,
  `SimpleGraph.finrank_laplacianEigenspace_eq_laplacianMultiplicity`,
  `SimpleGraph.mem_laplacianSpectrum_iff_pos_laplacianMultiplicity`,
  `SimpleGraph.mem_laplacianSpectrum_iff_exists_eigenvector`,
  `SimpleGraph.laplacianMultiplicity_zero_eq_card_connectedComponent`,
  `SimpleGraph.Connected.laplacianMultiplicity_zero`.
- **Coordinate-vanishing subspace lemmas**:
  `SimpleGraph.exists_mem_laplacianEigenspace_ne_zero_vanishing`,
  `SimpleGraph.exists_mem_laplacianEigenspace_ne_zero_of_card_eq_sub_one`.
- **Leaf-deletion restriction and zero-anchored vertex gluing**:
  `SimpleGraph.eq_zero_of_mem_leaves_of_mem_laplacianEigenspace`,
  `SimpleGraph.induce_compl_singleton_mem_laplacianEigenspace_of_mem_leaves`,
  `SimpleGraph.eq_zero_and_induce_mem_laplacianEigenspace_of_mem_leaves`,
  `SimpleGraph.vertexGlue_mem_laplacianEigenspace_of_eq_zero`,
  `SimpleGraph.vertexGlue_inl_mem_laplacianEigenspace_of_eq_zero`,
  `SimpleGraph.extend_zero_mem_laplacianEigenspace_of_cutVertex`,
  `SimpleGraph.mem_laplacianEigenspace_of_union_inter_singleton`.
- **Path graph cosine eigenvectors, spectrum simplicity, and `IsFinitePathGraph`**:
  `SimpleGraph.pathLaplacianCosVec`, `SimpleGraph.pathLaplacianCosVec_def`,
  `SimpleGraph.pathLaplacianCosVec_apply`,
  `SimpleGraph.pathLaplacianCosVec_eq_smul_pathLaplacianBasis`,
  `SimpleGraph.pathLaplacianCosVec_ne_zero`,
  `SimpleGraph.lapMatrix_mulVec_pathLaplacianCosVec`,
  `SimpleGraph.pathLaplacianCosVec_mem_laplacianEigenspace`,
  `SimpleGraph.pathLaplacianEigenvalue_strictMono`,
  `SimpleGraph.pathLaplacianEigenvalue_lt_four`, `SimpleGraph.laplacianSpectrum_pathGraph`,
  `SimpleGraph.mem_laplacianSpectrum_pathGraph_iff`,
  `SimpleGraph.laplacianMultiplicity_pathGraph_pathLaplacianEigenvalue`,
  `SimpleGraph.laplacianMultiplicity_pathGraph_eq_one_of_mem_laplacianSpectrum`,
  `SimpleGraph.mem_laplacianEigenspace_pathGraph_iff_exists_smul`, `SimpleGraph.IsFinitePathGraph`,
  `SimpleGraph.isFinitePathGraph_def`, `SimpleGraph.isFinitePathGraph_pathGraph`,
  `SimpleGraph.Iso.isFinitePathGraph_iff`, `SimpleGraph.IsFinitePathGraph.isTree`,
  `SimpleGraph.IsFinitePathGraph.laplacianMultiplicity_eq_one_of_mem_laplacianSpectrum`,
  `SimpleGraph.IsFinitePathGraph.mem_Ico_zero_four_of_mem_laplacianSpectrum`.
- **Concrete non-vacuity and sharpness witnesses**:
  `SimpleGraph.laplacianMultiplicity_pathGraph_three_one`,
  `SimpleGraph.laplacianMultiplicity_pathGraph_three_three`,
  `SimpleGraph.laplacianMultiplicity_top_fin_three`,
  `SimpleGraph.not_isFinitePathGraph_top_fin_three`.

## References

* Vinayak Gupta, Gargi Lather, R. Balaji, *Trees with extremal Laplacian eigenvalue
  multiplicity*, arXiv:2507.15472 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

/-! ### 1. Laplacian Eigenspace, Spectrum Multiset, and Multiplicity -/

section EigenspaceAndSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real combinatorial Laplacian `μ`-eigenspace of a finite simple graph `G`, defined as the
kernel of `(G.lapMatrix ℝ).mulVecLin - μ • LinearMap.id` inside `V → ℝ`. -/
@[expose] noncomputable def laplacianEigenspace (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    Submodule ℝ (V → ℝ) :=
  LinearMap.ker ((G.lapMatrix ℝ).mulVecLin - μ • LinearMap.id)

/-- Definitional unfolding of `SimpleGraph.laplacianEigenspace`. -/
theorem laplacianEigenspace_def (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    G.laplacianEigenspace μ = LinearMap.ker ((G.lapMatrix ℝ).mulVecLin - μ • LinearMap.id) := rfl

/-- Membership in `G.laplacianEigenspace μ` is equivalent to the Laplacian eigenvector equation
`G.lapMatrix ℝ *ᵥ x = μ • x`. -/
@[simp, grind =]
theorem mem_laplacianEigenspace_iff {G : SimpleGraph V} [DecidableRel G.Adj] {μ : ℝ} {x : V → ℝ} :
    x ∈ G.laplacianEigenspace μ ↔ G.lapMatrix ℝ *ᵥ x = μ • x := by
  rw [laplacianEigenspace_def, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

/-- Coordinatewise characterization of membership in `G.laplacianEigenspace μ` in terms of vertex
degrees and neighbor sums. -/
theorem mem_laplacianEigenspace_iff_forall {G : SimpleGraph V} [DecidableRel G.Adj] {μ : ℝ}
    {x : V → ℝ} :
    x ∈ G.laplacianEigenspace μ ↔
      ∀ v : V, (G.degree v : ℝ) * x v - ∑ w ∈ G.neighborFinset v, x w = μ * x v := by
  rw [mem_laplacianEigenspace_iff, funext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [G.lapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]

private lemma Iso.lapMatrix_mulVec_comp {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (y : W → ℝ) (v : V) :
    (G.lapMatrix ℝ *ᵥ (y ∘ e)) v = (H.lapMatrix ℝ *ᵥ y) (e v) := by
  rw [G.lapMatrix_mulVec_apply, H.lapMatrix_mulVec_apply, e.degree_eq v]
  simp only [Function.comp_apply]
  congr 1
  refine Finset.sum_bij (fun u _ ↦ e u) ?_ ?_ ?_ ?_
  · intro u hu
    exact (H.mem_neighborFinset (e v) (e u)).mpr
      (e.map_rel_iff.mpr ((G.mem_neighborFinset v u).mp hu))
  · intro _ _ _ _ h
    exact e.injective h
  · intro w hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    exact (G.mem_neighborFinset v (e.symm w)).mpr
      (e.map_rel_iff.mp (by simpa [e.apply_symm_apply] using (H.mem_neighborFinset (e v) w).mp hw))
  · intro _ _
    rfl

/-- Precomposition with a graph isomorphism `e : G ≃g H` maps `H.laplacianEigenspace μ` onto
`G.laplacianEigenspace μ`. -/
theorem Iso.mem_laplacianEigenspace_comp_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) {μ : ℝ} {y : W → ℝ} :
    y ∘ e ∈ G.laplacianEigenspace μ ↔ y ∈ H.laplacianEigenspace μ := by
  rw [mem_laplacianEigenspace_iff, mem_laplacianEigenspace_iff, funext_iff, funext_iff]
  simp_rw [e.lapMatrix_mulVec_comp, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  exact ⟨fun h w ↦ by simpa [e.apply_symm_apply] using h (e.symm w), fun h v ↦ h (e v)⟩

/-- Linear equivalence `H.laplacianEigenspace μ ≃ₗ[ℝ] G.laplacianEigenspace μ` induced by
precomposing with a graph isomorphism `e : G ≃g H`. -/
@[expose] noncomputable def Iso.laplacianEigenspaceLinearEquiv {W : Type*} [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) (μ : ℝ) :
    H.laplacianEigenspace μ ≃ₗ[ℝ] G.laplacianEigenspace μ where
  toFun y := ⟨y.val ∘ e, e.mem_laplacianEigenspace_comp_iff.mpr y.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  invFun x := ⟨x.val ∘ e.symm, e.symm.mem_laplacianEigenspace_comp_iff.mpr x.property⟩
  left_inv y := Subtype.ext (funext fun w ↦ congrArg y.val (e.apply_symm_apply w))
  right_inv x := Subtype.ext (funext fun v ↦ congrArg x.val (e.symm_apply_apply v))

/-- Definitional unfolding of `SimpleGraph.Iso.laplacianEigenspaceLinearEquiv` as a function on
`V`. -/
theorem Iso.laplacianEigenspaceLinearEquiv_def {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (μ : ℝ) (y : H.laplacianEigenspace μ) :
    (e.laplacianEigenspaceLinearEquiv μ y : V → ℝ) = y.val ∘ e := rfl

/-- Coordinate evaluation of `SimpleGraph.Iso.laplacianEigenspaceLinearEquiv`. -/
@[simp, grind =]
theorem Iso.laplacianEigenspaceLinearEquiv_apply {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (μ : ℝ) (y : H.laplacianEigenspace μ) (v : V) :
    (e.laplacianEigenspaceLinearEquiv μ y : V → ℝ) v = y.val (e v) := rfl

/-- Coordinate evaluation of the inverse of `SimpleGraph.Iso.laplacianEigenspaceLinearEquiv`. -/
@[simp, grind =]
theorem Iso.laplacianEigenspaceLinearEquiv_symm_apply {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (μ : ℝ) (x : G.laplacianEigenspace μ) (w : W) :
    ((e.laplacianEigenspaceLinearEquiv μ).symm x : W → ℝ) w = x.val (e.symm w) := rfl

/-- The Laplacian spectrum multiset of a finite simple graph `G`, defined as the multiset of real
roots (counted with algebraic multiplicity) of `(G.lapMatrix ℝ).charpoly`. -/
@[expose] noncomputable def laplacianSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] :
    Multiset ℝ :=
  (G.lapMatrix ℝ).charpoly.roots

/-- Definitional unfolding of `SimpleGraph.laplacianSpectrum`. -/
theorem laplacianSpectrum_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.laplacianSpectrum = (G.lapMatrix ℝ).charpoly.roots := rfl

private lemma laplacianSpectrum_eq_map_eigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.laplacianSpectrum = Multiset.map (G.isHermitian_lapMatrix ℝ).eigenvalues Finset.univ.val := by
  simpa [laplacianSpectrum_def] using (G.isHermitian_lapMatrix ℝ).roots_charpoly_eq_eigenvalues

/-- The Laplacian spectrum multiset of `G` has cardinality `Fintype.card V` because
`G.lapMatrix ℝ` is real symmetric and splits over `ℝ`. -/
@[simp, grind =]
theorem card_laplacianSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.laplacianSpectrum.card = Fintype.card V := by
  rw [laplacianSpectrum_eq_map_eigenvalues, Multiset.card_map, Finset.card_val, Finset.card_univ]

/-- Isomorphic finite simple graphs have equal Laplacian spectrum multisets. -/
theorem Iso.laplacianSpectrum_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.laplacianSpectrum = H.laplacianSpectrum := by
  rw [laplacianSpectrum_def, laplacianSpectrum_def, e.charpoly_lapMatrix_eq]

/-- The multiplicity of a scalar `μ : ℝ` in the Laplacian spectrum of `G`. -/
@[expose] noncomputable def laplacianMultiplicity (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    ℕ :=
  G.laplacianSpectrum.count μ

/-- Definitional unfolding of `SimpleGraph.laplacianMultiplicity`. -/
theorem laplacianMultiplicity_def (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    G.laplacianMultiplicity μ = G.laplacianSpectrum.count μ := rfl

/-- Counting `μ` in `G.laplacianSpectrum` gives `G.laplacianMultiplicity μ`. -/
@[simp, grind =]
theorem count_laplacianSpectrum_eq_laplacianMultiplicity (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    G.laplacianSpectrum.count μ = G.laplacianMultiplicity μ := rfl

/-- Graph isomorphisms preserve Laplacian eigenvalue multiplicities. -/
theorem Iso.laplacianMultiplicity_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (μ : ℝ) :
    G.laplacianMultiplicity μ = H.laplacianMultiplicity μ := by
  rw [laplacianMultiplicity_def, laplacianMultiplicity_def, e.laplacianSpectrum_eq]

/-- Every eigenvalue in the Laplacian spectrum of a finite simple graph is nonnegative. -/
theorem nonneg_of_mem_laplacianSpectrum {G : SimpleGraph V} [DecidableRel G.Adj] {μ : ℝ}
    (hμ : μ ∈ G.laplacianSpectrum) : 0 ≤ μ := by
  rw [laplacianSpectrum_eq_map_eigenvalues, Multiset.mem_map] at hμ
  obtain ⟨i, -, rfl⟩ := hμ
  exact G.lapMatrix_eigenvalues_nonneg i

private lemma laplacianEigenspace_eq_span_of_orthonormalBasis {ι : Type*} [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (eig : ι → ℝ)
    (heig : ∀ i : ι, G.lapMatrix ℝ *ᵥ ⇑(b i) = eig i • ⇑(b i)) (μ : ℝ) :
    G.laplacianEigenspace μ =
      Submodule.span ℝ {x : V → ℝ | ∃ i : ι, eig i = μ ∧ ⇑(b i) = x} := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hLx : G.lapMatrix ℝ *ᵥ x = μ • x := mem_laplacianEigenspace_iff.mp hx
    let xL : EuclideanSpace ℝ V := WithLp.toLp 2 x
    have hcoeff : ∀ i : ι, eig i ≠ μ → ⟪b i, xL⟫_ℝ = 0 := fun i hne ↦ by
      have hinner : ⟪b i, xL⟫_ℝ = x ⬝ᵥ ⇑(b i) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        rfl
      have h1 : (G.lapMatrix ℝ *ᵥ x) ⬝ᵥ ⇑(b i) = eig i * (x ⬝ᵥ ⇑(b i)) := by
        rw [dotProduct_comm, ← (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm, heig i,
          dotProduct_smul, smul_eq_mul]
      have h2 : (μ • x) ⬝ᵥ ⇑(b i) = μ * (x ⬝ᵥ ⇑(b i)) := by
        rw [smul_dotProduct, smul_eq_mul]
      rw [hLx, h2] at h1
      rw [hinner]
      by_contra h0
      exact hne (mul_right_cancel₀ h0 h1.symm)
    have hrepr : x = ∑ i : ι, ⟪b i, xL⟫_ℝ • ⇑(b i) := by
      ext w
      have hsum := congrFun (congrArg WithLp.ofLp (b.sum_repr' xL).symm) w
      simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply] using hsum
    rw [hrepr]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : eig i = μ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [hcoeff i hi, zero_smul]
      exact Submodule.zero_mem _
  · rintro x ⟨i, hi, rfl⟩
    exact mem_laplacianEigenspace_iff.mpr (hi ▸ heig i)

private lemma finrank_laplacianEigenspace_eq_card_of_orthonormalBasis {ι : Type*} [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (eig : ι → ℝ)
    (heig : ∀ i : ι, G.lapMatrix ℝ *ᵥ ⇑(b i) = eig i • ⇑(b i)) (μ : ℝ) :
    Module.finrank ℝ (G.laplacianEigenspace μ) =
      (Finset.univ.filter fun i : ι ↦ eig i = μ).card := by
  classical
  rw [laplacianEigenspace_eq_span_of_orthonormalBasis G b eig heig μ]
  let v : {i : ι // eig i = μ} → V → ℝ := fun s ↦ ⇑(b s.val)
  have hrange : Set.range v = {x : V → ℝ | ∃ i : ι, eig i = μ ∧ ⇑(b i) = x} := by
    ext x
    simp [v]
  have hv_ortho : Orthonormal ℝ (fun s : {i : ι // eig i = μ} ↦ b s.val) :=
    b.orthonormal.comp Subtype.val Subtype.coe_injective
  have hv_li : LinearIndependent ℝ v :=
    hv_ortho.linearIndependent.map' (WithLp.linearEquiv 2 ℝ (V → ℝ)).toLinearMap
      (LinearEquiv.ker _)
  rw [← hrange, finrank_span_eq_card hv_li, Fintype.card_subtype]

/-- Geometric multiplicity equals algebraic multiplicity for the combinatorial graph Laplacian:
`Module.finrank ℝ (G.laplacianEigenspace μ) = G.laplacianMultiplicity μ`. -/
theorem finrank_laplacianEigenspace_eq_laplacianMultiplicity (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    Module.finrank ℝ (G.laplacianEigenspace μ) = G.laplacianMultiplicity μ := by
  let hH := G.isHermitian_lapMatrix ℝ
  rw [finrank_laplacianEigenspace_eq_card_of_orthonormalBasis G hH.eigenvectorBasis hH.eigenvalues
    hH.mulVec_eigenvectorBasis μ, laplacianMultiplicity_def, laplacianSpectrum_eq_map_eigenvalues,
    Multiset.count_map]
  simp only [Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- A real number `μ` belongs to `G.laplacianSpectrum` if and only if its Laplacian multiplicity is
strictly positive. -/
theorem mem_laplacianSpectrum_iff_pos_laplacianMultiplicity {G : SimpleGraph V} [DecidableRel G.Adj]
    {μ : ℝ} :
    μ ∈ G.laplacianSpectrum ↔ 0 < G.laplacianMultiplicity μ := by
  rw [laplacianMultiplicity_def, Multiset.count_pos]

/-- A real number `μ` belongs to `G.laplacianSpectrum` if and only if `G.laplacianEigenspace μ`
contains a nonzero eigenvector. -/
theorem mem_laplacianSpectrum_iff_exists_eigenvector {G : SimpleGraph V} [DecidableRel G.Adj]
    {μ : ℝ} :
    μ ∈ G.laplacianSpectrum ↔ ∃ x : V → ℝ, x ≠ 0 ∧ x ∈ G.laplacianEigenspace μ := by
  rw [mem_laplacianSpectrum_iff_pos_laplacianMultiplicity,
    ← G.finrank_laplacianEigenspace_eq_laplacianMultiplicity μ,
    Nat.pos_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero, ← ne_eq, Submodule.ne_bot_iff]
  exact ⟨fun ⟨x, hx, hne⟩ ↦ ⟨x, hne, hx⟩, fun ⟨x, hne, hx⟩ ↦ ⟨x, hx, hne⟩⟩

/-- The multiplicity of `0` in `G.laplacianSpectrum` equals the number of connected components of
`G`. -/
theorem laplacianMultiplicity_zero_eq_card_connectedComponent (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.laplacianMultiplicity 0 = Fintype.card G.ConnectedComponent := by
  have hker : G.laplacianEigenspace 0 = LinearMap.ker (G.lapMatrix ℝ).mulVecLin := by
    simp [laplacianEigenspace_def]
  rw [← G.finrank_laplacianEigenspace_eq_laplacianMultiplicity 0, hker,
    ← G.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix]

/-- Every connected finite simple graph has Laplacian eigenvalue `0` with multiplicity `1`. -/
theorem Connected.laplacianMultiplicity_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.laplacianMultiplicity 0 = 1 := by
  rw [G.laplacianMultiplicity_zero_eq_card_connectedComponent]
  obtain ⟨v₀⟩ := hG.nonempty
  refine Fintype.card_eq_one_iff.mpr ⟨G.connectedComponentMk v₀, fun c ↦ ?_⟩
  obtain ⟨u, rfl⟩ := c.exists_rep
  exact ConnectedComponent.eq.mpr (hG.preconnected u v₀)

end EigenspaceAndSpectrum

/-! ### 2. Coordinate-Vanishing Subspace Lemmas -/

section CoordinateVanishing

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If a vertex subset `Ω` has strictly fewer than `G.laplacianMultiplicity μ` vertices, there
exists a nonzero `μ`-eigenvector of `G.lapMatrix ℝ` vanishing on every vertex in `Ω`. -/
theorem exists_mem_laplacianEigenspace_ne_zero_vanishing {μ : ℝ} (Ω : Finset V)
    (hΩ : Ω.card < G.laplacianMultiplicity μ) :
    ∃ x ∈ G.laplacianEigenspace μ, x ≠ 0 ∧ ∀ v ∈ Ω, x v = 0 := by
  let res : G.laplacianEigenspace μ →ₗ[ℝ] (Ω → ℝ) :=
    { toFun := fun x w ↦ x.val w.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker res
  have hle : Module.finrank ℝ (LinearMap.range res) ≤ Ω.card := by
    refine (Submodule.finrank_le (LinearMap.range res)).trans_eq ?_
    rw [Module.finrank_pi, Fintype.card_coe]
  rw [G.finrank_laplacianEigenspace_eq_laplacianMultiplicity μ] at hrn
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker res) := by omega
  have hker_ne : LinearMap.ker res ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hker_pos
    exact hker_pos.ne' rfl
  obtain ⟨x, hx_ker, hx_ne⟩ := (Submodule.ne_bot_iff _).mp hker_ne
  refine ⟨x.val, x.property, fun h0 ↦ hx_ne (Subtype.ext h0), fun v hv ↦ ?_⟩
  exact congrFun (LinearMap.mem_ker.mp hx_ker) ⟨v, hv⟩

/-- If `μ ∈ G.laplacianSpectrum` and `Ω` has cardinality `G.laplacianMultiplicity μ - 1`, there
exists a nonzero `μ`-eigenvector of `G.lapMatrix ℝ` vanishing on all of `Ω`. -/
theorem exists_mem_laplacianEigenspace_ne_zero_of_card_eq_sub_one {μ : ℝ}
    (hμ : μ ∈ G.laplacianSpectrum) (Ω : Finset V)
    (hΩ : Ω.card = G.laplacianMultiplicity μ - 1) :
    ∃ x ∈ G.laplacianEigenspace μ, x ≠ 0 ∧ ∀ v ∈ Ω, x v = 0 := by
  have hpos : 0 < G.laplacianMultiplicity μ :=
    mem_laplacianSpectrum_iff_pos_laplacianMultiplicity.mp hμ
  exact exists_mem_laplacianEigenspace_ne_zero_vanishing Ω (by omega)

end CoordinateVanishing

/-! ### 3. Leaf-Deletion Restriction and Zero-Anchored Vertex Gluing -/

section LeafAndGluing

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If a Laplacian `μ`-eigenvector `x` vanishes at a leaf `u ∈ G.leaves`, then `x` also vanishes at
the neighbor `v` of `u`. -/
theorem eq_zero_of_mem_leaves_of_mem_laplacianEigenspace {μ : ℝ} {u v : V} (hu : u ∈ G.leaves)
    (huv : G.Adj u v) {x : V → ℝ} (hx : x ∈ G.laplacianEigenspace μ) (hxu : x u = 0) :
    x v = 0 := by
  have hdeg : G.degree u = 1 := mem_leaves_iff.mp hu
  have hnb : G.neighborFinset u = {v} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
      ((G.mem_neighborFinset u v).mpr huv)) ?_).symm
    rw [G.card_neighborFinset_eq_degree u, hdeg, Finset.card_singleton]
  have heq := (mem_laplacianEigenspace_iff_forall.mp hx) u
  rw [hnb, Finset.sum_singleton, hxu, mul_zero, zero_sub, mul_zero, neg_eq_zero] at heq
  exact heq

/-- Restricting a Laplacian `μ`-eigenvector `x` that vanishes at a leaf `u ∈ G.leaves` to the
leaf-deleted induced subgraph `G.induce {w : V | w ≠ u}` yields a `μ`-eigenvector. -/
theorem induce_compl_singleton_mem_laplacianEigenspace_of_mem_leaves {μ : ℝ} {u : V}
    (hu : u ∈ G.leaves) {x : V → ℝ} (hx : x ∈ G.laplacianEigenspace μ) (hxu : x u = 0) :
    (fun w : {w : V // w ≠ u} ↦ x w.val) ∈ (G.induce {w : V | w ≠ u}).laplacianEigenspace μ := by
  let H : SimpleGraph {w : V // w ≠ u} := G.induce {w : V | w ≠ u}
  let y : {w : V // w ≠ u} → ℝ := fun w ↦ x w.val
  rw [mem_laplacianEigenspace_iff]
  ext w
  rw [H.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul]
  have hmap : (H.neighborFinset w).map ⟨Subtype.val, Subtype.coe_injective⟩ =
      (G.neighborFinset w.val).erase u := by
    ext a
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset, Finset.mem_erase]
    exact ⟨fun ⟨z, hz, hza⟩ ↦ ⟨hza ▸ z.property, hza ▸ hz⟩,
      fun ⟨hau, hadj⟩ ↦ ⟨⟨a, hau⟩, hadj, rfl⟩⟩
  have hsum : ∑ z ∈ H.neighborFinset w, (y w - y z) =
      ∑ a ∈ (G.neighborFinset w.val).erase u, (x w.val - x a) := by
    rw [← hmap, Finset.sum_map]
    rfl
  rw [hsum]
  have hGx : ∑ a ∈ G.neighborFinset w.val, (x w.val - x a) = μ * x w.val := by
    rw [← G.lapMatrix_mulVec_apply', mem_laplacianEigenspace_iff.mp hx, Pi.smul_apply, smul_eq_mul]
  by_cases hwu : u ∈ G.neighborFinset w.val
  · have hadj : G.Adj u w.val := ((G.mem_neighborFinset w.val u).mp hwu).symm
    have hxw : x w.val = 0 := eq_zero_of_mem_leaves_of_mem_laplacianEigenspace hu hadj hx hxu
    rw [← Finset.add_sum_erase (G.neighborFinset w.val) (fun a ↦ x w.val - x a) hwu] at hGx
    rw [hxw, hxu, sub_zero, zero_add] at hGx
    change ∑ a ∈ (G.neighborFinset w.val).erase u, (x w.val - x a) = μ * x w.val
    rw [hxw]
    exact hGx
  · rw [Finset.erase_eq_of_notMem hwu, hGx]

/-- Combined leaf-deletion eigenvector reduction: if a nonzero `μ`-eigenvector `x` of `G` vanishes
at a leaf `u` adjacent to `v`, then `x v = 0` and the restriction of `x` to `{w : V // w ≠ u}` is a
nonzero `μ`-eigenvector of `G.induce {w : V | w ≠ u}`. -/
theorem eq_zero_and_induce_mem_laplacianEigenspace_of_mem_leaves {μ : ℝ} {u v : V}
    (hu : u ∈ G.leaves) (huv : G.Adj u v) {x : V → ℝ} (hx : x ∈ G.laplacianEigenspace μ)
    (hx_ne : x ≠ 0) (hxu : x u = 0) :
    x v = 0 ∧ (fun w : {w : V // w ≠ u} ↦ x w.val) ≠ 0 ∧
      (fun w : {w : V // w ≠ u} ↦ x w.val) ∈ (G.induce {w : V | w ≠ u}).laplacianEigenspace μ := by
  refine ⟨eq_zero_of_mem_leaves_of_mem_laplacianEigenspace hu huv hx hxu, fun hy0 ↦ hx_ne ?_,
    induce_compl_singleton_mem_laplacianEigenspace_of_mem_leaves hu hx hxu⟩
  ext a
  by_cases ha : a = u
  · subst ha
    exact hxu
  · exact congrFun hy0 ⟨a, ha⟩

/-- Gluing two Laplacian `μ`-eigenvectors `y₁` on `G₁` and `y₂` on `G₂` that both vanish at the
identified vertices `u₁` and `u₂` produces a `μ`-eigenvector on `G₁.vertexGlue u₁ G₂ u₂`. -/
theorem vertexGlue_mem_laplacianEigenspace_of_eq_zero {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj] {u₁ : V₁} {u₂ : V₂} {μ : ℝ}
    {y₁ : V₁ → ℝ} {y₂ : V₂ → ℝ} (hy₁ : y₁ ∈ G₁.laplacianEigenspace μ)
    (hy₂ : y₂ ∈ G₂.laplacianEigenspace μ) (hu₁ : y₁ u₁ = 0) (hu₂ : y₂ u₂ = 0) :
    Sum.elim y₁ (fun w : {w : V₂ // w ≠ u₂} ↦ y₂ w.val) ∈
      (G₁.vertexGlue u₁ G₂ u₂).laplacianEigenspace μ := by
  let H := G₁.vertexGlue u₁ G₂ u₂
  let z : V₁ ⊕ {w : V₂ // w ≠ u₂} → ℝ := Sum.elim y₁ (fun w ↦ y₂ w.val)
  rw [mem_laplacianEigenspace_iff]
  ext (x | w)
  · rw [H.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul]
    by_cases hxu : x = u₁
    · subst hxu
      let S : Finset {w : V₂ // w ≠ u₂} := Finset.univ.filter fun w ↦ G₂.Adj u₂ w.val
      have hnb : H.neighborFinset (.inl x) = (G₁.neighborFinset x).disjSum S := by
        ext (x' | w) <;> simp [H, S]
      rw [hnb, Finset.sum_disjSum]
      have hleft : ∑ x' ∈ G₁.neighborFinset x, (z (.inl x) - z (.inl x')) = 0 := by
        change ∑ x' ∈ G₁.neighborFinset x, (y₁ x - y₁ x') = 0
        rw [← G₁.lapMatrix_mulVec_apply', mem_laplacianEigenspace_iff.mp hy₁, Pi.smul_apply,
          smul_eq_mul, hu₁, mul_zero]
      have hright : ∑ w ∈ S, (z (.inl x) - z (.inr w)) = 0 := by
        have hbij : ∑ w ∈ S, (z (.inl x) - z (.inr w)) =
            ∑ w' ∈ G₂.neighborFinset u₂, (y₂ u₂ - y₂ w') := by
          refine Finset.sum_bij (fun w _ ↦ w.val) ?_ ?_ ?_ ?_
          · intro w hw
            exact (G₂.mem_neighborFinset u₂ w.val).mpr (Finset.mem_filter.mp hw).2
          · intro _ _ _ _ h
            exact Subtype.ext h
          · intro w' hw'
            have hadj : G₂.Adj u₂ w' := (G₂.mem_neighborFinset u₂ w').mp hw'
            exact ⟨⟨w', (G₂.ne_of_adj hadj).symm⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
          · intro w _
            dsimp only [z, Sum.elim_inl, Sum.elim_inr]
            rw [hu₁, hu₂]
        rw [hbij, ← G₂.lapMatrix_mulVec_apply', mem_laplacianEigenspace_iff.mp hy₂, Pi.smul_apply,
          smul_eq_mul, hu₂, mul_zero]
      rw [hleft, hright, add_zero]
      simp [hu₁]
    · have hnb : H.neighborFinset (.inl x) = (G₁.neighborFinset x).disjSum ∅ := by
        ext (x' | w) <;> simp [H, hxu]
      rw [hnb, Finset.sum_disjSum, Finset.sum_empty, add_zero]
      change ∑ x' ∈ G₁.neighborFinset x, (y₁ x - y₁ x') = μ * y₁ x
      rw [← G₁.lapMatrix_mulVec_apply', mem_laplacianEigenspace_iff.mp hy₁, Pi.smul_apply,
        smul_eq_mul]
  · rw [H.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul]
    have hbij : ∑ b ∈ H.neighborFinset (.inr w), (z (.inr w) - z b) =
        ∑ w' ∈ G₂.neighborFinset w.val, (y₂ w.val - y₂ w') := by
      refine Finset.sum_bij
        (fun b _ ↦ match b with
          | .inl _ => u₂
          | .inr w' => w'.val) ?_ ?_ ?_ ?_
      · rintro (x | w') hb
        · simp only [H, mem_neighborFinset, vertexGlue_adj_inr_inl] at hb
          exact (G₂.mem_neighborFinset w.val u₂).mpr hb.2.symm
        · simp only [H, mem_neighborFinset, vertexGlue_adj_inr_inr] at hb
          exact (G₂.mem_neighborFinset w.val w'.val).mpr hb
      · rintro (x₁ | w₁) hb₁ (x₂ | w₂) hb₂ heq
        · simp only [H, mem_neighborFinset, vertexGlue_adj_inr_inl] at hb₁ hb₂
          rw [hb₁.1, hb₂.1]
        · exact absurd heq.symm w₂.property
        · exact absurd heq w₁.property
        · exact congrArg Sum.inr (Subtype.ext heq)
      · intro w' hw'
        have hadj : G₂.Adj w.val w' := (G₂.mem_neighborFinset w.val w').mp hw'
        by_cases hwu : w' = u₂
        · subst hwu
          exact ⟨.inl u₁, by simp [H, hadj.symm], rfl⟩
        · exact ⟨.inr ⟨w', hwu⟩, by simp [H, hadj], rfl⟩
      · rintro (x | w') hb
        · simp only [H, mem_neighborFinset, vertexGlue_adj_inr_inl] at hb
          rcases hb with ⟨rfl, -⟩
          dsimp only [z, Sum.elim_inl, Sum.elim_inr]
          rw [hu₁, hu₂]
        · rfl
    rw [hbij, ← G₂.lapMatrix_mulVec_apply', mem_laplacianEigenspace_iff.mp hy₂, Pi.smul_apply,
      smul_eq_mul]
    rfl

/-- Extending a `μ`-eigenvector `y₁` of `G₁` with `y₁ u₁ = 0` by zero across the second factor gives
a `μ`-eigenvector of `G₁.vertexGlue u₁ G₂ u₂`. -/
theorem vertexGlue_inl_mem_laplacianEigenspace_of_eq_zero {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj] {u₁ : V₁} {u₂ : V₂} {μ : ℝ} {y₁ : V₁ → ℝ}
    (hy₁ : y₁ ∈ G₁.laplacianEigenspace μ) (hu₁ : y₁ u₁ = 0) :
    Sum.elim y₁ 0 ∈ (G₁.vertexGlue u₁ G₂ u₂).laplacianEigenspace μ :=
  vertexGlue_mem_laplacianEigenspace_of_eq_zero hy₁ (Submodule.zero_mem _) hu₁ rfl

/-- If `v ∈ S` separates `S \ {v}` from `V \ S` in `G`, extending any `μ`-eigenvector `y` of
`G.induce S` with `y ⟨v, hv⟩ = 0` by zero outside `S` yields a `μ`-eigenvector of `G`. -/
theorem extend_zero_mem_laplacianEigenspace_of_cutVertex {μ : ℝ} (S : Set V) [DecidablePred (· ∈ S)]
    {v : V} (hv : v ∈ S) (hcut : ∀ a ∈ S, a ≠ v → ∀ b ∉ S, ¬ G.Adj a b) {y : S → ℝ}
    (hy : y ∈ (G.induce S).laplacianEigenspace μ) (hyv : y ⟨v, hv⟩ = 0) :
    (fun w : V ↦ if hw : w ∈ S then y ⟨w, hw⟩ else 0) ∈ G.laplacianEigenspace μ := by
  let z : V → ℝ := fun w ↦ if hw : w ∈ S then y ⟨w, hw⟩ else 0
  have hzv : z v = 0 := by simp [z, hv, hyv]
  rw [mem_laplacianEigenspace_iff]
  ext a
  rw [G.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul]
  by_cases ha : a ∈ S
  · have hfilter : ∑ b ∈ G.neighborFinset a, (z a - z b) =
        ∑ b ∈ (G.neighborFinset a).filter (· ∈ S), (z a - z b) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot ↦ ?_).symm
      have hbS : b ∉ S := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hb, h⟩)
      have hadj : G.Adj a b := (G.mem_neighborFinset a b).mp hb
      have hav : a = v := by
        by_contra hne
        exact hcut a ha hne b hbS hadj
      subst hav
      simp [z, hbS, hzv]
    have hbij : ∑ b' ∈ (G.induce S).neighborFinset ⟨a, ha⟩, (y ⟨a, ha⟩ - y b') =
        ∑ b ∈ (G.neighborFinset a).filter (· ∈ S), (z a - z b) := by
      refine Finset.sum_bij (fun b' _ ↦ b'.val) ?_ ?_ ?_ ?_
      · intro b' hb'
        exact Finset.mem_filter.mpr
          ⟨(G.mem_neighborFinset a b'.val).mpr
              (((G.induce S).mem_neighborFinset ⟨a, ha⟩ b').mp hb'),
            b'.property⟩
      · intro _ _ _ _ h
        exact Subtype.ext h
      · intro b hb
        obtain ⟨hbn, hbS⟩ := Finset.mem_filter.mp hb
        exact ⟨⟨b, hbS⟩,
          ((G.induce S).mem_neighborFinset ⟨a, ha⟩ ⟨b, hbS⟩).mpr
            ((G.mem_neighborFinset a b).mp hbn), rfl⟩
      · intro b' _
        simp [z, ha, b'.property]
    rw [hfilter, ← hbij, ← (G.induce S).lapMatrix_mulVec_apply', mem_laplacianEigenspace_iff.mp hy,
      Pi.smul_apply, smul_eq_mul]
    simp [ha]
  · simp only [ha, ↓reduceDIte, mul_zero]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hadj : G.Adj b a := ((G.mem_neighborFinset a b).mp hb).symm
    by_cases hbS : b ∈ S
    · have hbv : b = v := by
        by_contra hne
        exact hcut b hbS hne a ha hadj
      subst hbv
      simp [hv, hyv]
    · simp [hbS]

/-- Ambient vertex-gluing decomposition: if `V = S₁ ∪ S₂` with `S₁ ∩ S₂ = {v}` and no edges join
`S₁ \ {v}` to `S₂ \ {v}`, extending any `μ`-eigenvector `y` of `G.induce S₁` vanishing at `v` by
zero on `V \ S₁` produces a `μ`-eigenvector of `G`. -/
theorem mem_laplacianEigenspace_of_union_inter_singleton {μ : ℝ} (S₁ S₂ : Set V)
    [DecidablePred (· ∈ S₁)] {v : V} (hunion : S₁ ∪ S₂ = Set.univ) (hinter : S₁ ∩ S₂ = {v})
    (hcut : ∀ a ∈ S₁, a ≠ v → ∀ b ∈ S₂, b ≠ v → ¬ G.Adj a b) {y : S₁ → ℝ}
    (hy : y ∈ (G.induce S₁).laplacianEigenspace μ)
    (hyv : y ⟨v, by have : v ∈ S₁ ∩ S₂ := hinter.symm ▸ Set.mem_singleton v; exact this.1⟩ = 0) :
    (fun w : V ↦ if hw : w ∈ S₁ then y ⟨w, hw⟩ else 0) ∈ G.laplacianEigenspace μ := by
  have hv₁ : v ∈ S₁ := by
    have : v ∈ S₁ ∩ S₂ := hinter.symm ▸ Set.mem_singleton v
    exact this.1
  refine extend_zero_mem_laplacianEigenspace_of_cutVertex S₁ hv₁
    (fun a ha₁ ha_ne b hb_not₁ ↦ ?_) hy hyv
  have hb_univ : b ∈ S₁ ∪ S₂ := hunion.symm ▸ Set.mem_univ b
  have hb₂ : b ∈ S₂ := hb_univ.resolve_left hb_not₁
  have hbv : b ≠ v := fun h ↦ hb_not₁ (h ▸ hv₁)
  exact hcut a ha₁ ha_ne b hb₂ hbv

end LeafAndGluing

/-! ### 4. Path Graph Laplacian Spectrum, Cosine Eigenvectors, and `IsFinitePathGraph` -/

section PathLaplacianSpectrum

/-- The unnormalized Neumann cosine eigenvector of `SimpleGraph.pathGraph n` for mode `j : Fin n`,
evaluating at `ν : Fin n` to $\cos((\pi j / n)(\nu + 1 / 2))$. -/
@[expose] noncomputable def pathLaplacianCosVec (n : ℕ) (j : Fin n) (ν : Fin n) : ℝ :=
  Real.cos ((Real.pi * (j : ℝ) / (n : ℝ)) * ((ν : ℝ) + 1 / 2))

/-- Definitional unfolding of `SimpleGraph.pathLaplacianCosVec` as a function on `Fin n`. -/
theorem pathLaplacianCosVec_def (n : ℕ) (j : Fin n) :
    pathLaplacianCosVec n j =
      fun ν : Fin n ↦ Real.cos ((Real.pi * (j : ℝ) / (n : ℝ)) * ((ν : ℝ) + 1 / 2)) := rfl

/-- Coordinate evaluation of `SimpleGraph.pathLaplacianCosVec`. -/
@[simp, grind =]
theorem pathLaplacianCosVec_apply (n : ℕ) (j : Fin n) (ν : Fin n) :
    pathLaplacianCosVec n j ν =
      Real.cos ((Real.pi * (j : ℝ) / (n : ℝ)) * ((ν : ℝ) + 1 / 2)) := rfl

/-- Each `SimpleGraph.pathLaplacianCosVec n j` is a positive scalar multiple of the corresponding
orthonormal basis vector `SimpleGraph.pathLaplacianBasis n j`. -/
theorem pathLaplacianCosVec_eq_smul_pathLaplacianBasis (n : ℕ) (j : Fin n) :
    pathLaplacianCosVec n j =
      (if j.val = 0 then Real.sqrt (n : ℝ) else Real.sqrt ((n : ℝ) / 2)) •
        ⇑(pathLaplacianBasis n j) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr j.pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  ext ν
  rw [pathLaplacianCosVec_apply, Pi.smul_apply, smul_eq_mul, pathLaplacianBasis_apply]
  split_ifs with hj
  · have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    simp only [hj, Nat.cast_zero, mul_zero, zero_div, zero_mul, Real.cos_zero]
    field_simp
  · rw [← mul_assoc, ← Real.sqrt_mul (by positivity)]
    have hprod : (n : ℝ) / 2 * (2 / (n : ℝ)) = 1 := by field_simp
    rw [hprod, Real.sqrt_one, one_mul]
    congr 1
    ring

/-- Every unnormalized Neumann cosine eigenvector `SimpleGraph.pathLaplacianCosVec n j` is
nonzero. -/
theorem pathLaplacianCosVec_ne_zero (n : ℕ) (j : Fin n) : pathLaplacianCosVec n j ≠ 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr j.pos
  rw [pathLaplacianCosVec_eq_smul_pathLaplacianBasis]
  have hc_pos : 0 < (if j.val = 0 then Real.sqrt (n : ℝ) else Real.sqrt ((n : ℝ) / 2)) := by
    split_ifs <;> positivity
  have hb_ne : (⇑(pathLaplacianBasis n j) : Fin n → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.mpr ((pathLaplacianBasis n).orthonormal.ne_zero j)
  exact smul_ne_zero hc_pos.ne' hb_ne

/-- Explicit Laplacian eigenvector equation for `SimpleGraph.pathLaplacianCosVec n j` with
eigenvalue $2(1 - \cos(\pi j / n))$. -/
theorem lapMatrix_mulVec_pathLaplacianCosVec (n : ℕ) (j : Fin n) :
    (pathGraph n).lapMatrix ℝ *ᵥ pathLaplacianCosVec n j =
      (2 * (1 - Real.cos (Real.pi * (j : ℝ) / (n : ℝ)))) • pathLaplacianCosVec n j := by
  have heig : (pathGraph n).lapMatrix ℝ *ᵥ pathLaplacianCosVec n j =
      pathLaplacianEigenvalue n j • pathLaplacianCosVec n j := by
    rw [pathLaplacianCosVec_eq_smul_pathLaplacianBasis, Matrix.mulVec_smul,
      lapMatrix_mulVec_pathLaplacianBasis, smul_comm]
  rw [heig, pathLaplacianEigenvalue_eq_two_sub_two_cos]
  congr 1
  ring

/-- `SimpleGraph.pathLaplacianCosVec n j` belongs to the `pathLaplacianEigenvalue n j`-eigenspace
of `SimpleGraph.pathGraph n`. -/
theorem pathLaplacianCosVec_mem_laplacianEigenspace (n : ℕ) (j : Fin n) :
    pathLaplacianCosVec n j ∈ (pathGraph n).laplacianEigenspace (pathLaplacianEigenvalue n j) := by
  rw [mem_laplacianEigenspace_iff, lapMatrix_mulVec_pathLaplacianCosVec,
    pathLaplacianEigenvalue_eq_two_sub_two_cos]
  congr 1
  ring

/-- The path Laplacian eigenvalues `j ↦ pathLaplacianEigenvalue n j` are strictly increasing on
`Fin n`. -/
theorem pathLaplacianEigenvalue_strictMono (n : ℕ) :
    StrictMono (fun j : Fin n ↦ pathLaplacianEigenvalue n j) := by
  intro j₁ j₂ hj
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr j₂.pos
  rw [pathLaplacianEigenvalue_eq_two_sub_two_cos, pathLaplacianEigenvalue_eq_two_sub_two_cos]
  set θ₁ : ℝ := Real.pi * (j₁ : ℝ) / (n : ℝ)
  set θ₂ : ℝ := Real.pi * (j₂ : ℝ) / (n : ℝ)
  have hθ₁_nn : 0 ≤ θ₁ := by dsimp [θ₁]; positivity
  have hθ₁_lt_θ₂ : θ₁ < θ₂ := by
    dsimp [θ₁, θ₂]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hj) Real.pi_pos) hn_pos
  have hθ₂_lt_pi : θ₂ < Real.pi := by
    dsimp [θ₂]
    rw [div_lt_iff₀ hn_pos]
    have hj₂_lt : (j₂ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j₂.isLt
    nlinarith [Real.pi_pos]
  have hcos : Real.cos θ₂ < Real.cos θ₁ :=
    Real.strictAntiOn_cos ⟨hθ₁_nn, (hθ₁_lt_θ₂.trans hθ₂_lt_pi).le⟩
      ⟨(hθ₁_nn.trans_lt hθ₁_lt_θ₂).le, hθ₂_lt_pi.le⟩ hθ₁_lt_θ₂
  linarith

/-- Every Laplacian eigenvalue `pathLaplacianEigenvalue n j` (`j : Fin n`) of `pathGraph n` is
strictly less than `4`. -/
theorem pathLaplacianEigenvalue_lt_four (n : ℕ) (j : Fin n) :
    pathLaplacianEigenvalue n j < 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr j.pos
  rw [pathLaplacianEigenvalue_eq_two_sub_two_cos]
  set θ : ℝ := Real.pi * (j : ℝ) / (n : ℝ)
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_lt_pi : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ hn_pos]
    have hj_lt : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.isLt
    nlinarith [Real.pi_pos]
  have hcos : -1 < Real.cos θ := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hθ_nn, hθ_lt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ_lt_pi
  linarith

/-- Exact multiset description of the Laplacian spectrum of `SimpleGraph.pathGraph n`. -/
theorem laplacianSpectrum_pathGraph (n : ℕ) :
    (pathGraph n).laplacianSpectrum =
      Multiset.map (fun j : Fin n ↦ pathLaplacianEigenvalue n j) Finset.univ.val := by
  ext μ
  rw [count_laplacianSpectrum_eq_laplacianMultiplicity,
    ← (pathGraph n).finrank_laplacianEigenspace_eq_laplacianMultiplicity μ,
    finrank_laplacianEigenspace_eq_card_of_orthonormalBasis (pathGraph n) (pathLaplacianBasis n)
      (fun j : Fin n ↦ pathLaplacianEigenvalue n j) (lapMatrix_mulVec_pathLaplacianBasis n) μ,
    Multiset.count_map]
  simp only [Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- Membership in `(pathGraph n).laplacianSpectrum` is equivalent to being
`pathLaplacianEigenvalue n j` for some `j : Fin n`. -/
theorem mem_laplacianSpectrum_pathGraph_iff {n : ℕ} {μ : ℝ} :
    μ ∈ (pathGraph n).laplacianSpectrum ↔ ∃ j : Fin n, pathLaplacianEigenvalue n j = μ := by
  rw [laplacianSpectrum_pathGraph, Multiset.mem_map]
  simp

/-- Each mode eigenvalue `pathLaplacianEigenvalue n j` of `SimpleGraph.pathGraph n` is simple
(multiplicity `1`). -/
theorem laplacianMultiplicity_pathGraph_pathLaplacianEigenvalue (n : ℕ) (j : Fin n) :
    (pathGraph n).laplacianMultiplicity (pathLaplacianEigenvalue n j) = 1 := by
  rw [laplacianMultiplicity_def, laplacianSpectrum_pathGraph,
    Multiset.count_map_eq_count' _ _ (pathLaplacianEigenvalue_strictMono n).injective]
  exact Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ j)

/-- Every eigenvalue in the Laplacian spectrum of `SimpleGraph.pathGraph n` has multiplicity `1`.
-/
theorem laplacianMultiplicity_pathGraph_eq_one_of_mem_laplacianSpectrum {n : ℕ} {μ : ℝ}
    (hμ : μ ∈ (pathGraph n).laplacianSpectrum) :
    (pathGraph n).laplacianMultiplicity μ = 1 := by
  obtain ⟨j, rfl⟩ := mem_laplacianSpectrum_pathGraph_iff.mp hμ
  exact laplacianMultiplicity_pathGraph_pathLaplacianEigenvalue n j

/-- The `pathLaplacianEigenvalue n j`-eigenspace of `SimpleGraph.pathGraph n` is spanned by the
single vector `SimpleGraph.pathLaplacianCosVec n j`. -/
theorem mem_laplacianEigenspace_pathGraph_iff_exists_smul (n : ℕ) (j : Fin n) (x : Fin n → ℝ) :
    x ∈ (pathGraph n).laplacianEigenspace (pathLaplacianEigenvalue n j) ↔
      ∃ c : ℝ, x = c • pathLaplacianCosVec n j := by
  have hspan : Submodule.span ℝ {pathLaplacianCosVec n j} =
      (pathGraph n).laplacianEigenspace (pathLaplacianEigenvalue n j) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      exact pathLaplacianCosVec_mem_laplacianEigenspace n j
    · rw [finrank_span_singleton (pathLaplacianCosVec_ne_zero n j),
        (pathGraph n).finrank_laplacianEigenspace_eq_laplacianMultiplicity,
        laplacianMultiplicity_pathGraph_pathLaplacianEigenvalue]
  rw [← hspan, Submodule.mem_span_singleton]
  exact exists_congr fun _ ↦ eq_comm

/-- A simple graph `G` is a *finite path graph* if it is isomorphic to `SimpleGraph.pathGraph n`
for some `n : ℕ`. -/
def IsFinitePathGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, Nonempty (G ≃g pathGraph n)

/-- Definitional characterization of `SimpleGraph.IsFinitePathGraph`. -/
theorem isFinitePathGraph_def {V : Type*} (G : SimpleGraph V) :
    G.IsFinitePathGraph ↔ ∃ n : ℕ, Nonempty (G ≃g pathGraph n) := Iff.rfl

/-- Every canonical `SimpleGraph.pathGraph n` satisfies `SimpleGraph.IsFinitePathGraph`. -/
theorem isFinitePathGraph_pathGraph (n : ℕ) : (pathGraph n).IsFinitePathGraph :=
  ⟨n, ⟨Iso.refl⟩⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsFinitePathGraph`. -/
theorem Iso.isFinitePathGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    G.IsFinitePathGraph ↔ H.IsFinitePathGraph :=
  ⟨fun ⟨n, ⟨f⟩⟩ ↦ ⟨n, ⟨e.symm.trans f⟩⟩, fun ⟨n, ⟨f⟩⟩ ↦ ⟨n, ⟨e.trans f⟩⟩⟩

/-- Every finite path graph on a nonempty vertex type is a tree. -/
theorem IsFinitePathGraph.isTree {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (h : G.IsFinitePathGraph) :
    G.IsTree := by
  obtain ⟨n, ⟨e⟩⟩ := h
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hn : n ≠ 0 := (e v₀).pos.ne'
  exact e.isTree_iff.mpr (isTree_pathGraph.mpr hn)

/-- Every Laplacian eigenvalue of a finite path graph has multiplicity `1`. -/
theorem IsFinitePathGraph.laplacianMultiplicity_eq_one_of_mem_laplacianSpectrum {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsFinitePathGraph) {μ : ℝ} (hμ : μ ∈ G.laplacianSpectrum) :
    G.laplacianMultiplicity μ = 1 := by
  obtain ⟨n, ⟨e⟩⟩ := hG
  rw [e.laplacianMultiplicity_eq]
  exact laplacianMultiplicity_pathGraph_eq_one_of_mem_laplacianSpectrum
    (e.laplacianSpectrum_eq ▸ hμ)

/-- Every Laplacian eigenvalue of a finite path graph lies in the half-open interval `[0, 4)`. -/
theorem IsFinitePathGraph.mem_Ico_zero_four_of_mem_laplacianSpectrum {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsFinitePathGraph) {μ : ℝ}
    (hμ : μ ∈ G.laplacianSpectrum) :
    μ ∈ Set.Ico (0 : ℝ) 4 := by
  obtain ⟨n, ⟨e⟩⟩ := hG
  obtain ⟨j, rfl⟩ := mem_laplacianSpectrum_pathGraph_iff.mp (e.laplacianSpectrum_eq ▸ hμ)
  exact ⟨pathLaplacianEigenvalue_nonneg n j, pathLaplacianEigenvalue_lt_four n j⟩

end PathLaplacianSpectrum

/-! ### 5. Concrete Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: on `pathGraph 3`, the Laplacian eigenvalue `1` has multiplicity `1`. -/
theorem laplacianMultiplicity_pathGraph_three_one :
    (pathGraph 3).laplacianMultiplicity 1 = 1 := by
  have h1 : pathLaplacianEigenvalue 3 (1 : Fin 3) = 1 := by
    rw [pathLaplacianEigenvalue_eq_two_sub_two_cos]
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat, mul_one]
    rw [Real.cos_pi_div_three]
    norm_num
  rw [← h1]
  exact laplacianMultiplicity_pathGraph_pathLaplacianEigenvalue 3 1

/-- Non-vacuity witness: on `pathGraph 3`, the Laplacian eigenvalue `3` has multiplicity `1`. -/
theorem laplacianMultiplicity_pathGraph_three_three :
    (pathGraph 3).laplacianMultiplicity 3 = 1 := by
  have h3 : pathLaplacianEigenvalue 3 (2 : Fin 3) = 3 := by
    rw [pathLaplacianEigenvalue_eq_two_sub_two_cos]
    have harg : Real.pi * ((2 : Fin 3) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
      simp only [Fin.val_two, Nat.cast_ofNat]
      ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  rw [← h3]
  exact laplacianMultiplicity_pathGraph_pathLaplacianEigenvalue 3 2

/-- Sharpness witness on `Fin 3`: the complete graph `⊤ : SimpleGraph (Fin 3)` has Laplacian
eigenvalue `3` with multiplicity `2`. -/
theorem laplacianMultiplicity_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).laplacianMultiplicity 3 = 2 := by
  rw [← (⊤ : SimpleGraph (Fin 3)).finrank_laplacianEigenspace_eq_laplacianMultiplicity 3]
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0 + x 1 + x 2
      map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c x ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hker : (⊤ : SimpleGraph (Fin 3)).laplacianEigenspace 3 = LinearMap.ker f := by
    ext x
    rw [mem_laplacianEigenspace_iff_forall, LinearMap.mem_ker]
    have hdeg : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2 := fun v ↦ by
      fin_cases v <;> decide
    have hnb : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).neighborFinset v = Finset.univ.erase v :=
      fun v ↦ by ext w; simp [ne_comm]
    constructor
    · intro hx
      have h0 := hx 0
      rw [hdeg 0, hnb 0, Finset.sum_erase_eq_sub (Finset.mem_univ 0), Fin.sum_univ_three] at h0
      change x 0 + x 1 + x 2 = 0
      push_cast at h0
      linarith
    · intro hfx v
      change x 0 + x 1 + x 2 = 0 at hfx
      rw [hdeg v, hnb v, Finset.sum_erase_eq_sub (Finset.mem_univ v), Fin.sum_univ_three]
      push_cast
      linarith
  have hsurj : Function.Surjective f := fun r ↦ ⟨![r, 0, 0], by simp [f]⟩
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  rw [hker]
  omega

/-- Sharpness witness: the 3-cycle `⊤ : SimpleGraph (Fin 3)` is not a finite path graph,
showing that the `SimpleGraph.IsFinitePathGraph` hypothesis is sharp for Laplacian eigenvalue
simplicity. -/
theorem not_isFinitePathGraph_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsFinitePathGraph := by
  intro hpath
  have hmem : (3 : ℝ) ∈ (⊤ : SimpleGraph (Fin 3)).laplacianSpectrum := by
    rw [mem_laplacianSpectrum_iff_pos_laplacianMultiplicity, laplacianMultiplicity_top_fin_three]
    omega
  have h1 := hpath.laplacianMultiplicity_eq_one_of_mem_laplacianSpectrum hmem
  rw [laplacianMultiplicity_top_fin_three] at h1
  omega

end Witnesses

end SimpleGraph
