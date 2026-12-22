module

public import PaperLib.Geometry.RealAlgebraic.OrthogonalGroup
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import PaperLib.Topology.LocallyCompactGroupLie.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import PaperLib.RepresentationTheory.Compact.Unitarization
import PaperLib.RingTheory.Invariant.Reynolds
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination
import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity

/-!
# Compact Lie Groups as Real Algebraic Groups and Semialgebraic Orbit Spaces

This module develops a self-contained real-algebraic model for compact finite-dimensional real Lie
groups, their closed subgroups, their homogeneous spaces, and the orbit spaces of restricted closed
subgroup actions, proving under standard Lean axioms that every such orbit space together with its
closed orbit-type strata is realized as a compact semialgebraic subset of Euclidean space.

## Main results

* `PaperLib.RealAlgebraic.exists_faithful_orthogonal_embedding`: every compact finite-dimensional
  real Lie group embeds continuously and injectively into `Matrix.orthogonalGroup (Fin N) ℝ` for
  some `N : ℕ`.
* `PaperLib.RealAlgebraic.isAlgebraicSet_of_isClosed_subgroup_orthogonal`: every closed subgroup
  `K ≤ O(N)` is a real algebraic subset of `Fin (N * N) → ℝ` under `RealAlgebraic.matrixRealCoords`.
* `PaperLib.RealAlgebraic.exists_polynomial_action_stabilizer_eq`: every closed subgroup `K ≤ O(N)`
  is the exact stabilizer of a vector in a finite-dimensional polynomial linear representation of
  `O(N)`.
* `PaperLib.RealAlgebraic.fg_invariantSubalgebra_compactLinear`: Hilbert finiteness for the ring of
  real polynomial invariants of a continuous linear action of a compact Hausdorff group on
  `Fin M → ℝ`.
* `PaperLib.RealAlgebraic.exists_polynomial_orbit_separation`: finitely many invariant polynomials
  separate orbits of a continuous linear action of a compact Hausdorff group on `Fin M → ℝ`.
* `PaperLib.RealAlgebraic.exists_semialgebraic_homogeneous_orbit_model`: for closed subgroups
  `H, L ≤ G` of a compact finite-dimensional real Lie group `G`, the orbit space `(G ⧸ L) / H`
  admits a homeomorphism onto a compact semialgebraic subset `Y ⊆ Fin P → ℝ` sending every closed
  orbit-type stratum `((G ⧸ L) / H)_{(≥ K)}` to a compact closed semialgebraic subset of `Y`.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985.
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Pure and Applied Mathematics 46,
  Academic Press, 1972.
* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete 36, Springer, 1998.
* G. W. Schwarz, *Smooth functions invariant under the action of a compact Lie group*, Topology
  14 (1975), 63–68.
* Aleksandar Miladinović, *$G\operatorname{-CGWH}$ spaces and their (homotopy) colimits*,
  arXiv:2508.19037 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix MeasureTheory MvPolynomial Set TauCeti Topology
open scoped InnerProductSpace Pointwise

universe u

namespace PaperLib.RealAlgebraic

/-! ### 0. Elementary auxiliary lemmas -/

section Helpers

private lemma continuous_sum_finset {X E ι : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exists_finset_subset_ideal_span_eq {R : Type*} [CommRing R] [IsNoetherianRing R]
    (S : Set R) : ∃ F : Finset R, (F : Set R) ⊆ S ∧ Ideal.span (F : Set R) = Ideal.span S := by
  classical
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (Ideal.span S)
  have hsub : ∀ t : T, ∃ G : Finset R, (G : Set R) ⊆ S ∧ t.val ∈ Ideal.span (G : Set R) := fun t ↦
    Submodule.mem_span_finite_of_mem_span (show t.val ∈ Ideal.span S by
      rw [← hT]; exact Ideal.subset_span t.property)
  choose G hG_sub hG_mem using hsub
  have hU : (Finset.univ.biUnion G : Set R) ⊆ S := by
    intro x hx
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hx
    obtain ⟨t, _, hxt⟩ := hx
    exact hG_sub t hxt
  refine ⟨Finset.univ.biUnion G, hU, le_antisymm (Ideal.span_mono hU) ?_⟩
  rw [← hT, Ideal.span_le]
  intro t ht
  exact Ideal.span_mono (fun x hx ↦
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, hx⟩)) (hG_mem ⟨t, ht⟩)

private lemma exists_mvPoly_approx_of_injective {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {m : ℕ} (ι : X → (Fin m → ℝ)) (hι_cont : Continuous ι) (hι_inj : Function.Injective ι)
    (ϕ : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin m) ℝ, ∀ x : X, |MvPolynomial.eval (ι x) p - ϕ x| < ε := by
  let restrictPoly : MvPolynomial (Fin m) ℝ →ₐ[ℝ] C(X, ℝ) :=
    { toFun := fun f ↦ ⟨fun x ↦ MvPolynomial.eval (ι x) f,
      (MvPolynomial.continuous_eval f).comp hι_cont⟩
      map_one' := by ext x; simp
      map_mul' := fun _ _ ↦ by ext x; simp
      map_zero' := by ext x; simp
      map_add' := fun _ _ ↦ by ext x; simp
      commutes' := fun _ ↦ by ext x; simp }
  have hsep : restrictPoly.range.SeparatesPoints := by
    intro x₁ x₂ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hne (hι_inj h))
    exact ⟨⇑(restrictPoly (MvPolynomial.X i)),
      ⟨restrictPoly (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩,
      by simpa [restrictPoly] using hi⟩
  have hϕ_mem : ϕ ∈ closure (restrictPoly.range : Set C(X, ℝ)) := by
    change ϕ ∈ restrictPoly.range.topologicalClosure
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep]; trivial
  obtain ⟨_, ⟨p, rfl⟩, hp_dist⟩ := Metric.mem_closure_iff.mp hϕ_mem ε hε
  refine ⟨p, fun x ↦ ?_⟩
  rw [dist_comm] at hp_dist
  simpa [restrictPoly, Real.dist_eq] using
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x (f := restrictPoly p) (g := ϕ)) hp_dist

end Helpers

/-! ### 1. Faithful orthogonal embedding of compact finite-dimensional real Lie groups -/

section FaithfulOrthogonalEmbedding

private def realifyMatrix {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin (D + D)) (Fin (D + D)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im))
      (M.map Complex.im) (M.map Complex.re))

private lemma realifyMatrix_one (D : ℕ) :
    realifyMatrix (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
  have hre : (1 : Matrix (Fin D) (Fin D) ℂ).map Complex.re = 1 := by
    ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  have him : (1 : Matrix (Fin D) (Fin D) ℂ).map Complex.im = 0 := by
    ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]; split_ifs <;> simp
  simp [realifyMatrix, hre, him, Matrix.fromBlocks_one]

private lemma realifyMatrix_mul {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    realifyMatrix (A * B) = realifyMatrix A * realifyMatrix B := by
  have hmul : ∀ X Y : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℝ,
      Matrix.reindex finSumFinEquiv finSumFinEquiv (X * Y) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv X *
          Matrix.reindex finSumFinEquiv finSumFinEquiv Y :=
    fun X Y ↦ map_mul (Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv) X Y
  unfold realifyMatrix
  rw [← hmul, Matrix.fromBlocks_multiply]
  congr 1
  have hre : (A * B).map Complex.re =
      A.map Complex.re * B.map Complex.re - A.map Complex.im * B.map Complex.im := by
    ext i j; simp [Matrix.mul_apply, Complex.mul_re, Finset.sum_sub_distrib]
  have him : (A * B).map Complex.im =
      A.map Complex.re * B.map Complex.im + A.map Complex.im * B.map Complex.re := by
    ext i j; simp [Matrix.mul_apply, Complex.mul_im, Finset.sum_add_distrib, add_comm]
  rw [hre, him]; congr 1 <;> simp [sub_eq_add_neg, add_comm]

private lemma realifyMatrix_conjTranspose {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    (realifyMatrix A)ᵀ = realifyMatrix Aᴴ := by
  have htr : ∀ X : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℝ,
      (Matrix.reindex finSumFinEquiv finSumFinEquiv X)ᵀ =
        Matrix.reindex finSumFinEquiv finSumFinEquiv Xᵀ := fun _ ↦ by ext a b; rfl
  unfold realifyMatrix
  rw [htr, Matrix.fromBlocks_transpose]
  congr 1
  have hre : Aᴴ.map Complex.re = (A.map Complex.re)ᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply]
  have him : Aᴴ.map Complex.im = -(A.map Complex.im)ᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply]
  rw [hre, him, Matrix.transpose_neg, neg_neg]

private lemma realifyMatrix_injective (D : ℕ) :
    Function.Injective (realifyMatrix (D := D)) := by
  intro A B hAB
  have hblk := (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective hAB
  ext i j; apply Complex.ext
  · simpa using congrFun (congrFun hblk (Sum.inl i)) (Sum.inl j)
  · simpa using congrFun (congrFun hblk (Sum.inr i)) (Sum.inl j)

private lemma continuous_realifyMatrix (D : ℕ) : Continuous (realifyMatrix (D := D)) := by
  refine continuous_matrix fun a b ↦ ?_
  have hentry : ∀ i j : Fin D, Continuous fun M : Matrix (Fin D) (Fin D) ℂ ↦ M i j :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  rcases h1 : finSumFinEquiv.symm a with i | i <;> rcases h2 : finSumFinEquiv.symm b with j | j
  · have : (fun M : Matrix (Fin D) (Fin D) ℂ ↦ realifyMatrix M a b) = fun M ↦ (M i j).re :=
      funext fun M ↦ by simp [realifyMatrix, h1, h2]
    rw [this]; exact Complex.continuous_re.comp (hentry i j)
  · have : (fun M : Matrix (Fin D) (Fin D) ℂ ↦ realifyMatrix M a b) = fun M ↦ -(M i j).im :=
      funext fun M ↦ by simp [realifyMatrix, h1, h2]
    rw [this]; exact (Complex.continuous_im.comp (hentry i j)).neg
  · have : (fun M : Matrix (Fin D) (Fin D) ℂ ↦ realifyMatrix M a b) = fun M ↦ (M i j).im :=
      funext fun M ↦ by simp [realifyMatrix, h1, h2]
    rw [this]; exact Complex.continuous_im.comp (hentry i j)
  · have : (fun M : Matrix (Fin D) (Fin D) ℂ ↦ realifyMatrix M a b) = fun M ↦ (M i j).re :=
      funext fun M ↦ by simp [realifyMatrix, h1, h2]
    rw [this]; exact Complex.continuous_re.comp (hentry i j)

private def unitaryToOrthogonalHom (D : ℕ) :
    Matrix.unitaryGroup (Fin D) ℂ →* Matrix.orthogonalGroup (Fin (D + D)) ℝ where
  toFun U := ⟨realifyMatrix U.val, by
    rw [Matrix.mem_orthogonalGroup_iff', realifyMatrix_conjTranspose, ← realifyMatrix_mul]
    have hU : U.valᴴ * U.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
    rw [hU, realifyMatrix_one]⟩
  map_one' := Subtype.ext (realifyMatrix_one D)
  map_mul' U V := Subtype.ext (realifyMatrix_mul U.val V.val)

private noncomputable def directSumProj {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (e : (Σ i : ι, Fin (d i)) ≃ Fin (∑ i : ι, d i)) (i : ι) :
    EuclideanSpace ℂ (Fin (∑ i : ι, d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ v.ofLp (e ⟨i, j⟩)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def directSumIncl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (e : (Σ i : ι, Fin (d i)) ≃ Fin (∑ i : ι, d i)) (i : ι) :
    EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (∑ i : ι, d i)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun k ↦
        if h : (e.symm k).1 = i then w.ofLp (h ▸ (e.symm k).2) else 0
      map_add' := fun _ _ ↦ by ext k; by_cases h : (e.symm k).1 = i <;> simp [h]
      map_smul' := fun _ _ ↦ by ext k; by_cases h : (e.symm k).1 = i <;> simp [h] }

private lemma directSumProj_apply {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (e : (Σ i : ι, Fin (d i)) ≃ Fin (∑ i : ι, d i)) (i : ι)
    (v : EuclideanSpace ℂ (Fin (∑ i : ι, d i))) (j : Fin (d i)) :
    (directSumProj d e i v).ofLp j = v.ofLp (e ⟨i, j⟩) := rfl

private lemma directSumIncl_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (e : (Σ i : ι, Fin (d i)) ≃ Fin (∑ i : ι, d i)) (i : ι)
    (w : EuclideanSpace ℂ (Fin (d i))) (k : Fin (∑ i : ι, d i)) :
    (directSumIncl d e i w).ofLp k =
      if h : (e.symm k).1 = i then w.ofLp (h ▸ (e.symm k).2) else 0 := rfl

private lemma directSumProj_comp_directSumIncl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (e : (Σ i : ι, Fin (d i)) ≃ Fin (∑ i : ι, d i)) (i j : ι) :
    (directSumProj d e i).comp (directSumIncl d e j) =
      if h : i = j then h ▸ ContinuousLinearMap.id ℂ _ else 0 := by
  split_ifs with h
  · subst h; ext w a
    rw [ContinuousLinearMap.comp_apply, directSumProj_apply, directSumIncl_apply,
      ContinuousLinearMap.id_apply]
    rcases h' : e.symm (e ⟨i, a⟩) with ⟨i', a'⟩
    have he : (⟨i', a'⟩ : Σ k : ι, Fin (d k)) = ⟨i, a⟩ := h'.symm.trans (e.symm_apply_apply ⟨i, a⟩)
    cases he; simp
  · ext w a; simp [directSumProj_apply, directSumIncl_apply, h]

private lemma sum_directSumIncl_comp_directSumProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (e : (Σ i : ι, Fin (d i)) ≃ Fin (∑ i : ι, d i)) :
    (∑ i : ι, (directSumIncl d e i).comp (directSumProj d e i)) = ContinuousLinearMap.id ℂ _ := by
  ext v k
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, WithLp.ofLp_sum]
  rw [Finset.sum_eq_single (e.symm k).1]
  · simp [directSumIncl_apply, directSumProj_apply]
  · intro i _ hi; simp [directSumIncl_apply, Ne.symm hi]
  · intro hk; exact absurd (Finset.mem_univ _) hk

private lemma unitaryRepToMatrix_mem_unitaryGroup {G : Type u} [Group G] {D : ℕ}
    (π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin D))) (hπ : π.IsUnitary) (g : G) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin D) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin D) ℂ).toBasis (π g).toLinearMap ∈
      Matrix.unitaryGroup (Fin D) ℂ := by
  set b := EuclideanSpace.basisFun (Fin D) ℂ
  set A := LinearMap.toMatrix b.toBasis b.toBasis (π g).toLinearMap
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  have hA : ∀ k l, A k l = ((π g) (b l)).ofLp k := fun k l ↦ by
    simp [A, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_repr]
  have hlhs : (Aᴴ * A) i j = ⟪π g (b i), π g (b j)⟫_ℂ := by
    rw [Matrix.mul_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.conjTranspose_apply, hA, mul_comm]
  rw [hlhs, hπ.inner_map_map g (b i) (b j), orthonormal_iff_ite.mp b.orthonormal i j]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- **Faithful real orthogonal embedding of a compact Lie group**: every compact
finite-dimensional real Lie group admits a continuous injective group homomorphism into
`Matrix.orthogonalGroup (Fin N) ℝ` for some `N : ℕ`. -/
theorem exists_faithful_orthogonal_embedding
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ (N : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin N) ℝ),
      Continuous ρ ∧ Function.Injective ρ := by
  classical
  have : T2Space G := hG.t2Space
  have : IsTopologicalGroup G := hG.isTopologicalGroup
  obtain ⟨U, hU, htriv⟩ := hG.hasNoSmallSubgroups
  obtain ⟨W, hWU, hW_open, h1W⟩ := mem_nhds_iff.mp hU
  have hcov : ∀ g ∈ Wᶜ, ∃ (n : ℕ) (π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin n))),
      Continuous π ∧ π g ≠ 1 := fun g hg ↦ by
    obtain ⟨n, π, hπ, hneq⟩ :=
      TauCeti.exists_contRepresentation_apply_ne (𝕜 := ℂ) g 1 (fun h1 ↦ hg (h1 ▸ h1W))
    exact ⟨n, π, hπ, by simpa [map_one] using hneq⟩
  choose dim rep hrep_cont hrep_ne using hcov
  let V : ↥(Wᶜ : Set G) → Set G := fun g ↦ {x : G | rep g.val g.property x ≠ 1}
  obtain ⟨s, hs⟩ := hW_open.isClosed_compl.isCompact.elim_finite_subcover V
    (fun g ↦ isClosed_singleton.isOpen_compl.preimage (hrep_cont g.val g.property))
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hrep_ne x hx⟩)
  let d : s → ℕ := fun i ↦ dim i.val.val i.val.property
  let D : ℕ := ∑ i : s, d i
  let e : (Σ i : s, Fin (d i)) ≃ Fin D :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, D])
  let Tfun : G → (EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D)) := fun g ↦
    ∑ i : s, (directSumIncl d e i).comp ((rep i.val.val i.val.property g).comp
        (directSumProj d e i))
  have hT_one : Tfun 1 = 1 := by
    change (∑ i : s, (directSumIncl d e i).comp
      ((rep i.val.val i.val.property 1).comp (directSumProj d e i))) = ContinuousLinearMap.id ℂ _
    simp only [map_one]; exact sum_directSumIncl_comp_directSumProj d e
  have hT_mul : ∀ g h : G, Tfun (g * h) = Tfun g * Tfun h := fun g h ↦ by
    change Tfun (g * h) = (Tfun g).comp (Tfun h)
    ext v k
    simp only [Tfun, ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      WithLp.ofLp_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hproj : directSumProj d e i
        (∑ j : s, directSumIncl d e j ((rep j.val.val j.val.property h) (directSumProj d e j v))) =
        (rep i.val.val i.val.property h) (directSumProj d e i v) := by
      rw [map_sum, Finset.sum_eq_single i]
      · have hpi := directSumProj_comp_directSumIncl d e i i
        simp only [dite_true] at hpi
        exact congrArg (fun L : _ →L[ℂ] _ ↦ L _) hpi
      · intro j _ hji
        have hpi := directSumProj_comp_directSumIncl d e i j
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hji)] at hpi
        exact congrArg (fun L : _ →L[ℂ] _ ↦ L _) hpi
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hproj, map_mul]; rfl
  let T : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin D)) :=
    { toMonoidHom := { toFun := Tfun, map_one' := hT_one, map_mul' := hT_mul } }
  have hT_cont : Continuous T := by
    refine continuous_sum_finset Finset.univ _ fun i _ ↦ ?_
    let L1 := (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin D))
      (EuclideanSpace ℂ (Fin (d i))) (EuclideanSpace ℂ (Fin (d i)))).flip (directSumProj d e i)
    let L2 := ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin D))
      (EuclideanSpace ℂ (Fin (d i))) (EuclideanSpace ℂ (Fin D)) (directSumIncl d e i)
    exact L2.continuous.comp (L1.continuous.comp (hrep_cont i.val.val i.val.property))
  have hT_ker : T.toMonoidHom.ker = ⊥ := by
    refine htriv T.toMonoidHom.ker fun g hg ↦ hWU ?_
    by_contra hgW
    obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.mp (hs hgW)
    have hTg : T g = 1 := hg
    have hcomp : ∀ w : EuclideanSpace ℂ (Fin (d ⟨i, hi⟩)),
        directSumProj d e ⟨i, hi⟩ (T g (directSumIncl d e ⟨i, hi⟩ w)) =
            rep i.val i.property g w := by
      intro w
      have hTapp : T g (directSumIncl d e ⟨i, hi⟩ w) =
          ∑ j : s, directSumIncl d e j (rep j.val.val j.val.property g
            (directSumProj d e j (directSumIncl d e ⟨i, hi⟩ w))) := by
        change Tfun g (directSumIncl d e ⟨i, hi⟩ w) = _
        simp only [Tfun, sum_apply, ContinuousLinearMap.comp_apply]
      rw [hTapp, map_sum, Finset.sum_eq_single ⟨i, hi⟩]
      · have hpi := directSumProj_comp_directSumIncl d e ⟨i, hi⟩ ⟨i, hi⟩
        simp only [dite_true] at hpi
        have h1 : directSumProj d e ⟨i, hi⟩ (directSumIncl d e ⟨i, hi⟩ w) = w :=
          congrArg (fun L : _ →L[ℂ] _ ↦ L w) hpi
        rw [h1]; exact congrArg (fun L : _ →L[ℂ] _ ↦ L _) hpi
      · intro j _ hji
        have hpi := directSumProj_comp_directSumIncl d e ⟨i, hi⟩ j
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hji)] at hpi
        exact congrArg (fun L : _ →L[ℂ] _ ↦ L _) hpi
      · intro hi'; exact absurd (Finset.mem_univ _) hi'
    refine hgi (ContinuousLinearMap.ext fun w ↦ ?_)
    have h1 := hcomp w; rw [hTg] at h1
    have hpi := directSumProj_comp_directSumIncl d e ⟨i, hi⟩ ⟨i, hi⟩
    simp only [dite_true] at hpi
    exact h1.symm.trans (congrArg (fun L : _ →L[ℂ] _ ↦ L w) hpi)
  have hT_inj : Function.Injective T := (MonoidHom.ker_eq_bot_iff T.toMonoidHom).mp hT_ker
  obtain ⟨U_eq, hU_unit⟩ :=
    PaperLib.ContRepresentation.exists_isUnitary_congr_of_forall_continuous_apply' T fun v ↦
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin D)) v).continuous.comp hT_cont
  let πU := U_eq.congr T
  have hπU_cont : Continuous πU := by
    let L1 := (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin D))
      (EuclideanSpace ℂ (Fin D)) (EuclideanSpace ℂ (Fin D))).flip U_eq.symm.toContinuousLinearMap
    let L2 := ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin D))
      (EuclideanSpace ℂ (Fin D)) (EuclideanSpace ℂ (Fin D)) U_eq.toContinuousLinearMap
    have hπeq : (πU : G → _) = fun g ↦ L2 (L1 (T g)) := by
      ext g v k; simp [πU, L1, L2]
    rw [hπeq]; exact L2.continuous.comp (L1.continuous.comp hT_cont)
  have hπU_inj : Function.Injective πU := fun g₁ g₂ h ↦ hT_inj <| ContinuousLinearMap.ext fun v ↦ by
    have hv := congrArg (fun L : EuclideanSpace ℂ (Fin D) →L[ℂ] _ ↦ U_eq.symm (L (U_eq v))) h
    simpa [πU, ContinuousLinearEquiv.congr_apply] using hv
  let b := EuclideanSpace.basisFun (Fin D) ℂ
  let Φ : G →* Matrix.unitaryGroup (Fin D) ℂ :=
    { toFun := fun g ↦
        ⟨LinearMap.toMatrix b.toBasis b.toBasis (πU g).toLinearMap,
          unitaryRepToMatrix_mem_unitaryGroup πU hU_unit g⟩
      map_one' := Subtype.ext <| by
        change LinearMap.toMatrix b.toBasis b.toBasis (πU 1).toLinearMap = 1
        rw [map_one]; exact LinearMap.toMatrix_one b.toBasis
      map_mul' := fun g h ↦ Subtype.ext <| by
        change LinearMap.toMatrix b.toBasis b.toBasis (πU (g * h)).toLinearMap =
          LinearMap.toMatrix b.toBasis b.toBasis (πU g).toLinearMap *
            LinearMap.toMatrix b.toBasis b.toBasis (πU h).toLinearMap
        rw [map_mul]; exact LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis _ _ }
  have hΦ_cont : Continuous Φ := by
    refine (continuous_matrix fun i j ↦ ?_).subtype_mk _
    have hpt : Continuous fun g : G ↦ πU g (b j) :=
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin D)) (b j)).continuous.comp hπU_cont
    have heq : (fun g : G ↦ LinearMap.toMatrix b.toBasis b.toBasis (πU g).toLinearMap i j) =
        fun g ↦ (πU g (b j)).ofLp i :=
      funext fun g ↦ by simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_repr]
    rw [heq]; exact (EuclideanSpace.proj i).continuous.comp hpt
  have hΦ_inj : Function.Injective Φ := fun _ _ h ↦
    hπU_inj (ContinuousLinearMap.coe_injective
      ((LinearMap.toMatrix b.toBasis b.toBasis).injective (congrArg Subtype.val h)))
  exact ⟨D + D, (unitaryToOrthogonalHom D).comp Φ,
    (((continuous_realifyMatrix D).comp continuous_subtypeVal).subtype_mk _).comp hΦ_cont,
    fun _ _ h ↦ hΦ_inj (Subtype.ext (realifyMatrix_injective D (congrArg Subtype.val h)))⟩

end FaithfulOrthogonalEmbedding

/-! ### 2. Chevalley's real-algebraic and stabilizer theorems for closed subgroups of `O(N)` -/

section ChevalleyOrthogonal

private noncomputable def monomialsOfDegLe (m d : ℕ) : Finset (Fin m →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin m ↦ Finset.range (d + 1)).image
    (Finsupp.equivFunOnFinite.symm)).filter fun α ↦ α.sum (fun _ k ↦ k) ≤ d

private lemma mem_monomialsOfDegLe_iff {m d : ℕ} {α : Fin m →₀ ℕ} :
    α ∈ monomialsOfDegLe m d ↔ α.sum (fun _ k ↦ k) ≤ d := by
  simp only [monomialsOfDegLe, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hα
  refine ⟨fun i ↦ α i, fun i ↦ ?_, by ext i; simp⟩
  have hi : α i ≤ α.sum (fun _ k ↦ k) := by
    by_cases hmem : i ∈ α.support
    · exact Finset.single_le_sum (f := fun i ↦ α i) (fun _ _ ↦ Nat.zero_le _) hmem
    · simp [Finsupp.notMem_support_iff.mp hmem]
  dsimp only; omega

private lemma support_subset_monomialsOfDegLe {m d : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p.totalDegree ≤ d) : p.support ⊆ monomialsOfDegLe m d :=
  fun _ hα ↦ mem_monomialsOfDegLe_iff.mpr ((MvPolynomial.le_totalDegree hα).trans hp)

private lemma eval_eq_sum_monomialsOfDegLe {m d : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p.totalDegree ≤ d) (x : Fin m → ℝ) :
    MvPolynomial.eval x p =
      ∑ α ∈ monomialsOfDegLe m d, p.coeff α * ∏ i : Fin m, x i ^ α i := by
  rw [MvPolynomial.eval_eq']
  exact Finset.sum_subset (support_subset_monomialsOfDegLe hp) fun α _ hα ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]

private lemma totalDegree_sum_le {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) (d : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_aeval_le_of_isHomogeneous_one {σ τ : Type*}
    (g : σ → MvPolynomial τ ℝ) (hg : ∀ i, (g i).IsHomogeneous 1)
    (p : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval g p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_sum_le p.support _ p.totalDegree fun α hα ↦ ?_
  have hhom : (MvPolynomial.monomial α (p.coeff α)).IsHomogeneous (Finsupp.degree α) :=
    MvPolynomial.isHomogeneous_monomial (p.coeff α) rfl
  have himg : (MvPolynomial.aeval g (MvPolynomial.monomial α (p.coeff α))).IsHomogeneous
      (Finsupp.degree α) := by
    simpa [one_mul] using hhom.aeval g hg
  by_cases h0 : MvPolynomial.aeval g (MvPolynomial.monomial α (p.coeff α)) = 0
  · rw [show MvPolynomial.aeval g (MvPolynomial.monomial α (p.coeff α)) = 0 from h0,
      MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  · rw [himg.totalDegree h0]; exact MvPolynomial.le_totalDegree hα

private noncomputable def rightTransAlgHom {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    MvPolynomial (Fin (N * N)) ℝ →ₐ[ℝ] MvPolynomial (Fin (N * N)) ℝ :=
  MvPolynomial.aeval fun k ↦
    let ij := finProdFinEquiv.symm k
    ∑ l : Fin N, MvPolynomial.C (M l ij.2) * MvPolynomial.X (finProdFinEquiv (ij.1, l))

private noncomputable def univRightTrans (N : ℕ) :
    MvPolynomial (Fin (N * N)) ℝ →ₐ[ℝ]
      MvPolynomial (Fin (N * N)) (MvPolynomial (Fin (N * N)) ℝ) :=
  MvPolynomial.aeval fun k ↦
    let ij := finProdFinEquiv.symm k
    ∑ l : Fin N, MvPolynomial.C (MvPolynomial.X (finProdFinEquiv (l, ij.2))) *
      MvPolynomial.X (finProdFinEquiv (ij.1, l))

private lemma map_eval_univRightTrans {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (f : MvPolynomial (Fin (N * N)) ℝ) :
    MvPolynomial.map (MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N M))
      (univRightTrans N f) = rightTransAlgHom M f := by
  let ψ : MvPolynomial (Fin (N * N)) ℝ →ₐ[ℝ] MvPolynomial (Fin (N * N)) ℝ :=
    (MvPolynomial.mapAlgHom
      (MvPolynomial.aeval (_root_.RealAlgebraic.matrixRealCoords N M))).comp (univRightTrans N)
  have hψ : ψ = rightTransAlgHom M := by
    apply MvPolynomial.algHom_ext; intro k; simp [ψ, univRightTrans, rightTransAlgHom]
  simpa [ψ, MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] using
    AlgHom.congr_fun hψ f

private lemma coeff_rightTransAlgHom {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (f : MvPolynomial (Fin (N * N)) ℝ) (α : Fin (N * N) →₀ ℕ) :
    (rightTransAlgHom M f).coeff α =
      MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N M)
        ((univRightTrans N f).coeff α) := by
  rw [← map_eval_univRightTrans M f, MvPolynomial.coeff_map]

private lemma eval_rightTransAlgHom {N : ℕ} (M X : Matrix (Fin N) (Fin N) ℝ)
    (f : MvPolynomial (Fin (N * N)) ℝ) :
    MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N X) (rightTransAlgHom M f) =
      MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N (X * M)) f := by
  let φ₁ : MvPolynomial (Fin (N * N)) ℝ →ₐ[ℝ] ℝ :=
    (MvPolynomial.aeval (_root_.RealAlgebraic.matrixRealCoords N X)).comp (rightTransAlgHom M)
  let φ₂ : MvPolynomial (Fin (N * N)) ℝ →ₐ[ℝ] ℝ :=
    MvPolynomial.aeval (_root_.RealAlgebraic.matrixRealCoords N (X * M))
  have hφ : φ₁ = φ₂ := by
    apply MvPolynomial.algHom_ext; intro k
    simp only [φ₁, φ₂, AlgHom.comp_apply, rightTransAlgHom, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      _root_.RealAlgebraic.matrixRealCoords_apply, finProdFinEquiv.symm_apply_apply,
      Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simpa [φ₁, φ₂, MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] using
    AlgHom.congr_fun hφ f

private lemma rightTransAlgHom_one {N : ℕ} (f : MvPolynomial (Fin (N * N)) ℝ) :
    rightTransAlgHom (1 : Matrix (Fin N) (Fin N) ℝ) f = f := by
  apply MvPolynomial.funext; intro x
  obtain ⟨X, rfl⟩ := (_root_.RealAlgebraic.matrixRealCoords N).surjective x
  rw [eval_rightTransAlgHom, Matrix.mul_one]

private lemma rightTransAlgHom_mul {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℝ)
    (f : MvPolynomial (Fin (N * N)) ℝ) :
    rightTransAlgHom (M₁ * M₂) f = rightTransAlgHom M₁ (rightTransAlgHom M₂ f) := by
  apply MvPolynomial.funext; intro x
  obtain ⟨X, rfl⟩ := (_root_.RealAlgebraic.matrixRealCoords N).surjective x
  rw [eval_rightTransAlgHom, eval_rightTransAlgHom, eval_rightTransAlgHom, Matrix.mul_assoc]

private lemma totalDegree_rightTransAlgHom_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (f : MvPolynomial (Fin (N * N)) ℝ) :
    (rightTransAlgHom M f).totalDegree ≤ f.totalDegree :=
  totalDegree_aeval_le_of_isHomogeneous_one _ (fun _ ↦
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun _ _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ _)
    f

private lemma continuous_matrixRealCoords (N : ℕ) :
    Continuous (_root_.RealAlgebraic.matrixRealCoords N) := by
  have heq : (_root_.RealAlgebraic.matrixRealCoords N : Matrix (Fin N) (Fin N) ℝ → _) =
      _root_.RealAlgebraic.matrixRealCoordsCLE N :=
    funext fun A ↦ (_root_.RealAlgebraic.matrixRealCoordsCLE_apply N A).symm
  rw [heq]; exact (_root_.RealAlgebraic.matrixRealCoordsCLE N).continuous

private lemma isTopologicalGroup_orthogonalGroup (N : ℕ) :
    IsTopologicalGroup (Matrix.orthogonalGroup (Fin N) ℝ) where
  continuous_mul :=
    ((continuous_subtypeVal.comp continuous_fst).matrix_mul
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    have hstar : (fun g : Matrix.orthogonalGroup (Fin N) ℝ ↦ star g.val) = fun g ↦ g.valᵀ :=
      funext fun g ↦ by rw [Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hstar]
    exact (continuous_matrix fun i j ↦ (continuous_apply i).comp (continuous_apply j)).comp
      continuous_subtypeVal

private lemma compactSpace_orthogonalGroup (N : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin N) ℝ) := by
  have hcomp_mat :
      IsCompact (Matrix.orthogonalGroup (Fin N) ℝ : Set (Matrix (Fin N) (Fin N) ℝ)) := by
    have hpre : ((_root_.RealAlgebraic.matrixRealCoordsCLE N) ⁻¹'
        _root_.RealAlgebraic.orthogonalGroupLocus N) =
        (Matrix.orthogonalGroup (Fin N) ℝ : Set (Matrix (Fin N) (Fin N) ℝ)) := by
      ext A; simp
    rw [← hpre]
    have hcl := (_root_.RealAlgebraic.matrixRealCoordsCLE N).toHomeomorph.isClosedEmbedding
    exact hcl.isCompact_preimage (_root_.RealAlgebraic.isCompact_orthogonalGroupLocus N)
  exact isCompact_iff_compactSpace.mp hcomp_mat

private lemma exists_rightInvariant_poly_sep {N : ℕ}
    (K : Subgroup (Matrix.orthogonalGroup (Fin N) ℝ))
    (hK : IsClosed (K : Set (Matrix.orthogonalGroup (Fin N) ℝ)))
    {g₀ : Matrix.orthogonalGroup (Fin N) ℝ} (hg₀ : g₀ ∉ K) :
    ∃ r : MvPolynomial (Fin (N * N)) ℝ,
      (∀ k : K, rightTransAlgHom k.val.val r = r) ∧
      MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N 1) r = 0 ∧
      MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N g₀.val) r ≠ 0 := by
  have : IsTopologicalGroup (Matrix.orthogonalGroup (Fin N) ℝ) :=
    isTopologicalGroup_orthogonalGroup N
  have : CompactSpace (Matrix.orthogonalGroup (Fin N) ℝ) := compactSpace_orthogonalGroup N
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK.isCompact
  borelize ↥K
  have hg₀K_cl :
      IsClosed ((fun k : Matrix.orthogonalGroup (Fin N) ℝ ↦ g₀ * k) '' (K : Set _)) :=
    (hK.isCompact.image (continuous_const.mul continuous_id)).isClosed
  have hdisj : Disjoint (K : Set (Matrix.orthogonalGroup (Fin N) ℝ))
      ((fun k ↦ g₀ * k) '' (K : Set _)) := by
    rw [Set.disjoint_left]; rintro x hx ⟨k, hk, rfl⟩
    exact hg₀ (by simpa using K.mul_mem hx (K.inv_mem hk))
  obtain ⟨ψ, hψ0, hψ1, _⟩ := exists_continuous_zero_one_of_isClosed hK hg₀K_cl hdisj
  obtain ⟨p, hp_bound⟩ := exists_mvPoly_approx_of_injective
    (fun g : Matrix.orthogonalGroup (Fin N) ℝ ↦ _root_.RealAlgebraic.matrixRealCoords N g.val)
    ((continuous_matrixRealCoords N).comp continuous_subtypeVal)
    (fun _ _ h ↦ Subtype.ext ((_root_.RealAlgebraic.matrixRealCoords N).injective h))
    ψ (show (0 : ℝ) < 1 / 4 by norm_num)
  let μ : Measure ↥K := TauCeti.haarProb ↥K
  let q : MvPolynomial (Fin (N * N)) ℝ :=
    ∑ α ∈ monomialsOfDegLe (N * N) p.totalDegree,
      MvPolynomial.monomial α (∫ k : K, (rightTransAlgHom k.val.val p).coeff α ∂μ)
  have hint_coeff : ∀ α : Fin (N * N) →₀ ℕ,
      Integrable (fun k : K ↦ (rightTransAlgHom k.val.val p).coeff α) μ := fun α ↦ by
    have hcont : Continuous fun k : K ↦ (rightTransAlgHom k.val.val p).coeff α := by
      simp_rw [coeff_rightTransAlgHom]
      exact (MvPolynomial.continuous_eval _).comp
        ((continuous_matrixRealCoords N).comp (continuous_subtypeVal.comp continuous_subtypeVal))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq_eval : ∀ X : Matrix (Fin N) (Fin N) ℝ,
      MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N X) q =
        ∫ k : K, MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N
            (X * k.val.val)) p ∂μ := by
    intro X
    simp only [q, map_sum, MvPolynomial.eval_monomial]
    have h1 : ∀ α ∈ monomialsOfDegLe (N * N) p.totalDegree,
        (∫ k : K, (rightTransAlgHom k.val.val p).coeff α ∂μ) *
          (α.prod fun i e ↦ _root_.RealAlgebraic.matrixRealCoords N X i ^ e) =
        ∫ k : K, (rightTransAlgHom k.val.val p).coeff α *
          (∏ i : Fin (N * N), _root_.RealAlgebraic.matrixRealCoords N X i ^ α i) ∂μ := by
      intro α _; rw [← integral_mul_const]; congr 1; ext k; congr 1; rw [Finsupp.prod]
      exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [Finset.sum_congr rfl h1, ← integral_sum_finset _ _ fun α _ ↦ (hint_coeff α).mul_const _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [← eval_eq_sum_monomialsOfDegLe (totalDegree_rightTransAlgHom_le k.val.val p),
      eval_rightTransAlgHom]
  have hq_inv : ∀ k₀ : K, rightTransAlgHom k₀.val.val q = q := fun k₀ ↦ by
    apply MvPolynomial.funext; intro x
    obtain ⟨X, rfl⟩ := (_root_.RealAlgebraic.matrixRealCoords N).surjective x
    rw [eval_rightTransAlgHom, hq_eval, hq_eval]
    have hassoc : (fun k : K ↦
        MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N
            (X * k₀.val.val * k.val.val)) p) =
        fun k : K ↦ MvPolynomial.eval
          (_root_.RealAlgebraic.matrixRealCoords N (X * (k₀ * k).val.val)) p := by
      ext k; simp [Matrix.mul_assoc]
    rw [hassoc]
    exact MeasureTheory.integral_mul_left_eq_self
      (fun k : K ↦ MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N (X * k.val.val)) p) k₀
  have hint_ev : ∀ X : Matrix (Fin N) (Fin N) ℝ,
      Integrable (fun k : K ↦
        MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N (X * k.val.val)) p) μ := fun X ↦
    ((MvPolynomial.continuous_eval p).comp
      ((continuous_matrixRealCoords N).comp
        (continuous_const.matrix_mul
          (continuous_subtypeVal.comp continuous_subtypeVal)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hq1_le : MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N 1) q ≤ 1 / 4 := by
    rw [hq_eval]
    have hle : ∀ k : K,
        MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N (1 * k.val.val)) p ≤ 1 / 4 :=
          fun k ↦ by
      have hk := hp_bound k.val
      rw [hψ0 k.property, Pi.zero_apply, sub_zero] at hk; rw [Matrix.one_mul]
      exact le_of_lt (lt_of_le_of_lt (le_abs_self _) hk)
    calc ∫ k : K, MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N (1 * k.val.val)) p ∂μ
        ≤ ∫ _ : K, (1 / 4 : ℝ) ∂μ := integral_mono (hint_ev 1) (integrable_const _) hle
      _ = 1 / 4 := by simp [μ]
  have hqg0_ge : 3 / 4 ≤ MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N g₀.val) q := by
    rw [hq_eval]
    have hge : ∀ k : K,
        3 / 4 ≤ MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N
            (g₀.val * k.val.val)) p :=
          fun k ↦ by
      have hk := hp_bound (g₀ * k.val)
      rw [hψ1 ⟨k.val, k.property, rfl⟩, Pi.one_apply] at hk
      have hlow : -(1 / 4 : ℝ) <
          MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N (g₀ * k.val).val) p - 1 :=
        (abs_lt.mp hk).1
      change 3 / 4 ≤ MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N (g₀ * k.val).val) p
      linarith
    calc (3 / 4 : ℝ) = ∫ _ : K, (3 / 4 : ℝ) ∂μ := by simp [μ]
      _ ≤ ∫ k : K, MvPolynomial.eval
            (_root_.RealAlgebraic.matrixRealCoords N (g₀.val * k.val.val)) p ∂μ :=
          integral_mono (integrable_const _) (hint_ev g₀.val) hge
  let r : MvPolynomial (Fin (N * N)) ℝ :=
    q - MvPolynomial.C (MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N 1) q)
  refine ⟨r, fun k ↦ by simp [r, map_sub, hq_inv k], by simp [r], ?_⟩
  simp only [r, map_sub, MvPolynomial.eval_C]; linarith

private lemma exists_fin_rightInvariant_generators {N : ℕ}
    (K : Subgroup (Matrix.orthogonalGroup (Fin N) ℝ))
    (hK : IsClosed (K : Set (Matrix.orthogonalGroup (Fin N) ℝ))) :
    ∃ (m : ℕ) (r : Fin m → MvPolynomial (Fin (N * N)) ℝ),
      (∀ (j : Fin m) (k : K), rightTransAlgHom k.val.val (r j) = r j) ∧
      (∀ j : Fin m, MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N 1) (r j) = 0) ∧
      ∀ g : Matrix.orthogonalGroup (Fin N) ℝ,
        (∀ j : Fin m, MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N g.val) (r j) = 0) ↔
          g ∈ K := by
  classical
  let S_K : Set (MvPolynomial (Fin (N * N)) ℝ) :=
    {f | (∀ k : K, rightTransAlgHom k.val.val f = f) ∧
      MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N 1) f = 0}
  obtain ⟨G, hG_sub, hG_span⟩ := exists_finset_subset_ideal_span_eq S_K
  let e : Fin G.card ≃ G := G.equivFin.symm
  refine ⟨G.card, fun j ↦ (e j).val,
    fun j ↦ (hG_sub (e j).property).1, fun j ↦ (hG_sub
        (e j).property).2, fun g ↦ ⟨fun hvan ↦ ?_, fun hg j ↦ ?_⟩⟩
  · by_contra hgK
    obtain ⟨p, hp_inv, hp1, hpg⟩ := exists_rightInvariant_poly_sep K hK hgK
    have hp_mem : p ∈ Ideal.span (G : Set (MvPolynomial (Fin (N * N)) ℝ)) :=
      hG_span.symm ▸ Ideal.subset_span ⟨hp_inv, hp1⟩
    refine hpg (Submodule.span_induction (p := fun q _ ↦
      MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N g.val) q = 0)
      (fun q hq ↦ by simpa using hvan (e.symm ⟨q, hq⟩)) (by simp)
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hp_mem)
  · calc MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N g.val) (e j).val
        = MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N (1 * g.val)) (e j).val := by
          rw [Matrix.one_mul]
      _ = MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N 1)
            (rightTransAlgHom g.val (e j).val) := (eval_rightTransAlgHom g.val 1 (e j).val).symm
      _ = MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N 1) (e j).val := by
          rw [(hG_sub (e j).property).1 ⟨g, hg⟩]
      _ = 0 := (hG_sub (e j).property).2

/-- **Chevalley's real-algebraic theorem for closed orthogonal subgroups**: every closed subgroup
`K ≤ Matrix.orthogonalGroup (Fin N) ℝ` maps under `RealAlgebraic.matrixRealCoords N` onto a real
algebraic subset of `Fin (N * N) → ℝ`. -/
theorem isAlgebraicSet_of_isClosed_subgroup_orthogonal
    {N : ℕ} (K : Subgroup (Matrix.orthogonalGroup (Fin N) ℝ))
    (hK : IsClosed (K : Set (Matrix.orthogonalGroup (Fin N) ℝ))) :
    MvPolynomial.IsAlgebraicSet ℝ
      ((_root_.RealAlgebraic.matrixRealCoords N ∘ Subtype.val) ''
        (K : Set (Matrix.orthogonalGroup (Fin N) ℝ))) := by
  obtain ⟨m, r, _, _, hr_iff⟩ := exists_fin_rightInvariant_generators K hK
  have heq : ((_root_.RealAlgebraic.matrixRealCoords N ∘ Subtype.val) ''
      (K : Set (Matrix.orthogonalGroup (Fin N) ℝ))) =
      _root_.RealAlgebraic.orthogonalGroupLocus N ∩
        {x : Fin (N * N) → ℝ | ∀ j : Fin m, MvPolynomial.eval x (r j) = 0} := by
    ext x; constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨_root_.RealAlgebraic.matrixRealCoords_mem_orthogonalGroupLocus_iff.mpr g.property,
        fun j ↦ (hr_iff g).mpr hg j⟩
    · rintro ⟨hxO, hxr⟩
      let g : Matrix.orthogonalGroup (Fin N) ℝ :=
        ⟨(_root_.RealAlgebraic.matrixRealCoords N).symm x,
          _root_.RealAlgebraic.mem_orthogonalGroupLocus_iff.mp hxO⟩
      have hgx : _root_.RealAlgebraic.matrixRealCoords N g.val = x :=
        (_root_.RealAlgebraic.matrixRealCoords N).apply_symm_apply x
      exact ⟨g, (hr_iff g).mp fun j ↦ by simpa [hgx] using hxr j, hgx⟩
  rw [heq]
  exact (_root_.RealAlgebraic.isAlgebraicSet_orthogonalGroupLocus N).inter
    (MvPolynomial.isAlgebraicSet_iff_exists_fin_eval_eq_zero.mpr ⟨m, r, rfl⟩)

private noncomputable def polySpaceEquiv (N m d : ℕ)
    (e : (Fin m × monomialsOfDegLe (N * N) d) ≃
      Fin (Fintype.card (Fin m × monomialsOfDegLe (N * N) d))) :
    (Fin m → MvPolynomial.restrictTotalDegree (Fin (N * N)) ℝ d) ≃ₗ[ℝ]
      (Fin (Fintype.card (Fin m × monomialsOfDegLe (N * N) d)) → ℝ) where
  toFun f a := (f (e.symm a).1).val.coeff (e.symm a).2.val
  invFun v j :=
    ⟨∑ α : monomialsOfDegLe (N * N) d, MvPolynomial.monomial α.val (v (e (j, α))), by
      rw [MvPolynomial.mem_restrictTotalDegree]
      refine totalDegree_sum_le Finset.univ _ d fun α _ ↦ ?_
      by_cases h0 : v (e (j, α)) = 0
      · simp [h0]
      · rw [MvPolynomial.totalDegree_monomial _ h0]; exact mem_monomialsOfDegLe_iff.mp α.property⟩
  left_inv f := by
    classical
    ext j α
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Equiv.symm_apply_apply]
    by_cases hα : α ∈ monomialsOfDegLe (N * N) d
    · rw [Finset.sum_eq_single ⟨α, hα⟩]
      · simp
      · intro β _ hβα; simp [show α ≠ β.val from fun h ↦ hβα (Subtype.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · symm; by_contra hc
        exact hα (support_subset_monomialsOfDegLe
          ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp (f j).property)
          (MvPolynomial.mem_support_iff.mpr hc))
      · intro β _; simp [show α ≠ β.val from fun h ↦ hα (h.symm ▸ β.property)]
  right_inv v := by
    classical
    ext a
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single (e.symm a).2]
    · simp
    · intro β _ hβ; simp [hβ.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  map_add' f₁ f₂ := by
    ext a; exact map_add (MvPolynomial.lcoeff ℝ (e.symm a).2.val)
      (f₁ (e.symm a).1).val (f₂ (e.symm a).1).val
  map_smul' c f := by
    ext a; exact map_smul (MvPolynomial.lcoeff ℝ (e.symm a).2.val) c (f (e.symm a).1).val

private lemma polySpace_rightTrans_intertwine (N m d : ℕ)
    (e : (Fin m × monomialsOfDegLe (N * N) d) ≃
      Fin (Fintype.card (Fin m × monomialsOfDegLe (N * N) d)))
    (g : Matrix.orthogonalGroup (Fin N) ℝ)
    (f : Fin m → MvPolynomial.restrictTotalDegree (Fin (N * N)) ℝ d)
    (a : Fin (Fintype.card (Fin m × monomialsOfDegLe (N * N) d))) :
    (∑ b, MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N g.val)
      (if (e.symm a).1 = (e.symm b).1 then
        (univRightTrans N (MvPolynomial.monomial (e.symm b).2.val 1)).coeff (e.symm a).2.val
      else 0) * polySpaceEquiv N m d e f b) =
      (rightTransAlgHom g.val (f (e.symm a).1).val).coeff (e.symm a).2.val := by
  classical
  have hdecomp : (f (e.symm a).1).val = ∑ β ∈ monomialsOfDegLe (N * N) d,
      ((f (e.symm a).1).val.coeff β) • MvPolynomial.monomial β (1 : ℝ) := by
    have hsup : (f (e.symm a).1).val.support ⊆ monomialsOfDegLe (N * N) d :=
      support_subset_monomialsOfDegLe
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp (f (e.symm a).1).property)
    conv_lhs => rw [(f (e.symm a).1).val.as_sum]
    refine (Finset.sum_subset hsup fun α _ hα ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hα, map_zero]).trans
      (Finset.sum_congr rfl fun α _ ↦ ?_)
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single (e.symm a).1]
  · conv_rhs => rw [hdecomp, map_sum, MvPolynomial.coeff_sum]
    have hlhs : (∑ β : monomialsOfDegLe (N * N) d,
        MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N g.val)
          (if (e.symm a).1 = (e.symm (e ((e.symm a).1, β))).1 then
            (univRightTrans N (MvPolynomial.monomial (e.symm (e ((e.symm a).1, β))).2.val 1)).coeff
              (e.symm a).2.val
          else 0) * polySpaceEquiv N m d e f (e ((e.symm a).1, β))) =
        ∑ β ∈ monomialsOfDegLe (N * N) d,
          MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N g.val)
            ((univRightTrans N (MvPolynomial.monomial β 1)).coeff (e.symm a).2.val) *
            (f (e.symm a).1).val.coeff β := by
      conv_rhs =>
        rw [← Finset.sum_coe_sort (monomialsOfDegLe (N * N) d) fun β ↦
          MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N g.val)
            ((univRightTrans N (MvPolynomial.monomial β 1)).coeff (e.symm a).2.val) *
            (f (e.symm a).1).val.coeff β]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [polySpaceEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Equiv.symm_apply_apply, ↓reduceIte]
    rw [hlhs]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_smul, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul,
      coeff_rightTransAlgHom, mul_comm]
  · intro j₂ _ hj₂
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [Equiv.symm_apply_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hj₂),
      map_zero, zero_mul]
  · intro hj₁; exact absurd (Finset.mem_univ _) hj₁

/-- **Chevalley's stabilizer theorem for closed orthogonal subgroups**: every closed subgroup
`K ≤ Matrix.orthogonalGroup (Fin N) ℝ` is the exact stabilizer of a vector `v₀ : Fin M → ℝ` under
a polynomial linear representation `ρ : O(N) →* End_ℝ(Fin M → ℝ)`. -/
theorem exists_polynomial_action_stabilizer_eq
    {N : ℕ} (K : Subgroup (Matrix.orthogonalGroup (Fin N) ℝ))
    (hK : IsClosed (K : Set (Matrix.orthogonalGroup (Fin N) ℝ))) :
    ∃ (M : ℕ) (P : Fin M → Fin M → MvPolynomial (Fin (N * N)) ℝ)
      (ρ : Matrix.orthogonalGroup (Fin N) ℝ →* ((Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ)))
      (v₀ : Fin M → ℝ),
      (∀ (g : Matrix.orthogonalGroup (Fin N) ℝ) (v : Fin M → ℝ) (i : Fin M),
        ρ g v i = ∑ j : Fin M,
          MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N g.val) (P i j) * v j) ∧
      ∀ g : Matrix.orthogonalGroup (Fin N) ℝ, ρ g v₀ = v₀ ↔ g ∈ K := by
  classical
  obtain ⟨m, r, hr_inv, hr_one, hr_iff⟩ := exists_fin_rightInvariant_generators K hK
  let d : ℕ := Finset.univ.sup fun j : Fin m ↦ (r j).totalDegree
  let ι := Fin m × monomialsOfDegLe (N * N) d
  let M : ℕ := Fintype.card ι
  let e : ι ≃ Fin M := Fintype.equivFin ι
  let P : Fin M → Fin M → MvPolynomial (Fin (N * N)) ℝ := fun a b ↦
    if (e.symm a).1 = (e.symm b).1 then
      (univRightTrans N (MvPolynomial.monomial (e.symm b).2.val 1)).coeff (e.symm a).2.val
    else 0
  let Φ := polySpaceEquiv N m d e
  let actPoly (g : Matrix.orthogonalGroup (Fin N) ℝ)
      (f : Fin m → MvPolynomial.restrictTotalDegree (Fin (N * N)) ℝ d) :
      Fin m → MvPolynomial.restrictTotalDegree (Fin (N * N)) ℝ d := fun j ↦
    ⟨rightTransAlgHom g.val (f j).val, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr <|
      (totalDegree_rightTransAlgHom_le g.val (f j).val).trans
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp (f j).property)⟩
  let matAct (g : Matrix.orthogonalGroup (Fin N) ℝ) : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ) :=
    { toFun := fun v a ↦
        ∑ b : Fin M, MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N g.val) (P a b) * v b
      map_add' := fun _ _ ↦ by ext a; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hinter : ∀ g f, matAct g (Φ f) = Φ (actPoly g f) := fun g f ↦
    funext fun a ↦ polySpace_rightTrans_intertwine N m d e g f a
  let ρ : Matrix.orthogonalGroup (Fin N) ℝ →* ((Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ)) :=
    { toFun := matAct
      map_one' := LinearMap.ext fun v ↦ by
        have hv : v = Φ (Φ.symm v) := (Φ.apply_symm_apply v).symm
        change matAct 1 v = v
        rw [hv, hinter]
        congr 1; funext j; exact Subtype.ext (rightTransAlgHom_one _)
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun v ↦ by
        have hv : v = Φ (Φ.symm v) := (Φ.apply_symm_apply v).symm
        change matAct (g₁ * g₂) v = matAct g₁ (matAct g₂ v)
        rw [hv, hinter, hinter, hinter]
        congr 1; funext j; exact Subtype.ext (rightTransAlgHom_mul _ _ _) }
  let f₀ : Fin m → MvPolynomial.restrictTotalDegree (Fin (N * N)) ℝ d := fun j ↦
    ⟨r j, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      (Finset.le_sup (f := fun j : Fin m ↦ (r j).totalDegree) (Finset.mem_univ j))⟩
  refine ⟨M, P, ρ, Φ f₀, fun g v i ↦ rfl, fun g ↦ ⟨fun hstab ↦ ?_, fun hg ↦ ?_⟩⟩
  · have hstab' : matAct g (Φ f₀) = Φ f₀ := hstab
    have hact : actPoly g f₀ = f₀ := Φ.injective ((hinter g f₀).symm.trans hstab')
    have hfix : ∀ j : Fin m, rightTransAlgHom g.val (r j) = r j := fun j ↦
      congrArg Subtype.val (congrFun hact j)
    refine (hr_iff g).mp fun j ↦ ?_
    calc MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N g.val) (r j)
        = MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N (1 * g.val)) (r j) := by
          rw [Matrix.one_mul]
      _ = MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N 1)
            (rightTransAlgHom g.val (r j)) := (eval_rightTransAlgHom g.val 1 (r j)).symm
      _ = MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N 1) (r j) := by rw [hfix j]
      _ = 0 := hr_one j
  · change matAct g (Φ f₀) = Φ f₀
    rw [hinter]; congr 1; funext j; exact Subtype.ext (hr_inv j ⟨g, hg⟩)

end ChevalleyOrthogonal

/-! ### 3. Hilbert finiteness and polynomial orbit separation for compact linear groups -/

section CompactLinearInvariants

private noncomputable def linActAlgHom {M : ℕ} (L : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ)) :
    MvPolynomial (Fin M) ℝ →ₐ[ℝ] MvPolynomial (Fin M) ℝ :=
  MvPolynomial.aeval fun i ↦
    ∑ j : Fin M, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j

private noncomputable def univLinAct (M : ℕ) :
    MvPolynomial (Fin M) ℝ →ₐ[ℝ] MvPolynomial (Fin M) (MvPolynomial (Fin (M * M)) ℝ) :=
  MvPolynomial.aeval fun i ↦
    ∑ j : Fin M, MvPolynomial.C (MvPolynomial.X (finProdFinEquiv (i, j))) * MvPolynomial.X j

private lemma map_eval_univLinAct {M : ℕ} (L : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (f : MvPolynomial (Fin M) ℝ) :
    let coords : Fin (M * M) → ℝ := fun k ↦
      let ij := finProdFinEquiv.symm k
      L (Pi.single ij.2 1) ij.1
    MvPolynomial.map (MvPolynomial.eval coords) (univLinAct M f) = linActAlgHom L f := by
  intro coords
  let ψ : MvPolynomial (Fin M) ℝ →ₐ[ℝ] MvPolynomial (Fin M) ℝ :=
    (MvPolynomial.mapAlgHom (MvPolynomial.aeval coords)).comp (univLinAct M)
  have hψ : ψ = linActAlgHom L := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [ψ, AlgHom.comp_apply, univLinAct, linActAlgHom, MvPolynomial.aeval_X, map_sum,
      map_mul, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C, MvPolynomial.map_X]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    change MvPolynomial.aeval coords (MvPolynomial.X (finProdFinEquiv (i, j))) = _
    rw [MvPolynomial.aeval_X]
    dsimp only [coords]
    rw [finProdFinEquiv.symm_apply_apply]
  simpa [ψ, MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] using
    AlgHom.congr_fun hψ f

private lemma eval_linActAlgHom {M : ℕ} (L : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (x : Fin M → ℝ) (f : MvPolynomial (Fin M) ℝ) :
    MvPolynomial.eval x (linActAlgHom L f) = MvPolynomial.eval (L x) f := by
  let φ₁ : MvPolynomial (Fin M) ℝ →ₐ[ℝ] ℝ := (MvPolynomial.aeval x).comp (linActAlgHom L)
  let φ₂ : MvPolynomial (Fin M) ℝ →ₐ[ℝ] ℝ := MvPolynomial.aeval (L x)
  have hφ : φ₁ = φ₂ := by
    apply MvPolynomial.algHom_ext; intro i
    have hx : x = ∑ j : Fin M, x j • Pi.single (M := fun _ : Fin M ↦ ℝ) j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    simp only [φ₁, φ₂, AlgHom.comp_apply, linActAlgHom, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    conv_rhs => rw [hx, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simpa [φ₁, φ₂, MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] using
    AlgHom.congr_fun hφ f

private lemma totalDegree_linActAlgHom_le {M : ℕ} (L : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (f : MvPolynomial (Fin M) ℝ) :
    (linActAlgHom L f).totalDegree ≤ f.totalDegree :=
  totalDegree_aeval_le_of_isHomogeneous_one _ (fun _ ↦
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun _ _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ _)
    f

private lemma isHomogeneous_linActAlgHom {M n : ℕ} (L : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    {f : MvPolynomial (Fin M) ℝ} (hf : f.IsHomogeneous n) :
    (linActAlgHom L f).IsHomogeneous n := by
  have h := hf.aeval (fun i ↦ ∑ j : Fin M, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j)
    (fun _ ↦ MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun _ _ ↦
      MvPolynomial.isHomogeneous_C_mul_X _ _)
  rw [one_mul] at h; exact h

private noncomputable def compactReynolds {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H] {M : ℕ}
    (ρ : H →* ((Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ))) (f : MvPolynomial (Fin M) ℝ) :
    MvPolynomial (Fin M) ℝ :=
  ∑ α ∈ monomialsOfDegLe M f.totalDegree,
    MvPolynomial.monomial α
      (∫ h : H, (linActAlgHom (ρ h) f).coeff α ∂TauCeti.haarProb H)

private lemma integrable_coeff_linActAlgHom {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H] {M : ℕ}
    (ρ : H →* ((Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ)))
    (hρ : Continuous fun p : H × (Fin M → ℝ) ↦ ρ p.1 p.2)
    (f : MvPolynomial (Fin M) ℝ) (α : Fin M →₀ ℕ) :
    Integrable (fun h : H ↦ (linActAlgHom (ρ h) f).coeff α) (TauCeti.haarProb H) := by
  have hcoords : Continuous fun h : H ↦ fun k : Fin (M * M) ↦
      let ij := finProdFinEquiv.symm k
      ρ h (Pi.single ij.2 1) ij.1 :=
    continuous_pi fun k ↦
      (continuous_apply (finProdFinEquiv.symm k).1).comp
        (hρ.comp (continuous_id.prodMk continuous_const))
  have hcont : Continuous fun h : H ↦ (linActAlgHom (ρ h) f).coeff α := by
    have heq : (fun h : H ↦ (linActAlgHom (ρ h) f).coeff α) =
        fun h : H ↦ MvPolynomial.eval
          (fun k : Fin (M * M) ↦
            let ij := finProdFinEquiv.symm k
            ρ h (Pi.single ij.2 1) ij.1)
          ((univLinAct M f).coeff α) := by
      ext h; rw [← map_eval_univLinAct (ρ h) f, MvPolynomial.coeff_map]
    rw [heq]; exact (MvPolynomial.continuous_eval _).comp hcoords
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma eval_compactReynolds {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H] {M : ℕ}
    (ρ : H →* ((Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ)))
    (hρ : Continuous fun p : H × (Fin M → ℝ) ↦ ρ p.1 p.2)
    (f : MvPolynomial (Fin M) ℝ) (x : Fin M → ℝ) :
    MvPolynomial.eval x (compactReynolds ρ f) =
      ∫ h : H, MvPolynomial.eval (ρ h x) f ∂TauCeti.haarProb H := by
  simp only [compactReynolds, map_sum, MvPolynomial.eval_monomial]
  have h1 : ∀ α ∈ monomialsOfDegLe M f.totalDegree,
      (∫ h : H, (linActAlgHom (ρ h) f).coeff α ∂TauCeti.haarProb H) *
        (α.prod fun i e ↦ x i ^ e) =
      ∫ h : H, (linActAlgHom (ρ h) f).coeff α * (∏ i : Fin M, x i ^ α i)
        ∂TauCeti.haarProb H := by
    intro α _; rw [← integral_mul_const]; congr 1; ext h; congr 1; rw [Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [Finset.sum_congr rfl h1,
    ← integral_sum_finset _ _ fun α _ ↦ (integrable_coeff_linActAlgHom ρ hρ f α).mul_const _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only
  rw [← eval_eq_sum_monomialsOfDegLe (totalDegree_linActAlgHom_le (ρ h) f), eval_linActAlgHom]

private lemma compactReynolds_invariant {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H] {M : ℕ}
    (ρ : H →* ((Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ)))
    (hρ : Continuous fun p : H × (Fin M → ℝ) ↦ ρ p.1 p.2)
    (f : MvPolynomial (Fin M) ℝ) (h₀ : H) (x : Fin M → ℝ) :
    MvPolynomial.eval (ρ h₀ x) (compactReynolds ρ f) =
      MvPolynomial.eval x (compactReynolds ρ f) := by
  rw [eval_compactReynolds ρ hρ, eval_compactReynolds ρ hρ]
  have heq : (fun h : H ↦ MvPolynomial.eval (ρ h (ρ h₀ x)) f) =
      fun h : H ↦ MvPolynomial.eval (ρ (h * h₀) x) f := funext fun h ↦ by simp [map_mul]
  rw [heq]
  exact MeasureTheory.integral_mul_right_eq_self (fun h : H ↦ MvPolynomial.eval (ρ h x) f) h₀

private lemma isHomogeneous_compactReynolds {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H] {M n : ℕ}
    (ρ : H →* ((Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ)))
    {f : MvPolynomial (Fin M) ℝ} (hf : f.IsHomogeneous n) :
    (compactReynolds ρ f).IsHomogeneous n := by
  refine MvPolynomial.IsHomogeneous.sum _ _ n fun α _ ↦ ?_
  by_cases hα : Finsupp.degree α = n
  · exact MvPolynomial.isHomogeneous_monomial _ hα
  · have hall : ∀ h : H, (linActAlgHom (ρ h) f).coeff α = 0 := fun h ↦
      (isHomogeneous_linActAlgHom (ρ h) hf).coeff_eq_zero hα
    simp only [hall, integral_zero, map_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ n

/-- **Hilbert's finiteness theorem for compact linear groups**: for any continuous linear action
of a compact Hausdorff topological group `H` on `Fin M → ℝ`, the subalgebra of `H`-invariant real
polynomials in `MvPolynomial (Fin M) ℝ` is finitely generated over `ℝ`. -/
theorem fg_invariantSubalgebra_compactLinear
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] {M : ℕ}
    (ρ : H →* ((Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ)))
    (hρ : Continuous fun p : H × (Fin M → ℝ) ↦ ρ p.1 p.2) :
    ∃ (P : ℕ) (p : Fin P → MvPolynomial (Fin M) ℝ),
      (∀ (j : Fin P) (h : H) (x : Fin M → ℝ),
        MvPolynomial.eval (ρ h x) (p j) = MvPolynomial.eval x (p j)) ∧
      ∀ f : MvPolynomial (Fin M) ℝ,
        (∀ (h : H) (x : Fin M → ℝ), MvPolynomial.eval (ρ h x) f = MvPolynomial.eval x f) →
        f ∈ Algebra.adjoin ℝ (Set.range p) := by
  classical
  borelize H
  let S := MvPolynomial (Fin M) ℝ
  let B : Subalgebra ℝ S :=
    { carrier := {f : S | ∀ (h : H) (x : Fin M → ℝ),
        MvPolynomial.eval (ρ h x) f = MvPolynomial.eval x f}
      mul_mem' := fun {a b} ha hb h x ↦ by simp [ha h x, hb h x]
      one_mem' := fun _ _ ↦ by simp
      add_mem' := fun {a b} ha hb h x ↦ by simp [ha h x, hb h x]
      zero_mem' := fun _ _ ↦ by simp
      algebraMap_mem' := fun c _ _ ↦ by
        change MvPolynomial.eval _ (MvPolynomial.C c) = MvPolynomial.eval _ (MvPolynomial.C c)
        simp }
  have hint_eval : ∀ (f : S) (x : Fin M → ℝ),
      Integrable (fun h : H ↦ MvPolynomial.eval (ρ h x) f) (TauCeti.haarProb H) := fun f x ↦
    ((MvPolynomial.continuous_eval f).comp
      (hρ.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  let E : S →ₗ[B] B :=
    { toFun := fun f ↦ ⟨compactReynolds ρ f, compactReynolds_invariant ρ hρ f⟩
      map_add' := fun f g ↦ Subtype.ext <| MvPolynomial.funext fun x ↦ by
        change MvPolynomial.eval x (compactReynolds ρ (f + g)) =
          MvPolynomial.eval x (compactReynolds ρ f + compactReynolds ρ g)
        rw [eval_compactReynolds ρ hρ, map_add, eval_compactReynolds ρ hρ,
          eval_compactReynolds ρ hρ]
        have hadd : (fun h : H ↦ MvPolynomial.eval (ρ h x) (f + g)) =
            fun h : H ↦ MvPolynomial.eval (ρ h x) f + MvPolynomial.eval (ρ h x) g :=
          funext fun h ↦ map_add _ f g
        rw [hadd]; exact integral_add (hint_eval f x) (hint_eval g x)
      map_smul' := fun b f ↦ Subtype.ext <| MvPolynomial.funext fun x ↦ by
        change MvPolynomial.eval x (compactReynolds ρ (b.val * f)) =
          MvPolynomial.eval x (b.val * compactReynolds ρ f)
        rw [eval_compactReynolds ρ hρ, map_mul, eval_compactReynolds ρ hρ, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
        dsimp only; rw [map_mul, b.property h x] }
  have hE_id : ∀ b : B, E b = b := fun b ↦ Subtype.ext <| MvPolynomial.funext fun x ↦ by
    change MvPolynomial.eval x (compactReynolds ρ b.val) = MvPolynomial.eval x b.val
    rw [eval_compactReynolds ρ hρ]; simp_rw [b.property _ x]; simp
  have hE_homog : ∀ (n : ℕ) (f : S),
      f ∈ MvPolynomial.homogeneousSubmodule (Fin M) ℝ n →
        (E f : S) ∈ MvPolynomial.homogeneousSubmodule (Fin M) ℝ n := fun n f hf ↦ by
    rw [MvPolynomial.mem_homogeneousSubmodule] at hf ⊢
    exact isHomogeneous_compactReynolds ρ hf
  have h𝒜0 : ∀ f ∈ MvPolynomial.homogeneousSubmodule (Fin M) ℝ 0,
      f ∈ (⊥ : Subalgebra ℝ S) := by
    intro f hf; rw [MvPolynomial.mem_homogeneousSubmodule] at hf
    have hfC : f = MvPolynomial.C (f.coeff 0) := by
      ext α; by_cases hα : α = 0
      · subst hα; simp
      · have hne : Finsupp.degree α ≠ 0 := by
          intro h0; apply hα; ext i; by_contra hi
          have hle : α i ≤ Finsupp.degree α := by
            rw [Finsupp.degree_apply]
            exact Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hi)
          have hpos : 0 < α i := Nat.pos_of_ne_zero hi
          omega
        rw [hf.coeff_eq_zero hne, MvPolynomial.coeff_C, ite_eq_right hα]
    rw [hfC]; exact Subalgebra.algebraMap_mem ⊥ (f.coeff 0)
  have : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin M) ℝ) := MvPolynomial.gradedAlgebra
  obtain ⟨s, hs⟩ := Subalgebra.fg_of_retraction_mem_grade
    (MvPolynomial.homogeneousSubmodule (Fin M) ℝ) h𝒜0 B E hE_id hE_homog
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, fun j ↦ (e j).val, fun j h x ↦ (hs ▸ Algebra.subset_adjoin (e j).property) h x,
    fun f hf ↦ ?_⟩
  have hrange : Set.range (fun j : Fin s.card ↦ (e j).val) = (s : Set S) := by
    ext q; exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).property, fun hq ↦ ⟨e.symm ⟨q, hq⟩, by simp⟩⟩
  rw [hrange, hs]; exact hf

/-- **Polynomial orbit separation for compact linear groups**: finitely many invariant real
polynomials separate the orbits of any continuous linear action of a compact Hausdorff group `H`
on `Fin M → ℝ`. -/
theorem exists_polynomial_orbit_separation
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] {M : ℕ}
    (ρ : H →* ((Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ)))
    (hρ : Continuous fun p : H × (Fin M → ℝ) ↦ ρ p.1 p.2) :
    ∃ (P : ℕ) (p : Fin P → MvPolynomial (Fin M) ℝ),
      (∀ (j : Fin P) (h : H) (x : Fin M → ℝ),
        MvPolynomial.eval (ρ h x) (p j) = MvPolynomial.eval x (p j)) ∧
      ∀ x y : Fin M → ℝ,
        (∀ j : Fin P, MvPolynomial.eval x (p j) = MvPolynomial.eval y (p j)) ↔
        ∃ h : H, ρ h x = y := by
  borelize H
  obtain ⟨P, p, hp_inv, hp_gen⟩ := fg_invariantSubalgebra_compactLinear ρ hρ
  refine ⟨P, p, hp_inv, fun x y ↦ ⟨fun heq ↦ ?_, fun ⟨h, hh⟩ j ↦ by rw [← hh, hp_inv j h x]⟩⟩
  by_contra hnot
  let Ox : Set (Fin M → ℝ) := Set.range fun h : H ↦ ρ h x
  let Oy : Set (Fin M → ℝ) := Set.range fun h : H ↦ ρ h y
  have hOx_cont : Continuous fun h : H ↦ ρ h x := hρ.comp (continuous_id.prodMk continuous_const)
  have hOy_cont : Continuous fun h : H ↦ ρ h y := hρ.comp (continuous_id.prodMk continuous_const)
  have hOx_comp : IsCompact Ox := isCompact_range hOx_cont
  have hOy_comp : IsCompact Oy := isCompact_range hOy_cont
  have hdisj : Disjoint Ox Oy := by
    rw [Set.disjoint_left]; rintro _ ⟨h₁, rfl⟩ ⟨h₂, h12⟩
    refine hnot ⟨h₂⁻¹ * h₁, ?_⟩
    have h12' : ρ h₁ x = ρ h₂ y := h12.symm
    calc ρ (h₂⁻¹ * h₁) x = ρ h₂⁻¹ (ρ h₁ x) := by simp [map_mul]
      _ = ρ h₂⁻¹ (ρ h₂ y) := by rw [h12']
      _ = ρ (h₂⁻¹ * h₂) y := by simp
      _ = y := by simp
  let Cset : Set (Fin M → ℝ) := Ox ∪ Oy
  have : CompactSpace Cset := isCompact_iff_compactSpace.mp (hOx_comp.union hOy_comp)
  obtain ⟨ϕ, hϕ0, hϕ1, _⟩ := exists_continuous_zero_one_of_isClosed
    (hOx_comp.isClosed.preimage (continuous_subtypeVal (p := (· ∈ Cset))))
    (hOy_comp.isClosed.preimage (continuous_subtypeVal (p := (· ∈ Cset))))
    (hdisj.preimage Subtype.val)
  obtain ⟨f, hf_bound⟩ := exists_mvPoly_approx_of_injective (Subtype.val : Cset → Fin M → ℝ)
    continuous_subtypeVal Subtype.val_injective ϕ (show (0 : ℝ) < 1 / 4 by norm_num)
  let q : MvPolynomial (Fin M) ℝ := compactReynolds ρ f
  have hqx_le : MvPolynomial.eval x q ≤ 1 / 4 := by
    rw [eval_compactReynolds ρ hρ]
    have hint : Integrable (fun h : H ↦ MvPolynomial.eval (ρ h x) f) (TauCeti.haarProb H) :=
      ((MvPolynomial.continuous_eval f).comp hOx_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hle : ∀ h : H, MvPolynomial.eval (ρ h x) f ≤ 1 / 4 := fun h ↦ by
      let z : Cset := ⟨ρ h x, Or.inl ⟨h, rfl⟩⟩
      have hz := hf_bound z
      rw [hϕ0 (show z.val ∈ Ox from ⟨h, rfl⟩), Pi.zero_apply, sub_zero] at hz
      exact le_of_lt (lt_of_le_of_lt (le_abs_self _) hz)
    calc ∫ h : H, MvPolynomial.eval (ρ h x) f ∂TauCeti.haarProb H
        ≤ ∫ _ : H, (1 / 4 : ℝ) ∂TauCeti.haarProb H := integral_mono hint (integrable_const _) hle
      _ = 1 / 4 := by simp
  have hqy_ge : 3 / 4 ≤ MvPolynomial.eval y q := by
    rw [eval_compactReynolds ρ hρ]
    have hint : Integrable (fun h : H ↦ MvPolynomial.eval (ρ h y) f) (TauCeti.haarProb H) :=
      ((MvPolynomial.continuous_eval f).comp hOy_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hge : ∀ h : H, 3 / 4 ≤ MvPolynomial.eval (ρ h y) f := fun h ↦ by
      let z : Cset := ⟨ρ h y, Or.inr ⟨h, rfl⟩⟩
      have hz := hf_bound z
      rw [hϕ1 (show z.val ∈ Oy from ⟨h, rfl⟩), Pi.one_apply] at hz
      have hlow : -(1 / 4 : ℝ) < MvPolynomial.eval (ρ h y) f - 1 := (abs_lt.mp hz).1
      linarith
    calc (3 / 4 : ℝ) = ∫ _ : H, (3 / 4 : ℝ) ∂TauCeti.haarProb H := by simp
      _ ≤ ∫ h : H, MvPolynomial.eval (ρ h y) f ∂TauCeti.haarProb H :=
          integral_mono (integrable_const _) hint hge
  have hq_eq : MvPolynomial.eval x q = MvPolynomial.eval y q :=
    Algebra.adjoin_induction (p := fun g _ ↦ MvPolynomial.eval x g = MvPolynomial.eval y g)
      (by rintro _ ⟨j, rfl⟩; exact heq j) (fun _ ↦ by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (hp_gen q (compactReynolds_invariant ρ hρ f))
  linarith

end CompactLinearInvariants

/-! ### 4. Semialgebraic model of restricted homogeneous orbit spaces and orbit-type strata -/

section HomogeneousOrbitModel

private lemma isAlgebraicSet_submodule {M : ℕ} (W : Submodule ℝ (Fin M → ℝ)) :
    MvPolynomial.IsAlgebraicSet ℝ (W : Set (Fin M → ℝ)) := by
  let b := Module.finBasis ℝ ((Fin M → ℝ) ⧸ W)
  let r : ℕ := Module.finrank ℝ ((Fin M → ℝ) ⧸ W)
  let L : (Fin M → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin r)).toLinearMap.comp
      (b.repr.toLinearMap.comp W.mkQ)
  let q : Fin r → MvPolynomial (Fin M) ℝ := fun i ↦
    ∑ j : Fin M, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j
  refine MvPolynomial.isAlgebraicSet_iff_exists_fin_eval_eq_zero.mpr ⟨r, q, ?_⟩
  ext v
  have hL : ∀ i : Fin r, MvPolynomial.eval v (q i) = L v i := fun i ↦ by
    have hv : v = ∑ j : Fin M, v j • Pi.single (M := fun _ : Fin M ↦ ℝ) j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    simp only [q, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    conv_rhs => rw [hv, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq, hL]
  constructor
  · intro hv i; simp [L, (Submodule.Quotient.mk_eq_zero W).mpr hv]
  · intro hv
    have hLv : L v = 0 := funext hv
    have hq0 : b.repr (W.mkQ v) = 0 :=
      (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin r)).injective (by simpa [L] using hLv)
    exact (Submodule.Quotient.mk_eq_zero W).mp (b.repr.injective (by simpa using hq0))

/-- **Semialgebraic model of a restricted homogeneous space and its orbit-type closures**: for a
compact finite-dimensional real Lie group `G` and closed subgroups `H, L ≤ G`, the orbit space
`(G ⧸ L) / H` admits a homeomorphism onto a compact semialgebraic subset `Y ⊆ Fin P → ℝ` sending
each closed orbit-type stratum `((G ⧸ L) / H)_{(≥ K)}` (for closed `K ≤ H`) to a compact closed
semialgebraic subset of `Y`. -/
theorem exists_semialgebraic_homogeneous_orbit_model
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H L : Subgroup G) (hH : IsClosed (H : Set G)) (hL : IsClosed (L : Set G)) :
    let _ : MulAction H (G ⧸ L) := MulAction.compHom (G ⧸ L) H.subtype
    ∃ (P : ℕ) (Y : Set (Fin P → ℝ))
      (θ : MulAction.orbitRel.Quotient H (G ⧸ L) ≃ₜ Y),
      IsCompact Y ∧ TauCeti.IsSemialgebraic Y ∧
      ∀ (K : Subgroup H), IsClosed (K : Set H) →
        let S_K : Set (MulAction.orbitRel.Quotient H (G ⧸ L)) :=
          {q | ∃ x : G ⧸ L, Quotient.mk (MulAction.orbitRel H (G ⧸ L)) x = q ∧
            Subgroup.IsSubconjugate K (MulAction.stabilizer H x)}
        IsCompact ((Subtype.val ∘ θ) '' S_K) ∧
        IsClosed ((Subtype.val ∘ θ) '' S_K) ∧
        TauCeti.IsSemialgebraic ((Subtype.val ∘ θ) '' S_K) := by
  let _ : MulAction H (G ⧸ L) := MulAction.compHom (G ⧸ L) H.subtype
  have : T2Space G := hG.t2Space
  have : IsTopologicalGroup G := hG.isTopologicalGroup
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨N, ρG, hρG_cont, hρG_inj⟩ := exists_faithful_orthogonal_embedding hG
  let Gtilde : Subgroup (Matrix.orthogonalGroup (Fin N) ℝ) := ρG.range
  let Htilde : Subgroup (Matrix.orthogonalGroup (Fin N) ℝ) := H.map ρG
  let Ltilde : Subgroup (Matrix.orthogonalGroup (Fin N) ℝ) := L.map ρG
  let Gcoords : Set (Fin (N * N) → ℝ) :=
    (_root_.RealAlgebraic.matrixRealCoords N ∘ Subtype.val) ''
      (Gtilde : Set (Matrix.orthogonalGroup (Fin N) ℝ))
  let Hcoords : Set (Fin (N * N) → ℝ) :=
    (_root_.RealAlgebraic.matrixRealCoords N ∘ Subtype.val) ''
      (Htilde : Set (Matrix.orthogonalGroup (Fin N) ℝ))
  have hGcoords_sa : TauCeti.IsSemialgebraic Gcoords :=
    (isAlgebraicSet_of_isClosed_subgroup_orthogonal Gtilde
      (isCompact_range hρG_cont).isClosed).isSemialgebraic
  have hHcoords_sa : TauCeti.IsSemialgebraic Hcoords :=
    (isAlgebraicSet_of_isClosed_subgroup_orthogonal Htilde
      (hH.isCompact.image hρG_cont).isClosed).isSemialgebraic
  obtain ⟨M, Pmat, α, v₀, hα_poly, hα_stab⟩ :=
    exists_polynomial_action_stabilizer_eq Ltilde (hL.isCompact.image hρG_cont).isClosed
  have hα_cont : Continuous fun p : Matrix.orthogonalGroup (Fin N) ℝ × (Fin M → ℝ) ↦
      α p.1 p.2 := by
    refine continuous_pi fun i ↦ ?_
    have heq : (fun p : Matrix.orthogonalGroup (Fin N) ℝ × (Fin M → ℝ) ↦ α p.1 p.2 i) =
        fun p ↦ ∑ j : Fin M,
          MvPolynomial.eval (_root_.RealAlgebraic.matrixRealCoords N p.1.val) (Pmat i j) * p.2 j :=
      funext fun p ↦ hα_poly p.1 p.2 i
    rw [heq]
    refine continuous_sum_finset Finset.univ _ fun j _ ↦ ?_
    exact ((MvPolynomial.continuous_eval (Pmat i j)).comp
      ((continuous_matrixRealCoords N).comp
        (continuous_subtypeVal.comp continuous_fst))).mul
      ((continuous_apply j).comp continuous_snd)
  have hι_wd : ∀ g₁ g₂ : G, (g₁ : G ⧸ L) = (g₂ : G ⧸ L) → α (ρG g₁) v₀ = α (ρG g₂) v₀ := by
    intro g₁ g₂ hq
    have hmem : g₂⁻¹ * g₁ ∈ L := by simpa [mul_assoc] using L.inv_mem (QuotientGroup.eq.mp hq)
    have hfix : α (ρG (g₂⁻¹ * g₁)) v₀ = v₀ := (hα_stab _).mpr ⟨g₂⁻¹ * g₁, hmem, rfl⟩
    calc α (ρG g₁) v₀ = α (ρG (g₂ * (g₂⁻¹ * g₁))) v₀ := by simp
      _ = α (ρG g₂) (α (ρG (g₂⁻¹ * g₁)) v₀) := by simp [map_mul]
      _ = α (ρG g₂) v₀ := by rw [hfix]
  let ι : (G ⧸ L) → (Fin M → ℝ) :=
    Quotient.lift (fun g : G ↦ α (ρG g) v₀) fun g₁ g₂ hrel ↦ hι_wd g₁ g₂ (Quotient.sound hrel)
  have hι_cont : Continuous ι := (hα_cont.comp (hρG_cont.prodMk continuous_const)).quotient_lift _
  have hι_inj : Function.Injective ι := by
    intro x₁ x₂ hx
    induction x₁ using QuotientGroup.induction_on with | H g₁ =>
    induction x₂ using QuotientGroup.induction_on with | H g₂ =>
    change α (ρG g₁) v₀ = α (ρG g₂) v₀ at hx
    have hfix : α (ρG (g₁⁻¹ * g₂)) v₀ = v₀ := by
      calc α (ρG (g₁⁻¹ * g₂)) v₀ = α (ρG g₁⁻¹) (α (ρG g₂) v₀) := by simp [map_mul]
        _ = α (ρG g₁⁻¹) (α (ρG g₁) v₀) := by rw [hx]
        _ = α (ρG (g₁⁻¹ * g₁)) v₀ := by simp
        _ = v₀ := by simp
    obtain ⟨l, hl, hlg⟩ := (hα_stab _).mp hfix
    exact QuotientGroup.eq.mpr (by rw [← hρG_inj hlg]; exact hl)
  let ρH : H →* ((Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ)) := α.comp (ρG.comp H.subtype)
  have hρH_cont : Continuous fun p : H × (Fin M → ℝ) ↦ ρH p.1 p.2 :=
    hα_cont.comp ((hρG_cont.comp
      (continuous_subtypeVal.comp continuous_fst)).prodMk continuous_snd)
  have hι_equiv : ∀ (h : H) (x : G ⧸ L), ι (h • x) = ρH h (ι x) := fun h x ↦ by
    induction x using QuotientGroup.induction_on with | H g =>
    change α (ρG (h.val * g)) v₀ = α (ρG h.val) (α (ρG g) v₀); simp [map_mul]
  let X : Set (Fin M → ℝ) := Set.range ι
  have hX_comp : IsCompact X := isCompact_range hι_cont
  have hX_eq : X = (fun (a : Fin (N * N) → ℝ) (i : Fin M) ↦
      MvPolynomial.eval a (∑ j : Fin M, Pmat i j * MvPolynomial.C (v₀ j))) '' Gcoords := by
    ext w; constructor
    · rintro ⟨x, rfl⟩
      induction x using QuotientGroup.induction_on with | H g =>
      exact ⟨_root_.RealAlgebraic.matrixRealCoords N (ρG g).val, ⟨ρG g, ⟨g, rfl⟩, rfl⟩,
        by ext i; simp [ι, hα_poly]⟩
    · rintro ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(g : G ⧸ L), by ext i; simp [ι, hα_poly]⟩
  have hX_sa : TauCeti.IsSemialgebraic X := by
    rw [hX_eq]; exact hGcoords_sa.image_eval fun i ↦ ∑ j : Fin M, Pmat i j * MvPolynomial.C (v₀ j)
  obtain ⟨P, p, hp_inv, hp_sep⟩ := exists_polynomial_orbit_separation ρH hρH_cont
  let πP : (Fin M → ℝ) → (Fin P → ℝ) := fun x j ↦ MvPolynomial.eval x (p j)
  have hπP_cont : Continuous πP := continuous_pi fun j ↦ MvPolynomial.continuous_eval (p j)
  let Y : Set (Fin P → ℝ) := πP '' X
  let θ_fun : MulAction.orbitRel.Quotient H (G ⧸ L) → Y :=
    Quotient.lift (fun x : G ⧸ L ↦ ⟨πP (ι x), ⟨ι x, ⟨x, rfl⟩, rfl⟩⟩) fun x₁ x₂ hrel ↦ by
      obtain ⟨h, rfl⟩ := hrel
      apply Subtype.ext; ext j; simp [πP, hι_equiv, hp_inv j h (ι x₂)]
  have hθ_cont : Continuous θ_fun := ((hπP_cont.comp hι_cont).subtype_mk _).quotient_lift _
  have hθ_bij : Function.Bijective θ_fun := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun ⟨y, ⟨w, ⟨x, hwx⟩, hwy⟩⟩ ↦
      ⟨⟦x⟧, Subtype.ext (by simpa [θ_fun, hwx] using hwy)⟩⟩
    induction q₁ using Quotient.inductionOn with | h x₁ =>
    induction q₂ using Quotient.inductionOn with | h x₂ =>
    obtain ⟨h, hh⟩ := (hp_sep (ι x₁) (ι x₂)).mp fun j ↦ congrFun (congrArg Subtype.val hq) j
    have hx : h • x₁ = x₂ := hι_inj (by rw [hι_equiv, hh])
    exact Quotient.sound ⟨h⁻¹, by change h⁻¹ • x₂ = x₁; rw [← hx, inv_smul_smul]⟩
  let θ : MulAction.orbitRel.Quotient H (G ⧸ L) ≃ₜ Y :=
    hθ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective θ_fun hθ_bij)
  refine ⟨P, Y, θ, hX_comp.image hπP_cont, hX_sa.image_eval p, fun K _ ↦ ?_⟩
  let W_K : Submodule ℝ (Fin M → ℝ) :=
    { carrier := {v : Fin M → ℝ | ∀ k : K, ρH k.val v = v}
      add_mem' := fun hu hv k ↦ by change ρH k.val (_ + _) = _; simp [map_add, hu k, hv k]
      zero_mem' := fun _ ↦ by simp
      smul_mem' := fun c _ hv k ↦ by change ρH k.val (c • _) = _; rw [map_smul, hv k] }
  have hWK_alg : MvPolynomial.IsAlgebraicSet ℝ (W_K : Set (Fin M → ℝ)) :=
    isAlgebraicSet_submodule W_K
  let X_K : Set (Fin M → ℝ) := X ∩ (W_K : Set (Fin M → ℝ))
  let prodSet : Set (Fin (N * N + M) → ℝ) := Fin.appendEquiv (N * N) M '' (Hcoords ×ˢ X_K)
  let Qact : Fin M → MvPolynomial (Fin (N * N + M)) ℝ := fun i ↦
    ∑ j : Fin M,
      MvPolynomial.rename (Fin.castAdd M) (Pmat i j) * MvPolynomial.X (Fin.natAdd (N * N) j)
  let XgeK : Set (Fin M → ℝ) := (fun z i ↦ MvPolynomial.eval z (Qact i)) '' prodSet
  have hXgeK_sa : TauCeti.IsSemialgebraic XgeK :=
    (hHcoords_sa.image_appendEquiv_prod (hX_sa.inter hWK_alg.isSemialgebraic)).image_eval Qact
  have happend_eval : ∀ (a : Fin (N * N) → ℝ) (v : Fin M → ℝ) (i : Fin M),
      MvPolynomial.eval (Fin.appendEquiv (N * N) M (a, v)) (Qact i) =
        ∑ j : Fin M, MvPolynomial.eval a (Pmat i j) * v j := fun a v i ↦ by
    simp only [Qact, map_sum, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (Fin.appendEquiv (N * N) M (a, v)) ∘ Fin.castAdd M = a :=
      funext fun k ↦ by rw [Function.comp_apply, Fin.appendEquiv_apply, Fin.append_left]
    have h2 : Fin.appendEquiv (N * N) M (a, v) (Fin.natAdd (N * N) j) = v j := by
      rw [Fin.appendEquiv_apply, Fin.append_right]
    rw [h1, h2]
  have hXgeK_eq : XgeK = (fun p : H × (Fin M → ℝ) ↦ ρH p.1 p.2) '' (Set.univ ×ˢ X_K) := by
    ext w; constructor
    · rintro ⟨_, ⟨⟨a, v⟩, ⟨⟨_, ⟨h, hhH, rfl⟩, rfl⟩, hvK⟩, rfl⟩, rfl⟩
      refine ⟨(⟨h, hhH⟩, v), ⟨trivial, hvK⟩, funext fun i ↦ ?_⟩
      dsimp only; rw [happend_eval]; exact hα_poly (ρG h) v i
    · rintro ⟨⟨h, v⟩, ⟨_, hvK⟩, rfl⟩
      let a := _root_.RealAlgebraic.matrixRealCoords N (ρG h.val).val
      refine ⟨Fin.appendEquiv (N * N) M (a, v),
        ⟨(a, v), ⟨⟨ρG h.val, ⟨h.val, h.property, rfl⟩, rfl⟩, hvK⟩, rfl⟩, funext fun i ↦ ?_⟩
      dsimp only; rw [happend_eval]; exact (hα_poly (ρG h.val) v i).symm
  have hXgeK_comp : IsCompact XgeK := by
    rw [hXgeK_eq]; exact (isCompact_univ.prod (hX_comp.inter_right hWK_alg.isClosed)).image hρH_cont
  have himage_eq :
      ((Subtype.val ∘ θ) '' {q | ∃ x : G ⧸ L,
        Quotient.mk (MulAction.orbitRel H (G ⧸ L)) x = q ∧
        Subgroup.IsSubconjugate K (MulAction.stabilizer H x)}) = πP '' XgeK := by
    ext y; constructor
    · rintro ⟨q, ⟨x, rfl, ⟨h, hh⟩⟩, rfl⟩
      have hfix_inv : ∀ k : K, ρH k.val (ι (h⁻¹ • x)) = ι (h⁻¹ • x) := fun k ↦ by
        have hconj : (h * k.val * h⁻¹) • x = x := hh ⟨k.val, k.property, rfl⟩
        have hkx : k.val • (h⁻¹ • x) = h⁻¹ • x := by
          simpa [mul_smul] using congrArg (fun z : G ⧸ L ↦ h⁻¹ • z) hconj
        rw [← hι_equiv, hkx]
      have hw_mem : ι x ∈ XgeK := by
        rw [hXgeK_eq]
        refine ⟨(h, ι (h⁻¹ • x)), ⟨trivial, ⟨⟨h⁻¹ • x, rfl⟩, hfix_inv⟩⟩, ?_⟩
        dsimp only; rw [← hι_equiv, smul_inv_smul]
      exact ⟨ι x, hw_mem, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rw [hXgeK_eq] at hw
      obtain ⟨⟨h, v⟩, ⟨_, ⟨⟨x', rfl⟩, hvW⟩⟩, rfl⟩ := hw
      refine ⟨Quotient.mk (MulAction.orbitRel H (G ⧸ L)) (h • x'), ⟨h • x', rfl, ⟨h, ?_⟩⟩, ?_⟩
      · intro g hg
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hg
        have hk : h⁻¹ * g * h ∈ K := by simpa [MulAut.conj_apply] using hg
        have hkx' : (h⁻¹ * g * h) • x' = x' := hι_inj (by rw [hι_equiv, hvW ⟨h⁻¹ * g * h, hk⟩])
        change g • (h • x') = h • x'
        calc g • (h • x') = h • ((h⁻¹ * g * h) • x') := by simp [mul_smul]
          _ = h • x' := by rw [hkx']
      · change πP (ι (h • x')) = πP (ρH h (ι x')); rw [hι_equiv]
  dsimp only; rw [himage_eq]
  exact ⟨hXgeK_comp.image hπP_cont, (hXgeK_comp.image hπP_cont).isClosed, hXgeK_sa.image_eval p⟩

end HomogeneousOrbitModel

end PaperLib.RealAlgebraic
